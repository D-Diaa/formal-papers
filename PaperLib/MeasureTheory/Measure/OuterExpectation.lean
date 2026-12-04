module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Dirac.Basic

/-!
# Extended-Real Outer and Inner Expectations

This module develops extended-real Lebesgue expectation together with Hoffmann-Jørgensen /
van der Vaart–Wellner outer and inner expectations on an arbitrary measurable space `(Ω, ℱ)`
equipped with a measure `P : Measure Ω`:

1. **Extended-real expectation** (`MeasureTheory.erealExpect`, `MeasureTheory.HasERealExpect`):
   the difference `∫⁻ Y⁺ dP - ∫⁻ Y⁻ dP` in `EReal` and its well-definedness predicate requiring
   measurability and finiteness of at least one of the positive or negative part integrals.
2. **Outer and inner expectations** (`MeasureTheory.outerExpect`, `MeasureTheory.innerExpect`):
   infimum over measurable majorants with well-defined extended-real expectation and supremum over
   measurable minorants with well-defined extended-real expectation.
3. **Order, duality, and Bochner-integral bridges**: monotonicity (`outerExpect_mono`,
   `innerExpect_mono`), fundamental ordering (`innerExpect_le_outerExpect`), exact agreement on
   measurable functions with well-defined extended-real expectation (`outerExpect_eq_erealExpect`,
   `innerExpect_eq_erealExpect`), negation duality (`innerExpect_eq_neg_outerExpect_neg`),
   agreement with the Bochner integral on measurable integrable real functions
   (`hasERealExpect_coe_and_erealExpect_eq_integral`, `outerExpect_eq_integral`,
   `innerExpect_eq_integral`), and concrete witnesses including a strict non-measurable gap.

## Main declarations

- `MeasureTheory.erealExpect`, `MeasureTheory.erealExpect_def`, `MeasureTheory.erealExpect_apply`
- `MeasureTheory.HasERealExpect`, `MeasureTheory.hasERealExpect_def`,
  `MeasureTheory.hasERealExpect_iff`
- `MeasureTheory.outerExpect`, `MeasureTheory.outerExpect_def`, `MeasureTheory.outerExpect_apply`
- `MeasureTheory.innerExpect`, `MeasureTheory.innerExpect_def`, `MeasureTheory.innerExpect_apply`
- `MeasureTheory.erealExpect_mono`, `MeasureTheory.HasERealExpect.neg`,
  `MeasureTheory.HasERealExpect.erealExpect_neg`
- `MeasureTheory.outerExpect_mono`, `MeasureTheory.innerExpect_mono`,
  `MeasureTheory.innerExpect_le_outerExpect`, `MeasureTheory.outerExpect_eq_erealExpect`,
  `MeasureTheory.innerExpect_eq_erealExpect`, `MeasureTheory.innerExpect_eq_neg_outerExpect_neg`
- `MeasureTheory.hasERealExpect_coe_and_erealExpect_eq_integral`,
  `MeasureTheory.outerExpect_eq_integral`, `MeasureTheory.innerExpect_eq_integral`
- `MeasureTheory.outerExpect_null_top_eq_zero`,
  `MeasureTheory.exists_outerExpect_and_innerExpect_witnesses`
-/

@[expose] public section

namespace MeasureTheory

open scoped ENNReal

section Definitions

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Extended-real Lebesgue expectation `𝔼 Y = ∫⁻ Y⁺ dP - ∫⁻ Y⁻ dP` of `Y : Ω → EReal`. -/
noncomputable def erealExpect (P : Measure Ω) (Y : Ω → EReal) : EReal :=
  ((∫⁻ ω, (Y ω).toENNReal ∂P : ℝ≥0∞) : EReal) -
    ((∫⁻ ω, (-Y ω).toENNReal ∂P : ℝ≥0∞) : EReal)

theorem erealExpect_def (P : Measure Ω) (Y : Ω → EReal) :
    erealExpect P Y =
      ((∫⁻ ω, (Y ω).toENNReal ∂P : ℝ≥0∞) : EReal) -
        ((∫⁻ ω, (-Y ω).toENNReal ∂P : ℝ≥0∞) : EReal) :=
  rfl

@[simp, grind =]
theorem erealExpect_apply (P : Measure Ω) (Y : Ω → EReal) :
    erealExpect P Y =
      ((∫⁻ ω, (Y ω).toENNReal ∂P : ℝ≥0∞) : EReal) -
        ((∫⁻ ω, (-Y ω).toENNReal ∂P : ℝ≥0∞) : EReal) :=
  rfl

/-- Predicate stating that `Y : Ω → EReal` is measurable and has a well-defined extended-real
expectation under `P` (at least one of `∫⁻ Y⁺ dP` and `∫⁻ Y⁻ dP` is finite). -/
def HasERealExpect (P : Measure Ω) (Y : Ω → EReal) : Prop :=
  Measurable Y ∧
    ((∫⁻ ω, (Y ω).toENNReal ∂P) ≠ ⊤ ∨ (∫⁻ ω, (-Y ω).toENNReal ∂P) ≠ ⊤)

theorem hasERealExpect_def (P : Measure Ω) (Y : Ω → EReal) :
    HasERealExpect P Y =
      (Measurable Y ∧
        ((∫⁻ ω, (Y ω).toENNReal ∂P) ≠ ⊤ ∨ (∫⁻ ω, (-Y ω).toENNReal ∂P) ≠ ⊤)) :=
  rfl

@[simp, grind =]
theorem hasERealExpect_iff (P : Measure Ω) (Y : Ω → EReal) :
    HasERealExpect P Y ↔
      Measurable Y ∧
        ((∫⁻ ω, (Y ω).toENNReal ∂P) ≠ ⊤ ∨ (∫⁻ ω, (-Y ω).toENNReal ∂P) ≠ ⊤) :=
  Iff.rfl

/-- Outer expectation `𝔼^* Z` of an extended-real function `Z : Ω → EReal`: the infimum of
`𝔼 Y` over all measurable extended-real majorants `Y : Ω → EReal` whose Lebesgue expectation
exists in `[-∞, +∞]` (`HasERealExpect P Y`) and `Z ≤ Y` pointwise. -/
noncomputable def outerExpect (P : Measure Ω) (Z : Ω → EReal) : EReal :=
  ⨅ (Y : Ω → EReal) (_ : HasERealExpect P Y ∧ ∀ ω, Z ω ≤ Y ω), erealExpect P Y

theorem outerExpect_def (P : Measure Ω) (Z : Ω → EReal) :
    outerExpect P Z =
      ⨅ (Y : Ω → EReal) (_ : HasERealExpect P Y ∧ ∀ ω, Z ω ≤ Y ω), erealExpect P Y :=
  rfl

@[simp, grind =]
theorem outerExpect_apply (P : Measure Ω) (Z : Ω → EReal) :
    outerExpect P Z =
      ⨅ (Y : Ω → EReal) (_ : HasERealExpect P Y ∧ ∀ ω, Z ω ≤ Y ω), erealExpect P Y :=
  rfl

/-- Inner expectation `𝔼_* Z` of an extended-real function `Z : Ω → EReal`: the supremum of
`𝔼 Y` over all measurable extended-real minorants `Y : Ω → EReal` whose Lebesgue expectation
exists in `[-∞, +∞]` (`HasERealExpect P Y`) and `Y ≤ Z` pointwise. -/
noncomputable def innerExpect (P : Measure Ω) (Z : Ω → EReal) : EReal :=
  ⨆ (Y : Ω → EReal) (_ : HasERealExpect P Y ∧ ∀ ω, Y ω ≤ Z ω), erealExpect P Y

theorem innerExpect_def (P : Measure Ω) (Z : Ω → EReal) :
    innerExpect P Z =
      ⨆ (Y : Ω → EReal) (_ : HasERealExpect P Y ∧ ∀ ω, Y ω ≤ Z ω), erealExpect P Y :=
  rfl

@[simp, grind =]
theorem innerExpect_apply (P : Measure Ω) (Z : Ω → EReal) :
    innerExpect P Z =
      ⨆ (Y : Ω → EReal) (_ : HasERealExpect P Y ∧ ∀ ω, Y ω ≤ Z ω), erealExpect P Y :=
  rfl

end Definitions

section OrderAndDuality

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Pointwise monotonicity of extended-real Lebesgue expectation `erealExpect`. -/
theorem erealExpect_mono (P : Measure Ω) {Y₁ Y₂ : Ω → EReal} (h : ∀ ω, Y₁ ω ≤ Y₂ ω) :
    erealExpect P Y₁ ≤ erealExpect P Y₂ := by
  rw [erealExpect_apply, erealExpect_apply]
  refine EReal.sub_le_sub ?_ ?_
  · exact EReal.coe_ennreal_le_coe_ennreal_iff.mpr
      (MeasureTheory.lintegral_mono fun ω ↦ EReal.toENNReal_le_toENNReal (h ω))
  · exact EReal.coe_ennreal_le_coe_ennreal_iff.mpr
      (MeasureTheory.lintegral_mono fun ω ↦
        EReal.toENNReal_le_toENNReal (EReal.neg_le_neg_iff.mpr (h ω)))

/-- Negation preserves well-definedness of extended-real expectation (`HasERealExpect`). -/
theorem HasERealExpect.neg {P : Measure Ω} {Y : Ω → EReal} (hY : HasERealExpect P Y) :
    HasERealExpect P (fun ω ↦ -Y ω) := by
  refine ⟨hY.1.neg, ?_⟩
  simpa only [neg_neg] using hY.2.symm

private lemma neg_coe_ennreal_sub_eq {a b : ℝ≥0∞} (hab : a ≠ ⊤ ∨ b ≠ ⊤) :
    -((a : EReal) - (b : EReal)) = (b : EReal) - (a : EReal) := by
  by_cases ha : a = ⊤
  · have hb : b ≠ ⊤ := hab.resolve_left (not_not.mpr ha)
    subst ha
    rw [EReal.coe_ennreal_top, ← EReal.coe_ennreal_toReal hb]
    simp [sub_eq_add_neg]
  · by_cases hb : b = ⊤
    · subst hb
      rw [EReal.coe_ennreal_top, ← EReal.coe_ennreal_toReal ha]
      simp [sub_eq_add_neg]
    · rw [← EReal.coe_ennreal_toReal ha, ← EReal.coe_ennreal_toReal hb,
        ← EReal.coe_sub, ← EReal.coe_neg, ← EReal.coe_sub]
      congr 1
      ring

/-- Negation flips the sign of `erealExpect` whenever `HasERealExpect P Y` holds. -/
theorem HasERealExpect.erealExpect_neg {P : Measure Ω} {Y : Ω → EReal}
    (hY : HasERealExpect P Y) :
    erealExpect P (fun ω ↦ -Y ω) = -erealExpect P Y := by
  rw [erealExpect_apply, erealExpect_apply]
  simpa only [neg_neg] using (neg_coe_ennreal_sub_eq hY.2).symm

/-- Pointwise monotonicity of `outerExpect`. -/
theorem outerExpect_mono (P : Measure Ω) {Z₁ Z₂ : Ω → EReal} (h : ∀ ω, Z₁ ω ≤ Z₂ ω) :
    outerExpect P Z₁ ≤ outerExpect P Z₂ := by
  rw [outerExpect_apply, outerExpect_apply]
  refine le_iInf₂ fun Y ⟨hY, hZ₂Y⟩ ↦ iInf₂_le Y ⟨hY, fun ω ↦ (h ω).trans (hZ₂Y ω)⟩

/-- Pointwise monotonicity of `innerExpect`. -/
theorem innerExpect_mono (P : Measure Ω) {Z₁ Z₂ : Ω → EReal} (h : ∀ ω, Z₁ ω ≤ Z₂ ω) :
    innerExpect P Z₁ ≤ innerExpect P Z₂ := by
  rw [innerExpect_apply, innerExpect_apply]
  refine iSup₂_le fun Y ⟨hY, hYZ₁⟩ ↦
    le_iSup_of_le Y (le_iSup (fun _ ↦ erealExpect P Y) ⟨hY, fun ω ↦ (hYZ₁ ω).trans (h ω)⟩)

/-- Inner expectation never exceeds outer expectation: `innerExpect P Z ≤ outerExpect P Z`. -/
theorem innerExpect_le_outerExpect (P : Measure Ω) (Z : Ω → EReal) :
    innerExpect P Z ≤ outerExpect P Z := by
  rw [innerExpect_apply, outerExpect_apply]
  refine iSup₂_le fun Y₁ ⟨_, hY₁Z⟩ ↦ le_iInf₂ fun Y₂ ⟨_, hZY₂⟩ ↦ ?_
  exact erealExpect_mono P fun ω ↦ (hY₁Z ω).trans (hZY₂ ω)

/-- On any measurable `Z : Ω → EReal` with well-defined extended-real expectation,
`outerExpect P Z = erealExpect P Z`. -/
theorem outerExpect_eq_erealExpect (P : Measure Ω) {Z : Ω → EReal} (hZ : HasERealExpect P Z) :
    outerExpect P Z = erealExpect P Z := by
  rw [outerExpect_apply]
  exact le_antisymm
    (iInf₂_le Z ⟨hZ, fun _ ↦ le_rfl⟩)
    (le_iInf₂ fun U ⟨_, hZU⟩ ↦ erealExpect_mono P hZU)

/-- On any measurable `Z : Ω → EReal` with well-defined extended-real expectation,
`innerExpect P Z = erealExpect P Z`. -/
theorem innerExpect_eq_erealExpect (P : Measure Ω) {Z : Ω → EReal} (hZ : HasERealExpect P Z) :
    innerExpect P Z = erealExpect P Z := by
  rw [innerExpect_apply]
  exact le_antisymm
    (iSup₂_le fun L ⟨_, hLZ⟩ ↦ erealExpect_mono P hLZ)
    (le_iSup_of_le Z (le_iSup (fun _ ↦ erealExpect P Z) ⟨hZ, fun _ ↦ le_rfl⟩))

/-- Negation duality between inner and outer expectations:
`innerExpect P Z = -outerExpect P (fun ω ↦ -Z ω)`. -/
theorem innerExpect_eq_neg_outerExpect_neg (P : Measure Ω) (Z : Ω → EReal) :
    innerExpect P Z = -outerExpect P (fun ω ↦ -Z ω) := by
  apply le_antisymm
  · rw [innerExpect_apply]
    refine iSup₂_le fun Y ⟨hY, hYZ⟩ ↦ ?_
    have hstep : outerExpect P (fun ω ↦ -Z ω) ≤ -erealExpect P Y := by
      rw [outerExpect_apply, ← hY.erealExpect_neg]
      exact iInf₂_le (fun ω ↦ -Y ω) ⟨hY.neg, fun ω ↦ EReal.neg_le_neg_iff.mpr (hYZ ω)⟩
    simpa only [neg_neg] using EReal.neg_le_neg_iff.mpr hstep
  · have hstep : -innerExpect P Z ≤ outerExpect P (fun ω ↦ -Z ω) := by
      rw [outerExpect_apply]
      refine le_iInf₂ fun W ⟨hW, hZW⟩ ↦ ?_
      have hle : erealExpect P (fun ω ↦ -W ω) ≤ innerExpect P Z := by
        rw [innerExpect_apply]
        refine le_iSup_of_le (fun ω ↦ -W ω) (le_iSup (fun _ ↦ erealExpect P (fun ω ↦ -W ω))
          ⟨hW.neg, fun ω ↦ ?_⟩)
        simpa only [neg_neg] using EReal.neg_le_neg_iff.mpr (hZW ω)
      rw [hW.erealExpect_neg] at hle
      simpa only [neg_neg] using EReal.neg_le_neg_iff.mpr hle
    simpa only [neg_neg] using EReal.neg_le_neg_iff.mpr hstep

end OrderAndDuality

section BochnerBridge

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Coercing a measurable `P`-integrable real function `Y : Ω → ℝ` yields a function satisfying
`HasERealExpect` whose `erealExpect` equals the Bochner integral `(∫ ω, Y ω ∂P : EReal)`. -/
theorem hasERealExpect_coe_and_erealExpect_eq_integral (P : Measure Ω)
    {Y : Ω → ℝ} (hYm : Measurable Y) (hYi : Integrable Y P) :
    HasERealExpect P (fun ω ↦ (Y ω : EReal)) ∧
      erealExpect P (fun ω ↦ (Y ω : EReal)) = ((∫ ω, Y ω ∂P : ℝ) : EReal) := by
  have h1 : ∀ ω, ((Y ω : EReal)).toENNReal = ENNReal.ofReal (max (Y ω) 0) := by
    intro ω
    rw [EReal.toENNReal_of_ne_top (EReal.coe_ne_top _), EReal.toReal_coe]
    by_cases h : 0 ≤ Y ω
    · simp [max_eq_left h]
    · have hlt : Y ω < 0 := lt_of_not_ge h
      simp [max_eq_right hlt.le, ENNReal.ofReal_eq_zero.mpr hlt.le]
  have h2 : ∀ ω, (-(Y ω : EReal)).toENNReal = ENNReal.ofReal (max (-Y ω) 0) := by
    intro ω
    rw [← EReal.coe_neg, EReal.toENNReal_of_ne_top (EReal.coe_ne_top _), EReal.toReal_coe]
    by_cases h : 0 ≤ -Y ω
    · simp [max_eq_left h]
    · have hlt : -Y ω < 0 := lt_of_not_ge h
      simp [max_eq_right hlt.le, ENNReal.ofReal_eq_zero.mpr hlt.le]
  have h1' : ∀ ω, ENNReal.ofReal (max (Y ω) 0) = ENNReal.ofReal (Y ω) := by
    intro ω
    by_cases h : 0 ≤ Y ω
    · simp [max_eq_left h]
    · have hlt : Y ω < 0 := lt_of_not_ge h
      simp [max_eq_right hlt.le, ENNReal.ofReal_eq_zero.mpr hlt.le]
  have h2' : ∀ ω, ENNReal.ofReal (max (-Y ω) 0) = ENNReal.ofReal (-Y ω) := by
    intro ω
    by_cases h : 0 ≤ -Y ω
    · simp [max_eq_left h]
    · have hlt : -Y ω < 0 := lt_of_not_ge h
      simp [max_eq_right hlt.le, ENNReal.ofReal_eq_zero.mpr hlt.le]
  have hp : ∫⁻ ω, ((Y ω : EReal)).toENNReal ∂P < ∞ := by
    simp_rw [h1]
    exact (MeasureTheory.hasFiniteIntegral_iff_ofReal
      (Filter.Eventually.of_forall fun ω ↦ le_max_right _ _)).mp
        hYi.pos_part.hasFiniteIntegral
  have hn : ∫⁻ ω, (-(Y ω : EReal)).toENNReal ∂P < ∞ := by
    simp_rw [h2]
    exact (MeasureTheory.hasFiniteIntegral_iff_ofReal
      (Filter.Eventually.of_forall fun ω ↦ le_max_right _ _)).mp
        hYi.neg_part.hasFiniteIntegral
  refine ⟨⟨continuous_coe_real_ereal.measurable.comp hYm, Or.inl hp.ne⟩, ?_⟩
  rw [erealExpect_apply, ← EReal.coe_ennreal_toReal hp.ne, ← EReal.coe_ennreal_toReal hn.ne,
    ← EReal.coe_sub]
  congr 1
  simp_rw [h1, h2, h1', h2']
  exact (MeasureTheory.integral_eq_lintegral_pos_part_sub_lintegral_neg_part hYi).symm

/-- For measurable `P`-integrable `Y : Ω → ℝ`, `outerExpect` equals `(∫ ω, Y ω ∂P : EReal)`. -/
theorem outerExpect_eq_integral (P : Measure Ω)
    {Y : Ω → ℝ} (hYm : Measurable Y) (hYi : Integrable Y P) :
    outerExpect P (fun ω ↦ (Y ω : EReal)) = ((∫ ω, Y ω ∂P : ℝ) : EReal) := by
  have ⟨hHas, hEq⟩ := hasERealExpect_coe_and_erealExpect_eq_integral P hYm hYi
  exact (outerExpect_eq_erealExpect P hHas).trans hEq

/-- For measurable `P`-integrable `Y : Ω → ℝ`, `innerExpect` equals `(∫ ω, Y ω ∂P : EReal)`. -/
theorem innerExpect_eq_integral (P : Measure Ω)
    {Y : Ω → ℝ} (hYm : Measurable Y) (hYi : Integrable Y P) :
    innerExpect P (fun ω ↦ (Y ω : EReal)) = ((∫ ω, Y ω ∂P : ℝ) : EReal) := by
  have ⟨hHas, hEq⟩ := hasERealExpect_coe_and_erealExpect_eq_integral P hYm hYi
  exact (innerExpect_eq_erealExpect P hHas).trans hEq

end BochnerBridge

section Witnesses

/-- Sanity witness for extended-real `outerExpect` and `innerExpect`: a function taking `⊤` or `⊥`
on a `P`-null point still satisfies `HasERealExpect P Z` and evaluates to `0`, rather than
collapsing to `⨅ ∅ = ⊤` or `⨆ ∅ = ⊥`. -/
theorem outerExpect_null_top_eq_zero :
    let P : Measure ℕ := Measure.dirac 1
    let Ztop : ℕ → EReal := fun n ↦ if n = 0 then ⊤ else 0
    let Zbot : ℕ → EReal := fun n ↦ if n = 0 then ⊥ else 0
    outerExpect P Ztop = 0 ∧ innerExpect P Ztop = 0 ∧
      outerExpect P Zbot = 0 ∧ innerExpect P Zbot = 0 := by
  intro P Ztop Zbot
  have hZtm : Measurable Ztop :=
    Measurable.ite (measurableSet_singleton 0) measurable_const measurable_const
  have hZbm : Measurable Zbot :=
    Measurable.ite (measurableSet_singleton 0) measurable_const measurable_const
  have h1p : ∫⁻ n, (Ztop n).toENNReal ∂P = 0 := by
    rw [MeasureTheory.lintegral_dirac' _ hZtm.ereal_toENNReal]; simp [Ztop]
  have h1n : ∫⁻ n, (-Ztop n).toENNReal ∂P = 0 := by
    change ∫⁻ n, ((-Ztop) n).toENNReal ∂(Measure.dirac 1) = 0
    rw [MeasureTheory.lintegral_dirac' _ hZtm.neg.ereal_toENNReal]; simp [Ztop]
  have h2p : ∫⁻ n, (Zbot n).toENNReal ∂P = 0 := by
    rw [MeasureTheory.lintegral_dirac' _ hZbm.ereal_toENNReal]; simp [Zbot]
  have h2n : ∫⁻ n, (-Zbot n).toENNReal ∂P = 0 := by
    change ∫⁻ n, ((-Zbot) n).toENNReal ∂(Measure.dirac 1) = 0
    rw [MeasureTheory.lintegral_dirac' _ hZbm.neg.ereal_toENNReal]; simp [Zbot]
  have hZtHas : HasERealExpect P Ztop := ⟨hZtm, Or.inl (by simp [h1p])⟩
  have hZbHas : HasERealExpect P Zbot := ⟨hZbm, Or.inl (by simp [h2p])⟩
  have hZtEq : erealExpect P Ztop = 0 := by rw [erealExpect_apply, h1p, h1n]; simp
  have hZbEq : erealExpect P Zbot = 0 := by rw [erealExpect_apply, h2p, h2n]; simp
  exact ⟨(outerExpect_eq_erealExpect P hZtHas).trans hZtEq,
    (innerExpect_eq_erealExpect P hZtHas).trans hZtEq,
    (outerExpect_eq_erealExpect P hZbHas).trans hZbEq,
    (innerExpect_eq_erealExpect P hZbHas).trans hZbEq⟩

/-- Non-degenerate witnesses showing both exact Bochner-integral agreement on a measurable function
and a strict separation `innerExpect P Z < outerExpect P Z` for a non-measurable function on a
coarse σ-algebra `(Bool, ⊥)`. -/
theorem exists_outerExpect_and_innerExpect_witnesses :
    (∃ (P : Measure ℝ) (Y : ℝ → ℝ),
      IsProbabilityMeasure P ∧
        outerExpect P (fun x ↦ (Y x : EReal)) = (2 : EReal) ∧
        innerExpect P (fun x ↦ (Y x : EReal)) = (2 : EReal)) ∧
      (∃ (m : MeasurableSpace Bool) (P : @Measure Bool m) (Z : Bool → EReal),
        @IsProbabilityMeasure Bool m P ∧
          @innerExpect Bool m P Z = 0 ∧
          @outerExpect Bool m P Z = 1 ∧
          @innerExpect Bool m P Z < @outerExpect Bool m P Z) := by
  constructor
  · refine ⟨Measure.dirac 2, id, inferInstance, ?_, ?_⟩
    · have h := outerExpect_eq_integral (Measure.dirac (2 : ℝ)) measurable_id
        (integrable_dirac (by simp))
      exact h.trans (by simp [MeasureTheory.integral_dirac]; norm_cast)
    · have h := innerExpect_eq_integral (Measure.dirac (2 : ℝ)) measurable_id
        (integrable_dirac (by simp))
      exact h.trans (by simp [MeasureTheory.integral_dirac]; norm_cast)
  · let m : MeasurableSpace Bool := ⊥
    let _ : MeasurableSpace Bool := m
    let P : @Measure Bool m := @Measure.dirac Bool m true
    let Z : Bool → EReal := fun b ↦ if b then 1 else 0
    have hconst : ∀ Y : Bool → EReal, Measurable[m] Y → Y false = Y true := by
      intro Y hYm
      have hs : MeasurableSet[m] (Y ⁻¹' {Y true}) := hYm (measurableSet_singleton (Y true))
      rcases MeasurableSpace.measurableSet_bot_iff.mp hs with hEmpty | hUniv
      · have : true ∈ (∅ : Set Bool) := hEmpty ▸ Set.mem_singleton (Y true)
        exact False.elim this
      · have : false ∈ Y ⁻¹' {Y true} := hUniv ▸ Set.mem_univ false
        exact this
    have hconst_expect : ∀ c : ℝ,
        @HasERealExpect Bool m P (fun _ ↦ (c : EReal)) ∧
          @erealExpect Bool m P (fun _ ↦ (c : EReal)) = (c : EReal) := by
      intro c
      have hInt : Integrable (fun _ : Bool ↦ c) P := integrable_const c
      have ⟨hH, hE⟩ := @hasERealExpect_coe_and_erealExpect_eq_integral Bool m P
        (fun _ ↦ c) measurable_const hInt
      refine ⟨hH, hE.trans ?_⟩
      simp [P]
    have hInner : @innerExpect Bool m P Z = 0 := by
      rw [innerExpect_apply]
      apply le_antisymm
      · refine iSup₂_le fun Y ⟨hY, hYZ⟩ ↦ ?_
        have hYle0 : ∀ b, Y b ≤ (0 : EReal) := fun b ↦ by
          cases b
          · simpa [Z] using hYZ false
          · rw [← hconst Y hY.1]; simpa [Z] using hYZ false
        calc
          erealExpect P Y ≤ erealExpect P (fun _ ↦ ((0 : ℝ) : EReal)) :=
            erealExpect_mono P (by simpa using hYle0)
          _ = 0 := by simp
      · have h0 := hconst_expect 0
        have hZ0 : ∀ b, ((0 : ℝ) : EReal) ≤ Z b := fun b ↦ by cases b <;> simp [Z]
        exact le_trans (by simp)
          (le_iSup_of_le (fun _ ↦ ((0 : ℝ) : EReal))
            (le_iSup (fun _ ↦ erealExpect P (fun _ ↦ ((0 : ℝ) : EReal))) ⟨h0.1, hZ0⟩))
    have hOuter : @outerExpect Bool m P Z = 1 := by
      rw [outerExpect_apply]
      apply le_antisymm
      · have h1 := hconst_expect 1
        have hZ1 : ∀ b, Z b ≤ ((1 : ℝ) : EReal) := fun b ↦ by cases b <;> simp [Z]
        exact (iInf₂_le (fun _ ↦ ((1 : ℝ) : EReal)) ⟨h1.1, hZ1⟩).trans (by simpa using h1.2.le)
      · refine le_iInf₂ fun Y ⟨hY, hZY⟩ ↦ ?_
        have h1leY : ∀ b, ((1 : ℝ) : EReal) ≤ Y b := fun b ↦ by
          cases b
          · rw [hconst Y hY.1]; simpa [Z] using hZY true
          · simpa [Z] using hZY true
        calc
          (1 : EReal) = erealExpect P (fun _ ↦ ((1 : ℝ) : EReal)) :=
            by simpa using (hconst_expect 1).2.symm
          _ ≤ erealExpect P Y := erealExpect_mono P h1leY
    refine ⟨m, P, Z, inferInstance, hInner, hOuter, ?_⟩
    rw [hInner, hOuter]
    exact zero_lt_one

end Witnesses

end MeasureTheory
