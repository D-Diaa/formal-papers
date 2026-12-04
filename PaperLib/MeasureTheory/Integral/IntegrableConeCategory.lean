module

public import PaperLib.Order.Domain.ConeProduct
public import PaperLib.MeasureTheory.Integral.IntegrableCone
public import PaperLib.MeasureTheory.Integral.ConeMeasurePath
public import PaperLib.MeasureTheory.Integral.IntegrableMeasureCone
public import Mathlib.CategoryTheory.Functor.Category
public import Mathlib.CategoryTheory.Opposites
public import Mathlib.MeasureTheory.Measure.Prod

import Mathlib.Basic.ENNReal.BigOperators
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.Integral.Lebesgue.Map
import Mathlib.MeasureTheory.Measure.Dirac.Basic

/-!
# Integrable Cone of Paths, Bifunctoriality, and Fubini Theorem

This module establishes the analytical and categorical properties of Gelfand--Pettis cone
integration on measurable path cones over an arbitrary measurability context
`MeasureTheory.MeasurabilityBase`:

- **Bilinearity, $\omega$-continuity, and measurability of cone integration**:
  `MeasureTheory.coneIntegralPair` packages `(β, μ) ↦ B.coneIntegral β μ.toFiniteMeasure` on
  `Order.ConeProd`, proving bilinearity, separate and joint $\omega$-continuity, and measurable-path
  closure `MeasureTheory.measurablePathConeIntegral`.
- **Integrable cone of paths**: `MeasureTheory.isIntegrableCone_path` and
  `MeasureTheory.pathIntegrableCone` prove that `pathMeasurableCone Ctx X B.toMeasurableCone` is
  an integrable cone whose cone integral is computed pointwise.
- **Path bifunctor on integrable cones**: `MeasureTheory.pathFunctorHom` and
  `MeasureTheory.pathIntegrableFunctor` lift pre- and post-composition to a functor
  `Ctx.Objᵒᵖ ⥤ IntegrableCone Ctx ⥤ IntegrableCone Ctx`.
- **Flattening, swapping, and Fubini theorem**: `MeasureTheory.pathFlattenIntegrableIso` and
  `MeasureTheory.pathSwapIntegrableIso` lift flattening and coordinate swapping to isomorphisms in
  `IntegrableCone Ctx`, and `MeasureTheory.coneIntegral_fubini` (with
  `MeasureTheory.coneIntegral_fubini_swap`) establishes Fubini's theorem for iterated cone
  integrals against product finite measures.
- **Non-vacuity witnesses**: `MeasureTheory.pathIntegrableCone_unit_witness` and
  `MeasureTheory.coneIntegral_fubini_witness` verify non-degeneracy of path cone integration and
  the Fubini identity on `MeasureTheory.unitIntegrableCone`.

All definitions and results are universe-polymorphic and proved under standard Lean axioms.
-/

public section

open CategoryTheory
open Order.PositiveCone
open scoped ENNReal NNReal

namespace MeasureTheory

universe u

/-! ### 1. Bilinearity, $\omega$-Continuity, and Measurability of Cone Integration -/

section ConeIntegralPair

variable {Ctx : MeasurabilityBase.{u}}

/-- The cone-integration pairing sending `(β, μ)` in `Order.ConeProd` to
`B.coneIntegral β (μ.toFiniteMeasure : Measure (Ctx.Carrier X))`. -/
noncomputable def coneIntegralPair (B : IntegrableCone Ctx) (X : Ctx.Obj) :
    Order.ConeProd (MeasurablePath B.toMeasurableCone X) (FiniteMeasureCone (Ctx.Carrier X)) →
      B :=
  fun p ↦ B.coneIntegral p.fst (p.snd.toFiniteMeasure : Measure (Ctx.Carrier X))

/-- Unfolding identity for `MeasureTheory.coneIntegralPair`. -/
theorem coneIntegralPair_def (B : IntegrableCone Ctx) (X : Ctx.Obj) :
    coneIntegralPair B X =
      fun p ↦ B.coneIntegral p.fst (p.snd.toFiniteMeasure : Measure (Ctx.Carrier X)) := by
  rfl

/-- Evaluation of `MeasureTheory.coneIntegralPair`. -/
@[simp]
theorem coneIntegralPair_apply (B : IntegrableCone Ctx) (X : Ctx.Obj)
    (p :
      Order.ConeProd (MeasurablePath B.toMeasurableCone X)
        (FiniteMeasureCone (Ctx.Carrier X))) :
    coneIntegralPair B X p =
      B.coneIntegral p.fst (p.snd.toFiniteMeasure : Measure (Ctx.Carrier X)) := by
  rfl

/-- Additivity of `MeasureTheory.coneIntegralPair` in the path argument. -/
theorem coneIntegralPair_add_left (B : IntegrableCone Ctx) (X : Ctx.Obj)
    (β₁ β₂ : MeasurablePath B.toMeasurableCone X) (μ : FiniteMeasureCone (Ctx.Carrier X)) :
    coneIntegralPair B X ⟨β₁ + β₂, μ⟩ =
      coneIntegralPair B X ⟨β₁, μ⟩ + coneIntegralPair B X ⟨β₂, μ⟩ :=
  B.coneIntegral_add β₁ β₂ (μ.toFiniteMeasure : Measure (Ctx.Carrier X))

/-- Positive `ℝ≥0`-homogeneity of `MeasureTheory.coneIntegralPair` in the path argument. -/
theorem coneIntegralPair_smul_left (B : IntegrableCone Ctx) (X : Ctx.Obj) (a : ℝ≥0)
    (β : MeasurablePath B.toMeasurableCone X) (μ : FiniteMeasureCone (Ctx.Carrier X)) :
    coneIntegralPair B X ⟨a • β, μ⟩ = a • coneIntegralPair B X ⟨β, μ⟩ :=
  B.coneIntegral_smul a β (μ.toFiniteMeasure : Measure (Ctx.Carrier X))

/-- Additivity of `MeasureTheory.coneIntegralPair` in the finite-measure argument. -/
theorem coneIntegralPair_add_right (B : IntegrableCone Ctx) (X : Ctx.Obj)
    (β : MeasurablePath B.toMeasurableCone X) (μ₁ μ₂ : FiniteMeasureCone (Ctx.Carrier X)) :
    coneIntegralPair B X ⟨β, μ₁ + μ₂⟩ =
      coneIntegralPair B X ⟨β, μ₁⟩ + coneIntegralPair B X ⟨β, μ₂⟩ := by
  simp only [coneIntegralPair_apply, FiniteMeasureCone.toFiniteMeasure_add,
    FiniteMeasure.toMeasure_add]
  exact B.coneIntegral_add_measure β (μ₁.toFiniteMeasure : Measure (Ctx.Carrier X))
    (μ₂.toFiniteMeasure : Measure (Ctx.Carrier X))

/-- Positive `ℝ≥0`-homogeneity of `MeasureTheory.coneIntegralPair` in the finite-measure
argument. -/
theorem coneIntegralPair_smul_right (B : IntegrableCone Ctx) (X : Ctx.Obj) (a : ℝ≥0)
    (β : MeasurablePath B.toMeasurableCone X) (μ : FiniteMeasureCone (Ctx.Carrier X)) :
    coneIntegralPair B X ⟨β, a • μ⟩ = a • coneIntegralPair B X ⟨β, μ⟩ := by
  simp only [coneIntegralPair_apply, FiniteMeasureCone.toFiniteMeasure_smul,
    FiniteMeasure.toMeasure_smul]
  exact B.coneIntegral_smul_measure a β (μ.toFiniteMeasure : Measure (Ctx.Carrier X))

/-- Cone integration is $\omega$-continuous in the measurable path argument. -/
theorem isOmegaContinuous_coneIntegral_left (B : IntegrableCone Ctx) (X : Ctx.Obj)
    (μ : Measure (Ctx.Carrier X)) [IsFiniteMeasure μ] :
    Order.IsOmegaContinuous
      (fun β : MeasurablePath B.toMeasurableCone X ↦ B.coneIntegral β μ) := by
  rw [Order.isOmegaContinuous_cone_iff]
  have hmono :
      Monotone (fun β : MeasurablePath B.toMeasurableCone X ↦ B.coneIntegral β μ) := by
    intro β₁ β₂ hβ
    rcases (Order.Precone.le_iff_exists_add β₁ β₂).mp hβ with ⟨η, rfl⟩
    have hadd := B.coneIntegral_add β₁ η μ
    have heq :
        (⟨fun r ↦ β₁ r + η r, β₁.isMeasurablePath.add η.isMeasurablePath⟩ :
          MeasurablePath B.toMeasurableCone X) = β₁ + η := rfl
    rw [heq] at hadd; dsimp only; rw [hadd]
    exact Order.Precone.le_add_right _ _
  refine ⟨hmono, fun u hu hbdd β hs ↦ ?_⟩
  rcases Order.isConeBounded_iff.mp hbdd with ⟨c, hc⟩
  let v : ℕ → B := fun n ↦ B.coneIntegral (u n) μ
  have hv : Monotone v := fun _ _ hmn ↦ hmono (hu hmn)
  have hvbdd : Order.IsConeBounded (Set.range v) := by
    refine Order.isConeBounded_iff.mpr ⟨c * (μ Set.univ).toNNReal, ?_⟩
    rintro _ ⟨n, rfl⟩
    exact (B.coneNorm_coneIntegral_le (u n) μ).trans
      (mul_le_mul_of_nonneg_right (hc _ ⟨n, rfl⟩) zero_le)
  let x : B := Order.coneSup v hv hvbdd
  have hx : IsLUB (Set.range v) x := Order.isLUB_coneSup v hv hvbdd
  have hbeq : B.coneIntegral β μ = x := by
    refine B.coneIntegral_eq_of_hasConeIntegral (hasConeIntegral_iff.mpr fun m hm ↦ ?_)
    have hm_pt : ∀ r : Ctx.Carrier X,
        (m default (β r) : ℝ≥0∞) = ⨆ n, (m default (u n r) : ℝ≥0∞) := fun r ↦ by
      have hmlub := Order.isOmegaContinuous_iff_isLUB.mp (m default).omegaContinuous
        (fun _ _ hmn ↦ hu hmn r) ((MeasurablePath.isLUB_iff hu).mp hs r)
      have hbdd_r : BddAbove (Set.range fun n ↦ m default (u n r)) :=
        ⟨m default (β r), by rintro _ ⟨n, rfl⟩; exact hmlub.1 ⟨n, rfl⟩⟩
      have hsup_r : m default (β r) = ⨆ n, m default (u n r) := by
        simpa [Function.comp_def] using hmlub.ciSup_eq.symm
      rw [hsup_r, ENNReal.coe_iSup hbdd_r]
    have hx_lub := Order.isOmegaContinuous_iff_isLUB.mp (m default).omegaContinuous hv hx
    have hx_bdd : BddAbove (Set.range fun n ↦ m default (v n)) :=
      ⟨m default x, by rintro _ ⟨n, rfl⟩; exact hx_lub.1 ⟨n, rfl⟩⟩
    have hsup_x : m default x = ⨆ n, m default (v n) := by
      simpa [Function.comp_def] using hx_lub.ciSup_eq.symm
    calc
      (m default x : ℝ≥0∞) = ((⨆ n, m default (v n) : ℝ≥0) : ℝ≥0∞) := by rw [hsup_x]
      _ = ⨆ n, (m default (v n) : ℝ≥0∞) := ENNReal.coe_iSup hx_bdd
      _ = ⨆ n, ∫⁻ r, (m default (u n r) : ℝ≥0∞) ∂μ := by
        congr 1; funext n; exact B.test_coneIntegral (u n) μ hm
      _ = ∫⁻ r, (⨆ n, (m default (u n r) : ℝ≥0∞)) ∂μ :=
        (lintegral_iSup (fun n ↦ ((u n).measurable_test_comp hm).coe_nnreal_ennreal)
          (fun _ _ hmn r ↦ ENNReal.coe_le_coe.mpr ((m default).monotone (hu hmn r)))).symm
      _ = ∫⁻ r, (m default (β r) : ℝ≥0∞) ∂μ := lintegral_congr fun r ↦ (hm_pt r).symm
  rwa [hbeq]

private theorem lintegral_simpleFunc_iSup_of_isLUB {Ω : Type*} [MeasurableSpace Ω]
    {u : ℕ → FiniteMeasureCone Ω} (hu : Monotone u) {μ : FiniteMeasureCone Ω}
    (hs : IsLUB (Set.range u) μ) (g : SimpleFunc Ω ℝ≥0∞) :
    g.lintegral (μ.toFiniteMeasure : Measure Ω) =
      ⨆ n, g.lintegral ((u n).toFiniteMeasure : Measure Ω) := by
  simp only [SimpleFunc.lintegral]
  have hterm : ∀ x ∈ g.range,
      x * (μ.toFiniteMeasure : Measure Ω) (g ⁻¹' {x}) =
        ⨆ n, x * ((u n).toFiniteMeasure : Measure Ω) (g ⁻¹' {x}) := fun x _ ↦ by
    rw [(FiniteMeasureCone.isLUB_iff hu).mp hs (g ⁻¹' {x}) (g.measurableSet_preimage {x}),
      ENNReal.mul_iSup]
  rw [Finset.sum_congr rfl hterm]
  exact ENNReal.finsetSum_iSup_of_monotone fun x _ _ hmn ↦
    mul_le_mul_of_nonneg_left ((FiniteMeasureCone.le_iff.mp (hu hmn)) (g ⁻¹' {x})) zero_le

private theorem lintegral_iSup_of_isLUB_finiteMeasureCone {Ω : Type*} [MeasurableSpace Ω]
    {u : ℕ → FiniteMeasureCone Ω} (hu : Monotone u) {μ : FiniteMeasureCone Ω}
    (hs : IsLUB (Set.range u) μ) {f : Ω → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ r, f r ∂(μ.toFiniteMeasure : Measure Ω) =
      ⨆ n, ∫⁻ r, f r ∂((u n).toFiniteMeasure : Measure Ω) := by
  calc
    ∫⁻ r, f r ∂(μ.toFiniteMeasure : Measure Ω)
      = ⨆ k, (SimpleFunc.eapprox f k).lintegral (μ.toFiniteMeasure : Measure Ω) :=
        lintegral_eq_iSup_eapprox_lintegral hf
    _ = ⨆ k, ⨆ n, (SimpleFunc.eapprox f k).lintegral ((u n).toFiniteMeasure : Measure Ω) := by
        congr 1; funext k; exact lintegral_simpleFunc_iSup_of_isLUB hu hs (SimpleFunc.eapprox f k)
    _ = ⨆ n, ⨆ k, (SimpleFunc.eapprox f k).lintegral ((u n).toFiniteMeasure : Measure Ω) :=
        iSup_comm
    _ = ⨆ n, ∫⁻ r, f r ∂((u n).toFiniteMeasure : Measure Ω) := by
        congr 1; funext n; exact (lintegral_eq_iSup_eapprox_lintegral hf).symm

/-- Cone integration is $\omega$-continuous in the finite-measure argument. -/
theorem isOmegaContinuous_coneIntegral_right (B : IntegrableCone Ctx) (X : Ctx.Obj)
    (β : MeasurablePath B.toMeasurableCone X) :
    Order.IsOmegaContinuous
      (fun μ : FiniteMeasureCone (Ctx.Carrier X) ↦
        B.coneIntegral β (μ.toFiniteMeasure : Measure (Ctx.Carrier X))) := by
  rw [Order.isOmegaContinuous_cone_iff]
  have hmono :
      Monotone (fun μ : FiniteMeasureCone (Ctx.Carrier X) ↦
        B.coneIntegral β (μ.toFiniteMeasure : Measure (Ctx.Carrier X))) := by
    intro μ₁ μ₂ hμ
    rcases (Order.Precone.le_iff_exists_add μ₁ μ₂).mp hμ with ⟨ν, rfl⟩
    have hadd := coneIntegralPair_add_right B X β μ₁ ν
    change coneIntegralPair B X ⟨β, μ₁⟩ ≤ coneIntegralPair B X ⟨β, μ₁ + ν⟩
    rw [hadd]
    exact Order.Precone.le_add_right _ _
  refine ⟨hmono, fun u hu hbdd μ hs ↦ ?_⟩
  rcases Order.isConeBounded_iff.mp hbdd with ⟨c, hc⟩
  let v : ℕ → B := fun n ↦ B.coneIntegral β ((u n).toFiniteMeasure : Measure (Ctx.Carrier X))
  have hv : Monotone v := fun _ _ hmn ↦ hmono (hu hmn)
  have hvbdd : Order.IsConeBounded (Set.range v) := by
    refine Order.isConeBounded_iff.mpr ⟨β.pathNorm * c, ?_⟩
    rintro _ ⟨n, rfl⟩
    refine (B.coneNorm_coneIntegral_le β
      ((u n).toFiniteMeasure : Measure (Ctx.Carrier X))).trans ?_
    have hun : (((u n).toFiniteMeasure : Measure (Ctx.Carrier X)) Set.univ).toNNReal ≤ c := by
      have hm_eq : (((u n).toFiniteMeasure : Measure (Ctx.Carrier X)) Set.univ).toNNReal =
          coneNorm (u n) := by
        rw [← FiniteMeasure.ennreal_mass, ENNReal.toNNReal_coe]; rfl
      exact hm_eq ▸ hc _ ⟨n, rfl⟩
    exact mul_le_mul_of_nonneg_left hun zero_le
  let x : B := Order.coneSup v hv hvbdd
  have hx : IsLUB (Set.range v) x := Order.isLUB_coneSup v hv hvbdd
  have hbeq : B.coneIntegral β (μ.toFiniteMeasure : Measure (Ctx.Carrier X)) = x := by
    refine B.coneIntegral_eq_of_hasConeIntegral (hasConeIntegral_iff.mpr fun m hm ↦ ?_)
    have hx_lub := Order.isOmegaContinuous_iff_isLUB.mp (m default).omegaContinuous hv hx
    have hx_bdd : BddAbove (Set.range fun n ↦ m default (v n)) :=
      ⟨m default x, by rintro _ ⟨n, rfl⟩; exact hx_lub.1 ⟨n, rfl⟩⟩
    have hsup_x : m default x = ⨆ n, m default (v n) := by
      simpa [Function.comp_def] using hx_lub.ciSup_eq.symm
    calc
      (m default x : ℝ≥0∞) = ((⨆ n, m default (v n) : ℝ≥0) : ℝ≥0∞) := by rw [hsup_x]
      _ = ⨆ n, (m default (v n) : ℝ≥0∞) := ENNReal.coe_iSup hx_bdd
      _ = ⨆ n, ∫⁻ r, (m default (β r) : ℝ≥0∞)
            ∂((u n).toFiniteMeasure : Measure (Ctx.Carrier X)) := by
        congr 1; funext n
        exact B.test_coneIntegral β ((u n).toFiniteMeasure : Measure (Ctx.Carrier X)) hm
      _ = ∫⁻ r, (m default (β r) : ℝ≥0∞) ∂(μ.toFiniteMeasure : Measure (Ctx.Carrier X)) :=
        (lintegral_iSup_of_isLUB_finiteMeasureCone hu hs
          (β.measurable_test_comp hm).coe_nnreal_ennreal).symm
  rwa [hbeq]

/-- Joint $\omega$-continuity of `MeasureTheory.coneIntegralPair` on `Order.ConeProd`, deduced
from separate $\omega$-continuity via `Order.isOmegaContinuous_of_separate_coneProd`. -/
theorem isOmegaContinuous_coneIntegralPair (B : IntegrableCone Ctx) (X : Ctx.Obj) :
    Order.IsOmegaContinuous (coneIntegralPair B X) := by
  let P := MeasurablePath B.toMeasurableCone X
  let Q := FiniteMeasureCone (Ctx.Carrier X)
  let g : { p : Order.ConeProd P Q // p.fst ∈ (Set.univ : Set P) ∧ p.snd ∈ (Set.univ : Set Q) } →
      B := fun p ↦ coneIntegralPair B X p.1
  let eP : (Set.univ : Set P) ≃o P :=
    { toFun := Subtype.val
      invFun := fun x ↦ ⟨x, trivial⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_rel_iff' := Iff.rfl }
  let eQ : (Set.univ : Set Q) ≃o Q :=
    { toFun := Subtype.val
      invFun := fun y ↦ ⟨y, trivial⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_rel_iff' := Iff.rfl }
  let eU : Order.ConeProd P Q ≃o
      { p : Order.ConeProd P Q // p.fst ∈ (Set.univ : Set P) ∧ p.snd ∈ (Set.univ : Set Q) } :=
    { toFun := fun p ↦ ⟨p, trivial, trivial⟩
      invFun := Subtype.val
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_rel_iff' := Iff.rfl }
  have heP : Order.IsOmegaContinuous (fun x : (Set.univ : Set P) ↦ eP x) := by
    rw [Order.isOmegaContinuous_iff_isLUB]; intro u s _ hs
    simpa [Set.range_comp] using (OrderIso.isLUB_image' (f := eP)).mpr hs
  have heQ : Order.IsOmegaContinuous (fun y : (Set.univ : Set Q) ↦ eQ y) := by
    rw [Order.isOmegaContinuous_iff_isLUB]; intro u s _ hs
    simpa [Set.range_comp] using (OrderIso.isLUB_image' (f := eQ)).mpr hs
  have heU : Order.IsOmegaContinuous (fun p : Order.ConeProd P Q ↦ eU p) := by
    rw [Order.isOmegaContinuous_iff_isLUB]; intro u s _ hs
    simpa [Set.range_comp] using (OrderIso.isLUB_image' (f := eU)).mpr hs
  have hg : Order.IsOmegaContinuous g := by
    refine Order.isOmegaContinuous_of_separate_coneProd g ?_ ?_
    · intro y
      have hleft := isOmegaContinuous_coneIntegral_left B X
        (y.1.toFiniteMeasure : Measure (Ctx.Carrier X))
      have hcomp :
          (fun x : (Set.univ : Set P) ↦ g ⟨⟨x.1, y.1⟩, x.2, y.2⟩) =
            (fun β : P ↦ B.coneIntegral β (y.1.toFiniteMeasure : Measure (Ctx.Carrier X))) ∘
              (fun x : (Set.univ : Set P) ↦ eP x) := rfl
      rw [hcomp]
      exact hleft.comp heP
    · intro x
      have hright := isOmegaContinuous_coneIntegral_right B X x.1
      have hcomp :
          (fun y : (Set.univ : Set Q) ↦ g ⟨⟨x.1, y.1⟩, x.2, y.2⟩) =
            (fun μ : Q ↦ B.coneIntegral x.1 (μ.toFiniteMeasure : Measure (Ctx.Carrier X))) ∘
              (fun y : (Set.univ : Set Q) ↦ eQ y) := rfl
      rw [hcomp]
      exact hright.comp heQ
  exact hg.comp heU

/-- Integrating a measurable path of paths `η` against a measurable path of finite measures `κ`
produces a measurable path in `B`. -/
theorem isMeasurablePath_coneIntegral (B : IntegrableCone Ctx) {X Y : Ctx.Obj}
    (η : MeasurablePath (pathMeasurableCone Ctx X B.toMeasurableCone) Y)
    (κ : MeasurablePath (finiteMeasureMeasurableCone Ctx (Ctx.Carrier X)) Y) :
    IsMeasurablePath B.toMeasurableCone Y
      (fun s ↦ B.coneIntegral (η s) ((κ s).toFiniteMeasure : Measure (Ctx.Carrier X))) := by
  let η' : Ctx.Carrier Y → MeasurablePath B.toMeasurableCone X := fun s ↦ η s
  refine isMeasurablePath_iff.mpr ⟨Order.isConeBounded_iff.mpr ⟨η.pathNorm * κ.pathNorm, ?_⟩,
    fun Y' m hm ↦ ?_⟩
  · rintro _ ⟨s, rfl⟩
    refine (B.coneNorm_coneIntegral_le (η s)
      ((κ s).toFiniteMeasure : Measure (Ctx.Carrier X))).trans ?_
    have hκ : (((κ s).toFiniteMeasure : Measure (Ctx.Carrier X)) Set.univ).toNNReal ≤
        κ.pathNorm := by
      have hm_eq : (((κ s).toFiniteMeasure : Measure (Ctx.Carrier X)) Set.univ).toNNReal =
          coneNorm (κ s) := by
        rw [← FiniteMeasure.ennreal_mass, ENNReal.toNNReal_coe]; rfl
      exact hm_eq ▸ κ.coneNorm_apply_le_pathNorm s
    exact mul_le_mul (η.coneNorm_apply_le_pathNorm s) hκ zero_le zero_le
  · let e := Ctx.prodEquiv Y' Y
    let κ' : MeasurablePath (finiteMeasureMeasurableCone Ctx (Ctx.Carrier X)) (Ctx.prod Y' Y) :=
      κ.precomp (fun z ↦ (e z).2) (measurable_snd.comp e.measurable)
    let η_flat : MeasurablePath B.toMeasurableCone (Ctx.prod Y X) :=
      pathFlattenHom B.toMeasurableCone Y X η
    let φ : Ctx.Carrier (Ctx.prod Y' Y) × Ctx.Carrier X → ℝ≥0 :=
      fun q ↦ m (e q.1).1 (η' (e q.1).2 q.2)
    have hφ : Measurable φ := by
      let g : Ctx.Carrier (Ctx.prod Y' Y) × Ctx.Carrier X →
          Ctx.Carrier Y' × Ctx.Carrier (Ctx.prod Y X) :=
        fun q ↦ ((e q.1).1, (Ctx.prodEquiv Y X).symm ((e q.1).2, q.2))
      have hg : Measurable g :=
        (measurable_fst.comp (e.measurable.comp measurable_fst)).prodMk
          ((Ctx.prodEquiv Y X).symm.measurable.comp
            ((measurable_snd.comp (e.measurable.comp measurable_fst)).prodMk measurable_snd))
      have heq : φ = fun q ↦ m (g q).1 (η_flat (g q).2) := by
        funext q; dsimp only [φ, g, η_flat, η']
        rw [pathFlattenHom_apply B.toMeasurableCone Y X η, (Ctx.prodEquiv Y X).apply_symm_apply]
      rw [heq]
      exact (η_flat.isMeasurablePath.measurable_pair hm).comp hg
    have hlint := measurable_toNNReal_lintegral_finiteMeasurePath φ hφ κ'
    have heq_main :
        (fun p : Ctx.Carrier Y' × Ctx.Carrier Y ↦
          m p.1 (B.coneIntegral (η p.2) ((κ p.2).toFiniteMeasure : Measure (Ctx.Carrier X)))) =
          (fun z : Ctx.Carrier (Ctx.prod Y' Y) ↦
            (∫⁻ r, (φ (z, r) : ℝ≥0∞) ∂(κ' z).toFiniteMeasure).toNNReal) ∘ e.symm := by
      funext p
      have hm0 : (fun (_ : Ctx.Carrier Ctx.zero) ↦ m p.1) ∈ B.ms.tests Ctx.zero :=
        B.ms.comp_mem hm measurable_const
      have htest := B.test_coneIntegral (η p.2)
        ((κ p.2).toFiniteMeasure : Measure (Ctx.Carrier X)) hm0
      have htest_nn :
          m p.1 (B.coneIntegral (η p.2) ((κ p.2).toFiniteMeasure : Measure (Ctx.Carrier X))) =
            (∫⁻ r, (m p.1 (η' p.2 r) : ℝ≥0∞)
              ∂((κ p.2).toFiniteMeasure : Measure (Ctx.Carrier X))).toNNReal := by
        rw [← ENNReal.toNNReal_coe (r := m p.1 _)]; exact congrArg ENNReal.toNNReal htest
      rw [htest_nn]
      dsimp only [Function.comp_apply, κ', MeasurablePath.precomp_apply, φ, η']
      rw [e.apply_symm_apply]
    rw [heq_main]
    exact hlint.comp e.symm.measurable

/-- The measurable path in `B` obtained by integrating a measurable path of paths `η` against a
measurable path of finite measures `κ`. -/
noncomputable def measurablePathConeIntegral (B : IntegrableCone Ctx) {X Y : Ctx.Obj}
    (η : MeasurablePath (pathMeasurableCone Ctx X B.toMeasurableCone) Y)
    (κ : MeasurablePath (finiteMeasureMeasurableCone Ctx (Ctx.Carrier X)) Y) :
    MeasurablePath B.toMeasurableCone Y where
  toFun s := B.coneIntegral (η s) ((κ s).toFiniteMeasure : Measure (Ctx.Carrier X))
  isMeasurablePath' := isMeasurablePath_coneIntegral B η κ

/-- Unfolding identity for `MeasureTheory.measurablePathConeIntegral`. -/
theorem measurablePathConeIntegral_def (B : IntegrableCone Ctx) {X Y : Ctx.Obj}
    (η : MeasurablePath (pathMeasurableCone Ctx X B.toMeasurableCone) Y)
    (κ : MeasurablePath (finiteMeasureMeasurableCone Ctx (Ctx.Carrier X)) Y) :
    measurablePathConeIntegral B η κ =
      ⟨fun s ↦ B.coneIntegral (η s) ((κ s).toFiniteMeasure : Measure (Ctx.Carrier X)),
        isMeasurablePath_coneIntegral B η κ⟩ := by
  rfl

/-- Evaluation of `MeasureTheory.measurablePathConeIntegral`. -/
@[simp]
theorem measurablePathConeIntegral_apply (B : IntegrableCone Ctx) {X Y : Ctx.Obj}
    (η : MeasurablePath (pathMeasurableCone Ctx X B.toMeasurableCone) Y)
    (κ : MeasurablePath (finiteMeasureMeasurableCone Ctx (Ctx.Carrier X)) Y)
    (s : Ctx.Carrier Y) :
    measurablePathConeIntegral B η κ s =
      B.coneIntegral (η s) ((κ s).toFiniteMeasure : Measure (Ctx.Carrier X)) := by
  rfl

end ConeIntegralPair

/-! ### 2. Integrable Cone of Paths -/

/-- Pointwise evaluation `s ↦ η s r` of a path of paths `η` at `r : Ctx.Carrier X` as a
measurable path `Y → B`. -/
noncomputable def MeasurablePath.evalAt {Ctx : MeasurabilityBase.{u}} {B : MeasurableCone Ctx}
    {X Y : Ctx.Obj} (r : Ctx.Carrier X)
    (η : MeasurablePath (pathMeasurableCone Ctx X B) Y) : MeasurablePath B Y :=
  DFunLike.coe (F := MeasurablePath (pathMeasurableCone Ctx Y B) X)
    (DFunLike.coe (F := MeasurableConeHom
      (pathMeasurableCone Ctx Y (pathMeasurableCone Ctx X B))
      (pathMeasurableCone Ctx X (pathMeasurableCone Ctx Y B)))
      (pathSwapIso B Y X).hom η) r

/-- Unfolding identity for `MeasureTheory.MeasurablePath.evalAt`. -/
theorem MeasurablePath.evalAt_def {Ctx : MeasurabilityBase.{u}} {B : MeasurableCone Ctx}
    {X Y : Ctx.Obj} (r : Ctx.Carrier X)
    (η : MeasurablePath (pathMeasurableCone Ctx X B) Y) :
    MeasurablePath.evalAt r η =
      DFunLike.coe (F := MeasurablePath (pathMeasurableCone Ctx Y B) X)
        (DFunLike.coe (F := MeasurableConeHom
          (pathMeasurableCone Ctx Y (pathMeasurableCone Ctx X B))
          (pathMeasurableCone Ctx X (pathMeasurableCone Ctx Y B)))
          (pathSwapIso B Y X).hom η) r := by
  rfl

/-- Evaluation of `MeasureTheory.MeasurablePath.evalAt`. -/
@[simp]
theorem MeasurablePath.evalAt_apply {Ctx : MeasurabilityBase.{u}} {B : MeasurableCone Ctx}
    {X Y : Ctx.Obj} (r : Ctx.Carrier X)
    (η : MeasurablePath (pathMeasurableCone Ctx X B) Y) (s : Ctx.Carrier Y) :
    MeasurablePath.evalAt r η s =
      DFunLike.coe (F := MeasurablePath B X)
        (DFunLike.coe (F := MeasurablePath (pathMeasurableCone Ctx X B) Y) η s) r :=
  pathSwapIso_hom_apply B Y X η r s

private theorem hasConeIntegral_path (Ctx : MeasurabilityBase.{u}) (X : Ctx.Obj)
    (B : IntegrableCone Ctx) {Y : Ctx.Obj}
    (η : MeasurablePath (pathMeasurableCone Ctx X B.toMeasurableCone) Y)
    (ν : Measure (Ctx.Carrier Y)) [IsFiniteMeasure ν] :
    HasConeIntegral (pathMeasurableCone Ctx X B.toMeasurableCone) η ν
      (measurablePathConeIntegral B
        (DFunLike.coe (F := MeasurableConeHom
          (pathMeasurableCone Ctx Y (pathMeasurableCone Ctx X B.toMeasurableCone))
          (pathMeasurableCone Ctx X (pathMeasurableCone Ctx Y B.toMeasurableCone)))
          (pathSwapIso B.toMeasurableCone Y X).hom η)
        (MeasurablePath.const (finiteMeasureMeasurableCone Ctx (Ctx.Carrier Y)) X
          (FiniteMeasureCone.of ⟨ν, inferInstance⟩))) := by
  let νc := FiniteMeasureCone.of ⟨ν, inferInstance⟩
  let κ := MeasurablePath.const (finiteMeasureMeasurableCone Ctx (Ctx.Carrier Y)) X νc
  let η' := DFunLike.coe (F := MeasurableConeHom
    (pathMeasurableCone Ctx Y (pathMeasurableCone Ctx X B.toMeasurableCone))
    (pathMeasurableCone Ctx X (pathMeasurableCone Ctx Y B.toMeasurableCone)))
    (pathSwapIso B.toMeasurableCone Y X).hom η
  let β := measurablePathConeIntegral B η' κ
  refine hasConeIntegral_iff.mpr fun p hp ↦ ?_
  change p ∈ (pathMeasurableCone Ctx X B.toMeasurableCone).ms.tests Ctx.zero at hp
  rw [pathMeasurableCone_tests] at hp
  rcases hp with ⟨φ, hφ, m, hm, rfl⟩
  let r₀ : Ctx.Carrier X := φ default
  have hβr : β r₀ = B.coneIntegral (MeasurablePath.evalAt r₀ η) ν :=
    measurablePathConeIntegral_apply B η' κ r₀
  change ((pathTest φ hφ m hm default β : ℝ≥0) : ℝ≥0∞) =
    ∫⁻ s, ((pathTest φ hφ m hm default (η s) : ℝ≥0) : ℝ≥0∞) ∂ν
  rw [pathTest_apply φ hφ m hm default β, hβr,
    B.test_coneIntegral (MeasurablePath.evalAt r₀ η) ν hm]
  exact lintegral_congr fun s ↦ by
    rw [pathTest_apply φ hφ m hm default (η s), MeasurablePath.evalAt_apply]

/-- For any `X : Ctx.Obj` and integrable cone `B`, `pathMeasurableCone Ctx X B.toMeasurableCone`
is an integrable cone whose integrals are computed pointwise. -/
theorem isIntegrableCone_path (Ctx : MeasurabilityBase.{u}) (X : Ctx.Obj)
    (B : IntegrableCone Ctx) :
    IsIntegrableCone (pathMeasurableCone Ctx X B.toMeasurableCone) :=
  isIntegrableCone_iff.mpr fun _ η ν _ ↦ ⟨_, hasConeIntegral_path Ctx X B η ν⟩

/-- The integrable cone of paths `Cpath X B` over a measurability context `Ctx`. -/
@[expose]
noncomputable def pathIntegrableCone (Ctx : MeasurabilityBase.{u}) (X : Ctx.Obj)
    (B : IntegrableCone Ctx) : IntegrableCone Ctx :=
  IntegrableCone.of (pathMeasurableCone Ctx X B.toMeasurableCone) (isIntegrableCone_path Ctx X B)

/-- Unfolding identity for `MeasureTheory.pathIntegrableCone`. -/
theorem pathIntegrableCone_def (Ctx : MeasurabilityBase.{u}) (X : Ctx.Obj)
    (B : IntegrableCone Ctx) :
    pathIntegrableCone Ctx X B =
      IntegrableCone.of (pathMeasurableCone Ctx X B.toMeasurableCone)
        (isIntegrableCone_path Ctx X B) := by
  rfl

/-- The underlying type of `MeasureTheory.pathIntegrableCone Ctx X B` is
`MeasureTheory.MeasurablePath B.toMeasurableCone X`. -/
theorem pathIntegrableCone_carrier (Ctx : MeasurabilityBase.{u}) (X : Ctx.Obj)
    (B : IntegrableCone Ctx) :
    (pathIntegrableCone Ctx X B : Type u) = MeasurablePath B.toMeasurableCone X := by
  rfl

/-- The underlying measurable cone of `MeasureTheory.pathIntegrableCone Ctx X B`. -/
@[simp]
theorem pathIntegrableCone_toMeasurableCone (Ctx : MeasurabilityBase.{u}) (X : Ctx.Obj)
    (B : IntegrableCone Ctx) :
    (pathIntegrableCone Ctx X B).toMeasurableCone =
      pathMeasurableCone Ctx X B.toMeasurableCone := by
  rfl

/-- Explicit pointwise formula for cone integration in `MeasureTheory.pathIntegrableCone`. -/
theorem pathIntegrableCone_coneIntegral_apply (Ctx : MeasurabilityBase.{u}) (X : Ctx.Obj)
    (B : IntegrableCone Ctx) {Y : Ctx.Obj}
    (η : MeasurablePath (pathMeasurableCone Ctx X B.toMeasurableCone) Y)
    (ν : Measure (Ctx.Carrier Y)) [IsFiniteMeasure ν] (r : Ctx.Carrier X) :
    DFunLike.coe (F := MeasurablePath B.toMeasurableCone X)
      ((pathIntegrableCone Ctx X B).coneIntegral η ν) r =
      B.coneIntegral (MeasurablePath.evalAt r η) ν := by
  rw [(pathIntegrableCone Ctx X B).coneIntegral_eq_of_hasConeIntegral
    (hasConeIntegral_path Ctx X B η ν)]
  rfl

private theorem pathIntegrableCone_coneIntegral_coe_apply (Ctx : MeasurabilityBase.{u})
    (X : Ctx.Obj) (B : IntegrableCone Ctx) {Y : Ctx.Obj}
    (η : MeasurablePath (pathIntegrableCone Ctx X B).toMeasurableCone Y)
    (ν : Measure (Ctx.Carrier Y)) [IsFiniteMeasure ν] (r : Ctx.Carrier X) :
    DFunLike.coe (F := MeasurablePath B.toMeasurableCone X)
      ((pathIntegrableCone Ctx X B).coneIntegral η ν) r =
      B.coneIntegral (MeasurablePath.evalAt r
        (⟨η, η.isMeasurablePath⟩ :
          MeasurablePath (pathMeasurableCone Ctx X B.toMeasurableCone) Y)) ν :=
  pathIntegrableCone_coneIntegral_apply Ctx X B ⟨η, η.isMeasurablePath⟩ ν r

/-! ### 3. Path Bifunctor `Ctx.Objᵒᵖ ⥤ IntegrableCone Ctx ⥤ IntegrableCone Ctx` -/

private noncomputable def pathPostcompMeasurableHom {Ctx : MeasurabilityBase.{u}}
    {B C : MeasurableCone Ctx} (f : MeasurableConeHom B C) (X : Ctx.Obj) :
    MeasurableConeHom (pathMeasurableCone Ctx X B) (pathMeasurableCone Ctx X C) where
  toFun (β : MeasurablePath B X) := f.mapPath β
  map_add' (β₁ β₂ : MeasurablePath B X) := MeasurablePath.ext fun r ↦ f.map_add (β₁ r) (β₂ r)
  map_smul' a (β : MeasurablePath B X) := MeasurablePath.ext fun r ↦ f.map_smul a (β r)
  omegaContinuous' := by
    change Order.IsOmegaContinuous (fun β : MeasurablePath B X ↦ f.mapPath β)
    rw [Order.isOmegaContinuous_cone_iff (P := MeasurablePath B X) (Q := MeasurablePath C X)]
    refine ⟨fun β₁ β₂ hβ r ↦ f.monotone (hβ r), fun u hu _ β hs ↦ ?_⟩
    have hfu : Monotone fun n ↦ f.mapPath (u n) := fun _ _ hmn r ↦ f.monotone (hu hmn r)
    exact (MeasurablePath.isLUB_iff hfu).mpr fun r ↦
      Order.isOmegaContinuous_iff_isLUB.mp f.omegaContinuous
        (fun _ _ hmn ↦ hu hmn r) ((MeasurablePath.isLUB_iff hu).mp hs r)
  coneNorm_le' (β : MeasurablePath B X) :=
    MeasurablePath.pathNorm_le_of_forall fun r ↦
      (f.coneNorm_le (β r)).trans (β.coneNorm_apply_le_pathNorm r)
  map_measurablePath' Y' Φ hΦ := by
    let Φ' : MeasurablePath (pathMeasurableCone Ctx X B) Y' := ⟨Φ, hΦ⟩
    refine isMeasurablePath_iff.mpr ⟨Order.isConeBounded_iff.mpr ⟨Φ'.pathNorm, ?_⟩,
      fun Y'' p hp ↦ ?_⟩
    · rintro _ ⟨s', rfl⟩
      refine MeasurablePath.pathNorm_le_of_forall fun r ↦ ?_
      let Φs' : MeasurablePath B X := Φ' s'
      exact (f.coneNorm_le (Φs' r)).trans
        ((Φs'.coneNorm_apply_le_pathNorm r).trans (Φ'.coneNorm_apply_le_pathNorm s'))
    · change p ∈ (pathMeasurableCone Ctx X C).ms.tests Y'' at hp
      rw [pathMeasurableCone_tests] at hp
      rcases hp with ⟨ρ, hρ, m, hm, rfl⟩
      let η_flat : MeasurablePath C (Ctx.prod Y' X) := f.mapPath (pathFlattenHom B Y' X Φ')
      let g : Ctx.Carrier Y'' × Ctx.Carrier Y' →
          Ctx.Carrier Y'' × Ctx.Carrier (Ctx.prod Y' X) :=
        fun q ↦ (q.1, (Ctx.prodEquiv Y' X).symm (q.2, ρ q.1))
      have hg : Measurable g :=
        measurable_fst.prodMk
          ((Ctx.prodEquiv Y' X).symm.measurable.comp
            (measurable_snd.prodMk (hρ.comp measurable_fst)))
      have heq :
          (fun q : Ctx.Carrier Y'' × Ctx.Carrier Y' ↦
            pathTest ρ hρ m hm q.1 (f.mapPath (Φ q.2))) =
            fun q ↦ m (g q).1 (η_flat (g q).2) := by
        funext q
        let Φq : MeasurablePath B X := Φ q.2
        have h1 : pathTest ρ hρ m hm q.1 (f.mapPath (Φ q.2)) = m q.1 (f (Φq (ρ q.1))) := by
          rw [pathTest_apply]
          exact congrArg (m q.1) (f.mapPath_apply Φq (ρ q.1))
        have h2 : m q.1 (f (Φq (ρ q.1))) = m (g q).1 (η_flat (g q).2) := by
          have hfa := f.mapPath_apply (pathFlattenHom B Y' X Φ')
            ((Ctx.prodEquiv Y' X).symm (q.2, ρ q.1))
          have hfl := pathFlattenHom_apply B Y' X Φ'
            ((Ctx.prodEquiv Y' X).symm (q.2, ρ q.1))
          rw [(Ctx.prodEquiv Y' X).apply_symm_apply] at hfl
          exact congrArg (m q.1) (congrArg f hfl.symm |>.trans hfa.symm)
        exact h1.trans h2
      change Measurable fun q : Ctx.Carrier Y'' × Ctx.Carrier Y' ↦
        pathTest ρ hρ m hm q.1 (f.mapPath (Φ q.2))
      rw [heq]
      exact (η_flat.isMeasurablePath.measurable_pair hm).comp hg

private theorem pathPostcompMeasurableHom_apply {Ctx : MeasurabilityBase.{u}}
    {B C : MeasurableCone Ctx} (f : MeasurableConeHom B C) (X : Ctx.Obj)
    (β : pathMeasurableCone Ctx X B) (r : Ctx.Carrier X) :
    DFunLike.coe (F := MeasurablePath C X) (pathPostcompMeasurableHom f X β) r =
      f (DFunLike.coe (F := MeasurablePath B X) β r) :=
  rfl

/-- Lift a measurable map `φ : Ctx.Carrier Y → Ctx.Carrier X` and an integrable cone morphism
`f : IntegrableConeHom B C` to `IntegrableConeHom (pathIntegrableCone Ctx X B)
(pathIntegrableCone Ctx Y C)` via `β ↦ f ∘ β ∘ φ`. -/
noncomputable def pathFunctorHom {Ctx : MeasurabilityBase.{u}}
    {X Y : Ctx.Obj} (φ : Ctx.Carrier Y → Ctx.Carrier X) (hφ : Measurable φ)
    {B C : IntegrableCone Ctx} (f : IntegrableConeHom B C) :
    IntegrableConeHom (pathIntegrableCone Ctx X B) (pathIntegrableCone Ctx Y C) where
  toMeasurableConeHom :=
    (pathPostcompMeasurableHom f.toMeasurableConeHom Y).comp
      (pathPrecompHom B.toMeasurableCone φ hφ)
  map_coneIntegral' Y' η ν' _ := by
    refine MeasurablePath.ext fun s ↦ ?_
    let η₀ : MeasurablePath (pathMeasurableCone Ctx X B.toMeasurableCone) Y' :=
      ⟨η, η.isMeasurablePath⟩
    let rhsη : MeasurablePath (pathMeasurableCone Ctx Y C.toMeasurableCone) Y' :=
      ((pathPostcompMeasurableHom f.toMeasurableConeHom Y).comp
        (pathPrecompHom B.toMeasurableCone φ hφ)).mapPath η
    have hL :
        DFunLike.coe (F := MeasurablePath C.toMeasurableCone Y)
          (((pathPostcompMeasurableHom f.toMeasurableConeHom Y).comp
            (pathPrecompHom B.toMeasurableCone φ hφ))
              ((pathIntegrableCone Ctx X B).coneIntegral η ν')) s =
          f (B.coneIntegral (MeasurablePath.evalAt (φ s) η₀) ν') := by
      let x0 : pathMeasurableCone Ctx X B.toMeasurableCone :=
        (pathIntegrableCone Ctx X B).coneIntegral η ν'
      have h0 :
          DFunLike.coe (F := MeasurablePath C.toMeasurableCone Y)
              (((pathPostcompMeasurableHom f.toMeasurableConeHom Y).comp
                (pathPrecompHom B.toMeasurableCone φ hφ)) x0) s =
            f (DFunLike.coe (F := MeasurablePath B.toMeasurableCone X) x0 (φ s)) := by
        rw [MeasurableConeHom.comp_apply, pathPostcompMeasurableHom_apply,
          pathPrecompHom_apply B.toMeasurableCone φ hφ, f.coe_toMeasurableConeHom]
      exact h0.trans (congrArg (fun y ↦ f y)
        (pathIntegrableCone_coneIntegral_coe_apply Ctx X B η ν' (φ s)))
    have hR :
        DFunLike.coe (F := MeasurablePath C.toMeasurableCone Y)
          ((pathIntegrableCone Ctx Y C).coneIntegral rhsη ν') s =
          C.coneIntegral (MeasurablePath.evalAt s rhsη) ν' :=
      pathIntegrableCone_coneIntegral_apply Ctx Y C rhsη ν' s
    have hmid :
        f (B.coneIntegral (MeasurablePath.evalAt (φ s) η₀) ν') =
          C.coneIntegral (MeasurablePath.evalAt s rhsη) ν' := by
      rw [f.map_coneIntegral]
      congr 1
      refine MeasurablePath.ext fun s' ↦ ?_
      have h1 :
          DFunLike.coe (F := MeasurablePath C.toMeasurableCone Y')
              (f.toMeasurableConeHom.mapPath (MeasurablePath.evalAt (φ s) η₀)) s' =
            f (DFunLike.coe (F := MeasurablePath B.toMeasurableCone X) (η s') (φ s)) := by
        rw [MeasurableConeHom.mapPath_apply, MeasurablePath.evalAt_apply]
        rfl
      have h2 :
          DFunLike.coe (F := MeasurablePath C.toMeasurableCone Y') (MeasurablePath.evalAt s rhsη)
              s' =
            f (DFunLike.coe (F := MeasurablePath B.toMeasurableCone X) (η s') (φ s)) := by
        rw [MeasurablePath.evalAt_apply]
        let ηs' : pathMeasurableCone Ctx X B.toMeasurableCone := η s'
        have hm1 :
            DFunLike.coe (F := MeasurablePath C.toMeasurableCone Y) (rhsη s') s =
              DFunLike.coe (F := MeasurablePath C.toMeasurableCone Y)
                (((pathPostcompMeasurableHom f.toMeasurableConeHom Y).comp
                  (pathPrecompHom B.toMeasurableCone φ hφ)) ηs') s := rfl
        rw [hm1, MeasurableConeHom.comp_apply, pathPostcompMeasurableHom_apply,
          pathPrecompHom_apply B.toMeasurableCone φ hφ]
        rfl
      exact h1.trans h2.symm
    exact hL.trans (hmid.trans hR.symm)

/-- Unfolding identity for `MeasureTheory.pathFunctorHom`. -/
theorem pathFunctorHom_def {Ctx : MeasurabilityBase.{u}}
    {X Y : Ctx.Obj} (φ : Ctx.Carrier Y → Ctx.Carrier X) (hφ : Measurable φ)
    {B C : IntegrableCone Ctx} (f : IntegrableConeHom B C)
    (β : MeasurablePath B.toMeasurableCone X) :
    DFunLike.coe (F := MeasurablePath C.toMeasurableCone Y)
        (pathFunctorHom φ hφ f β) =
      f.toMeasurableConeHom.mapPath (β.precomp φ hφ) := by
  ext s
  change f (DFunLike.coe (F := MeasurablePath B.toMeasurableCone Y)
    (pathPrecompHom B.toMeasurableCone φ hφ β) s) = f (β (φ s))
  rw [pathPrecompHom_apply B.toMeasurableCone φ hφ β s]

/-- Evaluation of `MeasureTheory.pathFunctorHom`. -/
@[simp]
theorem pathFunctorHom_apply {Ctx : MeasurabilityBase.{u}}
    {X Y : Ctx.Obj} (φ : Ctx.Carrier Y → Ctx.Carrier X) (hφ : Measurable φ)
    {B C : IntegrableCone Ctx} (f : IntegrableConeHom B C)
    (β : pathIntegrableCone Ctx X B) (s : Ctx.Carrier Y) :
    DFunLike.coe (F := MeasurablePath C.toMeasurableCone Y)
      (pathFunctorHom φ hφ f β) s =
      f (DFunLike.coe (F := MeasurablePath B.toMeasurableCone X) β (φ s)) := by
  change f (DFunLike.coe (F := MeasurablePath B.toMeasurableCone Y)
    (pathPrecompHom B.toMeasurableCone φ hφ β) s) =
    f (DFunLike.coe (F := MeasurablePath B.toMeasurableCone X) β (φ s))
  rw [pathPrecompHom_apply B.toMeasurableCone φ hφ β s]

/-- `MeasureTheory.pathFunctorHom` sends identities to the identity morphism. -/
theorem pathFunctorHom_id {Ctx : MeasurabilityBase.{u}} (X : Ctx.Obj) (B : IntegrableCone Ctx) :
    pathFunctorHom (id : Ctx.Carrier X → Ctx.Carrier X) measurable_id (IntegrableConeHom.id B) =
      IntegrableConeHom.id (pathIntegrableCone Ctx X B) := by
  ext β; refine MeasurablePath.ext fun r ↦ ?_; simp

/-- `MeasureTheory.pathFunctorHom` respects composition contravariantly in the space argument and
covariantly in the cone argument. -/
theorem pathFunctorHom_comp {Ctx : MeasurabilityBase.{u}} {X Y Z : Ctx.Obj}
    {φ : Ctx.Carrier Y → Ctx.Carrier X} (hφ : Measurable φ)
    {ψ : Ctx.Carrier Z → Ctx.Carrier Y} (hψ : Measurable ψ)
    {B C D : IntegrableCone Ctx} (f : IntegrableConeHom B C) (g : IntegrableConeHom C D) :
    pathFunctorHom (φ ∘ ψ) (hφ.comp hψ) (g.comp f) =
      (pathFunctorHom ψ hψ g).comp (pathFunctorHom φ hφ f) := by
  ext β; refine MeasurablePath.ext fun s ↦ ?_; simp

/-- The path bifunctor `Ctx.Objᵒᵖ ⥤ IntegrableCone Ctx ⥤ IntegrableCone Ctx` sending `(X, B)` to
`pathIntegrableCone Ctx X.unop B`. -/
@[expose]
noncomputable def pathIntegrableFunctor (Ctx : MeasurabilityBase.{u}) :
    Ctx.Objᵒᵖ ⥤ IntegrableCone Ctx ⥤ IntegrableCone Ctx where
  obj X :=
    { obj := fun B ↦ pathIntegrableCone Ctx X.unop B
      map := fun f ↦ pathFunctorHom (id : Ctx.Carrier X.unop → Ctx.Carrier X.unop) measurable_id f
      map_id := fun B ↦ pathFunctorHom_id X.unop B
      map_comp := fun f g ↦ pathFunctorHom_comp measurable_id measurable_id f g }
  map {X Y} φ :=
    { app := fun B ↦ pathFunctorHom φ.unop.toFun φ.unop.measurable (IntegrableConeHom.id B)
      naturality := fun {B C} f ↦ by
        refine IntegrableCone.hom_ext fun β ↦ MeasurablePath.ext fun s ↦ ?_; simp }
  map_id X := by
    ext B : 2; refine IntegrableCone.hom_ext fun β ↦ MeasurablePath.ext fun r ↦ ?_; simp
  map_comp {X Y Z} φ ψ := by
    ext B : 2; refine IntegrableCone.hom_ext fun β ↦ MeasurablePath.ext fun t ↦ ?_; simp

/-- Unfolding identity for `MeasureTheory.pathIntegrableFunctor`. -/
theorem pathIntegrableFunctor_def (Ctx : MeasurabilityBase.{u}) (X : Ctx.Objᵒᵖ)
    (B : IntegrableCone Ctx) :
    ((pathIntegrableFunctor Ctx).obj X).obj B = pathIntegrableCone Ctx X.unop B := by
  rfl

/-- Object action of `MeasureTheory.pathIntegrableFunctor`. -/
@[simp]
theorem pathIntegrableFunctor_obj (Ctx : MeasurabilityBase.{u}) (X : Ctx.Objᵒᵖ)
    (B : IntegrableCone Ctx) :
    ((pathIntegrableFunctor Ctx).obj X).obj B = pathIntegrableCone Ctx X.unop B := by
  rfl

/-- Morphism action of `MeasureTheory.pathIntegrableFunctor` in the cone variable. -/
@[simp]
theorem pathIntegrableFunctor_obj_map (Ctx : MeasurabilityBase.{u}) (X : Ctx.Objᵒᵖ)
    {B C : IntegrableCone Ctx} (f : B ⟶ C) :
    ((pathIntegrableFunctor Ctx).obj X).map f =
      pathFunctorHom (id : Ctx.Carrier X.unop → Ctx.Carrier X.unop) measurable_id f := by
  rfl

/-- Morphism action of `MeasureTheory.pathIntegrableFunctor` in the contravariant space
variable. -/
@[simp]
theorem pathIntegrableFunctor_map (Ctx : MeasurabilityBase.{u}) {X Y : Ctx.Objᵒᵖ} (φ : X ⟶ Y)
    (B : IntegrableCone Ctx) :
    ((pathIntegrableFunctor Ctx).map φ).app B =
      pathFunctorHom φ.unop.toFun φ.unop.measurable (IntegrableConeHom.id B) := by
  rfl

/-! ### 4. Flattening, Swapping, and Fubini Theorem in `IntegrableCone` -/

/-- Flattening morphism `pathIntegrableCone Ctx X (pathIntegrableCone Ctx Y B) ⟶
pathIntegrableCone Ctx (Ctx.prod X Y) B` in `IntegrableCone Ctx`. -/
noncomputable def pathFlattenIntegrableHom {Ctx : MeasurabilityBase.{u}}
    (B : IntegrableCone Ctx) (X Y : Ctx.Obj) :
    IntegrableConeHom
      (pathIntegrableCone Ctx X (pathIntegrableCone Ctx Y B))
      (pathIntegrableCone Ctx (Ctx.prod X Y) B) where
  toMeasurableConeHom := pathFlattenHom B.toMeasurableCone X Y
  map_coneIntegral' Z Φ ρ _ := by
    refine MeasurablePath.ext fun t ↦ ?_
    let e := Ctx.prodEquiv X Y
    let Φ₀ :
        MeasurablePath (pathMeasurableCone Ctx X (pathMeasurableCone Ctx Y B.toMeasurableCone)) Z :=
      ⟨Φ, Φ.isMeasurablePath⟩
    let Φ₁ :
        MeasurablePath (pathMeasurableCone Ctx X (pathIntegrableCone Ctx Y B).toMeasurableCone) Z :=
      ⟨Φ, Φ.isMeasurablePath⟩
    let Φ₂ : MeasurablePath (pathMeasurableCone Ctx (Ctx.prod X Y) B.toMeasurableCone) Z :=
      (pathFlattenHom B.toMeasurableCone X Y).mapPath Φ
    have hL :
        DFunLike.coe (F := MeasurablePath B.toMeasurableCone (Ctx.prod X Y))
          ((pathFlattenHom B.toMeasurableCone X Y)
            ((pathIntegrableCone Ctx X (pathIntegrableCone Ctx Y B)).coneIntegral Φ ρ)) t =
          B.coneIntegral
            (MeasurablePath.evalAt (e t).2 (MeasurablePath.evalAt (e t).1 Φ₀)) ρ := by
      let c0 : pathMeasurableCone Ctx X (pathIntegrableCone Ctx Y B).toMeasurableCone :=
        (pathIntegrableCone Ctx X (pathIntegrableCone Ctx Y B)).coneIntegral Φ ρ
      have h0 :
          DFunLike.coe (F := MeasurablePath B.toMeasurableCone (Ctx.prod X Y))
              (pathFlattenHom B.toMeasurableCone X Y c0) t =
            DFunLike.coe (F := MeasurablePath B.toMeasurableCone Y)
              (DFunLike.coe (F := MeasurablePath (pathIntegrableCone Ctx Y B).toMeasurableCone X)
                c0 (e t).1) (e t).2 :=
        pathFlattenHom_apply B.toMeasurableCone X Y c0 t
      have h1 := pathIntegrableCone_coneIntegral_coe_apply Ctx X (pathIntegrableCone Ctx Y B)
        Φ ρ (e t).1
      have h1' :
          DFunLike.coe (F := MeasurablePath B.toMeasurableCone Y)
              (DFunLike.coe (F := MeasurablePath (pathIntegrableCone Ctx Y B).toMeasurableCone X)
                c0 (e t).1) (e t).2 =
            DFunLike.coe (F := MeasurablePath B.toMeasurableCone Y)
              ((pathIntegrableCone Ctx Y B).coneIntegral
                (MeasurablePath.evalAt (e t).1 Φ₁) ρ) (e t).2 :=
        congrArg (fun γ : MeasurablePath B.toMeasurableCone Y ↦ γ (e t).2) h1
      have h2 := pathIntegrableCone_coneIntegral_apply Ctx Y B
        (MeasurablePath.evalAt (e t).1 Φ₀) ρ (e t).2
      exact h0.trans (h1'.trans h2)
    have hR :
        DFunLike.coe (F := MeasurablePath B.toMeasurableCone (Ctx.prod X Y))
          ((pathIntegrableCone Ctx (Ctx.prod X Y) B).coneIntegral Φ₂ ρ) t =
          B.coneIntegral (MeasurablePath.evalAt t Φ₂) ρ :=
      pathIntegrableCone_coneIntegral_apply Ctx (Ctx.prod X Y) B Φ₂ ρ t
    have hmid :
        MeasurablePath.evalAt (e t).2 (MeasurablePath.evalAt (e t).1 Φ₀) =
          MeasurablePath.evalAt t Φ₂ := by
      refine MeasurablePath.ext fun z ↦ ?_
      have h1 :
          DFunLike.coe (F := MeasurablePath B.toMeasurableCone Z)
              (MeasurablePath.evalAt (e t).2 (MeasurablePath.evalAt (e t).1 Φ₀)) z =
            DFunLike.coe (F := MeasurablePath B.toMeasurableCone Y)
              (DFunLike.coe (F := MeasurablePath (pathMeasurableCone Ctx Y B.toMeasurableCone) X)
                (Φ₀ z) (e t).1) (e t).2 := by
        rw [MeasurablePath.evalAt_apply, MeasurablePath.evalAt_apply]
      have h2 :
          DFunLike.coe (F := MeasurablePath B.toMeasurableCone Z)
              (MeasurablePath.evalAt t Φ₂) z =
            DFunLike.coe (F := MeasurablePath B.toMeasurableCone Y)
              (DFunLike.coe (F := MeasurablePath (pathMeasurableCone Ctx Y B.toMeasurableCone) X)
                (Φ₀ z) (e t).1) (e t).2 := by
        rw [MeasurablePath.evalAt_apply]
        let Φz : pathMeasurableCone Ctx X (pathMeasurableCone Ctx Y B.toMeasurableCone) := Φ z
        have hm2 :
            DFunLike.coe (F := MeasurablePath B.toMeasurableCone (Ctx.prod X Y)) (Φ₂ z) t =
              DFunLike.coe (F := MeasurablePath B.toMeasurableCone (Ctx.prod X Y))
                (pathFlattenHom B.toMeasurableCone X Y Φz) t := rfl
        rw [hm2, pathFlattenHom_apply B.toMeasurableCone X Y Φz t]
        rfl
      exact h1.trans h2.symm
    exact hL.trans ((congrArg (fun γ ↦ B.coneIntegral γ ρ) hmid).trans hR.symm)

/-- Unfolding identity for `MeasureTheory.pathFlattenIntegrableHom`. -/
theorem pathFlattenIntegrableHom_def {Ctx : MeasurabilityBase.{u}}
    (B : IntegrableCone Ctx) (X Y : Ctx.Obj) :
    (pathFlattenIntegrableHom B X Y).toMeasurableConeHom =
      pathFlattenHom B.toMeasurableCone X Y := by
  rfl

/-- Evaluation of `MeasureTheory.pathFlattenIntegrableHom`. -/
@[simp]
theorem pathFlattenIntegrableHom_apply {Ctx : MeasurabilityBase.{u}}
    (B : IntegrableCone Ctx) (X Y : Ctx.Obj)
    (η : pathIntegrableCone Ctx X (pathIntegrableCone Ctx Y B))
    (t : Ctx.Carrier (Ctx.prod X Y)) :
    DFunLike.coe (F := MeasurablePath B.toMeasurableCone (Ctx.prod X Y))
        (pathFlattenIntegrableHom B X Y η) t =
      DFunLike.coe (F := MeasurablePath B.toMeasurableCone Y)
        (DFunLike.coe (F := MeasurablePath (pathIntegrableCone Ctx Y B).toMeasurableCone X)
          η (Ctx.prodEquiv X Y t).1) (Ctx.prodEquiv X Y t).2 :=
  pathFlattenHom_apply B.toMeasurableCone X Y η t

/-- Unflattening morphism `pathIntegrableCone Ctx (Ctx.prod X Y) B ⟶
pathIntegrableCone Ctx X (pathIntegrableCone Ctx Y B)` in `IntegrableCone Ctx`. -/
noncomputable def pathUnflattenIntegrableHom {Ctx : MeasurabilityBase.{u}}
    (B : IntegrableCone Ctx) (X Y : Ctx.Obj) :
    IntegrableConeHom
      (pathIntegrableCone Ctx (Ctx.prod X Y) B)
      (pathIntegrableCone Ctx X (pathIntegrableCone Ctx Y B)) where
  toMeasurableConeHom := pathUnflattenHom B.toMeasurableCone X Y
  map_coneIntegral' Z Ψ ρ _ := by
    refine MeasurablePath.ext fun r ↦ MeasurablePath.ext fun s ↦ ?_
    let e := Ctx.prodEquiv X Y
    let Ψ₀ : MeasurablePath (pathMeasurableCone Ctx (Ctx.prod X Y) B.toMeasurableCone) Z :=
      ⟨Ψ, Ψ.isMeasurablePath⟩
    let Ψ₁ : MeasurablePath
        (pathMeasurableCone Ctx X (pathIntegrableCone Ctx Y B).toMeasurableCone) Z :=
      (pathUnflattenHom B.toMeasurableCone X Y).mapPath Ψ
    let Ψ₂ : MeasurablePath
        (pathMeasurableCone Ctx X (pathMeasurableCone Ctx Y B.toMeasurableCone)) Z :=
      ⟨Ψ₁, Ψ₁.isMeasurablePath⟩
    have hL :
        DFunLike.coe (F := MeasurablePath B.toMeasurableCone Y)
            (DFunLike.coe (F := MeasurablePath (pathIntegrableCone Ctx Y B).toMeasurableCone X)
              ((pathUnflattenHom B.toMeasurableCone X Y)
                ((pathIntegrableCone Ctx (Ctx.prod X Y) B).coneIntegral Ψ ρ)) r) s =
          B.coneIntegral (MeasurablePath.evalAt (e.symm (r, s)) Ψ₀) ρ := by
      let c0 : pathMeasurableCone Ctx (Ctx.prod X Y) B.toMeasurableCone :=
        (pathIntegrableCone Ctx (Ctx.prod X Y) B).coneIntegral Ψ ρ
      have h0 :
          DFunLike.coe (F := MeasurablePath B.toMeasurableCone Y)
              (DFunLike.coe (F := MeasurablePath (pathIntegrableCone Ctx Y B).toMeasurableCone X)
                (pathUnflattenHom B.toMeasurableCone X Y c0) r) s =
            DFunLike.coe (F := MeasurablePath B.toMeasurableCone (Ctx.prod X Y))
              c0 (e.symm (r, s)) :=
        pathUnflattenHom_apply B.toMeasurableCone X Y c0 r s
      exact h0.trans
        (pathIntegrableCone_coneIntegral_coe_apply Ctx (Ctx.prod X Y) B Ψ ρ (e.symm (r, s)))
    have hR :
        DFunLike.coe (F := MeasurablePath B.toMeasurableCone Y)
            (DFunLike.coe (F := MeasurablePath (pathIntegrableCone Ctx Y B).toMeasurableCone X)
              ((pathIntegrableCone Ctx X (pathIntegrableCone Ctx Y B)).coneIntegral Ψ₁ ρ) r) s =
          B.coneIntegral (MeasurablePath.evalAt s (MeasurablePath.evalAt r Ψ₂)) ρ := by
      have h2 := pathIntegrableCone_coneIntegral_coe_apply Ctx X (pathIntegrableCone Ctx Y B)
        Ψ₁ ρ r
      have h2' := congrArg (fun γ : MeasurablePath B.toMeasurableCone Y ↦ γ s) h2
      exact h2'.trans
        (pathIntegrableCone_coneIntegral_apply Ctx Y B (MeasurablePath.evalAt r Ψ₂) ρ s)
    have hmid :
        MeasurablePath.evalAt (e.symm (r, s)) Ψ₀ =
          MeasurablePath.evalAt s (MeasurablePath.evalAt r Ψ₂) := by
      refine MeasurablePath.ext fun z ↦ ?_
      have h1 :
          DFunLike.coe (F := MeasurablePath B.toMeasurableCone Z)
              (MeasurablePath.evalAt (e.symm (r, s)) Ψ₀) z =
            DFunLike.coe (F := MeasurablePath B.toMeasurableCone (Ctx.prod X Y))
              (Ψ₀ z) (e.symm (r, s)) := by
        rw [MeasurablePath.evalAt_apply]
      have h2 :
          DFunLike.coe (F := MeasurablePath B.toMeasurableCone Z)
              (MeasurablePath.evalAt s (MeasurablePath.evalAt r Ψ₂)) z =
            DFunLike.coe (F := MeasurablePath B.toMeasurableCone (Ctx.prod X Y))
              (Ψ₀ z) (e.symm (r, s)) := by
        rw [MeasurablePath.evalAt_apply, MeasurablePath.evalAt_apply]
        let Ψz : pathMeasurableCone Ctx (Ctx.prod X Y) B.toMeasurableCone := Ψ z
        have hm2 :
            DFunLike.coe (F := MeasurablePath B.toMeasurableCone Y)
                (DFunLike.coe (F := MeasurablePath (pathMeasurableCone Ctx Y B.toMeasurableCone) X)
                  (Ψ₂ z) r) s =
              DFunLike.coe (F := MeasurablePath B.toMeasurableCone Y)
                (DFunLike.coe (F := MeasurablePath (pathMeasurableCone Ctx Y B.toMeasurableCone) X)
                  (pathUnflattenHom B.toMeasurableCone X Y Ψz) r) s := rfl
        rw [hm2, pathUnflattenHom_apply B.toMeasurableCone X Y Ψz r s]
        rfl
      exact h1.trans h2.symm
    exact hL.trans ((congrArg (fun γ ↦ B.coneIntegral γ ρ) hmid).trans hR.symm)

/-- Unfolding identity for `MeasureTheory.pathUnflattenIntegrableHom`. -/
theorem pathUnflattenIntegrableHom_def {Ctx : MeasurabilityBase.{u}}
    (B : IntegrableCone Ctx) (X Y : Ctx.Obj) :
    (pathUnflattenIntegrableHom B X Y).toMeasurableConeHom =
      pathUnflattenHom B.toMeasurableCone X Y := by
  rfl

/-- Evaluation of `MeasureTheory.pathUnflattenIntegrableHom`. -/
@[simp]
theorem pathUnflattenIntegrableHom_apply {Ctx : MeasurabilityBase.{u}}
    (B : IntegrableCone Ctx) (X Y : Ctx.Obj)
    (γ : pathIntegrableCone Ctx (Ctx.prod X Y) B) (r : Ctx.Carrier X) (s : Ctx.Carrier Y) :
    DFunLike.coe (F := MeasurablePath B.toMeasurableCone Y)
        (DFunLike.coe (F := MeasurablePath (pathIntegrableCone Ctx Y B).toMeasurableCone X)
          (pathUnflattenIntegrableHom B X Y γ) r) s =
      DFunLike.coe (F := MeasurablePath B.toMeasurableCone (Ctx.prod X Y))
        γ ((Ctx.prodEquiv X Y).symm (r, s)) :=
  pathUnflattenHom_apply B.toMeasurableCone X Y γ r s

/-- Flattening isomorphism `pathIntegrableCone Ctx X (pathIntegrableCone Ctx Y B) ≅
pathIntegrableCone Ctx (Ctx.prod X Y) B` in `IntegrableCone Ctx`. -/
@[expose]
noncomputable def pathFlattenIntegrableIso {Ctx : MeasurabilityBase.{u}}
    (B : IntegrableCone Ctx) (X Y : Ctx.Obj) :
    pathIntegrableCone Ctx X (pathIntegrableCone Ctx Y B) ≅
      pathIntegrableCone Ctx (Ctx.prod X Y) B where
  hom := pathFlattenIntegrableHom B X Y
  inv := pathUnflattenIntegrableHom B X Y
  hom_inv_id := by
    refine IntegrableCone.hom_ext fun η ↦ ?_
    rw [IntegrableCone.comp_coe_apply, IntegrableCone.id_coe_apply]
    refine MeasurablePath.ext fun r ↦ MeasurablePath.ext fun s ↦ ?_
    rw [pathUnflattenIntegrableHom_apply, pathFlattenIntegrableHom_apply,
      (Ctx.prodEquiv X Y).apply_symm_apply]
  inv_hom_id := by
    refine IntegrableCone.hom_ext fun γ ↦ ?_
    rw [IntegrableCone.comp_coe_apply, IntegrableCone.id_coe_apply]
    refine MeasurablePath.ext fun t ↦ ?_
    rw [pathFlattenIntegrableHom_apply, pathUnflattenIntegrableHom_apply,
      (Ctx.prodEquiv X Y).symm_apply_apply]

/-- Unfolding identity for `MeasureTheory.pathFlattenIntegrableIso`. -/
theorem pathFlattenIntegrableIso_def {Ctx : MeasurabilityBase.{u}}
    (B : IntegrableCone Ctx) (X Y : Ctx.Obj) :
    (pathFlattenIntegrableIso B X Y).hom = pathFlattenIntegrableHom B X Y ∧
      (pathFlattenIntegrableIso B X Y).inv = pathUnflattenIntegrableHom B X Y :=
  ⟨rfl, rfl⟩

/-- The forward morphism of `MeasureTheory.pathFlattenIntegrableIso`. -/
@[simp]
theorem pathFlattenIntegrableIso_hom {Ctx : MeasurabilityBase.{u}}
    (B : IntegrableCone Ctx) (X Y : Ctx.Obj) :
    (pathFlattenIntegrableIso B X Y).hom = pathFlattenIntegrableHom B X Y := by
  rfl

/-- The inverse morphism of `MeasureTheory.pathFlattenIntegrableIso`. -/
@[simp]
theorem pathFlattenIntegrableIso_inv {Ctx : MeasurabilityBase.{u}}
    (B : IntegrableCone Ctx) (X Y : Ctx.Obj) :
    (pathFlattenIntegrableIso B X Y).inv = pathUnflattenIntegrableHom B X Y := by
  rfl

/-- Fubini-style swapping isomorphism `pathIntegrableCone Ctx X (pathIntegrableCone Ctx Y B) ≅
pathIntegrableCone Ctx Y (pathIntegrableCone Ctx X B)` in `IntegrableCone Ctx`. -/
@[expose]
noncomputable def pathSwapIntegrableIso {Ctx : MeasurabilityBase.{u}}
    (B : IntegrableCone Ctx) (X Y : Ctx.Obj) :
    pathIntegrableCone Ctx X (pathIntegrableCone Ctx Y B) ≅
      pathIntegrableCone Ctx Y (pathIntegrableCone Ctx X B) where
  hom :=
    (pathFlattenIntegrableIso B Y X).inv.comp
      ((pathFunctorHom (prodSwap X Y) (measurable_prodSwap X Y) (IntegrableConeHom.id B)).comp
        (pathFlattenIntegrableIso B X Y).hom)
  inv :=
    (pathFlattenIntegrableIso B X Y).inv.comp
      ((pathFunctorHom (prodSwap Y X) (measurable_prodSwap Y X) (IntegrableConeHom.id B)).comp
        (pathFlattenIntegrableIso B Y X).hom)
  hom_inv_id := by
    refine IntegrableCone.hom_ext fun η ↦ ?_
    rw [IntegrableCone.comp_coe_apply, IntegrableCone.id_coe_apply]
    refine MeasurablePath.ext fun r ↦ MeasurablePath.ext fun s ↦ ?_
    simp_rw [IntegrableConeHom.comp_apply, pathFlattenIntegrableIso_hom,
      pathFlattenIntegrableIso_inv]
    rw [pathUnflattenIntegrableHom_apply, pathFunctorHom_apply, IntegrableConeHom.id_apply,
      prodSwap_apply, (Ctx.prodEquiv X Y).apply_symm_apply, pathFlattenIntegrableHom_apply,
      (Ctx.prodEquiv Y X).apply_symm_apply, pathUnflattenIntegrableHom_apply,
      pathFunctorHom_apply, IntegrableConeHom.id_apply, prodSwap_apply,
      (Ctx.prodEquiv Y X).apply_symm_apply, pathFlattenIntegrableHom_apply,
      (Ctx.prodEquiv X Y).apply_symm_apply]
  inv_hom_id := by
    refine IntegrableCone.hom_ext fun η ↦ ?_
    rw [IntegrableCone.comp_coe_apply, IntegrableCone.id_coe_apply]
    refine MeasurablePath.ext fun s ↦ MeasurablePath.ext fun r ↦ ?_
    simp_rw [IntegrableConeHom.comp_apply, pathFlattenIntegrableIso_hom,
      pathFlattenIntegrableIso_inv]
    rw [pathUnflattenIntegrableHom_apply, pathFunctorHom_apply, IntegrableConeHom.id_apply,
      prodSwap_apply, (Ctx.prodEquiv Y X).apply_symm_apply, pathFlattenIntegrableHom_apply,
      (Ctx.prodEquiv X Y).apply_symm_apply, pathUnflattenIntegrableHom_apply,
      pathFunctorHom_apply, IntegrableConeHom.id_apply, prodSwap_apply,
      (Ctx.prodEquiv X Y).apply_symm_apply, pathFlattenIntegrableHom_apply,
      (Ctx.prodEquiv Y X).apply_symm_apply]

/-- Unfolding identity for `MeasureTheory.pathSwapIntegrableIso`. -/
theorem pathSwapIntegrableIso_def {Ctx : MeasurabilityBase.{u}}
    (B : IntegrableCone Ctx) (X Y : Ctx.Obj) :
    (pathSwapIntegrableIso B X Y).hom =
        (pathFlattenIntegrableIso B Y X).inv.comp
          ((pathFunctorHom (prodSwap X Y) (measurable_prodSwap X Y)
            (IntegrableConeHom.id B)).comp (pathFlattenIntegrableIso B X Y).hom) ∧
      (pathSwapIntegrableIso B X Y).inv =
        (pathFlattenIntegrableIso B X Y).inv.comp
          ((pathFunctorHom (prodSwap Y X) (measurable_prodSwap Y X)
            (IntegrableConeHom.id B)).comp (pathFlattenIntegrableIso B Y X).hom) :=
  ⟨rfl, rfl⟩

/-- Evaluation of `(pathSwapIntegrableIso B X Y).hom`. -/
@[simp]
theorem pathSwapIntegrableIso_hom_apply {Ctx : MeasurabilityBase.{u}}
    (B : IntegrableCone Ctx) (X Y : Ctx.Obj)
    (η : pathIntegrableCone Ctx X (pathIntegrableCone Ctx Y B))
    (s : Ctx.Carrier Y) (r : Ctx.Carrier X) :
    DFunLike.coe (F := MeasurablePath B.toMeasurableCone X)
        (DFunLike.coe (F := MeasurablePath (pathIntegrableCone Ctx X B).toMeasurableCone Y)
          (DFunLike.coe (F := IntegrableConeHom
            (pathIntegrableCone Ctx X (pathIntegrableCone Ctx Y B))
            (pathIntegrableCone Ctx Y (pathIntegrableCone Ctx X B)))
            (pathSwapIntegrableIso B X Y).hom η) s) r =
      DFunLike.coe (F := MeasurablePath B.toMeasurableCone Y)
        (DFunLike.coe (F := MeasurablePath (pathIntegrableCone Ctx Y B).toMeasurableCone X)
          η r) s := by
  dsimp only [pathSwapIntegrableIso]
  rw [IntegrableConeHom.comp_apply, IntegrableConeHom.comp_apply,
    pathFlattenIntegrableIso_hom, pathFlattenIntegrableIso_inv,
    pathUnflattenIntegrableHom_apply, pathFunctorHom_apply, IntegrableConeHom.id_apply,
    prodSwap_apply, (Ctx.prodEquiv Y X).apply_symm_apply, pathFlattenIntegrableHom_apply,
    (Ctx.prodEquiv X Y).apply_symm_apply]

/-- Evaluation of `(pathSwapIntegrableIso B X Y).inv`. -/
@[simp]
theorem pathSwapIntegrableIso_inv_apply {Ctx : MeasurabilityBase.{u}}
    (B : IntegrableCone Ctx) (X Y : Ctx.Obj)
    (η : pathIntegrableCone Ctx Y (pathIntegrableCone Ctx X B))
    (r : Ctx.Carrier X) (s : Ctx.Carrier Y) :
    DFunLike.coe (F := MeasurablePath B.toMeasurableCone Y)
        (DFunLike.coe (F := MeasurablePath (pathIntegrableCone Ctx Y B).toMeasurableCone X)
          (DFunLike.coe (F := IntegrableConeHom
            (pathIntegrableCone Ctx Y (pathIntegrableCone Ctx X B))
            (pathIntegrableCone Ctx X (pathIntegrableCone Ctx Y B)))
            (pathSwapIntegrableIso B X Y).inv η) r) s =
      DFunLike.coe (F := MeasurablePath B.toMeasurableCone X)
        (DFunLike.coe (F := MeasurablePath (pathIntegrableCone Ctx X B).toMeasurableCone Y)
          η s) r := by
  dsimp only [pathSwapIntegrableIso]
  rw [IntegrableConeHom.comp_apply, IntegrableConeHom.comp_apply,
    pathFlattenIntegrableIso_hom, pathFlattenIntegrableIso_inv,
    pathUnflattenIntegrableHom_apply, pathFunctorHom_apply, IntegrableConeHom.id_apply,
    prodSwap_apply, (Ctx.prodEquiv X Y).apply_symm_apply, pathFlattenIntegrableHom_apply,
    (Ctx.prodEquiv Y X).apply_symm_apply]

private theorem coneIntegral_iterated_test {Ctx : MeasurabilityBase.{u}} (B : IntegrableCone Ctx)
    (X Y : Ctx.Obj) (η : MeasurablePath (pathMeasurableCone Ctx Y B.toMeasurableCone) X)
    (μ : Measure (Ctx.Carrier X)) [IsFiniteMeasure μ]
    (ν : Measure (Ctx.Carrier Y)) [IsFiniteMeasure ν]
    {m : Ctx.Carrier Ctx.zero → Order.ConeDual B.toMeasurableCone}
    (hm : m ∈ B.ms.tests Ctx.zero) :
    (m default (B.coneIntegral ((pathIntegrableCone Ctx Y B).coneIntegral η μ) ν) : ℝ≥0∞) =
      ∫⁻ s, ∫⁻ r, (m default (DFunLike.coe (F := MeasurablePath B.toMeasurableCone Y)
        (η r) s) : ℝ≥0∞) ∂μ ∂ν := by
  rw [B.test_coneIntegral ((pathIntegrableCone Ctx Y B).coneIntegral η μ) ν hm]
  refine lintegral_congr fun s ↦ ?_
  rw [pathIntegrableCone_coneIntegral_apply Ctx Y B η μ s, B.test_coneIntegral _ μ hm]
  exact lintegral_congr fun r ↦ by rw [MeasurablePath.evalAt_apply]

private theorem measurable_fubini_pair {Ctx : MeasurabilityBase.{u}} (B : IntegrableCone Ctx)
    (X Y : Ctx.Obj) (η : MeasurablePath (pathMeasurableCone Ctx Y B.toMeasurableCone) X)
    {m : Ctx.Carrier Ctx.zero → Order.ConeDual B.toMeasurableCone}
    (hm : m ∈ B.ms.tests Ctx.zero) :
    Measurable fun p : Ctx.Carrier X × Ctx.Carrier Y ↦
      (m default (DFunLike.coe (F := MeasurablePath B.toMeasurableCone Y) (η p.1) p.2) :
        ℝ≥0∞) := by
  let η_flat : MeasurablePath B.toMeasurableCone (Ctx.prod X Y) :=
    pathFlattenHom B.toMeasurableCone X Y η
  have heq :
      (fun p : Ctx.Carrier X × Ctx.Carrier Y ↦
        (m default (DFunLike.coe (F := MeasurablePath B.toMeasurableCone Y) (η p.1) p.2) :
          ℝ≥0∞)) =
        (fun t ↦ (m default (η_flat t) : ℝ≥0∞)) ∘ (Ctx.prodEquiv X Y).symm := by
    funext p; dsimp only [Function.comp_apply, η_flat]
    rw [pathFlattenHom_apply B.toMeasurableCone X Y η, (Ctx.prodEquiv X Y).apply_symm_apply]
  rw [heq]
  exact (η_flat.measurable_test_comp hm).coe_nnreal_ennreal.comp (Ctx.prodEquiv X Y).symm.measurable

/-- **Fubini's theorem for integrable cones**: iterating cone integration in
`pathIntegrableCone Ctx Y B` over `μ` and then in `B` over `ν` equals integrating the flattened
path against the pushed-forward product measure `(μ.prod ν).map (Ctx.prodEquiv X Y).symm`. -/
theorem coneIntegral_fubini {Ctx : MeasurabilityBase.{u}} (B : IntegrableCone Ctx)
    (X Y : Ctx.Obj) (η : MeasurablePath (pathMeasurableCone Ctx Y B.toMeasurableCone) X)
    (μ : Measure (Ctx.Carrier X)) [IsFiniteMeasure μ]
    (ν : Measure (Ctx.Carrier Y)) [IsFiniteMeasure ν] :
    B.coneIntegral ((pathIntegrableCone Ctx Y B).coneIntegral η μ) ν =
      B.coneIntegral (pathFlattenHom B.toMeasurableCone X Y η)
        ((μ.prod ν).map (Ctx.prodEquiv X Y).symm) := by
  refine B.ms.sep _ _ fun m hm ↦ ENNReal.coe_inj.mp ?_
  let η_flat : MeasurablePath B.toMeasurableCone (Ctx.prod X Y) :=
    pathFlattenHom B.toMeasurableCone X Y η
  rw [coneIntegral_iterated_test B X Y η μ ν hm,
    B.test_coneIntegral η_flat ((μ.prod ν).map (Ctx.prodEquiv X Y).symm) hm,
    lintegral_map (η_flat.measurable_test_comp hm).coe_nnreal_ennreal
      (Ctx.prodEquiv X Y).symm.measurable]
  have hcongr :
      (∫⁻ p : Ctx.Carrier X × Ctx.Carrier Y,
        (m default (η_flat ((Ctx.prodEquiv X Y).symm p)) : ℝ≥0∞) ∂μ.prod ν) =
        ∫⁻ p : Ctx.Carrier X × Ctx.Carrier Y,
          (m default (DFunLike.coe (F := MeasurablePath B.toMeasurableCone Y) (η p.1) p.2) :
            ℝ≥0∞) ∂μ.prod ν :=
    lintegral_congr fun p ↦ by
      dsimp only [η_flat]
      rw [pathFlattenHom_apply B.toMeasurableCone X Y η, (Ctx.prodEquiv X Y).apply_symm_apply]
  rw [hcongr, lintegral_prod_symm _ (measurable_fubini_pair B X Y η hm).aemeasurable]

/-- Swapped form of **Fubini's theorem for integrable cones**: iterating integration over `μ` then
`ν` equals integrating the swapped path `(pathSwapIso B.toMeasurableCone X Y).hom η` over `ν` then
`μ`. -/
theorem coneIntegral_fubini_swap {Ctx : MeasurabilityBase.{u}} (B : IntegrableCone Ctx)
    (X Y : Ctx.Obj) (η : MeasurablePath (pathMeasurableCone Ctx Y B.toMeasurableCone) X)
    (μ : Measure (Ctx.Carrier X)) [IsFiniteMeasure μ]
    (ν : Measure (Ctx.Carrier Y)) [IsFiniteMeasure ν] :
    B.coneIntegral ((pathIntegrableCone Ctx Y B).coneIntegral η μ) ν =
      B.coneIntegral
        ((pathIntegrableCone Ctx X B).coneIntegral
          ((DFunLike.coe (F := MeasurableConeHom
            (pathMeasurableCone Ctx X (pathMeasurableCone Ctx Y B.toMeasurableCone))
            (pathMeasurableCone Ctx Y (pathMeasurableCone Ctx X B.toMeasurableCone)))
            (pathSwapIso B.toMeasurableCone X Y).hom) η)
          ν)
        μ := by
  refine B.ms.sep _ _ fun m hm ↦ ENNReal.coe_inj.mp ?_
  let η_swap : MeasurablePath (pathMeasurableCone Ctx X B.toMeasurableCone) Y :=
    DFunLike.coe (F := MeasurableConeHom
      (pathMeasurableCone Ctx X (pathMeasurableCone Ctx Y B.toMeasurableCone))
      (pathMeasurableCone Ctx Y (pathMeasurableCone Ctx X B.toMeasurableCone)))
      (pathSwapIso B.toMeasurableCone X Y).hom η
  have h2 :
      (m default (B.coneIntegral ((pathIntegrableCone Ctx X B).coneIntegral η_swap ν) μ) :
          ℝ≥0∞) =
        ∫⁻ r, ∫⁻ s, (m default (DFunLike.coe (F := MeasurablePath B.toMeasurableCone Y)
          (η r) s) : ℝ≥0∞) ∂ν ∂μ := by
    rw [coneIntegral_iterated_test B Y X η_swap ν μ hm]
    refine lintegral_congr fun r ↦ lintegral_congr fun s ↦ ?_
    exact congrArg (fun x ↦ (m default x : ℝ≥0∞))
      (pathSwapIso_hom_apply B.toMeasurableCone X Y η s r)
  change (m default (B.coneIntegral ((pathIntegrableCone Ctx Y B).coneIntegral η μ) ν) : ℝ≥0∞) =
    (m default (B.coneIntegral ((pathIntegrableCone Ctx X B).coneIntegral η_swap ν) μ) : ℝ≥0∞)
  rw [coneIntegral_iterated_test B X Y η μ ν hm, h2]
  exact (lintegral_prod_symm _ (measurable_fubini_pair B X Y η hm).aemeasurable).symm.trans
    (lintegral_prod _ (measurable_fubini_pair B X Y η hm).aemeasurable)

/-! ### 5. Non-Vacuity Witnesses -/

/-- Non-vacuity witness: integrating the constant path-of-paths at `ULiftCone.up 1` in
`pathIntegrableCone Ctx X (unitIntegrableCone Ctx)` against `Measure.dirac s₀` produces the
nonzero constant path of cone norm `1`. -/
theorem pathIntegrableCone_unit_witness (Ctx : MeasurabilityBase.{u}) (X Y : Ctx.Obj)
    (r₀ : Ctx.Carrier X) (s₀ : Ctx.Carrier Y) :
    let cpath : pathIntegrableCone Ctx X (unitIntegrableCone Ctx) :=
      MeasurablePath.const (unitIntegrableCone Ctx).toMeasurableCone X
        (Order.ULiftCone.up.{u} (1 : ℝ≥0))
    let η : MeasurablePath (pathIntegrableCone Ctx X (unitIntegrableCone Ctx)).toMeasurableCone Y :=
      MeasurablePath.const (pathIntegrableCone Ctx X (unitIntegrableCone Ctx)).toMeasurableCone Y
        cpath
    (pathIntegrableCone Ctx X (unitIntegrableCone Ctx)).coneIntegral η (Measure.dirac s₀) =
        cpath ∧
      cpath ≠ 0 ∧ coneNorm cpath = 1 ∧
      DFunLike.coe (F := MeasurablePath (unitIntegrableCone Ctx).toMeasurableCone X) cpath r₀ =
        Order.ULiftCone.up.{u} (1 : ℝ≥0) :=
  ⟨IntegrableCone.coneIntegral_dirac _ _ s₀,
    (pathMeasurableCone_unit_ne_zero Ctx X).1,
    (pathMeasurableCone_unit_ne_zero Ctx X).2.1, rfl⟩

/-- Non-vacuity witness for Fubini's theorem: integrating the constant path-of-paths at
`ULiftCone.up 1` against `Measure.dirac r₀ + Measure.dirac r₀` and `Measure.dirac s₀` gives
`Order.ULiftCone.up 2 ≠ 0` of cone norm `2` across the iterated, flattened, and swapped
integrals. -/
theorem coneIntegral_fubini_witness (Ctx : MeasurabilityBase.{u}) (X Y : Ctx.Obj)
    (r₀ : Ctx.Carrier X) (s₀ : Ctx.Carrier Y) :
    let B := unitIntegrableCone Ctx
    let c : B := Order.ULiftCone.up.{u} (1 : ℝ≥0)
    let η : MeasurablePath (pathMeasurableCone Ctx Y B.toMeasurableCone) X :=
      MeasurablePath.const (pathMeasurableCone Ctx Y B.toMeasurableCone) X
        (MeasurablePath.const B.toMeasurableCone Y c)
    let μ : Measure (Ctx.Carrier X) := Measure.dirac r₀ + Measure.dirac r₀
    let ν : Measure (Ctx.Carrier Y) := Measure.dirac s₀
    B.coneIntegral ((pathIntegrableCone Ctx Y B).coneIntegral η μ) ν =
        Order.ULiftCone.up.{u} (2 : ℝ≥0) ∧
      B.coneIntegral (pathFlattenHom B.toMeasurableCone X Y η)
        ((μ.prod ν).map (Ctx.prodEquiv X Y).symm) = Order.ULiftCone.up.{u} (2 : ℝ≥0) ∧
      B.coneIntegral
        ((pathIntegrableCone Ctx X B).coneIntegral
          ((DFunLike.coe (F := MeasurableConeHom
            (pathMeasurableCone Ctx X (pathMeasurableCone Ctx Y B.toMeasurableCone))
            (pathMeasurableCone Ctx Y (pathMeasurableCone Ctx X B.toMeasurableCone)))
            (pathSwapIso B.toMeasurableCone X Y).hom) η)
          ν)
        μ = Order.ULiftCone.up.{u} (2 : ℝ≥0) ∧
      (Order.ULiftCone.up.{u} (2 : ℝ≥0) : B) ≠ 0 ∧
      coneNorm (Order.ULiftCone.up.{u} (2 : ℝ≥0) : B) = 2 := by
  intro B c η μ ν
  have hL :
      B.coneIntegral ((pathIntegrableCone Ctx Y B).coneIntegral η μ) ν =
        Order.ULiftCone.up.{u} (2 : ℝ≥0) := by
    let cpath0 : pathIntegrableCone Ctx Y B := MeasurablePath.const B.toMeasurableCone Y c
    have hconst := IntegrableCone.coneIntegral_const (pathIntegrableCone Ctx Y B) X cpath0 μ
    have hmass : (μ Set.univ).toNNReal = 2 := by
      simp only [μ, add_apply, Measure.dirac_apply' _ MeasurableSet.univ,
        Set.mem_univ, Set.indicator_of_mem, Pi.one_apply, one_add_one_eq_two]
      rfl
    rw [hmass] at hconst
    have hscale :
        ((2 : ℝ≥0) • cpath0 : MeasurablePath B.toMeasurableCone Y) =
          MeasurablePath.const B.toMeasurableCone Y ((2 : ℝ≥0) • c) :=
      MeasurablePath.ext fun _ ↦ rfl
    have hinner :
        (pathIntegrableCone Ctx Y B).coneIntegral η μ =
          MeasurablePath.const B.toMeasurableCone Y ((2 : ℝ≥0) • c) :=
      (congrArg (fun ξ ↦ (pathIntegrableCone Ctx Y B).coneIntegral ξ μ) rfl).trans
        (hconst.trans hscale)
    rw [hinner, IntegrableCone.coneIntegral_const]
    have hν : (ν Set.univ).toNNReal = 1 := by simp [ν]
    rw [hν, one_smul]
    apply Order.ULiftCone.ext
    change ((2 : ℝ≥0) • (Order.ULiftCone.up.{u} (1 : ℝ≥0))).down = 2
    rw [Order.ULiftCone.down_smul]; norm_num
  refine ⟨hL, ?_, ?_, ?_, rfl⟩
  · rw [← coneIntegral_fubini B X Y η μ ν, hL]
  · rw [← coneIntegral_fubini_swap B X Y η μ ν, hL]
  · intro h0
    have h2 : (2 : ℝ≥0) = 0 := congrArg Order.ULiftCone.down h0
    norm_num at h2

end MeasureTheory
