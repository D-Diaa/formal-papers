module

public import PaperLib.MeasureTheory.Integral.WeakStarLp
public import Mathlib.MeasureTheory.MeasurableSpace.CountablyGenerated
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Topology.ContinuousMap.Bounded.Basic
public import TauCeti.MeasureTheory.Function.L1Space.Dual
public import TauCeti.MeasureTheory.Function.Lp.One

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.MeasureTheory.Function.AEEqOfIntegral
import Mathlib.Probability.Martingale.Convergence
import Mathlib.Topology.ContinuousMap.Bounded.Normed
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Positive Linear Liftings and the Dual of Bochner $L^1$ Spaces

Develops Ionescu Tulcea's positive linear lifting on countably generated probability spaces and
the resulting isometric representation $(L^1(\mu; E))^* \simeq_{\ell i} L^\infty_w(\mu; E^*)$
for arbitrary real normed spaces `E` without separability or completeness assumptions on `E`.

## Main declarations

- `MeasureTheory.PositiveLinearLifting`: positive linear liftings `Lp ℝ ∞ μ →ₗ[ℝ] (α → ℝ)`
  satisfying `1 ↦ 1`, positivity, pointwise norm contraction, and `μ`-a.e. agreement.
- `MeasureTheory.positiveLinearLiftingOfCountablyGenerated` and
  `MeasureTheory.exists_positiveLinearLifting_of_countablyGenerated`: construction via finite
  dyadic-atom conditional expectations, Lévy's upward theorem, and an ultrafilter limit.
- `MeasureTheory.WeakStarLInftyPre`, `MeasureTheory.WeakStarLInfty`: weak-$*$ measurable,
  weak-$*$ essentially bounded `StrongDual ℝ E`-valued maps modulo `WeakStarAEEq μ`, equipped
  with `NormedAddCommGroup`, `NormedSpace ℝ`, and `CompleteSpace` (on countably generated
  probability spaces).
- `MeasureTheory.weakStarLInftyPairing`, `MeasureTheory.weakStarLInftyPairing_eq_integral`,
  `MeasureTheory.weakStarLInftyToDualL1`: isometric embedding into `StrongDual ℝ (Lp E 1 μ)`.
- `MeasureTheory.strongDualLift`, `MeasureTheory.exists_strongDual_repr_of_countablyGenerated`,
  `MeasureTheory.exists_pos_strongDual_repr_of_countablyGenerated`,
  `MeasureTheory.exists_unital_strongDual_repr_of_countablyGenerated`,
  `MeasureTheory.dualL1WeakStarEquiv`, `MeasureTheory.instCompleteSpaceWeakStarLInfty`:
  Ionescu Tulcea representation, isometric equivalence, and completeness.
- `MeasureTheory.not_separableSpace_boundedContinuousFunction`,
  `MeasureTheory.evalWitness_properties`, `MeasureTheory.unbounded_weakStar_not_essBounded`:
  concrete non-separable (`BoundedContinuousFunction ℝ ℝ`) and negative separation witnesses.
-/

public section

noncomputable section

open Filter Set TopologicalSpace
open scoped ENNReal NNReal Topology

namespace MeasureTheory

/-! ### 1. Positive linear liftings on countably generated probability spaces -/

section PositiveLinearLifting

/-- A positive linear lifting for `μ : Measure α` is a real linear map `Lp ℝ ∞ μ →ₗ[ℝ] (α → ℝ)`
sending `1` to `1`, preserving nonnegativity, bounded pointwise everywhere by `‖g‖`, and
agreeing `μ`-almost everywhere with every `g : Lp ℝ ∞ μ`. -/
structure PositiveLinearLifting {α : Type*} [MeasurableSpace α] (μ : Measure α) where
  /-- The underlying linear map from `Lp ℝ ∞ μ` to everywhere-defined real functions. -/
  toFun : Lp ℝ ∞ μ →ₗ[ℝ] (α → ℝ)
  /-- The lifting sends the equivalence class `1` to the constant function `1` everywhere. -/
  map_one' : ∀ t, toFun (1 : Lp ℝ ∞ μ) t = 1
  /-- Nonnegative `L^∞` classes lift to everywhere nonnegative functions. -/
  nonneg' : ∀ g : Lp ℝ ∞ μ, 0 ≤ g → ∀ t, 0 ≤ toFun g t
  /-- Every lifted value is bounded in absolute value by the `L^∞` norm. -/
  abs_le' : ∀ g : Lp ℝ ∞ μ, ∀ t, |toFun g t| ≤ ‖g‖
  /-- Every lifted function agrees `μ`-almost everywhere with its `L^∞` class. -/
  ae_eq' : ∀ g : Lp ℝ ∞ μ, toFun g =ᵐ[μ] (g : α → ℝ)

namespace PositiveLinearLifting

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}

/-- Coerce a positive linear lifting to a map `Lp ℝ ∞ μ → α → ℝ`. -/
instance : CoeFun (PositiveLinearLifting μ) (fun _ ↦ Lp ℝ ∞ μ → α → ℝ) := ⟨fun ρ ↦ ρ.toFun⟩

/-- Two positive linear liftings agreeing at every `g : Lp ℝ ∞ μ` and `t : α` are equal. -/
@[ext] theorem ext {ρ₁ ρ₂ : PositiveLinearLifting μ} (h : ∀ g t, ρ₁ g t = ρ₂ g t) : ρ₁ = ρ₂ := by
  cases ρ₁; cases ρ₂; congr; ext g t; exact h g t

@[simp] theorem coe_toFun (ρ : PositiveLinearLifting μ) (g : Lp ℝ ∞ μ) : ρ.toFun g = ρ g := rfl

@[simp] theorem map_add (ρ : PositiveLinearLifting μ) (g₁ g₂ : Lp ℝ ∞ μ) (t : α) :
    ρ (g₁ + g₂) t = ρ g₁ t + ρ g₂ t := by rw [← coe_toFun, LinearMap.map_add, Pi.add_apply]

@[simp] theorem map_smul (ρ : PositiveLinearLifting μ) (c : ℝ) (g : Lp ℝ ∞ μ) (t : α) :
    ρ (c • g) t = c * ρ g t := by
  rw [← coe_toFun, LinearMap.map_smul, Pi.smul_apply, smul_eq_mul]

@[simp] theorem map_sub (ρ : PositiveLinearLifting μ) (g₁ g₂ : Lp ℝ ∞ μ) (t : α) :
    ρ (g₁ - g₂) t = ρ g₁ t - ρ g₂ t := by rw [← coe_toFun, LinearMap.map_sub, Pi.sub_apply]

@[simp] theorem map_neg (ρ : PositiveLinearLifting μ) (g : Lp ℝ ∞ μ) (t : α) :
    ρ (-g) t = -ρ g t := by rw [← coe_toFun, LinearMap.map_neg, Pi.neg_apply]

@[simp] theorem map_zero (ρ : PositiveLinearLifting μ) (t : α) : ρ 0 t = 0 := by
  rw [← coe_toFun, LinearMap.map_zero, Pi.zero_apply]

@[simp] theorem map_one (ρ : PositiveLinearLifting μ) (t : α) : ρ 1 t = 1 := ρ.map_one' t

/-- Pointwise nonnegativity of `ρ g` for nonnegative `g : Lp ℝ ∞ μ`. -/
theorem nonneg (ρ : PositiveLinearLifting μ) {g : Lp ℝ ∞ μ} (hg : 0 ≤ g) (t : α) :
    0 ≤ ρ g t := ρ.nonneg' g hg t

/-- Pointwise monotonicity of a positive linear lifting. -/
theorem mono (ρ : PositiveLinearLifting μ) {g₁ g₂ : Lp ℝ ∞ μ} (h : g₁ ≤ g₂) (t : α) :
    ρ g₁ t ≤ ρ g₂ t := by
  have h0 : 0 ≤ ρ (g₂ - g₁) t := ρ.nonneg (sub_nonneg.mpr h) t
  rw [ρ.map_sub] at h0; linarith

/-- Pointwise norm contraction `|ρ g t| ≤ ‖g‖` everywhere on `α`. -/
theorem abs_le (ρ : PositiveLinearLifting μ) (g : Lp ℝ ∞ μ) (t : α) : |ρ g t| ≤ ‖g‖ := ρ.abs_le' g t

/-- Almost everywhere agreement of `ρ g` with the `L^∞` class `g`. -/
theorem ae_eq (ρ : PositiveLinearLifting μ) (g : Lp ℝ ∞ μ) : ρ g =ᵐ[μ] (g : α → ℝ) := ρ.ae_eq' g

end PositiveLinearLifting

section Construction

variable {α : Type*} [m₀ : MeasurableSpace α] [MeasurableSpace.CountablyGenerated α]

variable (α) in
private def cgAtom (k : ℕ) (ε : Fin k → Bool) : Set α :=
  ⋂ j : Fin k,
    if ε j then MeasurableSpace.natGeneratingSequence α j
    else (MeasurableSpace.natGeneratingSequence α j)ᶜ

variable (α) in
private def cgFiltration : Filtration ℕ m₀ where
  seq k := MeasurableSpace.generateFrom
    ((Finset.range k).image (MeasurableSpace.natGeneratingSequence α))
  mono' k l hkl := MeasurableSpace.generateFrom_mono <| Finset.image_subset_image <|
    Finset.range_mono hkl
  le' k := MeasurableSpace.generateFrom_le fun s hs ↦ by
    rcases Finset.mem_image.mp (Finset.mem_coe.mp hs) with ⟨j, _, rfl⟩
    exact MeasurableSpace.measurableSet_natGeneratingSequence j

private theorem iSup_cgFiltration : (⨆ k, cgFiltration α k) = m₀ := by
  refine le_antisymm (iSup_le (cgFiltration α).le) ?_
  conv_lhs => rw [← MeasurableSpace.generateFrom_natGeneratingSequence α]
  refine MeasurableSpace.generateFrom_le ?_
  rintro s ⟨n, rfl⟩
  exact le_iSup (cgFiltration α) (n + 1) _ <| MeasurableSpace.measurableSet_generateFrom <|
    Finset.mem_coe.mpr <| Finset.mem_image.mpr ⟨n, Finset.mem_range.mpr (Nat.lt_succ_self n), rfl⟩

private theorem measurableSet_cgAtom_filtration (k : ℕ) (ε : Fin k → Bool) :
    MeasurableSet[cgFiltration α k] (cgAtom α k ε) := by
  refine MeasurableSet.iInter fun j ↦ ?_
  have hj : MeasurableSet[cgFiltration α k] (MeasurableSpace.natGeneratingSequence α j) :=
    MeasurableSpace.measurableSet_generateFrom <| Finset.mem_coe.mpr <|
      Finset.mem_image.mpr ⟨j.val, Finset.mem_range.mpr j.isLt, rfl⟩
  by_cases hε : ε j = true
  · simp [hε, hj]
  · simp [hε, hj.compl]

private theorem measurableSet_cgAtom (k : ℕ) (ε : Fin k → Bool) : MeasurableSet (cgAtom α k ε) :=
  (cgFiltration α).le k _ (measurableSet_cgAtom_filtration k ε)

private theorem disjoint_cgAtom {k : ℕ} {ε₁ ε₂ : Fin k → Bool} (hne : ε₁ ≠ ε₂) :
    Disjoint (cgAtom α k ε₁) (cgAtom α k ε₂) := by
  rw [Function.ne_iff] at hne
  obtain ⟨j, hj⟩ := hne
  rw [Set.disjoint_left]
  intro t ht₁ ht₂
  have h1 := Set.mem_iInter.mp ht₁ j
  have h2 := Set.mem_iInter.mp ht₂ j
  cases hε1 : ε₁ j <;> cases hε2 : ε₂ j
  · exact hj (hε1.trans hε2.symm)
  · simp only [hε1, Bool.false_eq_true, ↓reduceIte] at h1
    simp only [hε2, ↓reduceIte] at h2
    exact h1 h2
  · simp only [hε1, ↓reduceIte] at h1
    simp only [hε2, Bool.false_eq_true, ↓reduceIte] at h2
    exact h2 h1
  · exact hj (hε1.trans hε2.symm)

private theorem mem_cgAtom_decide (k : ℕ) (t : α) :
    t ∈ cgAtom α k
      (fun j ↦ by classical exact decide (t ∈ MeasurableSpace.natGeneratingSequence α j)) := by
  classical
  refine Set.mem_iInter.mpr fun j ↦ ?_
  by_cases ht : t ∈ MeasurableSpace.natGeneratingSequence α j <;> simp [ht]

private theorem mem_cgAtom_iff (k : ℕ) (t : α) (ε : Fin k → Bool) :
    t ∈ cgAtom α k ε ↔
      ε = (fun j ↦ by classical exact decide (t ∈ MeasurableSpace.natGeneratingSequence α j)) := by
  refine ⟨fun ht ↦ ?_, fun h ↦ h ▸ mem_cgAtom_decide k t⟩
  by_contra hne
  exact Set.disjoint_left.mp (disjoint_cgAtom hne) ht (mem_cgAtom_decide k t)

private theorem measurableSet_cgFiltration_iff (k : ℕ) (s : Set α) :
    MeasurableSet[cgFiltration α k] s ↔
      ∃ T : Finset (Fin k → Bool), s = ⋃ ε ∈ T, cgAtom α k ε := by
  classical
  refine ⟨fun hs ↦ ?_, fun ⟨T, hT⟩ ↦ ?_⟩
  · induction s, hs using MeasurableSpace.generateFrom_induction with
    | hC u hu _ =>
      rcases Finset.mem_image.mp (Finset.mem_coe.mp hu) with ⟨j, hj, rfl⟩
      let j₀ : Fin k := ⟨j, Finset.mem_range.mp hj⟩
      refine ⟨Finset.univ.filter (fun ε : Fin k → Bool ↦ ε j₀ = true), ?_⟩
      ext t
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_iUnion, exists_prop]
      constructor
      · intro ht
        refine ⟨fun i ↦ decide (t ∈ MeasurableSpace.natGeneratingSequence α i), ?_,
          mem_cgAtom_decide k t⟩
        simpa [j₀] using ht
      · rintro ⟨ε, hε, htε⟩
        have hmem := Set.mem_iInter.mp htε j₀
        simpa [j₀, hε] using hmem
    | empty => exact ⟨∅, by simp⟩
    | compl u _ hu =>
      obtain ⟨T, rfl⟩ := hu
      refine ⟨Finset.univ \ T, ?_⟩
      ext t
      simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Set.mem_compl_iff,
        Set.mem_iUnion, exists_prop, not_exists, not_and]
      constructor
      · intro ht
        exact ⟨_, fun hT ↦ ht _ hT (mem_cgAtom_decide k t), mem_cgAtom_decide k t⟩
      · rintro ⟨ε, hnT, htε⟩ ε' hT htε'
        have heq : ε = ε' := by
          rw [mem_cgAtom_iff] at htε htε'
          exact htε.trans htε'.symm
        exact hnT (heq ▸ hT)
    | iUnion f _ hf =>
      choose T hT using hf
      refine ⟨Finset.univ.filter (fun ε ↦ ∃ n : ℕ, ε ∈ T n), ?_⟩
      ext t
      simp only [Set.mem_iUnion, Finset.mem_filter, Finset.mem_univ, true_and, exists_prop]
      constructor
      · rintro ⟨n, hfn⟩
        rw [hT n] at hfn
        rcases Set.mem_iUnion₂.mp hfn with ⟨ε, hε, htε⟩
        exact ⟨ε, ⟨n, hε⟩, htε⟩
      · rintro ⟨ε, ⟨n, hε⟩, htε⟩
        refine ⟨n, ?_⟩
        rw [hT n]
        exact Set.mem_iUnion₂.mpr ⟨ε, hε, htε⟩
  · rw [hT]
    exact Finset.measurableSet_biUnion _ fun ε _ ↦ measurableSet_cgAtom_filtration k ε

private def cgLevelCoeff (μ : Measure α) (k : ℕ) (g : Lp ℝ ∞ μ) (ε : Fin k → Bool) : ℝ :=
  if μ (cgAtom α k ε) = 0 then ∫ x, g x ∂μ
  else (μ.real (cgAtom α k ε))⁻¹ * ∫ x in cgAtom α k ε, g x ∂μ

private def cgLevelApprox (μ : Measure α) (k : ℕ) (g : Lp ℝ ∞ μ) (t : α) : ℝ :=
  ∑ ε : Fin k → Bool, (cgAtom α k ε).indicator (fun _ ↦ cgLevelCoeff μ k g ε) t

private theorem cgLevelApprox_eq_coeff (μ : Measure α) (k : ℕ) (g : Lp ℝ ∞ μ) (t : α) :
    cgLevelApprox μ k g t =
      cgLevelCoeff μ k g
        (fun j ↦ by classical exact decide (t ∈ MeasurableSpace.natGeneratingSequence α j)) := by
  classical
  let ε₀ : Fin k → Bool := fun j ↦ decide (t ∈ MeasurableSpace.natGeneratingSequence α j)
  rw [cgLevelApprox, Finset.sum_eq_single ε₀]
  · simp [Set.indicator_of_mem (mem_cgAtom_decide k t), ε₀]
  · intro ε _ hne
    rw [Set.indicator_of_notMem]
    intro ht
    exact hne ((mem_cgAtom_iff k t ε).mp ht)
  · simp

private theorem cgLevelCoeff_add (μ : Measure α) [IsFiniteMeasure μ] (k : ℕ)
    (g₁ g₂ : Lp ℝ ∞ μ) (ε : Fin k → Bool) :
    cgLevelCoeff μ k (g₁ + g₂) ε = cgLevelCoeff μ k g₁ ε + cgLevelCoeff μ k g₂ ε := by
  have hg₁ : Integrable (g₁ : α → ℝ) μ := (Lp.memLp g₁).integrable le_top
  have hg₂ : Integrable (g₂ : α → ℝ) μ := (Lp.memLp g₂).integrable le_top
  have hcoe : (⇑(g₁ + g₂ : Lp ℝ ∞ μ) : α → ℝ) =ᵐ[μ] fun x ↦ g₁ x + g₂ x := Lp.coeFn_add g₁ g₂
  have hint : ∫ x, (g₁ + g₂ : Lp ℝ ∞ μ) x ∂μ = ∫ x, g₁ x ∂μ + ∫ x, g₂ x ∂μ := by
    rw [integral_congr_ae hcoe]; exact integral_add hg₁ hg₂
  have hsint : ∫ x in cgAtom α k ε, (g₁ + g₂ : Lp ℝ ∞ μ) x ∂μ =
      ∫ x in cgAtom α k ε, g₁ x ∂μ + ∫ x in cgAtom α k ε, g₂ x ∂μ := by
    rw [setIntegral_congr_ae (measurableSet_cgAtom k ε) (hcoe.mono fun _ hx _ ↦ hx)]
    exact integral_add hg₁.integrableOn hg₂.integrableOn
  by_cases h0 : μ (cgAtom α k ε) = 0
  · simp only [cgLevelCoeff, h0, ↓reduceIte]; exact hint
  · simp only [cgLevelCoeff, h0, ↓reduceIte]; rw [hsint, mul_add]

private theorem cgLevelCoeff_smul (μ : Measure α) (k : ℕ)
    (c : ℝ) (g : Lp ℝ ∞ μ) (ε : Fin k → Bool) :
    cgLevelCoeff μ k (c • g) ε = c * cgLevelCoeff μ k g ε := by
  have hcoe : (⇑(c • g : Lp ℝ ∞ μ) : α → ℝ) =ᵐ[μ] fun x ↦ c * g x := Lp.coeFn_smul c g
  have hint : ∫ x, (c • g : Lp ℝ ∞ μ) x ∂μ = c * ∫ x, g x ∂μ := by
    rw [integral_congr_ae hcoe]; exact integral_const_mul c _
  have hsint : ∫ x in cgAtom α k ε, (c • g : Lp ℝ ∞ μ) x ∂μ =
      c * ∫ x in cgAtom α k ε, g x ∂μ := by
    rw [setIntegral_congr_ae (measurableSet_cgAtom k ε) (hcoe.mono fun _ hx _ ↦ hx)]
    exact integral_const_mul c _
  by_cases h0 : μ (cgAtom α k ε) = 0
  · simp only [cgLevelCoeff, h0, ↓reduceIte]; exact hint
  · simp only [cgLevelCoeff, h0, ↓reduceIte]; rw [hsint]; ring

private theorem cgLevelCoeff_one (μ : Measure α) [IsProbabilityMeasure μ] (k : ℕ)
    (ε : Fin k → Bool) : cgLevelCoeff μ k (1 : Lp ℝ ∞ μ) ε = 1 := by
  have h1 : ((1 : Lp ℝ ∞ μ) : α → ℝ) =ᵐ[μ] 1 := Lp.coeFn_one
  by_cases h0 : μ (cgAtom α k ε) = 0
  · simp [cgLevelCoeff, h0, Lp.integral_one]
  · have hreal : μ.real (cgAtom α k ε) ≠ 0 := by
      simp [measureReal_def, ENNReal.toReal_eq_zero_iff, h0, measure_ne_top μ]
    have hsint : ∫ x in cgAtom α k ε, (1 : Lp ℝ ∞ μ) x ∂μ = μ.real (cgAtom α k ε) := by
      rw [setIntegral_congr_ae (measurableSet_cgAtom k ε) (h1.mono fun _ hx _ ↦ hx)]; simp
    simp [cgLevelCoeff, h0, hsint, inv_mul_cancel₀ hreal]

private theorem cgLevelCoeff_nonneg (μ : Measure α) (k : ℕ)
    {g : Lp ℝ ∞ μ} (hg : 0 ≤ g) (ε : Fin k → Bool) : 0 ≤ cgLevelCoeff μ k g ε := by
  have hnn : 0 ≤ᵐ[μ] (g : α → ℝ) := (Lp.coeFn_nonneg g).mpr hg
  by_cases h0 : μ (cgAtom α k ε) = 0
  · simp [cgLevelCoeff, h0, integral_nonneg_of_ae hnn]
  · simp only [cgLevelCoeff, h0, ↓reduceIte]
    exact mul_nonneg (inv_nonneg.mpr measureReal_nonneg) (setIntegral_nonneg_of_ae hnn)

private theorem abs_cgLevelCoeff_le (μ : Measure α) [IsProbabilityMeasure μ] (k : ℕ)
    (g : Lp ℝ ∞ μ) (ε : Fin k → Bool) : |cgLevelCoeff μ k g ε| ≤ ‖g‖ := by
  have hg : Integrable (g : α → ℝ) μ := (Lp.memLp g).integrable le_top
  have hbd : ∀ᵐ x ∂μ, |g x| ≤ ‖g‖ :=
    (Lp.ae_norm_le_norm_top g).mono fun _ hx ↦ by simpa [Real.norm_eq_abs] using hx
  by_cases h0 : μ (cgAtom α k ε) = 0
  · simp only [cgLevelCoeff, h0, ↓reduceIte]
    calc |∫ x, g x ∂μ| ≤ ∫ x, |g x| ∂μ := abs_integral_le_integral_abs
      _ ≤ ∫ _ : α, ‖g‖ ∂μ := integral_mono_ae hg.abs (integrable_const ‖g‖) hbd
      _ = ‖g‖ := by simp
  · have hreal_pos : 0 < μ.real (cgAtom α k ε) :=
      ENNReal.toReal_pos h0 (measure_ne_top μ _)
    simp only [cgLevelCoeff, h0, ↓reduceIte, abs_mul, abs_inv, abs_of_pos hreal_pos]
    calc (μ.real (cgAtom α k ε))⁻¹ * |∫ x in cgAtom α k ε, g x ∂μ|
        ≤ (μ.real (cgAtom α k ε))⁻¹ * ∫ x in cgAtom α k ε, |g x| ∂μ := by
            gcongr; exact abs_integral_le_integral_abs
      _ ≤ (μ.real (cgAtom α k ε))⁻¹ * ∫ _ in cgAtom α k ε, ‖g‖ ∂μ :=
            mul_le_mul_of_nonneg_left (integral_mono_ae hg.integrableOn.abs
              (integrable_const ‖g‖).integrableOn (ae_restrict_of_ae hbd))
              (inv_nonneg.mpr measureReal_nonneg)
      _ = (μ.real (cgAtom α k ε))⁻¹ * (μ.real (cgAtom α k ε) * ‖g‖) := by simp
      _ = ‖g‖ := by rw [← mul_assoc, inv_mul_cancel₀ hreal_pos.ne', one_mul]

private theorem stronglyMeasurable_cgLevelApprox (μ : Measure α) (k : ℕ) (g : Lp ℝ ∞ μ) :
    StronglyMeasurable[cgFiltration α k] (cgLevelApprox μ k g) :=
  Finset.stronglyMeasurable_fun_sum Finset.univ fun ε _ ↦
    stronglyMeasurable_const.indicator (measurableSet_cgAtom_filtration k ε)

private theorem integrable_cgLevelApprox (μ : Measure α) [IsFiniteMeasure μ] (k : ℕ)
    (g : Lp ℝ ∞ μ) : Integrable (cgLevelApprox μ k g) μ := by
  refine (memLp_top_of_bound
    ((stronglyMeasurable_cgLevelApprox μ k g).mono ((cgFiltration α).le k)).aestronglyMeasurable
    (∑ ε : Fin k → Bool, |cgLevelCoeff μ k g ε|) (ae_of_all _ fun t ↦ ?_)).integrable le_top
  rw [Real.norm_eq_abs, cgLevelApprox]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun ε _ ↦ ?_)
  by_cases ht : t ∈ cgAtom α k ε <;> simp [ht]

private theorem cgLevelApprox_ae_eq_condExp (μ : Measure α) [IsFiniteMeasure μ] (k : ℕ)
    (g : Lp ℝ ∞ μ) : cgLevelApprox μ k g =ᵐ[μ] μ[(g : α → ℝ) | cgFiltration α k] := by
  have hg : Integrable (g : α → ℝ) μ := (Lp.memLp g).integrable le_top
  refine ae_eq_condExp_of_forall_setIntegral_eq ((cgFiltration α).le k) hg
    (fun _ _ _ ↦ (integrable_cgLevelApprox μ k g).integrableOn) ?_
    (stronglyMeasurable_cgLevelApprox μ k g).aestronglyMeasurable
  intro s hs _
  obtain ⟨T, rfl⟩ := (measurableSet_cgFiltration_iff k s).mp hs
  have hdisj : (T : Set (Fin k → Bool)).PairwiseDisjoint (cgAtom α k) :=
    fun _ _ _ _ hne ↦ disjoint_cgAtom hne
  rw [integral_biUnion_finset T (fun ε _ ↦ measurableSet_cgAtom k ε) hdisj
      fun _ _ ↦ (integrable_cgLevelApprox μ k g).integrableOn,
    integral_biUnion_finset T (fun ε _ ↦ measurableSet_cgAtom k ε) hdisj
      fun _ _ ↦ hg.integrableOn]
  refine Finset.sum_congr rfl fun ε _ ↦ ?_
  have hpiece : ∫ x in cgAtom α k ε, cgLevelApprox μ k g x ∂μ =
      ∫ _ in cgAtom α k ε, cgLevelCoeff μ k g ε ∂μ := by
    refine setIntegral_congr_fun (measurableSet_cgAtom k ε) fun t ht ↦ ?_
    rw [cgLevelApprox, Finset.sum_eq_single ε]
    · simp [Set.indicator_of_mem ht]
    · intro ε' _ hne; rw [Set.indicator_of_notMem]
      exact fun ht' ↦ Set.disjoint_left.mp (disjoint_cgAtom hne.symm) ht ht'
    · intro hnot; exact (hnot (Finset.mem_univ ε)).elim
  rw [hpiece, setIntegral_const, smul_eq_mul]
  by_cases h0 : μ (cgAtom α k ε) = 0
  · simp [h0, measureReal_def]
  · have hreal : μ.real (cgAtom α k ε) ≠ 0 := by
      simp [measureReal_def, ENNReal.toReal_eq_zero_iff, h0, measure_ne_top μ]
    simp [cgLevelCoeff, h0, ← mul_assoc, mul_inv_cancel₀ hreal]

/-- A positive linear lifting on any countably generated probability space, obtained via finite
dyadic-atom conditional expectations, Lévy's upward theorem, and an ultrafilter limit. -/
def positiveLinearLiftingOfCountablyGenerated
    (μ : Measure α) [IsProbabilityMeasure μ] : PositiveLinearLifting μ :=
  let U : Ultrafilter ℕ := Ultrafilter.of Filter.atTop
  have hU_le : (U : Filter ℕ) ≤ Filter.atTop := Ultrafilter.of_le Filter.atTop
  have hconv (g : Lp ℝ ∞ μ) (t : α) :
      Tendsto (fun k ↦ cgLevelApprox μ k g t) U
        (𝓝 (Filter.limUnder U (fun k ↦ cgLevelApprox μ k g t))) := by
    have hmem : Set.Icc (-‖g‖) ‖g‖ ∈ U.map (fun k ↦ cgLevelApprox μ k g t) := by
      rw [Ultrafilter.mem_map]; filter_upwards with k
      rw [Set.mem_preimage, cgLevelApprox_eq_coeff]; exact abs_le.mp (abs_cgLevelCoeff_le μ k g _)
    obtain ⟨y, _, hy⟩ :=
      isCompact_Icc.ultrafilter_le_nhds' (U.map fun k ↦ cgLevelApprox μ k g t) hmem
    exact tendsto_nhds_limUnder ⟨y, hy⟩
  { toFun :=
      { toFun := fun g t ↦ Filter.limUnder U (fun k ↦ cgLevelApprox μ k g t)
        map_add' := fun g₁ g₂ ↦ by
          ext t
          exact tendsto_nhds_unique (hconv (g₁ + g₂) t) (((hconv g₁ t).add (hconv g₂ t)).congr
            fun k ↦ by simp only [cgLevelApprox_eq_coeff, cgLevelCoeff_add])
        map_smul' := fun c g ↦ by
          ext t
          exact tendsto_nhds_unique (hconv (c • g) t) ((tendsto_const_nhds.mul (hconv g t)).congr
            fun k ↦ by simp only [cgLevelApprox_eq_coeff, cgLevelCoeff_smul, RingHom.id_apply]) }
    map_one' := fun t ↦ tendsto_nhds_unique (hconv 1 t)
      (tendsto_const_nhds.congr fun k ↦ by simp only [cgLevelApprox_eq_coeff, cgLevelCoeff_one])
    nonneg' := fun g hg t ↦ ge_of_tendsto (hconv g t) <| Eventually.of_forall fun k ↦ by
      rw [cgLevelApprox_eq_coeff]; exact cgLevelCoeff_nonneg μ k hg _
    abs_le' := fun g t ↦ le_of_tendsto (continuous_abs.continuousAt.tendsto.comp (hconv g t)) <|
      Eventually.of_forall fun k ↦ by
        dsimp only [Function.comp_apply]; rw [cgLevelApprox_eq_coeff]
        exact abs_cgLevelCoeff_le μ k g _
    ae_eq' := fun g ↦ by
      have hlevy : ∀ᵐ t ∂μ,
          Tendsto (fun k ↦ (μ[(g : α → ℝ) | cgFiltration α k]) t) atTop
            (𝓝 ((μ[(g : α → ℝ) | ⨆ k, cgFiltration α k]) t)) :=
        tendsto_ae_condExp (ℱ := cgFiltration α) (g : α → ℝ)
      have htop : μ[(g : α → ℝ) | ⨆ k, cgFiltration α k] =ᵐ[μ] (g : α → ℝ) := by
        rw [iSup_cgFiltration]
        exact condExp_of_aestronglyMeasurable' le_rfl (Lp.aestronglyMeasurable g)
          ((Lp.memLp g).integrable le_top)
      have hae : ∀ᵐ t ∂μ, ∀ k, cgLevelApprox μ k g t = (μ[(g : α → ℝ) | cgFiltration α k]) t :=
        ae_all_iff.mpr fun k ↦ cgLevelApprox_ae_eq_condExp μ k g
      filter_upwards [hlevy, htop, hae] with t ht_lim ht_top ht_eq
      exact tendsto_nhds_unique (hconv g t) <| by
        rw [← ht_top]; exact (ht_lim.mono_left hU_le).congr fun k ↦ (ht_eq k).symm }

/-- Every countably generated probability space admits a positive linear lifting. -/
theorem exists_positiveLinearLifting_of_countablyGenerated
    (μ : Measure α) [IsProbabilityMeasure μ] : Nonempty (PositiveLinearLifting μ) :=
  ⟨positiveLinearLiftingOfCountablyGenerated μ⟩

end Construction

end PositiveLinearLifting

/-! ### 2. Weak-$*$ essentially bounded dual spaces -/

section WeakStarLInfty

/-- A weak-$*$ essentially bounded dual pre-map `q : α → StrongDual ℝ E` on `(α, μ)` is
weak-$*$ scalarly a.e. strongly measurable and admits a uniform constant `C ≥ 0` bounding
`|q t x| ≤ C * ‖x‖` `μ`-a.e. for every `x : E`. -/
structure WeakStarLInftyPre {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  /-- The underlying dual-valued map. -/
  toFun : α → StrongDual ℝ E
  /-- Weak-$*$ scalar measurability at every `x : E`. -/
  weakStarMeas : ∀ x : E, AEStronglyMeasurable (fun t ↦ toFun t x) μ
  /-- Uniform essential weak-$*$ operator bound. -/
  bound : ∃ C : ℝ, 0 ≤ C ∧ ∀ x : E, ∀ᵐ t ∂μ, |toFun t x| ≤ C * ‖x‖

namespace WeakStarLInftyPre

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Coerce a weak-$*$ dual pre-map to its underlying function `α → StrongDual ℝ E`. -/
instance : CoeFun (WeakStarLInftyPre μ E) (fun _ ↦ α → StrongDual ℝ E) := ⟨fun f ↦ f.toFun⟩

/-- Two weak-$*$ dual pre-maps agreeing at every point of `α` are equal. -/
@[ext] theorem ext {f g : WeakStarLInftyPre μ E} (h : ∀ t, f t = g t) : f = g := by
  cases f; cases g; congr; ext t x; exact congrArg (· x) (h t)

/-- Zero weak-$*$ dual pre-map. -/
instance : Zero (WeakStarLInftyPre μ E) :=
  ⟨{ toFun := 0, weakStarMeas := fun _ ↦ aestronglyMeasurable_zero,
     bound := ⟨0, le_rfl, fun _ ↦ ae_of_all _ fun _ ↦ by simp⟩ }⟩

@[simp] theorem coe_zero : ((0 : WeakStarLInftyPre μ E) : α → StrongDual ℝ E) = 0 := rfl

/-- Pointwise addition of weak-$*$ dual pre-maps. -/
instance : Add (WeakStarLInftyPre μ E) := ⟨fun f g ↦
  { toFun := f.toFun + g.toFun
    weakStarMeas := fun x ↦ (f.weakStarMeas x).add (g.weakStarMeas x)
    bound := by
      obtain ⟨C₁, hC₁, hb₁⟩ := f.bound; obtain ⟨C₂, hC₂, hb₂⟩ := g.bound
      refine ⟨C₁ + C₂, add_nonneg hC₁ hC₂, fun x ↦ ?_⟩
      filter_upwards [hb₁ x, hb₂ x] with t h₁ h₂
      calc |(f.toFun + g.toFun) t x| ≤ |f.toFun t x| + |g.toFun t x| := abs_add_le _ _
        _ ≤ (C₁ + C₂) * ‖x‖ := by rw [add_mul]; exact add_le_add h₁ h₂ }⟩

@[simp] theorem coe_add (f g : WeakStarLInftyPre μ E) :
    ((f + g : WeakStarLInftyPre μ E) : α → StrongDual ℝ E) = (f : α → StrongDual ℝ E) + g := rfl

/-- Pointwise negation of a weak-$*$ dual pre-map. -/
instance : Neg (WeakStarLInftyPre μ E) := ⟨fun f ↦
  { toFun := -f.toFun, weakStarMeas := fun x ↦ (f.weakStarMeas x).neg,
    bound := let ⟨C, hC, hb⟩ := f.bound; ⟨C, hC, fun x ↦ (hb x).mono fun _ h ↦ by simpa using h⟩ }⟩

@[simp] theorem coe_neg (f : WeakStarLInftyPre μ E) :
    ((-f : WeakStarLInftyPre μ E) : α → StrongDual ℝ E) = -(f : α → StrongDual ℝ E) := rfl

/-- Pointwise subtraction of weak-$*$ dual pre-maps. -/
instance : Sub (WeakStarLInftyPre μ E) := ⟨fun f g ↦
  { toFun := f.toFun - g.toFun
    weakStarMeas := fun x ↦ (f.weakStarMeas x).sub (g.weakStarMeas x)
    bound := by
      obtain ⟨C₁, hC₁, hb₁⟩ := f.bound; obtain ⟨C₂, hC₂, hb₂⟩ := g.bound
      refine ⟨C₁ + C₂, add_nonneg hC₁ hC₂, fun x ↦ ?_⟩
      filter_upwards [hb₁ x, hb₂ x] with t h₁ h₂
      calc |(f.toFun - g.toFun) t x| ≤ |f.toFun t x| + |g.toFun t x| := abs_sub _ _
        _ ≤ (C₁ + C₂) * ‖x‖ := by rw [add_mul]; exact add_le_add h₁ h₂ }⟩

@[simp] theorem coe_sub (f g : WeakStarLInftyPre μ E) :
    ((f - g : WeakStarLInftyPre μ E) : α → StrongDual ℝ E) = (f : α → StrongDual ℝ E) - g := rfl

/-- Pointwise real scalar multiplication of a weak-$*$ dual pre-map. -/
instance : SMul ℝ (WeakStarLInftyPre μ E) := ⟨fun c f ↦
  { toFun := fun t ↦ c • f.toFun t
    weakStarMeas := fun x ↦ (f.weakStarMeas x).const_mul c
    bound := by
      obtain ⟨C, hC, hb⟩ := f.bound
      refine ⟨|c| * C, mul_nonneg (abs_nonneg c) hC, fun x ↦ (hb x).mono fun t ht ↦ ?_⟩
      calc |(c • f.toFun t) x| = |c| * |f.toFun t x| := by simp [abs_mul]
        _ ≤ (|c| * C) * ‖x‖ := by
          rw [mul_assoc]; exact mul_le_mul_of_nonneg_left ht (abs_nonneg c) }⟩

@[simp] theorem coe_smul (c : ℝ) (f : WeakStarLInftyPre μ E) :
    ((c • f : WeakStarLInftyPre μ E) : α → StrongDual ℝ E) = fun t ↦ c • f t := rfl

/-- Set of admissible essential weak-$*$ operator bounds for `f : WeakStarLInftyPre μ E`. -/
@[expose] def boundSet (f : WeakStarLInftyPre μ E) : Set ℝ :=
  {C : ℝ | 0 ≤ C ∧ ∀ x : E, ∀ᵐ t ∂μ, |f t x| ≤ C * ‖x‖}

/-- The set of admissible weak-$*$ essential bounds is nonempty. -/
theorem boundSet_nonempty (f : WeakStarLInftyPre μ E) : f.boundSet.Nonempty := f.bound

/-- The set of admissible weak-$*$ essential bounds is bounded below by `0`. -/
theorem bddBelow_boundSet (f : WeakStarLInftyPre μ E) : BddBelow f.boundSet := ⟨0, fun _ h ↦ h.1⟩

/-- The essential weak-$*$ operator bound `sInf f.boundSet`. -/
@[expose] def boundInf (f : WeakStarLInftyPre μ E) : ℝ := sInf f.boundSet

/-- The infimal weak-$*$ essential operator bound is nonnegative. -/
theorem boundInf_nonneg (f : WeakStarLInftyPre μ E) : 0 ≤ f.boundInf :=
  Real.sInf_nonneg fun _ hC ↦ hC.1

/-- The infimal weak-$*$ essential operator bound is attained. -/
theorem boundInf_mem (f : WeakStarLInftyPre μ E) : f.boundInf ∈ f.boundSet := by
  refine ⟨f.boundInf_nonneg, fun x ↦ ?_⟩
  have hn : ∀ n : ℕ, ∃ C ∈ f.boundSet, C < f.boundInf + 1 / ((n : ℝ) + 1) := fun n ↦
    exists_lt_of_csInf_lt f.boundSet_nonempty (lt_add_of_pos_right _ (by positivity))
  choose Cn hCn_mem hCn_lt using hn
  have hae : ∀ᵐ t ∂μ, ∀ n : ℕ, |f t x| ≤ (f.boundInf + 1 / ((n : ℝ) + 1)) * ‖x‖ :=
    ae_all_iff.mpr fun n ↦ (hCn_mem n).2 x |>.mono fun _ ht ↦
      ht.trans (mul_le_mul_of_nonneg_right (hCn_lt n).le (norm_nonneg x))
  filter_upwards [hae] with t ht
  exact ge_of_tendsto (by simpa using (tendsto_const_nhds.add
    tendsto_one_div_add_atTop_nhds_zero_nat).mul_const ‖x‖) (Eventually.of_forall ht)

/-- Characterization of upper bounds on `f.boundInf`. -/
theorem boundInf_le_iff (f : WeakStarLInftyPre μ E) {C : ℝ} :
    f.boundInf ≤ C ↔ C ∈ f.boundSet :=
  ⟨fun h ↦ ⟨f.boundInf_nonneg.trans h, fun x ↦
    (f.boundInf_mem.2 x).mono fun _ ht ↦ ht.trans (mul_le_mul_of_nonneg_right h (norm_nonneg x))⟩,
   fun h ↦ csInf_le f.bddBelow_boundSet h⟩

/-- Weak-$*$ almost everywhere equal pre-maps have the same essential operator bound. -/
theorem boundInf_congr {f g : WeakStarLInftyPre μ E} (h : WeakStarAEEq μ f.toFun g.toFun) :
    f.boundInf = g.boundInf := by
  have heq : f.boundSet = g.boundSet := by
    ext C; simp only [boundSet, Set.mem_ofPred_eq]
    refine and_congr_right fun _ ↦ forall_congr' fun x ↦ ?_
    exact ⟨fun hx ↦ by filter_upwards [h x, hx] with t ht hle; rwa [← ht],
      fun hx ↦ by filter_upwards [h x, hx] with t ht hle; rwa [ht]⟩
  simp only [boundInf, heq]

end WeakStarLInftyPre

/-- Equivalence relation on `WeakStarLInftyPre μ E` given by `WeakStarAEEq μ`. -/
@[expose] def weakStarSetoid {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] : Setoid (WeakStarLInftyPre μ E) where
  r f g := WeakStarAEEq μ f.toFun g.toFun
  iseqv := ⟨fun f ↦ WeakStarAEEq.refl f.toFun, fun h ↦ h.symm, fun h₁ h₂ ↦ h₁.trans h₂⟩

/-- The weak-$*$ essentially bounded dual space $L^\infty_w(\mu; E^*)$, defined as
`WeakStarLInftyPre μ E` modulo `WeakStarAEEq μ`. -/
@[expose] def WeakStarLInfty {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] : Type _ :=
  Quotient (weakStarSetoid μ E)

namespace WeakStarLInfty

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Canonical quotient projection `WeakStarLInftyPre μ E → WeakStarLInfty μ E`. -/
@[expose] def mk (f : WeakStarLInftyPre μ E) : WeakStarLInfty μ E :=
  Quotient.mk (weakStarSetoid μ E) f

/-- Induction principle for the weak-$*$ quotient `WeakStarLInfty μ E`. -/
@[elab_as_elim]
theorem ind {motive : WeakStarLInfty μ E → Prop} (h : ∀ f, motive (mk f)) (u : WeakStarLInfty μ E) :
    motive u := Quotient.ind h u

/-- Quotient equality in `WeakStarLInfty μ E` is weak-$*$ almost everywhere equality. -/
theorem mk_eq_mk_iff {f g : WeakStarLInftyPre μ E} :
    mk f = mk g ↔ WeakStarAEEq μ f.toFun g.toFun := Quotient.eq

/-- Zero element of `WeakStarLInfty μ E`. -/
instance : Zero (WeakStarLInfty μ E) := ⟨mk 0⟩

/-- Addition on `WeakStarLInfty μ E`. -/
instance : Add (WeakStarLInfty μ E) :=
  ⟨Quotient.map₂ (· + ·) fun _ _ hf _ _ hg ↦ WeakStarAEEq.add hf hg⟩

/-- Negation on `WeakStarLInfty μ E`. -/
instance : Neg (WeakStarLInfty μ E) := ⟨Quotient.map (-·) fun _ _ h ↦ WeakStarAEEq.neg h⟩

/-- Subtraction on `WeakStarLInfty μ E`. -/
instance : Sub (WeakStarLInfty μ E) :=
  ⟨Quotient.map₂ (· - ·) fun _ _ hf _ _ hg ↦ WeakStarAEEq.sub hf hg⟩

/-- Real scalar multiplication on `WeakStarLInfty μ E`. -/
instance : SMul ℝ (WeakStarLInfty μ E) :=
  ⟨fun c ↦ Quotient.map (c • ·) fun _ _ h ↦ WeakStarAEEq.const_smul h c⟩

@[simp] theorem mk_zero : mk (0 : WeakStarLInftyPre μ E) = 0 := rfl

@[simp] theorem mk_add (f g : WeakStarLInftyPre μ E) : mk (f + g) = mk f + mk g := rfl

@[simp] theorem mk_neg (f : WeakStarLInftyPre μ E) : mk (-f) = -mk f := rfl

@[simp] theorem mk_sub (f g : WeakStarLInftyPre μ E) : mk (f - g) = mk f - mk g := rfl

@[simp] theorem mk_smul (c : ℝ) (f : WeakStarLInftyPre μ E) : mk (c • f) = c • mk f := rfl

/-- Pointwise equal pre-maps define equal classes in `WeakStarLInfty μ E`. -/
theorem mk_eq_of_forall {f g : WeakStarLInftyPre μ E} (h : ∀ t, f.toFun t = g.toFun t) :
    mk f = mk g := mk_eq_mk_iff.mpr <| WeakStarAEEq.of_ae_eq (ae_of_all _ h)

/-- Additive commutative group structure on `WeakStarLInfty μ E`. -/
instance : AddCommGroup (WeakStarLInfty μ E) where
  add_assoc u v w := by
    induction u using ind with | h f =>
    induction v using ind with | h g =>
    induction w using ind with | h h => exact mk_eq_of_forall fun t ↦ add_assoc (f.toFun t) _ _
  zero_add u := by induction u using ind with | h f => exact mk_eq_of_forall fun _ ↦ zero_add _
  add_zero u := by induction u using ind with | h f => exact mk_eq_of_forall fun _ ↦ add_zero _
  neg_add_cancel u := by
    induction u using ind with | h f => exact mk_eq_of_forall fun _ ↦ neg_add_cancel _
  add_comm u v := by
    induction u using ind with | h f =>
    induction v using ind with | h g => exact mk_eq_of_forall fun t ↦ add_comm _ (g.toFun t)
  sub_eq_add_neg u v := by
    induction u using ind with | h f =>
    induction v using ind with | h g => exact mk_eq_of_forall fun t ↦ sub_eq_add_neg _ (g.toFun t)
  nsmul := nsmulRec
  zsmul := zsmulRec

/-- Real vector space structure on `WeakStarLInfty μ E`. -/
instance : Module ℝ (WeakStarLInfty μ E) where
  one_smul u := by induction u using ind with | h f => exact mk_eq_of_forall fun _ ↦ one_smul ℝ _
  mul_smul a b u := by
    induction u using ind with | h f => exact mk_eq_of_forall fun t ↦ mul_smul a b (f.toFun t)
  smul_zero a := mk_eq_of_forall fun _ ↦ smul_zero a
  smul_add a u v := by
    induction u using ind with | h f =>
    induction v using ind with | h g => exact mk_eq_of_forall fun t ↦ smul_add a _ (g.toFun t)
  add_smul a b u := by
    induction u using ind with | h f => exact mk_eq_of_forall fun t ↦ add_smul a b (f.toFun t)
  zero_smul u := by induction u using ind with | h f => exact mk_eq_of_forall fun _ ↦ zero_smul ℝ _

/-- Weak-$*$ essential operator norm on `WeakStarLInfty μ E`. -/
instance : Norm (WeakStarLInfty μ E) where
  norm := Quotient.lift WeakStarLInftyPre.boundInf fun _ _ h ↦ WeakStarLInftyPre.boundInf_congr h

/-- Formula for `‖mk f‖` as the infimum of admissible essential operator bounds. -/
theorem norm_mk (f : WeakStarLInftyPre μ E) :
    ‖mk f‖ = sInf {C : ℝ | 0 ≤ C ∧ ∀ x : E, ∀ᵐ t ∂μ, |f t x| ≤ C * ‖x‖} := rfl

/-- Equality of `‖mk f‖` with `f.boundInf`. -/
theorem norm_mk_eq_boundInf (f : WeakStarLInftyPre μ E) : ‖mk f‖ = f.boundInf := rfl

/-- Norm attainment: `|f t x| ≤ ‖mk f‖ * ‖x‖` holds `μ`-almost everywhere for every `x : E`. -/
theorem ae_abs_le_norm (f : WeakStarLInftyPre μ E) (x : E) :
    ∀ᵐ t ∂μ, |f t x| ≤ ‖mk f‖ * ‖x‖ := f.boundInf_mem.2 x

/-- Characterization of upper bounds on `‖mk f‖`. -/
theorem norm_mk_le_iff (f : WeakStarLInftyPre μ E) {C : ℝ} :
    ‖mk f‖ ≤ C ↔ 0 ≤ C ∧ ∀ x : E, ∀ᵐ t ∂μ, |f t x| ≤ C * ‖x‖ := f.boundInf_le_iff

/-- Verification of the `NormedSpace.Core` axioms for `WeakStarLInfty μ E`. -/
theorem normedSpaceCore : NormedSpace.Core ℝ (WeakStarLInfty μ E) where
  norm_nonneg u := by induction u using ind with | h f => exact f.boundInf_nonneg
  norm_triangle u v := by
    induction u using ind with | h f =>
    induction v using ind with | h g =>
    rw [← mk_add, norm_mk_le_iff]
    refine ⟨add_nonneg f.boundInf_nonneg g.boundInf_nonneg, fun x ↦ ?_⟩
    filter_upwards [ae_abs_le_norm f x, ae_abs_le_norm g x] with t hf hg
    calc |(f + g) t x| ≤ |f t x| + |g t x| := abs_add_le _ _
      _ ≤ (‖mk f‖ + ‖mk g‖) * ‖x‖ := by rw [add_mul]; exact add_le_add hf hg
  norm_smul c u := by
    induction u using ind with | h f =>
    rw [← mk_smul, Real.norm_eq_abs]
    by_cases hc : c = 0
    · subst hc; rw [mk_smul, zero_smul, abs_zero, zero_mul, ← mk_zero]
      exact le_antisymm ((norm_mk_le_iff 0).mpr ⟨le_rfl, fun _ ↦ ae_of_all _ fun _ ↦ by simp⟩)
        (WeakStarLInftyPre.boundInf_nonneg 0)
    · have hc_abs : 0 < |c| := abs_pos.mpr hc
      refine le_antisymm ?_ ?_
      · rw [norm_mk_le_iff]
        refine ⟨mul_nonneg hc_abs.le f.boundInf_nonneg, fun x ↦ (ae_abs_le_norm f x).mono ?_⟩
        intro t ht; calc |((c • f) t) x| = |c| * |f t x| := by simp [abs_mul]
          _ ≤ (|c| * ‖mk f‖) * ‖x‖ := by
            rw [mul_assoc]; exact mul_le_mul_of_nonneg_left ht hc_abs.le
      · rw [← le_div_iff₀' hc_abs, div_eq_inv_mul, ← abs_inv, norm_mk_le_iff]
        refine ⟨mul_nonneg (abs_nonneg c⁻¹) ((c • f).boundInf_nonneg), fun x ↦ ?_⟩
        filter_upwards [ae_abs_le_norm (c • f) x] with t ht
        calc |f t x| = |c⁻¹| * |(c • f) t x| := by rw [← abs_mul]; simp [hc]
          _ ≤ (|c⁻¹| * ‖mk (c • f)‖) * ‖x‖ := by
            rw [mul_assoc]; exact mul_le_mul_of_nonneg_left ht (abs_nonneg c⁻¹)
  norm_eq_zero_iff u := by
    induction u using ind with | h f =>
    refine ⟨fun h0 ↦ ?_, fun h0 ↦ ?_⟩
    · rw [← mk_zero, mk_eq_mk_iff, weakStarAEEq_iff]; intro x
      filter_upwards [ae_abs_le_norm f x] with t ht
      rw [h0, zero_mul] at ht; simpa using abs_nonpos_iff.mp ht
    · rw [h0, ← mk_zero]
      exact le_antisymm ((norm_mk_le_iff 0).mpr ⟨le_rfl, fun _ ↦ ae_of_all _ fun _ ↦ by simp⟩)
        (WeakStarLInftyPre.boundInf_nonneg 0)

/-- Normed additive commutative group structure on `WeakStarLInfty μ E`. -/
instance : NormedAddCommGroup (WeakStarLInfty μ E) := NormedAddCommGroup.ofCore normedSpaceCore

/-- Real normed vector space structure on `WeakStarLInfty μ E`. -/
instance : NormedSpace ℝ (WeakStarLInfty μ E) := NormedSpace.ofCore normedSpaceCore

end WeakStarLInfty

end WeakStarLInfty

/-! ### 3. Pairing with Bochner $L^1$ and the Ionescu Tulcea dual isomorphism -/

section PairingAndDual

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

namespace WeakStarLInftyPre

/-- For `f : WeakStarLInftyPre μ E` and `g : Lp E 1 μ`, `t ↦ f t (g t)` is `μ`-integrable. -/
theorem integrable_eval (f : WeakStarLInftyPre μ E) (g : Lp E 1 μ) :
    Integrable (fun t ↦ f t (g t)) μ := by
  have hmeas : AEStronglyMeasurable (fun t ↦ f t (g t)) μ :=
    aestronglyMeasurable_eval_of_weakStar f.weakStarMeas (Lp.aestronglyMeasurable g)
  have hdom : ∀ᵐ t ∂μ, |f t (g t)| ≤ ‖WeakStarLInfty.mk f‖ * ‖g t‖ :=
    ae_abs_eval_le_of_dom (WeakStarLInfty.ae_abs_le_norm f) (Lp.aestronglyMeasurable g)
  refine ((L1.integrable_coeFn g).norm.const_mul ‖WeakStarLInfty.mk f‖).mono' hmeas ?_
  filter_upwards [hdom] with t ht
  simpa [Real.norm_eq_abs] using ht

end WeakStarLInftyPre

/-- Canonical bilinear pairing between `WeakStarLInfty μ E` and `Lp E 1 μ`, defined by
`⟨[q], f⟩ = ∫ t, q t (f t) ∂μ`. -/
@[expose] def weakStarLInftyPairing (u : WeakStarLInfty μ E) (g : Lp E 1 μ) : ℝ :=
  Quotient.liftOn u (fun f ↦ ∫ t, f t (g t) ∂μ) fun _ _ h ↦
    integral_congr_ae (WeakStarAEEq.eval_ae_eq h (Lp.aestronglyMeasurable g))

@[simp] theorem weakStarLInftyPairing_mk (f : WeakStarLInftyPre μ E) (g : Lp E 1 μ) :
    weakStarLInftyPairing (WeakStarLInfty.mk f) g = ∫ t, f t (g t) ∂μ := rfl

/-- Explicit integral formula for the canonical pairing on a representative `f`. -/
theorem weakStarLInftyPairing_eq_integral (f : WeakStarLInftyPre μ E) (g : Lp E 1 μ) :
    weakStarLInftyPairing (WeakStarLInfty.mk f) g = ∫ t, f t (g t) ∂μ := rfl

/-- Additivity of `weakStarLInftyPairing` in its first argument. -/
theorem weakStarLInftyPairing_add_left (u v : WeakStarLInfty μ E) (g : Lp E 1 μ) :
    weakStarLInftyPairing (u + v) g = weakStarLInftyPairing u g + weakStarLInftyPairing v g := by
  induction u using WeakStarLInfty.ind with | h f₁ =>
  induction v using WeakStarLInfty.ind with | h f₂ =>
  rw [← WeakStarLInfty.mk_add, weakStarLInftyPairing_mk, weakStarLInftyPairing_mk,
    weakStarLInftyPairing_mk]
  exact integral_add (f₁.integrable_eval g) (f₂.integrable_eval g)

/-- Real homogeneity of `weakStarLInftyPairing` in its first argument. -/
theorem weakStarLInftyPairing_smul_left (c : ℝ) (u : WeakStarLInfty μ E) (g : Lp E 1 μ) :
    weakStarLInftyPairing (c • u) g = c * weakStarLInftyPairing u g := by
  induction u using WeakStarLInfty.ind with | h f =>
  rw [← WeakStarLInfty.mk_smul, weakStarLInftyPairing_mk, weakStarLInftyPairing_mk]
  simpa [smul_eq_mul] using integral_const_mul c (fun t ↦ f t (g t))

/-- Additivity of `weakStarLInftyPairing` in its `L^1` argument. -/
theorem weakStarLInftyPairing_add_right (u : WeakStarLInfty μ E) (g₁ g₂ : Lp E 1 μ) :
    weakStarLInftyPairing u (g₁ + g₂) =
      weakStarLInftyPairing u g₁ + weakStarLInftyPairing u g₂ := by
  induction u using WeakStarLInfty.ind with | h f =>
  simp only [weakStarLInftyPairing_mk]
  have hae : (fun t ↦ f t ((g₁ + g₂ : Lp E 1 μ) t)) =ᵐ[μ] fun t ↦ f t (g₁ t) + f t (g₂ t) := by
    filter_upwards [Lp.coeFn_add g₁ g₂] with t ht; rw [ht, Pi.add_apply, map_add]
  rw [integral_congr_ae hae]; exact integral_add (f.integrable_eval g₁) (f.integrable_eval g₂)

/-- Real homogeneity of `weakStarLInftyPairing` in its `L^1` argument. -/
theorem weakStarLInftyPairing_smul_right (u : WeakStarLInfty μ E) (c : ℝ) (g : Lp E 1 μ) :
    weakStarLInftyPairing u (c • g) = c * weakStarLInftyPairing u g := by
  induction u using WeakStarLInfty.ind with | h f =>
  simp only [weakStarLInftyPairing_mk]
  have hae : (fun t ↦ f t ((c • g : Lp E 1 μ) t)) =ᵐ[μ] fun t ↦ c * f t (g t) := by
    filter_upwards [Lp.coeFn_smul c g] with t ht; rw [ht, Pi.smul_apply, map_smul, smul_eq_mul]
  rw [integral_congr_ae hae]; exact integral_const_mul c (fun t ↦ f t (g t))

/-- Operator-norm bound `|⟨u, g⟩| ≤ ‖u‖ * ‖g‖` for the weak-$*$--`L^1` pairing. -/
theorem abs_weakStarLInftyPairing_le (u : WeakStarLInfty μ E) (g : Lp E 1 μ) :
    |weakStarLInftyPairing u g| ≤ ‖u‖ * ‖g‖ := by
  induction u using WeakStarLInfty.ind with | h f =>
  rw [weakStarLInftyPairing_mk]
  have hdom : ∀ᵐ t ∂μ, |f t (g t)| ≤ ‖WeakStarLInfty.mk f‖ * ‖g t‖ :=
    ae_abs_eval_le_of_dom (WeakStarLInfty.ae_abs_le_norm f) (Lp.aestronglyMeasurable g)
  calc |∫ t, f t (g t) ∂μ| ≤ ∫ t, |f t (g t)| ∂μ := abs_integral_le_integral_abs
    _ ≤ ∫ t, ‖WeakStarLInfty.mk f‖ * ‖g t‖ ∂μ :=
        integral_mono_ae (f.integrable_eval g).abs ((L1.integrable_coeFn g).norm.const_mul _) hdom
    _ = ‖WeakStarLInfty.mk f‖ * ‖g‖ := by rw [integral_const_mul, L1.norm_eq_integral_norm]

/-- Continuous linear functional on `Lp E 1 μ` induced by `u : WeakStarLInfty μ E`. -/
@[expose] def weakStarLInftyToDualL1CLM (u : WeakStarLInfty μ E) : StrongDual ℝ (Lp E 1 μ) :=
  LinearMap.mkContinuous
    { toFun := weakStarLInftyPairing u
      map_add' := weakStarLInftyPairing_add_right u
      map_smul' := fun c g ↦ by
        simpa [RingHom.id_apply, smul_eq_mul] using weakStarLInftyPairing_smul_right u c g }
    ‖u‖ fun g ↦ by
      change |weakStarLInftyPairing u g| ≤ ‖u‖ * ‖g‖
      exact abs_weakStarLInftyPairing_le u g

variable (μ E) in
/-- On any `σ`-finite measure space `(α, μ)`, the integral pairing embeds `WeakStarLInfty μ E`
isometrically into `StrongDual ℝ (Lp E 1 μ)`. -/
@[expose] def weakStarLInftyToDualL1 [SigmaFinite μ] :
    WeakStarLInfty μ E →ₗᵢ[ℝ] StrongDual ℝ (Lp E 1 μ) where
  toFun := weakStarLInftyToDualL1CLM
  map_add' u v := by
    ext g; exact weakStarLInftyPairing_add_left u v g
  map_smul' c u := by
    ext g; exact weakStarLInftyPairing_smul_left c u g
  norm_map' u := by
    refine le_antisymm ?_ ?_
    · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg u) fun g ↦ ?_
      change |weakStarLInftyPairing u g| ≤ ‖u‖ * ‖g‖
      exact abs_weakStarLInftyPairing_le u g
    · induction u using WeakStarLInfty.ind with | h f =>
      rw [WeakStarLInfty.norm_mk_le_iff]
      refine ⟨norm_nonneg _, fun x ↦ ?_⟩
      let Φ : StrongDual ℝ (Lp E 1 μ) := weakStarLInftyToDualL1CLM (WeakStarLInfty.mk f)
      have htop : eLpNorm (fun t ↦ f t x) ∞ μ ≤ ‖Φ‖ₑ * ‖x‖ₑ := by
        refine (f.weakStarMeas x).eLpNorm_top_le_of_forall_enorm_integral_mul_le fun g hg ↦ ?_
        let gL : Lp ℝ 1 μ := hg.toLp g
        let G : Lp E 1 μ := (ContinuousLinearMap.toSpanSingleton ℝ x).compLpL 1 μ gL
        have hGae : (G : α → E) =ᵐ[μ] fun t ↦ g t • x := by
          filter_upwards [ContinuousLinearMap.coeFn_compLpL
            (ContinuousLinearMap.toSpanSingleton ℝ x) gL, hg.coeFn_toLp] with t ht₁ ht₂
          rw [ht₁, ContinuousLinearMap.toSpanSingleton_apply, ht₂]
        have hint : ∫ t, f t x * g t ∂μ = Φ G := by
          change ∫ t, f t x * g t ∂μ = weakStarLInftyPairing (WeakStarLInfty.mk f) G
          rw [weakStarLInftyPairing_mk]
          refine integral_congr_ae (hGae.mono fun t ht ↦ ?_)
          dsimp only
          rw [ht, map_smul, smul_eq_mul, mul_comm]
        have hGnorm : ‖G‖ ≤ ‖x‖ * ‖gL‖ := by
          calc ‖G‖ ≤ ‖ContinuousLinearMap.toSpanSingleton ℝ x‖ * ‖gL‖ :=
                ContinuousLinearMap.norm_compLp_le _ _
            _ = ‖x‖ * ‖gL‖ := by rw [ContinuousLinearMap.norm_toSpanSingleton]
        have hGenorm : ‖G‖ₑ ≤ ‖x‖ₑ * eLpNorm g 1 μ := by
          have h1 : ‖G‖ₑ ≤ ‖x‖ₑ * ‖gL‖ₑ := by
            simpa only [← ofReal_norm, ENNReal.ofReal_mul (norm_nonneg x)] using
              ENNReal.ofReal_le_ofReal hGnorm
          have h2 : ‖gL‖ₑ = eLpNorm g 1 μ := by
            rw [MeasureTheory.Lp.eNorm_def]
            exact eLpNorm_congr_ae hg.coeFn_toLp
          rwa [h2] at h1
        have hΦG : ‖Φ G‖ₑ ≤ ‖Φ‖ₑ * ‖G‖ₑ := by
          simpa only [← ofReal_norm, ENNReal.ofReal_mul (norm_nonneg Φ)] using
            ENNReal.ofReal_le_ofReal (Φ.le_opNorm G)
        calc ‖∫ t, f t x * g t ∂μ‖ₑ = ‖Φ G‖ₑ := by rw [hint]
          _ ≤ ‖Φ‖ₑ * ‖G‖ₑ := hΦG
          _ ≤ ‖Φ‖ₑ * (‖x‖ₑ * eLpNorm g 1 μ) := by gcongr
          _ = (‖Φ‖ₑ * ‖x‖ₑ) * eLpNorm g 1 μ := (mul_assoc _ _ _).symm
      rw [eLpNorm_exponent_top (f.weakStarMeas x)] at htop
      filter_upwards [ae_le_eLpNormEssSup (f := fun t ↦ f t x) (μ := μ)] with t ht
      have hle : ‖f t x‖ₑ ≤ ‖Φ‖ₑ * ‖x‖ₑ := ht.trans htop
      have hne : ‖Φ‖ₑ * ‖x‖ₑ ≠ ⊤ := ENNReal.mul_ne_top eNorm_ne_top eNorm_ne_top
      simpa [Real.norm_eq_abs, ENNReal.toReal_mul] using ENNReal.toReal_mono hne hle

@[simp]
theorem weakStarLInftyToDualL1_apply [SigmaFinite μ] (u : WeakStarLInfty μ E) (g : Lp E 1 μ) :
    weakStarLInftyToDualL1 μ E u g = weakStarLInftyPairing u g := rfl

@[simp]
theorem weakStarLInftyToDualL1_mk_apply [SigmaFinite μ] (f : WeakStarLInftyPre μ E)
    (g : Lp E 1 μ) :
    weakStarLInftyToDualL1 μ E (WeakStarLInfty.mk f) g = ∫ t, f t (g t) ∂μ := rfl

section LiftingRepresentation

/-- Scalar testing functional `f ↦ Λ (f • x)` on `Lp ℝ 1 μ`. -/
@[expose] def scalarEvalCLM (Λ : StrongDual ℝ (Lp E 1 μ)) (x : E) : StrongDual ℝ (Lp ℝ 1 μ) :=
  Λ.comp ((ContinuousLinearMap.toSpanSingleton ℝ x).compLpL 1 μ)

private theorem scalarEvalCLM_add (Λ : StrongDual ℝ (Lp E 1 μ)) (x y : E) :
    scalarEvalCLM Λ (x + y) = scalarEvalCLM Λ x + scalarEvalCLM Λ y := by
  ext f
  have hcomp : ((ContinuousLinearMap.toSpanSingleton ℝ (x + y)).compLpL 1 μ) f =
      ((ContinuousLinearMap.toSpanSingleton ℝ x).compLpL 1 μ) f +
        ((ContinuousLinearMap.toSpanSingleton ℝ y).compLpL 1 μ) f := by
    rw [Lp.ext_iff]
    filter_upwards [ContinuousLinearMap.coeFn_compLpL
        (ContinuousLinearMap.toSpanSingleton ℝ (x + y)) f,
      ContinuousLinearMap.coeFn_compLpL (ContinuousLinearMap.toSpanSingleton ℝ x) f,
      ContinuousLinearMap.coeFn_compLpL (ContinuousLinearMap.toSpanSingleton ℝ y) f,
      Lp.coeFn_add ((ContinuousLinearMap.toSpanSingleton ℝ x).compLpL 1 μ f)
        ((ContinuousLinearMap.toSpanSingleton ℝ y).compLpL 1 μ f)] with t hxy hx hy hadd
    rw [hxy, hadd, Pi.add_apply, hx, hy]
    simp [smul_add]
  simp [scalarEvalCLM, hcomp]

private theorem scalarEvalCLM_smul (Λ : StrongDual ℝ (Lp E 1 μ)) (c : ℝ) (x : E) :
    scalarEvalCLM Λ (c • x) = c • scalarEvalCLM Λ x := by
  ext f
  have hcomp : ((ContinuousLinearMap.toSpanSingleton ℝ (c • x)).compLpL 1 μ) f =
      c • ((ContinuousLinearMap.toSpanSingleton ℝ x).compLpL 1 μ) f := by
    rw [Lp.ext_iff]
    filter_upwards [ContinuousLinearMap.coeFn_compLpL
        (ContinuousLinearMap.toSpanSingleton ℝ (c • x)) f,
      ContinuousLinearMap.coeFn_compLpL (ContinuousLinearMap.toSpanSingleton ℝ x) f,
      Lp.coeFn_smul c ((ContinuousLinearMap.toSpanSingleton ℝ x).compLpL 1 μ f)] with t hcx hx hs
    rw [hcx, hs, Pi.smul_apply, hx]
    simp [smul_smul, mul_comm]
  simp [scalarEvalCLM, hcomp]

private theorem norm_scalarEvalCLM_le (Λ : StrongDual ℝ (Lp E 1 μ)) (x : E) :
    ‖scalarEvalCLM Λ x‖ ≤ ‖Λ‖ * ‖x‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (norm_nonneg Λ) (norm_nonneg x))
    fun f ↦ ?_
  calc ‖scalarEvalCLM Λ x f‖
      ≤ ‖Λ‖ * ‖(ContinuousLinearMap.toSpanSingleton ℝ x).compLpL 1 μ f‖ := Λ.le_opNorm _
    _ ≤ ‖Λ‖ * (‖ContinuousLinearMap.toSpanSingleton ℝ x‖ * ‖f‖) :=
        mul_le_mul_of_nonneg_left (ContinuousLinearMap.norm_compLp_le _ _) (norm_nonneg Λ)
    _ = ‖Λ‖ * ‖x‖ * ‖f‖ := by rw [ContinuousLinearMap.norm_toSpanSingleton]; ring

private theorem toSpanSingleton_compLpL_indicatorConstLp {s : Set α} (hs : MeasurableSet s)
    (hμs : μ s ≠ ∞) (x : E) :
    (ContinuousLinearMap.toSpanSingleton ℝ x).compLpL 1 μ (indicatorConstLp 1 hs hμs (1 : ℝ)) =
      indicatorConstLp 1 hs hμs x := by
  ext1
  filter_upwards [ContinuousLinearMap.coeFn_compLpL (ContinuousLinearMap.toSpanSingleton ℝ x)
      (indicatorConstLp 1 hs hμs (1 : ℝ)),
    indicatorConstLp_coeFn (μ := μ) (p := 1) (hs := hs) (hμs := hμs) (c := (1 : ℝ)),
    indicatorConstLp_coeFn (μ := μ) (p := 1) (hs := hs) (hμs := hμs) (c := x)] with t h1 h2 h3
  rw [h1, h2, h3]
  by_cases ht : t ∈ s <;> simp [ht]

variable [IsFiniteMeasure μ]

/-- Pointwise dual-valued lifting `α → StrongDual ℝ E` associated to `Λ : StrongDual ℝ (Lp E 1 μ)`
and a positive linear lifting `ρ : PositiveLinearLifting μ`. -/
@[expose] def strongDualLift (ρ : PositiveLinearLifting μ) (Λ : StrongDual ℝ (Lp E 1 μ))
    (t : α) : StrongDual ℝ E :=
  LinearMap.mkContinuous
    { toFun := fun x ↦ ρ ((Lp.dualOneEquiv ℝ μ).symm (scalarEvalCLM Λ x)) t
      map_add' := fun x y ↦ by
        rw [scalarEvalCLM_add, map_add, ρ.map_add]
      map_smul' := fun c x ↦ by
        rw [scalarEvalCLM_smul, map_smul, ρ.map_smul, RingHom.id_apply, smul_eq_mul] }
    ‖Λ‖ fun x ↦ by
      rw [Real.norm_eq_abs]
      calc |ρ ((Lp.dualOneEquiv ℝ μ).symm (scalarEvalCLM Λ x)) t|
          ≤ ‖(Lp.dualOneEquiv ℝ μ).symm (scalarEvalCLM Λ x)‖ := ρ.abs_le _ t
        _ = ‖scalarEvalCLM Λ x‖ := LinearIsometryEquiv.norm_map _ _
        _ ≤ ‖Λ‖ * ‖x‖ := norm_scalarEvalCLM_le Λ x

@[simp] theorem strongDualLift_apply (ρ : PositiveLinearLifting μ) (Λ : StrongDual ℝ (Lp E 1 μ))
    (t : α) (x : E) :
    strongDualLift ρ Λ t x = ρ ((Lp.dualOneEquiv ℝ μ).symm (scalarEvalCLM Λ x)) t := rfl

/-- Everywhere operator-norm bound `‖strongDualLift ρ Λ t‖ ≤ ‖Λ‖`. -/
theorem norm_strongDualLift_le (ρ : PositiveLinearLifting μ) (Λ : StrongDual ℝ (Lp E 1 μ))
    (t : α) : ‖strongDualLift ρ Λ t‖ ≤ ‖Λ‖ := LinearMap.mkContinuous_norm_le _ (norm_nonneg Λ) _

/-- Weak-$*$ scalar almost everywhere strong measurability of `strongDualLift ρ Λ`. -/
theorem aestronglyMeasurable_strongDualLift_apply (ρ : PositiveLinearLifting μ)
    (Λ : StrongDual ℝ (Lp E 1 μ)) (x : E) :
    AEStronglyMeasurable (fun t ↦ strongDualLift ρ Λ t x) μ :=
  (Lp.aestronglyMeasurable _).congr
    (ρ.ae_eq ((Lp.dualOneEquiv ℝ μ).symm (scalarEvalCLM Λ x))).symm

/-- Package `strongDualLift ρ Λ` as a `WeakStarLInftyPre μ E`. -/
def strongDualLiftPre (ρ : PositiveLinearLifting μ) (Λ : StrongDual ℝ (Lp E 1 μ)) :
    WeakStarLInftyPre μ E where
  toFun := strongDualLift ρ Λ
  weakStarMeas := aestronglyMeasurable_strongDualLift_apply ρ Λ
  bound := ⟨‖Λ‖, norm_nonneg Λ, fun x ↦ ae_of_all _ fun t ↦ by
    simpa [Real.norm_eq_abs] using (strongDualLift ρ Λ t).le_opNorm_of_le
      (le_rfl) |>.trans (mul_le_mul_of_nonneg_right (norm_strongDualLift_le ρ Λ t)
        (norm_nonneg x))⟩

/-- Integrability of `t ↦ strongDualLift ρ Λ t (f t)` for every `f : Lp E 1 μ`. -/
theorem integrable_strongDualLift_comp (ρ : PositiveLinearLifting μ)
    (Λ : StrongDual ℝ (Lp E 1 μ)) (f : Lp E 1 μ) :
    Integrable (fun t ↦ strongDualLift ρ Λ t (f t)) μ := (strongDualLiftPre ρ Λ).integrable_eval f

/-- Integral representation `∫ t, strongDualLift ρ Λ t (f t) ∂μ = Λ f` for all `f : Lp E 1 μ`. -/
theorem integral_strongDualLift_comp (ρ : PositiveLinearLifting μ)
    (Λ : StrongDual ℝ (Lp E 1 μ)) (f : Lp E 1 μ) :
    ∫ t, strongDualLift ρ Λ t (f t) ∂μ = Λ f := by
  let Φ : StrongDual ℝ (Lp E 1 μ) :=
    weakStarLInftyToDualL1 μ E (WeakStarLInfty.mk (strongDualLiftPre ρ Λ))
  have hΦΛ : Φ = Λ := by
    ext g
    induction g using Lp.induction ENNReal.one_ne_top with
    | @indicatorConst c s hs hμs =>
      have hΦ : Φ (indicatorConstLp 1 hs hμs.ne c) = ∫ t, strongDualLift ρ Λ t
          ((indicatorConstLp 1 hs hμs.ne c : Lp E 1 μ) t) ∂μ := rfl
      have hae : (fun t ↦ strongDualLift ρ Λ t ((indicatorConstLp 1 hs hμs.ne c : Lp E 1 μ) t))
          =ᵐ[μ] s.indicator (fun t ↦ strongDualLift ρ Λ t c) := by
        filter_upwards [indicatorConstLp_coeFn (μ := μ) (p := 1) (hs := hs) (hμs := hμs.ne)
            (c := c)] with t ht
        rw [ht]
        by_cases hmem : t ∈ s
        · simp [Set.indicator_of_mem hmem]
        · rw [Set.indicator_of_notMem hmem, map_zero, Set.indicator_of_notMem hmem]
      have hae₂ : (fun t ↦ strongDualLift ρ Λ t c) =ᵐ[μ]
          ((Lp.dualOneEquiv ℝ μ).symm (scalarEvalCLM Λ c) : α → ℝ) := ρ.ae_eq _
      rw [Lp.simpleFunc.coe_indicatorConst, hΦ, integral_congr_ae hae, integral_indicator hs,
        setIntegral_congr_ae hs (hae₂.mono fun _ hx _ ↦ hx),
        Lp.setIntegral_dualOneEquiv_symm (scalarEvalCLM Λ c) hs]
      simp [scalarEvalCLM, toSpanSingleton_compLpL_indicatorConstLp hs hμs.ne c]
    | add _ _ _ hf hg => rw [map_add, map_add, hf, hg]
    | isClosed => exact isClosed_eq Φ.continuous Λ.continuous
  exact congrArg (· f) hΦΛ

/-- Order positivity of `strongDualLift`: if `E` is preordered and `Λ` is nonnegative on
a.e.-nonnegative elements of `Lp E 1 μ`, then `strongDualLift ρ Λ t x ≥ 0` for all `t` and all
`x ≥ 0`. -/
theorem strongDualLift_nonneg [Preorder E] (ρ : PositiveLinearLifting μ)
    (Λ : StrongDual ℝ (Lp E 1 μ)) (hΛ : ∀ f : Lp E 1 μ, (∀ᵐ t ∂μ, 0 ≤ f t) → 0 ≤ Λ f)
    (t : α) {x : E} (hx : 0 ≤ x) : 0 ≤ strongDualLift ρ Λ t x := by
  let d : Lp ℝ ∞ μ := (Lp.dualOneEquiv ℝ μ).symm (scalarEvalCLM Λ x)
  have hd_nn : ∀ s : Set α, MeasurableSet s → μ s < ∞ → 0 ≤ ∫ y in s, d y ∂μ := fun s hs _ ↦ by
    rw [Lp.setIntegral_dualOneEquiv_symm (scalarEvalCLM Λ x) hs]
    change 0 ≤ Λ ((ContinuousLinearMap.toSpanSingleton ℝ x).compLpL 1 μ
      (indicatorConstLp 1 hs (measure_ne_top μ s) (1 : ℝ)))
    rw [toSpanSingleton_compLpL_indicatorConstLp hs (measure_ne_top μ s) x]
    refine hΛ _ ?_
    filter_upwards [indicatorConstLp_coeFn (μ := μ) (p := 1) (hs := hs)
      (hμs := measure_ne_top μ s) (c := x)] with y hy
    rw [hy]
    by_cases hmem : y ∈ s <;> simp [hmem, hx]
  have hd_pos : 0 ≤ d := by
    rw [← Lp.coeFn_nonneg]
    exact ae_nonneg_of_forall_setIntegral_nonneg ((Lp.memLp d).integrable le_top) hd_nn
  exact ρ.nonneg hd_pos t

/-- Unitality of `strongDualLift`: if `Λ` sends indicators of `e₁` to the measure of the set,
then `strongDualLift ρ Λ t e₁ = 1` at every point `t : α`. -/
theorem strongDualLift_apply_eq_one (ρ : PositiveLinearLifting μ)
    (Λ : StrongDual ℝ (Lp E 1 μ)) {e₁ : E}
    (hΛ : ∀ s : Set α, (hs : MeasurableSet s) →
      Λ (indicatorConstLp 1 hs (measure_ne_top μ s) e₁) = μ.real s) (t : α) :
    strongDualLift ρ Λ t e₁ = 1 := by
  let d : Lp ℝ ∞ μ := (Lp.dualOneEquiv ℝ μ).symm (scalarEvalCLM Λ e₁)
  have hd_eq : d = (1 : Lp ℝ ∞ μ) := by
    ext1
    refine Integrable.ae_eq_of_forall_setIntegral_eq (d : α → ℝ) ((1 : Lp ℝ ∞ μ) : α → ℝ)
      ((Lp.memLp d).integrable le_top) ((Lp.memLp (1 : Lp ℝ ∞ μ)).integrable le_top)
      fun s hs _ ↦ ?_
    rw [Lp.setIntegral_dualOneEquiv_symm (scalarEvalCLM Λ e₁) hs,
      setIntegral_congr_ae hs ((Lp.coeFn_one (E := ℝ) (μ := μ)).mono fun _ h1 _ ↦ h1)]
    change Λ ((ContinuousLinearMap.toSpanSingleton ℝ e₁).compLpL 1 μ
      (indicatorConstLp 1 hs (measure_ne_top μ s) (1 : ℝ))) = ∫ _ in s, (1 : ℝ) ∂μ
    rw [toSpanSingleton_compLpL_indicatorConstLp hs (measure_ne_top μ s) e₁, hΛ s hs]
    simp
  change ρ d t = 1
  rw [hd_eq, ρ.map_one]

/-- Surjective isometric equivalence `StrongDual ℝ (Lp E 1 μ) ≃ₗᵢ[ℝ] WeakStarLInfty μ E` from any
positive linear lifting `ρ` on a finite measure space. -/
@[expose] def dualL1WeakStarEquivOfLifting (ρ : PositiveLinearLifting μ) :
    StrongDual ℝ (Lp E 1 μ) ≃ₗᵢ[ℝ] WeakStarLInfty μ E :=
  (LinearIsometryEquiv.ofSurjective (weakStarLInftyToDualL1 μ E) fun Λ ↦
    ⟨WeakStarLInfty.mk (strongDualLiftPre ρ Λ), by
      ext f; exact integral_strongDualLift_comp ρ Λ f⟩).symm

/-- Completeness of `WeakStarLInfty μ E` whenever `μ` is finite and admits a positive linear
lifting. -/
theorem completeSpace_of_positiveLinearLifting (ρ : PositiveLinearLifting μ) :
    CompleteSpace (WeakStarLInfty μ E) := by
  let e := (dualL1WeakStarEquivOfLifting ρ (E := E)).symm
  rw [completeSpace_iff_isComplete_range e.isometry.isUniformInducing, e.surjective.range_eq]
  exact completeSpace_iff_isComplete_univ.mp inferInstance

end LiftingRepresentation

section CountablyGeneratedDual

variable [MeasurableSpace.CountablyGenerated α] [IsProbabilityMeasure μ]

/-- **Ionescu Tulcea Bochner $L^1$ dual representation**: on any countably generated probability
space `(α, μ)` and any real normed space `E` (without assuming `E` is separable or complete),
every `Λ : StrongDual ℝ (Lp E 1 μ)` admits an everywhere norm-bounded weak-$*$ measurable
representative `q : α → StrongDual ℝ E` with `‖q t‖ ≤ ‖Λ‖` everywhere and
`Λ f = ∫ t, q t (f t) ∂μ` for all `f : Lp E 1 μ`. -/
theorem exists_strongDual_repr_of_countablyGenerated (Λ : StrongDual ℝ (Lp E 1 μ)) :
    ∃ q : α → StrongDual ℝ E,
      (∀ t, ‖q t‖ ≤ ‖Λ‖) ∧
      (∀ x : E, AEStronglyMeasurable (fun t ↦ q t x) μ) ∧
      (∀ f : Lp E 1 μ, Integrable (fun t ↦ q t (f t)) μ ∧ Λ f = ∫ t, q t (f t) ∂μ) := by
  let ρ := positiveLinearLiftingOfCountablyGenerated μ
  refine ⟨strongDualLift ρ Λ, norm_strongDualLift_le ρ Λ,
    aestronglyMeasurable_strongDualLift_apply ρ Λ, fun f ↦
      ⟨integrable_strongDualLift_comp ρ Λ f, (integral_strongDualLift_comp ρ Λ f).symm⟩⟩

/-- Positive version of Ionescu Tulcea representation: when `E` is preordered and `Λ` is
nonnegative on a.e.-nonnegative `L^1` functions, the representative `q t` is pointwise positive
everywhere. -/
theorem exists_pos_strongDual_repr_of_countablyGenerated [Preorder E]
    (Λ : StrongDual ℝ (Lp E 1 μ)) (hΛ : ∀ f : Lp E 1 μ, (∀ᵐ t ∂μ, 0 ≤ f t) → 0 ≤ Λ f) :
    ∃ q : α → StrongDual ℝ E,
      (∀ t, ‖q t‖ ≤ ‖Λ‖) ∧
      (∀ x : E, AEStronglyMeasurable (fun t ↦ q t x) μ) ∧
      (∀ f : Lp E 1 μ, Integrable (fun t ↦ q t (f t)) μ ∧ Λ f = ∫ t, q t (f t) ∂μ) ∧
      (∀ t, ∀ x : E, 0 ≤ x → 0 ≤ q t x) := by
  let ρ := positiveLinearLiftingOfCountablyGenerated μ
  refine ⟨strongDualLift ρ Λ, norm_strongDualLift_le ρ Λ,
    aestronglyMeasurable_strongDualLift_apply ρ Λ,
    fun f ↦ ⟨integrable_strongDualLift_comp ρ Λ f, (integral_strongDualLift_comp ρ Λ f).symm⟩,
    fun t _ hx ↦ strongDualLift_nonneg ρ Λ hΛ t hx⟩

/-- Unital version of Ionescu Tulcea representation: if `Λ` sends indicators of `e₁` to the
measure of the set, then the representative satisfies `q t e₁ = 1` at every point `t : α`. -/
theorem exists_unital_strongDual_repr_of_countablyGenerated
    (Λ : StrongDual ℝ (Lp E 1 μ)) {e₁ : E}
    (hΛ : ∀ s : Set α, (hs : MeasurableSet s) →
      Λ (indicatorConstLp 1 hs (measure_ne_top μ s) e₁) = μ.real s) :
    ∃ q : α → StrongDual ℝ E,
      (∀ t, ‖q t‖ ≤ ‖Λ‖) ∧
      (∀ x : E, AEStronglyMeasurable (fun t ↦ q t x) μ) ∧
      (∀ f : Lp E 1 μ, Integrable (fun t ↦ q t (f t)) μ ∧ Λ f = ∫ t, q t (f t) ∂μ) ∧
      (∀ t, q t e₁ = 1) := by
  let ρ := positiveLinearLiftingOfCountablyGenerated μ
  refine ⟨strongDualLift ρ Λ, norm_strongDualLift_le ρ Λ,
    aestronglyMeasurable_strongDualLift_apply ρ Λ,
    fun f ↦ ⟨integrable_strongDualLift_comp ρ Λ f, (integral_strongDualLift_comp ρ Λ f).symm⟩,
    strongDualLift_apply_eq_one ρ Λ hΛ⟩

variable (μ E) in
/-- **Ionescu Tulcea dual isometric isomorphism**: on any countably generated probability space
`(α, μ)` and any real normed space `E`, `StrongDual ℝ (Lp E 1 μ) ≃ₗᵢ[ℝ] WeakStarLInfty μ E`. -/
@[expose] def dualL1WeakStarEquiv : StrongDual ℝ (Lp E 1 μ) ≃ₗᵢ[ℝ] WeakStarLInfty μ E :=
  dualL1WeakStarEquivOfLifting (positiveLinearLiftingOfCountablyGenerated μ)

@[simp] theorem dualL1WeakStarEquiv_symm_apply (u : WeakStarLInfty μ E) :
    (dualL1WeakStarEquiv μ E).symm u = weakStarLInftyToDualL1 μ E u := rfl

@[simp] theorem weakStarLInftyToDualL1_dualL1WeakStarEquiv (Λ : StrongDual ℝ (Lp E 1 μ)) :
    weakStarLInftyToDualL1 μ E (dualL1WeakStarEquiv μ E Λ) = Λ :=
  (dualL1WeakStarEquiv μ E).symm_apply_apply Λ

@[simp] theorem dualL1WeakStarEquiv_weakStarLInftyToDualL1 (u : WeakStarLInfty μ E) :
    dualL1WeakStarEquiv μ E (weakStarLInftyToDualL1 μ E u) = u :=
  (dualL1WeakStarEquiv μ E).apply_symm_apply u

@[simp] theorem weakStarLInftyPairing_dualL1WeakStarEquiv (Λ : StrongDual ℝ (Lp E 1 μ))
    (f : Lp E 1 μ) : weakStarLInftyPairing (dualL1WeakStarEquiv μ E Λ) f = Λ f := by
  change weakStarLInftyToDualL1 μ E (dualL1WeakStarEquiv μ E Λ) f = Λ f
  rw [weakStarLInftyToDualL1_dualL1WeakStarEquiv]

/-- Completeness of `WeakStarLInfty μ E` on any countably generated probability space. -/
instance instCompleteSpaceWeakStarLInfty : CompleteSpace (WeakStarLInfty μ E) :=
  completeSpace_of_positiveLinearLifting (positiveLinearLiftingOfCountablyGenerated μ)

end CountablyGeneratedDual

end PairingAndDual

/-! ### 4. Non-separable and negative separation witnesses -/

section Witnesses

private def unitTent (x : ℝ) : ℝ := max 0 (1 - 2 * |x - 1 / 2|)

private theorem unitTent_half : unitTent (1 / 2) = 1 := by simp [unitTent]

private theorem unitTent_bd (x : ℝ) : 0 ≤ unitTent x ∧ unitTent x ≤ 1 :=
  ⟨le_max_left _ _, max_le zero_le_one (by linarith [abs_nonneg (x - 1 / 2)])⟩

private theorem unitTent_le_two_mul_abs (x : ℝ) : unitTent x ≤ 2 * |x| := by
  refine max_le (by positivity) ?_
  have h : (1 / 2 : ℝ) ≤ |x - 1 / 2| + |x| := by
    calc (1 / 2 : ℝ) = |(x - 1 / 2) - x| := by norm_num
      _ ≤ |x - 1 / 2| + |x| := abs_sub _ _
  linarith

private theorem unitTent_le_two_mul_one_sub (x : ℝ) : unitTent x ≤ 2 * |1 - x| := by
  refine max_le (by positivity) ?_
  have h : (1 / 2 : ℝ) ≤ |1 - x| + |x - 1 / 2| := by
    calc (1 / 2 : ℝ) = |(1 - x) + (x - 1 / 2)| := by norm_num
      _ ≤ |1 - x| + |x - 1 / 2| := abs_add_le _ _
  linarith

private def subsetTentFun (S : ℕ → Bool) (x : ℝ) : ℝ :=
  if 0 ≤ x then if S (Nat.floor x) then unitTent (x - (Nat.floor x : ℝ)) else 0 else 0

private theorem subsetTentFun_nonneg_le_one (S : ℕ → Bool) (z : ℝ) :
    0 ≤ subsetTentFun S z ∧ subsetTentFun S z ≤ 1 := by
  by_cases hz : 0 ≤ z
  · simp only [subsetTentFun, hz, ↓reduceIte]
    split_ifs <;> [exact unitTent_bd _; exact ⟨le_rfl, zero_le_one⟩]
  · simp [subsetTentFun, hz]

private theorem continuous_subsetTentFun (S : ℕ → Bool) : Continuous (subsetTentFun S) := by
  rw [Metric.continuous_iff]
  intro x₀ ε hε
  by_cases hneg : x₀ < 0
  · refine ⟨-x₀, neg_pos.mpr hneg, fun x hx ↦ ?_⟩
    have hx0 : x < 0 := by rw [Real.dist_eq, abs_lt] at hx; linarith
    simpa [subsetTentFun, not_le.mpr hneg, not_le.mpr hx0] using hε
  · have hx₀_ge : 0 ≤ x₀ := le_of_not_gt hneg
    set k : ℕ := Nat.floor x₀
    by_cases heq : x₀ = k
    · refine ⟨min (1 / 2) (ε / 4), by positivity, fun x hx ↦ ?_⟩
      rw [Real.dist_eq] at hx
      have hx_half : |x - x₀| < 1 / 2 := lt_of_lt_of_le hx (min_le_left _ _)
      have h0 : subsetTentFun S x₀ = 0 := by simp [subsetTentFun, heq, unitTent]
      have hle : |subsetTentFun S x| ≤ 2 * |x - x₀| := by
        by_cases hx_ge : 0 ≤ x
        · by_cases hlt : x < k
          · obtain ⟨m, hm⟩ : ∃ m : ℕ, k = m + 1 :=
              ⟨k - 1, (Nat.sub_add_cancel (Nat.pos_of_ne_zero fun hk0 ↦ by
                have hx_lt : x < 0 := by simpa [hk0] using hlt
                exact (not_lt.mpr hx_ge) hx_lt)).symm⟩
            have hm_le : (m : ℝ) ≤ x := by
              rw [heq, hm, Nat.cast_add, Nat.cast_one] at hx_half; linarith [(abs_lt.mp hx_half).1]
            have hfl : Nat.floor x = m := (Nat.floor_eq_iff hx_ge).mpr
              ⟨hm_le, by rw [← Nat.cast_one, ← Nat.cast_add, ← hm]; exact hlt⟩
            simp only [subsetTentFun, hx_ge, ↓reduceIte, hfl]
            split_ifs
            · rw [abs_of_nonneg (unitTent_bd _).1]
              have h1 : |1 - (x - (m : ℝ))| = |x - x₀| := by
                rw [heq, hm, Nat.cast_add, Nat.cast_one, abs_sub_comm]; ring_nf
              exact (unitTent_le_two_mul_one_sub _).trans_eq (by rw [h1])
            · simp
          · have hfl : Nat.floor x = k := (Nat.floor_eq_iff hx_ge).mpr
              ⟨le_of_not_gt hlt, by rw [heq] at hx_half; linarith [(abs_lt.mp hx_half).2]⟩
            simp only [subsetTentFun, hx_ge, ↓reduceIte, hfl]
            split_ifs
            · rw [abs_of_nonneg (unitTent_bd _).1, ← heq]
              exact unitTent_le_two_mul_abs (x - x₀)
            · simp
        · simp [subsetTentFun, hx_ge]
      rw [h0, Real.dist_eq, sub_zero]; linarith [lt_of_lt_of_le hx (min_le_right _ _)]
    · have huc : Continuous (fun x : ℝ ↦ unitTent (x - (k : ℝ))) := by unfold unitTent; fun_prop
      obtain ⟨δ, hδ, hδ_cont⟩ := Metric.continuous_iff.mp huc x₀ ε hε
      have hk_lt : (k : ℝ) < x₀ := lt_of_le_of_ne (Nat.floor_le hx₀_ge) (Ne.symm heq)
      refine ⟨min δ (min (x₀ - k) ((k : ℝ) + 1 - x₀)),
        lt_min hδ (lt_min (sub_pos.mpr hk_lt) (sub_pos.mpr (Nat.lt_floor_add_one x₀))),
        fun x hx ↦ ?_⟩
      have h1 : |x - x₀| < x₀ - k := by
        simpa [Real.dist_eq] using lt_of_lt_of_le hx (min_le_right _ _ |>.trans (min_le_left _ _))
      have h2 : |x - x₀| < (k : ℝ) + 1 - x₀ := by
        simpa [Real.dist_eq] using lt_of_lt_of_le hx (min_le_right _ _ |>.trans (min_le_right _ _))
      have hxk : (k : ℝ) ≤ x := by linarith [(abs_lt.mp h1).1]
      have hx0 : 0 ≤ x := (Nat.cast_nonneg k).trans hxk
      have hfl : Nat.floor x = k := (Nat.floor_eq_iff hx0).mpr ⟨hxk, by linarith [(abs_lt.mp h2).2]⟩
      simp only [subsetTentFun, hx₀_ge, hx0, ↓reduceIte, hfl]
      change dist (if S k = true then unitTent (x - (k : ℝ)) else 0)
        (if S k = true then unitTent (x₀ - (k : ℝ)) else 0) < ε
      by_cases hkS : S k = true
      · simpa [hkS] using hδ_cont x (lt_of_lt_of_le hx (min_le_left _ _))
      · simpa [hkS] using hε

private def subsetTent (S : ℕ → Bool) : BoundedContinuousFunction ℝ ℝ :=
  BoundedContinuousFunction.mkOfBound ⟨subsetTentFun S, continuous_subsetTentFun S⟩ 1 fun x y ↦ by
    dsimp only [ContinuousMap.coe_mk]; rw [Real.dist_eq, abs_le]
    have hx := subsetTentFun_nonneg_le_one S x; have hy := subsetTentFun_nonneg_le_one S y
    constructor <;> linarith

private theorem subsetTent_apply_nat_add_half (S : ℕ → Bool) (n : ℕ) :
    subsetTent S ((n : ℝ) + 1 / 2) = if S n = true then 1 else 0 := by
  have h0 : 0 ≤ (n : ℝ) + 1 / 2 := by positivity
  have hfl : Nat.floor ((n : ℝ) + 1 / 2) = n := (Nat.floor_eq_iff h0).mpr ⟨by linarith, by linarith⟩
  change subsetTentFun S ((n : ℝ) + 1 / 2) = _
  simp only [subsetTentFun, h0, ↓reduceIte, hfl, add_sub_cancel_left]
  by_cases hSn : S n = true <;> simp [hSn, unitTent]

/-- The real Banach space `BoundedContinuousFunction ℝ ℝ` is non-separable. -/
theorem not_separableSpace_boundedContinuousFunction :
    ¬ SeparableSpace (BoundedContinuousFunction ℝ ℝ) := by
  rintro ⟨⟨D, hDc, hDd⟩⟩
  have hdist : ∀ {S T : ℕ → Bool}, S ≠ T → 1 ≤ dist (subsetTent S) (subsetTent T) := by
    intro S T hne
    obtain ⟨n, hn⟩ := Function.ne_iff.mp hne
    have hle := BoundedContinuousFunction.dist_coe_le_dist (f := subsetTent S) (g := subsetTent T)
      ((n : ℝ) + 1 / 2)
    rw [subsetTent_apply_nat_add_half, subsetTent_apply_nat_add_half] at hle
    cases hSn : S n <;> cases hTn : T n
    · exact (hn (hSn.trans hTn.symm)).elim
    · simpa [hSn, hTn, Real.dist_eq] using hle
    · simpa [hSn, hTn, Real.dist_eq] using hle
    · exact (hn (hSn.trans hTn.symm)).elim
  choose d hd_mem hd_dist using fun S : ℕ → Bool ↦
    Metric.mem_closure_iff.mp (hDd.closure_eq ▸ Set.mem_univ (subsetTent S)) (1 / 2) (by norm_num)
  have hinj : Function.Injective (fun S : ℕ → Bool ↦ (⟨d S, hd_mem S⟩ : D)) := by
    intro S T hST
    by_contra hne
    have h1 := hdist hne
    have h2 : dist (subsetTent S) (subsetTent T) ≤
        dist (subsetTent S) (d S) + dist (subsetTent T) (d T) := by
      have : d S = d T := congrArg Subtype.val hST
      rw [← this, dist_comm (subsetTent T) (d S)]; exact dist_triangle _ _ _
    linarith [hd_dist S, hd_dist T]
  have : Countable D := hDc.to_subtype
  obtain ⟨e, he⟩ := Countable.exists_injective_nat D
  have hcant : Function.Injective (fun S : ℕ → Bool ↦ e ⟨d S, hd_mem S⟩) := he.comp hinj
  classical
  let diag : ℕ → Bool := fun n ↦
    if h : ∃ S : ℕ → Bool, e ⟨d S, hd_mem S⟩ = n then !(h.choose n) else false
  have hdiag : diag (e ⟨d diag, hd_mem diag⟩) = !(diag (e ⟨d diag, hd_mem diag⟩)) := by
    conv_lhs => dsimp only [diag]
    split_ifs with h'
    · rw [hcant h'.choose_spec]
    · exact (h' ⟨diag, rfl⟩).elim
  exact Bool.not_ne_self _ hdiag.symm

/-- Pointwise evaluation `BoundedContinuousFunction.evalCLM ℝ t` on `[0, 1]` as a
`WeakStarLInftyPre` representative. -/
@[expose] def evalWitnessPre :
    WeakStarLInftyPre (volume.restrict (Set.Icc (0 : ℝ) 1)) (BoundedContinuousFunction ℝ ℝ) where
  toFun t := BoundedContinuousFunction.evalCLM ℝ t
  weakStarMeas f := f.continuous.aestronglyMeasurable
  bound := ⟨1, zero_le_one, fun f ↦ ae_of_all _ fun t ↦ by
    change |f t| ≤ 1 * ‖f‖; rw [one_mul]; exact f.norm_coe_le_norm t⟩

/-- Pointwise evaluation `t ↦ BoundedContinuousFunction.evalCLM ℝ t` on `[0, 1]` with restricted
Lebesgue measure represents the functional `F ↦ ∫ t in Icc 0 1, F t t ∂volume` in
`WeakStarLInfty`, has norm `1`, and is not Bochner a.e. strongly measurable into
`StrongDual ℝ (BoundedContinuousFunction ℝ ℝ)`. -/
theorem evalWitness_properties :
    let μ : Measure ℝ := volume.restrict (Set.Icc (0 : ℝ) 1)
    let _ : IsProbabilityMeasure μ := ⟨by
      rw [Measure.restrict_apply MeasurableSet.univ, Set.univ_inter, Real.volume_Icc]; norm_num⟩
    let u : WeakStarLInfty μ (BoundedContinuousFunction ℝ ℝ) := WeakStarLInfty.mk evalWitnessPre
    ‖u‖ = 1 ∧
      (∀ F : Lp (BoundedContinuousFunction ℝ ℝ) 1 μ,
        weakStarLInftyPairing
          (dualL1WeakStarEquiv μ (BoundedContinuousFunction ℝ ℝ)
            (weakStarLInftyToDualL1 μ (BoundedContinuousFunction ℝ ℝ) u))
          F = ∫ t in Set.Icc (0 : ℝ) 1, (F t) t ∂volume) ∧
      ¬ AEStronglyMeasurable
        (fun t ↦ (BoundedContinuousFunction.evalCLM ℝ t :
          StrongDual ℝ (BoundedContinuousFunction ℝ ℝ))) μ := by
  intro μ hprob u
  refine ⟨?_, ?_, ?_⟩
  · refine le_antisymm ?_ ?_
    · rw [WeakStarLInfty.norm_mk_le_iff]
      exact ⟨zero_le_one, fun f ↦ ae_of_all _ fun t ↦ by
        change |f t| ≤ 1 * ‖f‖; rw [one_mul]; exact f.norm_coe_le_norm t⟩
    · have h1 := WeakStarLInfty.ae_abs_le_norm evalWitnessPre (BoundedContinuousFunction.const ℝ 1)
      have hμ_pos : μ (Set.Icc (0 : ℝ) 1) ≠ 0 := by dsimp only [μ]; simp [Real.volume_Icc]
      have hex : ∃ t : ℝ, |evalWitnessPre t (BoundedContinuousFunction.const ℝ 1)| ≤
          ‖u‖ * ‖BoundedContinuousFunction.const ℝ (1 : ℝ)‖ := by
        by_contra hnone; push Not at hnone; dsimp only [u] at hnone
        exact hμ_pos (measure_mono_null (fun t _ ↦ not_le.mpr (hnone t)) (ae_iff.mp h1))
      obtain ⟨t, ht⟩ := hex
      simpa [evalWitnessPre, BoundedContinuousFunction.norm_const_eq (1 : ℝ)] using ht
  · intro F; rw [dualL1WeakStarEquiv_weakStarLInftyToDualL1, weakStarLInftyPairing_mk]; rfl
  · intro hmeas
    let ev : ℝ → StrongDual ℝ (BoundedContinuousFunction ℝ ℝ) :=
      fun t ↦ BoundedContinuousFunction.evalCLM ℝ t
    obtain ⟨s, hs_sep, hs_ae⟩ := hmeas.isSeparable_ae_range
    obtain ⟨D, _, hDc, hsD⟩ := hs_sep.exists_countable_dense_subset
    let G : Set ℝ := Set.Icc (0 : ℝ) 1 ∩ {t | ev t ∈ s}
    have hG_null : volume (Set.Icc (0 : ℝ) 1 \ G) = 0 := by
      rw [ae_restrict_iff' measurableSet_Icc] at hs_ae
      refine measure_mono_null (fun t ht ↦ ?_) (ae_iff.mp hs_ae)
      simp only [Set.mem_ofPred_eq, not_imp]; exact ⟨ht.1, fun h ↦ ht.2 ⟨ht.1, h⟩⟩
    have hvol_G : 1 ≤ volume G := by
      have hsub : Set.Icc (0 : ℝ) 1 ⊆ G ∪ (Set.Icc (0 : ℝ) 1 \ G) := fun t ht ↦
        by_cases (fun h : t ∈ G ↦ Or.inl h) (fun h ↦ Or.inr ⟨ht, h⟩)
      have hle := (measure_mono (μ := volume) hsub).trans (measure_union_le _ _)
      rwa [hG_null, add_zero, Real.volume_Icc, sub_zero, ENNReal.ofReal_one] at hle
    have hpair : ∀ {t₁ t₂ : ℝ}, t₁ ≠ t₂ → 2 ≤ ‖ev t₁ - ev t₂‖ := by
      intro t₁ t₂ hne
      let ψFun (r : ℝ) : ℝ := max (-1) (min 1 (1 - 2 * |r - t₁| / |t₁ - t₂|))
      have hψ_bd (z : ℝ) : -1 ≤ ψFun z ∧ ψFun z ≤ 1 :=
        ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩
      let ψ : BoundedContinuousFunction ℝ ℝ :=
        BoundedContinuousFunction.mkOfBound ⟨ψFun, by unfold ψFun; fun_prop⟩ 2 fun x y ↦ by
          dsimp only [ContinuousMap.coe_mk]; rw [Real.dist_eq, abs_le]
          constructor <;> linarith [(hψ_bd x).1, (hψ_bd x).2, (hψ_bd y).1, (hψ_bd y).2]
      have hψ_norm : ‖ψ‖ ≤ 1 := (BoundedContinuousFunction.norm_le zero_le_one).mpr fun r ↦ by
        rw [Real.norm_eq_abs, abs_le]; exact hψ_bd r
      have hψ1 : ψ t₁ = 1 := by simp [ψ, ψFun]
      have hψ2 : ψ t₂ = -1 := by
        have hne' : |t₁ - t₂| ≠ 0 := abs_ne_zero.mpr (sub_ne_zero.mpr hne)
        change ψFun t₂ = -1
        simp only [ψFun, abs_sub_comm t₂ t₁, mul_div_cancel_right₀ _ hne']
        norm_num
      calc (2 : ℝ) = |(ev t₁ - ev t₂) ψ| := by simp [ev, hψ1, hψ2]; norm_num
        _ ≤ ‖ev t₁ - ev t₂‖ * ‖ψ‖ := by
            simpa [Real.norm_eq_abs] using (ev t₁ - ev t₂).le_opNorm ψ
        _ ≤ ‖ev t₁ - ev t₂‖ * 1 := mul_le_mul_of_nonneg_left hψ_norm (norm_nonneg _)
        _ = ‖ev t₁ - ev t₂‖ := mul_one _
    choose d hd_mem hd_dist using fun t : G ↦ Metric.mem_closure_iff.mp (hsD t.2.2) 1 zero_lt_one
    have hinj : Function.Injective (fun t : G ↦ (⟨d t, hd_mem t⟩ : D)) := by
      rintro ⟨t₁, ht₁⟩ ⟨t₂, ht₂⟩ hdt; by_contra hne
      have h2 := hpair (fun h ↦ hne (Subtype.ext h))
      have htri : dist (ev t₁) (ev t₂) ≤
          dist (ev t₁) (d ⟨t₁, ht₁⟩) + dist (ev t₂) (d ⟨t₂, ht₂⟩) := by
        have : d ⟨t₁, ht₁⟩ = d ⟨t₂, ht₂⟩ := congrArg Subtype.val hdt
        rw [← this, dist_comm (ev t₂) (d ⟨t₁, ht₁⟩)]; exact dist_triangle _ _ _
      rw [dist_eq_norm] at htri; linarith [hd_dist ⟨t₁, ht₁⟩, hd_dist ⟨t₂, ht₂⟩]
    have : Countable D := hDc.to_subtype; have : Countable G := hinj.countable
    rw [(Set.to_countable G).measure_zero volume] at hvol_G
    exact absurd hvol_G (by norm_num)

/-- Negative witness: an unbounded weak-$*$ measurable map `ℝ → StrongDual ℝ ℝ` fails the uniform
weak-$*$ essential boundedness condition defining `WeakStarLInftyPre`. -/
theorem unbounded_weakStar_not_essBounded :
    let μ : Measure ℝ := volume.restrict (Set.Icc (0 : ℝ) 1)
    let q : ℝ → StrongDual ℝ ℝ :=
      fun t ↦ (if t ∈ Set.Ioo (0 : ℝ) 1 then t ^ (-(1 / 2 : ℝ)) else 0) •
        ContinuousLinearMap.id ℝ ℝ
    (∀ x : ℝ, AEStronglyMeasurable (fun t ↦ q t x) μ) ∧
      ¬ ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ, ∀ᵐ t ∂μ, |q t x| ≤ C * ‖x‖ := by
  intro μ q
  refine ⟨fun x ↦ ((Measurable.ite measurableSet_Ioo (measurable_id.pow_const _)
    measurable_const).mul_const x).aestronglyMeasurable, ?_⟩
  rintro ⟨C, hC, hbd⟩
  let M : ℝ := C + 1; let δ : ℝ := min (1 / 2) (M ^ (-2 : ℝ))
  have hM : 0 < M := by linarith
  have hδ_pos : 0 < δ := lt_min (by norm_num) (Real.rpow_pos_of_pos hM (-2))
  have hμ_pos : 0 < μ (Set.Ioo 0 δ) := by
    have hsub : Set.Ioo 0 δ ⊆ Set.Icc (0 : ℝ) 1 :=
      fun t ht ↦ ⟨ht.1.le, le_trans ht.2.le (min_le_left _ _ |>.trans (by norm_num))⟩
    dsimp only [μ]
    rw [Measure.restrict_apply measurableSet_Ioo, Set.inter_eq_left.mpr hsub, Real.volume_Ioo]
    simpa using hδ_pos
  have hnot : ∃ t ∈ Set.Ioo 0 δ, |q t 1| ≤ C * ‖(1 : ℝ)‖ := by
    by_contra hnone; push Not at hnone
    exact hμ_pos.ne' (measure_mono_null (fun t ht ↦ (hnone t ht).not_ge) (ae_iff.mp (hbd 1)))
  obtain ⟨t, ht, hle⟩ := hnot
  have ht_mem : t ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨ht.1, lt_of_lt_of_le ht.2 (min_le_left _ _ |>.trans (by norm_num))⟩
  have hq_val : |q t 1| = t ^ (-(1 / 2 : ℝ)) := by
    simp only [q, ht_mem, ↓reduceIte, smul_apply, ContinuousLinearMap.coe_id',
      id_eq, smul_eq_mul, mul_one, abs_of_pos (Real.rpow_pos_of_pos ht.1 _)]
  have hpow : M ≤ t ^ (-(1 / 2 : ℝ)) := by
    have h2' := Real.rpow_le_rpow_of_nonpos ht.1 (ht.2.le.trans (min_le_right _ _))
      (by norm_num : -(1 / 2 : ℝ) ≤ 0)
    rwa [show (M ^ (-2 : ℝ)) ^ (-(1 / 2 : ℝ)) = M by rw [← Real.rpow_mul hM.le]; norm_num] at h2'
  rw [hq_val, norm_one, mul_one] at hle; linarith

end Witnesses

end MeasureTheory

end
