module

public import PaperLib.MeasureTheory.Capacity.MonotoneMeasure
public import PaperLib.MeasureTheory.Capacity.SimpleDecompRepr
public import Mathlib.Data.EReal.Operations

import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Basic.ENNReal.Operations
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Topology.Instances.EReal.Lemmas

/-!
# Decomposition-Type Nonlinear Integrals on Monotone Measure Spaces

This module defines lower and upper decomposition integrals (including the Pan,
superdecomposition, concave, and convex integrals) over the eight simple-function families in
`PaperLib.MeasureTheory.Capacity.SimpleDecompRepr`, together with order bounds, vanishing at
zero, monotonicity, and positive homogeneity.

## Main declarations

- `MeasureTheory.lowerDecompIntegral`, `MeasureTheory.upperDecompIntegral`,
  `MeasureTheory.panIntegral`, `MeasureTheory.sdIntegral`, `MeasureTheory.concaveIntegral`,
  `MeasureTheory.convexIntegral`: lower and upper decomposition integrals.
- `MeasureTheory.le_lowerDecompIntegral`, `MeasureTheory.upperDecompIntegral_le`,
  `MeasureTheory.lowerDecompIntegral_nonneg`, `MeasureTheory.upperDecompIntegral_nonneg`,
  `MeasureTheory.lowerDecompIntegral_zero_of_isNonneg`,
  `MeasureTheory.upperDecompIntegral_zero_of_isNonneg`: order bounds and vanishing properties.
- `MeasureTheory.lowerDecompIntegral_mono`, `MeasureTheory.upperDecompIntegral_mono`,
  `MeasureTheory.lowerDecompIntegral_smul_pos`, `MeasureTheory.upperDecompIntegral_smul_pos`:
  monotonicity and positive homogeneity across all simple-function families.
-/

public section

open Filter Set
open scoped ENNReal

namespace MeasureTheory

/-! ### Lower and Upper Decomposition Integrals -/

section Integrals

variable {X : Type*} [MeasurableSpace X]

/-- The *lower decomposition integral* `∫^↑_𝒮 f dμ = sup { μ(φ) : φ ∈ 𝒮, φ ≤ f }`. -/
@[expose]
noncomputable def lowerDecompIntegral (μ : Set X → ℝ≥0∞) (𝒮 : DecompSimpleFamily)
    (f : X → ℝ) : EReal :=
  ⨆ (φ : SimpleDecompRepr X) (_ : 𝒮.Mem μ φ) (_ : ∀ x, φ.evalEReal x ≤ (f x : EReal)),
    φ.basicSum μ

/-- Definitional unfolding of `MeasureTheory.lowerDecompIntegral`. -/
theorem lowerDecompIntegral_def (μ : Set X → ℝ≥0∞) (𝒮 : DecompSimpleFamily) (f : X → ℝ) :
    lowerDecompIntegral μ 𝒮 f =
      ⨆ (φ : SimpleDecompRepr X) (_ : 𝒮.Mem μ φ) (_ : ∀ x, φ.evalEReal x ≤ (f x : EReal)),
        φ.basicSum μ :=
  rfl

/-- The *upper decomposition integral* `∫^↓_𝒮 f dμ = inf { μ(φ) : φ ∈ 𝒮, φ ≥ f }`. -/
@[expose]
noncomputable def upperDecompIntegral (μ : Set X → ℝ≥0∞) (𝒮 : DecompSimpleFamily)
    (f : X → ℝ) : EReal :=
  ⨅ (φ : SimpleDecompRepr X) (_ : 𝒮.Mem μ φ) (_ : ∀ x, (f x : EReal) ≤ φ.evalEReal x),
    φ.basicSum μ

/-- Definitional unfolding of `MeasureTheory.upperDecompIntegral`. -/
theorem upperDecompIntegral_def (μ : Set X → ℝ≥0∞) (𝒮 : DecompSimpleFamily) (f : X → ℝ) :
    upperDecompIntegral μ 𝒮 f =
      ⨅ (φ : SimpleDecompRepr X) (_ : 𝒮.Mem μ φ) (_ : ∀ x, (f x : EReal) ≤ φ.evalEReal x),
        φ.basicSum μ :=
  rfl

/-- The *Pan integral* `∫^{pan} f dμ = ∫^↑_{𝒮^{P+}} f dμ` (Yang 1985). -/
@[expose]
noncomputable def panIntegral (μ : Set X → ℝ≥0∞) (f : X → ℝ) : EReal :=
  lowerDecompIntegral μ .finPartNonneg f

/-- Definitional unfolding of `MeasureTheory.panIntegral`. -/
theorem panIntegral_def (μ : Set X → ℝ≥0∞) (f : X → ℝ) :
    panIntegral μ f = lowerDecompIntegral μ .finPartNonneg f :=
  rfl

/-- The *superdecomposition (SD) integral* `∫^{sd} f dμ = ∫^↑_{𝒮^{C+}} f dμ` (Mesiar--Pap 2015). -/
@[expose]
noncomputable def sdIntegral (μ : Set X → ℝ≥0∞) (f : X → ℝ) : EReal :=
  lowerDecompIntegral μ .finCoverNonneg f

/-- Definitional unfolding of `MeasureTheory.sdIntegral`. -/
theorem sdIntegral_def (μ : Set X → ℝ≥0∞) (f : X → ℝ) :
    sdIntegral μ f = lowerDecompIntegral μ .finCoverNonneg f :=
  rfl

/-- The *concave integral* `∫^{cav} f dμ = ∫^↓_{𝒮^{P+}} f dμ` (Lehrer 2009). -/
@[expose]
noncomputable def concaveIntegral (μ : Set X → ℝ≥0∞) (f : X → ℝ) : EReal :=
  upperDecompIntegral μ .finPartNonneg f

/-- Definitional unfolding of `MeasureTheory.concaveIntegral`. -/
theorem concaveIntegral_def (μ : Set X → ℝ≥0∞) (f : X → ℝ) :
    concaveIntegral μ f = upperDecompIntegral μ .finPartNonneg f :=
  rfl

/-- The *convex integral* `∫^{vex} f dμ = ∫^↓_{𝒮^{C+}} f dμ` (Mesiar--Pap 2015). -/
@[expose]
noncomputable def convexIntegral (μ : Set X → ℝ≥0∞) (f : X → ℝ) : EReal :=
  upperDecompIntegral μ .finCoverNonneg f

/-- Definitional unfolding of `MeasureTheory.convexIntegral`. -/
theorem convexIntegral_def (μ : Set X → ℝ≥0∞) (f : X → ℝ) :
    convexIntegral μ f = upperDecompIntegral μ .finCoverNonneg f :=
  rfl

/-- Upper bound for `lowerDecompIntegral` from any admissible lower simple representation. -/
theorem le_lowerDecompIntegral {μ : Set X → ℝ≥0∞} {𝒮 : DecompSimpleFamily} {f : X → ℝ}
    {φ : SimpleDecompRepr X} (hφ : 𝒮.Mem μ φ) (hle : ∀ x, φ.evalEReal x ≤ (f x : EReal)) :
    φ.basicSum μ ≤ lowerDecompIntegral μ 𝒮 f :=
  le_iSup₂_of_le φ hφ (le_iSup_of_le hle le_rfl)

/-- Lower bound for `upperDecompIntegral` from any admissible upper simple representation. -/
theorem upperDecompIntegral_le {μ : Set X → ℝ≥0∞} {𝒮 : DecompSimpleFamily} {f : X → ℝ}
    {φ : SimpleDecompRepr X} (hφ : 𝒮.Mem μ φ) (hle : ∀ x, (f x : EReal) ≤ φ.evalEReal x) :
    upperDecompIntegral μ 𝒮 f ≤ φ.basicSum μ :=
  iInf₂_le_of_le φ hφ (iInf_le_of_le hle le_rfl)

/-- For any family `𝒮` and nonnegative `f`, `0 ≤ lowerDecompIntegral μ 𝒮 f`. -/
theorem lowerDecompIntegral_nonneg (μ : Set X → ℝ≥0∞) (𝒮 : DecompSimpleFamily)
    {f : X → ℝ} (hf : ∀ x, 0 ≤ f x) :
    0 ≤ lowerDecompIntegral μ 𝒮 f := by
  have h0 := DecompSimpleFamily.zero_mem μ 𝒮
  have heval : ∀ x, (match 𝒮 with
      | .finPartNonneg | .finPartSigned | .finCoverNonneg | .finCoverSigned =>
        SimpleDecompRepr.finite 1 (fun _ ↦ 0) (fun _ ↦ univ)
      | .countPartNonneg | .countPartSigned | .countCoverNonneg | .countCoverSigned =>
        SimpleDecompRepr.padCountable 1 (fun _ ↦ 0) (fun _ ↦ univ)).evalEReal x ≤
      (f x : EReal) := by
    intro x
    cases 𝒮 <;> simp [SimpleDecompRepr.evalEReal_padCountable, EReal.coe_nonneg.mpr (hf x)]
  have hsum : (match 𝒮 with
      | .finPartNonneg | .finPartSigned | .finCoverNonneg | .finCoverSigned =>
        SimpleDecompRepr.finite 1 (fun _ ↦ 0) (fun _ ↦ univ)
      | .countPartNonneg | .countPartSigned | .countCoverNonneg | .countCoverSigned =>
        SimpleDecompRepr.padCountable 1 (fun _ ↦ 0) (fun _ ↦ univ)).basicSum μ = 0 := by
    cases 𝒮 <;>
      simp [SimpleDecompRepr.basicSum_padCountable
        (SimpleDecompRepr.padCountable_isSummableWith fun _ h ↦ absurd rfl h)]
  exact hsum ▸ le_lowerDecompIntegral h0 heval

/-- For a nonnegative family `𝒮`, `0 ≤ upperDecompIntegral μ 𝒮 f`. -/
theorem upperDecompIntegral_nonneg (μ : Set X → ℝ≥0∞) {𝒮 : DecompSimpleFamily}
    (h𝒮 : 𝒮.IsNonneg) (f : X → ℝ) : 0 ≤ upperDecompIntegral μ 𝒮 f := by
  refine le_iInf₂ fun φ hφ ↦ le_iInf fun _ ↦ ?_
  exact SimpleDecompRepr.basicSum_nonneg (hφ.isNonnegCoeff h𝒮) hφ.isSummableWith

/-- Monotonicity of `lowerDecompIntegral` with respect to pointwise order of functions. -/
theorem lowerDecompIntegral_mono (μ : Set X → ℝ≥0∞) (𝒮 : DecompSimpleFamily)
    {f g : X → ℝ} (hfg : ∀ x, f x ≤ g x) :
    lowerDecompIntegral μ 𝒮 f ≤ lowerDecompIntegral μ 𝒮 g := by
  refine iSup₂_le fun φ hφ ↦ iSup_le fun hle ↦ ?_
  exact le_lowerDecompIntegral hφ fun x ↦ (hle x).trans (EReal.coe_le_coe_iff.mpr (hfg x))

/-- Monotonicity of `upperDecompIntegral` with respect to pointwise order of functions. -/
theorem upperDecompIntegral_mono (μ : Set X → ℝ≥0∞) (𝒮 : DecompSimpleFamily)
    {f g : X → ℝ} (hfg : ∀ x, f x ≤ g x) :
    upperDecompIntegral μ 𝒮 f ≤ upperDecompIntegral μ 𝒮 g := by
  refine le_iInf₂ fun φ hφ ↦ le_iInf fun hle ↦ ?_
  exact upperDecompIntegral_le hφ fun x ↦ (EReal.coe_le_coe_iff.mpr (hfg x)).trans (hle x)

private lemma ereal_coe_mul_le_iff {c : ℝ} (hc : 0 < c) (x y : EReal) :
    (c : EReal) * x ≤ y ↔ x ≤ ((c⁻¹ : ℝ) : EReal) * y := by
  have hnonneg_c : (0 : EReal) ≤ (c : EReal) := EReal.coe_nonneg.mpr hc.le
  have hnonneg_inv : (0 : EReal) ≤ ((c⁻¹ : ℝ) : EReal) :=
    EReal.coe_nonneg.mpr (inv_nonneg.mpr hc.le)
  have h1 : (c : EReal) * (((c⁻¹ : ℝ) : EReal) * y) = y := by
    rw [← mul_assoc, ← EReal.coe_mul, mul_inv_cancel₀ hc.ne', EReal.coe_one, one_mul]
  have h2 : ((c⁻¹ : ℝ) : EReal) * ((c : EReal) * x) = x := by
    rw [← mul_assoc, ← EReal.coe_mul, inv_mul_cancel₀ hc.ne', EReal.coe_one, one_mul]
  constructor
  · intro h
    calc x = ((c⁻¹ : ℝ) : EReal) * ((c : EReal) * x) := h2.symm
      _ ≤ ((c⁻¹ : ℝ) : EReal) * y := mul_le_mul_of_nonneg_left h hnonneg_inv
  · intro h
    calc (c : EReal) * x ≤ (c : EReal) * (((c⁻¹ : ℝ) : EReal) * y) :=
          mul_le_mul_of_nonneg_left h hnonneg_c
      _ = y := h1

private lemma ereal_inv_coe_mul_le_iff {c : ℝ} (hc : 0 < c) (x y : EReal) :
    ((c⁻¹ : ℝ) : EReal) * x ≤ y ↔ x ≤ (c : EReal) * y := by
  simpa only [inv_inv] using ereal_coe_mul_le_iff (inv_pos.mpr hc) x y

/-- Positive homogeneity of `lowerDecompIntegral` for `c > 0`. -/
theorem lowerDecompIntegral_smul_pos (μ : Set X → ℝ≥0∞) (𝒮 : DecompSimpleFamily)
    {c : ℝ} (hc : 0 < c) (f : X → ℝ) :
    lowerDecompIntegral μ 𝒮 (fun x ↦ c * f x) = (c : EReal) * lowerDecompIntegral μ 𝒮 f := by
  apply le_antisymm
  · refine iSup₂_le fun φ hφ ↦ iSup_le fun hle ↦ ?_
    have hinv_mem : 𝒮.Mem μ (φ.scale c⁻¹) := hφ.scale (inv_nonneg.mpr hc.le)
    have hinv_le : ∀ x, (φ.scale c⁻¹).evalEReal x ≤ (f x : EReal) := by
      intro x
      rw [SimpleDecompRepr.evalEReal_scale φ (inv_pos.mpr hc), ereal_inv_coe_mul_le_iff hc]
      simpa only [EReal.coe_mul] using hle x
    have hstep := le_lowerDecompIntegral hinv_mem hinv_le
    rw [SimpleDecompRepr.basicSum_scale μ φ (inv_pos.mpr hc)] at hstep
    exact (ereal_inv_coe_mul_le_iff hc _ _).mp hstep
  · rw [ereal_coe_mul_le_iff hc]
    refine iSup₂_le fun φ hφ ↦ iSup_le fun hle ↦ ?_
    rw [← ereal_coe_mul_le_iff hc, ← SimpleDecompRepr.basicSum_scale μ φ hc]
    refine le_lowerDecompIntegral (hφ.scale hc.le) fun x ↦ ?_
    rw [SimpleDecompRepr.evalEReal_scale φ hc, EReal.coe_mul]
    exact mul_le_mul_of_nonneg_left (hle x) (EReal.coe_nonneg.mpr hc.le)

/-- Positive homogeneity of `upperDecompIntegral` for `c > 0`. -/
theorem upperDecompIntegral_smul_pos (μ : Set X → ℝ≥0∞) (𝒮 : DecompSimpleFamily)
    {c : ℝ} (hc : 0 < c) (f : X → ℝ) :
    upperDecompIntegral μ 𝒮 (fun x ↦ c * f x) = (c : EReal) * upperDecompIntegral μ 𝒮 f := by
  apply le_antisymm
  · rw [← ereal_inv_coe_mul_le_iff hc]
    refine le_iInf₂ fun φ hφ ↦ le_iInf fun hle ↦ ?_
    have hstep := upperDecompIntegral_le (hφ.scale hc.le) fun x ↦ by
      rw [SimpleDecompRepr.evalEReal_scale φ hc, EReal.coe_mul]
      exact mul_le_mul_of_nonneg_left (hle x) (EReal.coe_nonneg.mpr hc.le)
    rw [SimpleDecompRepr.basicSum_scale μ φ hc] at hstep
    exact (ereal_inv_coe_mul_le_iff hc _ _).mpr hstep
  · refine le_iInf₂ fun φ hφ ↦ le_iInf fun hle ↦ ?_
    have hinv_mem : 𝒮.Mem μ (φ.scale c⁻¹) := hφ.scale (inv_nonneg.mpr hc.le)
    have hinv_ge : ∀ x, (f x : EReal) ≤ (φ.scale c⁻¹).evalEReal x := by
      intro x
      rw [SimpleDecompRepr.evalEReal_scale φ (inv_pos.mpr hc), ← ereal_coe_mul_le_iff hc]
      simpa only [EReal.coe_mul] using hle x
    have hstep := upperDecompIntegral_le hinv_mem hinv_ge
    rw [SimpleDecompRepr.basicSum_scale μ φ (inv_pos.mpr hc)] at hstep
    exact (ereal_coe_mul_le_iff hc _ _).mpr hstep

/-- The lower integral of the zero function vanishes for every nonnegative family. -/
theorem lowerDecompIntegral_zero_of_isNonneg {μ : Set X → ℝ≥0∞} (hμ : IsMonotoneMeasure μ)
    {𝒮 : DecompSimpleFamily} (h𝒮 : 𝒮.IsNonneg) : lowerDecompIntegral μ 𝒮 0 = 0 := by
  apply le_antisymm _ (lowerDecompIntegral_nonneg μ 𝒮 fun _ ↦ le_rfl)
  refine iSup₂_le fun φ hφ ↦ iSup_le fun hle ↦ ?_
  have hnonneg := hφ.isNonnegCoeff h𝒮
  rw [SimpleDecompRepr.basicSum_eq_coe_basicSumENNReal hnonneg hφ.isSummableWith,
    ← EReal.coe_ennreal_zero, EReal.coe_ennreal_le_coe_ennreal_iff, nonpos_iff_eq_zero]
  cases φ with
  | finite n a A =>
    rw [SimpleDecompRepr.basicSumENNReal_finite]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    by_cases hAk : (A k).Nonempty
    · rcases hAk with ⟨x, hxk⟩
      have hx := hle x
      change ((∑ k, (A k).indicator (fun _ ↦ a k) x : ℝ) : EReal) ≤ ((0 : ℝ) : EReal) at hx
      rw [EReal.coe_le_coe_iff] at hx
      have hak_le : a k ≤ 0 := by
        calc a k = (A k).indicator (fun _ ↦ a k) x :=
              (indicator_of_mem hxk (fun _ ↦ a k)).symm
          _ ≤ ∑ j : Fin n, (A j).indicator (fun _ ↦ a j) x :=
              Finset.single_le_sum (fun j _ ↦ indicator_nonneg (fun _ _ ↦ hnonneg j) x)
                (Finset.mem_univ k)
          _ ≤ 0 := hx
      simp [le_antisymm hak_le (hnonneg k)]
    · rw [not_nonempty_iff_eq_empty] at hAk
      simp [hAk, hμ.map_empty]
  | countable a A =>
    rw [SimpleDecompRepr.basicSumENNReal_countable, tsum_eq_zero_iff]
    intro k
    by_cases hAk : (A k).Nonempty
    · rcases hAk with ⟨x, hxk⟩
      have hx := hle x
      rw [SimpleDecompRepr.evalEReal_countable_of_nonneg hnonneg] at hx
      change ((∑' j, ENNReal.ofReal ((A j).indicator (fun _ ↦ a j) x) : ℝ≥0∞) : EReal) ≤
        ((0 : ℝ≥0∞) : EReal) at hx
      rw [EReal.coe_ennreal_le_coe_ennreal_iff] at hx
      have hak_le : ENNReal.ofReal (a k) ≤ 0 := by
        calc ENNReal.ofReal (a k)
            = ENNReal.ofReal ((A k).indicator (fun _ ↦ a k) x) := by rw [indicator_of_mem hxk]
          _ ≤ ∑' j, ENNReal.ofReal ((A j).indicator (fun _ ↦ a j) x) :=
              le_tsum (fun j ↦ ENNReal.ofReal ((A j).indicator (fun _ ↦ a j) x)) k
          _ ≤ 0 := hx
      simp [nonpos_iff_eq_zero.mp hak_le]
    · rw [not_nonempty_iff_eq_empty] at hAk
      simp [hAk, hμ.map_empty]

/-- The upper integral of the zero function vanishes for every nonnegative family. -/
theorem upperDecompIntegral_zero_of_isNonneg (μ : Set X → ℝ≥0∞) {𝒮 : DecompSimpleFamily}
    (h𝒮 : 𝒮.IsNonneg) : upperDecompIntegral μ 𝒮 0 = 0 := by
  apply le_antisymm _ (upperDecompIntegral_nonneg μ h𝒮 0)
  have h0 := DecompSimpleFamily.zero_mem μ 𝒮
  have heval : ∀ x, ((0 : X → ℝ) x : EReal) ≤ (match 𝒮 with
      | .finPartNonneg | .finPartSigned | .finCoverNonneg | .finCoverSigned =>
        SimpleDecompRepr.finite 1 (fun _ ↦ 0) (fun _ ↦ univ)
      | .countPartNonneg | .countPartSigned | .countCoverNonneg | .countCoverSigned =>
        SimpleDecompRepr.padCountable 1 (fun _ ↦ 0) (fun _ ↦ univ)).evalEReal x := by
    intro x
    cases 𝒮 <;> simp [SimpleDecompRepr.evalEReal_padCountable]
  have hsum : (match 𝒮 with
      | .finPartNonneg | .finPartSigned | .finCoverNonneg | .finCoverSigned =>
        SimpleDecompRepr.finite 1 (fun _ ↦ 0) (fun _ ↦ univ)
      | .countPartNonneg | .countPartSigned | .countCoverNonneg | .countCoverSigned =>
        SimpleDecompRepr.padCountable 1 (fun _ ↦ 0) (fun _ ↦ univ)).basicSum μ = 0 := by
    cases 𝒮 <;>
      simp [SimpleDecompRepr.basicSum_padCountable
        (SimpleDecompRepr.padCountable_isSummableWith fun _ h ↦ absurd rfl h)]
  exact hsum ▸ upperDecompIntegral_le h0 heval

end Integrals

end MeasureTheory
