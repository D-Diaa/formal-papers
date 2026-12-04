module

public import PaperLib.MeasureTheory.Geometric.FlatSeminorm
public import PaperLib.MeasureTheory.Measure.LocalSignedMeasure
public import Mathlib.Topology.ContinuousMap.CompactlySupported

import Mathlib.MeasureTheory.Integral.CompactlySupported

/-!
# Real Vector Space Structure, Linearity, and Affine Blow-Ups of Locally Finite Signed Measures

Equips `MeasureTheory.LocalSignedMeasure X` with a real vector space structure, establishes
linearity of set restriction, finite-variation set evaluation, and signed Bochner integration
(in particular as an `ℝ`-linear functional on `C_c(X, ℝ)`), proves bounded-set extensionality,
and develops the affine blow-up semigroup `MeasureTheory.LocalSignedMeasure.blowUp` on normed
Borel spaces.

## Main declarations

- **Real vector space structure**: `MeasureTheory.LocalSignedMeasure.smul`,
  `MeasureTheory.LocalSignedMeasure.instModuleReal`,
  `MeasureTheory.LocalSignedMeasure.totalVariation_smul`,
  `MeasureTheory.LocalSignedMeasure.smul_ofMeasure_of_nonneg`.
- **Linearity of restriction, evaluation, and integration**:
  `MeasureTheory.LocalSignedMeasure.restrict_add`,
  `MeasureTheory.LocalSignedMeasure.restrict_smul`,
  `MeasureTheory.LocalSignedMeasure.apply_add_of_ne_top`,
  `MeasureTheory.LocalSignedMeasure.apply_add`,
  `MeasureTheory.LocalSignedMeasure.apply_smul`,
  `MeasureTheory.LocalSignedMeasure.integral_add_left`,
  `MeasureTheory.LocalSignedMeasure.integral_sub_left`,
  `MeasureTheory.LocalSignedMeasure.integral_smul_left`,
  `MeasureTheory.LocalSignedMeasure.integral_ofSub`.
- **Borel extensionality and `C_c(X, ℝ)` functional API**:
  `MeasureTheory.LocalSignedMeasure.ext_of_apply_eq_of_isBounded`,
  `MeasureTheory.LocalSignedMeasure.integrable_compactlySupported`,
  `MeasureTheory.LocalSignedMeasure.integral_compactlySupported_add`,
  `MeasureTheory.LocalSignedMeasure.integral_compactlySupported_sub`,
  `MeasureTheory.LocalSignedMeasure.toLinearMap`,
  `MeasureTheory.LocalSignedMeasure.abs_integral_compactlySupported_le`,
  `MeasureTheory.LocalSignedMeasure.integral_boundedContinuous_add`.
- **Affine blow-up semigroup**:
  `MeasureTheory.LocalSignedMeasure.isBoundedlyFinite_blowUpMeasure`,
  `MeasureTheory.LocalSignedMeasure.mutuallySingular_blowUpMeasure`,
  `MeasureTheory.LocalSignedMeasure.affineBlowUpHomeomorph`,
  `MeasureTheory.LocalSignedMeasure.blowUp`,
  `MeasureTheory.LocalSignedMeasure.blowUp_dirac`,
  `MeasureTheory.LocalSignedMeasure.totalVariation_blowUp`,
  `MeasureTheory.LocalSignedMeasure.totalVariation_blowUp_closedBall`,
  `MeasureTheory.LocalSignedMeasure.totalVariation_blowUp_ball`,
  `MeasureTheory.LocalSignedMeasure.blowUp_apply`,
  `MeasureTheory.LocalSignedMeasure.blowUp_eq_zero_iff`,
  `MeasureTheory.LocalSignedMeasure.blowUp_add`,
  `MeasureTheory.LocalSignedMeasure.blowUp_blowUp`,
  `MeasureTheory.LocalSignedMeasure.blowUp_integral`.
-/

public section

noncomputable section

open Bornology (IsBounded)
open Filter Function Metric Set
open scoped ENNReal NNReal Topology CompactlySupported

namespace MeasureTheory

namespace LocalSignedMeasure

/-! ### 1. Real scalar multiplication and vector space structure -/

section Bornology

variable {X : Type*} [Bornology X] [MeasurableSpace X]

/-- Scalar multiplication of a locally finite signed measure by a real scalar. -/
protected def smul (c : ℝ) (μ : LocalSignedMeasure X) : LocalSignedMeasure X :=
  if _ : 0 ≤ c then
    ⟨ENNReal.ofReal c • μ.posPart, ENNReal.ofReal c • μ.negPart,
      μ.isBoundedlyFinite_posPart.smul ENNReal.ofReal_ne_top,
      μ.isBoundedlyFinite_negPart.smul ENNReal.ofReal_ne_top,
      ((μ.mutuallySingular.smul _).symm.smul _).symm⟩
  else
    ⟨ENNReal.ofReal (-c) • μ.negPart, ENNReal.ofReal (-c) • μ.posPart,
      μ.isBoundedlyFinite_negPart.smul ENNReal.ofReal_ne_top,
      μ.isBoundedlyFinite_posPart.smul ENNReal.ofReal_ne_top,
      ((μ.mutuallySingular.symm.smul _).symm.smul _).symm⟩

private lemma smul_pos_nonneg {c : ℝ} (hc : 0 ≤ c) (μ : LocalSignedMeasure X) :
    (LocalSignedMeasure.smul c μ).posPart = ENNReal.ofReal c • μ.posPart := by
  rw [LocalSignedMeasure.smul]; split_ifs; rfl

private lemma smul_neg_nonneg {c : ℝ} (hc : 0 ≤ c) (μ : LocalSignedMeasure X) :
    (LocalSignedMeasure.smul c μ).negPart = ENNReal.ofReal c • μ.negPart := by
  rw [LocalSignedMeasure.smul]; split_ifs; rfl

private lemma smul_pos_neg {c : ℝ} (hc : c < 0) (μ : LocalSignedMeasure X) :
    (LocalSignedMeasure.smul c μ).posPart = ENNReal.ofReal (-c) • μ.negPart := by
  rw [LocalSignedMeasure.smul]
  split_ifs with h
  · exact absurd hc (not_lt.mpr h)
  · rfl

private lemma smul_neg_neg {c : ℝ} (hc : c < 0) (μ : LocalSignedMeasure X) :
    (LocalSignedMeasure.smul c μ).negPart = ENNReal.ofReal (-c) • μ.posPart := by
  rw [LocalSignedMeasure.smul]
  split_ifs with h
  · exact absurd hc (not_lt.mpr h)
  · rfl

end Bornology

section Pseudometric

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]

private lemma ofReal_add_posPart_eq (a b : ℝ) :
    ENNReal.ofReal (max (a + b) 0) + ENNReal.ofReal (max (-a) 0) + ENNReal.ofReal (max (-b) 0) =
      ENNReal.ofReal (max (-(a + b)) 0) + ENNReal.ofReal (max a 0) +
        ENNReal.ofReal (max b 0) := by
  have h1 : max (a + b) 0 + max (-a) 0 + max (-b) 0 =
      max (-(a + b)) 0 + max a 0 + max b 0 := by simp only [max_def]; split_ifs <;> linarith
  have hnn : ∀ u : ℝ, 0 ≤ max u 0 := fun _ ↦ le_max_right _ _
  rw [← ENNReal.ofReal_add (hnn _) (hnn _),
    ← ENNReal.ofReal_add (add_nonneg (hnn _) (hnn _)) (hnn _), h1,
    ENNReal.ofReal_add (add_nonneg (hnn _) (hnn _)) (hnn _), ENNReal.ofReal_add (hnn _) (hnn _)]

private lemma smul_eq_ofSub (c : ℝ) (μ : LocalSignedMeasure X) :
    LocalSignedMeasure.smul c μ =
      ofSub (ENNReal.ofReal (max c 0) • μ.posPart + ENNReal.ofReal (max (-c) 0) • μ.negPart)
        (ENNReal.ofReal (max c 0) • μ.negPart + ENNReal.ofReal (max (-c) 0) • μ.posPart)
        ((μ.isBoundedlyFinite_posPart.smul ENNReal.ofReal_ne_top).add
          (μ.isBoundedlyFinite_negPart.smul ENNReal.ofReal_ne_top))
        ((μ.isBoundedlyFinite_negPart.smul ENNReal.ofReal_ne_top).add
          (μ.isBoundedlyFinite_posPart.smul ENNReal.ofReal_ne_top)) := by
  rw [LocalSignedMeasure.smul]
  split_ifs with hc
  · exact (ofSub_eq_of_add_eq _ _ _ _ _
      (by simp [max_eq_left hc, max_eq_right (neg_nonpos.mpr hc), add_comm])).symm
  · have hc' : c < 0 := not_le.mp hc
    exact (ofSub_eq_of_add_eq _ _ _ _ _
      (by simp [max_eq_right hc'.le, max_eq_left (neg_nonneg.mpr hc'.le), add_comm])).symm

/-- Real vector space structure on locally finite signed measures. -/
instance instModuleReal : Module ℝ (LocalSignedMeasure X) where
  smul := LocalSignedMeasure.smul
  one_smul μ := by
    change LocalSignedMeasure.smul 1 μ = μ
    ext : 1
    · rw [smul_pos_nonneg zero_le_one, ENNReal.ofReal_one, one_smul]
    · rw [smul_neg_nonneg zero_le_one, ENNReal.ofReal_one, one_smul]
  mul_smul a b μ := by
    change LocalSignedMeasure.smul (a * b) μ =
      LocalSignedMeasure.smul a (LocalSignedMeasure.smul b μ)
    by_cases ha : 0 ≤ a <;> by_cases hb : 0 ≤ b
    · ext : 1
      · rw [smul_pos_nonneg (mul_nonneg ha hb), smul_pos_nonneg ha, smul_pos_nonneg hb,
          smul_smul, ← ENNReal.ofReal_mul ha]
      · rw [smul_neg_nonneg (mul_nonneg ha hb), smul_neg_nonneg ha, smul_neg_nonneg hb,
          smul_smul, ← ENNReal.ofReal_mul ha]
    · have hb' : b < 0 := not_le.mp hb
      rcases ha.eq_or_lt with rfl | ha_pos
      · ext : 1 <;> simp [smul_pos_nonneg, smul_neg_nonneg]
      · have hab : a * b < 0 := mul_neg_of_pos_of_neg ha_pos hb'
        ext : 1
        · rw [smul_pos_neg hab, smul_pos_nonneg ha, smul_pos_neg hb',
            smul_smul, ← ENNReal.ofReal_mul ha, mul_neg]
        · rw [smul_neg_neg hab, smul_neg_nonneg ha, smul_neg_neg hb',
            smul_smul, ← ENNReal.ofReal_mul ha, mul_neg]
    · have ha' : a < 0 := not_le.mp ha
      rcases hb.eq_or_lt with rfl | hb_pos
      · ext : 1
        · rw [mul_zero, smul_pos_nonneg le_rfl, smul_pos_neg ha', smul_neg_nonneg le_rfl,
            ENNReal.ofReal_zero, zero_smul, zero_smul, smul_zero]
        · rw [mul_zero, smul_neg_nonneg le_rfl, smul_neg_neg ha', smul_pos_nonneg le_rfl,
            ENNReal.ofReal_zero, zero_smul, zero_smul, smul_zero]
      · have hab : a * b < 0 := mul_neg_of_neg_of_pos ha' hb_pos
        ext : 1
        · rw [smul_pos_neg hab, smul_pos_neg ha', smul_neg_nonneg hb,
            smul_smul, ← ENNReal.ofReal_mul (neg_nonneg.mpr ha'.le), neg_mul]
        · rw [smul_neg_neg hab, smul_neg_neg ha', smul_pos_nonneg hb,
            smul_smul, ← ENNReal.ofReal_mul (neg_nonneg.mpr ha'.le), neg_mul]
    · have ha' : a < 0 := not_le.mp ha
      have hb' : b < 0 := not_le.mp hb
      have hab : 0 ≤ a * b := (mul_pos_of_neg_of_neg ha' hb').le
      ext : 1
      · rw [smul_pos_nonneg hab, smul_pos_neg ha', smul_neg_neg hb',
          smul_smul, ← ENNReal.ofReal_mul (neg_nonneg.mpr ha'.le), neg_mul_neg]
      · rw [smul_neg_nonneg hab, smul_neg_neg ha', smul_pos_neg hb',
          smul_smul, ← ENNReal.ofReal_mul (neg_nonneg.mpr ha'.le), neg_mul_neg]
  smul_zero a := by
    change LocalSignedMeasure.smul a 0 = 0
    by_cases ha : 0 ≤ a
    · ext : 1 <;> simp [smul_pos_nonneg ha, smul_neg_nonneg ha]
    · have ha' : a < 0 := not_le.mp ha
      ext : 1 <;> simp [smul_pos_neg ha', smul_neg_neg ha']
  smul_add a μ ν := by
    change LocalSignedMeasure.smul a (μ + ν) =
      LocalSignedMeasure.smul a μ + LocalSignedMeasure.smul a ν
    rw [smul_eq_ofSub, smul_eq_ofSub, smul_eq_ofSub, ofSub_add_ofSub, ofSub_eq_ofSub_iff]
    have hbal := add_posPart_add_eq μ ν
    calc (ENNReal.ofReal (max a 0) • (μ + ν).posPart +
            ENNReal.ofReal (max (-a) 0) • (μ + ν).negPart) +
          ((ENNReal.ofReal (max a 0) • μ.negPart + ENNReal.ofReal (max (-a) 0) • μ.posPart) +
            (ENNReal.ofReal (max a 0) • ν.negPart + ENNReal.ofReal (max (-a) 0) • ν.posPart))
        = ENNReal.ofReal (max a 0) • ((μ + ν).posPart + (μ.negPart + ν.negPart)) +
            ENNReal.ofReal (max (-a) 0) • ((μ + ν).negPart + (μ.posPart + ν.posPart)) := by
            simp only [smul_add]; ac_rfl
      _ = ENNReal.ofReal (max a 0) • ((μ + ν).negPart + (μ.posPart + ν.posPart)) +
            ENNReal.ofReal (max (-a) 0) • ((μ + ν).posPart + (μ.negPart + ν.negPart)) := by
            rw [hbal]
      _ = _ := by simp only [smul_add]; ac_rfl
  add_smul a b μ := by
    change LocalSignedMeasure.smul (a + b) μ =
      LocalSignedMeasure.smul a μ + LocalSignedMeasure.smul b μ
    rw [smul_eq_ofSub, smul_eq_ofSub, smul_eq_ofSub, ofSub_add_ofSub, ofSub_eq_ofSub_iff]
    have hcoeff := ofReal_add_posPart_eq a b
    have hmp := congrArg (fun r : ℝ≥0∞ ↦ r • μ.posPart) hcoeff
    have hmn := congrArg (fun r : ℝ≥0∞ ↦ r • μ.negPart) hcoeff
    simp only [add_smul] at hmp hmn
    calc ENNReal.ofReal (max (a + b) 0) • μ.posPart +
            ENNReal.ofReal (max (-(a + b)) 0) • μ.negPart +
          (ENNReal.ofReal (max a 0) • μ.negPart + ENNReal.ofReal (max (-a) 0) • μ.posPart +
            (ENNReal.ofReal (max b 0) • μ.negPart + ENNReal.ofReal (max (-b) 0) • μ.posPart))
        = (ENNReal.ofReal (max (a + b) 0) • μ.posPart + ENNReal.ofReal (max (-a) 0) • μ.posPart +
            ENNReal.ofReal (max (-b) 0) • μ.posPart) +
          (ENNReal.ofReal (max (-(a + b)) 0) • μ.negPart + ENNReal.ofReal (max a 0) • μ.negPart +
            ENNReal.ofReal (max b 0) • μ.negPart) := by ac_rfl
      _ = (ENNReal.ofReal (max (-(a + b)) 0) • μ.posPart + ENNReal.ofReal (max a 0) • μ.posPart +
            ENNReal.ofReal (max b 0) • μ.posPart) +
          (ENNReal.ofReal (max (a + b) 0) • μ.negPart + ENNReal.ofReal (max (-a) 0) • μ.negPart +
            ENNReal.ofReal (max (-b) 0) • μ.negPart) := by rw [hmp, ← hmn]
      _ = _ := by ac_rfl
  zero_smul μ := by
    change LocalSignedMeasure.smul 0 μ = 0
    ext : 1
    · rw [smul_pos_nonneg le_rfl, ENNReal.ofReal_zero, zero_smul, zero_posPart]
    · rw [smul_neg_nonneg le_rfl, ENNReal.ofReal_zero, zero_smul, zero_negPart]

/-- Definitional unfolding of real scalar multiplication on `LocalSignedMeasure X`. -/
lemma smul_def (c : ℝ) (μ : LocalSignedMeasure X) :
    c • μ = LocalSignedMeasure.smul c μ := by rfl

/-- Positive Jordan part of `c • μ` for a nonnegative scalar `c ≥ 0`. -/
lemma smul_posPart_of_nonneg {c : ℝ} (hc : 0 ≤ c) (μ : LocalSignedMeasure X) :
    (c • μ).posPart = ENNReal.ofReal c • μ.posPart := smul_pos_nonneg hc μ

/-- Negative Jordan part of `c • μ` for a nonnegative scalar `c ≥ 0`. -/
lemma smul_negPart_of_nonneg {c : ℝ} (hc : 0 ≤ c) (μ : LocalSignedMeasure X) :
    (c • μ).negPart = ENNReal.ofReal c • μ.negPart := smul_neg_nonneg hc μ

/-- Positive Jordan part of `c • μ` for a negative scalar `c < 0`. -/
lemma smul_posPart_of_neg {c : ℝ} (hc : c < 0) (μ : LocalSignedMeasure X) :
    (c • μ).posPart = ENNReal.ofReal (-c) • μ.negPart := smul_pos_neg hc μ

/-- Negative Jordan part of `c • μ` for a negative scalar `c < 0`. -/
lemma smul_negPart_of_neg {c : ℝ} (hc : c < 0) (μ : LocalSignedMeasure X) :
    (c • μ).negPart = ENNReal.ofReal (-c) • μ.posPart := smul_neg_neg hc μ

/-- Total variation scales homogeneously under real scalar multiplication:
`|c • μ| = ofReal |c| • |μ|`. -/
@[simp, grind =]
theorem totalVariation_smul (c : ℝ) (μ : LocalSignedMeasure X) :
    (c • μ).totalVariation = ENNReal.ofReal |c| • μ.totalVariation := by
  by_cases hc : 0 ≤ c
  · rw [totalVariation_def, smul_posPart_of_nonneg hc, smul_negPart_of_nonneg hc,
      ← smul_add, abs_of_nonneg hc, ← totalVariation_def]
  · have hc' : c < 0 := not_le.mp hc
    rw [totalVariation_def, smul_posPart_of_neg hc', smul_negPart_of_neg hc',
      ← smul_add, add_comm μ.negPart, abs_of_neg hc', ← totalVariation_def]

/-- Nonnegative scalar multiplication commutes with embedding nonnegative measures via
`ofMeasure`. -/
theorem smul_ofMeasure_of_nonneg {c : ℝ} (hc : 0 ≤ c) (μ : Measure X)
    (hμ : IsBoundedlyFinite μ) :
    c • ofMeasure μ hμ = ofMeasure (ENNReal.ofReal c • μ) (hμ.smul ENNReal.ofReal_ne_top) := by
  ext : 1 <;> simp [smul_posPart_of_nonneg hc, smul_negPart_of_nonneg hc]

/-! ### 2. Linearity of restriction, evaluation, and integration -/

/-- Set restriction is additive on locally finite signed measures. -/
theorem restrict_add (μ ν : LocalSignedMeasure X) (s : Set X) :
    (μ + ν).restrict s = μ.restrict s + ν.restrict s := by
  have h1 := congrArg (fun ρ : Measure X ↦ ρ.restrict s) (add_posPart_add_eq μ ν)
  simp only [Measure.restrict_add, ← restrict_posPart, ← restrict_negPart] at h1
  exact (eq_ofSub_of_add_eq ((μ + ν).restrict s)
    ((μ.restrict s).isBoundedlyFinite_posPart.add (ν.restrict s).isBoundedlyFinite_posPart)
    ((μ.restrict s).isBoundedlyFinite_negPart.add (ν.restrict s).isBoundedlyFinite_negPart)
    h1).trans (add_def (μ.restrict s) (ν.restrict s)).symm

/-- Set restriction commutes with real scalar multiplication. -/
theorem restrict_smul (c : ℝ) (μ : LocalSignedMeasure X) (s : Set X) :
    (c • μ).restrict s = c • (μ.restrict s) := by
  by_cases hc : 0 ≤ c
  · ext : 1 <;>
      simp [smul_posPart_of_nonneg hc, smul_negPart_of_nonneg hc, Measure.restrict_smul]
  · have hc' : c < 0 := not_le.mp hc
    ext : 1 <;>
      simp [smul_posPart_of_neg hc', smul_negPart_of_neg hc', Measure.restrict_smul]

/-- Signed set evaluation is additive on sets where both summands have finite total variation. -/
theorem apply_add_of_ne_top (μ ν : LocalSignedMeasure X) {s : Set X}
    (hμ : μ.totalVariation s ≠ ⊤) (hν : ν.totalVariation s ≠ ⊤) :
    (μ + ν).apply s = μ.apply s + ν.apply s := by
  have hbal := add_posPart_add_eq μ ν
  have hμp := ne_top_of_le_ne_top hμ (μ.posPart_le_totalVariation s)
  have hμn := ne_top_of_le_ne_top hμ (μ.negPart_le_totalVariation s)
  have hνp := ne_top_of_le_ne_top hν (ν.posPart_le_totalVariation s)
  have hνn := ne_top_of_le_ne_top hν (ν.negPart_le_totalVariation s)
  have hadd_top := ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨hμ, hν⟩)
    (totalVariation_add_le μ ν s)
  have hsp := ne_top_of_le_ne_top hadd_top ((μ + ν).posPart_le_totalVariation s)
  have hsn := ne_top_of_le_ne_top hadd_top ((μ + ν).negPart_le_totalVariation s)
  have heq := congrArg (fun ρ : Measure X ↦ ρ.real s) hbal
  simp only [Measure.real, add_apply] at heq
  rw [ENNReal.toReal_add hsp (ENNReal.add_ne_top.mpr ⟨hμn, hνn⟩), ENNReal.toReal_add hμn hνn,
    ENNReal.toReal_add hsn (ENNReal.add_ne_top.mpr ⟨hμp, hνp⟩), ENNReal.toReal_add hμp hνp] at heq
  simp only [apply_def, Measure.real]; linarith

/-- Signed set evaluation is additive on every bounded set. -/
theorem apply_add (μ ν : LocalSignedMeasure X) {s : Set X} (hs : IsBounded s) :
    (μ + ν).apply s = μ.apply s + ν.apply s :=
  apply_add_of_ne_top μ ν (μ.isBoundedlyFinite_totalVariation.measure_ne_top hs)
    (ν.isBoundedlyFinite_totalVariation.measure_ne_top hs)

/-- Signed set evaluation is homogeneous under real scalar multiplication. -/
theorem apply_smul (c : ℝ) (μ : LocalSignedMeasure X) (s : Set X) :
    (c • μ).apply s = c * μ.apply s := by
  by_cases hc : 0 ≤ c
  · simp only [apply_def, Measure.real, smul_posPart_of_nonneg hc, smul_negPart_of_nonneg hc,
      smul_apply, smul_eq_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal hc]; ring
  · have hc' : c < 0 := not_le.mp hc
    simp only [apply_def, Measure.real, smul_posPart_of_neg hc', smul_negPart_of_neg hc',
      smul_apply, smul_eq_mul, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (neg_nonneg.mpr hc'.le)]; ring

/-- Signed Bochner integration is additive in the measure for functions integrable with respect to
both total variation measures. -/
theorem integral_add_left (μ ν : LocalSignedMeasure X) {f : X → ℝ}
    (hμ : Integrable f μ.totalVariation) (hν : Integrable f ν.totalVariation) :
    (μ + ν).integral f = μ.integral f + ν.integral f := by
  have hbal := add_posPart_add_eq μ ν
  have hμp := hμ.mono_measure μ.posPart_le_totalVariation
  have hμn := hμ.mono_measure μ.negPart_le_totalVariation
  have hνp := hν.mono_measure ν.posPart_le_totalVariation
  have hνn := hν.mono_measure ν.negPart_le_totalVariation
  have hadd_int := (hμ.add_measure hν).mono_measure (totalVariation_add_le μ ν)
  have heq := congrArg (fun ρ : Measure X ↦ ∫ x, f x ∂ρ) hbal
  rw [integral_add_measure (hadd_int.mono_measure (μ + ν).posPart_le_totalVariation)
      (hμn.add_measure hνn),
    integral_add_measure (hadd_int.mono_measure (μ + ν).negPart_le_totalVariation)
      (hμp.add_measure hνp),
    integral_add_measure hμn hνn, integral_add_measure hμp hνp] at heq
  simp only [integral_def]; linarith

/-- Signed Bochner integration is subtractive in the measure for functions integrable with respect
to both total variation measures. -/
theorem integral_sub_left (μ ν : LocalSignedMeasure X) {f : X → ℝ}
    (hμ : Integrable f μ.totalVariation) (hν : Integrable f ν.totalVariation) :
    (μ - ν).integral f = μ.integral f - ν.integral f := by
  rw [sub_eq_add_neg, integral_add_left μ (-ν) hμ (by simpa using hν), integral_neg_left,
    sub_eq_add_neg]

/-- Signed Bochner integration is homogeneous with respect to scalar multiplication of the
measure. -/
theorem integral_smul_left (c : ℝ) (μ : LocalSignedMeasure X) (f : X → ℝ) :
    (c • μ).integral f = c * μ.integral f := by
  by_cases hc : 0 ≤ c
  · simp only [integral_def, smul_posPart_of_nonneg hc, smul_negPart_of_nonneg hc,
      integral_smul_measure, ENNReal.toReal_ofReal hc, smul_eq_mul]; ring
  · have hc' : c < 0 := not_le.mp hc
    simp only [integral_def, smul_posPart_of_neg hc', smul_negPart_of_neg hc',
      integral_smul_measure, ENNReal.toReal_ofReal (neg_nonneg.mpr hc'.le), smul_eq_mul]; ring

/-- Signed Bochner integration against a canonical difference `ofSub p q` equals the difference
of the Bochner integrals against `p` and `q`. -/
theorem integral_ofSub (p q : Measure X) (hp : IsBoundedlyFinite p) (hq : IsBoundedlyFinite q)
    {f : X → ℝ} (hfp : Integrable f p) (hfq : Integrable f q) :
    (ofSub p q hp hq).integral f = (∫ x, f x ∂p) - ∫ x, f x ∂q := by
  rw [← ofMeasure_sub_ofMeasure p q hp hq,
    integral_sub_left (ofMeasure p hp) (ofMeasure q hq) (by simpa using hfp) (by simpa using hfq),
    integral_ofMeasure, integral_ofMeasure]

/-! ### 3. Borel extensionality and `C_c(X, ℝ)` functional API -/

section IntegralsBorel

variable [OpensMeasurableSpace X]

/-- Two locally finite signed Borel measures on a pseudometric space are equal if their set
evaluations agree on all bounded measurable sets. -/
theorem ext_of_apply_eq_of_isBounded {μ ν : LocalSignedMeasure X}
    (h : ∀ s : Set X, MeasurableSet s → IsBounded s → μ.apply s = ν.apply s) : μ = ν := by
  rw [eq_iff_posPart_add_eq]; ext s hs
  rcases isEmpty_or_nonempty X with _ | ⟨⟨x₀⟩⟩
  · simp [Set.eq_empty_of_isEmpty s]
  · let b : ℕ → Set X := fun n ↦ Metric.closedBall x₀ n
    let d : ℕ → Set X := disjointed b
    have hd_meas : ∀ n, MeasurableSet (d n) :=
      fun n ↦ MeasurableSet.disjointed (fun _ ↦ Metric.isClosed_closedBall.measurableSet) n
    have hs_eq : s = ⋃ n, s ∩ d n := by
      rw [← Set.inter_iUnion, iUnion_disjointed, Metric.iUnion_closedBall_nat x₀, Set.inter_univ]
    have hpiece : ∀ n, (μ.posPart + ν.negPart) (s ∩ d n) = (ν.posPart + μ.negPart) (s ∩ d n) :=
      fun n ↦ by
      have hbd : IsBounded (s ∩ d n) :=
        isBounded_closedBall.subset (inter_subset_right.trans (disjointed_subset b n))
      have happ := h (s ∩ d n) (hs.inter (hd_meas n)) hbd
      have hμp := μ.isBoundedlyFinite_posPart.measure_ne_top hbd
      have hμn := μ.isBoundedlyFinite_negPart.measure_ne_top hbd
      have hνp := ν.isBoundedlyFinite_posPart.measure_ne_top hbd
      have hνn := ν.isBoundedlyFinite_negPart.measure_ne_top hbd
      simp only [apply_def, Measure.real] at happ
      rw [add_apply, add_apply,
        ← ENNReal.toReal_eq_toReal_iff' (ENNReal.add_ne_top.mpr ⟨hμp, hνn⟩)
          (ENNReal.add_ne_top.mpr ⟨hνp, hμn⟩),
        ENNReal.toReal_add hμp hνn, ENNReal.toReal_add hνp hμn]; linarith
    have hsd_disj : Pairwise (Disjoint on fun n ↦ s ∩ d n) :=
      (disjoint_disjointed b).mono fun _ _ hij ↦ hij.mono inter_subset_right inter_subset_right
    rw [hs_eq, measure_iUnion hsd_disj (fun n ↦ hs.inter (hd_meas n)),
      measure_iUnion hsd_disj (fun n ↦ hs.inter (hd_meas n))]
    simp_rw [hpiece]

/-- Every compactly supported continuous real function is integrable with respect to the total
variation of a locally finite signed Borel measure. -/
lemma integrable_compactlySupported (μ : LocalSignedMeasure X) (f : C_c(X, ℝ)) :
    Integrable f μ.totalVariation := by
  have _ := μ.isBoundedlyFinite_totalVariation.isFiniteMeasureOnCompacts
  exact f.integrable

/-- Additivity of `C_c(X, ℝ)` integration in the signed measure. -/
theorem integral_compactlySupported_add (μ ν : LocalSignedMeasure X) (f : C_c(X, ℝ)) :
    (μ + ν).integral f = μ.integral f + ν.integral f :=
  integral_add_left μ ν (μ.integrable_compactlySupported f) (ν.integrable_compactlySupported f)

/-- Subtractivity of `C_c(X, ℝ)` integration in the signed measure. -/
theorem integral_compactlySupported_sub (μ ν : LocalSignedMeasure X) (f : C_c(X, ℝ)) :
    (μ - ν).integral f = μ.integral f - ν.integral f :=
  integral_sub_left μ ν (μ.integrable_compactlySupported f) (ν.integrable_compactlySupported f)

/-- Integration of `C_c(X, ℝ)` functions as an `ℝ`-linear functional on `C_c(X, ℝ)`. -/
def toLinearMap (μ : LocalSignedMeasure X) : C_c(X, ℝ) →ₗ[ℝ] ℝ where
  toFun f := μ.integral f
  map_add' f g :=
    μ.integral_add_right (μ.integrable_compactlySupported f) (μ.integrable_compactlySupported g)
  map_smul' c f := by simpa using μ.integral_smul_right c f

/-- Pointwise evaluation of the `ℝ`-linear functional `LocalSignedMeasure.toLinearMap`. -/
@[simp, grind =]
lemma toLinearMap_apply (μ : LocalSignedMeasure X) (f : C_c(X, ℝ)) :
    μ.toLinearMap f = μ.integral f := by rfl

/-- Sup-norm bound on signed integration of a `C_c(X, ℝ)` test function supported in a compact
set `K`. -/
theorem abs_integral_compactlySupported_le [T2Space X] (μ : LocalSignedMeasure X) {K : Set X}
    (hK : IsCompact K) (f : C_c(X, ℝ)) {C : ℝ} (hfK : tsupport (f : X → ℝ) ⊆ K)
    (hfC : ∀ x, |f x| ≤ C) : |μ.integral f| ≤ C * μ.totalVariation.real K :=
  μ.abs_integral_le_mul_totalVariation hK.isClosed.measurableSet
    (μ.isBoundedlyFinite_totalVariation.measure_ne_top hK.isBounded)
    (μ.integrable_compactlySupported f) hfK hfC

/-- Additivity of signed integration in the measure for bounded continuous functions with bounded
topological support. -/
theorem integral_boundedContinuous_add (μ ν : LocalSignedMeasure X) {g : X → ℝ}
    (hg : Continuous g) (hbd : IsBounded (range g)) (hsupp : IsBounded (tsupport g)) :
    (μ + ν).integral g = μ.integral g + ν.integral g :=
  integral_add_left μ ν (μ.isBoundedlyFinite_totalVariation.integrable_of_continuous hg hbd hsupp)
    (ν.isBoundedlyFinite_totalVariation.integrable_of_continuous hg hbd hsupp)

end IntegralsBorel

end Pseudometric

/-! ### 4. Affine blow-up semigroup on normed Borel spaces -/

section BlowUp

section Homeomorph

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Affine blow-up homeomorphism `z ↦ r⁻¹ • (z - x)` for `r ≠ 0`. -/
def affineBlowUpHomeomorph (x : E) {r : ℝ} (hr : r ≠ 0) : E ≃ₜ E where
  toFun := affineBlowUp x r
  invFun y := x + r • y
  left_inv z := by simp [affineBlowUp_apply, smul_inv_smul₀ hr]
  right_inv y := by simp [affineBlowUp_apply, inv_smul_smul₀ hr]
  continuous_toFun := continuous_affineBlowUp x r
  continuous_invFun := continuous_const.add (continuous_const.smul continuous_id)

/-- Forward action of `LocalSignedMeasure.affineBlowUpHomeomorph`. -/
@[simp, grind =]
lemma affineBlowUpHomeomorph_apply (x : E) {r : ℝ} (hr : r ≠ 0) (z : E) :
    affineBlowUpHomeomorph x hr z = affineBlowUp x r z := by rfl

/-- Inverse action of `LocalSignedMeasure.affineBlowUpHomeomorph`. -/
@[simp, grind =]
lemma affineBlowUpHomeomorph_symm_apply (x : E) {r : ℝ} (hr : r ≠ 0) (y : E) :
    (affineBlowUpHomeomorph x hr).symm y = x + r • y := by rfl

private lemma preimage_affineBlowUp_ball {x : E} {s : ℝ} (hs : 0 < s) (y : E) (R : ℝ) :
    affineBlowUp x s ⁻¹' Metric.ball y R = Metric.ball (x + s • y) (R * s) := by
  ext z
  simp only [mem_preimage, Metric.mem_ball, affineBlowUp_apply, dist_eq_norm]
  have hsmul : s • (s⁻¹ • (z - x) - y) = z - (x + s • y) := by
    rw [smul_sub, smul_inv_smul₀ hs.ne', sub_add_eq_sub_sub]
  have hnorm : ‖s⁻¹ • (z - x) - y‖ = s⁻¹ * ‖z - (x + s • y)‖ := by
    calc
      ‖s⁻¹ • (z - x) - y‖ = s⁻¹ * (s * ‖s⁻¹ • (z - x) - y‖) :=
        (inv_mul_cancel_left₀ hs.ne' _).symm
      _ = s⁻¹ * ‖s • (s⁻¹ • (z - x) - y)‖ := by rw [norm_smul, Real.norm_eq_abs, abs_of_pos hs]
      _ = s⁻¹ * ‖z - (x + s • y)‖ := by rw [hsmul]
  rw [hnorm, inv_mul_lt_iff₀ hs, mul_comm s R]

end Homeomorph

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Pushforward under `affineBlowUp x r` (`r ≠ 0`) preserves bounded finiteness of Borel
measures on a normed space. -/
theorem isBoundedlyFinite_blowUpMeasure (x : E) {r : ℝ} (hr : r ≠ 0) {μ : Measure E}
    (hμ : IsBoundedlyFinite μ) : IsBoundedlyFinite (blowUpMeasure x r μ) := by
  intro s hs
  obtain ⟨R, hR⟩ := isBounded_iff_subset_closedBall (0 : E) |>.mp hs
  calc blowUpMeasure x r μ s
      ≤ blowUpMeasure x r μ (Metric.closedBall (0 : E) R) := measure_mono hR
    _ = μ (affineBlowUp x r ⁻¹' Metric.closedBall (0 : E) R) :=
        Measure.map_apply (continuous_affineBlowUp x r).measurable
          Metric.isClosed_closedBall.measurableSet
    _ ≤ μ (Metric.closedBall x (|r| * R)) := measure_mono fun z hz ↦ by
        have hzm : dist (r⁻¹ • (z - x)) 0 ≤ R := Metric.mem_closedBall.mp hz
        rw [dist_zero_right, norm_smul, Real.norm_eq_abs, abs_inv] at hzm
        rw [Metric.mem_closedBall, dist_eq_norm]
        have hpos : 0 < |r| := abs_pos.mpr hr
        calc ‖z - x‖ = |r| * (|r|⁻¹ * ‖z - x‖) := by
                rw [← mul_assoc, mul_inv_cancel₀ hpos.ne', one_mul]
          _ ≤ |r| * R := mul_le_mul_of_nonneg_left hzm hpos.le
    _ < ∞ := hμ.measure_closedBall_lt_top x (|r| * R)

/-- Pushforward under `affineBlowUp x r` (`r ≠ 0`) preserves mutual singularity of Borel
measures on a normed space. -/
theorem mutuallySingular_blowUpMeasure (x : E) {r : ℝ} (hr : r ≠ 0) {p q : Measure E}
    (hpq : p ⟂ₘ q) : blowUpMeasure x r p ⟂ₘ blowUpMeasure x r q := by
  have hfn : (affineBlowUpHomeomorph x hr : E → E) = affineBlowUp x r :=
    funext (affineBlowUpHomeomorph_apply x hr)
  simpa only [blowUpMeasure_def, hfn] using
    (affineBlowUpHomeomorph x hr).measurableEmbedding.mutuallySingular_map hpq

/-- Affine blow-up pushforward `T_{x, r#}(μ)` of a locally finite signed measure
(`0` if `r = 0`). -/
def blowUp (x : E) (r : ℝ) (μ : LocalSignedMeasure E) : LocalSignedMeasure E :=
  if hr : r = 0 then 0
  else
    { posPart := blowUpMeasure x r μ.posPart
      negPart := blowUpMeasure x r μ.negPart
      isBoundedlyFinite_posPart :=
        isBoundedlyFinite_blowUpMeasure x hr μ.isBoundedlyFinite_posPart
      isBoundedlyFinite_negPart :=
        isBoundedlyFinite_blowUpMeasure x hr μ.isBoundedlyFinite_negPart
      mutuallySingular := mutuallySingular_blowUpMeasure x hr μ.mutuallySingular }

/-- Definitional unfolding of `LocalSignedMeasure.blowUp`. -/
lemma blowUp_def (x : E) (r : ℝ) (μ : LocalSignedMeasure E) :
    blowUp x r μ =
      if hr : r = 0 then 0
      else
        { posPart := blowUpMeasure x r μ.posPart
          negPart := blowUpMeasure x r μ.negPart
          isBoundedlyFinite_posPart :=
            isBoundedlyFinite_blowUpMeasure x hr μ.isBoundedlyFinite_posPart
          isBoundedlyFinite_negPart :=
            isBoundedlyFinite_blowUpMeasure x hr μ.isBoundedlyFinite_negPart
          mutuallySingular := mutuallySingular_blowUpMeasure x hr μ.mutuallySingular } := by rfl

/-- Blow-up at scale `r = 0` vanishes identically. -/
@[simp, grind =]
lemma blowUp_r_zero (x : E) (μ : LocalSignedMeasure E) : blowUp x 0 μ = 0 := by simp [blowUp]

/-- Positive Jordan part of `blowUp x r μ` for `r ≠ 0`. -/
lemma blowUp_posPart {x : E} {r : ℝ} (hr : r ≠ 0) (μ : LocalSignedMeasure E) :
    (blowUp x r μ).posPart = blowUpMeasure x r μ.posPart := by simp [blowUp, hr]

/-- Negative Jordan part of `blowUp x r μ` for `r ≠ 0`. -/
lemma blowUp_negPart {x : E} {r : ℝ} (hr : r ≠ 0) (μ : LocalSignedMeasure E) :
    (blowUp x r μ).negPart = blowUpMeasure x r μ.negPart := by simp [blowUp, hr]

/-- Blow-up of the zero signed measure is `0`. -/
@[simp, grind =]
lemma blowUp_zero_measure (x : E) (r : ℝ) : blowUp x r (0 : LocalSignedMeasure E) = 0 := by
  by_cases hr : r = 0
  · simp [blowUp, hr]
  · ext : 1 <;> simp [blowUp_posPart hr, blowUp_negPart hr]

/-- Blow-up at center `0` and scale `1` is the identity on locally finite signed measures. -/
@[simp, grind =]
theorem blowUp_zero_one (μ : LocalSignedMeasure E) : blowUp (0 : E) 1 μ = μ := by
  ext : 1 <;> simp [blowUp_posPart one_ne_zero, blowUp_negPart one_ne_zero]

/-- Blow-up commutes with embedding nonnegative boundedly finite measures via `ofMeasure`. -/
theorem blowUp_ofMeasure (x : E) {r : ℝ} (hr : r ≠ 0) (μ : Measure E)
    (hμ : IsBoundedlyFinite μ) :
    blowUp x r (ofMeasure μ hμ) =
      ofMeasure (blowUpMeasure x r μ) (isBoundedlyFinite_blowUpMeasure x hr hμ) := by
  ext : 1 <;> simp [blowUp_posPart hr, blowUp_negPart hr]

/-- Affine blow-up of a Dirac mass at nonzero scale `r ≠ 0`. -/
theorem blowUp_dirac (x₀ : E) {r : ℝ} (hr : r ≠ 0) (x : E) :
    blowUp x₀ r (ofMeasure (Measure.dirac x) (.dirac x)) =
      ofMeasure (Measure.dirac (r⁻¹ • (x - x₀))) (.dirac _) := by
  ext : 1
  · simp [blowUp_posPart hr]
  · simp [blowUp_negPart hr]

/-- Total variation commutes with affine blow-ups at nonzero scales. -/
@[simp, grind =]
theorem totalVariation_blowUp (x : E) {r : ℝ} (hr : r ≠ 0) (μ : LocalSignedMeasure E) :
    (blowUp x r μ).totalVariation = blowUpMeasure x r μ.totalVariation := by
  rw [totalVariation_def, blowUp_posPart hr, blowUp_negPart hr, blowUpMeasure_def,
    blowUpMeasure_def, blowUpMeasure_def, totalVariation_def,
    ← Measure.map_add _ _ (continuous_affineBlowUp x r).measurable]

/-- Total variation of a blow-up on a closed ball rescales to the original closed ball. -/
theorem totalVariation_blowUp_closedBall (x : E) {r : ℝ} (hr : 0 < r) (μ : LocalSignedMeasure E)
    (y : E) (R : ℝ) :
    (blowUp x r μ).totalVariation (Metric.closedBall y R) =
      μ.totalVariation (Metric.closedBall (x + r • y) (R * r)) := by
  rw [totalVariation_blowUp x hr.ne', blowUpMeasure_closedBall hr]

/-- Total variation of a blow-up on an open ball rescales to the original open ball. -/
theorem totalVariation_blowUp_ball (x : E) {r : ℝ} (hr : 0 < r) (μ : LocalSignedMeasure E)
    (y : E) (R : ℝ) :
    (blowUp x r μ).totalVariation (Metric.ball y R) =
      μ.totalVariation (Metric.ball (x + r • y) (R * r)) := by
  rw [totalVariation_blowUp x hr.ne',
    blowUpMeasure_apply μ.totalVariation Metric.isOpen_ball.measurableSet,
    preimage_affineBlowUp_ball hr]

/-- Set evaluation of a blow-up at nonzero scale `r ≠ 0` pulls back sets along
`affineBlowUp x r`. -/
theorem blowUp_apply (x : E) {r : ℝ} (hr : r ≠ 0) (μ : LocalSignedMeasure E) (s : Set E) :
    (blowUp x r μ).apply s = μ.apply (affineBlowUp x r ⁻¹' s) := by
  have he := (affineBlowUpHomeomorph x hr).measurableEmbedding
  have hfn : (affineBlowUpHomeomorph x hr : E → E) = affineBlowUp x r := rfl
  simp only [apply_def, Measure.real, blowUp_posPart hr, blowUp_negPart hr, blowUpMeasure_def]
  rw [← hfn, he.map_apply μ.posPart s, he.map_apply μ.negPart s]

/-- Blow-up at a nonzero scale is injective on the zero signed measure. -/
theorem blowUp_eq_zero_iff (x : E) {r : ℝ} (hr : r ≠ 0) {μ : LocalSignedMeasure E} :
    blowUp x r μ = 0 ↔ μ = 0 := by
  rw [← totalVariation_eq_zero_iff, totalVariation_blowUp x hr,
    blowUpMeasure_eq_zero_iff hr, totalVariation_eq_zero_iff]

/-- Blow-up commutes with negation. -/
@[simp, grind =]
theorem blowUp_neg (x : E) (r : ℝ) (μ : LocalSignedMeasure E) :
    blowUp x r (-μ) = -blowUp x r μ := by
  by_cases hr : r = 0
  · simp [hr]
  · ext : 1 <;> simp [blowUp_posPart hr, blowUp_negPart hr]

/-- Blow-up commutes with real scalar multiplication. -/
@[simp, grind =]
theorem blowUp_smul (x : E) (r : ℝ) (c : ℝ) (μ : LocalSignedMeasure E) :
    blowUp x r (c • μ) = c • blowUp x r μ := by
  by_cases hr : r = 0
  · simp [hr]
  · by_cases hc : 0 ≤ c
    · ext : 1 <;>
        simp [blowUp_posPart hr, blowUp_negPart hr, smul_posPart_of_nonneg hc,
          smul_negPart_of_nonneg hc]
    · have hc' : c < 0 := not_le.mp hc
      ext : 1 <;>
        simp [blowUp_posPart hr, blowUp_negPart hr, smul_posPart_of_neg hc',
          smul_negPart_of_neg hc']

/-- Blow-up is additive on locally finite signed measures. -/
theorem blowUp_add (x : E) (r : ℝ) (μ ν : LocalSignedMeasure E) :
    blowUp x r (μ + ν) = blowUp x r μ + blowUp x r ν := by
  by_cases hr : r = 0
  · simp [hr]
  · have hmap : ∀ a b : Measure E,
        blowUpMeasure x r (a + b) = blowUpMeasure x r a + blowUpMeasure x r b :=
      fun a b ↦ Measure.map_add _ _ (continuous_affineBlowUp x r).measurable
    have h1 := congrArg (blowUpMeasure x r) (add_posPart_add_eq μ ν)
    simp only [hmap, ← blowUp_posPart hr, ← blowUp_negPart hr] at h1
    exact (eq_ofSub_of_add_eq (blowUp x r (μ + ν))
      ((blowUp x r μ).isBoundedlyFinite_posPart.add (blowUp x r ν).isBoundedlyFinite_posPart)
      ((blowUp x r μ).isBoundedlyFinite_negPart.add (blowUp x r ν).isBoundedlyFinite_negPart)
      h1).trans (add_def (blowUp x r μ) (blowUp x r ν)).symm

/-- Blow-up is subtractive on locally finite signed measures. -/
theorem blowUp_sub (x : E) (r : ℝ) (μ ν : LocalSignedMeasure E) :
    blowUp x r (μ - ν) = blowUp x r μ - blowUp x r ν := by
  rw [sub_eq_add_neg, blowUp_add, blowUp_neg, sub_eq_add_neg]

/-- Semigroup composition law `T_{y, t#}(T_{x, s#}(μ)) = T_{x + s • y, s * t#}(μ)`. -/
theorem blowUp_blowUp (x y : E) (s t : ℝ) (μ : LocalSignedMeasure E) :
    blowUp y t (blowUp x s μ) = blowUp (x + s • y) (s * t) μ := by
  by_cases hs : s = 0
  · simp [hs]
  · by_cases ht : t = 0
    · simp [ht]
    · have hst : s * t ≠ 0 := mul_ne_zero hs ht
      ext : 1 <;>
        simp [blowUp_posPart, blowUp_negPart, hs, ht, hst, blowUpMeasure_blowUpMeasure hs]

/-- Origin dilation semigroup law `T_{0, t#}(T_{x, s#}(μ)) = T_{x, s * t#}(μ)`. -/
theorem blowUp_zero_blowUp (x : E) (s t : ℝ) (μ : LocalSignedMeasure E) :
    blowUp 0 t (blowUp x s μ) = blowUp x (s * t) μ := by simpa using blowUp_blowUp x 0 s t μ

/-- Change-of-variables formula for integration against an affine blow-up at nonzero scale. -/
theorem blowUp_integral (x : E) {r : ℝ} (hr : r ≠ 0) (μ : LocalSignedMeasure E) (f : E → ℝ) :
    (blowUp x r μ).integral f = μ.integral (fun z ↦ f (affineBlowUp x r z)) := by
  have he := (affineBlowUpHomeomorph x hr).measurableEmbedding
  have hfn : (affineBlowUpHomeomorph x hr : E → E) = affineBlowUp x r := rfl
  simp only [integral_def, blowUp_posPart hr, blowUp_negPart hr, blowUpMeasure_def]
  rw [← hfn, he.integral_map f, he.integral_map f]

end BlowUp

end LocalSignedMeasure

end MeasureTheory
