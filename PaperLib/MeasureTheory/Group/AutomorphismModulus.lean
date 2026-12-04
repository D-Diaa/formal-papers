module

public import Mathlib.Analysis.Quaternion
public import Mathlib.MeasureTheory.Measure.Haar.DistribChar
public import Mathlib.MeasureTheory.Measure.Haar.MulEquivHaarChar

import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.MeasureTheory.Measure.ContinuousPreimage
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex

/-!
# Automorphism Haar Modulus, Struble Metrics, and Local-Field Determinants

This module builds directly on Mathlib's `MeasureTheory.mulEquivHaarChar`,
`MeasureTheory.addEquivAddHaarChar`, and `MeasureTheory.distribHaarChar` to provide:

1. **Automorphism change-of-variables calculus**: image/preimage scaling, pushforward scaling,
   Lebesgue, $L^1$, $L^\infty$, integrability, and Bochner integral change of variables, plus
   the real-line classification of `ℝ ≃ₜ+ ℝ`.
2. **Struble's symmetric-difference metric**: `MeasureTheory.strubleDist` (additive
   `MeasureTheory.addStrubleDist`), left-invariance, metric axioms, exact automorphism scaling
   `MeasureTheory.strubleDist_mulEquiv`, topological compatibility
   `MeasureTheory.hasBasis_strubleDist_of_hasAntitoneBasis`, and the canonical Struble basis
   `MeasureTheory.strubleBasis` on first-countable locally compact Hausdorff groups.
3. **Determinant modulus formula over locally compact normed fields**: `GL (Fin n) K` action
   `MeasureTheory.glMulVecContinuousAddEquiv`, the determinant formula
   `MeasureTheory.addEquivAddHaarChar_glMulVec_eq_distribHaarChar_det`, and explicit evaluations
   of `distribHaarChar` on `ℝ`, `ℂ`, and `ℍ`.
4. **Nontrivial concrete witnesses**: scaling by `2` (`= 2 ≠ 1`), negation (`= 1`), and the
   closed-form dyadic Struble distance `min (2 * |x - y|) 4` on `(ℝ, volume)`.

## Main declarations

- `MeasureTheory.measure_image_mulEquiv`, `MeasureTheory.measure_preimage_mulEquiv`,
  `MeasureTheory.measure_preimage_mulEquiv_symm`, `MeasureTheory.map_mulEquiv_eq_smul`,
  `MeasureTheory.lintegral_comp_mulEquiv`, `MeasureTheory.eLpNorm_one_comp_mulEquiv`,
  `MeasureTheory.eLpNorm_top_comp_mulEquiv`, `MeasureTheory.integrable_comp_mulEquiv_iff`,
  `MeasureTheory.integral_comp_mulEquiv`, `MeasureTheory.continuousAddEquiv_real_eq_smul`,
  `MeasureTheory.addEquivAddHaarChar_continuousAddEquiv_real`,
  `MeasureTheory.dist_continuousAddEquiv_real`
- `MeasureTheory.strubleDist`, `MeasureTheory.addStrubleDist`, `MeasureTheory.strubleDist_def`,
  `MeasureTheory.strubleDist_nonneg`, `MeasureTheory.strubleDist_self`,
  `MeasureTheory.strubleDist_comm`, `MeasureTheory.strubleDist_mul_left`,
  `MeasureTheory.strubleDist_triangle`, `MeasureTheory.strubleDist_le_two_mul_max`,
  `MeasureTheory.strubleDist_eq_zero_iff`, `MeasureTheory.strubleDist_mulEquiv`,
  `MeasureTheory.hasBasis_strubleDist_of_hasAntitoneBasis`, `MeasureTheory.strubleBasis`,
  `MeasureTheory.measure_strubleBasis_ne_top`, `MeasureTheory.measureReal_strubleBasis_le_zero`,
  `MeasureTheory.hasBasis_strubleDist_strubleBasis`
- `MeasureTheory.glMulVecContinuousAddEquiv`,
  `MeasureTheory.addEquivAddHaarChar_glMulVec_eq_distribHaarChar_det`,
  `MeasureTheory.distribHaarChar_real`, `MeasureTheory.distribHaarChar_complex`,
  `MeasureTheory.distribHaarChar_quaternion`
- `MeasureTheory.scaleTwoContinuousAddEquiv`, `MeasureTheory.negContinuousAddEquiv`,
  `MeasureTheory.addEquivAddHaarChar_scaleTwo`, `MeasureTheory.addEquivAddHaarChar_neg_real`,
  `MeasureTheory.dyadicStrubleBasis`, `MeasureTheory.addStrubleDist_dyadicStrubleBasis`
-/

@[expose] public section

open Filter MeasureTheory.Measure Set Topology
open scoped ENNReal NNReal Pointwise Quaternion symmDiff

namespace MeasureTheory

/-! ### Section 1: Change-of-Variables Calculus for Automorphism Haar Modulus -/

section AutomorphismCalculus

variable {G : Type*} [Group G] [TopologicalSpace G] [MeasurableSpace G]
  [BorelSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]
  (μ : Measure G) [μ.IsHaarMeasure] [μ.Regular]

/-- The image of a set under a topological group automorphism scales any regular left Haar measure
by `mulEquivHaarChar φ`. -/
@[to_additive /-- The image of a set under a topological additive group automorphism scales any
regular left additive Haar measure by `addEquivAddHaarChar φ`. -/]
theorem measure_image_mulEquiv (φ : G ≃ₜ* G) (E : Set G) :
    μ (φ '' E) = mulEquivHaarChar φ • μ E := by
  have h := mulEquivHaarChar_smul_preimage μ (X := φ '' E) φ
  rw [Set.preimage_image_eq E φ.injective] at h
  exact h.symm

/-- The preimage of a set under a topological group automorphism scales any regular left Haar
measure by `(mulEquivHaarChar φ)⁻¹`. -/
@[to_additive /-- The preimage of a set under a topological additive group automorphism scales any
regular left additive Haar measure by `(addEquivAddHaarChar φ)⁻¹`. -/]
theorem measure_preimage_mulEquiv (φ : G ≃ₜ* G) (E : Set G) :
    μ (φ ⁻¹' E) = (mulEquivHaarChar φ)⁻¹ • μ E := by
  have hpos : mulEquivHaarChar φ ≠ 0 := (mulEquivHaarChar_pos φ).ne'
  rw [← mulEquivHaarChar_smul_preimage μ (X := E) φ, smul_smul, inv_mul_cancel₀ hpos, one_smul]

/-- The preimage of a set under a topological group automorphism scales any regular left Haar
measure by `mulEquivHaarChar φ.symm`. -/
@[to_additive /-- The preimage of a set under a topological additive group automorphism scales any
regular left additive Haar measure by `addEquivAddHaarChar φ.symm`. -/]
theorem measure_preimage_mulEquiv_symm (φ : G ≃ₜ* G) (E : Set G) :
    μ (φ ⁻¹' E) = mulEquivHaarChar φ.symm • μ E := by
  rw [mulEquivHaarChar_symm, measure_preimage_mulEquiv]

/-- The pushforward of a regular left Haar measure by a topological group automorphism equals
`(mulEquivHaarChar φ)⁻¹ • μ`. -/
@[to_additive /-- The pushforward of a regular left additive Haar measure by a topological additive
group automorphism equals `(addEquivAddHaarChar φ)⁻¹ • μ`. -/]
theorem map_mulEquiv_eq_smul (φ : G ≃ₜ* G) :
    μ.map φ = (mulEquivHaarChar φ)⁻¹ • μ := by
  have hpos : mulEquivHaarChar φ ≠ 0 := (mulEquivHaarChar_pos φ).ne'
  have h := congrArg ((mulEquivHaarChar φ)⁻¹ • ·) (mulEquivHaarChar_smul_map μ φ)
  simpa [smul_smul, inv_mul_cancel₀ hpos] using h

/-- Change of variables in the lower Lebesgue integral under a topological group automorphism. -/
@[to_additive /-- Change of variables in the lower Lebesgue integral under a topological additive
group automorphism. -/]
theorem lintegral_comp_mulEquiv (φ : G ≃ₜ* G) (f : G → ℝ≥0∞) :
    ∫⁻ x, f (φ x) ∂μ = (mulEquivHaarChar φ)⁻¹ * ∫⁻ x, f x ∂μ := by
  have h := lintegral_map_equiv (μ := μ) f φ.toHomeomorph.toMeasurableEquiv
  change ∫⁻ x, f x ∂μ.map φ = ∫⁻ x, f (φ x) ∂μ at h
  rw [← h, map_mulEquiv_eq_smul μ φ, lintegral_smul_measure, ENNReal.smul_def, smul_eq_mul]

/-- Change of variables for the $L^1$ seminorm under a topological group automorphism. -/
@[to_additive /-- Change of variables for the $L^1$ seminorm under a topological additive group
automorphism. -/]
theorem eLpNorm_one_comp_mulEquiv {E : Type*} [NormedAddCommGroup E] (φ : G ≃ₜ* G) (f : G → E) :
    eLpNorm (fun x ↦ f (φ x)) 1 μ = (mulEquivHaarChar φ)⁻¹ * eLpNorm f 1 μ := by
  have h := φ.toHomeomorph.toMeasurableEquiv.measurableEmbedding.eLpNorm_map_measure
    (μ := μ) (g := f) (p := 1)
  change eLpNorm f 1 (μ.map φ) = eLpNorm (fun x ↦ f (φ x)) 1 μ at h
  rw [← h, map_mulEquiv_eq_smul μ φ, ENNReal.smul_def, eLpNorm_one_smul_measure]

/-- Invariance of the $L^\infty$ seminorm under a topological group automorphism. -/
@[to_additive /-- Invariance of the $L^\infty$ seminorm under a topological additive group
automorphism. -/]
theorem eLpNorm_top_comp_mulEquiv {E : Type*} [NormedAddCommGroup E] (φ : G ≃ₜ* G) (f : G → E) :
    eLpNorm (fun x ↦ f (φ x)) ∞ μ = eLpNorm f ∞ μ := by
  have h := φ.toHomeomorph.toMeasurableEquiv.measurableEmbedding.eLpNorm_map_measure
    (μ := μ) (g := f) (p := ∞)
  change eLpNorm f ∞ (μ.map φ) = eLpNorm (fun x ↦ f (φ x)) ∞ μ at h
  have hpos : (mulEquivHaarChar φ)⁻¹ ≠ 0 := inv_ne_zero (mulEquivHaarChar_pos φ).ne'
  rw [← h, map_mulEquiv_eq_smul μ φ, eLpNorm_smul_measure_of_ne_zero' hpos]
  simp

/-- Precomposition with a topological group automorphism preserves Bochner integrability against
any regular left Haar measure. -/
@[to_additive /-- Precomposition with a topological additive group automorphism preserves Bochner
integrability against any regular left additive Haar measure. -/]
theorem integrable_comp_mulEquiv_iff {E : Type*} [NormedAddCommGroup E]
    (φ : G ≃ₜ* G) (f : G → E) :
    Integrable (fun x ↦ f (φ x)) μ ↔ Integrable f μ := by
  have hmem := φ.toHomeomorph.toMeasurableEquiv.memLp_map_measure_iff (μ := μ) (g := f) (p := 1)
  change MemLp f 1 (μ.map φ) ↔ MemLp (fun x ↦ f (φ x)) 1 μ at hmem
  rw [← memLp_one_iff_integrable, ← memLp_one_iff_integrable, ← hmem, map_mulEquiv_eq_smul μ φ]
  constructor
  · intro hf
    have hsmul := hf.smul_measure (c := (mulEquivHaarChar φ : ℝ≥0∞)) ENNReal.coe_ne_top
    have hcancel : (mulEquivHaarChar φ : ℝ≥0∞) • ((mulEquivHaarChar φ)⁻¹ • μ) = μ := by
      rw [ENNReal.smul_def, smul_smul, ← ENNReal.coe_mul,
        mul_inv_cancel₀ (mulEquivHaarChar_pos φ).ne', ENNReal.coe_one, one_smul]
    rwa [hcancel] at hsmul
  · intro hf
    rw [ENNReal.smul_def]
    exact hf.smul_measure ENNReal.coe_ne_top

/-- Change of variables in the Bochner integral under a topological group automorphism for
functions valued in any real normed space. -/
@[to_additive /-- Change of variables in the Bochner integral under a topological additive group
automorphism for functions valued in any real normed space. -/]
theorem integral_comp_mulEquiv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (φ : G ≃ₜ* G) (f : G → E) :
    ∫ x, f (φ x) ∂μ = (mulEquivHaarChar φ : ℝ)⁻¹ • ∫ x, f x ∂μ := by
  have h := integral_map_equiv (μ := μ) φ.toHomeomorph.toMeasurableEquiv f
  change ∫ x, f x ∂μ.map φ = ∫ x, f (φ x) ∂μ at h
  rw [← h, map_mulEquiv_eq_smul μ φ, integral_smul_nnreal_measure, NNReal.smul_def, NNReal.coe_inv]

end AutomorphismCalculus

section RealLine

/-- Every continuous additive automorphism of `ℝ` is multiplication by the nonzero constant
`A 1`. -/
theorem continuousAddEquiv_real_eq_smul (A : ℝ ≃ₜ+ ℝ) :
    A 1 ≠ 0 ∧ ∀ x : ℝ, A x = A 1 * x := by
  have hlin : ∀ x : ℝ, A x = A 1 * x := fun x ↦ by
    have h := map_real_smul A A.continuous x 1
    simpa [smul_eq_mul, mul_comm] using h
  refine ⟨fun h0 ↦ ?_, hlin⟩
  have h1 : A 1 = A 0 := by rw [h0, map_zero]
  exact one_ne_zero (A.injective h1)

/-- The additive Haar character of a continuous additive automorphism `A : ℝ ≃ₜ+ ℝ` equals
`‖A 1‖₊`. -/
theorem addEquivAddHaarChar_continuousAddEquiv_real (A : ℝ ≃ₜ+ ℝ) :
    addEquivAddHaarChar A = ‖A 1‖₊ := by
  obtain ⟨_, hA⟩ := continuousAddEquiv_real_eq_smul A
  have himg : (volume : Measure ℝ) (A '' Set.Ioo (0 : ℝ) 1) =
      ENNReal.ofReal |A 1| * volume (Set.Ioo (0 : ℝ) 1) := by
    have hset : A '' Set.Ioo (0 : ℝ) 1 = (A 1) • Set.Ioo (0 : ℝ) 1 := by
      ext y
      simp only [Set.mem_image, Set.mem_smul_set, smul_eq_mul]
      exact exists_congr fun x ↦ and_congr_right fun _ ↦ by rw [hA x]
    rw [hset, Measure.addHaar_smul, Module.finrank_self, pow_one]
  have hmeas := measure_image_addEquiv (volume : Measure ℝ) A (Set.Ioo (0 : ℝ) 1)
  rw [himg, Real.volume_Ioo, sub_zero, ENNReal.ofReal_one, mul_one, ENNReal.smul_def,
    smul_eq_mul, mul_one] at hmeas
  apply NNReal.coe_injective
  have hcoe : ((addEquivAddHaarChar A : ℝ≥0) : ℝ≥0∞) = ENNReal.ofReal |A 1| := hmeas.symm
  rw [← ENNReal.ofReal_coe_nnreal] at hcoe
  have hreal := (ENNReal.ofReal_eq_ofReal_iff (NNReal.coe_nonneg _) (abs_nonneg _)).mp hcoe
  rw [hreal, coe_nnNorm, Real.norm_eq_abs]

/-- Every continuous additive automorphism `A : ℝ ≃ₜ+ ℝ` scales Euclidean distance by
`addEquivAddHaarChar A`. -/
theorem dist_continuousAddEquiv_real (A : ℝ ≃ₜ+ ℝ) (x y : ℝ) :
    dist (A x) (A y) = (addEquivAddHaarChar A : ℝ) * dist x y := by
  obtain ⟨_, hA⟩ := continuousAddEquiv_real_eq_smul A
  rw [addEquivAddHaarChar_continuousAddEquiv_real, Real.dist_eq, Real.dist_eq, hA x, hA y,
    ← mul_sub, abs_mul]
  simp [Real.norm_eq_abs]

end RealLine

/-! ### Section 2: Struble's Symmetric-Difference Metric -/

section StrubleBasic

variable {G : Type*} [Group G] [MeasurableSpace G]

/-- Struble's left-invariant symmetric-difference distance associated with a measure `ν` and a
sequence of subsets `V : ℕ → Set G`, defined by
`d(x, y) = ⨆ n : ℕ, ν.real (symmDiff (x • V n) (y • V n))`. -/
@[to_additive addStrubleDist /-- Struble's translation-invariant symmetric-difference distance
associated with a measure `ν` and a sequence of subsets `V : ℕ → Set G`, defined by
`d(x, y) = ⨆ n : ℕ, ν.real (symmDiff (x +ᵥ V n) (y +ᵥ V n))`. -/]
noncomputable def strubleDist (ν : Measure G) (V : ℕ → Set G) (x y : G) : ℝ :=
  ⨆ n : ℕ, ν.real (symmDiff (x • V n) (y • V n))

/-- Definitional unfolding of `strubleDist`. -/
@[to_additive addStrubleDist_def /-- Definitional unfolding of `addStrubleDist`. -/]
theorem strubleDist_def (ν : Measure G) (V : ℕ → Set G) (x y : G) :
    strubleDist ν V x y = ⨆ n : ℕ, ν.real (symmDiff (x • V n) (y • V n)) :=
  rfl

/-- `strubleDist` is always nonnegative. -/
@[to_additive addStrubleDist_nonneg /-- `addStrubleDist` is always nonnegative. -/]
theorem strubleDist_nonneg (ν : Measure G) (V : ℕ → Set G) (x y : G) :
    0 ≤ strubleDist ν V x y :=
  Real.iSup_nonneg fun _ ↦ measureReal_nonneg

/-- `strubleDist` vanishes on the diagonal. -/
@[to_additive (attr := simp, grind =) addStrubleDist_self /-- `addStrubleDist` vanishes on the
diagonal. -/]
theorem strubleDist_self (ν : Measure G) (V : ℕ → Set G) (x : G) :
    strubleDist ν V x x = 0 := by
  simp [strubleDist_def]

/-- `strubleDist` is symmetric. -/
@[to_additive addStrubleDist_comm /-- `addStrubleDist` is symmetric. -/]
theorem strubleDist_comm (ν : Measure G) (V : ℕ → Set G) (x y : G) :
    strubleDist ν V x y = strubleDist ν V y x := by
  simp only [strubleDist_def, symmDiff_comm]

section LeftInvariant

variable [MeasurableMul G]

/-- Left-invariant measures preserve the measure of left-translated sets `g • s`. -/
@[to_additive /-- Left-invariant measures preserve the measure of left-translated sets
`g +ᵥ s`. -/]
private theorem measure_smul_of_isMulLeftInvariant (ν : Measure G) [ν.IsMulLeftInvariant]
    (g : G) (s : Set G) : ν (g • s) = ν s := by
  have hset : g • s = (g⁻¹ * ·) ⁻¹' s := by
    ext z
    simp only [Set.mem_smul_set, smul_eq_mul, Set.mem_preimage]
    exact ⟨by rintro ⟨w, hw, rfl⟩; simpa using hw, fun hz ↦ ⟨g⁻¹ * z, hz, by simp⟩⟩
  rw [hset, measure_preimage_mul]

/-- Left-invariant measures preserve the real measure of left-translated sets `g • s`. -/
@[to_additive /-- Left-invariant measures preserve the real measure of left-translated sets
`g +ᵥ s`. -/]
private theorem measureReal_smul_of_isMulLeftInvariant (ν : Measure G) [ν.IsMulLeftInvariant]
    (g : G) (s : Set G) : ν.real (g • s) = ν.real s := by
  rw [measureReal_def, measureReal_def, measure_smul_of_isMulLeftInvariant]

/-- Upper bound for a single Struble symmetric-difference term under a left-invariant measure. -/
@[to_additive /-- Upper bound for a single additive Struble symmetric-difference term under a
left-invariant measure. -/]
private theorem measureReal_symmDiff_smul_le (ν : Measure G) [ν.IsMulLeftInvariant]
    {s : Set G} (hfin : ν s ≠ ⊤) {M : ℝ} (hM : ν.real s ≤ M) (x y : G) :
    ν.real (symmDiff (x • s) (y • s)) ≤ 2 * M := by
  have hfin_x : ν (x • s) ≠ ⊤ := by rwa [measure_smul_of_isMulLeftInvariant]
  have hfin_y : ν (y • s) ≠ ⊤ := by rwa [measure_smul_of_isMulLeftInvariant]
  calc
    ν.real (symmDiff (x • s) (y • s))
      ≤ ν.real (x • s ∪ y • s) :=
        measureReal_mono symmDiff_subset_union (measure_union_ne_top hfin_x hfin_y)
    _ ≤ ν.real (x • s) + ν.real (y • s) := measureReal_union_le _ _
    _ = ν.real s + ν.real s := by
      rw [measureReal_smul_of_isMulLeftInvariant, measureReal_smul_of_isMulLeftInvariant]
    _ ≤ M + M := add_le_add hM hM
    _ = 2 * M := (two_mul M).symm

/-- Left-invariance of `strubleDist` for any left-invariant measure `ν`. -/
@[to_additive addStrubleDist_add_left /-- Translation-invariance of `addStrubleDist` for any
left-invariant measure `ν`. -/]
theorem strubleDist_mul_left (ν : Measure G) [ν.IsMulLeftInvariant] (V : ℕ → Set G) (g x y : G) :
    strubleDist ν V (g * x) (g * y) = strubleDist ν V x y := by
  simp only [strubleDist_def]
  congr 1
  ext n
  have hset : symmDiff ((g * x) • V n) ((g * y) • V n) =
      g • symmDiff (x • V n) (y • V n) := by
    rw [mul_smul, mul_smul, smul_set_symmDiff]
  rw [hset, measureReal_smul_of_isMulLeftInvariant]

/-- Uniform upper bound on `strubleDist` in terms of a uniform bound on `ν.real (V n)`. -/
@[to_additive addStrubleDist_le_two_mul_max /-- Uniform upper bound on `addStrubleDist` in terms
of a uniform bound on `ν.real (V n)`. -/]
theorem strubleDist_le_two_mul_max (ν : Measure G) [ν.IsMulLeftInvariant] (V : ℕ → Set G)
    (hfin : ∀ n, ν (V n) ≠ ⊤) {M : ℝ} (hM : ∀ n, ν.real (V n) ≤ M) (x y : G) :
    strubleDist ν V x y ≤ 2 * M := by
  rw [strubleDist_def]
  exact ciSup_le fun n ↦ measureReal_symmDiff_smul_le ν (hfin n) (hM n) x y

/-- Uniform upper bound for the Struble symmetric-difference terms implies `BddAbove`. -/
@[to_additive bddAbove_addStrubleDist_terms /-- Uniform upper bound for additive Struble
symmetric-difference terms implies `BddAbove`. -/]
private theorem bddAbove_strubleDist_terms (ν : Measure G) [ν.IsMulLeftInvariant] (V : ℕ → Set G)
    (hfin : ∀ n, ν (V n) ≠ ⊤) {M : ℝ} (hM : ∀ n, ν.real (V n) ≤ M) (x y : G) :
    BddAbove (range fun n ↦ ν.real (symmDiff (x • V n) (y • V n))) := by
  refine ⟨2 * M, ?_⟩
  rintro _ ⟨n, rfl⟩
  exact measureReal_symmDiff_smul_le ν (hfin n) (hM n) x y

/-- Triangle inequality for `strubleDist` when the sets `V n` have uniformly bounded finite
measure. -/
@[to_additive addStrubleDist_triangle /-- Triangle inequality for `addStrubleDist` when the sets
`V n` have uniformly bounded finite measure. -/]
theorem strubleDist_triangle (ν : Measure G) [ν.IsMulLeftInvariant] (V : ℕ → Set G)
    (hfin : ∀ n, ν (V n) ≠ ⊤) (hbdd : ∃ M, ∀ n, ν.real (V n) ≤ M) (x y z : G) :
    strubleDist ν V x z ≤ strubleDist ν V x y + strubleDist ν V y z := by
  obtain ⟨M, hM⟩ := hbdd
  have hbdd_xy := bddAbove_strubleDist_terms ν V hfin hM x y
  have hbdd_yz := bddAbove_strubleDist_terms ν V hfin hM y z
  rw [strubleDist_def, strubleDist_def, strubleDist_def]
  refine ciSup_le fun n ↦ ?_
  have hfin_x : ν (x • V n) ≠ ⊤ := by rw [measure_smul_of_isMulLeftInvariant]; exact hfin n
  have hfin_y : ν (y • V n) ≠ ⊤ := by rw [measure_smul_of_isMulLeftInvariant]; exact hfin n
  exact (measureReal_symmDiff_le (z • V n) hfin_x hfin_y).trans
    (add_le_add (le_ciSup hbdd_xy n) (le_ciSup hbdd_yz n))

end LeftInvariant

end StrubleBasic

section StrubleTopological

variable {G : Type*} [Group G] [TopologicalSpace G] [MeasurableSpace G]
  [BorelSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]

/-- **Automorphism transformation law for Struble's metric**: applying a topological group
automorphism `A : G ≃ₜ* G` rescales `strubleDist ν V` by `mulEquivHaarChar A` while pulling the
reference sequence `V` back by `A`. -/
@[to_additive addStrubleDist_addEquiv /-- **Automorphism transformation law for additive Struble
metrics**: applying a topological additive group automorphism `A : G ≃ₜ+ G` rescales
`addStrubleDist ν V` by `addEquivAddHaarChar A` while pulling the reference sequence `V` back by
`A`. -/]
theorem strubleDist_mulEquiv (ν : Measure G) [ν.IsHaarMeasure] [ν.Regular]
    (V : ℕ → Set G) (A : G ≃ₜ* G) (x y : G) :
    strubleDist ν V (A x) (A y) =
      (mulEquivHaarChar A : ℝ) * strubleDist ν (fun n ↦ A ⁻¹' V n) x y := by
  rw [strubleDist_def, strubleDist_def, Real.mul_iSup_of_nonneg (NNReal.coe_nonneg _)]
  congr 1; ext n
  have hsmul (g : G) : A '' (g • (A ⁻¹' V n)) = A g • V n := by
    ext z
    simp only [Set.mem_image, Set.mem_smul_set, smul_eq_mul, Set.mem_preimage]
    exact ⟨by rintro ⟨_, ⟨w, hw, rfl⟩, rfl⟩; exact ⟨A w, hw, (map_mul A g w).symm⟩,
      by rintro ⟨u, hu, rfl⟩; exact ⟨g * A.symm u, ⟨A.symm u, by simpa using hu, rfl⟩,
        by simp [map_mul]⟩⟩
  have hset : symmDiff (A x • V n) (A y • V n) =
      A '' symmDiff (x • (A ⁻¹' V n)) (y • (A ⁻¹' V n)) := by
    rw [Set.image_symmDiff A.injective, hsmul x, hsmul y]
  rw [hset, measureReal_def, measure_image_mulEquiv ν A, ENNReal.smul_def, smul_eq_mul,
    ENNReal.toReal_mul, ENNReal.coe_toReal, measureReal_def]

omit [LocallyCompactSpace G] in
/-- Separability (definiteness) of `strubleDist`: on a T2 topological group, if `V` is a
neighborhood basis of `1` consisting of open sets of finite Haar measure with uniformly bounded
real measure, then `strubleDist ν V x y = 0 ↔ x = y`. -/
@[to_additive addStrubleDist_eq_zero_iff /-- Separability (definiteness) of `addStrubleDist`: on a
T2 topological additive group, if `V` is a neighborhood basis of `0` consisting of open sets of
finite Haar measure with uniformly bounded real measure, then
`addStrubleDist ν V x y = 0 ↔ x = y`. -/]
theorem strubleDist_eq_zero_iff [T2Space G] (ν : Measure G) [ν.IsHaarMeasure]
    {V : ℕ → Set G} (hV_basis : (𝓝 (1 : G)).HasBasis (fun _ : ℕ ↦ True) V)
    (hV_open : ∀ n, IsOpen (V n)) (hV_fin : ∀ n, ν (V n) ≠ ⊤)
    (hbdd : ∃ M, ∀ n, ν.real (V n) ≤ M) (x y : G) :
    strubleDist ν V x y = 0 ↔ x = y := by
  refine ⟨fun h0 ↦ ?_, fun h ↦ h ▸ strubleDist_self ν V x⟩
  by_contra hne
  obtain ⟨U₁, U₂, hU₁, hU₂, hxU₁, hyU₂, hdisj⟩ := t2_separation hne
  have hx_nhds : (x • ·) ⁻¹' U₁ ∈ 𝓝 (1 : G) := by
    simpa using (continuous_const_mul x).continuousAt.preimage_mem_nhds
      (by simpa using hU₁.mem_nhds hxU₁)
  have hy_nhds : (y • ·) ⁻¹' U₂ ∈ 𝓝 (1 : G) := by
    simpa using (continuous_const_mul y).continuousAt.preimage_mem_nhds
      (by simpa using hU₂.mem_nhds hyU₂)
  obtain ⟨k, -, hk⟩ := hV_basis.mem_iff.mp (Filter.inter_mem hx_nhds hy_nhds)
  have hdisj_k : Disjoint (x • V k) (y • V k) :=
    Set.disjoint_left.2 fun _ ⟨a, ha, hza⟩ ⟨b, hb, hzb⟩ ↦ by
      have ha' : x • a ∈ U₁ := (hk ha).1
      have hb' : y • b ∈ U₂ := (hk hb).2
      dsimp only at hza hzb
      rw [hza, ← hzb] at ha'
      exact Set.disjoint_left.1 hdisj ha' hb'
  have hsub : x • V k ⊆ symmDiff (x • V k) (y • V k) :=
    (Set.subset_sdiff.2 ⟨Subset.rfl, hdisj_k⟩).trans subset_union_left
  have hpos_Vk : 0 < ν (x • V k) := by
    rw [measure_smul_of_isMulLeftInvariant]
    exact (hV_open k).measure_pos ν ⟨1, mem_of_mem_nhds (hV_basis.mem_of_mem trivial)⟩
  have hfin_sd : ν (symmDiff (x • V k) (y • V k)) ≠ ⊤ :=
    measure_symmDiff_ne_top (by rw [measure_smul_of_isMulLeftInvariant]; exact hV_fin k)
      (by rw [measure_smul_of_isMulLeftInvariant]; exact hV_fin k)
  have hpos_real : 0 < ν.real (symmDiff (x • V k) (y • V k)) := by
    rw [measureReal_def]
    exact ENNReal.toReal_pos (lt_of_lt_of_le hpos_Vk (measure_mono hsub)).ne' hfin_sd
  obtain ⟨M, hM⟩ := hbdd
  have hle : ν.real (symmDiff (x • V k) (y • V k)) ≤ strubleDist ν V x y :=
    le_ciSup (bddAbove_strubleDist_terms ν V hV_fin hM x y) k
  linarith

/-- **Topological compatibility of Struble's metric**: if `V : ℕ → Set G` is an antitone basis of
open neighborhoods of `1` with `ν (V 0) < ⊤`, then the open `strubleDist ν V`-balls around any
`x : G` form a neighborhood basis of `𝓝 x`. -/
@[to_additive hasBasis_addStrubleDist_of_hasAntitoneBasis /-- **Topological compatibility of
additive Struble metrics**: if `V : ℕ → Set G` is an antitone basis of open neighborhoods of `0`
with `ν (V 0) < ⊤`, then the open `addStrubleDist ν V`-balls around any `x : G` form a neighborhood
basis of `𝓝 x`. -/]
theorem hasBasis_strubleDist_of_hasAntitoneBasis [T2Space G]
    (ν : Measure G) [ν.IsHaarMeasure] [ν.Regular]
    {V : ℕ → Set G} (hV_anti : (𝓝 (1 : G)).HasAntitoneBasis V)
    (hV_open : ∀ n, IsOpen (V n)) (hV0 : ν (V 0) < ⊤) (x : G) :
    (𝓝 x).HasBasis (0 < ·) (fun r ↦ {y | strubleDist ν V x y < r}) := by
  have hV_fin : ∀ n, ν (V n) ≠ ⊤ := fun n ↦
    ((measure_mono (hV_anti.antitone (Nat.zero_le n))).trans_lt hV0).ne
  have hV_real_le : ∀ n, ν.real (V n) ≤ ν.real (V 0) := fun n ↦
    measureReal_mono (hV_anti.antitone (Nat.zero_le n)) hV0.ne
  have hleft_nhds : ∀ {S : Set G}, S ∈ 𝓝 (1 : G) → (fun y : G ↦ x⁻¹ * y) ⁻¹' S ∈ 𝓝 x :=
    fun hS ↦ (continuous_const_mul x⁻¹).continuousAt.preimage_mem_nhds (by rwa [inv_mul_cancel])
  have htendsto_single : ∀ n : ℕ,
      Tendsto (fun g : G ↦ ν.real (symmDiff (V n) (g • V n))) (𝓝 (1 : G)) (𝓝 0) := by
    intro n
    let F : G → C(G, G) := fun g ↦ ⟨fun z ↦ g⁻¹ * z, continuous_const_mul g⁻¹⟩
    have hF_cont : Continuous F :=
      ContinuousMap.continuous_of_continuous_uncurry F ((continuous_fst.inv).mul continuous_snd)
    have hF_mp : ∀ g : G, MeasurePreserving (F g) ν ν := fun g ↦ measurePreserving_mul_left ν g⁻¹
    have hlim := tendsto_measure_symmDiff_preimage_nhds_zero (f := F) (g := F 1) (μ := ν) (ν := ν)
      (s := V n) (hF_cont.tendsto 1) (.of_forall hF_mp) (hF_mp 1)
      (hV_open n).measurableSet.nullMeasurableSet (hV_fin n)
    have hlim_real : Tendsto (fun g : G ↦ (ν ((F g ⁻¹' V n) ∆ (F 1 ⁻¹' V n))).toReal)
        (𝓝 (1 : G)) (𝓝 0) := by
      simpa [Function.comp_def] using
        (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp hlim
    refine hlim_real.congr fun g ↦ ?_
    have hpre1 : F 1 ⁻¹' V n = V n := by ext z; simp [F]
    have hpreg : F g ⁻¹' V n = g • V n := by
      ext z; simp only [F, ContinuousMap.coe_mk, Set.mem_preimage, Set.mem_smul_set, smul_eq_mul]
      exact ⟨fun hz ↦ ⟨g⁻¹ * z, hz, by simp⟩, by rintro ⟨w, hw, rfl⟩; simpa using hw⟩
    rw [hpre1, hpreg, symmDiff_comm, measureReal_def]
  have hball_mem : ∀ r : ℝ, 0 < r → {y | strubleDist ν V x y < r} ∈ 𝓝 x := by
    intro r hr
    by_cases hiso : ({1} : Set G) ∈ 𝓝 (1 : G)
    · refine Filter.mem_of_superset (hleft_nhds hiso) fun y hy ↦ ?_
      have hyx : y = x := by
        simp only [Set.mem_preimage, Set.mem_singleton_iff] at hy
        calc y = x * (x⁻¹ * y) := (mul_inv_cancel_left x y).symm
          _ = x := by rw [hy, mul_one]
      simpa [hyx, strubleDist_self] using hr
    · have _ : (𝓝[≠] (1 : G)).NeBot := nhdsWithin_neBot.mpr fun s hs ↦ by
        by_contra h; rw [Set.not_nonempty_iff_eq_empty] at h
        exact hiso (Filter.mem_of_superset hs fun z hz ↦ by
          by_contra hz1; exact Set.notMem_empty z (h ▸ ⟨hz, hz1⟩))
      have hiInter : (⋂ n : ℕ, V n) = {1} := by
        ext z; simp only [Set.mem_iInter, Set.mem_singleton_iff]
        refine ⟨fun hz ↦ by_contra fun hz1 ↦ ?_, fun h _ ↦ h ▸ mem_of_mem_nhds
          (hV_anti.mem_of_mem trivial)⟩
        obtain ⟨n, hn⟩ := hV_anti.mem_iff.mp
          (isClosed_singleton.isOpen_compl.mem_nhds (by simpa using Ne.symm hz1))
        exact (hn (hz n)) rfl
      have htendsto_Vn : Tendsto (fun n : ℕ ↦ ν (V n)) atTop (𝓝 0) := by
        rw [← measure_singleton (μ := ν) (1 : G), ← hiInter]
        exact tendsto_measure_iInter_atTop (fun n ↦ (hV_open n).measurableSet.nullMeasurableSet)
          hV_anti.antitone ⟨0, hV0.ne⟩
      have htendsto_Vn_real : Tendsto (fun n : ℕ ↦ ν.real (V n)) atTop (𝓝 0) := by
        simpa [Function.comp_def, measureReal_def] using
          (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp htendsto_Vn
      obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp
        ((tendsto_order.mp htendsto_Vn_real).2 (r / 4) (by linarith))
      have hW_mem : (⋂ n ∈ Finset.range N₀, {g : G | ν.real (symmDiff (V n) (g • V n)) ≤ r / 2}) ∈
          𝓝 (1 : G) :=
        (Filter.biInter_finset_mem (Finset.range N₀)).mpr fun n _ ↦
          ((tendsto_order.mp (htendsto_single n)).2 (r / 2) (by linarith)).mono fun _ h ↦ h.le
      refine Filter.mem_of_superset (hleft_nhds hW_mem) fun y hy ↦ ?_
      change strubleDist ν V x y < r
      have hle : strubleDist ν V x y ≤ r / 2 := by
        rw [← strubleDist_mul_left ν V x⁻¹ x y, inv_mul_cancel, strubleDist_def]
        refine ciSup_le fun n ↦ ?_
        rw [one_smul]
        by_cases hn : n < N₀
        · exact Set.mem_iInter₂.mp hy n (Finset.mem_range.mpr hn)
        · have hbound := measureReal_symmDiff_smul_le ν (hV_fin n)
            (hN₀ n (Nat.le_of_not_lt hn)).le 1 (x⁻¹ * y)
          simpa [one_smul] using hbound.trans (by linarith)
      linarith
  refine ⟨fun U ↦ ⟨fun hU ↦ ?_, fun ⟨r, hr, hrU⟩ ↦ Filter.mem_of_superset (hball_mem r hr) hrU⟩⟩
  have h1U : (x • ·) ⁻¹' U ∈ 𝓝 (1 : G) := by
    simpa using (continuous_const_mul x).continuousAt.preimage_mem_nhds (by simpa using hU)
  obtain ⟨W, hW_open, h1W, hWW⟩ := exists_open_nhds_one_mul_subset h1U
  have hW_nhds : W ∈ 𝓝 (1 : G) := hW_open.mem_nhds h1W
  obtain ⟨n, hn⟩ := hV_anti.mem_iff.mp (Filter.inter_mem hW_nhds
    (by simpa using continuous_inv.continuousAt.preimage_mem_nhds (by simpa using hW_nhds)))
  have hpos_Vn : 0 < ν.real (V n) := by
    rw [measureReal_def]
    exact ENNReal.toReal_pos
      ((hV_open n).measure_pos ν ⟨1, mem_of_mem_nhds (hV_anti.mem_of_mem trivial)⟩).ne' (hV_fin n)
  refine ⟨2 * ν.real (V n), by linarith, fun y hy ↦ by_contra fun hyU ↦ ?_⟩
  have hdisj : Disjoint (V n) ((x⁻¹ * y) • V n) := Set.disjoint_left.2 fun z hz1 ⟨w, hw, hEq⟩ ↦ by
    dsimp only at hEq
    have hzw : x⁻¹ * y = z * w⁻¹ := by rw [← hEq, smul_eq_mul, mul_inv_cancel_right]
    have hmem : x⁻¹ * y ∈ (x • ·) ⁻¹' U :=
      hWW (hzw ▸ Set.mul_mem_mul (hn hz1).1 (by simpa using (hn hw).2))
    simp only [Set.mem_preimage, smul_eq_mul, mul_inv_cancel_left] at hmem
    exact hyU hmem
  have hsd_eq : ν.real (symmDiff (V n) ((x⁻¹ * y) • V n)) = 2 * ν.real (V n) := by
    have hfin_smul : ν ((x⁻¹ * y) • V n) ≠ ⊤ := by
      rw [measure_smul_of_isMulLeftInvariant]; exact hV_fin n
    rw [hdisj.symmDiff_eq_sup,
      measureReal_union hdisj ((hV_open n).smul (x⁻¹ * y)).measurableSet (hV_fin n) hfin_smul,
      measureReal_smul_of_isMulLeftInvariant, two_mul]
  have hle : 2 * ν.real (V n) ≤ strubleDist ν V x y := by
    rw [← hsd_eq, ← strubleDist_mul_left ν V x⁻¹ x y, inv_mul_cancel, strubleDist_def]
    simpa [one_smul] using
      le_ciSup (bddAbove_strubleDist_terms ν V hV_fin hV_real_le 1 (x⁻¹ * y)) n
  exact hy.not_ge hle

end StrubleTopological

section StrubleBasis

/-- Existence of a relatively compact antitone open neighborhood basis of `1` on a first-countable
locally compact Hausdorff topological group. -/
@[to_additive exists_addStrubleBasis /-- Existence of a relatively compact antitone open
neighborhood basis of `0` on a first-countable locally compact Hausdorff topological additive
group. -/]
theorem exists_strubleBasis (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [T2Space G] [FirstCountableTopology G] [LocallyCompactSpace G] :
    ∃ V : ℕ → Set G, (𝓝 (1 : G)).HasAntitoneBasis V ∧
      (∀ n, IsOpen (V n)) ∧ IsCompact (closure (V 0)) := by
  obtain ⟨K, hK_comp, hK_nhds⟩ := exists_compact_mem_nhds (1 : G)
  obtain ⟨u, hu_anti, -⟩ := IsTopologicalGroup.exists_antitone_basis_nhds_one G
  let V : ℕ → Set G := fun n ↦ interior (u n ∩ K)
  have hV_basis : (𝓝 (1 : G)).HasBasis (fun _ : ℕ ↦ True) V := by
    refine ⟨fun s ↦ ⟨fun hs ↦ ?_, fun ⟨n, _, hn⟩ ↦ ?_⟩⟩
    · obtain ⟨n, hn⟩ := hu_anti.mem_iff.mp hs
      exact ⟨n, trivial, interior_subset.trans (inter_subset_left.trans hn)⟩
    · exact Filter.mem_of_superset (interior_mem_nhds.mpr (Filter.inter_mem
        (hu_anti.mem_of_mem trivial) hK_nhds)) hn
  have hV_anti : Antitone V := fun m n hmn ↦
    interior_mono (Set.inter_subset_inter_left K (hu_anti.antitone hmn))
  refine ⟨V, ⟨hV_basis, hV_anti⟩, fun _ ↦ isOpen_interior, ?_⟩
  exact hK_comp.of_isClosed_subset isClosed_closure
    (closure_minimal (interior_subset.trans inter_subset_right) hK_comp.isClosed)

/-- Canonical antitone basis of relatively compact open neighborhoods of `1` on a first-countable
locally compact Hausdorff group. -/
@[to_additive addStrubleBasis /-- Canonical antitone basis of relatively compact open neighborhoods
of `0` on a first-countable locally compact Hausdorff additive group. -/]
noncomputable def strubleBasis (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [T2Space G] [FirstCountableTopology G] [LocallyCompactSpace G] :
    ℕ → Set G :=
  (exists_strubleBasis G).choose

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [T2Space G] [FirstCountableTopology G] [LocallyCompactSpace G]

/-- `strubleBasis G` is an antitone neighborhood basis of `1`. -/
@[to_additive hasAntitoneBasis_addStrubleBasis /-- `addStrubleBasis G` is an antitone neighborhood
basis of `0`. -/]
theorem hasAntitoneBasis_strubleBasis :
    (𝓝 (1 : G)).HasAntitoneBasis (strubleBasis G) :=
  (exists_strubleBasis G).choose_spec.1

/-- Every set in `strubleBasis G` is open. -/
@[to_additive isOpen_addStrubleBasis /-- Every set in `addStrubleBasis G` is open. -/]
theorem isOpen_strubleBasis (n : ℕ) :
    IsOpen (strubleBasis G n) :=
  (exists_strubleBasis G).choose_spec.2.1 n

/-- The closure of `strubleBasis G 0` is compact. -/
@[to_additive isCompact_closure_addStrubleBasis_zero /-- The closure of `addStrubleBasis G 0` is
compact. -/]
theorem isCompact_closure_strubleBasis_zero :
    IsCompact (closure (strubleBasis G 0)) :=
  (exists_strubleBasis G).choose_spec.2.2

/-- Every set in `strubleBasis G` has finite measure under any locally finite Borel measure. -/
@[to_additive measure_addStrubleBasis_ne_top /-- Every set in `addStrubleBasis G` has finite
measure under any locally finite Borel measure. -/]
theorem measure_strubleBasis_ne_top [MeasurableSpace G]
    (ν : Measure G) [IsFiniteMeasureOnCompacts ν] (n : ℕ) :
    ν (strubleBasis G n) ≠ ⊤ := by
  have hsub : strubleBasis G n ⊆ closure (strubleBasis G 0) :=
    (hasAntitoneBasis_strubleBasis (G := G).antitone (Nat.zero_le n)).trans subset_closure
  exact ((measure_mono hsub).trans_lt
    (isCompact_closure_strubleBasis_zero (G := G)).measure_lt_top).ne

/-- Every set in `strubleBasis G` has real measure bounded above by `ν.real (strubleBasis G 0)`. -/
@[to_additive measureReal_addStrubleBasis_le_zero /-- Every set in `addStrubleBasis G` has real
measure bounded above by `ν.real (addStrubleBasis G 0)`. -/]
theorem measureReal_strubleBasis_le_zero [MeasurableSpace G]
    (ν : Measure G) [IsFiniteMeasureOnCompacts ν] (n : ℕ) :
    ν.real (strubleBasis G n) ≤ ν.real (strubleBasis G 0) :=
  measureReal_mono (hasAntitoneBasis_strubleBasis (G := G).antitone (Nat.zero_le n))
    (measure_strubleBasis_ne_top ν 0)

/-- The open balls of `strubleDist ν (strubleBasis G)` generate the topology of `G`. -/
@[to_additive hasBasis_addStrubleDist_addStrubleBasis /-- The open balls of
`addStrubleDist ν (addStrubleBasis G)` generate the topology of `G`. -/]
theorem hasBasis_strubleDist_strubleBasis [MeasurableSpace G] [BorelSpace G]
    (ν : Measure G) [ν.IsHaarMeasure] [ν.Regular] (x : G) :
    (𝓝 x).HasBasis (0 < ·) (fun r ↦ {y | strubleDist ν (strubleBasis G) x y < r}) :=
  hasBasis_strubleDist_of_hasAntitoneBasis ν hasAntitoneBasis_strubleBasis
    isOpen_strubleBasis (measure_strubleBasis_ne_top ν 0).lt_top x

end StrubleBasis

/-! ### Section 3: Determinant Modulus Formula over Locally Compact Normed Fields -/

section GLAction

variable {K : Type*} [Ring K] [TopologicalSpace K] [IsTopologicalRing K] {n : ℕ}

/-- The topological additive automorphism of `Fin n → K` given by left multiplication by an
invertible matrix `A : GL (Fin n) K`. -/
def glMulVecContinuousAddEquiv (A : Matrix.GeneralLinearGroup (Fin n) K) :
    (Fin n → K) ≃ₜ+ (Fin n → K) where
  toFun v := A.val.mulVec v
  invFun v := A⁻¹.val.mulVec v
  left_inv v := by
    dsimp only
    rw [Matrix.mulVec_mulVec, ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.one_mulVec]
  right_inv v := by
    dsimp only
    rw [Matrix.mulVec_mulVec, ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.one_mulVec]
  map_add' v w := Matrix.mulVec_add A.val v w
  continuous_toFun := continuous_const.matrix_mulVec continuous_id
  continuous_invFun := continuous_const.matrix_mulVec continuous_id

@[simp, grind =]
theorem glMulVecContinuousAddEquiv_apply (A : Matrix.GeneralLinearGroup (Fin n) K)
    (v : Fin n → K) :
    glMulVecContinuousAddEquiv A v = A.val.mulVec v :=
  rfl

@[simp, grind =]
theorem glMulVecContinuousAddEquiv_symm_apply (A : Matrix.GeneralLinearGroup (Fin n) K)
    (v : Fin n → K) :
    (glMulVecContinuousAddEquiv A).symm v = A⁻¹.val.mulVec v :=
  rfl

@[simp, grind =]
theorem glMulVecContinuousAddEquiv_one :
    glMulVecContinuousAddEquiv (1 : Matrix.GeneralLinearGroup (Fin n) K) =
      ContinuousAddEquiv.refl (Fin n → K) := by
  ext v i
  simp

@[simp, grind =]
theorem glMulVecContinuousAddEquiv_mul (A B : Matrix.GeneralLinearGroup (Fin n) K) :
    glMulVecContinuousAddEquiv (A * B) =
      (glMulVecContinuousAddEquiv B).trans (glMulVecContinuousAddEquiv A) := by
  ext v i
  simp [Matrix.mulVec_mulVec]

end GLAction

section GLDeterminantModulus

variable {K : Type*} [NormedField K] [LocallyCompactSpace K]
  [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K]

/-- For a diagonal invertible matrix over `K`, `glMulVecContinuousAddEquiv` scales product Haar
measure by the product of `distribHaarChar K` of the diagonal entries. -/
private theorem addEquivAddHaarChar_glMulVec_diagonal {n : ℕ}
    (D : Fin n → K) (hD : Matrix.det (Matrix.diagonal D) ≠ 0) :
    addEquivAddHaarChar
      (glMulVecContinuousAddEquiv
        (Matrix.GeneralLinearGroup.mkOfDetNeZero (Matrix.diagonal D) hD)) =
      distribHaarChar K
        (Matrix.GeneralLinearGroup.det
          (Matrix.GeneralLinearGroup.mkOfDetNeZero (Matrix.diagonal D) hD)) := by
  have hDi : ∀ i : Fin n, D i ≠ 0 := by
    rw [Matrix.det_diagonal] at hD
    exact fun i ↦ Finset.prod_ne_zero_iff.mp hD i (Finset.mem_univ i)
  let u : Fin n → Kˣ := fun i ↦ Units.mk0 (D i) (hDi i)
  let μ : Measure K := Measure.addHaar
  have _ : SigmaFinite μ := inferInstance
  let μn : Measure (Fin n → K) := Measure.pi (fun _ : Fin n ↦ μ)
  have _ : μn.IsAddHaarMeasure := Measure.pi.isAddHaarMeasure _
  have _ : μn.Regular := inferInstance
  let A := Matrix.GeneralLinearGroup.mkOfDetNeZero (Matrix.diagonal D) hD
  let φ := glMulVecContinuousAddEquiv A
  have hdet_eq : Matrix.GeneralLinearGroup.det A = ∏ i : Fin n, u i := by
    ext
    simp [A, u, Matrix.det_diagonal]
  let K₀ : TopologicalSpace.PositiveCompacts K := Classical.arbitrary _
  have hK₀_pos : μ (K₀ : Set K) ≠ 0 :=
    (measure_pos_of_nonempty_interior μ K₀.interior_nonempty).ne'
  have hK₀_top : μ (K₀ : Set K) ≠ ⊤ := K₀.isCompact.measure_lt_top.ne
  let box : Set (Fin n → K) := Set.univ.pi fun _ ↦ (K₀ : Set K)
  have hbox_pos : μn box ≠ 0 := by
    rw [Measure.pi_pi]
    exact Finset.prod_ne_zero_iff.mpr fun i _ ↦ hK₀_pos
  have hbox_top : μn box ≠ ⊤ := by
    rw [Measure.pi_pi]
    exact ENNReal.prod_ne_top fun i _ ↦ hK₀_top
  have himg_box : φ '' box = Set.univ.pi fun i ↦ u i • (K₀ : Set K) := by
    ext v
    simp only [Set.mem_image, Set.mem_univ_pi, box, Set.mem_smul_set, Units.smul_def, smul_eq_mul,
      u, Units.val_mk0]
    constructor
    · rintro ⟨w, hw, rfl⟩ i
      exact ⟨w i, hw i, by simp [φ, A, Matrix.mulVec_diagonal]⟩
    · intro hv
      refine ⟨fun i ↦ (D i)⁻¹ * v i, fun i ↦ ?_, ?_⟩
      · obtain ⟨y, hy, hyEq⟩ := hv i
        dsimp only
        rw [← hyEq, inv_mul_cancel_left₀ (hDi i)]
        exact hy
      · ext i
        simp [φ, A, Matrix.mulVec_diagonal, mul_inv_cancel_left₀ (hDi i)]
  have hmeas_img : μn (φ '' box) = (∏ i : Fin n, (distribHaarChar K (u i) : ℝ≥0∞)) * μn box := by
    rw [himg_box, Measure.pi_pi, Measure.pi_pi, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i _ ↦ (distribHaarChar_mul μ (u i) (K₀ : Set K)).symm
  have hchar := measure_image_addEquiv μn φ box
  rw [hmeas_img, ENNReal.smul_def, smul_eq_mul] at hchar
  have heq : (addEquivAddHaarChar φ : ℝ≥0∞) = ∏ i : Fin n, (distribHaarChar K (u i) : ℝ≥0∞) :=
    (ENNReal.mul_left_inj hbox_pos hbox_top).mp hchar.symm
  rw [hdet_eq, map_prod]
  have hprod : ((∏ i : Fin n, distribHaarChar K (u i) : ℝ≥0) : ℝ≥0∞) =
      ∏ i : Fin n, (distribHaarChar K (u i) : ℝ≥0∞) := by
    change (ENNReal.ofNNRealHom : ℝ≥0 →* ℝ≥0∞) (∏ i : Fin n, distribHaarChar K (u i)) = _
    rw [map_prod]
    rfl
  exact ENNReal.coe_injective (heq.trans hprod.symm)

/-- Every elementary transvection on `Fin n → K` preserves the product Haar measure and therefore
has `addEquivAddHaarChar = 1`. -/
private theorem addEquivAddHaarChar_glMulVec_transvection {n : ℕ}
    (t : Matrix.TransvectionStruct (Fin n) K) :
    addEquivAddHaarChar
      (glMulVecContinuousAddEquiv
        (Matrix.GeneralLinearGroup.mkOfDetNeZero t.toMatrix (by simp))) = 1 := by
  let μ : Measure K := Measure.addHaar
  have _ : SigmaFinite μ := inferInstance
  let μn : Measure (Fin n → K) := Measure.pi (fun _ : Fin n ↦ μ)
  have _ : μn.IsAddHaarMeasure := Measure.pi.isAddHaarMeasure _
  have _ : μn.Regular := inferInstance
  let A := Matrix.GeneralLinearGroup.mkOfDetNeZero t.toMatrix (by simp)
  let φ := glMulVecContinuousAddEquiv A
  have hmp : μn.map φ = μn := by
    refine (Measure.pi_eq fun s hs ↦ ?_).symm
    have h2s : MeasurableSet (Set.univ.pi s) := MeasurableSet.univ_pi hs
    rw [← Measure.pi_pi]
    change (μn.map φ) (Set.univ.pi s) = μn (Set.univ.pi s)
    rw [← lintegral_indicator_one h2s, ← lintegral_indicator_one h2s]
    have hmap_ind : ∫⁻ a, Set.indicator (Set.univ.pi s) 1 a ∂μn.map φ =
        ∫⁻ a, Set.indicator (Set.univ.pi s) 1 (φ a) ∂μn :=
      lintegral_map (measurable_one.indicator h2s) φ.continuous.measurable
    rw [hmap_ind]
    refine lintegral_eq_of_lmarginal_eq (μ := fun _ : Fin n ↦ μ) {t.i}
      ((measurable_one.indicator h2s).comp φ.continuous.measurable)
      (measurable_one.indicator h2s) ?_
    simp_rw [lmarginal_singleton]
    ext x
    cases t with | mk ti tj thij tc =>
    have hupd : ∀ xi : K,
        φ (Function.update x ti xi) = Function.update x ti (xi + tc * x tj) := by
      intro xi
      ext k
      have hval : A.val = (1 : Matrix (Fin n) (Fin n) K) + Matrix.single ti tj tc := rfl
      rw [glMulVecContinuousAddEquiv_apply, hval, Matrix.add_mulVec, Pi.add_apply,
        Matrix.one_mulVec]
      simp only [Matrix.mulVec, dotProduct, Matrix.single, Matrix.of_apply, ite_mul, zero_mul]
      by_cases hk : k = ti
      · subst hk
        simp [Function.update, thij.symm]
      · simp [Function.update, hk, Ne.symm hk]
    refine (lintegral_congr fun xi ↦ ?_).trans
      (lintegral_add_right_eq_self (μ := μ)
        (fun xi ↦ Set.indicator (Set.univ.pi s) 1 (Function.update x ti xi)) (tc * x tj))
    exact congrArg (Set.indicator (Set.univ.pi s) 1) (hupd xi)
  have hsmul := addEquivAddHaarChar_smul_map μn φ
  rw [hmp] at hsmul
  let K₀ : TopologicalSpace.PositiveCompacts (Fin n → K) := Classical.arbitrary _
  have hK₀_pos : μn (K₀ : Set (Fin n → K)) ≠ 0 :=
    (measure_pos_of_nonempty_interior μn K₀.interior_nonempty).ne'
  have hK₀_top : μn (K₀ : Set (Fin n → K)) ≠ ⊤ := K₀.isCompact.measure_lt_top.ne
  have heval := congrArg (fun m : Measure (Fin n → K) ↦ m (K₀ : Set (Fin n → K))) hsmul
  simp only [smul_apply, ENNReal.smul_def, smul_eq_mul] at heval
  have heq : (addEquivAddHaarChar φ : ℝ≥0∞) * μn K₀ = 1 * μn K₀ := by
    simpa [one_mul] using heval
  exact ENNReal.coe_injective ((ENNReal.mul_left_inj hK₀_pos hK₀_top).mp heq)

/-- **Determinant modulus formula over locally compact normed fields**: for any invertible matrix
`A ∈ GL_n(K)` over a second-countable locally compact normed field `K`, the additive Haar character
of `v ↦ A *ᵥ v` on `K^n` equals `distribHaarChar K (det A)`. -/
theorem addEquivAddHaarChar_glMulVec_eq_distribHaarChar_det {n : ℕ}
    (A : Matrix.GeneralLinearGroup (Fin n) K) :
    addEquivAddHaarChar (glMulVecContinuousAddEquiv A) =
      distribHaarChar K (Matrix.GeneralLinearGroup.det A) := by
  have hdetA : Matrix.det A.val ≠ 0 := A.det_ne_zero
  suffices h : ∀ (M : Matrix (Fin n) (Fin n) K) (hM : Matrix.det M ≠ 0),
      addEquivAddHaarChar
          (glMulVecContinuousAddEquiv (Matrix.GeneralLinearGroup.mkOfDetNeZero M hM)) =
        distribHaarChar K
          (Matrix.GeneralLinearGroup.det (Matrix.GeneralLinearGroup.mkOfDetNeZero M hM)) by
    have hA_eq : Matrix.GeneralLinearGroup.mkOfDetNeZero A.val hdetA = A := by
      ext i j; rfl
    simpa [hA_eq] using h A.val hdetA
  intro M hM
  refine Matrix.diagonal_transvection_induction_of_det_ne_zero
    (fun X ↦ ∀ hX : Matrix.det X ≠ 0,
      addEquivAddHaarChar
        (glMulVecContinuousAddEquiv (Matrix.GeneralLinearGroup.mkOfDetNeZero X hX)) =
      distribHaarChar K
        (Matrix.GeneralLinearGroup.det (Matrix.GeneralLinearGroup.mkOfDetNeZero X hX)))
    M hM ?_ ?_ ?_ hM
  · intro D hD hD'
    exact addEquivAddHaarChar_glMulVec_diagonal D hD'
  · intro t ht
    have hdet1 :
        Matrix.GeneralLinearGroup.det
          (Matrix.GeneralLinearGroup.mkOfDetNeZero t.toMatrix ht) = 1 := by
      ext; simp
    rw [hdet1, map_one]
    exact addEquivAddHaarChar_glMulVec_transvection t
  · intro X Y hX hY ihX ihY hXY
    have hmul_eq : Matrix.GeneralLinearGroup.mkOfDetNeZero (X * Y) hXY =
        Matrix.GeneralLinearGroup.mkOfDetNeZero X hX *
          Matrix.GeneralLinearGroup.mkOfDetNeZero Y hY := by
      ext i j; rfl
    rw [hmul_eq, glMulVecContinuousAddEquiv_mul, addEquivAddHaarChar_trans, ihX hX, ihY hY,
      map_mul, map_mul, mul_comm]

/-- Scaling the unit open ball in a normed division ring by a unit `c` gives the ball of radius
`‖(c : D)‖`. -/
private theorem smul_unitBall_eq_ball {D : Type*} [NormedDivisionRing D] (c : Dˣ) :
    c • Metric.ball (0 : D) 1 = Metric.ball (0 : D) ‖(c : D)‖ := by
  ext z
  simp only [Set.mem_smul_set, Units.smul_def, smul_eq_mul, Metric.mem_ball, dist_zero_right]
  have hc : 0 < ‖(c : D)‖ := norm_pos_iff.mpr c.ne_zero
  constructor
  · rintro ⟨w, hw, rfl⟩
    rw [norm_mul]
    exact mul_lt_of_lt_one_right hc hw
  · intro hz
    refine ⟨(c : D)⁻¹ * z, ?_, mul_inv_cancel_left₀ c.ne_zero z⟩
    rw [norm_mul, norm_inv, inv_mul_lt_iff₀ hc, mul_one]
    exact hz

/-- On any finite-dimensional real normed division algebra `D`, `distribHaarChar D c` equals
`‖(c : D)‖₊ ^ finrank ℝ D`. -/
private theorem distribHaarChar_eq_nnnorm_pow_finrank {D : Type*} [NormedDivisionRing D]
    [NormedAlgebra ℝ D] [FiniteDimensional ℝ D] [MeasurableSpace D] [BorelSpace D]
    (μ : Measure D) [μ.IsAddHaarMeasure] (c : Dˣ) :
    distribHaarChar D c = ‖(c : D)‖₊ ^ Module.finrank ℝ D := by
  have _ : ProperSpace D := FiniteDimensional.proper ℝ D
  have hball_pos : μ (Metric.ball (0 : D) 1) ≠ 0 :=
    (Metric.isOpen_ball.measure_pos μ ⟨0, Metric.mem_ball_self zero_lt_one⟩).ne'
  have hball_top : μ (Metric.ball (0 : D) 1) ≠ ⊤ :=
    ((measure_mono Metric.ball_subset_closedBall).trans_lt
      (ProperSpace.isCompact_closedBall (0 : D) 1).measure_lt_top).ne
  refine distribHaarChar_eq_of_measure_smul_eq_mul (μ := μ)
    (s := Metric.ball (0 : D) 1) hball_pos hball_top ?_
  rw [smul_unitBall_eq_ball, Measure.addHaar_ball μ (0 : D) (norm_nonneg _),
    ENNReal.ofReal_pow (norm_nonneg _), ENNReal.ofReal_eq_coe_nnreal (norm_nonneg _)]
  rfl

/-- On `ℝ`, the distributive Haar character of a unit `c : ℝˣ` is `‖(c : ℝ)‖₊`. -/
@[simp, grind =]
theorem distribHaarChar_real (c : ℝˣ) :
    distribHaarChar ℝ c = ‖(c : ℝ)‖₊ := by
  simpa [Module.finrank_self] using
    distribHaarChar_eq_nnnorm_pow_finrank (volume : Measure ℝ) c

/-- On `ℂ`, the distributive Haar character of a unit `c : ℂˣ` is `‖(c : ℂ)‖₊ ^ 2`. -/
@[simp, grind =]
theorem distribHaarChar_complex (c : ℂˣ) :
    distribHaarChar ℂ c = ‖(c : ℂ)‖₊ ^ 2 := by
  simpa [Complex.finrank_real_complex] using
    distribHaarChar_eq_nnnorm_pow_finrank (volume : Measure ℂ) c

/-- On the Hamiltonian quaternions `ℍ`, the distributive Haar character of a unit `c : ℍˣ` is
`‖(c : ℍ)‖₊ ^ 4`. -/
@[simp, grind =]
theorem distribHaarChar_quaternion (c : ℍˣ) :
    distribHaarChar ℍ c = ‖(c : ℍ)‖₊ ^ 4 := by
  borelize ℍ
  have _ : FiniteDimensional ℝ ℍ :=
    Quaternion.linearIsometryEquivTuple.symm.toLinearEquiv.finiteDimensional
  simpa [Quaternion.finrank_eq_four] using
    distribHaarChar_eq_nnnorm_pow_finrank (Measure.addHaar : Measure ℍ) c

end GLDeterminantModulus

/-! ### Section 4: Nontrivial Concrete Witnesses -/

section Witnesses

/-- Scaling by `2` as a continuous additive automorphism of `ℝ`. -/
noncomputable def scaleTwoContinuousAddEquiv : ℝ ≃ₜ+ ℝ where
  toFun x := 2 * x
  invFun x := 2⁻¹ * x
  left_inv x := by ring
  right_inv x := by ring
  map_add' x y := by ring
  continuous_toFun := continuous_const.mul continuous_id
  continuous_invFun := continuous_const.mul continuous_id

@[simp, grind =]
theorem scaleTwoContinuousAddEquiv_apply (x : ℝ) :
    scaleTwoContinuousAddEquiv x = 2 * x := rfl

@[simp, grind =]
theorem scaleTwoContinuousAddEquiv_symm_apply (x : ℝ) :
    scaleTwoContinuousAddEquiv.symm x = 2⁻¹ * x := rfl

/-- Negation `x ↦ -x` as a continuous additive automorphism of `ℝ`. -/
def negContinuousAddEquiv : ℝ ≃ₜ+ ℝ where
  toFun x := -x
  invFun x := -x
  left_inv := neg_neg
  right_inv := neg_neg
  map_add' := neg_add
  continuous_toFun := continuous_neg
  continuous_invFun := continuous_neg

@[simp, grind =]
theorem negContinuousAddEquiv_apply (x : ℝ) : negContinuousAddEquiv x = -x := rfl

@[simp, grind =]
theorem negContinuousAddEquiv_symm_apply (x : ℝ) : negContinuousAddEquiv.symm x = -x := rfl

/-- Scaling by `2` on `ℝ` has additive Haar character `2` (in particular, `≠ 1`). -/
theorem addEquivAddHaarChar_scaleTwo :
    addEquivAddHaarChar scaleTwoContinuousAddEquiv = 2 := by
  rw [addEquivAddHaarChar_continuousAddEquiv_real]; ext; simp

/-- Scaling by `2` on `ℝ` witnesses that `addEquivAddHaarChar` can be nontrivial (`≠ 1`). -/
theorem addEquivAddHaarChar_scaleTwo_ne_one :
    addEquivAddHaarChar scaleTwoContinuousAddEquiv ≠ 1 := by
  rw [addEquivAddHaarChar_scaleTwo]; norm_num

/-- Negation on `ℝ` has additive Haar character `1`. -/
theorem addEquivAddHaarChar_neg_real :
    addEquivAddHaarChar negContinuousAddEquiv = 1 := by
  rw [addEquivAddHaarChar_continuousAddEquiv_real]; ext; simp

/-- The dyadic open neighborhood basis `V n = (-2⁻¹ ^ n, 2⁻¹ ^ n)` of `0` in `ℝ`. -/
noncomputable def dyadicStrubleBasis (n : ℕ) : Set ℝ :=
  Set.Ioo (-(2⁻¹ : ℝ) ^ n) ((2⁻¹ : ℝ) ^ n)

/-- Definitional unfolding of `dyadicStrubleBasis`. -/
theorem dyadicStrubleBasis_def (n : ℕ) :
    dyadicStrubleBasis n = Set.Ioo (-(2⁻¹ : ℝ) ^ n) ((2⁻¹ : ℝ) ^ n) := rfl

/-- Exact symmetric-difference volume of two translates of a symmetric open interval `(-r, r)`. -/
private theorem volume_real_symmDiff_Ioo (r : ℝ) (hr : 0 < r) (x y : ℝ) :
    (volume : Measure ℝ).real
      (symmDiff (x +ᵥ Set.Ioo (-r) r) (y +ᵥ Set.Ioo (-r) r)) =
      min (2 * |x - y|) (4 * r) := by
  wlog hxy : x ≤ y generalizing x y
  · rw [symmDiff_comm, abs_sub_comm]; exact this y x (le_of_not_ge hxy)
  have hshift (a : ℝ) : a +ᵥ Set.Ioo (-r) r = Set.Ioo (a - r) (a + r) := by
    ext t; simp only [Set.mem_vadd_set, Set.mem_Ioo, vadd_eq_add]
    exact ⟨by rintro ⟨u, ⟨_, _⟩, rfl⟩; constructor <;> linarith,
      fun ⟨_, _⟩ ↦ ⟨t - a, ⟨by linarith, by linarith⟩, by ring⟩⟩
  rw [hshift x, hshift y, abs_of_nonpos (sub_nonpos.mpr hxy), neg_sub,
    measureReal_symmDiff_eq measurableSet_Ioo measurableSet_Ioo (by simp) (by simp)]
  by_cases hgap : y - x < 2 * r
  · have hsdiff1 : Set.Ioo (x - r) (x + r) \ Set.Ioo (y - r) (y + r) =
        Set.Ioc (x - r) (y - r) := by
      ext t; simp only [Set.mem_sdiff, Set.mem_Ioo, Set.mem_Ioc, not_and_or, not_lt]
      exact ⟨fun ⟨⟨h1, _⟩, h⟩ ↦ h.elim (fun h ↦ ⟨h1, h⟩) (fun _ ↦ by linarith),
        fun ⟨h1, h2⟩ ↦ ⟨⟨h1, by linarith⟩, Or.inl h2⟩⟩
    have hsdiff2 : Set.Ioo (y - r) (y + r) \ Set.Ioo (x - r) (x + r) =
        Set.Ico (x + r) (y + r) := by
      ext t; simp only [Set.mem_sdiff, Set.mem_Ioo, Set.mem_Ico, not_and_or, not_lt]
      exact ⟨fun ⟨⟨_, h2⟩, h⟩ ↦ h.elim (fun _ ↦ by linarith) (fun h ↦ ⟨h, h2⟩),
        fun ⟨h1, h2⟩ ↦ ⟨⟨by linarith, h2⟩, Or.inr h1⟩⟩
    rw [hsdiff1, hsdiff2, Real.volume_real_Ioc_of_le (by linarith),
      Real.volume_real_Ico_of_le (by linarith), min_eq_left (by linarith)]
    ring
  · push Not at hgap
    have hsdiff1 : Set.Ioo (x - r) (x + r) \ Set.Ioo (y - r) (y + r) = Set.Ioo (x - r) (x + r) := by
      ext t; simp only [Set.mem_sdiff, Set.mem_Ioo, not_and_or, not_lt]
      exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, Or.inl (by linarith)⟩⟩
    have hsdiff2 : Set.Ioo (y - r) (y + r) \ Set.Ioo (x - r) (x + r) = Set.Ioo (y - r) (y + r) := by
      ext t; simp only [Set.mem_sdiff, Set.mem_Ioo, not_and_or, not_lt]
      exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, Or.inr (by linarith)⟩⟩
    rw [hsdiff1, hsdiff2, Real.volume_real_Ioo_of_le (by linarith),
      Real.volume_real_Ioo_of_le (by linarith), min_eq_right (by linarith)]
    ring

/-- Explicit closed-form formula for the Struble distance on `(ℝ, volume)` associated with the
dyadic basis `V n = (-2⁻¹ ^ n, 2⁻¹ ^ n)`:
`addStrubleDist volume dyadicStrubleBasis x y = min (2 * |x - y|) 4`. -/
theorem addStrubleDist_dyadicStrubleBasis (x y : ℝ) :
    addStrubleDist volume dyadicStrubleBasis x y = min (2 * |x - y|) 4 := by
  rw [addStrubleDist_def]
  have hterm : ∀ n : ℕ, (volume : Measure ℝ).real
      (symmDiff (x +ᵥ dyadicStrubleBasis n) (y +ᵥ dyadicStrubleBasis n)) =
      min (2 * |x - y|) (4 * (2⁻¹ : ℝ) ^ n) := fun n ↦
    volume_real_symmDiff_Ioo ((2⁻¹ : ℝ) ^ n) (by positivity) x y
  simp_rw [hterm]
  have hpow : ∀ n : ℕ, (2⁻¹ : ℝ) ^ n ≤ 1 := fun n ↦ pow_le_one₀ (by positivity) (by norm_num)
  refine le_antisymm (ciSup_le fun n ↦ min_le_min le_rfl (by linarith [hpow n])) ?_
  have hbdd : BddAbove (range fun n : ℕ ↦ min (2 * |x - y|) (4 * (2⁻¹ : ℝ) ^ n)) :=
    ⟨4, by rintro _ ⟨n, rfl⟩; exact (min_le_right _ _).trans (by linarith [hpow n])⟩
  simpa using le_ciSup hbdd 0

end Witnesses

end MeasureTheory
