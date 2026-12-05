module

public import PaperLib.LowDimTopology.Hyperbolic.HexagonAltitude
public import Mathlib.Analysis.SpecialFunctions.Arsinh
public import Mathlib.Topology.Algebra.InfiniteSum.Defs
public import TauCeti.NumberTheory.Markoff.Basic

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Finset.Prod
import Mathlib.Data.List.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Topology.Order.OrderClosed

/-!
# Hyperbolic Hexagon Trigonometry, Keen–Halpern–Buser Collar Lemma, and Bowditch–McShane Identity

This module formalizes three foundational results in hyperbolic surface geometry over standard Lean
axioms:

1. **Right-angled hyperbolic hexagon trigonometry and Fenchel–Nielsen counts**:
   From `TauCeti.Hyperboloid.hexagonSeamLength` and `TauCeti.Hyperboloid.pantsSeamLength`, we
   prove the hyperbolic sine law and dual cosine law of a right-angled hyperbolic hexagon, deduce
   pair-of-pants uniqueness (`pantsSeamTriple_injective`) from the three orthogeodesic seam
   lengths, and establish exact pants-decomposition and Fenchel–Nielsen coordinate counts for
   closed (`g ≥ 2`) and bordered/punctured (`2g + n ≥ 3`) surfaces.
2. **Keen–Halpern–Buser collar lemma and intersecting-geodesics inequality**:
   Defining `collarHalfWidth ℓ := Real.arsinh (1 / Real.sinh (ℓ / 2))` and
   `collarArea ℓ := 2 * ℓ * Real.sinh (collarHalfWidth ℓ)` directly, we prove monotonicity and the
   area bound `0 < collarArea ℓ < 4`, distinct-cuff separation
   `collarHalfWidth ℓ₁ + collarHalfWidth ℓ₂ < pantsSeamLength ℓ₁ ℓ₂ ℓ₃` and return-arc
   embeddedness `2 * collarHalfWidth ℓ₁ < pantsReturnArcLength ℓ₁ ℓ₂ ℓ₃`, actual metric
   disjointness in `TauCeti.hyperboloid (EuclideanSpace ℝ (Fin 2))`
   (`keenHalpern_hyperbolicCollar_widthArsinh`), and the universal intersecting-geodesics bound
   `1 ≤ sinh (ℓα / 2) * sinh (ℓβ / 2)` (`intersectingGeodesics_sinhProduct_geOne`) together with
   hyperboloid collar-crossing forms.
3. **Bowditch–McShane identity on once-punctured hyperbolic tori**:
   For any reduced `FrickeMarkoffTriple`, we construct the canonical binary Markoff tree
   `MarkoffGeodesic`, connect `TauCeti.positiveMarkoffTriples` to rescaled Fricke triples
   (instantiated on `modularTorusTriple` and the non-symmetric continuous witness
   `nonSymmetricTorusTriple`), prove the exact Bowditch weight telescoping identity and sharp leaf
   discrepancy bound, show geometric contraction of the boundary remainder, and deduce
   `mcShaneIdentity_puncturedTorus_seriesOne`.

## References

* P. Buser, *Geometry and Spectra of Compact Riemann Surfaces*, Birkhäuser Boston (2010),
  doi:10.1007/978-0-8176-4992-0, ISBN 978-0-8176-4991-3.
* L. Keen, *Collars on Riemann Surfaces*, in *Discontinuous Groups and Riemann Surfaces (AM-79)*,
  Princeton Univ. Press (1974), 263–268, doi:10.1515/9781400881642-021.
* P. Buser, *The collar theorem and examples*, Manuscripta Math. 25 (1978), no. 4, 349–357,
  doi:10.1007/bf01168048.
* N. Halpern, *A Proof of the Collar Lemma*, Bull. London Math. Soc. 13 (1981), no. 2, 141–144,
  doi:10.1112/blms/13.2.141.
* Y. Imayoshi and M. Taniguchi, *An Introduction to Teichmüller Spaces*, Springer Japan (1992),
  doi:10.1007/978-4-431-68174-8, ISBN 978-4-431-68176-2.
* G. McShane, *Simple geodesics and a series constant over Teichmüller space*, Invent. Math. 132
  (1998), no. 3, 607–632, doi:10.1007/s002220050235.
* B. H. Bowditch, *A Proof of McShane's Identity Via Markoff Triples*, Bull. London Math. Soc.
  28 (1996), no. 1, 73–78, doi:10.1112/blms/28.1.73.
-/

public section

namespace PaperLib.LowDimTopology.Surface

open Filter Topology
open TauCeti TauCeti.Hyperboloid

/-! ### Section 1: Right-Angled Hyperbolic Hexagon Laws, Pants Uniqueness, and Counts -/

section HexagonTrigonometry

private lemma sq_cosh_mul_add_cosh_sub_sq_sinh_mul (a₁ a₂ a₃ : ℝ) :
    (Real.cosh a₁ * Real.cosh a₂ + Real.cosh a₃) ^ 2 - (Real.sinh a₁ * Real.sinh a₂) ^ 2 =
      -Matrix.det (hexagonGram a₁ a₂ a₃) := by
  rw [det_hexagonGram]
  have hs1 : Real.sinh a₁ ^ 2 = Real.cosh a₁ ^ 2 - 1 := by
    linear_combination -Real.cosh_sq_sub_sinh_sq a₁
  have hs2 : Real.sinh a₂ ^ 2 = Real.cosh a₂ ^ 2 - 1 := by
    linear_combination -Real.cosh_sq_sub_sinh_sq a₂
  rw [mul_pow, hs1, hs2]; ring

/-- Exact formula for `sinh (hexagonSeamLength a₁ a₂ a₃)` via the hexagon Gram determinant. -/
theorem sinh_hexagonSeamLength {a₁ a₂ : ℝ} (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (a₃ : ℝ) :
    Real.sinh (hexagonSeamLength a₁ a₂ a₃) =
      Real.sqrt (-Matrix.det (hexagonGram a₁ a₂ a₃)) / (Real.sinh a₁ * Real.sinh a₂) := by
  have hs₁₂ : 0 < Real.sinh a₁ * Real.sinh a₂ :=
    mul_pos (Real.sinh_pos_iff.mpr ha₁) (Real.sinh_pos_iff.mpr ha₂)
  have hsL : 0 < Real.sinh (hexagonSeamLength a₁ a₂ a₃) :=
    Real.sinh_pos_iff.mpr (hexagonSeamLength_pos ha₁ ha₂ a₃)
  have hdet : 0 ≤ -Matrix.det (hexagonGram a₁ a₂ a₃) := by linarith [det_hexagonGram_neg a₁ a₂ a₃]
  have hsq : Real.sinh (hexagonSeamLength a₁ a₂ a₃) ^ 2 =
      (Real.sqrt (-Matrix.det (hexagonGram a₁ a₂ a₃)) / (Real.sinh a₁ * Real.sinh a₂)) ^ 2 := by
    have hcs := Real.cosh_sq_sub_sinh_sq (hexagonSeamLength a₁ a₂ a₃)
    rw [cosh_hexagonSeamLength ha₁ ha₂ a₃, div_pow] at hcs
    have hne : Real.sinh a₁ * Real.sinh a₂ ≠ 0 := hs₁₂.ne'
    have h1 : (Real.cosh a₁ * Real.cosh a₂ + Real.cosh a₃) ^ 2 -
        Real.sinh (hexagonSeamLength a₁ a₂ a₃) ^ 2 * (Real.sinh a₁ * Real.sinh a₂) ^ 2 =
        (Real.sinh a₁ * Real.sinh a₂) ^ 2 := by
      field_simp [hne] at hcs; linear_combination hcs
    rw [div_pow, Real.sq_sqrt hdet, ← sq_cosh_mul_add_cosh_sub_sq_sinh_mul a₁ a₂ a₃]
    field_simp [hne]; linear_combination -h1
  exact (sq_eq_sq₀ hsL.le (by positivity)).mp hsq

/-- Exact formula for `sinh (pantsSeamLength ℓ₁ ℓ₂ ℓ₃)` via the half-cuff Gram determinant. -/
theorem sinh_pantsSeamLength {ℓ₁ ℓ₂ : ℝ} (hℓ₁ : 0 < ℓ₁) (hℓ₂ : 0 < ℓ₂) (ℓ₃ : ℝ) :
    Real.sinh (pantsSeamLength ℓ₁ ℓ₂ ℓ₃) =
      Real.sqrt (-Matrix.det (hexagonGram (ℓ₁ / 2) (ℓ₂ / 2) (ℓ₃ / 2))) /
        (Real.sinh (ℓ₁ / 2) * Real.sinh (ℓ₂ / 2)) :=
  sinh_hexagonSeamLength (half_pos hℓ₁) (half_pos hℓ₂) (ℓ₃ / 2)

private lemma neg_det_hexagonGram_cyclic (a₁ a₂ a₃ : ℝ) :
    -Matrix.det (hexagonGram a₂ a₃ a₁) = -Matrix.det (hexagonGram a₁ a₂ a₃) := by
  rw [det_hexagonGram, det_hexagonGram]; ring

/-- **Hyperbolic hexagon sine law** comparing opposite side/seam pairs `(a₁, s₁)`, `(a₂, s₂)`,
and `(a₃, s₃)` via their common Gram-determinant ratio. -/
theorem hexagon_sine_law {a₁ a₂ a₃ : ℝ} (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (ha₃ : 0 < a₃) :
    let s₁ := hexagonSeamLength a₂ a₃ a₁
    let s₂ := hexagonSeamLength a₃ a₁ a₂
    let s₃ := hexagonSeamLength a₁ a₂ a₃
    Real.sinh s₁ / Real.sinh a₁ =
        Real.sqrt (-Matrix.det (hexagonGram a₁ a₂ a₃)) /
          (Real.sinh a₁ * Real.sinh a₂ * Real.sinh a₃) ∧
      Real.sinh s₂ / Real.sinh a₂ = Real.sinh s₁ / Real.sinh a₁ ∧
      Real.sinh s₃ / Real.sinh a₃ = Real.sinh s₁ / Real.sinh a₁ := by
  dsimp only
  have hs₁ : Real.sinh a₁ ≠ 0 := (Real.sinh_pos_iff.mpr ha₁).ne'
  have hs₂ : Real.sinh a₂ ≠ 0 := (Real.sinh_pos_iff.mpr ha₂).ne'
  have hs₃ : Real.sinh a₃ ≠ 0 := (Real.sinh_pos_iff.mpr ha₃).ne'
  have h1 : Real.sinh (hexagonSeamLength a₂ a₃ a₁) / Real.sinh a₁ =
      Real.sqrt (-Matrix.det (hexagonGram a₁ a₂ a₃)) /
        (Real.sinh a₁ * Real.sinh a₂ * Real.sinh a₃) := by
    rw [sinh_hexagonSeamLength ha₂ ha₃ a₁, neg_det_hexagonGram_cyclic a₁ a₂ a₃]
    field_simp [hs₁, hs₂, hs₃]
  have h2 : Real.sinh (hexagonSeamLength a₃ a₁ a₂) / Real.sinh a₂ =
      Real.sqrt (-Matrix.det (hexagonGram a₁ a₂ a₃)) /
        (Real.sinh a₁ * Real.sinh a₂ * Real.sinh a₃) := by
    rw [sinh_hexagonSeamLength ha₃ ha₁ a₂,
      neg_det_hexagonGram_cyclic a₂ a₃ a₁, neg_det_hexagonGram_cyclic a₁ a₂ a₃]
    field_simp [hs₁, hs₂, hs₃]
  have h3 : Real.sinh (hexagonSeamLength a₁ a₂ a₃) / Real.sinh a₃ =
      Real.sqrt (-Matrix.det (hexagonGram a₁ a₂ a₃)) /
        (Real.sinh a₁ * Real.sinh a₂ * Real.sinh a₃) := by
    rw [sinh_hexagonSeamLength ha₁ ha₂ a₃]; field_simp [hs₁, hs₂, hs₃]
  exact ⟨h1, h2.trans h1.symm, h3.trans h1.symm⟩

/-- **Dual hyperbolic hexagon cosine law** recovering `a₃` from the three seam lengths. -/
theorem hexagon_dual_cosine_law {a₁ a₂ a₃ : ℝ} (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (ha₃ : 0 < a₃) :
    hexagonSeamLength (hexagonSeamLength a₂ a₃ a₁) (hexagonSeamLength a₃ a₁ a₂)
        (hexagonSeamLength a₁ a₂ a₃) = a₃ := by
  let s₁ := hexagonSeamLength a₂ a₃ a₁
  let s₂ := hexagonSeamLength a₃ a₁ a₂
  let s₃ := hexagonSeamLength a₁ a₂ a₃
  have hs₁_pos : 0 < s₁ := hexagonSeamLength_pos ha₂ ha₃ a₁
  have hs₂_pos : 0 < s₂ := hexagonSeamLength_pos ha₃ ha₁ a₂
  have hL_pos : 0 < hexagonSeamLength s₁ s₂ s₃ := hexagonSeamLength_pos hs₁_pos hs₂_pos _
  have hcosh : Real.cosh (hexagonSeamLength s₁ s₂ s₃) = Real.cosh a₃ := by
    rw [cosh_hexagonSeamLength hs₁_pos hs₂_pos _, cosh_hexagonSeamLength ha₂ ha₃ a₁,
      cosh_hexagonSeamLength ha₃ ha₁ a₂, cosh_hexagonSeamLength ha₁ ha₂ a₃,
      sinh_hexagonSeamLength ha₂ ha₃ a₁, sinh_hexagonSeamLength ha₃ ha₁ a₂,
      neg_det_hexagonGram_cyclic a₁ a₂ a₃,
      neg_det_hexagonGram_cyclic a₂ a₃ a₁, neg_det_hexagonGram_cyclic a₁ a₂ a₃]
    have hdet_pos : 0 < -Matrix.det (hexagonGram a₁ a₂ a₃) := by
      linarith [det_hexagonGram_le_neg_four a₁ a₂ a₃]
    have hD_ne : Real.sqrt (-Matrix.det (hexagonGram a₁ a₂ a₃)) ≠ 0 :=
      (Real.sqrt_pos.mpr hdet_pos).ne'
    have hs1 : Real.sinh a₁ ≠ 0 := (Real.sinh_pos_iff.mpr ha₁).ne'
    have hs2 : Real.sinh a₂ ≠ 0 := (Real.sinh_pos_iff.mpr ha₂).ne'
    have hs3 : Real.sinh a₃ ≠ 0 := (Real.sinh_pos_iff.mpr ha₃).ne'
    have hdet_eq : -Matrix.det (hexagonGram a₁ a₂ a₃) =
        Real.cosh a₁ ^ 2 + Real.cosh a₂ ^ 2 + Real.cosh a₃ ^ 2 +
          2 * Real.cosh a₁ * Real.cosh a₂ * Real.cosh a₃ - 1 := by rw [det_hexagonGram]; ring
    have hnum : (Real.cosh a₂ * Real.cosh a₃ + Real.cosh a₁) *
          (Real.cosh a₃ * Real.cosh a₁ + Real.cosh a₂) +
        (Real.cosh a₁ * Real.cosh a₂ + Real.cosh a₃) * Real.sinh a₃ ^ 2 =
        Real.cosh a₃ * (-Matrix.det (hexagonGram a₁ a₂ a₃)) := by
      rw [hdet_eq]
      linear_combination -(Real.cosh a₁ * Real.cosh a₂ + Real.cosh a₃) * Real.cosh_sq_sub_sinh_sq a₃
    field_simp [hD_ne, hs1, hs2, hs3]
    rw [Real.sq_sqrt hdet_pos.le]; linear_combination hnum
  calc hexagonSeamLength s₁ s₂ s₃
    _ = Real.arcosh (Real.cosh (hexagonSeamLength s₁ s₂ s₃)) := (Real.arcosh_cosh hL_pos.le).symm
    _ = Real.arcosh (Real.cosh a₃) := by rw [hcosh]
    _ = a₃ := Real.arcosh_cosh ha₃.le

/-- Cyclic dual cosine law recovering the first alternating side length `a₁`. -/
theorem hexagon_dual_cosine_law_fst {a₁ a₂ a₃ : ℝ} (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (ha₃ : 0 < a₃) :
    hexagonSeamLength (hexagonSeamLength a₃ a₁ a₂) (hexagonSeamLength a₁ a₂ a₃)
        (hexagonSeamLength a₂ a₃ a₁) = a₁ :=
  hexagon_dual_cosine_law ha₂ ha₃ ha₁

/-- Cyclic dual cosine law recovering the second alternating side length `a₂`. -/
theorem hexagon_dual_cosine_law_snd {a₁ a₂ a₃ : ℝ} (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (ha₃ : 0 < a₃) :
    hexagonSeamLength (hexagonSeamLength a₁ a₂ a₃) (hexagonSeamLength a₂ a₃ a₁)
        (hexagonSeamLength a₃ a₁ a₂) = a₂ :=
  hexagon_dual_cosine_law ha₃ ha₁ ha₂

/-- **Right-angled hyperbolic hexagon uniqueness**: the alternating seam triple uniquely
determines the alternating side triple on `(0, ∞)^3`. -/
theorem hexagonSeamTriple_injective {a₁ a₂ a₃ b₁ b₂ b₃ : ℝ}
    (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (ha₃ : 0 < a₃) (hb₁ : 0 < b₁) (hb₂ : 0 < b₂) (hb₃ : 0 < b₃)
    (h₁ : hexagonSeamLength a₂ a₃ a₁ = hexagonSeamLength b₂ b₃ b₁)
    (h₂ : hexagonSeamLength a₃ a₁ a₂ = hexagonSeamLength b₃ b₁ b₂)
    (h₃ : hexagonSeamLength a₁ a₂ a₃ = hexagonSeamLength b₁ b₂ b₃) :
    a₁ = b₁ ∧ a₂ = b₂ ∧ a₃ = b₃ := by
  refine ⟨?_, ?_, ?_⟩
  · rw [← hexagon_dual_cosine_law_fst ha₁ ha₂ ha₃, h₁, h₂, h₃,
      hexagon_dual_cosine_law_fst hb₁ hb₂ hb₃]
  · rw [← hexagon_dual_cosine_law_snd ha₁ ha₂ ha₃, h₁, h₂, h₃,
      hexagon_dual_cosine_law_snd hb₁ hb₂ hb₃]
  · rw [← hexagon_dual_cosine_law ha₁ ha₂ ha₃, h₁, h₂, h₃, hexagon_dual_cosine_law hb₁ hb₂ hb₃]

/-- **Dual cosine law for hyperbolic pairs of pants**: the third cuff length `ℓ₃` is
recovered explicitly from the three orthogeodesic seam lengths. -/
theorem pants_dual_cosine_law {ℓ₁ ℓ₂ ℓ₃ : ℝ} (h₁ : 0 < ℓ₁) (h₂ : 0 < ℓ₂) (h₃ : 0 < ℓ₃) :
    2 * hexagonSeamLength (pantsSeamLength ℓ₂ ℓ₃ ℓ₁) (pantsSeamLength ℓ₃ ℓ₁ ℓ₂)
        (pantsSeamLength ℓ₁ ℓ₂ ℓ₃) = ℓ₃ := by
  simp only [pantsSeamLength_def]
  rw [hexagon_dual_cosine_law (half_pos h₁) (half_pos h₂) (half_pos h₃)]; ring

/-- **Hyperbolic pair-of-pants uniqueness**: on `(0, ∞)^3`, the seam-length triple uniquely
determines the cuff lengths `(ℓ₁, ℓ₂, ℓ₃)`. -/
theorem pantsSeamTriple_injective {ℓ₁ ℓ₂ ℓ₃ ℓ'₁ ℓ'₂ ℓ'₃ : ℝ}
    (h₁ : 0 < ℓ₁) (h₂ : 0 < ℓ₂) (h₃ : 0 < ℓ₃) (h'₁ : 0 < ℓ'₁) (h'₂ : 0 < ℓ'₂) (h'₃ : 0 < ℓ'₃)
    (hs₁ : pantsSeamLength ℓ₂ ℓ₃ ℓ₁ = pantsSeamLength ℓ'₂ ℓ'₃ ℓ'₁)
    (hs₂ : pantsSeamLength ℓ₃ ℓ₁ ℓ₂ = pantsSeamLength ℓ'₃ ℓ'₁ ℓ'₂)
    (hs₃ : pantsSeamLength ℓ₁ ℓ₂ ℓ₃ = pantsSeamLength ℓ'₁ ℓ'₂ ℓ'₃) :
    ℓ₁ = ℓ'₁ ∧ ℓ₂ = ℓ'₂ ∧ ℓ₃ = ℓ'₃ := by
  simp only [pantsSeamLength_def] at hs₁ hs₂ hs₃
  obtain ⟨e₁, e₂, e₃⟩ := hexagonSeamTriple_injective (half_pos h₁) (half_pos h₂) (half_pos h₃)
    (half_pos h'₁) (half_pos h'₂) (half_pos h'₃) hs₁ hs₂ hs₃
  exact ⟨by linarith, by linarith, by linarith⟩

end HexagonTrigonometry

section FenchelNielsenCounts

/-- Number of pairs of pants in a maximal pants decomposition of a closed genus-`g` surface. -/
def pantsCount (g : ℕ) : ℕ := 2 * g - 2

/-- Definitional unfolding of `pantsCount`. -/
theorem pantsCount_def (g : ℕ) : pantsCount g = 2 * g - 2 := by unfold pantsCount; rfl

/-- Number of cutting cuffs in a maximal pants decomposition of a closed genus-`g` surface. -/
def pantsCuffCount (g : ℕ) : ℕ := 3 * g - 3

/-- Definitional unfolding of `pantsCuffCount`. -/
theorem pantsCuffCount_def (g : ℕ) : pantsCuffCount g = 3 * g - 3 := by unfold pantsCuffCount; rfl

/-- Real Fenchel–Nielsen Teichmüller dimension of a closed genus-`g` surface (`g ≥ 2`). -/
def fenchelNielsenDim (g : ℕ) : ℕ := 6 * g - 6

/-- Definitional unfolding of `fenchelNielsenDim`. -/
theorem fenchelNielsenDim_def (g : ℕ) : fenchelNielsenDim g = 6 * g - 6 := by
  unfold fenchelNielsenDim; rfl

/-- Number of pairs of pants for a genus-`g` surface with `n` punctures or boundary cuffs. -/
def borderedPantsCount (g n : ℕ) : ℕ := 2 * g + n - 2

/-- Definitional unfolding of `borderedPantsCount`. -/
theorem borderedPantsCount_def (g n : ℕ) : borderedPantsCount g n = 2 * g + n - 2 := by
  unfold borderedPantsCount; rfl

/-- Number of interior gluing cuffs for a genus-`g` surface with `n` boundary cuffs. -/
def borderedInteriorCuffCount (g n : ℕ) : ℕ := 3 * g + n - 3

/-- Definitional unfolding of `borderedInteriorCuffCount`. -/
theorem borderedInteriorCuffCount_def (g n : ℕ) :
    borderedInteriorCuffCount g n = 3 * g + n - 3 := by unfold borderedInteriorCuffCount; rfl

/-- Real Fenchel–Nielsen dimension for a genus-`g` surface with `n` boundary cuffs. -/
def borderedFenchelNielsenDim (g n : ℕ) : ℕ := 6 * g + 2 * n - 6

/-- Definitional unfolding of `borderedFenchelNielsenDim`. -/
theorem borderedFenchelNielsenDim_def (g n : ℕ) :
    borderedFenchelNielsenDim g n = 6 * g + 2 * n - 6 := by unfold borderedFenchelNielsenDim; rfl

/-- Closed-surface cuff-gluing identity `3 * pantsCount g = 2 * pantsCuffCount g` for `g ≥ 2`. -/
theorem three_mul_pantsCount_eq_two_mul_cuffCount {g : ℕ} (hg : 2 ≤ g) :
    3 * pantsCount g = 2 * pantsCuffCount g := by rw [pantsCount_def, pantsCuffCount_def]; omega

/-- Closed-surface Fenchel–Nielsen dimension `fenchelNielsenDim g = 2 * pantsCuffCount g`. -/
theorem fenchelNielsenDim_eq_two_mul_cuffCount {g : ℕ} (hg : 2 ≤ g) :
    fenchelNielsenDim g = 2 * pantsCuffCount g := by
  rw [fenchelNielsenDim_def, pantsCuffCount_def]; omega

/-- Closed-surface Euler characteristic `2 - 2g = -pantsCount g` for `g ≥ 2`. -/
theorem eulerChar_closed_eq_neg_pantsCount {g : ℕ} (hg : 2 ≤ g) :
    (2 : ℤ) - 2 * (g : ℤ) = -(pantsCount g : ℤ) := by rw [pantsCount_def]; omega

/-- Bordered/punctured cuff-gluing identity `3 * P = 2 * C + n` for `2g + n ≥ 3`. -/
theorem three_mul_borderedPantsCount_eq {g n : ℕ} (hgn : 3 ≤ 2 * g + n) :
    3 * borderedPantsCount g n = 2 * borderedInteriorCuffCount g n + n := by
  rw [borderedPantsCount_def, borderedInteriorCuffCount_def]; omega

/-- Bordered/punctured Fenchel–Nielsen dimension identity for `2g + n ≥ 3`. -/
theorem borderedFenchelNielsenDim_eq_two_mul {g n : ℕ} (hgn : 3 ≤ 2 * g + n) :
    borderedFenchelNielsenDim g n = 2 * borderedInteriorCuffCount g n := by
  rw [borderedFenchelNielsenDim_def, borderedInteriorCuffCount_def]; omega

/-- General Euler-characteristic identity `χ(Σ_{g,n}) = -(2g - 2 + n)` for `2g + n ≥ 3`. -/
theorem eulerChar_bordered_eq_neg_pantsCount {g n : ℕ} (hgn : 3 ≤ 2 * g + n) :
    (2 : ℤ) - 2 * (g : ℤ) - (n : ℤ) = -(borderedPantsCount g n : ℤ) := by
  rw [borderedPantsCount_def]; omega

/-- Specialization of `borderedPantsCount` to closed surfaces (`n = 0`). -/
@[simp] theorem borderedPantsCount_zero_right (g : ℕ) :
    borderedPantsCount g 0 = pantsCount g := by unfold borderedPantsCount pantsCount; rfl

/-- Specialization of `borderedInteriorCuffCount` to closed surfaces (`n = 0`). -/
@[simp] theorem borderedInteriorCuffCount_zero_right (g : ℕ) :
    borderedInteriorCuffCount g 0 = pantsCuffCount g := by
  unfold borderedInteriorCuffCount pantsCuffCount; rfl

/-- Specialization of `borderedFenchelNielsenDim` to closed surfaces (`n = 0`). -/
@[simp] theorem borderedFenchelNielsenDim_zero_right (g : ℕ) :
    borderedFenchelNielsenDim g 0 = fenchelNielsenDim g := by
  unfold borderedFenchelNielsenDim fenchelNielsenDim; rfl

/-- Concrete Fenchel–Nielsen counts for `(1, 1)`, `(0, 3)`, and `(2, 0)`. -/
theorem fenchelNielsen_concreteCounts :
    borderedPantsCount 1 1 = 1 ∧ borderedInteriorCuffCount 1 1 = 1 ∧
      borderedFenchelNielsenDim 1 1 = 2 ∧
      borderedPantsCount 0 3 = 1 ∧ borderedInteriorCuffCount 0 3 = 0 ∧
      borderedFenchelNielsenDim 0 3 = 0 ∧
      pantsCount 2 = 2 ∧ pantsCuffCount 2 = 3 ∧ fenchelNielsenDim 2 = 6 := by
  rw [borderedPantsCount_def, borderedInteriorCuffCount_def, borderedFenchelNielsenDim_def,
    pantsCount_def, pantsCuffCount_def, fenchelNielsenDim_def]; decide

end FenchelNielsenCounts

/-! ### Section 2: Keen–Halpern–Buser Collar Lemma and Intersecting Geodesics Inequality -/

section CollarLemma

/-- The Keen–Halpern–Buser **collar half-width** `w(ℓ) = arsinh (1 / sinh (ℓ / 2))`. -/
noncomputable def collarHalfWidth (ℓ : ℝ) : ℝ := Real.arsinh (1 / Real.sinh (ℓ / 2))

/-- Definitional unfolding of `collarHalfWidth`. -/
theorem collarHalfWidth_def (ℓ : ℝ) :
    collarHalfWidth ℓ = Real.arsinh (1 / Real.sinh (ℓ / 2)) := by unfold collarHalfWidth; rfl

/-- Positivity of `collarHalfWidth ℓ` for `0 < ℓ`. -/
theorem collarHalfWidth_pos {ℓ : ℝ} (hℓ : 0 < ℓ) : 0 < collarHalfWidth ℓ := by
  rw [collarHalfWidth_def, ← Real.arsinh_zero]
  exact Real.arsinh_strictMono (one_div_pos.mpr (Real.sinh_pos_iff.mpr (half_pos hℓ)))

/-- Hyperbolic sine of `collarHalfWidth ℓ`. -/
@[simp] theorem sinh_collarHalfWidth (ℓ : ℝ) :
    Real.sinh (collarHalfWidth ℓ) = 1 / Real.sinh (ℓ / 2) := by
  rw [collarHalfWidth_def, Real.sinh_arsinh]

/-- Fundamental Keen–Halpern–Buser identity `sinh (ℓ / 2) * sinh (w(ℓ)) = 1`. -/
theorem sinh_mul_sinh_collarHalfWidth {ℓ : ℝ} (hℓ : 0 < ℓ) :
    Real.sinh (ℓ / 2) * Real.sinh (collarHalfWidth ℓ) = 1 := by
  rw [sinh_collarHalfWidth, mul_one_div_cancel (Real.sinh_pos_iff.mpr (half_pos hℓ)).ne']

/-- Hyperbolic cosine of `collarHalfWidth ℓ` for `0 < ℓ`. -/
theorem cosh_collarHalfWidth {ℓ : ℝ} (hℓ : 0 < ℓ) :
    Real.cosh (collarHalfWidth ℓ) = Real.cosh (ℓ / 2) / Real.sinh (ℓ / 2) := by
  have hs : 0 < Real.sinh (ℓ / 2) := Real.sinh_pos_iff.mpr (half_pos hℓ)
  have hsq : Real.cosh (collarHalfWidth ℓ) ^ 2 = (Real.cosh (ℓ / 2) / Real.sinh (ℓ / 2)) ^ 2 := by
    have h1 := Real.cosh_sq_sub_sinh_sq (collarHalfWidth ℓ)
    have h2 := Real.cosh_sq_sub_sinh_sq (ℓ / 2)
    rw [sinh_collarHalfWidth] at h1; field_simp [hs.ne'] at h1 ⊢; linear_combination h1 - h2
  exact (sq_eq_sq₀ (Real.cosh_pos _).le (div_nonneg (Real.cosh_pos _).le hs.le)).mp hsq

/-- `collarHalfWidth` is strictly antitone on `(0, ∞)`. -/
theorem collarHalfWidth_strictAnti {ℓ₁ ℓ₂ : ℝ} (h₁ : 0 < ℓ₁) (h₁₂ : ℓ₁ < ℓ₂) :
    collarHalfWidth ℓ₂ < collarHalfWidth ℓ₁ := by
  rw [collarHalfWidth_def, collarHalfWidth_def]
  exact Real.arsinh_strictMono (one_div_lt_one_div_of_lt
    (Real.sinh_pos_iff.mpr (half_pos h₁)) (Real.sinh_lt_sinh.mpr (by linarith)))

/-- Area `2 * ℓ * sinh (collarHalfWidth ℓ)` of the embedded two-sided collar around a simple
closed geodesic of length `ℓ`. -/
noncomputable def collarArea (ℓ : ℝ) : ℝ := 2 * ℓ * Real.sinh (collarHalfWidth ℓ)

/-- Definitional unfolding of `collarArea`. -/
theorem collarArea_def (ℓ : ℝ) :
    collarArea ℓ = 2 * ℓ * Real.sinh (collarHalfWidth ℓ) := by unfold collarArea; rfl

/-- Elementary strict bound `x < sinh x` for all `0 < x`. -/
theorem self_lt_sinh {x : ℝ} (hx : 0 < x) : x < Real.sinh x := by
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (fun t : ℝ ↦ Real.sinh t - t)
    (fun t ↦ Real.cosh t - 1) hx (Real.continuous_sinh.sub continuous_id).continuousOn
    (fun c _ ↦ (Real.hasDerivAt_sinh c).sub (hasDerivAt_id c))
  rw [Real.sinh_zero, sub_zero, sub_zero, sub_zero] at hslope
  have hc_gt : 0 < Real.cosh c - 1 := sub_pos.mpr (Real.one_lt_cosh.mpr hc.1.ne')
  have hdiff : 0 < Real.sinh x - x := by
    have := mul_pos (hslope ▸ hc_gt : 0 < (Real.sinh x - x) / x) hx
    rwa [div_mul_cancel₀ _ hx.ne'] at this
  linarith

/-- Positivity of `collarArea ℓ` for `0 < ℓ`. -/
theorem collarArea_pos {ℓ : ℝ} (hℓ : 0 < ℓ) : 0 < collarArea ℓ := by
  rw [collarArea_def, sinh_collarHalfWidth]
  have : 0 < Real.sinh (ℓ / 2) := Real.sinh_pos_iff.mpr (half_pos hℓ); positivity

/-- Uniform collar area upper bound `collarArea ℓ < 4` for all `0 < ℓ`. -/
theorem collarArea_lt_four {ℓ : ℝ} (hℓ : 0 < ℓ) : collarArea ℓ < 4 := by
  rw [collarArea_def, sinh_collarHalfWidth, mul_one_div]
  have hs : 0 < Real.sinh (ℓ / 2) := Real.sinh_pos_iff.mpr (half_pos hℓ)
  rw [div_lt_iff₀ hs]; linarith [self_lt_sinh (half_pos hℓ)]

/-- **Distinct-cuff collar separation**: `w(ℓ₁) + w(ℓ₂) < pantsSeamLength ℓ₁ ℓ₂ ℓ₃`. -/
theorem collarHalfWidth_add_lt_pantsSeamLength {ℓ₁ ℓ₂ ℓ₃ : ℝ}
    (h₁ : 0 < ℓ₁) (h₂ : 0 < ℓ₂) (h₃ : 0 < ℓ₃) :
    collarHalfWidth ℓ₁ + collarHalfWidth ℓ₂ < pantsSeamLength ℓ₁ ℓ₂ ℓ₃ := by
  have hcosh_lt : Real.cosh (collarHalfWidth ℓ₁ + collarHalfWidth ℓ₂) <
      Real.cosh (pantsSeamLength ℓ₁ ℓ₂ ℓ₃) := by
    rw [Real.cosh_add, cosh_collarHalfWidth h₁, cosh_collarHalfWidth h₂,
      sinh_collarHalfWidth, sinh_collarHalfWidth, cosh_pantsSeamLength h₁ h₂ ℓ₃]
    have hs₁ : 0 < Real.sinh (ℓ₁ / 2) := Real.sinh_pos_iff.mpr (half_pos h₁)
    have hs₂ : 0 < Real.sinh (ℓ₂ / 2) := Real.sinh_pos_iff.mpr (half_pos h₂)
    have hc₃ : 1 < Real.cosh (ℓ₃ / 2) := Real.one_lt_cosh.mpr (half_pos h₃).ne'
    have hid : Real.cosh (ℓ₁ / 2) / Real.sinh (ℓ₁ / 2) *
          (Real.cosh (ℓ₂ / 2) / Real.sinh (ℓ₂ / 2)) +
        1 / Real.sinh (ℓ₁ / 2) * (1 / Real.sinh (ℓ₂ / 2)) =
        (Real.cosh (ℓ₁ / 2) * Real.cosh (ℓ₂ / 2) + 1) /
          (Real.sinh (ℓ₁ / 2) * Real.sinh (ℓ₂ / 2)) := by field_simp [hs₁.ne', hs₂.ne']
    rw [hid]; exact div_lt_div_of_pos_right (by linarith) (mul_pos hs₁ hs₂)
  rw [Real.cosh_lt_cosh, abs_of_pos (add_pos (collarHalfWidth_pos h₁) (collarHalfWidth_pos h₂)),
    abs_of_pos (pantsSeamLength_pos h₁ h₂ ℓ₃)] at hcosh_lt
  exact hcosh_lt

/-- **Half-collar embeddedness**: `w(ℓ₁) < hexagonAltitude (ℓ₁ / 2) (ℓ₂ / 2) (ℓ₃ / 2)`. -/
theorem collarHalfWidth_lt_hexagonAltitude {ℓ₁ : ℝ} (h₁ : 0 < ℓ₁) (ℓ₂ ℓ₃ : ℝ) :
    collarHalfWidth ℓ₁ < hexagonAltitude (ℓ₁ / 2) (ℓ₂ / 2) (ℓ₃ / 2) := by
  have ha₁ : ℓ₁ / 2 ≠ 0 := (half_pos h₁).ne'
  have hs₁ : 0 < Real.sinh (ℓ₁ / 2) := Real.sinh_pos_iff.mpr (half_pos h₁)
  have hcosh_sq : Real.cosh (collarHalfWidth ℓ₁) ^ 2 <
      Real.cosh (hexagonAltitude (ℓ₁ / 2) (ℓ₂ / 2) (ℓ₃ / 2)) ^ 2 := by
    rw [cosh_collarHalfWidth h₁, cosh_hexagonAltitude ha₁ (ℓ₂ / 2) (ℓ₃ / 2)]
    have hdet_nn : 0 ≤ -Matrix.det (hexagonGram (ℓ₁ / 2) (ℓ₂ / 2) (ℓ₃ / 2)) := by
      linarith [det_hexagonGram_neg (ℓ₁ / 2) (ℓ₂ / 2) (ℓ₃ / 2)]
    rw [div_pow, div_pow, Real.sq_sqrt hdet_nn, sq_abs]
    have hcs := Real.cosh_sq_sub_sinh_sq (ℓ₁ / 2)
    have h4 := four_add_sinh_sq_le_neg_det_hexagonGram (ℓ₁ / 2) (ℓ₂ / 2) (ℓ₃ / 2)
    exact div_lt_div_of_pos_right (by linarith) (pow_pos hs₁ 2)
  have hcosh_lt : Real.cosh (collarHalfWidth ℓ₁) <
      Real.cosh (hexagonAltitude (ℓ₁ / 2) (ℓ₂ / 2) (ℓ₃ / 2)) := by
    nlinarith [Real.cosh_pos (collarHalfWidth ℓ₁),
      Real.cosh_pos (hexagonAltitude (ℓ₁ / 2) (ℓ₂ / 2) (ℓ₃ / 2))]
  rw [Real.cosh_lt_cosh, abs_of_pos (collarHalfWidth_pos h₁),
    abs_of_pos (hexagonAltitude_pos ha₁ (ℓ₂ / 2) (ℓ₃ / 2))] at hcosh_lt
  exact hcosh_lt

/-- **Self-collar embeddedness**: `2 * collarHalfWidth ℓ₁ < pantsReturnArcLength ℓ₁ ℓ₂ ℓ₃`. -/
theorem two_mul_collarHalfWidth_lt_pantsReturnArcLength {ℓ₁ : ℝ} (h₁ : 0 < ℓ₁) (ℓ₂ ℓ₃ : ℝ) :
    2 * collarHalfWidth ℓ₁ < pantsReturnArcLength ℓ₁ ℓ₂ ℓ₃ := by
  rw [pantsReturnArcLength_def]; linarith [collarHalfWidth_lt_hexagonAltitude h₁ ℓ₂ ℓ₃]

/-- Closed metric collar of half-width `w` around `hyperboloidGeodesic n`. -/
def hyperboloidCollar (n : ℝ × EuclideanSpace ℝ (Fin 2)) (w : ℝ) :
    Set (hyperboloid (EuclideanSpace ℝ (Fin 2))) :=
  {p | ∃ q ∈ hyperboloidGeodesic n, hyperboloidDist p q ≤ w}

/-- Definitional unfolding of `hyperboloidCollar`. -/
theorem hyperboloidCollar_def (n : ℝ × EuclideanSpace ℝ (Fin 2)) (w : ℝ) :
    hyperboloidCollar n w = {p | ∃ q ∈ hyperboloidGeodesic n, hyperboloidDist p q ≤ w} := by
  unfold hyperboloidCollar; rfl

/-- Membership characterization for `hyperboloidCollar`. -/
@[simp] theorem mem_hyperboloidCollar {n : ℝ × EuclideanSpace ℝ (Fin 2)} {w : ℝ}
    {p : hyperboloid (EuclideanSpace ℝ (Fin 2))} :
    p ∈ hyperboloidCollar n w ↔ ∃ q ∈ hyperboloidGeodesic n, hyperboloidDist p q ≤ w := by
  unfold hyperboloidCollar; rfl

/-- **Hyperboloid collar disjointness for distinct cuffs**: the metric collars around
`hexagonSeamNormal ... 0` and `hexagonSeamNormal ... 1` are disjoint. -/
theorem disjoint_hyperboloidCollar_seamNormal_zero_one {ℓ₁ ℓ₂ ℓ₃ : ℝ}
    (h₁ : 0 < ℓ₁) (h₂ : 0 < ℓ₂) (h₃ : 0 < ℓ₃) :
    Disjoint
      (hyperboloidCollar (hexagonSeamNormal (ℓ₁ / 2) (ℓ₂ / 2) (ℓ₃ / 2) 0) (collarHalfWidth ℓ₁))
      (hyperboloidCollar (hexagonSeamNormal (ℓ₁ / 2) (ℓ₂ / 2) (ℓ₃ / 2) 1)
        (collarHalfWidth ℓ₂)) := by
  rw [Set.disjoint_left]; intro p hp0 hp1
  rcases mem_hyperboloidCollar.mp hp0 with ⟨q₀, hq₀, hd₀⟩
  rcases mem_hyperboloidCollar.mp hp1 with ⟨q₁, hq₁, hd₁⟩
  let u₀ := hexagonSeamNormal (ℓ₁ / 2) (ℓ₂ / 2) (ℓ₃ / 2) 0
  let u₁ := hexagonSeamNormal (ℓ₁ / 2) (ℓ₂ / 2) (ℓ₃ / 2) 1
  have hn₀ := isSpacelikeUnit_hexagonSeamNormal (half_pos h₁).ne' (half_pos h₂).ne'
    (half_pos h₃).ne' 0
  have hn₁ := isSpacelikeUnit_hexagonSeamNormal (half_pos h₁).ne' (half_pos h₂).ne'
    (half_pos h₃).ne' 1
  have hneg : -lorentzForm u₀ u₁ = Real.cosh (pantsSeamLength ℓ₁ ℓ₂ ℓ₃) := by
    simpa only [u₀, u₁, pantsSeamLength_def] using
      neg_lorentzForm_hexagonSeamNormal_zero_one (half_pos h₁) (half_pos h₂) (half_pos h₃).ne'
  have habs : |lorentzForm u₀ u₁| = Real.cosh (pantsSeamLength ℓ₁ ℓ₂ ℓ₃) := by
    rw [show lorentzForm u₀ u₁ = -Real.cosh (pantsSeamLength ℓ₁ ℓ₂ ℓ₃) by linarith,
      abs_neg, abs_of_pos (Real.cosh_pos _)]
  have hdist : pantsSeamLength ℓ₁ ℓ₂ ℓ₃ ≤ hyperboloidDist q₀ q₁ :=
    le_hyperboloidDist_of_abs_lorentzForm_eq_cosh hn₀ hn₁
      (pantsSeamLength_pos h₁ h₂ ℓ₃).le habs hq₀ hq₁
  have htri : hyperboloidDist q₀ q₁ ≤ hyperboloidDist p q₀ + hyperboloidDist p q₁ := by
    rw [hyperboloidDist_comm p q₀]; exact hyperboloidDist_triangle q₀ p q₁
  linarith [collarHalfWidth_add_lt_pantsSeamLength h₁ h₂ h₃]

/-- **Hyperboloid opposite-seam collar disjointness**: the collar around `hexagonCuffNormal ... 0`
is disjoint from `hexagonSeamNormal ... 0`. -/
theorem disjoint_hyperboloidCollar_cuffNormal_zero_seamNormal_zero {ℓ₁ ℓ₂ ℓ₃ : ℝ}
    (h₁ : 0 < ℓ₁) (h₃ : 0 < ℓ₃) :
    Disjoint
      (hyperboloidCollar (hexagonCuffNormal (ℓ₁ / 2) (ℓ₂ / 2) (ℓ₃ / 2) 0) (collarHalfWidth ℓ₁))
      (hyperboloidGeodesic (hexagonSeamNormal (ℓ₁ / 2) (ℓ₂ / 2) (ℓ₃ / 2) 0)) := by
  rw [Set.disjoint_left]; intro p hp hseam
  rcases mem_hyperboloidCollar.mp hp with ⟨q, hq, hd⟩
  have halt : hexagonAltitude (ℓ₁ / 2) (ℓ₂ / 2) (ℓ₃ / 2) ≤ hyperboloidDist q p :=
    hexagonAltitude_le_hyperboloidDist (ℓ₂ / 2) (half_pos h₁).ne' (half_pos h₃).ne' hq hseam
  rw [hyperboloidDist_comm] at halt
  linarith [collarHalfWidth_lt_hexagonAltitude h₁ ℓ₂ ℓ₃]

/-- **Dual opposite-seam collar disjointness**: the collar around `hexagonSeamNormal ... 0` is
disjoint from `hexagonCuffNormal ... 0`. -/
theorem disjoint_hyperboloidCollar_seamNormal_zero_cuffNormal_zero {ℓ₁ ℓ₂ ℓ₃ : ℝ}
    (h₁ : 0 < ℓ₁) (h₃ : 0 < ℓ₃) :
    Disjoint
      (hyperboloidCollar (hexagonSeamNormal (ℓ₁ / 2) (ℓ₂ / 2) (ℓ₃ / 2) 0) (collarHalfWidth ℓ₁))
      (hyperboloidGeodesic (hexagonCuffNormal (ℓ₁ / 2) (ℓ₂ / 2) (ℓ₃ / 2) 0)) := by
  rw [Set.disjoint_left]; intro p hp hcuff
  rcases mem_hyperboloidCollar.mp hp with ⟨q, hq, hd⟩
  have halt : hexagonAltitude (ℓ₁ / 2) (ℓ₂ / 2) (ℓ₃ / 2) ≤ hyperboloidDist p q :=
    hexagonAltitude_le_hyperboloidDist (ℓ₂ / 2) (half_pos h₁).ne' (half_pos h₃).ne' hcuff hq
  linarith [collarHalfWidth_lt_hexagonAltitude h₁ ℓ₂ ℓ₃]

/-- **Keen–Halpern–Buser Hyperbolic Collar Lemma**: bundles the collar half-width relation
`sinh (ℓ₁ / 2) * sinh (w(ℓ₁)) = 1`, distinct-cuff collar separation, return-arc embeddedness,
and metric collar disjointness in the hyperboloid model. -/
theorem keenHalpern_hyperbolicCollar_widthArsinh {ℓ₁ ℓ₂ ℓ₃ : ℝ}
    (h₁ : 0 < ℓ₁) (h₂ : 0 < ℓ₂) (h₃ : 0 < ℓ₃) :
    0 < collarHalfWidth ℓ₁ ∧
      Real.sinh (ℓ₁ / 2) * Real.sinh (collarHalfWidth ℓ₁) = 1 ∧
      collarHalfWidth ℓ₁ + collarHalfWidth ℓ₂ < pantsSeamLength ℓ₁ ℓ₂ ℓ₃ ∧
      2 * collarHalfWidth ℓ₁ < pantsReturnArcLength ℓ₁ ℓ₂ ℓ₃ ∧
      Disjoint
        (hyperboloidCollar (hexagonSeamNormal (ℓ₁ / 2) (ℓ₂ / 2) (ℓ₃ / 2) 0) (collarHalfWidth ℓ₁))
        (hyperboloidCollar (hexagonSeamNormal (ℓ₁ / 2) (ℓ₂ / 2) (ℓ₃ / 2) 1)
          (collarHalfWidth ℓ₂)) ∧
      Disjoint
        (hyperboloidCollar (hexagonCuffNormal (ℓ₁ / 2) (ℓ₂ / 2) (ℓ₃ / 2) 0) (collarHalfWidth ℓ₁))
        (hyperboloidGeodesic (hexagonSeamNormal (ℓ₁ / 2) (ℓ₂ / 2) (ℓ₃ / 2) 0)) :=
  ⟨collarHalfWidth_pos h₁, sinh_mul_sinh_collarHalfWidth h₁,
    collarHalfWidth_add_lt_pantsSeamLength h₁ h₂ h₃,
    two_mul_collarHalfWidth_lt_pantsReturnArcLength h₁ ℓ₂ ℓ₃,
    disjoint_hyperboloidCollar_seamNormal_zero_one h₁ h₂ h₃,
    disjoint_hyperboloidCollar_cuffNormal_zero_seamNormal_zero h₁ h₃⟩

/-- **Intersecting geodesics inequality**: if `2 * collarHalfWidth ℓα ≤ ℓβ` for `0 < ℓα`, then
`1 ≤ sinh (ℓα / 2) * sinh (ℓβ / 2)`. -/
theorem intersectingGeodesics_sinhProduct_geOne {ℓα ℓβ : ℝ}
    (hα : 0 < ℓα) (hcross : 2 * collarHalfWidth ℓα ≤ ℓβ) :
    1 ≤ Real.sinh (ℓα / 2) * Real.sinh (ℓβ / 2) := by
  have hsα : 0 < Real.sinh (ℓα / 2) := Real.sinh_pos_iff.mpr (half_pos hα)
  rw [← sinh_mul_sinh_collarHalfWidth hα]
  exact mul_le_mul_of_nonneg_left (Real.sinh_le_sinh.mpr (by linarith)) hsα.le

/-- Strict intersecting geodesics inequality under `2 * collarHalfWidth ℓα < ℓβ`. -/
theorem intersectingGeodesics_sinhProduct_gtOne {ℓα ℓβ : ℝ}
    (hα : 0 < ℓα) (hcross : 2 * collarHalfWidth ℓα < ℓβ) :
    1 < Real.sinh (ℓα / 2) * Real.sinh (ℓβ / 2) := by
  have hsα : 0 < Real.sinh (ℓα / 2) := Real.sinh_pos_iff.mpr (half_pos hα)
  rw [← sinh_mul_sinh_collarHalfWidth hα]
  exact mul_lt_mul_of_pos_left (Real.sinh_lt_sinh.mpr (by linarith)) hsα

/-- Multi-crossing collar bound for `k ≥ 1` crossings (`2 * k * collarHalfWidth ℓα ≤ ℓβ`). -/
theorem intersectingGeodesics_multiCrossing_sinhProduct_geOne {ℓα ℓβ : ℝ} {k : ℕ}
    (hα : 0 < ℓα) (hk : 1 ≤ k) (hcross : 2 * (k : ℝ) * collarHalfWidth ℓα ≤ ℓβ) :
    1 ≤ Real.sinh (ℓα / 2) * Real.sinh (ℓβ / (2 * (k : ℝ))) := by
  have hsα : 0 < Real.sinh (ℓα / 2) := Real.sinh_pos_iff.mpr (half_pos hα)
  have hdiv : collarHalfWidth ℓα ≤ ℓβ / (2 * (k : ℝ)) :=
    (le_div_iff₀ (by positivity)).mpr (by linarith)
  rw [← sinh_mul_sinh_collarHalfWidth hα]
  exact mul_le_mul_of_nonneg_left (Real.sinh_le_sinh.mpr hdiv) hsα.le

/-- Hyperboloid geometric form: `collarHalfWidth ℓα ≤ hyperboloidDist p q` implies
`1 ≤ sinh (ℓα / 2) * sinh (hyperboloidDist p q)`. -/
theorem hyperboloidDist_collar_sinhProduct_geOne {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {ℓα : ℝ} (hα : 0 < ℓα) {p q : hyperboloid E}
    (hd : collarHalfWidth ℓα ≤ hyperboloidDist p q) :
    1 ≤ Real.sinh (ℓα / 2) * Real.sinh (hyperboloidDist p q) := by
  have hsα : 0 < Real.sinh (ℓα / 2) := Real.sinh_pos_iff.mpr (half_pos hα)
  rw [← sinh_mul_sinh_collarHalfWidth hα]
  exact mul_le_mul_of_nonneg_left (Real.sinh_le_sinh.mpr hd) hsα.le

/-- **Hyperboloid outside-collar separation**: if `p₀ ∈ hyperboloidGeodesic n` and
`q ∉ hyperboloidCollar n (collarHalfWidth ℓα)` with `0 < ℓα`, then
`collarHalfWidth ℓα < hyperboloidDist p₀ q` and
`1 < sinh (ℓα / 2) * sinh (hyperboloidDist p₀ q)`. -/
theorem hyperboloidGeodesic_notMem_collar_sinhProduct_gtOne
    {n : ℝ × EuclideanSpace ℝ (Fin 2)} {ℓα : ℝ} (hα : 0 < ℓα)
    {p₀ q : hyperboloid (EuclideanSpace ℝ (Fin 2))} (hp₀ : p₀ ∈ hyperboloidGeodesic n)
    (hq : q ∉ hyperboloidCollar n (collarHalfWidth ℓα)) :
    collarHalfWidth ℓα < hyperboloidDist p₀ q ∧
      1 < Real.sinh (ℓα / 2) * Real.sinh (hyperboloidDist p₀ q) := by
  have hd : collarHalfWidth ℓα < hyperboloidDist p₀ q := by
    by_contra hle
    exact hq (mem_hyperboloidCollar.mpr ⟨p₀, hp₀, by rw [hyperboloidDist_comm]; linarith⟩)
  have hsα : 0 < Real.sinh (ℓα / 2) := Real.sinh_pos_iff.mpr (half_pos hα)
  refine ⟨hd, ?_⟩
  rw [← sinh_mul_sinh_collarHalfWidth hα]
  exact mul_lt_mul_of_pos_left (Real.sinh_lt_sinh.mpr hd) hsα

/-- **Hyperboloid collar-crossing inequality**: if `p₀ ∈ hyperboloidGeodesic n` and endpoints
`q₁, q₂ ∉ hyperboloidCollar n (collarHalfWidth ℓα)` satisfy
`hyperboloidDist p₀ q₁ + hyperboloidDist p₀ q₂ ≤ ℓβ` with `0 < ℓα`, then
`1 ≤ sinh (ℓα / 2) * sinh (ℓβ / 2)`. -/
theorem hyperboloidGeodesic_crossCollar_sinhProduct_geOne
    {n : ℝ × EuclideanSpace ℝ (Fin 2)} {ℓα ℓβ : ℝ} (hα : 0 < ℓα)
    {p₀ q₁ q₂ : hyperboloid (EuclideanSpace ℝ (Fin 2))} (hp₀ : p₀ ∈ hyperboloidGeodesic n)
    (hq₁ : q₁ ∉ hyperboloidCollar n (collarHalfWidth ℓα))
    (hq₂ : q₂ ∉ hyperboloidCollar n (collarHalfWidth ℓα))
    (hlen : hyperboloidDist p₀ q₁ + hyperboloidDist p₀ q₂ ≤ ℓβ) :
    1 ≤ Real.sinh (ℓα / 2) * Real.sinh (ℓβ / 2) := by
  have h1 := (hyperboloidGeodesic_notMem_collar_sinhProduct_gtOne hα hp₀ hq₁).1
  have h2 := (hyperboloidGeodesic_notMem_collar_sinhProduct_gtOne hα hp₀ hq₂).1
  exact intersectingGeodesics_sinhProduct_geOne hα (by linarith)

end CollarLemma

/-! ### Section 3: Bowditch–McShane Identity on Once-Punctured Hyperbolic Tori -/

section BowditchMcShane

/-- Reduced **Fricke–Markoff triple** `(x, y, z)` of a simple ideal-triangle triple on a
hyperbolic once-punctured torus. -/
structure FrickeMarkoffTriple where
  /-- First geodesic trace. -/
  x : ℝ
  /-- Second geodesic trace. -/
  y : ℝ
  /-- Third geodesic trace. -/
  z : ℝ
  /-- Positivity of `x`. -/
  hx : 0 < x
  /-- Positivity of `y`. -/
  hy : 0 < y
  /-- Positivity of `z`. -/
  hz : 0 < z
  /-- Markoff cubic relation `x^2 + y^2 + z^2 = x * y * z`. -/
  markoffEq : x ^ 2 + y ^ 2 + z ^ 2 = x * y * z
  /-- Root reduction `2 * z ≤ x * y`. -/
  hxy : 2 * z ≤ x * y
  /-- Root reduction `2 * x ≤ y * z`. -/
  hyz : 2 * x ≤ y * z
  /-- Root reduction `2 * y ≤ z * x`. -/
  hzx : 2 * y ≤ z * x

private lemma two_lt_of_markoffEq {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (heq : a ^ 2 + b ^ 2 + c ^ 2 = a * b * c) : 2 < a := by
  by_contra hle
  have : a ≤ 2 := not_lt.mp hle
  have : 0 < b * c := mul_pos hb hc
  have : 0 < (b - c) ^ 2 + a ^ 2 := by positivity
  nlinarith

/-- Lower bound `2 < T.x` for any `FrickeMarkoffTriple`. -/
theorem FrickeMarkoffTriple.two_lt_x (T : FrickeMarkoffTriple) : 2 < T.x :=
  two_lt_of_markoffEq T.hx T.hy T.hz T.markoffEq

/-- Lower bound `2 < T.y` for any `FrickeMarkoffTriple`. -/
theorem FrickeMarkoffTriple.two_lt_y (T : FrickeMarkoffTriple) : 2 < T.y :=
  two_lt_of_markoffEq T.hy T.hx T.hz (by linear_combination T.markoffEq)

/-- Lower bound `2 < T.z` for any `FrickeMarkoffTriple`. -/
theorem FrickeMarkoffTriple.two_lt_z (T : FrickeMarkoffTriple) : 2 < T.z :=
  two_lt_of_markoffEq T.hz T.hx T.hy (by linear_combination T.markoffEq)

/-- Minimum root trace `min x (min y z)` of a `FrickeMarkoffTriple`. -/
def FrickeMarkoffTriple.minTrace (T : FrickeMarkoffTriple) : ℝ := min T.x (min T.y T.z)

/-- Definitional unfolding of `FrickeMarkoffTriple.minTrace`. -/
theorem FrickeMarkoffTriple.minTrace_def (T : FrickeMarkoffTriple) :
    T.minTrace = min T.x (min T.y T.z) := by unfold FrickeMarkoffTriple.minTrace; rfl

/-- Strict bound `2 < T.minTrace`. -/
theorem FrickeMarkoffTriple.two_lt_minTrace (T : FrickeMarkoffTriple) : 2 < T.minTrace := by
  rw [FrickeMarkoffTriple.minTrace_def]; exact lt_min T.two_lt_x (lt_min T.two_lt_y T.two_lt_z)

/-- Component bound `T.minTrace ≤ T.x`. -/
theorem FrickeMarkoffTriple.minTrace_le_x (T : FrickeMarkoffTriple) : T.minTrace ≤ T.x := by
  rw [FrickeMarkoffTriple.minTrace_def]; exact min_le_left _ _

/-- Component bound `T.minTrace ≤ T.y`. -/
theorem FrickeMarkoffTriple.minTrace_le_y (T : FrickeMarkoffTriple) : T.minTrace ≤ T.y := by
  rw [FrickeMarkoffTriple.minTrace_def]; exact le_trans (min_le_right _ _) (min_le_left _ _)

/-- Component bound `T.minTrace ≤ T.z`. -/
theorem FrickeMarkoffTriple.minTrace_le_z (T : FrickeMarkoffTriple) : T.minTrace ≤ T.z := by
  rw [FrickeMarkoffTriple.minTrace_def]; exact le_trans (min_le_right _ _) (min_le_right _ _)

/-- Rescaling any `v ∈ TauCeti.positiveMarkoffTriples` by `3` solves `x^2 + y^2 + z^2 = xyz`. -/
theorem rescaled_positiveMarkoffTriple_markoffEq {v : Fin 3 → ℤ}
    (hv : v ∈ TauCeti.positiveMarkoffTriples) :
    (3 * (v 0 : ℝ)) ^ 2 + (3 * (v 1 : ℝ)) ^ 2 + (3 * (v 2 : ℝ)) ^ 2 =
      (3 * (v 0 : ℝ)) * (3 * (v 1 : ℝ)) * (3 * (v 2 : ℝ)) := by
  have hm := TauCeti.mem_markoffSet.mp ((TauCeti.mem_positiveMarkoffTriples.mp hv).1)
  have hcast : ((v 0 : ℝ) ^ 2 + (v 1 : ℝ) ^ 2 + (v 2 : ℝ) ^ 2) =
      3 * (v 0 : ℝ) * (v 1 : ℝ) * (v 2 : ℝ) := by exact_mod_cast hm
  linear_combination 9 * hcast

/-- The canonical **modular once-punctured torus** `FrickeMarkoffTriple` `(3, 3, 3)`. -/
def modularTorusTriple : FrickeMarkoffTriple :=
  { x := 3, y := 3, z := 3, hx := by norm_num, hy := by norm_num, hz := by norm_num,
    markoffEq := by norm_num, hxy := by norm_num, hyz := by norm_num, hzx := by norm_num }

/-- First coordinate of `modularTorusTriple`. -/
@[simp] theorem modularTorusTriple_x : modularTorusTriple.x = 3 := by unfold modularTorusTriple; rfl

/-- Second coordinate of `modularTorusTriple`. -/
@[simp] theorem modularTorusTriple_y : modularTorusTriple.y = 3 := by unfold modularTorusTriple; rfl

/-- Third coordinate of `modularTorusTriple`. -/
@[simp] theorem modularTorusTriple_z : modularTorusTriple.z = 3 := by unfold modularTorusTriple; rfl

/-- `(3, 3, 3)` is the `3`-rescaling of `(1, 1, 1) ∈ TauCeti.positiveMarkoffTriples`. -/
theorem modularTorusTriple_eq_rescaled_one :
    (modularTorusTriple.x, modularTorusTriple.y, modularTorusTriple.z) =
        (3 * ((1 : Fin 3 → ℤ) 0 : ℝ), 3 * ((1 : Fin 3 → ℤ) 1 : ℝ),
          3 * ((1 : Fin 3 → ℤ) 2 : ℝ)) ∧
      (1 : Fin 3 → ℤ) ∈ TauCeti.positiveMarkoffTriples :=
  ⟨by simp, TauCeti.one_mem_positiveMarkoffTriples⟩

/-- Concrete **non-symmetric** continuous `FrickeMarkoffTriple` witness `(4, 4, 8 - 4√2)`. -/
noncomputable def nonSymmetricTorusTriple : FrickeMarkoffTriple :=
  { x := 4, y := 4, z := 8 - 4 * Real.sqrt 2, hx := by norm_num, hy := by norm_num,
    hz := by nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num), Real.sqrt_nonneg 2],
    markoffEq := by linear_combination 16 * Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num),
    hxy := by linarith [Real.sqrt_nonneg 2],
    hyz := by nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num), Real.sqrt_nonneg 2],
    hzx := by nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num), Real.sqrt_nonneg 2] }

/-- First coordinate of `nonSymmetricTorusTriple`. -/
@[simp] theorem nonSymmetricTorusTriple_x : nonSymmetricTorusTriple.x = 4 := by
  unfold nonSymmetricTorusTriple; rfl

/-- Second coordinate of `nonSymmetricTorusTriple`. -/
@[simp] theorem nonSymmetricTorusTriple_y : nonSymmetricTorusTriple.y = 4 := by
  unfold nonSymmetricTorusTriple; rfl

/-- Third coordinate of `nonSymmetricTorusTriple`. -/
@[simp] theorem nonSymmetricTorusTriple_z :
    nonSymmetricTorusTriple.z = 8 - 4 * Real.sqrt 2 := by unfold nonSymmetricTorusTriple; rfl

/-- Non-symmetry witness: the first and third coordinates of `nonSymmetricTorusTriple` differ. -/
theorem nonSymmetricTorusTriple_x_ne_z : nonSymmetricTorusTriple.x ≠ nonSymmetricTorusTriple.z := by
  rw [nonSymmetricTorusTriple_x, nonSymmetricTorusTriple_z]
  intro h; nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]

/-- Hyperbolic geodesic length from trace `x > 2`: `ℓ(x) = 2 * arcosh (x / 2)`. -/
noncomputable def traceLength (x : ℝ) : ℝ := 2 * Real.arcosh (x / 2)

/-- Definitional unfolding of `traceLength`. -/
theorem traceLength_def (x : ℝ) : traceLength x = 2 * Real.arcosh (x / 2) := by
  unfold traceLength; rfl

/-- Positivity of `traceLength x` for `2 < x`. -/
theorem traceLength_pos {x : ℝ} (hx : 2 < x) : 0 < traceLength x := by
  rw [traceLength_def]; exact mul_pos two_pos (Real.arcosh_pos (by linarith))

/-- Algebraic McShane gap function `g(x) = (1 - √(1 - 4 / x^2)) / 2`. -/
noncomputable def mcShaneGap (x : ℝ) : ℝ := (1 - Real.sqrt (1 - 4 / x ^ 2)) / 2

/-- Definitional unfolding of `mcShaneGap`. -/
theorem mcShaneGap_def (x : ℝ) : mcShaneGap x = (1 - Real.sqrt (1 - 4 / x ^ 2)) / 2 := by
  unfold mcShaneGap; rfl

/-- **Exact McShane geometric identity**: `mcShaneGap x = (1 + exp (traceLength x))⁻¹` for
`2 < x`. -/
theorem mcShaneGap_eq_inv_one_add_exp_traceLength {x : ℝ} (hx : 2 < x) :
    mcShaneGap x = (1 + Real.exp (traceLength x))⁻¹ := by
  let a : ℝ := Real.arcosh (x / 2)
  have ha_pos : 0 < a := Real.arcosh_pos (by linarith)
  have hcosh : Real.cosh a = x / 2 := Real.cosh_arcosh (by linarith)
  have hsinh_pos : 0 < Real.sinh a := Real.sinh_pos_iff.mpr ha_pos
  have hcosh_pos : 0 < Real.cosh a := Real.cosh_pos a
  have hrad : 1 - 4 / x ^ 2 = (Real.sinh a / Real.cosh a) ^ 2 := by
    rw [show x = 2 * Real.cosh a by linarith]
    field_simp [hcosh_pos.ne']; linear_combination 4 * Real.cosh_sq_sub_sinh_sq a
  have hsqrt : Real.sqrt (1 - 4 / x ^ 2) = Real.sinh a / Real.cosh a := by
    rw [hrad, Real.sqrt_sq (div_nonneg hsinh_pos.le hcosh_pos.le)]
  let e : ℝ := Real.exp a
  have he_pos : 0 < e := Real.exp_pos a
  have hexp_2a : Real.exp (traceLength x) = e ^ 2 := by
    rw [show traceLength x = a + a by rw [traceLength_def]; ring, Real.exp_add]; ring
  have hratio : Real.sinh a / Real.cosh a = (e ^ 2 - 1) / (e ^ 2 + 1) := by
    rw [Real.sinh_eq, Real.cosh_eq, show Real.exp (-a) = e⁻¹ from Real.exp_neg a]
    change (e - e⁻¹) / 2 / ((e + e⁻¹) / 2) = (e ^ 2 - 1) / (e ^ 2 + 1); field_simp [he_pos.ne']
  rw [mcShaneGap_def, hsqrt, hratio, hexp_2a]
  have hden : e ^ 2 + 1 ≠ 0 := by positivity
  field_simp [hden]; ring

/-- Positivity of `mcShaneGap x` for `2 < x`. -/
theorem mcShaneGap_pos {x : ℝ} (hx : 2 < x) : 0 < mcShaneGap x := by
  rw [mcShaneGap_eq_inv_one_add_exp_traceLength hx]; positivity

/-- Quadratic identity `mcShaneGap x - mcShaneGap x ^ 2 = 1 / x ^ 2` for `2 < x`. -/
theorem mcShaneGap_sub_sq {x : ℝ} (hx : 2 < x) : mcShaneGap x - mcShaneGap x ^ 2 = 1 / x ^ 2 := by
  have hrad : 0 ≤ 1 - 4 / x ^ 2 := by rw [sub_nonneg, div_le_one (by positivity)]; nlinarith
  rw [mcShaneGap_def]; linear_combination -(Real.sq_sqrt hrad) / 4

/-- Canonical binary Markoff tree indexing all simple closed geodesics on a once-punctured
hyperbolic torus. -/
inductive MarkoffGeodesic : Type
  /-- One of the three root geodesics of the initial ideal triangulation. -/
  | root (i : Fin 3)
  /-- Descendant geodesic born at `(i, path)` in the binary Markoff tree. -/
  | branch (i : Fin 3) (path : List Bool)
  deriving DecidableEq, Repr

/-- Tree depth of a `MarkoffGeodesic`. -/
def MarkoffGeodesic.depth : MarkoffGeodesic → ℕ
  | .root _ => 0
  | .branch _ path => path.length + 1

/-- Depth of a root geodesic is `0`. -/
@[simp] theorem MarkoffGeodesic.depth_root (i : Fin 3) :
    (MarkoffGeodesic.root i).depth = 0 := by simp only [MarkoffGeodesic.depth]

/-- Depth of a branch geodesic is `path.length + 1`. -/
@[simp] theorem MarkoffGeodesic.depth_branch (i : Fin 3) (path : List Bool) :
    (MarkoffGeodesic.branch i path).depth = path.length + 1 := by simp only [MarkoffGeodesic.depth]

/-- Oriented descending root edges `(u, v, w)` of a `FrickeMarkoffTriple`. -/
def rootEdge (T : FrickeMarkoffTriple) : Fin 3 → ℝ × ℝ × ℝ
  | 0 => (T.y, T.z, T.x)
  | 1 => (T.z, T.x, T.y)
  | 2 => (T.x, T.y, T.z)

/-- Root edge at index `0`. -/
@[simp] theorem rootEdge_zero (T : FrickeMarkoffTriple) :
    rootEdge T 0 = (T.y, T.z, T.x) := by simp only [rootEdge]

/-- Root edge at index `1`. -/
@[simp] theorem rootEdge_one (T : FrickeMarkoffTriple) :
    rootEdge T 1 = (T.z, T.x, T.y) := by simp only [rootEdge]

/-- Root edge at index `2`. -/
@[simp] theorem rootEdge_two (T : FrickeMarkoffTriple) :
    rootEdge T 2 = (T.x, T.y, T.z) := by simp only [rootEdge]

/-- Left (`false`) and right (`true`) Vieta branching step on an oriented edge `(u, v, w)`. -/
def stepEdge (b : Bool) (e : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  if b then (e.1 * e.2.1 - e.2.2, e.2.1, e.1) else (e.1, e.1 * e.2.1 - e.2.2, e.2.1)

/-- Left child step `stepEdge false`. -/
@[simp] theorem stepEdge_false (e : ℝ × ℝ × ℝ) :
    stepEdge false e = (e.1, e.1 * e.2.1 - e.2.2, e.2.1) := by unfold stepEdge; rfl

/-- Right child step `stepEdge true`. -/
@[simp] theorem stepEdge_true (e : ℝ × ℝ × ℝ) :
    stepEdge true e = (e.1 * e.2.1 - e.2.2, e.2.1, e.1) := by unfold stepEdge; rfl

/-- Oriented descending edge triple `(u, v, w)` at `(i, path)`. -/
def edgeTriple (T : FrickeMarkoffTriple) (i : Fin 3) : List Bool → ℝ × ℝ × ℝ
  | [] => rootEdge T i
  | b :: path => stepEdge b (edgeTriple T i path)

/-- Base equation of `edgeTriple` at `[]`. -/
@[simp] theorem edgeTriple_nil (T : FrickeMarkoffTriple) (i : Fin 3) :
    edgeTriple T i [] = rootEdge T i := by simp only [edgeTriple]

/-- Step equation of `edgeTriple` at `b :: path`. -/
@[simp] theorem edgeTriple_cons (T : FrickeMarkoffTriple) (i : Fin 3) (b : Bool)
    (path : List Bool) :
    edgeTriple T i (b :: path) = stepEdge b (edgeTriple T i path) := by simp only [edgeTriple]

/-- Trace of the simple closed geodesic `γ : MarkoffGeodesic` in `T`. -/
def FrickeMarkoffTriple.geodesicTrace (T : FrickeMarkoffTriple) : MarkoffGeodesic → ℝ
  | .root 0 => T.x
  | .root 1 => T.y
  | .root 2 => T.z
  | .branch i path => let e := edgeTriple T i path; e.1 * e.2.1 - e.2.2

/-- Trace at `root 0`. -/
@[simp] theorem FrickeMarkoffTriple.geodesicTrace_root_zero (T : FrickeMarkoffTriple) :
    T.geodesicTrace (.root 0) = T.x := by simp only [FrickeMarkoffTriple.geodesicTrace]

/-- Trace at `root 1`. -/
@[simp] theorem FrickeMarkoffTriple.geodesicTrace_root_one (T : FrickeMarkoffTriple) :
    T.geodesicTrace (.root 1) = T.y := by simp only [FrickeMarkoffTriple.geodesicTrace]

/-- Trace at `root 2`. -/
@[simp] theorem FrickeMarkoffTriple.geodesicTrace_root_two (T : FrickeMarkoffTriple) :
    T.geodesicTrace (.root 2) = T.z := by simp only [FrickeMarkoffTriple.geodesicTrace]

/-- Trace at `branch i path`. -/
@[simp] theorem FrickeMarkoffTriple.geodesicTrace_branch (T : FrickeMarkoffTriple)
    (i : Fin 3) (path : List Bool) :
    T.geodesicTrace (.branch i path) =
      (edgeTriple T i path).1 * (edgeTriple T i path).2.1 - (edgeTriple T i path).2.2 := by
  simp only [FrickeMarkoffTriple.geodesicTrace]

/-- Bowditch edge weight `w / (u * v)`. -/
noncomputable def bowditchWeight (u v w : ℝ) : ℝ := w / (u * v)

/-- Definitional unfolding of `bowditchWeight`. -/
theorem bowditchWeight_def (u v w : ℝ) : bowditchWeight u v w = w / (u * v) := by
  unfold bowditchWeight; rfl

private lemma stepEdge_invariants {m u v w : ℝ} (hm : 2 < m)
    (heq : u ^ 2 + v ^ 2 + w ^ 2 = u * v * w) (hu : m ≤ u) (hv : m ≤ v) (hw : 2 < w)
    (hred : 2 * w ≤ u * v) (b : Bool) :
    let e := stepEdge b (u, v, w)
    e.1 ^ 2 + e.2.1 ^ 2 + e.2.2 ^ 2 = e.1 * e.2.1 * e.2.2 ∧
      m ≤ e.1 ∧ m ≤ e.2.1 ∧ 2 < e.2.2 ∧ 2 * e.2.2 ≤ e.1 * e.2.1 ∧
      (m / 2) * (u * v) ≤ e.1 * e.2.1 := by
  have : u * v / 2 ≤ u * v - w := by linarith
  have hw'_ge_m : m ≤ u * v - w := by nlinarith
  have hu2 : 2 < u := lt_of_lt_of_le hm hu
  have hv2 : 2 < v := lt_of_lt_of_le hm hv
  cases b
  · rw [stepEdge_false]; dsimp only
    have : 2 ≤ u ^ 2 / 2 := by nlinarith
    exact ⟨by linear_combination heq, hu, hw'_ge_m, hv2, by nlinarith, by nlinarith⟩
  · rw [stepEdge_true]; dsimp only
    have : 2 ≤ v ^ 2 / 2 := by nlinarith
    exact ⟨by linear_combination heq, hw'_ge_m, hv, hu2, by nlinarith, by nlinarith⟩

private lemma edgeTriple_invariants (T : FrickeMarkoffTriple) (i : Fin 3) (path : List Bool) :
    let e := edgeTriple T i path
    e.1 ^ 2 + e.2.1 ^ 2 + e.2.2 ^ 2 = e.1 * e.2.1 * e.2.2 ∧
      T.minTrace ≤ e.1 ∧ T.minTrace ≤ e.2.1 ∧ 2 < e.2.2 ∧ 2 * e.2.2 ≤ e.1 * e.2.1 ∧
      (T.minTrace / 2) ^ path.length * T.minTrace ^ 2 ≤ e.1 * e.2.1 := by
  induction path with
  | nil =>
    have hi : i = 0 ∨ i = 1 ∨ i = 2 := by fin_cases i <;> simp
    rcases hi with rfl | rfl | rfl
    · rw [edgeTriple_nil, rootEdge_zero]; dsimp only
      refine ⟨by linear_combination T.markoffEq, T.minTrace_le_y, T.minTrace_le_z,
        T.two_lt_x, T.hyz, ?_⟩
      simp only [List.length_nil, pow_zero, one_mul]
      nlinarith [T.minTrace_le_y, T.minTrace_le_z, T.two_lt_minTrace]
    · rw [edgeTriple_nil, rootEdge_one]; dsimp only
      refine ⟨by linear_combination T.markoffEq, T.minTrace_le_z, T.minTrace_le_x,
        T.two_lt_y, T.hzx, ?_⟩
      simp only [List.length_nil, pow_zero, one_mul]
      nlinarith [T.minTrace_le_z, T.minTrace_le_x, T.two_lt_minTrace]
    · rw [edgeTriple_nil, rootEdge_two]; dsimp only
      refine ⟨by linear_combination T.markoffEq, T.minTrace_le_x, T.minTrace_le_y,
        T.two_lt_z, T.hxy, ?_⟩
      simp only [List.length_nil, pow_zero, one_mul]
      nlinarith [T.minTrace_le_x, T.minTrace_le_y, T.two_lt_minTrace]
  | cons b path ih =>
    rcases ih with ⟨heq, hu, hv, hw, hred, hprod⟩
    rcases stepEdge_invariants T.two_lt_minTrace heq hu hv hw hred b with
      ⟨heq', hu', hv', hw', hred', hprod'⟩
    rw [edgeTriple_cons]; dsimp only
    refine ⟨heq', hu', hv', hw', hred', ?_⟩
    rw [List.length_cons, pow_succ']
    have hmul : (T.minTrace / 2) * ((T.minTrace / 2) ^ path.length * T.minTrace ^ 2) ≤
        (T.minTrace / 2) * ((edgeTriple T i path).1 * (edgeTriple T i path).2.1) :=
      mul_le_mul_of_nonneg_left hprod (by linarith [T.two_lt_minTrace])
    linarith [mul_assoc (T.minTrace / 2) ((T.minTrace / 2) ^ path.length) (T.minTrace ^ 2)]

/-- Every geodesic in the Markoff tree has trace strictly greater than `2`. -/
theorem FrickeMarkoffTriple.two_lt_geodesicTrace (T : FrickeMarkoffTriple) (γ : MarkoffGeodesic) :
    2 < T.geodesicTrace γ := by
  cases γ with
  | root i =>
    fin_cases i
    · exact T.two_lt_x
    · exact T.two_lt_y
    · exact T.two_lt_z
  | branch i path =>
    rcases edgeTriple_invariants T i path with ⟨_, hu, hv, _, hred, _⟩
    have : 2 < (edgeTriple T i path).1 := lt_of_lt_of_le T.two_lt_minTrace hu
    have : 2 < (edgeTriple T i path).2.1 := lt_of_lt_of_le T.two_lt_minTrace hv
    rw [FrickeMarkoffTriple.geodesicTrace_branch]; nlinarith

private lemma bowditchWeight_split {u v w : ℝ} (hu : 0 < u) (hv : 0 < v)
    (heq : u ^ 2 + v ^ 2 + w ^ 2 = u * v * w) (hw' : u * v - w ≠ 0) :
    bowditchWeight u (u * v - w) v + bowditchWeight (u * v - w) v u = bowditchWeight u v w := by
  rw [bowditchWeight_def, bowditchWeight_def, bowditchWeight_def]
  have huv_sq : u ^ 2 + v ^ 2 = w * (u * v - w) := by linarith
  calc v / (u * (u * v - w)) + u / ((u * v - w) * v)
      = (u ^ 2 + v ^ 2) / (u * v * (u * v - w)) := by field_simp [hu.ne', hv.ne', hw']; ring
    _ = (w * (u * v - w)) / (u * v * (u * v - w)) := by rw [huv_sq]
    _ = w / (u * v) := by field_simp [hu.ne', hv.ne', hw']

private lemma sqrt_gap_algebra {A B C D : ℝ} (hA : 0 < A) (hB : 0 < B) (hC : 0 ≤ C) (hD : 0 < D)
    (hsum : A ^ 2 + B ^ 2 = 1 + C ^ 2) (hprod : (A * B) ^ 2 = C ^ 2 + D ^ 2) :
    0 < A + B - C - 1 ∧ A + B - C - 1 ≤ D := by
  have hC_lt_AB : C < A * B := (sq_lt_sq₀ hC (mul_pos hA hB).le).mp (by linarith [sq_pos_of_pos hD])
  have hCD : 0 ≤ 2 * C * D := by positivity
  have hAB_le_CD : A * B ≤ C + D :=
    (sq_le_sq₀ (mul_pos hA hB).le (by positivity)).mp (by linarith [hprod])
  have hsq_diff : (A + B) ^ 2 - (C + 1) ^ 2 = 2 * (A * B - C) := by linear_combination hsum
  have hAB_gt_C1 : C + 1 < A + B :=
    (sq_lt_sq₀ (by linarith) (by linarith)).mp (by linarith [hsq_diff])
  refine ⟨by linarith, ?_⟩
  have hprod_le : 2 * (A + B - C - 1) ≤ (A + B - C - 1) * (A + B + C + 1) := by nlinarith
  have : (A + B - C - 1) * (A + B + C + 1) = (A + B) ^ 2 - (C + 1) ^ 2 := by ring
  linarith

/-- **Bowditch leaf discrepancy bound**:
`0 < bowditchWeight u v w - (mcShaneGap u + mcShaneGap v) ≤ 2 / (u * v)`. -/
theorem bowditchWeight_sub_mcShaneGap_bounds {u v w : ℝ}
    (hu : 2 < u) (hv : 2 < v)
    (heq : u ^ 2 + v ^ 2 + w ^ 2 = u * v * w) (hred : 2 * w ≤ u * v) :
    0 < bowditchWeight u v w - (mcShaneGap u + mcShaneGap v) ∧
      bowditchWeight u v w - (mcShaneGap u + mcShaneGap v) ≤ 2 / (u * v) := by
  have hu_pos : 0 < u := by linarith
  have hv_pos : 0 < v := by linarith
  have huv_pos : 0 < u * v := mul_pos hu_pos hv_pos
  have hp_lt : 4 / u ^ 2 < 1 := by rw [div_lt_one (by positivity)]; nlinarith
  have hq_lt : 4 / v ^ 2 < 1 := by rw [div_lt_one (by positivity)]; nlinarith
  have hdisc : 0 ≤ u ^ 2 * v ^ 2 - 4 * (u ^ 2 + v ^ 2) := by
    have : 0 ≤ (u * v - 2 * w) ^ 2 := sq_nonneg _; nlinarith [heq]
  have hpq_le : 4 / u ^ 2 + 4 / v ^ 2 ≤ 1 := by
    rw [div_add_div _ _ (pow_ne_zero 2 hu_pos.ne') (pow_ne_zero 2 hv_pos.ne'),
      div_le_one (by positivity)]
    linarith
  have hA_sq : Real.sqrt (1 - 4 / u ^ 2) ^ 2 = 1 - 4 / u ^ 2 := Real.sq_sqrt (by linarith)
  have hB_sq : Real.sqrt (1 - 4 / v ^ 2) ^ 2 = 1 - 4 / v ^ 2 := Real.sq_sqrt (by linarith)
  have hC_sq : Real.sqrt (1 - 4 / u ^ 2 - 4 / v ^ 2) ^ 2 = 1 - 4 / u ^ 2 - 4 / v ^ 2 :=
    Real.sq_sqrt (by linarith)
  have hprod : (Real.sqrt (1 - 4 / u ^ 2) * Real.sqrt (1 - 4 / v ^ 2)) ^ 2 =
      Real.sqrt (1 - 4 / u ^ 2 - 4 / v ^ 2) ^ 2 + (4 / (u * v)) ^ 2 := by
    rw [mul_pow, hA_sq, hB_sq, hC_sq]; field_simp [hu_pos.ne', hv_pos.ne']; ring
  obtain ⟨hpos, hle⟩ := sqrt_gap_algebra
    (Real.sqrt_pos.mpr (by linarith)) (Real.sqrt_pos.mpr (by linarith))
    (Real.sqrt_nonneg _) (by positivity) (by linarith) hprod
  have hC_eq : u * v - 2 * w = u * v * Real.sqrt (1 - 4 / u ^ 2 - 4 / v ^ 2) := by
    have hsq_eq : (u * v - 2 * w) ^ 2 =
        (u * v * Real.sqrt (1 - 4 / u ^ 2 - 4 / v ^ 2)) ^ 2 := by
      rw [mul_pow, hC_sq]
      have he1 : (u * v) ^ 2 * (1 - 4 / u ^ 2 - 4 / v ^ 2) =
          u ^ 2 * v ^ 2 - 4 * (u ^ 2 + v ^ 2) := by field_simp [hu_pos.ne', hv_pos.ne']; ring
      have : (u * v - 2 * w) ^ 2 = u ^ 2 * v ^ 2 - 4 * (u ^ 2 + v ^ 2) := by
        linear_combination 4 * heq
      linarith
    exact (sq_eq_sq₀ (by linarith) (mul_nonneg huv_pos.le (Real.sqrt_nonneg _))).mp hsq_eq
  have hw_eq : bowditchWeight u v w = (1 - Real.sqrt (1 - 4 / u ^ 2 - 4 / v ^ 2)) / 2 := by
    rw [bowditchWeight_def]
    calc w / (u * v) = (u * v - (u * v - 2 * w)) / (2 * (u * v)) := by
          field_simp [huv_pos.ne']; ring
      _ = (u * v - u * v * Real.sqrt (1 - 4 / u ^ 2 - 4 / v ^ 2)) / (2 * (u * v)) := by
          rw [hC_eq]
      _ = (1 - Real.sqrt (1 - 4 / u ^ 2 - 4 / v ^ 2)) / 2 := by field_simp [huv_pos.ne']
  have hdiff : bowditchWeight u v w - (mcShaneGap u + mcShaneGap v) =
      (Real.sqrt (1 - 4 / u ^ 2) + Real.sqrt (1 - 4 / v ^ 2) -
        Real.sqrt (1 - 4 / u ^ 2 - 4 / v ^ 2) - 1) / 2 := by
    rw [hw_eq, mcShaneGap_def, mcShaneGap_def]; ring
  rw [hdiff]
  exact ⟨by linarith, by linarith [show (4 / (u * v)) / 2 = 2 / (u * v) by ring]⟩

private def pathsOfLength : ℕ → Finset (List Bool)
  | 0 => {[]}
  | n + 1 => (pathsOfLength n).image (List.cons false) ∪
      (pathsOfLength n).image (List.cons true)

private lemma mem_pathsOfLength {n : ℕ} {p : List Bool} :
    p ∈ pathsOfLength n ↔ p.length = n := by
  induction n generalizing p with
  | zero => simp [pathsOfLength]
  | succ n ih =>
    rw [pathsOfLength, Finset.mem_union, Finset.mem_image, Finset.mem_image]
    cases p with
    | nil => simp
    | cons b q => cases b <;> simp [ih]

private lemma sum_pathsOfLength_succ {n : ℕ} (f : List Bool → ℝ) :
    ∑ p ∈ pathsOfLength (n + 1), f p =
      ∑ p ∈ pathsOfLength n, (f (false :: p) + f (true :: p)) := by
  rw [pathsOfLength, Finset.sum_union]
  · rw [Finset.sum_image, Finset.sum_image, ← Finset.sum_add_distrib]
    · intro p _ q _ h; exact (List.cons.inj h).2
    · intro p _ q _ h; exact (List.cons.inj h).2
  · rw [Finset.disjoint_left]
    intro p hp1 hp2
    rcases Finset.mem_image.mp hp1 with ⟨q₁, _, rfl⟩
    rcases Finset.mem_image.mp hp2 with ⟨q₂, _, h⟩; simp at h

private def leaves (n : ℕ) : Finset (Fin 3 × List Bool) := Finset.univ ×ˢ pathsOfLength n

private lemma sum_leaves_succ {n : ℕ} (f : Fin 3 × List Bool → ℝ) :
    ∑ e ∈ leaves (n + 1), f e =
      ∑ e ∈ leaves n, (f (e.1, false :: e.2) + f (e.1, true :: e.2)) := by
  simp only [leaves, Finset.sum_product]; simp_rw [sum_pathsOfLength_succ]

private def nodesUpTo : ℕ → Finset MarkoffGeodesic
  | 0 => Finset.univ.image MarkoffGeodesic.root
  | n + 1 => nodesUpTo n ∪ (leaves n).image (fun e ↦ MarkoffGeodesic.branch e.1 e.2)

private lemma depth_le_of_mem_nodesUpTo {n : ℕ} {γ : MarkoffGeodesic}
    (h : γ ∈ nodesUpTo n) : γ.depth ≤ n := by
  induction n generalizing γ with
  | zero => rw [nodesUpTo, Finset.mem_image] at h; rcases h with ⟨i, _, rfl⟩; simp
  | succ n ih =>
    rw [nodesUpTo, Finset.mem_union] at h
    rcases h with h1 | h2
    · exact Nat.le_succ_of_le (ih h1)
    · rw [Finset.mem_image] at h2; rcases h2 with ⟨e, he, rfl⟩
      rw [leaves, Finset.mem_product] at he; simp [mem_pathsOfLength.mp he.2]

private lemma mem_nodesUpTo_of_depth_le {n : ℕ} {γ : MarkoffGeodesic}
    (h : γ.depth ≤ n) : γ ∈ nodesUpTo n := by
  induction n generalizing γ with
  | zero =>
    cases γ with
    | root i => rw [nodesUpTo, Finset.mem_image]; exact ⟨i, Finset.mem_univ i, rfl⟩
    | branch i p => simp at h
  | succ n ih =>
    rcases Nat.lt_or_eq_of_le h with hlt | heq
    · exact Finset.mem_union_left _ (ih (Nat.lt_succ_iff.mp hlt))
    · cases γ with
      | root i => exact Finset.mem_union_left _ (ih (by simp))
      | branch i p =>
        rw [MarkoffGeodesic.depth_branch] at heq
        rw [nodesUpTo, Finset.mem_union, Finset.mem_image]; right
        exact ⟨(i, p), Finset.mem_product.mpr ⟨Finset.mem_univ i,
          mem_pathsOfLength.mpr (Nat.succ.inj heq)⟩, rfl⟩

private lemma sum_nodesUpTo_succ {n : ℕ} (f : MarkoffGeodesic → ℝ) :
    ∑ γ ∈ nodesUpTo (n + 1), f γ =
      ∑ γ ∈ nodesUpTo n, f γ + ∑ e ∈ leaves n, f (MarkoffGeodesic.branch e.1 e.2) := by
  rw [nodesUpTo, Finset.sum_union, Finset.sum_image]
  · intro e₁ _ e₂ _ h; injection h with h1 h2; exact Prod.ext h1 h2
  · rw [Finset.disjoint_left]
    intro γ h1 h2
    have hd1 := depth_le_of_mem_nodesUpTo h1
    rw [Finset.mem_image] at h2; rcases h2 with ⟨e, he, rfl⟩
    rw [leaves, Finset.mem_product] at he
    have hp := mem_pathsOfLength.mp he.2
    rw [MarkoffGeodesic.depth_branch, hp] at hd1; omega

private lemma sum_leaves_bowditchWeight (T : FrickeMarkoffTriple) (N : ℕ) :
    ∑ e ∈ leaves N,
      bowditchWeight (edgeTriple T e.1 e.2).1 (edgeTriple T e.1 e.2).2.1
        (edgeTriple T e.1 e.2).2.2 = 1 := by
  induction N with
  | zero =>
    rw [leaves, pathsOfLength]
    have hprod : (Finset.univ ×ˢ ({[]} : Finset (List Bool)) : Finset (Fin 3 × List Bool)) =
        Finset.univ.image (fun i : Fin 3 ↦ (i, ([] : List Bool))) := by ext ⟨i, p⟩; simp
    rw [hprod, Finset.sum_image (fun i _ j _ h ↦ (Prod.ext_iff.mp h).1), Fin.sum_univ_three]
    simp only [edgeTriple_nil, rootEdge_zero, rootEdge_one, rootEdge_two, bowditchWeight_def]
    field_simp [T.hx.ne', T.hy.ne', T.hz.ne']; linear_combination T.markoffEq
  | succ N ih =>
    rw [sum_leaves_succ]
    have hstep : ∀ e ∈ leaves N,
        bowditchWeight (edgeTriple T e.1 (false :: e.2)).1
            (edgeTriple T e.1 (false :: e.2)).2.1
            (edgeTriple T e.1 (false :: e.2)).2.2 +
          bowditchWeight (edgeTriple T e.1 (true :: e.2)).1
            (edgeTriple T e.1 (true :: e.2)).2.1
            (edgeTriple T e.1 (true :: e.2)).2.2 =
          bowditchWeight (edgeTriple T e.1 e.2).1 (edgeTriple T e.1 e.2).2.1
            (edgeTriple T e.1 e.2).2.2 := by
      intro e _
      rcases edgeTriple_invariants T e.1 e.2 with ⟨heq, hu, hv, _, hred, _⟩
      have hm := T.two_lt_minTrace
      simp only [edgeTriple_cons, stepEdge_false, stepEdge_true]
      exact bowditchWeight_split (by linarith) (by linarith) heq (by nlinarith)
    rw [Finset.sum_congr rfl hstep, ih]

private lemma sum_leaves_mcShaneGap (T : FrickeMarkoffTriple) (N : ℕ) :
    ∑ e ∈ leaves N,
        (mcShaneGap (edgeTriple T e.1 e.2).1 + mcShaneGap (edgeTriple T e.1 e.2).2.1) =
      2 * ∑ γ ∈ nodesUpTo N, mcShaneGap (T.geodesicTrace γ) := by
  induction N with
  | zero =>
    rw [leaves, pathsOfLength]
    have hprod : (Finset.univ ×ˢ ({[]} : Finset (List Bool)) : Finset (Fin 3 × List Bool)) =
        Finset.univ.image (fun i : Fin 3 ↦ (i, ([] : List Bool))) := by ext ⟨i, p⟩; simp
    rw [hprod, Finset.sum_image (fun i _ j _ h ↦ (Prod.ext_iff.mp h).1), Fin.sum_univ_three]
    simp only [edgeTriple_nil, rootEdge_zero, rootEdge_one, rootEdge_two]
    rw [nodesUpTo, Finset.sum_image (fun i _ j _ h ↦ MarkoffGeodesic.root.inj h),
      Fin.sum_univ_three]
    simp only [FrickeMarkoffTriple.geodesicTrace_root_zero,
      FrickeMarkoffTriple.geodesicTrace_root_one, FrickeMarkoffTriple.geodesicTrace_root_two]
    ring
  | succ N ih =>
    rw [sum_leaves_succ, sum_nodesUpTo_succ]
    have hstep : ∀ e ∈ leaves N,
        (mcShaneGap (edgeTriple T e.1 (false :: e.2)).1 +
            mcShaneGap (edgeTriple T e.1 (false :: e.2)).2.1) +
          (mcShaneGap (edgeTriple T e.1 (true :: e.2)).1 +
            mcShaneGap (edgeTriple T e.1 (true :: e.2)).2.1) =
          (mcShaneGap (edgeTriple T e.1 e.2).1 + mcShaneGap (edgeTriple T e.1 e.2).2.1) +
            2 * mcShaneGap (T.geodesicTrace (.branch e.1 e.2)) := by
      intro e _
      simp only [edgeTriple_cons, stepEdge_false, stepEdge_true,
        FrickeMarkoffTriple.geodesicTrace_branch]
      ring
    rw [Finset.sum_congr rfl hstep, Finset.sum_add_distrib, ← Finset.mul_sum, ih]; ring

private noncomputable def leafInvProdSum (T : FrickeMarkoffTriple) (N : ℕ) : ℝ :=
  ∑ e ∈ leaves N, 1 / ((edgeTriple T e.1 e.2).1 * (edgeTriple T e.1 e.2).2.1)

private lemma leafInvProdSum_nonneg (T : FrickeMarkoffTriple) (N : ℕ) :
    0 ≤ leafInvProdSum T N := by
  refine Finset.sum_nonneg fun e _ ↦ ?_
  rcases edgeTriple_invariants T e.1 e.2 with ⟨_, hu, hv, _, _, _⟩
  have hm := T.two_lt_minTrace
  have h1 : 0 < (edgeTriple T e.1 e.2).1 := by linarith
  have h2 : 0 < (edgeTriple T e.1 e.2).2.1 := by linarith
  positivity

private lemma leafInvProdSum_contraction (T : FrickeMarkoffTriple) :
    ∃ (N₀ : ℕ) (θ : ℝ), 0 ≤ θ ∧ θ < 1 ∧
      ∀ N, N₀ ≤ N → leafInvProdSum T (N + 1) ≤ θ * leafInvProdSum T N := by
  let m : ℝ := T.minTrace
  have hm : 2 < m := T.two_lt_minTrace
  let V : ℝ := 4 * m / (m - 2)
  have hV_pos : 0 < V := by positivity
  let θ : ℝ := (m + 2) / (2 * m)
  have hθ_lt : θ < 1 := by dsimp [θ]; rw [div_lt_one (by positivity)]; linarith
  have htend : Tendsto (fun N : ℕ ↦ (m / 2) ^ N * m ^ 2) atTop atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt (by linarith)).atTop_mul_const (by positivity)
  obtain ⟨N₀, hN₀⟩ := Filter.tendsto_atTop_atTop.mp htend (V ^ 2 + 1)
  refine ⟨N₀, θ, by positivity, hθ_lt, fun N hN ↦ ?_⟩
  rw [leafInvProdSum, leafInvProdSum, sum_leaves_succ, Finset.mul_sum]
  refine Finset.sum_le_sum fun e he ↦ ?_
  have hlen : e.2.length = N := mem_pathsOfLength.mp (Finset.mem_product.mp he).2
  rcases edgeTriple_invariants T e.1 e.2 with ⟨_, hu, hv, _, hred, hprod⟩
  rw [hlen] at hprod
  let u := (edgeTriple T e.1 e.2).1
  let v := (edgeTriple T e.1 e.2).2.1
  let w := (edgeTriple T e.1 e.2).2.2
  let w' := u * v - w
  have hu_pos : 0 < u := by linarith
  have hv_pos : 0 < v := by linarith
  have hw'_ge : u * v / 2 ≤ w' := by dsimp [w']; linarith
  have hw'_pos : 0 < w' := by
    have : 0 < u * v / 2 := by positivity
    linarith
  have huv_gt_V2 : V ^ 2 < u * v := by
    have h1 := hN₀ N hN; change (m / 2) ^ N * m ^ 2 ≤ u * v at hprod; linarith
  have hmax : V < max u v := by
    by_contra hle
    have hle' : max u v ≤ V := not_lt.mp hle
    have huV : u ≤ V := le_trans (le_max_left _ _) hle'
    have hvV : v ≤ V := le_trans (le_max_right _ _) hle'
    have : u * v ≤ V ^ 2 := by nlinarith
    linarith
  have hmin : m ≤ min u v := le_min hu hv
  have hsum_inv : 2 / u + 2 / v = 2 / min u v + 2 / max u v := by
    rcases le_total u v with huv | hvu
    · rw [min_eq_left huv, max_eq_right huv]
    · rw [min_eq_right hvu, max_eq_left hvu, add_comm]
  have hbound_uv : 2 / u + 2 / v ≤ θ := by
    have h1 : 2 / min u v ≤ 2 / m := div_le_div_of_nonneg_left zero_le_two (by linarith) hmin
    have h2 : 2 / max u v ≤ 2 / V := div_le_div_of_nonneg_left zero_le_two hV_pos hmax.le
    have hV_eq : 2 / m + 2 / V = θ := by
      dsimp [V, θ]; field_simp [show m ≠ 0 by linarith, show m - 2 ≠ 0 by linarith]; ring
    linarith
  simp only [edgeTriple_cons, stepEdge_false, stepEdge_true]
  change 1 / (u * w') + 1 / (w' * v) ≤ θ * (1 / (u * v))
  have hid : 1 / (u * w') + 1 / (w' * v) = ((u + v) / w') * (1 / (u * v)) := by
    field_simp [hu_pos.ne', hv_pos.ne', hw'_pos.ne']; ring
  have hfrac : (u + v) / w' ≤ 2 / u + 2 / v := by
    have h1 : (u + v) / w' ≤ (u + v) / (u * v / 2) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) hw'_ge
    have h2 : (u + v) / (u * v / 2) = 2 / u + 2 / v := by
      field_simp [hu_pos.ne', hv_pos.ne']; ring
    linarith
  rw [hid]; exact mul_le_mul_of_nonneg_right (le_trans hfrac hbound_uv) (by positivity)

private lemma tendsto_leafInvProdSum_zero (T : FrickeMarkoffTriple) :
    Tendsto (leafInvProdSum T) atTop (𝓝 0) := by
  obtain ⟨N₀, θ, hθ_nn, hθ_lt, hstep⟩ := leafInvProdSum_contraction T
  have hiter : ∀ k : ℕ, leafInvProdSum T (N₀ + k) ≤ θ ^ k * leafInvProdSum T N₀ := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      calc leafInvProdSum T (N₀ + (k + 1)) = leafInvProdSum T ((N₀ + k) + 1) := by ring_nf
        _ ≤ θ * leafInvProdSum T (N₀ + k) := hstep (N₀ + k) (Nat.le_add_right N₀ k)
        _ ≤ θ * (θ ^ k * leafInvProdSum T N₀) := mul_le_mul_of_nonneg_left ih hθ_nn
        _ = θ ^ (k + 1) * leafInvProdSum T N₀ := by ring
  have hpow : Tendsto (fun k : ℕ ↦ θ ^ k * leafInvProdSum T N₀) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hθ_nn hθ_lt).mul_const
      (leafInvProdSum T N₀)
  have hshift : Tendsto (fun k : ℕ ↦ leafInvProdSum T (k + N₀)) atTop (𝓝 0) := by
    have h0 : Tendsto (fun k : ℕ ↦ leafInvProdSum T (N₀ + k)) atTop (𝓝 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hpow
        (fun k ↦ leafInvProdSum_nonneg T (N₀ + k)) hiter
    simpa only [add_comm N₀] using h0
  exact (tendsto_add_atTop_iff_nat N₀).mp hshift

/-- **Bowditch–McShane identity on once-punctured hyperbolic tori**: for every reduced
`FrickeMarkoffTriple`, `∑' γ : MarkoffGeodesic, (1 + exp (ℓ(γ)))⁻¹ = 1 / 2`. -/
theorem mcShaneIdentity_puncturedTorus_seriesOne (T : FrickeMarkoffTriple) :
    HasSum (fun γ : MarkoffGeodesic ↦ (1 + Real.exp (traceLength (T.geodesicTrace γ)))⁻¹)
        (1 / 2) ∧
      ∑' γ : MarkoffGeodesic, (1 + Real.exp (traceLength (T.geodesicTrace γ)))⁻¹ = 1 / 2 := by
  let f : MarkoffGeodesic → ℝ :=
    fun γ ↦ (1 + Real.exp (traceLength (T.geodesicTrace γ)))⁻¹
  have hf_eq : ∀ γ : MarkoffGeodesic, f γ = mcShaneGap (T.geodesicTrace γ) := fun γ ↦
    (mcShaneGap_eq_inv_one_add_exp_traceLength (T.two_lt_geodesicTrace γ)).symm
  have hf_nonneg : ∀ γ : MarkoffGeodesic, 0 ≤ f γ := fun γ ↦ by dsimp only [f]; positivity
  have hrem : ∀ N : ℕ,
      0 ≤ 1 - 2 * ∑ γ ∈ nodesUpTo N, f γ ∧
        1 - 2 * ∑ γ ∈ nodesUpTo N, f γ ≤ 2 * leafInvProdSum T N := by
    intro N
    rw [Finset.sum_congr rfl fun γ _ ↦ hf_eq γ]
    have hdiff : 1 - 2 * ∑ γ ∈ nodesUpTo N, mcShaneGap (T.geodesicTrace γ) =
        ∑ e ∈ leaves N,
          (bowditchWeight (edgeTriple T e.1 e.2).1 (edgeTriple T e.1 e.2).2.1
              (edgeTriple T e.1 e.2).2.2 -
            (mcShaneGap (edgeTriple T e.1 e.2).1 +
              mcShaneGap (edgeTriple T e.1 e.2).2.1)) := by
      rw [Finset.sum_sub_distrib, sum_leaves_bowditchWeight, sum_leaves_mcShaneGap]
    rw [hdiff]
    refine ⟨Finset.sum_nonneg fun e _ ↦ ?_, ?_⟩
    · rcases edgeTriple_invariants T e.1 e.2 with ⟨heq, hu, hv, _, hred, _⟩
      have hm := T.two_lt_minTrace
      exact (bowditchWeight_sub_mcShaneGap_bounds (by linarith) (by linarith) heq hred).1.le
    · rw [leafInvProdSum, Finset.mul_sum]
      refine Finset.sum_le_sum fun e _ ↦ ?_
      rcases edgeTriple_invariants T e.1 e.2 with ⟨heq, hu, hv, _, hred, _⟩
      have hm := T.two_lt_minTrace
      have hbd := (bowditchWeight_sub_mcShaneGap_bounds (by linarith) (by linarith) heq hred).2
      linarith [show 2 * (1 / ((edgeTriple T e.1 e.2).1 * (edgeTriple T e.1 e.2).2.1)) =
        2 / ((edgeTriple T e.1 e.2).1 * (edgeTriple T e.1 e.2).2.1) by ring]
  have htend_rem : Tendsto (fun N : ℕ ↦ 1 - 2 * ∑ γ ∈ nodesUpTo N, f γ) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa using (tendsto_leafInvProdSum_zero T).const_mul 2)
      (fun N ↦ (hrem N).1) (fun N ↦ (hrem N).2)
  have htend_sum : Tendsto (fun N : ℕ ↦ ∑ γ ∈ nodesUpTo N, f γ) atTop (𝓝 (1 / 2)) := by
    have hrec : (fun N : ℕ ↦ ∑ γ ∈ nodesUpTo N, f γ) =
        fun N ↦ (1 - (1 - 2 * ∑ γ ∈ nodesUpTo N, f γ)) / 2 := by ext N; ring
    rw [hrec]; simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub htend_rem).div_const 2
  have hs_le : ∀ s : Finset MarkoffGeodesic, ∑ γ ∈ s, f γ ≤ 1 / 2 := by
    intro s
    let N := s.sup MarkoffGeodesic.depth
    have hsub : s ⊆ nodesUpTo N := fun γ hγ ↦ mem_nodesUpTo_of_depth_le (Finset.le_sup hγ)
    have h1 := Finset.sum_le_sum_of_subset_of_nonneg hsub fun γ _ _ ↦ hf_nonneg γ
    linarith [(hrem N).1]
  have hsumm : Summable f := summable_of_sum_le hf_nonneg hs_le
  have htsum_eq : ∑' γ : MarkoffGeodesic, f γ = 1 / 2 :=
    le_antisymm (hsumm.tsum_le_of_sum_le hs_le)
      (le_of_tendsto htend_sum (Eventually.of_forall fun N ↦
        hsumm.sum_le_tsum (nodesUpTo N) fun γ _ ↦ hf_nonneg γ))
  exact ⟨htsum_eq ▸ hsumm.hasSum, htsum_eq⟩

/-- **McShane identity instantiated on the modular once-punctured torus** `(3, 3, 3)`. -/
theorem mcShaneIdentity_modularTorus_seriesOne :
    HasSum
        (fun γ : MarkoffGeodesic ↦
          (1 + Real.exp (traceLength (modularTorusTriple.geodesicTrace γ)))⁻¹)
        (1 / 2) ∧
      ∑' γ : MarkoffGeodesic,
          (1 + Real.exp (traceLength (modularTorusTriple.geodesicTrace γ)))⁻¹ = 1 / 2 :=
  mcShaneIdentity_puncturedTorus_seriesOne modularTorusTriple

/-- **McShane identity instantiated on the non-symmetric once-punctured torus**
`(4, 4, 8 - 4√2)`. -/
theorem mcShaneIdentity_nonSymmetricTorus_seriesOne :
    HasSum
        (fun γ : MarkoffGeodesic ↦
          (1 + Real.exp (traceLength (nonSymmetricTorusTriple.geodesicTrace γ)))⁻¹)
        (1 / 2) ∧
      ∑' γ : MarkoffGeodesic,
          (1 + Real.exp (traceLength (nonSymmetricTorusTriple.geodesicTrace γ)))⁻¹ = 1 / 2 :=
  mcShaneIdentity_puncturedTorus_seriesOne nonSymmetricTorusTriple

end BowditchMcShane

end PaperLib.LowDimTopology.Surface

end
