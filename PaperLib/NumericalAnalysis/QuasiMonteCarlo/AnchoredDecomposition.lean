module

public import PaperLib.NumericalAnalysis.QuasiMonteCarlo.UnanchoredSobolev
public import PaperLib.NumericalAnalysis.QuasiMonteCarlo.RandomShift
public import PaperLib.Probability.EmpiricalProcess.UniformCubeDiscrepancy
public import PaperLib.Probability.GaussianTail.QuantileBounds

import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Quasi-Monte Carlo Unit-Cube Integration, Coordinate Splicing, and Anchored Decompositions

This module develops unit-cube integration `QMC.cubeIntegral`, coordinate splicing `QMC.coordGlue`,
differential-form Hardy–Krause variation `QMC.hardyKrauseVariation`, oriented box integrals
`QMC.orientedBoxIntegral`, anchored integral extensions `QMC.anchoredExtension`, equal-weight
QMC and Cranley–Patterson random-shift estimators (`QMC.qmcEstimator`,
`ProbabilityTheory.uniformShift`, `QMC.rqmcShiftEstimator`, `QMC.integral_rqmcShiftEstimator`),
and the multidimensional anchored Fundamental Theorem of Calculus on `[0, 1]^s` under standard Lean
axioms.

## Main declarations

- `QMC.cubeIntegral`, `QMC.cubeIntegral_eq_setIntegral`, `QMC.cubeIntegral_const`:
  unit-cube integration against `ProbabilityTheory.uniformCubeMeasure s`.
- `QMC.qmcEstimator`, `QMC.qmcEstimator_const`, `ProbabilityTheory.uniformShift`,
  `ProbabilityTheory.uniformShift_mem_unitCube`, `ProbabilityTheory.measurable_uniformShift`,
  `ProbabilityTheory.measurePreserving_uniformShift`, `QMC.rqmcShiftEstimator`,
  `QMC.integral_rqmcShiftEstimator`: equal-weight QMC estimator, modulo-`1` Cranley–Patterson
  shift, and unbiasedness of the randomly shifted estimator.
- `QMC.coordGlue`, `QMC.measurePreserving_coordGlue_prod`,
  `QMC.integral_uniformCubeMeasure_coordGlue`: coordinate splicing and product-measure Fubini
  disintegration on `[0, 1]^s`.
- `QMC.firstOrderMultiIndex`, `QMC.subcubeIntegral`, `QMC.hardyKrauseVariation`,
  `QMC.orientedBoxIntegral`, `QMC.anchoredExtension`: first-order multi-indices, `1`-anchored
  subcube integrals, differential-form Hardy–Krause variation, oriented box integrals, and anchored
  integral extensions.
- `QMC.abs_orientedBoxIntegral_le`: modulus bound for oriented box integrals.
- `QMC.eq_anchoredExtension_of_isMixedSmooth`, `QMC.isMixedSmooth_of_contDiff`,
  `QMC.eq_anchoredExtension_of_contDiff`: multidimensional anchored Fundamental Theorem of
  Calculus on `[0, 1]^s`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set
open PaperLib.MeasureTheory
open scoped BigOperators Topology ContDiff

namespace ProbabilityTheory

/-- Coordinatewise modulo-`1` Cranley–Patterson shift `j ↦ Int.fract (x j + Δ j)`. -/
def uniformShift {s : ℕ} (x Δ : Fin s → ℝ) : Fin s → ℝ :=
  QMC.unitCubeShift x Δ

theorem uniformShift_def {s : ℕ} (x Δ : Fin s → ℝ) :
    uniformShift x Δ = fun j ↦ Int.fract (x j + Δ j) := by rfl

@[simp, grind =]
theorem uniformShift_apply {s : ℕ} (x Δ : Fin s → ℝ) (j : Fin s) :
    uniformShift x Δ j = Int.fract (x j + Δ j) := by rfl

/-- Every shifted point `uniformShift x Δ` lies in the half-open unit cube `[0, 1)^s`. -/
theorem uniformShift_mem_unitCube {s : ℕ} (x Δ : Fin s → ℝ) :
    uniformShift x Δ ∈ PaperLib.MeasureTheory.unitCube s :=
  PaperLib.MeasureTheory.mem_unitCube.mpr fun _ ↦ ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩

/-- `uniformShift x` is Borel measurable for every base point `x : Fin s → ℝ`. -/
@[fun_prop]
theorem measurable_uniformShift {s : ℕ} (x : Fin s → ℝ) : Measurable (uniformShift x) :=
  QMC.measurable_unitCubeShift x

/-- Random shifting by `uniformShift x` preserves `uniformCubeMeasure s`. -/
theorem measurePreserving_uniformShift (s : ℕ) (x : Fin s → ℝ) :
    MeasurePreserving (uniformShift x) (uniformCubeMeasure s) (uniformCubeMeasure s) := by
  have h1 : uniformCubeMeasure s = volume.restrict (QMC.unitCube s) := by
    rw [uniformCubeMeasure_eq_restrict_Icc]; congr 1; ext z
    simp [QMC.unitCube_def, Set.mem_Icc, Pi.le_def]
  rw [h1]
  exact QMC.measurePreserving_unitCubeShift x

end ProbabilityTheory

namespace QMC

/-! ### 1. Unit-Cube Integral and Quasi-Monte Carlo Estimators -/

/-- The integral of a real-valued function `g` on `Fin s → ℝ` against the uniform probability
measure `ProbabilityTheory.uniformCubeMeasure s` on `[0, 1]^s`. -/
noncomputable def cubeIntegral {s : ℕ} (g : (Fin s → ℝ) → ℝ) : ℝ :=
  ∫ t, g t ∂ProbabilityTheory.uniformCubeMeasure s

theorem cubeIntegral_def {s : ℕ} (g : (Fin s → ℝ) → ℝ) :
    cubeIntegral g = ∫ t, g t ∂ProbabilityTheory.uniformCubeMeasure s := by rfl

/-- `QMC.unitCube s` coincides with the coordinatewise order interval `Set.Icc 0 1`. -/
theorem unitCube_eq_Icc (s : ℕ) : unitCube s = Set.Icc (0 : Fin s → ℝ) 1 := by
  ext x; simp [unitCube_def, Set.mem_Icc, Pi.le_def]

/-- `ProbabilityTheory.uniformCubeMeasure s` equals Lebesgue measure restricted to
`QMC.unitCube s`. -/
theorem uniformCubeMeasure_eq_restrict_unitCube (s : ℕ) :
    ProbabilityTheory.uniformCubeMeasure s = volume.restrict (unitCube s) := by
  rw [ProbabilityTheory.uniformCubeMeasure_eq_restrict_Icc, unitCube_eq_Icc]

/-- `QMC.cubeIntegral g` equals the Lebesgue set integral of `g` over `QMC.unitCube s`. -/
theorem cubeIntegral_eq_setIntegral {s : ℕ} (g : (Fin s → ℝ) → ℝ) :
    cubeIntegral g = ∫ t in unitCube s, g t := by
  rw [cubeIntegral_def, uniformCubeMeasure_eq_restrict_unitCube]

/-- The unit-cube integral of a constant function equals that constant. -/
@[simp]
theorem cubeIntegral_const {s : ℕ} (c : ℝ) : cubeIntegral (fun _ : Fin s → ℝ ↦ c) = c := by
  rw [cubeIntegral_def, integral_const, probReal_univ, one_smul]

/-- Equal-weight `n`-point quasi-Monte Carlo quadrature estimator
`(1 / n) ∑_{i : Fin n} g (P i)`. -/
def qmcEstimator {s n : ℕ} (P : Fin n → Fin s → ℝ) (g : (Fin s → ℝ) → ℝ) : ℝ :=
  (n : ℝ)⁻¹ * ∑ i : Fin n, g (P i)

theorem qmcEstimator_def {s n : ℕ} (P : Fin n → Fin s → ℝ) (g : (Fin s → ℝ) → ℝ) :
    qmcEstimator P g = (n : ℝ)⁻¹ * ∑ i : Fin n, g (P i) := by rfl

@[simp, grind =]
theorem qmcEstimator_apply {s n : ℕ} (P : Fin n → Fin s → ℝ) (g : (Fin s → ℝ) → ℝ) :
    qmcEstimator P g = (n : ℝ)⁻¹ * ∑ i : Fin n, g (P i) := by rfl

/-- On any positive-length point tuple, `qmcEstimator P (fun _ ↦ c) = c`. -/
theorem qmcEstimator_const {s n : ℕ} (hn : 0 < n) (P : Fin n → Fin s → ℝ) (c : ℝ) :
    qmcEstimator P (fun _ ↦ c) = c := by
  rw [qmcEstimator_apply, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    inv_mul_cancel_left₀ (Nat.cast_ne_zero.mpr hn.ne')]

/-- Randomly shifted quasi-Monte Carlo estimator `qmcEstimator (fun i ↦ uniformShift (P i) Δ) g`. -/
def rqmcShiftEstimator {s n : ℕ} (P : Fin n → Fin s → ℝ) (g : (Fin s → ℝ) → ℝ)
    (Δ : Fin s → ℝ) : ℝ :=
  qmcEstimator (fun i ↦ ProbabilityTheory.uniformShift (P i) Δ) g

theorem rqmcShiftEstimator_def {s n : ℕ} (P : Fin n → Fin s → ℝ) (g : (Fin s → ℝ) → ℝ)
    (Δ : Fin s → ℝ) :
    rqmcShiftEstimator P g Δ =
      qmcEstimator (fun i ↦ ProbabilityTheory.uniformShift (P i) Δ) g := by rfl

@[simp, grind =]
theorem rqmcShiftEstimator_apply {s n : ℕ} (P : Fin n → Fin s → ℝ) (g : (Fin s → ℝ) → ℝ)
    (Δ : Fin s → ℝ) :
    rqmcShiftEstimator P g Δ =
      (n : ℝ)⁻¹ * ∑ i : Fin n, g (ProbabilityTheory.uniformShift (P i) Δ) := by rfl

/-- Unbiasedness of the Cranley–Patterson randomly shifted QMC estimator `rqmcShiftEstimator`. -/
theorem integral_rqmcShiftEstimator {s n : ℕ} (hn : 0 < n) (P : Fin n → Fin s → ℝ)
    {g : (Fin s → ℝ) → ℝ} (hg : Integrable g (ProbabilityTheory.uniformCubeMeasure s)) :
    ∫ Δ, rqmcShiftEstimator P g Δ ∂ProbabilityTheory.uniformCubeMeasure s = cubeIntegral g := by
  simp only [rqmcShiftEstimator_def, qmcEstimator_def]
  have hint : ∀ i : Fin n,
      Integrable (fun Δ ↦ g (ProbabilityTheory.uniformShift (P i) Δ))
        (ProbabilityTheory.uniformCubeMeasure s) := fun i ↦
    (ProbabilityTheory.measurePreserving_uniformShift s (P i)).integrable_comp_of_integrable hg
  rw [integral_const_mul, integral_finsetSum _ fun i _ ↦ hint i]
  have hterm : ∀ i : Fin n,
      (∫ Δ, g (ProbabilityTheory.uniformShift (P i) Δ)
        ∂ProbabilityTheory.uniformCubeMeasure s) = cubeIntegral g := fun i ↦ by
    have hmp := ProbabilityTheory.measurePreserving_uniformShift s (P i)
    have hm : AEStronglyMeasurable g
        ((ProbabilityTheory.uniformCubeMeasure s).map (ProbabilityTheory.uniformShift (P i))) := by
      rw [hmp.map_eq]; exact hg.aestronglyMeasurable
    calc
      ∫ Δ, g (ProbabilityTheory.uniformShift (P i) Δ) ∂ProbabilityTheory.uniformCubeMeasure s
        = ∫ y, g y ∂((ProbabilityTheory.uniformCubeMeasure s).map
            (ProbabilityTheory.uniformShift (P i))) :=
          (integral_map hmp.measurable.aemeasurable hm).symm
      _ = cubeIntegral g := by rw [hmp.map_eq, cubeIntegral_def]
  rw [Finset.sum_congr rfl fun i _ ↦ hterm i, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, inv_mul_cancel_left₀ (Nat.cast_ne_zero.mpr hn.ne')]

/-! ### 2. Coordinate Splicing, First-Order Multi-Indices, and Hardy–Krause Variation -/

/-- Splices coordinates from `z` on `u` and from `c` on `uᶜ`: `(coordGlue u z c) j` equals `z j`
for `j ∈ u` and `c j` for `j ∉ u`. -/
def coordGlue {s : ℕ} (u : Finset (Fin s)) (z c : Fin s → ℝ) : Fin s → ℝ :=
  fun j ↦ if j ∈ u then z j else c j

theorem coordGlue_def {s : ℕ} (u : Finset (Fin s)) (z c : Fin s → ℝ) :
    coordGlue u z c = fun j ↦ if j ∈ u then z j else c j := by rfl

@[simp, grind =]
theorem coordGlue_apply {s : ℕ} (u : Finset (Fin s)) (z c : Fin s → ℝ) (j : Fin s) :
    coordGlue u z c j = if j ∈ u then z j else c j := by rfl

@[simp, grind =]
theorem coordGlue_empty {s : ℕ} (z c : Fin s → ℝ) :
    coordGlue (∅ : Finset (Fin s)) z c = c := by ext j; simp

@[simp, grind =]
theorem coordGlue_univ {s : ℕ} (z c : Fin s → ℝ) :
    coordGlue (Finset.univ : Finset (Fin s)) z c = z := by ext j; simp

@[simp, grind =]
theorem coordGlue_self {s : ℕ} (u : Finset (Fin s)) (z : Fin s → ℝ) :
    coordGlue u z z = z := by ext j; simp

/-- Nested coordinate splicing along `v ⊆ u` associates as `coordGlue u (coordGlue v x y) c`. -/
theorem coordGlue_coordGlue_of_subset {s : ℕ} {v u : Finset (Fin s)} (hvu : v ⊆ u)
    (x y c : Fin s → ℝ) :
    coordGlue v x (coordGlue u y c) = coordGlue u (coordGlue v x y) c := by
  ext j
  by_cases hjv : j ∈ v
  · simp [hjv, hvu hjv]
  · by_cases hju : j ∈ u <;> simp [hjv, hju]

/-- Splicing two points in `unitCube s` remains in `unitCube s`. -/
theorem coordGlue_mem_unitCube {s : ℕ} {u : Finset (Fin s)} {z c : Fin s → ℝ}
    (hz : z ∈ unitCube s) (hc : c ∈ unitCube s) :
    coordGlue u z c ∈ unitCube s := by
  rw [unitCube_def] at hz hc ⊢
  intro j _; simp only [coordGlue_apply]; split_ifs <;> [exact hz j trivial; exact hc j trivial]

/-- Coordinate splicing `z ↦ coordGlue u z c` is Borel measurable. -/
@[fun_prop]
theorem measurable_coordGlue {s : ℕ} (u : Finset (Fin s)) (c : Fin s → ℝ) :
    Measurable (fun z : Fin s → ℝ ↦ coordGlue u z c) := by
  refine measurable_pi_iff.mpr fun j ↦ ?_
  simp only [coordGlue_apply]; split_ifs <;> [exact measurable_pi_apply j; exact measurable_const]

/-- Coordinate splicing `z ↦ coordGlue u z c` is continuous. -/
@[fun_prop]
theorem continuous_coordGlue {s : ℕ} (u : Finset (Fin s)) (c : Fin s → ℝ) :
    Continuous (fun z : Fin s → ℝ ↦ coordGlue u z c) := by
  refine continuous_pi fun j ↦ ?_
  simp only [coordGlue_apply]; split_ifs <;> [exact continuous_apply j; exact continuous_const]

/-- First-order indicator multi-index `1_u : Fin s → ℕ` equal to `1` on `u` and `0` outside `u`. -/
def firstOrderMultiIndex {s : ℕ} (u : Finset (Fin s)) : Fin s → ℕ :=
  fun j ↦ if j ∈ u then 1 else 0

theorem firstOrderMultiIndex_def {s : ℕ} (u : Finset (Fin s)) :
    firstOrderMultiIndex u = fun j ↦ if j ∈ u then 1 else 0 := by rfl

@[simp, grind =]
theorem firstOrderMultiIndex_apply {s : ℕ} (u : Finset (Fin s)) (j : Fin s) :
    firstOrderMultiIndex u j = if j ∈ u then 1 else 0 := by rfl

@[simp, grind =]
theorem firstOrderMultiIndex_empty {s : ℕ} :
    firstOrderMultiIndex (∅ : Finset (Fin s)) = 0 := by ext j; simp

/-- Every coordinate of `firstOrderMultiIndex u` is at most `1`. -/
theorem firstOrderMultiIndex_le_one {s : ℕ} (u : Finset (Fin s)) (j : Fin s) :
    firstOrderMultiIndex u j ≤ 1 := by simp only [firstOrderMultiIndex_apply]; split_ifs <;> omega

/-- Subcube integral of `f` over coordinates `u` with inactive coordinates `uᶜ` anchored at `1`. -/
noncomputable def subcubeIntegral {s : ℕ} (u : Finset (Fin s)) (f : (Fin s → ℝ) → ℝ) : ℝ :=
  ∫ z, f (coordGlue u z 1) ∂ProbabilityTheory.uniformCubeMeasure s

theorem subcubeIntegral_def {s : ℕ} (u : Finset (Fin s)) (f : (Fin s → ℝ) → ℝ) :
    subcubeIntegral u f = ∫ z, f (coordGlue u z 1) ∂ProbabilityTheory.uniformCubeMeasure s := by rfl

@[simp, grind =]
theorem subcubeIntegral_apply {s : ℕ} (u : Finset (Fin s)) (f : (Fin s → ℝ) → ℝ) :
    subcubeIntegral u f = ∫ z, f (coordGlue u z 1) ∂ProbabilityTheory.uniformCubeMeasure s := by rfl

/-- The `∅`-subcube integral evaluates `f` at the upper-right anchor `1`. -/
theorem subcubeIntegral_empty {s : ℕ} (f : (Fin s → ℝ) → ℝ) :
    subcubeIntegral (∅ : Finset (Fin s)) f = f 1 := by simp

/-- The `Finset.univ`-subcube integral equals `cubeIntegral f`. -/
theorem subcubeIntegral_univ {s : ℕ} (f : (Fin s → ℝ) → ℝ) :
    subcubeIntegral (Finset.univ : Finset (Fin s)) f = cubeIntegral f := by
  simp [cubeIntegral_def]

/-- Differential-form Hardy–Krause variation on `[0, 1]^s`: sums the `L¹` norms on `[0, 1]^u`
(with coordinates outside `u` anchored at `1`) of all non-empty first-order mixed partial
derivatives `∂^u g`. -/
noncomputable def hardyKrauseVariation {s : ℕ} (g : (Fin s → ℝ) → ℝ) : ℝ :=
  ∑ u ∈ Finset.univ.erase ∅,
    subcubeIntegral u (fun t ↦ |mixedPartialDeriv (firstOrderMultiIndex u) g t|)

theorem hardyKrauseVariation_def {s : ℕ} (g : (Fin s → ℝ) → ℝ) :
    hardyKrauseVariation g =
      ∑ u ∈ Finset.univ.erase ∅,
        subcubeIntegral u (fun t ↦ |mixedPartialDeriv (firstOrderMultiIndex u) g t|) := by rfl

/-- `hardyKrauseVariation g` is always nonnegative. -/
theorem hardyKrauseVariation_nonneg {s : ℕ} (g : (Fin s → ℝ) → ℝ) :
    0 ≤ hardyKrauseVariation g := by
  rw [hardyKrauseVariation_def]
  exact Finset.sum_nonneg fun _ _ ↦ by
    rw [subcubeIntegral_def]
    exact integral_nonneg fun _ ↦ abs_nonneg _

/-- In dimension `s = 0`, `hardyKrauseVariation g = 0`. -/
@[simp, grind =]
theorem hardyKrauseVariation_zero_dim (g : (Fin 0 → ℝ) → ℝ) :
    hardyKrauseVariation g = 0 := by
  rw [hardyKrauseVariation_def]
  have hemp : (Finset.univ : Finset (Finset (Fin 0))).erase ∅ = ∅ := by
    ext u; simp [Finset.eq_empty_of_isEmpty u]
  rw [hemp, Finset.sum_empty]

/-- Oriented box integral over coordinates `u` from anchor `c` to evaluation point `t`, holding
coordinates outside `u` fixed at `c`. -/
noncomputable def orientedBoxIntegral {s : ℕ} (u : Finset (Fin s)) (c t : Fin s → ℝ)
    (h : (Fin s → ℝ) → ℝ) : ℝ :=
  ∫ z, (∏ j ∈ u, ((if c j ≤ z j then (1 : ℝ) else 0) - (if t j < z j then (1 : ℝ) else 0))) *
    h (coordGlue u z c) ∂ProbabilityTheory.uniformCubeMeasure s

theorem orientedBoxIntegral_def {s : ℕ} (u : Finset (Fin s)) (c t : Fin s → ℝ)
    (h : (Fin s → ℝ) → ℝ) :
    orientedBoxIntegral u c t h =
      ∫ z, (∏ j ∈ u, ((if c j ≤ z j then (1 : ℝ) else 0) - (if t j < z j then (1 : ℝ) else 0))) *
        h (coordGlue u z c) ∂ProbabilityTheory.uniformCubeMeasure s := by rfl

@[simp, grind =]
theorem orientedBoxIntegral_apply {s : ℕ} (u : Finset (Fin s)) (c t : Fin s → ℝ)
    (h : (Fin s → ℝ) → ℝ) :
    orientedBoxIntegral u c t h =
      ∫ z, (∏ j ∈ u, ((if c j ≤ z j then (1 : ℝ) else 0) - (if t j < z j then (1 : ℝ) else 0))) *
        h (coordGlue u z c) ∂ProbabilityTheory.uniformCubeMeasure s := by rfl

/-- Over the empty coordinate subset `∅`, `orientedBoxIntegral ∅ c t h = h c`. -/
theorem orientedBoxIntegral_empty {s : ℕ} (c t : Fin s → ℝ) (h : (Fin s → ℝ) → ℝ) :
    orientedBoxIntegral (∅ : Finset (Fin s)) c t h = h c := by simp

/-- Anchored integral extension on `[0, 1]^s` reconstructing a function from an anchor value `g₀`
at `c` and a family `f u` of candidate mixed partial derivatives on non-empty subsets `u`. -/
noncomputable def anchoredExtension {s : ℕ} (g₀ : ℝ) (c : Fin s → ℝ)
    (f : Finset (Fin s) → (Fin s → ℝ) → ℝ) (t : Fin s → ℝ) : ℝ :=
  g₀ + ∑ u ∈ Finset.univ.erase ∅, orientedBoxIntegral u c t (f u)

theorem anchoredExtension_def {s : ℕ} (g₀ : ℝ) (c : Fin s → ℝ)
    (f : Finset (Fin s) → (Fin s → ℝ) → ℝ) (t : Fin s → ℝ) :
    anchoredExtension g₀ c f t =
      g₀ + ∑ u ∈ Finset.univ.erase ∅, orientedBoxIntegral u c t (f u) := by rfl

@[simp, grind =]
theorem anchoredExtension_apply {s : ℕ} (g₀ : ℝ) (c : Fin s → ℝ)
    (f : Finset (Fin s) → (Fin s → ℝ) → ℝ) (t : Fin s → ℝ) :
    anchoredExtension g₀ c f t =
      g₀ + ∑ u ∈ Finset.univ.erase ∅, orientedBoxIntegral u c t (f u) := by rfl

/-! ### 3. Oriented Box Modulus Bound and Product-Measure Fubini Disintegration -/

private lemma isProb_restrict_Icc :
    IsProbabilityMeasure ((volume : Measure ℝ).restrict (Set.Icc (0 : ℝ) 1)) :=
  ⟨by rw [Measure.restrict_apply_univ, Real.volume_Icc]; norm_num⟩

private lemma ae_ne_restrict_Icc (a : ℝ) :
    ∀ᵐ x ∂((volume : Measure ℝ).restrict (Set.Icc (0 : ℝ) 1)), x ≠ a :=
  ae_restrict_of_ae (by simp [ae_iff, measure_singleton])

private lemma integral_comp_mp {α β E : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {f : α → β} {μ : Measure α} {ν : Measure β}
    (hmp : MeasurePreserving f μ ν) {g : β → E} (hg : Integrable g ν) :
    ∫ x, g (f x) ∂μ = ∫ y, g y ∂ν := by
  calc ∫ x, g (f x) ∂μ = ∫ y, g y ∂(μ.map f) :=
        (integral_map hmp.measurable.aemeasurable
          (by rw [hmp.map_eq]; exact hg.aestronglyMeasurable)).symm
    _ = ∫ y, g y ∂ν := by rw [hmp.map_eq]

private lemma integrable_smul_of_abs_le_one {α E : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {k : α → ℝ} {g : α → E}
    (hk_meas : Measurable k) (hk_le : ∀ x, |k x| ≤ 1) (hg : Integrable g μ) :
    Integrable (fun x ↦ k x • g x) μ := by
  refine hg.norm.mono' (hk_meas.aestronglyMeasurable.smul hg.aestronglyMeasurable)
    (Filter.Eventually.of_forall fun x ↦ ?_)
  rw [norm_smul, Real.norm_eq_abs]
  exact mul_le_of_le_one_left (norm_nonneg _) (hk_le x)

private lemma integrable_mul_of_abs_le_one {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {k g : α → ℝ} (hk_meas : Measurable k) (hk_le : ∀ x, |k x| ≤ 1) (hg : Integrable g μ) :
    Integrable (fun x ↦ k x * g x) μ := by
  simpa only [smul_eq_mul] using integrable_smul_of_abs_le_one hk_meas hk_le hg

private lemma abs_orientedKernel1D_le (a b x : ℝ) :
    |((if a ≤ x then (1 : ℝ) else 0) - (if b < x then (1 : ℝ) else 0))| ≤ 1 := by
  split_ifs <;> norm_num

private lemma abs_orientedKernel1D_eq_min_max_of_ne {a b x : ℝ} (hxa : x ≠ a) (hxb : x ≠ b) :
    |((if a ≤ x then (1 : ℝ) else 0) - (if b < x then (1 : ℝ) else 0))| =
      if min a b ≤ x ∧ x ≤ max a b then (1 : ℝ) else 0 := by
  rcases le_or_gt a b with hab | hba
  · simp only [min_eq_left hab, max_eq_right hab]
    by_cases hax : a ≤ x
    · by_cases hbx : b < x
      · rw [ite_eq_left hax, ite_eq_left hbx, ite_eq_right (fun h ↦ hbx.not_ge h.2)]; norm_num
      · rw [ite_eq_left hax, ite_eq_right hbx, ite_eq_left ⟨hax, not_lt.mp hbx⟩]; norm_num
    · have hnbx : ¬ b < x := fun hbx ↦ hax (hab.trans hbx.le)
      rw [ite_eq_right hax, ite_eq_right hnbx, ite_eq_right (fun h ↦ hax h.1)]; norm_num
  · simp only [min_eq_right hba.le, max_eq_left hba.le]
    by_cases hbx : b < x
    · by_cases hax : a ≤ x
      · have hax' : a < x := lt_of_le_of_ne hax hxa.symm
        rw [ite_eq_left hax, ite_eq_left hbx, ite_eq_right (fun h ↦ hax'.not_ge h.2)]; norm_num
      · rw [ite_eq_right hax, ite_eq_left hbx, ite_eq_left ⟨hbx.le, (not_le.mp hax).le⟩]; norm_num
    · have hbx_lt : x < b := lt_of_le_of_ne (not_lt.mp hbx) hxb
      have hnax : ¬ a ≤ x := not_le.mpr (hbx_lt.trans hba)
      rw [ite_eq_right hnax, ite_eq_right hbx, ite_eq_right (fun h ↦ hbx_lt.not_ge h.1)]; norm_num

/-- Under `ProbabilityTheory.uniformCubeMeasure s`, each coordinate `z j` avoids any fixed real
value `a` almost everywhere. -/
theorem ae_coord_ne_uniformCubeMeasure {s : ℕ} (j : Fin s) (a : ℝ) :
    ∀ᵐ z ∂ProbabilityTheory.uniformCubeMeasure s, z j ≠ a := by
  have := isProb_restrict_Icc
  have hmp : MeasurePreserving (fun z : Fin s → ℝ ↦ z j)
      (ProbabilityTheory.uniformCubeMeasure s)
      ((volume : Measure ℝ).restrict (Set.Icc (0 : ℝ) 1)) := by
    rw [ProbabilityTheory.uniformCubeMeasure_def]
    exact measurePreserving_eval (fun _ : Fin s ↦ volume.restrict (Set.Icc (0 : ℝ) 1)) j
  exact hmp.quasiMeasurePreserving.ae (ae_ne_restrict_Icc a)

/-- The multidimensional oriented box kernel on coordinates `u` is Borel measurable. -/
theorem measurable_orientedKernel {s : ℕ} (u : Finset (Fin s)) (c t : Fin s → ℝ) :
    Measurable fun z : Fin s → ℝ ↦
      ∏ j ∈ u, ((if c j ≤ z j then (1 : ℝ) else 0) - (if t j < z j then (1 : ℝ) else 0)) := by
  refine Finset.measurable_prod u fun j _ ↦ ?_
  exact (Measurable.ite (measurableSet_le measurable_const (measurable_pi_apply j))
    measurable_const measurable_const).sub
    (Measurable.ite (measurableSet_lt measurable_const (measurable_pi_apply j))
      measurable_const measurable_const)

/-- Multiplying an integrable spliced function `z ↦ h (coordGlue u z c)` by the oriented box kernel
preserves integrability under `ProbabilityTheory.uniformCubeMeasure s`. -/
theorem integrable_orientedBoxIntegrand {s : ℕ} (u : Finset (Fin s)) (c t : Fin s → ℝ)
    {h : (Fin s → ℝ) → ℝ}
    (hf : Integrable (fun z ↦ h (coordGlue u z c)) (ProbabilityTheory.uniformCubeMeasure s)) :
    Integrable (fun z ↦ (∏ j ∈ u, ((if c j ≤ z j then (1 : ℝ) else 0) -
        (if t j < z j then (1 : ℝ) else 0))) * h (coordGlue u z c))
      (ProbabilityTheory.uniformCubeMeasure s) :=
  integrable_mul_of_abs_le_one (measurable_orientedKernel u c t)
    (fun z ↦ by
      rw [Finset.abs_prod]
      exact Finset.prod_le_one₀ (fun _ _ ↦ abs_nonneg _) fun j _ ↦
        abs_orientedKernel1D_le (c j) (t j) (z j))
    hf

/-- Modulus bound for `orientedBoxIntegral`: for any `c, t : Fin s → ℝ` and integrable
`z ↦ h (coordGlue u z c)`, `|orientedBoxIntegral u c t h|` is bounded by the integral of
`|h (coordGlue u z c)|` restricted to `∏_{j ∈ u} [min (c j) (t j), max (c j) (t j)]`. -/
theorem abs_orientedBoxIntegral_le {s : ℕ} (u : Finset (Fin s)) (c t : Fin s → ℝ)
    {h : (Fin s → ℝ) → ℝ}
    (hf : Integrable (fun z ↦ h (coordGlue u z c)) (ProbabilityTheory.uniformCubeMeasure s)) :
    |orientedBoxIntegral u c t h| ≤
      ∫ z, (∏ j ∈ u, if min (c j) (t j) ≤ z j ∧ z j ≤ max (c j) (t j) then (1 : ℝ) else 0) *
        |h (coordGlue u z c)| ∂ProbabilityTheory.uniformCubeMeasure s := by
  rw [orientedBoxIntegral_def]
  have hrhs_int : Integrable (fun z ↦
      (∏ j ∈ u, if min (c j) (t j) ≤ z j ∧ z j ≤ max (c j) (t j) then (1 : ℝ) else 0) *
        |h (coordGlue u z c)|)
      (ProbabilityTheory.uniformCubeMeasure s) :=
    integrable_mul_of_abs_le_one
      (Finset.measurable_prod u fun j _ ↦
        Measurable.ite
          ((measurableSet_le measurable_const (measurable_pi_apply j)).inter
            (measurableSet_le (measurable_pi_apply j) measurable_const))
          measurable_const measurable_const)
      (fun z ↦ by
        rw [Finset.abs_prod]
        exact Finset.prod_le_one₀ (fun _ _ ↦ abs_nonneg _) fun _ _ ↦ by split_ifs <;> norm_num)
      hf.abs
  have hae : ∀ᵐ z ∂ProbabilityTheory.uniformCubeMeasure s, ∀ j : Fin s,
      z j ≠ c j ∧ z j ≠ t j :=
    ae_all_iff.mpr fun j ↦
      (ae_coord_ne_uniformCubeMeasure j (c j)).and (ae_coord_ne_uniformCubeMeasure j (t j))
  rw [← Real.norm_eq_abs]
  refine norm_integral_le_of_norm_le hrhs_int ?_
  filter_upwards [hae] with z hz
  rw [Real.norm_eq_abs, abs_mul, Finset.abs_prod]
  exact le_of_eq (congrArg (· * |h (coordGlue u z c)|)
    (Finset.prod_congr rfl fun j _ ↦ abs_orientedKernel1D_eq_min_max_of_ne (hz j).1 (hz j).2))

/-- Splicing two independent uniform unit-cube draws `(x, y)` along any coordinate subset `v`
preserves `ProbabilityTheory.uniformCubeMeasure s`. -/
theorem measurePreserving_coordGlue_prod {s : ℕ} (v : Finset (Fin s)) :
    MeasurePreserving (fun p : (Fin s → ℝ) × (Fin s → ℝ) ↦ coordGlue v p.1 p.2)
      ((ProbabilityTheory.uniformCubeMeasure s).prod (ProbabilityTheory.uniformCubeMeasure s))
      (ProbabilityTheory.uniformCubeMeasure s) := by
  have := isProb_restrict_Icc
  have hm : Measurable (fun p : (Fin s → ℝ) × (Fin s → ℝ) ↦ coordGlue v p.1 p.2) := by
    refine measurable_pi_iff.mpr fun j ↦ ?_
    simp only [coordGlue_apply]
    split_ifs
    · exact (measurable_pi_apply j).comp measurable_fst
    · exact (measurable_pi_apply j).comp measurable_snd
  rw [ProbabilityTheory.uniformCubeMeasure_def]
  refine ⟨hm, (Measure.pi_eq fun A hA ↦ ?_).symm⟩
  rw [Measure.map_apply hm (MeasurableSet.univ_pi hA)]
  let r₁ : Fin s → Set ℝ := fun j ↦ if j ∈ v then A j else Set.univ
  let r₂ : Fin s → Set ℝ := fun j ↦ if j ∈ v then Set.univ else A j
  have hpre : (fun p : (Fin s → ℝ) × (Fin s → ℝ) ↦ coordGlue v p.1 p.2) ⁻¹' Set.univ.pi A =
      Set.univ.pi r₁ ×ˢ Set.univ.pi r₂ := by
    ext ⟨x, y⟩
    simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_true_left, Set.mem_prod,
      coordGlue_apply, r₁, r₂]
    refine ⟨fun h ↦ ⟨fun j ↦ ?_, fun j ↦ ?_⟩, fun ⟨hx, hy⟩ j ↦ ?_⟩
    · have hj' := h j; by_cases hj : j ∈ v <;> [simpa [hj] using hj'; simp [hj]]
    · have hj' := h j; by_cases hj : j ∈ v <;> [simp [hj]; simpa [hj] using hj']
    · by_cases hj : j ∈ v <;> [simpa [hj] using hx j; simpa [hj] using hy j]
  rw [hpre, Measure.prod_prod, Measure.pi_pi, Measure.pi_pi, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  by_cases hj : j ∈ v <;> simp [r₁, r₂, hj]

/-- Product-measure Fubini disintegration of `ProbabilityTheory.uniformCubeMeasure s` into
coordinates in `v` and coordinates outside `v` via `coordGlue v x y`. -/
theorem integral_uniformCubeMeasure_coordGlue {s : ℕ} (v : Finset (Fin s))
    {F : (Fin s → ℝ) → ℝ} (hF : Integrable F (ProbabilityTheory.uniformCubeMeasure s)) :
    ∫ z, F z ∂ProbabilityTheory.uniformCubeMeasure s =
      ∫ x, (∫ y, F (coordGlue v x y) ∂ProbabilityTheory.uniformCubeMeasure s)
        ∂ProbabilityTheory.uniformCubeMeasure s := by
  have hmp := measurePreserving_coordGlue_prod v
  rw [← integral_comp_mp hmp hF,
    integral_prod (fun p : (Fin s → ℝ) × (Fin s → ℝ) ↦ F (coordGlue v p.1 p.2))
      (hmp.integrable_comp_of_integrable hF)]

private lemma integral_Icc_orientedKernel1D_smul {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {a b : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) 1) (hb : b ∈ Set.Icc (0 : ℝ) 1)
    (ψ : ℝ → E) :
    ∫ x in Set.Icc (0 : ℝ) 1,
        ((if a ≤ x then (1 : ℝ) else 0) - (if b < x then (1 : ℝ) else 0)) • ψ x =
      ∫ x in a..b, ψ x := by
  rcases le_or_gt a b with hab | hba
  · have hsub : Set.Ioc a b ⊆ Set.Icc (0 : ℝ) 1 :=
      fun _ hx ↦ ⟨ha.1.trans hx.1.le, hx.2.trans hb.2⟩
    have hae : (fun x ↦ ((if a ≤ x then (1 : ℝ) else 0) - (if b < x then (1 : ℝ) else 0)) • ψ x)
        =ᵐ[volume.restrict (Set.Icc (0 : ℝ) 1)] Set.indicator (Set.Ioc a b) ψ := by
      filter_upwards [ae_ne_restrict_Icc a] with x hxa
      by_cases h1 : a ≤ x
      · have h1' : a < x := lt_of_le_of_ne h1 hxa.symm
        by_cases h2 : b < x
        · simp [h1, h2, Set.mem_Ioc, not_le.mpr h2]
        · simp [h1, h2, Set.mem_Ioc, h1', not_lt.mp h2]
      · simp [h1, show ¬ b < x by linarith [not_le.mp h1], Set.mem_Ioc,
          show ¬ a < x by linarith [not_le.mp h1]]
    rw [integral_congr_ae hae, setIntegral_indicator measurableSet_Ioc,
      Set.inter_eq_self_of_subset_right hsub, intervalIntegral.integral_of_le hab]
  · have hsub : Set.Ioc b a ⊆ Set.Icc (0 : ℝ) 1 :=
      fun _ hx ↦ ⟨hb.1.trans hx.1.le, hx.2.trans ha.2⟩
    have hae : (fun x ↦ ((if a ≤ x then (1 : ℝ) else 0) - (if b < x then (1 : ℝ) else 0)) • ψ x)
        =ᵐ[volume.restrict (Set.Icc (0 : ℝ) 1)]
        fun x ↦ -Set.indicator (Set.Ioc b a) ψ x := by
      filter_upwards [ae_ne_restrict_Icc a] with x hxa
      by_cases h2 : b < x
      · by_cases h1 : a ≤ x
        · have h1' : a < x := lt_of_le_of_ne h1 hxa.symm
          simp [h1, h2, Set.mem_Ioc, not_le.mpr h1']
        · simp [h1, h2, Set.mem_Ioc, (not_le.mp h1).le]
      · simp [h2, show ¬ a ≤ x by linarith [not_lt.mp h2], Set.mem_Ioc]
    rw [integral_congr_ae hae, integral_neg, setIntegral_indicator measurableSet_Ioc,
      Set.inter_eq_self_of_subset_right hsub, intervalIntegral.integral_of_ge hba.le]

private lemma integral_Icc_orientedKernel1D_mul {a b : ℝ}
    (ha : a ∈ Set.Icc (0 : ℝ) 1) (hb : b ∈ Set.Icc (0 : ℝ) 1) (ψ : ℝ → ℝ) :
    ∫ x in Set.Icc (0 : ℝ) 1,
        ((if a ≤ x then (1 : ℝ) else 0) - (if b < x then (1 : ℝ) else 0)) * ψ x =
      ∫ x in a..b, ψ x := by
  simpa only [smul_eq_mul] using integral_Icc_orientedKernel1D_smul ha hb ψ

private lemma measurePreserving_tail_cube (s : ℕ) :
    MeasurePreserving (fun z : Fin (s + 1) → ℝ ↦ Fin.tail z)
      (ProbabilityTheory.uniformCubeMeasure (s + 1))
      (ProbabilityTheory.uniformCubeMeasure s) := by
  rw [uniformCubeMeasure_eq_restrict_unitCube, uniformCubeMeasure_eq_restrict_unitCube]
  exact measurePreserving_tail_unitCube s

/-! ### 4. Multidimensional Anchored Fundamental Theorem of Calculus -/

private abbrev mapSucc {s : ℕ} (u' : Finset (Fin s)) : Finset (Fin (s + 1)) :=
  u'.map ⟨Fin.succ, Fin.succ_injective s⟩

private abbrev insZero {s : ℕ} (u' : Finset (Fin s)) : Finset (Fin (s + 1)) :=
  insert 0 (mapSucc u')

private lemma mapSucc_injective (s : ℕ) : Function.Injective (mapSucc (s := s)) := by
  intro u₁ u₂ h; ext j; simpa [mapSucc] using Finset.ext_iff.mp h j.succ

private lemma insZero_injective (s : ℕ) : Function.Injective (insZero (s := s)) := by
  intro u₁ u₂ h; ext j; simpa [insZero, mapSucc] using Finset.ext_iff.mp h j.succ

private lemma sum_nonempty_finset_succ {s : ℕ} {M : Type*} [AddCommMonoid M]
    (F : Finset (Fin (s + 1)) → M) :
    ∑ u ∈ (Finset.univ : Finset (Finset (Fin (s + 1)))).erase ∅, F u =
      (∑ u' ∈ (Finset.univ : Finset (Finset (Fin s))).erase ∅, F (mapSucc u')) +
      ∑ u' : Finset (Fin s), F (insZero u') := by
  rw [← Finset.sum_filter_add_sum_filter_not
      ((Finset.univ : Finset (Finset (Fin (s + 1)))).erase ∅) (fun u ↦ (0 : Fin (s + 1)) ∈ u) F,
    add_comm,
    ← Finset.sum_image (f := F) (g := mapSucc) (fun _ _ _ _ h ↦ mapSucc_injective s h),
    ← Finset.sum_image (f := F) (g := insZero) (fun _ _ _ _ h ↦ insZero_injective s h)]
  congr 1
  · congr 1; ext u
    simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_image]
    refine ⟨fun ⟨hne, h0⟩ ↦ ?_, ?_⟩
    · let u' : Finset (Fin s) := u.preimage Fin.succ (Fin.succ_injective s).injOn
      refine ⟨u', ?_, ?_⟩
      · intro hemp; apply hne; ext i
        refine Fin.cases (by simp [h0]) (fun j ↦ ?_) i
        simpa [u'] using (show j ∉ u' by simp [hemp])
      · ext i; exact Fin.cases (by simp [mapSucc, h0]) (fun j ↦ by simp [mapSucc, u']) i
    · rintro ⟨u', hne, rfl⟩
      rcases Finset.nonempty_iff_ne_empty.mpr hne with ⟨j, hj⟩
      exact ⟨Finset.nonempty_iff_ne_empty.mp
        ⟨j.succ, Finset.mem_map.mpr ⟨j, hj, rfl⟩⟩, by simp [mapSucc]⟩
  · congr 1; ext u
    simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_image,
      true_and]
    refine ⟨fun ⟨_, h0⟩ ↦ ⟨u.preimage Fin.succ (Fin.succ_injective s).injOn, ?_⟩, ?_⟩
    · ext i; exact Fin.cases (by simp [insZero, h0]) (fun j ↦ by simp [insZero, mapSucc]) i
    · rintro ⟨u', rfl⟩; exact ⟨by simp [insZero], by simp [insZero]⟩

/-- Dimension-reduction formula for `orientedBoxIntegral` in `s + 1` variables when coordinate `0`
is inactive: integrates the `c 0`-slice over the `s`-dimensional tail cube. -/
theorem orientedBoxIntegral_map_succ {s : ℕ} (u' : Finset (Fin s))
    (c t : Fin (s + 1) → ℝ) {F : (Fin (s + 1) → ℝ) → ℝ}
    (hF : Integrable (fun y ↦ F (Fin.cons (c 0) (coordGlue u' y (Fin.tail c))))
      (ProbabilityTheory.uniformCubeMeasure s)) :
    orientedBoxIntegral (u'.map ⟨Fin.succ, Fin.succ_injective s⟩) c t F =
      orientedBoxIntegral u' (Fin.tail c) (Fin.tail t) (fun y ↦ F (Fin.cons (c 0) y)) := by
  let G : (Fin s → ℝ) → ℝ := fun y ↦
    (∏ j ∈ u', ((if Fin.tail c j ≤ y j then (1 : ℝ) else 0) -
      (if Fin.tail t j < y j then (1 : ℝ) else 0))) *
      F (Fin.cons (c 0) (coordGlue u' y (Fin.tail c)))
  have hfun : (fun z : Fin (s + 1) → ℝ ↦
      (∏ j ∈ u'.map ⟨Fin.succ, Fin.succ_injective s⟩,
        ((if c j ≤ z j then (1 : ℝ) else 0) - (if t j < z j then (1 : ℝ) else 0))) *
        F (coordGlue (u'.map ⟨Fin.succ, Fin.succ_injective s⟩) z c)) =
      fun z ↦ G (Fin.tail z) := by
    ext z; dsimp only [G]; rw [Finset.prod_map]; congr 2; ext i
    exact Fin.cases (by simp) (fun j ↦ by simp [Fin.tail]) i
  rw [orientedBoxIntegral_def, orientedBoxIntegral_def, hfun]
  exact integral_comp_mp (measurePreserving_tail_cube s)
    (integrable_orientedBoxIntegrand u' (Fin.tail c) (Fin.tail t)
      (h := fun y ↦ F (Fin.cons (c 0) y)) hF)

/-- Dimension-reduction Fubini formula for `orientedBoxIntegral` in `s + 1` variables when
coordinate `0` is active: expresses it as the interval integral from `c 0` to `t 0` of the
`s`-dimensional slice oriented box integrals. -/
theorem orientedBoxIntegral_insert_zero {s : ℕ} (u' : Finset (Fin s))
    {c t : Fin (s + 1) → ℝ} (hc0 : c 0 ∈ Set.Icc (0 : ℝ) 1) (ht0 : t 0 ∈ Set.Icc (0 : ℝ) 1)
    {F : (Fin (s + 1) → ℝ) → ℝ}
    (hF : Integrable
      (fun z ↦ F (coordGlue (insert 0 (u'.map ⟨Fin.succ, Fin.succ_injective s⟩)) z c))
      (ProbabilityTheory.uniformCubeMeasure (s + 1))) :
    orientedBoxIntegral (insert 0 (u'.map ⟨Fin.succ, Fin.succ_injective s⟩)) c t F =
      ∫ a in (c 0)..(t 0),
        orientedBoxIntegral u' (Fin.tail c) (Fin.tail t) (fun y ↦ F (Fin.cons a y)) := by
  have hint_full : Integrable (fun z ↦
      (∏ j ∈ insert 0 (u'.map ⟨Fin.succ, Fin.succ_injective s⟩),
        ((if c j ≤ z j then (1 : ℝ) else 0) - (if t j < z j then (1 : ℝ) else 0))) *
        F (coordGlue (insert 0 (u'.map ⟨Fin.succ, Fin.succ_injective s⟩)) z c))
      (volume.restrict (unitCube (s + 1))) := by
    rw [← uniformCubeMeasure_eq_restrict_unitCube]
    exact integrable_orientedBoxIntegrand _ c t hF
  rw [orientedBoxIntegral_def, uniformCubeMeasure_eq_restrict_unitCube,
    setIntegral_unitCube_succ hint_full, intervalIntegral.integral_of_le zero_le_one,
    ← integral_Icc_eq_integral_Ioc, ← integral_Icc_orientedKernel1D_mul hc0 ht0]
  refine setIntegral_congr_fun measurableSet_Icc fun a _ ↦ ?_
  rw [orientedBoxIntegral_def, uniformCubeMeasure_eq_restrict_unitCube, ← integral_const_mul]
  refine setIntegral_congr_fun (measurableSet_unitCube s) fun y _ ↦ ?_
  rw [Finset.prod_insert (by simp), Finset.prod_map]
  simp only [Fin.cons_zero, mul_assoc]
  congr 1
  have hcg : coordGlue (insert 0 (u'.map ⟨Fin.succ, Fin.succ_injective s⟩)) (Fin.cons a y) c =
      Fin.cons a (coordGlue u' y (Fin.tail c)) := by
    ext i; exact Fin.cases (by simp) (fun j ↦ by simp [Fin.tail]) i
  rw [hcg]; rfl

private lemma integrable_slice_orientedBox {s : ℕ} (u' : Finset (Fin s))
    {c' t' : Fin s → ℝ} (hc' : c' ∈ unitCube s) {S₀ : Set ℝ} {G : ℝ → (Fin s → ℝ) → ℝ}
    (hG : ContinuousOn (Function.uncurry G) (S₀ ×ˢ unitCube s))
    {w : ℝ} (hw : w ∈ S₀) :
    Integrable (fun y ↦
        (∏ j ∈ u', ((if c' j ≤ y j then (1 : ℝ) else 0) - (if t' j < y j then (1 : ℝ) else 0))) *
          G w (coordGlue u' y c'))
      (ProbabilityTheory.uniformCubeMeasure s) := by
  have hcont : ContinuousOn (fun y ↦ G w (coordGlue u' y c')) (unitCube s) :=
    hG.comp (continuous_const.prodMk (continuous_coordGlue u' c')).continuousOn
      fun y hy ↦ ⟨hw, coordGlue_mem_unitCube hy hc'⟩
  have hint_base : Integrable (fun y ↦ G w (coordGlue u' y c'))
      (ProbabilityTheory.uniformCubeMeasure s) := by
    rw [uniformCubeMeasure_eq_restrict_unitCube]
    exact integrableOn_unitCube_of_continuousOn hcont
  exact integrable_orientedBoxIntegrand u' c' t' (h := G w) hint_base

private lemma hasDerivAt_orientedBoxIntegral_slice {s : ℕ} {α₀ β₀ : ℝ}
    (u' : Finset (Fin s)) {c' t' : Fin s → ℝ} (hc' : c' ∈ unitCube s)
    {G G' : ℝ → (Fin s → ℝ) → ℝ}
    (hG : ContinuousOn (Function.uncurry G) (Set.Icc α₀ β₀ ×ˢ unitCube s))
    (hG' : ContinuousOn (Function.uncurry G') (Set.Icc α₀ β₀ ×ˢ unitCube s))
    (hderiv : ∀ y ∈ unitCube s, ∀ a ∈ Set.Ioo α₀ β₀, HasDerivAt (fun w ↦ G w y) (G' a y) a)
    {a : ℝ} (ha : a ∈ Set.Ioo α₀ β₀) :
    HasDerivAt (fun w ↦ orientedBoxIntegral u' c' t' (G w))
      (orientedBoxIntegral u' c' t' (G' a)) a := by
  obtain ⟨M, hM⟩ := ((isCompact_Icc.prod (isCompact_unitCube s)).image_of_continuousOn
    (continuous_abs.comp_continuousOn hG')).bddAbove
  have hae_mem : ∀ᵐ y ∂ProbabilityTheory.uniformCubeMeasure s, y ∈ unitCube s := by
    rw [unitCube_eq_Icc]; exact ProbabilityTheory.ae_mem_Icc_uniformCubeMeasure s
  have hdom : ∀ᵐ y ∂ProbabilityTheory.uniformCubeMeasure s,
      ∀ w ∈ Set.Ioo α₀ β₀,
        ‖(∏ j ∈ u', ((if c' j ≤ y j then (1 : ℝ) else 0) - (if t' j < y j then (1 : ℝ) else 0))) *
          G' w (coordGlue u' y c')‖ ≤ max M 0 := by
    filter_upwards [hae_mem] with y hy w hw
    rw [Real.norm_eq_abs, abs_mul, Finset.abs_prod]
    have hk : ∏ j ∈ u', |((if c' j ≤ y j then (1 : ℝ) else 0) -
        (if t' j < y j then (1 : ℝ) else 0))| ≤ 1 :=
      Finset.prod_le_one₀ (fun _ _ ↦ abs_nonneg _) fun j _ ↦
        abs_orientedKernel1D_le (c' j) (t' j) (y j)
    have h1 : |G' w (coordGlue u' y c')| ≤ max M 0 :=
      (hM ⟨(w, coordGlue u' y c'), ⟨Set.Ioo_subset_Icc_self hw, coordGlue_mem_unitCube hy hc'⟩,
        rfl⟩).trans (le_max_left M 0)
    calc (∏ j ∈ u', |((if c' j ≤ y j then (1 : ℝ) else 0) -
          (if t' j < y j then (1 : ℝ) else 0))|) * |G' w (coordGlue u' y c')|
        ≤ 1 * max M 0 := mul_le_mul hk h1 (abs_nonneg _) zero_le_one
      _ = max M 0 := one_mul _
  have hpt : ∀ᵐ y ∂ProbabilityTheory.uniformCubeMeasure s,
      ∀ w ∈ Set.Ioo α₀ β₀,
        HasDerivAt (fun r ↦ (∏ j ∈ u', ((if c' j ≤ y j then (1 : ℝ) else 0) -
            (if t' j < y j then (1 : ℝ) else 0))) * G r (coordGlue u' y c'))
          ((∏ j ∈ u', ((if c' j ≤ y j then (1 : ℝ) else 0) -
            (if t' j < y j then (1 : ℝ) else 0))) * G' w (coordGlue u' y c')) w := by
    filter_upwards [hae_mem] with y hy w hw
    exact (hderiv (coordGlue u' y c') (coordGlue_mem_unitCube hy hc') w hw).const_mul _
  simpa only [orientedBoxIntegral_def] using
    (hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (Ioo_mem_nhds ha.1 ha.2)
      (Filter.eventually_of_mem (Ioo_mem_nhds ha.1 ha.2) fun w hw ↦
        (integrable_slice_orientedBox u' hc' hG (Set.Ioo_subset_Icc_self hw)).aestronglyMeasurable)
      (integrable_slice_orientedBox u' hc' hG (Set.Ioo_subset_Icc_self ha))
      (integrable_slice_orientedBox u' hc' hG' (Set.Ioo_subset_Icc_self ha)).aestronglyMeasurable
      hdom (integrable_const _) hpt).2

private lemma continuousOn_orientedBoxIntegral_slice {s : ℕ} {α₀ β₀ : ℝ}
    (u' : Finset (Fin s)) {c' t' : Fin s → ℝ} (hc' : c' ∈ unitCube s)
    {G : ℝ → (Fin s → ℝ) → ℝ}
    (hG : ContinuousOn (Function.uncurry G) (Set.Icc α₀ β₀ ×ˢ unitCube s)) :
    ContinuousOn (fun a ↦ orientedBoxIntegral u' c' t' (G a)) (Set.Icc α₀ β₀) := by
  have huc := (isCompact_Icc.prod (isCompact_unitCube s)).uniformContinuousOn_of_continuous hG
  rw [Metric.continuousOn_iff]
  intro a₀ ha₀ ε hε
  rw [Metric.uniformContinuousOn_iff] at huc
  obtain ⟨δ, hδ, hδ_spec⟩ := huc (ε / 2) (half_pos hε)
  refine ⟨δ, hδ, fun a ha haa₀ ↦ ?_⟩
  rw [Real.dist_eq, orientedBoxIntegral_def, orientedBoxIntegral_def,
    ← integral_sub (integrable_slice_orientedBox u' hc' hG ha)
      (integrable_slice_orientedBox u' hc' hG ha₀)]
  have hae_mem : ∀ᵐ y ∂ProbabilityTheory.uniformCubeMeasure s, y ∈ unitCube s := by
    rw [unitCube_eq_Icc]; exact ProbabilityTheory.ae_mem_Icc_uniformCubeMeasure s
  have hle : ∫ y, |(∏ j ∈ u', ((if c' j ≤ y j then (1 : ℝ) else 0) -
        (if t' j < y j then (1 : ℝ) else 0))) * G a (coordGlue u' y c') -
      (∏ j ∈ u', ((if c' j ≤ y j then (1 : ℝ) else 0) -
        (if t' j < y j then (1 : ℝ) else 0))) * G a₀ (coordGlue u' y c')|
      ∂ProbabilityTheory.uniformCubeMeasure s ≤ ε / 2 := by
    calc _ ≤ ∫ _, (ε / 2) ∂ProbabilityTheory.uniformCubeMeasure s := by
          refine integral_mono_ae
            ((integrable_slice_orientedBox u' hc' hG ha).sub
              (integrable_slice_orientedBox u' hc' hG ha₀)).abs
            (integrable_const _) ?_
          filter_upwards [hae_mem] with y hy
          rw [← mul_sub, abs_mul, Finset.abs_prod]
          have hK : ∏ j ∈ u', |((if c' j ≤ y j then (1 : ℝ) else 0) -
              (if t' j < y j then (1 : ℝ) else 0))| ≤ 1 :=
            Finset.prod_le_one₀ (fun _ _ ↦ abs_nonneg _) fun j _ ↦
              abs_orientedKernel1D_le (c' j) (t' j) (y j)
          have hd : dist (a, coordGlue u' y c') (a₀, coordGlue u' y c') < δ := by
            rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg]; exact haa₀
          have hGdiff : |G a (coordGlue u' y c') - G a₀ (coordGlue u' y c')| ≤ ε / 2 := by
            simpa [Real.dist_eq] using (hδ_spec (a, coordGlue u' y c')
              ⟨ha, coordGlue_mem_unitCube hy hc'⟩ (a₀, coordGlue u' y c')
              ⟨ha₀, coordGlue_mem_unitCube hy hc'⟩ hd).le
          calc (∏ j ∈ u', |((if c' j ≤ y j then (1 : ℝ) else 0) -
                (if t' j < y j then (1 : ℝ) else 0))|) *
                |G a (coordGlue u' y c') - G a₀ (coordGlue u' y c')|
              ≤ 1 * (ε / 2) := mul_le_mul hK hGdiff (abs_nonneg _) zero_le_one
            _ = ε / 2 := one_mul _
      _ = ε / 2 := by rw [integral_const, probReal_univ, one_smul]
  linarith [abs_integral_le_integral_abs (μ := ProbabilityTheory.uniformCubeMeasure s)
    (f := fun y ↦ (∏ j ∈ u', ((if c' j ≤ y j then (1 : ℝ) else 0) -
      (if t' j < y j then (1 : ℝ) else 0))) * G a (coordGlue u' y c') -
      (∏ j ∈ u', ((if c' j ≤ y j then (1 : ℝ) else 0) -
      (if t' j < y j then (1 : ℝ) else 0))) * G a₀ (coordGlue u' y c'))]

/-- **Multidimensional Anchored Fundamental Theorem of Calculus** for mixed `C^1` functions on
`[0, 1]^s`: every `g` satisfying `IsMixedSmooth 1 g` equals its `anchoredExtension` anchored at
any `c ∈ QMC.unitCube s` across all `t ∈ QMC.unitCube s`. -/
theorem eq_anchoredExtension_of_isMixedSmooth :
    ∀ {s : ℕ} {g : (Fin s → ℝ) → ℝ}, IsMixedSmooth 1 g →
      ∀ {c t : Fin s → ℝ}, c ∈ unitCube s → t ∈ unitCube s →
        g t = anchoredExtension (g c) c
          (fun u z ↦ mixedPartialDeriv (firstOrderMultiIndex u) g z) t
  | 0, g, _, c, t, _, _ => by
    rw [anchoredExtension_apply]
    have hemp : (Finset.univ : Finset (Finset (Fin 0))).erase ∅ = ∅ := by
      ext u; simp [Finset.eq_empty_of_isEmpty u]
    rw [hemp, Finset.sum_empty, add_zero]
    exact congrArg g (Subsingleton.elim t c)
  | s + 1, g, hg, c, t, hc, ht => by
    have hc0 : c 0 ∈ Set.Icc (0 : ℝ) 1 := hc 0 trivial
    have ht0 : t 0 ∈ Set.Icc (0 : ℝ) 1 := ht 0 trivial
    have hc' : Fin.tail c ∈ unitCube s := tail_mem_unitCube hc
    have ht' : Fin.tail t ∈ unitCube s := tail_mem_unitCube ht
    rw [anchoredExtension_apply, sum_nonempty_finset_succ]
    have hno0_sum :
        g c + ∑ u' ∈ (Finset.univ : Finset (Finset (Fin s))).erase ∅,
          orientedBoxIntegral (mapSucc u') c t
            (fun z ↦ mixedPartialDeriv (firstOrderMultiIndex (mapSucc u')) g z) =
        g (Fin.cons (c 0) (Fin.tail t)) := by
      have hgc : g c = g (Fin.cons (c 0) (Fin.tail c)) := by rw [Fin.cons_self_tail]
      rw [hgc, eq_anchoredExtension_of_isMixedSmooth (hg.2.2 (c 0) hc0) hc' ht',
        anchoredExtension_apply]
      congr 1; refine Finset.sum_congr rfl fun u' _ ↦ ?_
      have hν_eq : firstOrderMultiIndex (mapSucc u') = Fin.cons 0 (firstOrderMultiIndex u') := by
        ext i; exact Fin.cases (by simp [mapSucc]) (fun j ↦ by simp [mapSucc]) i
      have hint : Integrable (fun y ↦ mixedPartialDeriv (firstOrderMultiIndex (mapSucc u')) g
          (Fin.cons (c 0) (coordGlue u' y (Fin.tail c))))
          (ProbabilityTheory.uniformCubeMeasure s) := by
        rw [uniformCubeMeasure_eq_restrict_unitCube]
        exact integrableOn_unitCube_of_continuousOn
          ((hg.1 _ (firstOrderMultiIndex_le_one _)).comp
            (continuous_finCons continuous_const
              (continuous_coordGlue u' (Fin.tail c))).continuousOn
            fun y hy ↦ cons_mem_unitCube hc0 (coordGlue_mem_unitCube hy hc'))
      rw [orientedBoxIntegral_map_succ u' c t hint]
      congr 1; ext y; rw [hν_eq, mixedPartialDeriv_cons, iteratedDeriv_zero]
    rw [← add_assoc, hno0_sum]
    have hwith0_term : ∀ u' : Finset (Fin s),
        orientedBoxIntegral (insZero u') c t
          (fun z ↦ mixedPartialDeriv (firstOrderMultiIndex (insZero u')) g z) =
        orientedBoxIntegral u' (Fin.tail c) (Fin.tail t)
          (fun y ↦ mixedPartialDeriv (firstOrderMultiIndex u')
            (fun z ↦ g (Fin.cons (t 0) z)) y) -
        orientedBoxIntegral u' (Fin.tail c) (Fin.tail t)
          (fun y ↦ mixedPartialDeriv (firstOrderMultiIndex u')
            (fun z ↦ g (Fin.cons (c 0) z)) y) := fun u' ↦ by
      have hν1 : firstOrderMultiIndex (insZero u') = Fin.cons 1 (firstOrderMultiIndex u') := by
        ext i; exact Fin.cases (by simp [insZero]) (fun j ↦ by simp [insZero, mapSucc]) i
      let G : ℝ → (Fin s → ℝ) → ℝ := fun a y ↦
        mixedPartialDeriv (Fin.cons 0 (firstOrderMultiIndex u')) g (Fin.cons a y)
      let G' : ℝ → (Fin s → ℝ) → ℝ := fun a y ↦
        mixedPartialDeriv (Fin.cons 1 (firstOrderMultiIndex u')) g (Fin.cons a y)
      have hG_cont : ContinuousOn (Function.uncurry G) (Set.Icc (0 : ℝ) 1 ×ˢ unitCube s) :=
        (hg.1 _ fun i ↦ Fin.cases (Nat.zero_le 1) (firstOrderMultiIndex_le_one u') i).comp
          (continuous_finCons continuous_fst continuous_snd).continuousOn
          fun p hp ↦ cons_mem_unitCube hp.1 hp.2
      have hG'_cont : ContinuousOn (Function.uncurry G') (Set.Icc (0 : ℝ) 1 ×ˢ unitCube s) :=
        (hg.1 _ fun i ↦ Fin.cases le_rfl (firstOrderMultiIndex_le_one u') i).comp
          (continuous_finCons continuous_fst continuous_snd).continuousOn
          fun p hp ↦ cons_mem_unitCube hp.1 hp.2
      have hint_z : Integrable (fun z ↦ mixedPartialDeriv
            (firstOrderMultiIndex (insZero u')) g (coordGlue (insZero u') z c))
          (ProbabilityTheory.uniformCubeMeasure (s + 1)) := by
        rw [uniformCubeMeasure_eq_restrict_unitCube]
        exact integrableOn_unitCube_of_continuousOn
          ((hg.1 _ (firstOrderMultiIndex_le_one _)).comp
            (continuous_coordGlue _ c).continuousOn fun z hz ↦ coordGlue_mem_unitCube hz hc)
      rw [orientedBoxIntegral_insert_zero u' hc0 ht0 hint_z]
      have huIcc : Set.uIcc (c 0) (t 0) ⊆ Set.Icc (0 : ℝ) 1 := Set.uIcc_subset_Icc hc0 ht0
      have hftc : ∫ a in (c 0)..(t 0), orientedBoxIntegral u' (Fin.tail c) (Fin.tail t) (G' a) =
          orientedBoxIntegral u' (Fin.tail c) (Fin.tail t) (G (t 0)) -
          orientedBoxIntegral u' (Fin.tail c) (Fin.tail t) (G (c 0)) :=
        intervalIntegral.integral_eq_sub_of_hasDeriv_right
          ((continuousOn_orientedBoxIntegral_slice u' hc' hG_cont).mono huIcc)
          (fun a ha ↦ (hasDerivAt_orientedBoxIntegral_slice u' hc' hG_cont hG'_cont
            (fun y hy w hw ↦ hg.2.1 0 (firstOrderMultiIndex u') Nat.zero_lt_one
              (firstOrderMultiIndex_le_one u') y hy w hw)
            ⟨(le_min hc0.1 ht0.1).trans_lt ha.1,
              ha.2.trans_le (max_le hc0.2 ht0.2)⟩).hasDerivWithinAt)
          ((continuousOn_orientedBoxIntegral_slice u' hc' hG'_cont).mono huIcc).intervalIntegrable
      have hcongr : (fun a ↦ orientedBoxIntegral u' (Fin.tail c) (Fin.tail t)
          (fun y ↦ mixedPartialDeriv (firstOrderMultiIndex (insZero u')) g
            (Fin.cons a y))) =
          fun a ↦ orientedBoxIntegral u' (Fin.tail c) (Fin.tail t) (G' a) := by
        ext a; simp only [G', hν1]
      have hG0 : ∀ a, G a = fun y ↦ mixedPartialDeriv (firstOrderMultiIndex u')
          (fun z ↦ g (Fin.cons a z)) y := fun a ↦ by
        ext y; dsimp only [G]; rw [mixedPartialDeriv_cons, iteratedDeriv_zero]
      rw [hcongr, hftc, hG0 (t 0), hG0 (c 0)]
    simp_rw [hwith0_term]
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (∅ : Finset (Fin s))),
      orientedBoxIntegral_empty, orientedBoxIntegral_empty]
    simp only [firstOrderMultiIndex_empty, mixedPartialDeriv_zero_order, Finset.sum_sub_distrib]
    have hgt : g t = g (Fin.cons (t 0) (Fin.tail t)) := by rw [Fin.cons_self_tail]
    have hih_t0 := eq_anchoredExtension_of_isMixedSmooth (hg.2.2 (t 0) ht0) hc' ht'
    have hih_c0 := eq_anchoredExtension_of_isMixedSmooth (hg.2.2 (c 0) hc0) hc' ht'
    rw [anchoredExtension_apply] at hih_t0 hih_c0
    linarith [hgt, hih_t0, hih_c0]

private lemma contDiff_iteratedDeriv_fst_param {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] (k : ℕ) :
    ∀ {w : ℝ × X → ℝ}, ContDiff ℝ ∞ w →
      ContDiff ℝ ∞ (fun p : ℝ × X ↦ iteratedDeriv k (fun u ↦ w (u, p.2)) p.1) := by
  induction k with
  | zero => intro w hw; simpa only [iteratedDeriv_zero] using hw
  | succ k ih =>
    intro w hw
    let w1 : ℝ × X → ℝ := fun p ↦ deriv (fun u ↦ w (u, p.2)) p.1
    have hw1 : ContDiff ℝ ∞ w1 := by
      have hfd : ContDiff ℝ ∞ (fun p : ℝ × X ↦ fderiv ℝ w p (1, 0)) :=
        (ContinuousLinearMap.apply ℝ ℝ ((1, 0) : ℝ × X)).contDiff.comp (hw.fderiv_right le_rfl)
      have heq : w1 = fun p : ℝ × X ↦ fderiv ℝ w p (1, 0) := funext fun p ↦
        ((hw.differentiable (by decide)).differentiableAt.hasFDerivAt.comp_hasDerivAt p.1
          ((hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2))).deriv
      rwa [heq]
    simpa only [w1, ← iteratedDeriv_succ'] using ih hw1

private lemma contDiff_mixedPartialDeriv_param :
    ∀ {s : ℕ} {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] (ν : Fin s → ℕ)
      {w : X × (Fin s → ℝ) → ℝ}, ContDiff ℝ ∞ w →
      ContDiff ℝ ∞ (fun p : X × (Fin s → ℝ) ↦ mixedPartialDeriv ν (fun z ↦ w (p.1, z)) p.2)
  | 0, _, _, _, _, _, hw => hw
  | s + 1, X, _, _, ν, w, hw => by
    let w' : (X × ℝ) × (Fin s → ℝ) → ℝ := fun q ↦ w (q.1.1, Fin.cons q.1.2 q.2)
    have hw' : ContDiff ℝ ∞ w' := by
      refine hw.comp ((contDiff_fst.comp contDiff_fst).prodMk ?_)
      rw [contDiff_pi]; intro i; refine Fin.cases ?_ (fun j ↦ ?_) i
      · simpa [Function.comp_def] using contDiff_snd.comp contDiff_fst
      · simpa [Function.comp_def] using (ContinuousLinearMap.proj (R := ℝ)
          (φ := fun _ : Fin s ↦ ℝ) j).contDiff.comp contDiff_snd
    have htail := contDiff_mixedPartialDeriv_param (s := s) (X := X × ℝ) (Fin.tail ν) hw'
    let w0 : ℝ × (X × (Fin s → ℝ)) → ℝ := fun q ↦
      mixedPartialDeriv (Fin.tail ν) (fun z ↦ w (q.2.1, Fin.cons q.1 z)) q.2.2
    have hw0 : ContDiff ℝ ∞ w0 :=
      htail.comp (((contDiff_fst.comp contDiff_snd).prodMk contDiff_fst).prodMk
        (contDiff_snd.comp contDiff_snd))
    have h0 := contDiff_iteratedDeriv_fst_param (X := X × (Fin s → ℝ)) (ν 0) hw0
    have hm : ContDiff ℝ ∞ (fun p : X × (Fin (s + 1) → ℝ) ↦ (p.2 0, (p.1, Fin.tail p.2))) :=
      (((ContinuousLinearMap.proj (R := ℝ)
          (φ := fun _ : Fin (s + 1) ↦ ℝ) 0).contDiff.comp contDiff_snd)).prodMk
        (contDiff_fst.prodMk (contDiff_pi.mpr fun j ↦
          (ContinuousLinearMap.proj (R := ℝ)
            (φ := fun _ : Fin (s + 1) ↦ ℝ) j.succ).contDiff.comp contDiff_snd))
    exact h0.comp hm

/-- Every globally `C^∞` function `g : (Fin s → ℝ) → ℝ` satisfies `IsMixedSmooth α g` on
`[0, 1]^s` for every order `α`. -/
theorem isMixedSmooth_of_contDiff (α : ℕ) :
    ∀ {s : ℕ} {g : (Fin s → ℝ) → ℝ}, ContDiff ℝ ∞ g → IsMixedSmooth α g
  | 0, _, _ => trivial
  | s + 1, g, hg => by
    have hmp : ∀ ν : Fin (s + 1) → ℕ, ContDiff ℝ ∞ (mixedPartialDeriv ν g) := fun ν ↦ by
      have h1 := contDiff_mixedPartialDeriv_param (s := s + 1) (X := ℝ) ν
        (w := fun p : ℝ × (Fin (s + 1) → ℝ) ↦ g p.2) (hg.comp contDiff_snd)
      exact h1.comp ((contDiff_const (c := (0 : ℝ))).prodMk contDiff_id)
    refine ⟨fun ν _ ↦ (hmp ν).continuous.continuousOn, fun j ν' _ _ y _ t _ ↦ ?_,
      fun a _ ↦ isMixedSmooth_of_contDiff α ?_⟩
    · let φ : ℝ → ℝ := fun u ↦ mixedPartialDeriv ν' (fun z ↦ g (Fin.cons u z)) y
      have hφ : ContDiff ℝ ∞ φ := by
        have h1 := contDiff_mixedPartialDeriv_param (s := s) (X := ℝ) ν'
          (w := fun p : ℝ × (Fin s → ℝ) ↦ g (Fin.cons p.1 p.2))
          (hg.comp (by
            rw [contDiff_pi]; intro i; refine Fin.cases contDiff_fst (fun r ↦ ?_) i
            simpa [Function.comp_def] using (ContinuousLinearMap.proj (R := ℝ)
              (φ := fun _ : Fin s ↦ ℝ) r).contDiff.comp contDiff_snd))
        exact h1.comp (contDiff_id.prodMk (contDiff_const (c := y)))
      have hj_lt : (j : ℕ∞ω) < ∞ := WithTop.coe_lt_coe.mpr (ENat.natCast_lt_top j)
      have hd := ((hφ.differentiable_iteratedDeriv j hj_lt) t).hasDerivAt
      rw [← iteratedDeriv_succ] at hd
      simpa only [φ, mixedPartialDeriv_cons] using hd
    · refine hg.comp ?_
      rw [contDiff_pi]; intro i; refine Fin.cases (contDiff_const (c := a)) (fun j ↦ ?_) i
      exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin s ↦ ℝ) j).contDiff

/-- **Multidimensional Anchored Fundamental Theorem of Calculus** for globally `C^∞` functions on
`[0, 1]^s`. -/
theorem eq_anchoredExtension_of_contDiff {s : ℕ} {g : (Fin s → ℝ) → ℝ}
    (hg : ContDiff ℝ ∞ g) {c t : Fin s → ℝ} (hc : c ∈ unitCube s) (ht : t ∈ unitCube s) :
    g t = anchoredExtension (g c) c
      (fun u z ↦ mixedPartialDeriv (firstOrderMultiIndex u) g z) t :=
  eq_anchoredExtension_of_isMixedSmooth (isMixedSmooth_of_contDiff 1 hg) hc ht

end QMC

end
