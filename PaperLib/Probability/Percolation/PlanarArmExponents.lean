module

public import PaperLib.Geometry.Euclidean.DisjointAnnuliTree.Basic
public import PaperLib.Meta.Megatheorem
public import PaperLib.Probability.Percolation.TriangularCritical
public import PaperLib.Probability.RandomWalk.ElectricalNetwork.CutSetLaws
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import PaperLib.Probability.Percolation.PlanarIICCoupling
import PaperLib.Probability.RandomWalk.GraphHeatKernel.QuenchedEinstein
import Mathlib.Analysis.PSeries

/-!
# Acute Triangular Percolation, Critical Arm Exponents, and the Incipient Infinite Cluster

This module develops critical site percolation on the acute ($\pi / 3$) planar triangular lattice
$\mathbf{T}$ on $\mathbb{Z} \times \mathbb{Z}$, its shear graph isomorphism to
`SimpleGraph.triangularLatticeGraph`, parallelogram boxes and annuli, clockwise polychromatic and
upper-half-plane $j$-arm crossing events and probabilities, critical exponents, the Kesten incipient
infinite cluster (IIC), discrete-time simple random walk on open clusters, Alexander–Orbach
spectral-dimension bounds, and the published percolation arm and random-media pillars:

- **Acute triangular lattice and shear isomorphism**: `PaperLib.ProbabilityTheory.acuteShearEquiv`,
  `PaperLib.ProbabilityTheory.acuteTriangularNorm`,
  `PaperLib.ProbabilityTheory.acuteTriangularDist`,
  `PaperLib.ProbabilityTheory.acuteTriangularLatticeGraph`,
  `PaperLib.ProbabilityTheory.acuteTriangularIso`,
  `PaperLib.ProbabilityTheory.acuteTriangularLatticeGraph_adj_iff_euclidean_dist`,
  `PaperLib.ProbabilityTheory.triParallelogramBox`, and
  `PaperLib.ProbabilityTheory.triParallelogramAnnulus`.
- **Critical site percolation, arm events, and Alexander–Orbach bounds** (under standard Lean
  axioms): `PaperLib.ProbabilityTheory.acuteTriangularCriticalMeasure`,
  `PaperLib.ProbabilityTheory.acuteTriangularLatticeGraph_siteTheta_critical_eq_zero`,
  `PaperLib.ProbabilityTheory.triArmEvent`, `PaperLib.ProbabilityTheory.triHalfPlaneArmEvent`,
  `PaperLib.ProbabilityTheory.triArmProb`, `PaperLib.ProbabilityTheory.triOneArmProb`,
  `PaperLib.ProbabilityTheory.triHalfPlaneArmProb`,
  `PaperLib.ProbabilityTheory.half_le_triOneArmProb_one_two`,
  `PaperLib.ProbabilityTheory.polychromaticArmExponent`,
  `PaperLib.ProbabilityTheory.halfPlaneArmExponent`,
  `PaperLib.ProbabilityTheory.oneArmExponent`, `PaperLib.ProbabilityTheory.volumeGrowthExponent`,
  and `PaperLib.ProbabilityTheory.iicSpectralDimension`.
- **Planar IIC law, Kumagai–Misumi Einstein relations, and published arm pillars**:
  `PaperLib.ProbabilityTheory.originOneArmEvent`, `PaperLib.ProbabilityTheory.originOneArmProb`,
  `PaperLib.ProbabilityTheory.IsKestenPlanarIICMeasure`,
  `PaperLib.ProbabilityTheory.IsPlanarCriticalIICLaw`,
  `PaperLib.ProbabilityTheory.clusterSRWHeatKernel`,
  `PaperLib.ProbabilityTheory.clusterSRWExpectedExitTime`,
  `PaperLib.ProbabilityTheory.kesten_gps_iic_existence_and_tv_coupling`,
  `PaperLib.ProbabilityTheory.kesten_iic_measure_exists`, and
  `PaperLib.ProbabilityTheory.kumagai_misumi_iic_einstein_spectral_dimension` (all proved under
  standard Lean axioms), together with `megatheorem` pillars
  `PaperLib.ProbabilityTheory.nolin_arm_quasi_multiplicativity`,
  `PaperLib.ProbabilityTheory.smirnov_werner_arm_exponents`,
  `PaperLib.ProbabilityTheory.lawler_schramm_werner_one_arm_exponent`, and
  `PaperLib.ProbabilityTheory.beffara_nolin_monochromatic_arm_exponents`.

## Main declarations

- `PaperLib.ProbabilityTheory.acuteTriangularLatticeGraph`,
  `PaperLib.ProbabilityTheory.acuteTriangularIso`,
  `PaperLib.ProbabilityTheory.acuteTriangularLatticeGraph_adj_iff_euclidean_dist`,
  `PaperLib.ProbabilityTheory.triParallelogramBox`,
  `PaperLib.ProbabilityTheory.triParallelogramAnnulus`.
- `PaperLib.ProbabilityTheory.acuteTriangularCriticalMeasure`,
  `PaperLib.ProbabilityTheory.triArmEvent`, `PaperLib.ProbabilityTheory.triHalfPlaneArmEvent`,
  `PaperLib.ProbabilityTheory.triArmProb`, `PaperLib.ProbabilityTheory.triOneArmProb`,
  `PaperLib.ProbabilityTheory.triHalfPlaneArmProb`,
  `PaperLib.ProbabilityTheory.measurableSet_triArmEvent`,
  `PaperLib.ProbabilityTheory.half_le_triOneArmProb_one_two`.
- `PaperLib.ProbabilityTheory.polychromaticArmExponent`,
  `PaperLib.ProbabilityTheory.halfPlaneArmExponent`, `PaperLib.ProbabilityTheory.oneArmExponent`,
  `PaperLib.ProbabilityTheory.volumeGrowthExponent`,
  `PaperLib.ProbabilityTheory.iicSpectralDimension`,
  `PaperLib.ProbabilityTheory.iicSpectralDimension_bounds_of_mem_Icc`,
  `PaperLib.ProbabilityTheory.iicSpectralDimension_lt_four_thirds_iff`.
- `PaperLib.ProbabilityTheory.originOneArmEvent`, `PaperLib.ProbabilityTheory.originOneArmProb`,
  `PaperLib.ProbabilityTheory.IsKestenPlanarIICMeasure`,
  `PaperLib.ProbabilityTheory.IsPlanarCriticalIICLaw`,
  `PaperLib.ProbabilityTheory.clusterSRWHeatKernel`,
  `PaperLib.ProbabilityTheory.clusterSRWExpectedExitTime`,
  `PaperLib.ProbabilityTheory.clusterBoxEffectiveResistance`,
  `PaperLib.ProbabilityTheory.clusterPointEffectiveResistance`,
  `PaperLib.ProbabilityTheory.clusterMaxPointEffectiveResistance`,
  `PaperLib.ProbabilityTheory.nolin_arm_quasi_multiplicativity`,
  `PaperLib.ProbabilityTheory.smirnov_werner_arm_exponents`,
  `PaperLib.ProbabilityTheory.lawler_schramm_werner_one_arm_exponent`,
  `PaperLib.ProbabilityTheory.beffara_nolin_monochromatic_arm_exponents`,
  `PaperLib.ProbabilityTheory.kesten_gps_iic_existence_and_tv_coupling`,
  `PaperLib.ProbabilityTheory.kesten_iic_measure_exists`,
  `PaperLib.ProbabilityTheory.kumagai_misumi_iic_einstein_spectral_dimension`.
-/

public section

noncomputable section

open Combinatorics.Grid Complex EuclideanGeometry Filter MeasureTheory Metric ProbabilityTheory
  Set SimpleGraph Topology
open scoped ENNReal NNReal

namespace PaperLib.ProbabilityTheory

/-! ### Section 1: Acute Triangular Lattice, Shear Isomorphism, and Parallelogram Annuli -/

section AcuteTriangularLattice

/-- Integer shear equivalence `S(x, y) = (x + y, y)` mapping acute ($\pi / 3$) triangular
coordinates to hexagonal-norm triangular coordinates on `ℤ × ℤ`. -/
def acuteShearEquiv : ℤ × ℤ ≃ ℤ × ℤ where
  toFun p := (p.1 + p.2, p.2)
  invFun q := (q.1 - q.2, q.2)
  left_inv p := Prod.ext (by dsimp; omega) rfl
  right_inv q := Prod.ext (by dsimp; omega) rfl

/-- Forward evaluation of `acuteShearEquiv`. -/
@[simp, grind =]
lemma acuteShearEquiv_apply (p : ℤ × ℤ) : acuteShearEquiv p = (p.1 + p.2, p.2) := by rfl

/-- Inverse evaluation of `acuteShearEquiv`. -/
@[simp, grind =]
lemma acuteShearEquiv_symm_apply (q : ℤ × ℤ) : acuteShearEquiv.symm q = (q.1 - q.2, q.2) := by rfl

/-- Acute ($\pi / 3$) triangular norm `max (max |x| |y|) |x + y|` on `ℤ × ℤ`. -/
def acuteTriangularNorm (p : ℤ × ℤ) : ℕ :=
  max (max p.1.natAbs p.2.natAbs) (p.1 + p.2).natAbs

/-- Definitional formula for `PaperLib.ProbabilityTheory.acuteTriangularNorm`. -/
lemma acuteTriangularNorm_def (p : ℤ × ℤ) :
    acuteTriangularNorm p = max (max p.1.natAbs p.2.natAbs) (p.1 + p.2).natAbs := by rfl

/-- Coordinate unfolding of `acuteTriangularNorm`. -/
@[simp, grind =]
lemma acuteTriangularNorm_mk (x y : ℤ) :
    acuteTriangularNorm (x, y) = max (max x.natAbs y.natAbs) (x + y).natAbs := by rfl

/-- Acute triangular distance `acuteTriangularNorm (p - q)` on `ℤ × ℤ`. -/
def acuteTriangularDist (p q : ℤ × ℤ) : ℕ :=
  acuteTriangularNorm (p - q)

/-- Definitional formula for `PaperLib.ProbabilityTheory.acuteTriangularDist`. -/
lemma acuteTriangularDist_def (p q : ℤ × ℤ) :
    acuteTriangularDist p q = acuteTriangularNorm (p - q) := by rfl

/-- Symmetry of `acuteTriangularDist`. -/
lemma acuteTriangularDist_comm (p q : ℤ × ℤ) :
    acuteTriangularDist p q = acuteTriangularDist q p := by
  rcases p with ⟨x₁, y₁⟩
  rcases q with ⟨x₂, y₂⟩
  simp only [acuteTriangularDist_def, Prod.mk_sub_mk, acuteTriangularNorm_mk]
  omega

/-- Reflexivity of `acuteTriangularDist`. -/
@[simp, grind =]
lemma acuteTriangularDist_self (p : ℤ × ℤ) : acuteTriangularDist p p = 0 := by
  simp [acuteTriangularDist_def, acuteTriangularNorm_def]

/-- Exact transport of `acuteTriangularDist` to `Combinatorics.Grid.triangularDist` under
`acuteShearEquiv`. -/
lemma acuteTriangularDist_eq_triangularDist_shear (p q : ℤ × ℤ) :
    acuteTriangularDist p q = triangularDist (acuteShearEquiv p) (acuteShearEquiv q) := by
  rcases p with ⟨x₁, y₁⟩
  rcases q with ⟨x₂, y₂⟩
  simp only [acuteTriangularDist_def, acuteShearEquiv_apply, triangularDist_def, Prod.mk_sub_mk,
    acuteTriangularNorm_mk, triangularNorm_mk]
  omega

/-- **The acute ($\pi / 3$) planar triangular lattice graph `𝐓`** on `ℤ × ℤ`, with unit steps
`{(±1, 0), (0, ±1), (1, -1), (-1, 1)}`. -/
def acuteTriangularLatticeGraph : SimpleGraph (ℤ × ℤ) where
  Adj p q := acuteTriangularDist p q = 1
  symm.symm p q h := (acuteTriangularDist_comm q p).trans h
  loopless.irrefl p h := by simp at h

/-- Definitional adjacency characterization for `acuteTriangularLatticeGraph`. -/
@[simp, grind =]
lemma acuteTriangularLatticeGraph_adj {p q : ℤ × ℤ} :
    acuteTriangularLatticeGraph.Adj p q ↔ acuteTriangularDist p q = 1 := Iff.rfl

/-- Decidable adjacency relation on `acuteTriangularLatticeGraph`. -/
instance instDecidableRelAcuteTriangularAdj : DecidableRel acuteTriangularLatticeGraph.Adj :=
  fun p q ↦ inferInstanceAs (Decidable (acuteTriangularDist p q = 1))

/-- Graph isomorphism `acuteTriangularLatticeGraph ≃g SimpleGraph.triangularLatticeGraph` induced
by the integer shear `(x, y) ↦ (x + y, y)`. -/
def acuteTriangularIso : acuteTriangularLatticeGraph ≃g SimpleGraph.triangularLatticeGraph where
  toEquiv := acuteShearEquiv
  map_rel_iff' {p q} := by
    simp only [triangularLatticeGraph_adj, acuteTriangularLatticeGraph_adj,
      acuteTriangularDist_eq_triangularDist_shear]

/-- Forward evaluation of `acuteTriangularIso`. -/
@[simp, grind =]
lemma acuteTriangularIso_apply (p : ℤ × ℤ) : acuteTriangularIso p = (p.1 + p.2, p.2) := by rfl

/-- Explicit `6`-element neighbor finset of `p = (x, y)` in `acuteTriangularLatticeGraph`. -/
def acuteTriangularNeighbors (p : ℤ × ℤ) : Finset (ℤ × ℤ) :=
  {(p.1 + 1, p.2), (p.1 - 1, p.2), (p.1, p.2 + 1), (p.1, p.2 - 1),
   (p.1 + 1, p.2 - 1), (p.1 - 1, p.2 + 1)}

/-- Definitional formula for `acuteTriangularNeighbors`. -/
lemma acuteTriangularNeighbors_def (p : ℤ × ℤ) :
    acuteTriangularNeighbors p =
      {(p.1 + 1, p.2), (p.1 - 1, p.2), (p.1, p.2 + 1), (p.1, p.2 - 1),
       (p.1 + 1, p.2 - 1), (p.1 - 1, p.2 + 1)} := by rfl

/-- Membership in `acuteTriangularNeighbors p` characterizes adjacency in
`acuteTriangularLatticeGraph`. -/
@[simp, grind =]
lemma mem_acuteTriangularNeighbors {p q : ℤ × ℤ} :
    q ∈ acuteTriangularNeighbors p ↔ acuteTriangularLatticeGraph.Adj p q := by
  rcases p with ⟨x₁, y₁⟩
  rcases q with ⟨x₂, y₂⟩
  simp only [acuteTriangularNeighbors_def, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq,
    acuteTriangularLatticeGraph_adj, acuteTriangularDist_def, Prod.mk_sub_mk,
    acuteTriangularNorm_mk]
  omega

/-- Cardinality of `acuteTriangularNeighbors p` is `6`. -/
@[simp]
lemma card_acuteTriangularNeighbors (p : ℤ × ℤ) : (acuteTriangularNeighbors p).card = 6 := by
  rcases p with ⟨x, y⟩
  rw [acuteTriangularNeighbors_def]
  repeat rw [Finset.card_insert_of_notMem
    (by simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]; omega)]
  rfl

/-- Finite neighbor-set instance making `acuteTriangularLatticeGraph` locally finite. -/
instance instFintypeAcuteTriangularNeighborSet (p : ℤ × ℤ) :
    Fintype (acuteTriangularLatticeGraph.neighborSet p) :=
  Fintype.ofFinset (acuteTriangularNeighbors p) fun _ ↦ mem_acuteTriangularNeighbors

/-- `neighborFinset` of `p` in `acuteTriangularLatticeGraph` equals `acuteTriangularNeighbors p`. -/
@[simp]
lemma acuteTriangularLatticeGraph_neighborFinset (p : ℤ × ℤ) :
    acuteTriangularLatticeGraph.neighborFinset p = acuteTriangularNeighbors p := by
  ext q
  simp only [mem_neighborFinset, mem_acuteTriangularNeighbors]

/-- Every vertex has degree `6` in `acuteTriangularLatticeGraph`. -/
@[simp]
theorem acuteTriangularLatticeGraph_degree (p : ℤ × ℤ) :
    acuteTriangularLatticeGraph.degree p = 6 := by
  rw [← card_neighborFinset_eq_degree, acuteTriangularLatticeGraph_neighborFinset,
    card_acuteTriangularNeighbors]

/-- **Euclidean unit-edge characterization**: two lattice sites `p, q : ℤ × ℤ` are adjacent in
`acuteTriangularLatticeGraph` if and only if their acute Euclidean embeddings
`triangularCoordToEuclidean (p.1, p.2)` and `triangularCoordToEuclidean (q.1, q.2)` have Euclidean
distance `1`. -/
theorem acuteTriangularLatticeGraph_adj_iff_euclidean_dist (p q : ℤ × ℤ) :
    acuteTriangularLatticeGraph.Adj p q ↔
      dist (triangularCoordToEuclidean (p.1, p.2))
        (triangularCoordToEuclidean (q.1, q.2)) = 1 := by
  have hsq := dist_triangularCoordToEuclidean_sq ((p.1 : ℝ), (p.2 : ℝ)) ((q.1 : ℝ), (q.2 : ℝ))
  dsimp only at hsq
  refine ⟨fun hadj ↦ ?_, fun hd ↦ ?_⟩
  · have hnorm : acuteTriangularNorm (p - q) = 1 := hadj
    have hcases : (p.1 - q.1) ^ 2 + (p.1 - q.1) * (p.2 - q.2) + (p.2 - q.2) ^ 2 = 1 := by
      rcases p with ⟨x₁, y₁⟩
      rcases q with ⟨x₂, y₂⟩
      dsimp only
      simp only [Prod.mk_sub_mk, acuteTriangularNorm_mk] at hnorm
      have hb1 : (x₁ - x₂).natAbs ≤ 1 :=
        le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hnorm.le)
      have hb2 : (y₁ - y₂).natAbs ≤ 1 :=
        le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hnorm.le)
      have hb3 : (x₁ - x₂ + (y₁ - y₂)).natAbs ≤ 1 := le_trans (le_max_right _ _) hnorm.le
      have hx : x₁ - x₂ = -1 ∨ x₁ - x₂ = 0 ∨ x₁ - x₂ = 1 := by omega
      have hy : y₁ - y₂ = -1 ∨ y₁ - y₂ = 0 ∨ y₁ - y₂ = 1 := by omega
      rcases hx with hx | hx | hx <;> rcases hy with hy | hy | hy <;>
        first | (rw [hx, hy]; norm_num; done) | omega
    have hsq1 : dist (triangularCoordToEuclidean (p.1, p.2))
        (triangularCoordToEuclidean (q.1, q.2)) ^ 2 = 1 := by
      rw [hsq]
      exact_mod_cast hcases
    nlinarith [dist_nonneg (x := triangularCoordToEuclidean (p.1, p.2))
      (y := triangularCoordToEuclidean (q.1, q.2))]
  · rw [hd, one_pow] at hsq
    have hint : (p.1 - q.1) ^ 2 + (p.1 - q.1) * (p.2 - q.2) + (p.2 - q.2) ^ 2 = 1 := by
      exact_mod_cast hsq.symm
    have hsum2 : (p.1 - q.1) ^ 2 + (p.2 - q.2) ^ 2 + ((p.1 - q.1) + (p.2 - q.2)) ^ 2 = 2 := by
      linarith
    have ha : -1 ≤ p.1 - q.1 ∧ p.1 - q.1 ≤ 1 := abs_le.mp <| by
      nlinarith [sq_nonneg (p.2 - q.2), sq_nonneg ((p.1 - q.1) + (p.2 - q.2)), sq_abs (p.1 - q.1)]
    have hb : -1 ≤ p.2 - q.2 ∧ p.2 - q.2 ≤ 1 := abs_le.mp <| by
      nlinarith [sq_nonneg (p.1 - q.1), sq_nonneg ((p.1 - q.1) + (p.2 - q.2)), sq_abs (p.2 - q.2)]
    have hab : -1 ≤ (p.1 - q.1) + (p.2 - q.2) ∧ (p.1 - q.1) + (p.2 - q.2) ≤ 1 := abs_le.mp <| by
      nlinarith [sq_nonneg (p.1 - q.1), sq_nonneg (p.2 - q.2), sq_abs ((p.1 - q.1) + (p.2 - q.2))]
    have hne : p.1 - q.1 ≠ 0 ∨ p.2 - q.2 ≠ 0 := by
      by_contra! h0
      rw [h0.1, h0.2] at hint
      norm_num at hint
    rw [acuteTriangularLatticeGraph_adj, acuteTriangularDist_def, acuteTriangularNorm_def,
      Prod.fst_sub, Prod.snd_sub]
    omega

/-- Half-open discrete parallelogram box `B(c, r) = [c₁ - r, c₁ + r) × [c₂ - r, c₂ + r)` in
`ℤ × ℤ` of side length `2r`. -/
def triParallelogramBox (c : ℤ × ℤ) (r : ℕ) : Finset (ℤ × ℤ) :=
  Finset.Ico (c.1 - (r : ℤ)) (c.1 + (r : ℤ)) ×ˢ Finset.Ico (c.2 - (r : ℤ)) (c.2 + (r : ℤ))

/-- Definitional formula for `triParallelogramBox`. -/
lemma triParallelogramBox_def (c : ℤ × ℤ) (r : ℕ) :
    triParallelogramBox c r =
      Finset.Ico (c.1 - (r : ℤ)) (c.1 + (r : ℤ)) ×ˢ
        Finset.Ico (c.2 - (r : ℤ)) (c.2 + (r : ℤ)) := by rfl

/-- Membership characterization for `triParallelogramBox`. -/
@[simp, grind =]
lemma mem_triParallelogramBox {c p : ℤ × ℤ} {r : ℕ} :
    p ∈ triParallelogramBox c r ↔
      (c.1 - (r : ℤ) ≤ p.1 ∧ p.1 < c.1 + (r : ℤ)) ∧
        (c.2 - (r : ℤ) ≤ p.2 ∧ p.2 < c.2 + (r : ℤ)) := by
  simp [triParallelogramBox_def]

/-- Exact bridge between `triParallelogramBox` and `EuclideanGeometry.halfOpenBox`. -/
lemma mem_triParallelogramBox_iff_halfOpenBox {c p : ℤ × ℤ} {r : ℕ} :
    p ∈ triParallelogramBox c r ↔
      ((p.1 : ℝ), (p.2 : ℝ)) ∈ halfOpenBox ((c.1 : ℝ), (c.2 : ℝ)) (r : ℝ) := by
  rw [mem_triParallelogramBox, mem_halfOpenBox]
  dsimp only
  norm_cast

/-- Radius-`0` parallelogram box is empty. -/
@[simp]
lemma triParallelogramBox_zero (c : ℤ × ℤ) : triParallelogramBox c 0 = ∅ := by
  ext p; simp

/-- Cardinality of `triParallelogramBox c r` is `(2 * r) ^ 2`. -/
@[simp]
lemma card_triParallelogramBox (c : ℤ × ℤ) (r : ℕ) :
    (triParallelogramBox c r).card = (2 * r) ^ 2 := by
  rw [triParallelogramBox_def, Finset.card_product, Int.card_Ico, Int.card_Ico]
  have h1 : (c.1 + (r : ℤ) - (c.1 - (r : ℤ))).toNat = 2 * r := by omega
  have h2 : (c.2 + (r : ℤ) - (c.2 - (r : ℤ))).toNat = 2 * r := by omega
  rw [h1, h2, sq]

/-- Discrete parallelogram annulus `A(c; r, R) = B(c, R) \ B(c, r)` in `ℤ × ℤ`. -/
def triParallelogramAnnulus (c : ℤ × ℤ) (r R : ℕ) : Finset (ℤ × ℤ) :=
  triParallelogramBox c R \ triParallelogramBox c r

/-- Definitional formula for `triParallelogramAnnulus`. -/
lemma triParallelogramAnnulus_def (c : ℤ × ℤ) (r R : ℕ) :
    triParallelogramAnnulus c r R = triParallelogramBox c R \ triParallelogramBox c r := by rfl

/-- Membership characterization for `triParallelogramAnnulus`. -/
@[simp, grind =]
lemma mem_triParallelogramAnnulus {c p : ℤ × ℤ} {r R : ℕ} :
    p ∈ triParallelogramAnnulus c r R ↔ p ∈ triParallelogramBox c R ∧ p ∉ triParallelogramBox c r :=
  Finset.mem_sdiff

/-- When `R ≤ r`, `triParallelogramAnnulus c r R` is empty. -/
lemma triParallelogramAnnulus_eq_empty_of_le (c : ℤ × ℤ) {r R : ℕ} (h : R ≤ r) :
    triParallelogramAnnulus c r R = ∅ := by
  ext p
  simp only [mem_triParallelogramAnnulus, mem_triParallelogramBox, Finset.notMem_empty, iff_false]
  rintro ⟨⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩, hnot⟩
  exact hnot ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩

end AcuteTriangularLattice

/-! ### Section 2: Critical Site Percolation, Arm Events, and Alexander–Orbach Algebra -/

section ArmEventsAndExponents

/-- The critical site-opening density `1 / 2 ∈ [0, 1]`. -/
def criticalSiteParam : unitInterval := ⟨1 / 2, by constructor <;> norm_num⟩

/-- Coercion of `criticalSiteParam` to `ℝ` is `1 / 2`. -/
@[simp, grind =]
lemma coe_criticalSiteParam : (criticalSiteParam : ℝ) = 1 / 2 := by rfl

/-- **Critical Bernoulli site percolation measure `𝐏`** on `acuteTriangularLatticeGraph`
(`p = 1 / 2`). -/
def acuteTriangularCriticalMeasure : Measure ((ℤ × ℤ) → Bool) :=
  acuteTriangularLatticeGraph.siteMeasure criticalSiteParam

/-- Definitional formula for `acuteTriangularCriticalMeasure`. -/
lemma acuteTriangularCriticalMeasure_def :
    acuteTriangularCriticalMeasure =
      acuteTriangularLatticeGraph.siteMeasure criticalSiteParam := by rfl

instance instIsProbabilityMeasureAcuteTriangularCritical :
    IsProbabilityMeasure acuteTriangularCriticalMeasure := by
  rw [acuteTriangularCriticalMeasure_def]; infer_instance

/-- **Critical non-percolation (`θ(1/2) = 0`) on the acute triangular lattice**: transported from
Kesten's theorem `SimpleGraph.triangularLatticeGraph_siteTheta_half` via `acuteTriangularIso`. -/
theorem acuteTriangularLatticeGraph_siteTheta_critical_eq_zero (v : ℤ × ℤ) :
    acuteTriangularLatticeGraph.siteTheta criticalSiteParam v = 0 := by
  have hle : acuteTriangularLatticeGraph.siteTheta criticalSiteParam v ≤
      triangularLatticeGraph.siteTheta criticalSiteParam (acuteTriangularIso v) := by
    rw [siteTheta_def, siteTheta_def, siteMeasure_def, siteMeasure_def]
    refine precomp_bernoulliHomMeasure_real_le acuteTriangularIso.injective criticalSiteParam
      (acuteTriangularLatticeGraph.measurableSet_siteInfClusterEvent v) fun η hη ↦ ?_
    rw [mem_siteInfClusterEvent] at hη ⊢
    refine (hη.image acuteTriangularIso.injective.injOn).mono ?_
    rintro _ ⟨u, hu, rfl⟩
    rw [mem_siteCluster_iff_exists_walk] at hu ⊢
    obtain ⟨w, hw⟩ := hu
    refine ⟨w.map acuteTriangularIso.toHom, fun z hz ↦ ?_⟩
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp (Walk.support_map _ w ▸ hz)
    exact hw p hp
  have hhalf : criticalSiteParam = ⟨1 / 2, by norm_num⟩ := Subtype.ext rfl
  rw [hhalf, triangularLatticeGraph_siteTheta_half (acuteTriangularIso v)] at hle
  exact le_antisymm hle measureReal_nonneg

/-- Complex acute embedding `(x + y / 2) + (√3 / 2) y i` of a lattice site `p : ℤ × ℤ`. -/
def acuteSiteComplex (p : ℤ × ℤ) : ℂ :=
  ⟨(p.1 : ℝ) + (p.2 : ℝ) / 2, (Real.sqrt 3 / 2) * (p.2 : ℝ)⟩

/-- Shifted complex center `Φ(c₁ - 1/2, c₂ - 1/2)` of the half-open parallelogram `B(c, r)`. -/
def acuteBoxCenterComplex (c : ℤ × ℤ) : ℂ :=
  ⟨((c.1 : ℝ) - 1 / 2) + ((c.2 : ℝ) - 1 / 2) / 2, (Real.sqrt 3 / 2) * ((c.2 : ℝ) - 1 / 2)⟩

private lemma acuteSiteComplex_ne_acuteBoxCenterComplex (c p : ℤ × ℤ) :
    acuteSiteComplex p ≠ acuteBoxCenterComplex c := by
  intro heq
  have him : (acuteSiteComplex p).im = (acuteBoxCenterComplex c).im := congrArg Complex.im heq
  dsimp only [acuteSiteComplex, acuteBoxCenterComplex] at him
  have hsqrt_ne : (Real.sqrt 3 / 2 : ℝ) ≠ 0 := by positivity
  have hy := mul_left_cancel₀ hsqrt_ne him
  have hint : ((2 * p.2 - 2 * c.2 + 1 : ℤ) : ℝ) = 0 := by push_cast; linarith
  have hz : 2 * p.2 - 2 * c.2 + 1 = 0 := Int.cast_eq_zero.mp hint
  omega

/-- Strict clockwise cyclic angular ordering of `j` outer endpoints `v : Fin j → ℤ × ℤ` around the
shifted center of `B(c, r)`. -/
def IsClockwiseAroundCenter (c : ℤ × ℤ) {j : ℕ} (v : Fin j → ℤ × ℤ) : Prop :=
  ∃ θ : Fin j → ℝ, StrictAnti θ ∧ (∀ i₁ i₂ : Fin j, θ i₁ - θ i₂ < 2 * Real.pi) ∧
    ∀ i : Fin j, ∃ ρ : ℝ, 0 < ρ ∧
      acuteSiteComplex (v i) - acuteBoxCenterComplex c =
        (ρ : ℂ) * (Complex.cos (θ i) + Complex.sin (θ i) * Complex.I)

private lemma isClockwiseAroundCenter_fin_one (c : ℤ × ℤ) (v : Fin 1 → ℤ × ℤ) :
    IsClockwiseAroundCenter c v := by
  let z : ℂ := acuteSiteComplex (v 0) - acuteBoxCenterComplex c
  have hz : z ≠ 0 := sub_ne_zero.mpr (acuteSiteComplex_ne_acuteBoxCenterComplex c (v 0))
  refine ⟨fun _ ↦ z.arg, fun i₁ i₂ hlt ↦ ?_, fun i₁ i₂ ↦ ?_, fun i ↦ ?_⟩
  · fin_cases i₁; fin_cases i₂; exact (lt_irrefl _ hlt).elim
  · fin_cases i₁; fin_cases i₂; simp [Real.pi_pos]
  · fin_cases i
    exact ⟨‖z‖, norm_pos_iff.mpr hz, (Complex.norm_mul_cos_add_sin_mul_I z).symm⟩

/-- Predicate asserting that `w : acuteTriangularLatticeGraph.Walk u v` is a simple monochromatic
arm of color `col` inside `triParallelogramAnnulus c r R` from `B(c, r)` to `(B(c, R))ᶜ`. -/
def IsAnnulusArm (c : ℤ × ℤ) (r R : ℕ) (col : Bool) (ω : (ℤ × ℤ) → Bool)
    {u v : ℤ × ℤ} (w : acuteTriangularLatticeGraph.Walk u v) : Prop :=
  w.IsPath ∧
    (∀ z ∈ w.support, z ∈ triParallelogramAnnulus c r R ∧ ω z = col) ∧
    (∃ x ∈ triParallelogramBox c r, acuteTriangularLatticeGraph.Adj x u) ∧
    (∃ y ∉ triParallelogramBox c R, acuteTriangularLatticeGraph.Adj v y)

/-- **Polychromatic/clockwise `j`-arm crossing event** `𝒜_{j, σ}(c; r, R)` on
`acuteTriangularLatticeGraph`. -/
def triArmEvent (c : ℤ × ℤ) {j : ℕ} (σ : Fin j → Bool) (r R : ℕ) : Set ((ℤ × ℤ) → Bool) :=
  {ω | ∃ (u v : Fin j → ℤ × ℤ) (w : ∀ i : Fin j, acuteTriangularLatticeGraph.Walk (u i) (v i)),
    (∀ i : Fin j, IsAnnulusArm c r R (σ i) ω (w i)) ∧
    (∀ i₁ i₂ : Fin j, i₁ ≠ i₂ → ∀ z ∈ (w i₁).support, z ∉ (w i₂).support) ∧
    IsClockwiseAroundCenter c v}

/-- Definitional formula for `triArmEvent`. -/
lemma triArmEvent_def (c : ℤ × ℤ) {j : ℕ} (σ : Fin j → Bool) (r R : ℕ) :
    triArmEvent c σ r R =
      {ω | ∃ (u v : Fin j → ℤ × ℤ) (w : ∀ i : Fin j, acuteTriangularLatticeGraph.Walk (u i) (v i)),
        (∀ i : Fin j, IsAnnulusArm c r R (σ i) ω (w i)) ∧
        (∀ i₁ i₂ : Fin j, i₁ ≠ i₂ → ∀ z ∈ (w i₁).support, z ∉ (w i₂).support) ∧
        IsClockwiseAroundCenter c v} := by rfl

/-- **Upper half-plane `j`-arm crossing event** `𝒜^h_{j, σ}(r, R)` (`{(x, y) | y > 0}`). -/
def triHalfPlaneArmEvent {j : ℕ} (σ : Fin j → Bool) (r R : ℕ) : Set ((ℤ × ℤ) → Bool) :=
  {ω | ∃ (u v : Fin j → ℤ × ℤ) (w : ∀ i : Fin j, acuteTriangularLatticeGraph.Walk (u i) (v i)),
    (∀ i : Fin j, IsAnnulusArm 0 r R (σ i) ω (w i) ∧ ∀ z ∈ (w i).support, 0 < z.2) ∧
    (∀ i₁ i₂ : Fin j, i₁ ≠ i₂ → ∀ z ∈ (w i₁).support, z ∉ (w i₂).support) ∧
    IsClockwiseAroundCenter 0 v}

/-- Definitional formula for `triHalfPlaneArmEvent`. -/
lemma triHalfPlaneArmEvent_def {j : ℕ} (σ : Fin j → Bool) (r R : ℕ) :
    triHalfPlaneArmEvent σ r R =
      {ω | ∃ (u v : Fin j → ℤ × ℤ) (w : ∀ i : Fin j, acuteTriangularLatticeGraph.Walk (u i) (v i)),
        (∀ i : Fin j, IsAnnulusArm 0 r R (σ i) ω (w i) ∧ ∀ z ∈ (w i).support, 0 < z.2) ∧
        (∀ i₁ i₂ : Fin j, i₁ ≠ i₂ → ∀ z ∈ (w i₁).support, z ∉ (w i₂).support) ∧
        IsClockwiseAroundCenter 0 v} := by rfl

private lemma measurableSet_of_dependsOnlyOn_finset (T : Finset (ℤ × ℤ))
    {E : Set ((ℤ × ℤ) → Bool)}
    (hdep : ∀ ω₁ ω₂ : (ℤ × ℤ) → Bool, (∀ z ∈ T, ω₁ z = ω₂ z) → (ω₁ ∈ E ↔ ω₂ ∈ E)) :
    MeasurableSet E := by
  classical
  let extT : (↥(T : Set (ℤ × ℤ)) → Bool) → ((ℤ × ℤ) → Bool) :=
    fun η z ↦ if hz : z ∈ T then η ⟨z, hz⟩ else false
  let resT : ((ℤ × ℤ) → Bool) → (↥(T : Set (ℤ × ℤ)) → Bool) := (T : Set (ℤ × ℤ)).domRestrict
  have hpre : E = resT ⁻¹' (extT ⁻¹' E) := by
    ext ω
    exact hdep ω (extT (resT ω)) fun z hz ↦ by simp [extT, resT, hz]
  have hm_top : MeasurableSet (extT ⁻¹' E) := by
    rw [measurableSpace_pi_bool_eq_top]
    trivial
  have hm_res : Measurable resT :=
    Measurable.of_eval fun z : ↥(T : Set (ℤ × ℤ)) ↦ measurable_pi_apply z.1
  rw [hpre]
  exact hm_top.preimage hm_res

/-- Product measurability of `triArmEvent c σ r R`. -/
theorem measurableSet_triArmEvent (c : ℤ × ℤ) {j : ℕ} (σ : Fin j → Bool) (r R : ℕ) :
    MeasurableSet (triArmEvent c σ r R) := by
  refine measurableSet_of_dependsOnlyOn_finset (triParallelogramAnnulus c r R) fun ω₁ ω₂ heq ↦ ?_
  simp only [triArmEvent_def, mem_ofPred_eq]
  refine exists_congr fun u ↦ exists_congr fun v ↦ exists_congr fun w ↦
    and_congr_left fun _ ↦ forall_congr' fun i ↦ ?_
  simp only [IsAnnulusArm]
  exact and_congr_right fun _ ↦ and_congr_left fun _ ↦ forall₂_congr fun z _ ↦
    and_congr_right fun hzA ↦ by rw [heq z hzA]

/-- Product measurability of `triHalfPlaneArmEvent σ r R`. -/
theorem measurableSet_triHalfPlaneArmEvent {j : ℕ} (σ : Fin j → Bool) (r R : ℕ) :
    MeasurableSet (triHalfPlaneArmEvent σ r R) := by
  refine measurableSet_of_dependsOnlyOn_finset (triParallelogramAnnulus 0 r R) fun ω₁ ω₂ heq ↦ ?_
  simp only [triHalfPlaneArmEvent_def, mem_ofPred_eq]
  refine exists_congr fun u ↦ exists_congr fun v ↦ exists_congr fun w ↦
    and_congr_left fun _ ↦ forall_congr' fun i ↦ and_congr_left fun _ ↦ ?_
  simp only [IsAnnulusArm]
  exact and_congr_right fun _ ↦ and_congr_left fun _ ↦ forall₂_congr fun z _ ↦
    and_congr_right fun hzA ↦ by rw [heq z hzA]

/-- Critical `j`-arm probability `A_{j, σ}(r, R) = 𝐏(𝒜_{j, σ}(0; r, R))`. -/
def triArmProb {j : ℕ} (σ : Fin j → Bool) (r R : ℕ) : ℝ :=
  acuteTriangularCriticalMeasure.real (triArmEvent 0 σ r R)

/-- Definitional formula for `triArmProb`. -/
lemma triArmProb_def {j : ℕ} (σ : Fin j → Bool) (r R : ℕ) :
    triArmProb σ r R = acuteTriangularCriticalMeasure.real (triArmEvent 0 σ r R) := by rfl

/-- Critical open one-arm probability `A_1(r, R) = A_{1, (true)}(r, R)`. -/
def triOneArmProb (r R : ℕ) : ℝ :=
  triArmProb ![true] r R

/-- Definitional formula for `triOneArmProb`. -/
lemma triOneArmProb_def (r R : ℕ) : triOneArmProb r R = triArmProb ![true] r R := by rfl

/-- Critical upper-half-plane `j`-arm probability `A^h_{j, σ}(r, R)`. -/
def triHalfPlaneArmProb {j : ℕ} (σ : Fin j → Bool) (r R : ℕ) : ℝ :=
  acuteTriangularCriticalMeasure.real (triHalfPlaneArmEvent σ r R)

/-- Definitional formula for `triHalfPlaneArmProb`. -/
lemma triHalfPlaneArmProb_def {j : ℕ} (σ : Fin j → Bool) (r R : ℕ) :
    triHalfPlaneArmProb σ r R =
      acuteTriangularCriticalMeasure.real (triHalfPlaneArmEvent σ r R) := by rfl

/-- When `j ≥ 1` and `R ≤ r`, `triArmEvent c σ r R` is empty and `triArmProb σ r R = 0`. -/
theorem triArmProb_eq_zero_of_le {j : ℕ} (hj : 1 ≤ j) (σ : Fin j → Bool) {r R : ℕ} (h : R ≤ r) :
    triArmProb σ r R = 0 := by
  have hemp : triArmEvent 0 σ r R = ∅ := by
    ext ω
    simp only [triArmEvent_def, mem_ofPred_eq, mem_empty_iff_false, iff_false]
    rintro ⟨u, v, w, hA, _, _⟩
    let i₀ : Fin j := ⟨0, hj⟩
    have hmem := ((hA i₀).2.1 (u i₀) (w i₀).start_mem_support).1
    rw [triParallelogramAnnulus_eq_empty_of_le 0 h] at hmem
    exact Finset.notMem_empty _ hmem
  rw [triArmProb_def, hemp, measureReal_empty]

/-- **Nontrivial base-case lower bound (`A_1(1, 2) ≥ 1 / 2 > 0`)**: every configuration opening site
`(1, 0) ∈ A(0; 1, 2)` realizes an open `1`-arm crossing between `(0, 0) ∈ B(0, 1)` and
`(2, 0) ∉ B(0, 2)`. -/
theorem half_le_triOneArmProb_one_two :
    (1 / 2 : ℝ) ≤ triOneArmProb 1 2 ∧ 0 < triOneArmProb 1 2 := by
  have hsub : {ω : (ℤ × ℤ) → Bool | ω (1, 0) = true} ⊆ triArmEvent 0 ![true] 1 2 := by
    intro ω hω
    refine ⟨fun _ ↦ (1, 0), fun _ ↦ (1, 0), fun _ ↦ Walk.nil, fun i ↦ ?_,
      fun i₁ i₂ hne ↦ by fin_cases i₁; fin_cases i₂; exact (hne rfl).elim,
      isClockwiseAroundCenter_fin_one 0 _⟩
    fin_cases i
    refine ⟨Walk.IsPath.nil, fun z hz ↦ ?_, ⟨(0, 0), by decide, by decide⟩,
      ⟨(2, 0), by decide, by decide⟩⟩
    rw [List.mem_singleton.mp hz]
    exact ⟨by decide, hω⟩
  have heval : acuteTriangularCriticalMeasure.real {ω : (ℤ × ℤ) → Bool | ω (1, 0) = true} =
      1 / 2 := by
    rw [acuteTriangularCriticalMeasure_def, siteMeasure_def, bernoulliHomMeasure_def,
      bernoulliProdMeasure_real_eval_true, coe_criticalSiteParam]
  have hle : (1 / 2 : ℝ) ≤ triOneArmProb 1 2 := by
    rw [triOneArmProb_def, triArmProb_def, ← heval]
    exact measureReal_mono hsub
  exact ⟨hle, by linarith⟩

/-- Predicate for non-constant (`polychromatic`) color sequences `σ : Fin j → Bool`. -/
def IsNonConstantColors {j : ℕ} (σ : Fin j → Bool) : Prop :=
  ∃ i₁ i₂ : Fin j, σ i₁ ≠ σ i₂

/-- Predicate for constant (`monochromatic`) color sequences `σ : Fin j → Bool`. -/
def IsMonochromaticColors {j : ℕ} (σ : Fin j → Bool) : Prop :=
  ∀ i₁ i₂ : Fin j, σ i₁ = σ i₂

/-- Critical full-plane polychromatic `j`-arm exponent `α_j = (j² - 1) / 12` (`j ≥ 2`). -/
def polychromaticArmExponent (j : ℕ) : ℝ :=
  ((j : ℝ) ^ 2 - 1) / 12

/-- Definitional formula for `polychromaticArmExponent`. -/
lemma polychromaticArmExponent_def (j : ℕ) :
    polychromaticArmExponent j = ((j : ℝ) ^ 2 - 1) / 12 := by rfl

/-- Critical upper-half-plane `j`-arm exponent `α_j^h = j (j + 1) / 6`. -/
def halfPlaneArmExponent (j : ℕ) : ℝ :=
  (j : ℝ) * ((j : ℝ) + 1) / 6

/-- Definitional formula for `halfPlaneArmExponent`. -/
lemma halfPlaneArmExponent_def (j : ℕ) :
    halfPlaneArmExponent j = (j : ℝ) * ((j : ℝ) + 1) / 6 := by rfl

/-- Critical planar one-arm exponent `α_1 = 5 / 48`. -/
def oneArmExponent : ℝ := 5 / 48

/-- Definitional value of `oneArmExponent`. -/
lemma oneArmExponent_def : oneArmExponent = 5 / 48 := by rfl

/-- Critical planar percolation cluster volume-growth exponent `D = 2 - 5 / 48 = 91 / 48`. -/
def volumeGrowthExponent : ℝ := 91 / 48

/-- Definitional value of `volumeGrowthExponent`. -/
lemma volumeGrowthExponent_def : volumeGrowthExponent = 91 / 48 := by rfl

/-- Exact hyperscaling relation `2 - oneArmExponent = volumeGrowthExponent`. -/
@[simp]
lemma two_sub_oneArmExponent : 2 - oneArmExponent = volumeGrowthExponent := by
  norm_num [oneArmExponent, volumeGrowthExponent]

/-- IIC spectral dimension formula `d_s(β) = 2 * (91 / 48) / (91 / 48 + β)`. -/
def iicSpectralDimension (β : ℝ) : ℝ :=
  2 * volumeGrowthExponent / (volumeGrowthExponent + β)

/-- Definitional formula for `iicSpectralDimension`. -/
lemma iicSpectralDimension_def (β : ℝ) :
    iicSpectralDimension β = 2 * volumeGrowthExponent / (volumeGrowthExponent + β) := by rfl

/-- Exact polychromatic arm exponents `α_2 = 1/4`, `α_4 = 5/4`, `α_6 = 35/12 > 2`. -/
theorem polychromaticArmExponent_two_four_six :
    polychromaticArmExponent 2 = 1 / 4 ∧
      polychromaticArmExponent 4 = 5 / 4 ∧
      polychromaticArmExponent 6 = 35 / 12 ∧
      2 < polychromaticArmExponent 6 := by
  norm_num [polychromaticArmExponent_def]

/-- Exact half-plane arm exponents `α_1^h = 1/3`, `α_2^h = 1`, `α_3^h = 2 > 1`. -/
theorem halfPlaneArmExponent_one_two_three :
    halfPlaneArmExponent 1 = 1 / 3 ∧
      halfPlaneArmExponent 2 = 1 ∧
      halfPlaneArmExponent 3 = 2 ∧
      1 < halfPlaneArmExponent 3 := by
  norm_num [halfPlaneArmExponent_def]

/-- **Alexander–Orbach IIC spectral-dimension bounds**: for `β ∈ [3 / 4, 4 / 3]`,
`iicSpectralDimension β ∈ [182 / 155, 182 / 127]` with `182 / 127 < 1.4331`. -/
theorem iicSpectralDimension_bounds_of_mem_Icc {β : ℝ} (hβ : β ∈ Icc (3 / 4 : ℝ) (4 / 3)) :
    iicSpectralDimension β ∈ Icc (182 / 155 : ℝ) (182 / 127) ∧
      (182 / 127 : ℝ) < 14331 / 10000 := by
  rcases hβ with ⟨hlo, hhi⟩
  rw [iicSpectralDimension_def, volumeGrowthExponent]
  have hden_pos : (0 : ℝ) < 91 / 48 + β := by linarith
  refine ⟨⟨?_, ?_⟩, by norm_num⟩
  · rw [le_div_iff₀ hden_pos]
    linarith
  · rw [div_le_iff₀ hden_pos]
    linarith

/-- **Alexander–Orbach `4 / 3` threshold**: for `β > -91 / 48`, `d_s(β) < 4 / 3 ↔ β > 91 / 96`. -/
theorem iicSpectralDimension_lt_four_thirds_iff {β : ℝ} (hβ : -91 / 48 < β) :
    iicSpectralDimension β < 4 / 3 ↔ 91 / 96 < β := by
  rw [iicSpectralDimension_def, volumeGrowthExponent]
  have hden_pos : (0 : ℝ) < 91 / 48 + β := by linarith
  rw [div_lt_iff₀ hden_pos]
  constructor <;> intro h <;> linarith

end ArmEventsAndExponents

/-! ### Section 3: Planar IIC Law, Cluster SRW, and Published Arm/Random-Media Pillars -/

section IICAndPillars

/-- Restriction of a site configuration `ω : (ℤ × ℤ) → Bool` to the parallelogram box `B(0, r)`. -/
def boxCylinderRestriction (r : ℕ) (ω : (ℤ × ℤ) → Bool) : ↥(triParallelogramBox 0 r) → Bool :=
  fun x ↦ ω x.1

/-- Finite-space total variation distance `(1 / 2) * ∑ a, |μ.real {a} - ν.real {a}|`. -/
def totalVariationFiniteMeasure {α : Type*} [Fintype α] [MeasurableSpace α]
    (μ ν : Measure α) : ℝ :=
  (1 / 2 : ℝ) * ∑ a : α, |μ.real {a} - ν.real {a}|

/-- Origin-to-exterior open arm connection event `{0 ↔ B(0, N)ᶜ}` in
`acuteTriangularLatticeGraph`. -/
def originOneArmEvent (N : ℕ) : Set ((ℤ × ℤ) → Bool) :=
  {ω | ∃ y ∉ triParallelogramBox 0 N, y ∈ acuteTriangularLatticeGraph.siteCluster ω 0}

/-- Definitional formula for `originOneArmEvent`. -/
lemma originOneArmEvent_def (N : ℕ) :
    originOneArmEvent N =
      {ω | ∃ y ∉ triParallelogramBox 0 N, y ∈ acuteTriangularLatticeGraph.siteCluster ω 0} := by
  rfl

/-- Critical probability `𝐏(0 ↔ B(0, N)ᶜ)` of `originOneArmEvent N` at `p_c = 1 / 2`. -/
def originOneArmProb (N : ℕ) : ℝ :=
  acuteTriangularCriticalMeasure.real (originOneArmEvent N)

/-- Definitional formula for `originOneArmProb`. -/
lemma originOneArmProb_def (N : ℕ) :
    originOneArmProb N = acuteTriangularCriticalMeasure.real (originOneArmEvent N) := by rfl

/-- **Kesten planar critical incipient infinite cluster (IIC) measure** (Kesten 1986): a
probability measure `Q` on site configurations supported on `{ω | |C_ω(0)| = ∞}` whose finite-box
cylinder probabilities equal the `N → ∞` limit of critical `p_c = 1 / 2` site percolation
conditioned on `originOneArmEvent N` (`{0 ↔ B(0, N)ᶜ}`). -/
def IsKestenPlanarIICMeasure (Q : Measure ((ℤ × ℤ) → Bool)) : Prop :=
  IsProbabilityMeasure Q ∧
    Q (acuteTriangularLatticeGraph.siteInfClusterEvent 0) = 1 ∧
    ∀ (r : ℕ), 1 ≤ r → ∀ E : Set (↥(triParallelogramBox 0 r) → Bool),
      Tendsto
        (fun N : ℕ ↦
          acuteTriangularCriticalMeasure.real
              ((boxCylinderRestriction r ⁻¹' E) ∩ originOneArmEvent N) /
            originOneArmProb N)
        atTop (𝓝 (Q.real (boxCylinderRestriction r ⁻¹' E)))

/-- Definitional formula for `IsKestenPlanarIICMeasure`. -/
lemma isKestenPlanarIICMeasure_def (Q : Measure ((ℤ × ℤ) → Bool)) :
    IsKestenPlanarIICMeasure Q =
      (IsProbabilityMeasure Q ∧
        Q (acuteTriangularLatticeGraph.siteInfClusterEvent 0) = 1 ∧
        ∀ (r : ℕ), 1 ≤ r → ∀ E : Set (↥(triParallelogramBox 0 r) → Bool),
          Tendsto
            (fun N : ℕ ↦
              acuteTriangularCriticalMeasure.real
                  ((boxCylinderRestriction r ⁻¹' E) ∩ originOneArmEvent N) /
                originOneArmProb N)
            atTop (𝓝 (Q.real (boxCylinderRestriction r ⁻¹' E)))) := by rfl

/-- Compatibility alias for `IsKestenPlanarIICMeasure`. -/
abbrev IsPlanarCriticalIICLaw (P_IIC : Measure ((ℤ × ℤ) → Bool)) : Prop :=
  IsKestenPlanarIICMeasure P_IIC

/-- Every Kesten planar critical IIC measure is a probability measure. -/
lemma IsKestenPlanarIICMeasure.isProbabilityMeasure {Q : Measure ((ℤ × ℤ) → Bool)}
    (hQ : IsKestenPlanarIICMeasure Q) : IsProbabilityMeasure Q := hQ.1

/-- Definitional formula for `IsPlanarCriticalIICLaw`. -/
lemma isPlanarCriticalIICLaw_def (P_IIC : Measure ((ℤ × ℤ) → Bool)) :
    IsPlanarCriticalIICLaw P_IIC = IsKestenPlanarIICMeasure P_IIC := by rfl

/-- Finset of open neighbors of `x` in `acuteTriangularLatticeGraph` under configuration `ω`. -/
def openNeighborFinset (ω : (ℤ × ℤ) → Bool) (x : ℤ × ℤ) : Finset (ℤ × ℤ) :=
  (acuteTriangularNeighbors x).filter fun y ↦ ω y = true

/-- `t`-step transition kernel `p_t^ω(x, y)` of the discrete-time simple random walk on open
neighbors in `acuteTriangularLatticeGraph`. -/
def clusterSRWHeatKernel (ω : (ℤ × ℤ) → Bool) : ℕ → (ℤ × ℤ) → (ℤ × ℤ) → ℝ
  | 0, x, y => if x = y then 1 else 0
  | t + 1, x, y =>
      let N := openNeighborFinset ω x
      if N.Nonempty then
        (N.card : ℝ)⁻¹ * ∑ z ∈ N, clusterSRWHeatKernel ω t z y
      else
        if x = y then 1 else 0

/-- At `t = 0`, `clusterSRWHeatKernel ω 0 x x = 1`. -/
@[simp, grind =]
lemma clusterSRWHeatKernel_zero_self (ω : (ℤ × ℤ) → Bool) (x : ℤ × ℤ) :
    clusterSRWHeatKernel ω 0 x x = 1 := by simp [clusterSRWHeatKernel]

/-- `t`-step transition probability of the cluster SRW killed upon exiting `B(0, n)`. -/
def killedClusterSRWProb (ω : (ℤ × ℤ) → Bool) (n : ℕ) : ℕ → (ℤ × ℤ) → (ℤ × ℤ) → ℝ
  | 0, x, y => if x ∈ triParallelogramBox 0 n ∧ x = y then 1 else 0
  | t + 1, x, y =>
      if x ∈ triParallelogramBox 0 n then
        let N := openNeighborFinset ω x
        if N.Nonempty then
          (N.card : ℝ)⁻¹ * ∑ z ∈ N, killedClusterSRWProb ω n t z y
        else
          if x = y then 1 else 0
      else 0

/-- Expected first exit time `E_0^ω[τ_n] = ∑_{t=0}^∞ P_0^ω(τ_n > t) ∈ ℝ≥0∞` of the cluster SRW from
`triParallelogramBox 0 n`. -/
def clusterSRWExpectedExitTime (ω : (ℤ × ℤ) → Bool) (n : ℕ) : ℝ≥0∞ :=
  ∑' t : ℕ, ENNReal.ofReal (∑ y ∈ triParallelogramBox 0 n, killedClusterSRWProb ω n t 0 y)

/-- Definitional formula for `clusterSRWExpectedExitTime`. -/
lemma clusterSRWExpectedExitTime_def (ω : (ℤ × ℤ) → Bool) (n : ℕ) :
    clusterSRWExpectedExitTime ω n =
      ∑' t : ℕ, ENNReal.ofReal (∑ y ∈ triParallelogramBox 0 n, killedClusterSRWProb ω n t 0 y) := by
  rfl

/-- At radius `n = 0`, `B(0, 0) = ∅`, so the expected exit time vanishes identically. -/
@[simp]
lemma clusterSRWExpectedExitTime_zero (ω : (ℤ × ℤ) → Bool) :
    clusterSRWExpectedExitTime ω 0 = 0 := by
  simp [clusterSRWExpectedExitTime_def]

/-- Effective resistance from `0` to `(B(0, n))ᶜ` in the open cluster of `0` restricted to the
finite vertex set `B(0, n + 1)`. -/
def clusterBoxEffectiveResistance (ω : (ℤ × ℤ) → Bool) (n : ℕ) : ℝ :=
  let V := ↥(triParallelogramBox 0 (n + 1))
  let G : SimpleGraph V := (acuteTriangularLatticeGraph.siteOpenGraph ω).induce (SetLike.coe _)
  let A : Set V := {x : V | x.1 = 0}
  let B : Set V := {x : V | x.1 ∉ triParallelogramBox 0 n}
  (effectiveConductance G.unitConductance A B)⁻¹

/-- Point-to-point free effective resistance `R_eff^ω(x, y)` between `x` and `y` in the infinite
open subgraph of `acuteTriangularLatticeGraph` (infimum of finite-box effective resistances over
radii `m` in which `x` and `y` are openly connected; `0` if `x = y` or `y ∉ C_ω(x)`). -/
def clusterPointEffectiveResistance (ω : (ℤ × ℤ) → Bool) (x y : ℤ × ℤ) : ℝ :=
  sInf {r : ℝ | ∃ (m : ℕ) (hx : x ∈ triParallelogramBox 0 m)
    (hy : y ∈ triParallelogramBox 0 m),
    let G : SimpleGraph ↥(triParallelogramBox 0 m) :=
      (acuteTriangularLatticeGraph.siteOpenGraph ω).induce (SetLike.coe _)
    G.Reachable ⟨x, hx⟩ ⟨y, hy⟩ ∧
      r = effectiveResistance G.unitConductance ⟨x, hx⟩ ⟨y, hy⟩}

/-- Definitional formula for `clusterPointEffectiveResistance`. -/
lemma clusterPointEffectiveResistance_def (ω : (ℤ × ℤ) → Bool) (x y : ℤ × ℤ) :
    clusterPointEffectiveResistance ω x y =
      sInf {r : ℝ | ∃ (m : ℕ) (hx : x ∈ triParallelogramBox 0 m)
        (hy : y ∈ triParallelogramBox 0 m),
        let G : SimpleGraph ↥(triParallelogramBox 0 m) :=
          (acuteTriangularLatticeGraph.siteOpenGraph ω).induce (SetLike.coe _)
        G.Reachable ⟨x, hx⟩ ⟨y, hy⟩ ∧
          r = effectiveResistance G.unitConductance ⟨x, hx⟩ ⟨y, hy⟩} := by rfl

/-- Self point-to-point effective resistance vanishes. -/
@[simp, grind =]
lemma clusterPointEffectiveResistance_self (ω : (ℤ × ℤ) → Bool) (x : ℤ × ℤ) :
    clusterPointEffectiveResistance ω x x = 0 := by
  have hnonneg : ∀ r ∈ {r : ℝ | ∃ (m : ℕ) (hx : x ∈ triParallelogramBox 0 m)
      (hy : x ∈ triParallelogramBox 0 m),
      let G : SimpleGraph ↥(triParallelogramBox 0 m) :=
        (acuteTriangularLatticeGraph.siteOpenGraph ω).induce (SetLike.coe _)
      G.Reachable ⟨x, hx⟩ ⟨x, hy⟩ ∧
        r = effectiveResistance G.unitConductance ⟨x, hx⟩ ⟨x, hy⟩}, 0 ≤ r := by
    rintro _ ⟨_, _, _, _, rfl⟩
    exact effectiveResistance_nonneg _ _ _
  refine le_antisymm ?_ (Real.sInf_nonneg hnonneg)
  let m : ℕ := max x.1.natAbs x.2.natAbs + 1
  have hx : x ∈ triParallelogramBox 0 m := by
    rcases x with ⟨x₁, x₂⟩
    simp only [mem_triParallelogramBox, Prod.fst_zero, Prod.snd_zero, m]
    omega
  have h0_mem : (0 : ℝ) ∈ {r : ℝ | ∃ (m : ℕ) (hx : x ∈ triParallelogramBox 0 m)
      (hy : x ∈ triParallelogramBox 0 m),
      let G : SimpleGraph ↥(triParallelogramBox 0 m) :=
        (acuteTriangularLatticeGraph.siteOpenGraph ω).induce (SetLike.coe _)
      G.Reachable ⟨x, hx⟩ ⟨x, hy⟩ ∧
        r = effectiveResistance G.unitConductance ⟨x, hx⟩ ⟨x, hy⟩} :=
    ⟨m, hx, hx, Reachable.refl _, (effectiveResistance_self _ _).symm⟩
  exact csInf_le ⟨0, hnonneg⟩ h0_mem

/-- Maximum point-to-point effective resistance `sup_{x ∈ C_ω(0) ∩ B(0, n)} R_eff^ω(0, x)` from `0`
across its open cluster inside `B(0, n)`. -/
def clusterMaxPointEffectiveResistance (ω : (ℤ × ℤ) → Bool) (n : ℕ) : ℝ :=
  sSup (clusterPointEffectiveResistance ω 0 ''
    (acuteTriangularLatticeGraph.siteCluster ω 0 ∩ (triParallelogramBox 0 n : Set (ℤ × ℤ))))

/-- Definitional formula for `clusterMaxPointEffectiveResistance`. -/
lemma clusterMaxPointEffectiveResistance_def (ω : (ℤ × ℤ) → Bool) (n : ℕ) :
    clusterMaxPointEffectiveResistance ω n =
      sSup (clusterPointEffectiveResistance ω 0 ''
        (acuteTriangularLatticeGraph.siteCluster ω 0 ∩
          (triParallelogramBox 0 n : Set (ℤ × ℤ)))) := by rfl

/-- At radius `n = 0`, `B(0, 0) = ∅`, so `clusterMaxPointEffectiveResistance ω 0 = 0`. -/
@[simp]
lemma clusterMaxPointEffectiveResistance_zero (ω : (ℤ × ℤ) → Bool) :
    clusterMaxPointEffectiveResistance ω 0 = 0 := by
  simp [clusterMaxPointEffectiveResistance_def]

/-- **Nolin quasi-multiplicativity of planar critical arm probabilities**: for every `j ≥ 1` and
color sequence `σ : Fin j → Bool`, there exist `n₀ : ℕ` and `C ∈ (0, 1)` such that both full-plane
and half-plane `j`-arm probabilities are quasi-multiplicative across all `n₀ ≤ n₁ < n₂ < n₃`.

Reference: P. Nolin, *Near-critical percolation in two dimensions*, Electron. J. Probab. **13**
(2008), no. 55, 1562–1623, Proposition 16. -/
megatheorem nolin_arm_quasi_multiplicativity {j : ℕ} (hj : 1 ≤ j) (σ : Fin j → Bool) :
    ∃ (n₀ : ℕ) (C : ℝ), 1 ≤ n₀ ∧ C ∈ Ioo (0 : ℝ) 1 ∧
      ∀ n₁ n₂ n₃ : ℕ, n₀ ≤ n₁ → n₁ < n₂ → n₂ < n₃ →
        C * triArmProb σ n₁ n₂ * triArmProb σ n₂ n₃ ≤ triArmProb σ n₁ n₃ ∧
        triArmProb σ n₁ n₃ ≤ triArmProb σ n₁ n₂ * triArmProb σ n₂ n₃ ∧
        C * triHalfPlaneArmProb σ n₁ n₂ * triHalfPlaneArmProb σ n₂ n₃ ≤
          triHalfPlaneArmProb σ n₁ n₃ ∧
        triHalfPlaneArmProb σ n₁ n₃ ≤
          triHalfPlaneArmProb σ n₁ n₂ * triHalfPlaneArmProb σ n₂ n₃

/-- **Smirnov–Werner critical planar polychromatic and half-plane arm exponents**: exact
scale-separated power-law asymptotics with positive multiplicative prefactors (`2 * r ≤ R`) for
full-plane polychromatic `j`-arm probabilities (`α_j = (j² - 1)/12`, `j ≥ 2`) and half-plane `j`-arm
probabilities (`α_j^h = j(j+1)/6`, `j ≥ 1`).

Reference: S. Smirnov and W. Werner, *Critical exponents for two-dimensional percolation*, Math.
Res. Lett. **8** (2001), no. 5–6, 729–744, Theorems 3 and 4. -/
megatheorem smirnov_werner_arm_exponents {ζ : ℝ} (hzeta : 0 < ζ) :
    (∀ (j : ℕ), 1 < j → ∀ σ : Fin j → Bool, IsNonConstantColors σ →
      ∃ ρ₀ : ℕ, 1 ≤ ρ₀ ∧ ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
        ∀ r R : ℕ, ρ₀ ≤ r → 2 * r ≤ R →
          triArmProb σ r R ∈ Icc
            (c * ((R : ℝ) / (r : ℝ)) ^ (-polychromaticArmExponent j - ζ))
            (C * ((R : ℝ) / (r : ℝ)) ^ (-polychromaticArmExponent j + ζ))) ∧
    (∀ (j : ℕ), 1 ≤ j → ∀ σ : Fin j → Bool,
      ∃ ρ₀ : ℕ, 1 ≤ ρ₀ ∧ ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
        ∀ r R : ℕ, ρ₀ ≤ r → 2 * r ≤ R →
          triHalfPlaneArmProb σ r R ∈ Icc
            (c * ((R : ℝ) / (r : ℝ)) ^ (-halfPlaneArmExponent j - ζ))
            (C * ((R : ℝ) / (r : ℝ)) ^ (-halfPlaneArmExponent j + ζ)))

/-- **Lawler–Schramm–Werner critical planar one-arm exponent**: exact scale-separated power-law
asymptotics with positive multiplicative prefactors (`2 * r ≤ R`) for the full-plane one-arm
probability (`α_1 = 5/48`).

Reference: G. F. Lawler, O. Schramm, and W. Werner, *One-arm exponent for critical 2D percolation*,
Electron. J. Probab. **7** (2002), no. 2, 1–13. -/
megatheorem lawler_schramm_werner_one_arm_exponent {ζ : ℝ} (hzeta : 0 < ζ) :
    ∃ ρ₀ : ℕ, 1 ≤ ρ₀ ∧ ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
      ∀ r R : ℕ, ρ₀ ≤ r → 2 * r ≤ R →
        c * ((R : ℝ) / (r : ℝ)) ^ (-oneArmExponent - ζ) ≤ triOneArmProb r R ∧
        triOneArmProb r R ≤ C * ((R : ℝ) / (r : ℝ)) ^ (-oneArmExponent + ζ)

/-- Vanishing of the one-arm probability `A_1(r, R) → 0` as `R → ∞` for every fixed `r ≥ 1`
(deduced from `lawler_schramm_werner_one_arm_exponent`). -/
@[megatheorem_corollary]
theorem triOneArmProb_upper_power_eventually :
    ∃ (ρ₀ : ℕ) (C : ℝ), 1 ≤ ρ₀ ∧ 0 < C ∧
      ∀ R : ℕ, ρ₀ ≤ R → triOneArmProb ρ₀ R ≤ C * (R : ℝ) ^ (-(1 / 24 : ℝ)) := by
  obtain ⟨ρ₀, hρ₀, _, C₁, _, hC₁, h1⟩ :=
    lawler_schramm_werner_one_arm_exponent (ζ := 1 / 16) (by norm_num)
  have hexp : -oneArmExponent + (1 / 16 : ℝ) = -(1 / 24 : ℝ) := by norm_num [oneArmExponent]
  let C : ℝ := max (C₁ * (ρ₀ : ℝ) ^ (1 / 24 : ℝ)) ((2 * (ρ₀ : ℝ)) ^ (1 / 24 : ℝ))
  have hC_pos : 0 < C := lt_max_of_lt_left (by positivity)
  refine ⟨ρ₀, C, hρ₀, hC_pos, fun R hR ↦ ?_⟩
  by_cases h2R : 2 * ρ₀ ≤ R
  · have hub := (h1 ρ₀ R le_rfl h2R).2
    rw [hexp, Real.div_rpow (Nat.cast_nonneg R) (Nat.cast_nonneg ρ₀)] at hub
    have hinv : ((ρ₀ : ℝ) ^ (-(1 / 24 : ℝ)))⁻¹ = (ρ₀ : ℝ) ^ (1 / 24 : ℝ) := by
      rw [← Real.rpow_neg (Nat.cast_nonneg ρ₀), neg_neg]
    rw [div_eq_mul_inv, hinv] at hub
    have hub' : triOneArmProb ρ₀ R ≤ (C₁ * (ρ₀ : ℝ) ^ (1 / 24 : ℝ)) * (R : ℝ) ^ (-(1 / 24 : ℝ)) :=
      by linarith
    exact hub'.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  · have hprob_le : triOneArmProb ρ₀ R ≤ 1 := by
      rw [triOneArmProb_def, triArmProb_def]
      exact (measureReal_mono (Set.subset_univ _)).trans_eq (by simp [Measure.real])
    have hR_pos : (0 : ℝ) < (R : ℝ) := Nat.cast_pos.mpr (hρ₀.trans hR)
    have hR_le : (R : ℝ) ≤ 2 * (ρ₀ : ℝ) := by exact_mod_cast (Nat.lt_of_not_ge h2R).le
    have hrpow_le : (R : ℝ) ^ (1 / 24 : ℝ) ≤ (2 * (ρ₀ : ℝ)) ^ (1 / 24 : ℝ) :=
      Real.rpow_le_rpow hR_pos.le hR_le (by norm_num)
    have hone_le : 1 ≤ (2 * (ρ₀ : ℝ)) ^ (1 / 24 : ℝ) * (R : ℝ) ^ (-(1 / 24 : ℝ)) := by
      have hmul : (R : ℝ) ^ (1 / 24 : ℝ) * (R : ℝ) ^ (-(1 / 24 : ℝ)) = 1 := by
        rw [← Real.rpow_add hR_pos, add_neg_cancel, Real.rpow_zero]
      calc (1 : ℝ) = (R : ℝ) ^ (1 / 24 : ℝ) * (R : ℝ) ^ (-(1 / 24 : ℝ)) := hmul.symm
        _ ≤ (2 * (ρ₀ : ℝ)) ^ (1 / 24 : ℝ) * (R : ℝ) ^ (-(1 / 24 : ℝ)) :=
            mul_le_mul_of_nonneg_right hrpow_le (by positivity)
    exact hprob_le.trans (hone_le.trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)))

/-- **Beffara–Nolin monochromatic planar arm exponents**: for every `j ≥ 2`, there exists a
monochromatic arm exponent `α_j' ∈ (α_j, α_{j+1})` governing constant-color `j`-arm probabilities
across scale-separated radii `2 * r ≤ R`.

Reference: V. Beffara and P. Nolin, *On monochromatic arm exponents for 2D critical percolation*,
Ann. Probab. **39** (2011), no. 4, 1286–1304, Theorems 4 and 5. -/
megatheorem beffara_nolin_monochromatic_arm_exponents {j : ℕ} (hj : 2 ≤ j) :
    ∃ α' : ℝ, polychromaticArmExponent j < α' ∧ α' < polychromaticArmExponent (j + 1) ∧
      ∀ {ζ : ℝ}, 0 < ζ → ∀ σ : Fin j → Bool, IsMonochromaticColors σ →
        ∃ ρ₀ : ℕ, 1 ≤ ρ₀ ∧ ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
          ∀ r R : ℕ, ρ₀ ≤ r → 2 * r ≤ R →
            c * ((R : ℝ) / (r : ℝ)) ^ (-α' - ζ) ≤ triArmProb σ r R ∧
            triArmProb σ r R ≤ C * ((R : ℝ) / (r : ℝ)) ^ (-α' + ζ)

/-- **Kesten IIC existence and Garban–Pete–Schramm polynomial total-variation coupling**: there
exists a Kesten planar critical IIC measure `P_IIC` whose restriction to `B(0, r)` has total
variation distance at most `(r / R)^c` from `𝐏(· | 0 ↔ B(0, R)ᶜ)` whenever `10 < r` and
`100 * r < R`.

References: H. Kesten, *The incipient infinite cluster in two-dimensional percolation*, Probab.
Theory Related Fields **73** (1986), no. 3, 369–403; C. Garban, G. Pete, and O. Schramm, *Pivotal,
cluster, and interface measures for critical planar percolation*, J. Amer. Math. Soc. **26**
(2013), no. 4, 939–1024, Proposition 5.2. -/
theorem kesten_gps_iic_existence_and_tv_coupling :
    ∃ (P_IIC : Measure ((ℤ × ℤ) → Bool)) (c : ℝ),
      IsKestenPlanarIICMeasure P_IIC ∧ 0 < c ∧
        ∀ r R : ℕ, 10 < r → 100 * r < R →
          totalVariationFiniteMeasure
            (P_IIC.map (boxCylinderRestriction r))
            ((acuteTriangularCriticalMeasure[|originOneArmEvent R]).map
              (boxCylinderRestriction r)) ≤ ((r : ℝ) / (R : ℝ)) ^ c := by
  classical
  let Φ : ((ℤ × ℤ) → Bool) → ((ℤ × ℤ) → Bool) := fun σ p ↦ σ (acuteTriangularIso p)
  let Ψ : ((ℤ × ℤ) → Bool) → ((ℤ × ℤ) → Bool) := fun ω q ↦ ω (acuteTriangularIso.symm q)
  have hΦ_meas : Measurable Φ := Measurable.of_eval fun p ↦ measurable_pi_apply _
  have hΨ_meas : Measurable Ψ := Measurable.of_eval fun q ↦ measurable_pi_apply _
  have hmem_box (n : ℕ) (p : ℤ × ℤ) :
      acuteTriangularIso p ∈ PaperLib.shearedBox n ↔ p ∈ triParallelogramBox 0 n := by
    simp [PaperLib.mem_shearedBox_iff, mem_triParallelogramBox]
  have hmem_symm (n : ℕ) (q : ℤ × ℤ) :
      acuteTriangularIso.symm q ∈ triParallelogramBox 0 n ↔ q ∈ PaperLib.shearedBox n := by
    simpa using (hmem_box n (acuteTriangularIso.symm q)).symm
  have hcl_iso (σ : (ℤ × ℤ) → Bool) (u : ℤ × ℤ) :
      u ∈ acuteTriangularLatticeGraph.siteCluster (Φ σ) 0 ↔
        acuteTriangularIso u ∈ triangularLatticeGraph.siteCluster σ 0 := by
    rw [mem_siteCluster_iff_exists_walk, mem_siteCluster_iff_exists_walk]
    refine ⟨fun ⟨w, hw⟩ ↦ ⟨(w.map acuteTriangularIso.toHom).copy (by simp) rfl, fun z hz ↦ ?_⟩,
      fun ⟨w, hw⟩ ↦ ⟨(w.map acuteTriangularIso.symm.toHom).copy
        (acuteTriangularIso.symm_apply_eq.mpr (by simp; rfl))
        (acuteTriangularIso.symm_apply_apply u), fun p hp ↦ ?_⟩⟩
    · rw [Walk.support_copy, Walk.support_map] at hz
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hz; exact hw p hp
    · rw [Walk.support_copy, Walk.support_map] at hp
      obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
      change σ (acuteTriangularIso (acuteTriangularIso.symm q)) = true
      rw [acuteTriangularIso.apply_symm_apply]; exact hw q hq
  have hinf_pre : Φ ⁻¹' (acuteTriangularLatticeGraph.siteInfClusterEvent 0) =
      triangularLatticeGraph.siteInfClusterEvent 0 := by
    ext σ; simp only [Set.mem_preimage, mem_siteInfClusterEvent]
    have hset : acuteTriangularLatticeGraph.siteCluster (Φ σ) 0 =
        acuteTriangularIso ⁻¹' (triangularLatticeGraph.siteCluster σ 0) :=
      Set.ext fun u ↦ hcl_iso σ u
    rw [hset]
    exact ⟨fun h ↦ (h.image acuteTriangularIso.injective.injOn).mono
        (Set.image_preimage_subset _ _),
      fun h ↦ h.preimage (by rw [acuteTriangularIso.surjective.range_eq]; exact Set.subset_univ _)⟩
  have harm_pre (N : ℕ) : Φ ⁻¹' (originOneArmEvent N) =
      PaperLib.originReachOutside (PaperLib.shearedBox N) := by
    ext σ
    simp only [Set.mem_preimage, originOneArmEvent_def, PaperLib.originReachOutside_def,
      Set.mem_ofPred_eq]
    exact ⟨fun ⟨y, hyNot, hyC⟩ ↦ ⟨acuteTriangularIso y, fun h ↦ hyNot ((hmem_box N y).mp h),
        (hcl_iso σ y).mp hyC⟩,
      fun ⟨z, hzNot, hzC⟩ ↦ ⟨acuteTriangularIso.symm z, fun h ↦ hzNot ((hmem_symm N z).mp h),
        (hcl_iso σ _).mpr (by rw [acuteTriangularIso.apply_symm_apply]; exact hzC)⟩⟩
  have harm_meas {N : ℕ} (hN : 1 ≤ N) : MeasurableSet (originOneArmEvent N) := by
    have hpre : originOneArmEvent N =
        Ψ ⁻¹' PaperLib.originReachOutside (PaperLib.shearedBox N) := by
      ext ω
      have hΦΨ : Φ (Ψ ω) = ω :=
        funext fun p ↦ congrArg ω (acuteTriangularIso.symm_apply_apply p)
      simpa [hΦΨ] using Set.ext_iff.mp (harm_pre N) (Ψ ω)
    rw [hpre]
    exact (PaperLib.measurableSet_originReachOutside _ (PaperLib.zero_mem_shearedBox hN)).preimage
      hΨ_meas
  have hparam : criticalSiteParam = criticalTriangularSiteProb :=
    Subtype.ext (by simp [coe_criticalSiteParam, criticalTriangularSiteProb_coe])
  have hcrit_real {S : Set ((ℤ × ℤ) → Bool)} (hS : MeasurableSet S) :
      acuteTriangularCriticalMeasure.real S = critProb (Φ ⁻¹' S) := by
    rw [acuteTriangularCriticalMeasure_def, siteMeasure_def, hparam,
      ← map_precomp_bernoulliHomMeasure acuteTriangularIso.injective criticalTriangularSiteProb,
      Measure.real, Measure.map_apply hΦ_meas hS]; rfl
  let boxEquiv (r : ℕ) :
      (↥(triParallelogramBox 0 r) → Bool) ≃ (↥(PaperLib.shearedBox r) → Bool) :=
    { toFun := fun x q ↦ x ⟨acuteTriangularIso.symm q.1, (hmem_symm r q.1).mpr q.2⟩
      invFun := fun y p ↦ y ⟨acuteTriangularIso p.1, (hmem_box r p.1).mpr p.2⟩
      left_inv := fun x ↦ funext fun p ↦
        congrArg x (Subtype.ext (acuteTriangularIso.symm_apply_apply p.1))
      right_inv := fun y ↦ funext fun q ↦
        congrArg y (Subtype.ext (acuteTriangularIso.apply_symm_apply q.1)) }
  have hcyl_pre (r : ℕ) (E : Set (↥(triParallelogramBox 0 r) → Bool)) :
      Φ ⁻¹' (boxCylinderRestriction r ⁻¹' E) =
        Finset.restrict (π := fun _ ↦ Bool) (PaperLib.shearedBox r) ⁻¹' (boxEquiv r '' E) := by
    ext σ; simp only [Set.mem_preimage, Set.mem_image]
    refine ⟨fun h ↦ ⟨boxCylinderRestriction r (Φ σ), h,
        funext fun q ↦ congrArg σ (acuteTriangularIso.apply_symm_apply q.1)⟩,
      fun ⟨x, hx, hEq⟩ ↦ ?_⟩
    have hEq' : boxCylinderRestriction r (Φ σ) = x := by
      rw [← (boxEquiv r).symm_apply_apply x, hEq]; rfl
    rwa [hEq']
  have hbox_meas (r : ℕ) : Measurable (boxCylinderRestriction r) :=
    Measurable.of_eval fun p : ↥(triParallelogramBox 0 r) ↦ measurable_pi_apply p.1
  let P_IIC : Measure ((ℤ × ℤ) → Bool) := PaperLib.triangularIICMeasure.map Φ
  have hprob : IsProbabilityMeasure P_IIC :=
    ⟨by rw [Measure.map_apply hΦ_meas MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  refine ⟨P_IIC, PaperLib.iicTVExponent, ⟨hprob, ?_, ?_⟩, PaperLib.iicTVExponent_pos, ?_⟩
  · rw [Measure.map_apply hΦ_meas (acuteTriangularLatticeGraph.measurableSet_siteInfClusterEvent 0),
      hinf_pre, PaperLib.triangularIICMeasure_siteInfClusterEvent]
  · intro r _ E
    have hE_meas : MeasurableSet (boxCylinderRestriction r ⁻¹' E) :=
      MeasurableSet.of_discrete.preimage (hbox_meas r)
    rw [Measure.real, Measure.map_apply hΦ_meas hE_meas, hcyl_pre r E, ← Measure.real_def]
    refine (PaperLib.tendsto_cond_cyl_triangularIIC (PaperLib.shearedBox r)
      (boxEquiv r '' E)).congr' ?_
    filter_upwards [eventually_ge_atTop 1] with N hN
    rw [originOneArmProb_def, hcrit_real (hE_meas.inter (harm_meas hN)), hcrit_real (harm_meas hN),
      Set.preimage_inter, hcyl_pre r E, harm_pre N]
  · intro r R hr hR
    have hmeasR : MeasurableSet (originOneArmEvent R) := harm_meas (by omega)
    have hP_sing (x : ↥(triParallelogramBox 0 r) → Bool) :
        (P_IIC.map (boxCylinderRestriction r)).real {x} =
          PaperLib.limCylWeight (PaperLib.shearedBox r) (boxEquiv r x) := by
      have hmx : MeasurableSet (boxCylinderRestriction r ⁻¹' ({x} : Set _)) :=
        (measurableSet_singleton x).preimage (hbox_meas r)
      rw [Measure.real, Measure.map_apply (hbox_meas r) (measurableSet_singleton x),
        Measure.map_apply hΦ_meas hmx, hcyl_pre r {x}, Set.image_singleton, ← Measure.real_def,
        PaperLib.triangularIICMeasure_real_cyl,
        show ({boxEquiv r x} : Set _).toFinite.toFinset = {boxEquiv r x} by ext; simp,
        Finset.sum_singleton]
    have hQ_sing (x : ↥(triParallelogramBox 0 r) → Bool) :
        ((acuteTriangularCriticalMeasure[|originOneArmEvent R]).map
            (boxCylinderRestriction r)).real {x} =
          PaperLib.condCylLaw (PaperLib.shearedBox r) (PaperLib.shearedBox R) (boxEquiv r x) := by
      have hmx : MeasurableSet (boxCylinderRestriction r ⁻¹' ({x} : Set _)) :=
        (measurableSet_singleton x).preimage (hbox_meas r)
      rw [Measure.real, Measure.map_apply (hbox_meas r) (measurableSet_singleton x),
        ProbabilityTheory.cond_apply hmeasR, ENNReal.toReal_mul, ENNReal.toReal_inv,
        inv_mul_eq_div, ← Measure.real_def, ← Measure.real_def, Set.inter_comm,
        hcrit_real (hmx.inter hmeasR), hcrit_real hmeasR, Set.preimage_inter, hcyl_pre r {x},
        Set.image_singleton, harm_pre R, PaperLib.condCylLaw_def]; rfl
    rw [totalVariationFiniteMeasure]
    simp_rw [hP_sing, hQ_sing]
    rw [Equiv.sum_comp (boxEquiv r) (fun y ↦
      |PaperLib.limCylWeight (PaperLib.shearedBox r) y -
        PaperLib.condCylLaw (PaperLib.shearedBox r) (PaperLib.shearedBox R) y|),
      ← PaperLib.finTV_def]
    exact PaperLib.finTV_triangularIIC_shearedBox_le hr hR

/-- **Existence of Kesten's planar critical incipient infinite cluster measure** (corollary of
`kesten_gps_iic_existence_and_tv_coupling`). -/
theorem kesten_iic_measure_exists :
    ∃ Q : Measure ((ℤ × ℤ) → Bool), IsKestenPlanarIICMeasure Q :=
  let ⟨Q, _, hQ, _, _⟩ := kesten_gps_iic_existence_and_tv_coupling
  ⟨Q, hQ⟩

private instance instFintypeAcuteTriangularSiteOpenNeighborSet (ω : (ℤ × ℤ) → Bool)
    (p : ℤ × ℤ) : Fintype ((acuteTriangularLatticeGraph.siteOpenGraph ω).neighborSet p) :=
  Fintype.ofFinset (if ω p = true then openNeighborFinset ω p else ∅) fun q ↦ by
    by_cases hp : ω p = true
    · rw [ite_eq_left hp, openNeighborFinset, Finset.mem_filter, mem_acuteTriangularNeighbors,
        mem_neighborSet, acuteTriangularLatticeGraph.siteOpenGraph_adj]
      exact ⟨fun ⟨hadj, hq⟩ ↦ ⟨hadj, hp, hq⟩, fun ⟨hadj, _, hq⟩ ↦ ⟨hadj, hq⟩⟩
    · rw [ite_eq_right hp]
      simp [mem_neighborSet, hp]

private theorem siteOpenGraph_neighborFinset_of_true {ω : (ℤ × ℤ) → Bool} {p : ℤ × ℤ}
    (hp : ω p = true) :
    (acuteTriangularLatticeGraph.siteOpenGraph ω).neighborFinset p = openNeighborFinset ω p := by
  ext q
  simp [mem_neighborFinset, hp, openNeighborFinset]

private theorem siteOpenGraph_degree_le_six (ω : (ℤ × ℤ) → Bool) (p : ℤ × ℤ) :
    (acuteTriangularLatticeGraph.siteOpenGraph ω).degree p ≤ 6 := by
  rw [← card_neighborFinset_eq_degree, ← card_acuteTriangularNeighbors p]
  refine Finset.card_le_card fun q hq ↦ ?_
  rw [mem_acuteTriangularNeighbors]
  exact ((acuteTriangularLatticeGraph.siteOpenGraph_adj ω p q).mp
    ((mem_neighborFinset _ p q).mp hq)).1

private theorem zero_mem_triParallelogramBox_of_pos {n : ℕ} (hn : 1 ≤ n) :
    (0 : ℤ × ℤ) ∈ triParallelogramBox 0 n := by
  rw [mem_triParallelogramBox]
  dsimp only [Prod.fst_zero, Prod.snd_zero]
  omega

private theorem triParallelogramBox_mono_zero {m n : ℕ} (hmn : m ≤ n) :
    triParallelogramBox 0 m ⊆ triParallelogramBox 0 n := by
  rintro ⟨p₁, p₂⟩ hp
  rw [mem_triParallelogramBox] at hp ⊢
  dsimp only [Prod.fst_zero, Prod.snd_zero] at hp ⊢
  omega

private theorem triParallelogramBox_step {ω : (ℤ × ℤ) → Bool} {n : ℕ} {u w : ℤ × ℤ}
    (hu : u ∈ triParallelogramBox 0 n)
    (hadj : (acuteTriangularLatticeGraph.siteOpenGraph ω).Adj u w) :
    w ∈ triParallelogramBox 0 (n + 1) := by
  have hadj0 : acuteTriangularLatticeGraph.Adj u w :=
    ((acuteTriangularLatticeGraph.siteOpenGraph_adj ω u w).mp hadj).1
  rcases u with ⟨u₁, u₂⟩
  rcases w with ⟨w₁, w₂⟩
  rw [mem_triParallelogramBox] at hu ⊢
  rw [acuteTriangularLatticeGraph_adj, acuteTriangularDist_def, Prod.mk_sub_mk,
    acuteTriangularNorm_mk] at hadj0
  dsimp only [Prod.fst_zero, Prod.snd_zero] at hu ⊢
  omega

private theorem origin_true_and_siteCluster_eq {ω : (ℤ × ℤ) → Bool}
    (hinf : ω ∈ acuteTriangularLatticeGraph.siteInfClusterEvent 0) :
    ω 0 = true ∧
      acuteTriangularLatticeGraph.siteCluster ω 0 =
        {z | (acuteTriangularLatticeGraph.siteOpenGraph ω).Reachable 0 z} ∧
      {z | (acuteTriangularLatticeGraph.siteOpenGraph ω).Reachable 0 z}.Infinite := by
  rw [acuteTriangularLatticeGraph.mem_siteInfClusterEvent] at hinf
  have h0 : ω 0 = true := by
    by_contra hf
    have hfalse : ω 0 = false := Bool.eq_false_iff.mpr hf
    rw [acuteTriangularLatticeGraph.siteCluster_of_false hfalse] at hinf
    exact hinf Set.finite_empty
  have heq : acuteTriangularLatticeGraph.siteCluster ω 0 =
      {z | (acuteTriangularLatticeGraph.siteOpenGraph ω).Reachable 0 z} :=
    Set.ext fun z ↦ by simp [acuteTriangularLatticeGraph.mem_siteCluster, h0]
  exact ⟨h0, heq, heq ▸ hinf⟩

private theorem clusterSRWHeatKernel_eq_graphHeatKernel {ω : (ℤ × ℤ) → Bool} (h0 : ω 0 = true)
    (t : ℕ) {x : ℤ × ℤ}
    (hx : (acuteTriangularLatticeGraph.siteOpenGraph ω).Reachable 0 x) (y : ℤ × ℤ) :
    clusterSRWHeatKernel ω t x y =
      PaperLib.ProbabilityTheory.graphHeatKernel
        (acuteTriangularLatticeGraph.siteOpenGraph ω) t x y := by
  induction t generalizing x with
  | zero =>
    rw [PaperLib.ProbabilityTheory.graphHeatKernel_zero]
    rfl
  | succ t ih =>
    have hx_true : ω x = true := acuteTriangularLatticeGraph.true_of_mem_siteCluster
      ((acuteTriangularLatticeGraph.mem_siteCluster ω 0 x).mpr ⟨h0, hx⟩)
    rw [PaperLib.ProbabilityTheory.graphHeatKernel_succ,
      siteOpenGraph_neighborFinset_of_true hx_true]
    dsimp [clusterSRWHeatKernel]
    split_ifs with hne hxy
    · congr 1
      refine Finset.sum_congr rfl fun z hz ↦ ih (hx.trans ?_)
      obtain ⟨hz_nb, hz_open⟩ := Finset.mem_filter.mp hz
      exact ((acuteTriangularLatticeGraph.siteOpenGraph_adj ω x z).mpr
        ⟨mem_acuteTriangularNeighbors.mp hz_nb, hx_true, hz_open⟩).reachable
    · rfl
    · rfl

private theorem killedClusterSRWProb_eq_killedGraphProb {ω : (ℤ × ℤ) → Bool} (h0 : ω 0 = true)
    (n t : ℕ) {x : ℤ × ℤ}
    (hx : (acuteTriangularLatticeGraph.siteOpenGraph ω).Reachable 0 x) (y : ℤ × ℤ) :
    killedClusterSRWProb ω n t x y =
      PaperLib.ProbabilityTheory.killedGraphProb (acuteTriangularLatticeGraph.siteOpenGraph ω)
        (triParallelogramBox 0 n) t x y := by
  induction t generalizing x with
  | zero =>
    rw [PaperLib.ProbabilityTheory.killedGraphProb_zero]
    rfl
  | succ t ih =>
    have hx_true : ω x = true := acuteTriangularLatticeGraph.true_of_mem_siteCluster
      ((acuteTriangularLatticeGraph.mem_siteCluster ω 0 x).mpr ⟨h0, hx⟩)
    rw [PaperLib.ProbabilityTheory.killedGraphProb_succ,
      siteOpenGraph_neighborFinset_of_true hx_true]
    dsimp [killedClusterSRWProb]
    split_ifs with hxB hne hxy
    · congr 1
      refine Finset.sum_congr rfl fun z hz ↦ ih (hx.trans ?_)
      obtain ⟨hz_nb, hz_open⟩ := Finset.mem_filter.mp hz
      exact ((acuteTriangularLatticeGraph.siteOpenGraph_adj ω x z).mpr
        ⟨mem_acuteTriangularNeighbors.mp hz_nb, hx_true, hz_open⟩).reachable
    · rfl
    · rfl
    · rfl

private theorem clusterSRWExpectedExitTime_eq_killedExitTime {ω : (ℤ × ℤ) → Bool}
    (h0 : ω 0 = true) (n : ℕ) :
    clusterSRWExpectedExitTime ω n =
      PaperLib.ProbabilityTheory.killedExitTime (acuteTriangularLatticeGraph.siteOpenGraph ω)
        (triParallelogramBox 0 n) 0 := by
  rw [clusterSRWExpectedExitTime_def, PaperLib.ProbabilityTheory.killedExitTime_def]
  exact tsum_congr fun t ↦ congrArg ENNReal.ofReal
    (Finset.sum_congr rfl fun y _ ↦
      killedClusterSRWProb_eq_killedGraphProb h0 n t (Reachable.refl 0) y)

private theorem clusterBoxEffectiveResistance_eq_inv_conductance (ω : (ℤ × ℤ) → Bool) {n : ℕ}
    (hn : 1 ≤ n) :
    clusterBoxEffectiveResistance ω n =
      (effectiveConductance ((acuteTriangularLatticeGraph.siteOpenGraph ω).induce
        (triParallelogramBox 0 (n + 1) : Set (ℤ × ℤ))).unitConductance
        {⟨0, zero_mem_triParallelogramBox_of_pos (Nat.le_succ_of_le hn)⟩}
        {v : ↥(triParallelogramBox 0 (n + 1) : Set (ℤ × ℤ)) |
          v.1 ∉ triParallelogramBox 0 n})⁻¹ := by
  have hA : {x : ↥(triParallelogramBox 0 (n + 1)) | x.1 = 0} =
      {⟨0, zero_mem_triParallelogramBox_of_pos (Nat.le_succ_of_le hn)⟩} :=
    Set.ext fun x ↦ ⟨fun hx ↦ Set.mem_singleton_iff.mpr (Subtype.ext hx),
      fun hx ↦ congrArg Subtype.val (Set.mem_singleton_iff.mp hx)⟩
  dsimp [clusterBoxEffectiveResistance]
  rw [hA]

private theorem reachable_induce_of_support_subset {V : Type*} {G : SimpleGraph V} {U : Set V} :
    ∀ {a b : V} (w : G.Walk a b) (ha : a ∈ U) (hb : b ∈ U),
      (∀ z ∈ w.support, z ∈ U) → (G.induce U).Reachable ⟨a, ha⟩ ⟨b, hb⟩
  | _, _, .nil, _, _, _ => .refl _
  | _, _, .cons hadj q, _, hb, hsupp =>
    have hc : _ ∈ U :=
      hsupp _ (Walk.support_cons hadj q ▸ List.mem_cons_of_mem _ q.start_mem_support)
    (induce_adj.mpr hadj).reachable.trans (reachable_induce_of_support_subset q hc hb
      fun z hz ↦ hsupp z (Walk.support_cons hadj q ▸ List.mem_cons_of_mem _ hz))

private theorem exists_box_effectiveResistance_le_two_mul {ω : (ℤ × ℤ) → Bool}
    (h0 : ω 0 = true) {m : ℕ} {B_res : ℝ} (hB_pos : 0 < B_res)
    (hmax : clusterMaxPointEffectiveResistance ω m ≤ B_res) (r_min : ℕ) {y : ℤ × ℤ}
    (hyB : y ∈ triParallelogramBox 0 m)
    (hyR : (acuteTriangularLatticeGraph.siteOpenGraph ω).Reachable 0 y) :
    ∃ r : ℕ, r_min ≤ r ∧ ∃ (h0r : (0 : ℤ × ℤ) ∈ triParallelogramBox 0 r)
      (hyr : y ∈ triParallelogramBox 0 r),
      ((acuteTriangularLatticeGraph.siteOpenGraph ω).induce
        (triParallelogramBox 0 r : Set (ℤ × ℤ))).Reachable ⟨0, h0r⟩ ⟨y, hyr⟩ ∧
      effectiveResistance ((acuteTriangularLatticeGraph.siteOpenGraph ω).induce
        (triParallelogramBox 0 r : Set (ℤ × ℤ))).unitConductance ⟨0, h0r⟩ ⟨y, hyr⟩ ≤
          2 * B_res := by
  set H_ω := acuteTriangularLatticeGraph.siteOpenGraph ω
  have hp2p_le : clusterPointEffectiveResistance ω 0 y ≤ B_res := by
    let S_cl := acuteTriangularLatticeGraph.siteCluster ω 0 ∩
      (triParallelogramBox 0 m : Set (ℤ × ℤ))
    have hfin : (clusterPointEffectiveResistance ω 0 '' S_cl).Finite :=
      ((triParallelogramBox 0 m).finite_toSet.subset Set.inter_subset_right).image _
    have hy_mem : y ∈ S_cl :=
      ⟨(acuteTriangularLatticeGraph.mem_siteCluster ω 0 y).mpr ⟨h0, hyR⟩, hyB⟩
    rw [clusterMaxPointEffectiveResistance_def] at hmax
    exact (le_csSup hfin.bddAbove ⟨y, hy_mem, rfl⟩).trans hmax
  have hne_inf : {r : ℝ | ∃ (k : ℕ) (hx : (0 : ℤ × ℤ) ∈ triParallelogramBox 0 k)
      (hy : y ∈ triParallelogramBox 0 k),
      let G : SimpleGraph ↥(triParallelogramBox 0 k) := H_ω.induce (SetLike.coe _)
      G.Reachable ⟨0, hx⟩ ⟨y, hy⟩ ∧
        r = effectiveResistance G.unitConductance ⟨0, hx⟩ ⟨y, hy⟩}.Nonempty := by
    obtain ⟨w⟩ := hyR
    let r₀ : ℕ := w.support.toFinset.sup (fun p : ℤ × ℤ ↦ max p.1.natAbs p.2.natAbs) + 1
    have hsupp : ∀ z ∈ w.support, z ∈ triParallelogramBox 0 r₀ := by
      rintro ⟨z₁, z₂⟩ hz
      have hle : max z₁.natAbs z₂.natAbs ≤
          w.support.toFinset.sup (fun p : ℤ × ℤ ↦ max p.1.natAbs p.2.natAbs) :=
        Finset.le_sup (f := fun p : ℤ × ℤ ↦ max p.1.natAbs p.2.natAbs)
          (List.mem_toFinset.mpr hz)
      rw [mem_triParallelogramBox]
      dsimp only [Prod.fst_zero, Prod.snd_zero, r₀]
      omega
    have h0_r₀ : (0 : ℤ × ℤ) ∈ triParallelogramBox 0 r₀ := hsupp 0 w.start_mem_support
    have hy_r₀ : y ∈ triParallelogramBox 0 r₀ := hsupp y w.end_mem_support
    exact ⟨_, r₀, h0_r₀, hy_r₀, reachable_induce_of_support_subset w h0_r₀ hy_r₀ hsupp, rfl⟩
  rw [clusterPointEffectiveResistance_def] at hp2p_le
  obtain ⟨_, ⟨r₁, h01, hy1, hreach1, rfl⟩, hres_lt⟩ :=
    exists_lt_of_csInf_lt hne_inf (show clusterPointEffectiveResistance ω 0 y < 2 * B_res by
      rw [clusterPointEffectiveResistance_def]
      linarith)
  let r : ℕ := max (max r₁ r_min) 1
  have hr_min : r_min ≤ r := (le_max_right r₁ r_min).trans (le_max_left _ 1)
  have hr₁ : r₁ ≤ r := (le_max_left r₁ r_min).trans (le_max_left _ 1)
  have hsub : (triParallelogramBox 0 r₁ : Set (ℤ × ℤ)) ⊆ (triParallelogramBox 0 r : Set (ℤ × ℤ)) :=
    Finset.coe_subset.mpr (triParallelogramBox_mono_zero hr₁)
  have h0r : (0 : ℤ × ℤ) ∈ triParallelogramBox 0 r := hsub h01
  have hyr : y ∈ triParallelogramBox 0 r := hsub hy1
  have hreach_r : (H_ω.induce (triParallelogramBox 0 r : Set (ℤ × ℤ))).Reachable
      ⟨0, h0r⟩ ⟨y, hyr⟩ :=
    let ⟨w⟩ := hreach1
    ⟨(w.map (H_ω.induceHomOfLE hsub).toHom :
      (H_ω.induce (triParallelogramBox 0 r : Set (ℤ × ℤ))).Walk ⟨0, h0r⟩ ⟨y, hyr⟩)⟩
  refine ⟨r, hr_min, h0r, hyr, hreach_r, ?_⟩
  by_cases hy0 : y = 0
  · subst hy0
    rw [effectiveResistance_self]
    linarith
  · have hxy_ne : (⟨0, h01⟩ : ↥(triParallelogramBox 0 r₁)) ≠ ⟨y, hy1⟩ :=
      fun heq ↦ hy0 (congrArg Subtype.val heq).symm
    have hpos := effectiveConductance_singleton_pos_of_reachable _ hreach1 hxy_ne
    exact (effectiveResistance_induce_anti H_ω hsub hpos).trans hres_lt.le

private theorem ae_eventually_notMem_of_rpow_two {Q : Measure ((ℤ × ℤ) → Bool)}
    [IsProbabilityMeasure Q] {s : ℕ → Set ((ℤ × ℤ) → Bool)} {C : ℝ} (hC : 0 < C)
    (hs : ∀ n : ℕ, 1 ≤ n → Q.real (s n) ≤ C * (n : ℝ) ^ (-2 : ℝ)) :
    ∀ᵐ ω ∂Q, ∃ N : ℕ, 2 ≤ N ∧ ∀ n : ℕ, N ≤ n → ω ∉ s n := by
  have hsum_real : Summable (fun k : ℕ ↦ C * ((k + 1 : ℕ) : ℝ) ^ (-2 : ℝ)) :=
    ((Real.summable_nat_rpow.mpr (by norm_num : (-2 : ℝ) < -1)).comp_injective
      (add_left_injective 1)).mul_left C
  have hnn : ∀ k : ℕ, 0 ≤ C * ((k + 1 : ℕ) : ℝ) ^ (-2 : ℝ) := fun _ ↦ by positivity
  have hle_k : ∀ k : ℕ, Q (s (k + 1)) ≤ ENNReal.ofReal (C * ((k + 1 : ℕ) : ℝ) ^ (-2 : ℝ)) :=
    fun k ↦ by
      rw [← ENNReal.ofReal_toReal (measure_ne_top Q (s (k + 1)))]
      exact ENNReal.ofReal_le_ofReal (hs (k + 1) (Nat.succ_pos k))
  have htsum_tail : (∑' k : ℕ, Q (s (k + 1))) < ⊤ :=
    lt_of_le_of_lt (tsum_le_tsum hle_k) (by
      rw [← ENNReal.ofReal_tsum_of_nonneg hnn hsum_real]
      exact ENNReal.ofReal_lt_top)
  filter_upwards [ae_eventually_notMem (s := fun k ↦ s (k + 1)) htsum_tail.ne] with ω hω
  obtain ⟨K₀, hK₀⟩ := eventually_atTop.mp hω
  refine ⟨max (K₀ + 1) 2, le_max_right _ _, fun n hn ↦ ?_⟩
  have hnK : K₀ + 1 ≤ n := (le_max_left _ _).trans hn
  have hsub : (n - 1) + 1 = n := by omega
  exact hsub ▸ hK₀ (n - 1) (by omega)

/-- **Kumagai–Misumi random-media Einstein relations for heat kernel and exit time on the Kesten
planar IIC**: for any Kesten planar critical IIC measure `Q` whose box volume in `B(0, n)` has
superpolynomially concentrated growth exponent `d_f > 0`, whose box-to-boundary effective
resistance across `B(0, n)` has superpolynomially concentrated growth exponent `β > 0`, and whose
maximum point-to-point effective resistance across `C_ω(0) ∩ B(0, n)` satisfies
`sup_{x ∈ C_ω(0) ∩ B(0, n)} R_eff^ω(0, x) ≤ n^{β + ε}` up to superpolynomial tails, `Q`-almost
surely `p_{2t}^ω(0, 0) = t^{-d_f / (d_f + β) + o(1)}` and `E_0^ω[τ_n] = n^{d_f + β + o(1)}`.

Reference: T. Kumagai and J. Misumi, *Heat kernel estimates for strongly recurrent random walk on
random media*, J. Theoret. Probab. **21** (2008), no. 4, 910–935, Propositions 3.1 and 3.2. -/
theorem kumagai_misumi_iic_einstein_spectral_dimension
    (Q : Measure ((ℤ × ℤ) → Bool)) [IsProbabilityMeasure Q]
    (hIIC : IsKestenPlanarIICMeasure Q)
    {df β : ℝ} (hdf : 0 < df) (hbeta : 0 < β)
    (hvol : ∀ ε α : ℝ, 0 < ε → 0 < α → ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n →
      Q.real {ω | ((acuteTriangularLatticeGraph.siteCluster ω 0 ∩
        (triParallelogramBox 0 n : Set (ℤ × ℤ))).ncard : ℝ) ∉
          Icc ((n : ℝ) ^ (df - ε)) ((n : ℝ) ^ (df + ε))} ≤ C * (n : ℝ) ^ (-α))
    (hres : ∀ ε α : ℝ, 0 < ε → 0 < α → ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n →
      Q.real {ω | clusterBoxEffectiveResistance ω n ∉
        Icc ((n : ℝ) ^ (β - ε)) ((n : ℝ) ^ (β + ε))} ≤ C * (n : ℝ) ^ (-α))
    (hp2p : ∀ ε α : ℝ, 0 < ε → 0 < α → ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n →
      Q.real {ω | (n : ℝ) ^ (β + ε) < clusterMaxPointEffectiveResistance ω n} ≤
        C * (n : ℝ) ^ (-α)) :
    ∀ᵐ ω ∂Q,
      (∀ t : ℕ, 1 ≤ t → 0 < clusterSRWHeatKernel ω (2 * t) 0 0) ∧
      Tendsto (fun t : ℕ ↦ Real.log (clusterSRWHeatKernel ω (2 * t) 0 0) / Real.log (t : ℝ))
        atTop (𝓝 (-df / (df + β))) ∧
      Tendsto
        (fun n : ℕ ↦ Real.log (clusterSRWExpectedExitTime ω n).toReal / Real.log (n : ℝ))
        atTop (𝓝 (df + β)) := by
  let εf : ℕ → ℝ := fun k ↦ min (df / 4) (min (β / 4) (1 / ((k : ℝ) + 2)))
  have hε_pos : ∀ k : ℕ, 0 < εf k :=
    fun k ↦ lt_min (by positivity) (lt_min (by positivity) (by positivity))
  have hae_inf : ∀ᵐ ω ∂Q, ω ∈ acuteTriangularLatticeGraph.siteInfClusterEvent 0 :=
    ae_iff.mpr ((prob_compl_eq_zero_iff
      (acuteTriangularLatticeGraph.measurableSet_siteInfClusterEvent 0)).mpr hIIC.2.1)
  have hae_scales : ∀ᵐ ω ∂Q, ∀ k : ℕ, ∃ N : ℕ, 2 ≤ N ∧ ∀ n : ℕ, N ≤ n →
      ((acuteTriangularLatticeGraph.siteCluster ω 0 ∩
        (triParallelogramBox 0 n : Set (ℤ × ℤ))).ncard : ℝ) ∈
          Icc ((n : ℝ) ^ (df - εf k)) ((n : ℝ) ^ (df + εf k)) ∧
      clusterBoxEffectiveResistance ω n ∈
        Icc ((n : ℝ) ^ (β - εf k)) ((n : ℝ) ^ (β + εf k)) ∧
      clusterMaxPointEffectiveResistance ω n ≤ (n : ℝ) ^ (β + εf k) := by
    rw [ae_all_iff]
    intro k
    obtain ⟨C₁, hC₁, hv⟩ := hvol (εf k) 2 (hε_pos k) zero_lt_two
    obtain ⟨C₂, hC₂, hr⟩ := hres (εf k) 2 (hε_pos k) zero_lt_two
    obtain ⟨C₃, hC₃, hp⟩ := hp2p (εf k) 2 (hε_pos k) zero_lt_two
    filter_upwards [ae_eventually_notMem_of_rpow_two hC₁ hv,
      ae_eventually_notMem_of_rpow_two hC₂ hr,
      ae_eventually_notMem_of_rpow_two hC₃ hp] with ω ⟨N₁, hN₁, hvω⟩ ⟨N₂, _, hrω⟩ ⟨N₃, _, hpω⟩
    refine ⟨max N₁ (max N₂ N₃), hN₁.trans (le_max_left _ _), fun n hn ↦ ?_⟩
    have hn1 : N₁ ≤ n := (le_max_left _ _).trans hn
    have hn2 : N₂ ≤ n := ((le_max_left _ _).trans (le_max_right _ _)).trans hn
    have hn3 : N₃ ≤ n := ((le_max_right _ _).trans (le_max_right _ _)).trans hn
    have hv_ok : ((acuteTriangularLatticeGraph.siteCluster ω 0 ∩
        (triParallelogramBox 0 n : Set (ℤ × ℤ))).ncard : ℝ) ∈
          Icc ((n : ℝ) ^ (df - εf k)) ((n : ℝ) ^ (df + εf k)) :=
      not_not.mp (hvω n hn1)
    have hr_ok : clusterBoxEffectiveResistance ω n ∈
        Icc ((n : ℝ) ^ (β - εf k)) ((n : ℝ) ^ (β + εf k)) :=
      not_not.mp (hrω n hn2)
    have hp_ok : clusterMaxPointEffectiveResistance ω n ≤ (n : ℝ) ^ (β + εf k) :=
      le_of_not_gt (hpω n hn3)
    exact ⟨hv_ok, hr_ok, hp_ok⟩
  filter_upwards [hae_inf, hae_scales] with ω hinf_ev hsc
  obtain ⟨h0, hcl_eq, hinf⟩ := origin_true_and_siteCluster_eq hinf_ev
  set H_ω := acuteTriangularLatticeGraph.siteOpenGraph ω
  have hp_pos : ∀ t : ℕ, 1 ≤ t → 0 < clusterSRWHeatKernel ω (2 * t) 0 0 := fun t _ ↦ by
    rw [clusterSRWHeatKernel_eq_graphHeatKernel h0 (2 * t) (Reachable.refl 0) 0]
    exact PaperLib.ProbabilityTheory.graphHeatKernel_even_pos H_ω hinf t
  have hquenched := PaperLib.ProbabilityTheory.tendsto_quenched_einstein_exponents H_ω
    (by norm_num : 1 ≤ 6) hinf (fun z _ ↦ siteOpenGraph_degree_le_six ω z)
    (triParallelogramBox 0) (fun hmn ↦ triParallelogramBox_mono_zero hmn)
    (fun hn ↦ zero_mem_triParallelogramBox_of_pos hn)
    (fun hu _ hadj ↦ triParallelogramBox_step hu hadj) hdf hbeta
    fun k ↦ by
      obtain ⟨N, hN2, hNk⟩ := hsc k
      refine ⟨N, hN2, fun n hn ↦ ?_⟩
      have hn_pos : 1 ≤ n := by omega
      obtain ⟨hvn, hrn, hpn⟩ := hNk n hn
      rw [hcl_eq] at hvn
      rw [clusterBoxEffectiveResistance_eq_inv_conductance ω hn_pos] at hrn
      refine ⟨hvn, hrn, fun r_min y hyB hyR ↦ ?_⟩
      exact exists_box_effectiveResistance_le_two_mul h0
        (by positivity : (0 : ℝ) < (n : ℝ) ^ (β + εf k)) hpn r_min hyB hyR
  have hheat_eq : (fun t : ℕ ↦ Real.log (clusterSRWHeatKernel ω (2 * t) 0 0) / Real.log (t : ℝ)) =
      fun t : ℕ ↦
        Real.log (PaperLib.ProbabilityTheory.graphHeatKernel H_ω (2 * t) 0 0) /
          Real.log (t : ℝ) :=
    funext fun t ↦ by
      rw [clusterSRWHeatKernel_eq_graphHeatKernel h0 (2 * t) (Reachable.refl 0) 0]
  have hexit_eq :
      (fun n : ℕ ↦ Real.log (clusterSRWExpectedExitTime ω n).toReal / Real.log (n : ℝ)) =
      fun n : ℕ ↦ Real.log (PaperLib.ProbabilityTheory.killedExitTime H_ω
        (triParallelogramBox 0 n) 0).toReal / Real.log (n : ℝ) :=
    funext fun n ↦ by rw [clusterSRWExpectedExitTime_eq_killedExitTime h0 n]
  rw [hheat_eq, hexit_eq]
  exact ⟨hp_pos, hquenched.1, hquenched.2⟩

end IICAndPillars

end PaperLib.ProbabilityTheory
