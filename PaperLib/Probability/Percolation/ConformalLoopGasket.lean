module

public import PaperLib.Analysis.PotentialTheory.ResistanceForm.CompactResistanceHunt
public import PaperLib.Geometry.Metric.PlanarLoopGasket
public import PaperLib.Probability.Percolation.PlanarArmExponents
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Measure.Typeclasses.NoAtoms

import Mathlib.Analysis.Calculus.Deriv.Add

/-!
# Nested $\mathrm{CLE}_6$ Loop Ensembles, Gasket Measures, and $\mathrm{CLE}_6$ Metric Systems

This module formalizes the acute unit parallelogram in $\mathbb{C}$, oriented hexagonal dual
discrete percolation interface loop ensembles, nested $\mathrm{CLE}_6$ loop ensembles, one-arm
annulus measures, projected gasket measures, conformal automorphisms of the acute parallelogram,
polygonal intrinsic path length, the hierarchy of $\mathrm{CLE}_6$ pseudometric, strict, geodesic,
and resistance metric systems, dyadic Minkowski gasket box counts, published scaling-limit
theorems, and sharpness / non-vacuity witnesses.

## Main declarations

- **Acute parallelogram & hexagonal dual interface loops**:
  `PaperLib.ProbabilityTheory.acuteComplexCoord`,
  `PaperLib.ProbabilityTheory.openUnitParallelogram`,
  `PaperLib.ProbabilityTheory.closedUnitParallelogram`,
  `PaperLib.ProbabilityTheory.dualTriCentroid`,
  `PaperLib.ProbabilityTheory.IsOrientedInterfaceDualEdge`,
  `PaperLib.ProbabilityTheory.IsDiscreteInterfaceLoop`,
  `PaperLib.ProbabilityTheory.discreteInterfaceLoops`,
  `PaperLib.ProbabilityTheory.discreteInterfaceLoops_zero`,
  `PaperLib.ProbabilityTheory.discreteInterfaceLoops_all_false`.
- **Polygonal length, $\mathrm{CLE}_6$ metric hierarchy & dyadic box counts**:
  `PaperLib.ProbabilityTheory.polygonalChainSum`,
  `PaperLib.ProbabilityTheory.intrinsicPathLength`,
  `PaperLib.ProbabilityTheory.traceConductanceWeight_const_mul`,
  `PaperLib.ProbabilityTheory.IsCLE6PseudometricSystem`,
  `PaperLib.ProbabilityTheory.IsStrictCLE6MetricSystem`,
  `PaperLib.ProbabilityTheory.IsGeodesicCLE6MetricSystem`,
  `PaperLib.ProbabilityTheory.IsResistanceCLE6MetricSystem`,
  `PaperLib.ProbabilityTheory.gasketDyadicBoxCount`.
- **Published pillar (`megatheorem`) & sharpness/non-vacuity witnesses**:
  `PaperLib.ProbabilityTheory.loopEnsembleMeasurableSpace`,
  `PaperLib.ProbabilityTheory.IsNestedCLE6Ensemble`,
  `PaperLib.ProbabilityTheory.IsMacroscopicTopologicalAnnulus`,
  `PaperLib.ProbabilityTheory.gasketProjMeasure`,
  `PaperLib.ProbabilityTheory.IsConformalAutoParallelogram`,
  `PaperLib.ProbabilityTheory.pushLoop`,
  `PaperLib.ProbabilityTheory.pushLoopEnsemble`,
  `PaperLib.ProbabilityTheory.camia_newman_interface_loop_convergence`,
  `PaperLib.ProbabilityTheory.isConformalAutoParallelogram_id`,
  `PaperLib.ProbabilityTheory.isConformalAutoParallelogram_centralSymm`,
  `PaperLib.ProbabilityTheory.not_isNestedCLE6Ensemble_empty`,
  `PaperLib.ProbabilityTheory.not_isNestedCLE6Ensemble_of_zero_diam_loop`,
  `PaperLib.ProbabilityTheory.not_isNestedCLE6Ensemble_of_infinite_diam_ge`,
  `PaperLib.ProbabilityTheory.not_noAtoms_dirac_gasket`.

## Main results

- `PaperLib.ProbabilityTheory.dist_acuteComplexCoord_eq`,
  `PaperLib.ProbabilityTheory.isCompact_closedUnitParallelogram`,
  `PaperLib.ProbabilityTheory.intrinsicPathLength_const_mul`,
  `PaperLib.ProbabilityTheory.traceConductanceWeight_const_mul`,
  `PaperLib.ProbabilityTheory.IsCLE6PseudometricSystem.const_mul`,
  `PaperLib.ProbabilityTheory.IsStrictCLE6MetricSystem.const_mul`,
  `PaperLib.ProbabilityTheory.IsStrictCLE6MetricSystem.scalar_unique`,
  `PaperLib.ProbabilityTheory.IsGeodesicCLE6MetricSystem.const_mul`,
  `PaperLib.ProbabilityTheory.IsResistanceCLE6MetricSystem.const_mul`,
  `PaperLib.ProbabilityTheory.not_isNestedCLE6Ensemble_empty`,
  `PaperLib.ProbabilityTheory.camia_newman_interface_loop_convergence`.

## References

- F. Camia and C. M. Newman, *Two-dimensional critical percolation: the full scaling limit*,
  Comm. Math. Phys. **268** (2006), no. 1, 1–38.
-/

public section

noncomputable section

open PaperLib.Analysis Complex EuclideanGeometry Filter GromovHausdorff MeasureTheory Metric
  PlanarLoopGasket ProbabilityTheory Set SimpleGraph Topology
open scoped ENNReal NNReal PlanarLoopGasket

namespace PaperLib.ProbabilityTheory

instance instMeasurableSpacePrimeEndSpace (U : Set ℂ) (G : Set PlanarLoop) :
    MeasurableSpace (PrimeEndSpace U G) :=
  borel (PrimeEndSpace U G)

instance instBorelSpacePrimeEndSpace (U : Set ℂ) (G : Set PlanarLoop) :
    BorelSpace (PrimeEndSpace U G) :=
  ⟨rfl⟩

/-! ### Section 1: Acute Unit Parallelogram, Subdomain Sites, and Discrete Interface Loops -/

section AcuteParallelogramAndInterfaces

/-- Complex acute coordinate map `Φ_ℂ(x, y) = (x + y / 2) + i (√3 / 2) y`. -/
def acuteComplexCoord (p : ℝ × ℝ) : ℂ :=
  ⟨p.1 + (1 / 2 : ℝ) * p.2, (Real.sqrt 3 / 2) * p.2⟩

/-- Definitional formula for `acuteComplexCoord`. -/
lemma acuteComplexCoord_def (p : ℝ × ℝ) :
    acuteComplexCoord p = ⟨p.1 + (1 / 2 : ℝ) * p.2, (Real.sqrt 3 / 2) * p.2⟩ := by rfl

/-- Continuity of `acuteComplexCoord`. -/
lemma continuous_acuteComplexCoord : Continuous acuteComplexCoord := by
  rw [show acuteComplexCoord =
    fun p : ℝ × ℝ ↦ ((p.1 + (1 / 2 : ℝ) * p.2 : ℝ) : ℂ) +
      (((Real.sqrt 3 / 2) * p.2 : ℝ) : ℂ) * Complex.I by
      funext p
      apply Complex.ext <;> simp [acuteComplexCoord_def]]
  fun_prop

/-- **Isometry between `acuteComplexCoord` in `ℂ` and `triangularCoordToEuclidean` in `ℝ²`.** -/
theorem dist_acuteComplexCoord_eq (p q : ℝ × ℝ) :
    dist (acuteComplexCoord p) (acuteComplexCoord q) =
      dist (triangularCoordToEuclidean p) (triangularCoordToEuclidean q) := by
  have hsqC : dist (acuteComplexCoord p) (acuteComplexCoord q) ^ 2 =
      (p.1 - q.1) ^ 2 + (p.1 - q.1) * (p.2 - q.2) + (p.2 - q.2) ^ 2 := by
    rw [Complex.dist_eq, Complex.sq_norm, Complex.normSq_apply]
    simp only [acuteComplexCoord_def, Complex.sub_re, Complex.sub_im]
    have h3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
    nlinarith
  have hsqE := dist_triangularCoordToEuclidean_sq p q
  have heq_sq : dist (acuteComplexCoord p) (acuteComplexCoord q) ^ 2 =
      dist (triangularCoordToEuclidean p) (triangularCoordToEuclidean q) ^ 2 :=
    hsqC.trans hsqE.symm
  nlinarith [heq_sq, dist_nonneg (x := acuteComplexCoord p) (y := acuteComplexCoord q),
    dist_nonneg (x := triangularCoordToEuclidean p) (y := triangularCoordToEuclidean q)]

/-- Open acute unit parallelogram `U₀ = Φ_ℂ((0, 1) × (0, 1)) ⊆ ℂ`. -/
def openUnitParallelogram : Set ℂ :=
  acuteComplexCoord '' (Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1)

/-- Closed acute unit parallelogram `Ū₀ = Φ_ℂ([0, 1] × [0, 1]) ⊆ ℂ`. -/
def closedUnitParallelogram : Set ℂ :=
  acuteComplexCoord '' (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1)

/-- Center point `Φ_ℂ(1/2, 1/2)` of the acute unit parallelogram. -/
def unitParallelogramCenter : ℂ :=
  acuteComplexCoord (1 / 2, 1 / 2)

/-- Compactness of `closedUnitParallelogram`. -/
theorem isCompact_closedUnitParallelogram : IsCompact closedUnitParallelogram :=
  (isCompact_Icc.prod isCompact_Icc).image continuous_acuteComplexCoord

/-- Boundedness of `closedUnitParallelogram`. -/
theorem isBounded_closedUnitParallelogram : Bornology.IsBounded closedUnitParallelogram :=
  isCompact_closedUnitParallelogram.isBounded

/-- Boundedness of `openUnitParallelogram`. -/
theorem isBounded_openUnitParallelogram : Bornology.IsBounded openUnitParallelogram :=
  isBounded_closedUnitParallelogram.subset
    (image_mono (prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self))

instance instCompactSpaceClosedUnitParallelogram : CompactSpace ↥closedUnitParallelogram :=
  isCompact_iff_compactSpace.mp isCompact_closedUnitParallelogram

instance instNonemptyClosedUnitParallelogram : Nonempty ↥closedUnitParallelogram :=
  ⟨⟨unitParallelogramCenter, ⟨(1 / 2, 1 / 2), ⟨by norm_num, by norm_num⟩, rfl⟩⟩⟩

/-- Rescaled lattice coordinate `Φ_ℂ(p₁ / n, p₂ / n) ∈ ℂ` on `𝐓_n = (1 / n) 𝐓`. -/
def rescaledAcuteSite (n : ℕ) (p : ℤ × ℤ) : ℂ :=
  acuteComplexCoord ((p.1 : ℝ) / (n : ℝ), (p.2 : ℝ) / (n : ℝ))

/-- Discrete subdomain site set `Λ_{U, n} = {p ∈ ℤ² | Φ_ℂ(p / n) ∈ U}`. -/
def subdomainSites (U : Set ℂ) (n : ℕ) : Set (ℤ × ℤ) :=
  {p : ℤ × ℤ | rescaledAcuteSite n p ∈ U}

/-- Centroid in `ℂ` of a triangular lattice face `{p, q, r}` at mesh `1 / n`. -/
def dualTriCentroid (n : ℕ) (p q r : ℤ × ℤ) : ℂ :=
  (rescaledAcuteSite n p + rescaledAcuteSite n q + rescaledAcuteSite n r) / 3

/-- Oriented hexagonal dual interface edge `u → v` at mesh `1 / n` (`n ≥ 1`) for subdomain `U`
with closed exterior boundary: `u` and `v` are centroids of two distinct equilateral triangles
sharing an edge `{p, q}` with `p ∈ subdomainSites U n`, `ω p = true`, and
`q ∉ subdomainSites U n ∨ ω q = false`, oriented with the open site `p` strictly to the left. -/
def IsOrientedInterfaceDualEdge (U : Set ℂ) (n : ℕ) (ω : (ℤ × ℤ) → Bool) (u v : ℂ) : Prop :=
  0 < n ∧
    ∃ p q r₁ r₂ : ℤ × ℤ,
      acuteTriangularLatticeGraph.Adj p q ∧
      acuteTriangularLatticeGraph.Adj p r₁ ∧ acuteTriangularLatticeGraph.Adj q r₁ ∧
      acuteTriangularLatticeGraph.Adj p r₂ ∧ acuteTriangularLatticeGraph.Adj q r₂ ∧
      r₁ ≠ r₂ ∧
      p ∈ subdomainSites U n ∧ ω p = true ∧
      (q ∉ subdomainSites U n ∨ ω q = false) ∧
      u = dualTriCentroid n p q r₁ ∧ v = dualTriCentroid n p q r₂ ∧
      0 < (v - u).re * (rescaledAcuteSite n p - u).im -
        (v - u).im * (rescaledAcuteSite n p - u).re

/-- Predicate characterizing an oriented simple hexagonal percolation interface loop `γ` inside
subdomain `U` at mesh `1 / n` (`n ≥ 1`) with closed exterior boundary: `γ` traverses a simple
cyclic sequence `v : Fin k → ℂ` (`k ≥ 3`) of oriented interface dual edges piecewise linearly at
uniform arc speed. -/
def IsDiscreteInterfaceLoop (U : Set ℂ) (n : ℕ) (ω : (ℤ × ℤ) → Bool) (γ : PlanarLoop) : Prop :=
  ∃ (k : ℕ) (hk : 3 ≤ k) (v : Fin k → ℂ),
    Function.Injective v ∧
    (∀ i : Fin k,
      IsOrientedInterfaceDualEdge U n ω (v i) (v ⟨(i.1 + 1) % k, Nat.mod_lt _ (by omega)⟩)) ∧
    ∀ (i : Fin k) (s : ℝ), 0 ≤ s → s ≤ 1 →
      γ (((((i.1 : ℝ) + s) / (k : ℝ)) * (2 * Real.pi) : ℝ) : Real.Angle) =
        ((1 - s) : ℝ) • v i + s • v ⟨(i.1 + 1) % k, Nat.mod_lt _ (by omega)⟩

/-- Collection `Γ_{U, n}(ω)` of discrete percolation interface loops in `U` at mesh `1 / n`. -/
def discreteInterfaceLoops (U : Set ℂ) (n : ℕ) (ω : (ℤ × ℤ) → Bool) : Set PlanarLoop :=
  {γ : PlanarLoop | IsDiscreteInterfaceLoop U n ω γ}

/-- At degenerate mesh parameter `n = 0`, no discrete interface loops exist. -/
@[simp]
lemma discreteInterfaceLoops_zero (U : Set ℂ) (ω : (ℤ × ℤ) → Bool) :
    discreteInterfaceLoops U 0 ω = ∅ := by
  ext γ
  simp only [discreteInterfaceLoops, mem_ofPred_eq, mem_empty_iff_false, iff_false]
  rintro ⟨k, hk, v, _, hedge, _⟩
  exact (hedge ⟨0, by omega⟩).1.ne' rfl

/-- In the all-closed configuration `ω ≡ false`, no discrete interface loops exist. -/
@[simp]
lemma discreteInterfaceLoops_all_false (U : Set ℂ) (n : ℕ) :
    discreteInterfaceLoops U n (fun _ ↦ false) = ∅ := by
  ext γ
  simp only [discreteInterfaceLoops, mem_ofPred_eq, mem_empty_iff_false, iff_false]
  rintro ⟨k, hk, v, _, hedge, _⟩
  obtain ⟨_, p, _, _, _, _, _, _, _, _, _, _, hopen, _⟩ := hedge ⟨0, by omega⟩
  exact Bool.false_ne_true hopen

/-- Dyadic level-`k` half-open parallelogram box
`Φ_ℂ([i 2^{-k}, (i+1) 2^{-k}) × [j 2^{-k}, (j+1) 2^{-k}))`. -/
def dyadicParallelogramBox (k i j : ℕ) : Set ℂ :=
  acuteComplexCoord ''
    (Ico ((i : ℝ) * (2 : ℝ) ^ (-(k : ℤ))) (((i : ℝ) + 1) * (2 : ℝ) ^ (-(k : ℤ))) ×ˢ
      Ico ((j : ℝ) * (2 : ℝ) ^ (-(k : ℤ))) (((j : ℝ) + 1) * (2 : ℝ) ^ (-(k : ℤ))))

/-- Doubled dyadic parallelogram box `2 Q` centered at the midpoint of
`dyadicParallelogramBox k i j`. -/
def doubledDyadicParallelogramBox (k i j : ℕ) : Set ℂ :=
  acuteComplexCoord ''
    (Ico (((i : ℝ) - 1 / 2) * (2 : ℝ) ^ (-(k : ℤ)))
        (((i : ℝ) + 3 / 2) * (2 : ℝ) ^ (-(k : ℤ))) ×ˢ
      Ico (((j : ℝ) - 1 / 2) * (2 : ℝ) ^ (-(k : ℤ)))
        (((j : ℝ) + 3 / 2) * (2 : ℝ) ^ (-(k : ℤ))))

/-- Family `𝒬` of open simply connected interiors of finite unions of dyadic parallelogram boxes in
`[0, 1)²`. -/
def dyadicSimplyConnectedDomains : Set (Set ℂ) :=
  {Q : Set ℂ | ∃ (k : ℕ) (S : Finset (ℕ × ℕ)),
    (∀ p ∈ S, p.1 < 2 ^ k ∧ p.2 < 2 ^ k) ∧
    Q = interior (⋃ p ∈ S, dyadicParallelogramBox k p.1 p.2) ∧ IsSimplyConnected Q}

/-- Normalized discrete annulus one-arm counting measure `μ_n^A` on `closedUnitParallelogram`
for disjoint inner and outer complementary regions `innerFace, outerFace ⊆ ℂ`. -/
def discreteAnnulusOneArmMeasure (innerFace outerFace : Set ℂ) (n : ℕ)
    (ω : (ℤ × ℤ) → Bool) : Measure ↥closedUnitParallelogram :=
  let weight : ℝ≥0∞ := ENNReal.ofReal (1 / ((n : ℝ) ^ 2 * triOneArmProb 1 n))
  let pts : Finset (ℤ × ℤ) :=
    @Finset.filter (ℤ × ℤ)
      (fun x ↦ rescaledAcuteSite n x ∈ innerFace ∧
        ∃ y : ℤ × ℤ, rescaledAcuteSite n y ∈ outerFace ∧
          y ∈ acuteTriangularLatticeGraph.siteCluster ω x)
      (Classical.decPred _)
      (Finset.Ico 0 (n : ℤ) ×ˢ Finset.Ico 0 (n : ℤ))
  weight • ∑ x ∈ pts,
    @dite _ (rescaledAcuteSite n x ∈ closedUnitParallelogram) (Classical.propDecidable _)
      (fun hx ↦ Measure.dirac ⟨rescaledAcuteSite n x, hx⟩)
      (fun _ ↦ 0)

end AcuteParallelogramAndInterfaces

/-! ### Section 2: Polygonal Intrinsic Length and the $\mathrm{CLE}_6$ Metric Hierarchy -/

section CLEMetricHierarchy

/-- Polygonal chain sum `∑_{i=1}^M d(γ(t_{i-1}), γ(t_i))` along a list of parameter times in
`[0, 1]`. -/
def polygonalChainSum {X : Type*} (d : X → X → ℝ) (γ : unitInterval → X) :
    List unitInterval → ℝ
  | [] => 0
  | [_] => 0
  | s :: t :: rest => d (γ s) (γ t) + polygonalChainSum d γ (t :: rest)

/-- Definitional formula for `polygonalChainSum` on two or more points. -/
@[simp, grind =]
lemma polygonalChainSum_cons_cons {X : Type*} (d : X → X → ℝ) (γ : unitInterval → X)
    (s t : unitInterval) (rest : List unitInterval) :
    polygonalChainSum d γ (s :: t :: rest) =
      d (γ s) (γ t) + polygonalChainSum d γ (t :: rest) := by rfl

/-- Linear scaling of `polygonalChainSum` under scalar multiplication of `d`. -/
lemma polygonalChainSum_const_mul {X : Type*} (c : ℝ) (d : X → X → ℝ) (γ : unitInterval → X) :
    ∀ pts : List unitInterval,
      polygonalChainSum (fun x y ↦ c * d x y) γ pts = c * polygonalChainSum d γ pts
  | [] => by simp [polygonalChainSum]
  | [_] => by simp [polygonalChainSum]
  | s :: t :: rest => by
      rw [polygonalChainSum_cons_cons, polygonalChainSum_cons_cons,
        polygonalChainSum_const_mul c d γ (t :: rest)]
      ring

private lemma polygonalChainSum_nonneg {X : Type*} {d : X → X → ℝ}
    (hd : ∀ x y : X, 0 ≤ d x y) (γ : unitInterval → X) :
    ∀ pts : List unitInterval, 0 ≤ polygonalChainSum d γ pts
  | [] => le_rfl
  | [_] => le_rfl
  | s :: t :: rest => add_nonneg (hd (γ s) (γ t)) (polygonalChainSum_nonneg hd γ (t :: rest))

/-- Monotone parameter partition `0 ≤ t₀ ≤ t₁ ≤ ... ≤ t_M ≤ 1` in `unitInterval`. -/
def IsMonotonePartition : List unitInterval → Prop
  | [] => True
  | [_] => True
  | s :: t :: rest => s ≤ t ∧ IsMonotonePartition (t :: rest)

/-- **Polygonal intrinsic path length**
`L_d(γ) = ⨆_{0 ≤ t₀ ≤ ... ≤ t_M ≤ 1} ∑ d(γ(t_{i-1}), γ(t_i)) ∈ ℝ≥0∞`. -/
def intrinsicPathLength {X : Type*} (d : X → X → ℝ) (γ : unitInterval → X) : ℝ≥0∞ :=
  ⨆ (pts : List unitInterval) (_ : IsMonotonePartition pts),
    ENNReal.ofReal (polygonalChainSum d γ pts)

/-- Definitional formula for `intrinsicPathLength`. -/
lemma intrinsicPathLength_def {X : Type*} (d : X → X → ℝ) (γ : unitInterval → X) :
    intrinsicPathLength d γ =
      ⨆ (pts : List unitInterval) (_ : IsMonotonePartition pts),
        ENNReal.ofReal (polygonalChainSum d γ pts) := by rfl

/-- **Intrinsic path length of the zero kernel vanishes identically.** -/
@[simp]
theorem intrinsicPathLength_zero {X : Type*} (γ : unitInterval → X) :
    intrinsicPathLength (fun _ _ : X ↦ (0 : ℝ)) γ = 0 := by
  have hz : ∀ pts : List unitInterval, polygonalChainSum (fun _ _ : X ↦ (0 : ℝ)) γ pts = 0 := by
    intro pts
    have h := polygonalChainSum_const_mul 0 (fun _ _ : X ↦ (0 : ℝ)) γ pts
    simpa using h
  rw [intrinsicPathLength_def]
  simp [hz]

/-- **Homogeneity of `intrinsicPathLength`** under multiplication by `c ≥ 0`. -/
theorem intrinsicPathLength_const_mul {X : Type*} (d : X → X → ℝ) {c : ℝ} (hc : 0 ≤ c)
    (γ : unitInterval → X) :
    intrinsicPathLength (fun x y ↦ c * d x y) γ = ENNReal.ofReal c * intrinsicPathLength d γ := by
  rw [intrinsicPathLength_def, intrinsicPathLength_def, ENNReal.mul_iSup]
  refine iSup_congr fun pts ↦ ?_
  rw [ENNReal.mul_iSup]
  refine iSup_congr fun _ ↦ ?_
  rw [polygonalChainSum_const_mul, ENNReal.ofReal_mul hc]

/-- **Trace conductance weight scaling under `c > 0`**: for any Kigami resistance metric `R` and
nonempty finite subset `A`, scaling `R` by `c > 0` scales `traceConductanceWeight` by `c⁻¹`. -/
theorem traceConductanceWeight_const_mul {K : Type*} {R : K → K → ℝ}
    (hR : IsKigamiResistanceMetric R) {A : Finset K} (hA : A.Nonempty) {c : ℝ} (hc : 0 < c)
    (a b : ↥A) :
    traceConductanceWeight (fun x y ↦ c * R x y) A a b =
      Real.toNNReal c⁻¹ * traceConductanceWeight R A a b := by
  let r : ℝ≥0 := Real.toNNReal c⁻¹
  have hr_coe : (r : ℝ) = c⁻¹ := Real.coe_toNNReal c⁻¹ (inv_nonneg.mpr hc.le)
  have hr_pos : (0 : ℝ) < (r : ℝ) := hr_coe.symm ▸ inv_pos.mpr hc
  obtain ⟨hw_zero, hw_eff⟩ := traceConductanceWeight_spec hR hA
  have hfun : traceConductanceWeight (fun x y ↦ c * R x y) A =
      r • traceConductanceWeight R A := by
    refine (eq_traceConductanceWeight_of_realizes (hR.const_mul hc) hA (hw_zero.smul r) ?_).symm
    intro x y hxy
    obtain ⟨hpos, heq⟩ := hw_eff x y hxy
    refine ⟨?_, ?_⟩
    · rw [effectiveConductance_smul_conductance]
      exact mul_pos hr_pos hpos
    · rw [effectiveResistance_smul_conductance, hr_coe, inv_inv, heq]
  exact congrFun (congrFun hfun a) b

/-- Gasket slice `𝒳 ∩ V̄ = {x ∈ X | π(x) ∈ closure V}` inside
`PrimeEndSpace openUnitParallelogram G`. -/
def gasketSlice {G : Set PlanarLoop} (X : Set (PrimeEndSpace openUnitParallelogram G))
    (V : Set ℂ) : Set (PrimeEndSpace openUnitParallelogram G) :=
  {x ∈ X | primeEndProj openUnitParallelogram G x ∈ closure V}

/-- Topological separation of `x` from `y` inside `S` by removing `cut`: no continuous path in
`S \ cut` joins `x` to `y`. -/
def SeparatesInSlice {X : Type*} [TopologicalSpace X] (S cut : Set X) (x y : X) : Prop :=
  ∀ γ : C(unitInterval, X), γ 0 = x → γ 1 = y → (∀ t : unitInterval, γ t ∈ S) →
    ∃ t : unitInterval, γ t ∈ cut

/-- **Coupled $\mathrm{CLE}_6$ pseudometric system** (`(𝔡_V)_{V ∈ ℭ}`): almost-sure
pseudometricity, prime-end path-metric continuity, monotonicity, cut-point compatibility,
cut-point series law, and finite-cutset generalized parallel law. -/
def IsCLE6PseudometricSystem {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {Γ : Ω → Set PlanarLoop}
    (X : ∀ ω : Ω, Set (PrimeEndSpace openUnitParallelogram (Γ ω)))
    (admissibleRegions : Ω → Set (Set ℂ))
    (fd : ∀ ω : Ω, Set ℂ →
      PrimeEndSpace openUnitParallelogram (Γ ω) →
      PrimeEndSpace openUnitParallelogram (Γ ω) → ℝ) : Prop :=
  ∀ᵐ ω ∂P,
    ∀ V ∈ admissibleRegions ω,
      let GV := gasketSlice (X ω) V
      (∀ x ∈ GV, fd ω V x x = 0) ∧
      (∀ x ∈ GV, ∀ y ∈ GV, 0 ≤ fd ω V x y ∧ fd ω V x y = fd ω V y x) ∧
      (∀ x ∈ GV, ∀ y ∈ GV, ∀ z ∈ GV, fd ω V x z ≤ fd ω V x y + fd ω V y z) ∧
      Continuous (fun p : ↥GV × ↥GV ↦ fd ω V p.1.1 p.2.1) ∧
      (∀ V' ∈ admissibleRegions ω, V ⊆ V' →
        let GV' := gasketSlice (X ω) V'
        (∀ x ∈ GV, ∀ y ∈ GV, fd ω V' x y ≤ fd ω V x y) ∧
        (∀ x ∈ GV, ∀ y ∈ GV,
          (∀ u ∈ GV' \ GV, ∃ z ∈ GV, SeparatesInSlice GV' {z} u x ∧ SeparatesInSlice GV' {z} u y) →
            fd ω V' x y = fd ω V x y)) ∧
      (∀ x ∈ GV, ∀ y ∈ GV, ∀ z ∈ GV,
        SeparatesInSlice GV {z} x y → fd ω V x y = fd ω V x z + fd ω V z y) ∧
      (∀ x ∈ GV, ∀ y ∈ GV, ∀ (S : Finset ↥GV), S.Nonempty →
        SeparatesInSlice GV ((Subtype.val : ↥GV → _) '' (S : Set ↥GV)) x y →
        ∀ Vx ∈ admissibleRegions ω,
          (∀ γ : C(unitInterval, PrimeEndSpace openUnitParallelogram (Γ ω)),
            γ 0 = x → (∀ t, γ t ∈ GV ∧ γ t ∉ (Subtype.val : ↥GV → _) '' (S : Set ↥GV)) →
              ∀ t, γ t ∈ gasketSlice (X ω) Vx) →
          ∃ z ∈ S, (1 / (S.card : ℝ)) * fd ω Vx x z.1 ≤ fd ω V x y)

/-- Definitional formula for `IsCLE6PseudometricSystem`. -/
lemma isCLE6PseudometricSystem_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {Γ : Ω → Set PlanarLoop}
    (X : ∀ ω : Ω, Set (PrimeEndSpace openUnitParallelogram (Γ ω)))
    (admissibleRegions : Ω → Set (Set ℂ))
    (fd : ∀ ω : Ω, Set ℂ →
      PrimeEndSpace openUnitParallelogram (Γ ω) →
      PrimeEndSpace openUnitParallelogram (Γ ω) → ℝ) :
    IsCLE6PseudometricSystem P X admissibleRegions fd =
      (∀ᵐ ω ∂P,
        ∀ V ∈ admissibleRegions ω,
          let GV := gasketSlice (X ω) V
          (∀ x ∈ GV, fd ω V x x = 0) ∧
          (∀ x ∈ GV, ∀ y ∈ GV, 0 ≤ fd ω V x y ∧ fd ω V x y = fd ω V y x) ∧
          (∀ x ∈ GV, ∀ y ∈ GV, ∀ z ∈ GV, fd ω V x z ≤ fd ω V x y + fd ω V y z) ∧
          Continuous (fun p : ↥GV × ↥GV ↦ fd ω V p.1.1 p.2.1) ∧
          (∀ V' ∈ admissibleRegions ω, V ⊆ V' →
            let GV' := gasketSlice (X ω) V'
            (∀ x ∈ GV, ∀ y ∈ GV, fd ω V' x y ≤ fd ω V x y) ∧
            (∀ x ∈ GV, ∀ y ∈ GV,
              (∀ u ∈ GV' \ GV, ∃ z ∈ GV,
                SeparatesInSlice GV' {z} u x ∧ SeparatesInSlice GV' {z} u y) →
              fd ω V' x y = fd ω V x y)) ∧
          (∀ x ∈ GV, ∀ y ∈ GV, ∀ z ∈ GV,
            SeparatesInSlice GV {z} x y → fd ω V x y = fd ω V x z + fd ω V z y) ∧
          (∀ x ∈ GV, ∀ y ∈ GV, ∀ (S : Finset ↥GV), S.Nonempty →
            SeparatesInSlice GV ((Subtype.val : ↥GV → _) '' (S : Set ↥GV)) x y →
            ∀ Vx ∈ admissibleRegions ω,
              (∀ γ : C(unitInterval, PrimeEndSpace openUnitParallelogram (Γ ω)),
                γ 0 = x → (∀ t, γ t ∈ GV ∧ γ t ∉ (Subtype.val : ↥GV → _) '' (S : Set ↥GV)) →
                  ∀ t, γ t ∈ gasketSlice (X ω) Vx) →
              ∃ z ∈ S, (1 / (S.card : ℝ)) * fd ω Vx x z.1 ≤ fd ω V x y)) := by rfl

/-- **Geodesic $\mathrm{CLE}_6$ metric system**: a $\mathrm{CLE}_6$ pseudometric system whose
regional distances equal the infimum of polygonal `fd ω (fullDomain ω)`-lengths of continuous
paths in `𝒳 ∩ V̄`. -/
def IsGeodesicCLE6MetricSystem {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {Γ : Ω → Set PlanarLoop}
    (X : ∀ ω : Ω, Set (PrimeEndSpace openUnitParallelogram (Γ ω)))
    (fullDomain : Ω → Set ℂ)
    (admissibleRegions : Ω → Set (Set ℂ))
    (fd : ∀ ω : Ω, Set ℂ →
      PrimeEndSpace openUnitParallelogram (Γ ω) →
      PrimeEndSpace openUnitParallelogram (Γ ω) → ℝ) : Prop :=
  IsCLE6PseudometricSystem P X admissibleRegions fd ∧
    ∀ᵐ ω ∂P, ∀ V ∈ admissibleRegions ω,
      ∀ x ∈ gasketSlice (X ω) V, ∀ y ∈ gasketSlice (X ω) V,
        ENNReal.ofReal (fd ω V x y) =
          ⨅ (γ : C(unitInterval, PrimeEndSpace openUnitParallelogram (Γ ω)))
            (_ : γ 0 = x ∧ γ 1 = y ∧ ∀ t, γ t ∈ gasketSlice (X ω) V),
            intrinsicPathLength (fd ω (fullDomain ω)) γ

/-- Definitional formula for `IsGeodesicCLE6MetricSystem`. -/
lemma isGeodesicCLE6MetricSystem_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {Γ : Ω → Set PlanarLoop}
    (X : ∀ ω : Ω, Set (PrimeEndSpace openUnitParallelogram (Γ ω)))
    (fullDomain : Ω → Set ℂ)
    (admissibleRegions : Ω → Set (Set ℂ))
    (fd : ∀ ω : Ω, Set ℂ →
      PrimeEndSpace openUnitParallelogram (Γ ω) →
      PrimeEndSpace openUnitParallelogram (Γ ω) → ℝ) :
    IsGeodesicCLE6MetricSystem P X fullDomain admissibleRegions fd =
      (IsCLE6PseudometricSystem P X admissibleRegions fd ∧
        ∀ᵐ ω ∂P, ∀ V ∈ admissibleRegions ω,
          ∀ x ∈ gasketSlice (X ω) V, ∀ y ∈ gasketSlice (X ω) V,
            ENNReal.ofReal (fd ω V x y) =
              ⨅ (γ : C(unitInterval, PrimeEndSpace openUnitParallelogram (Γ ω)))
                (_ : γ 0 = x ∧ γ 1 = y ∧ ∀ t, γ t ∈ gasketSlice (X ω) V),
                intrinsicPathLength (fd ω (fullDomain ω)) γ) := by rfl

/-- Restriction of a finite subset `A : Finset ↥S` to another subtype `↥T` (`A ∩ T`) without
requiring `Fintype ↥T`. -/
def restrictFinsetToSlice {X : Type*} {S T : Set X} (A : Finset ↥S) : Finset ↥T :=
  A.filterMap
    (fun v ↦ @dite _ (v.1 ∈ T) (Classical.propDecidable _) (fun h ↦ some ⟨v.1, h⟩) (fun _ ↦ none))
    fun v₁ v₂ u h₁ h₂ ↦ by
      classical
      rw [Option.mem_def] at h₁ h₂
      by_cases hv₁ : v₁.1 ∈ T
      · simp only [hv₁, ↓reduceDIte, Option.some.injEq] at h₁
        by_cases hv₂ : v₂.1 ∈ T
        · simp only [hv₂, ↓reduceDIte, Option.some.injEq] at h₂
          have heq : (⟨v₁.1, hv₁⟩ : ↥T) = ⟨v₂.1, hv₂⟩ := h₁.trans h₂.symm
          exact Subtype.ext (congrArg (Subtype.val : ↥T → X) heq)
        · simp [hv₂] at h₂
      · simp [hv₁] at h₁

@[simp, grind =]
lemma mem_restrictFinsetToSlice {X : Type*} {S T : Set X} {A : Finset ↥S} {u : ↥T} :
    u ∈ restrictFinsetToSlice A ↔ ∃ v ∈ A, v.1 = u.1 := by
  classical
  simp only [restrictFinsetToSlice, Finset.mem_filterMap]
  refine ⟨fun ⟨v, hvA, hopt⟩ ↦ ?_, fun ⟨v, hvA, heq⟩ ↦ ⟨v, hvA, ?_⟩⟩
  · by_cases hvT : v.1 ∈ T
    · simp only [hvT, ↓reduceDIte, Option.some.injEq] at hopt
      exact ⟨v, hvA, congrArg (Subtype.val : ↥T → X) hopt⟩
    · simp [hvT] at hopt
  · have hvT : v.1 ∈ T := heq ▸ u.2
    simp only [hvT, ↓reduceDIte, Option.some.injEq]
    exact Subtype.ext heq

/-- Finite prefix image `{zSeq 0, ..., zSeq (m - 1)}` without requiring ambient `DecidableEq`. -/
def prefixFinset {α : Type*} (zSeq : ℕ → α) (m : ℕ) : Finset α :=
  @Finset.image ℕ α (Classical.typeDecidableEq α) zSeq (Finset.range m)

@[simp, grind =]
lemma mem_prefixFinset {α : Type*} {zSeq : ℕ → α} {m : ℕ} {x : α} :
    x ∈ prefixFinset zSeq m ↔ ∃ k < m, zSeq k = x := by
  classical
  change x ∈ (Finset.range m).image zSeq ↔ _
  simp

/-- **$\mathrm{CLE}_6$ resistance metric system**: a $\mathrm{CLE}_6$ pseudometric system such that
almost surely (a) every `(𝒳 ∩ V̄, 𝔡_V)` is a Kigami resistance metric space, and (b) every
two-point union `𝒳 ∩ V̄ = (𝒳 ∩ V̄₁) ∪ (𝒳 ∩ V̄₂)` meeting at `{a, b}` admits a dense sequence
`(z_k)` starting with `a, b` whose finite-prefix trace conductances glue with zero
cross-conductance and `w(a, b) = 0`. -/
def IsResistanceCLE6MetricSystem {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {Γ : Ω → Set PlanarLoop}
    (X : ∀ ω : Ω, Set (PrimeEndSpace openUnitParallelogram (Γ ω)))
    (admissibleRegions : Ω → Set (Set ℂ))
    (fd : ∀ ω : Ω, Set ℂ →
      PrimeEndSpace openUnitParallelogram (Γ ω) →
      PrimeEndSpace openUnitParallelogram (Γ ω) → ℝ) : Prop :=
  IsCLE6PseudometricSystem P X admissibleRegions fd ∧
    ∀ᵐ ω ∂P,
      (∀ V ∈ admissibleRegions ω,
        IsKigamiResistanceMetric
          (fun x y : ↥(gasketSlice (X ω) V) ↦ fd ω V x.1 y.1)) ∧
      ∀ V ∈ admissibleRegions ω, ∀ V₁ ∈ admissibleRegions ω,
        ∀ V₂ ∈ admissibleRegions ω,
        let GV := gasketSlice (X ω) V
        let GV₁ := gasketSlice (X ω) V₁
        let GV₂ := gasketSlice (X ω) V₂
        ∀ (a b : ↥GV), a ≠ b →
          GV = GV₁ ∪ GV₂ → GV₁ ∩ GV₂ = {a.1, b.1} →
          ∃ zSeq : ℕ → ↥GV,
            zSeq 0 = a ∧ zSeq 1 = b ∧ DenseRange zSeq ∧
            ∃ m₀ : ℕ, 2 ≤ m₀ ∧ ∀ m : ℕ, m₀ ≤ m →
              let A : Finset ↥GV := prefixFinset zSeq m
              let A₁ : Finset ↥GV₁ := restrictFinsetToSlice A
              let A₂ : Finset ↥GV₂ := restrictFinsetToSlice A
              let w := traceConductanceWeight (fun x y : ↥GV ↦ fd ω V x.1 y.1) A
              let w₁ := traceConductanceWeight (fun x y : ↥GV₁ ↦ fd ω V₁ x.1 y.1) A₁
              let w₂ := traceConductanceWeight (fun x y : ↥GV₂ ↦ fd ω V₂ x.1 y.1) A₂
              (∀ (x y : A) (x₁ y₁ : A₁), x.1.1 = x₁.1.1 → y.1.1 = y₁.1.1 → w x y = w₁ x₁ y₁) ∧
              (∀ (x y : A) (x₂ y₂ : A₂), x.1.1 = x₂.1.1 → y.1.1 = y₂.1.1 → w x y = w₂ x₂ y₂) ∧
              (∀ x y : A, x.1.1 ∈ GV₁ \ {a.1, b.1} → y.1.1 ∈ GV₂ \ {a.1, b.1} → w x y = 0) ∧
              (∀ haA : a ∈ A, ∀ hbA : b ∈ A, w ⟨a, haA⟩ ⟨b, hbA⟩ = 0)

/-- **Scalar stability of `IsCLE6PseudometricSystem`** under multiplication by any deterministic
constant `c ≥ 0`. -/
theorem IsCLE6PseudometricSystem.const_mul {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Γ : Ω → Set PlanarLoop}
    {X : ∀ ω : Ω, Set (PrimeEndSpace openUnitParallelogram (Γ ω))}
    {admissibleRegions : Ω → Set (Set ℂ)}
    {fd : ∀ ω : Ω, Set ℂ →
      PrimeEndSpace openUnitParallelogram (Γ ω) →
      PrimeEndSpace openUnitParallelogram (Γ ω) → ℝ}
    (hfd : IsCLE6PseudometricSystem P X admissibleRegions fd) {c : ℝ} (hc : 0 ≤ c) :
    IsCLE6PseudometricSystem P X admissibleRegions (fun ω V x y ↦ c * fd ω V x y) := by
  filter_upwards [hfd] with ω hω V hV
  obtain ⟨hdiag, hsymm, htri, hcont, hcomp, hser, hpar⟩ := hω V hV
  refine ⟨fun x hx ↦ by simp [hdiag x hx],
    fun x hx y hy ↦ ⟨mul_nonneg hc (hsymm x hx y hy).1, by rw [(hsymm x hx y hy).2]⟩,
    fun x hx y hy z hz ↦ by linarith [mul_le_mul_of_nonneg_left (htri x hx y hy z hz) hc],
    continuous_const.mul hcont,
    fun V' hV' hsub ↦
      ⟨fun x hx y hy ↦ mul_le_mul_of_nonneg_left ((hcomp V' hV' hsub).1 x hx y hy) hc,
      fun x hx y hy hsep ↦ by rw [(hcomp V' hV' hsub).2 x hx y hy hsep]⟩,
    fun x hx y hy z hz hsep ↦ by rw [hser x hx y hy z hz hsep, mul_add],
    fun x hx y hy S hS hsep Vx hVx hconn ↦ ?_⟩
  obtain ⟨z, hzS, hle⟩ := hpar x hx y hy S hS hsep Vx hVx hconn
  refine ⟨z, hzS, ?_⟩
  calc (1 / (S.card : ℝ)) * (c * fd ω Vx x z.1)
      = c * ((1 / (S.card : ℝ)) * fd ω Vx x z.1) := by ring
    _ ≤ c * fd ω V x y := mul_le_mul_of_nonneg_left hle hc

/-- **Scalar stability of `IsGeodesicCLE6MetricSystem`** under multiplication by `c ≥ 0`. -/
theorem IsGeodesicCLE6MetricSystem.const_mul {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Γ : Ω → Set PlanarLoop}
    {X : ∀ ω : Ω, Set (PrimeEndSpace openUnitParallelogram (Γ ω))}
    {fullDomain : Ω → Set ℂ} {admissibleRegions : Ω → Set (Set ℂ)}
    {fd : ∀ ω : Ω, Set ℂ →
      PrimeEndSpace openUnitParallelogram (Γ ω) →
      PrimeEndSpace openUnitParallelogram (Γ ω) → ℝ}
    (hfd : IsGeodesicCLE6MetricSystem P X fullDomain admissibleRegions fd)
    {c : ℝ} (hc : 0 ≤ c) :
    IsGeodesicCLE6MetricSystem P X fullDomain admissibleRegions
      (fun ω V x y ↦ c * fd ω V x y) := by
  refine ⟨hfd.1.const_mul hc, ?_⟩
  filter_upwards [hfd.2] with ω hgeo V hV x hx y hy
  rcases eq_or_lt_of_le hc with rfl | hc_pos
  · simp only [zero_mul, ENNReal.ofReal_zero]
    have hne_top :
        (⨅ (γ : C(unitInterval, PrimeEndSpace openUnitParallelogram (Γ ω)))
          (_ : γ 0 = x ∧ γ 1 = y ∧ ∀ t, γ t ∈ gasketSlice (X ω) V),
          intrinsicPathLength (fd ω (fullDomain ω)) γ) ≠ ⊤ :=
      (hgeo V hV x hx y hy) ▸ ENNReal.ofReal_ne_top
    have hex : ∃ γ : C(unitInterval, PrimeEndSpace openUnitParallelogram (Γ ω)),
        γ 0 = x ∧ γ 1 = y ∧ ∀ t, γ t ∈ gasketSlice (X ω) V := by
      by_contra hno
      exact hne_top (iInf_eq_top.mpr fun γ ↦ iInf_eq_top.mpr fun hγ ↦ (hno ⟨γ, hγ⟩).elim)
    obtain ⟨γ₀, hγ₀⟩ := hex
    exact le_antisymm bot_le (iInf₂_le_of_le γ₀ hγ₀ (by simp [intrinsicPathLength_zero]))
  · rw [ENNReal.ofReal_mul hc, hgeo V hV x hx y hy]
    let Pγ (γ : C(unitInterval, PrimeEndSpace openUnitParallelogram (Γ ω))) : Prop :=
      γ 0 = x ∧ γ 1 = y ∧ ∀ t, γ t ∈ gasketSlice (X ω) V
    let L (γ : C(unitInterval, PrimeEndSpace openUnitParallelogram (Γ ω))) : ℝ≥0∞ :=
      intrinsicPathLength (fd ω (fullDomain ω)) γ
    have hmul_inv : ENNReal.ofReal c * ENNReal.ofReal c⁻¹ = 1 := by
      rw [← ENNReal.ofReal_mul hc, mul_inv_cancel₀ hc_pos.ne', ENNReal.ofReal_one]
    have hinv_mul : ENNReal.ofReal c⁻¹ * ENNReal.ofReal c = 1 := by
      rw [← ENNReal.ofReal_mul (inv_nonneg.mpr hc), inv_mul_cancel₀ hc_pos.ne', ENNReal.ofReal_one]
    have hiInf_mul :
        ENNReal.ofReal c * (⨅ (γ) (_ : Pγ γ), L γ) = ⨅ (γ) (_ : Pγ γ), ENNReal.ofReal c * L γ := by
      refine le_antisymm (le_iInf₂ fun γ hγ ↦ by gcongr; exact iInf₂_le γ hγ) ?_
      have hle_inv : ENNReal.ofReal c⁻¹ * (⨅ (γ) (_ : Pγ γ), ENNReal.ofReal c * L γ) ≤
          ⨅ (γ) (_ : Pγ γ), L γ := le_iInf₂ fun γ hγ ↦ by
        calc ENNReal.ofReal c⁻¹ * (⨅ (γ') (_ : Pγ γ'), ENNReal.ofReal c * L γ')
            ≤ ENNReal.ofReal c⁻¹ * (ENNReal.ofReal c * L γ) := by gcongr; exact iInf₂_le γ hγ
          _ = L γ := by rw [← mul_assoc, hinv_mul, one_mul]
      calc ⨅ (γ) (_ : Pγ γ), ENNReal.ofReal c * L γ
          = ENNReal.ofReal c * (ENNReal.ofReal c⁻¹ * (⨅ (γ) (_ : Pγ γ), ENNReal.ofReal c * L γ)) :=
            by rw [← mul_assoc, hmul_inv, one_mul]
        _ ≤ ENNReal.ofReal c * (⨅ (γ) (_ : Pγ γ), L γ) := by gcongr
    change ENNReal.ofReal c * (⨅ (γ) (_ : Pγ γ), L γ) = _
    rw [hiInf_mul]
    exact iInf_congr fun γ ↦ iInf_congr fun _ ↦
      (intrinsicPathLength_const_mul (fd ω (fullDomain ω)) hc γ).symm

/-- **Zero-branch inhabitation witness**: the identically zero family `fd ≡ 0` satisfies
`IsGeodesicCLE6MetricSystem` whenever `gasketSlice` is path-connected on admissible regions. -/
theorem isGeodesicCLE6MetricSystem_zero {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {Γ : Ω → Set PlanarLoop}
    (X : ∀ ω : Ω, Set (PrimeEndSpace openUnitParallelogram (Γ ω)))
    (fullDomain : Ω → Set ℂ)
    (admissibleRegions : Ω → Set (Set ℂ))
    (hconn : ∀ᵐ ω ∂P, ∀ V ∈ admissibleRegions ω,
      ∀ x ∈ gasketSlice (X ω) V, ∀ y ∈ gasketSlice (X ω) V,
        ∃ γ : C(unitInterval, PrimeEndSpace openUnitParallelogram (Γ ω)),
          γ 0 = x ∧ γ 1 = y ∧ ∀ t, γ t ∈ gasketSlice (X ω) V) :
    IsGeodesicCLE6MetricSystem P X fullDomain admissibleRegions (fun _ _ _ _ ↦ 0) := by
  refine ⟨Eventually.of_forall fun ω V _ ↦
    ⟨fun _ _ ↦ rfl, fun _ _ _ _ ↦ ⟨le_rfl, rfl⟩, fun _ _ _ _ _ _ ↦ by norm_num,
      continuous_const, fun _ _ _ ↦ ⟨fun _ _ _ _ ↦ le_rfl, fun _ _ _ _ _ ↦ rfl⟩,
      fun _ _ _ _ _ _ _ ↦ by norm_num,
      fun _ _ _ _ S hS _ _ _ _ ↦ let ⟨z, hz⟩ := hS; ⟨z, hz, by norm_num⟩⟩, ?_⟩
  filter_upwards [hconn] with ω hω V hV x hx y hy
  obtain ⟨γ₀, hγ₀⟩ := hω V hV x hx y hy
  rw [ENNReal.ofReal_zero]
  exact le_antisymm bot_le (iInf₂_le_of_le γ₀ hγ₀ (by simp))

/-- **Scalar stability of `IsResistanceCLE6MetricSystem` under `c > 0`**: positive rescaling
preserves both the Kigami resistance-metric property and the two-point boundary trace-weight gluing
laws. -/
theorem IsResistanceCLE6MetricSystem.const_mul {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Γ : Ω → Set PlanarLoop}
    {X : ∀ ω : Ω, Set (PrimeEndSpace openUnitParallelogram (Γ ω))}
    {admissibleRegions : Ω → Set (Set ℂ)}
    {fd : ∀ ω : Ω, Set ℂ →
      PrimeEndSpace openUnitParallelogram (Γ ω) →
      PrimeEndSpace openUnitParallelogram (Γ ω) → ℝ}
    (hfd : IsResistanceCLE6MetricSystem P X admissibleRegions fd) {c : ℝ} (hc : 0 < c) :
    IsResistanceCLE6MetricSystem P X admissibleRegions
      (fun ω V x y ↦ c * fd ω V x y) := by
  refine ⟨hfd.1.const_mul hc.le, ?_⟩
  filter_upwards [hfd.2] with ω ⟨hkig, hglue⟩
  refine ⟨fun V hV ↦ (hkig V hV).const_mul hc,
    fun V hV V₁ hV₁ V₂ hV₂ a b hab hunion hinter ↦ ?_⟩
  obtain ⟨zSeq, hz0, hz1, hdense, m₀, hm₀, hm⟩ := hglue V hV V₁ hV₁ V₂ hV₂ a b hab hunion hinter
  refine ⟨zSeq, hz0, hz1, hdense, m₀, hm₀, fun m hle ↦ ?_⟩
  obtain ⟨hg1, hg2, hg0, hgab⟩ := hm m hle
  have hm_pos : 0 < m := by omega
  have hA_ne : (prefixFinset zSeq m).Nonempty := ⟨zSeq 0, mem_prefixFinset.mpr ⟨0, hm_pos, rfl⟩⟩
  have ha_in : a.1 ∈ gasketSlice (X ω) V₁ ∩ gasketSlice (X ω) V₂ := by
    rw [hinter]; exact mem_insert a.1 _
  have haA : a ∈ prefixFinset zSeq m := hz0 ▸ mem_prefixFinset.mpr ⟨0, hm_pos, rfl⟩
  have hA1_ne :
      (restrictFinsetToSlice (T := gasketSlice (X ω) V₁) (prefixFinset zSeq m)).Nonempty :=
    ⟨⟨a.1, ha_in.1⟩, mem_restrictFinsetToSlice.mpr ⟨a, haA, rfl⟩⟩
  have hA2_ne :
      (restrictFinsetToSlice (T := gasketSlice (X ω) V₂) (prefixFinset zSeq m)).Nonempty :=
    ⟨⟨a.1, ha_in.2⟩, mem_restrictFinsetToSlice.mpr ⟨a, haA, rfl⟩⟩
  refine ⟨fun x y x₁ y₁ hx hy ↦ ?_, fun x y x₂ y₂ hx hy ↦ ?_, fun x y hx hy ↦ ?_,
    fun haA' hbA' ↦ ?_⟩
  · change traceConductanceWeight (fun u v ↦ c * fd ω V u.1 v.1) _ x y =
      traceConductanceWeight (fun u v ↦ c * fd ω V₁ u.1 v.1) _ x₁ y₁
    rw [traceConductanceWeight_const_mul (hkig V hV) hA_ne hc,
      traceConductanceWeight_const_mul (hkig V₁ hV₁) hA1_ne hc, hg1 x y x₁ y₁ hx hy]
  · change traceConductanceWeight (fun u v ↦ c * fd ω V u.1 v.1) _ x y =
      traceConductanceWeight (fun u v ↦ c * fd ω V₂ u.1 v.1) _ x₂ y₂
    rw [traceConductanceWeight_const_mul (hkig V hV) hA_ne hc,
      traceConductanceWeight_const_mul (hkig V₂ hV₂) hA2_ne hc, hg2 x y x₂ y₂ hx hy]
  · change traceConductanceWeight (fun u v ↦ c * fd ω V u.1 v.1) _ x y = 0
    rw [traceConductanceWeight_const_mul (hkig V hV) hA_ne hc, hg0 x y hx hy, mul_zero]
  · change traceConductanceWeight (fun u v ↦ c * fd ω V u.1 v.1) _ ⟨a, haA'⟩ ⟨b, hbA'⟩ = 0
    rw [traceConductanceWeight_const_mul (hkig V hV) hA_ne hc, hgab haA' hbA', mul_zero]

/-- **Sharpness witness**: on any probability space `(Ω, P)` with `P ≠ 0` where
`gasketSlice (X ω) (fullDomain ω)` almost surely contains at least two distinct points and
`fullDomain ω ∈ admissibleRegions ω`, the zero family fails `IsResistanceCLE6MetricSystem`. -/
theorem not_isResistanceCLE6MetricSystem_zero {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [NeZero P] {Γ : Ω → Set PlanarLoop}
    (X : ∀ ω : Ω, Set (PrimeEndSpace openUnitParallelogram (Γ ω)))
    (fullDomain : Ω → Set ℂ)
    (admissibleRegions : Ω → Set (Set ℂ))
    (hfull : ∀ᵐ ω ∂P, fullDomain ω ∈ admissibleRegions ω)
    (hnt : ∀ᵐ ω ∂P, ∃ x y : ↥(gasketSlice (X ω) (fullDomain ω)), x ≠ y) :
    ¬ IsResistanceCLE6MetricSystem P X admissibleRegions (fun _ _ _ _ ↦ 0) := by
  intro hres
  have hfalse : ∀ᵐ _ ∂P, False := by
    filter_upwards [hres.2, hfull, hnt] with ω ⟨hkig, _⟩ hmem ⟨x, y, hxy⟩
    exact not_isKigamiResistanceMetric_of_nonpos_offDiag hxy le_rfl (hkig _ hmem)
  have huniv : P Set.univ = 0 := by simpa using ae_iff.mp hfalse
  exact NeZero.ne P (Measure.measure_univ_eq_zero.mp huniv)

end CLEMetricHierarchy

/-! ### Section 3: Published $\mathrm{CLE}_6$ Pillars and Preprint Hypothesis Predicates -/

section PillarsAndHypotheses

/-- Reparameterization-invariant Effros–Borel σ-algebra on planar loop ensembles `Set PlanarLoop`,
generated by open hit events `{G : Set PlanarLoop | (G ∩ V).Nonempty}` for open subsets
`V ⊆ PlanarLoop` that are invariant under `loopUnifModReparamDist = 0`. -/
@[instance_reducible]
def loopEnsembleMeasurableSpace : MeasurableSpace (Set PlanarLoop) :=
  MeasurableSpace.generateFrom
    {E : Set (Set PlanarLoop) | ∃ V : Set PlanarLoop, IsOpen V ∧
      (∀ γ₁ γ₂ : PlanarLoop, loopUnifModReparamDist γ₁ γ₂ = 0 → (γ₁ ∈ V ↔ γ₂ ∈ V)) ∧
      E = {G : Set PlanarLoop | (G ∩ V).Nonempty}}

/-- Definitional formula for `loopEnsembleMeasurableSpace`. -/
lemma loopEnsembleMeasurableSpace_def :
    loopEnsembleMeasurableSpace =
      MeasurableSpace.generateFrom
        {E : Set (Set PlanarLoop) | ∃ V : Set PlanarLoop, IsOpen V ∧
          (∀ γ₁ γ₂ : PlanarLoop, loopUnifModReparamDist γ₁ γ₂ = 0 → (γ₁ ∈ V ↔ γ₂ ∈ V)) ∧
          E = {G : Set PlanarLoop | (G ∩ V).Nonempty}} := by rfl

/-- Abstract law predicate characterizing a nested $\mathrm{CLE}_6$ loop ensemble
`Γ : Ω → Set PlanarLoop` in `openUnitParallelogram` as the Camia–Newman full scaling limit of
`discreteInterfaceLoops`: `P` is a probability measure, `Γ` is Effros–Borel measurable, almost
surely every loop lies in `closedUnitParallelogram` with strictly positive diameter and only
finitely many loops exceed any positive diameter threshold `ε > 0`, and every bounded
`loopEnsembleHausdorffDist`-Lipschitz test functional `F` has integrable `F ∘ Γ` with expectation
equal to the limit of the critical discrete interface expectations. -/
def IsNestedCLE6Ensemble {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (Γ : Ω → Set PlanarLoop) : Prop :=
  IsProbabilityMeasure P ∧
    Measurable[‹MeasurableSpace Ω›, loopEnsembleMeasurableSpace] Γ ∧
    (∀ᵐ ω ∂P,
      (∀ γ ∈ Γ ω, loopTrace γ ⊆ closedUnitParallelogram ∧ 0 < loopDiam γ) ∧
      (∀ ε : ℝ, 0 < ε → {γ ∈ Γ ω | ε ≤ loopDiam γ}.Finite)) ∧
    ∀ F : Set PlanarLoop → ℝ,
      (∃ L C : ℝ, 0 ≤ L ∧ 0 ≤ C ∧
        (∀ G : Set PlanarLoop, |F G| ≤ C) ∧
        ∀ G₁ G₂ : Set PlanarLoop, |F G₁ - F G₂| ≤ L * loopEnsembleHausdorffDist G₁ G₂) →
      Integrable (fun ω ↦ F (Γ ω)) P ∧
      Tendsto
        (fun n : ℕ ↦ ∫ ω₀, F (discreteInterfaceLoops openUnitParallelogram n ω₀)
          ∂acuteTriangularCriticalMeasure)
        atTop (𝓝 (∫ ω, F (Γ ω) ∂P))

/-- Definitional formula for `IsNestedCLE6Ensemble`. -/
lemma isNestedCLE6Ensemble_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (Γ : Ω → Set PlanarLoop) :
    IsNestedCLE6Ensemble P Γ =
      (IsProbabilityMeasure P ∧
        Measurable[‹MeasurableSpace Ω›, loopEnsembleMeasurableSpace] Γ ∧
        (∀ᵐ ω ∂P,
          (∀ γ ∈ Γ ω, loopTrace γ ⊆ closedUnitParallelogram ∧ 0 < loopDiam γ) ∧
          (∀ ε : ℝ, 0 < ε → {γ ∈ Γ ω | ε ≤ loopDiam γ}.Finite)) ∧
        ∀ F : Set PlanarLoop → ℝ,
          (∃ L C : ℝ, 0 ≤ L ∧ 0 ≤ C ∧
            (∀ G : Set PlanarLoop, |F G| ≤ C) ∧
            ∀ G₁ G₂ : Set PlanarLoop, |F G₁ - F G₂| ≤ L * loopEnsembleHausdorffDist G₁ G₂) →
          Integrable (fun ω ↦ F (Γ ω)) P ∧
          Tendsto
            (fun n : ℕ ↦ ∫ ω₀, F (discreteInterfaceLoops openUnitParallelogram n ω₀)
              ∂acuteTriangularCriticalMeasure)
            atTop (𝓝 (∫ ω, F (Γ ω) ∂P))) := by rfl

/-- **Camia–Newman full scaling limit of planar critical percolation interface loops**: there exists
a probability space supporting both critical percolation configurations `(ω_n)` and a nested
$\mathrm{CLE}_6$ loop ensemble `Γ` such that `loopEnsembleHausdorffDist (Γ_n(ω_n)) (Γ)` converges
almost surely to `0`.

Reference: F. Camia and C. M. Newman, *Two-dimensional critical percolation: the full scaling
limit*, Comm. Math. Phys. **268** (2006), no. 1, 1–38, Theorem 2. -/
megatheorem camia_newman_interface_loop_convergence :
    ∃ (Omega : Type) (_ : MeasurableSpace Omega) (P : Measure Omega)
      (omegaSeq : ℕ → Omega → ((ℤ × ℤ) → Bool)) (Gamma : Omega → Set PlanarLoop),
      IsNestedCLE6Ensemble P Gamma ∧
      (∀ n : ℕ,
        Measurable (omegaSeq n) ∧ Measure.map (omegaSeq n) P = acuteTriangularCriticalMeasure) ∧
      ∀ᵐ ω : Omega ∂P,
          Tendsto
            (fun n : ℕ ↦
              loopEnsembleHausdorffDist
                (discreteInterfaceLoops openUnitParallelogram n (omegaSeq n ω)) (Gamma ω))
            atTop (𝓝 0)

/-- Macroscopic compact topological annulus in `closedUnitParallelogram` with inner and outer
complementary faces `innerFace, outerFace ⊆ ℂ` bounded by disjoint simple Lipschitz Jordan loops
`γ_in, γ_out : PlanarLoop` (GPS 2013, §5.1). -/
def IsMacroscopicTopologicalAnnulus (innerFace outerFace : Set ℂ) : Prop :=
  ∃ (γ_in γ_out : PlanarLoop) (L : ℝ≥0),
    Function.Injective γ_in ∧ Function.Injective γ_out ∧
    LipschitzWith L γ_in ∧ LipschitzWith L γ_out ∧
    innerFace.Nonempty ∧
    innerFace = loopInside γ_in ∧
    outerFace = loopOutside γ_out ∧
    closure innerFace ⊆ loopInside γ_out ∧
    closure (loopInside γ_out) ⊆ closedUnitParallelogram ∧
    IsCompact (closure (loopInside γ_out) \ innerFace)

/-- Definitional formula for `IsMacroscopicTopologicalAnnulus`. -/
lemma isMacroscopicTopologicalAnnulus_def (innerFace outerFace : Set ℂ) :
    IsMacroscopicTopologicalAnnulus innerFace outerFace =
      (∃ (γ_in γ_out : PlanarLoop) (L : ℝ≥0),
        Function.Injective γ_in ∧ Function.Injective γ_out ∧
        LipschitzWith L γ_in ∧ LipschitzWith L γ_out ∧
        innerFace.Nonempty ∧
        innerFace = loopInside γ_in ∧
        outerFace = loopOutside γ_out ∧
        closure innerFace ⊆ loopInside γ_out ∧
        closure (loopInside γ_out) ⊆ closedUnitParallelogram ∧
        IsCompact (closure (loopInside γ_out) \ innerFace)) := by rfl

/-- Enumeration `𝒳^{(m)}(Γ)` (`0`-indexed in Lean: `m : ℕ` corresponds to the `(m + 1)`-th largest
gasket cluster) of interior prime-end gaskets ordered by descending Euclidean diameter. -/
def nthGasketCluster (U : Set ℂ) (G : Set PlanarLoop) (m : ℕ) : Set (PrimeEndSpace U G) :=
  @descendingDiamSeq (Set (PrimeEndSpace U G)) ⟨∅⟩
    (fun K ↦ Metric.diam (primeEndProj U G '' K)) (gasketClusters U G) m

/-- Pushforward of a Borel measure on a prime-end gasket cluster
`K ⊆ PrimeEndSpace openUnitParallelogram G` to `ℂ` along `primeEndProj openUnitParallelogram G`. -/
def gasketProjMeasure (G : Set PlanarLoop)
    (K : Set (PrimeEndSpace openUnitParallelogram G)) (μ : Measure ↥K) : Measure ℂ :=
  μ.map (fun x : ↥K ↦ primeEndProj openUnitParallelogram G x.1)

/-- Conformal automorphism of `openUnitParallelogram` extending continuously to `ℂ` (by
Carathéodory's theorem and Tietze extension, every biholomorphism of the Jordan domain
`openUnitParallelogram` admits such an extension). -/
def IsConformalAutoParallelogram (φ : ℂ → ℂ) : Prop :=
  Continuous φ ∧
    BijOn φ closedUnitParallelogram closedUnitParallelogram ∧
    BijOn φ openUnitParallelogram openUnitParallelogram ∧
    DifferentiableOn ℂ φ openUnitParallelogram ∧
    ∀ z ∈ openUnitParallelogram, deriv φ z ≠ 0

/-- Pushforward of a planar loop `γ` along a continuous map `φ : ℂ → ℂ`. -/
def pushLoop (φ : ℂ → ℂ) (hφ : Continuous φ) (γ : PlanarLoop) : PlanarLoop :=
  ⟨φ ∘ γ, hφ.comp γ.continuous⟩

/-- Pushforward of a loop ensemble `G : Set PlanarLoop` along a continuous map `φ : ℂ → ℂ`. -/
def pushLoopEnsemble (φ : ℂ → ℂ) (hφ : Continuous φ) (G : Set PlanarLoop) : Set PlanarLoop :=
  pushLoop φ hφ '' G

/-- Non-vacuity witness: the identity map satisfies `IsConformalAutoParallelogram`. -/
theorem isConformalAutoParallelogram_id : IsConformalAutoParallelogram id := by
  refine ⟨continuous_id, bijOn_id _, bijOn_id _, differentiableOn_id, fun z _ ↦ ?_⟩
  simp

/-- Nontrivial non-vacuity witness: central `180°` symmetry `z ↦ 2 * z_ctr - z` satisfies
`IsConformalAutoParallelogram`. -/
theorem isConformalAutoParallelogram_centralSymm :
    IsConformalAutoParallelogram (fun z : ℂ ↦ 2 * unitParallelogramCenter - z) := by
  have hsym : ∀ p : ℝ × ℝ,
      2 * unitParallelogramCenter - acuteComplexCoord p = acuteComplexCoord (1 - p.1, 1 - p.2) :=
    fun p ↦ by apply Complex.ext <;> simp [unitParallelogramCenter, acuteComplexCoord_def] <;> ring
  have hinv : Function.Involutive (fun z : ℂ ↦ 2 * unitParallelogramCenter - z) := fun _ ↦ by ring
  have hbij : ∀ s : Set (ℝ × ℝ), (∀ p ∈ s, (1 - p.1, 1 - p.2) ∈ s) →
      BijOn (fun z : ℂ ↦ 2 * unitParallelogramCenter - z)
        (acuteComplexCoord '' s) (acuteComplexCoord '' s) := fun s hs ↦
    ⟨by rintro _ ⟨p, hp, rfl⟩; exact ⟨_, hs p hp, (hsym p).symm⟩, hinv.injective.injOn,
      by rintro _ ⟨p, hp, rfl⟩; refine ⟨_, ⟨_, hs p hp, rfl⟩, ?_⟩; dsimp only; rw [hsym]; congr 1
         ext <;> ring⟩
  refine ⟨continuous_const.sub continuous_id,
    hbij _ fun p hp ↦ ⟨⟨by linarith [hp.1.2], by linarith [hp.1.1]⟩,
      ⟨by linarith [hp.2.2], by linarith [hp.2.1]⟩⟩,
    hbij _ fun p hp ↦ ⟨⟨by linarith [hp.1.2], by linarith [hp.1.1]⟩,
      ⟨by linarith [hp.2.2], by linarith [hp.2.1]⟩⟩,
    ((differentiable_const _).sub differentiable_id).differentiableOn, fun z _ ↦ ?_⟩
  have hd : deriv (fun z : ℂ ↦ 2 * unitParallelogramCenter - z) z = -1 := by
    have h1 := ((hasDerivAt_const z (2 * unitParallelogramCenter)).sub (hasDerivAt_id z)).deriv
    rw [zero_sub] at h1; exact h1
  rw [hd]; norm_num

/-- Sharpness witness: any ensemble assigning a zero-diameter loop with positive `P`-outer
measure fails `IsNestedCLE6Ensemble`. -/
theorem not_isNestedCLE6Ensemble_of_zero_diam_loop {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Γ : Ω → Set PlanarLoop} (h : P {ω | ∃ γ ∈ Γ ω, loopDiam γ = 0} ≠ 0) :
    ¬ IsNestedCLE6Ensemble P Γ := by
  intro hCLE
  refine h (measure_mono_null ?_ (ae_iff.mp hCLE.2.2.1))
  intro _ ⟨γ, hγ, h0⟩ hall
  exact (hall.1 γ hγ).2.ne' h0

/-- Sharpness witness: any ensemble containing infinitely many loops of diameter at least `ε > 0`
on a set of positive `P`-outer measure fails `IsNestedCLE6Ensemble`. -/
theorem not_isNestedCLE6Ensemble_of_infinite_diam_ge {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Γ : Ω → Set PlanarLoop} {ε : ℝ} (hε : 0 < ε)
    (hinf : P {ω | {γ ∈ Γ ω | ε ≤ loopDiam γ}.Infinite} ≠ 0) :
    ¬ IsNestedCLE6Ensemble P Γ := by
  intro hCLE
  refine hinf (measure_mono_null ?_ (ae_iff.mp hCLE.2.2.1))
  intro _ hω hall
  exact hω (hall.2 ε hε)

private def hexSeg (v : Fin 6 → ℂ) (u : ℝ) : ℂ :=
  if u ≤ 1 then (1 - u) • v 0 + u • v 1
  else if u ≤ 2 then (2 - u) • v 1 + (u - 1) • v 2
  else if u ≤ 3 then (3 - u) • v 2 + (u - 2) • v 3
  else if u ≤ 4 then (4 - u) • v 3 + (u - 3) • v 4
  else if u ≤ 5 then (5 - u) • v 4 + (u - 4) • v 5
  else (6 - u) • v 5 + (u - 5) • v 0

private lemma continuous_hexSeg (v : Fin 6 → ℂ) : Continuous (hexSeg v) := by
  unfold hexSeg
  refine Continuous.if_le (by fun_prop) ?_ continuous_id continuous_const fun _ hx ↦ by
    subst hx; norm_num
  refine Continuous.if_le (by fun_prop) ?_ continuous_id continuous_const fun _ hx ↦ by
    subst hx; norm_num
  refine Continuous.if_le (by fun_prop) ?_ continuous_id continuous_const fun _ hx ↦ by
    subst hx; norm_num
  refine Continuous.if_le (by fun_prop) ?_ continuous_id continuous_const fun _ hx ↦ by
    subst hx; norm_num
  exact Continuous.if_le (by fun_prop) (by fun_prop) continuous_id continuous_const fun _ hx ↦ by
    subst hx; norm_num

private lemma exists_hexPolygonalLoop (v : Fin 6 → ℂ) :
    ∃ γ : PlanarLoop, ∀ (i : Fin 6) (s : ℝ), 0 ≤ s → s ≤ 1 →
      γ (((((i.1 : ℝ) + s) / (6 : ℝ)) * (2 * Real.pi) : ℝ) : Real.Angle) =
        ((1 - s) : ℝ) • v i + s • v ⟨(i.1 + 1) % 6, Nat.mod_lt _ (by omega)⟩ := by
  let f : ℝ → ℂ := fun t ↦ hexSeg v (6 * t / (2 * Real.pi))
  have hpi : 0 < 2 * Real.pi := by positivity
  have hf0 : f 0 = f (2 * Real.pi) := by
    simp only [f, mul_zero, zero_div, mul_div_cancel_right₀ _ hpi.ne']; norm_num [hexSeg]
  have hcont : Continuous (AddCircle.liftIco (2 * Real.pi) 0 f) :=
    AddCircle.liftIco_zero_continuous hf0
      ((continuous_hexSeg v).comp ((continuous_const.mul continuous_id).div_const _)).continuousOn
  refine ⟨⟨AddCircle.liftIco (2 * Real.pi) 0 f, hcont⟩, fun i s hs0 hs1 ↦ ?_⟩
  change AddCircle.liftIco (2 * Real.pi) 0 f
    (((((i.1 : ℝ) + s) / (6 : ℝ)) * (2 * Real.pi) : ℝ) : AddCircle (2 * Real.pi)) = _
  by_cases htop : (i.1 : ℝ) + s = 6
  · have harg : (((((i.1 : ℝ) + s) / (6 : ℝ)) * (2 * Real.pi) : ℝ) : AddCircle (2 * Real.pi)) =
        ((0 : ℝ) : AddCircle (2 * Real.pi)) := by
      rw [htop, div_self (by norm_num : (6 : ℝ) ≠ 0), one_mul]
      simp [AddCircle.coe_period]
    rw [harg, AddCircle.liftIco_zero_coe_apply (left_mem_Ico.mpr hpi)]
    have hi5 : i = 5 := by fin_cases i <;> first | rfl | (simp at htop; linarith)
    subst hi5; have hs_eq : s = 1 := by norm_num at htop; linarith
    subst hs_eq; norm_num [f, hexSeg]
  · have hlt6 : (i.1 : ℝ) + s < 6 := by
      have hi : (i.1 : ℝ) ≤ 5 := by exact_mod_cast Nat.lt_succ_iff.mp i.2
      exact lt_of_le_of_ne (by linarith) htop
    have hmem : (((i.1 : ℝ) + s) / (6 : ℝ)) * (2 * Real.pi) ∈ Ico 0 (2 * Real.pi) :=
      ⟨by positivity, by
        have : ((i.1 : ℝ) + s) / 6 < 1 := (div_lt_one (by norm_num)).mpr hlt6; nlinarith⟩
    rw [AddCircle.liftIco_zero_coe_apply hmem]
    have hsimp : 6 * ((((i.1 : ℝ) + s) / 6) * (2 * Real.pi)) / (2 * Real.pi) = (i.1 : ℝ) + s := by
      field_simp [hpi.ne']
    simp only [f, hsimp]
    by_cases hs : s = 0
    · subst hs; fin_cases i <;> norm_num [hexSeg]
    · have hs_pos : 0 < s := lt_of_le_of_ne hs0 (Ne.symm hs)
      fin_cases i <;> (dsimp only [hexSeg]; push_cast; split_ifs <;> try linarith) <;>
        (congr 1 <;> congr 1 <;> ring)

private def hexNb : Fin 6 → ℤ × ℤ
  | ⟨0, _⟩ => (2, 1) | ⟨1, _⟩ => (1, 2) | ⟨2, _⟩ => (0, 2)
  | ⟨3, _⟩ => (0, 1) | ⟨4, _⟩ => (1, 0) | ⟨5, _⟩ => (2, 0)

private lemma discreteInterfaceLoops_nonempty_of_isolated_one_one {n : ℕ} (hn : 2 ≤ n)
    {ω : (ℤ × ℤ) → Bool} (h11 : ω (1, 1) = true)
    (hq0 : ω (2, 1) = false) (hq1 : ω (1, 2) = false) (hq2 : ω (0, 2) = false)
    (hq3 : ω (0, 1) = false) (hq4 : ω (1, 0) = false) (hq5 : ω (2, 0) = false) :
    (discreteInterfaceLoops openUnitParallelogram n ω).Nonempty := by
  have hn_pos : 0 < n := by omega
  have hnr : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn_pos
  have hsqrt : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have h11_mem : (1, 1) ∈ subdomainSites openUnitParallelogram n :=
    ⟨(1 / (n : ℝ), 1 / (n : ℝ)), ⟨⟨by positivity, (div_lt_one hnr).mpr (by exact_mod_cast hn)⟩,
      ⟨by positivity, (div_lt_one hnr).mpr (by exact_mod_cast hn)⟩⟩,
      by simp [rescaledAcuteSite]⟩
  let v : Fin 6 → ℂ := fun i ↦
    dualTriCentroid n (1, 1) (hexNb i) (hexNb ⟨(i.1 + 5) % 6, Nat.mod_lt _ (by omega)⟩)
  obtain ⟨γ, hγ⟩ := exists_hexPolygonalLoop v
  refine ⟨γ, 6, by omega, v, ?_, ?_, hγ⟩
  · intro i j hij
    have hre := congrArg Complex.re hij; have him := congrArg Complex.im hij
    fin_cases i <;> fin_cases j <;>
      simp only [v, hexNb, dualTriCentroid, rescaledAcuteSite, acuteComplexCoord_def,
        Complex.div_ofNat_re, Complex.div_ofNat_im, Complex.add_re, Complex.add_im,
        Int.cast_ofNat, Int.cast_zero, Int.cast_one] at hre him ⊢ <;>
      (exfalso; field_simp [hnr.ne'] at hre him; nlinarith)
  · intro i
    have hcomm : ∀ a b : ℤ × ℤ, dualTriCentroid n (1, 1) a b = dualTriCentroid n (1, 1) b a :=
      fun a b ↦ by simp [dualTriCentroid]; ring
    refine ⟨hn_pos, (1, 1), hexNb i, hexNb ⟨(i.1 + 5) % 6, Nat.mod_lt _ (by omega)⟩,
      hexNb ⟨(i.1 + 1) % 6, Nat.mod_lt _ (by omega)⟩, ?_, ?_, ?_, ?_, ?_, ?_,
      h11_mem, h11, Or.inr ?_, rfl, ?_, ?_⟩
    · fin_cases i <;> simp [acuteTriangularLatticeGraph_adj, acuteTriangularDist_def,
        acuteTriangularNorm_mk, hexNb]
    · fin_cases i <;> simp [acuteTriangularLatticeGraph_adj, acuteTriangularDist_def,
        acuteTriangularNorm_mk, hexNb]
    · fin_cases i <;> simp [acuteTriangularLatticeGraph_adj, acuteTriangularDist_def,
        acuteTriangularNorm_mk, hexNb]
    · fin_cases i <;> simp [acuteTriangularLatticeGraph_adj, acuteTriangularDist_def,
        acuteTriangularNorm_mk, hexNb]
    · fin_cases i <;> simp [acuteTriangularLatticeGraph_adj, acuteTriangularDist_def,
        acuteTriangularNorm_mk, hexNb]
    · fin_cases i <;> simp [hexNb]
    · fin_cases i <;> simpa [hexNb]
    · fin_cases i <;> (dsimp only [v]; exact hcomm _ _)
    · fin_cases i <;>
        (simp only [v, hexNb, dualTriCentroid, rescaledAcuteSite, acuteComplexCoord_def,
          Complex.sub_re, Complex.sub_im, Complex.div_ofNat_re, Complex.div_ofNat_im,
          Complex.add_re, Complex.add_im, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
         field_simp [hnr.ne']; nlinarith [sq_pos_of_pos hnr])

/-- **Sharpness witness refuting the degenerate empty ensemble**: `(Unit, dirac (), fun _ ↦ ∅)`
does not satisfy `IsNestedCLE6Ensemble`, because the bounded `1`-Lipschitz nonemptiness indicator
integrates to `0` on `∅` while discrete critical percolation produces an isolated interface hexagon
around `(1, 1)` with probability at least `1 / 128` for every `n ≥ 2`. -/
theorem not_isNestedCLE6Ensemble_empty :
    ¬ IsNestedCLE6Ensemble (Measure.dirac ()) (fun _ : Unit ↦ (∅ : Set PlanarLoop)) := by
  classical
  intro hCLE
  let F : Set PlanarLoop → ℝ := fun G ↦ if G = ∅ then 0 else 1
  have hF_lip : ∃ L C : ℝ, 0 ≤ L ∧ 0 ≤ C ∧ (∀ G : Set PlanarLoop, |F G| ≤ C) ∧
      ∀ G₁ G₂ : Set PlanarLoop, |F G₁ - F G₂| ≤ L * loopEnsembleHausdorffDist G₁ G₂ := by
    refine ⟨1, 1, by norm_num, by norm_num, fun G ↦ by dsimp only [F]; split_ifs <;> norm_num,
      fun G₁ G₂ ↦ ?_⟩
    rw [one_mul]; by_cases h1 : G₁ = ∅ <;> by_cases h2 : G₂ = ∅
    · simp [F, h1, h2]
    · simp [F, h1, h2,
        loopEnsembleHausdorffDist_empty_of_nonempty (Set.nonempty_iff_ne_empty.mpr h2)]
    · simp [F, h1, h2,
        loopEnsembleHausdorffDist_nonempty_empty (Set.nonempty_iff_ne_empty.mpr h1)]
    · simp [F, h1, h2, loopEnsembleHausdorffDist_nonneg]
  have htend := (hCLE.2.2.2 F hF_lip).2
  rw [show ∫ _ : Unit, F ∅ ∂Measure.dirac () = 0 by simp [F]] at htend
  let S : Finset (ℤ × ℤ) := {(1, 1), (2, 1), (1, 2), (0, 2), (0, 1), (1, 0), (2, 0)}
  let E : Set ((ℤ × ℤ) → Bool) :=
    {ω | ω (1, 1) = true ∧ ω (2, 1) = false ∧ ω (1, 2) = false ∧ ω (0, 2) = false ∧
      ω (0, 1) = false ∧ ω (1, 0) = false ∧ ω (2, 0) = false}
  have hE_eq : E = ⋂ p ∈ S, (fun ω : (ℤ × ℤ) → Bool ↦ ω p) ⁻¹' {decide (p = (1, 1))} := by
    ext ω; simp [E, S]
  have hE_meas : MeasurableSet E := hE_eq ▸ Finset.measurableSet_biInter S fun p _ ↦
    (measurable_pi_apply p) (measurableSet_singleton _)
  have hE_prob : acuteTriangularCriticalMeasure E = (1 / 2 : ℝ≥0∞) ^ 7 := by
    rw [hE_eq, acuteTriangularCriticalMeasure_def, SimpleGraph.siteMeasure_def,
      bernoulliHomMeasure_def,
      (iIndepFun_eval_bernoulliProdMeasure (fun _ : ℤ × ℤ ↦ criticalSiteParam)).meas_biInter
        (fun p _ ↦ ⟨{decide (p = (1, 1))}, measurableSet_singleton _, rfl⟩)]
    have hhalf1 : (unitInterval.toNNReal criticalSiteParam : ℝ≥0∞) = (1 / 2 : ℝ≥0∞) := by
      rw [show (1 / 2 : ℝ≥0∞) = ((1 / 2 : ℝ≥0) : ℝ≥0∞) by norm_num, ENNReal.coe_inj]
      ext; exact coe_criticalSiteParam
    have hhalf0 : (unitInterval.toNNReal (unitInterval.symm criticalSiteParam) : ℝ≥0∞) =
        (1 / 2 : ℝ≥0∞) := by
      rw [show (1 / 2 : ℝ≥0∞) = ((1 / 2 : ℝ≥0) : ℝ≥0∞) by norm_num, ENNReal.coe_inj]
      ext; simp [unitInterval.coe_symm_eq, coe_criticalSiteParam]; norm_num
    have hterm : ∀ p ∈ S, bernoulliProdMeasure (fun _ : ℤ × ℤ ↦ criticalSiteParam)
        ((fun ω : (ℤ × ℤ) → Bool ↦ ω p) ⁻¹' {decide (p = (1, 1))}) = (1 / 2 : ℝ≥0∞) := by
      intro p _; by_cases hp : p = (1, 1)
      · subst hp
        change bernoulliProdMeasure (fun _ : ℤ × ℤ ↦ criticalSiteParam)
          {ω | ω (1, 1) = true} = _
        rw [bernoulliProdMeasure_eval_true, hhalf1]
      · have hset : ((fun ω : (ℤ × ℤ) → Bool ↦ ω p) ⁻¹' {decide (p = (1, 1))}) =
            {ω | ω p = false} := by ext ω; simp [hp]
        rw [hset, bernoulliProdMeasure_eval_false, hhalf0]
    rw [Finset.prod_congr rfl hterm, Finset.prod_const, show S.card = 7 by decide]
  have hge : ∀ n : ℕ, 2 ≤ n → (1 / 128 : ℝ) ≤
      ∫ ω₀, F (discreteInterfaceLoops openUnitParallelogram n ω₀)
        ∂acuteTriangularCriticalMeasure := by
    intro n hn
    let Bn : Finset (ℤ × ℤ) := Finset.Icc (0 : ℤ) (n : ℤ) ×ˢ Finset.Icc (0 : ℤ) (n : ℤ)
    have hbox : ∀ p : ℤ × ℤ, p ∈ subdomainSites openUnitParallelogram n → p ∈ Bn := by
      rintro ⟨x, y⟩ ⟨⟨a, b⟩, ⟨⟨ha0, ha1⟩, ⟨hb0, hb1⟩⟩, heq⟩
      have hre := congrArg Complex.re heq; have him := congrArg Complex.im heq
      simp only [rescaledAcuteSite, acuteComplexCoord_def] at hre him
      have hnr : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
      have hsqrt : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
      have hy : b = (y : ℝ) / (n : ℝ) := by nlinarith
      have hx : a = (x : ℝ) / (n : ℝ) := by nlinarith
      simp only [Bn, Finset.mem_product, Finset.mem_Icc]
      exact ⟨⟨by exact_mod_cast ((div_pos_iff_of_pos_right hnr).mp (hx ▸ ha0)).le,
          by exact_mod_cast ((div_lt_one hnr).mp (hx ▸ ha1)).le⟩,
        ⟨by exact_mod_cast ((div_pos_iff_of_pos_right hnr).mp (hy ▸ hb0)).le,
          by exact_mod_cast ((div_lt_one hnr).mp (hy ▸ hb1)).le⟩⟩
    let res : ((ℤ × ℤ) → Bool) → (↥Bn → Bool) := fun ω₀ p ↦ ω₀ p.1
    let extB : (↥Bn → Bool) → ((ℤ × ℤ) → Bool) := fun τ p ↦
      if hp : p ∈ Bn then τ ⟨p, hp⟩ else false
    have heq_ext : ∀ ω₀, discreteInterfaceLoops openUnitParallelogram n ω₀ =
        discreteInterfaceLoops openUnitParallelogram n (extB (res ω₀)) := fun ω₀ ↦ by
      have hedge : ∀ u v, IsOrientedInterfaceDualEdge openUnitParallelogram n ω₀ u v ↔
          IsOrientedInterfaceDualEdge openUnitParallelogram n (extB (res ω₀)) u v := fun u v ↦
        and_congr_right fun _ ↦ exists_congr fun p ↦ exists_congr fun q ↦
        exists_congr fun _ ↦ exists_congr fun _ ↦
        and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦
        and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦
        and_congr_right fun hpU ↦ by
          have hpB := hbox p hpU
          refine and_congr (by simp [extB, res, hpB]) (and_congr ?_ Iff.rfl)
          by_cases hqU : q ∈ subdomainSites openUnitParallelogram n
          · simp [extB, res, hqU, hbox q hqU]
          · simp [hqU]
      ext γ; simp only [discreteInterfaceLoops, mem_ofPred_eq, IsDiscreteInterfaceLoop]
      exact exists_congr fun k ↦ exists_congr fun _ ↦ exists_congr fun v ↦
        and_congr_right fun _ ↦ and_congr (forall_congr' fun _ ↦ hedge _ _) Iff.rfl
    have hmeas_F : Measurable (fun ω₀ ↦ F (discreteInterfaceLoops openUnitParallelogram n ω₀)) := by
      rw [show (fun ω₀ ↦ F (discreteInterfaceLoops openUnitParallelogram n ω₀)) =
          (fun τ : ↥Bn → Bool ↦ F (discreteInterfaceLoops openUnitParallelogram n (extB τ))) ∘ res
        from funext fun ω₀ ↦ congrArg F (heq_ext ω₀)]
      exact Measurable.of_discrete.comp (Measurable.of_eval fun p ↦ measurable_pi_apply p.1)
    have hint : Integrable (fun ω₀ ↦ F (discreteInterfaceLoops openUnitParallelogram n ω₀))
        acuteTriangularCriticalMeasure :=
      Integrable.of_bound hmeas_F.aestronglyMeasurable 1 (Eventually.of_forall fun ω₀ ↦ by
        rw [Real.norm_eq_abs]; dsimp only [F]; split_ifs <;> norm_num)
    have hset_le := setIntegral_le_integral (s := E) hint
      (Eventually.of_forall fun ω₀ ↦ by dsimp only [F]; split_ifs <;> norm_num)
    have honE : Set.EqOn (fun ω₀ ↦ F (discreteInterfaceLoops openUnitParallelogram n ω₀))
        (fun _ ↦ (1 : ℝ)) E := fun ω₀ ⟨h11, hq0, hq1, hq2, hq3, hq4, hq5⟩ ↦ by
      have hne :=
        discreteInterfaceLoops_nonempty_of_isolated_one_one hn h11 hq0 hq1 hq2 hq3 hq4 hq5
      simp [F, hne.ne_empty]
    rw [setIntegral_congr_fun hE_meas honE, setIntegral_const, smul_eq_mul, mul_one,
      Measure.real, hE_prob, ENNReal.toReal_pow] at hset_le
    have h12 : (1 / 2 : ℝ≥0∞).toReal = (1 / 2 : ℝ) := by norm_num
    rw [h12] at hset_le; linarith
  have hle0 : (1 / 128 : ℝ) ≤ 0 := ge_of_tendsto htend (Filter.eventually_atTop.mpr ⟨2, hge⟩)
  norm_num at hle0

/-- Sharpness witness: a Dirac mass on any point of a prime-end gasket fails `NoAtoms`, ruling out
atomic gasket measures. -/
theorem not_noAtoms_dirac_gasket (G : Set PlanarLoop)
    (K : Set (PrimeEndSpace openUnitParallelogram G)) (x : ↥K) :
    ¬ NoAtoms (Measure.dirac x) := by
  intro hna
  obtain ⟨t, ht_sub, _, ht_pos, ht_lt⟩ :=
    noAtoms_iff_forall_exists.mp hna {x} (measurableSet_singleton x) (by simp)
  rcases Set.subset_singleton_iff_eq.mp ht_sub with rfl | rfl <;> simp at ht_pos ht_lt

/-- **Strict $\mathrm{CLE}_6$ metric system**: a $\mathrm{CLE}_6$ pseudometric system that almost
surely separates distinct gasket points on every admissible region `V ∈ ℭ`. -/
def IsStrictCLE6MetricSystem {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {Γ : Ω → Set PlanarLoop}
    (X : ∀ ω : Ω, Set (PrimeEndSpace openUnitParallelogram (Γ ω)))
    (admissibleRegions : Ω → Set (Set ℂ))
    (fd : ∀ ω : Ω, Set ℂ →
      PrimeEndSpace openUnitParallelogram (Γ ω) →
      PrimeEndSpace openUnitParallelogram (Γ ω) → ℝ) : Prop :=
  IsCLE6PseudometricSystem P X admissibleRegions fd ∧
    ∀ᵐ ω ∂P, ∀ V ∈ admissibleRegions ω,
      ∀ x ∈ gasketSlice (X ω) V, ∀ y ∈ gasketSlice (X ω) V, x ≠ y → 0 < fd ω V x y

/-- Definitional formula for `IsStrictCLE6MetricSystem`. -/
lemma isStrictCLE6MetricSystem_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {Γ : Ω → Set PlanarLoop}
    (X : ∀ ω : Ω, Set (PrimeEndSpace openUnitParallelogram (Γ ω)))
    (admissibleRegions : Ω → Set (Set ℂ))
    (fd : ∀ ω : Ω, Set ℂ →
      PrimeEndSpace openUnitParallelogram (Γ ω) →
      PrimeEndSpace openUnitParallelogram (Γ ω) → ℝ) :
    IsStrictCLE6MetricSystem P X admissibleRegions fd =
      (IsCLE6PseudometricSystem P X admissibleRegions fd ∧
        ∀ᵐ ω ∂P, ∀ V ∈ admissibleRegions ω,
          ∀ x ∈ gasketSlice (X ω) V, ∀ y ∈ gasketSlice (X ω) V, x ≠ y → 0 < fd ω V x y) := by
  rfl

/-- Positive scalar multiplication `c > 0` preserves strict $\mathrm{CLE}_6$ metric systems. -/
theorem IsStrictCLE6MetricSystem.const_mul {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Γ : Ω → Set PlanarLoop}
    {X : ∀ ω : Ω, Set (PrimeEndSpace openUnitParallelogram (Γ ω))}
    {admissibleRegions : Ω → Set (Set ℂ)}
    {fd : ∀ ω : Ω, Set ℂ →
      PrimeEndSpace openUnitParallelogram (Γ ω) →
      PrimeEndSpace openUnitParallelogram (Γ ω) → ℝ}
    (h : IsStrictCLE6MetricSystem P X admissibleRegions fd) {c : ℝ} (hc : 0 < c) :
    IsStrictCLE6MetricSystem P X admissibleRegions (fun ω V x y ↦ c * fd ω V x y) :=
  ⟨h.1.const_mul hc.le, h.2.mono fun _ hω V hV x hx y hy hxy ↦ mul_pos hc (hω V hV x hx y hy hxy)⟩

/-- Zero-or-strict dichotomy upgrade: any $\mathrm{CLE}_6$ pseudometric system satisfying the
almost-sure zero-or-strict dichotomy that is non-zero with positive `P`-outer measure is a strict
$\mathrm{CLE}_6$ metric system. -/
theorem isStrictCLE6MetricSystem_of_zero_or_pos {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Γ : Ω → Set PlanarLoop}
    {X : ∀ ω : Ω, Set (PrimeEndSpace openUnitParallelogram (Γ ω))}
    {admissibleRegions : Ω → Set (Set ℂ)}
    {fd : ∀ ω : Ω, Set ℂ →
      PrimeEndSpace openUnitParallelogram (Γ ω) →
      PrimeEndSpace openUnitParallelogram (Γ ω) → ℝ}
    (hfd : IsCLE6PseudometricSystem P X admissibleRegions fd)
    (hdichot :
      (∀ᵐ ω ∂P, ∀ V ∈ admissibleRegions ω,
        ∀ x ∈ gasketSlice (X ω) V, ∀ y ∈ gasketSlice (X ω) V, fd ω V x y = 0) ∨
      (∀ᵐ ω ∂P, ∀ V ∈ admissibleRegions ω,
        ∀ x ∈ gasketSlice (X ω) V, ∀ y ∈ gasketSlice (X ω) V, x ≠ y → 0 < fd ω V x y))
    (hnonzero : P {ω | ∃ V ∈ admissibleRegions ω,
      ∃ x ∈ gasketSlice (X ω) V, ∃ y ∈ gasketSlice (X ω) V, fd ω V x y ≠ 0} ≠ 0) :
    IsStrictCLE6MetricSystem P X admissibleRegions fd := by
  refine ⟨hfd, ?_⟩
  rcases hdichot with hzero | hpos
  · exfalso
    have hnull := ae_iff.mp hzero
    refine hnonzero (measure_mono_null ?_ hnull)
    intro ω ⟨V, hV, x, hx, y, hy, hne⟩ hAll
    exact hne (hAll V hV x hx y hy)
  · exact hpos

/-- On a strict $\mathrm{CLE}_6$ metric system, regional distance vanishes if and only if the
gasket points coincide, almost surely across all `V ∈ ℭ`. -/
theorem IsStrictCLE6MetricSystem.dist_eq_zero_iff_ae {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {Γ : Ω → Set PlanarLoop}
    {X : ∀ ω : Ω, Set (PrimeEndSpace openUnitParallelogram (Γ ω))}
    {admissibleRegions : Ω → Set (Set ℂ)}
    {fd : ∀ ω : Ω, Set ℂ →
      PrimeEndSpace openUnitParallelogram (Γ ω) →
      PrimeEndSpace openUnitParallelogram (Γ ω) → ℝ}
    (h : IsStrictCLE6MetricSystem P X admissibleRegions fd) :
    ∀ᵐ ω ∂P, ∀ V ∈ admissibleRegions ω,
      ∀ x ∈ gasketSlice (X ω) V, ∀ y ∈ gasketSlice (X ω) V, fd ω V x y = 0 ↔ x = y := by
  filter_upwards [h.1, h.2] with ω hpseudo hpos V hV x hx y hy
  refine ⟨fun h0 ↦ by_contra fun hne ↦ (hpos V hV x hx y hy hne).ne' h0, ?_⟩
  rintro rfl
  exact (hpseudo V hV).1 x hx

/-- Deterministic scalar uniqueness on the full-domain gasket slice: if `d₀` is a strict
$\mathrm{CLE}_6$ metric system whose full-domain gasket slice is nontrivial with positive
`P`-outer measure, any family `fd` agreeing almost surely with both `c₁ * d₀` and `c₂ * d₀` on
the full-domain slice forces `c₁ = c₂`. -/
theorem IsStrictCLE6MetricSystem.scalar_unique {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Γ : Ω → Set PlanarLoop}
    {X : ∀ ω : Ω, Set (PrimeEndSpace openUnitParallelogram (Γ ω))}
    {fullDomain : Ω → Set ℂ}
    {admissibleRegions : Ω → Set (Set ℂ)}
    {d₀ fd : ∀ ω : Ω, Set ℂ →
      PrimeEndSpace openUnitParallelogram (Γ ω) →
      PrimeEndSpace openUnitParallelogram (Γ ω) → ℝ}
    (hd₀ : IsStrictCLE6MetricSystem P X admissibleRegions d₀)
    (hfull : ∀ᵐ ω ∂P, fullDomain ω ∈ admissibleRegions ω)
    (hnt : P {ω | (gasketSlice (X ω) (fullDomain ω)).Nontrivial} ≠ 0)
    {c₁ c₂ : ℝ}
    (hc₁ : ∀ᵐ ω ∂P, ∀ x ∈ gasketSlice (X ω) (fullDomain ω),
      ∀ y ∈ gasketSlice (X ω) (fullDomain ω),
        fd ω (fullDomain ω) x y = c₁ * d₀ ω (fullDomain ω) x y)
    (hc₂ : ∀ᵐ ω ∂P, ∀ x ∈ gasketSlice (X ω) (fullDomain ω),
      ∀ y ∈ gasketSlice (X ω) (fullDomain ω),
        fd ω (fullDomain ω) x y = c₂ * d₀ ω (fullDomain ω) x y) :
    c₁ = c₂ := by
  by_contra hne
  have hnull := ae_iff.mp (hd₀.2.and (hfull.and (hc₁.and hc₂)))
  refine hnt (measure_mono_null ?_ hnull)
  intro ω ⟨x, hx, y, hy, hxy⟩ ⟨hpos, hmem, h1, h2⟩
  have hd : 0 < d₀ ω (fullDomain ω) x y := hpos (fullDomain ω) hmem x hx y hy hxy
  have heq : c₁ * d₀ ω (fullDomain ω) x y = c₂ * d₀ ω (fullDomain ω) x y :=
    (h1 x hx y hy).symm.trans (h2 x hx y hy)
  exact hne (mul_right_cancel₀ hd.ne' heq)

/-- Count `Y_k^{(m)}(B)` of level-`k` dyadic boxes `Q ⊆ B` whose double `2Q` meets `π(𝒳^{(m)})`. -/
def gasketDyadicBoxCount (G : Set PlanarLoop) (m k : ℕ) (B : Set ℂ) : ℕ :=
  (@Finset.filter (ℕ × ℕ)
    (fun p ↦ dyadicParallelogramBox k p.1 p.2 ⊆ B ∧
      (doubledDyadicParallelogramBox k p.1 p.2 ∩
        (primeEndProj openUnitParallelogram G ''
          nthGasketCluster openUnitParallelogram G m)).Nonempty)
    (Classical.decPred _)
    (Finset.range (2 ^ k) ×ˢ Finset.range (2 ^ k))).card

/-- Definitional formula for `gasketDyadicBoxCount`. -/
lemma gasketDyadicBoxCount_def (G : Set PlanarLoop) (m k : ℕ) (B : Set ℂ) :
    gasketDyadicBoxCount G m k B =
      (@Finset.filter (ℕ × ℕ)
        (fun p ↦ dyadicParallelogramBox k p.1 p.2 ⊆ B ∧
          (doubledDyadicParallelogramBox k p.1 p.2 ∩
            (primeEndProj openUnitParallelogram G ''
              nthGasketCluster openUnitParallelogram G m)).Nonempty)
        (Classical.decPred _)
        (Finset.range (2 ^ k) ×ˢ Finset.range (2 ^ k))).card := by rfl

/-- Every dyadic parallelogram box `dyadicParallelogramBox k i j` is nonempty. -/
lemma dyadicParallelogramBox_nonempty (k i j : ℕ) : (dyadicParallelogramBox k i j).Nonempty := by
  have h2 : (0 : ℝ) < (2 : ℝ) ^ (-(k : ℤ)) := by positivity
  refine ⟨acuteComplexCoord ((i : ℝ) * (2 : ℝ) ^ (-(k : ℤ)), (j : ℝ) * (2 : ℝ) ^ (-(k : ℤ))),
    ((i : ℝ) * (2 : ℝ) ^ (-(k : ℤ)), (j : ℝ) * (2 : ℝ) ^ (-(k : ℤ))), ⟨⟨le_rfl, ?_⟩, ⟨le_rfl, ?_⟩⟩,
    rfl⟩ <;> linarith

/-- The dyadic gasket box count on the empty set vanishes. -/
@[simp]
lemma gasketDyadicBoxCount_empty (G : Set PlanarLoop) (m k : ℕ) :
    gasketDyadicBoxCount G m k ∅ = 0 := by
  rw [gasketDyadicBoxCount_def, Finset.card_eq_zero,
    @Finset.filter_eq_empty_iff _ _ (Classical.decPred _)]
  intro p _ hp
  obtain ⟨z, hz⟩ := dyadicParallelogramBox_nonempty k p.1 p.2
  exact hp.1 hz

/-- Monotonicity of `gasketDyadicBoxCount` in the target Borel set `B`. -/
lemma gasketDyadicBoxCount_mono (G : Set PlanarLoop) (m k : ℕ) {B₁ B₂ : Set ℂ} (hB : B₁ ⊆ B₂) :
    gasketDyadicBoxCount G m k B₁ ≤ gasketDyadicBoxCount G m k B₂ := by
  rw [gasketDyadicBoxCount_def, gasketDyadicBoxCount_def]
  refine Finset.card_le_card fun p hp ↦ ?_
  simp only [Finset.mem_filter] at hp ⊢
  exact ⟨hp.1, hp.2.1.trans hB, hp.2.2⟩

/-- Uniform `4^k` upper bound on the level-`k` dyadic gasket box count. -/
lemma gasketDyadicBoxCount_le_four_pow (G : Set PlanarLoop) (m k : ℕ) (B : Set ℂ) :
    gasketDyadicBoxCount G m k B ≤ 4 ^ k := by
  calc
    gasketDyadicBoxCount G m k B
      ≤ (Finset.range (2 ^ k) ×ˢ Finset.range (2 ^ k)).card :=
        @Finset.card_filter_le _ _ _ (Classical.decPred _)
    _ = 2 ^ k * 2 ^ k := by simp
    _ = 4 ^ k := by rw [← mul_pow]; norm_num

end PillarsAndHypotheses

end PaperLib.ProbabilityTheory
