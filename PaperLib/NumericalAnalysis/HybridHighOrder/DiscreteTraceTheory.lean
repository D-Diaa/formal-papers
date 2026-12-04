module

public import PaperLib.NumericalAnalysis.HybridHighOrder.GeometricMesh
import PaperLib.MeasureTheory.Integral.BoundedSetIntegral
import Mathlib.Algebra.GroupWithZero.Action.Pointwise.Set
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Discrete Trace Theory, Scaling Invariance, and Boundary Poincaré–Wirtinger

Discrete $H^1$-to-$H^{1/2}$ trace, bounded trace lifting, boundary face-annulus cardinality,
boundary centroid separation, homothetic scaling invariance, unconditional boundary
Poincaré–Wirtinger inequality, and a concrete 1-cell $k = 0$ unit-square realization on
`PolytopalGeomMesh` under standard Lean axioms.

## Main declarations

* `PaperLib.NumericalAnalysis.HybridHighOrder.PolytopalGeomMesh.faceAnnulusPair`,
  `PaperLib.NumericalAnalysis.HybridHighOrder.PolytopalGeomMesh.faceAnnulus`,
  `PaperLib.NumericalAnalysis.HybridHighOrder.PolytopalGeomMesh.mem_faceAnnulus_natFloor_succ`:
  boundary face-annulus slices around a boundary face at mesh scale `l`.
* `PaperLib.NumericalAnalysis.HybridHighOrder.HasBoundaryCentroidSeparation`,
  `PaperLib.NumericalAnalysis.HybridHighOrder.HasBoundaryCentroidSeparation.scale`:
  boundary centroid-separation predicate and its homothetic scaling invariance.
* `PaperLib.NumericalAnalysis.HybridHighOrder.DiscreteTraceTheoryHypothesis`: explicit hypothesis
  predicate packaging the discrete trace, lifting, boundary face-annulus cardinality, and
  scale-invariant boundary Poincaré–Wirtinger estimates.
* `PaperLib.NumericalAnalysis.HybridHighOrder.DiscreteTraceTheoryHypothesis.scale`: homothetic
  scaling invariance for `2 ≤ d`.
* `PaperLib.NumericalAnalysis.HybridHighOrder.boundary_poincare_wirtinger_le`: unconditional
  boundary Poincaré–Wirtinger inequality with explicit constant `2` for `1 ≤ d`.
* `PaperLib.NumericalAnalysis.HybridHighOrder.unitSquareSingleCellGeomMesh`,
  `PaperLib.NumericalAnalysis.HybridHighOrder.isQuasiUniformRegularMesh_unitSquareSingleCell`,
  `PaperLib.NumericalAnalysis.HybridHighOrder.hasBoundaryCentroidSeparation_unitSquareSingleCell`,
  `PaperLib.NumericalAnalysis.HybridHighOrder.hasLocalPolyPoincareTrace_unitSquareSingleCell`,
  `PaperLib.NumericalAnalysis.HybridHighOrder.discreteTraceTheoryHypothesis_unitSquareSingleCell_k0`
  and
  `PaperLib.NumericalAnalysis.HybridHighOrder.discreteTraceTheoryHypothesis_scaled_unitSquare_k0`:
  concrete 2D single-cell `k = 0` unit-square witness and its homothetic family.

## Formalization notes

None.
-/

public section
noncomputable section

open HybridHighOrder MeasureTheory Metric PaperLib.MeasureTheory Set
open scoped ENNReal Gradient Pointwise

namespace PaperLib.NumericalAnalysis.HybridHighOrder

universe u v

/-! ### 1. Boundary Face Annuli and Boundary Centroid Separation -/

namespace PolytopalGeomMesh

section Annulus

variable {d : ℕ} {Cell : Type u} {Face : Type v} [Fintype Cell] [Nonempty Cell]
  [Fintype Face] [DecidableEq Face]

/-- Boundary face annulus of distinct boundary face pairs at scale `l`. -/
def faceAnnulusPair (G : PolytopalGeomMesh d Cell Face) (l : ℕ) : Finset (Face × Face) :=
  (G.boundaryFaces ×ˢ G.boundaryFaces).filter fun p ↦ p.1 ≠ p.2 ∧
    ((l : ℝ) - 1) * G.meshSize ≤ G.centroidDist p.1 p.2 ∧
    G.centroidDist p.1 p.2 < (l : ℝ) * G.meshSize

/-- Definitional unfolding of `PolytopalGeomMesh.faceAnnulusPair`. -/
theorem faceAnnulusPair_def (G : PolytopalGeomMesh d Cell Face) (l : ℕ) :
    G.faceAnnulusPair l =
      (G.boundaryFaces ×ˢ G.boundaryFaces).filter fun p ↦ p.1 ≠ p.2 ∧
        ((l : ℝ) - 1) * G.meshSize ≤ G.centroidDist p.1 p.2 ∧
        G.centroidDist p.1 p.2 < (l : ℝ) * G.meshSize := by
  simp [faceAnnulusPair]

/-- Membership characterization for `PolytopalGeomMesh.faceAnnulusPair`. -/
@[grind =]
theorem mem_faceAnnulusPair_iff (G : PolytopalGeomMesh d Cell Face) {l : ℕ}
    {p : Face × Face} :
    p ∈ G.faceAnnulusPair l ↔ p.1 ∈ G.boundaryFaces ∧ p.2 ∈ G.boundaryFaces ∧ p.1 ≠ p.2 ∧
      ((l : ℝ) - 1) * G.meshSize ≤ G.centroidDist p.1 p.2 ∧
      G.centroidDist p.1 p.2 < (l : ℝ) * G.meshSize := by
  simp [faceAnnulusPair_def, and_assoc]

/-- Slice of boundary faces around a boundary face `f` at annulus index `l`. -/
def faceAnnulus (G : PolytopalGeomMesh d Cell Face) (l : ℕ) (f : Face) : Finset Face :=
  (G.boundaryFaces.erase f).filter fun f' ↦
    ((l : ℝ) - 1) * G.meshSize ≤ G.centroidDist f f' ∧ G.centroidDist f f' < (l : ℝ) * G.meshSize

/-- Definitional unfolding of `PolytopalGeomMesh.faceAnnulus`. -/
theorem faceAnnulus_def (G : PolytopalGeomMesh d Cell Face) (l : ℕ) (f : Face) :
    G.faceAnnulus l f = (G.boundaryFaces.erase f).filter fun f' ↦
      ((l : ℝ) - 1) * G.meshSize ≤ G.centroidDist f f' ∧
        G.centroidDist f f' < (l : ℝ) * G.meshSize := by
  simp [faceAnnulus]

/-- Membership characterization for `PolytopalGeomMesh.faceAnnulus`. -/
@[grind =]
theorem mem_faceAnnulus_iff (G : PolytopalGeomMesh d Cell Face) {l : ℕ}
    {f f' : Face} :
    f' ∈ G.faceAnnulus l f ↔ f' ∈ G.boundaryFaces ∧ f' ≠ f ∧
      ((l : ℝ) - 1) * G.meshSize ≤ G.centroidDist f f' ∧
      G.centroidDist f f' < (l : ℝ) * G.meshSize := by
  simp [faceAnnulus_def, and_left_comm, and_assoc]

/-- Every distinct boundary face `f'` lies in `G.faceAnnulus (⌊|x_f - x_{f'}|/h⌋ + 1) f`. -/
theorem mem_faceAnnulus_natFloor_succ (G : PolytopalGeomMesh d Cell Face) {f f' : Face}
    (hf' : f' ∈ G.boundaryFaces) (hne : f' ≠ f) :
    f' ∈ G.faceAnnulus (⌊G.centroidDist f f' / G.meshSize⌋₊ + 1) f := by
  have hh := G.meshSize_pos
  rw [mem_faceAnnulus_iff]
  refine ⟨hf', hne, ?_, by push_cast; exact (div_lt_iff₀ hh).mp (Nat.lt_floor_add_one _)⟩
  push_cast
  rw [add_sub_cancel_right]
  exact (mul_le_mul_of_nonneg_right (Nat.floor_le
    (div_nonneg (G.centroidDist_nonneg f f') hh.le)) hh.le).trans_eq (div_mul_cancel₀ _ hh.ne')

end Annulus

end PolytopalGeomMesh

/-- Boundary centroid separation predicate with constant `cGeom > 0`: distinct boundary faces
and interior-to-boundary face pairs have centroid distance at least `cGeom * G.meshSize`. -/
structure HasBoundaryCentroidSeparation {d : ℕ} {Cell : Type u} {Face : Type v}
    [Fintype Cell] [Nonempty Cell] [Fintype Face] [DecidableEq Face]
    (G : PolytopalGeomMesh d Cell Face) (cGeom : ℝ) : Prop where
  /-- Positivity of the centroid-separation constant $c_{\mathrm{geom}}$. -/
  cGeom_pos : 0 < cGeom
  /-- Centroid separation between distinct boundary faces: $c_{\mathrm{geom}} h \le |x_f - x_{f'}|$.
  -/
  bdry_centroidDist_ge : ∀ {f f' : Face}, f ∈ G.boundaryFaces → f' ∈ G.boundaryFaces →
    f ≠ f' → cGeom * G.meshSize ≤ G.centroidDist f f'
  /-- Centroid separation between interior and boundary faces:
  $c_{\mathrm{geom}} h \le |x_f - x_{f'}|$. -/
  int_bdry_centroidDist_ge : ∀ {f f' : Face}, f ∈ G.interiorFaces → f' ∈ G.boundaryFaces →
    cGeom * G.meshSize ≤ G.centroidDist f f'

/-- Homothetic scaling preserves `HasBoundaryCentroidSeparation` with the identical constant
`cGeom`. -/
theorem HasBoundaryCentroidSeparation.scale {d : ℕ} {Cell : Type u} {Face : Type v}
    [Fintype Cell] [Nonempty Cell] [Fintype Face] [DecidableEq Face]
    {G G' : PolytopalGeomMesh d Cell Face} {μ cGeom : ℝ}
    (hScale : IsScaledGeomMesh G G' μ) (hSep : HasBoundaryCentroidSeparation G cGeom) :
    HasBoundaryCentroidSeparation G' cGeom where
  cGeom_pos := hSep.cGeom_pos
  bdry_centroidDist_ge {f f'} hf hf' hne := by
    rw [hScale.boundaryFaces_eq] at hf hf'
    rw [hScale.meshSize_eq, hScale.centroidDist_eq f f', mul_left_comm]
    exact mul_le_mul_of_nonneg_left (hSep.bdry_centroidDist_ge hf hf' hne) hScale.pos.le
  int_bdry_centroidDist_ge {f f'} hf hf' := by
    rw [hScale.interiorFaces_eq] at hf
    rw [hScale.boundaryFaces_eq] at hf'
    rw [hScale.meshSize_eq, hScale.centroidDist_eq f f', mul_left_comm]
    exact mul_le_mul_of_nonneg_left (hSep.int_bdry_centroidDist_ge hf hf') hScale.pos.le

/-! ### 2. Discrete Trace Theory Hypothesis Predicate and Accessor API -/

section HypothesisAPI

/-- Discrete trace theory hypothesis predicate packaging four coupled estimates with constant
`cTrace > 0` on a geometric polytopal mesh `G` of polynomial degree `k`:
1. discrete $H^1$-to-$H^{1/2}$ trace inequality,
2. bounded linear $H^{1/2}$-to-$H^1$ trace lifting operator,
3. boundary face-annulus cardinality bound in $l^{d-2}$, and
4. scale-invariant boundary Poincaré–Wirtinger inequality on boundary subsets `Fsub` of
   positive measure.

Following Badia, Droniou, and Tushar (2024), passed explicitly as a `Prop` binder. -/
def DiscreteTraceTheoryHypothesis {d : ℕ} {Cell : Type u} {Face : Type v}
    [Fintype Cell] [Nonempty Cell] [Fintype Face] [DecidableEq Face]
    (G : PolytopalGeomMesh d Cell Face) (k : ℕ) (cTrace : ℝ) : Prop :=
  0 < cTrace ∧
    (∀ v : HybridSpace Cell Face d k,
      discreteHhalfSeminorm G (boundaryTrace G.toPolytopalMesh v) ≤
        cTrace * discreteH1Seminorm G v) ∧
    (∃ L : BoundarySkeletonSpace G.toPolytopalMesh d k →ₗ[ℝ] HybridSpace Cell Face d k,
      (∀ w, discreteH1Seminorm G (L w) ≤ cTrace * discreteHhalfSeminorm G w) ∧
      (∀ w, boundaryTrace G.toPolytopalMesh (L w) = w)) ∧
    (∀ (l : ℕ) (f : Face), 1 ≤ l → f ∈ G.boundaryFaces →
      ((G.faceAnnulus l f).card : ℝ) ≤ cTrace * (l : ℝ) ^ (d - 2)) ∧
    (∀ (Fsub : Finset {f : Face // f ∈ G.boundaryFaces})
      (v : HybridSpace Cell Face d k),
      let gammaArea : ℝ := ∑ f ∈ Fsub, G.faceArea f.1
      0 < gammaArea →
      (∑ f ∈ Fsub, ∫ x in G.faceSet f.1, evalPoly (v.2 f.1) x
        ∂Measure.hausdorffMeasure (d - 1)) = 0 →
      (∑ f : {f : Face // f ∈ G.boundaryFaces},
        ∫ x in G.faceSet f.1, (evalPoly (v.2 f.1) x) ^ 2
          ∂Measure.hausdorffMeasure (d - 1)) ≤
        cTrace * G.diamBoundary * (1 + G.diamBoundary ^ (d - 1) / gammaArea) *
          discreteHhalfSeminormSq G (boundaryTrace G.toPolytopalMesh v))

/-- Definitional unfolding of `DiscreteTraceTheoryHypothesis`. -/
theorem discreteTraceTheoryHypothesis_def {d : ℕ} {Cell : Type u} {Face : Type v}
    [Fintype Cell] [Nonempty Cell] [Fintype Face] [DecidableEq Face]
    (G : PolytopalGeomMesh d Cell Face) (k : ℕ) (cTrace : ℝ) :
    DiscreteTraceTheoryHypothesis G k cTrace =
      (0 < cTrace ∧
        (∀ v : HybridSpace Cell Face d k,
          discreteHhalfSeminorm G (boundaryTrace G.toPolytopalMesh v) ≤
            cTrace * discreteH1Seminorm G v) ∧
        (∃ L : BoundarySkeletonSpace G.toPolytopalMesh d k →ₗ[ℝ] HybridSpace Cell Face d k,
          (∀ w, discreteH1Seminorm G (L w) ≤ cTrace * discreteHhalfSeminorm G w) ∧
          (∀ w, boundaryTrace G.toPolytopalMesh (L w) = w)) ∧
        (∀ (l : ℕ) (f : Face), 1 ≤ l → f ∈ G.boundaryFaces →
          ((G.faceAnnulus l f).card : ℝ) ≤ cTrace * (l : ℝ) ^ (d - 2)) ∧
        (∀ (Fsub : Finset {f : Face // f ∈ G.boundaryFaces})
          (v : HybridSpace Cell Face d k),
          let gammaArea : ℝ := ∑ f ∈ Fsub, G.faceArea f.1
          0 < gammaArea →
          (∑ f ∈ Fsub, ∫ x in G.faceSet f.1, evalPoly (v.2 f.1) x
            ∂Measure.hausdorffMeasure (d - 1)) = 0 →
          (∑ f : {f : Face // f ∈ G.boundaryFaces},
            ∫ x in G.faceSet f.1, (evalPoly (v.2 f.1) x) ^ 2
              ∂Measure.hausdorffMeasure (d - 1)) ≤
            cTrace * G.diamBoundary * (1 + G.diamBoundary ^ (d - 1) / gammaArea) *
              discreteHhalfSeminormSq G (boundaryTrace G.toPolytopalMesh v))) := by
  simp [DiscreteTraceTheoryHypothesis]

@[grind =]
theorem discreteTraceTheoryHypothesis_iff {d : ℕ} {Cell : Type u} {Face : Type v}
    [Fintype Cell] [Nonempty Cell] [Fintype Face] [DecidableEq Face]
    (G : PolytopalGeomMesh d Cell Face) (k : ℕ) (cTrace : ℝ) :
    DiscreteTraceTheoryHypothesis G k cTrace ↔
      0 < cTrace ∧
        (∀ v : HybridSpace Cell Face d k,
          discreteHhalfSeminorm G (boundaryTrace G.toPolytopalMesh v) ≤
            cTrace * discreteH1Seminorm G v) ∧
        (∃ L : BoundarySkeletonSpace G.toPolytopalMesh d k →ₗ[ℝ] HybridSpace Cell Face d k,
          (∀ w, discreteH1Seminorm G (L w) ≤ cTrace * discreteHhalfSeminorm G w) ∧
          (∀ w, boundaryTrace G.toPolytopalMesh (L w) = w)) ∧
        (∀ (l : ℕ) (f : Face), 1 ≤ l → f ∈ G.boundaryFaces →
          ((G.faceAnnulus l f).card : ℝ) ≤ cTrace * (l : ℝ) ^ (d - 2)) ∧
        (∀ (Fsub : Finset {f : Face // f ∈ G.boundaryFaces})
          (v : HybridSpace Cell Face d k),
          0 < (∑ f ∈ Fsub, G.faceArea f.1) →
          (∑ f ∈ Fsub, ∫ x in G.faceSet f.1, evalPoly (v.2 f.1) x
            ∂Measure.hausdorffMeasure (d - 1)) = 0 →
          (∑ f : {f : Face // f ∈ G.boundaryFaces},
            ∫ x in G.faceSet f.1, (evalPoly (v.2 f.1) x) ^ 2
              ∂Measure.hausdorffMeasure (d - 1)) ≤
            cTrace * G.diamBoundary *
              (1 + G.diamBoundary ^ (d - 1) / (∑ f ∈ Fsub, G.faceArea f.1)) *
              discreteHhalfSeminormSq G (boundaryTrace G.toPolytopalMesh v)) := by
  rfl

namespace DiscreteTraceTheoryHypothesis

variable {d : ℕ} {Cell : Type u} {Face : Type v}
  [Fintype Cell] [Nonempty Cell] [Fintype Face] [DecidableEq Face]
  {G : PolytopalGeomMesh d Cell Face} {k : ℕ} {cTrace : ℝ}

/-- Positivity of the trace-theory constant `cTrace`. -/
theorem pos (h : DiscreteTraceTheoryHypothesis G k cTrace) : 0 < cTrace :=
  h.1

/-- Discrete $H^1$-to-$H^{1/2}$ trace inequality extracted from
`DiscreteTraceTheoryHypothesis`. -/
theorem trace_le (h : DiscreteTraceTheoryHypothesis G k cTrace)
    (v : HybridSpace Cell Face d k) :
    discreteHhalfSeminorm G (boundaryTrace G.toPolytopalMesh v) ≤
      cTrace * discreteH1Seminorm G v :=
  h.2.1 v

/-- Bounded linear $H^{1/2}$-to-$H^1$ right-inverse lifting operator extracted from
`DiscreteTraceTheoryHypothesis`. -/
theorem exists_lifting (h : DiscreteTraceTheoryHypothesis G k cTrace) :
    ∃ L : BoundarySkeletonSpace G.toPolytopalMesh d k →ₗ[ℝ] HybridSpace Cell Face d k,
      (∀ w, discreteH1Seminorm G (L w) ≤ cTrace * discreteHhalfSeminorm G w) ∧
      (∀ w, boundaryTrace G.toPolytopalMesh (L w) = w) :=
  h.2.2.1

/-- Boundary face-annulus cardinality bound extracted from `DiscreteTraceTheoryHypothesis`. -/
theorem card_faceAnnulus_le (h : DiscreteTraceTheoryHypothesis G k cTrace)
    {l : ℕ} {f : Face} (hl : 1 ≤ l) (hf : f ∈ G.boundaryFaces) :
    ((G.faceAnnulus l f).card : ℝ) ≤ cTrace * (l : ℝ) ^ (d - 2) :=
  h.2.2.2.1 l f hl hf

/-- Scale-invariant boundary Poincaré–Wirtinger bound extracted from
`DiscreteTraceTheoryHypothesis`. -/
theorem boundary_poincare_wirtinger_le_of_hyp
    (h : DiscreteTraceTheoryHypothesis G k cTrace)
    (Fsub : Finset {f : Face // f ∈ G.boundaryFaces})
    (v : HybridSpace Cell Face d k)
    (hArea : 0 < ∑ f ∈ Fsub, G.faceArea f.1)
    (hMean : (∑ f ∈ Fsub, ∫ x in G.faceSet f.1, evalPoly (v.2 f.1) x
      ∂Measure.hausdorffMeasure (d - 1)) = 0) :
    (∑ f : {f : Face // f ∈ G.boundaryFaces},
      ∫ x in G.faceSet f.1, (evalPoly (v.2 f.1) x) ^ 2
        ∂Measure.hausdorffMeasure (d - 1)) ≤
      cTrace * G.diamBoundary *
        (1 + G.diamBoundary ^ (d - 1) / (∑ f ∈ Fsub, G.faceArea f.1)) *
        discreteHhalfSeminormSq G (boundaryTrace G.toPolytopalMesh v) :=
  h.2.2.2.2 Fsub v hArea hMean

end DiscreteTraceTheoryHypothesis

end HypothesisAPI

/-! ### 3. Homothetic Scaling Inversion and Scaling Invariance -/

section ScalingInvariance

private lemma scalePoly_comp {d k : ℕ} (a b : ℝ) (p : polySpace d k) :
    scalePoly a (scalePoly b p) = scalePoly (a * b) p := by
  apply Subtype.ext
  rw [scalePoly_def, scalePoly_def, scalePoly_def]
  induction p.1 using MvPolynomial.induction_on with
  | C c => simp
  | add f g hf hg => simp only [map_add, hf, hg]
  | mul_X q i ih =>
    simp only [map_mul, MvPolynomial.aeval_X, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq,
      ih]
    have hC : MvPolynomial.C (R := ℝ) (σ := Fin d) a⁻¹ * MvPolynomial.C b⁻¹ =
        MvPolynomial.C (a * b)⁻¹ := by
      rw [← MvPolynomial.C_mul, ← mul_inv]
    calc _ * (MvPolynomial.C b⁻¹ * (MvPolynomial.C a⁻¹ * MvPolynomial.X i))
        = _ * ((MvPolynomial.C a⁻¹ * MvPolynomial.C b⁻¹) * MvPolynomial.X i) := by ring
      _ = _ := by rw [hC]

private lemma scalePoly_one {d k : ℕ} (p : polySpace d k) : scalePoly 1 p = p := by
  apply Subtype.ext
  rw [scalePoly_def]
  induction p.1 using MvPolynomial.induction_on' with
  | add f g hf hg => simp only [map_add, hf, hg]
  | monomial n c => simp [MvPolynomial.monomial_eq]

/-- Right-inversion of polynomial pullback: `scalePoly μ (scalePoly μ⁻¹ p) = p` for `μ ≠ 0`. -/
theorem scalePoly_mul_inv {d k : ℕ} {μ : ℝ} (hμ : μ ≠ 0) (p : polySpace d k) :
    scalePoly μ (scalePoly μ⁻¹ p) = p := by
  rw [scalePoly_comp, mul_inv_cancel₀ hμ, scalePoly_one]

/-- Left-inversion of polynomial pullback: `scalePoly μ⁻¹ (scalePoly μ p) = p` for `μ ≠ 0`. -/
theorem scalePoly_inv_mul {d k : ℕ} {μ : ℝ} (hμ : μ ≠ 0) (p : polySpace d k) :
    scalePoly μ⁻¹ (scalePoly μ p) = p := by
  rw [scalePoly_comp, inv_mul_cancel₀ hμ, scalePoly_one]

/-- Symmetry of homothetic mesh scaling: if `G' = μ • G` (`μ > 0`), then `G = μ⁻¹ • G'`. -/
theorem IsScaledGeomMesh.symm {d : ℕ} {Cell : Type u} {Face : Type v}
    {G G' : PolytopalGeomMesh d Cell Face} {μ : ℝ} (h : IsScaledGeomMesh G G' μ) :
    IsScaledGeomMesh G' G μ⁻¹ where
  pos := inv_pos.mpr h.pos
  domain_eq := by rw [h.domain_eq, inv_smul_smul₀ h.pos.ne']
  boundary_eq := by rw [h.boundary_eq, inv_smul_smul₀ h.pos.ne']
  interiorFaces_eq := h.interiorFaces_eq.symm
  cellFaces_eq := h.cellFaces_eq.symm
  cellSet_eq t := by rw [h.cellSet_eq t, inv_smul_smul₀ h.pos.ne']
  faceSet_eq f := by rw [h.faceSet_eq f, inv_smul_smul₀ h.pos.ne']
  cellCentroid_eq t := by rw [h.cellCentroid_eq t, inv_smul_smul₀ h.pos.ne']
  faceCentroid_eq f := by rw [h.faceCentroid_eq f, inv_smul_smul₀ h.pos.ne']
  cellDiam_eq t := by rw [h.cellDiam_eq t, inv_mul_cancel_left₀ h.pos.ne']
  faceDiam_eq f := by rw [h.faceDiam_eq f, inv_mul_cancel_left₀ h.pos.ne']
  diamDomain_eq := by rw [h.diamDomain_eq, inv_mul_cancel_left₀ h.pos.ne']
  diamBoundary_eq := by rw [h.diamBoundary_eq, inv_mul_cancel_left₀ h.pos.ne']

private lemma hausdorffMeasure_face_smul_pos' {d : ℕ} (hd1 : 1 ≤ d) {μ : ℝ} (hμ : 0 < μ)
    (s : Set (EuclideanSpace ℝ (Fin d))) :
    Measure.hausdorffMeasure ((d : ℝ) - 1) (μ • s) =
      ENNReal.ofReal (μ ^ (d - 1)) * Measure.hausdorffMeasure ((d : ℝ) - 1) s := by
  rw [show ((d : ℝ) - 1) = ((d - 1 : ℕ) : ℝ) by rw [Nat.cast_sub hd1, Nat.cast_one],
    Measure.hausdorffMeasure_smul₀ (Nat.cast_nonneg _) hμ.ne' s, ENNReal.smul_def, smul_eq_mul,
    Real.nnNorm_of_nonneg hμ.le, NNReal.rpow_natCast,
    ENNReal.ofReal_eq_coe_nnreal (pow_nonneg hμ.le _)]
  congr 2

private lemma setIntegral_hausdorff_face_smul_pos' {d : ℕ} (hd1 : 1 ≤ d) {μ : ℝ} (hμ : 0 < μ)
    (s : Set (EuclideanSpace ℝ (Fin d))) (g : EuclideanSpace ℝ (Fin d) → ℝ) :
    (∫ x in μ • s, g x ∂Measure.hausdorffMeasure ((d : ℝ) - 1)) =
      μ ^ (d - 1) * ∫ x in s, g (μ • x) ∂Measure.hausdorffMeasure ((d : ℝ) - 1) := by
  let ν := Measure.hausdorffMeasure ((d : ℝ) - 1) (X := EuclideanSpace ℝ (Fin d))
  let f : EuclideanSpace ℝ (Fin d) ≃ᵐ EuclideanSpace ℝ (Fin d) :=
    (Homeomorph.smulOfNeZero μ hμ.ne').toMeasurableEquiv
  have hmp : MeasurePreserving f (ENNReal.ofReal (μ ^ (d - 1)) • ν) ν := by
    refine ⟨f.measurable, Measure.ext fun A hA ↦ ?_⟩
    have hpre : f ⁻¹' A = μ⁻¹ • A := by
      ext x; simp [f, Set.mem_smul_set_iff_inv_smul_mem₀ (inv_ne_zero hμ.ne')]
    have hc1 : ENNReal.ofReal (μ ^ (d - 1)) * ENNReal.ofReal (μ ^ (d - 1))⁻¹ = 1 := by
      rw [← ENNReal.ofReal_mul (pow_nonneg hμ.le _), mul_inv_cancel₀ (pow_pos hμ _).ne',
        ENNReal.ofReal_one]
    rw [Measure.map_apply f.measurable hA, smul_apply, smul_eq_mul, hpre,
      hausdorffMeasure_face_smul_pos' hd1 (inv_pos.mpr hμ), inv_pow, ← mul_assoc, hc1, one_mul]
  have hres := hmp.setIntegral_preimage_emb f.measurableEmbedding g (μ • s)
  have hpreS : f ⁻¹' (μ • s) = s := by ext x; exact Set.smul_mem_smul_set_iff₀ hμ.ne' s x
  rw [hpreS, Measure.restrict_smul, integral_smul_measure] at hres
  rw [← hres, ENNReal.toReal_ofReal (pow_nonneg hμ.le _), smul_eq_mul]
  rfl

private lemma discreteH1Seminorm_scale {d k : ℕ} (hd2 : 2 ≤ d) {Cell : Type u} {Face : Type v}
    [Fintype Cell] {G G' : PolytopalGeomMesh d Cell Face} {μ : ℝ}
    (hScale : IsScaledGeomMesh G G' μ) (v : HybridSpace Cell Face d k) :
    discreteH1Seminorm G' (scaleHybrid Cell Face d k μ v) =
      Real.sqrt (μ ^ (d - 2)) * discreteH1Seminorm G v := by
  rw [discreteH1Seminorm_def, discreteH1SeminormSq_scale hd2 hScale,
    Real.sqrt_mul (pow_nonneg hScale.pos.le _), discreteH1Seminorm_def]

private lemma discreteHhalfSeminorm_scale {d k : ℕ} (hd2 : 2 ≤ d) {Cell : Type u} {Face : Type v}
    [Fintype Face] [DecidableEq Face] {G G' : PolytopalGeomMesh d Cell Face} {μ : ℝ}
    (hScale : IsScaledGeomMesh G G' μ) (w : BoundarySkeletonSpace G.toPolytopalMesh d k) :
    discreteHhalfSeminorm G' (scaleBoundarySkeleton hScale.interiorFaces_eq d k μ w) =
      Real.sqrt (μ ^ (d - 2)) * discreteHhalfSeminorm G w := by
  rw [discreteHhalfSeminorm_def, discreteHhalfSeminormSq_scale hd2 hScale,
    Real.sqrt_mul (pow_nonneg hScale.pos.le _), discreteHhalfSeminorm_def]

private lemma faceAnnulus_scale {d : ℕ} {Cell : Type u} {Face : Type v}
    [Fintype Cell] [Nonempty Cell] [Fintype Face] [DecidableEq Face]
    {G G' : PolytopalGeomMesh d Cell Face} {μ : ℝ}
    (hScale : IsScaledGeomMesh G G' μ) (l : ℕ) (f : Face) :
    G'.faceAnnulus l f = G.faceAnnulus l f := by
  have hμ := hScale.pos
  ext f'
  simp only [PolytopalGeomMesh.mem_faceAnnulus_iff, hScale.boundaryFaces_eq, hScale.meshSize_eq,
    hScale.centroidDist_eq]
  constructor <;> rintro ⟨hf', hne, h1, h2⟩ <;> refine ⟨hf', hne, ?_, ?_⟩
  · nlinarith [show (((l : ℝ) - 1) * G.meshSize) * μ ≤ (G.centroidDist f f') * μ by linarith]
  · nlinarith [show (G.centroidDist f f') * μ < ((l : ℝ) * G.meshSize) * μ by linarith]
  · nlinarith [show (((l : ℝ) - 1) * G.meshSize) * μ ≤ (G.centroidDist f f') * μ by
      exact mul_le_mul_of_nonneg_right h1 hμ.le]
  · nlinarith [show (G.centroidDist f f') * μ < ((l : ℝ) * G.meshSize) * μ by
      exact mul_lt_mul_of_pos_right h2 hμ]

/-- Homothetic scaling invariance of `DiscreteTraceTheoryHypothesis` in dimension `d ≥ 2`:
if `G' = μ • G` (`μ > 0`) and `DiscreteTraceTheoryHypothesis G k cTrace` holds, then
`DiscreteTraceTheoryHypothesis G' k cTrace` holds with the identical constant `cTrace`. -/
theorem DiscreteTraceTheoryHypothesis.scale
    {d : ℕ} (hd2 : 2 ≤ d) {Cell : Type u} {Face : Type v}
    [Fintype Cell] [Nonempty Cell] [Fintype Face] [DecidableEq Face]
    {G G' : PolytopalGeomMesh d Cell Face} {μ cTrace : ℝ} {k : ℕ}
    (hScale : IsScaledGeomMesh G G' μ) (hHyp : DiscreteTraceTheoryHypothesis G k cTrace) :
    DiscreteTraceTheoryHypothesis G' k cTrace := by
  have hμ := hScale.pos
  have hμNe := hμ.ne'
  have hInv := hScale.symm
  have hd1 : 1 ≤ d := by omega
  rw [discreteTraceTheoryHypothesis_iff]
  refine ⟨hHyp.pos, ?_, ?_, ?_, ?_⟩
  · intro v'
    let v := scaleHybrid Cell Face d k μ⁻¹ v'
    have htr := hHyp.trace_le v
    rw [show v = scaleHybrid Cell Face d k μ⁻¹ v' from rfl,
      boundaryTrace_scaleHybrid hInv v', discreteHhalfSeminorm_scale hd2 hInv,
      discreteH1Seminorm_scale hd2 hInv] at htr
    have hsqrt : 0 < Real.sqrt ((μ⁻¹) ^ (d - 2)) :=
      Real.sqrt_pos.mpr (pow_pos (inv_pos.mpr hμ) _)
    rw [show cTrace * (Real.sqrt ((μ⁻¹) ^ (d - 2)) * discreteH1Seminorm G' v') =
      Real.sqrt ((μ⁻¹) ^ (d - 2)) * (cTrace * discreteH1Seminorm G' v') by ring] at htr
    exact le_of_mul_le_mul_left htr hsqrt
  · obtain ⟨L, hLnorm, hLtrace⟩ := hHyp.exists_lifting
    let L' : BoundarySkeletonSpace G'.toPolytopalMesh d k →ₗ[ℝ] HybridSpace Cell Face d k :=
      (scaleHybrid Cell Face d k μ).comp
        (L.comp (scaleBoundarySkeleton hInv.interiorFaces_eq d k μ⁻¹))
    refine ⟨L', ?_, ?_⟩
    · intro w'
      have h1 : discreteH1Seminorm G' (L' w') =
          Real.sqrt (μ ^ (d - 2)) *
            discreteH1Seminorm G (L (scaleBoundarySkeleton hInv.interiorFaces_eq d k μ⁻¹ w')) :=
        discreteH1Seminorm_scale hd2 hScale _
      have h2 : discreteH1Seminorm G
            (L (scaleBoundarySkeleton hInv.interiorFaces_eq d k μ⁻¹ w')) ≤
          cTrace * discreteHhalfSeminorm G
            (scaleBoundarySkeleton hInv.interiorFaces_eq d k μ⁻¹ w') :=
        hLnorm _
      have h3 : discreteHhalfSeminorm G
            (scaleBoundarySkeleton hInv.interiorFaces_eq d k μ⁻¹ w') =
          Real.sqrt ((μ⁻¹) ^ (d - 2)) * discreteHhalfSeminorm G' w' :=
        discreteHhalfSeminorm_scale hd2 hInv w'
      have hprod : Real.sqrt (μ ^ (d - 2)) * Real.sqrt ((μ⁻¹) ^ (d - 2)) = 1 := by
        rw [← Real.sqrt_mul (pow_nonneg hμ.le _), ← mul_pow, mul_inv_cancel₀ hμNe, one_pow,
          Real.sqrt_one]
      calc discreteH1Seminorm G' (L' w')
          ≤ Real.sqrt (μ ^ (d - 2)) *
              (cTrace * (Real.sqrt ((μ⁻¹) ^ (d - 2)) * discreteHhalfSeminorm G' w')) := by
            rw [h1, ← h3]; exact mul_le_mul_of_nonneg_left h2 (Real.sqrt_nonneg _)
        _ = (Real.sqrt (μ ^ (d - 2)) * Real.sqrt ((μ⁻¹) ^ (d - 2))) *
              (cTrace * discreteHhalfSeminorm G' w') := by ring
        _ = cTrace * discreteHhalfSeminorm G' w' := by rw [hprod, one_mul]
    · intro w'
      dsimp only [L', LinearMap.comp_apply]
      rw [boundaryTrace_scaleHybrid hScale, hLtrace]
      ext1 f
      simp only [scaleBoundarySkeleton_apply, scalePoly_mul_inv hμNe]
  · intro l f hl hf'
    rw [faceAnnulus_scale hScale]
    exact hHyp.card_faceAnnulus_le hl (hScale.boundaryFaces_eq ▸ hf')
  · intro Fsub' v' hArea' hMean'
    let e : {f : Face // f ∈ G.boundaryFaces} ≃ {f : Face // f ∈ G'.boundaryFaces} :=
      Equiv.subtypeEquivRight fun f ↦ by simp [hScale.boundaryFaces_eq]
    have heCoe : ∀ f, (e f).1 = f.1 := fun _ ↦ rfl
    have heSymmCoe : ∀ f, (e.symm f).1 = f.1 := fun _ ↦ rfl
    let Fsub : Finset {f : Face // f ∈ G.boundaryFaces} := Fsub'.map e.symm.toEmbedding
    let v : HybridSpace Cell Face d k := scaleHybrid Cell Face d k μ⁻¹ v'
    have hpowPos : 0 < μ ^ (d - 1) := pow_pos hμ (d - 1)
    have heval (f : Face) (x : EuclideanSpace ℝ (Fin d)) :
        evalPoly (v'.2 f) (μ • x) = evalPoly (v.2 f) x := by
      simp [v, evalPoly_scalePoly]
    have hInt1 (f : Face) :
        (∫ x in G'.faceSet f, evalPoly (v'.2 f) x ∂Measure.hausdorffMeasure (d - 1)) =
          μ ^ (d - 1) * ∫ x in G.faceSet f, evalPoly (v.2 f) x
            ∂Measure.hausdorffMeasure (d - 1) := by
      rw [hScale.faceSet_eq f, setIntegral_hausdorff_face_smul_pos' hd1 hμ]
      simp_rw [heval f]
    have hInt2 (f : Face) :
        (∫ x in G'.faceSet f, (evalPoly (v'.2 f) x) ^ 2 ∂Measure.hausdorffMeasure (d - 1)) =
          μ ^ (d - 1) * ∫ x in G.faceSet f, (evalPoly (v.2 f) x) ^ 2
            ∂Measure.hausdorffMeasure (d - 1) := by
      rw [hScale.faceSet_eq f, setIntegral_hausdorff_face_smul_pos' hd1 hμ]
      simp_rw [heval f]
    have hAreaEq : (∑ f ∈ Fsub', G'.faceArea f.1) =
        μ ^ (d - 1) * (∑ f ∈ Fsub, G.faceArea f.1) := by
      simp only [Fsub, Finset.sum_map, Equiv.coe_toEmbedding, heSymmCoe, Finset.mul_sum]
      refine Finset.sum_congr rfl fun f _ ↦ hScale.faceArea_eq f.1
    have hArea : 0 < ∑ f ∈ Fsub, G.faceArea f.1 := by
      rw [hAreaEq] at hArea'
      exact pos_of_mul_pos_right hArea' hpowPos.le
    have hMeanEq : (∑ f ∈ Fsub', ∫ x in G'.faceSet f.1, evalPoly (v'.2 f.1) x
          ∂Measure.hausdorffMeasure (d - 1)) =
        μ ^ (d - 1) * ∑ f ∈ Fsub, ∫ x in G.faceSet f.1, evalPoly (v.2 f.1) x
          ∂Measure.hausdorffMeasure (d - 1) := by
      simp only [Fsub, Finset.sum_map, Equiv.coe_toEmbedding, heSymmCoe, Finset.mul_sum]
      refine Finset.sum_congr rfl fun f _ ↦ hInt1 f.1
    have hMean : (∑ f ∈ Fsub, ∫ x in G.faceSet f.1, evalPoly (v.2 f.1) x
        ∂Measure.hausdorffMeasure (d - 1)) = 0 := by
      rw [hMeanEq, mul_eq_zero] at hMean'
      exact hMean'.resolve_left hpowPos.ne'
    have hPW := hHyp.boundary_poincare_wirtinger_le_of_hyp Fsub v hArea hMean
    have hLhsEq : (∑ f : {f : Face // f ∈ G'.boundaryFaces},
          ∫ x in G'.faceSet f.1, (evalPoly (v'.2 f.1) x) ^ 2 ∂Measure.hausdorffMeasure (d - 1)) =
        μ ^ (d - 1) * ∑ f : {f : Face // f ∈ G.boundaryFaces},
          ∫ x in G.faceSet f.1, (evalPoly (v.2 f.1) x) ^ 2 ∂Measure.hausdorffMeasure (d - 1) := by
      rw [Finset.mul_sum, ← Equiv.sum_comp e]
      refine Finset.sum_congr rfl fun f _ ↦ ?_
      rw [heCoe f, hInt2 f.1]
    have hDiamRatio : G'.diamBoundary ^ (d - 1) / (∑ f ∈ Fsub', G'.faceArea f.1) =
        G.diamBoundary ^ (d - 1) / (∑ f ∈ Fsub, G.faceArea f.1) := by
      rw [hScale.diamBoundary_eq, mul_pow, hAreaEq, mul_div_mul_left _ _ hpowPos.ne']
    have hSeminormInv : discreteHhalfSeminormSq G (boundaryTrace G.toPolytopalMesh v) =
        (μ⁻¹) ^ (d - 2) * discreteHhalfSeminormSq G' (boundaryTrace G'.toPolytopalMesh v') := by
      rw [show v = scaleHybrid Cell Face d k μ⁻¹ v' from rfl,
        boundaryTrace_scaleHybrid hInv v', discreteHhalfSeminormSq_scale hd2 hInv]
    have hPowStep : μ ^ (d - 1) * (μ⁻¹) ^ (d - 2) = μ := by
      rw [show d - 1 = (d - 2) + 1 by omega, pow_succ, mul_assoc, mul_comm μ _,
        ← mul_assoc, ← mul_pow, mul_inv_cancel₀ hμNe, one_pow, one_mul]
    calc (∑ f : {f : Face // f ∈ G'.boundaryFaces},
          ∫ x in G'.faceSet f.1, (evalPoly (v'.2 f.1) x) ^ 2 ∂Measure.hausdorffMeasure (d - 1))
        = μ ^ (d - 1) * ∑ f : {f : Face // f ∈ G.boundaryFaces},
            ∫ x in G.faceSet f.1, (evalPoly (v.2 f.1) x) ^ 2 ∂Measure.hausdorffMeasure (d - 1) :=
          hLhsEq
      _ ≤ μ ^ (d - 1) * (cTrace * G.diamBoundary *
            (1 + G.diamBoundary ^ (d - 1) / (∑ f ∈ Fsub, G.faceArea f.1)) *
            discreteHhalfSeminormSq G (boundaryTrace G.toPolytopalMesh v)) :=
          mul_le_mul_of_nonneg_left hPW hpowPos.le
      _ = cTrace * (μ ^ (d - 1) * (μ⁻¹) ^ (d - 2) * G.diamBoundary) *
            (1 + G.diamBoundary ^ (d - 1) / (∑ f ∈ Fsub, G.faceArea f.1)) *
            discreteHhalfSeminormSq G' (boundaryTrace G'.toPolytopalMesh v') := by
          rw [hSeminormInv]; ring
      _ = _ := by
          rw [hPowStep, ← hScale.diamBoundary_eq, hDiamRatio]

end ScalingInvariance

/-! ### 4. Unconditional Scale-Invariant Boundary Poincaré–Wirtinger Inequality -/

section BoundaryPoincareWirtinger

/-- Unconditional scale-invariant boundary Poincaré–Wirtinger inequality on any geometric
polytopal mesh `G` in dimension `d ≥ 1` with positive and `diamBoundary`-bounded distinct
boundary centroid distances and `faceDiam ≤ diamBoundary`: if a boundary skeleton function
`w` has zero integral on a boundary face subset `Fsub` of positive total area, then
$$\|w\|_{L^2(\partial\Omega)}^2 \le 2\,\mathrm{diam}(\partial\Omega)
  \left(1 + \frac{\mathrm{diam}(\partial\Omega)^{d-1}}{|\Gamma|_{d-1}}\right)
  |w|_{1/2,h}^2.$$ -/
theorem boundary_poincare_wirtinger_le {d k : ℕ} (hd1 : 1 ≤ d)
    {Cell : Type u} {Face : Type v} [Fintype Face] [DecidableEq Face]
    {G : PolytopalGeomMesh d Cell Face}
    (hCentPos : ∀ f ∈ G.boundaryFaces, ∀ f' ∈ G.boundaryFaces, f ≠ f' → 0 < G.centroidDist f f')
    (hCentLe : ∀ f ∈ G.boundaryFaces, ∀ f' ∈ G.boundaryFaces,
      G.centroidDist f f' ≤ G.diamBoundary)
    (hFaceDiam : ∀ f ∈ G.boundaryFaces, G.faceDiam f ≤ G.diamBoundary)
    (Fsub : Finset {f : Face // f ∈ G.boundaryFaces})
    (w : BoundarySkeletonSpace G.toPolytopalMesh d k)
    (hArea : 0 < ∑ f ∈ Fsub, G.faceArea f.1)
    (hMean : (∑ f ∈ Fsub, ∫ x in G.faceSet f.1, evalPoly (w f) x
      ∂Measure.hausdorffMeasure (d - 1)) = 0) :
    (∑ f : {f : Face // f ∈ G.boundaryFaces},
      ∫ x in G.faceSet f.1, (evalPoly (w f) x) ^ 2 ∂Measure.hausdorffMeasure (d - 1)) ≤
      2 * G.diamBoundary *
        (1 + G.diamBoundary ^ (d - 1) / (∑ f ∈ Fsub, G.faceArea f.1)) *
        discreteHhalfSeminormSq G w := by
  let μ := Measure.hausdorffMeasure (d - 1) (X := EuclideanSpace ℝ (Fin d))
  set gammaArea : ℝ := ∑ f ∈ Fsub, G.faceArea f.1
  set D := G.diamBoundary
  have hD : 0 < D := G.diamBoundary_pos
  have hRatioNonneg : 0 ≤ D ^ (d - 1) / gammaArea :=
    div_nonneg (pow_nonneg hD.le _) hArea.le
  let oscSum : ℝ := ∑ f : {f : Face // f ∈ G.boundaryFaces},
    (G.faceDiam f.1)⁻¹ * ∫ x in G.faceSet f.1, (evalPoly (w f) x - faceMean G f.1 (w f)) ^ 2 ∂μ
  let jumpSum : ℝ := ∑ f : {f : Face // f ∈ G.boundaryFaces}, ∑ f' ∈ Finset.univ.erase f,
    G.faceArea f.1 * G.faceArea f'.1 *
      ((faceMean G f.1 (w f) - faceMean G f'.1 (w f')) ^ 2 / G.centroidDist f.1 f'.1 ^ d)
  have hOscNonneg : 0 ≤ oscSum := Finset.sum_nonneg fun f _ ↦
    mul_nonneg (inv_nonneg.mpr (G.faceDiam_pos f.1).le) (integral_nonneg fun _ ↦ sq_nonneg _)
  have hJumpNonneg : 0 ≤ jumpSum := Finset.sum_nonneg fun f _ ↦ Finset.sum_nonneg fun f' _ ↦
    mul_nonneg (mul_nonneg (G.faceArea_pos' f.1).le (G.faceArea_pos' f'.1).le)
      (div_nonneg (sq_nonneg _) (pow_nonneg (G.centroidDist_nonneg f.1 f'.1) d))
  have hSplit : (∑ f : {f : Face // f ∈ G.boundaryFaces},
        ∫ x in G.faceSet f.1, (evalPoly (w f) x) ^ 2 ∂μ) ≤
      2 * (∑ f : {f : Face // f ∈ G.boundaryFaces},
        ∫ x in G.faceSet f.1, (evalPoly (w f) x - faceMean G f.1 (w f)) ^ 2 ∂μ) +
      2 * (∑ f : {f : Face // f ∈ G.boundaryFaces},
        G.faceArea f.1 * faceMean G f.1 (w f) ^ 2) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun f _ ↦ ?_
    have hint1 : IntegrableOn (fun x ↦ (evalPoly (w f) x - faceMean G f.1 (w f)) ^ 2)
        (G.faceSet f.1) μ :=
      integrableOn_of_continuous_isBounded (G.faceSet_measurable f.1) (G.faceSet_isBounded f.1)
        (G.faceArea_ne_top f.1)
        (((continuous_evalPoly (w f)).sub (continuous_const (y := faceMean G f.1 (w f)))).pow 2)
    have hint2 : IntegrableOn (fun _ : EuclideanSpace ℝ (Fin d) ↦ faceMean G f.1 (w f) ^ 2)
        (G.faceSet f.1) μ :=
      integrableOn_of_continuous_isBounded (G.faceSet_measurable f.1) (G.faceSet_isBounded f.1)
        (G.faceArea_ne_top f.1) continuous_const
    have hintw : IntegrableOn (fun x ↦ (evalPoly (w f) x) ^ 2) (G.faceSet f.1) μ :=
      integrableOn_of_continuous_isBounded (G.faceSet_measurable f.1) (G.faceSet_isBounded f.1)
        (G.faceArea_ne_top f.1) ((continuous_evalPoly (w f)).pow 2)
    have hpt : ∫ x in G.faceSet f.1, (evalPoly (w f) x) ^ 2 ∂μ ≤
        ∫ x in G.faceSet f.1,
          (2 * (evalPoly (w f) x - faceMean G f.1 (w f)) ^ 2 +
            2 * faceMean G f.1 (w f) ^ 2) ∂μ := by
      refine setIntegral_mono_on hintw ((hint1.const_mul 2).add (hint2.const_mul 2))
        (G.faceSet_measurable f.1) fun x _ ↦ ?_
      nlinarith [sq_nonneg (evalPoly (w f) x - 2 * faceMean G f.1 (w f))]
    refine hpt.trans_eq ?_
    rw [integral_add (hint1.const_mul 2) (hint2.const_mul 2), integral_const_mul,
      integral_const_mul, setIntegral_const, smul_eq_mul, ← G.faceArea_def]
  have hOscBound : (∑ f : {f : Face // f ∈ G.boundaryFaces},
        ∫ x in G.faceSet f.1, (evalPoly (w f) x - faceMean G f.1 (w f)) ^ 2 ∂μ) ≤
      D * (1 + D ^ (d - 1) / gammaArea) * oscSum := by
    have h1 : (∑ f : {f : Face // f ∈ G.boundaryFaces},
          ∫ x in G.faceSet f.1, (evalPoly (w f) x - faceMean G f.1 (w f)) ^ 2 ∂μ) ≤
        D * oscSum := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun f _ ↦ ?_
      have hfd := G.faceDiam_pos f.1
      have hI : 0 ≤ ∫ x in G.faceSet f.1, (evalPoly (w f) x - faceMean G f.1 (w f)) ^ 2 ∂μ :=
        integral_nonneg fun _ ↦ sq_nonneg _
      have hle : G.faceDiam f.1 ≤ D := hFaceDiam f.1 f.2
      calc (∫ x in G.faceSet f.1, (evalPoly (w f) x - faceMean G f.1 (w f)) ^ 2 ∂μ)
          = G.faceDiam f.1 * ((G.faceDiam f.1)⁻¹ *
              ∫ x in G.faceSet f.1, (evalPoly (w f) x - faceMean G f.1 (w f)) ^ 2 ∂μ) := by
            field_simp [hfd.ne']
        _ ≤ D * ((G.faceDiam f.1)⁻¹ *
              ∫ x in G.faceSet f.1, (evalPoly (w f) x - faceMean G f.1 (w f)) ^ 2 ∂μ) := by
            exact mul_le_mul_of_nonneg_right hle (mul_nonneg (inv_nonneg.mpr hfd.le) hI)
    calc (∑ f : {f : Face // f ∈ G.boundaryFaces},
          ∫ x in G.faceSet f.1, (evalPoly (w f) x - faceMean G f.1 (w f)) ^ 2 ∂μ)
        ≤ D * oscSum := h1
      _ = (D * 1) * oscSum := by rw [mul_one]
      _ ≤ D * (1 + D ^ (d - 1) / gammaArea) * oscSum := by gcongr; linarith
  have hMeanZero : (∑ g ∈ Fsub, G.faceArea g.1 * faceMean G g.1 (w g)) = 0 := by
    have hrw : ∀ g ∈ Fsub, G.faceArea g.1 * faceMean G g.1 (w g) =
        ∫ x in G.faceSet g.1, evalPoly (w g) x ∂μ := fun g _ ↦ by
      dsimp only [μ]
      rw [faceMean_def]
      field_simp [(G.faceArea_pos' g.1).ne']
    rw [Finset.sum_congr rfl hrw]
    exact hMean
  have hMeanBound : (∑ f : {f : Face // f ∈ G.boundaryFaces},
        G.faceArea f.1 * faceMean G f.1 (w f) ^ 2) ≤
      D * (1 + D ^ (d - 1) / gammaArea) * jumpSum := by
    have hPerFace : ∀ f : {f : Face // f ∈ G.boundaryFaces},
        G.faceArea f.1 * faceMean G f.1 (w f) ^ 2 ≤
          D * (D ^ (d - 1) / gammaArea) * ∑ g ∈ Finset.univ.erase f,
            G.faceArea f.1 * G.faceArea g.1 *
              ((faceMean G f.1 (w f) - faceMean G g.1 (w g)) ^ 2 /
                G.centroidDist f.1 g.1 ^ d) := fun f ↦ by
      have hid : gammaArea * faceMean G f.1 (w f) =
          ∑ g ∈ Fsub.erase f, G.faceArea g.1 * (faceMean G f.1 (w f) - faceMean G g.1 (w g)) := by
        have hsumAll : gammaArea * faceMean G f.1 (w f) =
            ∑ g ∈ Fsub, G.faceArea g.1 * (faceMean G f.1 (w f) - faceMean G g.1 (w g)) := by
          simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hMeanZero, sub_zero]
          rfl
        rw [hsumAll]
        by_cases hf : f ∈ Fsub
        · rw [← Finset.add_sum_erase Fsub _ hf, sub_self, mul_zero, zero_add]
        · rw [Finset.erase_eq_of_notMem hf]
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Fsub.erase f)
        (fun g ↦ Real.sqrt (G.faceArea g.1))
        (fun g ↦ Real.sqrt (G.faceArea g.1) * (faceMean G f.1 (w f) - faceMean G g.1 (w g)))
      have hL : (∑ g ∈ Fsub.erase f, Real.sqrt (G.faceArea g.1) *
            (Real.sqrt (G.faceArea g.1) * (faceMean G f.1 (w f) - faceMean G g.1 (w g)))) =
          gammaArea * faceMean G f.1 (w f) := by
        rw [hid]
        refine Finset.sum_congr rfl fun g _ ↦ ?_
        rw [← mul_assoc, Real.mul_self_sqrt (G.faceArea_pos' g.1).le]
      have hR1 : (∑ g ∈ Fsub.erase f, Real.sqrt (G.faceArea g.1) ^ 2) ≤ gammaArea := by
        calc (∑ g ∈ Fsub.erase f, Real.sqrt (G.faceArea g.1) ^ 2)
            = ∑ g ∈ Fsub.erase f, G.faceArea g.1 := Finset.sum_congr rfl fun g _ ↦
              Real.sq_sqrt (G.faceArea_pos' g.1).le
          _ ≤ ∑ g ∈ Fsub, G.faceArea g.1 := Finset.sum_le_sum_of_subset_of_nonneg
              (Finset.erase_subset f Fsub) fun g _ _ ↦ (G.faceArea_pos' g.1).le
      have hR2 : (∑ g ∈ Fsub.erase f,
            (Real.sqrt (G.faceArea g.1) * (faceMean G f.1 (w f) - faceMean G g.1 (w g))) ^ 2) =
          ∑ g ∈ Fsub.erase f,
            G.faceArea g.1 * (faceMean G f.1 (w f) - faceMean G g.1 (w g)) ^ 2 := by
        refine Finset.sum_congr rfl fun g _ ↦ ?_
        rw [mul_pow, Real.sq_sqrt (G.faceArea_pos' g.1).le]
      rw [hL, hR2] at hcs
      have hcs' : gammaArea ^ 2 * faceMean G f.1 (w f) ^ 2 ≤ gammaArea *
          ∑ g ∈ Fsub.erase f,
            G.faceArea g.1 * (faceMean G f.1 (w f) - faceMean G g.1 (w g)) ^ 2 := by
        rw [← mul_pow]
        refine hcs.trans (mul_le_mul_of_nonneg_right hR1 ?_)
        exact Finset.sum_nonneg fun g _ ↦ mul_nonneg (G.faceArea_pos' g.1).le (sq_nonneg _)
      have hMeanSq : G.faceArea f.1 * faceMean G f.1 (w f) ^ 2 ≤
          gammaArea⁻¹ * ∑ g ∈ Fsub.erase f,
            G.faceArea f.1 * G.faceArea g.1 *
              (faceMean G f.1 (w f) - faceMean G g.1 (w g)) ^ 2 := by
        have h1 : faceMean G f.1 (w f) ^ 2 ≤ gammaArea⁻¹ * ∑ g ∈ Fsub.erase f,
            G.faceArea g.1 * (faceMean G f.1 (w f) - faceMean G g.1 (w g)) ^ 2 := by
          refine le_of_mul_le_mul_left ?_ hArea
          calc gammaArea * faceMean G f.1 (w f) ^ 2
              = gammaArea⁻¹ * (gammaArea ^ 2 * faceMean G f.1 (w f) ^ 2) := by
                field_simp [hArea.ne']
            _ ≤ gammaArea⁻¹ * (gammaArea * ∑ g ∈ Fsub.erase f,
                  G.faceArea g.1 * (faceMean G f.1 (w f) - faceMean G g.1 (w g)) ^ 2) :=
                mul_le_mul_of_nonneg_left hcs' (inv_nonneg.mpr hArea.le)
            _ = gammaArea * (gammaArea⁻¹ * ∑ g ∈ Fsub.erase f,
                  G.faceArea g.1 * (faceMean G f.1 (w f) - faceMean G g.1 (w g)) ^ 2) := by ring
        calc G.faceArea f.1 * faceMean G f.1 (w f) ^ 2
            ≤ G.faceArea f.1 * (gammaArea⁻¹ * ∑ g ∈ Fsub.erase f,
                G.faceArea g.1 * (faceMean G f.1 (w f) - faceMean G g.1 (w g)) ^ 2) :=
              mul_le_mul_of_nonneg_left h1 (G.faceArea_pos' f.1).le
          _ = gammaArea⁻¹ * ∑ g ∈ Fsub.erase f, G.faceArea f.1 * G.faceArea g.1 *
                (faceMean G f.1 (w f) - faceMean G g.1 (w g)) ^ 2 := by
              simp_rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun g _ ↦ by ring
      have hTerm : ∀ g ∈ Fsub.erase f,
          G.faceArea f.1 * G.faceArea g.1 * (faceMean G f.1 (w f) - faceMean G g.1 (w g)) ^ 2 ≤
            D * D ^ (d - 1) * (G.faceArea f.1 * G.faceArea g.1 *
              ((faceMean G f.1 (w f) - faceMean G g.1 (w g)) ^ 2 /
                G.centroidDist f.1 g.1 ^ d)) := fun g hg ↦ by
        have hne : f.1 ≠ g.1 := fun heq ↦ (Finset.mem_erase.1 hg).1 (Subtype.ext heq).symm
        have hcp := hCentPos f.1 f.2 g.1 g.2 hne
        have hcl := hCentLe f.1 f.2 g.1 g.2
        have hpowPos : 0 < G.centroidDist f.1 g.1 ^ d := pow_pos hcp d
        have hpowLe : G.centroidDist f.1 g.1 ^ d ≤ D ^ d := pow_le_pow_left₀ hcp.le hcl d
        have hDd : D * D ^ (d - 1) = D ^ d := by
          conv_rhs => rw [show d = (d - 1) + 1 by omega, pow_succ']
        have hNonneg : 0 ≤ G.faceArea f.1 * G.faceArea g.1 *
            (faceMean G f.1 (w f) - faceMean G g.1 (w g)) ^ 2 :=
          mul_nonneg (mul_nonneg (G.faceArea_pos' f.1).le (G.faceArea_pos' g.1).le) (sq_nonneg _)
        calc G.faceArea f.1 * G.faceArea g.1 * (faceMean G f.1 (w f) - faceMean G g.1 (w g)) ^ 2
            = G.centroidDist f.1 g.1 ^ d * (G.faceArea f.1 * G.faceArea g.1 *
                ((faceMean G f.1 (w f) - faceMean G g.1 (w g)) ^ 2 /
                  G.centroidDist f.1 g.1 ^ d)) := by field_simp [hpowPos.ne']
          _ ≤ D ^ d * (G.faceArea f.1 * G.faceArea g.1 *
                ((faceMean G f.1 (w f) - faceMean G g.1 (w g)) ^ 2 /
                  G.centroidDist f.1 g.1 ^ d)) :=
              mul_le_mul_of_nonneg_right hpowLe
                ((div_nonneg hNonneg hpowPos.le).trans_eq (by ring))
          _ = _ := by rw [hDd]
      have hSub : Fsub.erase f ⊆ Finset.univ.erase f :=
        Finset.erase_subset_erase f (Finset.subset_univ _)
      have hSum1 : (∑ g ∈ Fsub.erase f, G.faceArea f.1 * G.faceArea g.1 *
            (faceMean G f.1 (w f) - faceMean G g.1 (w g)) ^ 2) ≤
          D * D ^ (d - 1) * ∑ g ∈ Finset.univ.erase f, G.faceArea f.1 * G.faceArea g.1 *
            ((faceMean G f.1 (w f) - faceMean G g.1 (w g)) ^ 2 /
              G.centroidDist f.1 g.1 ^ d) := by
        refine (Finset.sum_le_sum hTerm).trans ?_
        rw [← Finset.mul_sum]
        refine mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum_of_subset_of_nonneg hSub fun g _ _ ↦ ?_)
          (mul_nonneg hD.le (pow_nonneg hD.le _))
        exact mul_nonneg (mul_nonneg (G.faceArea_pos' f.1).le (G.faceArea_pos' g.1).le)
          (div_nonneg (sq_nonneg _) (pow_nonneg (G.centroidDist_nonneg f.1 g.1) d))
      refine hMeanSq.trans
        ((mul_le_mul_of_nonneg_left hSum1 (inv_nonneg.mpr hArea.le)).trans_eq ?_)
      ring
    calc (∑ f : {f : Face // f ∈ G.boundaryFaces}, G.faceArea f.1 * faceMean G f.1 (w f) ^ 2)
        ≤ ∑ f : {f : Face // f ∈ G.boundaryFaces},
            D * (D ^ (d - 1) / gammaArea) * ∑ g ∈ Finset.univ.erase f,
              G.faceArea f.1 * G.faceArea g.1 *
                ((faceMean G f.1 (w f) - faceMean G g.1 (w g)) ^ 2 /
                  G.centroidDist f.1 g.1 ^ d) := Finset.sum_le_sum fun f _ ↦ hPerFace f
      _ = D * (D ^ (d - 1) / gammaArea) * jumpSum := (Finset.mul_sum _ _ _).symm
      _ ≤ D * (1 + D ^ (d - 1) / gammaArea) * jumpSum := by
          gcongr; linarith
  have hRHS : discreteHhalfSeminormSq G w = oscSum + jumpSum := discreteHhalfSeminormSq_def G w
  calc (∑ f : {f : Face // f ∈ G.boundaryFaces},
        ∫ x in G.faceSet f.1, (evalPoly (w f) x) ^ 2 ∂μ)
      ≤ 2 * (∑ f : {f : Face // f ∈ G.boundaryFaces},
          ∫ x in G.faceSet f.1, (evalPoly (w f) x - faceMean G f.1 (w f)) ^ 2 ∂μ) +
        2 * (∑ f : {f : Face // f ∈ G.boundaryFaces},
          G.faceArea f.1 * faceMean G f.1 (w f) ^ 2) := hSplit
    _ ≤ 2 * (D * (1 + D ^ (d - 1) / gammaArea) * oscSum) +
          2 * (D * (1 + D ^ (d - 1) / gammaArea) * jumpSum) := by gcongr
    _ = 2 * D * (1 + D ^ (d - 1) / gammaArea) * (oscSum + jumpSum) := by ring
    _ = _ := by rw [hRHS]

end BoundaryPoincareWirtinger

/-! ### 5. Concrete 1-Cell `k = 0` Unit-Square Witness and Scaling Family -/

section UnitSquareWitness

private def mkPt2 (x y : ℝ) : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![x, y]

private lemma mkPt2_apply_zero (x y : ℝ) : (mkPt2 x y) 0 = x := rfl

private lemma mkPt2_apply_one (x y : ℝ) : (mkPt2 x y) 1 = y := rfl

private def unitSquareFaceSet : Fin 4 → Set (EuclideanSpace ℝ (Fin 2))
  | 0 => rect2DVertFace 0 0 1
  | 1 => rect2DVertFace 1 0 1
  | 2 => rect2DHorizFace 0 1 0
  | 3 => rect2DHorizFace 0 1 1

private def unitSquareFaceCentroid : Fin 4 → EuclideanSpace ℝ (Fin 2)
  | 0 => mkPt2 0 (1 / 2)
  | 1 => mkPt2 1 (1 / 2)
  | 2 => mkPt2 (1 / 2) 0
  | 3 => mkPt2 (1 / 2) 1

private lemma isometry_mkPt2_vert (x : ℝ) : Isometry fun t : ℝ ↦ mkPt2 x t :=
  Isometry.of_dist_eq fun _ _ ↦ by
    simp [dist_eq_norm, EuclideanSpace.norm_eq, Fin.sum_univ_two, mkPt2, Real.sqrt_sq_eq_abs]

private lemma isometry_mkPt2_horiz (y : ℝ) : Isometry fun t : ℝ ↦ mkPt2 t y :=
  Isometry.of_dist_eq fun _ _ ↦ by
    simp [dist_eq_norm, EuclideanSpace.norm_eq, Fin.sum_univ_two, mkPt2, Real.sqrt_sq_eq_abs]

private lemma rect2DVertFace_eq_image (ξ₀ a b : ℝ) :
    rect2DVertFace ξ₀ a b = (fun t : ℝ ↦ mkPt2 ξ₀ t) '' Icc a b := by
  ext x
  simp only [rect2DVertFace_def, mem_ofPred_eq, mem_image, mem_Icc]
  refine ⟨fun ⟨hx0, ha, hb⟩ ↦ ⟨x 1, ⟨ha, hb⟩, ?_⟩, fun ⟨_, ⟨ha, hb⟩, h⟩ ↦ h ▸ ⟨rfl, ha, hb⟩⟩
  ext i; fin_cases i <;> simp [mkPt2, hx0]

private lemma rect2DHorizFace_eq_image (a b ξ₁ : ℝ) :
    rect2DHorizFace a b ξ₁ = (fun t : ℝ ↦ mkPt2 t ξ₁) '' Icc a b := by
  ext x
  simp only [rect2DHorizFace_def, mem_ofPred_eq, mem_image, mem_Icc]
  refine ⟨fun ⟨ha, hb, hx1⟩ ↦ ⟨x 0, ⟨ha, hb⟩, ?_⟩, fun ⟨_, ⟨ha, hb⟩, h⟩ ↦ h ▸ ⟨ha, hb, rfl⟩⟩
  ext i; fin_cases i <;> simp [mkPt2, hx1]

private lemma hausdorffMeasure_unitSquareFaceSet (f : Fin 4) :
    Measure.hausdorffMeasure (((2 : ℕ) : ℝ) - 1) (unitSquareFaceSet f) = 1 := by
  rw [show ((2 : ℕ) : ℝ) - 1 = 1 by norm_num]
  have hv (ξ₀ : ℝ) :
      Measure.hausdorffMeasure (1 : ℝ) (rect2DVertFace ξ₀ 0 1) = 1 := by
    rw [rect2DVertFace_eq_image,
      (isometry_mkPt2_vert ξ₀).hausdorffMeasure_image (Or.inl zero_le_one),
      hausdorffMeasure_real, Real.volume_Icc]
    norm_num
  have hh (ξ₁ : ℝ) :
      Measure.hausdorffMeasure (1 : ℝ) (rect2DHorizFace 0 1 ξ₁) = 1 := by
    rw [rect2DHorizFace_eq_image,
      (isometry_mkPt2_horiz ξ₁).hausdorffMeasure_image (Or.inl zero_le_one),
      hausdorffMeasure_real, Real.volume_Icc]
    norm_num
  fin_cases f
  · exact hv 0
  · exact hv 1
  · exact hh 0
  · exact hh 1

private lemma isClosed_unitSquareFaceSet (f : Fin 4) : IsClosed (unitSquareFaceSet f) := by
  fin_cases f <;> dsimp only [unitSquareFaceSet]
  · rw [rect2DVertFace_eq_image]
    exact (isometry_mkPt2_vert 0).isClosedEmbedding.isClosed_iff_image_isClosed.mp isClosed_Icc
  · rw [rect2DVertFace_eq_image]
    exact (isometry_mkPt2_vert 1).isClosedEmbedding.isClosed_iff_image_isClosed.mp isClosed_Icc
  · rw [rect2DHorizFace_eq_image]
    exact (isometry_mkPt2_horiz 0).isClosedEmbedding.isClosed_iff_image_isClosed.mp isClosed_Icc
  · rw [rect2DHorizFace_eq_image]
    exact (isometry_mkPt2_horiz 1).isClosedEmbedding.isClosed_iff_image_isClosed.mp isClosed_Icc

private lemma mem_unitSquareFaceSet_bounds {f : Fin 4} {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ unitSquareFaceSet f) : 0 ≤ x 0 ∧ x 0 ≤ 1 ∧ 0 ≤ x 1 ∧ x 1 ≤ 1 := by
  fin_cases f <;> simp only [unitSquareFaceSet, rect2DVertFace_def, rect2DHorizFace_def,
    mem_ofPred_eq] at hx <;> refine ⟨by linarith, by linarith, by linarith, by linarith⟩

private lemma unitBox_mem_closedBall {x : EuclideanSpace ℝ (Fin 2)}
    (h0 : 0 ≤ x 0) (h0' : x 0 ≤ 1) (h1 : 0 ≤ x 1) (h1' : x 1 ≤ 1) : x ∈ closedBall 0 2 := by
  rw [mem_closedBall_zero_iff, EuclideanSpace.norm_eq, Fin.sum_univ_two]
  have hb : (x 0) ^ 2 + (x 1) ^ 2 ≤ 4 := by nlinarith
  have hsq4 : Real.sqrt 4 = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]
  simpa [Real.norm_eq_abs, sq_abs] using (Real.sqrt_le_sqrt hb).trans_eq hsq4

private lemma unitSquareFaceSet_subset_closedBall (f : Fin 4) :
    unitSquareFaceSet f ⊆ closedBall 0 2 := fun _ hx ↦
  let ⟨h0, h0', h1, h1'⟩ := mem_unitSquareFaceSet_bounds hx
  unitBox_mem_closedBall h0 h0' h1 h1'

private lemma rect2D_unit_subset_closedBall : rect2D 0 1 0 1 ⊆ closedBall 0 2 := fun _ hx ↦
  let ⟨h0, h0', h1, h1'⟩ := (mem_rect2D_iff).mp hx
  unitBox_mem_closedBall h0.le h0'.le h1.le h1'.le

private lemma dist_rect2D_unit_le {x y : EuclideanSpace ℝ (Fin 2)}
    (hx0 : 0 ≤ x 0) (hx0' : x 0 ≤ 1) (hx1 : 0 ≤ x 1) (hx1' : x 1 ≤ 1)
    (hy0 : 0 ≤ y 0) (hy0' : y 0 ≤ 1) (hy1 : 0 ≤ y 1) (hy1' : y 1 ≤ 1) :
    dist x y ≤ Real.sqrt 2 := by
  rw [dist_eq_norm, EuclideanSpace.norm_eq, Fin.sum_univ_two]
  refine Real.sqrt_le_sqrt ?_
  simp only [PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
  have h0 : (x 0 - y 0) ^ 2 ≤ 1 := by
    nlinarith [sq_nonneg (x 0 - y 0 + 1), sq_nonneg (x 0 - y 0 - 1)]
  have h1 : (x 1 - y 1) ^ 2 ≤ 1 := by
    nlinarith [sq_nonneg (x 1 - y 1 + 1), sq_nonneg (x 1 - y 1 - 1)]
  linarith

private lemma diam_rect2D_unit : Real.sqrt 2 = Metric.diam (rect2D 0 1 0 1) := by
  symm; refine le_antisymm ?_ ?_
  · refine Metric.diam_le_of_forall_dist_le (Real.sqrt_nonneg 2) fun x hx y hy ↦ ?_
    rw [mem_rect2D_iff] at hx hy
    exact dist_rect2D_unit_le hx.1.le hx.2.1.le hx.2.2.1.le hx.2.2.2.le
      hy.1.le hy.2.1.le hy.2.2.1.le hy.2.2.2.le
  · have hbdd := isBounded_closedBall.subset rect2D_unit_subset_closedBall
    refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
    let δ : ℝ := min (1 / 4) (ε / 8)
    have hδ0 : 0 < δ := lt_min (by norm_num) (by linarith)
    have hδ14 : δ ≤ 1 / 4 := min_le_left _ _
    have hδε8 : δ ≤ ε / 8 := min_le_right _ _
    let p : EuclideanSpace ℝ (Fin 2) := mkPt2 δ δ
    let q : EuclideanSpace ℝ (Fin 2) := mkPt2 (1 - δ) (1 - δ)
    have hp : p ∈ rect2D 0 1 0 1 := by
      rw [mem_rect2D_iff]; simp only [p, mkPt2_apply_zero, mkPt2_apply_one]
      refine ⟨hδ0, by linarith, hδ0, by linarith⟩
    have hq : q ∈ rect2D 0 1 0 1 := by
      rw [mem_rect2D_iff]; simp only [q, mkPt2_apply_zero, mkPt2_apply_one]
      refine ⟨by linarith, by linarith, by linarith, by linarith⟩
    have hdpq : dist p q = (1 - 2 * δ) * Real.sqrt 2 := by
      rw [dist_eq_norm, EuclideanSpace.norm_eq, Fin.sum_univ_two]
      simp only [PiLp.sub_apply, p, q, mkPt2_apply_zero, mkPt2_apply_one, Real.norm_eq_abs, sq_abs]
      calc Real.sqrt ((δ - (1 - δ)) ^ 2 + (δ - (1 - δ)) ^ 2)
          = Real.sqrt ((1 - 2 * δ) ^ 2 * 2) := by ring_nf
        _ = (1 - 2 * δ) * Real.sqrt 2 := by
            rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by linarith)]
    have hsqrt2 : Real.sqrt 2 ≤ 2 := by
      rw [← Real.sqrt_sq zero_le_two]; exact Real.sqrt_le_sqrt (by norm_num)
    have hle := Metric.dist_le_diam_of_mem hbdd hp hq
    nlinarith

private lemma diam_unitSquareBoundary :
    Real.sqrt 2 = Metric.diam (⋃ f : Fin 4, unitSquareFaceSet f) := by
  symm; refine le_antisymm ?_ ?_
  · refine Metric.diam_le_of_forall_dist_le (Real.sqrt_nonneg 2) fun x hx y hy ↦ ?_
    rcases mem_iUnion.mp hx with ⟨fx, hfx⟩; rcases mem_iUnion.mp hy with ⟨fy, hfy⟩
    have hxb := mem_unitSquareFaceSet_bounds hfx; have hyb := mem_unitSquareFaceSet_bounds hfy
    exact dist_rect2D_unit_le hxb.1 hxb.2.1 hxb.2.2.1 hxb.2.2.2
      hyb.1 hyb.2.1 hyb.2.2.1 hyb.2.2.2
  · have hbdd := isBounded_closedBall.subset (Set.iUnion_subset unitSquareFaceSet_subset_closedBall)
    have h0 : mkPt2 0 0 ∈ ⋃ f : Fin 4, unitSquareFaceSet f := mem_iUnion.mpr ⟨0, by
      simp [unitSquareFaceSet, rect2DVertFace_def, mkPt2_apply_zero, mkPt2_apply_one]⟩
    have h1 : mkPt2 1 1 ∈ ⋃ f : Fin 4, unitSquareFaceSet f := mem_iUnion.mpr ⟨1, by
      simp [unitSquareFaceSet, rect2DVertFace_def, mkPt2_apply_zero, mkPt2_apply_one]⟩
    have hdist : dist (mkPt2 0 0) (mkPt2 1 1) = Real.sqrt 2 := by
      rw [dist_eq_norm, EuclideanSpace.norm_eq, Fin.sum_univ_two]
      simp only [PiLp.sub_apply, mkPt2_apply_zero, mkPt2_apply_one, Real.norm_eq_abs, sq_abs]
      norm_num
    exact hdist ▸ Metric.dist_le_diam_of_mem hbdd h0 h1

private lemma unitSquareFaceSet_subset_closure_rect2D (f : Fin 4) :
    unitSquareFaceSet f ⊆ closure (rect2D 0 1 0 1) := fun x hx ↦ by
  have hxb := mem_unitSquareFaceSet_bounds hx
  rw [Metric.mem_closure_iff]; intro ε hε
  let c : EuclideanSpace ℝ (Fin 2) := mkPt2 (1 / 2) (1 / 2)
  let t : ℝ := min (1 / 2) (ε / 4)
  have ht0 : 0 < t := lt_min (by norm_num) (by linarith)
  have ht1 : t < 1 := (min_le_left _ _).trans_lt (by norm_num)
  let y : EuclideanSpace ℝ (Fin 2) := (1 - t) • x + t • c
  refine ⟨y, ?_, ?_⟩
  · rw [mem_rect2D_iff]
    simp only [y, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, c, mkPt2_apply_zero,
      mkPt2_apply_one]
    refine ⟨by nlinarith, by nlinarith, by nlinarith, by nlinarith⟩
  · rw [dist_eq_norm, show x - y = t • (x - c) by dsimp [y]; module, norm_smul,
      Real.norm_of_nonneg ht0.le, ← dist_eq_norm]
    have hxc : dist x c ≤ Real.sqrt 2 := dist_rect2D_unit_le hxb.1 hxb.2.1 hxb.2.2.1 hxb.2.2.2
      (by norm_num [c, mkPt2_apply_zero]) (by norm_num [c, mkPt2_apply_zero])
      (by norm_num [c, mkPt2_apply_one]) (by norm_num [c, mkPt2_apply_one])
    have hsqrt2 : Real.sqrt 2 ≤ 2 := by
      rw [← Real.sqrt_sq zero_le_two]; exact Real.sqrt_le_sqrt (by norm_num)
    have ht_le : t ≤ ε / 4 := min_le_right _ _
    nlinarith

/-- Concrete 1-cell geometric polytopal mesh on the unit square `(0, 1)^2` with four boundary
faces and zero interior faces. -/
def unitSquareSingleCellGeomMesh : PolytopalGeomMesh 2 Unit (Fin 4) where
  interiorFaces := ∅
  cellFaces := fun () ↦ Finset.univ
  cellDiam := fun () ↦ Real.sqrt 2
  faceDiam := fun _ ↦ 1
  cellDiam_pos := fun () ↦ Real.sqrt_pos.mpr zero_lt_two
  faceDiam_pos := fun _ ↦ zero_lt_one
  dim_pos := by decide
  domain := rect2D 0 1 0 1
  boundary := ⋃ f : Fin 4, unitSquareFaceSet f
  cellSet := fun () ↦ rect2D 0 1 0 1
  faceSet := unitSquareFaceSet
  cellCentroid := fun () ↦ mkPt2 (1 / 2) (1 / 2)
  faceCentroid := unitSquareFaceCentroid
  diamDomain := Real.sqrt 2
  diamBoundary := Real.sqrt 2
  diamDomain_pos := Real.sqrt_pos.mpr zero_lt_two
  diamBoundary_pos := Real.sqrt_pos.mpr zero_lt_two
  domain_isBounded := isBounded_closedBall.subset rect2D_unit_subset_closedBall
  boundary_isBounded :=
    isBounded_closedBall.subset (Set.iUnion_subset unitSquareFaceSet_subset_closedBall)
  diamDomain_eq := diam_rect2D_unit
  diamBoundary_eq := diam_unitSquareBoundary
  cellSet_measurable := fun () ↦ measurableSet_rect2D 0 1 0 1
  cellSet_isBounded := fun () ↦ isBounded_closedBall.subset rect2D_unit_subset_closedBall
  cellSet_disjoint := fun _ _ h ↦ absurd rfl h
  cellSet_subset := fun () ↦ Subset.rfl
  faceSet_measurable := fun f ↦ (isClosed_unitSquareFaceSet f).measurableSet
  faceSet_isBounded := fun f ↦ isBounded_closedBall.subset (unitSquareFaceSet_subset_closedBall f)
  boundaryFaceSet_subset := fun f _ ↦ Set.subset_iUnion unitSquareFaceSet f
  faceSet_subset_closure_cellSet := fun () f _ ↦ unitSquareFaceSet_subset_closure_rect2D f
  cellCentroid_mem := fun () ↦ by
    rw [mem_rect2D_iff]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> norm_num [mkPt2_apply_zero, mkPt2_apply_one]
  faceCentroid_mem := fun f ↦ by
    fin_cases f <;>
      simp [unitSquareFaceSet, unitSquareFaceCentroid, rect2DVertFace_def, rect2DHorizFace_def,
        mkPt2_apply_zero, mkPt2_apply_one] <;> norm_num
  cellVol_pos := fun () ↦ by rw [volume_rect2D zero_le_one zero_le_one]; norm_num
  cellVol_ne_top := fun () ↦
    (isBounded_closedBall.subset rect2D_unit_subset_closedBall).measure_lt_top.ne
  faceArea_pos := fun f ↦ by
    rw [Measure.real, hausdorffMeasure_unitSquareFaceSet f]; norm_num
  faceArea_ne_top := fun f ↦ by
    rw [hausdorffMeasure_unitSquareFaceSet f]; exact ENNReal.one_ne_top

private lemma unitSquare_boundaryFaces :
    unitSquareSingleCellGeomMesh.boundaryFaces = Finset.univ := by
  simp [PolytopalMesh.boundaryFaces_def, unitSquareSingleCellGeomMesh]

private lemma unitSquare_meshSize :
    unitSquareSingleCellGeomMesh.meshSize = Real.sqrt 2 := by
  rw [PolytopalMesh.meshSize_def]
  exact Finset.sup'_const Finset.univ_nonempty (Real.sqrt 2)

private lemma unitSquare_cellVol :
    unitSquareSingleCellGeomMesh.cellVol () = 1 := by
  rw [PolytopalGeomMesh.cellVol_def]
  change volume.real (rect2D 0 1 0 1) = 1
  rw [volume_rect2D zero_le_one zero_le_one]; norm_num

private lemma unitSquare_faceArea (f : Fin 4) :
    unitSquareSingleCellGeomMesh.faceArea f = 1 := by
  rw [PolytopalGeomMesh.faceArea_def, Measure.real]
  change (Measure.hausdorffMeasure (((2 : ℕ) : ℝ) - 1) (unitSquareFaceSet f)).toReal = 1
  rw [hausdorffMeasure_unitSquareFaceSet f]; norm_num

private lemma unitSquare_centroidDist_sq_ge (f f' : Fin 4) (hne : f ≠ f') :
    (1 / 2 : ℝ) ≤ unitSquareSingleCellGeomMesh.centroidDist f f' ^ 2 := by
  rw [PolytopalGeomMesh.centroidDist_def, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  change (1 / 2 : ℝ) ≤
    ‖(unitSquareFaceCentroid f - unitSquareFaceCentroid f') 0‖ ^ 2 +
      ‖(unitSquareFaceCentroid f - unitSquareFaceCentroid f') 1‖ ^ 2
  fin_cases f <;> fin_cases f'
  all_goals first
    | exact absurd rfl hne
    | (simp [unitSquareFaceCentroid, mkPt2, Real.norm_eq_abs]; norm_num)

private lemma unitSquare_centroidDist_sq_le (f f' : Fin 4) :
    unitSquareSingleCellGeomMesh.centroidDist f f' ^ 2 ≤ 1 := by
  rw [PolytopalGeomMesh.centroidDist_def, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  change ‖(unitSquareFaceCentroid f - unitSquareFaceCentroid f') 0‖ ^ 2 +
      ‖(unitSquareFaceCentroid f - unitSquareFaceCentroid f') 1‖ ^ 2 ≤ 1
  fin_cases f <;> fin_cases f' <;>
    simp [unitSquareFaceCentroid, mkPt2, Real.norm_eq_abs] <;> norm_num

private lemma unitSquare_centroidDist_pos {f f' : Fin 4} (hne : f ≠ f') :
    0 < unitSquareSingleCellGeomMesh.centroidDist f f' := by
  have hsq : 0 < unitSquareSingleCellGeomMesh.centroidDist f f' ^ 2 :=
    lt_of_lt_of_le (by norm_num) (unitSquare_centroidDist_sq_ge f f' hne)
  exact lt_of_le_of_ne (PolytopalGeomMesh.centroidDist_nonneg _ _ _) fun h0 ↦ by
    rw [← h0, zero_pow two_ne_zero] at hsq; exact lt_irrefl _ hsq

private lemma unitSquare_centroidDist_le_one (f f' : Fin 4) :
    unitSquareSingleCellGeomMesh.centroidDist f f' ≤ 1 := by
  have h1 : unitSquareSingleCellGeomMesh.centroidDist f f' ^ 2 ≤ 1 ^ 2 := by
    simpa using unitSquare_centroidDist_sq_le f f'
  exact (sq_le_sq₀ (PolytopalGeomMesh.centroidDist_nonneg _ _ _) zero_le_one).mp h1

/-- Quasi-uniform geometric mesh regularity of `unitSquareSingleCellGeomMesh` with sharp
shape-regularity constant `ρ = √2` and `cGeom = 1 / 4`. -/
theorem isQuasiUniformRegularMesh_unitSquareSingleCell :
    IsQuasiUniformRegularMesh unitSquareSingleCellGeomMesh (Real.sqrt 2) (1 / 4) where
  rho_pos := Real.sqrt_pos.mpr zero_lt_two
  cGeom_pos := by norm_num
  cGeom_le_one := by norm_num
  isConformingPartition := by
    rw [PolytopalMesh.isConformingPartition_iff]
    refine ⟨fun _ hf ↦ by simp [unitSquareSingleCellGeomMesh] at hf, fun f _ ↦ ?_, fun _ ↦ ?_⟩
    · have hfc : unitSquareSingleCellGeomMesh.faceCells f = Finset.univ := by
        ext t; simp [PolytopalMesh.mem_faceCells_iff, unitSquareSingleCellGeomMesh]
      rw [hfc]; decide
    · change 1 ≤ (Finset.univ : Finset (Fin 4)).card; decide
  isShapeRegular := by
    have hsqrtPos : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr zero_lt_two
    have hsqrtGe1 : (1 : ℝ) ≤ Real.sqrt 2 := by
      rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by norm_num)
    rw [PolytopalMesh.isShapeRegular_iff]
    refine ⟨inv_pos.mpr hsqrtPos, fun _ _ _ ↦ ?_⟩
    change (Real.sqrt 2)⁻¹ * Real.sqrt 2 ≤ 1 ∧ 1 ≤ Real.sqrt 2
    rw [inv_mul_cancel₀ hsqrtPos.ne']
    exact ⟨le_rfl, hsqrtGe1⟩
  quasiUniform _ := by
    have hsqrtPos : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr zero_lt_two
    have hsqrtGe1 : (1 : ℝ) ≤ Real.sqrt 2 := by
      rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by norm_num)
    rw [unitSquare_meshSize]
    exact le_mul_of_one_le_left hsqrtPos.le hsqrtGe1
  meshSize_le_diamDomain := by rw [unitSquare_meshSize]; rfl
  card_cellFaces_le _ := by
    change ((Finset.univ : Finset (Fin 4)).card : ℝ) ≤ (1 / 4 : ℝ)⁻¹; norm_num
  cellVol_ge _ := by
    rw [unitSquare_meshSize, unitSquare_cellVol, Real.sq_sqrt zero_le_two]; norm_num
  cellVol_le _ := by
    rw [unitSquare_meshSize, unitSquare_cellVol, Real.sq_sqrt zero_le_two]; norm_num
  faceArea_ge f := by
    rw [unitSquare_meshSize, unitSquare_faceArea, pow_one]
    have hsqrtLe2 : Real.sqrt 2 ≤ 2 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]; exact Real.sqrt_le_sqrt (by norm_num)
    linarith
  faceArea_le f := by
    rw [unitSquare_meshSize, unitSquare_faceArea, pow_one]
    have hsqrtGe1 : (1 : ℝ) ≤ Real.sqrt 2 := by
      rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by norm_num)
    rw [show (1 / 4 : ℝ)⁻¹ = 4 by norm_num]; linarith
  cellSet_diam_le _ {x y} hx hy := by
    change x ∈ rect2D 0 1 0 1 at hx; change y ∈ rect2D 0 1 0 1 at hy
    rw [mem_rect2D_iff] at hx hy
    exact (dist_eq_norm x y).symm.le.trans
      (dist_rect2D_unit_le hx.1.le hx.2.1.le hx.2.2.1.le hx.2.2.2.le
        hy.1.le hy.2.1.le hy.2.2.1.le hy.2.2.2.le)
  faceSet_diam_le f {x y} hx hy := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
    change Real.sqrt (‖(x - y) 0‖ ^ 2 + ‖(x - y) 1‖ ^ 2) ≤ 1
    rw [← Real.sqrt_one]; refine Real.sqrt_le_sqrt ?_
    simp only [PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
    change x ∈ unitSquareFaceSet f at hx; change y ∈ unitSquareFaceSet f at hy
    fin_cases f <;> simp only [unitSquareFaceSet, rect2DVertFace_def, rect2DHorizFace_def,
      mem_ofPred_eq] at hx hy <;> nlinarith [hx.1, hx.2.1, hx.2.2, hy.1, hy.2.1, hy.2.2]

/-- Boundary centroid separation on `unitSquareSingleCellGeomMesh` with constant `cGeom = 1 / 4`.
-/
theorem hasBoundaryCentroidSeparation_unitSquareSingleCell :
    HasBoundaryCentroidSeparation unitSquareSingleCellGeomMesh (1 / 4) where
  cGeom_pos := by norm_num
  bdry_centroidDist_ge {f f'} _ _ hne := by
    have hsqrtPos : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr zero_lt_two
    rw [unitSquare_meshSize]
    have hsq : ((1 / 4 : ℝ) * Real.sqrt 2) ^ 2 ≤
        unitSquareSingleCellGeomMesh.centroidDist f f' ^ 2 := by
      have h1 : ((1 / 4 : ℝ) * Real.sqrt 2) ^ 2 = 1 / 8 := by
        rw [mul_pow, Real.sq_sqrt zero_le_two]; norm_num
      linarith [unitSquare_centroidDist_sq_ge f f' hne]
    exact (sq_le_sq₀ (mul_nonneg (by norm_num) hsqrtPos.le)
      (PolytopalGeomMesh.centroidDist_nonneg _ _ _)).mp hsq
  int_bdry_centroidDist_ge {f _} hf _ := by
    simp [unitSquareSingleCellGeomMesh] at hf

/-- Local polynomial Poincaré–trace inequality on `unitSquareSingleCellGeomMesh` with constant
`cLoc = 2`, proved from `local_poly_poincare_trace_rect2D`. -/
theorem hasLocalPolyPoincareTrace_unitSquareSingleCell :
    HasLocalPolyPoincareTrace unitSquareSingleCellGeomMesh 2 where
  pos := two_pos
  trace_le k {t f} _ p := by
    have hf : (∃ ξ₀ ∈ Icc (0 : ℝ) 1,
          unitSquareSingleCellGeomMesh.faceSet f = rect2DVertFace ξ₀ 0 1) ∨
        (∃ ξ₁ ∈ Icc (0 : ℝ) 1,
          unitSquareSingleCellGeomMesh.faceSet f = rect2DHorizFace 0 1 ξ₁) := by
      fin_cases f
      · exact Or.inl ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩
      · exact Or.inl ⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩
      · exact Or.inr ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩
      · exact Or.inr ⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩
    have hRect := local_poly_poincare_trace_rect2D (k := k) (by norm_num) (by norm_num) hf p
    simp only [sub_zero, max_self, min_self, one_pow, div_one, mul_one] at hRect
    rw [show (2 - 1 : ℝ) = (((2 : ℕ) : ℝ) - 1) by norm_num] at hRect
    rw [cellMean_def, PolytopalGeomMesh.cellVol_def]
    change ∫ x in unitSquareSingleCellGeomMesh.faceSet f,
        (evalPoly p x - (volume.real (rect2D 0 1 0 1))⁻¹ *
          ∫ y in rect2D 0 1 0 1, evalPoly p y) ^ 2
        ∂Measure.hausdorffMeasure (((2 : ℕ) : ℝ) - 1) ≤
      2 * Real.sqrt 2 * ∫ x in rect2D 0 1 0 1, ‖∇ (evalPoly p) x‖ ^ 2
    have h1le : (1 : ℝ) ≤ Real.sqrt 2 := by
      rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by norm_num)
    have hGradNN : 0 ≤ ∫ x in rect2D 0 1 0 1, ‖∇ (evalPoly p) x‖ ^ 2 :=
      integral_nonneg fun _ ↦ sq_nonneg _
    nlinarith

private lemma polySpace_zero_eq_constPoly {d : ℕ} (p : polySpace d 0) :
    p = constPoly d 0 (evalPoly p 0) := by
  apply Subtype.ext
  have hpC : p.1 = MvPolynomial.C (p.1.coeff 0) :=
    MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp (Nat.le_zero.mp ((mem_polySpace_iff).mp p.2))
  have hev : evalPoly p 0 = p.1.coeff 0 := by
    conv_lhs => rw [evalPoly_def, hpC, MvPolynomial.eval_C]
  exact hpC.trans (by rw [constPoly_def, hev])

private lemma constPoly_add (d k : ℕ) (a b : ℝ) :
    constPoly d k (a + b) = constPoly d k a + constPoly d k b := by
  ext1; simp [constPoly_def]

private lemma constPoly_smul (d k : ℕ) (r a : ℝ) :
    constPoly d k (r * a) = r • constPoly d k a := by
  ext1; simp [constPoly_def, Algebra.smul_def, MvPolynomial.algebraMap_eq]

private lemma faceMean_polySpace_zero {d : ℕ} {Cell : Type u} {Face : Type v}
    (G : PolytopalGeomMesh d Cell Face) (f : Face) (p : polySpace d 0) :
    faceMean G f p = evalPoly p 0 := by
  conv_lhs => rw [polySpace_zero_eq_constPoly p]
  rw [faceMean_def]; simp_rw [evalPoly_constPoly]
  rw [setIntegral_const, smul_eq_mul, ← G.faceArea_def]; field_simp [(G.faceArea_pos' f).ne']

private lemma grad_evalPoly_zero_eq_zero {d : ℕ} (p : polySpace d 0)
    (x : EuclideanSpace ℝ (Fin d)) : ∇ (evalPoly p) x = 0 := by
  have hfun : evalPoly p = fun _ ↦ evalPoly p 0 := funext fun y ↦ by
    conv_lhs => rw [polySpace_zero_eq_constPoly p]; exact evalPoly_constPoly d 0 (evalPoly p 0) y
  dsimp only [gradient]; rw [hfun, (hasFDerivAt_const (evalPoly p 0) x).fderiv, map_zero]

private lemma unitSquare_k0_H1SeminormSq (v : HybridSpace Unit (Fin 4) 2 0) :
    discreteH1SeminormSq unitSquareSingleCellGeomMesh v =
      (Real.sqrt 2)⁻¹ * ∑ f : Fin 4, (evalPoly (v.2 f) 0 - evalPoly (v.1 ()) 0) ^ 2 := by
  rw [discreteH1SeminormSq_def, Finset.univ_unique, Finset.sum_singleton,
    show (∫ x in unitSquareSingleCellGeomMesh.cellSet (), ‖∇ (evalPoly (v.1 ())) x‖ ^ 2) = 0 by
      simp [grad_evalPoly_zero_eq_zero (v.1 ())], zero_add]
  change ∑ f : Fin 4, (Real.sqrt 2)⁻¹ * ∫ x in unitSquareSingleCellGeomMesh.faceSet f,
      (evalPoly (v.2 f) x - evalPoly (v.1 ()) x) ^ 2
      ∂Measure.hausdorffMeasure (((2 : ℕ) : ℝ) - 1) = _
  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun f _ ↦ ?_; congr 1
  simp_rw [show ∀ x, (evalPoly (v.2 f) x - evalPoly (v.1 ()) x) ^ 2 =
      (evalPoly (v.2 f) 0 - evalPoly (v.1 ()) 0) ^ 2 from fun x ↦ by
    conv_lhs => rw [polySpace_zero_eq_constPoly (v.2 f), polySpace_zero_eq_constPoly (v.1 ())]
    simp [evalPoly_constPoly]]
  rw [setIntegral_const, smul_eq_mul, Measure.real]
  change (Measure.hausdorffMeasure (((2 : ℕ) : ℝ) - 1) (unitSquareFaceSet f)).toReal *
      (evalPoly (v.2 f) 0 - evalPoly (v.1 ()) 0) ^ 2 = _
  rw [hausdorffMeasure_unitSquareFaceSet f, ENNReal.toReal_one, one_mul]

private lemma unitSquare_k0_HhalfSeminormSq
    (w : BoundarySkeletonSpace unitSquareSingleCellGeomMesh.toPolytopalMesh 2 0) :
    discreteHhalfSeminormSq unitSquareSingleCellGeomMesh w =
      ∑ f : {f : Fin 4 // f ∈ unitSquareSingleCellGeomMesh.boundaryFaces},
        ∑ f' ∈ Finset.univ.erase f,
          (evalPoly (w f) 0 - evalPoly (w f') 0) ^ 2 /
            unitSquareSingleCellGeomMesh.centroidDist f.1 f'.1 ^ 2 := by
  rw [discreteHhalfSeminormSq_def]
  have hOsc : (∑ f : {f : Fin 4 // f ∈ unitSquareSingleCellGeomMesh.boundaryFaces},
        (unitSquareSingleCellGeomMesh.faceDiam f.1)⁻¹ *
          ∫ x in unitSquareSingleCellGeomMesh.faceSet f.1,
            (evalPoly (w f) x - faceMean unitSquareSingleCellGeomMesh f.1 (w f)) ^ 2
            ∂Measure.hausdorffMeasure (((2 : ℕ) : ℝ) - 1)) = 0 :=
    Finset.sum_eq_zero fun f _ ↦ by
      simp [show ∀ x, evalPoly (w f) x - faceMean unitSquareSingleCellGeomMesh f.1 (w f) = 0 from
        fun x ↦ by rw [faceMean_polySpace_zero]; conv_lhs => rw [polySpace_zero_eq_constPoly (w f)]
                   simp [evalPoly_constPoly]]
  rw [hOsc, zero_add]
  refine Finset.sum_congr rfl fun f _ ↦ Finset.sum_congr rfl fun f' _ ↦ ?_
  rw [unitSquare_faceArea f.1, unitSquare_faceArea f'.1, one_mul, one_mul,
    faceMean_polySpace_zero, faceMean_polySpace_zero]

/-- Concrete verification of `DiscreteTraceTheoryHypothesis` at `k = 0` with constant `8` on the
unit-square single-cell mesh `unitSquareSingleCellGeomMesh` under standard Lean axioms. -/
theorem discreteTraceTheoryHypothesis_unitSquareSingleCell_k0 :
    DiscreteTraceTheoryHypothesis unitSquareSingleCellGeomMesh 0 8 := by
  let G := unitSquareSingleCellGeomMesh
  have hsqrtPos : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr zero_lt_two
  have hsqrtLt2 : Real.sqrt 2 < 2 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hBdMem : ∀ f : Fin 4, f ∈ G.boundaryFaces := fun f ↦ by
    rw [unitSquare_boundaryFaces]; exact Finset.mem_univ f
  let e : {f : Fin 4 // f ∈ G.boundaryFaces} ≃ Fin 4 :=
    { toFun := Subtype.val
      invFun := fun f ↦ ⟨f, hBdMem f⟩
      left_inv := fun ⟨_, _⟩ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [discreteTraceTheoryHypothesis_iff]
  refine ⟨by norm_num, ?_, ?_, ?_, ?_⟩
  · intro v
    rw [← sq_le_sq₀ (discreteHhalfSeminorm_nonneg G _)
      (mul_nonneg (by norm_num) (discreteH1Seminorm_nonneg G v)),
      mul_pow, discreteHhalfSeminorm_sq, discreteH1Seminorm_sq,
      unitSquare_k0_HhalfSeminormSq, unitSquare_k0_H1SeminormSq]
    set c : Fin 4 → ℝ := fun f ↦ evalPoly (v.2 f) 0
    set c0 : ℝ := evalPoly (v.1 ()) 0
    have hStep1 : (∑ f : {f : Fin 4 // f ∈ G.boundaryFaces}, ∑ f' ∈ Finset.univ.erase f,
          (evalPoly (boundaryTrace G.toPolytopalMesh v f) 0 -
            evalPoly (boundaryTrace G.toPolytopalMesh v f') 0) ^ 2 /
            G.centroidDist f.1 f'.1 ^ 2) ≤
        2 * ∑ f : Fin 4, ∑ f' ∈ Finset.univ.erase f, (c f - c f') ^ 2 := by
      rw [← Equiv.sum_comp e.symm, Finset.mul_sum]
      refine Finset.sum_le_sum fun f _ ↦ ?_
      have hmap : Finset.univ.erase (e.symm f) =
          (Finset.univ.erase f).map e.symm.toEmbedding := by
        ext x; simp [Finset.mem_erase, e]
      rw [hmap, Finset.sum_map, Finset.mul_sum]
      refine Finset.sum_le_sum fun f' hf' ↦ ?_
      have hne : f ≠ f' := (Finset.mem_erase.1 hf').1.symm
      have hge := unitSquare_centroidDist_sq_ge f f' hne
      simp only [Equiv.coe_toEmbedding, boundaryTrace_apply, e]
      calc (c f - c f') ^ 2 / G.centroidDist f f' ^ 2
          ≤ (c f - c f') ^ 2 / (1 / 2 : ℝ) := div_le_div_of_nonneg_left (sq_nonneg _)
            (by norm_num) hge
        _ = 2 * (c f - c f') ^ 2 := by ring
    have hStep2 : (∑ f : Fin 4, ∑ f' ∈ Finset.univ.erase f, (c f - c f') ^ 2) ≤
        12 * ∑ f : Fin 4, (c f - c0) ^ 2 := by
      have hPair : ∀ f : Fin 4, ∑ f' ∈ Finset.univ.erase f, (c f - c f') ^ 2 ≤
          6 * (c f - c0) ^ 2 + 2 * ∑ f' ∈ Finset.univ.erase f, (c f' - c0) ^ 2 := fun f ↦ by
        have h1 : ∑ f' ∈ Finset.univ.erase f, (c f - c f') ^ 2 ≤
            ∑ f' ∈ Finset.univ.erase f, (2 * (c f - c0) ^ 2 + 2 * (c f' - c0) ^ 2) :=
          Finset.sum_le_sum fun f' _ ↦ by nlinarith [sq_nonneg ((c f - c0) + (c f' - c0))]
        refine h1.trans_eq ?_
        rw [Finset.sum_add_distrib, Finset.sum_const,
          Finset.card_erase_of_mem (Finset.mem_univ f), Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul, ← Finset.mul_sum]; ring
      have hSum : (∑ f : Fin 4, ∑ f' ∈ Finset.univ.erase f, (c f - c f') ^ 2) ≤
          6 * (∑ f : Fin 4, (c f - c0) ^ 2) +
            2 * ∑ f : Fin 4, ∑ f' ∈ Finset.univ.erase f, (c f' - c0) ^ 2 :=
        (Finset.sum_le_sum fun f _ ↦ hPair f).trans_eq
          (by rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum])
      have hSwap : (∑ f : Fin 4, ∑ f' ∈ Finset.univ.erase f, (c f' - c0) ^ 2) =
          3 * ∑ f' : Fin 4, (c f' - c0) ^ 2 := by
        have hrw : ∀ f : Fin 4, ∑ f' ∈ Finset.univ.erase f, (c f' - c0) ^ 2 =
            ∑ f' : Fin 4, if f' ≠ f then (c f' - c0) ^ 2 else 0 := fun f ↦ by
          rw [← Finset.sum_filter]
          refine Finset.sum_congr (by ext f'; simp [Finset.mem_erase]) fun _ _ ↦ rfl
        simp_rw [hrw]; rw [Finset.sum_comm, Finset.mul_sum]
        refine Finset.sum_congr rfl fun f' _ ↦ ?_
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul,
          show (Finset.univ.filter fun f : Fin 4 ↦ f' ≠ f) = Finset.univ.erase f' by
            ext f; simp [Finset.mem_erase, ne_comm],
          Finset.card_erase_of_mem (Finset.mem_univ f'), Finset.card_univ, Fintype.card_fin]
        norm_num
      linarith
    have hCoef : (24 : ℝ) ≤ 8 ^ 2 * (Real.sqrt 2)⁻¹ := by
      have hinv : (1 / 2 : ℝ) < (Real.sqrt 2)⁻¹ := by
        rw [one_div]; exact inv_strictAnti₀ hsqrtPos hsqrtLt2
      linarith
    have hSumNN : 0 ≤ ∑ f : Fin 4, (c f - c0) ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    calc (∑ f : {f : Fin 4 // f ∈ G.boundaryFaces}, ∑ f' ∈ Finset.univ.erase f,
            (evalPoly (boundaryTrace G.toPolytopalMesh v f) 0 -
              evalPoly (boundaryTrace G.toPolytopalMesh v f') 0) ^ 2 /
              G.centroidDist f.1 f'.1 ^ 2)
        ≤ 2 * (12 * ∑ f : Fin 4, (c f - c0) ^ 2) := hStep1.trans (by linarith)
      _ = 24 * ∑ f : Fin 4, (c f - c0) ^ 2 := by ring
      _ ≤ (8 ^ 2 * (Real.sqrt 2)⁻¹) * ∑ f : Fin 4, (c f - c0) ^ 2 :=
          mul_le_mul_of_nonneg_right hCoef hSumNN
      _ = 8 ^ 2 * ((Real.sqrt 2)⁻¹ * ∑ f : Fin 4, (c f - c0) ^ 2) := by ring
  · let L : BoundarySkeletonSpace G.toPolytopalMesh 2 0 →ₗ[ℝ] HybridSpace Unit (Fin 4) 2 0 :=
      { toFun := fun w ↦
          (fun _ ↦ constPoly 2 0 ((1 / 4 : ℝ) * ∑ f : {f : Fin 4 // f ∈ G.boundaryFaces},
              evalPoly (w f) 0),
            fun f ↦ w ⟨f, hBdMem f⟩)
        map_add' := fun u v ↦ by
          ext1 <;> ext1
          · change constPoly 2 0 ((1 / 4 : ℝ) * ∑ f, evalPoly ((u + v) f) 0) =
              constPoly 2 0 ((1 / 4 : ℝ) * ∑ f, evalPoly (u f) 0) +
                constPoly 2 0 ((1 / 4 : ℝ) * ∑ f, evalPoly (v f) 0)
            rw [← constPoly_add]; congr 1
            simp [evalPoly_add, Finset.sum_add_distrib, mul_add]
          · rfl
        map_smul' := fun r u ↦ by
          ext1 <;> ext1
          · change constPoly 2 0 ((1 / 4 : ℝ) * ∑ f, evalPoly ((r • u) f) 0) =
              r • constPoly 2 0 ((1 / 4 : ℝ) * ∑ f, evalPoly (u f) 0)
            rw [← constPoly_smul]; congr 1; simp [evalPoly_smul, ← Finset.mul_sum]; ring
          · rfl }
    refine ⟨L, ?_, fun w ↦ by ext1 f; simp [L]⟩
    intro w
    rw [← sq_le_sq₀ (discreteH1Seminorm_nonneg G _)
      (mul_nonneg (by norm_num) (discreteHhalfSeminorm_nonneg G w)),
      mul_pow, discreteH1Seminorm_sq, discreteHhalfSeminorm_sq,
      unitSquare_k0_H1SeminormSq, unitSquare_k0_HhalfSeminormSq]
    set c : Fin 4 → ℝ := fun f ↦ evalPoly (w ⟨f, hBdMem f⟩) 0
    set cAvg : ℝ := (1 / 4 : ℝ) * ∑ f : Fin 4, c f
    have hLval : evalPoly ((L w).1 ()) 0 = cAvg := by
      change evalPoly (constPoly 2 0 ((1 / 4 : ℝ) * ∑ f, evalPoly (w f) 0)) 0 = _
      rw [evalPoly_constPoly, ← Equiv.sum_comp e.symm]; rfl
    have hDiff : ∀ f : Fin 4, (c f - cAvg) ^ 2 ≤
        (1 / 4 : ℝ) * ∑ g ∈ Finset.univ.erase f, (c f - c g) ^ 2 := fun f ↦ by
      have hid : 4 * (c f - cAvg) = ∑ g : Fin 4, (c f - c g) := by
        simp only [cAvg, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul]; ring
      have hcs := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin 4)))
        (f := fun g ↦ c f - c g)
      have hsum : (∑ g : Fin 4, (c f - c g) ^ 2) =
          ∑ g ∈ Finset.univ.erase f, (c f - c g) ^ 2 := by
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ f), sub_self,
          zero_pow two_ne_zero, zero_add]
      rw [Finset.card_univ, Fintype.card_fin, ← hid, hsum] at hcs
      norm_num at hcs
      linarith [show (4 * (c f - cAvg)) ^ 2 = 16 * (c f - cAvg) ^ 2 by ring]
    have hAll : (∑ f : Fin 4, (c f - cAvg) ^ 2) ≤
        (1 / 4 : ℝ) * ∑ f : Fin 4, ∑ g ∈ Finset.univ.erase f, (c f - c g) ^ 2 := by
      rw [Finset.mul_sum]; exact Finset.sum_le_sum fun f _ ↦ hDiff f
    have hJump : (∑ f : Fin 4, ∑ g ∈ Finset.univ.erase f, (c f - c g) ^ 2) ≤
        ∑ f : {f : Fin 4 // f ∈ G.boundaryFaces}, ∑ f' ∈ Finset.univ.erase f,
          (evalPoly (w f) 0 - evalPoly (w f') 0) ^ 2 / G.centroidDist f.1 f'.1 ^ 2 := by
      rw [← Equiv.sum_comp e.symm]; refine Finset.sum_le_sum fun f _ ↦ ?_
      rw [show Finset.univ.erase (e.symm f) = (Finset.univ.erase f).map e.symm.toEmbedding by
        ext x; simp [Finset.mem_erase, e], Finset.sum_map]
      refine Finset.sum_le_sum fun f' hf' ↦ ?_
      have hne : f ≠ f' := (Finset.mem_erase.1 hf').1.symm
      have hpos : 0 < G.centroidDist f f' ^ 2 :=
        lt_of_lt_of_le (by norm_num) (unitSquare_centroidDist_sq_ge f f' hne)
      simp only [Equiv.coe_toEmbedding, e]
      exact (le_div_iff₀ hpos).mpr
        (mul_le_of_le_one_right (sq_nonneg _) (unitSquare_centroidDist_sq_le f f'))
    have hCoef : (Real.sqrt 2)⁻¹ * (1 / 4 : ℝ) ≤ 8 ^ 2 := by
      have hinvLe : (Real.sqrt 2)⁻¹ ≤ 1 := by
        rw [inv_le_one_iff₀]; right; rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by norm_num)
      linarith
    have hJumpNN : 0 ≤ ∑ f : {f : Fin 4 // f ∈ G.boundaryFaces}, ∑ f' ∈ Finset.univ.erase f,
        (evalPoly (w f) 0 - evalPoly (w f') 0) ^ 2 / G.centroidDist f.1 f'.1 ^ 2 :=
      Finset.sum_nonneg fun f _ ↦ Finset.sum_nonneg fun f' _ ↦
        div_nonneg (sq_nonneg _) (sq_nonneg _)
    calc (Real.sqrt 2)⁻¹ * ∑ f : Fin 4, (evalPoly ((L w).2 f) 0 - evalPoly ((L w).1 ()) 0) ^ 2
        = (Real.sqrt 2)⁻¹ * ∑ f : Fin 4, (c f - cAvg) ^ 2 := by rw [hLval]; rfl
      _ ≤ (Real.sqrt 2)⁻¹ * ((1 / 4 : ℝ) * ∑ f : Fin 4, ∑ g ∈ Finset.univ.erase f,
            (c f - c g) ^ 2) := mul_le_mul_of_nonneg_left hAll (inv_nonneg.mpr hsqrtPos.le)
      _ ≤ ((Real.sqrt 2)⁻¹ * (1 / 4 : ℝ)) *
            ∑ f : {f : Fin 4 // f ∈ G.boundaryFaces}, ∑ f' ∈ Finset.univ.erase f,
              (evalPoly (w f) 0 - evalPoly (w f') 0) ^ 2 / G.centroidDist f.1 f'.1 ^ 2 := by
          rw [← mul_assoc]
          exact mul_le_mul_of_nonneg_left hJump
            (mul_nonneg (inv_nonneg.mpr hsqrtPos.le) (by norm_num))
      _ ≤ 8 ^ 2 * ∑ f : {f : Fin 4 // f ∈ G.boundaryFaces}, ∑ f' ∈ Finset.univ.erase f,
            (evalPoly (w f) 0 - evalPoly (w f') 0) ^ 2 / G.centroidDist f.1 f'.1 ^ 2 :=
          mul_le_mul_of_nonneg_right hCoef hJumpNN
  · intro l f _ _
    have hcard : (G.faceAnnulus l f).card ≤ 4 :=
      (Finset.card_le_univ _).trans_eq (Fintype.card_fin 4)
    have hcast : ((G.faceAnnulus l f).card : ℝ) ≤ 4 := by exact_mod_cast hcard
    simpa using hcast.trans (by norm_num : (4 : ℝ) ≤ 8)
  · intro Fsub v hArea hMean
    have hMean' : (∑ f ∈ Fsub, ∫ x in G.faceSet f.1,
        evalPoly (boundaryTrace G.toPolytopalMesh v f) x
          ∂Measure.hausdorffMeasure (((2 : ℕ) : ℝ) - 1)) = 0 := by
      simpa only [boundaryTrace_apply] using hMean
    have hPW := boundary_poincare_wirtinger_le (d := 2) (k := 0) (by norm_num)
      (fun f _ f' _ hne ↦ unitSquare_centroidDist_pos hne)
      (fun f _ f' _ ↦ (unitSquare_centroidDist_le_one f f').trans
        (by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by norm_num)))
      (fun f _ ↦ by
        change (1 : ℝ) ≤ Real.sqrt 2
        rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by norm_num))
      Fsub (boundaryTrace G.toPolytopalMesh v) hArea hMean'
    simp only [boundaryTrace_apply] at hPW
    have hRHS_nn : 0 ≤ G.diamBoundary *
        (1 + G.diamBoundary ^ (2 - 1) / (∑ f ∈ Fsub, G.faceArea f.1)) *
        discreteHhalfSeminormSq G (boundaryTrace G.toPolytopalMesh v) :=
      mul_nonneg (mul_nonneg G.diamBoundary_pos.le
        (add_nonneg zero_le_one (div_nonneg (pow_nonneg G.diamBoundary_pos.le _) hArea.le)))
        (discreteHhalfSeminormSq_nonneg G _)
    nlinarith

/-- Scaled unit-square `k = 0` discrete trace theory witness on `μ • unitSquareSingleCellGeomMesh`
for any `μ > 0`, with constant `8` independent of `μ`. -/
theorem discreteTraceTheoryHypothesis_scaled_unitSquare_k0 {μ : ℝ} (hμ : 0 < μ) :
    DiscreteTraceTheoryHypothesis (scaledGeomMesh unitSquareSingleCellGeomMesh hμ) 0 8 :=
  discreteTraceTheoryHypothesis_unitSquareSingleCell_k0.scale (by norm_num)
    (isScaledGeomMesh_scaledGeomMesh unitSquareSingleCellGeomMesh hμ)

end UnitSquareWitness

end PaperLib.NumericalAnalysis.HybridHighOrder

end
