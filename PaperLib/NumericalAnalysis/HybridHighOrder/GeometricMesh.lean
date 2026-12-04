module

public import PaperLib.NumericalAnalysis.HybridHighOrder.GlobalSpace
public import PaperLib.NumericalAnalysis.HybridHighOrder.Mesh
public import Mathlib.Algebra.Group.Pointwise.Set.Basic
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.MeasureTheory.Measure.Hausdorff
import PaperLib.MeasureTheory.Integral.BoundedSetIntegral
import Mathlib.Algebra.GroupWithZero.Action.Pointwise.Set
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Normed.Module.Ball.Pointwise
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Geometric Polytopal Meshes, Hybrid Spaces, Local Trace Inequalities, and Homothetic Scaling

Geometric polytopal meshes in $\mathbb{R}^d$ ($d \ge 1$), quasi-uniformity
(`IsQuasiUniformRegularMesh`), local polynomial Poincaré–trace (`HasLocalPolyPoincareTrace`,
proved on 2D open rectangles in `local_poly_poincare_trace_rect2D`), hybrid/boundary skeleton
spaces, discrete $H^1$/$H^{1/2}$ seminorms, jump bounds, and homothetic scaling under standard
Lean axioms.
-/

public section
noncomputable section
open HybridHighOrder InnerProductSpace MeasureTheory Metric PaperLib.MeasureTheory Set
open scoped ENNReal Gradient Interval Pointwise RealInnerProductSpace
namespace PaperLib.NumericalAnalysis.HybridHighOrder
universe u v

/-! ### 1. Geometric Polytopal Meshes in `EuclideanSpace ℝ (Fin d)` -/

/-- Geometric realization of a polytopal mesh $\mathcal{M}_h = (\mathcal{T}_h, \mathcal{F}_h)$
partitioning a bounded domain $\Omega \subset \mathbb{R}^d$ ($d \ge 1$) with $d$-volume on cells,
$(d-1)$-Hausdorff measure on faces, and inscribed centroids. -/
structure PolytopalGeomMesh (d : ℕ) (Cell : Type u) (Face : Type v) extends
    PolytopalMesh Cell Face where
  /-- Ambient space dimension is at least $1$. -/
  dim_pos : 1 ≤ d
  /-- Ambient bounded domain $\Omega \subset \mathbb{R}^d$. -/
  domain : Set (EuclideanSpace ℝ (Fin d))
  /-- Domain boundary $\partial\Omega \subset \mathbb{R}^d$. -/
  boundary : Set (EuclideanSpace ℝ (Fin d))
  /-- Geometric subset $t \subset \Omega$ for each cell `t`. -/
  cellSet : Cell → Set (EuclideanSpace ℝ (Fin d))
  /-- Geometric subset $f \subset \mathbb{R}^d$ for each face `f`. -/
  faceSet : Face → Set (EuclideanSpace ℝ (Fin d))
  /-- Inscribed centroid $x_t \in t$ of each cell `t`. -/
  cellCentroid : Cell → EuclideanSpace ℝ (Fin d)
  /-- Inscribed centroid $x_f \in f$ of each face `f`. -/
  faceCentroid : Face → EuclideanSpace ℝ (Fin d)
  /-- Positive diameter $\mathrm{diam}(\Omega)$ of the domain. -/
  diamDomain : ℝ
  /-- Positive diameter $\mathrm{diam}(\partial\Omega)$ of the boundary. -/
  diamBoundary : ℝ
  /-- Positivity of $\mathrm{diam}(\Omega)$. -/
  diamDomain_pos : 0 < diamDomain
  /-- Positivity of $\mathrm{diam}(\partial\Omega)$. -/
  diamBoundary_pos : 0 < diamBoundary
  /-- Boundedness of the ambient domain $\Omega$. -/
  domain_isBounded : Bornology.IsBounded domain
  /-- Boundedness of the boundary $\partial\Omega$. -/
  boundary_isBounded : Bornology.IsBounded boundary
  /-- Compatibility of `diamDomain` with `Metric.diam domain`. -/
  diamDomain_eq : diamDomain = Metric.diam domain
  /-- Compatibility of `diamBoundary` with `Metric.diam boundary`. -/
  diamBoundary_eq : diamBoundary = Metric.diam boundary
  /-- Measurability of each cell subset. -/
  cellSet_measurable : ∀ t, MeasurableSet (cellSet t)
  /-- Boundedness of each cell subset. -/
  cellSet_isBounded : ∀ t, Bornology.IsBounded (cellSet t)
  /-- Pairwise a.e.-disjointness of distinct cell subsets. -/
  cellSet_disjoint : Pairwise (Function.onFun (AEDisjoint volume) cellSet)
  /-- Containment of each cell in the ambient domain. -/
  cellSet_subset : ∀ t, cellSet t ⊆ domain
  /-- Measurability of each face subset. -/
  faceSet_measurable : ∀ f, MeasurableSet (faceSet f)
  /-- Boundedness of each face subset. -/
  faceSet_isBounded : ∀ f, Bornology.IsBounded (faceSet f)
  /-- Containment of non-interior face subsets in the boundary. -/
  boundaryFaceSet_subset : ∀ f, ¬ toPolytopalMesh.isInteriorFace f → faceSet f ⊆ boundary
  /-- Each face of a cell lies in the closure of that cell. -/
  faceSet_subset_closure_cellSet : ∀ t f, f ∈ cellFaces t → faceSet f ⊆ closure (cellSet t)
  /-- Membership of each cell centroid in its cell. -/
  cellCentroid_mem : ∀ t, cellCentroid t ∈ cellSet t
  /-- Membership of each face centroid in its face. -/
  faceCentroid_mem : ∀ f, faceCentroid f ∈ faceSet f
  /-- Strictly positive real $d$-volume of each cell. -/
  cellVol_pos : ∀ t, 0 < volume.real (cellSet t)
  /-- Finiteness of Lebesgue measure on each cell. -/
  cellVol_ne_top : ∀ t, volume (cellSet t) ≠ ⊤
  /-- Strictly positive real $(d-1)$-Hausdorff measure of each face. -/
  faceArea_pos : ∀ f, 0 < (Measure.hausdorffMeasure (d - 1)).real (faceSet f)
  /-- Finiteness of $(d-1)$-Hausdorff measure on each face. -/
  faceArea_ne_top : ∀ f, Measure.hausdorffMeasure (d - 1) (faceSet f) ≠ ⊤

namespace PolytopalGeomMesh
section GeomAccessors
variable {d : ℕ} {Cell : Type u} {Face : Type v} (G : PolytopalGeomMesh d Cell Face)
/-- $d$-dimensional Lebesgue measure $|t|_d$ of cell `t`. -/
def cellVol (t : Cell) : ℝ := volume.real (G.cellSet t)
theorem cellVol_def (t : Cell) : G.cellVol t = volume.real (G.cellSet t) := by simp [cellVol]
theorem cellVol_pos' (t : Cell) : 0 < G.cellVol t := by simpa [cellVol_def] using G.cellVol_pos t
/-- $(d-1)$-dimensional Hausdorff measure $|f|_{d-1}$ of face `f`. -/
def faceArea (f : Face) : ℝ := (Measure.hausdorffMeasure (d - 1)).real (G.faceSet f)
theorem faceArea_def (f : Face) :
    G.faceArea f = (Measure.hausdorffMeasure (d - 1)).real (G.faceSet f) := by simp [faceArea]
theorem faceArea_pos' (f : Face) : 0 < G.faceArea f := by
  simpa [faceArea_def] using G.faceArea_pos f
/-- Euclidean distance $|x_f - x_{f'}|$ between the centroids of faces `f` and `f'`. -/
def centroidDist (f f' : Face) : ℝ := ‖G.faceCentroid f - G.faceCentroid f'‖
theorem centroidDist_def (f f' : Face) :
    G.centroidDist f f' = ‖G.faceCentroid f - G.faceCentroid f'‖ := by simp [centroidDist]
@[simp] theorem centroidDist_self (f : Face) : G.centroidDist f f = 0 := by simp [centroidDist_def]
theorem centroidDist_comm (f f' : Face) : G.centroidDist f f' = G.centroidDist f' f := by
  simp [centroidDist_def, norm_sub_rev]
theorem centroidDist_nonneg (f f' : Face) : 0 ≤ G.centroidDist f f' := by simp [centroidDist_def]
/-- Euclidean distance $|x_f - x_t|$ between face centroid `x_f` and cell centroid `x_t`. -/
def cellFaceCentroidDist (f : Face) (t : Cell) : ℝ := ‖G.faceCentroid f - G.cellCentroid t‖
theorem cellFaceCentroidDist_def (f : Face) (t : Cell) :
    G.cellFaceCentroidDist f t = ‖G.faceCentroid f - G.cellCentroid t‖ := by
  simp [cellFaceCentroidDist]
/-- Distance between any two points of `G.domain` is at most `G.diamDomain`. -/
theorem dist_le_diamDomain {x y : EuclideanSpace ℝ (Fin d)} (hx : x ∈ G.domain)
    (hy : y ∈ G.domain) : ‖x - y‖ ≤ G.diamDomain := by
  rw [G.diamDomain_eq, ← dist_eq_norm]
  exact Metric.dist_le_diam_of_mem G.domain_isBounded hx hy
/-- Distance between any two points of `G.boundary` is at most `G.diamBoundary`. -/
theorem dist_le_diamBoundary {x y : EuclideanSpace ℝ (Fin d)} (hx : x ∈ G.boundary)
    (hy : y ∈ G.boundary) : ‖x - y‖ ≤ G.diamBoundary := by
  rw [G.diamBoundary_eq, ← dist_eq_norm]
  exact Metric.dist_le_diam_of_mem G.boundary_isBounded hx hy
/-- Centroid distance between any two boundary faces is at most `G.diamBoundary`. -/
theorem centroidDist_le_diamBoundary [Fintype Face] [DecidableEq Face] {f f' : Face}
    (hf : f ∈ G.boundaryFaces) (hf' : f' ∈ G.boundaryFaces) :
    G.centroidDist f f' ≤ G.diamBoundary := by
  have h1 : G.faceCentroid f ∈ G.boundary :=
    G.boundaryFaceSet_subset f ((G.toPolytopalMesh.mem_boundaryFaces_iff).mp hf)
      (G.faceCentroid_mem f)
  have h2 : G.faceCentroid f' ∈ G.boundary :=
    G.boundaryFaceSet_subset f' ((G.toPolytopalMesh.mem_boundaryFaces_iff).mp hf')
      (G.faceCentroid_mem f')
  exact G.dist_le_diamBoundary h1 h2
end GeomAccessors
/-- Lebesgue volume-packing bound for pairwise a.e.-disjoint measurable subsets `A i ⊆ B`. -/
theorem card_le_of_pairwise_aeDisjoint_subset_measure {d : ℕ} {ι : Type*} (S : Finset ι)
    (A : ι → Set (EuclideanSpace ℝ (Fin d))) (B : Set (EuclideanSpace ℝ (Fin d)))
    (hMeas : ∀ i ∈ S, MeasurableSet (A i))
    (hDisj : (S : Set ι).Pairwise (Function.onFun (AEDisjoint volume) A))
    (hSub : ∀ i ∈ S, A i ⊆ B) (hBFin : volume B ≠ ⊤) {v0 : ℝ} (hv0 : 0 < v0)
    (hVol : ∀ i ∈ S, v0 ≤ volume.real (A i)) : (S.card : ℝ) ≤ volume.real B / v0 := by
  have hFin : ∀ i ∈ S, volume (A i) ≠ ⊤ :=
    fun _ hi ↦ ne_top_of_le_ne_top hBFin (measure_mono (hSub _ hi))
  have hSum : ∑ i ∈ S, volume.real (A i) ≤ volume.real B := by
    simp only [Measure.real, ← ENNReal.toReal_sum hFin]; refine ENNReal.toReal_mono hBFin ?_
    rw [← measure_biUnion_finset₀ hDisj fun i hi ↦ (hMeas i hi).nullMeasurableSet]
    exact measure_mono (Set.iUnion₂_subset hSub)
  exact (le_div_iff₀ hv0).mpr (((by simp : (S.card : ℝ) * v0 = ∑ _i ∈ S, v0).trans_le
    (Finset.sum_le_sum hVol)).trans hSum)
end PolytopalGeomMesh

/-! ### 2. Hybrid Polynomial Spaces, Constant Polynomials, Trace, and Means -/

/-- Fine hybrid polynomial space $\widehat{\underline{U}}_h = U_h \times \widehat{U}_h^\partial$. -/
abbrev HybridSpace (Cell : Type u) (Face : Type v) (d k : ℕ) :=
  (Cell → polySpace d k) × (Face → polySpace d k)
/-- Boundary skeleton polynomial space $\widehat{U}_h^{\partial,\mathrm{bd}}$. -/
abbrev BoundarySkeletonSpace {Cell : Type u} {Face : Type v} [Fintype Face] [DecidableEq Face]
    (M : PolytopalMesh Cell Face) (d k : ℕ) := {f : Face // f ∈ M.boundaryFaces} → polySpace d k

section HybridEvalAndMeans
variable {d k : ℕ} {Cell : Type u} {Face : Type v}
/-- Pointwise evaluation of $p \in \mathbb{P}_k(\mathbb{R}^d)$ on `EuclideanSpace ℝ (Fin d)`. -/
def evalPoly (p : polySpace d k) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  MvPolynomial.eval (fun i ↦ x i) p.1
theorem evalPoly_def (p : polySpace d k) (x : EuclideanSpace ℝ (Fin d)) :
    evalPoly p x = MvPolynomial.eval (fun i ↦ x i) p.1 := by simp [evalPoly]
@[simp] theorem evalPoly_zero (x : EuclideanSpace ℝ (Fin d)) :
    evalPoly (0 : polySpace d k) x = 0 := by simp [evalPoly_def]
@[simp] theorem evalPoly_add (p q : polySpace d k) (x : EuclideanSpace ℝ (Fin d)) :
    evalPoly (p + q) x = evalPoly p x + evalPoly q x := by simp [evalPoly_def]
@[simp] theorem evalPoly_sub (p q : polySpace d k) (x : EuclideanSpace ℝ (Fin d)) :
    evalPoly (p - q) x = evalPoly p x - evalPoly q x := by simp [evalPoly_def]
@[simp] theorem evalPoly_smul (c : ℝ) (p : polySpace d k) (x : EuclideanSpace ℝ (Fin d)) :
    evalPoly (c • p) x = c * evalPoly p x := by simp [evalPoly_def]
/-- Linear map evaluating $p \in \mathbb{P}_k(\mathbb{R}^d)$ as a real-valued function. -/
def evalPolyLM (d k : ℕ) : polySpace d k →ₗ[ℝ] (EuclideanSpace ℝ (Fin d) → ℝ) where
  toFun := evalPoly; map_add' p q := funext (evalPoly_add p q)
  map_smul' c p := funext (evalPoly_smul c p)
@[simp, grind =] theorem evalPolyLM_apply (p : polySpace d k) (x : EuclideanSpace ℝ (Fin d)) :
    evalPolyLM d k p x = evalPoly p x := by rfl
private lemma contDiff_mvPolynomial_eval (q : MvPolynomial (Fin d) ℝ) :
    ContDiff ℝ 1 fun x : EuclideanSpace ℝ (Fin d) ↦ MvPolynomial.eval (fun i ↦ x i) q := by
  classical
  induction q using MvPolynomial.induction_on' with
  | add f g hf hg => simpa [map_add] using hf.add hg
  | monomial n a =>
    have hp : ContDiff ℝ 1 fun x : EuclideanSpace ℝ (Fin d) ↦ ∏ i : Fin d, (x i) ^ n i := by
      induction (Finset.univ : Finset (Fin d)) using Finset.induction_on with
      | empty => simpa using contDiff_const
      | @insert i s hi ih =>
        simp_rw [Finset.prod_insert hi]
        exact ((PiLp.proj 2 (fun _ : Fin d ↦ ℝ) i).contDiff.pow (n i)).mul ih
    simpa [MvPolynomial.eval_monomial, smul_eq_mul] using hp.const_smul a
theorem contDiff_evalPoly (p : polySpace d k) : ContDiff ℝ 1 (evalPoly p) := by
  rw [show evalPoly p = fun x ↦ MvPolynomial.eval (fun i ↦ x i) p.1 from funext (evalPoly_def p)]
  exact contDiff_mvPolynomial_eval p.1
theorem continuous_evalPoly (p : polySpace d k) : Continuous (evalPoly p) :=
  (contDiff_evalPoly p).continuous
theorem differentiable_evalPoly (p : polySpace d k) : Differentiable ℝ (evalPoly p) :=
  (contDiff_evalPoly p).differentiable one_ne_zero
theorem C_mem_polySpace (d k : ℕ) (c : ℝ) : MvPolynomial.C c ∈ polySpace d k := by
  rw [mem_polySpace_iff, MvPolynomial.totalDegree_C]; exact Nat.zero_le k
/-- Constant polynomial $c \in \mathbb{P}_k(\mathbb{R}^d)$. -/
def constPoly (d k : ℕ) (c : ℝ) : polySpace d k := ⟨MvPolynomial.C c, C_mem_polySpace d k c⟩
theorem constPoly_def (d k : ℕ) (c : ℝ) : (constPoly d k c).1 = MvPolynomial.C c := by
  simp [constPoly]
@[simp] theorem evalPoly_constPoly (d k : ℕ) (c : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    evalPoly (constPoly d k c) x = c := by simp [evalPoly_def, constPoly_def]
@[simp] theorem constPoly_zero (d k : ℕ) : constPoly d k 0 = 0 := by ext1; simp [constPoly_def]
/-- Constant hybrid function with value `c` on every cell and face. -/
def constHybrid (Cell : Type u) (Face : Type v) (d k : ℕ) (c : ℝ) : HybridSpace Cell Face d k :=
  (fun _ ↦ constPoly d k c, fun _ ↦ constPoly d k c)
theorem constHybrid_def (Cell : Type u) (Face : Type v) (d k : ℕ) (c : ℝ) :
    constHybrid Cell Face d k c = (fun _ ↦ constPoly d k c, fun _ ↦ constPoly d k c) := by
  simp [constHybrid]
@[simp] theorem constHybrid_fst (Cell : Type u) (Face : Type v) (d k : ℕ) (c : ℝ) (t : Cell) :
    (constHybrid Cell Face d k c).1 t = constPoly d k c := by simp [constHybrid_def]
@[simp] theorem constHybrid_snd (Cell : Type u) (Face : Type v) (d k : ℕ) (c : ℝ) (f : Face) :
    (constHybrid Cell Face d k c).2 f = constPoly d k c := by simp [constHybrid_def]
/-- Trace operator restricting $\underline{v}_h$ to boundary faces. -/
def boundaryTrace (M : PolytopalMesh Cell Face) [Fintype Face] [DecidableEq Face] :
    HybridSpace Cell Face d k →ₗ[ℝ] BoundarySkeletonSpace M d k where
  toFun v f := v.2 f.1; map_add' _ _ := rfl; map_smul' _ _ := rfl
@[simp, grind =] theorem boundaryTrace_apply (M : PolytopalMesh Cell Face) [Fintype Face]
    [DecidableEq Face] (v : HybridSpace Cell Face d k) (f : {f : Face // f ∈ M.boundaryFaces}) :
    boundaryTrace M v f = v.2 f.1 := by rfl
/-- Face mean value $\overline{p}_f = \frac{1}{|f|_{d-1}} \int_f p \, d\mathcal{H}^{d-1}$. -/
def faceMean (G : PolytopalGeomMesh d Cell Face) (f : Face) (p : polySpace d k) : ℝ :=
  (G.faceArea f)⁻¹ * ∫ x in G.faceSet f, evalPoly p x ∂Measure.hausdorffMeasure (d - 1)
theorem faceMean_def (G : PolytopalGeomMesh d Cell Face) (f : Face) (p : polySpace d k) :
    faceMean G f p = (G.faceArea f)⁻¹ *
      ∫ x in G.faceSet f, evalPoly p x ∂Measure.hausdorffMeasure (d - 1) := by simp [faceMean]
@[simp] theorem faceMean_zero (G : PolytopalGeomMesh d Cell Face) (f : Face) :
    faceMean G f (0 : polySpace d k) = 0 := by simp [faceMean_def]
/-- Cell mean value $\overline{p}_t = \frac{1}{|t|_d} \int_t p \, dx$. -/
def cellMean (G : PolytopalGeomMesh d Cell Face) (t : Cell) (p : polySpace d k) : ℝ :=
  (G.cellVol t)⁻¹ * ∫ x in G.cellSet t, evalPoly p x
theorem cellMean_def (G : PolytopalGeomMesh d Cell Face) (t : Cell) (p : polySpace d k) :
    cellMean G t p = (G.cellVol t)⁻¹ * ∫ x in G.cellSet t, evalPoly p x := by simp [cellMean]
@[simp] theorem cellMean_zero (G : PolytopalGeomMesh d Cell Face) (t : Cell) :
    cellMean G t (0 : polySpace d k) = 0 := by simp [cellMean_def]
end HybridEvalAndMeans

/-! ### 3. Quasi-Uniform Mesh Regularity and Local Polynomial Poincaré–Trace -/

section RegularityAndTrace

/-- Pure geometric mesh regularity and quasi-uniformity (`IsShapeRegular ρ⁻¹`, $h \le \rho h_t$,
$h \le \mathrm{diam}(\Omega)$, face count, volume/area bounds, geometric cell/face diameters). -/
structure IsQuasiUniformRegularMesh {d : ℕ} {Cell : Type u} {Face : Type v}
    [Fintype Cell] [Nonempty Cell] [Fintype Face] [DecidableEq Face]
    (G : PolytopalGeomMesh d Cell Face) (ρ cGeom : ℝ) : Prop where
  /-- Positivity of the regularity constant $\rho$. -/
  rho_pos : 0 < ρ
  /-- Positivity of the geometric constant $c_{\mathrm{geom}}$. -/
  cGeom_pos : 0 < cGeom
  /-- Upper bound $c_{\mathrm{geom}} \le 1$. -/
  cGeom_le_one : cGeom ≤ 1
  /-- Conforming partition condition. -/
  isConformingPartition : G.IsConformingPartition
  /-- Shape regularity with constant $\rho^{-1}$. -/
  isShapeRegular : G.IsShapeRegular ρ⁻¹
  /-- Quasi-uniformity $h \le \rho h_t$. -/
  quasiUniform : ∀ t : Cell, G.meshSize ≤ ρ * G.cellDiam t
  /-- Mesh size bounded by domain diameter $h \le \mathrm{diam}(\Omega)$. -/
  meshSize_le_diamDomain : G.meshSize ≤ G.diamDomain
  /-- Uniform bound on faces per cell $\#\mathcal{F}_t \le c_{\mathrm{geom}}^{-1}$. -/
  card_cellFaces_le : ∀ t : Cell, ((G.cellFaces t).card : ℝ) ≤ cGeom⁻¹
  /-- Lower bound on cell volume $c_{\mathrm{geom}} h^d \le |t|_d$. -/
  cellVol_ge : ∀ t : Cell, cGeom * G.meshSize ^ d ≤ G.cellVol t
  /-- Upper bound on cell volume $|t|_d \le c_{\mathrm{geom}}^{-1} h^d$. -/
  cellVol_le : ∀ t : Cell, G.cellVol t ≤ cGeom⁻¹ * G.meshSize ^ d
  /-- Lower bound on face area $c_{\mathrm{geom}} h^{d-1} \le |f|_{d-1}$. -/
  faceArea_ge : ∀ f : Face, cGeom * G.meshSize ^ (d - 1) ≤ G.faceArea f
  /-- Upper bound on face area $|f|_{d-1} \le c_{\mathrm{geom}}^{-1} h^{d-1}$. -/
  faceArea_le : ∀ f : Face, G.faceArea f ≤ cGeom⁻¹ * G.meshSize ^ (d - 1)
  /-- Geometric cell diameter bound $\|x - y\| \le h_t$ for $x, y \in t$. -/
  cellSet_diam_le : ∀ t : Cell, ∀ {x y : EuclideanSpace ℝ (Fin d)},
    x ∈ G.cellSet t → y ∈ G.cellSet t → ‖x - y‖ ≤ G.cellDiam t
  /-- Geometric face diameter bound $\|x - y\| \le h_f$ for $x, y \in f$. -/
  faceSet_diam_le : ∀ f : Face, ∀ {x y : EuclideanSpace ℝ (Fin d)},
    x ∈ G.faceSet f → y ∈ G.faceSet f → ‖x - y‖ ≤ G.faceDiam f

namespace IsQuasiUniformRegularMesh
variable {d : ℕ} {Cell : Type u} {Face : Type v}
  [Fintype Cell] [Nonempty Cell] [Fintype Face] [DecidableEq Face]
  {G : PolytopalGeomMesh d Cell Face} {ρ cGeom : ℝ}
theorem one_le_rho (h : IsQuasiUniformRegularMesh G ρ cGeom) : 1 ≤ ρ := by
  let t : Cell := Classical.arbitrary Cell
  nlinarith [G.cellDiam_le_meshSize t, h.quasiUniform t, G.cellDiam_pos t]
theorem one_le_inv_cGeom (h : IsQuasiUniformRegularMesh G ρ cGeom) : 1 ≤ cGeom⁻¹ :=
  (one_le_inv₀ h.cGeom_pos).mpr h.cGeom_le_one
end IsQuasiUniformRegularMesh

/-- Local cell polynomial Poincaré–trace inequality with constant `cLoc > 0`:
$\|p - \overline{p}_t\|_{L^2(f)}^2 \le c_{\mathrm{Loc}} h_t \|\nabla p\|_{L^2(t)}^2$. -/
structure HasLocalPolyPoincareTrace {d : ℕ} {Cell : Type u} {Face : Type v}
    (G : PolytopalGeomMesh d Cell Face) (cLoc : ℝ) : Prop where
  /-- Positivity of the local Poincaré–trace constant $c_{\mathrm{Loc}}$. -/
  pos : 0 < cLoc
  /-- Local cell-to-face polynomial Poincaré–trace bound. -/
  trace_le : ∀ (k : ℕ) {t : Cell} {f : Face}, f ∈ G.cellFaces t → ∀ p : polySpace d k,
    ∫ x in G.faceSet f, (evalPoly p x - cellMean G t p) ^ 2 ∂Measure.hausdorffMeasure (d - 1) ≤
      cLoc * G.cellDiam t * ∫ x in G.cellSet t, ‖∇ (evalPoly p) x‖ ^ 2

end RegularityAndTrace

/-! ### 4. Local Polynomial Poincaré–Trace on Arbitrary 2D Rectangles -/

section Rect2DPoincareTrace
/-- Open 2D rectangle $(a_0, b_0) \times (a_1, b_1) \subset \mathbb{R}^2$. -/
def rect2D (a₀ b₀ a₁ b₁ : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | a₀ < x 0 ∧ x 0 < b₀ ∧ a₁ < x 1 ∧ x 1 < b₁}
theorem rect2D_def (a₀ b₀ a₁ b₁ : ℝ) :
    rect2D a₀ b₀ a₁ b₁ = {x | a₀ < x 0 ∧ x 0 < b₀ ∧ a₁ < x 1 ∧ x 1 < b₁} := by simp [rect2D]
@[grind =] theorem mem_rect2D_iff {a₀ b₀ a₁ b₁ : ℝ} {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ rect2D a₀ b₀ a₁ b₁ ↔ a₀ < x 0 ∧ x 0 < b₀ ∧ a₁ < x 1 ∧ x 1 < b₁ := by simp [rect2D_def]
/-- Openness of the 2D coordinate rectangle $(a_0, b_0) \times (a_1, b_1)$. -/
theorem isOpen_rect2D (a₀ b₀ a₁ b₁ : ℝ) : IsOpen (rect2D a₀ b₀ a₁ b₁) := by
  have h0 : Continuous fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0 :=
    PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0
  have h1 : Continuous fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1 :=
    PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1
  exact (isOpen_lt continuous_const h0).inter
    ((isOpen_lt h0 continuous_const).inter
      ((isOpen_lt continuous_const h1).inter (isOpen_lt h1 continuous_const)))
theorem measurableSet_rect2D (a₀ b₀ a₁ b₁ : ℝ) : MeasurableSet (rect2D a₀ b₀ a₁ b₁) :=
  (isOpen_rect2D a₀ b₀ a₁ b₁).measurableSet
theorem volume_rect2D {a₀ b₀ a₁ b₁ : ℝ} (h0 : a₀ ≤ b₀) (h1 : a₁ ≤ b₁) :
    volume.real (rect2D a₀ b₀ a₁ b₁) = (b₀ - a₀) * (b₁ - a₁) := by
  let iv : Fin 2 → Set ℝ := ![Ioo a₀ b₀, Ioo a₁ b₁]
  have hpi : rect2D a₀ b₀ a₁ b₁ = (WithLp.ofLp : _ → Fin 2 → ℝ) ⁻¹' (univ.pi iv) := by
    ext x; simp only [mem_rect2D_iff, mem_preimage, mem_univ_pi, Fin.forall_fin_two, iv,
      Matrix.cons_val_zero, Matrix.cons_val_one, mem_Ioo]; tauto
  rw [Measure.real, hpi, (PiLp.volume_preserving_ofLp (Fin 2)).measure_preimage
    (MeasurableSet.univ_pi fun i ↦ by fin_cases i <;> exact measurableSet_Ioo).nullMeasurableSet,
    volume_pi_pi, Fin.prod_univ_two]
  simp [iv, Real.volume_Ioo, ← ENNReal.ofReal_mul (sub_nonneg.mpr h0),
    ENNReal.toReal_ofReal (mul_nonneg (sub_nonneg.mpr h0) (sub_nonneg.mpr h1))]
/-- Vertical segment $\{\xi_0\} \times [a_1, b_1] \subset \mathbb{R}^2$. -/
def rect2DVertFace (ξ₀ a₁ b₁ : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | x 0 = ξ₀ ∧ a₁ ≤ x 1 ∧ x 1 ≤ b₁}
theorem rect2DVertFace_def (ξ₀ a₁ b₁ : ℝ) :
    rect2DVertFace ξ₀ a₁ b₁ = {x | x 0 = ξ₀ ∧ a₁ ≤ x 1 ∧ x 1 ≤ b₁} := by simp [rect2DVertFace]
/-- Horizontal segment $[a_0, b_0] \times \{\xi_1\} \subset \mathbb{R}^2$. -/
def rect2DHorizFace (a₀ b₀ ξ₁ : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | a₀ ≤ x 0 ∧ x 0 ≤ b₀ ∧ x 1 = ξ₁}
theorem rect2DHorizFace_def (a₀ b₀ ξ₁ : ℝ) :
    rect2DHorizFace a₀ b₀ ξ₁ = {x | a₀ ≤ x 0 ∧ x 0 ≤ b₀ ∧ x 1 = ξ₁} := by simp [rect2DHorizFace]
private def mkPt2 (x y : ℝ) : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![x, y]
private lemma continuous_mkPt2 : Continuous fun p : ℝ × ℝ ↦ mkPt2 p.1 p.2 := by
  rw [show (fun p : ℝ × ℝ ↦ mkPt2 p.1 p.2) = fun p ↦ p.1 • EuclideanSpace.single 0 1 +
    p.2 • EuclideanSpace.single 1 1 from
    funext fun p ↦ (by ext i; fin_cases i <;> simp [mkPt2])]
  exact (continuous_fst.smul continuous_const).add (continuous_snd.smul continuous_const)
private lemma isometry_mkPt2_vert (x : ℝ) : Isometry fun t : ℝ ↦ mkPt2 x t :=
  Isometry.of_dist_eq fun _ _ ↦ by
    simp [dist_eq_norm, EuclideanSpace.norm_eq, Fin.sum_univ_two, mkPt2, Real.sqrt_sq_eq_abs]
private lemma isometry_mkPt2_horiz (y : ℝ) : Isometry fun t : ℝ ↦ mkPt2 t y :=
  Isometry.of_dist_eq fun _ _ ↦ by
    simp [dist_eq_norm, EuclideanSpace.norm_eq, Fin.sum_univ_two, mkPt2, Real.sqrt_sq_eq_abs]
private lemma setIntegral_isometry_image {emb : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hiso : Isometry emb) (s : Set ℝ) (g : EuclideanSpace ℝ (Fin 2) → ℝ) :
    (∫ x in emb '' s, g x ∂Measure.hausdorffMeasure 1) = ∫ t in s, g (emb t) := by
  have hemb := hiso.isClosedEmbedding.measurableEmbedding
  have hmap : Measure.map emb volume = (Measure.hausdorffMeasure (1 : ℝ)).restrict (range emb) :=
    Measure.ext fun t ht ↦ by rw [Measure.map_apply hemb.measurable ht, Measure.restrict_apply ht,
      ← image_preimage_eq_inter_range, hiso.hausdorffMeasure_image (Or.inl (by norm_num)),
      hausdorffMeasure_real]
  have hpre := (⟨hemb.measurable, rfl⟩ : MeasurePreserving emb volume
    (Measure.map emb volume)).setIntegral_preimage_emb hemb g (emb '' s)
  rw [hiso.injective.preimage_image, hmap,
    Measure.restrict_restrict_of_subset (image_subset_range emb s)] at hpre; exact hpre.symm
private lemma integrableOn_prod_Ioo {a b c d : ℝ} {F : ℝ × ℝ → ℝ} (hF : Continuous F) :
    IntegrableOn F (Ioo a b ×ˢ Ioo c d) volume :=
  integrableOn_of_continuous_isBounded (measurableSet_Ioo.prod measurableSet_Ioo)
    ((isBounded_Ioo a b).prod (isBounded_Ioo c d))
    ((isBounded_Ioo a b).prod (isBounded_Ioo c d)).measure_lt_top.ne hF
private lemma setIntegral_rect2D_fubini {a₀ b₀ a₁ b₁ : ℝ} {g : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hg : Continuous g) :
    (∫ x in rect2D a₀ b₀ a₁ b₁, g x) = ∫ s in Ioo a₀ b₀, ∫ t in Ioo a₁ b₁, g (mkPt2 s t) := by
  let e : EuclideanSpace ℝ (Fin 2) ≃ᵐ ℝ × ℝ :=
    { toEquiv := ⟨fun x ↦ (x 0, x 1), fun p ↦ mkPt2 p.1 p.2,
        fun x ↦ by ext i; fin_cases i <;> rfl, fun ⟨_, _⟩ ↦ rfl⟩
      measurable_toFun := ((PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0).prodMk
        (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1)).measurable
      measurable_invFun := continuous_mkPt2.measurable }
  have hmp : MeasurePreserving e volume volume := by
    have hc := (volume_preserving_finTwoArrow ℝ).comp (PiLp.volume_preserving_ofLp (Fin 2))
    rwa [show (MeasurableEquiv.finTwoArrow ∘ WithLp.ofLp : EuclideanSpace ℝ (Fin 2) → ℝ × ℝ) = e
      from funext fun _ ↦ rfl] at hc
  have hpre : e.symm ⁻¹' (rect2D a₀ b₀ a₁ b₁) = Ioo a₀ b₀ ×ˢ Ioo a₁ b₁ := by
    ext p; simp [mem_preimage, mem_prod, mem_Ioo, mem_rect2D_iff, e, mkPt2, and_assoc]
  rw [← hmp.symm.setIntegral_preimage_emb e.symm.measurableEmbedding g (rect2D a₀ b₀ a₁ b₁), hpre]
  simp_rw [show ∀ p : ℝ × ℝ, e.symm p = mkPt2 p.1 p.2 from fun ⟨_, _⟩ ↦ rfl]
  have hint := integrableOn_prod_Ioo (a := a₀) (b := b₀) (c := a₁) (d := b₁)
    (hg.comp continuous_mkPt2)
  rw [Measure.volume_eq_prod] at hint ⊢
  exact setIntegral_prod _ hint
private lemma hasDerivAt_evalPoly_fst {k : ℕ} (p : polySpace 2 k) (x y : ℝ) :
    HasDerivAt (fun s ↦ evalPoly p (mkPt2 s y))
      (fderiv ℝ (evalPoly p) (mkPt2 x y) (EuclideanSpace.single 0 1)) x := by
  have h : (fun s : ℝ ↦ mkPt2 s y) = fun s ↦ mkPt2 0 y + s • EuclideanSpace.single 0 1 := by
    ext s j; fin_cases j <;> simp [mkPt2]
  have hd : HasDerivAt (fun s ↦ mkPt2 s y) (EuclideanSpace.single 0 1) x := by
    rw [h]; simpa using ((hasDerivAt_id x).smul_const
      (EuclideanSpace.single (𝕜 := ℝ) (0 : Fin 2) 1)).const_add (mkPt2 0 y)
  exact (differentiable_evalPoly p (mkPt2 x y)).hasFDerivAt.comp_hasDerivAt x hd
private lemma hasDerivAt_evalPoly_snd {k : ℕ} (p : polySpace 2 k) (x y : ℝ) :
    HasDerivAt (fun t ↦ evalPoly p (mkPt2 x t))
      (fderiv ℝ (evalPoly p) (mkPt2 x y) (EuclideanSpace.single 1 1)) y := by
  have h : (fun t : ℝ ↦ mkPt2 x t) = fun t ↦ mkPt2 x 0 + t • EuclideanSpace.single 1 1 := by
    ext t j; fin_cases j <;> simp [mkPt2]
  have hd : HasDerivAt (fun t ↦ mkPt2 x t) (EuclideanSpace.single 1 1) y := by
    rw [h]; simpa using ((hasDerivAt_id y).smul_const
      (EuclideanSpace.single (𝕜 := ℝ) (1 : Fin 2) 1)).const_add (mkPt2 x 0)
  exact (differentiable_evalPoly p (mkPt2 x y)).hasFDerivAt.comp_hasDerivAt y hd
private lemma continuous_fderiv_evalPoly_single {k : ℕ} (p : polySpace 2 k) (i : Fin 2) :
    Continuous fun z : EuclideanSpace ℝ (Fin 2) ↦
      fderiv ℝ (evalPoly p) z (EuclideanSpace.single i 1) :=
  ((contDiff_evalPoly p).continuous_fderiv one_ne_zero).clm_apply continuous_const
private lemma partial_sq_sum_eq_norm_gradient_sq {k : ℕ} (p : polySpace 2 k)
    (z : EuclideanSpace ℝ (Fin 2)) : (fderiv ℝ (evalPoly p) z (EuclideanSpace.single 0 1)) ^ 2 +
      (fderiv ℝ (evalPoly p) z (EuclideanSpace.single 1 1)) ^ 2 = ‖∇ (evalPoly p) z‖ ^ 2 := by
  let b := EuclideanSpace.basisFun (Fin 2) ℝ
  have hcoord : ∀ i : Fin 2, fderiv ℝ (evalPoly p) z (EuclideanSpace.single i 1) =
      (∇ (evalPoly p) z).ofLp i := fun i ↦ by
    have hbi : b i = EuclideanSpace.single i 1 := by ext j; fin_cases i <;> fin_cases j <;> simp [b]
    rw [← hbi, ← EuclideanSpace.basisFun_repr, OrthonormalBasis.repr_apply_apply, real_inner_comm]
    dsimp only [gradient]; rw [toDual_symm_apply]
  rw [hcoord 0, hcoord 1, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp
private lemma continuous_setIntegral_Ioo {a b : ℝ} (hab : a ≤ b) {F : ℝ → ℝ → ℝ}
    (hF : Continuous fun q : ℝ × ℝ ↦ F q.1 q.2) : Continuous fun s ↦ ∫ t in Ioo a b, F s t := by
  simp_rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hab]
  exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hF a b
private lemma iOn_Ioo {a b : ℝ} {f : ℝ → ℝ} (hf : Continuous f) :
    IntegrableOn f (Ioo a b) volume := hf.integrableOn_Icc.mono_set Ioo_subset_Icc_self
private lemma integral_Ioo_swap_continuous {a b c d : ℝ} {F : ℝ → ℝ → ℝ}
    (hF : Continuous fun q : ℝ × ℝ ↦ F q.1 q.2) :
    (∫ s in Ioo a b, ∫ t in Ioo c d, F s t) = ∫ t in Ioo c d, ∫ s in Ioo a b, F s t :=
  integral_integral_swap <| by
    rw [Measure.prod_restrict, ← Measure.volume_eq_prod]; exact integrableOn_prod_Ioo hF
private lemma setIntegral_Ioo_const {a b : ℝ} (hab : a ≤ b) (c : ℝ) :
    (∫ _ in Ioo a b, c) = (b - a) * c := by
  rw [setIntegral_const, Measure.real, Real.volume_Ioo, ENNReal.toReal_ofReal (sub_nonneg.mpr hab),
    smul_eq_mul]
private lemma sq_sub_le_len_mul_setIntegral_Ioo {h h' : ℝ → ℝ} {a b t₁ t₂ : ℝ}
    (hab : a ≤ b) (ht₁ : t₁ ∈ Icc a b) (ht₂ : t₂ ∈ Icc a b)
    (hderiv : ∀ t, HasDerivAt h (h' t) t) (hcont : Continuous h') :
    (h t₁ - h t₂) ^ 2 ≤ (b - a) * ∫ t in Ioo a b, h' t ^ 2 := by
  have hsub : uIcc t₂ t₁ ⊆ uIcc a b := by rw [uIcc_of_le hab]; exact uIcc_subset_Icc ht₂ ht₁
  rw [← intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hderiv t)
    ((hcont.intervalIntegrable a b).mono_set hsub), ← integral_Ioc_eq_integral_Ioo]
  have hbox : ∀ u v, u ≤ v → u ∈ Icc a b → v ∈ Icc a b →
      (∫ t in Ioc u v, h' t) ^ 2 ≤ (b - a) * ∫ t in Ioc a b, h' t ^ 2 := fun u v huv hu hv ↦ by
    have hcs := sq_setIntegral_le_measure_mul_setIntegral_sq (s := Ioc u v) (μ := volume)
      measurableSet_Ioc (by simp) hcont (isBounded_Ioc u v)
    simp only [Measure.real, Real.volume_Ioc, ENNReal.toReal_ofReal (sub_nonneg.mpr huv)] at hcs
    exact hcs.trans (mul_le_mul (by linarith [hv.2, hu.1]) (setIntegral_mono_set
      (hcont.pow 2).integrableOn_Ioc (ae_of_all _ fun _ ↦ sq_nonneg _)
      (Ioc_subset_Ioc hu.1 hv.2).eventuallySubset) (integral_nonneg fun _ ↦ sq_nonneg _)
      (sub_nonneg.mpr hab))
  rcases le_total t₂ t₁ with hle | hle
  · rw [intervalIntegral.integral_of_le hle]; exact hbox t₂ t₁ hle ht₂ ht₁
  · rw [intervalIntegral.integral_symm, neg_sq, intervalIntegral.integral_of_le hle]
    exact hbox t₁ t₂ hle ht₁ ht₂
private lemma poincare_trace_rect_side {φ d0φ d1φ : ℝ → ℝ → ℝ} {a₀ b₀ a₁ b₁ ξ₀ : ℝ}
    (ha0lt : a₀ < b₀) (ha1lt : a₁ < b₁) (hξ₀ : ξ₀ ∈ Icc a₀ b₀)
    (hcontφ : Continuous fun q : ℝ × ℝ ↦ φ q.1 q.2)
    (hcont0 : Continuous fun q : ℝ × ℝ ↦ d0φ q.1 q.2)
    (hcont1 : Continuous fun q : ℝ × ℝ ↦ d1φ q.1 q.2)
    (hderiv0 : ∀ s y, HasDerivAt (fun r ↦ φ r y) (d0φ s y) s)
    (hderiv1 : ∀ x t, HasDerivAt (fun r ↦ φ x r) (d1φ x t) t) :
    (∫ y in Ioo a₁ b₁, (φ ξ₀ y - ((b₀ - a₀) * (b₁ - a₁))⁻¹ *
        ∫ s in Ioo a₀ b₀, ∫ t in Ioo a₁ b₁, φ s t) ^ 2) ≤
      2 * (b₀ - a₀) * (∫ s in Ioo a₀ b₀, ∫ t in Ioo a₁ b₁, d0φ s t ^ 2) +
        2 * ((b₁ - a₁) ^ 2 / (b₀ - a₀)) * (∫ s in Ioo a₀ b₀, ∫ t in Ioo a₁ b₁, d1φ s t ^ 2) := by
  set L0 := b₀ - a₀; set L1 := b₁ - a₁; let S : Set (ℝ × ℝ) := Ioo a₀ b₀ ×ˢ Ioo a₁ b₁
  have hL0 : 0 < L0 := sub_pos.mpr ha0lt; have hL1 : 0 < L1 := sub_pos.mpr ha1lt
  have hSm : MeasurableSet S := measurableSet_Ioo.prod measurableSet_Ioo
  have hSb : Bornology.IsBounded S := (isBounded_Ioo a₀ b₀).prod (isBounded_Ioo a₁ b₁)
  have hSfin : volume S ≠ ⊤ := hSb.measure_lt_top.ne
  have hSvol : volume.real S = L0 * L1 := by
    rw [Measure.real, Measure.volume_eq_prod, Measure.prod_prod, ENNReal.toReal_mul,
      Real.volume_Ioo, Real.volume_Ioo, ENNReal.toReal_ofReal hL0.le, ENNReal.toReal_ofReal hL1.le]
  set μ := (L0 * L1)⁻¹ * ∫ s in Ioo a₀ b₀, ∫ t in Ioo a₁ b₁, φ s t
  have hcx : ∀ x, Continuous (φ x) := fun x ↦ hcontφ.comp (continuous_const.prodMk continuous_id)
  have hprodInt : ∀ {F : ℝ × ℝ → ℝ}, Continuous F →
      (∫ q in S, F q) = ∫ s in Ioo a₀ b₀, ∫ t in Ioo a₁ b₁, F (s, t) := fun hF ↦ by
    have hint := integrableOn_prod_Ioo (a := a₀) (b := b₀) (c := a₁) (d := b₁) hF
    rw [Measure.volume_eq_prod] at hint ⊢; exact setIntegral_prod _ hint
  have hptBound : ∀ y ∈ Icc a₁ b₁, (φ ξ₀ y - μ) ^ 2 ≤ 2 * L0 * (∫ s in Ioo a₀ b₀, d0φ s y ^ 2) +
      2 * (L1 / L0) * ∫ u in Ioo a₀ b₀, ∫ v in Ioo a₁ b₁, d1φ u v ^ 2 := fun y hy ↦ by
    set D0 := ∫ s in Ioo a₀ b₀, d0φ s y ^ 2
    set D1 := ∫ u in Ioo a₀ b₀, ∫ v in Ioo a₁ b₁, d1φ u v ^ 2
    have hinner : ∀ u ∈ Ioo a₀ b₀, (∫ v in Ioo a₁ b₁, (φ ξ₀ y - φ u v) ^ 2) ≤
        2 * L0 * L1 * D0 + 2 * L1 ^ 2 * ∫ v in Ioo a₁ b₁, d1φ u v ^ 2 := fun u hu ↦ by
      have h1 := setIntegral_mono_on (iOn_Ioo (f := fun v ↦ (φ ξ₀ y - φ u v) ^ 2)
          (((continuous_const (y := φ ξ₀ y)).sub (hcx u)).pow 2))
        (iOn_Ioo (f := fun _ : ℝ ↦ 2 * L0 * D0 + 2 * L1 * ∫ r in Ioo a₁ b₁, d1φ u r ^ 2)
          continuous_const) measurableSet_Ioo fun v hv ↦ by
        have hd0 := sq_sub_le_len_mul_setIntegral_Ioo ha0lt.le hξ₀ (Ioo_subset_Icc_self hu)
          (fun s ↦ hderiv0 s y) (hcont0.comp (continuous_id.prodMk continuous_const))
        have hd1 := sq_sub_le_len_mul_setIntegral_Ioo ha1lt.le hy (Ioo_subset_Icc_self hv)
          (fun r ↦ hderiv1 u r) (hcont1.comp (continuous_const.prodMk continuous_id))
        linarith [sq_nonneg ((φ ξ₀ y - φ u y) - (φ u y - φ u v))]
      rw [setIntegral_Ioo_const ha1lt.le] at h1; exact h1.trans_eq (by ring)
    have hca : IntegrableOn (fun _ : ℝ ↦ 2 * L0 * L1 * D0) (Ioo a₀ b₀) volume :=
      iOn_Ioo continuous_const
    have hcb : IntegrableOn (fun u ↦ 2 * L1 ^ 2 * ∫ v in Ioo a₁ b₁, d1φ u v ^ 2)
        (Ioo a₀ b₀) volume :=
      iOn_Ioo (continuous_const.mul (continuous_setIntegral_Ioo ha1lt.le (hcont1.pow 2)))
    have hcab : IntegrableOn (fun u ↦ 2 * L0 * L1 * D0 + 2 * L1 ^ 2 * ∫ v in Ioo a₁ b₁,
        d1φ u v ^ 2) (Ioo a₀ b₀) volume := hca.add hcb
    have hcellG : (∫ u in Ioo a₀ b₀, ∫ v in Ioo a₁ b₁, (φ ξ₀ y - φ u v) ^ 2) ≤
        2 * L0 ^ 2 * L1 * D0 + 2 * L1 ^ 2 * D1 := by
      refine (setIntegral_mono_on (iOn_Ioo (continuous_setIntegral_Ioo ha1lt.le
        (((continuous_const (y := φ ξ₀ y)).sub hcontφ).pow 2))) hcab
        measurableSet_Ioo hinner).trans_eq ?_
      rw [integral_add hca hcb, setIntegral_Ioo_const ha0lt.le, integral_const_mul]; ring
    have hcS : Continuous fun q : ℝ × ℝ ↦ φ ξ₀ y - φ q.1 q.2 :=
      (continuous_const (y := φ ξ₀ y)).sub hcontφ
    have hdiff : φ ξ₀ y - μ = (L0 * L1)⁻¹ * ∫ q in S, (φ ξ₀ y - φ q.1 q.2) := by
      rw [integral_sub (integrableOn_of_continuous_isBounded hSm hSb hSfin continuous_const)
          (integrableOn_of_continuous_isBounded hSm hSb hSfin hcontφ),
        setIntegral_const, smul_eq_mul, hSvol, hprodInt hcontφ]
      dsimp only [μ]; field_simp [hL0.ne', hL1.ne']
    have hcs := sq_setIntegral_le_measure_mul_setIntegral_sq hSm hSfin hcS hSb
    rw [hSvol, hprodInt (F := fun q : ℝ × ℝ ↦ (φ ξ₀ y - φ q.1 q.2) ^ 2) (hcS.pow 2)] at hcs
    calc (φ ξ₀ y - μ) ^ 2 = ((L0 * L1) ^ 2)⁻¹ * (∫ q in S, (φ ξ₀ y - φ q.1 q.2)) ^ 2 := by
          rw [hdiff, mul_pow, inv_pow]
      _ ≤ ((L0 * L1) ^ 2)⁻¹ * ((L0 * L1) * (2 * L0 ^ 2 * L1 * D0 + 2 * L1 ^ 2 * D1)) := by
          gcongr; exact hcs.trans (mul_le_mul_of_nonneg_left hcellG (mul_pos hL0 hL1).le)
      _ = 2 * L0 * D0 + 2 * (L1 / L0) * D1 := by field_simp [hL0.ne', hL1.ne']
  set I1 := ∫ s in Ioo a₀ b₀, ∫ t in Ioo a₁ b₁, d1φ s t ^ 2
  have ho1 : IntegrableOn (fun y ↦ 2 * L0 * ∫ s in Ioo a₀ b₀, d0φ s y ^ 2) (Ioo a₁ b₁) volume :=
    iOn_Ioo (continuous_const.mul (continuous_setIntegral_Ioo ha0lt.le
      ((hcont0.pow 2).comp continuous_swap)))
  have ho2 : IntegrableOn (fun _ : ℝ ↦ 2 * (L1 / L0) * I1) (Ioo a₁ b₁) volume :=
    iOn_Ioo continuous_const
  have ho12 : IntegrableOn (fun y ↦ 2 * L0 * (∫ s in Ioo a₀ b₀, d0φ s y ^ 2) +
      2 * (L1 / L0) * I1) (Ioo a₁ b₁) volume := ho1.add ho2
  refine (setIntegral_mono_on (iOn_Ioo (((hcx ξ₀).sub (continuous_const (y := μ))).pow 2)) ho12
    measurableSet_Ioo fun y hy ↦ hptBound y (Ioo_subset_Icc_self hy)).trans_eq ?_
  rw [integral_add ho1 ho2, integral_const_mul,
    integral_Ioo_swap_continuous ((hcont0.pow 2).comp continuous_swap),
    setIntegral_Ioo_const ha1lt.le]; ring
private lemma rect2D_grad_fubini {a₀ b₀ a₁ b₁ : ℝ} (ha1lt : a₁ < b₁) {k : ℕ} (p : polySpace 2 k) :
    (∫ z in rect2D a₀ b₀ a₁ b₁, ‖∇ (evalPoly p) z‖ ^ 2) =
      (∫ s in Ioo a₀ b₀, ∫ t in Ioo a₁ b₁,
        (fderiv ℝ (evalPoly p) (mkPt2 s t) (EuclideanSpace.single 0 1)) ^ 2) +
      ∫ s in Ioo a₀ b₀, ∫ t in Ioo a₁ b₁,
        (fderiv ℝ (evalPoly p) (mkPt2 s t) (EuclideanSpace.single 1 1)) ^ 2 := by
  have hd0 := continuous_fderiv_evalPoly_single p 0
  have hd1 := continuous_fderiv_evalPoly_single p 1
  have hcontN : Continuous fun z ↦ ‖∇ (evalPoly p) z‖ ^ 2 := by
    rw [show (fun z ↦ ‖∇ (evalPoly p) z‖ ^ 2) = fun z ↦
        (fderiv ℝ (evalPoly p) z (EuclideanSpace.single 0 1)) ^ 2 +
        (fderiv ℝ (evalPoly p) z (EuclideanSpace.single 1 1)) ^ 2 from
      funext fun z ↦ (partial_sq_sum_eq_norm_gradient_sq p z).symm]
    exact (hd0.pow 2).add (hd1.pow 2)
  have hrow : ∀ s, (∫ t in Ioo a₁ b₁, ‖∇ (evalPoly p) (mkPt2 s t)‖ ^ 2) =
      (∫ t in Ioo a₁ b₁, (fderiv ℝ (evalPoly p) (mkPt2 s t) (EuclideanSpace.single 0 1)) ^ 2) +
      ∫ t in Ioo a₁ b₁, (fderiv ℝ (evalPoly p) (mkPt2 s t) (EuclideanSpace.single 1 1)) ^ 2 :=
    fun s ↦ by
      simp_rw [← partial_sq_sum_eq_norm_gradient_sq p]
      exact integral_add (iOn_Ioo ((hd0.pow 2).comp (isometry_mkPt2_vert s).continuous))
        (iOn_Ioo ((hd1.pow 2).comp (isometry_mkPt2_vert s).continuous))
  rw [setIntegral_rect2D_fubini hcontN]; simp_rw [hrow]
  exact integral_add (iOn_Ioo (continuous_setIntegral_Ioo ha1lt.le ((hd0.pow 2).comp
    continuous_mkPt2))) (iOn_Ioo (continuous_setIntegral_Ioo ha1lt.le ((hd1.pow 2).comp
    continuous_mkPt2)))
private lemma rect2D_side_coeff_le {L₀ L₁ I₀ I₁ : ℝ} (hL₀ : 0 < L₀) (hL₁ : 0 < L₁)
    (hI₀ : 0 ≤ I₀) (hI₁ : 0 ≤ I₁) : 2 * L₀ * I₀ + 2 * (L₁ ^ 2 / L₀) * I₁ ≤
      2 * ((max L₀ L₁) ^ 2 / min L₀ L₁) * (I₀ + I₁) := by
  have hmin : 0 < min L₀ L₁ := lt_min hL₀ hL₁
  have hC0 : L₀ ≤ max L₀ L₁ ^ 2 / min L₀ L₁ := (le_div_iff₀ hmin).mpr
    ((mul_le_mul_of_nonneg_left (min_le_left _ _) hL₀.le).trans
      (by rw [← sq]; gcongr; exact le_max_left _ _))
  have hC1 : L₁ ^ 2 / L₀ ≤ max L₀ L₁ ^ 2 / min L₀ L₁ :=
    div_le_div₀ (sq_nonneg _) (by gcongr; exact le_max_right _ _) hmin (min_le_left _ _)
  calc 2 * L₀ * I₀ + 2 * (L₁ ^ 2 / L₀) * I₁
      ≤ 2 * (max L₀ L₁ ^ 2 / min L₀ L₁) * I₀ + 2 * (max L₀ L₁ ^ 2 / min L₀ L₁) * I₁ := by gcongr
    _ = _ := by ring

/-- Local Poincaré–trace inequality on a vertical slice $\{\xi_0\} \times [a_1, b_1]$. -/
theorem local_poly_poincare_trace_rect2D_vert {k : ℕ} {a₀ b₀ a₁ b₁ ξ₀ : ℝ}
    (ha0 : 0 < b₀ - a₀) (ha1 : 0 < b₁ - a₁) (hξ₀ : ξ₀ ∈ Icc a₀ b₀) (p : polySpace 2 k) :
    ∫ x in rect2DVertFace ξ₀ a₁ b₁, (evalPoly p x - (volume.real (rect2D a₀ b₀ a₁ b₁))⁻¹ *
        ∫ y in rect2D a₀ b₀ a₁ b₁, evalPoly p y) ^ 2 ∂Measure.hausdorffMeasure (2 - 1) ≤
      2 * ((max (b₀ - a₀) (b₁ - a₁)) ^ 2 / min (b₀ - a₀) (b₁ - a₁)) *
        ∫ x in rect2D a₀ b₀ a₁ b₁, ‖∇ (evalPoly p) x‖ ^ 2 := by
  have ha0lt := sub_pos.mp ha0; have ha1lt := sub_pos.mp ha1
  have himg : rect2DVertFace ξ₀ a₁ b₁ = (fun t : ℝ ↦ mkPt2 ξ₀ t) '' Icc a₁ b₁ := by
    ext x; simp only [rect2DVertFace_def, mem_ofPred_eq, mem_image, mem_Icc]
    exact ⟨fun ⟨hx0, hy1, hy2⟩ ↦ ⟨x 1, ⟨hy1, hy2⟩, by ext m; fin_cases m <;> simp [mkPt2, hx0]⟩,
      fun ⟨_, ⟨ht1, ht2⟩, htEq⟩ ↦ htEq ▸ ⟨rfl, ht1, ht2⟩⟩
  rw [show (2 - 1 : ℝ) = 1 by norm_num, himg, setIntegral_isometry_image (isometry_mkPt2_vert _),
    integral_Icc_eq_integral_Ioo, volume_rect2D ha0lt.le ha1lt.le,
    setIntegral_rect2D_fubini (continuous_evalPoly p), rect2D_grad_fubini ha1lt p]
  exact (poincare_trace_rect_side ha0lt ha1lt hξ₀ ((continuous_evalPoly p).comp continuous_mkPt2)
    ((continuous_fderiv_evalPoly_single p 0).comp continuous_mkPt2)
    ((continuous_fderiv_evalPoly_single p 1).comp continuous_mkPt2)
    (hasDerivAt_evalPoly_fst p) (hasDerivAt_evalPoly_snd p)).trans (rect2D_side_coeff_le ha0 ha1
    (integral_nonneg fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _)
    (integral_nonneg fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _))

/-- Local Poincaré–trace inequality on a horizontal slice $[a_0, b_0] \times \{\xi_1\}$. -/
theorem local_poly_poincare_trace_rect2D_horiz {k : ℕ} {a₀ b₀ a₁ b₁ ξ₁ : ℝ}
    (ha0 : 0 < b₀ - a₀) (ha1 : 0 < b₁ - a₁) (hξ₁ : ξ₁ ∈ Icc a₁ b₁) (p : polySpace 2 k) :
    ∫ x in rect2DHorizFace a₀ b₀ ξ₁, (evalPoly p x - (volume.real (rect2D a₀ b₀ a₁ b₁))⁻¹ *
        ∫ y in rect2D a₀ b₀ a₁ b₁, evalPoly p y) ^ 2 ∂Measure.hausdorffMeasure (2 - 1) ≤
      2 * ((max (b₀ - a₀) (b₁ - a₁)) ^ 2 / min (b₀ - a₀) (b₁ - a₁)) *
        ∫ x in rect2D a₀ b₀ a₁ b₁, ‖∇ (evalPoly p) x‖ ^ 2 := by
  have ha0lt := sub_pos.mp ha0; have ha1lt := sub_pos.mp ha1
  have himg : rect2DHorizFace a₀ b₀ ξ₁ = (fun t : ℝ ↦ mkPt2 t ξ₁) '' Icc a₀ b₀ := by
    ext x; simp only [rect2DHorizFace_def, mem_ofPred_eq, mem_image, mem_Icc]
    exact ⟨fun ⟨hx1, hx2, hy0⟩ ↦ ⟨x 0, ⟨hx1, hx2⟩, by ext m; fin_cases m <;> simp [mkPt2, hy0]⟩,
      fun ⟨_, ⟨ht1, ht2⟩, htEq⟩ ↦ htEq ▸ ⟨ht1, ht2, rfl⟩⟩
  rw [show (2 - 1 : ℝ) = 1 by norm_num, himg, setIntegral_isometry_image (isometry_mkPt2_horiz _),
    integral_Icc_eq_integral_Ioo, volume_rect2D ha0lt.le ha1lt.le,
    setIntegral_rect2D_fubini (continuous_evalPoly p), rect2D_grad_fubini ha1lt p]
  have hmkSwap : Continuous fun q : ℝ × ℝ ↦ mkPt2 q.2 q.1 := continuous_mkPt2.comp continuous_swap
  have hbox := poincare_trace_rect_side ha1lt ha0lt hξ₁ ((continuous_evalPoly p).comp hmkSwap)
    ((continuous_fderiv_evalPoly_single p 1).comp hmkSwap)
    ((continuous_fderiv_evalPoly_single p 0).comp hmkSwap)
    (fun s x ↦ hasDerivAt_evalPoly_snd p x s) (fun y t ↦ hasDerivAt_evalPoly_fst p t y)
  have hswap : ∀ (F : EuclideanSpace ℝ (Fin 2) → ℝ), Continuous F →
      (∫ s in Ioo a₁ b₁, ∫ t in Ioo a₀ b₀, F (mkPt2 t s)) =
      ∫ s in Ioo a₀ b₀, ∫ t in Ioo a₁ b₁, F (mkPt2 s t) := fun _ hF ↦
    integral_Ioo_swap_continuous (hF.comp hmkSwap)
  rw [hswap (evalPoly p) (continuous_evalPoly p),
    hswap (fun z ↦ fderiv ℝ (evalPoly p) z (EuclideanSpace.single 1 1) ^ 2)
      ((continuous_fderiv_evalPoly_single p 1).pow 2),
    hswap (fun z ↦ fderiv ℝ (evalPoly p) z (EuclideanSpace.single 0 1) ^ 2)
      ((continuous_fderiv_evalPoly_single p 0).pow 2),
    mul_comm (b₁ - a₁) (b₀ - a₀)] at hbox
  rw [add_comm (∫ s in Ioo a₀ b₀, ∫ t in Ioo a₁ b₁,
    (fderiv ℝ (evalPoly p) (mkPt2 s t) (EuclideanSpace.single 0 1)) ^ 2),
    max_comm (b₀ - a₀) (b₁ - a₁), min_comm (b₀ - a₀) (b₁ - a₁)]
  exact hbox.trans (rect2D_side_coeff_le ha1 ha0
    (integral_nonneg fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _)
    (integral_nonneg fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _))

/-- General 2D open rectangle $(a_0, b_0) \times (a_1, b_1)$ Poincaré–trace inequality. -/
theorem local_poly_poincare_trace_rect2D {k : ℕ} {a₀ b₀ a₁ b₁ : ℝ}
    (ha0 : 0 < b₀ - a₀) (ha1 : 0 < b₁ - a₁) {f : Set (EuclideanSpace ℝ (Fin 2))}
    (hf : (∃ ξ₀ ∈ Icc a₀ b₀, f = rect2DVertFace ξ₀ a₁ b₁) ∨
      (∃ ξ₁ ∈ Icc a₁ b₁, f = rect2DHorizFace a₀ b₀ ξ₁)) (p : polySpace 2 k) :
    ∫ x in f, (evalPoly p x - (volume.real (rect2D a₀ b₀ a₁ b₁))⁻¹ *
        ∫ y in rect2D a₀ b₀ a₁ b₁, evalPoly p y) ^ 2 ∂Measure.hausdorffMeasure (2 - 1) ≤
      2 * ((max (b₀ - a₀) (b₁ - a₁)) ^ 2 / min (b₀ - a₀) (b₁ - a₁)) *
        ∫ x in rect2D a₀ b₀ a₁ b₁, ‖∇ (evalPoly p) x‖ ^ 2 := by
  rcases hf with ⟨ξ₀, hξ₀, rfl⟩ | ⟨ξ₁, hξ₁, rfl⟩
  · exact local_poly_poincare_trace_rect2D_vert ha0 ha1 hξ₀ p
  · exact local_poly_poincare_trace_rect2D_horiz ha0 ha1 hξ₁ p
end Rect2DPoincareTrace

/-! ### 5. Discrete $H^1(\Omega)$ and $H^{1/2}(\partial\Omega)$ Seminorms -/

section DiscreteSeminorms
variable {d k : ℕ} {Cell : Type u} {Face : Type v}
section H1Seminorm
variable [Fintype Cell]
/-- Squared discrete $H^1(\Omega)$-seminorm $|\underline{v}_h|_{1,h}^2$. -/
def discreteH1SeminormSq (G : PolytopalGeomMesh d Cell Face) (v : HybridSpace Cell Face d k) : ℝ :=
  ∑ t : Cell, ((∫ x in G.cellSet t, ‖∇ (evalPoly (v.1 t)) x‖ ^ 2) +
    ∑ f ∈ G.cellFaces t, (G.cellDiam t)⁻¹ * ∫ x in G.faceSet f,
      (evalPoly (v.2 f) x - evalPoly (v.1 t) x) ^ 2 ∂Measure.hausdorffMeasure (d - 1))
/-- Discrete $H^1(\Omega)$-seminorm $|\underline{v}_h|_{1,h} = \sqrt{|\underline{v}_h|_{1,h}^2}$. -/
def discreteH1Seminorm (G : PolytopalGeomMesh d Cell Face) (v : HybridSpace Cell Face d k) : ℝ :=
  Real.sqrt (discreteH1SeminormSq G v)
theorem discreteH1SeminormSq_def (G : PolytopalGeomMesh d Cell Face)
    (v : HybridSpace Cell Face d k) : discreteH1SeminormSq G v = ∑ t : Cell, ((∫ x in G.cellSet t,
      ‖∇ (evalPoly (v.1 t)) x‖ ^ 2) + ∑ f ∈ G.cellFaces t, (G.cellDiam t)⁻¹ *
      ∫ x in G.faceSet f, (evalPoly (v.2 f) x - evalPoly (v.1 t) x) ^ 2
        ∂Measure.hausdorffMeasure (d - 1)) := by simp [discreteH1SeminormSq]
theorem discreteH1Seminorm_def (G : PolytopalGeomMesh d Cell Face) (v : HybridSpace Cell Face d k) :
    discreteH1Seminorm G v = Real.sqrt (discreteH1SeminormSq G v) := by simp [discreteH1Seminorm]
theorem discreteH1SeminormSq_nonneg (G : PolytopalGeomMesh d Cell Face)
    (v : HybridSpace Cell Face d k) : 0 ≤ discreteH1SeminormSq G v := by
  rw [discreteH1SeminormSq_def]; exact Finset.sum_nonneg fun t _ ↦ add_nonneg
    (setIntegral_nonneg (G.cellSet_measurable t) fun _ _ ↦ sq_nonneg _) (Finset.sum_nonneg fun _ _
      ↦ mul_nonneg (inv_nonneg.mpr (G.cellDiam_pos t).le) (integral_nonneg fun _ ↦ sq_nonneg _))
theorem discreteH1Seminorm_nonneg (G : PolytopalGeomMesh d Cell Face)
    (v : HybridSpace Cell Face d k) : 0 ≤ discreteH1Seminorm G v := by
  rw [discreteH1Seminorm_def]; exact Real.sqrt_nonneg _
@[simp, grind =] theorem discreteH1Seminorm_sq (G : PolytopalGeomMesh d Cell Face)
    (v : HybridSpace Cell Face d k) : (discreteH1Seminorm G v) ^ 2 = discreteH1SeminormSq G v := by
  rw [discreteH1Seminorm_def, Real.sq_sqrt (discreteH1SeminormSq_nonneg G v)]
@[simp] theorem discreteH1SeminormSq_zero (G : PolytopalGeomMesh d Cell Face) :
    discreteH1SeminormSq G (0 : HybridSpace Cell Face d k) = 0 := by
  have h0 : evalPoly (0 : polySpace d k) = fun _ ↦ 0 := funext evalPoly_zero
  simp [discreteH1SeminormSq_def, h0]
@[simp] theorem discreteH1Seminorm_zero (G : PolytopalGeomMesh d Cell Face) :
    discreteH1Seminorm G (0 : HybridSpace Cell Face d k) = 0 := by simp [discreteH1Seminorm_def]
/-- Subtracting a global constant leaves `discreteH1SeminormSq` unchanged. -/
theorem discreteH1SeminormSq_sub_const (G : PolytopalGeomMesh d Cell Face)
    (v : HybridSpace Cell Face d k) (c : ℝ) :
    discreteH1SeminormSq G (v - constHybrid Cell Face d k c) = discreteH1SeminormSq G v := by
  simp only [discreteH1SeminormSq_def]; refine Finset.sum_congr rfl fun t _ ↦ ?_; congr 1
  · refine setIntegral_congr_fun (G.cellSet_measurable t) fun x _ ↦ ?_
    have hfun : evalPoly ((v - constHybrid Cell Face d k c).1 t) =
        fun y ↦ evalPoly (v.1 t) y - c := funext fun y ↦ by simp
    have hfd : fderiv ℝ (fun y ↦ evalPoly (v.1 t) y - c) x = fderiv ℝ (evalPoly (v.1 t)) x :=
      ((differentiable_evalPoly (v.1 t) x).hasFDerivAt.sub_const c).fderiv
    rw [hfun]; simp only [gradient, hfd]
  · exact Finset.sum_congr rfl fun f _ ↦ congrArg _ (setIntegral_congr_fun
      (G.faceSet_measurable f) fun x _ ↦ by simp)
theorem discreteH1Seminorm_sub_const (G : PolytopalGeomMesh d Cell Face)
    (v : HybridSpace Cell Face d k) (c : ℝ) :
    discreteH1Seminorm G (v - constHybrid Cell Face d k c) = discreteH1Seminorm G v := by
  rw [discreteH1Seminorm_def, discreteH1Seminorm_def, discreteH1SeminormSq_sub_const]
/-- Direct identification of `discreteH1Seminorm` with `globalEnergyNorm`. -/
theorem discreteH1Seminorm_eq_globalEnergyNorm (G : PolytopalGeomMesh d Cell Face)
    {V_F : Cell → Type*} [∀ t, SeminormedAddCommGroup (V_F t)] [∀ t, InnerProductSpace ℝ (V_F t)]
    (restrict : ∀ t, HybridSpace Cell Face d k →ₗ[ℝ] polySpace d k × V_F t)
    (cellGradForm : Cell → polySpace d k →ₗ[ℝ] polySpace d k →ₗ[ℝ] ℝ)
    (traceK : ∀ t, polySpace d k →ₗ[ℝ] V_F t) (scaleF : ∀ t, V_F t →ₗ[ℝ] V_F t)
    (hCell : ∀ t (v : HybridSpace Cell Face d k), (restrict t v).1 = v.1 t)
    (hGrad : ∀ t p, cellGradForm t p p = ∫ x in G.cellSet t, ‖∇ (evalPoly p) x‖ ^ 2)
    (hJump : ∀ t (v : HybridSpace Cell Face d k),
      ‖scaleF t (traceK t (restrict t v).1 - (restrict t v).2)‖ ^ 2 =
        ∑ f ∈ G.cellFaces t, (G.cellDiam t)⁻¹ * ∫ x in G.faceSet f,
          (evalPoly (v.2 f) x - evalPoly (v.1 t) x) ^ 2 ∂Measure.hausdorffMeasure (d - 1))
    (v : HybridSpace Cell Face d k) :
    discreteH1Seminorm G v = globalEnergyNorm restrict cellGradForm traceK scaleF v := by
  rw [discreteH1Seminorm_def, globalEnergyNorm_def, discreteH1SeminormSq_def,
    globalEnergyNormSq_apply]
  congr 1; exact Finset.sum_congr rfl fun t _ ↦ by rw [hGrad t, hJump t, hCell t v]
end H1Seminorm
section BoundarySeminorm
variable [Fintype Face] [DecidableEq Face]
/-- Squared discrete $H^{1/2}(\partial\Omega)$-seminorm $|w_h|_{1/2,h}^2$. -/
def discreteHhalfSeminormSq (G : PolytopalGeomMesh d Cell Face)
    (w : BoundarySkeletonSpace G.toPolytopalMesh d k) : ℝ :=
  (∑ f : {f : Face // f ∈ G.boundaryFaces}, (G.faceDiam f.1)⁻¹ *
      ∫ x in G.faceSet f.1, (evalPoly (w f) x - faceMean G f.1 (w f)) ^ 2
        ∂Measure.hausdorffMeasure (d - 1)) +
  ∑ f : {f : Face // f ∈ G.boundaryFaces}, ∑ f' ∈ Finset.univ.erase f,
    G.faceArea f.1 * G.faceArea f'.1 *
      ((faceMean G f.1 (w f) - faceMean G f'.1 (w f')) ^ 2 / G.centroidDist f.1 f'.1 ^ d)
/-- Discrete $H^{1/2}(\partial\Omega)$-seminorm $|w_h|_{1/2,h} = \sqrt{|w_h|_{1/2,h}^2}$. -/
def discreteHhalfSeminorm (G : PolytopalGeomMesh d Cell Face)
    (w : BoundarySkeletonSpace G.toPolytopalMesh d k) : ℝ :=
  Real.sqrt (discreteHhalfSeminormSq G w)
theorem discreteHhalfSeminormSq_def (G : PolytopalGeomMesh d Cell Face)
    (w : BoundarySkeletonSpace G.toPolytopalMesh d k) : discreteHhalfSeminormSq G w =
      (∑ f : {f : Face // f ∈ G.boundaryFaces}, (G.faceDiam f.1)⁻¹ *
        ∫ x in G.faceSet f.1, (evalPoly (w f) x - faceMean G f.1 (w f)) ^ 2
          ∂Measure.hausdorffMeasure (d - 1)) +
      ∑ f : {f : Face // f ∈ G.boundaryFaces}, ∑ f' ∈ Finset.univ.erase f,
        G.faceArea f.1 * G.faceArea f'.1 *
          ((faceMean G f.1 (w f) - faceMean G f'.1 (w f')) ^ 2 / G.centroidDist f.1 f'.1 ^ d) := by
  simp [discreteHhalfSeminormSq]
theorem discreteHhalfSeminorm_def (G : PolytopalGeomMesh d Cell Face)
    (w : BoundarySkeletonSpace G.toPolytopalMesh d k) :
    discreteHhalfSeminorm G w = Real.sqrt (discreteHhalfSeminormSq G w) := by
  simp [discreteHhalfSeminorm]
theorem discreteHhalfSeminormSq_nonneg (G : PolytopalGeomMesh d Cell Face)
    (w : BoundarySkeletonSpace G.toPolytopalMesh d k) : 0 ≤ discreteHhalfSeminormSq G w := by
  rw [discreteHhalfSeminormSq_def]
  exact add_nonneg (Finset.sum_nonneg fun f _ ↦ mul_nonneg (inv_nonneg.mpr (G.faceDiam_pos f.1).le)
      (integral_nonneg fun _ ↦ sq_nonneg _)) (Finset.sum_nonneg fun f _ ↦ Finset.sum_nonneg
    fun f' _ ↦ mul_nonneg (mul_nonneg (G.faceArea_pos' f.1).le (G.faceArea_pos' f'.1).le)
      (div_nonneg (sq_nonneg _) (pow_nonneg (G.centroidDist_nonneg f.1 f'.1) d)))
theorem discreteHhalfSeminorm_nonneg (G : PolytopalGeomMesh d Cell Face)
    (w : BoundarySkeletonSpace G.toPolytopalMesh d k) :
    0 ≤ discreteHhalfSeminorm G w := by rw [discreteHhalfSeminorm_def]; exact Real.sqrt_nonneg _
@[simp, grind =] theorem discreteHhalfSeminorm_sq (G : PolytopalGeomMesh d Cell Face)
    (w : BoundarySkeletonSpace G.toPolytopalMesh d k) :
    (discreteHhalfSeminorm G w) ^ 2 = discreteHhalfSeminormSq G w := by
  rw [discreteHhalfSeminorm_def, Real.sq_sqrt (discreteHhalfSeminormSq_nonneg G w)]
@[simp] theorem discreteHhalfSeminormSq_zero (G : PolytopalGeomMesh d Cell Face) :
    discreteHhalfSeminormSq G (0 : BoundarySkeletonSpace G.toPolytopalMesh d k) = 0 := by
  simp [discreteHhalfSeminormSq_def]
@[simp] theorem discreteHhalfSeminorm_zero (G : PolytopalGeomMesh d Cell Face) :
    discreteHhalfSeminorm G (0 : BoundarySkeletonSpace G.toPolytopalMesh d k) = 0 := by
  simp [discreteHhalfSeminorm_def]
end BoundarySeminorm
end DiscreteSeminorms

/-! ### 6. Face Jensen Inequality and Cell-to-Face Jump Bounds -/

section JumpBounds
variable {d k : ℕ} {Cell : Type u} {Face : Type v}
/-- Face Jensen inequality: $|f|_{d-1} (\overline{p}_f)^2 \le \int_f p^2 \, d\mathcal{H}^{d-1}$. -/
theorem faceArea_mul_faceMean_sq_le_setIntegral (G : PolytopalGeomMesh d Cell Face)
    (f : Face) (p : polySpace d k) : G.faceArea f * faceMean G f p ^ 2 ≤
      ∫ x in G.faceSet f, evalPoly p x ^ 2 ∂Measure.hausdorffMeasure (d - 1) := by
  have hA := G.faceArea_pos' f
  have hcs := sq_setIntegral_le_measure_mul_setIntegral_sq (G.faceSet_measurable f)
    (G.faceArea_ne_top f) (continuous_evalPoly p) (G.faceSet_isBounded f)
  rw [faceMean_def, G.faceArea_def] at *
  have hmul := mul_le_mul_of_nonneg_left hcs (inv_nonneg.mpr hA.le)
  rw [← mul_assoc, inv_mul_cancel₀ hA.ne', one_mul] at hmul
  exact le_of_eq_of_le (by field_simp [hA.ne']) hmul

/-- Local cell-to-face mean-value jump bound under `HasLocalPolyPoincareTrace G cLoc`. -/
theorem faceArea_mul_faceMean_sub_cellMean_sq_le {G : PolytopalGeomMesh d Cell Face}
    {cLoc : ℝ} (hTrace : HasLocalPolyPoincareTrace G cLoc)
    {t : Cell} {f : Face} (hf : f ∈ G.cellFaces t) (pf pt : polySpace d k) :
    G.faceArea f * (faceMean G f pf - cellMean G t pt) ^ 2 ≤
      2 * (∫ x in G.faceSet f, (evalPoly pf x - evalPoly pt x) ^ 2
            ∂Measure.hausdorffMeasure (d - 1)) +
        2 * (cLoc * G.cellDiam t * ∫ x in G.cellSet t, ‖∇ (evalPoly pt) x‖ ^ 2) := by
  let μ := Measure.hausdorffMeasure (d - 1) (X := EuclideanSpace ℝ (Fin d))
  have hA := G.faceArea_pos' f
  have hint : ∀ {g : EuclideanSpace ℝ (Fin d) → ℝ}, Continuous g →
      IntegrableOn g (G.faceSet f) μ := fun hg ↦ integrableOn_of_continuous_isBounded
    (G.faceSet_measurable f) (G.faceSet_isBounded f) (G.faceArea_ne_top f) hg
  set A := ∫ x in G.faceSet f, (evalPoly pf x - evalPoly pt x) ∂μ
  set B := ∫ x in G.faceSet f, (evalPoly pt x - cellMean G t pt) ∂μ
  have hDiff : faceMean G f pf - cellMean G t pt = (G.faceArea f)⁻¹ * (A + B) := by
    have h1 : IntegrableOn (fun x ↦ evalPoly pf x - evalPoly pt x) (G.faceSet f) μ :=
      hint ((continuous_evalPoly pf).sub (continuous_evalPoly pt))
    have h2 : IntegrableOn (fun x ↦ evalPoly pt x - cellMean G t pt) (G.faceSet f) μ :=
      hint ((continuous_evalPoly pt).sub (continuous_const (y := cellMean G t pt)))
    dsimp only [A, B]; rw [← integral_add h1 h2, show (fun x ↦ (evalPoly pf x - evalPoly pt x) +
      (evalPoly pt x - cellMean G t pt)) = fun x ↦ evalPoly pf x - cellMean G t pt from funext
      fun _ ↦ by ring, integral_sub (hint (continuous_evalPoly pf))
      (hint (continuous_const (y := cellMean G t pt))),
      setIntegral_const, smul_eq_mul, ← G.faceArea_def, faceMean_def]
    field_simp [hA.ne']; ring
  have hcs1 := sq_setIntegral_le_measure_mul_setIntegral_sq
    (g := fun x ↦ evalPoly pf x - evalPoly pt x) (G.faceSet_measurable f) (G.faceArea_ne_top f)
    ((continuous_evalPoly pf).sub (continuous_evalPoly pt)) (G.faceSet_isBounded f) (μ := μ)
  have hcs2 := sq_setIntegral_le_measure_mul_setIntegral_sq
    (g := fun x ↦ evalPoly pt x - cellMean G t pt) (G.faceSet_measurable f) (G.faceArea_ne_top f)
    ((continuous_evalPoly pt).sub (continuous_const (y := cellMean G t pt)))
    (G.faceSet_isBounded f) (μ := μ)
  rw [← G.faceArea_def] at hcs1 hcs2
  have hsumLe : (G.faceArea f)⁻¹ * (A ^ 2 + B ^ 2) ≤ (∫ x in G.faceSet f,
      (evalPoly pf x - evalPoly pt x) ^ 2 ∂μ) + ∫ x in G.faceSet f,
      (evalPoly pt x - cellMean G t pt) ^ 2 ∂μ :=
    (mul_le_mul_of_nonneg_left (add_le_add hcs1 hcs2) (inv_nonneg.mpr hA.le)).trans_eq
      (by field_simp [hA.ne'])
  have hsq : G.faceArea f * (faceMean G f pf - cellMean G t pt) ^ 2 ≤
      2 * ((G.faceArea f)⁻¹ * (A ^ 2 + B ^ 2)) := by
    rw [hDiff, mul_pow, inv_pow, show G.faceArea f * ((G.faceArea f ^ 2)⁻¹ * (A + B) ^ 2) =
      (G.faceArea f)⁻¹ * (A + B) ^ 2 from (by field_simp [hA.ne'])]
    nlinarith [sq_nonneg (A - B), inv_nonneg.mpr hA.le]
  linarith [hsq, hsumLe, hTrace.trace_le k hf pt]

private lemma cell_face_sum_jump_sq_le [Fintype Cell] [Nonempty Cell] [Fintype Face]
    [DecidableEq Face] {G : PolytopalGeomMesh d Cell Face} {ρ cGeom cLoc : ℝ}
    (hMesh : IsQuasiUniformRegularMesh G ρ cGeom) (hTrace : HasLocalPolyPoincareTrace G cLoc)
    (v : HybridSpace Cell Face d k) :
    (∑ t : Cell, ∑ g ∈ G.cellFaces t, (G.meshSize)⁻¹ *
      G.faceArea g * (faceMean G g (v.2 g) - cellMean G t (v.1 t)) ^ 2) ≤
    2 * ρ * cGeom⁻¹ * max 1 cLoc * discreteH1SeminormSq G v := by
  have hh := G.meshSize_pos; have hρ := hMesh.rho_pos; have hcGeom := hMesh.cGeom_pos
  have hcGeomGe1 := hMesh.one_le_inv_cGeom; have hρGe1 := hMesh.one_le_rho
  have hcLocLe := le_max_right 1 cLoc; have h1Le := le_max_left 1 cLoc
  have hcLocNonneg := hTrace.pos.le
  rw [discreteH1SeminormSq_def, Finset.mul_sum]; refine Finset.sum_le_sum fun t _ ↦ ?_
  have hdiamLe := G.cellDiam_le_meshSize t; have hfcLe := hMesh.card_cellFaces_le t
  set Et := ∫ x in G.cellSet t, ‖∇ (evalPoly (v.1 t)) x‖ ^ 2
  have hterm : ∀ g ∈ G.cellFaces t, (G.meshSize)⁻¹ * G.faceArea g *
      (faceMean G g (v.2 g) - cellMean G t (v.1 t)) ^ 2 ≤ 2 * ρ * ((G.cellDiam t)⁻¹ *
      ∫ x in G.faceSet g, (evalPoly (v.2 g) x - evalPoly (v.1 t) x) ^ 2
        ∂Measure.hausdorffMeasure (d - 1)) + 2 * cLoc * Et := fun g hg ↦ by
    have hinvLe : (G.meshSize)⁻¹ ≤ ρ * (G.cellDiam t)⁻¹ := (inv_anti₀ (G.cellDiam_pos t)
      hdiamLe).trans (le_mul_of_one_le_left (inv_nonneg.mpr (G.cellDiam_pos t).le) hρGe1)
    have hRatioLe1 : (G.meshSize)⁻¹ * G.cellDiam t ≤ 1 := by
      rw [inv_mul_le_iff₀ hh]; simpa using hdiamLe
    set Fg := ∫ x in G.faceSet g, (evalPoly (v.2 g) x - evalPoly (v.1 t) x) ^ 2
      ∂Measure.hausdorffMeasure (d - 1)
    have hloc := mul_le_mul_of_nonneg_left (faceArea_mul_faceMean_sub_cellMean_sq_le hTrace hg
      (v.2 g) (v.1 t)) (inv_nonneg.mpr hh.le)
    calc (G.meshSize)⁻¹ * G.faceArea g * (faceMean G g (v.2 g) - cellMean G t (v.1 t)) ^ 2
        ≤ 2 * ((G.meshSize)⁻¹ * Fg) + 2 * cLoc * ((G.meshSize)⁻¹ * G.cellDiam t) * Et := by
          linarith
      _ ≤ 2 * (ρ * (G.cellDiam t)⁻¹ * Fg) + 2 * cLoc * 1 * Et := by gcongr
      _ = _ := by ring
  have hsum := (Finset.sum_le_sum hterm).trans_eq Finset.sum_add_distrib
  rw [← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul] at hsum
  have hCoef1 : 2 * cLoc * ((G.cellFaces t).card : ℝ) ≤ 2 * ρ * cGeom⁻¹ * max 1 cLoc :=
    (by gcongr : 2 * cLoc * ((G.cellFaces t).card : ℝ) ≤ 2 * max 1 cLoc * cGeom⁻¹).trans
      (by rw [show 2 * max 1 cLoc * cGeom⁻¹ = 2 * 1 * cGeom⁻¹ * max 1 cLoc by ring]; gcongr)
  have hCoef2 : 2 * ρ ≤ 2 * ρ * cGeom⁻¹ * max 1 cLoc :=
    (by ring : 2 * ρ = 2 * ρ * 1 * 1).trans_le (by gcongr)
  have hGradNonneg : 0 ≤ Et := setIntegral_nonneg (G.cellSet_measurable t) fun _ _ ↦ sq_nonneg _
  have hFaceNonneg : 0 ≤ ∑ f ∈ G.cellFaces t, (G.cellDiam t)⁻¹ * ∫ x in G.faceSet f,
      (evalPoly (v.2 f) x - evalPoly (v.1 t) x) ^ 2 ∂Measure.hausdorffMeasure (d - 1) :=
    Finset.sum_nonneg fun _ _ ↦ mul_nonneg (inv_nonneg.mpr (G.cellDiam_pos t).le)
      (integral_nonneg fun _ ↦ sq_nonneg _)
  nlinarith

private lemma sum_faceCells_le_sum_cellFaces [Fintype Cell] [DecidableEq Face]
    (M : PolytopalMesh Cell Face) (F : Finset Face) (w : Face → Cell → ℝ)
    (hw : ∀ g t, 0 ≤ w g t) :
    (∑ g ∈ F, ∑ t ∈ M.faceCells g, w g t) ≤ ∑ t : Cell, ∑ g ∈ M.cellFaces t, w g t := by
  classical
  have hL : (∑ g ∈ F, ∑ t ∈ M.faceCells g, w g t) =
      ∑ t : Cell, ∑ g ∈ F, if g ∈ M.cellFaces t then w g t else 0 := by
    rw [Finset.sum_comm (s := Finset.univ) (t := F)]
    refine Finset.sum_congr rfl fun g _ ↦ ?_
    rw [← Finset.sum_filter (p := fun t ↦ g ∈ M.cellFaces t)]
    exact Finset.sum_congr (by ext t; simp [M.mem_faceCells_iff]) fun _ _ ↦ rfl
  rw [hL]; refine Finset.sum_le_sum fun t _ ↦ ?_
  rw [Finset.sum_ite_mem F (M.cellFaces t), Finset.inter_comm]
  exact Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_left fun g _ _ ↦ hw g t

/-- Global HHO-to-DG interior face jump seminorm bound. -/
theorem sum_interiorFace_jump_sq_le [Fintype Cell] [Nonempty Cell] [Fintype Face]
    [DecidableEq Face] {G : PolytopalGeomMesh d Cell Face} {ρ cGeom cLoc : ℝ}
    (hMesh : IsQuasiUniformRegularMesh G ρ cGeom) (hTrace : HasLocalPolyPoincareTrace G cLoc)
    (v : HybridSpace Cell Face d k) :
    (∑ g ∈ G.interiorFaces, (G.meshSize)⁻¹ * G.faceArea g *
        (∑ t ∈ G.faceCells g, |cellMean G t (v.1 t) - faceMean G g (v.2 g)|) ^ 2) ≤
    4 * ρ * cGeom⁻¹ * max 1 cLoc * discreteH1SeminormSq G v := by
  classical
  have hh := G.meshSize_pos
  have hPerFace : ∀ g ∈ G.interiorFaces, (G.meshSize)⁻¹ * G.faceArea g *
      (∑ t ∈ G.faceCells g, |cellMean G t (v.1 t) - faceMean G g (v.2 g)|) ^ 2 ≤
      2 * ∑ t ∈ G.faceCells g, (G.meshSize)⁻¹ * G.faceArea g *
        (faceMean G g (v.2 g) - cellMean G t (v.1 t)) ^ 2 := fun g hg ↦ by
    have hcard2 : ((G.faceCells g).card : ℝ) = 2 := by
      exact_mod_cast hMesh.isConformingPartition.1 g hg
    have hcs := sq_sum_le_card_mul_sum_sq (s := G.faceCells g)
      (f := fun t ↦ |cellMean G t (v.1 t) - faceMean G g (v.2 g)|)
    rw [hcard2] at hcs; simp only [sq_abs, show ∀ t, (cellMean G t (v.1 t) - faceMean G g
      (v.2 g)) ^ 2 = (faceMean G g (v.2 g) - cellMean G t (v.1 t)) ^ 2 from fun _ ↦ by ring] at hcs
    rw [← Finset.mul_sum]
    linarith [mul_le_mul_of_nonneg_left hcs (mul_nonneg (inv_nonneg.mpr hh.le)
      (G.faceArea_pos' g).le)]
  have hsum1 := (Finset.sum_le_sum hPerFace).trans_eq (Finset.mul_sum _ _ _).symm
  have hSwap := sum_faceCells_le_sum_cellFaces G.toPolytopalMesh G.interiorFaces
    (fun g t ↦ (G.meshSize)⁻¹ * G.faceArea g * (faceMean G g (v.2 g) - cellMean G t (v.1 t)) ^ 2)
    (fun g t ↦ mul_nonneg (mul_nonneg (inv_nonneg.mpr hh.le) (G.faceArea_pos' g).le) (sq_nonneg _))
  linarith [cell_face_sum_jump_sq_le hMesh hTrace v]

/-- Boundary cell-to-face mean-value jump bound. -/
theorem sum_boundaryFace_jump_sq_le [Fintype Cell] [Nonempty Cell] [Fintype Face]
    [DecidableEq Face] {G : PolytopalGeomMesh d Cell Face} {ρ cGeom cLoc : ℝ}
    (hMesh : IsQuasiUniformRegularMesh G ρ cGeom) (hTrace : HasLocalPolyPoincareTrace G cLoc)
    (v : HybridSpace Cell Face d k) :
    (∑ f ∈ G.boundaryFaces, (G.meshSize)⁻¹ * G.faceArea f *
        (∑ t ∈ G.faceCells f, |faceMean G f (v.2 f) - cellMean G t (v.1 t)|) ^ 2) ≤
    2 * ρ * cGeom⁻¹ * max 1 cLoc * discreteH1SeminormSq G v := by
  classical
  have hh := G.meshSize_pos
  have hPerFace : ∀ f ∈ G.boundaryFaces, (G.meshSize)⁻¹ * G.faceArea f *
      (∑ t ∈ G.faceCells f, |faceMean G f (v.2 f) - cellMean G t (v.1 t)|) ^ 2 =
      ∑ t ∈ G.faceCells f, (G.meshSize)⁻¹ * G.faceArea f *
        (faceMean G f (v.2 f) - cellMean G t (v.1 t)) ^ 2 := fun f hf ↦ by
    obtain ⟨t0, ht0⟩ := Finset.card_eq_one.mp (hMesh.isConformingPartition.2.1 f hf)
    simp [ht0, sq_abs]
  rw [Finset.sum_congr rfl hPerFace]
  exact (sum_faceCells_le_sum_cellFaces G.toPolytopalMesh G.boundaryFaces
    (fun f t ↦ (G.meshSize)⁻¹ * G.faceArea f * (faceMean G f (v.2 f) - cellMean G t (v.1 t)) ^ 2)
    (fun f t ↦ mul_nonneg (mul_nonneg (inv_nonneg.mpr hh.le) (G.faceArea_pos' f).le)
      (sq_nonneg _))).trans (cell_face_sum_jump_sq_le hMesh hTrace v)
end JumpBounds

/-! ### 7. Homothetic Geometric Scaling, Polynomial Pullback, and Scaling Invariance -/

section Scaling

/-- Genuine homothetic geometric mesh scaling $G' = \mu G$ by factor $\mu > 0$. -/
structure IsScaledGeomMesh {d : ℕ} {Cell : Type u} {Face : Type v}
    (G G' : PolytopalGeomMesh d Cell Face) (μ : ℝ) : Prop where
  /-- Positivity of the scaling factor $\mu$. -/
  pos : 0 < μ
  /-- Domain scaling $\Omega' = \mu \Omega$. -/
  domain_eq : G'.domain = μ • G.domain
  /-- Boundary scaling $\partial\Omega' = \mu \partial\Omega$. -/
  boundary_eq : G'.boundary = μ • G.boundary
  /-- Preservation of the interior face index set. -/
  interiorFaces_eq : G'.interiorFaces = G.interiorFaces
  /-- Preservation of cell-to-face incidence. -/
  cellFaces_eq : G'.cellFaces = G.cellFaces
  /-- Cell subset scaling $t' = \mu t$. -/
  cellSet_eq : ∀ t : Cell, G'.cellSet t = μ • G.cellSet t
  /-- Face subset scaling $f' = \mu f$. -/
  faceSet_eq : ∀ f : Face, G'.faceSet f = μ • G.faceSet f
  /-- Cell centroid scaling $x_{t'} = \mu x_t$. -/
  cellCentroid_eq : ∀ t : Cell, G'.cellCentroid t = μ • G.cellCentroid t
  /-- Face centroid scaling $x_{f'} = \mu x_f$. -/
  faceCentroid_eq : ∀ f : Face, G'.faceCentroid f = μ • G.faceCentroid f
  /-- Cell diameter scaling $h_{t'} = \mu h_t$. -/
  cellDiam_eq : ∀ t : Cell, G'.cellDiam t = μ * G.cellDiam t
  /-- Face diameter scaling $h_{f'} = \mu h_f$. -/
  faceDiam_eq : ∀ f : Face, G'.faceDiam f = μ * G.faceDiam f
  /-- Domain diameter scaling $\mathrm{diam}(\Omega') = \mu\,\mathrm{diam}(\Omega)$. -/
  diamDomain_eq : G'.diamDomain = μ * G.diamDomain
  /-- Boundary diameter scaling
  $\mathrm{diam}(\partial\Omega') = \mu\,\mathrm{diam}(\partial\Omega)$. -/
  diamBoundary_eq : G'.diamBoundary = μ * G.diamBoundary

variable {d k : ℕ} {Cell : Type u} {Face : Type v}

private lemma volume_smul_pos {μ : ℝ} (hμ : 0 < μ) (s : Set (EuclideanSpace ℝ (Fin d))) :
    volume (μ • s) = ENNReal.ofReal (μ ^ d) * volume s := by
  rw [Measure.addHaar_smul_of_nonneg volume hμ.le s, finrank_euclideanSpace_fin]
private lemma volume_real_smul_pos {μ : ℝ} (hμ : 0 < μ) (s : Set (EuclideanSpace ℝ (Fin d))) :
    volume.real (μ • s) = μ ^ d * volume.real s := by
  simp [Measure.real, volume_smul_pos hμ, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (pow_nonneg hμ.le d)]
private lemma hausdorffMeasure_face_smul_pos (hd : 1 ≤ d) {μ : ℝ} (hμ : 0 < μ)
    (s : Set (EuclideanSpace ℝ (Fin d))) : Measure.hausdorffMeasure ((d : ℝ) - 1) (μ • s) =
      ENNReal.ofReal (μ ^ (d - 1)) * Measure.hausdorffMeasure ((d : ℝ) - 1) s := by
  rw [show ((d : ℝ) - 1) = ((d - 1 : ℕ) : ℝ) by rw [Nat.cast_sub hd, Nat.cast_one],
    Measure.hausdorffMeasure_smul₀ (Nat.cast_nonneg _) hμ.ne' s, ENNReal.smul_def, smul_eq_mul,
    Real.nnNorm_of_nonneg hμ.le, NNReal.rpow_natCast,
    ENNReal.ofReal_eq_coe_nnreal (pow_nonneg hμ.le _)]; congr 2
private lemma hausdorffMeasure_face_real_smul_pos (hd : 1 ≤ d) {μ : ℝ} (hμ : 0 < μ)
    (s : Set (EuclideanSpace ℝ (Fin d))) :
    (Measure.hausdorffMeasure ((d : ℝ) - 1)).real (μ • s) =
      μ ^ (d - 1) * (Measure.hausdorffMeasure ((d : ℝ) - 1)).real s := by
  simp [Measure.real, hausdorffMeasure_face_smul_pos hd hμ, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (pow_nonneg hμ.le _)]
private lemma setIntegral_hausdorff_face_smul_pos (hd : 1 ≤ d) {μ : ℝ} (hμ : 0 < μ)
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
      hausdorffMeasure_face_smul_pos hd (inv_pos.mpr hμ), inv_pow, ← mul_assoc, hc1, one_mul]
  have hres := hmp.setIntegral_preimage_emb f.measurableEmbedding g (μ • s)
  have hpreS : f ⁻¹' (μ • s) = s := by ext x; exact Set.smul_mem_smul_set_iff₀ hμ.ne' s x
  rw [hpreS, Measure.restrict_smul, integral_smul_measure] at hres
  rw [← hres, ENNReal.toReal_ofReal (pow_nonneg hμ.le _), smul_eq_mul]; rfl
private lemma setIntegral_volume_smul_pos {μ : ℝ} (hμ : 0 < μ)
    (s : Set (EuclideanSpace ℝ (Fin d))) (g : EuclideanSpace ℝ (Fin d) → ℝ) :
    (∫ x in μ • s, g x) = μ ^ d * ∫ x in s, g (μ • x) := by
  have h := congrArg (fun z : ℝ ↦ μ ^ d * z)
    (Measure.setIntegral_comp_smul_of_pos (μ := volume) g s hμ)
  rw [finrank_euclideanSpace_fin, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ (pow_pos hμ d).ne',
    one_mul] at h; exact h.symm
private lemma metric_diam_smul_pos {μ : ℝ} (hμ : 0 < μ)
    (s : Set (EuclideanSpace ℝ (Fin d))) : Metric.diam (μ • s) = μ * Metric.diam s := by
  by_cases hs : Bornology.IsBounded s
  · have hle : ∀ {ν : ℝ} {A : Set (EuclideanSpace ℝ (Fin d))}, 0 < ν → Bornology.IsBounded A →
        Metric.diam (ν • A) ≤ ν * Metric.diam A := fun {ν A} hν hA ↦ by
      refine Metric.diam_le_of_forall_dist_le (mul_nonneg hν.le Metric.diam_nonneg) ?_
      rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
      rw [dist_eq_norm, ← smul_sub, norm_smul, Real.norm_of_nonneg hν.le, ← dist_eq_norm]
      exact mul_le_mul_of_nonneg_left (Metric.dist_le_diam_of_mem hA hx hy) hν.le
    refine le_antisymm (hle hμ hs) ?_
    have h2 := hle (inv_pos.mpr hμ) (hs.smul₀ μ)
    rw [inv_smul_smul₀ hμ.ne'] at h2
    exact (le_div_iff₀' hμ).mp (by simpa [div_eq_inv_mul] using h2)
  · have hns : ¬ Bornology.IsBounded (μ • s) := fun h ↦
      hs (by simpa [inv_smul_smul₀ hμ.ne'] using h.smul₀ μ⁻¹)
    rw [Metric.diam_eq_zero_of_unbounded hs, Metric.diam_eq_zero_of_unbounded hns, mul_zero]

namespace IsScaledGeomMesh
variable {G G' : PolytopalGeomMesh d Cell Face} {μ : ℝ}
theorem cellVol_eq (h : IsScaledGeomMesh G G' μ) (t : Cell) :
    G'.cellVol t = μ ^ d * G.cellVol t := by
  rw [G'.cellVol_def, G.cellVol_def, h.cellSet_eq t, volume_real_smul_pos h.pos]
theorem faceArea_eq (h : IsScaledGeomMesh G G' μ) (f : Face) :
    G'.faceArea f = μ ^ (d - 1) * G.faceArea f := by
  rw [G'.faceArea_def, G.faceArea_def, h.faceSet_eq f,
    hausdorffMeasure_face_real_smul_pos G.dim_pos h.pos]
theorem centroidDist_eq (h : IsScaledGeomMesh G G' μ) (f f' : Face) :
    G'.centroidDist f f' = μ * G.centroidDist f f' := by
  rw [G'.centroidDist_def, G.centroidDist_def, h.faceCentroid_eq f, h.faceCentroid_eq f',
    ← smul_sub, norm_smul, Real.norm_of_nonneg h.pos.le]
theorem cellFaceCentroidDist_eq (h : IsScaledGeomMesh G G' μ) (f : Face) (t : Cell) :
    G'.cellFaceCentroidDist f t = μ * G.cellFaceCentroidDist f t := by
  rw [G'.cellFaceCentroidDist_def, G.cellFaceCentroidDist_def, h.faceCentroid_eq f,
    h.cellCentroid_eq t, ← smul_sub, norm_smul, Real.norm_of_nonneg h.pos.le]
theorem meshSize_eq [Fintype Cell] [Nonempty Cell] (h : IsScaledGeomMesh G G' μ) :
    G'.meshSize = μ * G.meshSize := by
  refine le_antisymm ?_ ?_
  · rw [PolytopalMesh.meshSize_le_iff]; intro t; rw [h.cellDiam_eq t]
    exact mul_le_mul_of_nonneg_left (G.cellDiam_le_meshSize t) h.pos.le
  · rw [← le_div_iff₀' h.pos, PolytopalMesh.meshSize_le_iff]; intro t
    rw [le_div_iff₀' h.pos, ← h.cellDiam_eq t]; exact G'.cellDiam_le_meshSize t
theorem boundaryFaces_eq [Fintype Face] [DecidableEq Face] (h : IsScaledGeomMesh G G' μ) :
    G'.boundaryFaces = G.boundaryFaces := by
  simp [PolytopalMesh.boundaryFaces_def, h.interiorFaces_eq]
theorem faceCells_eq [Fintype Cell] [DecidableEq Face] (h : IsScaledGeomMesh G G' μ)
    (f : Face) : G'.faceCells f = G.faceCells f := by
  simp [PolytopalMesh.faceCells_def, h.cellFaces_eq]
/-- Homothetic scaling preserves `IsQuasiUniformRegularMesh` with identical constants. -/
theorem isQuasiUniformRegularMesh [Fintype Cell] [Nonempty Cell] [Fintype Face] [DecidableEq Face]
    {ρ cGeom : ℝ} (h : IsScaledGeomMesh G G' μ) (hMesh : IsQuasiUniformRegularMesh G ρ cGeom) :
    IsQuasiUniformRegularMesh G' ρ cGeom where
  rho_pos := hMesh.rho_pos
  cGeom_pos := hMesh.cGeom_pos
  cGeom_le_one := hMesh.cGeom_le_one
  isConformingPartition := by
    have hC := hMesh.isConformingPartition; rw [PolytopalMesh.isConformingPartition_iff] at hC ⊢
    exact ⟨fun f hf ↦ by rw [h.faceCells_eq f]; exact hC.1 f (h.interiorFaces_eq ▸ hf),
      fun f hf ↦ by rw [h.faceCells_eq f]; exact hC.2.1 f (h.boundaryFaces_eq ▸ hf),
      fun t ↦ by rw [h.cellFaces_eq]; exact hC.2.2 t⟩
  isShapeRegular := by
    have hSR := hMesh.isShapeRegular; rw [PolytopalMesh.isShapeRegular_iff] at hSR ⊢
    refine ⟨hSR.1, fun t f hf ↦ ?_⟩; rw [h.cellFaces_eq] at hf
    rw [h.cellDiam_eq t, h.faceDiam_eq f]
    exact ⟨by nlinarith [(hSR.2 t f hf).1, h.pos],
      mul_le_mul_of_nonneg_left (hSR.2 t f hf).2 h.pos.le⟩
  quasiUniform t := by
    rw [h.meshSize_eq, h.cellDiam_eq t]; nlinarith [hMesh.quasiUniform t, h.pos]
  meshSize_le_diamDomain := by
    rw [h.meshSize_eq, h.diamDomain_eq]
    exact mul_le_mul_of_nonneg_left hMesh.meshSize_le_diamDomain h.pos.le
  card_cellFaces_le t := by rw [h.cellFaces_eq]; exact hMesh.card_cellFaces_le t
  cellVol_ge t := by
    rw [h.meshSize_eq, h.cellVol_eq t, mul_pow]
    nlinarith [hMesh.cellVol_ge t, pow_nonneg h.pos.le d]
  cellVol_le t := by
    rw [h.meshSize_eq, h.cellVol_eq t, mul_pow]
    nlinarith [hMesh.cellVol_le t, pow_nonneg h.pos.le d]
  faceArea_ge f := by
    rw [h.meshSize_eq, h.faceArea_eq f, mul_pow]
    nlinarith [hMesh.faceArea_ge f, pow_nonneg h.pos.le (d - 1)]
  faceArea_le f := by
    rw [h.meshSize_eq, h.faceArea_eq f, mul_pow]
    nlinarith [hMesh.faceArea_le f, pow_nonneg h.pos.le (d - 1)]
  cellSet_diam_le t {x y} hx hy := by
    rw [h.cellSet_eq t, Set.mem_smul_set] at hx hy
    rcases hx with ⟨x₀, hx₀, rfl⟩; rcases hy with ⟨y₀, hy₀, rfl⟩
    rw [← smul_sub, norm_smul, Real.norm_of_nonneg h.pos.le, h.cellDiam_eq t]
    exact mul_le_mul_of_nonneg_left (hMesh.cellSet_diam_le t hx₀ hy₀) h.pos.le
  faceSet_diam_le f {x y} hx hy := by
    rw [h.faceSet_eq f, Set.mem_smul_set] at hx hy
    rcases hx with ⟨x₀, hx₀, rfl⟩; rcases hy with ⟨y₀, hy₀, rfl⟩
    rw [← smul_sub, norm_smul, Real.norm_of_nonneg h.pos.le, h.faceDiam_eq f]
    exact mul_le_mul_of_nonneg_left (hMesh.faceSet_diam_le f hx₀ hy₀) h.pos.le
end IsScaledGeomMesh

/-- Homothetic scaling preserves `IsQuasiUniformRegularMesh` with identical constants. -/
theorem isQuasiUniformRegularMesh_scale [Fintype Cell] [Nonempty Cell] [Fintype Face]
    [DecidableEq Face] {G G' : PolytopalGeomMesh d Cell Face} {μ ρ cGeom : ℝ}
    (hScale : IsScaledGeomMesh G G' μ) (hMesh : IsQuasiUniformRegularMesh G ρ cGeom) :
    IsQuasiUniformRegularMesh G' ρ cGeom := hScale.isQuasiUniformRegularMesh hMesh

private lemma measurableSet_smul_pos {μ : ℝ} (hμ : μ ≠ 0) {s : Set (EuclideanSpace ℝ (Fin d))}
    (hs : MeasurableSet s) : MeasurableSet (μ • s) := by
  have hpre : μ • s = (fun x : EuclideanSpace ℝ (Fin d) ↦ μ⁻¹ • x) ⁻¹' s := by
    ext x; simp [Set.mem_smul_set_iff_inv_smul_mem₀ hμ]
  rw [hpre]; exact hs.preimage (continuous_const_smul μ⁻¹).measurable

/-- Explicit homothetic scaling $\mu \cdot G$ of a `PolytopalGeomMesh` by $\mu > 0$. -/
def scaledGeomMesh (G : PolytopalGeomMesh d Cell Face) {μ : ℝ} (hμ : 0 < μ) :
    PolytopalGeomMesh d Cell Face where
  interiorFaces := G.interiorFaces; cellFaces := G.cellFaces
  cellDiam t := μ * G.cellDiam t; faceDiam f := μ * G.faceDiam f
  cellDiam_pos t := mul_pos hμ (G.cellDiam_pos t); faceDiam_pos f := mul_pos hμ (G.faceDiam_pos f)
  dim_pos := G.dim_pos
  domain := μ • G.domain; boundary := μ • G.boundary; cellSet t := μ • G.cellSet t
  faceSet f := μ • G.faceSet f; cellCentroid t := μ • G.cellCentroid t
  faceCentroid f := μ • G.faceCentroid f; diamDomain := μ * G.diamDomain
  diamBoundary := μ * G.diamBoundary; diamDomain_pos := mul_pos hμ G.diamDomain_pos
  diamBoundary_pos := mul_pos hμ G.diamBoundary_pos
  domain_isBounded := G.domain_isBounded.smul₀ μ
  boundary_isBounded := G.boundary_isBounded.smul₀ μ
  diamDomain_eq := by rw [G.diamDomain_eq, metric_diam_smul_pos hμ]
  diamBoundary_eq := by rw [G.diamBoundary_eq, metric_diam_smul_pos hμ]
  cellSet_measurable t := measurableSet_smul_pos hμ.ne' (G.cellSet_measurable t)
  cellSet_isBounded t := (G.cellSet_isBounded t).smul₀ μ
  cellSet_disjoint t₁ t₂ hne := by
    change volume (μ • G.cellSet t₁ ∩ μ • G.cellSet t₂) = 0
    have h0 : volume (G.cellSet t₁ ∩ G.cellSet t₂) = 0 := by
      simpa [AEDisjoint] using G.cellSet_disjoint hne
    rw [← Set.smul_set_inter₀ hμ.ne', volume_smul_pos hμ, h0, mul_zero]
  cellSet_subset t := Set.smul_set_mono (G.cellSet_subset t)
  faceSet_measurable f := measurableSet_smul_pos hμ.ne' (G.faceSet_measurable f)
  faceSet_isBounded f := (G.faceSet_isBounded f).smul₀ μ
  boundaryFaceSet_subset f hf := Set.smul_set_mono (G.boundaryFaceSet_subset f <| by
    simpa [PolytopalMesh.isInteriorFace_iff] using hf)
  faceSet_subset_closure_cellSet t f hf := by
    have himg : ∀ s : Set (EuclideanSpace ℝ (Fin d)),
        (Homeomorph.smulOfNeZero μ hμ.ne') '' s = μ • s := fun _ ↦ rfl
    have hcl : closure (μ • G.cellSet t) = μ • closure (G.cellSet t) := by
      simpa [himg] using ((Homeomorph.smulOfNeZero μ hμ.ne').image_closure (G.cellSet t)).symm
    rw [hcl]
    exact Set.smul_set_mono (G.faceSet_subset_closure_cellSet t f hf)
  cellCentroid_mem t := Set.smul_mem_smul_set (G.cellCentroid_mem t)
  faceCentroid_mem f := Set.smul_mem_smul_set (G.faceCentroid_mem f)
  cellVol_pos t := by rw [volume_real_smul_pos hμ]; exact mul_pos (pow_pos hμ d) (G.cellVol_pos t)
  cellVol_ne_top t := by
    rw [volume_smul_pos hμ]; exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (G.cellVol_ne_top t)
  faceArea_pos f := by
    rw [hausdorffMeasure_face_real_smul_pos G.dim_pos hμ]
    exact mul_pos (pow_pos hμ (d - 1)) (G.faceArea_pos f)
  faceArea_ne_top f := by
    rw [hausdorffMeasure_face_smul_pos G.dim_pos hμ]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (G.faceArea_ne_top f)

theorem isScaledGeomMesh_scaledGeomMesh (G : PolytopalGeomMesh d Cell Face) {μ : ℝ}
    (hμ : 0 < μ) : IsScaledGeomMesh G (scaledGeomMesh G hμ) μ where
  pos := hμ
  domain_eq := rfl
  boundary_eq := rfl
  interiorFaces_eq := rfl
  cellFaces_eq := rfl
  cellSet_eq _ := rfl
  faceSet_eq _ := rfl
  cellCentroid_eq _ := rfl
  faceCentroid_eq _ := rfl
  cellDiam_eq _ := rfl
  faceDiam_eq _ := rfl
  diamDomain_eq := rfl
  diamBoundary_eq := rfl

private lemma scaleMvPoly_totalDegree_le (μ : ℝ) (q : MvPolynomial (Fin d) ℝ) :
    (MvPolynomial.aeval (fun i ↦ MvPolynomial.C μ⁻¹ * MvPolynomial.X i) q).totalDegree ≤
      q.totalDegree := by
  classical
  let φ := MvPolynomial.aeval (R := ℝ) (fun i : Fin d ↦ MvPolynomial.C μ⁻¹ * MvPolynomial.X i)
  conv_lhs => rw [q.as_sum, map_sum]
  refine MvPolynomial.totalDegree_finsetSum_le fun s hs ↦ ?_
  have hmon : φ (MvPolynomial.monomial s (q.coeff s)) =
      MvPolynomial.monomial s (q.coeff s * ∏ i ∈ s.support, (μ⁻¹) ^ s i) := by
    rw [MvPolynomial.monomial_eq, MvPolynomial.monomial_eq]; simp only [φ, Finsupp.prod, map_mul,
      MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq, map_prod, map_pow, MvPolynomial.aeval_X,
      mul_pow, Finset.prod_mul_distrib]; simp_rw [← map_pow]
    rw [← map_prod, ← mul_assoc, ← map_mul]
  rw [hmon]; exact (MvPolynomial.totalDegree_monomial_le _ _).trans (MvPolynomial.le_totalDegree hs)

/-- Polynomial pullback $p'(x) = p(\mu^{-1} x)$ preserving `polySpace d k`. -/
def scalePoly (μ : ℝ) : polySpace d k →ₗ[ℝ] polySpace d k where
  toFun p := ⟨MvPolynomial.aeval (fun i ↦ MvPolynomial.C μ⁻¹ * MvPolynomial.X i) p.1,
    (mem_polySpace_iff).mpr ((scaleMvPoly_totalDegree_le μ p.1).trans ((mem_polySpace_iff).mp p.2))⟩
  map_add' _ _ := by ext1; simp [map_add]
  map_smul' _ _ := by ext1; simp [map_smul]
theorem scalePoly_def (μ : ℝ) (p : polySpace d k) : (scalePoly μ p).1 =
    MvPolynomial.aeval (fun i ↦ MvPolynomial.C μ⁻¹ * MvPolynomial.X i) p.1 := by simp [scalePoly]
@[simp] theorem evalPoly_scalePoly (μ : ℝ) (p : polySpace d k) (x : EuclideanSpace ℝ (Fin d)) :
    evalPoly (scalePoly μ p) x = evalPoly p (μ⁻¹ • x) := by
  rw [evalPoly_def, evalPoly_def, scalePoly_def]
  induction p.1 using MvPolynomial.induction_on' with
  | add f g hf hg => simp only [map_add, hf, hg]
  | monomial n a => simp [MvPolynomial.monomial_eq]

/-- Pullback operator on hybrid polynomial spaces. -/
def scaleHybrid (Cell : Type u) (Face : Type v) (d k : ℕ) (μ : ℝ) :
    HybridSpace Cell Face d k →ₗ[ℝ] HybridSpace Cell Face d k where
  toFun v := (fun t ↦ scalePoly μ (v.1 t), fun f ↦ scalePoly μ (v.2 f))
  map_add' _ _ := by ext <;> simp [map_add]
  map_smul' _ _ := by ext <;> simp [map_smul]
theorem scaleHybrid_def (Cell : Type u) (Face : Type v) (d k : ℕ) (μ : ℝ)
    (v : HybridSpace Cell Face d k) : scaleHybrid Cell Face d k μ v =
      (fun t ↦ scalePoly μ (v.1 t), fun f ↦ scalePoly μ (v.2 f)) := by simp [scaleHybrid]
@[simp] theorem scaleHybrid_fst (Cell : Type u) (Face : Type v) (d k : ℕ) (μ : ℝ)
    (v : HybridSpace Cell Face d k) (t : Cell) :
    (scaleHybrid Cell Face d k μ v).1 t = scalePoly μ (v.1 t) := by simp [scaleHybrid_def]
@[simp] theorem scaleHybrid_snd (Cell : Type u) (Face : Type v) (d k : ℕ) (μ : ℝ)
    (v : HybridSpace Cell Face d k) (f : Face) :
    (scaleHybrid Cell Face d k μ v).2 f = scalePoly μ (v.2 f) := by simp [scaleHybrid_def]

/-- Pullback operator on boundary skeleton spaces across meshes with identical interior faces. -/
def scaleBoundarySkeleton [Fintype Face] [DecidableEq Face] {M M' : PolytopalMesh Cell Face}
    (hInt : M'.interiorFaces = M.interiorFaces) (d k : ℕ) (μ : ℝ) :
    BoundarySkeletonSpace M d k →ₗ[ℝ] BoundarySkeletonSpace M' d k where
  toFun w f := scalePoly μ (w ⟨f.1, by simpa [PolytopalMesh.boundaryFaces_def, hInt] using f.2⟩)
  map_add' _ _ := by ext; simp [map_add]
  map_smul' _ _ := by ext; simp [map_smul]
theorem scaleBoundarySkeleton_def [Fintype Face] [DecidableEq Face]
    {M M' : PolytopalMesh Cell Face} (hInt : M'.interiorFaces = M.interiorFaces) (d k : ℕ) (μ : ℝ)
    (w : BoundarySkeletonSpace M d k) (f : {f : Face // f ∈ M'.boundaryFaces}) :
    scaleBoundarySkeleton hInt d k μ w f =
      scalePoly μ (w ⟨f.1, by simpa [PolytopalMesh.boundaryFaces_def, hInt] using f.2⟩) := by
  simp [scaleBoundarySkeleton]
@[simp] theorem scaleBoundarySkeleton_apply [Fintype Face] [DecidableEq Face]
    {M M' : PolytopalMesh Cell Face} (hInt : M'.interiorFaces = M.interiorFaces) (d k : ℕ) (μ : ℝ)
    (w : BoundarySkeletonSpace M d k) (f : {f : Face // f ∈ M'.boundaryFaces}) :
    scaleBoundarySkeleton hInt d k μ w f =
      scalePoly μ (w ⟨f.1, by simpa [PolytopalMesh.boundaryFaces_def, hInt] using f.2⟩) := by
  simp [scaleBoundarySkeleton_def]
/-- Compatibility of `boundaryTrace` with homothetic hybrid/boundary pullback. -/
theorem boundaryTrace_scaleHybrid [Fintype Face] [DecidableEq Face]
    {G G' : PolytopalGeomMesh d Cell Face} {μ : ℝ} (hScale : IsScaledGeomMesh G G' μ)
    (v : HybridSpace Cell Face d k) :
    boundaryTrace G'.toPolytopalMesh (scaleHybrid Cell Face d k μ v) =
      scaleBoundarySkeleton hScale.interiorFaces_eq d k μ (boundaryTrace G.toPolytopalMesh v) := by
  ext1 f; simp

/-- Scaling invariance of face means under polynomial pullback. -/
theorem faceMean_scalePoly {G G' : PolytopalGeomMesh d Cell Face} {μ : ℝ}
    (hScale : IsScaledGeomMesh G G' μ) (f : Face) (p : polySpace d k) :
    faceMean G' f (scalePoly μ p) = faceMean G f p := by
  have hμ := hScale.pos
  rw [faceMean_def, faceMean_def, hScale.faceArea_eq f, hScale.faceSet_eq f,
    setIntegral_hausdorff_face_smul_pos G.dim_pos hμ]
  simp_rw [evalPoly_scalePoly, inv_smul_smul₀ hμ.ne']
  rw [mul_inv, mul_mul_mul_comm, inv_mul_cancel₀ (pow_pos hμ (d - 1)).ne', one_mul]
/-- Scaling invariance of cell means under polynomial pullback. -/
theorem cellMean_scalePoly {G G' : PolytopalGeomMesh d Cell Face} {μ : ℝ}
    (hScale : IsScaledGeomMesh G G' μ) (t : Cell) (p : polySpace d k) :
    cellMean G' t (scalePoly μ p) = cellMean G t p := by
  have hμ := hScale.pos
  rw [cellMean_def, cellMean_def, hScale.cellVol_eq t, hScale.cellSet_eq t,
    setIntegral_volume_smul_pos hμ]
  simp_rw [evalPoly_scalePoly, inv_smul_smul₀ hμ.ne']
  rw [mul_inv, mul_mul_mul_comm, inv_mul_cancel₀ (pow_pos hμ d).ne', one_mul]
private lemma gradient_evalPoly_scalePoly (μ : ℝ) (p : polySpace d k)
    (x : EuclideanSpace ℝ (Fin d)) :
    ∇ (evalPoly (scalePoly μ p)) x = μ⁻¹ • ∇ (evalPoly p) (μ⁻¹ • x) := by
  have hfderiv : fderiv ℝ (evalPoly (scalePoly μ p)) x =
      μ⁻¹ • fderiv ℝ (evalPoly p) (μ⁻¹ • x) := by
    rw [show evalPoly (scalePoly μ p) = fun y ↦ evalPoly p (μ⁻¹ • y) from
      funext (evalPoly_scalePoly μ p)]
    let L := μ⁻¹ • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d))
    have hcomp := ((differentiable_evalPoly p (L x)).hasFDerivAt).comp x L.hasFDerivAt
    change HasFDerivAt (fun y ↦ evalPoly p (μ⁻¹ • y)) ((fderiv ℝ (evalPoly p) (L x)).comp L) x
      at hcomp
    rw [hcomp.fderiv]; ext v; simp [L, smul_eq_mul]
  dsimp only [gradient]; rw [hfderiv, map_smul]
private lemma setIntegral_cell_grad_scalePoly {μ : ℝ} (hμ : 0 < μ)
    (s : Set (EuclideanSpace ℝ (Fin d))) (p : polySpace d k) :
    (∫ x in μ • s, ‖∇ (evalPoly (scalePoly μ p)) x‖ ^ 2) =
      μ ^ d * (μ⁻¹) ^ 2 * ∫ x in s, ‖∇ (evalPoly p) x‖ ^ 2 := by
  rw [setIntegral_volume_smul_pos hμ]
  simp_rw [gradient_evalPoly_scalePoly μ, inv_smul_smul₀ hμ.ne', norm_smul,
    Real.norm_of_nonneg (inv_nonneg.mpr hμ.le), mul_pow, integral_const_mul, ← mul_assoc]

/-- Scaling invariance of the squared discrete $H^1(\Omega)$-seminorm for $d \ge 2$. -/
theorem discreteH1SeminormSq_scale (hd2 : 2 ≤ d) [Fintype Cell]
    {G G' : PolytopalGeomMesh d Cell Face} {μ : ℝ} (hScale : IsScaledGeomMesh G G' μ)
    (v : HybridSpace Cell Face d k) : discreteH1SeminormSq G' (scaleHybrid Cell Face d k μ v) =
      μ ^ (d - 2) * discreteH1SeminormSq G v := by
  have hμ := hScale.pos; have hμNe := hμ.ne'
  have hpow : μ ^ (d - 1) = μ * μ ^ (d - 2) := by
    conv_lhs => rw [show d - 1 = (d - 2) + 1 by omega, pow_succ']
  have hpowD : μ ^ d * (μ⁻¹) ^ 2 = μ ^ (d - 2) := by
    conv_lhs => rw [show d = (d - 2) + 2 by omega]
    rw [pow_add, mul_assoc, inv_pow, mul_inv_cancel₀ (pow_pos hμ 2).ne', mul_one]
  simp only [discreteH1SeminormSq_def, Finset.mul_sum, scaleHybrid_fst, scaleHybrid_snd]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  rw [hScale.cellSet_eq t, setIntegral_cell_grad_scalePoly hμ, hpowD, hScale.cellFaces_eq,
    hScale.cellDiam_eq t, mul_add, Finset.mul_sum]; congr 1
  refine Finset.sum_congr rfl fun f _ ↦ ?_
  rw [hScale.faceSet_eq f, setIntegral_hausdorff_face_smul_pos G.dim_pos hμ]
  simp_rw [evalPoly_scalePoly, inv_smul_smul₀ hμNe]; rw [hpow, mul_inv]; field_simp [hμNe]

/-- Scaling invariance of the squared discrete $H^{1/2}(\partial\Omega)$-seminorm for $d \ge 2$. -/
theorem discreteHhalfSeminormSq_scale (hd2 : 2 ≤ d) [Fintype Face] [DecidableEq Face]
    {G G' : PolytopalGeomMesh d Cell Face} {μ : ℝ} (hScale : IsScaledGeomMesh G G' μ)
    (w : BoundarySkeletonSpace G.toPolytopalMesh d k) :
    discreteHhalfSeminormSq G' (scaleBoundarySkeleton hScale.interiorFaces_eq d k μ w) =
      μ ^ (d - 2) * discreteHhalfSeminormSq G w := by
  have hμ := hScale.pos; have hμNe := hμ.ne'; have hμdNe : μ ^ d ≠ 0 := (pow_pos hμ d).ne'
  have hpow1 : μ ^ (d - 1) = μ * μ ^ (d - 2) := by
    conv_lhs => rw [show d - 1 = (d - 2) + 1 by omega, pow_succ']
  have hpow2 : μ ^ (d - 1) * μ ^ (d - 1) / μ ^ d = μ ^ (d - 2) := by
    rw [← pow_add, show (d - 1) + (d - 1) = (d - 2) + d by omega, pow_add,
      mul_div_cancel_right₀ _ hμdNe]
  let e : {f : Face // f ∈ G.boundaryFaces} ≃ {f : Face // f ∈ G'.boundaryFaces} :=
    Equiv.subtypeEquivRight fun f ↦ by simp [hScale.boundaryFaces_eq]
  have heCoe : ∀ x, (e x).1 = x.1 := fun _ ↦ rfl
  rw [discreteHhalfSeminormSq_def, discreteHhalfSeminormSq_def, mul_add]; congr 1
  · rw [Finset.mul_sum, ← Equiv.sum_comp e]; refine Finset.sum_congr rfl fun f _ ↦ ?_
    simp only [scaleBoundarySkeleton_apply, heCoe f]
    rw [faceMean_scalePoly hScale f.1 (w f), hScale.faceSet_eq f.1,
      setIntegral_hausdorff_face_smul_pos G.dim_pos hμ]
    simp_rw [evalPoly_scalePoly, inv_smul_smul₀ hμNe]
    rw [hScale.faceDiam_eq f.1, hpow1, mul_inv]; field_simp [hμNe]
  · rw [Finset.mul_sum, ← Equiv.sum_comp e]; refine Finset.sum_congr rfl fun f _ ↦ ?_
    have hmap : Finset.univ.erase (e f) = (Finset.univ.erase f).map e.toEmbedding := by
      ext x; simp [Finset.mem_erase]
    rw [Finset.mul_sum, hmap, Finset.sum_map]; refine Finset.sum_congr rfl fun g _ ↦ ?_
    simp only [Equiv.coe_toEmbedding, scaleBoundarySkeleton_apply, heCoe f, heCoe g]
    rw [faceMean_scalePoly hScale f.1 (w f), faceMean_scalePoly hScale g.1 (w g),
      hScale.faceArea_eq f.1, hScale.faceArea_eq g.1, hScale.centroidDist_eq f.1 g.1, mul_pow]
    set df := (faceMean G f.1 (w f) - faceMean G g.1 (w g)) ^ 2
    rw [show (μ ^ (d - 1) * G.faceArea f.1) * (μ ^ (d - 1) * G.faceArea g.1) *
        (df / (μ ^ d * G.centroidDist f.1 g.1 ^ d)) = (μ ^ (d - 1) * μ ^ (d - 1) / μ ^ d) *
        (G.faceArea f.1 * G.faceArea g.1 * (df / G.centroidDist f.1 g.1 ^ d)) by ring, hpow2]

/-- Homothetic scaling preserves `HasLocalPolyPoincareTrace` with the exact same constant `cLoc`. -/
theorem hasLocalPolyPoincareTrace_scale {G G' : PolytopalGeomMesh d Cell Face} {μ cLoc : ℝ}
    (hScale : IsScaledGeomMesh G G' μ) (hTrace : HasLocalPolyPoincareTrace G cLoc) :
    HasLocalPolyPoincareTrace G' cLoc where
  pos := hTrace.pos
  trace_le k {t f} hf p' := by
    have hμ := hScale.pos
    rw [hScale.cellFaces_eq] at hf
    let p : polySpace d k := scalePoly μ⁻¹ p'
    have hev (x) : evalPoly p' (μ • x) = evalPoly p x := by simp [p]
    have hmean : cellMean G' t p' = cellMean G t p := by
      rw [cellMean_def, cellMean_def, hScale.cellVol_eq t, hScale.cellSet_eq t,
        setIntegral_volume_smul_pos hμ]; simp_rw [hev]
      rw [mul_inv, mul_mul_mul_comm, inv_mul_cancel₀ (pow_pos hμ d).ne', one_mul]
    have hLhs : (∫ x in G'.faceSet f, (evalPoly p' x - cellMean G' t p') ^ 2
          ∂Measure.hausdorffMeasure (d - 1)) = μ ^ (d - 1) * ∫ x in G.faceSet f,
        (evalPoly p x - cellMean G t p) ^ 2 ∂Measure.hausdorffMeasure (d - 1) := by
      rw [hScale.faceSet_eq f, setIntegral_hausdorff_face_smul_pos G.dim_pos hμ, hmean]
      simp_rw [hev]
    have hPoinc := hTrace.trace_le k hf p; rw [hLhs, hScale.cellDiam_eq t]
    let I := ∫ x in G'.cellSet t, ‖∇ (evalPoly p') x‖ ^ 2
    have hGrad : (∫ x in G.cellSet t, ‖∇ (evalPoly p) x‖ ^ 2) = μ ^ 2 * (μ ^ d)⁻¹ * I := by
      dsimp only [I]; rw [hScale.cellSet_eq t, setIntegral_volume_smul_pos hμ]
      simp_rw [show ∀ x, ‖∇ (evalPoly p) x‖ ^ 2 = μ ^ 2 * ‖∇ (evalPoly p') (μ • x)‖ ^ 2 from
        fun x ↦ by dsimp only [p]; rw [gradient_evalPoly_scalePoly μ⁻¹, inv_inv, norm_smul,
          Real.norm_of_nonneg hμ.le, mul_pow], integral_const_mul]
      field_simp [(pow_pos hμ d).ne']
    have hMul : μ ^ (d - 1) * (cLoc * G.cellDiam t * (μ ^ 2 * (μ ^ d)⁻¹ * I)) =
        cLoc * (μ * G.cellDiam t) * I := by
      rw [show μ ^ (d - 1) * (cLoc * G.cellDiam t * (μ ^ 2 * (μ ^ d)⁻¹ * I)) =
        cLoc * (μ * G.cellDiam t) * ((μ ^ (d - 1) * μ) * (μ ^ d)⁻¹) * I by ring,
        ← pow_succ, Nat.sub_add_cancel G.dim_pos, mul_inv_cancel₀ (pow_pos hμ d).ne', mul_one,
        mul_assoc]
    exact (mul_le_mul_of_nonneg_left hPoinc (pow_nonneg hμ.le _)).trans_eq (by rw [hGrad, hMul])

end Scaling
end PaperLib.NumericalAnalysis.HybridHighOrder
