module

public import PaperLib.Geometry.Hyperbolic.DeSitter
public import PaperLib.Geometry.Hyperbolic.ModifiedQuermassintegral
public import PaperLib.Geometry.SpaceForm.ModelMetric
public import Mathlib.Analysis.InnerProductSpace.Spectrum
public import TauCeti.Analysis.InnerProductSpace.ShapeOperator
public import TauCeti.Geometry.Euclidean.Volume.Sphere

/-!
# Space-Form Quermassintegrals, Polar Duals, Mean Radii, and De Sitter Conjecture

Foundational canonical definitions for smooth bounded domains, outward/future unit normals,
Weingarten operators, principal curvatures, Gårding convexity cones, inductive quermassintegrals
$W_k$, model ball/slice profiles $f_k$, mean radii $\zeta_k$, Beltrami boosts, polar duals,
smooth 1-parameter families, and the open de Sitter quermassintegral conjecture across
$\mathbb{S}^{n+1}$, $\mathbb{R}^{n+1}$, $\mathbb{H}^{n+1}$, and $\mathbb{S}_+^{n,1}$.

## Main declarations

* **Ambient spaces & model regions**: `SpaceForm.SphereAmbient`, `SpaceForm.HypAmbient`,
  `SpaceForm.EuclideanAmbient`, `SpaceForm.DeSitterAmbient`, `SpaceForm.deSitterUpper`,
  `SpaceForm.deSitterUpperClosure`, `SpaceForm.deSitterCauchySlice`,
  `SpaceForm.deSitterCoordPt`, `SpaceForm.deSitterCoordSlab`, `SpaceForm.deSitterUpperGraph`,
  `SpaceForm.deSitterCoordSlabConst`, `SpaceForm.deSitterCoordSlice`,
  `SpaceForm.sphereOpenHemisphere`, `SpaceForm.sphereGeodesicBall`, `SpaceForm.hypGeodesicBall`,
  `SpaceForm.euclideanGeodesicBall`, `SpaceForm.beltramiBoost`.
* **Smooth domains, Weingarten operators, principal curvatures, and convexity**:
  `SpaceForm.lorentzWeingarten`, `SpaceForm.IsEuclideanBoundaryChart`,
  `SpaceForm.IsSphereBoundaryChart`, `SpaceForm.IsHypBoundaryChart`,
  `SpaceForm.IsDeSitterGraphChart`, `SpaceForm.IsSmoothEuclideanDomain`,
  `SpaceForm.IsSmoothSphereDomain`, `SpaceForm.IsSmoothHypDomain`,
  `SpaceForm.IsSmoothDeSitterGraph`, `SpaceForm.IsSmoothDeSitterDomain`,
  `SpaceForm.euclideanUnitNormal`, `SpaceForm.sphereUnitNormal`, `SpaceForm.hypUnitNormal`,
  `SpaceForm.deSitterGraphUnitNormal`, `SpaceForm.deSitterUnitNormal`,
  `SpaceForm.euclideanPrincipalCurvatures`, `SpaceForm.spherePrincipalCurvatures`,
  `SpaceForm.hypPrincipalCurvatures`, `SpaceForm.deSitterPrincipalCurvatures`,
  `SpaceForm.IsInGardingCone`, `SpaceForm.IsEuclideanMConvex`, `SpaceForm.IsEuclideanStrictConvex`,
  `SpaceForm.IsSphereMConvex`, `SpaceForm.IsSphereStrictConvex`, `SpaceForm.IsHypMConvex`,
  `SpaceForm.IsHypStrictConvex`, `SpaceForm.IsHypHConvex`, `SpaceForm.IsHypStarshaped`,
  `SpaceForm.IsDeSitterMConvex`, `SpaceForm.IsDeSitterStrictConvex`,
  `SpaceForm.IsDeSitterSubUnitConvex`.
* **Measures, curvature integrals, quermassintegrals, profiles, and mean radii**:
  `SpaceForm.euclideanVol`, `SpaceForm.euclideanArea`, `SpaceForm.euclideanCurvIntegral`,
  `SpaceForm.euclideanQuermass`, `SpaceForm.sphereVol`, `SpaceForm.sphereArea`,
  `SpaceForm.sphereCurvIntegral`, `SpaceForm.sphereQuermass`, `SpaceForm.hypVol`,
  `SpaceForm.hypArea`, `SpaceForm.hypCurvIntegral`, `SpaceForm.hypQuermass`,
  `SpaceForm.deSitterRadialHeight`, `SpaceForm.sphereRadialExt`, `SpaceForm.sphereGradNorm`,
  `SpaceForm.deSitterTilt`, `SpaceForm.deSitterVol`, `SpaceForm.deSitterArea`,
  `SpaceForm.deSitterCurvIntegral`, `SpaceForm.deSitterQuermass`,
  `SpaceForm.euclideanBallProfile`, `SpaceForm.sphereBallProfile`, `SpaceForm.hypBallProfile`,
  `SpaceForm.deSitterSliceProfile`, `SpaceForm.euclideanMeanRadius`, `SpaceForm.sphereMeanRadius`,
  `SpaceForm.hypMeanRadius`, `SpaceForm.deSitterMeanRadius`.
* **Polar duals, benchmark predicates, smooth families, and open conjecture**:
  `SpaceForm.sphereDual`, `SpaceForm.hypDeSitterDual`, `SpaceForm.deSitterHypDual`,
  `SpaceForm.euclideanDual`, `SpaceForm.IsEuclideanGeodesicBall`,
  `SpaceForm.IsSphereGeodesicBall`, `SpaceForm.IsHypGeodesicBall`,
  `SpaceForm.IsIsometricDeSitterSlice`, `SpaceForm.IsSmoothEuclideanFamily`,
  `SpaceForm.IsSmoothSphereFamily`, `SpaceForm.IsSmoothHypFamily`,
  `SpaceForm.IsSmoothDeSitterFamily`, `SpaceForm.DeSitterQuermassConjectureAt`,
  `SpaceForm.DeSitterQuermassConjecture`.
-/

@[expose] public section
open PaperLib.Geometry.GeometricFlow
open PaperLib.Geometry.Hyperboloid
noncomputable section

open Filter Function MeasureTheory Metric Set TauCeti
open scoped ENNReal RealInnerProductSpace Topology

namespace SpaceForm

/-! ### 1. Ambient Space-Form Models, Warped Coordinates, and Beltrami Boosts -/

/-- The unit $(n + 1)$-sphere $\mathbb{S}^{n+1}$ of constant sectional curvature $+1$. -/
abbrev SphereAmbient (n : ℕ) := SphereSpace (n + 1) 1

/-- The unit $(n + 1)$-dimensional hyperbolic space $\mathbb{H}^{n+1}$ of constant sectional
curvature $-1$. -/
abbrev HypAmbient (n : ℕ) := HyperbolicSpace (n + 1) (-1)

/-- The $(n + 1)$-dimensional Euclidean space $\mathbb{R}^{n+1}$. -/
abbrev EuclideanAmbient (n : ℕ) := EuclideanSpace ℝ (Fin (n + 1))

/-- Ambient Minkowski space $\mathbb{R}^{n+1, 1} = \mathbb{R} \times \mathbb{R}^{n+1}$ hosting
$\mathbb{H}^{n+1}$ and de Sitter space $\mathbb{S}^{n, 1}$. -/
abbrev DeSitterAmbient (n : ℕ) := ℝ × EuclideanSpace ℝ (Fin (n + 1))

/-- The upper de Sitter branch $\mathbb{S}_+^{n,1} = \{y \in \mathbb{S}^{n,1} \mid y^0 > 0\}$. -/
def deSitterUpper (n : ℕ) : Set (DeSitterAmbient n) :=
  {y | y ∈ deSitterSpace (EuclideanSpace ℝ (Fin (n + 1))) ∧ 0 < y.1}

/-- The closure $\overline{\mathbb{S}_+^{n,1}} = \{y \in \mathbb{S}^{n,1} \mid y^0 \ge 0\}$ of the
upper de Sitter branch. -/
def deSitterUpperClosure (n : ℕ) : Set (DeSitterAmbient n) :=
  {y | y ∈ deSitterSpace (EuclideanSpace ℝ (Fin (n + 1))) ∧ 0 ≤ y.1}

/-- The initial Cauchy slice $\Sigma_0 = \{y \in \mathbb{S}^{n,1} \mid y^0 = 0\}$ of de Sitter
space. -/
def deSitterCauchySlice (n : ℕ) : Set (DeSitterAmbient n) :=
  {y | y ∈ deSitterSpace (EuclideanSpace ℝ (Fin (n + 1))) ∧ y.1 = 0}

theorem deSitterUpper_def (n : ℕ) :
    deSitterUpper n =
      {y | y ∈ deSitterSpace (EuclideanSpace ℝ (Fin (n + 1))) ∧ 0 < y.1} :=
  rfl

theorem deSitterUpperClosure_def (n : ℕ) :
    deSitterUpperClosure n =
      {y | y ∈ deSitterSpace (EuclideanSpace ℝ (Fin (n + 1))) ∧ 0 ≤ y.1} :=
  rfl

theorem deSitterCauchySlice_def (n : ℕ) :
    deSitterCauchySlice n =
      {y | y ∈ deSitterSpace (EuclideanSpace ℝ (Fin (n + 1))) ∧ y.1 = 0} :=
  rfl

@[simp, grind =] theorem mem_deSitterUpper_iff {n : ℕ} {y : DeSitterAmbient n} :
    y ∈ deSitterUpper n ↔
      y ∈ deSitterSpace (EuclideanSpace ℝ (Fin (n + 1))) ∧ 0 < y.1 :=
  Iff.rfl

@[simp, grind =] theorem mem_deSitterUpperClosure_iff {n : ℕ} {y : DeSitterAmbient n} :
    y ∈ deSitterUpperClosure n ↔
      y ∈ deSitterSpace (EuclideanSpace ℝ (Fin (n + 1))) ∧ 0 ≤ y.1 :=
  Iff.rfl

@[simp, grind =] theorem mem_deSitterCauchySlice_iff {n : ℕ} {y : DeSitterAmbient n} :
    y ∈ deSitterCauchySlice n ↔
      y ∈ deSitterSpace (EuclideanSpace ℝ (Fin (n + 1))) ∧ y.1 = 0 :=
  Iff.rfl

/-- Warped-product coordinate parametrization
$(r, \theta) \mapsto (\sinh r, (\cosh r)\theta)$ of de Sitter space $\mathbb{S}^{n,1}$. -/
def deSitterCoordPt {n : ℕ} (r : ℝ)
    (θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) : DeSitterAmbient n :=
  (Real.sinh r, Real.cosh r • (θ : EuclideanSpace ℝ (Fin (n + 1))))

theorem deSitterCoordPt_def {n : ℕ} (r : ℝ)
    (θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :
    deSitterCoordPt r θ =
      (Real.sinh r, Real.cosh r • (θ : EuclideanSpace ℝ (Fin (n + 1)))) :=
  rfl

/-- Every warped-product point `deSitterCoordPt r θ` lies on de Sitter space $\mathbb{S}^{n,1}$. -/
theorem deSitterCoordPt_mem_deSitterSpace {n : ℕ} (r : ℝ)
    (θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :
    deSitterCoordPt r θ ∈ deSitterSpace (EuclideanSpace ℝ (Fin (n + 1))) := by
  rw [mem_deSitterSpace_iff, deSitterCoordPt_def, TauCeti.lorentzForm_apply,
    real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq,
    norm_eq_of_mem_sphere θ, one_pow, mul_one]
  linarith [Real.cosh_sq_sub_sinh_sq r]

@[grind =] theorem deSitterCoordPt_mem_deSitterUpper_iff {n : ℕ} {r : ℝ}
    {θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1} :
    deSitterCoordPt r θ ∈ deSitterUpper n ↔ 0 < r := by
  rw [mem_deSitterUpper_iff]
  refine ⟨fun h ↦ Real.sinh_pos_iff.mp (by simpa [deSitterCoordPt_def] using h.2), fun hr ↦ ?_⟩
  exact ⟨deSitterCoordPt_mem_deSitterSpace r θ,
    by simpa [deSitterCoordPt_def] using Real.sinh_pos_iff.mpr hr⟩

@[grind =] theorem deSitterCoordPt_mem_deSitterUpperClosure_iff {n : ℕ} {r : ℝ}
    {θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1} :
    deSitterCoordPt r θ ∈ deSitterUpperClosure n ↔ 0 ≤ r := by
  rw [mem_deSitterUpperClosure_iff]
  refine ⟨fun h ↦ Real.sinh_nonneg_iff.mp (by simpa [deSitterCoordPt_def] using h.2), fun hr ↦ ?_⟩
  exact ⟨deSitterCoordPt_mem_deSitterSpace r θ,
    by simpa [deSitterCoordPt_def] using Real.sinh_nonneg_iff.mpr hr⟩

/-- Injectivity of the warped-product parametrization `deSitterCoordPt`. -/
theorem deSitterCoordPt_injective {n : ℕ} :
    Injective (fun p : ℝ × Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 ↦
      deSitterCoordPt p.1 p.2) := by
  rintro ⟨r₁, θ₁⟩ ⟨r₂, θ₂⟩ h
  have h1 : Real.sinh r₁ = Real.sinh r₂ := congrArg Prod.fst h
  obtain rfl : r₁ = r₂ := Real.sinh_strictMono.injective h1
  have h2 : Real.cosh r₁ • (θ₁ : EuclideanSpace ℝ (Fin (n + 1))) =
      Real.cosh r₁ • (θ₂ : EuclideanSpace ℝ (Fin (n + 1))) := congrArg Prod.snd h
  have hθ : (θ₁ : EuclideanSpace ℝ (Fin (n + 1))) = (θ₂ : EuclideanSpace ℝ (Fin (n + 1))) :=
    smul_right_injective _ (Real.cosh_pos r₁).ne' h2
  exact Prod.ext rfl (Subtype.ext hθ)

/-- Coordinate-slab region $\{(\sinh r, (\cosh r)\theta) \mid \theta \in S^n,\,
0 \le r \le \rho(\theta)\}$ in $\overline{\mathbb{S}_+^{n,1}}$ enclosed between $\Sigma_0$ and the
graph of $\rho$. -/
def deSitterCoordSlab {n : ℕ}
    (ρ : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 → ℝ) : Set (DeSitterAmbient n) :=
  {y | ∃ (θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) (r : ℝ),
    0 ≤ r ∧ r ≤ ρ θ ∧ y = deSitterCoordPt r θ}

/-- Upper graph hypersurface
$\{(\sinh \rho(\theta), (\cosh \rho(\theta))\theta) \mid \theta \in S^n\}$ in de Sitter space. -/
def deSitterUpperGraph {n : ℕ}
    (ρ : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 → ℝ) : Set (DeSitterAmbient n) :=
  {y | ∃ θ, y = deSitterCoordPt (ρ θ) θ}

/-- Constant-height de Sitter coordinate slab $B_s^* = \{0 \le r \le s\}$. -/
def deSitterCoordSlabConst (n : ℕ) (s : ℝ) : Set (DeSitterAmbient n) :=
  deSitterCoordSlab (fun _ ↦ s)

/-- Constant-height de Sitter coordinate slice $\Sigma_s = \{r = s\}$. -/
def deSitterCoordSlice (n : ℕ) (s : ℝ) : Set (DeSitterAmbient n) :=
  deSitterUpperGraph (fun _ ↦ s)

theorem deSitterCoordSlab_def {n : ℕ}
    (ρ : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 → ℝ) :
    deSitterCoordSlab ρ =
      {y | ∃ (θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) (r : ℝ),
        0 ≤ r ∧ r ≤ ρ θ ∧ y = deSitterCoordPt r θ} :=
  rfl

theorem deSitterUpperGraph_def {n : ℕ}
    (ρ : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 → ℝ) :
    deSitterUpperGraph ρ = {y | ∃ θ, y = deSitterCoordPt (ρ θ) θ} := rfl

theorem deSitterCoordSlabConst_def (n : ℕ) (s : ℝ) :
    deSitterCoordSlabConst n s = deSitterCoordSlab (fun _ ↦ s) := rfl

theorem deSitterCoordSlice_def (n : ℕ) (s : ℝ) :
    deSitterCoordSlice n s = deSitterUpperGraph (fun _ ↦ s) := rfl

/-- The open hemisphere $\mathcal{H}(z) = \{x \in \mathbb{S}^{n+1} \mid \langle x, z \rangle > 0\}$
centered at $z \in \mathbb{S}^{n+1}$. -/
def sphereOpenHemisphere {n : ℕ} (z : SphereAmbient n) : Set (SphereAmbient n) :=
  {x | 0 < ⟪(x.val : EuclideanSpace ℝ (Fin (n + 2))),
    (z.val : EuclideanSpace ℝ (Fin (n + 2)))⟫}

/-- Closed geodesic ball of radius $r$ around $z$ in $\mathbb{S}^{n+1}$. -/
def sphereGeodesicBall {n : ℕ} (z : SphereAmbient n) (r : ℝ) : Set (SphereAmbient n) :=
  Metric.closedBall z r

/-- Closed geodesic ball of radius $r$ around $z$ in $\mathbb{H}^{n+1}$. -/
def hypGeodesicBall {n : ℕ} (z : HypAmbient n) (r : ℝ) : Set (HypAmbient n) :=
  Metric.closedBall z r

/-- Closed geodesic ball of radius $r$ around $z$ in $\mathbb{R}^{n+1}$. -/
def euclideanGeodesicBall {n : ℕ} (z : EuclideanAmbient n) (r : ℝ) : Set (EuclideanAmbient n) :=
  Metric.closedBall z r

theorem sphereOpenHemisphere_def {n : ℕ} (z : SphereAmbient n) :
    sphereOpenHemisphere z = {x | 0 < ⟪(x.val : EuclideanSpace ℝ (Fin (n + 2))),
      (z.val : EuclideanSpace ℝ (Fin (n + 2)))⟫} := rfl

theorem sphereGeodesicBall_def {n : ℕ} (z : SphereAmbient n) (r : ℝ) :
    sphereGeodesicBall z r = Metric.closedBall z r := rfl

theorem hypGeodesicBall_def {n : ℕ} (z : HypAmbient n) (r : ℝ) :
    hypGeodesicBall z r = Metric.closedBall z r := rfl

theorem euclideanGeodesicBall_def {n : ℕ} (z : EuclideanAmbient n) (r : ℝ) :
    euclideanGeodesicBall z r = Metric.closedBall z r := rfl

/-- The Beltrami Lorentz boost $L_z \in \mathrm{SO}^+(1, n + 1)$ mapping $e_0 = (1, 0)$ to
$z = (z^0, \bar{z}) \in \mathbb{H}^{n+1}$. -/
def beltramiBoost {n : ℕ} (z : HypAmbient n) : DeSitterAmbient n →L[ℝ] DeSitterAmbient n :=
  let z0 : ℝ := (z.toHyperboloid : DeSitterAmbient n).1
  let zbar : EuclideanSpace ℝ (Fin (n + 1)) := (z.toHyperboloid : DeSitterAmbient n).2
  { toFun := fun v ↦
      (z0 * v.1 + ⟪zbar, v.2⟫,
        v.2 + (v.1 + ⟪zbar, v.2⟫ / (1 + z0)) • zbar)
    map_add' := fun u v ↦ Prod.ext (by simp [inner_add_right]; ring)
      (by simp only [Prod.snd_add, Prod.fst_add, inner_add_right, add_div, add_smul]; module)
    map_smul' := fun c v ↦ Prod.ext (by simp [real_inner_smul_right]; ring)
      (by simp only [Prod.smul_snd, Prod.smul_fst, smul_eq_mul, real_inner_smul_right,
        RingHom.id_apply, mul_div_assoc, smul_add, smul_smul]; module)
    cont := by fun_prop }

@[grind =] theorem beltramiBoost_apply {n : ℕ} (z : HypAmbient n) (v : DeSitterAmbient n) :
    beltramiBoost z v =
      ((z.toHyperboloid : DeSitterAmbient n).1 * v.1 +
          ⟪(z.toHyperboloid : DeSitterAmbient n).2, v.2⟫,
        v.2 + (v.1 + ⟪(z.toHyperboloid : DeSitterAmbient n).2, v.2⟫ /
          (1 + (z.toHyperboloid : DeSitterAmbient n).1)) •
          (z.toHyperboloid : DeSitterAmbient n).2) :=
  rfl

/-- The Beltrami boost `beltramiBoost z` maps the basepoint `e₀` to `z`. -/
@[grind =] theorem beltramiBoost_origin_pt {n : ℕ} (z : HypAmbient n) :
    beltramiBoost z ((HyperbolicSpace.origin : HypAmbient n).toHyperboloid : DeSitterAmbient n) =
      (z.toHyperboloid : DeSitterAmbient n) := by
  simp [beltramiBoost_apply]

/-! ### 2. Weingarten Operators, Smooth Domains, Normals, and Principal Curvatures -/

/-- The Lorentzian Weingarten operator at `0` of a local chart `φ : EuclideanSpace ℝ (Fin n) →
DeSitterAmbient n` with respect to the unit normal `ν`, defined by
`⟪lorentzWeingarten φ ν v, w⟫ = lorentzForm (-ν) (D²φ(0)(v, w))`. -/
def lorentzWeingarten {n : ℕ} (φ : EuclideanSpace ℝ (Fin n) → DeSitterAmbient n)
    (ν : DeSitterAmbient n) : Module.End ℝ (EuclideanSpace ℝ (Fin n)) :=
  { toFun := fun v ↦
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm
        ((TauCeti.lorentzForm (-ν)).comp (fderiv ℝ (fderiv ℝ φ) 0 v))
    map_add' := fun u v ↦ by
      rw [map_add, ContinuousLinearMap.comp_add, map_add]
    map_smul' := fun c v ↦ by
      rw [map_smul, ContinuousLinearMap.comp_smul, map_smul]; rfl }

@[simp, grind =] theorem inner_lorentzWeingarten_apply {n : ℕ}
    (φ : EuclideanSpace ℝ (Fin n) → DeSitterAmbient n) (ν : DeSitterAmbient n)
    (v w : EuclideanSpace ℝ (Fin n)) :
    ⟪lorentzWeingarten φ ν v, w⟫ =
      TauCeti.lorentzForm (-ν) (fderiv ℝ (fderiv ℝ φ) 0 v w) := by
  change ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n)))
    ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm
      ((TauCeti.lorentzForm (-ν)).comp (fderiv ℝ (fderiv ℝ φ) 0 v)))) w = _
  rw [LinearIsometryEquiv.apply_symm_apply]; rfl

/-- The Lorentzian Weingarten operator of a $C^2$ chart at `0` is self-adjoint. -/
theorem isSymmetric_lorentzWeingarten {n : ℕ}
    {φ : EuclideanSpace ℝ (Fin n) → DeSitterAmbient n} (hφ : ContDiffAt ℝ 2 φ 0)
    (ν : DeSitterAmbient n) : (lorentzWeingarten φ ν).IsSymmetric := by
  intro v w
  rw [inner_lorentzWeingarten_apply, real_inner_comm, inner_lorentzWeingarten_apply,
    (hφ.isSymmSndFDerivAt (by simp)).eq v w]

/-- The Euclidean/spherical shape operator `TauCeti.shapeOperator φ 0 (-ν)` of a $C^2$ chart
orthonormal at `0` is self-adjoint. -/
theorem isSymmetric_shapeOperator_of_orthonormal {n : ℕ} {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {φ : EuclideanSpace ℝ (Fin n) → E} (hφ : ContDiffAt ℝ 2 φ 0)
    (hIso : ∀ v w, ⟪fderiv ℝ φ 0 v, fderiv ℝ φ 0 w⟫ = ⟪v, w⟫) (ν : E) :
    (TauCeti.shapeOperator φ 0 (-ν)).IsSymmetric := by
  intro v w
  have h1 := hφ.inner_fderiv_shapeOperator_apply_comm (-ν) v w
  rwa [hIso, hIso] at h1

/-- Degree-0 homogeneous radial extension of a function `ρ : S^n → ℝ` to `ℝ^{n+1}`. -/
def sphereRadialExt {n : ℕ} (ρ : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 → ℝ)
    (x : EuclideanSpace ℝ (Fin (n + 1))) : ℝ :=
  if hx : x = 0 then 0
  else ρ ⟨‖x‖⁻¹ • x, by
    rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg x)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]⟩

/-- Norm of the spherical gradient $|D\rho(\theta)|$ on $S^n$. -/
def sphereGradNorm {n : ℕ} (ρ : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 → ℝ)
    (θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) : ℝ :=
  ‖fderiv ℝ (sphereRadialExt ρ) (θ : EuclideanSpace ℝ (Fin (n + 1)))‖

/-- De Sitter spacelike tilt factor
$v(\theta) = \sqrt{1 - \cosh^{-2}\rho(\theta)\,|D\rho(\theta)|^2}$. -/
def deSitterTilt {n : ℕ} (ρ : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 → ℝ)
    (θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) : ℝ :=
  Real.sqrt (1 - (sphereGradNorm ρ θ / Real.cosh (ρ θ)) ^ 2)

theorem sphereRadialExt_def {n : ℕ}
    (ρ : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 → ℝ)
    (x : EuclideanSpace ℝ (Fin (n + 1))) :
    sphereRadialExt ρ x =
      if hx : x = 0 then 0
      else ρ ⟨‖x‖⁻¹ • x, by
        rw [mem_sphere_zero_iff_norm, norm_smul,
          Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg x)),
          inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]⟩ :=
  rfl

@[simp, grind =] theorem sphereRadialExt_of_mem_sphere {n : ℕ}
    (ρ : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 → ℝ)
    (θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :
    sphereRadialExt ρ (θ : EuclideanSpace ℝ (Fin (n + 1))) = ρ θ := by
  have hne : (θ : EuclideanSpace ℝ (Fin (n + 1))) ≠ 0 := fun h0 ↦ by
    have h1 := norm_eq_of_mem_sphere θ; simp [h0] at h1
  rw [sphereRadialExt_def]; split_ifs with h0
  · exact absurd h0 hne
  · congr 1; apply Subtype.ext; simp [norm_eq_of_mem_sphere θ]

theorem sphereGradNorm_def {n : ℕ}
    (ρ : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 → ℝ)
    (θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :
    sphereGradNorm ρ θ = ‖fderiv ℝ (sphereRadialExt ρ) (θ : EuclideanSpace ℝ (Fin (n + 1)))‖ :=
  rfl

theorem deSitterTilt_def {n : ℕ}
    (ρ : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 → ℝ)
    (θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :
    deSitterTilt ρ θ = Real.sqrt (1 - (sphereGradNorm ρ θ / Real.cosh (ρ θ)) ^ 2) :=
  rfl

@[simp] theorem deSitterTilt_const {n : ℕ} (s : ℝ)
    (θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :
    deSitterTilt (fun _ ↦ s) θ = 1 := by
  have hθ : (θ : EuclideanSpace ℝ (Fin (n + 1))) ≠ 0 := fun h0 ↦ by
    have h1 := norm_eq_of_mem_sphere θ; simp [h0] at h1
  have hEq : sphereRadialExt (fun _ ↦ s) =ᶠ[𝓝 (θ : EuclideanSpace ℝ (Fin (n + 1)))]
      Function.const _ s := by
    filter_upwards [isOpen_ne.mem_nhds hθ] with x hx
    simp [sphereRadialExt_def, hx]
  rw [deSitterTilt_def, sphereGradNorm_def, hEq.fderiv_eq, fderiv_const]
  simp

/-- A smooth ($C^\infty$) orthonormal-at-0 outward boundary chart of `K : Set (EuclideanAmbient n)`
at a boundary point `p`. -/
def IsEuclideanBoundaryChart {n : ℕ} (K : Set (EuclideanAmbient n)) (p : EuclideanAmbient n)
    (φ ν : EuclideanSpace ℝ (Fin n) → EuclideanAmbient n) : Prop :=
  ∃ r > 0, ∃ δ > 0, ∃ U : Set (EuclideanAmbient n),
    IsOpen U ∧ p ∈ U ∧ φ 0 = p ∧
    ContDiffOn ℝ ⊤ φ (Metric.ball 0 r) ∧ ContDiffOn ℝ ⊤ ν (Metric.ball 0 r) ∧
    (∀ y ∈ Metric.ball 0 r, ‖ν y‖ = 1 ∧ ∀ v, ⟪fderiv ℝ φ y v, ν y⟫ = 0) ∧
    (∀ v w, ⟪fderiv ℝ φ 0 v, fderiv ℝ φ 0 w⟫ = ⟪v, w⟫) ∧
    InjOn (fun q : EuclideanSpace ℝ (Fin n) × ℝ ↦ φ q.1 + q.2 • ν q.1)
      (Metric.ball 0 r ×ˢ Ioo (-δ) δ) ∧
    (fun q : EuclideanSpace ℝ (Fin n) × ℝ ↦ φ q.1 + q.2 • ν q.1) ''
      (Metric.ball 0 r ×ˢ Ioo (-δ) δ) = U ∧
    ∀ y ∈ Metric.ball 0 r, ∀ s ∈ Ioo (-δ) δ, (φ y + s • ν y ∈ K ↔ s ≤ 0)

/-- A smooth ($C^\infty$) orthonormal-at-0 outward boundary chart of `K : Set (SphereAmbient n)`
at a boundary point `p`. -/
def IsSphereBoundaryChart {n : ℕ} (K : Set (SphereAmbient n)) (p : SphereAmbient n)
    (φ ν : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (n + 2))) : Prop :=
  ∃ r > 0, ∃ δ > 0, ∃ U : Set (SphereAmbient n),
    IsOpen U ∧ p ∈ U ∧ φ 0 = (p.val : EuclideanSpace ℝ (Fin (n + 2))) ∧
    ContDiffOn ℝ ⊤ φ (Metric.ball 0 r) ∧ ContDiffOn ℝ ⊤ ν (Metric.ball 0 r) ∧
    (∀ y ∈ Metric.ball 0 r, ‖φ y‖ = 1 ∧ ‖ν y‖ = 1 ∧ ⟪φ y, ν y⟫ = 0 ∧
      ∀ v, ⟪fderiv ℝ φ y v, ν y⟫ = 0) ∧
    (∀ v w, ⟪fderiv ℝ φ 0 v, fderiv ℝ φ 0 w⟫ = ⟪v, w⟫) ∧
    (∀ x ∈ U, ∃! q ∈ Metric.ball 0 r ×ˢ Ioo (-δ) δ,
      (x.val : EuclideanSpace ℝ (Fin (n + 2))) = Real.cos q.2 • φ q.1 + Real.sin q.2 • ν q.1) ∧
    ∀ y ∈ Metric.ball 0 r, ∀ s ∈ Ioo (-δ) δ, ∀ x : SphereAmbient n,
      (x.val : EuclideanSpace ℝ (Fin (n + 2))) = Real.cos s • φ y + Real.sin s • ν y →
        x ∈ U ∧ (x ∈ K ↔ s ≤ 0)

/-- A smooth ($C^\infty$) orthonormal-at-0 outward boundary chart of `K : Set (HypAmbient n)`
at a boundary point `p`. -/
def IsHypBoundaryChart {n : ℕ} (K : Set (HypAmbient n)) (p : HypAmbient n)
    (φ ν : EuclideanSpace ℝ (Fin n) → DeSitterAmbient n) : Prop :=
  ∃ r > 0, ∃ δ > 0, ∃ U : Set (HypAmbient n),
    IsOpen U ∧ p ∈ U ∧ φ 0 = (p.toHyperboloid : DeSitterAmbient n) ∧
    ContDiffOn ℝ ⊤ φ (Metric.ball 0 r) ∧ ContDiffOn ℝ ⊤ ν (Metric.ball 0 r) ∧
    (∀ y ∈ Metric.ball 0 r, φ y ∈ TauCeti.hyperboloid (EuclideanSpace ℝ (Fin (n + 1))) ∧
      TauCeti.lorentzForm (ν y) (ν y) = 1 ∧ TauCeti.lorentzForm (φ y) (ν y) = 0 ∧
      ∀ v, TauCeti.lorentzForm (fderiv ℝ φ y v) (ν y) = 0) ∧
    (∀ v w, TauCeti.lorentzForm (fderiv ℝ φ 0 v) (fderiv ℝ φ 0 w) = ⟪v, w⟫) ∧
    (∀ x ∈ U, ∃! q ∈ Metric.ball 0 r ×ˢ Ioo (-δ) δ,
      (x.toHyperboloid : DeSitterAmbient n) = Real.cosh q.2 • φ q.1 + Real.sinh q.2 • ν q.1) ∧
    ∀ y ∈ Metric.ball 0 r, ∀ s ∈ Ioo (-δ) δ, ∀ x : HypAmbient n,
      (x.toHyperboloid : DeSitterAmbient n) = Real.cosh s • φ y + Real.sinh s • ν y →
        x ∈ U ∧ (x ∈ K ↔ s ≤ 0)

/-- A local $C^\infty$ Lorentz-orthonormal-at-0 chart of the de Sitter upper graph
`deSitterUpperGraph ρ` centered at `θ`. -/
def IsDeSitterGraphChart {n : ℕ}
    (ρ : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 → ℝ)
    (θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)
    (φ : EuclideanSpace ℝ (Fin n) → DeSitterAmbient n) : Prop :=
  ∃ r > 0, ∃ U : Set (DeSitterAmbient n),
    IsOpen U ∧ deSitterCoordPt (ρ θ) θ ∈ U ∧
    φ 0 = deSitterCoordPt (ρ θ) θ ∧ ContDiffOn ℝ ⊤ φ (Metric.ball 0 r) ∧
    InjOn φ (Metric.ball 0 r) ∧ φ '' Metric.ball 0 r = U ∩ deSitterUpperGraph ρ ∧
    ∀ v w, TauCeti.lorentzForm (fderiv ℝ φ 0 v) (fderiv ℝ φ 0 w) = ⟪v, w⟫

/-- A smooth ($C^\infty$) bounded domain `K ⊂ ℝ^{n+1}` with nonempty interior. -/
def IsSmoothEuclideanDomain {n : ℕ} (K : Set (EuclideanAmbient n)) : Prop :=
  IsCompact K ∧ (interior K).Nonempty ∧ ∀ p ∈ frontier K, ∃ φ ν, IsEuclideanBoundaryChart K p φ ν

/-- A smooth ($C^\infty$) bounded domain `K ⊂ 𝕊^{n+1}` with nonempty interior. -/
def IsSmoothSphereDomain {n : ℕ} (K : Set (SphereAmbient n)) : Prop :=
  IsCompact K ∧ (interior K).Nonempty ∧ ∀ p ∈ frontier K, ∃ φ ν, IsSphereBoundaryChart K p φ ν

/-- A smooth ($C^\infty$) bounded domain `K ⊂ ℍ^{n+1}` with nonempty interior. -/
def IsSmoothHypDomain {n : ℕ} (K : Set (HypAmbient n)) : Prop :=
  IsCompact K ∧ (interior K).Nonempty ∧ ∀ p ∈ frontier K, ∃ φ ν, IsHypBoundaryChart K p φ ν

/-- A smooth ($C^\infty$) strictly positive spacelike radial graph `ρ : S^n → (0, ∞)` in
$\mathbb{S}_+^{n,1}$. -/
def IsSmoothDeSitterGraph {n : ℕ}
    (ρ : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 → ℝ) : Prop :=
  ContDiffOn ℝ ⊤ (sphereRadialExt ρ) {x | x ≠ 0} ∧
    ∀ θ, 0 < ρ θ ∧ sphereGradNorm ρ θ < Real.cosh (ρ θ)

/-- A smooth bounded spacelike domain `K ⊂ \overline{\mathbb{S}_+^{n,1}}` enclosed between
$\Sigma_0$ and a smooth spacelike graph $\partial^+ K$. -/
def IsSmoothDeSitterDomain {n : ℕ} (K : Set (DeSitterAmbient n)) : Prop :=
  ∃ ρ : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 → ℝ,
    IsSmoothDeSitterGraph ρ ∧ K = deSitterCoordSlab ρ

/-- Radial height function $\rho(\theta) = \sup\{r \ge 0 \mid (\sinh r, (\cosh r)\theta) \in K\}$
recovering the upper graph height of a de Sitter coordinate slab. -/
def deSitterRadialHeight {n : ℕ} (K : Set (DeSitterAmbient n))
    (θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) : ℝ :=
  sSup {r : ℝ | 0 ≤ r ∧ deSitterCoordPt r θ ∈ K}

theorem isSmoothEuclideanDomain_iff {n : ℕ} {K : Set (EuclideanAmbient n)} :
    IsSmoothEuclideanDomain K ↔
      IsCompact K ∧ (interior K).Nonempty ∧
        ∀ p ∈ frontier K, ∃ φ ν, IsEuclideanBoundaryChart K p φ ν := Iff.rfl

theorem isSmoothSphereDomain_iff {n : ℕ} {K : Set (SphereAmbient n)} :
    IsSmoothSphereDomain K ↔
      IsCompact K ∧ (interior K).Nonempty ∧
        ∀ p ∈ frontier K, ∃ φ ν, IsSphereBoundaryChart K p φ ν := Iff.rfl

theorem isSmoothHypDomain_iff {n : ℕ} {K : Set (HypAmbient n)} :
    IsSmoothHypDomain K ↔
      IsCompact K ∧ (interior K).Nonempty ∧
        ∀ p ∈ frontier K, ∃ φ ν, IsHypBoundaryChart K p φ ν := Iff.rfl

theorem isSmoothDeSitterGraph_iff {n : ℕ}
    {ρ : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 → ℝ} :
    IsSmoothDeSitterGraph ρ ↔
      ContDiffOn ℝ ⊤ (sphereRadialExt ρ) {x | x ≠ 0} ∧
        ∀ θ, 0 < ρ θ ∧ sphereGradNorm ρ θ < Real.cosh (ρ θ) := Iff.rfl

theorem isSmoothDeSitterDomain_iff {n : ℕ} {K : Set (DeSitterAmbient n)} :
    IsSmoothDeSitterDomain K ↔
      ∃ ρ : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 → ℝ,
        IsSmoothDeSitterGraph ρ ∧ K = deSitterCoordSlab ρ := Iff.rfl

theorem deSitterRadialHeight_def {n : ℕ} (K : Set (DeSitterAmbient n))
    (θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :
    deSitterRadialHeight K θ = sSup {r : ℝ | 0 ≤ r ∧ deSitterCoordPt r θ ∈ K} := rfl

/-- Outward unit normal of `K ⊂ ℝ^{n+1}` at `p ∈ frontier K` (totalized to `0` off smooth
boundary points). -/
def euclideanUnitNormal {n : ℕ} (K : Set (EuclideanAmbient n)) (p : EuclideanAmbient n) :
    EuclideanAmbient n := by
  classical
  exact if h : ∃ φ ν, IsEuclideanBoundaryChart K p φ ν
    then h.choose_spec.choose 0 else 0

/-- Outward unit normal of `K ⊂ 𝕊^{n+1}` at `p ∈ frontier K` in $\mathbb{R}^{n+2}$
(totalized to `0` off smooth boundary points). -/
def sphereUnitNormal {n : ℕ} (K : Set (SphereAmbient n)) (p : SphereAmbient n) :
    EuclideanSpace ℝ (Fin (n + 2)) := by
  classical
  exact if h : ∃ φ ν, IsSphereBoundaryChart K p φ ν
    then h.choose_spec.choose 0 else 0

/-- Outward unit normal of `K ⊂ ℍ^{n+1}` at `p ∈ frontier K` in $\mathbb{R}^{n+1, 1}$
(totalized to `0` off smooth boundary points). -/
def hypUnitNormal {n : ℕ} (K : Set (HypAmbient n)) (p : HypAmbient n) :
    DeSitterAmbient n := by
  classical
  exact if h : ∃ φ ν, IsHypBoundaryChart K p φ ν
    then h.choose_spec.choose 0 else 0

/-- At any smooth boundary point of `K ⊂ ℍ^{n+1}`, the outward unit normal `hypUnitNormal K p`
has Lorentzian squared norm `1`. -/
theorem lorentzForm_hypUnitNormal_self {n : ℕ} (K : Set (HypAmbient n)) (p : HypAmbient n)
    (h : ∃ φ ν, IsHypBoundaryChart K p φ ν) :
    TauCeti.lorentzForm (hypUnitNormal K p) (hypUnitNormal K p) = 1 := by
  classical
  simp only [hypUnitNormal, h, ↓reduceDIte]
  obtain ⟨r, hr, _, _, _, _, _, _, _, _, hunit, _⟩ := h.choose_spec.choose_spec
  exact (hunit 0 (Metric.mem_ball_self hr)).2.1

/-- Future-directed timelike unit normal $\nu = v^{-1}(\partial_r + \cosh^{-2}\rho\, D\rho)$ of a
de Sitter graph `deSitterUpperGraph ρ` at `θ`. -/
def deSitterGraphUnitNormal {n : ℕ}
    (ρ : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 → ℝ)
    (θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) : DeSitterAmbient n :=
  let g : EuclideanSpace ℝ (Fin (n + 1)) :=
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin (n + 1)))).symm
      (fderiv ℝ (sphereRadialExt ρ) (θ : EuclideanSpace ℝ (Fin (n + 1))))
  (deSitterTilt ρ θ)⁻¹ •
    (Real.cosh (ρ θ),
      Real.sinh (ρ θ) • (θ : EuclideanSpace ℝ (Fin (n + 1))) + (Real.cosh (ρ θ))⁻¹ • g)

/-- Future-directed timelike unit normal of a de Sitter domain `K` along $\partial^+ K$. -/
def deSitterUnitNormal {n : ℕ} (K : Set (DeSitterAmbient n))
    (θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) : DeSitterAmbient n :=
  deSitterGraphUnitNormal (deSitterRadialHeight K) θ

theorem deSitterGraphUnitNormal_def {n : ℕ}
    (ρ : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 → ℝ)
    (θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :
    deSitterGraphUnitNormal ρ θ =
      (deSitterTilt ρ θ)⁻¹ •
        (Real.cosh (ρ θ),
          Real.sinh (ρ θ) • (θ : EuclideanSpace ℝ (Fin (n + 1))) +
            (Real.cosh (ρ θ))⁻¹ •
              (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin (n + 1)))).symm
                (fderiv ℝ (sphereRadialExt ρ) (θ : EuclideanSpace ℝ (Fin (n + 1))))) :=
  rfl

theorem deSitterUnitNormal_def {n : ℕ} (K : Set (DeSitterAmbient n))
    (θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :
    deSitterUnitNormal K θ = deSitterGraphUnitNormal (deSitterRadialHeight K) θ := rfl

/-- Sorted principal curvatures $(\kappa_1, \dots, \kappa_n)$ of `K ⊂ ℝ^{n+1}` at
`p ∈ frontier K` (totalized to `0` off smooth boundary points). -/
def euclideanPrincipalCurvatures {n : ℕ} (K : Set (EuclideanAmbient n))
    (p : EuclideanAmbient n) : Fin n → ℝ := by
  classical
  exact if h : ∃ φ ν, IsEuclideanBoundaryChart K p φ ν then
    let φ := h.choose
    let ν := h.choose_spec.choose
    let hc := h.choose_spec.choose_spec
    let htup := hc.choose_spec.2.choose_spec.2.choose_spec
    have hSymm : (TauCeti.shapeOperator φ 0 (-ν 0)).IsSymmetric :=
      isSymmetric_shapeOperator_of_orthonormal
        ((htup.2.2.2.1.contDiffAt (Metric.ball_mem_nhds 0 hc.choose_spec.1)).of_le (by simp))
        htup.2.2.2.2.2.2.1 (ν 0)
    hSymm.eigenvalues (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := n))
  else 0

/-- Sorted principal curvatures $(\kappa_1, \dots, \kappa_n)$ of `K ⊂ 𝕊^{n+1}` at
`p ∈ frontier K` (totalized to `0` off smooth boundary points). -/
def spherePrincipalCurvatures {n : ℕ} (K : Set (SphereAmbient n))
    (p : SphereAmbient n) : Fin n → ℝ := by
  classical
  exact if h : ∃ φ ν, IsSphereBoundaryChart K p φ ν then
    let φ := h.choose
    let ν := h.choose_spec.choose
    let hc := h.choose_spec.choose_spec
    let htup := hc.choose_spec.2.choose_spec.2.choose_spec
    have hSymm : (TauCeti.shapeOperator φ 0 (-ν 0)).IsSymmetric :=
      isSymmetric_shapeOperator_of_orthonormal
        ((htup.2.2.2.1.contDiffAt (Metric.ball_mem_nhds 0 hc.choose_spec.1)).of_le (by simp))
        htup.2.2.2.2.2.2.1 (ν 0)
    hSymm.eigenvalues (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := n))
  else 0

/-- Sorted principal curvatures $(\kappa_1, \dots, \kappa_n)$ of `K ⊂ ℍ^{n+1}` at
`p ∈ frontier K` (totalized to `0` off smooth boundary points). -/
def hypPrincipalCurvatures {n : ℕ} (K : Set (HypAmbient n))
    (p : HypAmbient n) : Fin n → ℝ := by
  classical
  exact if h : ∃ φ ν, IsHypBoundaryChart K p φ ν then
    let φ := h.choose
    let ν := h.choose_spec.choose
    let hc := h.choose_spec.choose_spec
    let htup := hc.choose_spec.2.choose_spec.2.choose_spec
    have hSymm : (lorentzWeingarten φ (ν 0)).IsSymmetric :=
      isSymmetric_lorentzWeingarten
        ((htup.2.2.2.1.contDiffAt (Metric.ball_mem_nhds 0 hc.choose_spec.1)).of_le (by simp)) (ν 0)
    hSymm.eigenvalues (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := n))
  else 0

/-- Sorted principal curvatures $(\kappa_1^*, \dots, \kappa_n^*)$ of a de Sitter domain `K`
along its upper spacelike boundary $\partial^+ K$ at `θ ∈ S^n` (totalized to `0` if no smooth
local chart exists). -/
def deSitterPrincipalCurvatures {n : ℕ} (K : Set (DeSitterAmbient n))
    (θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) : Fin n → ℝ := by
  classical
  let ρ := deSitterRadialHeight K
  exact if h : ∃ φ, IsDeSitterGraphChart ρ θ φ then
    let φ := h.choose
    let hc := h.choose_spec
    let htup := hc.choose_spec.2.choose_spec
    have hSymm : (lorentzWeingarten φ (deSitterGraphUnitNormal ρ θ)).IsSymmetric :=
      isSymmetric_lorentzWeingarten
        ((htup.2.2.2.1.contDiffAt (Metric.ball_mem_nhds 0 hc.choose_spec.1)).of_le (by simp))
        (deSitterGraphUnitNormal ρ θ)
    hSymm.eigenvalues (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := n))
  else 0

theorem euclideanPrincipalCurvatures_spec {n : ℕ} (K : Set (EuclideanAmbient n))
    (p : EuclideanAmbient n) (h : ∃ φ ν, IsEuclideanBoundaryChart K p φ ν) :
    ∃ φ ν, IsEuclideanBoundaryChart K p φ ν ∧
      ∃ hSymm : (TauCeti.shapeOperator φ 0 (-ν 0)).IsSymmetric,
        euclideanPrincipalCurvatures K p =
          hSymm.eigenvalues (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := n)) := by
  classical
  let φ := h.choose
  let ν := h.choose_spec.choose
  let hc := h.choose_spec.choose_spec
  let htup := hc.choose_spec.2.choose_spec.2.choose_spec
  have hSymm : (TauCeti.shapeOperator φ 0 (-ν 0)).IsSymmetric :=
    isSymmetric_shapeOperator_of_orthonormal
      ((htup.2.2.2.1.contDiffAt (Metric.ball_mem_nhds 0 hc.choose_spec.1)).of_le (by simp))
      htup.2.2.2.2.2.2.1 (ν 0)
  refine ⟨φ, ν, hc, hSymm, ?_⟩
  simp only [euclideanPrincipalCurvatures, h, ↓reduceDIte]

theorem spherePrincipalCurvatures_spec {n : ℕ} (K : Set (SphereAmbient n))
    (p : SphereAmbient n) (h : ∃ φ ν, IsSphereBoundaryChart K p φ ν) :
    ∃ φ ν, IsSphereBoundaryChart K p φ ν ∧
      ∃ hSymm : (TauCeti.shapeOperator φ 0 (-ν 0)).IsSymmetric,
        spherePrincipalCurvatures K p =
          hSymm.eigenvalues (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := n)) := by
  classical
  let φ := h.choose
  let ν := h.choose_spec.choose
  let hc := h.choose_spec.choose_spec
  let htup := hc.choose_spec.2.choose_spec.2.choose_spec
  have hSymm : (TauCeti.shapeOperator φ 0 (-ν 0)).IsSymmetric :=
    isSymmetric_shapeOperator_of_orthonormal
      ((htup.2.2.2.1.contDiffAt (Metric.ball_mem_nhds 0 hc.choose_spec.1)).of_le (by simp))
      htup.2.2.2.2.2.2.1 (ν 0)
  refine ⟨φ, ν, hc, hSymm, ?_⟩
  simp only [spherePrincipalCurvatures, h, ↓reduceDIte]

theorem hypPrincipalCurvatures_spec {n : ℕ} (K : Set (HypAmbient n))
    (p : HypAmbient n) (h : ∃ φ ν, IsHypBoundaryChart K p φ ν) :
    ∃ φ ν, IsHypBoundaryChart K p φ ν ∧
      ∃ hSymm : (lorentzWeingarten φ (ν 0)).IsSymmetric,
        hypPrincipalCurvatures K p =
          hSymm.eigenvalues (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := n)) := by
  classical
  let φ := h.choose
  let ν := h.choose_spec.choose
  let hc := h.choose_spec.choose_spec
  let htup := hc.choose_spec.2.choose_spec.2.choose_spec
  have hSymm : (lorentzWeingarten φ (ν 0)).IsSymmetric :=
    isSymmetric_lorentzWeingarten
      ((htup.2.2.2.1.contDiffAt (Metric.ball_mem_nhds 0 hc.choose_spec.1)).of_le (by simp)) (ν 0)
  refine ⟨φ, ν, hc, hSymm, ?_⟩
  simp only [hypPrincipalCurvatures, h, ↓reduceDIte]

theorem deSitterPrincipalCurvatures_spec {n : ℕ} (K : Set (DeSitterAmbient n))
    (θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)
    (h : ∃ φ, IsDeSitterGraphChart (deSitterRadialHeight K) θ φ) :
    ∃ φ, IsDeSitterGraphChart (deSitterRadialHeight K) θ φ ∧
      ∃ hSymm :
          (lorentzWeingarten φ (deSitterGraphUnitNormal (deSitterRadialHeight K) θ)).IsSymmetric,
        deSitterPrincipalCurvatures K θ =
          hSymm.eigenvalues (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := n)) := by
  classical
  let ρ := deSitterRadialHeight K
  let φ := h.choose
  let hc := h.choose_spec
  let htup := hc.choose_spec.2.choose_spec
  have hSymm : (lorentzWeingarten φ (deSitterGraphUnitNormal ρ θ)).IsSymmetric :=
    isSymmetric_lorentzWeingarten
      ((htup.2.2.2.1.contDiffAt (Metric.ball_mem_nhds 0 hc.choose_spec.1)).of_le (by simp))
      (deSitterGraphUnitNormal ρ θ)
  refine ⟨φ, hc, hSymm, ?_⟩
  simp only [deSitterPrincipalCurvatures, h, ↓reduceDIte]

/-- The Gårding cone $\Gamma_m^+ = \{\kappa \in \mathbb{R}^n \mid E_i(\kappa) > 0\text{ for all }
1 \le i \le m\}$ (vacuously true when $m = 0$). -/
def IsInGardingCone {n : ℕ} (m : ℕ) (κ : Fin n → ℝ) : Prop :=
  ∀ i : ℕ, 1 ≤ i → i ≤ m → 0 < normElemSymm i κ

theorem isInGardingCone_iff {n : ℕ} {m : ℕ} {κ : Fin n → ℝ} :
    IsInGardingCone m κ ↔ ∀ i : ℕ, 1 ≤ i → i ≤ m → 0 < normElemSymm i κ := Iff.rfl

@[simp] theorem isInGardingCone_zero {n : ℕ} (κ : Fin n → ℝ) :
    IsInGardingCone 0 κ := by
  intro i hi1 hi0; omega

/-- Smooth bounded $m$-convex domain in $\mathbb{R}^{n+1}$. -/
def IsEuclideanMConvex {n : ℕ} (m : ℕ) (K : Set (EuclideanAmbient n)) : Prop :=
  IsSmoothEuclideanDomain K ∧ ∀ p ∈ frontier K, IsInGardingCone m (euclideanPrincipalCurvatures K p)

/-- Smooth bounded strictly convex domain in $\mathbb{R}^{n+1}$ ($\kappa_i > 0$). -/
def IsEuclideanStrictConvex {n : ℕ} (K : Set (EuclideanAmbient n)) : Prop :=
  IsSmoothEuclideanDomain K ∧ ∀ p ∈ frontier K, ∀ i, 0 < euclideanPrincipalCurvatures K p i

/-- Smooth bounded $m$-convex domain in $\mathbb{S}^{n+1}$. -/
def IsSphereMConvex {n : ℕ} (m : ℕ) (K : Set (SphereAmbient n)) : Prop :=
  IsSmoothSphereDomain K ∧ ∀ p ∈ frontier K, IsInGardingCone m (spherePrincipalCurvatures K p)

/-- Smooth bounded strictly convex domain in $\mathbb{S}^{n+1}$ ($\kappa_i > 0$). -/
def IsSphereStrictConvex {n : ℕ} (K : Set (SphereAmbient n)) : Prop :=
  IsSmoothSphereDomain K ∧ ∀ p ∈ frontier K, ∀ i, 0 < spherePrincipalCurvatures K p i

/-- Smooth bounded $m$-convex domain in $\mathbb{H}^{n+1}$. -/
def IsHypMConvex {n : ℕ} (m : ℕ) (K : Set (HypAmbient n)) : Prop :=
  IsSmoothHypDomain K ∧ ∀ p ∈ frontier K, IsInGardingCone m (hypPrincipalCurvatures K p)

/-- Smooth bounded strictly convex domain in $\mathbb{H}^{n+1}$ ($\kappa_i > 0$). -/
def IsHypStrictConvex {n : ℕ} (K : Set (HypAmbient n)) : Prop :=
  IsSmoothHypDomain K ∧ ∀ p ∈ frontier K, ∀ i, 0 < hypPrincipalCurvatures K p i

/-- Smooth bounded horospherically convex ($h$-convex) domain in $\mathbb{H}^{n+1}$
($\kappa_i \ge 1$). -/
def IsHypHConvex {n : ℕ} (K : Set (HypAmbient n)) : Prop :=
  IsSmoothHypDomain K ∧ ∀ p ∈ frontier K, ∀ i, 1 ≤ hypPrincipalCurvatures K p i

/-- Smooth bounded strictly starshaped domain in $\mathbb{H}^{n+1}$ with respect to some
interior point $z \in \mathrm{int}(K)$. -/
def IsHypStarshaped {n : ℕ} (K : Set (HypAmbient n)) : Prop :=
  IsSmoothHypDomain K ∧ ∃ z ∈ interior K,
    (∀ p ∈ K, hyperbolicGeodesicSegment z p ⊆ K) ∧
    ∀ p ∈ frontier K,
      TauCeti.lorentzForm (z.toHyperboloid : DeSitterAmbient n) (hypUnitNormal K p) < 0

/-- Smooth bounded spacelike $m$-convex domain in $\overline{\mathbb{S}_+^{n,1}}$. -/
def IsDeSitterMConvex {n : ℕ} (m : ℕ) (K : Set (DeSitterAmbient n)) : Prop :=
  IsSmoothDeSitterDomain K ∧ ∀ θ, IsInGardingCone m (deSitterPrincipalCurvatures K θ)

/-- Smooth bounded spacelike strictly convex domain in $\overline{\mathbb{S}_+^{n,1}}$
($\kappa_i^* > 0$). -/
def IsDeSitterStrictConvex {n : ℕ} (K : Set (DeSitterAmbient n)) : Prop :=
  IsSmoothDeSitterDomain K ∧ ∀ θ, ∀ i, 0 < deSitterPrincipalCurvatures K θ i

/-- Smooth bounded spacelike domain in $\overline{\mathbb{S}_+^{n,1}}$ satisfying
$0 < \kappa_i^* \le 1$ (dual to $h$-convexity in $\mathbb{H}^{n+1}$). -/
def IsDeSitterSubUnitConvex {n : ℕ} (K : Set (DeSitterAmbient n)) : Prop :=
  IsSmoothDeSitterDomain K ∧ ∀ θ, ∀ i,
    0 < deSitterPrincipalCurvatures K θ i ∧ deSitterPrincipalCurvatures K θ i ≤ 1

/-! ### 3. Volume, Area, Curvature Integrals, Quermassintegrals, Profiles, and Mean Radii -/

/-- Volume $\mathrm{Vol}(K)$ of `K ⊂ ℝ^{n+1}`. -/
def euclideanVol {n : ℕ} (K : Set (EuclideanAmbient n)) : ℝ :=
  (volume K).toReal

theorem euclideanVol_def {n : ℕ} (K : Set (EuclideanAmbient n)) :
    euclideanVol K = (volume K).toReal := rfl

/-- Surface area $\mathrm{Area}(\partial K)$ of `K ⊂ ℝ^{n+1}`. -/
def euclideanArea {n : ℕ} (K : Set (EuclideanAmbient n)) : ℝ :=
  (μHE[n] (frontier K)).toReal

theorem euclideanArea_def {n : ℕ} (K : Set (EuclideanAmbient n)) :
    euclideanArea K = (μHE[n] (frontier K)).toReal := rfl

/-- Normalized $k$-th curvature integral $\int_{\partial K} E_k(\kappa)\, d\mu$ on `K ⊂ ℝ^{n+1}`. -/
def euclideanCurvIntegral {n : ℕ} (k : ℕ) (K : Set (EuclideanAmbient n)) : ℝ :=
  ∫ p in frontier K, normElemSymm k (euclideanPrincipalCurvatures K p)
    ∂(μHE[n] : Measure (EuclideanAmbient n))

theorem euclideanCurvIntegral_def {n : ℕ} (k : ℕ) (K : Set (EuclideanAmbient n)) :
    euclideanCurvIntegral k K =
      ∫ p in frontier K, normElemSymm k (euclideanPrincipalCurvatures K p)
        ∂(μHE[n] : Measure (EuclideanAmbient n)) := rfl

/-- Inductive Euclidean quermassintegral $W_k(K)$ ($\varepsilon = 0$) in $\mathbb{R}^{n+1}$. -/
def euclideanQuermass (n : ℕ) : ℕ → Set (EuclideanAmbient n) → ℝ
  | 0, K => euclideanVol K
  | 1, K => ((n : ℝ) + 1)⁻¹ * euclideanArea K
  | m + 2, K => ((n : ℝ) + 1)⁻¹ * euclideanCurvIntegral (m + 1) K

/-- Volume $\mathrm{Vol}(K)$ of `K ⊂ 𝕊^{n+1}`. -/
def sphereVol {n : ℕ} (K : Set (SphereAmbient n)) : ℝ :=
  (μHE[n + 1] K).toReal

theorem sphereVol_def {n : ℕ} (K : Set (SphereAmbient n)) :
    sphereVol K = (μHE[n + 1] K).toReal := rfl

/-- Surface area $\mathrm{Area}(\partial K)$ of `K ⊂ 𝕊^{n+1}`. -/
def sphereArea {n : ℕ} (K : Set (SphereAmbient n)) : ℝ :=
  (μHE[n] (frontier K)).toReal

theorem sphereArea_def {n : ℕ} (K : Set (SphereAmbient n)) :
    sphereArea K = (μHE[n] (frontier K)).toReal := rfl

/-- Normalized $k$-th curvature integral $\int_{\partial K} E_k(\kappa)\, d\mu$ on `K ⊂ 𝕊^{n+1}`. -/
def sphereCurvIntegral {n : ℕ} (k : ℕ) (K : Set (SphereAmbient n)) : ℝ :=
  ∫ p in frontier K, normElemSymm k (spherePrincipalCurvatures K p)
    ∂(μHE[n] : Measure (SphereAmbient n))

theorem sphereCurvIntegral_def {n : ℕ} (k : ℕ) (K : Set (SphereAmbient n)) :
    sphereCurvIntegral k K =
      ∫ p in frontier K, normElemSymm k (spherePrincipalCurvatures K p)
        ∂(μHE[n] : Measure (SphereAmbient n)) := rfl

/-- Inductive spherical quermassintegral $W_k(K)$ ($\varepsilon = +1$) in $\mathbb{S}^{n+1}$. -/
def sphereQuermass (n : ℕ) : ℕ → Set (SphereAmbient n) → ℝ
  | 0, K => sphereVol K
  | 1, K => ((n : ℝ) + 1)⁻¹ * sphereArea K
  | m + 2, K =>
      ((n : ℝ) + 1)⁻¹ * sphereCurvIntegral (m + 1) K +
        (((m : ℝ) + 1) / ((n : ℝ) + 1 - (m : ℝ))) * sphereQuermass n m K

/-- Volume $\mathrm{Vol}(K)$ of `K ⊂ ℍ^{n+1}`. -/
def hypVol {n : ℕ} (K : Set (HypAmbient n)) : ℝ :=
  (μHE[n + 1] K).toReal

theorem hypVol_def {n : ℕ} (K : Set (HypAmbient n)) :
    hypVol K = (μHE[n + 1] K).toReal := rfl

/-- Surface area $\mathrm{Area}(\partial K)$ of `K ⊂ ℍ^{n+1}`. -/
def hypArea {n : ℕ} (K : Set (HypAmbient n)) : ℝ :=
  (μHE[n] (frontier K)).toReal

theorem hypArea_def {n : ℕ} (K : Set (HypAmbient n)) :
    hypArea K = (μHE[n] (frontier K)).toReal := rfl

/-- Normalized $k$-th curvature integral $\int_{\partial K} E_k(\kappa)\, d\mu$ on `K ⊂ ℍ^{n+1}`. -/
def hypCurvIntegral {n : ℕ} (k : ℕ) (K : Set (HypAmbient n)) : ℝ :=
  ∫ p in frontier K, normElemSymm k (hypPrincipalCurvatures K p)
    ∂(μHE[n] : Measure (HypAmbient n))

theorem hypCurvIntegral_def {n : ℕ} (k : ℕ) (K : Set (HypAmbient n)) :
    hypCurvIntegral k K =
      ∫ p in frontier K, normElemSymm k (hypPrincipalCurvatures K p)
        ∂(μHE[n] : Measure (HypAmbient n)) := rfl

/-- Inductive hyperbolic quermassintegral $W_k(K)$ ($\varepsilon = -1$) in $\mathbb{H}^{n+1}$. -/
def hypQuermass (n : ℕ) : ℕ → Set (HypAmbient n) → ℝ
  | 0, K => hypVol K
  | 1, K => ((n : ℝ) + 1)⁻¹ * hypArea K
  | m + 2, K =>
      ((n : ℝ) + 1)⁻¹ * hypCurvIntegral (m + 1) K -
        (((m : ℝ) + 1) / ((n : ℝ) + 1 - (m : ℝ))) * hypQuermass n m K

/-- Warped-product volume
$\mathrm{Vol}(K) = \int_{S^n} \int_0^{\rho(\theta)} \cosh^n r\, dr\, d\theta$ of a de Sitter slab
`K ⊂ \overline{\mathbb{S}_+^{n,1}}`. -/
def deSitterVol {n : ℕ} (K : Set (DeSitterAmbient n)) : ℝ :=
  ∫ θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1,
    (∫ r in (0 : ℝ)..(deSitterRadialHeight K θ), Real.cosh r ^ n)
      ∂(volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).toSphere

theorem deSitterVol_def {n : ℕ} (K : Set (DeSitterAmbient n)) :
    deSitterVol K =
      ∫ θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1,
        (∫ r in (0 : ℝ)..(deSitterRadialHeight K θ), Real.cosh r ^ n)
          ∂(volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).toSphere := rfl

/-- Induced spacelike surface area
$\mathrm{Area}(\partial^+ K) = \int_{S^n} \cosh^n\rho(\theta)\, v(\theta)\, d\theta$ of the
upper boundary $\partial^+ K$ in $\mathbb{S}_+^{n,1}$. -/
def deSitterArea {n : ℕ} (K : Set (DeSitterAmbient n)) : ℝ :=
  ∫ θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1,
    Real.cosh (deSitterRadialHeight K θ) ^ n * deSitterTilt (deSitterRadialHeight K) θ
      ∂(volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).toSphere

theorem deSitterArea_def {n : ℕ} (K : Set (DeSitterAmbient n)) :
    deSitterArea K =
      ∫ θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1,
        Real.cosh (deSitterRadialHeight K θ) ^ n * deSitterTilt (deSitterRadialHeight K) θ
          ∂(volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).toSphere := rfl

/-- Normalized $k$-th curvature integral $\int_{\partial^+ K} E_k(\kappa^*)\, d\mu$ over the
upper spacelike boundary $\partial^+ K$ in $\mathbb{S}_+^{n,1}$. -/
def deSitterCurvIntegral {n : ℕ} (k : ℕ) (K : Set (DeSitterAmbient n)) : ℝ :=
  ∫ θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1,
    normElemSymm k (deSitterPrincipalCurvatures K θ) *
      (Real.cosh (deSitterRadialHeight K θ) ^ n * deSitterTilt (deSitterRadialHeight K) θ)
      ∂(volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).toSphere

theorem deSitterCurvIntegral_def {n : ℕ} (k : ℕ) (K : Set (DeSitterAmbient n)) :
    deSitterCurvIntegral k K =
      ∫ θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1,
        normElemSymm k (deSitterPrincipalCurvatures K θ) *
          (Real.cosh (deSitterRadialHeight K θ) ^ n * deSitterTilt (deSitterRadialHeight K) θ)
          ∂(volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).toSphere := rfl

/-- Inductive de Sitter quermassintegral $W_k(K)$ in $\mathbb{S}_+^{n,1}$. -/
def deSitterQuermass (n : ℕ) : ℕ → Set (DeSitterAmbient n) → ℝ
  | 0, K => deSitterVol K
  | 1, K => ((n : ℝ) + 1)⁻¹ * deSitterArea K
  | m + 2, K =>
      ((n : ℝ) + 1)⁻¹ * deSitterCurvIntegral (m + 1) K -
        (((m : ℝ) + 1) / ((n : ℝ) + 1 - (m : ℝ))) * deSitterQuermass n m K

@[simp, grind =] theorem euclideanQuermass_zero (n : ℕ) (K : Set (EuclideanAmbient n)) :
    euclideanQuermass n 0 K = euclideanVol K := rfl

@[simp, grind =] theorem euclideanQuermass_one (n : ℕ) (K : Set (EuclideanAmbient n)) :
    euclideanQuermass n 1 K = ((n : ℝ) + 1)⁻¹ * euclideanArea K := rfl

@[simp, grind =] theorem euclideanQuermass_add_two (n m : ℕ) (K : Set (EuclideanAmbient n)) :
    euclideanQuermass n (m + 2) K = ((n : ℝ) + 1)⁻¹ * euclideanCurvIntegral (m + 1) K := rfl

@[simp, grind =] theorem sphereQuermass_zero (n : ℕ) (K : Set (SphereAmbient n)) :
    sphereQuermass n 0 K = sphereVol K := rfl

@[simp, grind =] theorem sphereQuermass_one (n : ℕ) (K : Set (SphereAmbient n)) :
    sphereQuermass n 1 K = ((n : ℝ) + 1)⁻¹ * sphereArea K := rfl

@[simp, grind =] theorem sphereQuermass_add_two (n m : ℕ) (K : Set (SphereAmbient n)) :
    sphereQuermass n (m + 2) K =
      ((n : ℝ) + 1)⁻¹ * sphereCurvIntegral (m + 1) K +
        (((m : ℝ) + 1) / ((n : ℝ) + 1 - (m : ℝ))) * sphereQuermass n m K := rfl

@[simp, grind =] theorem hypQuermass_zero (n : ℕ) (K : Set (HypAmbient n)) :
    hypQuermass n 0 K = hypVol K := rfl

@[simp, grind =] theorem hypQuermass_one (n : ℕ) (K : Set (HypAmbient n)) :
    hypQuermass n 1 K = ((n : ℝ) + 1)⁻¹ * hypArea K := rfl

@[simp, grind =] theorem hypQuermass_add_two (n m : ℕ) (K : Set (HypAmbient n)) :
    hypQuermass n (m + 2) K =
      ((n : ℝ) + 1)⁻¹ * hypCurvIntegral (m + 1) K -
        (((m : ℝ) + 1) / ((n : ℝ) + 1 - (m : ℝ))) * hypQuermass n m K := rfl

@[simp, grind =] theorem deSitterQuermass_zero (n : ℕ) (K : Set (DeSitterAmbient n)) :
    deSitterQuermass n 0 K = deSitterVol K := rfl

@[simp, grind =] theorem deSitterQuermass_one (n : ℕ) (K : Set (DeSitterAmbient n)) :
    deSitterQuermass n 1 K = ((n : ℝ) + 1)⁻¹ * deSitterArea K := rfl

@[simp, grind =] theorem deSitterQuermass_add_two (n m : ℕ) (K : Set (DeSitterAmbient n)) :
    deSitterQuermass n (m + 2) K =
      ((n : ℝ) + 1)⁻¹ * deSitterCurvIntegral (m + 1) K -
        (((m : ℝ) + 1) / ((n : ℝ) + 1 - (m : ℝ))) * deSitterQuermass n m K := rfl

@[simp, grind =] theorem deSitterCurvIntegral_zero {n : ℕ} (K : Set (DeSitterAmbient n)) :
    deSitterCurvIntegral 0 K = deSitterArea K := by
  simp [deSitterCurvIntegral, deSitterArea]

/-- Euclidean geodesic-ball quermassintegral profile
$f_k(s) = W_k(B_s \subset \mathbb{R}^{n+1})$. -/
def euclideanBallProfile (n k : ℕ) (s : ℝ) : ℝ :=
  euclideanQuermass n k (euclideanGeodesicBall 0 s)

/-- Spherical geodesic-ball quermassintegral profile
$f_k(s) = W_k(B_s \subset \mathbb{S}^{n+1})$. -/
def sphereBallProfile (n k : ℕ) (s : ℝ) : ℝ :=
  sphereQuermass n k (sphereGeodesicBall SphereSpace.northPole s)

/-- Hyperbolic geodesic-ball quermassintegral profile
$f_k(s) = W_k(B_s \subset \mathbb{H}^{n+1})$. -/
def hypBallProfile (n k : ℕ) (s : ℝ) : ℝ :=
  hypQuermass n k (hypGeodesicBall HyperbolicSpace.origin s)

/-- De Sitter coordinate-slice quermassintegral profile
$f_k(s) = W_k(B_s^* \subset \overline{\mathbb{S}_+^{n,1}})$. -/
def deSitterSliceProfile (n k : ℕ) (s : ℝ) : ℝ :=
  deSitterQuermass n k (deSitterCoordSlabConst n s)

theorem euclideanBallProfile_def (n k : ℕ) (s : ℝ) :
    euclideanBallProfile n k s = euclideanQuermass n k (euclideanGeodesicBall 0 s) := rfl

theorem sphereBallProfile_def (n k : ℕ) (s : ℝ) :
    sphereBallProfile n k s = sphereQuermass n k (sphereGeodesicBall SphereSpace.northPole s) := rfl

theorem hypBallProfile_def (n k : ℕ) (s : ℝ) :
    hypBallProfile n k s = hypQuermass n k (hypGeodesicBall HyperbolicSpace.origin s) := rfl

theorem deSitterSliceProfile_def (n k : ℕ) (s : ℝ) :
    deSitterSliceProfile n k s = deSitterQuermass n k (deSitterCoordSlabConst n s) := rfl

/-- The $k$-th Euclidean mean radius $\zeta_k(K) = f_k^{-1}(W_k(K))$ defined as the supremum of
model radii $r \ge 0$ with $f_k(r) \le W_k(K)$. -/
def euclideanMeanRadius (n k : ℕ) (K : Set (EuclideanAmbient n)) : ℝ :=
  sSup {r ∈ Ici (0 : ℝ) | euclideanBallProfile n k r ≤ euclideanQuermass n k K}

/-- The $k$-th spherical mean radius $\zeta_k(K) = f_k^{-1}(W_k(K))$ defined on $[0, \pi/2]$
as $\sup \{r \in [0, \pi/2] \mid f_k(r) \le W_k(K)\}$. -/
def sphereMeanRadius (n k : ℕ) (K : Set (SphereAmbient n)) : ℝ :=
  sSup {r ∈ Icc (0 : ℝ) (Real.pi / 2) | sphereBallProfile n k r ≤ sphereQuermass n k K}

/-- The $k$-th hyperbolic mean radius $\zeta_k(K) = f_k^{-1}(W_k(K))$ defined as
$\sup \{r \ge 0 \mid f_k(r) \le W_k(K)\}$. -/
def hypMeanRadius (n k : ℕ) (K : Set (HypAmbient n)) : ℝ :=
  sSup {r ∈ Ici (0 : ℝ) | hypBallProfile n k r ≤ hypQuermass n k K}

/-- The $k$-th de Sitter mean radius $\zeta_k(K) = f_k^{-1}(W_k(K))$ defined as
$\sup \{r \ge 0 \mid f_k(r) \le W_k(K)\}$. -/
def deSitterMeanRadius (n k : ℕ) (K : Set (DeSitterAmbient n)) : ℝ :=
  sSup {r ∈ Ici (0 : ℝ) | deSitterSliceProfile n k r ≤ deSitterQuermass n k K}

theorem euclideanMeanRadius_def (n k : ℕ) (K : Set (EuclideanAmbient n)) :
    euclideanMeanRadius n k K =
      sSup {r ∈ Ici (0 : ℝ) | euclideanBallProfile n k r ≤ euclideanQuermass n k K} := rfl

theorem sphereMeanRadius_def (n k : ℕ) (K : Set (SphereAmbient n)) :
    sphereMeanRadius n k K =
      sSup {r ∈ Icc (0 : ℝ) (Real.pi / 2) | sphereBallProfile n k r ≤ sphereQuermass n k K} :=
  rfl

theorem hypMeanRadius_def (n k : ℕ) (K : Set (HypAmbient n)) :
    hypMeanRadius n k K =
      sSup {r ∈ Ici (0 : ℝ) | hypBallProfile n k r ≤ hypQuermass n k K} := rfl

theorem deSitterMeanRadius_def (n k : ℕ) (K : Set (DeSitterAmbient n)) :
    deSitterMeanRadius n k K =
      sSup {r ∈ Ici (0 : ℝ) | deSitterSliceProfile n k r ≤ deSitterQuermass n k K} := rfl

/-! ### 4. Polar Duals, Geodesic Ball / Slice Characterization, and Smooth Families -/

/-- Spherical polar dual
$K^* = \{y \in \mathbb{S}^{n+1} \mid \forall x \in K,\, \langle x, y \rangle \le 0\}$. -/
def sphereDual {n : ℕ} (K : Set (SphereAmbient n)) : Set (SphereAmbient n) :=
  {y | ∀ x ∈ K, ⟪(x.val : EuclideanSpace ℝ (Fin (n + 2))),
    (y.val : EuclideanSpace ℝ (Fin (n + 2)))⟫ ≤ 0}

/-- Bounded de Sitter dual $K^* = \{y \in \overline{\mathbb{S}_+^{n,1}} \mid \sup_{x \in K}
\langle x, y \rangle_L \ge 0\}$ of a hyperbolic domain $K \subset \mathbb{H}^{n+1}$. -/
def hypDeSitterDual {n : ℕ} (K : Set (HypAmbient n)) : Set (DeSitterAmbient n) :=
  {y ∈ deSitterUpperClosure n |
    ∃ x ∈ K, 0 ≤ TauCeti.lorentzForm (x.toHyperboloid : DeSitterAmbient n) y}

/-- Hyperbolic dual body in $\mathbb{H}^{n+1}$ associated with the upper boundary $\partial^+ K^*$
of a de Sitter domain $K^* \subset \overline{\mathbb{S}_+^{n,1}}$. -/
def deSitterHypDual {n : ℕ} (K : Set (DeSitterAmbient n)) : Set (HypAmbient n) :=
  {x | ∀ y ∈ deSitterUpperGraph (deSitterRadialHeight K),
    TauCeti.lorentzForm (x.toHyperboloid : DeSitterAmbient n) y ≤ 0}

/-- Euclidean polar dual $K_z^* = z + (K - z)^*$ of `K ⊂ ℝ^{n+1}` with respect to `z`. -/
def euclideanDual {n : ℕ} (z : EuclideanAmbient n) (K : Set (EuclideanAmbient n)) :
    Set (EuclideanAmbient n) :=
  {y | ∀ x ∈ K, ⟪x - z, y - z⟫ ≤ 1}

@[simp, grind =] theorem mem_sphereDual_iff {n : ℕ} {K : Set (SphereAmbient n)}
    {y : SphereAmbient n} :
    y ∈ sphereDual K ↔ ∀ x ∈ K, ⟪(x.val : EuclideanSpace ℝ (Fin (n + 2))),
      (y.val : EuclideanSpace ℝ (Fin (n + 2)))⟫ ≤ 0 := Iff.rfl

@[simp, grind =] theorem mem_hypDeSitterDual_iff {n : ℕ} {K : Set (HypAmbient n)}
    {y : DeSitterAmbient n} :
    y ∈ hypDeSitterDual K ↔ y ∈ deSitterUpperClosure n ∧
      ∃ x ∈ K, 0 ≤ TauCeti.lorentzForm (x.toHyperboloid : DeSitterAmbient n) y := Iff.rfl

@[simp, grind =] theorem mem_deSitterHypDual_iff {n : ℕ} {K : Set (DeSitterAmbient n)}
    {x : HypAmbient n} :
    x ∈ deSitterHypDual K ↔ ∀ y ∈ deSitterUpperGraph (deSitterRadialHeight K),
      TauCeti.lorentzForm (x.toHyperboloid : DeSitterAmbient n) y ≤ 0 := Iff.rfl

@[simp, grind =] theorem mem_euclideanDual_iff {n : ℕ} {z : EuclideanAmbient n}
    {K : Set (EuclideanAmbient n)} {y : EuclideanAmbient n} :
    y ∈ euclideanDual z K ↔ ∀ x ∈ K, ⟪x - z, y - z⟫ ≤ 1 := Iff.rfl

/-- Predicate asserting that `K ⊂ ℝ^{n+1}` is a Euclidean ball of positive radius. -/
def IsEuclideanGeodesicBall {n : ℕ} (K : Set (EuclideanAmbient n)) : Prop :=
  ∃ z : EuclideanAmbient n, ∃ r : ℝ, 0 < r ∧ K = euclideanGeodesicBall z r

/-- Predicate asserting that `K ⊂ 𝕊^{n+1}` is a spherical geodesic ball of radius
$r \in (0, \pi / 2)$. -/
def IsSphereGeodesicBall {n : ℕ} (K : Set (SphereAmbient n)) : Prop :=
  ∃ z : SphereAmbient n, ∃ r : ℝ, 0 < r ∧ r < Real.pi / 2 ∧ K = sphereGeodesicBall z r

/-- Predicate asserting that `K ⊂ ℍ^{n+1}` is a hyperbolic geodesic ball of positive radius. -/
def IsHypGeodesicBall {n : ℕ} (K : Set (HypAmbient n)) : Prop :=
  ∃ z : HypAmbient n, ∃ r : ℝ, 0 < r ∧ K = hypGeodesicBall z r

/-- Predicate asserting that the upper boundary $\partial^+ K$ of
`K ⊂ \overline{\mathbb{S}_+^{n,1}}` is isometric (under an orthochronous Lorentz boost) to a
positive-height coordinate slice $\Sigma_s$. -/
def IsIsometricDeSitterSlice {n : ℕ} (K : Set (DeSitterAmbient n)) : Prop :=
  ∃ z : HypAmbient n, ∃ s : ℝ, 0 < s ∧
    deSitterUpperGraph (deSitterRadialHeight K) = beltramiBoost z '' deSitterCoordSlice n s

/-- Smooth 1-parameter family of bounded domains `K t ⊂ ℝ^{n+1}` for `t ∈ I`, parametrized from
the boundary `frontier (K t₀)` by `X : ℝ → EuclideanAmbient n → EuclideanAmbient n`. -/
def IsSmoothEuclideanFamily {n : ℕ} (I : Set ℝ) (t₀ : ℝ) (K : ℝ → Set (EuclideanAmbient n))
    (X : ℝ → EuclideanAmbient n → EuclideanAmbient n) : Prop :=
  t₀ ∈ I ∧ (∀ t ∈ I, IsSmoothEuclideanDomain (K t)) ∧
    (∀ p ∈ frontier (K t₀), X t₀ p = p) ∧
    (∀ t ∈ I, BijOn (X t) (frontier (K t₀)) (frontier (K t))) ∧
    (∀ t ∈ I, ∀ p ∈ frontier (K t₀), ContDiffAt ℝ ⊤ (Function.uncurry X) (t, p)) ∧
    ∀ t ∈ I, ∀ p ∈ frontier (K t₀), ∀ φ ν,
      IsEuclideanBoundaryChart (K t₀) p φ ν → Injective (fderiv ℝ (X t ∘ φ) 0)

/-- Smooth 1-parameter family of bounded domains `K t ⊂ 𝕊^{n+1}` for `t ∈ I`, parametrized from
the boundary `frontier (K t₀)` in $\mathbb{R}^{n+2}$. -/
def IsSmoothSphereFamily {n : ℕ} (I : Set ℝ) (t₀ : ℝ) (K : ℝ → Set (SphereAmbient n))
    (X : ℝ → EuclideanSpace ℝ (Fin (n + 2)) → EuclideanSpace ℝ (Fin (n + 2))) : Prop :=
  let bd (t : ℝ) : Set (EuclideanSpace ℝ (Fin (n + 2))) :=
    (fun x : SphereAmbient n ↦ (x.val : EuclideanSpace ℝ (Fin (n + 2)))) '' frontier (K t)
  t₀ ∈ I ∧ (∀ t ∈ I, IsSmoothSphereDomain (K t)) ∧
    (∀ p ∈ frontier (K t₀), X t₀ p.val = p.val) ∧
    (∀ t ∈ I, BijOn (X t) (bd t₀) (bd t)) ∧
    (∀ t ∈ I, ∀ p ∈ frontier (K t₀), ContDiffAt ℝ ⊤ (Function.uncurry X) (t, p.val)) ∧
    ∀ t ∈ I, ∀ p ∈ frontier (K t₀), ∀ φ ν,
      IsSphereBoundaryChart (K t₀) p φ ν → Injective (fderiv ℝ (X t ∘ φ) 0)

/-- Smooth 1-parameter family of bounded domains `K t ⊂ ℍ^{n+1}` for `t ∈ I`, parametrized from
the boundary `frontier (K t₀)` in $\mathbb{R}^{n+1, 1}$. -/
def IsSmoothHypFamily {n : ℕ} (I : Set ℝ) (t₀ : ℝ) (K : ℝ → Set (HypAmbient n))
    (X : ℝ → DeSitterAmbient n → DeSitterAmbient n) : Prop :=
  let bd (t : ℝ) : Set (DeSitterAmbient n) :=
    (fun x : HypAmbient n ↦ (x.toHyperboloid : DeSitterAmbient n)) '' frontier (K t)
  t₀ ∈ I ∧ (∀ t ∈ I, IsSmoothHypDomain (K t)) ∧
    (∀ p ∈ frontier (K t₀), X t₀ p.toHyperboloid = p.toHyperboloid) ∧
    (∀ t ∈ I, BijOn (X t) (bd t₀) (bd t)) ∧
    (∀ t ∈ I, ∀ p ∈ frontier (K t₀),
      ContDiffAt ℝ ⊤ (Function.uncurry X) (t, (p.toHyperboloid : DeSitterAmbient n))) ∧
    ∀ t ∈ I, ∀ p ∈ frontier (K t₀), ∀ φ ν,
      IsHypBoundaryChart (K t₀) p φ ν → Injective (fderiv ℝ (X t ∘ φ) 0)

/-- Smooth 1-parameter family of spacelike coordinate slabs `deSitterCoordSlab (ρ t)` for `t ∈ I`
in $\overline{\mathbb{S}_+^{n,1}}$. -/
def IsSmoothDeSitterFamily {n : ℕ} (I : Set ℝ)
    (ρ : ℝ → Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 → ℝ) : Prop :=
  ContDiffOn ℝ ⊤ (fun q : ℝ × EuclideanSpace ℝ (Fin (n + 1)) ↦ sphereRadialExt (ρ q.1) q.2)
    (I ×ˢ {x | x ≠ 0}) ∧ ∀ t ∈ I, IsSmoothDeSitterGraph (ρ t)

/-! ### 5. The Open De Sitter Quermassintegral Conjecture (Hu–Li, 2022, Conjecture 1.1) -/

/-- **De Sitter Quermassintegral Conjecture** at fixed `(n, l, k)` (`1 ≤ n`, `l < k ≤ n`):
for every smooth bounded spacelike domain $K \subset \overline{\mathbb{S}_+^{n,1}}$ whose upper
boundary $\partial^+ K$ is $(k - 1)$-convex and satisfies $W_l(K) \ge f_l(0)$, one has
$W_k(K) \le f_k(\zeta_l(K))$, with equality iff $\partial^+ K$ is isometric to a coordinate
slice. -/
def DeSitterQuermassConjectureAt (n l k : ℕ) : Prop :=
  ∀ K : Set (DeSitterAmbient n), IsDeSitterMConvex (k - 1) K →
    deSitterSliceProfile n l 0 ≤ deSitterQuermass n l K →
    deSitterQuermass n k K ≤ deSitterSliceProfile n k (deSitterMeanRadius n l K) ∧
    (deSitterQuermass n k K = deSitterSliceProfile n k (deSitterMeanRadius n l K) ↔
      IsIsometricDeSitterSlice K)

/-- **Global De Sitter Quermassintegral Conjecture** (Hu–Li, 2022, Conjecture 1.1):
`DeSitterQuermassConjectureAt n l k` holds for all $n \ge 1$ and $0 \le l < k \le n$. -/
def DeSitterQuermassConjecture : Prop :=
  ∀ n l k : ℕ, 1 ≤ n → l < k → k ≤ n → DeSitterQuermassConjectureAt n l k

theorem deSitterQuermassConjectureAt_iff (n l k : ℕ) :
    DeSitterQuermassConjectureAt n l k ↔
      ∀ K : Set (DeSitterAmbient n), IsDeSitterMConvex (k - 1) K →
        deSitterSliceProfile n l 0 ≤ deSitterQuermass n l K →
        deSitterQuermass n k K ≤ deSitterSliceProfile n k (deSitterMeanRadius n l K) ∧
        (deSitterQuermass n k K = deSitterSliceProfile n k (deSitterMeanRadius n l K) ↔
          IsIsometricDeSitterSlice K) := Iff.rfl

theorem deSitterQuermassConjecture_iff :
    DeSitterQuermassConjecture ↔
      ∀ n l k : ℕ, 1 ≤ n → l < k → k ≤ n → DeSitterQuermassConjectureAt n l k := Iff.rfl

end SpaceForm
