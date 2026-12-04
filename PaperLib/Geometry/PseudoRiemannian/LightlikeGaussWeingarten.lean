module

public import PaperLib.Geometry.PseudoRiemannian.LightlikeHypersurface
public import PaperLib.Geometry.PseudoRiemannian.StatisticalLightlike
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Nondegenerate.Existence

import Mathlib.LinearAlgebra.Dimension.Finrank
import TauCeti.Analysis.Calculus.FDeriv.ContinuousLinearMap
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Torsion
import TauCeti.Geometry.Manifold.VectorBundle.Hom
import TauCeti.Geometry.Manifold.VectorField.LieBracket
import TauCeti.Geometry.Manifold.VectorField.Regularity

/-!
# Duggal--Bejancu Gauss--Weingarten Structure Equations for Lightlike Hypersurfaces

This module develops the extrinsic and intrinsic differential geometry of lightlike hypersurfaces
in a smooth semi-Riemannian manifold `(M', g')` equipped with its Levi-Civita connection
`∇' = g'.leviCivitaConnection`, following Duggal--Bejancu (Chapter 4, §4.1):

* **Induced ambient-field geometric operators**: the scalar lightlike second fundamental form
  `lightlikeSecondFF` ($B(X, Y) = g'(\bar{\nabla}_X Y, \xi)$), the induced linear connection
  `lightlikeCovDeriv` ($\nabla_X Y = \bar{\nabla}_X Y - B(X, Y) N$), the transversal connection
  one-form `transversalOneForm` ($\tau(X) = g'(\bar{\nabla}_X N, \xi)$), the transversal shape
  operator `transversalShapeOp` ($A_N X = -\bar{\nabla}_X N + \tau(X) N$), the screen second
  fundamental form `screenSecondFF` ($C(X, W) = g'(\nabla_X W, N)$), the ambient screen covariant
  derivative `ambientScreenCovDeriv` (compatibility alias `screenCovDeriv`,
  $\nabla^*_X W = \nabla_X W - C(X, W) \xi$), and the screen shape operator `screenShapeOp`
  ($A^*_\xi X = -\nabla_X \xi - \tau(X) \xi$).
* **Distinction from and bridge to `LightlikeHypersurface.screenCovDeriv`**:
  `PseudoRiemannian.ambientScreenCovDeriv` (compat alias `PseudoRiemannian.screenCovDeriv`) acts
  directly on ambient vector fields of `(M', g')` using the Levi-Civita connection and requires
  only a pointwise screen subspace at `p : M'` rather than a global immersed hypersurface or screen
  distribution. By contrast, `PseudoRiemannian.LightlikeHypersurface.screenCovDeriv` in
  `PaperLib.Geometry.PseudoRiemannian.StatisticalLightlike` is the intrinsic screen covariant
  derivative on an immersed `L : LightlikeHypersurface I Ibar gbar M` for an arbitrary ambient
  affine connection `covBar` and a null transversal rigging `(ξ, N)`. Section 4 proves that along
  any smooth immersed lightlike hypersurface with `covBar = gbar.leviCivitaConnection` and local
  ambient extensions of the tangential and transversal fields, the differential `dι_x` identifies
  the intrinsic operators of `StatisticalLightlike` with the ambient operators defined here.
* **Gauss and Weingarten equations of `(H, N)` and `(S, ξ)`**: tangency of `∇_X Y` to `H`,
  symmetry `B(X, Y) = B(Y, X)` when `[X, Y]_p ∈ H` (from torsion-freeness of `∇'`), radical
  annihilation `B(X, ξ) = 0`, screen-valuedness of `A_N X`, `∇^*_X W`, and `A^*_ξ X`, and the
  coupled shape-operator pairings `g'(A^*_ξ X, Y) = B(X, Y)` and `g'(A_N X, W) = C(X, W)`.
* **Metricity and non-metricity laws**: exact metric compatibility of the screen connection `∇^*`
  on screen-tangent fields and the Duggal--Bejancu non-metricity defect formula
  `X(g'(Y, Z)) - g'(∇_X Y, Z) - g'(Y, ∇_X Z) = B(X, Y) g'(Z, N) + B(X, Z) g'(Y, N)` of `∇`.
* **Minkowski 4-space smooth witnesses**: the smooth Lorentzian metric `minkowskiFourMetric` of
  signature `(3, 1)` on `Fin 4 → ℝ`, the canonical `LightlikeHypersurface`
  `minkowskiNullHypersurface` constructed via `LightlikeHypersurface.ofHyperplane` with explicit
  transversal vector `![-1/2, 1/2, 0, 0]`, and a curved smooth null-frame witness with nonvanishing
  lightlike second fundamental form `B(Y, Y) = -2 ≠ 0`.

## Main declarations

* `PseudoRiemannian.lightlikeSecondFF`, `PseudoRiemannian.lightlikeCovDeriv`,
  `PseudoRiemannian.transversalOneForm`, `PseudoRiemannian.transversalShapeOp`,
  `PseudoRiemannian.screenSecondFF`, `PseudoRiemannian.ambientScreenCovDeriv`,
  `PseudoRiemannian.screenCovDeriv`, `PseudoRiemannian.screenShapeOp`
* `PseudoRiemannian.leviCivitaConnection_eq_lightlikeCovDeriv_add`,
  `PseudoRiemannian.lightlikeCovDeriv_mem_hyperplane`,
  `PseudoRiemannian.lightlikeSecondFF_symm`,
  `PseudoRiemannian.lightlikeSecondFF_rad_right`
* `PseudoRiemannian.leviCivitaConnection_transversal_eq`,
  `PseudoRiemannian.transversalShapeOp_mem_screen`,
  `PseudoRiemannian.lightlikeCovDeriv_eq_screenCovDeriv_add`,
  `PseudoRiemannian.screenCovDeriv_mem_screen`
* `PseudoRiemannian.lightlikeCovDeriv_rad_eq`,
  `PseudoRiemannian.leviCivitaConnection_rad_eq_lightlikeCovDeriv`,
  `PseudoRiemannian.leviCivitaConnection_rad_eq_screenShapeOp`,
  `PseudoRiemannian.screenShapeOp_mem_screen`
* `PseudoRiemannian.apply_screenShapeOp_eq_lightlikeSecondFF`,
  `PseudoRiemannian.apply_transversalShapeOp_eq_screenSecondFF`
* `PseudoRiemannian.mvfderiv_apply_eq_screenCovDeriv`,
  `PseudoRiemannian.mvfderiv_apply_sub_lightlikeCovDeriv`
* `PseudoRiemannian.minkowskiFourMetric`, `PseudoRiemannian.minkowskiNullHyperplane`,
  `PseudoRiemannian.minkowskiNullScreen`, `PseudoRiemannian.minkowskiNullHypersurface`,
  `PseudoRiemannian.transversalVec_minkowskiNullHypersurface`,
  `PseudoRiemannian.signature_minkowskiFourMetric`,
  `PseudoRiemannian.exists_curved_minkowski_gaussWeingarten_witness`
* `PseudoRiemannian.secondFundamentalForm_eq_lightlikeSecondFF`,
  `PseudoRiemannian.mfderiv_inducedCovDeriv_eq_lightlikeCovDeriv`,
  `PseudoRiemannian.mfderiv_screenCovDeriv_eq_ambientScreenCovDeriv`,
  `PseudoRiemannian.transversalConnectionOneForm_eq_transversalOneForm`,
  `PseudoRiemannian.mfderiv_weingartenOperator_eq_transversalShapeOp`
-/

public section

noncomputable section

open Bundle FiberBundle Filter Function Module Set Topology VectorField
open scoped ContDiff Manifold

namespace PseudoRiemannian

open TauCeti TauCeti.Manifold

/-! ### 1. Duggal--Bejancu Induced Connections, Second Fundamental Forms, and Shape Operators -/

section GaussWeingarten

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H_M' : Type*} [TopologicalSpace H_M'] {I' : ModelWithCorners ℝ E' H_M'}
  {M' : Type*} [TopologicalSpace M'] [ChartedSpace H_M' M'] [IsManifold I' ∞ M']

/-- The scalar **lightlike second fundamental form** $B(X, Y) = g'(\bar{\nabla}_X Y, \xi)$ at
`p : M'` relative to an ambient normal radical section `ξ`. -/
def lightlikeSecondFF (g' : ContMDiffNondegenerateMetric (I := I') (M := M'))
    (X Y ξ : Π y : M', TangentSpace I' y) (p : M') : ℝ :=
  g' p (g'.leviCivitaConnection Y p (X p)) (ξ p)

/-- Defining formula for `lightlikeSecondFF`. -/
theorem lightlikeSecondFF_def (g' : ContMDiffNondegenerateMetric (I := I') (M := M'))
    (X Y ξ : Π y : M', TangentSpace I' y) (p : M') :
    lightlikeSecondFF g' X Y ξ p = g' p (g'.leviCivitaConnection Y p (X p)) (ξ p) := by
  rfl

@[simp]
theorem lightlikeSecondFF_zero_dir (g' : ContMDiffNondegenerateMetric (I := I') (M := M'))
    (Y ξ : Π y : M', TangentSpace I' y) (p : M') :
    lightlikeSecondFF g' 0 Y ξ p = 0 := by
  rw [lightlikeSecondFF_def]
  simp

/-- The **induced lightlike covariant derivative** $\nabla_X Y = \bar{\nabla}_X Y - B(X, Y) N$
at `p : M'` obtained by projecting $\bar{\nabla}_X Y$ along the lightlike transversal `N`. -/
def lightlikeCovDeriv (g' : ContMDiffNondegenerateMetric (I := I') (M := M'))
    (X Y ξ N : Π y : M', TangentSpace I' y) (p : M') : TangentSpace I' p :=
  g'.leviCivitaConnection Y p (X p) - lightlikeSecondFF g' X Y ξ p • N p

/-- Defining formula for `lightlikeCovDeriv`. -/
theorem lightlikeCovDeriv_def (g' : ContMDiffNondegenerateMetric (I := I') (M := M'))
    (X Y ξ N : Π y : M', TangentSpace I' y) (p : M') :
    lightlikeCovDeriv g' X Y ξ N p =
      g'.leviCivitaConnection Y p (X p) - lightlikeSecondFF g' X Y ξ p • N p := by
  rfl

@[simp]
theorem lightlikeCovDeriv_zero_dir (g' : ContMDiffNondegenerateMetric (I := I') (M := M'))
    (Y ξ N : Π y : M', TangentSpace I' y) (p : M') :
    lightlikeCovDeriv g' 0 Y ξ N p = 0 := by
  rw [lightlikeCovDeriv_def, lightlikeSecondFF_zero_dir]
  simp

/-- The **transversal connection one-form** $\tau(X) = g'(\bar{\nabla}_X N, \xi)$ at `p : M'`. -/
def transversalOneForm (g' : ContMDiffNondegenerateMetric (I := I') (M := M'))
    (X ξ N : Π y : M', TangentSpace I' y) (p : M') : ℝ :=
  g' p (g'.leviCivitaConnection N p (X p)) (ξ p)

/-- Defining formula for `transversalOneForm`. -/
theorem transversalOneForm_def (g' : ContMDiffNondegenerateMetric (I := I') (M := M'))
    (X ξ N : Π y : M', TangentSpace I' y) (p : M') :
    transversalOneForm g' X ξ N p = g' p (g'.leviCivitaConnection N p (X p)) (ξ p) := by
  rfl

@[simp]
theorem transversalOneForm_zero_dir (g' : ContMDiffNondegenerateMetric (I := I') (M := M'))
    (ξ N : Π y : M', TangentSpace I' y) (p : M') :
    transversalOneForm g' 0 ξ N p = 0 := by
  rw [transversalOneForm_def]
  simp

/-- The **transversal shape operator** $A_N X = -\bar{\nabla}_X N + \tau(X) N$ at `p : M'`. -/
def transversalShapeOp (g' : ContMDiffNondegenerateMetric (I := I') (M := M'))
    (X ξ N : Π y : M', TangentSpace I' y) (p : M') : TangentSpace I' p :=
  -g'.leviCivitaConnection N p (X p) + transversalOneForm g' X ξ N p • N p

/-- Defining formula for `transversalShapeOp`. -/
theorem transversalShapeOp_def (g' : ContMDiffNondegenerateMetric (I := I') (M := M'))
    (X ξ N : Π y : M', TangentSpace I' y) (p : M') :
    transversalShapeOp g' X ξ N p =
      -g'.leviCivitaConnection N p (X p) + transversalOneForm g' X ξ N p • N p := by
  rfl

@[simp]
theorem transversalShapeOp_zero_dir (g' : ContMDiffNondegenerateMetric (I := I') (M := M'))
    (ξ N : Π y : M', TangentSpace I' y) (p : M') :
    transversalShapeOp g' 0 ξ N p = 0 := by
  rw [transversalShapeOp_def, transversalOneForm_zero_dir]
  simp

/-- The **screen second fundamental form** $C(X, W) = g'(\nabla_X W, N)$ at `p : M'`. -/
def screenSecondFF (g' : ContMDiffNondegenerateMetric (I := I') (M := M'))
    (X W ξ N : Π y : M', TangentSpace I' y) (p : M') : ℝ :=
  g' p (lightlikeCovDeriv g' X W ξ N p) (N p)

/-- Defining formula for `screenSecondFF`. -/
theorem screenSecondFF_def (g' : ContMDiffNondegenerateMetric (I := I') (M := M'))
    (X W ξ N : Π y : M', TangentSpace I' y) (p : M') :
    screenSecondFF g' X W ξ N p = g' p (lightlikeCovDeriv g' X W ξ N p) (N p) := by
  rfl

@[simp]
theorem screenSecondFF_zero_dir (g' : ContMDiffNondegenerateMetric (I := I') (M := M'))
    (W ξ N : Π y : M', TangentSpace I' y) (p : M') :
    screenSecondFF g' 0 W ξ N p = 0 := by
  rw [screenSecondFF_def, lightlikeCovDeriv_zero_dir]
  simp

/-- The **ambient-field screen covariant derivative** $\nabla^*_X W = \nabla_X W - C(X, W) \xi$ at
`p : M'` for ambient vector fields `X, W, ξ, N` on `(M', g')` using the Levi-Civita connection
`g'.leviCivitaConnection`. Unlike `PseudoRiemannian.LightlikeHypersurface.screenCovDeriv` in
`PaperLib.Geometry.PseudoRiemannian.StatisticalLightlike`, which operates intrinsically on an
immersed lightlike hypersurface `L` for an arbitrary ambient affine connection `covBar`, this
pointwise operator requires no global immersed submanifold or screen distribution; see
`PseudoRiemannian.mfderiv_screenCovDeriv_eq_ambientScreenCovDeriv` for their identification along
an immersed lightlike hypersurface. -/
def ambientScreenCovDeriv (g' : ContMDiffNondegenerateMetric (I := I') (M := M'))
    (X W ξ N : Π y : M', TangentSpace I' y) (p : M') : TangentSpace I' p :=
  lightlikeCovDeriv g' X W ξ N p - screenSecondFF g' X W ξ N p • ξ p

/-- Defining formula for `ambientScreenCovDeriv`. -/
theorem ambientScreenCovDeriv_def (g' : ContMDiffNondegenerateMetric (I := I') (M := M'))
    (X W ξ N : Π y : M', TangentSpace I' y) (p : M') :
    ambientScreenCovDeriv g' X W ξ N p =
      lightlikeCovDeriv g' X W ξ N p - screenSecondFF g' X W ξ N p • ξ p := by
  rfl

@[simp]
theorem ambientScreenCovDeriv_zero_dir (g' : ContMDiffNondegenerateMetric (I := I') (M := M'))
    (W ξ N : Π y : M', TangentSpace I' y) (p : M') :
    ambientScreenCovDeriv g' 0 W ξ N p = 0 := by
  rw [ambientScreenCovDeriv_def, lightlikeCovDeriv_zero_dir, screenSecondFF_zero_dir]
  simp

-- Compat shim (since := "2026-11-23"); retain until RUNNING+QUEUED papers < 2,000
/-- Compatibility alias for `PseudoRiemannian.ambientScreenCovDeriv` (distinct from the intrinsic
immersed-hypersurface operator `PseudoRiemannian.LightlikeHypersurface.screenCovDeriv` in
`PaperLib.Geometry.PseudoRiemannian.StatisticalLightlike`). -/
abbrev screenCovDeriv (g' : ContMDiffNondegenerateMetric (I := I') (M := M'))
    (X W ξ N : Π y : M', TangentSpace I' y) (p : M') : TangentSpace I' p :=
  ambientScreenCovDeriv g' X W ξ N p

/-- Defining formula for `screenCovDeriv`. -/
theorem screenCovDeriv_def (g' : ContMDiffNondegenerateMetric (I := I') (M := M'))
    (X W ξ N : Π y : M', TangentSpace I' y) (p : M') :
    screenCovDeriv g' X W ξ N p =
      lightlikeCovDeriv g' X W ξ N p - screenSecondFF g' X W ξ N p • ξ p := by
  rfl

theorem screenCovDeriv_zero_dir (g' : ContMDiffNondegenerateMetric (I := I') (M := M'))
    (W ξ N : Π y : M', TangentSpace I' y) (p : M') :
    screenCovDeriv g' 0 W ξ N p = 0 :=
  ambientScreenCovDeriv_zero_dir g' W ξ N p

/-- The **screen shape operator** $A^*_\xi X = -\nabla_X \xi - \tau(X) \xi$ at `p : M'`. -/
def screenShapeOp (g' : ContMDiffNondegenerateMetric (I := I') (M := M'))
    (X ξ N : Π y : M', TangentSpace I' y) (p : M') : TangentSpace I' p :=
  -lightlikeCovDeriv g' X ξ ξ N p - transversalOneForm g' X ξ N p • ξ p

/-- Defining formula for `screenShapeOp`. -/
theorem screenShapeOp_def (g' : ContMDiffNondegenerateMetric (I := I') (M := M'))
    (X ξ N : Π y : M', TangentSpace I' y) (p : M') :
    screenShapeOp g' X ξ N p =
      -lightlikeCovDeriv g' X ξ ξ N p - transversalOneForm g' X ξ N p • ξ p := by
  rfl

@[simp]
theorem screenShapeOp_zero_dir (g' : ContMDiffNondegenerateMetric (I := I') (M := M'))
    (ξ N : Π y : M', TangentSpace I' y) (p : M') :
    screenShapeOp g' 0 ξ N p = 0 := by
  rw [screenShapeOp_def, lightlikeCovDeriv_zero_dir, transversalOneForm_zero_dir]
  simp

/-! ### 2. Gauss--Weingarten Structure Equations and Metricity Identities -/

/-- Differentiating a locally constant metric pairing `g'(Y, Z) = c` near `p` along `v` yields
`g'(∇'_v Y, Z) + g'(Y, ∇'_v Z) = 0`. -/
private theorem apply_leviCivita_add_eq_zero_of_eventuallyEq_const
    (g' : ContMDiffNondegenerateMetric (I := I') (M := M'))
    {Y Z : Π y : M', TangentSpace I' y} {p : M'} {c : ℝ}
    (hY : MDiffAt (T% Y) p) (hZ : MDiffAt (T% Z) p)
    (hconst : ∀ᶠ y in 𝓝 p, g' y (Y y) (Z y) = c) (v : TangentSpace I' p) :
    g' p (g'.leviCivitaConnection Y p v) (Z p) +
      g' p (Y p) (g'.leviCivitaConnection Z p v) = 0 := by
  have hm :=
    g'.isLeviCivitaConnection_leviCivitaConnection.isMetricCompatible.mvfderiv_eq hY hZ v
  have heq : (fun y ↦ g' y (Y y) (Z y)) =ᶠ[𝓝 p] fun _ ↦ c := hconst
  rw [heq.mvfderiv_eq, mvfderiv_const, zero_apply] at hm
  exact hm.symm

/-- Criterion for membership in a screen subspace `S` by vanishing pairings against both `ξ p` and
`N p = hS.lightlikeTransversalVec (ξ p)`. -/
private theorem mem_screen_of_apply_rad_and_transversal_eq_zero
    (g' : ContMDiffNondegenerateMetric (I := I') (M := M')) {p : M'}
    {H S : Submodule ℝ (TangentSpace I' p)}
    (hS : (g' p).toBilinForm.IsScreenSubspace H S)
    {ξp Np w : TangentSpace I' p}
    (hξp : ξp ∈ (g' p).toBilinForm.orthogonal H) (hξ0 : ξp ≠ 0)
    (hNp : Np = hS.lightlikeTransversalVec ξp)
    (hwξ : g' p w ξp = 0) (hwN : g' p w Np = 0) :
    w ∈ S := by
  have := VectorBundle.finiteDimensional ℝ E' (TangentSpace I') p
  have hSymm := hS.isLightlikeHyperplane.isSymm
  have hNd := hS.isLightlikeHyperplane.nondegenerate
  suffices hmem : w ∈ (g' p).toBilinForm.orthogonal ((g' p).toBilinForm.orthogonal S) by
    rwa [(g' p).toBilinForm.orthogonal_orthogonal hNd hSymm.isRefl S] at hmem
  rw [← hS.sup_normal_transversal_eq_orthogonal_screen,
    hS.isLightlikeHyperplane.orthogonal_eq_span_singleton hξp hξ0,
    hS.lightlikeTransversalSubspace_eq_span hξp hξ0, ← hNp,
    LinearMap.BilinForm.mem_orthogonal_iff]
  intro u hu
  obtain ⟨u₁, hu₁, u₂, hu₂, rfl⟩ := Submodule.mem_sup.mp hu
  obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hu₁
  obtain ⟨b, rfl⟩ := Submodule.mem_span_singleton.mp hu₂
  change g' p (a • ξp + b • Np) w = 0
  rw [map_add, map_smul, map_smul, add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
    g'.apply_comm p ξp w, g'.apply_comm p Np w, hwξ, hwN]
  ring

/-- **Gauss Equation of `H` (Decomposition).**
For any ambient vector fields `X, Y, ξ, N`, the ambient Levi-Civita derivative splits as
`∇'_X Y = ∇_X Y + B(X, Y) • N`. -/
theorem leviCivitaConnection_eq_lightlikeCovDeriv_add
    (g' : ContMDiffNondegenerateMetric (I := I') (M := M'))
    (X Y ξ N : Π y : M', TangentSpace I' y) (p : M') :
    g'.leviCivitaConnection Y p (X p) =
      lightlikeCovDeriv g' X Y ξ N p + lightlikeSecondFF g' X Y ξ p • N p := by
  rw [lightlikeCovDeriv_def, sub_add_cancel]

/-- **Gauss Equation of `H` (Tangency).**
When `ξ p ∈ H⊥` is nonzero and `N p = hS.lightlikeTransversalVec (ξ p)`, the induced covariant
derivative `∇_X Y` lies in the lightlike hyperplane `H`. -/
theorem lightlikeCovDeriv_mem_hyperplane
    (g' : ContMDiffNondegenerateMetric (I := I') (M := M')) {p : M'}
    {H S : Submodule ℝ (TangentSpace I' p)}
    (hS : (g' p).toBilinForm.IsScreenSubspace H S)
    (X Y ξ N : Π y : M', TangentSpace I' y)
    (hξp : ξ p ∈ (g' p).toBilinForm.orthogonal H) (hξ0 : ξ p ≠ 0)
    (hNp : N p = hS.lightlikeTransversalVec (ξ p)) :
    lightlikeCovDeriv g' X Y ξ N p ∈ H := by
  have := VectorBundle.finiteDimensional ℝ E' (TangentSpace I') p
  rw [hS.isLightlikeHyperplane.mem_iff_apply_eq_zero hξp hξ0]
  change g' p (lightlikeCovDeriv g' X Y ξ N p) (ξ p) = 0
  have hNξ : g' p (N p) (ξ p) = 1 := by
    rw [hNp]
    exact hS.lightlikeTransversalVec_apply_rad hξp hξ0
  rw [lightlikeCovDeriv_def, map_sub, map_smul, sub_apply, smul_apply, smul_eq_mul, hNξ, mul_one,
    ← lightlikeSecondFF_def, sub_self]

/-- **Symmetry of the Lightlike Second Fundamental Form.**
If `X` and `Y` are differentiable at `p` and their Lie bracket `[X, Y]` at `p` lies in `H`, then
`B(X, Y) = B(Y, X)`. -/
theorem lightlikeSecondFF_symm
    (g' : ContMDiffNondegenerateMetric (I := I') (M := M')) {p : M'}
    {H : Submodule ℝ (TangentSpace I' p)}
    {X Y ξ : Π y : M', TangentSpace I' y}
    (hX : MDiffAt (T% X) p) (hY : MDiffAt (T% Y) p)
    (hξp : ξ p ∈ (g' p).toBilinForm.orthogonal H)
    (hXY : mlieBracket I' X Y p ∈ H) :
    lightlikeSecondFF g' X Y ξ p = lightlikeSecondFF g' Y X ξ p := by
  have : CompleteSpace E' := FiniteDimensional.completeSpace ℝ E'
  have htf : g'.leviCivitaConnection.IsTorsionFree :=
    (CovariantDerivative.isTorsionFree_iff_torsion_eq_zero g'.leviCivitaConnection).mpr
      g'.isLeviCivitaConnection_leviCivitaConnection.torsion
  have hbr := (CovariantDerivative.isTorsionFree_iff g'.leviCivitaConnection).mp htf hX hY
  have hpair : g' p (mlieBracket I' X Y p) (ξ p) = 0 :=
    LinearMap.BilinForm.mem_orthogonal_iff.mp hξp _ hXY
  have hsub : g' p (g'.leviCivitaConnection Y p (X p) - g'.leviCivitaConnection X p (Y p))
      (ξ p) = 0 := by
    rw [hbr, hpair]
  rw [map_sub, sub_apply, sub_eq_zero] at hsub
  rw [lightlikeSecondFF_def, lightlikeSecondFF_def]
  exact hsub

/-- **Radical Vanishing of the Lightlike Second Fundamental Form.**
If `ξ` is differentiable at `p` and null on a neighbourhood of `p` (`g'(ξ, ξ) = 0`), then
`B(X, ξ) = 0`. -/
theorem lightlikeSecondFF_rad_right
    (g' : ContMDiffNondegenerateMetric (I := I') (M := M')) {p : M'}
    (X : Π y : M', TangentSpace I' y) {ξ : Π y : M', TangentSpace I' y}
    (hξ_diff : MDiffAt (T% ξ) p)
    (hξ_null : ∀ᶠ y in 𝓝 p, g' y (ξ y) (ξ y) = 0) :
    lightlikeSecondFF g' X ξ ξ p = 0 := by
  have hsum := apply_leviCivita_add_eq_zero_of_eventuallyEq_const g' hξ_diff hξ_diff hξ_null (X p)
  rw [g'.apply_comm p (ξ p) (g'.leviCivitaConnection ξ p (X p)), ← lightlikeSecondFF_def] at hsum
  linarith

/-- **Weingarten Equation of `N` (Decomposition).**
For any ambient vector fields `X, ξ, N`, `∇'_X N = -A_N X + τ(X) • N`. -/
theorem leviCivitaConnection_transversal_eq
    (g' : ContMDiffNondegenerateMetric (I := I') (M := M'))
    (X ξ N : Π y : M', TangentSpace I' y) (p : M') :
    g'.leviCivitaConnection N p (X p) =
      -transversalShapeOp g' X ξ N p + transversalOneForm g' X ξ N p • N p := by
  rw [transversalShapeOp_def]
  abel

/-- **Weingarten Equation of `N` (Screen-Valuedness of `A_N`).**
When `N` is differentiable at `p`, locally null (`g'(N, N) = 0` near `p`), and satisfies
`N p = hS.lightlikeTransversalVec (ξ p)`, `transversalShapeOp g' X ξ N p` lies in `S`. -/
theorem transversalShapeOp_mem_screen
    (g' : ContMDiffNondegenerateMetric (I := I') (M := M')) {p : M'}
    {H S : Submodule ℝ (TangentSpace I' p)}
    (hS : (g' p).toBilinForm.IsScreenSubspace H S)
    (X ξ : Π y : M', TangentSpace I' y) {N : Π y : M', TangentSpace I' y}
    (hξp : ξ p ∈ (g' p).toBilinForm.orthogonal H) (hξ0 : ξ p ≠ 0)
    (hNp : N p = hS.lightlikeTransversalVec (ξ p))
    (hN_diff : MDiffAt (T% N) p)
    (hN_null : ∀ᶠ y in 𝓝 p, g' y (N y) (N y) = 0) :
    transversalShapeOp g' X ξ N p ∈ S := by
  have := VectorBundle.finiteDimensional ℝ E' (TangentSpace I') p
  refine mem_screen_of_apply_rad_and_transversal_eq_zero g' hS hξp hξ0 hNp ?_ ?_
  · have hNξ : g' p (N p) (ξ p) = 1 := by
      rw [hNp]
      exact hS.lightlikeTransversalVec_apply_rad hξp hξ0
    rw [transversalShapeOp_def, map_add, map_neg, map_smul, add_apply, neg_apply, smul_apply,
      smul_eq_mul, hNξ, mul_one, ← transversalOneForm_def, neg_add_cancel]
  · have hsum := apply_leviCivita_add_eq_zero_of_eventuallyEq_const g' hN_diff hN_diff hN_null (X p)
    rw [g'.apply_comm p (N p) (g'.leviCivitaConnection N p (X p))] at hsum
    have hdNN : g' p (g'.leviCivitaConnection N p (X p)) (N p) = 0 := by linarith
    rw [transversalShapeOp_def, map_add, map_neg, map_smul, add_apply, neg_apply, smul_apply,
      smul_eq_mul, hdNN, hN_null.self_of_nhds]
    ring

/-- **Screen Gauss Equation (Decomposition).**
For any ambient vector fields `X, W, ξ, N`, `∇_X W = ∇*_X W + C(X, W) • ξ`. -/
theorem lightlikeCovDeriv_eq_screenCovDeriv_add
    (g' : ContMDiffNondegenerateMetric (I := I') (M := M'))
    (X W ξ N : Π y : M', TangentSpace I' y) (p : M') :
    lightlikeCovDeriv g' X W ξ N p =
      screenCovDeriv g' X W ξ N p + screenSecondFF g' X W ξ N p • ξ p := by
  rw [screenCovDeriv_def, sub_add_cancel]

/-- **Screen Gauss Equation (Screen-Valuedness of `∇*`).**
When `ξ p ∈ H⊥` is nonzero and `N p = hS.lightlikeTransversalVec (ξ p)`, the screen covariant
derivative `∇*_X W` lies in the screen subspace `S`. -/
theorem screenCovDeriv_mem_screen
    (g' : ContMDiffNondegenerateMetric (I := I') (M := M')) {p : M'}
    {H S : Submodule ℝ (TangentSpace I' p)}
    (hS : (g' p).toBilinForm.IsScreenSubspace H S)
    (X W ξ N : Π y : M', TangentSpace I' y)
    (hξp : ξ p ∈ (g' p).toBilinForm.orthogonal H) (hξ0 : ξ p ≠ 0)
    (hNp : N p = hS.lightlikeTransversalVec (ξ p)) :
    screenCovDeriv g' X W ξ N p ∈ S := by
  have := VectorBundle.finiteDimensional ℝ E' (TangentSpace I') p
  refine mem_screen_of_apply_rad_and_transversal_eq_zero g' hS hξp hξ0 hNp ?_ ?_
  · have hH : lightlikeCovDeriv g' X W ξ N p ∈ H :=
      lightlikeCovDeriv_mem_hyperplane g' hS X W ξ N hξp hξ0 hNp
    have hwξ : g' p (lightlikeCovDeriv g' X W ξ N p) (ξ p) = 0 :=
      (hS.isLightlikeHyperplane.mem_iff_apply_eq_zero hξp hξ0).mp hH
    have hξξ : g' p (ξ p) (ξ p) = 0 :=
      hS.isLightlikeHyperplane.apply_self_eq_zero_of_mem_orthogonal hξp
    rw [screenCovDeriv_def, map_sub, map_smul, sub_apply, smul_apply, smul_eq_mul, hwξ, hξξ,
      mul_zero, sub_zero]
  · have hξN : g' p (ξ p) (N p) = 1 := by
      rw [hNp]
      exact hS.apply_lightlikeTransversalVec hξp hξ0
    rw [screenCovDeriv_def, map_sub, map_smul, sub_apply, smul_apply, smul_eq_mul, hξN, mul_one,
      ← screenSecondFF_def, sub_self]

/-- **Screen Weingarten Equation (Decomposition of `∇_X ξ`).**
For any ambient vector fields `X, ξ, N`, `∇_X ξ = -A*_ξ X - τ(X) • ξ`. -/
theorem lightlikeCovDeriv_rad_eq
    (g' : ContMDiffNondegenerateMetric (I := I') (M := M'))
    (X ξ N : Π y : M', TangentSpace I' y) (p : M') :
    lightlikeCovDeriv g' X ξ ξ N p =
      -screenShapeOp g' X ξ N p - transversalOneForm g' X ξ N p • ξ p := by
  rw [screenShapeOp_def]
  abel

/-- For a locally null differentiable normal radical section `ξ`, `∇'_X ξ = ∇_X ξ`. -/
theorem leviCivitaConnection_rad_eq_lightlikeCovDeriv
    (g' : ContMDiffNondegenerateMetric (I := I') (M := M')) {p : M'}
    (X : Π y : M', TangentSpace I' y) {ξ : Π y : M', TangentSpace I' y}
    (N : Π y : M', TangentSpace I' y)
    (hξ_diff : MDiffAt (T% ξ) p)
    (hξ_null : ∀ᶠ y in 𝓝 p, g' y (ξ y) (ξ y) = 0) :
    g'.leviCivitaConnection ξ p (X p) = lightlikeCovDeriv g' X ξ ξ N p := by
  rw [lightlikeCovDeriv_def, lightlikeSecondFF_rad_right g' X hξ_diff hξ_null, zero_smul, sub_zero]

/-- **Screen Weingarten Equation (Ambient Form).**
For a locally null differentiable normal radical section `ξ`,
`∇'_X ξ = -A*_ξ X - τ(X) • ξ`. -/
theorem leviCivitaConnection_rad_eq_screenShapeOp
    (g' : ContMDiffNondegenerateMetric (I := I') (M := M')) {p : M'}
    (X : Π y : M', TangentSpace I' y) {ξ : Π y : M', TangentSpace I' y}
    (N : Π y : M', TangentSpace I' y)
    (hξ_diff : MDiffAt (T% ξ) p)
    (hξ_null : ∀ᶠ y in 𝓝 p, g' y (ξ y) (ξ y) = 0) :
    g'.leviCivitaConnection ξ p (X p) =
      -screenShapeOp g' X ξ N p - transversalOneForm g' X ξ N p • ξ p := by
  rw [leviCivitaConnection_rad_eq_lightlikeCovDeriv g' X N hξ_diff hξ_null,
    lightlikeCovDeriv_rad_eq]

/-- **Screen Weingarten Equation (Screen-Valuedness of `A*_ξ`).**
When `ξ` and `N` are differentiable at `p` with `g'(ξ, ξ) = 0` and `g'(ξ, N) = 1` near `p` and
`N p = hS.lightlikeTransversalVec (ξ p)`, `screenShapeOp g' X ξ N p` lies in `S`. -/
theorem screenShapeOp_mem_screen
    (g' : ContMDiffNondegenerateMetric (I := I') (M := M')) {p : M'}
    {H S : Submodule ℝ (TangentSpace I' p)}
    (hS : (g' p).toBilinForm.IsScreenSubspace H S)
    (X : Π y : M', TangentSpace I' y) {ξ N : Π y : M', TangentSpace I' y}
    (hξp : ξ p ∈ (g' p).toBilinForm.orthogonal H) (hξ0 : ξ p ≠ 0)
    (hNp : N p = hS.lightlikeTransversalVec (ξ p))
    (hξ_diff : MDiffAt (T% ξ) p) (hN_diff : MDiffAt (T% N) p)
    (hξ_null : ∀ᶠ y in 𝓝 p, g' y (ξ y) (ξ y) = 0)
    (hξN_one : ∀ᶠ y in 𝓝 p, g' y (ξ y) (N y) = 1) :
    screenShapeOp g' X ξ N p ∈ S := by
  have := VectorBundle.finiteDimensional ℝ E' (TangentSpace I') p
  refine mem_screen_of_apply_rad_and_transversal_eq_zero g' hS hξp hξ0 hNp ?_ ?_
  · have hH : lightlikeCovDeriv g' X ξ ξ N p ∈ H :=
      lightlikeCovDeriv_mem_hyperplane g' hS X ξ ξ N hξp hξ0 hNp
    have hwξ : g' p (lightlikeCovDeriv g' X ξ ξ N p) (ξ p) = 0 :=
      (hS.isLightlikeHyperplane.mem_iff_apply_eq_zero hξp hξ0).mp hH
    rw [screenShapeOp_def, map_sub, map_neg, map_smul, sub_apply, neg_apply, smul_apply,
      smul_eq_mul, hwξ, hξ_null.self_of_nhds]
    ring
  · have hsum := apply_leviCivita_add_eq_zero_of_eventuallyEq_const g' hξ_diff hN_diff hξN_one (X p)
    have hτ : g' p (ξ p) (g'.leviCivitaConnection N p (X p)) = transversalOneForm g' X ξ N p := by
      rw [g'.apply_comm p (ξ p), transversalOneForm_def]
    rw [hτ] at hsum
    have hdξN : g' p (g'.leviCivitaConnection ξ p (X p)) (N p) =
        -transversalOneForm g' X ξ N p := by linarith
    rw [screenShapeOp_def, ← leviCivitaConnection_rad_eq_lightlikeCovDeriv g' X N hξ_diff hξ_null,
      map_sub, map_neg, map_smul, sub_apply, neg_apply, smul_apply, smul_eq_mul, hdξN,
      hξN_one.self_of_nhds]
    ring

/-- **Shape-Operator / Lightlike Second-Fundamental-Form Identity.**
If `Y` and `ξ` are differentiable at `p` with `g'(ξ, ξ) = 0` and `g'(Y, ξ) = 0` near `p`, then
`g'(A*_ξ X, Y) = B(X, Y)`. -/
theorem apply_screenShapeOp_eq_lightlikeSecondFF
    (g' : ContMDiffNondegenerateMetric (I := I') (M := M')) {p : M'}
    (X : Π y : M', TangentSpace I' y) {Y ξ : Π y : M', TangentSpace I' y}
    (N : Π y : M', TangentSpace I' y)
    (hY_diff : MDiffAt (T% Y) p) (hξ_diff : MDiffAt (T% ξ) p)
    (hξ_null : ∀ᶠ y in 𝓝 p, g' y (ξ y) (ξ y) = 0)
    (hYξ : ∀ᶠ y in 𝓝 p, g' y (Y y) (ξ y) = 0) :
    g' p (screenShapeOp g' X ξ N p) (Y p) = lightlikeSecondFF g' X Y ξ p := by
  have hsum := apply_leviCivita_add_eq_zero_of_eventuallyEq_const g' hY_diff hξ_diff hYξ (X p)
  have hξYp : g' p (ξ p) (Y p) = 0 :=
    (g'.apply_comm p (ξ p) (Y p)).trans hYξ.self_of_nhds
  rw [screenShapeOp_def, ← leviCivitaConnection_rad_eq_lightlikeCovDeriv g' X N hξ_diff hξ_null,
    map_sub, map_neg, map_smul, sub_apply, neg_apply, smul_apply, smul_eq_mul, hξYp, mul_zero,
    sub_zero, g'.apply_comm p (g'.leviCivitaConnection ξ p (X p)) (Y p), lightlikeSecondFF_def]
  linarith

/-- **Transversal Shape-Operator / Screen Second-Fundamental-Form Identity.**
If `W` and `N` are differentiable at `p` with `g' p (N p) (N p) = 0` and `g'(W, N) = 0` near `p`
(for example when `W` is locally tangent to `S`), then `g'(A_N X, W) = C(X, W)`. -/
theorem apply_transversalShapeOp_eq_screenSecondFF
    (g' : ContMDiffNondegenerateMetric (I := I') (M := M')) {p : M'}
    (X : Π y : M', TangentSpace I' y) {W : Π y : M', TangentSpace I' y}
    (ξ : Π y : M', TangentSpace I' y) {N : Π y : M', TangentSpace I' y}
    (hW_diff : MDiffAt (T% W) p) (hN_diff : MDiffAt (T% N) p)
    (hN_null_p : g' p (N p) (N p) = 0)
    (hWN : ∀ᶠ y in 𝓝 p, g' y (W y) (N y) = 0) :
    g' p (transversalShapeOp g' X ξ N p) (W p) = screenSecondFF g' X W ξ N p := by
  have hsum := apply_leviCivita_add_eq_zero_of_eventuallyEq_const g' hW_diff hN_diff hWN (X p)
  have hNWp : g' p (N p) (W p) = 0 :=
    (g'.apply_comm p (N p) (W p)).trans hWN.self_of_nhds
  rw [transversalShapeOp_def, map_add, map_neg, map_smul, add_apply, neg_apply, smul_apply,
    smul_eq_mul, hNWp, mul_zero, add_zero,
    g'.apply_comm p (g'.leviCivitaConnection N p (X p)) (W p), screenSecondFF_def,
    lightlikeCovDeriv_def, map_sub, map_smul, sub_apply, smul_apply, smul_eq_mul, hN_null_p,
    mul_zero, sub_zero]
  linarith

/-- **Non-Metricity Defect Formula of the Induced Lightlike Connection `∇`.**
For any vector fields `Y, Z` differentiable at `p`, the failure of `lightlikeCovDeriv` to preserve
`g'` along `X p` is `B(X, Y) g'(Z, N) + B(X, Z) g'(Y, N)`. -/
theorem mvfderiv_apply_sub_lightlikeCovDeriv
    (g' : ContMDiffNondegenerateMetric (I := I') (M := M')) {p : M'}
    (X : Π y : M', TangentSpace I' y) {Y Z : Π y : M', TangentSpace I' y}
    (ξ N : Π y : M', TangentSpace I' y)
    (hY_diff : MDiffAt (T% Y) p) (hZ_diff : MDiffAt (T% Z) p) :
    mvfderiv I' (fun y ↦ g' y (Y y) (Z y)) p (X p) -
        g' p (lightlikeCovDeriv g' X Y ξ N p) (Z p) -
        g' p (Y p) (lightlikeCovDeriv g' X Z ξ N p) =
      lightlikeSecondFF g' X Y ξ p * g' p (Z p) (N p) +
        lightlikeSecondFF g' X Z ξ p * g' p (Y p) (N p) := by
  have hm :=
    g'.isLeviCivitaConnection_leviCivitaConnection.isMetricCompatible.mvfderiv_eq
      hY_diff hZ_diff (X p)
  rw [hm, leviCivitaConnection_eq_lightlikeCovDeriv_add g' X Y ξ N p,
    leviCivitaConnection_eq_lightlikeCovDeriv_add g' X Z ξ N p]
  simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul, g'.apply_comm p (N p) (Z p)]
  ring

/-- **Metric Compatibility of the Screen Connection `∇*` on `S`.**
For vector fields `W₁, W₂` differentiable at `p` whose values at `p` lie in `S`, the screen
covariant derivative `∇*` satisfies the exact metric product rule
`X(g'(W₁, W₂)) = g'(∇*_X W₁, W₂) + g'(W₁, ∇*_X W₂)`. -/
theorem mvfderiv_apply_eq_screenCovDeriv
    (g' : ContMDiffNondegenerateMetric (I := I') (M := M')) {p : M'}
    {H S : Submodule ℝ (TangentSpace I' p)}
    (hS : (g' p).toBilinForm.IsScreenSubspace H S)
    (X : Π y : M', TangentSpace I' y) {W₁ W₂ : Π y : M', TangentSpace I' y}
    (ξ N : Π y : M', TangentSpace I' y)
    (hξp : ξ p ∈ (g' p).toBilinForm.orthogonal H) (hξ0 : ξ p ≠ 0)
    (hNp : N p = hS.lightlikeTransversalVec (ξ p))
    (hW₁_diff : MDiffAt (T% W₁) p) (hW₂_diff : MDiffAt (T% W₂) p)
    (hW₁S : W₁ p ∈ S) (hW₂S : W₂ p ∈ S) :
    mvfderiv I' (fun y ↦ g' y (W₁ y) (W₂ y)) p (X p) =
      g' p (screenCovDeriv g' X W₁ ξ N p) (W₂ p) +
        g' p (W₁ p) (screenCovDeriv g' X W₂ ξ N p) := by
  have := VectorBundle.finiteDimensional ℝ E' (TangentSpace I') p
  have hdefect := mvfderiv_apply_sub_lightlikeCovDeriv g' X ξ N hW₁_diff hW₂_diff
  have hW₁N : g' p (W₁ p) (N p) = 0 := by
    rw [hNp, g'.apply_comm]
    exact (hS.lightlikeTransversalVec_spec hξp hξ0).2.2 (W₁ p) hW₁S
  have hW₂N : g' p (W₂ p) (N p) = 0 := by
    rw [hNp, g'.apply_comm]
    exact (hS.lightlikeTransversalVec_spec hξp hξ0).2.2 (W₂ p) hW₂S
  have hW₁ξ : g' p (W₁ p) (ξ p) = 0 :=
    hS.apply_eq_zero_of_mem_screen_of_mem_orthogonal (W₁ p) hW₁S (ξ p) hξp
  have hξW₂ : g' p (ξ p) (W₂ p) = 0 :=
    hS.apply_eq_zero_of_mem_orthogonal_of_mem_screen hξp hW₂S
  rw [hW₁N, hW₂N, mul_zero, mul_zero, add_zero] at hdefect
  rw [lightlikeCovDeriv_eq_screenCovDeriv_add g' X W₁ ξ N p,
    lightlikeCovDeriv_eq_screenCovDeriv_add g' X W₂ ξ N p] at hdefect
  simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul, hξW₂, hW₁ξ, mul_zero,
    add_zero] at hdefect
  linarith

end GaussWeingarten

/-! ### 3. Concrete Smooth Minkowski 4-Space Lightlike-Hypersurface Witnesses -/

section MinkowskiWitness

/-- Continuous bilinear form of Minkowski 4-space `(-, +, +, +)` on `Fin 4 → ℝ`. -/
private def minkowskiFourCLM : (Fin 4 → ℝ) →L[ℝ] (Fin 4 → ℝ) →L[ℝ] ℝ :=
  -(ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) 0).smulRight
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) 0) +
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) 1).smulRight
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) 1) +
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) 2).smulRight
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) 2) +
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) 3).smulRight
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) 3)

private theorem minkowskiFourCLM_apply (u v : Fin 4 → ℝ) :
    minkowskiFourCLM u v = -u 0 * v 0 + u 1 * v 1 + u 2 * v 2 + u 3 * v 3 := by
  simp only [minkowskiFourCLM, add_apply, neg_apply, smul_apply,
    ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.proj_apply, smul_eq_mul]
  ring

private theorem isSymm_minkowskiFourCLM : minkowskiFourCLM.toBilinForm.IsSymm :=
  ⟨fun u v ↦ by simp only [ContinuousLinearMap.toBilinForm_apply, minkowskiFourCLM_apply]; ring⟩

private theorem nondegenerate_minkowskiFourCLM : minkowskiFourCLM.toBilinForm.Nondegenerate := by
  refine LinearMap.IsRefl.nondegenerate_iff_separatingLeft isSymm_minkowskiFourCLM.isRefl |>.2 ?_
  intro u hu
  have h0 := hu ![1, 0, 0, 0]
  have h1 := hu ![0, 1, 0, 0]
  have h2 := hu ![0, 0, 1, 0]
  have h3 := hu ![0, 0, 0, 1]
  simp only [ContinuousLinearMap.toBilinForm_apply, minkowskiFourCLM_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h0 h1 h2 h3
  ext i
  fin_cases i <;> simp <;> linarith

/-- The smooth **Minkowski 4-metric** of signature `(3, 1)` on `Fin 4 → ℝ`, with pairing
`-u 0 * v 0 + u 1 * v 1 + u 2 * v 2 + u 3 * v 3`. -/
def minkowskiFourMetric :
    ContMDiffNondegenerateMetric (I := 𝓘(ℝ, Fin 4 → ℝ)) (M := Fin 4 → ℝ) where
  toContMDiffSection :=
    ⟨fun _ ↦ minkowskiFourCLM, by
      refine TauCeti.contMDiff_hom_bundle_of_inCoordinates_eq_const
        (F₁ := Fin 4 → ℝ) (V := TangentSpace 𝓘(ℝ, Fin 4 → ℝ))
        (F₂ := (Fin 4 → ℝ) →L[ℝ] ℝ)
        (W := fun x : Fin 4 → ℝ ↦ TangentSpace 𝓘(ℝ, Fin 4 → ℝ) x →L[ℝ] ℝ)
        (c := fun _ ↦ minkowskiFourCLM) fun a x _ hx₂ ↦ ?_
      ext u v
      simp only [ContinuousLinearMap.inCoordinates, ContinuousLinearMap.comp_apply,
        TangentBundle.symmL_model_space]
      let L : TangentSpace 𝓘(ℝ, Fin 4 → ℝ) x →L[ℝ] ℝ := minkowskiFourCLM u
      change ((trivializationAt ((Fin 4 → ℝ) →L[ℝ] ℝ)
          (fun y : Fin 4 → ℝ ↦ TangentSpace 𝓘(ℝ, Fin 4 → ℝ) y →L[ℝ] ℝ) a).continuousLinearMapAt
          ℝ x L) v = _
      rw [Trivialization.continuousLinearMapAt_apply, Trivialization.coe_linearMapAt_of_mem _ hx₂]
      dsimp only
      rw [hom_trivializationAt_apply]
      simp only [ContinuousLinearMap.inCoordinates, ContinuousLinearMap.comp_apply,
        TangentBundle.symmL_model_space, Trivial.fiberBundle_trivializationAt',
        Trivial.continuousLinearMapAt_trivialization, ContinuousLinearMap.id_apply]
      rfl⟩
  symm _ := isSymm_minkowskiFourCLM
  nondegenerate _ := nondegenerate_minkowskiFourCLM

/-- Defining coordinate formula for `minkowskiFourMetric`. -/
theorem minkowskiFourMetric_def (x u v : Fin 4 → ℝ) :
    minkowskiFourMetric x u v = -u 0 * v 0 + u 1 * v 1 + u 2 * v 2 + u 3 * v 3 :=
  minkowskiFourCLM_apply u v

@[simp, grind =]
theorem minkowskiFourMetric_apply (x u v : Fin 4 → ℝ) :
    minkowskiFourMetric x u v = -u 0 * v 0 + u 1 * v 1 + u 2 * v 2 + u 3 * v 3 :=
  minkowskiFourCLM_apply u v

/-- On `(Fin 4 → ℝ, minkowskiFourMetric)`, the Levi-Civita connection agrees with the flat Fréchet
derivative on every differentiable vector field. -/
private theorem leviCivitaConnection_minkowskiFourMetric_apply
    {Y₀ : (Fin 4 → ℝ) → Fin 4 → ℝ} {x : Fin 4 → ℝ}
    (hY : DifferentiableAt ℝ Y₀ x) (v : TangentSpace 𝓘(ℝ, Fin 4 → ℝ) x) :
    (minkowskiFourMetric.leviCivitaConnection
      (fun y ↦ (Y₀ y : TangentSpace 𝓘(ℝ, Fin 4 → ℝ) y)) x v : Fin 4 → ℝ) =
      fderiv ℝ Y₀ x (v : Fin 4 → ℝ) := by
  let Y : Π y : Fin 4 → ℝ, TangentSpace 𝓘(ℝ, Fin 4 → ℝ) y := fun y ↦ Y₀ y
  let C (a : Fin 4 → ℝ) : Π y : Fin 4 → ℝ, TangentSpace 𝓘(ℝ, Fin 4 → ℝ) y := fun _ ↦ a
  have hC (a : Fin 4 → ℝ) :
      MDifferentiableAt 𝓘(ℝ, Fin 4 → ℝ) (𝓘(ℝ, Fin 4 → ℝ).tangent) (T% (C a)) x :=
    mdifferentiableAt_vectorSpace_iff_differentiableAt.2 (differentiableAt_const a)
  have hY' : MDifferentiableAt 𝓘(ℝ, Fin 4 → ℝ) (𝓘(ℝ, Fin 4 → ℝ).tangent) (T% Y) x :=
    mdifferentiableAt_vectorSpace_iff_differentiableAt.2 hY
  let v₀ : Fin 4 → ℝ := v
  let d : Fin 4 → ℝ := minkowskiFourMetric.leviCivitaConnection Y x v
  change d = fderiv ℝ Y₀ x v₀
  apply sub_eq_zero.mp
  refine nondegenerate_minkowskiFourCLM.1 (d - fderiv ℝ Y₀ x v₀) fun w ↦ ?_
  have hk := minkowskiFourMetric.two_apply_leviCivitaConnection_eq_koszul
    (X := C v₀) (Y := Y) (Z := C w) (hC v₀) hY' (hC w)
  have hbr₁ : mlieBracket 𝓘(ℝ, Fin 4 → ℝ) (C v₀) Y x = fderiv ℝ Y₀ x v₀ :=
    mlieBracket_const_left_model_space v₀ Y x
  have hbr₂ : mlieBracket 𝓘(ℝ, Fin 4 → ℝ) (C v₀) (C w) x = 0 :=
    mlieBracket_const_model_space v₀ w x
  have hbr₃ : mlieBracket 𝓘(ℝ, Fin 4 → ℝ) Y (C w) x = -fderiv ℝ Y₀ x w :=
    mlieBracket_const_right_model_space Y w x
  have hd₁ : mvfderiv 𝓘(ℝ, Fin 4 → ℝ) (fun y ↦ minkowskiFourMetric y (Y y) w) x v =
      minkowskiFourCLM (fderiv ℝ Y₀ x v₀) w := by
    rw [mvfderiv_eq_fderiv]
    change fderiv ℝ (fun y ↦ minkowskiFourCLM (Y₀ y) w) x v₀ = _
    have hb := (minkowskiFourCLM.flip w).hasFDerivAt.comp x hY.hasFDerivAt
    simpa [Function.comp_def] using DFunLike.congr_fun hb.fderiv v₀
  have hd₂ : mvfderiv 𝓘(ℝ, Fin 4 → ℝ) (fun y ↦ minkowskiFourMetric y w v₀) x (Y x) = 0 := by
    change mvfderiv 𝓘(ℝ, Fin 4 → ℝ) (fun _ ↦ minkowskiFourCLM w v₀) x (Y x) = 0
    rw [mvfderiv_const, zero_apply]
  have hd₃ : mvfderiv 𝓘(ℝ, Fin 4 → ℝ) (fun y ↦ minkowskiFourMetric y v₀ (Y y)) x w =
      minkowskiFourCLM v₀ (fderiv ℝ Y₀ x w) := by
    rw [mvfderiv_eq_fderiv]
    change fderiv ℝ (fun y ↦ minkowskiFourCLM v₀ (Y₀ y)) x w = _
    have hb := (minkowskiFourCLM v₀).hasFDerivAt.comp x hY.hasFDerivAt
    simpa [Function.comp_def] using DFunLike.congr_fun hb.fderiv w
  rw [ContMDiffNondegenerateMetric.koszul_apply] at hk
  dsimp only [C] at hk
  rw [hd₁, hd₂, hd₃, hbr₁, hbr₂, hbr₃] at hk
  change minkowskiFourCLM (d - fderiv ℝ Y₀ x v₀) w = 0
  have hkd : 2 * minkowskiFourCLM d w = 2 * minkowskiFourCLM (fderiv ℝ Y₀ x v₀) w := by
    change 2 * minkowskiFourMetric x (minkowskiFourMetric.leviCivitaConnection Y x v) w = _
    rw [hk]
    simp only [map_zero, zero_apply, minkowskiFourMetric_apply, minkowskiFourCLM_apply,
      Pi.neg_apply]
    ring
  rw [map_sub, sub_apply]
  linarith

/-- The canonical null hyperplane `{u : Fin 4 → ℝ | u 0 = u 1}` in Minkowski 4-space. -/
def minkowskiNullHyperplane : Submodule ℝ (Fin 4 → ℝ) :=
  LinearMap.ker (LinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) 0 -
    LinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) 1)

@[simp, grind =]
theorem mem_minkowskiNullHyperplane_iff (u : Fin 4 → ℝ) :
    u ∈ minkowskiNullHyperplane ↔ u 0 = u 1 := by
  change (u 0 - u 1 = 0) ↔ u 0 = u 1
  exact sub_eq_zero

/-- The canonical spatial screen subspace `{u ∈ minkowskiNullHyperplane | u 0 = 0}` (where both
`u 0 = 0` and `u 1 = 0`). -/
def minkowskiNullScreen : Submodule ℝ minkowskiNullHyperplane :=
  LinearMap.ker ((LinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) 0).comp
    minkowskiNullHyperplane.subtype)

@[simp, grind =]
theorem mem_minkowskiNullScreen_iff (u : minkowskiNullHyperplane) :
    u ∈ minkowskiNullScreen ↔ (u : Fin 4 → ℝ) 0 = 0 := by
  rfl

private theorem isScreenSubspace_minkowskiFourCLM :
    minkowskiFourCLM.toBilinForm.IsScreenSubspace
      minkowskiNullHyperplane (minkowskiNullScreen.map minkowskiNullHyperplane.subtype) := by
  let B : LinearMap.BilinForm ℝ (Fin 4 → ℝ) := minkowskiFourCLM.toBilinForm
  have horth : B.orthogonal minkowskiNullHyperplane = ℝ ∙ (![1, 1, 0, 0] : Fin 4 → ℝ) := by
    ext u
    rw [LinearMap.BilinForm.mem_orthogonal_iff, Submodule.mem_span_singleton]
    constructor
    · intro hu
      have h1 := hu ![1, 1, 0, 0] (by simp)
      have h2 := hu ![0, 0, 1, 0] (by simp)
      have h3 := hu ![0, 0, 0, 1] (by simp)
      simp only [B, ContinuousLinearMap.toBilinForm_apply, minkowskiFourCLM_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h1 h2 h3
      refine ⟨u 0, ?_⟩
      ext i
      fin_cases i <;> simp <;> linarith
    · rintro ⟨c, rfl⟩ w hw
      have hw01 : w 0 = w 1 := (mem_minkowskiNullHyperplane_iff w).mp hw
      simp only [B, ContinuousLinearMap.toBilinForm_apply, minkowskiFourCLM_apply,
        Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val, hw01]
      ring
  have hH : B.IsLightlikeHyperplane minkowskiNullHyperplane := by
    rw [LinearMap.BilinForm.isLightlikeHyperplane_iff]
    refine ⟨isSymm_minkowskiFourCLM, nondegenerate_minkowskiFourCLM, ?_, ?_⟩
    · have hdim := B.finrank_orthogonal nondegenerate_minkowskiFourCLM minkowskiNullHyperplane
      have h1 : Module.finrank ℝ (B.orthogonal minkowskiNullHyperplane) = 1 := by
        rw [horth]
        refine finrank_span_singleton fun h0 ↦ ?_
        have := congrFun h0 0
        norm_num at this
      have hle := Submodule.finrank_le minkowskiNullHyperplane
      rw [h1, Module.finrank_fin_fun] at hdim
      rw [Module.finrank_fin_fun] at hle
      rw [Module.finrank_fin_fun]
      omega
    · rw [horth]
      refine Submodule.span_le.mpr (Set.singleton_subset_iff.mpr ?_)
      simp
  rw [LinearMap.BilinForm.isScreenSubspace_iff]
  refine ⟨hH, Submodule.map_subtype_le _ _, ?_, ?_⟩
  · rw [horth, Submodule.disjoint_def]
    rintro u ⟨w, hw, rfl⟩ hu
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hu
    have h0 : (w : Fin 4 → ℝ) 0 = 0 := (mem_minkowskiNullScreen_iff w).mp hw
    have hc0 : c = 0 := by
      have hval := congrFun hc 0
      simp only [Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, mul_one] at hval
      exact hval.trans h0
    rw [← hc, hc0, zero_smul]
  · rw [horth]
    apply le_antisymm
    · refine sup_le (Submodule.map_subtype_le _ _) ?_
      rw [← horth]
      exact hH.orthogonal_le
    · intro u hu
      have hu01 : u 0 = u 1 := (mem_minkowskiNullHyperplane_iff u).mp hu
      let sVec : Fin 4 → ℝ := ![0, 0, u 2, u 3]
      have hsH : sVec ∈ minkowskiNullHyperplane := by simp [sVec]
      have hsS : (⟨sVec, hsH⟩ : minkowskiNullHyperplane) ∈ minkowskiNullScreen := by simp [sVec]
      have hdecomp : u = sVec + u 0 • (![1, 1, 0, 0] : Fin 4 → ℝ) := by
        ext i
        fin_cases i <;> simp [sVec, hu01]
      rw [hdecomp]
      exact Submodule.add_mem_sup (Submodule.mem_map_of_mem hsS)
        (Submodule.smul_mem _ (u 0) (Submodule.mem_span_singleton_self _))

/-- At every point of `Fin 4 → ℝ`, `minkowskiNullScreen` maps to a screen subspace of
`minkowskiNullHyperplane` under `minkowskiFourMetric`. -/
theorem isScreenSubspace_minkowskiNullHyperplane (y : Fin 4 → ℝ) :
    (minkowskiFourMetric y).toBilinForm.IsScreenSubspace
      minkowskiNullHyperplane (minkowskiNullScreen.map minkowskiNullHyperplane.subtype) :=
  isScreenSubspace_minkowskiFourCLM

/-- The canonical smooth `LightlikeHypersurface` given by the null hyperplane `x₀ = x₁` in
4-dimensional Minkowski space `(Fin 4 → ℝ, minkowskiFourMetric)`. -/
def minkowskiNullHypersurface :
    LightlikeHypersurface 𝓘(ℝ, minkowskiNullHyperplane) 𝓘(ℝ, Fin 4 → ℝ)
      minkowskiFourMetric minkowskiNullHyperplane :=
  LightlikeHypersurface.ofHyperplane minkowskiFourMetric
    minkowskiNullHyperplane minkowskiNullScreen
    fun y ↦ isScreenSubspace_minkowskiNullHyperplane (y : Fin 4 → ℝ)

/-- Explicit evaluation of the Duggal--Bejancu lightlike transversal vector of
`minkowskiNullHypersurface` for the null normal generator `ξ₀ = ![1, 1, 0, 0]`. -/
theorem transversalVec_minkowskiNullHypersurface (y : minkowskiNullHyperplane) :
    minkowskiNullHypersurface.transversalVec y (![1, 1, 0, 0] : Fin 4 → ℝ) =
      ((![-1 / 2, 1 / 2, 0, 0] : Fin 4 → ℝ) :
        TangentSpace 𝓘(ℝ, Fin 4 → ℝ) (minkowskiNullHypersurface.immersion y)) := by
  refine (minkowskiNullHypersurface.transversalVec_def y _).trans (Eq.symm ?_)
  have hS := minkowskiNullHypersurface.isScreenSubspace y
  refine hS.eq_lightlikeTransversalVec_of_spec ?_ ?_ ?_ ?_ ?_
  · rw [minkowskiNullHypersurface, LightlikeHypersurface.ofHyperplane_tangentSubspace]
    refine LinearMap.BilinForm.mem_orthogonal_iff.mpr fun w hw ↦ ?_
    let w₀ : Fin 4 → ℝ := w
    have hw01 : w₀ 0 = w₀ 1 := (mem_minkowskiNullHyperplane_iff w₀).mp hw
    change minkowskiFourCLM w₀ (![1, 1, 0, 0] : Fin 4 → ℝ) = 0
    simp [minkowskiFourCLM_apply, hw01]
  · intro h0
    have h0' : (![1, 1, 0, 0] : Fin 4 → ℝ) = 0 := h0
    have := congrFun h0' 0
    simp at this
  · change minkowskiFourCLM (![1, 1, 0, 0] : Fin 4 → ℝ)
      (![-1 / 2, 1 / 2, 0, 0] : Fin 4 → ℝ) = 1
    simp [minkowskiFourCLM_apply]
    norm_num
  · change minkowskiFourCLM (![-1 / 2, 1 / 2, 0, 0] : Fin 4 → ℝ)
      (![-1 / 2, 1 / 2, 0, 0] : Fin 4 → ℝ) = 0
    simp [minkowskiFourCLM_apply]
    norm_num
  · intro z hz
    rw [minkowskiNullHypersurface,
      LightlikeHypersurface.ofHyperplane_ambientScreenSubspace] at hz
    let z₀ : Fin 4 → ℝ := z
    have hz' : z₀ ∈ minkowskiNullScreen.map minkowskiNullHyperplane.subtype := hz
    obtain ⟨w, hw, hwz⟩ := hz'
    have hw0 : (w : Fin 4 → ℝ) 0 = 0 := (mem_minkowskiNullScreen_iff w).mp hw
    have hw01 : (w : Fin 4 → ℝ) 0 = (w : Fin 4 → ℝ) 1 :=
      (mem_minkowskiNullHyperplane_iff w).mp w.2
    have hw1 : (w : Fin 4 → ℝ) 1 = 0 := hw01.symm.trans hw0
    change minkowskiFourCLM (![-1 / 2, 1 / 2, 0, 0] : Fin 4 → ℝ) z₀ = 0
    rw [← hwz]
    simp [minkowskiFourCLM_apply, hw0, hw1]

/-- The signature of `minkowskiFourMetric` is `(3, 1)` at every point of `Fin 4 → ℝ`. -/
theorem signature_minkowskiFourMetric (x : Fin 4 → ℝ) :
    minkowskiFourMetric.signature x = (3, 1) := by
  let S_amb : Submodule ℝ (Fin 4 → ℝ) :=
    minkowskiNullScreen.map minkowskiNullHyperplane.subtype
  let Q₀ := (minkowskiFourCLM.toBilinForm.restrict S_amb).toQuadraticMap
  have heq : QuadraticMap.Equivalent
      (minkowskiFourMetric x).toBilinForm.toQuadraticMap
      minkowskiFourCLM.toBilinForm.toQuadraticMap :=
    ⟨{ toLinearEquiv := (NormedSpace.fromTangentSpace (𝕜 := ℝ) x).toLinearEquiv
       map_app' := fun _ ↦ rfl }⟩
  have h1 : (minkowskiFourMetric.signature x).1 = sigPos Q₀ + 1 := by
    rw [ContMDiffNondegenerateMetric.signature_fst, heq.sigPos_eq]
    exact isScreenSubspace_minkowskiFourCLM.sigPos_toQuadraticMap
  have h2 : (minkowskiFourMetric.signature x).2 = sigNeg Q₀ + 1 := by
    rw [ContMDiffNondegenerateMetric.signature_snd, heq.sigNeg_eq]
    exact isScreenSubspace_minkowskiFourCLM.sigNeg_toQuadraticMap
  have hposQ₀ : Q₀.PosDef := by
    rintro ⟨u, ⟨w, hwS, rfl⟩⟩ hu0
    have hu0_eq : (w : Fin 4 → ℝ) 0 = 0 := (mem_minkowskiNullScreen_iff w).mp hwS
    have hu01 : (w : Fin 4 → ℝ) 0 = (w : Fin 4 → ℝ) 1 :=
      (mem_minkowskiNullHyperplane_iff w).mp w.2
    have hu1_eq : (w : Fin 4 → ℝ) 1 = 0 := hu01.symm.trans hu0_eq
    have hnot : (w : Fin 4 → ℝ) 2 ≠ 0 ∨ (w : Fin 4 → ℝ) 3 ≠ 0 := by
      by_contra! hall
      apply hu0
      apply Subtype.ext
      ext i
      fin_cases i <;> simp [hu0_eq, hu1_eq, hall.1, hall.2]
    change 0 < minkowskiFourCLM (w : Fin 4 → ℝ) (w : Fin 4 → ℝ)
    rw [minkowskiFourCLM_apply, hu0_eq, hu1_eq]
    rcases hnot with h2ne | h3ne
    · have : 0 < (w : Fin 4 → ℝ) 2 * (w : Fin 4 → ℝ) 2 := mul_self_pos.mpr h2ne
      have : 0 ≤ (w : Fin 4 → ℝ) 3 * (w : Fin 4 → ℝ) 3 := mul_self_nonneg _
      linarith
    · have : 0 ≤ (w : Fin 4 → ℝ) 2 * (w : Fin 4 → ℝ) 2 := mul_self_nonneg _
      have : 0 < (w : Fin 4 → ℝ) 3 * (w : Fin 4 → ℝ) 3 := mul_self_pos.mpr h3ne
      linarith
  have hrankS : Module.finrank ℝ S_amb = 2 := by
    have hs := isScreenSubspace_minkowskiFourCLM.finrank_add_two
    rw [Module.finrank_fin_fun] at hs
    dsimp only [S_amb]
    omega
  have hsigNeg0 : sigNeg Q₀ = 0 :=
    (QuadraticForm.posDef_iff_sigNeg_eq_zero_and_radical_eq_bot Q₀).mp hposQ₀ |>.1
  have hrad0 : Q₀.radical = ⊥ :=
    (QuadraticForm.posDef_iff_sigNeg_eq_zero_and_radical_eq_bot Q₀).mp hposQ₀ |>.2
  have hsum := QuadraticForm.sigPos_add_sigNeg_add_radical (Q := Q₀)
  rw [hsigNeg0, hrad0, finrank_bot, hrankS] at hsum
  exact Prod.ext (h1.trans (by omega)) (h2.trans (by omega))

/-- **Curved Minkowski Gauss--Weingarten Witness.**
There exist smooth ambient vector fields `ξ`, `N`, `Y` on `(Fin 4 → ℝ, minkowskiFourMetric)` such
that globally on `Fin 4 → ℝ`, `g'(ξ, ξ) = 0`, `g'(N, N) = 0`, `g'(ξ, N) = 1`, `g'(Y, ξ) = 0`, and
`g'(Y, N) = 0`, while at `0` `ξ 0 = ![1, 1, 0, 0]`, `N 0` is the canonical lightlike transversal
vector of `minkowskiNullHypersurface`, `Y 0` lies in the ambient screen subspace, and the
lightlike second fundamental form is strictly nonzero (`B(Y, Y) = -2 ≠ 0`) with nonvanishing
screen shape operator pairing `g' 0 (A*_ξ Y) (Y 0) = -2`. -/
theorem exists_curved_minkowski_gaussWeingarten_witness :
    ∃ ξ N Y : Π y : Fin 4 → ℝ, TangentSpace 𝓘(ℝ, Fin 4 → ℝ) y,
      (∀ y, minkowskiFourMetric y (ξ y) (ξ y) = 0) ∧
      (∀ y, minkowskiFourMetric y (N y) (N y) = 0) ∧
      (∀ y, minkowskiFourMetric y (ξ y) (N y) = 1) ∧
      (∀ y, minkowskiFourMetric y (Y y) (ξ y) = 0) ∧
      (∀ y, minkowskiFourMetric y (Y y) (N y) = 0) ∧
      N 0 = minkowskiNullHypersurface.transversalVec 0 (ξ 0) ∧
      Y 0 ∈ minkowskiNullHypersurface.ambientScreenSubspace 0 ∧
      lightlikeSecondFF minkowskiFourMetric Y Y ξ 0 = -2 ∧
      minkowskiFourMetric 0 (screenShapeOp minkowskiFourMetric Y ξ N 0) (Y 0) = -2 := by
  let vPlus : Fin 4 → ℝ := ![1, 1, 0, 0]
  let vMinus : Fin 4 → ℝ := ![1, -1, 0, 0]
  let e2 : Fin 4 → ℝ := ![0, 0, 1, 0]
  let nVec : Fin 4 → ℝ := ![-1 / 2, 1 / 2, 0, 0]
  let p2 : (Fin 4 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) 2
  let LY : (Fin 4 → ℝ) →L[ℝ] (Fin 4 → ℝ) := p2.smulRight vMinus
  let ξ₀ : (Fin 4 → ℝ) → Fin 4 → ℝ :=
    fun y ↦ vPlus + (p2 y ^ 2) • vMinus + (2 * p2 y) • e2
  let Y₀ : (Fin 4 → ℝ) → Fin 4 → ℝ := fun y ↦ e2 + LY y
  let ξ : Π y : Fin 4 → ℝ, TangentSpace 𝓘(ℝ, Fin 4 → ℝ) y := fun y ↦ ξ₀ y
  let N : Π y : Fin 4 → ℝ, TangentSpace 𝓘(ℝ, Fin 4 → ℝ) y := fun _ ↦ nVec
  let Y : Π y : Fin 4 → ℝ, TangentSpace 𝓘(ℝ, Fin 4 → ℝ) y := fun y ↦ Y₀ y
  have hY_fderiv : HasFDerivAt Y₀ (0 + LY) 0 :=
    (hasFDerivAt_const e2 0).add LY.hasFDerivAt
  have hY_diff0 : DifferentiableAt ℝ Y₀ 0 := hY_fderiv.differentiableAt
  have hξ_diff0 : DifferentiableAt ℝ ξ₀ 0 := by
    dsimp only [ξ₀]
    fun_prop
  have hξ_null : ∀ y, minkowskiFourMetric y (ξ y) (ξ y) = 0 := fun y ↦ by
    change minkowskiFourMetric y (ξ₀ y) (ξ₀ y) = 0
    simp only [minkowskiFourMetric_apply, ξ₀, vPlus, vMinus, e2, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    ring
  have hYξ_zero : ∀ y, minkowskiFourMetric y (Y y) (ξ y) = 0 := fun y ↦ by
    change minkowskiFourMetric y (Y₀ y) (ξ₀ y) = 0
    simp only [minkowskiFourMetric_apply, Y₀, ξ₀, LY, ContinuousLinearMap.smulRight_apply,
      vPlus, vMinus, e2, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    ring
  have hB : lightlikeSecondFF minkowskiFourMetric Y Y ξ 0 = -2 := by
    rw [lightlikeSecondFF_def]
    have hlc := leviCivitaConnection_minkowskiFourMetric_apply hY_diff0 (Y 0)
    change minkowskiFourMetric 0
      (minkowskiFourMetric.leviCivitaConnection Y 0 (Y 0) : Fin 4 → ℝ) (ξ₀ 0) = -2
    rw [hlc, hY_fderiv.fderiv]
    change minkowskiFourMetric 0 ((0 + LY) (Y₀ 0)) (ξ₀ 0) = -2
    simp only [zero_add, Y₀, ξ₀, LY, p2, ContinuousLinearMap.smulRight_apply,
      ContinuousLinearMap.proj_apply, vPlus, vMinus, e2, Pi.add_apply, Pi.zero_apply,
      Pi.smul_apply, smul_eq_mul, minkowskiFourMetric_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    norm_num
  refine ⟨ξ, N, Y, hξ_null, ?_, ?_, hYξ_zero, ?_, ?_, ?_, hB, ?_⟩
  · intro y
    change minkowskiFourMetric y nVec nVec = 0
    simp only [minkowskiFourMetric_apply, nVec, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val]
    norm_num
  · intro y
    change minkowskiFourMetric y (ξ₀ y) nVec = 1
    simp only [minkowskiFourMetric_apply, ξ₀, vPlus, vMinus, e2, nVec, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    ring
  · intro y
    change minkowskiFourMetric y (Y₀ y) nVec = 0
    simp only [minkowskiFourMetric_apply, Y₀, LY, ContinuousLinearMap.smulRight_apply, vMinus, e2,
      nVec, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val]
    ring
  · have hξ0 : ξ 0 = (vPlus : TangentSpace 𝓘(ℝ, Fin 4 → ℝ) (0 : Fin 4 → ℝ)) := by
      change ξ₀ 0 = vPlus
      ext i
      simp [ξ₀, p2, vPlus, vMinus, e2]
    rw [hξ0]
    exact (transversalVec_minkowskiNullHypersurface 0).symm
  · rw [minkowskiNullHypersurface, LightlikeHypersurface.ofHyperplane_ambientScreenSubspace]
    have hmem : e2 ∈ minkowskiNullScreen.map minkowskiNullHyperplane.subtype :=
      ⟨⟨e2, by simp [e2]⟩, by simp [e2], rfl⟩
    have hY0 : (Y 0 : Fin 4 → ℝ) = e2 := by
      change Y₀ 0 = e2
      ext i
      simp [Y₀, LY, p2, vMinus, e2]
    rw [← hY0] at hmem
    exact hmem
  · have hYm : MDifferentiableAt 𝓘(ℝ, Fin 4 → ℝ) (𝓘(ℝ, Fin 4 → ℝ).tangent) (T% Y) 0 :=
      mdifferentiableAt_vectorSpace_iff_differentiableAt.2 hY_diff0
    have hξm : MDifferentiableAt 𝓘(ℝ, Fin 4 → ℝ) (𝓘(ℝ, Fin 4 → ℝ).tangent) (T% ξ) 0 :=
      mdifferentiableAt_vectorSpace_iff_differentiableAt.2 hξ_diff0
    rw [apply_screenShapeOp_eq_lightlikeSecondFF minkowskiFourMetric Y N hYm hξm
      (Eventually.of_forall hξ_null) (Eventually.of_forall hYξ_zero)]
    exact hB

end MinkowskiWitness

/-! ### 4. Bridge to Intrinsic Immersed Lightlike Hypersurfaces (`StatisticalLightlike`) -/

section ImmersionBridge

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {Ebar : Type*} [NormedAddCommGroup Ebar] [NormedSpace ℝ Ebar] [FiniteDimensional ℝ Ebar]
  {Hbar : Type*} [TopologicalSpace Hbar] {Ibar : ModelWithCorners ℝ Ebar Hbar}
  {Mbar : Type*} [TopologicalSpace Mbar] [ChartedSpace Hbar Mbar] [IsManifold Ibar ∞ Mbar]
  {gbar : ContMDiffNondegenerateMetric (I := Ibar) (M := Mbar)}

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
private theorem pullbackCovDeriv_congr_eventuallyEq
    {covBar : CovariantDerivative Ibar Ebar (fun y : Mbar ↦ TangentSpace Ibar y)}
    {ι : M → Mbar} {Z₁ Z₂ : Π y : M, TangentSpace Ibar (ι y)} {x : M}
    (hZ : ∀ᶠ y in 𝓝 x, Z₁ y = Z₂ y) (v : TangentSpace I x) :
    pullbackCovDeriv covBar ι Z₁ x v = pullbackCovDeriv covBar ι Z₂ x v := by
  rw [pullbackCovDeriv_def, pullbackCovDeriv_def]
  have heq :
      (fun y ↦ (trivializationAt Ebar (TangentSpace Ibar) (ι x)).continuousLinearMapAt ℝ
        (ι y) (Z₁ y)) =ᶠ[𝓝 x]
      fun y ↦ (trivializationAt Ebar (TangentSpace Ibar) (ι x)).continuousLinearMapAt ℝ
        (ι y) (Z₂ y) :=
    hZ.mono fun y hy ↦ by dsimp only; rw [hy]
  rw [heq.mvfderiv_eq, hZ.self_of_nhds]

/-- **Bridge for the lightlike second fundamental form**: along an immersed lightlike hypersurface
`L` rigged on `U` by `(ξ, N)`, the intrinsic second fundamental form `L.secondFundamentalForm`
for `gbar.leviCivitaConnection` agrees at `x ∈ U` with the ambient-field `lightlikeSecondFF`
evaluated on local ambient extensions `Xbar, Wbar, ξbar`. -/
theorem secondFundamentalForm_eq_lightlikeSecondFF (L : LightlikeHypersurface I Ibar gbar M)
    {U : Set M} {ξ : Π y : M, TangentSpace I y}
    {N : Π y : M, TangentSpace Ibar (L.immersion y)}
    (hrig : L.IsNullTransversalRigging U ξ N) {x : M} (hx : x ∈ U) (v : TangentSpace I x)
    {W : Π y : M, TangentSpace I y}
    {Xbar Wbar ξbar : Π z : Mbar, TangentSpace Ibar z}
    (hW_diff : MDiffAt (T% W) x) (hWbar : MDiffAt (T% Wbar) (L.immersion x))
    (hX : Xbar (L.immersion x) = mfderiv I Ibar L.immersion x v)
    (hW : ∀ᶠ y in 𝓝 x, Wbar (L.immersion y) = mfderiv I Ibar L.immersion y (W y))
    (hξ : ξbar (L.immersion x) = mfderiv I Ibar L.immersion x (ξ x)) :
    L.secondFundamentalForm gbar.leviCivitaConnection ξ x v (W x) =
      lightlikeSecondFF gbar Xbar Wbar ξbar (L.immersion x) := by
  rw [L.secondFundamentalForm_apply_eq gbar.leviCivitaConnection hrig hx hW_diff v,
    pullbackCovDeriv_congr_eventuallyEq (hW.mono fun _ hy ↦ hy.symm) v,
    pullbackCovDeriv_comp_eq gbar.leviCivitaConnection
      (L.contMDiff_immersion.mdifferentiable (by simp) x) hWbar v,
    ← hX, ← hξ, lightlikeSecondFF_def]

/-- **Bridge for the induced lightlike covariant derivative**: along an immersed lightlike
hypersurface `L` rigged on `U` by `(ξ, N)`, pushing forward `L.inducedCovDeriv` for
`gbar.leviCivitaConnection` by `dι_x` recovers the ambient-field `lightlikeCovDeriv` at
`L.immersion x`. -/
theorem mfderiv_inducedCovDeriv_eq_lightlikeCovDeriv (L : LightlikeHypersurface I Ibar gbar M)
    {U : Set M} {ξ : Π y : M, TangentSpace I y}
    {N : Π y : M, TangentSpace Ibar (L.immersion y)}
    (hrig : L.IsNullTransversalRigging U ξ N) {x : M} (hx : x ∈ U) (v : TangentSpace I x)
    {W : Π y : M, TangentSpace I y}
    {Xbar Wbar ξbar Nbar : Π z : Mbar, TangentSpace Ibar z}
    (hWbar : MDiffAt (T% Wbar) (L.immersion x))
    (hX : Xbar (L.immersion x) = mfderiv I Ibar L.immersion x v)
    (hW : ∀ᶠ y in 𝓝 x, Wbar (L.immersion y) = mfderiv I Ibar L.immersion y (W y))
    (hξ : ξbar (L.immersion x) = mfderiv I Ibar L.immersion x (ξ x))
    (hN : Nbar (L.immersion x) = N x) :
    mfderiv I Ibar L.immersion x (L.inducedCovDeriv gbar.leviCivitaConnection hrig W x v) =
      lightlikeCovDeriv gbar Xbar Wbar ξbar Nbar (L.immersion x) := by
  have hdecomp :=
    L.mfderiv_tangentialRiggingProj_add_transversal_eq hrig hx
      (pullbackCovDeriv gbar.leviCivitaConnection L.immersion
        (fun y ↦ mfderiv I Ibar L.immersion y (W y)) x v)
  have hsub := eq_sub_of_add_eq hdecomp
  rw [L.inducedCovDeriv_apply, hsub,
    pullbackCovDeriv_congr_eventuallyEq (hW.mono fun _ hy ↦ hy.symm) v,
    pullbackCovDeriv_comp_eq gbar.leviCivitaConnection
      (L.contMDiff_immersion.mdifferentiable (by simp) x) hWbar v,
    ← hX, ← hξ, ← hN, lightlikeCovDeriv_def, lightlikeSecondFF_def]

/-- **Bridge for the screen covariant derivative**: along an immersed lightlike hypersurface `L`
rigged on `U` by `(ξ, N)`, pushing forward the canonical intrinsic operator
`PseudoRiemannian.LightlikeHypersurface.screenCovDeriv` (from
`PaperLib.Geometry.PseudoRiemannian.StatisticalLightlike`) for `gbar.leviCivitaConnection` by
`dι_x` recovers the ambient-field operator `PseudoRiemannian.ambientScreenCovDeriv` (compat alias
`PseudoRiemannian.screenCovDeriv`) at `L.immersion x`. -/
theorem mfderiv_screenCovDeriv_eq_ambientScreenCovDeriv (L : LightlikeHypersurface I Ibar gbar M)
    {U : Set M} {ξ : Π y : M, TangentSpace I y}
    {N : Π y : M, TangentSpace Ibar (L.immersion y)}
    (hrig : L.IsNullTransversalRigging U ξ N) {x : M} (hx : x ∈ U) (v : TangentSpace I x)
    {W : Π y : M, TangentSpace I y}
    {Xbar Wbar ξbar Nbar : Π z : Mbar, TangentSpace Ibar z}
    (hWbar : MDiffAt (T% Wbar) (L.immersion x))
    (hX : Xbar (L.immersion x) = mfderiv I Ibar L.immersion x v)
    (hW : ∀ᶠ y in 𝓝 x, Wbar (L.immersion y) = mfderiv I Ibar L.immersion y (W y))
    (hξ : ξbar (L.immersion x) = mfderiv I Ibar L.immersion x (ξ x))
    (hN : Nbar (L.immersion x) = N x) :
    mfderiv I Ibar L.immersion x (L.screenCovDeriv gbar.leviCivitaConnection hrig W x v) =
      ambientScreenCovDeriv gbar Xbar Wbar ξbar Nbar (L.immersion x) := by
  rw [L.screenCovDeriv_apply, L.screenProj_eq_sub_transversalOneForm_smul hrig hx,
    map_sub, map_smul, L.transversalOneForm_apply,
    mfderiv_inducedCovDeriv_eq_lightlikeCovDeriv L hrig hx v hWbar hX hW hξ hN,
    ← hN, ← hξ, ambientScreenCovDeriv_def, screenSecondFF_def]

/-- **Bridge for the transversal connection one-form**: along an immersed lightlike hypersurface
`L`, `L.transversalConnectionOneForm` for `gbar.leviCivitaConnection` agrees at `x` with the
ambient-field `transversalOneForm` evaluated on local ambient extensions `Xbar, ξbar, Nbar`. -/
theorem transversalConnectionOneForm_eq_transversalOneForm (L : LightlikeHypersurface I Ibar gbar M)
    {ξ : Π y : M, TangentSpace I y} {N : Π y : M, TangentSpace Ibar (L.immersion y)}
    {x : M} (v : TangentSpace I x)
    {Xbar ξbar Nbar : Π z : Mbar, TangentSpace Ibar z}
    (hNbar : MDiffAt (T% Nbar) (L.immersion x))
    (hX : Xbar (L.immersion x) = mfderiv I Ibar L.immersion x v)
    (hξ : ξbar (L.immersion x) = mfderiv I Ibar L.immersion x (ξ x))
    (hN : ∀ᶠ y in 𝓝 x, Nbar (L.immersion y) = N y) :
    L.transversalConnectionOneForm gbar.leviCivitaConnection ξ N x v =
      transversalOneForm gbar Xbar ξbar Nbar (L.immersion x) := by
  rw [L.transversalConnectionOneForm_apply,
    pullbackCovDeriv_congr_eventuallyEq (hN.mono fun _ hy ↦ hy.symm) v,
    pullbackCovDeriv_comp_eq gbar.leviCivitaConnection
      (L.contMDiff_immersion.mdifferentiable (by simp) x) hNbar v,
    ← hX, ← hξ, transversalOneForm_def]

/-- **Bridge for the transversal shape (Weingarten) operator**: along an immersed lightlike
hypersurface `L` rigged on `U` by `(ξ, N)`, pushing forward `L.weingartenOperator` for
`gbar.leviCivitaConnection` by `dι_x` recovers the ambient-field `transversalShapeOp` at
`L.immersion x`. -/
theorem mfderiv_weingartenOperator_eq_transversalShapeOp (L : LightlikeHypersurface I Ibar gbar M)
    {U : Set M} {ξ : Π y : M, TangentSpace I y}
    {N : Π y : M, TangentSpace Ibar (L.immersion y)}
    (hrig : L.IsNullTransversalRigging U ξ N) {x : M} (hx : x ∈ U) (v : TangentSpace I x)
    {Xbar ξbar Nbar : Π z : Mbar, TangentSpace Ibar z}
    (hNbar : MDiffAt (T% Nbar) (L.immersion x))
    (hX : Xbar (L.immersion x) = mfderiv I Ibar L.immersion x v)
    (hξ : ξbar (L.immersion x) = mfderiv I Ibar L.immersion x (ξ x))
    (hN : ∀ᶠ y in 𝓝 x, Nbar (L.immersion y) = N y) :
    mfderiv I Ibar L.immersion x (L.weingartenOperator gbar.leviCivitaConnection hrig x v) =
      transversalShapeOp gbar Xbar ξbar Nbar (L.immersion x) := by
  have hwein := L.weingarten_formula gbar.leviCivitaConnection hrig hx v
  have hshape :
      mfderiv I Ibar L.immersion x (L.weingartenOperator gbar.leviCivitaConnection hrig x v) =
        -pullbackCovDeriv gbar.leviCivitaConnection L.immersion N x v +
          L.transversalConnectionOneForm gbar.leviCivitaConnection ξ N x v • N x := by
    have h1 := eq_sub_of_add_eq hwein.symm
    have h2 := congrArg Neg.neg h1
    simpa [neg_sub, sub_eq_add_neg, add_comm] using h2
  rw [hshape,
    pullbackCovDeriv_congr_eventuallyEq (hN.mono fun _ hy ↦ hy.symm) v,
    pullbackCovDeriv_comp_eq gbar.leviCivitaConnection
      (L.contMDiff_immersion.mdifferentiable (by simp) x) hNbar v,
    transversalConnectionOneForm_eq_transversalOneForm L v hNbar hX hξ hN,
    ← hX, ← hN.self_of_nhds, transversalShapeOp_def]

end ImmersionBridge

end PseudoRiemannian

end
