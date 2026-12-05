module

public import PaperLib.Geometry.Lorentzian.Basic
public import PaperLib.Geometry.Lorentzian.WickMetric
public import PaperLib.Geometry.PseudoRiemannian.Curvature
public import PaperLib.Geometry.PseudoRiemannian.Soliton

import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension
import TauCeti.Geometry.Manifold.VectorField.LieBracket

/-!
# Double Null Frames, Null Structure Coefficients, and Optical Unit-Lapse Calculus

This module develops the intrinsic differential-geometric formalism of four-dimensional
**double null frames** `(L, Lbar, e₀, e₁)` on a smooth manifold `M` equipped with a smooth
symmetric nondegenerate metric `g : TauCeti.Manifold.ContMDiffNondegenerateMetric`:

* The `Lorentzian.DoubleNullFrame` structure on an open subset `U ⊆ M`, automatic linear
  independence of `{L, Lbar, e₀, e₁}`, and the pointwise tangent basis `basisAt`.
* Pointwise null-frame vector decomposition (`eq_nullFrame_decomp`), metric expansion
  (`metric_eq_nullFrame`), metric trace formula (`metricTrace_eq_nullFrame`), and gradient norm
  identity (`lorentzGrad_norm_eq_nullFrame`).
* Orthogonal projection `sphereProj` onto the horizontal 2-plane `span{e₀, e₁}`, projected
  covariant derivative `sphereCovDeriv`, horizontal 1-form covariant derivative
  `sphereCovDerivOneForm`, horizontal divergence `sphereDiv`, curl `sphereCurl`, Laplacian
  `sphereLaplacian`, and the 2D area form and Hodge operators (`areaForm2`, `hodgeDualOneForm`,
  `hodgeDualTwoForm`, `wedgeOneForm`).
* Christodoulou--Klainerman null connection (Ricci) coefficients (`chi`, `chiBar`, `eta`,
  `etaBar`, `xi`, `xiBar`, `omega`, `omegaBar`, `zeta`) and their trace/shear decompositions
  (`trChi`, `trChiBar`, `chiHat`, `chiBarHat`).
* The optical unit-lapse gauge (`IsOpticalUnitLapse`), automatic geodesic propagation from
  closed dual 1-forms (`isOpticalUnitLapse_of_closed`), construction from smooth optical
  functions (`isOpticalUnitLapse_of_lorentzGrad`), all symmetry and vanishing identities for the
  Ricci coefficients, all seven covariant derivative expansion formulas (including
  `∇_{e_B} e_A = ∇̸_{e_B} e_A + (1/2) χ̄_{AB} L + (1/2) χ_{AB} Lbar`), and all deformation tensor
  components of `L` and `Lbar`.

All proofs use standard Lean axioms only.

## Main declarations

* `Lorentzian.DoubleNullFrame`, `Lorentzian.DoubleNullFrame.basisAt`
* `Lorentzian.DoubleNullFrame.eq_nullFrame_decomp`,
  `Lorentzian.DoubleNullFrame.metric_eq_nullFrame`,
  `Lorentzian.DoubleNullFrame.metricTrace_eq_nullFrame`,
  `Lorentzian.DoubleNullFrame.lorentzGrad_norm_eq_nullFrame`
* `Lorentzian.DoubleNullFrame.sphereProj`, `Lorentzian.DoubleNullFrame.sphereCovDeriv`,
  `Lorentzian.DoubleNullFrame.sphereCovDerivOneForm`, `Lorentzian.DoubleNullFrame.sphereDiv`,
  `Lorentzian.DoubleNullFrame.sphereCurl`, `Lorentzian.DoubleNullFrame.sphereLaplacian`,
  `Lorentzian.areaForm2`, `Lorentzian.hodgeDualOneForm`, `Lorentzian.hodgeDualTwoForm`,
  `Lorentzian.wedgeOneForm`
* `Lorentzian.DoubleNullFrame.chi`, `Lorentzian.DoubleNullFrame.chiBar`,
  `Lorentzian.DoubleNullFrame.eta`, `Lorentzian.DoubleNullFrame.etaBar`,
  `Lorentzian.DoubleNullFrame.xi`, `Lorentzian.DoubleNullFrame.xiBar`,
  `Lorentzian.DoubleNullFrame.omega`, `Lorentzian.DoubleNullFrame.omegaBar`,
  `Lorentzian.DoubleNullFrame.zeta`, `Lorentzian.DoubleNullFrame.trChi`,
  `Lorentzian.DoubleNullFrame.trChiBar`, `Lorentzian.DoubleNullFrame.chiHat`,
  `Lorentzian.DoubleNullFrame.chiBarHat`
* `Lorentzian.DoubleNullFrame.IsOpticalUnitLapse`,
  `Lorentzian.DoubleNullFrame.isOpticalUnitLapse_of_closed`,
  `Lorentzian.DoubleNullFrame.isOpticalUnitLapse_of_lorentzGrad`,
  `Lorentzian.DoubleNullFrame.IsOpticalUnitLapse.covDeriv_e_L`,
  `Lorentzian.DoubleNullFrame.IsOpticalUnitLapse.covDeriv_Lbar_L`,
  `Lorentzian.DoubleNullFrame.IsOpticalUnitLapse.covDeriv_e_Lbar`,
  `Lorentzian.DoubleNullFrame.IsOpticalUnitLapse.covDeriv_L_Lbar`,
  `Lorentzian.DoubleNullFrame.IsOpticalUnitLapse.covDeriv_L_e`,
  `Lorentzian.DoubleNullFrame.IsOpticalUnitLapse.covDeriv_Lbar_e`,
  `Lorentzian.DoubleNullFrame.IsOpticalUnitLapse.covDeriv_e_e`
-/

public section

noncomputable section

open Bundle CovariantDerivative FiberBundle Filter Manifold Set TauCeti.Manifold Topology
  VectorField
open scoped ContDiff Manifold

namespace Lorentzian

section Basic

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {g : ContMDiffNondegenerateMetric (I := I) (M := M)} {U : Set M}

/-! ### 1. Double Null Frame Structure and Pointwise Basis -/

/-- A four-dimensional **double null frame** `(L, Lbar, e₀, e₁)` for a smooth nondegenerate metric
`g` on an open subset `U ⊆ M`. The null generators satisfy `g(L, L) = g(Lbar, Lbar) = 0` and
`g(L, Lbar) = -2`, and the horizontal fields `e₀, e₁` form an orthonormal pair orthogonal to `L`
and `Lbar` at every point of `U`. -/
structure DoubleNullFrame (g : ContMDiffNondegenerateMetric (I := I) (M := M)) (U : Set M) where
  /-- The domain `U` on which the frame is smooth and normalized. -/
  isOpen : IsOpen U
  /-- The manifold has dimension `4`. -/
  finrank_eq_four : Module.finrank ℝ E = 4
  /-- Outgoing null vector field `L`. -/
  L : Π x : M, TangentSpace I x
  /-- Incoming null vector field `Lbar`. -/
  Lbar : Π x : M, TangentSpace I x
  /-- Horizontal orthonormal frame fields `e₀, e₁`. -/
  e : Fin 2 → Π x : M, TangentSpace I x
  /-- Smoothness of `L` on `U`. -/
  contMDiffOn_L : ContMDiffOn I I.tangent ∞ (T% L) U
  /-- Smoothness of `Lbar` on `U`. -/
  contMDiffOn_Lbar : ContMDiffOn I I.tangent ∞ (T% Lbar) U
  /-- Smoothness of `e₀, e₁` on `U`. -/
  contMDiffOn_e : ∀ A : Fin 2, ContMDiffOn I I.tangent ∞ (T% (e A)) U
  /-- `L` is null on `U`. -/
  g_L_L : ∀ x ∈ U, g x (L x) (L x) = 0
  /-- `Lbar` is null on `U`. -/
  g_Lbar_Lbar : ∀ x ∈ U, g x (Lbar x) (Lbar x) = 0
  /-- Normalization `g(L, Lbar) = -2` on `U`. -/
  g_L_Lbar : ∀ x ∈ U, g x (L x) (Lbar x) = -2
  /-- `L` is orthogonal to `e_A` on `U`. -/
  g_L_e : ∀ x ∈ U, ∀ A : Fin 2, g x (L x) (e A x) = 0
  /-- `Lbar` is orthogonal to `e_A` on `U`. -/
  g_Lbar_e : ∀ x ∈ U, ∀ A : Fin 2, g x (Lbar x) (e A x) = 0
  /-- `e₀, e₁` are orthonormal on `U`. -/
  g_e_e : ∀ x ∈ U, ∀ A B : Fin 2, g x (e A x) (e B x) = if A = B then 1 else 0

namespace DoubleNullFrame

variable (F : DoubleNullFrame g U)

/-- Symmetry of the null normalization: `g(Lbar, L) = -2` on `U`. -/
theorem g_Lbar_L {x : M} (hx : x ∈ U) : g x (F.Lbar x) (F.L x) = -2 := by
  rw [g.apply_comm, F.g_L_Lbar x hx]

/-- Symmetry of orthogonality: `g(e_A, L) = 0` on `U`. -/
theorem g_e_L {x : M} (hx : x ∈ U) (A : Fin 2) : g x (F.e A x) (F.L x) = 0 := by
  rw [g.apply_comm, F.g_L_e x hx A]

/-- Symmetry of orthogonality: `g(e_A, Lbar) = 0` on `U`. -/
theorem g_e_Lbar {x : M} (hx : x ∈ U) (A : Fin 2) : g x (F.e A x) (F.Lbar x) = 0 := by
  rw [g.apply_comm, F.g_Lbar_e x hx A]

/-- Pointwise differentiability of `L` at `x ∈ U`. -/
theorem mdiffAt_L {x : M} (hx : x ∈ U) : MDiffAt (T% F.L) x :=
  (F.contMDiffOn_L.contMDiffAt (F.isOpen.mem_nhds hx)).mdifferentiableAt (by simp)

/-- Pointwise differentiability of `Lbar` at `x ∈ U`. -/
theorem mdiffAt_Lbar {x : M} (hx : x ∈ U) : MDiffAt (T% F.Lbar) x :=
  (F.contMDiffOn_Lbar.contMDiffAt (F.isOpen.mem_nhds hx)).mdifferentiableAt (by simp)

/-- Pointwise differentiability of `e_A` at `x ∈ U`. -/
theorem mdiffAt_e {x : M} (hx : x ∈ U) (A : Fin 2) : MDiffAt (T% (F.e A)) x :=
  ((F.contMDiffOn_e A).contMDiffAt (F.isOpen.mem_nhds hx)).mdifferentiableAt (by simp)

/-- `L` is nonzero on `U`. -/
theorem L_ne_zero {x : M} (hx : x ∈ U) : F.L x ≠ 0 := by
  intro h0
  have h := F.g_L_Lbar x hx
  rw [h0, map_zero, zero_apply] at h
  norm_num at h

/-- `Lbar` is nonzero on `U`. -/
theorem Lbar_ne_zero {x : M} (hx : x ∈ U) : F.Lbar x ≠ 0 := by
  intro h0
  have h := F.g_L_Lbar x hx
  rw [h0, map_zero] at h
  norm_num at h

/-- `e_A` is nonzero on `U`. -/
theorem e_ne_zero {x : M} (hx : x ∈ U) (A : Fin 2) : F.e A x ≠ 0 := by
  intro h0
  have h := F.g_e_e x hx A A
  simp [h0] at h

/-- `L` is lightlike on `U`. -/
theorem isLightlikeVector_L {x : M} (hx : x ∈ U) : IsLightlikeVector g x (F.L x) := by
  rw [isLightlikeVector_iff]
  exact ⟨F.g_L_L x hx, F.L_ne_zero hx⟩

/-- `Lbar` is lightlike on `U`. -/
theorem isLightlikeVector_Lbar {x : M} (hx : x ∈ U) : IsLightlikeVector g x (F.Lbar x) := by
  rw [isLightlikeVector_iff]
  exact ⟨F.g_Lbar_Lbar x hx, F.Lbar_ne_zero hx⟩

/-- `e_A` is spacelike on `U`. -/
theorem isSpacelikeVector_e {x : M} (hx : x ∈ U) (A : Fin 2) : IsSpacelikeVector g x (F.e A x) := by
  simp [isSpacelikeVector_iff, F.g_e_e x hx]

/-- The ordered 4-tuple `(L, Lbar, e₀, e₁)` at `x`. -/
def frameVec (x : M) : Fin 4 → TangentSpace I x
  | ⟨0, _⟩ => F.L x
  | ⟨1, _⟩ => F.Lbar x
  | ⟨2, _⟩ => F.e 0 x
  | ⟨3, _⟩ => F.e 1 x

/-- Unfolding lemma for `frameVec`. -/
theorem frameVec_def (x : M) :
    F.frameVec x = fun i : Fin 4 ↦
      match i with
      | ⟨0, _⟩ => F.L x
      | ⟨1, _⟩ => F.Lbar x
      | ⟨2, _⟩ => F.e 0 x
      | ⟨3, _⟩ => F.e 1 x := by rfl

@[simp] theorem frameVec_zero (x : M) : F.frameVec x 0 = F.L x := by rfl

@[simp] theorem frameVec_one (x : M) : F.frameVec x 1 = F.Lbar x := by rfl

@[simp] theorem frameVec_two (x : M) : F.frameVec x 2 = F.e 0 x := by rfl

@[simp] theorem frameVec_three (x : M) : F.frameVec x 3 = F.e 1 x := by rfl

/-- The metric-dual 4-tuple `(-(1/2) • Lbar, -(1/2) • L, e₀, e₁)` at `x`. -/
def dualFrameVec (x : M) : Fin 4 → TangentSpace I x
  | ⟨0, _⟩ => (-(1 / 2 : ℝ)) • F.Lbar x
  | ⟨1, _⟩ => (-(1 / 2 : ℝ)) • F.L x
  | ⟨2, _⟩ => F.e 0 x
  | ⟨3, _⟩ => F.e 1 x

/-- Unfolding lemma for `dualFrameVec`. -/
theorem dualFrameVec_def (x : M) :
    F.dualFrameVec x = fun i : Fin 4 ↦
      match i with
      | ⟨0, _⟩ => (-(1 / 2 : ℝ)) • F.Lbar x
      | ⟨1, _⟩ => (-(1 / 2 : ℝ)) • F.L x
      | ⟨2, _⟩ => F.e 0 x
      | ⟨3, _⟩ => F.e 1 x := by rfl

@[simp] theorem dualFrameVec_zero (x : M) : F.dualFrameVec x 0 = (-(1 / 2 : ℝ)) • F.Lbar x := by
  rfl

@[simp] theorem dualFrameVec_one (x : M) : F.dualFrameVec x 1 = (-(1 / 2 : ℝ)) • F.L x := by
  rfl

@[simp] theorem dualFrameVec_two (x : M) : F.dualFrameVec x 2 = F.e 0 x := by rfl

@[simp] theorem dualFrameVec_three (x : M) : F.dualFrameVec x 3 = F.e 1 x := by rfl

/-- Duality pairing `g(frameVec i, dualFrameVec j) = δ_{ij}` on `U`. -/
theorem g_frameVec_dualFrameVec {x : M} (hx : x ∈ U) (i j : Fin 4) :
    g x (F.frameVec x i) (F.dualFrameVec x j) = if i = j then 1 else 0 := by
  fin_cases i <;> fin_cases j <;>
    simp [F.g_L_L x hx, F.g_Lbar_Lbar x hx, F.g_L_Lbar x hx, F.g_Lbar_L hx,
      F.g_L_e x hx, F.g_Lbar_e x hx, F.g_e_L hx, F.g_e_Lbar hx, F.g_e_e x hx]

/-- Automatic linear independence of `{L, Lbar, e₀, e₁}` at `x ∈ U`, deduced from the
nondegenerate Gram pairing. -/
theorem linearIndependent_frameVec {x : M} (hx : x ∈ U) :
    LinearIndependent ℝ (F.frameVec x) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc i
  have hpair := congrArg (fun v ↦ g x v (F.dualFrameVec x i)) hc
  simp only [map_sum, map_smul, sum_apply, smul_apply, smul_eq_mul, map_zero, zero_apply] at hpair
  have hsum : ∑ j : Fin 4, c j * g x (F.frameVec x j) (F.dualFrameVec x i) = c i := by
    simp_rw [F.g_frameVec_dualFrameVec hx, mul_ite, mul_one, mul_zero]
    simp
  linarith

include F in
/-- The tangent space `TangentSpace I x` has real dimension `4`. -/
theorem finrank_tangentSpace (x : M) : Module.finrank ℝ (TangentSpace I x) = 4 := by
  rw [(tangentSpaceCastModel I x).toLinearEquiv.finrank_eq, F.finrank_eq_four]

/-- The orthogonal projection `Π_x(v) = ∑ A, g(v, e_A) e_A` onto the horizontal 2-plane
`span{e₀(x), e₁(x)}`. -/
def sphereProj (x : M) (v : TangentSpace I x) : TangentSpace I x :=
  ∑ A : Fin 2, g x v (F.e A x) • F.e A x

/-- Unfolding lemma for `sphereProj`. -/
theorem sphereProj_def (x : M) (v : TangentSpace I x) :
    F.sphereProj x v = ∑ A : Fin 2, g x v (F.e A x) • F.e A x := by rfl

@[simp] theorem sphereProj_zero (x : M) : F.sphereProj x 0 = 0 := by
  simp [sphereProj_def]

theorem sphereProj_add (x : M) (u v : TangentSpace I x) :
    F.sphereProj x (u + v) = F.sphereProj x u + F.sphereProj x v := by
  simp only [sphereProj_def, map_add, add_apply, add_smul, Finset.sum_add_distrib]

theorem sphereProj_smul (x : M) (c : ℝ) (v : TangentSpace I x) :
    F.sphereProj x (c • v) = c • F.sphereProj x v := by
  simp only [sphereProj_def, map_smul, smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum]

theorem sphereProj_neg (x : M) (v : TangentSpace I x) :
    F.sphereProj x (-v) = -F.sphereProj x v := by
  simp only [sphereProj_def, map_neg, neg_apply, neg_smul, Finset.sum_neg_distrib]

theorem sphereProj_sub (x : M) (u v : TangentSpace I x) :
    F.sphereProj x (u - v) = F.sphereProj x u - F.sphereProj x v := by
  rw [sub_eq_add_neg, F.sphereProj_add, F.sphereProj_neg, ← sub_eq_add_neg]

/-- `sphereProj` annihilates `L` on `U`. -/
@[simp] theorem sphereProj_L {x : M} (hx : x ∈ U) : F.sphereProj x (F.L x) = 0 := by
  simp [sphereProj_def, F.g_L_e x hx]

/-- `sphereProj` annihilates `Lbar` on `U`. -/
@[simp] theorem sphereProj_Lbar {x : M} (hx : x ∈ U) : F.sphereProj x (F.Lbar x) = 0 := by
  simp [sphereProj_def, F.g_Lbar_e x hx]

/-- `sphereProj` fixes each horizontal frame vector `e_A` on `U`. -/
@[simp] theorem sphereProj_e {x : M} (hx : x ∈ U) (A : Fin 2) :
    F.sphereProj x (F.e A x) = F.e A x := by
  simp [sphereProj_def, F.g_e_e x hx]

/-- `sphereProj` is idempotent on `U`. -/
@[simp] theorem sphereProj_sphereProj {x : M} (hx : x ∈ U) (v : TangentSpace I x) :
    F.sphereProj x (F.sphereProj x v) = F.sphereProj x v := by
  simp only [sphereProj_def, map_sum, map_smul, sum_apply, smul_apply, smul_eq_mul,
    F.g_e_e x hx, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-- Metric pairing against `sphereProj`: `g(Π u, v) = ∑ A, g(u, e_A) g(v, e_A)`. -/
theorem g_sphereProj_eq_sum (x : M) (u v : TangentSpace I x) :
    g x (F.sphereProj x u) v = ∑ A : Fin 2, g x u (F.e A x) * g x v (F.e A x) := by
  simp only [sphereProj_def, map_sum, map_smul, sum_apply, smul_apply, smul_eq_mul,
    g.apply_comm x (F.e _ x) v]

/-- `sphereProj` is symmetric with respect to `g`. -/
theorem g_sphereProj_left (x : M) (u v : TangentSpace I x) :
    g x (F.sphereProj x u) v = g x u (F.sphereProj x v) := by
  rw [F.g_sphereProj_eq_sum, g.apply_comm, F.g_sphereProj_eq_sum]
  exact Finset.sum_congr rfl fun A _ ↦ mul_comm _ _

/-- `Π v` is orthogonal to `L` on `U`. -/
@[simp] theorem g_sphereProj_L {x : M} (hx : x ∈ U) (v : TangentSpace I x) :
    g x (F.sphereProj x v) (F.L x) = 0 := by
  rw [F.g_sphereProj_left, F.sphereProj_L hx, map_zero]

/-- `Π v` is orthogonal to `Lbar` on `U`. -/
@[simp] theorem g_sphereProj_Lbar {x : M} (hx : x ∈ U) (v : TangentSpace I x) :
    g x (F.sphereProj x v) (F.Lbar x) = 0 := by
  rw [F.g_sphereProj_left, F.sphereProj_Lbar hx, map_zero]

/-- Pairing `Π v` with `e_A` recovers `g(v, e_A)` on `U`. -/
@[simp] theorem g_sphereProj_e {x : M} (hx : x ∈ U) (v : TangentSpace I x) (A : Fin 2) :
    g x (F.sphereProj x v) (F.e A x) = g x v (F.e A x) := by
  rw [F.g_sphereProj_left, F.sphereProj_e hx A]

end DoubleNullFrame

end Basic

/-! ### 2. 2D Area Form and Hodge Operators -/

/-- The standard oriented 2D area form `ε_{AB}` on `Fin 2` (`ε₀₁ = 1`, `ε₁₀ = -1`,
`ε₀₀ = ε₁₁ = 0`). -/
def areaForm2 (A B : Fin 2) : ℝ :=
  if A = 0 ∧ B = 1 then 1 else if A = 1 ∧ B = 0 then -1 else 0

/-- Unfolding lemma for `areaForm2`. -/
theorem areaForm2_def (A B : Fin 2) :
    areaForm2 A B = if A = 0 ∧ B = 1 then 1 else if A = 1 ∧ B = 0 then -1 else 0 := by rfl

theorem areaForm2_zero_zero : areaForm2 0 0 = 0 := by simp [areaForm2_def]

@[simp] theorem areaForm2_zero_one : areaForm2 0 1 = 1 := by simp [areaForm2_def]

@[simp] theorem areaForm2_one_zero : areaForm2 1 0 = -1 := by simp [areaForm2_def]

theorem areaForm2_one_one : areaForm2 1 1 = 0 := by simp [areaForm2_def]

/-- Antisymmetry of `areaForm2`: `ε_{BA} = -ε_{AB}`. -/
theorem areaForm2_antisymm (A B : Fin 2) : areaForm2 B A = -areaForm2 A B := by
  fin_cases A <;> fin_cases B <;> simp [areaForm2_def]

/-- Diagonal vanishing of `areaForm2`: `ε_{AA} = 0`. -/
@[simp] theorem areaForm2_self (A : Fin 2) : areaForm2 A A = 0 := by
  fin_cases A <;> simp [areaForm2_def]

/-- The 2D Hodge dual `(⋆θ)_A = ∑ B, ε_{AB} θ_B` of a 1-form `θ : Fin 2 → ℝ`. -/
def hodgeDualOneForm (θ : Fin 2 → ℝ) (A : Fin 2) : ℝ :=
  ∑ B : Fin 2, areaForm2 A B * θ B

/-- Unfolding lemma for `hodgeDualOneForm`. -/
theorem hodgeDualOneForm_def (θ : Fin 2 → ℝ) :
    hodgeDualOneForm θ = fun A ↦ ∑ B : Fin 2, areaForm2 A B * θ B := by rfl

@[simp] theorem hodgeDualOneForm_zero (θ : Fin 2 → ℝ) : hodgeDualOneForm θ 0 = θ 1 := by
  simp [hodgeDualOneForm, Fin.sum_univ_two]

@[simp] theorem hodgeDualOneForm_one (θ : Fin 2 → ℝ) : hodgeDualOneForm θ 1 = -θ 0 := by
  simp [hodgeDualOneForm, Fin.sum_univ_two]

/-- On 1-forms in dimension 2, the Hodge star satisfies `⋆(⋆θ) = -θ`. -/
@[simp] theorem hodgeDualOneForm_hodgeDualOneForm (θ : Fin 2 → ℝ) :
    hodgeDualOneForm (hodgeDualOneForm θ) = -θ := by
  funext A
  fin_cases A <;> simp

/-- The 2D Hodge dual `⋆F₂ = (1/2) ∑ A, ∑ B, ε_{AB} F₂(A, B)` of a 2-tensor `F₂`. -/
def hodgeDualTwoForm (F₂ : Fin 2 → Fin 2 → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∑ A : Fin 2, ∑ B : Fin 2, areaForm2 A B * F₂ A B

/-- Unfolding lemma for `hodgeDualTwoForm`. -/
theorem hodgeDualTwoForm_def (F₂ : Fin 2 → Fin 2 → ℝ) :
    hodgeDualTwoForm F₂ = (1 / 2 : ℝ) * ∑ A : Fin 2, ∑ B : Fin 2, areaForm2 A B * F₂ A B := by
  rfl

/-- Explicit component formula `⋆F₂ = (1/2)(F₂(0, 1) - F₂(1, 0))`. -/
theorem hodgeDualTwoForm_eq (F₂ : Fin 2 → Fin 2 → ℝ) :
    hodgeDualTwoForm F₂ = (1 / 2 : ℝ) * (F₂ 0 1 - F₂ 1 0) := by
  simp only [hodgeDualTwoForm_def, Fin.sum_univ_two, areaForm2_zero_zero, areaForm2_zero_one,
    areaForm2_one_zero, areaForm2_one_one]
  ring

/-- The 2D wedge product `θ ∧ ζ = ∑ A, ∑ B, ε_{AB} θ_A ζ_B` of two 1-forms. -/
def wedgeOneForm (θ ζ : Fin 2 → ℝ) : ℝ :=
  ∑ A : Fin 2, ∑ B : Fin 2, areaForm2 A B * θ A * ζ B

/-- Unfolding lemma for `wedgeOneForm`. -/
theorem wedgeOneForm_def (θ ζ : Fin 2 → ℝ) :
    wedgeOneForm θ ζ = ∑ A : Fin 2, ∑ B : Fin 2, areaForm2 A B * θ A * ζ B := by rfl

/-- Explicit component formula `θ ∧ ζ = θ₀ ζ₁ - θ₁ ζ₀`. -/
theorem wedgeOneForm_eq (θ ζ : Fin 2 → ℝ) :
    wedgeOneForm θ ζ = θ 0 * ζ 1 - θ 1 * ζ 0 := by
  simp only [wedgeOneForm_def, Fin.sum_univ_two, areaForm2_zero_zero, areaForm2_zero_one,
    areaForm2_one_zero, areaForm2_one_one]
  ring

/-- Antisymmetry of the 2D wedge product: `θ ∧ ζ = -(ζ ∧ θ)`. -/
theorem wedgeOneForm_antisymm (θ ζ : Fin 2 → ℝ) : wedgeOneForm θ ζ = -wedgeOneForm ζ θ := by
  rw [wedgeOneForm_eq, wedgeOneForm_eq]
  ring

/-- Self-wedge of a 1-form vanishes: `θ ∧ θ = 0`. -/
@[simp] theorem wedgeOneForm_self (θ : Fin 2 → ℝ) : wedgeOneForm θ θ = 0 := by
  rw [wedgeOneForm_eq]
  ring

/-! ### 3. Basis, Decompositions, Horizontal Operators, and Ricci Coefficients -/

section FiniteDim

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {g : ContMDiffNondegenerateMetric (I := I) (M := M)} {U : Set M}

namespace DoubleNullFrame

variable (F : DoubleNullFrame g U)

/-- The basis `(L, Lbar, e₀, e₁)` of `TangentSpace I x` at `x ∈ U`. -/
def basisAt {x : M} (hx : x ∈ U) : Module.Basis (Fin 4) ℝ (TangentSpace I x) :=
  basisOfLinearIndependentOfCardEqFinrank (F.linearIndependent_frameVec hx)
    (by rw [Fintype.card_fin, F.finrank_tangentSpace x])

omit [FiniteDimensional ℝ E] in
@[simp] theorem basisAt_apply {x : M} (hx : x ∈ U) (i : Fin 4) :
    F.basisAt hx i = F.frameVec x i := by
  simp [basisAt]

omit [FiniteDimensional ℝ E] in
/-- **Null frame decomposition**: at `x ∈ U`, every tangent vector `v` expands uniquely as
`v = ∑ A, g(v, e_A) e_A - (1/2) g(v, Lbar) L - (1/2) g(v, L) Lbar`. -/
theorem eq_nullFrame_decomp {x : M} (hx : x ∈ U) (v : TangentSpace I x) :
    v = (∑ A : Fin 2, g x v (F.e A x) • F.e A x) -
      ((1 / 2 : ℝ) * g x v (F.Lbar x)) • F.L x -
      ((1 / 2 : ℝ) * g x v (F.L x)) • F.Lbar x := by
  have hrepr : ∀ i : Fin 4, (F.basisAt hx).repr v i = g x v (F.dualFrameVec x i) := by
    intro i
    conv_rhs => rw [← (F.basisAt hx).sum_repr v]
    simp only [map_sum, map_smul, sum_apply, smul_apply, smul_eq_mul, basisAt_apply,
      F.g_frameVec_dualFrameVec hx, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true]
  conv_lhs => rw [← (F.basisAt hx).sum_repr v]
  simp_rw [hrepr, basisAt_apply, Fin.sum_univ_four, Fin.sum_univ_two, frameVec_zero, frameVec_one,
    frameVec_two, frameVec_three, dualFrameVec_zero, dualFrameVec_one, dualFrameVec_two,
    dualFrameVec_three, map_smul, smul_eq_mul]
  module

omit [FiniteDimensional ℝ E] in
/-- Decomposition of `v` into horizontal projection plus null components on `U`. -/
theorem eq_sphereProj_sub {x : M} (hx : x ∈ U) (v : TangentSpace I x) :
    v = F.sphereProj x v - ((1 / 2 : ℝ) * g x v (F.Lbar x)) • F.L x -
      ((1 / 2 : ℝ) * g x v (F.L x)) • F.Lbar x :=
  F.eq_nullFrame_decomp hx v

omit [FiniteDimensional ℝ E] in
/-- **Null frame metric expansion**: at `x ∈ U`,
`g(u, v) = -(1/2)(g(L, u) g(Lbar, v) + g(Lbar, u) g(L, v)) + ∑ A, g(e_A, u) g(e_A, v)`. -/
theorem metric_eq_nullFrame {x : M} (hx : x ∈ U) (u v : TangentSpace I x) :
    g x u v = -(1 / 2 : ℝ) * (g x (F.L x) u * g x (F.Lbar x) v +
        g x (F.Lbar x) u * g x (F.L x) v) +
      ∑ A : Fin 2, g x (F.e A x) u * g x (F.e A x) v := by
  conv_lhs => rw [F.eq_nullFrame_decomp hx v]
  simp only [map_sub, map_sum, map_smul, smul_eq_mul]
  rw [Fin.sum_univ_two, Fin.sum_univ_two]
  simp only [g.apply_comm x u (F.L x), g.apply_comm x u (F.Lbar x),
    g.apply_comm x u (F.e 0 x), g.apply_comm x u (F.e 1 x),
    g.apply_comm x v (F.L x), g.apply_comm x v (F.Lbar x),
    g.apply_comm x v (F.e 0 x), g.apply_comm x v (F.e 1 x)]
  ring

/-- **Null frame metric trace formula**: for any bilinear form `B` on `T_x M` (`x ∈ U`),
`tr_g(B) = -(1/2)(B(L, Lbar) + B(Lbar, L)) + ∑ A, B(e_A, e_A)`. -/
theorem metricTrace_eq_nullFrame {x : M} (hx : x ∈ U)
    (B : LinearMap.BilinForm ℝ (TangentSpace I x)) :
    (g x).toBilinForm.metricTrace (g.nondegenerate x) B =
      -(1 / 2 : ℝ) * (B (F.L x) (F.Lbar x) + B (F.Lbar x) (F.L x)) +
        ∑ A : Fin 2, B (F.e A x) (F.e A x) := by
  have htr := LinearMap.BilinForm.metricTrace_eq_sum_of_dual (g.symm x) (g.nondegenerate x)
    B (F.basisAt hx) (F.dualFrameVec x) (fun i j ↦ by
      simpa only [basisAt_apply, ContinuousLinearMap.toBilinForm_apply] using
        F.g_frameVec_dualFrameVec hx i j)
  rw [htr, Fin.sum_univ_four, Fin.sum_univ_two]
  simp only [basisAt_apply, frameVec_zero, frameVec_one, frameVec_two, frameVec_three,
    dualFrameVec_zero, dualFrameVec_one, dualFrameVec_two, dualFrameVec_three, map_smul,
    smul_eq_mul]
  ring

/-- **Null frame gradient norm identity**: for any scalar function `φ : M → ℝ` and `x ∈ U`,
`g(grad_g φ, grad_g φ) = -(dφ(L) dφ(Lbar)) + ∑ A, (dφ(e_A))²`. -/
theorem lorentzGrad_norm_eq_nullFrame {x : M} (hx : x ∈ U) (φ : M → ℝ) :
    g x (lorentzGrad g φ x) (lorentzGrad g φ x) =
      -(mvfderiv I φ x (F.L x) * mvfderiv I φ x (F.Lbar x)) +
        ∑ A : Fin 2, (mvfderiv I φ x (F.e A x)) ^ 2 := by
  rw [F.metric_eq_nullFrame hx]
  simp only [apply_apply_lorentzGrad, sq]
  ring

/-- The horizontally projected covariant derivative `∇̸_X Y = Π(∇_X Y)`. -/
def sphereCovDeriv (X Y : Π x : M, TangentSpace I x) (x : M) : TangentSpace I x :=
  F.sphereProj x (g.leviCivitaConnection Y x (X x))

/-- Unfolding lemma for `sphereCovDeriv`. -/
theorem sphereCovDeriv_def (X Y : Π x : M, TangentSpace I x) (x : M) :
    F.sphereCovDeriv X Y x = F.sphereProj x (g.leviCivitaConnection Y x (X x)) := by rfl

/-- The horizontal covariant derivative `(∇̸_{e_A} θ)(e_B)` of a horizontal 1-form represented by
its frame components `θ : Fin 2 → M → ℝ`. -/
def sphereCovDerivOneForm (θ : Fin 2 → M → ℝ) (A B : Fin 2) (x : M) : ℝ :=
  mvfderiv I (θ B) x (F.e A x) -
    ∑ C : Fin 2, θ C x * g x (g.leviCivitaConnection (F.e B) x (F.e A x)) (F.e C x)

/-- Unfolding lemma for `sphereCovDerivOneForm`. -/
theorem sphereCovDerivOneForm_def (θ : Fin 2 → M → ℝ) (A B : Fin 2) (x : M) :
    F.sphereCovDerivOneForm θ A B x = mvfderiv I (θ B) x (F.e A x) -
      ∑ C : Fin 2, θ C x * g x (g.leviCivitaConnection (F.e B) x (F.e A x)) (F.e C x) := by rfl

/-- Horizontal divergence `div̸ θ = ∑ A, (∇̸_{e_A} θ)(e_A)`. -/
def sphereDiv (θ : Fin 2 → M → ℝ) (x : M) : ℝ :=
  ∑ A : Fin 2, F.sphereCovDerivOneForm θ A A x

/-- Unfolding lemma for `sphereDiv`. -/
theorem sphereDiv_def (θ : Fin 2 → M → ℝ) (x : M) :
    F.sphereDiv θ x = ∑ A : Fin 2, F.sphereCovDerivOneForm θ A A x := by rfl

/-- Horizontal curl `curl̸ θ = ∑ A, ∑ B, ε_{AB} (∇̸_{e_A} θ)(e_B)`. -/
def sphereCurl (θ : Fin 2 → M → ℝ) (x : M) : ℝ :=
  ∑ A : Fin 2, ∑ B : Fin 2, areaForm2 A B * F.sphereCovDerivOneForm θ A B x

/-- Unfolding lemma for `sphereCurl`. -/
theorem sphereCurl_def (θ : Fin 2 → M → ℝ) (x : M) :
    F.sphereCurl θ x = ∑ A : Fin 2, ∑ B : Fin 2, areaForm2 A B * F.sphereCovDerivOneForm θ A B x :=
  by rfl

/-- Horizontal Laplacian `Δ̸ f = ∑ A, (e_A(e_A(f)) - ∑ C, e_C(f) g(∇_{e_A} e_A, e_C))`. -/
def sphereLaplacian (f : M → ℝ) (x : M) : ℝ :=
  ∑ A : Fin 2, (mvfderiv I (fun y ↦ mvfderiv I f y (F.e A y)) x (F.e A x) -
    ∑ C : Fin 2, mvfderiv I f x (F.e C x) *
      g x (g.leviCivitaConnection (F.e A) x (F.e A x)) (F.e C x))

/-- Unfolding lemma for `sphereLaplacian`. -/
theorem sphereLaplacian_def (f : M → ℝ) (x : M) :
    F.sphereLaplacian f x =
      ∑ A : Fin 2, (mvfderiv I (fun y ↦ mvfderiv I f y (F.e A y)) x (F.e A x) -
        ∑ C : Fin 2, mvfderiv I f x (F.e C x) *
          g x (g.leviCivitaConnection (F.e A) x (F.e A x)) (F.e C x)) := by rfl

/-- The horizontal Laplacian equals the horizontal divergence of the horizontal differential of
`f`. -/
theorem sphereLaplacian_eq_sphereDiv (f : M → ℝ) (x : M) :
    F.sphereLaplacian f x = F.sphereDiv (fun A y ↦ mvfderiv I f y (F.e A y)) x := by rfl

/-! ### 4. Null Connection Coefficients (Christodoulou--Klainerman Ricci Coefficients) -/

/-- Outgoing null second fundamental form `χ_{AB} = g(∇_{e_A} L, e_B)`. -/
def chi (A B : Fin 2) (x : M) : ℝ :=
  g x (g.leviCivitaConnection F.L x (F.e A x)) (F.e B x)

/-- Unfolding lemma for `chi`. -/
theorem chi_def (A B : Fin 2) (x : M) :
    F.chi A B x = g x (g.leviCivitaConnection F.L x (F.e A x)) (F.e B x) := by rfl

/-- Incoming null second fundamental form `χ̄_{AB} = g(∇_{e_A} Lbar, e_B)`. -/
def chiBar (A B : Fin 2) (x : M) : ℝ :=
  g x (g.leviCivitaConnection F.Lbar x (F.e A x)) (F.e B x)

/-- Unfolding lemma for `chiBar`. -/
theorem chiBar_def (A B : Fin 2) (x : M) :
    F.chiBar A B x = g x (g.leviCivitaConnection F.Lbar x (F.e A x)) (F.e B x) := by rfl

/-- Torsion 1-form `η_A = (1/2) g(∇_{Lbar} L, e_A)`. -/
def eta (A : Fin 2) (x : M) : ℝ :=
  (1 / 2 : ℝ) * g x (g.leviCivitaConnection F.L x (F.Lbar x)) (F.e A x)

/-- Unfolding lemma for `eta`. -/
theorem eta_def (A : Fin 2) (x : M) :
    F.eta A x = (1 / 2 : ℝ) * g x (g.leviCivitaConnection F.L x (F.Lbar x)) (F.e A x) := by rfl

/-- Conjugate torsion 1-form `η̄_A = (1/2) g(∇_L Lbar, e_A)`. -/
def etaBar (A : Fin 2) (x : M) : ℝ :=
  (1 / 2 : ℝ) * g x (g.leviCivitaConnection F.Lbar x (F.L x)) (F.e A x)

/-- Unfolding lemma for `etaBar`. -/
theorem etaBar_def (A : Fin 2) (x : M) :
    F.etaBar A x = (1 / 2 : ℝ) * g x (g.leviCivitaConnection F.Lbar x (F.L x)) (F.e A x) := by rfl

/-- Outgoing non-geodesicity 1-form `ξ_A = (1/2) g(∇_L L, e_A)`. -/
def xi (A : Fin 2) (x : M) : ℝ :=
  (1 / 2 : ℝ) * g x (g.leviCivitaConnection F.L x (F.L x)) (F.e A x)

/-- Unfolding lemma for `xi`. -/
theorem xi_def (A : Fin 2) (x : M) :
    F.xi A x = (1 / 2 : ℝ) * g x (g.leviCivitaConnection F.L x (F.L x)) (F.e A x) := by rfl

/-- Incoming non-geodesicity 1-form `ξ̄_A = (1/2) g(∇_{Lbar} Lbar, e_A)`. -/
def xiBar (A : Fin 2) (x : M) : ℝ :=
  (1 / 2 : ℝ) * g x (g.leviCivitaConnection F.Lbar x (F.Lbar x)) (F.e A x)

/-- Unfolding lemma for `xiBar`. -/
theorem xiBar_def (A : Fin 2) (x : M) :
    F.xiBar A x = (1 / 2 : ℝ) * g x (g.leviCivitaConnection F.Lbar x (F.Lbar x)) (F.e A x) := by
  rfl

/-- Outgoing inaffinity scalar `ω = (1/4) g(∇_L L, Lbar)`. -/
def omega (x : M) : ℝ :=
  (1 / 4 : ℝ) * g x (g.leviCivitaConnection F.L x (F.L x)) (F.Lbar x)

/-- Unfolding lemma for `omega`. -/
theorem omega_def (x : M) :
    F.omega x = (1 / 4 : ℝ) * g x (g.leviCivitaConnection F.L x (F.L x)) (F.Lbar x) := by rfl

/-- Incoming inaffinity scalar `ω̄ = (1/4) g(∇_{Lbar} Lbar, L)`. -/
def omegaBar (x : M) : ℝ :=
  (1 / 4 : ℝ) * g x (g.leviCivitaConnection F.Lbar x (F.Lbar x)) (F.L x)

/-- Unfolding lemma for `omegaBar`. -/
theorem omegaBar_def (x : M) :
    F.omegaBar x = (1 / 4 : ℝ) * g x (g.leviCivitaConnection F.Lbar x (F.Lbar x)) (F.L x) := by rfl

/-- Frame torsion 1-form `ζ_A = (1/2) g(∇_{e_A} L, Lbar)`. -/
def zeta (A : Fin 2) (x : M) : ℝ :=
  (1 / 2 : ℝ) * g x (g.leviCivitaConnection F.L x (F.e A x)) (F.Lbar x)

/-- Unfolding lemma for `zeta`. -/
theorem zeta_def (A : Fin 2) (x : M) :
    F.zeta A x = (1 / 2 : ℝ) * g x (g.leviCivitaConnection F.L x (F.e A x)) (F.Lbar x) := by rfl

/-- Outgoing null expansion `tr χ = ∑ A, χ_{AA}`. -/
def trChi (x : M) : ℝ := ∑ A : Fin 2, F.chi A A x

/-- Unfolding lemma for `trChi`. -/
theorem trChi_def (x : M) : F.trChi x = ∑ A : Fin 2, F.chi A A x := by rfl

/-- Incoming null expansion `tr χ̄ = ∑ A, χ̄_{AA}`. -/
def trChiBar (x : M) : ℝ := ∑ A : Fin 2, F.chiBar A A x

/-- Unfolding lemma for `trChiBar`. -/
theorem trChiBar_def (x : M) : F.trChiBar x = ∑ A : Fin 2, F.chiBar A A x := by rfl

/-- Outgoing shear (trace-free part of `χ`): `χ̂_{AB} = χ_{AB} - (1/2) (tr χ) δ_{AB}`. -/
def chiHat (A B : Fin 2) (x : M) : ℝ :=
  F.chi A B x - (1 / 2 : ℝ) * F.trChi x * (if A = B then 1 else 0)

/-- Unfolding lemma for `chiHat`. -/
theorem chiHat_def (A B : Fin 2) (x : M) :
    F.chiHat A B x = F.chi A B x - (1 / 2 : ℝ) * F.trChi x * (if A = B then 1 else 0) := by rfl

/-- Incoming shear (trace-free part of `χ̄`): `χ̄̂_{AB} = χ̄_{AB} - (1/2) (tr χ̄) δ_{AB}`. -/
def chiBarHat (A B : Fin 2) (x : M) : ℝ :=
  F.chiBar A B x - (1 / 2 : ℝ) * F.trChiBar x * (if A = B then 1 else 0)

/-- Unfolding lemma for `chiBarHat`. -/
theorem chiBarHat_def (A B : Fin 2) (x : M) :
    F.chiBarHat A B x = F.chiBar A B x - (1 / 2 : ℝ) * F.trChiBar x * (if A = B then 1 else 0) :=
  by rfl

/-- Trace-shear decomposition of `χ`. -/
theorem chi_eq_chiHat_add (A B : Fin 2) (x : M) :
    F.chi A B x = F.chiHat A B x + (1 / 2 : ℝ) * F.trChi x * (if A = B then 1 else 0) := by
  rw [chiHat_def]; ring

/-- The outgoing shear `χ̂` is trace-free. -/
theorem sum_chiHat_diag (x : M) : ∑ A : Fin 2, F.chiHat A A x = 0 := by
  simp only [chiHat_def, trChi_def, Fin.sum_univ_two, ite_true]
  ring

/-- Trace-shear decomposition of `χ̄`. -/
theorem chiBar_eq_chiBarHat_add (A B : Fin 2) (x : M) :
    F.chiBar A B x = F.chiBarHat A B x + (1 / 2 : ℝ) * F.trChiBar x * (if A = B then 1 else 0) := by
  rw [chiBarHat_def]; ring

/-- The incoming shear `χ̄̂` is trace-free. -/
theorem sum_chiBarHat_diag (x : M) : ∑ A : Fin 2, F.chiBarHat A A x = 0 := by
  simp only [chiBarHat_def, trChiBar_def, Fin.sum_univ_two, ite_true]
  ring

/-! ### 5. Optical Unit-Lapse Gauge, Covariant Derivative Expansions, and Deformation Tensors -/

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
private theorem mvfderiv_eq_zero_of_const_on_open {f : M → ℝ} {c : ℝ} {x : M}
    (hU : IsOpen U) (hx : x ∈ U) (hf : ∀ y ∈ U, f y = c) (v : TangentSpace I x) :
    mvfderiv I f x v = 0 := by
  have heq : f =ᶠ[𝓝 x] fun _ ↦ c := eventually_of_mem (hU.mem_nhds hx) hf
  rw [heq.mvfderiv_eq, mvfderiv_const, zero_apply]

private theorem g_covDeriv_add_eq_zero_of_const {V W : Π y : M, TangentSpace I y} {c : ℝ}
    {x : M} (hU : IsOpen U) (hx : x ∈ U) (hV : MDiffAt (T% V) x) (hW : MDiffAt (T% W) x)
    (hconst : ∀ y ∈ U, g y (V y) (W y) = c) (v : TangentSpace I x) :
    g x (g.leviCivitaConnection V x v) (W x) + g x (V x) (g.leviCivitaConnection W x v) = 0 := by
  have hm := g.isLeviCivitaConnection_leviCivitaConnection.isMetricCompatible.mvfderiv_eq hV hW v
  have h0 := mvfderiv_eq_zero_of_const_on_open hU hx hconst v
  linarith

private theorem g_covDeriv_self_eq_zero_of_const {V : Π y : M, TangentSpace I y} {c : ℝ}
    {x : M} (hU : IsOpen U) (hx : x ∈ U) (hV : MDiffAt (T% V) x)
    (hconst : ∀ y ∈ U, g y (V y) (V y) = c) (v : TangentSpace I x) :
    g x (g.leviCivitaConnection V x v) (V x) = 0 := by
  have h := g_covDeriv_add_eq_zero_of_const hU hx hV hV hconst v
  rw [g.apply_comm x (V x)] at h
  linarith

/-- A double null frame `F` satisfies the **optical unit-lapse gauge** (`IsOpticalUnitLapse`) on
`U` if `L` and `Lbar` are affinely parameterized null geodesics (`∇_L L = 0`, `∇_{Lbar} Lbar = 0`)
and their metric-dual 1-forms are closed (`d(L♭) = 0`, `d(Lbar♭) = 0`, expressed equivalently by
symmetry of `g(∇_u L, v)` and `g(∇_u Lbar, v)`). This holds whenever `L = -2 ∇u` and
`Lbar = -2 ∇v` for smooth optical functions `u, v` with unit lapse `Ω = 1`. -/
structure IsOpticalUnitLapse : Prop where
  /-- `L` is affinely geodesic on `U`. -/
  geodesic_L : ∀ x ∈ U, g.leviCivitaConnection F.L x (F.L x) = 0
  /-- `Lbar` is affinely geodesic on `U`. -/
  geodesic_Lbar : ∀ x ∈ U, g.leviCivitaConnection F.Lbar x (F.Lbar x) = 0
  /-- Closedness `d(L♭) = 0` on `U`: `g(∇_u L, v) = g(∇_v L, u)`. -/
  closed_L : ∀ x ∈ U, ∀ u v : TangentSpace I x,
    g x (g.leviCivitaConnection F.L x u) v = g x (g.leviCivitaConnection F.L x v) u
  /-- Closedness `d(Lbar♭) = 0` on `U`: `g(∇_u Lbar, v) = g(∇_v Lbar, u)`. -/
  closed_Lbar : ∀ x ∈ U, ∀ u v : TangentSpace I x,
    g x (g.leviCivitaConnection F.Lbar x u) v = g x (g.leviCivitaConnection F.Lbar x v) u

/-- Closedness of `L♭` and `Lbar♭` on `U` automatically implies `∇_L L = 0` and
`∇_{Lbar} Lbar = 0`, hence `IsOpticalUnitLapse`. -/
theorem isOpticalUnitLapse_of_closed
    (hL : ∀ x ∈ U, ∀ u v : TangentSpace I x,
      g x (g.leviCivitaConnection F.L x u) v = g x (g.leviCivitaConnection F.L x v) u)
    (hLbar : ∀ x ∈ U, ∀ u v : TangentSpace I x,
      g x (g.leviCivitaConnection F.Lbar x u) v = g x (g.leviCivitaConnection F.Lbar x v) u) :
    F.IsOpticalUnitLapse where
  geodesic_L x hx := (g.nondegenerate x).1 _ fun v ↦ by
    rw [ContinuousLinearMap.toBilinForm_apply, hL x hx (F.L x) v]
    exact g_covDeriv_self_eq_zero_of_const F.isOpen hx (F.mdiffAt_L hx) F.g_L_L v
  geodesic_Lbar x hx := (g.nondegenerate x).1 _ fun v ↦ by
    rw [ContinuousLinearMap.toBilinForm_apply, hLbar x hx (F.Lbar x) v]
    exact g_covDeriv_self_eq_zero_of_const F.isOpen hx (F.mdiffAt_Lbar hx) F.g_Lbar_Lbar v
  closed_L := hL
  closed_Lbar := hLbar

/-- Characterization of closedness `g(∇_u V, v) = g(∇_v V, u)` as vanishing of the exterior
derivative `X(g(V, Y)) - Y(g(V, X)) - g(V, [X, Y]) = 0`. -/
theorem closed_iff_exteriorDeriv_eq_zero {V : Π y : M, TangentSpace I y} {x : M}
    (hV : MDiffAt (T% V) x) :
    (∀ u v : TangentSpace I x,
      g x (g.leviCivitaConnection V x u) v = g x (g.leviCivitaConnection V x v) u) ↔
    (∀ X Y : Π y : M, TangentSpace I y, MDiffAt (T% X) x → MDiffAt (T% Y) x →
      mvfderiv I (fun y ↦ g y (V y) (Y y)) x (X x) -
        mvfderiv I (fun y ↦ g y (V y) (X y)) x (Y x) -
        g x (V x) (mlieBracket I X Y x) = 0) := by
  have hmc := g.isLeviCivitaConnection_leviCivitaConnection.isMetricCompatible
  have htor : ∀ {X Y : Π y : M, TangentSpace I y}, MDiffAt (T% X) x → MDiffAt (T% Y) x →
      g.leviCivitaConnection Y x (X x) - g.leviCivitaConnection X x (Y x) =
        mlieBracket I X Y x := fun {X Y} hX hY ↦
    (torsion_eq_zero_iff g.leviCivitaConnection).1
      g.isLeviCivitaConnection_leviCivitaConnection.torsion hX hY
  have hcalc : ∀ X Y : Π y : M, TangentSpace I y, MDiffAt (T% X) x → MDiffAt (T% Y) x →
      mvfderiv I (fun y ↦ g y (V y) (Y y)) x (X x) -
        mvfderiv I (fun y ↦ g y (V y) (X y)) x (Y x) -
        g x (V x) (mlieBracket I X Y x) =
      g x (g.leviCivitaConnection V x (X x)) (Y x) -
        g x (g.leviCivitaConnection V x (Y x)) (X x) := by
    intro X Y hX hY
    rw [hmc.mvfderiv_eq hV hY (X x), hmc.mvfderiv_eq hV hX (Y x), ← htor hX hY, map_sub]
    ring
  refine ⟨fun h X Y hX hY ↦ ?_, fun h u v ↦ ?_⟩
  · rw [hcalc X Y hX hY, h (X x) (Y x), sub_self]
  · let X := extend E u
    let Y := extend E v
    have hX : MDiffAt (T% X) x := mdifferentiableAt_extend I E u
    have hY : MDiffAt (T% Y) x := mdifferentiableAt_extend I E v
    have h0 := h X Y hX hY
    rw [hcalc X Y hX hY] at h0
    simp only [X, Y, extend_apply_self] at h0
    linarith

/-- Any double null frame whose null generators agree on `U` with constant scalar multiples of
metric gradients of smooth optical functions (in particular `L = -2 ∇u`, `Lbar = -2 ∇v`)
automatically satisfies `IsOpticalUnitLapse`. -/
theorem isOpticalUnitLapse_of_lorentzGrad {u v : M → ℝ} {c₁ c₂ : ℝ}
    (hu : ContMDiff I 𝓘(ℝ) ∞ u) (hv : ContMDiff I 𝓘(ℝ) ∞ v)
    (hL : ∀ x ∈ U, F.L x = c₁ • lorentzGrad g u x)
    (hLbar : ∀ x ∈ U, F.Lbar x = c₂ • lorentzGrad g v x) :
    F.IsOpticalUnitLapse := by
  have hclosed : ∀ (V : Π y : M, TangentSpace I y) (f : M → ℝ) (c : ℝ),
      ContMDiff I 𝓘(ℝ) ∞ f → (∀ y ∈ U, V y = c • lorentzGrad g f y) →
      ∀ x ∈ U, ∀ a b : TangentSpace I x,
        g x (g.leviCivitaConnection V x a) b = g x (g.leviCivitaConnection V x b) a := by
    intro V f c hf hVf x hx a b
    have hev : ∀ᶠ y in 𝓝 x, V y = ((fun _ : M ↦ c) • lorentzGrad g f) y :=
      eventually_of_mem (F.isOpen.mem_nhds hx) hVf
    have hgrad : MDiffAt (T% (lorentzGrad g f)) x :=
      (contMDiff_lorentzGrad g hf).mdifferentiableAt (by simp)
    have hsc : MDiffAt (T% ((fun _ : M ↦ c) • lorentzGrad g f)) x :=
      mdifferentiableAt_const.smul_section hgrad
    have hVd : MDiffAt (T% V) x :=
      hsc.congr_of_eventuallyEq (hev.mono fun z hz ↦ by simp [hz])
    have hVcov : g.leviCivitaConnection V x = c • g.leviCivitaConnection (lorentzGrad g f) x := by
      rw [g.leviCivitaConnection.isCovariantDerivativeOn.congr_of_eventuallyEq hVd hsc
        Filter.univ_mem hev]
      have hsmul := g.leviCivitaConnection.isCovariantDerivativeOn.leibniz
        (g := fun _ : M ↦ c) (σ := lorentzGrad g f) (x := x) hgrad mdifferentiableAt_const
      simpa only [mvfderiv_const, ContinuousLinearMap.zero_smulRight, add_zero] using hsmul
    rw [hVcov]
    simp only [smul_apply, map_smul, smul_eq_mul]
    rw [g.apply_leviCivitaConnection_lorentzGrad_comm hf x a b, g.apply_comm x a]
  exact F.isOpticalUnitLapse_of_closed (hclosed F.L u c₁ hu hL) (hclosed F.Lbar v c₂ hv hLbar)

namespace IsOpticalUnitLapse

variable {F}

/-- Under `IsOpticalUnitLapse`, `ξ_A = 0` on `U`. -/
theorem xi_eq_zero (hopt : F.IsOpticalUnitLapse) {x : M} (hx : x ∈ U) (A : Fin 2) :
    F.xi A x = 0 := by
  rw [xi_def, hopt.geodesic_L x hx, map_zero, zero_apply, mul_zero]

/-- Under `IsOpticalUnitLapse`, `ξ̄_A = 0` on `U`. -/
theorem xiBar_eq_zero (hopt : F.IsOpticalUnitLapse) {x : M} (hx : x ∈ U) (A : Fin 2) :
    F.xiBar A x = 0 := by
  rw [xiBar_def, hopt.geodesic_Lbar x hx, map_zero, zero_apply, mul_zero]

/-- Under `IsOpticalUnitLapse`, `ω = 0` on `U`. -/
theorem omega_eq_zero (hopt : F.IsOpticalUnitLapse) {x : M} (hx : x ∈ U) : F.omega x = 0 := by
  rw [omega_def, hopt.geodesic_L x hx, map_zero, zero_apply, mul_zero]

/-- Under `IsOpticalUnitLapse`, `ω̄ = 0` on `U`. -/
theorem omegaBar_eq_zero (hopt : F.IsOpticalUnitLapse) {x : M} (hx : x ∈ U) :
    F.omegaBar x = 0 := by
  rw [omegaBar_def, hopt.geodesic_Lbar x hx, map_zero, zero_apply, mul_zero]

/-- Under `IsOpticalUnitLapse`, `χ_{AB} = χ_{BA}` on `U`. -/
theorem chi_comm (hopt : F.IsOpticalUnitLapse) {x : M} (hx : x ∈ U) (A B : Fin 2) :
    F.chi A B x = F.chi B A x :=
  hopt.closed_L x hx (F.e A x) (F.e B x)

/-- Under `IsOpticalUnitLapse`, `χ̄_{AB} = χ̄_{BA}` on `U`. -/
theorem chiBar_comm (hopt : F.IsOpticalUnitLapse) {x : M} (hx : x ∈ U) (A B : Fin 2) :
    F.chiBar A B x = F.chiBar B A x :=
  hopt.closed_Lbar x hx (F.e A x) (F.e B x)

/-- Under `IsOpticalUnitLapse`, the outgoing shear `χ̂` is symmetric on `U`. -/
theorem chiHat_comm (hopt : F.IsOpticalUnitLapse) {x : M} (hx : x ∈ U) (A B : Fin 2) :
    F.chiHat A B x = F.chiHat B A x := by
  simp only [chiHat_def, hopt.chi_comm hx A B, eq_comm]

/-- Under `IsOpticalUnitLapse`, the incoming shear `χ̄̂` is symmetric on `U`. -/
theorem chiBarHat_comm (hopt : F.IsOpticalUnitLapse) {x : M} (hx : x ∈ U) (A B : Fin 2) :
    F.chiBarHat A B x = F.chiBarHat B A x := by
  simp only [chiBarHat_def, hopt.chiBar_comm hx A B, eq_comm]

/-- Under `IsOpticalUnitLapse`, `ζ_A = η_A` on `U`. -/
theorem zeta_eq_eta (hopt : F.IsOpticalUnitLapse) {x : M} (hx : x ∈ U) (A : Fin 2) :
    F.zeta A x = F.eta A x := by
  rw [zeta_def, eta_def, hopt.closed_L x hx (F.e A x) (F.Lbar x)]

/-- Under `IsOpticalUnitLapse`, `η̄_A = -η_A` on `U`. -/
theorem etaBar_eq_neg_eta (hopt : F.IsOpticalUnitLapse) {x : M} (hx : x ∈ U) (A : Fin 2) :
    F.etaBar A x = -F.eta A x := by
  have hconst := g_covDeriv_add_eq_zero_of_const F.isOpen hx (F.mdiffAt_L hx) (F.mdiffAt_Lbar hx)
    F.g_L_Lbar (F.e A x)
  rw [etaBar_def, eta_def, hopt.closed_Lbar x hx (F.L x) (F.e A x),
    ← hopt.closed_L x hx (F.e A x) (F.Lbar x)]
  rw [g.apply_comm x (F.L x)] at hconst
  linarith

/-- **Covariant derivative expansion 1**: `∇_{e_A} L = ∑ B, χ_{AB} e_B - η_A L`. -/
theorem covDeriv_e_L (hopt : F.IsOpticalUnitLapse) {x : M} (hx : x ∈ U) (A : Fin 2) :
    g.leviCivitaConnection F.L x (F.e A x) =
      (∑ B : Fin 2, F.chi A B x • F.e B x) - F.eta A x • F.L x := by
  conv_lhs => rw [F.eq_nullFrame_decomp hx (g.leviCivitaConnection F.L x (F.e A x))]
  have hL := g_covDeriv_self_eq_zero_of_const F.isOpen hx (F.mdiffAt_L hx) F.g_L_L (F.e A x)
  have hLbar : (1 / 2 : ℝ) * g x (g.leviCivitaConnection F.L x (F.e A x)) (F.Lbar x) =
      F.eta A x := by
    rw [← zeta_def, hopt.zeta_eq_eta hx A]
  simp only [chi_def, hL, mul_zero, zero_smul, sub_zero, hLbar]

/-- **Covariant derivative expansion 2**: `∇_{Lbar} L = 2 ∑ A, η_A e_A`. -/
theorem covDeriv_Lbar_L (hopt : F.IsOpticalUnitLapse) {x : M} (hx : x ∈ U) :
    g.leviCivitaConnection F.L x (F.Lbar x) = (2 : ℝ) • ∑ A : Fin 2, F.eta A x • F.e A x := by
  conv_lhs => rw [F.eq_nullFrame_decomp hx (g.leviCivitaConnection F.L x (F.Lbar x))]
  have hL := g_covDeriv_self_eq_zero_of_const F.isOpen hx (F.mdiffAt_L hx) F.g_L_L (F.Lbar x)
  have hLbar : g x (g.leviCivitaConnection F.L x (F.Lbar x)) (F.Lbar x) = 0 := by
    have h := g_covDeriv_add_eq_zero_of_const F.isOpen hx (F.mdiffAt_L hx) (F.mdiffAt_Lbar hx)
      F.g_L_Lbar (F.Lbar x)
    rw [hopt.geodesic_Lbar x hx, map_zero, add_zero] at h
    exact h
  have hcoef (A : Fin 2) : g x (g.leviCivitaConnection F.L x (F.Lbar x)) (F.e A x) =
      2 * F.eta A x := by
    rw [eta_def]; ring
  simp only [hL, hLbar, mul_zero, zero_smul, sub_zero, hcoef, Finset.smul_sum, smul_smul]

/-- **Covariant derivative expansion 3**: `∇_{e_A} Lbar = ∑ B, χ̄_{AB} e_B + η_A Lbar`. -/
theorem covDeriv_e_Lbar (hopt : F.IsOpticalUnitLapse) {x : M} (hx : x ∈ U) (A : Fin 2) :
    g.leviCivitaConnection F.Lbar x (F.e A x) =
      (∑ B : Fin 2, F.chiBar A B x • F.e B x) + F.eta A x • F.Lbar x := by
  conv_lhs => rw [F.eq_nullFrame_decomp hx (g.leviCivitaConnection F.Lbar x (F.e A x))]
  have hLbar := g_covDeriv_self_eq_zero_of_const F.isOpen hx (F.mdiffAt_Lbar hx)
    F.g_Lbar_Lbar (F.e A x)
  have hL : (1 / 2 : ℝ) * g x (g.leviCivitaConnection F.Lbar x (F.e A x)) (F.L x) =
      -F.eta A x := by
    rw [← hopt.closed_Lbar x hx (F.L x) (F.e A x), ← etaBar_def, hopt.etaBar_eq_neg_eta hx A]
  simp only [chiBar_def, hLbar, mul_zero, zero_smul, sub_zero, hL, neg_smul, sub_neg_eq_add]

/-- **Covariant derivative expansion 4**: `∇_L Lbar = 2 ∑ A, η̄_A e_A`. -/
theorem covDeriv_L_Lbar (hopt : F.IsOpticalUnitLapse) {x : M} (hx : x ∈ U) :
    g.leviCivitaConnection F.Lbar x (F.L x) = (2 : ℝ) • ∑ A : Fin 2, F.etaBar A x • F.e A x := by
  conv_lhs => rw [F.eq_nullFrame_decomp hx (g.leviCivitaConnection F.Lbar x (F.L x))]
  have hLbar := g_covDeriv_self_eq_zero_of_const F.isOpen hx (F.mdiffAt_Lbar hx)
    F.g_Lbar_Lbar (F.L x)
  have hL : g x (g.leviCivitaConnection F.Lbar x (F.L x)) (F.L x) = 0 := by
    have h := g_covDeriv_add_eq_zero_of_const F.isOpen hx (F.mdiffAt_L hx) (F.mdiffAt_Lbar hx)
      F.g_L_Lbar (F.L x)
    rw [hopt.geodesic_L x hx, map_zero, zero_apply, zero_add, g.apply_comm] at h
    exact h
  have hcoef (A : Fin 2) : g x (g.leviCivitaConnection F.Lbar x (F.L x)) (F.e A x) =
      2 * F.etaBar A x := by
    rw [etaBar_def]; ring
  simp only [hL, hLbar, mul_zero, zero_smul, sub_zero, hcoef, Finset.smul_sum, smul_smul]

/-- **Covariant derivative expansion 5**: `∇_L e_A = ∇̸_L e_A + η̄_A L`. -/
theorem covDeriv_L_e (hopt : F.IsOpticalUnitLapse) {x : M} (hx : x ∈ U) (A : Fin 2) :
    g.leviCivitaConnection (F.e A) x (F.L x) =
      F.sphereCovDeriv F.L (F.e A) x + F.etaBar A x • F.L x := by
  conv_lhs => rw [F.eq_sphereProj_sub hx (g.leviCivitaConnection (F.e A) x (F.L x))]
  have hL : g x (g.leviCivitaConnection (F.e A) x (F.L x)) (F.L x) = 0 := by
    have h := g_covDeriv_add_eq_zero_of_const F.isOpen hx (F.mdiffAt_L hx) (F.mdiffAt_e hx A)
      (fun y hy ↦ F.g_L_e y hy A) (F.L x)
    rw [hopt.geodesic_L x hx, map_zero, zero_apply, zero_add, g.apply_comm] at h
    exact h
  have hLbar : (1 / 2 : ℝ) * g x (g.leviCivitaConnection (F.e A) x (F.L x)) (F.Lbar x) =
      -F.etaBar A x := by
    have h := g_covDeriv_add_eq_zero_of_const F.isOpen hx (F.mdiffAt_Lbar hx) (F.mdiffAt_e hx A)
      (fun y hy ↦ F.g_Lbar_e y hy A) (F.L x)
    rw [g.apply_comm x (F.Lbar x)] at h
    rw [etaBar_def]
    linarith
  rw [sphereCovDeriv_def, hL, hLbar, mul_zero, zero_smul, sub_zero, neg_smul, sub_neg_eq_add]

/-- **Covariant derivative expansion 6**: `∇_{Lbar} e_A = ∇̸_{Lbar} e_A + η_A Lbar`. -/
theorem covDeriv_Lbar_e (hopt : F.IsOpticalUnitLapse) {x : M} (hx : x ∈ U) (A : Fin 2) :
    g.leviCivitaConnection (F.e A) x (F.Lbar x) =
      F.sphereCovDeriv F.Lbar (F.e A) x + F.eta A x • F.Lbar x := by
  conv_lhs => rw [F.eq_sphereProj_sub hx (g.leviCivitaConnection (F.e A) x (F.Lbar x))]
  have hLbar : g x (g.leviCivitaConnection (F.e A) x (F.Lbar x)) (F.Lbar x) = 0 := by
    have h := g_covDeriv_add_eq_zero_of_const F.isOpen hx (F.mdiffAt_Lbar hx) (F.mdiffAt_e hx A)
      (fun y hy ↦ F.g_Lbar_e y hy A) (F.Lbar x)
    rw [hopt.geodesic_Lbar x hx, map_zero, zero_apply, zero_add, g.apply_comm] at h
    exact h
  have hL : (1 / 2 : ℝ) * g x (g.leviCivitaConnection (F.e A) x (F.Lbar x)) (F.L x) =
      -F.eta A x := by
    have h := g_covDeriv_add_eq_zero_of_const F.isOpen hx (F.mdiffAt_L hx) (F.mdiffAt_e hx A)
      (fun y hy ↦ F.g_L_e y hy A) (F.Lbar x)
    rw [g.apply_comm x (F.L x)] at h
    rw [eta_def]
    linarith
  rw [sphereCovDeriv_def, hLbar, hL, mul_zero, zero_smul, sub_zero, neg_smul, sub_neg_eq_add]

/-- **Covariant derivative expansion 7**:
`∇_{e_B} e_A = ∇̸_{e_B} e_A + (1/2) χ̄_{AB} L + (1/2) χ_{AB} Lbar`. -/
theorem covDeriv_e_e (hopt : F.IsOpticalUnitLapse) {x : M} (hx : x ∈ U) (A B : Fin 2) :
    g.leviCivitaConnection (F.e A) x (F.e B x) =
      F.sphereCovDeriv (F.e B) (F.e A) x +
        ((1 / 2 : ℝ) * F.chiBar A B x) • F.L x +
        ((1 / 2 : ℝ) * F.chi A B x) • F.Lbar x := by
  conv_lhs => rw [F.eq_sphereProj_sub hx (g.leviCivitaConnection (F.e A) x (F.e B x))]
  have hLbar : (1 / 2 : ℝ) * g x (g.leviCivitaConnection (F.e A) x (F.e B x)) (F.Lbar x) =
      -((1 / 2 : ℝ) * F.chiBar A B x) := by
    have h := g_covDeriv_add_eq_zero_of_const F.isOpen hx (F.mdiffAt_Lbar hx) (F.mdiffAt_e hx A)
      (fun y hy ↦ F.g_Lbar_e y hy A) (F.e B x)
    rw [g.apply_comm x (F.Lbar x)] at h
    rw [hopt.chiBar_comm hx A B, chiBar_def]
    linarith
  have hL : (1 / 2 : ℝ) * g x (g.leviCivitaConnection (F.e A) x (F.e B x)) (F.L x) =
      -((1 / 2 : ℝ) * F.chi A B x) := by
    have h := g_covDeriv_add_eq_zero_of_const F.isOpen hx (F.mdiffAt_L hx) (F.mdiffAt_e hx A)
      (fun y hy ↦ F.g_L_e y hy A) (F.e B x)
    rw [g.apply_comm x (F.L x)] at h
    rw [hopt.chi_comm hx A B, chi_def]
    linarith
  rw [sphereCovDeriv_def, hLbar, hL, neg_smul, neg_smul, sub_neg_eq_add, sub_neg_eq_add]

/-! #### Deformation Tensor Components of `L` and `Lbar` -/

/-- Under `IsOpticalUnitLapse`, `⁽ᴸ⁾π(u, v) = 2 g(∇_u L, v)` on `U`. -/
theorem lieDerivMetric_L_eq_two_mul (hopt : F.IsOpticalUnitLapse) {x : M} (hx : x ∈ U)
    (u v : TangentSpace I x) :
    g.lieDerivMetric g.leviCivitaConnection F.L x u v =
      2 * g x (g.leviCivitaConnection F.L x u) v := by
  rw [g.lieDerivMetric_apply, g.apply_comm x u, hopt.closed_L x hx v u]
  ring

/-- Under `IsOpticalUnitLapse`, `⁽ᴸᵇᵃʳ⁾π(u, v) = 2 g(∇_u Lbar, v)` on `U`. -/
theorem lieDerivMetric_Lbar_eq_two_mul (hopt : F.IsOpticalUnitLapse) {x : M} (hx : x ∈ U)
    (u v : TangentSpace I x) :
    g.lieDerivMetric g.leviCivitaConnection F.Lbar x u v =
      2 * g x (g.leviCivitaConnection F.Lbar x u) v := by
  rw [g.lieDerivMetric_apply, g.apply_comm x u, hopt.closed_Lbar x hx v u]
  ring

/-- `⁽ᴸ⁾π(e_A, e_B) = 2 χ_{AB}` on `U`. -/
theorem lieDerivMetric_L_e_e (hopt : F.IsOpticalUnitLapse) {x : M} (hx : x ∈ U) (A B : Fin 2) :
    g.lieDerivMetric g.leviCivitaConnection F.L x (F.e A x) (F.e B x) = 2 * F.chi A B x := by
  rw [hopt.lieDerivMetric_L_eq_two_mul hx, chi_def]

/-- `⁽ᴸ⁾π(L, L) = 0` on `U`. -/
theorem lieDerivMetric_L_L_L (hopt : F.IsOpticalUnitLapse) {x : M} (hx : x ∈ U) :
    g.lieDerivMetric g.leviCivitaConnection F.L x (F.L x) (F.L x) = 0 := by
  rw [hopt.lieDerivMetric_L_eq_two_mul hx, hopt.geodesic_L x hx, map_zero, zero_apply, mul_zero]

/-- `⁽ᴸ⁾π(L, e_A) = 0` on `U`. -/
theorem lieDerivMetric_L_L_e (hopt : F.IsOpticalUnitLapse) {x : M} (hx : x ∈ U) (A : Fin 2) :
    g.lieDerivMetric g.leviCivitaConnection F.L x (F.L x) (F.e A x) = 0 := by
  rw [hopt.lieDerivMetric_L_eq_two_mul hx, hopt.geodesic_L x hx, map_zero, zero_apply, mul_zero]

/-- `⁽ᴸ⁾π(L, Lbar) = 0` on `U`. -/
theorem lieDerivMetric_L_L_Lbar (hopt : F.IsOpticalUnitLapse) {x : M} (hx : x ∈ U) :
    g.lieDerivMetric g.leviCivitaConnection F.L x (F.L x) (F.Lbar x) = 0 := by
  rw [hopt.lieDerivMetric_L_eq_two_mul hx, hopt.geodesic_L x hx, map_zero, zero_apply, mul_zero]

/-- `⁽ᴸ⁾π(Lbar, Lbar) = 0` on `U`. -/
theorem lieDerivMetric_L_Lbar_Lbar (hopt : F.IsOpticalUnitLapse) {x : M} (hx : x ∈ U) :
    g.lieDerivMetric g.leviCivitaConnection F.L x (F.Lbar x) (F.Lbar x) = 0 := by
  rw [hopt.lieDerivMetric_L_eq_two_mul hx]
  have h := g_covDeriv_add_eq_zero_of_const F.isOpen hx (F.mdiffAt_L hx) (F.mdiffAt_Lbar hx)
    F.g_L_Lbar (F.Lbar x)
  rw [hopt.geodesic_Lbar x hx, map_zero, add_zero] at h
  rw [h, mul_zero]

/-- `⁽ᴸ⁾π(Lbar, e_A) = 4 η_A` on `U`. -/
theorem lieDerivMetric_L_Lbar_e (hopt : F.IsOpticalUnitLapse) {x : M} (hx : x ∈ U) (A : Fin 2) :
    g.lieDerivMetric g.leviCivitaConnection F.L x (F.Lbar x) (F.e A x) = 4 * F.eta A x := by
  rw [hopt.lieDerivMetric_L_eq_two_mul hx, eta_def]
  ring

/-- `⁽ᴸ⁾π(Lbar, e_A) = 0 ↔ η_A = 0` on `U`. -/
theorem lieDerivMetric_L_Lbar_e_eq_zero_iff (hopt : F.IsOpticalUnitLapse) {x : M} (hx : x ∈ U)
    (A : Fin 2) :
    g.lieDerivMetric g.leviCivitaConnection F.L x (F.Lbar x) (F.e A x) = 0 ↔ F.eta A x = 0 := by
  rw [hopt.lieDerivMetric_L_Lbar_e hx A]
  norm_num

/-- `⁽ᴸᵇᵃʳ⁾π(e_A, e_B) = 2 χ̄_{AB}` on `U`. -/
theorem lieDerivMetric_Lbar_e_e (hopt : F.IsOpticalUnitLapse) {x : M} (hx : x ∈ U) (A B : Fin 2) :
    g.lieDerivMetric g.leviCivitaConnection F.Lbar x (F.e A x) (F.e B x) = 2 * F.chiBar A B x := by
  rw [hopt.lieDerivMetric_Lbar_eq_two_mul hx, chiBar_def]

/-- `⁽ᴸᵇᵃʳ⁾π(Lbar, Lbar) = 0` on `U`. -/
theorem lieDerivMetric_Lbar_Lbar_Lbar (hopt : F.IsOpticalUnitLapse) {x : M} (hx : x ∈ U) :
    g.lieDerivMetric g.leviCivitaConnection F.Lbar x (F.Lbar x) (F.Lbar x) = 0 := by
  rw [hopt.lieDerivMetric_Lbar_eq_two_mul hx, hopt.geodesic_Lbar x hx, map_zero, zero_apply,
    mul_zero]

/-- `⁽ᴸᵇᵃʳ⁾π(Lbar, e_A) = 0` on `U`. -/
theorem lieDerivMetric_Lbar_Lbar_e (hopt : F.IsOpticalUnitLapse) {x : M} (hx : x ∈ U) (A : Fin 2) :
    g.lieDerivMetric g.leviCivitaConnection F.Lbar x (F.Lbar x) (F.e A x) = 0 := by
  rw [hopt.lieDerivMetric_Lbar_eq_two_mul hx, hopt.geodesic_Lbar x hx, map_zero, zero_apply,
    mul_zero]

/-- `⁽ᴸᵇᵃʳ⁾π(L, Lbar) = 0` on `U`. -/
theorem lieDerivMetric_Lbar_L_Lbar (hopt : F.IsOpticalUnitLapse) {x : M} (hx : x ∈ U) :
    g.lieDerivMetric g.leviCivitaConnection F.Lbar x (F.L x) (F.Lbar x) = 0 := by
  rw [hopt.lieDerivMetric_Lbar_eq_two_mul hx, hopt.closed_Lbar x hx (F.L x) (F.Lbar x),
    hopt.geodesic_Lbar x hx, map_zero, zero_apply, mul_zero]

/-- `⁽ᴸᵇᵃʳ⁾π(L, L) = 0` on `U`. -/
theorem lieDerivMetric_Lbar_L_L (hopt : F.IsOpticalUnitLapse) {x : M} (hx : x ∈ U) :
    g.lieDerivMetric g.leviCivitaConnection F.Lbar x (F.L x) (F.L x) = 0 := by
  rw [hopt.lieDerivMetric_Lbar_eq_two_mul hx]
  have h := g_covDeriv_add_eq_zero_of_const F.isOpen hx (F.mdiffAt_L hx) (F.mdiffAt_Lbar hx)
    F.g_L_Lbar (F.L x)
  rw [hopt.geodesic_L x hx, map_zero, zero_apply, zero_add, g.apply_comm] at h
  rw [h, mul_zero]

/-- `⁽ᴸᵇᵃʳ⁾π(L, e_A) = 4 η̄_A` on `U`. -/
theorem lieDerivMetric_Lbar_L_e (hopt : F.IsOpticalUnitLapse) {x : M} (hx : x ∈ U) (A : Fin 2) :
    g.lieDerivMetric g.leviCivitaConnection F.Lbar x (F.L x) (F.e A x) = 4 * F.etaBar A x := by
  rw [hopt.lieDerivMetric_Lbar_eq_two_mul hx, etaBar_def]
  ring

/-- `⁽ᴸᵇᵃʳ⁾π(L, e_A) = 0 ↔ η̄_A = 0` on `U`. -/
theorem lieDerivMetric_Lbar_L_e_eq_zero_iff (hopt : F.IsOpticalUnitLapse) {x : M} (hx : x ∈ U)
    (A : Fin 2) :
    g.lieDerivMetric g.leviCivitaConnection F.Lbar x (F.L x) (F.e A x) = 0 ↔ F.etaBar A x = 0 := by
  rw [hopt.lieDerivMetric_Lbar_L_e hx A]
  norm_num

end IsOpticalUnitLapse

end DoubleNullFrame

end FiniteDim

end Lorentzian
