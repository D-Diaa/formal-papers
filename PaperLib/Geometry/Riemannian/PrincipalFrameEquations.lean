/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Riemannian.Isoparametric.PrincipalCurvature
public import PaperLib.Geometry.Riemannian.SurfacePrincipalFrame
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
public import TauCeti.Geometry.Manifold.VectorField.LieBracket

import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Topology.Connected.Clopen
import TauCeti.Geometry.Manifold.IsManifold.Basic
import TauCeti.Geometry.Manifold.MFDeriv.Constancy
import TauCeti.Geometry.Manifold.MFDeriv.Inner
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Basic
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Basic
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Tensor
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Regularity
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.VectorSpace
import TauCeti.Geometry.Manifold.VectorField.Regularity

/-!
# Frame Derivatives, Connection 1-Forms, and Principal-Frame Structure Equations

Directional derivatives along tangent vector fields (`frameDeriv`), the orthonormal-frame
connection `1`-form (`frameConn`), the principal-frame Codazzi and Gauss curvature equations for
surfaces in Euclidean space, and connected-open constancy and polynomial-root avoidance lemmas in
`RiemannianSurface`.
-/

public section
open Bundle CovariantDerivative FiberBundle Filter Function InnerProductSpace Isoparametric
open Manifold Metric Module Set TauCeti TauCeti.Manifold VectorField
open scoped ContDiff InnerProductSpace Manifold TauCeti Topology
noncomputable section
namespace RiemannianSurface

private lemma cmd_mdiffAt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] [IsManifold I ∞ M] {U : Set M} (hU : IsOpen U)
    {s : Π y : M, TangentSpace I y} (hs : CMDiff[U] ∞ (T% s)) {y : M} (hy : y ∈ U) :
    MDiffAt (T% s) y :=
  ((hs y hy).contMDiffAt (hU.mem_nhds hy)).mdifferentiableAt (by simp)

private lemma mdiffAt_of_contMDiffOn_real {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] {U : Set M} (hU : IsOpen U) {f : M → ℝ}
    (hf : ContMDiffOn I 𝓘(ℝ) ∞ f U) {y : M} (hy : y ∈ U) : MDiffAt f y :=
  ((hf y hy).contMDiffAt (hU.mem_nhds hy)).mdifferentiableAt (by simp)

private lemma orthonormal_two_repr {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (hdim : Module.finrank ℝ V = 2) {u v : V} (huv : Orthonormal ℝ ![u, v]) (w : V) :
    w = inner ℝ w u • u + inner ℝ w v • v := by
  let b : OrthonormalBasis (Fin 2) ℝ V :=
    (basisOfOrthonormalOfCardEqFinrank huv (by rw [Fintype.card_fin, hdim])).toOrthonormalBasis
      (by rw [coe_basisOfOrthonormalOfCardEqFinrank]; exact huv)
  have h01 : b 0 = u ∧ b 1 = v := by simp [b]
  conv_lhs => rw [← b.sum_repr' w, Fin.sum_univ_two]
  rw [h01.1, h01.2, real_inner_comm w u, real_inner_comm w v]

/-! ### 1. Directional derivatives along tangent vector fields -/
section FrameDeriv
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- The **directional derivative** `(X f)(y) = df_y(X y)` of `f : M → G` along a tangent vector
field `X`. -/
def frameDeriv (f : M → G) (X : Π y : M, TangentSpace I y) (y : M) : G :=
  mvfderiv I f y (X y)

variable {I}

/-- Unapplied definitional equation for `frameDeriv`. -/
theorem frameDeriv_def (f : M → G) (X : Π y : M, TangentSpace I y) :
    frameDeriv I f X = fun y ↦ mvfderiv I f y (X y) := by rfl

/-- Pointwise evaluation of `frameDeriv`. -/
@[simp] theorem frameDeriv_apply (f : M → G) (X : Π y : M, TangentSpace I y) (y : M) :
    frameDeriv I f X y = mvfderiv I f y (X y) := by rfl

/-- The directional derivative of a constant function vanishes. -/
theorem frameDeriv_const (c : G) (X : Π y : M, TangentSpace I y) (y : M) :
    frameDeriv I (fun _ ↦ c) X y = 0 := by
  rw [frameDeriv_apply, mvfderiv_const, zero_apply]

/-- The directional derivative is local on germs at the evaluation point. -/
theorem frameDeriv_congr_of_eventuallyEq {f g : M → G} (X : Π y : M, TangentSpace I y) {y : M}
    (hfg : f =ᶠ[𝓝 y] g) : frameDeriv I f X y = frameDeriv I g X y := by
  rw [frameDeriv_apply, frameDeriv_apply, hfg.mvfderiv_eq]

/-- Linearity of `frameDeriv` with respect to addition. -/
theorem frameDeriv_add {f g : M → G} (X : Π y : M, TangentSpace I y) {y : M}
    (hf : MDiffAt f y) (hg : MDiffAt g y) :
    frameDeriv I (fun z ↦ f z + g z) X y = frameDeriv I f X y + frameDeriv I g X y := by
  rw [frameDeriv_apply, show (fun z ↦ f z + g z) = f + g from rfl, mvfderiv_add hf hg,
    add_apply, frameDeriv_apply, frameDeriv_apply]

/-- Linearity of `frameDeriv` with respect to subtraction. -/
theorem frameDeriv_sub {f g : M → G} (X : Π y : M, TangentSpace I y) {y : M}
    (hf : MDiffAt f y) (hg : MDiffAt g y) :
    frameDeriv I (fun z ↦ f z - g z) X y = frameDeriv I f X y - frameDeriv I g X y := by
  rw [frameDeriv_apply, show (fun z ↦ f z - g z) = f - g from rfl, mvfderiv_sub hf hg,
    sub_apply, frameDeriv_apply, frameDeriv_apply]

/-- Linearity of `frameDeriv` with respect to negation. -/
theorem frameDeriv_neg (f : M → G) (X : Π y : M, TangentSpace I y) (y : M) :
    frameDeriv I (fun z ↦ -f z) X y = -frameDeriv I f X y := by
  rw [frameDeriv_apply, show (fun z ↦ -f z) = -f from rfl, mvfderiv_neg,
    neg_apply, frameDeriv_apply]

/-- Product rule for `frameDeriv` of a scalar-valued function multiplying a vector-valued map. -/
theorem frameDeriv_smul {a : M → ℝ} {f : M → G} (X : Π y : M, TangentSpace I y) {y : M}
    (ha : MDiffAt a y) (hf : MDiffAt f y) :
    frameDeriv I (fun z ↦ a z • f z) X y =
      a y • frameDeriv I f X y + frameDeriv I a X y • f y := by
  rw [frameDeriv_apply, show (fun z ↦ a z • f z) = a • f from rfl, mvfderiv_smul ha hf,
    add_apply, smul_apply, ContinuousLinearMap.smulRight_apply, frameDeriv_apply,
    frameDeriv_apply]

/-- Constancy of scalar multiplication under `frameDeriv`. -/
theorem frameDeriv_const_smul (c : ℝ) (f : M → G) (X : Π y : M, TangentSpace I y) (y : M) :
    frameDeriv I (fun z ↦ c • f z) X y = c • frameDeriv I f X y := by
  rw [frameDeriv_apply, show (fun z ↦ c • f z) = c • f from rfl,
    TauCeti.mvfderiv_const_smul_field, smul_apply, frameDeriv_apply]

/-- Product rule for `frameDeriv` on real-valued functions. -/
theorem frameDeriv_mul {f g : M → ℝ} (X : Π y : M, TangentSpace I y) {y : M}
    (hf : MDiffAt f y) (hg : MDiffAt g y) :
    frameDeriv I (fun z ↦ f z * g z) X y =
      f y * frameDeriv I g X y + g y * frameDeriv I f X y := by
  rw [frameDeriv_apply, show (fun z ↦ f z * g z) = f * g from rfl, mvfderiv_mul hf hg,
    add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul, frameDeriv_apply,
    frameDeriv_apply]

/-- Chain rule for `frameDeriv` of a scalar postcomposition `g ∘ f`. -/
theorem frameDeriv_comp_real {g : ℝ → ℝ} {f : M → ℝ} (X : Π y : M, TangentSpace I y) {y : M}
    (hg : DifferentiableAt ℝ g (f y)) (hf : MDiffAt f y) :
    frameDeriv I (fun z ↦ g (f z)) X y = deriv g (f y) * frameDeriv I f X y := by
  rw [frameDeriv_apply, ← Function.comp_def g f, TauCeti.mvfderiv_scalar_comp hf hg,
    smul_apply, smul_eq_mul, frameDeriv_apply]

/-- Reciprocal rule for `frameDeriv` on nonvanishing real-valued functions. -/
theorem frameDeriv_inv {f : M → ℝ} (X : Π y : M, TangentSpace I y) {y : M}
    (hf : MDiffAt f y) (hf0 : f y ≠ 0) :
    frameDeriv I (fun z ↦ (f z)⁻¹) X y = -frameDeriv I f X y / f y ^ 2 := by
  rw [frameDeriv_comp_real (g := Inv.inv) X (differentiableAt_inv hf0) hf, deriv_inv]
  ring

/-- Quotient rule for `frameDeriv` on real-valued functions. -/
theorem frameDeriv_div {f g : M → ℝ} (X : Π y : M, TangentSpace I y) {y : M}
    (hf : MDiffAt f y) (hg : MDiffAt g y) (hg0 : g y ≠ 0) :
    frameDeriv I (fun z ↦ f z / g z) X y =
      (frameDeriv I f X y * g y - f y * frameDeriv I g X y) / g y ^ 2 := by
  rw [show (fun z ↦ f z / g z) = fun z ↦ f z * g⁻¹ z from funext fun _ ↦ div_eq_mul_inv _ _,
    frameDeriv_mul X hf (hg.inv hg0),
    show frameDeriv I g⁻¹ X y = frameDeriv I (fun z ↦ (g z)⁻¹) X y from rfl,
    frameDeriv_inv X hg hg0, show g⁻¹ y = (g y)⁻¹ from rfl]
  field_simp
  ring

/-- Power rule for `frameDeriv` on real-valued functions. -/
theorem frameDeriv_pow {f : M → ℝ} (n : ℕ) (X : Π y : M, TangentSpace I y) {y : M}
    (hf : MDiffAt f y) :
    frameDeriv I (fun z ↦ f z ^ n) X y = (n : ℝ) * f y ^ (n - 1) * frameDeriv I f X y := by
  rw [frameDeriv_comp_real (g := fun t : ℝ ↦ t ^ n) X (differentiableAt_pow n) hf,
    (hasDerivAt_pow n (f y)).deriv]

/-- Product rule for `frameDeriv` of a pointwise inner product. -/
theorem frameDeriv_inner {G' : Type*} [NormedAddCommGroup G'] [InnerProductSpace ℝ G']
    {g h : M → G'} (X : Π y : M, TangentSpace I y) {y : M}
    (hg : MDiffAt g y) (hh : MDiffAt h y) :
    frameDeriv I (fun z ↦ inner ℝ (g z) (h z)) X y =
      inner ℝ (frameDeriv I g X y) (h y) + inner ℝ (g y) (frameDeriv I h X y) := by
  simpa only [frameDeriv_apply] using TauCeti.mvfderiv_inner_apply hg hh (X y)

/-- On an open set `U`, the directional derivative of a `C^∞` map along a `C^∞` vector field
is `C^∞`. -/
theorem contMDiffOn_frameDeriv [IsManifold I 1 M] {U : Set M} (hU : IsOpen U) {f : M → G}
    (hf : ContMDiffOn I 𝓘(ℝ, G) ∞ f U) {X : Π y : M, TangentSpace I y} (hX : CMDiff[U] ∞ (T% X)) :
    ContMDiffOn I 𝓘(ℝ, G) ∞ (frameDeriv I f X) U := by
  rw [frameDeriv_def]
  exact hf.contMDiffOn_mvfderiv_apply hU hX (by simp)

/-- Commutator identity: `X(Y f) - Y(X f) = [X, Y] f` at a `C²` point. -/
theorem frameDeriv_comm [CompleteSpace E] [IsManifold I (minSmoothness ℝ 2) M] {f : M → G}
    {X Y : Π y : M, TangentSpace I y} {y : M} (hf : ContMDiffAt I 𝓘(ℝ, G) 2 f y)
    (hX : MDiffAt (T% X) y) (hY : MDiffAt (T% Y) y) :
    frameDeriv I (frameDeriv I f Y) X y - frameDeriv I (frameDeriv I f X) Y y =
      frameDeriv I f (mlieBracket I X Y) y := by
  simp only [frameDeriv_def, frameDeriv_apply]
  exact (mvfderiv_mlieBracket hf (by simp) hX hY).symm

end FrameDeriv

/-! ### 2. Connection 1-form and principal-frame Codazzi and Gauss equations -/
section ConnectionAndCurvature
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]

section ConnForm
variable [IsManifold I 2 M]
  [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]

/-- The **frame connection `1`-form** `ω(X) = ⟪∇_X e₁, e₂⟫` along tangent fields `e₁, e₂`. -/
def frameConn (e₁ e₂ X : Π y : M, TangentSpace I y) (y : M) : ℝ :=
  inner ℝ (leviCivitaConnection I M e₁ y (X y)) (e₂ y)

variable {I}

/-- Unapplied definitional equation for `frameConn`. -/
theorem frameConn_def (e₁ e₂ X : Π y : M, TangentSpace I y) :
    frameConn I e₁ e₂ X = fun y ↦ inner ℝ (leviCivitaConnection I M e₁ y (X y)) (e₂ y) := by rfl

/-- Pointwise evaluation of `frameConn`. -/
@[simp] theorem frameConn_apply (e₁ e₂ X : Π y : M, TangentSpace I y) (y : M) :
    frameConn I e₁ e₂ X y = inner ℝ (leviCivitaConnection I M e₁ y (X y)) (e₂ y) := by rfl

/-- Additivity of `frameConn` in the direction vector field. -/
theorem frameConn_add (e₁ e₂ X Y : Π y : M, TangentSpace I y) (y : M) :
    frameConn I e₁ e₂ (fun z ↦ X z + Y z) y = frameConn I e₁ e₂ X y + frameConn I e₁ e₂ Y y := by
  simp only [frameConn_apply, map_add, inner_add_left]

/-- Homogeneity of `frameConn` in the direction vector field. -/
theorem frameConn_smul (e₁ e₂ : Π y : M, TangentSpace I y) (a : M → ℝ)
    (X : Π y : M, TangentSpace I y) (y : M) :
    frameConn I e₁ e₂ (fun z ↦ a z • X z) y = a y * frameConn I e₁ e₂ X y := by
  simp only [frameConn_apply, map_smul, real_inner_smul_left]

/-- The connection `1`-form of smooth local vector fields on an open set `U` is `C^∞` on `U`. -/
theorem contMDiffOn_frameConn [IsManifold I ∞ M]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] {U : Set M} (hU : IsOpen U)
    {e₁ e₂ X : Π y : M, TangentSpace I y} (he₁ : CMDiff[U] ∞ (T% e₁))
    (he₂ : CMDiff[U] ∞ (T% e₂)) (hX : CMDiff[U] ∞ (T% X)) :
    ContMDiffOn I 𝓘(ℝ) ∞ (frameConn I e₁ e₂ X) U := by
  have hcov : ContMDiffOn I (I.prod 𝓘(ℝ, E →L[ℝ] E)) ∞
      (fun y ↦ TotalSpace.mk' (E →L[ℝ] E)
        (E := fun y : M ↦ TangentSpace I y →L[ℝ] TangentSpace I y) y
        (leviCivitaConnection I M e₁ y)) U :=
    CovariantDerivative.contMDiffOn_leviCivitaConnection (n := ∞) (m := ∞) (k := ∞)
      hU (by simp) (by simp) he₁
  rw [frameConn_def]
  exact ContMDiffOn.inner_bundle (IB := I) (n := ∞) (F := E)
    (E := fun y : M ↦ TangentSpace I y) (hcov.clm_bundle_apply hX) he₂

/-- Antisymmetry of `frameConn` for orthogonal smooth vector fields on an open set `U`. -/
theorem frameConn_antisymm [IsManifold I ∞ M] {U : Set M} (hU : IsOpen U)
    {e₁ e₂ : Π y : M, TangentSpace I y} (he₁ : CMDiff[U] ∞ (T% e₁)) (he₂ : CMDiff[U] ∞ (T% e₂))
    (horth : ∀ z ∈ U, inner ℝ (e₁ z) (e₂ z) = 0) (X : Π y : M, TangentSpace I y)
    {y : M} (hy : y ∈ U) : frameConn I e₁ e₂ X y = -frameConn I e₂ e₁ X y := by
  have h12 : (fun z : M ↦ inner ℝ (e₁ z) (e₂ z)) =ᶠ[𝓝 y] fun _ ↦ (0 : ℝ) :=
    Filter.eventually_of_mem (hU.mem_nhds hy) horth
  have hm := (isMetricCompatible_leviCivitaConnection I).mvfderiv_inner_eq X
    (cmd_mdiffAt hU he₁ hy) (cmd_mdiffAt hU he₂ hy)
  dsimp only at hm
  rw [h12.mvfderiv_eq, mvfderiv_const, zero_apply, real_inner_comm _ (e₁ y)] at hm
  simp only [frameConn_apply]
  linarith

/-- Vanishing of the diagonal connection form `frameConn I e e X` for unit-norm smooth fields. -/
theorem frameConn_self [IsManifold I ∞ M] {U : Set M} (hU : IsOpen U)
    {e : Π y : M, TangentSpace I y} (he : CMDiff[U] ∞ (T% e)) (hnorm : ∀ z ∈ U, ‖e z‖ = 1)
    (X : Π y : M, TangentSpace I y) {y : M} (hy : y ∈ U) : frameConn I e e X y = 0 := by
  have h1 : (fun z : M ↦ inner ℝ (e z) (e z)) =ᶠ[𝓝 y] fun _ ↦ (1 : ℝ) := by
    filter_upwards [hU.mem_nhds hy] with z hz
    rw [real_inner_self_eq_norm_sq, hnorm z hz, one_pow]
  have hm := (isMetricCompatible_leviCivitaConnection I).mvfderiv_inner_eq X
    (cmd_mdiffAt hU he hy) (cmd_mdiffAt hU he hy)
  dsimp only at hm
  rw [h1.mvfderiv_eq, mvfderiv_const, zero_apply,
    real_inner_comm _ (e y)] at hm
  simp only [frameConn_apply]
  linarith

end ConnForm

variable {I}

private lemma covariantDerivative_smul_of_eventuallyEq [IsManifold I ∞ M]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] {U : Set M} (hU : IsOpen U)
    {Sσ : Π y : M, TangentSpace I y} {κ : M → ℝ} {e : Π y : M, TangentSpace I y}
    (hκ : ContMDiffOn I 𝓘(ℝ) ∞ κ U) (he : CMDiff[U] ∞ (T% e))
    (heq : ∀ y ∈ U, Sσ y = κ y • e y) {y : M} (hy : y ∈ U) (v : TangentSpace I y) :
    leviCivitaConnection I M Sσ y v =
      κ y • leviCivitaConnection I M e y v + mvfderiv I κ y v • e y := by
  have hκm : MDiffAt κ y := mdiffAt_of_contMDiffOn_real hU hκ hy
  have hem : MDiffAt (T% e) y := cmd_mdiffAt hU he hy
  have hprod : MDiffAt (T% (κ • e)) y := hκm.smul_section hem
  have hev : ∀ᶠ z in 𝓝 y, Sσ z = (κ • e) z :=
    Filter.eventually_of_mem (hU.mem_nhds hy) heq
  have hSσm : MDiffAt (T% Sσ) y := hprod.congr_of_eventuallyEq (hev.mono fun z hz ↦ by simp [hz])
  rw [(leviCivitaConnection I M).isCovariantDerivativeOnUniv.congr_of_eventuallyEq
      hSσm hprod Filter.univ_mem hev,
    (leviCivitaConnection I M).covariantDerivative_smul_section_apply hκm hem v]

section SurfaceEquations
variable [I.Boundaryless] [T2Space M] [IsManifold I ∞ M]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

/-- **First principal-frame Codazzi equation**:
`e₂(κ₁) = (κ₁ - κ₂) * frameConn I e₁ e₂ e₁` at every point of `U`. -/
theorem principal_frame_codazzi_fst (hdim : Module.finrank ℝ E = 2) {Φ N : M → F}
    (hΦ : IsHypersurfaceImmersion I 𝓘(ℝ, F) Φ) (hN : IsUnitNormalField I 𝓘(ℝ, F) Φ N)
    {U : Set M} (hU : IsOpen U) {e₁ e₂ : Π y : M, TangentSpace I y}
    (he₁ : CMDiff[U] ∞ (T% e₁)) (he₂ : CMDiff[U] ∞ (T% e₂))
    (horth : ∀ y ∈ U, Orthonormal ℝ ![e₁ y, e₂ y]) {κ₁ κ₂ : M → ℝ}
    (hκ₁ : ContMDiffOn I 𝓘(ℝ) ∞ κ₁ U) (hκ₂ : ContMDiffOn I 𝓘(ℝ) ∞ κ₂ U)
    (hS₁ : ∀ y ∈ U, surfaceShapeOp I Φ N y (e₁ y) = κ₁ y • e₁ y)
    (hS₂ : ∀ y ∈ U, surfaceShapeOp I Φ N y (e₂ y) = κ₂ y • e₂ y) {y : M} (hy : y ∈ U) :
    frameDeriv I κ₁ e₂ y = (κ₁ y - κ₂ y) * frameConn I e₁ e₂ e₁ y := by
  have hcod := congrArg (fun w ↦ inner ℝ w (e₁ y))
    (euclidean_codazzi_equation hΦ hN hU hy he₁ he₂)
  simp only [inner_sub_left] at hcod
  have hdSe₂ := covariantDerivative_smul_of_eventuallyEq hU hκ₂ he₂ hS₂ hy (e₁ y)
  have hdSe₁ := covariantDerivative_smul_of_eventuallyEq hU hκ₁ he₁ hS₁ hy (e₂ y)
  have hde₂ := leviCivitaConnection_orthonormal_frame_snd hdim hU he₁ he₂ horth hy (e₁ y)
  have hde₁ := leviCivitaConnection_orthonormal_frame_fst hdim hU he₁ horth hy (e₂ y)
  have hSde₂ : surfaceShapeOp I Φ N y (leviCivitaConnection I M e₂ y (e₁ y)) =
      -(κ₁ y * frameConn I e₁ e₂ e₁ y) • e₁ y := by
    rw [hde₂, neg_smul, map_neg, map_smul, hS₁ y hy, smul_smul, mul_comm, frameConn_apply,
      neg_smul]
  have hSde₁ : surfaceShapeOp I Φ N y (leviCivitaConnection I M e₁ y (e₂ y)) =
      (κ₂ y * frameConn I e₁ e₂ e₂ y) • e₂ y := by
    rw [hde₁, map_smul, hS₂ y hy, smul_smul, mul_comm, frameConn_apply]
  have h11 : inner ℝ (e₁ y) (e₁ y) = 1 := by
    rw [real_inner_self_eq_norm_sq, show ‖e₁ y‖ = 1 by simpa using (horth y hy).1 0, one_pow]
  have h21 : inner ℝ (e₂ y) (e₁ y) = 0 := by
    simpa using (horth y hy).2 (by decide : (1 : Fin 2) ≠ 0)
  rw [hdSe₂, hdSe₁, hSde₂, hSde₁, hde₂, hde₁] at hcod
  simp only [frameDeriv_apply, frameConn_apply] at hcod ⊢
  simp only [inner_add_left, real_inner_smul_left, inner_neg_left, neg_smul, h11, h21, mul_one,
    mul_zero, zero_add, add_zero, sub_neg_eq_add] at hcod
  linarith

/-- **Second principal-frame Codazzi equation**:
`e₁(κ₂) = (κ₁ - κ₂) * frameConn I e₁ e₂ e₂` at every point of `U`. -/
theorem principal_frame_codazzi_snd (hdim : Module.finrank ℝ E = 2) {Φ N : M → F}
    (hΦ : IsHypersurfaceImmersion I 𝓘(ℝ, F) Φ) (hN : IsUnitNormalField I 𝓘(ℝ, F) Φ N)
    {U : Set M} (hU : IsOpen U) {e₁ e₂ : Π y : M, TangentSpace I y}
    (he₁ : CMDiff[U] ∞ (T% e₁)) (he₂ : CMDiff[U] ∞ (T% e₂))
    (horth : ∀ y ∈ U, Orthonormal ℝ ![e₁ y, e₂ y]) {κ₁ κ₂ : M → ℝ}
    (hκ₁ : ContMDiffOn I 𝓘(ℝ) ∞ κ₁ U) (hκ₂ : ContMDiffOn I 𝓘(ℝ) ∞ κ₂ U)
    (hS₁ : ∀ y ∈ U, surfaceShapeOp I Φ N y (e₁ y) = κ₁ y • e₁ y)
    (hS₂ : ∀ y ∈ U, surfaceShapeOp I Φ N y (e₂ y) = κ₂ y • e₂ y) {y : M} (hy : y ∈ U) :
    frameDeriv I κ₂ e₁ y = (κ₁ y - κ₂ y) * frameConn I e₁ e₂ e₂ y := by
  have hcod := congrArg (fun w ↦ inner ℝ w (e₂ y))
    (euclidean_codazzi_equation hΦ hN hU hy he₁ he₂)
  simp only [inner_sub_left] at hcod
  have hdSe₂ := covariantDerivative_smul_of_eventuallyEq hU hκ₂ he₂ hS₂ hy (e₁ y)
  have hdSe₁ := covariantDerivative_smul_of_eventuallyEq hU hκ₁ he₁ hS₁ hy (e₂ y)
  have hde₂ := leviCivitaConnection_orthonormal_frame_snd hdim hU he₁ he₂ horth hy (e₁ y)
  have hde₁ := leviCivitaConnection_orthonormal_frame_fst hdim hU he₁ horth hy (e₂ y)
  have hSde₂ : surfaceShapeOp I Φ N y (leviCivitaConnection I M e₂ y (e₁ y)) =
      -(κ₁ y * frameConn I e₁ e₂ e₁ y) • e₁ y := by
    rw [hde₂, neg_smul, map_neg, map_smul, hS₁ y hy, smul_smul, mul_comm, frameConn_apply,
      neg_smul]
  have hSde₁ : surfaceShapeOp I Φ N y (leviCivitaConnection I M e₁ y (e₂ y)) =
      (κ₂ y * frameConn I e₁ e₂ e₂ y) • e₂ y := by
    rw [hde₁, map_smul, hS₂ y hy, smul_smul, mul_comm, frameConn_apply]
  have h22 : inner ℝ (e₂ y) (e₂ y) = 1 := by
    rw [real_inner_self_eq_norm_sq, show ‖e₂ y‖ = 1 by simpa using (horth y hy).1 1, one_pow]
  have h12 : inner ℝ (e₁ y) (e₂ y) = 0 := by
    simpa using (horth y hy).2 (by decide : (0 : Fin 2) ≠ 1)
  rw [hdSe₂, hdSe₁, hSde₂, hSde₁, hde₂, hde₁] at hcod
  simp only [frameDeriv_apply, frameConn_apply] at hcod ⊢
  simp only [inner_add_left, real_inner_smul_left, inner_neg_left, neg_smul, h22, h12, mul_one,
    mul_zero, add_zero, sub_neg_eq_add] at hcod
  linarith

/-- **Orthonormal-frame Gauss curvature formula**: for a smooth local orthonormal frame `(e₁, e₂)`
on an open set `U`, `K = -e₁(ω₂) + e₂(ω₁) - ω₁² - ω₂²` where `ωᵢ = frameConn I e₁ e₂ eᵢ`. -/
theorem orthonormal_frame_gaussCurvature (hdim : Module.finrank ℝ E = 2) {Φ N : M → F}
    (hΦ : IsHypersurfaceImmersion I 𝓘(ℝ, F) Φ) (hN : IsUnitNormalField I 𝓘(ℝ, F) Φ N)
    {U : Set M} (hU : IsOpen U) {e₁ e₂ : Π y : M, TangentSpace I y}
    (he₁ : CMDiff[U] ∞ (T% e₁)) (he₂ : CMDiff[U] ∞ (T% e₂))
    (horth : ∀ y ∈ U, Orthonormal ℝ ![e₁ y, e₂ y]) {y : M} (hy : y ∈ U) :
    surfaceGaussCurvature I Φ N y =
      -frameDeriv I (frameConn I e₁ e₂ e₂) e₁ y +
        frameDeriv I (frameConn I e₁ e₂ e₁) e₂ y -
        (frameConn I e₁ e₂ e₁ y) ^ 2 - (frameConn I e₁ e₂ e₂ y) ^ 2 := by
  have hK := (surfaceGaussCurvature_eq_inner_curvatureTensor hdim hΦ hN y (horth y hy)).symm
  rw [(leviCivitaConnection I M).curvatureTensor_apply_of_contMDiffOn y hU hy he₁ he₂ he₂,
    CovariantDerivative.curvatureOperator_apply] at hK
  let ω₁ := frameConn I e₁ e₂ e₁
  let ω₂ := frameConn I e₁ e₂ e₂
  have hω₁ : ContMDiffOn I 𝓘(ℝ) ∞ ω₁ U := contMDiffOn_frameConn hU he₁ he₂ he₁
  have hω₂ : ContMDiffOn I 𝓘(ℝ) ∞ ω₂ U := contMDiffOn_frameConn hU he₁ he₂ he₂
  have hd22 := covariantDerivative_smul_of_eventuallyEq hU hω₂.neg he₁ (fun z hz ↦ by
    simpa [ω₂, frameConn_apply, neg_smul] using
      leviCivitaConnection_orthonormal_frame_snd hdim hU he₁ he₂ horth hz (e₂ z)) hy (e₁ y)
  have hd21 := covariantDerivative_smul_of_eventuallyEq hU hω₁.neg he₁ (fun z hz ↦ by
    simpa [ω₁, frameConn_apply, neg_smul] using
      leviCivitaConnection_orthonormal_frame_snd hdim hU he₁ he₂ horth hz (e₁ z)) hy (e₂ y)
  have hd11 := leviCivitaConnection_orthonormal_frame_fst hdim hU he₁ horth hy (e₁ y)
  have hd12 := leviCivitaConnection_orthonormal_frame_fst hdim hU he₁ horth hy (e₂ y)
  have hbr : leviCivitaConnection I M e₂ y (mlieBracket I e₁ e₂ y) =
      ((ω₁ y) ^ 2 + (ω₂ y) ^ 2) • e₁ y := by
    rw [mlieBracket_orthonormal_frame hdim hU he₁ he₂ horth hy, map_sub, map_smul, map_smul,
      leviCivitaConnection_orthonormal_frame_snd hdim hU he₁ he₂ horth hy (e₁ y),
      leviCivitaConnection_orthonormal_frame_snd hdim hU he₁ he₂ horth hy (e₂ y)]
    simp only [ω₁, ω₂, frameConn_apply, neg_smul, smul_neg]
    module
  have h11 : inner ℝ (e₁ y) (e₁ y) = 1 := by
    rw [real_inner_self_eq_norm_sq, show ‖e₁ y‖ = 1 by simpa using (horth y hy).1 0, one_pow]
  have h21 : inner ℝ (e₂ y) (e₁ y) = 0 := by
    simpa using (horth y hy).2 (by decide : (1 : Fin 2) ≠ 0)
  rw [hd22, hd21, hd11, hd12, hbr, inner_sub_left, inner_sub_left] at hK
  simp only [inner_add_left, real_inner_smul_left, h11, h21, mul_one, mul_zero, zero_add] at hK
  have hnω₂ : mvfderiv I (fun x ↦ -ω₂ x) y (e₁ y) = -frameDeriv I ω₂ e₁ y := by
    rw [show (fun x ↦ -ω₂ x) = -ω₂ from rfl, mvfderiv_neg, neg_apply, frameDeriv_apply]
  have hnω₁ : mvfderiv I (fun x ↦ -ω₁ x) y (e₂ y) = -frameDeriv I ω₁ e₂ y := by
    rw [show (fun x ↦ -ω₁ x) = -ω₁ from rfl, mvfderiv_neg, neg_apply, frameDeriv_apply]
  rw [hnω₂, hnω₁] at hK
  change surfaceGaussCurvature I Φ N y = _ at hK
  linarith

/-- **Principal-frame Gauss curvature equation**: away from umbilics (`κ₁ ≠ κ₂`), substituting the
Codazzi equations into the orthonormal-frame Gauss equation expresses `κ₁ * κ₂` purely in terms of
directional derivatives of `κ₁` and `κ₂` along the principal frame `(e₁, e₂)`. -/
theorem principal_frame_gaussCurvature (hdim : Module.finrank ℝ E = 2) {Φ N : M → F}
    (hΦ : IsHypersurfaceImmersion I 𝓘(ℝ, F) Φ) (hN : IsUnitNormalField I 𝓘(ℝ, F) Φ N)
    {U : Set M} (hU : IsOpen U) {e₁ e₂ : Π y : M, TangentSpace I y}
    (he₁ : CMDiff[U] ∞ (T% e₁)) (he₂ : CMDiff[U] ∞ (T% e₂))
    (horth : ∀ y ∈ U, Orthonormal ℝ ![e₁ y, e₂ y]) {κ₁ κ₂ : M → ℝ}
    (hκ₁ : ContMDiffOn I 𝓘(ℝ) ∞ κ₁ U) (hκ₂ : ContMDiffOn I 𝓘(ℝ) ∞ κ₂ U)
    (hne : ∀ z ∈ U, κ₁ z ≠ κ₂ z)
    (hS₁ : ∀ y ∈ U, surfaceShapeOp I Φ N y (e₁ y) = κ₁ y • e₁ y)
    (hS₂ : ∀ y ∈ U, surfaceShapeOp I Φ N y (e₂ y) = κ₂ y • e₂ y) {y : M} (hy : y ∈ U) :
    κ₁ y * κ₂ y =
      -frameDeriv I (fun z ↦ frameDeriv I κ₂ e₁ z / (κ₁ z - κ₂ z)) e₁ y +
        frameDeriv I (fun z ↦ frameDeriv I κ₁ e₂ z / (κ₁ z - κ₂ z)) e₂ y -
        ((frameDeriv I κ₂ e₁ y) ^ 2 + (frameDeriv I κ₁ e₂ y) ^ 2) / (κ₁ y - κ₂ y) ^ 2 := by
  have hK_prod : surfaceGaussCurvature I Φ N y = κ₁ y * κ₂ y := by
    rw [surfaceGaussCurvature_eq_of_orthonormal hdim Φ N y (horth y hy), hS₁ y hy, hS₂ y hy]
    simp only [real_inner_smul_left, real_inner_self_eq_norm_sq,
      show ‖e₁ y‖ = 1 by simpa using (horth y hy).1 0,
      show ‖e₂ y‖ = 1 by simpa using (horth y hy).1 1,
      show inner ℝ (e₁ y) (e₂ y) = 0 by simpa using (horth y hy).2 (by decide : (0 : Fin 2) ≠ 1)]
    norm_num
  have hω₁_ev : frameConn I e₁ e₂ e₁ =ᶠ[𝓝 y] fun z ↦ frameDeriv I κ₁ e₂ z / (κ₁ z - κ₂ z) := by
    filter_upwards [hU.mem_nhds hy] with z hz
    have hcod := principal_frame_codazzi_fst hdim hΦ hN hU he₁ he₂ horth hκ₁ hκ₂ hS₁ hS₂ hz
    have hsub : κ₁ z - κ₂ z ≠ 0 := sub_ne_zero.mpr (hne z hz)
    field_simp; linarith
  have hω₂_ev : frameConn I e₁ e₂ e₂ =ᶠ[𝓝 y] fun z ↦ frameDeriv I κ₂ e₁ z / (κ₁ z - κ₂ z) := by
    filter_upwards [hU.mem_nhds hy] with z hz
    have hcod := principal_frame_codazzi_snd hdim hΦ hN hU he₁ he₂ horth hκ₁ hκ₂ hS₁ hS₂ hz
    have hsub : κ₁ z - κ₂ z ≠ 0 := sub_ne_zero.mpr (hne z hz)
    field_simp; linarith
  have hG := orthonormal_frame_gaussCurvature hdim hΦ hN hU he₁ he₂ horth hy
  rw [← hK_prod, hG, frameDeriv_congr_of_eventuallyEq e₁ hω₂_ev,
    frameDeriv_congr_of_eventuallyEq e₂ hω₁_ev, hω₁_ev.self_of_nhds, hω₂_ev.self_of_nhds]
  have hsub : κ₁ y - κ₂ y ≠ 0 := sub_ne_zero.mpr (hne y hy)
  field_simp
  ring

end SurfaceEquations
end ConnectionAndCurvature

/-! ### 3. Connected open constancy and polynomial-root avoidance lemmas -/
section ConstancyAndRoots

/-- A differentiable map on a connected open set of a `2`-dimensional Riemannian manifold whose
directional derivatives along a pointwise orthonormal frame vanish everywhere is constant on `U`. -/
theorem eqOn_const_of_frameDeriv_eq_zero
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (hdim : Module.finrank ℝ E = 2) {U : Set M} (hU : IsOpen U) (hUc : IsPreconnected U)
    {e₁ e₂ : Π y : M, TangentSpace I y} (horth : ∀ y ∈ U, Orthonormal ℝ ![e₁ y, e₂ y])
    {f : M → G} (hf : MDifferentiableOn I 𝓘(ℝ, G) f U)
    (hzero : ∀ y ∈ U, frameDeriv I f e₁ y = 0 ∧ frameDeriv I f e₂ y = 0) :
    ∀ x ∈ U, ∀ y ∈ U, f x = f y := by
  have hmf : ∀ y ∈ U, mfderiv I 𝓘(ℝ, G) f y = 0 := fun y hy ↦ by
    refine TauCeti.mvfderiv_eq_zero_iff.mp (ContinuousLinearMap.ext fun v ↦ ?_)
    have hT : Module.finrank ℝ (TangentSpace I y) = 2 := by
      rw [TauCeti.finrank_tangentSpace, hdim]
    rw [orthonormal_two_repr hT (horth y hy) v, map_add, map_smul, map_smul,
      ← frameDeriv_apply, ← frameDeriv_apply, (hzero y hy).1, (hzero y hy).2]
    simp
  have hev : ∀ y ∈ U, ∀ᶠ z in 𝓝[U] y, f y = f z := fun y hy ↦
    ((hf.eventuallyEq_const_of_mfderiv_eq_zero hU hmf hy).filter_mono
      nhdsWithin_le_nhds).mono fun _ hz ↦ hz.symm
  exact fun x hx y hy ↦ hUc.induction₂ (fun a b ↦ f a = f b) hev
    (fun _ _ _ _ _ _ h₁ h₂ ↦ h₁.trans h₂) (fun _ _ _ _ h ↦ h.symm) hx hy

/-- A continuous real-valued function on a preconnected set taking values in the zero locus of a
nonzero real polynomial is constant on that set. -/
theorem eqOn_const_of_polynomial_roots
    {M : Type*} [TopologicalSpace M] {U : Set M} (hUc : IsPreconnected U)
    {f : M → ℝ} (hf : ContinuousOn f U) {P : Polynomial ℝ} (hP : P ≠ 0)
    (hroot : ∀ y ∈ U, P.eval (f y) = 0) : ∀ x ∈ U, ∀ y ∈ U, f x = f y := by
  let S : Set ℝ := {r : ℝ | P.IsRoot r}
  have hS : S.Finite := P.finite_setOfPred_isRoot hP
  have himg : IsPreconnected (f '' U) := hUc.image f hf
  have himgS : f '' U ⊆ S := by
    rintro _ ⟨y, hy, rfl⟩; exact hroot y hy
  intro x hx y hy
  have hsub := (isPreconnected_iff_subset_of_disjoint_closed.mp himg) {f x} (S \ {f x})
    isClosed_singleton (hS.subset Set.sdiff_subset).isClosed
    (himgS.trans fun r hr ↦ by by_cases h : r = f x <;> simp [h, hr])
    (by ext r; simp)
  rcases hsub with h | h
  · exact (h ⟨y, hy, rfl⟩).symm
  · exact False.elim ((h ⟨x, hx, rfl⟩).2 rfl)

/-- If a differentiable real-valued function on an open set `U` has nonvanishing differential at
`x₀ ∈ U` and `P` is a nonzero real polynomial, then every open neighborhood `V ⊆ U` of `x₀`
contains a point `y ∈ V` where both `P.eval (f y) ≠ 0` and `mvfderiv I f y ≠ 0`. -/
theorem exists_mem_polynomial_eval_ne_zero_of_mvfderiv_ne_zero
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
    {U V : Set M} {x₀ : M} {f : M → ℝ} (hf : MDifferentiableOn I 𝓘(ℝ) f U)
    (hf0 : mvfderiv I f x₀ ≠ 0) {P : Polynomial ℝ} (hP : P ≠ 0)
    (hV : IsOpen V) (hx₀ : x₀ ∈ V) (hVU : V ⊆ U) :
    ∃ y ∈ V, P.eval (f y) ≠ 0 ∧ mvfderiv I f y ≠ 0 := by
  let e := extChartAt I x₀
  have hT : e.target ∩ e.symm ⁻¹' V ∈ 𝓝[Set.range I] e x₀ :=
    Filter.inter_mem (extChartAt_target_mem_nhdsWithin x₀)
      ((continuousAt_extChartAt_symm x₀).continuousWithinAt.preimage_mem_nhdsWithin
        (hV.mem_nhds (by simpa [e] using hx₀)))
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhdsWithin_iff.mp hT
  let B : Set E := Set.range I ∩ Metric.ball (e x₀) r
  let W : Set M := e.source ∩ e ⁻¹' Metric.ball (e x₀) r
  have hW_open : IsOpen W :=
    (continuousOn_extChartAt x₀).isOpen_inter_preimage (isOpen_extChartAt_source x₀)
      Metric.isOpen_ball
  have hx₀W : x₀ ∈ W := ⟨mem_extChartAt_source x₀, Metric.mem_ball_self hr⟩
  have hB_sub : B ⊆ e.target ∩ e.symm ⁻¹' V := fun u hu ↦ hball ⟨hu.2, hu.1⟩
  have hW_eq : W = e.symm '' B := by
    ext y; constructor
    · rintro ⟨hys, hyb⟩
      refine ⟨e y, ⟨extChartAt_target_subset_range x₀ (e.map_source hys), hyb⟩,
        e.left_inv hys⟩
    · rintro ⟨u, hu, rfl⟩
      have hut : u ∈ e.target := (hB_sub hu).1
      exact ⟨e.map_target hut, by simpa [e.right_inv hut] using hu.2⟩
  have hW_pre : IsPreconnected W := by
    rw [hW_eq]
    exact (I.convex_range.inter (convex_ball _ _)).isPreconnected.image e.symm
      ((continuousOn_extChartAt_symm x₀).mono (hB_sub.trans Set.inter_subset_left))
  have hWV : W ⊆ V := by
    rw [hW_eq]; rintro _ ⟨u, hu, rfl⟩; exact (hB_sub hu).2
  have hWU : W ⊆ U := hWV.trans hVU
  by_contra hcontra
  push Not at hcontra
  have hconstW : ∀ y ∈ W, f y = f x₀ := by
    by_cases hall : ∀ y ∈ W, P.eval (f y) = 0
    · exact fun y hy ↦ eqOn_const_of_polynomial_roots hW_pre (hf.continuousOn.mono hWU) hP hall
        y hy x₀ hx₀W
    · push Not at hall
      obtain ⟨y₁, hy₁W, hy₁P⟩ := hall
      let K : Set M := {y ∈ W | f y = f y₁}
      let K' : Set M := {y ∈ W | f y ≠ f y₁}
      let O : Set M := {y ∈ W | P.eval (f y) ≠ 0}
      have hO_open : IsOpen O := by
        have hc : ContinuousOn (fun y ↦ P.eval (f y)) W :=
          P.continuous.comp_continuousOn (hf.continuousOn.mono hWU)
        exact hc.isOpen_inter_preimage hW_open isOpen_compl_singleton
      have hOU : O ⊆ U := fun z (hz : z ∈ W ∧ P.eval (f z) ≠ 0) ↦ hWU hz.1
      have hK_open : IsOpen K := by
        rw [isOpen_iff_mem_nhds]
        rintro y ⟨hyW, hyf⟩
        have hyO : y ∈ O := ⟨hyW, by simpa [hyf] using hy₁P⟩
        have hmf : ∀ z ∈ O, mfderiv I 𝓘(ℝ) f z = 0 := fun z (hz : z ∈ W ∧ P.eval (f z) ≠ 0) ↦
          TauCeti.mvfderiv_eq_zero_iff.mp (hcontra z (hWV hz.1) hz.2)
        have hev := (hf.mono hOU).eventuallyEq_const_of_mfderiv_eq_zero hO_open hmf hyO
        filter_upwards [hW_open.mem_nhds hyW, hev] with z hzW hzf
        exact ⟨hzW, hzf.trans hyf⟩
      have hK'_open : IsOpen K' :=
        (hf.continuousOn.mono hWU).isOpen_inter_preimage hW_open
          (isClosed_singleton (x := f y₁)).isOpen_compl
      have hsub := isPreconnected_iff_subset_of_disjoint.mp hW_pre K K' hK_open hK'_open
        (fun z hz ↦ by by_cases h : f z = f y₁ <;> [exact Or.inl ⟨hz, h⟩; exact Or.inr ⟨hz, h⟩])
        (Set.eq_empty_of_forall_notMem fun z hz ↦ by
          simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, K, K'] at hz
          exact hz.2.2.2 hz.2.1.2)
      have hWK : W ⊆ K := hsub.resolve_right fun h ↦ (h hy₁W).2 rfl
      exact fun y hy ↦ (hWK hy).2.trans (hWK hx₀W).2.symm
  have hev0 : f =ᶠ[𝓝 x₀] fun _ ↦ f x₀ :=
    Filter.eventually_of_mem (hW_open.mem_nhds hx₀W) hconstW
  exact hf0 (by rw [hev0.mvfderiv_eq, mvfderiv_const])

end ConstancyAndRoots

/-! ### 4. Euclidean-plane orthonormal frame witness -/
section Witnesses
local notation "Euc[" d "]" => EuclideanSpace ℝ (Fin d)

/-- On the coordinate plane `Euc[2] → Euc[3]` with constant coordinate orthonormal frame
`e₁ ≡ (1, 0)`, `e₂ ≡ (0, 1)`, the connection `1`-form vanishes identically. -/
theorem frameConn_plane_const (X : Π y : Euc[2], TangentSpace 𝓘(ℝ, Euc[2]) y) (y : Euc[2]) :
    frameConn 𝓘(ℝ, Euc[2]) (fun _ ↦ !₂[(1 : ℝ), 0]) (fun _ ↦ !₂[(0 : ℝ), 1]) X y = 0 := by
  let V : Π z : Euc[2], TangentSpace 𝓘(ℝ, Euc[2]) z := fun _ ↦ !₂[(1 : ℝ), 0]
  let W : Π z : Euc[2], TangentSpace 𝓘(ℝ, Euc[2]) z := fun _ ↦ !₂[(0 : ℝ), 1]
  change frameConn 𝓘(ℝ, Euc[2]) V W X y = 0
  have h0 := TauCeti.Manifold.leviCivitaConnection_eq_fderiv_model_space (F := Euc[2]) (V := V)
    (x := y) (differentiableAt_const _) (tangentSpaceCastModel 𝓘(ℝ, Euc[2]) y (X y))
  have hfd : fderiv ℝ V y = 0 := (hasFDerivAt_const (!₂[(1 : ℝ), 0] : Euc[2]) y).fderiv
  simp only [hfd, zero_apply, ContinuousLinearEquiv.symm_apply_apply] at h0
  have h1 : leviCivitaConnection 𝓘(ℝ, Euc[2]) Euc[2] V y (X y) = 0 :=
    (tangentSpaceCastModel 𝓘(ℝ, Euc[2]) y).injective (by simpa using h0)
  rw [frameConn_apply, h1, inner_zero_left]

/-- Verification of `orthonormal_frame_gaussCurvature` on the Euclidean coordinate plane. -/
theorem orthonormal_frame_gaussCurvature_plane (y : Euc[2]) :
    surfaceGaussCurvature 𝓘(ℝ, Euc[2])
      (fun u : Euc[2] ↦ (!₂[u 0, u 1, 0] : Euc[3])) (fun _ ↦ !₂[0, 0, 1]) y =
      -frameDeriv 𝓘(ℝ, Euc[2])
          (frameConn 𝓘(ℝ, Euc[2]) (fun _ ↦ !₂[(1 : ℝ), 0]) (fun _ ↦ !₂[(0 : ℝ), 1])
            (fun _ ↦ !₂[(0 : ℝ), 1])) (fun _ ↦ !₂[(1 : ℝ), 0]) y +
        frameDeriv 𝓘(ℝ, Euc[2])
          (frameConn 𝓘(ℝ, Euc[2]) (fun _ ↦ !₂[(1 : ℝ), 0]) (fun _ ↦ !₂[(0 : ℝ), 1])
            (fun _ ↦ !₂[(1 : ℝ), 0])) (fun _ ↦ !₂[(0 : ℝ), 1]) y -
        (frameConn 𝓘(ℝ, Euc[2]) (fun _ ↦ !₂[(1 : ℝ), 0]) (fun _ ↦ !₂[(0 : ℝ), 1])
          (fun _ ↦ !₂[(1 : ℝ), 0]) y) ^ 2 -
        (frameConn 𝓘(ℝ, Euc[2]) (fun _ ↦ !₂[(1 : ℝ), 0]) (fun _ ↦ !₂[(0 : ℝ), 1])
          (fun _ ↦ !₂[(0 : ℝ), 1]) y) ^ 2 := by
  have hdim : Module.finrank ℝ Euc[2] = 2 := finrank_euclideanSpace_fin
  let e₁ : Π z : Euc[2], TangentSpace 𝓘(ℝ, Euc[2]) z := fun _ ↦ !₂[(1 : ℝ), 0]
  let e₂ : Π z : Euc[2], TangentSpace 𝓘(ℝ, Euc[2]) z := fun _ ↦ !₂[(0 : ℝ), 1]
  have he₁ : CMDiff[Set.univ] ∞ (T% e₁) :=
    (contMDiff_tangentBundleModelSpaceHomeomorph_symm_prodMk_const 𝓘(ℝ, Euc[2])
      (!₂[(1 : ℝ), 0] : Euc[2]) ∞).contMDiffOn
  have he₂ : CMDiff[Set.univ] ∞ (T% e₂) :=
    (contMDiff_tangentBundleModelSpaceHomeomorph_symm_prodMk_const 𝓘(ℝ, Euc[2])
      (!₂[(0 : ℝ), 1] : Euc[2]) ∞).contMDiffOn
  have horth : ∀ z ∈ (Set.univ : Set Euc[2]), Orthonormal ℝ ![e₁ z, e₂ z] := fun z _ ↦ by
    have h1 : ‖e₁ z‖ = 1 := by
      rw [norm_tangentSpace_vectorSpace, NormedSpace.fromTangentSpace_apply]
      simp [e₁, EuclideanSpace.norm_eq, Fin.sum_univ_two]
    have h2 : ‖e₂ z‖ = 1 := by
      rw [norm_tangentSpace_vectorSpace, NormedSpace.fromTangentSpace_apply]
      simp [e₂, EuclideanSpace.norm_eq, Fin.sum_univ_two]
    have h12 : inner ℝ (e₁ z) (e₂ z) = 0 := by
      have hadd : ‖e₁ z + e₂ z‖ ^ 2 = 2 := by
        rw [norm_tangentSpace_vectorSpace, map_add, NormedSpace.fromTangentSpace_apply,
          NormedSpace.fromTangentSpace_apply]
        simp [e₁, e₂, EuclideanSpace.norm_eq, Fin.sum_univ_two]
        norm_num
      have hsq := norm_add_sq_real (e₁ z) (e₂ z)
      rw [h1, h2, hadd] at hsq
      linarith
    refine ⟨fun i ↦ ?_, fun i j hij ↦ ?_⟩
    · fin_cases i <;> [exact h1; exact h2]
    · fin_cases i <;> fin_cases j
      · exact (hij rfl).elim
      · exact h12
      · rw [real_inner_comm]; exact h12
      · exact (hij rfl).elim
  exact orthonormal_frame_gaussCurvature hdim isHypersurfaceImmersion_plane
    isUnitNormalField_plane isOpen_univ he₁ he₂ horth (Set.mem_univ y)

end Witnesses
end RiemannianSurface
end
