module

public import Mathlib.Geometry.Manifold.Submersion
public import Mathlib.Geometry.Manifold.VectorBundle.Tangent
public import Mathlib.Geometry.Manifold.VectorField.LieBracket
public import TauCeti.Geometry.Manifold.ContMDiff.Defs

import Mathlib.Analysis.Calculus.FDeriv.Bilinear
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Prod
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Geometry.Manifold.VectorField.LieBracket
import TauCeti.Geometry.Manifold.VectorField.Regularity
import TauCeti.Geometry.Manifold.VectorField.Related

/-!
# Metric-Free Ehresmann Connections, Horizontal Splitting, and Curvature on Smooth Manifolds

Given a smooth map `p : M → B` between smooth real manifolds, an **Ehresmann connection** specifies
a smooth right-inverse horizontal-lift operator `lift x : T_{p(x)} B →L[ℝ] T_x M` splitting each
tangent space `T_x M` into the vertical kernel `V_x = ker(dp_x)` and its horizontal image
`H_x = range(lift_x)` without requiring any auxiliary Riemannian metric:

1. **Vertical and horizontal tangent splitting**: `Manifold.verticalSubmodule`,
   `Manifold.EhresmannConnection`, `Manifold.EhresmannConnection.horizontalSubmodule`, continuous
   idempotent projections `horizontalProj` and `verticalProj`, and the direct-sum decomposition
   `isCompl_vertical_horizontal : IsCompl (verticalSubmodule IM JB p x) (C.horizontalSubmodule x)`.
2. **Projectability of horizontal Lie brackets and Ehresmann curvature**: horizontal lifts
   `C.horizontalLiftField X` are `p`-related to `X`, so `[X^H, Y^H]_x` projects under `dp_x` to
   `[X, Y]_{p(x)}` (`mfderiv_mlieBracket_horizontalLiftField`). Defining the vertical curvature
   operator `C.curvature X Y x = C.verticalProj x ([X^H, Y^H]_x)`, we establish skew-symmetry,
   verticality, the exact decomposition `[X^H, Y^H]_x = [X, Y]^H_x + C.curvature X Y x`, and the
   Frobenius-type horizontal integrability criterion: `[X^H, Y^H]_x ∈ H_x ↔ C.curvature X Y x = 0`
   (`IsFlat`).
3. **Flat and non-flat model connections**:
   - The canonical product connection `EhresmannConnection.prodFst` on `EB × EF → EB` has
     identically zero curvature (`isFlat_prodFst`).
   - The three-dimensional Heisenberg / contact connection `Manifold.heisenbergEhresmannConnection`
     on `(ℝ × ℝ) × ℝ → ℝ × ℝ` with horizontal lift `(u, v) ↦ ((u, v), x v)` has nonzero vertical
     curvature `((0, 0), 1)` on the coordinate frame (`not_isFlat_heisenbergEhresmannConnection`).

## Main declarations

* `Manifold.verticalSubmodule`, `Manifold.EhresmannConnection`,
  `Manifold.EhresmannConnection.horizontalSubmodule`,
  `Manifold.EhresmannConnection.horizontalProj`, `Manifold.EhresmannConnection.verticalProj`,
  `Manifold.EhresmannConnection.isCompl_vertical_horizontal`: Ehresmann horizontal-vertical tangent
  splitting.
* `Manifold.EhresmannConnection.horizontalLiftField`,
  `Manifold.EhresmannConnection.mfderiv_mlieBracket_horizontalLiftField`,
  `Manifold.EhresmannConnection.curvature`,
  `Manifold.EhresmannConnection.mlieBracket_horizontalLiftField_decomp`,
  `Manifold.EhresmannConnection.mlieBracket_horizontalLiftField_mem_horizontal_iff`,
  `Manifold.EhresmannConnection.IsFlat`: horizontal lifts, curvature, and flatness criterion.
* `Manifold.EhresmannConnection.prodFst`, `Manifold.EhresmannConnection.isFlat_prodFst`,
  `Manifold.heisenbergEhresmannConnection`,
  `Manifold.curvature_heisenbergEhresmannConnection_basis`,
  `Manifold.not_isFlat_heisenbergEhresmannConnection`: flat product and non-flat Heisenberg
  witnesses.
-/

public section

open Bundle Filter Function Manifold VectorField
open scoped ContDiff Manifold Topology

namespace Manifold

universe uM uB

/-! ### 1. Vertical kernel, Ehresmann connections, and horizontal-vertical splitting -/

section GeneralManifold

variable {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM]
variable {HM : Type*} [TopologicalSpace HM] (IM : ModelWithCorners ℝ EM HM)
variable {M : Type uM} [TopologicalSpace M] [ChartedSpace HM M]
variable {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB]
variable {HB : Type*} [TopologicalSpace HB] (JB : ModelWithCorners ℝ EB HB)
variable {B : Type uB} [TopologicalSpace B] [ChartedSpace HB B]

/-- The **vertical tangent submodule** `V_x = ker(dp_x) ≤ T_x M` of a map `p : M → B` at `x`. -/
noncomputable def verticalSubmodule (p : M → B) (x : M) : Submodule ℝ (TangentSpace IM x) :=
  LinearMap.ker (mfderiv IM JB p x : TangentSpace IM x →ₗ[ℝ] TangentSpace JB (p x))

@[simp, grind =]
theorem mem_verticalSubmodule {p : M → B} {x : M} {v : TangentSpace IM x} :
    v ∈ verticalSubmodule IM JB p x ↔ mfderiv IM JB p x v = 0 := by
  rfl

variable [IsManifold IM 1 M] [IsManifold JB 1 B]

/-- A **metric-free Ehresmann connection** on a smooth map `p : M → B`: a family of continuous
`ℝ`-linear horizontal-lift operators `lift x : T_{p(x)} B →L[ℝ] T_x M` splitting `mfderiv IM JB p x`
and lifting differentiable vector fields on `B` to differentiable vector fields on `M`. -/
structure EhresmannConnection (p : M → B) where
  /-- Smoothness (`C^∞`) of the projection `p : M → B`. -/
  contMDiff_proj : ContMDiff IM JB ∞ p
  /-- Pointwise continuous linear horizontal lift `T_{p(x)} B →L[ℝ] T_x M`. -/
  lift : ∀ x : M, TangentSpace JB (p x) →L[ℝ] TangentSpace IM x
  /-- Right-inverse splitting condition `dp_x (lift_x u) = u`. -/
  mfderiv_lift : ∀ (x : M) (u : TangentSpace JB (p x)), mfderiv IM JB p x (lift x u) = u
  /-- Differentiable base vector fields lift to differentiable vector fields on `M`. -/
  mdiff_horizontalLift :
    ∀ {X : ∀ b : B, TangentSpace JB b} {x : M},
      MDifferentiableAt JB JB.tangent (T% X) (p x) →
        MDifferentiableAt IM IM.tangent (T% (fun y ↦ lift y (X (p y)))) x

namespace EhresmannConnection

variable {IM JB} {p : M → B} (C : EhresmannConnection IM JB p)

/-- The **horizontal tangent submodule** `H_x = range(lift_x) ≤ T_x M` at `x : M`. -/
noncomputable def horizontalSubmodule (x : M) : Submodule ℝ (TangentSpace IM x) :=
  LinearMap.range (C.lift x : TangentSpace JB (p x) →ₗ[ℝ] TangentSpace IM x)

@[simp, grind =]
theorem mem_horizontalSubmodule {x : M} {v : TangentSpace IM x} :
    v ∈ C.horizontalSubmodule x ↔ ∃ u : TangentSpace JB (p x), C.lift x u = v := by
  rfl

/-- Continuous linear **horizontal projection** `P^H_x = lift_x ∘ dp_x : T_x M →L[ℝ] T_x M`. -/
noncomputable def horizontalProj (x : M) : TangentSpace IM x →L[ℝ] TangentSpace IM x :=
  (C.lift x).comp (mfderiv IM JB p x)

@[simp, grind =]
theorem horizontalProj_apply (x : M) (v : TangentSpace IM x) :
    C.horizontalProj x v = C.lift x (mfderiv IM JB p x v) := by
  rfl

/-- Continuous linear **vertical projection** `P^V_x = id - P^H_x : T_x M →L[ℝ] T_x M`. -/
noncomputable def verticalProj (x : M) : TangentSpace IM x →L[ℝ] TangentSpace IM x :=
  ContinuousLinearMap.id ℝ (TangentSpace IM x) - C.horizontalProj x

@[simp, grind =]
theorem verticalProj_apply (x : M) (v : TangentSpace IM x) :
    C.verticalProj x v = v - C.lift x (mfderiv IM JB p x v) := by
  rfl

theorem horizontalProj_lift (x : M) (u : TangentSpace JB (p x)) :
    C.horizontalProj x (C.lift x u) = C.lift x u := by
  rw [horizontalProj_apply, C.mfderiv_lift]

theorem verticalProj_lift (x : M) (u : TangentSpace JB (p x)) :
    C.verticalProj x (C.lift x u) = 0 := by
  rw [verticalProj_apply, C.mfderiv_lift, sub_self]

/-- Idempotence `(P^H_x)² = P^H_x` of the horizontal projection. -/
theorem horizontalProj_idem (x : M) (v : TangentSpace IM x) :
    C.horizontalProj x (C.horizontalProj x v) = C.horizontalProj x v := by
  rw [horizontalProj_apply, horizontalProj_apply, C.mfderiv_lift]

theorem mfderiv_verticalProj (x : M) (v : TangentSpace IM x) :
    mfderiv IM JB p x (C.verticalProj x v) = 0 := by
  rw [verticalProj_apply, map_sub, C.mfderiv_lift, sub_self]

/-- Every vertically projected vector lies in `verticalSubmodule`. -/
theorem verticalProj_mem_verticalSubmodule (x : M) (v : TangentSpace IM x) :
    C.verticalProj x v ∈ verticalSubmodule IM JB p x :=
  C.mfderiv_verticalProj x v

/-- Every horizontally projected vector lies in `horizontalSubmodule`. -/
theorem horizontalProj_mem_horizontalSubmodule (x : M) (v : TangentSpace IM x) :
    C.horizontalProj x v ∈ C.horizontalSubmodule x :=
  ⟨mfderiv IM JB p x v, rfl⟩

/-- Idempotence `(P^V_x)² = P^V_x` of the vertical projection. -/
theorem verticalProj_idem (x : M) (v : TangentSpace IM x) :
    C.verticalProj x (C.verticalProj x v) = C.verticalProj x v := by
  rw [verticalProj_apply, C.mfderiv_verticalProj, map_zero, sub_zero]

/-- Pointwise decomposition `v = P^H_x v + P^V_x v` on `T_x M`. -/
theorem horizontalProj_add_verticalProj (x : M) (v : TangentSpace IM x) :
    C.horizontalProj x v + C.verticalProj x v = v := by
  rw [add_comm, verticalProj_apply, horizontalProj_apply, sub_add_cancel]

theorem verticalProj_eq_self_iff {x : M} {v : TangentSpace IM x} :
    C.verticalProj x v = v ↔ v ∈ verticalSubmodule IM JB p x := by
  rw [verticalProj_apply, sub_eq_self, mem_verticalSubmodule]
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h, map_zero]⟩
  have hm := congrArg (mfderiv IM JB p x) h
  simpa [C.mfderiv_lift] using hm

theorem verticalProj_eq_zero_iff {x : M} {v : TangentSpace IM x} :
    C.verticalProj x v = 0 ↔ v ∈ C.horizontalSubmodule x := by
  rw [verticalProj_apply, sub_eq_zero, mem_horizontalSubmodule]
  exact ⟨fun h ↦ ⟨mfderiv IM JB p x v, h.symm⟩, fun ⟨u, hu⟩ ↦ by rw [← hu, C.mfderiv_lift]⟩

/-- **Ehresmann tangent splitting (`T_x M = V_x ⊕ H_x`).** At every point `x : M`, the vertical
kernel `verticalSubmodule IM JB p x` and the horizontal range `C.horizontalSubmodule x` are
complementary submodules of `T_x M`. -/
theorem isCompl_vertical_horizontal (x : M) :
    IsCompl (verticalSubmodule IM JB p x) (C.horizontalSubmodule x) := by
  refine IsCompl.of_eq ?_ ?_
  · ext v
    simp only [Submodule.mem_inf, mem_verticalSubmodule, mem_horizontalSubmodule,
      Submodule.mem_bot]
    refine ⟨fun ⟨hv, u, hu⟩ ↦ ?_, fun hv ↦ ?_⟩
    · subst hu
      rw [C.mfderiv_lift] at hv
      rw [hv, map_zero]
    · subst hv
      exact ⟨map_zero _, 0, map_zero _⟩
  · ext v
    simp only [Submodule.mem_sup, Submodule.mem_top, iff_true]
    exact ⟨C.verticalProj x v, C.verticalProj_mem_verticalSubmodule x v,
      C.horizontalProj x v, C.horizontalProj_mem_horizontalSubmodule x v,
      by rw [add_comm, C.horizontalProj_add_verticalProj]⟩

/-! ### 2. Horizontal lifts of vector fields, Ehresmann curvature, and flatness -/

/-- The **horizontal lift** `X^H(x) = lift_x (X(p(x)))` of a base vector field `X` on `B`. -/
noncomputable def horizontalLiftField (X : ∀ b : B, TangentSpace JB b) (x : M) :
    TangentSpace IM x :=
  C.lift x (X (p x))

@[simp, grind =]
theorem horizontalLiftField_apply (X : ∀ b : B, TangentSpace JB b) (x : M) :
    C.horizontalLiftField X x = C.lift x (X (p x)) := by
  rfl

/-- Every horizontal lift `X^H` is `p`-related to `X`: `dp_x (X^H_x) = X_{p(x)}`. -/
theorem mfderiv_horizontalLiftField (X : ∀ b : B, TangentSpace JB b) (x : M) :
    mfderiv IM JB p x (C.horizontalLiftField X x) = X (p x) :=
  C.mfderiv_lift x (X (p x))

/-- **Projectability of horizontal Lie brackets.** For differentiable base vector fields `X, Y`,
the Lie bracket `[X^H, Y^H]_x` of their horizontal lifts projects under `dp_x` to `[X, Y]_{p(x)}`.
-/
theorem mfderiv_mlieBracket_horizontalLiftField
    [CompleteSpace EM] [CompleteSpace EB]
    [IsManifold IM (minSmoothness ℝ 2) M] [IsManifold JB (minSmoothness ℝ 2) B]
    {X Y : ∀ b : B, TangentSpace JB b} {x : M}
    (hX : MDifferentiableAt JB JB.tangent (T% X) (p x))
    (hY : MDifferentiableAt JB JB.tangent (T% Y) (p x)) :
    mfderiv IM JB p x
        (mlieBracket IM (C.horizontalLiftField X) (C.horizontalLiftField Y) x) =
      mlieBracket JB X Y (p x) :=
  TauCeti.mfderiv_mlieBracket_of_eventually_related
    (C.contMDiff_proj x) (by simp)
    (C.mdiff_horizontalLift hX) (C.mdiff_horizontalLift hY)
    hX hY
    (Eventually.of_forall fun y ↦ C.mfderiv_lift y (X (p y)))
    (Eventually.of_forall fun y ↦ C.mfderiv_lift y (Y (p y)))

/-- The **Ehresmann curvature** `Ω_C(X, Y)_x = P^V_x ([X^H, Y^H]_x)` measuring the vertical failure
of horizontal lifts to close under the manifold Lie bracket. -/
noncomputable def curvature (X Y : ∀ b : B, TangentSpace JB b) (x : M) : TangentSpace IM x :=
  C.verticalProj x (mlieBracket IM (C.horizontalLiftField X) (C.horizontalLiftField Y) x)

@[simp, grind =]
theorem curvature_apply (X Y : ∀ b : B, TangentSpace JB b) (x : M) :
    C.curvature X Y x =
      C.verticalProj x (mlieBracket IM (C.horizontalLiftField X) (C.horizontalLiftField Y) x) := by
  rfl

/-- `C.curvature X Y x` always takes values in the vertical kernel `verticalSubmodule`. -/
theorem curvature_mem_verticalSubmodule (X Y : ∀ b : B, TangentSpace JB b) (x : M) :
    C.curvature X Y x ∈ verticalSubmodule IM JB p x :=
  C.verticalProj_mem_verticalSubmodule x _

/-- Skew-symmetry `Ω_C(X, Y)_x = -Ω_C(Y, X)_x` of the Ehresmann curvature. -/
theorem curvature_swap (X Y : ∀ b : B, TangentSpace JB b) (x : M) :
    C.curvature X Y x = -C.curvature Y X x := by
  rw [curvature_apply, curvature_apply, mlieBracket_swap_apply, map_neg]

/-- Alternating property `Ω_C(X, X)_x = 0` of the Ehresmann curvature. -/
theorem curvature_self (X : ∀ b : B, TangentSpace JB b) (x : M) :
    C.curvature X X x = 0 := by
  simp [curvature_apply]

/-- **Horizontal-vertical decomposition of `[X^H, Y^H]`.** For differentiable base vector fields
`X, Y`, the Lie bracket of horizontal lifts decomposes into `[X, Y]^H_x + Ω_C(X, Y)_x`. -/
theorem mlieBracket_horizontalLiftField_decomp
    [CompleteSpace EM] [CompleteSpace EB]
    [IsManifold IM (minSmoothness ℝ 2) M] [IsManifold JB (minSmoothness ℝ 2) B]
    {X Y : ∀ b : B, TangentSpace JB b} {x : M}
    (hX : MDifferentiableAt JB JB.tangent (T% X) (p x))
    (hY : MDifferentiableAt JB JB.tangent (T% Y) (p x)) :
    mlieBracket IM (C.horizontalLiftField X) (C.horizontalLiftField Y) x =
      C.horizontalLiftField (mlieBracket JB X Y) x + C.curvature X Y x := by
  have hsum := C.horizontalProj_add_verticalProj x
    (mlieBracket IM (C.horizontalLiftField X) (C.horizontalLiftField Y) x)
  rw [horizontalProj_apply, C.mfderiv_mlieBracket_horizontalLiftField hX hY] at hsum
  exact hsum.symm

/-- **Horizontal integrability criterion.** For differentiable base vector fields `X, Y`, the
bracket `[X^H, Y^H]_x` lies in `H_x` if and only if `C.curvature X Y x = 0`. -/
theorem mlieBracket_horizontalLiftField_mem_horizontal_iff
    {X Y : ∀ b : B, TangentSpace JB b} {x : M} :
    mlieBracket IM (C.horizontalLiftField X) (C.horizontalLiftField Y) x ∈
        C.horizontalSubmodule x ↔
      C.curvature X Y x = 0 :=
  (C.verticalProj_eq_zero_iff).symm

/-- An Ehresmann connection `C` is **flat** (or **horizontally integrable**) if `Ω_C(X, Y)_x = 0`
for all points `x : M` and all base vector fields `X, Y` differentiable at `p x`. -/
def IsFlat : Prop :=
  ∀ (X Y : ∀ b : B, TangentSpace JB b) (x : M),
    MDifferentiableAt JB JB.tangent (T% X) (p x) →
      MDifferentiableAt JB JB.tangent (T% Y) (p x) → C.curvature X Y x = 0

end EhresmannConnection

end GeneralManifold

/-! ### 3. Flat product connection and non-flat 3D Heisenberg connection -/

section ModelWitnesses

/-- The canonical **flat product Ehresmann connection** on `Prod.fst : EB × EF → EB` with
horizontal lift `u ↦ (u, 0)`. -/
noncomputable def EhresmannConnection.prodFst
    (EB EF : Type*) [NormedAddCommGroup EB] [NormedSpace ℝ EB]
    [NormedAddCommGroup EF] [NormedSpace ℝ EF] :
    EhresmannConnection 𝓘(ℝ, EB × EF) 𝓘(ℝ, EB) (Prod.fst : EB × EF → EB) where
  contMDiff_proj := (ContinuousLinearMap.fst ℝ EB EF).contDiff.contMDiff
  lift x :=
    (NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm.toContinuousLinearMap.comp
      ((ContinuousLinearMap.inl ℝ EB EF).comp
        (NormedSpace.fromTangentSpace (𝕜 := ℝ) x.1).toContinuousLinearMap)
  mfderiv_lift x u := by
    have hfst : fderiv ℝ (Prod.fst : EB × EF → EB) x = ContinuousLinearMap.fst ℝ EB EF :=
      (ContinuousLinearMap.fst ℝ EB EF).fderiv
    rw [mfderiv_eq_fderiv, hfst]
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      ContinuousLinearEquiv.apply_symm_apply, ContinuousLinearMap.coe_fst',
      ContinuousLinearMap.inl_apply, ContinuousLinearEquiv.symm_apply_apply]
  mdiff_horizontalLift {X x} hX := by
    rw [TauCeti.mdifferentiableAt_vectorSpace_iff_differentiableAt] at hX ⊢
    change DifferentiableAt ℝ (fun y : EB × EF ↦ ((X y.1 : EB), (0 : EF))) x
    exact (hX.comp x differentiableAt_fst).prodMk (differentiableAt_const 0)

/-- The product Ehresmann connection `EhresmannConnection.prodFst` is flat for all normed spaces
`EB` and `EF`. -/
theorem EhresmannConnection.isFlat_prodFst
    (EB EF : Type*) [NormedAddCommGroup EB] [NormedSpace ℝ EB]
    [NormedAddCommGroup EF] [NormedSpace ℝ EF] :
    (EhresmannConnection.prodFst EB EF).IsFlat := by
  intro X Y x hX hY
  let C := EhresmannConnection.prodFst EB EF
  have hVX : DifferentiableAt ℝ (C.horizontalLiftField X : EB × EF → EB × EF) x :=
    TauCeti.mdifferentiableAt_vectorSpace_iff_differentiableAt.mp (C.mdiff_horizontalLift hX)
  have hVY : DifferentiableAt ℝ (C.horizontalLiftField Y : EB × EF → EB × EF) x :=
    TauCeti.mdifferentiableAt_vectorSpace_iff_differentiableAt.mp (C.mdiff_horizontalLift hY)
  let sndCLM : EB × EF →L[ℝ] EF := ContinuousLinearMap.snd ℝ EB EF
  have hsndX : sndCLM ∘ (C.horizontalLiftField X : EB × EF → EB × EF) = fun _ ↦ (0 : EF) := rfl
  have hsndY : sndCLM ∘ (C.horizontalLiftField Y : EB × EF → EB × EF) = fun _ ↦ (0 : EF) := rfl
  let vX : EB × EF := C.horizontalLiftField X x
  let vY : EB × EF := C.horizontalLiftField Y x
  have hfY_snd : sndCLM (fderiv ℝ (C.horizontalLiftField Y : EB × EF → EB × EF) x vX) = 0 := by
    have hcomp := (sndCLM.hasFDerivAt.comp x hVY.hasFDerivAt).fderiv
    have happ := DFunLike.congr_fun hcomp.symm vX
    rw [hsndY, fderiv_const_apply, ContinuousLinearMap.comp_apply, zero_apply] at happ
    exact happ
  have hfX_snd : sndCLM (fderiv ℝ (C.horizontalLiftField X : EB × EF → EB × EF) x vY) = 0 := by
    have hcomp := (sndCLM.hasFDerivAt.comp x hVX.hasFDerivAt).fderiv
    have happ := DFunLike.congr_fun hcomp.symm vY
    rw [hsndX, fderiv_const_apply, ContinuousLinearMap.comp_apply, zero_apply] at happ
    exact happ
  have hbr_snd :
      (VectorField.lieBracket ℝ (C.horizontalLiftField X : EB × EF → EB × EF)
        (C.horizontalLiftField Y : EB × EF → EB × EF) x).2 = 0 := by
    change sndCLM (fderiv ℝ (C.horizontalLiftField Y : EB × EF → EB × EF) x vX) -
      sndCLM (fderiv ℝ (C.horizontalLiftField X : EB × EF → EB × EF) x vY) = 0
    rw [hfY_snd, hfX_snd, sub_self]
  let w : TangentSpace 𝓘(ℝ, EB × EF) x :=
    mlieBracket 𝓘(ℝ, EB × EF) (C.horizontalLiftField X) (C.horizontalLiftField Y) x
  have hw_snd : (NormedSpace.fromTangentSpace (𝕜 := ℝ) x w).2 = 0 := by
    rw [NormedSpace.fromTangentSpace_apply]
    have hmlie : (w : EB × EF) =
        VectorField.lieBracket ℝ (C.horizontalLiftField X : EB × EF → EB × EF)
          (C.horizontalLiftField Y : EB × EF → EB × EF) x :=
      congrFun VectorField.mlieBracket_eq_lieBracket x
    rw [hmlie, hbr_snd]
  apply (NormedSpace.fromTangentSpace (𝕜 := ℝ) x).injective
  rw [map_zero, EhresmannConnection.curvature_apply, EhresmannConnection.verticalProj_apply,
    map_sub]
  have hfst : fderiv ℝ (Prod.fst : EB × EF → EB) x = ContinuousLinearMap.fst ℝ EB EF :=
    (ContinuousLinearMap.fst ℝ EB EF).fderiv
  have hlift : (NormedSpace.fromTangentSpace (𝕜 := ℝ) x)
      (C.lift x (mfderiv 𝓘(ℝ, EB × EF) 𝓘(ℝ, EB) (Prod.fst : EB × EF → EB) x w)) =
      ((NormedSpace.fromTangentSpace (𝕜 := ℝ) x w).1, (0 : EF)) := by
    simp only [C, EhresmannConnection.prodFst, mfderiv_eq_fderiv, hfst,
      ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      ContinuousLinearEquiv.apply_symm_apply, ContinuousLinearMap.inl_apply,
      ContinuousLinearMap.coe_fst']
  change (NormedSpace.fromTangentSpace (𝕜 := ℝ) x) w -
    (NormedSpace.fromTangentSpace (𝕜 := ℝ) x)
      (C.lift x (mfderiv 𝓘(ℝ, EB × EF) 𝓘(ℝ, EB) (Prod.fst : EB × EF → EB) x w)) = 0
  rw [hlift]
  ext
  · exact sub_self _
  · simp [hw_snd]

private noncomputable def heisenbergLiftCLM (p : (ℝ × ℝ) × ℝ) :
    (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) × ℝ :=
  (ContinuousLinearMap.id ℝ (ℝ × ℝ)).prod
    (p.1.1 • ContinuousLinearMap.snd ℝ ℝ ℝ)

/-- The **3D Heisenberg / contact Ehresmann connection** on `Prod.fst : (ℝ × ℝ) × ℝ → ℝ × ℝ`
whose horizontal lift at `((x, y), z)` sends `(u, v)` to `((u, v), x * v)` (annihilated by the
contact 1-form `dz - x dy`). -/
noncomputable def heisenbergEhresmannConnection :
    EhresmannConnection 𝓘(ℝ, (ℝ × ℝ) × ℝ) 𝓘(ℝ, ℝ × ℝ) (Prod.fst : (ℝ × ℝ) × ℝ → ℝ × ℝ) where
  contMDiff_proj := (ContinuousLinearMap.fst ℝ (ℝ × ℝ) ℝ).contDiff.contMDiff
  lift p :=
    (NormedSpace.fromTangentSpace (𝕜 := ℝ) p).symm.toContinuousLinearMap.comp
      ((heisenbergLiftCLM p).comp
        (NormedSpace.fromTangentSpace (𝕜 := ℝ) p.1).toContinuousLinearMap)
  mfderiv_lift p u := by
    have hfst : fderiv ℝ (Prod.fst : (ℝ × ℝ) × ℝ → ℝ × ℝ) p =
        ContinuousLinearMap.fst ℝ (ℝ × ℝ) ℝ :=
      (ContinuousLinearMap.fst ℝ (ℝ × ℝ) ℝ).fderiv
    rw [mfderiv_eq_fderiv, hfst]
    simp only [heisenbergLiftCLM, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      ContinuousLinearEquiv.apply_symm_apply, ContinuousLinearMap.prod_apply,
      ContinuousLinearMap.coe_id', id_eq, ContinuousLinearMap.coe_fst',
      ContinuousLinearEquiv.symm_apply_apply]
  mdiff_horizontalLift {X p} hX := by
    rw [TauCeti.mdifferentiableAt_vectorSpace_iff_differentiableAt] at hX ⊢
    change DifferentiableAt ℝ
      (fun q : (ℝ × ℝ) × ℝ ↦ ((X q.1 : ℝ × ℝ), q.1.1 * (X q.1 : ℝ × ℝ).2)) p
    have hXcomp : DifferentiableAt ℝ (fun q : (ℝ × ℝ) × ℝ ↦ (X q.1 : ℝ × ℝ)) p :=
      hX.comp p differentiableAt_fst
    have hq11 : DifferentiableAt ℝ (fun q : (ℝ × ℝ) × ℝ ↦ q.1.1) p :=
      differentiableAt_fst.comp p differentiableAt_fst
    have hX2 : DifferentiableAt ℝ (fun q : (ℝ × ℝ) × ℝ ↦ (X q.1 : ℝ × ℝ).2) p :=
      differentiableAt_snd.comp p hXcomp
    exact hXcomp.prodMk (hq11.mul hX2)

/-- On the constant coordinate frame `e₁ = (1, 0)` and `e₂ = (0, 1)` of `ℝ × ℝ`, the Heisenberg
Ehresmann connection has constant nonzero vertical curvature `((0, 0), 1)` at every point `p`. -/
theorem curvature_heisenbergEhresmannConnection_basis (p : (ℝ × ℝ) × ℝ) :
    (NormedSpace.fromTangentSpace (𝕜 := ℝ) p)
      (heisenbergEhresmannConnection.curvature
        (fun b : ℝ × ℝ ↦ (NormedSpace.fromTangentSpace (𝕜 := ℝ) b).symm ((1 : ℝ), (0 : ℝ)))
        (fun b : ℝ × ℝ ↦ (NormedSpace.fromTangentSpace (𝕜 := ℝ) b).symm ((0 : ℝ), (1 : ℝ))) p) =
      (((0 : ℝ), (0 : ℝ)), (1 : ℝ)) := by
  let e₁ : ∀ b : ℝ × ℝ, TangentSpace 𝓘(ℝ, ℝ × ℝ) b :=
    fun b ↦ (NormedSpace.fromTangentSpace (𝕜 := ℝ) b).symm ((1 : ℝ), (0 : ℝ))
  let e₂ : ∀ b : ℝ × ℝ, TangentSpace 𝓘(ℝ, ℝ × ℝ) b :=
    fun b ↦ (NormedSpace.fromTangentSpace (𝕜 := ℝ) b).symm ((0 : ℝ), (1 : ℝ))
  let V₁ : (ℝ × ℝ) × ℝ → (ℝ × ℝ) × ℝ :=
    heisenbergEhresmannConnection.horizontalLiftField e₁
  let V₂ : (ℝ × ℝ) × ℝ → (ℝ × ℝ) × ℝ :=
    heisenbergEhresmannConnection.horizontalLiftField e₂
  have hV1 : V₁ = fun _ ↦ (((1 : ℝ), (0 : ℝ)), (0 : ℝ)) := by
    ext q
    · rfl
    · rfl
    · change q.1.1 * (0 : ℝ) = 0
      exact mul_zero q.1.1
  have hV2 : V₂ = fun q ↦ (((0 : ℝ), (1 : ℝ)), q.1.1) := by
    ext q
    · rfl
    · rfl
    · change q.1.1 * (1 : ℝ) = q.1.1
      exact mul_one _
  have hlie : VectorField.lieBracket ℝ V₁ V₂ p = (((0 : ℝ), (0 : ℝ)), (1 : ℝ)) := by
    rw [hV1, hV2]
    change fderiv ℝ (fun q : (ℝ × ℝ) × ℝ ↦ (((0 : ℝ), (1 : ℝ)), q.1.1)) p
        (((1 : ℝ), (0 : ℝ)), (0 : ℝ)) -
      fderiv ℝ (fun _ : (ℝ × ℝ) × ℝ ↦ (((1 : ℝ), (0 : ℝ)), (0 : ℝ))) p
        (((0 : ℝ), (1 : ℝ)), p.1.1) = (((0 : ℝ), (0 : ℝ)), (1 : ℝ))
    let L : (ℝ × ℝ) × ℝ →L[ℝ] (ℝ × ℝ) × ℝ :=
      (0 : (ℝ × ℝ) × ℝ →L[ℝ] ℝ × ℝ).prod
        ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.fst ℝ (ℝ × ℝ) ℝ))
    have hfun : (fun q : (ℝ × ℝ) × ℝ ↦ (((0 : ℝ), (1 : ℝ)), q.1.1)) =
        fun q ↦ (((0 : ℝ), (1 : ℝ)), (0 : ℝ)) + L q := by
      ext q <;> simp [L]
    rw [hfun, fderiv_const_add, L.fderiv, fderiv_const_apply, zero_apply, sub_zero]
    rfl
  let w : TangentSpace 𝓘(ℝ, (ℝ × ℝ) × ℝ) p :=
    mlieBracket 𝓘(ℝ, (ℝ × ℝ) × ℝ)
      (heisenbergEhresmannConnection.horizontalLiftField e₁)
      (heisenbergEhresmannConnection.horizontalLiftField e₂) p
  have hw_eq : (NormedSpace.fromTangentSpace (𝕜 := ℝ) p) w = (((0 : ℝ), (0 : ℝ)), (1 : ℝ)) := by
    rw [NormedSpace.fromTangentSpace_apply]
    have hmlie : (w : (ℝ × ℝ) × ℝ) = VectorField.lieBracket ℝ V₁ V₂ p :=
      congrFun VectorField.mlieBracket_eq_lieBracket p
    rw [hmlie, hlie]
  rw [EhresmannConnection.curvature_apply, EhresmannConnection.verticalProj_apply, map_sub]
  have hfst : fderiv ℝ (Prod.fst : (ℝ × ℝ) × ℝ → ℝ × ℝ) p =
      ContinuousLinearMap.fst ℝ (ℝ × ℝ) ℝ :=
    (ContinuousLinearMap.fst ℝ (ℝ × ℝ) ℝ).fderiv
  have hlift : (NormedSpace.fromTangentSpace (𝕜 := ℝ) p)
      (heisenbergEhresmannConnection.lift p
        (mfderiv 𝓘(ℝ, (ℝ × ℝ) × ℝ) 𝓘(ℝ, ℝ × ℝ) (Prod.fst : (ℝ × ℝ) × ℝ → ℝ × ℝ) p w)) =
      (((0 : ℝ), (0 : ℝ)), (0 : ℝ)) := by
    simp only [heisenbergEhresmannConnection, heisenbergLiftCLM, mfderiv_eq_fderiv, hfst,
      ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      ContinuousLinearEquiv.apply_symm_apply, hw_eq, ContinuousLinearMap.prod_apply,
      ContinuousLinearMap.coe_id', id_eq, ContinuousLinearMap.coe_fst',
      smul_apply, ContinuousLinearMap.coe_snd', smul_zero]
  change (NormedSpace.fromTangentSpace (𝕜 := ℝ) p) w -
    (NormedSpace.fromTangentSpace (𝕜 := ℝ) p)
      (heisenbergEhresmannConnection.lift p
        (mfderiv 𝓘(ℝ, (ℝ × ℝ) × ℝ) 𝓘(ℝ, ℝ × ℝ) (Prod.fst : (ℝ × ℝ) × ℝ → ℝ × ℝ) p w)) =
    (((0 : ℝ), (0 : ℝ)), (1 : ℝ))
  rw [hw_eq, hlift]
  ext <;> simp

/-- The 3D Heisenberg Ehresmann connection is **not flat**. -/
theorem not_isFlat_heisenbergEhresmannConnection :
    ¬ heisenbergEhresmannConnection.IsFlat := by
  intro hflat
  let e₁ : ∀ b : ℝ × ℝ, TangentSpace 𝓘(ℝ, ℝ × ℝ) b :=
    fun b ↦ (NormedSpace.fromTangentSpace (𝕜 := ℝ) b).symm ((1 : ℝ), (0 : ℝ))
  let e₂ : ∀ b : ℝ × ℝ, TangentSpace 𝓘(ℝ, ℝ × ℝ) b :=
    fun b ↦ (NormedSpace.fromTangentSpace (𝕜 := ℝ) b).symm ((0 : ℝ), (1 : ℝ))
  let p₀ : (ℝ × ℝ) × ℝ := 0
  have he₁ : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ).tangent (T% e₁) p₀.1 :=
    (TauCeti.mdifferentiableAt_vectorSpace_iff_differentiableAt
      (V := e₁) (x := p₀.1)).mpr (differentiableAt_const ((1 : ℝ), (0 : ℝ)))
  have he₂ : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ).tangent (T% e₂) p₀.1 :=
    (TauCeti.mdifferentiableAt_vectorSpace_iff_differentiableAt
      (V := e₂) (x := p₀.1)).mpr (differentiableAt_const ((0 : ℝ), (1 : ℝ)))
  have hzero := congrArg (NormedSpace.fromTangentSpace (𝕜 := ℝ) p₀) (hflat e₁ e₂ p₀ he₁ he₂)
  rw [map_zero, curvature_heisenbergEhresmannConnection_basis] at hzero
  have h10 : (1 : ℝ) = 0 := congrArg Prod.snd hzero
  norm_num at h10

end ModelWitnesses

end Manifold
