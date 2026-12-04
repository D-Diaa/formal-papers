/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.NonlinearParabolicRegularity.SmoothDomainTrace
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import TauCeti.Analysis.InnerProductSpace.LaxMilgram

import Mathlib.Analysis.Normed.Operator.Bilinear
import TauCeti.Analysis.Sobolev.Poincare.W1p0

/-!
# Coupled Bulk–Boundary Hilbert Subspaces, Regularized Elliptic Solvers, and Harmonic Extensions

Variational Hilbert-space infrastructure for coupled bulk–boundary elliptic problems, boundary
Neumann inverses on zero-mean subspaces, uniform-in-`ε` regularized bulk–boundary solvers, and
Dirichlet harmonic extensions, together with a concrete instantiation on smooth bounded Euclidean
domains `Ω ⊆ ℝⁿ` (`n ≥ 2`) and a sharpness counterexample when the zero-mean constraint is omitted.

## Main declarations

* `PaperLib.Analysis.PDE.coupledTraceSubmodule`,
  `PaperLib.Analysis.PDE.isClosed_coupledTraceSubmodule`,
  `PaperLib.Analysis.PDE.coupledTraceFstL`, `PaperLib.Analysis.PDE.coupledTraceSndL`,
  `PaperLib.Analysis.PDE.coupledTraceEquiv`, `PaperLib.Analysis.PDE.zeroMeanSubmodule`,
  `PaperLib.Analysis.PDE.isClosed_zeroMeanSubmodule`,
  `PaperLib.Analysis.PDE.zeroMeanCoupledSubmodule`,
  `PaperLib.Analysis.PDE.isClosed_zeroMeanCoupledSubmodule`: closed Hilbert trace-coupled and
  zero-mean subspaces of `WithLp 2 (V × V_Γ)`.
* `PaperLib.Analysis.PDE.boundaryNeumannForm`,
  `PaperLib.Analysis.PDE.isCoercive_boundaryNeumannForm`,
  `PaperLib.Analysis.PDE.boundaryNeumannInv`, `PaperLib.Analysis.PDE.boundaryNeumannEquiv`,
  `PaperLib.Analysis.PDE.boundaryNeumannInv_symm`,
  `PaperLib.Analysis.PDE.boundaryNeumannInv_nonneg`,
  `PaperLib.Analysis.PDE.boundaryNeumannInv_norm_equiv`: symmetric coercive boundary Neumann
  operator `F_Γ : V_{Γ,0} →L[ℝ] StrongDual ℝ V_{Γ,0}`, its continuous linear inverse `F_Γ⁻¹`, and
  equivalence of the induced dual quadratic form with the strong dual norm squared.
* `PaperLib.Analysis.PDE.coupledEllipticForm`,
  `PaperLib.Analysis.PDE.isCoercive_coupledEllipticForm`,
  `PaperLib.Analysis.PDE.coupledEllipticInv`, `PaperLib.Analysis.PDE.coupledEllipticInv_symm`,
  `PaperLib.Analysis.PDE.coupledEllipticInv_energy_eq`,
  `PaperLib.Analysis.PDE.coupledEllipticInv_uniform_energy_le`: `ε`-regularized coupled
  bulk–boundary elliptic solver on `zeroMeanCoupledSubmodule γ ι_Γ m`, with `ε`-independent energy
  estimate for purely boundary forcings.
* `PaperLib.Analysis.PDE.harmonicProj`, `PaperLib.Analysis.PDE.harmonicExt`,
  `PaperLib.Analysis.PDE.harmonicExt_unique`, `PaperLib.Analysis.PDE.harmonicExt_energy_le`:
  abstract weak harmonic projection and harmonic extension operator with uniqueness, orthogonality,
  and Dirichlet energy minimality.
* `PaperLib.Analysis.PDE.w1pDirichletForm`,
  `PaperLib.Analysis.PDE.isCoercive_w1pDirichletForm_on_w1p0`,
  `PaperLib.Analysis.PDE.smoothDomainHarmonicProj`,
  `PaperLib.Analysis.PDE.existsUnique_smoothDomainHarmonicLift`: concrete smooth bounded domain
  (`n ≥ 2`) Dirichlet form, coercivity on `W^{1,2}_0(Ω)`, and harmonic projection on `W^{1,2}(Ω)`
  preserving `smoothDomainTrace`.
* `PaperLib.Analysis.PDE.not_unique_without_zeroMean`: sharpness counterexample showing that
  omitting the zero-mean constraint destroys coercivity and uniqueness.

## References

* J.-L. Lions and E. Magenes, *Non-Homogeneous Boundary Value Problems and Applications*,
  Springer, 1972.
* P. Grisvard, *Elliptic Problems in Nonsmooth Domains*, SIAM, 2011.
* H. Brezis, *Functional Analysis, Sobolev Spaces and Partial Differential Equations*,
  Springer, 2010.
* D. Gilbarg and N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order*,
  Springer, 2001.
-/

noncomputable section

open Bornology MeasureTheory Metric Set TopologicalSpace
open scoped ENNReal InnerProductSpace NNReal

namespace PaperLib.Analysis.PDE

/-! ### Part 1: Coupled trace and zero-mean Hilbert subspaces -/

section CoupledSubspaces

variable {V VΓ HΓ : Type*}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [NormedAddCommGroup VΓ] [InnerProductSpace ℝ VΓ]
  [NormedAddCommGroup HΓ] [NormedSpace ℝ HΓ]

/-- The trace-difference map `(z, z_Γ) ↦ γ z - ι_Γ z_Γ` on `WithLp 2 (V × V_Γ)`. -/
public def coupledTraceDiffL (γ : V →L[ℝ] HΓ) (ιΓ : VΓ →L[ℝ] HΓ) :
    WithLp 2 (V × VΓ) →L[ℝ] HΓ :=
  γ.comp (WithLp.fstL 2 ℝ V VΓ) - ιΓ.comp (WithLp.sndL 2 ℝ V VΓ)

@[simp]
public theorem coupledTraceDiffL_apply (γ : V →L[ℝ] HΓ) (ιΓ : VΓ →L[ℝ] HΓ)
    (z : WithLp 2 (V × VΓ)) :
    coupledTraceDiffL γ ιΓ z = γ z.fst - ιΓ z.snd := by rfl

/-- **Coupled bulk–boundary trace subspace**: `{(z, z_Γ) ∈ V × V_Γ | γ z = ι_Γ z_Γ}` inside the
Hilbert product `WithLp 2 (V × V_Γ)`. -/
public def coupledTraceSubmodule (γ : V →L[ℝ] HΓ) (ιΓ : VΓ →L[ℝ] HΓ) :
    Submodule ℝ (WithLp 2 (V × VΓ)) :=
  LinearMap.ker (coupledTraceDiffL γ ιΓ).toLinearMap

@[simp]
public theorem mem_coupledTraceSubmodule_iff (γ : V →L[ℝ] HΓ) (ιΓ : VΓ →L[ℝ] HΓ)
    {z : WithLp 2 (V × VΓ)} : z ∈ coupledTraceSubmodule γ ιΓ ↔ γ z.fst = ιΓ z.snd := by
  rw [coupledTraceSubmodule, LinearMap.mem_ker, ContinuousLinearMap.coe_coe,
    coupledTraceDiffL_apply, sub_eq_zero]

/-- The coupled bulk–boundary trace subspace is closed in `WithLp 2 (V × V_Γ)`. -/
public theorem isClosed_coupledTraceSubmodule (γ : V →L[ℝ] HΓ) (ιΓ : VΓ →L[ℝ] HΓ) :
    IsClosed (coupledTraceSubmodule γ ιΓ : Set (WithLp 2 (V × VΓ))) :=
  (coupledTraceDiffL γ ιΓ).isClosed_ker

public instance instCompleteSpaceCoupledTraceSubmodule [CompleteSpace V] [CompleteSpace VΓ]
    (γ : V →L[ℝ] HΓ) (ιΓ : VΓ →L[ℝ] HΓ) : CompleteSpace (coupledTraceSubmodule γ ιΓ) :=
  (isClosed_coupledTraceSubmodule γ ιΓ).completeSpace_coe

/-- Bulk projection `(z, z_Γ) ↦ z` on the coupled trace subspace. -/
public def coupledTraceFstL (γ : V →L[ℝ] HΓ) (ιΓ : VΓ →L[ℝ] HΓ) :
    coupledTraceSubmodule γ ιΓ →L[ℝ] V :=
  (WithLp.fstL 2 ℝ V VΓ).comp (coupledTraceSubmodule γ ιΓ).subtypeL

/-- Boundary projection `(z, z_Γ) ↦ z_Γ` on the coupled trace subspace. -/
public def coupledTraceSndL (γ : V →L[ℝ] HΓ) (ιΓ : VΓ →L[ℝ] HΓ) :
    coupledTraceSubmodule γ ιΓ →L[ℝ] VΓ :=
  (WithLp.sndL 2 ℝ V VΓ).comp (coupledTraceSubmodule γ ιΓ).subtypeL

@[simp]
public theorem coupledTraceFstL_apply (γ : V →L[ℝ] HΓ) (ιΓ : VΓ →L[ℝ] HΓ)
    (z : coupledTraceSubmodule γ ιΓ) : coupledTraceFstL γ ιΓ z = z.1.fst := by rfl

@[simp]
public theorem coupledTraceSndL_apply (γ : V →L[ℝ] HΓ) (ιΓ : VΓ →L[ℝ] HΓ)
    (z : coupledTraceSubmodule γ ιΓ) : coupledTraceSndL γ ιΓ z = z.1.snd := by rfl

public theorem norm_sq_coupledTrace (γ : V →L[ℝ] HΓ) (ιΓ : VΓ →L[ℝ] HΓ)
    (z : coupledTraceSubmodule γ ιΓ) :
    ‖z‖ ^ 2 = ‖coupledTraceFstL γ ιΓ z‖ ^ 2 + ‖coupledTraceSndL γ ιΓ z‖ ^ 2 :=
  WithLp.prod_norm_sq_eq_of_L2 z.1

/-- **Graph isomorphism for coupled trace pairs**: when `ι_Γ : V_Γ ≃L[ℝ] H_Γ` is a continuous
linear equivalence (in particular for `ι_Γ = id` on `Z_Γ`), the coupled subspace
`{(z, z_Γ) ∈ V × V_Γ | γ z = ι_Γ z_Γ}` is continuously linearly isomorphic to `V`. -/
public def coupledTraceEquiv (γ : V →L[ℝ] HΓ) (ιΓ : VΓ ≃L[ℝ] HΓ) :
    coupledTraceSubmodule γ (ιΓ : VΓ →L[ℝ] HΓ) ≃L[ℝ] V where
  toFun := coupledTraceFstL γ (ιΓ : VΓ →L[ℝ] HΓ)
  invFun v := ⟨WithLp.toLp 2 (v, ιΓ.symm (γ v)), by rw [mem_coupledTraceSubmodule_iff]; simp⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv z := by
    apply Subtype.ext; apply WithLp.ofLp_injective; apply Prod.ext
    · rfl
    · have hz : γ z.1.fst = ιΓ z.1.snd := (mem_coupledTraceSubmodule_iff _ _).1 z.2
      change ιΓ.symm (γ z.1.fst) = z.1.snd
      rw [hz, ιΓ.symm_apply_apply]
  right_inv _ := rfl
  continuous_toFun := (coupledTraceFstL γ (ιΓ : VΓ →L[ℝ] HΓ)).continuous
  continuous_invFun := by
    refine Continuous.subtype_mk ?_ _
    exact (WithLp.prod_continuous_toLp 2 V VΓ).comp
      (continuous_id.prodMk (ιΓ.symm.continuous.comp γ.continuous))

@[simp]
public theorem coupledTraceEquiv_apply (γ : V →L[ℝ] HΓ) (ιΓ : VΓ ≃L[ℝ] HΓ)
    (z : coupledTraceSubmodule γ (ιΓ : VΓ →L[ℝ] HΓ)) :
    coupledTraceEquiv γ ιΓ z = z.1.fst := by rfl

@[simp]
public theorem coupledTraceEquiv_symm_fst (γ : V →L[ℝ] HΓ) (ιΓ : VΓ ≃L[ℝ] HΓ) (v : V) :
    ((coupledTraceEquiv γ ιΓ).symm v).1.fst = v := by rfl

@[simp]
public theorem coupledTraceEquiv_symm_snd (γ : V →L[ℝ] HΓ) (ιΓ : VΓ ≃L[ℝ] HΓ) (v : V) :
    ((coupledTraceEquiv γ ιΓ).symm v).1.snd = ιΓ.symm (γ v) := by rfl

/-- **Zero-mean closed subspace**: kernel of a continuous linear mean functional `m : V_Γ →L[ℝ] ℝ`.
-/
public def zeroMeanSubmodule (m : VΓ →L[ℝ] ℝ) : Submodule ℝ VΓ :=
  LinearMap.ker m.toLinearMap

@[simp]
public theorem mem_zeroMeanSubmodule_iff (m : VΓ →L[ℝ] ℝ) {w : VΓ} :
    w ∈ zeroMeanSubmodule m ↔ m w = 0 := by
  rw [zeroMeanSubmodule, LinearMap.mem_ker, ContinuousLinearMap.coe_coe]

/-- The zero-mean subspace `ker m` is closed in `V_Γ`. -/
public theorem isClosed_zeroMeanSubmodule (m : VΓ →L[ℝ] ℝ) :
    IsClosed (zeroMeanSubmodule m : Set VΓ) :=
  m.isClosed_ker

public instance instCompleteSpaceZeroMeanSubmodule [CompleteSpace VΓ] (m : VΓ →L[ℝ] ℝ) :
    CompleteSpace (zeroMeanSubmodule m) :=
  (isClosed_zeroMeanSubmodule m).completeSpace_coe

/-- **Zero-mean coupled bulk–boundary subspace**: `{(z, z_Γ) ∈ V × V_Γ | γ z = ι_Γ z_Γ ∧ m z_Γ = 0}`
inside `WithLp 2 (V × V_Γ)`. -/
public def zeroMeanCoupledSubmodule (γ : V →L[ℝ] HΓ) (ιΓ : VΓ →L[ℝ] HΓ) (m : VΓ →L[ℝ] ℝ) :
    Submodule ℝ (WithLp 2 (V × VΓ)) :=
  coupledTraceSubmodule γ ιΓ ⊓ LinearMap.ker (m.comp (WithLp.sndL 2 ℝ V VΓ)).toLinearMap

@[simp]
public theorem mem_zeroMeanCoupledSubmodule_iff (γ : V →L[ℝ] HΓ) (ιΓ : VΓ →L[ℝ] HΓ)
    (m : VΓ →L[ℝ] ℝ) {z : WithLp 2 (V × VΓ)} :
    z ∈ zeroMeanCoupledSubmodule γ ιΓ m ↔ γ z.fst = ιΓ z.snd ∧ m z.snd = 0 := by
  rw [zeroMeanCoupledSubmodule, Submodule.mem_inf, mem_coupledTraceSubmodule_iff,
    LinearMap.mem_ker, ContinuousLinearMap.coe_coe, ContinuousLinearMap.comp_apply,
    WithLp.sndL_apply]

/-- The zero-mean coupled subspace is closed in `WithLp 2 (V × V_Γ)`. -/
public theorem isClosed_zeroMeanCoupledSubmodule (γ : V →L[ℝ] HΓ) (ιΓ : VΓ →L[ℝ] HΓ)
    (m : VΓ →L[ℝ] ℝ) :
    IsClosed (zeroMeanCoupledSubmodule γ ιΓ m : Set (WithLp 2 (V × VΓ))) :=
  (isClosed_coupledTraceSubmodule γ ιΓ).inter (m.comp (WithLp.sndL 2 ℝ V VΓ)).isClosed_ker

public instance instCompleteSpaceZeroMeanCoupledSubmodule [CompleteSpace V] [CompleteSpace VΓ]
    (γ : V →L[ℝ] HΓ) (ιΓ : VΓ →L[ℝ] HΓ) (m : VΓ →L[ℝ] ℝ) :
    CompleteSpace (zeroMeanCoupledSubmodule γ ιΓ m) :=
  (isClosed_zeroMeanCoupledSubmodule γ ιΓ m).completeSpace_coe

/-- Bulk projection `(z, z_Γ) ↦ z` on the zero-mean coupled subspace. -/
public def zeroMeanCoupledFstL (γ : V →L[ℝ] HΓ) (ιΓ : VΓ →L[ℝ] HΓ) (m : VΓ →L[ℝ] ℝ) :
    zeroMeanCoupledSubmodule γ ιΓ m →L[ℝ] V :=
  (WithLp.fstL 2 ℝ V VΓ).comp (zeroMeanCoupledSubmodule γ ιΓ m).subtypeL

/-- Boundary projection `(z, z_Γ) ↦ z_Γ` on the zero-mean coupled subspace. -/
public def zeroMeanCoupledSndL (γ : V →L[ℝ] HΓ) (ιΓ : VΓ →L[ℝ] HΓ) (m : VΓ →L[ℝ] ℝ) :
    zeroMeanCoupledSubmodule γ ιΓ m →L[ℝ] VΓ :=
  (WithLp.sndL 2 ℝ V VΓ).comp (zeroMeanCoupledSubmodule γ ιΓ m).subtypeL

@[simp]
public theorem zeroMeanCoupledFstL_apply (γ : V →L[ℝ] HΓ) (ιΓ : VΓ →L[ℝ] HΓ) (m : VΓ →L[ℝ] ℝ)
    (z : zeroMeanCoupledSubmodule γ ιΓ m) : zeroMeanCoupledFstL γ ιΓ m z = z.1.fst := by rfl

@[simp]
public theorem zeroMeanCoupledSndL_apply (γ : V →L[ℝ] HΓ) (ιΓ : VΓ →L[ℝ] HΓ) (m : VΓ →L[ℝ] ℝ)
    (z : zeroMeanCoupledSubmodule γ ιΓ m) : zeroMeanCoupledSndL γ ιΓ m z = z.1.snd := by rfl

public theorem norm_sq_zeroMeanCoupled (γ : V →L[ℝ] HΓ) (ιΓ : VΓ →L[ℝ] HΓ) (m : VΓ →L[ℝ] ℝ)
    (z : zeroMeanCoupledSubmodule γ ιΓ m) : ‖z‖ ^ 2 = ‖z.1.fst‖ ^ 2 + ‖z.1.snd‖ ^ 2 :=
  WithLp.prod_norm_sq_eq_of_L2 z.1

end CoupledSubspaces

/-! ### Part 2: Boundary Neumann inverse operator on the zero-mean subspace -/

section BoundaryNeumann

variable {VΓ : Type*} [NormedAddCommGroup VΓ] [InnerProductSpace ℝ VΓ]

/-- Restriction of a continuous bilinear form `a_Γ` on `V_Γ` to the zero-mean subspace `ker m`,
which also acts as the boundary Neumann duality operator `V_{Γ,0} →L[ℝ] StrongDual ℝ V_{Γ,0}`. -/
public def boundaryNeumannForm (aΓ : VΓ →L[ℝ] VΓ →L[ℝ] ℝ) (m : VΓ →L[ℝ] ℝ) :
    zeroMeanSubmodule m →L[ℝ] zeroMeanSubmodule m →L[ℝ] ℝ :=
  aΓ.bilinearComp (zeroMeanSubmodule m).subtypeL (zeroMeanSubmodule m).subtypeL

@[simp]
public theorem boundaryNeumannForm_apply (aΓ : VΓ →L[ℝ] VΓ →L[ℝ] ℝ) (m : VΓ →L[ℝ] ℝ)
    (u v : zeroMeanSubmodule m) : boundaryNeumannForm aΓ m u v = aΓ u.1 v.1 := by rfl

/-- Poincaré coercivity `‖w‖² ≤ C_P · a_Γ(w, w)` on `ker m` implies `IsCoercive` for the
restricted boundary Neumann bilinear form. -/
public theorem isCoercive_boundaryNeumannForm {aΓ : VΓ →L[ℝ] VΓ →L[ℝ] ℝ} {m : VΓ →L[ℝ] ℝ}
    {CP : ℝ} (hCP : 0 < CP) (hP : ∀ w ∈ zeroMeanSubmodule m, ‖w‖ ^ 2 ≤ CP * aΓ w w) :
    IsCoercive (boundaryNeumannForm aΓ m) := by
  refine ⟨CP⁻¹, inv_pos.mpr hCP, fun u ↦ ?_⟩
  rw [boundaryNeumannForm_apply, mul_assoc, ← sq]
  have h1 : CP⁻¹ * ‖(u : VΓ)‖ ^ 2 ≤ aΓ u.1 u.1 := (inv_mul_le_iff₀ hCP).2 (hP u.1 u.2)
  simpa using h1

variable [CompleteSpace VΓ]

/-- **Boundary Neumann inverse operator** `F_Γ⁻¹ : StrongDual ℝ V_{Γ,0} →L[ℝ] V_{Γ,0}` constructed
via Lax–Milgram on the complete zero-mean subspace `ker m`. -/
public def boundaryNeumannInv {aΓ : VΓ →L[ℝ] VΓ →L[ℝ] ℝ} {m : VΓ →L[ℝ] ℝ}
    (hcoerc : IsCoercive (boundaryNeumannForm aΓ m)) :
    StrongDual ℝ (zeroMeanSubmodule m) →L[ℝ] zeroMeanSubmodule m :=
  hcoerc.solutionOfFunctional

@[simp]
public theorem boundaryNeumannForm_boundaryNeumannInv {aΓ : VΓ →L[ℝ] VΓ →L[ℝ] ℝ} {m : VΓ →L[ℝ] ℝ}
    (hcoerc : IsCoercive (boundaryNeumannForm aΓ m))
    (φ : StrongDual ℝ (zeroMeanSubmodule m)) (w : zeroMeanSubmodule m) :
    aΓ (boundaryNeumannInv hcoerc φ).1 w.1 = φ w :=
  hcoerc.apply_solutionOfFunctional_eq φ w

@[simp]
public theorem boundaryNeumannForm_comp_boundaryNeumannInv {aΓ : VΓ →L[ℝ] VΓ →L[ℝ] ℝ}
    {m : VΓ →L[ℝ] ℝ} (hcoerc : IsCoercive (boundaryNeumannForm aΓ m))
    (φ : StrongDual ℝ (zeroMeanSubmodule m)) :
    boundaryNeumannForm aΓ m (boundaryNeumannInv hcoerc φ) = φ :=
  ContinuousLinearMap.ext fun w ↦ boundaryNeumannForm_boundaryNeumannInv hcoerc φ w

/-- Uniqueness of the boundary Neumann inverse solution. -/
public theorem boundaryNeumannInv_eq_of_forall {aΓ : VΓ →L[ℝ] VΓ →L[ℝ] ℝ} {m : VΓ →L[ℝ] ℝ}
    (hcoerc : IsCoercive (boundaryNeumannForm aΓ m))
    {φ : StrongDual ℝ (zeroMeanSubmodule m)} {u : zeroMeanSubmodule m}
    (hu : ∀ w : zeroMeanSubmodule m, aΓ u.1 w.1 = φ w) :
    u = boundaryNeumannInv hcoerc φ :=
  hcoerc.eq_solutionOfFunctional hu

@[simp]
public theorem boundaryNeumannInv_boundaryNeumannForm {aΓ : VΓ →L[ℝ] VΓ →L[ℝ] ℝ} {m : VΓ →L[ℝ] ℝ}
    (hcoerc : IsCoercive (boundaryNeumannForm aΓ m)) (u : zeroMeanSubmodule m) :
    boundaryNeumannInv hcoerc (boundaryNeumannForm aΓ m u) = u :=
  (boundaryNeumannInv_eq_of_forall hcoerc fun _ ↦ rfl).symm

/-- Continuous linear isomorphism `F_Γ : V_{Γ,0} ≃L[ℝ] StrongDual ℝ V_{Γ,0}`. -/
public def boundaryNeumannEquiv {aΓ : VΓ →L[ℝ] VΓ →L[ℝ] ℝ} {m : VΓ →L[ℝ] ℝ}
    (hcoerc : IsCoercive (boundaryNeumannForm aΓ m)) :
    zeroMeanSubmodule m ≃L[ℝ] StrongDual ℝ (zeroMeanSubmodule m) :=
  ContinuousLinearEquiv.equivOfInverse (boundaryNeumannForm aΓ m) (boundaryNeumannInv hcoerc)
    (boundaryNeumannInv_boundaryNeumannForm hcoerc)
    (boundaryNeumannForm_comp_boundaryNeumannInv hcoerc)

@[simp]
public theorem boundaryNeumannEquiv_apply {aΓ : VΓ →L[ℝ] VΓ →L[ℝ] ℝ} {m : VΓ →L[ℝ] ℝ}
    (hcoerc : IsCoercive (boundaryNeumannForm aΓ m)) (u : zeroMeanSubmodule m) :
    boundaryNeumannEquiv hcoerc u = boundaryNeumannForm aΓ m u := by rfl

@[simp]
public theorem boundaryNeumannEquiv_symm_apply {aΓ : VΓ →L[ℝ] VΓ →L[ℝ] ℝ} {m : VΓ →L[ℝ] ℝ}
    (hcoerc : IsCoercive (boundaryNeumannForm aΓ m)) (φ : StrongDual ℝ (zeroMeanSubmodule m)) :
    (boundaryNeumannEquiv hcoerc).symm φ = boundaryNeumannInv hcoerc φ := by rfl

/-- Symmetry of the dual pairing `φ (F_Γ⁻¹ ψ) = ψ (F_Γ⁻¹ φ)` when `a_Γ` is symmetric. -/
public theorem boundaryNeumannInv_symm {aΓ : VΓ →L[ℝ] VΓ →L[ℝ] ℝ} {m : VΓ →L[ℝ] ℝ}
    (hcoerc : IsCoercive (boundaryNeumannForm aΓ m)) (hsym : ∀ x y, aΓ x y = aΓ y x)
    (φ ψ : StrongDual ℝ (zeroMeanSubmodule m)) :
    φ (boundaryNeumannInv hcoerc ψ) = ψ (boundaryNeumannInv hcoerc φ) := by
  rw [← boundaryNeumannForm_boundaryNeumannInv hcoerc φ (boundaryNeumannInv hcoerc ψ),
    hsym, boundaryNeumannForm_boundaryNeumannInv hcoerc ψ (boundaryNeumannInv hcoerc φ)]

/-- Exact energy identity `a_Γ(F_Γ⁻¹ φ, F_Γ⁻¹ φ) = φ (F_Γ⁻¹ φ)`. -/
public theorem boundaryNeumannInv_energy_eq {aΓ : VΓ →L[ℝ] VΓ →L[ℝ] ℝ} {m : VΓ →L[ℝ] ℝ}
    (hcoerc : IsCoercive (boundaryNeumannForm aΓ m)) (φ : StrongDual ℝ (zeroMeanSubmodule m)) :
    aΓ (boundaryNeumannInv hcoerc φ).1 (boundaryNeumannInv hcoerc φ).1 =
      φ (boundaryNeumannInv hcoerc φ) :=
  boundaryNeumannForm_boundaryNeumannInv hcoerc φ (boundaryNeumannInv hcoerc φ)

/-- Nonnegativity `0 ≤ φ (F_Γ⁻¹ φ)` of the induced dual quadratic form. -/
public theorem boundaryNeumannInv_nonneg {aΓ : VΓ →L[ℝ] VΓ →L[ℝ] ℝ} {m : VΓ →L[ℝ] ℝ}
    (hcoerc : IsCoercive (boundaryNeumannForm aΓ m)) (φ : StrongDual ℝ (zeroMeanSubmodule m)) :
    0 ≤ φ (boundaryNeumannInv hcoerc φ) := by
  rw [← boundaryNeumannInv_energy_eq hcoerc φ]
  exact hcoerc.apply_self_nonneg (boundaryNeumannInv hcoerc φ)

private theorem cauchySchwarz_of_symm_nonneg {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {B : E →L[ℝ] E →L[ℝ] ℝ} (hsym : ∀ x y, B x y = B y x) (hnn : ∀ x, 0 ≤ B x x) (x y : E) :
    |B x y| ≤ Real.sqrt (B x x) * Real.sqrt (B y y) := by
  have hquad : ∀ t : ℝ, 0 ≤ B x x + 2 * t * B x y + t ^ 2 * B y y := fun t ↦ by
    have h0 : 0 ≤ B (x + t • y) (x + t • y) := hnn (x + t • y)
    have hexp : B (x + t • y) (x + t • y) = B x x + 2 * t * B x y + t ^ 2 * B y y := by
      simp only [map_add, add_apply, map_smul, smul_apply, smul_eq_mul, hsym y x]; ring
    linarith
  have hdisc : (B x y) ^ 2 ≤ B x x * B y y := by
    by_cases hy0 : B y y = 0
    · have hxy0 : B x y = 0 := by
        by_contra hne
        have h := hquad (-(B x x + 1) / (2 * B x y))
        rw [hy0, mul_zero, add_zero] at h
        have h2ne : 2 * B x y ≠ 0 := mul_ne_zero two_ne_zero hne
        have : 2 * (-(B x x + 1) / (2 * B x y)) * B x y = -(B x x + 1) := by field_simp [h2ne]
        linarith
      rw [hxy0, hy0]; norm_num
    · have hy_pos : 0 < B y y := lt_of_le_of_ne (hnn y) (Ne.symm hy0)
      have hmul := mul_nonneg hy_pos.le (hquad (-B x y / B y y))
      have halg : B y y * (B x x + 2 * (-B x y / B y y) * B x y + (-B x y / B y y) ^ 2 * B y y) =
          B x x * B y y - (B x y) ^ 2 := by field_simp [hy0]; ring
      linarith
  exact le_of_sq_le_sq
    (by rw [sq_abs, mul_pow, Real.sq_sqrt (hnn x), Real.sq_sqrt (hnn y)]; exact hdisc)
    (by positivity)

/-- **Dual norm equivalence**: for a symmetric bounded coercive boundary form `a_Γ` with Poincaré
constant `C_P > 0` (`‖w‖² ≤ C_P · a_Γ(w, w)` on `ker m`), the quadratic form `φ ↦ φ(F_Γ⁻¹ φ)` is
equivalent to `‖φ‖²` with explicit positive constants. -/
public theorem boundaryNeumannInv_norm_equiv {aΓ : VΓ →L[ℝ] VΓ →L[ℝ] ℝ} {m : VΓ →L[ℝ] ℝ}
    {CP : ℝ} (hCP : 0 < CP) (hP : ∀ w ∈ zeroMeanSubmodule m, ‖w‖ ^ 2 ≤ CP * aΓ w w)
    (hsym : ∀ x y, aΓ x y = aΓ y x) :
    let hcoerc := isCoercive_boundaryNeumannForm hCP hP
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧
      ∀ φ : StrongDual ℝ (zeroMeanSubmodule m),
        c₁ * ‖φ‖ ^ 2 ≤ φ (boundaryNeumannInv hcoerc φ) ∧
          φ (boundaryNeumannInv hcoerc φ) ≤ c₂ * ‖φ‖ ^ 2 := by
  intro hcoerc
  let M : ℝ := ‖aΓ‖ + 1
  have hM_pos : 0 < M := by positivity
  refine ⟨M⁻¹, CP, inv_pos.mpr hM_pos, hCP, fun φ ↦ ?_⟩
  let u := boundaryNeumannInv hcoerc φ
  have hu_eq : aΓ u.1 u.1 = φ u := boundaryNeumannInv_energy_eq hcoerc φ
  have hu_nn : 0 ≤ aΓ u.1 u.1 := hcoerc.apply_self_nonneg u
  constructor
  · have hφ_le : ‖φ‖ ≤ Real.sqrt M * Real.sqrt (aΓ u.1 u.1) := by
      refine ContinuousLinearMap.opNorm_le_bound φ (by positivity) fun w ↦ ?_
      rw [Real.norm_eq_abs, ← boundaryNeumannForm_boundaryNeumannInv hcoerc φ w]
      have h1 := cauchySchwarz_of_symm_nonneg (B := boundaryNeumannForm aΓ m)
        (fun x y ↦ hsym x.1 y.1) hcoerc.apply_self_nonneg u w
      have h2 : aΓ w.1 w.1 ≤ M * ‖w‖ ^ 2 := by
        have hle : |aΓ w.1 w.1| ≤ ‖aΓ‖ * ‖w.1‖ * ‖w.1‖ := by
          simpa only [Real.norm_eq_abs] using aΓ.le_opNorm₂ w.1 w.1
        have hM : ‖aΓ‖ ≤ M := le_add_of_nonneg_right zero_le_one
        calc aΓ w.1 w.1 ≤ |aΓ w.1 w.1| := le_abs_self _
          _ ≤ ‖aΓ‖ * ‖w.1‖ * ‖w.1‖ := hle
          _ = ‖aΓ‖ * ‖w‖ ^ 2 := by rw [sq, mul_assoc]; rfl
          _ ≤ M * ‖w‖ ^ 2 := mul_le_mul_of_nonneg_right hM (sq_nonneg _)
      have h3 : Real.sqrt (aΓ w.1 w.1) ≤ Real.sqrt M * ‖w‖ := by
        calc Real.sqrt (aΓ w.1 w.1) ≤ Real.sqrt (M * ‖w‖ ^ 2) := Real.sqrt_le_sqrt h2
          _ = Real.sqrt M * ‖w‖ := by rw [Real.sqrt_mul hM_pos.le, Real.sqrt_sq (norm_nonneg w)]
      calc |aΓ u.1 w.1| ≤ Real.sqrt (aΓ u.1 u.1) * Real.sqrt (aΓ w.1 w.1) := h1
        _ ≤ Real.sqrt (aΓ u.1 u.1) * (Real.sqrt M * ‖w‖) :=
            mul_le_mul_of_nonneg_left h3 (Real.sqrt_nonneg _)
        _ = Real.sqrt M * Real.sqrt (aΓ u.1 u.1) * ‖w‖ := by ring
    have hsq : ‖φ‖ ^ 2 ≤ M * aΓ u.1 u.1 := by
      have h1 := pow_le_pow_left₀ (norm_nonneg φ) hφ_le 2
      rwa [mul_pow, Real.sq_sqrt hM_pos.le, Real.sq_sqrt hu_nn] at h1
    rw [← hu_eq, inv_mul_le_iff₀ hM_pos]
    exact hsq
  · have h1 : aΓ u.1 u.1 ≤ ‖φ‖ * ‖u‖ := by
      rw [hu_eq]
      exact (le_abs_self (φ u)).trans (by simpa only [Real.norm_eq_abs] using φ.le_opNorm u)
    have h2 : ‖u‖ ^ 2 ≤ CP * aΓ u.1 u.1 := by simpa using hP u.1 u.2
    have h3 : (aΓ u.1 u.1) ^ 2 ≤ CP * ‖φ‖ ^ 2 * aΓ u.1 u.1 := by
      calc (aΓ u.1 u.1) ^ 2 ≤ (‖φ‖ * ‖u‖) ^ 2 := pow_le_pow_left₀ hu_nn h1 2
        _ = ‖φ‖ ^ 2 * ‖u‖ ^ 2 := by ring
        _ ≤ ‖φ‖ ^ 2 * (CP * aΓ u.1 u.1) := mul_le_mul_of_nonneg_left h2 (sq_nonneg _)
        _ = CP * ‖φ‖ ^ 2 * aΓ u.1 u.1 := by ring
    rw [← hu_eq]
    rcases eq_or_lt_of_le hu_nn with hzero | hpos
    · rw [← hzero]; positivity
    · exact le_of_mul_le_mul_right (by simpa [sq] using h3) hpos

end BoundaryNeumann

/-! ### Part 3: Coupled `ε`-regularized bulk–boundary elliptic solver -/

section CoupledElliptic

variable {V VΓ HΓ : Type*}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [NormedAddCommGroup VΓ] [InnerProductSpace ℝ VΓ]
  [NormedAddCommGroup HΓ] [NormedSpace ℝ HΓ]

/-- **Coupled `ε`-regularized bulk–boundary bilinear form**
`B_ε((u, u_Γ), (v, v_Γ)) = ε · a_V(u, v) + a_Γ(u_Γ, v_Γ)` on `zeroMeanCoupledSubmodule γ ι_Γ m`. -/
public def coupledEllipticForm (γ : V →L[ℝ] HΓ) (ιΓ : VΓ →L[ℝ] HΓ) (m : VΓ →L[ℝ] ℝ)
    (aV : V →L[ℝ] V →L[ℝ] ℝ) (aΓ : VΓ →L[ℝ] VΓ →L[ℝ] ℝ) (ε : ℝ) :
    zeroMeanCoupledSubmodule γ ιΓ m →L[ℝ] zeroMeanCoupledSubmodule γ ιΓ m →L[ℝ] ℝ :=
  ε • aV.bilinearComp (zeroMeanCoupledFstL γ ιΓ m) (zeroMeanCoupledFstL γ ιΓ m) +
    aΓ.bilinearComp (zeroMeanCoupledSndL γ ιΓ m) (zeroMeanCoupledSndL γ ιΓ m)

@[simp]
public theorem coupledEllipticForm_apply (γ : V →L[ℝ] HΓ) (ιΓ : VΓ →L[ℝ] HΓ) (m : VΓ →L[ℝ] ℝ)
    (aV : V →L[ℝ] V →L[ℝ] ℝ) (aΓ : VΓ →L[ℝ] VΓ →L[ℝ] ℝ) (ε : ℝ)
    (u v : zeroMeanCoupledSubmodule γ ιΓ m) :
    coupledEllipticForm γ ιΓ m aV aΓ ε u v = ε * aV u.1.fst v.1.fst + aΓ u.1.snd v.1.snd := by rfl

/-- Coercivity of `coupledEllipticForm` for any `ε > 0` under coupled Poincaré inequality and
nonnegativity of `a_V`, `a_Γ`. -/
public theorem isCoercive_coupledEllipticForm {γ : V →L[ℝ] HΓ} {ιΓ : VΓ →L[ℝ] HΓ} {m : VΓ →L[ℝ] ℝ}
    {aV : V →L[ℝ] V →L[ℝ] ℝ} {aΓ : VΓ →L[ℝ] VΓ →L[ℝ] ℝ}
    (haV_nn : ∀ v, 0 ≤ aV v v) (haΓ_nn : ∀ w, 0 ≤ aΓ w w) {CP : ℝ} (hCP : 0 < CP)
    (hP : ∀ z ∈ zeroMeanCoupledSubmodule γ ιΓ m,
      ‖z.fst‖ ^ 2 + ‖z.snd‖ ^ 2 ≤ CP * (aV z.fst z.fst + aΓ z.snd z.snd))
    {ε : ℝ} (hε : 0 < ε) : IsCoercive (coupledEllipticForm γ ιΓ m aV aΓ ε) := by
  have hmin_pos : 0 < min ε 1 := lt_min hε zero_lt_one
  refine ⟨min ε 1 / CP, div_pos hmin_pos hCP, fun u ↦ ?_⟩
  rw [coupledEllipticForm_apply, mul_assoc, ← sq, norm_sq_zeroMeanCoupled]
  have h1 : ‖u.1.fst‖ ^ 2 + ‖u.1.snd‖ ^ 2 ≤ CP * (aV u.1.fst u.1.fst + aΓ u.1.snd u.1.snd) :=
    hP u.1 u.2
  have h2 : min ε 1 * (aV u.1.fst u.1.fst + aΓ u.1.snd u.1.snd) ≤
      ε * aV u.1.fst u.1.fst + aΓ u.1.snd u.1.snd := by
    nlinarith [min_le_left ε 1, min_le_right ε 1, haV_nn u.1.fst, haΓ_nn u.1.snd]
  have h3 : min ε 1 / CP * (‖u.1.fst‖ ^ 2 + ‖u.1.snd‖ ^ 2) ≤
      min ε 1 * (aV u.1.fst u.1.fst + aΓ u.1.snd u.1.snd) := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hCP]; nlinarith [hmin_pos.le, h1]
  exact h3.trans h2

variable [CompleteSpace V] [CompleteSpace VΓ]

/-- **Coupled `ε`-regularized bulk–boundary elliptic solver**: continuous linear map sending any
functional `φ ∈ StrongDual ℝ (zeroMeanCoupledSubmodule γ ι_Γ m)` to the unique solution `(v, v_Γ)`
of `ε · a_V(v, w) + a_Γ(v_Γ, w_Γ) = φ(w, w_Γ)`. -/
public def coupledEllipticInv {γ : V →L[ℝ] HΓ} {ιΓ : VΓ →L[ℝ] HΓ} {m : VΓ →L[ℝ] ℝ}
    {aV : V →L[ℝ] V →L[ℝ] ℝ} {aΓ : VΓ →L[ℝ] VΓ →L[ℝ] ℝ} {ε : ℝ}
    (hcoerc : IsCoercive (coupledEllipticForm γ ιΓ m aV aΓ ε)) :
    StrongDual ℝ (zeroMeanCoupledSubmodule γ ιΓ m) →L[ℝ] zeroMeanCoupledSubmodule γ ιΓ m :=
  hcoerc.solutionOfFunctional

@[simp]
public theorem coupledEllipticForm_coupledEllipticInv {γ : V →L[ℝ] HΓ} {ιΓ : VΓ →L[ℝ] HΓ}
    {m : VΓ →L[ℝ] ℝ} {aV : V →L[ℝ] V →L[ℝ] ℝ} {aΓ : VΓ →L[ℝ] VΓ →L[ℝ] ℝ} {ε : ℝ}
    (hcoerc : IsCoercive (coupledEllipticForm γ ιΓ m aV aΓ ε))
    (φ : StrongDual ℝ (zeroMeanCoupledSubmodule γ ιΓ m))
    (w : zeroMeanCoupledSubmodule γ ιΓ m) :
    ε * aV (coupledEllipticInv hcoerc φ).1.fst w.1.fst +
      aΓ (coupledEllipticInv hcoerc φ).1.snd w.1.snd = φ w :=
  hcoerc.apply_solutionOfFunctional_eq φ w

/-- Uniqueness of the coupled `ε`-regularized elliptic solution. -/
public theorem coupledEllipticInv_eq_of_forall {γ : V →L[ℝ] HΓ} {ιΓ : VΓ →L[ℝ] HΓ}
    {m : VΓ →L[ℝ] ℝ} {aV : V →L[ℝ] V →L[ℝ] ℝ} {aΓ : VΓ →L[ℝ] VΓ →L[ℝ] ℝ} {ε : ℝ}
    (hcoerc : IsCoercive (coupledEllipticForm γ ιΓ m aV aΓ ε))
    {φ : StrongDual ℝ (zeroMeanCoupledSubmodule γ ιΓ m)} {u : zeroMeanCoupledSubmodule γ ιΓ m}
    (hu : ∀ w : zeroMeanCoupledSubmodule γ ιΓ m,
      ε * aV u.1.fst w.1.fst + aΓ u.1.snd w.1.snd = φ w) :
    u = coupledEllipticInv hcoerc φ :=
  hcoerc.eq_solutionOfFunctional hu

/-- Symmetry of the coupled `ε`-elliptic inverse when `a_V` and `a_Γ` are symmetric. -/
public theorem coupledEllipticInv_symm {γ : V →L[ℝ] HΓ} {ιΓ : VΓ →L[ℝ] HΓ} {m : VΓ →L[ℝ] ℝ}
    {aV : V →L[ℝ] V →L[ℝ] ℝ} {aΓ : VΓ →L[ℝ] VΓ →L[ℝ] ℝ} {ε : ℝ}
    (hcoerc : IsCoercive (coupledEllipticForm γ ιΓ m aV aΓ ε))
    (hVsym : ∀ x y, aV x y = aV y x) (hΓsym : ∀ x y, aΓ x y = aΓ y x)
    (φ ψ : StrongDual ℝ (zeroMeanCoupledSubmodule γ ιΓ m)) :
    φ (coupledEllipticInv hcoerc ψ) = ψ (coupledEllipticInv hcoerc φ) := by
  rw [← coupledEllipticForm_coupledEllipticInv hcoerc φ (coupledEllipticInv hcoerc ψ),
    hVsym, hΓsym, coupledEllipticForm_coupledEllipticInv hcoerc ψ (coupledEllipticInv hcoerc φ)]

/-- Exact energy identity `ε · a_V(v, v) + a_Γ(v_Γ, v_Γ) = φ(v, v_Γ)`. -/
public theorem coupledEllipticInv_energy_eq {γ : V →L[ℝ] HΓ} {ιΓ : VΓ →L[ℝ] HΓ} {m : VΓ →L[ℝ] ℝ}
    {aV : V →L[ℝ] V →L[ℝ] ℝ} {aΓ : VΓ →L[ℝ] VΓ →L[ℝ] ℝ} {ε : ℝ}
    (hcoerc : IsCoercive (coupledEllipticForm γ ιΓ m aV aΓ ε))
    (φ : StrongDual ℝ (zeroMeanCoupledSubmodule γ ιΓ m)) :
    ε * aV (coupledEllipticInv hcoerc φ).1.fst (coupledEllipticInv hcoerc φ).1.fst +
      aΓ (coupledEllipticInv hcoerc φ).1.snd (coupledEllipticInv hcoerc φ).1.snd =
      φ (coupledEllipticInv hcoerc φ) :=
  coupledEllipticForm_coupledEllipticInv hcoerc φ (coupledEllipticInv hcoerc φ)

/-- Nonnegativity `0 ≤ φ (coupledEllipticInv hcoerc φ)`. -/
public theorem coupledEllipticInv_nonneg {γ : V →L[ℝ] HΓ} {ιΓ : VΓ →L[ℝ] HΓ} {m : VΓ →L[ℝ] ℝ}
    {aV : V →L[ℝ] V →L[ℝ] ℝ} {aΓ : VΓ →L[ℝ] VΓ →L[ℝ] ℝ} {ε : ℝ}
    (hcoerc : IsCoercive (coupledEllipticForm γ ιΓ m aV aΓ ε))
    (φ : StrongDual ℝ (zeroMeanCoupledSubmodule γ ιΓ m)) :
    0 ≤ φ (coupledEllipticInv hcoerc φ) := by
  rw [← coupledEllipticInv_energy_eq hcoerc φ]
  exact hcoerc.apply_self_nonneg (coupledEllipticInv hcoerc φ)

/-- **Uniform-in-`ε` a priori energy estimate for purely boundary forcings**: if
`φ(w, w_Γ) = ψ(w_Γ)` for `ψ ∈ StrongDual ℝ V_Γ` and boundary Poincaré `‖w_Γ‖² ≤ C_P · a_Γ(w_Γ, w_Γ)`
holds on `ker m`, then the solution `(v, v_Γ)` of the `ε`-coupled problem satisfies
`ε · a_V(v, v) + (1 / 2) · a_Γ(v_Γ, v_Γ) ≤ (C_P / 2) · ‖ψ‖²`, completely independent of `ε > 0`. -/
public theorem coupledEllipticInv_uniform_energy_le {γ : V →L[ℝ] HΓ} {ιΓ : VΓ →L[ℝ] HΓ}
    {m : VΓ →L[ℝ] ℝ} {aV : V →L[ℝ] V →L[ℝ] ℝ} {aΓ : VΓ →L[ℝ] VΓ →L[ℝ] ℝ} {ε : ℝ}
    (hcoerc : IsCoercive (coupledEllipticForm γ ιΓ m aV aΓ ε))
    {CP : ℝ} (hCP : 0 < CP) (hPΓ : ∀ w ∈ zeroMeanSubmodule m, ‖w‖ ^ 2 ≤ CP * aΓ w w)
    (ψ : StrongDual ℝ VΓ) :
    let u := coupledEllipticInv hcoerc (ψ.comp (zeroMeanCoupledSndL γ ιΓ m))
    ε * aV u.1.fst u.1.fst + (1 / 2 : ℝ) * aΓ u.1.snd u.1.snd ≤ (CP / 2) * ‖ψ‖ ^ 2 := by
  intro u
  have henergy : ε * aV u.1.fst u.1.fst + aΓ u.1.snd u.1.snd = ψ u.1.snd :=
    coupledEllipticInv_energy_eq hcoerc (ψ.comp (zeroMeanCoupledSndL γ ιΓ m))
  have hP_u : ‖u.1.snd‖ ^ 2 ≤ CP * aΓ u.1.snd u.1.snd :=
    hPΓ u.1.snd
      ((mem_zeroMeanSubmodule_iff m).2 ((mem_zeroMeanCoupledSubmodule_iff γ ιΓ m).1 u.2).2)
  have hψ_le : ψ u.1.snd ≤ ‖ψ‖ * ‖u.1.snd‖ :=
    (le_abs_self (ψ u.1.snd)).trans (by simpa only [Real.norm_eq_abs] using ψ.le_opNorm u.1.snd)
  have hYoung : ‖ψ‖ * ‖u.1.snd‖ ≤ (CP / 2) * ‖ψ‖ ^ 2 + (1 / (2 * CP)) * ‖u.1.snd‖ ^ 2 := by
    have hdiv : 0 ≤ (CP * ‖ψ‖ - ‖u.1.snd‖) ^ 2 / (2 * CP) :=
      div_nonneg (sq_nonneg _) (by positivity)
    have hid : (CP * ‖ψ‖ - ‖u.1.snd‖) ^ 2 / (2 * CP) =
        (CP / 2) * ‖ψ‖ ^ 2 + (1 / (2 * CP)) * ‖u.1.snd‖ ^ 2 - ‖ψ‖ * ‖u.1.snd‖ := by
      field_simp [hCP.ne']; ring
    linarith
  have hterm : (1 / (2 * CP)) * ‖u.1.snd‖ ^ 2 ≤ (1 / 2 : ℝ) * aΓ u.1.snd u.1.snd := by
    calc (1 / (2 * CP)) * ‖u.1.snd‖ ^ 2 ≤ (1 / (2 * CP)) * (CP * aΓ u.1.snd u.1.snd) :=
          mul_le_mul_of_nonneg_left hP_u (by positivity)
      _ = (1 / 2 : ℝ) * aΓ u.1.snd u.1.snd := by field_simp [hCP.ne']
  linarith

end CoupledElliptic

/-! ### Part 4: Abstract harmonic projection and harmonic extension operator -/

section HarmonicExtension

variable {V ZΓ : Type*}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [NormedAddCommGroup ZΓ] [NormedSpace ℝ ZΓ]

/-- The closed Dirichlet kernel subspace `ker γ` of a continuous linear trace map `γ : V →L[ℝ] Z_Γ`.
-/
public def traceKerSubmodule (γ : V →L[ℝ] ZΓ) : Submodule ℝ V :=
  LinearMap.ker γ.toLinearMap

@[simp]
public theorem mem_traceKerSubmodule_iff (γ : V →L[ℝ] ZΓ) {v : V} :
    v ∈ traceKerSubmodule γ ↔ γ v = 0 := by
  rw [traceKerSubmodule, LinearMap.mem_ker, ContinuousLinearMap.coe_coe]

/-- The trace kernel `ker γ` is closed in `V`. -/
public theorem isClosed_traceKerSubmodule (γ : V →L[ℝ] ZΓ) :
    IsClosed (traceKerSubmodule γ : Set V) :=
  γ.isClosed_ker

/-- Restriction of a continuous bilinear form `a_V` on `V` to the trace kernel `ker γ`. -/
public def dirichletKerForm (γ : V →L[ℝ] ZΓ) (aV : V →L[ℝ] V →L[ℝ] ℝ) :
    traceKerSubmodule γ →L[ℝ] traceKerSubmodule γ →L[ℝ] ℝ :=
  aV.bilinearComp (traceKerSubmodule γ).subtypeL (traceKerSubmodule γ).subtypeL

@[simp]
public theorem dirichletKerForm_apply (γ : V →L[ℝ] ZΓ) (aV : V →L[ℝ] V →L[ℝ] ℝ)
    (u v : traceKerSubmodule γ) : dirichletKerForm γ aV u v = aV u.1 v.1 := by rfl

/-- Poincaré coercivity `‖u‖² ≤ C · a_V(u, u)` on `ker γ` implies `IsCoercive` for the restricted
Dirichlet form `dirichletKerForm γ a_V`. -/
public theorem isCoercive_dirichletKerForm {γ : V →L[ℝ] ZΓ} {aV : V →L[ℝ] V →L[ℝ] ℝ} {C : ℝ}
    (hC : 0 < C) (hP : ∀ u : V, γ u = 0 → ‖u‖ ^ 2 ≤ C * aV u u) :
    IsCoercive (dirichletKerForm γ aV) := by
  refine ⟨C⁻¹, inv_pos.mpr hC, fun u ↦ ?_⟩
  rw [dirichletKerForm_apply, mul_assoc, ← sq, inv_mul_le_iff₀ hC]
  exact hP u.1 ((mem_traceKerSubmodule_iff γ).1 u.2)

variable [CompleteSpace V]

public instance instCompleteSpaceTraceKerSubmodule (γ : V →L[ℝ] ZΓ) :
    CompleteSpace (traceKerSubmodule γ) :=
  (isClosed_traceKerSubmodule γ).completeSpace_coe

/-- **Abstract weak harmonic projection** `P_harm : V →L[ℝ] V`: for each `u ∈ V`, `P_harm u` is the
unique element of `V` with `γ (P_harm u) = γ u` and `a_V (P_harm u, w) = 0` for all `w ∈ ker γ`. -/
public def harmonicProj {γ : V →L[ℝ] ZΓ} {aV : V →L[ℝ] V →L[ℝ] ℝ}
    (hcoerc : IsCoercive (dirichletKerForm γ aV)) : V →L[ℝ] V :=
  ContinuousLinearMap.id ℝ V -
    (traceKerSubmodule γ).subtypeL.comp
      (hcoerc.solutionOfFunctional.comp
        ((ContinuousLinearMap.compL ℝ (traceKerSubmodule γ) V ℝ).flip
          (traceKerSubmodule γ).subtypeL |>.comp aV))

@[simp]
public theorem harmonicProj_trace {γ : V →L[ℝ] ZΓ} {aV : V →L[ℝ] V →L[ℝ] ℝ}
    (hcoerc : IsCoercive (dirichletKerForm γ aV)) (u : V) :
    γ (harmonicProj hcoerc u) = γ u := by
  let z : traceKerSubmodule γ :=
    hcoerc.solutionOfFunctional
      (((ContinuousLinearMap.compL ℝ (traceKerSubmodule γ) V ℝ).flip
        (traceKerSubmodule γ).subtypeL) (aV u))
  have hzero : γ z.1 = 0 := (mem_traceKerSubmodule_iff γ).1 z.2
  change γ (u - z.1) = γ u
  rw [map_sub, hzero, sub_zero]

/-- Weak harmonicity: `a_V (harmonicProj hcoerc u) w = 0` for every `w ∈ ker γ`. -/
public theorem harmonicProj_orthogonal {γ : V →L[ℝ] ZΓ} {aV : V →L[ℝ] V →L[ℝ] ℝ}
    (hcoerc : IsCoercive (dirichletKerForm γ aV)) (u : V) {w : V}
    (hw : w ∈ traceKerSubmodule γ) : aV (harmonicProj hcoerc u) w = 0 := by
  let ℓ : StrongDual ℝ (traceKerSubmodule γ) :=
    ((ContinuousLinearMap.compL ℝ (traceKerSubmodule γ) V ℝ).flip
      (traceKerSubmodule γ).subtypeL) (aV u)
  have hsol : aV (hcoerc.solutionOfFunctional ℓ).1 w = aV u w :=
    hcoerc.apply_solutionOfFunctional_eq ℓ ⟨w, hw⟩
  change aV (u - (hcoerc.solutionOfFunctional ℓ).1) w = 0
  rw [map_sub, sub_apply, hsol, sub_self]

/-- Uniqueness of the weak harmonic projection. -/
public theorem harmonicProj_unique {γ : V →L[ℝ] ZΓ} {aV : V →L[ℝ] V →L[ℝ] ℝ}
    (hcoerc : IsCoercive (dirichletKerForm γ aV)) {u v : V}
    (htr : γ v = γ u) (hharm : ∀ w ∈ traceKerSubmodule γ, aV v w = 0) :
    v = harmonicProj hcoerc u := by
  let d : traceKerSubmodule γ := ⟨v - harmonicProj hcoerc u, by
    rw [mem_traceKerSubmodule_iff, map_sub, htr, harmonicProj_trace, sub_self]⟩
  have hd0 : aV d.1 d.1 = 0 := by
    have h1 : aV v d.1 = 0 := hharm d.1 d.2
    have h2 : aV (harmonicProj hcoerc u) d.1 = 0 := harmonicProj_orthogonal hcoerc u d.2
    have hsub : aV d.1 d.1 = aV v d.1 - aV (harmonicProj hcoerc u) d.1 :=
      congrArg (fun f : V →L[ℝ] ℝ ↦ f d.1) (map_sub aV v (harmonicProj hcoerc u))
    rw [hsub, h1, h2, sub_self]
  obtain ⟨α, hα, hle⟩ := hcoerc
  have hnorm0 : ‖d‖ = 0 := by
    have h := hle d
    rw [dirichletKerForm_apply, hd0] at h
    have hsq : ‖d‖ ^ 2 ≤ 0 := nonpos_of_mul_nonpos_right (by simpa [sq, mul_assoc] using h) hα
    exact le_antisymm (by nlinarith [sq_nonneg ‖d‖]) (norm_nonneg d)
  exact sub_eq_zero.1 (congrArg Subtype.val (norm_eq_zero.1 hnorm0))

/-- Characterization of the weak harmonic projection by trace agreement and orthogonality to
`ker γ`. -/
public theorem harmonicProj_eq_iff {γ : V →L[ℝ] ZΓ} {aV : V →L[ℝ] V →L[ℝ] ℝ}
    (hcoerc : IsCoercive (dirichletKerForm γ aV)) {u v : V} :
    v = harmonicProj hcoerc u ↔ γ v = γ u ∧ ∀ w ∈ traceKerSubmodule γ, aV v w = 0 :=
  ⟨fun h ↦ h ▸ ⟨harmonicProj_trace hcoerc u, fun _ hw ↦ harmonicProj_orthogonal hcoerc u hw⟩,
    fun ⟨htr, hharm⟩ ↦ harmonicProj_unique hcoerc htr hharm⟩

@[simp]
public theorem harmonicProj_idem {γ : V →L[ℝ] ZΓ} {aV : V →L[ℝ] V →L[ℝ] ℝ}
    (hcoerc : IsCoercive (dirichletKerForm γ aV)) (u : V) :
    harmonicProj hcoerc (harmonicProj hcoerc u) = harmonicProj hcoerc u :=
  (harmonicProj_unique hcoerc (u := harmonicProj hcoerc u) (v := harmonicProj hcoerc u) rfl
    fun _ hw ↦ harmonicProj_orthogonal hcoerc u hw).symm

/-- **Orthogonal energy decomposition** for symmetric `a_V` coercive on `ker γ`. -/
public theorem harmonicProj_energy_eq_add {γ : V →L[ℝ] ZΓ} {aV : V →L[ℝ] V →L[ℝ] ℝ}
    (hcoerc : IsCoercive (dirichletKerForm γ aV))
    (hsym : ∀ x y, aV x y = aV y x) {u v : V} (htr : γ v = γ u) :
    aV v v = aV (harmonicProj hcoerc u) (harmonicProj hcoerc u) +
      aV (v - harmonicProj hcoerc u) (v - harmonicProj hcoerc u) := by
  have hd : v - harmonicProj hcoerc u ∈ traceKerSubmodule γ := by
    rw [mem_traceKerSubmodule_iff, map_sub, htr, harmonicProj_trace, sub_self]
  have horth : aV (harmonicProj hcoerc u) (v - harmonicProj hcoerc u) = 0 :=
    harmonicProj_orthogonal hcoerc u hd
  have hv : v = harmonicProj hcoerc u + (v - harmonicProj hcoerc u) := by abel
  conv_lhs => rw [hv]
  simp only [map_add, add_apply, horth, hsym _ (harmonicProj hcoerc u)]
  ring

/-- **Dirichlet energy minimality of the harmonic projection**: every `v ∈ V` with `γ v = γ u`
satisfies `a_V (P_harm u, P_harm u) ≤ a_V (v, v)`. -/
public theorem harmonicProj_energy_le {γ : V →L[ℝ] ZΓ} {aV : V →L[ℝ] V →L[ℝ] ℝ}
    (hcoerc : IsCoercive (dirichletKerForm γ aV))
    (hsym : ∀ x y, aV x y = aV y x) {u v : V} (htr : γ v = γ u) :
    aV (harmonicProj hcoerc u) (harmonicProj hcoerc u) ≤ aV v v := by
  rw [harmonicProj_energy_eq_add hcoerc hsym htr]
  have hd : v - harmonicProj hcoerc u ∈ traceKerSubmodule γ := by
    rw [mem_traceKerSubmodule_iff, map_sub, htr, harmonicProj_trace, sub_self]
  have hnn : 0 ≤ aV (v - harmonicProj hcoerc u) (v - harmonicProj hcoerc u) := by
    simpa only [dirichletKerForm_apply] using
      hcoerc.apply_self_nonneg ⟨v - harmonicProj hcoerc u, hd⟩
  linarith

/-- **Abstract harmonic extension operator** `H : Z_Γ →L[ℝ] V`: given a bounded right inverse
`R : Z_Γ →L[ℝ] V` to the trace `γ` (`γ ∘ R = id`), `harmonicExt` sends `g ∈ Z_Γ` to the unique
weakly `a_V`-harmonic element of `V` with trace `g`. -/
@[expose] public def harmonicExt {γ : V →L[ℝ] ZΓ} {aV : V →L[ℝ] V →L[ℝ] ℝ}
    (hcoerc : IsCoercive (dirichletKerForm γ aV)) (R : ZΓ →L[ℝ] V) : ZΓ →L[ℝ] V :=
  (harmonicProj hcoerc).comp R

/-- Evaluation of the harmonic extension operator. -/
public theorem harmonicExt_apply {γ : V →L[ℝ] ZΓ} {aV : V →L[ℝ] V →L[ℝ] ℝ}
    (hcoerc : IsCoercive (dirichletKerForm γ aV)) (R : ZΓ →L[ℝ] V) (g : ZΓ) :
    harmonicExt hcoerc R g = harmonicProj hcoerc (R g) := by rfl

@[simp]
public theorem harmonicExt_trace {γ : V →L[ℝ] ZΓ} {aV : V →L[ℝ] V →L[ℝ] ℝ}
    (hcoerc : IsCoercive (dirichletKerForm γ aV)) {R : ZΓ →L[ℝ] V}
    (hR : ∀ g, γ (R g) = g) (g : ZΓ) : γ (harmonicExt hcoerc R g) = g := by
  rw [harmonicExt_apply, harmonicProj_trace, hR]

/-- Weak harmonicity `a_V (H g) w = 0` for all `w ∈ ker γ`. -/
public theorem harmonicExt_orthogonal {γ : V →L[ℝ] ZΓ} {aV : V →L[ℝ] V →L[ℝ] ℝ}
    (hcoerc : IsCoercive (dirichletKerForm γ aV)) (R : ZΓ →L[ℝ] V) (g : ZΓ) {w : V}
    (hw : w ∈ traceKerSubmodule γ) : aV (harmonicExt hcoerc R g) w = 0 :=
  harmonicProj_orthogonal hcoerc (R g) hw

/-- Uniqueness of the harmonic extension (independent of the choice of recovering operator `R`). -/
public theorem harmonicExt_unique {γ : V →L[ℝ] ZΓ} {aV : V →L[ℝ] V →L[ℝ] ℝ}
    (hcoerc : IsCoercive (dirichletKerForm γ aV)) {R : ZΓ →L[ℝ] V}
    (hR : ∀ g, γ (R g) = g) {g : ZΓ} {v : V}
    (htr : γ v = g) (hharm : ∀ w ∈ traceKerSubmodule γ, aV v w = 0) :
    v = harmonicExt hcoerc R g :=
  harmonicProj_unique hcoerc (htr.trans (hR g).symm) hharm

/-- Dirichlet energy minimality: `a_V (H g, H g) ≤ a_V (v, v)` for every `v ∈ V` with `γ v = g`. -/
public theorem harmonicExt_energy_le {γ : V →L[ℝ] ZΓ} {aV : V →L[ℝ] V →L[ℝ] ℝ}
    (hcoerc : IsCoercive (dirichletKerForm γ aV)) (hsym : ∀ x y, aV x y = aV y x)
    {R : ZΓ →L[ℝ] V} (hR : ∀ g, γ (R g) = g) {g : ZΓ} {v : V} (htr : γ v = g) :
    aV (harmonicExt hcoerc R g) (harmonicExt hcoerc R g) ≤ aV v v :=
  harmonicProj_energy_le hcoerc hsym (htr.trans (hR g).symm)

/-- Orthogonality of `H g` and `v - H g` whenever `γ v = g`. -/
public theorem harmonicExt_orthogonal_sub {γ : V →L[ℝ] ZΓ} {aV : V →L[ℝ] V →L[ℝ] ℝ}
    (hcoerc : IsCoercive (dirichletKerForm γ aV)) {R : ZΓ →L[ℝ] V}
    (hR : ∀ g, γ (R g) = g) {g : ZΓ} {v : V} (htr : γ v = g) :
    aV (harmonicExt hcoerc R g) (v - harmonicExt hcoerc R g) = 0 :=
  harmonicExt_orthogonal hcoerc R g (by
    rw [mem_traceKerSubmodule_iff, map_sub, htr, harmonicExt_trace hcoerc hR, sub_self])

/-- Operator norm bound for the harmonic extension operator. -/
public theorem norm_harmonicExt_le {γ : V →L[ℝ] ZΓ} {aV : V →L[ℝ] V →L[ℝ] ℝ}
    (hcoerc : IsCoercive (dirichletKerForm γ aV)) (R : ZΓ →L[ℝ] V) (g : ZΓ) :
    ‖harmonicExt hcoerc R g‖ ≤ ‖harmonicExt hcoerc R‖ * ‖g‖ :=
  (harmonicExt hcoerc R).le_opNorm g

end HarmonicExtension

/-! ### Part 5: Concrete smooth bounded domain instantiation -/

section SmoothDomainInstantiation

open TauCeti TauCeti.PDE

/-- **Dirichlet bilinear form on `W^{1,2}(Ω)`**:
`(u, v) ↦ ⟪∇u, ∇v⟫_{L²(Ω)} = ∫_Ω ⟪∇u(x), ∇v(x)⟫_ℝ dx`. -/
public def w1pDirichletForm {n : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin n))) :
    W1p (volume : Measure (EuclideanSpace ℝ (Fin n))) Ω 2 →L[ℝ]
      W1p (volume : Measure (EuclideanSpace ℝ (Fin n))) Ω 2 →L[ℝ] ℝ :=
  (innerSL ℝ).bilinearComp W1p.gradientL W1p.gradientL

@[simp]
public theorem w1pDirichletForm_apply {n : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin n)))
    (u v : W1p (volume : Measure (EuclideanSpace ℝ (Fin n))) Ω 2) :
    w1pDirichletForm Ω u v = ⟪W1p.gradient u, W1p.gradient v⟫_ℝ := by
  rw [w1pDirichletForm, ContinuousLinearMap.bilinearComp_apply, innerSL_apply_apply,
    W1p.gradientL_apply, W1p.gradientL_apply]

/-- Integral representation of the Dirichlet form on `W^{1,2}(Ω)`. -/
public theorem w1pDirichletForm_eq_integral {n : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin n)))
    (u v : W1p (volume : Measure (EuclideanSpace ℝ (Fin n))) Ω 2) :
    w1pDirichletForm Ω u v =
      ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
        ⟪W1p.gradient u x, W1p.gradient v x⟫_ℝ := by
  rw [w1pDirichletForm_apply, L2.inner_def]

/-- Symmetry of the `W^{1,2}(Ω)` Dirichlet form. -/
public theorem w1pDirichletForm_symm {n : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin n)))
    (u v : W1p (volume : Measure (EuclideanSpace ℝ (Fin n))) Ω 2) :
    w1pDirichletForm Ω u v = w1pDirichletForm Ω v u := by
  rw [w1pDirichletForm_apply, w1pDirichletForm_apply, real_inner_comm]

/-- Diagonal value of the `W^{1,2}(Ω)` Dirichlet form equals `‖∇u‖²_{L²(Ω)}`. -/
public theorem w1pDirichletForm_self_eq_norm_sq {n : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin n)))
    (u : W1p (volume : Measure (EuclideanSpace ℝ (Fin n))) Ω 2) :
    w1pDirichletForm Ω u u = ‖W1p.gradient u‖ ^ 2 := by
  rw [w1pDirichletForm_apply, real_inner_self_eq_norm_sq]

/-- On any smooth bounded domain `Ω ⊆ ℝⁿ` (`n ≥ 2`), the trace kernel `ker (smoothDomainTrace)`
equals `w1p0Submodule volume Ω 2`. -/
public theorem traceKerSubmodule_smoothDomainTrace_eq_w1p0 {n : ℕ} (hn : 2 ≤ n)
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsSmoothBoundedDomain (Ω : Set (EuclideanSpace ℝ (Fin n)))) :
    traceKerSubmodule (smoothDomainTrace hn hΩ) = (w1p0Submodule volume Ω 2).toSubmodule := by
  ext u
  rw [mem_traceKerSubmodule_iff, ← mem_w1p0Submodule_iff_smoothDomainTrace_eq_zero hn hΩ]
  rfl

private theorem w1p0_norm_sq_le_of_isBounded {n : ℕ} (hn : 1 ≤ n)
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hB : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n)))) :
    ∃ C : ℝ, 0 < C ∧ ∀ u : W1p (volume : Measure (EuclideanSpace ℝ (Fin n))) Ω 2,
      u ∈ w1p0Submodule volume Ω 2 → ‖u‖ ^ 2 ≤ C * ‖W1p.gradient u‖ ^ 2 := by
  cases n with
  | zero => omega
  | succ m =>
    obtain ⟨R, hR⟩ := hB.subset_ball (0 : EuclideanSpace ℝ (Fin (m + 1)))
    refine ⟨1 + (2 * max R 1) ^ 2, by positivity, fun u hu0 ↦ ?_⟩
    have hball : (Ω : Set (EuclideanSpace ℝ (Fin (m + 1)))) ⊆ Metric.ball 0 (max R 1) :=
      hR.trans (Metric.ball_subset_ball (le_max_left R 1))
    have hpoinc : ‖W1p.value u‖ ≤ 2 * max R 1 * ‖W1p.gradient u‖ :=
      W1p.norm_value_le_mul_norm_gradient_of_subset_ball hball hu0
    have hpoinc_sq : ‖W1p.value u‖ ^ 2 ≤ (2 * max R 1) ^ 2 * ‖W1p.gradient u‖ ^ 2 := by
      have := pow_le_pow_left₀ (norm_nonneg _) hpoinc 2
      rwa [mul_pow] at this
    have h1 := W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq u
    linarith

/-- **Coercivity of the Dirichlet form on `ker (smoothDomainTrace)`** for any smooth bounded
domain `Ω ⊆ ℝⁿ` (`n ≥ 2`), derived from Friedrichs–Poincaré on `W^{1,2}_0(Ω)`. -/
public theorem isCoercive_w1pDirichletForm_on_w1p0 {n : ℕ} (hn : 2 ≤ n)
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsSmoothBoundedDomain (Ω : Set (EuclideanSpace ℝ (Fin n)))) :
    IsCoercive (dirichletKerForm (smoothDomainTrace hn hΩ) (w1pDirichletForm Ω)) := by
  obtain ⟨C, hC_pos, hP⟩ := w1p0_norm_sq_le_of_isBounded (by omega) hΩ.isBounded
  refine isCoercive_dirichletKerForm hC_pos fun u hu ↦ ?_
  rw [w1pDirichletForm_self_eq_norm_sq]
  exact hP u ((mem_w1p0Submodule_iff_smoothDomainTrace_eq_zero hn hΩ u).2 hu)

/-- **Concrete harmonic projection on `W^{1,2}(Ω)`** for a smooth bounded domain `Ω ⊆ ℝⁿ`
(`n ≥ 2`): sends `u ∈ W^{1,2}(Ω)` to the unique weakly harmonic function in `W^{1,2}(Ω)` having
the same `smoothDomainTrace` as `u`. -/
@[expose] public def smoothDomainHarmonicProj {n : ℕ} (hn : 2 ≤ n)
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsSmoothBoundedDomain (Ω : Set (EuclideanSpace ℝ (Fin n)))) :
    W1p (volume : Measure (EuclideanSpace ℝ (Fin n))) Ω 2 →L[ℝ]
      W1p (volume : Measure (EuclideanSpace ℝ (Fin n))) Ω 2 :=
  harmonicProj (isCoercive_w1pDirichletForm_on_w1p0 hn hΩ)

@[simp]
public theorem smoothDomainHarmonicProj_trace {n : ℕ} (hn : 2 ≤ n)
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsSmoothBoundedDomain (Ω : Set (EuclideanSpace ℝ (Fin n))))
    (u : W1p (volume : Measure (EuclideanSpace ℝ (Fin n))) Ω 2) :
    smoothDomainTrace hn hΩ (smoothDomainHarmonicProj hn hΩ u) = smoothDomainTrace hn hΩ u :=
  harmonicProj_trace (isCoercive_w1pDirichletForm_on_w1p0 hn hΩ) u

/-- Weak harmonicity of `smoothDomainHarmonicProj`: `∫_Ω ⟪∇(P_harm u), ∇w⟫ = 0` for all
`w ∈ W^{1,2}_0(Ω)`. -/
public theorem smoothDomainHarmonicProj_orthogonal {n : ℕ} (hn : 2 ≤ n)
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsSmoothBoundedDomain (Ω : Set (EuclideanSpace ℝ (Fin n))))
    (u : W1p (volume : Measure (EuclideanSpace ℝ (Fin n))) Ω 2)
    {w : W1p (volume : Measure (EuclideanSpace ℝ (Fin n))) Ω 2}
    (hw : w ∈ w1p0Submodule volume Ω 2) :
    ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
      ⟪W1p.gradient (smoothDomainHarmonicProj hn hΩ u) x, W1p.gradient w x⟫_ℝ = 0 := by
  rw [← w1pDirichletForm_eq_integral]
  exact harmonicProj_orthogonal (isCoercive_w1pDirichletForm_on_w1p0 hn hΩ) u
    ((mem_traceKerSubmodule_iff _).2
      ((mem_w1p0Submodule_iff_smoothDomainTrace_eq_zero hn hΩ w).1 hw))

/-- Dirichlet energy minimality of `smoothDomainHarmonicProj` among functions with the same
boundary trace. -/
public theorem smoothDomainHarmonicProj_energy_le {n : ℕ} (hn : 2 ≤ n)
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsSmoothBoundedDomain (Ω : Set (EuclideanSpace ℝ (Fin n))))
    {u v : W1p (volume : Measure (EuclideanSpace ℝ (Fin n))) Ω 2}
    (htr : smoothDomainTrace hn hΩ v = smoothDomainTrace hn hΩ u) :
    ‖W1p.gradient (smoothDomainHarmonicProj hn hΩ u)‖ ^ 2 ≤ ‖W1p.gradient v‖ ^ 2 := by
  rw [← w1pDirichletForm_self_eq_norm_sq, ← w1pDirichletForm_self_eq_norm_sq]
  exact harmonicProj_energy_le (isCoercive_w1pDirichletForm_on_w1p0 hn hΩ)
    (w1pDirichletForm_symm Ω) htr

/-- **Existence and uniqueness of harmonic lifts on smooth bounded domains**: every
`u ∈ W^{1,2}(Ω)` admits a unique harmonic lift `h ∈ W^{1,2}(Ω)` with the same boundary trace and
`∫_Ω ⟪∇h, ∇w⟫ = 0` for all `w ∈ W^{1,2}_0(Ω)`. -/
public theorem existsUnique_smoothDomainHarmonicLift {n : ℕ} (hn : 2 ≤ n)
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsSmoothBoundedDomain (Ω : Set (EuclideanSpace ℝ (Fin n))))
    (u : W1p (volume : Measure (EuclideanSpace ℝ (Fin n))) Ω 2) :
    ∃! h : W1p (volume : Measure (EuclideanSpace ℝ (Fin n))) Ω 2,
      smoothDomainTrace hn hΩ h = smoothDomainTrace hn hΩ u ∧
      ∀ w ∈ w1p0Submodule volume Ω 2,
        ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
          ⟪W1p.gradient h x, W1p.gradient w x⟫_ℝ = 0 := by
  refine ⟨smoothDomainHarmonicProj hn hΩ u,
    ⟨smoothDomainHarmonicProj_trace hn hΩ u,
      fun w hw ↦ smoothDomainHarmonicProj_orthogonal hn hΩ u hw⟩,
    fun h ⟨htr, hharm⟩ ↦ harmonicProj_unique (isCoercive_w1pDirichletForm_on_w1p0 hn hΩ) htr ?_⟩
  intro w hw
  rw [w1pDirichletForm_eq_integral]
  exact hharm w ((mem_w1p0Submodule_iff_smoothDomainTrace_eq_zero hn hΩ w).2
    ((mem_traceKerSubmodule_iff _).1 hw))

end SmoothDomainInstantiation

/-! ### Part 6: Sharpness counterexample -/

section Counterexamples

/-- **Sharpness counterexample**: omitting the zero-mean constraint (`m = 0`) destroys uniqueness
and coercivity for the Neumann form `a(x, y) = (x₀ - x₁)(y₀ - y₁)` on `ℝ²`, since constant vectors
`(c, c)` lie in the kernel of `a`. -/
public theorem not_unique_without_zeroMean :
    let diffL : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
      EuclideanSpace.proj (0 : Fin 2) - EuclideanSpace.proj (1 : Fin 2)
    let a : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
      (ContinuousLinearMap.mul ℝ ℝ).bilinearComp diffL diffL
    ¬ IsCoercive (boundaryNeumannForm a (0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)) ∧
    ∃ u₁ u₂ : EuclideanSpace ℝ (Fin 2), u₁ ≠ u₂ ∧ ∀ w, a u₁ w = a u₂ w := by
  intro diffL a
  have ha : ∀ x y : EuclideanSpace ℝ (Fin 2), a x y = (x 0 - x 1) * (y 0 - y 1) := fun _ _ ↦ rfl
  let c : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 1]
  have hc_ne : c ≠ 0 := fun h ↦ by
    have := congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) h
    norm_num [c] at this
  constructor
  · rintro ⟨α, hα, hle⟩
    have hmem : c ∈ zeroMeanSubmodule (0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) := by
      rw [mem_zeroMeanSubmodule_iff]; rfl
    have h := hle ⟨c, hmem⟩
    rw [boundaryNeumannForm_apply, ha] at h
    have hzero : (c 0 - c 1) * (c 0 - c 1) = 0 := by simp [c]
    rw [hzero] at h
    have hpos : 0 < ‖(⟨c, hmem⟩ : zeroMeanSubmodule (0 : _ →L[ℝ] ℝ))‖ :=
      norm_pos_iff.2 fun h0 ↦ hc_ne (congrArg Subtype.val h0)
    nlinarith [mul_pos hα hpos]
  · exact ⟨0, c, hc_ne.symm, fun w ↦ by rw [ha, ha]; simp [c]⟩

end Counterexamples

end PaperLib.Analysis.PDE
