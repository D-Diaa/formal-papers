/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Poisson.DiracStructure.Linear
public import PaperLib.Geometry.Complex.GeneralizedComplex.Manifold
public import Mathlib.Topology.Algebra.Module.Spaces.ContinuousLinearMap
public import TauCeti.Geometry.Manifold.MFDeriv.Curve

/-!
# Modulated and Unported Dirac Structures on Smooth Manifolds

Manifold-level theory of modulated and unported Dirac structures (Courant 1990; Courant--Weinstein
1988; van der Schaft--Jeltsema 2014), built on `PaperLib.DiracGeometry.LinearDiracStructure` and
`PaperLib.DiracGeometry.IsLinearDiracStructure` from
`PaperLib.Geometry.Poisson.DiracStructure.Linear`.

Given a manifold `M` modelled on a finite-dimensional real normed space `E` and an auxiliary
finite-dimensional real port/resistive fiber `W`, a *modulated Dirac structure* assigns to each
point `x : M` a linear Dirac structure on `TangentSpace I x × W`. Setting `W = PUnit` or using the
dedicated unported structure `PaperLib.DiracGeometry.DiracStructure I M` recovers standard Dirac
structures on `M` via `PaperLib.DiracGeometry.DiracStructure.toModulatedDiracStructure`.

Using the canonical continuous linear equivalence `PaperLib.DiracGeometry.prodDualContinuousEquiv`
identifying `StrongDual ℝ (V × W)` with `StrongDual ℝ V × StrongDual ℝ W`, pointwise power
conservation yields the curve power-balance identity
`PaperLib.DiracGeometry.hasDerivWithinAt_comp_curve_of_modulatedDirac`: for a differentiable
Hamiltonian `H : M → ℝ` and a differentiable curve `x : ℝ → M` on `[t₀, t_end]`, membership of
`((-x'(t), w_f t), (dH(x t), w_e t))` in `D.atPoint (x t)` implies
`HasDerivWithinAt (fun τ ↦ H (x τ)) (w_e t (w_f t)) (Set.Icc t₀ t_end) t`.

## Main definitions

* `PaperLib.DiracGeometry.continuousDualEquivDual`,
  `PaperLib.DiracGeometry.LinearDiracStructure.ofTVSSkewDual`,
  `PaperLib.DiracGeometry.LinearDiracStructure.ofTVSSkewPrimal`,
  `PaperLib.DiracGeometry.LinearDiracStructure.prodPUnit`.
* `PaperLib.DiracGeometry.IsModulatedDiracStructure`,
  `PaperLib.DiracGeometry.ModulatedDiracStructure` (`atPoint`, `ofSubmoduleFamily`,
  `ofContinuousSkewDual`, `ofContinuousSkewPrimal`, `ofAltBilinForm`, `bFieldTransform`).
* `PaperLib.DiracGeometry.IsDiracStructure`,
  `PaperLib.DiracGeometry.DiracStructure` (`atPoint`, `ofSubmoduleFamily`,
  `toModulatedDiracStructure`, `ofContinuousSkewDual`, `ofContinuousSkewPrimal`, `ofAltBilinForm`,
  `ofSmoothTwoForm`, `bFieldTransform`).
* `PaperLib.DiracGeometry.prodDualContinuousEquiv`: split duality equivalence for products of
  topological vector spaces.
* Circle constructions on `AddCircle p`: `PaperLib.DiracGeometry.circleTangentEquiv`,
  `PaperLib.DiracGeometry.addCircleModulatedSkewOp`,
  `PaperLib.DiracGeometry.addCircleModulatedDirac`,
  `PaperLib.DiracGeometry.addCircleTangentDirac`,
  `PaperLib.DiracGeometry.addCircleCotangentDirac`.

## Main results

* `PaperLib.DiracGeometry.ModulatedDiracStructure.power_conserving`,
  `PaperLib.DiracGeometry.ModulatedDiracStructure.pairing_eq_zero`,
  `PaperLib.DiracGeometry.ModulatedDiracStructure.bFieldTransform_bFieldTransform`.
* `PaperLib.DiracGeometry.DiracStructure.power_conserving`,
  `PaperLib.DiracGeometry.DiracStructure.pairing_eq_zero`,
  `PaperLib.DiracGeometry.DiracStructure.bFieldTransform_bFieldTransform`.
* `PaperLib.DiracGeometry.hasDerivWithinAt_comp_curve_of_modulatedDirac_within`,
  `PaperLib.DiracGeometry.hasDerivWithinAt_comp_curve_of_modulatedDirac`,
  `PaperLib.DiracGeometry.hasDerivWithinAt_comp_curve_of_dirac`: curve power-balance and energy
  conservation identities.
* `PaperLib.DiracGeometry.isModulatedDiracStructure_addCircleModulatedDirac`.

## References

* T. J. Courant, *Dirac manifolds*, Trans. Amer. Math. Soc. 319 (1990), 631--661,
  doi:10.1090/s0002-9947-1990-0998124-1.
* M. Gualtieri, *Generalized complex geometry*, Ann. of Math. (2) 174 (2011), 75--123,
  doi:10.4007/annals.2011.174.1.3.
* A. J. van der Schaft and B. M. Maschke, *Port-Hamiltonian systems on graphs*,
  SIAM J. Control Optim. 51 (2013), 906--937, doi:10.1137/110840091.
* A. J. van der Schaft and D. Jeltsema, *Port-Hamiltonian systems theory: an introductory
  overview*, Found. Trends Syst. Control 1 (2014), 173--378, doi:10.1561/2600000002.
-/

public noncomputable section

open scoped ContDiff Manifold

namespace PaperLib.DiracGeometry

open TauCeti

section TopologicalDualBridge

/-- On a finite-dimensional Hausdorff real topological vector space `V` (such as a manifold
tangent space `TangentSpace I x`), the continuous dual `StrongDual ℝ V` is canonically linearly
equivalent to the algebraic dual `Module.Dual ℝ V`. -/
@[expose] def continuousDualEquivDual (V : Type*)
    [AddCommGroup V] [Module ℝ V] [TopologicalSpace V] [IsTopologicalAddGroup V]
    [ContinuousSMul ℝ V] [T2Space V] [FiniteDimensional ℝ V] :
    StrongDual ℝ V ≃ₗ[ℝ] Module.Dual ℝ V where
  toFun := ContinuousLinearMap.toLinearMap
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun := LinearMap.toContinuousLinearMap
  left_inv _ := ContinuousLinearMap.ext fun _ ↦ rfl
  right_inv _ := LinearMap.ext fun _ ↦ rfl

@[simp] lemma continuousDualEquivDual_apply {V : Type*}
    [AddCommGroup V] [Module ℝ V] [TopologicalSpace V] [IsTopologicalAddGroup V]
    [ContinuousSMul ℝ V] [T2Space V] [FiniteDimensional ℝ V] (α : StrongDual ℝ V) :
    continuousDualEquivDual V α = α.toLinearMap := rfl

@[simp] lemma continuousDualEquivDual_symm_apply {V : Type*}
    [AddCommGroup V] [Module ℝ V] [TopologicalSpace V] [IsTopologicalAddGroup V]
    [ContinuousSMul ℝ V] [T2Space V] [FiniteDimensional ℝ V] (α : Module.Dual ℝ V) :
    (continuousDualEquivDual V).symm α = α.toContinuousLinearMap := rfl

namespace LinearDiracStructure

/-- The linear Dirac structure induced by a skew-symmetric continuous linear map
`L : V →L[ℝ] StrongDual ℝ V` on a finite-dimensional Hausdorff real topological vector space
`V`. -/
@[expose] def ofTVSSkewDual {V : Type*}
    [AddCommGroup V] [Module ℝ V] [TopologicalSpace V] [IsTopologicalAddGroup V]
    [ContinuousSMul ℝ V] [T2Space V] [FiniteDimensional ℝ V]
    (L : V →L[ℝ] StrongDual ℝ V) (hL : ∀ x y, L x y = -L y x) :
    LinearDiracStructure V :=
  ofSkewDual ((continuousDualEquivDual V).toLinearMap.comp L.toLinearMap) fun x y ↦ hL x y

@[simp] lemma mem_ofTVSSkewDual_iff {V : Type*}
    [AddCommGroup V] [Module ℝ V] [TopologicalSpace V] [IsTopologicalAddGroup V]
    [ContinuousSMul ℝ V] [T2Space V] [FiniteDimensional ℝ V]
    (L : V →L[ℝ] StrongDual ℝ V) (hL : ∀ x y, L x y = -L y x)
    (f : V) (e : StrongDual ℝ V) :
    (f, e.toLinearMap) ∈ ofTVSSkewDual L hL ↔ e = L f := by
  have h : (f, e.toLinearMap) ∈ ofTVSSkewDual L hL ↔
      e.toLinearMap = (L f).toLinearMap := Iff.rfl
  rw [h]
  exact ⟨fun he ↦ ContinuousLinearMap.ext fun x ↦ LinearMap.congr_fun he x,
    fun he ↦ he ▸ rfl⟩

/-- The linear Dirac structure induced by a skew-symmetric continuous linear map
`K : StrongDual ℝ V →L[ℝ] V` on a finite-dimensional Hausdorff real topological vector space
`V`. -/
@[expose] def ofTVSSkewPrimal {V : Type*}
    [AddCommGroup V] [Module ℝ V] [TopologicalSpace V] [IsTopologicalAddGroup V]
    [ContinuousSMul ℝ V] [T2Space V] [FiniteDimensional ℝ V]
    (K : StrongDual ℝ V →L[ℝ] V) (hK : ∀ α β : StrongDual ℝ V, α (K β) = -β (K α)) :
    LinearDiracStructure V :=
  ofSkewPrimal (K.toLinearMap.comp (continuousDualEquivDual V).symm.toLinearMap) fun α β ↦
    by simpa using hK α.toContinuousLinearMap β.toContinuousLinearMap

@[simp] lemma mem_ofTVSSkewPrimal_iff {V : Type*}
    [AddCommGroup V] [Module ℝ V] [TopologicalSpace V] [IsTopologicalAddGroup V]
    [ContinuousSMul ℝ V] [T2Space V] [FiniteDimensional ℝ V]
    (K : StrongDual ℝ V →L[ℝ] V) (hK : ∀ α β : StrongDual ℝ V, α (K β) = -β (K α))
    (f : V) (e : StrongDual ℝ V) :
    (f, e.toLinearMap) ∈ ofTVSSkewPrimal K hK ↔ f = K e := by
  have h : (f, e.toLinearMap) ∈ ofTVSSkewPrimal K hK ↔
      f = K e.toLinearMap.toContinuousLinearMap := Iff.rfl
  have he : e.toLinearMap.toContinuousLinearMap = e := ContinuousLinearMap.ext fun _ ↦ rfl
  rw [h, he]

end LinearDiracStructure

end TopologicalDualBridge

section ModulatedDirac

/-- A pointwise family `D` of real subspaces of
`(TangentSpace I x × W) × Module.Dual ℝ (TangentSpace I x × W)` is a *modulated Dirac structure*
on `M` with auxiliary port fiber `W` if `D x` is a linear Dirac structure at every `x : M`. -/
@[expose] def IsModulatedDiracStructure
    {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    (I : ModelWithCorners ℝ E H) (M : Type*) [TopologicalSpace M] [ChartedSpace H M]
    (W : Type*) [AddCommGroup W] [Module ℝ W]
    (D : ∀ x : M,
      Submodule ℝ ((TangentSpace I x × W) × Module.Dual ℝ (TangentSpace I x × W))) :
    Prop :=
  ∀ x : M, IsLinearDiracStructure (TangentSpace I x × W) (D x)

@[grind =] theorem isModulatedDiracStructure_iff
    {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    {W : Type*} [AddCommGroup W] [Module ℝ W]
    (D : ∀ x : M,
      Submodule ℝ ((TangentSpace I x × W) × Module.Dual ℝ (TangentSpace I x × W))) :
    IsModulatedDiracStructure I M W D ↔
      ∀ x : M, IsLinearDiracStructure (TangentSpace I x × W) (D x) :=
  Iff.rfl

/-- A bundled modulated Dirac structure on a manifold `M` with finite-dimensional auxiliary port
fiber `W`, assigning to each point `x : M` a linear Dirac structure on
`TangentSpace I x × W`. -/
structure ModulatedDiracStructure
    {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    (M : Type*) [TopologicalSpace M] [ChartedSpace H M]
    (W : Type*) [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W] where
  /-- The pointwise linear Dirac structure on `TangentSpace I x × W` at `x : M`. -/
  atPoint (x : M) : LinearDiracStructure (TangentSpace I x × W)

namespace ModulatedDiracStructure

section Basic

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]

@[ext] theorem ext {D₁ D₂ : ModulatedDiracStructure I M W}
    (h : ∀ x : M, D₁.atPoint x = D₂.atPoint x) : D₁ = D₂ := by
  cases D₁; cases D₂; congr; exact funext h

/-- The underlying pointwise family of subspaces of a `ModulatedDiracStructure` satisfies
`IsModulatedDiracStructure`. -/
theorem isModulatedDiracStructure (D : ModulatedDiracStructure I M W) :
    IsModulatedDiracStructure I M W (fun x ↦ (D.atPoint x).toSubmodule) :=
  fun x ↦ (D.atPoint x).isLinearDiracStructure

/-- Pointwise power conservation: `u.2 u.1 = 0` for every `u ∈ D.atPoint x`. -/
theorem power_conserving (D : ModulatedDiracStructure I M W) (x : M)
    {u : (TangentSpace I x × W) × Module.Dual ℝ (TangentSpace I x × W)}
    (hu : u ∈ D.atPoint x) : u.2 u.1 = 0 :=
  (D.atPoint x).power_conserving u hu

/-- Any two elements of `D.atPoint x` pair to zero under `generalizedPairing`. -/
theorem pairing_eq_zero (D : ModulatedDiracStructure I M W) (x : M)
    {u v : (TangentSpace I x × W) × Module.Dual ℝ (TangentSpace I x × W)}
    (hu : u ∈ D.atPoint x) (hv : v ∈ D.atPoint x) :
    generalizedPairing u v = 0 :=
  (D.atPoint x).pairing_eq_zero hu hv

/-- Construct a `ModulatedDiracStructure I M W` from a pointwise family of subspaces satisfying
`IsModulatedDiracStructure I M W`, delegating fiberwise to
`PaperLib.DiracGeometry.LinearDiracStructure.ofSubmodule`. -/
@[expose] def ofSubmoduleFamily
    {D : ∀ x : M,
      Submodule ℝ ((TangentSpace I x × W) × Module.Dual ℝ (TangentSpace I x × W))}
    (hD : IsModulatedDiracStructure I M W D) : ModulatedDiracStructure I M W where
  atPoint x := LinearDiracStructure.ofSubmodule (hD x)

lemma atPoint_ofSubmoduleFamily
    {D : ∀ x : M,
      Submodule ℝ ((TangentSpace I x × W) × Module.Dual ℝ (TangentSpace I x × W))}
    (hD : IsModulatedDiracStructure I M W D) (x : M) :
    (ofSubmoduleFamily hD).atPoint x = LinearDiracStructure.ofSubmodule (hD x) := rfl

@[simp] lemma mem_ofSubmoduleFamily_iff
    {D : ∀ x : M,
      Submodule ℝ ((TangentSpace I x × W) × Module.Dual ℝ (TangentSpace I x × W))}
    (hD : IsModulatedDiracStructure I M W D) (x : M)
    (u : (TangentSpace I x × W) × Module.Dual ℝ (TangentSpace I x × W)) :
    u ∈ (ofSubmoduleFamily hD).atPoint x ↔ u ∈ D x :=
  LinearDiracStructure.mem_ofSubmodule_iff (hD x) u

end Basic

section Constructions

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]

/-- The modulated Dirac structure induced by a pointwise skew-symmetric continuous linear map
`L : ∀ x : M, (TangentSpace I x × W) →L[ℝ] StrongDual ℝ (TangentSpace I x × W)`. -/
@[expose] def ofContinuousSkewDual
    (L : ∀ x : M, (TangentSpace I x × W) →L[ℝ] StrongDual ℝ (TangentSpace I x × W))
    (hL : ∀ x u v, L x u v = -L x v u) : ModulatedDiracStructure I M W where
  atPoint x := LinearDiracStructure.ofTVSSkewDual (L x) (hL x)

lemma atPoint_ofContinuousSkewDual
    (L : ∀ x : M, (TangentSpace I x × W) →L[ℝ] StrongDual ℝ (TangentSpace I x × W))
    (hL : ∀ x u v, L x u v = -L x v u) (x : M) :
    (ofContinuousSkewDual L hL).atPoint x =
      LinearDiracStructure.ofTVSSkewDual (L x) (hL x) := rfl

@[simp] lemma mem_ofContinuousSkewDual_iff
    (L : ∀ x : M, (TangentSpace I x × W) →L[ℝ] StrongDual ℝ (TangentSpace I x × W))
    (hL : ∀ x u v, L x u v = -L x v u) (x : M)
    (f : TangentSpace I x × W) (e : StrongDual ℝ (TangentSpace I x × W)) :
    (f, e.toLinearMap) ∈ (ofContinuousSkewDual L hL).atPoint x ↔ e = L x f :=
  LinearDiracStructure.mem_ofTVSSkewDual_iff (L x) (hL x) f e

/-- The modulated Dirac structure induced by a pointwise skew-symmetric continuous linear map
`K : ∀ x : M, StrongDual ℝ (TangentSpace I x × W) →L[ℝ] (TangentSpace I x × W)`. -/
@[expose] def ofContinuousSkewPrimal
    (K : ∀ x : M, StrongDual ℝ (TangentSpace I x × W) →L[ℝ] (TangentSpace I x × W))
    (hK : ∀ x (α β : StrongDual ℝ (TangentSpace I x × W)), α (K x β) = -β (K x α)) :
    ModulatedDiracStructure I M W where
  atPoint x := LinearDiracStructure.ofTVSSkewPrimal (K x) (hK x)

lemma atPoint_ofContinuousSkewPrimal
    (K : ∀ x : M, StrongDual ℝ (TangentSpace I x × W) →L[ℝ] (TangentSpace I x × W))
    (hK : ∀ x (α β : StrongDual ℝ (TangentSpace I x × W)), α (K x β) = -β (K x α)) (x : M) :
    (ofContinuousSkewPrimal K hK).atPoint x =
      LinearDiracStructure.ofTVSSkewPrimal (K x) (hK x) := rfl

@[simp] lemma mem_ofContinuousSkewPrimal_iff
    (K : ∀ x : M, StrongDual ℝ (TangentSpace I x × W) →L[ℝ] (TangentSpace I x × W))
    (hK : ∀ x (α β : StrongDual ℝ (TangentSpace I x × W)), α (K x β) = -β (K x α))
    (x : M) (f : TangentSpace I x × W) (e : StrongDual ℝ (TangentSpace I x × W)) :
    (f, e.toLinearMap) ∈ (ofContinuousSkewPrimal K hK).atPoint x ↔ f = K x e :=
  LinearDiracStructure.mem_ofTVSSkewPrimal_iff (K x) (hK x) f e

/-- The presymplectic modulated Dirac structure induced by a pointwise alternating bilinear form
`σ : ∀ x : M, LinearMap.BilinForm ℝ (TangentSpace I x × W)`. -/
@[expose] def ofAltBilinForm
    (σ : ∀ x : M, LinearMap.BilinForm ℝ (TangentSpace I x × W))
    (hσ : ∀ x : M, (σ x).IsAlt) : ModulatedDiracStructure I M W where
  atPoint x := LinearDiracStructure.ofAltBilinForm (σ x) (hσ x)

lemma atPoint_ofAltBilinForm
    (σ : ∀ x : M, LinearMap.BilinForm ℝ (TangentSpace I x × W))
    (hσ : ∀ x : M, (σ x).IsAlt) (x : M) :
    (ofAltBilinForm σ hσ).atPoint x =
      LinearDiracStructure.ofAltBilinForm (σ x) (hσ x) := rfl

@[simp] lemma mem_ofAltBilinForm_iff
    (σ : ∀ x : M, LinearMap.BilinForm ℝ (TangentSpace I x × W))
    (hσ : ∀ x : M, (σ x).IsAlt) (x : M)
    (u : (TangentSpace I x × W) × Module.Dual ℝ (TangentSpace I x × W)) :
    u ∈ (ofAltBilinForm σ hσ).atPoint x ↔ u.2 = σ x u.1 := Iff.rfl

/-- The pointwise $B$-field gauge transform of a modulated Dirac structure `D` by a pointwise
alternating bilinear form `B : ∀ x : M, LinearMap.BilinForm ℝ (TangentSpace I x × W)`. -/
@[expose] def bFieldTransform (D : ModulatedDiracStructure I M W)
    (B : ∀ x : M, LinearMap.BilinForm ℝ (TangentSpace I x × W))
    (hB : ∀ x : M, (B x).IsAlt) : ModulatedDiracStructure I M W where
  atPoint x := (D.atPoint x).bFieldTransform (B x) (hB x)

lemma atPoint_bFieldTransform (D : ModulatedDiracStructure I M W)
    (B : ∀ x : M, LinearMap.BilinForm ℝ (TangentSpace I x × W))
    (hB : ∀ x : M, (B x).IsAlt) (x : M) :
    (D.bFieldTransform B hB).atPoint x =
      (D.atPoint x).bFieldTransform (B x) (hB x) := rfl

@[simp] lemma mem_bFieldTransform_iff (D : ModulatedDiracStructure I M W)
    (B : ∀ x : M, LinearMap.BilinForm ℝ (TangentSpace I x × W))
    (hB : ∀ x : M, (B x).IsAlt) (x : M)
    (u : (TangentSpace I x × W) × Module.Dual ℝ (TangentSpace I x × W)) :
    u ∈ (D.bFieldTransform B hB).atPoint x ↔
      linearBFieldGauge (-B x) u ∈ D.atPoint x :=
  LinearDiracStructure.mem_bFieldTransform_iff (D.atPoint x) (B x) (hB x) u

@[simp] lemma bFieldTransform_zero (D : ModulatedDiracStructure I M W) :
    D.bFieldTransform 0 (fun _ ↦ LinearMap.BilinForm.isAlt_zero) = D :=
  ext fun x ↦ (D.atPoint x).bFieldTransform_zero

/-- Composition of consecutive pointwise alternating $B$-field gauge transforms on a modulated
Dirac structure. -/
theorem bFieldTransform_bFieldTransform (D : ModulatedDiracStructure I M W)
    (B₁ B₂ : ∀ x : M, LinearMap.BilinForm ℝ (TangentSpace I x × W))
    (hB₁ : ∀ x : M, (B₁ x).IsAlt) (hB₂ : ∀ x : M, (B₂ x).IsAlt) :
    (D.bFieldTransform B₂ hB₂).bFieldTransform B₁ hB₁ =
      D.bFieldTransform (B₁ + B₂) fun x y ↦ by simp [hB₁ x y, hB₂ x y] :=
  ext fun x ↦ (D.atPoint x).bFieldTransform_bFieldTransform (B₁ x) (B₂ x) (hB₁ x) (hB₂ x)

end Constructions

end ModulatedDiracStructure

end ModulatedDirac

section UnportedDirac

private def prodPUnitLinearEquiv (V : Type*) [AddCommGroup V] [Module ℝ V] :
    V ≃ₗ[ℝ] V × PUnit where
  toFun v := (v, PUnit.unit)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun p := p.1
  left_inv _ := rfl
  right_inv p := by rcases p with ⟨v, ⟨⟩⟩; rfl

private def generalizedProdPUnitLinearEquiv (V : Type*) [AddCommGroup V] [Module ℝ V] :
    (V × Module.Dual ℝ V) ≃ₗ[ℝ] ((V × PUnit) × Module.Dual ℝ (V × PUnit)) where
  toFun u :=
    (prodPUnitLinearEquiv V u.1, u.2.comp (prodPUnitLinearEquiv V).symm.toLinearMap)
  map_add' _ _ := by ext <;> rfl
  map_smul' _ _ := by ext <;> rfl
  invFun w := (w.1.1, w.2.comp (prodPUnitLinearEquiv V).toLinearMap)
  left_inv _ := by ext <;> rfl
  right_inv w := by
    ext x
    · rcases w with ⟨⟨v, ⟨⟩⟩, α⟩; rfl
    · rcases w with ⟨⟨v, ⟨⟩⟩, α⟩; rfl
    · rcases x with ⟨v, ⟨⟩⟩; rfl

/-- Embed a linear Dirac structure on `V` into `V × PUnit` by pairing with the zero port
fiber `PUnit`. -/
def LinearDiracStructure.prodPUnit {V : Type*} [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] (D : LinearDiracStructure V) : LinearDiracStructure (V × PUnit) where
  toSubmodule := D.toSubmodule.map (generalizedProdPUnitLinearEquiv V).toLinearMap
  power_conserving w hw := by
    rcases Submodule.mem_map.mp hw with ⟨u, hu, rfl⟩
    exact D.power_conserving u hu
  finrank_eq := by
    change Module.finrank ℝ
        (D.toSubmodule.map (generalizedProdPUnitLinearEquiv V).toLinearMap) =
      Module.finrank ℝ (V × PUnit)
    rw [(generalizedProdPUnitLinearEquiv V).finrank_map_eq D.toSubmodule, D.finrank_eq,
      (prodPUnitLinearEquiv V).finrank_eq]

@[simp] lemma LinearDiracStructure.mem_prodPUnit_iff {V : Type*} [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] (D : LinearDiracStructure V) (f : V)
    (α : Module.Dual ℝ (V × PUnit)) :
    ((f, PUnit.unit), α) ∈ D.prodPUnit ↔
      (f, α.comp (LinearMap.inl ℝ V PUnit)) ∈ D := by
  change ((f, PUnit.unit), α) ∈
      D.toSubmodule.map (generalizedProdPUnitLinearEquiv V).toLinearMap ↔
    (f, α.comp (LinearMap.inl ℝ V PUnit)) ∈ D.toSubmodule
  rw [Submodule.mem_map]
  refine ⟨?_, fun h ↦ ⟨(f, α.comp (LinearMap.inl ℝ V PUnit)), h, ?_⟩⟩
  · rintro ⟨⟨g, β⟩, hg, hEq⟩
    have h1 : g = f := congrArg (fun p ↦ p.1.1) hEq
    have h2 : β = α.comp (LinearMap.inl ℝ V PUnit) := by
      ext v
      exact congrArg (fun p ↦ p.2 (v, PUnit.unit)) hEq
    subst h1; subst h2; exact hg
  · ext x
    · rfl
    · rfl
    · rcases x with ⟨v, ⟨⟩⟩; rfl

/-- A pointwise family `D` of real subspaces of
`TangentSpace I x × Module.Dual ℝ (TangentSpace I x)` is an unported *Dirac structure* on `M`
if `D x` is a linear Dirac structure at every `x : M`. -/
@[expose] def IsDiracStructure
    {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    (I : ModelWithCorners ℝ E H) (M : Type*) [TopologicalSpace M] [ChartedSpace H M]
    (D : ∀ x : M,
      Submodule ℝ (TangentSpace I x × Module.Dual ℝ (TangentSpace I x))) : Prop :=
  ∀ x : M, IsLinearDiracStructure (TangentSpace I x) (D x)

@[grind =] theorem isDiracStructure_iff
    {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    (D : ∀ x : M,
      Submodule ℝ (TangentSpace I x × Module.Dual ℝ (TangentSpace I x))) :
    IsDiracStructure I M D ↔
      ∀ x : M, IsLinearDiracStructure (TangentSpace I x) (D x) :=
  Iff.rfl

/-- An unported Dirac structure on a manifold `M`, assigning to each point `x : M` a linear
Dirac structure on `TangentSpace I x`. -/
structure DiracStructure
    {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    (M : Type*) [TopologicalSpace M] [ChartedSpace H M] where
  /-- The pointwise linear Dirac structure on `TangentSpace I x` at `x : M`. -/
  atPoint (x : M) : LinearDiracStructure (TangentSpace I x)

namespace DiracStructure

section Basic

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

@[ext] theorem ext {D₁ D₂ : DiracStructure I M}
    (h : ∀ x : M, D₁.atPoint x = D₂.atPoint x) : D₁ = D₂ := by
  cases D₁; cases D₂; congr; exact funext h

/-- The underlying pointwise family of subspaces of a `DiracStructure` satisfies
`IsDiracStructure`. -/
theorem isDiracStructure (D : DiracStructure I M) :
    IsDiracStructure I M (fun x ↦ (D.atPoint x).toSubmodule) :=
  fun x ↦ (D.atPoint x).isLinearDiracStructure

/-- Pointwise power conservation: `u.2 u.1 = 0` for every `u ∈ D.atPoint x`. -/
theorem power_conserving (D : DiracStructure I M) (x : M)
    {u : TangentSpace I x × Module.Dual ℝ (TangentSpace I x)}
    (hu : u ∈ D.atPoint x) : u.2 u.1 = 0 :=
  (D.atPoint x).power_conserving u hu

/-- Any two elements of `D.atPoint x` pair to zero under `generalizedPairing`. -/
theorem pairing_eq_zero (D : DiracStructure I M) (x : M)
    {u v : TangentSpace I x × Module.Dual ℝ (TangentSpace I x)}
    (hu : u ∈ D.atPoint x) (hv : v ∈ D.atPoint x) :
    generalizedPairing u v = 0 :=
  (D.atPoint x).pairing_eq_zero hu hv

/-- Construct a `DiracStructure I M` from a pointwise family of subspaces satisfying
`IsDiracStructure I M`, delegating fiberwise to
`PaperLib.DiracGeometry.LinearDiracStructure.ofSubmodule`. -/
@[expose] def ofSubmoduleFamily
    {D : ∀ x : M,
      Submodule ℝ (TangentSpace I x × Module.Dual ℝ (TangentSpace I x))}
    (hD : IsDiracStructure I M D) : DiracStructure I M where
  atPoint x := LinearDiracStructure.ofSubmodule (hD x)

lemma atPoint_ofSubmoduleFamily
    {D : ∀ x : M,
      Submodule ℝ (TangentSpace I x × Module.Dual ℝ (TangentSpace I x))}
    (hD : IsDiracStructure I M D) (x : M) :
    (ofSubmoduleFamily hD).atPoint x = LinearDiracStructure.ofSubmodule (hD x) := rfl

@[simp] lemma mem_ofSubmoduleFamily_iff
    {D : ∀ x : M,
      Submodule ℝ (TangentSpace I x × Module.Dual ℝ (TangentSpace I x))}
    (hD : IsDiracStructure I M D) (x : M)
    (u : TangentSpace I x × Module.Dual ℝ (TangentSpace I x)) :
    u ∈ (ofSubmoduleFamily hD).atPoint x ↔ u ∈ D x :=
  LinearDiracStructure.mem_ofSubmodule_iff (hD x) u

/-- Embed an unported `DiracStructure I M` as a `ModulatedDiracStructure I M PUnit` with
trivial port fiber `PUnit`. -/
@[expose] def toModulatedDiracStructure (D : DiracStructure I M) :
    ModulatedDiracStructure I M PUnit where
  atPoint x := (D.atPoint x).prodPUnit

lemma atPoint_toModulatedDiracStructure (D : DiracStructure I M) (x : M) :
    D.toModulatedDiracStructure.atPoint x = (D.atPoint x).prodPUnit := rfl

end Basic

section Constructions

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- The unported Dirac structure induced by a pointwise skew-symmetric continuous linear map
`L : ∀ x : M, TangentSpace I x →L[ℝ] StrongDual ℝ (TangentSpace I x)`. -/
@[expose] def ofContinuousSkewDual
    (L : ∀ x : M, TangentSpace I x →L[ℝ] StrongDual ℝ (TangentSpace I x))
    (hL : ∀ x u v, L x u v = -L x v u) : DiracStructure I M where
  atPoint x := LinearDiracStructure.ofTVSSkewDual (L x) (hL x)

@[simp] lemma mem_ofContinuousSkewDual_iff
    (L : ∀ x : M, TangentSpace I x →L[ℝ] StrongDual ℝ (TangentSpace I x))
    (hL : ∀ x u v, L x u v = -L x v u) (x : M)
    (f : TangentSpace I x) (e : StrongDual ℝ (TangentSpace I x)) :
    (f, e.toLinearMap) ∈ (ofContinuousSkewDual L hL).atPoint x ↔ e = L x f :=
  LinearDiracStructure.mem_ofTVSSkewDual_iff (L x) (hL x) f e

/-- The unported Dirac structure induced by a pointwise skew-symmetric continuous linear map
`K : ∀ x : M, StrongDual ℝ (TangentSpace I x) →L[ℝ] TangentSpace I x`. -/
@[expose] def ofContinuousSkewPrimal
    (K : ∀ x : M, StrongDual ℝ (TangentSpace I x) →L[ℝ] TangentSpace I x)
    (hK : ∀ x (α β : StrongDual ℝ (TangentSpace I x)), α (K x β) = -β (K x α)) :
    DiracStructure I M where
  atPoint x := LinearDiracStructure.ofTVSSkewPrimal (K x) (hK x)

@[simp] lemma mem_ofContinuousSkewPrimal_iff
    (K : ∀ x : M, StrongDual ℝ (TangentSpace I x) →L[ℝ] TangentSpace I x)
    (hK : ∀ x (α β : StrongDual ℝ (TangentSpace I x)), α (K x β) = -β (K x α))
    (x : M) (f : TangentSpace I x) (e : StrongDual ℝ (TangentSpace I x)) :
    (f, e.toLinearMap) ∈ (ofContinuousSkewPrimal K hK).atPoint x ↔ f = K x e :=
  LinearDiracStructure.mem_ofTVSSkewPrimal_iff (K x) (hK x) f e

/-- The presymplectic unported Dirac structure induced by a pointwise alternating bilinear form
`σ : ∀ x : M, LinearMap.BilinForm ℝ (TangentSpace I x)`. -/
@[expose] def ofAltBilinForm
    (σ : ∀ x : M, LinearMap.BilinForm ℝ (TangentSpace I x))
    (hσ : ∀ x : M, (σ x).IsAlt) : DiracStructure I M where
  atPoint x := LinearDiracStructure.ofAltBilinForm (σ x) (hσ x)

@[simp] lemma mem_ofAltBilinForm_iff
    (σ : ∀ x : M, LinearMap.BilinForm ℝ (TangentSpace I x))
    (hσ : ∀ x : M, (σ x).IsAlt) (x : M)
    (u : TangentSpace I x × Module.Dual ℝ (TangentSpace I x)) :
    u ∈ (ofAltBilinForm σ hσ).atPoint x ↔ u.2 = σ x u.1 := Iff.rfl

/-- The presymplectic Dirac structure on a smooth manifold `M` induced by a smooth two-form
`σ : SmoothTwoForm I M`. -/
@[expose] def ofSmoothTwoForm [IsManifold I ∞ M] (σ : SmoothTwoForm I M) :
    DiracStructure I M :=
  ofAltBilinForm (fun x ↦ σ.bilinFormAt x) (SmoothForm.isAlt_bilinFormAt σ)

@[simp] lemma mem_ofSmoothTwoForm_iff [IsManifold I ∞ M] (σ : SmoothTwoForm I M) (x : M)
    (u : TangentSpace I x × Module.Dual ℝ (TangentSpace I x)) :
    u ∈ (ofSmoothTwoForm σ).atPoint x ↔ u.2 = σ.bilinFormAt x u.1 := Iff.rfl

/-- The pointwise $B$-field gauge transform of an unported Dirac structure `D` by a pointwise
alternating bilinear form `B : ∀ x : M, LinearMap.BilinForm ℝ (TangentSpace I x)`. -/
@[expose] def bFieldTransform (D : DiracStructure I M)
    (B : ∀ x : M, LinearMap.BilinForm ℝ (TangentSpace I x))
    (hB : ∀ x : M, (B x).IsAlt) : DiracStructure I M where
  atPoint x := (D.atPoint x).bFieldTransform (B x) (hB x)

@[simp] lemma mem_bFieldTransform_iff (D : DiracStructure I M)
    (B : ∀ x : M, LinearMap.BilinForm ℝ (TangentSpace I x))
    (hB : ∀ x : M, (B x).IsAlt) (x : M)
    (u : TangentSpace I x × Module.Dual ℝ (TangentSpace I x)) :
    u ∈ (D.bFieldTransform B hB).atPoint x ↔
      linearBFieldGauge (-B x) u ∈ D.atPoint x :=
  LinearDiracStructure.mem_bFieldTransform_iff (D.atPoint x) (B x) (hB x) u

@[simp] lemma bFieldTransform_zero (D : DiracStructure I M) :
    D.bFieldTransform 0 (fun _ ↦ LinearMap.BilinForm.isAlt_zero) = D :=
  ext fun x ↦ (D.atPoint x).bFieldTransform_zero

/-- Composition of consecutive pointwise alternating $B$-field gauge transforms on an unported
Dirac structure. -/
theorem bFieldTransform_bFieldTransform (D : DiracStructure I M)
    (B₁ B₂ : ∀ x : M, LinearMap.BilinForm ℝ (TangentSpace I x))
    (hB₁ : ∀ x : M, (B₁ x).IsAlt) (hB₂ : ∀ x : M, (B₂ x).IsAlt) :
    (D.bFieldTransform B₂ hB₂).bFieldTransform B₁ hB₁ =
      D.bFieldTransform (B₁ + B₂) fun x y ↦ by simp [hB₁ x y, hB₂ x y] :=
  ext fun x ↦ (D.atPoint x).bFieldTransform_bFieldTransform (B₁ x) (B₂ x) (hB₁ x) (hB₂ x)

end Constructions

end DiracStructure

end UnportedDirac

section SplitDualityAndPowerBalance

/-- Canonical continuous linear equivalence identifying `StrongDual ℝ (V × W)` with
`StrongDual ℝ V × StrongDual ℝ W` for real topological vector spaces `V` and `W`. -/
@[expose] def prodDualContinuousEquiv (V W : Type*)
    [AddCommGroup V] [Module ℝ V] [TopologicalSpace V] [IsTopologicalAddGroup V]
    [AddCommGroup W] [Module ℝ W] [TopologicalSpace W] [IsTopologicalAddGroup W] :
    StrongDual ℝ (V × W) ≃L[ℝ] StrongDual ℝ V × StrongDual ℝ W :=
  (ContinuousLinearMap.coprodEquivL ℝ (E := V) (F := W) (G := ℝ)).symm

@[simp] lemma prodDualContinuousEquiv_symm_apply {V W : Type*}
    [AddCommGroup V] [Module ℝ V] [TopologicalSpace V] [IsTopologicalAddGroup V]
    [AddCommGroup W] [Module ℝ W] [TopologicalSpace W] [IsTopologicalAddGroup W]
    (α : StrongDual ℝ V) (β : StrongDual ℝ W) (v : V) (w : W) :
    ((prodDualContinuousEquiv V W).symm (α, β)) (v, w) = α v + β w := by
  simp [prodDualContinuousEquiv]

@[simp] lemma prodDualContinuousEquiv_apply_fst {V W : Type*}
    [AddCommGroup V] [Module ℝ V] [TopologicalSpace V] [IsTopologicalAddGroup V]
    [AddCommGroup W] [Module ℝ W] [TopologicalSpace W] [IsTopologicalAddGroup W]
    (γ : StrongDual ℝ (V × W)) (v : V) :
    (prodDualContinuousEquiv V W γ).1 v = γ (v, 0) := rfl

@[simp] lemma prodDualContinuousEquiv_apply_snd {V W : Type*}
    [AddCommGroup V] [Module ℝ V] [TopologicalSpace V] [IsTopologicalAddGroup V]
    [AddCommGroup W] [Module ℝ W] [TopologicalSpace W] [IsTopologicalAddGroup W]
    (γ : StrongDual ℝ (V × W)) (w : W) :
    (prodDualContinuousEquiv V W γ).2 w = γ (0, w) := rfl

/-- **Within-domain power-balance identity along a curve in a modulated Dirac structure.** If
`H : M → ℝ` is differentiable at `x t`, `x : ℝ → M` is differentiable within `s` at `t`, and
`((-x'(t), w_f t), (dH(x t), w_e t)) ∈ D.atPoint (x t)`, then `H ∘ x` has within-derivative
`w_e t (w_f t)` at `t`. -/
theorem hasDerivWithinAt_comp_curve_of_modulatedDirac_within
    {E H_model : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H_model] {I : ModelWithCorners ℝ E H_model}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H_model M]
    {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    (D : ModulatedDiracStructure I M W) (H : M → ℝ) (hH : MDifferentiable I 𝓘(ℝ, ℝ) H)
    (x : ℝ → M) {s : Set ℝ} {t : ℝ} (hx : MDifferentiableWithinAt 𝓘(ℝ, ℝ) I x s t)
    (w_f : ℝ → W) (w_e : ℝ → StrongDual ℝ W)
    (hmem :
      ((-TauCeti.Manifold.curveVelocityWithin I x s t, w_f t),
        continuousDualEquivDual (TangentSpace I (x t) × W)
          ((prodDualContinuousEquiv (TangentSpace I (x t)) W).symm
            (mvfderiv I H (x t), w_e t))) ∈
        D.atPoint (x t)) :
    HasDerivWithinAt (fun τ ↦ H (x τ)) (w_e t (w_f t)) s t := by
  have hpow := D.power_conserving (x t) hmem
  rw [continuousDualEquivDual_apply] at hpow
  change ((prodDualContinuousEquiv (TangentSpace I (x t)) W).symm
      ((mvfderiv I H (x t) : StrongDual ℝ (TangentSpace I (x t))), w_e t))
      (-TauCeti.Manifold.curveVelocityWithin I x s t, w_f t) = 0 at hpow
  rw [prodDualContinuousEquiv_symm_apply, map_neg] at hpow
  have hval :
      mvfderiv I H (x t) (TauCeti.Manifold.curveVelocityWithin I x s t) = w_e t (w_f t) := by
    linarith
  have hchain := TauCeti.Manifold.hasDerivWithinAt_comp_curve (hH (x t))
    (TauCeti.Manifold.hasMFDerivWithinAt_curveVelocityWithin hx)
  simpa only [Function.comp_def, hval] using hchain

/-- **Power-balance identity along a curve on `[t₀, t_end]` in a modulated Dirac structure.** -/
theorem hasDerivWithinAt_comp_curve_of_modulatedDirac
    {E H_model : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H_model] {I : ModelWithCorners ℝ E H_model}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H_model M]
    {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    (D : ModulatedDiracStructure I M W) (H : M → ℝ) (hH : MDifferentiable I 𝓘(ℝ, ℝ) H)
    (x : ℝ → M) {t₀ t_end : ℝ} (hx : MDifferentiableOn 𝓘(ℝ, ℝ) I x (Set.Icc t₀ t_end))
    (w_f : ℝ → W) (w_e : ℝ → StrongDual ℝ W) {t : ℝ} (ht : t ∈ Set.Icc t₀ t_end)
    (hmem :
      ((-TauCeti.Manifold.curveVelocityWithin I x (Set.Icc t₀ t_end) t, w_f t),
        continuousDualEquivDual (TangentSpace I (x t) × W)
          ((prodDualContinuousEquiv (TangentSpace I (x t)) W).symm
            (mvfderiv I H (x t), w_e t))) ∈
        D.atPoint (x t)) :
    HasDerivWithinAt (fun τ ↦ H (x τ)) (w_e t (w_f t)) (Set.Icc t₀ t_end) t :=
  hasDerivWithinAt_comp_curve_of_modulatedDirac_within D H hH x (hx t ht) w_f w_e hmem

/-- **Energy conservation along a curve in an unported Dirac structure.** If `H : M → ℝ` is
differentiable, `x : ℝ → M` is differentiable on `[t₀, t_end]`, and
`(-x'(t), dH(x t)) ∈ D.atPoint (x t)`, then `H ∘ x` has zero within-derivative at `t`. -/
theorem hasDerivWithinAt_comp_curve_of_dirac
    {E H_model : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H_model] {I : ModelWithCorners ℝ E H_model}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H_model M]
    (D : DiracStructure I M) (H : M → ℝ) (hH : MDifferentiable I 𝓘(ℝ, ℝ) H)
    (x : ℝ → M) {t₀ t_end : ℝ} (hx : MDifferentiableOn 𝓘(ℝ, ℝ) I x (Set.Icc t₀ t_end))
    {t : ℝ} (ht : t ∈ Set.Icc t₀ t_end)
    (hmem :
      (-TauCeti.Manifold.curveVelocityWithin I x (Set.Icc t₀ t_end) t,
        continuousDualEquivDual (TangentSpace I (x t)) (mvfderiv I H (x t))) ∈
        D.atPoint (x t)) :
    HasDerivWithinAt (fun τ ↦ H (x τ)) 0 (Set.Icc t₀ t_end) t := by
  have hpow := D.power_conserving (x t) hmem
  rw [continuousDualEquivDual_apply, ContinuousLinearMap.coe_coe, map_neg] at hpow
  have hval :
      mvfderiv I H (x t) (TauCeti.Manifold.curveVelocityWithin I x (Set.Icc t₀ t_end) t) = 0 :=
    congrArg (fun r : ℝ ↦ (r : TangentSpace 𝓘(ℝ, ℝ) (H (x t)))) (by linarith)
  have hchain := TauCeti.Manifold.hasDerivWithinAt_comp_curve (hH (x t))
    (TauCeti.Manifold.hasMFDerivWithinAt_curveVelocityWithin (hx t ht))
  simpa only [Function.comp_def, hval] using hchain

end SplitDualityAndPowerBalance

section Witnesses

/-- Canonical continuous linear equivalence identifying `TangentSpace 𝓘(ℝ) x` on `AddCircle p`
with `ℝ`. -/
@[expose] def circleTangentEquiv (p : ℝ) [Fact (0 < p)] (x : AddCircle p) :
    TangentSpace 𝓘(ℝ) x ≃L[ℝ] ℝ :=
  ContinuousLinearEquiv.refl ℝ ℝ

/-- Skew-symmetric coupling operator on `TangentSpace 𝓘(ℝ) x × ℝ` for `x : AddCircle p`,
sending `(v, w)` to `(v', w') ↦ v * w' - w * v'`. -/
@[expose] def addCircleModulatedSkewOp (p : ℝ) [Fact (0 < p)]
    (x : AddCircle p) :
    (TangentSpace 𝓘(ℝ) x × ℝ) →L[ℝ] StrongDual ℝ (TangentSpace 𝓘(ℝ) x × ℝ) :=
  let e := circleTangentEquiv p x
  LinearMap.toContinuousLinearMap
    { toFun := fun u ↦
        LinearMap.toContinuousLinearMap
          { toFun := fun v ↦ e u.1 * v.2 - u.2 * e v.1
            map_add' := fun v₁ v₂ ↦ by
              simp only [Prod.fst_add, Prod.snd_add, map_add]
              ring
            map_smul' := fun c v ↦ by
              simp only [Prod.smul_fst, Prod.smul_snd, map_smul, smul_eq_mul, RingHom.id_apply]
              ring }
      map_add' := fun u₁ u₂ ↦ ContinuousLinearMap.ext fun v ↦ by
        change e (u₁ + u₂).1 * v.2 - (u₁ + u₂).2 * e v.1 =
          (e u₁.1 * v.2 - u₁.2 * e v.1) + (e u₂.1 * v.2 - u₂.2 * e v.1)
        simp only [Prod.fst_add, Prod.snd_add, map_add]
        ring
      map_smul' := fun c u ↦ ContinuousLinearMap.ext fun v ↦ by
        change e (c • u).1 * v.2 - (c • u).2 * e v.1 =
          c * (e u.1 * v.2 - u.2 * e v.1)
        simp only [Prod.smul_fst, Prod.smul_snd, map_smul, smul_eq_mul]
        ring }

@[simp] lemma addCircleModulatedSkewOp_apply (p : ℝ) [Fact (0 < p)]
    (x : AddCircle p) (u v : TangentSpace 𝓘(ℝ) x × ℝ) :
    addCircleModulatedSkewOp p x u v =
      (circleTangentEquiv p x u.1) * v.2 - u.2 * (circleTangentEquiv p x v.1) := rfl

/-- Nontrivial modulated Dirac structure on the compact 1-manifold `AddCircle p` with port
fiber `ℝ`, defined as the graph of `addCircleModulatedSkewOp p`. -/
@[expose] def addCircleModulatedDirac (p : ℝ) [Fact (0 < p)] :
    ModulatedDiracStructure 𝓘(ℝ) (AddCircle p) ℝ :=
  ModulatedDiracStructure.ofContinuousSkewDual (addCircleModulatedSkewOp p) fun _ u v ↦ by
    simp only [addCircleModulatedSkewOp_apply]
    ring

/-- `addCircleModulatedDirac p` satisfies `IsModulatedDiracStructure`. -/
theorem isModulatedDiracStructure_addCircleModulatedDirac (p : ℝ) [Fact (0 < p)] :
    IsModulatedDiracStructure 𝓘(ℝ) (AddCircle p) ℝ
      (fun x ↦ ((addCircleModulatedDirac p).atPoint x).toSubmodule) :=
  (addCircleModulatedDirac p).isModulatedDiracStructure

/-- The canonical tangent-bundle unported Dirac structure `T(AddCircle p) ⊕ {0}` on
`AddCircle p`. -/
@[expose] def addCircleTangentDirac (p : ℝ) [Fact (0 < p)] :
    DiracStructure 𝓘(ℝ) (AddCircle p) :=
  DiracStructure.ofContinuousSkewDual (fun _ ↦ 0) fun _ _ _ ↦ by simp

/-- The canonical cotangent-bundle unported Dirac structure `{0} ⊕ T*(AddCircle p)` on
`AddCircle p`. -/
@[expose] def addCircleCotangentDirac (p : ℝ) [Fact (0 < p)] :
    DiracStructure 𝓘(ℝ) (AddCircle p) :=
  DiracStructure.ofContinuousSkewPrimal (fun _ ↦ 0) fun _ _ _ ↦ by simp

/-- Concrete witness on `AddCircle p` (`p > 0`): it is a compact, boundaryless, nontrivial smooth
1-manifold admitting both a nontrivial modulated Dirac structure (of fiber dimension `2`) and two
distinct nontrivial unported Dirac structures (of fiber dimension `1`). -/
private theorem addCircle_dirac_witness (p : ℝ) [hp : Fact (0 < p)] :
    CompactSpace (AddCircle p) ∧
      BoundarylessManifold 𝓘(ℝ) (AddCircle p) ∧
      Nontrivial (AddCircle p) ∧
      IsModulatedDiracStructure 𝓘(ℝ) (AddCircle p) ℝ
        (fun x ↦ ((addCircleModulatedDirac p).atPoint x).toSubmodule) ∧
      (∀ x : AddCircle p,
        ((addCircleModulatedDirac p).atPoint x).toSubmodule ≠ ⊥ ∧
        ((addCircleModulatedDirac p).atPoint x).toSubmodule ≠ ⊤ ∧
        Module.finrank ℝ ((addCircleModulatedDirac p).atPoint x).toSubmodule = 2) ∧
      addCircleTangentDirac p ≠ addCircleCotangentDirac p := by
  have hnt : Nontrivial (AddCircle p) := by
    refine ⟨⟨(0 : AddCircle p), ((p / 2 : ℝ) : AddCircle p), ?_⟩⟩
    intro h
    have h0 : ((0 : ℝ) : AddCircle p) = ((p / 2 : ℝ) : AddCircle p) := h
    rw [AddCircle.coe_eq_coe_iff_of_mem_Ico
      ⟨le_rfl, by simp [hp.out]⟩ ⟨by linarith [hp.out], by linarith [hp.out]⟩] at h0
    linarith [hp.out]
  refine ⟨inferInstance, inferInstance, hnt,
    isModulatedDiracStructure_addCircleModulatedDirac p, fun x ↦ ?_, fun hEq ↦ ?_⟩
  · let u₀ : TangentSpace 𝓘(ℝ) x × ℝ := ((circleTangentEquiv p x).symm 1, (0 : ℝ))
    have hmem : (u₀, (addCircleModulatedSkewOp p x u₀).toLinearMap) ∈
        (addCircleModulatedDirac p).atPoint x := by
      rw [addCircleModulatedDirac, ModulatedDiracStructure.mem_ofContinuousSkewDual_iff]
    have hne_bot : ((addCircleModulatedDirac p).atPoint x).toSubmodule ≠ ⊥ := by
      intro hbot
      rw [← LinearDiracStructure.mem_toSubmodule, hbot, Submodule.mem_bot] at hmem
      have h0 : circleTangentEquiv p x u₀.1 = circleTangentEquiv p x 0 :=
        congrArg (fun q ↦ circleTangentEquiv p x q.1.1) hmem
      simp [u₀] at h0
    have hnot_mem : (u₀, (0 : StrongDual ℝ (TangentSpace 𝓘(ℝ) x × ℝ)).toLinearMap) ∉
        (addCircleModulatedDirac p).atPoint x := by
      rw [addCircleModulatedDirac, ModulatedDiracStructure.mem_ofContinuousSkewDual_iff]
      intro h0
      have h1 := DFunLike.congr_fun h0 ((0 : TangentSpace 𝓘(ℝ) x), (1 : ℝ))
      simp [u₀] at h1
    have hne_top : ((addCircleModulatedDirac p).atPoint x).toSubmodule ≠ ⊤ := by
      intro htop
      apply hnot_mem
      rw [← LinearDiracStructure.mem_toSubmodule, htop]
      exact Submodule.mem_top
    have hdim : Module.finrank ℝ ((addCircleModulatedDirac p).atPoint x).toSubmodule = 2 := by
      rw [((addCircleModulatedDirac p).atPoint x).finrank_eq]
      simp [Module.finrank_prod]
    exact ⟨hne_bot, hne_top, hdim⟩
  · let α : StrongDual ℝ (TangentSpace 𝓘(ℝ) (0 : AddCircle p)) :=
      (circleTangentEquiv p (0 : AddCircle p)).toContinuousLinearMap
    have hmem :
        ((0 : TangentSpace 𝓘(ℝ) (0 : AddCircle p)), α.toLinearMap) ∈
          (addCircleCotangentDirac p).atPoint (0 : AddCircle p) := by
      rw [addCircleCotangentDirac, DiracStructure.mem_ofContinuousSkewPrimal_iff]
      rfl
    rw [← hEq, addCircleTangentDirac, DiracStructure.mem_ofContinuousSkewDual_iff] at hmem
    have h0 := DFunLike.congr_fun hmem ((circleTangentEquiv p (0 : AddCircle p)).symm 1)
    simp [α] at h0

section UnitCircle

local instance instFactOnePos : Fact (0 < (1 : ℝ)) := ⟨one_pos⟩

/-- Concrete compact smooth 1-manifold witness on `AddCircle (1 : ℝ)`: `AddCircle (1 : ℝ)` is
compact, boundaryless, and nontrivial, and carries both a nontrivial `ModulatedDiracStructure`
satisfying `IsModulatedDiracStructure` and distinct nontrivial unported `DiracStructure`s. -/
private theorem unitAddCircle_dirac_witness :
    CompactSpace (AddCircle (1 : ℝ)) ∧
      BoundarylessManifold 𝓘(ℝ) (AddCircle (1 : ℝ)) ∧
      Nontrivial (AddCircle (1 : ℝ)) ∧
      (∃ D : ModulatedDiracStructure 𝓘(ℝ) (AddCircle (1 : ℝ)) ℝ,
        IsModulatedDiracStructure 𝓘(ℝ) (AddCircle (1 : ℝ)) ℝ
          (fun x ↦ (D.atPoint x).toSubmodule) ∧
        ∀ x : AddCircle (1 : ℝ),
          (D.atPoint x).toSubmodule ≠ ⊥ ∧
          (D.atPoint x).toSubmodule ≠ ⊤ ∧
          Module.finrank ℝ (D.atPoint x).toSubmodule = 2) ∧
      (∃ D₁ D₂ : DiracStructure 𝓘(ℝ) (AddCircle (1 : ℝ)),
        D₁ ≠ D₂ ∧
        (∀ x, Module.finrank ℝ (D₁.atPoint x).toSubmodule = 1) ∧
        (∀ x, Module.finrank ℝ (D₂.atPoint x).toSubmodule = 1)) := by
  obtain ⟨hc, hb, hn, his, hfib, hne⟩ := addCircle_dirac_witness (1 : ℝ)
  refine ⟨hc, hb, hn, ⟨addCircleModulatedDirac 1, his, hfib⟩,
    ⟨addCircleTangentDirac 1, addCircleCotangentDirac 1, hne,
      fun x ↦ ((addCircleTangentDirac 1).atPoint x).finrank_eq.trans (by simp),
      fun x ↦ ((addCircleCotangentDirac 1).atPoint x).finrank_eq.trans (by simp)⟩⟩

/-- Concrete power-balance trajectory on `AddCircle (1 : ℝ)`: along the canonical quotient curve
`τ ↦ (τ : AddCircle (1 : ℝ))` on `[t₀, t_end]` (`t₀ < t_end`), any differentiable function
`H : AddCircle (1 : ℝ) → ℝ` satisfies the modulated Dirac membership condition for
`addCircleModulatedDirac 1` and hence has within-derivative
`mvfderiv 𝓘(ℝ) H (t : AddCircle 1) (1 : ℝ)` at every `t ∈ [t₀, t_end]`. -/
private theorem unitAddCircle_power_balance_witness
    (H : AddCircle (1 : ℝ) → ℝ) (hH : MDifferentiable 𝓘(ℝ) 𝓘(ℝ, ℝ) H)
    {t₀ t_end : ℝ} (hlt : t₀ < t_end) {t : ℝ} (ht : t ∈ Set.Icc t₀ t_end) :
    HasDerivWithinAt (fun τ : ℝ ↦ H (τ : AddCircle (1 : ℝ)))
      (mvfderiv 𝓘(ℝ) H (t : AddCircle (1 : ℝ)) (1 : ℝ)) (Set.Icc t₀ t_end) t := by
  let x : ℝ → AddCircle (1 : ℝ) := fun τ ↦ (τ : AddCircle (1 : ℝ))
  let w_f : ℝ → ℝ := fun τ ↦ -mvfderiv 𝓘(ℝ) H (x τ) (1 : ℝ)
  let w_e : ℝ → StrongDual ℝ ℝ := fun _ ↦ -ContinuousLinearMap.id ℝ ℝ
  have hx : MDifferentiableOn 𝓘(ℝ, ℝ) 𝓘(ℝ) x (Set.Icc t₀ t_end) :=
    (AddCircle.contMDiff_coe (1 : ℝ) ⊤).mdifferentiable (by simp) |>.mdifferentiableOn
  have hvel :
      TauCeti.Manifold.curveVelocityWithin 𝓘(ℝ) x (Set.Icc t₀ t_end) t =
        (circleTangentEquiv 1 (x t)).symm 1 := by
    have hmf : HasMFDerivWithinAt 𝓘(ℝ, ℝ) 𝓘(ℝ) x (Set.Icc t₀ t_end) t
        ((1 : ℝ →L[ℝ] ℝ).smulRight ((circleTangentEquiv 1 (x t)).symm 1)) :=
      (AddCircle.hasMFDerivAt_coe (1 : ℝ) t).hasMFDerivWithinAt.congr_mfderiv
        (ContinuousLinearMap.ext fun z ↦ by
          change (z : ℝ) = (z : ℝ) • (1 : ℝ)
          rw [smul_eq_mul, mul_one])
    exact TauCeti.Manifold.curveVelocityWithin_eq_of_hasMFDerivWithinAt hmf
      (uniqueDiffOn_Icc hlt t ht)
  have hmem :
      ((-TauCeti.Manifold.curveVelocityWithin 𝓘(ℝ) x (Set.Icc t₀ t_end) t, w_f t),
        continuousDualEquivDual (TangentSpace 𝓘(ℝ) (x t) × ℝ)
          ((prodDualContinuousEquiv (TangentSpace 𝓘(ℝ) (x t)) ℝ).symm
            (mvfderiv 𝓘(ℝ) H (x t), w_e t))) ∈
        (addCircleModulatedDirac 1).atPoint (x t) := by
    rw [continuousDualEquivDual_apply, addCircleModulatedDirac,
      ModulatedDiracStructure.mem_ofContinuousSkewDual_iff]
    refine ContinuousLinearMap.ext fun v ↦ ?_
    change ((prodDualContinuousEquiv (TangentSpace 𝓘(ℝ) (x t)) ℝ).symm
        ((mvfderiv 𝓘(ℝ) H (x t) : StrongDual ℝ (TangentSpace 𝓘(ℝ) (x t))), w_e t))
        (v.1, v.2) =
      addCircleModulatedSkewOp 1 (x t)
        (-TauCeti.Manifold.curveVelocityWithin 𝓘(ℝ) x (Set.Icc t₀ t_end) t, w_f t) v
    rw [prodDualContinuousEquiv_symm_apply, addCircleModulatedSkewOp_apply, hvel, map_neg,
      ContinuousLinearEquiv.apply_symm_apply]
    have hv : v.1 = (circleTangentEquiv 1 (x t) v.1) • (circleTangentEquiv 1 (x t)).symm 1 := by
      apply (circleTangentEquiv 1 (x t)).injective
      simp [smul_eq_mul]
    have hmv :
        (mvfderiv 𝓘(ℝ) H (x t) v.1 : ℝ) =
          circleTangentEquiv 1 (x t) v.1 * mvfderiv 𝓘(ℝ) H (x t) (1 : ℝ) := by
      conv_lhs => rw [hv, map_smul, smul_eq_mul]
      rfl
    have hwe : w_e t v.2 = -v.2 := by simp [w_e]
    rw [hmv, hwe]
    dsimp only [w_f]
    ring
  have hpow := hasDerivWithinAt_comp_curve_of_modulatedDirac
    (addCircleModulatedDirac 1) H hH x hx w_f w_e ht hmem
  have hrhs : w_e t (w_f t) = mvfderiv 𝓘(ℝ) H (t : AddCircle (1 : ℝ)) (1 : ℝ) :=
    neg_neg _
  rwa [hrhs] at hpow

end UnitCircle

end Witnesses

end PaperLib.DiracGeometry
