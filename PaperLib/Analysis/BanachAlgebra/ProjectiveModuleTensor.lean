/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.BanachAlgebra.BanachModuleHom

/-!
# Projective Module Tensor Products and Ideal Multiplication Isomorphisms

Projective module tensor products `X ⊗̂_A Y` (`ProjectiveModuleTensor 𝕜 A X Y`) for contractive
Banach `A`-modules under standard Lean axioms:

1. **Projective module tensor product** (`ProjectiveModuleTensor 𝕜 A X Y`): quotient of
   `CompletedProjectiveTensor 𝕜 X Y` by the closed `A`-balancing subspace `balancingSubmodule`,
   isometric universal property `liftBalancedIsometry` for `A`-balanced bounded bilinear maps
   (`BalancedBilinearMap`), functoriality `mapL`, and isometric adjoint associativities
   `adjointAssocLeft`, `adjointAssocRight`, `dualEquivLeftModuleHom`, `dualEquivRightModuleHom`.
2. **Unitization cancellation and ideal multiplication isomorphism**: linear isometric equivalences
   `A_+ ⊗̂_A X ≃ₗᵢ[𝕜] X` (`unitizationLeftEquiv`) and `Y ⊗̂_A A_+ ≃ₗᵢ[𝕜] Y`
   (`unitizationRightEquiv`), and the balanced multiplication operator
   `i_{I, X} : I ⊗̂_A X →L[𝕜] cl_X(span(I · X))` (`idealMulMap`) for a closed right ideal `I ≤ A_+`
   with a bounded left approximate identity (`norm_le_mul_idealMulMap_of_leftApproxIdentity`,
   `surjective_idealMulMap_of_leftApproxIdentity`, `idealMulIsometryOfContractive`).

## Main declarations

* `BanachAlgebra.balancingSubmodule`, `BanachAlgebra.ProjectiveModuleTensor`,
  `BanachAlgebra.BalancedBilinearMap`, `BanachAlgebra.ProjectiveModuleTensor.liftBalancedIsometry`,
  `BanachAlgebra.ProjectiveModuleTensor.adjointAssocLeft`,
  `BanachAlgebra.ProjectiveModuleTensor.adjointAssocRight`.
* `BanachAlgebra.ProjectiveModuleTensor.unitizationLeftEquiv`,
  `BanachAlgebra.ProjectiveModuleTensor.unitizationRightEquiv`,
  `BanachAlgebra.ProjectiveModuleTensor.idealMulMap`,
  `BanachAlgebra.ProjectiveModuleTensor.idealMulIsometryOfContractive`.
-/

@[expose] public section

noncomputable section

open Filter Function Metric Set Topology
open scoped ENNReal NNReal lp TensorProduct

namespace BanachAlgebra

/-! ### 1. Projective module tensor product and balanced bilinear maps -/

/-- Closed `𝕜`-subspace `N = cl(span {x · a ⊗ y - x ⊗ a · y})` of `CompletedProjectiveTensor 𝕜 X Y`
enforcing `A`-balancing between a right `A`-module `X` and a left `A`-module `Y`. -/
def balancingSubmodule (𝕜 A X Y : Type*) [NontriviallyNormedField 𝕜]
    [NonUnitalSeminormedRing A] [NormedSpace 𝕜 A]
    [SeminormedAddCommGroup X] [NormedSpace 𝕜 X] [BanachRightModule 𝕜 A X]
    [SeminormedAddCommGroup Y] [NormedSpace 𝕜 Y] [BanachLeftModule 𝕜 A Y] :
    Submodule 𝕜 (TauCeti.CompletedProjectiveTensor 𝕜 X Y) :=
  (Submodule.span 𝕜 (Set.range fun p : X × A × Y ↦
    TauCeti.CompletedProjectiveTensor.tmulL (𝕜 := 𝕜) (actRight 𝕜 p.1 p.2.1) p.2.2 -
      TauCeti.CompletedProjectiveTensor.tmulL (𝕜 := 𝕜) p.1 (actLeft 𝕜 p.2.1 p.2.2)))
    |>.topologicalClosure

instance instIsClosedBalancingSubmodule (𝕜 A X Y : Type*) [NontriviallyNormedField 𝕜]
    [NonUnitalSeminormedRing A] [NormedSpace 𝕜 A]
    [SeminormedAddCommGroup X] [NormedSpace 𝕜 X] [BanachRightModule 𝕜 A X]
    [SeminormedAddCommGroup Y] [NormedSpace 𝕜 Y] [BanachLeftModule 𝕜 A Y] :
    IsClosed (balancingSubmodule 𝕜 A X Y : Set (TauCeti.CompletedProjectiveTensor 𝕜 X Y)) :=
  Submodule.isClosed_topologicalClosure _

/-- The **projective module tensor product** `X ⊗̂_A Y` of a contractive right Banach `A`-module `X`
and a contractive left Banach `A`-module `Y`: the Banach quotient
`CompletedProjectiveTensor 𝕜 X Y ⧸ balancingSubmodule 𝕜 A X Y`. -/
abbrev ProjectiveModuleTensor (𝕜 A X Y : Type*) [NontriviallyNormedField 𝕜]
    [NonUnitalSeminormedRing A] [NormedSpace 𝕜 A]
    [SeminormedAddCommGroup X] [NormedSpace 𝕜 X] [BanachRightModule 𝕜 A X]
    [SeminormedAddCommGroup Y] [NormedSpace 𝕜 Y] [BanachLeftModule 𝕜 A Y] : Type _ :=
  TauCeti.CompletedProjectiveTensor 𝕜 X Y ⧸ balancingSubmodule 𝕜 A X Y

/-- An **`A`-balanced bounded `𝕜`-bilinear map** `B : X × Y → E` from a right `A`-module `X` and a
left `A`-module `Y` into a seminormed `𝕜`-space `E`: satisfies `B (x · a) y = B x (a · y)`. -/
@[ext]
structure BalancedBilinearMap (𝕜 A X Y E : Type*) [NontriviallyNormedField 𝕜]
    [NonUnitalSeminormedRing A] [NormedSpace 𝕜 A]
    [SeminormedAddCommGroup X] [NormedSpace 𝕜 X] [BanachRightModule 𝕜 A X]
    [SeminormedAddCommGroup Y] [NormedSpace 𝕜 Y] [BanachLeftModule 𝕜 A Y]
    [SeminormedAddCommGroup E] [NormedSpace 𝕜 E] where
  /-- Underlying bounded `𝕜`-bilinear map `X →L[𝕜] Y →L[𝕜] E`. -/
  toBilinear : X →L[𝕜] Y →L[𝕜] E
  /-- `A`-balancing identity `B (x · a) y = B x (a · y)`. -/
  balanced' (x : X) (a : A) (y : Y) :
    toBilinear (actRight 𝕜 x a) y = toBilinear x (actLeft 𝕜 a y)

namespace BalancedBilinearMap

section NormedStructure

variable {𝕜 A X Y E : Type*} [NontriviallyNormedField 𝕜]
  [NonUnitalSeminormedRing A] [NormedSpace 𝕜 A]
  [SeminormedAddCommGroup X] [NormedSpace 𝕜 X] [BanachRightModule 𝕜 A X]
  [SeminormedAddCommGroup Y] [NormedSpace 𝕜 Y] [BanachLeftModule 𝕜 A Y]
  [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]

@[simp]
theorem balanced (B : BalancedBilinearMap 𝕜 A X Y E) (x : X) (a : A) (y : Y) :
    B.toBilinear (actRight 𝕜 x a) y = B.toBilinear x (actLeft 𝕜 a y) :=
  B.balanced' x a y

instance : Zero (BalancedBilinearMap 𝕜 A X Y E) := ⟨⟨0, fun _ _ _ ↦ rfl⟩⟩

instance : Add (BalancedBilinearMap 𝕜 A X Y E) :=
  ⟨fun B₁ B₂ ↦ ⟨B₁.toBilinear + B₂.toBilinear, fun x a y ↦ by simp [B₁.balanced, B₂.balanced]⟩⟩

instance : Neg (BalancedBilinearMap 𝕜 A X Y E) :=
  ⟨fun B ↦ ⟨-B.toBilinear, fun x a y ↦ by simp [B.balanced]⟩⟩

instance : Sub (BalancedBilinearMap 𝕜 A X Y E) :=
  ⟨fun B₁ B₂ ↦ ⟨B₁.toBilinear - B₂.toBilinear, fun x a y ↦ by simp [B₁.balanced, B₂.balanced]⟩⟩

instance : SMul ℕ (BalancedBilinearMap 𝕜 A X Y E) :=
  ⟨fun n B ↦ ⟨n • B.toBilinear, fun x a y ↦ by simp [B.balanced]⟩⟩

instance : SMul ℤ (BalancedBilinearMap 𝕜 A X Y E) :=
  ⟨fun n B ↦ ⟨n • B.toBilinear, fun x a y ↦ by simp [B.balanced]⟩⟩

instance : SMul 𝕜 (BalancedBilinearMap 𝕜 A X Y E) :=
  ⟨fun r B ↦ ⟨r • B.toBilinear, fun x a y ↦ by simp [B.balanced]⟩⟩

instance : Norm (BalancedBilinearMap 𝕜 A X Y E) := ⟨fun B ↦ ‖B.toBilinear‖⟩

instance : Dist (BalancedBilinearMap 𝕜 A X Y E) := ⟨fun B₁ B₂ ↦ dist B₁.toBilinear B₂.toBilinear⟩

@[simp] theorem add_toBilinear (B₁ B₂ : BalancedBilinearMap 𝕜 A X Y E) :
    (B₁ + B₂).toBilinear = B₁.toBilinear + B₂.toBilinear := rfl

@[simp] theorem smul_toBilinear (r : 𝕜) (B : BalancedBilinearMap 𝕜 A X Y E) :
    (r • B).toBilinear = r • B.toBilinear := rfl

@[simp] theorem norm_toBilinear (B : BalancedBilinearMap 𝕜 A X Y E) : ‖B.toBilinear‖ = ‖B‖ := rfl

instance : SeminormedAddCommGroup (BalancedBilinearMap 𝕜 A X Y E) where
  add_assoc _ _ _ := BalancedBilinearMap.ext (add_assoc _ _ _)
  zero_add _ := BalancedBilinearMap.ext (zero_add _)
  add_zero _ := BalancedBilinearMap.ext (add_zero _)
  nsmul := (· • ·)
  nsmul_zero _ := BalancedBilinearMap.ext (zero_smul ℕ _)
  nsmul_succ n _ := BalancedBilinearMap.ext (succ_nsmul _ n)
  zsmul := (· • ·)
  zsmul_zero' _ := BalancedBilinearMap.ext (zero_smul ℤ _)
  zsmul_succ' n _ := BalancedBilinearMap.ext (SubNegMonoid.zsmul_succ' n _)
  zsmul_neg' n _ := BalancedBilinearMap.ext (SubNegMonoid.zsmul_neg' n _)
  neg_add_cancel _ := BalancedBilinearMap.ext (neg_add_cancel _)
  add_comm _ _ := BalancedBilinearMap.ext (add_comm _ _)
  sub_eq_add_neg _ _ := BalancedBilinearMap.ext (sub_eq_add_neg _ _)
  dist_self B := dist_self B.toBilinear
  dist_comm B₁ B₂ := dist_comm B₁.toBilinear B₂.toBilinear
  dist_triangle B₁ B₂ B₃ := dist_triangle B₁.toBilinear B₂.toBilinear B₃.toBilinear
  dist_eq B₁ B₂ := dist_eq_norm_neg_add B₁.toBilinear B₂.toBilinear

instance {E' : Type*} [NormedAddCommGroup E'] [NormedSpace 𝕜 E'] :
    NormedAddCommGroup (BalancedBilinearMap 𝕜 A X Y E') :=
  { (inferInstance : SeminormedAddCommGroup (BalancedBilinearMap 𝕜 A X Y E')) with
    eq_of_dist_eq_zero {B₁ B₂} h := by
      apply BalancedBilinearMap.ext; ext x y
      rw [← sub_eq_zero, ← norm_le_zero_iff]
      have h0 : ‖B₁.toBilinear - B₂.toBilinear‖ = 0 :=
        (dist_eq_norm B₁.toBilinear B₂.toBilinear).symm.trans h
      have hx : ‖(B₁.toBilinear - B₂.toBilinear) x‖ ≤ 0 := by
        simpa [h0] using (B₁.toBilinear - B₂.toBilinear).le_opNorm x
      have hxy := ((B₁.toBilinear - B₂.toBilinear) x).le_opNorm y
      exact hxy.trans (mul_nonpos_of_nonpos_of_nonneg hx (norm_nonneg y)) }

instance : NormedSpace 𝕜 (BalancedBilinearMap 𝕜 A X Y E) where
  one_smul _ := BalancedBilinearMap.ext (one_smul 𝕜 _)
  mul_smul _ _ _ := BalancedBilinearMap.ext (mul_smul _ _ _)
  smul_zero _ := BalancedBilinearMap.ext (smul_zero _)
  smul_add _ _ _ := BalancedBilinearMap.ext (smul_add _ _ _)
  add_smul _ _ _ := BalancedBilinearMap.ext (add_smul _ _ _)
  zero_smul _ := BalancedBilinearMap.ext (zero_smul 𝕜 _)
  norm_smul_le r B := norm_smul_le r B.toBilinear

end NormedStructure

end BalancedBilinearMap

namespace ProjectiveModuleTensor

section UniversalAndFunctorial

variable {𝕜 A X X' X'' Y Y' Y'' : Type*} [NontriviallyNormedField 𝕜]
  [NonUnitalSeminormedRing A] [NormedSpace 𝕜 A]
  [SeminormedAddCommGroup X] [NormedSpace 𝕜 X] [BanachRightModule 𝕜 A X]
  [SeminormedAddCommGroup X'] [NormedSpace 𝕜 X'] [BanachRightModule 𝕜 A X']
  [SeminormedAddCommGroup X''] [NormedSpace 𝕜 X''] [BanachRightModule 𝕜 A X'']
  [SeminormedAddCommGroup Y] [NormedSpace 𝕜 Y] [BanachLeftModule 𝕜 A Y]
  [SeminormedAddCommGroup Y'] [NormedSpace 𝕜 Y'] [BanachLeftModule 𝕜 A Y']
  [SeminormedAddCommGroup Y''] [NormedSpace 𝕜 Y''] [BanachLeftModule 𝕜 A Y'']

/-- Canonical contractive `A`-balanced bilinear map `X →L[𝕜] Y →L[𝕜] ProjectiveModuleTensor 𝕜 A X Y`
sending `(x, y)` to the quotient class `x ⊗_A y`. -/
def tmulL : X →L[𝕜] Y →L[𝕜] ProjectiveModuleTensor 𝕜 A X Y :=
  (ContinuousLinearMap.compL 𝕜 Y (TauCeti.CompletedProjectiveTensor 𝕜 X Y)
    (ProjectiveModuleTensor 𝕜 A X Y) (balancingSubmodule 𝕜 A X Y).mkQL).comp
    (TauCeti.CompletedProjectiveTensor.tmulL (𝕜 := 𝕜) (E := X) (F := Y))

theorem tmulL_apply (x : X) (y : Y) :
    tmulL (A := A) x y =
      (balancingSubmodule 𝕜 A X Y).mkQL (TauCeti.CompletedProjectiveTensor.tmulL (𝕜 := 𝕜) x y) :=
  rfl

theorem norm_tmulL_le : ‖tmulL (𝕜 := 𝕜) (A := A) (X := X) (Y := Y)‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦
    ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun y ↦ ?_
  rw [one_mul, tmulL_apply]
  exact ((balancingSubmodule 𝕜 A X Y).mkQL.le_of_opNorm_le
    (balancingSubmodule 𝕜 A X Y).norm_mkQL_le _).trans <| by
      simpa using TauCeti.CompletedProjectiveTensor.norm_coe_tmul_le (𝕜 := 𝕜) x y

theorem norm_tmulL_apply_apply_le (x : X) (y : Y) :
    ‖tmulL (𝕜 := 𝕜) (A := A) x y‖ ≤ ‖x‖ * ‖y‖ := by
  rw [tmulL_apply]
  exact ((balancingSubmodule 𝕜 A X Y).mkQL.le_of_opNorm_le
    (balancingSubmodule 𝕜 A X Y).norm_mkQL_le _).trans <| by
      simpa using TauCeti.CompletedProjectiveTensor.norm_coe_tmul_le (𝕜 := 𝕜) x y

/-- Fundamental `A`-balancing relation `(x · a) ⊗_A y = x ⊗_A (a · y)` in `X ⊗̂_A Y`. -/
theorem tmulL_actRight_eq_actLeft (x : X) (a : A) (y : Y) :
    tmulL (𝕜 := 𝕜) (A := A) (actRight 𝕜 x a) y =
      tmulL (𝕜 := 𝕜) (A := A) x (actLeft 𝕜 a y) := by
  rw [← sub_eq_zero, tmulL_apply, tmulL_apply, ← map_sub]
  change (balancingSubmodule 𝕜 A X Y).mkQ _ = 0
  rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  exact Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨(x, a, y), rfl⟩)

private theorem tmulL_smul_add_actLeft (x : X) (r : 𝕜) (a : A) (y : Y) :
    tmulL (𝕜 := 𝕜) (A := A) x (r • y + actLeft 𝕜 a y) =
      tmulL (𝕜 := 𝕜) (A := A) (r • x + actRight 𝕜 x a) y := by
  have h1 : tmulL (𝕜 := 𝕜) (A := A) (r • x + actRight 𝕜 x a) y =
      r • tmulL (𝕜 := 𝕜) (A := A) x y + tmulL (𝕜 := 𝕜) (A := A) (actRight 𝕜 x a) y := by
    rw [map_add, add_apply, map_smul, smul_apply]
  rw [h1, tmulL_actRight_eq_actLeft, ← map_smul, ← map_add]

private theorem mem_of_isClosed_of_tmulL_mem
    {M : Submodule 𝕜 (ProjectiveModuleTensor 𝕜 A X Y)}
    (hclosed : IsClosed (M : Set (ProjectiveModuleTensor 𝕜 A X Y)))
    (htmul : ∀ (x : X) (y : Y), tmulL (𝕜 := 𝕜) (A := A) x y ∈ M)
    (w : ProjectiveModuleTensor 𝕜 A X Y) : w ∈ M := by
  let M₀ : Submodule 𝕜 (TauCeti.CompletedProjectiveTensor 𝕜 X Y) :=
    M.comap (balancingSubmodule 𝕜 A X Y).mkQL.toLinearMap
  have hM₀_closed : IsClosed (M₀ : Set (TauCeti.CompletedProjectiveTensor 𝕜 X Y)) :=
    hclosed.preimage (balancingSubmodule 𝕜 A X Y).mkQL.continuous
  have hM₀_dense : Dense (M₀ : Set (TauCeti.CompletedProjectiveTensor 𝕜 X Y)) := by
    refine UniformSpace.Completion.denseRange_coe.mono ?_
    rintro _ ⟨⟨t⟩, rfl⟩
    refine TensorProduct.inductionOn
      (motive := fun z ↦
        ((TauCeti.ProjectiveTensor.mk z : TauCeti.ProjectiveTensor 𝕜 X Y) :
          TauCeti.CompletedProjectiveTensor 𝕜 X Y) ∈ M₀)
      t
      (fun x y ↦ by
        change (balancingSubmodule 𝕜 A X Y).mkQL
          ((⟨x ⊗ₜ[𝕜] y⟩ : TauCeti.ProjectiveTensor 𝕜 X Y) :
            TauCeti.CompletedProjectiveTensor 𝕜 X Y) ∈ M
        rw [← TauCeti.CompletedProjectiveTensor.tmulL_apply, ← tmulL_apply (A := A)]
        exact htmul x y)
      fun z₁ z₂ h₁ h₂ ↦ by
        rw [TauCeti.ProjectiveTensor.mk_add, UniformSpace.Completion.coe_add]
        exact M₀.add_mem h₁ h₂
  obtain ⟨t, rfl⟩ := (balancingSubmodule 𝕜 A X Y).mkQ_surjective w
  change t ∈ (M₀ : Set _)
  rw [hM₀_closed.closure_eq.symm, hM₀_dense.closure_eq]
  trivial

/-- Two continuous linear maps from `ProjectiveModuleTensor 𝕜 A X Y` into a Hausdorff space agree if
they agree on pure module tensors `tmulL x y`. -/
@[ext]
theorem continuousLinearMap_ext {M : Type*} [AddCommGroup M] [Module 𝕜 M] [TopologicalSpace M]
    [T2Space M] {f g : ProjectiveModuleTensor 𝕜 A X Y →L[𝕜] M}
    (h : ∀ (x : X) (y : Y), f (tmulL (A := A) x y) = g (tmulL (A := A) x y)) :
    f = g := by
  have hcomp : f.comp (balancingSubmodule 𝕜 A X Y).mkQL =
      g.comp (balancingSubmodule 𝕜 A X Y).mkQL :=
    TauCeti.CompletedProjectiveTensor.continuousLinearMap_ext fun x y ↦ by
      simpa [tmulL_apply] using h x y
  ext w
  obtain ⟨u, rfl⟩ := (balancingSubmodule 𝕜 A X Y).mkQ_surjective w
  exact congr($hcomp u)

/-- Induced bounded linear operator `φ ⊗̂_A ψ : X ⊗̂_A Y →L[𝕜] X' ⊗̂_A Y'` for a right morphism `φ`
and a left `A`-morphism `ψ`. -/
def mapL (φ : BanachRightModuleHom 𝕜 A X X') (ψ : BanachLeftModuleHom 𝕜 A Y Y') :
    ProjectiveModuleTensor 𝕜 A X Y →L[𝕜] ProjectiveModuleTensor 𝕜 A X' Y' :=
  let g : TauCeti.CompletedProjectiveTensor 𝕜 X Y →L[𝕜] ProjectiveModuleTensor 𝕜 A X' Y' :=
    (balancingSubmodule 𝕜 A X' Y').mkQL.comp
      (TauCeti.CompletedProjectiveTensor.mapL φ.toCLM ψ.toCLM)
  (balancingSubmodule 𝕜 A X Y).liftQL g <| by
    refine Submodule.topologicalClosure_minimal _ ?_ (isClosed_singleton.preimage g.continuous)
    rw [Submodule.span_le]
    rintro _ ⟨⟨x, a, y⟩, rfl⟩
    change g (TauCeti.CompletedProjectiveTensor.tmulL (actRight 𝕜 x a) y -
      TauCeti.CompletedProjectiveTensor.tmulL x (actLeft 𝕜 a y)) = 0
    have hmap (u : X) (v : Y) :
        g (TauCeti.CompletedProjectiveTensor.tmulL (𝕜 := 𝕜) u v) = tmulL (A := A) (φ u) (ψ v) := by
      simp [g, tmulL_apply]
    rw [map_sub, hmap, hmap, φ.map_actRight, ψ.map_actLeft, tmulL_actRight_eq_actLeft, sub_self]

@[simp]
theorem mapL_tmulL (φ : BanachRightModuleHom 𝕜 A X X') (ψ : BanachLeftModuleHom 𝕜 A Y Y')
    (x : X) (y : Y) :
    mapL φ ψ (tmulL (A := A) x y) = tmulL (A := A) (φ x) (ψ y) := by
  simp [mapL, tmulL_apply]

theorem norm_mapL_le (φ : BanachRightModuleHom 𝕜 A X X') (ψ : BanachLeftModuleHom 𝕜 A Y Y') :
    ‖mapL φ ψ‖ ≤ ‖φ‖ * ‖ψ‖ := by
  rw [mapL, Submodule.norm_liftQL]
  exact ((balancingSubmodule 𝕜 A X' Y').norm_mkQL_comp_le _).trans
    (TauCeti.CompletedProjectiveTensor.norm_mapL_le φ.toCLM ψ.toCLM)

@[simp]
theorem mapL_id :
    mapL (BanachRightModuleHom.id 𝕜 A X) (BanachLeftModuleHom.id 𝕜 A Y) =
      ContinuousLinearMap.id 𝕜 (ProjectiveModuleTensor 𝕜 A X Y) :=
  continuousLinearMap_ext fun x y ↦ by simp

theorem mapL_comp (φ₂ : BanachRightModuleHom 𝕜 A X' X'') (φ₁ : BanachRightModuleHom 𝕜 A X X')
    (ψ₂ : BanachLeftModuleHom 𝕜 A Y' Y'') (ψ₁ : BanachLeftModuleHom 𝕜 A Y Y') :
    mapL (φ₂.comp φ₁) (ψ₂.comp ψ₁) = (mapL φ₂ ψ₂).comp (mapL φ₁ ψ₁) :=
  continuousLinearMap_ext fun x y ↦ by simp

/-- **Isometric universal property of `ProjectiveModuleTensor`**: for any Banach space `E`,
`A`-balanced bounded bilinear maps `X × Y → E` correspond linearly and isometrically to bounded
linear operators `ProjectiveModuleTensor 𝕜 A X Y →L[𝕜] E`. -/
def liftBalancedIsometry {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E] :
    BalancedBilinearMap 𝕜 A X Y E ≃ₗᵢ[𝕜] (ProjectiveModuleTensor 𝕜 A X Y →L[𝕜] E) where
  toFun B :=
    let L := TauCeti.CompletedProjectiveTensor.liftIsometry 𝕜 X Y E B.toBilinear
    (balancingSubmodule 𝕜 A X Y).liftQL L <| by
      refine Submodule.topologicalClosure_minimal _ ?_ (isClosed_singleton.preimage L.continuous)
      rw [Submodule.span_le]
      rintro _ ⟨⟨x, a, y⟩, rfl⟩
      change L (TauCeti.CompletedProjectiveTensor.tmulL (actRight 𝕜 x a) y -
        TauCeti.CompletedProjectiveTensor.tmulL x (actLeft 𝕜 a y)) = 0
      simp [L, B.balanced x a y]
  invFun f :=
    { toBilinear := (TauCeti.CompletedProjectiveTensor.liftIsometry 𝕜 X Y E).symm
        (f.comp (balancingSubmodule 𝕜 A X Y).mkQL)
      balanced' x a y := by
        simp only [TauCeti.CompletedProjectiveTensor.liftIsometry_symm_apply_apply,
          ContinuousLinearMap.comp_apply, ← TauCeti.CompletedProjectiveTensor.tmulL_apply,
          ← tmulL_apply, tmulL_actRight_eq_actLeft] }
  left_inv B := by
    ext x y
    simp
  right_inv f := continuousLinearMap_ext fun x y ↦ by simp [tmulL_apply]
  map_add' B₁ B₂ := continuousLinearMap_ext fun x y ↦ by simp [tmulL_apply]
  map_smul' r B := continuousLinearMap_ext fun x y ↦ by simp [tmulL_apply]
  norm_map' B := by
    simp [Submodule.norm_liftQL]

@[simp]
theorem liftBalancedIsometry_tmulL {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    [CompleteSpace E] (B : BalancedBilinearMap 𝕜 A X Y E) (x : X) (y : Y) :
    liftBalancedIsometry B (tmulL (A := A) x y) = B.toBilinear x y := by
  simp [liftBalancedIsometry, tmulL_apply]

/-- **Left adjoint associativity**: `(X ⊗̂_A Y →L[𝕜] E) ≃ₗᵢ[𝕜] {}_A ℬ(Y, X →L[𝕜] E)` for any Banach
space `E`. -/
def adjointAssocLeft {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E] :
    (ProjectiveModuleTensor 𝕜 A X Y →L[𝕜] E) ≃ₗᵢ[𝕜] BanachLeftModuleHom 𝕜 A Y (X →L[𝕜] E) :=
  liftBalancedIsometry.symm.trans
    { toFun B := ⟨B.toBilinear.flip, fun a y ↦ by ext x; exact (B.balanced x a y).symm⟩
      invFun Φ := ⟨Φ.toCLM.flip, fun x a y ↦ (congr($(Φ.map_actLeft a y) x)).symm⟩
      left_inv B := by ext x y; rfl
      right_inv Φ := by ext y x; rfl
      map_add' _ _ := by ext y x; rfl
      map_smul' _ _ := by ext y x; rfl
      norm_map' B := ContinuousLinearMap.opNorm_flip B.toBilinear }

@[simp]
theorem adjointAssocLeft_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    [CompleteSpace E] (f : ProjectiveModuleTensor 𝕜 A X Y →L[𝕜] E) (y : Y) (x : X) :
    adjointAssocLeft f y x = f (tmulL (A := A) x y) := by
  change ((TauCeti.CompletedProjectiveTensor.liftIsometry 𝕜 X Y E).symm
    (f.comp (balancingSubmodule 𝕜 A X Y).mkQL)) x y = f (tmulL (A := A) x y)
  simp [tmulL_apply]

/-- **Right adjoint associativity**: `(X ⊗̂_A Y →L[𝕜] E) ≃ₗᵢ[𝕜] ℬ_A(X, Y →L[𝕜] E)` for any Banach
space `E`. -/
def adjointAssocRight {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E] :
    (ProjectiveModuleTensor 𝕜 A X Y →L[𝕜] E) ≃ₗᵢ[𝕜] BanachRightModuleHom 𝕜 A X (Y →L[𝕜] E) :=
  liftBalancedIsometry.symm.trans
    { toFun B := ⟨B.toBilinear, fun x a ↦ by ext y; exact B.balanced x a y⟩
      invFun Ψ := ⟨Ψ.toCLM, fun x a y ↦ congr($(Ψ.map_actRight x a) y)⟩
      left_inv B := by ext x y; rfl
      right_inv Ψ := by ext x y; rfl
      map_add' _ _ := by ext x y; rfl
      map_smul' _ _ := by ext x y; rfl
      norm_map' _ := rfl }

@[simp]
theorem adjointAssocRight_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    [CompleteSpace E] (f : ProjectiveModuleTensor 𝕜 A X Y →L[𝕜] E) (x : X) (y : Y) :
    adjointAssocRight f x y = f (tmulL (A := A) x y) := by
  change ((TauCeti.CompletedProjectiveTensor.liftIsometry 𝕜 X Y E).symm
    (f.comp (balancingSubmodule 𝕜 A X Y).mkQL)) x y = f (tmulL (A := A) x y)
  simp [tmulL_apply]

/-- Isometric duality `(X ⊗̂_A Y)* ≃ₗᵢ[𝕜] {}_A ℬ(Y, X*)` when `𝕜` is complete. -/
def dualEquivLeftModuleHom [CompleteSpace 𝕜] :
    StrongDual 𝕜 (ProjectiveModuleTensor 𝕜 A X Y) ≃ₗᵢ[𝕜]
      BanachLeftModuleHom 𝕜 A Y (StrongDual 𝕜 X) :=
  adjointAssocLeft

/-- Isometric duality `(X ⊗̂_A Y)* ≃ₗᵢ[𝕜] ℬ_A(X, Y*)` when `𝕜` is complete. -/
def dualEquivRightModuleHom [CompleteSpace 𝕜] :
    StrongDual 𝕜 (ProjectiveModuleTensor 𝕜 A X Y) ≃ₗᵢ[𝕜]
      BanachRightModuleHom 𝕜 A X (StrongDual 𝕜 Y) :=
  adjointAssocRight

theorem dualEquivRightModuleHom_precomp_mapL_id [CompleteSpace 𝕜]
    (φ : BanachRightModuleHom 𝕜 A X X')
    (g : StrongDual 𝕜 (ProjectiveModuleTensor 𝕜 A X' Y)) :
    dualEquivRightModuleHom (ContinuousLinearMap.precomp 𝕜 (mapL φ (.id 𝕜 A Y)) g) =
      (dualEquivRightModuleHom g).comp φ := by
  ext x y
  simp [dualEquivRightModuleHom]

end UniversalAndFunctorial

attribute [irreducible] balancingSubmodule ProjectiveModuleTensor.tmulL

/-! ### 2. Unitization cancellation and ideal multiplication isomorphism -/

section UnitizationAndIdeal

theorem withLp_unitization_decomp {𝕜 A : Type*} [NormedField 𝕜] [NonUnitalNormedRing A]
    [NormedSpace 𝕜 A] [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A]
    (u : WithLp 1 (Unitization 𝕜 A)) :
    u = (WithLp.ofLp u).fst • (1 : WithLp 1 (Unitization 𝕜 A)) +
      WithLp.unitizationInrL 𝕜 A (WithLp.ofLp u).snd := by
  rw [WithLp.unitizationInrL_apply]
  exact WithLp.unitization_eq_fst_smul_one_add_inr u

/-- **Left unitization cancellation**: `A_+ ⊗̂_A X ≃ₗᵢ[𝕜] X` for any Banach left `A`-module `X`
over a nontrivially normed field `𝕜`. -/
def unitizationLeftEquiv {𝕜 A X : Type*} [NontriviallyNormedField 𝕜]
    [NonUnitalNormedRing A] [NormedSpace 𝕜 A] [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] [CompleteSpace X] [BanachLeftModule 𝕜 A X] :
    ProjectiveModuleTensor 𝕜 A (WithLp 1 (Unitization 𝕜 A)) X ≃ₗᵢ[𝕜] X := by
  let L : WithLp 1 (Unitization 𝕜 A) →L[𝕜] X →L[𝕜] X :=
    (actLeft 𝕜 (A := A) (X := X)).unitizationActionL
  have hL_mul : ∀ (u v : WithLp 1 (Unitization 𝕜 A)) (x : X), L (u * v) x = L u (L v x) :=
    ((actLeft 𝕜 (A := A) (X := X)).unitizationActionL_mul_iff).mpr actLeft_mul
  let B : BalancedBilinearMap 𝕜 A (WithLp 1 (Unitization 𝕜 A)) X X :=
    { toBilinear := L
      balanced' u a x := by
        change L (u * WithLp.unitizationInrL 𝕜 A a) x = L u (actLeft 𝕜 a x)
        rw [hL_mul]
        congr 1
        simp [L] }
  let fwd : ProjectiveModuleTensor 𝕜 A (WithLp 1 (Unitization 𝕜 A)) X →L[𝕜] X :=
    liftBalancedIsometry B
  let inv : X →L[𝕜] ProjectiveModuleTensor 𝕜 A (WithLp 1 (Unitization 𝕜 A)) X :=
    tmulL (A := A) (1 : WithLp 1 (Unitization 𝕜 A))
  have hnorm_fwd : ‖fwd‖ ≤ 1 := by
    have h1 : ‖fwd‖ = ‖L‖ := liftBalancedIsometry.norm_map B
    exact h1.trans_le (BanachLeftModule.unitization 𝕜 A X).norm_actLeft_le
  have hnorm_inv : ‖inv‖ ≤ 1 := by
    refine inv.opNorm_le_bound zero_le_one fun x ↦ ?_
    calc ‖tmulL (A := A) (1 : WithLp 1 (Unitization 𝕜 A)) x‖
        ≤ ‖(1 : WithLp 1 (Unitization 𝕜 A))‖ * ‖x‖ := norm_tmulL_apply_apply_le 1 x
      _ = 1 * ‖x‖ := by simp
  have hright (x : X) : fwd (inv x) = x := by
    change liftBalancedIsometry B (tmulL (A := A) 1 x) = x
    rw [liftBalancedIsometry_tmulL]
    simp [B, L]
  have hleft_clm : inv.comp fwd = .id 𝕜 _ := continuousLinearMap_ext fun u x ↦ by
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply,
      fwd, inv, liftBalancedIsometry_tmulL, B]
    have hu : u = (WithLp.ofLp u).fst • (1 : WithLp 1 (Unitization 𝕜 A)) +
        actRight 𝕜 (1 : WithLp 1 (Unitization 𝕜 A)) (WithLp.ofLp u).snd := by
      rw [BanachRightModule.actRight_unitizationSelf_apply, one_mul]
      exact withLp_unitization_decomp u
    conv_rhs => rw [hu]
    rw [map_add, add_apply, map_smul, smul_apply,
      tmulL_actRight_eq_actLeft, ← map_smul, ← map_add]
    congr 1
    simp [L]
  refine
    { toFun := fwd
      invFun := inv
      left_inv w := congr($hleft_clm w)
      right_inv := hright
      map_add' := map_add fwd
      map_smul' := map_smul fwd
      norm_map' w := le_antisymm
        (by simpa using fwd.le_of_opNorm_le hnorm_fwd w)
        (by
          have hw : inv (fwd w) = w := congr($hleft_clm w)
          calc ‖w‖ = ‖inv (fwd w)‖ := hw.symm ▸ rfl
            _ ≤ 1 * ‖fwd w‖ := inv.le_of_opNorm_le hnorm_inv (fwd w)
            _ = ‖fwd w‖ := one_mul _) }

/-- **Right unitization cancellation**: `Y ⊗̂_A A_+ ≃ₗᵢ[𝕜] Y` for any Banach right `A`-module `Y`
over a nontrivially normed field `𝕜`. -/
def unitizationRightEquiv {𝕜 A Y : Type*} [NontriviallyNormedField 𝕜]
    [NonUnitalNormedRing A] [NormedSpace 𝕜 A] [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A]
    [NormedAddCommGroup Y] [NormedSpace 𝕜 Y] [CompleteSpace Y] [BanachRightModule 𝕜 A Y] :
    ProjectiveModuleTensor 𝕜 A Y (WithLp 1 (Unitization 𝕜 A)) ≃ₗᵢ[𝕜] Y := by
  let R₀ : A →L[𝕜] Y →L[𝕜] Y := (actRight 𝕜 (A := A) (X := Y)).flip
  let R : Y →L[𝕜] WithLp 1 (Unitization 𝕜 A) →L[𝕜] Y := R₀.unitizationActionL.flip
  have hR_mul : ∀ (y : Y) (u v : WithLp 1 (Unitization 𝕜 A)),
      R₀.unitizationActionL (u * v) y = R₀.unitizationActionL v (R₀.unitizationActionL u y) :=
    (BanachRightModule.unitization 𝕜 A Y).actRight_mul
  let B : BalancedBilinearMap 𝕜 A Y (WithLp 1 (Unitization 𝕜 A)) Y :=
    { toBilinear := R
      balanced' y a u := by
        change R₀.unitizationActionL u (actRight 𝕜 y a) =
          R₀.unitizationActionL (WithLp.unitizationInrL 𝕜 A a * u) y
        rw [hR_mul]
        congr 1
        simp [R₀] }
  let fwd : ProjectiveModuleTensor 𝕜 A Y (WithLp 1 (Unitization 𝕜 A)) →L[𝕜] Y :=
    liftBalancedIsometry B
  let inv : Y →L[𝕜] ProjectiveModuleTensor 𝕜 A Y (WithLp 1 (Unitization 𝕜 A)) :=
    (tmulL (A := A)).flip (1 : WithLp 1 (Unitization 𝕜 A))
  have hnorm_fwd : ‖fwd‖ ≤ 1 := by
    have h1 : ‖fwd‖ = ‖R‖ := liftBalancedIsometry.norm_map B
    exact h1.trans_le (BanachRightModule.unitization 𝕜 A Y).norm_actRight_le
  have hnorm_inv : ‖inv‖ ≤ 1 := by
    refine inv.opNorm_le_bound zero_le_one fun y ↦ ?_
    calc ‖tmulL (A := A) y (1 : WithLp 1 (Unitization 𝕜 A))‖
        ≤ ‖y‖ * ‖(1 : WithLp 1 (Unitization 𝕜 A))‖ := norm_tmulL_apply_apply_le y 1
      _ = 1 * ‖y‖ := by simp
  have hright (y : Y) : fwd (inv y) = y := by
    change liftBalancedIsometry B (tmulL (A := A) y 1) = y
    rw [liftBalancedIsometry_tmulL]
    simp [B, R, R₀]
  have hleft_clm : inv.comp fwd = .id 𝕜 _ := continuousLinearMap_ext fun y u ↦ by
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply,
      ContinuousLinearMap.flip_apply, fwd, inv, liftBalancedIsometry_tmulL, B]
    have hu : u = (WithLp.ofLp u).fst • (1 : WithLp 1 (Unitization 𝕜 A)) +
        actLeft 𝕜 (WithLp.ofLp u).snd (1 : WithLp 1 (Unitization 𝕜 A)) := by
      rw [BanachLeftModule.actLeft_unitizationSelf_apply, mul_one]
      exact withLp_unitization_decomp u
    have hRy : R y u = (WithLp.ofLp u).fst • y + actRight 𝕜 y (WithLp.ofLp u).snd := by
      simp [R, R₀]
    conv_rhs => rw [hu]
    rw [hRy, map_add, add_apply, map_smul, smul_apply, map_add, map_smul,
      tmulL_actRight_eq_actLeft]
  refine
    { toFun := fwd
      invFun := inv
      left_inv w := congr($hleft_clm w)
      right_inv := hright
      map_add' := map_add fwd
      map_smul' := map_smul fwd
      norm_map' w := le_antisymm
        (by simpa using fwd.le_of_opNorm_le hnorm_fwd w)
        (by
          have hw : inv (fwd w) = w := congr($hleft_clm w)
          calc ‖w‖ = ‖inv (fwd w)‖ := hw.symm ▸ rfl
            _ ≤ 1 * ‖fwd w‖ := inv.le_of_opNorm_le hnorm_inv (fwd w)
            _ = ‖fwd w‖ := one_mul _) }

/-- Closed subspace `cl_X(span(I · X))` generated by the unitized action of a subspace
`I ≤ WithLp 1 (Unitization 𝕜 A)` on a left Banach `A`-module `X`. -/
def idealActionSubmodule {𝕜 A X : Type*} [NontriviallyNormedField 𝕜]
    [NonUnitalNormedRing A] [NormedSpace 𝕜 A] [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] [BanachLeftModule 𝕜 A X]
    (I : Submodule 𝕜 (WithLp 1 (Unitization 𝕜 A))) : Submodule 𝕜 X :=
  (Submodule.span 𝕜 (Set.range fun p : I × X ↦
    (actLeft 𝕜 (A := A) (X := X)).unitizationActionL
      (p.1 : WithLp 1 (Unitization 𝕜 A)) p.2)).topologicalClosure

instance instIsClosedIdealActionSubmodule {𝕜 A X : Type*} [NontriviallyNormedField 𝕜]
    [NonUnitalNormedRing A] [NormedSpace 𝕜 A] [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] [BanachLeftModule 𝕜 A X]
    (I : Submodule 𝕜 (WithLp 1 (Unitization 𝕜 A))) :
    IsClosed (idealActionSubmodule (X := X) I : Set X) :=
  Submodule.isClosed_topologicalClosure _

/-- Canonical contractive `A`-balanced multiplication map
`i_{I, X} : I ⊗̂_A X →L[𝕜] cl_X(span(I · X))` for a right `A`-submodule `I ≤ A_+`. -/
def idealMulMap {𝕜 A X : Type*} [NontriviallyNormedField 𝕜]
    [NonUnitalNormedRing A] [NormedSpace 𝕜 A] [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] [CompleteSpace X] [BanachLeftModule 𝕜 A X]
    (I : Submodule 𝕜 (WithLp 1 (Unitization 𝕜 A))) [BanachRightModule 𝕜 A I]
    (hI_act : ∀ (u : I) (a : A),
      (actRight 𝕜 u a : WithLp 1 (Unitization 𝕜 A)) =
        (u : WithLp 1 (Unitization 𝕜 A)) * WithLp.unitizationInrL 𝕜 A a) :
    ProjectiveModuleTensor 𝕜 A I X →L[𝕜] idealActionSubmodule (X := X) I :=
  let A₁ := WithLp 1 (Unitization 𝕜 A)
  let L : A₁ →L[𝕜] X →L[𝕜] X := (actLeft 𝕜 (A := A) (X := X)).unitizationActionL
  let hL_mul : ∀ (u v : A₁) (x : X), L (u * v) x = L u (L v x) :=
    ((actLeft 𝕜 (A := A) (X := X)).unitizationActionL_mul_iff).mpr actLeft_mul
  let f₀ : I →ₗ[𝕜] X →ₗ[𝕜] idealActionSubmodule (X := X) I :=
    LinearMap.mk₂ 𝕜
      (fun u x ↦ ⟨L (u : A₁) x, Submodule.le_topologicalClosure _
        (Submodule.subset_span ⟨(u, x), rfl⟩)⟩)
      (fun u₁ u₂ x ↦ Subtype.ext <| by simp [map_add])
      (fun r u x ↦ Subtype.ext <| by simp [map_smul])
      (fun u x₁ x₂ ↦ Subtype.ext <| map_add (L (u : A₁)) x₁ x₂)
      (fun r u x ↦ Subtype.ext <| map_smul (L (u : A₁)) r x)
  let B : BalancedBilinearMap 𝕜 A I X (idealActionSubmodule (X := X) I) :=
    { toBilinear := f₀.mkContinuous₂ 1 fun u x ↦ by
        rw [one_mul]
        change ‖L (u : A₁) x‖ ≤ ‖u‖ * ‖x‖
        have hL1 : ‖L‖ ≤ 1 := (BanachLeftModule.unitization 𝕜 A X).norm_actLeft_le
        exact ((L (u : A₁)).le_opNorm x).trans <|
          mul_le_mul_of_nonneg_right
            (by simpa using L.le_of_opNorm_le hL1 (u : A₁)) (norm_nonneg x)
      balanced' u a x := Subtype.ext <| by
        change L (actRight 𝕜 u a : A₁) x = L (u : A₁) (actLeft 𝕜 a x)
        rw [hI_act u a, hL_mul]
        congr 1
        simp [L, A₁] }
  liftBalancedIsometry B

@[simp]
theorem coe_idealMulMap_tmulL {𝕜 A X : Type*} [NontriviallyNormedField 𝕜]
    [NonUnitalNormedRing A] [NormedSpace 𝕜 A] [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] [CompleteSpace X] [BanachLeftModule 𝕜 A X]
    (I : Submodule 𝕜 (WithLp 1 (Unitization 𝕜 A))) [BanachRightModule 𝕜 A I]
    (hI_act : ∀ (u : I) (a : A),
      (actRight 𝕜 u a : WithLp 1 (Unitization 𝕜 A)) =
        (u : WithLp 1 (Unitization 𝕜 A)) * WithLp.unitizationInrL 𝕜 A a)
    (u : I) (x : X) :
    (idealMulMap I hI_act (tmulL (A := A) u x) : X) =
      (actLeft 𝕜 (A := A) (X := X)).unitizationActionL (u : WithLp 1 (Unitization 𝕜 A)) x := by
  simp [idealMulMap]

theorem norm_idealMulMap_le {𝕜 A X : Type*} [NontriviallyNormedField 𝕜]
    [NonUnitalNormedRing A] [NormedSpace 𝕜 A] [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] [CompleteSpace X] [BanachLeftModule 𝕜 A X]
    (I : Submodule 𝕜 (WithLp 1 (Unitization 𝕜 A))) [BanachRightModule 𝕜 A I]
    (hI_act : ∀ (u : I) (a : A),
      (actRight 𝕜 u a : WithLp 1 (Unitization 𝕜 A)) =
        (u : WithLp 1 (Unitization 𝕜 A)) * WithLp.unitizationInrL 𝕜 A a) :
    ‖idealMulMap (X := X) I hI_act‖ ≤ 1 := by
  rw [idealMulMap, liftBalancedIsometry.norm_map]
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun u ↦
    ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x ↦ ?_
  rw [one_mul]
  let L := (actLeft 𝕜 (A := A) (X := X)).unitizationActionL
  change ‖L (u : WithLp 1 (Unitization 𝕜 A)) x‖ ≤ ‖u‖ * ‖x‖
  have hL1 : ‖L‖ ≤ 1 := (BanachLeftModule.unitization 𝕜 A X).norm_actLeft_le
  exact ((L _).le_opNorm x).trans <|
    mul_le_mul_of_nonneg_right
      (by simpa using L.le_of_opNorm_le hL1 (u : WithLp 1 (Unitization 𝕜 A)))
      (norm_nonneg x)

attribute [irreducible] idealMulMap

private def fixedTendstoSubmodule {𝕜 E α : Type*} [NontriviallyNormedField 𝕜]
    [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]
    (l : Filter α) (S : α → E →L[𝕜] E) : Submodule 𝕜 E where
  carrier := {z | Tendsto (fun e ↦ S e z) l (𝓝 z)}
  add_mem' {z₁ z₂} h₁ h₂ := by simpa [map_add] using h₁.add h₂
  zero_mem' := by simpa using tendsto_const_nhds
  smul_mem' r z hz := by simpa [map_smul] using hz.const_smul r

private theorem isClosed_fixedTendstoSubmodule {𝕜 E α : Type*} [NontriviallyNormedField 𝕜]
    [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]
    {l : Filter α} {S : α → E →L[𝕜] E} {c : ℝ} (hc0 : 0 ≤ c) (hS_norm : ∀ᶠ e in l, ‖S e‖ ≤ c) :
    IsClosed (fixedTendstoSubmodule l S : Set E) := by
  refine closure_subset_iff_isClosed.mp fun z hz ↦ ?_
  rw [Metric.mem_closure_iff] at hz
  rw [SetLike.mem_coe]
  refine Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
  have hc1 : 0 < c + 2 := by linarith
  have hc1' : 0 < c + 1 := by linarith
  obtain ⟨z₀, hz₀M, hdist⟩ := hz (ε / (c + 2)) (div_pos hε hc1)
  have hdist' : ‖z - z₀‖ < ε / (c + 2) := by rwa [← dist_eq_norm]
  have hz₀_tend : ∀ᶠ e in l, dist (S e z₀) z₀ < ε / (c + 2) :=
    Metric.tendsto_nhds.mp hz₀M (ε / (c + 2)) (div_pos hε hc1)
  refine (hS_norm.and hz₀_tend).mono fun e ⟨he_norm, he_z₀⟩ ↦ ?_
  calc dist (S e z) z
      ≤ dist (S e z) (S e z₀) + dist (S e z₀) z₀ + dist z₀ z := dist_triangle4 _ _ _ _
    _ ≤ c * ‖z - z₀‖ + ε / (c + 2) + ‖z - z₀‖ := by
        gcongr
        · rw [dist_eq_norm, ← map_sub]
          exact (S e).le_of_opNorm_le he_norm (z - z₀)
        · rw [dist_comm, dist_eq_norm]
    _ = (c + 1) * ‖z - z₀‖ + ε / (c + 2) := by ring
    _ < (c + 1) * (ε / (c + 2)) + ε / (c + 2) :=
        add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left hdist' hc1') le_rfl
    _ = ε := by field_simp [hc1.ne']; ring

private theorem tendsto_tmulL_idealMulMap_pure
    {𝕜 A X : Type*} [NontriviallyNormedField 𝕜]
    [NonUnitalNormedRing A] [NormedSpace 𝕜 A] [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] [CompleteSpace X] [BanachLeftModule 𝕜 A X]
    (I : Submodule 𝕜 (WithLp 1 (Unitization 𝕜 A))) [BanachRightModule 𝕜 A I]
    (hI_mul : ∀ ⦃u : WithLp 1 (Unitization 𝕜 A)⦄, u ∈ I →
      ∀ v : WithLp 1 (Unitization 𝕜 A), u * v ∈ I)
    (hI_act : ∀ (u : I) (a : A),
      (actRight 𝕜 u a : WithLp 1 (Unitization 𝕜 A)) =
        (u : WithLp 1 (Unitization 𝕜 A)) * WithLp.unitizationInrL 𝕜 A a)
    {l : Filter I}
    (hl : ∀ u : I, Tendsto (fun e : I ↦
      (⟨(e : WithLp 1 (Unitization 𝕜 A)) * (u : WithLp 1 (Unitization 𝕜 A)),
        hI_mul e.2 (u : WithLp 1 (Unitization 𝕜 A))⟩ : I)) l (𝓝 u))
    (u : I) (x : X) :
    Tendsto (fun e : I ↦ tmulL (𝕜 := 𝕜) (A := A) e
      (idealMulMap I hI_act (tmulL (𝕜 := 𝕜) (A := A) u x) : X))
      l (𝓝 (tmulL (𝕜 := 𝕜) (A := A) u x)) := by
  let A₁ := WithLp 1 (Unitization 𝕜 A)
  let tm : I →L[𝕜] X →L[𝕜] ProjectiveModuleTensor 𝕜 A I X := tmulL (𝕜 := 𝕜) (A := A)
  have hident : ∀ e : I, tm e (idealMulMap I hI_act (tm u x) : X) =
      tm ⟨(e : A₁) * (u : A₁), hI_mul e.2 (u : A₁)⟩ x := fun e ↦ by
    let r : 𝕜 := (WithLp.ofLp (u : A₁)).fst
    let a : A := (WithLp.ofLp (u : A₁)).snd
    have hprod : (⟨(e : A₁) * (u : A₁), hI_mul e.2 (u : A₁)⟩ : I) =
        r • e + actRight 𝕜 e a := Subtype.ext <| by
      change (e : A₁) * (u : A₁) = r • (e : A₁) + (actRight 𝕜 e a : A₁)
      rw [hI_act e a]
      conv_lhs => rw [withLp_unitization_decomp (u : A₁)]
      rw [mul_add, mul_smul_comm, mul_one]
    have hval : (idealMulMap I hI_act (tm u x) : X) = r • x + actLeft 𝕜 a x :=
      (coe_idealMulMap_tmulL I hI_act u x).trans
        (ContinuousLinearMap.unitizationActionL_apply (actLeft 𝕜 (A := A) (X := X)) (u : A₁) x)
    have hSe : tm e (idealMulMap I hI_act (tm u x) : X) = tm e (r • x + actLeft 𝕜 a x) :=
      congrArg (tm e) hval
    exact hSe.trans ((tmulL_smul_add_actLeft e r a x).trans (congrArg (fun v ↦ tm v x) hprod.symm))
  have hfun : (fun e : I ↦ tm e (idealMulMap I hI_act (tm u x) : X)) =
      fun e : I ↦ tm ⟨(e : A₁) * (u : A₁), hI_mul e.2 (u : A₁)⟩ x :=
    funext hident
  change Tendsto (fun e : I ↦ tm e (idealMulMap I hI_act (tm u x) : X)) l (𝓝 (tm u x))
  rw [hfun]
  exact ((tm.flip x).continuous.tendsto u).comp (hl u)

theorem tendsto_tmulL_idealMulMap_of_leftApproxIdentity
    {𝕜 A X : Type*} [NontriviallyNormedField 𝕜]
    [NonUnitalNormedRing A] [NormedSpace 𝕜 A] [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] [CompleteSpace X] [BanachLeftModule 𝕜 A X]
    (I : Submodule 𝕜 (WithLp 1 (Unitization 𝕜 A))) [BanachRightModule 𝕜 A I]
    (hI_mul : ∀ ⦃u : WithLp 1 (Unitization 𝕜 A)⦄, u ∈ I →
      ∀ v : WithLp 1 (Unitization 𝕜 A), u * v ∈ I)
    (hI_act : ∀ (u : I) (a : A),
      (actRight 𝕜 u a : WithLp 1 (Unitization 𝕜 A)) =
        (u : WithLp 1 (Unitization 𝕜 A)) * WithLp.unitizationInrL 𝕜 A a)
    {l : Filter I} {c : ℝ} (hc0 : 0 ≤ c) (hc : ∀ᶠ e in l, ‖e‖ ≤ c)
    (hl : ∀ u : I, Tendsto (fun e : I ↦
      (⟨(e : WithLp 1 (Unitization 𝕜 A)) * (u : WithLp 1 (Unitization 𝕜 A)),
        hI_mul e.2 (u : WithLp 1 (Unitization 𝕜 A))⟩ : I)) l (𝓝 u))
    (w : ProjectiveModuleTensor 𝕜 A I X) :
    Tendsto (fun e : I ↦ tmulL (𝕜 := 𝕜) (A := A) e (idealMulMap I hI_act w : X)) l (𝓝 w) := by
  let S : I → ProjectiveModuleTensor 𝕜 A I X →L[𝕜] ProjectiveModuleTensor 𝕜 A I X :=
    fun e ↦ ((tmulL (𝕜 := 𝕜) (A := A) e).comp (idealActionSubmodule (X := X) I).subtypeL).comp
      (idealMulMap I hI_act)
  have hS_norm : ∀ᶠ e in l, ‖S e‖ ≤ c := hc.mono fun e he ↦ by
    refine ContinuousLinearMap.opNorm_le_bound _ hc0 fun w' ↦ ?_
    calc ‖tmulL (𝕜 := 𝕜) (A := A) e (idealMulMap I hI_act w' : X)‖
        ≤ ‖e‖ * ‖(idealMulMap I hI_act w' : X)‖ := norm_tmulL_apply_apply_le e _
      _ = ‖e‖ * ‖idealMulMap I hI_act w'‖ := rfl
      _ ≤ c * (1 * ‖w'‖) := mul_le_mul he
          ((idealMulMap I hI_act).le_of_opNorm_le (norm_idealMulMap_le I hI_act) w')
          (norm_nonneg _) hc0
      _ = c * ‖w'‖ := by ring
  exact mem_of_isClosed_of_tmulL_mem
    (isClosed_fixedTendstoSubmodule hc0 hS_norm)
    (tendsto_tmulL_idealMulMap_pure I hI_mul hI_act hl) w

/-- **Topological injectivity of `idealMulMap`**: if `I ≤ A_+` is a right ideal admitting a left
approximate identity bounded by `c ≥ 0` along a proper filter `l`, then
`‖w‖ ≤ c * ‖idealMulMap I hI_act w‖` for every `w ∈ I ⊗̂_A X`. -/
theorem norm_le_mul_idealMulMap_of_leftApproxIdentity
    {𝕜 A X : Type*} [NontriviallyNormedField 𝕜]
    [NonUnitalNormedRing A] [NormedSpace 𝕜 A] [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] [CompleteSpace X] [BanachLeftModule 𝕜 A X]
    (I : Submodule 𝕜 (WithLp 1 (Unitization 𝕜 A))) [BanachRightModule 𝕜 A I]
    (hI_mul : ∀ ⦃u : WithLp 1 (Unitization 𝕜 A)⦄, u ∈ I →
      ∀ v : WithLp 1 (Unitization 𝕜 A), u * v ∈ I)
    (hI_act : ∀ (u : I) (a : A),
      (actRight 𝕜 u a : WithLp 1 (Unitization 𝕜 A)) =
        (u : WithLp 1 (Unitization 𝕜 A)) * WithLp.unitizationInrL 𝕜 A a)
    {l : Filter I} [l.NeBot] {c : ℝ} (hc0 : 0 ≤ c) (hc : ∀ᶠ e in l, ‖e‖ ≤ c)
    (hl : ∀ u : I, Tendsto (fun e : I ↦
      (⟨(e : WithLp 1 (Unitization 𝕜 A)) * (u : WithLp 1 (Unitization 𝕜 A)),
        hI_mul e.2 (u : WithLp 1 (Unitization 𝕜 A))⟩ : I)) l (𝓝 u))
    (w : ProjectiveModuleTensor 𝕜 A I X) :
    ‖w‖ ≤ c * ‖idealMulMap I hI_act w‖ := by
  have htend :=
    (tendsto_tmulL_idealMulMap_of_leftApproxIdentity I hI_mul hI_act hc0 hc hl w).norm
  refine le_of_tendsto htend (hc.mono fun e he ↦ ?_)
  exact (norm_tmulL_apply_apply_le e (idealMulMap I hI_act w : X)).trans
    (mul_le_mul_of_nonneg_right he (norm_nonneg _))

/-- **Surjectivity of `idealMulMap`**: under the hypotheses of
`norm_le_mul_idealMulMap_of_leftApproxIdentity`, the multiplication map
`i_{I, X} : I ⊗̂_A X →L[𝕜] cl_X(span(I · X))` is surjective. -/
theorem surjective_idealMulMap_of_leftApproxIdentity
    {𝕜 A X : Type*} [NontriviallyNormedField 𝕜]
    [NonUnitalNormedRing A] [NormedSpace 𝕜 A] [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] [CompleteSpace X] [BanachLeftModule 𝕜 A X]
    (I : Submodule 𝕜 (WithLp 1 (Unitization 𝕜 A))) [BanachRightModule 𝕜 A I]
    (hI_mul : ∀ ⦃u : WithLp 1 (Unitization 𝕜 A)⦄, u ∈ I →
      ∀ v : WithLp 1 (Unitization 𝕜 A), u * v ∈ I)
    (hI_act : ∀ (u : I) (a : A),
      (actRight 𝕜 u a : WithLp 1 (Unitization 𝕜 A)) =
        (u : WithLp 1 (Unitization 𝕜 A)) * WithLp.unitizationInrL 𝕜 A a)
    {l : Filter I} [l.NeBot] {c : ℝ} (hc0 : 0 ≤ c) (hc : ∀ᶠ e in l, ‖e‖ ≤ c)
    (hl : ∀ u : I, Tendsto (fun e : I ↦
      (⟨(e : WithLp 1 (Unitization 𝕜 A)) * (u : WithLp 1 (Unitization 𝕜 A)),
        hI_mul e.2 (u : WithLp 1 (Unitization 𝕜 A))⟩ : I)) l (𝓝 u)) :
    Function.Surjective (idealMulMap (X := X) I hI_act) := by
  let T := idealMulMap (X := X) I hI_act
  have hbound : ∀ w, ‖w‖ ≤ c * ‖T w‖ :=
    norm_le_mul_idealMulMap_of_leftApproxIdentity I hI_mul hI_act hc0 hc hl
  let Rsub : Submodule 𝕜 X :=
    (LinearMap.range T.toLinearMap).map (idealActionSubmodule (X := X) I).subtype
  have hR_closed : IsClosed (Rsub : Set X) := by
    refine IsSeqClosed.isClosed fun y z hy_mem hy_tend ↦ ?_
    have hy_range : ∀ n, ∃ w, (T w : X) = y n := fun n ↦ by
      obtain ⟨_, ⟨w, rfl⟩, hval⟩ := hy_mem n
      exact ⟨w, hval⟩
    choose w hw using hy_range
    have hw_cauchy : CauchySeq w := Metric.cauchySeq_iff.mpr fun ε hε ↦ by
      have hc1 : 0 < c + 1 := by linarith
      obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hy_tend.cauchySeq (ε / (c + 1)) (div_pos hε hc1)
      refine ⟨N, fun m hm n hn ↦ ?_⟩
      rw [dist_eq_norm]
      have hmn := hN m hm n hn
      rw [dist_eq_norm, ← hw m, ← hw n] at hmn
      have hsub : ‖T (w m - w n)‖ = ‖(T (w m) : X) - (T (w n) : X)‖ := by
        rw [map_sub]; rfl
      calc ‖w m - w n‖ ≤ c * ‖T (w m - w n)‖ := hbound (w m - w n)
        _ ≤ (c + 1) * ‖T (w m - w n)‖ :=
            mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
        _ = (c + 1) * ‖(T (w m) : X) - (T (w n) : X)‖ := by rw [hsub]
        _ < (c + 1) * (ε / (c + 1)) := mul_lt_mul_of_pos_left hmn hc1
        _ = ε := mul_div_cancel₀ ε hc1.ne'
    obtain ⟨w₀, hw₀⟩ := cauchySeq_tendsto_of_complete hw_cauchy
    have hTw₀ : Tendsto (fun n ↦ (T (w n) : X)) atTop (𝓝 (T w₀ : X)) :=
      (((idealActionSubmodule (X := X) I).subtypeL.comp T).continuous.tendsto w₀).comp hw₀
    have heq : (T w₀ : X) = z := tendsto_nhds_unique hTw₀ (by simpa only [hw] using hy_tend)
    exact ⟨T w₀, ⟨w₀, rfl⟩, heq⟩
  have hle : idealActionSubmodule (X := X) I ≤ Rsub := by
    refine Submodule.topologicalClosure_minimal _ ?_ hR_closed
    rw [Submodule.span_le]
    rintro _ ⟨⟨u, x⟩, rfl⟩
    refine ⟨T (tmulL (A := A) u x), ⟨tmulL (A := A) u x, rfl⟩, ?_⟩
    exact coe_idealMulMap_tmulL I hI_act u x
  intro y
  obtain ⟨y', ⟨w, rfl⟩, hy'⟩ := hle y.2
  exact ⟨w, Subtype.ext hy'⟩

/-- **Isometric ideal multiplication theorem**: when `I ≤ A_+` is a right ideal admitting a
contractive (`c = 1`) left approximate identity along a proper filter `l`, `i_{I, X}` lifts to a
linear isometric equivalence `I ⊗̂_A X ≃ₗᵢ[𝕜] cl_X(span(I · X))`. -/
def idealMulIsometryOfContractive
    {𝕜 A X : Type*} [NontriviallyNormedField 𝕜]
    [NonUnitalNormedRing A] [NormedSpace 𝕜 A] [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] [CompleteSpace X] [BanachLeftModule 𝕜 A X]
    (I : Submodule 𝕜 (WithLp 1 (Unitization 𝕜 A))) [BanachRightModule 𝕜 A I]
    (hI_mul : ∀ ⦃u : WithLp 1 (Unitization 𝕜 A)⦄, u ∈ I →
      ∀ v : WithLp 1 (Unitization 𝕜 A), u * v ∈ I)
    (hI_act : ∀ (u : I) (a : A),
      (actRight 𝕜 u a : WithLp 1 (Unitization 𝕜 A)) =
        (u : WithLp 1 (Unitization 𝕜 A)) * WithLp.unitizationInrL 𝕜 A a)
    {l : Filter I} [l.NeBot] (hc : ∀ᶠ e in l, ‖e‖ ≤ 1)
    (hl : ∀ u : I, Tendsto (fun e : I ↦
      (⟨(e : WithLp 1 (Unitization 𝕜 A)) * (u : WithLp 1 (Unitization 𝕜 A)),
        hI_mul e.2 (u : WithLp 1 (Unitization 𝕜 A))⟩ : I)) l (𝓝 u)) :
    ProjectiveModuleTensor 𝕜 A I X ≃ₗᵢ[𝕜] idealActionSubmodule (X := X) I :=
  LinearIsometryEquiv.ofSurjective
    { toLinearMap := (idealMulMap (X := X) I hI_act).toLinearMap
      norm_map' w := le_antisymm
        (by simpa using (idealMulMap I hI_act).le_of_opNorm_le (norm_idealMulMap_le I hI_act) w)
        (by simpa using
              norm_le_mul_idealMulMap_of_leftApproxIdentity I hI_mul hI_act zero_le_one hc hl w) }
    (surjective_idealMulMap_of_leftApproxIdentity I hI_mul hI_act zero_le_one hc hl)

end UnitizationAndIdeal

end ProjectiveModuleTensor

end BanachAlgebra
