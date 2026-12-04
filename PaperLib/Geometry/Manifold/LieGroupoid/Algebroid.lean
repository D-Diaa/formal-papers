module

public import PaperLib.Geometry.Manifold.LieGroupoid.Bisection

import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions

/-!
# Associated Lie Algebroid Fibers, Right Translations, and Adjoint Representations

This module develops the infinitesimal geometry of a Lie groupoid `G ⇉ M` along its unit section
and source fibers, following Mackenzie (2005):

1. `LieGroupoid.algebroidFiber`: the fiber `AG_p = ker(T_{1_p} α) ≤ T_{1_p} G` of the associated
   Lie algebroid `AG` over `p ∈ M`.
2. `LieGroupoid.anchorMap`: the anchor linear map `ρ_p = T_{1_p} β |_{AG_p} : AG_p →L[ℝ] T_p M`.
3. `LieGroupoid.isotropyLieFiber`: the fiber `(A I_G)_p = ker(T_{1_p} α) ∩ ker(T_{1_p} β)` of the
   isotropy Lie algebroid `A I_G` over `p ∈ M`.
4. `LieGroupoid.curveVelocity`, `LieGroupoid.rightTransCurveVelocity`, and
   `LieGroupoid.conjCurveVelocity`: tangent velocities of curves in `α`-fibers, right-translated
   velocities `R_{g*}(v) ∈ ker(T_g α)` satisfying `T_g β (R_{g*}(v)) = ρ_{β(g)}(v)`, and
   conjugation-transported velocities `Ad_g(v) ∈ (A I_G)_{β(g)}` along isotropy curves.

## Main declarations

* `LieGroupoid.algebroidFiber`: the Lie algebroid fiber `ker(mfderiv src (unit p))`.
* `LieGroupoid.anchorMap`: the anchor `mfderiv tgt (unit p)` restricted to `algebroidFiber p`.
* `LieGroupoid.isotropyLieFiber`: the isotropy Lie algebroid fiber `ker(T src) ∩ ker(T tgt)`.
* `LieGroupoid.curveVelocity`, `LieGroupoid.rightTransCurveVelocity`: velocities of curves in
  `α`-fibers and their right translations `R_{g*}`.
* `LieGroupoid.conjCurveVelocity`: adjoint action `Ad_g` on velocities of vertex isotropy curves.
-/

public section

open Function Manifold Module Set Topology
open scoped ContDiff LieGroup Manifold

universe u v w z

namespace LieGroupoid

section Algebroid

variable {EM HM : Type u} [NormedAddCommGroup EM] [NormedSpace ℝ EM]
  [TopologicalSpace HM] {IM : ModelWithCorners ℝ EM HM}
  {EG HG : Type v} [NormedAddCommGroup EG] [NormedSpace ℝ EG]
  [TopologicalSpace HG] {IG : ModelWithCorners ℝ EG HG}
  {M : Type w} [TopologicalSpace M] [ChartedSpace HM M] [IsManifold IM ∞ M]
  {G : Type z} [TopologicalSpace G] [ChartedSpace HG G] [IsManifold IG ∞ G]
  (LG : LieGroupoid IM IG M G)

/-! ### Associated Lie algebroid fibers and anchor map -/

private noncomputable def tangentCast {x y : M} (h : x = y) :
    TangentSpace IM x →L[ℝ] TangentSpace IM y :=
  h ▸ ContinuousLinearMap.id ℝ (TangentSpace IM x)

omit [IsManifold IM ∞ M] in
private theorem tangentCast_apply {x y : M} (h : x = y) (v : TangentSpace IM x) :
    tangentCast h v = h ▸ v := by
  subst h; rfl

/-- The fiber `AG_p = ker(T_{1_p} α)` of the associated Lie algebroid `AG` over `p ∈ M`. -/
@[expose] noncomputable def algebroidFiber (p : M) :
    Submodule ℝ (TangentSpace IG (LG.unit p)) :=
  LinearMap.ker
    ((mfderiv IG IM LG.src (LG.unit p) :
      TangentSpace IG (LG.unit p) →L[ℝ] TangentSpace IM (LG.src (LG.unit p))) :
      TangentSpace IG (LG.unit p) →ₗ[ℝ] TangentSpace IM (LG.src (LG.unit p)))

/-- Membership characterization for `LieGroupoid.algebroidFiber`. -/
@[simp] theorem mem_algebroidFiber_iff (p : M) (v : TangentSpace IG (LG.unit p)) :
    v ∈ LG.algebroidFiber p ↔ mfderiv IG IM LG.src (LG.unit p) v = 0 :=
  Iff.rfl

/-- The anchor linear map `ρ_p = T_{1_p} β |_{AG_p} : AG_p →L[ℝ] T_p M` of the associated Lie
algebroid `AG`. -/
noncomputable def anchorMap (p : M) : LG.algebroidFiber p →L[ℝ] TangentSpace IM p :=
  (tangentCast (LG.tgt_unit p)).comp
    ((mfderiv IG IM LG.tgt (LG.unit p)).comp (LG.algebroidFiber p).subtypeL)

/-- Pointwise evaluation of `LieGroupoid.anchorMap`. -/
theorem anchorMap_def (p : M) (v : LG.algebroidFiber p) :
    LG.anchorMap p v =
      LG.tgt_unit p ▸ (mfderiv IG IM LG.tgt (LG.unit p) v) := by
  change tangentCast (LG.tgt_unit p) (mfderiv IG IM LG.tgt (LG.unit p) v) = _
  exact tangentCast_apply (LG.tgt_unit p) (mfderiv IG IM LG.tgt (LG.unit p) v)

/-- The fiber `(A I_G)_p = ker(T_{1_p} α) ∩ ker(T_{1_p} β)` of the isotropy Lie algebroid
`A I_G` over `p ∈ M`. -/
@[expose] noncomputable def isotropyLieFiber (p : M) :
    Submodule ℝ (TangentSpace IG (LG.unit p)) :=
  LG.algebroidFiber p ⊓
    LinearMap.ker
      ((mfderiv IG IM LG.tgt (LG.unit p) :
        TangentSpace IG (LG.unit p) →L[ℝ] TangentSpace IM (LG.tgt (LG.unit p))) :
        TangentSpace IG (LG.unit p) →ₗ[ℝ] TangentSpace IM (LG.tgt (LG.unit p)))

/-- Membership characterization for `LieGroupoid.isotropyLieFiber`. -/
@[simp] theorem mem_isotropyLieFiber_iff (p : M) (v : TangentSpace IG (LG.unit p)) :
    v ∈ LG.isotropyLieFiber p ↔
      mfderiv IG IM LG.src (LG.unit p) v = 0 ∧ mfderiv IG IM LG.tgt (LG.unit p) v = 0 :=
  Iff.rfl

/-- The anchor map vanishes identically on the isotropy Lie algebroid fiber `(A I_G)_p`. -/
theorem anchorMap_eq_zero_of_mem_isotropyLieFiber (p : M)
    {v : TangentSpace IG (LG.unit p)} (hv : v ∈ LG.isotropyLieFiber p) :
    LG.anchorMap p ⟨v, hv.1⟩ = 0 := by
  have hv2 : mfderiv IG IM LG.tgt (LG.unit p) v = 0 := hv.2
  change tangentCast (LG.tgt_unit p) (mfderiv IG IM LG.tgt (LG.unit p) v) = 0
  rw [hv2, map_zero]

/-! ### Velocities of `α`-fiber curves and right-invariant tangent translation -/

private noncomputable def unitTangent : TangentSpace 𝓘(ℝ) (0 : ℝ) := (1 : ℝ)

/-- Tangent velocity `γ'(0) ∈ T_{γ(0)} G` of a curve `γ : ℝ → G` at `t = 0`. -/
@[expose] noncomputable def curveVelocity (γ : ℝ → G) : TangentSpace IG (γ 0) :=
  mfderiv 𝓘(ℝ) IG γ 0 ((1 : ℝ) : TangentSpace 𝓘(ℝ) (0 : ℝ))

/-- A smooth curve `γ : ℝ → G` lying in the `α`-fiber `α⁻¹(p)` with `γ(0) = 1_p` has initial
velocity `γ'(0) ∈ AG_p`. -/
theorem curveVelocity_mem_algebroidFiber {p : M} {γ : ℝ → G}
    (hγ : ContMDiff 𝓘(ℝ) IG ∞ γ) (hsrc : ∀ t : ℝ, LG.src (γ t) = p)
    (h0 : γ 0 = LG.unit p) :
    h0 ▸ curveVelocity (IG := IG) γ ∈ LG.algebroidFiber p := by
  rw [mem_algebroidFiber_iff]
  have hcomp : (LG.src ∘ γ) = fun _ : ℝ ↦ p := funext hsrc
  have hd : mfderiv 𝓘(ℝ) IM (LG.src ∘ γ) 0 unitTangent = 0 := by
    rw [hcomp, mfderiv_const]; simp
  rw [mfderiv_comp 0 (LG.contMDiff_src.mdifferentiableAt (by simp))
    (hγ.mdifferentiableAt (by simp)), ContinuousLinearMap.comp_apply] at hd
  have hpt : ∀ (x : G) (hx : x = LG.unit p) (v : TangentSpace IG x),
      mfderiv IG IM LG.src (LG.unit p) (hx ▸ v) =
        (congrArg LG.src hx) ▸ mfderiv IG IM LG.src x v := by
    rintro x rfl v; rfl
  change mfderiv IG IM LG.src (LG.unit p)
    (h0 ▸ mfderiv 𝓘(ℝ) IG γ 0 unitTangent) = 0
  rw [hpt (γ 0) h0, hd]
  have hpt0 : ∀ (y : M) (hy : y = LG.src (LG.unit p)),
      hy ▸ (0 : TangentSpace IM y) = (0 : TangentSpace IM (LG.src (LG.unit p))) := by
    rintro y rfl; rfl
  exact hpt0 _ _

/-- Right-translated tangent vector `R_{g*}(γ'(0)) ∈ T_g G` along a curve `γ : ℝ → G` in the
`α`-fiber `α⁻¹(β(g))` with `γ(0) = 1_{β(g)}`. -/
noncomputable def rightTransCurveVelocity (g : G) (γ : ℝ → G) : TangentSpace IG g :=
  mfderiv 𝓘(ℝ) IG (fun t : ℝ ↦ LG.mul (γ t) g) 0 unitTangent

/-- Right translation of an `α`-fiber curve velocity lies in the `α`-vertical subspace
`ker(T_g α)` at `g`. -/
theorem src_mfderiv_rightTransCurveVelocity {g : G} {γ : ℝ → G}
    (hγ : ContMDiff 𝓘(ℝ) IG ∞ γ) (hsrc : ∀ t : ℝ, LG.src (γ t) = LG.tgt g)
    (h0 : γ 0 = LG.unit (LG.tgt g)) :
    mfderiv IG IM LG.src g (LG.rightTransCurveVelocity g γ) = 0 := by
  have hmul_eq : LG.mul (γ 0) g = g := by rw [h0, LG.mul_unit_left]
  have hsmooth : ContMDiff 𝓘(ℝ) IG ∞ (fun t : ℝ ↦ LG.mul (γ t) g) :=
    LG.contMDiffOn_mul.comp_contMDiff (hγ.prodMk contMDiff_const) fun t ↦ hsrc t
  have hcomp : (LG.src ∘ fun t : ℝ ↦ LG.mul (γ t) g) = fun _ : ℝ ↦ LG.src g :=
    funext fun t ↦ LG.src_mul (hsrc t)
  have hd : mfderiv 𝓘(ℝ) IM (LG.src ∘ fun t : ℝ ↦ LG.mul (γ t) g) 0 unitTangent = 0 := by
    rw [hcomp, mfderiv_const]; simp
  rw [mfderiv_comp 0 (LG.contMDiff_src.mdifferentiableAt (by simp))
    (hsmooth.mdifferentiableAt (by simp)), ContinuousLinearMap.comp_apply] at hd
  have hpt : ∀ (x : G) (hx : x = g) (v : TangentSpace IG x),
      mfderiv IG IM LG.src g v =
        (congrArg LG.src hx) ▸ mfderiv IG IM LG.src x v := by
    rintro x rfl v; rfl
  change mfderiv IG IM LG.src g
    (mfderiv 𝓘(ℝ) IG (fun t : ℝ ↦ LG.mul (γ t) g) 0 unitTangent) = 0
  rw [hpt (LG.mul (γ 0) g) hmul_eq, hd]
  have hpt0 : ∀ (y : M) (hy : y = LG.src g),
      hy ▸ (0 : TangentSpace IM y) = (0 : TangentSpace IM (LG.src g)) := by
    rintro y rfl; rfl
  exact hpt0 _ _

/-- The target differential `T_g β` maps the right-translated velocity `R_{g*}(γ'(0))` to the
anchor `ρ_{β(g)}(γ'(0))` at `β(g)`. -/
theorem tgt_mfderiv_rightTransCurveVelocity {g : G} {γ : ℝ → G}
    (hγ : ContMDiff 𝓘(ℝ) IG ∞ γ) (hsrc : ∀ t : ℝ, LG.src (γ t) = LG.tgt g)
    (h0 : γ 0 = LG.unit (LG.tgt g)) :
    mfderiv IG IM LG.tgt g (LG.rightTransCurveVelocity g γ) =
      LG.anchorMap (LG.tgt g)
        ⟨h0 ▸ curveVelocity (IG := IG) γ, LG.curveVelocity_mem_algebroidFiber hγ hsrc h0⟩ := by
  rw [anchorMap_def]
  change mfderiv IG IM LG.tgt g
      (mfderiv 𝓘(ℝ) IG (fun t : ℝ ↦ LG.mul (γ t) g) 0 unitTangent) =
    LG.tgt_unit (LG.tgt g) ▸
      mfderiv IG IM LG.tgt (LG.unit (LG.tgt g))
        (h0 ▸ mfderiv 𝓘(ℝ) IG γ 0 unitTangent)
  have hmul_eq : LG.mul (γ 0) g = g := by rw [h0, LG.mul_unit_left]
  have hsmooth : ContMDiff 𝓘(ℝ) IG ∞ (fun t : ℝ ↦ LG.mul (γ t) g) :=
    LG.contMDiffOn_mul.comp_contMDiff (hγ.prodMk contMDiff_const) fun t ↦ hsrc t
  have hcomp : (LG.tgt ∘ fun t : ℝ ↦ LG.mul (γ t) g) = (LG.tgt ∘ γ) :=
    funext fun t ↦ LG.tgt_mul (hsrc t)
  have hd1 : mfderiv 𝓘(ℝ) IM (LG.tgt ∘ fun t : ℝ ↦ LG.mul (γ t) g) 0 unitTangent =
      mfderiv 𝓘(ℝ) IM (LG.tgt ∘ γ) 0 unitTangent := by rw [hcomp]
  rw [mfderiv_comp 0 (LG.contMDiff_tgt.mdifferentiableAt (by simp))
      (hsmooth.mdifferentiableAt (by simp)),
    mfderiv_comp 0 (LG.contMDiff_tgt.mdifferentiableAt (by simp))
      (hγ.mdifferentiableAt (by simp)),
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply] at hd1
  have hpt : ∀ (x : G) (hx : x = g) (v : TangentSpace IG x),
      mfderiv IG IM LG.tgt g v =
        cast (congrArg (TangentSpace IM) (congrArg LG.tgt hx)) (mfderiv IG IM LG.tgt x v) := by
    rintro x rfl v; rfl
  have hpt0 : ∀ (x : G) (hx : x = LG.unit (LG.tgt g)) (v : TangentSpace IG x),
      mfderiv IG IM LG.tgt (LG.unit (LG.tgt g)) (hx ▸ v) =
        cast (congrArg (TangentSpace IM) (congrArg LG.tgt hx)) (mfderiv IG IM LG.tgt x v) := by
    rintro x rfl v; rfl
  have hcast : ∀ {y₁ y₂ : M} (h : y₁ = y₂) (v : TangentSpace IM y₁),
      h ▸ v = cast (congrArg (TangentSpace IM) h) v := by
    rintro y₁ _ rfl v; rfl
  rw [hpt (LG.mul (γ 0) g) hmul_eq, hpt0 (γ 0) h0, hd1, hcast, cast_cast]; rfl

/-- Left-translated tangent vector `L_{g*}(γ'(0)) = -d/dt|_{t=0} m(g, ι(γ(t))) ∈ T_g G` along a
curve `γ : ℝ → G` in the `α`-fiber `α⁻¹(α(g))` with `γ(0) = 1_{α(g)}`. -/
noncomputable def leftTransCurveVelocity (g : G) (γ : ℝ → G) (h0 : γ 0 = LG.unit (LG.src g)) :
    TangentSpace IG g :=
  have hmul_eq : LG.mul g (LG.inv (γ 0)) = g := by rw [h0, LG.inv_unit, LG.mul_unit_right]
  hmul_eq ▸ (-mfderiv 𝓘(ℝ) IG (fun t : ℝ ↦ LG.mul g (LG.inv (γ t))) 0 unitTangent)

/-- Left translation of an `α`-fiber curve velocity lies in the `β`-vertical subspace
`ker(T_g β)` at `g`. -/
theorem tgt_mfderiv_leftTransCurveVelocity {g : G} {γ : ℝ → G}
    (hγ : ContMDiff 𝓘(ℝ) IG ∞ γ) (hsrc : ∀ t : ℝ, LG.src (γ t) = LG.src g)
    (h0 : γ 0 = LG.unit (LG.src g)) :
    mfderiv IG IM LG.tgt g (LG.leftTransCurveVelocity g γ h0) = 0 := by
  have hcomp_ok : ∀ t : ℝ, LG.src g = LG.tgt (LG.inv (γ t)) := fun t ↦ by
    rw [LG.tgt_inv, hsrc t]
  have hmul_eq : LG.mul g (LG.inv (γ 0)) = g := by
    rw [h0, LG.inv_unit, LG.mul_unit_right]
  have hsmooth : ContMDiff 𝓘(ℝ) IG ∞ (fun t : ℝ ↦ LG.mul g (LG.inv (γ t))) :=
    LG.contMDiffOn_mul.comp_contMDiff
      (contMDiff_const.prodMk (LG.contMDiff_inv.comp hγ)) hcomp_ok
  have hcomp : (LG.tgt ∘ fun t : ℝ ↦ LG.mul g (LG.inv (γ t))) = fun _ : ℝ ↦ LG.tgt g :=
    funext fun t ↦ LG.tgt_mul (hcomp_ok t)
  have hd : mfderiv 𝓘(ℝ) IM (LG.tgt ∘ fun t : ℝ ↦ LG.mul g (LG.inv (γ t))) 0 unitTangent = 0 := by
    rw [hcomp, mfderiv_const]; simp
  rw [mfderiv_comp 0 (LG.contMDiff_tgt.mdifferentiableAt (by simp))
    (hsmooth.mdifferentiableAt (by simp)), ContinuousLinearMap.comp_apply] at hd
  have hpt : ∀ (x : G) (hx : x = g) (v : TangentSpace IG x),
      mfderiv IG IM LG.tgt g (hx ▸ v) =
        (congrArg LG.tgt hx) ▸ mfderiv IG IM LG.tgt x v := by
    rintro x rfl v; rfl
  have hpt0 : ∀ (y : M) (hy : y = LG.tgt g),
      hy ▸ (0 : TangentSpace IM y) = (0 : TangentSpace IM (LG.tgt g)) := by
    rintro y rfl; rfl
  unfold leftTransCurveVelocity
  rw [hpt (LG.mul g (LG.inv (γ 0))) hmul_eq, map_neg, hd, neg_zero, hpt0 _ _]

/-- The source differential `T_g α` maps the left-translated velocity `L_{g*}(γ'(0))` to
`-ρ_{α(g)}(γ'(0))` at `α(g)`. -/
theorem src_mfderiv_leftTransCurveVelocity {g : G} {γ : ℝ → G}
    (hγ : ContMDiff 𝓘(ℝ) IG ∞ γ) (hsrc : ∀ t : ℝ, LG.src (γ t) = LG.src g)
    (h0 : γ 0 = LG.unit (LG.src g)) :
    mfderiv IG IM LG.src g (LG.leftTransCurveVelocity g γ h0) =
      -LG.anchorMap (LG.src g)
        ⟨h0 ▸ curveVelocity (IG := IG) γ, LG.curveVelocity_mem_algebroidFiber hγ hsrc h0⟩ := by
  rw [anchorMap_def]
  have hcomp_ok : ∀ t : ℝ, LG.src g = LG.tgt (LG.inv (γ t)) := fun t ↦ by
    rw [LG.tgt_inv, hsrc t]
  have hmul_eq : LG.mul g (LG.inv (γ 0)) = g := by
    rw [h0, LG.inv_unit, LG.mul_unit_right]
  have hsmooth : ContMDiff 𝓘(ℝ) IG ∞ (fun t : ℝ ↦ LG.mul g (LG.inv (γ t))) :=
    LG.contMDiffOn_mul.comp_contMDiff
      (contMDiff_const.prodMk (LG.contMDiff_inv.comp hγ)) hcomp_ok
  have hcomp : (LG.src ∘ fun t : ℝ ↦ LG.mul g (LG.inv (γ t))) = (LG.tgt ∘ γ) :=
    funext fun t ↦ by
      rw [Function.comp_apply, LG.src_mul (hcomp_ok t), LG.src_inv, Function.comp_apply]
  have hd1 : mfderiv 𝓘(ℝ) IM (LG.src ∘ fun t : ℝ ↦ LG.mul g (LG.inv (γ t))) 0 unitTangent =
      mfderiv 𝓘(ℝ) IM (LG.tgt ∘ γ) 0 unitTangent := by rw [hcomp]
  rw [mfderiv_comp 0 (LG.contMDiff_src.mdifferentiableAt (by simp))
      (hsmooth.mdifferentiableAt (by simp)),
    mfderiv_comp 0 (LG.contMDiff_tgt.mdifferentiableAt (by simp))
      (hγ.mdifferentiableAt (by simp)),
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply] at hd1
  have hpt : ∀ (x : G) (hx : x = g) (v : TangentSpace IG x),
      mfderiv IG IM LG.src g (hx ▸ v) =
        cast (congrArg (TangentSpace IM) (congrArg LG.src hx)) (mfderiv IG IM LG.src x v) := by
    rintro x rfl v; rfl
  have hpt0 : ∀ (x : G) (hx : x = LG.unit (LG.src g)) (v : TangentSpace IG x),
      mfderiv IG IM LG.tgt (LG.unit (LG.src g)) (hx ▸ v) =
        cast (congrArg (TangentSpace IM) (congrArg LG.tgt hx)) (mfderiv IG IM LG.tgt x v) := by
    rintro x rfl v; rfl
  have hcast : ∀ {y₁ y₂ : M} (h : y₁ = y₂) (v : TangentSpace IM y₁),
      h ▸ v = cast (congrArg (TangentSpace IM) h) v := by
    rintro y₁ _ rfl v; rfl
  have hpos : mfderiv IG IM LG.src g
      (hmul_eq ▸ mfderiv 𝓘(ℝ) IG (fun t : ℝ ↦ LG.mul g (LG.inv (γ t))) 0 unitTangent) =
      LG.tgt_unit (LG.src g) ▸
        mfderiv IG IM LG.tgt (LG.unit (LG.src g)) (h0 ▸ curveVelocity (IG := IG) γ) := by
    change mfderiv IG IM LG.src g
        (hmul_eq ▸ mfderiv 𝓘(ℝ) IG (fun t : ℝ ↦ LG.mul g (LG.inv (γ t))) 0 unitTangent) =
      LG.tgt_unit (LG.src g) ▸
        mfderiv IG IM LG.tgt (LG.unit (LG.src g)) (h0 ▸ mfderiv 𝓘(ℝ) IG γ 0 unitTangent)
    rw [hpt (LG.mul g (LG.inv (γ 0))) hmul_eq, hpt0 (γ 0) h0, hd1, hcast, cast_cast]; rfl
  have hneg_tr : ∀ {x y : G} (hx : x = y) (v : TangentSpace IG x),
      hx ▸ (-v) = -(hx ▸ v) := by
    rintro x _ rfl v; rfl
  unfold leftTransCurveVelocity
  rw [hneg_tr, map_neg, hpos]

/-! ### Adjoint action along vertex isotropy curves -/

/-- Helper lemma: conjugation of `1_{α(g)}` by `g` equals `1_{β(g)}`. -/
private theorem conj_unit_src (g : G) : LG.conj g (LG.unit (LG.src g)) = LG.unit (LG.tgt g) := by
  rw [LG.conj_apply, LG.mul_unit_right, LG.mul_inv_right]

/-- Adjoint transport `Ad_g(γ'(0)) ∈ T_{1_{β(g)}} G` of a vertex isotropy curve `γ : ℝ → G`
(`γ(t) ∈ I_{α(g)}`, `γ(0) = 1_{α(g)}`) under conjugation `h ↦ mul (mul g h) (inv g)`. -/
noncomputable def conjCurveVelocity (g : G) (γ : ℝ → G) (h0 : γ 0 = LG.unit (LG.src g)) :
    TangentSpace IG (LG.unit (LG.tgt g)) :=
  have hc0 : LG.conj g (γ 0) = LG.unit (LG.tgt g) := by rw [h0, LG.conj_unit_src]
  hc0 ▸ mfderiv 𝓘(ℝ) IG (fun t : ℝ ↦ LG.conj g (γ t)) 0 unitTangent

/-- Adjoint transport of a smooth vertex isotropy curve velocity lies in the isotropy Lie
algebroid fiber `(A I_G)_{β(g)}`. -/
theorem conjCurveVelocity_mem_isotropyLieFiber {g : G} {γ : ℝ → G}
    (hγ : ContMDiff 𝓘(ℝ) IG ∞ γ)
    (hsrc : ∀ t : ℝ, LG.src (γ t) = LG.src g)
    (htgt : ∀ t : ℝ, LG.tgt (γ t) = LG.src g)
    (h0 : γ 0 = LG.unit (LG.src g)) :
    LG.conjCurveVelocity g γ h0 ∈ LG.isotropyLieFiber (LG.tgt g) := by
  have hc0 : LG.conj g (γ 0) = LG.unit (LG.tgt g) := by rw [h0, LG.conj_unit_src]
  have hiso : ∀ t : ℝ, γ t ∈ LG.isotropySet := fun t ↦ (hsrc t).trans (htgt t).symm
  have hcomp1 : ∀ t : ℝ, LG.src g = LG.tgt (γ t) := fun t ↦ (htgt t).symm
  have hsmooth1 : ContMDiff 𝓘(ℝ) IG ∞ (fun t : ℝ ↦ LG.mul g (γ t)) :=
    LG.contMDiffOn_mul.comp_contMDiff (contMDiff_const.prodMk hγ) hcomp1
  have hcomp2 : ∀ t : ℝ, LG.src (LG.mul g (γ t)) = LG.tgt (LG.inv g) := fun t ↦ by
    rw [LG.src_mul (hcomp1 t), hsrc t, LG.tgt_inv]
  have hsmooth : ContMDiff 𝓘(ℝ) IG ∞ (fun t : ℝ ↦ LG.conj g (γ t)) :=
    LG.contMDiffOn_mul.comp_contMDiff (hsmooth1.prodMk contMDiff_const) hcomp2
  rw [mem_isotropyLieFiber_iff]
  constructor
  · have hfn : (LG.src ∘ fun t : ℝ ↦ LG.conj g (γ t)) = fun _ : ℝ ↦ LG.tgt g :=
      funext fun t ↦ LG.src_conj (hiso t) (hcomp1 t)
    have hd : mfderiv 𝓘(ℝ) IM (LG.src ∘ fun t : ℝ ↦ LG.conj g (γ t)) 0 unitTangent = 0 := by
      rw [hfn, mfderiv_const]; simp
    rw [mfderiv_comp 0 (LG.contMDiff_src.mdifferentiableAt (by simp))
      (hsmooth.mdifferentiableAt (by simp)), ContinuousLinearMap.comp_apply] at hd
    have hpt : ∀ (x : G) (hx : x = LG.unit (LG.tgt g)) (v : TangentSpace IG x),
        mfderiv IG IM LG.src (LG.unit (LG.tgt g)) (hx ▸ v) =
          (congrArg LG.src hx) ▸ mfderiv IG IM LG.src x v := by
      rintro x rfl v; rfl
    change mfderiv IG IM LG.src (LG.unit (LG.tgt g))
      (hc0 ▸ mfderiv 𝓘(ℝ) IG (fun t : ℝ ↦ LG.conj g (γ t)) 0 unitTangent) = 0
    rw [hpt (LG.conj g (γ 0)) hc0, hd]
    have hpt0 : ∀ (y : M) (hy : y = LG.src (LG.unit (LG.tgt g))),
        hy ▸ (0 : TangentSpace IM y) = (0 : TangentSpace IM (LG.src (LG.unit (LG.tgt g)))) := by
      rintro y rfl; rfl
    exact hpt0 _ _
  · have hfn : (LG.tgt ∘ fun t : ℝ ↦ LG.conj g (γ t)) = fun _ : ℝ ↦ LG.tgt g :=
      funext fun t ↦ LG.tgt_conj (hiso t) (hcomp1 t)
    have hd : mfderiv 𝓘(ℝ) IM (LG.tgt ∘ fun t : ℝ ↦ LG.conj g (γ t)) 0 unitTangent = 0 := by
      rw [hfn, mfderiv_const]; simp
    rw [mfderiv_comp 0 (LG.contMDiff_tgt.mdifferentiableAt (by simp))
      (hsmooth.mdifferentiableAt (by simp)), ContinuousLinearMap.comp_apply] at hd
    have hpt : ∀ (x : G) (hx : x = LG.unit (LG.tgt g)) (v : TangentSpace IG x),
        mfderiv IG IM LG.tgt (LG.unit (LG.tgt g)) (hx ▸ v) =
          (congrArg LG.tgt hx) ▸ mfderiv IG IM LG.tgt x v := by
      rintro x rfl v; rfl
    change mfderiv IG IM LG.tgt (LG.unit (LG.tgt g))
      (hc0 ▸ mfderiv 𝓘(ℝ) IG (fun t : ℝ ↦ LG.conj g (γ t)) 0 unitTangent) = 0
    rw [hpt (LG.conj g (γ 0)) hc0, hd]
    have hpt0 : ∀ (y : M) (hy : y = LG.tgt (LG.unit (LG.tgt g))),
        hy ▸ (0 : TangentSpace IM y) = (0 : TangentSpace IM (LG.tgt (LG.unit (LG.tgt g)))) := by
      rintro y rfl; rfl
    exact hpt0 _ _

/-- Adjoint transport by a unit arrow `1_p` fixes the velocity of any vertex isotropy curve at
`p`. -/
theorem conjCurveVelocity_unit {p : M} {γ : ℝ → G}
    (hsrc : ∀ t : ℝ, LG.src (γ t) = p)
    (htgt : ∀ t : ℝ, LG.tgt (γ t) = p)
    (h0 : γ 0 = LG.unit p) :
    LG.conjCurveVelocity (LG.unit p) γ (h0.trans (congrArg LG.unit (LG.src_unit p).symm)) =
      (h0.trans (congrArg LG.unit (LG.tgt_unit p).symm)) ▸ curveVelocity (IG := IG) γ := by
  have hfn : (fun t : ℝ ↦ LG.conj (LG.unit p) (γ t)) = γ := funext fun t ↦ by
    have hiso : γ t ∈ LG.isotropySet := (hsrc t).trans (htgt t).symm
    have heq : LG.unit (LG.src (γ t)) = LG.unit p := by rw [hsrc t]
    rw [← heq]
    exact LG.conj_unit hiso
  have h0' : γ 0 = LG.unit (LG.src (LG.unit p)) :=
    h0.trans (congrArg LG.unit (LG.src_unit p).symm)
  have hc0 : LG.conj (LG.unit p) (γ 0) = LG.unit (LG.tgt (LG.unit p)) := by
    rw [h0', LG.conj_unit_src]
  have hpt : ∀ (f₁ f₂ : ℝ → G) (hf : f₁ = f₂) (y : G) (hy1 : f₁ 0 = y) (hy2 : f₂ 0 = y),
      (hy1 ▸ mfderiv 𝓘(ℝ) IG f₁ 0 unitTangent) =
        (hy2 ▸ mfderiv 𝓘(ℝ) IG f₂ 0 unitTangent) := by
    rintro f₁ _ rfl y hy1 hy2
    rfl
  exact hpt (fun t : ℝ ↦ LG.conj (LG.unit p) (γ t)) γ hfn (LG.unit (LG.tgt (LG.unit p))) hc0
    (h0.trans (congrArg LG.unit (LG.tgt_unit p).symm))

end Algebroid

end LieGroupoid
