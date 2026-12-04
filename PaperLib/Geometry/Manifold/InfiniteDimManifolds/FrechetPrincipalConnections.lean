/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Manifold.InfiniteDimManifolds.FrechetPrincipalBundles
public import TauCeti.Geometry.Manifold.VectorBundle.Section.Topology
public import TauCeti.Geometry.Manifold.VectorBundle.Section.CountableSeminorms
public import TauCeti.Geometry.Manifold.VectorBundle.Section.Complete

import Mathlib.Topology.Compactness.Compact

/-!
# Fréchet Principal Connections, Curvature, Bianchi Identity, and Smooth Section Manifolds

Fréchet tangent spaces and differentials, adjoint representations and fundamental vector fields,
principal connection $1$-forms, horizontal splittings, curvature $2$-forms, the Cartan structure
equation and differential Bianchi identity (with flat trivial and non-flat Heisenberg connection
witnesses), and Fréchet manifold structures on `ContMDiffSection`, proved under standard Lean
axioms.
-/

public section

open Bundle Filter MulOpposite OpenPartialHomeomorph Set Topology
open BastianiDiff (HasDirectionalDerivAt bastianiDeriv)
open TauCeti (PrincipalBundle)
open scoped BastianiDiff ContDiff Manifold

namespace FrechetLie

/-! ### Section 1: Fréchet Tangent Spaces, Principal Connections, Curvature, and Bianchi Identity -/

section FrechetTangent

/-- The Fréchet tangent space `FrechetTangentSpace E M x` at `x : M`, identified with `E` via
the preferred chart `chartAt E x`. -/
abbrev FrechetTangentSpace (E M : Type*) (_x : M) := E

/-- Canonical differential `frechetMFDeriv E F f x : T_x M →L[ℝ] T_{f x} N`. -/
noncomputable def frechetMFDeriv (E : Type*) [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    (F : Type*) [AddCommGroup F] [Module ℝ F] [TopologicalSpace F] [ContinuousSMul ℝ F]
    {M N : Type*} [TopologicalSpace M] [ChartedSpace E M] [TopologicalSpace N] [ChartedSpace F N]
    (f : M → N) (x : M) : FrechetTangentSpace E M x →L[ℝ] FrechetTangentSpace F N (f x) :=
  bastianiDeriv ((chartAt F (f x)) ∘ f ∘ (chartAt E x).symm) (chartAt E x x)

/-- Definitional unfolding of `frechetMFDeriv`. -/
theorem frechetMFDeriv_def (E : Type*) [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    (F : Type*) [AddCommGroup F] [Module ℝ F] [TopologicalSpace F] [ContinuousSMul ℝ F]
    {M N : Type*} [TopologicalSpace M] [ChartedSpace E M] [TopologicalSpace N] [ChartedSpace F N]
    (f : M → N) (x : M) :
    frechetMFDeriv E F f x =
      bastianiDeriv ((chartAt F (f x)) ∘ f ∘ (chartAt E x).symm) (chartAt E x x) := by rfl

/-- The differential of a constant map vanishes. -/
@[simp]
theorem frechetMFDeriv_const {E F M N : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    [AddCommGroup F] [Module ℝ F] [UniformSpace F] [IsFrechetSpace ℝ F]
    [TopologicalSpace M] [ChartedSpace E M] [TopologicalSpace N] [ChartedSpace F N]
    (c : N) (x : M) : frechetMFDeriv E F (fun _ : M ↦ c) x = 0 := by
  rw [frechetMFDeriv_def]
  exact (HasDirectionalDerivAt.const (E := E) (chartAt F c c) (chartAt E x x)).bastianiDeriv

variable {E F G M N P : Type*}
  [AddCommGroup E] [Module ℝ E] [UniformSpace E] [IsFrechetSpace ℝ E]
  [AddCommGroup F] [Module ℝ F] [UniformSpace F] [IsFrechetSpace ℝ F]
  [AddCommGroup G] [Module ℝ G] [UniformSpace G] [IsFrechetSpace ℝ G]
  [TopologicalSpace M] [ChartedSpace E M] [TopologicalSpace N] [ChartedSpace F N]
  [TopologicalSpace P] [ChartedSpace G P]

/-- The differential of the identity map is the identity continuous linear operator. -/
@[simp, grind =]
theorem frechetMFDeriv_id (x : M) :
    frechetMFDeriv E E (id : M → M) x = ContinuousLinearMap.id ℝ E := by
  rw [frechetMFDeriv_def]
  have hev : ((chartAt E x) ∘ (id : M → M) ∘ (chartAt E x).symm) =ᶠ[𝓝 (chartAt E x x)] id :=
    Filter.eventuallyEq_of_mem ((chartAt E x).open_target.mem_nhds
      ((chartAt E x).map_source (mem_chart_source E x))) fun _ hy ↦ (chartAt E x).right_inv hy
  exact ((HasDirectionalDerivAt.id (chartAt E x x)).congr_of_eventuallyEq hev).bastianiDeriv

/-- **Chain rule for `frechetMFDeriv`** on locally smooth maps. -/
theorem frechetMFDeriv_comp_of_isSmoothOn {f : M → N} {g : N → P} {s : Set M} {t : Set N}
    (hg : IsSmoothOn F G g t) (hf : IsSmoothOn E F f s) {x : M} (hx : x ∈ s) (hfx : f x ∈ t) :
    frechetMFDeriv E G (g ∘ f) x = (frechetMFDeriv F G g (f x)).comp (frechetMFDeriv E F f x) := by
  obtain ⟨_, U, hU_open, hxU, hU_sub, hU_cd⟩ := isSmoothOn_iff.mp hf x hx
  obtain ⟨_, V, hV_open, hfxV, hV_sub, hV_cd⟩ := isSmoothOn_iff.mp hg (f x) hfx
  let e := chartAt E x; let e' := chartAt F (f x); let e'' := chartAt G (g (f x))
  have hfc : HasDirectionalDerivAt (e' ∘ f ∘ e.symm) (frechetMFDeriv E F f x) (e x) :=
    (hU_cd.of_le le_top).hasDirectionalDerivAt_bastianiDeriv (mem_image_of_mem e hxU)
  have he'V := (e'.isOpen_image_iff_of_subset_source (hV_sub.trans inter_subset_left)).mpr hV_open
  have hfeq : (e' ∘ f ∘ e.symm) (e x) = e' (f x) := by
    change e' (f (e.symm (e x))) = e' (f x); rw [e.left_inv (mem_chart_source E x)]
  have hcomp := hfc.comp (by rw [hfeq]; exact he'V.mem_nhds (mem_image_of_mem e' hfxV))
    (fun _ hy ↦ (hV_cd.of_le le_top).hasDirectionalDerivAt_bastianiDeriv hy)
    (BastianiDiff.contDiffOnNat_zero.mp
      ((hV_cd.of_le le_top).contDiffOnNat_bastianiDeriv (m := 0) he'V))
  have hev : (e'' ∘ (g ∘ f) ∘ e.symm) =ᶠ[𝓝 (e x)] ((e'' ∘ g ∘ e'.symm) ∘ (e' ∘ f ∘ e.symm)) :=
    Filter.eventuallyEq_of_mem
      (((e.isOpen_image_iff_of_subset_source (hU_sub.trans inter_subset_left)).mpr hU_open).mem_nhds
        (mem_image_of_mem e hxU)) fun _ ⟨z, hz, hy⟩ ↦ by
      rw [← hy]; change e'' (g (f (e.symm (e z)))) = e'' (g (e'.symm (e' (f (e.symm (e z))))))
      rw [e.left_inv (hU_sub hz).1, e'.left_inv (hU_sub hz).2]
  rw [hfeq] at hcomp; exact (hcomp.congr_of_eventuallyEq hev).bastianiDeriv

/-- **Chain rule for `frechetMFDeriv`** on globally smooth maps. -/
theorem frechetMFDeriv_comp {f : M → N} {g : N → P}
    (hg : IsSmooth F G g) (hf : IsSmooth E F f) (x : M) :
    frechetMFDeriv E G (g ∘ f) x = (frechetMFDeriv F G g (f x)).comp (frechetMFDeriv E F f x) :=
  frechetMFDeriv_comp_of_isSmoothOn (hg.isSmoothOn Set.univ)
    (hf.isSmoothOn Set.univ) trivial trivial

end FrechetTangent

section AdjointAndFundamental

section AdjointActionAPI
variable (E_G : Type*) [AddCommGroup E_G] [Module ℝ E_G] [TopologicalSpace E_G]
  [ContinuousSMul ℝ E_G] (G : Type*) [Group G] [TopologicalSpace G] [ChartedSpace E_G G]

/-- Adjoint action $\mathrm{Ad}_g = d(\mathrm{conj}_g)_1$ on the identity tangent space of `G`. -/
noncomputable def adjointAction (g : G) :
    FrechetTangentSpace E_G G 1 →L[ℝ] FrechetTangentSpace E_G G 1 :=
  frechetMFDeriv E_G E_G (fun h : G ↦ g * h * g⁻¹) 1

/-- Definitional unfolding of `adjointAction`. -/
theorem adjointAction_def (g : G) :
    adjointAction E_G G g = frechetMFDeriv E_G E_G (fun h : G ↦ g * h * g⁻¹) 1 := by rfl

/-- Pointwise evaluation of `adjointAction`. -/
@[simp, grind =] theorem adjointAction_apply (g : G) (v : FrechetTangentSpace E_G G 1) :
    adjointAction E_G G g v = frechetMFDeriv E_G E_G (fun h : G ↦ g * h * g⁻¹) 1 v := by rfl
end AdjointActionAPI

section AdjointRepAPI
variable {E_G G L : Type*} [AddCommGroup E_G] [Module ℝ E_G] [TopologicalSpace E_G]
  [ContinuousSMul ℝ E_G] [Group G] [TopologicalSpace G] [ChartedSpace E_G G]
  [AddCommGroup L] [Module ℝ L] [TopologicalSpace L]

/-- Adjoint representation $\mathrm{Ad}_g : L \to_L L$ on a Lie algebra model `L ≃L[ℝ] E_G`. -/
noncomputable def adjointRep (lieEquiv : L ≃L[ℝ] E_G) (g : G) : L →L[ℝ] L :=
  lieEquiv.symm.toContinuousLinearMap.comp
    ((adjointAction E_G G g).comp lieEquiv.toContinuousLinearMap)

/-- Definitional unfolding of `adjointRep`. -/
theorem adjointRep_def (lieEquiv : L ≃L[ℝ] E_G) (g : G) :
    adjointRep (G := G) lieEquiv g = lieEquiv.symm.toContinuousLinearMap.comp
      ((adjointAction E_G G g).comp lieEquiv.toContinuousLinearMap) := by rfl

/-- Pointwise evaluation of `adjointRep`. -/
@[simp, grind =] theorem adjointRep_apply (lieEquiv : L ≃L[ℝ] E_G) (g : G) (ξ : L) :
    adjointRep (G := G) lieEquiv g ξ = lieEquiv.symm (adjointAction E_G G g (lieEquiv ξ)) := by rfl
end AdjointRepAPI

/-- $\mathrm{Ad}_1 = \mathrm{id}_L$. -/
@[simp, grind =]
theorem adjointRep_one {E_G G L : Type*}
    [AddCommGroup E_G] [Module ℝ E_G] [UniformSpace E_G] [IsFrechetSpace ℝ E_G]
    [Group G] [TopologicalSpace G] [ChartedSpace E_G G]
    [AddCommGroup L] [Module ℝ L] [TopologicalSpace L] (lieEquiv : L ≃L[ℝ] E_G) :
    adjointRep (G := G) lieEquiv 1 = ContinuousLinearMap.id ℝ L := by
  have heq : (fun h : G ↦ (1 : G) * h * 1⁻¹) = id := funext fun _ ↦ by simp
  ext ξ; rw [adjointRep_apply, adjointAction_apply, heq, frechetMFDeriv_id]; simp

/-- Multiplicativity of the adjoint representation: $\mathrm{Ad}_{g_1 g_2} = \mathrm{Ad}_{g_1} \circ
\mathrm{Ad}_{g_2}$. -/
theorem adjointRep_mul {E_G G L : Type*}
    [AddCommGroup E_G] [Module ℝ E_G] [UniformSpace E_G] [IsFrechetSpace ℝ E_G]
    [Group G] [TopologicalSpace G] [ChartedSpace E_G G]
    [AddCommGroup L] [Module ℝ L] [TopologicalSpace L] (lieEquiv : L ≃L[ℝ] E_G) (g₁ g₂ : G)
    [IsFrechetLieGroup E_G G] :
    adjointRep (G := G) lieEquiv (g₁ * g₂) =
      (adjointRep (G := G) lieEquiv g₁).comp (adjointRep (G := G) lieEquiv g₂) := by
  have hc (g : G) : IsSmooth E_G E_G (fun h : G ↦ g * h * g⁻¹) :=
    (IsFrechetLieGroup.isSmooth_mul_right (E := E_G) g⁻¹).comp
      (IsFrechetLieGroup.isSmooth_mul_left (E := E_G) g)
  have hderiv := frechetMFDeriv_comp (hc g₁) (hc g₂) (1 : G)
  rw [show g₂ * 1 * g₂⁻¹ = 1 by simp] at hderiv
  have hcomp : (fun h : G ↦ g₁ * g₂ * h * (g₁ * g₂)⁻¹) =
      (fun h : G ↦ g₁ * h * g₁⁻¹) ∘ (fun h : G ↦ g₂ * h * g₂⁻¹) :=
    funext fun _ ↦ by simp [mul_assoc]
  ext ξ; rw [adjointRep_apply, adjointAction_apply, hcomp, hderiv]
  simp [ContinuousLinearMap.comp_apply]

section AdjointLieBracketAPI
variable {E_G G L : Type*} [AddCommGroup E_G] [Module ℝ E_G] [TopologicalSpace E_G]
  [ContinuousSMul ℝ E_G] [Group G] [TopologicalSpace G] [ChartedSpace E_G G]
  [LieRing L] [LieAlgebra ℝ L] [UniformSpace L] [hL : IsFrechetLieAlgebra L]

/-- Infinitesimal adjoint bracket coupling: differentiating `g ↦ Ad_g(η)` at `1` along
`w ∈ T_1 G` in the preferred chart at `1` yields `⁅lieEquiv.symm w, η⁆`. -/
def IsAdjointLieBracket (lieEquiv : L ≃L[ℝ] E_G) : Prop :=
  ∀ η : L, HasDirectionalDerivAt
    (fun z : E_G ↦ adjointRep (G := G) lieEquiv ((chartAt E_G (1 : G)).symm z) η)
    { toFun := fun w : E_G ↦ ⁅lieEquiv.symm w, η⁆
      map_add' := fun _ _ ↦ by simp only [map_add, add_lie]
      map_smul' := fun _ _ ↦ by simp only [map_smul, smul_lie, RingHom.id_apply]
      cont := hL.continuous_bracket.comp (lieEquiv.symm.continuous.prodMk continuous_const) }
    (chartAt E_G (1 : G) 1)

/-- Definitional unfolding of `IsAdjointLieBracket`. -/
theorem isAdjointLieBracket_def (lieEquiv : L ≃L[ℝ] E_G) :
    IsAdjointLieBracket (G := G) lieEquiv = ∀ η : L, HasDirectionalDerivAt
      (fun z : E_G ↦ adjointRep (G := G) lieEquiv ((chartAt E_G (1 : G)).symm z) η)
      { toFun := fun w : E_G ↦ ⁅lieEquiv.symm w, η⁆
        map_add' := fun _ _ ↦ by simp only [map_add, add_lie]
        map_smul' := fun _ _ ↦ by simp only [map_smul, smul_lie, RingHom.id_apply]
        cont := hL.continuous_bracket.comp (lieEquiv.symm.continuous.prodMk continuous_const) }
      (chartAt E_G (1 : G) 1) := by rfl

/-- Equivalence unfolding of `IsAdjointLieBracket`. -/
theorem isAdjointLieBracket_iff (lieEquiv : L ≃L[ℝ] E_G) :
    IsAdjointLieBracket (G := G) lieEquiv ↔ ∀ η : L, HasDirectionalDerivAt
      (fun z : E_G ↦ adjointRep (G := G) lieEquiv ((chartAt E_G (1 : G)).symm z) η)
      { toFun := fun w : E_G ↦ ⁅lieEquiv.symm w, η⁆
        map_add' := fun _ _ ↦ by simp only [map_add, add_lie]
        map_smul' := fun _ _ ↦ by simp only [map_smul, smul_lie, RingHom.id_apply]
        cont := hL.continuous_bracket.comp (lieEquiv.symm.continuous.prodMk continuous_const) }
      (chartAt E_G (1 : G) 1) := by rfl
end AdjointLieBracketAPI

section FundamentalAPI
variable (E_B E_G : Type*) [AddCommGroup E_B] [Module ℝ E_B] [TopologicalSpace E_B]
  [ContinuousSMul ℝ E_B] [AddCommGroup E_G] [Module ℝ E_G] [TopologicalSpace E_G]
  [ContinuousSMul ℝ E_G] {B G L : Type*} [Group G] [TopologicalSpace G] [ChartedSpace E_G G]
  {P : B → Type*} [TopologicalSpace (TotalSpace G P)] [ChartedSpace (E_B × E_G) (TotalSpace G P)]
  [∀ b, MulAction Gᵐᵒᵖ (P b)] [AddCommGroup L] [Module ℝ L] [TopologicalSpace L]

/-- Fundamental vertical vector field operator `ξ ↦ ξ#_x ∈ T_x P` at `x : TotalSpace G P`. -/
noncomputable def fundamentalVectorField (lieEquiv : L ≃L[ℝ] E_G) (x : TotalSpace G P) :
    L →L[ℝ] FrechetTangentSpace (E_B × E_G) (TotalSpace G P) x :=
  (frechetMFDeriv E_G (E_B × E_G)
    (fun g : G ↦ (⟨x.proj, op g • x.2⟩ : TotalSpace G P)) 1).comp lieEquiv.toContinuousLinearMap

/-- Definitional unfolding of `fundamentalVectorField`. -/
theorem fundamentalVectorField_def (lieEquiv : L ≃L[ℝ] E_G) (x : TotalSpace G P) :
    fundamentalVectorField E_B E_G lieEquiv x = (frechetMFDeriv E_G (E_B × E_G)
      (fun g : G ↦ (⟨x.proj, op g • x.2⟩ : TotalSpace G P)) 1).comp
      lieEquiv.toContinuousLinearMap := by rfl

/-- Pointwise evaluation of `fundamentalVectorField`. -/
@[grind =] theorem fundamentalVectorField_apply (lieEquiv : L ≃L[ℝ] E_G) (x : TotalSpace G P)
    (ξ : L) : fundamentalVectorField E_B E_G lieEquiv x ξ = frechetMFDeriv E_G (E_B × E_G)
      (fun g : G ↦ (⟨x.proj, op g • x.2⟩ : TotalSpace G P)) 1 (lieEquiv ξ) := by rfl
end FundamentalAPI

section FundamentalProps
variable (E_B E_G : Type*)
  [AddCommGroup E_B] [Module ℝ E_B] [UniformSpace E_B] [IsFrechetSpace ℝ E_B]
  [AddCommGroup E_G] [Module ℝ E_G] [UniformSpace E_G] [IsFrechetSpace ℝ E_G]
  {B G L : Type*} [TopologicalSpace B] [ChartedSpace E_B B] [Group G] [TopologicalSpace G]
  [ChartedSpace E_G G] {P : B → Type*} [TopologicalSpace (TotalSpace G P)]
  [ChartedSpace (E_B × E_G) (TotalSpace G P)] [∀ b, TopologicalSpace (P b)]
  [FiberBundle G P] [∀ b, MulAction Gᵐᵒᵖ (P b)]
  [AddCommGroup L] [Module ℝ L] [TopologicalSpace L]

/-- Every fundamental vector field is vertical: `dπ_x (ξ#_x) = 0`. -/
@[simp, grind =]
theorem frechetMFDeriv_proj_fundamentalVectorField
    (lieEquiv : L ≃L[ℝ] E_G) (x : TotalSpace G P) (ξ : L)
    [hFPB : IsFrechetPrincipalBundle E_B E_G B G P] :
    frechetMFDeriv (E_B × E_G) E_B (π G P) x
      (fundamentalVectorField E_B E_G lieEquiv x ξ) = 0 := by
  have : IsFrechetSpace ℝ (E_B × E_G) := IsFrechetSpace.prod
  let _ := prodChartedSpaceDirect (E := E_B × E_G) (F := E_G) (TotalSpace G P) G
  have horb : IsSmooth E_G (E_B × E_G) (fun g : G ↦ (⟨x.proj, op g • x.2⟩ : TotalSpace G P)) :=
    hFPB.isSmooth_smul.comp ((IsSmooth.const (E := E_G) (F := E_B × E_G) x).prodMk IsSmooth.id)
  have hcomp := frechetMFDeriv_comp hFPB.isSmooth_proj horb (1 : G)
  have hx1 : (⟨x.proj, op (1 : G) • x.2⟩ : TotalSpace G P) = x := by simp
  rw [show (π G P ∘ fun g : G ↦ (⟨x.proj, op g • x.2⟩ : TotalSpace G P)) = fun _ ↦ x.proj from rfl,
    frechetMFDeriv_const, hx1] at hcomp
  simpa [fundamentalVectorField_apply] using DFunLike.congr_fun hcomp.symm (lieEquiv ξ)

/-- The fundamental vector field map `ξ ↦ ξ#_x` is injective at every `x : TotalSpace G P`. -/
theorem fundamentalVectorField_injective
    (lieEquiv : L ≃L[ℝ] E_G) (x : TotalSpace G P)
    [hFPB : IsFrechetPrincipalBundle E_B E_G B G P] :
    Function.Injective (fundamentalVectorField E_B E_G lieEquiv x) := by
  have : IsFrechetSpace ℝ (E_B × E_G) := IsFrechetSpace.prod
  let _ := prodChartedSpaceDirect (E := E_B) (F := E_G) B G
  let _ := prodChartedSpaceDirect (E := E_B × E_G) (F := E_G) (TotalSpace G P) G
  let e := trivializationAt G P x.proj; let g₀ := (e x).2
  have hxb : x.proj ∈ e.baseSet := mem_baseSet_trivializationAt G P x.proj
  have horb : IsSmooth E_G (E_B × E_G) (fun g : G ↦ (⟨x.proj, op g • x.2⟩ : TotalSpace G P)) :=
    hFPB.isSmooth_smul.comp ((IsSmooth.const (E := E_G) (F := E_B × E_G) x).prodMk IsSmooth.id)
  have hψ : IsSmoothOn (E_B × E_G) E_G (fun y : TotalSpace G P ↦ g₀⁻¹ * (e y).2) e.source :=
    ((IsFrechetLieGroup.isSmooth_mul_left (E := E_G) g₀⁻¹).isSmoothOn Set.univ).comp
      (((IsSmooth.snd (E := E_B) (F := E_G) (M := B) (N := G)).isSmoothOn Set.univ).comp
        (hFPB.isSmoothOn_trivialization e) (mapsTo_univ _ _)) (mapsTo_univ _ _)
  have hx1 : (⟨x.proj, op (1 : G) • x.2⟩ : TotalSpace G P) = x := by simp
  have hcomp := frechetMFDeriv_comp_of_isSmoothOn hψ (horb.isSmoothOn Set.univ) (x := (1 : G))
    trivial (by rw [hx1]; exact e.mem_source.2 hxb)
  have hid : ((fun y : TotalSpace G P ↦ g₀⁻¹ * (e y).2) ∘
      fun g : G ↦ (⟨x.proj, op g • x.2⟩ : TotalSpace G P)) = id := funext fun g ↦ by
    change g₀⁻¹ * (e ⟨x.proj, op g • x.2⟩).2 = g
    rw [e.snd_apply_smul hxb x.2 g, TotalSpace.eta, inv_mul_cancel_left]
  rw [hid, frechetMFDeriv_id, hx1] at hcomp
  intro ξ₁ ξ₂ hξ; apply lieEquiv.injective
  have h1 := DFunLike.congr_fun hcomp (lieEquiv ξ₁)
  have h2 := DFunLike.congr_fun hcomp (lieEquiv ξ₂)
  simp only [ContinuousLinearMap.id_apply, ContinuousLinearMap.comp_apply,
    ← fundamentalVectorField_apply] at h1 h2
  rw [h1, h2, hξ]
end FundamentalProps

end AdjointAndFundamental

section LocalCurvatureAndBianchi

section LocalFormDefs
variable {E L : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]

/-- Local exterior derivative `(dA)_y(u, v) = D_u(A(·)v)(y) - D_v(A(·)u)(y)`. -/
noncomputable def localExtDeriv1Form [AddCommGroup L] [Module ℝ L] [TopologicalSpace L]
    [ContinuousSMul ℝ L] (A : E → E →L[ℝ] L) (y u v : E) : L :=
  bastianiDeriv (fun z ↦ A z v) y u - bastianiDeriv (fun z ↦ A z u) y v

/-- Definitional unfolding of `localExtDeriv1Form`. -/
theorem localExtDeriv1Form_def [AddCommGroup L] [Module ℝ L] [TopologicalSpace L]
    [ContinuousSMul ℝ L] (A : E → E →L[ℝ] L) (y u v : E) :
    localExtDeriv1Form A y u v =
      bastianiDeriv (fun z ↦ A z v) y u - bastianiDeriv (fun z ↦ A z u) y v := by rfl

variable [LieRing L] [LieAlgebra ℝ L] [TopologicalSpace L] [ContinuousSMul ℝ L]

/-- Local curvature `2`-form `F_y(u, v) = (dA)_y(u, v) + ⁅A_y(u), A_y(v)⁆`. -/
noncomputable def localCurvature (A : E → E →L[ℝ] L) (y u v : E) : L :=
  localExtDeriv1Form A y u v + ⁅A y u, A y v⁆

/-- Definitional unfolding of `localCurvature`. -/
theorem localCurvature_def (A : E → E →L[ℝ] L) (y u v : E) :
    localCurvature A y u v = localExtDeriv1Form A y u v + ⁅A y u, A y v⁆ := by rfl

/-- Local curvature vanishes on repeated tangent vectors. -/
@[simp, grind =] theorem localCurvature_self (A : E → E →L[ℝ] L) (y u : E) :
    localCurvature A y u u = 0 := by simp [localCurvature, localExtDeriv1Form]

/-- Local curvature is skew-symmetric in its tangent vector arguments. -/
theorem localCurvature_skew (A : E → E →L[ℝ] L) (y u v : E) :
    localCurvature A y u v = -localCurvature A y v u := by
  rw [localCurvature, localCurvature, localExtDeriv1Form, localExtDeriv1Form, neg_add, neg_sub,
    ← lie_skew]
end LocalFormDefs

private theorem hasDirectionalDerivAt_lie {E L : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] [LieRing L] [LieAlgebra ℝ L] [UniformSpace L] [hL : IsFrechetLieAlgebra L]
    {f g : E → L} {df dg : E →L[ℝ] L} {x : E}
    (hf : HasDirectionalDerivAt f df x) (hg : HasDirectionalDerivAt g dg x) :
    HasDirectionalDerivAt (fun z ↦ ⁅f z, g z⁆)
      { toFun := fun u ↦ ⁅df u, g x⁆ + ⁅f x, dg u⁆
        map_add' := fun _ _ ↦ by simp only [map_add, add_lie, lie_add]; abel
        map_smul' := fun _ _ ↦ by simp only [map_smul, smul_lie, lie_smul, RingHom.id_apply,
          smul_add]
        cont := (hL.continuous_bracket.comp (df.continuous.prodMk continuous_const)).add
          (hL.continuous_bracket.comp (continuous_const.prodMk dg.continuous)) } x := by
  rw [BastianiDiff.hasDirectionalDerivAt_iff_tendsto] at hf hg ⊢; intro u
  have hg_cont : Tendsto (fun t : ℝ ↦ g (x + t • u)) (𝓝[≠] 0) (𝓝 (g x)) := by
    have h0 := (tendsto_id.mono_left nhdsWithin_le_nhds).smul (hg u)
    rw [zero_smul] at h0
    have hsub : Tendsto (fun t : ℝ ↦ g (x + t • u) - g x) (𝓝[≠] 0) (𝓝 0) :=
      h0.congr' (by filter_upwards [self_mem_nhdsWithin] with t ht; exact smul_inv_smul₀ ht _)
    simpa [zero_add] using (hsub.add (tendsto_const_nhds (x :=
      g x))).congr fun _ ↦ sub_add_cancel _ _
  refine (((hL.continuous_bracket.tendsto (df u, g x)).comp ((hf u).prodMk_nhds hg_cont)).add
    ((hL.continuous_bracket.tendsto (f x, dg u)).comp
      (tendsto_const_nhds.prodMk_nhds (hg u)))).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t _
  dsimp only [Function.comp_apply]
  rw [smul_lie, lie_smul, sub_lie, lie_sub, ← smul_add, sub_add_sub_cancel]

private theorem schwarz_fixed_dir {E F : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    [IsTopologicalAddGroup E] [ContinuousSMul ℝ E]
    [AddCommGroup F] [Module ℝ F] [UniformSpace F] [IsFrechetSpace ℝ F]
    {f : E → F} {U : Set E} (hU : IsOpen U) (hf : BastianiDiff.ContDiffOn 2 f U)
    {y : E} (hy : y ∈ U) (u v : E) :
    bastianiDeriv (fun z ↦ bastianiDeriv f z v) y u =
      bastianiDeriv (fun z ↦ bastianiDeriv f z u) y v := by
  have hdf1 : BastianiDiff.ContDiffOn 1 (fun p : E × E ↦ bastianiDeriv f p.1 p.2) (U ×ˢ Set.univ) :=
    BastianiDiff.contDiffOn_nat_iff.mpr (hf.contDiffOnNat_bastianiDeriv (m := 1) hU)
  have hdir (a : E) : HasDirectionalDerivAt (fun z ↦ bastianiDeriv f z a)
      ((bastianiDeriv (fun p : E × E ↦ bastianiDeriv f p.1 p.2) (y, a)).comp
        (ContinuousLinearMap.inl ℝ E E)) y := by
    have h0 := hdf1.hasDirectionalDerivAt_bastianiDeriv (x := (y, a)) ⟨hy, trivial⟩
    rw [BastianiDiff.hasDirectionalDerivAt_iff] at h0 ⊢; intro w; simpa [add_zero] using h0 (w, 0)
  rw [(hdir v).bastianiDeriv, (hdir u).bastianiDeriv]
  exact BastianiDiff.bastiani_schwarz_symmetry_contDiffOn hU hf hy v u

/-- **Differential Bianchi identity (local form)**: for any smooth Lie-algebra-valued `1`-form `A`
on open `U ⊆ E`, its curvature `F = dA + [A, A]` satisfies `dF + [A ∧ F] = 0`. -/
theorem bianchi_identity_local {E L : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    [IsTopologicalAddGroup E] [ContinuousSMul ℝ E]
    [LieRing L] [LieAlgebra ℝ L] [UniformSpace L] [IsFrechetLieAlgebra L]
    {A : E → E →L[ℝ] L} {U : Set E} (hU : IsOpen U)
    (hA : BastianiDiff.ContDiffOn ⊤ (fun p : E × E ↦ A p.1 p.2) (U ×ˢ Set.univ))
    {y : E} (hy : y ∈ U) (u v w : E) :
    bastianiDeriv (fun z ↦ localCurvature A z v w) y u +
      bastianiDeriv (fun z ↦ localCurvature A z w u) y v +
      bastianiDeriv (fun z ↦ localCurvature A z u v) y w +
      ⁅A y u, localCurvature A y v w⁆ +
      ⁅A y v, localCurvature A y w u⁆ +
      ⁅A y w, localCurvature A y u v⁆ = 0 := by
  have hA_fix (a : E) : BastianiDiff.ContDiffOn ⊤ (fun z : E ↦ A z a) U :=
    hA.comp ((BastianiDiff.ContDiff.id (F :=
      E)).contDiffOn.prodMk (BastianiDiff.ContDiffOn.const a))
      hU (hU.prod isOpen_univ) fun z hz ↦ ⟨hz, trivial⟩
  have hD_fix (a b : E) : HasDirectionalDerivAt
      (fun z ↦ bastianiDeriv (fun z' ↦ A z' a) z b)
      (bastianiDeriv (fun z ↦ bastianiDeriv (fun z' ↦ A z' a) z b) y) y :=
    (((hA_fix a).contDiffOn_top_bastianiDeriv hU).comp
      ((BastianiDiff.ContDiff.id (F := E)).contDiffOn.prodMk (BastianiDiff.ContDiffOn.const b))
      hU (hU.prod isOpen_univ) fun z hz ↦ ⟨hz, trivial⟩).of_le le_top
      |>.hasDirectionalDerivAt_bastianiDeriv hy
  have hcurv (a b c : E) :
      bastianiDeriv (fun z ↦ localCurvature A z b c) y a =
        bastianiDeriv (fun z ↦ bastianiDeriv (fun z' ↦ A z' c) z b) y a -
        bastianiDeriv (fun z ↦ bastianiDeriv (fun z' ↦ A z' b) z c) y a +
        (⁅bastianiDeriv (fun z ↦ A z b) y a, A y c⁆ +
          ⁅A y b, bastianiDeriv (fun z ↦ A z c) y a⁆) :=
    DFunLike.congr_fun (((hD_fix c b).sub (hD_fix b c)).add (hasDirectionalDerivAt_lie
      ((hA_fix b).of_le le_top |>.hasDirectionalDerivAt_bastianiDeriv hy)
      ((hA_fix c).of_le le_top |>.hasDirectionalDerivAt_bastianiDeriv hy))).bastianiDeriv a
  rw [hcurv u v w, hcurv v w u, hcurv w u v]
  simp only [localCurvature, localExtDeriv1Form, lie_add, lie_sub]
  rw [schwarz_fixed_dir hU ((hA_fix w).of_le le_top) hy u v,
    schwarz_fixed_dir hU ((hA_fix u).of_le le_top) hy v w,
    schwarz_fixed_dir hU ((hA_fix v).of_le le_top) hy w u,
    ← lie_skew (A y w) (bastianiDeriv (fun z ↦ A z v) y u),
    ← lie_skew (A y u) (bastianiDeriv (fun z ↦ A z w) y v),
    ← lie_skew (A y v) (bastianiDeriv (fun z ↦ A z u) y w)]
  calc _ = ⁅A y u, ⁅A y v, A y w⁆⁆ + ⁅A y v, ⁅A y w, A y u⁆⁆ + ⁅A y w, ⁅A y u, A y v⁆⁆ := by abel
    _ = 0 := lie_jacobi (A y u) (A y v) (A y w)

end LocalCurvatureAndBianchi

section PrincipalConnections

section LocalConnFormAPI

variable {E_B E_G B G L : Type*}
  [AddCommGroup E_B] [Module ℝ E_B] [TopologicalSpace E_B] [ContinuousSMul ℝ E_B]
  [AddCommGroup E_G] [Module ℝ E_G] [TopologicalSpace E_G] [ContinuousSMul ℝ E_G]
  {P : B → Type*} [TopologicalSpace (TotalSpace G P)] [ChartedSpace (E_B × E_G) (TotalSpace G P)]
  [AddCommGroup L] [Module ℝ L] [TopologicalSpace L]

/-- Chart-pullback of a `1`-form `formAt` on `TotalSpace G P` to the chart target of `x₀`. -/
noncomputable def localConnectionForm
    (formAt : ∀ x : TotalSpace G P, FrechetTangentSpace (E_B × E_G) (TotalSpace G P) x →L[ℝ] L)
    (x₀ : TotalSpace G P) (y : E_B × E_G) : (E_B × E_G) →L[ℝ] L :=
  let c₀ := chartAt (E_B × E_G) x₀; let p := c₀.symm y
  (formAt p).comp (bastianiDeriv ((chartAt (E_B × E_G) p) ∘ c₀.symm) y)

/-- Definitional unfolding of `localConnectionForm`. -/
theorem localConnectionForm_def
    (formAt : ∀ x : TotalSpace G P, FrechetTangentSpace (E_B × E_G) (TotalSpace G P) x →L[ℝ] L)
    (x₀ : TotalSpace G P) (y : E_B × E_G) :
    localConnectionForm formAt x₀ y =
      let c₀ := chartAt (E_B × E_G) x₀; let p := c₀.symm y
      (formAt p).comp (bastianiDeriv ((chartAt (E_B × E_G) p) ∘ c₀.symm) y) := by rfl

/-- Pointwise evaluation of `localConnectionForm`. -/
@[simp, grind =]
theorem localConnectionForm_apply
    (formAt : ∀ x : TotalSpace G P, FrechetTangentSpace (E_B × E_G) (TotalSpace G P) x →L[ℝ] L)
    (x₀ : TotalSpace G P) (y v : E_B × E_G) :
    localConnectionForm formAt x₀ y v =
      formAt ((chartAt (E_B × E_G) x₀).symm y)
        (bastianiDeriv ((chartAt (E_B × E_G) ((chartAt (E_B × E_G) x₀).symm y)) ∘
          (chartAt (E_B × E_G) x₀).symm) y v) := by rfl

end LocalConnFormAPI

/-- At the basepoint chart coordinate `chartAt _ x x`, the local connection form equals
`formAt x`. -/
@[simp, grind =]
theorem localConnectionForm_self {E_B E_G B G L : Type*}
    [AddCommGroup E_B] [Module ℝ E_B] [UniformSpace E_B] [IsFrechetSpace ℝ E_B]
    [AddCommGroup E_G] [Module ℝ E_G] [UniformSpace E_G] [IsFrechetSpace ℝ E_G]
    {P : B → Type*} [TopologicalSpace (TotalSpace G P)] [ChartedSpace (E_B × E_G) (TotalSpace G P)]
    [AddCommGroup L] [Module ℝ L] [TopologicalSpace L]
    (formAt : ∀ x : TotalSpace G P, FrechetTangentSpace (E_B × E_G) (TotalSpace G P) x →L[ℝ] L)
    (x : TotalSpace G P) :
    localConnectionForm formAt x (chartAt (E_B × E_G) x x) = formAt x := by
  dsimp only [localConnectionForm]
  have hleft : (chartAt (E_B × E_G) x).symm (chartAt (E_B × E_G) x x) = x :=
    (chartAt (E_B × E_G) x).left_inv (mem_chart_source _ x)
  have hev : ((chartAt (E_B × E_G) x) ∘ (chartAt (E_B × E_G) x).symm) =ᶠ[
      𝓝 (chartAt (E_B × E_G) x x)] id :=
    Filter.eventuallyEq_of_mem ((chartAt (E_B × E_G) x).open_target.mem_nhds
      ((chartAt (E_B × E_G) x).map_source (mem_chart_source _ x)))
      fun _ hy ↦ (chartAt (E_B × E_G) x).right_inv hy
  have hd := ((HasDirectionalDerivAt.id
    (chartAt (E_B × E_G) x x)).congr_of_eventuallyEq hev).bastianiDeriv
  generalize (chartAt (E_B × E_G) x).symm (chartAt (E_B × E_G) x x) = p at hleft ⊢
  subst hleft; rw [hd, ContinuousLinearMap.comp_id]

/-- A **principal connection $1$-form** on a smooth Fréchet principal $G$-bundle `P → B`. -/
structure FrechetPrincipalConnection
    (E_B : Type*) [AddCommGroup E_B] [Module ℝ E_B] [UniformSpace E_B] [IsFrechetSpace ℝ E_B]
    (E_G : Type*) [AddCommGroup E_G] [Module ℝ E_G] [UniformSpace E_G] [IsFrechetSpace ℝ E_G]
    (B : Type*) [TopologicalSpace B] [ChartedSpace E_B B]
    (G : Type*) [Group G] [TopologicalSpace G] [ChartedSpace E_G G]
    (P : B → Type*) [TopologicalSpace (TotalSpace G P)] [ChartedSpace (E_B × E_G) (TotalSpace G P)]
    [∀ b, TopologicalSpace (P b)] [FiberBundle G P] [∀ b, MulAction Gᵐᵒᵖ (P b)]
    [IsFrechetPrincipalBundle E_B E_G B G P]
    (L : Type*) [LieRing L] [LieAlgebra ℝ L] [UniformSpace L] [IsFrechetLieAlgebra L]
    (lieEquiv : L ≃L[ℝ] E_G) where
  /-- Pointwise continuous linear connection `1`-form `θ_x : T_x P →L[ℝ] L`. -/
  formAt : ∀ x : TotalSpace G P, FrechetTangentSpace (E_B × E_G) (TotalSpace G P) x →L[ℝ] L
  /-- Local Bastiani $C^\infty$ regularity in preferred charts of `TotalSpace G P`. -/
  smooth_local : ∀ x₀ : TotalSpace G P,
    BastianiDiff.ContDiffOn ⊤
      (fun q : (E_B × E_G) × (E_B × E_G) ↦ localConnectionForm formAt x₀ q.1 q.2)
      ((chartAt (E_B × E_G) x₀).target ×ˢ Set.univ)
  /-- Vertical reproduction: `θ_x (ξ#_x) = ξ`. -/
  map_fundamental : ∀ (x : TotalSpace G P) (ξ : L),
    formAt x (fundamentalVectorField E_B E_G lieEquiv x ξ) = ξ
  /-- Right `G`-equivariance: `θ_{x·g}(d(R_g)_x v) = Ad(g⁻¹)(θ_x v)`. -/
  equivariant : ∀ (x : TotalSpace G P) (g : G)
    (v : FrechetTangentSpace (E_B × E_G) (TotalSpace G P) x),
    formAt ⟨x.proj, op g • x.2⟩
      (frechetMFDeriv (E_B × E_G) (E_B × E_G)
        (fun y : TotalSpace G P ↦ (⟨y.proj, op g • y.2⟩ : TotalSpace G P)) x v) =
      adjointRep (G := G) lieEquiv g⁻¹ (formAt x v)
  /-- Infinitesimal adjoint bracket coupling on the structure Lie algebra `L`. -/
  adjoint_bracket : IsAdjointLieBracket (G := G) lieEquiv

section VerticalSubspaceAPI
variable {E_B E_G B G L : Type*}
  [AddCommGroup E_B] [Module ℝ E_B] [TopologicalSpace E_B] [ContinuousSMul ℝ E_B]
  [AddCommGroup E_G] [Module ℝ E_G] [TopologicalSpace E_G] [ContinuousSMul ℝ E_G]
  [Group G] [TopologicalSpace G] [ChartedSpace E_G G]
  {P : B → Type*} [TopologicalSpace (TotalSpace G P)] [ChartedSpace (E_B × E_G) (TotalSpace G P)]
  [∀ b, MulAction Gᵐᵒᵖ (P b)] [AddCommGroup L] [Module ℝ L] [TopologicalSpace L]

/-- Vertical tangent subspace `V_x P = range(ξ ↦ ξ#_x)`. -/
noncomputable def verticalSubspace (lieEquiv : L ≃L[ℝ] E_G) (x : TotalSpace G P) :
    Submodule ℝ (FrechetTangentSpace (E_B × E_G) (TotalSpace G P) x) :=
  LinearMap.range (fundamentalVectorField E_B E_G lieEquiv x).toLinearMap

/-- Definitional unfolding of `verticalSubspace`. -/
theorem verticalSubspace_def (lieEquiv : L ≃L[ℝ] E_G) (x : TotalSpace G P) :
    verticalSubspace (E_B := E_B) (E_G := E_G) lieEquiv x =
      LinearMap.range (fundamentalVectorField E_B E_G lieEquiv x).toLinearMap := by rfl

/-- Membership criterion for `verticalSubspace`. -/
@[simp, grind =] theorem mem_verticalSubspace_iff (lieEquiv : L ≃L[ℝ] E_G) (x : TotalSpace G P)
    (v : FrechetTangentSpace (E_B × E_G) (TotalSpace G P) x) :
    v ∈ verticalSubspace (E_B := E_B) (E_G := E_G) lieEquiv x ↔
      ∃ ξ : L, fundamentalVectorField E_B E_G lieEquiv x ξ = v := by rfl
end VerticalSubspaceAPI

variable {E_B E_G B G L : Type*}
  [AddCommGroup E_B] [Module ℝ E_B] [UniformSpace E_B] [IsFrechetSpace ℝ E_B]
  [AddCommGroup E_G] [Module ℝ E_G] [UniformSpace E_G] [IsFrechetSpace ℝ E_G]
  [TopologicalSpace B] [ChartedSpace E_B B] [Group G] [TopologicalSpace G] [ChartedSpace E_G G]
  {P : B → Type*} [TopologicalSpace (TotalSpace G P)] [ChartedSpace (E_B × E_G) (TotalSpace G P)]
  [∀ b, TopologicalSpace (P b)] [FiberBundle G P] [∀ b, MulAction Gᵐᵒᵖ (P b)]
  {hFPB : IsFrechetPrincipalBundle E_B E_G B G P}
  [LieRing L] [LieAlgebra ℝ L] [UniformSpace L] [hL : IsFrechetLieAlgebra L]
  {lieEquiv : L ≃L[ℝ] E_G}

/-- Horizontal tangent subspace `H_x P = ker(θ_x)` of a principal connection `conn`. -/
def horizontalSubspace (conn : FrechetPrincipalConnection E_B E_G B G P L lieEquiv)
    (x : TotalSpace G P) : Submodule ℝ (FrechetTangentSpace (E_B × E_G) (TotalSpace G P) x) :=
  LinearMap.ker (conn.formAt x).toLinearMap

/-- Definitional unfolding of `horizontalSubspace`. -/
theorem horizontalSubspace_def (conn : FrechetPrincipalConnection E_B E_G B G P L lieEquiv)
    (x : TotalSpace G P) :
    horizontalSubspace conn x = LinearMap.ker (conn.formAt x).toLinearMap := by rfl

/-- Membership criterion for `horizontalSubspace`. -/
@[simp, grind =] theorem mem_horizontalSubspace_iff
    (conn : FrechetPrincipalConnection E_B E_G B G P L lieEquiv)
    (x : TotalSpace G P) (v : FrechetTangentSpace (E_B × E_G) (TotalSpace G P) x) :
    v ∈ horizontalSubspace conn x ↔ conn.formAt x v = 0 := by rfl

/-- Horizontal projection `H_x : T_x P →L[ℝ] T_x P`, sending `v ↦ v - (θ_x v)#_x`. -/
noncomputable def horizontalProj (conn : FrechetPrincipalConnection E_B E_G B G P L lieEquiv)
    (x : TotalSpace G P) :
    FrechetTangentSpace (E_B × E_G) (TotalSpace G P) x →L[ℝ]
      FrechetTangentSpace (E_B × E_G) (TotalSpace G P) x :=
  ContinuousLinearMap.id ℝ (E_B × E_G) -
    (fundamentalVectorField E_B E_G lieEquiv x).comp (conn.formAt x)

/-- Definitional unfolding of `horizontalProj`. -/
theorem horizontalProj_def (conn : FrechetPrincipalConnection E_B E_G B G P L lieEquiv)
    (x : TotalSpace G P) :
    horizontalProj conn x = ContinuousLinearMap.id ℝ (E_B × E_G) -
      (fundamentalVectorField E_B E_G lieEquiv x).comp (conn.formAt x) := by rfl

/-- Pointwise formula for the horizontal projection: `H_x(v) = v - (θ_x v)#_x`. -/
@[grind =] theorem horizontalProj_apply (conn : FrechetPrincipalConnection E_B E_G B G P L lieEquiv)
    (x : TotalSpace G P) (v : FrechetTangentSpace (E_B × E_G) (TotalSpace G P) x) :
    horizontalProj conn x v =
      v - fundamentalVectorField E_B E_G lieEquiv x (conn.formAt x v) := by rfl

/-- The horizontal projection annihilates every fundamental vertical vector field. -/
@[simp, grind =] theorem horizontalProj_fundamental
    (conn : FrechetPrincipalConnection E_B E_G B G P L lieEquiv) (x : TotalSpace G P) (ξ : L) :
    horizontalProj conn x (fundamentalVectorField E_B E_G lieEquiv x ξ) = 0 := by
  rw [horizontalProj_apply, conn.map_fundamental, sub_self]

/-- The image of `horizontalProj conn x` lies in `horizontalSubspace conn x`. -/
theorem horizontalProj_mem_horizontalSubspace
    (conn : FrechetPrincipalConnection E_B E_G B G P L lieEquiv) (x : TotalSpace G P)
    (v : FrechetTangentSpace (E_B × E_G) (TotalSpace G P) x) :
    horizontalProj conn x v ∈ horizontalSubspace conn x := by
  rw [mem_horizontalSubspace_iff, horizontalProj_apply, map_sub, conn.map_fundamental, sub_self]

/-- Idempotence of the horizontal projection: `H_x (H_x v) = H_x v`. -/
@[simp, grind =] theorem horizontalProj_idempotent
    (conn : FrechetPrincipalConnection E_B E_G B G P L lieEquiv) (x : TotalSpace G P)
    (v : FrechetTangentSpace (E_B × E_G) (TotalSpace G P) x) :
    horizontalProj conn x (horizontalProj conn x v) = horizontalProj conn x v := by
  rw [horizontalProj_apply, (mem_horizontalSubspace_iff conn x _).mp
    (horizontalProj_mem_horizontalSubspace conn x v), map_zero, sub_zero]

/-- **Direct-sum splitting** `T_x P = V_x P ⊕ H_x P` induced by any principal connection. -/
theorem isCompl_vertical_horizontal (conn : FrechetPrincipalConnection E_B E_G B G P L lieEquiv)
    (x : TotalSpace G P) :
    IsCompl (verticalSubspace (E_B := E_B) (E_G :=
      E_G) lieEquiv x) (horizontalSubspace conn x) := by
  refine ⟨Submodule.disjoint_def.mpr ?_, codisjoint_iff.mpr (eq_top_iff.mpr fun v _ ↦ ?_)⟩
  · rintro v ⟨ξ, rfl⟩ hv
    have hm : conn.formAt x (fundamentalVectorField E_B E_G lieEquiv x ξ) = 0 :=
      (mem_horizontalSubspace_iff conn x _).mp hv
    rw [conn.map_fundamental x ξ] at hm; simp [hm]
  · rw [← add_sub_cancel (fundamentalVectorField E_B E_G lieEquiv x (conn.formAt x v)) v]
    exact Submodule.add_mem_sup ⟨conn.formAt x v, rfl⟩
      (by simp [mem_horizontalSubspace_iff, conn.map_fundamental])

/-- **Curvature $2$-form** `Ω_x(u, v) = (Dθ)_x(u, v) = (dθ)_x(H_x u, H_x v)` defined as the
covariant exterior derivative of the principal connection `1`-form `conn`. -/
noncomputable def curvatureForm (conn : FrechetPrincipalConnection E_B E_G B G P L lieEquiv)
    (x : TotalSpace G P) (u v : FrechetTangentSpace (E_B × E_G) (TotalSpace G P) x) : L :=
  localExtDeriv1Form (localConnectionForm conn.formAt x) (chartAt (E_B × E_G) x x)
    (horizontalProj conn x u) (horizontalProj conn x v)

/-- Definitional unfolding of `curvatureForm`. -/
theorem curvatureForm_def (conn : FrechetPrincipalConnection E_B E_G B G P L lieEquiv)
    (x : TotalSpace G P) (u v : FrechetTangentSpace (E_B × E_G) (TotalSpace G P) x) :
    curvatureForm conn x u v =
      localExtDeriv1Form (localConnectionForm conn.formAt x) (chartAt (E_B × E_G) x x)
        (horizontalProj conn x u) (horizontalProj conn x v) := by rfl

section DerivHelpers
variable {E₁ E₂ E F : Type*} [AddCommGroup E₁] [Module ℝ E₁] [TopologicalSpace E₁]
  [AddCommGroup E₂] [Module ℝ E₂] [TopologicalSpace E₂]
  [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
  [AddCommGroup F] [Module ℝ F] [TopologicalSpace F] [ContinuousSMul ℝ F]

private theorem hasDirectionalDerivAt_prod_left {f : E₁ × E₂ → F} {df : (E₁ × E₂) →L[ℝ] F}
    {x₁ : E₁} {x₂ : E₂} (hf : HasDirectionalDerivAt f df (x₁, x₂)) :
    HasDirectionalDerivAt (fun y ↦ f (y, x₂)) (df.comp (ContinuousLinearMap.inl ℝ E₁ E₂)) x₁ := by
  rw [BastianiDiff.hasDirectionalDerivAt_iff] at hf ⊢; intro u
  simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inl_apply, Prod.smul_mk,
    Prod.mk_add_mk, smul_zero, add_zero] using hf (u, 0)

private theorem hasDirectionalDerivAt_prod_right {f : E₁ × E₂ → F} {df : (E₁ × E₂) →L[ℝ] F}
    {x₁ : E₁} {x₂ : E₂} (hf : HasDirectionalDerivAt f df (x₁, x₂)) :
    HasDirectionalDerivAt (fun z ↦ f (x₁, z)) (df.comp (ContinuousLinearMap.inr ℝ E₁ E₂)) x₂ := by
  rw [BastianiDiff.hasDirectionalDerivAt_iff] at hf ⊢; intro u
  simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply, Prod.smul_mk,
    Prod.mk_add_mk, smul_zero, add_zero] using hf (0, u)

private theorem localExtDeriv1Form_zero_left [IsTopologicalAddGroup F] [T2Space F]
    (A : E → E →L[ℝ] F) (y v : E) : localExtDeriv1Form A y 0 v = 0 := by
  have h0 : (fun z ↦ A z 0) = fun _ ↦ (0 : F) := funext fun _ ↦ map_zero _
  rw [localExtDeriv1Form_def, map_zero, h0, (HasDirectionalDerivAt.const (0 : F) y).bastianiDeriv,
    zero_apply, sub_zero]

private theorem localExtDeriv1Form_zero_right [IsTopologicalAddGroup F] [T2Space F]
    (A : E → E →L[ℝ] F) (y u : E) : localExtDeriv1Form A y u 0 = 0 := by
  rw [localExtDeriv1Form_def, ← neg_sub, ← localExtDeriv1Form_def, localExtDeriv1Form_zero_left,
    neg_zero]

private theorem localExtDeriv1Form_sub_left [IsTopologicalAddGroup E] [ContinuousSMul ℝ E]
    {F' : Type*} [AddCommGroup F'] [Module ℝ F'] [UniformSpace F'] [IsFrechetSpace ℝ F']
    {A : E → E →L[ℝ] F'} {U : Set E} (hU : IsOpen U)
    (hA : BastianiDiff.ContDiffOn ⊤ (fun q : E × E ↦ A q.1 q.2) (U ×ˢ Set.univ))
    {y : E} (hy : y ∈ U) (u₁ u₂ v : E) :
    localExtDeriv1Form A y (u₁ - u₂) v =
      localExtDeriv1Form A y u₁ v - localExtDeriv1Form A y u₂ v := by
  have hfix (a : E) : HasDirectionalDerivAt (fun z ↦ A z a) (bastianiDeriv (fun z ↦ A z a) y) y :=
    ((hA.comp ((BastianiDiff.ContDiff.id (F := E)).contDiffOn.prodMk
      (BastianiDiff.ContDiffOn.const a)) hU (hU.prod isOpen_univ)
      fun z hz ↦ ⟨hz, trivial⟩).of_le le_top).hasDirectionalDerivAt_bastianiDeriv hy
  rw [localExtDeriv1Form_def, localExtDeriv1Form_def, localExtDeriv1Form_def, map_sub,
    show (fun z ↦ A z (u₁ - u₂)) = fun z ↦ A z u₁ - A z u₂ from funext fun _ ↦ map_sub _ _ _,
    ((hfix u₁).sub (hfix u₂)).bastianiDeriv, sub_apply]; abel

private theorem localExtDeriv1Form_sub_right [IsTopologicalAddGroup E] [ContinuousSMul ℝ E]
    {F' : Type*} [AddCommGroup F'] [Module ℝ F'] [UniformSpace F'] [IsFrechetSpace ℝ F']
    {A : E → E →L[ℝ] F'} {U : Set E} (hU : IsOpen U)
    (hA : BastianiDiff.ContDiffOn ⊤ (fun q : E × E ↦ A q.1 q.2) (U ×ˢ Set.univ))
    {y : E} (hy : y ∈ U) (u v₁ v₂ : E) :
    localExtDeriv1Form A y u (v₁ - v₂) =
      localExtDeriv1Form A y u v₁ - localExtDeriv1Form A y u v₂ := by
  have hskew (a b : E) : localExtDeriv1Form A y a b = -localExtDeriv1Form A y b a := by
    rw [localExtDeriv1Form_def, localExtDeriv1Form_def, neg_sub]
  rw [hskew u (v₁ - v₂), localExtDeriv1Form_sub_left hU hA hy v₁ v₂ u, neg_sub, hskew u v₁,
    hskew u v₂]; abel
end DerivHelpers

/-- Curvature vanishes on repeated arguments. -/
@[simp, grind =] theorem curvatureForm_self
    (conn : FrechetPrincipalConnection E_B E_G B G P L lieEquiv)
    (x : TotalSpace G P) (u : FrechetTangentSpace (E_B × E_G) (TotalSpace G P) x) :
    curvatureForm conn x u u = 0 := sub_self _

/-- Skew-symmetry of the curvature `2`-form. -/
theorem curvatureForm_skew (conn : FrechetPrincipalConnection E_B E_G B G P L lieEquiv)
    (x : TotalSpace G P) (u v : FrechetTangentSpace (E_B × E_G) (TotalSpace G P) x) :
    curvatureForm conn x u v = -curvatureForm conn x v u := (neg_sub _ _).symm

/-- **Left horizontality**: curvature vanishes whenever its first argument is a fundamental
vertical vector field. -/
@[simp, grind =] theorem curvatureForm_fundamental_left
    (conn : FrechetPrincipalConnection E_B E_G B G P L lieEquiv)
    (x : TotalSpace G P) (ξ : L) (v : FrechetTangentSpace (E_B × E_G) (TotalSpace G P) x) :
    curvatureForm conn x (fundamentalVectorField E_B E_G lieEquiv x ξ) v = 0 := by
  rw [curvatureForm_def, horizontalProj_fundamental, localExtDeriv1Form_zero_left]

/-- **Right horizontality**: curvature vanishes whenever its second argument is a fundamental
vertical vector field. -/
@[simp, grind =] theorem curvatureForm_fundamental_right
    (conn : FrechetPrincipalConnection E_B E_G B G P L lieEquiv)
    (x : TotalSpace G P) (u : FrechetTangentSpace (E_B × E_G) (TotalSpace G P) x) (η : L) :
    curvatureForm conn x u (fundamentalVectorField E_B E_G lieEquiv x η) = 0 := by
  rw [curvatureForm_def, horizontalProj_fundamental, localExtDeriv1Form_zero_right]

private theorem frechetMFDeriv_inv_one [IsFrechetLieGroup E_G G] :
    frechetMFDeriv E_G E_G (fun g : G ↦ g⁻¹) 1 = -ContinuousLinearMap.id ℝ E_G := by
  have : IsFrechetSpace ℝ (E_G × E_G) := IsFrechetSpace.prod
  let _ := prodChartedSpaceDirect (E := E_G) (F := E_G) G G
  let cG := chartAt E_G (1 : G); let z₀ := cG 1
  have hm : IsSmooth (E_G × E_G) E_G (fun p : G × G ↦ p.1 * p.2) := IsFrechetLieGroup.isSmooth_mul
  have hmem : cG.target ∈ 𝓝 z₀ := cG.open_target.mem_nhds (cG.map_source (mem_chart_source E_G 1))
  have hm1 := frechetMFDeriv_comp hm (IsSmooth.id.prodMk (IsSmooth.const (1 : G))) (1 : G)
  have hm2 := frechetMFDeriv_comp hm ((IsSmooth.const (1 : G)).prodMk IsSmooth.id) (1 : G)
  dsimp only [id_eq] at hm1 hm2
  rw [show ((fun p : G × G ↦ p.1 * p.2) ∘ fun g : G ↦ (g, (1 : G))) = id from funext mul_one,
    frechetMFDeriv_id, show frechetMFDeriv E_G (E_G × E_G) (fun g : G ↦ (g, (1 : G))) 1 =
      ContinuousLinearMap.inl ℝ E_G E_G by
      rw [frechetMFDeriv_def]
      exact (((HasDirectionalDerivAt.id z₀).prodMk (HasDirectionalDerivAt.const z₀ z₀))
        |>.congr_of_eventuallyEq (Filter.eventuallyEq_of_mem hmem fun z hz ↦ by
          change (chartAt (E_G × E_G) ((1 : G), (1 : G))) (cG.symm z, 1) = (z, z₀)
          rw [prodChartedSpaceDirect_chartAt]; exact Prod.ext (cG.right_inv hz) rfl))
        |>.bastianiDeriv] at hm1
  rw [show ((fun p : G × G ↦ p.1 * p.2) ∘ fun g : G ↦ ((1 : G), g)) = id from funext one_mul,
    frechetMFDeriv_id, show frechetMFDeriv E_G (E_G × E_G) (fun g : G ↦ ((1 : G), g)) 1 =
      ContinuousLinearMap.inr ℝ E_G E_G by
      rw [frechetMFDeriv_def]
      exact (((HasDirectionalDerivAt.const z₀ z₀).prodMk (HasDirectionalDerivAt.id z₀))
        |>.congr_of_eventuallyEq (Filter.eventuallyEq_of_mem hmem fun z hz ↦ by
          change (chartAt (E_G × E_G) ((1 : G), (1 : G))) (1, cG.symm z) = (z₀, z)
          rw [prodChartedSpaceDirect_chartAt]; exact Prod.ext rfl (cG.right_inv hz)))
        |>.bastianiDeriv] at hm2
  have hinv_s : IsSmooth E_G E_G (fun g : G ↦ g⁻¹) := IsFrechetLieGroup.isSmooth_inv
  have hφ := frechetMFDeriv_comp hm (IsSmooth.id.prodMk hinv_s) (1 : G); dsimp only [id_eq] at hφ
  have h11 : ((1 : G), (1 : G)⁻¹) = ((1 : G), (1 : G)) := by simp
  rw [show ((fun p : G × G ↦ p.1 * p.2) ∘ fun g : G ↦ (g, g⁻¹)) = fun _ ↦ (1 : G) from
    funext mul_inv_cancel, frechetMFDeriv_const, h11] at hφ
  obtain ⟨_, U, _, h1U, _, hUcd⟩ := isSmooth_iff.mp hinv_s (1 : G)
  have hd_inv : HasDirectionalDerivAt (cG ∘ (fun g : G ↦ g⁻¹) ∘ cG.symm)
      (frechetMFDeriv E_G E_G (fun g : G ↦ g⁻¹) 1) z₀ := by
    have h1i : (1 : G)⁻¹ = 1 := inv_one
    simpa only [frechetMFDeriv_def, h1i] using
      (hUcd.of_le le_top).hasDirectionalDerivAt_bastianiDeriv (mem_image_of_mem cG h1U)
  have hφd : frechetMFDeriv E_G (E_G × E_G) (fun g : G ↦ (g, g⁻¹)) 1 =
      (ContinuousLinearMap.id ℝ E_G).prod (frechetMFDeriv E_G E_G (fun g : G ↦ g⁻¹) 1) := by
    rw [frechetMFDeriv_def]
    exact (((HasDirectionalDerivAt.id z₀).prodMk hd_inv).congr_of_eventuallyEq
      (Filter.eventuallyEq_of_mem hmem fun z hz ↦ by
        change (chartAt (E_G × E_G) ((1 : G), (1 : G)⁻¹)) (cG.symm z, (cG.symm z)⁻¹) = _
        rw [h11, prodChartedSpaceDirect_chartAt]
        exact Prod.ext (cG.right_inv hz) rfl)).bastianiDeriv
  ext w; have hw := DFunLike.congr_fun hφ.symm w
  rw [ContinuousLinearMap.comp_apply, hφd, ContinuousLinearMap.prod_apply,
    ContinuousLinearMap.id_apply, zero_apply,
    show (w, frechetMFDeriv E_G E_G (fun g : G ↦ g⁻¹) 1 w) =
      ContinuousLinearMap.inl ℝ E_G E_G w + ContinuousLinearMap.inr ℝ E_G E_G
        (frechetMFDeriv E_G E_G (fun g : G ↦ g⁻¹) 1 w) by ext <;> simp, map_add,
    ← ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.comp_apply, ← hm1, ← hm2] at hw
  simpa using eq_neg_of_add_eq_zero_right hw

private theorem hasDirectionalDerivAt_adjointRep_inv [IsFrechetLieGroup E_G G]
    (hadj : IsAdjointLieBracket (G := G) lieEquiv) (η : L) :
    HasDirectionalDerivAt
      (fun z : E_G ↦ adjointRep (G := G) lieEquiv ((chartAt E_G (1 : G)).symm z)⁻¹ η)
      { toFun := fun w : E_G ↦ -⁅lieEquiv.symm w, η⁆
        map_add' := fun _ _ ↦ by simp only [map_add, add_lie, neg_add]
        map_smul' := fun _ _ ↦ by simp only [map_smul, smul_lie, smul_neg, RingHom.id_apply]
        cont := (hL.continuous_bracket.comp
          (lieEquiv.symm.continuous.prodMk continuous_const)).neg }
      (chartAt E_G (1 : G) 1) := by
  have : IsFrechetSpace ℝ (E_G × E_G) := IsFrechetSpace.prod
  let _ := prodChartedSpaceDirect (E := E_G) (F := E_G) G G
  let cG := chartAt E_G (1 : G); let z₀ := cG 1
  have hconj_s : IsSmooth (E_G × E_G) E_G (fun p : G × G ↦ p.1 * p.2 * p.1⁻¹) :=
    IsFrechetLieGroup.isSmooth_mul.comp
      (IsFrechetLieGroup.isSmooth_mul.prodMk (IsFrechetLieGroup.isSmooth_inv.comp IsSmooth.fst))
  obtain ⟨_, U, hU_open, h1U, hU_sub, hU_cd⟩ := isSmooth_iff.mp hconj_s ((1 : G), (1 : G))
  have h1c : (1 : G) * 1 * 1⁻¹ = 1 := by simp
  obtain ⟨V₁, V₂, hV₁, hV₂, hz₁, hz₂, hVsub⟩ := isOpen_prod_iff.mp
    (((chartAt (E_G × E_G) ((1 : G), (1 : G))).isOpen_image_iff_of_subset_source
      (hU_sub.trans inter_subset_left)).mpr hU_open) z₀ z₀
    ⟨((1 : G), (1 : G)), h1U, by rw [prodChartedSpaceDirect_chartAt]; rfl⟩
  let Ψ : E_G × E_G → E_G :=
    cG ∘ (fun p : G × G ↦ p.1 * p.2 * p.1⁻¹) ∘ (chartAt (E_G × E_G) ((1 : G), (1 : G))).symm
  have hΨ_cd : BastianiDiff.ContDiffOn ⊤ Ψ (V₁ ×ˢ V₂) := by
    simpa only [Ψ, h1c] using hU_cd.mono hVsub
  have hAd_eq : ∀ z ∈ V₁, adjointRep (G := G) lieEquiv (cG.symm z) η =
      lieEquiv.symm (bastianiDeriv Ψ (z, z₀) (0, lieEquiv η)) := fun z hz ↦ by
    have hd_slice := hasDirectionalDerivAt_prod_right
      ((hΨ_cd.of_le le_top).hasDirectionalDerivAt_bastianiDeriv (x := (z, z₀)) ⟨hz, hz₂⟩)
    rw [adjointRep_apply, adjointAction_apply, frechetMFDeriv_def,
      ← show (fun w : E_G ↦ Ψ (z, w)) = (chartAt E_G (cG.symm z * 1 * (cG.symm z)⁻¹) ∘
        (fun h : G ↦ cG.symm z * h * (cG.symm z)⁻¹) ∘ cG.symm) from funext fun _ ↦ by
        have h1z : cG.symm z * 1 * (cG.symm z)⁻¹ = 1 := by simp
        simp only [Ψ, cG, Function.comp_apply, prodChartedSpaceDirect_chartAt,
          OpenPartialHomeomorph.prod_symm, OpenPartialHomeomorph.prod_apply, h1z],
      hd_slice.bastianiDeriv]; rfl
  let g : E_G → L := fun z ↦ adjointRep (G := G) lieEquiv (cG.symm z) η
  have hg_cd : BastianiDiff.ContDiffOn 1 g V₁ :=
    (((hΨ_cd.contDiffOn_top_bastianiDeriv (hV₁.prod hV₂)).comp
      (((BastianiDiff.ContDiff.id (F := E_G)).contDiffOn.prodMk
        (BastianiDiff.ContDiffOn.const z₀)).prodMk
        (BastianiDiff.ContDiffOn.const ((0 : E_G), lieEquiv η)))
      hV₁ ((hV₁.prod hV₂).prod isOpen_univ) fun z hz ↦ ⟨⟨hz, hz₂⟩, trivial⟩).clm_comp
        lieEquiv.symm.toContinuousLinearMap |>.congr hV₁ hAd_eq).of_le le_top
  have hinv_s : IsSmooth E_G E_G (fun g : G ↦ g⁻¹) := IsFrechetLieGroup.isSmooth_inv
  obtain ⟨_, Ui, _, h1Ui, _, hUicd⟩ := isSmooth_iff.mp hinv_s (1 : G)
  let invLoc : E_G → E_G := cG ∘ (fun g : G ↦ g⁻¹) ∘ cG.symm
  have hd_inv : HasDirectionalDerivAt invLoc (-ContinuousLinearMap.id ℝ E_G) z₀ := by
    have h1i : (1 : G)⁻¹ = 1 := inv_one
    have heq := frechetMFDeriv_inv_one (E_G := E_G) (G := G); rw [frechetMFDeriv_def, h1i] at heq
    simpa only [invLoc, cG, z₀, h1i, heq] using
      (hUicd.of_le le_top).hasDirectionalDerivAt_bastianiDeriv (mem_image_of_mem cG h1Ui)
  have hinv_z₀ : invLoc z₀ = z₀ := by
    change cG (cG.symm (cG 1))⁻¹ = cG 1; rw [cG.left_inv (mem_chart_source E_G 1), inv_one]
  have hcomp := hd_inv.comp (by rw [hinv_z₀]; exact hV₁.mem_nhds hz₁)
    (fun z hz ↦ hg_cd.hasDirectionalDerivAt_bastianiDeriv hz)
    (BastianiDiff.contDiffOnNat_zero.mp (hg_cd.contDiffOnNat_bastianiDeriv (m := 0) hV₁))
  rw [hinv_z₀, show (bastianiDeriv g z₀).comp (-ContinuousLinearMap.id ℝ E_G) =
      { toFun := fun w : E_G ↦ -⁅lieEquiv.symm w, η⁆
        map_add' := fun _ _ ↦ by simp only [map_add, add_lie, neg_add]
        map_smul' := fun _ _ ↦ by simp only [map_smul, smul_lie, smul_neg, RingHom.id_apply]
        cont := (hL.continuous_bracket.comp
          (lieEquiv.symm.continuous.prodMk continuous_const)).neg } by
    rw [(hadj η).bastianiDeriv]; ext w; simp] at hcomp
  refine hcomp.congr_of_eventuallyEq (Filter.eventuallyEq_of_mem
    ((hinv_s.continuous.continuousAt.comp
      (cG.symm.continuousAt (cG.map_source (mem_chart_source E_G 1)))).preimage_mem_nhds
      (cG.open_source.mem_nhds (by
        change (cG.symm (cG 1))⁻¹ ∈ cG.source
        rw [cG.left_inv (mem_chart_source E_G 1), inv_one]; exact mem_chart_source E_G 1)))
    fun z hz ↦ by
      change adjointRep (G := G) lieEquiv (cG.symm z)⁻¹ η =
        adjointRep (G := G) lieEquiv (cG.symm (cG (cG.symm z)⁻¹)) η
      rw [cG.left_inv (show (cG.symm z)⁻¹ ∈ cG.source from hz)])

private theorem hasDirectionalDerivAt_eval_smooth_oneForm {E E' F : Type*}
    [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] [IsTopologicalAddGroup E]
    [ContinuousSMul ℝ E] [AddCommGroup E'] [Module ℝ E'] [TopologicalSpace E']
    [AddCommGroup F] [Module ℝ F] [UniformSpace F] [IsFrechetSpace ℝ F]
    {A : E → E →L[ℝ] F} {U : Set E} (hU : IsOpen U)
    (hA : BastianiDiff.ContDiffOn ⊤ (fun q : E × E ↦ A q.1 q.2) (U ×ˢ Set.univ))
    {γ₁ γ₂ : E' → E} {dγ₁ dγ₂ : E' →L[ℝ] E} {p₀ : E'}
    (hγ₁ : HasDirectionalDerivAt γ₁ dγ₁ p₀) (hγ₂ : HasDirectionalDerivAt γ₂ dγ₂ p₀)
    (hmem : γ₁ p₀ ∈ U) :
    HasDirectionalDerivAt (fun p ↦ A (γ₁ p) (γ₂ p))
      ((bastianiDeriv (fun y ↦ A y (γ₂ p₀)) (γ₁ p₀)).comp dγ₁ + (A (γ₁ p₀)).comp dγ₂) p₀ := by
  let ΦA : E × E → F := fun q ↦ A q.1 q.2
  have hΦ1 : BastianiDiff.ContDiffOn 1 ΦA (U ×ˢ Set.univ) := hA.of_le le_top
  have hcomp := (hγ₁.prodMk hγ₂).comp ((hU.prod isOpen_univ).mem_nhds ⟨hmem, trivial⟩)
    (fun q hq ↦ hΦ1.hasDirectionalDerivAt_bastianiDeriv hq)
    (BastianiDiff.contDiffOnNat_zero.mp
      (hΦ1.contDiffOnNat_bastianiDeriv (m := 0) (hU.prod isOpen_univ)))
  have hdΦ := hΦ1.hasDirectionalDerivAt_bastianiDeriv (x := (γ₁ p₀, γ₂ p₀)) ⟨hmem, trivial⟩
  have hpart1 := (hasDirectionalDerivAt_prod_left hdΦ).bastianiDeriv
  have hpart2 :=
    (HasDirectionalDerivAt.clm (A (γ₁ p₀)) (γ₂ p₀)).unique (hasDirectionalDerivAt_prod_right hdΦ)
  rwa [show (bastianiDeriv ΦA (γ₁ p₀, γ₂ p₀)).comp (dγ₁.prod dγ₂) =
      (bastianiDeriv (fun y ↦ A y (γ₂ p₀)) (γ₁ p₀)).comp dγ₁ + (A (γ₁ p₀)).comp dγ₂ by
    ext w
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
      show (dγ₁ w, dγ₂ w) = ContinuousLinearMap.inl ℝ E E (dγ₁ w) +
        ContinuousLinearMap.inr ℝ E E (dγ₂ w) by ext <;> simp, map_add, add_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, hpart1, hpart2]; rfl] at hcomp

private theorem localExtDeriv1Form_fundamental_left
    (conn : FrechetPrincipalConnection E_B E_G B G P L lieEquiv)
    (x : TotalSpace G P) (ξ : L) (v : FrechetTangentSpace (E_B × E_G) (TotalSpace G P) x) :
    localExtDeriv1Form (localConnectionForm conn.formAt x) (chartAt (E_B × E_G) x x)
      (fundamentalVectorField E_B E_G lieEquiv x ξ) v = -⁅ξ, conn.formAt x v⁆ := by
  have : IsFrechetSpace ℝ (E_B × E_G) := IsFrechetSpace.prod
  have : IsSmoothFrechetManifold (E_B × E_G) (TotalSpace G P) :=
    hFPB.isSmoothFrechetManifold_totalSpace
  let _ := prodChartedSpaceDirect (E := E_B × E_G) (F := E_G) (TotalSpace G P) G
  let c₀ := chartAt (E_B × E_G) x; let y₀ := c₀ x; let cG := chartAt E_G (1 : G); let z₀ := cG 1
  let wG := lieEquiv ξ; let A := localConnectionForm conn.formAt x
  let μ : TotalSpace G P × G → TotalSpace G P := fun p ↦ ⟨p.1.proj, op p.2 • p.1.2⟩
  have hμx1 : μ (x, 1) = x := by simp [μ]
  obtain ⟨_, U, hU_open, hx1U, hU_sub, hU_cd⟩ := isSmooth_iff.mp hFPB.isSmooth_smul (x, (1 : G))
  obtain ⟨W₁, W₂, hW₁, hW₂, hy₀W₁, hz₀W₂, hWsub⟩ := isOpen_prod_iff.mp
    (((chartAt ((E_B × E_G) × E_G) (x, (1 : G))).isOpen_image_iff_of_subset_source
      (hU_sub.trans inter_subset_left)).mpr hU_open) y₀ z₀
    ⟨(x, (1 : G)), hx1U, by rw [prodChartedSpaceDirect_chartAt]; rfl⟩
  let Φ : (E_B × E_G) × E_G → E_B × E_G :=
    fun q ↦ c₀ ⟨(c₀.symm q.1).proj, op (cG.symm q.2) • (c₀.symm q.1).2⟩
  have hΦ_cd : BastianiDiff.ContDiffOn ⊤ Φ (W₁ ×ˢ W₂) := by
    rw [show (chartAt (E_B × E_G) (μ (x, 1)) ∘ μ ∘
        (chartAt ((E_B × E_G) × E_G) (x, (1 : G))).symm) = Φ from funext fun q ↦ by
      simp only [Function.comp_apply, hμx1, prodChartedSpaceDirect_chartAt,
        OpenPartialHomeomorph.prod_symm, OpenPartialHomeomorph.prod_apply, Φ, μ, c₀, cG]] at hU_cd
    exact hU_cd.mono hWsub
  have hW_props : ∀ y ∈ W₁, ∀ z ∈ W₂,
      y ∈ c₀.target ∧ z ∈ cG.target ∧ μ (c₀.symm y, cG.symm z) ∈ c₀.source := fun y hy z hz ↦ by
    obtain ⟨⟨p, g⟩, hpgU, hpg_eq⟩ := hWsub (show (y, z) ∈ W₁ ×ˢ W₂ from ⟨hy, hz⟩)
    rw [prodChartedSpaceDirect_chartAt] at hpg_eq
    have hpg_src := (hU_sub hpgU).1; rw [prodChartedSpaceDirect_chartAt] at hpg_src
    have hy_eq : c₀ p = y := congrArg Prod.fst hpg_eq
    have hz_eq : cG g = z := congrArg Prod.snd hpg_eq
    refine ⟨hy_eq ▸ c₀.map_source hpg_src.1, hz_eq ▸ cG.map_source hpg_src.2, ?_⟩
    rw [show c₀.symm y = p by rw [← hy_eq, c₀.left_inv hpg_src.1],
      show cG.symm z = g by rw [← hz_eq, cG.left_inv hpg_src.2]]
    have h2 : μ (p, g) ∈ (chartAt (E_B × E_G) (μ (x, 1))).source := (hU_sub hpgU).2
    rwa [hμx1] at h2
  have hΦ_z₀ : ∀ y ∈ W₁, Φ (y, z₀) = y := fun y hy ↦ by
    change c₀ ⟨(c₀.symm y).proj, op (cG.symm (cG 1)) • (c₀.symm y).2⟩ = y
    rw [cG.left_inv (mem_chart_source E_G 1), op_one, one_smul, TotalSpace.eta,
      c₀.right_inv (hW_props y hy z₀ hz₀W₂).1]
  have hdΦ0 := (hΦ_cd.of_le le_top).hasDirectionalDerivAt_bastianiDeriv (x := (y₀, z₀))
    ⟨hy₀W₁, hz₀W₂⟩
  have hD1_z₀ : bastianiDeriv Φ (y₀, z₀) (v, 0) = v :=
    DFunLike.congr_fun ((hasDirectionalDerivAt_prod_left hdΦ0).unique
      ((HasDirectionalDerivAt.id y₀).congr_of_eventuallyEq
        (Filter.eventuallyEq_of_mem (hW₁.mem_nhds hy₀W₁) hΦ_z₀))) v
  have hD2_y₀ : bastianiDeriv Φ (y₀, z₀) (0, wG) =
      fundamentalVectorField E_B E_G lieEquiv x ξ := by
    have heq : (fun z ↦ Φ (y₀, z)) =
        (chartAt (E_B × E_G) (μ (x, 1)) ∘ (fun g : G ↦ μ (x, g)) ∘ cG.symm) := funext fun z ↦ by
      simp only [Φ, Function.comp_apply, hμx1, μ, y₀]; rw [c₀.left_inv (mem_chart_source _ x)]
    rw [fundamentalVectorField_apply, frechetMFDeriv_def, ← heq,
      (hasDirectionalDerivAt_prod_right hdΦ0).bastianiDeriv]; rfl
  have htr1 (q : TotalSpace G P) : BastianiDiff.ContDiffOn 1 ((chartAt (E_B × E_G) q) ∘ c₀.symm)
      (c₀.symm ≫ₕ chartAt (E_B × E_G) q).source :=
    ((mem_bastianiSmoothGroupoid_iff.mp ((bastianiSmoothGroupoid (E_B × E_G)).compatible
      (chart_mem_atlas (E_B × E_G) x) (chart_mem_atlas (E_B × E_G) q))).1).of_le le_top
  have hid1 : ∀ z ∈ W₂, A (Φ (y₀, z)) (bastianiDeriv Φ (y₀, z) (v, 0)) =
      adjointRep (G := G) lieEquiv (cG.symm z)⁻¹ (conn.formAt x v) := fun z hz ↦ by
    let q := c₀.symm (Φ (y₀, z))
    have hq_eq : q = ⟨x.proj, op (cG.symm z) • x.2⟩ := by
      change c₀.symm (c₀ ⟨(c₀.symm y₀).proj, op (cG.symm z) • (c₀.symm y₀).2⟩) = _
      rw [c₀.left_inv (hW_props y₀ hy₀W₁ z hz).2.2, c₀.left_inv (mem_chart_source _ x)]
    have hcomp := (hasDirectionalDerivAt_prod_left
      ((hΦ_cd.of_le le_top).hasDirectionalDerivAt_bastianiDeriv (x := (y₀, z)) ⟨hy₀W₁, hz⟩)).comp
      (by
        exact (c₀.symm ≫ₕ chartAt (E_B × E_G) q).open_source.mem_nhds
          (show Φ (y₀, z) ∈ (c₀.symm ≫ₕ chartAt (E_B × E_G) q).source from
            ⟨c₀.map_source (hW_props y₀ hy₀W₁ z hz).2.2, mem_chart_source _ q⟩))
      (fun _ hy' ↦ (htr1 q).hasDirectionalDerivAt_bastianiDeriv hy')
      (BastianiDiff.contDiffOnNat_zero.mp ((htr1 q).contDiffOnNat_bastianiDeriv (m := 0)
        (c₀.symm ≫ₕ chartAt (E_B × E_G) q).open_source))
    have hev : ((chartAt (E_B × E_G) q ∘ c₀.symm) ∘ fun y' ↦ Φ (y', z)) =ᶠ[𝓝 y₀]
        (chartAt (E_B × E_G) (⟨x.proj, op (cG.symm z) • x.2⟩ : TotalSpace G P) ∘
          (fun y : TotalSpace G P ↦ (⟨y.proj, op (cG.symm z) • y.2⟩ : TotalSpace G P)) ∘ c₀.symm) :=
      Filter.eventuallyEq_of_mem (hW₁.mem_nhds hy₀W₁) fun y' hy' ↦ by
        simp only [Function.comp_apply, hq_eq, Φ]; rw [c₀.left_inv (hW_props y' hy' z hz).2.2]
    have hmf : bastianiDeriv (chartAt (E_B × E_G) q ∘ c₀.symm) (Φ (y₀, z))
        (bastianiDeriv Φ (y₀, z) (v, 0)) = frechetMFDeriv (E_B × E_G) (E_B × E_G)
          (fun y : TotalSpace G P ↦ (⟨y.proj, op (cG.symm z) • y.2⟩ : TotalSpace G P)) x v := by
      simpa only [frechetMFDeriv_def, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.inl_apply] using
        DFunLike.congr_fun (hcomp.congr_of_eventuallyEq hev.symm).bastianiDeriv.symm v
    rw [localConnectionForm_apply, hmf, show (chartAt (E_B × E_G) x).symm (Φ (y₀, z)) =
      _ from hq_eq]
    exact conn.equivariant x (cG.symm z) v
  have hid2 : ∀ y ∈ W₁, A y (bastianiDeriv Φ (y, z₀) (0, wG)) = ξ := fun y hy ↦ by
    have hΦy := hΦ_z₀ y hy; let p := c₀.symm y
    have hcomp := (hasDirectionalDerivAt_prod_right
      ((hΦ_cd.of_le le_top).hasDirectionalDerivAt_bastianiDeriv (x := (y, z₀)) ⟨hy, hz₀W₂⟩)).comp
      (by
        rw [hΦy]; exact (c₀.symm ≫ₕ chartAt (E_B × E_G) p).open_source.mem_nhds
          (show y ∈ (c₀.symm ≫ₕ chartAt (E_B × E_G) p).source from
            ⟨(hW_props y hy z₀ hz₀W₂).1, mem_chart_source _ p⟩))
      (fun _ hy' ↦ (htr1 p).hasDirectionalDerivAt_bastianiDeriv hy')
      (BastianiDiff.contDiffOnNat_zero.mp ((htr1 p).contDiffOnNat_bastianiDeriv (m := 0)
        (c₀.symm ≫ₕ chartAt (E_B × E_G) p).open_source))
    rw [hΦy] at hcomp; have hp1 : (⟨p.proj, op (1 : G) • p.2⟩ : TotalSpace G P) = p := by simp
    have hev : ((chartAt (E_B × E_G) p ∘ c₀.symm) ∘ fun z' ↦ Φ (y, z')) =ᶠ[𝓝 z₀]
        (chartAt (E_B × E_G) (⟨p.proj, op (1 : G) • p.2⟩ : TotalSpace G P) ∘
          (fun g : G ↦ (⟨p.proj, op g • p.2⟩ : TotalSpace G P)) ∘ cG.symm) :=
      Filter.eventuallyEq_of_mem (hW₂.mem_nhds hz₀W₂) fun z' hz' ↦ by
        simp only [Function.comp_apply, hp1, Φ]; rw [c₀.left_inv (hW_props y hy z' hz').2.2]
    have hmf : bastianiDeriv (chartAt (E_B × E_G) p ∘ c₀.symm) y (bastianiDeriv Φ (y, z₀) (0, wG)) =
        fundamentalVectorField E_B E_G lieEquiv p ξ := by
      simpa only [fundamentalVectorField_apply, frechetMFDeriv_def, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.inr_apply, wG, z₀, cG] using
        DFunLike.congr_fun (hcomp.congr_of_eventuallyEq hev.symm).bastianiDeriv.symm wG
    rw [localConnectionForm_apply, hmf]; exact conn.map_fundamental p ξ
  have hDΦ_cd : BastianiDiff.ContDiffOn 1
      (fun r : ((E_B × E_G) × E_G) × ((E_B × E_G) × E_G) ↦ bastianiDeriv Φ r.1 r.2)
      ((W₁ ×ˢ W₂) ×ˢ Set.univ) :=
    (hΦ_cd.contDiffOn_top_bastianiDeriv (hW₁.prod hW₂)).of_le le_top
  have hLHS1 := hasDirectionalDerivAt_eval_smooth_oneForm c₀.open_target (conn.smooth_local x)
    (hasDirectionalDerivAt_prod_right hdΦ0) (hasDirectionalDerivAt_prod_right
      (hasDirectionalDerivAt_prod_left (hDΦ_cd.hasDirectionalDerivAt_bastianiDeriv
        (x := ((y₀, z₀), (v, 0))) ⟨⟨hy₀W₁, hz₀W₂⟩, trivial⟩)))
    (by rw [hΦ_z₀ y₀ hy₀W₁]; exact c₀.map_source (mem_chart_source _ x))
  have hEq1 := DFunLike.congr_fun (hLHS1.unique
    ((hasDirectionalDerivAt_adjointRep_inv (G := G) conn.adjoint_bracket
      (conn.formAt x v)).congr_of_eventuallyEq
        (Filter.eventuallyEq_of_mem (hW₂.mem_nhds hz₀W₂) hid1))) wG
  simp only [add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.inl_apply,
    ContinuousLinearMap.inr_apply, ContinuousLinearMap.coe_mk', LinearMap.coe_mk, AddHom.coe_mk,
    hΦ_z₀ y₀ hy₀W₁, hD1_z₀, hD2_y₀, wG, ContinuousLinearEquiv.symm_apply_apply] at hEq1
  have hLHS2 := hasDirectionalDerivAt_eval_smooth_oneForm c₀.open_target (conn.smooth_local x)
    (HasDirectionalDerivAt.id y₀) (hasDirectionalDerivAt_prod_left (hasDirectionalDerivAt_prod_left
      (hDΦ_cd.hasDirectionalDerivAt_bastianiDeriv (x := ((y₀, z₀), (0, wG)))
        ⟨⟨hy₀W₁, hz₀W₂⟩, trivial⟩))) (c₀.map_source (mem_chart_source _ x))
  have hEq2 := DFunLike.congr_fun (hLHS2.unique
    ((HasDirectionalDerivAt.const ξ y₀).congr_of_eventuallyEq
      (Filter.eventuallyEq_of_mem (hW₁.mem_nhds hy₀W₁) hid2))) v
  simp only [add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply,
    ContinuousLinearMap.inl_apply, zero_apply, id_eq, hD2_y₀] at hEq2
  have hsub := congrArg₂ (· - ·) hEq1 hEq2
  rw [sub_zero, BastianiDiff.bastiani_schwarz_symmetry_contDiffOn (hW₁.prod hW₂)
    (hΦ_cd.of_le le_top) (x :=
      (y₀, z₀)) ⟨hy₀W₁, hz₀W₂⟩ (v, (0 : E_G)) ((0 : E_B × E_G), wG)] at hsub
  rw [localExtDeriv1Form_def]; simpa only [add_sub_add_right_eq_sub] using hsub

/-- **Cartan structure equation**: `Ω_x(u, v) = (dθ)_x(u, v) + ⁅θ_x(u), θ_x(v)⁆`, proved from
the covariant exterior derivative definition via right equivariance, vertical reproduction,
infinitesimal adjoint bracket coupling, and Bastiani–Schwarz symmetry. -/
theorem cartan_structure_equation (conn : FrechetPrincipalConnection E_B E_G B G P L lieEquiv)
    (x : TotalSpace G P) (u v : FrechetTangentSpace (E_B × E_G) (TotalSpace G P) x) :
    curvatureForm conn x u v =
      localExtDeriv1Form (localConnectionForm conn.formAt x) (chartAt (E_B × E_G) x x) u v +
        ⁅conn.formAt x u, conn.formAt x v⁆ := by
  let A := localConnectionForm conn.formAt x; let y₀ := chartAt (E_B × E_G) x x
  have hopen := (chartAt (E_B × E_G) x).open_target
  have hy₀ : y₀ ∈ (chartAt (E_B × E_G) x).target :=
    (chartAt (E_B × E_G) x).map_source (mem_chart_source _ x)
  have hfl := localExtDeriv1Form_fundamental_left conn x (conn.formAt x u) v
  have hfr : localExtDeriv1Form A y₀ u (fundamentalVectorField E_B E_G lieEquiv x
      (conn.formAt x v)) = -⁅conn.formAt x u, conn.formAt x v⁆ := by
    rw [show localExtDeriv1Form A y₀ u _ = -localExtDeriv1Form A y₀ _ u by
        rw [localExtDeriv1Form_def, localExtDeriv1Form_def, neg_sub],
      localExtDeriv1Form_fundamental_left, neg_neg, ← lie_skew]
  have hfb : localExtDeriv1Form A y₀ (fundamentalVectorField E_B E_G lieEquiv x (conn.formAt x u))
      (fundamentalVectorField E_B E_G lieEquiv x (conn.formAt x v)) =
      -⁅conn.formAt x u, conn.formAt x v⁆ := by
    rw [localExtDeriv1Form_fundamental_left, conn.map_fundamental]
  rw [curvatureForm_def, horizontalProj_apply, horizontalProj_apply,
    localExtDeriv1Form_sub_left hopen (conn.smooth_local x) hy₀,
    localExtDeriv1Form_sub_right hopen (conn.smooth_local x) hy₀,
    localExtDeriv1Form_sub_right hopen (conn.smooth_local x) hy₀, hfl, hfr, hfb]; abel

/-- **Bianchi identity on Fréchet principal bundles**: `dF + [θ ∧ F] = 0`. -/
theorem bianchi_identity (conn : FrechetPrincipalConnection E_B E_G B G P L lieEquiv)
    (x : TotalSpace G P) (u v w : FrechetTangentSpace (E_B × E_G) (TotalSpace G P) x) :
    let A := localConnectionForm conn.formAt x; let y₀ := chartAt (E_B × E_G) x x
    bastianiDeriv (fun z ↦ localCurvature A z v w) y₀ u +
      bastianiDeriv (fun z ↦ localCurvature A z w u) y₀ v +
      bastianiDeriv (fun z ↦ localCurvature A z u v) y₀ w +
      ⁅A y₀ u, localCurvature A y₀ v w⁆ +
      ⁅A y₀ v, localCurvature A y₀ w u⁆ +
      ⁅A y₀ w, localCurvature A y₀ u v⁆ = 0 :=
  bianchi_identity_local (chartAt (E_B × E_G) x).open_target (conn.smooth_local x)
    ((chartAt (E_B × E_G) x).map_source (mem_chart_source _ x)) u v w

end PrincipalConnections

/-! ### Flat Trivial and Non-Flat Heisenberg Connection Witnesses -/

section ConnectionWitnesses

/-- Canonical global chart on `Multiplicative E` identifying it with `E` via
`Multiplicative.toAdd`. -/
@[instance_reducible]
def multChartedSpace (E : Type*) [TopologicalSpace E] : ChartedSpace E (Multiplicative E) :=
  ({ toFun := Multiplicative.toAdd, invFun := Multiplicative.ofAdd,
     left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl,
     continuous_toFun := continuous_id, continuous_invFun := continuous_id } :
    Homeomorph (Multiplicative E) E).toOpenPartialHomeomorph.singletonChartedSpace rfl

/-- Preferred chart evaluation on `multChartedSpace`. -/
@[simp]
theorem multChartedSpace_chartAt (E : Type*) [TopologicalSpace E] (g : Multiplicative E) :
    @chartAt E _ (Multiplicative E) _ (multChartedSpace E) g =
      ({ toFun := Multiplicative.toAdd, invFun := Multiplicative.ofAdd,
         left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl,
         continuous_toFun := continuous_id, continuous_invFun := continuous_id } :
        Homeomorph (Multiplicative E) E).toOpenPartialHomeomorph :=
  OpenPartialHomeomorph.singletonChartedSpace_chartAt_eq _ rfl

attribute [local instance] multChartedSpace

/-- `Multiplicative E` with `multChartedSpace E` is a Fréchet Lie group modeled on `E`. -/
theorem isFrechetLieGroup_multiplicative {E : Type*}
    [AddCommGroup E] [Module ℝ E] [UniformSpace E] [IsFrechetSpace ℝ E] :
    IsFrechetLieGroup E (Multiplicative E) := by
  have _ : IsSmoothFrechetManifold E (Multiplicative E) :=
    ⟨⟨fun {e₁ e₂} he₁ he₂ ↦ by
      rw [Set.mem_singleton_iff.mp he₁, Set.mem_singleton_iff.mp he₂,
        mem_bastianiSmoothGroupoid_iff]
      exact ⟨(BastianiDiff.ContDiff.id (F := E)).contDiffOn,
        (BastianiDiff.ContDiff.id (F := E)).contDiffOn⟩⟩⟩
  let _ := prodChartedSpaceDirect (E := E) (F := E) (Multiplicative E) (Multiplicative E)
  refine ⟨isSmooth_iff.mpr fun p ↦ ?_⟩
  have hcont : Continuous (fun q : Multiplicative E × Multiplicative E ↦ q.1 * q.2⁻¹) := by
    change Continuous fun q : E × E ↦ q.1 + -q.2; exact continuous_fst.add continuous_snd.neg
  refine ⟨hcont.continuousAt, Set.univ, isOpen_univ, trivial,
    fun _ _ ↦ by simp [prodChartedSpaceDirect_chartAt], ?_⟩
  rw [show (chartAt E (p.1 * p.2⁻¹) ∘ (fun q : Multiplicative E × Multiplicative E ↦
      q.1 * q.2⁻¹) ∘ (chartAt (E × E) p).symm) =
      (ContinuousLinearMap.fst ℝ E E - ContinuousLinearMap.snd ℝ E E : E × E →L[ℝ] E) from
    funext fun q ↦ by
      simp only [Function.comp_apply, prodChartedSpaceDirect_chartAt, multChartedSpace_chartAt,
        OpenPartialHomeomorph.prod_symm, OpenPartialHomeomorph.prod_apply,
        Homeomorph.toOpenPartialHomeomorph_apply, Homeomorph.toOpenPartialHomeomorph_symm_apply,
        sub_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd']
      change Multiplicative.toAdd (Multiplicative.ofAdd q.1 * (Multiplicative.ofAdd q.2)⁻¹) = _
      rw [toAdd_mul, toAdd_inv, toAdd_ofAdd, toAdd_ofAdd, sub_eq_add_neg]]
  exact BastianiDiff.ContDiffOn.clm _

attribute [local instance] isFrechetLieGroup_multiplicative

/-- Infinitesimal adjoint bracket coupling holds for the abelian group `Multiplicative E` with
its abelian Fréchet Lie algebra `AbelianFrechetLie E`. -/
theorem isAdjointLieBracket_abelian {E : Type*}
    [AddCommGroup E] [Module ℝ E] [UniformSpace E] [IsFrechetSpace ℝ E] :
    IsAdjointLieBracket (G := Multiplicative E) (AbelianFrechetLie.toVecCLE E) := by
  rw [isAdjointLieBracket_iff]; intro η
  have hfun : (fun z : E ↦ adjointRep (G := Multiplicative E) (AbelianFrechetLie.toVecCLE E)
      ((chartAt E (1 : Multiplicative E)).symm z) η) = fun _ ↦ η := funext fun z ↦ by
    rw [adjointRep_apply, adjointAction_apply,
      show (fun h : Multiplicative E ↦ (chartAt E (1 : Multiplicative E)).symm z * h *
        ((chartAt E (1 : Multiplicative E)).symm z)⁻¹) = id from funext fun _ ↦ by simp,
      frechetMFDeriv_id]; simp
  let L0 : E →L[ℝ] AbelianFrechetLie E :=
    { toFun := fun w : E ↦ ⁅(AbelianFrechetLie.toVecCLE E).symm w, η⁆
      map_add' := fun _ _ ↦ by simp only [map_add, add_lie]
      map_smul' := fun _ _ ↦ by simp only [map_smul, smul_lie, RingHom.id_apply]
      cont := (AbelianFrechetLie.instIsFrechetLieAlgebra (E := E)).continuous_bracket.comp
        ((AbelianFrechetLie.toVecCLE E).symm.continuous.prodMk continuous_const) }
  change HasDirectionalDerivAt _ L0 _
  rw [hfun, show L0 = 0 by ext w; simp [L0, AbelianFrechetLie.lie_eq]]
  exact HasDirectionalDerivAt.const η _

private abbrev TrivMult (B E : Type*) :=
  TotalSpace (Multiplicative E) (Bundle.Trivial B (Multiplicative E))

section TrivialAbelianWitness

attribute [local instance] principalChartedSpace isFrechetPrincipalBundle_trivial

private theorem mult_trivial_chartAt {E_B E B : Type*}
    [TopologicalSpace E_B] [TopologicalSpace E] [TopologicalSpace B] [ChartedSpace E_B B]
    (x : TrivMult B E) :
    (chartAt (E_B × E) x : TrivMult B E → E_B × E) =
      fun y ↦ (chartAt E_B x.proj y.proj, Multiplicative.toAdd y.2) := funext fun _ ↦ by
  rw [principalChartedSpace_chartAt,
    Bundle.Trivial.eq_trivialization B (Multiplicative E) (trivializationAt _ _ x.proj)]
  simp only [OpenPartialHomeomorph.trans_apply, OpenPartialHomeomorph.prod_apply,
    Bundle.Trivial.trivialization_apply, multChartedSpace_chartAt,
    Homeomorph.toOpenPartialHomeomorph_apply]; rfl

private theorem mult_trivial_chartAt_symm {E_B E B : Type*}
    [TopologicalSpace E_B] [TopologicalSpace E] [TopologicalSpace B] [ChartedSpace E_B B]
    (x : TrivMult B E) :
    ((chartAt (E_B × E) x).symm : E_B × E → TrivMult B E) =
      fun q ↦ ⟨(chartAt E_B x.proj).symm q.1, Multiplicative.ofAdd q.2⟩ := funext fun _ ↦ by
  rw [principalChartedSpace_chartAt,
    Bundle.Trivial.eq_trivialization B (Multiplicative E) (trivializationAt _ _ x.proj)]; rfl

variable {E_B E B : Type*}
  [AddCommGroup E_B] [Module ℝ E_B] [UniformSpace E_B] [IsFrechetSpace ℝ E_B]
  [AddCommGroup E] [Module ℝ E] [UniformSpace E] [IsFrechetSpace ℝ E]
  [TopologicalSpace B] [ChartedSpace E_B B]

private theorem mult_trivial_orbit_deriv (x : TrivMult B E) :
    frechetMFDeriv E (E_B × E) (fun g : Multiplicative E ↦ (⟨x.proj, op g • x.2⟩ : TrivMult B E))
      1 = (0 : E →L[ℝ] E_B).prod (ContinuousLinearMap.id ℝ E) := by
  have horb : ((chartAt (E_B × E) ⟨x.proj, op (1 : Multiplicative E) • x.2⟩) ∘
      (fun g : Multiplicative E ↦ (⟨x.proj, op g • x.2⟩ : TrivMult B E)) ∘
      (chartAt E (1 : Multiplicative E)).symm) =
      fun u : E ↦ (chartAt E_B x.proj x.proj, Multiplicative.toAdd x.2 + u) := funext fun u ↦ by
    rw [Function.comp_apply, Function.comp_apply, mult_trivial_chartAt]
    simp only [multChartedSpace_chartAt, Homeomorph.toOpenPartialHomeomorph_symm_apply]
    change (chartAt E_B x.proj x.proj, Multiplicative.toAdd (op (Multiplicative.ofAdd u) • x.2)) = _
    rw [op_smul_eq_mul, toAdd_mul, toAdd_ofAdd]
  have h2 : HasDirectionalDerivAt (fun u : E ↦ Multiplicative.toAdd x.2 + u)
      (ContinuousLinearMap.id ℝ E) 0 := by
    simpa only [zero_add, id_eq] using
      (HasDirectionalDerivAt.const (Multiplicative.toAdd x.2)
        (0 : E)).add (HasDirectionalDerivAt.id 0)
  rw [frechetMFDeriv_def, horb]
  exact ((HasDirectionalDerivAt.const (chartAt E_B x.proj x.proj) (0 : E)).prodMk h2).bastianiDeriv

private theorem mult_trivial_rightAction_deriv (x : TrivMult B E) (g : Multiplicative E) :
    frechetMFDeriv (E_B × E) (E_B × E) (fun y : TrivMult B E ↦ (⟨y.proj,
      op g • y.2⟩ : TrivMult B E))
      x = ContinuousLinearMap.id ℝ (E_B × E) := by
  have hrg : ((chartAt (E_B × E) ⟨x.proj, op g • x.2⟩) ∘
      (fun y : TrivMult B E ↦ (⟨y.proj, op g • y.2⟩ : TrivMult B E)) ∘ (chartAt (E_B × E) x).symm)
      =ᶠ[𝓝 (chartAt (E_B × E) x x)] fun q : E_B × E ↦ (q.1, q.2 + Multiplicative.toAdd g) :=
    Filter.eventuallyEq_of_mem ((chartAt (E_B × E) x).open_target.mem_nhds
      ((chartAt (E_B × E) x).map_source (mem_chart_source _ x))) fun q hq ↦ by
        rw [Function.comp_apply, Function.comp_apply, mult_trivial_chartAt,
          mult_trivial_chartAt_symm]
        rw [principalChartedSpace_chartAt,
          Bundle.Trivial.eq_trivialization B (Multiplicative E) (trivializationAt _ _ x.proj)] at hq
        refine Prod.ext ((chartAt E_B x.proj).right_inv hq.1.1) ?_
        change Multiplicative.toAdd (op g • Multiplicative.ofAdd q.2) = _; simp [toAdd_mul]
  have h1 := (HasDirectionalDerivAt.clm (ContinuousLinearMap.fst ℝ E_B E)
    (chartAt (E_B × E) x x)).prodMk ((HasDirectionalDerivAt.clm (ContinuousLinearMap.snd ℝ E_B E)
      (chartAt (E_B × E) x x)).add (HasDirectionalDerivAt.const (E := E_B × E)
        (Multiplicative.toAdd g) (chartAt (E_B × E) x x)))
  rw [show (ContinuousLinearMap.fst ℝ E_B E).prod (ContinuousLinearMap.snd ℝ E_B E + 0) =
    ContinuousLinearMap.id ℝ (E_B × E) by ext <;> simp] at h1
  rw [frechetMFDeriv_def]; exact (h1.congr_of_eventuallyEq hrg).bastianiDeriv

private theorem mult_trivial_local_snd [IsSmoothFrechetManifold E_B B] (x₀ : TrivMult B E)
    {y : E_B × E} (hy : y ∈ (chartAt (E_B × E) x₀).target) (v : E_B × E) :
    (bastianiDeriv ((chartAt (E_B × E) ((chartAt (E_B × E) x₀).symm y)) ∘
      (chartAt (E_B × E) x₀).symm) y v).2 = v.2 := by
  let c₀ := chartAt (E_B × E) x₀; let p := c₀.symm y
  have hy1 : y.1 ∈ (chartAt E_B x₀.proj).target := by
    rw [principalChartedSpace_chartAt,
      Bundle.Trivial.eq_trivialization B (Multiplicative E) (trivializationAt _ _ x₀.proj)] at hy
    exact hy.1.1
  have hp_src : (chartAt E_B x₀.proj).symm y.1 ∈ (chartAt E_B p.proj).source :=
    (show p.proj = (chartAt E_B x₀.proj).symm y.1 by
      dsimp only [p, c₀]; rw [mult_trivial_chartAt_symm]) ▸ mem_chart_source E_B p.proj
  have hd1 := (((mem_bastianiSmoothGroupoid_iff.mp ((bastianiSmoothGroupoid E_B).compatible
    (chart_mem_atlas E_B x₀.proj) (chart_mem_atlas E_B p.proj))).1).of_le le_top)
    |>.hasDirectionalDerivAt_bastianiDeriv ⟨hy1, hp_src⟩
  have hpair := (hd1.comp_clm (ContinuousLinearMap.fst ℝ E_B E)).prodMk
    (HasDirectionalDerivAt.clm (ContinuousLinearMap.snd ℝ E_B E) y)
  change (bastianiDeriv ((chartAt (E_B × E) p) ∘ c₀.symm) y v).2 = v.2
  rw [show ((chartAt (E_B × E) p) ∘ c₀.symm) = fun q : E_B × E ↦
      (((chartAt E_B x₀.proj).symm ≫ₕ chartAt E_B p.proj) (ContinuousLinearMap.fst ℝ E_B E q),
        ContinuousLinearMap.snd ℝ E_B E q) from funext fun _ ↦ by
      rw [Function.comp_apply, mult_trivial_chartAt, mult_trivial_chartAt_symm]; rfl,
    hpair.bastianiDeriv]; rfl

/-- **Canonical flat connection** on `Bundle.Trivial B (Multiplicative E)`: `θ_x(u, v) = ⟨v⟩`. -/
noncomputable def trivialAbelianConnection [IsSmoothFrechetManifold E_B B] :
    FrechetPrincipalConnection E_B E B (Multiplicative E) (Bundle.Trivial B (Multiplicative E))
      (AbelianFrechetLie E) (AbelianFrechetLie.toVecCLE E) := by
  let θ : (E_B × E) →L[ℝ] AbelianFrechetLie E :=
    (AbelianFrechetLie.toVecCLE E).symm.toContinuousLinearMap.comp (ContinuousLinearMap.snd ℝ E_B E)
  refine ⟨fun _ ↦ θ, fun x₀ ↦ ?_, fun x ξ ↦ ?_, fun x g v ↦ ?_, isAdjointLieBracket_abelian⟩
  · exact (BastianiDiff.ContDiffOn.clm
      (θ.comp (ContinuousLinearMap.snd ℝ (E_B × E) (E_B × E)))).congr
      ((chartAt (E_B × E) x₀).open_target.prod isOpen_univ) fun q hq ↦
        AbelianFrechetLie.ext (mult_trivial_local_snd x₀ hq.1 q.2)
  · ext; rw [fundamentalVectorField_apply, mult_trivial_orbit_deriv]; rfl
  · rw [mult_trivial_rightAction_deriv, adjointRep_apply, adjointAction_apply,
      show (fun h : Multiplicative E ↦ g⁻¹ * h * (g⁻¹)⁻¹) = id from funext fun _ ↦ by simp,
      frechetMFDeriv_id]; simp [θ]

/-- Pointwise evaluation of `trivialAbelianConnection.formAt`. -/
@[simp, grind =]
theorem trivialAbelianConnection_formAt [IsSmoothFrechetManifold E_B B]
    (x : TotalSpace (Multiplicative E) (Bundle.Trivial B (Multiplicative E))) (v : E_B × E) :
    (trivialAbelianConnection (E_B := E_B) (E := E) (B := B)).formAt x v = ⟨v.2⟩ := by rfl

/-- **Flatness of the trivial abelian connection**: `curvatureForm trivialAbelianConnection = 0`. -/
theorem curvatureForm_trivialAbelianConnection_eq_zero [IsSmoothFrechetManifold E_B B]
    (x : TotalSpace (Multiplicative E) (Bundle.Trivial B (Multiplicative E))) (u v : E_B × E) :
    curvatureForm (trivialAbelianConnection (E_B := E_B) (E := E) (B := B)) x u v = 0 := by
  have hd (w : E_B × E) := ((HasDirectionalDerivAt.const (⟨w.2⟩ : AbelianFrechetLie E)
    (chartAt (E_B × E) x x)).congr_of_eventuallyEq
      (f₁ := fun z ↦ localConnectionForm
        (trivialAbelianConnection (E_B := E_B) (E := E) (B := B)).formAt x z w)
      (Filter.eventuallyEq_of_mem ((chartAt (E_B × E) x).open_target.mem_nhds
        ((chartAt (E_B × E) x).map_source (mem_chart_source _ x))) fun _ hy ↦
        AbelianFrechetLie.ext (mult_trivial_local_snd x hy w))).bastianiDeriv
  rw [cartan_structure_equation, localExtDeriv1Form_def, hd v, hd u]; simp

end TrivialAbelianWitness

section HeisenbergWitness

attribute [local instance] principalChartedSpace

private theorem heisenberg_chart_comp_symm (x₀ : TrivMult (ℝ × ℝ) ℝ) (y : (ℝ × ℝ) × ℝ) :
    ((chartAt ((ℝ × ℝ) × ℝ) ((chartAt ((ℝ × ℝ) × ℝ) x₀).symm y)) ∘
      (chartAt ((ℝ × ℝ) × ℝ) x₀).symm) = id := funext fun _ ↦ by
  rw [Function.comp_apply, mult_trivial_chartAt, mult_trivial_chartAt_symm]; rfl

/-- **Non-flat Heisenberg principal connection** `θ = dt + x dy` on the trivial principal
`Multiplicative ℝ`-bundle over `ℝ × ℝ`, with curvature `Ω = dx ∧ dy ≠ 0`. -/
noncomputable def heisenbergPrincipalConnection :
    let : IsFrechetSpace ℝ ℝ := .of_normed; let : IsFrechetSpace ℝ (ℝ × ℝ) := .prod
    have : IsFrechetPrincipalBundle (ℝ × ℝ) ℝ (ℝ × ℝ) (Multiplicative ℝ)
      (Bundle.Trivial (ℝ × ℝ) (Multiplicative ℝ)) :=
      isFrechetPrincipalBundle_trivial (ℝ × ℝ) ℝ (ℝ × ℝ) (Multiplicative ℝ)
    FrechetPrincipalConnection (ℝ × ℝ) ℝ (ℝ × ℝ) (Multiplicative ℝ)
      (Bundle.Trivial (ℝ × ℝ) (Multiplicative ℝ))
      (AbelianFrechetLie ℝ) (AbelianFrechetLie.toVecCLE ℝ) := by
  let : IsFrechetSpace ℝ ℝ := .of_normed; let : IsFrechetSpace ℝ (ℝ × ℝ) := .prod
  have : IsFrechetPrincipalBundle (ℝ × ℝ) ℝ (ℝ × ℝ) (Multiplicative ℝ)
    (Bundle.Trivial (ℝ × ℝ) (Multiplicative ℝ)) :=
    isFrechetPrincipalBundle_trivial (ℝ × ℝ) ℝ (ℝ × ℝ) (Multiplicative ℝ)
  let formAt : ∀ _x : TrivMult (ℝ × ℝ) ℝ, ((ℝ × ℝ) × ℝ) →L[ℝ] AbelianFrechetLie ℝ := fun x ↦
    (AbelianFrechetLie.toVecCLE ℝ).symm.toContinuousLinearMap.comp
      ((ContinuousLinearMap.snd ℝ (ℝ × ℝ) ℝ) +
        x.proj.1 • ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.fst ℝ (ℝ × ℝ) ℝ)))
  refine ⟨formAt, fun x₀ ↦ ?_, fun x ξ ↦ ?_, fun x g v ↦ ?_, isAdjointLieBracket_abelian⟩
  · rw [show (fun q : ((ℝ × ℝ) × ℝ) × ((ℝ × ℝ) × ℝ) ↦ localConnectionForm formAt x₀ q.1 q.2) =
        fun q ↦ (AbelianFrechetLie.toVecCLE ℝ).symm (q.2.2 + q.1.1.1 * q.2.1.2) from
      funext fun q ↦ by
        rw [localConnectionForm_apply, heisenberg_chart_comp_symm,
          (HasDirectionalDerivAt.id q.1).bastianiDeriv, ContinuousLinearMap.id_apply,
          mult_trivial_chartAt_symm]; ext; simp [formAt]]
    exact (BastianiDiff.ContDiffOn.of_normed
      ((chartAt ((ℝ × ℝ) × ℝ) x₀).open_target.prod isOpen_univ) (by fun_prop)).clm_comp
      (AbelianFrechetLie.toVecCLE ℝ).symm.toContinuousLinearMap
  · ext; rw [fundamentalVectorField_apply, mult_trivial_orbit_deriv]; simp [formAt]
  · rw [mult_trivial_rightAction_deriv, adjointRep_apply, adjointAction_apply,
      show (fun h : Multiplicative ℝ ↦ g⁻¹ * h * (g⁻¹)⁻¹) = id from funext fun _ ↦ by simp,
      frechetMFDeriv_id]; ext; simp [formAt]

/-- Pointwise evaluation of `heisenbergPrincipalConnection.formAt`. -/
@[simp]
theorem heisenbergPrincipalConnection_formAt
    (x : TotalSpace (Multiplicative ℝ) (Bundle.Trivial (ℝ × ℝ) (Multiplicative ℝ)))
    (v : (ℝ × ℝ) × ℝ) :
    let : IsFrechetSpace ℝ ℝ := .of_normed; let : IsFrechetSpace ℝ (ℝ × ℝ) := .prod
    have : IsFrechetPrincipalBundle (ℝ × ℝ) ℝ (ℝ × ℝ) (Multiplicative ℝ)
      (Bundle.Trivial (ℝ × ℝ) (Multiplicative ℝ)) :=
      isFrechetPrincipalBundle_trivial (ℝ × ℝ) ℝ (ℝ × ℝ) (Multiplicative ℝ)
    heisenbergPrincipalConnection.formAt x v =
      (⟨v.2 + x.proj.1 * v.1.2⟩ : AbelianFrechetLie ℝ) := by
  dsimp only; ext; simp [heisenbergPrincipalConnection]

/-- **Non-vanishing curvature witness**: the Heisenberg connection `θ = dt + x dy` satisfies
`Ω_{((0, 0), 1)}(((1, 0), 0), ((0, 1), 0)) = ⟨1⟩ ≠ 0`. -/
theorem curvatureForm_heisenbergPrincipalConnection_ne_zero :
    let : IsFrechetSpace ℝ ℝ := .of_normed; let : IsFrechetSpace ℝ (ℝ × ℝ) := .prod
    have : IsFrechetPrincipalBundle (ℝ × ℝ) ℝ (ℝ × ℝ) (Multiplicative ℝ)
      (Bundle.Trivial (ℝ × ℝ) (Multiplicative ℝ)) :=
      isFrechetPrincipalBundle_trivial (ℝ × ℝ) ℝ (ℝ × ℝ) (Multiplicative ℝ)
    curvatureForm heisenbergPrincipalConnection
      (⟨((0 : ℝ), (0 : ℝ)), (1 : Multiplicative ℝ)⟩ :
        TotalSpace (Multiplicative ℝ) (Bundle.Trivial (ℝ × ℝ) (Multiplicative ℝ)))
      (((1 : ℝ), (0 : ℝ)), (0 : ℝ)) (((0 : ℝ), (1 : ℝ)), (0 : ℝ)) =
        (⟨(1 : ℝ)⟩ : AbelianFrechetLie ℝ) ∧
    (⟨(1 : ℝ)⟩ : AbelianFrechetLie ℝ) ≠ 0 := by
  dsimp only
  let : IsFrechetSpace ℝ ℝ := .of_normed; let : IsFrechetSpace ℝ (ℝ × ℝ) := .prod
  have : IsFrechetPrincipalBundle (ℝ × ℝ) ℝ (ℝ × ℝ) (Multiplicative ℝ)
    (Bundle.Trivial (ℝ × ℝ) (Multiplicative ℝ)) :=
    isFrechetPrincipalBundle_trivial (ℝ × ℝ) ℝ (ℝ × ℝ) (Multiplicative ℝ)
  let x₀ : TrivMult (ℝ × ℝ) ℝ := ⟨((0 : ℝ), (0 : ℝ)), (1 : Multiplicative ℝ)⟩
  let u : (ℝ × ℝ) × ℝ := ((1, 0), 0); let v : (ℝ × ℝ) × ℝ := ((0, 1), 0)
  have hloc (y w : (ℝ × ℝ) × ℝ) :
      localConnectionForm heisenbergPrincipalConnection.formAt x₀ y w =
        (⟨w.2 + y.1.1 * w.1.2⟩ : AbelianFrechetLie ℝ) := by
    rw [localConnectionForm_apply, heisenberg_chart_comp_symm,
      (HasDirectionalDerivAt.id y).bastianiDeriv, ContinuousLinearMap.id_apply,
      mult_trivial_chartAt_symm, heisenbergPrincipalConnection_formAt]; rfl
  refine ⟨?_, fun h ↦ by simpa using congrArg AbelianFrechetLie.toVec h⟩
  rw [cartan_structure_equation, localExtDeriv1Form_def,
    show (fun z : (ℝ × ℝ) × ℝ ↦ localConnectionForm heisenbergPrincipalConnection.formAt x₀ z v) =
      (AbelianFrechetLie.toVecCLE ℝ).symm.toContinuousLinearMap.comp
        ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.fst ℝ (ℝ × ℝ) ℝ)) from
      funext fun z ↦ by rw [hloc]; ext; simp [v],
    show (fun z : (ℝ × ℝ) × ℝ ↦ localConnectionForm heisenbergPrincipalConnection.formAt x₀ z u) =
      fun _ ↦ 0 from funext fun z ↦ by rw [hloc]; ext; simp [u],
    (HasDirectionalDerivAt.clm _ _).bastianiDeriv, (HasDirectionalDerivAt.const _ _).bastianiDeriv]
  ext; simp

end HeisenbergWitness

end ConnectionWitnesses

/-! ### Section 2: Fréchet Space and Smooth Manifold Structure on `ContMDiffSection` -/

section SmoothSectionManifold

variable {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM]
  {HM : Type*} [TopologicalSpace HM] {I : ModelWithCorners ℝ EM HM}
  {M : Type*} [TopologicalSpace M] [ChartedSpace HM M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  {V : M → Type*} [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)]
  [∀ x, TopologicalSpace (V x)] [TopologicalSpace (TotalSpace F V)]
  [FiberBundle F V] [VectorBundle ℝ F V]
  {n : ℕ∞ω} [ContMDiffVectorBundle n F V I] [IsManifold I n M]
  [LocallyCompactSpace EM] [ENat.LEInfty n]

section FrameCover

variable {ι : Type*} [Countable ι] (e : ι → Trivialization F (π F V))
  [∀ i, MemTrivializationAtlas (e i)] (U : ι → TopologicalSpace.Opens M)
  (hU : ∀ i, (U i : Set M) ⊆ (e i).baseSet) [∀ i, SigmaCompactSpace (U i)]
  (hcover : ∀ x, ∃ i, x ∈ U i)

include hcover

/-- **Fréchet space structure on smooth sections**: for any countable covering smooth frame system
on `σ`-compact open domains, `Cₛ^n⟮I; F, V⟯` with `ContMDiffSection.frameUniformSpace` is a real
Fréchet space. -/
theorem isFrechetSpace_contMDiffSection :
    let _ := ContMDiffSection.frameUniformSpace (I := I) (n := n) e U hU
    IsFrechetSpace ℝ Cₛ^n⟮I; F, V⟯ := by
  let _ := ContMDiffSection.frameUniformSpace (I := I) (n := n) e U hU
  obtain ⟨s, hs, _, _, hws⟩ :=
    ContMDiffSection.exists_countable_frameExhaustion (I := I) (n := n) e U hU
  have : ∀ i, Countable (s i) := fun i ↦ (hs i).to_subtype
  have := ContMDiffSection.isUniformAddGroup_frameUniformSpace (I := I) (n := n) e U hU
  have := ContMDiffSection.t2Space_frameTopology (I := I) (n := n) e U hU hcover
  have := ContMDiffSection.completeSpace_frameTopology (I := I) (n := n) e U hU hcover
  exact IsFrechetSpace.of_withSeminorms hws

/-- **Smooth Fréchet manifold structure on smooth sections**: `Cₛ^n⟮I; F, V⟯` is a smooth Fréchet
manifold modeled on itself. -/
theorem isSmoothFrechetManifold_contMDiffSection :
    let _ := ContMDiffSection.frameUniformSpace (I := I) (n := n) e U hU
    have _ := isFrechetSpace_contMDiffSection (I := I) (n := n) e U hU hcover
    IsSmoothFrechetManifold Cₛ^n⟮I; F, V⟯ Cₛ^n⟮I; F, V⟯ := by
  let _ := ContMDiffSection.frameUniformSpace (I := I) (n := n) e U hU
  have _ := isFrechetSpace_contMDiffSection (I := I) (n := n) e U hU hcover; exact inferInstance

/-- **Smoothness of point evaluation on smooth sections**: `s ↦ s x : Cₛ^n⟮I; F, V⟯ → V x` is
Michal–Bastiani smooth. -/
theorem isSmooth_eval_contMDiffSection (x : M) [ContinuousSMul ℝ (V x)] :
    let _ := ContMDiffSection.frameUniformSpace (I := I) (n := n) e U hU
    IsSmooth Cₛ^n⟮I; F, V⟯ (V x) (fun s : Cₛ^n⟮I; F, V⟯ ↦ s x) := by
  let _ := ContMDiffSection.frameUniformSpace (I := I) (n := n) e U hU
  have hF := isFrechetSpace_contMDiffSection (I := I) (n := n) e U hU hcover
  have := hF.isUniformAddGroup
  have hcle := (trivializationAt F V x).continuousLinearEquivAt ℝ x
    (mem_baseSet_trivializationAt F V x)
  have _ : T2Space (V x) := hcle.toHomeomorph.isEmbedding.t2Space
  have _ : IsTopologicalAddGroup (V x) :=
    hcle.toHomeomorph.isInducing.eq_induced ▸ isTopologicalAddGroup_induced
      hcle.toLinearMap.toAddMonoidHom
  exact isSmooth_vectorSpace_iff.mpr (BastianiDiff.ContDiff.clm
    ({ toFun := fun s ↦ s x, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl,
       cont := ContMDiffSection.continuous_eval_const (I := I) (n := n) e U hU hcover x } :
      Cₛ^n⟮I; F, V⟯ →L[ℝ] V x))

end FrameCover

/-- **Compact manifold specialization**: on a compact Hausdorff second-countable smooth manifold
`M`, there exists a finite covering smooth frame system making `Cₛ^n⟮I; F, V⟯` a Fréchet space. -/
theorem exists_finite_frameCover_isFrechetSpace_contMDiffSection [CompactSpace M] [T2Space M]
    [SecondCountableTopology M] :
    ∃ (k : ℕ) (e : Fin k → Trivialization F (π F V)) (_ : ∀ i, MemTrivializationAtlas (e i))
      (U : Fin k → TopologicalSpace.Opens M) (hU : ∀ i, (U i : Set M) ⊆ (e i).baseSet),
      (∀ x, ∃ i, x ∈ U i) ∧
      let _ := ContMDiffSection.frameUniformSpace (I := I) (n := n) e U hU
      IsFrechetSpace ℝ Cₛ^n⟮I; F, V⟯ := by
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover
    (fun b : M ↦ (trivializationAt F V b).baseSet) (fun b ↦ (trivializationAt F V b).open_baseSet)
    fun x _ ↦ Set.mem_iUnion.mpr ⟨x, mem_baseSet_trivializationAt F V x⟩
  let eqv := s.equivFin
  let e : Fin s.card → Trivialization F (π F V) := fun i ↦ trivializationAt F V (eqv.symm i).1
  let U : Fin s.card → TopologicalSpace.Opens M := fun i ↦ ⟨(e i).baseSet, (e i).open_baseSet⟩
  have hU : ∀ i, (U i : Set M) ⊆ (e i).baseSet := fun _ ↦ Subset.rfl
  have _ : ∀ i, SigmaCompactSpace (U i) := fun i ↦
    have : LocallyCompactSpace (U i) := (U i).isOpen.locallyCompactSpace; inferInstance
  have hcover : ∀ x : M, ∃ i : Fin s.card, x ∈ U i := fun x ↦ by
    obtain ⟨b, hb, hxb⟩ := Set.mem_iUnion₂.mp (hs (Set.mem_univ x))
    exact ⟨eqv ⟨b, hb⟩, by simpa [U, e] using hxb⟩
  exact ⟨s.card, e, fun _ ↦ inferInstance, U, hU, hcover,
    isFrechetSpace_contMDiffSection (I := I) (n := n) e U hU hcover⟩

end SmoothSectionManifold

end FrechetLie
