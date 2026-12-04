module

public import PaperLib.Dynamics.Topological.CantorAction.Basic
public import PaperLib.GroupTheory.Profinite.Basic
public import Mathlib.Topology.Algebra.Group.ClosedSubgroup
public import Mathlib.Topology.UniformSpace.Ascoli

import PaperLib.Topology.Instances.BrouwerCantor

/-!
# Algebraic Cantor Models, Enveloping Profinite Completions, and Discriminant Groups

This module formalizes the profinite enveloping group, algebraic Cantor models, and the
fundamental isomorphism theorem for minimal equicontinuous Cantor actions (cf. Auslander 1988;
Dyer–Hurder–Lukina, *Topology Appl.* 2016; Hurder–Lukina, *Ergodic Theory Dynam. Systems* 2021):

1. **Uniform convergence realization and discriminant**:
   `PaperLib.MulAction.EllisSemigroup.toUniformFun` is a closed embedding of
   `MulAction.EllisSemigroup G X` into `X →ᵤ X` with range equal to the uniform closure of the
   acting group (`PaperLib.MulAction.EllisSemigroup.isClosedEmbedding_toUniformFun`,
   `PaperLib.MulAction.EllisSemigroup.range_toUniformFun`); by Ascoli's theorem
   (`Equicontinuous.inducing_uniformFun_iff_pi`), the pointwise and uniform-convergence topologies
   coincide on `EllisSemigroup G X` under uniform equicontinuity. Under
   `[TotallyDisconnectedSpace X]`, `EllisSemigroup G X` is a profinite topological group
   (`TotallyDisconnectedSpace`). Under `[IsMinimal G X]`, `EllisSemigroup G X` acts transitively
   on `X`, so the discriminant subgroups `stabilizer (EllisSemigroup G X) x` are closed and
   pairwise conjugate.
2. **Algebraic Cantor model $X_\infty$ and profinite completion $\widehat{\Gamma}_\infty$**:
   for any antitone sequence `Γ : ℕ → Subgroup G` of finite-index subgroups,
   `PaperLib.MulAction.CosetChainLimit` is a compact Hausdorff totally disconnected
   second-countable uniform space with a minimal uniformly equicontinuous $G$-action and canonical
   adapted basis at `basepoint`, while `PaperLib.MulAction.CoreChainLimit` is the profinite inverse
   limit of finite quotients `G ⧸ (Γ ℓ).normalCore` acting continuously and faithfully on
   `CosetChainLimit`, with stabilizer `D_∞` at `basepoint`
   (`PaperLib.MulAction.CoreChainLimit.mem_stabilizer_basepoint_iff`).
3. **Algebraic model theorem**: any adapted basis `b : AdaptedBasis G X x` of a minimal
   uniformly equicontinuous action yields an equivariant homeomorphism
   `PaperLib.MulAction.AdaptedBasis.codingHomeomorph b` from `X` onto `CosetChainLimit` sending
   `x` to `basepoint`, hence `PaperLib.MulAction.AdaptedBasis.areIsomorphic_cosetChainLimit`.
4. **Fundamental isomorphism theorem**: `PaperLib.MulAction.CoreChainLimit` is topologically
   isomorphic to `EllisSemigroup G (CosetChainLimit ...)`, yielding
   `PaperLib.MulAction.AdaptedBasis.ellisSemigroupContinuousMulEquiv b :`
   `EllisSemigroup G X ≃ₜ* CoreChainLimit ...`
   conjugating the enveloping action on `X` with the profinite action on `CosetChainLimit` and
   identifying `stabilizer (EllisSemigroup G X) x` with the inverse-limit discriminant `D_∞`, plus
   second-countability of `EllisSemigroup G X` under `[FirstCountableTopology X]`.

## Main definitions

- `PaperLib.MulAction.EllisSemigroup.toUniformFun`,
  `PaperLib.MulAction.EllisSemigroup.discriminantClosedSubgroup`,
  `PaperLib.MulAction.AreIsomorphic.ellisSemigroupContinuousMulEquiv`
- `PaperLib.MulAction.CosetChainLimit`, `PaperLib.MulAction.CosetChainLimit.proj`,
  `PaperLib.MulAction.CosetChainLimit.basepoint`,
  `PaperLib.MulAction.CosetChainLimit.basisCylinder`,
  `PaperLib.MulAction.CosetChainLimit.adaptedBasis`
- `PaperLib.MulAction.CoreChainLimit`, `PaperLib.MulAction.CoreChainLimit.proj`,
  `PaperLib.MulAction.CoreChainLimit.toCoreChainLimit`
- `PaperLib.MulAction.AdaptedBasis.codingHomeomorph`,
  `PaperLib.MulAction.CoreChainLimit.ellisSemigroupContinuousMulEquiv`,
  `PaperLib.MulAction.AdaptedBasis.ellisSemigroupContinuousMulEquiv`

## Main results

- `PaperLib.MulAction.EllisSemigroup.isClosedEmbedding_toUniformFun`,
  `PaperLib.MulAction.EllisSemigroup.range_toUniformFun`,
  `PaperLib.MulAction.EllisSemigroup.instTotallyDisconnectedSpace`,
  `PaperLib.MulAction.EllisSemigroup.isPretransitive_of_isMinimal`,
  `PaperLib.MulAction.EllisSemigroup.isClosed_stabilizer`,
  `PaperLib.MulAction.EllisSemigroup.stabilizer_conj_of_isMinimal`
- `PaperLib.MulAction.CosetChainLimit.proj_surjective`,
  `PaperLib.MulAction.CosetChainLimit.instIsMinimal`,
  `PaperLib.MulAction.CosetChainLimit.instIsUniformEquicontinuous`,
  `PaperLib.MulAction.CosetChainLimit.isAdapted_basisCylinder`,
  `PaperLib.MulAction.CosetChainLimit.stabilizer_basisCylinder`
- `PaperLib.MulAction.CoreChainLimit.proj_surjective`,
  `PaperLib.MulAction.CoreChainLimit.denseRange_toCoreChainLimit`,
  `PaperLib.MulAction.CoreChainLimit.instContinuousSMulCosetChainLimit`,
  `PaperLib.MulAction.CoreChainLimit.instFaithfulSMulCosetChainLimit`,
  `PaperLib.MulAction.CoreChainLimit.mem_stabilizer_basepoint_iff`
- `PaperLib.MulAction.AdaptedBasis.areIsomorphic_cosetChainLimit`,
  `PaperLib.MulAction.EllisSemigroup.secondCountableTopology_of_firstCountable`
-/

public section

open Filter Function Set Topology TopologicalSpace
open scoped Pointwise Uniformity UniformConvergence

open _root_.MulAction

namespace PaperLib.MulAction

/-! ### Section 1: Uniform Realization, Profiniteness, and Discriminant of EllisSemigroup -/

section EllisUniform

variable {G X : Type*}

/-- Embed `EllisSemigroup G X` into the uniform space of functions `X →ᵤ X`. -/
@[expose] def EllisSemigroup.toUniformFun [TopologicalSpace X] [SMul G X]
    (p : EllisSemigroup G X) : X →ᵤ X :=
  UniformFun.ofFun p

theorem EllisSemigroup.toUniformFun_def [TopologicalSpace X] [SMul G X] :
    (EllisSemigroup.toUniformFun : EllisSemigroup G X → (X →ᵤ X)) =
      fun p : EllisSemigroup G X ↦ UniformFun.ofFun (p : X → X) := rfl

@[simp, grind =]
theorem EllisSemigroup.toUniformFun_apply [TopologicalSpace X] [SMul G X]
    (p : EllisSemigroup G X) (x : X) :
    UniformFun.toFun (EllisSemigroup.toUniformFun p) x = p x := rfl

/-- When `G` acts uniformly equicontinuously on a compact Hausdorff uniform space `X`, the
pointwise topology on `EllisSemigroup G X` coincides with the uniform-convergence topology from
`X →ᵤ X`, so `EllisSemigroup.toUniformFun` is a closed embedding. -/
theorem EllisSemigroup.isClosedEmbedding_toUniformFun [UniformSpace X] [CompactSpace X] [T2Space X]
    [SMul G X] [IsUniformEquicontinuous G X] :
    IsClosedEmbedding (EllisSemigroup.toUniformFun (G := G) (X := X)) := by
  have heq : Equicontinuous (fun p : EllisSemigroup G X ↦ (p : X → X)) :=
    (EllisSemigroup.uniformEquicontinuous (M := G) (X := X)).equicontinuous
  have hind : IsInducing (EllisSemigroup.toUniformFun (G := G) (X := X)) :=
    (heq.inducing_uniformFun_iff_pi).mpr EllisSemigroup.isInducing_coe
  have hinj : Injective (EllisSemigroup.toUniformFun (G := G) (X := X)) :=
    fun p q hpq ↦ DFunLike.coe_injective (congrArg UniformFun.toFun hpq)
  exact hind.continuous.isClosedEmbedding hinj

/-- The image of `EllisSemigroup G X` inside `X →ᵤ X` is the uniform closure of
`{g • · | g ∈ G}`. -/
theorem EllisSemigroup.range_toUniformFun [UniformSpace X] [CompactSpace X] [T2Space X]
    [SMul G X] [IsUniformEquicontinuous G X] :
    Set.range (EllisSemigroup.toUniformFun (G := G) (X := X)) =
      closure (Set.range fun g : G ↦ UniformFun.ofFun (fun x : X ↦ g • x)) := by
  have hcl : IsClosed (Set.range (EllisSemigroup.toUniformFun (G := G) (X := X))) :=
    (EllisSemigroup.isClosedEmbedding_toUniformFun (G := G) (X := X)).isClosed_range
  have hrng_sub : (Set.range fun g : G ↦ UniformFun.ofFun (fun x : X ↦ g • x)) ⊆
      Set.range (EllisSemigroup.toUniformFun (G := G) (X := X)) := by
    rintro _ ⟨g, rfl⟩
    exact ⟨EllisSemigroup.toEllisSemigroup g, rfl⟩
  refine Subset.antisymm ?_ (closure_minimal hrng_sub hcl)
  rintro _ ⟨p, rfl⟩
  have hcont : Continuous (EllisSemigroup.toUniformFun (G := G) (X := X)) :=
    (EllisSemigroup.isClosedEmbedding_toUniformFun (G := G) (X := X)).continuous
  have himg := image_closure_subset_closure_image hcont
    (Set.mem_image_of_mem (EllisSemigroup.toUniformFun (G := G) (X := X))
      (EllisSemigroup.denseRange_toEllisSemigroup p))
  have heq : EllisSemigroup.toUniformFun ''
      Set.range (EllisSemigroup.toEllisSemigroup : G → EllisSemigroup G X) =
      Set.range fun g : G ↦ UniformFun.ofFun (fun x : X ↦ g • x) := by
    ext f
    simp only [Set.mem_image, Set.mem_range, exists_exists_eq_and]
    rfl
  rwa [heq] at himg

/-- When `X` is totally disconnected, `EllisSemigroup G X` is totally disconnected (hence a
profinite topological group under `[Group G] [CompactSpace X] [T2Space X]
[IsUniformEquicontinuous G X]`). -/
instance EllisSemigroup.instTotallyDisconnectedSpace [TopologicalSpace X]
    [TotallyDisconnectedSpace X] [SMul G X] :
    TotallyDisconnectedSpace (EllisSemigroup G X) :=
  (EllisSemigroup.isClosedEmbedding_coe (M := G) (X := X)).isEmbedding.isTotallyDisconnected_range
    |>.mp (isTotallyDisconnected_of_totallyDisconnectedSpace _)

/-- Under a minimal action on a compact Hausdorff space, `EllisSemigroup G X` acts transitively
on `X`. -/
theorem EllisSemigroup.isPretransitive_of_isMinimal [Group G] [UniformSpace X] [CompactSpace X]
    [T2Space X] [MulAction G X] [IsMinimal G X] :
    IsPretransitive (EllisSemigroup G X) X := by
  refine ⟨fun x y ↦ ?_⟩
  have hrange : Set.range (fun p : EllisSemigroup G X ↦ p x) = Set.univ := by
    rw [← EllisSemigroup.closure_orbit_eq_range, (MulAction.dense_orbit G x).closure_eq]
  obtain ⟨p, hp⟩ := Set.range_eq_univ.mp hrange y
  exact ⟨p, hp⟩

/-- The discriminant (isotropy) subgroup `stabilizer (EllisSemigroup G X) x` at any point `x : X`
is closed in `EllisSemigroup G X`. -/
theorem EllisSemigroup.isClosed_stabilizer [Group G] [UniformSpace X] [CompactSpace X] [T2Space X]
    [MulAction G X] [IsUniformEquicontinuous G X] (x : X) :
    IsClosed ((stabilizer (EllisSemigroup G X) x : Subgroup (EllisSemigroup G X)) :
      Set (EllisSemigroup G X)) := by
  have heq : ((stabilizer (EllisSemigroup G X) x : Subgroup (EllisSemigroup G X)) :
      Set (EllisSemigroup G X)) = {p : EllisSemigroup G X | p x = x} := rfl
  rw [heq]
  exact isClosed_eq (EllisSemigroup.continuous_eval x) continuous_const

/-- The discriminant subgroup `stabilizer (EllisSemigroup G X) x` bundled as a
`ClosedSubgroup (EllisSemigroup G X)`. -/
@[expose] noncomputable def EllisSemigroup.discriminantClosedSubgroup [Group G] [UniformSpace X]
    [CompactSpace X] [T2Space X] [MulAction G X] [IsUniformEquicontinuous G X] (x : X) :
    ClosedSubgroup (EllisSemigroup G X) where
  toSubgroup := stabilizer (EllisSemigroup G X) x
  isClosed' := EllisSemigroup.isClosed_stabilizer x

@[simp, grind =]
theorem EllisSemigroup.coe_discriminantClosedSubgroup [Group G] [UniformSpace X]
    [CompactSpace X] [T2Space X] [MulAction G X] [IsUniformEquicontinuous G X] (x : X) :
    (EllisSemigroup.discriminantClosedSubgroup (G := G) x : Subgroup (EllisSemigroup G X)) =
      stabilizer (EllisSemigroup G X) x := rfl

/-- Under a minimal uniformly equicontinuous action on a compact Hausdorff space, the discriminant
subgroups at any two points `x, y : X` are conjugate in `EllisSemigroup G X`. -/
theorem EllisSemigroup.stabilizer_conj_of_isMinimal [Group G] [UniformSpace X] [CompactSpace X]
    [T2Space X] [MulAction G X] [IsMinimal G X] [IsUniformEquicontinuous G X] (x y : X) :
    ∃ p : EllisSemigroup G X, p • x = y ∧
      stabilizer (EllisSemigroup G X) y =
        (stabilizer (EllisSemigroup G X) x).map (MulAut.conj p).toMonoidHom := by
  obtain ⟨p, hp⟩ :=
    (EllisSemigroup.isPretransitive_of_isMinimal (G := G) (X := X)).exists_smul_eq x y
  refine ⟨p, hp, ?_⟩
  ext q
  simp only [MulAction.mem_stabilizer_iff, Subgroup.mem_map, MulEquiv.coe_toMonoidHom,
    MulAut.conj_apply]
  constructor
  · intro hq
    refine ⟨p⁻¹ * q * p, ?_, by group⟩
    calc (p⁻¹ * q * p) • x = p⁻¹ • (q • (p • x)) := by simp [mul_smul]
      _ = p⁻¹ • (p • x) := by rw [hp, hq]
      _ = x := inv_smul_smul p x
  · rintro ⟨r, hr, rfl⟩
    rw [← hp]
    calc (p * r * p⁻¹) • (p • x) = p • (r • (p⁻¹ • (p • x))) := by simp [mul_smul]
      _ = p • x := by rw [inv_smul_smul, hr]

/-- An isomorphism between uniformly equicontinuous group actions on compact Hausdorff spaces
induces a topological group isomorphism between their Ellis enveloping groups, intertwining the
actions and carrying point stabilizers to point stabilizers. -/
noncomputable def AreIsomorphic.ellisSemigroupContinuousMulEquiv {G₁ X₁ G₂ X₂ : Type*}
    [Group G₁] [Group G₂] [UniformSpace X₁] [UniformSpace X₂]
    [MulAction G₁ X₁] [MulAction G₂ X₂]
    [IsUniformEquicontinuous G₁ X₁] [IsUniformEquicontinuous G₂ X₂]
    (h : X₁ ≃ₜ X₂) (θ : G₁ ≃* G₂) (heq : ∀ (g : G₁) (x : X₁), h (g • x) = θ g • h x) :
    EllisSemigroup G₁ X₁ ≃ₜ* EllisSemigroup G₂ X₂ := by
  let hconj : (X₁ → X₁) ≃ₜ (X₂ → X₂) :=
    { toFun := fun f x₂ ↦ h (f (h.symm x₂))
      invFun := fun f x₁ ↦ h.symm (f (h x₁))
      left_inv := fun f ↦ by
        ext x₁
        simp
      right_inv := fun f ↦ by
        ext x₂
        simp
      continuous_toFun := continuous_pi fun x₂ ↦
        h.continuous.comp (continuous_apply (h.symm x₂))
      continuous_invFun := continuous_pi fun x₁ ↦
        h.symm.continuous.comp (continuous_apply (h x₁)) }
  have hrng_eq : hconj '' (Set.range fun g : G₁ ↦ (g • · : X₁ → X₁)) =
      Set.range fun g : G₂ ↦ (g • · : X₂ → X₂) := by
    ext f
    simp only [Set.mem_image, Set.mem_range, exists_exists_eq_and]
    constructor
    · rintro ⟨g, rfl⟩
      refine ⟨θ g, ?_⟩
      ext x₂
      change θ g • x₂ = h (g • h.symm x₂)
      rw [heq, h.apply_symm_apply]
    · rintro ⟨g₂, rfl⟩
      refine ⟨θ.symm g₂, ?_⟩
      ext x₂
      change h (θ.symm g₂ • h.symm x₂) = g₂ • x₂
      rw [heq, θ.apply_symm_apply, h.apply_symm_apply]
  have himg_ellis : hconj '' ellisSemigroupSet G₁ X₁ = ellisSemigroupSet G₂ X₂ := by
    rw [ellisSemigroupSet_def, ellisSemigroupSet_def, ← hrng_eq]
    exact hconj.image_closure _
  have hmem_fwd : ∀ p : EllisSemigroup G₁ X₁, hconj (p : X₁ → X₁) ∈ ellisSemigroupSet G₂ X₂ :=
    fun p ↦ himg_ellis ▸ Set.mem_image_of_mem hconj p.mem_ellisSemigroupSet'
  have hmem_inv : ∀ q : EllisSemigroup G₂ X₂,
      hconj.symm (q : X₂ → X₂) ∈ ellisSemigroupSet G₁ X₁ := fun q ↦ by
    have hq : (q : X₂ → X₂) ∈ hconj '' ellisSemigroupSet G₁ X₁ :=
      himg_ellis.symm ▸ q.mem_ellisSemigroupSet'
    obtain ⟨f, hf, hfq⟩ := hq
    rw [← hfq, hconj.symm_apply_apply]
    exact hf
  let toFun : EllisSemigroup G₁ X₁ → EllisSemigroup G₂ X₂ := fun p ↦ ⟨hconj p, hmem_fwd p⟩
  let invFun : EllisSemigroup G₂ X₂ → EllisSemigroup G₁ X₁ := fun q ↦ ⟨hconj.symm q, hmem_inv q⟩
  refine
    { toFun := toFun
      invFun := invFun
      left_inv := fun p ↦ by
        ext x₁
        change h.symm (h (p (h.symm (h x₁)))) = p x₁
        simp
      right_inv := fun q ↦ by
        ext x₂
        change h (h.symm (q (h (h.symm x₂)))) = q x₂
        simp
      map_mul' := fun p₁ p₂ ↦ by
        ext x₂
        change h ((p₁ * p₂) (h.symm x₂)) = h (p₁ (h.symm (h (p₂ (h.symm x₂)))))
        simp [EllisSemigroup.mul_apply]
      continuous_toFun := EllisSemigroup.isClosedEmbedding_coe.continuous_iff.mpr
        (hconj.continuous.comp EllisSemigroup.continuous_coe)
      continuous_invFun := EllisSemigroup.isClosedEmbedding_coe.continuous_iff.mpr
        (hconj.symm.continuous.comp EllisSemigroup.continuous_coe) }

theorem AreIsomorphic.ellisSemigroupContinuousMulEquiv_smul {G₁ X₁ G₂ X₂ : Type*}
    [Group G₁] [Group G₂] [UniformSpace X₁] [UniformSpace X₂]
    [MulAction G₁ X₁] [MulAction G₂ X₂]
    [IsUniformEquicontinuous G₁ X₁] [IsUniformEquicontinuous G₂ X₂]
    (h : X₁ ≃ₜ X₂) (θ : G₁ ≃* G₂) (heq : ∀ (g : G₁) (x : X₁), h (g • x) = θ g • h x)
    (p : EllisSemigroup G₁ X₁) (x : X₁) :
    AreIsomorphic.ellisSemigroupContinuousMulEquiv h θ heq p • h x = h (p • x) := by
  change h (p (h.symm (h x))) = h (p x)
  rw [h.symm_apply_apply]

theorem AreIsomorphic.map_stabilizer_ellisSemigroupContinuousMulEquiv {G₁ X₁ G₂ X₂ : Type*}
    [Group G₁] [Group G₂] [UniformSpace X₁] [CompactSpace X₁] [T2Space X₁]
    [UniformSpace X₂] [CompactSpace X₂] [T2Space X₂]
    [MulAction G₁ X₁] [MulAction G₂ X₂]
    [IsUniformEquicontinuous G₁ X₁] [IsUniformEquicontinuous G₂ X₂]
    (h : X₁ ≃ₜ X₂) (θ : G₁ ≃* G₂) (heq : ∀ (g : G₁) (x : X₁), h (g • x) = θ g • h x)
    (x : X₁) :
    (stabilizer (EllisSemigroup G₁ X₁) x).map
        (AreIsomorphic.ellisSemigroupContinuousMulEquiv h θ heq).toMulEquiv.toMonoidHom =
      stabilizer (EllisSemigroup G₂ X₂) (h x) := by
  ext q
  simp only [Subgroup.mem_map, MulEquiv.coe_toMonoidHom, MulAction.mem_stabilizer_iff]
  constructor
  · rintro ⟨p, hp, rfl⟩
    change AreIsomorphic.ellisSemigroupContinuousMulEquiv h θ heq p • h x = h x
    rw [AreIsomorphic.ellisSemigroupContinuousMulEquiv_smul, hp]
  · intro hq
    refine ⟨(AreIsomorphic.ellisSemigroupContinuousMulEquiv h θ heq).symm q, ?_,
      (AreIsomorphic.ellisSemigroupContinuousMulEquiv h θ heq).apply_symm_apply q⟩
    apply h.injective
    rw [← AreIsomorphic.ellisSemigroupContinuousMulEquiv_smul h θ heq,
      (AreIsomorphic.ellisSemigroupContinuousMulEquiv h θ heq).apply_symm_apply]
    exact hq

end EllisUniform

/-! ### Section 2: Algebraic Cantor Model $X_\infty$ (`CosetChainLimit`) -/

section CosetChainLimit

/-- The inverse limit $X_\infty = \varprojlim (G \mathbin{⧸} \Gamma_\ell)$ of an antitone
sequence of subgroups `Γ : ℕ → Subgroup G`. -/
@[expose] def CosetChainLimit {G : Type*} [Group G] (Γ : ℕ → Subgroup G)
    (hanti : Antitone Γ) : Type _ :=
  {x : ∀ ℓ : ℕ, G ⧸ Γ ℓ // ∀ ⦃i j : ℕ⦄ (h : i ≤ j), Subgroup.quotientMapOfLE (hanti h) (x j) = x i}

namespace CosetChainLimit

section Basic

variable {G : Type*} [Group G] {Γ : ℕ → Subgroup G} {hanti : Antitone Γ}

/-- Definitional unfolding of `MulAction.CosetChainLimit`. -/
theorem cosetChainLimit_def (Γ : ℕ → Subgroup G) (hanti : Antitone Γ) :
    CosetChainLimit Γ hanti = {x : ∀ ℓ : ℕ, G ⧸ Γ ℓ //
      ∀ ⦃i j : ℕ⦄ (h : i ≤ j), Subgroup.quotientMapOfLE (hanti h) (x j) = x i} := rfl

@[ext]
theorem ext {x y : CosetChainLimit Γ hanti} (h : ∀ ℓ : ℕ, x.1 ℓ = y.1 ℓ) : x = y :=
  Subtype.ext (funext h)

/-- Canonical coordinate projection `X_∞ → G ⧸ Γ ℓ`. -/
@[expose] def proj (ℓ : ℕ) (x : CosetChainLimit Γ hanti) : G ⧸ Γ ℓ := x.1 ℓ

theorem proj_def (ℓ : ℕ) (x : CosetChainLimit Γ hanti) : proj ℓ x = x.1 ℓ := rfl

theorem proj_apply (ℓ : ℕ) (x : CosetChainLimit Γ hanti) : proj ℓ x = x.1 ℓ := rfl

theorem quotientMapOfLE_proj {i j : ℕ} (h : i ≤ j) (x : CosetChainLimit Γ hanti) :
    Subgroup.quotientMapOfLE (hanti h) (proj j x) = proj i x := x.2 h

/-- Basepoint `x_∞ = (1 · Γ_ℓ)` in `CosetChainLimit Γ hanti`. -/
@[expose] def basepoint (Γ : ℕ → Subgroup G) (hanti : Antitone Γ) : CosetChainLimit Γ hanti :=
  ⟨fun _ ↦ (1 : G), fun _ _ _ ↦ rfl⟩

@[simp, grind =]
theorem proj_basepoint (ℓ : ℕ) : proj ℓ (basepoint Γ hanti) = ((1 : G) : G ⧸ Γ ℓ) := rfl

instance instInhabited : Inhabited (CosetChainLimit Γ hanti) := ⟨basepoint Γ hanti⟩

instance instMulAction : MulAction G (CosetChainLimit Γ hanti) where
  smul g x := ⟨fun ℓ ↦ g • x.1 ℓ, fun i j h ↦ by
    obtain ⟨a, ha⟩ := QuotientGroup.mk_surjective (x.1 j)
    have hproj := x.2 h
    dsimp only
    rw [← ha] at hproj ⊢
    exact congrArg (g • ·) hproj⟩
  one_smul x := ext fun ℓ ↦ one_smul G (x.1 ℓ)
  mul_smul g₁ g₂ x := ext fun ℓ ↦ mul_smul g₁ g₂ (x.1 ℓ)

@[simp, grind =]
theorem proj_smul (ℓ : ℕ) (g : G) (x : CosetChainLimit Γ hanti) :
    proj ℓ (g • x) = g • proj ℓ x := rfl

/-- Left translation of `basepoint` by `g : G` sends `ℓ` to `(g : G ⧸ Γ ℓ)`. -/
theorem proj_smul_basepoint (ℓ : ℕ) (g : G) :
    proj ℓ (g • basepoint Γ hanti) = (g : G ⧸ Γ ℓ) := by
  change ((g * 1 : G) : G ⧸ Γ ℓ) = (g : G ⧸ Γ ℓ)
  rw [mul_one]

/-- Every projection `proj ℓ : CosetChainLimit Γ hanti → G ⧸ Γ ℓ` is surjective. -/
theorem proj_surjective (ℓ : ℕ) : Function.Surjective (proj ℓ (Γ := Γ) (hanti := hanti)) := by
  intro q
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
  exact ⟨g • basepoint Γ hanti, proj_smul_basepoint ℓ g⟩

/-- Canonical product uniform structure on `CosetChainLimit Γ hanti` induced from discrete level
quotients `G ⧸ Γ ℓ`. -/
noncomputable instance instUniformSpace : UniformSpace (CosetChainLimit Γ hanti) :=
  @UniformSpace.comap _ _ Subtype.val (@Pi.uniformSpace ℕ (fun ℓ ↦ G ⧸ Γ ℓ) (fun _ ↦ ⊥))

private lemma isClosed_threads :
    @IsClosed (∀ ℓ : ℕ, G ⧸ Γ ℓ)
      (@Pi.topologicalSpace ℕ (fun ℓ ↦ G ⧸ Γ ℓ) (fun _ ↦ ⊥))
      {x : ∀ ℓ : ℕ, G ⧸ Γ ℓ |
        ∀ ⦃i j : ℕ⦄ (h : i ≤ j), Subgroup.quotientMapOfLE (hanti h) (x j) = x i} := by
  let _ : ∀ ℓ : ℕ, TopologicalSpace (G ⧸ Γ ℓ) := fun _ ↦ ⊥
  have _ : ∀ ℓ : ℕ, DiscreteTopology (G ⧸ Γ ℓ) := fun _ ↦ ⟨rfl⟩
  have heq : {x : ∀ ℓ : ℕ, G ⧸ Γ ℓ |
      ∀ ⦃i j : ℕ⦄ (h : i ≤ j), Subgroup.quotientMapOfLE (hanti h) (x j) = x i} =
      ⋂ (i : ℕ) (j : ℕ) (h : i ≤ j),
        {x : ∀ ℓ : ℕ, G ⧸ Γ ℓ | Subgroup.quotientMapOfLE (hanti h) (x j) = x i} := by
    ext x
    simp
  rw [heq]
  exact isClosed_iInter fun i ↦ isClosed_iInter fun j ↦ isClosed_iInter fun _ ↦
    isClosed_eq (continuous_of_discreteTopology.comp (continuous_apply j)) (continuous_apply i)

private lemma isClosedEmbedding_val :
    @IsClosedEmbedding (CosetChainLimit Γ hanti) (∀ ℓ : ℕ, G ⧸ Γ ℓ)
      (instUniformSpace (Γ := Γ) (hanti := hanti)).toTopologicalSpace
      (@Pi.topologicalSpace ℕ (fun ℓ ↦ G ⧸ Γ ℓ) (fun _ ↦ ⊥))
      Subtype.val := by
  let _ : ∀ ℓ : ℕ, TopologicalSpace (G ⧸ Γ ℓ) := fun _ ↦ ⊥
  exact IsClosedEmbedding.subtypeVal (isClosed_threads (Γ := Γ) (hanti := hanti))

instance instCompactSpace [∀ ℓ, (Γ ℓ).FiniteIndex] : CompactSpace (CosetChainLimit Γ hanti) := by
  let _ : ∀ ℓ : ℕ, TopologicalSpace (G ⧸ Γ ℓ) := fun _ ↦ ⊥
  have _ : ∀ ℓ : ℕ, Finite (G ⧸ Γ ℓ) := fun _ ↦ Subgroup.finite_quotient_of_finiteIndex
  have _ : ∀ ℓ : ℕ, CompactSpace (G ⧸ Γ ℓ) := fun _ ↦ Finite.compactSpace
  exact (isClosedEmbedding_val (Γ := Γ) (hanti := hanti)).compactSpace

instance instT2Space : T2Space (CosetChainLimit Γ hanti) := by
  let _ : ∀ ℓ : ℕ, TopologicalSpace (G ⧸ Γ ℓ) := fun _ ↦ ⊥
  have _ : ∀ ℓ : ℕ, DiscreteTopology (G ⧸ Γ ℓ) := fun _ ↦ ⟨rfl⟩
  have _ : ∀ ℓ : ℕ, T2Space (G ⧸ Γ ℓ) := fun _ ↦ DiscreteTopology.toT2Space
  exact (isClosedEmbedding_val (Γ := Γ) (hanti := hanti)).isEmbedding.t2Space

instance instTotallyDisconnectedSpace : TotallyDisconnectedSpace (CosetChainLimit Γ hanti) := by
  let _ : ∀ ℓ : ℕ, TopologicalSpace (G ⧸ Γ ℓ) := fun _ ↦ ⊥
  have _ : ∀ ℓ : ℕ, DiscreteTopology (G ⧸ Γ ℓ) := fun _ ↦ ⟨rfl⟩
  have _ : ∀ ℓ : ℕ, TotallyDisconnectedSpace (G ⧸ Γ ℓ) := fun _ ↦ inferInstance
  exact (isClosedEmbedding_val (Γ := Γ) (hanti := hanti)).isEmbedding.isTotallyDisconnected_range.mp
    (isTotallyDisconnected_of_totallyDisconnectedSpace _)

instance instSecondCountableTopology [∀ ℓ, (Γ ℓ).FiniteIndex] :
    SecondCountableTopology (CosetChainLimit Γ hanti) := by
  let _ : ∀ ℓ : ℕ, TopologicalSpace (G ⧸ Γ ℓ) := fun _ ↦ ⊥
  have _ : ∀ ℓ : ℕ, Finite (G ⧸ Γ ℓ) := fun _ ↦ Subgroup.finite_quotient_of_finiteIndex
  have _ : ∀ ℓ : ℕ, DiscreteTopology (G ⧸ Γ ℓ) := fun _ ↦ ⟨rfl⟩
  have _ : ∀ ℓ : ℕ, SecondCountableTopology (G ⧸ Γ ℓ) := fun _ ↦ Finite.toSecondCountableTopology
  exact (isClosedEmbedding_val (Γ := Γ) (hanti := hanti)).isEmbedding.secondCountableTopology

instance instContinuousConstSMul : ContinuousConstSMul G (CosetChainLimit Γ hanti) := by
  refine ⟨fun g ↦ ?_⟩
  let _ : ∀ ℓ : ℕ, TopologicalSpace (G ⧸ Γ ℓ) := fun _ ↦ ⊥
  have _ : ∀ ℓ : ℕ, DiscreteTopology (G ⧸ Γ ℓ) := fun _ ↦ ⟨rfl⟩
  exact (isClosedEmbedding_val (Γ := Γ) (hanti := hanti)).continuous_iff.mpr
    (continuous_pi fun ℓ ↦ continuous_of_discreteTopology.comp
      ((continuous_apply ℓ).comp (isClosedEmbedding_val (Γ := Γ) (hanti := hanti)).continuous))

/-- Fiber `{x | proj ℓ x = q}` of the `ℓ`-th projection is clopen in `CosetChainLimit Γ hanti`. -/
theorem isClopen_proj_eq (ℓ : ℕ) (q : G ⧸ Γ ℓ) :
    IsClopen {x : CosetChainLimit Γ hanti | proj ℓ x = q} := by
  let _ : ∀ k : ℕ, TopologicalSpace (G ⧸ Γ k) := fun _ ↦ ⊥
  have _ : ∀ k : ℕ, DiscreteTopology (G ⧸ Γ k) := fun _ ↦ ⟨rfl⟩
  have hcont : Continuous (proj ℓ (Γ := Γ) (hanti := hanti)) :=
    (continuous_apply ℓ).comp (isClosedEmbedding_val (Γ := Γ) (hanti := hanti)).continuous
  exact (isClopen_discrete {q}).preimage hcont

/-- Every open neighborhood of `x : CosetChainLimit Γ hanti` contains a single-level cylinder
`{y | proj ℓ y = proj ℓ x}`. -/
theorem exists_proj_eq_subset_of_mem_nhds {x : CosetChainLimit Γ hanti}
    {U : Set (CosetChainLimit Γ hanti)} (hU : U ∈ 𝓝 x) :
    ∃ ℓ : ℕ, {y : CosetChainLimit Γ hanti | proj ℓ y = proj ℓ x} ⊆ U := by
  let _ : ∀ k : ℕ, TopologicalSpace (G ⧸ (Γ k)) := fun _ ↦ ⊥
  have hU' : U ∈ @nhds (CosetChainLimit Γ hanti)
      (TopologicalSpace.induced Subtype.val Pi.topologicalSpace) x := hU
  rw [nhds_induced, Filter.mem_comap] at hU'
  obtain ⟨W, hW_nhd, hW_sub⟩ := hU'
  obtain ⟨V, hVW, hV_open, hxV⟩ := mem_nhds_iff.mp hW_nhd
  obtain ⟨F, u, hu, hFu⟩ := isOpen_pi_iff.mp hV_open x.1 hxV
  let ℓ : ℕ := F.sup id
  refine ⟨ℓ, fun y hy ↦ hW_sub (hVW (hFu ?_))⟩
  intro i hi
  have hi_le : i ≤ ℓ := Finset.le_sup (f := id) hi
  have hyeq : y.1 i = x.1 i := by
    rw [← y.2 hi_le, ← x.2 hi_le]
    exact congrArg (Subgroup.quotientMapOfLE (hanti hi_le)) hy
  change y.1 i ∈ u i
  rw [hyeq]
  exact (hu i hi).2

/-- The uniformity on `CosetChainLimit Γ hanti` has a basis of level equivalence relations
`{(x, y) | proj ℓ x = proj ℓ y}`. -/
theorem mem_uniformity_iff_exists_proj_eq
    {S : Set (CosetChainLimit Γ hanti × CosetChainLimit Γ hanti)} :
    S ∈ 𝓤 (CosetChainLimit Γ hanti) ↔
      ∃ ℓ : ℕ, {p : CosetChainLimit Γ hanti × CosetChainLimit Γ hanti |
        proj ℓ p.1 = proj ℓ p.2} ⊆ S := by
  classical
  let _ : ∀ k : ℕ, UniformSpace (G ⧸ Γ k) := fun _ ↦ ⊥
  have _ : ∀ k : ℕ, DiscreteUniformity (G ⧸ Γ k) := fun _ ↦ ⟨rfl⟩
  constructor
  · intro hS
    change S ∈ Filter.comap (fun p : CosetChainLimit Γ hanti × CosetChainLimit Γ hanti ↦
      (p.1.1, p.2.1)) (𝓤 (∀ ℓ : ℕ, G ⧸ Γ ℓ)) at hS
    rw [Filter.mem_comap] at hS
    obtain ⟨W, hW, hWS⟩ := hS
    rw [Pi.uniformity, Filter.mem_iInf] at hW
    obtain ⟨F, hF_fin, V, hV, rfl⟩ := hW
    let ℓ : ℕ := hF_fin.toFinset.sup id
    refine ⟨ℓ, fun ⟨x, y⟩ hxy ↦ hWS ?_⟩
    rw [Set.mem_preimage, Set.mem_iInter]
    rintro ⟨i, hi⟩
    have hi_le : i ≤ ℓ := Finset.le_sup (f := id) (hF_fin.mem_toFinset.mpr hi)
    have hxi : x.1 i = y.1 i := by
      rw [← x.2 hi_le, ← y.2 hi_le]
      exact congrArg (Subgroup.quotientMapOfLE (hanti hi_le)) hxy
    have hVi := hV ⟨i, hi⟩
    rw [Filter.mem_comap] at hVi
    obtain ⟨T, hT, hTV⟩ := hVi
    exact hTV (show (x.1 i, y.1 i) ∈ T from hxi ▸ refl_mem_uniformity hT)
  · rintro ⟨ℓ, hℓ⟩
    refine Filter.mem_of_superset ?_ hℓ
    have hmem : {p : (∀ k, G ⧸ Γ k) × (∀ k, G ⧸ Γ k) | p.1 ℓ = p.2 ℓ} ∈
        𝓤 (∀ k, G ⧸ Γ k) := by
      rw [Pi.uniformity]
      refine Filter.mem_iInf_of_mem ℓ ?_
      rw [Filter.mem_comap]
      refine ⟨Set.diagonal (G ⧸ Γ ℓ), ?_, fun p hp ↦ hp⟩
      rw [DiscreteUniformity.eq_principal_setRelId]
      exact Filter.mem_principal_self _
    change {p : CosetChainLimit Γ hanti × CosetChainLimit Γ hanti | proj ℓ p.1 = proj ℓ p.2} ∈
      Filter.comap (fun p : CosetChainLimit Γ hanti × CosetChainLimit Γ hanti ↦
        (p.1.1, p.2.1)) (𝓤 (∀ k : ℕ, G ⧸ Γ k))
    exact Filter.preimage_mem_comap hmem

/-- `G ↷ CosetChainLimit Γ hanti` is minimal (even without finiteness of indices). -/
instance instIsMinimal : IsMinimal G (CosetChainLimit Γ hanti) := by
  refine ⟨fun x ↦ ?_⟩
  rw [dense_iff_inter_open]
  intro U hU_open ⟨y, hyU⟩
  obtain ⟨ℓ, hℓ⟩ := exists_proj_eq_subset_of_mem_nhds (hU_open.mem_nhds hyU)
  obtain ⟨a, ha⟩ := QuotientGroup.mk_surjective (proj ℓ x)
  obtain ⟨b, hb⟩ := QuotientGroup.mk_surjective (proj ℓ y)
  have hmem : (b * a⁻¹) • x ∈ U := by
    refine hℓ ?_
    change proj ℓ ((b * a⁻¹) • x) = proj ℓ y
    rw [proj_smul, ← ha, ← hb]
    change (((b * a⁻¹) * a : G) : G ⧸ Γ ℓ) = (b : G ⧸ Γ ℓ)
    rw [inv_mul_cancel_right]
  exact ⟨(b * a⁻¹) • x, hmem, b * a⁻¹, rfl⟩

/-- `G ↷ CosetChainLimit Γ hanti` is uniformly equicontinuous. -/
instance instIsUniformEquicontinuous : IsUniformEquicontinuous G (CosetChainLimit Γ hanti) := by
  rw [isUniformEquicontinuous_iff_entourage]
  intro S hS
  obtain ⟨ℓ, hℓ⟩ := mem_uniformity_iff_exists_proj_eq.mp hS
  refine ⟨{p : CosetChainLimit Γ hanti × CosetChainLimit Γ hanti | proj ℓ p.1 = proj ℓ p.2},
    mem_uniformity_iff_exists_proj_eq.mpr ⟨ℓ, Subset.rfl⟩, fun x y hxy g ↦ ?_⟩
  refine hℓ ?_
  change proj ℓ (g • x) = proj ℓ (g • y)
  rw [proj_smul, proj_smul, hxy]

/-- The `ℓ`-th canonical clopen cylinder `U_ℓ = {x | proj ℓ x = ((1 : G) : G ⧸ Γ ℓ)}` around
`basepoint`. -/
@[expose] def basisCylinder (Γ : ℕ → Subgroup G) (hanti : Antitone Γ) (ℓ : ℕ) :
    Clopens (CosetChainLimit Γ hanti) :=
  ⟨{x : CosetChainLimit Γ hanti | proj ℓ x = ((1 : G) : G ⧸ Γ ℓ)},
    isClopen_proj_eq ℓ ((1 : G) : G ⧸ Γ ℓ)⟩

@[simp, grind =]
theorem mem_basisCylinder_iff (ℓ : ℕ) (x : CosetChainLimit Γ hanti) :
    x ∈ basisCylinder Γ hanti ℓ ↔ proj ℓ x = ((1 : G) : G ⧸ Γ ℓ) := Iff.rfl

theorem basepoint_mem_basisCylinder (ℓ : ℕ) :
    basepoint Γ hanti ∈ basisCylinder Γ hanti ℓ := rfl

theorem basisCylinder_antitone : Antitone (basisCylinder Γ hanti) := by
  intro i j hij x hx
  rw [mem_basisCylinder_iff] at hx ⊢
  rw [← quotientMapOfLE_proj hij x, hx]
  rfl

theorem iInter_basisCylinder_eq_singleton :
    (⋂ ℓ : ℕ, (basisCylinder Γ hanti ℓ : Set (CosetChainLimit Γ hanti))) = {basepoint Γ hanti} := by
  ext x
  simp only [Set.mem_iInter, SetLike.mem_coe, mem_basisCylinder_iff, Set.mem_singleton_iff,
    CosetChainLimit.ext_iff]
  rfl

/-- Each canonical cylinder `basisCylinder Γ hanti ℓ` is adapted to
`G ↷ CosetChainLimit Γ hanti`. -/
theorem isAdapted_basisCylinder (ℓ : ℕ) :
    IsAdapted G (basisCylinder Γ hanti ℓ : Set (CosetChainLimit Γ hanti)) := by
  refine (isAdapted_iff G _).mpr ⟨⟨basepoint Γ hanti, basepoint_mem_basisCylinder ℓ⟩,
    (basisCylinder Γ hanti ℓ).isClopen, fun g ⟨y, hy1, hy2⟩ ↦ ?_⟩
  rw [Set.mem_smul_set_iff_inv_smul_mem] at hy1
  change proj ℓ (g⁻¹ • y) = ((1 : G) : G ⧸ Γ ℓ) at hy1
  change proj ℓ y = ((1 : G) : G ⧸ Γ ℓ) at hy2
  rw [proj_smul, hy2] at hy1
  have hg_one : (g : G ⧸ Γ ℓ) = ((1 : G) : G ⧸ Γ ℓ) := by
    have := congrArg (g • ·) hy1
    simpa [smul_smul] using this.symm
  have hg_mem : g ∈ Γ ℓ := by
    rw [QuotientGroup.eq, mul_one, Subgroup.inv_mem_iff] at hg_one
    exact hg_one
  ext z
  rw [Set.mem_smul_set_iff_inv_smul_mem]
  change proj ℓ (g⁻¹ • z) = ((1 : G) : G ⧸ Γ ℓ) ↔ proj ℓ z = ((1 : G) : G ⧸ Γ ℓ)
  rw [proj_smul]
  have hginv : (g⁻¹ : G) ∈ Γ ℓ := (Γ ℓ).inv_mem hg_mem
  constructor
  · intro hz
    have := congrArg (g • ·) hz
    rw [smul_smul, mul_inv_cancel, one_smul] at this
    exact this.trans (QuotientGroup.eq.mpr (by simpa using hg_mem))
  · intro hz
    rw [hz]
    exact QuotientGroup.eq.mpr (by simpa using hginv)

/-- The stabilizer of `basisCylinder Γ hanti ℓ` in `G` is exactly `Γ ℓ`. -/
@[simp]
theorem stabilizer_basisCylinder (ℓ : ℕ) :
    stabilizer G (basisCylinder Γ hanti ℓ : Set (CosetChainLimit Γ hanti)) = Γ ℓ := by
  ext g
  rw [(isAdapted_basisCylinder (Γ := Γ) (hanti := hanti) ℓ).mem_stabilizer_iff]
  constructor
  · rintro ⟨y, hy1, hy2⟩
    rw [Set.mem_smul_set_iff_inv_smul_mem] at hy1
    change proj ℓ (g⁻¹ • y) = ((1 : G) : G ⧸ Γ ℓ) at hy1
    change proj ℓ y = ((1 : G) : G ⧸ Γ ℓ) at hy2
    rw [proj_smul, hy2] at hy1
    have hg_one : (g : G ⧸ Γ ℓ) = ((1 : G) : G ⧸ Γ ℓ) := by
      have := congrArg (g • ·) hy1
      simpa [smul_smul] using this.symm
    rw [QuotientGroup.eq, mul_one, Subgroup.inv_mem_iff] at hg_one
    exact hg_one
  · intro hg
    refine ⟨basepoint Γ hanti, ?_, basepoint_mem_basisCylinder ℓ⟩
    rw [Set.mem_smul_set_iff_inv_smul_mem]
    change proj ℓ (g⁻¹ • basepoint Γ hanti) = ((1 : G) : G ⧸ Γ ℓ)
    rw [proj_smul_basepoint]
    exact QuotientGroup.eq.mpr (by simpa using (Γ ℓ).inv_mem hg)

/-- The canonical `AdaptedBasis` at `basepoint` on `CosetChainLimit Γ hanti`. -/
def adaptedBasis (Γ : ℕ → Subgroup G) (hanti : Antitone Γ) :
    AdaptedBasis G (CosetChainLimit Γ hanti) (basepoint Γ hanti) where
  sets := basisCylinder Γ hanti
  antitone' := basisCylinder_antitone
  mem' := basepoint_mem_basisCylinder
  isAdapted' := isAdapted_basisCylinder
  iInter_eq_singleton' := iInter_basisCylinder_eq_singleton

@[simp]
theorem stabilizerChain_adaptedBasis (Γ : ℕ → Subgroup G) (hanti : Antitone Γ) (ℓ : ℕ) :
    (adaptedBasis Γ hanti).stabilizerChain ℓ = Γ ℓ :=
  stabilizer_basisCylinder ℓ

end Basic

end CosetChainLimit

end CosetChainLimit

/-! ### Section 3: Profinite Completion $\widehat{\Gamma}_\infty$ (`CoreChainLimit`) -/

section CoreChainLimit

private lemma core_antitone {G : Type*} [Group G] {Γ : ℕ → Subgroup G} (hanti : Antitone Γ) :
    Antitone (fun ℓ ↦ (Γ ℓ).normalCore) :=
  fun _ _ h ↦ Subgroup.normalCore_mono (hanti h)

/-- The profinite completion $\widehat{\Gamma}_\infty = \varprojlim (G \mathbin{⧸} C_\ell)$
associated to an antitone subgroup chain `Γ : ℕ → Subgroup G`, where
$C_\ell = \mathrm{core}_G(\Gamma_\ell)$. -/
@[expose] def CoreChainLimit {G : Type*} [Group G] (Γ : ℕ → Subgroup G)
    (hanti : Antitone Γ) : Type _ :=
  {g : ∀ ℓ : ℕ, G ⧸ (Γ ℓ).normalCore //
    ∀ ⦃i j : ℕ⦄ (h : i ≤ j),
      QuotientGroup.map (Γ j).normalCore (Γ i).normalCore (.id G)
        (fun _ hx ↦ Subgroup.normalCore_mono (hanti h) hx) (g j) = g i}

namespace CoreChainLimit

variable {G : Type*} [Group G] {Γ : ℕ → Subgroup G} {hanti : Antitone Γ}

/-- Definitional unfolding of `MulAction.CoreChainLimit`. -/
theorem coreChainLimit_def (Γ : ℕ → Subgroup G) (hanti : Antitone Γ) :
    CoreChainLimit Γ hanti = {g : ∀ ℓ : ℕ, G ⧸ (Γ ℓ).normalCore //
      ∀ ⦃i j : ℕ⦄ (h : i ≤ j),
        QuotientGroup.map (Γ j).normalCore (Γ i).normalCore (.id G)
          (fun _ hx ↦ Subgroup.normalCore_mono (hanti h) hx) (g j) = g i} := rfl

@[ext]
theorem ext {x y : CoreChainLimit Γ hanti} (h : ∀ ℓ : ℕ, x.1 ℓ = y.1 ℓ) : x = y :=
  Subtype.ext (funext h)

/-- Coordinate projection `CoreChainLimit Γ hanti → G ⧸ (Γ ℓ).normalCore`. -/
@[expose] def projVal (ℓ : ℕ) (x : CoreChainLimit Γ hanti) : G ⧸ (Γ ℓ).normalCore := x.1 ℓ

@[simp, grind =]
theorem projVal_apply (ℓ : ℕ) (x : CoreChainLimit Γ hanti) : projVal ℓ x = x.1 ℓ := rfl

instance instGroup : Group (CoreChainLimit Γ hanti) where
  one := ⟨fun _ ↦ 1, fun _ _ _ ↦ map_one _⟩
  mul x y := ⟨fun ℓ ↦ x.1 ℓ * y.1 ℓ, fun i j h ↦ by rw [map_mul, x.2 h, y.2 h]⟩
  inv x := ⟨fun ℓ ↦ (x.1 ℓ)⁻¹, fun i j h ↦ by rw [map_inv, x.2 h]⟩
  mul_assoc _ _ _ := ext fun _ ↦ mul_assoc _ _ _
  one_mul _ := ext fun _ ↦ one_mul _
  mul_one _ := ext fun _ ↦ mul_one _
  inv_mul_cancel _ := ext fun _ ↦ inv_mul_cancel _

@[simp]
theorem one_apply (ℓ : ℕ) : (1 : CoreChainLimit Γ hanti).1 ℓ = 1 := rfl

@[simp, grind =]
theorem mul_apply (x y : CoreChainLimit Γ hanti) (ℓ : ℕ) :
    (x * y).1 ℓ = x.1 ℓ * y.1 ℓ := rfl

@[simp, grind =]
theorem inv_apply (x : CoreChainLimit Γ hanti) (ℓ : ℕ) :
    (x⁻¹).1 ℓ = (x.1 ℓ)⁻¹ := rfl

/-- Coordinate projection homomorphism `CoreChainLimit Γ hanti →* G ⧸ (Γ ℓ).normalCore`. -/
@[expose] def proj (ℓ : ℕ) : CoreChainLimit Γ hanti →* G ⧸ (Γ ℓ).normalCore where
  toFun x := x.1 ℓ
  map_one' := rfl
  map_mul' _ _ := rfl

@[simp, grind =]
theorem proj_apply (ℓ : ℕ) (x : CoreChainLimit Γ hanti) : proj ℓ x = x.1 ℓ := rfl

/-- Canonical homomorphism `G →* CoreChainLimit Γ hanti`. -/
@[expose] def toCoreChainLimit (Γ : ℕ → Subgroup G) (hanti : Antitone Γ) :
    G →* CoreChainLimit Γ hanti where
  toFun g := ⟨fun ℓ ↦ (g : G ⧸ (Γ ℓ).normalCore), fun _ _ _ ↦ rfl⟩
  map_one' := ext fun _ ↦ rfl
  map_mul' _ _ := ext fun _ ↦ rfl

@[simp, grind =]
theorem toCoreChainLimit_apply (g : G) (ℓ : ℕ) :
    (toCoreChainLimit Γ hanti g).1 ℓ = (g : G ⧸ (Γ ℓ).normalCore) := rfl

theorem proj_surjective (ℓ : ℕ) : Function.Surjective (proj ℓ (Γ := Γ) (hanti := hanti)) := by
  intro q
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
  exact ⟨toCoreChainLimit Γ hanti g, rfl⟩

/-- Subspace product topology on `CoreChainLimit Γ hanti` from discrete finite quotients
`G ⧸ (Γ ℓ).normalCore`. -/
noncomputable instance instTopologicalSpace : TopologicalSpace (CoreChainLimit Γ hanti) :=
  TopologicalSpace.induced Subtype.val
    (@Pi.topologicalSpace ℕ (fun ℓ ↦ G ⧸ (Γ ℓ).normalCore) (fun _ ↦ ⊥))

private lemma isClosed_threads :
    @IsClosed (∀ ℓ : ℕ, G ⧸ (Γ ℓ).normalCore)
      (@Pi.topologicalSpace ℕ (fun ℓ ↦ G ⧸ (Γ ℓ).normalCore) (fun _ ↦ ⊥))
      {g : ∀ ℓ : ℕ, G ⧸ (Γ ℓ).normalCore |
        ∀ ⦃i j : ℕ⦄ (h : i ≤ j),
          QuotientGroup.map (Γ j).normalCore (Γ i).normalCore (.id G)
            (fun _ hx ↦ Subgroup.normalCore_mono (hanti h) hx) (g j) = g i} := by
  let _ : ∀ ℓ : ℕ, TopologicalSpace (G ⧸ (Γ ℓ).normalCore) := fun _ ↦ ⊥
  have _ : ∀ ℓ : ℕ, DiscreteTopology (G ⧸ (Γ ℓ).normalCore) := fun _ ↦ ⟨rfl⟩
  have heq : {g : ∀ ℓ : ℕ, G ⧸ (Γ ℓ).normalCore |
      ∀ ⦃i j : ℕ⦄ (h : i ≤ j),
        QuotientGroup.map (Γ j).normalCore (Γ i).normalCore (.id G)
          (fun _ hx ↦ Subgroup.normalCore_mono (hanti h) hx) (g j) = g i} =
      ⋂ (i : ℕ) (j : ℕ) (h : i ≤ j),
        {g : ∀ ℓ : ℕ, G ⧸ (Γ ℓ).normalCore |
          QuotientGroup.map (Γ j).normalCore (Γ i).normalCore (.id G)
            (fun _ hx ↦ Subgroup.normalCore_mono (hanti h) hx) (g j) = g i} := by
    ext x
    simp
  rw [heq]
  exact isClosed_iInter fun i ↦ isClosed_iInter fun j ↦ isClosed_iInter fun _ ↦
    isClosed_eq (continuous_of_discreteTopology.comp (continuous_apply j)) (continuous_apply i)

private lemma isClosedEmbedding_val :
    @IsClosedEmbedding (CoreChainLimit Γ hanti) (∀ ℓ : ℕ, G ⧸ (Γ ℓ).normalCore)
      (instTopologicalSpace (Γ := Γ) (hanti := hanti))
      (@Pi.topologicalSpace ℕ (fun ℓ ↦ G ⧸ (Γ ℓ).normalCore) (fun _ ↦ ⊥))
      Subtype.val := by
  let _ : ∀ ℓ : ℕ, TopologicalSpace (G ⧸ (Γ ℓ).normalCore) := fun _ ↦ ⊥
  exact IsClosedEmbedding.subtypeVal (isClosed_threads (Γ := Γ) (hanti := hanti))

instance instCompactSpace [∀ ℓ, (Γ ℓ).FiniteIndex] : CompactSpace (CoreChainLimit Γ hanti) := by
  let _ : ∀ ℓ : ℕ, TopologicalSpace (G ⧸ (Γ ℓ).normalCore) := fun _ ↦ ⊥
  have _ : ∀ ℓ : ℕ, Finite (G ⧸ (Γ ℓ).normalCore) := fun _ ↦
    Subgroup.finite_quotient_of_finiteIndex
  have _ : ∀ ℓ : ℕ, CompactSpace (G ⧸ (Γ ℓ).normalCore) := fun _ ↦ Finite.compactSpace
  exact (isClosedEmbedding_val (Γ := Γ) (hanti := hanti)).compactSpace

instance instT2Space : T2Space (CoreChainLimit Γ hanti) := by
  let _ : ∀ ℓ : ℕ, TopologicalSpace (G ⧸ (Γ ℓ).normalCore) := fun _ ↦ ⊥
  have _ : ∀ ℓ : ℕ, DiscreteTopology (G ⧸ (Γ ℓ).normalCore) := fun _ ↦ ⟨rfl⟩
  have _ : ∀ ℓ : ℕ, T2Space (G ⧸ (Γ ℓ).normalCore) := fun _ ↦ DiscreteTopology.toT2Space
  exact (isClosedEmbedding_val (Γ := Γ) (hanti := hanti)).isEmbedding.t2Space

instance instTotallyDisconnectedSpace : TotallyDisconnectedSpace (CoreChainLimit Γ hanti) := by
  let _ : ∀ ℓ : ℕ, TopologicalSpace (G ⧸ (Γ ℓ).normalCore) := fun _ ↦ ⊥
  have _ : ∀ ℓ : ℕ, DiscreteTopology (G ⧸ (Γ ℓ).normalCore) := fun _ ↦ ⟨rfl⟩
  have _ : ∀ ℓ : ℕ, TotallyDisconnectedSpace (G ⧸ (Γ ℓ).normalCore) := fun _ ↦ inferInstance
  exact (isClosedEmbedding_val (Γ := Γ) (hanti := hanti)).isEmbedding.isTotallyDisconnected_range.mp
    (isTotallyDisconnected_of_totallyDisconnectedSpace _)

instance instSecondCountableTopology [∀ ℓ, (Γ ℓ).FiniteIndex] :
    SecondCountableTopology (CoreChainLimit Γ hanti) := by
  let _ : ∀ ℓ : ℕ, TopologicalSpace (G ⧸ (Γ ℓ).normalCore) := fun _ ↦ ⊥
  have _ : ∀ ℓ : ℕ, Finite (G ⧸ (Γ ℓ).normalCore) := fun _ ↦
    Subgroup.finite_quotient_of_finiteIndex
  have _ : ∀ ℓ : ℕ, DiscreteTopology (G ⧸ (Γ ℓ).normalCore) := fun _ ↦ ⟨rfl⟩
  have _ : ∀ ℓ : ℕ, SecondCountableTopology (G ⧸ (Γ ℓ).normalCore) := fun _ ↦
    Finite.toSecondCountableTopology
  exact (isClosedEmbedding_val (Γ := Γ) (hanti := hanti)).isEmbedding.secondCountableTopology

instance instIsTopologicalGroup : IsTopologicalGroup (CoreChainLimit Γ hanti) := by
  let _ : ∀ ℓ : ℕ, TopologicalSpace (G ⧸ (Γ ℓ).normalCore) := fun _ ↦ ⊥
  have _ : ∀ ℓ : ℕ, DiscreteTopology (G ⧸ (Γ ℓ).normalCore) := fun _ ↦ ⟨rfl⟩
  have _ : ∀ ℓ : ℕ, IsTopologicalGroup (G ⧸ (Γ ℓ).normalCore) := fun _ ↦
    isTopologicalGroup_of_discreteTopology
  let φ : CoreChainLimit Γ hanti →* ∀ ℓ : ℕ, G ⧸ (Γ ℓ).normalCore :=
    { toFun := Subtype.val
      map_one' := rfl
      map_mul' := fun _ _ ↦ rfl }
  exact (isClosedEmbedding_val (Γ := Γ) (hanti := hanti)).isInducing.isTopologicalGroup φ

theorem exists_proj_eq_subset_of_mem_nhds {x : CoreChainLimit Γ hanti}
    {U : Set (CoreChainLimit Γ hanti)} (hU : U ∈ 𝓝 x) :
    ∃ ℓ : ℕ, {y : CoreChainLimit Γ hanti | proj ℓ y = proj ℓ x} ⊆ U := by
  let _ : ∀ k : ℕ, TopologicalSpace (G ⧸ (Γ k).normalCore) := fun _ ↦ ⊥
  have hU' : U ∈ @nhds (CoreChainLimit Γ hanti)
      (TopologicalSpace.induced Subtype.val Pi.topologicalSpace) x := hU
  rw [nhds_induced, Filter.mem_comap] at hU'
  obtain ⟨W, hW_nhd, hW_sub⟩ := hU'
  obtain ⟨V, hVW, hV_open, hxV⟩ := mem_nhds_iff.mp hW_nhd
  obtain ⟨F, u, hu, hFu⟩ := isOpen_pi_iff.mp hV_open x.1 hxV
  let ℓ : ℕ := F.sup id
  refine ⟨ℓ, fun y hy ↦ hW_sub (hVW (hFu ?_))⟩
  intro i hi
  have hi_le : i ≤ ℓ := Finset.le_sup (f := id) hi
  have hyeq : y.1 i = x.1 i := by
    rw [← y.2 hi_le, ← x.2 hi_le]
    exact congrArg _ hy
  change y.1 i ∈ u i
  rw [hyeq]
  exact (hu i hi).2

/-- `toCoreChainLimit : G →* CoreChainLimit Γ hanti` has dense range. -/
theorem denseRange_toCoreChainLimit :
    DenseRange (toCoreChainLimit Γ hanti) := by
  rw [DenseRange, dense_iff_inter_open]
  intro U hU_open ⟨x, hxU⟩
  obtain ⟨ℓ, hℓ⟩ := exists_proj_eq_subset_of_mem_nhds (hU_open.mem_nhds hxU)
  obtain ⟨g, hg⟩ := QuotientGroup.mk_surjective (proj ℓ x)
  refine ⟨toCoreChainLimit Γ hanti g, hℓ ?_, g, rfl⟩
  change (g : G ⧸ (Γ ℓ).normalCore) = proj ℓ x
  exact hg

/-- Action of `G ⧸ H.normalCore` on the left coset space `G ⧸ H`. -/
@[expose] def quotientCoreSMul (H : Subgroup G) : G ⧸ H.normalCore → G ⧸ H → G ⧸ H :=
  fun x y ↦ Quotient.liftOn₂' x y (fun a b : G ↦ ((a * b : G) : G ⧸ H)) <| by
    intro a₁ b₁ a₂ b₂ ha hb
    change QuotientGroup.leftRel H.normalCore a₁ a₂ at ha
    change QuotientGroup.leftRel H b₁ b₂ at hb
    rw [QuotientGroup.leftRel_apply] at ha hb
    apply Quotient.sound'
    rw [QuotientGroup.leftRel_apply]
    have heq : (a₁ * b₁)⁻¹ * (a₂ * b₂) =
        (b₁⁻¹ * (a₁⁻¹ * a₂) * b₁) * (b₁⁻¹ * b₂) := by group
    rw [heq]
    exact H.mul_mem (H.normalCore_le (Subgroup.Normal.conj_mem' inferInstance _ ha b₁)) hb

@[simp, grind =]
theorem quotientCoreSMul_mk (H : Subgroup G) (a b : G) :
    quotientCoreSMul H (a : G ⧸ H.normalCore) (b : G ⧸ H) = ((a * b : G) : G ⧸ H) := rfl

/-- Continuous profinite action of `CoreChainLimit Γ hanti` on `CosetChainLimit Γ hanti`. -/
instance instMulActionCosetChainLimit :
    MulAction (CoreChainLimit Γ hanti) (CosetChainLimit Γ hanti) where
  smul g x := ⟨fun ℓ ↦ quotientCoreSMul (Γ ℓ) (g.1 ℓ) (x.1 ℓ), fun i j h ↦ by
    obtain ⟨a, ha⟩ := QuotientGroup.mk_surjective (g.1 j)
    obtain ⟨b, hb⟩ := QuotientGroup.mk_surjective (x.1 j)
    have hgi : QuotientGroup.map (Γ j).normalCore (Γ i).normalCore (.id G)
        (fun _ hx ↦ Subgroup.normalCore_mono (hanti h) hx) (g.1 j) = g.1 i := g.2 h
    have hxi : Subgroup.quotientMapOfLE (hanti h) (x.1 j) = x.1 i := x.2 h
    change Subgroup.quotientMapOfLE (hanti h) (quotientCoreSMul (Γ j) (g.1 j) (x.1 j)) =
      quotientCoreSMul (Γ i) (g.1 i) (x.1 i)
    rw [← ha] at hgi ⊢
    rw [← hb] at hxi ⊢
    rw [← hgi, ← hxi]
    rfl⟩
  one_smul x := CosetChainLimit.ext fun ℓ ↦ by
    obtain ⟨b, hb⟩ := QuotientGroup.mk_surjective (x.1 ℓ)
    change quotientCoreSMul (Γ ℓ) (1 : G ⧸ (Γ ℓ).normalCore) (x.1 ℓ) = x.1 ℓ
    rw [← QuotientGroup.mk_one, ← hb, quotientCoreSMul_mk, one_mul]
  mul_smul g₁ g₂ x := CosetChainLimit.ext fun ℓ ↦ by
    obtain ⟨a₁, ha₁⟩ := QuotientGroup.mk_surjective (g₁.1 ℓ)
    obtain ⟨a₂, ha₂⟩ := QuotientGroup.mk_surjective (g₂.1 ℓ)
    obtain ⟨b, hb⟩ := QuotientGroup.mk_surjective (x.1 ℓ)
    change quotientCoreSMul (Γ ℓ) (g₁.1 ℓ * g₂.1 ℓ) (x.1 ℓ) =
      quotientCoreSMul (Γ ℓ) (g₁.1 ℓ) (quotientCoreSMul (Γ ℓ) (g₂.1 ℓ) (x.1 ℓ))
    rw [← ha₁, ← ha₂, ← hb, ← QuotientGroup.mk_mul]
    simp only [quotientCoreSMul_mk, mul_assoc]

@[simp, grind =]
theorem proj_smul_coset (ℓ : ℕ) (g : CoreChainLimit Γ hanti) (x : CosetChainLimit Γ hanti) :
    CosetChainLimit.proj ℓ (g • x) = quotientCoreSMul (Γ ℓ) (g.1 ℓ) (CosetChainLimit.proj ℓ x) :=
  rfl

@[simp, grind =]
theorem toCoreChainLimit_smul (g : G) (x : CosetChainLimit Γ hanti) :
    toCoreChainLimit Γ hanti g • x = g • x := by
  ext ℓ
  obtain ⟨b, hb⟩ := QuotientGroup.mk_surjective (x.1 ℓ)
  change quotientCoreSMul (Γ ℓ) ((g : G ⧸ (Γ ℓ).normalCore)) (x.1 ℓ) = g • x.1 ℓ
  rw [← hb]
  rfl

/-- Joint continuity of `CoreChainLimit Γ hanti ↷ CosetChainLimit Γ hanti`. -/
instance instContinuousSMulCosetChainLimit :
    ContinuousSMul (CoreChainLimit Γ hanti) (CosetChainLimit Γ hanti) where
  continuous_smul := by
    let _ : ∀ ℓ : ℕ, TopologicalSpace (G ⧸ Γ ℓ) := fun _ ↦ ⊥
    have _ : ∀ ℓ : ℕ, DiscreteTopology (G ⧸ Γ ℓ) := fun _ ↦ ⟨rfl⟩
    let _ : ∀ ℓ : ℕ, TopologicalSpace (G ⧸ (Γ ℓ).normalCore) := fun _ ↦ ⊥
    have _ : ∀ ℓ : ℕ, DiscreteTopology (G ⧸ (Γ ℓ).normalCore) := fun _ ↦ ⟨rfl⟩
    refine (CosetChainLimit.isClosedEmbedding_val (Γ := Γ) (hanti := hanti)).continuous_iff.mpr ?_
    refine continuous_pi fun ℓ ↦ ?_
    change Continuous (fun p : CoreChainLimit Γ hanti × CosetChainLimit Γ hanti ↦
      quotientCoreSMul (Γ ℓ) (p.1.1 ℓ) (p.2.1 ℓ))
    have hfst : Continuous (fun p : CoreChainLimit Γ hanti × CosetChainLimit Γ hanti ↦ p.1.1 ℓ) :=
      (continuous_apply ℓ).comp
        ((CoreChainLimit.isClosedEmbedding_val (Γ := Γ) (hanti := hanti)).continuous.comp
          continuous_fst)
    have hsnd : Continuous (fun p : CoreChainLimit Γ hanti × CosetChainLimit Γ hanti ↦ p.2.1 ℓ) :=
      (continuous_apply ℓ).comp
        ((CosetChainLimit.isClosedEmbedding_val (Γ := Γ) (hanti := hanti)).continuous.comp
          continuous_snd)
    exact (continuous_of_discreteTopology
      (f := fun q : (G ⧸ (Γ ℓ).normalCore) × (G ⧸ Γ ℓ) ↦
        quotientCoreSMul (Γ ℓ) q.1 q.2)).comp (hfst.prodMk hsnd)

/-- The action of `CoreChainLimit Γ hanti` on `CosetChainLimit Γ hanti` is faithful. -/
instance instFaithfulSMulCosetChainLimit :
    FaithfulSMul (CoreChainLimit Γ hanti) (CosetChainLimit Γ hanti) where
  eq_of_smul_eq_smul {g₁ g₂} h := by
    ext ℓ
    have h₁ : (g₂⁻¹ * g₁).1 ℓ = 1 := by
      obtain ⟨a, ha⟩ := QuotientGroup.mk_surjective ((g₂⁻¹ * g₁).1 ℓ)
      rw [← ha]
      refine (QuotientGroup.eq_one_iff a).mpr ?_
      rw [Subgroup.normalCore_eq_ker, MonoidHom.mem_ker]
      ext q
      obtain ⟨b, rfl⟩ := QuotientGroup.mk_surjective q
      obtain ⟨y, hy⟩ := CosetChainLimit.proj_surjective (Γ := Γ) (hanti := hanti) ℓ (b : G ⧸ Γ ℓ)
      have hgy : (g₂⁻¹ * g₁) • y = y := by
        rw [mul_smul, h y, inv_smul_smul]
      have hℓ := congrArg (CosetChainLimit.proj ℓ) hgy
      rw [proj_smul_coset, hy, ← ha] at hℓ
      exact hℓ
    rw [mul_apply, inv_apply] at h₁
    exact (inv_mul_eq_one.mp h₁).symm

/-- The discriminant subgroup `stabilizer (CoreChainLimit Γ hanti) basepoint` consists of the
coherent threads `(g_ℓ)` with `g_ℓ ∈ Γ_ℓ / C_ℓ` at every level `ℓ`. -/
theorem mem_stabilizer_basepoint_iff (g : CoreChainLimit Γ hanti) :
    g ∈ stabilizer (CoreChainLimit Γ hanti) (CosetChainLimit.basepoint Γ hanti) ↔
      ∀ ℓ : ℕ, g.1 ℓ ∈ (Γ ℓ).map (QuotientGroup.mk' (Γ ℓ).normalCore) := by
  rw [MulAction.mem_stabilizer_iff, CosetChainLimit.ext_iff]
  refine forall_congr' fun ℓ ↦ ?_
  obtain ⟨a, ha⟩ := QuotientGroup.mk_surjective (g.1 ℓ)
  change quotientCoreSMul (Γ ℓ) (g.1 ℓ) ((1 : G) : G ⧸ Γ ℓ) = ((1 : G) : G ⧸ Γ ℓ) ↔
    g.1 ℓ ∈ (Γ ℓ).map (QuotientGroup.mk' (Γ ℓ).normalCore)
  rw [← ha]
  change ((a * 1 : G) : G ⧸ Γ ℓ) = ((1 : G) : G ⧸ Γ ℓ) ↔ _
  rw [mul_one, QuotientGroup.eq, mul_one, Subgroup.inv_mem_iff, Subgroup.mem_map]
  constructor
  · intro haΓ
    exact ⟨a, haΓ, rfl⟩
  · rintro ⟨b, hbΓ, hba⟩
    have hdiff : b⁻¹ * a ∈ (Γ ℓ).normalCore := QuotientGroup.eq.mp hba
    have hmem : b * (b⁻¹ * a) ∈ Γ ℓ := (Γ ℓ).mul_mem hbΓ ((Γ ℓ).normalCore_le hdiff)
    simpa using hmem

end CoreChainLimit

end CoreChainLimit

/-! ### Section 4: Algebraic Model & Fundamental Isomorphism Theorems -/

section CodingModel

variable {G X : Type*} [Group G] [UniformSpace X] [CompactSpace X] [T2Space X]
  [MulAction G X] [IsMinimal G X] [IsUniformEquicontinuous G X]

private noncomputable def codingCoord {x : X} (b : AdaptedBasis G X x) (ℓ : ℕ) (y : X) :
    G ⧸ b.stabilizerChain ℓ := by
  classical
  have hy : y ∈ ⋃ g : G, g • (b.sets ℓ : Set X) :=
    (b.isAdapted ℓ).iUnion_smul_eq_univ.symm ▸ Set.mem_univ y
  let g : G := Classical.choose (Set.mem_iUnion.mp hy)
  exact (g : G ⧸ b.stabilizerChain ℓ)

omit [CompactSpace X] [T2Space X] [IsUniformEquicontinuous G X] in
private lemma codingCoord_eq_of_mem {x : X} (b : AdaptedBasis G X x) (ℓ : ℕ) {g : G} {y : X}
    (hy : y ∈ g • (b.sets ℓ : Set X)) : codingCoord b ℓ y = (g : G ⧸ b.stabilizerChain ℓ) := by
  classical
  have hy_un : y ∈ ⋃ h : G, h • (b.sets ℓ : Set X) := Set.mem_iUnion.mpr ⟨g, hy⟩
  let h : G := Classical.choose (Set.mem_iUnion.mp hy_un)
  have hh : y ∈ h • (b.sets ℓ : Set X) := Classical.choose_spec (Set.mem_iUnion.mp hy_un)
  change (h : G ⧸ b.stabilizerChain ℓ) = (g : G ⧸ b.stabilizerChain ℓ)
  rw [QuotientGroup.eq]
  change h⁻¹ * g ∈ stabilizer G (b.sets ℓ : Set X)
  rw [← (b.isAdapted ℓ).smul_eq_smul_iff]
  rcases (b.isAdapted ℓ).disjoint_or_eq h g with heq | hdisj
  · exact heq
  · exact False.elim (hdisj.notMem_of_mem_left hh hy)

omit [CompactSpace X] [T2Space X] [IsUniformEquicontinuous G X] in
private lemma codingCoord_compat {x : X} (b : AdaptedBasis G X x) {i j : ℕ} (hij : i ≤ j) (y : X) :
    Subgroup.quotientMapOfLE (b.stabilizerChain_antitone hij) (codingCoord b j y) =
      codingCoord b i y := by
  classical
  have hy : y ∈ ⋃ g : G, g • (b.sets j : Set X) :=
    (b.isAdapted j).iUnion_smul_eq_univ.symm ▸ Set.mem_univ y
  obtain ⟨g, hg⟩ := Set.mem_iUnion.mp hy
  rw [codingCoord_eq_of_mem b j hg]
  have hgi : y ∈ g • (b.sets i : Set X) := Set.smul_set_mono (b.antitone hij) hg
  rw [codingCoord_eq_of_mem b i hgi]
  rfl

/-- Coding homeomorphism: any adapted neighborhood basis `b` at `x : X` for a minimal uniformly
equicontinuous action induces an equivariant homeomorphism from `X` onto the algebraic Cantor
model `CosetChainLimit b.stabilizerChain b.stabilizerChain_antitone`, sending `x` to
`CosetChainLimit.basepoint`. -/
noncomputable def AdaptedBasis.codingHomeomorph {x : X} (b : AdaptedBasis G X x) :
    X ≃ₜ CosetChainLimit b.stabilizerChain b.stabilizerChain_antitone := by
  let f : X → CosetChainLimit b.stabilizerChain b.stabilizerChain_antitone :=
    fun y ↦ ⟨fun ℓ ↦ codingCoord b ℓ y, fun _ _ h ↦ codingCoord_compat b h y⟩
  have hf_cont : Continuous f := by
    let _ : ∀ ℓ : ℕ, TopologicalSpace (G ⧸ b.stabilizerChain ℓ) := fun _ ↦ ⊥
    refine (CosetChainLimit.isClosedEmbedding_val (Γ := b.stabilizerChain)
      (hanti := b.stabilizerChain_antitone)).continuous_iff.mpr (continuous_pi fun ℓ ↦ ?_)
    rw [continuous_iff_continuousAt]
    intro y
    have hy : y ∈ ⋃ g : G, g • (b.sets ℓ : Set X) :=
      (b.isAdapted ℓ).iUnion_smul_eq_univ.symm ▸ Set.mem_univ y
    obtain ⟨g, hg⟩ := Set.mem_iUnion.mp hy
    have hcont_const : ContinuousConstSMul G X := inferInstance
    have hpre : g • (b.sets ℓ : Set X) = (fun z : X ↦ g⁻¹ • z) ⁻¹' (b.sets ℓ : Set X) := by
      ext z
      simp [Set.mem_smul_set_iff_inv_smul_mem]
    have hopen : IsOpen (g • (b.sets ℓ : Set X)) :=
      hpre ▸ (b.isAdapted ℓ).isOpen.preimage (continuous_const_smul g⁻¹)
    refine ContinuousAt.congr (f := fun _ ↦ codingCoord b ℓ y) continuousAt_const ?_
    filter_upwards [hopen.mem_nhds hg] with z hz
    change codingCoord b ℓ y = codingCoord b ℓ z
    rw [codingCoord_eq_of_mem b ℓ hz, codingCoord_eq_of_mem b ℓ hg]
  have hf_inj : Injective f := by
    intro y₁ y₂ hy
    by_contra hne
    let V : Set (X × X) := {(y₁, y₂)}ᶜ
    have hV : V ∈ 𝓤 X := by
      rw [← nhdsSet_diagonal_eq_uniformity (α := X)]
      refine isClosed_singleton.isOpen_compl.mem_nhdsSet.mpr ?_
      rintro ⟨a, b⟩ hab hEq
      rw [Set.mem_diagonal_iff] at hab
      rw [Set.mem_singleton_iff, Prod.mk.injEq] at hEq
      exact hne (hEq.1.symm.trans (hab.trans hEq.2))
    have hyV : (y₁, y₂) ∉ V := fun h ↦ h rfl
    obtain ⟨E, hE, hEV⟩ :=
      (isUniformEquicontinuous_iff_entourage (M := G) (X := X)).mp ‹_› V hV
    obtain ⟨W, hW, hW_symm, hWW⟩ := comp_symm_mem_uniformity_sets hE
    obtain ⟨ℓ, hℓ⟩ := b.mem_nhds_of_iInter_eq_singleton (SetRel.ball_mem_nhds x hW)
    have hcoord : codingCoord b ℓ y₁ = codingCoord b ℓ y₂ := congrArg (fun z ↦ z.1 ℓ) hy
    have hy₁ : y₁ ∈ ⋃ g : G, g • (b.sets ℓ : Set X) :=
      (b.isAdapted ℓ).iUnion_smul_eq_univ.symm ▸ Set.mem_univ y₁
    have hy₂ : y₂ ∈ ⋃ g : G, g • (b.sets ℓ : Set X) :=
      (b.isAdapted ℓ).iUnion_smul_eq_univ.symm ▸ Set.mem_univ y₂
    obtain ⟨g₁, hg₁⟩ := Set.mem_iUnion.mp hy₁
    obtain ⟨g₂, hg₂⟩ := Set.mem_iUnion.mp hy₂
    rw [codingCoord_eq_of_mem b ℓ hg₁, codingCoord_eq_of_mem b ℓ hg₂, QuotientGroup.eq] at hcoord
    change g₁⁻¹ * g₂ ∈ stabilizer G (b.sets ℓ : Set X) at hcoord
    rw [← (b.isAdapted ℓ).smul_eq_smul_iff] at hcoord
    have hg₂' : y₂ ∈ g₁ • (b.sets ℓ : Set X) := hcoord ▸ hg₂
    rw [Set.mem_smul_set_iff_inv_smul_mem] at hg₁ hg₂'
    have _ : SetRel.IsSymm W := hW_symm
    have h_in_E : (g₁⁻¹ • y₁, g₁⁻¹ • y₂) ∈ E :=
      hWW (SetRel.prodMk_mem_comp (hℓ hg₁) (SetRel.symm W (hℓ hg₂')))
    have h_in_V : (g₁ • (g₁⁻¹ • y₁), g₁ • (g₁⁻¹ • y₂)) ∈ V := hEV h_in_E g₁
    rw [smul_inv_smul, smul_inv_smul] at h_in_V
    exact hyV h_in_V
  have hf_eq : ∀ (g : G) (y : X), f (g • y) = g • f y := by
    intro g y
    ext ℓ
    have hy : y ∈ ⋃ h : G, h • (b.sets ℓ : Set X) :=
      (b.isAdapted ℓ).iUnion_smul_eq_univ.symm ▸ Set.mem_univ y
    obtain ⟨h, hh⟩ := Set.mem_iUnion.mp hy
    have hgy : g • y ∈ (g * h) • (b.sets ℓ : Set X) := by
      rw [mul_smul]
      exact Set.smul_mem_smul_set hh
    change codingCoord b ℓ (g • y) = g • codingCoord b ℓ y
    rw [codingCoord_eq_of_mem b ℓ hgy, codingCoord_eq_of_mem b ℓ hh]
    rfl
  have hf_x : f x = CosetChainLimit.basepoint b.stabilizerChain b.stabilizerChain_antitone := by
    ext ℓ
    change codingCoord b ℓ x = ((1 : G) : G ⧸ b.stabilizerChain ℓ)
    exact codingCoord_eq_of_mem b ℓ (by simpa [one_smul] using b.mem ℓ)
  have hf_surj : Surjective f := by
    have hcl : IsClosed (Set.range f) := (isCompact_range hf_cont).isClosed
    have horb : Set.range (fun g : G ↦ g • CosetChainLimit.basepoint b.stabilizerChain
        b.stabilizerChain_antitone) ⊆ Set.range f := by
      rintro _ ⟨g, rfl⟩
      exact ⟨g • x, by rw [hf_eq, hf_x]⟩
    have hdense : Dense (Set.range (fun g : G ↦ g • CosetChainLimit.basepoint b.stabilizerChain
        b.stabilizerChain_antitone)) :=
      MulAction.dense_orbit G
        (CosetChainLimit.basepoint b.stabilizerChain b.stabilizerChain_antitone)
    rw [← Set.range_eq_univ]
    exact Set.eq_univ_of_subset (closure_minimal horb hcl) hdense.closure_eq
  exact Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f ⟨hf_inj, hf_surj⟩) hf_cont

@[simp, grind =]
theorem AdaptedBasis.codingHomeomorph_basepoint {x : X} (b : AdaptedBasis G X x) :
    b.codingHomeomorph x =
      CosetChainLimit.basepoint b.stabilizerChain b.stabilizerChain_antitone := by
  ext ℓ
  change codingCoord b ℓ x = ((1 : G) : G ⧸ b.stabilizerChain ℓ)
  exact codingCoord_eq_of_mem b ℓ (by simpa [one_smul] using b.mem ℓ)

@[simp, grind =]
theorem AdaptedBasis.codingHomeomorph_smul {x : X} (b : AdaptedBasis G X x) (g : G) (y : X) :
    b.codingHomeomorph (g • y) = g • b.codingHomeomorph y := by
  ext ℓ
  have hy : y ∈ ⋃ h : G, h • (b.sets ℓ : Set X) :=
    (b.isAdapted ℓ).iUnion_smul_eq_univ.symm ▸ Set.mem_univ y
  obtain ⟨h, hh⟩ := Set.mem_iUnion.mp hy
  have hgy : g • y ∈ (g * h) • (b.sets ℓ : Set X) := by
    rw [mul_smul]
    exact Set.smul_mem_smul_set hh
  change codingCoord b ℓ (g • y) = g • codingCoord b ℓ y
  rw [codingCoord_eq_of_mem b ℓ hgy, codingCoord_eq_of_mem b ℓ hh]
  rfl

/-- Algebraic model theorem: `(X, G)` is isomorphic to the algebraic Cantor model
`(CosetChainLimit b.stabilizerChain, G)`. -/
theorem AdaptedBasis.areIsomorphic_cosetChainLimit {x : X} (b : AdaptedBasis G X x) :
    AreIsomorphic G X G (CosetChainLimit b.stabilizerChain b.stabilizerChain_antitone) :=
  (areIsomorphic_iff _ _ _ _).mpr ⟨b.codingHomeomorph, MulEquiv.refl G, b.codingHomeomorph_smul⟩

end CodingModel

section CoreEllis

/-- Algebraic-model form of the fundamental isomorphism theorem: `CoreChainLimit Γ hanti` is
topologically isomorphic to the Ellis enveloping group `EllisSemigroup G (CosetChainLimit Γ hanti)`,
identifying their actions on `CosetChainLimit Γ hanti`. -/
noncomputable def CoreChainLimit.ellisSemigroupContinuousMulEquiv {G : Type*} [Group G]
    (Γ : ℕ → Subgroup G) (hanti : Antitone Γ) [∀ ℓ, (Γ ℓ).FiniteIndex] :
    CoreChainLimit Γ hanti ≃ₜ* EllisSemigroup G (CosetChainLimit Γ hanti) := by
  let X := CosetChainLimit Γ hanti
  let actMap : CoreChainLimit Γ hanti → (X → X) := fun g x ↦ g • x
  have hact_cont : Continuous actMap :=
    continuous_pi fun x ↦ continuous_smul.comp (continuous_id.prodMk continuous_const)
  have hmem : ∀ g : CoreChainLimit Γ hanti, actMap g ∈ ellisSemigroupSet G X := by
    intro g
    rw [ellisSemigroupSet_def]
    have hsub : (CoreChainLimit.toCoreChainLimit Γ hanti) ⁻¹' {h | actMap h ∈ closure
        (Set.range fun a : G ↦ (a • · : X → X))} = Set.univ := by
      ext a
      simp only [Set.mem_preimage, Set.mem_univ, iff_true, Set.mem_ofPred_eq]
      refine subset_closure ⟨a, funext fun x ↦ ?_⟩
      exact (CoreChainLimit.toCoreChainLimit_smul a x).symm
    have hcl : IsClosed {h : CoreChainLimit Γ hanti |
        actMap h ∈ closure (Set.range fun a : G ↦ (a • · : X → X))} :=
      isClosed_closure.preimage hact_cont
    have hrange_sub : Set.range (CoreChainLimit.toCoreChainLimit Γ hanti) ⊆
        {h | actMap h ∈ closure (Set.range fun a : G ↦ (a • · : X → X))} := by
      rintro _ ⟨a, rfl⟩
      exact (Set.ext_iff.mp hsub a).mpr (Set.mem_univ a)
    have h_univ := closure_minimal hrange_sub hcl
    exact ((CoreChainLimit.denseRange_toCoreChainLimit (Γ := Γ) (hanti := hanti)).closure_eq ▸
      h_univ) (Set.mem_univ g)
  let toFun : CoreChainLimit Γ hanti → EllisSemigroup G X := fun g ↦ ⟨actMap g, hmem g⟩
  have hcont : Continuous toFun :=
    EllisSemigroup.isClosedEmbedding_coe.continuous_iff.mpr hact_cont
  have hinj : Injective toFun := by
    intro g₁ g₂ h
    exact eq_of_smul_eq_smul (α := X) fun x ↦ congrArg (fun p : EllisSemigroup G X ↦ p x) h
  have hsurj : Surjective toFun := by
    have hcl : IsClosed (Set.range toFun) := (isCompact_range hcont).isClosed
    have hrng : Set.range (EllisSemigroup.toEllisSemigroup : G → EllisSemigroup G X) ⊆
        Set.range toFun := by
      rintro _ ⟨a, rfl⟩
      refine ⟨CoreChainLimit.toCoreChainLimit Γ hanti a, DFunLike.coe_injective (funext fun x ↦ ?_)⟩
      exact CoreChainLimit.toCoreChainLimit_smul a x
    rw [← Set.range_eq_univ]
    exact Set.eq_univ_of_subset (closure_minimal hrng hcl)
      EllisSemigroup.denseRange_toEllisSemigroup.closure_eq
  let homeo : CoreChainLimit Γ hanti ≃ₜ EllisSemigroup G X :=
    Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective toFun ⟨hinj, hsurj⟩) hcont
  refine
    { toEquiv := homeo.toEquiv
      map_mul' := fun g₁ g₂ ↦ DFunLike.coe_injective (funext fun x ↦ mul_smul g₁ g₂ x)
      continuous_toFun := homeo.continuous
      continuous_invFun := homeo.symm.continuous }

theorem CoreChainLimit.ellisSemigroupContinuousMulEquiv_smul {G : Type*} [Group G]
    (Γ : ℕ → Subgroup G) (hanti : Antitone Γ) [∀ ℓ, (Γ ℓ).FiniteIndex]
    (g : CoreChainLimit Γ hanti) (x : CosetChainLimit Γ hanti) :
    CoreChainLimit.ellisSemigroupContinuousMulEquiv Γ hanti g • x = g • x := by rfl

end CoreEllis

section FundamentalIso

variable {G X : Type*} [Group G] [UniformSpace X] [CompactSpace X] [T2Space X]
  [MulAction G X] [IsMinimal G X] [IsUniformEquicontinuous G X]

/-- Fundamental isomorphism theorem: for any minimal uniformly equicontinuous group action on a
compact Hausdorff space with adapted basis `b` at `x : X`, there is a topological group isomorphism
`EllisSemigroup G X ≃ₜ* CoreChainLimit b.stabilizerChain ...` conjugating the enveloping action on
`X` to the profinite action on `CosetChainLimit`, and mapping the discriminant
`stabilizer (EllisSemigroup G X) x` onto `stabilizer (CoreChainLimit ...) basepoint`. -/
noncomputable def AdaptedBasis.ellisSemigroupContinuousMulEquiv {x : X} (b : AdaptedBasis G X x) :
    EllisSemigroup G X ≃ₜ* CoreChainLimit b.stabilizerChain b.stabilizerChain_antitone :=
  (AreIsomorphic.ellisSemigroupContinuousMulEquiv b.codingHomeomorph (MulEquiv.refl G)
    b.codingHomeomorph_smul).trans
    (CoreChainLimit.ellisSemigroupContinuousMulEquiv b.stabilizerChain
      b.stabilizerChain_antitone).symm

@[simp, grind =]
theorem AdaptedBasis.ellisSemigroupContinuousMulEquiv_smul {x : X} (b : AdaptedBasis G X x)
    (p : EllisSemigroup G X) (y : X) :
    b.ellisSemigroupContinuousMulEquiv p • b.codingHomeomorph y = b.codingHomeomorph (p • y) := by
  have heq : CoreChainLimit.ellisSemigroupContinuousMulEquiv b.stabilizerChain
      b.stabilizerChain_antitone (b.ellisSemigroupContinuousMulEquiv p) =
      AreIsomorphic.ellisSemigroupContinuousMulEquiv b.codingHomeomorph (MulEquiv.refl G)
        b.codingHomeomorph_smul p :=
    (CoreChainLimit.ellisSemigroupContinuousMulEquiv b.stabilizerChain
      b.stabilizerChain_antitone).apply_symm_apply _
  have h1 : CoreChainLimit.ellisSemigroupContinuousMulEquiv b.stabilizerChain
      b.stabilizerChain_antitone (b.ellisSemigroupContinuousMulEquiv p) • b.codingHomeomorph y =
      b.ellisSemigroupContinuousMulEquiv p • b.codingHomeomorph y := rfl
  rw [← h1, heq]
  exact AreIsomorphic.ellisSemigroupContinuousMulEquiv_smul b.codingHomeomorph (MulEquiv.refl G)
    b.codingHomeomorph_smul p y

/-- Under `AdaptedBasis.ellisSemigroupContinuousMulEquiv b`, the discriminant
`stabilizer (EllisSemigroup G X) x` maps onto the inverse-limit discriminant
`stabilizer (CoreChainLimit ...) basepoint`. -/
theorem AdaptedBasis.map_stabilizer_ellisSemigroupContinuousMulEquiv {x : X}
    (b : AdaptedBasis G X x) :
    (stabilizer (EllisSemigroup G X) x).map
        b.ellisSemigroupContinuousMulEquiv.toMulEquiv.toMonoidHom =
      stabilizer (CoreChainLimit b.stabilizerChain b.stabilizerChain_antitone)
        (CosetChainLimit.basepoint b.stabilizerChain b.stabilizerChain_antitone) := by
  ext g
  simp only [Subgroup.mem_map, MulEquiv.coe_toMonoidHom, MulAction.mem_stabilizer_iff]
  constructor
  · rintro ⟨p, hp, rfl⟩
    rw [← b.codingHomeomorph_basepoint]
    change b.ellisSemigroupContinuousMulEquiv p • b.codingHomeomorph x = b.codingHomeomorph x
    rw [b.ellisSemigroupContinuousMulEquiv_smul, hp]
  · intro hg
    refine ⟨b.ellisSemigroupContinuousMulEquiv.symm g, ?_,
      b.ellisSemigroupContinuousMulEquiv.apply_symm_apply g⟩
    apply b.codingHomeomorph.injective
    rw [← b.ellisSemigroupContinuousMulEquiv_smul,
      b.ellisSemigroupContinuousMulEquiv.apply_symm_apply, b.codingHomeomorph_basepoint]
    exact hg

/-- For a minimal equicontinuous action on a first-countable compact Hausdorff totally disconnected
space, `EllisSemigroup G X` is second-countable (hence separable and metrizable). -/
theorem EllisSemigroup.secondCountableTopology_of_firstCountable [TotallyDisconnectedSpace X]
    [FirstCountableTopology X] :
    SecondCountableTopology (EllisSemigroup G X) := by
  have heq : IsEquicontinuous G X :=
    (isEquicontinuous_iff_isUniformEquicontinuous (M := G) (X := X)).mpr ‹_›
  by_cases hne : Nonempty X
  · obtain ⟨x⟩ := hne
    obtain ⟨b, _⟩ := exists_adaptedBasis (G := G) (X := X) x
    exact b.ellisSemigroupContinuousMulEquiv.toHomeomorph.secondCountableTopology
  · rw [not_nonempty_iff] at hne
    have : Subsingleton (EllisSemigroup G X) := ⟨fun p q ↦ by ext x; exact hne.elim x⟩
    infer_instance

end FundamentalIso

end PaperLib.MulAction

/-! ### Section 5: Positive and Negative Algebraic-Model Witnesses -/

namespace PaperLib.Dynamics

/-- Positive `[Nontrivial]` algebraic-model witness: the dyadic odometer `Multiplicative ℤ ↷
(ℕ → Bool)` has a strictly decreasing adapted basis whose enveloping group `EllisSemigroup` is
topologically isomorphic to `CoreChainLimit` and second-countable. -/
private theorem odometer_algebraicModel_witness :
    ∃ (G X : Type) (_ : Group G) (_ : Nontrivial G) (_ : UniformSpace X)
      (_ : CompactSpace X) (_ : T2Space X) (_ : TotallyDisconnectedSpace X)
      (_ : FirstCountableTopology X) (_ : Nontrivial X)
      (instA : MulAction G X) (_ : @MulAction.IsMinimal G X _ _ instA)
      (_ : @MulAction.IsUniformEquicontinuous G X _ instA.toSMul)
      (x : X) (b : @PaperLib.MulAction.AdaptedBasis G X _ instA.toSMul x),
      StrictAnti b.sets ∧
        Nonempty (@MulAction.EllisSemigroup G X _ instA.toSMul ≃ₜ*
          @PaperLib.MulAction.CoreChainLimit G _ b.stabilizerChain b.stabilizerChain_antitone) ∧
        @SecondCountableTopology (@MulAction.EllisSemigroup G X _ instA.toSMul) _ := by
  let instMul := odometerMulAction
  have hmin := isMinimal_odometerMulAction
  have hueq := isUniformEquicontinuous_odometerMulAction
  have heq : @MulAction.IsEquicontinuous (Multiplicative ℤ) (ℕ → Bool) _ instMul.toSMul :=
    (@MulAction.isEquicontinuous_iff_isUniformEquicontinuous (Multiplicative ℤ) (ℕ → Bool) _
      instMul.toSMul _).mpr hueq
  have hno : ¬ IsOpen ({(fun _ : ℕ ↦ false)} : Set (ℕ → Bool)) :=
    TopologicalSpace.not_isOpen_singleton_nat_bool _
  obtain ⟨b, _, hb_strict⟩ :=
    @PaperLib.MulAction.exists_strictAnti_adaptedBasis (Multiplicative ℤ) (ℕ → Bool) _ _ _ _ _ _
      instMul heq (fun _ ↦ false) hno
  let _ := instMul
  have h2nd : SecondCountableTopology (MulAction.EllisSemigroup (Multiplicative ℤ) (ℕ → Bool)) :=
    PaperLib.MulAction.EllisSemigroup.secondCountableTopology_of_firstCountable
  exact ⟨Multiplicative ℤ, ℕ → Bool, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance, instMul, hmin, hueq,
    (fun _ ↦ false), b, hb_strict, ⟨b.ellisSemigroupContinuousMulEquiv⟩, h2nd⟩

/-- Negative `[Nontrivial]` separation witness: a finite trivial action `Multiplicative (ZMod 2)
↷ Bool` has trivial enveloping group (`Subsingleton (EllisSemigroup ...)`). -/
private theorem trivialAction_subsingleton_ellisSemigroup_witness :
    ∃ (G X : Type) (_ : Group G) (_ : Nontrivial G) (_ : UniformSpace X)
      (_ : CompactSpace X) (_ : T2Space X) (_ : Nontrivial X)
      (instA : MulAction G X),
      @MulAction.IsUniformEquicontinuous G X _ instA.toSMul ∧
      ¬ @MulAction.IsMinimal G X _ _ instA ∧
      Subsingleton (@MulAction.EllisSemigroup G X _ instA.toSMul) := by
  let instMul : MulAction (Multiplicative (ZMod 2)) Bool :=
    { smul _ x := x
      one_smul _ := rfl
      mul_smul _ _ _ := rfl }
  have hcont : @ContinuousConstSMul (Multiplicative (ZMod 2)) Bool _ instMul.toSMul :=
    ⟨fun _ ↦ continuous_id⟩
  have hueq : @MulAction.IsUniformEquicontinuous (Multiplicative (ZMod 2)) Bool _
      instMul.toSMul := by
    let _ := instMul
    rw [MulAction.isUniformEquicontinuous_iff_entourage]
    exact fun V hV ↦ ⟨V, hV, fun _ _ hxy _ ↦ hxy⟩
  have hnotmin : ¬ @MulAction.IsMinimal (Multiplicative (ZMod 2)) Bool _ _ instMul := by
    intro hmin
    have horb : @MulAction.orbit (Multiplicative (ZMod 2)) Bool instMul.toSMul false = {false} := by
      ext y
      simp only [Set.mem_singleton_iff]
      constructor
      · rintro ⟨g, rfl⟩; rfl
      · rintro rfl; exact ⟨1, rfl⟩
    have hdense := (@MulAction.dense_orbit (Multiplicative (ZMod 2)) Bool _ _ instMul hmin false)
    rw [horb] at hdense
    have hclo : closure ({false} : Set Bool) = Set.univ := hdense.closure_eq
    rw [isClosed_singleton.closure_eq] at hclo
    have htrue : true ∈ ({false} : Set Bool) := hclo.symm ▸ Set.mem_univ true
    exact Bool.false_ne_true (Set.mem_singleton_iff.mp htrue).symm
  have hsub : Subsingleton (@MulAction.EllisSemigroup (Multiplicative (ZMod 2)) Bool _
      instMul.toSMul) := by
    let _ := instMul
    refine ⟨fun p q ↦ ?_⟩
    ext y
    have hp := @MulAction.EllisSemigroup.coe_mem_ellisSemigroupSet (Multiplicative (ZMod 2)) Bool
      _ instMul.toSMul p
    have hq := @MulAction.EllisSemigroup.coe_mem_ellisSemigroupSet (Multiplicative (ZMod 2)) Bool
      _ instMul.toSMul q
    have hrng : (Set.range fun g : Multiplicative (ZMod 2) ↦ (fun x : Bool ↦ x)) ⊆ {id} := by
      rintro _ ⟨_, rfl⟩
      rfl
    have hcl : (MulAction.ellisSemigroupSet (Multiplicative (ZMod 2)) Bool) ⊆ {id} :=
      closure_minimal hrng isClosed_singleton
    have hp_id : (p : Bool → Bool) = id := Set.mem_singleton_iff.mp (hcl hp)
    have hq_id : (q : Bool → Bool) = id := Set.mem_singleton_iff.mp (hcl hq)
    rw [hp_id, hq_id]
  exact ⟨Multiplicative (ZMod 2), Bool, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, instMul, hueq, hnotmin, hsub⟩

end PaperLib.Dynamics
