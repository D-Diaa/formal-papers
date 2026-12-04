module

public import TauCeti.Algebra.Group.NormalizerQuotient.Basic
public import TauCeti.Geometry.Lie.Subgroup.Torus
public import TauCeti.Topology.Algebra.Group.Connected
public import TauCeti.Topology.Algebra.Group.ContinuousAut.Basic

import PaperLib.Topology.Circle.MapDegree
import TauCeti.Algebra.Group.NormalizerQuotient.Surjective
import TauCeti.Geometry.Lie.Subgroup.Embedded
import TauCeti.Geometry.Lie.Subgroup.Torus.Conjugacy
import TauCeti.Topology.Algebra.Group.Subgroup

/-!
# Torus Normalizers, Subgroup Extensions, and Component Epimorphisms in Compact Lie Groups

This module develops general normalizer, subgroup-extension, circle-automorphism, Frattini, and
component-group reductions for subgroups of topological groups and compact finite-dimensional
real Lie groups under standard Lean axioms:

1. **Centralizer conjugation and characteristicity of the identity component**: conjugation
   equivariance of centralizers, the identity component $H_e$ and component group
   $\pi_0(H) = H / H_e$ of $H \le G$, invariance under topological group isomorphisms, and the
   normalizer inclusion $N_G(H) \le N_G(H_e)$.
2. **Subgroup-extension correspondence in $W_G(H_0)$**: the lattice order isomorphism between
   intermediate subgroups $H_0 \le H \le N_G(H_0)$ and subgroups of $W_G(H_0) = N_G(H_0)/H_0$,
   finiteness correspondence for $H / (H_0 \cap H)$, and the Weyl-group isomorphism
   $W_G(H) \cong W_{W_G(H_0)}(I(H_0, H))$ whenever $N_G(H) \le N_G(H_0)$ (in particular when
   $H_0$ is closed and connected of finite index in $H$, forcing $H_e = H_0$).
3. **Maximal-torus Frattini, rank-one centralizer, and component epimorphism reductions**:
   classification of continuous circle automorphisms, the Frattini factorization
   $N_G(H) \subseteq N_G(T_H) H_e$, the rank-one non-central reduction
   $N_G(H) \subseteq Z_G(T_H) H$, and the Weyl-to-component short exact sequence
   $1 \to W_{H_e}(T_H) \to W_H(T_H) \to H / H_e \to 1$ for closed compact subgroups of Lie
   groups.

Cocharacter lattices, central-torus equivariance, maximal-rank subquotient finiteness, and
regular torus normalizer reductions build on these foundations in
`PaperLib.GroupTheory.CompactLie.CocharacterRegular`.

## Main declarations

- `Subgroup.centralizer_image_conj`, `Subgroup.centralizer_conj_singleton`,
  `Subgroup.conjSubgroupContinuousMulEquiv`, `Subgroup.identityComponent`,
  `Subgroup.componentGroup`, `Subgroup.normalizer_le_normalizer_identityComponent`,
  `Subgroup.normal_identityComponent_of_le_normalizer`.
- `Subgroup.normalizerExtension`, `Subgroup.normalizerExtensionImage`,
  `Subgroup.normalizerExtensionOrderIso`, `Subgroup.quotientEquivNormalizerExtensionImage`,
  `Subgroup.normalizerQuotientEquivNormalizerExtensionImage`,
  `Subgroup.normalizerQuotientEquivOfClosedConnectedFiniteQuotient`,
  `Subgroup.normalizerQuotientNormalizerExtensionEquiv`.
- `Circle.invContinuousAut`, `Circle.continuousAut_eq_one_or_forall_inv`,
  `Subgroup.exists_mem_normalizer_mul_mem_of_forall_exists_map_conj_eq`,
  `Subgroup.exists_mem_centralizer_mul_mem_of_equiv_circle`,
  `Subgroup.exists_mem_normalizer_mul_mem_identityComponent_of_isMaximalTorus`,
  `Subgroup.exists_mem_centralizer_mul_mem_of_isMaximalTorus_circle`,
  `Subgroup.weylToComponentGroup`, `Subgroup.weylIdentityComponentToWeyl`,
  `Subgroup.ker_weylToComponentGroup`,
  `Subgroup.weylToComponentGroup_surjective_of_isMaximalTorus`.
-/

public section

open Function Set Topology
open scoped ContDiff Manifold Pointwise

/-! ### 1. Centralizer conjugation and characteristicity of the identity component -/

namespace Subgroup

section CentralizerConj

variable {G : Type*} [Group G]

/-- Conjugating a subset `s : Set G` by `g : G` conjugates its centralizer in `G`. -/
theorem centralizer_image_conj (g : G) (s : Set G) :
    centralizer ((MulAut.conj g) '' s) = (centralizer s).map (MulAut.conj g).toMonoidHom := by
  ext x
  simp only [mem_centralizer_iff, mem_image, forall_exists_index, and_imp,
    forall_apply_eq_imp_iff₂, mem_map, MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
  refine ⟨fun hx ↦ ⟨g⁻¹ * x * g, fun y hy ↦ ?_, by group⟩, fun ⟨z, hz, hzx⟩ y hy ↦ ?_⟩
  · calc
      y * (g⁻¹ * x * g) = g⁻¹ * (g * y * g⁻¹ * x) * g := by group
      _ = g⁻¹ * (x * (g * y * g⁻¹)) * g := by rw [hx y hy]
      _ = g⁻¹ * x * g * y := by group
  · subst hzx
    calc
      g * y * g⁻¹ * (g * z * g⁻¹) = g * (y * z) * g⁻¹ := by group
      _ = g * (z * y) * g⁻¹ := by rw [hz y hy]
      _ = g * z * g⁻¹ * (g * y * g⁻¹) := by group

/-- Conjugating a singleton `{t}` by `g : G` conjugates its centralizer in `G`. -/
theorem centralizer_conj_singleton (g t : G) :
    centralizer ({g * t * g⁻¹} : Set G) =
      (centralizer ({t} : Set G)).map (MulAut.conj g).toMonoidHom := by
  simpa only [image_singleton, MulAut.conj_apply] using centralizer_image_conj g ({t} : Set G)

/-- Conjugating a subgroup `H` by `g` fixes `H` if and only if `g` normalizes `H`. -/
theorem map_conj_eq_self_iff_mem_normalizer (H : Subgroup G) (g : G) :
    H.map (MulAut.conj g).toMonoidHom = H ↔ g ∈ normalizer (H : Set G) := by
  rw [mem_normalizer_iff]
  refine ⟨fun h x ↦ ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩, fun h ↦ ?_⟩
  · have : g * x * g⁻¹ ∈ H.map (MulAut.conj g).toMonoidHom :=
      ⟨x, hx, by simp [MulAut.conj_apply]⟩
    rwa [h] at this
  · rw [← h] at hx
    rcases hx with ⟨y, hy, hyEq⟩
    simp only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply] at hyEq
    have hyx : y = x := by
      calc
        y = g⁻¹ * (g * y * g⁻¹) * g := by group
        _ = g⁻¹ * (g * x * g⁻¹) * g := by rw [hyEq]
        _ = x := by group
    exact hyx ▸ hy
  · ext x
    simp only [mem_map, MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
    refine ⟨fun ⟨y, hy, hyx⟩ ↦ hyx ▸ (h y).mp hy, fun hx ↦ ⟨g⁻¹ * x * g, ?_, by group⟩⟩
    refine (h (g⁻¹ * x * g)).mpr ?_
    have hgx : g * (g⁻¹ * x * g) * g⁻¹ = x := by group
    rwa [hgx]

end CentralizerConj

section IdentityComponent

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- Conjugation by an element $g \in N_G(K)$ as a topological group automorphism of $K$. -/
def conjSubgroupContinuousMulEquiv (K : Subgroup G) {g : G}
    (hg : g ∈ normalizer (K : Set G)) : K ≃ₜ* K where
  toFun x := ⟨g * x.1 * g⁻¹, (mem_normalizer_iff.mp hg x.1).mp x.2⟩
  invFun x := ⟨g⁻¹ * x.1 * g, by
    refine (mem_normalizer_iff.mp hg (g⁻¹ * x.1 * g)).mpr ?_
    have hgx : g * (g⁻¹ * x.1 * g) * g⁻¹ = x.1 := by group
    rw [hgx]
    exact x.2⟩
  left_inv _ := Subtype.ext (by group)
  right_inv _ := Subtype.ext (by group)
  map_mul' _ _ := Subtype.ext (by simp [mul_assoc])
  continuous_toFun :=
    ((continuous_const.mul continuous_subtype_val).mul continuous_const).subtype_mk
      fun x ↦ (mem_normalizer_iff.mp hg x.1).mp x.2
  continuous_invFun :=
    ((continuous_const.mul continuous_subtype_val).mul continuous_const).subtype_mk fun x ↦ by
      refine (mem_normalizer_iff.mp hg (g⁻¹ * x.1 * g)).mpr ?_
      have hgx : g * (g⁻¹ * x.1 * g) * g⁻¹ = x.1 := by group
      rw [hgx]
      exact x.2

@[simp, grind =]
theorem coe_conjSubgroupContinuousMulEquiv_apply (K : Subgroup G) {g : G}
    (hg : g ∈ normalizer (K : Set G)) (x : K) :
    (conjSubgroupContinuousMulEquiv K hg x : G) = g * (x : G) * g⁻¹ := by rfl

@[simp, grind =]
theorem coe_conjSubgroupContinuousMulEquiv_symm_apply (K : Subgroup G) {g : G}
    (hg : g ∈ normalizer (K : Set G)) (x : K) :
    ((conjSubgroupContinuousMulEquiv K hg).symm x : G) = g⁻¹ * (x : G) * g := by rfl

/-- The identity component $H_e \le G$ of a subgroup $H \le G$, defined as the pushforward in
$G$ of `Subgroup.connectedComponentOfOne H`. -/
def identityComponent (H : Subgroup G) : Subgroup G :=
  (connectedComponentOfOne H).map H.subtype

/-- Definitional unfolding of `Subgroup.identityComponent`. -/
theorem identityComponent_def (H : Subgroup G) :
    H.identityComponent = (connectedComponentOfOne H).map H.subtype := by rfl

@[simp]
theorem identityComponent_le (H : Subgroup G) : H.identityComponent ≤ H :=
  map_subtype_le (connectedComponentOfOne H)

@[simp]
theorem subgroupOf_identityComponent (H : Subgroup G) :
    H.identityComponent.subgroupOf H = connectedComponentOfOne H :=
  comap_map_eq_self_of_injective H.subtype_injective (connectedComponentOfOne H)

@[simp, grind =]
theorem mem_identityComponent_iff {H : Subgroup G} {g : G} :
    g ∈ H.identityComponent ↔ ∃ hg : g ∈ H, (⟨g, hg⟩ : H) ∈ connectedComponentOfOne H := by
  rw [identityComponent_def, mem_map]
  exact ⟨fun ⟨x, hx, hEq⟩ ↦ ⟨hEq ▸ x.2, by simpa [Subtype.ext_iff] using hEq ▸ hx⟩,
    fun ⟨hg, hx⟩ ↦ ⟨⟨g, hg⟩, hx, rfl⟩⟩

/-- Monotonicity of the identity component with respect to subgroup inclusion. -/
theorem identityComponent_mono {H₁ H₂ : Subgroup G} (h : H₁ ≤ H₂) :
    H₁.identityComponent ≤ H₂.identityComponent := by
  have hle : (connectedComponentOfOne H₁).map (inclusion h) ≤ connectedComponentOfOne H₂ :=
    map_connectedComponentOfOne_le (continuous_inclusion h)
  have hcomp : H₂.subtype.comp (inclusion h) = H₁.subtype := by ext; rfl
  rw [identityComponent_def, identityComponent_def, ← hcomp, ← map_map]
  exact map_mono hle

/-- The identity component $H_e$ is connected as a subset of $G$. -/
theorem isConnected_identityComponent (H : Subgroup G) :
    IsConnected (H.identityComponent : Set G) := by
  rw [identityComponent_def, coe_map, coe_subtype, coe_connectedComponentOfOne]
  exact isConnected_connectedComponent.image Subtype.val continuous_subtype_val.continuousOn

/-- A preconnected subgroup coincides with its identity component. -/
theorem identityComponent_eq_self_of_isPreconnected {H : Subgroup G}
    (hH : IsPreconnected (H : Set G)) : H.identityComponent = H := by
  let _ : PreconnectedSpace H := Subtype.preconnectedSpace hH
  rw [identityComponent_def, connectedComponentOfOne_eq_top, ← MonoidHom.range_eq_map,
    range_subtype]

/-- If $H \le G$ is closed, then its identity component $H_e$ is closed in $G$. -/
theorem isClosed_identityComponent {H : Subgroup G}
    (hH : IsClosed (H : Set G)) : IsClosed (H.identityComponent : Set G) := by
  rw [identityComponent_def, coe_map, coe_subtype]
  exact hH.isClosedEmbedding_subtypeVal.isClosedMap _ (isClosed_connectedComponentOfOne (G := H))

/-- If $H \le G$ is compact, then its identity component $H_e$ is compact in $G$. -/
theorem isCompact_identityComponent {H : Subgroup G}
    (hH : IsCompact (H : Set G)) : IsCompact (H.identityComponent : Set G) := by
  let _ : CompactSpace H := isCompact_iff_compactSpace.mp hH
  rw [identityComponent_def, coe_map, coe_subtype]
  exact (isClosed_connectedComponentOfOne (G := H)).isCompact.image continuous_subtype_val

/-- Every topological group isomorphism commutes with `Subgroup.identityComponent`. -/
theorem identityComponent_map_continuousMulEquiv
    {G' : Type*} [Group G'] [TopologicalSpace G'] [IsTopologicalGroup G']
    (H : Subgroup G) (e : G ≃ₜ* G') :
    (H.map e.toMulEquiv.toMonoidHom).identityComponent =
      H.identityComponent.map e.toMulEquiv.toMonoidHom := by
  let eH : H ≃ₜ* H.map e.toMulEquiv.toMonoidHom :=
    { toMulEquiv := e.toMulEquiv.subgroupMap H
      continuous_toFun :=
        (e.continuous.comp continuous_subtype_val).subtype_mk fun x ↦ ⟨x.1, x.2, rfl⟩
      continuous_invFun :=
        (e.symm.continuous.comp continuous_subtype_val).subtype_mk fun y ↦ by
          rcases y.2 with ⟨x, hx, hxEq⟩
          have hxEq' : e x = y.1 := hxEq
          change e.symm y.1 ∈ H
          rw [← hxEq', e.symm_apply_apply]
          exact hx }
  have hcomp :
      (H.map e.toMulEquiv.toMonoidHom).subtype.comp eH.toMulEquiv.toMonoidHom =
        e.toMulEquiv.toMonoidHom.comp H.subtype := by ext; rfl
  rw [identityComponent_def, ← eH.map_connectedComponentOfOne, map_map, hcomp, ← map_map,
    ← identityComponent_def]

/-- Conjugation by any $g \in G$ commutes with `Subgroup.identityComponent`. -/
theorem identityComponent_map_conj (H : Subgroup G) (g : G) :
    (H.map (MulAut.conj g).toMonoidHom).identityComponent =
      H.identityComponent.map (MulAut.conj g).toMonoidHom := by
  have h := identityComponent_map_continuousMulEquiv H (TauCeti.ContinuousAut.conj g)
  have hEq :
      (TauCeti.ContinuousAut.conj g).toMulEquiv.toMonoidHom = (MulAut.conj g).toMonoidHom :=
    congrArg MulEquiv.toMonoidHom (TauCeti.ContinuousAut.toMulEquiv_conj g)
  rwa [hEq] at h

/-- The normalizer of any subgroup $H$ in a topological group normalizes its identity component
$H_e$: $N_G(H) \le N_G(H_e)$. -/
theorem normalizer_le_normalizer_identityComponent (H : Subgroup G) :
    normalizer (H : Set G) ≤ normalizer (H.identityComponent : Set G) := by
  intro g hg
  rw [← map_conj_eq_self_iff_mem_normalizer] at hg ⊢
  rw [← identityComponent_map_conj, hg]

/-- The identity component $H_e$ is normal in every subgroup $K \le N_G(H)$. -/
theorem normal_identityComponent_of_le_normalizer {H K : Subgroup G}
    (h : K ≤ normalizer (H : Set G)) : (H.identityComponent.subgroupOf K).Normal :=
  normal_subgroupOf_of_le_normalizer (h.trans (normalizer_le_normalizer_identityComponent H))

/-- The component group $\pi_0(H) = H / H_e$ of a subgroup $H \le G$. -/
abbrev componentGroup (H : Subgroup G) : Type _ :=
  H ⧸ connectedComponentOfOne H

/-- Canonical quotient homomorphism $H \to H / H_e$ onto the component group. -/
abbrev componentGroupMk (H : Subgroup G) : H →* H.componentGroup :=
  QuotientGroup.mk' (connectedComponentOfOne H)

end IdentityComponent

/-! ### 2. Subgroup-extension correspondence and Weyl group reduction -/

section NormalizerExtensions

variable {G : Type*} [Group G]

/-- For $H_0 \le G$ and $F \le W_G(H_0)$, the preimage subgroup
$\pi_0^{-1}(F) \le N_G(H_0) \le G$. -/
def normalizerExtension (H₀ : Subgroup G) (F : Subgroup H₀.normalizerQuotient) : Subgroup G :=
  (F.comap H₀.normalizerQuotientMk).map (normalizer (H₀ : Set G)).subtype

/-- Definitional unfolding of `Subgroup.normalizerExtension`. -/
theorem normalizerExtension_def (H₀ : Subgroup G) (F : Subgroup H₀.normalizerQuotient) :
    H₀.normalizerExtension F =
      (F.comap H₀.normalizerQuotientMk).map (normalizer (H₀ : Set G)).subtype := by rfl

@[simp, grind =]
theorem mem_normalizerExtension_iff {H₀ : Subgroup G} {F : Subgroup H₀.normalizerQuotient}
    {g : G} :
    g ∈ H₀.normalizerExtension F ↔
      ∃ hg : g ∈ normalizer (H₀ : Set G), H₀.normalizerQuotientMk ⟨g, hg⟩ ∈ F := by
  rw [normalizerExtension_def, mem_map]
  exact ⟨fun ⟨x, hx, hEq⟩ ↦ ⟨hEq ▸ x.2, by simpa [Subtype.ext_iff] using hEq ▸ hx⟩,
    fun ⟨hg, hx⟩ ↦ ⟨⟨g, hg⟩, hx, rfl⟩⟩

@[simp]
theorem le_normalizerExtension (H₀ : Subgroup G) (F : Subgroup H₀.normalizerQuotient) :
    H₀ ≤ H₀.normalizerExtension F := by
  intro g hg
  rw [mem_normalizerExtension_iff]
  refine ⟨le_normalizer hg, ?_⟩
  rw [(H₀.normalizerQuotientMk_eq_one_iff ⟨g, le_normalizer hg⟩).mpr hg]
  exact F.one_mem

@[simp]
theorem normalizerExtension_le_normalizer (H₀ : Subgroup G)
    (F : Subgroup H₀.normalizerQuotient) :
    H₀.normalizerExtension F ≤ normalizer (H₀ : Set G) :=
  map_subtype_le _

/-- Image of $H \cap N_G(H_0)$ in the Weyl group $W_G(H_0) = N_G(H_0) / H_0$. -/
def normalizerExtensionImage (H₀ H : Subgroup G) : Subgroup H₀.normalizerQuotient :=
  (H.subgroupOf (normalizer (H₀ : Set G))).map H₀.normalizerQuotientMk

/-- Definitional unfolding of `Subgroup.normalizerExtensionImage`. -/
theorem normalizerExtensionImage_def (H₀ H : Subgroup G) :
    H₀.normalizerExtensionImage H =
      (H.subgroupOf (normalizer (H₀ : Set G))).map H₀.normalizerQuotientMk := by rfl

@[simp, grind =]
theorem mem_normalizerExtensionImage_iff {H₀ H : Subgroup G} {w : H₀.normalizerQuotient} :
    w ∈ H₀.normalizerExtensionImage H ↔
      ∃ g : normalizer (H₀ : Set G), (g : G) ∈ H ∧ H₀.normalizerQuotientMk g = w := by
  rw [normalizerExtensionImage_def, mem_map]
  rfl

@[simp]
theorem normalizerExtensionImage_normalizerExtension (H₀ : Subgroup G)
    (F : Subgroup H₀.normalizerQuotient) :
    H₀.normalizerExtensionImage (H₀.normalizerExtension F) = F := by
  have hsub :
      (H₀.normalizerExtension F).subgroupOf (normalizer (H₀ : Set G)) =
        F.comap H₀.normalizerQuotientMk :=
    comap_map_eq_self_of_injective (normalizer (H₀ : Set G)).subtype_injective _
  rw [normalizerExtensionImage_def, hsub]
  exact map_comap_eq_self_of_surjective H₀.normalizerQuotientMk_surjective F

/-- Recovering $H$ as the preimage extension of its Weyl-group image when
$H_0 \le H \le N_G(H_0)$. -/
theorem normalizerExtension_normalizerExtensionImage {H₀ H : Subgroup G}
    (h₁ : H₀ ≤ H) (h₂ : H ≤ normalizer (H₀ : Set G)) :
    H₀.normalizerExtension (H₀.normalizerExtensionImage H) = H := by
  have hker : H₀.normalizerQuotientMk.ker ≤ H.subgroupOf (normalizer (H₀ : Set G)) := by
    rw [H₀.normalizerQuotientMk_ker]
    exact subgroupOf_mono _ h₁
  rw [normalizerExtension_def, normalizerExtensionImage_def, comap_map_eq_self hker,
    map_subgroupOf_eq_of_le h₂]

/-- Lattice order isomorphism between intermediate subgroups $H_0 \le H \le N_G(H_0)$ and
subgroups of the Weyl group $W_G(H_0) = N_G(H_0) / H_0$. -/
def normalizerExtensionOrderIso (H₀ : Subgroup G) :
    {H : Subgroup G // H₀ ≤ H ∧ H ≤ normalizer (H₀ : Set G)} ≃o
      Subgroup H₀.normalizerQuotient where
  toFun H := H₀.normalizerExtensionImage H.1
  invFun F := ⟨H₀.normalizerExtension F, le_normalizerExtension H₀ F,
    normalizerExtension_le_normalizer H₀ F⟩
  left_inv H := Subtype.ext (normalizerExtension_normalizerExtensionImage H.2.1 H.2.2)
  right_inv F := normalizerExtensionImage_normalizerExtension H₀ F
  map_rel_iff' {H₁ H₂} := by
    refine ⟨fun h ↦ ?_, fun h ↦ map_mono (subgroupOf_mono _ h)⟩
    change H₁.1 ≤ H₂.1
    rw [← normalizerExtension_normalizerExtensionImage H₁.2.1 H₁.2.2,
      ← normalizerExtension_normalizerExtensionImage H₂.2.1 H₂.2.2]
    exact map_mono (comap_mono h)

@[simp]
theorem normalizerExtensionOrderIso_apply (H₀ : Subgroup G)
    (H : {H : Subgroup G // H₀ ≤ H ∧ H ≤ normalizer (H₀ : Set G)}) :
    H₀.normalizerExtensionOrderIso H = H₀.normalizerExtensionImage H.1 := by rfl

@[simp]
theorem coe_normalizerExtensionOrderIso_symm_apply (H₀ : Subgroup G)
    (F : Subgroup H₀.normalizerQuotient) :
    ((H₀.normalizerExtensionOrderIso.symm F).1 : Subgroup G) = H₀.normalizerExtension F := by
  rfl

/-- First-isomorphism identification $H / (H_0 \cap H) \cong I(H_0, H)$ when
$H \le N_G(H_0)$. -/
noncomputable def quotientEquivNormalizerExtensionImage {H₀ H : Subgroup G}
    (h : H ≤ normalizer (H₀ : Set G)) :
    let _ : (H₀.subgroupOf H).Normal := normal_subgroupOf_of_le_normalizer h
    (H ⧸ H₀.subgroupOf H) ≃* H₀.normalizerExtensionImage H := by
  let _ : (H₀.subgroupOf H).Normal := normal_subgroupOf_of_le_normalizer h
  let φ : H →* H₀.normalizerQuotient := H₀.normalizerQuotientMk.comp (inclusion h)
  have hker : H₀.subgroupOf H = φ.ker := by
    ext x
    simp [φ, Subgroup.mem_subgroupOf]
  have hrange : φ.range = H₀.normalizerExtensionImage H := by
    rw [MonoidHom.range_comp, inclusion_range, normalizerExtensionImage_def]
  exact (QuotientGroup.quotientMulEquivOfEq hker).trans
    ((QuotientGroup.quotientKerEquivRange φ).trans (MulEquiv.subgroupCongr hrange))

/-- Finiteness of $H / (H_0 \cap H)$ is equivalent to finiteness of its Weyl-group image
$I(H_0, H)$ when $H \le N_G(H_0)$. -/
theorem finite_quotient_iff_finite_normalizerExtensionImage {H₀ H : Subgroup G}
    (h : H ≤ normalizer (H₀ : Set G)) :
    Finite (H ⧸ H₀.subgroupOf H) ↔ Finite (H₀.normalizerExtensionImage H) := by
  let _ : (H₀.subgroupOf H).Normal := normal_subgroupOf_of_le_normalizer h
  exact (quotientEquivNormalizerExtensionImage h).toEquiv.finite_iff

/-- When $H_0 \le H \le N_G(H_0)$ and $N_G(H) \le N_G(H_0)$, the Weyl group $W_G(H)$ is
isomorphic to $W_{W_G(H_0)}(I(H_0, H))$. -/
noncomputable def normalizerQuotientEquivNormalizerExtensionImage {H₀ H : Subgroup G}
    (h₁ : H₀ ≤ H) (h₂ : H ≤ normalizer (H₀ : Set G))
    (hN : normalizer (H : Set G) ≤ normalizer (H₀ : Set G)) :
    H.normalizerQuotient ≃* (H₀.normalizerExtensionImage H).normalizerQuotient := by
  let N₀ := normalizer (H₀ : Set G)
  let K : Subgroup N₀ := H.subgroupOf N₀
  have hcomap : (H₀.normalizerExtensionImage H).comap H₀.normalizerQuotientMk = K := by
    rw [normalizerExtensionImage_def]
    refine comap_map_eq_self ?_
    rw [H₀.normalizerQuotientMk_ker]
    exact subgroupOf_mono _ h₁
  have hnormEq :
      ∀ x : N₀, x ∈ normalizer (K : Set N₀) ↔ (x : G) ∈ normalizer (H : Set G) := by
    intro x
    rw [mem_normalizer_iff, mem_normalizer_iff]
    refine ⟨fun hx g ↦ ⟨fun hg ↦ (hx ⟨g, h₂ hg⟩).mp hg, fun hg ↦ ?_⟩, fun hx y ↦ hx y.1⟩
    have hgN₀ : g ∈ N₀ := by
      have : (x : G)⁻¹ * ((x : G) * g * (x : G)⁻¹) * (x : G) ∈ N₀ :=
        N₀.mul_mem (N₀.mul_mem (N₀.inv_mem x.2) (h₂ hg)) x.2
      simpa [mul_assoc] using this
    exact (hx ⟨g, hgN₀⟩).mpr hg
  let eNorm : normalizer (H : Set G) ≃* normalizer (K : Set N₀) :=
    { toFun := fun n ↦ ⟨⟨n.1, hN n.2⟩, (hnormEq ⟨n.1, hN n.2⟩).mpr n.2⟩
      invFun := fun m ↦ ⟨m.1.1, (hnormEq m.1).mp m.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_mul' := fun _ _ ↦ rfl }
  let φ : normalizer (H : Set G) →* K.normalizerQuotient :=
    K.normalizerQuotientMk.comp eNorm.toMonoidHom
  have hφ_surj : Surjective φ := K.normalizerQuotientMk_surjective.comp eNorm.surjective
  have hφ_ker : ∀ n : normalizer (H : Set G), (n : G) ∈ H → φ n = 1 :=
    fun n hn ↦ (K.normalizerQuotientMk_eq_one_iff (eNorm n)).mpr hn
  have hφ_inj : Injective (H.normalizerQuotientLift φ hφ_ker) := by
    rw [H.normalizerQuotientLift_injective_iff]
    intro n
    exact K.normalizerQuotientMk_eq_one_iff (eNorm n)
  exact (MulEquiv.ofBijective (H.normalizerQuotientLift φ hφ_ker)
    ⟨hφ_inj, (H.normalizerQuotientLift_surjective_iff φ hφ_ker).mpr hφ_surj⟩).trans
      (K.normalizerQuotientEquivOfComapEq (H₀.normalizerExtensionImage H)
        H₀.normalizerQuotientMk H₀.normalizerQuotientMk_surjective hcomap)

end NormalizerExtensions

section TopologicalExtensions

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- If $H_0$ is closed in $G$ and $H / (H_0 \cap H)$ is finite, then $H_0 \cap H$ is open in
$H$. -/
theorem isOpen_subgroupOf_of_isClosed_of_finite_quotient {H₀ H : Subgroup G}
    (hclosed : IsClosed (H₀ : Set G)) (hfin : Finite (H ⧸ H₀.subgroupOf H)) :
    IsOpen (H₀.subgroupOf H : Set H) := by
  let K := H₀.subgroupOf H
  have hKclosed : IsClosed (K : Set H) := hclosed.preimage continuous_subtype_val
  let _ : Finite (H ⧸ K) := hfin
  classical
  let q₀ : H ⧸ K := ((1 : H) : H ⧸ K)
  let s : Set (H ⧸ K) := ({q₀} : Set (H ⧸ K))ᶜ
  have hs_fin : s.Finite := Set.toFinite s
  let cosetSet : H ⧸ K → Set H := fun q ↦ (Quotient.out q : H) • (K : Set H)
  have hcompl : (K : Set H)ᶜ = ⋃ q ∈ s, cosetSet q := by
    ext x
    simp only [mem_compl_iff, SetLike.mem_coe, mem_iUnion, exists_prop, s, mem_singleton_iff,
      cosetSet, mem_smul_set]
    constructor
    · intro hxK
      refine ⟨(x : H ⧸ K), ?_, (Quotient.out (x : H ⧸ K))⁻¹ * x, ?_, ?_⟩
      · intro hq
        have h1 : (1 : H)⁻¹ * x ∈ K := QuotientGroup.eq.mp hq.symm
        simpa using hxK (by simpa using h1)
      · exact QuotientGroup.eq.mp (Quotient.out_eq (x : H ⧸ K))
      · change Quotient.out (x : H ⧸ K) * ((Quotient.out (x : H ⧸ K))⁻¹ * x) = x
        group
    · rintro ⟨q, hq1, k, hkK, rfl⟩ hxK
      apply hq1
      have hmk : ((Quotient.out q : H) : H ⧸ K) = q := Quotient.out_eq q
      rw [← hmk]
      apply QuotientGroup.eq.mpr
      have houtK : Quotient.out q ∈ K := (K.mul_mem_cancel_right hkK).mp hxK
      simpa using K.inv_mem houtK
  rw [← isClosed_compl_iff, hcompl]
  exact hs_fin.isClosed_biUnion fun q _ ↦
    (Homeomorph.mulLeft (Quotient.out q)).isClosedMap _ hKclosed

/-- If $H_0$ is closed and connected in $G$, $H_0 \le H$, and $H / H_0$ is finite, then
$H_e = H_0$. -/
theorem identityComponent_eq_of_isClosed_of_isConnected_of_finite_quotient {H₀ H : Subgroup G}
    (hclosed : IsClosed (H₀ : Set G)) (hconn : IsConnected (H₀ : Set G))
    (h₁ : H₀ ≤ H) (hfin : Finite (H ⧸ H₀.subgroupOf H)) :
    H.identityComponent = H₀ := by
  have hle1 : connectedComponentOfOne H ≤ H₀.subgroupOf H :=
    connectedComponentOfOne_le_of_isOpen
      (isOpen_subgroupOf_of_isClosed_of_finite_quotient hclosed hfin)
  have hconnK : IsConnected (H₀.subgroupOf H : Set H) := by
    let _ : ConnectedSpace H₀ := isConnected_iff_connectedSpace.mp hconn
    have himg : (H₀.subgroupOf H : Set H) =
        (fun x : H₀ ↦ (⟨x.1, h₁ x.2⟩ : H)) '' (Set.univ : Set H₀) := by
      ext y
      exact ⟨fun hy ↦ ⟨⟨y.1, hy⟩, trivial, rfl⟩, fun ⟨x, _, hx⟩ ↦ hx ▸ x.2⟩
    rw [himg]
    exact isConnected_univ.image _
      (continuous_subtype_val.subtype_mk fun x ↦ h₁ x.2).continuousOn
  have hle2 : H₀.subgroupOf H ≤ connectedComponentOfOne H := fun _ hx ↦
    mem_connectedComponentOfOne_iff.mpr
      (hconnK.isPreconnected.subset_connectedComponent (H₀.subgroupOf H).one_mem hx)
  rw [identityComponent_def, le_antisymm hle1 hle2, map_subgroupOf_eq_of_le h₁]

/-- If $H_0$ is closed and connected in $G$, $H_0 \le H \le N_G(H_0)$, and $H / H_0$ is
finite, then $W_G(H) \cong W_{W_G(H_0)}(I(H_0, H))$. -/
noncomputable def normalizerQuotientEquivOfClosedConnectedFiniteQuotient {H₀ H : Subgroup G}
    (hclosed : IsClosed (H₀ : Set G)) (hconn : IsConnected (H₀ : Set G))
    (h₁ : H₀ ≤ H) (h₂ : H ≤ normalizer (H₀ : Set G))
    (hfin : Finite (H ⧸ H₀.subgroupOf H)) :
    H.normalizerQuotient ≃* (H₀.normalizerExtensionImage H).normalizerQuotient := by
  have hId := identityComponent_eq_of_isClosed_of_isConnected_of_finite_quotient hclosed hconn
    h₁ hfin
  exact normalizerQuotientEquivNormalizerExtensionImage h₁ h₂
    (hId ▸ normalizer_le_normalizer_identityComponent H)

/-- For a closed connected subgroup $H_0 \le G$ and any finite subgroup $F \le W_G(H_0)$, the
extension subgroup $E(H_0, F)$ has identity component $H_0$. -/
theorem identityComponent_normalizerExtension {H₀ : Subgroup G}
    (hclosed : IsClosed (H₀ : Set G)) (hconn : IsConnected (H₀ : Set G))
    (F : Subgroup H₀.normalizerQuotient) [Finite F] :
    (H₀.normalizerExtension F).identityComponent = H₀ := by
  have h₁ := le_normalizerExtension H₀ F
  have h₂ := normalizerExtension_le_normalizer H₀ F
  have hfin : Finite (H₀.normalizerExtension F ⧸ H₀.subgroupOf (H₀.normalizerExtension F)) := by
    rw [finite_quotient_iff_finite_normalizerExtensionImage h₂,
      normalizerExtensionImage_normalizerExtension]
    infer_instance
  exact identityComponent_eq_of_isClosed_of_isConnected_of_finite_quotient hclosed hconn h₁ hfin

/-- For a closed connected subgroup $H_0 \le G$ and any finite subgroup $F \le W_G(H_0)$, the
Weyl group of $E(H_0, F)$ in $G$ is isomorphic to $W_{W_G(H_0)}(F)$. -/
noncomputable def normalizerQuotientNormalizerExtensionEquiv {H₀ : Subgroup G}
    (hclosed : IsClosed (H₀ : Set G)) (hconn : IsConnected (H₀ : Set G))
    (F : Subgroup H₀.normalizerQuotient) [Finite F] :
    (H₀.normalizerExtension F).normalizerQuotient ≃* F.normalizerQuotient := by
  have h₁ := le_normalizerExtension H₀ F
  have h₂ := normalizerExtension_le_normalizer H₀ F
  have hfin : Finite (H₀.normalizerExtension F ⧸ H₀.subgroupOf (H₀.normalizerExtension F)) := by
    rw [finite_quotient_iff_finite_normalizerExtensionImage h₂,
      normalizerExtensionImage_normalizerExtension]
    infer_instance
  exact (normalizerQuotientEquivOfClosedConnectedFiniteQuotient hclosed hconn h₁ h₂ hfin).trans
    (normalizerQuotientCongr (normalizerExtensionImage_normalizerExtension H₀ F))

end TopologicalExtensions

end Subgroup

/-! ### 3. Circle automorphisms, Frattini torus reductions, and component epimorphism -/

namespace Circle

/-- Inversion $z \mapsto z^{-1}$ as a continuous group automorphism of `Circle`. -/
noncomputable def invContinuousAut : TauCeti.ContinuousAut Circle where
  toFun z := z⁻¹
  invFun z := z⁻¹
  left_inv z := inv_inv z
  right_inv z := inv_inv z
  map_mul' z w := by rw [mul_inv_rev, mul_comm]
  continuous_toFun := continuous_inv
  continuous_invFun := continuous_inv

/-- Definitional characterization of `Circle.invContinuousAut` on elements. -/
theorem invContinuousAut_def : (invContinuousAut : Circle → Circle) = Inv.inv := by rfl

@[simp, grind =]
theorem invContinuousAut_apply (z : Circle) : invContinuousAut z = z⁻¹ := by rfl

/-- Every continuous group automorphism of `Circle` is either `1` or
`Circle.invContinuousAut`. -/
theorem continuousAut_eq_one_or_invContinuousAut (φ : TauCeti.ContinuousAut Circle) :
    φ = 1 ∨ φ = invContinuousAut := by
  let χ : Circle →ₜ* Circle := φ
  have hdeg := Homeomorph.circleDegree_eq_one_or_neg_one φ.toHomeomorph
  have heq := Circle.continuousMonoidHomMulEquivInt_eq_ofAdd_circleDegree χ
  change Circle.continuousMonoidHomMulEquivInt χ =
    Multiplicative.ofAdd (φ.toHomeomorph : C(Circle, Circle)).circleDegree at heq
  rcases hdeg with h1 | hneg1
  · left
    rw [h1] at heq
    have hχ1 : χ = Circle.zpowContinuousMonoidHom 1 :=
      Circle.continuousMonoidHomMulEquivInt.injective
        (heq.trans (Circle.continuousMonoidHomMulEquivInt_apply_zpowContinuousMonoidHom 1).symm)
    ext z
    have hz := DFunLike.congr_fun hχ1 z
    rw [Circle.zpowContinuousMonoidHom_apply, zpow_one] at hz
    exact congrArg Subtype.val hz
  · right
    rw [hneg1] at heq
    have hχneg1 : χ = Circle.zpowContinuousMonoidHom (-1) :=
      Circle.continuousMonoidHomMulEquivInt.injective
        (heq.trans
          (Circle.continuousMonoidHomMulEquivInt_apply_zpowContinuousMonoidHom (-1)).symm)
    ext z
    have hz := DFunLike.congr_fun hχneg1 z
    rw [Circle.zpowContinuousMonoidHom_apply, zpow_neg_one] at hz
    exact congrArg Subtype.val hz

/-- Every continuous group automorphism of `Circle` is either the identity or pointwise
inversion. -/
theorem continuousAut_eq_one_or_forall_inv (φ : TauCeti.ContinuousAut Circle) :
    φ = 1 ∨ ∀ z : Circle, φ z = z⁻¹ :=
  (continuousAut_eq_one_or_invContinuousAut φ).imp_right fun h z ↦ by
    rw [h, invContinuousAut_apply]

end Circle

namespace Subgroup

section AbstractFrattini

variable {G : Type*} [Group G]

private theorem map_conj_map_conj (S : Subgroup G) (g h : G) :
    (S.map (MulAut.conj g).toMonoidHom).map (MulAut.conj h).toMonoidHom =
      S.map (MulAut.conj (h * g)).toMonoidHom := by
  ext x
  simp only [mem_map, MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
  constructor
  · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
    exact ⟨y, hy, by group⟩
  · rintro ⟨y, hy, rfl⟩
    exact ⟨g * y * g⁻¹, ⟨y, hy, rfl⟩, by group⟩

/-- Abstract Frattini normalizer factorization ($n = w h$): if every $G$-normalizer conjugate
of $T_H$ is $H$-conjugate back to $T_H$, then $N_G(H) \subseteq N_G(T_H) H$. -/
theorem exists_mem_normalizer_mul_mem_of_forall_exists_map_conj_eq {H TH : Subgroup G}
    (hconj : ∀ g ∈ normalizer (H : Set G),
      ∃ h ∈ H, (TH.map (MulAut.conj g).toMonoidHom).map (MulAut.conj h).toMonoidHom = TH)
    {n : G} (hn : n ∈ normalizer (H : Set G)) :
    ∃ w ∈ normalizer (TH : Set G), ∃ h ∈ H, n = w * h := by
  obtain ⟨h, hhH, hEq⟩ := hconj n⁻¹ ((normalizer (H : Set G)).inv_mem hn)
  rw [map_conj_map_conj] at hEq
  have hnorm : h * n⁻¹ ∈ normalizer (TH : Set G) :=
    (map_conj_eq_self_iff_mem_normalizer TH (h * n⁻¹)).mp hEq
  refine ⟨n * h⁻¹, ?_, h, hhH, by group⟩
  have hinv : (h * n⁻¹)⁻¹ = n * h⁻¹ := by group
  exact hinv ▸ (normalizer (TH : Set G)).inv_mem hnorm

/-- Abstract Frattini normalizer factorization ($n = h w$). -/
theorem exists_mem_mul_mem_normalizer_of_forall_exists_map_conj_eq {H TH : Subgroup G}
    (hconj : ∀ g ∈ normalizer (H : Set G),
      ∃ h ∈ H, (TH.map (MulAut.conj g).toMonoidHom).map (MulAut.conj h).toMonoidHom = TH)
    {n : G} (hn : n ∈ normalizer (H : Set G)) :
    ∃ h ∈ H, ∃ w ∈ normalizer (TH : Set G), n = h * w := by
  obtain ⟨k, hkH, hEq⟩ := hconj n hn
  rw [map_conj_map_conj] at hEq
  exact ⟨k⁻¹, H.inv_mem hkH, k * n, (map_conj_eq_self_iff_mem_normalizer TH (k * n)).mp hEq,
    by group⟩

/-- Pointwise set-product form $N_G(H) \subseteq N_G(T_H) \cdot H$ of the Frattini normalizer
reduction. -/
theorem coe_normalizer_subset_mul_of_forall_exists_map_conj_eq {H TH : Subgroup G}
    (hconj : ∀ g ∈ normalizer (H : Set G),
      ∃ h ∈ H, (TH.map (MulAut.conj g).toMonoidHom).map (MulAut.conj h).toMonoidHom = TH) :
    (normalizer (H : Set G) : Set G) ⊆ (normalizer (TH : Set G) : Set G) * (H : Set G) := by
  intro n hn
  obtain ⟨w, hw, h, hh, rfl⟩ :=
    exists_mem_normalizer_mul_mem_of_forall_exists_map_conj_eq hconj hn
  exact Set.mul_mem_mul hw hh

end AbstractFrattini

section RankOneFrattini

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- Rank-one non-central normalizer reduction: if $T_H \simeq_{\mathrm{cts}} S^1$ satisfies
the Frattini conjugacy property in $H$ and $H$ contains an element $w_0$ inverting $T_H$, then
every $n \in N_G(H)$ factors as $n = z h$ with $z \in Z_G(T_H)$ and $h \in H$. -/
theorem exists_mem_centralizer_mul_mem_of_equiv_circle {H TH : Subgroup G}
    (e : TH ≃ₜ* Circle)
    (hconj : ∀ g ∈ normalizer (H : Set G),
      ∃ h ∈ H, (TH.map (MulAut.conj g).toMonoidHom).map (MulAut.conj h).toMonoidHom = TH)
    {w₀ : G} (hw₀H : w₀ ∈ H) (hw₀ : ∀ t ∈ TH, w₀ * t * w₀⁻¹ = t⁻¹)
    {n : G} (hn : n ∈ normalizer (H : Set G)) :
    ∃ z ∈ centralizer (TH : Set G), ∃ h ∈ H, n = z * h := by
  obtain ⟨w, hwN, h, hhH, rfl⟩ :=
    exists_mem_normalizer_mul_mem_of_forall_exists_map_conj_eq hconj hn
  let ψw : TauCeti.ContinuousAut TH := conjSubgroupContinuousMulEquiv TH hwN
  let φ : TauCeti.ContinuousAut Circle := e.symm.trans (ψw.trans e)
  have hφ_apply : ∀ x : TH, φ (e x) = e (ψw x) := fun x ↦ by
    change e (ψw (e.symm (e x))) = e (ψw x)
    rw [e.symm_apply_apply]
  rcases Circle.continuousAut_eq_one_or_forall_inv φ with hφ1 | hφinv
  · refine ⟨w, ?_, h, hhH, rfl⟩
    rw [mem_centralizer_iff]
    intro t ht
    have h1 : e (ψw ⟨t, ht⟩) = e ⟨t, ht⟩ := by
      rw [← hφ_apply, hφ1, TauCeti.ContinuousAut.one_apply]
    have hcoe : w * t * w⁻¹ = t := by
      simpa [ψw] using congrArg Subtype.val (e.injective h1)
    calc
      t * w = (w * t * w⁻¹) * w := by rw [hcoe]
      _ = w * t := by group
  · refine ⟨w * w₀, ?_, w₀⁻¹ * h, H.mul_mem (H.inv_mem hw₀H) hhH, by group⟩
    rw [mem_centralizer_iff]
    intro t ht
    have ht_inv : w * t⁻¹ * w⁻¹ = t := by
      have h1 : e (ψw ⟨t⁻¹, TH.inv_mem ht⟩) = e (⟨t⁻¹, TH.inv_mem ht⟩⁻¹) := by
        rw [← hφ_apply, map_inv]
        exact hφinv (e ⟨t⁻¹, TH.inv_mem ht⟩)
      simpa [ψw] using congrArg Subtype.val (e.injective h1)
    have hconj_z : (w * w₀) * t * (w * w₀)⁻¹ = t := by
      calc
        (w * w₀) * t * (w * w₀)⁻¹ = w * (w₀ * t * w₀⁻¹) * w⁻¹ := by group
        _ = w * t⁻¹ * w⁻¹ := by rw [hw₀ t ht]
        _ = t := ht_inv
    calc
      t * (w * w₀) = ((w * w₀) * t * (w * w₀)⁻¹) * (w * w₀) := by rw [hconj_z]
      _ = (w * w₀) * t := by group

end RankOneFrattini

section ComponentEpimorphismAlgebraic

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- Inclusion of $W_{H_e}(T_H)$ into $W_H(T_H)$ when $T_H \le H_e$. -/
def weylIdentityComponentToWeyl {H TH : Subgroup G} (hTH : TH ≤ H.identityComponent) :
    (TH.subgroupOf H.identityComponent).normalizerQuotient →*
      (TH.subgroupOf H).normalizerQuotient := by
  let inc := inclusion (identityComponent_le H)
  let f : normalizer ((TH.subgroupOf H.identityComponent) : Set H.identityComponent) →*
      (TH.subgroupOf H).normalizerQuotient :=
    (TH.subgroupOf H).normalizerQuotientMk.comp
      { toFun := fun n ↦ ⟨inc n.1, by
          rw [mem_normalizer_iff]
          intro h
          rw [mem_subgroupOf, mem_subgroupOf]
          refine ⟨fun hh ↦ (mem_normalizer_iff.mp n.2 ⟨h.1, hTH hh⟩).mp hh, fun hh ↦ ?_⟩
          have hhHe : (h : G) ∈ H.identityComponent := by
            have : (n.1 : G)⁻¹ * ((n.1 : G) * (h : G) * (n.1 : G)⁻¹) * (n.1 : G) ∈
                H.identityComponent :=
              H.identityComponent.mul_mem
                (H.identityComponent.mul_mem
                  (H.identityComponent.inv_mem n.1.2) (hTH hh)) n.1.2
            simpa [mul_assoc] using this
          exact (mem_normalizer_iff.mp n.2 ⟨h.1, hhHe⟩).mpr hh⟩
        map_one' := rfl
        map_mul' := fun _ _ ↦ rfl }
  exact (TH.subgroupOf H.identityComponent).normalizerQuotientLift f fun n hn ↦
    ((TH.subgroupOf H).normalizerQuotientMk_eq_one_iff _).mpr hn

/-- The inclusion $W_{H_e}(T_H) \to W_H(T_H)$ is injective. -/
theorem weylIdentityComponentToWeyl_injective {H TH : Subgroup G}
    (hTH : TH ≤ H.identityComponent) :
    Injective (weylIdentityComponentToWeyl hTH) := by
  rw [weylIdentityComponentToWeyl, Subgroup.normalizerQuotientLift_injective_iff]
  intro n
  exact (TH.subgroupOf H).normalizerQuotientMk_eq_one_iff _

/-- Canonical homomorphism $\lambda \colon W_H(T_H) \to H / H_e$ from the internal Weyl group
to the component group when $T_H \le H_e$. -/
def weylToComponentGroup {H TH : Subgroup G} (hTH : TH ≤ H.identityComponent) :
    (TH.subgroupOf H).normalizerQuotient →* H.componentGroup :=
  (TH.subgroupOf H).normalizerQuotientLift
    (H.componentGroupMk.comp (normalizer ((TH.subgroupOf H) : Set H)).subtype)
    fun n hn ↦ by
      simp only [MonoidHom.comp_apply, coe_subtype, QuotientGroup.mk'_apply,
        QuotientGroup.eq_one_iff]
      rw [← subgroupOf_identityComponent, mem_subgroupOf]
      exact hTH hn

@[simp]
theorem weylToComponentGroup_coe {H TH : Subgroup G} (hTH : TH ≤ H.identityComponent)
    (n : normalizer ((TH.subgroupOf H) : Set H)) :
    weylToComponentGroup hTH (n : (TH.subgroupOf H).normalizerQuotient) =
      (n.1 : H.componentGroup) := by
  rw [← (TH.subgroupOf H).normalizerQuotientMk_apply, weylToComponentGroup,
    Subgroup.normalizerQuotientLift_mk]
  rfl

/-- Evaluating `Subgroup.weylToComponentGroup` on a `normalizerQuotientMk` class. -/
theorem weylToComponentGroup_mk {H TH : Subgroup G} (hTH : TH ≤ H.identityComponent)
    (n : normalizer ((TH.subgroupOf H) : Set H)) :
    weylToComponentGroup hTH ((TH.subgroupOf H).normalizerQuotientMk n) =
      H.componentGroupMk n.1 := by
  rw [weylToComponentGroup, Subgroup.normalizerQuotientLift_mk]
  rfl

/-- Exactness at $W_H(T_H)$: $\ker(\lambda) = \mathrm{im}(W_{H_e}(T_H) \to W_H(T_H))$. -/
theorem ker_weylToComponentGroup {H TH : Subgroup G} (hTH : TH ≤ H.identityComponent) :
    (weylToComponentGroup hTH).ker = (weylIdentityComponentToWeyl hTH).range := by
  ext w
  obtain ⟨n, rfl⟩ := (TH.subgroupOf H).normalizerQuotientMk_surjective w
  rw [MonoidHom.mem_ker, weylToComponentGroup_mk, QuotientGroup.mk'_apply,
    QuotientGroup.eq_one_iff, ← subgroupOf_identityComponent, mem_subgroupOf]
  constructor
  · intro hnHe
    have hnNormHe :
        (⟨(n.1 : G), hnHe⟩ : H.identityComponent) ∈
          normalizer ((TH.subgroupOf H.identityComponent) : Set H.identityComponent) := by
      rw [mem_normalizer_iff]
      intro x
      exact mem_normalizer_iff.mp n.2 ⟨x.1, identityComponent_le H x.2⟩
    refine ⟨(TH.subgroupOf H.identityComponent).normalizerQuotientMk
      ⟨⟨n.1, hnHe⟩, hnNormHe⟩, ?_⟩
    rw [weylIdentityComponentToWeyl, Subgroup.normalizerQuotientLift_mk]
    rfl
  · rintro ⟨u, hu⟩
    obtain ⟨m, rfl⟩ := (TH.subgroupOf H.identityComponent).normalizerQuotientMk_surjective u
    rw [weylIdentityComponentToWeyl, Subgroup.normalizerQuotientLift_mk] at hu
    have hdiv : (n.1 : G) * (m.1 : G)⁻¹ ∈ TH := by
      have hmk : ((m.1 : G) / (n.1 : G) : G) ∈ TH :=
        ((TH.subgroupOf H).normalizerQuotientMk_eq_iff_div_mem _ _).mp hu
      have hinv := TH.inv_mem hmk
      rwa [div_eq_mul_inv, mul_inv_rev, inv_inv] at hinv
    have hprod := H.identityComponent.mul_mem (hTH hdiv) m.1.2
    have hcancel : (n.1 : G) * (m.1 : G)⁻¹ * (m.1 : G) = (n.1 : G) := by group
    rwa [hcancel] at hprod

end ComponentEpimorphismAlgebraic

section CompactLieFrattini

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField
attribute [local instance] ContMDiffMul.boundarylessManifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type*} [TopologicalSpace M] (I : ModelWithCorners ℝ E M)
  {G : Type*} [TopologicalSpace G] [ChartedSpace M G] [Group G] [IsTopologicalGroup G]
  [FiniteDimensional ℝ E] [LieGroup I ∞ G]

include I

/-- In a finite-dimensional real Lie group $G$, if $H \le G$ is closed and compact and
$T_H \le H_e$ is a maximal torus of $H_e$, then every $g \in N_G(H)$ conjugates $T_H$ to a
maximal torus of $H_e$ that is $H_e$-conjugate back to $T_H$. -/
theorem exists_mem_identityComponent_map_conj_eq_of_isMaximalTorus {H TH : Subgroup G}
    (hH : IsClosed (H : Set G)) (hHcomp : IsCompact (H : Set G))
    (hTH_le : TH ≤ H.identityComponent)
    (hTH : TauCeti.Lie.IsMaximalTorus (TH.subgroupOf H.identityComponent))
    {g : G} (hg : g ∈ normalizer (H : Set G)) :
    ∃ k ∈ H.identityComponent,
      (TH.map (MulAut.conj g).toMonoidHom).map (MulAut.conj k).toMonoidHom = TH := by
  let _ : T2Space G := I.t2Space_of_lieGroup ∞
  let _ : FiniteDimensional ℝ (LeftInvariantDerivation I G) :=
    finiteDimensional_leftInvariantDerivation
      (ContMDiffMul.isInteriorPoint (I := I) (n := ∞) (by simp) (1 : G))
  let K := H.identityComponent
  have hKclosed : IsClosed (K : Set G) := isClosed_identityComponent hH
  let _ : CompactSpace K := isCompact_iff_compactSpace.mp (isCompact_identityComponent hHcomp)
  obtain ⟨d⟩ :=
    TauCeti.Lie.nonempty_embeddedLieSubgroupData_lieSubalgebraOfSubgroup_of_isClosed
      (I := I) hKclosed
  let L := (TauCeti.Lie.lieSubalgebraOfSubgroup (I := I) K).toSubmodule
  let _ : ChartedSpace L K := d.chartedSpace
  let _ : LieGroup 𝓘(ℝ, L) ∞ K := d.lieGroup
  let eK : K ≃ₜ* K :=
    conjSubgroupContinuousMulEquiv K (normalizer_le_normalizer_identityComponent H hg)
  have hS : TauCeti.Lie.IsMaximalTorus ((TH.subgroupOf K).map eK.toMulEquiv.toMonoidHom) :=
    hTH.map_mulEquiv eK.toMulEquiv eK.continuous eK.symm.continuous
  obtain ⟨k, hkEq⟩ := hS.exists_map_conj_eq 𝓘(ℝ, L) hTH
  refine ⟨k.1, k.2, ?_⟩
  have hmap := congrArg (Subgroup.map K.subtype) hkEq
  have hRHS : (TH.subgroupOf K).map K.subtype = TH := map_subgroupOf_eq_of_le hTH_le
  have hLHS :
      (((TH.subgroupOf K).map eK.toMulEquiv.toMonoidHom).map
          (MulAut.conj k).toMonoidHom).map K.subtype =
        (TH.map (MulAut.conj g).toMonoidHom).map (MulAut.conj k.1).toMonoidHom := by
    ext x
    simp only [mem_map, MulEquiv.coe_toMonoidHom, MulAut.conj_apply, coe_subtype]
    constructor
    · rintro ⟨_, ⟨_, ⟨t, ht, rfl⟩, rfl⟩, rfl⟩
      exact ⟨g * t.1 * g⁻¹, ⟨t.1, ht, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨t, ht, rfl⟩, rfl⟩
      exact ⟨k * eK ⟨t, hTH_le ht⟩ * k⁻¹,
        ⟨eK ⟨t, hTH_le ht⟩, ⟨⟨t, hTH_le ht⟩, ht, rfl⟩, rfl⟩, rfl⟩
  rwa [hLHS, hRHS] at hmap

/-- Connected-subgroup specialization: if $H \le G$ is closed, compact, and connected and
$T_0 \le H$ is a maximal torus of $H$, then every $g \in N_G(H)$ conjugates $T_0$ in $G$ to an
$H$-conjugate of $T_0$. -/
theorem exists_mem_map_conj_eq_of_isMaximalTorus_connected {H : Subgroup G}
    (hH : IsClosed (H : Set G)) (hHcomp : IsCompact (H : Set G))
    (hHconn : IsConnected (H : Set G)) {T₀ : Subgroup H}
    (hT₀ : TauCeti.Lie.IsMaximalTorus T₀) {g : G} (hg : g ∈ normalizer (H : Set G)) :
    ∃ h ∈ H,
      ((T₀.map H.subtype).map (MulAut.conj g).toMonoidHom).map (MulAut.conj h).toMonoidHom =
        T₀.map H.subtype := by
  have hId : H.identityComponent = H :=
    identityComponent_eq_self_of_isPreconnected hHconn.isPreconnected
  let eId : H ≃* H.identityComponent := MulEquiv.subgroupCongr hId.symm
  have hTH_le : T₀.map H.subtype ≤ H.identityComponent := hId.symm ▸ map_subtype_le T₀
  have hsubEq : (T₀.map H.subtype).subgroupOf H.identityComponent = T₀.map eId.toMonoidHom := by
    ext x
    simp only [mem_subgroupOf, mem_map, coe_subtype, MulEquiv.coe_toMonoidHom]
    exact ⟨fun ⟨y, hy, hyEq⟩ ↦ ⟨y, hy, Subtype.ext hyEq⟩,
      fun ⟨y, hy, hyEq⟩ ↦ ⟨y, hy, congrArg Subtype.val hyEq⟩⟩
  have hTH_max :
      TauCeti.Lie.IsMaximalTorus ((T₀.map H.subtype).subgroupOf H.identityComponent) := by
    rw [hsubEq]
    exact hT₀.map_mulEquiv eId (continuous_subtype_val.subtype_mk _)
      (continuous_subtype_val.subtype_mk _)
  obtain ⟨k, hkHe, hkEq⟩ :=
    exists_mem_identityComponent_map_conj_eq_of_isMaximalTorus I hH hHcomp hTH_le hTH_max hg
  exact ⟨k, identityComponent_le H hkHe, hkEq⟩

/-- In a finite-dimensional real Lie group $G$, for any closed compact subgroup $H \le G$ and
maximal torus $T_H \le H_e$, every $n \in N_G(H)$ factors as $n = w k$ with $w \in N_G(T_H)$
and $k \in H_e$. -/
theorem exists_mem_normalizer_mul_mem_identityComponent_of_isMaximalTorus {H TH : Subgroup G}
    (hH : IsClosed (H : Set G)) (hHcomp : IsCompact (H : Set G))
    (hTH_le : TH ≤ H.identityComponent)
    (hTH : TauCeti.Lie.IsMaximalTorus (TH.subgroupOf H.identityComponent))
    {n : G} (hn : n ∈ normalizer (H : Set G)) :
    ∃ w ∈ normalizer (TH : Set G), ∃ k ∈ H.identityComponent, n = w * k := by
  obtain ⟨k, hkHe, hEq⟩ :=
    exists_mem_identityComponent_map_conj_eq_of_isMaximalTorus I hH hHcomp hTH_le hTH
      ((normalizer (H : Set G)).inv_mem hn)
  rw [map_conj_map_conj] at hEq
  have hnorm : k * n⁻¹ ∈ normalizer (TH : Set G) :=
    (map_conj_eq_self_iff_mem_normalizer TH (k * n⁻¹)).mp hEq
  refine ⟨n * k⁻¹, ?_, k, hkHe, by group⟩
  have hinv : (k * n⁻¹)⁻¹ = n * k⁻¹ := by group
  exact hinv ▸ (normalizer (TH : Set G)).inv_mem hnorm

/-- Pointwise inclusion $N_G(H) \subseteq N_G(T_H) \cdot H$ for any closed compact subgroup
$H \le G$ and maximal torus $T_H$ of $H_e$. -/
theorem coe_normalizer_subset_normalizer_mul_of_isMaximalTorus {H TH : Subgroup G}
    (hH : IsClosed (H : Set G)) (hHcomp : IsCompact (H : Set G))
    (hTH_le : TH ≤ H.identityComponent)
    (hTH : TauCeti.Lie.IsMaximalTorus (TH.subgroupOf H.identityComponent)) :
    (normalizer (H : Set G) : Set G) ⊆ (normalizer (TH : Set G) : Set G) * (H : Set G) := by
  refine coe_normalizer_subset_mul_of_forall_exists_map_conj_eq fun g hg ↦ ?_
  obtain ⟨k, hkHe, hkEq⟩ :=
    exists_mem_identityComponent_map_conj_eq_of_isMaximalTorus I hH hHcomp hTH_le hTH hg
  exact ⟨k, identityComponent_le H hkHe, hkEq⟩

/-- Lie instantiation of the rank-one non-central normalizer reduction: if $H \le G$ is closed
and compact, $T_H \le H_e$ is a maximal torus of $H_e$ with $T_H \simeq_{\mathrm{cts}} S^1$,
and $w_0 \in H$ inverts $T_H$, then $N_G(H) \subseteq Z_G(T_H) H$. -/
theorem exists_mem_centralizer_mul_mem_of_isMaximalTorus_circle {H TH : Subgroup G}
    (hH : IsClosed (H : Set G)) (hHcomp : IsCompact (H : Set G))
    (hTH_le : TH ≤ H.identityComponent)
    (hTH : TauCeti.Lie.IsMaximalTorus (TH.subgroupOf H.identityComponent))
    (e : TH ≃ₜ* Circle) {w₀ : G} (hw₀H : w₀ ∈ H) (hw₀ : ∀ t ∈ TH, w₀ * t * w₀⁻¹ = t⁻¹)
    {n : G} (hn : n ∈ normalizer (H : Set G)) :
    ∃ z ∈ centralizer (TH : Set G), ∃ h ∈ H, n = z * h := by
  refine exists_mem_centralizer_mul_mem_of_equiv_circle e (fun g hg ↦ ?_) hw₀H hw₀ hn
  obtain ⟨k, hkHe, hkEq⟩ :=
    exists_mem_identityComponent_map_conj_eq_of_isMaximalTorus I hH hHcomp hTH_le hTH hg
  exact ⟨k, identityComponent_le H hkHe, hkEq⟩

/-- Surjectivity of $\lambda \colon W_H(T_H) \twoheadrightarrow H / H_e$ for any closed
compact subgroup $H \le G$ of a finite-dimensional real Lie group $G$ and maximal torus $T_H$
of $H_e$. -/
theorem weylToComponentGroup_surjective_of_isMaximalTorus {H TH : Subgroup G}
    (hH : IsClosed (H : Set G)) (hHcomp : IsCompact (H : Set G))
    (hTH_le : TH ≤ H.identityComponent)
    (hTH : TauCeti.Lie.IsMaximalTorus (TH.subgroupOf H.identityComponent)) :
    Surjective (weylToComponentGroup hTH_le) := by
  intro q
  obtain ⟨h, rfl⟩ := QuotientGroup.mk'_surjective (connectedComponentOfOne H) q
  obtain ⟨w, hwN, k, hkHe, hEq⟩ :=
    exists_mem_normalizer_mul_mem_identityComponent_of_isMaximalTorus I hH hHcomp hTH_le hTH
      (le_normalizer h.2)
  have hwH : w ∈ H := by
    have hwk : (h : G) * k⁻¹ ∈ H := H.mul_mem h.2 (H.inv_mem (identityComponent_le H hkHe))
    have hwk_eq : (h : G) * k⁻¹ = w := by rw [hEq]; group
    rwa [hwk_eq] at hwk
  have hwNormH : (⟨w, hwH⟩ : H) ∈ normalizer ((TH.subgroupOf H) : Set H) := by
    rw [mem_normalizer_iff]
    exact fun x ↦ mem_normalizer_iff.mp hwN x.1
  refine ⟨(TH.subgroupOf H).normalizerQuotientMk ⟨⟨w, hwH⟩, hwNormH⟩, ?_⟩
  rw [weylToComponentGroup_mk, QuotientGroup.mk'_apply, QuotientGroup.mk'_apply,
    QuotientGroup.eq, ← subgroupOf_identityComponent, mem_subgroupOf]
  have hinv_mul : ((⟨w, hwH⟩ : H)⁻¹ * h : H).1 = k := by
    change w⁻¹ * (h : G) = k
    rw [hEq]
    group
  rwa [hinv_mul]

end CompactLieFrattini

end Subgroup
