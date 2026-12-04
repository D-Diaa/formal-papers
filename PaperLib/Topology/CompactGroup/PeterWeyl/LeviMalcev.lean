module

public import PaperLib.Topology.CompactGroup.Defs
public import PaperLib.Topology.LocallyCompactGroupLie.Basic

import PaperLib.Geometry.Lie.CompactLieAlgebra
import PaperLib.Topology.CompactGroup.PeterWeyl.GotoCommutator
import PaperLib.Topology.LocallyCompactGroupLie.GleasonYamabe.LieQuotient
import TauCeti.Algebra.Lie.Reductive.Basic
import TauCeti.Geometry.Lie.Adjoint.Exponential.Formula
import TauCeti.Geometry.Lie.Exponential.Generation
import TauCeti.Geometry.Lie.Subgroup.Center

/-!
# Projective-Limit Levi--Mal'cev Structure Theorem for Connected Compact Groups

This module proves the compact connected Lie Levi--Mal'cev splitting and lifts it across the
Peter--Weyl Lie-quotient projective system to arbitrary connected compact Hausdorff topological
groups:

1. **Compact connected Lie Levi--Mal'cev splitting**
   (`TopologicalGroup.lie_connected_compact_levi_malcev`,
   `TopologicalGroup.lie_surjective_map_centerConnectedComponent`,
   `TopologicalGroup.lie_finite_center_of_commutator_eq_top`): for any compact connected
   `IsFiniteDimRealLieGroup G`, `commutator G` is closed and connected with single-commutator
   generation, `Z₀(G) ⊔ commutator G = ⊤`, `Z₀(G) ⊓ commutator G` is finite, and `Z₀` is
   surjective under continuous surjective homomorphisms.
2. **Projective-limit connectedness criterion**
   (`TopologicalGroup.connectedSpace_of_forall_isLieQuotientKernel_connected`): a closed subgroup
   of a compact Hausdorff group whose image in every Lie quotient `G ⧸ N` is connected is itself
   connected.
3. **General Levi--Mal'cev theorem**
   (`TopologicalGroup.connected_compact_levi_malcev_proof`): for any connected compact Hausdorff
   topological group `G`, `commutator G` is closed and `IsSemisimpleConnectedCompact`,
   `Subgroup.centerConnectedComponent G ⊔ commutator G = ⊤`, and
   `Subgroup.centerConnectedComponent G ⊓ commutator G` is totally disconnected.

## Main declarations

- `TopologicalGroup.lie_connected_compact_levi_malcev`
- `TopologicalGroup.lie_surjective_map_centerConnectedComponent`
- `TopologicalGroup.lie_finite_center_of_commutator_eq_top`
- `TopologicalGroup.connectedSpace_of_forall_isLieQuotientKernel_connected`
- `TopologicalGroup.connected_compact_levi_malcev_proof`
-/

@[expose] public section

noncomputable section

open Filter Function Set Topology
open TauCeti TauCeti.Lie
open scoped ContDiff Manifold Pointwise commutatorElement

universe u

namespace TopologicalGroup

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField
attribute [local instance] ContMDiffMul.boundarylessManifold

section LieLeviMalcev

/-- **Compact connected Lie Levi--Mal'cev theorem**: for any compact connected
`IsFiniteDimRealLieGroup G`, the commutator subgroup `commutator G` is closed and connected, every
element of `commutator G` is a single commutator of elements of `commutator G`,
`Subgroup.centerConnectedComponent G ⊔ commutator G = ⊤`, and
`Subgroup.centerConnectedComponent G ⊓ commutator G` is finite. -/
theorem lie_connected_compact_levi_malcev {G : Type u} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [ConnectedSpace G]
    (hLie : IsFiniteDimRealLieGroup G) :
    IsClosed (commutator G : Set G) ∧
      ConnectedSpace (commutator G) ∧
      (∀ c ∈ commutator G, ∃ a ∈ commutator G, ∃ b ∈ commutator G, ⁅a, b⁆ = c) ∧
      Subgroup.centerConnectedComponent G ⊔ commutator G = ⊤ ∧
      Finite ↥(Subgroup.centerConnectedComponent G ⊓ commutator G) := by
  obtain ⟨hT2, d_dim, cs, hLG⟩ := hLie
  let E := EuclideanSpace ℝ (Fin d_dim)
  let _ := hT2
  let _ := cs
  have _ : LieGroup 𝓘(ℝ, E) ∞ G := hLG
  let 𝔤 := LeftInvariantDerivation 𝓘(ℝ, E) G
  have hcompG : LieAlgebra.IsCompact 𝔤 :=
    LieGroup.isCompact_lieAlgebra_of_compactSpace (I := 𝓘(ℝ, E)) (G := G)
  have _ : FiniteDimensional ℝ 𝔤 := hcompG.finiteDimensional
  obtain ⟨BG, hsymmG, hposG, hinvG⟩ := hcompG.exists_posDef_lieInvariant
  let Z_alg := (LieAlgebra.center ℝ 𝔤).toLieSubalgebra
  let D_alg := (LieAlgebra.derivedSeries ℝ 𝔤 1).toLieSubalgebra
  have hcompl_ZD : IsCompl Z_alg.toSubmodule D_alg.toSubmodule :=
    LieSubmodule.isCompl_toSubmodule.mpr
      (BG.isCompl_center_derivedSeries_one_of_anisotropic hsymmG.isRefl hposG.anisotropic hinvG)
  have _ : LieAlgebra.IsSemisimple ℝ (LieAlgebra.derivedSeries ℝ 𝔤 1) :=
    BG.isSemisimple_derivedSeries_one_of_anisotropic hsymmG.isRefl hposG.anisotropic hinvG
  have hcentD : LieAlgebra.center ℝ D_alg = ⊥ := by
    rw [eq_bot_iff]
    intro x hx
    rw [LieSubmodule.mem_bot]
    rw [← LieAlgebra.self_module_ker_eq_center, LieModule.mem_ker] at hx
    have hx' : (⟨x.1, x.2⟩ : LieAlgebra.derivedSeries ℝ 𝔤 1) ∈
        LieAlgebra.center ℝ (LieAlgebra.derivedSeries ℝ 𝔤 1) := by
      rw [← LieAlgebra.self_module_ker_eq_center, LieModule.mem_ker]
      intro y
      exact Subtype.ext (congrArg Subtype.val (hx ⟨y.1, y.2⟩))
    rw [LieAlgebra.center_eq_bot, LieSubmodule.mem_bot] at hx'
    exact Subtype.ext (congrArg Subtype.val hx')
  obtain ⟨ES, _, _, _, K, _, _, _, _, _, _, _, φ, eK, hφ_lie⟩ :=
    lie_exists_compact_connected_hom_of_center_eq_bot (G := G) D_alg hcentD
  let _ : T2Space K := (𝓘(ℝ, ES)).t2Space_of_lieGroup ∞
  let _ : IsTopologicalGroup K := topologicalGroup_of_lieGroup 𝓘(ℝ, ES) ∞
  have hcentK : LieAlgebra.center ℝ (LeftInvariantDerivation 𝓘(ℝ, ES) K) = ⊥ := by
    rw [eq_bot_iff]
    intro x hx
    rw [LieSubmodule.mem_bot]
    rw [← LieAlgebra.self_module_ker_eq_center, LieModule.mem_ker] at hx
    have hx' : eK x ∈ LieAlgebra.center ℝ D_alg := by
      rw [← LieAlgebra.self_module_ker_eq_center, LieModule.mem_ker]
      intro y
      rw [← eK.apply_symm_apply y, ← eK.map_lie, hx (eK.symm y), map_zero]
    rw [hcentD, LieSubmodule.mem_bot] at hx'
    exact eK.injective (hx'.trans (map_zero eK).symm)
  let S_sub : Subgroup G := φ.toMonoidHom.range
  have hS_comp : IsCompact (S_sub : Set G) := by
    rw [MonoidHom.coe_range]
    exact isCompact_range φ.contMDiff_toFun.continuous
  have hS_closed : IsClosed (S_sub : Set G) := hS_comp.isClosed
  have hS_conn : ConnectedSpace S_sub :=
    isConnected_iff_connectedSpace.mp (by
      rw [MonoidHom.coe_range]
      exact isConnected_range φ.contMDiff_toFun.continuous)
  have hgoto_S : ∀ s ∈ S_sub, ∃ a ∈ S_sub, ∃ b ∈ S_sub, ⁅a, b⁆ = s := by
    rintro _ ⟨k, rfl⟩
    obtain ⟨u, v, huv⟩ := goto_exists_commutatorElement_eq_of_center_eq_bot hcentK k
    refine ⟨φ u, ⟨u, rfl⟩, φ v, ⟨v, rfl⟩, ?_⟩
    change ⁅φ.toMonoidHom u, φ.toMonoidHom v⁆ = φ.toMonoidHom k
    rw [← map_commutatorElement φ.toMonoidHom u v, huv]
  have hexp_Z_mem :
      ∀ X ∈ Z_alg, lieExp (I := 𝓘(ℝ, E)) X ∈ Subgroup.centerConnectedComponent G := by
    intro X hX
    have hmem_cent : ∀ t : ℝ, lieExp (I := 𝓘(ℝ, E)) (t • X) ∈ Subgroup.center G := by
      intro t
      have htX : t • X ∈ lieSubalgebraOfSubgroup (I := 𝓘(ℝ, E)) (Subgroup.center G) := by
        rw [lieSubalgebraOfSubgroup_center]
        exact (LieAlgebra.center ℝ 𝔤).smul_mem t hX
      exact lieExp_mem_of_mem_lieSubalgebraOfSubgroup Subgroup.isClosed_center htX
    let γ : ℝ → Subgroup.center G := fun t ↦ ⟨lieExp (I := 𝓘(ℝ, E)) (t • X), hmem_cent t⟩
    have hγ_cont : Continuous γ :=
      ((contMDiff_lieExp (I := 𝓘(ℝ, E)) (G := G)).continuous.comp
        (continuous_id.smul continuous_const)).subtype_mk hmem_cent
    have hpre : IsPreconnected (Set.range γ) := isPreconnected_range hγ_cont
    have h0 : (1 : Subgroup.center G) ∈ Set.range γ :=
      ⟨0, Subtype.ext (by
        dsimp only [γ]
        rw [zero_smul, lieExp_zero]
        rfl)⟩
    have h1 : γ 1 ∈ Set.range γ := ⟨1, rfl⟩
    have hcc := hpre.subset_connectedComponent h0 h1
    have hmemX : lieExp (I := 𝓘(ℝ, E)) X ∈ Subgroup.center G := one_smul ℝ X ▸ hmem_cent 1
    have hcc1 : (⟨lieExp (I := 𝓘(ℝ, E)) X, hmemX⟩ : Subgroup.center G) ∈
        connectedComponent (1 : Subgroup.center G) := by
      simpa [γ, one_smul] using hcc
    exact Subgroup.mem_centerConnectedComponent_iff.mpr ⟨hmemX, hcc1⟩
  have hexp_D_mem : ∀ Y ∈ D_alg, lieExp (I := 𝓘(ℝ, E)) Y ∈ S_sub := fun Y hY ↦ by
    let YK := eK.symm ⟨Y, hY⟩
    refine ⟨lieExp (I := 𝓘(ℝ, ES)) YK, ?_⟩
    change φ (lieExp (I := 𝓘(ℝ, ES)) YK) = lieExp (I := 𝓘(ℝ, E)) Y
    rw [map_lieExp φ YK, hφ_lie, LieHom.comp_apply, LieEquiv.coe_toLieHom, eK.apply_symm_apply]
    rfl
  let Z₀ : Subgroup G := Subgroup.centerConnectedComponent G
  have hS_le_comm : S_sub ≤ commutator G := fun s hs ↦ by
    obtain ⟨a, _, b, _, rfl⟩ := hgoto_S s hs
    rw [commutator_def]
    exact Subgroup.commutator_mem_commutator (Subgroup.mem_top a) (Subgroup.mem_top b)
  let M_prod : Subgroup G :=
    { carrier := {x : G | ∃ z ∈ Z₀, ∃ s ∈ S_sub, z * s = x}
      one_mem' := ⟨1, Z₀.one_mem, 1, S_sub.one_mem, one_mul 1⟩
      mul_mem' := by
        rintro _ _ ⟨z₁, hz₁, s₁, hs₁, rfl⟩ ⟨z₂, hz₂, s₂, hs₂, rfl⟩
        have hcomm : s₁ * z₂ = z₂ * s₁ :=
          Subgroup.mem_center_iff.mp (Subgroup.centerConnectedComponent_le_center G hz₂) s₁
        refine ⟨z₁ * z₂, Z₀.mul_mem hz₁ hz₂, s₁ * s₂, S_sub.mul_mem hs₁ hs₂, ?_⟩
        calc
          (z₁ * z₂) * (s₁ * s₂) = z₁ * (z₂ * s₁) * s₂ := by group
          _ = z₁ * (s₁ * z₂) * s₂ := by rw [hcomm]
          _ = (z₁ * s₁) * (z₂ * s₂) := by group
      inv_mem' := by
        rintro _ ⟨z, hz, s, hs, rfl⟩
        have hcomm : s⁻¹ * z⁻¹ = z⁻¹ * s⁻¹ :=
          Subgroup.mem_center_iff.mp
            (Subgroup.centerConnectedComponent_le_center G (Z₀.inv_mem hz)) s⁻¹
        refine ⟨z⁻¹, Z₀.inv_mem hz, s⁻¹, S_sub.inv_mem hs, ?_⟩
        rw [mul_inv_rev, hcomm] }
  have hexp_le_M : Subgroup.closure (Set.range (lieExp (I := 𝓘(ℝ, E)) (G := G))) ≤ M_prod := by
    rw [Subgroup.closure_le]
    rintro _ ⟨W, rfl⟩
    have hW_sup : W ∈ Z_alg.toSubmodule ⊔ D_alg.toSubmodule :=
      hcompl_ZD.sup_eq_top.symm ▸ Submodule.mem_top
    obtain ⟨X, hX, Y, hY, rfl⟩ := Submodule.mem_sup.mp hW_sup
    have hlie0 : ⁅X, Y⁆ = 0 := by
      have hX' : X ∈ LieAlgebra.center ℝ 𝔤 := hX
      rw [← LieAlgebra.self_module_ker_eq_center, LieModule.mem_ker] at hX'
      exact hX' Y
    exact ⟨lieExp (I := 𝓘(ℝ, E)) X, hexp_Z_mem X hX,
      lieExp (I := 𝓘(ℝ, E)) Y, hexp_D_mem Y hY,
      (lieExp_add_of_lie_eq_zero (I := 𝓘(ℝ, E)) hlie0).symm⟩
  rw [closure_range_lieExp_eq_connectedComponentOfOne (I := 𝓘(ℝ, E)) (G := G),
    Subgroup.connectedComponentOfOne_eq_top] at hexp_le_M
  have hM_top : ∀ g : G, ∃ z ∈ Z₀, ∃ s ∈ S_sub, z * s = g := fun g ↦
    hexp_le_M (Subgroup.mem_top g)
  have hcomm_le_S : commutator G ≤ S_sub := by
    rw [commutator_eq_closure, Subgroup.closure_le]
    rintro _ ⟨g₁, g₂, rfl⟩
    obtain ⟨z₁, hz₁, s₁, hs₁, rfl⟩ := hM_top g₁
    obtain ⟨z₂, hz₂, s₂, hs₂, rfl⟩ := hM_top g₂
    have hc1 := Subgroup.mem_center_iff.mp (Subgroup.centerConnectedComponent_le_center G hz₁)
    have hc2 := Subgroup.mem_center_iff.mp (Subgroup.centerConnectedComponent_le_center G hz₂)
    have heq : ⁅z₁ * s₁, z₂ * s₂⁆ = ⁅s₁, s₂⁆ := by
      dsimp only [commutatorElement_def]
      calc
        (z₁ * s₁) * (z₂ * s₂) * (z₁ * s₁)⁻¹ * (z₂ * s₂)⁻¹
            = z₁ * (s₁ * z₂) * s₂ * s₁⁻¹ * z₁⁻¹ * s₂⁻¹ * z₂⁻¹ := by group
        _ = z₁ * (z₂ * s₁) * s₂ * s₁⁻¹ * z₁⁻¹ * s₂⁻¹ * z₂⁻¹ := by rw [hc2 s₁]
        _ = (z₁ * z₂) * (s₁ * s₂ * s₁⁻¹) * z₁⁻¹ * s₂⁻¹ * z₂⁻¹ := by group
        _ = (z₂ * z₁) * (s₁ * s₂ * s₁⁻¹) * z₁⁻¹ * s₂⁻¹ * z₂⁻¹ := by rw [hc2 z₁]
        _ = z₂ * (z₁ * (s₁ * s₂ * s₁⁻¹)) * z₁⁻¹ * s₂⁻¹ * z₂⁻¹ := by group
        _ = z₂ * ((s₁ * s₂ * s₁⁻¹) * z₁) * z₁⁻¹ * s₂⁻¹ * z₂⁻¹ := by rw [← hc1 _]
        _ = z₂ * (s₁ * s₂ * s₁⁻¹ * s₂⁻¹) * z₂⁻¹ := by group
        _ = ((s₁ * s₂ * s₁⁻¹ * s₂⁻¹) * z₂) * z₂⁻¹ := by rw [← hc2 _]
        _ = s₁ * s₂ * s₁⁻¹ * s₂⁻¹ := by group
    rw [SetLike.mem_coe, heq]
    exact S_sub.mul_mem (S_sub.mul_mem (S_sub.mul_mem hs₁ hs₂) (S_sub.inv_mem hs₁))
      (S_sub.inv_mem hs₂)
  have hcomm_eq_S : commutator G = S_sub := le_antisymm hcomm_le_S hS_le_comm
  have hsup_top : Z₀ ⊔ commutator G = ⊤ := eq_top_iff.mpr fun g _ ↦ by
    obtain ⟨z, hz, s, hs, rfl⟩ := hM_top g
    exact Subgroup.mul_mem_sup hz (hcomm_eq_S.symm ▸ hs)
  have hφ_inj_lie : Function.Injective (lieMap φ) := by
    rw [hφ_lie]
    exact Subtype.val_injective.comp eK.injective
  have _ : Finite φ.toMonoidHom.ker := lie_finite_ker_of_lieMap_injective φ hφ_inj_lie
  have _ : DiscreteTopology φ.toMonoidHom.ker := Finite.instDiscreteTopology
  have _ : Finite (Subgroup.center K) := finite_center_of_center_eq_bot hcentK
  have hpre_cent : (Z₀ ⊓ S_sub).comap φ.toMonoidHom ≤ Subgroup.center K := by
    intro k hk
    have hk_cent : φ k ∈ Subgroup.center G :=
      Subgroup.centerConnectedComponent_le_center G hk.1
    have hcomm_ker : ∀ u : K, ⁅k, u⁆ ∈ φ.toMonoidHom.ker := fun u ↦ by
      rw [MonoidHom.mem_ker, map_commutatorElement]
      exact commutatorElement_eq_one_iff_mul_comm.mpr
        (Subgroup.mem_center_iff.mp hk_cent (φ u)).symm
    let ψ : K → φ.toMonoidHom.ker := fun u ↦ ⟨⁅k, u⁆, hcomm_ker u⟩
    have hψ_cont : Continuous ψ :=
      (((continuous_const.mul continuous_id).mul continuous_const).mul continuous_inv).subtype_mk
        hcomm_ker
    have hψ_eq : ∀ u : K, ψ u = ψ 1 := fun u ↦
      TotallyDisconnectedSpace.isTotallyDisconnected_univ (Set.range ψ) (Set.subset_univ _)
        (isPreconnected_range hψ_cont) ⟨u, rfl⟩ ⟨1, rfl⟩
    rw [Subgroup.mem_center_iff]
    intro u
    have h1 : ⁅k, u⁆ = 1 := by
      have hu := congrArg Subtype.val (hψ_eq u)
      simpa [ψ] using hu
    exact (commutatorElement_eq_one_iff_mul_comm.mp h1).symm
  classical
  let proj_fin : Subgroup.center K → ↥(Z₀ ⊓ commutator G) := fun z ↦
    if hz : φ z.1 ∈ Z₀ ⊓ commutator G then ⟨φ z.1, hz⟩ else 1
  have hproj_surj : Function.Surjective proj_fin := by
    rintro ⟨x, hxZ, hxC⟩
    have hxS : x ∈ S_sub := hcomm_eq_S ▸ hxC
    obtain ⟨k, rfl⟩ := hxS
    have hk_cent : k ∈ Subgroup.center K := hpre_cent ⟨hxZ, ⟨k, rfl⟩⟩
    refine ⟨⟨k, hk_cent⟩, ?_⟩
    have hmem : φ k ∈ Z₀ ⊓ commutator G := ⟨hxZ, hxC⟩
    dsimp only [proj_fin]
    split_ifs
    rfl
  have hfin_inter : Finite ↥(Z₀ ⊓ commutator G) := Finite.of_surjective proj_fin hproj_surj
  refine ⟨hcomm_eq_S ▸ hS_closed, ?_, ?_, hsup_top, hfin_inter⟩
  · let e_eq := Homeomorph.setCongr (congrArg SetLike.coe hcomm_eq_S.symm)
    exact e_eq.surjective.connectedSpace e_eq.continuous
  · intro c hc
    obtain ⟨a, ha, b, hb, rfl⟩ := hgoto_S c (hcomm_eq_S ▸ hc)
    exact ⟨a, hcomm_eq_S.symm ▸ ha, b, hcomm_eq_S.symm ▸ hb, rfl⟩

/-- Any surjective continuous group homomorphism `φ : G₁ →* G₂` between compact connected
finite-dimensional smooth real Lie groups maps `Subgroup.centerConnectedComponent G₁` onto
`Subgroup.centerConnectedComponent G₂`. -/
theorem lie_surjective_map_centerConnectedComponent {G₁ G₂ : Type u}
    [Group G₁] [TopologicalSpace G₁] [IsTopologicalGroup G₁] [CompactSpace G₁] [ConnectedSpace G₁]
    [Group G₂] [TopologicalSpace G₂] [IsTopologicalGroup G₂] [CompactSpace G₂] [ConnectedSpace G₂]
    (hLie₁ : IsFiniteDimRealLieGroup G₁) (hLie₂ : IsFiniteDimRealLieGroup G₂)
    {φ : G₁ →* G₂} (hφ_cont : Continuous φ) (hφ_surj : Function.Surjective φ) :
    (Subgroup.centerConnectedComponent G₁).map φ = Subgroup.centerConnectedComponent G₂ := by
  have _ : T2Space G₁ := hLie₁.t2Space
  have _ : T2Space G₂ := hLie₂.t2Space
  let Z₁ := Subgroup.centerConnectedComponent G₁
  let Z₂ := Subgroup.centerConnectedComponent G₂
  let M := Z₁.map φ
  have hZ₁_cl : IsClosed (Z₁ : Set G₁) := Subgroup.isClosed_centerConnectedComponent G₁
  have hZ₂_cl : IsClosed (Z₂ : Set G₂) := Subgroup.isClosed_centerConnectedComponent G₂
  have _ : CompactSpace Z₁ := isCompact_iff_compactSpace.mp hZ₁_cl.isCompact
  have _ : ConnectedSpace Z₂ :=
    isConnected_iff_connectedSpace.mp
      ((Subgroup.coe_centerConnectedComponent G₂) ▸
        isConnected_connectedComponent.image Subtype.val continuous_subtype_val.continuousOn)
  have hM_cent : M ≤ Subgroup.center G₂ := by
    rintro _ ⟨z₁, hz₁, rfl⟩
    rw [Subgroup.mem_center_iff]
    intro g₂
    obtain ⟨g₁, rfl⟩ := hφ_surj g₂
    rw [← map_mul, ← map_mul,
      Subgroup.mem_center_iff.mp (Subgroup.centerConnectedComponent_le_center G₁ hz₁) g₁]
  have hM_le_Z₂ : M ≤ Z₂ := by
    have hZ₁_conn : IsConnected (Z₁ : Set G₁) :=
      (Subgroup.coe_centerConnectedComponent G₁) ▸
        isConnected_connectedComponent.image Subtype.val continuous_subtype_val.continuousOn
    have hM_conn : IsConnected (M : Set G₂) := by
      rw [Subgroup.coe_map]
      exact hZ₁_conn.image φ hφ_cont.continuousOn
    let fZ : M → Subgroup.center G₂ := fun m ↦ ⟨m.1, hM_cent m.2⟩
    have hfZ_cont : Continuous fZ := continuous_subtype_val.subtype_mk _
    have _ : PreconnectedSpace M := (isConnected_iff_connectedSpace.mp hM_conn).toPreconnectedSpace
    have hpre : IsPreconnected (Set.range fZ) := isPreconnected_range hfZ_cont
    intro y hy
    have h1 : (1 : Subgroup.center G₂) ∈ Set.range fZ := ⟨1, rfl⟩
    have hy' : fZ ⟨y, hy⟩ ∈ Set.range fZ := ⟨⟨y, hy⟩, rfl⟩
    have hcc := hpre.subset_connectedComponent h1 hy'
    exact Subgroup.mem_centerConnectedComponent_iff.mpr ⟨hM_cent hy, hcc⟩
  refine le_antisymm hM_le_Z₂ ?_
  let H : Subgroup Z₂ := M.subgroupOf Z₂
  let _ : CommGroup Z₂ :=
    { (inferInstance : Group Z₂) with
      mul_comm := fun a b ↦ Subtype.ext <|
        Subgroup.mem_center_iff.mp (Subgroup.centerConnectedComponent_le_center G₂ b.2) a.1 }
  have hM_cl : IsClosed (M : Set G₂) := by
    rw [Subgroup.coe_map]
    exact (hZ₁_cl.isCompact.image hφ_cont).isClosed
  have hH_cl : IsClosed (H : Set Z₂) := hM_cl.preimage continuous_subtype_val
  obtain ⟨_, _, _, hsup₁, _⟩ := lie_connected_compact_levi_malcev hLie₁
  obtain ⟨_, _, _, _, hfin_Δ₂⟩ := lie_connected_compact_levi_malcev hLie₂
  let Δ₂ := Z₂ ⊓ commutator G₂
  have _ : Finite Δ₂ := hfin_Δ₂
  have hfactor₁ : ∀ g₁ : G₁, ∃ z₁ ∈ Z₁, ∃ c₁ ∈ commutator G₁, z₁ * c₁ = g₁ := by
    let P₁ : Subgroup G₁ :=
      { carrier := {x : G₁ | ∃ z₁ ∈ Z₁, ∃ c₁ ∈ commutator G₁, z₁ * c₁ = x}
        one_mem' := ⟨1, Z₁.one_mem, 1, (commutator G₁).one_mem, one_mul 1⟩
        mul_mem' := by
          rintro _ _ ⟨a₁, ha₁, b₁, hb₁, rfl⟩ ⟨a₂, ha₂, b₂, hb₂, rfl⟩
          have hc :=
            Subgroup.mem_center_iff.mp (Subgroup.centerConnectedComponent_le_center G₁ ha₂) b₁
          refine ⟨a₁ * a₂, Z₁.mul_mem ha₁ ha₂, b₁ * b₂, (commutator G₁).mul_mem hb₁ hb₂, ?_⟩
          calc
            (a₁ * a₂) * (b₁ * b₂) = a₁ * (a₂ * b₁) * b₂ := by group
            _ = a₁ * (b₁ * a₂) * b₂ := by rw [hc]
            _ = (a₁ * b₁) * (a₂ * b₂) := by group
        inv_mem' := by
          rintro _ ⟨a, ha, b, hb, rfl⟩
          have hc := Subgroup.mem_center_iff.mp
            (Subgroup.centerConnectedComponent_le_center G₁ (Z₁.inv_mem ha)) b⁻¹
          exact ⟨a⁻¹, Z₁.inv_mem ha, b⁻¹, (commutator G₁).inv_mem hb, by rw [mul_inv_rev, hc]⟩ }
    have htop : (⊤ : Subgroup G₁) ≤ P₁ :=
      hsup₁ ▸ sup_le (fun z hz ↦ ⟨z, hz, 1, (commutator G₁).one_mem, mul_one z⟩)
        (fun c hc ↦ ⟨1, Z₁.one_mem, c, hc, one_mul c⟩)
    exact fun g₁ ↦ htop (Subgroup.mem_top g₁)
  have hmap_comm : (commutator G₁).map φ ≤ commutator G₂ := by
    rw [commutator_eq_closure, MonoidHom.map_closure, Subgroup.closure_le]
    rintro _ ⟨_, ⟨a, b, rfl⟩, rfl⟩
    rw [map_commutatorElement, SetLike.mem_coe, commutator_def]
    exact Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)
  let q_map : Δ₂ → Z₂ ⧸ H := fun d ↦ QuotientGroup.mk ⟨d.1, d.2.1⟩
  have hq_surj : Function.Surjective q_map := by
    intro q
    obtain ⟨z₂, rfl⟩ := QuotientGroup.mk_surjective q
    obtain ⟨g₁, hg₁⟩ := hφ_surj z₂.1
    obtain ⟨z₁, hz₁, c₁, hc₁, rfl⟩ := hfactor₁ g₁
    rw [map_mul] at hg₁
    have hφz₁_Z₂ : φ z₁ ∈ Z₂ := hM_le_Z₂ ⟨z₁, hz₁, rfl⟩
    have hφc₁_Z₂ : φ c₁ ∈ Z₂ := by
      have heq : φ c₁ = (φ z₁)⁻¹ * z₂.1 := by rw [← hg₁, inv_mul_cancel_left]
      exact heq ▸ Z₂.mul_mem (Z₂.inv_mem hφz₁_Z₂) z₂.2
    have hφc₁_Δ₂ : φ c₁ ∈ Δ₂ := ⟨hφc₁_Z₂, hmap_comm ⟨c₁, hc₁, rfl⟩⟩
    refine ⟨⟨φ c₁, hφc₁_Δ₂⟩, ?_⟩
    change (QuotientGroup.mk ⟨φ c₁, hφc₁_Z₂⟩ : Z₂ ⧸ H) = QuotientGroup.mk z₂
    rw [QuotientGroup.eq]
    change (φ c₁)⁻¹ * z₂.1 ∈ M
    have heq : (φ c₁)⁻¹ * z₂.1 = φ z₁ := by
      rw [← hg₁]
      have hcomm : φ z₁ * φ c₁ = φ c₁ * φ z₁ :=
        (Subgroup.mem_center_iff.mp (hM_cent ⟨z₁, hz₁, rfl⟩) (φ c₁)).symm
      rw [hcomm, inv_mul_cancel_left]
    exact heq ▸ ⟨z₁, hz₁, rfl⟩
  have _ : Finite (Z₂ ⧸ H) := Finite.of_surjective q_map hq_surj
  have _ : T2Space (Z₂ ⧸ H) := inferInstance
  have _ : DiscreteTopology (Z₂ ⧸ H) := Finite.instDiscreteTopology
  have hH_open : IsOpen (H : Set Z₂) := by
    have heq : (H : Set Z₂) = (QuotientGroup.mk : Z₂ → Z₂ ⧸ H) ⁻¹' {(1 : Z₂ ⧸ H)} := by
      ext x
      simp [QuotientGroup.eq_one_iff]
    rw [heq]
    exact (isOpen_discrete _).preimage QuotientGroup.continuous_mk
  have huniv : (H : Set Z₂) = Set.univ :=
    (isClopen_iff.mp ⟨hH_cl, hH_open⟩).resolve_left (Set.nonempty_iff_ne_empty.mp ⟨1, H.one_mem⟩)
  intro z₂ hz₂
  have hmem : (⟨z₂, hz₂⟩ : Z₂) ∈ (H : Set Z₂) := huniv ▸ Set.mem_univ _
  exact hmem

/-- Every compact connected finite-dimensional smooth real Lie group `G` with `commutator G = ⊤`
has finite center `Finite (Subgroup.center G)`. -/
theorem lie_finite_center_of_commutator_eq_top {G : Type u} [Group G] [TopologicalSpace G]
    [CompactSpace G] [ConnectedSpace G] (hLie : IsFiniteDimRealLieGroup G)
    (hcomm : commutator G = ⊤) :
    Finite (Subgroup.center G) := by
  have _ : IsTopologicalGroup G := hLie.isTopologicalGroup
  obtain ⟨_, _, _, _, hfin_inter⟩ := lie_connected_compact_levi_malcev hLie
  obtain ⟨hT2, d_dim, cs, hLG⟩ := hLie
  let E := EuclideanSpace ℝ (Fin d_dim)
  let _ := hT2
  let _ := cs
  have _ : LieGroup 𝓘(ℝ, E) ∞ G := hLG
  have heq_inter : Subgroup.centerConnectedComponent G ⊓ commutator G =
      Subgroup.centerConnectedComponent G := by
    rw [hcomm, inf_top_eq]
  have _ : Finite ↥(Subgroup.centerConnectedComponent G) := by
    let e_eq := (Homeomorph.setCongr (congrArg SetLike.coe heq_inter)).toEquiv
    have _ : Finite ↥(Subgroup.centerConnectedComponent G ⊓ commutator G) := hfin_inter
    exact Finite.of_equiv _ e_eq
  have _ : DiscreteTopology ↥(Subgroup.centerConnectedComponent G) := Finite.instDiscreteTopology
  have _ : ConnectedSpace ↥(Subgroup.centerConnectedComponent G) := inferInstance
  have hZ0_bot : Subgroup.centerConnectedComponent G = ⊥ := by
    rw [eq_bot_iff]
    intro z hz
    have huniv : ({(1 : Subgroup.centerConnectedComponent G)} :
        Set (Subgroup.centerConnectedComponent G)) = Set.univ :=
      (isClopen_iff.mp ⟨isClosed_singleton, isOpen_discrete _⟩).resolve_left
        (Set.singleton_nonempty 1).ne_empty
    have hz1 : (⟨z, hz⟩ : Subgroup.centerConnectedComponent G) = 1 :=
      Set.mem_singleton_iff.mp (huniv.symm ▸ Set.mem_univ _)
    exact Subgroup.mem_bot.mpr (congrArg Subtype.val hz1)
  have hcent_alg : LieAlgebra.center ℝ (LeftInvariantDerivation 𝓘(ℝ, E) G) = ⊥ := by
    rw [eq_bot_iff]
    intro X hX
    rw [LieSubmodule.mem_bot]
    have hexp_cent : ∀ t : ℝ, lieExp (I := 𝓘(ℝ, E)) (t • X) ∈ Subgroup.center G := fun t ↦ by
      have htX : t • X ∈ lieSubalgebraOfSubgroup (I := 𝓘(ℝ, E)) (Subgroup.center G) := by
        rw [lieSubalgebraOfSubgroup_center]
        exact (LieAlgebra.center ℝ _).smul_mem t hX
      exact lieExp_mem_of_mem_lieSubalgebraOfSubgroup Subgroup.isClosed_center htX
    let γ : ℝ → Subgroup.center G := fun t ↦ ⟨lieExp (I := 𝓘(ℝ, E)) (t • X), hexp_cent t⟩
    have hγ_cont : Continuous γ :=
      ((contMDiff_lieExp (I := 𝓘(ℝ, E)) (G := G)).continuous.comp
        (continuous_id.smul continuous_const)).subtype_mk hexp_cent
    have hpre : IsPreconnected (Set.range γ) := isPreconnected_range hγ_cont
    apply oneParameterSubgroup_injective (I := 𝓘(ℝ, E)) (G := G)
    ext s
    obtain ⟨t, rfl⟩ := Multiplicative.ofAdd.surjective s
    rw [oneParameterSubgroup_apply, oneParameterSubgroup_apply, smul_zero, lieExp_zero]
    have h0 : (1 : Subgroup.center G) ∈ Set.range γ :=
      ⟨0, Subtype.ext (by
        dsimp only [γ]
        rw [zero_smul, lieExp_zero]
        rfl)⟩
    have ht : γ t ∈ Set.range γ := ⟨t, rfl⟩
    have hmem_Z0 : lieExp (I := 𝓘(ℝ, E)) (t • X) ∈ Subgroup.centerConnectedComponent G :=
      Subgroup.mem_centerConnectedComponent_iff.mpr
        ⟨hexp_cent t, hpre.subset_connectedComponent h0 ht⟩
    rw [hZ0_bot, Subgroup.mem_bot] at hmem_Z0
    exact hmem_Z0
  exact finite_center_of_center_eq_bot hcent_alg

end LieLeviMalcev

section ProjectiveLeviMalcev

/-- If `K` is a closed subgroup of a compact Hausdorff topological group `G` whose quotient image
`(QuotientGroup.mk' N) '' K` is preconnected for every Lie quotient kernel `N`, then `K` is
connected. -/
theorem connectedSpace_of_forall_isLieQuotientKernel_connected {G : Type u} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    (K : Subgroup G) (hK_closed : IsClosed (K : Set G))
    (h_img : ∀ N : Subgroup G, ∀ hN : N.IsLieQuotientKernel,
      let _ : N.Normal := hN.normal
      IsPreconnected ((QuotientGroup.mk : G → G ⧸ N) '' (K : Set G))) :
    ConnectedSpace K := by
  have _ : CompactSpace K := isCompact_iff_compactSpace.mp hK_closed.isCompact
  refine @ConnectedSpace.mk _ _ ⟨fun U V hU_open hV_open hUV ⟨x₀, _, hx₀U⟩ ⟨y₀, _, hy₀V⟩ ↦ ?_⟩
    inferInstance
  by_contra hdisj_inter
  have hUV_disj : Disjoint U V := Set.disjoint_iff_inter_eq_empty.mpr (by
    by_contra hne
    obtain ⟨z, hzU, hzV⟩ := Set.nonempty_iff_ne_empty.mpr hne
    exact hdisj_inter ⟨z, Set.mem_univ z, hzU, hzV⟩)
  have hU_compl : U = Vᶜ := by
    refine Subset.antisymm (fun z hzU hzV ↦ hUV_disj.le_bot ⟨hzU, hzV⟩) fun z hzV ↦ ?_
    rcases hUV (Set.mem_univ z) with hzU | hzV'
    · exact hzU
    · exact (hzV hzV').elim
  have hV_compl : V = Uᶜ := by
    rw [hU_compl, compl_compl]
  have hU_closed : IsClosed U := hU_compl ▸ hV_open.isClosed_compl
  have hV_closed : IsClosed V := hV_compl ▸ hU_open.isClosed_compl
  let UG : Set G := Subtype.val '' U
  let VG : Set G := Subtype.val '' V
  have hUG_comp : IsCompact UG := hU_closed.isCompact.image continuous_subtype_val
  have hVG_comp : IsCompact VG := hV_closed.isCompact.image continuous_subtype_val
  have hUG_VG_disj : Disjoint UG VG := by
    rw [Set.disjoint_left]
    rintro _ ⟨a, ha, rfl⟩ ⟨b, hb, hab⟩
    exact hUV_disj.le_bot ⟨Subtype.val_injective hab ▸ ha, hb⟩
  let W_open : Set G := (VG * UG⁻¹)ᶜ
  have hW_open : IsOpen W_open := (hVG_comp.mul hUG_comp.inv).isClosed.isOpen_compl
  have h1W : (1 : G) ∈ W_open := by
    rintro ⟨v, hv, w, hw, hvu⟩
    have hw' : w⁻¹ ∈ UG := Set.mem_inv.mp hw
    have hv_eq : v = w⁻¹ := eq_inv_of_mul_eq_one_left hvu
    exact Set.disjoint_left.mp hUG_VG_disj (hv_eq ▸ hw') hv
  obtain ⟨N, hN, hNW⟩ := peterWeyl_exists_isLieQuotientKernel_subset_nhds (hW_open.mem_nhds h1W)
  let _ : N.Normal := hN.normal
  let π : G → G ⧸ N := QuotientGroup.mk
  have hπ_cont : Continuous π := QuotientGroup.continuous_mk
  have _ : T2Space (G ⧸ N) := hN.isFiniteDimRealLieGroup.t2Space
  let UQ : Set (G ⧸ N) := π '' UG
  let VQ : Set (G ⧸ N) := π '' VG
  have hUQ_closed : IsClosed UQ := (hUG_comp.image hπ_cont).isClosed
  have hVQ_closed : IsClosed VQ := (hVG_comp.image hπ_cont).isClosed
  have hUQ_VQ_disj : Disjoint UQ VQ := by
    rw [Set.disjoint_left]
    rintro _ ⟨u, hu, rfl⟩ ⟨v, hv, hπeq⟩
    have hrel : u⁻¹ * v ∈ N := QuotientGroup.eq.mp hπeq.symm
    have hvu_mem : v * u⁻¹ ∈ N := by
      have hconj : v * u⁻¹ = v * (u⁻¹ * v) * v⁻¹ := by group
      rw [hconj]
      exact Subgroup.Normal.conj_mem _ hrel v
    exact hNW hvu_mem ⟨v, hv, u⁻¹, Set.mem_inv.mpr (by simpa using hu), rfl⟩
  let imgK : Set (G ⧸ N) := π '' (K : Set G)
  have himg_sub : imgK ⊆ UQ ∪ VQ := by
    rintro _ ⟨g, hg, rfl⟩
    rcases hUV (Set.mem_univ (⟨g, hg⟩ : K)) with hgU | hgV
    · exact Or.inl ⟨g, ⟨⟨g, hg⟩, hgU, rfl⟩, rfl⟩
    · exact Or.inr ⟨g, ⟨⟨g, hg⟩, hgV, rfl⟩, rfl⟩
  have hpre := h_img N hN
  obtain ⟨q, hq_img, hqU, hqV⟩ := hpre UQᶜ VQᶜ hUQ_closed.isOpen_compl hVQ_closed.isOpen_compl
    (fun z hz ↦ by
      rcases himg_sub hz with hzU | hzV
      · exact Or.inr (Set.disjoint_left.mp hUQ_VQ_disj hzU)
      · exact Or.inl (Set.disjoint_right.mp hUQ_VQ_disj hzV))
    ⟨π y₀.1, ⟨y₀.1, y₀.2, rfl⟩, Set.disjoint_right.mp hUQ_VQ_disj ⟨y₀.1, ⟨y₀, hy₀V, rfl⟩, rfl⟩⟩
    ⟨π x₀.1, ⟨x₀.1, x₀.2, rfl⟩, Set.disjoint_left.mp hUQ_VQ_disj ⟨x₀.1, ⟨x₀, hx₀U, rfl⟩, rfl⟩⟩
  rcases himg_sub hq_img with hqUQ | hqVQ
  · exact hqU hqUQ
  · exact hqV hqVQ

private theorem eq_of_forall_isLieQuotientKernel_mk_eq {G : Type u} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] {x y : G}
    (h : ∀ (N : Subgroup G) (hN : N.IsLieQuotientKernel),
      let _ : N.Normal := hN.normal
      (QuotientGroup.mk x : G ⧸ N) = QuotientGroup.mk y) :
    x = y := by
  by_contra hne
  have h1ne : x⁻¹ * y ≠ 1 := fun h1 ↦ hne (inv_mul_eq_one.mp h1)
  have hU : ({x⁻¹ * y}ᶜ : Set G) ∈ 𝓝 (1 : G) :=
    isClosed_singleton.isOpen_compl.mem_nhds h1ne.symm
  obtain ⟨N, hN, hNU⟩ := peterWeyl_exists_isLieQuotientKernel_subset_nhds hU
  let _ : N.Normal := hN.normal
  have hmem : x⁻¹ * y ∈ N := QuotientGroup.eq.mp (h N hN)
  exact hNU hmem rfl

/-- **Constructive proof of the Levi--Mal'cev structure theorem for connected compact groups**:
for every connected compact Hausdorff topological group `G`, `commutator G` is closed and
`IsSemisimpleConnectedCompact`, `Subgroup.centerConnectedComponent G ⊔ commutator G = ⊤`, and
`Subgroup.centerConnectedComponent G ⊓ commutator G` is totally disconnected. -/
theorem connected_compact_levi_malcev_proof (G : Type u) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [ConnectedSpace G] :
    IsClosed (commutator G : Set G) ∧
      IsSemisimpleConnectedCompact (commutator G) ∧
      Subgroup.centerConnectedComponent G ⊔ commutator G = ⊤ ∧
      TotallyDisconnectedSpace ↥(Subgroup.centerConnectedComponent G ⊓ commutator G) := by
  let J := {N : Subgroup G // N.IsLieQuotientKernel}
  obtain ⟨N_univ, hN_univ, _⟩ :=
    peterWeyl_exists_isLieQuotientKernel_subset_nhds (G := G) Filter.univ_mem
  have _ : Nonempty J := ⟨⟨N_univ, hN_univ⟩⟩
  let K_cl : Subgroup G := (commutator G).topologicalClosure
  have hK_closed : IsClosed (K_cl : Set G) := (commutator G).isClosed_topologicalClosure
  have _ : CompactSpace K_cl := isCompact_iff_compactSpace.mp hK_closed.isCompact
  have hmap_K_eq_comm : ∀ j : J,
      let _ : j.1.Normal := j.2.normal
      (QuotientGroup.mk : G → G ⧸ j.1) '' (K_cl : Set G) =
        (commutator (G ⧸ j.1) : Set (G ⧸ j.1)) := fun j ↦ by
    let _ : j.1.Normal := j.2.normal
    have _ : CompactSpace (G ⧸ j.1) := Quotient.compactSpace
    have _ : ConnectedSpace (G ⧸ j.1) :=
      (QuotientGroup.mk_surjective).connectedSpace QuotientGroup.continuous_mk
    have _ : T2Space (G ⧸ j.1) := j.2.isFiniteDimRealLieGroup.t2Space
    obtain ⟨hcl_commQ, _, _, _, _⟩ := lie_connected_compact_levi_malcev j.2.isFiniteDimRealLieGroup
    let π := QuotientGroup.mk' j.1
    have hπ_cont : Continuous π := QuotientGroup.continuous_mk
    have himg_comm : π '' (commutator G : Set G) = (commutator (G ⧸ j.1) : Set (G ⧸ j.1)) := by
      have hsub : (commutator G).map π = commutator (G ⧸ j.1) := by
        refine le_antisymm ?_ ?_
        · rw [commutator_eq_closure, MonoidHom.map_closure, Subgroup.closure_le]
          rintro _ ⟨_, ⟨a, b, rfl⟩, rfl⟩
          rw [map_commutatorElement, SetLike.mem_coe, commutator_def]
          exact Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)
        · rw [commutator_eq_closure, Subgroup.closure_le]
          rintro _ ⟨qa, qb, rfl⟩
          obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective qa
          obtain ⟨b, rfl⟩ := QuotientGroup.mk_surjective qb
          refine ⟨⁅a, b⁆, ?_, map_commutatorElement π a b⟩
          rw [commutator_def]
          exact Subgroup.commutator_mem_commutator (Subgroup.mem_top a) (Subgroup.mem_top b)
      exact congrArg SetLike.coe hsub
    have h1 : π '' (K_cl : Set G) ⊆ (commutator (G ⧸ j.1) : Set (G ⧸ j.1)) := by
      rw [Subgroup.topologicalClosure_coe]
      have hpre_cl : IsClosed (π ⁻¹' (commutator (G ⧸ j.1) : Set (G ⧸ j.1))) :=
        hcl_commQ.preimage hπ_cont
      have hsub_pre : (commutator G : Set G) ⊆ π ⁻¹' (commutator (G ⧸ j.1) : Set (G ⧸ j.1)) := by
        rw [← Set.image_subset_iff, himg_comm]
      exact Set.image_subset_iff.mpr (hpre_cl.closure_subset_iff.mpr hsub_pre)
    have h2 : (commutator (G ⧸ j.1) : Set (G ⧸ j.1)) ⊆ π '' (K_cl : Set G) := by
      rw [← himg_comm]
      exact Set.image_mono (commutator G).le_topologicalClosure
    exact Subset.antisymm h1 h2
  have _ : ConnectedSpace K_cl :=
    connectedSpace_of_forall_isLieQuotientKernel_connected K_cl hK_closed fun N hN ↦ by
      let _ : N.Normal := hN.normal
      have _ : CompactSpace (G ⧸ N) := Quotient.compactSpace
      have _ : ConnectedSpace (G ⧸ N) :=
        (QuotientGroup.mk_surjective).connectedSpace QuotientGroup.continuous_mk
      obtain ⟨_, hconnQ, _, _, _⟩ := lie_connected_compact_levi_malcev hN.isFiniteDimRealLieGroup
      rw [hmap_K_eq_comm ⟨N, hN⟩]
      exact isConnected_iff_connectedSpace.mpr hconnQ |>.isPreconnected
  have hgoto_K : ∀ x ∈ K_cl, ∃ a ∈ K_cl, ∃ b ∈ K_cl, ⁅a, b⁆ = x := fun x hx ↦ by
    let F : J → Set (K_cl × K_cl) := fun j ↦
      let _ : j.1.Normal := j.2.normal
      {p : K_cl × K_cl | (QuotientGroup.mk ⁅p.1.1, p.2.1⁆ : G ⧸ j.1) = QuotientGroup.mk x}
    have hF_cl : ∀ j : J, IsClosed (F j) := fun j ↦ by
      let _ : j.1.Normal := j.2.normal
      have _ : T2Space (G ⧸ j.1) := j.2.isFiniteDimRealLieGroup.t2Space
      have hcont : Continuous (fun p : K_cl × K_cl ↦
          (QuotientGroup.mk ⁅p.1.1, p.2.1⁆ : G ⧸ j.1)) :=
        QuotientGroup.continuous_mk.comp
          ((((continuous_subtype_val.comp continuous_fst).mul
              (continuous_subtype_val.comp continuous_snd)).mul
            (continuous_subtype_val.comp continuous_fst).inv).mul
            (continuous_subtype_val.comp continuous_snd).inv)
      exact isClosed_singleton.preimage hcont
    have hF_ne : ∀ j : J, (F j).Nonempty := fun j ↦ by
      let _ : j.1.Normal := j.2.normal
      have _ : CompactSpace (G ⧸ j.1) := Quotient.compactSpace
      have _ : ConnectedSpace (G ⧸ j.1) :=
        (QuotientGroup.mk_surjective).connectedSpace QuotientGroup.continuous_mk
      obtain ⟨_, _, hgotoQ, _, _⟩ := lie_connected_compact_levi_malcev j.2.isFiniteDimRealLieGroup
      have hxQ : (QuotientGroup.mk x : G ⧸ j.1) ∈ commutator (G ⧸ j.1) := by
        rw [← SetLike.mem_coe, ← hmap_K_eq_comm j]
        exact ⟨x, hx, rfl⟩
      obtain ⟨ua, hua, ub, hub, huab⟩ := hgotoQ _ hxQ
      have hua' : ua ∈ (QuotientGroup.mk : G → G ⧸ j.1) '' (K_cl : Set G) := by
        rw [hmap_K_eq_comm j]
        exact hua
      have hub' : ub ∈ (QuotientGroup.mk : G → G ⧸ j.1) '' (K_cl : Set G) := by
        rw [hmap_K_eq_comm j]
        exact hub
      obtain ⟨a, ha, rfl⟩ := hua'
      obtain ⟨b, hb, rfl⟩ := hub'
      refine ⟨(⟨a, ha⟩, ⟨b, hb⟩), ?_⟩
      change (QuotientGroup.mk ⁅a, b⁆ : G ⧸ j.1) = QuotientGroup.mk x
      exact (map_commutatorElement (QuotientGroup.mk' j.1) a b).trans huab
    have hF_dir : Directed (· ⊇ ·) F := fun j₁ j₂ ↦ by
      let j₃ : J := ⟨j₁.1 ⊓ j₂.1, Subgroup.IsLieQuotientKernel.inf j₁.2 j₂.2⟩
      refine ⟨j₃, fun p hp ↦ ?_, fun p hp ↦ ?_⟩
      · let _ : j₁.1.Normal := j₁.2.normal
        let _ : j₃.1.Normal := j₃.2.normal
        change (QuotientGroup.mk ⁅p.1.1, p.2.1⁆ : G ⧸ j₁.1) = QuotientGroup.mk x
        have hp' : (QuotientGroup.mk ⁅p.1.1, p.2.1⁆ : G ⧸ j₃.1) = QuotientGroup.mk x := hp
        exact QuotientGroup.eq.mpr ((QuotientGroup.eq.mp hp').1)
      · let _ : j₂.1.Normal := j₂.2.normal
        let _ : j₃.1.Normal := j₃.2.normal
        change (QuotientGroup.mk ⁅p.1.1, p.2.1⁆ : G ⧸ j₂.1) = QuotientGroup.mk x
        have hp' : (QuotientGroup.mk ⁅p.1.1, p.2.1⁆ : G ⧸ j₃.1) = QuotientGroup.mk x := hp
        exact QuotientGroup.eq.mpr ((QuotientGroup.eq.mp hp').2)
    obtain ⟨⟨a, b⟩, hab⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed F
      hF_dir hF_ne (fun j ↦ (hF_cl j).isCompact) hF_cl
    refine ⟨a.1, a.2, b.1, b.2, eq_of_forall_isLieQuotientKernel_mk_eq fun N hN ↦ ?_⟩
    exact Set.mem_iInter.mp hab ⟨N, hN⟩
  have hK_le_comm : K_cl ≤ commutator G := fun x hx ↦ by
    obtain ⟨a, _, b, _, rfl⟩ := hgoto_K x hx
    rw [commutator_def]
    exact Subgroup.commutator_mem_commutator (Subgroup.mem_top a) (Subgroup.mem_top b)
  have hcomm_eq_K : commutator G = K_cl :=
    le_antisymm (commutator G).le_topologicalClosure hK_le_comm
  have hcomm_closed : IsClosed (commutator G : Set G) := hcomm_eq_K ▸ hK_closed
  have _ : CompactSpace (commutator G) := isCompact_iff_compactSpace.mp hcomm_closed.isCompact
  have hconn_comm : ConnectedSpace (commutator G) := by
    let e_eq := Homeomorph.setCongr (congrArg SetLike.coe hcomm_eq_K.symm)
    exact e_eq.surjective.connectedSpace e_eq.continuous
  have hcomm_comm_top : commutator (commutator G) = ⊤ := eq_top_iff.mpr fun c _ ↦ by
    obtain ⟨a, ha, b, hb, hab⟩ := hgoto_K c.1 (hcomm_eq_K ▸ c.2)
    let a' : commutator G := ⟨a, hcomm_eq_K.symm ▸ ha⟩
    let b' : commutator G := ⟨b, hcomm_eq_K.symm ▸ hb⟩
    have hcc : ⁅a', b'⁆ = c := Subtype.ext hab
    rw [← hcc]
    change ⁅a', b'⁆ ∈ ⁅(⊤ : Subgroup (commutator G)), ⊤⁆
    exact Subgroup.commutator_mem_commutator (Subgroup.mem_top a') (Subgroup.mem_top b')
  have hsemi : IsSemisimpleConnectedCompact (commutator G) :=
    (isSemisimpleConnectedCompact_iff (commutator G)).mpr
      ⟨inferInstance, inferInstance, inferInstance, hconn_comm, hcomm_comm_top⟩
  let A_sub : Subgroup G :=
    { carrier := {g : G | ∀ j : J,
        let _ : j.1.Normal := j.2.normal
        (QuotientGroup.mk g : G ⧸ j.1) ∈ Subgroup.centerConnectedComponent (G ⧸ j.1)}
      one_mem' := fun j ↦ by
        let _ : j.1.Normal := j.2.normal
        exact (Subgroup.centerConnectedComponent (G ⧸ j.1)).one_mem
      mul_mem' := fun {a b} ha hb j ↦ by
        let _ : j.1.Normal := j.2.normal
        rw [QuotientGroup.mk_mul]
        exact (Subgroup.centerConnectedComponent (G ⧸ j.1)).mul_mem (ha j) (hb j)
      inv_mem' := fun {a} ha j ↦ by
        let _ : j.1.Normal := j.2.normal
        rw [QuotientGroup.mk_inv]
        exact (Subgroup.centerConnectedComponent (G ⧸ j.1)).inv_mem (ha j) }
  have hA_closed : IsClosed (A_sub : Set G) := by
    have heq : (A_sub : Set G) = ⋂ j : J,
        let _ : j.1.Normal := j.2.normal
        (QuotientGroup.mk : G → G ⧸ j.1) ⁻¹'
          (Subgroup.centerConnectedComponent (G ⧸ j.1) : Set (G ⧸ j.1)) := by
      ext g
      simp [A_sub]
    rw [heq]
    refine isClosed_iInter fun j ↦ ?_
    let _ : j.1.Normal := j.2.normal
    have _ : IsTopologicalGroup (G ⧸ j.1) := j.2.isFiniteDimRealLieGroup.isTopologicalGroup
    have _ : T2Space (G ⧸ j.1) := j.2.isFiniteDimRealLieGroup.t2Space
    exact (Subgroup.isClosed_centerConnectedComponent (G ⧸ j.1)).preimage
      QuotientGroup.continuous_mk
  have hA_cent : A_sub ≤ Subgroup.center G := fun z hz ↦ by
    rw [Subgroup.mem_center_iff]
    intro g
    refine eq_of_forall_isLieQuotientKernel_mk_eq fun N hN ↦ ?_
    let _ : N.Normal := hN.normal
    have hcz := Subgroup.centerConnectedComponent_le_center (G ⧸ N) (hz ⟨N, hN⟩)
    rw [QuotientGroup.mk_mul, QuotientGroup.mk_mul]
    exact Subgroup.mem_center_iff.mp hcz (QuotientGroup.mk g)
  have hmap_A_eq : ∀ j₀ : J,
      let _ : j₀.1.Normal := j₀.2.normal
      (QuotientGroup.mk : G → G ⧸ j₀.1) '' (A_sub : Set G) =
        (Subgroup.centerConnectedComponent (G ⧸ j₀.1) : Set (G ⧸ j₀.1)) := fun j₀ ↦ by
    let _ : j₀.1.Normal := j₀.2.normal
    refine Subset.antisymm ?_ fun w₀ hw₀ ↦ ?_
    · rintro _ ⟨z, hz, rfl⟩
      exact hz j₀
    let SubJ := {m : J // m.1 ≤ j₀.1}
    have _ : Nonempty SubJ := ⟨⟨j₀, le_rfl⟩⟩
    let C : SubJ → Set G := fun m ↦
      let _ : m.1.1.Normal := m.1.2.normal
      {g : G | (QuotientGroup.mk g : G ⧸ m.1.1) ∈
          Subgroup.centerConnectedComponent (G ⧸ m.1.1) ∧
        (QuotientGroup.mk g : G ⧸ j₀.1) = w₀}
    have hC_cl : ∀ m : SubJ, IsClosed (C m) := fun m ↦ by
      let _ : m.1.1.Normal := m.1.2.normal
      have _ : IsTopologicalGroup (G ⧸ m.1.1) := m.1.2.isFiniteDimRealLieGroup.isTopologicalGroup
      have _ : T2Space (G ⧸ m.1.1) := m.1.2.isFiniteDimRealLieGroup.t2Space
      have _ : T2Space (G ⧸ j₀.1) := j₀.2.isFiniteDimRealLieGroup.t2Space
      exact ((Subgroup.isClosed_centerConnectedComponent (G ⧸ m.1.1)).preimage
        QuotientGroup.continuous_mk).inter
        (isClosed_singleton.preimage QuotientGroup.continuous_mk)
    have hC_ne : ∀ m : SubJ, (C m).Nonempty := fun m ↦ by
      let _ : m.1.1.Normal := m.1.2.normal
      have _ : CompactSpace (G ⧸ m.1.1) := Quotient.compactSpace
      have _ : ConnectedSpace (G ⧸ m.1.1) :=
        (QuotientGroup.mk_surjective).connectedSpace QuotientGroup.continuous_mk
      have _ : CompactSpace (G ⧸ j₀.1) := Quotient.compactSpace
      have _ : ConnectedSpace (G ⧸ j₀.1) :=
        (QuotientGroup.mk_surjective).connectedSpace QuotientGroup.continuous_mk
      let tr : G ⧸ m.1.1 →* G ⧸ j₀.1 := QuotientGroup.map m.1.1 j₀.1 (MonoidHom.id G) m.2
      have htr_cont : Continuous tr :=
        (QuotientGroup.isQuotientMap_mk m.1.1).continuous_iff.mpr QuotientGroup.continuous_mk
      have htr_surj : Function.Surjective tr := fun q ↦ by
        obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
        exact ⟨QuotientGroup.mk g, rfl⟩
      have hsurj_Z := lie_surjective_map_centerConnectedComponent m.1.2.isFiniteDimRealLieGroup
        j₀.2.isFiniteDimRealLieGroup htr_cont htr_surj
      have hw₀' : w₀ ∈ (Subgroup.centerConnectedComponent (G ⧸ m.1.1)).map tr :=
        hsurj_Z.symm ▸ hw₀
      obtain ⟨u, hu, huw⟩ := hw₀'
      obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective u
      exact ⟨g, hu, huw⟩
    have hC_dir : Directed (· ⊇ ·) C := fun m₁ m₂ ↦ by
      let j₃ : J := ⟨m₁.1.1 ⊓ m₂.1.1, Subgroup.IsLieQuotientKernel.inf m₁.1.2 m₂.1.2⟩
      let m₃ : SubJ := ⟨j₃, inf_le_left.trans m₁.2⟩
      refine ⟨m₃, fun g hg ↦ ?_, fun g hg ↦ ?_⟩
      · let _ : m₁.1.1.Normal := m₁.1.2.normal
        let _ : j₃.1.Normal := j₃.2.normal
        have _ : CompactSpace (G ⧸ j₃.1) := Quotient.compactSpace
        have _ : ConnectedSpace (G ⧸ j₃.1) :=
          (QuotientGroup.mk_surjective).connectedSpace QuotientGroup.continuous_mk
        have _ : CompactSpace (G ⧸ m₁.1.1) := Quotient.compactSpace
        have _ : ConnectedSpace (G ⧸ m₁.1.1) :=
          (QuotientGroup.mk_surjective).connectedSpace QuotientGroup.continuous_mk
        let tr := QuotientGroup.map j₃.1 m₁.1.1 (MonoidHom.id G) inf_le_left
        have htr_cont : Continuous tr :=
          (QuotientGroup.isQuotientMap_mk j₃.1).continuous_iff.mpr QuotientGroup.continuous_mk
        have htr_surj : Function.Surjective tr := fun q ↦ by
          obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective q
          exact ⟨QuotientGroup.mk x, rfl⟩
        have hsurj_Z := lie_surjective_map_centerConnectedComponent j₃.2.isFiniteDimRealLieGroup
          m₁.1.2.isFiniteDimRealLieGroup htr_cont htr_surj
        exact ⟨hsurj_Z ▸ ⟨QuotientGroup.mk g, hg.1, rfl⟩, hg.2⟩
      · let _ : m₂.1.1.Normal := m₂.1.2.normal
        let _ : j₃.1.Normal := j₃.2.normal
        have _ : CompactSpace (G ⧸ j₃.1) := Quotient.compactSpace
        have _ : ConnectedSpace (G ⧸ j₃.1) :=
          (QuotientGroup.mk_surjective).connectedSpace QuotientGroup.continuous_mk
        have _ : CompactSpace (G ⧸ m₂.1.1) := Quotient.compactSpace
        have _ : ConnectedSpace (G ⧸ m₂.1.1) :=
          (QuotientGroup.mk_surjective).connectedSpace QuotientGroup.continuous_mk
        let tr := QuotientGroup.map j₃.1 m₂.1.1 (MonoidHom.id G) inf_le_right
        have htr_cont : Continuous tr :=
          (QuotientGroup.isQuotientMap_mk j₃.1).continuous_iff.mpr QuotientGroup.continuous_mk
        have htr_surj : Function.Surjective tr := fun q ↦ by
          obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective q
          exact ⟨QuotientGroup.mk x, rfl⟩
        have hsurj_Z := lie_surjective_map_centerConnectedComponent j₃.2.isFiniteDimRealLieGroup
          m₂.1.2.isFiniteDimRealLieGroup htr_cont htr_surj
        exact ⟨hsurj_Z ▸ ⟨QuotientGroup.mk g, hg.1, rfl⟩, hg.2⟩
    obtain ⟨z, hz⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed C
      hC_dir hC_ne (fun m ↦ (hC_cl m).isCompact) hC_cl
    have hz_A : z ∈ A_sub := fun j ↦ by
      let _ : j.1.Normal := j.2.normal
      let m_inf : SubJ :=
        ⟨⟨j.1 ⊓ j₀.1, Subgroup.IsLieQuotientKernel.inf j.2 j₀.2⟩, inf_le_right⟩
      let _ : m_inf.1.1.Normal := m_inf.1.2.normal
      have hzm := (Set.mem_iInter.mp hz m_inf).1
      have _ : CompactSpace (G ⧸ m_inf.1.1) := Quotient.compactSpace
      have _ : ConnectedSpace (G ⧸ m_inf.1.1) :=
        (QuotientGroup.mk_surjective).connectedSpace QuotientGroup.continuous_mk
      have _ : CompactSpace (G ⧸ j.1) := Quotient.compactSpace
      have _ : ConnectedSpace (G ⧸ j.1) :=
        (QuotientGroup.mk_surjective).connectedSpace QuotientGroup.continuous_mk
      let tr := QuotientGroup.map m_inf.1.1 j.1 (MonoidHom.id G) inf_le_left
      have htr_cont : Continuous tr :=
        (QuotientGroup.isQuotientMap_mk m_inf.1.1).continuous_iff.mpr QuotientGroup.continuous_mk
      have htr_surj : Function.Surjective tr := fun q ↦ by
        obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective q
        exact ⟨QuotientGroup.mk x, rfl⟩
      have hsurj_Z := lie_surjective_map_centerConnectedComponent m_inf.1.2.isFiniteDimRealLieGroup
        j.2.isFiniteDimRealLieGroup htr_cont htr_surj
      change (QuotientGroup.mk z : G ⧸ j.1) ∈ Subgroup.centerConnectedComponent (G ⧸ j.1)
      rw [← hsurj_Z]
      exact ⟨QuotientGroup.mk z, hzm, rfl⟩
    exact ⟨z, hz_A, (Set.mem_iInter.mp hz ⟨j₀, le_rfl⟩).2⟩
  have _ : ConnectedSpace A_sub :=
    connectedSpace_of_forall_isLieQuotientKernel_connected A_sub hA_closed fun N hN ↦ by
      let _ : N.Normal := hN.normal
      have _ : IsTopologicalGroup (G ⧸ N) := hN.isFiniteDimRealLieGroup.isTopologicalGroup
      rw [hmap_A_eq ⟨N, hN⟩, Subgroup.coe_centerConnectedComponent]
      exact isConnected_connectedComponent.isPreconnected.image Subtype.val
        continuous_subtype_val.continuousOn
  let Z₀ := Subgroup.centerConnectedComponent G
  have hA_le_Z₀ : A_sub ≤ Z₀ := by
    let fZ : A_sub → Subgroup.center G := fun a ↦ ⟨a.1, hA_cent a.2⟩
    have hfZ_cont : Continuous fZ := continuous_subtype_val.subtype_mk _
    have hpre : IsPreconnected (Set.range fZ) := isPreconnected_range hfZ_cont
    intro a ha
    have h1 : (1 : Subgroup.center G) ∈ Set.range fZ := ⟨1, rfl⟩
    have ha' : fZ ⟨a, ha⟩ ∈ Set.range fZ := ⟨⟨a, ha⟩, rfl⟩
    exact Subgroup.mem_centerConnectedComponent_iff.mpr
      ⟨hA_cent ha, hpre.subset_connectedComponent h1 ha'⟩
  have hZ₀_le_A : Z₀ ≤ A_sub := fun z hz j ↦ by
    let _ : j.1.Normal := j.2.normal
    have _ : IsTopologicalGroup (G ⧸ j.1) := j.2.isFiniteDimRealLieGroup.isTopologicalGroup
    have hcent_map : ∀ c : Subgroup.center G,
        (QuotientGroup.mk c.1 : G ⧸ j.1) ∈ Subgroup.center (G ⧸ j.1) := fun c ↦ by
      rw [Subgroup.mem_center_iff]
      intro q
      obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
      rw [← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul, Subgroup.mem_center_iff.mp c.2 g]
    let fQ : Subgroup.center G → Subgroup.center (G ⧸ j.1) := fun c ↦
      ⟨QuotientGroup.mk c.1, hcent_map c⟩
    have hfQ_cont : Continuous fQ :=
      (QuotientGroup.continuous_mk.comp continuous_subtype_val).subtype_mk _
    obtain ⟨hz_cent, hc⟩ := Subgroup.mem_centerConnectedComponent_iff.mp hz
    let c : Subgroup.center G := ⟨z, hz_cent⟩
    have hpre : IsPreconnected (fQ '' connectedComponent (1 : Subgroup.center G)) :=
      isConnected_connectedComponent.isPreconnected.image fQ hfQ_cont.continuousOn
    have h1 : (1 : Subgroup.center (G ⧸ j.1)) ∈ fQ '' connectedComponent (1 : Subgroup.center G) :=
      ⟨1, mem_connectedComponent, rfl⟩
    have hc' : fQ c ∈ fQ '' connectedComponent (1 : Subgroup.center G) := ⟨c, hc, rfl⟩
    exact Subgroup.mem_centerConnectedComponent_iff.mpr
      ⟨hcent_map c, hpre.subset_connectedComponent h1 hc'⟩
  have hA_eq_Z₀ : A_sub = Z₀ := le_antisymm hA_le_Z₀ hZ₀_le_A
  have hsup_top : Z₀ ⊔ commutator G = ⊤ := by
    let P_set : Set G := (Z₀ : Set G) * (commutator G : Set G)
    have hP_comp : IsCompact P_set :=
      (Subgroup.isClosed_centerConnectedComponent G).isCompact.mul hcomm_closed.isCompact
    have hP_closed : IsClosed P_set := hP_comp.isClosed
    have hP_dense : ∀ g : G, g ∈ closure P_set := fun g ↦ by
      rw [mem_closure_iff_nhds]
      intro U hU
      have hU1 : (fun x : G ↦ g⁻¹ * x) '' U ∈ 𝓝 (1 : G) := by
        have heq : (fun x : G ↦ g⁻¹ * x) '' U = (fun y : G ↦ g * y) ⁻¹' U := by
          ext y
          constructor
          · rintro ⟨x, hx, rfl⟩
            simpa using hx
          · intro hy
            exact ⟨g * y, hy, by group⟩
        rw [heq]
        exact (continuous_const_mul g).continuousAt.preimage_mem_nhds (by simpa using hU)
      obtain ⟨N, hN, hNU⟩ := peterWeyl_exists_isLieQuotientKernel_subset_nhds hU1
      let _ : N.Normal := hN.normal
      have _ : CompactSpace (G ⧸ N) := Quotient.compactSpace
      have _ : ConnectedSpace (G ⧸ N) :=
        (QuotientGroup.mk_surjective).connectedSpace QuotientGroup.continuous_mk
      obtain ⟨_, _, _, hsupQ, _⟩ := lie_connected_compact_levi_malcev hN.isFiniteDimRealLieGroup
      have hfacQ : ∃ zq ∈ Subgroup.centerConnectedComponent (G ⧸ N),
          ∃ cq ∈ commutator (G ⧸ N), zq * cq = (QuotientGroup.mk g : G ⧸ N) := by
        let MQ : Subgroup (G ⧸ N) :=
          { carrier := {q | ∃ zq ∈ Subgroup.centerConnectedComponent (G ⧸ N),
              ∃ cq ∈ commutator (G ⧸ N), zq * cq = q}
            one_mem' := ⟨1, Subgroup.one_mem _, 1, Subgroup.one_mem _, one_mul 1⟩
            mul_mem' := by
              rintro _ _ ⟨a₁, ha₁, b₁, hb₁, rfl⟩ ⟨a₂, ha₂, b₂, hb₂, rfl⟩
              have hc := Subgroup.mem_center_iff.mp
                (Subgroup.centerConnectedComponent_le_center (G ⧸ N) ha₂) b₁
              refine ⟨a₁ * a₂, Subgroup.mul_mem _ ha₁ ha₂,
                b₁ * b₂, Subgroup.mul_mem _ hb₁ hb₂, ?_⟩
              calc
                (a₁ * a₂) * (b₁ * b₂) = a₁ * (a₂ * b₁) * b₂ := by group
                _ = a₁ * (b₁ * a₂) * b₂ := by rw [hc]
                _ = (a₁ * b₁) * (a₂ * b₂) := by group
            inv_mem' := by
              rintro _ ⟨a, ha, b, hb, rfl⟩
              have hc := Subgroup.mem_center_iff.mp
                (Subgroup.centerConnectedComponent_le_center (G ⧸ N) (Subgroup.inv_mem _ ha)) b⁻¹
              exact ⟨a⁻¹, Subgroup.inv_mem _ ha, b⁻¹, Subgroup.inv_mem _ hb,
                by rw [mul_inv_rev, hc]⟩ }
        have htop : (⊤ : Subgroup (G ⧸ N)) ≤ MQ :=
          hsupQ ▸ sup_le (fun z hz ↦ ⟨z, hz, 1, Subgroup.one_mem _, mul_one z⟩)
            (fun c hc ↦ ⟨1, Subgroup.one_mem _, c, hc, one_mul c⟩)
        exact htop (Subgroup.mem_top _)
      obtain ⟨zq, hzq, cq, hcq, hzcq⟩ := hfacQ
      have hzq' : zq ∈ (QuotientGroup.mk : G → G ⧸ N) '' (Z₀ : Set G) := by
        rw [← hA_eq_Z₀, hmap_A_eq ⟨N, hN⟩]
        exact hzq
      have hcq' : cq ∈ (QuotientGroup.mk : G → G ⧸ N) '' (commutator G : Set G) := by
        rw [hcomm_eq_K, hmap_K_eq_comm ⟨N, hN⟩]
        exact hcq
      obtain ⟨z, hz, rfl⟩ := hzq'
      obtain ⟨c, hc, rfl⟩ := hcq'
      have hmemN : g⁻¹ * (z * c) ∈ N :=
        QuotientGroup.eq.mp (hzcq.symm.trans (map_mul (QuotientGroup.mk' N) z c).symm)
      obtain ⟨u, huU, hgu⟩ := hNU hmemN
      dsimp only at hgu
      have hu_eq : u = z * c := by
        calc
          u = g * (g⁻¹ * u) := by group
          _ = g * (g⁻¹ * (z * c)) := by rw [hgu]
          _ = z * c := by group
      exact ⟨z * c, hu_eq ▸ huU, ⟨z, hz, c, hc, rfl⟩⟩
    rw [eq_top_iff]
    intro g _
    obtain ⟨z, hz, c, hc, rfl⟩ := hP_closed.closure_eq ▸ hP_dense g
    exact Subgroup.mul_mem_sup hz hc
  have htd_inter : TotallyDisconnectedSpace ↥(Z₀ ⊓ commutator G) := by
    let F_fam : J → Type u := fun j ↦
      let _ : j.1.Normal := j.2.normal
      ↥(Subgroup.centerConnectedComponent (G ⧸ j.1) ⊓ commutator (G ⧸ j.1))
    let instTop : ∀ j : J, TopologicalSpace (F_fam j) := fun j ↦
      let _ : j.1.Normal := j.2.normal
      inferInstance
    have hTD_fam : ∀ j : J, TotallyDisconnectedSpace (F_fam j) := fun j ↦ by
      let _ : j.1.Normal := j.2.normal
      have _ : CompactSpace (G ⧸ j.1) := Quotient.compactSpace
      have _ : ConnectedSpace (G ⧸ j.1) :=
        (QuotientGroup.mk_surjective).connectedSpace QuotientGroup.continuous_mk
      have _ : T2Space (G ⧸ j.1) := j.2.isFiniteDimRealLieGroup.t2Space
      obtain ⟨_, _, _, _, hfinQ⟩ := lie_connected_compact_levi_malcev j.2.isFiniteDimRealLieGroup
      have _ : Finite (F_fam j) := hfinQ
      have _ : DiscreteTopology (F_fam j) := Finite.instDiscreteTopology
      exact inferInstance
    let emb : ↥(Z₀ ⊓ commutator G) → ∀ j : J, F_fam j := fun x j ↦
      let _ : j.1.Normal := j.2.normal
      ⟨QuotientGroup.mk x.1,
       ⟨hZ₀_le_A x.2.1 j, by
         change (QuotientGroup.mk x.1 : G ⧸ j.1) ∈ (commutator (G ⧸ j.1) : Set (G ⧸ j.1))
         rw [← hmap_K_eq_comm j, ← hcomm_eq_K]
         exact ⟨x.1, x.2.2, rfl⟩⟩⟩
    have hemb_cont : Continuous emb := continuous_pi fun j ↦ by
      let _ : j.1.Normal := j.2.normal
      exact (QuotientGroup.continuous_mk.comp continuous_subtype_val).subtype_mk _
    have hemb_inj : Function.Injective emb := fun a b hab ↦ Subtype.ext <|
      eq_of_forall_isLieQuotientKernel_mk_eq fun N hN ↦
        congrArg Subtype.val (congrFun hab ⟨N, hN⟩)
    exact ⟨fun s _ hs _ hx _ hy ↦ hemb_inj <|
      TotallyDisconnectedSpace.isTotallyDisconnected_univ (emb '' s) (Set.subset_univ _)
        (hs.image emb hemb_cont.continuousOn) ⟨_, hx, rfl⟩ ⟨_, hy, rfl⟩⟩
  exact ⟨hcomm_closed, hsemi, hsup_top, htd_inter⟩

end ProjectiveLeviMalcev

end TopologicalGroup
