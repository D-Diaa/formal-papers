module

public import PaperLib.RepresentationTheory.ModPGeometricSatake.AffineBruhat
public import PaperLib.RepresentationTheory.ModPGeometricSatake.AffineDominance
public import TauCeti.GroupTheory.TitsSystem.Bruhat.Length
public import TauCeti.NumberTheory.HeckeRing.Basic

import Mathlib.Tactic.Group

/-!
# Affine Tits System, Extended Iwahori–Bruhat Decomposition, and Cartan Decomposition

Assembles the rank-one Iwahori–Bruhat axioms of `AffineBruhat` into a full `TauCeti.TitsSystem`
on the affine Tits subgroup `G₀ = ⟨I, N₀⟩ ≤ G(F)`, extends Bruhat decomposition across the
alcove stabilizer `Ω_D` to all of `G(F)`, computes `[I : I ∩ n_a I n_a⁻¹] = |𝓀[F]|`, and
proves the spherical Cartan decomposition `G(F) = ⨆_{μ ∈ X_*(T)_-} K μ(π) K`.

1. **Affine Tits system**: `D.affineWeylSubgroupPoints F`, `D.affineTitsGroup F`,
   `D.affineTitsSystem F hπ`, and `D.affineTitsWeylEquiv F hπ`.
2. **Generation and Extended Iwahori–Bruhat**: proves `⟨I, N(F)⟩ = ⊤`,
   `existsUnique_mem_iwahoriBruhatCell`, `doubleCoset_iwahori_inj`,
   `doubleCoset_affineSimpleRep_mul_eq`, and `doubleCoset_affineSimpleRep_mul_self`.
3. **Simple Hecke degree**: `natCard_decompQuotient_affineSimpleRep`.
4. **Cartan decomposition**: `doubleCoset_integralRange_eq_iUnion_iwahori`,
   `existsUnique_antiDominant_mem_cartanCell`, and `doubleCoset_cocharacter_weylAct`.
-/

public section

open Multiplicative
open TauCeti
open RootPairing.AffineCoxeter
open AlgebraicGeometry.Parahoric
open scoped Pointwise ValuativeRel

namespace TauCeti.DynkinType.ChevalleyDatum

universe u

variable {t : DynkinType} {ht : t.Valid} (D : ChevalleyDatum t ht)

/-! ### Part 1: The Affine Tits System on `G₀ = ⟨I, N₀⟩` -/

section AffineTitsSystem

/-- The subgroup `N₀ ≤ N(F)` of elements projecting into the Coxeter affine Weyl group. -/
noncomputable def affineWeylSubgroupPoints (F : Type u) [Field F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F] : Subgroup (D.points F) :=
  (((t.rationalRootSystem ht).affineWeylGroup.subgroupOf D.extAffineWeylSubgroup).comap
    (D.affineWeylProj F)).map (D.weylSubgroup F).subtype

theorem mem_affineWeylSubgroupPoints_iff (F : Type u) [Field F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F] (g : D.points F) :
    g ∈ D.affineWeylSubgroupPoints F ↔
      ∃ hg : g ∈ D.weylSubgroup F,
        (D.affineWeylProj F ⟨g, hg⟩).1 ∈ (t.rationalRootSystem ht).affineWeylGroup := by
  simp only [affineWeylSubgroupPoints, Subgroup.mem_map, Subgroup.mem_comap,
    Subgroup.mem_subgroupOf, Subgroup.coe_subtype]
  constructor
  · rintro ⟨⟨x, hx⟩, haff, rfl⟩
    exact ⟨hx, haff⟩
  · rintro ⟨hg, haff⟩
    exact ⟨⟨g, hg⟩, haff, rfl⟩

theorem affineWeylSubgroupPoints_le_weylSubgroup (F : Type u) [Field F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F] :
    D.affineWeylSubgroupPoints F ≤ D.weylSubgroup F := by
  intro g hg
  exact ((D.mem_affineWeylSubgroupPoints_iff F g).mp hg).1

theorem affineSimpleRep_mem_affineWeylSubgroupPoints (F : Type u) [Field F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F] {π : Fˣ}
    (hπ : TauCeti.IsUniformizer (K := F) π) (a : Option (t.rationalBase ht).support) :
    (D.affineSimpleRep F π a : D.points F) ∈ D.affineWeylSubgroupPoints F := by
  let _ : Nonempty (Fin t.numRoots) := nonempty_fin_numRoots t ht
  rw [D.mem_affineWeylSubgroupPoints_iff]
  refine ⟨(D.affineSimpleRep F π a).2, ?_⟩
  rw [D.affineWeylProj_affineSimpleRep F hπ a]
  exact (affineSimpleRefl (t.rationalRootSystem ht) (t.rationalBase ht) a).2

/-- The affine Tits subgroup `G₀ = ⟨I, N₀⟩ ≤ G(F)`. -/
noncomputable def affineTitsGroup (F : Type u) [Field F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F] : Subgroup (D.points F) :=
  Subgroup.closure ((D.iwahoriSubgroup F : Set (D.points F)) ∪ D.affineWeylSubgroupPoints F)

theorem iwahoriSubgroup_le_affineTitsGroup (F : Type u) [Field F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F] :
    D.iwahoriSubgroup F ≤ D.affineTitsGroup F :=
  fun _ hx => Subgroup.subset_closure (Or.inl hx)

theorem affineWeylSubgroupPoints_le_affineTitsGroup (F : Type u) [Field F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F] :
    D.affineWeylSubgroupPoints F ≤ D.affineTitsGroup F :=
  fun _ hx => Subgroup.subset_closure (Or.inr hx)

/-- The canonical projection `N₀ →* W_aff` inside `G₀`. -/
noncomputable def affineWeylSubgroupPointsProj (F : Type u) [Field F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F] :
    (D.affineWeylSubgroupPoints F).subgroupOf (D.affineTitsGroup F) →*
      (t.rationalRootSystem ht).affineWeylGroup where
  toFun n :=
    ⟨(D.affineWeylProj F ⟨n.1.1, D.affineWeylSubgroupPoints_le_weylSubgroup F n.2⟩).1,
      ((D.mem_affineWeylSubgroupPoints_iff F n.1.1).mp n.2).2⟩
  map_one' := by
    apply Subtype.ext
    change (D.affineWeylProj F 1).1 = 1
    rw [map_one]
    rfl
  map_mul' n₁ n₂ := by
    apply Subtype.ext
    change (D.affineWeylProj F
        (⟨n₁.1.1, D.affineWeylSubgroupPoints_le_weylSubgroup F n₁.2⟩ *
          ⟨n₂.1.1, D.affineWeylSubgroupPoints_le_weylSubgroup F n₂.2⟩)).1 =
      (D.affineWeylProj F ⟨n₁.1.1, D.affineWeylSubgroupPoints_le_weylSubgroup F n₁.2⟩).1 *
      (D.affineWeylProj F ⟨n₂.1.1, D.affineWeylSubgroupPoints_le_weylSubgroup F n₂.2⟩).1
    rw [map_mul]
    rfl

theorem affineWeylSubgroupPointsProj_apply (F : Type u) [Field F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    (n : (D.affineWeylSubgroupPoints F).subgroupOf (D.affineTitsGroup F)) :
    (D.affineWeylSubgroupPointsProj F n).1 =
      (D.affineWeylProj F ⟨n.1.1, D.affineWeylSubgroupPoints_le_weylSubgroup F n.2⟩).1 :=
  (rfl)

theorem affineWeylSubgroupPointsProj_surjective (F : Type u) [Field F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F] :
    Function.Surjective (D.affineWeylSubgroupPointsProj F) := by
  intro w
  obtain ⟨n, hn⟩ := D.affineWeylProj_surjective F
    ⟨w.1, D.affineWeylGroup_le_extAffineWeylSubgroup w.2⟩
  have hn0 : (n : D.points F) ∈ D.affineWeylSubgroupPoints F :=
    (D.mem_affineWeylSubgroupPoints_iff F n.1).mpr ⟨n.2, by rw [hn]; exact w.2⟩
  refine ⟨⟨⟨n.1, D.affineWeylSubgroupPoints_le_affineTitsGroup F hn0⟩, hn0⟩, ?_⟩
  apply Subtype.ext
  rw [D.affineWeylSubgroupPointsProj_apply]
  exact congrArg Subtype.val hn

theorem ker_affineWeylSubgroupPointsProj (F : Type u) [Field F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F] :
    (D.affineWeylSubgroupPointsProj F).ker =
      ((D.iwahoriSubgroup F).subgroupOf (D.affineTitsGroup F)).subgroupOf
        ((D.affineWeylSubgroupPoints F).subgroupOf (D.affineTitsGroup F)) := by
  ext n
  simp only [MonoidHom.mem_ker, Subgroup.mem_subgroupOf]
  constructor
  · intro h
    have hval : (D.affineWeylSubgroupPointsProj F n).1 = 1 := congrArg Subtype.val h
    have h1 : D.affineWeylProj F
        ⟨n.1.1, D.affineWeylSubgroupPoints_le_weylSubgroup F n.2⟩ = 1 := Subtype.ext hval
    exact (D.affineWeylProj_eq_one_iff_mem_iwahoriSubgroup F _).mp h1
  · intro h
    apply Subtype.ext
    rw [D.affineWeylSubgroupPointsProj_apply]
    have h1 := (D.affineWeylProj_eq_one_iff_mem_iwahoriSubgroup F
      ⟨n.1.1, D.affineWeylSubgroupPoints_le_weylSubgroup F n.2⟩).mpr h
    exact congrArg Subtype.val h1

private theorem intersection_normal_affineTits (F : Type u) [Field F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F] :
    (((D.iwahoriSubgroup F).subgroupOf (D.affineTitsGroup F)).subgroupOf
      ((D.affineWeylSubgroupPoints F).subgroupOf (D.affineTitsGroup F))).Normal := by
  rw [← D.ker_affineWeylSubgroupPointsProj F]
  exact MonoidHom.normal_ker _

private noncomputable def affineWeylQuotEquiv (F : Type u) [Field F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F] :
    let _ := D.intersection_normal_affineTits F
    ((D.affineWeylSubgroupPoints F).subgroupOf (D.affineTitsGroup F) ⧸
      ((D.iwahoriSubgroup F).subgroupOf (D.affineTitsGroup F)).subgroupOf
        ((D.affineWeylSubgroupPoints F).subgroupOf (D.affineTitsGroup F))) ≃*
      (t.rationalRootSystem ht).affineWeylGroup :=
  let _ := D.intersection_normal_affineTits F
  (QuotientGroup.quotientMulEquivOfEq (D.ker_affineWeylSubgroupPointsProj F).symm).trans
    (QuotientGroup.quotientKerEquivOfSurjective (D.affineWeylSubgroupPointsProj F)
      (D.affineWeylSubgroupPointsProj_surjective F))

private theorem affineWeylQuotEquiv_mk (F : Type u) [Field F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    (n : (D.affineWeylSubgroupPoints F).subgroupOf (D.affineTitsGroup F)) :
    let _ := D.intersection_normal_affineTits F
    D.affineWeylQuotEquiv F (QuotientGroup.mk n) = D.affineWeylSubgroupPointsProj F n := by
  let _ := D.intersection_normal_affineTits F
  rfl

private theorem affineWordProd_eq_list_prod [Nonempty (Fin t.numRoots)]
    (ω : List (Option (t.rationalBase ht).support)) :
    affineWordProd (t.rationalRootSystem ht) (t.rationalBase ht) ω =
      (ω.map (affineSimpleRefl (t.rationalRootSystem ht) (t.rationalBase ht))).prod := by
  induction ω with
  | nil => rw [affineWordProd_nil, List.map_nil, List.prod_nil]
  | cons a l ih => rw [affineWordProd_cons, List.map_cons, List.prod_cons, ih]

private theorem closure_range_affineSimpleRefl [Nonempty (Fin t.numRoots)] :
    Subgroup.closure
        (Set.range (affineSimpleRefl (t.rationalRootSystem ht) (t.rationalBase ht))) = ⊤ := by
  let P := t.rationalRootSystem ht
  let rb := t.rationalBase ht
  have hgen : ∀ l : List (Option rb.support),
      affineWordProd P rb l ∈ Subgroup.closure (Set.range (affineSimpleRefl P rb)) := by
    intro l
    induction l with
    | nil => rw [affineWordProd_nil]; exact one_mem _
    | cons a l ih =>
      rw [affineWordProd_cons]
      exact mul_mem (Subgroup.subset_closure ⟨a, rfl⟩) ih
  rw [eq_top_iff]
  intro g _
  obtain ⟨ω, hprod, -⟩ := exists_affineWordProd_eq_length P rb g
  exact hprod ▸ hgen ω

private theorem doubleCoset_subgroupOf_val {G : Type*} [Group G] {H B : Subgroup G}
    (hBH : B ≤ H) (g : H) (x : H) :
    x ∈ DoubleCoset.doubleCoset g (B.subgroupOf H) (B.subgroupOf H) ↔
      (x : G) ∈ DoubleCoset.doubleCoset (g : G) B B := by
  simp only [DoubleCoset.mem_doubleCoset]
  constructor
  · rintro ⟨a, ha, b, hb, h⟩
    exact ⟨a.1, ha, b.1, hb, congrArg Subtype.val h⟩
  · rintro ⟨a, ha, b, hb, h⟩
    exact ⟨⟨a, hBH ha⟩, ha, ⟨b, hBH hb⟩, hb, Subtype.ext h⟩

/-- **The Affine Tits System** `(I, N₀)` on `G₀ = ⟨I, N₀⟩ ≤ G(F)`. -/
private noncomputable def affineTitsSystem (F : Type u) [Field F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F] {π : Fˣ}
    (hπ : TauCeti.IsUniformizer (K := F) π) :
    TauCeti.TitsSystem (D.affineTitsGroup F) where
  subgroupB := (D.iwahoriSubgroup F).subgroupOf (D.affineTitsGroup F)
  subgroupN := (D.affineWeylSubgroupPoints F).subgroupOf (D.affineTitsGroup F)
  closure_subgroupB_union_subgroupN := by
    rw [eq_top_iff]
    rintro ⟨g, hg⟩ _
    have hmem : ∀ x (hx : x ∈ D.affineTitsGroup F),
        (⟨x, hx⟩ : D.affineTitsGroup F) ∈
          Subgroup.closure
            (((D.iwahoriSubgroup F).subgroupOf (D.affineTitsGroup F) :
                Set (D.affineTitsGroup F)) ∪
              (D.affineWeylSubgroupPoints F).subgroupOf (D.affineTitsGroup F)) := by
      intro x hx
      induction hx using Subgroup.closure_induction with
      | mem y hy =>
        rcases hy with hI | hN
        · exact Subgroup.subset_closure (Or.inl hI)
        · exact Subgroup.subset_closure (Or.inr hN)
      | one => exact one_mem _
      | mul y z _ _ ihy ihz => exact mul_mem ihy ihz
      | inv y _ ihy => exact inv_mem ihy
    exact hmem g hg
  intersection_normal := D.intersection_normal_affineTits F
  simple :=
    let _ : Nonempty (Fin t.numRoots) := nonempty_fin_numRoots t ht
    let _ := D.intersection_normal_affineTits F
    Set.range fun a : Option (t.rationalBase ht).support =>
      (D.affineWeylQuotEquiv F).symm
        (affineSimpleRefl (t.rationalRootSystem ht) (t.rationalBase ht) a)
  closure_simple := by
    let _ : Nonempty (Fin t.numRoots) := nonempty_fin_numRoots t ht
    let _ := D.intersection_normal_affineTits F
    let e := D.affineWeylQuotEquiv F
    dsimp only
    have hset : (Set.range fun a : Option (t.rationalBase ht).support =>
        e.symm (affineSimpleRefl (t.rationalRootSystem ht) (t.rationalBase ht) a)) =
        e.symm.toMonoidHom ''
          Set.range (affineSimpleRefl (t.rationalRootSystem ht) (t.rationalBase ht)) := by
      ext x; simp
    rw [hset, ← MonoidHom.map_closure e.symm.toMonoidHom,
      closure_range_affineSimpleRefl (ht := ht),
      Subgroup.map_top_of_surjective _ e.symm.surjective]
  exists_simpleRep_mul_self_mem s hs := by
    let _ : Nonempty (Fin t.numRoots) := nonempty_fin_numRoots t ht
    let _ := D.intersection_normal_affineTits F
    obtain ⟨a, rfl⟩ := hs
    have hmem0 := D.affineSimpleRep_mem_affineWeylSubgroupPoints F hπ a
    let r : (D.affineWeylSubgroupPoints F).subgroupOf (D.affineTitsGroup F) :=
      ⟨⟨(D.affineSimpleRep F π a : D.points F),
        D.affineWeylSubgroupPoints_le_affineTitsGroup F hmem0⟩, hmem0⟩
    refine ⟨r, ?_, ?_⟩
    · apply (D.affineWeylQuotEquiv F).injective
      rw [D.affineWeylQuotEquiv_mk, MulEquiv.apply_symm_apply]
      apply Subtype.ext
      rw [D.affineWeylSubgroupPointsProj_apply]
      exact D.affineWeylProj_affineSimpleRep F hπ a
    · exact D.affineSimpleRep_mul_self_mem_iwahoriSubgroup F hπ a
  mul_doubleCoset_subset s hs := by
    let _ : Nonempty (Fin t.numRoots) := nonempty_fin_numRoots t ht
    let _ := D.intersection_normal_affineTits F
    obtain ⟨a, rfl⟩ := hs
    have hmem0 := D.affineSimpleRep_mem_affineWeylSubgroupPoints F hπ a
    let r : (D.affineWeylSubgroupPoints F).subgroupOf (D.affineTitsGroup F) :=
      ⟨⟨(D.affineSimpleRep F π a : D.points F),
        D.affineWeylSubgroupPoints_le_affineTitsGroup F hmem0⟩, hmem0⟩
    refine ⟨r, ?_, fun w => ?_⟩
    · apply (D.affineWeylQuotEquiv F).injective
      rw [D.affineWeylQuotEquiv_mk, MulEquiv.apply_symm_apply]
      apply Subtype.ext
      rw [D.affineWeylSubgroupPointsProj_apply]
      exact D.affineWeylProj_affineSimpleRep F hπ a
    · rintro x ⟨y₁, hy₁, y₂, hy₂, rfl⟩
      have hBI := D.iwahoriSubgroup_le_affineTitsGroup F
      have hy₁' := (doubleCoset_subgroupOf_val hBI r.1 y₁).mp hy₁
      have hy₂' := (doubleCoset_subgroupOf_val hBI w.1 y₂).mp hy₂
      let nw : D.weylSubgroup F := ⟨w.1.1, D.affineWeylSubgroupPoints_le_weylSubgroup F w.2⟩
      have hsub := D.mul_doubleCoset_subset_affineSimpleRep F hπ a nw
        ⟨y₁.1, hy₁', y₂.1, hy₂', rfl⟩
      rcases hsub with hleft | hright
      · exact Or.inl ((doubleCoset_subgroupOf_val hBI (r * w).1 (y₁ * y₂)).mpr hleft)
      · exact Or.inr ((doubleCoset_subgroupOf_val hBI w.1 (y₁ * y₂)).mpr hright)
  exists_conj_not_mem s hs := by
    let _ : Nonempty (Fin t.numRoots) := nonempty_fin_numRoots t ht
    let _ := D.intersection_normal_affineTits F
    obtain ⟨a, rfl⟩ := hs
    have hmem0 := D.affineSimpleRep_mem_affineWeylSubgroupPoints F hπ a
    let r : (D.affineWeylSubgroupPoints F).subgroupOf (D.affineTitsGroup F) :=
      ⟨⟨(D.affineSimpleRep F π a : D.points F),
        D.affineWeylSubgroupPoints_le_affineTitsGroup F hmem0⟩, hmem0⟩
    obtain ⟨b, hbI, hnot⟩ := D.exists_conj_not_mem_affineSimpleRep F hπ a
    refine ⟨r, ?_, ⟨⟨b, D.iwahoriSubgroup_le_affineTitsGroup F hbI⟩, hbI⟩, hnot⟩
    apply (D.affineWeylQuotEquiv F).injective
    rw [D.affineWeylQuotEquiv_mk, MulEquiv.apply_symm_apply]
    apply Subtype.ext
    rw [D.affineWeylSubgroupPointsProj_apply]
    exact D.affineWeylProj_affineSimpleRep F hπ a

private noncomputable def affineTitsWeylEquiv (F : Type u) [Field F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F] {π : Fˣ}
    (hπ : TauCeti.IsUniformizer (K := F) π) :
    (D.affineTitsSystem F hπ).WeylGroup ≃* (t.rationalRootSystem ht).affineWeylGroup :=
  D.affineWeylQuotEquiv F

private theorem affineTitsWeylEquiv_mk (F : Type u) [Field F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F] {π : Fˣ}
    (hπ : TauCeti.IsUniformizer (K := F) π)
    (n : (D.affineTitsSystem F hπ).subgroupN) :
    (D.affineTitsWeylEquiv F hπ (QuotientGroup.mk n)).1 =
      (D.affineWeylProj F ⟨n.1.1, D.affineWeylSubgroupPoints_le_weylSubgroup F n.2⟩).1 :=
  rfl

private theorem mem_affineTitsSystem_simple_iff (F : Type u) [Field F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F] {π : Fˣ}
    (hπ : TauCeti.IsUniformizer (K := F) π) (s : (D.affineTitsSystem F hπ).WeylGroup) :
    let _ : Nonempty (Fin t.numRoots) := nonempty_fin_numRoots t ht
    s ∈ (D.affineTitsSystem F hπ).simple ↔
      ∃ a : Option (t.rationalBase ht).support,
        D.affineTitsWeylEquiv F hπ s =
          affineSimpleRefl (t.rationalRootSystem ht) (t.rationalBase ht) a := by
  let _ : Nonempty (Fin t.numRoots) := nonempty_fin_numRoots t ht
  let _ := D.intersection_normal_affineTits F
  constructor
  · rintro ⟨a, rfl⟩
    exact ⟨a, (D.affineTitsWeylEquiv F hπ).apply_symm_apply _⟩
  · rintro ⟨a, ha⟩
    refine ⟨a, (D.affineTitsWeylEquiv F hπ).injective ?_⟩
    change D.affineWeylQuotEquiv F
        ((D.affineWeylQuotEquiv F).symm
          (affineSimpleRefl (t.rationalRootSystem ht) (t.rationalBase ht) a)) =
      D.affineTitsWeylEquiv F hπ s
    rw [MulEquiv.apply_symm_apply, ← ha]

private theorem wordLength_affineTitsSystem_eq (F : Type u) [Field F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F] {π : Fˣ}
    (hπ : TauCeti.IsUniformizer (K := F) π) (w : (D.affineTitsSystem F hπ).WeylGroup) :
    (D.affineTitsSystem F hπ).simpleGenerators.wordLength w =
      (affineCoxeterSystemD t ht).length (D.affineTitsWeylEquiv F hπ w) := by
  let _ : Nonempty (Fin t.numRoots) := nonempty_fin_numRoots t ht
  let P := t.rationalRootSystem ht
  let rb := t.rationalBase ht
  let T := D.affineTitsSystem F hπ
  let e := D.affineTitsWeylEquiv F hπ
  refine le_antisymm ?_ ?_
  · obtain ⟨ω, hprod, hlen⟩ := exists_affineWordProd_eq_length P rb (e w)
    rw [T.wordLength_le_iff]
    refine ⟨ω.map fun a => e.symm (affineSimpleRefl P rb a), ?_, ?_, ?_⟩
    · intro s hs
      obtain ⟨a, -, rfl⟩ := List.mem_map.mp hs
      exact ⟨a, rfl⟩
    · rw [List.length_map, hlen, length_affineCoxeterSystem]
    · rw [show (ω.map fun a => e.symm (affineSimpleRefl P rb a)) =
          (ω.map (affineSimpleRefl P rb)).map e.symm by rw [List.map_map]; rfl,
        ← map_list_prod e.symm, ← affineWordProd_eq_list_prod (ht := ht) ω, hprod,
        MulEquiv.symm_apply_apply]
  · obtain ⟨l, hl, hlen, hprod⟩ := T.exists_prod_eq_of_wordLength w
    have hch : ∀ s : T.simple, ∃ a : Option rb.support, e s.1 = affineSimpleRefl P rb a :=
      fun s => (D.mem_affineTitsSystem_simple_iff F hπ s.1).mp s.2
    choose a ha using hch
    let ω : List (Option rb.support) := l.attach.map fun x => a ⟨x.1, hl x.1 x.2⟩
    have hω_prod : affineWordProd P rb ω = e w := by
      rw [affineWordProd_eq_list_prod (ht := ht) ω, ← hprod, map_list_prod e]
      congr 1
      rw [List.map_map]
      have hfn : (affineSimpleRefl P rb ∘ fun x : {x // x ∈ l} => a ⟨x.1, hl x.1 x.2⟩) =
          fun x : {x // x ∈ l} => e x.1 := by
        funext x
        exact (ha ⟨x.1, hl x.1 x.2⟩).symm
      rw [hfn]
      simpa only [List.map_map, Function.comp_def] using
        congrArg (List.map e) (List.attach_map_subtype_val l)
    rw [length_affineCoxeterSystem, ← hω_prod]
    calc alcoveLength P rb (affineWordProd P rb ω).1
        ≤ ω.length := alcoveLength_affineWordProd_le P rb ω
      _ = l.length := by simp [ω]
      _ = T.simpleGenerators.wordLength w := hlen

end AffineTitsSystem

/-! ### Part 2: Generation `⟨I, N(F)⟩ = ⊤` and Extended Iwahori–Bruhat Decomposition -/

section ExtendedBruhat

/-- The Iwahori subgroup `I` and the monomial subgroup `N(F)` generate `G(F)`. -/
theorem closure_iwahori_weylSubgroup_eq_top (F : Type u) [Field F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F] :
    Subgroup.closure ((D.iwahoriSubgroup F : Set (D.points F)) ∪ D.weylSubgroup F) = ⊤ := by
  let H := Subgroup.closure ((D.iwahoriSubgroup F : Set (D.points F)) ∪ D.weylSubgroup F)
  have hI : D.iwahoriSubgroup F ≤ H := fun _ hx => Subgroup.subset_closure (Or.inl hx)
  have hN : D.weylSubgroup F ≤ H := fun _ hx => Subgroup.subset_closure (Or.inr hx)
  rw [eq_top_iff, ← D.generatedSubgroup_eq_top_of_isLocalRing F, D.generatedSubgroup_le_iff F]
  refine ⟨fun γ u => ?_, fun s => hN (D.torusPoints_mem_weylSubgroup F s)⟩
  obtain ⟨w, i, hwi⟩ := exists_weylGroupToPerm_simpleIndex_eq (t := t) (ht := ht) γ
  obtain ⟨ε, hε⟩ := D.weylRep_conj_rootSubgroupPoints F w (t.simpleIndex ht i)
  rw [hwi] at hε
  have hsimple : ∀ r : F, D.rootSubgroupPoints (t.simpleIndex ht i) F (ofAdd r) ∈ H := by
    intro r
    by_cases hr : r = 0
    · subst hr
      change D.rootSubgroupPoints (t.simpleIndex ht i) F 1 ∈ H
      rw [map_one]
      exact one_mem H
    · obtain ⟨π, hπ⟩ := TauCeti.exists_isUniformizer F
      obtain ⟨ϖ, _, hϖπ⟩ := (TauCeti.isUniformizer_iff_exists_irreducible F π).mp hπ
      let u0 : Fˣ := Units.mk0 r hr
      let v : ℤ := (TauCeti.normalizedValuation F u0).toAdd
      let n : ℕ := (-v).toNat
      let s : Fin t.rank → Fˣ := D.simpleCorootParameter i F (π ^ n)
      have hsH : D.torusPoints F s ∈ H := hN (D.torusPoints_mem_weylSubgroup F s)
      have hch : torusCharacter s (D.coordinateRoot (t.simpleIndex ht i)) = π ^ (2 * n) := by
        rw [torusCharacter_def]
        have hdot : D.coordinateRoot (t.simpleIndex ht i) ⬝ᵥ D.simpleCorootCoord i = 2 := by
          rw [D.coordinateRoot_dotProduct_simpleCorootCoord]; simp
        have hprod : ∏ k : Fin t.rank, s k ^ D.coordinateRoot (t.simpleIndex ht i) k =
            (π ^ n) ^ (∑ k : Fin t.rank,
              D.coordinateRoot (t.simpleIndex ht i) k * D.simpleCorootCoord i k) := by
          trans ∏ k : Fin t.rank,
              (π ^ n) ^ (D.coordinateRoot (t.simpleIndex ht i) k * D.simpleCorootCoord i k)
          · refine Finset.prod_congr rfl fun k _ => ?_
            simp only [s, D.simpleCorootParameter_apply, ← zpow_mul, mul_comm,
              D.simpleCorootCoord_apply]
          · clear hdot
            classical
            induction (Finset.univ : Finset (Fin t.rank)) using Finset.induction_on with
            | empty => simp
            | insert a S ha ih =>
              rw [Finset.prod_insert ha, Finset.sum_insert ha, zpow_add, ih]
        rw [hprod]
        change (π ^ n) ^ (D.coordinateRoot (t.simpleIndex ht i) ⬝ᵥ D.simpleCorootCoord i) = _
        rw [hdot, show (2 : ℤ) = ((2 : ℕ) : ℤ) from rfl, zpow_natCast, ← pow_mul, mul_comm]
      have hconj := D.torusPoints_conj_rootSubgroupPoints (t.simpleIndex ht i) F s r
      rw [hch] at hconj
      have hw_val : TauCeti.normalizedValuation F (π ^ (-v) * u0) = 1 := by
        rw [map_mul, map_zpow, (TauCeti.isUniformizer_def π).mp hπ, ← ofAdd_zsmul, zsmul_eq_mul,
          mul_one]
        apply toAdd.injective
        simp [v]
      have hw_int : ((π ^ (-v) * u0 : Fˣ) : F) ∈ 𝒪[F] :=
        (Valuation.mem_integer_iff _ _).mpr
          ((TauCeti.normalizedValuation_eq_one_iff _).mp hw_val).le
      let m : ℕ := ((2 * n : ℕ) + v).toNat
      have hm_eq : (m : ℤ) = (2 * n : ℕ) + v := Int.toNat_of_nonneg (by omega)
      have hprod_int : ((π ^ (2 * n) : Fˣ) : F) * r ∈ 𝒪[F] := by
        have heq : ((π ^ (2 * n) : Fˣ) : F) * r =
            ((ϖ ^ m : 𝒪[F]) : F) * ((π ^ (-v) * u0 : Fˣ) : F) := by
          have hexp : ((2 * n : ℕ) : ℤ) + v + -v = (2 * n : ℕ) := by ring
          have hpow : (π ^ (2 * n) : Fˣ) * u0 = (π ^ (m : ℤ)) * (π ^ (-v) * u0) := by
            rw [← mul_assoc, ← zpow_add, hm_eq, hexp, zpow_natCast]
          have hval := congrArg Units.val hpow
          simpa only [Units.val_mul, zpow_natCast, Units.val_pow_eq_pow_val, Subring.coe_pow,
            hϖπ, u0, Units.val_mk0] using hval
        rw [heq]
        exact mul_mem (ϖ ^ m).2 hw_int
      have hmemI : D.rootSubgroupPoints (t.simpleIndex ht i) F
            (ofAdd (((π ^ (2 * n) : Fˣ) : F) * r)) ∈ D.iwahoriSubgroup F := by
        have hsupp : t.simpleIndex ht i ∈ (t.rationalBase ht).support := by
          rw [← t.coe_simpleSupportEquiv ht i]
          exact (t.simpleSupportEquiv ht i).2
        have hpos := (mem_posRoots (t.rationalRootSystem ht) (t.rationalBase ht) _).mpr
          ((t.rationalBase ht).isPos_of_mem_support hsupp)
        exact (D.rootSubgroupPoints_mem_iwahoriSubgroup_iff_pos F hpos _).mpr hprod_int
      have hmemH : D.torusPoints F s * D.rootSubgroupPoints (t.simpleIndex ht i) F (ofAdd r) *
          (D.torusPoints F s)⁻¹ ∈ H := by
        rw [hconj]; exact hI hmemI
      have hre : D.rootSubgroupPoints (t.simpleIndex ht i) F (ofAdd r) =
          (D.torusPoints F s)⁻¹ *
            (D.torusPoints F s * D.rootSubgroupPoints (t.simpleIndex ht i) F (ofAdd r) *
              (D.torusPoints F s)⁻¹) *
            D.torusPoints F s := by group
      rw [hre]
      exact mul_mem (mul_mem (inv_mem hsH) hmemH) hsH
  have hεu : D.rootSubgroupPoints γ F u =
      D.weylRep F w *
        D.rootSubgroupPoints (t.simpleIndex ht i) F
          (ofAdd (((ε⁻¹ : ℤˣ) : ℤ) * (toAdd u : F))) *
        (D.weylRep F w)⁻¹ := by
    rw [hε]
    congr 1
    apply toAdd.injective
    rw [toAdd_ofAdd, ← mul_assoc, ← Int.cast_mul]
    have hmul : ((ε : ℤ) * ((ε⁻¹ : ℤˣ) : ℤ)) = 1 := by
      exact_mod_cast Units.mul_inv ε
    rw [hmul, Int.cast_one, one_mul]
  rw [hεu]
  have hwH : D.weylRep F w ∈ H := hN (D.weylRep_mem_weylSubgroup F w)
  exact mul_mem (mul_mem hwH (hsimple _)) (inv_mem hwH)

/-- Chosen representative in `N(F)` of an extended affine Weyl element `x ∈ W_D`. -/
noncomputable def extWeylRep (F : Type u) [Field F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F] (x : D.extAffineWeylSubgroup) :
    D.weylSubgroup F :=
  Function.surjInv (D.affineWeylProj_surjective F) x

@[simp]
theorem affineWeylProj_extWeylRep (F : Type u) [Field F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F] (x : D.extAffineWeylSubgroup) :
    D.affineWeylProj F (D.extWeylRep F x) = x :=
  Function.surjInv_eq (D.affineWeylProj_surjective F) x

/-- Elements of `N(F)` with the same image in `W_D` define the same `I`-double coset. -/
theorem doubleCoset_iwahori_eq_of_affineWeylProj_eq (F : Type u) [Field F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F] {n₁ n₂ : D.weylSubgroup F}
    (h : D.affineWeylProj F n₁ = D.affineWeylProj F n₂) :
    DoubleCoset.doubleCoset (n₁ : D.points F) (D.iwahoriSubgroup F) (D.iwahoriSubgroup F) =
      DoubleCoset.doubleCoset (n₂ : D.points F) (D.iwahoriSubgroup F) (D.iwahoriSubgroup F) := by
  have hker : ((n₁⁻¹ * n₂ : D.weylSubgroup F) : D.points F) ∈ D.iwahoriSubgroup F := by
    rw [← D.affineWeylProj_eq_one_iff_mem_iwahoriSubgroup F, map_mul, map_inv, h, inv_mul_cancel]
  apply DoubleCoset.doubleCoset_eq_of_mem
  refine DoubleCoset.mem_doubleCoset.mpr
    ⟨1, one_mem _, ((n₁⁻¹ * n₂ : D.weylSubgroup F) : D.points F)⁻¹, inv_mem hker, ?_⟩
  simp only [Subgroup.coe_mul, Subgroup.coe_inv]
  group

/-- The extended affine simple reflection `s_a` as an element of `D.extAffineWeylSubgroup`. -/
noncomputable def affineSimpleExt (a : Option (t.rationalBase ht).support) :
    D.extAffineWeylSubgroup :=
  let _ : Nonempty (Fin t.numRoots) := nonempty_fin_numRoots t ht
  ⟨(affineSimpleRefl (t.rationalRootSystem ht) (t.rationalBase ht) a).1,
    D.affineWeylGroup_le_extAffineWeylSubgroup
      (affineSimpleRefl (t.rationalRootSystem ht) (t.rationalBase ht) a).2⟩

theorem extAffineWeylEquiv_affineSimpleExt (a : Option (t.rationalBase ht).support) :
    let _ : Nonempty (Fin t.numRoots) := nonempty_fin_numRoots t ht
    D.extAffineWeylEquiv (D.affineSimpleExt a) =
      SemidirectProduct.inl (affineSimpleRefl (t.rationalRootSystem ht) (t.rationalBase ht) a) :=
  D.extAffineWeylEquiv_inl_of_mem_affineWeylGroup _

theorem affineWeylProj_affineSimpleRep_eq (F : Type u) [Field F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F] {π : Fˣ}
    (hπ : TauCeti.IsUniformizer (K := F) π) (a : Option (t.rationalBase ht).support) :
    D.affineWeylProj F (D.affineSimpleRep F π a) = D.affineSimpleExt a :=
  Subtype.ext (D.affineWeylProj_affineSimpleRep F hπ a)

/-- Any `m ∈ N(F)` lifting an alcove stabilizer element normalizes `G₀`. -/
theorem conj_mem_affineTitsGroup_of_mem_alcoveStab (F : Type u) [Field F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F] {m : D.weylSubgroup F}
    (hm : (D.affineWeylProj F m).1 ∈ D.alcoveStabSubgroup) {g : D.points F}
    (hg : g ∈ D.affineTitsGroup F) :
    (m : D.points F) * g * (m : D.points F)⁻¹ ∈ D.affineTitsGroup F := by
  have hmI := D.mem_normalizer_iwahoriSubgroup_of_mem_alcoveStabSubgroup F hm
  induction hg using Subgroup.closure_induction with
  | mem x hx =>
    rcases hx with hI | hN
    · exact D.iwahoriSubgroup_le_affineTitsGroup F ((hmI x).mp hI)
    · obtain ⟨hxW, hxAff⟩ := (D.mem_affineWeylSubgroupPoints_iff F x).mp hN
      have hconjN :
          (m : D.points F) * x * (m : D.points F)⁻¹ ∈ D.affineWeylSubgroupPoints F := by
        rw [D.mem_affineWeylSubgroupPoints_iff]
        let n : D.weylSubgroup F := ⟨x, hxW⟩
        refine ⟨(m * n * m⁻¹).2, ?_⟩
        change (D.affineWeylProj F (m * n * m⁻¹)).1 ∈ (t.rationalRootSystem ht).affineWeylGroup
        rw [map_mul, map_mul, map_inv]
        let ω : D.alcoveStabSubgroup := ⟨(D.affineWeylProj F m).1, hm⟩
        let u : (t.rationalRootSystem ht).affineWeylGroup := ⟨(D.affineWeylProj F n).1, hxAff⟩
        let α := diagramAutHom (affineCoxeterSystemD t ht) D.alcoveStabToPerm
          D.isDiagramAutomorphism_alcoveStabToPerm
        have hact := D.diagramAutHom_alcoveStab_coe ω u
        have heq : (D.affineWeylProj F m * D.affineWeylProj F n * (D.affineWeylProj F m)⁻¹).1 =
            (α ω u).1 := by
          rw [hact]; rfl
        rw [heq]
        exact (α ω u).2
      exact D.affineWeylSubgroupPoints_le_affineTitsGroup F hconjN
  | one => simp
  | mul x y _ _ ihx ihy =>
    have hre : (m : D.points F) * (x * y) * (m : D.points F)⁻¹ =
        ((m : D.points F) * x * (m : D.points F)⁻¹) *
        ((m : D.points F) * y * (m : D.points F)⁻¹) := by group
    rw [hre]
    exact mul_mem ihx ihy
  | inv x _ ihx =>
    have hre : (m : D.points F) * x⁻¹ * (m : D.points F)⁻¹ =
        ((m : D.points F) * x * (m : D.points F)⁻¹)⁻¹ := by group
    rw [hre]
    exact inv_mem ihx

theorem exists_affineTitsGroup_mul_alcoveStab (F : Type u) [Field F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F] (g : D.points F) :
    ∃ (h : D.affineTitsGroup F) (ω : D.alcoveStabSubgroup),
      g = (h : D.points F) *
        (D.extWeylRep F ⟨ω.1, D.alcoveStabSubgroup_le_extAffineWeylSubgroup ω.2⟩ :
          D.points F) := by
  let m : D.alcoveStabSubgroup → D.weylSubgroup F := fun ω =>
    D.extWeylRep F ⟨ω.1, D.alcoveStabSubgroup_le_extAffineWeylSubgroup ω.2⟩
  have hm_proj : ∀ ω : D.alcoveStabSubgroup, (D.affineWeylProj F (m ω)).1 = ω.1 := fun ω =>
    congrArg Subtype.val (D.affineWeylProj_extWeylRep F _)
  have hm_stab :
      ∀ ω : D.alcoveStabSubgroup, (D.affineWeylProj F (m ω)).1 ∈ D.alcoveStabSubgroup :=
    fun ω => by rw [hm_proj]; exact ω.2
  have hker_mem : ∀ n : D.weylSubgroup F, D.affineWeylProj F n = 1 →
      (n : D.points F) ∈ D.affineTitsGroup F := fun n hn =>
    D.iwahoriSubgroup_le_affineTitsGroup F
      ((D.affineWeylProj_eq_one_iff_mem_iwahoriSubgroup F n).mp hn)
  let S : Subgroup (D.points F) :=
    { carrier := {x | ∃ (h : D.affineTitsGroup F) (ω : D.alcoveStabSubgroup),
        x = (h : D.points F) * (m ω : D.points F)}
      one_mem' := by
        have hm1 : ((m 1 : D.weylSubgroup F) : D.points F) ∈ D.affineTitsGroup F :=
          hker_mem (m 1) (Subtype.ext (hm_proj 1))
        exact ⟨⟨(m 1 : D.points F)⁻¹, inv_mem hm1⟩, 1, by simp⟩
      mul_mem' := by
        rintro _ _ ⟨h₁, ω₁, rfl⟩ ⟨h₂, ω₂, rfl⟩
        have hconj := D.conj_mem_affineTitsGroup_of_mem_alcoveStab F (hm_stab ω₁) h₂.2
        have hdiff :
            ((m ω₁ * m ω₂ * (m (ω₁ * ω₂))⁻¹ : D.weylSubgroup F) : D.points F) ∈
              D.affineTitsGroup F := by
          apply hker_mem
          apply Subtype.ext
          simp only [map_mul, map_inv, Subgroup.coe_mul, Subgroup.coe_inv, hm_proj,
            Subgroup.coe_one]
          group
        refine ⟨⟨h₁.1 * ((m ω₁ : D.points F) * h₂.1 * (m ω₁ : D.points F)⁻¹) *
            ((m ω₁ * m ω₂ * (m (ω₁ * ω₂))⁻¹ : D.weylSubgroup F) : D.points F),
          mul_mem (mul_mem h₁.2 hconj) hdiff⟩, ω₁ * ω₂, ?_⟩
        simp only [Subgroup.coe_mul, Subgroup.coe_inv]
        group
      inv_mem' := by
        rintro _ ⟨h, ω, rfl⟩
        have hminv_stab : (D.affineWeylProj F (m ω)⁻¹).1 ∈ D.alcoveStabSubgroup := by
          rw [map_inv]; exact inv_mem (hm_stab ω)
        have hconj := D.conj_mem_affineTitsGroup_of_mem_alcoveStab F hminv_stab (inv_mem h.2)
        have hdiff : (((m ω)⁻¹ * (m ω⁻¹)⁻¹ : D.weylSubgroup F) : D.points F) ∈
            D.affineTitsGroup F := by
          apply hker_mem
          apply Subtype.ext
          simp only [map_mul, map_inv, Subgroup.coe_mul, Subgroup.coe_inv, hm_proj,
            Subgroup.coe_one]
          group
        refine ⟨⟨((m ω)⁻¹ : D.weylSubgroup F).1 * h.1⁻¹ *
              ((m ω)⁻¹ : D.weylSubgroup F).1⁻¹ *
            (((m ω)⁻¹ * (m ω⁻¹)⁻¹ : D.weylSubgroup F) : D.points F),
          mul_mem hconj hdiff⟩, ω⁻¹, ?_⟩
        simp only [Subgroup.coe_mul, Subgroup.coe_inv, inv_inv]
        group }
  have hS_top : S = ⊤ := by
    rw [eq_top_iff, ← D.closure_iwahori_weylSubgroup_eq_top F, Subgroup.closure_le]
    rintro x (hI | hN)
    · have hm1 : ((m 1 : D.weylSubgroup F) : D.points F) ∈ D.affineTitsGroup F :=
        hker_mem (m 1) (Subtype.ext (hm_proj 1))
      refine ⟨⟨x * (m 1 : D.points F)⁻¹,
        mul_mem (D.iwahoriSubgroup_le_affineTitsGroup F hI) (inv_mem hm1)⟩, 1, by group⟩
    · let n : D.weylSubgroup F := ⟨x, hN⟩
      let p := D.extAffineWeylEquiv (D.affineWeylProj F n)
      have hprod : p.left.1 * p.right.1 = (D.affineWeylProj F n).1 :=
        D.extAffineWeylEquiv_coe_mul _
      have hu : ((n * (m p.right)⁻¹ : D.weylSubgroup F) : D.points F) ∈
          D.affineWeylSubgroupPoints F := by
        rw [D.mem_affineWeylSubgroupPoints_iff]
        refine ⟨(n * (m p.right)⁻¹).2, ?_⟩
        change (D.affineWeylProj F (n * (m p.right)⁻¹)).1 ∈
          (t.rationalRootSystem ht).affineWeylGroup
        rw [map_mul, map_inv, Subgroup.coe_mul, Subgroup.coe_inv, hm_proj, ← hprod]
        simp
      refine ⟨⟨((n * (m p.right)⁻¹ : D.weylSubgroup F) : D.points F),
        D.affineWeylSubgroupPoints_le_affineTitsGroup F hu⟩, p.right, ?_⟩
      simp only [Subgroup.coe_mul, Subgroup.coe_inv, n]
      group
  have hgS : g ∈ S := by rw [hS_top]; trivial
  exact hgS

private theorem doubleCoset_iwahori_mul_alcoveStab (F : Type u) [Field F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F] (g : D.points F)
    {m : D.weylSubgroup F} (hm : (D.affineWeylProj F m).1 ∈ D.alcoveStabSubgroup) :
    DoubleCoset.doubleCoset g (D.iwahoriSubgroup F) (D.iwahoriSubgroup F) * {(m : D.points F)} =
      DoubleCoset.doubleCoset (g * (m : D.points F))
        (D.iwahoriSubgroup F) (D.iwahoriSubgroup F) := by
  have hmI := D.mem_normalizer_iwahoriSubgroup_of_mem_alcoveStabSubgroup F hm
  ext x
  simp only [Set.mem_mul, Set.mem_singleton_iff, DoubleCoset.mem_doubleCoset]
  constructor
  · rintro ⟨_, ⟨i₁, hi₁, i₂, hi₂, rfl⟩, _, rfl, rfl⟩
    refine ⟨i₁, hi₁, (m : D.points F)⁻¹ * i₂ * (m : D.points F), ?_, by group⟩
    have hinv : (m : D.points F) * ((m : D.points F)⁻¹ * i₂ * (m : D.points F)) *
        (m : D.points F)⁻¹ ∈ D.iwahoriSubgroup F := by
      have heq : (m : D.points F) * ((m : D.points F)⁻¹ * i₂ * (m : D.points F)) *
          (m : D.points F)⁻¹ = i₂ := by group
      rw [heq]; exact hi₂
    exact (hmI _).mpr hinv
  · rintro ⟨i₁, hi₁, i₂, hi₂, rfl⟩
    refine ⟨i₁ * g * ((m : D.points F) * i₂ * (m : D.points F)⁻¹),
      ⟨i₁, hi₁, (m : D.points F) * i₂ * (m : D.points F)⁻¹, (hmI i₂).mp hi₂, rfl⟩,
      (m : D.points F), rfl, by group⟩

/-- Distinct elements of `W_D` give distinct `I`-double cosets in `G(F)`. -/
theorem doubleCoset_iwahori_inj (F : Type u) [Field F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F] {x y : D.extAffineWeylSubgroup}
    (h : DoubleCoset.doubleCoset (D.extWeylRep F x : D.points F)
        (D.iwahoriSubgroup F) (D.iwahoriSubgroup F) =
      DoubleCoset.doubleCoset (D.extWeylRep F y : D.points F)
        (D.iwahoriSubgroup F) (D.iwahoriSubgroup F)) :
    x = y := by
  obtain ⟨π, hπ⟩ := TauCeti.exists_isUniformizer F
  let T := D.affineTitsSystem F hπ
  let px := D.extAffineWeylEquiv x
  let py := D.extAffineWeylEquiv y
  let rx : D.weylSubgroup F :=
    D.extWeylRep F ⟨px.left.1, D.affineWeylGroup_le_extAffineWeylSubgroup px.left.2⟩
  let ry : D.weylSubgroup F :=
    D.extWeylRep F ⟨py.left.1, D.affineWeylGroup_le_extAffineWeylSubgroup py.left.2⟩
  let mx : D.weylSubgroup F :=
    D.extWeylRep F ⟨px.right.1, D.alcoveStabSubgroup_le_extAffineWeylSubgroup px.right.2⟩
  let my : D.weylSubgroup F :=
    D.extWeylRep F ⟨py.right.1, D.alcoveStabSubgroup_le_extAffineWeylSubgroup py.right.2⟩
  have hrx0 : (rx : D.points F) ∈ D.affineWeylSubgroupPoints F :=
    (D.mem_affineWeylSubgroupPoints_iff F rx.1).mpr
      ⟨rx.2, by rw [D.affineWeylProj_extWeylRep]; exact px.left.2⟩
  have hry0 : (ry : D.points F) ∈ D.affineWeylSubgroupPoints F :=
    (D.mem_affineWeylSubgroupPoints_iff F ry.1).mpr
      ⟨ry.2, by rw [D.affineWeylProj_extWeylRep]; exact py.left.2⟩
  have hmx_stab : (D.affineWeylProj F mx).1 ∈ D.alcoveStabSubgroup := by
    rw [D.affineWeylProj_extWeylRep]; exact px.right.2
  have hmy_stab : (D.affineWeylProj F my).1 ∈ D.alcoveStabSubgroup := by
    rw [D.affineWeylProj_extWeylRep]; exact py.right.2
  have hx_eq : D.affineWeylProj F (rx * mx) = D.affineWeylProj F (D.extWeylRep F x) := by
    apply Subtype.ext
    rw [map_mul, Subgroup.coe_mul, D.affineWeylProj_extWeylRep, D.affineWeylProj_extWeylRep,
      D.affineWeylProj_extWeylRep]
    exact D.extAffineWeylEquiv_coe_mul x
  have hy_eq : D.affineWeylProj F (ry * my) = D.affineWeylProj F (D.extWeylRep F y) := by
    apply Subtype.ext
    rw [map_mul, Subgroup.coe_mul, D.affineWeylProj_extWeylRep, D.affineWeylProj_extWeylRep,
      D.affineWeylProj_extWeylRep]
    exact D.extAffineWeylEquiv_coe_mul y
  rw [← D.doubleCoset_iwahori_eq_of_affineWeylProj_eq F hx_eq,
    ← D.doubleCoset_iwahori_eq_of_affineWeylProj_eq F hy_eq] at h
  have hmy_inv_stab : (D.affineWeylProj F my⁻¹).1 ∈ D.alcoveStabSubgroup := by
    rw [map_inv]; exact inv_mem hmy_stab
  have hshift := congrArg (fun S => S * {((my⁻¹ : D.weylSubgroup F) : D.points F)}) h
  rw [D.doubleCoset_iwahori_mul_alcoveStab F _ hmy_inv_stab,
    D.doubleCoset_iwahori_mul_alcoveStab F _ hmy_inv_stab] at hshift
  have hrm : ((rx * mx : D.weylSubgroup F) : D.points F) *
      ((my⁻¹ : D.weylSubgroup F) : D.points F) ∈
      DoubleCoset.doubleCoset (ry : D.points F) (D.iwahoriSubgroup F) (D.iwahoriSubgroup F) := by
    have hry_eq : ((ry * my : D.weylSubgroup F) : D.points F) *
        ((my⁻¹ : D.weylSubgroup F) : D.points F) = (ry : D.points F) := by
      simp only [Subgroup.coe_mul, Subgroup.coe_inv]; group
    rw [← hry_eq, ← hshift]
    exact DoubleCoset.mem_doubleCoset_self _ _ _
  have hrm_G0 : ((rx * mx : D.weylSubgroup F) : D.points F) *
      ((my⁻¹ : D.weylSubgroup F) : D.points F) ∈ D.affineTitsGroup F := by
    obtain ⟨i₁, hi₁, i₂, hi₂, heq⟩ := DoubleCoset.mem_doubleCoset.mp hrm
    rw [heq]
    exact mul_mem (mul_mem (D.iwahoriSubgroup_le_affineTitsGroup F hi₁)
      (D.affineWeylSubgroupPoints_le_affineTitsGroup F hry0))
      (D.iwahoriSubgroup_le_affineTitsGroup F hi₂)
  let m : D.weylSubgroup F := mx * my⁻¹
  have hm_G0 : (m : D.points F) ∈ D.affineTitsGroup F := by
    have heq : (m : D.points F) = (rx : D.points F)⁻¹ *
        (((rx * mx : D.weylSubgroup F) : D.points F) *
          ((my⁻¹ : D.weylSubgroup F) : D.points F)) := by
      simp only [m, Subgroup.coe_mul, Subgroup.coe_inv]; group
    rw [heq]
    exact mul_mem (inv_mem (D.affineWeylSubgroupPoints_le_affineTitsGroup F hrx0)) hrm_G0
  have hm_stab : (D.affineWeylProj F m).1 ∈ D.alcoveStabSubgroup := by
    rw [map_mul, map_inv]; exact mul_mem hmx_stab (inv_mem hmy_stab)
  obtain ⟨w0, hw0, -⟩ := T.existsUnique_mem_bruhatCell ⟨m.1, hm_G0⟩
  obtain ⟨n0, -, hn0_mem⟩ := T.mem_bruhatCell_iff.mp hw0
  have hm_in_n0 : (m : D.points F) ∈
      DoubleCoset.doubleCoset n0.1.1 (D.iwahoriSubgroup F) (D.iwahoriSubgroup F) :=
    (doubleCoset_subgroupOf_val (D.iwahoriSubgroup_le_affineTitsGroup F) n0.1 ⟨m.1, hm_G0⟩).mp
      hn0_mem
  obtain ⟨i₁, hi₁, i₂, hi₂, hm_eq⟩ := DoubleCoset.mem_doubleCoset.mp hm_in_n0
  have hm_norm := D.mem_normalizer_iwahoriSubgroup_of_mem_alcoveStabSubgroup F hm_stab
  have hn0_inv_m : n0.1.1⁻¹ * (m : D.points F) ∈ D.iwahoriSubgroup F := by
    have hre3 : n0.1.1 * (m : D.points F)⁻¹ =
        i₁⁻¹ * ((m : D.points F) * i₂⁻¹ * (m : D.points F)⁻¹) := by
      rw [hm_eq]; group
    have hmem3 : n0.1.1 * (m : D.points F)⁻¹ ∈ D.iwahoriSubgroup F := by
      rw [hre3]
      exact mul_mem (inv_mem hi₁) ((hm_norm i₂⁻¹).mp (inv_mem hi₂))
    have hre4 : n0.1.1⁻¹ * (m : D.points F) =
        (m : D.points F)⁻¹ * (n0.1.1 * (m : D.points F)⁻¹)⁻¹ * (m : D.points F) := by group
    rw [hre4]
    apply (hm_norm _).mpr
    have heq : (m : D.points F) *
        ((m : D.points F)⁻¹ * (n0.1.1 * (m : D.points F)⁻¹)⁻¹ * (m : D.points F)) *
        (m : D.points F)⁻¹ = (n0.1.1 * (m : D.points F)⁻¹)⁻¹ := by group
    rw [heq]; exact inv_mem hmem3
  let n0W : D.weylSubgroup F := ⟨n0.1.1, D.affineWeylSubgroupPoints_le_weylSubgroup F n0.2⟩
  have hproj_eq : D.affineWeylProj F n0W = D.affineWeylProj F m := by
    have h1 := (D.affineWeylProj_eq_one_iff_mem_iwahoriSubgroup F (n0W⁻¹ * m)).mpr hn0_inv_m
    rw [map_mul, map_inv] at h1
    exact inv_mul_eq_one.mp h1
  have hright_eq : px.right = py.right := by
    have haff_mem : (D.affineWeylProj F m).1 ∈ (t.rationalRootSystem ht).affineWeylGroup := by
      rw [← hproj_eq]
      exact ((D.mem_affineWeylSubgroupPoints_iff F n0.1.1).mp n0.2).2
    have hproj_m : (D.affineWeylProj F m).1 = (px.right * py.right⁻¹).1 := by
      simp only [m, map_mul, map_inv, Subgroup.coe_mul, Subgroup.coe_inv, mx, my,
        D.affineWeylProj_extWeylRep]
    have hsem :
        D.extAffineWeylEquiv.symm
            (SemidirectProduct.inl ⟨(D.affineWeylProj F m).1, haff_mem⟩) =
          D.extAffineWeylEquiv.symm (SemidirectProduct.inr (px.right * py.right⁻¹)) := by
      apply Subtype.ext
      rw [D.coe_extAffineWeylEquiv_symm, D.coe_extAffineWeylEquiv_symm]
      change (D.affineWeylProj F m).1 * (1 : D.alcoveStabSubgroup).1 =
        (1 : (t.rationalRootSystem ht).affineWeylGroup).1 * (px.right * py.right⁻¹).1
      rw [hproj_m, Subgroup.coe_one, Subgroup.coe_one, mul_one, one_mul]
    have h1 : (1 : D.alcoveStabSubgroup) = px.right * py.right⁻¹ :=
      congrArg SemidirectProduct.right (D.extAffineWeylEquiv.symm.injective hsem)
    exact mul_inv_eq_one.mp h1.symm
  have hm_I : (m : D.points F) ∈ D.iwahoriSubgroup F := by
    rw [← D.affineWeylProj_eq_one_iff_mem_iwahoriSubgroup F]
    simp only [m, mx, my, hright_eq, mul_inv_cancel, map_one]
  have hrx_ry :
      DoubleCoset.doubleCoset (rx : D.points F) (D.iwahoriSubgroup F) (D.iwahoriSubgroup F) =
      DoubleCoset.doubleCoset (ry : D.points F) (D.iwahoriSubgroup F) (D.iwahoriSubgroup F) := by
    have hrx_in : (rx : D.points F) ∈
        DoubleCoset.doubleCoset (ry : D.points F) (D.iwahoriSubgroup F) (D.iwahoriSubgroup F) := by
      obtain ⟨i₁, hi₁, i₂, hi₂, heq⟩ := DoubleCoset.mem_doubleCoset.mp hrm
      refine DoubleCoset.mem_doubleCoset.mpr ⟨i₁, hi₁, i₂ * (m : D.points F)⁻¹,
        mul_mem hi₂ (inv_mem hm_I), ?_⟩
      have hre : ((rx * mx : D.weylSubgroup F) : D.points F) *
          ((my⁻¹ : D.weylSubgroup F) : D.points F) = (rx : D.points F) * (m : D.points F) := by
        simp only [m, Subgroup.coe_mul, Subgroup.coe_inv]; group
      rw [hre] at heq
      calc (rx : D.points F) = ((rx : D.points F) * (m : D.points F)) * (m : D.points F)⁻¹ := by
            group
        _ = (i₁ * (ry : D.points F) * i₂) * (m : D.points F)⁻¹ := by rw [heq]
        _ = i₁ * (ry : D.points F) * (i₂ * (m : D.points F)⁻¹) := by group
    exact DoubleCoset.doubleCoset_eq_of_mem hrx_in
  let rxt : T.subgroupN :=
    ⟨⟨rx.1, D.affineWeylSubgroupPoints_le_affineTitsGroup F hrx0⟩, hrx0⟩
  let ryt : T.subgroupN :=
    ⟨⟨ry.1, D.affineWeylSubgroupPoints_le_affineTitsGroup F hry0⟩, hry0⟩
  have hcell : T.bruhatCell (QuotientGroup.mk rxt) = T.bruhatCell (QuotientGroup.mk ryt) := by
    rw [T.bruhatCell_mk, T.bruhatCell_mk]
    ext z
    change z ∈ DoubleCoset.doubleCoset rxt.1
          (((D.iwahoriSubgroup F).subgroupOf (D.affineTitsGroup F) : Subgroup _) : Set _)
          (((D.iwahoriSubgroup F).subgroupOf (D.affineTitsGroup F) : Subgroup _) : Set _) ↔
      z ∈ DoubleCoset.doubleCoset ryt.1
          (((D.iwahoriSubgroup F).subgroupOf (D.affineTitsGroup F) : Subgroup _) : Set _)
          (((D.iwahoriSubgroup F).subgroupOf (D.affineTitsGroup F) : Subgroup _) : Set _)
    rw [doubleCoset_subgroupOf_val (D.iwahoriSubgroup_le_affineTitsGroup F),
      doubleCoset_subgroupOf_val (D.iwahoriSubgroup_le_affineTitsGroup F)]
    exact Set.ext_iff.mp hrx_ry z.1
  have hmk_eq : (QuotientGroup.mk rxt : T.WeylGroup) = QuotientGroup.mk ryt :=
    T.bruhatCell_injective hcell
  have hleft_eq : px.left = py.left := by
    have he := congrArg (fun z => (D.affineTitsWeylEquiv F hπ z).1) hmk_eq
    rw [D.affineTitsWeylEquiv_mk, D.affineTitsWeylEquiv_mk] at he
    apply Subtype.ext
    simpa only [rxt, ryt, rx, ry, D.affineWeylProj_extWeylRep] using he
  exact D.extAffineWeylEquiv.injective (SemidirectProduct.ext hleft_eq hright_eq)

theorem doubleCoset_iwahori_eq_iff (F : Type u) [Field F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F] (x y : D.extAffineWeylSubgroup) :
    DoubleCoset.doubleCoset (D.extWeylRep F x : D.points F)
        (D.iwahoriSubgroup F) (D.iwahoriSubgroup F) =
      DoubleCoset.doubleCoset (D.extWeylRep F y : D.points F)
        (D.iwahoriSubgroup F) (D.iwahoriSubgroup F) ↔ x = y :=
  ⟨D.doubleCoset_iwahori_inj F, fun h => h ▸ rfl⟩

/-- **Extended Iwahori–Bruhat decomposition**: every `g ∈ G(F)` belongs to `I n_x I` for a
unique `x ∈ W_D`. -/
theorem existsUnique_mem_iwahoriBruhatCell (F : Type u) [Field F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F] (g : D.points F) :
    ∃! x : D.extAffineWeylSubgroup,
      g ∈ DoubleCoset.doubleCoset (D.extWeylRep F x : D.points F)
        (D.iwahoriSubgroup F) (D.iwahoriSubgroup F) := by
  obtain ⟨π, hπ⟩ := TauCeti.exists_isUniformizer F
  let T := D.affineTitsSystem F hπ
  obtain ⟨h, ω, rfl⟩ := D.exists_affineTitsGroup_mul_alcoveStab F g
  let m : D.weylSubgroup F :=
    D.extWeylRep F ⟨ω.1, D.alcoveStabSubgroup_le_extAffineWeylSubgroup ω.2⟩
  have hm_stab : (D.affineWeylProj F m).1 ∈ D.alcoveStabSubgroup := by
    rw [D.affineWeylProj_extWeylRep]; exact ω.2
  obtain ⟨w, hw, -⟩ := T.existsUnique_mem_bruhatCell h
  obtain ⟨n0, -, hn0⟩ := T.mem_bruhatCell_iff.mp hw
  have hh_dc : (h : D.points F) ∈
      DoubleCoset.doubleCoset n0.1.1 (D.iwahoriSubgroup F) (D.iwahoriSubgroup F) :=
    (doubleCoset_subgroupOf_val (D.iwahoriSubgroup_le_affineTitsGroup F) n0.1 h).mp hn0
  let n : D.weylSubgroup F :=
    ⟨n0.1.1, D.affineWeylSubgroupPoints_le_weylSubgroup F n0.2⟩ * m
  have hg_dc : (h : D.points F) * (m : D.points F) ∈
      DoubleCoset.doubleCoset (n : D.points F) (D.iwahoriSubgroup F) (D.iwahoriSubgroup F) := by
    rw [show (n : D.points F) = n0.1.1 * (m : D.points F) from rfl,
      ← D.doubleCoset_iwahori_mul_alcoveStab F n0.1.1 hm_stab]
    exact ⟨h.1, hh_dc, m.1, rfl, rfl⟩
  let x := D.affineWeylProj F n
  have hproj : D.affineWeylProj F n = D.affineWeylProj F (D.extWeylRep F x) := by
    rw [D.affineWeylProj_extWeylRep]
  rw [D.doubleCoset_iwahori_eq_of_affineWeylProj_eq F hproj] at hg_dc
  refine ⟨x, hg_dc, fun y hy => D.doubleCoset_iwahori_inj F ?_⟩
  exact (DoubleCoset.doubleCoset_eq_of_mem hy).symm.trans (DoubleCoset.doubleCoset_eq_of_mem hg_dc)

/-- Length-increasing left multiplication by a simple affine Bruhat cell:
if `ℓ(x) ≤ ℓ(s_a x)`, then `(I n_a I)(I n_x I) = I n_{s_a x} I`. -/
theorem doubleCoset_affineSimpleRep_mul_eq (F : Type u) [Field F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F] {π : Fˣ}
    (hπ : TauCeti.IsUniformizer (K := F) π) (a : Option (t.rationalBase ht).support)
    {x : D.extAffineWeylSubgroup} (hlen : D.extLength x ≤ D.extLength (D.affineSimpleExt a * x)) :
    DoubleCoset.doubleCoset (D.affineSimpleRep F π a : D.points F)
        (D.iwahoriSubgroup F) (D.iwahoriSubgroup F) *
      DoubleCoset.doubleCoset (D.extWeylRep F x : D.points F)
        (D.iwahoriSubgroup F) (D.iwahoriSubgroup F) =
      DoubleCoset.doubleCoset (D.extWeylRep F (D.affineSimpleExt a * x) : D.points F)
        (D.iwahoriSubgroup F) (D.iwahoriSubgroup F) := by
  let _ : Nonempty (Fin t.numRoots) := nonempty_fin_numRoots t ht
  let P := t.rationalRootSystem ht
  let rb := t.rationalBase ht
  let T := D.affineTitsSystem F hπ
  let e := D.affineTitsWeylEquiv F hπ
  let px := D.extAffineWeylEquiv x
  let r : D.weylSubgroup F :=
    D.extWeylRep F ⟨px.left.1, D.affineWeylGroup_le_extAffineWeylSubgroup px.left.2⟩
  let m : D.weylSubgroup F :=
    D.extWeylRep F ⟨px.right.1, D.alcoveStabSubgroup_le_extAffineWeylSubgroup px.right.2⟩
  have hr0 : (r : D.points F) ∈ D.affineWeylSubgroupPoints F :=
    (D.mem_affineWeylSubgroupPoints_iff F r.1).mpr
      ⟨r.2, by rw [D.affineWeylProj_extWeylRep]; exact px.left.2⟩
  have hm_stab : (D.affineWeylProj F m).1 ∈ D.alcoveStabSubgroup := by
    rw [D.affineWeylProj_extWeylRep]; exact px.right.2
  have ha0 := D.affineSimpleRep_mem_affineWeylSubgroupPoints F hπ a
  let rt : T.subgroupN := ⟨⟨r.1, D.affineWeylSubgroupPoints_le_affineTitsGroup F hr0⟩, hr0⟩
  let nat : T.subgroupN :=
    ⟨⟨(D.affineSimpleRep F π a : D.points F),
      D.affineWeylSubgroupPoints_le_affineTitsGroup F ha0⟩, ha0⟩
  have hna_e : e (QuotientGroup.mk nat) = affineSimpleRefl P rb a := by
    apply Subtype.ext
    rw [D.affineTitsWeylEquiv_mk]
    exact D.affineWeylProj_affineSimpleRep F hπ a
  have hr_e : e (QuotientGroup.mk rt) = px.left := by
    apply Subtype.ext
    rw [D.affineTitsWeylEquiv_mk]
    exact congrArg Subtype.val (D.affineWeylProj_extWeylRep F _)
  have hs_simple : (QuotientGroup.mk nat : T.WeylGroup) ∈ T.simple :=
    (D.mem_affineTitsSystem_simple_iff F hπ _).mpr ⟨a, hna_e⟩
  have hwl : T.simpleGenerators.wordLength (QuotientGroup.mk rt) ≤
      T.simpleGenerators.wordLength
        ((QuotientGroup.mk nat : T.WeylGroup) * QuotientGroup.mk rt) := by
    rw [D.wordLength_affineTitsSystem_eq F hπ, D.wordLength_affineTitsSystem_eq F hπ,
      map_mul, hna_e, hr_e]
    have h1 : D.extLength x = (affineCoxeterSystemD t ht).length px.left := by
      rw [D.extLength_def, extendedLength_def]
    have h2 : D.extLength (D.affineSimpleExt a * x) =
        (affineCoxeterSystemD t ht).length (affineSimpleRefl P rb a * px.left) := by
      rw [D.extLength_def, extendedLength_def, map_mul, D.extAffineWeylEquiv_affineSimpleExt]
      simp [px, rb]
    omega
  have hTmul := T.bruhatCell_mul_eq_of_wordLength_le hs_simple hwl
  rw [← QuotientGroup.mk_mul, T.bruhatCell_mk, T.bruhatCell_mk, T.bruhatCell_mk] at hTmul
  have hGmul : DoubleCoset.doubleCoset (D.affineSimpleRep F π a : D.points F)
        (D.iwahoriSubgroup F) (D.iwahoriSubgroup F) *
      DoubleCoset.doubleCoset (r : D.points F) (D.iwahoriSubgroup F) (D.iwahoriSubgroup F) =
      DoubleCoset.doubleCoset ((D.affineSimpleRep F π a : D.points F) * (r : D.points F))
        (D.iwahoriSubgroup F) (D.iwahoriSubgroup F) := by
    have hBI := D.iwahoriSubgroup_le_affineTitsGroup F
    ext z
    constructor
    · rintro ⟨y₁, hy₁, y₂, hy₂, rfl⟩
      have hy₁G : y₁ ∈ D.affineTitsGroup F := by
        obtain ⟨i₁, hi₁, i₂, hi₂, rfl⟩ := DoubleCoset.mem_doubleCoset.mp hy₁
        exact mul_mem (mul_mem (hBI hi₁) (D.affineWeylSubgroupPoints_le_affineTitsGroup F ha0))
          (hBI hi₂)
      have hy₂G : y₂ ∈ D.affineTitsGroup F := by
        obtain ⟨i₁, hi₁, i₂, hi₂, rfl⟩ := DoubleCoset.mem_doubleCoset.mp hy₂
        exact mul_mem (mul_mem (hBI hi₁) (D.affineWeylSubgroupPoints_le_affineTitsGroup F hr0))
          (hBI hi₂)
      have hmem : (⟨y₁, hy₁G⟩ : D.affineTitsGroup F) * ⟨y₂, hy₂G⟩ ∈
          DoubleCoset.doubleCoset (nat * rt).1 T.subgroupB T.subgroupB := by
        rw [← hTmul]
        exact ⟨⟨y₁, hy₁G⟩, (doubleCoset_subgroupOf_val hBI nat.1 _).mpr hy₁,
          ⟨y₂, hy₂G⟩, (doubleCoset_subgroupOf_val hBI rt.1 _).mpr hy₂, rfl⟩
      exact (doubleCoset_subgroupOf_val hBI (nat * rt).1 _).mp hmem
    · intro hz
      have hzG : z ∈ D.affineTitsGroup F := by
        obtain ⟨i₁, hi₁, i₂, hi₂, rfl⟩ := DoubleCoset.mem_doubleCoset.mp hz
        exact mul_mem (mul_mem (hBI hi₁) (mul_mem
          (D.affineWeylSubgroupPoints_le_affineTitsGroup F ha0)
          (D.affineWeylSubgroupPoints_le_affineTitsGroup F hr0))) (hBI hi₂)
      have hmem : (⟨z, hzG⟩ : D.affineTitsGroup F) ∈
          DoubleCoset.doubleCoset nat.1 T.subgroupB T.subgroupB *
            DoubleCoset.doubleCoset rt.1 T.subgroupB T.subgroupB := by
        rw [hTmul]
        exact (doubleCoset_subgroupOf_val hBI (nat * rt).1 ⟨z, hzG⟩).mpr hz
      obtain ⟨y₁, hy₁, y₂, hy₂, heq⟩ := hmem
      exact ⟨y₁.1, (doubleCoset_subgroupOf_val hBI nat.1 y₁).mp hy₁,
        y₂.1, (doubleCoset_subgroupOf_val hBI rt.1 y₂).mp hy₂, congrArg Subtype.val heq⟩
  have hrm_eq : D.affineWeylProj F (r * m) = D.affineWeylProj F (D.extWeylRep F x) := by
    apply Subtype.ext
    rw [map_mul, Subgroup.coe_mul, D.affineWeylProj_extWeylRep, D.affineWeylProj_extWeylRep,
      D.affineWeylProj_extWeylRep]
    exact D.extAffineWeylEquiv_coe_mul x
  have hprod_eq : D.affineWeylProj F (D.affineSimpleRep F π a * (r * m)) =
      D.affineWeylProj F (D.extWeylRep F (D.affineSimpleExt a * x)) := by
    rw [map_mul, D.affineWeylProj_affineSimpleRep_eq F hπ a, hrm_eq,
      D.affineWeylProj_extWeylRep, D.affineWeylProj_extWeylRep]
  rw [← D.doubleCoset_iwahori_eq_of_affineWeylProj_eq F hrm_eq,
    ← D.doubleCoset_iwahori_eq_of_affineWeylProj_eq F hprod_eq]
  simp only [Subgroup.coe_mul, ← mul_assoc]
  rw [← D.doubleCoset_iwahori_mul_alcoveStab F (r : D.points F) hm_stab,
    ← D.doubleCoset_iwahori_mul_alcoveStab F _ hm_stab, ← mul_assoc, hGmul]

/-- The square of a simple affine Bruhat cell is `I ∪ I n_a I`. -/
theorem doubleCoset_affineSimpleRep_mul_self (F : Type u) [Field F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F] {π : Fˣ}
    (hπ : TauCeti.IsUniformizer (K := F) π) (a : Option (t.rationalBase ht).support) :
    DoubleCoset.doubleCoset (D.affineSimpleRep F π a : D.points F)
        (D.iwahoriSubgroup F) (D.iwahoriSubgroup F) *
      DoubleCoset.doubleCoset (D.affineSimpleRep F π a : D.points F)
        (D.iwahoriSubgroup F) (D.iwahoriSubgroup F) =
      (D.iwahoriSubgroup F : Set (D.points F)) ∪
        DoubleCoset.doubleCoset (D.affineSimpleRep F π a : D.points F)
          (D.iwahoriSubgroup F) (D.iwahoriSubgroup F) := by
  let _ : Nonempty (Fin t.numRoots) := nonempty_fin_numRoots t ht
  let T := D.affineTitsSystem F hπ
  let e := D.affineTitsWeylEquiv F hπ
  have ha0 := D.affineSimpleRep_mem_affineWeylSubgroupPoints F hπ a
  let nat : T.subgroupN :=
    ⟨⟨(D.affineSimpleRep F π a : D.points F),
      D.affineWeylSubgroupPoints_le_affineTitsGroup F ha0⟩, ha0⟩
  have hna_e : e (QuotientGroup.mk nat) =
      affineSimpleRefl (t.rationalRootSystem ht) (t.rationalBase ht) a := by
    apply Subtype.ext
    rw [D.affineTitsWeylEquiv_mk]
    exact D.affineWeylProj_affineSimpleRep F hπ a
  have hs_simple : (QuotientGroup.mk nat : T.WeylGroup) ∈ T.simple :=
    (D.mem_affineTitsSystem_simple_iff F hπ _).mpr ⟨a, hna_e⟩
  have hTsq := T.bruhatCell_mul_self_eq_union_of_mem_simple hs_simple
  rw [T.bruhatCell_mk, T.bruhatCell_one] at hTsq
  have hBI := D.iwahoriSubgroup_le_affineTitsGroup F
  ext z
  constructor
  · rintro ⟨y₁, hy₁, y₂, hy₂, rfl⟩
    have hy₁G : y₁ ∈ D.affineTitsGroup F := by
      obtain ⟨i₁, hi₁, i₂, hi₂, rfl⟩ := DoubleCoset.mem_doubleCoset.mp hy₁
      exact mul_mem (mul_mem (hBI hi₁) (D.affineWeylSubgroupPoints_le_affineTitsGroup F ha0))
        (hBI hi₂)
    have hy₂G : y₂ ∈ D.affineTitsGroup F := by
      obtain ⟨i₁, hi₁, i₂, hi₂, rfl⟩ := DoubleCoset.mem_doubleCoset.mp hy₂
      exact mul_mem (mul_mem (hBI hi₁) (D.affineWeylSubgroupPoints_le_affineTitsGroup F ha0))
        (hBI hi₂)
    have hmem : (⟨y₁, hy₁G⟩ : D.affineTitsGroup F) * ⟨y₂, hy₂G⟩ ∈
        (T.subgroupB : Set (D.affineTitsGroup F)) ∪
          DoubleCoset.doubleCoset nat.1 T.subgroupB T.subgroupB := by
      rw [← hTsq]
      exact ⟨⟨y₁, hy₁G⟩, (doubleCoset_subgroupOf_val hBI nat.1 _).mpr hy₁,
        ⟨y₂, hy₂G⟩, (doubleCoset_subgroupOf_val hBI nat.1 _).mpr hy₂, rfl⟩
    rcases hmem with h1 | h2
    · exact Or.inl h1
    · exact Or.inr ((doubleCoset_subgroupOf_val hBI nat.1 _).mp h2)
  · rintro (hzI | hzdc)
    · have hmem : (⟨z, hBI hzI⟩ : D.affineTitsGroup F) ∈
          DoubleCoset.doubleCoset nat.1 T.subgroupB T.subgroupB *
            DoubleCoset.doubleCoset nat.1 T.subgroupB T.subgroupB := by
        rw [hTsq]; exact Or.inl hzI
      obtain ⟨y₁, hy₁, y₂, hy₂, heq⟩ := hmem
      exact ⟨y₁.1, (doubleCoset_subgroupOf_val hBI nat.1 y₁).mp hy₁,
        y₂.1, (doubleCoset_subgroupOf_val hBI nat.1 y₂).mp hy₂, congrArg Subtype.val heq⟩
    · have hzG : z ∈ D.affineTitsGroup F := by
        obtain ⟨i₁, hi₁, i₂, hi₂, rfl⟩ := DoubleCoset.mem_doubleCoset.mp hzdc
        exact mul_mem (mul_mem (hBI hi₁) (D.affineWeylSubgroupPoints_le_affineTitsGroup F ha0))
          (hBI hi₂)
      have hmem : (⟨z, hzG⟩ : D.affineTitsGroup F) ∈
          DoubleCoset.doubleCoset nat.1 T.subgroupB T.subgroupB *
            DoubleCoset.doubleCoset nat.1 T.subgroupB T.subgroupB := by
        rw [hTsq]; exact Or.inr ((doubleCoset_subgroupOf_val hBI nat.1 ⟨z, hzG⟩).mpr hzdc)
      obtain ⟨y₁, hy₁, y₂, hy₂, heq⟩ := hmem
      exact ⟨y₁.1, (doubleCoset_subgroupOf_val hBI nat.1 y₁).mp hy₁,
        y₂.1, (doubleCoset_subgroupOf_val hBI nat.1 y₂).mp hy₂, congrArg Subtype.val heq⟩

end ExtendedBruhat

/-! ### Part 3: Simple Hecke Degree `[I : I ∩ n_a I n_a⁻¹] = |𝓀[F]|` -/

section SimpleDegree

/-- The decomposition quotient `I / (I ∩ n_a I n_a⁻¹)` for an affine simple reflection has
cardinality `|𝓀[F]|`. -/
theorem natCard_decompQuotient_affineSimpleRep (F : Type u) [Field F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F] {π : Fˣ}
    (hπ : TauCeti.IsUniformizer (K := F) π) (a : Option (t.rationalBase ht).support) :
    Nat.card (DoubleCoset.DecompQuotient (D.iwahoriSubgroup F) (D.iwahoriSubgroup F)
        (D.affineSimpleRep F π a : D.points F)) =
      Nat.card 𝓀[F] := by
  let _ : Nonempty (Fin t.numRoots) := nonempty_fin_numRoots t ht
  let P := t.rationalRootSystem ht
  let rb := t.rationalBase ht
  let I := D.iwahoriSubgroup F
  let na : D.points F := D.affineSimpleRep F π a
  let p := wallPosRoot P rb a
  have hsq : na * na ∈ I := D.affineSimpleRep_mul_self_mem_iwahoriSubgroup F hπ a
  have hconj_iff :
      ∀ x : D.points F, na⁻¹ * x * na ∈ I ↔ na * x * na⁻¹ ∈ I := fun x => by
    constructor
    · intro h
      have heq : na * x * na⁻¹ = (na * na) * (na⁻¹ * x * na) * (na * na)⁻¹ := by group
      rw [heq]; exact mul_mem (mul_mem hsq h) (inv_mem hsq)
    · intro h
      have heq : na⁻¹ * x * na = (na * na)⁻¹ * (na * x * na⁻¹) * (na * na) := by group
      rw [heq]; exact mul_mem (mul_mem (inv_mem hsq) h) hsq
  let elem : 𝒪[F] → I := fun c =>
    ⟨D.rootSubgroupPoints p.1 F (ofAdd (((π ^ (-p.2) : Fˣ) : F) * (c : F))),
      D.affRootSubgroup_le_iwahoriSubgroup_of_isAffineRootPos F hπ
        (isAffineRootPos_wallPosRoot P rb a)
        ((D.mem_affRootSubgroup_iff F π p _).mpr ⟨c, rfl⟩)⟩
  let f : 𝒪[F] → DoubleCoset.DecompQuotient I I na := fun c => QuotientGroup.mk (elem c)
  have hf_eq : ∀ c₁ c₂ : 𝒪[F], f c₁ = f c₂ ↔
      IsLocalRing.residue 𝒪[F] c₁ = IsLocalRing.residue 𝒪[F] c₂ := by
    intro c₁ c₂
    rw [QuotientGroup.eq, Subgroup.mem_subgroupOf, Subgroup.mem_pointwise_smul_iff_inv_smul_mem,
      ← ConjAct.toConjAct_inv, ConjAct.smul_def, ConjAct.ofConjAct_toConjAct, inv_inv]
    have hdiff : ((elem c₁)⁻¹ * elem c₂ : I).1 =
        D.rootSubgroupPoints p.1 F
          (ofAdd (((π ^ (-p.2) : Fˣ) : F) * ((c₂ - c₁ : 𝒪[F]) : F))) := by
      simp only [Subgroup.coe_mul, Subgroup.coe_inv, elem, ← map_inv, ← map_mul, ← ofAdd_neg,
        ← ofAdd_add]
      congr 1; congr 1
      change -(((π ^ (-p.2) : Fˣ) : F) * (c₁ : F)) + ((π ^ (-p.2) : Fˣ) : F) * (c₂ : F) =
        ((π ^ (-p.2) : Fˣ) : F) * ((c₂ : F) - (c₁ : F))
      ring
    change na⁻¹ * ((elem c₁)⁻¹ * elem c₂ : I).1 * na ∈ I ↔ _
    have hconj := D.conj_wallPosRoot_mem_iwahoriSubgroup_iff F hπ a (c₂ - c₁)
    dsimp only at hconj
    rw [hdiff, hconj_iff, hconj, ← IsLocalRing.residue_eq_zero_iff, map_sub, sub_eq_zero,
      eq_comm]
  have hf_surj : Function.Surjective f := by
    intro q
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
    obtain ⟨g', hg'I, u, hu, hsplit, hg'_conj⟩ := D.exists_iwahori_split F hπ a (inv_mem g.2)
    obtain ⟨c, hc⟩ := (D.mem_affRootSubgroup_iff F π p u⁻¹).mp (inv_mem hu)
    refine ⟨c, ?_⟩
    rw [QuotientGroup.eq, Subgroup.mem_subgroupOf, Subgroup.mem_pointwise_smul_iff_inv_smul_mem,
      ← ConjAct.toConjAct_inv, ConjAct.smul_def, ConjAct.ofConjAct_toConjAct, inv_inv]
    have heq : ((elem c)⁻¹ * g : I).1 = g'⁻¹ := by
      have hg_eq : g.1 = u⁻¹ * g'⁻¹ := by
        calc g.1 = (g.1⁻¹)⁻¹ := (inv_inv g.1).symm
          _ = (g' * u)⁻¹ := by rw [hsplit]
          _ = u⁻¹ * g'⁻¹ := mul_inv_rev g' u
      change (elem c).1⁻¹ * g.1 = g'⁻¹
      rw [hg_eq, hc]
      change (D.rootSubgroupPoints p.1 F _)⁻¹ *
          (D.rootSubgroupPoints p.1 F _ * g'⁻¹) = g'⁻¹
      group
    change na⁻¹ * ((elem c)⁻¹ * g : I).1 * na ∈ I
    rw [heq, hconj_iff]
    have hre : na * g'⁻¹ * na⁻¹ = (na * g' * na⁻¹)⁻¹ := by group
    rw [hre]
    exact inv_mem hg'_conj
  let lift : 𝓀[F] → DoubleCoset.DecompQuotient I I na :=
    fun x => f (Function.surjInv IsLocalRing.residue_surjective x)
  have hlift_bij : Function.Bijective lift := by
    refine ⟨fun x₁ x₂ h => ?_, fun q => ?_⟩
    · have hres := (hf_eq _ _).mp h
      simpa only [Function.surjInv_eq IsLocalRing.residue_surjective] using hres
    · obtain ⟨c, rfl⟩ := hf_surj q
      refine ⟨IsLocalRing.residue 𝒪[F] c, (hf_eq _ _).mpr ?_⟩
      exact Function.surjInv_eq IsLocalRing.residue_surjective _
  exact (Nat.card_congr (Equiv.ofBijective lift hlift_bij)).symm

end SimpleDegree

/-! ### Part 4: Spherical Cartan Decomposition -/

section CartanDecomposition

private theorem finWeylAff_simple_eq_affineSimpleExt (j : (t.rationalBase ht).support) :
    D.finWeylAff (RootPairing.weylGroup.ofIdx (t.rationalRootSystem ht) j.1) =
      D.affineSimpleExt (some j) := by
  let _ : Nonempty (Fin t.numRoots) := nonempty_fin_numRoots t ht
  apply Subtype.ext
  ext z k
  rw [D.coe_finWeylAff, LinearEquiv.coe_toAffineEquiv]
  change (ratWeylCoweightHom (ht := ht)
      (RootPairing.weylGroup.ofIdx (t.rationalRootSystem ht) j.1) z) k =
    ((affineSimpleRefl (t.rationalRootSystem ht) (t.rationalBase ht) (some j)).1 z) k
  rw [ratWeylCoweightHom_ofIdx, coe_affineSimpleRefl,
    (t.rationalBase ht).affineWallReflection_some, LinearEquiv.coe_toAffineEquiv]

private theorem doubleCoset_mul_subset_mul_doubleCoset {G : Type*} [Group G] (H : Subgroup G)
    (a b : G) :
    DoubleCoset.doubleCoset (a * b) H H ⊆
      DoubleCoset.doubleCoset a H H * DoubleCoset.doubleCoset b H H := by
  rintro x hx
  obtain ⟨h₁, hh₁, h₂, hh₂, rfl⟩ := DoubleCoset.mem_doubleCoset.mp hx
  exact ⟨h₁ * a, DoubleCoset.mem_doubleCoset.mpr ⟨h₁, hh₁, 1, one_mem _, by simp⟩,
    b * h₂, DoubleCoset.mem_doubleCoset.mpr ⟨1, one_mem _, h₂, hh₂, by simp⟩, by group⟩

private theorem doubleCoset_finWeyl_mul_subset_iUnion (F : Type u) [Field F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F] {π : Fˣ}
    (hπ : TauCeti.IsUniformizer (K := F) π) (w : (t.rationalRootSystem ht).weylGroup)
    (x : D.extAffineWeylSubgroup) :
    DoubleCoset.doubleCoset (D.extWeylRep F (D.finWeylAff w) : D.points F)
        (D.iwahoriSubgroup F) (D.iwahoriSubgroup F) *
      DoubleCoset.doubleCoset (D.extWeylRep F x : D.points F)
        (D.iwahoriSubgroup F) (D.iwahoriSubgroup F) ⊆
      ⋃ v : (t.rationalRootSystem ht).weylGroup,
        DoubleCoset.doubleCoset (D.extWeylRep F (D.finWeylAff v * x) : D.points F)
          (D.iwahoriSubgroup F) (D.iwahoriSubgroup F) := by
  let P := t.rationalRootSystem ht
  let rb := t.rationalBase ht
  let I := D.iwahoriSubgroup F
  have hword : ∀ (l : List rb.support) (y : D.extAffineWeylSubgroup),
      DoubleCoset.doubleCoset
          (D.extWeylRep F (D.finWeylAff (l.map fun j => RootPairing.weylGroup.ofIdx P j.1).prod) :
            D.points F) I I *
        DoubleCoset.doubleCoset (D.extWeylRep F y : D.points F) I I ⊆
        ⋃ v : P.weylGroup,
          DoubleCoset.doubleCoset (D.extWeylRep F (D.finWeylAff v * y) : D.points F) I I := by
    intro l
    induction l with
    | nil =>
      intro y z hz
      obtain ⟨y₁, hy₁, y₂, hy₂, rfl⟩ := hz
      have h1 : D.extWeylRep F (D.finWeylAff 1) ∈ I.subgroupOf (D.weylSubgroup F) := by
        rw [Subgroup.mem_subgroupOf, ← D.affineWeylProj_eq_one_iff_mem_iwahoriSubgroup F,
          D.affineWeylProj_extWeylRep, map_one]
      have hy₁I : y₁ ∈ I := by
        obtain ⟨i₁, hi₁, i₂, hi₂, rfl⟩ := DoubleCoset.mem_doubleCoset.mp hy₁
        exact mul_mem (mul_mem hi₁ h1) hi₂
      obtain ⟨i₃, hi₃, i₄, hi₄, rfl⟩ := DoubleCoset.mem_doubleCoset.mp hy₂
      refine Set.mem_iUnion.mpr ⟨1, ?_⟩
      rw [map_one, one_mul]
      exact DoubleCoset.mem_doubleCoset.mpr
        ⟨y₁ * i₃, mul_mem hy₁I hi₃, i₄, hi₄, by group⟩
    | cons j l ih =>
      intro y
      let sj : P.weylGroup := RootPairing.weylGroup.ofIdx P j.1
      let wl : P.weylGroup := (l.map fun k => RootPairing.weylGroup.ofIdx P k.1).prod
      have hproj_eq : D.affineWeylProj F
            (D.affineSimpleRep F π (some j) * D.extWeylRep F (D.finWeylAff wl)) =
          D.affineWeylProj F (D.extWeylRep F (D.finWeylAff (sj * wl))) := by
        rw [map_mul, D.affineWeylProj_affineSimpleRep_eq F hπ (some j),
          D.affineWeylProj_extWeylRep, D.affineWeylProj_extWeylRep, map_mul,
          D.finWeylAff_simple_eq_affineSimpleExt j]
      have hsub1 : DoubleCoset.doubleCoset (D.extWeylRep F (D.finWeylAff (sj * wl)) : D.points F)
            I I ⊆
          DoubleCoset.doubleCoset (D.affineSimpleRep F π (some j) : D.points F) I I *
            DoubleCoset.doubleCoset (D.extWeylRep F (D.finWeylAff wl) : D.points F) I I := by
        rw [← D.doubleCoset_iwahori_eq_of_affineWeylProj_eq F hproj_eq]
        exact doubleCoset_mul_subset_mul_doubleCoset I _ _
      rintro z ⟨z₁, hz₁, z₂, hz₂, rfl⟩
      obtain ⟨a₁, ha₁, a₂, ha₂, rfl⟩ := hsub1 hz₁
      have ha₂z₂ : a₂ * z₂ ∈ ⋃ v : P.weylGroup,
          DoubleCoset.doubleCoset (D.extWeylRep F (D.finWeylAff v * y) : D.points F) I I :=
        ih y ⟨a₂, ha₂, z₂, hz₂, rfl⟩
      obtain ⟨v, hv⟩ := Set.mem_iUnion.mp ha₂z₂
      have hstep := D.mul_doubleCoset_subset_affineSimpleRep F hπ (some j)
        (D.extWeylRep F (D.finWeylAff v * y)) ⟨a₁, ha₁, a₂ * z₂, hv, rfl⟩
      dsimp only at hstep ⊢
      rw [mul_assoc]
      rcases hstep with hleft | hright
      · refine Set.mem_iUnion.mpr ⟨sj * v, ?_⟩
        have hpeq : D.affineWeylProj F
              (D.affineSimpleRep F π (some j) * D.extWeylRep F (D.finWeylAff v * y)) =
            D.affineWeylProj F (D.extWeylRep F (D.finWeylAff (sj * v) * y)) := by
          rw [map_mul, D.affineWeylProj_affineSimpleRep_eq F hπ (some j),
            D.affineWeylProj_extWeylRep, D.affineWeylProj_extWeylRep, map_mul, mul_assoc,
            D.finWeylAff_simple_eq_affineSimpleExt j]
        rwa [← D.doubleCoset_iwahori_eq_of_affineWeylProj_eq F hpeq]
      · exact Set.mem_iUnion.mpr ⟨v, hright⟩
  let w_sc := (scToRatWeylEquiv (ht := ht)).symm w
  obtain ⟨l0, hl0⟩ := t.geckWeylWordProd_surjective ht w_sc
  have hmap_word : ∀ l1 : List (Fin t.rank),
      ((l1.map fun i => t.simpleSupportEquiv ht i).map
          fun j => RootPairing.weylGroup.ofIdx P j.1).prod =
        scToRatWeylEquiv (ht := ht) (t.geckWeylWordProd ht l1) := by
    intro l1
    induction l1 with
    | nil => simp [t.geckWeylWordProd_nil ht]
    | cons i tl ih =>
      simp only [List.map_cons, List.prod_cons, t.coe_simpleSupportEquiv ht i,
        t.geckWeylWordProd_cons ht, map_mul, scToRatWeylEquiv_ofIdx, ih, P]
  have hlw : ((l0.map fun i => t.simpleSupportEquiv ht i).map
      fun j => RootPairing.weylGroup.ofIdx P j.1).prod = w := by
    rw [hmap_word l0, hl0, MulEquiv.apply_symm_apply]
  rw [← hlw]
  exact hword (l0.map fun i => t.simpleSupportEquiv ht i) x

private theorem doubleCoset_mul_finWeyl_subset_iUnion (F : Type u) [Field F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F] {π : Fˣ}
    (hπ : TauCeti.IsUniformizer (K := F) π) (x : D.extAffineWeylSubgroup)
    (w : (t.rationalRootSystem ht).weylGroup) :
    DoubleCoset.doubleCoset (D.extWeylRep F x : D.points F)
        (D.iwahoriSubgroup F) (D.iwahoriSubgroup F) *
      DoubleCoset.doubleCoset (D.extWeylRep F (D.finWeylAff w) : D.points F)
        (D.iwahoriSubgroup F) (D.iwahoriSubgroup F) ⊆
      ⋃ v : (t.rationalRootSystem ht).weylGroup,
        DoubleCoset.doubleCoset (D.extWeylRep F (x * D.finWeylAff v) : D.points F)
          (D.iwahoriSubgroup F) (D.iwahoriSubgroup F) := by
  let I := D.iwahoriSubgroup F
  have hinv_dc : ∀ (z : D.extAffineWeylSubgroup) (g : D.points F),
      g ∈ DoubleCoset.doubleCoset (D.extWeylRep F z : D.points F) I I ↔
        g⁻¹ ∈ DoubleCoset.doubleCoset (D.extWeylRep F z⁻¹ : D.points F) I I := by
    intro z g
    have hpeq : D.affineWeylProj F (D.extWeylRep F z)⁻¹ =
        D.affineWeylProj F (D.extWeylRep F z⁻¹) := by
      rw [map_inv, D.affineWeylProj_extWeylRep, D.affineWeylProj_extWeylRep]
    rw [← D.doubleCoset_iwahori_eq_of_affineWeylProj_eq F hpeq]
    simp only [DoubleCoset.mem_doubleCoset, Subgroup.coe_inv]
    constructor
    · rintro ⟨i₁, hi₁, i₂, hi₂, rfl⟩
      exact ⟨i₂⁻¹, inv_mem hi₂, i₁⁻¹, inv_mem hi₁, by group⟩
    · rintro ⟨i₁, hi₁, i₂, hi₂, h⟩
      refine ⟨i₂⁻¹, inv_mem hi₂, i₁⁻¹, inv_mem hi₁, ?_⟩
      calc g = (g⁻¹)⁻¹ := (inv_inv g).symm
        _ = (i₁ * (D.extWeylRep F z : D.points F)⁻¹ * i₂)⁻¹ := by rw [h]
        _ = i₂⁻¹ * (D.extWeylRep F z : D.points F) * i₁⁻¹ := by group
  rintro g ⟨g₁, hg₁, g₂, hg₂, rfl⟩
  have hg_inv : g₂⁻¹ * g₁⁻¹ ∈
      DoubleCoset.doubleCoset (D.extWeylRep F (D.finWeylAff w⁻¹) : D.points F) I I *
        DoubleCoset.doubleCoset (D.extWeylRep F x⁻¹ : D.points F) I I := by
    refine ⟨g₂⁻¹, ?_, g₁⁻¹, (hinv_dc x g₁).mp hg₁, rfl⟩
    rw [map_inv]
    exact (hinv_dc (D.finWeylAff w) g₂).mp hg₂
  obtain ⟨v, hv⟩ :=
    Set.mem_iUnion.mp (D.doubleCoset_finWeyl_mul_subset_iUnion F hπ w⁻¹ x⁻¹ hg_inv)
  refine Set.mem_iUnion.mpr ⟨v⁻¹, ?_⟩
  have hmem := (hinv_dc (D.finWeylAff v * x⁻¹) (g₂⁻¹ * g₁⁻¹)).mp hv
  simpa only [mul_inv_rev, inv_inv, map_inv] using hmem

/-- **Spherical double coset decomposition into Iwahori double cosets**:
`K n_x K = ⋃_{w₁, w₂ ∈ W_0} I n_{w₁ x w₂} I`. -/
theorem doubleCoset_integralRange_eq_iUnion_iwahori (F : Type u) [Field F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F] (x : D.extAffineWeylSubgroup) :
    DoubleCoset.doubleCoset (D.extWeylRep F x : D.points F)
        (D.integralPointsHom F).range (D.integralPointsHom F).range =
      ⋃ (w₁ : (t.rationalRootSystem ht).weylGroup) (w₂ : (t.rationalRootSystem ht).weylGroup),
        DoubleCoset.doubleCoset
          (D.extWeylRep F (D.finWeylAff w₁ * x * D.finWeylAff w₂) : D.points F)
          (D.iwahoriSubgroup F) (D.iwahoriSubgroup F) := by
  obtain ⟨π, hπ⟩ := TauCeti.exists_isUniformizer F
  let I := D.iwahoriSubgroup F
  let K := (D.integralPointsHom F).range
  have hIK : I ≤ K := D.iwahoriSubgroup_le_integralRange F
  ext g
  constructor
  · intro hg
    obtain ⟨k₁, hk₁, k₂, hk₂, rfl⟩ := DoubleCoset.mem_doubleCoset.mp hg
    obtain ⟨u₁, hu₁, -⟩ := D.existsUnique_weylRep_mem_doubleCoset_iwahori F hk₁
    obtain ⟨u₂, hu₂, -⟩ := D.existsUnique_weylRep_mem_doubleCoset_iwahori F hk₂
    let v₁ := scToRatWeylEquiv (ht := ht) u₁
    let v₂ := scToRatWeylEquiv (ht := ht) u₂
    have hu₁' : k₁ ∈ DoubleCoset.doubleCoset (D.extWeylRep F (D.finWeylAff v₁) : D.points F)
        I I := by
      have hpeq : D.affineWeylProj F ⟨D.weylRep F u₁, D.weylRep_mem_weylSubgroup F u₁⟩ =
          D.affineWeylProj F (D.extWeylRep F (D.finWeylAff v₁)) := by
        rw [D.affineWeylProj_weylRep, D.affineWeylProj_extWeylRep]
      rwa [← D.doubleCoset_iwahori_eq_of_affineWeylProj_eq F hpeq]
    have hu₂' : k₂ ∈ DoubleCoset.doubleCoset (D.extWeylRep F (D.finWeylAff v₂) : D.points F)
        I I := by
      have hpeq : D.affineWeylProj F ⟨D.weylRep F u₂, D.weylRep_mem_weylSubgroup F u₂⟩ =
          D.affineWeylProj F (D.extWeylRep F (D.finWeylAff v₂)) := by
        rw [D.affineWeylProj_weylRep, D.affineWeylProj_extWeylRep]
      rwa [← D.doubleCoset_iwahori_eq_of_affineWeylProj_eq F hpeq]
    have hstep1 := D.doubleCoset_finWeyl_mul_subset_iUnion F hπ v₁ x
      ⟨k₁, hu₁', (D.extWeylRep F x : D.points F),
        DoubleCoset.mem_doubleCoset_self _ _ _, rfl⟩
    obtain ⟨w₁, hw₁⟩ := Set.mem_iUnion.mp hstep1
    have hstep2 := D.doubleCoset_mul_finWeyl_subset_iUnion F hπ (D.finWeylAff w₁ * x) v₂
      ⟨k₁ * (D.extWeylRep F x : D.points F), hw₁, k₂, hu₂', rfl⟩
    obtain ⟨w₂, hw₂⟩ := Set.mem_iUnion.mp hstep2
    exact Set.mem_iUnion.mpr ⟨w₁, Set.mem_iUnion.mpr ⟨w₂, hw₂⟩⟩
  · intro hg
    obtain ⟨w₁, hg⟩ := Set.mem_iUnion.mp hg
    obtain ⟨w₂, hg⟩ := Set.mem_iUnion.mp hg
    let u₁ := (scToRatWeylEquiv (ht := ht)).symm w₁
    let u₂ := (scToRatWeylEquiv (ht := ht)).symm w₂
    let n : D.weylSubgroup F :=
      ⟨D.weylRep F u₁, D.weylRep_mem_weylSubgroup F u₁⟩ * D.extWeylRep F x *
        ⟨D.weylRep F u₂, D.weylRep_mem_weylSubgroup F u₂⟩
    have hpeq : D.affineWeylProj F n =
        D.affineWeylProj F (D.extWeylRep F (D.finWeylAff w₁ * x * D.finWeylAff w₂)) := by
      simp only [n, map_mul, D.affineWeylProj_weylRep, D.affineWeylProj_extWeylRep, u₁, u₂,
        MulEquiv.apply_symm_apply]
    rw [← D.doubleCoset_iwahori_eq_of_affineWeylProj_eq F hpeq] at hg
    obtain ⟨i₁, hi₁, i₂, hi₂, rfl⟩ := DoubleCoset.mem_doubleCoset.mp hg
    have hu₁K : D.weylRep F u₁ ∈ K :=
      ⟨D.weylRep 𝒪[F] u₁, D.integralPointsHom_weylRep F u₁⟩
    have hu₂K : D.weylRep F u₂ ∈ K :=
      ⟨D.weylRep 𝒪[F] u₂, D.integralPointsHom_weylRep F u₂⟩
    refine DoubleCoset.mem_doubleCoset.mpr
      ⟨i₁ * D.weylRep F u₁, mul_mem (hIK hi₁) hu₁K, D.weylRep F u₂ * i₂,
        mul_mem hu₂K (hIK hi₂), ?_⟩
    simp only [n, Subgroup.coe_mul]
    group

/-- Decomposition of a Cartan double coset `K μ(π) K` into Iwahori double cosets. -/
theorem doubleCoset_integralRange_cocharacter_eq_iUnion_iwahori (F : Type u) [Field F]
    [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] {π : Fˣ}
    (hπ : TauCeti.IsUniformizer (K := F) π) (μ : Fin t.rank → ℤ) :
    DoubleCoset.doubleCoset (D.torusPoints F fun k => π ^ μ k)
        (D.integralPointsHom F).range (D.integralPointsHom F).range =
      ⋃ (w₁ : (t.rationalRootSystem ht).weylGroup) (w₂ : (t.rationalRootSystem ht).weylGroup),
        DoubleCoset.doubleCoset
          (D.extWeylRep F (D.finWeylAff w₁ * D.transAff (-μ) * D.finWeylAff w₂) : D.points F)
          (D.iwahoriSubgroup F) (D.iwahoriSubgroup F) := by
  let tW : D.weylSubgroup F :=
    ⟨D.torusPoints F (fun k => π ^ μ k), D.torusPoints_mem_weylSubgroup F _⟩
  have hpeq : D.affineWeylProj F tW =
      D.affineWeylProj F (D.extWeylRep F (D.transAff (-μ))) := by
    rw [D.affineWeylProj_cocharacter F hπ μ, D.affineWeylProj_extWeylRep]
  have hKeq : DoubleCoset.doubleCoset (tW : D.points F)
        (D.integralPointsHom F).range (D.integralPointsHom F).range =
      DoubleCoset.doubleCoset (D.extWeylRep F (D.transAff (-μ)) : D.points F)
        (D.integralPointsHom F).range (D.integralPointsHom F).range := by
    have hIeq := D.doubleCoset_iwahori_eq_of_affineWeylProj_eq F hpeq
    have hmemI : (tW : D.points F) ∈
        DoubleCoset.doubleCoset (D.extWeylRep F (D.transAff (-μ)) : D.points F)
          (D.iwahoriSubgroup F) (D.iwahoriSubgroup F) := by
      rw [← hIeq]; exact DoubleCoset.mem_doubleCoset_self _ _ _
    obtain ⟨i₁, hi₁, i₂, hi₂, heq⟩ := DoubleCoset.mem_doubleCoset.mp hmemI
    exact DoubleCoset.doubleCoset_eq_of_mem (DoubleCoset.mem_doubleCoset.mpr
      ⟨i₁, D.iwahoriSubgroup_le_integralRange F hi₁, i₂,
        D.iwahoriSubgroup_le_integralRange F hi₂, heq⟩)
  rw [show D.torusPoints F (fun k => π ^ μ k) = (tW : D.points F) from rfl, hKeq]
  exact D.doubleCoset_integralRange_eq_iUnion_iwahori F (D.transAff (-μ))

/-- **Cartan decomposition**: every `g ∈ G(F)` belongs to `K μ(π) K` for a unique anti-dominant
coweight `μ ∈ X_*(T)_-`. -/
theorem existsUnique_antiDominant_mem_cartanCell (F : Type u) [Field F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F] {π : Fˣ}
    (hπ : TauCeti.IsUniformizer (K := F) π) (g : D.points F) :
    ∃! μ :
        {ν : Fin t.rank → ℤ // ∀ i, D.coordinateRoot (t.simpleIndex ht i) ⬝ᵥ ν ≤ 0},
      g ∈ DoubleCoset.doubleCoset (D.torusPoints F fun k => π ^ μ.1 k)
        (D.integralPointsHom F).range (D.integralPointsHom F).range := by
  obtain ⟨x, hx, hx_uniq⟩ := D.existsUnique_mem_iwahoriBruhatCell F g
  obtain ⟨μ, ⟨w₁, w₂, hxw⟩, hμ_uniq⟩ := D.existsUnique_antiDominant_doubleCoset x
  refine ⟨μ, ?_, ?_⟩
  · dsimp only
    rw [D.doubleCoset_integralRange_cocharacter_eq_iUnion_iwahori F hπ μ.1]
    exact Set.mem_iUnion.mpr ⟨w₁, Set.mem_iUnion.mpr ⟨w₂, hxw ▸ hx⟩⟩
  · intro ν hν
    rw [D.doubleCoset_integralRange_cocharacter_eq_iUnion_iwahori F hπ ν.1] at hν
    obtain ⟨v₁, hν⟩ := Set.mem_iUnion.mp hν
    obtain ⟨v₂, hν⟩ := Set.mem_iUnion.mp hν
    have hx_eq : D.finWeylAff v₁ * D.transAff (-ν.1) * D.finWeylAff v₂ = x := hx_uniq _ hν
    exact hμ_uniq ν ⟨v₁, v₂, hx_eq.symm⟩

/-- `W_0`-invariance of Cartan double cosets: `K (w μ)(π) K = K μ(π) K`. -/
theorem doubleCoset_cocharacter_weylAct (F : Type u) [Field F] [ValuativeRel F]
    (w : (t.rationalRootSystem ht).weylGroup) (u : Fˣ) (μ : Fin t.rank → ℤ) :
    DoubleCoset.doubleCoset (D.torusPoints F fun k => u ^ D.weylActCoweight w μ k)
        (D.integralPointsHom F).range (D.integralPointsHom F).range =
      DoubleCoset.doubleCoset (D.torusPoints F fun k => u ^ μ k)
        (D.integralPointsHom F).range (D.integralPointsHom F).range := by
  let w_sc := (scToRatWeylEquiv (ht := ht)).symm w
  have hw_conj := D.weylRep_conj_cocharacter F w_sc u μ
  simp only [w_sc, MulEquiv.apply_symm_apply] at hw_conj
  have hwK : D.weylRep F w_sc ∈ (D.integralPointsHom F).range :=
    ⟨D.weylRep 𝒪[F] w_sc, D.integralPointsHom_weylRep F w_sc⟩
  apply DoubleCoset.doubleCoset_eq_of_mem
  exact DoubleCoset.mem_doubleCoset.mpr ⟨D.weylRep F w_sc, hwK, (D.weylRep F w_sc)⁻¹,
    inv_mem hwK, hw_conj.symm⟩

end CartanDecomposition

end TauCeti.DynkinType.ChevalleyDatum
