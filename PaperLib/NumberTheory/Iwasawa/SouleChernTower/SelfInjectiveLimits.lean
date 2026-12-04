/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Injective
public import Mathlib.Data.ZMod.Basic
public import Mathlib.RepresentationTheory.Homological.GroupCohomology.LongExactSequence
public import PaperLib.RepresentationTheory.Homological.UniversalCoefficient
public import TauCeti.AlgebraicTopology.ClassifyingSpace.UniquelyDivisible
public import TauCeti.RepresentationTheory.Homological.GroupHomology.DirectedUnion

import Mathlib.Algebra.Module.Injective
import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.Tactic.Ring

/-!
# Self-Injectivity of `ℤ/nℤ`, Directed-Union Cohomology Limits, and Mod-`r^m` Acyclicity

This module establishes the homological limit and vanishing lemmas needed to pass from finite
groups to directed unions and algebraically closed fields with `ℤ/r^mℤ` coefficients:

1. **Self-injectivity of `ZMod n`**: For every `n ≠ 0`, `ZMod n` is an injective `ZMod n`-module
   by Baer's criterion (`zmod_self_injective`), hence an injective object of `ModuleCat (ZMod n)`
   (`zmod_moduleCat_injective`).
2. **Directed-union cohomology inverse limit**: For any directed covering `G = ⋃_i S i` of a group
   by subgroups and any injective `k`-module `N`, restriction defines an exact `k`-linear
   isomorphism `H^n(G, N) ≃ₗ[k] lim_i H^n(S i, N)` (`directedUnionCohomologyEquiv`), with no
   `lim¹` obstruction, via Cartan–Eilenberg duality and `groupHomology.exists_map_subtype_eq`.
3. **Mod-`r^m` acyclicity of uniquely `r`-divisible abelian groups**: Via the short exact
   sequence `0 → ZMod r → ZMod (r^(m+1)) → ZMod (r^m) → 0` and the `m = 1` field case
   (`TauCeti.subsingleton_groupHomology_of_bijective_zsmul`), every uniquely `r`-divisible abelian
   group has vanishing positive-degree cohomology with `ZMod (r^m)` coefficients
   (`subsingleton_groupCohomology_zmod_pow_of_bijective_pow`).
-/

public noncomputable section

open CategoryTheory Limits Rep groupCohomology

namespace PaperLib.NumberTheory.Iwasawa.SouleChernTower.SelfInjectiveLimits

universe u

/-! ### 1. Self-Injectivity of `ZMod n` -/

section ZModSelfInjective

/-- Every nonzero cyclic ring `ZMod n` is a self-injective module by Baer's criterion
(`\label{thm:sct-sil-zmod-injective}`). -/
theorem zmod_self_injective (n : ℕ) [NeZero n] : Module.Injective (ZMod n) (ZMod n) := by
  refine Module.Baer.injective fun I g ↦ ?_
  have hn_pos : 0 < n := NeZero.pos n
  let J : Ideal ℤ := I.comap (Int.castRingHom (ZMod n))
  let d : ℕ := (Submodule.IsPrincipal.generator J).natAbs
  have hgen_mem : (Submodule.IsPrincipal.generator J) ∈ J := Submodule.IsPrincipal.generator_mem J
  have hd_mem_J : (d : ℤ) ∈ J := by
    rcases Int.natAbs_eq (Submodule.IsPrincipal.generator J) with h | h
    · rw [← h]; exact hgen_mem
    · have : (d : ℤ) = -(Submodule.IsPrincipal.generator J) := by omega
      rw [this]; exact J.neg_mem hgen_mem
  have hd_mem : (d : ZMod n) ∈ I := by
    simpa [J, Ideal.mem_comap] using hd_mem_J
  have hn_mem_J : (n : ℤ) ∈ J := by
    simp [J, Ideal.mem_comap]
  have hd_dvd_n : d ∣ n := by
    have h1 : Submodule.IsPrincipal.generator J ∣ (n : ℤ) :=
      (Submodule.IsPrincipal.mem_iff_generator_dvd J).mp hn_mem_J
    exact Int.natAbs_dvd_natAbs.mpr h1
  obtain ⟨q, hq⟩ := hd_dvd_n
  have hd_pos : 0 < d := Nat.pos_of_ne_zero fun hd0 ↦ by simp [hd0] at hq; omega
  have hq_pos : 0 < q := Nat.pos_of_ne_zero fun hq0 ↦ by simp [hq0] at hq; omega
  let y : ZMod n := g ⟨(d : ZMod n), hd_mem⟩
  have hqy : (q : ZMod n) * y = 0 := by
    have hqd : (q : ZMod n) • (⟨(d : ZMod n), hd_mem⟩ : I) = 0 := by
      ext; change (q : ZMod n) * (d : ZMod n) = 0
      rw [← Nat.cast_mul, mul_comm, ← hq, ZMod.natCast_self]
    have hmap := map_smul g (q : ZMod n) ⟨(d : ZMod n), hd_mem⟩
    rw [hqd, map_zero, smul_eq_mul] at hmap
    exact hmap.symm
  have hd_dvd_y : d ∣ y.val := by
    have h0 : ((q * y.val : ℕ) : ZMod n) = 0 := by
      rw [Nat.cast_mul, ZMod.natCast_zmod_val]; exact hqy
    have hndvd : n ∣ q * y.val := (ZMod.natCast_eq_zero_iff (q * y.val) n).mp h0
    have hndvd' : q * d ∣ q * y.val := by rwa [mul_comm, ← hq]
    exact (Nat.mul_dvd_mul_iff_left hq_pos).mp hndvd'
  let c : ZMod n := ((y.val / d : ℕ) : ZMod n)
  have hcd : c * (d : ZMod n) = y := by
    dsimp [c]
    rw [← Nat.cast_mul, Nat.div_mul_cancel hd_dvd_y, ZMod.natCast_zmod_val]
  refine ⟨LinearMap.mulLeft (ZMod n) c, fun x hx ↦ ?_⟩
  have hx_mem_J : (x.val : ℤ) ∈ J := by
    simpa [J, Ideal.mem_comap, ZMod.natCast_zmod_val] using hx
  have hd_dvd_x : d ∣ x.val := by
    have h1 := (Submodule.IsPrincipal.mem_iff_generator_dvd J).mp hx_mem_J
    exact Int.natAbs_dvd_natAbs.mpr h1
  let r : ZMod n := ((x.val / d : ℕ) : ZMod n)
  have hxr : x = r * (d : ZMod n) := by
    dsimp [r]; rw [← Nat.cast_mul, Nat.div_mul_cancel hd_dvd_x, ZMod.natCast_zmod_val]
  have hsub : (⟨x, hx⟩ : I) = r • ⟨(d : ZMod n), hd_mem⟩ := by
    ext; exact hxr
  rw [LinearMap.mulLeft_apply, hsub, map_smul, smul_eq_mul]
  change c * x = r * y
  rw [← hcd, hxr]; ring

/-- `ModuleCat.of (ZMod n) (ZMod n)` is an injective object in `ModuleCat (ZMod n)`
(`\label{thm:sct-sil-zmod-injective}`). -/
scoped instance zmod_moduleCat_injective (n : ℕ) [NeZero n] :
    Injective (ModuleCat.of (ZMod n) (ZMod n)) :=
  have _ := zmod_self_injective n
  Module.injective_object_of_injective_module (ZMod n) (ZMod n)

end ZModSelfInjective

/-! ### 2. Directed-Union Cohomology Inverse Limit for Injective Targets -/

section DirectedLimit

/-- Canonical identification `Rep.res φ (Rep.trivial k H₂ N) ⟶ Rep.trivial k H₁ N`
(`\label{def:sct-sil-directed-limit}`). -/
@[expose] def resTrivialHom {k : Type u} [CommRing k] {H₁ H₂ : Type u} [Group H₁] [Group H₂]
    (φ : H₁ →* H₂) (N : Type u) [AddCommGroup N] [Module k N] :
    Rep.res φ (Rep.trivial k H₂ N) ⟶ Rep.trivial k H₁ N :=
  Rep.ofHom { toLinearMap := LinearMap.id, isIntertwining' := fun _ ↦ rfl }

/-- Canonical identification `Rep.trivial k H₁ N ⟶ Rep.res φ (Rep.trivial k H₂ N)`
(`\label{def:sct-sil-directed-limit}`). -/
@[expose] def trivialResHom {k : Type u} [CommRing k] {H₁ H₂ : Type u} [Group H₁] [Group H₂]
    (φ : H₁ →* H₂) (N : Type u) [AddCommGroup N] [Module k N] :
    Rep.trivial k H₁ N ⟶ Rep.res φ (Rep.trivial k H₂ N) :=
  Rep.ofHom { toLinearMap := LinearMap.id, isIntertwining' := fun _ ↦ rfl }

/-- Compatible inverse-limit submodule `lim_i H^n(S i, N)` of cohomology classes along a family
of subgroups `S : ι → Subgroup G` (`\label{def:sct-sil-directed-limit}`). -/
@[expose] def DirectedCohomologyLimit (k : Type u) [CommRing k] {G : Type u} [Group G]
    {ι : Type*} (S : ι → Subgroup G) (N : Type u) [AddCommGroup N] [Module k N] (n : ℕ) :
    Submodule k (∀ i : ι, groupCohomology (Rep.trivial k (S i) N) n) where
  carrier := {f | ∀ {i j : ι} (hij : S i ≤ S j),
    groupCohomology.map (Subgroup.inclusion hij)
      (resTrivialHom (k := k) (Subgroup.inclusion hij) N) n (f j) = f i}
  zero_mem' {_ _} _ := map_zero _
  add_mem' {f₁ f₂} h₁ h₂ {_ _} hij := by
    change groupCohomology.map (Subgroup.inclusion hij)
      (resTrivialHom (k := k) (Subgroup.inclusion hij) N) n (f₁ _ + f₂ _) = f₁ _ + f₂ _
    rw [map_add, h₁ hij, h₂ hij]
  smul_mem' c {f} hf {_ _} hij := by
    change groupCohomology.map (Subgroup.inclusion hij)
      (resTrivialHom (k := k) (Subgroup.inclusion hij) N) n (c • f _) = c • f _
    rw [map_smul, hf hij]

variable {k G : Type u} [CommRing k] [Group G]

private def ihomTrivialCohomIso (H : Type u) [Group H] (N : Type u)
    [AddCommGroup N] [Module k N] (n : ℕ) :
    groupCohomology ((Rep.ihom (Rep.trivial k H k)).obj (Rep.trivial k H N)) n ≅
      groupCohomology (Rep.trivial k H N) n where
  hom := groupCohomology.map (MonoidHom.id H) (Rep.ihomTrivialRingIso (k := k) (G := H) N).hom n
  inv := groupCohomology.map (MonoidHom.id H) (Rep.ihomTrivialRingIso (k := k) (G := H) N).inv n
  hom_inv_id := by
    rw [← groupCohomology.map_id_comp, Iso.hom_inv_id]
    exact groupCohomology.map_id n
  inv_hom_id := by
    rw [← groupCohomology.map_id_comp, Iso.inv_hom_id]
    exact groupCohomology.map_id n

private def trivialKroneckerEquiv (H : Type u) [Group H] (N : Type u) [AddCommGroup N]
    [Module k N] [Injective (ModuleCat.of k N)] (n : ℕ) :
    groupCohomology (Rep.trivial k H N) n ≃ₗ[k]
      (groupHomology (Rep.trivial k H k) n →ₗ[k] N) :=
  (ihomTrivialCohomIso (k := k) H N n).symm.toLinearEquiv.trans
    (groupCohomology.kroneckerLinearEquivOfInjective (Rep.trivial k H k) N n)

private theorem trivialKroneckerEquiv_map {H₁ H₂ : Type u} [Group H₁] [Group H₂]
    (φ : H₁ →* H₂) (N : Type u) [AddCommGroup N] [Module k N]
    [Injective (ModuleCat.of k N)] (n : ℕ)
    (α : groupCohomology (Rep.trivial k H₂ N) n)
    (z : groupHomology (Rep.trivial k H₁ k) n) :
    trivialKroneckerEquiv (k := k) H₁ N n
        (groupCohomology.map φ (resTrivialHom (k := k) φ N) n α) z =
      trivialKroneckerEquiv (k := k) H₂ N n α
        (groupHomology.map φ (trivialResHom (k := k) φ k) n z) := by
  let e₁ := Rep.ihomTrivialRingIso (k := k) (G := H₁) N
  let e₂ := Rep.ihomTrivialRingIso (k := k) (G := H₂) N
  let ψ := trivialResHom (k := k) φ k
  let idN := resTrivialHom (k := k) φ N
  have hcomm : (Rep.resFunctor φ).map e₂.inv ≫ φ.ihomTrivialPrecomp N ψ =
      idN ≫ e₁.inv := by
    apply Rep.hom_ext; apply Representation.IntertwiningMap.ext
    refine LinearMap.ext fun x ↦ LinearMap.ext fun r ↦ ?_
    exact (MonoidHom.ihomTrivialPrecomp_hom_apply φ N ψ (e₂.inv.hom x) r).trans
      ((Rep.ihomTrivialRingIso_inv_apply (k := k) (G := H₂) N x r).trans
        (Rep.ihomTrivialRingIso_inv_apply (k := k) (G := H₁) N x r).symm)
  have hmap : groupCohomology.map (MonoidHom.id H₁) e₁.inv n
        (groupCohomology.map φ idN n α) =
      groupCohomology.map φ (φ.ihomTrivialPrecomp N ψ) n
        (groupCohomology.map (MonoidHom.id H₂) e₂.inv n α) := by
    have hL := ConcreteCategory.congr_hom
      (groupCohomology.map_comp φ (MonoidHom.id H₁) idN e₁.inv n) α
    have hR := ConcreteCategory.congr_hom
      (groupCohomology.map_comp (MonoidHom.id H₂) φ e₂.inv (φ.ihomTrivialPrecomp N ψ) n) α
    exact hL.symm.trans ((congrArg (fun u ↦ groupCohomology.map φ u n α) hcomm.symm).trans hR)
  simp only [trivialKroneckerEquiv, ihomTrivialCohomIso, LinearEquiv.trans_apply,
    Iso.toLinearEquiv_apply, Iso.symm_hom]
  rw [groupCohomology.kroneckerLinearEquivOfInjective_apply,
    groupCohomology.kroneckerLinearEquivOfInjective_apply, hmap]
  exact groupCohomology.kronecker_map_changeOfGroups φ ψ N n _ z

/-- Restriction map from `H^n(G, N)` to `DirectedCohomologyLimit k S N n`
(`\label{def:sct-sil-directed-limit}`). -/
@[expose] def directedUnionCohomologyHom {ι : Type*} (S : ι → Subgroup G) (N : Type u)
    [AddCommGroup N] [Module k N] (n : ℕ) :
    groupCohomology (Rep.trivial k G N) n →ₗ[k] DirectedCohomologyLimit k S N n where
  toFun α :=
    ⟨fun i ↦ groupCohomology.map (S i).subtype (resTrivialHom (k := k) (S i).subtype N) n α,
      fun {i j} hij ↦ by
        have hcomp := ConcreteCategory.congr_hom
          (groupCohomology.map_comp (S j).subtype (Subgroup.inclusion hij)
            (resTrivialHom (k := k) (S j).subtype N)
            (resTrivialHom (k := k) (Subgroup.inclusion hij) N) n) α
        exact hcomp.symm⟩
  map_add' α β := by ext i; exact map_add _ α β
  map_smul' c α := by ext i; exact map_smul _ c α

/-- Restriction from a directed union `G = ⋃_i S i` to `DirectedCohomologyLimit k S N n` is a
`k`-linear isomorphism whenever `ModuleCat.of k N` is injective
(`\label{thm:sct-sil-directed-limit}`). -/
def directedUnionCohomologyEquiv {ι : Type*} [Nonempty ι] {S : ι → Subgroup G}
    (hS : Directed (· ≤ ·) S) (hG : ⨆ i, S i = ⊤) (N : Type u) [AddCommGroup N] [Module k N]
    [Injective (ModuleCat.of k N)] (n : ℕ) :
    groupCohomology (Rep.trivial k G N) n ≃ₗ[k] DirectedCohomologyLimit k S N n := by
  refine LinearEquiv.ofBijective (directedUnionCohomologyHom S N n) ⟨?_, ?_⟩
  · intro α β hαβ
    apply (trivialKroneckerEquiv (k := k) G N n).injective
    ext z
    obtain ⟨i, y, rfl⟩ := groupHomology.exists_map_subtype_eq (A := Rep.trivial k G k) hS hG z
    have h1 := trivialKroneckerEquiv_map (k := k) (S i).subtype N n α y
    have h2 := trivialKroneckerEquiv_map (k := k) (S i).subtype N n β y
    have hi : groupCohomology.map (S i).subtype (resTrivialHom (k := k) (S i).subtype N) n α =
        groupCohomology.map (S i).subtype (resTrivialHom (k := k) (S i).subtype N) n β :=
      congrFun (congrArg Subtype.val hαβ) i
    exact h1.symm.trans
      ((congrArg (fun u ↦ trivialKroneckerEquiv (k := k) (S i) N n u y) hi).trans h2)
  · intro f
    let inclH : ∀ {i j : ι} (hij : S i ≤ S j),
        groupHomology (Rep.trivial k (S i) k) n ⟶ groupHomology (Rep.trivial k (S j) k) n :=
      fun hij ↦ groupHomology.map (Subgroup.inclusion hij)
        (trivialResHom (k := k) (Subgroup.inclusion hij) k) n
    let subH : ∀ (i : ι),
        groupHomology (Rep.trivial k (S i) k) n ⟶ groupHomology (Rep.trivial k G k) n :=
      fun i ↦ groupHomology.map (S i).subtype (trivialResHom (k := k) (S i).subtype k) n
    have hsub_comp : ∀ {i j : ι} (hij : S i ≤ S j)
        (y : groupHomology (Rep.trivial k (S i) k) n),
        subH j (inclH hij y) = subH i y := fun hij y ↦ by
      have hc := ConcreteCategory.congr_hom
        (groupHomology.map_comp (Subgroup.inclusion hij) (S _).subtype
          (trivialResHom (k := k) (Subgroup.inclusion hij) k)
          (trivialResHom (k := k) (S _).subtype k) n) y
      exact hc.symm
    have hwell : ∀ {i₁ i₂ : ι} {y₁ : groupHomology (Rep.trivial k (S i₁) k) n}
        {y₂ : groupHomology (Rep.trivial k (S i₂) k) n},
        subH i₁ y₁ = subH i₂ y₂ →
        trivialKroneckerEquiv (k := k) (S i₁) N n (f.1 i₁) y₁ =
          trivialKroneckerEquiv (k := k) (S i₂) N n (f.1 i₂) y₂ := by
      intro i₁ i₂ y₁ y₂ heq
      obtain ⟨j, hj₁, hj₂⟩ := hS i₁ i₂
      let w₁ := inclH hj₁ y₁
      let w₂ := inclH hj₂ y₂
      have hw : subH j (w₁ - w₂) = 0 := by
        rw [map_sub, hsub_comp hj₁ y₁, hsub_comp hj₂ y₂, heq, sub_self]
      obtain ⟨l, hjl, hl⟩ :=
        groupHomology.exists_map_inclusion_eq_zero (A := Rep.trivial k G k) hS hG (w₁ - w₂) hw
      have hres_eq : (Rep.trivial k G k).resInclusionHom hjl =
          trivialResHom (k := k) (Subgroup.inclusion hjl) k :=
        Rep.hom_ext <| Representation.IntertwiningMap.ext <|
          LinearMap.ext fun x ↦ Rep.resInclusionHom_hom_apply (Rep.trivial k G k) hjl x
      rw [hres_eq] at hl
      change inclH hjl (w₁ - w₂) = 0 at hl
      rw [map_sub, sub_eq_zero] at hl
      have h1 : trivialKroneckerEquiv (k := k) (S i₁) N n (f.1 i₁) y₁ =
          trivialKroneckerEquiv (k := k) (S l) N n (f.1 l) (inclH hjl w₁) := by
        rw [← f.2 hj₁, ← f.2 hjl, trivialKroneckerEquiv_map, trivialKroneckerEquiv_map]
      have h2 : trivialKroneckerEquiv (k := k) (S i₂) N n (f.1 i₂) y₂ =
          trivialKroneckerEquiv (k := k) (S l) N n (f.1 l) (inclH hjl w₂) := by
        rw [← f.2 hj₂, ← f.2 hjl, trivialKroneckerEquiv_map, trivialKroneckerEquiv_map]
      rw [h1, h2]; exact congrArg (trivialKroneckerEquiv (k := k) (S l) N n (f.1 l)) hl
    let F : groupHomology (Rep.trivial k G k) n →ₗ[k] N :=
      { toFun z :=
          let h := groupHomology.exists_map_subtype_eq (A := Rep.trivial k G k) hS hG z
          trivialKroneckerEquiv (k := k) (S h.choose) N n (f.1 h.choose) h.choose_spec.choose
        map_add' z₁ z₂ := by
          obtain ⟨i₁, y₁, hy₁⟩ :=
            groupHomology.exists_map_subtype_eq (A := Rep.trivial k G k) hS hG z₁
          obtain ⟨i₂, y₂, hy₂⟩ :=
            groupHomology.exists_map_subtype_eq (A := Rep.trivial k G k) hS hG z₂
          obtain ⟨j, hj₁, hj₂⟩ := hS i₁ i₂
          have hw₁ : subH j (inclH hj₁ y₁) = z₁ := (hsub_comp hj₁ y₁).trans hy₁
          have hw₂ : subH j (inclH hj₂ y₂) = z₂ := (hsub_comp hj₂ y₂).trans hy₂
          have hw12 : subH j (inclH hj₁ y₁ + inclH hj₂ y₂) = z₁ + z₂ := by
            rw [map_add, hw₁, hw₂]
          have hL := hwell ((groupHomology.exists_map_subtype_eq (A := Rep.trivial k G k) hS hG
            (z₁ + z₂)).choose_spec.choose_spec.trans hw12.symm)
          have hR1 := hwell ((groupHomology.exists_map_subtype_eq (A := Rep.trivial k G k) hS hG
            z₁).choose_spec.choose_spec.trans hw₁.symm)
          have hR2 := hwell ((groupHomology.exists_map_subtype_eq (A := Rep.trivial k G k) hS hG
            z₂).choose_spec.choose_spec.trans hw₂.symm)
          rw [hL, hR1, hR2, map_add]
        map_smul' c z := by
          obtain ⟨i, y, hy⟩ :=
            groupHomology.exists_map_subtype_eq (A := Rep.trivial k G k) hS hG z
          have hcy : subH i (c • y) = c • z := by
            exact ((subH i).hom.map_smul c y).trans (congrArg (c • ·) hy)
          have hL := hwell ((groupHomology.exists_map_subtype_eq (A := Rep.trivial k G k) hS hG
            (c • z)).choose_spec.choose_spec.trans hcy.symm)
          have hR := hwell ((groupHomology.exists_map_subtype_eq (A := Rep.trivial k G k) hS hG
            z).choose_spec.choose_spec.trans hy.symm)
          rw [hL, hR]; exact ((trivialKroneckerEquiv (k := k) (S i) N n (f.1 i)).map_smul c y) }
    refine ⟨(trivialKroneckerEquiv (k := k) G N n).symm F, ?_⟩
    ext i
    apply (trivialKroneckerEquiv (k := k) (S i) N n).injective
    ext y
    change trivialKroneckerEquiv (k := k) (S i) N n
        (groupCohomology.map (S i).subtype (resTrivialHom (k := k) (S i).subtype N) n
          ((trivialKroneckerEquiv (k := k) G N n).symm F)) y = _
    rw [trivialKroneckerEquiv_map, LinearEquiv.apply_symm_apply]
    exact hwell (groupHomology.exists_map_subtype_eq (A := Rep.trivial k G k) hS hG
      (subH i y)).choose_spec.choose_spec

@[simp] theorem directedUnionCohomologyEquiv_apply {ι : Type*} [Nonempty ι]
    {S : ι → Subgroup G}
    (hS : Directed (· ≤ ·) S) (hG : ⨆ i, S i = ⊤) (N : Type u) [AddCommGroup N] [Module k N]
    [Injective (ModuleCat.of k N)] (n : ℕ) (α : groupCohomology (Rep.trivial k G N) n) (i : ι) :
    (directedUnionCohomologyEquiv hS hG N n α).1 i =
      groupCohomology.map (S i).subtype (resTrivialHom (k := k) (S i).subtype N) n α := by
  change (directedUnionCohomologyHom S N n α).1 i = _
  rfl

end DirectedLimit

/-! ### 3. Mod-`r^m` Acyclicity of Uniquely `r`-Divisible Abelian Groups -/

section ModPowAcyclicity

private theorem neg_one_pow_smul_zmod (N k : ℕ) (x : ZMod N) :
    ((-1 : ZMod N) ^ k) • x = ((-1 : ℤ) ^ k) • x := by
  rcases Nat.even_or_odd k with hk | hk
  · rw [hk.neg_one_pow, hk.neg_one_pow, one_smul, one_smul]
  · rw [hk.neg_one_pow, hk.neg_one_pow, neg_one_smul, neg_one_smul]

private theorem d_zmod_eq_int (N : ℕ) (G : Type) [Group G] (n : ℕ)
    (f : (Fin n → G) → ZMod N) :
    inhomogeneousCochains.d (Rep.trivial (ZMod N) G (ZMod N)) n f =
      inhomogeneousCochains.d (Rep.trivial ℤ G (ZMod N)) n f := by
  funext g
  simp only [inhomogeneousCochains.d_hom_apply, Representation.trivial_apply, neg_one_pow_smul_zmod]

/-- Additive equivalence identifying `H^n(G, ZMod N)` computed over `ZMod N` with `H^n(G, ZMod N)`
computed over `ℤ` (`\label{lem:sct-sil-zmod-int}`). -/
def groupCohomologyZModAddEquivInt (N : ℕ) (G : Type) [Group G] (n : ℕ) :
    groupCohomology (Rep.trivial (ZMod N) G (ZMod N)) n ≃+
      groupCohomology (Rep.trivial ℤ G (ZMod N)) n := by
  let AZ := Rep.trivial (ZMod N) G (ZMod N)
  let AI := Rep.trivial ℤ G (ZMod N)
  let fwdZ : cocycles AZ n →+ cocycles AI n :=
    { toFun c := cocyclesMk (iCocycles AZ n c) (by
        rw [← d_zmod_eq_int, ← inhomogeneousCochains.d_def]
        exact (inhomogeneousCochains AZ).moduleCat_d_iCycles_apply n (n + 1) c)
      map_zero' := (inhomogeneousCochains AI).moduleCat_iCycles_injective n <| by
        change iCocycles AI n _ = iCocycles AI n 0
        rw [iCocycles_mk, map_zero, map_zero]
      map_add' c₁ c₂ := (inhomogeneousCochains AI).moduleCat_iCycles_injective n <| by
        change iCocycles AI n _ = iCocycles AI n (_ + _)
        rw [iCocycles_mk, map_add, map_add, iCocycles_mk, iCocycles_mk] }
  let bwdZ : cocycles AI n →+ cocycles AZ n :=
    { toFun c := cocyclesMk (iCocycles AI n c) (by
        rw [d_zmod_eq_int, ← inhomogeneousCochains.d_def]
        exact (inhomogeneousCochains AI).moduleCat_d_iCycles_apply n (n + 1) c)
      map_zero' := (inhomogeneousCochains AZ).moduleCat_iCycles_injective n <| by
        change iCocycles AZ n _ = iCocycles AZ n 0
        rw [iCocycles_mk, map_zero, map_zero]
      map_add' c₁ c₂ := (inhomogeneousCochains AZ).moduleCat_iCycles_injective n <| by
        change iCocycles AZ n _ = iCocycles AZ n (_ + _)
        rw [iCocycles_mk, map_add, map_add, iCocycles_mk, iCocycles_mk] }
  have hker_fwd : (π AZ n).hom.toAddMonoidHom.ker ≤
      ((π AI n).hom.toAddMonoidHom.comp fwdZ).ker := by
    intro c hc
    rw [AddMonoidHom.mem_ker] at hc ⊢
    change π AI n (fwdZ c) = 0
    cases n with
    | zero =>
      have hp : (ComplexShape.up ℕ).prev 0 = (ComplexShape.up ℕ).prev 0 := rfl
      obtain ⟨u, hu⟩ := ((inhomogeneousCochains AZ).moduleCat_homologyπ_eq_zero_iff hp c).mp hc
      rw [(inhomogeneousCochains AI).moduleCat_homologyπ_eq_zero_iff hp]
      have h0 : (inhomogeneousCochains AZ).d ((ComplexShape.up ℕ).prev 0) 0 = 0 :=
        (inhomogeneousCochains AZ).shape _ _ (by simp)
      have hc0 : iCocycles AZ 0 c = 0 := by
        have hi := congrArg (iCocycles AZ 0) hu.symm
        rwa [← ConcreteCategory.comp_apply, HomologicalComplex.toCycles_i, h0] at hi
      refine ⟨0, (inhomogeneousCochains AI).moduleCat_iCycles_injective 0 ?_⟩
      change iCocycles AI 0 _ = iCocycles AI 0 (fwdZ c)
      rw [map_zero, map_zero]; dsimp [fwdZ]; rw [iCocycles_mk, hc0]
    | succ m =>
      have hm : (ComplexShape.up ℕ).prev (m + 1) = m := CochainComplex.prev_nat_succ m
      obtain ⟨u, hu⟩ := ((inhomogeneousCochains AZ).moduleCat_homologyπ_eq_zero_iff hm c).mp hc
      rw [(inhomogeneousCochains AI).moduleCat_homologyπ_eq_zero_iff hm]
      refine ⟨(u : (Fin m → G) → ZMod N),
        (inhomogeneousCochains AI).moduleCat_iCycles_injective (m + 1) ?_⟩
      have hi := congrArg (iCocycles AZ (m + 1)) hu
      rw [← ConcreteCategory.comp_apply, HomologicalComplex.toCycles_i] at hi
      rw [← ConcreteCategory.comp_apply, HomologicalComplex.toCycles_i]
      have hd1 : (inhomogeneousCochains AI).d m (m + 1) (u : (Fin m → G) → ZMod N) =
          inhomogeneousCochains.d AI m u := by rw [inhomogeneousCochains.d_def]
      have hd2 : (inhomogeneousCochains AZ).d m (m + 1) (u : (Fin m → G) → ZMod N) =
          inhomogeneousCochains.d AZ m u := by rw [inhomogeneousCochains.d_def]
      change (inhomogeneousCochains AI).d m (m + 1) (u : (Fin m → G) → ZMod N) =
        iCocycles AI (m + 1) (fwdZ c)
      dsimp [fwdZ]
      rw [iCocycles_mk, hd1, ← d_zmod_eq_int, ← hd2, hi]
  have hker_bwd : (π AI n).hom.toAddMonoidHom.ker ≤
      ((π AZ n).hom.toAddMonoidHom.comp bwdZ).ker := by
    intro c hc
    rw [AddMonoidHom.mem_ker] at hc ⊢
    change π AZ n (bwdZ c) = 0
    cases n with
    | zero =>
      have hp : (ComplexShape.up ℕ).prev 0 = (ComplexShape.up ℕ).prev 0 := rfl
      obtain ⟨u, hu⟩ := ((inhomogeneousCochains AI).moduleCat_homologyπ_eq_zero_iff hp c).mp hc
      rw [(inhomogeneousCochains AZ).moduleCat_homologyπ_eq_zero_iff hp]
      have h0 : (inhomogeneousCochains AI).d ((ComplexShape.up ℕ).prev 0) 0 = 0 :=
        (inhomogeneousCochains AI).shape _ _ (by simp)
      have hc0 : iCocycles AI 0 c = 0 := by
        have hi := congrArg (iCocycles AI 0) hu.symm
        rwa [← ConcreteCategory.comp_apply, HomologicalComplex.toCycles_i, h0] at hi
      refine ⟨0, (inhomogeneousCochains AZ).moduleCat_iCycles_injective 0 ?_⟩
      change iCocycles AZ 0 _ = iCocycles AZ 0 (bwdZ c)
      rw [map_zero, map_zero]; dsimp [bwdZ]; rw [iCocycles_mk, hc0]
    | succ m =>
      have hm : (ComplexShape.up ℕ).prev (m + 1) = m := CochainComplex.prev_nat_succ m
      obtain ⟨u, hu⟩ := ((inhomogeneousCochains AI).moduleCat_homologyπ_eq_zero_iff hm c).mp hc
      rw [(inhomogeneousCochains AZ).moduleCat_homologyπ_eq_zero_iff hm]
      refine ⟨(u : (Fin m → G) → ZMod N),
        (inhomogeneousCochains AZ).moduleCat_iCycles_injective (m + 1) ?_⟩
      have hi := congrArg (iCocycles AI (m + 1)) hu
      rw [← ConcreteCategory.comp_apply, HomologicalComplex.toCycles_i] at hi
      rw [← ConcreteCategory.comp_apply, HomologicalComplex.toCycles_i]
      have hd1 : (inhomogeneousCochains AZ).d m (m + 1) (u : (Fin m → G) → ZMod N) =
          inhomogeneousCochains.d AZ m u := by rw [inhomogeneousCochains.d_def]
      have hd2 : (inhomogeneousCochains AI).d m (m + 1) (u : (Fin m → G) → ZMod N) =
          inhomogeneousCochains.d AI m u := by rw [inhomogeneousCochains.d_def]
      change (inhomogeneousCochains AZ).d m (m + 1) (u : (Fin m → G) → ZMod N) =
        iCocycles AZ (m + 1) (bwdZ c)
      dsimp [bwdZ]
      rw [iCocycles_mk, hd1, d_zmod_eq_int, ← hd2, hi]
  let toFun := AddMonoidHom.liftOfSurjective (π AZ n).hom.toAddMonoidHom
    ((inhomogeneousCochains AZ).moduleCat_homologyπ_surjective n)
    ⟨(π AI n).hom.toAddMonoidHom.comp fwdZ, hker_fwd⟩
  let invFun := AddMonoidHom.liftOfSurjective (π AI n).hom.toAddMonoidHom
    ((inhomogeneousCochains AI).moduleCat_homologyπ_surjective n)
    ⟨(π AZ n).hom.toAddMonoidHom.comp bwdZ, hker_bwd⟩
  have hto (c : cocycles AZ n) : toFun (π AZ n c) = π AI n (fwdZ c) :=
    AddMonoidHom.liftOfRightInverse_comp_apply _ _ _ _ c
  have hinv (c : cocycles AI n) : invFun (π AI n c) = π AZ n (bwdZ c) :=
    AddMonoidHom.liftOfRightInverse_comp_apply _ _ _ _ c
  exact
    { toFun := toFun
      invFun := invFun
      map_add' := toFun.map_add'
      left_inv := fun x ↦ by
        obtain ⟨c, rfl⟩ := (inhomogeneousCochains AZ).moduleCat_homologyπ_surjective n x
        change invFun (toFun (π AZ n c)) = π AZ n c
        rw [hto, hinv]; congr 1
        apply (inhomogeneousCochains AZ).moduleCat_iCycles_injective n
        change iCocycles AZ n (bwdZ (fwdZ c)) = iCocycles AZ n c
        dsimp [fwdZ, bwdZ]; rw [iCocycles_mk, iCocycles_mk]
      right_inv := fun x ↦ by
        obtain ⟨c, rfl⟩ := (inhomogeneousCochains AI).moduleCat_homologyπ_surjective n x
        change toFun (invFun (π AI n c)) = π AI n c
        rw [hinv, hto]; congr 1
        apply (inhomogeneousCochains AI).moduleCat_iCycles_injective n
        change iCocycles AI n (fwdZ (bwdZ c)) = iCocycles AI n c
        dsimp [fwdZ, bwdZ]; rw [iCocycles_mk, iCocycles_mk] }

private def zmodPowShortComplex (r m : ℕ) [Fact r.Prime] (G : Type) [Group G] :
    ShortComplex (Rep ℤ G) where
  X₁ := Rep.trivial ℤ G (ZMod r)
  X₂ := Rep.trivial ℤ G (ZMod (r ^ (m + 1)))
  X₃ := Rep.trivial ℤ G (ZMod (r ^ m))
  f := Rep.ofHom
    { toFun x := ((r ^ m * x.val : ℕ) : ZMod (r ^ (m + 1)))
      map_add' x y := by
        have hlt : x.val < r := x.val_lt
        have hly : y.val < r := y.val_lt
        rw [ZMod.val_add]
        by_cases h : x.val + y.val < r
        · rw [Nat.mod_eq_of_lt h, mul_add, Nat.cast_add]
        · have hge : r ≤ x.val + y.val := not_lt.mp h
          rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt (by omega),
            Nat.mul_sub_left_distrib, Nat.cast_sub (Nat.mul_le_mul_left _ hge),
            ← pow_succ, ZMod.natCast_self, sub_zero, mul_add, Nat.cast_add]
      map_smul' z x := by
        induction z using Int.induction_on with
        | zero => simp
        | succ k ih =>
          simp only [RingHom.id_apply, add_smul, one_smul] at ih ⊢
          have hadd : ∀ a b : ZMod r, ((r ^ m * (a + b).val : ℕ) : ZMod (r ^ (m + 1))) =
              ((r ^ m * a.val : ℕ) : ZMod (r ^ (m + 1))) +
                ((r ^ m * b.val : ℕ) : ZMod (r ^ (m + 1))) := fun a b ↦ by
            have ha := a.val_lt; have hb := b.val_lt
            rw [ZMod.val_add]
            by_cases h : a.val + b.val < r
            · rw [Nat.mod_eq_of_lt h, mul_add, Nat.cast_add]
            · have hge : r ≤ a.val + b.val := not_lt.mp h
              rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt (by omega),
                Nat.mul_sub_left_distrib, Nat.cast_sub (Nat.mul_le_mul_left _ hge),
                ← pow_succ, ZMod.natCast_self, sub_zero, mul_add, Nat.cast_add]
          rw [hadd, ih]
        | pred k ih =>
          simp only [RingHom.id_apply, sub_smul, one_smul] at ih ⊢
          have hadd : ∀ a b : ZMod r, ((r ^ m * (a + b).val : ℕ) : ZMod (r ^ (m + 1))) =
              ((r ^ m * a.val : ℕ) : ZMod (r ^ (m + 1))) +
                ((r ^ m * b.val : ℕ) : ZMod (r ^ (m + 1))) := fun a b ↦ by
            have ha := a.val_lt; have hb := b.val_lt
            rw [ZMod.val_add]
            by_cases h : a.val + b.val < r
            · rw [Nat.mod_eq_of_lt h, mul_add, Nat.cast_add]
            · have hge : r ≤ a.val + b.val := not_lt.mp h
              rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt (by omega),
                Nat.mul_sub_left_distrib, Nat.cast_sub (Nat.mul_le_mul_left _ hge),
                ← pow_succ, ZMod.natCast_self, sub_zero, mul_add, Nat.cast_add]
          have hsub := hadd ((-k : ℤ) • x - x) x
          rw [sub_add_cancel] at hsub
          exact eq_sub_of_add_eq (hsub.symm.trans ih)
      isIntertwining' _ := by ext _; rfl }
  g := Rep.ofHom
    { toLinearMap := (ZMod.castHom (pow_dvd_pow r (Nat.le_succ m)) (ZMod (r ^ m))).toIntLinearMap
      isIntertwining' _ := by ext _; rfl }
  zero := by
    apply Rep.hom_ext; apply Representation.IntertwiningMap.ext; ext x
    change ZMod.castHom (pow_dvd_pow r (Nat.le_succ m)) (ZMod (r ^ m))
      ((r ^ m * x.val : ℕ) : ZMod (r ^ (m + 1))) = 0
    rw [map_natCast, Nat.cast_mul, ZMod.natCast_self, zero_mul]

private theorem zmodPowShortComplex_shortExact (r m : ℕ) [Fact r.Prime] (G : Type) [Group G] :
    (zmodPowShortComplex r m G).ShortExact := by
  have hr_pos : 0 < r := (Fact.out : r.Prime).pos
  have hrm_pos : 0 < r ^ m := pow_pos hr_pos m
  have : NeZero (r ^ (m + 1)) := ⟨pow_ne_zero (m + 1) hr_pos.ne'⟩
  have : NeZero (r ^ m) := ⟨hrm_pos.ne'⟩
  have hf_inj : Function.Injective (zmodPowShortComplex r m G).f.hom := by
    intro a b hab
    change ((r ^ m * a.val : ℕ) : ZMod (r ^ (m + 1))) =
      ((r ^ m * b.val : ℕ) : ZMod (r ^ (m + 1))) at hab
    have hlt1 : r ^ m * a.val < r ^ (m + 1) := by
      rw [pow_succ]; exact Nat.mul_lt_mul_of_pos_left a.val_lt hrm_pos
    have hlt2 : r ^ m * b.val < r ^ (m + 1) := by
      rw [pow_succ]; exact Nat.mul_lt_mul_of_pos_left b.val_lt hrm_pos
    have hval := congrArg ZMod.val hab
    rw [ZMod.val_natCast_of_lt hlt1, ZMod.val_natCast_of_lt hlt2] at hval
    exact ZMod.val_injective r (Nat.eq_of_mul_eq_mul_left hrm_pos hval)
  have hg_surj : Function.Surjective (zmodPowShortComplex r m G).g.hom :=
    ZMod.castHom_surjective (pow_dvd_pow r (Nat.le_succ m))
  have hmono : Mono (zmodPowShortComplex r m G).f :=
    (Rep.mono_iff_injective _).mpr hf_inj
  have hepi : Epi (zmodPowShortComplex r m G).g :=
    (Rep.epi_iff_surjective _).mpr hg_surj
  refine { exact := ?_, mono_f := hmono, epi_g := hepi }
  rw [← ShortComplex.exact_map_iff_of_faithful _ (forget₂ (Rep ℤ G) (ModuleCat ℤ)),
    ShortComplex.moduleCat_exact_iff]
  intro y hy
  let y' : ZMod (r ^ (m + 1)) := y
  change ZMod.castHom (pow_dvd_pow r (Nat.le_succ m)) (ZMod (r ^ m)) y' = 0 at hy
  have hcast : ((y'.val : ℕ) : ZMod (r ^ m)) = 0 := by
    have h := congrArg (ZMod.castHom (pow_dvd_pow r (Nat.le_succ m)) (ZMod (r ^ m)))
      (ZMod.natCast_zmod_val y')
    rwa [map_natCast, hy] at h
  have hdvd : r ^ m ∣ y'.val := (ZMod.natCast_eq_zero_iff y'.val (r ^ m)).mp hcast
  obtain ⟨q, hq⟩ := hdvd
  have hqlt : q < r := by
    have hlt : y'.val < r ^ (m + 1) := y'.val_lt
    rw [hq, pow_succ] at hlt
    exact Nat.lt_of_mul_lt_mul_left hlt
  refine ⟨(q : ZMod r), ?_⟩
  change ((r ^ m * (q : ZMod r).val : ℕ) : ZMod (r ^ (m + 1))) = y'
  rw [ZMod.val_natCast_of_lt hqlt, ← hq, ZMod.natCast_zmod_val]

/-- For every prime `r`, `m ≥ 1`, and abelian group `A` on which `a ↦ r • a` is bijective,
all positive-degree cohomology groups `H^{n+1}(Multiplicative A, ZMod (r^m))` vanish
(`\label{thm:sct-sil-mod-pow-acyclic}`). -/
theorem subsingleton_groupCohomology_zmod_pow_of_bijective_zsmul (r : ℕ) [Fact r.Prime]
    (m : ℕ) (hm : 1 ≤ m) {A : Type} [AddCommGroup A]
    (hA : Function.Bijective fun a : A ↦ (r : ℤ) • a) (n : ℕ) :
    Subsingleton (groupCohomology
      (Rep.trivial (ZMod (r ^ m)) (Multiplicative A) (ZMod (r ^ m))) (n + 1)) := by
  have : NeZero r := ⟨(Fact.out : r.Prime).ne_zero⟩
  have h1 : Subsingleton
      (groupCohomology (Rep.trivial ℤ (Multiplicative A) (ZMod r)) (n + 1)) := by
    have hhom : Subsingleton
        (groupHomology (Rep.trivial (ZMod r) (Multiplicative A) (ZMod r)) (n + 1)) :=
      TauCeti.subsingleton_groupHomology_of_bijective_zsmul (ZMod r) (m := (r : ℤ))
        (by simp) hA n
    have : Subsingleton
        (groupCohomology (Rep.trivial (ZMod r) (Multiplicative A) (ZMod r)) (n + 1)) :=
      (trivialKroneckerEquiv (k := ZMod r) (Multiplicative A) (ZMod r) (n + 1)).toEquiv.subsingleton
    exact (groupCohomologyZModAddEquivInt r (Multiplicative A) (n + 1)).symm.toEquiv.subsingleton
  suffices hInt : ∀ k : ℕ, 1 ≤ k → Subsingleton
      (groupCohomology (Rep.trivial ℤ (Multiplicative A) (ZMod (r ^ k))) (n + 1)) by
    have := hInt m hm
    exact (groupCohomologyZModAddEquivInt (r ^ m) (Multiplicative A) (n + 1)).toEquiv.subsingleton
  intro k hk
  induction k with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero => rw [pow_one]; exact h1
    | succ k =>
      have hk1 := ih (by omega)
      have hex := (groupCohomology.mapShortComplex₂_exact
        (zmodPowShortComplex_shortExact r (k + 1) (Multiplicative A)) (n + 1))
      have hker := (ShortComplex.moduleCat_exact_iff _).mp hex
      refine ⟨fun x y ↦ ?_⟩
      have hx : ((groupCohomology.mapShortComplex₂ (zmodPowShortComplex r (k + 1)
          (Multiplicative A)) (n + 1)).g) (x - y) = 0 :=
        @Subsingleton.elim _ hk1 _ _
      obtain ⟨z, hz⟩ := hker (x - y) hx
      have hz0 : z = 0 := @Subsingleton.elim _ h1 z 0
      rw [hz0, map_zero] at hz
      exact sub_eq_zero.mp hz.symm

/-- Multiplicative form of `subsingleton_groupCohomology_zmod_pow_of_bijective_zsmul`:
if `q ↦ q^r` is bijective on `Q`, then `H^{n+1}(Q, ZMod (r^m))` vanishes for every `m ≥ 1`
(`\label{thm:sct-sil-mod-pow-acyclic}`). -/
theorem subsingleton_groupCohomology_zmod_pow_of_bijective_pow (r : ℕ) [Fact r.Prime]
    (m : ℕ) (hm : 1 ≤ m) {Q : Type} [CommGroup Q]
    (hQ : Function.Bijective fun q : Q ↦ q ^ r) (n : ℕ) :
    Subsingleton (groupCohomology (Rep.trivial (ZMod (r ^ m)) Q (ZMod (r ^ m))) (n + 1)) := by
  have hA : Function.Bijective fun a : Additive Q ↦ (r : ℤ) • a := by
    have hpow : (fun a : Additive Q ↦ (r : ℤ) • a) =
        Additive.ofMul ∘ (fun q : Q ↦ q ^ r) ∘ Additive.toMul := by
      funext a; simp
    rw [hpow]
    exact Additive.ofMul.bijective.comp (hQ.comp Additive.toMul.bijective)
  have hsub := subsingleton_groupCohomology_zmod_pow_of_bijective_zsmul r m hm hA n
  let e : Multiplicative (Additive Q) ≃* Q := MulEquiv.multiplicativeAdditive Q
  let fwd := groupCohomology.map e.toMonoidHom
    (resTrivialHom (k := ZMod (r ^ m)) e.toMonoidHom (ZMod (r ^ m))) (n + 1)
  let bwd := groupCohomology.map e.symm.toMonoidHom
    (resTrivialHom (k := ZMod (r ^ m)) e.symm.toMonoidHom (ZMod (r ^ m))) (n + 1)
  refine ⟨fun x y ↦ ?_⟩
  have hcomp : ∀ z, bwd (fwd z) = z := fun z ↦ by
    have h := ConcreteCategory.congr_hom
      (groupCohomology.map_comp e.toMonoidHom e.symm.toMonoidHom
        (resTrivialHom (k := ZMod (r ^ m)) e.toMonoidHom (ZMod (r ^ m)))
        (resTrivialHom (k := ZMod (r ^ m)) e.symm.toMonoidHom (ZMod (r ^ m))) (n + 1)) z
    have hid : e.toMonoidHom.comp e.symm.toMonoidHom = MonoidHom.id Q := by ext _; simp [e]
    have hres : (Rep.resFunctor e.symm.toMonoidHom).map
        (resTrivialHom (k := ZMod (r ^ m)) e.toMonoidHom (ZMod (r ^ m))) ≫
        resTrivialHom (k := ZMod (r ^ m)) e.symm.toMonoidHom (ZMod (r ^ m)) =
        resTrivialHom (k := ZMod (r ^ m)) (e.toMonoidHom.comp e.symm.toMonoidHom)
          (ZMod (r ^ m)) := rfl
    have h2 : groupCohomology.map (e.toMonoidHom.comp e.symm.toMonoidHom)
        (resTrivialHom (k := ZMod (r ^ m)) (e.toMonoidHom.comp e.symm.toMonoidHom)
          (ZMod (r ^ m))) (n + 1) z = z := by
      have hid_eq : ∀ (φ : Q →* Q) (hφ : φ = MonoidHom.id Q),
          groupCohomology.map φ (resTrivialHom (k := ZMod (r ^ m)) φ (ZMod (r ^ m))) (n + 1) z =
            z := by
        rintro _ rfl
        have h1 : resTrivialHom (k := ZMod (r ^ m)) (MonoidHom.id Q) (ZMod (r ^ m)) =
            𝟙 (Rep.trivial (ZMod (r ^ m)) Q (ZMod (r ^ m))) := rfl
        rw [h1]
        exact ConcreteCategory.congr_hom (groupCohomology.map_id (n + 1)) z
      exact hid_eq _ hid
    exact h.symm.trans (by rw [hres]; exact h2)
  rw [← hcomp x, ← hcomp y]
  exact congrArg bwd (@Subsingleton.elim _ hsub _ _)

end ModPowAcyclicity

end PaperLib.NumberTheory.Iwasawa.SouleChernTower.SelfInjectiveLimits
