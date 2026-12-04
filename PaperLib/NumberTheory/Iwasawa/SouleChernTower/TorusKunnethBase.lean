/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.Iwasawa.SouleChernTower.CyclicTorusKunneth
public import PaperLib.NumberTheory.Iwasawa.SouleChernTower.SelfInjectiveLimits

import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-!
# Cyclic Functoriality and Iterated Künneth Decomposition for Torus Products

For a finite cyclic group `C`, an acyclic complement `H`, and a commutative ring `k` with
`(Nat.card C : k) = 0`, this module establishes:
1. Carry-coboundary functoriality of `cyclicGenTwo` and `cyclicGenOne`, the `H^1`-killing lemma
   under divisibility of group indices, and the generator-independent canonical class
   `canonicalGenTwo ζ ∈ H^2(C, ZMod n)` with exact naturality, Galois equivariance, and
   `m + 1 → m` coherence.
2. Iterated Künneth decomposition `torusProdKunnethEquiv` for `(Fin N → C) × H`, injectivity of
   the even polynomial map `torusProdPolyHom`, odd-degree killing under `H^1`-killing maps, and
   even-degree polynomial surjectivity after `H^1`-killing.
-/

public noncomputable section

open CategoryTheory Limits MonoidalCategory Rep groupCohomology
open Rep.FiniteCyclicGroup
open TauCeti (cyclicLog pow_cyclicLog cyclicLog_lt cyclicLog_pow cyclicLog_mul)
open PaperLib.NumberTheory.Iwasawa.SouleChernTower.CyclicCohomologyRing
open PaperLib.NumberTheory.Iwasawa.SouleChernTower.CyclicProdResolution
open PaperLib.NumberTheory.Iwasawa.SouleChernTower.CyclicTorusKunneth
open PaperLib.NumberTheory.Iwasawa.SouleChernTower.SelfInjectiveLimits

namespace PaperLib.NumberTheory.Iwasawa.SouleChernTower.TorusKunnethBase

universe u

/-! ### 1. Carry-Coboundary Functoriality, `H^1` Killing, and Canonical Generator -/

section CyclicFunctoriality

private theorem map_H2π_trivial {k G₁ G₂ : Type u} [CommRing k] [Group G₁] [Group G₂]
    (φ : G₁ →* G₂) (z : cocycles₂ (Rep.trivial k G₂ k)) :
    groupCohomology.map φ (resTrivialSelf k φ) 2 (H2π (Rep.trivial k G₂ k) z) =
      H2π (Rep.trivial k G₁ k)
        ⟨fun p ↦ z (φ p.1, φ p.2), (mem_cocycles₂_iff _).mpr fun a b c ↦ by
          simpa only [Rep.trivial_ρ_apply, Representation.trivial_apply, map_mul] using
            (mem_cocycles₂_iff z).mp z.2 (φ a) (φ b) (φ c)⟩ := by
  let A₂ := Rep.trivial k G₂ k; let A₁ := Rep.trivial k G₁ k
  change groupCohomology.map φ (resTrivialSelf k φ) 2 (π A₂ 2 ((isoCocycles₂ A₂).inv z)) =
    π A₁ 2 ((isoCocycles₂ A₁).inv _)
  rw [π_map_apply φ (resTrivialSelf k φ) 2 ((isoCocycles₂ A₂).inv z)]; congr 1
  apply (inhomogeneousCochains A₁).moduleCat_iCycles_injective 2
  change iCocycles A₁ 2 _ = iCocycles A₁ 2 _
  rw [(inhomogeneousCochains A₂).moduleCat_iCycles_cyclesMap_apply 2,
    isoCocycles₂_inv_comp_iCocycles_apply, isoCocycles₂_inv_comp_iCocycles_apply]; rfl

private theorem map_H1π_trivial {k G₁ G₂ : Type u} [CommRing k] [Group G₁] [Group G₂]
    (φ : G₁ →* G₂) (z : cocycles₁ (Rep.trivial k G₂ k)) :
    groupCohomology.map φ (resTrivialSelf k φ) 1 (H1π (Rep.trivial k G₂ k) z) =
      H1π (Rep.trivial k G₁ k)
        ⟨fun x ↦ z (φ x), (mem_cocycles₁_iff _).mpr fun a b ↦ by
          simpa only [Rep.trivial_ρ_apply, Representation.trivial_apply, map_mul] using
            (mem_cocycles₁_iff z).mp z.2 (φ a) (φ b)⟩ := by
  let A₂ := Rep.trivial k G₂ k; let A₁ := Rep.trivial k G₁ k
  change groupCohomology.map φ (resTrivialSelf k φ) 1 (π A₂ 1 ((isoCocycles₁ A₂).inv z)) =
    π A₁ 1 ((isoCocycles₁ A₁).inv _)
  rw [π_map_apply φ (resTrivialSelf k φ) 1 ((isoCocycles₁ A₂).inv z)]; congr 1
  apply (inhomogeneousCochains A₁).moduleCat_iCycles_injective 1
  change iCocycles A₁ 1 _ = iCocycles A₁ 1 _
  rw [(inhomogeneousCochains A₂).moduleCat_iCycles_cyclesMap_apply 1,
    isoCocycles₁_inv_comp_iCocycles_apply, isoCocycles₁_inv_comp_iCocycles_apply]; rfl

/-- **Carry-Coboundary Functoriality in `H^2`**: for any homomorphism `φ : C₁ →* C₂` between finite
cyclic groups `⟨g₁⟩` and `⟨g₂⟩` satisfying `φ g₁ = g₂ ^ s` and `s * orderOf g₁ = c * orderOf g₂`,
pullback satisfies `φ^*(t_{g₂}) = c • t_{g₁}` over any commutative ring `k`
(`\label{thm:sct-twc-carry-functor}`). -/
theorem map_cyclicGenTwo_eq_smul {k C₁ C₂ : Type u} [CommRing k]
    [CommGroup C₁] [Fintype C₁] [CommGroup C₂] [Fintype C₂]
    (g₁ : C₁) (hg₁ : ∀ x, x ∈ Subgroup.zpowers g₁)
    (g₂ : C₂) (hg₂ : ∀ x, x ∈ Subgroup.zpowers g₂)
    (φ : C₁ →* C₂) (s c : ℕ) (hφ : φ g₁ = g₂ ^ s)
    (hord : s * orderOf g₁ = c * orderOf g₂) :
    groupCohomology.map φ (resTrivialSelf k φ) 2 (cyclicGenTwo k g₂ hg₂) =
      (c : k) • cyclicGenTwo k g₁ hg₁ := by
  let A₁ := Rep.trivial k C₁ k
  let A₂ := Rep.trivial k C₂ k
  rw [cyclicGenTwo_eq_H2π, cyclicGenTwo_eq_H2π, map_H2π_trivial, ← map_smul, H2π_eq_iff]
  refine ⟨fun x ↦ -(((s * cyclicLog g₁ hg₁ x) / orderOf g₂ : ℕ) : k), funext fun ⟨x, y⟩ ↦ ?_⟩
  change (-(↑((s * cyclicLog g₁ hg₁ y) / orderOf g₂) : k)) -
      (-(↑((s * cyclicLog g₁ hg₁ (x * y)) / orderOf g₂) : k)) +
      (-(↑((s * cyclicLog g₁ hg₁ x) / orderOf g₂) : k)) =
    carryCocycle A₂ g₂ hg₂ ⟨1, by simp [A₂, Rep.applyAsHom, sub_hom]⟩ (φ x, φ y) -
      (c : k) * carryCocycle A₁ g₁ hg₁ ⟨1, by simp [A₁, Rep.applyAsHom, sub_hom]⟩ (x, y)
  rw [carryCocycle_apply, carryCocycle_apply]
  set N₁ := orderOf g₁; set N₂ := orderOf g₂
  have hN₂_pos : 0 < N₂ := orderOf_pos g₂
  set a := cyclicLog g₁ hg₁ x; set b := cyclicLog g₁ hg₁ y
  have ha : a < N₁ := cyclicLog_lt g₁ hg₁ x; have hb : b < N₁ := cyclicLog_lt g₁ hg₁ y
  have hφ_log : ∀ u : C₁, cyclicLog g₂ hg₂ (φ u) = (s * cyclicLog g₁ hg₁ u) % N₂ := fun u ↦ by
    have hu : φ u = g₂ ^ (s * cyclicLog g₁ hg₁ u) := by
      calc φ u = φ (g₁ ^ cyclicLog g₁ hg₁ u) := by rw [pow_cyclicLog]
        _ = (φ g₁) ^ cyclicLog g₁ hg₁ u := map_pow φ _ _
        _ = (g₂ ^ s) ^ cyclicLog g₁ hg₁ u := by rw [hφ]
        _ = g₂ ^ (s * cyclicLog g₁ hg₁ u) := (pow_mul g₂ s _).symm
    rw [hu, cyclicLog_pow]
  rw [hφ_log x, hφ_log y, cyclicLog_mul]
  set qa := (s * a) / N₂; set qb := (s * b) / N₂; set ra := (s * a) % N₂; set rb := (s * b) % N₂
  set qab := (s * ((a + b) % N₁)) / N₂
  set ε₁ : ℕ := if N₁ ≤ a + b then 1 else 0; set ε₂ : ℕ := if N₂ ≤ ra + rb then 1 else 0
  have hdiv_a : s * a = N₂ * qa + ra := (Nat.div_add_mod (s * a) N₂).symm
  have hdiv_b : s * b = N₂ * qb + rb := (Nat.div_add_mod (s * b) N₂).symm
  have hdiv_ab : s * ((a + b) % N₁) = N₂ * qab + (s * ((a + b) % N₁)) % N₂ :=
    (Nat.div_add_mod _ N₂).symm
  have hmod_ab : a + b = (a + b) % N₁ + ε₁ * N₁ := by
    dsimp only [ε₁]; split_ifs with h
    · rw [Nat.mod_eq_sub_mod h, Nat.mod_eq_of_lt (by omega)]; omega
    · rw [Nat.mod_eq_of_lt (by omega)]; omega
  have hrmod : (s * ((a + b) % N₁)) % N₂ = (ra + rb) % N₂ := by
    have hmul : s * (a + b) = s * ((a + b) % N₁) + (ε₁ * c) * N₂ := by
      calc s * (a + b) = s * ((a + b) % N₁ + ε₁ * N₁) := congrArg (s * ·) hmod_ab
        _ = s * ((a + b) % N₁) + ε₁ * (s * N₁) := by ring
        _ = s * ((a + b) % N₁) + (ε₁ * c) * N₂ := by rw [hord]; ring
    have h1 : (s * (a + b)) % N₂ = (s * ((a + b) % N₁)) % N₂ := by
      rw [hmul, Nat.add_mul_mod_self_right]
    exact h1.symm.trans (by rw [mul_add, Nat.add_mod])
  have hra_lt : ra < N₂ := Nat.mod_lt _ hN₂_pos; have hrb_lt : rb < N₂ := Nat.mod_lt _ hN₂_pos
  have hmod_r : ra + rb = (ra + rb) % N₂ + ε₂ * N₂ := by
    dsimp only [ε₂]; split_ifs with h
    · rw [Nat.mod_eq_sub_mod h, Nat.mod_eq_of_lt (by omega)]; omega
    · rw [Nat.mod_eq_of_lt (by omega)]; omega
  have hnat_mul : N₂ * (qa + qb + ε₂) = N₂ * (qab + ε₁ * c) := by
    have hL : s * (a + b) = N₂ * (qa + qb + ε₂) + (ra + rb) % N₂ := by
      calc s * (a + b) = s * a + s * b := mul_add s a b
        _ = (N₂ * qa + ra) + (N₂ * qb + rb) := by rw [hdiv_a, hdiv_b]
        _ = N₂ * (qa + qb) + (ra + rb) := by ring
        _ = N₂ * (qa + qb) + ((ra + rb) % N₂ + ε₂ * N₂) := congrArg (N₂ * (qa + qb) + ·) hmod_r
        _ = N₂ * (qa + qb + ε₂) + (ra + rb) % N₂ := by ring
    have hR : s * (a + b) = N₂ * (qab + ε₁ * c) + (ra + rb) % N₂ := by
      calc s * (a + b) = s * ((a + b) % N₁ + ε₁ * N₁) := congrArg (s * ·) hmod_ab
        _ = s * ((a + b) % N₁) + ε₁ * (s * N₁) := by ring
        _ = (N₂ * qab + (s * ((a + b) % N₁)) % N₂) + ε₁ * (c * N₂) :=
            congrArg₂ (· + ·) hdiv_ab (congrArg (ε₁ * ·) hord)
        _ = N₂ * (qab + ε₁ * c) + (ra + rb) % N₂ := by rw [hrmod]; ring
    omega
  have hnat : qa + qb + ε₂ = qab + ε₁ * c := Nat.eq_of_mul_eq_mul_left hN₂_pos hnat_mul
  have hcast : ((qa + qb + ε₂ : ℕ) : k) = ((qab + ε₁ * c : ℕ) : k) := congrArg Nat.cast hnat
  push_cast at hcast
  have hε₁ : (if N₁ ≤ a + b then (1 : k) else 0) = (ε₁ : k) := by
    dsimp only [ε₁]; split_ifs <;> simp
  have hε₂ : (if N₂ ≤ ra + rb then (1 : k) else 0) = (ε₂ : k) := by
    dsimp only [ε₂]; split_ifs <;> simp
  rw [hε₁, hε₂]; linear_combination -hcast

/-- Functoriality of `cyclicGenOne` under `φ : C₁ →* C₂` with `φ g₁ = g₂ ^ s`
(`\label{thm:sct-twc-carry-functor}`). -/
theorem map_cyclicGenOne_eq_smul {k C₁ C₂ : Type u} [CommRing k]
    [CommGroup C₁] [Fintype C₁] [CommGroup C₂] [Fintype C₂]
    (g₁ : C₁) (hg₁ : ∀ x, x ∈ Subgroup.zpowers g₁) (hcard₁ : (Nat.card C₁ : k) = 0)
    (g₂ : C₂) (hg₂ : ∀ x, x ∈ Subgroup.zpowers g₂) (hcard₂ : (Nat.card C₂ : k) = 0)
    (φ : C₁ →* C₂) (s : ℕ) (hφ : φ g₁ = g₂ ^ s) :
    groupCohomology.map φ (resTrivialSelf k φ) 1 (cyclicGenOne k g₂ hg₂ hcard₂) =
      (s : k) • cyclicGenOne k g₁ hg₁ hcard₁ := by
  let A₁ := Rep.trivial k C₁ k
  let A₂ := Rep.trivial k C₂ k
  rw [cyclicGenOne_eq_H1π, cyclicGenOne_eq_H1π, map_H1π_trivial, ← map_smul]
  congr 1
  apply cocycles₁_ext; intro x
  change (partialNormCocycle A₂ g₂ hg₂ ⟨1, _⟩ : C₂ → k) (φ x) =
    (s : k) * (partialNormCocycle A₁ g₁ hg₁ ⟨1, _⟩ : C₁ → k) x
  rw [partialNormCocycle_apply, partialNormCocycle_apply]
  simp only [A₁, A₂, Representation.trivial_apply, Finset.sum_const, Finset.card_range, nsmul_one]
  have hφx : φ x = g₂ ^ (s * cyclicLog g₁ hg₁ x) := by
    calc φ x = φ (g₁ ^ cyclicLog g₁ hg₁ x) := by rw [pow_cyclicLog]
      _ = (φ g₁) ^ cyclicLog g₁ hg₁ x := map_pow φ _ _
      _ = (g₂ ^ s) ^ cyclicLog g₁ hg₁ x := by rw [hφ]
      _ = g₂ ^ (s * cyclicLog g₁ hg₁ x) := (pow_mul g₂ s _).symm
  rw [hφx, cyclicLog_pow]
  have hdiv : orderOf g₂ * ((s * cyclicLog g₁ hg₁ x) / orderOf g₂) +
      (s * cyclicLog g₁ hg₁ x) % orderOf g₂ = s * cyclicLog g₁ hg₁ x := Nat.div_add_mod _ _
  have hcast : ((orderOf g₂ * ((s * cyclicLog g₁ hg₁ x) / orderOf g₂) +
      (s * cyclicLog g₁ hg₁ x) % orderOf g₂ : ℕ) : k) =
      ((s * cyclicLog g₁ hg₁ x : ℕ) : k) := congrArg Nat.cast hdiv
  push_cast at hcast
  have hord₂ : (orderOf g₂ : k) = 0 := by rwa [orderOf_eq_card_of_forall_mem_zpowers hg₂]
  rw [hord₂, zero_mul, zero_add] at hcast; exact hcast

/-- **`H^1`-Killing Lemma**: if `φ : C₁ →* C₂` is an injective homomorphism between finite cyclic
groups such that `n ∣ |C₁|` and `n * |C₁| ∣ |C₂|`, then `φ^* : H^1(C₂, ZMod n) → H^1(C₁, ZMod n)`
is the zero map (`\label{lem:sct-twc-h1-kill}`). -/
theorem map_groupCohomology_one_eq_zero_of_dvd_index {n : ℕ} {C₁ C₂ : Type}
    [CommGroup C₁] [Finite C₁] [IsCyclic C₁] [CommGroup C₂] [Finite C₂] [IsCyclic C₂]
    (φ : C₁ →* C₂) (_hφ_inj : Function.Injective φ)
    (hdvd₁ : n ∣ Nat.card C₁) (hdvd_idx : n * Nat.card C₁ ∣ Nat.card C₂)
    (α : groupCohomology (Rep.trivial (ZMod n) C₂ (ZMod n)) 1) :
    groupCohomology.map φ (resTrivialSelf (ZMod n) φ) 1 α = 0 := by
  have : Fintype C₁ := Fintype.ofFinite C₁
  have : Fintype C₂ := Fintype.ofFinite C₂
  obtain ⟨g₁, hg₁⟩ := IsCyclic.exists_generator (α := C₁)
  obtain ⟨g₂, hg₂⟩ := IsCyclic.exists_generator (α := C₂)
  have hcard₁ : (Nat.card C₁ : ZMod n) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hdvd₁
  have hcard₂ : (Nat.card C₂ : ZMod n) = 0 :=
    (ZMod.natCast_eq_zero_iff _ _).mpr (dvd_trans (dvd_mul_right n _) hdvd_idx)
  have hord₁ : orderOf g₁ = Nat.card C₁ := orderOf_eq_card_of_forall_mem_zpowers hg₁
  have hord₂ : orderOf g₂ = Nat.card C₂ := orderOf_eq_card_of_forall_mem_zpowers hg₂
  set s := cyclicLog g₂ hg₂ (φ g₁)
  have hφg : φ g₁ = g₂ ^ s := (pow_cyclicLog g₂ hg₂ (φ g₁)).symm
  have hpow1 : g₂ ^ (s * Nat.card C₁) = 1 := by
    rw [pow_mul, ← hφg, ← map_pow, ← hord₁, pow_orderOf_eq_one, map_one]
  have hdvd_s : Nat.card C₂ ∣ s * Nat.card C₁ := by
    rw [← hord₂]; exact orderOf_dvd_of_pow_eq_one hpow1
  have hs0 : (s : ZMod n) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr <|
    (Nat.mul_dvd_mul_iff_right Nat.card_pos).mp (dvd_trans hdvd_idx hdvd_s)
  let eq₂ := cyclicCohomologyOddEquiv (ZMod n) g₂ hg₂ hcard₂ 0
  have hα : α = eq₂ α • cyclicGenOne (ZMod n) g₂ hg₂ hcard₂ := by
    apply eq₂.injective
    have h1 : eq₂ (cyclicGenOne (ZMod n) g₂ hg₂ hcard₂) = 1 :=
      cyclicCohomologyOddEquiv_gen (ZMod n) g₂ hg₂ hcard₂ 0
    rw [map_smul, h1, smul_eq_mul, mul_one]
  rw [hα, map_smul, map_cyclicGenOne_eq_smul g₁ hg₁ hcard₁ g₂ hg₂ hcard₂ φ s hφg, hs0, zero_smul,
    smul_zero]

private theorem mem_zpowers_self_gen {C : Type*} [Group C] (ζ : C) :
    ∀ x : Subgroup.zpowers ζ, x ∈ Subgroup.zpowers (⟨ζ, Subgroup.mem_zpowers ζ⟩ :
      Subgroup.zpowers ζ) := fun ⟨_, hx⟩ ↦ by
  obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hx
  exact Subgroup.mem_zpowers_iff.mpr ⟨k, Subtype.ext (by simp)⟩

/-- Restriction `H^2(C, ZMod n) ≃ₗ[ZMod n] H^2(⟨ζ⟩, ZMod n)` is an isomorphism for any finite
cyclic group `C` and element `ζ : C` of order `n` (`\label{thm:sct-twc-canon-gen}`). -/
@[expose] def cyclicResZPowersEquiv {n : ℕ} {C : Type} [CommGroup C] [Fintype C]
    [IsCyclic C] (ζ : C) (hζ : orderOf ζ = n) :
    groupCohomology (Rep.trivial (ZMod n) C (ZMod n)) 2 ≃ₗ[ZMod n]
      groupCohomology (Rep.trivial (ZMod n) (Subgroup.zpowers ζ) (ZMod n)) 2 :=
  LinearEquiv.ofBijective
    (groupCohomology.map (Subgroup.zpowers ζ).subtype
      (resTrivialSelf (ZMod n) (Subgroup.zpowers ζ).subtype) 2).hom <| by
  let Z := Subgroup.zpowers ζ
  let f : groupCohomology (Rep.trivial (ZMod n) C (ZMod n)) 2 →ₗ[ZMod n]
      groupCohomology (Rep.trivial (ZMod n) Z (ZMod n)) 2 :=
    (groupCohomology.map Z.subtype (resTrivialSelf (ZMod n) Z.subtype) 2).hom
  change Function.Bijective f
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := C)
  let ζ' : Z := ⟨ζ, Subgroup.mem_zpowers ζ⟩
  have hζ' := mem_zpowers_self_gen ζ
  have hord_ζ' : orderOf ζ' = n := by rw [← Subgroup.orderOf_coe, hζ]
  have hcardZ : Nat.card Z = n := by rw [← orderOf_eq_card_of_forall_mem_zpowers hζ', hord_ζ']
  have hdvd_C : n ∣ Nat.card C := by
    rw [← hcardZ]; exact Subgroup.card_subgroup_dvd_card Z
  have hcardC0 : (Nat.card C : ZMod n) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hdvd_C
  have hcardZ0 : (Nat.card Z : ZMod n) = 0 := by rw [hcardZ, ZMod.natCast_self]
  set s := cyclicLog g hg ζ
  have hζ_pow : ζ = g ^ s := (pow_cyclicLog g hg ζ).symm
  have hord_g : orderOf g = Nat.card C := orderOf_eq_card_of_forall_mem_zpowers hg
  have hord_pow : n = orderOf g / Nat.gcd (orderOf g) s := by
    rw [← hζ, hζ_pow, orderOf_pow g]
  set d := Nat.gcd (orderOf g) s
  have hd_pos : 0 < d := Nat.gcd_pos_of_pos_left s (orderOf_pos g)
  have hgd : orderOf g = d * n := by
    rw [hord_pow]; exact (Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)).symm
  set c := s / d
  have hsc : s = d * c := (Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)).symm
  have hcop : Nat.Coprime c n := by
    have h1 : d * Nat.gcd n c = d := by rw [← Nat.gcd_mul_left, ← hgd, ← hsc]
    exact (Nat.coprime_iff_gcd_eq_one.mpr
      (Nat.eq_of_mul_eq_mul_left hd_pos (by simpa using h1))).symm
  have hmap_gen : f (cyclicGenTwo (ZMod n) g hg) = (c : ZMod n) • cyclicGenTwo (ZMod n) ζ' hζ' :=
    map_cyclicGenTwo_eq_smul ζ' hζ' g hg Z.subtype s c hζ_pow (by rw [hord_ζ', hsc, hgd]; ring)
  let eC := cyclicCohomologyEvenEquiv (ZMod n) g hg hcardC0 1
  let eZ := cyclicCohomologyEvenEquiv (ZMod n) ζ' hζ' hcardZ0 1
  have hfeq : ∀ α, eZ (f α) = (c : ZMod n) * eC α := fun α ↦ by
    have h1 : eC (cyclicGenTwo (ZMod n) g hg) = 1 :=
      cyclicCohomologyEvenEquiv_gen (ZMod n) g hg hcardC0 1
    have h2 : eZ (cyclicGenTwo (ZMod n) ζ' hζ') = 1 :=
      cyclicCohomologyEvenEquiv_gen (ZMod n) ζ' hζ' hcardZ0 1
    have hα : α = eC α • cyclicGenTwo (ZMod n) g hg := eC.injective <|
      (mul_one (eC α)).symm.trans <| (congrArg (eC α * ·) h1.symm).trans <|
        (smul_eq_mul (eC α) _).symm.trans (map_smul eC (eC α) _).symm
    rw [hα, map_smul, hmap_gen, smul_comm, map_smul, map_smul, h2]
    simp [smul_eq_mul, h1]
  obtain ⟨u, hu⟩ := (ZMod.isUnit_iff_coprime c n).mpr hcop
  refine ⟨fun α β hαβ ↦ eC.injective ?_, fun β ↦
    ⟨eC.symm (((u⁻¹ : (ZMod n)ˣ) : ZMod n) * eZ β), eZ.injective ?_⟩⟩
  · have h1 := congrArg eZ hαβ; rw [hfeq, hfeq, ← hu] at h1
    simpa only [← mul_assoc, Units.inv_mul, one_mul] using
      congrArg (((u⁻¹ : (ZMod n)ˣ) : ZMod n) * ·) h1
  · rw [hfeq, LinearEquiv.apply_symm_apply, ← hu, ← mul_assoc, Units.mul_inv, one_mul]

/-- **Canonical Degree-`2` Generator `t_ζ ∈ H^2(C, ZMod n)`** attached to a primitive `n`-th root
`ζ : C`, independent of any choice of generator of `C` (`\label{def:sct-twc-canon-gen}`). -/
def canonicalGenTwo {n : ℕ} {C : Type} [CommGroup C] [Fintype C] [IsCyclic C]
    (ζ : C) (hζ : orderOf ζ = n) :
    groupCohomology (Rep.trivial (ZMod n) C (ZMod n)) 2 :=
  (cyclicResZPowersEquiv ζ hζ).symm
    (cyclicGenTwo (ZMod n) ⟨ζ, Subgroup.mem_zpowers ζ⟩ fun ⟨_, hx⟩ ↦ by
      obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hx
      exact Subgroup.mem_zpowers_iff.mpr ⟨k, Subtype.ext (by simp)⟩)

/-- Characterization of `canonicalGenTwo ζ hζ` by its restriction to `Subgroup.zpowers ζ`
(`\label{thm:sct-twc-canon-gen}`). -/
theorem res_zpowers_canonicalGenTwo {n : ℕ} {C : Type} [CommGroup C] [Fintype C]
    [IsCyclic C] (ζ : C) (hζ : orderOf ζ = n) :
    groupCohomology.map (Subgroup.zpowers ζ).subtype
        (resTrivialSelf (ZMod n) (Subgroup.zpowers ζ).subtype) 2 (canonicalGenTwo ζ hζ) =
      cyclicGenTwo (ZMod n) (⟨ζ, Subgroup.mem_zpowers ζ⟩ : Subgroup.zpowers ζ)
        (fun ⟨_, hx⟩ ↦ by
          obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hx
          exact Subgroup.mem_zpowers_iff.mpr ⟨k, Subtype.ext (by simp)⟩) :=
  (cyclicResZPowersEquiv ζ hζ).apply_symm_apply _

/-- `canonicalGenTwo ζ hζ` is a unit multiple of `cyclicGenTwo (ZMod n) g hg` for any generator
`g` of `C` (`\label{thm:sct-twc-canon-gen}`). -/
theorem canonicalGenTwo_eq_unit_smul_cyclicGenTwo {n : ℕ} {C : Type} [CommGroup C]
    [Fintype C] [IsCyclic C] (ζ : C) (hζ : orderOf ζ = n)
    (g : C) (hg : ∀ x, x ∈ Subgroup.zpowers g) :
    ∃ u : (ZMod n)ˣ, canonicalGenTwo ζ hζ = (u : ZMod n) • cyclicGenTwo (ZMod n) g hg := by
  have : NeZero n := ⟨hζ ▸ (orderOf_pos ζ).ne'⟩
  let Z := Subgroup.zpowers ζ
  let ζ' : Z := ⟨ζ, Subgroup.mem_zpowers ζ⟩
  have hζ' := mem_zpowers_self_gen ζ
  have hord_ζ' : orderOf ζ' = n := by rw [← Subgroup.orderOf_coe, hζ]
  set s := cyclicLog g hg ζ
  have hζ_pow : ζ = g ^ s := (pow_cyclicLog g hg ζ).symm
  set d := Nat.gcd (orderOf g) s
  have hd_pos : 0 < d := Nat.gcd_pos_of_pos_left s (orderOf_pos g)
  have hgd : orderOf g = d * n := by
    have : n = orderOf g / d := by rw [← hζ, hζ_pow, orderOf_pow g]
    rw [this]; exact (Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)).symm
  set c := s / d
  have hsc : s = d * c := (Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)).symm
  have hcop : Nat.Coprime c n := by
    have h1 : d * Nat.gcd n c = d := by rw [← Nat.gcd_mul_left, ← hgd, ← hsc]
    exact (Nat.coprime_iff_gcd_eq_one.mpr
      (Nat.eq_of_mul_eq_mul_left hd_pos (by simpa using h1))).symm
  obtain ⟨u, hu⟩ := (ZMod.isUnit_iff_coprime c n).mpr hcop
  refine ⟨u⁻¹, (cyclicResZPowersEquiv ζ hζ).injective ?_⟩
  change groupCohomology.map Z.subtype (resTrivialSelf (ZMod n) Z.subtype) 2
      (canonicalGenTwo ζ hζ) =
    groupCohomology.map Z.subtype (resTrivialSelf (ZMod n) Z.subtype) 2
      (((u⁻¹ : (ZMod n)ˣ) : ZMod n) • cyclicGenTwo (ZMod n) g hg)
  rw [res_zpowers_canonicalGenTwo, map_smul,
    map_cyclicGenTwo_eq_smul ζ' hζ' g hg Z.subtype s c hζ_pow (by rw [hord_ζ', hsc, hgd]; ring),
    smul_smul, ← hu, Units.inv_mul, one_smul]

private theorem map_comp_id_trivial {k G₁ G₂ G₃ : Type u} [CommRing k]
    [Group G₁] [Group G₂] [Group G₃] (φ₁ : G₁ →* G₂) (φ₂ : G₂ →* G₃) (n : ℕ)
    (x : groupCohomology (Rep.trivial k G₃ k) n) :
    groupCohomology.map φ₁ (𝟙 (Rep.trivial k G₁ k)) n
        (groupCohomology.map φ₂ (𝟙 (Rep.trivial k G₂ k)) n x) =
      groupCohomology.map (φ₂.comp φ₁) (𝟙 (Rep.trivial k G₁ k)) n x := by
  have h : DirectSum.of (fun m ↦ (groupCohomology (Rep.trivial k G₁ k) m : Type u)) n
        (groupCohomology.map φ₁ (𝟙 (Rep.trivial k G₁ k)) n
          (groupCohomology.map φ₂ (𝟙 (Rep.trivial k G₂ k)) n x)) =
      DirectSum.of (fun m ↦ (groupCohomology (Rep.trivial k G₁ k) m : Type u)) n
        (groupCohomology.map (φ₂.comp φ₁) (𝟙 (Rep.trivial k G₁ k)) n x) := by
    rw [← cohomologyRingMap_of, ← cohomologyRingMap_of, ← cohomologyRingMap_of,
      ← AlgHom.comp_apply, ← cohomologyRingMap_comp]
  simpa only [DirectSum.of_eq_same] using congrArg (fun a : CohomologyRing k G₁ ↦ a n) h

private theorem map_resTrivialSelf_eq_id {k G₁ G₂ : Type u} [CommRing k] [Group G₁] [Group G₂]
    (φ : G₁ →* G₂) (n : ℕ) (x : groupCohomology (Rep.trivial k G₂ k) n) :
    groupCohomology.map φ (resTrivialSelf k φ) n x =
      groupCohomology.map φ (𝟙 (Rep.trivial k G₁ k)) n x :=
  ConcreteCategory.congr_hom (groupCohomology.map_congr rfl (LinearMap.ext fun _ ↦ rfl) n) x

private theorem map_comp_resTrivialSelf {k G₁ G₂ G₃ : Type u} [CommRing k]
    [Group G₁] [Group G₂] [Group G₃] (φ₁ : G₁ →* G₂) (φ₂ : G₂ →* G₃) (n : ℕ)
    (x : groupCohomology (Rep.trivial k G₃ k) n) :
    groupCohomology.map φ₁ (resTrivialSelf k φ₁) n
        (groupCohomology.map φ₂ (resTrivialSelf k φ₂) n x) =
      groupCohomology.map (φ₂.comp φ₁) (resTrivialSelf k (φ₂.comp φ₁)) n x := by
  rw [map_resTrivialSelf_eq_id, map_resTrivialSelf_eq_id, map_resTrivialSelf_eq_id,
    map_comp_id_trivial]

/-- **Naturality of `canonicalGenTwo`**: any homomorphism `φ : C₁ →* C₂` carrying `ζ₁ ↦ ζ₂`
pulls back `canonicalGenTwo ζ₂` to `canonicalGenTwo ζ₁` (`\label{thm:sct-twc-canon-gen}`). -/
theorem map_canonicalGenTwo {n : ℕ} {C₁ C₂ : Type}
    [CommGroup C₁] [Fintype C₁] [IsCyclic C₁] [CommGroup C₂] [Fintype C₂] [IsCyclic C₂]
    (ζ₁ : C₁) (hζ₁ : orderOf ζ₁ = n) (ζ₂ : C₂) (hζ₂ : orderOf ζ₂ = n)
    (φ : C₁ →* C₂) (hφ : φ ζ₁ = ζ₂) :
    groupCohomology.map φ (resTrivialSelf (ZMod n) φ) 2 (canonicalGenTwo ζ₂ hζ₂) =
      canonicalGenTwo ζ₁ hζ₁ := by
  let Z₁ := Subgroup.zpowers ζ₁; let Z₂ := Subgroup.zpowers ζ₂
  let ζ₁' : Z₁ := ⟨ζ₁, Subgroup.mem_zpowers ζ₁⟩; let ζ₂' : Z₂ := ⟨ζ₂, Subgroup.mem_zpowers ζ₂⟩
  let φZ : Z₁ →* Z₂ :=
    { toFun := fun ⟨x, hx⟩ ↦ ⟨φ x, by
        obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hx
        exact Subgroup.mem_zpowers_iff.mpr ⟨k, by rw [map_zpow, hφ]⟩⟩
      map_one' := Subtype.ext (map_one φ)
      map_mul' := fun _ _ ↦ Subtype.ext (map_mul φ _ _) }
  apply (cyclicResZPowersEquiv ζ₁ hζ₁).injective
  change groupCohomology.map Z₁.subtype (resTrivialSelf (ZMod n) Z₁.subtype) 2
      (groupCohomology.map φ (resTrivialSelf (ZMod n) φ) 2 (canonicalGenTwo ζ₂ hζ₂)) =
    groupCohomology.map Z₁.subtype (resTrivialSelf (ZMod n) Z₁.subtype) 2 (canonicalGenTwo ζ₁ hζ₁)
  rw [res_zpowers_canonicalGenTwo, map_comp_resTrivialSelf]
  have hsq : φ.comp Z₁.subtype = Z₂.subtype.comp φZ := MonoidHom.ext fun _ ↦ rfl
  have hpt : groupCohomology.map (φ.comp Z₁.subtype) (resTrivialSelf (ZMod n) _) 2
        (canonicalGenTwo ζ₂ hζ₂) =
      groupCohomology.map φZ (resTrivialSelf (ZMod n) φZ) 2
        (cyclicGenTwo (ZMod n) ζ₂' (mem_zpowers_self_gen ζ₂)) := by
    rw [← res_zpowers_canonicalGenTwo ζ₂ hζ₂, map_comp_resTrivialSelf]
    exact ConcreteCategory.congr_hom (groupCohomology.map_congr hsq (LinearMap.ext fun _ ↦ rfl) 2) _
  rw [hpt, map_cyclicGenTwo_eq_smul ζ₁' (mem_zpowers_self_gen ζ₁) ζ₂' (mem_zpowers_self_gen ζ₂)
    φZ 1 1 (Subtype.ext (by simpa [φZ, ζ₁', ζ₂'] using hφ))
    (by simp [← Subgroup.orderOf_coe, hζ₁, hζ₂, ζ₁', ζ₂']), Nat.cast_one, one_smul]

/-- **Galois / Automorphism Equivariance of `canonicalGenTwo`**: any endomorphism `σ : C →* C`
with `σ ζ = ζ ^ c` scales `canonicalGenTwo ζ` by `(c : ZMod n)`
(`\label{thm:sct-twc-canon-gen}`). -/
theorem map_canonicalGenTwo_pow {n : ℕ} {C : Type} [CommGroup C] [Fintype C]
    [IsCyclic C] (ζ : C) (hζ : orderOf ζ = n) (σ : C →* C) (c : ℕ) (hσ : σ ζ = ζ ^ c) :
    groupCohomology.map σ (resTrivialSelf (ZMod n) σ) 2 (canonicalGenTwo ζ hζ) =
      (c : ZMod n) • canonicalGenTwo ζ hζ := by
  let Z := Subgroup.zpowers ζ; let ζ' : Z := ⟨ζ, Subgroup.mem_zpowers ζ⟩
  let σZ : Z →* Z :=
    { toFun := fun ⟨x, hx⟩ ↦ ⟨σ x, by
        obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hx
        exact Subgroup.mem_zpowers_iff.mpr ⟨(c : ℤ) * k, by
          rw [map_zpow, hσ, ← zpow_natCast, ← zpow_mul]⟩⟩
      map_one' := Subtype.ext (map_one σ)
      map_mul' := fun _ _ ↦ Subtype.ext (map_mul σ _ _) }
  apply (cyclicResZPowersEquiv ζ hζ).injective
  change groupCohomology.map Z.subtype (resTrivialSelf (ZMod n) Z.subtype) 2
      (groupCohomology.map σ (resTrivialSelf (ZMod n) σ) 2 (canonicalGenTwo ζ hζ)) =
    groupCohomology.map Z.subtype (resTrivialSelf (ZMod n) Z.subtype) 2
      ((c : ZMod n) • canonicalGenTwo ζ hζ)
  rw [map_smul, res_zpowers_canonicalGenTwo, map_comp_resTrivialSelf]
  have hsq : σ.comp Z.subtype = Z.subtype.comp σZ := MonoidHom.ext fun _ ↦ rfl
  have hpt : groupCohomology.map (σ.comp Z.subtype) (resTrivialSelf (ZMod n) _) 2
        (canonicalGenTwo ζ hζ) =
      groupCohomology.map σZ (resTrivialSelf (ZMod n) σZ) 2
        (cyclicGenTwo (ZMod n) ζ' (mem_zpowers_self_gen ζ)) := by
    rw [← res_zpowers_canonicalGenTwo ζ hζ, map_comp_resTrivialSelf]
    exact ConcreteCategory.congr_hom (groupCohomology.map_congr hsq (LinearMap.ext fun _ ↦ rfl) 2) _
  rw [hpt, map_cyclicGenTwo_eq_smul ζ' (mem_zpowers_self_gen ζ) ζ' (mem_zpowers_self_gen ζ)
    σZ c c (Subtype.ext (by simpa [σZ, ζ'] using hσ)) rfl]

/-- **Modulus Coherence of `canonicalGenTwo`** (`d ∣ n`, e.g. `r ^ m ∣ r ^ (m + 1)`): if `ζ₁ : C`
has order `n` and `ζ₀ = ζ₁ ^ (n / d)` has order `d`, then coefficient reduction `ZMod n →+* ZMod d`
sends `canonicalGenTwo ζ₁` to `canonicalGenTwo ζ₀` (`\label{thm:sct-twc-canon-gen}`). -/
theorem cohomologyCoeffMap_canonicalGenTwo {d n : ℕ} (hd : d ∣ n)
    {C : Type} [CommGroup C] [Fintype C] [IsCyclic C]
    (ζ₁ : C) (hζ₁ : orderOf ζ₁ = n) (ζ₀ : C) (hζ₀ : orderOf ζ₀ = d) (hpow : ζ₀ = ζ₁ ^ (n / d)) :
    cohomologyCoeffMap (ZMod.castHom hd (ZMod d)) C 2 (canonicalGenTwo ζ₁ hζ₁) =
      canonicalGenTwo ζ₀ hζ₀ := by
  let Z₀ := Subgroup.zpowers ζ₀; let Z₁ := Subgroup.zpowers ζ₁
  let ζ₀' : Z₀ := ⟨ζ₀, Subgroup.mem_zpowers ζ₀⟩; let ζ₁' : Z₁ := ⟨ζ₁, Subgroup.mem_zpowers ζ₁⟩
  have hle : Z₀ ≤ Z₁ := by
    intro x hx; obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hx
    exact Subgroup.mem_zpowers_iff.mpr ⟨(n / d : ℕ) * k, by rw [hpow, ← zpow_natCast, ← zpow_mul]⟩
  apply (cyclicResZPowersEquiv ζ₀ hζ₀).injective
  change groupCohomology.map Z₀.subtype (resTrivialSelf (ZMod d) Z₀.subtype) 2
      (cohomologyCoeffMap (ZMod.castHom hd (ZMod d)) C 2 (canonicalGenTwo ζ₁ hζ₁)) =
    groupCohomology.map Z₀.subtype (resTrivialSelf (ZMod d) Z₀.subtype) 2 (canonicalGenTwo ζ₀ hζ₀)
  rw [res_zpowers_canonicalGenTwo, map_resTrivialSelf_eq_id,
    ← cohomologyCoeffMap_map (ZMod.castHom hd (ZMod d)) C Z₀.subtype 2]
  have hpt : groupCohomology.map Z₀.subtype (𝟙 (Rep.trivial (ZMod n) Z₀ (ZMod n))) 2
        (canonicalGenTwo ζ₁ hζ₁) =
      groupCohomology.map (Subgroup.inclusion hle) (𝟙 (Rep.trivial (ZMod n) Z₀ (ZMod n))) 2
        (cyclicGenTwo (ZMod n) ζ₁' (mem_zpowers_self_gen ζ₁)) := by
    rw [← res_zpowers_canonicalGenTwo ζ₁ hζ₁, map_resTrivialSelf_eq_id, map_comp_id_trivial]
    rfl
  rw [hpt, cohomologyCoeffMap_map, cohomologyCoeffMap_cyclicGenTwo, ← map_resTrivialSelf_eq_id,
    map_cyclicGenTwo_eq_smul ζ₀' (mem_zpowers_self_gen ζ₀)
    ζ₁' (mem_zpowers_self_gen ζ₁) (Subgroup.inclusion hle) (n / d) 1
    (Subtype.ext (by simpa [ζ₀', ζ₁'] using hpow))
    (by simp [← Subgroup.orderOf_coe, hζ₀, hζ₁, ζ₀', ζ₁', Nat.div_mul_cancel hd]),
    Nat.cast_one, one_smul]

/-- Higher group cohomology of the trivial group `PUnit` vanishes over any commutative ring `k`
(`\label{lem:sct-twc-punit}`). -/
theorem subsingleton_groupCohomology_punit (k : Type u) [CommRing k] (n : ℕ) :
    Subsingleton (groupCohomology (Rep.trivial k PUnit.{u + 1} k) (n + 1)) := by
  let A := Rep.trivial k PUnit.{u + 1} k
  have hsum : ∀ m : ℕ, (1 : k) + ∑ j : Fin (m + 1), (-1 : k) ^ (j.val + 1) =
      if Even m then 0 else 1 := fun m ↦ by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Fin.sum_univ_castSucc, ← add_assoc]
      simp only [Fin.val_castSucc]
      rw [ih]
      rcases Nat.even_or_odd m with hm | hm
      · have h1 : ¬ Even (m + 1) := Nat.not_even_iff_odd.mpr hm.add_one
        simp only [hm, h1, ↓reduceIte, zero_add, Fin.val_last,
          show Even (m + 1 + 1) from hm.add even_two, Even.neg_one_pow]
      · have h0 : ¬ Even m := Nat.not_even_iff_odd.mpr hm
        have h1 : Even (m + 1) := hm.add_one
        simp only [h0, h1, ↓reduceIte, Fin.val_last,
          show Odd (m + 1 + 1) from hm.add_even even_two, Odd.neg_one_pow, add_neg_cancel]
  have hd_apply : ∀ (m : ℕ) (f : (Fin m → PUnit.{u + 1}) → k) (v : Fin (m + 1) → PUnit.{u + 1}),
      inhomogeneousCochains.d A m f v =
        (if Even m then (0 : k) else 1) * f (fun _ ↦ PUnit.unit) := fun m f v ↦ by
    rw [inhomogeneousCochains.d_hom_apply]
    have hfun : ∀ u : Fin m → PUnit.{u + 1}, u = fun _ ↦ PUnit.unit := fun u ↦ funext fun _ ↦ rfl
    simp only [A, Representation.trivial_apply, hfun, smul_eq_mul, ← Finset.sum_mul]
    conv_lhs => arg 1; rw [← one_mul (f (fun _ ↦ PUnit.unit))]
    rw [← add_mul, hsum m]
  refine ⟨fun x y ↦ ?_⟩
  have hzero : ∀ α : groupCohomology A (n + 1), α = 0 := fun α ↦ by
    obtain ⟨c, rfl⟩ := (inhomogeneousCochains A).moduleCat_homologyπ_surjective (n + 1) α
    rcases Nat.even_or_odd (n + 1) with hev | hodd
    · obtain ⟨m, hm⟩ := hev
      have hn : n = 2 * m - 1 := by omega
      have hodd_n : ¬ Even n := Nat.not_even_iff_odd.mpr ⟨m - 1, by omega⟩
      let b : (inhomogeneousCochains A).X n := fun _ ↦ iCocycles A (n + 1) c (fun _ ↦ PUnit.unit)
      have hdb : (inhomogeneousCochains A).d n (n + 1) b = iCocycles A (n + 1) c := by
        rw [inhomogeneousCochains.d_def]; funext v
        rw [hd_apply n b v, ite_eq_right hodd_n, one_mul]
      have hc_eq : c = toCocycles A n (n + 1) b := by
        apply (inhomogeneousCochains A).moduleCat_iCycles_injective (n + 1)
        rw [← hdb]
        exact ConcreteCategory.congr_hom
          (HomologicalComplex.toCycles_i (inhomogeneousCochains A) n (n + 1)).symm b
      rw [hc_eq]
      exact ConcreteCategory.congr_hom
        (HomologicalComplex.toCycles_comp_homologyπ (inhomogeneousCochains A) n (n + 1)) b
    · have hne : ¬ Even (n + 1) := Nat.not_even_iff_odd.mpr hodd
      have hc0 : c = 0 := by
        apply (inhomogeneousCochains A).moduleCat_iCycles_injective (n + 1)
        rw [map_zero]; funext v
        have hd0 := congrFun ((inhomogeneousCochains A).moduleCat_d_iCycles_apply (n + 1)
          (n + 2) c) (fun _ ↦ PUnit.unit)
        rw [inhomogeneousCochains.d_def, hd_apply (n + 1) _ _, ite_eq_right hne, one_mul] at hd0
        exact (congrArg (iCocycles A (n + 1) c) (funext fun _ ↦ rfl)).trans hd0
      rw [hc0, map_zero]
  rw [hzero x, hzero y]

end CyclicFunctoriality

/-! ### 2. Iterated Künneth on `(Fin N → C) × H`, Polynomial Subalgebra, and Weyl Invariants -/

section IteratedKunneth

/-- Coordinatewise product homomorphism `(ι → G) →* (ι → H)` (`\label{def:sct-twc-kunneth}`). -/
@[expose] def piMapMonoidHom {ι : Type*} {G H : Type*} [Monoid G] [Monoid H]
    (f : ι → G →* H) : (ι → G) →* (ι → H) :=
  MonoidHom.pi fun i ↦ (f i).comp (Pi.evalMonoidHom (fun _ ↦ G) i)

/-- Degree tuples `e : Fin N → ℕ` summing to `d`, indexing the Künneth basis of
`H^d((Fin N → C) × H, k)` (`\label{def:sct-twc-kunneth}`). -/
abbrev DegTuple (N d : ℕ) : Type := {e : Fin N → ℕ // ∑ i, e i = d}

/-- Fintype instance on `DegTuple N d` (`\label{def:sct-twc-kunneth}`). -/
instance instFintypeDegTuple (N d : ℕ) : Fintype (DegTuple N d) :=
  @Fintype.ofFinite _ (Finite.of_injective (fun e : DegTuple N d ↦ fun i : Fin N ↦ (⟨e.1 i, by
    have h0 : e.1 i ≤ ∑ j, e.1 j :=
      Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
    rw [e.2] at h0; omega⟩ : Fin (d + 1))) fun _ _ h ↦
    Subtype.ext (funext fun i ↦ congrArg Fin.val (congrFun h i)))

private def degTupleSuccEquiv (N d : ℕ) :
    (Σ p : Fin (d + 1), DegTuple N (d - p.val)) ≃ DegTuple (N + 1) d where
  toFun := fun ⟨p, e⟩ ↦ ⟨Fin.cons p.val e.1, by
    rw [Fin.sum_univ_succ, Fin.cons_zero]
    simp only [Fin.cons_succ, e.2]; omega⟩
  invFun := fun e ↦
    ⟨⟨e.1 0, by
      have h0 : e.1 0 ≤ ∑ i, e.1 i :=
        Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ 0)
      rw [e.2] at h0; omega⟩,
     ⟨fun i ↦ e.1 i.succ, by
      have h := e.2; rw [Fin.sum_univ_succ] at h; dsimp only; omega⟩⟩
  left_inv := fun ⟨p, e⟩ ↦ Sigma.ext (Fin.ext rfl) (heq_of_eq (Subtype.ext (funext fun _ ↦ rfl)))
  right_inv := fun e ↦ Subtype.ext (funext fun i ↦ Fin.cases rfl (fun _ ↦ rfl) i)

private def torusProdSplitEquiv (C H : Type u) [Group C] [Group H] (N : ℕ) :
    ((Fin (N + 1) → C) × H) ≃* (C × ((Fin N → C) × H)) where
  toFun := fun ⟨u, h⟩ ↦ (u 0, (fun i ↦ u i.succ, h))
  invFun := fun ⟨c, u, h⟩ ↦ (Fin.cons c u, h)
  left_inv := fun ⟨_, _⟩ ↦ Prod.ext (funext fun i ↦ Fin.cases rfl (fun _ ↦ rfl) i) rfl
  right_inv _ := rfl; map_mul' _ _ := rfl

private def torusProdZeroEquiv (C H : Type u) [Group C] [Group H] :
    ((Fin 0 → C) × H) ≃* H where
  toFun := Prod.snd; invFun := fun h ↦ (Fin.elim0, h)
  left_inv := fun ⟨_, _⟩ ↦ Prod.ext (funext fun i ↦ Fin.elim0 i) rfl
  right_inv _ := rfl; map_mul' _ _ := rfl

/-- Coordinate projection `((Fin N → C) × H) →* C` (`\label{def:sct-twc-kunneth}`). -/
@[expose] def torusProdCoord (C H : Type u) [Group C] [Group H] {N : ℕ} (i : Fin N) :
    ((Fin N → C) × H) →* C :=
  (Pi.evalMonoidHom (fun _ ↦ C) i).comp (MonoidHom.fst (Fin N → C) H)

/-- Ordered cup-product monomial `∏_{i=0}^{N-1} pr_i^*(γ_{e_i})` in `CohomologyRing` of
`(Fin N → C) × H` (`\label{def:sct-twc-kunneth}`). -/
def torusProdOrderedClass (k : Type u) {C H : Type u} [CommRing k] [CommGroup C] [Fintype C]
    [Group H] (g : C) (hg : ∀ x, x ∈ Subgroup.zpowers g) (hcard : (Nat.card C : k) = 0)
    (N : ℕ) (e : Fin N → ℕ) : CohomologyRing k ((Fin N → C) × H) :=
  ((List.finRange N).map fun i ↦
    cohomologyRingMap (k := k) (torusProdCoord C H i)
      (DirectSum.of (fun m ↦ (groupCohomology (Rep.trivial k C k) m : Type u)) (e i)
        (cyclicGen k g hg hcard (e i)))).prod

/-- **Iterated Künneth Isomorphism** for `(Fin N → C) × H` when `(Nat.card C : k) = 0` and
`H^{n+1}(H, k) = 0` for all `n` (`\label{thm:sct-twc-kunneth}`). -/
def torusProdKunnethEquiv (k : Type u) {C H : Type u} [CommRing k] [CommGroup C] [Fintype C]
    [Group H] (g : C) (hg : ∀ x, x ∈ Subgroup.zpowers g) (hcard : (Nat.card C : k) = 0)
    (hH : ∀ n : ℕ, Subsingleton (groupCohomology (Rep.trivial k H k) (n + 1))) :
    ∀ (N d : ℕ), (DegTuple N d → k) ≃ₗ[k]
      groupCohomology (Rep.trivial k ((Fin N → C) × H) k) d
  | 0, 0 =>
    let e0 : (DegTuple 0 0 → k) ≃ₗ[k] k :=
      { toFun := fun f ↦ f ⟨Fin.elim0, rfl⟩, invFun := fun r _ ↦ r,
        left_inv := fun f ↦ funext fun ⟨_, _⟩ ↦
          congrArg f (Subtype.ext (funext fun i ↦ Fin.elim0 i)),
        right_inv := fun _ ↦ rfl, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    e0.trans (H0IsoOfIsTrivial (Rep.trivial k ((Fin 0 → C) × H) k)).symm.toLinearEquiv
  | 0, d + 1 =>
    let iso0 := groupCohomology.mapIso (A := Rep.trivial k H k)
      (B := Rep.trivial k ((Fin 0 → C) × H) k) (torusProdZeroEquiv C H)
      (LinearEquiv.refl k k) (fun _ ↦ rfl) (d + 1)
    have hsub1 : Subsingleton (DegTuple 0 (d + 1) → k) := ⟨fun _ _ ↦ funext fun e ↦
      absurd e.2 (by simp)⟩
    have hsub2 : Subsingleton (groupCohomology (Rep.trivial k ((Fin 0 → C) × H) k) (d + 1)) :=
      iso0.toLinearEquiv.injective.subsingleton
    { toFun := fun _ ↦ 0, invFun := fun _ ↦ 0, left_inv := fun _ ↦ Subsingleton.elim _ _,
      right_inv := fun _ ↦ Subsingleton.elim _ _, map_add' := fun _ _ ↦ (add_zero 0).symm,
      map_smul' := fun _ _ ↦ (smul_zero _).symm }
  | N + 1, d =>
    let eSplit := torusProdSplitEquiv C H N
    let isoSplit := groupCohomology.mapIso
      (A := Rep.trivial k (C × ((Fin N → C) × H)) k)
      (B := Rep.trivial k ((Fin (N + 1) → C) × H) k)
      eSplit (LinearEquiv.refl k k) (fun _ ↦ rfl) d
    let eDom : (DegTuple (N + 1) d → k) ≃ₗ[k]
        (∀ p : Fin (d + 1), DegTuple N (d - p.val) → k) :=
      (LinearEquiv.funCongrLeft k k (degTupleSuccEquiv N d)).trans
        { toFun := fun f p e ↦ f ⟨p, e⟩, invFun := fun f pe ↦ f pe.1 pe.2,
          left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl,
          map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    let eIH : (∀ p : Fin (d + 1), DegTuple N (d - p.val) → k) ≃ₗ[k]
        (∀ p : Fin (d + 1), groupCohomology (Rep.trivial k ((Fin N → C) × H) k) (d - p.val)) :=
      LinearEquiv.piCongrRight fun p ↦ torusProdKunnethEquiv k g hg hcard hH N (d - p.val)
    (eDom.trans (eIH.trans (cyclicProdKunnethEquiv k g hg ((Fin N → C) × H) hcard d))).trans
      isoSplit.symm.toLinearEquiv

private theorem directSum_of_trivialCup_eq {k G : Type u} [CommRing k] [Group G]
    {p q d : ℕ} (h : p + q = d) (x : groupCohomology (Rep.trivial k G k) p)
    (y : groupCohomology (Rep.trivial k G k) q) :
    DirectSum.of (fun m ↦ (groupCohomology (Rep.trivial k G k) m : Type u)) d
      (trivialCup k G p q d h x y) =
    DirectSum.of (fun m ↦ (groupCohomology (Rep.trivial k G k) m : Type u)) (p + q)
      (trivialCup k G p q (p + q) rfl x y) := by
  subst h; rfl

private theorem of_torusProdKunnethEquiv_single (k : Type u) {C H : Type u} [CommRing k]
    [CommGroup C] [Fintype C] [Group H] (g : C) (hg : ∀ x, x ∈ Subgroup.zpowers g)
    (hcard : (Nat.card C : k) = 0)
    (hH : ∀ n : ℕ, Subsingleton (groupCohomology (Rep.trivial k H k) (n + 1)))
    (N : ℕ) : ∀ (d : ℕ) (e : DegTuple N d),
    DirectSum.of (fun m ↦ (groupCohomology (Rep.trivial k ((Fin N → C) × H) k) m : Type u)) d
      (torusProdKunnethEquiv k g hg hcard hH N d (Pi.single e 1)) =
      torusProdOrderedClass k g hg hcard N e.1 := by
  induction N with
  | zero =>
    intro d e
    cases d with
    | zero =>
      have he : e = ⟨Fin.elim0, rfl⟩ := Subtype.ext (funext fun i ↦ Fin.elim0 i)
      subst he
      simp only [torusProdKunnethEquiv, torusProdOrderedClass, List.finRange_zero, List.map_nil,
        List.prod_nil, LinearEquiv.trans_apply, LinearEquiv.coe_mk, LinearMap.coe_mk,
        AddHom.coe_mk, Pi.single_eq_same]
      rfl
    | succ d => exact absurd e.2 (by simp)
  | succ N ih =>
    intro d e
    set p : Fin (d + 1) := (degTupleSuccEquiv N d).symm e |>.1
    set e' : DegTuple N (d - p.val) := (degTupleSuccEquiv N d).symm e |>.2
    have he_eq : e = degTupleSuccEquiv N d ⟨p, e'⟩ :=
      ((degTupleSuccEquiv N d).apply_symm_apply e).symm
    let eSplit := torusProdSplitEquiv C H N
    let isoSplit := groupCohomology.mapIso
      (A := Rep.trivial k (C × ((Fin N → C) × H)) k)
      (B := Rep.trivial k ((Fin (N + 1) → C) × H) k)
      eSplit (LinearEquiv.refl k k) (fun _ ↦ rfl) d
    have hiso_eq : isoSplit.inv =
        groupCohomology.map eSplit.toMonoidHom (𝟙 (Rep.trivial k ((Fin (N + 1) → C) × H) k)) d :=
      groupCohomology.map_congr rfl (LinearMap.ext fun _ ↦ rfl) d
    have hstep : torusProdKunnethEquiv k g hg hcard hH (N + 1) d (Pi.single e 1) =
        groupCohomology.map eSplit.toMonoidHom (𝟙 (Rep.trivial k ((Fin (N + 1) → C) × H) k)) d
          (trivialCup k (C × ((Fin N → C) × H)) p.val (d - p.val) d (by omega)
            (groupCohomology.map (MonoidHom.fst C ((Fin N → C) × H))
              (resTrivialSelf k (MonoidHom.fst C ((Fin N → C) × H))) p.val
              (cyclicGen k g hg hcard p.val))
            (groupCohomology.map (MonoidHom.snd C ((Fin N → C) × H))
              (resTrivialSelf k (MonoidHom.snd C ((Fin N → C) × H))) (d - p.val)
              (torusProdKunnethEquiv k g hg hcard hH N (d - p.val) (Pi.single e' 1)))) := by
      change isoSplit.inv (cyclicProdKunnethEquiv k g hg ((Fin N → C) × H) hcard d
        (fun q ↦ torusProdKunnethEquiv k g hg hcard hH N (d - q.val)
          (fun f ↦ Pi.single (M := fun _ : DegTuple (N + 1) d ↦ k) e (1 : k)
            (degTupleSuccEquiv N d ⟨q, f⟩)))) = _
      rw [hiso_eq, cyclicProdKunnethEquiv_apply]
      congr 1
      refine Finset.sum_eq_single p (fun q _ hqp ↦ ?_) (fun hm ↦ absurd (Finset.mem_univ _) hm)
        |>.trans ?_
      · have hzero : (fun f : DegTuple N (d - q.val) ↦
            Pi.single (M := fun _ : DegTuple (N + 1) d ↦ k) e (1 : k)
              (degTupleSuccEquiv N d ⟨q, f⟩)) = 0 := by
          funext f
          refine Pi.single_eq_of_ne (fun heq ↦ hqp ?_) _
          exact congrArg Sigma.fst ((degTupleSuccEquiv N d).injective (heq.trans he_eq))
        rw [hzero, map_zero, map_zero, map_zero]
      · congr 2; congr 1
        funext f
        by_cases hf : f = e'
        · subst hf; rw [← he_eq, Pi.single_eq_same, Pi.single_eq_same]
        · rw [Pi.single_eq_of_ne hf]
          refine Pi.single_eq_of_ne (fun heq ↦ hf ?_) _
          have h1 := (degTupleSuccEquiv N d).injective (heq.trans he_eq)
          exact eq_of_heq (Sigma.ext_iff.mp h1).2
    rw [hstep, ← cohomologyRingMap_of eSplit.toMonoidHom d]
    have hcup_of : DirectSum.of (fun m ↦ (groupCohomology
          (Rep.trivial k (C × ((Fin N → C) × H)) k) m : Type u)) d
        (trivialCup k (C × ((Fin N → C) × H)) p.val (d - p.val) d (by omega)
          (groupCohomology.map (MonoidHom.fst C ((Fin N → C) × H))
            (resTrivialSelf k (MonoidHom.fst C ((Fin N → C) × H))) p.val
            (cyclicGen k g hg hcard p.val))
          (groupCohomology.map (MonoidHom.snd C ((Fin N → C) × H))
            (resTrivialSelf k (MonoidHom.snd C ((Fin N → C) × H))) (d - p.val)
            (torusProdKunnethEquiv k g hg hcard hH N (d - p.val) (Pi.single e' 1)))) =
        cohomologyRingMap (k := k) (MonoidHom.fst C ((Fin N → C) × H))
          (DirectSum.of (fun m ↦ (groupCohomology (Rep.trivial k C k) m : Type u)) p.val
            (cyclicGen k g hg hcard p.val)) *
        cohomologyRingMap (k := k) (MonoidHom.snd C ((Fin N → C) × H))
          (DirectSum.of (fun m ↦ (groupCohomology (Rep.trivial k ((Fin N → C) × H) k) m : Type u))
            (d - p.val)
            (torusProdKunnethEquiv k g hg hcard hH N (d - p.val) (Pi.single e' 1))) := by
      rw [cohomologyRingMap_of, cohomologyRingMap_of, DirectSum.of_mul_of]
      have hres1 : resTrivialSelf k (MonoidHom.fst C ((Fin N → C) × H)) = 𝟙 _ :=
        Rep.hom_ext <| Representation.IntertwiningMap.ext <| LinearMap.ext fun _ ↦ rfl
      have hres2 : resTrivialSelf k (MonoidHom.snd C ((Fin N → C) × H)) = 𝟙 _ :=
        Rep.hom_ext <| Representation.IntertwiningMap.ext <| LinearMap.ext fun _ ↦ rfl
      rw [hres1, hres2]
      exact directSum_of_trivialCup_eq (Nat.add_sub_of_le (Nat.le_of_lt_succ p.isLt)) _ _
    rw [hcup_of, map_mul, ih (d - p.val) e',
      ← AlgHom.comp_apply, ← cohomologyRingMap_comp, ← AlgHom.comp_apply, ← cohomologyRingMap_comp]
    have hfst : (MonoidHom.fst C ((Fin N → C) × H)).comp eSplit.toMonoidHom =
        torusProdCoord C H (0 : Fin (N + 1)) := MonoidHom.ext fun _ ↦ rfl
    rw [hfst]
    simp only [torusProdOrderedClass, List.finRange_succ, List.map_cons, List.prod_cons,
      List.map_map, map_list_prod]
    congr 1; congr 1
    refine List.map_congr_left fun i _ ↦ ?_
    change cohomologyRingMap (k := k)
        ((MonoidHom.snd C ((Fin N → C) × H)).comp eSplit.toMonoidHom)
        (cohomologyRingMap (k := k) (torusProdCoord C H i) _) = _
    rw [← AlgHom.comp_apply, ← cohomologyRingMap_comp]
    have hcoord : (torusProdCoord C H i).comp
        ((MonoidHom.snd C ((Fin N → C) × H)).comp eSplit.toMonoidHom) =
        torusProdCoord C H i.succ := MonoidHom.ext fun _ ↦ rfl
    rw [hcoord]; rfl

/-- In `evenCohomologySubalgebra`, `torusProdKunnethEquiv (Pi.single (2 • α) 1)` equals the
monomial `∏ i, (pr_i^* t_g)^(α i)` (`\label{thm:sct-twc-kunneth}`). -/
theorem evenOf_torusProdKunnethEquiv_even (k : Type u) {C H : Type u} [CommRing k]
    [CommGroup C] [Fintype C] [Group H] (g : C) (hg : ∀ x, x ∈ Subgroup.zpowers g)
    (hcard : (Nat.card C : k) = 0)
    (hH : ∀ n : ℕ, Subsingleton (groupCohomology (Rep.trivial k H k) (n + 1)))
    (N m : ℕ) (α : Fin N → ℕ) (hα : ∑ i, α i = m) :
    evenOf k ((Fin N → C) × H) m
        (torusProdKunnethEquiv k g hg hcard hH N (2 * m)
          (Pi.single ⟨fun i ↦ 2 * α i, by rw [← Finset.mul_sum, hα]⟩ 1)) =
      ∏ i : Fin N, (evenOf k ((Fin N → C) × H) 1
        (groupCohomology.map (torusProdCoord C H i) (𝟙 (Rep.trivial k ((Fin N → C) × H) k)) 2
          (cyclicGenTwo k g hg))) ^ (α i) := by
  apply Subtype.ext
  rw [coe_evenOf, of_torusProdKunnethEquiv_single]
  have hlist : (Finset.univ : Finset (Fin N)).toList.Perm (List.finRange N) :=
    List.perm_ext_iff_of_nodup (Finset.nodup_toList _) (List.nodup_finRange N) |>.mpr
      fun i ↦ by simp
  let F : Fin N → evenCohomologySubalgebra k ((Fin N → C) × H) := fun i ↦
    (evenOf k ((Fin N → C) × H) 1
      (groupCohomology.map (torusProdCoord C H i) (𝟙 (Rep.trivial k ((Fin N → C) × H) k)) 2
        (cyclicGenTwo k g hg))) ^ (α i)
  have hsub : (∏ i : Fin N, F i) = ((List.finRange N).map F).prod := by
    rw [Finset.prod_eq_multiset_prod, ← Finset.coe_toList, Multiset.map_coe, Multiset.prod_coe]
    exact (hlist.map F).prod_eq
  rw [congrArg Subtype.val hsub]
  change torusProdOrderedClass k g hg hcard N (fun i ↦ 2 * α i) =
    (evenCohomologySubalgebra k ((Fin N → C) × H)).val ((List.finRange N).map F).prod
  rw [map_list_prod]
  simp only [torusProdOrderedClass, F, List.map_map, Function.comp_def, map_pow]
  congr 1
  refine List.map_congr_left fun i _ ↦ ?_
  rw [cyclicGen_two_mul, of_cyclicGenEven_eq_pow, map_pow, cohomologyRingMap_of]
  rfl

/-- **Product `H^1`-Killing Lemma**: if `φ_C : C₁ →* C₂` kills `H^1`, then any Künneth basis
element on `(Fin N → C₂) × H₂` with at least one odd degree coordinate pulls back to `0` on
`(Fin N → C₁) × H₁` (`\label{thm:sct-twc-odd-kill}`). -/
theorem map_torusProdKunneth_odd_coord_eq_zero {k C₁ C₂ H₁ H₂ : Type u} [CommRing k]
    [CommGroup C₁] [CommGroup C₂] [Fintype C₂] [Group H₁] [Group H₂]
    (g₂ : C₂) (hg₂ : ∀ x, x ∈ Subgroup.zpowers g₂) (hcard₂ : (Nat.card C₂ : k) = 0)
    (hH₂ : ∀ n : ℕ, Subsingleton (groupCohomology (Rep.trivial k H₂ k) (n + 1)))
    (φ_C : C₁ →* C₂) (φ_H : H₁ →* H₂)
    (hkill : ∀ α : groupCohomology (Rep.trivial k C₂ k) 1,
      groupCohomology.map φ_C (𝟙 (Rep.trivial k C₁ k)) 1 α = 0)
    (N d : ℕ) (e : DegTuple N d) (hodd : ∃ i : Fin N, Odd (e.1 i)) :
    groupCohomology.map (MonoidHom.prodMap (piMapMonoidHom fun _ ↦ φ_C) φ_H)
      (𝟙 (Rep.trivial k ((Fin N → C₁) × H₁) k)) d
      (torusProdKunnethEquiv k g₂ hg₂ hcard₂ hH₂ N d (Pi.single e 1)) = 0 := by
  let Φ : ((Fin N → C₁) × H₁) →* ((Fin N → C₂) × H₂) :=
    MonoidHom.prodMap (piMapMonoidHom fun _ ↦ φ_C) φ_H
  have hof : DirectSum.of
      (fun m ↦ (groupCohomology (Rep.trivial k ((Fin N → C₁) × H₁) k) m : Type u))
      d (groupCohomology.map Φ (𝟙 (Rep.trivial k ((Fin N → C₁) × H₁) k)) d
        (torusProdKunnethEquiv k g₂ hg₂ hcard₂ hH₂ N d (Pi.single e 1))) = 0 := by
    rw [← cohomologyRingMap_of, of_torusProdKunnethEquiv_single, torusProdOrderedClass,
      map_list_prod]
    obtain ⟨i₀, hi₀⟩ := hodd
    have hmem : cohomologyRingMap (k := k) Φ (cohomologyRingMap (k := k) (torusProdCoord C₂ H₂ i₀)
        (DirectSum.of (fun m ↦ (groupCohomology (Rep.trivial k C₂ k) m : Type u)) (e.1 i₀)
          (cyclicGen k g₂ hg₂ hcard₂ (e.1 i₀)))) ∈
        List.map (fun x ↦ cohomologyRingMap (k := k) Φ x)
          ((List.finRange N).map fun i ↦ cohomologyRingMap (k := k) (torusProdCoord C₂ H₂ i)
            (DirectSum.of (fun m ↦ (groupCohomology (Rep.trivial k C₂ k) m : Type u)) (e.1 i)
              (cyclicGen k g₂ hg₂ hcard₂ (e.1 i)))) :=
      List.mem_map_of_mem (List.mem_map_of_mem (List.mem_finRange i₀))
    have hfactor0 : cohomologyRingMap (k := k) Φ
        (cohomologyRingMap (k := k) (torusProdCoord C₂ H₂ i₀)
          (DirectSum.of (fun m ↦ (groupCohomology (Rep.trivial k C₂ k) m : Type u)) (e.1 i₀)
            (cyclicGen k g₂ hg₂ hcard₂ (e.1 i₀)))) = 0 := by
      have hcomm : (torusProdCoord C₂ H₂ i₀).comp Φ = φ_C.comp (torusProdCoord C₁ H₁ i₀) :=
        MonoidHom.ext fun _ ↦ rfl
      rw [← AlgHom.comp_apply, ← cohomologyRingMap_comp, hcomm, cohomologyRingMap_comp,
        AlgHom.comp_apply]
      obtain ⟨m, hm⟩ := hi₀
      have hgen_eq : ∀ p (hp : p = 2 * m + 1),
          DirectSum.of (fun n ↦ (groupCohomology (Rep.trivial k C₂ k) n : Type u)) p
              (cyclicGen k g₂ hg₂ hcard₂ p) =
            DirectSum.of (fun n ↦ (groupCohomology (Rep.trivial k C₂ k) n : Type u)) (2 * m + 1)
              (cyclicGenOdd k g₂ hg₂ hcard₂ m) := by
        rintro _ rfl; rw [cyclicGen_two_mul_add_one]
      rw [hgen_eq _ hm, of_cyclicGenOdd_eq_mul_pow, map_mul, cohomologyRingMap_of,
        hkill (cyclicGenOne k g₂ hg₂ hcard₂), map_zero, zero_mul, map_zero]
    rw [hfactor0] at hmem
    exact List.prod_eq_zero hmem
  simpa only [DirectSum.of_eq_same, DFinsupp.zero_apply] using
    congrArg (fun a : CohomologyRing k ((Fin N → C₁) × H₁) ↦ a d) hof

/-- If `φ_C : C₁ →* C₂` kills `H^1`, then in every odd degree `2d + 1`, the pullback
`H^{2d+1}((Fin N → C₂) × H₂, k) → H^{2d+1}((Fin N → C₁) × H₁, k)` is zero
(`\label{thm:sct-twc-odd-kill}`). -/
theorem map_torusProd_odd_eq_zero {k C₁ C₂ H₁ H₂ : Type u} [CommRing k]
    [CommGroup C₁] [CommGroup C₂] [Finite C₂] [Group H₁] [Group H₂]
    (g₂ : C₂) (hg₂ : ∀ x, x ∈ Subgroup.zpowers g₂) (hcard₂ : (Nat.card C₂ : k) = 0)
    (hH₂ : ∀ n : ℕ, Subsingleton (groupCohomology (Rep.trivial k H₂ k) (n + 1)))
    (φ_C : C₁ →* C₂) (φ_H : H₁ →* H₂)
    (hkill : ∀ α : groupCohomology (Rep.trivial k C₂ k) 1,
      groupCohomology.map φ_C (𝟙 (Rep.trivial k C₁ k)) 1 α = 0)
    (N d : ℕ) (hd : Odd d) (ξ : groupCohomology (Rep.trivial k ((Fin N → C₂) × H₂) k) d) :
    groupCohomology.map (MonoidHom.prodMap (piMapMonoidHom fun _ ↦ φ_C) φ_H)
      (𝟙 (Rep.trivial k ((Fin N → C₁) × H₁) k)) d ξ = 0 := by
  have : Fintype C₂ := Fintype.ofFinite C₂
  let eqK := torusProdKunnethEquiv k g₂ hg₂ hcard₂ hH₂ N d
  have hξ : ξ = ∑ e : DegTuple N d, (eqK.symm ξ e) • eqK (Pi.single e 1) := by
    have hdecomp : eqK.symm ξ = ∑ e : DegTuple N d, (eqK.symm ξ e) • Pi.single e (1 : k) :=
      funext fun e ↦ by rw [Finset.sum_apply, Finset.sum_eq_single e] <;> simp_all [Ne.symm]
    conv_lhs => rw [← eqK.apply_symm_apply ξ, hdecomp]
    rw [map_sum]; exact Finset.sum_congr rfl fun e _ ↦ map_smul _ _ _
  rw [hξ, map_sum]
  refine Finset.sum_eq_zero fun e _ ↦ ?_
  rw [map_smul]
  have hodd_i : ∃ i : Fin N, Odd (e.1 i) := by
    by_contra hno; push Not at hno
    have hev : Even d := by
      rw [← e.2]; exact Finset.even_sum _ fun i _ ↦ hno i
    exact (Nat.not_odd_iff_even.mpr hev) hd
  rw [map_torusProdKunneth_odd_coord_eq_zero g₂ hg₂ hcard₂ hH₂ φ_C φ_H hkill N d e hodd_i,
    smul_zero]

private theorem finset_prod_smul_alg {k A ι : Type*} [CommRing k] [CommRing A] [Algebra k A]
    (s : Finset ι) (c : ι → k) (f : ι → A) :
    ∏ i ∈ s, c i • f i = (∏ i ∈ s, c i) • ∏ i ∈ s, f i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha, Finset.prod_insert ha, ih,
      smul_mul_assoc, mul_smul_comm, smul_smul]

private theorem evenOf_smul' {k G : Type u} [CommRing k] [Group G] (m : ℕ) (c : k)
    (α : groupCohomology (Rep.trivial k G k) (2 * m)) :
    evenOf k G m (c • α) = c • evenOf k G m α :=
  Subtype.ext (DFinsupp.ext fun j ↦ by
    change (DFinsupp.single (β := fun n ↦ (groupCohomology (Rep.trivial k G k) n : Type u))
        (2 * m) (c • α)) j =
      c • (DFinsupp.single (β := fun n ↦ (groupCohomology (Rep.trivial k G k) n : Type u))
        (2 * m) α) j
    by_cases hj : j = 2 * m
    · subst hj; simp [DFinsupp.single_apply]
    · simp [DFinsupp.single_apply, Ne.symm hj])

private theorem directSum_of_kunneth_apply {k C H : Type u} [CommRing k] [CommGroup C]
    [Fintype C] [Group H] (g : C) (hg : ∀ x, x ∈ Subgroup.zpowers g) (hcard : (Nat.card C : k) = 0)
    (hH : ∀ n : ℕ, Subsingleton (groupCohomology (Rep.trivial k H k) (n + 1)))
    {N a b : ℕ} (hab : a = b) (x : DegTuple N a → k) :
    (DirectSum.of (fun n ↦ (groupCohomology (Rep.trivial k ((Fin N → C) × H) k) n : Type u))
      a (torusProdKunnethEquiv k g hg hcard hH N a x)) b =
    torusProdKunnethEquiv k g hg hcard hH N b (fun e ↦ x ⟨e.1, e.2.trans hab.symm⟩) := by
  subst hab; exact DirectSum.of_eq_same _ _

/-- Elementary symmetric polynomial algebra map on `(Fin N → C) × H` sending `X i ↦ pr_i^*(t)`
(`\label{def:sct-twc-poly}`). -/
@[expose] def torusProdPolyHom (k : Type u) {C H : Type u} [CommRing k] [Group C] [Group H]
    (t : groupCohomology (Rep.trivial k C k) 2) (N : ℕ) :
    MvPolynomial (Fin N) k →ₐ[k] evenCohomologySubalgebra k ((Fin N → C) × H) :=
  MvPolynomial.aeval fun i : Fin N ↦
    evenOf k ((Fin N → C) × H) 1
      (groupCohomology.map (torusProdCoord C H i) (𝟙 (Rep.trivial k ((Fin N → C) × H) k)) 2 t)

@[simp] theorem torusProdPolyHom_X (k : Type u) {C H : Type u} [CommRing k] [Group C] [Group H]
    (t : groupCohomology (Rep.trivial k C k) 2) (N : ℕ) (i : Fin N) :
    torusProdPolyHom k (H := H) t N (MvPolynomial.X i) = evenOf k ((Fin N → C) × H) 1
      (groupCohomology.map (torusProdCoord C H i) (𝟙 (Rep.trivial k ((Fin N → C) × H) k)) 2 t) :=
  MvPolynomial.aeval_X _ i

/-- Degree-`2m` component of `torusProdPolyHom` on a polynomial `P` equals the Künneth image of its
degree-`m` homogeneous coefficients when `t = u • cyclicGenTwo g` for a unit `u`
(`\label{thm:sct-twc-poly-inj}`). -/
theorem torusProdPolyHom_injective {k C H : Type u} [CommRing k] [CommGroup C] [Fintype C]
    [Group H] (g : C) (hg : ∀ x, x ∈ Subgroup.zpowers g) (hcard : (Nat.card C : k) = 0)
    (hH : ∀ n : ℕ, Subsingleton (groupCohomology (Rep.trivial k H k) (n + 1)))
    (u : kˣ) (N : ℕ) :
    Function.Injective (torusProdPolyHom k (H := H) ((u : k) • cyclicGenTwo k g hg) N) := by
  intro P Q hPQ
  have h0 : torusProdPolyHom k (H := H) ((u : k) • cyclicGenTwo k g hg) N (P - Q) = 0 := by
    rw [map_sub, hPQ, sub_self]
  suffices hzero : P - Q = 0 from sub_eq_zero.mp hzero
  set R := P - Q
  ext α
  rw [AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
  set m := ∑ i : Fin N, α i
  have hdeg2m : ((torusProdPolyHom k (H := H) ((u : k) • cyclicGenTwo k g hg) N R :
      CohomologyRing k ((Fin N → C) × H)) (2 * m)) = 0 := by
    rw [h0]; rfl
  have hR_sum : R = ∑ β ∈ R.support, MvPolynomial.monomial β (R.coeff β) := R.as_sum
  have hmon (β : Fin N →₀ ℕ) (c : k) :
      torusProdPolyHom k (H := H) ((u : k) • cyclicGenTwo k g hg) N
          (MvPolynomial.monomial β c) =
        (c * (u : k) ^ (∑ i : Fin N, β i)) • evenOf k ((Fin N → C) × H) (∑ i : Fin N, β i)
          (torusProdKunnethEquiv k g hg hcard hH N (2 * ∑ i : Fin N, β i)
            (Pi.single ⟨fun i ↦ 2 * β i, by rw [← Finset.mul_sum]⟩ 1)) := by
    rw [torusProdPolyHom, MvPolynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one,
      Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _ (fun _ _ ↦ pow_zero _)]
    have hprod : ∏ i : Fin N, (evenOf k ((Fin N → C) × H) 1
          (groupCohomology.map (torusProdCoord C H i) (𝟙 (Rep.trivial k ((Fin N → C) × H) k)) 2
            ((u : k) • cyclicGenTwo k g hg))) ^ (β i) =
        ((u : k) ^ (∑ i : Fin N, β i)) • ∏ i : Fin N, (evenOf k ((Fin N → C) × H) 1
          (groupCohomology.map (torusProdCoord C H i) (𝟙 (Rep.trivial k ((Fin N → C) × H) k)) 2
            (cyclicGenTwo k g hg))) ^ (β i) := by
      have hterm (i : Fin N) :
          (evenOf k ((Fin N → C) × H) 1
            (groupCohomology.map (torusProdCoord C H i) (𝟙 (Rep.trivial k ((Fin N → C) × H) k)) 2
              ((u : k) • cyclicGenTwo k g hg))) ^ (β i) =
          ((u : k) ^ (β i)) • (evenOf k ((Fin N → C) × H) 1
            (groupCohomology.map (torusProdCoord C H i) (𝟙 (Rep.trivial k ((Fin N → C) × H) k)) 2
              (cyclicGenTwo k g hg))) ^ (β i) := by
        rw [map_smul, evenOf_smul', smul_pow]
      simp_rw [hterm]
      rw [finset_prod_smul_alg, Finset.prod_pow_eq_pow_sum]
    rw [hprod, smul_mul_assoc, mul_smul_comm, one_mul, smul_smul,
      ← evenOf_torusProdKunnethEquiv_even k g hg hcard hH N _ β rfl]
  have hcomp :
      ((torusProdPolyHom k (H := H) ((u : k) • cyclicGenTwo k g hg) N R :
        CohomologyRing k ((Fin N → C) × H)) (2 * m)) =
      torusProdKunnethEquiv k g hg hcard hH N (2 * m)
        (∑ β ∈ (R.support.filter (fun β ↦ ∑ i, β i = m)).attach,
          (R.coeff β.1 * (u : k) ^ m) •
            Pi.single ⟨fun i ↦ 2 * β.1 i, by
              rw [← Finset.mul_sum, (Finset.mem_filter.mp β.2).2]⟩ 1) := by
    conv_lhs => rw [hR_sum]
    rw [map_sum]
    change DirectSum.component k ℕ _ (2 * m)
      ((evenCohomologySubalgebra k ((Fin N → C) × H)).val _) = _
    rw [map_sum (evenCohomologySubalgebra k ((Fin N → C) × H)).val,
      map_sum (DirectSum.component k ℕ _ (2 * m)), map_sum]
    rw [← Finset.sum_filter_add_sum_filter_not R.support (fun β ↦ ∑ i, β i = m)]
    have hrest : ∑ β ∈ R.support.filter (fun β ↦ ¬ ∑ i, β i = m),
        (DirectSum.component k ℕ _ (2 * m))
          ((evenCohomologySubalgebra k ((Fin N → C) × H)).val
            (torusProdPolyHom k (H := H) ((u : k) • cyclicGenTwo k g hg) N
              (MvPolynomial.monomial β (R.coeff β)))) = 0 := by
      refine Finset.sum_eq_zero fun β hβ ↦ ?_
      rw [Finset.mem_filter] at hβ
      rw [hmon, map_smul, Subalgebra.coe_val, coe_evenOf, map_smul]
      change (R.coeff β * (u : k) ^ ∑ i, β i) •
        (DirectSum.of (fun n ↦ (groupCohomology (Rep.trivial k ((Fin N → C) × H) k) n : Type u))
          (2 * ∑ i, β i) _) (2 * m) = 0
      rw [DirectSum.of_eq_of_ne _ _ _ (by omega), smul_zero]
    rw [hrest, add_zero, ← Finset.sum_attach]
    refine Finset.sum_congr rfl fun β _ ↦ ?_
    have hβ := Finset.mem_filter.mp β.2
    rw [hmon, map_smul, Subalgebra.coe_val, coe_evenOf, map_smul, map_smul]
    congr 1
    · rw [hβ.2]
    · change (DirectSum.of (fun n ↦ (groupCohomology (Rep.trivial k ((Fin N → C) × H) k) n :
          Type u)) (2 * ∑ i, β.1 i) _) (2 * m) = _
      rw [directSum_of_kunneth_apply g hg hcard hH (by rw [hβ.2] : 2 * ∑ i, β.1 i = 2 * m)]
      congr 1; funext e; simp [Pi.single_apply, Subtype.ext_iff]
  rw [hcomp] at hdeg2m
  have hfun := (torusProdKunnethEquiv k g hg hcard hH N (2 * m)).injective
    (hdeg2m.trans (map_zero _).symm)
  have heval := congrFun hfun ⟨fun i ↦ 2 * α i, by rw [← Finset.mul_sum]⟩
  simp only [Finset.sum_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul] at heval
  by_cases hmem : α ∈ R.support
  · rw [Finset.sum_eq_single ⟨α, Finset.mem_filter.mpr ⟨hmem, rfl⟩⟩] at heval
    · rw [Pi.single_eq_same, mul_one] at heval
      have hmul := congrArg (· * (((u⁻¹ : kˣ) : k) ^ m)) heval
      rw [mul_assoc, ← mul_pow, Units.mul_inv, one_pow, mul_one, zero_mul] at hmul
      exact hmul
    · intro β _ hne
      rw [Pi.single_eq_of_ne, mul_zero]
      intro heq; apply hne; apply Subtype.ext; ext i
      have hi : 2 * α i = 2 * β.1 i := congrFun (congrArg Subtype.val heq) i
      exact (Nat.mul_left_cancel (by omega : 0 < 2) hi).symm
    · intro hnot; exact absurd (Finset.mem_attach _ _) hnot
  · exact MvPolynomial.notMem_support_iff.mp hmem

/-- **Even-Degree Polynomial Surjectivity after `H^1`-Killing**: if `φ_C : C₁ →* C₂` kills `H^1`
and pulls `t₂` back to `t₁` (where `t₂ = u₂ • cyclicGenTwo g₂`), then every class
`ξ ∈ H^{2m}((Fin N → C₂) × H₂, k)` pulls back into the image of `torusProdPolyHom k t₁ N`
(`\label{thm:sct-twc-odd-kill}`). -/
theorem map_torusProd_even_mem_polyRange {k C₁ C₂ H₁ H₂ : Type u} [CommRing k]
    [CommGroup C₁] [CommGroup C₂] [Fintype C₂] [Group H₁] [Group H₂]
    (g₂ : C₂) (hg₂ : ∀ x, x ∈ Subgroup.zpowers g₂) (hcard₂ : (Nat.card C₂ : k) = 0)
    (hH₂ : ∀ n : ℕ, Subsingleton (groupCohomology (Rep.trivial k H₂ k) (n + 1)))
    (φ_C : C₁ →* C₂) (φ_H : H₁ →* H₂)
    (hkill : ∀ α : groupCohomology (Rep.trivial k C₂ k) 1,
      groupCohomology.map φ_C (𝟙 (Rep.trivial k C₁ k)) 1 α = 0)
    (t₁ : groupCohomology (Rep.trivial k C₁ k) 2) (t₂ : groupCohomology (Rep.trivial k C₂ k) 2)
    (ht : groupCohomology.map φ_C (𝟙 (Rep.trivial k C₁ k)) 2 t₂ = t₁)
    (u₂ : kˣ) (ht₂ : t₂ = (u₂ : k) • cyclicGenTwo k g₂ hg₂)
    (N m : ℕ) (ξ : groupCohomology (Rep.trivial k ((Fin N → C₂) × H₂) k) (2 * m)) :
    ∃ P : MvPolynomial (Fin N) k,
      torusProdPolyHom k (H := H₁) t₁ N P =
        evenOf k ((Fin N → C₁) × H₁) m
          (groupCohomology.map (MonoidHom.prodMap (piMapMonoidHom fun _ ↦ φ_C) φ_H)
            (𝟙 (Rep.trivial k ((Fin N → C₁) × H₁) k)) (2 * m) ξ) := by
  let Φ : ((Fin N → C₁) × H₁) →* ((Fin N → C₂) × H₂) :=
    MonoidHom.prodMap (piMapMonoidHom fun _ ↦ φ_C) φ_H
  let eqK := torusProdKunnethEquiv k g₂ hg₂ hcard₂ hH₂ N (2 * m)
  have hξ : ξ = ∑ e : DegTuple N (2 * m), (eqK.symm ξ e) • eqK (Pi.single e 1) := by
    have hdecomp : eqK.symm ξ = ∑ e : DegTuple N (2 * m), (eqK.symm ξ e) • Pi.single e (1 : k) :=
      funext fun e ↦ by rw [Finset.sum_apply, Finset.sum_eq_single e] <;> simp_all [Ne.symm]
    conv_lhs => rw [← eqK.apply_symm_apply ξ, hdecomp]
    rw [map_sum]; exact Finset.sum_congr rfl fun e _ ↦ map_smul _ _ _
  have hP_nat : ∀ P : MvPolynomial (Fin N) k,
      evenCohomologyRingMap k ((Fin N → C₂) × H₂) Φ (torusProdPolyHom k (H := H₂) t₂ N P) =
        torusProdPolyHom k (H := H₁) t₁ N P := fun P ↦ by
    induction P using MvPolynomial.induction_on with
    | C r => simp [torusProdPolyHom]
    | add p q hp hq => simp only [map_add, hp, hq]
    | mul_X p i hp =>
      simp only [map_mul, hp]; congr 1
      rw [torusProdPolyHom, MvPolynomial.aeval_X, torusProdPolyHom, MvPolynomial.aeval_X,
        evenCohomologyRingMap_evenOf]
      have hcomm : (torusProdCoord C₂ H₂ i).comp Φ = φ_C.comp (torusProdCoord C₁ H₁ i) :=
        MonoidHom.ext fun _ ↦ rfl
      rw [map_comp_id_trivial, hcomm, ← map_comp_id_trivial, ht]
  classical
  refine ⟨∑ e : DegTuple N (2 * m),
    if he : ∀ i, Even (e.1 i) then
      MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm fun i ↦ e.1 i / 2)
        (eqK.symm ξ e * (((u₂⁻¹ : kˣ) : k) ^ m))
    else 0, ?_⟩
  rw [map_sum]
  conv_rhs => rw [hξ, map_sum]
  rw [show evenOf k ((Fin N → C₁) × H₁) m
        (∑ e : DegTuple N (2 * m),
          (groupCohomology.map Φ (𝟙 (Rep.trivial k ((Fin N → C₁) × H₁) k)) (2 * m))
            ((eqK.symm ξ e) • eqK (Pi.single e 1))) =
      ∑ e : DegTuple N (2 * m), evenOf k ((Fin N → C₁) × H₁) m
        ((groupCohomology.map Φ (𝟙 (Rep.trivial k ((Fin N → C₁) × H₁) k)) (2 * m))
          ((eqK.symm ξ e) • eqK (Pi.single e 1))) by
      apply Subtype.ext
      let g : DegTuple N (2 * m) → evenCohomologySubalgebra k ((Fin N → C₁) × H₁) := fun e ↦
        evenOf k ((Fin N → C₁) × H₁) m (groupCohomology.map Φ
          (𝟙 (Rep.trivial k ((Fin N → C₁) × H₁) k)) (2 * m) ((eqK.symm ξ e) • eqK (Pi.single e 1)))
      exact (coe_evenOf _ _ _ _).trans <| (map_sum _ _ _).trans
        (map_sum (evenCohomologySubalgebra k ((Fin N → C₁) × H₁)).val g Finset.univ).symm]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  by_cases he : ∀ i, Even (e.1 i)
  · rw [dite_eq_left_iff.mpr fun h ↦ absurd he h, ← hP_nat, map_smul,
      show evenOf k ((Fin N → C₁) × H₁) m
          ((eqK.symm ξ e) • groupCohomology.map Φ (𝟙 (Rep.trivial k ((Fin N → C₁) × H₁) k))
            (2 * m) (eqK (Pi.single e 1))) =
        (eqK.symm ξ e) • evenCohomologyRingMap k ((Fin N → C₂) × H₂) Φ
          (evenOf k ((Fin N → C₂) × H₂) m (eqK (Pi.single e 1))) by
        rw [evenOf_smul', evenCohomologyRingMap_evenOf]]
    have hα : ∑ i : Fin N, e.1 i / 2 = m := by
      have h2 : ∑ i : Fin N, 2 * (e.1 i / 2) = 2 * m :=
        (Finset.sum_congr rfl fun i _ ↦ by obtain ⟨a, ha⟩ := he i; omega).trans e.2
      rw [← Finset.mul_sum] at h2; omega
    have he_eq : e = ⟨fun i ↦ 2 * (e.1 i / 2), by rw [← Finset.mul_sum, hα]⟩ := by
      apply Subtype.ext; funext i; change e.1 i = 2 * (e.1 i / 2); obtain ⟨a, ha⟩ := he i; omega
    have hbasis : evenOf k ((Fin N → C₂) × H₂) m (eqK (Pi.single e 1)) =
        (((u₂⁻¹ : kˣ) : k) ^ m) •
          torusProdPolyHom k (H := H₂) t₂ N
            (MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm fun i ↦ e.1 i / 2) 1) := by
      conv_lhs => rw [he_eq]
      rw [evenOf_torusProdKunnethEquiv_even k g₂ hg₂ hcard₂ hH₂ N m (fun i ↦ e.1 i / 2) hα,
        torusProdPolyHom, MvPolynomial.aeval_monomial, map_one, one_mul,
        Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _ (fun _ _ ↦ pow_zero _)]
      have hterm (i : Fin N) :
          (evenOf k ((Fin N → C₂) × H₂) 1
            (groupCohomology.map (torusProdCoord C₂ H₂ i) (𝟙 (Rep.trivial k ((Fin N → C₂) × H₂) k))
              2 t₂)) ^ (e.1 i / 2) =
          ((u₂ : k) ^ (e.1 i / 2)) • (evenOf k ((Fin N → C₂) × H₂) 1
            (groupCohomology.map (torusProdCoord C₂ H₂ i) (𝟙 (Rep.trivial k ((Fin N → C₂) × H₂) k))
              2 (cyclicGenTwo k g₂ hg₂))) ^ (e.1 i / 2) := by
        rw [ht₂, map_smul, evenOf_smul', smul_pow]
      have hprod : ∏ i : Fin N, (evenOf k ((Fin N → C₂) × H₂) 1
            (groupCohomology.map (torusProdCoord C₂ H₂ i) (𝟙 (Rep.trivial k ((Fin N → C₂) × H₂) k))
              2 t₂)) ^ ((Finsupp.equivFunOnFinite.symm fun i ↦ e.1 i / 2) i) =
          ((u₂ : k) ^ m) • ∏ i : Fin N, (evenOf k ((Fin N → C₂) × H₂) 1
            (groupCohomology.map (torusProdCoord C₂ H₂ i) (𝟙 (Rep.trivial k ((Fin N → C₂) × H₂) k))
              2 (cyclicGenTwo k g₂ hg₂))) ^ (e.1 i / 2) :=
        (Finset.prod_congr rfl fun i _ ↦ hterm i).trans
          (by rw [finset_prod_smul_alg, Finset.prod_pow_eq_pow_sum, hα])
      exact (one_smul k _).symm.trans <|
        (congrArg (· • _) (by rw [← mul_pow, Units.inv_mul, one_pow])).trans <|
        (smul_smul _ _ _).symm.trans (congrArg ((((u₂⁻¹ : kˣ) : k) ^ m) • ·) hprod.symm)
    rw [hbasis, map_smul, smul_smul]
    have hsc : MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm fun i ↦ e.1 i / 2)
        (eqK.symm ξ e * (((u₂⁻¹ : kˣ) : k) ^ m)) =
        (eqK.symm ξ e * (((u₂⁻¹ : kˣ) : k) ^ m)) •
          MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm fun i ↦ e.1 i / 2) 1 := by
      rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
    rw [hsc, map_smul, map_smul]
  · rw [dite_eq_right_iff.mpr fun h ↦ absurd h he, map_zero, map_smul]
    have hodd_i : ∃ i : Fin N, Odd (e.1 i) := by
      push Not at he; obtain ⟨i, hi⟩ := he; exact ⟨i, hi⟩
    rw [map_torusProdKunneth_odd_coord_eq_zero g₂ hg₂ hcard₂ hH₂ φ_C φ_H hkill N (2 * m) e hodd_i,
      smul_zero]
    exact (Subtype.ext (map_zero _)).symm

end IteratedKunneth

end PaperLib.NumberTheory.Iwasawa.SouleChernTower.TorusKunnethBase
