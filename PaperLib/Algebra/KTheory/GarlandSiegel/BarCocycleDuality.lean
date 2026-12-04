/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Algebra.KTheory.KaroubiVillamayor.MooreHomotopy
public import PaperLib.Algebra.KTheory.GarlandSiegel.SteinbergBarComplex
public import Mathlib.Algebra.Module.Injective

import Mathlib.RingTheory.PrincipalIdealDomain

/-!
# Real Inhomogeneous 2-Cocycle Duality for Degree-Two Bar Homology

Establishes the universal-coefficient duality between inhomogeneous real group `2`-cocycles and
integral degree-two bar homology `BarHomGroup G` (from
`PaperLib.Algebra.KTheory.GarlandSiegel.SteinbergBarComplex`), targeting the additive torsion
subgroup `addTorsionSubgroup` (from `PaperLib.Algebra.KTheory.KaroubiVillamayor.MooreHomotopy`):

1. **Inhomogeneous Real `2`-Cocycles, `2`-Coboundaries, and Cohomologous Equivalence**:
   defines `cobdryPair`, `IsCocycle`, `IsCoboundary`, and `Cohomologous` on `G × G → ℝ`, together
   with coboundary exactness, group-homomorphism pullback functoriality, equivalence-relation laws,
   and identity-element normalization.
2. **Baer Injectivity of `ℝ` as a `ℤ`-Module (`baer_int_real`, `extend_real_hom`)**:
   proves directly from principal-ideal generation in `ℤ` and field division in `ℝ` that `ℝ`
   satisfies `Module.Baer ℤ ℝ`, so every additive homomorphism from a subgroup embedded via an
   injective homomorphism into an ambient abelian group extends to a homomorphism into `ℝ`.
3. **Torsionness of `BarHomGroup G` from Real `2`-Cocycle Triviality (`torsion_of_coboundary`)**:
   proves that if every inhomogeneous real `2`-cocycle on `G` is a `2`-coboundary, then every class
   in `BarHomGroup G` belongs to `addTorsionSubgroup (BarHomGroup G)`.
-/

public noncomputable section

open PaperLib.Algebra.KTheory.KaroubiVillamayor.MooreHomotopy
open PaperLib.Algebra.KTheory.GarlandSiegel.SteinbergBarComplex

namespace PaperLib.Algebra.KTheory.GarlandSiegel.BarCocycleDuality

universe u v

/-! ### 1. Inhomogeneous Real `2`-Cocycles, `2`-Coboundaries, and Cohomologous Pairs -/

/-- Inhomogeneous real `2`-coboundary `(dβ)(g, h) = β(h) - β(g * h) + β(g)` of a `1`-cochain
`β : G → ℝ` (`\label{def:gs-bcd-cocycle}`). -/
@[expose]
def cobdryPair {G : Type u} [Group G] (β : G → ℝ) : G × G → ℝ :=
  fun p ↦ β p.2 - β (p.1 * p.2) + β p.1

/-- Pointwise evaluation of `cobdryPair β` (`\label{def:gs-bcd-cocycle}`). -/
@[simp]
theorem cobdryPair_apply {G : Type u} [Group G] (β : G → ℝ) (g h : G) :
    cobdryPair β (g, h) = β h - β (g * h) + β g :=
  rfl

/-- Predicate asserting that `α : G × G → ℝ` satisfies the inhomogeneous `2`-cocycle identity
`α(h, k) - α(g * h, k) + α(g, h * k) - α(g, h) = 0` (`\label{def:gs-bcd-cocycle}`). -/
@[expose]
def IsCocycle (G : Type u) [Group G] (α : G × G → ℝ) : Prop :=
  ∀ g h k : G, α (h, k) - α (g * h, k) + α (g, h * k) - α (g, h) = 0

/-- Unfolding characterization of `IsCocycle G α` (`\label{def:gs-bcd-cocycle}`). -/
theorem isCocycle_iff (G : Type u) [Group G] (α : G × G → ℝ) :
    IsCocycle G α ↔ ∀ g h k : G, α (h, k) - α (g * h, k) + α (g, h * k) - α (g, h) = 0 :=
  Iff.rfl

/-- Predicate asserting that `α : G × G → ℝ` is an inhomogeneous `2`-coboundary `cobdryPair β`
(`\label{def:gs-bcd-cocycle}`). -/
@[expose]
def IsCoboundary (G : Type u) [Group G] (α : G × G → ℝ) : Prop :=
  ∃ β : G → ℝ, α = cobdryPair β

/-- Unfolding characterization of `IsCoboundary G α` (`\label{def:gs-bcd-cocycle}`). -/
theorem isCoboundary_iff (G : Type u) [Group G] (α : G × G → ℝ) :
    IsCoboundary G α ↔ ∃ β : G → ℝ, α = cobdryPair β :=
  Iff.rfl

/-- Cohomologous relation asserting that `α - α'` equals `cobdryPair β` for some `β : G → ℝ`
(`\label{def:gs-bcd-cocycle}`). -/
@[expose]
def Cohomologous (G : Type u) [Group G] (α α' : G × G → ℝ) : Prop :=
  ∃ β : G → ℝ, ∀ g h : G, α (g, h) - α' (g, h) = cobdryPair β (g, h)

/-- Unfolding characterization of `Cohomologous G α α'` (`\label{def:gs-bcd-cocycle}`). -/
theorem cohomologous_iff (G : Type u) [Group G] (α α' : G × G → ℝ) :
    Cohomologous G α α' ↔
      ∃ β : G → ℝ, ∀ g h : G, α (g, h) - α' (g, h) = cobdryPair β (g, h) :=
  Iff.rfl

/-- Every `2`-coboundary `cobdryPair β` satisfies `IsCocycle G` (`\label{prop:gs-bcd-laws}`). -/
theorem isCocycle_cobdry {G : Type u} [Group G] (β : G → ℝ) :
    IsCocycle G (cobdryPair β) := by
  intro g h k
  simp only [cobdryPair_apply, mul_assoc]
  ring

/-- The identically zero map on `G × G` satisfies `IsCocycle G` (`\label{prop:gs-bcd-laws}`). -/
theorem isCocycle_zero (G : Type u) [Group G] :
    IsCocycle G 0 := by
  intro _ _ _
  simp

/-- Any `α'` cohomologous to a `2`-cocycle `α` is itself a `2`-cocycle
(`\label{prop:gs-bcd-laws}`). -/
theorem isCocycle_cohom {G : Type u} [Group G] {α α' : G × G → ℝ}
    (hα : IsCocycle G α) (hCoh : Cohomologous G α α') :
    IsCocycle G α' := by
  obtain ⟨β, hβ⟩ := hCoh
  intro g h k
  have h1 := hα g h k
  have h2 := isCocycle_cobdry β g h k
  have e1 := hβ h k
  have e2 := hβ (g * h) k
  have e3 := hβ g (h * k)
  have e4 := hβ g h
  linarith

/-- Pullback of a real `2`-cocycle along `f : H →* G` preserves `IsCocycle`
(`\label{prop:gs-bcd-laws}`). -/
theorem isCocycle_pullback {H : Type v} {G : Type u} [Group H] [Group G]
    (f : H →* G) {α : G × G → ℝ} (hα : IsCocycle G α) :
    IsCocycle H (fun p ↦ α (f p.1, f p.2)) := by
  intro g h k
  simpa [map_mul] using hα (f g) (f h) (f k)

/-- Pullback of a real `2`-coboundary along `f : H →* G` preserves `IsCoboundary`
(`\label{prop:gs-bcd-laws}`). -/
theorem isCoboundary_pullback {H : Type v} {G : Type u} [Group H] [Group G]
    (f : H →* G) {α : G × G → ℝ} (hα : IsCoboundary G α) :
    IsCoboundary H (fun p ↦ α (f p.1, f p.2)) := by
  obtain ⟨β, rfl⟩ := hα
  refine ⟨fun x ↦ β (f x), ?_⟩
  funext ⟨g, h⟩
  simp [cobdryPair_apply]

/-- Reflexivity of `Cohomologous G` (`\label{prop:gs-bcd-laws}`). -/
theorem cohomologous_refl {G : Type u} [Group G] (α : G × G → ℝ) :
    Cohomologous G α α :=
  ⟨0, fun g h ↦ by simp [cobdryPair_apply]⟩

/-- Symmetry of `Cohomologous G` (`\label{prop:gs-bcd-laws}`). -/
theorem cohomologous_symm {G : Type u} [Group G] {α α' : G × G → ℝ}
    (h : Cohomologous G α α') :
    Cohomologous G α' α := by
  obtain ⟨β, hβ⟩ := h
  refine ⟨fun g ↦ -β g, fun g h ↦ ?_⟩
  have hgh := hβ g h
  simp only [cobdryPair_apply] at hgh ⊢
  linarith

/-- Transitivity of `Cohomologous G` (`\label{prop:gs-bcd-laws}`). -/
theorem cohomologous_trans {G : Type u} [Group G] {α α' α'' : G × G → ℝ}
    (hLeft : Cohomologous G α α') (hRight : Cohomologous G α' α'') :
    Cohomologous G α α'' := by
  obtain ⟨β, hβ⟩ := hLeft
  obtain ⟨β', hβ'⟩ := hRight
  refine ⟨fun g ↦ β g + β' g, fun g h ↦ ?_⟩
  have eLeft := hβ g h
  have eRight := hβ' g h
  simp only [cobdryPair_apply] at eLeft eRight ⊢
  linarith

/-- Transfer of `IsCoboundary G` across `Cohomologous G` (`\label{prop:gs-bcd-laws}`). -/
theorem coboundary_of_cohom {G : Type u} [Group G] {α α' : G × G → ℝ}
    (hCoh : Cohomologous G α α') (hCob : IsCoboundary G α') :
    IsCoboundary G α := by
  obtain ⟨β, hβ⟩ := hCoh
  obtain ⟨β', rfl⟩ := hCob
  refine ⟨fun g ↦ β g + β' g, ?_⟩
  funext ⟨g, h⟩
  have e := hβ g h
  simp only [cobdryPair_apply] at e ⊢
  linarith

/-- Identity normalization `α(g, 1) = α(1, 1)` and `α(1, h) = α(1, 1)` for any real `2`-cocycle
(`\label{prop:gs-bcd-laws}`). -/
theorem cocycle_unit_eq {G : Type u} [Group G] {α : G × G → ℝ} (hα : IsCocycle G α) (g : G) :
    α (g, 1) = α (1, 1) ∧ α (1, g) = α (1, 1) := by
  refine ⟨?_, ?_⟩
  · have h1 := hα g 1 1
    simp only [mul_one] at h1
    linarith
  · have h2 := hα 1 1 g
    simp only [one_mul] at h2
    linarith

/-! ### 2. Baer Injectivity of `ℝ` over `ℤ` -/

/-- `ℝ` satisfies Baer's injectivity criterion `Module.Baer ℤ ℝ` as a divisible `ℤ`-module
(`\label{prop:gs-bcd-baer}`). -/
theorem baer_int_real : Module.Baer ℤ ℝ := by
  intro I g
  let d : ℤ := Submodule.IsPrincipal.generator I
  have hd_mem : d ∈ I := Submodule.IsPrincipal.generator_mem I
  by_cases hd : d = 0
  · refine ⟨0, fun x hx ↦ ?_⟩
    obtain ⟨k, hk⟩ := (Submodule.IsPrincipal.mem_iff_eq_smul_generator I).mp hx
    have hx_zero : (⟨x, hx⟩ : I) = 0 := by
      apply Subtype.ext
      change x = 0
      rw [hk]
      change k • d = 0
      rw [hd, smul_zero]
    rw [hx_zero, map_zero, LinearMap.zero_apply]
  · let c : ℝ := g ⟨d, hd_mem⟩ / (d : ℝ)
    refine ⟨LinearMap.toSpanSingleton ℤ ℝ c, fun x hx ↦ ?_⟩
    obtain ⟨k, hk⟩ := (Submodule.IsPrincipal.mem_iff_eq_smul_generator I).mp hx
    have hsub : (⟨x, hx⟩ : I) = k • ⟨d, hd_mem⟩ := Subtype.ext hk
    have hd_ne : (d : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hd
    rw [hsub, map_smul, LinearMap.toSpanSingleton_apply, hk]
    rw [zsmul_eq_mul, zsmul_eq_mul, zsmul_eq_mul, Int.cast_mul, mul_assoc]
    change (k : ℝ) * ((d : ℝ) * (g ⟨d, hd_mem⟩ / (d : ℝ))) = (k : ℝ) * g ⟨d, hd_mem⟩
    rw [mul_div_cancel₀ (g ⟨d, hd_mem⟩) hd_ne]

/-- Any additive homomorphism `φ : A →+ ℝ` out of a subgroup embedded via an injective map
`i : A →+ B` extends to an additive homomorphism `ψ : B →+ ℝ` satisfying `ψ.comp i = φ`
(`\label{prop:gs-bcd-baer}`). -/
theorem extend_real_hom {A : Type u} {B : Type v} [AddCommGroup A] [AddCommGroup B]
    (i : A →+ B) (hi : Function.Injective i) (φ : A →+ ℝ) :
    ∃ ψ : B →+ ℝ, ψ.comp i = φ :=
  Module.Baer.extension_property_addMonoidHom baer_int_real i hi φ

/-! ### 3. Universal-Coefficient Duality from Real `2`-Cocycles to `BarHomGroup G` -/

private theorem zsmul_inj_of_not_tors {A : Type u} [AddCommGroup A] {c : A}
    (hc : c ∉ addTorsionSubgroup A) :
    Function.Injective (AddMonoidHom.mk' (fun k : ℤ ↦ k • c) fun a b ↦ add_zsmul c a b) := by
  intro a b hab
  change a • c = b • c at hab
  have hsub : (a - b) • c = 0 := by
    rw [sub_zsmul, hab]
    abel
  suffices hzero : a - b = 0 by omega
  by_contra hne
  rcases lt_trichotomy (a - b) 0 with hlt | heq | hgt
  · let n : ℕ := (-(a - b)).toNat
    have hn_pos : 0 < n := by omega
    have hn_cast : (n : ℤ) = -(a - b) := Int.toNat_of_nonneg (by omega)
    have hnc : n • c = 0 := by
      rw [← natCast_zsmul, hn_cast, neg_zsmul, hsub, neg_zero]
    exact hc ⟨n, hn_pos, hnc⟩
  · exact hne heq
  · let n : ℕ := (a - b).toNat
    have hn_pos : 0 < n := by omega
    have hn_cast : (n : ℤ) = a - b := Int.toNat_of_nonneg (by omega)
    have hnc : n • c = 0 := by
      rw [← natCast_zsmul, hn_cast, hsub]
    exact hc ⟨n, hn_pos, hnc⟩

/-- **Real Cocycle-to-Bar-Homology Torsion Duality**: if every inhomogeneous real `2`-cocycle on `G`
is a `2`-coboundary, then every class in `BarHomGroup G` is torsion
(`\label{thm:gs-bcd-torsion}`). -/
theorem torsion_of_coboundary (G : Type u) [Group G]
    (hSplit : ∀ α : G × G → ℝ, IsCocycle G α → IsCoboundary G α) :
    ∀ c : BarHomGroup G, c ∈ addTorsionSubgroup (BarHomGroup G) := by
  intro c
  by_contra hc
  let zHom : ℤ →+ BarHomGroup G :=
    AddMonoidHom.mk' (fun k : ℤ ↦ k • c) fun a b ↦ add_zsmul c a b
  have hz_inj : Function.Injective zHom := zsmul_inj_of_not_tors hc
  obtain ⟨φ, hφ⟩ := extend_real_hom zHom hz_inj (Int.castAddHom ℝ)
  have hφ_c : φ c = 1 := by
    have h1 := DFunLike.congr_fun hφ 1
    simpa [zHom] using h1
  let relSub := (barFaceBdry G).range.comap (barEdgeBdry G).ker.subtype
  let π : (barEdgeBdry G).ker →+ BarHomGroup G := QuotientAddGroup.mk' relSub
  obtain ⟨Φ, hΦ⟩ := extend_real_hom (barEdgeBdry G).ker.subtype Subtype.val_injective (φ.comp π)
  let α : G × G → ℝ := fun p ↦ Φ (Finsupp.single p 1)
  have hα_coc : IsCocycle G α := by
    intro g h k
    let w : (G × G × G) →₀ ℤ := Finsupp.single (g, h, k) 1
    have hw_ker : barFaceBdry G w ∈ (barEdgeBdry G).ker := by
      rw [AddMonoidHom.mem_ker]
      exact DFunLike.congr_fun (barEdge_comp_face G) w
    let zw : (barEdgeBdry G).ker := ⟨barFaceBdry G w, hw_ker⟩
    have hzw_rel : zw ∈ relSub := ⟨w, rfl⟩
    have hπ_zero : π zw = 0 := (QuotientAddGroup.eq_zero_iff zw).mpr hzw_rel
    have hΦ_zw : Φ (barFaceBdry G w) = 0 := by
      have hext := DFunLike.congr_fun hΦ zw
      change Φ (barFaceBdry G w) = φ (π zw) at hext
      rw [hext, hπ_zero, map_zero]
    have hexp :
        barFaceBdry G w =
          Finsupp.single (h, k) 1 - Finsupp.single (g * h, k) 1 +
            Finsupp.single (g, h * k) 1 - Finsupp.single (g, h) 1 := by
      change (Finsupp.linearCombination ℤ fun t : G × G × G ↦
          Finsupp.single (t.2.1, t.2.2) (1 : ℤ) -
            Finsupp.single (t.1 * t.2.1, t.2.2) 1 +
            Finsupp.single (t.1, t.2.1 * t.2.2) 1 -
            Finsupp.single (t.1, t.2.1) 1) w = _
      simp [w]
    rw [hexp, map_sub, map_add, map_sub] at hΦ_zw
    exact hΦ_zw
  obtain ⟨β, hβ⟩ := hSplit α hα_coc
  let B : (G →₀ ℤ) →+ ℝ := (Finsupp.linearCombination ℤ β).toAddMonoidHom
  have hΦ_eq : Φ = B.comp (barEdgeBdry G) := by
    refine Finsupp.addHom_ext' fun p ↦ AddMonoidHom.ext_int ?_
    rcases p with ⟨g, h⟩
    change α (g, h) =
      B ((Finsupp.linearCombination ℤ fun q : G × G ↦
        Finsupp.single q.2 (1 : ℤ) - Finsupp.single (q.1 * q.2) 1 +
          Finsupp.single q.1 1) (Finsupp.single (g, h) 1))
    rw [hβ, cobdryPair_apply]
    simp [B]
  obtain ⟨zc, rfl⟩ := QuotientAddGroup.mk'_surjective relSub c
  have hzc_val : Φ zc.1 = 1 := by
    have hext := DFunLike.congr_fun hΦ zc
    change Φ zc.1 = φ (π zc) at hext
    exact hext.trans hφ_c
  have hzc_zero : Φ zc.1 = 0 := by
    rw [hΦ_eq, AddMonoidHom.comp_apply, AddMonoidHom.mem_ker.mp zc.2, map_zero]
  exact one_ne_zero (hzc_val.symm.trans hzc_zero)

end PaperLib.Algebra.KTheory.GarlandSiegel.BarCocycleDuality

end
