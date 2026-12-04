/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.GroupTheory.FiniteSimpleGroup.BrauerSuzukiLarge
public import PaperLib.GroupTheory.FiniteSimpleGroup.BrauerSuzukiSmall
public import PaperLib.GroupTheory.FiniteSimpleGroup.PraegerSimpleDiagonal

/-!
# Glauberman's $Z^*$-Theorem and Non-Existence of Isolated Involutions

This module assembles the proof of Glauberman's $Z^*$-Theorem for finite groups in `Type 0`
(`PraegerSocle.zStarProperty_type`) from the minimal-counterexample reduction
(`GlaubermanReduction`) and the Brauer–Suzuki theorems for generalized quaternion Sylow
$2$-subgroups (`BrauerSuzukiLarge` for $|P| \ge 16$ and `BrauerSuzukiSmall` for $|P| = 8$),
and derives the universe-polymorphic corollary that no finite nonabelian simple group admits an
isolated involution (`PraegerSocle.not_hasIsolatedInvolution_of_isNonabelianSimple`).
-/

public section

namespace PraegerSocle

private lemma zStarProperty_of_card :
    ∀ n : ℕ, ∀ (G : Type) [Group G] [Finite G], Nat.card G = n → ZStarProperty G := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro G _ _ hcard
    rw [zStarProperty_iff]
    intro P t ht
    by_contra hfail
    have hIH : ∀ (H : Type) [Group H] [Finite H], Nat.card H < Nat.card G → ZStarProperty H :=
      fun H _ _ hlt ↦ ih (Nat.card H) (hcard ▸ hlt) H rfl
    have hnc : Subgroup.normalClosure ({t} : Set G) = ⊤ :=
      minimal_normalClosure_eq_top ht hfail hIH
    obtain ⟨m, hm, ⟨e⟩⟩ := minimal_quaternion_sylow ht hfail hIH
    by_cases hm2 : m = 2
    · subst hm2
      exact brauer_suzuki_small ht hnc e
    · exact brauer_suzuki_large ht hnc (by omega) e

/-- **Glauberman's $Z^*$-Theorem**: in every finite group $G$, any isolated involution
$t \in P \in \mathrm{Syl}_2(G)$ satisfies $t \cdot (h t h^{-1}) \in O_{2'}(G)$ for all
$h \in G$, i.e. $t \in Z^*(G)$. -/
theorem zStarProperty_type (G : Type) [Group G] [Finite G] : ZStarProperty G :=
  zStarProperty_of_card (Nat.card G) G rfl

/-- **No isolated involutions in finite nonabelian simple groups** (corollary of Glauberman's
$Z^*$-Theorem, universe-polymorphic): if $T$ is a finite nonabelian simple group, then $T$ does
not admit an isolated involution. -/
theorem not_hasIsolatedInvolution_of_isNonabelianSimple.{u} (T : Type u) [Group T] [Finite T]
    [hT : Group.IsNonabelianSimple T] : ¬ HasIsolatedInvolution T := by
  rintro ⟨P, t, htP, ht1, ht2, hiso⟩
  obtain ⟨n, ⟨eF⟩⟩ := Finite.exists_equiv_fin T
  let φ : T →* Equiv.Perm (Fin n) :=
    { toFun := fun g ↦ eF.symm.trans ((Equiv.mulLeft g).trans eF)
      map_one' := Equiv.ext fun i ↦ by simp
      map_mul' := fun g h ↦ Equiv.ext fun i ↦ by simp }
  have hφ_inj : Function.Injective φ := fun g h hgh ↦ by
    have h1 : φ g (eF 1) = φ h (eF 1) := congrArg (fun σ ↦ σ (eF 1)) hgh
    simpa [φ] using eF.injective h1
  let G₀ : Type := φ.range
  let eT : T ≃* G₀ := MulEquiv.ofBijective φ.rangeRestrict
    ⟨fun a b h ↦ hφ_inj (congrArg Subtype.val h), φ.rangeRestrict_surjective⟩
  have _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let P₀_sub : Subgroup G₀ := (P : Subgroup T).map eT.toMonoidHom
  have hP₀_card : Nat.card P₀_sub = Nat.card P :=
    Nat.card_congr (Equiv.ofBijective
      (fun x : P₀_sub ↦ (⟨eT.symm x.1, by
        obtain ⟨y, hy, hyx⟩ := x.2
        have : eT.symm x.1 = y := by rw [← hyx]; exact eT.symm_apply_apply y
        rwa [this]⟩ : P))
      ⟨fun a b h ↦ Subtype.ext (eT.symm.injective (congrArg Subtype.val h)),
       fun y ↦ ⟨⟨eT y.1, ⟨y.1, y.2, rfl⟩⟩, Subtype.ext (eT.symm_apply_apply y.1)⟩⟩)
  have hP₀_2 : IsPGroup 2 P₀_sub := P.isPGroup.map eT.toMonoidHom
  obtain ⟨P₀, hle_P₀⟩ := hP₀_2.exists_le_sylow
  have hP₀_eq : P₀_sub = (P₀ : Subgroup G₀) := by
    refine Subgroup.eq_of_le_of_card_ge hle_P₀ ?_
    have hcardG : Nat.card G₀ = Nat.card T := Nat.card_congr eT.symm.toEquiv
    rw [hP₀_card, Sylow.card_eq_multiplicity P, Sylow.card_eq_multiplicity P₀, hcardG]
  let t₀ : G₀ := eT t
  have ht₀ : IsIsolatedInvolution P₀ t₀ := by
    refine ⟨hle_P₀ ⟨t, htP, rfl⟩,
      fun h ↦ ht1 (eT.injective (h.trans (map_one eT).symm)),
      by rw [← map_mul, ht2, map_one],
      fun g hg ↦ ?_⟩
    have hg' : g * t₀ * g⁻¹ ∈ P₀_sub := hP₀_eq.symm ▸ hg
    obtain ⟨y, hyP, hy_eq⟩ := hg'
    have hconj_y : eT.symm g * t * (eT.symm g)⁻¹ = y := by
      apply eT.injective
      simp only [map_mul, map_inv, eT.apply_symm_apply]
      exact hy_eq.symm
    have hconj_t : eT.symm g * t * (eT.symm g)⁻¹ = t := hiso (eT.symm g) (hconj_y.symm ▸ hyP)
    have hres := congrArg eT hconj_t
    simpa [t₀] using hres
  have hZ := (zStarProperty_iff G₀).mp (zStarProperty_type G₀) P₀ t₀ ht₀
  have hSimp : IsSimpleGroup G₀ := eT.symm.isSimpleGroup
  have hO_bot : Subgroup.piCore ({2}ᶜ : Set ℕ) G₀ = ⊥ := by
    rcases hSimp.eq_bot_or_eq_top_of_normal (Subgroup.piCore ({2}ᶜ : Set ℕ) G₀) with hbot | htop
    · exact hbot
    · exfalso
      have ht₀_mem : t₀ ∈ Subgroup.piCore ({2}ᶜ : Set ℕ) G₀ := htop ▸ Subgroup.mem_top t₀
      have ht₀_ord : orderOf (⟨t₀, ht₀_mem⟩ : Subgroup.piCore ({2}ᶜ : Set ℕ) G₀) = 2 := by
        rw [← Subgroup.orderOf_coe]
        exact orderOf_eq_prime (p := 2) (by simpa [sq] using ht₀.2.2.1) ht₀.2.1
      exact (Subgroup.isPiGroup_piCore ({2}ᶜ : Set ℕ) G₀).mem_of_prime_dvd_orderOf Nat.prime_two
        (g := ⟨t₀, ht₀_mem⟩) (by rw [ht₀_ord]) rfl
  have ht₀_center : t₀ ∈ Subgroup.center G₀ := by
    rw [Subgroup.mem_center_iff]
    intro h
    have hmem : t₀ * (h * t₀ * h⁻¹) ∈ (⊥ : Subgroup G₀) := hO_bot ▸ hZ h
    have h1 : t₀ * (h * t₀ * h⁻¹) = 1 := Subgroup.mem_bot.mp hmem
    have hconj : h * t₀ * h⁻¹ = t₀ := by
      calc h * t₀ * h⁻¹ = t₀ * (t₀ * (h * t₀ * h⁻¹)) := by
            rw [← mul_assoc, ht₀.2.2.1, one_mul]
        _ = t₀ := by rw [h1, mul_one]
    calc h * t₀ = (h * t₀ * h⁻¹) * h := by group
      _ = t₀ * h := by rw [hconj]
  rcases hSimp.eq_bot_or_eq_top_of_normal (Subgroup.center G₀) with hbot | htop
  · exact ht₀.2.1 (Subgroup.mem_bot.mp (hbot ▸ ht₀_center))
  · apply hT.not_isMulCommutative
    refine ⟨⟨fun x y ↦ eT.injective ?_⟩⟩
    rw [map_mul, map_mul]
    exact Subgroup.mem_center_iff.mp (htop ▸ Subgroup.mem_top (eT y)) (eT x)

end PraegerSocle
