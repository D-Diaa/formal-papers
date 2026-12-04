/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.GroupTheory.Nilpotent
public import Mathlib.GroupTheory.Sylow
public import PaperLib.Algebra.KTheory.QuillenFiniteField.BrauerCharFoundation
public import PaperLib.RepresentationTheory.Induction.MGroup
public import TauCeti.GroupTheory.OrderOfElement.PPart

import Mathlib.Algebra.CharP.Frobenius
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Algebra.Field.ZMod
import Mathlib.GroupTheory.Perm.Cycle.Concrete
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.LinearAlgebra.Charpoly.ToMatrix
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Tactic.Group
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import TauCeti.GroupTheory.Nilpotent
import TauCeti.RepresentationTheory.Induction.Character
import TauCeti.RepresentationTheory.Induction.Clifford.FullInertia

/-!
# Characteristic-Free Nilpotent $M$-Groups and Monomial Brauer Characters

This module proves the characteristic-free Taketa–Dade–Isaacs theorem that every finite nilpotent
group is an $M$-group over an arbitrary algebraically closed field `K`, together with the vanishing
of the Sylow `p`-subgroup action on simple characteristic-`p` representations of finite nilpotent
groups, the exact Brauer eigenvalue sum formula for monomial matrices and monomial induced
representations of `p'`-groups, and virtual-character realizability of `fdRepBrauerChar` on every
finite nilpotent (and hence every Brauer elementary) subgroup.

## Main definitions

* `PaperLib.Algebra.KTheory.QuillenFiniteField.monomialMat`: monomial matrix attached to a
  permutation `τ : Equiv.Perm ι` and unit weights `w : ι → Kˣ`.

## Main results

* `PaperLib.Algebra.KTheory.QuillenFiniteField.exists_ne_zero_fixed_of_isPGroup_charP`: every
  representation of a finite `p`-group on a nontrivial vector space in characteristic `p` has a
  nonzero fixed vector.
* `PaperLib.Algebra.KTheory.QuillenFiniteField.sylow_le_ker_of_simple_isNilpotent_charP`: the
  Sylow `p`-subgroup of a finite nilpotent group acts trivially on every simple characteristic-`p`
  representation.
* `PaperLib.Algebra.KTheory.QuillenFiniteField.isMGroup_of_isNilpotent_isAlgClosed`:
  characteristic-free Taketa–Dade–Isaacs theorem for finite nilpotent groups over any algebraically
  closed field `K`.
* `PaperLib.Algebra.KTheory.QuillenFiniteField.polyBrauerSum_monomialMat` and
  `fdRepBrauerChar_indFDRep_ofLinearCharacter`: Brauer character of a monomial representation
  equals the complex induced character when the group order is invertible in `K`.
* `PaperLib.Algebra.KTheory.QuillenFiniteField.fdRepBrauerChar_mem_virtualCharacters_of_isNilpotent`
  : every finite-dimensional characteristic-`p` representation of a finite nilpotent group has a
  virtual complex Brauer character.
* `PaperLib.Algebra.KTheory.QuillenFiniteField.fdRepBrauerChar_eq_pFreePart`: invariance of
  `fdRepBrauerChar` under passing to the `p`-free part `TauCeti.pFreePart p g`.

## References

* R. Brauer, *On Artin's L-series with general group characters*, Annals of Mathematics 48 (1947),
  no. 2, 502–514.
* D. Quillen, *On the cohomology and K-theory of the general linear groups over a finite field*,
  Annals of Mathematics 96 (1972), no. 3, 552–586, §2.
* J.-P. Serre, *Linear Representations of Finite Groups*, Springer GTM 42 (1977), §§8.5, 10–11, 18.
-/

public section

open CategoryTheory Polynomial
open scoped BigOperators

universe u v

namespace PaperLib.Algebra.KTheory.QuillenFiniteField

/-! ### Characteristic-Free Nilpotent $M$-Group Theorem and Sylow-$p$ Vanishing -/

section CharFreeNilpotentMGroup

/-- Every representation of a finite `p`-group on a nontrivial vector space in characteristic `p`
admits a nonzero fixed vector. -/
theorem exists_ne_zero_fixed_of_isPGroup_charP {K : Type*} [Field K] {p : ℕ} [Fact p.Prime]
    [CharP K p] {P : Type*} [Group P] [Finite P] (hP : IsPGroup p P) {V : Type*}
    [AddCommGroup V] [Module K V] [Nontrivial V] (ρ : Representation K P V) :
    ∃ v : V, v ≠ 0 ∧ ∀ u : P, ρ u v = v := by
  obtain ⟨n, hn⟩ : ∃ n, Nat.card P = n := ⟨_, rfl⟩
  induction n using Nat.strong_induction_on generalizing P V with
  | _ n ih =>
    by_cases h1 : Nat.card P = 1
    · have : Subsingleton P := (Nat.card_eq_one_iff_unique.mp h1).1
      obtain ⟨v, hv⟩ := exists_ne (0 : V)
      exact ⟨v, hv, fun u ↦ by rw [Subsingleton.elim u 1, map_one]; rfl⟩
    · have hntP : Nontrivial P := by
        rw [← Finite.one_lt_card_iff_nontrivial]
        have hpos : 0 < Nat.card P := Nat.card_pos
        omega
      have hntZ : Nontrivial (Subgroup.center P) := hP.center_nontrivial
      have hpZ : IsPGroup p (Subgroup.center P) := hP.to_subgroup (Subgroup.center P)
      let _ : Fintype (Subgroup.center P) := Fintype.ofFinite _
      have hp_dvd : p ∣ Fintype.card (Subgroup.center P) := by
        rcases hpZ.exists_card_eq with ⟨k, hk⟩
        have hk0 : k ≠ 0 := by
          intro h0
          rw [h0, pow_zero] at hk
          exact (Finite.one_lt_card_iff_nontrivial.mpr hntZ).ne' hk
        rw [← Nat.card_eq_fintype_card, hk]
        exact dvd_pow_self p hk0
      obtain ⟨z, hz⟩ := exists_prime_orderOf_dvd_card (G := Subgroup.center P) p hp_dvd
      have hzZ : (z : P) ∈ Subgroup.center P := z.2
      have hzp : (z : P) ^ p = 1 := by
        have : z ^ p = 1 := by rw [← hz, pow_orderOf_eq_one]
        exact congrArg Subtype.val this
      let f : Module.End K V := ρ (z : P) - 1
      have hfp : f ^ p = 0 := by
        have hcomm : Commute (ρ (z : P)) (1 : Module.End K V) := Commute.one_right _
        have : CharP (Module.End K V) p :=
          charP_of_injective_algebraMap (algebraMap K (Module.End K V)).injective p
        have hsub : (ρ (z : P) - (1 : Module.End K V)) ^ p = ρ (z : P) ^ p - 1 ^ p :=
          sub_pow_char_of_commute (p := p) hcomm
        change (ρ (z : P) - 1) ^ p = 0
        rw [hsub, ← map_pow, hzp, map_one, one_pow, sub_self]
      have hker_ne : LinearMap.ker f ≠ ⊥ := by
        intro hbot
        have hinj : Function.Injective f := LinearMap.ker_eq_bot.mp hbot
        have hinjp : Function.Injective (f ^ p) := by
          have : (f ^ p : Module.End K V) = (f : V → V)^[p] := by
            ext v
            exact pow_apply_eq_iterate f p v
          exact this ▸ hinj.iterate p
        obtain ⟨v, hv⟩ := exists_ne (0 : V)
        apply hv
        exact hinjp (by rw [hfp, LinearMap.zero_apply, map_zero])
      let W := LinearMap.ker f
      have hntW : Nontrivial W := Submodule.nontrivial_iff_ne_bot.mpr hker_ne
      have hW_fix : ∀ w : W, ρ (z : P) w = w := fun w ↦
        sub_eq_zero.mp (LinearMap.mem_ker.mp w.2)
      have hW_inv : ∀ (u : P) (w : W), ρ u w ∈ W := by
        intro u w
        rw [LinearMap.mem_ker]
        change (ρ (z : P) - 1) (ρ u w) = 0
        rw [LinearMap.sub_apply, one_apply_eq_self, ← mul_apply_eq_comp, ← map_mul,
          ← Subgroup.mem_center_iff.mp hzZ u, map_mul, mul_apply_eq_comp, hW_fix w, sub_self]
      let N : Subgroup P := Subgroup.zpowers (z : P)
      have hNnorm : N.Normal := Subgroup.normal_of_le_center (Subgroup.zpowers_le.mpr hzZ)
      let ρW : Representation K P W :=
        { toFun := fun u ↦ (ρ u).restrict (fun w hw ↦ hW_inv u ⟨w, hw⟩)
          map_one' := by ext w; simp
          map_mul' := fun u₁ u₂ ↦ by ext w; simp [map_mul] }
      have hNker : N ≤ ρW.ker := by
        rw [Subgroup.zpowers_le, MonoidHom.mem_ker]
        ext w
        exact hW_fix w
      let ρQ : Representation K (P ⧸ N) W := QuotientGroup.lift N ρW hNker
      have hpQ : IsPGroup p (P ⧸ N) := hP.to_quotient N
      have hNcard : Nat.card N = p := by
        have hord : orderOf (z : P) = orderOf z := Subgroup.orderOf_coe z
        rw [Nat.card_zpowers, hord, hz]
      have hQlt : Nat.card (P ⧸ N) < n := by
        rw [← hn]
        have hlag : Nat.card P = Nat.card (P ⧸ N) * Nat.card N :=
          Subgroup.card_eq_card_quotient_mul_card_subgroup N
        rw [hNcard] at hlag
        have hpos : 0 < Nat.card (P ⧸ N) := Nat.card_pos
        have hp1 : 1 < p := (Fact.out : p.Prime).one_lt
        nlinarith
      obtain ⟨w, hw0, hwfix⟩ := ih (Nat.card (P ⧸ N)) hQlt hpQ ρQ rfl
      refine ⟨w.1, fun h0 ↦ hw0 (Subtype.ext h0), fun u ↦ ?_⟩
      have hu := hwfix (QuotientGroup.mk u)
      exact congrArg Subtype.val hu

/-- For a finite nilpotent group `G` and a field `K` of characteristic `p`, the unique Sylow
`p`-subgroup of `G` acts trivially on every simple `W : FDRep K G`. -/
theorem sylow_le_ker_of_simple_isNilpotent_charP {K : Type u} {G : Type v} [Field K] {p : ℕ}
    [Fact p.Prime] [CharP K p] [Group G] [Finite G] [Group.IsNilpotent G]
    (W : FDRep K G) [Simple W] (P : Sylow p G) :
    (P : Subgroup G) ≤ W.ρ.ker := by
  have hW := FDRep.isIrreducible_of_simple W
  have : Nontrivial W := hW.nontrivial
  have hPnorm : (P : Subgroup G).Normal := inferInstance
  let fixSub : Submodule K W :=
    { carrier := {w : W | ∀ u : P, W.ρ u w = w}
      add_mem' := fun {a b} ha hb u ↦ by rw [map_add, ha u, hb u]
      zero_mem' := fun u ↦ map_zero _
      smul_mem' := fun c {a} ha u ↦ by rw [map_smul, ha u] }
  let fixRep : Subrepresentation W.ρ :=
    { toSubmodule := fixSub
      apply_mem_toSubmodule := fun g {w} hw u ↦ by
        have hconj : g⁻¹ * (u : G) * g ∈ (P : Subgroup G) :=
          hPnorm.conj_mem' (u : G) u.2 g
        have h1 := hw ⟨g⁻¹ * (u : G) * g, hconj⟩
        change W.ρ (g⁻¹ * (u : G) * g) w = w at h1
        calc W.ρ (u : G) (W.ρ g w)
            = W.ρ (g * (g⁻¹ * (u : G) * g)) w := by
              rw [← mul_apply_eq_comp, ← map_mul]
              congr 2
              group
          _ = W.ρ g (W.ρ (g⁻¹ * (u : G) * g) w) := by rw [map_mul, mul_apply_eq_comp]
          _ = W.ρ g w := by rw [h1] }
  obtain ⟨v, hv0, hvfix⟩ := exists_ne_zero_fixed_of_isPGroup_charP P.isPGroup
    (W.ρ.comp (P : Subgroup G).subtype)
  have hne : fixRep ≠ ⊥ := by
    intro hbot
    have hvmem : v ∈ fixRep.toSubmodule := hvfix
    rw [hbot] at hvmem
    exact hv0 hvmem
  have htop : fixRep = ⊤ := (hW.eq_bot_or_eq_top fixRep).resolve_left hne
  intro u hu
  rw [MonoidHom.mem_ker]
  ext w
  have hwmem : w ∈ fixRep.toSubmodule := by rw [htop]; trivial
  exact hwmem ⟨u, hu⟩

/-- Linear independence of weight spaces for pairwise distinct characters `μ_i : A →* Kˣ`. -/
private theorem eq_zero_of_sum_weight_eq_zero {K A V ι : Type*} [Field K] [Group A]
    [AddCommGroup V] [Module K V] (ρ : Representation K A V)
    (s : Finset ι) (μ : ι → A →* Kˣ) (hμ : Set.InjOn μ s)
    (v : ι → V) (hv : ∀ i ∈ s, ∀ a : A, ρ a (v i) = (μ i a : K) • v i)
    (hsum : ∑ i ∈ s, v i = 0) : ∀ i ∈ s, v i = 0 := by
  classical
  induction s using Finset.strongInduction generalizing v with
  | H s ih =>
    intro i₀ hi₀
    by_contra hne
    by_cases hcard : s.card ≤ 1
    · have h1 := Finset.card_le_one.mp hcard
      have hs : s = {i₀} := by
        ext j
        simp only [Finset.mem_singleton]
        exact ⟨fun hj ↦ h1 j hj i₀ hi₀, fun hj ↦ hj ▸ hi₀⟩
      rw [hs, Finset.sum_singleton] at hsum
      exact hne hsum
    · have hgt : 1 < s.card := by omega
      obtain ⟨j₀, hj₀, hji⟩ := Finset.exists_mem_ne hgt i₀
      have hμne : μ j₀ ≠ μ i₀ := fun heq ↦ hji (hμ hj₀ hi₀ heq)
      obtain ⟨a, ha⟩ : ∃ a : A, (μ j₀ a : K) ≠ (μ i₀ a : K) := by
        by_contra hall
        push Not at hall
        exact hμne (MonoidHom.ext fun a ↦ Units.ext (hall a))
      let s' := s.erase j₀
      have hs'lt : s' ⊂ s := Finset.erase_ssubset hj₀
      let w : ι → V := fun i ↦ ((μ i a : K) - (μ j₀ a : K)) • v i
      have hw : ∀ i ∈ s', ∀ b : A, ρ b (w i) = (μ i b : K) • w i := fun i hi b ↦ by
        dsimp only [w]
        rw [map_smul, hv i (Finset.mem_of_mem_erase hi) b, smul_comm]
      have hwsum : ∑ i ∈ s', w i = 0 := by
        have hstep : ∑ i ∈ s, w i = ρ a (∑ i ∈ s, v i) - (μ j₀ a : K) • (∑ i ∈ s, v i) := by
          rw [map_sum, Finset.smul_sum, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun i hi ↦ ?_
          dsimp only [w]
          rw [hv i hi a, sub_smul]
        rw [hsum, map_zero, smul_zero, sub_self] at hstep
        have hwj : w j₀ = 0 := by simp [w]
        rw [← Finset.add_sum_erase s w hj₀, hwj, zero_add] at hstep
        exact hstep
      have hi₀' : i₀ ∈ s' := Finset.mem_erase.mpr ⟨hji.symm, hi₀⟩
      have hwi₀ : w i₀ = 0 := ih s' hs'lt (hμ.mono (Finset.erase_subset j₀ s)) w hw hwsum i₀ hi₀'
      have hcoeff : (μ i₀ a : K) - (μ j₀ a : K) ≠ 0 := sub_ne_zero.mpr ha.symm
      exact hne ((smul_eq_zero.mp hwi₀).resolve_left hcoeff)

/-- **Characteristic-free Taketa–Dade–Isaacs Theorem**: over ANY algebraically closed field `K`
(of zero or positive characteristic), every finite nilpotent group `G` is an $M$-group over `K`. -/
theorem isMGroup_of_isNilpotent_isAlgClosed {K : Type u} {G : Type v} [Field K] [IsAlgClosed K]
    [Group G] [Finite G] [Group.IsNilpotent G] : FDRep.IsMGroup K G := by
  classical
  obtain ⟨n, hn⟩ : ∃ n, Nat.card G = n := ⟨_, rfl⟩
  induction n using Nat.strong_induction_on generalizing G with
  | _ n ih =>
    intro W hSimpleW
    have hW := FDRep.isIrreducible_of_simple W
    have : Nontrivial W := hW.nontrivial
    by_cases hcomm : ∀ g h : G, Commute (W.ρ g) (W.ρ h)
    · choose c hc using fun g : G ↦
        hW.exists_forall_apply_eq_smul (W.ρ g) fun h w ↦
          congrArg (fun f : Module.End K W ↦ f w) (hcomm g h).eq
      obtain ⟨w₀, hw₀⟩ := exists_ne (0 : W)
      have hc1 : c 1 = 1 := by
        have h := hc 1 w₀
        rw [map_one, one_apply_eq_self] at h
        exact smul_left_injective K hw₀ (h.symm.trans (one_smul K w₀).symm)
      have hcmul : ∀ g h : G, c (g * h) = c g * c h := fun g h ↦ by
        have h1 := hc (g * h) w₀
        rw [map_mul, mul_apply_eq_comp, hc h w₀, map_smul, hc g w₀, smul_smul, mul_comm] at h1
        exact smul_left_injective K hw₀ h1.symm
      have hcne : ∀ g : G, c g ≠ 0 := fun g hg ↦ by
        have h1 : c (g * g⁻¹) = 0 := by rw [hcmul, hg, zero_mul]
        rw [mul_inv_cancel, hc1] at h1
        exact one_ne_zero h1
      let χ : G →* Kˣ :=
        { toFun := fun g ↦ Units.mk0 (c g) (hcne g)
          map_one' := Units.ext hc1
          map_mul' := fun g h ↦ Units.ext (hcmul g h) }
      let spanRep : Subrepresentation W.ρ :=
        { toSubmodule := Submodule.span K {w₀}
          apply_mem_toSubmodule := fun g {v} hv ↦ by
            rcases Submodule.mem_span_singleton.mp hv with ⟨a, rfl⟩
            rw [map_smul, hc g w₀, smul_smul]
            exact Submodule.smul_mem _ (a * c g) (Submodule.subset_span (Set.mem_singleton w₀)) }
      have hspan_top : spanRep = ⊤ :=
        (hW.eq_bot_or_eq_top spanRep).resolve_left fun hbot ↦ by
          have : w₀ ∈ spanRep.toSubmodule := Submodule.subset_span (Set.mem_singleton _)
          rw [hbot] at this
          exact hw₀ this
      let linEquiv : FDRep.of (Representation.ofLinearCharacter χ) ≃ₗ[K] W :=
        LinearEquiv.ofBijective
          { toFun := fun a : K ↦ a • w₀
            map_add' := fun a b ↦ add_smul a b w₀
            map_smul' := fun r a ↦ by simp [mul_smul] }
          ⟨fun a b hab ↦ smul_left_injective K hw₀ hab, fun w ↦ by
            have hw : w ∈ spanRep.toSubmodule := by rw [hspan_top]; trivial
            exact Submodule.mem_span_singleton.mp hw⟩
      have iso0 : FDRep.of (Representation.ofLinearCharacter χ) ≅ W :=
        linEquiv.toFDRepIso fun g a ↦ by
          have hL : linEquiv ((FDRep.of (Representation.ofLinearCharacter χ)).ρ g a) =
              (c g * a) • w₀ := by
            change (Representation.ofLinearCharacter χ g a) • w₀ = _
            rw [Representation.ofLinearCharacter_apply]
            rfl
          have hR : W.ρ g (linEquiv a) = (c g * a) • w₀ := by
            change W.ρ g (a • w₀) = _
            rw [map_smul, hc g w₀, smul_smul, mul_comm]
          rw [hL, hR]
      have iso : FDRep.ofLinearCharacter χ ≅ W :=
        eqToIso (FDRep.ofLinearCharacter_def χ) ≪≫ iso0
      exact (FDRep.isMonomial_ofLinearCharacter χ).of_iso iso
    · have hZ : Subgroup.upperCentralSeriesStep W.ρ.ker ≠ ⊤ := fun h ↦
        hcomm fun g h' ↦ W.ρ.commutatorElement_mem_ker_iff.mp <|
          (Subgroup.mem_upperCentralSeriesStep _ g).mp (h ▸ Subgroup.mem_top g) h'
      obtain ⟨x, hx, hxZ⟩ := IsConcreteLE.exists_of_lt (TauCeti.lt_upperCentralSeriesStep hZ)
      let A : Subgroup G := Subgroup.normalClosure ({x} : Set G)
      have hAnorm : A.Normal := Subgroup.normalClosure_normal
      have hA : ∀ a b : A, Commute (W.ρ a) (W.ρ b) := fun a b ↦
        W.ρ.commutatorElement_mem_ker_iff.mp <|
          TauCeti.commutator_normalClosure_singleton_le hx
            (Subgroup.commutator_mem_commutator a.2 b.2)
      obtain ⟨σ, hσ⟩ := Representation.exists_isAtom (W.ρ.comp A.subtype)
      let V : FDRep K A := FDRep.of σ.toRepresentation
      have hV : Representation.IsIrreducible V.ρ :=
        Representation.isIrreducible_toRepresentation_of_isAtom hσ
      have : Nontrivial V := hV.nontrivial
      choose c hc using fun a : A ↦
        hV.exists_forall_apply_eq_smul (V.ρ a) fun b w ↦
          Subtype.ext (congrArg (fun f : Module.End K W ↦ f w) (hA a b).eq)
      obtain ⟨v₀, hv₀⟩ := exists_ne (0 : V)
      have hc1 : c 1 = 1 := by
        have h := hc 1 v₀
        rw [map_one, one_apply_eq_self] at h
        exact smul_left_injective K hv₀ (h.symm.trans (one_smul K v₀).symm)
      have hcmul : ∀ a b : A, c (a * b) = c a * c b := fun a b ↦ by
        have h1 := hc (a * b) v₀
        rw [map_mul, mul_apply_eq_comp, hc b v₀, map_smul, hc a v₀, smul_smul, mul_comm] at h1
        exact smul_left_injective K hv₀ h1.symm
      have hcne : ∀ a : A, c a ≠ 0 := fun a ha ↦ by
        have h1 : c (a * a⁻¹) = 0 := by rw [hcmul, ha, zero_mul]
        rw [mul_inv_cancel, hc1] at h1
        exact one_ne_zero h1
      let lam : A →* Kˣ :=
        { toFun := fun a ↦ Units.mk0 (c a) (hcne a)
          map_one' := Units.ext hc1
          map_mul' := fun a b ↦ Units.ext (hcmul a b) }
      let T : Subgroup G :=
        { carrier := {g : G | ∀ a : A, lam ⟨g * (a : G) * g⁻¹, hAnorm.conj_mem a.1 a.2 g⟩ = lam a}
          mul_mem' := fun {g h} hg hh a ↦ by
            let ha : A := ⟨h * (a : G) * h⁻¹, hAnorm.conj_mem a.1 a.2 h⟩
            have h1 : (⟨g * h * (a : G) * (g * h)⁻¹, hAnorm.conj_mem a.1 a.2 (g * h)⟩ : A) =
                ⟨g * (ha : G) * g⁻¹, hAnorm.conj_mem ha.1 ha.2 g⟩ := by
              apply Subtype.ext
              change g * h * (a : G) * (g * h)⁻¹ = g * (h * (a : G) * h⁻¹) * g⁻¹
              group
            rw [h1, hg ha, hh a]
          one_mem' := fun a ↦ by congr 1; exact Subtype.ext (by group)
          inv_mem' := fun {g} hg a ↦ by
            have h1 := hg ⟨g⁻¹ * (a : G) * g, hAnorm.conj_mem' a.1 a.2 g⟩
            have h2 : g * (g⁻¹ * (a : G) * g) * g⁻¹ = (a : G) := by group
            have h3 : (⟨g * (g⁻¹ * (a : G) * g) * g⁻¹,
                hAnorm.conj_mem _ (hAnorm.conj_mem' a.1 a.2 g) g⟩ : A) = a := Subtype.ext h2
            rw [h3] at h1
            have h4 : (⟨g⁻¹ * (a : G) * g⁻¹⁻¹, hAnorm.conj_mem a.1 a.2 g⁻¹⟩ : A) =
                ⟨g⁻¹ * (a : G) * g, hAnorm.conj_mem' a.1 a.2 g⟩ := Subtype.ext (by group)
            rw [h4]
            exact h1.symm }
      let WlamSub : Submodule K W :=
        { carrier := {w : W | ∀ a : A, W.ρ a w = (lam a : K) • w}
          add_mem' := fun {u v} hu hv a ↦ by rw [map_add, hu a, hv a, smul_add]
          zero_mem' := fun a ↦ by rw [map_zero, smul_zero]
          smul_mem' := fun r {u} hu a ↦ by rw [map_smul, hu a, smul_comm] }
      have hv0_mem : (v₀ : W) ∈ WlamSub := fun a ↦ congrArg Subtype.val (hc a v₀)
      have hv0_ne : (v₀ : W) ≠ 0 := fun h ↦ hv₀ (Subtype.ext h)
      have hT_ne_top : T ≠ ⊤ := by
        intro htop
        let WlamRep : Subrepresentation W.ρ :=
          { toSubmodule := WlamSub
            apply_mem_toSubmodule := fun g {w} hw a ↦ by
              have hgT : g ∈ T := by rw [htop]; trivial
              have hinv : g⁻¹ ∈ T := T.inv_mem hgT
              have ha' := hw ⟨g⁻¹ * (a : G) * g, hAnorm.conj_mem' a.1 a.2 g⟩
              have hlam : lam ⟨g⁻¹ * (a : G) * g, hAnorm.conj_mem' a.1 a.2 g⟩ = lam a := by
                have := hinv a
                convert this using 2
                exact Subtype.ext (by group)
              calc W.ρ (a : G) (W.ρ g w)
                  = W.ρ g (W.ρ (g⁻¹ * (a : G) * g) w) := by
                    rw [← mul_apply_eq_comp, ← map_mul, ← mul_apply_eq_comp, ← map_mul]
                    congr 2; group
                _ = W.ρ g ((lam a : K) • w) := by rw [ha', hlam]
                _ = (lam a : K) • W.ρ g w := map_smul _ _ _ }
        have hWlam_top : WlamRep = ⊤ :=
          (hW.eq_bot_or_eq_top WlamRep).resolve_left fun hbot ↦ by
            have : (v₀ : W) ∈ WlamRep.toSubmodule := hv0_mem
            rw [hbot] at this
            exact hv0_ne this
        have hxA : x ∈ A := Subgroup.subset_normalClosure rfl
        apply hxZ
        intro g
        rw [W.ρ.commutatorElement_mem_ker_iff]
        apply LinearMap.ext
        intro w
        have hw1 : w ∈ WlamRep.toSubmodule := by rw [hWlam_top]; trivial
        have hw2 : W.ρ g w ∈ WlamRep.toSubmodule := by rw [hWlam_top]; trivial
        change W.ρ x (W.ρ g w) = W.ρ g (W.ρ x w)
        rw [hw2 ⟨x, hxA⟩, hw1 ⟨x, hxA⟩, map_smul]
      let WlamRepT : Representation K T WlamSub :=
        { toFun := fun t ↦ (W.ρ (t : G)).restrict fun w hw a ↦ by
            have hinv : (t : G)⁻¹ ∈ T := T.inv_mem t.2
            have ha' := hw ⟨(t : G)⁻¹ * (a : G) * (t : G), hAnorm.conj_mem' a.1 a.2 (t : G)⟩
            have hlam : lam ⟨(t : G)⁻¹ * (a : G) * (t : G), hAnorm.conj_mem' a.1 a.2 (t : G)⟩ =
                lam a := by
              have := hinv a
              convert this using 2
              exact Subtype.ext (by group)
            calc W.ρ (a : G) (W.ρ (t : G) w)
                = W.ρ (t : G) (W.ρ ((t : G)⁻¹ * (a : G) * (t : G)) w) := by
                  rw [← mul_apply_eq_comp, ← map_mul, ← mul_apply_eq_comp, ← map_mul]
                  congr 2; group
              _ = W.ρ (t : G) ((lam a : K) • w) := by rw [ha', hlam]
              _ = (lam a : K) • W.ρ (t : G) w := map_smul _ _ _
          map_one' := by ext w; simp
          map_mul' := fun t₁ t₂ ↦ by ext w; simp [map_mul] }
      let WlamFD : FDRep K T := FDRep.of WlamRepT
      let _ : Fintype (Quotient (QuotientGroup.rightRel T)) := Fintype.ofFinite _
      let Ψ : (Quotient (QuotientGroup.rightRel T) → WlamFD) →ₗ[K] W :=
        { toFun := fun f ↦ ∑ q : Quotient (QuotientGroup.rightRel T), W.ρ q.out⁻¹ (f q).1
          map_add' := fun f₁ f₂ ↦ by
            change ∑ q, W.ρ q.out⁻¹ ((f₁ q).1 + (f₂ q).1) =
              (∑ q, W.ρ q.out⁻¹ (f₁ q).1) + ∑ q, W.ρ q.out⁻¹ (f₂ q).1
            simp only [map_add, Finset.sum_add_distrib]
          map_smul' := fun r f ↦ by
            change ∑ q, W.ρ q.out⁻¹ (r • (f q).1) = r • ∑ q, W.ρ q.out⁻¹ (f q).1
            simp only [map_smul, Finset.smul_sum] }
      have hΨ_inj : Function.Injective Ψ := by
        rw [injective_iff_map_eq_zero]
        intro f hf
        let μ : Quotient (QuotientGroup.rightRel T) → A →* Kˣ := fun q ↦
          { toFun := fun a ↦ lam ⟨q.out * (a : G) * q.out⁻¹, hAnorm.conj_mem a.1 a.2 q.out⟩
            map_one' := by
              have h1 : (⟨q.out * (1 : G) * q.out⁻¹, hAnorm.conj_mem 1 A.one_mem q.out⟩ : A) =
                  1 := Subtype.ext (by change q.out * 1 * q.out⁻¹ = 1; group)
              change lam ⟨q.out * (1 : G) * q.out⁻¹, _⟩ = 1
              rw [h1, map_one]
            map_mul' := fun a b ↦ by
              have h1 : (⟨q.out * ((a : G) * (b : G)) * q.out⁻¹,
                  hAnorm.conj_mem _ (A.mul_mem a.2 b.2) q.out⟩ : A) =
                  ⟨q.out * (a : G) * q.out⁻¹, hAnorm.conj_mem a.1 a.2 q.out⟩ *
                  ⟨q.out * (b : G) * q.out⁻¹, hAnorm.conj_mem b.1 b.2 q.out⟩ :=
                Subtype.ext (by
                  change q.out * ((a : G) * (b : G)) * q.out⁻¹ =
                    (q.out * (a : G) * q.out⁻¹) * (q.out * (b : G) * q.out⁻¹)
                  group)
              change lam ⟨q.out * ((a : G) * (b : G)) * q.out⁻¹, _⟩ = _
              rw [h1, map_mul] }
        have hμ_inj : Set.InjOn μ (Finset.univ : Finset (Quotient (QuotientGroup.rightRel T))) := by
          intro q₁ _ q₂ _ hqeq
          have hmemT : q₁.out * q₂.out⁻¹ ∈ T := fun a ↦ by
            have h1 := congrArg (fun φ : A →* Kˣ ↦ φ ⟨q₂.out⁻¹ * (a : G) * q₂.out,
              hAnorm.conj_mem' a.1 a.2 q₂.out⟩) hqeq
            have hl : (⟨(q₁.out * q₂.out⁻¹) * (a : G) * (q₁.out * q₂.out⁻¹)⁻¹,
                hAnorm.conj_mem a.1 a.2 (q₁.out * q₂.out⁻¹)⟩ : A) =
                ⟨q₁.out * (q₂.out⁻¹ * (a : G) * q₂.out) * q₁.out⁻¹,
                hAnorm.conj_mem _ (hAnorm.conj_mem' a.1 a.2 q₂.out) q₁.out⟩ :=
              Subtype.ext (by group)
            have hr : (⟨q₂.out * (q₂.out⁻¹ * (a : G) * q₂.out) * q₂.out⁻¹,
                hAnorm.conj_mem _ (hAnorm.conj_mem' a.1 a.2 q₂.out) q₂.out⟩ : A) = a :=
              Subtype.ext (by group)
            change lam ⟨q₁.out * (q₂.out⁻¹ * (a : G) * q₂.out) * q₁.out⁻¹, _⟩ =
              lam ⟨q₂.out * (q₂.out⁻¹ * (a : G) * q₂.out) * q₂.out⁻¹, _⟩ at h1
            rw [hl, h1, hr]
          have hrel : (QuotientGroup.rightRel T) q₁.out q₂.out := by
            rw [QuotientGroup.rightRel_apply]
            simpa [mul_assoc] using T.inv_mem hmemT
          exact (Quotient.out_eq' q₁).symm.trans
            ((Quotient.sound' hrel).trans (Quotient.out_eq' q₂))
        have hv : ∀ q ∈ (Finset.univ : Finset (Quotient (QuotientGroup.rightRel T))),
            ∀ a : A, W.ρ (a : G) (W.ρ q.out⁻¹ (f q).1) = (μ q a : K) • (W.ρ q.out⁻¹ (f q).1) := by
          intro q _ a
          have hfq : W.ρ (q.out * (a : G) * q.out⁻¹) (f q).1 = (μ q a : K) • (f q).1 :=
            (f q).2 ⟨q.out * (a : G) * q.out⁻¹, hAnorm.conj_mem a.1 a.2 q.out⟩
          calc W.ρ (a : G) (W.ρ q.out⁻¹ (f q).1)
              = W.ρ q.out⁻¹ (W.ρ (q.out * (a : G) * q.out⁻¹) (f q).1) := by
                rw [← mul_apply_eq_comp, ← map_mul, ← mul_apply_eq_comp, ← map_mul]
                congr 2; group
            _ = W.ρ q.out⁻¹ ((μ q a : K) • (f q).1) := by rw [hfq]
            _ = (μ q a : K) • W.ρ q.out⁻¹ (f q).1 := map_smul _ _ _
        have hall := eq_zero_of_sum_weight_eq_zero (W.ρ.comp A.subtype) Finset.univ μ hμ_inj
          (fun q ↦ W.ρ q.out⁻¹ (f q).1) hv hf
        funext q
        have hq0 := hall q (Finset.mem_univ q)
        have hfq0 : (f q).1 = 0 := by
          have := congrArg (W.ρ q.out) hq0
          rw [← mul_apply_eq_comp, ← map_mul, mul_inv_cancel, map_one, one_apply_eq_self,
            map_zero] at this
          exact this
        exact Subtype.ext hfq0
      let eCoind := FDRep.indFDRepEquivCoind WlamFD
      let ePi := TauCeti.Rep.coindSubtypeEquivPi ((forget₂ (FDRep K T) (Rep K T)).obj WlamFD)
      let eAll : TauCeti.indFDRep WlamFD ≃ₗ[K] (Quotient (QuotientGroup.rightRel T) → WlamFD) :=
        eCoind.toLinearEquiv.trans ePi
      let Φ : TauCeti.indFDRep WlamFD →ₗ[K] W := Ψ.comp eAll.toLinearMap
      have hΦ_intertw : ∀ (g : G) (y : TauCeti.indFDRep WlamFD),
          Φ ((TauCeti.indFDRep WlamFD).ρ g y) = W.ρ g (Φ y) := by
        intro g y
        have h1 : eAll ((TauCeti.indFDRep WlamFD).ρ g y) =
            fun q ↦ WlamFD.ρ (TauCeti.Rep.rightCosetFactor (S := T) (q.out * g))
              (eAll y (Quotient.mk'' (q.out * g))) := by
          funext q
          have hi : eCoind.toLinearEquiv ((TauCeti.indFDRep WlamFD).ρ g y) =
              Representation.coind T.subtype
                ((forget₂ (FDRep K T) (Rep K T)).obj WlamFD).ρ g (eCoind.toLinearEquiv y) :=
            Representation.IntertwiningMap.isIntertwining _ _ eCoind.toIntertwiningMap g y
          change ePi (eCoind.toLinearEquiv ((TauCeti.indFDRep WlamFD).ρ g y)) q = _
          rw [hi]
          exact TauCeti.Rep.coindSubtypeEquivPi_ρ_apply
            ((forget₂ (FDRep K T) (Rep K T)).obj WlamFD) g (eCoind.toLinearEquiv y) q
        change Ψ (eAll ((TauCeti.indFDRep WlamFD).ρ g y)) = W.ρ g (Ψ (eAll y))
        rw [h1]
        simp only [Ψ, LinearMap.coe_mk, AddHom.coe_mk, map_sum]
        let π : Quotient (QuotientGroup.rightRel T) ≃ Quotient (QuotientGroup.rightRel T) :=
          { toFun := fun q ↦ Quotient.mk'' (q.out * g)
            invFun := fun q ↦ Quotient.mk'' (q.out * g⁻¹)
            left_inv := fun q ↦ by
              have hrel : (QuotientGroup.rightRel T)
                  ((Quotient.mk'' (q.out * g) : Quotient (QuotientGroup.rightRel T)).out * g⁻¹)
                  q.out := by
                have hq := Quotient.exact' (Quotient.out_eq'
                  (Quotient.mk'' (q.out * g) : Quotient (QuotientGroup.rightRel T)))
                rw [QuotientGroup.rightRel_apply] at hq ⊢
                simpa [mul_assoc] using hq
              exact (Quotient.sound' hrel).trans (Quotient.out_eq' q)
            right_inv := fun q ↦ by
              have hrel : (QuotientGroup.rightRel T)
                  ((Quotient.mk'' (q.out * g⁻¹) : Quotient (QuotientGroup.rightRel T)).out * g)
                  q.out := by
                have hq := Quotient.exact' (Quotient.out_eq'
                  (Quotient.mk'' (q.out * g⁻¹) : Quotient (QuotientGroup.rightRel T)))
                rw [QuotientGroup.rightRel_apply] at hq ⊢
                simpa [mul_assoc] using hq
              exact (Quotient.sound' hrel).trans (Quotient.out_eq' q) }
        conv_rhs => rw [← Equiv.sum_comp π]
        refine Finset.sum_congr rfl fun q _ ↦ ?_
        have hfac : q.out⁻¹ * (TauCeti.Rep.rightCosetFactor (S := T) (q.out * g) : G) =
            g * (π q).out⁻¹ := by
          have hm : (TauCeti.Rep.rightCosetFactor (S := T) (q.out * g) : G) * (π q).out =
              q.out * g := TauCeti.Rep.rightCosetFactor_mul_out (S := T) (q.out * g)
          calc q.out⁻¹ * (TauCeti.Rep.rightCosetFactor (S := T) (q.out * g) : G)
              = q.out⁻¹ * ((TauCeti.Rep.rightCosetFactor (S := T) (q.out * g) : G) *
                  (π q).out) * (π q).out⁻¹ := by group
            _ = q.out⁻¹ * (q.out * g) * (π q).out⁻¹ := by rw [hm]
            _ = g * (π q).out⁻¹ := by group
        have hact : (WlamFD.ρ (TauCeti.Rep.rightCosetFactor (S := T) (q.out * g))
            (eAll y (π q))).1 = W.ρ (TauCeti.Rep.rightCosetFactor (S := T) (q.out * g) : G)
              (eAll y (π q)).1 := rfl
        rw [show (Quotient.mk'' (q.out * g) : Quotient (QuotientGroup.rightRel T)) = π q from rfl,
          hact, ← mul_apply_eq_comp, ← map_mul, hfac, map_mul, mul_apply_eq_comp]
      have hΦ_inj : Function.Injective Φ := hΨ_inj.comp eAll.injective
      let rangeRep : Subrepresentation W.ρ :=
        { toSubmodule := LinearMap.range Φ
          apply_mem_toSubmodule := fun g {w} hw ↦ by
            rcases hw with ⟨y, rfl⟩
            exact ⟨(TauCeti.indFDRep WlamFD).ρ g y, hΦ_intertw g y⟩ }
      have hrange_ne : rangeRep ≠ ⊥ := by
        intro hbot
        let q1 : Quotient (QuotientGroup.rightRel T) := Quotient.mk'' (1 : G)
        have hq1_mem : q1.out ∈ T := by
          have h := Quotient.exact' (Quotient.out_eq' q1)
          rw [QuotientGroup.rightRel_apply] at h
          simpa using T.inv_mem h
        let f0 : Quotient (QuotientGroup.rightRel T) → WlamFD :=
          Pi.single q1 (WlamFD.ρ ⟨q1.out, hq1_mem⟩ ⟨(v₀ : W), hv0_mem⟩)
        have hΨf0 : Ψ f0 = (v₀ : W) := by
          simp only [Ψ, LinearMap.coe_mk, AddHom.coe_mk, f0]
          rw [Finset.sum_eq_single q1]
          · simp only [Pi.single_eq_same]
            change W.ρ q1.out⁻¹ (W.ρ q1.out (v₀ : W)) = (v₀ : W)
            rw [← mul_apply_eq_comp, ← map_mul, inv_mul_cancel, map_one, one_apply_eq_self]
          · intro q _ hne
            simp [Pi.single_eq_of_ne hne]
          · intro h; exact (h (Finset.mem_univ q1)).elim
        have hvmem : (v₀ : W) ∈ rangeRep.toSubmodule :=
          ⟨eAll.symm f0, by simp [Φ, hΨf0]⟩
        rw [hbot] at hvmem
        exact hv0_ne hvmem
      have hrange_top : rangeRep = ⊤ := (hW.eq_bot_or_eq_top rangeRep).resolve_left hrange_ne
      have hΦ_surj : Function.Surjective Φ := fun w ↦ by
        have hw : w ∈ rangeRep.toSubmodule := by rw [hrange_top]; trivial
        exact hw
      let isoInd : TauCeti.indFDRep WlamFD ≅ W :=
        (LinearEquiv.ofBijective Φ ⟨hΦ_inj, hΦ_surj⟩).toFDRepIso fun g y ↦ hΦ_intertw g y
      have hSimpleWlam : Simple WlamFD := by
        rw [FDRep.simple_iff_isIrreducible]
        have hne_bot_top : (⊥ : Subrepresentation WlamFD.ρ) ≠ ⊤ := fun h ↦ by
          have hmem : (⟨(v₀ : W), hv0_mem⟩ : WlamFD) ∈
              (⊥ : Subrepresentation WlamFD.ρ).toSubmodule := by
            rw [h]; trivial
          exact hv0_ne (congrArg Subtype.val hmem)
        have : Nontrivial (Subrepresentation WlamFD.ρ) := ⟨⟨⊥, ⊤, hne_bot_top⟩⟩
        refine ⟨fun U ↦ ?_⟩
        by_cases hUbot : U = ⊥
        · exact Or.inl hUbot
        · right
          obtain ⟨u₀, hu₀U, hu₀0⟩ : ∃ u : WlamFD, u ∈ U.toSubmodule ∧ u ≠ 0 := by
            have hne : U.toSubmodule ≠ ⊥ := fun h ↦
              hUbot (Subrepresentation.toSubmodule_injective h)
            exact Submodule.exists_mem_ne_zero_of_ne_bot hne
          let subU : Submodule K (Quotient (QuotientGroup.rightRel T) → WlamFD) :=
            { carrier := {f | ∀ q, f q ∈ U.toSubmodule}
              add_mem' := fun ha hb q ↦ U.toSubmodule.add_mem (ha q) (hb q)
              zero_mem' := fun _ ↦ U.toSubmodule.zero_mem
              smul_mem' := fun r _ ha q ↦ U.toSubmodule.smul_mem r (ha q) }
          let imgU : Subrepresentation W.ρ :=
            { toSubmodule := Submodule.map Ψ subU
              apply_mem_toSubmodule := fun g {w} hw ↦ by
                rcases hw with ⟨f, hf, rfl⟩
                refine ⟨eAll ((TauCeti.indFDRep WlamFD).ρ g (eAll.symm f)), ?_, ?_⟩
                · intro q
                  have h1 : eAll ((TauCeti.indFDRep WlamFD).ρ g (eAll.symm f)) q =
                      WlamFD.ρ (TauCeti.Rep.rightCosetFactor (S := T) (q.out * g))
                        (f (Quotient.mk'' (q.out * g))) := by
                    have hi : eCoind.toLinearEquiv
                        ((TauCeti.indFDRep WlamFD).ρ g (eAll.symm f)) =
                        Representation.coind T.subtype
                          ((forget₂ (FDRep K T) (Rep K T)).obj WlamFD).ρ g
                          (eCoind.toLinearEquiv (eAll.symm f)) :=
                      Representation.IntertwiningMap.isIntertwining _ _
                        eCoind.toIntertwiningMap g (eAll.symm f)
                    change ePi (eCoind.toLinearEquiv
                      ((TauCeti.indFDRep WlamFD).ρ g (eAll.symm f))) q = _
                    rw [hi, TauCeti.Rep.coindSubtypeEquivPi_ρ_apply]
                    have heq : ePi (eCoind.toLinearEquiv (eAll.symm f)) = f :=
                      eAll.apply_symm_apply f
                    rw [heq]
                    rfl
                  rw [h1]
                  exact U.apply_mem_toSubmodule _ (hf _)
                · have h := hΦ_intertw g (eAll.symm f)
                  simpa [Φ] using h }
          have himg_ne : imgU ≠ ⊥ := by
            intro hbot
            let q1 : Quotient (QuotientGroup.rightRel T) := Quotient.mk'' (1 : G)
            let f0 : Quotient (QuotientGroup.rightRel T) → WlamFD := Pi.single q1 u₀
            have hf0 : f0 ∈ subU := fun q ↦ by
              by_cases hq : q = q1
              · subst hq; simpa [f0] using hu₀U
              · simp [f0, Pi.single_eq_of_ne hq]
            have hmem : Ψ f0 ∈ imgU.toSubmodule := ⟨f0, hf0, rfl⟩
            rw [hbot] at hmem
            have hf0_zero : f0 = 0 := hΨ_inj (hmem.trans (map_zero Ψ).symm)
            have : u₀ = 0 := by
              have := congrFun hf0_zero q1
              simpa [f0] using this
            exact hu₀0 this
          have himg_top : imgU = ⊤ := (hW.eq_bot_or_eq_top imgU).resolve_left himg_ne
          apply Subrepresentation.toSubmodule_injective
          change U.toSubmodule = ⊤
          rw [eq_top_iff]
          intro w _
          let q1 : Quotient (QuotientGroup.rightRel T) := Quotient.mk'' (1 : G)
          have hmem : Ψ (Pi.single q1 w) ∈ imgU.toSubmodule := by rw [himg_top]; trivial
          rcases hmem with ⟨f, hf, hfeq⟩
          have hf_eq : f = Pi.single q1 w := hΨ_inj hfeq
          have hq1 := hf q1
          rw [hf_eq, Pi.single_eq_same] at hq1
          exact hq1
      have hcardT : Nat.card T < n := by
        rw [← hn]
        exact (Subgroup.card_lt_of_lt (lt_top_iff_ne_top.mpr hT_ne_top)).trans_eq Subgroup.card_top
      have hmonWlam : WlamFD.IsMonomial := ih (Nat.card T) hcardT rfl WlamFD hSimpleWlam
      exact hmonWlam.indFDRep.of_iso isoInd

end CharFreeNilpotentMGroup

/-! ### Monomial Matrix Characteristic Polynomial and Induced Brauer Characters -/

section MonomialBrauerChar

variable {K : Type*} [Field K]

/-- A monomial matrix with row permutation `τ : Equiv.Perm ι` and nonzero weights `w : ι → Kˣ`,
acting on column vectors by `(M *ᵥ x) i = w i * x (τ i)`. -/
def monomialMat {ι : Type*} [DecidableEq ι] (τ : Equiv.Perm ι) (w : ι → Kˣ) : Matrix ι ι K :=
  fun i j ↦ if j = τ i then (w i : K) else 0

private theorem sign_addRight_zmod {d : ℕ} [NeZero d] (hd : 2 ≤ d) :
    Equiv.Perm.sign (Equiv.addRight (1 : ZMod d)) = (-1 : ℤˣ) ^ (d - 1) := by
  let rot : Equiv.Perm (ZMod d) := Equiv.addRight (1 : ZMod d)
  have hne : ∀ x : ZMod d, rot x ≠ x := fun x hx ↦ by
    have h1 : (1 : ZMod d) = 0 := add_left_cancel (hx.trans (add_zero x).symm)
    have : Nontrivial (ZMod d) := ZMod.nontrivial_iff.mpr (by omega)
    exact one_ne_zero h1
  have hcyc : rot.IsCycle := by
    refine ⟨0, hne 0, fun y _ ↦ ?_⟩
    refine ⟨(y.val : ℤ), ?_⟩
    have hpow : ∀ k : ℕ, (rot ^ k) 0 = (k : ZMod d) := by
      intro k
      induction k with
      | zero => simp
      | succ k ihk =>
        rw [pow_succ', Equiv.Perm.mul_apply, ihk]
        simp [rot]
    rw [zpow_natCast, hpow, ZMod.natCast_zmod_val]
  have hsupp : rot.support = Finset.univ := by
    ext x
    simp [Equiv.Perm.mem_support, hne x]
  rw [hcyc.sign, hsupp, Finset.card_univ, ZMod.card]
  have hpow : (-(-1 : ℤˣ) ^ d) = (-1 : ℤˣ) ^ (d - 1) := by
    have hd1 : d = (d - 1) + 1 := by omega
    conv_lhs => rw [hd1]
    rw [pow_succ]
    simp
  exact hpow

private theorem charpoly_monomialMat_zmodShift {d : ℕ} [NeZero d] (u : ZMod d → Kˣ) :
    (monomialMat (Equiv.addRight (1 : ZMod d)) u).charpoly =
      X ^ d - C (∏ i : ZMod d, (u i : K)) := by
  classical
  let rot : Equiv.Perm (ZMod d) := Equiv.addRight (1 : ZMod d)
  by_cases hd1 : d = 1
  · subst hd1
    have hrot : rot = 1 := Subsingleton.elim _ _
    have hM : monomialMat rot u = Matrix.diagonal (fun i : ZMod 1 ↦ (u i : K)) := by
      ext i j
      rw [Subsingleton.elim i 0, Subsingleton.elim j 0]
      simp [monomialMat, hrot]
    rw [hM, Matrix.charpoly_diagonal, Fintype.prod_unique, Fintype.prod_unique, pow_one]
  · have hd2 : 2 ≤ d := by
      have h0 : d ≠ 0 := NeZero.ne d
      omega
    have hne : ∀ i : ZMod d, rot i ≠ i := fun i hi ↦ by
      have h1 : (1 : ZMod d) = 0 := add_left_cancel (hi.trans (add_zero i).symm)
      have : Nontrivial (ZMod d) := ZMod.nontrivial_iff.mpr (by omega)
      exact one_ne_zero h1
    let A : Matrix (ZMod d) (ZMod d) (Polynomial K) := (monomialMat rot u).charmatrix
    have hA_apply : ∀ i j : ZMod d, A i j =
        (if i = j then X else 0) - (if j = rot i then C (u i : K) else 0) := by
      intro i j
      simp only [A, Matrix.charmatrix, Matrix.sub_apply, Matrix.scalar_apply,
        Matrix.diagonal_apply, RingHom.mapMatrix_apply, Matrix.map_apply, monomialMat]
      split_ifs <;> simp
    have hdet : A.det = ∑ π : Equiv.Perm (ZMod d),
        Equiv.Perm.sign π • ∏ i : ZMod d, A i (π i) := by
      rw [← Matrix.det_transpose, Matrix.det_apply]
      simp [Matrix.transpose_apply]
    have hsupp : ∀ π : Equiv.Perm (ZMod d),
        (∏ i : ZMod d, A i (π i)) ≠ 0 → π = 1 ∨ π = rot := by
      intro π hπ
      have hrow : ∀ i : ZMod d, π i = i ∨ π i = rot i := by
        intro i
        have hi0 : A i (π i) ≠ 0 := fun h0 ↦ hπ (Finset.prod_eq_zero (Finset.mem_univ i) h0)
        by_contra hneither
        push Not at hneither
        apply hi0
        rw [hA_apply, ite_eq_right hneither.1.symm, ite_eq_right hneither.2, sub_self]
      by_cases hex : ∃ i : ZMod d, π i = i
      · left
        rcases hex with ⟨i₀, hi₀⟩
        have hstep : ∀ i : ZMod d, π (i + 1) = i + 1 → π i = i := by
          intro i hnext
          rcases hrow i with h | h
          · exact h
          · exfalso
            have heq : π i = π (i + 1) := h.trans hnext.symm
            exact hne i (π.injective heq).symm
        have hall : ∀ k : ℕ, π (i₀ - k) = i₀ - k := by
          intro k
          induction k with
          | zero => simpa using hi₀
          | succ k ihk =>
            apply hstep
            have hadd : i₀ - ((k + 1 : ℕ) : ZMod d) + 1 = i₀ - (k : ZMod d) := by
              push_cast; ring
            rw [hadd]
            exact ihk
        ext j
        have hj : i₀ - ((i₀ - j).val : ZMod d) = j := by
          rw [ZMod.natCast_zmod_val]
          ring
        rw [← hj]
        exact hall (i₀ - j).val
      · right
        push Not at hex
        ext i
        exact (hrow i).resolve_left (hex i)
    have hrot_ne1 : rot ≠ 1 := fun h ↦ hne 0 (by rw [h]; rfl)
    rw [Matrix.charpoly, show (monomialMat rot u).charmatrix = A from rfl, hdet]
    rw [Finset.sum_eq_add 1 rot hrot_ne1.symm]
    · have hterm1 : Equiv.Perm.sign (1 : Equiv.Perm (ZMod d)) •
          ∏ i : ZMod d, A i ((1 : Equiv.Perm (ZMod d)) i) = X ^ d := by
        simp only [map_one, one_smul, Equiv.Perm.coe_one, id_eq]
        have hprod : ∏ i : ZMod d, A i i = ∏ _i : ZMod d, (X : Polynomial K) := by
          refine Finset.prod_congr rfl fun i _ ↦ ?_
          rw [hA_apply, ite_eq_left rfl, ite_eq_right (hne i).symm, sub_zero]
        rw [hprod, Finset.prod_const, Finset.card_univ, ZMod.card]
      have hterm2 : Equiv.Perm.sign rot • ∏ i : ZMod d, A i (rot i) =
          - C (∏ i : ZMod d, (u i : K)) := by
        have hprod : ∏ i : ZMod d, A i (rot i) =
            (-1 : Polynomial K) ^ d * C (∏ i : ZMod d, (u i : K)) := by
          have h1 : ∏ i : ZMod d, A i (rot i) =
              ∏ i : ZMod d, (-1 : Polynomial K) * C (u i : K) := by
            refine Finset.prod_congr rfl fun i _ ↦ ?_
            rw [hA_apply, ite_eq_right (hne i).symm, ite_eq_left rfl, zero_sub]
            ring
          rw [h1, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, ZMod.card, map_prod]
        rw [hprod, sign_addRight_zmod hd2]
        have hodd : ((-1 : ℤ) ^ (d - 1)) • ((-1 : Polynomial K) ^ d *
            C (∏ i : ZMod d, (u i : K))) = - C (∏ i : ZMod d, (u i : K)) := by
          rw [zsmul_eq_mul]
          push_cast
          rw [← mul_assoc, ← pow_add]
          have h2d : d - 1 + d = 2 * (d - 1) + 1 := by omega
          rw [h2d, pow_succ, pow_mul]
          norm_num
        have hcast : (((-1 : ℤˣ) ^ (d - 1) : ℤˣ) : ℤ) = (-1 : ℤ) ^ (d - 1) := by simp
        rw [Units.smul_def, hcast]
        exact hodd
      rw [hterm1, hterm2, sub_eq_add_neg]
    · intro π _ ⟨hπ1, hπ2⟩
      have h0 : ∏ i : ZMod d, A i (π i) = 0 := by
        by_contra hne0
        rcases hsupp π hne0 with rfl | rfl
        · exact hπ1 rfl
        · exact hπ2 rfl
      rw [h0, smul_zero]
    · exact fun h ↦ (h (Finset.mem_univ 1)).elim
    · exact fun h ↦ (h (Finset.mem_univ rot)).elim

/-- The Brauer eigenvalue sum of a monomial matrix whose permutation order is invertible in `K`
equals the sum of `σ(w i)` over the fixed points of `τ`. -/
theorem polyBrauerSum_monomialMat [IsAlgClosed K] {σ : Kˣ →* ℂˣ} (hσ : Function.Injective σ)
    {ι : Type*} [Fintype ι] [DecidableEq ι] (τ : Equiv.Perm ι) (w : ι → Kˣ)
    (hord : ((orderOf τ : ℕ) : K) ≠ 0) :
    polyBrauerSum σ (monomialMat τ w).charpoly =
      ∑ i : ι, if τ i = i then (σ (w i) : ℂ) else 0 := by
  classical
  obtain ⟨n, hn⟩ : ∃ n, Fintype.card ι = n := ⟨_, rfl⟩
  induction n using Nat.strong_induction_on generalizing ι with
  | _ n ih =>
    by_cases h0 : IsEmpty ι
    · simp [Matrix.charpoly, Matrix.det_isEmpty]
    · rw [not_isEmpty_iff] at h0
      obtain ⟨x₀⟩ := h0
      have hiter_eq : ∀ k : ℕ, (τ ^ k) x₀ = (τ : ι → ι)^[k] x₀ := fun k ↦ by
        induction k with
        | zero => rfl
        | succ k ihk =>
          rw [pow_succ', Equiv.Perm.mul_apply, ihk, Function.iterate_succ_apply']
      let d : ℕ := Function.minimalPeriod τ x₀
      have hd_pos : 0 < d := by
        refine Function.minimalPeriod_pos_of_mem_periodicPts ?_
        refine Function.mem_periodicPts.mpr ⟨orderOf τ, orderOf_pos τ, ?_⟩
        rw [Function.IsPeriodicPt, Function.IsFixedPt, ← hiter_eq, pow_orderOf_eq_one]
        rfl
      have : NeZero d := ⟨hd_pos.ne'⟩
      have hd_dvd : d ∣ orderOf τ := by
        have hper : Function.IsPeriodicPt τ (orderOf τ) x₀ := by
          rw [Function.IsPeriodicPt, Function.IsFixedPt, ← hiter_eq, pow_orderOf_eq_one]
          rfl
        exact Function.IsPeriodicPt.minimalPeriod_dvd hper
      have hdK : (d : K) ≠ 0 := by
        intro hd0
        rcases hd_dvd with ⟨c, hc⟩
        apply hord
        rw [hc, Nat.cast_mul, hd0, zero_mul]
      let orb : Finset ι := (Finset.univ : Finset (ZMod d)).image fun j : ZMod d ↦ (τ ^ j.val) x₀
      have hshift : ∀ j : ZMod d, τ ((τ ^ j.val) x₀) = (τ ^ (j + 1).val) x₀ := by
        intro j
        rw [hiter_eq, ← Function.iterate_succ_apply' τ j.val x₀, hiter_eq]
        have hval : (j + 1).val = (j.val + 1) % d := by
          by_cases hd1 : d = 1
          · have hlt : (j + 1).val < d := (j + 1).val_lt
            have h0 : (j + 1).val = 0 := by omega
            have hdvd : d ∣ j.val + 1 :=
              ⟨j.val + 1, (one_mul _).symm.trans (congrArg (· * (j.val + 1)) hd1.symm)⟩
            exact h0.trans (Nat.mod_eq_zero_of_dvd hdvd).symm
          · have : Fact (1 < d) := ⟨by omega⟩
            rw [ZMod.val_add, ZMod.val_one]
        rw [hval]
        exact (Function.iterate_mod_minimalPeriod_eq (f := τ) (x := x₀) (n := j.val + 1)).symm
      have horb_inv : ∀ i : ι, τ i ∈ orb ↔ i ∈ orb := by
        intro i
        constructor
        · intro hi
          rcases Finset.mem_image.mp hi with ⟨j, _, hj⟩
          refine Finset.mem_image.mpr ⟨j - 1, Finset.mem_univ _, ?_⟩
          apply τ.injective
          rw [← hj, hshift (j - 1), sub_add_cancel]
        · intro hi
          rcases Finset.mem_image.mp hi with ⟨j, _, rfl⟩
          refine Finset.mem_image.mpr ⟨j + 1, Finset.mem_univ _, (hshift j).symm⟩
      let ι₁ := {i : ι // i ∈ orb}
      let ι₂ := {i : ι // i ∉ orb}
      let eSplit : ι ≃ ι₁ ⊕ ι₂ := (Equiv.sumCompl (· ∈ orb)).symm
      let eOrb : ZMod d ≃ ι₁ :=
        Equiv.ofBijective
          (fun j : ZMod d ↦ ⟨(τ ^ j.val) x₀, Finset.mem_image.mpr ⟨j, Finset.mem_univ j, rfl⟩⟩)
          ⟨fun j₁ j₂ h ↦ by
            have hv : (τ : ι → ι)^[j₁.val] x₀ = (τ : ι → ι)^[j₂.val] x₀ := by
              rw [← hiter_eq, ← hiter_eq]
              exact congrArg Subtype.val h
            have hval := Function.iterate_injOn_Iio_minimalPeriod j₁.val_lt j₂.val_lt hv
            exact ZMod.val_injective d hval,
           fun ⟨i, hi⟩ ↦ by
            rcases Finset.mem_image.mp hi with ⟨j, _, rfl⟩
            exact ⟨j, rfl⟩⟩
      let τ₂ : Equiv.Perm ι₂ :=
        { toFun := fun i ↦ ⟨τ i.1, fun h ↦ i.2 ((horb_inv i.1).mp h)⟩
          invFun := fun i ↦ ⟨τ⁻¹ i.1, fun h ↦ i.2 (by
            have h1 := (horb_inv (τ⁻¹ i.1)).mpr h
            simpa using h1)⟩
          left_inv := fun i ↦ Subtype.ext (τ.symm_apply_apply i.1)
          right_inv := fun i ↦ Subtype.ext (τ.apply_symm_apply i.1) }
      let eFull : ι ≃ ZMod d ⊕ ι₂ := eSplit.trans (Equiv.sumCongr eOrb.symm (Equiv.refl ι₂))
      let u : ZMod d → Kˣ := fun j ↦ w (eOrb j).1
      let w₂ : ι₂ → Kˣ := fun i ↦ w i.1
      have heFull_inl : ∀ j : ZMod d, eFull.symm (Sum.inl j) = (eOrb j).1 := fun j ↦ by
        change (Equiv.sumCompl (· ∈ orb)) (Sum.inl (eOrb j)) = (eOrb j).1
        rfl
      have heFull_inr : ∀ i : ι₂, eFull.symm (Sum.inr i) = i.1 := fun i ↦ by
        change (Equiv.sumCompl (· ∈ orb)) (Sum.inr i) = i.1
        rfl
      have hreidx : Matrix.reindex eFull eFull (monomialMat τ w) =
          Matrix.fromBlocks (monomialMat (Equiv.addRight (1 : ZMod d)) u) 0 0
            (monomialMat τ₂ w₂) := by
        ext a b
        rcases a with j₁ | i₁ <;> rcases b with j₂ | i₂
        · simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.fromBlocks_apply₁₁,
            monomialMat, u, heFull_inl]
          have hrot : τ (eOrb j₁).1 = (eOrb (j₁ + 1)).1 := hshift j₁
          rw [hrot]
          have hiff : (eOrb j₂).1 = (eOrb (j₁ + 1)).1 ↔ j₂ = j₁ + 1 :=
            ⟨fun h ↦ eOrb.injective (Subtype.ext h), fun h ↦ by rw [h]⟩
          change (if (eOrb j₂).1 = (eOrb (j₁ + 1)).1 then (w (eOrb j₁).1 : K) else 0) =
            if j₂ = j₁ + 1 then (w (eOrb j₁).1 : K) else 0
          simp [hiff]
        · simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.fromBlocks_apply₁₂,
            Matrix.zero_apply, monomialMat, heFull_inl, heFull_inr]
          rw [ite_eq_right]
          intro heq
          exact i₂.2 (heq ▸ (horb_inv (eOrb j₁).1).mpr (eOrb j₁).2)
        · simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.fromBlocks_apply₂₁,
            Matrix.zero_apply, monomialMat, heFull_inl, heFull_inr]
          rw [ite_eq_right]
          intro heq
          exact i₁.2 ((horb_inv i₁.1).mp (heq ▸ (eOrb j₂).2))
        · simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.fromBlocks_apply₂₂,
            monomialMat, w₂, heFull_inr]
          have hiff : i₂.1 = τ i₁.1 ↔ i₂ = τ₂ i₁ :=
            ⟨fun h ↦ Subtype.ext h, fun h ↦ congrArg Subtype.val h⟩
          simp [hiff]
      have hcp : (monomialMat τ w).charpoly =
          (monomialMat (Equiv.addRight (1 : ZMod d)) u).charpoly *
            (monomialMat τ₂ w₂).charpoly := by
        rw [← Matrix.charpoly_reindex eFull (monomialMat τ w), hreidx,
          Matrix.charpoly_fromBlocks_zero₂₁]
      rw [hcp, polyBrauerSum_mul σ
        (mul_ne_zero (Matrix.charpoly_monic _).ne_zero (Matrix.charpoly_monic _).ne_zero)]
      have h1 : polyBrauerSum σ (monomialMat (Equiv.addRight (1 : ZMod d)) u).charpoly =
          ∑ j : ZMod d, if τ (eOrb j).1 = (eOrb j).1 then (σ (w (eOrb j).1) : ℂ) else 0 := by
        rw [charpoly_monomialMat_zmodShift u]
        have hprod : ∏ i : ZMod d, (u i : K) = ((∏ i : ZMod d, u i : Kˣ) : K) := by simp
        rw [hprod, polyBrauerSum_X_pow_sub_C hσ hd_pos hdK (∏ i : ZMod d, u i)]
        by_cases hd1 : d = 1
        · rw [ite_eq_left hd1]
          have hsubZ : Subsingleton (ZMod d) := by
            rw [← Fintype.card_le_one_iff_subsingleton, ZMod.card, hd1]
          have hun : Unique (ZMod d) := uniqueOfSubsingleton 0
          rw [Fintype.prod_unique, Fintype.sum_unique]
          have he0 : ∀ a : ZMod d, (eOrb a).1 = x₀ := fun a ↦ by
            rw [Subsingleton.elim a 0]
            change (τ ^ (0 : ZMod d).val) x₀ = x₀
            simp
          have hfix : ∀ a : ZMod d, τ (eOrb a).1 = (eOrb a).1 := fun a ↦ by
            rw [he0 a]
            have hper : Function.IsPeriodicPt τ 1 x₀ :=
              hd1 ▸ Function.isPeriodicPt_minimalPeriod τ x₀
            simpa [Function.IsPeriodicPt, Function.IsFixedPt] using hper
          split_ifs with h
          · rfl
          · exact (h (hfix _)).elim
        · rw [ite_eq_right hd1, eq_comm]
          refine Finset.sum_eq_zero fun j _ ↦ ?_
          rw [ite_eq_right]
          intro hfix
          change τ ((τ ^ j.val) x₀) = (τ ^ j.val) x₀ at hfix
          have hper1 : Function.IsPeriodicPt τ 1 x₀ := by
            have h1' : (τ : ι → ι)^[j.val] (τ x₀) = (τ : ι → ι)^[j.val] x₀ := by
              rw [← Function.iterate_succ_apply, Function.iterate_succ_apply', ← hiter_eq]
              exact hfix
            exact (τ.injective.iterate j.val) h1'
          have hd_le1 : d ∣ 1 := Function.IsPeriodicPt.minimalPeriod_dvd hper1
          exact hd1 (Nat.dvd_one.mp hd_le1)
      have hcard₂ : Fintype.card ι₂ < n := by
        rw [← hn]
        have hsum : Fintype.card ι = Fintype.card (ZMod d ⊕ ι₂) := Fintype.card_congr eFull
        rw [Fintype.card_sum, ZMod.card] at hsum
        omega
      have hord₂ : ((orderOf τ₂ : ℕ) : K) ≠ 0 := by
        have hdvd₂ : orderOf τ₂ ∣ orderOf τ := by
          refine orderOf_dvd_of_pow_eq_one ?_
          ext i
          have hpow : ∀ k : ℕ, ((τ₂ ^ k) i).1 = (τ ^ k) i.1 := by
            intro k
            induction k with
            | zero => rfl
            | succ k ihk =>
              rw [pow_succ', Equiv.Perm.mul_apply, pow_succ', Equiv.Perm.mul_apply]
              change τ ((τ₂ ^ k) i).1 = τ ((τ ^ k) i.1)
              rw [ihk]
          rw [hpow, pow_orderOf_eq_one]
          rfl
        intro h0₂
        rcases hdvd₂ with ⟨c, hc⟩
        apply hord
        rw [hc, Nat.cast_mul, h0₂, zero_mul]
      have h2 := ih (Fintype.card ι₂) hcard₂ τ₂ w₂ hord₂ rfl
      rw [h1, h2]
      conv_rhs => rw [← Equiv.sum_comp eFull.symm, Fintype.sum_sum_type]
      refine congrArg₂ (· + ·)
        (Finset.sum_congr rfl fun j _ ↦ by rw [heFull_inl])
        (Finset.sum_congr rfl fun i _ ↦ ?_)
      have hiff : τ₂ i = i ↔ τ i.1 = i.1 :=
        ⟨fun h ↦ congrArg Subtype.val h, fun h ↦ Subtype.ext h⟩
      simp [heFull_inr, w₂, hiff]

end MonomialBrauerChar

section NilpotentBrauerVirtualChar

/-- For a finite group `G` of order invertible in an algebraically closed field `K` and an
injective `σ : Kˣ →* ℂˣ`, the Brauer lifted class function of a monomial representation
`Ind_S^G (K_χ)` coincides with the complex character of `Ind_S^G (ℂ_{σ ∘ χ})`. -/
theorem fdRepBrauerChar_indFDRep_ofLinearCharacter {K : Type u} {G : Type v} [Field K]
    [IsAlgClosed K] {σ : Kˣ →* ℂˣ} (hσ : Function.Injective σ) [Group G] [Finite G]
    (hcard : ((Nat.card G : ℕ) : K) ≠ 0) (S : Subgroup G) (χ : S →* Kˣ) :
    fdRepBrauerChar σ (TauCeti.indFDRep (FDRep.ofLinearCharacter χ)) =
      (TauCeti.indFDRep (FDRep.ofLinearCharacter (σ.comp χ))).character := by
  classical
  let _ : Fintype G := Fintype.ofFinite G
  let RC := Quotient (QuotientGroup.rightRel S)
  let _ : Fintype RC := Fintype.ofFinite RC
  funext g
  let A : FDRep K S := FDRep.ofLinearCharacter χ
  let A₀ : FDRep K S := FDRep.of (Representation.ofLinearCharacter χ)
  have hA : A = A₀ := FDRep.ofLinearCharacter_def χ
  let eCoind := FDRep.indFDRepEquivCoind A₀
  let ePi := TauCeti.Rep.coindSubtypeEquivPi ((forget₂ (FDRep K S) (Rep K S)).obj A₀)
  let eAll : TauCeti.indFDRep A₀ ≃ₗ[K] (RC → K) := eCoind.toLinearEquiv.trans ePi
  let τ : Equiv.Perm RC :=
    { toFun := fun q ↦ Quotient.mk'' (q.out * g)
      invFun := fun q ↦ Quotient.mk'' (q.out * g⁻¹)
      left_inv := fun q ↦ by
        have hrel : (QuotientGroup.rightRel S)
            ((Quotient.mk'' (q.out * g) : RC).out * g⁻¹) q.out := by
          have hq := Quotient.exact' (Quotient.out_eq' (Quotient.mk'' (q.out * g) : RC))
          rw [QuotientGroup.rightRel_apply] at hq ⊢
          simpa [mul_assoc] using hq
        exact (Quotient.sound' hrel).trans (Quotient.out_eq' q)
      right_inv := fun q ↦ by
        have hrel : (QuotientGroup.rightRel S)
            ((Quotient.mk'' (q.out * g⁻¹) : RC).out * g) q.out := by
          have hq := Quotient.exact' (Quotient.out_eq' (Quotient.mk'' (q.out * g⁻¹) : RC))
          rw [QuotientGroup.rightRel_apply] at hq ⊢
          simpa [mul_assoc] using hq
        exact (Quotient.sound' hrel).trans (Quotient.out_eq' q) }
  let w : RC → Kˣ := fun q ↦ χ (TauCeti.Rep.rightCosetFactor (S := S) (q.out * g))
  have hconj : eAll.conj ((TauCeti.indFDRep A₀).ρ g) = Matrix.toLin' (monomialMat τ w) := by
    apply LinearMap.ext
    intro f
    funext q
    have hi : eCoind.toLinearEquiv ((TauCeti.indFDRep A₀).ρ g (eAll.symm f)) =
        Representation.coind S.subtype ((forget₂ (FDRep K S) (Rep K S)).obj A₀).ρ g
          (eCoind.toLinearEquiv (eAll.symm f)) :=
      Representation.IntertwiningMap.isIntertwining _ _ eCoind.toIntertwiningMap g (eAll.symm f)
    have hL : eAll.conj ((TauCeti.indFDRep A₀).ρ g) f q = (w q : K) * f (τ q) := by
      change ePi (eCoind.toLinearEquiv ((TauCeti.indFDRep A₀).ρ g (eAll.symm f))) q = _
      rw [hi, TauCeti.Rep.coindSubtypeEquivPi_ρ_apply]
      have heq : ePi (eCoind.toLinearEquiv (eAll.symm f)) = f := eAll.apply_symm_apply f
      rw [heq]
      change Representation.ofLinearCharacter χ
        (TauCeti.Rep.rightCosetFactor (S := S) (q.out * g)) (f (τ q)) = (w q : K) * f (τ q)
      rw [Representation.ofLinearCharacter_apply]
    have hR : Matrix.toLin' (monomialMat τ w) f q = (w q : K) * f (τ q) := by
      simp [Matrix.toLin'_apply, Matrix.mulVec, dotProduct, monomialMat]
    rw [hL, hR]
  have hordτ : ((orderOf τ : ℕ) : K) ≠ 0 := by
    have hpow : τ ^ (orderOf g) = 1 := by
      have hiter : ∀ k : ℕ, ∀ q : RC, (τ ^ k) q = Quotient.mk'' (q.out * g ^ k) := by
        intro k
        induction k with
        | zero => intro q; simp
        | succ k ihk =>
          intro q
          rw [pow_succ', Equiv.Perm.mul_apply, ihk]
          change Quotient.mk'' ((Quotient.mk'' (q.out * g ^ k) : RC).out * g) =
            Quotient.mk'' (q.out * g ^ (k + 1))
          apply Quotient.sound'
          have hq := Quotient.exact' (Quotient.out_eq' (Quotient.mk'' (q.out * g ^ k) : RC))
          rw [QuotientGroup.rightRel_apply] at hq ⊢
          rw [pow_succ]
          simpa [mul_assoc] using hq
      ext q
      rw [hiter, pow_orderOf_eq_one, mul_one]
      exact Quotient.out_eq' q
    have hdvd : orderOf τ ∣ Nat.card G :=
      (orderOf_dvd_of_pow_eq_one hpow).trans (orderOf_dvd_natCard g)
    intro h0
    rcases hdvd with ⟨c, hc⟩
    apply hcard
    rw [hc, Nat.cast_mul, h0, zero_mul]
  have hLHS : fdRepBrauerChar σ (TauCeti.indFDRep A) g =
      ∑ q : RC, if τ q = q then (σ (w q) : ℂ) else 0 := by
    rw [hA, fdRepBrauerChar_def, ← eAll.charpoly_conj, hconj, Matrix.charpoly_toLin']
    exact polyBrauerSum_monomialMat hσ τ w hordτ
  have hRHS : (TauCeti.indFDRep (FDRep.ofLinearCharacter (σ.comp χ))).character g =
      ∑ q : RC, if τ q = q then (σ (w q) : ℂ) else 0 := by
    let B : FDRep ℂ S := FDRep.ofLinearCharacter (σ.comp χ)
    let B₀ : FDRep ℂ S := FDRep.of (Representation.ofLinearCharacter (σ.comp χ))
    have hB : B = B₀ := FDRep.ofLinearCharacter_def (σ.comp χ)
    let eCoindB := FDRep.indFDRepEquivCoind B₀
    let ePiB := TauCeti.Rep.coindSubtypeEquivPi ((forget₂ (FDRep ℂ S) (Rep ℂ S)).obj B₀)
    let eAllB : TauCeti.indFDRep B₀ ≃ₗ[ℂ] (RC → ℂ) := eCoindB.toLinearEquiv.trans ePiB
    let wC : RC → ℂˣ := fun q ↦ σ (w q)
    let MB : Matrix RC RC ℂ := monomialMat τ wC
    have hconjB : eAllB.conj ((TauCeti.indFDRep B₀).ρ g) = Matrix.toLin' MB := by
      apply LinearMap.ext
      intro f
      funext q
      have hi : eCoindB.toLinearEquiv ((TauCeti.indFDRep B₀).ρ g (eAllB.symm f)) =
          Representation.coind S.subtype ((forget₂ (FDRep ℂ S) (Rep ℂ S)).obj B₀).ρ g
            (eCoindB.toLinearEquiv (eAllB.symm f)) :=
        Representation.IntertwiningMap.isIntertwining _ _ eCoindB.toIntertwiningMap g
          (eAllB.symm f)
      have hL : eAllB.conj ((TauCeti.indFDRep B₀).ρ g) f q = (wC q : ℂ) * f (τ q) := by
        change ePiB (eCoindB.toLinearEquiv ((TauCeti.indFDRep B₀).ρ g (eAllB.symm f))) q = _
        rw [hi, TauCeti.Rep.coindSubtypeEquivPi_ρ_apply]
        have heq : ePiB (eCoindB.toLinearEquiv (eAllB.symm f)) = f := eAllB.apply_symm_apply f
        rw [heq]
        change Representation.ofLinearCharacter (σ.comp χ)
          (TauCeti.Rep.rightCosetFactor (S := S) (q.out * g)) (f (τ q)) = (wC q : ℂ) * f (τ q)
        rw [Representation.ofLinearCharacter_apply]
        rfl
      have hR : Matrix.toLin' MB f q = (wC q : ℂ) * f (τ q) := by
        simp [MB, Matrix.toLin'_apply, Matrix.mulVec, dotProduct, monomialMat]
      rw [hL, hR]
    rw [show (TauCeti.indFDRep (FDRep.ofLinearCharacter (σ.comp χ))).character g =
        (TauCeti.indFDRep B₀).character g by rw [← hB]]
    change LinearMap.trace ℂ (TauCeti.indFDRep B₀) ((TauCeti.indFDRep B₀).ρ g) = _
    rw [← LinearMap.trace_conj' ((TauCeti.indFDRep B₀).ρ g) eAllB, hconjB,
      LinearMap.trace_eq_matrix_trace ℂ (Pi.basisFun ℂ RC), LinearMap.toMatrix_eq_toMatrix',
      LinearMap.toMatrix'_toLin', Matrix.trace]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    simp [MB, monomialMat, eq_comm, wC]
  rw [hLHS, hRHS]

/-- For every finite nilpotent group `G`, algebraically closed field `K` of prime characteristic
`p`, injective `σ : Kˣ →* ℂˣ`, and `V : FDRep K G`, the Brauer lifted class function
`fdRepBrauerChar σ V` is a virtual complex character of `G`. -/
theorem fdRepBrauerChar_mem_virtualCharacters_of_isNilpotent {K : Type u} {G : Type v} [Field K]
    [IsAlgClosed K] {p : ℕ} [Fact p.Prime] [CharP K p] {σ : Kˣ →* ℂˣ} (hσ : Function.Injective σ)
    [Group G] [Finite G] [Group.IsNilpotent G] (V : FDRep K G) :
    fdRepBrauerChar σ V ∈ TauCeti.virtualCharacters ℂ G := by
  classical
  obtain ⟨d, hd⟩ : ∃ d, Module.finrank K V = d := ⟨_, rfl⟩
  induction d using Nat.strong_induction_on generalizing V with
  | _ d ih =>
    by_cases h0 : d = 0
    · subst h0
      have hsub : Subsingleton V := Module.finrank_zero_iff.mp hd
      have hzero : fdRepBrauerChar σ V = 0 := by
        funext g
        have htriv : V.ρ g = 1 := by ext v; exact Subsingleton.elim _ _
        rw [fdRepBrauerChar_def, htriv]
        have h1 := fdRepBrauerChar_one σ V
        rw [fdRepBrauerChar_def, map_one, hd, Nat.cast_zero] at h1
        exact h1
      rw [hzero]
      exact zero_mem _
    · by_cases hSimple : Simple V
      · obtain ⟨P⟩ := (inferInstance : Nonempty (Sylow p G))
        have hPnorm : (P : Subgroup G).Normal := inferInstance
        have hPker : (P : Subgroup G) ≤ V.ρ.ker :=
          sylow_le_ker_of_simple_isNilpotent_charP V P
        let π : G →* G ⧸ (P : Subgroup G) := QuotientGroup.mk' (P : Subgroup G)
        let ρQ : Representation K (G ⧸ (P : Subgroup G)) V :=
          QuotientGroup.lift (P : Subgroup G) V.ρ hPker
        let VQ : FDRep K (G ⧸ (P : Subgroup G)) := FDRep.of ρQ
        have hSimpleVQ : Simple VQ := by
          rw [FDRep.simple_iff_isIrreducible]
          have hcomp : ρQ.comp π = V.ρ := by
            ext g v
            rfl
          have hirr : Representation.IsIrreducible (ρQ.comp π) :=
            hcomp.symm ▸ FDRep.isIrreducible_of_simple V
          exact (MonoidHom.isIrreducible_comp_surjective_iff π
            (QuotientGroup.mk'_surjective _) ρQ).mp hirr
        have hmon : VQ.IsMonomial := isMGroup_of_isNilpotent_isAlgClosed VQ hSimpleVQ
        rcases hmon with ⟨S, hS, χ, ⟨isoQ⟩⟩
        have hcop : ¬ p ∣ Nat.card (G ⧸ (P : Subgroup G)) := by
          have hidx := P.not_dvd_index
          rwa [Subgroup.index_eq_card] at hidx
        have hcardQ : ((Nat.card (G ⧸ (P : Subgroup G)) : ℕ) : K) ≠ 0 := by
          intro hzero
          exact hcop ((CharP.cast_eq_zero_iff K p _).mp hzero)
        let WC : FDRep ℂ (G ⧸ (P : Subgroup G)) :=
          TauCeti.indFDRep (FDRep.ofLinearCharacter (σ.comp χ))
        let WC_G : FDRep ℂ G := (Action.res (FGModuleCat ℂ) π).obj WC
        have hchar_eq : fdRepBrauerChar σ V = WC_G.character := by
          funext g
          have h1 : fdRepBrauerChar σ V g = fdRepBrauerChar σ VQ (π g) := by
            rw [fdRepBrauerChar_def, fdRepBrauerChar_def]
            rfl
          have h2 : fdRepBrauerChar σ VQ = fdRepBrauerChar σ
              (TauCeti.indFDRep (FDRep.ofLinearCharacter χ)) := fdRepBrauerChar_iso σ isoQ
          have h3 := fdRepBrauerChar_indFDRep_ofLinearCharacter hσ hcardQ S χ
          rw [h1, congrFun h2 (π g), congrFun h3 (π g)]
          rfl
        rw [hchar_eq]
        exact TauCeti.character_mem_virtualCharacters WC_G
      · have hnotIrr : ¬ Representation.IsIrreducible V.ρ := fun h ↦
          hSimple (FDRep.simple_of_isIrreducible V)
        have hntV : Nontrivial V :=
          Module.nontrivial_of_finrank_pos (hd.symm ▸ Nat.pos_of_ne_zero h0)
        have hne_bot_top : (⊥ : Subrepresentation V.ρ) ≠ ⊤ := fun h ↦ by
          obtain ⟨v, hv⟩ := exists_ne (0 : V)
          have hvmem : v ∈ (⊥ : Subrepresentation V.ρ).toSubmodule := by rw [h]; trivial
          exact hv hvmem
        have hex : ∃ U : Subrepresentation V.ρ, U ≠ ⊥ ∧ U ≠ ⊤ := by
          by_contra hall
          push Not at hall
          apply hnotIrr
          have : Nontrivial (Subrepresentation V.ρ) := ⟨⟨⊥, ⊤, hne_bot_top⟩⟩
          exact ⟨fun U ↦ by
            by_cases hU : U = ⊥
            · exact Or.inl hU
            · exact Or.inr (hall U hU)⟩
        rcases hex with ⟨U, hUbot, hUtop⟩
        have hUpos : 0 < Module.finrank K U.toSubmodule := by
          have : Nontrivial U.toSubmodule :=
            Submodule.nontrivial_iff_ne_bot.mpr fun h ↦
              hUbot (Subrepresentation.toSubmodule_injective h)
          exact Module.finrank_pos
        have hQpos : 0 < Module.finrank K (V ⧸ U.toSubmodule) := by
          have hne_top : U.toSubmodule ≠ ⊤ := fun h ↦
            hUtop (Subrepresentation.toSubmodule_injective h)
          obtain ⟨v, hv⟩ : ∃ v : V, v ∉ U.toSubmodule := by
            by_contra hall
            push Not at hall
            exact hne_top (eq_top_iff.mpr fun v _ ↦ hall v)
          have : Nontrivial (V ⧸ U.toSubmodule) :=
            ⟨⟨Submodule.Quotient.mk v, 0, fun h ↦
              hv ((Submodule.Quotient.mk_eq_zero U.toSubmodule).mp h)⟩⟩
          exact Module.finrank_pos
        have hsum : Module.finrank K (V ⧸ U.toSubmodule) + Module.finrank K U.toSubmodule = d :=
          (Submodule.finrank_quotient_add_finrank U.toSubmodule).trans hd
        have hUlt : Module.finrank K U.toSubmodule < d := by omega
        have hQlt : Module.finrank K (V ⧸ U.toSubmodule) < d := by omega
        rw [fdRepBrauerChar_eq_add_quotient σ V U]
        exact add_mem
          (ih (Module.finrank K U.toSubmodule) hUlt (FDRep.of U.toRepresentation) rfl)
          (ih (Module.finrank K (V ⧸ U.toSubmodule)) hQlt (FDRep.of U.quotient) rfl)

/-- Every finite-order element has the same Brauer character value as its `p`-free part in
characteristic `p`. -/
theorem fdRepBrauerChar_eq_pFreePart {K : Type u} {G : Type v} [Field K]
    {p : ℕ} [Fact p.Prime] [CharP K p] (σ : Kˣ →* ℂˣ) [Group G] [Finite G]
    (V : FDRep K G) (g : G) :
    fdRepBrauerChar σ V g = fdRepBrauerChar σ V (TauCeti.pFreePart p g) := by
  classical
  let C : Subgroup G := Subgroup.zpowers g
  have hCnilp : Group.IsNilpotent C := CommGroup.isNilpotent
  let VC : FDRep K C := Subgroup.resFDRep C V
  have hVC : ∀ (W : FDRep K C) (c : C),
      fdRepBrauerChar σ W c = fdRepBrauerChar σ W ⟨TauCeti.pFreePart p c.1, by
        have hp : TauCeti.pFreePart p c.1 ∈ Subgroup.zpowers c.1 :=
          TauCeti.pFreePart_mem_zpowers p c.1
        exact (Subgroup.zpowers_le.mpr c.2) hp⟩ := by
    intro W
    obtain ⟨d, hd⟩ : ∃ d, Module.finrank K W = d := ⟨_, rfl⟩
    induction d using Nat.strong_induction_on generalizing W with
    | _ d ih =>
      intro c
      by_cases h0 : d = 0
      · subst h0
        have hsub : Subsingleton W := Module.finrank_zero_iff.mp hd
        have htriv : ∀ x : C, W.ρ x = 1 := fun x ↦ by ext v; exact Subsingleton.elim _ _
        rw [fdRepBrauerChar_def, fdRepBrauerChar_def, htriv, htriv]
      · by_cases hSimple : Simple W
        · obtain ⟨P⟩ := (inferInstance : Nonempty (Sylow p C))
          have hPker : (P : Subgroup C) ≤ W.ρ.ker :=
            sylow_le_ker_of_simple_isNilpotent_charP W P
          let uC : C := ⟨TauCeti.pPart p c.1, by
            have hp : TauCeti.pPart p c.1 ∈ Subgroup.zpowers c.1 :=
              TauCeti.pPart_mem_zpowers p c.1
            exact (Subgroup.zpowers_le.mpr c.2) hp⟩
          have huP : uC ∈ (P : Subgroup C) := by
            have hpg : IsPGroup p (Subgroup.zpowers uC) := by
              have hord : orderOf uC = orderOf (TauCeti.pPart p c.1) :=
                (Subgroup.orderOf_coe uC).symm
              refine IsPGroup.of_card (n := (orderOf c.1).factorization p) ?_
              rw [Nat.card_zpowers, hord, TauCeti.orderOf_pPart]
            exact hpg.le_sylow_of_normal P (Subgroup.mem_zpowers uC)
          have hu_ker : W.ρ uC = 1 := MonoidHom.mem_ker.mp (hPker huP)
          let sC : C := ⟨TauCeti.pFreePart p c.1, by
            have hp : TauCeti.pFreePart p c.1 ∈ Subgroup.zpowers c.1 :=
              TauCeti.pFreePart_mem_zpowers p c.1
            exact (Subgroup.zpowers_le.mpr c.2) hp⟩
          have hc_eq : c = sC * uC := Subtype.ext (TauCeti.pFreePart_mul_pPart p c.1).symm
          rw [fdRepBrauerChar_def, fdRepBrauerChar_def]
          conv_lhs => rw [hc_eq]
          rw [map_mul, hu_ker, mul_one]
        · have hnotIrr : ¬ Representation.IsIrreducible W.ρ := fun h ↦
            hSimple (FDRep.simple_of_isIrreducible W)
          have hntW : Nontrivial W :=
            Module.nontrivial_of_finrank_pos (hd.symm ▸ Nat.pos_of_ne_zero h0)
          have hne_bot_top : (⊥ : Subrepresentation W.ρ) ≠ ⊤ := fun h ↦ by
            obtain ⟨v, hv⟩ := exists_ne (0 : W)
            have hvmem : v ∈ (⊥ : Subrepresentation W.ρ).toSubmodule := by rw [h]; trivial
            exact hv hvmem
          have hex : ∃ U : Subrepresentation W.ρ, U ≠ ⊥ ∧ U ≠ ⊤ := by
            by_contra hall
            push Not at hall
            have : Nontrivial (Subrepresentation W.ρ) := ⟨⟨⊥, ⊤, hne_bot_top⟩⟩
            exact hnotIrr ⟨fun U ↦ by
              by_cases hU : U = ⊥
              · exact Or.inl hU
              · exact Or.inr (hall U hU)⟩
          rcases hex with ⟨U, hUbot, hUtop⟩
          have hUpos : 0 < Module.finrank K U.toSubmodule := by
            have : Nontrivial U.toSubmodule :=
              Submodule.nontrivial_iff_ne_bot.mpr fun h ↦
                hUbot (Subrepresentation.toSubmodule_injective h)
            exact Module.finrank_pos
          have hQpos : 0 < Module.finrank K (W ⧸ U.toSubmodule) := by
            have hne_top : U.toSubmodule ≠ ⊤ := fun h ↦
              hUtop (Subrepresentation.toSubmodule_injective h)
            obtain ⟨v, hv⟩ : ∃ v : W, v ∉ U.toSubmodule := by
              by_contra hall
              push Not at hall
              exact hne_top (eq_top_iff.mpr fun v _ ↦ hall v)
            have : Nontrivial (W ⧸ U.toSubmodule) :=
              ⟨⟨Submodule.Quotient.mk v, 0, fun h ↦
                hv ((Submodule.Quotient.mk_eq_zero U.toSubmodule).mp h)⟩⟩
            exact Module.finrank_pos
          have hsum : Module.finrank K (W ⧸ U.toSubmodule) + Module.finrank K U.toSubmodule = d :=
            (Submodule.finrank_quotient_add_finrank U.toSubmodule).trans hd
          have hUlt : Module.finrank K U.toSubmodule < d := by omega
          have hQlt : Module.finrank K (W ⧸ U.toSubmodule) < d := by omega
          have hadd := fdRepBrauerChar_eq_add_quotient σ W U
          rw [congrFun hadd c, congrFun hadd ⟨TauCeti.pFreePart p c.1, _⟩,
            Pi.add_apply, Pi.add_apply]
          congr 1
          · exact ih (Module.finrank K U.toSubmodule) hUlt (FDRep.of U.toRepresentation) rfl c
          · exact ih (Module.finrank K (W ⧸ U.toSubmodule)) hQlt (FDRep.of U.quotient) rfl c
  have hres := hVC VC ⟨g, Subgroup.mem_zpowers g⟩
  rw [fdRepBrauerChar_def, fdRepBrauerChar_def] at hres ⊢
  exact hres

end NilpotentBrauerVirtualChar

end PaperLib.Algebra.KTheory.QuillenFiniteField
