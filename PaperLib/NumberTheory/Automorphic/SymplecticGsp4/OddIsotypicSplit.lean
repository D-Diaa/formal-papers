/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.NumberTheory.Padics.PadicIntegers
public import Mathlib.RingTheory.DiscreteValuationRing.Basic
public import Mathlib.RingTheory.Length

import Mathlib.Algebra.Group.Hom.Instances
import Mathlib.GroupTheory.Coset.Card
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.FreeModule.StrongRankCondition
import Mathlib.LinearAlgebra.LinearIndependent.Basic
import Mathlib.RingTheory.LocalRing.Length
import Mathlib.RingTheory.Nakayama
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Odd-Sign Finite Abelian Character-Isotypic Decomposition over $\mathbb{Z}_\ell$-Finite DVRs

Establishes coprime-order finite abelian character orthogonality, odd-involution character-isotypic
direct-product decomposition, and scalar-restriction $\mathbb{Z}_\ell$-length subadditivity over a
discrete valuation ring $\mathcal{O}$ finite and free over $\mathbb{Z}_\ell$, proved under standard
Lean axioms.

## Main definitions

* `unscaledCharSum`: unscaled character sum $\sum_{g \in G} \psi(g)^{-1} \rho(g) \in
  \mathrm{End}_{\mathcal{O}}(M)$.
* `charIsotypicSubmodule`: character-isotypic range submodule
  $\mathrm{im}(\mathrm{unscaledCharSum}\ \rho\ \psi) \subseteq M$.

## Main results

* `finite_and_natCard_monoidHom_units_le`: finiteness and Dedekind character-cardinality bound
  `Nat.card (Q →* 𝒪ˣ) ≤ Fintype.card Q` over any integral domain `𝒪`.
* `sum_char_eq_and_exists_ne_one`: first character-orthogonality sum and nontrivial character
  separation when `Nat.card (G →* 𝒪ˣ) = Fintype.card G`.
* `unscaledCharSum_equivariant_and_sum_eq`: `G`-equivariance, pairwise character annihilation,
  and resolution of the identity for `unscaledCharSum` and `charIsotypicSubmodule`.
* `exists_odd_isotypic_linearEquiv`: exact half-cardinality `2 * S_odd.card = Fintype.card G` and
  `𝒪`-linear direct-product decomposition onto `M_𝒪` isolating odd characters `ψ c = -1` when
  `ρ c = -LinearMap.id`.
* `length_restrictScalars_le_finrank_mul`: scalar-restriction Jordan--Hölder length inequality
  along finite free local-ring extensions.
* `oddIsotypic_length_sum_bound`: coprime-order odd-isotypic length decomposition bound over
  $\mathbb{Z}_\ell$-finite discrete valuation rings.

## References

* C. W. Curtis and I. Reiner, *Methods of Representation Theory*, Vol. I, Wiley, 1981, §33.
* L. C. Washington, *Introduction to Cyclotomic Fields*, 2nd ed., Springer, 1997, Chapter 10.
* H. Matsumura, *Commutative Ring Theory*, Cambridge University Press, 1986, §2.
-/

public section

noncomputable section

open scoped BigOperators

namespace PaperLib.NumberTheory.Automorphic.SymplecticGsp4.OddIsotypicSplit

/-! ### 1. Unscaled Character Projectors and Dedekind Character Independence -/

/-- Unscaled character sum $\sum_{g \in G} \psi(g)^{-1} \rho(g) \in \mathrm{End}_{\mathcal{O}}(M)$
attached to an $\mathcal{O}$-linear finite group representation $\rho$ and character $\psi$. -/
@[expose]
def unscaledCharSum {G 𝒪 M : Type*} [Group G] [Fintype G] [CommRing 𝒪] [AddCommGroup M]
    [Module 𝒪 M] (ρ : G →* (M →ₗ[𝒪] M)) (ψ : G →* 𝒪ˣ) : M →ₗ[𝒪] M :=
  ∑ g : G, (((ψ g)⁻¹ : 𝒪ˣ) : 𝒪) • ρ g

/-- Character-isotypic range submodule $\mathrm{im}(\sum_{g \in G} \psi(g)^{-1} \rho(g)) \subseteq
M$. -/
@[expose]
def charIsotypicSubmodule {G 𝒪 M : Type*} [Group G] [Fintype G] [CommRing 𝒪] [AddCommGroup M]
    [Module 𝒪 M] (ρ : G →* (M →ₗ[𝒪] M)) (ψ : G →* 𝒪ˣ) : Submodule 𝒪 M :=
  LinearMap.range (unscaledCharSum ρ ψ)

private theorem unscaledCharSum_eq {G 𝒪 M : Type*} [Group G] [Fintype G] [CommRing 𝒪]
    [AddCommGroup M] [Module 𝒪 M] (ρ : G →* (M →ₗ[𝒪] M)) (ψ : G →* 𝒪ˣ) :
    unscaledCharSum ρ ψ = ∑ g : G, (((ψ g)⁻¹ : 𝒪ˣ) : 𝒪) • ρ g :=
  rfl

private theorem charIsotypicSubmodule_eq {G 𝒪 M : Type*} [Group G] [Fintype G] [CommRing 𝒪]
    [AddCommGroup M] [Module 𝒪 M] (ρ : G →* (M →ₗ[𝒪] M)) (ψ : G →* 𝒪ˣ) :
    charIsotypicSubmodule ρ ψ = LinearMap.range (unscaledCharSum ρ ψ) :=
  rfl

/-- For any finite monoid `Q` and integral domain `𝒪`, the character type `Q →* 𝒪ˣ` is finite of
cardinality at most `Fintype.card Q`. -/
theorem finite_and_natCard_monoidHom_units_le {Q 𝒪 : Type*} [Monoid Q] [Fintype Q]
    [CommRing 𝒪] [IsDomain 𝒪] :
    Finite (Q →* 𝒪ˣ) ∧ Nat.card (Q →* 𝒪ˣ) ≤ Fintype.card Q := by
  let toRingMonoidHom : (Q →* 𝒪ˣ) → (Q →* 𝒪) := fun ψ ↦ (Units.coeHom 𝒪).comp ψ
  have hinj : Function.Injective toRingMonoidHom := fun ψ₁ ψ₂ h ↦
    DFunLike.ext ψ₁ ψ₂ fun q ↦ Units.ext (DFunLike.congr_fun h q)
  have hli : LinearIndependent 𝒪 (M := Q → 𝒪) (fun ψ : Q →* 𝒪ˣ ↦ fun q : Q ↦ (ψ q : 𝒪)) :=
    (linearIndependent_monoidHom Q 𝒪).comp toRingMonoidHom hinj
  have hfin : Finite (Q →* 𝒪ˣ) := Cardinal.lt_aleph0_iff_finite.mp hli.lt_aleph0_of_finite
  let _ : Fintype (Q →* 𝒪ˣ) := Fintype.ofFinite (Q →* 𝒪ˣ)
  refine ⟨hfin, ?_⟩
  rw [Nat.card_eq_fintype_card, ← Module.finrank_pi (R := 𝒪) (ι := Q)]
  exact hli.fintype_card_le_finrank

/-- Over an integral domain `𝒪`, any nontrivial character `χ : G →* 𝒪ˣ` sums to `0` over `G`, and
when `G` is commutative with `Nat.card (G →* 𝒪ˣ) = Fintype.card G`, every `g ≠ 1` in `G` admits
`ψ : G →* 𝒪ˣ` with `ψ g ≠ 1`. -/
theorem sum_char_eq_and_exists_ne_one {G 𝒪 : Type*} [Group G] [IsMulCommutative G] [Fintype G]
    [CommRing 𝒪] [IsDomain 𝒪] :
    (∀ χ : G →* 𝒪ˣ, χ ≠ 1 → ∑ g : G, (χ g : 𝒪) = 0) ∧
    (Nat.card (G →* 𝒪ˣ) = Fintype.card G →
      ∀ {g : G}, g ≠ 1 → ∃ ψ : G →* 𝒪ˣ, ψ g ≠ 1) := by
  refine ⟨?_, ?_⟩
  · intro χ hχ
    have hex : ∃ h : G, χ h ≠ 1 :=
      not_forall.mp fun hall ↦ hχ (DFunLike.ext χ 1 hall)
    obtain ⟨h, hh⟩ := hex
    have hshift : ∑ g : G, (χ (h * g) : 𝒪) = ∑ g : G, (χ g : 𝒪) :=
      Fintype.sum_equiv (Equiv.mulLeft h) (fun g ↦ (χ (h * g) : 𝒪)) (fun g ↦ (χ g : 𝒪))
        fun _ ↦ rfl
    have hfactor : ∑ g : G, (χ (h * g) : 𝒪) = (χ h : 𝒪) * ∑ g : G, (χ g : 𝒪) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun g _ ↦ ?_
      rw [map_mul, Units.val_mul]
    have hzero : ((χ h : 𝒪) - 1) * ∑ g : G, (χ g : 𝒪) = 0 := by
      rw [sub_mul, one_mul, ← hfactor, hshift, sub_self]
    have hne : (χ h : 𝒪) - 1 ≠ 0 :=
      sub_ne_zero.mpr fun heq ↦ hh (Units.ext heq)
    exact (mul_eq_zero.mp hzero).resolve_left hne
  · intro hchars g hg
    by_contra hno
    have hall : ∀ ψ : G →* 𝒪ˣ, ψ g = 1 :=
      fun ψ ↦ Classical.byContradiction fun hne ↦ hno ⟨ψ, hne⟩
    let H : Subgroup G := Subgroup.zpowers g
    let _ : Fintype (G ⧸ H) := Fintype.ofFinite (G ⧸ H)
    have hker : ∀ ψ : G →* 𝒪ˣ, H ≤ ψ.ker :=
      fun ψ ↦ Subgroup.zpowers_le.mpr (hall ψ)
    let desc : (G →* 𝒪ˣ) → (G ⧸ H →* 𝒪ˣ) :=
      fun ψ ↦ QuotientGroup.lift H ψ (hker ψ)
    have hdesc_inj : Function.Injective desc := fun ψ₁ ψ₂ h ↦
      DFunLike.ext ψ₁ ψ₂ fun x ↦ DFunLike.congr_fun h (QuotientGroup.mk x)
    obtain ⟨hfinQ, hcardQ_le⟩ := finite_and_natCard_monoidHom_units_le (Q := G ⧸ H) (𝒪 := 𝒪)
    let _ : Finite (G ⧸ H →* 𝒪ˣ) := hfinQ
    have hle_quot : Fintype.card G ≤ Fintype.card (G ⧸ H) := by
      calc Fintype.card G = Nat.card (G →* 𝒪ˣ) := hchars.symm
        _ ≤ Nat.card (G ⧸ H →* 𝒪ˣ) := Nat.card_le_card_of_injective desc hdesc_inj
        _ ≤ Fintype.card (G ⧸ H) := hcardQ_le
    have hlagrange : Fintype.card G = Fintype.card (G ⧸ H) * Nat.card H := by
      have hnc := Subgroup.card_eq_card_quotient_mul_card_subgroup H
      rwa [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card] at hnc
    have hH_nontriv : Nontrivial H :=
      ⟨⟨1, Subgroup.one_mem H⟩, ⟨g, Subgroup.mem_zpowers g⟩,
        fun heq ↦ hg (congrArg Subtype.val heq).symm⟩
    have hH_gt1 : 1 < Nat.card H := Finite.one_lt_card
    have hQ_pos : 0 < Fintype.card (G ⧸ H) := Fintype.card_pos
    have hgt : Fintype.card (G ⧸ H) < Fintype.card G := by
      rw [hlagrange]
      exact lt_mul_of_one_lt_right hQ_pos hH_gt1
    omega

/-! ### 2. Equivariance, Pairwise Orthogonality, and Resolution of the Identity -/

/-- `unscaledCharSum ρ ψ` lands in the `ψ`-eigenspace of `ρ`, scales `charIsotypicSubmodule ρ ψ` by
`|G|` while annihilating `charIsotypicSubmodule ρ ψ` at every `χ ≠ ψ`, and sums over all characters
to `|G| • LinearMap.id`. -/
theorem unscaledCharSum_equivariant_and_sum_eq {G 𝒪 M_𝒪 : Type*} [Group G]
    [IsMulCommutative G] [Fintype G] [CommRing 𝒪] [IsDomain 𝒪]
    [AddCommGroup M_𝒪] [Module 𝒪 M_𝒪] (ρ : G →* (M_𝒪 →ₗ[𝒪] M_𝒪)) :
    (∀ (ψ : G →* 𝒪ˣ) (h : G) (x : M_𝒪),
      ρ h (unscaledCharSum ρ ψ x) = (ψ h : 𝒪) • unscaledCharSum ρ ψ x) ∧
    (∀ {ψ : G →* 𝒪ˣ} {y : M_𝒪}, y ∈ charIsotypicSubmodule ρ ψ →
      unscaledCharSum ρ ψ y = (Fintype.card G : 𝒪) • y ∧
      ∀ {χ : G →* 𝒪ˣ}, χ ≠ ψ → unscaledCharSum ρ χ y = 0) ∧
    (Nat.card (G →* 𝒪ˣ) = Fintype.card G →
      ∀ [Fintype (G →* 𝒪ˣ)] (x : M_𝒪),
        ∑ ψ : G →* 𝒪ˣ, unscaledCharSum ρ ψ x = (Fintype.card G : 𝒪) • x) := by
  have h_equiv : ∀ (ψ : G →* 𝒪ˣ) (h : G) (x : M_𝒪),
      ρ h (unscaledCharSum ρ ψ x) = (ψ h : 𝒪) • unscaledCharSum ρ ψ x := by
    intro ψ h x
    simp_rw [unscaledCharSum_eq, LinearMap.sum_apply, LinearMap.smul_apply]
    rw [map_sum, Finset.smul_sum]
    have hbij :
        ∑ g : G, ρ h ((((ψ g)⁻¹ : 𝒪ˣ) : 𝒪) • ρ g x) =
          ∑ g : G, (((ψ (h⁻¹ * g))⁻¹ : 𝒪ˣ) : 𝒪) • ρ g x := by
      refine Fintype.sum_equiv (Equiv.mulLeft h)
        (fun g ↦ ρ h ((((ψ g)⁻¹ : 𝒪ˣ) : 𝒪) • ρ g x))
        (fun g ↦ (((ψ (h⁻¹ * g))⁻¹ : 𝒪ˣ) : 𝒪) • ρ g x) fun g ↦ ?_
      change ρ h ((((ψ g)⁻¹ : 𝒪ˣ) : 𝒪) • ρ g x) =
        (((ψ (h⁻¹ * (h * g)))⁻¹ : 𝒪ˣ) : 𝒪) • ρ (h * g) x
      rw [inv_mul_cancel_left, map_smul, map_mul]
      rfl
    rw [hbij]
    refine Finset.sum_congr rfl fun g _ ↦ ?_
    have hunit : (ψ (h⁻¹ * g))⁻¹ = ψ h * (ψ g)⁻¹ := by
      rw [map_mul, map_inv, mul_inv_rev, inv_inv, mul_comm]
    rw [hunit, Units.val_mul, mul_smul]
  refine ⟨h_equiv, ?_, ?_⟩
  · intro ψ y hy
    rw [charIsotypicSubmodule_eq] at hy
    obtain ⟨z, rfl⟩ := hy
    have hsum_smul : ∀ χ : G →* 𝒪ˣ,
        unscaledCharSum ρ χ (unscaledCharSum ρ ψ z) =
          (∑ g : G, (((χ⁻¹ * ψ) g : 𝒪ˣ) : 𝒪)) • unscaledCharSum ρ ψ z := by
      intro χ
      let w : M_𝒪 := unscaledCharSum ρ ψ z
      change unscaledCharSum ρ χ w = (∑ g : G, (((χ⁻¹ * ψ) g : 𝒪ˣ) : 𝒪)) • w
      simp_rw [unscaledCharSum_eq, LinearMap.sum_apply, LinearMap.smul_apply]
      rw [Finset.sum_smul]
      refine Finset.sum_congr rfl fun g _ ↦ ?_
      change (((χ g)⁻¹ : 𝒪ˣ) : 𝒪) • ρ g (unscaledCharSum ρ ψ z) =
        (((χ⁻¹ * ψ) g : 𝒪ˣ) : 𝒪) • w
      rw [h_equiv ψ g z, ← mul_smul, MonoidHom.mul_apply, MonoidHom.inv_apply, Units.val_mul]
    refine ⟨?_, ?_⟩
    · rw [hsum_smul ψ]
      simp [Nat.cast_smul_eq_nsmul]
    · intro χ hχψ
      rw [hsum_smul χ]
      have hne_one : χ⁻¹ * ψ ≠ 1 := by
        intro heq
        apply hχψ
        calc χ = χ * 1 := (mul_one χ).symm
          _ = χ * (χ⁻¹ * ψ) := by rw [heq]
          _ = ψ := mul_inv_cancel_left χ ψ
      have hzero := (sum_char_eq_and_exists_ne_one (G := G) (𝒪 := 𝒪)).1 (χ⁻¹ * ψ) hne_one
      rw [hzero, zero_smul]
  · intro hchars _ x
    have hcard_dual : Fintype.card (G →* 𝒪ˣ) = Fintype.card G := by
      rw [← Nat.card_eq_fintype_card, hchars]
    have hswap :
        ∑ ψ : G →* 𝒪ˣ, unscaledCharSum ρ ψ x =
          ∑ g : G, (∑ ψ : G →* 𝒪ˣ, (((ψ g)⁻¹ : 𝒪ˣ) : 𝒪)) • ρ g x := by
      simp_rw [unscaledCharSum_eq, LinearMap.sum_apply, LinearMap.smul_apply]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun g _ ↦ ?_
      rw [Finset.sum_smul]
    rw [hswap, Finset.sum_eq_single (1 : G)]
    · have hone : ∑ ψ : G →* 𝒪ˣ, (((ψ 1)⁻¹ : 𝒪ˣ) : 𝒪) = (Fintype.card G : 𝒪) := by
        simp [hcard_dual]
      rw [hone, map_one]
      rfl
    · intro g _ hg1
      have hginv : g⁻¹ ≠ 1 := inv_ne_one.mpr hg1
      obtain ⟨ψ₀, hψ₀⟩ :=
        (sum_char_eq_and_exists_ne_one (G := G) (𝒪 := 𝒪)).2 hchars hginv
      have hshift :
          ∑ ψ : G →* 𝒪ˣ, ((((ψ₀ * ψ) g)⁻¹ : 𝒪ˣ) : 𝒪) =
            ∑ ψ : G →* 𝒪ˣ, (((ψ g)⁻¹ : 𝒪ˣ) : 𝒪) :=
        Fintype.sum_equiv (Equiv.mulLeft ψ₀)
          (fun ψ ↦ ((((ψ₀ * ψ) g)⁻¹ : 𝒪ˣ) : 𝒪))
          (fun ψ ↦ (((ψ g)⁻¹ : 𝒪ˣ) : 𝒪)) fun _ ↦ rfl
      have hfac :
          ∑ ψ : G →* 𝒪ˣ, ((((ψ₀ * ψ) g)⁻¹ : 𝒪ˣ) : 𝒪) =
            (ψ₀ g⁻¹ : 𝒪) * ∑ ψ : G →* 𝒪ˣ, (((ψ g)⁻¹ : 𝒪ˣ) : 𝒪) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun ψ _ ↦ ?_
        rw [MonoidHom.mul_apply, mul_inv, map_inv, Units.val_mul]
      have hdiff : ((ψ₀ g⁻¹ : 𝒪) - 1) * ∑ ψ : G →* 𝒪ˣ, (((ψ g)⁻¹ : 𝒪ˣ) : 𝒪) = 0 := by
        rw [sub_mul, one_mul, ← hfac, hshift, sub_self]
      have hne0 : (ψ₀ g⁻¹ : 𝒪) - 1 ≠ 0 :=
        sub_ne_zero.mpr fun heq ↦ hψ₀ (Units.ext heq)
      rw [(mul_eq_zero.mp hdiff).resolve_left hne0, zero_smul]
    · intro hnot
      exact absurd (Finset.mem_univ (1 : G)) hnot

/-! ### 3. Odd-Character Isotypic Direct-Product Decomposition under an Involution -/

/-- When `2` and `|G|` are units in an integral domain `𝒪`, `Nat.card (G →* 𝒪ˣ) = Fintype.card G`,
and `c ∈ G` satisfies `c ^ 2 = 1`, `c ≠ 1`, and `ρ c = -LinearMap.id`, the finite set `S_odd` of
odd characters (`ψ c = -1`) has exact size `2 * S_odd.card = Fintype.card G` and induces an
`𝒪`-linear isomorphism `(∀ ψ : S_odd, charIsotypicSubmodule ρ ψ.1) ≃ₗ[𝒪] M_𝒪`. -/
theorem exists_odd_isotypic_linearEquiv {G 𝒪 M_𝒪 : Type*} [Group G] [IsMulCommutative G]
    [Fintype G] [CommRing 𝒪] [IsDomain 𝒪] [AddCommGroup M_𝒪] [Module 𝒪 M_𝒪]
    (c : G) (ρ : G →* (M_𝒪 →ₗ[𝒪] M_𝒪))
    (h2 : IsUnit (2 : 𝒪)) (hG_unit : IsUnit (Fintype.card G : 𝒪))
    (hchars : Nat.card (G →* 𝒪ˣ) = Fintype.card G)
    (hc_sq : c ^ 2 = 1) (hc_ne : c ≠ 1) (hρc : ρ c = -LinearMap.id) :
    ∃ (S_odd : Finset (G →* 𝒪ˣ)),
      2 * S_odd.card = Fintype.card G ∧
      (∀ ψ ∈ S_odd, ψ c = -1) ∧
      Nonempty ((∀ ψ : S_odd, charIsotypicSubmodule ρ ψ.1) ≃ₗ[𝒪] M_𝒪) := by
  classical
  have _ : Finite (G →* 𝒪ˣ) := (finite_and_natCard_monoidHom_units_le (Q := G) (𝒪 := 𝒪)).1
  let _ : Fintype (G →* 𝒪ˣ) := Fintype.ofFinite (G →* 𝒪ˣ)
  have hcard_dual : Fintype.card (G →* 𝒪ˣ) = Fintype.card G := by
    rw [← Nat.card_eq_fintype_card, hchars]
  have hsign_dichot : ∀ ψ : G →* 𝒪ˣ, ψ c = 1 ∨ ψ c = -1 := by
    intro ψ
    have hsq : ((ψ c : 𝒪) - 1) * ((ψ c : 𝒪) + 1) = 0 := by
      have hpow : (ψ c : 𝒪) ^ 2 = 1 := by
        rw [← Units.val_pow_eq_pow_val, ← map_pow, hc_sq, map_one, Units.val_one]
      calc ((ψ c : 𝒪) - 1) * ((ψ c : 𝒪) + 1) = (ψ c : 𝒪) ^ 2 - 1 := by ring
        _ = 0 := by rw [hpow, sub_self]
    rcases mul_eq_zero.mp hsq with hm | hp
    · exact Or.inl (Units.ext (sub_eq_zero.mp hm))
    · refine Or.inr (Units.ext ?_)
      rw [Units.val_neg, Units.val_one]
      exact eq_neg_of_add_eq_zero_left hp
  have hneg_ne_one : (-1 : 𝒪ˣ) ≠ 1 := by
    intro heq
    have hval : (-1 : 𝒪) = 1 := by
      simpa using congrArg Units.val heq
    have h2_zero : (2 : 𝒪) = 0 := by
      calc (2 : 𝒪) = 1 + 1 := one_add_one_eq_two.symm
        _ = -1 + 1 := by rw [hval]
        _ = 0 := neg_add_cancel 1
    exact h2.ne_zero h2_zero
  have heven_zero : ∀ ψ : G →* 𝒪ˣ, ψ c ≠ -1 → unscaledCharSum ρ ψ = 0 := by
    intro ψ hnot_odd
    have hψc : ψ c = 1 := (hsign_dichot ψ).resolve_right hnot_odd
    have hneg_self : unscaledCharSum ρ ψ = -unscaledCharSum ρ ψ := by
      ext x
      simp_rw [unscaledCharSum_eq, LinearMap.neg_apply, LinearMap.sum_apply,
        LinearMap.smul_apply]
      rw [← Finset.sum_neg_distrib]
      refine Fintype.sum_equiv (Equiv.mulRight c)
        (fun g ↦ (((ψ g)⁻¹ : 𝒪ˣ) : 𝒪) • ρ g x)
        (fun g ↦ -((((ψ g)⁻¹ : 𝒪ˣ) : 𝒪) • ρ g x)) fun g ↦ ?_
      change (((ψ g)⁻¹ : 𝒪ˣ) : 𝒪) • ρ g x =
        -((((ψ (g * c))⁻¹ : 𝒪ˣ) : 𝒪) • ρ (g * c) x)
      have hρ_gc : ρ (g * c) x = -(ρ g x) := by
        rw [map_mul]
        change ρ g (ρ c x) = -(ρ g x)
        rw [hρc, LinearMap.neg_apply, LinearMap.id_apply, map_neg]
      rw [map_mul, hψc, mul_one, hρ_gc, smul_neg, neg_neg]
    have htwo_smul : (2 : 𝒪) • unscaledCharSum ρ ψ = 0 := by
      rw [← one_add_one_eq_two, add_smul, one_smul]
      nth_rw 2 [hneg_self]
      exact add_neg_cancel (unscaledCharSum ρ ψ)
    calc unscaledCharSum ρ ψ
        = ((h2.unit⁻¹ : 𝒪ˣ) : 𝒪) • ((2 : 𝒪) • unscaledCharSum ρ ψ) := by
          rw [← mul_smul]
          have hinv : ((h2.unit⁻¹ : 𝒪ˣ) : 𝒪) * (2 : 𝒪) = 1 := h2.val_inv_mul
          rw [hinv, one_smul]
      _ = 0 := by rw [htwo_smul, smul_zero]
  let S_odd : Finset (G →* 𝒪ˣ) := Finset.univ.filter fun ψ : G →* 𝒪ˣ ↦ ψ c = -1
  let S_even : Finset (G →* 𝒪ˣ) := Finset.univ.filter fun ψ : G →* 𝒪ˣ ↦ ψ c = 1
  obtain ⟨ψ₀, hψ₀_ne⟩ :=
    (sum_char_eq_and_exists_ne_one (G := G) (𝒪 := 𝒪)).2 hchars hc_ne
  have hψ₀_odd : ψ₀ c = -1 := (hsign_dichot ψ₀).resolve_left hψ₀_ne
  have hcard_eq_even : S_even.card = S_odd.card := by
    refine Finset.card_bij (fun ψ _ ↦ ψ₀ * ψ) ?_ ?_ ?_
    · intro ψ hψ
      rw [Finset.mem_filter] at hψ ⊢
      refine ⟨Finset.mem_univ _, ?_⟩
      rw [MonoidHom.mul_apply, hψ₀_odd, hψ.2, mul_one]
    · intro ψ₁ _ ψ₂ _ hmul
      exact mul_left_cancel hmul
    · intro ψ hψ
      rw [Finset.mem_filter] at hψ
      refine ⟨ψ₀⁻¹ * ψ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, mul_inv_cancel_left ψ₀ ψ⟩
      have hinv_c : ψ₀⁻¹ c = -1 := by
        rw [MonoidHom.inv_apply, hψ₀_odd, inv_neg, inv_one]
      rw [MonoidHom.mul_apply, hinv_c, hψ.2, neg_mul_neg, mul_one]
  have hdisj : Disjoint S_even S_odd := by
    rw [Finset.disjoint_filter]
    intro ψ _ hev hodd
    exact hneg_ne_one (hodd.symm.trans hev)
  have hunion : S_even ∪ S_odd = Finset.univ := by
    ext ψ
    rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
    exact ⟨fun _ ↦ Finset.mem_univ ψ,
      fun hmem ↦ (hsign_dichot ψ).imp (fun h1 ↦ ⟨hmem, h1⟩) (fun h2 ↦ ⟨hmem, h2⟩)⟩
  have htwo_card : 2 * S_odd.card = Fintype.card G := by
    have hsum_card : S_even.card + S_odd.card = Fintype.card G := by
      rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, hcard_dual]
    omega
  obtain ⟨_, h_orth_sub, h_res_id⟩ :=
    unscaledCharSum_equivariant_and_sum_eq (G := G) (𝒪 := 𝒪) ρ
  have h_res_univ : ∀ x : M_𝒪,
      ∑ ψ : G →* 𝒪ˣ, unscaledCharSum ρ ψ x = (Fintype.card G : 𝒪) • x :=
    fun x ↦ h_res_id hchars x
  let uG : 𝒪ˣ := hG_unit.unit
  have huG_val : (uG : 𝒪) = (Fintype.card G : 𝒪) := rfl
  let fwd : (∀ ψ : S_odd, charIsotypicSubmodule ρ ψ.1) →ₗ[𝒪] M_𝒪 :=
    { toFun := fun y ↦ ∑ ψ : S_odd, (y ψ : M_𝒪)
      map_add' := fun y₁ y₂ ↦ by simp [Finset.sum_add_distrib]
      map_smul' := fun r y ↦ by simp [Finset.smul_sum] }
  let bwd : M_𝒪 → (∀ ψ : S_odd, charIsotypicSubmodule ρ ψ.1) :=
    fun x ψ ↦
      ⟨unscaledCharSum ρ ψ.1 (((uG⁻¹ : 𝒪ˣ) : 𝒪) • x),
        by
          rw [charIsotypicSubmodule_eq]
          exact ⟨((uG⁻¹ : 𝒪ˣ) : 𝒪) • x, rfl⟩⟩
  have hleft : Function.LeftInverse bwd fwd := by
    intro y
    ext ψ
    change unscaledCharSum ρ ψ.1 (((uG⁻¹ : 𝒪ˣ) : 𝒪) • ∑ χ : S_odd, (y χ : M_𝒪)) = (y ψ : M_𝒪)
    rw [map_smul, map_sum, Finset.sum_eq_single ψ]
    · rw [(h_orth_sub (y ψ).2).1, ← huG_val, ← mul_smul, Units.inv_mul, one_smul]
    · intro χ _ hχψ
      have hval_ne : ψ.1 ≠ χ.1 := fun heq ↦ hχψ (Subtype.ext heq.symm)
      rw [(h_orth_sub (y χ).2).2 hval_ne]
    · intro hnot
      exact absurd (Finset.mem_univ ψ) hnot
  have hright : Function.RightInverse bwd fwd := by
    intro x
    change ∑ ψ : S_odd, unscaledCharSum ρ ψ.1 (((uG⁻¹ : 𝒪ˣ) : 𝒪) • x) = x
    rw [Finset.univ_eq_attach, Finset.sum_attach S_odd
      (fun ψ ↦ unscaledCharSum ρ ψ (((uG⁻¹ : 𝒪ˣ) : 𝒪) • x))]
    have hsub_eq_univ :
        ∑ ψ ∈ S_odd, unscaledCharSum ρ ψ (((uG⁻¹ : 𝒪ˣ) : 𝒪) • x) =
          ∑ ψ : G →* 𝒪ˣ, unscaledCharSum ρ ψ (((uG⁻¹ : 𝒪ˣ) : 𝒪) • x) := by
      refine Finset.sum_subset (Finset.subset_univ S_odd) fun ψ _ hnot_mem ↦ ?_
      have hnot_odd : ψ c ≠ -1 := fun hodd ↦
        hnot_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ ψ, hodd⟩)
      rw [heven_zero ψ hnot_odd, LinearMap.zero_apply]
    rw [hsub_eq_univ, h_res_univ, ← huG_val, ← mul_smul, Units.mul_inv, one_smul]
  refine ⟨S_odd, htwo_card, fun ψ hψ ↦ (Finset.mem_filter.mp hψ).2,
    ⟨LinearEquiv.ofBijective fwd ⟨hleft.injective, hright.surjective⟩⟩⟩

/-! ### 4. Scalar-Restriction Jordan--Hölder Length Bound and Odd-Isotypic Length Sum -/

/-- If `𝒪` is a local `R`-algebra finite and free over a local commutative ring `R`, then
restricting scalars of any `𝒪`-module `N` to `R` satisfies
`Module.length R N ≤ (Module.finrank R 𝒪 : ℕ∞) * Module.length 𝒪 N`. -/
theorem length_restrictScalars_le_finrank_mul {R 𝒪 N : Type*} [CommRing R] [IsLocalRing R]
    [CommRing 𝒪] [IsLocalRing 𝒪] [Algebra R 𝒪] [Module.Finite R 𝒪]
    [Module.Free R 𝒪] [AddCommGroup N] [Module 𝒪 N] :
    let _ : Module R N := Module.compHom N (algebraMap R 𝒪)
    Module.length R N ≤ (Module.finrank R 𝒪 : ℕ∞) * Module.length 𝒪 N := by
  intro instModRN
  let _ : Module R N := instModRN
  have _ : IsScalarTower R 𝒪 N := IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl
  have _ : IsLocalHom (algebraMap R 𝒪) :=
    ⟨fun a ha_unit ↦ by
      rw [← IsLocalRing.notMem_maximalIdeal]
      intro ha_mem
      have htop_le : (⊤ : Submodule R 𝒪) ≤ IsLocalRing.maximalIdeal R • (⊤ : Submodule R 𝒪) := by
        intro s _
        have hs_eq : s = a • (((ha_unit.unit⁻¹ : 𝒪ˣ) : 𝒪) * s) := by
          rw [Algebra.smul_def, ← mul_assoc, IsUnit.mul_val_inv ha_unit, one_mul]
        rw [hs_eq]
        exact Submodule.smul_mem_smul ha_mem trivial
      have hbot : (⊤ : Submodule R 𝒪) = ⊥ :=
        Submodule.eq_bot_of_le_smul_of_le_jacobson (IsLocalRing.maximalIdeal R) ⊤
          Module.Finite.fg_top htop_le (IsLocalRing.ringJacobson_eq_maximalIdeal R).ge
      have hone_mem : (1 : 𝒪) ∈ (⊥ : Submodule R 𝒪) := by
        rw [← hbot]
        trivial
      exact one_ne_zero ((Submodule.mem_bot R).mp hone_mem)⟩
  rw [IsLocalRing.length_restrictScalars R 𝒪 N, mul_comm]
  let b := Module.Free.chooseBasis R 𝒪
  let ι := Module.Free.ChooseBasisIndex R 𝒪
  let kR := IsLocalRing.ResidueField R
  let k𝒪 := IsLocalRing.ResidueField 𝒪
  let proj : (ι → kR) →ₗ[kR] k𝒪 :=
    { toFun := fun v ↦ ∑ i : ι, v i • IsLocalRing.residue 𝒪 (b i)
      map_add' := fun v w ↦ by simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun r v ↦ by simp [Finset.smul_sum, mul_smul] }
  have hproj_surj : Function.Surjective proj := by
    intro y
    obtain ⟨s, rfl⟩ := IsLocalRing.residue_surjective (R := 𝒪) y
    refine ⟨fun i ↦ IsLocalRing.residue R (b.repr s i), ?_⟩
    change ∑ i : ι, IsLocalRing.residue R (b.repr s i) • IsLocalRing.residue 𝒪 (b i) =
      IsLocalRing.residue 𝒪 s
    conv_rhs => rw [← b.sum_repr s]
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Algebra.smul_def, IsLocalRing.ResidueField.algebraMap_residue, ← map_mul,
      ← Algebra.smul_def]
  have hres_le : Module.length kR k𝒪 ≤ (Module.finrank R 𝒪 : ℕ∞) := by
    calc Module.length kR k𝒪 ≤ Module.length kR (ι → kR) :=
          Module.length_le_of_surjective proj hproj_surj
      _ = ENat.card ι * Module.length kR kR := Module.length_pi
      _ = (Fintype.card ι : ℕ∞) * 1 := by
          rw [ENat.card_eq_coe_fintype_card, Module.length_eq_one kR kR]
      _ = (Module.finrank R 𝒪 : ℕ∞) := by
          rw [mul_one, Module.finrank_eq_card_basis b]
  exact mul_le_mul_of_nonneg_right hres_le zero_le

/-- Coprime-order finite abelian character-isotypic decomposition over a $\mathbb{Z}_\ell$-finite
discrete valuation ring $\mathcal{O}$ ($\ell \ne 2$) isolating odd characters $\psi(c) = -1$ and
bounding $\mathrm{length}_{\mathbb{Z}_\ell}(M)$ directly in `ℕ∞`. -/
theorem oddIsotypic_length_sum_bound {G 𝒪 M M_𝒪 : Type*} [Group G] [IsMulCommutative G] [Fintype G]
    {ℓ : ℕ} [Fact ℓ.Prime]
    [CommRing 𝒪] [IsDomain 𝒪] [IsDiscreteValuationRing 𝒪]
    [Algebra ℤ_[ℓ] 𝒪] [Module.Finite ℤ_[ℓ] 𝒪] [Module.Free ℤ_[ℓ] 𝒪]
    [AddCommGroup M] [Module ℤ_[ℓ] M] [AddCommGroup M_𝒪] [Module 𝒪 M_𝒪]
    (c : G) (ρ : G →* (M_𝒪 →ₗ[𝒪] M_𝒪)) :
    ℓ ≠ 2 →
    ¬ (ℓ ∣ Fintype.card G) →
    Nat.card (G →* 𝒪ˣ) = Fintype.card G →
    c ^ 2 = 1 → c ≠ 1 →
    ρ c = -LinearMap.id →
    Module.length 𝒪 M_𝒪 < ⊤ →
    (let _ : Module ℤ_[ℓ] M_𝒪 := Module.compHom M_𝒪 (algebraMap ℤ_[ℓ] 𝒪)
     ∃ ι : M →ₗ[ℤ_[ℓ]] M_𝒪, Function.Injective ι) →
      ∃ S_odd : Finset (G →* 𝒪ˣ),
        S_odd.card ≤ Fintype.card G ∧
        (∀ ψ ∈ S_odd, ψ c = -1) ∧
        Module.length ℤ_[ℓ] M < ⊤ ∧
        Module.length ℤ_[ℓ] M ≤
          (Module.finrank ℤ_[ℓ] 𝒪 : ℕ∞) *
            ∑ ψ ∈ S_odd, Module.length 𝒪 (charIsotypicSubmodule ρ ψ) := by
  intro hne2 hndvd hchars hc_sq hc_ne hρc hlen_lt hinj
  have hprime : ℓ.Prime := Fact.out
  have hnot_dvd_two : ¬ (ℓ ∣ 2) := fun hd ↦
    hne2 (((Nat.dvd_prime Nat.prime_two).mp hd).resolve_left hprime.ne_one)
  have h2_padic : IsUnit (2 : ℤ_[ℓ]) := by
    change IsUnit ((2 : ℕ) : ℤ_[ℓ])
    exact PadicInt.isUnit_iff.mpr
      (PadicInt.norm_natCast_eq_one_iff.mpr (hprime.coprime_iff_not_dvd.mpr hnot_dvd_two))
  have h2_unit : IsUnit (2 : 𝒪) := by
    simpa only [map_ofNat] using h2_padic.map (algebraMap ℤ_[ℓ] 𝒪)
  have hG_padic : IsUnit ((Fintype.card G : ℕ) : ℤ_[ℓ]) :=
    PadicInt.isUnit_iff.mpr
      (PadicInt.norm_natCast_eq_one_iff.mpr (hprime.coprime_iff_not_dvd.mpr hndvd))
  have hG_unit : IsUnit (Fintype.card G : 𝒪) := by
    simpa only [map_natCast] using hG_padic.map (algebraMap ℤ_[ℓ] 𝒪)
  obtain ⟨S_odd, htwo_card, hodd_sign, ⟨e_iso⟩⟩ :=
    exists_odd_isotypic_linearEquiv c ρ h2_unit hG_unit hchars hc_sq hc_ne hρc
  refine ⟨S_odd, by omega, hodd_sign, ?_⟩
  let _ : Module ℤ_[ℓ] M_𝒪 := Module.compHom M_𝒪 (algebraMap ℤ_[ℓ] 𝒪)
  obtain ⟨ι_map, hι_inj⟩ := hinj
  have hlen_decomp :
      Module.length 𝒪 M_𝒪 =
        ∑ ψ ∈ S_odd, Module.length 𝒪 (charIsotypicSubmodule ρ ψ) := by
    classical
    rw [← e_iso.length_eq, Module.length_pi_of_fintype, Finset.univ_eq_attach,
      Finset.sum_attach S_odd (fun ψ ↦ Module.length 𝒪 (charIsotypicSubmodule ρ ψ))]
  have hlen_M_le :
      Module.length ℤ_[ℓ] M ≤
        (Module.finrank ℤ_[ℓ] 𝒪 : ℕ∞) *
          ∑ ψ ∈ S_odd, Module.length 𝒪 (charIsotypicSubmodule ρ ψ) := by
    calc Module.length ℤ_[ℓ] M ≤ Module.length ℤ_[ℓ] M_𝒪 :=
          Module.length_le_of_injective ι_map hι_inj
      _ ≤ (Module.finrank ℤ_[ℓ] 𝒪 : ℕ∞) * Module.length 𝒪 M_𝒪 :=
          length_restrictScalars_le_finrank_mul (R := ℤ_[ℓ]) (𝒪 := 𝒪) (N := M_𝒪)
      _ = (Module.finrank ℤ_[ℓ] 𝒪 : ℕ∞) *
            ∑ ψ ∈ S_odd, Module.length 𝒪 (charIsotypicSubmodule ρ ψ) := by
          rw [hlen_decomp]
  have hrhs_lt :
      (Module.finrank ℤ_[ℓ] 𝒪 : ℕ∞) *
          ∑ ψ ∈ S_odd, Module.length 𝒪 (charIsotypicSubmodule ρ ψ) < ⊤ := by
    rw [← hlen_decomp, ← ENat.natCast_toNat hlen_lt.ne, ← Nat.cast_mul]
    exact ENat.natCast_lt_top _
  exact ⟨lt_of_le_of_lt hlen_M_le hrhs_lt, hlen_M_le⟩

end PaperLib.NumberTheory.Automorphic.SymplecticGsp4.OddIsotypicSplit

end
