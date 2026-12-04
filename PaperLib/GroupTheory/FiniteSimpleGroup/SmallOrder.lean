/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.GroupTheory.SpecificGroups.Alternating
public import Mathlib.GroupTheory.Sylow

import Mathlib.GroupTheory.IndexNormal
import Mathlib.GroupTheory.SpecificGroups.Alternating.Simple

/-!
# Small-Order Finite Simple Group Obstructions and $A_5$ Automorphisms

Structural results under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) on
finite simple groups of small order and the alternating group `alternatingGroup (Fin 5)` ($A_5$):

1. Every nonabelian finite simple group of even order has order divisible by `4`.
2. No finite group of order `84` is simple.
3. The alternating group $A_5$ has exactly `5` Sylow `2`-subgroups, its automorphism group is
   isomorphic to `Equiv.Perm (Fin 5)` (of order `120`), and for any normal subgroup
   $N \trianglelefteq G$ with $N \simeq^* A_5$, the quotient $G / C_G(N)$ is isomorphic to $A_5$
   or `Equiv.Perm (Fin 5)`.

## Main results

* `PaperLib.Group.four_dvd_natCard_of_even_isNonabelianSimple`: every nonabelian finite simple
  group of even order has order divisible by `4`.
* `PaperLib.Group.not_isSimpleGroup_of_natCard_eq_84`: no finite group of order `84` is simple.
* `PaperLib.Group.natCard_sylow_two_alternatingGroup_fin_five`,
  `PaperLib.Group.mulAut_alternatingGroup_fin_five_mulEquiv`,
  `PaperLib.Group.natCard_mulAut_alternatingGroup_fin_five`,
  `PaperLib.Group.quotient_centralizer_mulEquiv_alternatingGroup_or_perm_five`: Sylow `2`-count,
  $\mathrm{Aut}(A_5) \simeq \mathrm{Sym}(5)$, and the normal-$A_5$ centralizer-quotient dichotomy.

## Implementation notes

All public declarations live under `namespace PaperLib.Group` inside a plain `public section` and
are proved unconditionally under standard Lean axioms.

## References

* D. J. S. Robinson, *A Course in the Theory of Groups*, Springer Nature, 1996,
  `doi:10.1007/978-1-4419-8594-1`.
* I. M. Isaacs, *Finite Group Theory*, American Mathematical Society, 2008,
  `doi:10.1090/gsm/092`.

## Tags

finite simple groups, Sylow subgroups, alternating group, automorphism group, small order
-/

public section

open Subgroup Equiv

namespace PaperLib.Group

section EvenOrderAndEightyFour

/-- Every nonabelian finite simple group of even order has order divisible by `4`. -/
theorem four_dvd_natCard_of_even_isNonabelianSimple {G : Type*} [Group G] [Finite G]
    [IsSimpleGroup G] (hnc : ¬ IsMulCommutative G) (h2 : 2 ∣ Nat.card G) :
    4 ∣ Nat.card G := by
  classical
  cases nonempty_fintype G
  by_contra h4
  -- Step 1: Show `|G| / 2` is odd and pick an involution `t ∈ G` by Cauchy's theorem.
  have hodd : Odd (Nat.card G / 2) := by
    obtain ⟨m, hm⟩ := h2
    have hm_odd : m % 2 = 1 := by
      by_contra h
      exact h4 ⟨m / 2, by omega⟩
    rw [hm, Nat.mul_div_cancel_left _ (by decide : 0 < 2)]
    exact Nat.odd_iff.mpr hm_odd
  have h2_fintype : 2 ∣ Fintype.card G := by rwa [← Nat.card_eq_fintype_card]
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨t, ht⟩ := exists_prime_orderOf_dvd_card 2 h2_fintype
  have ht1 : t ≠ 1 := by
    intro h1
    rw [h1, orderOf_one] at ht
    omega
  have ht2 : t ^ 2 = 1 := ht ▸ pow_orderOf_eq_one t
  -- Step 2: Under the left regular action `φ`, `φ t` is a fixed-point-free involution of odd
  -- half-order, so `Perm.sign ∘ φ : G →* ℤˣ` is nontrivial, forcing `G` abelian via simplicity.
  let φ : G →* Perm G := MulAction.toPermHom G G
  have hφt2 : φ t ^ 2 = 1 := by rw [← map_pow, ht2, map_one]
  have hfix_empty : IsEmpty (Function.fixedPoints (φ t)) := by
    refine ⟨fun ⟨x, hx⟩ ↦ ht1 ?_⟩
    change t * x = x at hx
    exact mul_right_cancel (b := x) (by simpa using hx)
  have hsign : Perm.sign (φ t) = -1 := by
    have hfix0 : Fintype.card (Function.fixedPoints (φ t)) = 0 := Fintype.card_eq_zero
    rw [Perm.sign_of_pow_two_eq_one hφt2, hfix0, Nat.sub_zero, ← Nat.card_eq_fintype_card]
    exact hodd.neg_one_pow
  let ψ : G →* ℤˣ := Perm.sign.comp φ
  have hψt : ψ t = -1 := hsign
  have hker_ne_top : ψ.ker ≠ ⊤ := by
    intro htop
    have hmem : t ∈ ψ.ker := htop ▸ Subgroup.mem_top t
    rw [MonoidHom.mem_ker, hψt] at hmem
    exact absurd hmem (by decide)
  have hker_bot : ψ.ker = ⊥ :=
    (IsSimpleGroup.eq_bot_or_eq_top_of_normal ψ.ker).resolve_right hker_ne_top
  have hinj : Function.Injective ψ := (MonoidHom.ker_eq_bot_iff ψ).mp hker_bot
  exact hnc ⟨⟨fun a b ↦ hinj (by rw [map_mul, map_mul, mul_comm])⟩⟩

private lemma pow_factorization_eq_of_dvd_of_not_dvd {p n k : ℕ} (hp : p.Prime) (hn : n ≠ 0)
    (h1 : p ^ k ∣ n) (h2 : ¬ p ^ (k + 1) ∣ n) : p ^ n.factorization p = p ^ k := by
  have hle : k ≤ n.factorization p := (hp.pow_dvd_iff_le_factorization hn).mp h1
  have hlt : ¬ k + 1 ≤ n.factorization p := fun h ↦
    h2 ((hp.pow_dvd_iff_le_factorization hn).mpr h)
  have heq : n.factorization p = k := by omega
  rw [heq]

/-- No finite group of order `84` is simple. -/
theorem not_isSimpleGroup_of_natCard_eq_84 {G : Type*} [Group G] [Finite G]
    (hcard : Nat.card G = 84) : ¬ IsSimpleGroup G := by
  intro hsimple
  have : Fact (Nat.Prime 7) := ⟨by decide⟩
  obtain ⟨P⟩ : Nonempty (Sylow 7 G) := inferInstance
  have hP7 : Nat.card P = 7 := by
    rw [P.card_eq_multiplicity, hcard]
    exact pow_factorization_eq_of_dvd_of_not_dvd (k := 1) (by decide : Nat.Prime 7)
      (by decide) (by decide) (by decide)
  have hidx : P.toSubgroup.index = 12 := by
    have hmul := Subgroup.card_mul_index P.toSubgroup
    rw [hP7, hcard] at hmul
    omega
  have hdvd : Nat.card (Sylow 7 G) ∣ 12 := hidx ▸ P.card_dvd_index
  have hmod : Nat.card (Sylow 7 G) ≡ 1 [MOD 7] := card_sylow_modEq_one 7 G
  have hn7_eq1 : Nat.card (Sylow 7 G) = 1 := by
    have hle := Nat.le_of_dvd (by decide) hdvd
    have hpos : 0 < Nat.card (Sylow 7 G) := Nat.card_pos
    rw [Nat.ModEq] at hmod
    interval_cases Nat.card (Sylow 7 G) <;> simp_all
  have : Subsingleton (Sylow 7 G) := (Nat.card_eq_one_iff_unique.mp hn7_eq1).1
  have := P.normal_of_subsingleton
  rcases hsimple.eq_bot_or_eq_top_of_normal P.toSubgroup with hbot | htop
  · rw [hbot, Subgroup.card_bot] at hP7
    omega
  · rw [htop, Subgroup.card_top, hcard] at hP7
    omega

end EvenOrderAndEightyFour

section AutAlternatingFive

private lemma natCard_alternatingGroup_fin_five :
    Nat.card (alternatingGroup (Fin 5)) = 60 := by
  rw [nat_card_alternatingGroup, Nat.card_fin]
  decide

private lemma natCard_perm_fin_five : Nat.card (Perm (Fin 5)) = 120 := by
  rw [Nat.card_perm, Nat.card_fin]
  decide

/-- The alternating group `A₅` has exactly `5` Sylow `2`-subgroups. -/
theorem natCard_sylow_two_alternatingGroup_fin_five :
    Nat.card (Sylow 2 (alternatingGroup (Fin 5))) = 5 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have : IsSimpleGroup (alternatingGroup (Fin 5)) :=
    alternatingGroup.isSimpleGroup (by simp)
  have hA5 : Nat.card (alternatingGroup (Fin 5)) = 60 := natCard_alternatingGroup_fin_five
  have hP2 : ∀ P : Sylow 2 (alternatingGroup (Fin 5)), Nat.card P = 4 := fun P ↦ by
    rw [P.card_eq_multiplicity, hA5]
    exact pow_factorization_eq_of_dvd_of_not_dvd (k := 2) Nat.prime_two
      (by decide) (by decide) (by decide)
  -- Step 1: Realize the Klein four-subgroup on `{1, 2, 3, 4} ⊆ Fin 5` as a Sylow `2`-subgroup
  -- `P₀` of `A₅`, normalized by the point stabilizer `H ≃ A₄` of `0` (index `5`).
  let s : Finset (Fin 5) := Finset.univ.erase 0
  have hs : s.card = 4 := by decide
  let K : Subgroup (alternatingGroup (Fin 5)) :=
    (alternatingGroup.kleinFour s).map (alternatingGroup.ofSubtype s)
  have hKcard : Nat.card K = 4 := by
    rw [Subgroup.card_map_of_injective alternatingGroup.ofSubtype_injective,
      alternatingGroup.kleinFour_card_of_card_eq_four (by simp [hs])]
  let P₀ : Sylow 2 (alternatingGroup (Fin 5)) :=
    Sylow.ofCard K (by
      obtain ⟨P⟩ : Nonempty (Sylow 2 (alternatingGroup (Fin 5))) := inferInstance
      rw [← P.card_eq_multiplicity, hP2 P, hKcard])
  have hP₀_coe : (P₀ : Subgroup (alternatingGroup (Fin 5))) = K := Sylow.coe_ofCard _ _
  let H : Subgroup (alternatingGroup (Fin 5)) := (alternatingGroup.ofSubtype s).range
  have hHcard : Nat.card H = 12 := by
    have h1 := Nat.card_congr
      (Subgroup.equivMapOfInjective (⊤ : Subgroup (alternatingGroup s))
        (alternatingGroup.ofSubtype s) alternatingGroup.ofSubtype_injective).symm.toEquiv
    rw [← MonoidHom.range_eq_map] at h1
    rw [h1, Subgroup.card_top, alternatingGroup.card_of_card_eq_four (by simp [hs])]
  have hH_le_norm : H ≤ Subgroup.normalizer (P₀ : Set (alternatingGroup (Fin 5))) := by
    rintro g ⟨x, rfl⟩ k
    have hnorm := alternatingGroup.normal_kleinFour (α := s) (by simp [hs])
    change k ∈ (P₀ : Subgroup (alternatingGroup (Fin 5))) ↔
      alternatingGroup.ofSubtype s x * k * (alternatingGroup.ofSubtype s x)⁻¹ ∈
        (P₀ : Subgroup (alternatingGroup (Fin 5)))
    rw [hP₀_coe]
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨x * y * x⁻¹, hnorm.conj_mem y hy x, by simp [map_mul, map_inv]⟩
    · rintro ⟨y, hy, heq⟩
      have hk : k = alternatingGroup.ofSubtype s (x⁻¹ * y * x) := by
        calc k = alternatingGroup.ofSubtype s x⁻¹ *
              (alternatingGroup.ofSubtype s x * k * (alternatingGroup.ofSubtype s x)⁻¹) *
              alternatingGroup.ofSubtype s x := by
                rw [map_inv]; group
          _ = alternatingGroup.ofSubtype s x⁻¹ * alternatingGroup.ofSubtype s y *
              alternatingGroup.ofSubtype s x := by rw [← heq]
          _ = alternatingGroup.ofSubtype s (x⁻¹ * y * x) := by simp [map_mul]
      refine ⟨x⁻¹ * y * x, ?_, hk.symm⟩
      simpa using hnorm.conj_mem y hy x⁻¹
  -- Step 2: Deduce `n₂ ∣ 5`, and rule out `n₂ = 1` by simplicity of `A₅`.
  have hH_idx : H.index = 5 := by
    have hmul := Subgroup.card_mul_index H
    rw [hHcard, hA5] at hmul
    omega
  have hdvd5 : Nat.card (Sylow 2 (alternatingGroup (Fin 5))) ∣ 5 := by
    rw [P₀.card_eq_index_normalizer]
    have hdv := Subgroup.index_dvd_of_le hH_le_norm
    rwa [hH_idx] at hdv
  have hne1 : Nat.card (Sylow 2 (alternatingGroup (Fin 5))) ≠ 1 := by
    intro h1
    have : Subsingleton (Sylow 2 (alternatingGroup (Fin 5))) :=
      (Nat.card_eq_one_iff_unique.mp h1).1
    have := P₀.normal_of_subsingleton
    rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal P₀.toSubgroup with hbot | htop
    · have hP₀_card := hP2 P₀
      rw [hbot, Subgroup.card_bot] at hP₀_card
      omega
    · have hP₀_card := hP2 P₀
      rw [htop, Subgroup.card_top, hA5] at hP₀_card
      omega
  exact (Nat.prime_five.eq_one_or_self_of_dvd _ hdvd5).resolve_left hne1

/-- Conjugation by `Perm (Fin 5)` on the normal subgroup `alternatingGroup (Fin 5)` is injective. -/
private lemma conjNormal_perm_fin_five_injective :
    Function.Injective (MulAut.conjNormal (H := alternatingGroup (Fin 5)) :
      Perm (Fin 5) →* MulAut (alternatingGroup (Fin 5))) := by
  rw [← MonoidHom.ker_eq_bot_iff, eq_bot_iff]
  intro σ hσ
  rw [MonoidHom.mem_ker] at hσ
  rw [Subgroup.mem_bot]
  apply Equiv.ext
  intro i
  change σ i = i
  by_contra hne
  have hcard : ({i, σ i}ᶜ : Finset (Fin 5)).card = 3 := by
    rw [Finset.card_compl, Finset.card_pair (Ne.symm hne), Fintype.card_fin]
  obtain ⟨j, hj⟩ := Finset.card_pos.mp (by omega : 0 < ({i, σ i}ᶜ : Finset (Fin 5)).card)
  have hj' : j ≠ i ∧ j ≠ σ i := by
    simpa [Finset.mem_compl, Finset.mem_insert, Finset.mem_singleton, not_or] using hj
  have hcard2 : ({i, σ i, j}ᶜ : Finset (Fin 5)).card = 2 := by
    rw [Finset.card_compl, Fintype.card_fin]
    have h3 : ({i, σ i, j} : Finset (Fin 5)).card = 3 := by
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
      · simp [hj'.2.symm]
      · simp [Ne.symm hne, hj'.1.symm]
    omega
  obtain ⟨k, hk⟩ := Finset.card_pos.mp (by omega : 0 < ({i, σ i, j}ᶜ : Finset (Fin 5)).card)
  have hk' : k ≠ i ∧ k ≠ σ i ∧ k ≠ j := by
    simpa [Finset.mem_compl, Finset.mem_insert, Finset.mem_singleton, not_or] using hk
  let τ : Perm (Fin 5) := Equiv.swap i j * Equiv.swap j k
  have hτ_mem : τ ∈ alternatingGroup (Fin 5) := by
    rw [Perm.mem_alternatingGroup, map_mul, Perm.sign_swap hj'.1.symm, Perm.sign_swap hk'.2.2.symm]
    rfl
  have hcomm : σ * τ * σ⁻¹ = τ := by
    have h1 := congrArg
      (fun f : MulAut (alternatingGroup (Fin 5)) ↦ (f ⟨τ, hτ_mem⟩ : Perm (Fin 5))) hσ
    simpa [MulAut.conjNormal_apply] using h1
  have hτ_fix : τ (σ i) = σ i := by
    simp only [τ, Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hj'.2.symm hk'.2.1.symm,
      Equiv.swap_apply_of_ne_of_ne hne hj'.2.symm]
  have hτ_i : τ i = j := by
    simp only [τ, Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hj'.1.symm hk'.1.symm,
      Equiv.swap_apply_left]
  have hconj_val : (σ * τ * σ⁻¹) (σ i) = σ j := by
    simp [Perm.mul_apply, hτ_i]
  rw [hcomm, hτ_fix] at hconj_val
  exact hj'.1 (σ.injective hconj_val.symm)

/-- The permutation action of `MulAut (alternatingGroup (Fin 5))` on `Sylow 2 A₅` is injective. -/
private lemma sylowTwo_toPermHom_injective :
    Function.Injective
      (MulAction.toPermHom (MulAut (alternatingGroup (Fin 5)))
        (Sylow 2 (alternatingGroup (Fin 5)))) := by
  classical
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have : IsSimpleGroup (alternatingGroup (Fin 5)) :=
    alternatingGroup.isSimpleGroup (by simp)
  let A := alternatingGroup (Fin 5)
  let ψ : MulAut A →* Perm (Sylow 2 A) := MulAction.toPermHom (MulAut A) (Sylow 2 A)
  rw [← MonoidHom.ker_eq_bot_iff, eq_bot_iff]
  intro α hα
  rw [MonoidHom.mem_ker] at hα
  rw [Subgroup.mem_bot]
  let K : Subgroup A := ⨅ P : Sylow 2 A, Subgroup.normalizer (P : Set A)
  have hK_norm : K.Normal := by
    constructor
    intro x hx g
    rw [Subgroup.mem_iInf] at hx ⊢
    intro P
    have h1 := hx (g⁻¹ • P)
    rw [← Sylow.smul_eq_iff_mem_normalizer] at h1 ⊢
    rw [mul_smul, mul_smul, h1, smul_inv_smul]
  have hK_ne_top : K ≠ ⊤ := by
    intro htop
    obtain ⟨P⟩ : Nonempty (Sylow 2 A) := inferInstance
    have hNtop : Subgroup.normalizer (P : Set A) = ⊤ :=
      top_le_iff.mp (htop ▸ iInf_le (fun Q : Sylow 2 A ↦ Subgroup.normalizer (Q : Set A)) P)
    have hcard1 : Nat.card (Sylow 2 A) = 1 := by
      rw [P.card_eq_index_normalizer, hNtop, Subgroup.index_top]
    have hcard5 : Nat.card (Sylow 2 A) = 5 := natCard_sylow_two_alternatingGroup_fin_five
    omega
  have hK_bot : K = ⊥ :=
    (IsSimpleGroup.eq_bot_or_eq_top_of_normal K).resolve_right hK_ne_top
  apply MulEquiv.ext
  intro g
  have hmemK : g⁻¹ * α g ∈ K := by
    rw [Subgroup.mem_iInf]
    intro P
    rw [← Sylow.smul_eq_iff_mem_normalizer]
    have hα_fix : ∀ Q : Sylow 2 A, α • Q = Q := fun Q ↦ by
      have hQ := congrArg (fun f : Perm (Sylow 2 A) ↦ f Q) hα
      simpa [ψ, MulAction.toPermHom_apply] using hQ
    have hconj_eq : MulAut.conj (α g) = α * MulAut.conj g * α⁻¹ := by
      ext x
      simp [MulAut.conj_apply]
    calc (g⁻¹ * α g) • P = g⁻¹ • ((α g) • P) := by rw [mul_smul]
      _ = g⁻¹ • (MulAut.conj (α g) • P) := rfl
      _ = g⁻¹ • ((α * MulAut.conj g * α⁻¹) • P) := by rw [hconj_eq]
      _ = g⁻¹ • (α • (MulAut.conj g • (α⁻¹ • P))) := by rw [mul_smul, mul_smul]
      _ = g⁻¹ • (α • (g • (α⁻¹ • P))) := rfl
      _ = g⁻¹ • (g • (α⁻¹ • P)) := by rw [hα_fix]
      _ = α⁻¹ • P := inv_smul_smul g (α⁻¹ • P)
      _ = P := by
        have hP := congrArg (fun Q : Sylow 2 A ↦ α⁻¹ • Q) (hα_fix P)
        simpa [inv_smul_smul] using hP.symm
  rw [hK_bot, Subgroup.mem_bot] at hmemK
  exact (eq_of_inv_mul_eq_one hmemK).symm

/-- The automorphism group of `alternatingGroup (Fin 5)` is isomorphic to `Equiv.Perm (Fin 5)`. -/
theorem mulAut_alternatingGroup_fin_five_mulEquiv :
    Nonempty (MulAut (alternatingGroup (Fin 5)) ≃* Perm (Fin 5)) := by
  classical
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  -- Step 1: Identify `Perm (Sylow 2 A₅) ≃* Perm (Fin 5)` using `|Syl₂(A₅)| = 5`.
  let A := alternatingGroup (Fin 5)
  let eSylow : Sylow 2 A ≃ Fin 5 :=
    Finite.equivFinOfCardEq natCard_sylow_two_alternatingGroup_fin_five
  let ePerm : Perm (Sylow 2 A) ≃* Perm (Fin 5) :=
    { toEquiv := Equiv.permCongr eSylow
      map_mul' := fun a b ↦ by ext x; simp [Equiv.permCongr_apply] }
  let Φ : MulAut A →* Perm (Fin 5) :=
    ePerm.toMonoidHom.comp (MulAction.toPermHom (MulAut A) (Sylow 2 A))
  have hΦ_inj : Function.Injective Φ := ePerm.injective.comp sylowTwo_toPermHom_injective
  -- Step 2: Compare cardinalities using the injective conjugation map `Perm (Fin 5) →* MulAut A₅`
  -- to obtain bijectivity of `Φ`.
  have hle : Nat.card (MulAut A) ≤ 120 := by
    rw [← natCard_perm_fin_five]
    exact Nat.card_le_card_of_injective Φ hΦ_inj
  have hge : 120 ≤ Nat.card (MulAut A) := by
    rw [← natCard_perm_fin_five]
    exact Nat.card_le_card_of_injective _ conjNormal_perm_fin_five_injective
  have hcard_eq : Nat.card (MulAut A) = Nat.card (Perm (Fin 5)) := by
    rw [natCard_perm_fin_five]; omega
  cases nonempty_fintype (MulAut A)
  have hΦ_bij : Function.Bijective Φ :=
    (Fintype.bijective_iff_injective_and_card Φ).mpr
      ⟨hΦ_inj, by rwa [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card]⟩
  exact ⟨MulEquiv.ofBijective Φ hΦ_bij⟩

/-- The automorphism group of `alternatingGroup (Fin 5)` has order `120`. -/
theorem natCard_mulAut_alternatingGroup_fin_five :
    Nat.card (MulAut (alternatingGroup (Fin 5))) = 120 := by
  obtain ⟨e⟩ := mulAut_alternatingGroup_fin_five_mulEquiv
  rw [Nat.card_congr e.toEquiv, natCard_perm_fin_five]

/-- If `N` is a normal subgroup of a group `G` isomorphic to `alternatingGroup (Fin 5)`,
then `G ⧸ Subgroup.centralizer (N : Set G)` is isomorphic to `alternatingGroup (Fin 5)` or to
`Equiv.Perm (Fin 5)`. -/
theorem quotient_centralizer_mulEquiv_alternatingGroup_or_perm_five {G : Type*} [Group G]
    (N : Subgroup G) [N.Normal] (e : N ≃* alternatingGroup (Fin 5)) :
    Nonempty ((G ⧸ Subgroup.centralizer (N : Set G)) ≃* alternatingGroup (Fin 5)) ∨
      Nonempty ((G ⧸ Subgroup.centralizer (N : Set G)) ≃* Perm (Fin 5)) := by
  classical
  obtain ⟨eAut⟩ := mulAut_alternatingGroup_fin_five_mulEquiv
  -- Step 1: Form `θ : G →* Perm (Fin 5)` via conjugation on `N` and identify `θ.ker = C_G(N)`.
  let θ : G →* Perm (Fin 5) :=
    eAut.toMonoidHom.comp ((MulAut.congr e).toMonoidHom.comp (MulAut.conjNormal (H := N)))
  have hker : θ.ker = Subgroup.centralizer (N : Set G) := by
    ext g
    simp only [θ, MonoidHom.mem_ker, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
      MulEquiv.map_eq_one_iff, Subgroup.mem_centralizer_iff]
    constructor
    · intro hg n hn
      have h1 := congrArg (fun f : MulAut N ↦ (f ⟨n, hn⟩ : G)) hg
      simp only [MulAut.conjNormal_apply, MulAut.one_apply] at h1
      calc n * g = (g * n * g⁻¹) * g := by rw [h1]
        _ = g * n := by group
    · intro hcomm
      ext ⟨n, hn⟩
      simp only [MulAut.conjNormal_apply, MulAut.one_apply]
      calc g * n * g⁻¹ = (n * g) * g⁻¹ := by rw [hcomm n hn]
        _ = n := by group
  -- Step 2: Since `Z(A₅) = ⊥`, `θ|_N` is injective, forcing `|θ.range| ∈ {60, 120}`.
  have hcenter : Subgroup.center (alternatingGroup (Fin 5)) = ⊥ :=
    alternatingGroup.center_eq_bot (by simp)
  have hN_inj : Function.Injective (θ.comp N.subtype) := by
    rw [← MonoidHom.ker_eq_bot_iff, eq_bot_iff]
    intro x hx
    rw [MonoidHom.mem_ker, MonoidHom.comp_apply, Subgroup.coe_subtype,
      ← MonoidHom.mem_ker, hker, Subgroup.mem_centralizer_iff] at hx
    rw [Subgroup.mem_bot]
    apply e.injective
    rw [map_one, ← Subgroup.mem_bot, ← hcenter, Subgroup.mem_center_iff]
    intro y
    obtain ⟨z, rfl⟩ := e.surjective y
    rw [← map_mul, ← map_mul]
    congr 1
    exact Subtype.ext (hx z.1 z.2)
  have h60_dvd : 60 ∣ Nat.card θ.range := by
    have hle : (θ.comp N.subtype).range ≤ θ.range := by
      rintro y ⟨x, rfl⟩; exact ⟨x.1, rfl⟩
    have hcard_img : Nat.card (θ.comp N.subtype).range = 60 := by
      have h1 := Nat.card_congr
        (Subgroup.equivMapOfInjective (⊤ : Subgroup N) (θ.comp N.subtype) hN_inj).symm.toEquiv
      rw [← MonoidHom.range_eq_map] at h1
      rw [h1, Subgroup.card_top, Nat.card_congr e.toEquiv, natCard_alternatingGroup_fin_five]
    rw [← hcard_img]
    exact Subgroup.card_dvd_of_le hle
  have hdvd120 : Nat.card θ.range ∣ 120 := by
    rw [← natCard_perm_fin_five]
    exact Subgroup.card_subgroup_dvd_card θ.range
  have hcard_cases : Nat.card θ.range = 60 ∨ Nat.card θ.range = 120 := by
    obtain ⟨k, hk⟩ := h60_dvd
    have hle : k ≤ 2 := by
      have h120 := Nat.le_of_dvd (by decide) hdvd120
      omega
    have hk_pos : 0 < k := by
      have hpos : 0 < Nat.card θ.range := Nat.card_pos
      omega
    interval_cases k
    · left; omega
    · right; omega
  -- Step 3: Match `θ.range` with `A₅` (index `2`, nontrivial normal) or `Perm (Fin 5)`.
  have hquot_equiv : (G ⧸ Subgroup.centralizer (N : Set G)) ≃* θ.range :=
    (QuotientGroup.quotientMulEquivOfEq hker.symm).trans (QuotientGroup.quotientKerEquivRange θ)
  rcases hcard_cases with h60 | h120
  · left
    have hidx2 : θ.range.index = 2 := by
      have hmul := Subgroup.card_mul_index θ.range
      rw [h60, natCard_perm_fin_five] at hmul
      omega
    have := Subgroup.normal_of_index_eq_two hidx2
    have hnt : Nontrivial θ.range := Finite.one_lt_card_iff_nontrivial.mp (by omega)
    have hA_le : alternatingGroup (Fin 5) ≤ θ.range :=
      Perm.alternatingGroup_le_of_normal (by simp) hnt
    have hEq : θ.range = alternatingGroup (Fin 5) :=
      (Subgroup.eq_of_le_of_card_ge hA_le
        (by rw [natCard_alternatingGroup_fin_five, h60])).symm
    exact ⟨hquot_equiv.trans (MulEquiv.subgroupCongr hEq)⟩
  · right
    have htop : θ.range = ⊤ :=
      Subgroup.eq_top_of_card_eq θ.range (h120.trans natCard_perm_fin_five.symm)
    exact ⟨hquot_equiv.trans ((MulEquiv.subgroupCongr htop).trans Subgroup.topEquiv)⟩

end AutAlternatingFive

section NonVacuityExamples

example : 4 ∣ Nat.card (alternatingGroup (Fin 5)) := by
  have : IsSimpleGroup (alternatingGroup (Fin 5)) :=
    alternatingGroup.isSimpleGroup (by simp)
  have hnc : ¬ IsMulCommutative (alternatingGroup (Fin 5)) := fun hc ↦ by
    have hle := alternatingGroup.isMulCommutative_iff_card_le_three.mp hc
    simp at hle
  exact four_dvd_natCard_of_even_isNonabelianSimple hnc
    ⟨30, natCard_alternatingGroup_fin_five⟩

example :
    Nonempty (((alternatingGroup (Fin 5)) ⧸
        Subgroup.centralizer ((⊤ : Subgroup (alternatingGroup (Fin 5))) :
          Set (alternatingGroup (Fin 5)))) ≃* alternatingGroup (Fin 5)) ∨
      Nonempty (((alternatingGroup (Fin 5)) ⧸
        Subgroup.centralizer ((⊤ : Subgroup (alternatingGroup (Fin 5))) :
          Set (alternatingGroup (Fin 5)))) ≃* Perm (Fin 5)) :=
  quotient_centralizer_mulEquiv_alternatingGroup_or_perm_five ⊤ Subgroup.topEquiv

example :
    Nonempty ((Perm (Fin 5) ⧸
        Subgroup.centralizer (alternatingGroup (Fin 5) : Set (Perm (Fin 5)))) ≃*
          alternatingGroup (Fin 5)) ∨
      Nonempty ((Perm (Fin 5) ⧸
        Subgroup.centralizer (alternatingGroup (Fin 5) : Set (Perm (Fin 5)))) ≃* Perm (Fin 5)) :=
  quotient_centralizer_mulEquiv_alternatingGroup_or_perm_five
    (alternatingGroup (Fin 5)) (MulEquiv.refl _)

end NonVacuityExamples

end PaperLib.Group
