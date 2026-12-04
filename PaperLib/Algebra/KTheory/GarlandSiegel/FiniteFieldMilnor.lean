/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Algebra.KTheory.GarlandSiegel.SteinbergBarComplex
public import Mathlib.Algebra.Field.ZMod

import Mathlib.Algebra.Ring.Int.Parity
import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.RingTheory.IntegralDomain
import Mathlib.Tactic.Ring

/-!
# Milnor Symbol Antisymmetry and Steinberg's Vanishing Theorem over Finite Fields

Establishes under standard Lean axioms (`[propext, Classical.choice, Quot.sound]`, `0` megatheorems)
Milnor symbol antisymmetry over arbitrary fields and Steinberg's degree-two Milnor vanishing theorem
over finite fields and number-field residue fields, following J. Milnor (*Introduction to Algebraic
K-Theory*, Lemma 9.8 and Corollary 9.9) and R. Steinberg (1962):

1. **Milnor Symbol Anti-Diagonal Vanishing, Antisymmetry, and `2`-Torsion**:
   `{u, -u} = 0`, `{u, w} + {w, u} = 0`, and `2 • {u, u} = 0` in `PureMilnor K` over any field `K`.
2. **Steinberg's Finite-Field Vanishing Theorem (`pureMilnor_subsingleton`)**:
   `Subsingleton (PureMilnor k)` for every finite field `k`, together with number-field residue
   vanishing `residue_pureMilnor_zero` at every height-one prime `v` of `𝓞 F₀`.
-/

public noncomputable section

open IsDedekindDomain NumberField
open PaperLib.Algebra.KTheory.GarlandSiegel.SteinbergBarComplex
open scoped BigOperators NumberField

namespace PaperLib.Algebra.KTheory.GarlandSiegel.FiniteFieldMilnor

universe u

/-! ### 1. Bilinearity, Steinberg Relations, and Symbol Spanning in `PureMilnor` -/

private theorem pureMilnorSym_mul_left (K : Type u) [Field K] (a₁ a₂ b : Kˣ) :
    pureMilnorSym K (a₁ * a₂) b = pureMilnorSym K a₁ b + pureMilnorSym K a₂ b := by
  have hrel :
      Finsupp.single (a₁ * a₂, b) (1 : ℤ) -
        Finsupp.single (a₁, b) 1 - Finsupp.single (a₂, b) 1 ∈ milnorRelGroup K :=
    AddSubgroup.subset_closure (Or.inl (Or.inl ⟨a₁, a₂, b, rfl⟩))
  have hq :
      QuotientAddGroup.mk' (milnorRelGroup K)
        (Finsupp.single (a₁ * a₂, b) (1 : ℤ) -
          Finsupp.single (a₁, b) 1 - Finsupp.single (a₂, b) 1) = 0 := by
    rw [QuotientAddGroup.mk'_apply, QuotientAddGroup.eq_zero_iff]
    exact hrel
  rw [map_sub, map_sub, sub_sub] at hq
  exact sub_eq_zero.mp hq

private theorem pureMilnorSym_mul_right (K : Type u) [Field K] (a b₁ b₂ : Kˣ) :
    pureMilnorSym K a (b₁ * b₂) = pureMilnorSym K a b₁ + pureMilnorSym K a b₂ := by
  have hrel :
      Finsupp.single (a, b₁ * b₂) (1 : ℤ) -
        Finsupp.single (a, b₁) 1 - Finsupp.single (a, b₂) 1 ∈ milnorRelGroup K :=
    AddSubgroup.subset_closure (Or.inl (Or.inr ⟨a, b₁, b₂, rfl⟩))
  have hq :
      QuotientAddGroup.mk' (milnorRelGroup K)
        (Finsupp.single (a, b₁ * b₂) (1 : ℤ) -
          Finsupp.single (a, b₁) 1 - Finsupp.single (a, b₂) 1) = 0 := by
    rw [QuotientAddGroup.mk'_apply, QuotientAddGroup.eq_zero_iff]
    exact hrel
  rw [map_sub, map_sub, sub_sub] at hq
  exact sub_eq_zero.mp hq

private theorem pureMilnorSym_steinberg (K : Type u) [Field K] (a : Kˣ)
    (ha : (1 : K) - (a : K) ≠ 0) :
    pureMilnorSym K a (Units.mk0 ((1 : K) - (a : K)) ha) = 0 := by
  have hrel :
      Finsupp.single (a, Units.mk0 ((1 : K) - (a : K)) ha) (1 : ℤ) ∈ milnorRelGroup K :=
    AddSubgroup.subset_closure (Or.inr ⟨a, ha, rfl⟩)
  change QuotientAddGroup.mk' (milnorRelGroup K)
      (Finsupp.single (a, Units.mk0 ((1 : K) - (a : K)) ha) 1) = 0
  rw [QuotientAddGroup.mk'_apply, QuotientAddGroup.eq_zero_iff]
  exact hrel

private theorem pureMilnorSym_one_left (K : Type u) [Field K] (b : Kˣ) :
    pureMilnorSym K 1 b = 0 := by
  have h := pureMilnorSym_mul_left K 1 1 b
  rw [one_mul] at h
  exact add_left_cancel (h.symm.trans (add_zero _).symm)

private theorem pureMilnorSym_one_right (K : Type u) [Field K] (a : Kˣ) :
    pureMilnorSym K a 1 = 0 := by
  have h := pureMilnorSym_mul_right K a 1 1
  rw [one_mul] at h
  exact add_left_cancel (h.symm.trans (add_zero _).symm)

private theorem pureMilnorSym_inv_left (K : Type u) [Field K] (a b : Kˣ) :
    pureMilnorSym K a⁻¹ b = -pureMilnorSym K a b := by
  refine eq_neg_of_add_eq_zero_left ?_
  rw [← pureMilnorSym_mul_left, inv_mul_cancel, pureMilnorSym_one_left]

private theorem pureMilnorSym_inv_right (K : Type u) [Field K] (a b : Kˣ) :
    pureMilnorSym K a b⁻¹ = -pureMilnorSym K a b := by
  refine eq_neg_of_add_eq_zero_left ?_
  rw [← pureMilnorSym_mul_right, inv_mul_cancel, pureMilnorSym_one_right]

private theorem pureMilnorSym_pow_left (K : Type u) [Field K] (a b : Kˣ) :
    ∀ n : ℕ, pureMilnorSym K (a ^ n) b = n • pureMilnorSym K a b
  | 0 => by rw [pow_zero, zero_smul, pureMilnorSym_one_left]
  | n + 1 => by
    rw [pow_succ, pureMilnorSym_mul_left, pureMilnorSym_pow_left K a b n, add_nsmul, one_nsmul]

private theorem pureMilnorSym_pow_right (K : Type u) [Field K] (a b : Kˣ) :
    ∀ n : ℕ, pureMilnorSym K a (b ^ n) = n • pureMilnorSym K a b
  | 0 => by rw [pow_zero, zero_smul, pureMilnorSym_one_right]
  | n + 1 => by
    rw [pow_succ, pureMilnorSym_mul_right, pureMilnorSym_pow_right K a b n, add_nsmul, one_nsmul]

private theorem pureMilnorSym_zpow_left (K : Type u) [Field K] (a b : Kˣ) :
    ∀ m : ℤ, pureMilnorSym K (a ^ m) b = m • pureMilnorSym K a b
  | Int.ofNat n => by
    rw [Int.ofNat_eq_natCast, zpow_natCast, natCast_zsmul, pureMilnorSym_pow_left]
  | Int.negSucc n => by
    rw [zpow_negSucc, negSucc_zsmul, pureMilnorSym_inv_left, pureMilnorSym_pow_left]

private theorem pureMilnorSym_zpow_right (K : Type u) [Field K] (a b : Kˣ) :
    ∀ m : ℤ, pureMilnorSym K a (b ^ m) = m • pureMilnorSym K a b
  | Int.ofNat n => by
    rw [Int.ofNat_eq_natCast, zpow_natCast, natCast_zsmul, pureMilnorSym_pow_right]
  | Int.negSucc n => by
    rw [zpow_negSucc, negSucc_zsmul, pureMilnorSym_inv_right, pureMilnorSym_pow_right]

private theorem eq_zero_of_pureMilnorSym_zero {K : Type u} [Field K]
    (hsym : ∀ a b : Kˣ, pureMilnorSym K a b = 0) (z : PureMilnor K) : z = 0 := by
  refine QuotientAddGroup.induction_on z fun f ↦ ?_
  change QuotientAddGroup.mk' (milnorRelGroup K) f = 0
  refine Finsupp.induction_linear f (map_zero _) (fun f₁ f₂ hf₁ hf₂ ↦ ?_) (fun p c ↦ ?_)
  · rw [map_add, hf₁, hf₂, add_zero]
  · have hsingle : Finsupp.single p c = c • Finsupp.single (p.1, p.2) (1 : ℤ) := by
      rw [Prod.mk.eta, Finsupp.smul_single, smul_eq_mul, mul_one]
    rw [hsingle, map_zsmul]
    change c • pureMilnorSym K p.1 p.2 = 0
    rw [hsym p.1 p.2, smul_zero]

/-! ### 2. Milnor Symbol Anti-Diagonal Vanishing, Antisymmetry, and `2`-Torsion -/

/-- Over any field `K`, every unit `u : Kˣ` satisfies the anti-diagonal Milnor identity
`{u, -u} = 0` in `PureMilnor K` (`\label{thm:gs-ffm-laws}`). -/
theorem pureMilnorSym_neg_self (K : Type u) [Field K] (u : Kˣ) :
    pureMilnorSym K u (-u) = 0 := by
  by_cases hu1 : (u : K) = 1
  · have hu : u = 1 := Units.ext hu1
    rw [hu, pureMilnorSym_one_left]
  · have ha : (1 : K) - (u : K) ≠ 0 := sub_ne_zero.mpr (Ne.symm hu1)
    have hb : (1 : K) - ((u⁻¹ : Kˣ) : K) ≠ 0 := by
      intro h0
      have hinv : ((u⁻¹ : Kˣ) : K) = 1 := (sub_eq_zero.mp h0).symm
      have hu_eq : (u : K) = 1 := by
        calc (u : K) = (u : K) * 1 := (mul_one _).symm
          _ = (u : K) * ((u⁻¹ : Kˣ) : K) := by rw [hinv]
          _ = 1 := u.mul_inv
      exact hu1 hu_eq
    let x : Kˣ := Units.mk0 ((1 : K) - (u : K)) ha
    let y : Kˣ := Units.mk0 ((1 : K) - ((u⁻¹ : Kˣ) : K)) hb
    have hxy : -u = x * y⁻¹ := by
      symm
      rw [mul_inv_eq_iff_eq_mul]
      apply Units.ext
      change (1 : K) - (u : K) = (-(u : K)) * ((1 : K) - ((u⁻¹ : Kˣ) : K))
      calc (1 : K) - (u : K) = -(u : K) + 1 := by ring
        _ = -(u : K) + (u : K) * ((u⁻¹ : Kˣ) : K) := by rw [u.mul_inv]
        _ = (-(u : K)) * ((1 : K) - ((u⁻¹ : Kˣ) : K)) := by ring
    rw [hxy, pureMilnorSym_mul_right]
    have hx0 : pureMilnorSym K u x = 0 := pureMilnorSym_steinberg K u ha
    have hy0 : pureMilnorSym K u y⁻¹ = 0 := by
      rw [pureMilnorSym_inv_right]
      have hu_inv : u = (u⁻¹)⁻¹ := (inv_inv u).symm
      rw [hu_inv, pureMilnorSym_inv_left, neg_neg]
      exact pureMilnorSym_steinberg K u⁻¹ hb
    rw [hx0, hy0, add_zero]

/-- Over any field `K`, Milnor symbols in `PureMilnor K` satisfy graded antisymmetry
`{u, w} + {w, u} = 0` for all `u w : Kˣ` (`\label{thm:gs-ffm-laws}`). -/
theorem pureMilnorSym_add_swap (K : Type u) [Field K] (u w : Kˣ) :
    pureMilnorSym K u w + pureMilnorSym K w u = 0 := by
  have hprod : pureMilnorSym K (u * w) (-(u * w)) = 0 :=
    pureMilnorSym_neg_self K (u * w)
  have hneg_left : -(u * w) = (-u) * w := Units.ext (neg_mul (u : K) (w : K)).symm
  have hneg_right : -(u * w) = u * (-w) := Units.ext (mul_neg (u : K) (w : K)).symm
  rw [pureMilnorSym_mul_left] at hprod
  have h1 : pureMilnorSym K u (-(u * w)) = pureMilnorSym K u w := by
    rw [hneg_left, pureMilnorSym_mul_right, pureMilnorSym_neg_self, zero_add]
  have h2 : pureMilnorSym K w (-(u * w)) = pureMilnorSym K w u := by
    rw [hneg_right, pureMilnorSym_mul_right, pureMilnorSym_neg_self, add_zero]
  rw [h1, h2] at hprod
  exact hprod

/-- Over any field `K`, every diagonal symbol `{u, u}` in `PureMilnor K` is `2`-torsion:
`2 • {u, u} = 0` (`\label{thm:gs-ffm-laws}`). -/
theorem two_smul_pureMilnorSym_self (K : Type u) [Field K] (u : Kˣ) :
    2 • pureMilnorSym K u u = 0 := by
  rw [two_nsmul]
  exact pureMilnorSym_add_swap K u u

/-! ### 3. Steinberg's Theorem `PureMilnor k = 0` over Finite Fields -/

private theorem card_squares_mul_two {k : Type u} [Field k] [Fintype kˣ] [DecidableEq kˣ]
    (hchar : (-1 : kˣ) ≠ 1) :
    (Finset.univ.image (fun x : kˣ ↦ x ^ 2)).card * 2 = (Finset.univ : Finset kˣ).card := by
  let S : Finset kˣ := Finset.univ.image (fun x : kˣ ↦ x ^ 2)
  have hfib := Finset.card_eq_sum_card_image (fun x : kˣ ↦ x ^ 2) (Finset.univ : Finset kˣ)
  have hpair : ∀ s ∈ S,
      (Finset.filter (fun x : kˣ ↦ x ^ 2 = s) Finset.univ).card = 2 := by
    intro s hs
    obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp hs
    have hy_ne : y ≠ -y := by
      intro hy
      have h1 : (1 : kˣ) = -1 := by
        calc (1 : kˣ) = y * y⁻¹ := (mul_inv_cancel y).symm
          _ = (-y) * y⁻¹ := by nth_rw 1 [hy]
          _ = -(y * y⁻¹) := neg_mul y y⁻¹
          _ = -1 := by rw [mul_inv_cancel]
      exact hchar h1.symm
    have hset : Finset.filter (fun x : kˣ ↦ x ^ 2 = y ^ 2) Finset.univ = {y, -y} := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Units.sq_eq_sq_iff_eq_or_eq_neg,
        Finset.mem_insert, Finset.mem_singleton]
    rw [hset]
    exact Finset.card_pair hy_ne
  rw [Finset.sum_congr rfl hpair, Finset.sum_const, smul_eq_mul] at hfib
  exact hfib.symm

private theorem odd_zpow_of_not_mem_squares {k : Type u} [Field k] [Fintype kˣ] [DecidableEq kˣ]
    {g u : kˣ} (hg : ∀ x : kˣ, x ∈ Subgroup.zpowers g)
    (hu : u ∉ Finset.univ.image (fun x : kˣ ↦ x ^ 2)) :
    ∃ a : ℤ, g ^ (2 * a + 1) = u := by
  obtain ⟨m, rfl⟩ := Subgroup.mem_zpowers_iff.mp (hg u)
  obtain ⟨a, ha | ha⟩ := Int.even_or_odd' m
  · exfalso
    apply hu
    rw [Finset.mem_image]
    refine ⟨g ^ a, Finset.mem_univ _, ?_⟩
    rw [ha, mul_comm 2 a, zpow_mul, zpow_two, sq]
  · exact ⟨a, by rw [ha]⟩

private theorem exists_nonsquare_one_sub {k : Type u} [Field k] [Fintype kˣ] [DecidableEq kˣ]
    (hchar : (-1 : kˣ) ≠ 1) :
    ∃ (u : kˣ) (hu : (1 : k) - (u : k) ≠ 0),
      u ∉ Finset.univ.image (fun x : kˣ ↦ x ^ 2) ∧
        Units.mk0 ((1 : k) - (u : k)) hu ∉ Finset.univ.image (fun x : kˣ ↦ x ^ 2) := by
  let S : Finset kˣ := Finset.univ.image (fun x : kˣ ↦ x ^ 2)
  let N : Finset kˣ := Finset.univ \ S
  have honeS : (1 : kˣ) ∈ S := by
    rw [Finset.mem_image]
    exact ⟨1, Finset.mem_univ 1, one_pow 2⟩
  have hcard2 : S.card * 2 = (Finset.univ : Finset kˣ).card := card_squares_mul_two hchar
  have hsdiff : N.card + S.card = (Finset.univ : Finset kˣ).card :=
    Finset.card_sdiff_add_card_eq_card (Finset.subset_univ S)
  have hNS : N.card = S.card := by omega
  let ψ : kˣ → kˣ := fun x ↦
    if hx : x = 1 then 1
    else Units.mk0 ((1 : k) - (x : k)) (sub_ne_zero.mpr fun h1 ↦ hx (Units.ext h1.symm))
  have hN_ne_one : ∀ u ∈ N, u ≠ 1 := by
    intro u hu h1
    rw [h1] at hu
    exact (Finset.mem_sdiff.mp hu).2 honeS
  have hN_ne : ∀ u ∈ N, (1 : k) - (u : k) ≠ 0 := by
    intro u hu h0
    exact hN_ne_one u hu (Units.ext (sub_eq_zero.mp h0).symm)
  have hψ_eq : ∀ (u : kˣ) (hu : u ∈ N), ψ u = Units.mk0 ((1 : k) - (u : k)) (hN_ne u hu) := by
    intro u hu
    exact dite_eq_right_of_eq_false (eq_false (hN_ne_one u hu))
  have hψ_val : ∀ u ∈ N, ((ψ u : kˣ) : k) = (1 : k) - (u : k) := by
    intro u hu
    rw [hψ_eq u hu]
    rfl
  have hψ_inj : Set.InjOn ψ (N : Set kˣ) := by
    intro u₁ hu₁ u₂ hu₂ heq
    have hv : ((ψ u₁ : kˣ) : k) = ((ψ u₂ : kˣ) : k) := congrArg Units.val heq
    rw [hψ_val u₁ hu₁, hψ_val u₂ hu₂] at hv
    exact Units.ext (sub_right_inj.mp hv)
  have hψ_ne_one : ∀ u ∈ N, ψ u ≠ 1 := by
    intro u hu h1
    have hv : ((ψ u : kˣ) : k) = 1 := congrArg Units.val h1
    rw [hψ_val u hu] at hv
    have hu0 : (u : k) = 0 := by
      calc (u : k) = 1 - ((1 : k) - (u : k)) := by ring
        _ = 1 - 1 := by rw [hv]
        _ = 0 := sub_self 1
    exact u.ne_zero hu0
  by_contra hnone
  have hsub : N.image ψ ⊆ S.erase 1 := by
    intro v hv
    obtain ⟨u, huN, rfl⟩ := Finset.mem_image.mp hv
    rw [Finset.mem_erase]
    refine ⟨hψ_ne_one u huN, ?_⟩
    have hu_notS : u ∉ S := (Finset.mem_sdiff.mp huN).2
    have hne := hN_ne u huN
    rw [hψ_eq u huN]
    by_contra hnotS
    exact hnone ⟨u, hne, hu_notS, hnotS⟩
  have hle : (N.image ψ).card ≤ (S.erase 1).card := Finset.card_le_card hsub
  have himg : (N.image ψ).card = N.card := Finset.card_image_of_injOn hψ_inj
  have herase : (S.erase 1).card + 1 = S.card := Finset.card_erase_add_one honeS
  omega

private theorem pureMilnorSym_gen_zero {k : Type u} [Field k] [Finite k]
    {g : kˣ} (hg : ∀ x : kˣ, x ∈ Subgroup.zpowers g) :
    pureMilnorSym k g g = 0 := by
  by_cases hchar : (-1 : kˣ) = 1
  · have h1 : (-1 : k) = 1 := congrArg Units.val hchar
    have hg_neg : -g = g := Units.ext (by
      calc ((-g : kˣ) : k) = -(g : k) := Units.val_neg g
        _ = (-1 : k) * (g : k) := (neg_one_mul (g : k)).symm
        _ = 1 * (g : k) := by rw [h1]
        _ = (g : k) := one_mul (g : k))
    have hneg := pureMilnorSym_neg_self k g
    rwa [hg_neg] at hneg
  · have hFinU : Finite kˣ :=
      Finite.of_injective (Units.val : kˣ → k) (fun _ _ h ↦ Units.ext h)
    let instFinU : Fintype kˣ := @Fintype.ofFinite kˣ hFinU
    let instDecU : DecidableEq kˣ := Classical.decEq kˣ
    obtain ⟨u, hu, huS, hψS⟩ := @exists_nonsquare_one_sub k _ instFinU instDecU hchar
    obtain ⟨a, ha⟩ := @odd_zpow_of_not_mem_squares k _ instFinU instDecU g u hg huS
    obtain ⟨b, hb⟩ :=
      @odd_zpow_of_not_mem_squares k _ instFinU instDecU g
        (Units.mk0 ((1 : k) - (u : k)) hu) hg hψS
    have hst : pureMilnorSym k (g ^ (2 * a + 1)) (g ^ (2 * b + 1)) = 0 := by
      rw [ha, hb]
      exact pureMilnorSym_steinberg k u hu
    rw [pureMilnorSym_zpow_left, pureMilnorSym_zpow_right, ← mul_smul] at hst
    have hodd : (2 * a + 1) * (2 * b + 1) = (2 * a * b + a + b) * 2 + 1 := by ring
    rw [hodd, add_zsmul, one_zsmul, mul_smul] at hst
    have h2 : (2 : ℤ) • pureMilnorSym k g g = 0 := by
      change ((2 : ℕ) : ℤ) • pureMilnorSym k g g = 0
      rw [natCast_zsmul]
      exact two_smul_pureMilnorSym_self k g
    rw [h2, smul_zero, zero_add] at hst
    exact hst

/-- **Steinberg's Finite-Field Milnor $K_2$ Vanishing Theorem**: for every finite field `k`, the
degree-two Milnor group `PureMilnor k` is trivial (`\label{thm:gs-ffm-steinberg}`). -/
theorem pureMilnor_subsingleton (k : Type u) [Field k] [Finite k] :
    Subsingleton (PureMilnor k) := by
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := kˣ)
  have hgg : pureMilnorSym k g g = 0 := pureMilnorSym_gen_zero hg
  have hsym : ∀ u w : kˣ, pureMilnorSym k u w = 0 := by
    intro u w
    obtain ⟨m, rfl⟩ := Subgroup.mem_zpowers_iff.mp (hg u)
    obtain ⟨n, rfl⟩ := Subgroup.mem_zpowers_iff.mp (hg w)
    rw [pureMilnorSym_zpow_left, pureMilnorSym_zpow_right, hgg, smul_zero, smul_zero]
  refine Subsingleton.intro fun x y ↦ ?_
  rw [eq_zero_of_pureMilnorSym_zero hsym x, eq_zero_of_pureMilnorSym_zero hsym y]

private theorem residue_pureMilnor_zero_aux (k : Type) [Field k] (hFin : Finite k) :
    ∀ z : PureMilnor k, z = 0 := by
  have hSub : Subsingleton (PureMilnor k) := @pureMilnor_subsingleton k _ hFin
  intro z
  exact @Subsingleton.elim (PureMilnor k) hSub z 0


/-! ### 4. Number-Field Residue Milnor Vanishing and Ground Realization -/

/-- For every number field `F₀` and height-one prime `v` of `𝓞 F₀`, the residue field
`𝓞 F₀ ⧸ v.asIdeal` is finite and `PureMilnor (𝓞 F₀ ⧸ v.asIdeal)` vanishes identically
(`\label{thm:gs-ffm-residue}`). -/
theorem residue_pureMilnor_zero (F₀ : Type) [Field F₀] [NumberField F₀]
    (v : HeightOneSpectrum (𝓞 F₀)) :
    have _ : v.asIdeal.IsMaximal := v.isMaximal
    let _ : Field (𝓞 F₀ ⧸ v.asIdeal) := Ideal.Quotient.field v.asIdeal
    Finite (𝓞 F₀ ⧸ v.asIdeal) ∧ ∀ z : PureMilnor (𝓞 F₀ ⧸ v.asIdeal), z = 0 := by
  have hFin : Finite (𝓞 F₀ ⧸ v.asIdeal) :=
    Ring.HasFiniteQuotients.finiteQuotient v.ne_bot
  have hMax : v.asIdeal.IsMaximal := v.isMaximal
  let instFld : Field (𝓞 F₀ ⧸ v.asIdeal) :=
    @Ideal.Quotient.field _ _ v.asIdeal hMax
  exact ⟨hFin, @residue_pureMilnor_zero_aux (𝓞 F₀ ⧸ v.asIdeal) instFld hFin⟩

/-- Closed `0`-binder ground witness over `ℚ` and `ZMod 2` exercising `pureMilnorSym_neg_self`,
`pureMilnorSym_add_swap`, `two_smul_pureMilnorSym_self`, and `pureMilnor_subsingleton`
(`\label{prop:gs-ffm-ground}`). -/
theorem ground_finite_field_milnor :
    pureMilnorSym ℚ 1 (-1) = 0 ∧
      pureMilnorSym ℚ 1 1 + pureMilnorSym ℚ 1 1 = 0 ∧
      2 • pureMilnorSym ℚ 1 1 = 0 ∧
      (have _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
       Subsingleton (PureMilnor (ZMod 2))) := by
  refine ⟨pureMilnorSym_neg_self ℚ 1, pureMilnorSym_add_swap ℚ 1 1,
    two_smul_pureMilnorSym_self ℚ 1, ?_⟩
  have _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  exact pureMilnor_subsingleton (ZMod 2)

end PaperLib.Algebra.KTheory.GarlandSiegel.FiniteFieldMilnor

end
