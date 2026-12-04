/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.GroupTheory.Subgroup.FuzzyGroup.TopChainRecursion
public import Mathlib.Data.ZMod.Basic

import PaperLib.GroupTheory.Subgroup.FuzzyGroup.TopChainInclusion
import Mathlib.Data.Fintype.Option
import Mathlib.Data.ZMod.Units
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination

/-!
# Top-Ended Subgroup Chain Counts for Cyclic and Rank-Two $p$-Groups

This module evaluates the number $h(G) = \mathrm{PaperLib.Subgroup.topChainCard}\,G$ of top-ended
subgroup chains (equivalently, level-order classes of fuzzy subgroups) for finite cyclic
$p$-groups $\mathbb{Z}/p^n\mathbb{Z}$ and abelian $p$-groups of the form
$\mathbb{Z}/p\mathbb{Z} \times \mathbb{Z}/p^k\mathbb{Z}$ (which degenerates to the rank-one
group $\mathbb{Z}/p\mathbb{Z} \times \mathbb{Z}/1\mathbb{Z} \simeq \mathbb{Z}/p\mathbb{Z}$
when $k = 0$).

## Main results

* `Subgroup.topChainCard_multiplicative_zmod_prime_pow`:
  $h(\mathrm{Multiplicative}(\mathrm{ZMod}\,(p^n))) = 2^n$ for any prime $p$ and $n \in \mathbb{N}$.
* `Subgroup.topChainCard_multiplicative_zmod_prime_prod_pow`:
  $h(\mathrm{Multiplicative}(\mathrm{ZMod}\,p) \times
  \mathrm{Multiplicative}(\mathrm{ZMod}\,(p^k))) = 2^k(2 + k p)$
  for any prime $p$ and $k \in \mathbb{N}$.
* `Subgroup.topChainCard_multiplicative_zmod_prime_prod_prime_pow`:
  the order-$p^n$ corollary with exponent $n - 1$ (truncated natural-number subtraction).

## References

* M. Tărnăuceanu and L. Bentea, *On the number of fuzzy subgroups of finite abelian groups*,
  Fuzzy Sets and Systems 159 (2008), 1084--1096, doi:10.1016/j.fss.2007.11.014.
* B. Huppert, *Endliche Gruppen I*, Springer, Berlin, 1967,
  doi:10.1007/978-3-642-64981-3.
* R. P. Stanley, *Enumerative Combinatorics*, Vol. 1, Cambridge University Press,
  Cambridge, 1997, doi:10.1017/cbo9780511805967.

## Tags

subgroup lattice, p-group, top-ended chain, cyclic group, abelian group
-/

public section

namespace Subgroup

section CyclicAndRankTwoPGroup

open PaperLib.Subgroup

private abbrev modPrimeProj {p : ℕ} (hp : p.Prime) (k : ℕ) :
    ZMod (p ^ (k + 1)) →+* ZMod p :=
  have : Fact p.Prime := ⟨hp⟩
  ZMod.castHom (dvd_pow_self p (Nat.succ_ne_zero k)) (ZMod p)

private lemma modPrimeProj_apply_eq_val {p : ℕ} (hp : p.Prime) (k : ℕ)
    (a : ZMod (p ^ (k + 1))) :
    modPrimeProj hp k a = (a.val : ZMod p) := by
  have : Fact p.Prime := ⟨hp⟩
  rw [modPrimeProj, ZMod.castHom_apply, ZMod.cast_eq_val]

private lemma modPrimeProj_eq_zero_iff_dvd {p : ℕ} (hp : p.Prime) (k : ℕ)
    (a : ZMod (p ^ (k + 1))) :
    modPrimeProj hp k a = 0 ↔ p ∣ a.val := by
  rw [modPrimeProj_apply_eq_val hp k, ZMod.natCast_eq_zero_iff]

private lemma zmod_nsmul_val_cast_prime {p : ℕ} (hp : p.Prime) (k m : ℕ)
    (a : ZMod (p ^ (k + 1))) :
    (((m • a).val : ℕ) : ZMod p) = (m : ZMod p) * (a.val : ZMod p) := by
  have : Fact p.Prime := ⟨hp⟩
  rw [← modPrimeProj_apply_eq_val hp k, ← modPrimeProj_apply_eq_val hp k,
    nsmul_eq_mul, map_mul, map_natCast]

private def mulPAddHom (p n : ℕ) : ZMod (p ^ n) →+ ZMod (p ^ (n + 1)) where
  toFun a := (p * a.val : ℕ)
  map_zero' := by simp
  map_add' a b := by
    rcases eq_or_ne p 0 with rfl | hp0
    · simp
    · have : NeZero p := ⟨hp0⟩
      rw [ZMod.val_add, ← Nat.mul_mod_mul_left, pow_succ', ZMod.natCast_mod]
      push_cast
      rw [mul_add]

private lemma mulPAddHom_injective {p : ℕ} (hp : p.Prime) (n : ℕ) :
    Function.Injective (mulPAddHom p n) := by
  have : Fact p.Prime := ⟨hp⟩
  intro a b hab
  simp only [mulPAddHom, AddMonoidHom.coe_mk, ZeroHom.coe_mk] at hab
  rw [ZMod.natCast_eq_natCast_iff'] at hab
  have hlt (x : ZMod (p ^ n)) : p * x.val < p ^ (n + 1) := by
    rw [pow_succ']
    exact Nat.mul_lt_mul_of_pos_left (ZMod.val_lt x) hp.pos
  rw [Nat.mod_eq_of_lt (hlt a), Nat.mod_eq_of_lt (hlt b)] at hab
  exact ZMod.val_injective _ (Nat.mul_left_cancel hp.pos hab)

private def cyclicMaxSubgroup (p n : ℕ) :
    Subgroup (Multiplicative (ZMod (p ^ (n + 1)))) :=
  (AddMonoidHom.toMultiplicative (mulPAddHom p n)).range

private noncomputable def cyclicMaxSubgroupMulEquiv {p : ℕ} (hp : p.Prime) (n : ℕ) :
    Multiplicative (ZMod (p ^ n)) ≃* cyclicMaxSubgroup p n :=
  MonoidHom.ofInjective (mulPAddHom_injective hp n)

private lemma mem_cyclicMaxSubgroup_iff_dvd {p : ℕ} (hp : p.Prime) (n : ℕ)
    (x : Multiplicative (ZMod (p ^ (n + 1)))) :
    x ∈ cyclicMaxSubgroup p n ↔ p ∣ x.toAdd.val := by
  have : Fact p.Prime := ⟨hp⟩
  constructor
  · rintro ⟨y, rfl⟩
    simp only [AddMonoidHom.toMultiplicative_apply_apply, mulPAddHom, AddMonoidHom.coe_mk,
      ZeroHom.coe_mk, toAdd_ofAdd]
    have hlt : p * y.toAdd.val < p ^ (n + 1) := by
      rw [pow_succ']
      exact Nat.mul_lt_mul_of_pos_left (ZMod.val_lt y.toAdd) hp.pos
    rw [ZMod.val_natCast_of_lt hlt]
    exact dvd_mul_right p _
  · rintro ⟨k, hk⟩
    refine ⟨Multiplicative.ofAdd (k : ZMod (p ^ n)), ?_⟩
    simp only [AddMonoidHom.toMultiplicative_apply_apply, mulPAddHom, AddMonoidHom.coe_mk,
      ZeroHom.coe_mk, toAdd_ofAdd]
    have hk_lt : k < p ^ n := by
      have hlt : p * k < p * p ^ n := by
        rw [← hk, ← pow_succ']
        exact ZMod.val_lt x.toAdd
      exact Nat.lt_of_mul_lt_mul_left hlt
    rw [ZMod.val_natCast_of_lt hk_lt, ← hk, ZMod.natCast_zmod_val, ofAdd_toAdd]

private lemma ofAdd_one_notMem_cyclicMaxSubgroup {p : ℕ} (hp : p.Prime) (n : ℕ) :
    Multiplicative.ofAdd (1 : ZMod (p ^ (n + 1))) ∉ cyclicMaxSubgroup p n := by
  rw [mem_cyclicMaxSubgroup_iff_dvd hp n, toAdd_ofAdd]
  have hlt1 : 1 < p ^ (n + 1) := one_lt_pow₀ hp.one_lt (Nat.succ_ne_zero n)
  rw [ZMod.val_one'' (Nat.ne_of_gt hlt1)]
  exact hp.not_dvd_one

private lemma cyclicMaxSubgroup_lt_top {p : ℕ} (hp : p.Prime) (n : ℕ) :
    cyclicMaxSubgroup p n < ⊤ := by
  rw [lt_top_iff_ne_top]
  intro htop
  exact ofAdd_one_notMem_cyclicMaxSubgroup hp n (htop ▸ Subgroup.mem_top _)

private lemma unit_of_not_dvd_prime_pow {p : ℕ} (hp : p.Prime) (n : ℕ)
    {a : ZMod (p ^ (n + 1))} (ha : ¬ p ∣ a.val) : IsUnit a := by
  have : Fact p.Prime := ⟨hp⟩
  have hcop : Nat.Coprime a.val (p ^ (n + 1)) :=
    (hp.coprime_iff_not_dvd.mpr ha).symm.pow_right (n + 1)
  simpa [ZMod.natCast_zmod_val] using (ZMod.isUnit_iff_coprime a.val (p ^ (n + 1))).mpr hcop

private lemma pow_inv_unit_eq_ofAdd_one {m : ℕ} [NeZero m]
    {x : Multiplicative (ZMod m)} {u : (ZMod m)ˣ} (hu : (u : ZMod m) = x.toAdd) :
    x ^ (u⁻¹ : (ZMod m)ˣ).val.val = Multiplicative.ofAdd (1 : ZMod m) := by
  rw [← ofAdd_toAdd x, ← ofAdd_nsmul, ← hu]
  simp only [nsmul_eq_mul, ZMod.natCast_zmod_val, Units.inv_mul]

private lemma eq_ofAdd_one_pow_val {m : ℕ} [NeZero m] (y : Multiplicative (ZMod m)) :
    (Multiplicative.ofAdd (1 : ZMod m)) ^ y.toAdd.val = y := by
  rw [← ofAdd_nsmul, nsmul_eq_mul, mul_one, ZMod.natCast_zmod_val, ofAdd_toAdd]

private lemma le_cyclicMaxSubgroup_of_lt_top {p : ℕ} (hp : p.Prime) (n : ℕ)
    {H : Subgroup (Multiplicative (ZMod (p ^ (n + 1))))} (hH : H < ⊤) :
    H ≤ cyclicMaxSubgroup p n := by
  have : Fact p.Prime := ⟨hp⟩
  intro x hx
  rw [mem_cyclicMaxSubgroup_iff_dvd hp n]
  by_contra hndvd
  rcases unit_of_not_dvd_prime_pow hp n hndvd with ⟨u, hu⟩
  have h1 : Multiplicative.ofAdd (1 : ZMod (p ^ (n + 1))) ∈ H := by
    rw [← pow_inv_unit_eq_ofAdd_one hu]
    exact Subgroup.pow_mem H hx _
  apply hH.ne
  rw [eq_top_iff]
  intro y _
  rw [← eq_ofAdd_one_pow_val y]
  exact Subgroup.pow_mem H h1 _

/-- For any prime $p$ and $n \in \mathbb{N}$, the cyclic $p$-group $\mathbb{Z}/p^n\mathbb{Z}$
has $h(\mathbb{Z}/p^n\mathbb{Z}) = 2^n$ top-ended subgroup chains. -/
theorem topChainCard_multiplicative_zmod_prime_pow {p : ℕ} [hp : Fact p.Prime] (n : ℕ) :
    topChainCard (Multiplicative (ZMod (p ^ n))) = 2 ^ n := by
  induction n with
  | zero =>
    have : Subsingleton (Multiplicative (ZMod (p ^ 0))) := by
      rw [pow_zero]
      infer_instance
    rw [pow_zero 2]
    exact topChainCard_of_subsingleton
  | succ n ih =>
    classical
    rw [topChainCard_eq_one_add_sum]
    set Slt := (Set.toFinite
      (Set.univ : Set {H : Subgroup (Multiplicative (ZMod (p ^ (n + 1)))) // H < ⊤})).toFinset
    set Sle := (Set.toFinite
      (Set.univ : Set (Subgroup (Multiplicative (ZMod (p ^ (n + 1))))))).toFinset.filter
        (· ≤ cyclicMaxSubgroup p n)
    have hbij :
        ∑ H ∈ Slt, topChainCard (H : Subgroup (Multiplicative (ZMod (p ^ (n + 1))))) =
        ∑ H ∈ Sle, topChainCard H := by
      refine Finset.sum_bij
        (fun H _ ↦ (H : Subgroup (Multiplicative (ZMod (p ^ (n + 1))))))
        (fun H _ ↦ Finset.mem_filter.mpr
          ⟨(Set.Finite.mem_toFinset _).mpr (Set.mem_univ _),
            le_cyclicMaxSubgroup_of_lt_top hp.out n H.2⟩)
        (fun _ _ _ _ h ↦ Subtype.ext h)
        (fun H hH ↦ ⟨⟨H, lt_of_le_of_lt (Finset.mem_filter.mp hH).2
            (cyclicMaxSubgroup_lt_top hp.out n)⟩,
          (Set.Finite.mem_toFinset _).mpr (Set.mem_univ _), rfl⟩)
        (fun _ _ ↦ rfl)
    rw [hbij, sum_topChainCard_le (cyclicMaxSubgroup p n),
      ← PaperLib.MulEquiv.topChainCard_congr (cyclicMaxSubgroupMulEquiv hp.out n), ih]
    have hpos : 1 ≤ 2 ^ n := Nat.one_le_two_pow
    omega

private def diagSectionHom {p : ℕ} (hp : p.Prime) (k : ℕ) (c : ZMod p) :
    Multiplicative (ZMod (p ^ (k + 1))) →*
      Multiplicative (ZMod p) × Multiplicative (ZMod (p ^ (k + 1))) :=
  ((AddMonoidHom.mulLeft (-c)).comp (modPrimeProj hp k).toAddMonoidHom).toMultiplicative.prod
    (MonoidHom.id _)

private lemma diagSectionHom_apply {p : ℕ} (hp : p.Prime) (k : ℕ) (c : ZMod p)
    (y : Multiplicative (ZMod (p ^ (k + 1)))) :
    diagSectionHom hp k c y = (Multiplicative.ofAdd (-c * modPrimeProj hp k y.toAdd), y) :=
  rfl

private lemma diagSectionHom_injective {p : ℕ} (hp : p.Prime) (k : ℕ) (c : ZMod p) :
    Function.Injective (diagSectionHom hp k c) := fun _ _ h ↦ congrArg Prod.snd h

private def rankTwoCoatom {p : ℕ} (hp : p.Prime) (k : ℕ) :
    Option (ZMod p) → Subgroup (Multiplicative (ZMod p) × Multiplicative (ZMod (p ^ (k + 1))))
  | none => (⊤ : Subgroup (Multiplicative (ZMod p))).prod (cyclicMaxSubgroup p k)
  | some c => (diagSectionHom hp k c).range

private def rankTwoFrattini (p k : ℕ) :
    Subgroup (Multiplicative (ZMod p) × Multiplicative (ZMod (p ^ (k + 1)))) :=
  (⊥ : Subgroup (Multiplicative (ZMod p))).prod (cyclicMaxSubgroup p k)

private lemma mem_rankTwoCoatom_some_iff {p : ℕ} (hp : p.Prime) (k : ℕ) (c : ZMod p)
    (z : Multiplicative (ZMod p) × Multiplicative (ZMod (p ^ (k + 1)))) :
    z ∈ rankTwoCoatom hp k (some c) ↔ z.1.toAdd + c * modPrimeProj hp k z.2.toAdd = 0 := by
  constructor
  · rintro ⟨y, rfl⟩
    simp [diagSectionHom_apply]
  · intro h
    refine ⟨z.2, ?_⟩
    ext
    · rw [diagSectionHom_apply]
      have ha : z.1.toAdd = -c * modPrimeProj hp k z.2.toAdd := by
        rw [eq_neg_of_add_eq_zero_left h, neg_mul]
      rw [← ha, ofAdd_toAdd]
    · rfl

private lemma rankTwoCoatom_lt_top {p : ℕ} (hp : p.Prime) (k : ℕ) (i : Option (ZMod p)) :
    rankTwoCoatom hp k i < ⊤ := by
  have : Fact p.Prime := ⟨hp⟩
  rw [lt_top_iff_ne_top]
  intro htop
  cases i with
  | none =>
    have hmem : (1, Multiplicative.ofAdd (1 : ZMod (p ^ (k + 1)))) ∈ rankTwoCoatom hp k none :=
      htop ▸ Subgroup.mem_top _
    exact ofAdd_one_notMem_cyclicMaxSubgroup hp k hmem.2
  | some c =>
    have hmem : (Multiplicative.ofAdd (1 : ZMod p), (1 : Multiplicative (ZMod (p ^ (k + 1))))) ∈
        rankTwoCoatom hp k (some c) :=
      htop ▸ Subgroup.mem_top _
    rw [mem_rankTwoCoatom_some_iff] at hmem
    simp at hmem

private lemma rankTwoFrattini_lt_top {p : ℕ} (hp : p.Prime) (k : ℕ) :
    rankTwoFrattini p k < ⊤ := by
  have : Fact p.Prime := ⟨hp⟩
  rw [lt_top_iff_ne_top]
  intro htop
  have hmem : (Multiplicative.ofAdd (1 : ZMod p), (1 : Multiplicative (ZMod (p ^ (k + 1))))) ∈
      rankTwoFrattini p k :=
    htop ▸ Subgroup.mem_top _
  have h1 := congrArg Multiplicative.toAdd (Subgroup.mem_bot.mp hmem.1)
  simp at h1

private lemma mem_inf_coatom_none_some_iff {p : ℕ} (hp : p.Prime) (k : ℕ) (c : ZMod p)
    (z : Multiplicative (ZMod p) × Multiplicative (ZMod (p ^ (k + 1)))) :
    z ∈ rankTwoCoatom hp k none ∧ z ∈ rankTwoCoatom hp k (some c) ↔
      z.1 = 1 ∧ p ∣ z.2.toAdd.val := by
  have : Fact p.Prime := ⟨hp⟩
  rw [mem_rankTwoCoatom_some_iff]
  simp only [rankTwoCoatom, Subgroup.mem_prod, Subgroup.mem_top, true_and,
    mem_cyclicMaxSubgroup_iff_dvd hp k]
  constructor
  · rintro ⟨hdvd, hlin⟩
    rw [(modPrimeProj_eq_zero_iff_dvd hp k _).mpr hdvd, mul_zero, add_zero] at hlin
    exact ⟨toAdd_eq_zero.mp hlin, hdvd⟩
  · rintro ⟨hz1, hdvd⟩
    rw [hz1, toAdd_one, zero_add, (modPrimeProj_eq_zero_iff_dvd hp k _).mpr hdvd, mul_zero]
    exact ⟨hdvd, rfl⟩

private lemma rankTwoCoatom_inf_eq {p : ℕ} (hp : p.Prime) (k : ℕ)
    (i j : Option (ZMod p)) (hij : i ≠ j) :
    rankTwoCoatom hp k i ⊓ rankTwoCoatom hp k j = rankTwoFrattini p k := by
  have : Fact p.Prime := ⟨hp⟩
  ext z
  simp only [Subgroup.mem_inf, rankTwoFrattini, Subgroup.mem_prod, Subgroup.mem_bot,
    mem_cyclicMaxSubgroup_iff_dvd hp k]
  rcases i with _ | c₁ <;> rcases j with _ | c₂
  · exact absurd rfl hij
  · exact mem_inf_coatom_none_some_iff hp k c₂ z
  · rw [and_comm]
    exact mem_inf_coatom_none_some_iff hp k c₁ z
  · have hc : c₁ ≠ c₂ := fun h ↦ hij (congrArg some h)
    rw [mem_rankTwoCoatom_some_iff, mem_rankTwoCoatom_some_iff]
    constructor
    · rintro ⟨h1, h2⟩
      have hdiff : (c₁ - c₂) * modPrimeProj hp k z.2.toAdd = 0 := by
        linear_combination h1 - h2
      rcases mul_eq_zero.mp hdiff with hcd | hb0
      · exact absurd (sub_eq_zero.mp hcd) hc
      · have hdvd := (modPrimeProj_eq_zero_iff_dvd hp k z.2.toAdd).mp hb0
        rw [hb0, mul_zero, add_zero] at h1
        exact ⟨toAdd_eq_zero.mp h1, hdvd⟩
    · rintro ⟨hz1, hdvd⟩
      have hb0 := (modPrimeProj_eq_zero_iff_dvd hp k z.2.toAdd).mpr hdvd
      rw [hz1, toAdd_one, zero_add, hb0, mul_zero, mul_zero]
      exact ⟨rfl, add_zero 0⟩

private lemma rankTwo_cover {p : ℕ} (hp : p.Prime) (k : ℕ)
    (H : Subgroup (Multiplicative (ZMod p) × Multiplicative (ZMod (p ^ (k + 1)))))
    (hH : H < ⊤) :
    ∃ i : Option (ZMod p), H ≤ rankTwoCoatom hp k i := by
  have : Fact p.Prime := ⟨hp⟩
  -- Step 1: either `H ≤ M_∞`, or `H` contains an element `z₀` whose second coordinate is a unit.
  by_cases hnone : H ≤ rankTwoCoatom hp k none
  · exact ⟨none, hnone⟩
  · rcases IsConcreteLE.not_le_iff_exists.mp hnone with ⟨z₀, hz₀H, hz₀_not⟩
    simp only [rankTwoCoatom, Subgroup.mem_prod, Subgroup.mem_top, true_and,
      mem_cyclicMaxSubgroup_iff_dvd hp k] at hz₀_not
    set u₀ : ZMod p := modPrimeProj hp k z₀.2.toAdd
    have hu₀ : u₀ ≠ 0 := by
      rwa [ne_eq, modPrimeProj_eq_zero_iff_dvd hp k]
    set c : ZMod p := -z₀.1.toAdd * u₀⁻¹
    rcases unit_of_not_dvd_prime_pow hp k hz₀_not with ⟨u, hu⟩
    -- Step 2: show `H ≤ M_c`; otherwise a witness `z` with nonzero linear form yields both
    -- generators `(ofAdd 1, 1)` and `(1, ofAdd 1)` in `H`, contradicting `H < ⊤`.
    refine ⟨some c, fun z hzH ↦ ?_⟩
    rw [mem_rankTwoCoatom_some_iff]
    set d : ZMod p := z.1.toAdd + c * modPrimeProj hp k z.2.toAdd
    by_contra hd0
    have h1_mem : (Multiplicative.ofAdd (1 : ZMod p),
        (1 : Multiplicative (ZMod (p ^ (k + 1))))) ∈ H := by
      let z₁ := z ^ d⁻¹.val
      have hz₁H : z₁ ∈ H := Subgroup.pow_mem H hzH _
      have hz₁_lin : z₁.1.toAdd + c * modPrimeProj hp k z₁.2.toAdd = 1 := by
        have h1 : z₁.1.toAdd = d⁻¹.val • z.1.toAdd := toAdd_pow z.1 d⁻¹.val
        have h2 : z₁.2.toAdd = d⁻¹.val • z.2.toAdd := toAdd_pow z.2 d⁻¹.val
        rw [h1, h2, nsmul_eq_mul, ZMod.natCast_zmod_val,
          modPrimeProj_apply_eq_val hp k (d⁻¹.val • z.2.toAdd),
          zmod_nsmul_val_cast_prime hp k, ZMod.natCast_zmod_val,
          ← modPrimeProj_apply_eq_val hp k]
        calc
          d⁻¹ * z.1.toAdd + c * (d⁻¹ * modPrimeProj hp k z.2.toAdd)
              = d⁻¹ * d := by simp only [d]; ring
          _ = 1 := inv_mul_cancel₀ hd0
      let m : ZMod p := modPrimeProj hp k z₁.2.toAdd * u₀⁻¹
      let w := z₁ * z₀ ^ (p - m.val)
      have hwH : w ∈ H := Subgroup.mul_mem H hz₁H (Subgroup.pow_mem H hz₀H _)
      have hpm : ((p - m.val : ℕ) : ZMod p) = -m := by
        rw [Nat.cast_sub (le_of_lt (ZMod.val_lt m)), ZMod.natCast_self, ZMod.natCast_zmod_val,
          zero_sub]
      have hw1 : w.1 = Multiplicative.ofAdd (1 : ZMod p) := by
        apply Multiplicative.toAdd.injective
        change (z₁.1 * z₀.1 ^ (p - m.val)).toAdd = (Multiplicative.ofAdd (1 : ZMod p)).toAdd
        rw [toAdd_mul, toAdd_pow, toAdd_ofAdd, nsmul_eq_mul, hpm]
        have hz₀_lin : z₀.1.toAdd = -c * u₀ := by
          simp only [c]
          ring_nf
          rw [mul_assoc, mul_inv_cancel₀ hu₀, mul_one]
        calc
          z₁.1.toAdd + -m * z₀.1.toAdd
              = z₁.1.toAdd + c * modPrimeProj hp k z₁.2.toAdd * (u₀⁻¹ * u₀) := by
                  simp only [m, hz₀_lin]
                  ring
          _ = 1 := by rw [inv_mul_cancel₀ hu₀, mul_one, hz₁_lin]
      have hw2_dvd : p ∣ w.2.toAdd.val := by
        rw [← modPrimeProj_eq_zero_iff_dvd hp k]
        have hw2_add : w.2.toAdd = z₁.2.toAdd + (p - m.val) • z₀.2.toAdd := by
          change (z₁.2 * z₀.2 ^ (p - m.val)).toAdd = _
          rw [toAdd_mul, toAdd_pow]
        rw [hw2_add, map_add, modPrimeProj_apply_eq_val hp k ((p - m.val) • z₀.2.toAdd),
          zmod_nsmul_val_cast_prime hp k, hpm, ← modPrimeProj_apply_eq_val hp k]
        calc
          modPrimeProj hp k z₁.2.toAdd + -m * u₀
              = modPrimeProj hp k z₁.2.toAdd -
                  modPrimeProj hp k z₁.2.toAdd * (u₀⁻¹ * u₀) := by
                  simp only [m]; ring
          _ = 0 := by rw [inv_mul_cancel₀ hu₀, mul_one, sub_self]
      let r : ℕ := (-w.2.toAdd * (u⁻¹ : (ZMod (p ^ (k + 1)))ˣ).val).val
      have hr_dvd : p ∣ r := by
        rw [← modPrimeProj_eq_zero_iff_dvd hp k] at hw2_dvd
        rw [← ZMod.natCast_eq_zero_iff]
        have hr_smul : r = ((-w.2.toAdd).val • (u⁻¹ : (ZMod (p ^ (k + 1)))ˣ).val).val := by
          simp only [r, nsmul_eq_mul, ZMod.natCast_zmod_val]
        rw [hr_smul, zmod_nsmul_val_cast_prime hp k, ← modPrimeProj_apply_eq_val hp k, map_neg,
          hw2_dvd, neg_zero, zero_mul]
      let v := w * z₀ ^ r
      have hvH : v ∈ H := Subgroup.mul_mem H hwH (Subgroup.pow_mem H hz₀H _)
      have heq_gen1 : v =
          (Multiplicative.ofAdd (1 : ZMod p), (1 : Multiplicative (ZMod (p ^ (k + 1))))) := by
        ext
        · change w.1 * z₀.1 ^ r = Multiplicative.ofAdd (1 : ZMod p)
          rw [hw1, ← ofAdd_toAdd z₀.1, ← ofAdd_nsmul, ← ofAdd_add, nsmul_eq_mul]
          congr 1
          have hr0 : (r : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hr_dvd
          rw [hr0, zero_mul, add_zero]
        · change w.2 * z₀.2 ^ r = 1
          rw [← ofAdd_toAdd w.2, ← ofAdd_toAdd z₀.2, ← ofAdd_nsmul, ← ofAdd_add, nsmul_eq_mul,
            ← hu, ZMod.natCast_zmod_val]
          have hcalc : w.2.toAdd + (-w.2.toAdd * (u⁻¹ : (ZMod (p ^ (k + 1)))ˣ).val) *
              (u : (ZMod (p ^ (k + 1)))ˣ).val = 0 := by
            rw [mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, mul_one,
              add_neg_cancel]
          rw [hcalc, ofAdd_zero]
      rwa [heq_gen1] at hvH
    have h2_mem : ((1 : Multiplicative (ZMod p)),
        Multiplicative.ofAdd (1 : ZMod (p ^ (k + 1)))) ∈ H := by
      let z₂ := z₀ * ((Multiplicative.ofAdd (1 : ZMod p),
        (1 : Multiplicative (ZMod (p ^ (k + 1))))) ^ (-z₀.1.toAdd).val)
      have hz₂H : z₂ ∈ H := Subgroup.mul_mem H hz₀H (Subgroup.pow_mem H h1_mem _)
      have hz₂1 : z₂.1 = 1 := by
        apply Multiplicative.toAdd.injective
        change (z₀.1 * (Multiplicative.ofAdd (1 : ZMod p)) ^ (-z₀.1.toAdd).val).toAdd =
          (1 : Multiplicative (ZMod p)).toAdd
        rw [toAdd_mul, toAdd_pow, toAdd_ofAdd, nsmul_eq_mul, mul_one, ZMod.natCast_zmod_val,
          add_neg_cancel, toAdd_one]
      have hz₂2 : z₂.2 = z₀.2 := by
        change z₀.2 * (1 : Multiplicative (ZMod (p ^ (k + 1)))) ^ (-z₀.1.toAdd).val = z₀.2
        rw [one_pow, mul_one]
      have hpow : z₂ ^ (u⁻¹ : (ZMod (p ^ (k + 1)))ˣ).val.val ∈ H := Subgroup.pow_mem H hz₂H _
      have heq2 : z₂ ^ (u⁻¹ : (ZMod (p ^ (k + 1)))ˣ).val.val =
          ((1 : Multiplicative (ZMod p)), Multiplicative.ofAdd (1 : ZMod (p ^ (k + 1)))) := by
        ext
        · change z₂.1 ^ (u⁻¹ : (ZMod (p ^ (k + 1)))ˣ).val.val = 1
          rw [hz₂1, one_pow]
        · change z₂.2 ^ (u⁻¹ : (ZMod (p ^ (k + 1)))ˣ).val.val =
            Multiplicative.ofAdd (1 : ZMod (p ^ (k + 1)))
          rw [hz₂2, pow_inv_unit_eq_ofAdd_one hu]
      rwa [heq2] at hpow
    -- Step 3: conclude `H = ⊤`, contradicting `hH : H < ⊤`.
    apply hH.ne
    rw [eq_top_iff]
    intro y _
    have hy : ((Multiplicative.ofAdd (1 : ZMod p),
        (1 : Multiplicative (ZMod (p ^ (k + 1))))) ^ y.1.toAdd.val) *
        (((1 : Multiplicative (ZMod p)),
        Multiplicative.ofAdd (1 : ZMod (p ^ (k + 1)))) ^ y.2.toAdd.val) = y := by
      ext
      · change (Multiplicative.ofAdd (1 : ZMod p)) ^ y.1.toAdd.val *
            (1 : Multiplicative (ZMod p)) ^ y.2.toAdd.val = y.1
        rw [one_pow, mul_one, eq_ofAdd_one_pow_val]
      · change (1 : Multiplicative (ZMod (p ^ (k + 1)))) ^ y.1.toAdd.val *
            (Multiplicative.ofAdd (1 : ZMod (p ^ (k + 1)))) ^ y.2.toAdd.val = y.2
        rw [one_pow, one_mul, eq_ofAdd_one_pow_val]
    rw [← hy]
    exact Subgroup.mul_mem H (Subgroup.pow_mem H h1_mem _) (Subgroup.pow_mem H h2_mem _)

/-- Tărnăuceanu's formula for the number of top-ended subgroup chains of
$\mathbb{Z}/p\mathbb{Z} \times \mathbb{Z}/p^k\mathbb{Z}$ ($p$ prime, $k \in \mathbb{N}$):
$h(\mathbb{Z}/p\mathbb{Z} \times \mathbb{Z}/p^k\mathbb{Z}) = 2^k(2 + k p)$. -/
theorem topChainCard_multiplicative_zmod_prime_prod_pow {p : ℕ} [hp : Fact p.Prime] (k : ℕ) :
    topChainCard (Multiplicative (ZMod p) × Multiplicative (ZMod (p ^ k))) =
      2 ^ k * (2 + k * p) := by
  induction k with
  | zero =>
    have : Unique (Multiplicative (ZMod (p ^ 0))) :=
      ⟨⟨1⟩, fun _ ↦ by
        have : Subsingleton (ZMod (p ^ 0)) := by rw [pow_zero]; infer_instance
        exact Subsingleton.elim _ _⟩
    rw [PaperLib.MulEquiv.topChainCard_congr MulEquiv.prodUnique,
      pow_zero, zero_mul, add_zero, one_mul]
    exact topChainCard_of_prime_card (by simpa using hp.out)
  | succ k ih =>
    -- Step 1: apply the equal-pairwise maximal-subgroup recurrence on the `p + 1` coatoms.
    have hrec := topChainCard_eq_of_equal_pairwise_coatoms
      (rankTwoCoatom hp.out k) (rankTwoFrattini p k)
      (rankTwoCoatom_lt_top hp.out k) (rankTwoFrattini_lt_top hp.out k)
      (rankTwo_cover hp.out k) (rankTwoCoatom_inf_eq hp.out k)
    -- Step 2: evaluate `topChainCard` on the Frattini subgroup `Φ(G)` and all `p + 1` coatoms.
    have hcard_iota : Fintype.card (Option (ZMod p)) = p + 1 := by
      simp [Fintype.card_option, ZMod.card]
    have hI : topChainCard (rankTwoFrattini p k) = 2 ^ k := by
      have : Unique ↥(⊥ : Subgroup (Multiplicative (ZMod p))) := Unique.mk' _
      have he : rankTwoFrattini p k ≃* Multiplicative (ZMod (p ^ k)) :=
        ((Subgroup.prodEquiv (⊥ : Subgroup (Multiplicative (ZMod p)))
          (cyclicMaxSubgroup p k)).trans
          (MulEquiv.prodCongr (MulEquiv.refl _) (cyclicMaxSubgroupMulEquiv hp.out k).symm)).trans
          MulEquiv.uniqueProd
      rw [PaperLib.MulEquiv.topChainCard_congr he]
      exact topChainCard_multiplicative_zmod_prime_pow k
    have hnone : topChainCard (rankTwoCoatom hp.out k none) = 2 ^ k * (2 + k * p) := by
      have he : rankTwoCoatom hp.out k none ≃*
          Multiplicative (ZMod p) × Multiplicative (ZMod (p ^ k)) :=
        (Subgroup.prodEquiv (⊤ : Subgroup (Multiplicative (ZMod p)))
          (cyclicMaxSubgroup p k)).trans
          (MulEquiv.prodCongr Subgroup.topEquiv (cyclicMaxSubgroupMulEquiv hp.out k).symm)
      rw [PaperLib.MulEquiv.topChainCard_congr he]
      exact ih
    have hsome : ∀ c : ZMod p, topChainCard (rankTwoCoatom hp.out k (some c)) = 2 ^ (k + 1) := by
      intro c
      have he : Multiplicative (ZMod (p ^ (k + 1))) ≃* rankTwoCoatom hp.out k (some c) :=
        MonoidHom.ofInjective (diagSectionHom_injective hp.out k c)
      rw [← PaperLib.MulEquiv.topChainCard_congr he]
      exact topChainCard_multiplicative_zmod_prime_pow (k + 1)
    -- Step 3: solve the resulting linear identity for `topChainCard G`.
    rw [hcard_iota, Nat.add_sub_cancel, Fintype.sum_option, hnone] at hrec
    simp_rw [hsome] at hrec
    rw [Finset.sum_const, Finset.card_univ, ZMod.card, smul_eq_mul, hI] at hrec
    have hle : 2 * p * 2 ^ k ≤ 2 * (2 ^ k * (2 + k * p) + p * 2 ^ (k + 1)) := by
      rw [pow_succ']
      ring_nf
      omega
    have hsol : topChainCard (Multiplicative (ZMod p) × Multiplicative (ZMod (p ^ (k + 1)))) =
        2 * (2 ^ k * (2 + k * p) + p * 2 ^ (k + 1)) - 2 * p * 2 ^ k := by omega
    rw [hsol]
    zify [hle]
    rw [pow_succ']
    ring

/-- Tărnăuceanu's formula for the number of top-ended subgroup chains of
$\mathbb{Z}/p\mathbb{Z} \times \mathbb{Z}/p^{n-1}\mathbb{Z}$ ($p$ prime, $n \in \mathbb{N}$,
with truncated natural-number subtraction `n - 1 = max (n - 1) 0`, so for `n ∈ {0, 1}` the
group is isomorphic to the rank-one group $\mathbb{Z}/p\mathbb{Z}$ with chain count `2`):
$h(\mathbb{Z}/p\mathbb{Z} \times \mathbb{Z}/p^{n-1}\mathbb{Z}) = 2^{n-1}(2 + (n - 1)p)$. -/
theorem topChainCard_multiplicative_zmod_prime_prod_prime_pow
    {p : ℕ} [hp : Fact p.Prime] (n : ℕ) :
    topChainCard (Multiplicative (ZMod p) × Multiplicative (ZMod (p ^ (n - 1)))) =
      2 ^ (n - 1) * (2 + (n - 1) * p) :=
  @topChainCard_multiplicative_zmod_prime_prod_pow p hp (n - 1)

end CyclicAndRankTwoPGroup

end Subgroup
