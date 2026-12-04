/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.GroupTheory.ElementOrderSum.CyclicMaximization
public import PaperLib.GroupTheory.Finite.Fitting
public import Mathlib.GroupTheory.SpecificGroups.Alternating

import Mathlib.Data.ZMod.Units
import Mathlib.GroupTheory.SpecificGroups.Alternating.Simple
import Mathlib.Tactic.IntervalCases

/-!
# Order-Dividing Bijections onto Cyclic Groups

This module develops order-dividing maps and bijections between finite groups and cyclic groups:
an equivalence $f : G \simeq C_{|G|}$ such that $\mathrm{ord}(x) \mid \mathrm{ord}(f(x))$ for every
$x \in G$.

1. **Core predicate and monotonicity**: `PaperLib.Group.IsOrderDividingMap`, equivalence/isomorphism
   invariance, and the direct deduction of `Monoid.elementOrderSum G ≤ Monoid.elementOrderSum H`
   from an order-dividing bijection `G ≃ H`.
2. **Ladisch's theorem for finite solvable groups**
   (`PaperLib.Group.exists_equiv_orderOf_dvd_of_isSolvable`, proved under standard Lean axioms):
   every finite solvable group $G$ admits a bijection
   $f : G \simeq \mathrm{Multiplicative}(\mathbb{Z}/|G|\mathbb{Z})$ such that
   $\mathrm{ord}(x) \mid \mathrm{ord}(f(x))$ for all $x \in G$.
3. **Non-solvable base case and sharpness counterexamples** (proved under standard Lean axioms):
   explicit order-dividing bijection for $A_5$, cardinality refutation on
   $\mathbb{N} \to \mathrm{Multiplicative}(\mathbb{Z}/2\mathbb{Z})$ when `[Finite G]` is dropped,
   and non-equality / non-homomorphism separations on $\mathrm{Sym}(3)$.

## Main declarations

- `PaperLib.Group.IsOrderDividingMap`, `PaperLib.Group.isOrderDividingMap_def`,
  `PaperLib.Group.isOrderDividingMap_iff`, `PaperLib.Group.elementOrderSum_le_of_equiv_orderOf_dvd`.
- `PaperLib.Group.exists_equiv_orderOf_dvd_of_isSolvable`: Ladisch's order-dividing bijection
  theorem for all finite solvable groups.
- `PaperLib.Group.exists_equiv_orderOf_dvd_alternatingGroup_fin_five`: non-solvable base case on
  $A_5$.
- `PaperLib.Group.not_nonempty_equiv_zmod_multiplicative_nat_fun_zmod_two`,
  `PaperLib.Group.not_exists_equiv_orderOf_eq_perm_fin_three`,
  `PaperLib.Group.not_nonempty_mulEquiv_perm_fin_three_zmod_six`: sharpness counterexamples.
-/

public section

namespace PaperLib.Group

section Core

/-- A map $f : M \to N$ between monoids is *order-dividing* if $\mathrm{ord}(x) \mid
\mathrm{ord}(f(x))$ for every $x \in M$. -/
@[expose] def IsOrderDividingMap {M N : Type*} [Monoid M] [Monoid N] (f : M → N) : Prop :=
  ∀ x : M, orderOf x ∣ orderOf (f x)

/-- Definitional expansion of `PaperLib.Group.IsOrderDividingMap`. -/
theorem isOrderDividingMap_def {M N : Type*} [Monoid M] [Monoid N] (f : M → N) :
    IsOrderDividingMap f = ∀ x : M, orderOf x ∣ orderOf (f x) :=
  rfl

/-- Characterization of `PaperLib.Group.IsOrderDividingMap`. -/
@[grind =]
theorem isOrderDividingMap_iff {M N : Type*} [Monoid M] [Monoid N] {f : M → N} :
    IsOrderDividingMap f ↔ ∀ x : M, orderOf x ∣ orderOf (f x) :=
  Iff.rfl

/-- Composition of order-dividing maps is order-dividing. -/
theorem IsOrderDividingMap.comp {M N P : Type*} [Monoid M] [Monoid N] [Monoid P]
    {g : N → P} {f : M → N} (hg : IsOrderDividingMap g) (hf : IsOrderDividingMap f) :
    IsOrderDividingMap (g ∘ f) :=
  fun x ↦ (hf x).trans (hg (f x))

/-- Every injective monoid homomorphism is order-dividing. -/
theorem isOrderDividingMap_of_injective_monoidHom {M N : Type*} [Monoid M] [Monoid N]
    (f : M →* N) (hf : Function.Injective f) : IsOrderDividingMap f :=
  fun x ↦ by rw [orderOf_injective f hf x]

/-- Transport of an order-dividing bijection along group isomorphisms on source and target. -/
theorem exists_equiv_orderOf_dvd_of_mulEquiv {G₁ G₂ H₁ H₂ : Type*} [Group G₁] [Group G₂]
    [Group H₁] [Group H₂] (eG : G₁ ≃* G₂) (eH : H₁ ≃* H₂)
    (h : ∃ f : G₁ ≃ H₁, IsOrderDividingMap f) :
    ∃ f : G₂ ≃ H₂, IsOrderDividingMap f := by
  obtain ⟨f, hf⟩ := h
  refine ⟨(eG.symm.toEquiv.trans f).trans eH.toEquiv, fun x ↦ ?_⟩
  change orderOf x ∣ orderOf (eH.toMonoidHom (f (eG.symm.toMonoidHom x)))
  rw [orderOf_injective eH.toMonoidHom eH.injective,
    ← orderOf_injective eG.symm.toMonoidHom eG.symm.injective x]
  exact hf (eG.symm x)

/-- If $f : G \simeq H$ is an order-dividing bijection between finite groups, then
$\psi(G) \le \psi(H)$. -/
theorem elementOrderSum_le_of_equiv_orderOf_dvd {G H : Type*} [Group G] [Group H] [Finite G]
    [Finite H] (f : G ≃ H) (hf : IsOrderDividingMap f) :
    Monoid.elementOrderSum G ≤ Monoid.elementOrderSum H := by
  classical
  let _ := Fintype.ofFinite G
  let _ := Fintype.ofFinite H
  rw [Monoid.elementOrderSum_eq_sum, Monoid.elementOrderSum_eq_sum]
  calc ∑ x : G, orderOf x
      ≤ ∑ x : G, orderOf (f x) := Finset.sum_le_sum fun x _ ↦
        Nat.le_of_dvd (isOfFinOrder_of_finite (f x)).orderOf_pos (hf x)
    _ = ∑ y : H, orderOf y := Fintype.sum_equiv f (fun x ↦ orderOf (f x)) orderOf fun _ ↦ rfl

end Core

section LadischSolvable

private lemma exists_mem_coset_orderOf_eq_of_coprime {G : Type*} [Group G] [Finite G]
    {N : Subgroup G} [N.Normal] {p : ℕ} (hp : p.Prime) (hexp : ∀ n ∈ N, n ^ p = 1)
    (g : G) (hndvd : ¬ p ∣ orderOf (QuotientGroup.mk' N g)) :
    ∃ x : G, QuotientGroup.mk' N x = QuotientGroup.mk' N g ∧
      orderOf x = orderOf (QuotientGroup.mk' N g) := by
  set d := orderOf (QuotientGroup.mk' N g)
  have hd_pos : 0 < d := (isOfFinOrder_of_finite _).orderOf_pos
  rcases eq_or_ne d 1 with hd1 | hd_ne1
  · refine ⟨1, ?_, by rw [hd1, orderOf_one]⟩
    rw [map_one, Eq.symm (orderOf_eq_one_iff.mp hd1)]
  have : NeZero d := ⟨hd_pos.ne'⟩
  have hgd_mem : g ^ d ∈ N := by
    rw [← QuotientGroup.eq_one_iff]
    change QuotientGroup.mk' N (g ^ d) = 1
    rw [map_pow]
    exact pow_orderOf_eq_one _
  have hgdp : g ^ (d * p) = 1 := by
    rw [pow_mul]
    exact hexp (g ^ d) hgd_mem
  have hord_dvd : orderOf g ∣ d * p := orderOf_dvd_of_pow_eq_one hgdp
  have hd_dvd : d ∣ orderOf g := orderOf_map_dvd (QuotientGroup.mk' N) g
  have hcop : Nat.Coprime p d := hp.coprime_iff_not_dvd.mpr hndvd
  let u : (ZMod d)ˣ := ZMod.unitOfCoprime p hcop
  let k : ℕ := ((u⁻¹ : (ZMod d)ˣ) : ZMod d).val
  have hpk : p * k ≡ 1 [MOD d] := by
    rw [← ZMod.natCast_eq_natCast_iff]
    push_cast [k]
    have hmul : (u : ZMod d) * ((u⁻¹ : (ZMod d)ˣ) : ZMod d) = 1 := by
      rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
    simp [u] at hmul ⊢
  have hpow_mod : (g ^ (p * k)) ^ d = 1 := by
    rw [← pow_mul, show p * k * d = d * p * k by ring, pow_mul, hgdp, one_pow]
  have hq_eq : QuotientGroup.mk' N (g ^ (p * k)) = QuotientGroup.mk' N g := by
    rw [map_pow, ← pow_mod_orderOf (QuotientGroup.mk' N g) (p * k),
      show p * k % d = 1 % d from hpk, Nat.mod_eq_of_lt (Nat.one_lt_iff_ne_zero_and_ne_one.mpr
        ⟨hd_pos.ne', hd_ne1⟩), pow_one]
  refine ⟨g ^ (p * k), hq_eq, Nat.dvd_antisymm (orderOf_dvd_of_pow_eq_one hpow_mod) ?_⟩
  have h := orderOf_map_dvd (QuotientGroup.mk' N) (g ^ (p * k))
  rwa [hq_eq] at h

private lemma zmod_castHom_fiber_orderOf {m k p : ℕ} (hp : p.Prime) (hm : 0 < m) (_hk : 1 ≤ k)
    (y : Multiplicative (ZMod m)) :
    let n := p ^ k * m
    have : NeZero m := ⟨hm.ne'⟩
    have : NeZero n := ⟨(mul_pos (pow_pos hp.pos k) hm).ne'⟩
    let π : Multiplicative (ZMod n) →* Multiplicative (ZMod m) :=
      AddMonoidHom.toMultiplicative (ZMod.castHom (dvd_mul_left m (p ^ k)) (ZMod m))
    (p ∣ orderOf y → ∀ z : Multiplicative (ZMod n), π z = y → p ^ k * orderOf y ∣ orderOf z) ∧
      (¬ p ∣ orderOf y → ∃ z₀ : Multiplicative (ZMod n), π z₀ = y ∧ orderOf z₀ = orderOf y ∧
        ∀ z : Multiplicative (ZMod n), π z = y → z ≠ z₀ → p * orderOf y ∣ orderOf z) := by
  dsimp only
  set n := p ^ k * m
  have : NeZero m := ⟨hm.ne'⟩
  have : NeZero n := ⟨(mul_pos (pow_pos hp.pos k) hm).ne'⟩
  let π : Multiplicative (ZMod n) →* Multiplicative (ZMod m) :=
    AddMonoidHom.toMultiplicative (ZMod.castHom (dvd_mul_left m (p ^ k)) (ZMod m))
  set e := orderOf y
  have he_pos : 0 < e := (isOfFinOrder_of_finite y).orderOf_pos
  have he_dvd_m : e ∣ m := by
    simpa [Nat.card_eq_fintype_card, Fintype.card_multiplicative, ZMod.card] using
      orderOf_dvd_natCard y
  have hπ_surj : Function.Surjective π := by
    intro a
    obtain ⟨b, rfl⟩ := ZMod.castHom_surjective (dvd_mul_left m (p ^ k)) (Multiplicative.toAdd a)
    exact ⟨Multiplicative.ofAdd b, rfl⟩
  have : Fact p.Prime := ⟨hp⟩
  have hker_isP : IsPGroup p π.ker := by
    rw [IsPGroup.iff_card]
    refine ⟨k, ?_⟩
    have hmul := Subgroup.card_mul_index π.ker
    rw [Subgroup.index_eq_card,
      Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective π hπ_surj).toEquiv,
      Nat.card_eq_fintype_card (α := Multiplicative (ZMod m)), Fintype.card_multiplicative,
      ZMod.card m, Nat.card_eq_fintype_card (α := Multiplicative (ZMod n)),
      Fintype.card_multiplicative, ZMod.card n] at hmul
    have hmul' : Nat.card π.ker * m = p ^ k * m := hmul
    exact Nat.eq_of_mul_eq_mul_right hm hmul'
  constructor
  · intro hpe z hz
    have he_dvd_z : e ∣ orderOf z := by
      have h := orderOf_map_dvd π z
      rwa [hz] at h
    have hzd_pos : 0 < orderOf z := (isOfFinOrder_of_finite z).orderOf_pos
    have hpow_z : z ^ orderOf z = 1 := pow_orderOf_eq_one z
    have hadd_z : orderOf z • Multiplicative.toAdd z = 0 := congrArg Multiplicative.toAdd hpow_z
    have hn_dvd : n ∣ orderOf z * (Multiplicative.toAdd z).val := by
      rw [nsmul_eq_mul] at hadd_z
      rw [← ZMod.natCast_eq_zero_iff]
      push_cast
      rw [ZMod.natCast_zmod_val]
      exact hadd_z
    have hy_add_ord : addOrderOf (Multiplicative.toAdd y) = e := by
      rw [← orderOf_ofAdd_eq_addOrderOf]; rfl
    have hy_val : (Multiplicative.toAdd y).val * e % m = 0 := by
      have h0 : e • Multiplicative.toAdd y = 0 := by
        rw [← hy_add_ord, addOrderOf_nsmul_eq_zero]
      rw [nsmul_eq_mul, mul_comm] at h0
      have hdvd : m ∣ (Multiplicative.toAdd y).val * e := by
        rw [← ZMod.natCast_eq_zero_iff]
        push_cast
        simpa [ZMod.natCast_zmod_val] using h0
      exact Nat.mod_eq_zero_of_dvd hdvd
    have hy_dvd_m : m ∣ (Multiplicative.toAdd y).val * e := Nat.dvd_of_mod_eq_zero hy_val
    set r := m.factorization p
    have hm_ne : m ≠ 0 := hm.ne'
    have hpe1 : p ^ 1 ∣ e := by simpa using hpe
    have hr_pos : 1 ≤ r := (hp.pow_dvd_iff_le_factorization hm_ne).mp
      (dvd_trans hpe1 he_dvd_m)
    have hy_ne0 : (Multiplicative.toAdd y).val ≠ 0 := by
      intro h0
      have hy0 : y = 1 := Multiplicative.toAdd.injective (ZMod.val_injective m (by simpa using h0))
      have he1 : e = 1 := by simp [e, hy0]
      rw [he1] at hpe
      exact hp.not_dvd_one hpe
    have hfac_e_pos : 1 ≤ e.factorization p :=
      (hp.pow_dvd_iff_le_factorization he_pos.ne').mp hpe1
    have hfac_e_le : e.factorization p ≤ r :=
      Nat.factorization_le_iff_dvd he_pos.ne' hm_ne |>.mpr he_dvd_m p
    have hgcd_eq : Nat.gcd m (Multiplicative.toAdd y).val * e = m := by
      have h := ZMod.addOrderOf_coe (Multiplicative.toAdd y).val hm_ne
      rw [ZMod.natCast_zmod_val, hy_add_ord] at h
      rw [h, Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)]
    have hgcd_ne : Nat.gcd m (Multiplicative.toAdd y).val ≠ 0 :=
      Nat.ne_of_gt (Nat.gcd_pos_of_pos_left _ hm)
    have hfac_gcd :
        min r ((Multiplicative.toAdd y).val.factorization p) + e.factorization p = r := by
      have h := congrArg (fun x ↦ x.factorization p) hgcd_eq
      rw [Nat.factorization_mul hgcd_ne he_pos.ne', Finsupp.add_apply,
        Nat.factorization_gcd hm_ne hy_ne0] at h
      exact h
    have hfac_y_lt : (Multiplicative.toAdd y).val.factorization p < r := by omega
    have hz_mod : (Multiplicative.toAdd z).val ≡ (Multiplicative.toAdd y).val [MOD m] := by
      have hπz : ZMod.castHom (dvd_mul_left m (p ^ k)) (ZMod m) (Multiplicative.toAdd z) =
          Multiplicative.toAdd y := hz
      rw [← ZMod.natCast_zmod_val (Multiplicative.toAdd z), map_natCast,
        ← ZMod.natCast_zmod_val (Multiplicative.toAdd y)] at hπz
      exact (ZMod.natCast_eq_natCast_iff _ _ m).mp hπz
    have hpr_dvd_m : p ^ r ∣ m := Nat.ordProj_dvd m p
    have hpr_ndvd_y : ¬ p ^ r ∣ (Multiplicative.toAdd y).val := by
      intro h
      have := (hp.pow_dvd_iff_le_factorization hy_ne0).mp h
      omega
    have hpr_ndvd_z : ¬ p ^ r ∣ (Multiplicative.toAdd z).val := by
      intro h
      exact hpr_ndvd_y (hz_mod.dvd_iff hpr_dvd_m |>.mp h)
    have hz_ne0 : (Multiplicative.toAdd z).val ≠ 0 := fun h0 ↦
      hpr_ndvd_z (h0 ▸ dvd_zero _)
    have hfac_z_lt : (Multiplicative.toAdd z).val.factorization p < r := by
      by_contra hge
      exact hpr_ndvd_z ((hp.pow_dvd_iff_le_factorization hz_ne0).mpr (by omega))
    have hfac_z_eq_y : (Multiplicative.toAdd z).val.factorization p =
        (Multiplicative.toAdd y).val.factorization p := by
      have hmod_pr : (Multiplicative.toAdd z).val ≡ (Multiplicative.toAdd y).val [MOD p ^ r] :=
        hz_mod.of_dvd hpr_dvd_m
      have hy_dvd_pow : p ^ ((Multiplicative.toAdd y).val.factorization p) ∣
          (Multiplicative.toAdd z).val := by
        refine (hmod_pr.of_dvd (pow_dvd_pow p hfac_y_lt.le)).dvd_iff (dvd_refl _) |>.mpr ?_
        exact Nat.ordProj_dvd _ _
      have hy_ndvd_succ : ¬ p ^ ((Multiplicative.toAdd y).val.factorization p + 1) ∣
          (Multiplicative.toAdd z).val := by
        intro h
        have h1 := (hmod_pr.of_dvd (pow_dvd_pow p hfac_y_lt)).dvd_iff (dvd_refl _) |>.mp h
        have := (hp.pow_dvd_iff_le_factorization hy_ne0).mp h1
        omega
      have hle := (hp.pow_dvd_iff_le_factorization hz_ne0).mp hy_dvd_pow
      by_contra hne
      have hlt : (Multiplicative.toAdd y).val.factorization p + 1 ≤
          (Multiplicative.toAdd z).val.factorization p := by
        have : (Multiplicative.toAdd y).val.factorization p <
            (Multiplicative.toAdd z).val.factorization p := lt_of_le_of_ne hle (Ne.symm hne)
        omega
      exact hy_ndvd_succ ((hp.pow_dvd_iff_le_factorization hz_ne0).mpr hlt)
    have hfac_y_add_e : r ≤ (Multiplicative.toAdd y).val.factorization p + e.factorization p := by
      omega
    have hfac_n_le : k + r ≤ (orderOf z).factorization p +
        (Multiplicative.toAdd z).val.factorization p := by
      have h1 := Nat.factorization_le_iff_dvd (mul_pos (pow_pos hp.pos k) hm).ne'
        (mul_ne_zero hzd_pos.ne' hz_ne0) |>.mpr hn_dvd p
      rw [Nat.factorization_mul (pow_pos hp.pos k).ne' hm_ne,
        Nat.factorization_mul hzd_pos.ne' hz_ne0, Finsupp.add_apply, Finsupp.add_apply,
        hp.factorization_pow, Finsupp.single_eq_same] at h1
      exact h1
    have hfac_pk_e_le : k + e.factorization p ≤ (orderOf z).factorization p := by
      omega
    refine (Nat.factorization_le_iff_dvd (mul_pos (pow_pos hp.pos k) he_pos).ne'
      hzd_pos.ne').mp fun q ↦ ?_
    rw [Nat.factorization_mul (pow_pos hp.pos k).ne' he_pos.ne', Finsupp.add_apply]
    by_cases hqp : q = p
    · subst hqp
      rw [hp.factorization_pow, Finsupp.single_eq_same]
      exact hfac_pk_e_le
    · rw [hp.factorization_pow, Finsupp.single_eq_of_ne hqp, zero_add]
      exact Nat.factorization_le_iff_dvd he_pos.ne' hzd_pos.ne' |>.mpr he_dvd_z q
  · intro hpndvd
    obtain ⟨z₁, hz₁⟩ := hπ_surj y
    have hz₁_ker : z₁ ^ e ∈ π.ker := by
      rw [MonoidHom.mem_ker, map_pow, hz₁, pow_orderOf_eq_one]
    obtain ⟨b, hb_pow⟩ := hker_isP ⟨z₁ ^ e, hz₁_ker⟩
    have hz₁_pow : z₁ ^ (e * p ^ b) = 1 := by
      rw [pow_mul]
      exact congrArg Subtype.val hb_pow
    have hcop : Nat.Coprime (p ^ b) e := (hp.coprime_iff_not_dvd.mpr hpndvd).pow_left b
    rcases eq_or_ne e 1 with he1 | he_ne1
    · refine ⟨1, ?_, by rw [he1, orderOf_one], fun z hz hzne ↦ ?_⟩
      · rw [map_one]
        exact (orderOf_eq_one_iff.mp he1).symm
      · have hz_ker : z ∈ π.ker := by
          rw [MonoidHom.mem_ker, hz]
          exact orderOf_eq_one_iff.mp he1
        obtain ⟨j, hj⟩ := hker_isP ⟨z, hz_ker⟩
        have hord_dvd : orderOf z ∣ p ^ j := orderOf_dvd_of_pow_eq_one (congrArg Subtype.val hj)
        obtain ⟨r, _, hr⟩ := (Nat.dvd_prime_pow hp).mp hord_dvd
        have hr0 : r ≠ 0 := fun h0 ↦ hzne (orderOf_eq_one_iff.mp (by rw [hr, h0, pow_zero]))
        rw [he1, mul_one, hr]
        exact dvd_pow_self p hr0
    · have : NeZero e := ⟨he_pos.ne'⟩
      let u : (ZMod e)ˣ := ZMod.unitOfCoprime (p ^ b) hcop
      let t : ℕ := ((u⁻¹ : (ZMod e)ˣ) : ZMod e).val
      have hpt : p ^ b * t ≡ 1 [MOD e] := by
        rw [← ZMod.natCast_eq_natCast_iff]
        push_cast [t]
        have hmul : (u : ZMod e) * ((u⁻¹ : (ZMod e)ˣ) : ZMod e) = 1 := by
          rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
        simp [u]
      let z₀ := z₁ ^ (p ^ b * t)
      have hz₀_map : π z₀ = y := by
        rw [map_pow, hz₁, ← pow_mod_orderOf y (p ^ b * t),
          show p ^ b * t % e = 1 % e from hpt,
          Nat.mod_eq_of_lt (Nat.one_lt_iff_ne_zero_and_ne_one.mpr ⟨he_pos.ne', he_ne1⟩), pow_one]
      have hz₀_pow : z₀ ^ e = 1 := by
        dsimp [z₀]
        rw [← pow_mul, show p ^ b * t * e = e * p ^ b * t by ring, pow_mul, hz₁_pow, one_pow]
      have hz₀_ord : orderOf z₀ = e := by
        refine Nat.dvd_antisymm (orderOf_dvd_of_pow_eq_one hz₀_pow) ?_
        have h := orderOf_map_dvd π z₀
        rwa [hz₀_map] at h
      refine ⟨z₀, hz₀_map, hz₀_ord, fun z hz hzne ↦ ?_⟩
      let w := z * z₀⁻¹
      have hw_ker : w ∈ π.ker := by
        rw [MonoidHom.mem_ker, map_mul, map_inv, hz, hz₀_map, mul_inv_cancel]
      have hw_ne1 : w ≠ 1 := fun h1 ↦ hzne (mul_inv_eq_one.mp h1)
      obtain ⟨j, hj⟩ := hker_isP ⟨w, hw_ker⟩
      have hw_dvd : orderOf w ∣ p ^ j := orderOf_dvd_of_pow_eq_one (congrArg Subtype.val hj)
      obtain ⟨r, _, hr⟩ := (Nat.dvd_prime_pow hp).mp hw_dvd
      have hr0 : r ≠ 0 := fun h0 ↦ hw_ne1 (orderOf_eq_one_iff.mp (by rw [hr, h0, pow_zero]))
      have hcomm : Commute w z₀ := mul_comm w z₀
      have hcop_wz : Nat.Coprime (orderOf w) (orderOf z₀) := by
        rw [hr, hz₀_ord]
        exact (hp.coprime_iff_not_dvd.mpr hpndvd).pow_left r
      have hzw : z = w * z₀ := by simp [w]
      have hord_z : orderOf z = p ^ r * e := by
        rw [hzw, hcomm.orderOf_mul_eq_mul_orderOf_of_coprime hcop_wz, hr, hz₀_ord]
      rw [hord_z]
      exact Nat.mul_dvd_mul_right (dvd_pow_self p hr0) e

private theorem exists_equiv_orderOf_dvd_of_isSolvable_aux :
    ∀ (n : ℕ) (G : Type*) [Group G] [Finite G] [_root_.Group.IsSolvable G],
      Nat.card G = n →
        ∃ f : G ≃ Multiplicative (ZMod n), IsOrderDividingMap f := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro G _ _ _ hcard
    by_cases hnt : Nontrivial G
    · have hfin_G : Finite G := inferInstance
      obtain ⟨M, hM, _⟩ :=
        (eq_bot_or_exists_atom_le (⊤ : PaperLib.NormalSubgroup G)).resolve_left top_ne_bot
      have hN_min : PaperLib.Subgroup.IsMinimalNormal M.toSubgroup :=
        (PaperLib.NormalSubgroup.isAtom_iff M).mp hM
      obtain ⟨_, p, hp, hNP, hexp⟩ :=
        hN_min.exists_prime_isPGroup_exponent_of_isSolvable
      let N : Subgroup G := M.toSubgroup
      have hN_norm : N.Normal := M.isNormal'
      have hN_ne : N ≠ ⊥ := hN_min.ne_bot
      have : Fact p.Prime := ⟨hp⟩
      obtain ⟨k, hk_eq⟩ := hNP.exists_card_eq
      have hk_pos : 1 ≤ k := by
        by_contra hk0
        have hk_eq0 : k = 0 := by omega
        rw [hk_eq0, pow_zero] at hk_eq
        exact hN_ne (Subgroup.card_eq_one.mp hk_eq)
      let Q := G ⧸ N
      let q : G →* Q := QuotientGroup.mk' N
      set m := Nat.card Q
      have hm_pos : 0 < m := Nat.card_pos
      have hn_eq : n = p ^ k * m := by
        have hmul := N.card_mul_index
        rw [hk_eq, N.index_eq_card, hcard] at hmul
        exact hmul.symm
      have hm_lt : m < n := by
        rw [hn_eq]
        have h1lt : 1 < p ^ k := one_lt_pow₀ hp.one_lt (by omega)
        nlinarith
      obtain ⟨fQ, hfQ⟩ := ih m hm_lt Q rfl
      subst hn_eq
      have : NeZero m := ⟨hm_pos.ne'⟩
      have : NeZero (p ^ k * m) := ⟨(mul_pos (pow_pos hp.pos k) hm_pos).ne'⟩
      let π : Multiplicative (ZMod (p ^ k * m)) →* Multiplicative (ZMod m) :=
        AddMonoidHom.toMultiplicative (ZMod.castHom (dvd_mul_left m (p ^ k)) (ZMod m))
      have hπ_surj : Function.Surjective π := by
        intro a
        obtain ⟨b, rfl⟩ := ZMod.castHom_surjective (dvd_mul_left m (p ^ k)) (Multiplicative.toAdd a)
        exact ⟨Multiplicative.ofAdd b, rfl⟩
      classical
      let _ := Fintype.ofFinite G
      let _ := Fintype.ofFinite Q
      have hfiber_bij : ∀ c : Q,
          {x : G // q x = c} ≃ {z : Multiplicative (ZMod (p ^ k * m)) // π z = fQ c} := by
        intro c
        have hcard_c : Fintype.card {x : G // q x = c} = p ^ k := by
          obtain ⟨g₀, rfl⟩ := QuotientGroup.mk'_surjective N c
          have heq : N ≃ {x : G // q x = q g₀} :=
            { toFun := fun n ↦ ⟨n.1 * g₀, by
                have hq1 : q n.1 = 1 := (QuotientGroup.eq_one_iff n.1).mpr n.2
                change q (n.1 * g₀) = q g₀
                rw [map_mul, hq1, one_mul]⟩
              invFun := fun x ↦ ⟨x.1 * g₀⁻¹, by
                rw [← QuotientGroup.eq_one_iff]
                change q (x.1 * g₀⁻¹) = 1
                rw [map_mul, map_inv, x.2, mul_inv_cancel]⟩
              left_inv := fun n ↦ Subtype.ext (by simp)
              right_inv := fun x ↦ Subtype.ext (by simp) }
          rw [← Fintype.card_congr heq, ← Nat.card_eq_fintype_card, hk_eq]
        have hcard_π : Fintype.card {z : Multiplicative (ZMod (p ^ k * m)) // π z = fQ c} =
            p ^ k := by
          obtain ⟨z₀, hz₀⟩ := hπ_surj (fQ c)
          have heq : π.ker ≃ {z : Multiplicative (ZMod (p ^ k * m)) // π z = fQ c} :=
            { toFun := fun u ↦ ⟨u.1 * z₀, by
                rw [map_mul, MonoidHom.mem_ker.mp u.2, one_mul, hz₀]⟩
              invFun := fun z ↦ ⟨z.1 * z₀⁻¹, by
                rw [MonoidHom.mem_ker, map_mul, map_inv, z.2, hz₀, mul_inv_cancel]⟩
              left_inv := fun u ↦ Subtype.ext (by simp)
              right_inv := fun z ↦ Subtype.ext (by simp) }
          have hker_card : Nat.card π.ker = p ^ k := by
            have hmul := Subgroup.card_mul_index π.ker
            rw [Subgroup.index_eq_card,
              Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective π hπ_surj).toEquiv,
              Nat.card_eq_fintype_card (α := Multiplicative (ZMod m)), Fintype.card_multiplicative,
              ZMod.card m, Nat.card_eq_fintype_card (α := Multiplicative (ZMod (p ^ k * m))),
              Fintype.card_multiplicative, ZMod.card (p ^ k * m)] at hmul
            exact Nat.eq_of_mul_eq_mul_right hm_pos hmul
          rw [← Fintype.card_congr heq, ← Nat.card_eq_fintype_card, hker_card]
        exact Fintype.equivOfCardEq (hcard_c.trans hcard_π.symm)
      -- For each `c : Q`, refine `hfiber_bij c` when `¬ p ∣ orderOf (fQ c)` to send `x₀` to `z₀`.
      have hfiber_good : ∀ c : Q, ∃ φ : {x : G // q x = c} ≃
          {z : Multiplicative (ZMod (p ^ k * m)) // π z = fQ c},
          ∀ x : {x : G // q x = c}, orderOf x.1 ∣ orderOf (φ x).1 := by
        intro c
        have h_spec := zmod_castHom_fiber_orderOf hp hm_pos hk_pos (fQ c)
        set e := orderOf (fQ c)
        set d := orderOf c
        have hde : d ∣ e := hfQ c
        by_cases hpe : p ∣ e
        · refine ⟨hfiber_bij c, fun x ↦ ?_⟩
          have hord_x_dvd : orderOf x.1 ∣ p * d := by
            obtain ⟨g₀, rfl⟩ := QuotientGroup.mk'_surjective N c
            have hxd_mem : x.1 ^ d ∈ N := by
              rw [← QuotientGroup.eq_one_iff]
              change q (x.1 ^ d) = 1
              rw [map_pow, x.2, pow_orderOf_eq_one]
            exact orderOf_dvd_of_pow_eq_one (by rw [mul_comm, pow_mul]; exact hexp _ hxd_mem)
          have hpd_dvd : p * d ∣ p ^ k * e := by
            have hpk_dvd : p ∣ p ^ k := dvd_pow_self p (by omega)
            exact Nat.mul_dvd_mul hpk_dvd hde
          have he_dvd_z : p ^ k * e ∣ orderOf ((hfiber_bij c x).1) :=
            h_spec.1 hpe ((hfiber_bij c x).1) ((hfiber_bij c x).2)
          exact hord_x_dvd.trans (hpd_dvd.trans he_dvd_z)
        · have hpnd : ¬ p ∣ d := fun h ↦ hpe (h.trans hde)
          obtain ⟨g₀, hg₀⟩ := QuotientGroup.mk'_surjective N c
          have hpnd_g₀ : ¬ p ∣ orderOf (QuotientGroup.mk' N g₀) := by
            change ¬ p ∣ orderOf (q g₀); rw [hg₀]; exact hpnd
          obtain ⟨x₀, hx₀_q, hx₀_ord⟩ :=
            exists_mem_coset_orderOf_eq_of_coprime hp hexp g₀ hpnd_g₀
          have hx₀_mem : q x₀ = c := (hx₀_q : q x₀ = q g₀).trans hg₀
          obtain ⟨z₀, hz₀_π, hz₀_ord, hz₀_other⟩ := h_spec.2 hpe
          let x₀' : {x : G // q x = c} := ⟨x₀, hx₀_mem⟩
          let z₀' : {z : Multiplicative (ZMod (p ^ k * m)) // π z = fQ c} := ⟨z₀, hz₀_π⟩
          let b₀ := hfiber_bij c
          let φ : {x : G // q x = c} ≃ {z : Multiplicative (ZMod (p ^ k * m)) // π z = fQ c} :=
            b₀.trans (Equiv.swap (b₀ x₀') z₀')
          refine ⟨φ, fun x ↦ ?_⟩
          by_cases hxx₀ : x = x₀'
          · subst hxx₀
            have hφx : φ x₀' = z₀' := by simp [φ, Equiv.swap_apply_left]
            rw [hφx]
            change orderOf x₀ ∣ orderOf z₀
            rw [hx₀_ord, show QuotientGroup.mk' N g₀ = c from hg₀, hz₀_ord]
            exact hde
          · have hφx_ne : φ x ≠ z₀' := fun h ↦ hxx₀ (φ.injective (h.trans (by simp [φ])))
            have hφx_ne_val : (φ x).1 ≠ z₀ := fun h ↦ hφx_ne (Subtype.ext h)
            have hord_x_dvd : orderOf x.1 ∣ p * d := by
              have hxd_mem : x.1 ^ d ∈ N := by
                rw [← QuotientGroup.eq_one_iff]
                change q (x.1 ^ d) = 1
                rw [map_pow, x.2, pow_orderOf_eq_one]
              exact orderOf_dvd_of_pow_eq_one (by rw [mul_comm, pow_mul]; exact hexp _ hxd_mem)
            have hpd_dvd : p * d ∣ p * e := Nat.mul_dvd_mul_left p hde
            have hpe_dvd_z : p * e ∣ orderOf (φ x).1 :=
              hz₀_other (φ x).1 (φ x).2 hφx_ne_val
            exact hord_x_dvd.trans (hpd_dvd.trans hpe_dvd_z)
      choose φ hφ using hfiber_good
      let eG : G ≃ Σ c : Q, {x : G // q x = c} :=
        { toFun := fun x ↦ ⟨q x, ⟨x, rfl⟩⟩
          invFun := fun p ↦ p.2.1
          left_inv := fun _ ↦ rfl
          right_inv := fun ⟨c, x, hx⟩ ↦ by subst hx; rfl }
      let eC : Multiplicative (ZMod (p ^ k * m)) ≃
          Σ c : Q, {z : Multiplicative (ZMod (p ^ k * m)) // π z = fQ c} :=
        { toFun := fun z ↦ ⟨fQ.symm (π z), ⟨z, by simp⟩⟩
          invFun := fun p ↦ p.2.1
          left_inv := fun _ ↦ rfl
          right_inv := fun ⟨c, z, hz⟩ ↦ by
            have h1 : fQ.symm (π z) = c := by rw [hz, fQ.symm_apply_apply]
            cases h1; rfl }
      let eMid : (Σ c : Q, {x : G // q x = c}) ≃
          (Σ c : Q, {z : Multiplicative (ZMod (p ^ k * m)) // π z = fQ c}) :=
        Equiv.sigmaCongrRight φ
      let f : G ≃ Multiplicative (ZMod (p ^ k * m)) := (eG.trans eMid).trans eC.symm
      refine ⟨f, fun x ↦ ?_⟩
      simpa [f, eG, eC, eMid] using hφ (q x) ⟨x, rfl⟩
    · have hsub : Subsingleton G := not_nontrivial_iff_subsingleton.mp hnt
      have : Unique G := ⟨⟨1⟩, fun a ↦ Subsingleton.elim a 1⟩
      have hn1 : n = 1 := hcard ▸ Nat.card_unique
      subst hn1
      let e1 : G ≃ Multiplicative (ZMod 1) :=
        { toFun := fun _ ↦ 1
          invFun := fun _ ↦ 1
          left_inv := fun _ ↦ Subsingleton.elim _ _
          right_inv := fun _ ↦ Subsingleton.elim _ _ }
      refine ⟨e1, fun x ↦ ?_⟩
      rw [Subsingleton.elim x 1, orderOf_one]
      exact one_dvd _

/-- **Ladisch's theorem**: every finite solvable group $G$ admits a bijection
$f : G \simeq \mathrm{Multiplicative}(\mathbb{Z}/|G|\mathbb{Z})$ such that
$\mathrm{ord}(x) \mid \mathrm{ord}(f(x))$ for every $x \in G$. -/
theorem exists_equiv_orderOf_dvd_of_isSolvable (G : Type*) [Group G] [Finite G]
    [_root_.Group.IsSolvable G] :
    ∃ f : G ≃ Multiplicative (ZMod (Nat.card G)), IsOrderDividingMap f :=
  exists_equiv_orderOf_dvd_of_isSolvable_aux (Nat.card G) G rfl

end LadischSolvable

section Witnesses

private lemma natCard_alternatingGroup_fin_five :
    Nat.card (alternatingGroup (Fin 5)) = 60 := by
  have h2 := two_mul_nat_card_alternatingGroup (α := Fin 5)
  rw [Nat.card_eq_fintype_card (α := Equiv.Perm (Fin 5)), Fintype.card_perm, Fintype.card_fin] at h2
  have h120 : Nat.factorial 5 = 120 := by decide
  rw [h120] at h2
  omega

private lemma multiset_mem_of_sum_le_five_ob {m : Multiset ℕ} (hsum : m.sum ≤ 5)
    (hge : ∀ a ∈ m, 2 ≤ a) :
    m = 0 ∨ m = {2} ∨ m = {3} ∨ m = {4} ∨ m = {5} ∨ m = {2, 2} ∨ m = {2, 3} := by
  induction m using Quotient.inductionOn with
  | h l =>
    match l with
    | [] => exact Or.inl rfl
    | [a] =>
      have ha2 : 2 ≤ a := hge a (by simp)
      have ha5 : a ≤ 5 := by simpa using hsum
      rcases (by omega : a = 2 ∨ a = 3 ∨ a = 4 ∨ a = 5) with rfl | rfl | rfl | rfl <;> simp
    | [a, b] =>
      have ha2 : 2 ≤ a := hge a (by simp)
      have hb2 : 2 ≤ b := hge b (by simp)
      have hab : a + b ≤ 5 := by simpa using hsum
      rcases (by omega : (a = 2 ∧ b = 2) ∨ (a = 2 ∧ b = 3) ∨ (a = 3 ∧ b = 2)) with
        ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Multiset.pair_comm 3 2))))))
    | a :: b :: c :: t =>
      have ha2 : 2 ≤ a := hge a (by simp)
      have hb2 : 2 ≤ b := hge b (by simp)
      have hc2 : 2 ≤ c := hge c (by simp)
      have h1 : a + (b + (c + t.sum)) ≤ 5 := by simpa using hsum
      omega

private lemma cycleType_alternatingGroup_fin_five (g : alternatingGroup (Fin 5)) :
    g.1.cycleType = 0 ∨ g.1.cycleType = {2, 2} ∨ g.1.cycleType = {3} ∨ g.1.cycleType = {5} := by
  have hsum : g.1.cycleType.sum ≤ 5 := by simpa using g.1.sum_cycleType_le
  have hsign : (-1 : ℤˣ) ^ (g.1.cycleType.sum + g.1.cycleType.card) = 1 := by
    rw [← Equiv.Perm.sign_of_cycleType, Equiv.Perm.mem_alternatingGroup.mp g.2]
  rcases multiset_mem_of_sum_le_five_ob hsum
    (fun _ ha ↦ Equiv.Perm.two_le_of_mem_cycleType ha) with h | h | h | h | h | h | h <;>
    rw [h] at hsign ⊢ <;> first | (simp; done) | (exfalso; revert hsign; decide)

private lemma orderOf_alternatingGroup_fin_five_mem (g : alternatingGroup (Fin 5)) :
    orderOf g = 1 ∨ orderOf g = 2 ∨ orderOf g = 3 ∨ orderOf g = 5 := by
  rw [← Subgroup.orderOf_coe, ← Equiv.Perm.lcm_cycleType]
  rcases cycleType_alternatingGroup_fin_five g with h | h | h | h
  · rw [h]; simp
  · rw [h]; decide
  · rw [h]; decide
  · rw [h]; decide

private lemma orderOf_alternatingGroup_fin_five_eq_iff_cycleType (g : alternatingGroup (Fin 5)) :
    (orderOf g = 1 ↔ g.1.cycleType = 0) ∧
      (orderOf g = 2 ↔ g.1.cycleType = {2, 2}) ∧
      (orderOf g = 3 ↔ g.1.cycleType = {3}) ∧
      (orderOf g = 5 ↔ g.1.cycleType = {5}) := by
  have hord : orderOf g = g.1.cycleType.lcm := by
    rw [← Subgroup.orderOf_coe, Equiv.Perm.lcm_cycleType]
  rcases cycleType_alternatingGroup_fin_five g with h | h | h | h <;>
    rw [hord, h] <;>
    refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp only [Multiset.lcm_zero, Multiset.insert_eq_cons, Multiset.lcm_cons,
      Multiset.lcm_singleton, normalize_eq, lcm_same, Multiset.zero_ne_cons,
      Multiset.cons_ne_zero] <;>
    decide

private lemma card_filter_cycleType_alternatingGroup_fin_five (m : Multiset ℕ)
    (heven : Even (m.sum + m.card)) :
    (Finset.univ.filter fun g : alternatingGroup (Fin 5) ↦ g.1.cycleType = m).card =
      (Finset.univ.filter fun σ : Equiv.Perm (Fin 5) ↦ σ.cycleType = m).card := by
  symm
  refine Finset.card_bij
    (fun σ hσ ↦ ⟨σ, by
      rw [Equiv.Perm.mem_alternatingGroup, Equiv.Perm.sign_of_cycleType,
        (Finset.mem_filter.mp hσ).2]
      exact heven.neg_one_pow⟩)
    (fun σ hσ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hσ).2⟩)
    (fun _ _ _ _ h ↦ congrArg Subtype.val h) ?_
  intro g hg
  exact ⟨g.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hg).2⟩,
    Subtype.ext rfl⟩

private lemma card_filter_orderOf_alternatingGroup_fin_five :
    (Finset.univ.filter fun g : alternatingGroup (Fin 5) ↦ orderOf g = 1).card = 1 ∧
      (Finset.univ.filter fun g : alternatingGroup (Fin 5) ↦ orderOf g = 2).card = 15 ∧
      (Finset.univ.filter fun g : alternatingGroup (Fin 5) ↦ orderOf g = 3).card = 20 ∧
      (Finset.univ.filter fun g : alternatingGroup (Fin 5) ↦ orderOf g = 5).card = 24 := by
  have hfilt :
      (Finset.univ.filter fun g : alternatingGroup (Fin 5) ↦ orderOf g = 1) =
        (Finset.univ.filter fun g : alternatingGroup (Fin 5) ↦ g.1.cycleType = 0) ∧
      (Finset.univ.filter fun g : alternatingGroup (Fin 5) ↦ orderOf g = 2) =
        (Finset.univ.filter fun g : alternatingGroup (Fin 5) ↦ g.1.cycleType = {2, 2}) ∧
      (Finset.univ.filter fun g : alternatingGroup (Fin 5) ↦ orderOf g = 3) =
        (Finset.univ.filter fun g : alternatingGroup (Fin 5) ↦ g.1.cycleType = {3}) ∧
      (Finset.univ.filter fun g : alternatingGroup (Fin 5) ↦ orderOf g = 5) =
        (Finset.univ.filter fun g : alternatingGroup (Fin 5) ↦ g.1.cycleType = {5}) := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;> ext g <;>
      simp [orderOf_alternatingGroup_fin_five_eq_iff_cycleType g]
  rw [hfilt.1, hfilt.2.1, hfilt.2.2.1, hfilt.2.2.2,
    card_filter_cycleType_alternatingGroup_fin_five 0 (by decide),
    card_filter_cycleType_alternatingGroup_fin_five {2, 2} (by decide),
    card_filter_cycleType_alternatingGroup_fin_five {3} (by decide),
    card_filter_cycleType_alternatingGroup_fin_five {5} (by decide),
    Equiv.Perm.card_of_cycleType, Equiv.Perm.card_of_cycleType,
    Equiv.Perm.card_of_cycleType, Equiv.Perm.card_of_cycleType]
  decide

private lemma orderOf_zmod_sixty_eq (z : Multiplicative (ZMod 60)) :
    orderOf z = 60 / Nat.gcd 60 (Multiplicative.toAdd z).val := by
  have h1 : Multiplicative.ofAdd (Multiplicative.toAdd z) = z := rfl
  rw [← h1, orderOf_ofAdd_eq_addOrderOf]
  have h := ZMod.addOrderOf_coe (Multiplicative.toAdd z).val (by decide : 60 ≠ 0)
  rwa [ZMod.natCast_zmod_val] at h

private lemma card_filter_orderOf_zmod_sixty :
    (Finset.univ.filter fun z : Multiplicative (ZMod 60) ↦ orderOf z = 1).card = 1 ∧
      (Finset.univ.filter fun z : Multiplicative (ZMod 60) ↦
        orderOf z = 2 ∨ orderOf z = 4).card = 3 ∧
      (Finset.univ.filter fun z : Multiplicative (ZMod 60) ↦
        orderOf z = 3 ∨ orderOf z = 6 ∨ orderOf z = 12 ∨ orderOf z = 30).card = 16 ∧
      (Finset.univ.filter fun z : Multiplicative (ZMod 60) ↦
        orderOf z = 5 ∨ orderOf z = 10 ∨ orderOf z = 15 ∨ orderOf z = 20).card = 24 ∧
      (Finset.univ.filter fun z : Multiplicative (ZMod 60) ↦ orderOf z = 60).card = 16 := by
  simp_rw [orderOf_zmod_sixty_eq]
  decide

/-- Non-solvable base case (proved under standard Lean axioms): the alternating group $A_5$
admits an order-dividing bijection
$f : A_5 \simeq \mathrm{Multiplicative}(\mathbb{Z}/60\mathbb{Z})$. -/
theorem exists_equiv_orderOf_dvd_alternatingGroup_fin_five :
    ∃ f : alternatingGroup (Fin 5) ≃
      Multiplicative (ZMod (Nat.card (alternatingGroup (Fin 5)))), IsOrderDividingMap f := by
  rw [natCard_alternatingGroup_fin_five]
  let A := alternatingGroup (Fin 5)
  let C := Multiplicative (ZMod 60)
  let S1 := Finset.univ.filter fun g : A ↦ orderOf g = 1
  let S2 := Finset.univ.filter fun g : A ↦ orderOf g = 2
  let S3 := Finset.univ.filter fun g : A ↦ orderOf g = 3
  let S5 := Finset.univ.filter fun g : A ↦ orderOf g = 5
  let T1 := Finset.univ.filter fun z : C ↦ orderOf z = 1
  let T5 := Finset.univ.filter fun z : C ↦
    orderOf z = 5 ∨ orderOf z = 10 ∨ orderOf z = 15 ∨ orderOf z = 20
  let T3a := Finset.univ.filter fun z : C ↦
    orderOf z = 3 ∨ orderOf z = 6 ∨ orderOf z = 12 ∨ orderOf z = 30
  let T2a := Finset.univ.filter fun z : C ↦ orderOf z = 2 ∨ orderOf z = 4
  let T60 := Finset.univ.filter fun z : C ↦ orderOf z = 60
  have hT60_card : T60.card = 16 := card_filter_orderOf_zmod_sixty.2.2.2.2
  have hsplit : ∃ T60a T60b : Finset C, T60a ∪ T60b = T60 ∧ Disjoint T60a T60b ∧
      T60a.card = 4 ∧ T60b.card = 12 := by
    obtain ⟨T60a, hT60a_sub, hT60a_card⟩ := Finset.exists_subset_card_eq (by omega : 4 ≤ T60.card)
    refine ⟨T60a, T60 \ T60a, Finset.union_sdiff_of_subset hT60a_sub, disjoint_sdiff_self_right,
      hT60a_card, ?_⟩
    rw [Finset.card_sdiff_of_subset hT60a_sub, hT60_card, hT60a_card]
  obtain ⟨T60a, T60b, hT60_union, hT60_disj, hT60a_card, hT60b_card⟩ := hsplit
  let T3 := T3a ∪ T60a
  let T2 := T2a ∪ T60b
  have hS_cards := card_filter_orderOf_alternatingGroup_fin_five
  have hT_cards := card_filter_orderOf_zmod_sixty
  have hdisj_3a_60a : Disjoint T3a T60a := by
    rw [Finset.disjoint_left]
    intro z hz3 hz60
    have hz60' : orderOf z = 60 := by
      have hm : z ∈ T60 := hT60_union ▸ Finset.mem_union_left T60b hz60
      exact (Finset.mem_filter.mp hm).2
    have hz3' := (Finset.mem_filter.mp hz3).2
    omega
  have hdisj_2a_60b : Disjoint T2a T60b := by
    rw [Finset.disjoint_left]
    intro z hz2 hz60
    have hz60' : orderOf z = 60 := by
      have hm : z ∈ T60 := hT60_union ▸ Finset.mem_union_right T60a hz60
      exact (Finset.mem_filter.mp hm).2
    have hz2' := (Finset.mem_filter.mp hz2).2
    omega
  have e1 : S1 ≃ T1 := Fintype.equivOfCardEq (by
    simp only [Fintype.card_coe]
    exact hS_cards.1.trans hT_cards.1.symm)
  have e2 : S2 ≃ T2 := Fintype.equivOfCardEq (by
    simp only [Fintype.card_coe, T2, Finset.card_union_of_disjoint hdisj_2a_60b]
    rw [show S2.card = 15 from hS_cards.2.1, show T2a.card = 3 from hT_cards.2.1, hT60b_card])
  have e3 : S3 ≃ T3 := Fintype.equivOfCardEq (by
    simp only [Fintype.card_coe, T3, Finset.card_union_of_disjoint hdisj_3a_60a]
    rw [show S3.card = 20 from hS_cards.2.2.1, show T3a.card = 16 from hT_cards.2.2.1, hT60a_card])
  have e5 : S5 ≃ T5 := Fintype.equivOfCardEq (by
    simp only [Fintype.card_coe]
    exact hS_cards.2.2.2.trans hT_cards.2.2.2.1.symm)
  have hT_disj : ∀ z : C, (z ∈ T1 → z ∉ T2 ∧ z ∉ T3 ∧ z ∉ T5) ∧
      (z ∈ T2 → z ∉ T3 ∧ z ∉ T5) ∧ (z ∈ T3 → z ∉ T5) := by
    intro z
    have h60a : z ∈ T60a → orderOf z = 60 := fun h ↦ by
      have hm : z ∈ T60 := hT60_union ▸ Finset.mem_union_left T60b h
      exact (Finset.mem_filter.mp hm).2
    have h60b : z ∈ T60b → orderOf z = 60 := fun h ↦ by
      have hm : z ∈ T60 := hT60_union ▸ Finset.mem_union_right T60a h
      exact (Finset.mem_filter.mp hm).2
    refine ⟨fun h1 ↦ ?_, fun h2 ↦ ?_, fun h3 h5 ↦ ?_⟩
    · have ho : orderOf z = 1 := (Finset.mem_filter.mp h1).2
      refine ⟨fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_⟩
      · rcases Finset.mem_union.mp h with ha | hb
        · have := (Finset.mem_filter.mp ha).2; omega
        · have := h60b hb; omega
      · rcases Finset.mem_union.mp h with ha | hb
        · have := (Finset.mem_filter.mp ha).2; omega
        · have := h60a hb; omega
      · have := (Finset.mem_filter.mp h).2; omega
    · refine ⟨fun h3 ↦ ?_, fun h5 ↦ ?_⟩
      · rcases Finset.mem_union.mp h2 with h2a | h60b' <;>
          rcases Finset.mem_union.mp h3 with h3a | h60a'
        · have := (Finset.mem_filter.mp h2a).2; have := (Finset.mem_filter.mp h3a).2; omega
        · have := (Finset.mem_filter.mp h2a).2; have := h60a h60a'; omega
        · have := h60b h60b'; have := (Finset.mem_filter.mp h3a).2; omega
        · exact (Finset.disjoint_left.mp hT60_disj h60a' h60b').elim
      · have := (Finset.mem_filter.mp h5).2
        rcases Finset.mem_union.mp h2 with h2a | h60b'
        · have := (Finset.mem_filter.mp h2a).2; omega
        · have := h60b h60b'; omega
    · have := (Finset.mem_filter.mp h5).2
      rcases Finset.mem_union.mp h3 with h3a | h60a'
      · have := (Finset.mem_filter.mp h3a).2; omega
      · have := h60a h60a'; omega
  have hT_cover : ∀ z : C, z ∈ T1 ∨ z ∈ T2 ∨ z ∈ T3 ∨ z ∈ T5 := by
    intro z
    have hdvd : orderOf z ∣ 60 := by
      have h := orderOf_dvd_natCard z
      rwa [Nat.card_eq_fintype_card, Fintype.card_multiplicative, ZMod.card] at h
    have hcases : orderOf z = 1 ∨ orderOf z = 2 ∨ orderOf z = 3 ∨ orderOf z = 4 ∨
        orderOf z = 5 ∨ orderOf z = 6 ∨ orderOf z = 10 ∨ orderOf z = 12 ∨
        orderOf z = 15 ∨ orderOf z = 20 ∨ orderOf z = 30 ∨ orderOf z = 60 := by
      have hle : orderOf z ≤ 60 := Nat.le_of_dvd (by decide) hdvd
      interval_cases h : orderOf z <;> simp_all [Nat.dvd_iff_mod_eq_zero]
    rcases hcases with h | h | h | h | h | h | h | h | h | h | h | h
    · exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
    · exact Or.inr (Or.inl (Finset.mem_union_left _
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl h⟩)))
    · exact Or.inr (Or.inr (Or.inl (Finset.mem_union_left _
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl h⟩))))
    · exact Or.inr (Or.inl (Finset.mem_union_left _
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr h⟩)))
    · exact Or.inr (Or.inr (Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl h⟩)))
    · exact Or.inr (Or.inr (Or.inl (Finset.mem_union_left _
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr (Or.inl h)⟩))))
    · exact Or.inr (Or.inr (Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr (Or.inl h)⟩)))
    · exact Or.inr (Or.inr (Or.inl (Finset.mem_union_left _
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr (Or.inr (Or.inl h))⟩))))
    · exact Or.inr (Or.inr (Or.inr (Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, Or.inr (Or.inr (Or.inl h))⟩)))
    · exact Or.inr (Or.inr (Or.inr (Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, Or.inr (Or.inr (Or.inr h))⟩)))
    · exact Or.inr (Or.inr (Or.inl (Finset.mem_union_left _
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr (Or.inr (Or.inr h))⟩))))
    · have hz60 : z ∈ T60 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩
      rw [← hT60_union] at hz60
      rcases Finset.mem_union.mp hz60 with h60a | h60b
      · exact Or.inr (Or.inr (Or.inl (Finset.mem_union_right _ h60a)))
      · exact Or.inr (Or.inl (Finset.mem_union_right _ h60b))
  let toFun : A → C := fun g ↦
    if h1 : orderOf g = 1 then (e1 ⟨g, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩⟩).1
    else if h2 : orderOf g = 2 then (e2 ⟨g, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2⟩⟩).1
    else if h3 : orderOf g = 3 then (e3 ⟨g, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h3⟩⟩).1
    else (e5 ⟨g, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      (orderOf_alternatingGroup_fin_five_mem g).resolve_left h1
        |>.resolve_left h2 |>.resolve_left h3⟩⟩).1
  let invFun : C → A := fun z ↦
    if h1 : z ∈ T1 then (e1.symm ⟨z, h1⟩).1
    else if h2 : z ∈ T2 then (e2.symm ⟨z, h2⟩).1
    else if h3 : z ∈ T3 then (e3.symm ⟨z, h3⟩).1
    else (e5.symm ⟨z, (hT_cover z).resolve_left h1
      |>.resolve_left h2 |>.resolve_left h3⟩).1
  have toFun_eq_1 : ∀ (g : A) (h1 : orderOf g = 1),
      toFun g = (e1 ⟨g, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩⟩).1 := fun g h1 ↦ by
    dsimp only [toFun]; exact dite_eq_left h1
  have toFun_eq_2 : ∀ (g : A) (h2 : orderOf g = 2),
      toFun g = (e2 ⟨g, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2⟩⟩).1 := fun g h2 ↦ by
    dsimp only [toFun]
    rw [dite_eq_right (by omega : ¬ orderOf g = 1), dite_eq_left h2]
  have toFun_eq_3 : ∀ (g : A) (h3 : orderOf g = 3),
      toFun g = (e3 ⟨g, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h3⟩⟩).1 := fun g h3 ↦ by
    dsimp only [toFun]
    rw [dite_eq_right (by omega : ¬ orderOf g = 1), dite_eq_right (by omega : ¬ orderOf g = 2),
      dite_eq_left h3]
  have toFun_eq_5 : ∀ (g : A) (h5 : orderOf g = 5),
      toFun g = (e5 ⟨g, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h5⟩⟩).1 := fun g h5 ↦ by
    dsimp only [toFun]
    rw [dite_eq_right (by omega : ¬ orderOf g = 1), dite_eq_right (by omega : ¬ orderOf g = 2),
      dite_eq_right (by omega : ¬ orderOf g = 3)]
  have invFun_eq_1 : ∀ (z : C) (h1 : z ∈ T1), invFun z = (e1.symm ⟨z, h1⟩).1 := fun z h1 ↦ by
    dsimp only [invFun]; exact dite_eq_left h1
  have invFun_eq_2 : ∀ (z : C) (h2 : z ∈ T2), invFun z = (e2.symm ⟨z, h2⟩).1 := fun z h2 ↦ by
    have hn1 : z ∉ T1 := fun h ↦ (hT_disj z).1 h |>.1 h2
    dsimp only [invFun]
    rw [dite_eq_right hn1, dite_eq_left h2]
  have invFun_eq_3 : ∀ (z : C) (h3 : z ∈ T3), invFun z = (e3.symm ⟨z, h3⟩).1 := fun z h3 ↦ by
    have hn1 : z ∉ T1 := fun h ↦ (hT_disj z).1 h |>.2.1 h3
    have hn2 : z ∉ T2 := fun h ↦ (hT_disj z).2.1 h |>.1 h3
    dsimp only [invFun]
    rw [dite_eq_right hn1, dite_eq_right hn2, dite_eq_left h3]
  have invFun_eq_5 : ∀ (z : C) (h5 : z ∈ T5), invFun z = (e5.symm ⟨z, h5⟩).1 := fun z h5 ↦ by
    have hn1 : z ∉ T1 := fun h ↦ (hT_disj z).1 h |>.2.2 h5
    have hn2 : z ∉ T2 := fun h ↦ (hT_disj z).2.1 h |>.2 h5
    have hn3 : z ∉ T3 := fun h ↦ (hT_disj z).2.2 h h5
    dsimp only [invFun]
    rw [dite_eq_right hn1, dite_eq_right hn2, dite_eq_right hn3]
  have hleft : Function.LeftInverse invFun toFun := fun g ↦ by
    rcases orderOf_alternatingGroup_fin_five_mem g with h1 | h2 | h3 | h5
    · rw [toFun_eq_1 g h1, invFun_eq_1 _ (e1 _).2]
      exact congrArg Subtype.val (e1.symm_apply_apply _)
    · rw [toFun_eq_2 g h2, invFun_eq_2 _ (e2 _).2]
      exact congrArg Subtype.val (e2.symm_apply_apply _)
    · rw [toFun_eq_3 g h3, invFun_eq_3 _ (e3 _).2]
      exact congrArg Subtype.val (e3.symm_apply_apply _)
    · rw [toFun_eq_5 g h5, invFun_eq_5 _ (e5 _).2]
      exact congrArg Subtype.val (e5.symm_apply_apply _)
  have hright : Function.RightInverse invFun toFun := fun z ↦ by
    rcases hT_cover z with h1 | h2 | h3 | h5
    · have hord : orderOf (e1.symm ⟨z, h1⟩).1 = 1 := (Finset.mem_filter.mp (e1.symm ⟨z, h1⟩).2).2
      rw [invFun_eq_1 z h1, toFun_eq_1 _ hord]
      exact congrArg Subtype.val (e1.apply_symm_apply ⟨z, h1⟩)
    · have hord : orderOf (e2.symm ⟨z, h2⟩).1 = 2 := (Finset.mem_filter.mp (e2.symm ⟨z, h2⟩).2).2
      rw [invFun_eq_2 z h2, toFun_eq_2 _ hord]
      exact congrArg Subtype.val (e2.apply_symm_apply ⟨z, h2⟩)
    · have hord : orderOf (e3.symm ⟨z, h3⟩).1 = 3 := (Finset.mem_filter.mp (e3.symm ⟨z, h3⟩).2).2
      rw [invFun_eq_3 z h3, toFun_eq_3 _ hord]
      exact congrArg Subtype.val (e3.apply_symm_apply ⟨z, h3⟩)
    · have hord : orderOf (e5.symm ⟨z, h5⟩).1 = 5 := (Finset.mem_filter.mp (e5.symm ⟨z, h5⟩).2).2
      rw [invFun_eq_5 z h5, toFun_eq_5 _ hord]
      exact congrArg Subtype.val (e5.apply_symm_apply ⟨z, h5⟩)
  refine ⟨⟨toFun, invFun, hleft, hright⟩, fun g ↦ ?_⟩
  change orderOf g ∣ orderOf (toFun g)
  rcases orderOf_alternatingGroup_fin_five_mem g with h1 | h2 | h3 | h5
  · rw [h1]; exact one_dvd _
  · have hmem : toFun g ∈ T2 := by rw [toFun_eq_2 g h2]; exact (e2 _).2
    rcases Finset.mem_union.mp hmem with h2a | h60b
    · rcases (Finset.mem_filter.mp h2a).2 with ho | ho
      · rw [h2, ho]
      · rw [h2, ho]; decide
    · have ho : orderOf (toFun g) = 60 := by
        have hm : toFun g ∈ T60 := hT60_union ▸ Finset.mem_union_right T60a h60b
        exact (Finset.mem_filter.mp hm).2
      rw [h2, ho]; decide
  · have hmem : toFun g ∈ T3 := by rw [toFun_eq_3 g h3]; exact (e3 _).2
    rcases Finset.mem_union.mp hmem with h3a | h60a
    · rcases (Finset.mem_filter.mp h3a).2 with ho | ho | ho | ho <;> rw [h3, ho] <;> decide
    · have ho : orderOf (toFun g) = 60 := by
        have hm : toFun g ∈ T60 := hT60_union ▸ Finset.mem_union_left T60b h60a
        exact (Finset.mem_filter.mp hm).2
      rw [h3, ho]; decide
  · have hmem : toFun g ∈ T5 := by rw [toFun_eq_5 g h5]; exact (e5 _).2
    rcases (Finset.mem_filter.mp hmem).2 with ho | ho | ho | ho <;> rw [h5, ho] <;> decide

/-- Hypothesis-sharpness counterexample for dropping `[Finite G]`: the uncountable infinite
group `Multiplicative (ℕ → ZMod 2)` admits no bijection to
`Multiplicative (ZMod (Nat.card (Multiplicative (ℕ → ZMod 2))))` (since the latter is countable).
-/
theorem not_nonempty_equiv_zmod_multiplicative_nat_fun_zmod_two :
    IsEmpty (Multiplicative (ℕ → ZMod 2) ≃
      Multiplicative (ZMod (Nat.card (Multiplicative (ℕ → ZMod 2))))) := by
  refine ⟨fun e ↦ ?_⟩
  have hinf : Infinite (Multiplicative (ℕ → ZMod 2)) := by
    refine Infinite.of_injective
      (fun n ↦ Multiplicative.ofAdd (fun m ↦ if m = n then (1 : ZMod 2) else 0))
      fun a b h ↦ ?_
    have h1 := congrArg (fun x : Multiplicative (ℕ → ZMod 2) ↦ Multiplicative.toAdd x a) h
    by_contra hab
    simp [hab] at h1
  have hcard : Nat.card (Multiplicative (ℕ → ZMod 2)) = 0 := Nat.card_eq_zero_of_infinite
  rw [hcard] at e
  have hcnt_zmod : Countable (Multiplicative (ZMod 0)) :=
    (Equiv.countable_iff Multiplicative.toAdd).mpr (inferInstanceAs (Countable ℤ))
  have hcnt : Countable (ℕ → ZMod 2) :=
    (Equiv.countable_iff (Multiplicative.ofAdd.trans e)).mpr hcnt_zmod
  have heq_bool : (ℕ → ZMod 2) ≃ (ℕ → Bool) :=
    Equiv.piCongrRight fun _ ↦
      { toFun := fun x ↦ x.val = 1
        invFun := fun b ↦ if b then 1 else 0
        left_inv := fun x ↦ by fin_cases x <;> rfl
        right_inv := fun b ↦ by cases b <;> rfl }
  have hcnt_bool : Countable (ℕ → Bool) := (Equiv.countable_iff heq_bool.symm).mpr hcnt
  let g : ℕ → Bool := fun n ↦ !(Exists.choose ((countable_iff_exists_surjective.mp hcnt_bool)) n n)
  obtain ⟨m, hm⟩ := Exists.choose_spec (countable_iff_exists_surjective.mp hcnt_bool) g
  have hcontra := congrFun hm m
  dsimp only [g] at hcontra
  cases hval : Exists.choose (countable_iff_exists_surjective.mp hcnt_bool) m m <;>
    simp [hval] at hcontra

/-- Hypothesis-sharpness counterexample for strengthening `orderOf x ∣ orderOf (f x)` to
`orderOf (f x) = orderOf x`: in $\mathrm{Sym}(3)$, there is no order-preserving bijection
onto $\mathrm{Multiplicative}(\mathbb{Z}/6\mathbb{Z})$ (since $\mathrm{Sym}(3)$ has $3$ elements
of order $2$, whereas $\mathbb{Z}/6\mathbb{Z}$ has only $1$). -/
theorem not_exists_equiv_orderOf_eq_perm_fin_three :
    ¬ ∃ f : Equiv.Perm (Fin 3) ≃
        Multiplicative (ZMod (Nat.card (Equiv.Perm (Fin 3)))),
      ∀ x : Equiv.Perm (Fin 3), orderOf (f x) = orderOf x := by
  have hcard6 : Nat.card (Equiv.Perm (Fin 3)) = 6 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]; decide
  rw [hcard6]
  rintro ⟨f, hf⟩
  let S : Finset (Equiv.Perm (Fin 3)) := Finset.univ.filter fun x ↦ x ≠ 1 ∧ x * x = 1
  let T : Finset (Multiplicative (ZMod 6)) := Finset.univ.filter fun y ↦ y ≠ 1 ∧ y * y = 1
  have hle : S.card ≤ T.card := by
    refine Finset.card_le_card_of_injOn f (fun x hx ↦ ?_) (fun a _ b _ h ↦ f.injective h)
    simp only [Finset.mem_coe, S, T, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    have hordx : orderOf x = 2 :=
      orderOf_eq_prime (by simpa [sq] using hx.2) hx.1
    have hordfx : orderOf (f x) = 2 := (hf x).trans hordx
    have hfx_sq : f x * f x = 1 := by rw [← sq, ← hordfx, pow_orderOf_eq_one]
    have hfx_ne : f x ≠ 1 := fun h1 ↦ by
      rw [h1, orderOf_one] at hordfx; exact absurd hordfx (by decide)
    exact ⟨hfx_ne, hfx_sq⟩
  have hS : S.card = 3 := by decide
  have hT : T.card = 1 := by decide
  omega

/-- Hypothesis-sharpness counterexample for strengthening `Equiv` to `MulEquiv`:
$\mathrm{Sym}(3)$ is non-abelian and therefore not group-isomorphic to
$\mathrm{Multiplicative}(\mathbb{Z}/6\mathbb{Z})$. -/
theorem not_nonempty_mulEquiv_perm_fin_three_zmod_six :
    IsEmpty (Equiv.Perm (Fin 3) ≃*
      Multiplicative (ZMod (Nat.card (Equiv.Perm (Fin 3))))) := by
  refine ⟨fun e ↦ ?_⟩
  have hcomm : ∀ a b : Equiv.Perm (Fin 3), a * b = b * a := fun a b ↦ e.injective (by
    rw [map_mul, map_mul, mul_comm])
  have hne : Equiv.swap (0 : Fin 3) 1 * Equiv.swap (1 : Fin 3) 2 ≠
      Equiv.swap (1 : Fin 3) 2 * Equiv.swap (0 : Fin 3) 1 := by decide
  exact hne (hcomm _ _)

end Witnesses

end PaperLib.Group
