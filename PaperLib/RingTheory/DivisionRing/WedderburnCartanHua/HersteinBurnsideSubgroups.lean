module

public import Mathlib.Algebra.Quaternion
public import Mathlib.Basic.Real.Basic
public import Mathlib.GroupTheory.PGroup
public import Mathlib.GroupTheory.SpecificGroups.Quaternion

import PaperLib.RingTheory.DivisionRing.WedderburnCartanHua.WedderburnGordonMotzkin
import Mathlib.Algebra.Group.Subgroup.Basic
import Mathlib.Algebra.Group.Subgroup.Finite
import Mathlib.Algebra.Group.Subgroup.Ker
import Mathlib.Algebra.Group.Subgroup.Map
import Mathlib.Algebra.Group.Subgroup.ZPowers.Basic
import Mathlib.Algebra.Group.Units.Basic
import Mathlib.Algebra.GroupWithZero.Units.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Image
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.ZMod.Units
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.GroupTheory.QuotientGroup.Finite
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.RingTheory.ZMod.UnitsCyclic
import Mathlib.Tactic.Group
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Burnside's `p`-Group Classification and Herstein's Subgroup Theorem

This module proves Burnside's classification of finite `p`-groups whose abelian subgroups are all
cyclic, and applies it via `finiteAbelianSubgroup_isCyclic` (from `WedderburnGordonMotzkin`) to
classify finite `p`-subgroups of division ring unit groups under standard Lean axioms:

1. **Burnside's Classification of `p`-Groups**:
   * `burnside_pGroup_cyclic_or_quaternion`: a finite `p`-group whose abelian subgroups are all
     cyclic is either cyclic or (when `p = 2`) isomorphic to `QuaternionGroup (2 ^ k)` (`1 ≤ k`).

2. **Herstein's Theorem for Finite `p`-Subgroups of Division Rings**:
   * `herstein_finiteMultiplicativeSubgroup_abelianOrQuat`: every finite `p`-subgroup of `Dˣ` is
     either cyclic or a generalized quaternion `2`-group.

3. **Concrete Non-Vacuity Witness**:
   * `quaternionGroupTwo_emb_quaternionRealUnits`: explicit injective embedding of
     `QuaternionGroup 2` (`Q₈`) into `(Quaternion ℝ)ˣ`.
-/

public section

namespace RingTheory.DiscDivisionMatrix

/-! ### Section 1: Pure Group-Theoretic Burnside Classification of `p`-Groups -/

private lemma subgroup_closure_comm {P : Type*} [Group P] {S : Set P}
    (hS : ∀ a ∈ S, ∀ b ∈ S, a * b = b * a) :
    ∀ x ∈ Subgroup.closure S, ∀ y ∈ Subgroup.closure S, x * y = y * x := by
  have h1 : ∀ a ∈ S, ∀ y ∈ Subgroup.closure S, Commute a y := fun a ha y hy => by
    induction hy using Subgroup.closure_induction with
    | mem b hb => exact hS a ha b hb
    | one => exact Commute.one_right a
    | mul _ _ _ _ hb hc => exact hb.mul_right hc
    | inv _ _ hb => exact hb.inv_right
  intro x hx y hy
  induction hx using Subgroup.closure_induction with
  | mem a ha => exact h1 a ha y hy
  | one => exact (Commute.one_left y).eq
  | mul _ _ _ _ ha hb => exact (Commute.mul_left ha hb).eq
  | inv _ _ ha => exact (Commute.inv_left ha).eq

private lemma card_eq_orderOf_of_zpowers {H : Type*} [Group H] {g : H}
    (hg : ∀ x : H, x ∈ Subgroup.zpowers g) : Nat.card H = orderOf g := by
  have htop : Subgroup.zpowers g = ⊤ := eq_top_iff.mpr fun x _ => hg x
  rw [← Nat.card_zpowers, htop, Subgroup.card_top]

private lemma conj_zpow {G : Type*} [Group G] (g a : G) (s : ℤ) :
    g * a ^ s * g⁻¹ = (g * a * g⁻¹) ^ s := by
  rw [← MulAut.conj_apply, map_zpow, MulAut.conj_apply]

private lemma pow_eq_pow_of_zmod {G : Type*} [Group G] {a : G} {n : ℕ}
    (hord : orderOf a = n) {k l : ℕ} (h : (k : ZMod n) = (l : ZMod n)) : a ^ k = a ^ l :=
  pow_eq_pow_iff_modEq.mpr (hord ▸ (ZMod.natCast_eq_natCast_iff k l n).mp h)

private lemma zpow_emod_eq {G : Type*} [Group G] {a : G} {n : ℕ} [NeZero n]
    (hord : orderOf a = n) (k : ℤ) : a ^ (k % n).toNat = a ^ k := by
  have hpos : (0 : ℤ) < n := Int.natCast_pos.mpr (NeZero.pos n)
  calc
    a ^ (k % n).toNat = a ^ (k % (n : ℤ)) := by
      rw [← zpow_natCast, Int.toNat_of_nonneg (Int.emod_nonneg k hpos.ne')]
    _ = a ^ (k % (n : ℤ) + (n : ℤ) * (k / n)) := by
      rw [zpow_add, zpow_mul, zpow_natCast, ← hord, pow_orderOf_eq_one, one_zpow, mul_one]
    _ = a ^ k := by rw [Int.emod_add_mul_ediv]

private lemma pGroup_prime_order_pow {p : ℕ} {P : Type*} [Group P] (hp : p.Prime)
    (hP : IsPGroup p P) {y : P} (hy : y ≠ 1) :
    ∃ k : ℕ, 0 < k ∧ orderOf y = p ^ k ∧ orderOf (y ^ p ^ (k - 1)) = p := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨k, hk⟩ := hP.exists_orderOf_eq_pow y
  have hk0 : 0 < k := Nat.pos_of_ne_zero fun h0 => hy (orderOf_eq_one_iff.mp (by simp [hk, h0]))
  refine ⟨k, hk0, hk, ?_⟩
  have hdvd : p ^ (k - 1) ∣ orderOf y := hk ▸ pow_dvd_pow p (Nat.sub_le k 1)
  rw [orderOf_pow_of_dvd (pow_ne_zero _ hp.ne_zero) hdvd, hk,
    Nat.pow_div (Nat.sub_le k 1) hp.pos, Nat.sub_sub_self hk0, pow_one]

private lemma mem_zpowers_of_pow_eq_one_in_cyclic {H : Type*} [Group H]
    (hHcyc : IsCyclic H) {p : ℕ} (hp : p.Prime) {z x : H}
    (hz : orderOf z = p) (hx : x ^ p = 1) : x ∈ Subgroup.zpowers z := by
  obtain ⟨g, hg⟩ := hHcyc.exists_generator
  have hcardH : Nat.card H = orderOf g := card_eq_orderOf_of_zpowers hg
  have hp_dvd : p ∣ orderOf g := hz ▸ hcardH ▸ orderOf_dvd_natCard z
  obtain ⟨m, hm⟩ := hg x
  obtain ⟨n, hn⟩ := hg z
  change g ^ m = x at hm
  change g ^ n = z at hn
  set q : ℕ := orderOf g / p
  have hqp : q * p = orderOf g := Nat.div_mul_cancel hp_dvd
  have hq_dvd : ∀ k : ℤ, (g ^ k) ^ p = 1 → (q : ℤ) ∣ k := fun k hk => by
    have h1 : (orderOf g : ℤ) ∣ k * p :=
      orderOf_dvd_iff_zpow_eq_one.mpr (by rw [zpow_mul, zpow_natCast, hk])
    rw [← hqp, Nat.cast_mul] at h1
    exact Int.dvd_of_mul_dvd_mul_right (Int.natCast_ne_zero.mpr hp.ne_zero) h1
  rcases hq_dvd m (hm ▸ hx) with ⟨a, rfl⟩
  rcases hq_dvd n (hn ▸ hz ▸ pow_orderOf_eq_one z) with ⟨b, rfl⟩
  have hb_not_dvd : ¬ (p : ℤ) ∣ b := by
    rintro ⟨c, rfl⟩
    have h1 : g ^ ((q : ℤ) * ((p : ℤ) * c)) = 1 := by
      rw [← mul_assoc, ← Nat.cast_mul, hqp, zpow_mul, zpow_natCast, pow_orderOf_eq_one, one_zpow]
    have hz1 : z = 1 := hn.symm.trans h1
    rw [hz1, orderOf_one] at hz
    exact hp.ne_one hz.symm
  obtain ⟨u, v, huv⟩ :=
    (Prime.coprime_iff_not_dvd (Nat.prime_iff_prime_int.mp hp)).mpr hb_not_dvd |>.symm
  refine ⟨u * a, ?_⟩
  change z ^ (u * a) = x
  rw [← hn, ← hm, ← zpow_mul]
  have hmul : (q : ℤ) * b * (u * a) = (q : ℤ) * a - (orderOf g : ℤ) * (v * a) := by
    have h1 : b * u = 1 - (p : ℤ) * v := by linarith
    calc
      (q : ℤ) * b * (u * a) = (q : ℤ) * (1 - (p : ℤ) * v) * a := by rw [← h1]; ring
      _ = (q : ℤ) * a - ((q : ℤ) * (p : ℤ)) * (v * a) := by ring
      _ = (q : ℤ) * a - (orderOf g : ℤ) * (v * a) := by rw [← Nat.cast_mul, hqp]
  have hgpow : g ^ ((orderOf g : ℤ) * (v * a)) = 1 := by
    rw [zpow_mul, zpow_natCast, pow_orderOf_eq_one, one_zpow]
  rw [hmul, zpow_sub, hgpow, inv_one, mul_one]

private lemma exists_central_unique_order_prime {p : ℕ} {P : Type*} [Group P] [Finite P]
    (hp : p.Prime) (hP : IsPGroup p P)
    (hAb : ∀ H : Subgroup P, (∀ x y : H, x * y = y * x) → IsCyclic H)
    (hnt : Nontrivial P) :
    ∃ z ∈ Subgroup.center P, orderOf z = p ∧ ∀ x : P, x ^ p = 1 → x ∈ Subgroup.zpowers z := by
  have : Fact p.Prime := ⟨hp⟩
  have hZnt : Nontrivial (Subgroup.center P) := hP.center_nontrivial
  obtain ⟨⟨y, hyZ⟩, hy1⟩ := exists_ne (1 : Subgroup.center P)
  obtain ⟨k, _, _, hz_ord⟩ := pGroup_prime_order_pow hp hP fun h => hy1 (Subtype.ext h)
  set z : P := y ^ (p ^ (k - 1))
  refine ⟨z, Subgroup.pow_mem _ hyZ _, hz_ord, fun x hx => ?_⟩
  have hxz : x * z = z * x := Subgroup.mem_center_iff.mp (Subgroup.pow_mem _ hyZ _) x
  let H : Subgroup P := Subgroup.closure {x, z}
  have hHcomm : ∀ u v : H, u * v = v * u := by
    have hS : ∀ a ∈ ({x, z} : Set P), ∀ b ∈ ({x, z} : Set P), a * b = b * a := by
      intro a ha b hb
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha hb
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> simp [hxz]
    exact fun u v => Subtype.ext (subgroup_closure_comm hS u.1 u.2 v.1 v.2)
  have hxH : x ∈ H := Subgroup.subset_closure (by simp)
  have hzH : z ∈ H := Subgroup.subset_closure (by simp)
  obtain ⟨m, hm⟩ := mem_zpowers_of_pow_eq_one_in_cyclic (hAb H hHcomm) hp
    (by rw [Subgroup.orderOf_mk z hzH, hz_ord])
    (Subtype.ext (by simpa using hx) : (⟨x, hxH⟩ : H) ^ p = 1)
  exact ⟨m, congrArg Subtype.val hm⟩

private lemma exists_max_normal_abelian {P : Type*} [Group P] [Finite P] :
    ∃ A : Subgroup P, A.Normal ∧ (∀ x y : A, x * y = y * x) ∧
      ∀ B : Subgroup P, B.Normal → (∀ x y : B, x * y = y * x) → A ≤ B → B = A := by
  classical
  let _ : Fintype P := Fintype.ofFinite P
  let _ : Fintype (Subgroup P) := Fintype.ofFinite (Subgroup P)
  let s : Finset (Subgroup P) :=
    Finset.univ.filter fun B => B.Normal ∧ ∀ x y : B, x * y = y * x
  have hbot : (⊥ : Subgroup P) ∈ s := by
    simp only [s, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨inferInstance, fun x y => Subtype.ext
      (by simp [Subgroup.mem_bot.mp x.2, Subgroup.mem_bot.mp y.2])⟩
  obtain ⟨A, hAs, hAmax⟩ := Finset.exists_max_image s (fun B => Nat.card B) ⟨⊥, hbot⟩
  simp only [s, Finset.mem_filter, Finset.mem_univ, true_and] at hAs
  refine ⟨A, hAs.1, hAs.2, fun B hBn hBcomm hAB => (Subgroup.eq_of_le_of_card_ge hAB
    (hAmax B (by
      simp only [s, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨hBn, hBcomm⟩))).symm⟩

private lemma centralizer_eq_self_of_max_normal_abelian {p : ℕ} {P : Type*} [Group P] [Finite P]
    (hp : p.Prime) (hP : IsPGroup p P) {A : Subgroup P} [hAn : A.Normal]
    (hAcomm : ∀ x y : A, x * y = y * x)
    (hAmax : ∀ B : Subgroup P, B.Normal → (∀ x y : B, x * y = y * x) → A ≤ B → B = A) :
    Subgroup.centralizer (A : Set P) = A := by
  have : Fact p.Prime := ⟨hp⟩
  set C : Subgroup P := Subgroup.centralizer (A : Set P)
  have hAC : A ≤ C := fun a ha b hb => congrArg Subtype.val (hAcomm ⟨b, hb⟩ ⟨a, ha⟩)
  by_contra hne
  have hlt : A < C := lt_of_le_of_ne hAC (Ne.symm hne)
  have hCnorm : C.Normal := ⟨fun c hc g a ha => by
    have h1 := hc (g⁻¹ * a * g) (hAn.conj_mem' a ha g)
    calc
      a * (g * c * g⁻¹) = g * (g⁻¹ * a * g * c) * g⁻¹ := by group
      _ = g * (c * (g⁻¹ * a * g)) * g⁻¹ := by rw [h1]
      _ = g * c * g⁻¹ * a := by group⟩
  let Q : Subgroup (P ⧸ A) := C.map (QuotientGroup.mk' A)
  have hQnorm : Q.Normal := ⟨fun q hq y => by
    obtain ⟨c, hcC, rfl⟩ := hq
    obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective A y
    exact ⟨g * c * g⁻¹, hCnorm.conj_mem c hcC g, by simp⟩⟩
  have hQnt : Nontrivial Q := by
    obtain ⟨c, hcC, hcA⟩ := IsConcreteLE.exists_of_lt hlt
    exact ⟨⟨1, ⟨QuotientGroup.mk c, ⟨c, hcC, rfl⟩⟩, fun h =>
      hcA ((QuotientGroup.eq_one_iff c).mp (congrArg Subtype.val h).symm)⟩⟩
  have hPQ : IsPGroup p (P ⧸ A) := hP.to_quotient A
  have hdvdQ : p ∣ Nat.card Q := by
    obtain ⟨n, hn0, hn⟩ := (hPQ.to_subgroup Q).nontrivial_iff_card.mp hQnt
    exact hn.symm ▸ dvd_pow_self p (Nat.ne_of_gt hn0)
  let _ : MulAction (ConjAct (P ⧸ A)) Q :=
    { smul := fun g q => ⟨ConjAct.ofConjAct g * q.1 * (ConjAct.ofConjAct g)⁻¹,
        hQnorm.conj_mem q.1 q.2 (ConjAct.ofConjAct g)⟩
      one_smul := fun q => Subtype.ext (by simp)
      mul_smul := fun g₁ g₂ q => Subtype.ext (by
        change ConjAct.ofConjAct (g₁ * g₂) * q.1 * (ConjAct.ofConjAct (g₁ * g₂))⁻¹ =
          ConjAct.ofConjAct g₁ * (ConjAct.ofConjAct g₂ * q.1 * (ConjAct.ofConjAct g₂)⁻¹) *
            (ConjAct.ofConjAct g₁)⁻¹
        simp [map_mul, mul_assoc]) }
  have h1fix : (1 : Q) ∈ MulAction.fixedPoints (ConjAct (P ⧸ A)) Q := fun g =>
    Subtype.ext (by change ConjAct.ofConjAct g * 1 * (ConjAct.ofConjAct g)⁻¹ = 1; simp)
  obtain ⟨q, hqfix, hqne⟩ :=
    (hPQ.of_equiv ConjAct.toConjAct).exists_fixed_point_of_prime_dvd_card_of_fixed_point Q hdvdQ
      h1fix
  rcases q.2 with ⟨x, hxC, hxq⟩
  have hxA : x ∉ A := fun hxA => hqne (Subtype.ext (by
    rw [← hxq]
    change (1 : P ⧸ A) = QuotientGroup.mk x
    exact ((QuotientGroup.eq_one_iff x).mpr hxA).symm))
  have hx_cent : ∀ g : P, g * x * g⁻¹ * x⁻¹ ∈ A := fun g => by
    have hfix := congrArg Subtype.val (hqfix (ConjAct.toConjAct (QuotientGroup.mk g)))
    change QuotientGroup.mk g * q.1 * (QuotientGroup.mk g)⁻¹ = q.1 at hfix
    rw [← hxq] at hfix
    simp only [QuotientGroup.mk'_apply] at hfix
    exact (QuotientGroup.eq_one_iff _).mp (by
      calc
        QuotientGroup.mk (s := A) (g * x * g⁻¹ * x⁻¹)
            = QuotientGroup.mk g * QuotientGroup.mk x * (QuotientGroup.mk g)⁻¹ *
                (QuotientGroup.mk x)⁻¹ := by simp
        _ = QuotientGroup.mk x * (QuotientGroup.mk x)⁻¹ := by rw [hfix]
        _ = 1 := mul_inv_cancel _)
  let B : Subgroup P := Subgroup.closure (insert x (A : Set P))
  have hAB : A ≤ B := fun a ha => Subgroup.subset_closure (Or.inr ha)
  have hxB : x ∈ B := Subgroup.subset_closure (Or.inl rfl)
  have hBcomm : ∀ u v : B, u * v = v * u := by
    have hS : ∀ a ∈ insert x (A : Set P), ∀ b ∈ insert x (A : Set P), a * b = b * a := by
      intro a ha b hb
      rcases ha with rfl | ha <;> rcases hb with rfl | hb
      · rfl
      · exact (hxC b hb).symm
      · exact hxC a ha
      · exact congrArg Subtype.val (hAcomm ⟨a, ha⟩ ⟨b, hb⟩)
    exact fun u v => Subtype.ext (subgroup_closure_comm hS u.1 u.2 v.1 v.2)
  have hBnorm : B.Normal := ⟨fun b hb g => by
    induction hb using Subgroup.closure_induction with
    | mem y hy =>
      rcases hy with hyx | hy
      · rw [hyx, show g * x * g⁻¹ = (g * x * g⁻¹ * x⁻¹) * x by group]
        exact B.mul_mem (hAB (hx_cent g)) hxB
      · exact hAB (hAn.conj_mem y hy g)
    | one => simp
    | mul y z _ _ hy hz =>
      rw [show g * (y * z) * g⁻¹ = (g * y * g⁻¹) * (g * z * g⁻¹) by group]
      exact B.mul_mem hy hz
    | inv y _ hy =>
      rw [show g * y⁻¹ * g⁻¹ = (g * y * g⁻¹)⁻¹ by group]
      exact B.inv_mem hy⟩
  exact hxA ((hAmax B hBnorm hBcomm hAB) ▸ hxB)

private lemma exists_conjToZModUnits {P : Type*} [Group P] {A : Subgroup P} [hAn : A.Normal]
    {a : P} {n : ℕ} [NeZero n] (haA : a ∈ A)
    (hgen : ∀ x ∈ A, x ∈ Subgroup.zpowers a) (hord : orderOf a = n) :
    ∃ φ : P →* (ZMod n)ˣ,
      (∀ g : P, g * a * g⁻¹ = a ^ (φ g : ZMod n).val) ∧
      φ.ker = Subgroup.centralizer (A : Set P) := by
  have hex : ∀ g : P, ∃ u : (ZMod n)ˣ, g * a * g⁻¹ = a ^ (u : ZMod n).val := fun g => by
    obtain ⟨k, hk⟩ := hgen (g * a * g⁻¹) (hAn.conj_mem a haA g)
    have hk_mod : a ^ (k % n).toNat = g * a * g⁻¹ := (zpow_emod_eq hord k).trans hk
    set r : ℕ := (k % n).toNat
    have hr_lt : r < n := Int.ofNat_lt.mp (by
      have hpos : (0 : ℤ) < n := Int.natCast_pos.mpr (NeZero.pos n)
      rw [Int.toNat_of_nonneg (Int.emod_nonneg k hpos.ne')]
      exact Int.emod_lt_of_pos k hpos)
    have hord_conj : orderOf (g * a * g⁻¹) = n := hord ▸ (MulAut.conj g).orderOf_eq a
    have hfin : IsOfFinOrder a := orderOf_pos_iff.mp (hord.symm ▸ NeZero.pos n)
    have hcop : n.Coprime r := by
      rw [← hk_mod, hfin.orderOf_pow (n := r), hord] at hord_conj
      have hmul := Nat.div_mul_cancel (Nat.gcd_dvd_left n r)
      rw [hord_conj] at hmul
      exact Nat.mul_left_cancel (NeZero.pos n) (by simpa using hmul)
    let u : (ZMod n)ˣ := ZMod.unitOfCoprime r hcop.symm
    have hu_val : (u : ZMod n).val = r := by
      change (r : ZMod n).val = r
      rw [ZMod.val_natCast, Nat.mod_eq_of_lt hr_lt]
    exact ⟨u, by rw [hu_val, hk_mod]⟩
  choose f hf using hex
  have huniq : ∀ g : P, ∀ u : (ZMod n)ˣ, g * a * g⁻¹ = a ^ (u : ZMod n).val → f g = u :=
    fun g u hu => Units.ext (by
      have hmod := pow_eq_pow_iff_modEq.mp ((hf g).symm.trans hu)
      rw [hord] at hmod
      rw [← ZMod.natCast_zmod_val (f g : ZMod n), ← ZMod.natCast_zmod_val (u : ZMod n)]
      exact (ZMod.natCast_eq_natCast_iff _ _ n).mpr hmod)
  have hone : a = a ^ ((1 : (ZMod n)ˣ) : ZMod n).val := by
    rcases eq_or_ne n 1 with rfl | hn1
    · simp [orderOf_eq_one_iff.mp hord]
    · have : Fact (1 < n) := ⟨Nat.lt_of_le_of_ne (NeZero.pos n) hn1.symm⟩
      simp [ZMod.val_one]
  let φ : P →* (ZMod n)ˣ :=
    { toFun := f
      map_one' := huniq 1 1 (by simpa using hone)
      map_mul' := fun g h => huniq (g * h) (f g * f h) <| by
        have hmul_pow : (g * h) * a * (g * h)⁻¹ =
            a ^ ((f g : ZMod n).val * (f h : ZMod n).val) := by
          calc
            (g * h) * a * (g * h)⁻¹ = g * (h * a * h⁻¹) * g⁻¹ := by group
            _ = g * a ^ (f h : ZMod n).val * g⁻¹ := by rw [hf h]
            _ = (g * a * g⁻¹) ^ (f h : ZMod n).val := by rw [conj_pow]
            _ = (a ^ (f g : ZMod n).val) ^ (f h : ZMod n).val := by rw [hf g]
            _ = a ^ ((f g : ZMod n).val * (f h : ZMod n).val) := by rw [← pow_mul]
        rw [hmul_pow]
        exact pow_eq_pow_of_zmod hord (by simp [Nat.cast_mul]) }
  refine ⟨φ, hf, ?_⟩
  ext g
  simp only [MonoidHom.mem_ker, Subgroup.mem_centralizer_iff]
  constructor
  · intro hg x hxA
    have hga : g * a * g⁻¹ = a := by
      have hs := hf g
      change g * a * g⁻¹ = a ^ (φ g : ZMod n).val at hs
      rw [hg] at hs
      exact hs.trans hone.symm
    have hcomm : g * a = a * g := by calc
      g * a = (g * a * g⁻¹) * g := by group
      _ = a * g := by rw [hga]
    obtain ⟨k, rfl⟩ := hgen x hxA
    exact (Commute.zpow_left hcomm.symm k).eq
  · intro hg
    exact huniq g 1 (by rw [← hg a haA, mul_assoc, mul_inv_cancel, mul_one]; exact hone)

private lemma mul_pow_of_commutator_central {G : Type*} [Group G] {g b d : G}
    (hbg : b * g = g * b * d) (hgd : g * d = d * g) (hbd : b * d = d * b) (n : ℕ) :
    (g * b) ^ n = g ^ n * b ^ n * d ^ (n * (n - 1) / 2) := by
  have hbn_g : ∀ k : ℕ, b ^ k * g = g * b ^ k * d ^ k := fun k => by
    induction k with
    | zero => simp
    | succ k ih =>
      calc
        b ^ (k + 1) * g = b ^ k * (b * g) := by rw [pow_succ, mul_assoc]
        _ = (b ^ k * g) * b * d := by rw [hbg]; group
        _ = g * b ^ k * (d ^ k * b) * d := by rw [ih]; group
        _ = g * b ^ (k + 1) * d ^ (k + 1) := by
          rw [(Commute.pow_left hbd.symm k).eq, pow_succ, pow_succ]; group
  induction n with
  | zero => simp
  | succ n ih =>
    have htri : n * (n - 1) / 2 + n = (n + 1) * n / 2 := by
      have heven : 2 ∣ n * (n - 1) := by
        rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
        · exact ⟨k * (2 * k - 1), by ring⟩
        · exact ⟨(2 * k + 1) * k, by simp; ring⟩
      have h1 : 2 * (n * (n - 1) / 2 + n) = (n + 1) * n := by
        rw [mul_add, Nat.mul_div_cancel' heven]
        cases n with | zero => simp | succ m => simp; ring
      omega
    calc
      (g * b) ^ (n + 1) = g ^ n * b ^ n * (d ^ (n * (n - 1) / 2) * g) * b := by
        rw [pow_succ, ih]; group
      _ = g ^ n * (b ^ n * g) * (d ^ (n * (n - 1) / 2) * b) := by
        rw [(Commute.pow_left hgd.symm _).eq]; group
      _ = g ^ (n + 1) * b ^ n * (d ^ n * b) * d ^ (n * (n - 1) / 2) := by
        rw [hbn_g n, (Commute.pow_left hbd.symm _).eq, pow_succ]; group
      _ = g ^ (n + 1) * b ^ (n + 1) * d ^ ((n + 1) * n / 2) := by
        rw [(Commute.pow_left hbd.symm _).eq, ← htri, pow_succ, pow_add,
          add_comm (n * (n - 1) / 2) n]; group

private lemma zmod_two_pow_sq_eq_one {m : ℕ} (hm : 3 ≤ m) (u : ZMod (2 ^ m)) (hu : u ^ 2 = 1) :
    u = 1 ∨ u = -1 ∨ u = 1 + (2 ^ (m - 1) : ℕ) ∨ u = -1 + (2 ^ (m - 1) : ℕ) := by
  have : NeZero (2 ^ m) := ⟨pow_ne_zero m two_ne_zero⟩
  have hn0 : u.val ≠ 0 := fun h0 => by
    have : Nontrivial (ZMod (2 ^ m)) := ZMod.nontrivial_iff.mpr
      (by have : 2 ^ 3 ≤ 2 ^ m := Nat.pow_le_pow_right (by omega) hm; omega)
    have h1 := hu
    rw [← ZMod.natCast_zmod_val u, h0, Nat.cast_zero, zero_pow two_ne_zero] at h1
    exact zero_ne_one h1
  have h1 : 1 ≤ u.val ^ 2 := Nat.one_le_pow 2 u.val (Nat.pos_of_ne_zero hn0)
  have hdvd : 2 ^ m ∣ u.val ^ 2 - 1 := by
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub h1, Nat.cast_pow, ZMod.natCast_zmod_val,
      Nat.cast_one, hu, sub_self]
  have hodd : Odd u.val := Nat.odd_iff.mpr (by
    by_contra hev
    have h2 : 2 ∣ u.val := Nat.dvd_of_mod_eq_zero (by omega)
    have h2m : 2 ∣ u.val ^ 2 - 1 := (dvd_pow_self 2 (by omega : m ≠ 0)).trans hdvd
    have h2sq : 2 ∣ u.val ^ 2 := dvd_pow h2 two_ne_zero
    have h2_1 := (Nat.dvd_sub_iff_right h1 h2sq).mp h2m
    omega)
  rcases hodd with ⟨q, hq⟩
  have hm_split : 2 ^ m = 4 * 2 ^ (m - 2) := by
    rw [show m = 2 + (m - 2) by omega, pow_add]; norm_num
  have hfac : u.val ^ 2 - 1 = 4 * (q * (q + 1)) := by
    have : u.val ^ 2 = 4 * (q * (q + 1)) + 1 := by rw [hq]; ring
    omega
  have hdvd_q : 2 ^ (m - 2) ∣ q * (q + 1) :=
    Nat.dvd_of_mul_dvd_mul_left (by norm_num : 0 < 4) (by rwa [← hfac, ← hm_split])
  have hsplit : 2 ^ (m - 2) ∣ q ∨ 2 ^ (m - 2) ∣ q + 1 := by
    rcases Nat.even_or_odd q with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · exact Or.inl ((Nat.Coprime.pow_left _ (Nat.prime_two.coprime_iff_not_dvd.mpr
        (by omega))).dvd_of_dvd_mul_right hdvd_q)
    · exact Or.inr ((Nat.Coprime.pow_left _ (Nat.prime_two.coprime_iff_not_dvd.mpr
        (by omega))).dvd_of_dvd_mul_left hdvd_q)
  have hm1 : 2 * 2 ^ (m - 2) = 2 ^ (m - 1) := by
    conv_rhs => rw [show m - 1 = (m - 2) + 1 by omega, pow_succ']
  have hm0 : 2 * 2 ^ (m - 1) = 2 ^ m := by
    conv_rhs => rw [show m = (m - 1) + 1 by omega, pow_succ']
  have hcast0 : (2 : ZMod (2 ^ m)) ^ m = 0 := by
    norm_cast
    exact ZMod.natCast_self (2 ^ m)
  rcases hsplit with ⟨k, hk⟩ | ⟨k, hk⟩
  · have hu_eq : u = 1 + ((k % 2 : ℕ) : ZMod (2 ^ m)) * (2 ^ (m - 1) : ℕ) := by
      have hnat : u.val = 2 ^ m * (k / 2) + (k % 2) * 2 ^ (m - 1) + 1 := by
        have hkdiv : k = 2 * (k / 2) + k % 2 := (Nat.div_add_mod k 2).symm
        calc
          u.val = 2 * (2 ^ (m - 2) * k) + 1 := by rw [hq, hk]
          _ = (2 * 2 ^ (m - 2)) * (2 * (k / 2) + k % 2) + 1 := by rw [← hkdiv]; ring
          _ = (2 * 2 ^ (m - 1)) * (k / 2) + (k % 2) * 2 ^ (m - 1) + 1 := by rw [hm1]; ring
          _ = 2 ^ m * (k / 2) + (k % 2) * 2 ^ (m - 1) + 1 := by rw [hm0]
      rw [← ZMod.natCast_zmod_val u, hnat]
      push_cast
      rw [hcast0, zero_mul, zero_add, add_comm]
    rcases Nat.mod_two_eq_zero_or_one k with hk0 | hk1
    · left; simpa [hk0] using hu_eq
    · right; right; left; simpa [hk1] using hu_eq
  · have hsum : u + 1 = ((k % 2 : ℕ) : ZMod (2 ^ m)) * (2 ^ (m - 1) : ℕ) := by
      have hnat : u.val + 1 = 2 ^ m * (k / 2) + (k % 2) * 2 ^ (m - 1) := by
        have hkdiv : k = 2 * (k / 2) + k % 2 := (Nat.div_add_mod k 2).symm
        calc
          u.val + 1 = 2 * (2 ^ (m - 2) * k) := by rw [hq, ← hk]; ring
          _ = (2 * 2 ^ (m - 2)) * (2 * (k / 2) + k % 2) := by rw [← hkdiv]; ring
          _ = (2 * 2 ^ (m - 1)) * (k / 2) + (k % 2) * 2 ^ (m - 1) := by rw [hm1]; ring
          _ = 2 ^ m * (k / 2) + (k % 2) * 2 ^ (m - 1) := by rw [hm0]
      rw [← ZMod.natCast_zmod_val u, ← Nat.cast_one, ← Nat.cast_add, hnat]
      push_cast
      rw [hcast0, zero_mul, zero_add]
    rcases Nat.mod_two_eq_zero_or_one k with hk0 | hk1
    · right; left; exact eq_neg_of_add_eq_zero_left (by simpa [hk0] using hsum)
    · right; right; right
      have h1 : u + 1 = (2 ^ (m - 1) : ℕ) := by simpa [hk1] using hsum
      calc
        u = (u + 1) - 1 := by ring
        _ = (2 ^ (m - 1) : ℕ) - 1 := by rw [h1]
        _ = -1 + (2 ^ (m - 1) : ℕ) := by ring

private lemma zmod_two_pow_sq_ne_neg_one {m : ℕ} (hm : 2 ≤ m) (u : ZMod (2 ^ m)) :
    u ^ 2 ≠ -1 := by
  intro h
  have hdvd : 4 ∣ 2 ^ m := (show (4 : ℕ) = 2 ^ 2 by norm_num) ▸ pow_dvd_pow 2 hm
  let π : ZMod (2 ^ m) →+* ZMod 4 := ZMod.castHom hdvd (ZMod 4)
  have h4 : (π u) ^ 2 = -1 := by simpa [map_pow, map_neg, map_one] using congrArg π h
  exact (by decide : ∀ v : ZMod 4, v ^ 2 ≠ -1) (π u) h4

private lemma burnside_setup {p : ℕ} {P : Type*} [Group P] [Finite P]
    (hp : p.Prime) (hP : IsPGroup p P)
    (hAb : ∀ H : Subgroup P, (∀ x y : H, x * y = y * x) → IsCyclic H)
    (hnotCyc : ¬ IsCyclic P) :
    ∃ (z a : P) (A : Subgroup P) (m : ℕ),
      A.Normal ∧ (∀ x y : A, x * y = y * x) ∧
      Subgroup.centralizer (A : Set P) = A ∧
      z ∈ A ∧ orderOf z = p ∧ (∀ x : P, x ^ p = 1 → x ∈ Subgroup.zpowers z) ∧
      a ∈ A ∧ (∀ x ∈ A, x ∈ Subgroup.zpowers a) ∧
      orderOf a = p ^ m ∧ Nat.card A = p ^ m ∧ A ≠ ⊤ ∧ 2 ≤ m ∧
      ∃ (_ : NeZero (p ^ m)) (φ : P →* (ZMod (p ^ m))ˣ),
        (∀ g : P, g * a * g⁻¹ = a ^ (φ g : ZMod (p ^ m)).val) ∧
        φ.ker = A ∧ IsPGroup p φ.range ∧ Nontrivial φ.range ∧
        Nat.card P = Nat.card A * Nat.card φ.range := by
  have : Fact p.Prime := ⟨hp⟩
  have hnt : Nontrivial P := by
    by_contra hsub
    rw [not_nontrivial_iff_subsingleton] at hsub
    exact hnotCyc inferInstance
  obtain ⟨z, hzZ, hz_ord, hz_uniq⟩ := exists_central_unique_order_prime hp hP hAb hnt
  obtain ⟨A, hAnorm, hAcomm, hAmax⟩ := exists_max_normal_abelian (P := P)
  have : A.Normal := hAnorm
  have hcent : Subgroup.centralizer (A : Set P) = A :=
    centralizer_eq_self_of_max_normal_abelian hp hP hAcomm hAmax
  have hzA : z ∈ A := hcent ▸ fun x _ => Subgroup.mem_center_iff.mp hzZ x
  obtain ⟨⟨a, haA⟩, haGen⟩ := (hAb A hAcomm).exists_generator
  have hgenA : ∀ x ∈ A, x ∈ Subgroup.zpowers a := fun x hx => by
    obtain ⟨k, hk⟩ := haGen ⟨x, hx⟩
    exact ⟨k, congrArg Subtype.val hk⟩
  have hord_eq_card : orderOf a = Nat.card A := by
    rw [← Subgroup.orderOf_mk a haA]
    exact (card_eq_orderOf_of_zpowers haGen).symm
  obtain ⟨m, hm⟩ := (hP.to_subgroup A).exists_card_eq
  have hord : orderOf a = p ^ m := hord_eq_card.trans hm
  have hne : NeZero (p ^ m) := ⟨pow_ne_zero m hp.ne_zero⟩
  obtain ⟨φ, hφ_spec, hφ_ker⟩ := exists_conjToZModUnits haA hgenA hord
  have hker : φ.ker = A := hφ_ker.trans hcent
  have hAne : A ≠ ⊤ := fun htop => by
    have : IsCyclic A := hAb A hAcomm
    exact hnotCyc
      (isCyclic_of_surjective A.subtype fun x => ⟨⟨x, htop.symm ▸ Subgroup.mem_top x⟩, rfl⟩)
  have : Nontrivial (P ⧸ A) := (QuotientGroup.nontrivial_iff).mpr hAne
  have hφ_range_p : IsPGroup p φ.range :=
    hP.of_surjective φ.rangeRestrict φ.rangeRestrict_surjective
  have hφ_iso : (P ⧸ A) ≃* φ.range :=
    (QuotientGroup.quotientMulEquivOfEq hker.symm).trans (QuotientGroup.quotientKerEquivRange φ)
  have hrange_nt : Nontrivial φ.range := hφ_iso.symm.toEquiv.nontrivial
  have hcard_mul : Nat.card P = Nat.card A * Nat.card φ.range := by
    have h1 := Subgroup.card_mul_index A
    rw [Subgroup.index_eq_card, Nat.card_congr hφ_iso.toEquiv] at h1
    exact h1.symm
  have hm_ge2 : 2 ≤ m := by
    by_contra hm_lt
    have hm_le : m ≤ 1 := by omega
    interval_cases m
    · rw [pow_zero] at hord
      have hsub : Subsingleton (ZMod (p ^ 0))ˣ := by rw [pow_zero]; infer_instance
      exact not_subsingleton_iff_nontrivial.mpr hrange_nt
        ⟨fun ⟨x, _⟩ ⟨y, _⟩ => Subtype.ext (Subsingleton.elim x y)⟩
    · rw [pow_one] at hord
      have hcard_units : Nat.card (ZMod (p ^ 1))ˣ = p - 1 := by
        rw [Nat.card_eq_fintype_card]
        simpa [pow_one] using ZMod.card_units p
      have hdvd1 : Nat.card φ.range ∣ p - 1 :=
        hcard_units ▸ Subgroup.card_subgroup_dvd_card φ.range
      obtain ⟨r, hr0, hr⟩ := hφ_range_p.nontrivial_iff_card.mp hrange_nt
      have hp_dvd : p ∣ p - 1 := (dvd_pow_self p (Nat.ne_of_gt hr0)).trans (hr ▸ hdvd1)
      exact Nat.not_dvd_of_pos_of_lt (Nat.sub_pos_of_lt hp.one_lt) (Nat.sub_lt hp.pos Nat.one_pos)
        hp_dvd
  exact ⟨z, a, A, m, hAnorm, hAcomm, hcent, hzA, hz_ord, hz_uniq, haA, hgenA, hord, hm, hAne,
    hm_ge2, hne, φ, hφ_spec, hker, hφ_range_p, hrange_nt, hcard_mul⟩

private lemma burnside_odd_prime_cyclic {p : ℕ} {P : Type*} [Group P] [Finite P]
    (hp : p.Prime) (hp2 : p ≠ 2) (hP : IsPGroup p P)
    (hAb : ∀ H : Subgroup P, (∀ x y : H, x * y = y * x) → IsCyclic H) :
    IsCyclic P := by
  have : Fact p.Prime := ⟨hp⟩
  have : NeZero p := ⟨hp.ne_zero⟩
  by_contra hnotCyc
  obtain ⟨z, a, A, m, _, _, _, hzA, _, hz_uniq, haA, hgenA, hord, _, _, hm_ge2, _,
    φ, hφ_spec, hker, hφ_range_p, hrange_nt, _⟩ := burnside_setup hp hP hAb hnotCyc
  obtain ⟨⟨u, g, hg⟩, hu_ne⟩ := exists_ne (1 : φ.range)
  obtain ⟨e, he_pos, he, hu_ord⟩ := pGroup_prime_order_pow hp hφ_range_p hu_ne
  set g₀ : P := g ^ (p ^ (e - 1))
  set u₀ : (ZMod (p ^ m))ˣ := φ g₀
  have hu₀_mem : u₀ ∈ φ.range := ⟨g₀, rfl⟩
  have hu₀_ord : orderOf u₀ = p := by
    have h1 : (⟨u, g, hg⟩ : φ.range) ^ (p ^ (e - 1)) = ⟨u₀, hu₀_mem⟩ :=
      Subtype.ext (by simp [u₀, g₀, hg])
    rwa [h1, Subgroup.orderOf_mk (H := φ.range) u₀ hu₀_mem] at hu_ord
  have hg₀_notA : g₀ ∉ A := fun hmem => by
    have : u₀ = 1 := MonoidHom.mem_ker.mp (hker ▸ hmem)
    rw [this, orderOf_one] at hu₀_ord
    exact hp.ne_one hu₀_ord.symm
  have hg₀_powA : g₀ ^ p ∈ A := by
    have hup : u₀ ^ orderOf u₀ = 1 := pow_orderOf_eq_one u₀
    rw [hu₀_ord] at hup
    rw [← hker, MonoidHom.mem_ker, map_pow]
    exact hup
  have hcyc_units : IsCyclic (ZMod (p ^ m))ˣ := ZMod.isCyclic_units_of_prime_pow p hp hp2 m
  have hr_cop : Nat.Coprime (1 + p ^ (m - 1)) (p ^ m) :=
    Nat.Coprime.pow_right _ ((hp.coprime_iff_not_dvd.mpr fun hdiv =>
      hp.not_dvd_one
        ((Nat.dvd_add_left (dvd_pow_self p (Nat.sub_ne_zero_of_lt hm_ge2))).mp hdiv)).symm)
  let r : (ZMod (p ^ m))ˣ := ZMod.unitOfCoprime (1 + p ^ (m - 1)) hr_cop
  have hr_val : (r : ZMod (p ^ m)) = 1 + (p ^ (m - 1) : ℕ) := by
    change ((1 + p ^ (m - 1) : ℕ) : ZMod (p ^ m)) = _; simp
  have hr_ord : orderOf r = p := by
    rw [← orderOf_units, hr_val]
    have hp3 : 3 ≤ p := by have := hp.two_le; omega
    have hm1_pos : 1 ≤ m - 1 := Nat.sub_pos_of_lt hm_ge2
    have hpm : (m - 1) + 2 ≤ p * (m - 1) := by nlinarith
    have h1 := ZMod.orderOf_one_add_mul_prime_pow hp (m - 1) hpm 1
      (fun h => hp.ne_one (by simpa using Int.eq_one_of_dvd_one (Int.natCast_nonneg p) h)) 1
    rw [show 1 + (m - 1) = m by omega] at h1
    simpa [Int.cast_one, mul_one, Nat.cast_pow, pow_one] using h1
  obtain ⟨k_int, hk_int⟩ :=
    mem_zpowers_of_pow_eq_one_in_cyclic hcyc_units hp hr_ord (hu₀_ord ▸ pow_orderOf_eq_one u₀)
  set j : ℕ := (k_int % p).toNat
  have hj_eq : u₀ = r ^ j := ((zpow_emod_eq hr_ord k_int).trans hk_int).symm
  have hpj : ¬ p ∣ j := by
    rintro ⟨t, ht⟩
    have hrp : r ^ p = 1 := by
      have h1 := pow_orderOf_eq_one r
      rwa [hr_ord] at h1
    rw [ht, pow_mul, hrp, one_pow] at hj_eq
    rw [hj_eq, orderOf_one] at hu₀_ord
    exact hp.ne_one hu₀_ord.symm
  have hrj_val : ((r ^ j : (ZMod (p ^ m))ˣ) : ZMod (p ^ m)) = 1 + (j * p ^ (m - 1) : ℕ) := by
    rw [Units.val_pow_eq_pow_val, hr_val]
    induction j with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, ih]
      have hzero : ((p ^ (m - 1) : ℕ) : ZMod (p ^ m)) * ((p ^ (m - 1) : ℕ) : ZMod (p ^ m)) = 0 := by
        rw [← Nat.cast_mul, ← pow_add, ZMod.natCast_eq_zero_iff]
        exact pow_dvd_pow p (by omega)
      calc
        (1 + ((k * p ^ (m - 1) : ℕ) : ZMod (p ^ m))) * (1 + ((p ^ (m - 1) : ℕ) : ZMod (p ^ m)))
            = 1 + ((k : ZMod (p ^ m)) + 1) * ((p ^ (m - 1) : ℕ) : ZMod (p ^ m)) +
                (k : ZMod (p ^ m)) * (((p ^ (m - 1) : ℕ) : ZMod (p ^ m)) *
                  ((p ^ (m - 1) : ℕ) : ZMod (p ^ m))) := by push_cast; ring
        _ = 1 + (((k + 1) * p ^ (m - 1) : ℕ) : ZMod (p ^ m)) := by
          rw [hzero, mul_zero, add_zero]; push_cast; ring
  have hconj_a : g₀ * a * g₀⁻¹ = a * a ^ (j * p ^ (m - 1)) := by
    have hs := hφ_spec g₀
    change g₀ * a * g₀⁻¹ = a ^ (u₀ : ZMod (p ^ m)).val at hs
    rw [hs]
    conv_rhs => rw [← pow_succ', add_comm (j * p ^ (m - 1)) 1]
    exact pow_eq_pow_of_zmod hord (by simp [hj_eq, hrj_val, add_comm])
  set c : P := a ^ (j * p ^ (m - 1))
  have hc_pow : c ^ p = 1 := by
    simp only [c, ← pow_mul]
    have hmul : j * p ^ (m - 1) * p = p ^ m * j := by
      rw [mul_assoc, ← pow_succ, Nat.sub_add_cancel (by omega), mul_comm]
    rw [hmul, pow_mul, ← hord, pow_orderOf_eq_one, one_pow]
  have hc_ord : orderOf c = p := orderOf_eq_prime hc_pow fun hc1 => by
    have hdvd : p ^ m ∣ j * p ^ (m - 1) := hord ▸ orderOf_dvd_of_pow_eq_one hc1
    have hm_eq : p ^ m = p * p ^ (m - 1) := by rw [← pow_succ', Nat.sub_add_cancel (by omega)]
    rw [hm_eq] at hdvd
    exact hpj (Nat.dvd_of_mul_dvd_mul_right (pow_pos hp.pos (m - 1)) hdvd)
  have hc_comm_a : c * a = a * c := (Commute.pow_left (Commute.refl a) _).eq
  have hc_comm_g₀ : g₀ * c = c * g₀ := by
    have hgc : g₀ * c * g₀⁻¹ = c := calc
      g₀ * c * g₀⁻¹ = (g₀ * a * g₀⁻¹) ^ (j * p ^ (m - 1)) := by rw [conj_pow]
      _ = (a * c) ^ (j * p ^ (m - 1)) := by rw [hconj_a]
      _ = c * c ^ (j * p ^ (m - 1)) := by rw [Commute.mul_pow hc_comm_a.symm]
      _ = c * (c ^ p) ^ (j * p ^ (m - 2)) := by
        have hpm1 : p ^ (m - 1) = p * p ^ (m - 2) := by
          conv_lhs => rw [show m - 1 = (m - 2) + 1 by omega, pow_succ']
        rw [show j * p ^ (m - 1) = p * (j * p ^ (m - 2)) by rw [hpm1]; ring, pow_mul]
      _ = c := by rw [hc_pow, one_pow, mul_one]
    calc
      g₀ * c = (g₀ * c * g₀⁻¹) * g₀ := by group
      _ = c * g₀ := by rw [hgc]
  obtain ⟨s, hs⟩ := hgenA (g₀ ^ p) hg₀_powA
  have hcs1 : c ^ s = 1 := by
    have h1 : g₀ * (g₀ ^ p) * g₀⁻¹ = g₀ ^ p := by group
    rw [← hs, conj_zpow, hconj_a, Commute.mul_zpow hc_comm_a.symm s] at h1
    exact mul_left_cancel (h1.trans (mul_one _).symm)
  obtain ⟨t, rfl⟩ := (hc_ord ▸ orderOf_dvd_iff_zpow_eq_one).mpr hcs1
  set b : P := a ^ (-t)
  set y : P := g₀ * b
  have hy_notA : y ∉ A := fun hyA =>
    hg₀_notA ((show g₀ = y * b⁻¹ by simp [y]) ▸
      A.mul_mem hyA (A.inv_mem (Subgroup.zpow_mem A haA (-t))))
  have hginv_a : g₀⁻¹ * a * g₀ = a * c⁻¹ := by
    have hgc_inv : g₀ * c⁻¹ * g₀⁻¹ = c⁻¹ := by
      have h1 := congrArg (·⁻¹) (show g₀ * c * g₀⁻¹ = c by rw [hc_comm_g₀]; group)
      simpa [mul_assoc] using h1
    have h1 : g₀ * (a * c⁻¹) * g₀⁻¹ = a := by
      calc
        g₀ * (a * c⁻¹) * g₀⁻¹ = (g₀ * a * g₀⁻¹) * (g₀ * c⁻¹ * g₀⁻¹) := by group
        _ = a := by rw [hconj_a, hgc_inv]; group
    calc
      g₀⁻¹ * a * g₀ = g₀⁻¹ * (g₀ * (a * c⁻¹) * g₀⁻¹) * g₀ := by rw [h1]
      _ = a * c⁻¹ := by group
  have hbg : b * g₀ = g₀ * b * c ^ t := by
    have h1 : g₀⁻¹ * b * g₀ = b * c ^ t := by
      have hc : g₀⁻¹ * a ^ (-t) * g₀ = (g₀⁻¹ * a * g₀) ^ (-t) := by
        simpa [inv_inv] using conj_zpow g₀⁻¹ a (-t)
      rw [show b = a ^ (-t) from rfl, hc, hginv_a,
        Commute.mul_zpow (Commute.inv_right hc_comm_a.symm) (-t), inv_zpow]
      simp only [zpow_neg, inv_inv]
    calc
      b * g₀ = g₀ * (g₀⁻¹ * b * g₀) := by group
      _ = g₀ * b * c ^ t := by rw [h1]; group
  have hyp : y ^ p = 1 := by
    rw [mul_pow_of_commutator_central hbg (Commute.zpow_right hc_comm_g₀ t).eq
      (Commute.zpow_left (Commute.zpow_right hc_comm_a.symm t) (-t)).eq p]
    have hbp : b ^ p = a ^ (-((p : ℤ) * t)) := by
      simp only [b, ← zpow_natCast, ← zpow_mul]; congr 1; ring
    have hgp : g₀ ^ p * b ^ p = 1 := by rw [← hs, hbp, ← zpow_add, add_neg_cancel, zpow_zero]
    have hd_pow : (c ^ t) ^ (p * (p - 1) / 2) = 1 := by
      rcases hp.odd_of_ne_two hp2 with ⟨k, hk⟩
      have hdiv : p * (p - 1) / 2 = p * k := by
        rw [show p - 1 = 2 * k by omega, ← mul_assoc, mul_comm p 2, mul_assoc,
          Nat.mul_div_right _ (by omega)]
      rw [hdiv, pow_mul, ← zpow_natCast (c ^ t) p, ← zpow_mul, mul_comm t (p : ℤ), zpow_mul,
        zpow_natCast, hc_pow, one_zpow, one_pow]
    rw [hgp, one_mul, hd_pow]
  exact hy_notA (Subgroup.zpowers_le.mpr hzA (hz_uniq y hyp))

private lemma burnside_two_group_quaternion {P : Type*} [Group P] [Finite P]
    (hP : IsPGroup 2 P)
    (hAb : ∀ H : Subgroup P, (∀ x y : H, x * y = y * x) → IsCyclic H)
    (hnotCyc : ¬ IsCyclic P) :
    ∃ k : ℕ, 1 ≤ k ∧ Nonempty (P ≃* QuaternionGroup (2 ^ k)) := by
  have hp : Nat.Prime 2 := Nat.prime_two
  obtain ⟨z, a, A, m, _, hAcomm, _, hzA, _, hz_uniq, haA, hgenA, hord, hm, hAne, hm_ge2, _,
    φ, hφ_spec, hker, hφ_range_p, hrange_nt, hcard_mul⟩ := burnside_setup hp hP hAb hnotCyc
  have huniq_ord2 : ∀ x : P, x ^ 2 = 1 → x ∈ A := fun x hx =>
    Subgroup.zpowers_le.mpr hzA (hz_uniq x hx)
  set w : P := a ^ (2 ^ (m - 1))
  have hw_sq : w ^ 2 = 1 := by
    simp only [w, ← pow_mul, ← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ m), ← hord,
      pow_orderOf_eq_one]
  have hw_ord : orderOf w = 2 := orderOf_eq_prime hw_sq fun h1 => by
    have hdvd : 2 ^ m ∣ 2 ^ (m - 1) := hord ▸ orderOf_dvd_of_pow_eq_one h1
    have hle := Nat.le_of_dvd (pow_pos (by omega) _) hdvd
    have hlt : 2 ^ (m - 1) < 2 ^ m := Nat.pow_lt_pow_right (by omega) (by omega)
    omega
  have hw_comm_a : w * a = a * w := (Commute.pow_left (Commute.refl a) _).eq
  have hw_zpow_even : ∀ r : ℤ, Even r → w ^ r = 1 := by
    rintro r ⟨q, rfl⟩
    rw [← two_mul, zpow_mul, show (w ^ (2 : ℤ)) = 1 from by simpa using hw_sq, one_zpow]
  have hw_zpow_odd : ∀ r : ℤ, Odd r → w ^ r = w := by
    rintro r ⟨q, rfl⟩
    rw [zpow_add, zpow_mul, show (w ^ (2 : ℤ)) = 1 from by simpa using hw_sq, one_zpow, one_mul,
      zpow_one]
  have hinv_eq_neg_one : ∀ g : P, orderOf (φ g) = 2 → φ g = -1 := fun g hg_ord => by
    have hg_notA : g ∉ A := fun hmem => by
      have : φ g = 1 := MonoidHom.mem_ker.mp (hker ▸ hmem)
      rw [this, orderOf_one] at hg_ord
      omega
    have hsq : (φ g : ZMod (2 ^ m)) ^ 2 = 1 := by
      have h1 : φ g ^ orderOf (φ g) = 1 := pow_orderOf_eq_one (φ g)
      rw [hg_ord] at h1
      rw [← Units.val_pow_eq_pow_val, h1, Units.val_one]
    have hg2A : g ^ 2 ∈ A := by
      have h1 : φ g ^ orderOf (φ g) = 1 := pow_orderOf_eq_one (φ g)
      rw [hg_ord] at h1
      rw [← hker, MonoidHom.mem_ker, map_pow, h1]
    have hne1 : (φ g : ZMod (2 ^ m)) ≠ 1 := fun h1 => by
      have : φ g = 1 := Units.ext h1
      rw [this, orderOf_one] at hg_ord
      omega
    have hg2c : g ^ 2 * a = a * g ^ 2 := congrArg Subtype.val (hAcomm ⟨g ^ 2, hg2A⟩ ⟨a, haA⟩)
    have hginv_eq : g⁻¹ * a * g = g * a * g⁻¹ := by
      have h1 : g * (g * a * g⁻¹) * g⁻¹ = a := by
        calc
          g * (g * a * g⁻¹) * g⁻¹ = g ^ 2 * a * (g ^ 2)⁻¹ := by rw [sq]; group
          _ = a := by rw [hg2c]; group
      calc
        g⁻¹ * a * g = g⁻¹ * (g * (g * a * g⁻¹) * g⁻¹) * g := by rw [h1]
        _ = g * a * g⁻¹ := by group
    by_cases hm2 : m = 2
    · subst hm2
      have hv : ∀ v : ZMod 4, v ^ 2 = 1 → v ≠ 1 → v = -1 := fun v hv2 hv1 => by
        have hlt : v.val < 4 := v.val_lt
        rw [← ZMod.natCast_zmod_val v] at hv2 hv1 ⊢
        interval_cases hval : v.val
        · exact absurd (congrArg ZMod.val hv2) (by decide)
        · exact absurd rfl hv1
        · exact absurd (congrArg ZMod.val hv2) (by decide)
        · decide
      exact Units.ext (hv _ hsq hne1)
    · rcases zmod_two_pow_sq_eq_one (by omega : 3 ≤ m) (φ g : ZMod (2 ^ m)) hsq with
        h1 | hneg | hplus | hminus
      · exact (hne1 h1).elim
      · exact Units.ext hneg
      · exfalso
        have hconj_a : g * a * g⁻¹ = a * w := by
          rw [hφ_spec g]
          change a ^ (φ g : ZMod (2 ^ m)).val = a * a ^ (2 ^ (m - 1))
          rw [← pow_succ', add_comm (2 ^ (m - 1)) 1]
          exact pow_eq_pow_of_zmod hord (by simpa [add_comm] using hplus)
        obtain ⟨s, hs⟩ := hgenA (g ^ 2) hg2A
        have hws1 : w ^ s = 1 := by
          have h1 : g * (g ^ 2) * g⁻¹ = g ^ 2 := by group
          rw [← hs, conj_zpow, hconj_a, Commute.mul_zpow hw_comm_a.symm s] at h1
          exact mul_left_cancel (h1.trans (mul_one _).symm)
        obtain ⟨t, rfl⟩ := (hw_ord ▸ orderOf_dvd_iff_zpow_eq_one).mpr hws1
        have hsq_u : ∀ u : ℤ, (g * a ^ u) ^ 2 = a ^ (2 * t + 2 * u) * w ^ u := fun u => by
          have hconj_u : g⁻¹ * a ^ u * g = a ^ u * w ^ u := by
            have hc : g⁻¹ * a ^ u * g = (g⁻¹ * a * g) ^ u := by
              simpa [inv_inv] using conj_zpow g⁻¹ a u
            rw [hc, hginv_eq, hconj_a, Commute.mul_zpow hw_comm_a.symm u]
          calc
            (g * a ^ u) ^ 2 = g ^ 2 * (g⁻¹ * a ^ u * g) * a ^ u := by rw [sq]; group
            _ = a ^ (2 * t) * a ^ u * (w ^ u * a ^ u) := by rw [← hs, hconj_u]; group
            _ = a ^ (2 * t) * a ^ u * (a ^ u * w ^ u) := by
              rw [(Commute.zpow_right (Commute.zpow_left hw_comm_a u) u).eq]
            _ = a ^ (2 * t + 2 * u) * w ^ u := by
              rw [show 2 * t + 2 * u = 2 * t + u + u by ring, zpow_add, zpow_add]
              group
        rcases Int.even_or_odd t with ht_even | ⟨q, rfl⟩
        · have hy2 : (g * a ^ (-t)) ^ 2 = 1 := by
            rw [hsq_u (-t), hw_zpow_even (-t) ht_even.neg, mul_one,
              show 2 * t + 2 * -t = 0 by ring, zpow_zero]
          exact hg_notA ((show g = (g * a ^ (-t)) * (a ^ (-t))⁻¹ by group) ▸
            A.mul_mem (huniq_ord2 _ hy2) (A.inv_mem (Subgroup.zpow_mem A haA (-t))))
        · set u : ℤ := -(2 * q + 1) + (2 ^ (m - 2) : ℕ)
          have hu_odd : Odd u := by
            obtain ⟨d, hd⟩ := dvd_pow_self 2 (by omega : m - 2 ≠ 0)
            exact ⟨(d : ℤ) - q - 1, by simp only [u, hd, Nat.cast_mul, Nat.cast_ofNat]; ring⟩
          have hy2 : (g * a ^ u) ^ 2 = 1 := by
            have hpow : 2 * 2 ^ (m - 2) = 2 ^ (m - 1) := by
              conv_rhs => rw [show m - 1 = (m - 2) + 1 by omega, pow_succ']
            have hexp : 2 * (2 * q + 1) + 2 * u = (2 ^ (m - 1) : ℕ) := by
              have : 2 * (2 * q + 1) + 2 * u = (2 * 2 ^ (m - 2) : ℕ) := by
                simp only [u]; push_cast; ring
              rw [this, hpow]
            rw [hsq_u u, hw_zpow_odd u hu_odd, hexp, zpow_natCast]
            exact sq w ▸ hw_sq
          exact hg_notA ((show g = (g * a ^ u) * (a ^ u)⁻¹ by group) ▸
            A.mul_mem (huniq_ord2 _ hy2) (A.inv_mem (Subgroup.zpow_mem A haA u)))
      · exfalso
        have hconj_a : g * a * g⁻¹ = a⁻¹ * w := by
          have h1 : a * (g * a * g⁻¹) = w := by
            rw [hφ_spec g, ← pow_succ']
            exact pow_eq_pow_of_zmod hord (by
              rw [Nat.cast_add, Nat.cast_one, ZMod.natCast_zmod_val, hminus]
              ring)
          calc
            g * a * g⁻¹ = a⁻¹ * (a * (g * a * g⁻¹)) := by group
            _ = a⁻¹ * w := by rw [h1]
        obtain ⟨s, hs⟩ := hgenA (g ^ 2) hg2A
        have hrel : a ^ (s * (2 - (2 ^ (m - 1) : ℕ))) = 1 := by
          have h1 : g * (g ^ 2) * g⁻¹ = g ^ 2 := by group
          rw [← hs, conj_zpow, hconj_a, Commute.mul_zpow (Commute.inv_left hw_comm_a.symm) s] at h1
          have h3 : a ^ (2 * s) = w ^ s := by
            have h4 : a ^ s * a ^ s = a ^ s * ((a⁻¹) ^ s * w ^ s) := by rw [h1]
            have h5 : a ^ s * a ^ s = w ^ s := by
              rw [h4, ← mul_assoc, inv_zpow, mul_inv_cancel, one_mul]
            simpa [← zpow_add, two_mul] using h5
          have h4 : w ^ s = a ^ (s * (2 ^ (m - 1) : ℕ)) := by
            simp only [w, ← zpow_natCast, ← zpow_mul, mul_comm]
          rw [h4] at h3
          have h5 : a ^ (2 * s - s * (2 ^ (m - 1) : ℕ)) = 1 := by
            rw [zpow_sub, h3, mul_inv_cancel]
          convert h5 using 2
          ring
        have hdvd_m : (2 ^ m : ℤ) ∣ s * (2 - (2 ^ (m - 1) : ℕ)) := by
          have h2m : (orderOf a : ℤ) = (2 ^ m : ℤ) := by rw [hord]; push_cast; rfl
          rw [← h2m]
          exact orderOf_dvd_iff_zpow_eq_one.mpr hrel
        have hm1_eq : (2 ^ m : ℤ) = 2 * (2 ^ (m - 1) : ℤ) := by
          conv_lhs => rw [show m = (m - 1) + 1 by omega, pow_succ']
        have hfac2 : (2 - (2 ^ (m - 1) : ℕ) : ℤ) = 2 * (1 - (2 ^ (m - 2) : ℤ)) := by
          conv_lhs => rw [show m - 1 = (m - 2) + 1 by omega, pow_succ']
          push_cast; ring
        rw [hm1_eq, hfac2, ← mul_assoc, mul_comm s 2, mul_assoc] at hdvd_m
        have hdvd_m1 := Int.dvd_of_mul_dvd_mul_left (by norm_num) hdvd_m
        have hcop_odd : IsCoprime (2 ^ (m - 1) : ℤ) (1 - (2 ^ (m - 2) : ℤ)) := by
          refine IsCoprime.pow_left
            ((Prime.coprime_iff_not_dvd (Nat.prime_iff_prime_int.mp hp)).mpr fun h2 => ?_)
          have h2p : (2 : ℤ) ∣ (2 ^ (m - 2) : ℤ) := dvd_pow_self 2 (by omega)
          have h21 : (2 : ℤ) ∣ 1 := by simpa using dvd_add h2 h2p
          omega
        obtain ⟨r, rfl⟩ := hcop_odd.dvd_of_dvd_mul_right hdvd_m1
        have hg2_eq : g ^ 2 = w ^ r := by
          rw [← hs]
          simp only [w, ← zpow_natCast, ← zpow_mul]
          push_cast; rfl
        rcases Int.even_or_odd r with hr_even | hr_odd
        · exact hg_notA (huniq_ord2 g (hg2_eq.trans (hw_zpow_even r hr_even)))
        · have hga2 : (g * a) ^ 2 = 1 := by
            calc
              (g * a) ^ 2 = g ^ 2 * (g⁻¹ * a * g) * a := by rw [sq]; group
              _ = w * (a⁻¹ * w) * a := by rw [hg2_eq, hw_zpow_odd r hr_odd, hginv_eq, hconj_a]
              _ = w * (w * a⁻¹) * a := by rw [(Commute.inv_left hw_comm_a.symm).eq]
              _ = w ^ 2 * (a⁻¹ * a) := by rw [sq]; group
              _ = 1 := by rw [hw_sq, inv_mul_cancel, mul_one]
          exact hg_notA ((show g = (g * a) * a⁻¹ by group) ▸
            A.mul_mem (huniq_ord2 (g * a) hga2) (A.inv_mem haA))
  have hcard_range : Nat.card φ.range = 2 := by
    obtain ⟨e, he0, he⟩ := hφ_range_p.nontrivial_iff_card.mp hrange_nt
    by_contra hne2
    have he2 : 2 ≤ e := by
      by_contra hlt
      have : e = 1 := by omega
      exact hne2 (by simpa [this] using he)
    have hgt2 : 2 < Nat.card φ.range := by
      have : 2 ^ 2 ≤ 2 ^ e := Nat.pow_le_pow_right (by omega) he2
      omega
    have hex_u : ∃ u : φ.range, (u : (ZMod (2 ^ m))ˣ) ≠ 1 ∧ (u : (ZMod (2 ^ m))ˣ) ≠ -1 := by
      classical
      let _ : Fintype φ.range := Fintype.ofFinite φ.range
      by_contra hall
      push Not at hall
      have hsub : (Finset.univ : Finset φ.range).image (Subtype.val : φ.range → (ZMod (2 ^ m))ˣ) ⊆
          ({1, -1} : Finset (ZMod (2 ^ m))ˣ) := by
        rintro x hx
        rcases Finset.mem_image.mp hx with ⟨u, _, rfl⟩
        by_cases h1 : (u : (ZMod (2 ^ m))ˣ) = 1
        · simp [h1]
        · have hu := hall u
          simp [h1] at hu
          simp [hu]
      have hle : Fintype.card φ.range ≤ 2 :=
        ((Finset.card_image_of_injective _ Subtype.val_injective).trans
          Finset.card_univ).symm.le.trans ((Finset.card_le_card hsub).trans Finset.card_le_two)
      rw [Nat.card_eq_fintype_card] at hgt2
      omega
    obtain ⟨⟨u, hu_mem⟩, hu1, huneg1⟩ := hex_u
    obtain ⟨g, hg⟩ := hu_mem
    obtain ⟨r, hr⟩ := hφ_range_p.exists_orderOf_eq_pow ⟨u, g, hg⟩
    have hr_ord : orderOf u = 2 ^ r := by
      rwa [Subgroup.orderOf_mk (H := φ.range) u ⟨g, hg⟩] at hr
    have hr_ge2 : 2 ≤ r := by
      by_contra hlt
      have hr_le : r ≤ 1 := by omega
      interval_cases r
      · exact hu1 (orderOf_eq_one_iff.mp (by simpa using hr_ord))
      · have hord2 : orderOf (φ g) = 2 := by rw [hg]; simpa using hr_ord
        exact huneg1 (hg ▸ hinv_eq_neg_one g hord2)
    set v : (ZMod (2 ^ m))ˣ := u ^ (2 ^ (r - 2))
    have hv_ord : orderOf v = 4 := by
      have hdvd : 2 ^ (r - 2) ∣ orderOf u := hr_ord ▸ pow_dvd_pow 2 (Nat.sub_le r 2)
      rw [orderOf_pow_of_dvd (pow_ne_zero _ two_ne_zero) hdvd, hr_ord,
        Nat.pow_div (Nat.sub_le r 2) (by omega), show r - (r - 2) = 2 by omega]
    have hv2_ord : orderOf (v ^ 2) = 2 := by
      rw [orderOf_pow_of_dvd two_ne_zero (hv_ord ▸ by decide : 2 ∣ orderOf v), hv_ord]
    have hv2_eq : v ^ 2 = φ ((g ^ (2 ^ (r - 2))) ^ 2) := by simp [v, hg, map_pow]
    have hv2_neg : v ^ 2 = -1 := hv2_eq ▸ hinv_eq_neg_one _ (hv2_eq ▸ hv2_ord)
    exact zmod_two_pow_sq_ne_neg_one hm_ge2 (v : ZMod (2 ^ m)) (by
      rw [← Units.val_pow_eq_pow_val, hv2_neg, Units.val_neg, Units.val_one])
  obtain ⟨g, hgA⟩ : ∃ g : P, g ∉ A := by
    by_contra hall; push Not at hall; exact hAne (eq_top_iff.mpr fun x _ => hall x)
  have hφg_ord : orderOf (φ g) = 2 := by
    have hdvd : orderOf (φ g) ∣ Nat.card φ.range := by
      rw [← Subgroup.orderOf_mk (H := φ.range) (φ g) ⟨g, rfl⟩]
      exact orderOf_dvd_natCard (⟨φ g, g, rfl⟩ : φ.range)
    rw [hcard_range] at hdvd
    exact ((Nat.dvd_prime hp).mp hdvd).resolve_left
      (mt orderOf_eq_one_iff.mp fun h => hgA (hker ▸ MonoidHom.mem_ker.mpr h))
  have hφg_neg : φ g = -1 := hinv_eq_neg_one g hφg_ord
  have hga_inv : g * a * g⁻¹ = a⁻¹ := eq_inv_of_mul_eq_one_right (by
    rw [hφ_spec g, ← pow_succ', ← pow_zero a]
    exact pow_eq_pow_of_zmod hord (by simp [hφg_neg]))
  have hginv_a : g⁻¹ * a * g = a⁻¹ := by
    have h1 : g * a⁻¹ * g⁻¹ = a := by simpa [mul_assoc] using congrArg (·⁻¹) hga_inv
    calc
      g⁻¹ * a * g = g⁻¹ * (g * a⁻¹ * g⁻¹) * g := by rw [h1]
      _ = a⁻¹ := by group
  have hg2A : g ^ 2 ∈ A := by rw [← hker, MonoidHom.mem_ker, map_pow, hφg_neg]; simp
  obtain ⟨s, hs⟩ := hgenA (g ^ 2) hg2A
  have h2s : (2 ^ (m - 1) : ℤ) ∣ s := by
    have h1 : g * (g ^ 2) * g⁻¹ = g ^ 2 := by group
    rw [← hs, conj_zpow, hga_inv, inv_zpow] at h1
    have h3 : a ^ (2 * s) = 1 := by
      calc
        a ^ (2 * s) = a ^ s * a ^ s := by rw [two_mul, zpow_add]
        _ = (a ^ s)⁻¹ * a ^ s := by rw [h1]
        _ = 1 := inv_mul_cancel _
    have hdvd_m : (2 ^ m : ℤ) ∣ 2 * s := by
      have h2m : (orderOf a : ℤ) = (2 ^ m : ℤ) := by rw [hord]; push_cast; rfl
      rw [← h2m]
      exact orderOf_dvd_iff_zpow_eq_one.mpr h3
    rw [show (2 ^ m : ℤ) = 2 * (2 ^ (m - 1) : ℤ) by
      conv_lhs => rw [show m = (m - 1) + 1 by omega, pow_succ']] at hdvd_m
    exact Int.dvd_of_mul_dvd_mul_left (by norm_num) hdvd_m
  obtain ⟨r, rfl⟩ := h2s
  have hg2_eq : g ^ 2 = w ^ r := by
    rw [← hs]
    simp only [w, ← zpow_natCast, ← zpow_mul]
    push_cast; rfl
  have hr_odd : Odd r := by
    rcases Int.even_or_odd r with hr_even | hr_odd
    · exact absurd (hg2_eq.trans (hw_zpow_even r hr_even)) fun h => hgA (huniq_ord2 g h)
    · exact hr_odd
  have hg2_w : g ^ 2 = w := hg2_eq.trans (hw_zpow_odd r hr_odd)
  set k : ℕ := m - 1
  have h2k : 2 * 2 ^ k = 2 ^ m := by
    conv_rhs => rw [show m = k + 1 by omega, pow_succ']
  have ha_pow_eq : ∀ i j : ZMod (2 * 2 ^ k), a ^ i.val = a ^ j.val ↔ i = j := fun i j => by
    constructor
    · intro h
      have hmod := pow_eq_pow_iff_modEq.mp h
      rw [hord, ← h2k] at hmod
      rw [← ZMod.natCast_zmod_val i, ← ZMod.natCast_zmod_val j]
      exact (ZMod.natCast_eq_natCast_iff _ _ _).mpr hmod
    · rintro rfl; rfl
  have ha_add : ∀ i j : ZMod (2 * 2 ^ k), a ^ i.val * a ^ j.val = a ^ (i + j).val := fun i j =>
    (pow_add a i.val j.val).symm.trans (pow_eq_pow_of_zmod (hord.trans h2k.symm) (by simp))
  have hconj_pow : ∀ i : ZMod (2 * 2 ^ k), g⁻¹ * a ^ i.val * g = a ^ (-i).val := fun i => by
    have h1 : g⁻¹ * a ^ i.val * g = (a⁻¹) ^ i.val := by
      have hc : (g⁻¹ * a * g) ^ i.val = g⁻¹ * a ^ i.val * g := by
        simpa [inv_inv] using conj_pow (a := g⁻¹) (b := a) (i := i.val)
      rw [← hc, hginv_a]
    rw [h1, inv_pow]
    exact (eq_inv_of_mul_eq_one_right (by rw [ha_add, add_neg_cancel, ZMod.val_zero,
      pow_zero])).symm
  have hw_eq_pow : w = a ^ (((2 ^ k : ℕ) : ZMod (2 * 2 ^ k)).val) := by
    change a ^ (2 ^ k) = a ^ (((2 ^ k : ℕ) : ZMod (2 * 2 ^ k)).val)
    exact pow_eq_pow_of_zmod (hord.trans h2k.symm) (by simp)
  let ψ : QuaternionGroup (2 ^ k) →* P :=
    { toFun := fun
        | QuaternionGroup.a i => a ^ i.val
        | QuaternionGroup.xa i => g * a ^ i.val
      map_one' := by rw [QuaternionGroup.one_def]; simp
      map_mul' := by
        rintro (i | i) (j | j)
        · simp only [QuaternionGroup.a_mul_a]
          exact (ha_add i j).symm
        · simp only [QuaternionGroup.a_mul_xa]
          symm
          calc
            a ^ i.val * (g * a ^ j.val) = g * (g⁻¹ * a ^ i.val * g) * a ^ j.val := by group
            _ = g * a ^ (j - i).val := by
              rw [hconj_pow i, mul_assoc, ha_add (-i) j, neg_add_eq_sub]
        · simp only [QuaternionGroup.xa_mul_a]
          rw [mul_assoc, ha_add i j]
        · simp only [QuaternionGroup.xa_mul_xa]
          symm
          calc
            g * a ^ i.val * (g * a ^ j.val) = g ^ 2 * (g⁻¹ * a ^ i.val * g) * a ^ j.val := by
              rw [sq]; group
            _ = a ^ ((((2 ^ k : ℕ) : ZMod (2 * 2 ^ k)) + (-i)) + j).val := by
              rw [hg2_w, hw_eq_pow, hconj_pow i, ha_add, ha_add]
            _ = a ^ (((2 ^ k : ℕ) : ZMod (2 * 2 ^ k)) + j - i).val := by ring_nf }
  have hψ_inj : Function.Injective ψ := by
    rintro (i | i) (j | j) h
    · exact congrArg QuaternionGroup.a ((ha_pow_eq i j).mp h)
    · exfalso
      have hg_eq : g = a ^ i.val * (a ^ j.val)⁻¹ := by
        rw [show a ^ i.val = g * a ^ j.val from h]; group
      exact hgA (hg_eq ▸ A.mul_mem (A.pow_mem haA _) (A.inv_mem (A.pow_mem haA _)))
    · exfalso
      have hg_eq : g = a ^ j.val * (a ^ i.val)⁻¹ := by
        rw [← show g * a ^ i.val = a ^ j.val from h]; group
      exact hgA (hg_eq ▸ A.mul_mem (A.pow_mem haA _) (A.inv_mem (A.pow_mem haA _)))
    · exact congrArg QuaternionGroup.xa ((ha_pow_eq i j).mp (mul_left_cancel h))
  have hcard_eq : Nat.card (QuaternionGroup (2 ^ k)) = Nat.card P := by
    have : NeZero (2 ^ k) := ⟨pow_ne_zero k two_ne_zero⟩
    rw [Nat.card_eq_fintype_card, QuaternionGroup.card, hcard_mul, hm, hcard_range]
    calc
      4 * 2 ^ k = 2 * (2 * 2 ^ k) := by ring
      _ = 2 ^ m * 2 := by rw [h2k]; ring
  let _ : Fintype P := Fintype.ofFinite P
  let _ : Fintype (QuaternionGroup (2 ^ k)) := inferInstance
  have hcard_fintype : Fintype.card (QuaternionGroup (2 ^ k)) = Fintype.card P := by
    simpa only [Nat.card_eq_fintype_card] using hcard_eq
  exact ⟨k, by omega, ⟨(MulEquiv.ofBijective ψ
    ((Fintype.bijective_iff_injective_and_card ψ).mpr ⟨hψ_inj, hcard_fintype⟩)).symm⟩⟩

/-- **Burnside's theorem**: a finite `p`-group whose abelian subgroups are all cyclic is either
cyclic or (when `p = 2`) isomorphic to a generalized quaternion group
`QuaternionGroup (2 ^ k)` with `1 ≤ k`. -/
theorem burnside_pGroup_cyclic_or_quaternion {p : ℕ} {P : Type*} [Group P] [Finite P]
    (hp : p.Prime) (hP : IsPGroup p P)
    (hAb : ∀ H : Subgroup P, (∀ x y : H, x * y = y * x) → IsCyclic H) :
    IsCyclic P ∨ (p = 2 ∧ ∃ k : ℕ, 1 ≤ k ∧ Nonempty (P ≃* QuaternionGroup (2 ^ k))) := by
  by_cases hp2 : p = 2
  · subst hp2
    by_cases hcyc : IsCyclic P
    · exact Or.inl hcyc
    · exact Or.inr ⟨rfl, burnside_two_group_quaternion hP hAb hcyc⟩
  · exact Or.inl (burnside_odd_prime_cyclic hp hp2 hP hAb)

/-! ### Section 2: Herstein's Theorem for Finite `p`-Subgroups of Division Rings -/

/-- **Herstein's theorem for finite `p`-subgroups of division rings**: in any division ring `D`,
every finite `p`-subgroup `G` of `Dˣ` is either cyclic or (when `p = 2`) isomorphic to a
generalized quaternion group `QuaternionGroup (2 ^ k)` with `1 ≤ k`. -/
theorem herstein_finiteMultiplicativeSubgroup_abelianOrQuat {D : Type*} [DivisionRing D]
    {p : ℕ} (hp : p.Prime) (G : Subgroup Dˣ) [Finite G] (hG : IsPGroup p G) :
    IsCyclic G ∨ (p = 2 ∧ ∃ k : ℕ, 1 ≤ k ∧ Nonempty (G ≃* QuaternionGroup (2 ^ k))) := by
  refine burnside_pGroup_cyclic_or_quaternion hp hG fun H hHcomm => ?_
  let K : Subgroup Dˣ := H.map G.subtype
  have hHK : H ≃* K := H.equivMapOfInjective G.subtype Subtype.coe_injective
  have : Finite K := Finite.of_equiv H hHK.toEquiv
  have hKcomm : ∀ x y : K, x * y = y * x := fun x y => by
    obtain ⟨u, rfl⟩ := hHK.surjective x
    obtain ⟨v, rfl⟩ := hHK.surjective y
    rw [← map_mul, ← map_mul, hHcomm u v]
  have _ : IsCyclic K := finiteAbelianSubgroup_isCyclic K hKcomm
  exact isCyclic_of_surjective hHK.symm hHK.symm.surjective

/-! ### Section 3: Concrete Non-Vacuity Witness -/

/-- Explicit injective embedding of the quaternion group `QuaternionGroup 2` (`Q₈`) into the unit
group `(Quaternion ℝ)ˣ`, witnessing the non-abelian branch of
`herstein_finiteMultiplicativeSubgroup_abelianOrQuat`. -/
theorem quaternionGroupTwo_emb_quaternionRealUnits :
    ∃ G : Subgroup (Quaternion ℝ)ˣ, Finite G ∧ IsPGroup 2 G ∧ ¬ IsCyclic G ∧
      Nonempty (G ≃* QuaternionGroup (2 ^ 1)) := by
  let qi : Quaternion ℝ := ⟨0, 1, 0, 0⟩
  let qj : Quaternion ℝ := ⟨0, 0, 1, 0⟩
  have hqi0 : qi ≠ 0 := fun h => by have := congrArg QuaternionAlgebra.imI h; simp [qi] at this
  have hqj0 : qj ≠ 0 := fun h => by have := congrArg QuaternionAlgebra.imJ h; simp [qj] at this
  let ui : (Quaternion ℝ)ˣ := Units.mk0 qi hqi0
  let uj : (Quaternion ℝ)ˣ := Units.mk0 qj hqj0
  have hui4 : ui ^ 4 = 1 := Units.ext (by ext <;> norm_num [ui, qi, pow_succ])
  have huj2 : uj ^ 2 = ui ^ 2 := Units.ext (by ext <;> norm_num [ui, uj, qi, qj, sq])
  have hui_conj : uj⁻¹ * ui * uj = ui⁻¹ := by
    rw [mul_assoc, inv_mul_eq_iff_eq_mul, eq_mul_inv_iff_mul_eq]
    exact Units.ext (by ext <;> norm_num [ui, uj, qi, qj])
  have hui_add : ∀ m n : ZMod 4, ui ^ m.val * ui ^ n.val = ui ^ (m + n).val := fun m n => by
    rw [← pow_add, ZMod.val_add]
    set k : ℕ := m.val + n.val
    conv_lhs => rw [← Nat.div_add_mod k 4, pow_add, pow_mul, hui4, one_pow, one_mul]
  have hui_neg : ∀ m : ZMod 4, uj⁻¹ * ui ^ m.val * uj = ui ^ (-m).val := fun m => by
    have h1 : uj⁻¹ * ui ^ m.val * uj = (uj⁻¹ * ui * uj) ^ m.val := by
      simpa [inv_inv] using (conj_pow (a := uj⁻¹) (b := ui) (i := m.val)).symm
    rw [h1, hui_conj, inv_pow]
    exact (eq_inv_of_mul_eq_one_right (by rw [hui_add, add_neg_cancel, ZMod.val_zero,
      pow_zero])).symm
  let φ : QuaternionGroup 2 →* (Quaternion ℝ)ˣ :=
    { toFun := fun
        | QuaternionGroup.a m => ui ^ m.val
        | QuaternionGroup.xa m => uj * ui ^ m.val
      map_one' := by rw [QuaternionGroup.one_def]; simp
      map_mul' := by
        rintro (m | m) (n | n)
        · simp only [QuaternionGroup.a_mul_a]
          exact (hui_add m n).symm
        · simp only [QuaternionGroup.a_mul_xa]
          change uj * ui ^ (n - m).val = ui ^ m.val * (uj * ui ^ n.val)
          symm
          calc
            ui ^ m.val * (uj * ui ^ n.val) = uj * (uj⁻¹ * ui ^ m.val * uj) * ui ^ n.val := by group
            _ = uj * ui ^ (n - m).val := by
              rw [hui_neg m, mul_assoc, hui_add (-m) n, neg_add_eq_sub]
        · simp only [QuaternionGroup.xa_mul_a]
          change uj * ui ^ (m + n).val = uj * ui ^ m.val * ui ^ n.val
          rw [mul_assoc, hui_add m n]
        · simp only [QuaternionGroup.xa_mul_xa]
          change ui ^ (((2 : ℕ) : ZMod 4) + n - m).val = uj * ui ^ m.val * (uj * ui ^ n.val)
          symm
          have huj2_val : uj ^ 2 = ui ^ (2 : ZMod 4).val := huj2
          calc
            uj * ui ^ m.val * (uj * ui ^ n.val)
                = uj ^ 2 * (uj⁻¹ * ui ^ m.val * uj) * ui ^ n.val := by rw [sq]; group
            _ = ui ^ ((2 : ZMod 4) + (-m) + n).val := by
              rw [huj2_val, hui_neg m, hui_add, hui_add]
            _ = ui ^ (((2 : ℕ) : ZMod 4) + n - m).val := by ring_nf }
  have hqi_pow : ∀ k < 4, qi ^ k =
      if k = 0 then ⟨1, 0, 0, 0⟩ else if k = 1 then ⟨0, 1, 0, 0⟩
      else if k = 2 then ⟨-1, 0, 0, 0⟩ else ⟨0, -1, 0, 0⟩ := fun k hk => by
    interval_cases k <;> ext <;> norm_num [qi, pow_succ]
  have hqj_pow : ∀ k < 4, qj * qi ^ k =
      if k = 0 then ⟨0, 0, 1, 0⟩ else if k = 1 then ⟨0, 0, 0, -1⟩
      else if k = 2 then ⟨0, 0, -1, 0⟩ else ⟨0, 0, 0, 1⟩ := fun k hk => by
    rw [hqi_pow k hk]
    interval_cases k <;> ext <;> norm_num [qj]
  have hφ_inj : Function.Injective φ := by
    rintro (m | m) (n | n) hxy
    · have hval : qi ^ m.val = qi ^ n.val := by
        have h := congrArg Units.val hxy
        dsimp only [φ] at h
        simpa [ui] using h
      rw [hqi_pow m.val m.val_lt, hqi_pow n.val n.val_lt] at hval
      refine congrArg QuaternionGroup.a (ZMod.val_injective 4 ?_)
      have hm := m.val_lt
      have hn := n.val_lt
      interval_cases hm' : m.val <;> interval_cases hn' : n.val <;>
        simp only [↓reduceIte, Quaternion.ext_iff] at hval
      all_goals try exact rfl
      all_goals norm_num at hval
    · exfalso
      have hval : qi ^ m.val = qj * qi ^ n.val := by
        have h := congrArg Units.val hxy
        dsimp only [φ] at h
        simpa [ui, uj] using h
      rw [hqi_pow m.val m.val_lt, hqj_pow n.val n.val_lt] at hval
      have hm := m.val_lt
      have hn := n.val_lt
      interval_cases hm' : m.val <;> interval_cases hn' : n.val <;>
        simp only [↓reduceIte, Quaternion.ext_iff] at hval
      all_goals norm_num at hval
    · exfalso
      have hval : qj * qi ^ m.val = qi ^ n.val := by
        have h := congrArg Units.val hxy
        dsimp only [φ] at h
        simpa [ui, uj] using h
      rw [hqj_pow m.val m.val_lt, hqi_pow n.val n.val_lt] at hval
      have hm := m.val_lt
      have hn := n.val_lt
      interval_cases hm' : m.val <;> interval_cases hn' : n.val <;>
        simp only [↓reduceIte, Quaternion.ext_iff] at hval
      all_goals norm_num at hval
    · have hval : qj * qi ^ m.val = qj * qi ^ n.val := by
        have h := congrArg Units.val hxy
        dsimp only [φ] at h
        simpa [ui, uj] using h
      rw [hqj_pow m.val m.val_lt, hqj_pow n.val n.val_lt] at hval
      refine congrArg QuaternionGroup.xa (ZMod.val_injective 4 ?_)
      have hm := m.val_lt
      have hn := n.val_lt
      interval_cases hm' : m.val <;> interval_cases hn' : n.val <;>
        simp only [↓reduceIte, Quaternion.ext_iff] at hval
      all_goals try exact rfl
      all_goals norm_num at hval
  let G : Subgroup (Quaternion ℝ)ˣ := φ.range
  let e : QuaternionGroup 2 ≃* G := MulEquiv.ofBijective φ.rangeRestrict
    ⟨fun _ _ h => hφ_inj (congrArg Subtype.val h), φ.rangeRestrict_surjective⟩
  have : Finite G := Finite.of_equiv (QuaternionGroup 2) e.toEquiv
  have hG2 : IsPGroup 2 G := IsPGroup.of_card (n := 3) (by
    rw [Nat.card_congr e.symm.toEquiv, Nat.card_eq_fintype_card, QuaternionGroup.card]; norm_num)
  have hnotCyc : ¬ IsCyclic G := fun hcyc => by
    have hc : IsMulCommutative G := inferInstance
    have hneq : (QuaternionGroup.a 1 : QuaternionGroup 2) * QuaternionGroup.xa 0 ≠
        QuaternionGroup.xa 0 * QuaternionGroup.a 1 := by decide
    have hcomm : e (QuaternionGroup.a 1) * e (QuaternionGroup.xa 0) =
        e (QuaternionGroup.xa 0) * e (QuaternionGroup.a 1) := hc.is_comm.comm _ _
    rw [← map_mul, ← map_mul] at hcomm
    exact hneq (e.injective hcomm)
  exact ⟨G, inferInstance, hG2, hnotCyc, ⟨e.symm⟩⟩

end RingTheory.DiscDivisionMatrix
