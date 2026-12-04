module

public import PaperLib.GroupTheory.ElementOrderSum.Basic
public import PaperLib.GroupTheory.SpecificGroups.Semidihedral
public import Mathlib.GroupTheory.SpecificGroups.Alternating

import PaperLib.GroupTheory.SpecificGroups.ModularPGroup
import PaperLib.GroupTheory.SpecificGroups.Quaternion
import Mathlib.GroupTheory.Perm.Centralizer
import TauCeti.Data.ZMod.Two

/-!
# Sums of Element Orders on Specific Finite Groups and Maximal-Cyclic $2$-Groups

Exact evaluations of `Monoid.elementOrderSum` ($\psi$) and `Group.normalizedElementOrderSum`
($\psi'$) on canonical small finite groups ($S_3$, $A_4$, $A_5$, $Q_8$), proper-subgroup ratio
bounds for $Q_8$ and $C_2 \times C_2$, and closed-form formulas for all five families of finite
$2$-groups having a cyclic subgroup of index $2$:
$C_2 \times C_{2^{n-1}}$, $M(2^n)$, $D_{2^n}$, $Q_{2^n}$, and $SD_{2^n}$.

## Main declarations

* `Group.normalizedElementOrderSum_eq_of_card_eq_two_pow`: normalization helper for $2$-groups.
* `Group.elementOrderSum_perm_fin_three`, `Group.normalizedElementOrderSum_perm_fin_three`,
  `Group.elementOrderSum_alternatingGroup_fin_four`,
  `Group.normalizedElementOrderSum_alternatingGroup_fin_four`,
  `Group.elementOrderSum_alternatingGroup_fin_five`,
  `Group.normalizedElementOrderSum_alternatingGroup_fin_five`,
  `Group.elementOrderSum_quaternionGroup_two`,
  `Group.normalizedElementOrderSum_quaternionGroup_two`: exact values on $S_3$, $A_4$, $A_5$, $Q_8$.
* `Monoid.elementOrderSum_subgroup_quaternionGroup_two_div_card_le`,
  `Monoid.elementOrderSum_subgroup_zmod_two_prod_div_card_le`: proper-subgroup ratio bounds.
* `Monoid.three_mul_elementOrderSum_zmod_two_prod_two_pow`,
  `Group.normalizedElementOrderSum_zmod_two_prod_two_pow`: formulas for $C_2 \times C_{2^{n-1}}$.
* `ModularMaximalCyclicGroup.three_mul_elementOrderSum_two`,
  `ModularMaximalCyclicGroup.normalizedElementOrderSum_two`,
  `ModularMaximalCyclicGroup.three_mul_elementOrderSum_two_sub_three`,
  `ModularMaximalCyclicGroup.normalizedElementOrderSum_two_sub_three`: formulas for $M(2^n)$.
* `DihedralGroup.elementOrderSum`, `DihedralGroup.three_mul_elementOrderSum_two_pow`,
  `DihedralGroup.normalizedElementOrderSum_two_pow`: formulas for $D_m$ and $D_{2^n}$.
* `QuaternionGroup.elementOrderSum`, `QuaternionGroup.three_mul_elementOrderSum_two_pow`,
  `QuaternionGroup.normalizedElementOrderSum_two_pow`: formulas for $Q_m$ and $Q_{2^n}$.
* `SemidihedralGroup.three_mul_elementOrderSum`, `SemidihedralGroup.normalizedElementOrderSum`,
  `SemidihedralGroup.three_mul_elementOrderSum_sub_four`,
  `SemidihedralGroup.normalizedElementOrderSum_sub_four`: formulas for $SD_{2^n}$.
-/

public section

/-! ### Normalization Helper and Private Counting Lemmas -/

section Helpers

/-- For a finite $2$-group $G$ of cardinality $2^n$ with $3 \psi(G) = N$, the normalized
element-order sum satisfies $\psi'(G) = N / (2^{2 n + 1} + 1)$. -/
theorem Group.normalizedElementOrderSum_eq_of_card_eq_two_pow {G : Type*} [Group G] {n N : ℕ}
    (hcard : Nat.card G = 2 ^ n) (hsum : 3 * Monoid.elementOrderSum G = N) :
    Group.normalizedElementOrderSum G = (N : ℚ) / ((2 : ℚ) ^ (2 * n + 1) + 1) := by
  have hsumQ : (Monoid.elementOrderSum G : ℚ) = (N : ℚ) / 3 := by
    rw [eq_div_iff (by norm_num : (3 : ℚ) ≠ 0), mul_comm]; exact_mod_cast hsum
  rw [Group.normalizedElementOrderSum_def, hcard, Nat.prime_two.cast_cyclicElementOrderSum_pow n,
    hsumQ]
  have hden : (2 : ℚ) ^ (2 * n + 1) + 1 ≠ 0 := by positivity
  field_simp; ring

private lemma cyclicElementOrderSum_four : Nat.cyclicElementOrderSum 4 = 11 := by
  simpa using Nat.prime_two.cyclicElementOrderSum_pow 2

private lemma multiset_mem_of_sum_le_five {m : Multiset ℕ} (hsum : m.sum ≤ 5)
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
      have ha2 : 2 ≤ a := hge a (by simp); have hb2 : 2 ≤ b := hge b (by simp)
      have hab : a + b ≤ 5 := by simpa using hsum
      rcases (by omega : (a = 2 ∧ b = 2) ∨ (a = 2 ∧ b = 3) ∨ (a = 3 ∧ b = 2)) with
        ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Multiset.pair_comm 3 2))))))
    | a :: b :: c :: t =>
      have ha2 : 2 ≤ a := hge a (by simp); have hb2 : 2 ≤ b := hge b (by simp)
      have hc2 : 2 ≤ c := hge c (by simp)
      have h1 : a + (b + (c + t.sum)) ≤ 5 := by simpa using hsum
      omega

private lemma elementOrderSum_alternatingGroup_eq_sum_cycleType {α : Type*} [Fintype α]
    [DecidableEq α] (S : Finset (Multiset ℕ))
    (hmem : ∀ σ : Equiv.Perm α, σ ∈ alternatingGroup α → σ.cycleType ∈ S)
    (heven : ∀ m ∈ S, Even (m.sum + m.card)) :
    Monoid.elementOrderSum (alternatingGroup α) =
      ∑ m ∈ S, (Finset.univ.filter (fun σ : Equiv.Perm α ↦ σ.cycleType = m)).card * m.lcm := by
  classical
  rw [Monoid.elementOrderSum_eq_sum]
  have hsub : ∑ g : alternatingGroup α, orderOf g =
      ∑ σ ∈ Finset.univ.filter (· ∈ alternatingGroup α), orderOf σ := by
    calc ∑ g : alternatingGroup α, orderOf g
        = ∑ g : alternatingGroup α, orderOf (g : Equiv.Perm α) :=
          Finset.sum_congr rfl fun g _ ↦ (Subgroup.orderOf_coe g).symm
      _ = ∑ σ ∈ Finset.univ.filter (· ∈ alternatingGroup α), orderOf σ :=
          (Finset.sum_subtype (Finset.univ.filter (· ∈ alternatingGroup α))
            (p := (· ∈ alternatingGroup α)) (fun _ ↦ by simp) (fun σ ↦ orderOf σ)).symm
  rw [hsub, ← Finset.sum_fiberwise_of_maps_to (g := Equiv.Perm.cycleType) (t := S)
    fun σ hσ ↦ hmem σ (Finset.mem_filter.mp hσ).2]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  have hfilt : (Finset.univ.filter (· ∈ alternatingGroup α)).filter (fun σ ↦ σ.cycleType = m) =
      Finset.univ.filter (fun σ : Equiv.Perm α ↦ σ.cycleType = m) := by
    ext σ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_iff_right_iff_imp]
    intro hct
    rw [Equiv.Perm.mem_alternatingGroup, Equiv.Perm.sign_of_cycleType, hct]
    exact (heven m hm).neg_one_pow
  rw [hfilt, Finset.sum_congr rfl fun σ hσ ↦ by
    rw [← Equiv.Perm.lcm_cycleType, (Finset.mem_filter.mp hσ).2], Finset.sum_const, smul_eq_mul]

private lemma elementOrderSum_subgroup_le_two_pow_pred {G : Type*} [Group G] {n : ℕ} (hn : 1 ≤ n)
    (hcard : Nat.card G = 2 ^ n) {K : Subgroup G} (hK : K < ⊤) :
    Monoid.elementOrderSum K ≤ Nat.cyclicElementOrderSum (2 ^ (n - 1)) := by
  have : Finite G := Nat.finite_of_card_ne_zero (hcard.trans_ne (pow_ne_zero n two_ne_zero))
  have hle1 : Group.normalizedElementOrderSum K ≤ 1 :=
    IsPGroup.normalizedElementOrderSum_le_one Nat.prime_two ((IsPGroup.of_card hcard).to_subgroup K)
  rw [Group.normalizedElementOrderSum_def,
    div_le_one (Nat.cast_pos.mpr (Nat.cyclicElementOrderSum_pos Nat.card_pos))] at hle1
  have hK_le : Monoid.elementOrderSum K ≤ Nat.cyclicElementOrderSum (Nat.card K) := by
    exact_mod_cast hle1
  obtain ⟨b, hb_le, hb_eq⟩ :=
    (Nat.dvd_prime_pow Nat.prime_two).mp (hcard ▸ Subgroup.card_subgroup_dvd_card K)
  have hb_ne : b ≠ n := fun hbn ↦
    hK.ne (Subgroup.eq_top_of_card_eq K (by rw [hb_eq, hbn, hcard]))
  exact hK_le.trans (hb_eq ▸
    Nat.cyclicElementOrderSum_mono_dvd (Nat.pow_dvd_pow 2 (by omega)) (pow_pos two_pos _))

private lemma elementOrderSum_semidirect_zmod_two {N : Type*} [Group N] [Fintype N]
    {φ : Multiplicative (ZMod 2) →* MulAut N} :
    Monoid.elementOrderSum (N ⋊[φ] Multiplicative (ZMod 2)) =
      Monoid.elementOrderSum N +
        ∑ x : N, orderOf
          (⟨x, Multiplicative.ofAdd (1 : ZMod 2)⟩ : N ⋊[φ] Multiplicative (ZMod 2)) := by
  have h10 : (1 : ZMod 2) ≠ 0 := by decide
  let e : (N ⋊[φ] Multiplicative (ZMod 2)) ≃ N ⊕ N :=
    { toFun := fun g ↦ if Multiplicative.toAdd g.right = 0 then .inl g.left else .inr g.left
      invFun | .inl x => SemidirectProduct.inl x | .inr x => ⟨x, Multiplicative.ofAdd 1⟩
      left_inv := fun ⟨x, y⟩ ↦ by
        rcases y.eq_one_or_eq_ofAdd_one with rfl | rfl
        · simp only [toAdd_one, ↓reduceIte]; rfl
        · simp only [toAdd_ofAdd, ite_eq_right h10]
      right_inv := by rintro (x | x) <;> simp [h10] }
  let _ : Fintype (N ⋊[φ] Multiplicative (ZMod 2)) := Fintype.ofEquiv (N ⊕ N) e.symm
  rw [Monoid.elementOrderSum_eq_sum, Monoid.elementOrderSum_eq_sum,
    Fintype.sum_equiv e _ (fun z ↦ orderOf (e.symm z)) (fun g ↦ by rw [e.symm_apply_apply]),
    Fintype.sum_sum_type]
  congr 1
  exact Finset.sum_congr rfl fun x _ ↦
    orderOf_injective (SemidirectProduct.inl (φ := φ)) SemidirectProduct.inl_injective x

private lemma sum_orderOf_add_one_zmod_two_pow (m : ℕ) :
    ∑ x : Multiplicative (ZMod (2 ^ m)), (if x = 1 then 2 else orderOf x) =
      Nat.cyclicElementOrderSum (2 ^ m) + 1 := by
  classical
  rw [Nat.cyclicElementOrderSum_def, Monoid.elementOrderSum_eq_sum,
    ← Finset.add_sum_erase Finset.univ (fun x : Multiplicative (ZMod (2 ^ m)) ↦
      if x = 1 then 2 else orderOf x) (Finset.mem_univ (1 : Multiplicative (ZMod (2 ^ m)))),
    ← Finset.add_sum_erase Finset.univ (fun x : Multiplicative (ZMod (2 ^ m)) ↦ orderOf x)
      (Finset.mem_univ (1 : Multiplicative (ZMod (2 ^ m))))]
  have hsum :
      ∑ x ∈ Finset.univ.erase (1 : Multiplicative (ZMod (2 ^ m))),
          (if x = 1 then 2 else orderOf x) =
        ∑ x ∈ Finset.univ.erase (1 : Multiplicative (ZMod (2 ^ m))), orderOf x :=
    Finset.sum_congr rfl fun x hx ↦ ite_eq_right (Finset.mem_erase.mp hx).1
  rw [ite_eq_left rfl, orderOf_one, hsum]; omega

private lemma two_dvd_orderOf_of_card_two_pow {G : Type*} [Group G] {m : ℕ}
    (hcard : Nat.card G = 2 ^ m) {x : G} (hx : x ≠ 1) : 2 ∣ orderOf x := by
  have : Finite G := Nat.finite_of_card_ne_zero (hcard.trans_ne (pow_ne_zero m two_ne_zero))
  obtain ⟨r, _, hr⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp (hcard ▸ orderOf_dvd_natCard x)
  have hr_ne : r ≠ 0 := fun hr0 ↦ hx (orderOf_eq_one_iff.mp (by rw [hr, hr0, pow_zero]))
  rw [hr]; exact dvd_pow_self 2 hr_ne

end Helpers

/-! ### Exact Formulas for Dihedral and Quaternion Groups -/

section DihedralAndQuaternion

/-- Exact element-order sum for every dihedral group $D_m$ ($m \in \mathbb{N}$):
$\psi(D_m) = \psi(C_m) + 2 m$ (including $m = 0$, where both sides vanish). -/
theorem DihedralGroup.elementOrderSum (m : ℕ) :
    Monoid.elementOrderSum (DihedralGroup m) = Nat.cyclicElementOrderSum m + 2 * m := by
  rcases eq_or_ne m 0 with rfl | hm
  · simp
  · have : NeZero m := ⟨hm⟩
    let e : DihedralGroup m ≃ Multiplicative (ZMod m) ⊕ ZMod m :=
      { toFun | .r i => .inl (Multiplicative.ofAdd i) | .sr i => .inr i
        invFun | .inl x => .r (Multiplicative.toAdd x) | .inr i => .sr i
        left_inv := by rintro (i | i) <;> rfl
        right_inv := by rintro (x | i) <;> rfl }
    let rHom : Multiplicative (ZMod m) →* DihedralGroup m :=
      ⟨⟨fun x ↦ DihedralGroup.r (Multiplicative.toAdd x), rfl⟩,
        fun _ _ ↦ by simp [DihedralGroup.r_mul_r]⟩
    have hrInj : Function.Injective rHom := fun _ _ h ↦
      Multiplicative.toAdd.injective (DihedralGroup.r.inj h)
    rw [Monoid.elementOrderSum_eq_sum,
      Fintype.sum_equiv e _ (fun z ↦ orderOf (e.symm z)) (fun g ↦ by rw [e.symm_apply_apply]),
      Fintype.sum_sum_type, Nat.cyclicElementOrderSum_def, Monoid.elementOrderSum_eq_sum]
    congr 1
    · exact Finset.sum_congr rfl fun x _ ↦ orderOf_injective rHom hrInj x
    · simp [e, DihedralGroup.orderOf_sr, mul_comm]

/-- For every $n \ge 1$, $3 \psi(D_{2^n}) = 2^{2 n - 1} + 3 \cdot 2^n + 1$. -/
theorem DihedralGroup.three_mul_elementOrderSum_two_pow {n : ℕ} (hn : 1 ≤ n) :
    3 * Monoid.elementOrderSum (DihedralGroup (2 ^ (n - 1))) = 2 ^ (2 * n - 1) + 3 * 2 ^ n + 1 := by
  rw [DihedralGroup.elementOrderSum, mul_add,
    Nat.prime_two.add_one_mul_cyclicElementOrderSum_pow (n - 1),
    show 2 * (n - 1) + 1 = 2 * n - 1 by omega]
  have h2n : 2 * 2 ^ (n - 1) = 2 ^ n := by rw [← pow_succ', Nat.sub_add_cancel hn]
  omega

/-- For every $n \ge 1$,
$\psi'(D_{2^n}) = (2^{2 n - 1} + 3 \cdot 2^n + 1) / (2^{2 n + 1} + 1)$. -/
theorem DihedralGroup.normalizedElementOrderSum_two_pow {n : ℕ} (hn : 1 ≤ n) :
    Group.normalizedElementOrderSum (DihedralGroup (2 ^ (n - 1))) =
      ((2 : ℚ) ^ (2 * n - 1) + 3 * (2 : ℚ) ^ n + 1) / ((2 : ℚ) ^ (2 * n + 1) + 1) := by
  have hcard : Nat.card (DihedralGroup (2 ^ (n - 1))) = 2 ^ n := by
    rw [DihedralGroup.nat_card, ← pow_succ', Nat.sub_add_cancel hn]
  rw [Group.normalizedElementOrderSum_eq_of_card_eq_two_pow hcard
    (DihedralGroup.three_mul_elementOrderSum_two_pow hn)]
  push_cast; rfl

/-- Exact element-order sum for every generalized quaternion group $Q_m$ ($m \in \mathbb{N}$):
$\psi(Q_m) = \psi(C_{2 m}) + 8 m$ (including $m = 0$, where both sides vanish). -/
theorem QuaternionGroup.elementOrderSum (m : ℕ) :
    Monoid.elementOrderSum (QuaternionGroup m) = Nat.cyclicElementOrderSum (2 * m) + 8 * m := by
  rcases eq_or_ne m 0 with rfl | hm
  · have : Infinite (QuaternionGroup 0) :=
      (Equiv.infinite_iff quaternionGroupZeroEquivDihedralGroupZero.toEquiv).mpr inferInstance
    simp
  · have : NeZero m := ⟨hm⟩
    let e : QuaternionGroup m ≃ Multiplicative (ZMod (2 * m)) ⊕ ZMod (2 * m) :=
      { toFun | .a i => .inl (Multiplicative.ofAdd i) | .xa i => .inr i
        invFun | .inl x => .a (Multiplicative.toAdd x) | .inr i => .xa i
        left_inv := by rintro (i | i) <;> rfl
        right_inv := by rintro (x | i) <;> rfl }
    let aHom : Multiplicative (ZMod (2 * m)) →* QuaternionGroup m :=
      ⟨⟨fun x ↦ QuaternionGroup.a (Multiplicative.toAdd x), rfl⟩,
        fun _ _ ↦ by simp [QuaternionGroup.a_mul_a]⟩
    have haInj : Function.Injective aHom := fun _ _ h ↦
      Multiplicative.toAdd.injective (QuaternionGroup.a.inj h)
    rw [Monoid.elementOrderSum_eq_sum,
      Fintype.sum_equiv e _ (fun z ↦ orderOf (e.symm z)) (fun g ↦ by rw [e.symm_apply_apply]),
      Fintype.sum_sum_type, Nat.cyclicElementOrderSum_def, Monoid.elementOrderSum_eq_sum]
    congr 1
    · exact Finset.sum_congr rfl fun x _ ↦ orderOf_injective aHom haInj x
    · simp only [e, Equiv.coe_fn_symm_mk, QuaternionGroup.orderOf_xa, Finset.sum_const,
        Finset.card_univ, ZMod.card, smul_eq_mul]; ring

/-- For every $n \ge 2$, $3 \psi(Q_{2^n}) = 2^{2 n - 1} + 3 \cdot 2^{n + 1} + 1$. -/
theorem QuaternionGroup.three_mul_elementOrderSum_two_pow {n : ℕ} (hn : 2 ≤ n) :
    3 * Monoid.elementOrderSum (QuaternionGroup (2 ^ (n - 2))) =
      2 ^ (2 * n - 1) + 3 * 2 ^ (n + 1) + 1 := by
  have h2m : 2 * 2 ^ (n - 2) = 2 ^ (n - 1) := by
    rw [← pow_succ', show n - 2 + 1 = n - 1 by omega]
  have h8m : 8 * 2 ^ (n - 2) = 2 ^ (n + 1) := by
    rw [show (8 : ℕ) = 2 ^ 3 from rfl, ← pow_add, show 3 + (n - 2) = n + 1 by omega]
  rw [QuaternionGroup.elementOrderSum, h2m, h8m, mul_add,
    Nat.prime_two.add_one_mul_cyclicElementOrderSum_pow (n - 1),
    show 2 * (n - 1) + 1 = 2 * n - 1 by omega]
  ring

/-- For every $n \ge 2$,
$\psi'(Q_{2^n}) = (2^{2 n - 1} + 3 \cdot 2^{n + 1} + 1) / (2^{2 n + 1} + 1)$. -/
theorem QuaternionGroup.normalizedElementOrderSum_two_pow {n : ℕ} (hn : 2 ≤ n) :
    Group.normalizedElementOrderSum (QuaternionGroup (2 ^ (n - 2))) =
      ((2 : ℚ) ^ (2 * n - 1) + 3 * (2 : ℚ) ^ (n + 1) + 1) / ((2 : ℚ) ^ (2 * n + 1) + 1) := by
  have hcard : Nat.card (QuaternionGroup (2 ^ (n - 2))) = 2 ^ n := by
    rw [QuaternionGroup.nat_card_two_pow, show n - 2 + 2 = n by omega]
  rw [Group.normalizedElementOrderSum_eq_of_card_eq_two_pow hcard
    (QuaternionGroup.three_mul_elementOrderSum_two_pow hn)]
  push_cast; rfl

end DihedralAndQuaternion

/-! ### Small Symmetric, Alternating, and Quaternion Groups -/

section SmallGroups

/-- Exact element-order sum of $S_3$: $\psi(S_3) = 13$. -/
theorem Group.elementOrderSum_perm_fin_three :
    Monoid.elementOrderSum (Equiv.Perm (Fin 3)) = 13 := by
  classical
  let S : Finset (Multiset ℕ) := {0, {2}, {3}}
  have hmem : ∀ σ : Equiv.Perm (Fin 3), σ.cycleType ∈ S := fun σ ↦ by
    have hsum : σ.cycleType.sum ≤ 3 := by simpa using σ.sum_cycleType_le
    rcases multiset_mem_of_sum_le_five (hsum.trans (by decide))
      (fun _ ha ↦ Equiv.Perm.two_le_of_mem_cycleType ha) with h | h | h | h | h | h | h <;>
      rw [h] at hsum ⊢ <;> first | (simp [S]; done) | norm_num at hsum
  rw [Monoid.elementOrderSum_eq_sum,
    ← Finset.sum_fiberwise_of_maps_to (g := Equiv.Perm.cycleType) (t := S) fun σ _ ↦ hmem σ]
  have hfib : ∀ m ∈ S,
      ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin 3) ↦ σ.cycleType = m), orderOf σ =
        (Finset.univ.filter (fun σ : Equiv.Perm (Fin 3) ↦ σ.cycleType = m)).card * m.lcm :=
    fun m _ ↦ by
      rw [Finset.sum_congr rfl fun σ hσ ↦ by
        rw [← Equiv.Perm.lcm_cycleType, (Finset.mem_filter.mp hσ).2], Finset.sum_const, smul_eq_mul]
  rw [Finset.sum_congr rfl hfib]
  simp only [S, Equiv.Perm.card_of_cycleType]
  decide

/-- Normalized element-order sum of $S_3$: $\psi'(S_3) = 13 / 21$. -/
theorem Group.normalizedElementOrderSum_perm_fin_three :
    Group.normalizedElementOrderSum (Equiv.Perm (Fin 3)) = 13 / 21 := by
  have hcard : Nat.card (Equiv.Perm (Fin 3)) = 6 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]; decide
  rw [Group.normalizedElementOrderSum_def, Group.elementOrderSum_perm_fin_three, hcard,
    Nat.cyclicElementOrderSum_six]; norm_num

/-- Exact element-order sum of $A_4$: $\psi(A_4) = 31$. -/
theorem Group.elementOrderSum_alternatingGroup_fin_four :
    Monoid.elementOrderSum (alternatingGroup (Fin 4)) = 31 := by
  let S : Finset (Multiset ℕ) := {0, {2, 2}, {3}}
  have hmem : ∀ σ : Equiv.Perm (Fin 4), σ ∈ alternatingGroup (Fin 4) → σ.cycleType ∈ S :=
    fun σ hσ ↦ by
      have hsum : σ.cycleType.sum ≤ 4 := by simpa using σ.sum_cycleType_le
      have hsign : (-1 : ℤˣ) ^ (σ.cycleType.sum + σ.cycleType.card) = 1 := by
        rw [← Equiv.Perm.sign_of_cycleType, Equiv.Perm.mem_alternatingGroup.mp hσ]
      rcases multiset_mem_of_sum_le_five (hsum.trans (by decide))
        (fun _ ha ↦ Equiv.Perm.two_le_of_mem_cycleType ha) with h | h | h | h | h | h | h <;>
        rw [h] at hsum hsign ⊢ <;>
        first | (simp [S]; done) | (norm_num at hsum; done) | exact absurd hsign (by decide)
  have heven : ∀ m ∈ S, Even (m.sum + m.card) := fun m hm ↦ by
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with rfl | rfl | rfl <;> decide
  rw [elementOrderSum_alternatingGroup_eq_sum_cycleType S hmem heven]
  simp only [S, Equiv.Perm.card_of_cycleType]
  decide

/-- Normalized element-order sum of $A_4$: $\psi'(A_4) = 31 / 77$. -/
theorem Group.normalizedElementOrderSum_alternatingGroup_fin_four :
    Group.normalizedElementOrderSum (alternatingGroup (Fin 4)) = 31 / 77 := by
  have hcard : Nat.card (alternatingGroup (Fin 4)) = 12 := by
    rw [nat_card_alternatingGroup, Nat.card_eq_fintype_card, Fintype.card_fin]; decide
  have h12 : Nat.cyclicElementOrderSum 12 = 77 := by
    rw [show (12 : ℕ) = 4 * 3 from rfl, (by decide : (4 : ℕ).Coprime 3).cyclicElementOrderSum_mul,
      cyclicElementOrderSum_four, Nat.cyclicElementOrderSum_three]
  rw [Group.normalizedElementOrderSum_def, Group.elementOrderSum_alternatingGroup_fin_four, hcard,
    h12]; norm_num

/-- Exact element-order sum of $A_5$: $\psi(A_5) = 211$. -/
theorem Group.elementOrderSum_alternatingGroup_fin_five :
    Monoid.elementOrderSum (alternatingGroup (Fin 5)) = 211 := by
  let S : Finset (Multiset ℕ) := {0, {2, 2}, {3}, {5}}
  have hmem : ∀ σ : Equiv.Perm (Fin 5), σ ∈ alternatingGroup (Fin 5) → σ.cycleType ∈ S :=
    fun σ hσ ↦ by
      have hsum : σ.cycleType.sum ≤ 5 := by simpa using σ.sum_cycleType_le
      have hsign : (-1 : ℤˣ) ^ (σ.cycleType.sum + σ.cycleType.card) = 1 := by
        rw [← Equiv.Perm.sign_of_cycleType, Equiv.Perm.mem_alternatingGroup.mp hσ]
      rcases multiset_mem_of_sum_le_five hsum
        (fun _ ha ↦ Equiv.Perm.two_le_of_mem_cycleType ha) with h | h | h | h | h | h | h <;>
        rw [h] at hsign ⊢ <;> first | (simp [S]; done) | exact absurd hsign (by decide)
  have heven : ∀ m ∈ S, Even (m.sum + m.card) := fun m hm ↦ by
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with rfl | rfl | rfl | rfl <;> decide
  rw [elementOrderSum_alternatingGroup_eq_sum_cycleType S hmem heven]
  simp only [S, Equiv.Perm.card_of_cycleType]
  decide

/-- Normalized element-order sum of $A_5$: $\psi'(A_5) = 211 / 1617$. -/
theorem Group.normalizedElementOrderSum_alternatingGroup_fin_five :
    Group.normalizedElementOrderSum (alternatingGroup (Fin 5)) = 211 / 1617 := by
  have hcard : Nat.card (alternatingGroup (Fin 5)) = 60 := by
    rw [nat_card_alternatingGroup, Nat.card_eq_fintype_card, Fintype.card_fin]; decide
  have h60 : Nat.cyclicElementOrderSum 60 = 1617 := by
    have h5 : Nat.cyclicElementOrderSum 5 = 21 := by
      simpa using (by decide : Nat.Prime 5).cyclicElementOrderSum_pow 1
    rw [show (60 : ℕ) = 4 * (3 * 5) from rfl,
      (by decide : (4 : ℕ).Coprime (3 * 5)).cyclicElementOrderSum_mul,
      (by decide : (3 : ℕ).Coprime 5).cyclicElementOrderSum_mul,
      cyclicElementOrderSum_four, Nat.cyclicElementOrderSum_three, h5]
  rw [Group.normalizedElementOrderSum_def, Group.elementOrderSum_alternatingGroup_fin_five, hcard,
    h60]; norm_num

/-- Exact element-order sum of the quaternion group $Q_8$: $\psi(Q_8) = 27$. -/
theorem Group.elementOrderSum_quaternionGroup_two :
    Monoid.elementOrderSum (QuaternionGroup 2) = 27 := by
  rw [QuaternionGroup.elementOrderSum, show 2 * 2 = 4 from rfl, cyclicElementOrderSum_four]

/-- Normalized element-order sum of the quaternion group $Q_8$: $\psi'(Q_8) = 27 / 43$. -/
theorem Group.normalizedElementOrderSum_quaternionGroup_two :
    Group.normalizedElementOrderSum (QuaternionGroup 2) = 27 / 43 := by
  have h := QuaternionGroup.normalizedElementOrderSum_two_pow (n := 3) (by omega)
  norm_num at h; exact h

/-- Every proper subgroup $K < Q_8$ satisfies $\psi(K) / \psi(C_{|Q_8|}) \le 11 / 43$. -/
theorem Monoid.elementOrderSum_subgroup_quaternionGroup_two_div_card_le
    {K : Subgroup (QuaternionGroup 2)} (hK : K < ⊤) :
    (Monoid.elementOrderSum K : ℚ) /
        (Nat.cyclicElementOrderSum (Nat.card (QuaternionGroup 2)) : ℚ) ≤
      11 / 43 := by
  have hcard : Nat.card (QuaternionGroup 2) = 2 ^ 3 := by rw [QuaternionGroup.nat_card]; norm_num
  have hle : Monoid.elementOrderSum K ≤ 11 := by
    simpa [cyclicElementOrderSum_four] using
      elementOrderSum_subgroup_le_two_pow_pred (n := 3) (by omega) hcard hK
  have h8 : Nat.cyclicElementOrderSum (2 ^ 3) = 43 := by
    simpa using Nat.prime_two.cyclicElementOrderSum_pow 3
  rw [hcard, h8]
  have hleQ : (Monoid.elementOrderSum K : ℚ) ≤ 11 := by exact_mod_cast hle
  linarith

/-- Every proper subgroup $K < C_2 \times C_2$ satisfies
$\psi(K) / \psi(C_{|C_2 \times C_2|}) \le 3 / 11$. -/
theorem Monoid.elementOrderSum_subgroup_zmod_two_prod_div_card_le
    {K : Subgroup (Multiplicative (ZMod 2) × Multiplicative (ZMod 2))} (hK : K < ⊤) :
    (Monoid.elementOrderSum K : ℚ) /
        (Nat.cyclicElementOrderSum
          (Nat.card (Multiplicative (ZMod 2) × Multiplicative (ZMod 2))) : ℚ) ≤
      3 / 11 := by
  have hcard : Nat.card (Multiplicative (ZMod 2) × Multiplicative (ZMod 2)) = 2 ^ 2 := by
    rw [Nat.card_eq_fintype_card]; decide
  have hle : Monoid.elementOrderSum K ≤ 3 := by
    simpa [Nat.cyclicElementOrderSum_two] using
      elementOrderSum_subgroup_le_two_pow_pred (n := 2) (by omega) hcard hK
  rw [hcard, show (2 : ℕ) ^ 2 = 4 from rfl, cyclicElementOrderSum_four]
  have hleQ : (Monoid.elementOrderSum K : ℚ) ≤ 3 := by exact_mod_cast hle
  linarith

end SmallGroups

/-! ### Abelian, Modular, and Semidihedral Maximal-Cyclic $2$-Groups -/

section MaximalCyclicTwoGroups

/-- For every $n \ge 1$, $3 \psi(C_2 \times C_{2^{n - 1}}) = 2^{2 n} + 5$. -/
theorem Monoid.three_mul_elementOrderSum_zmod_two_prod_two_pow {n : ℕ} (hn : 1 ≤ n) :
    3 * Monoid.elementOrderSum
        (Multiplicative (ZMod 2) × Multiplicative (ZMod (2 ^ (n - 1)))) =
      2 ^ (2 * n) + 5 := by
  set m := n - 1
  have hcardH : Nat.card (Multiplicative (ZMod (2 ^ m))) = 2 ^ m := by
    rw [Nat.card_eq_fintype_card, Fintype.card_multiplicative, ZMod.card]
  have hord1 : orderOf (Multiplicative.ofAdd (1 : ZMod 2)) = 2 := by
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    refine orderOf_eq_prime ?_ (by decide)
    rw [sq, ← ofAdd_add, show (1 : ZMod 2) + 1 = 0 from rfl, ofAdd_zero]
  have hcoset : ∀ x : Multiplicative (ZMod (2 ^ m)),
      orderOf (Multiplicative.ofAdd (1 : ZMod 2), x) = if x = 1 then 2 else orderOf x := fun x ↦ by
    rw [Prod.orderOf_mk, hord1]
    split_ifs with hx
    · rw [hx, orderOf_one, Nat.lcm_one_right]
    · exact Nat.lcm_eq_right (two_dvd_orderOf_of_card_two_pow hcardH hx)
  have hsum :
      Monoid.elementOrderSum (Multiplicative (ZMod 2) × Multiplicative (ZMod (2 ^ m))) =
        2 * Nat.cyclicElementOrderSum (2 ^ m) + 1 := by
    rw [Monoid.elementOrderSum_eq_sum, Fintype.sum_prod_type]
    have huniv : (Finset.univ : Finset (Multiplicative (ZMod 2))) =
        {1, Multiplicative.ofAdd 1} := by decide
    rw [huniv, Finset.sum_pair (by decide)]
    have hleft :
        ∑ b : Multiplicative (ZMod (2 ^ m)), orderOf ((1 : Multiplicative (ZMod 2)), b) =
          Nat.cyclicElementOrderSum (2 ^ m) := by
      rw [Nat.cyclicElementOrderSum_def, Monoid.elementOrderSum_eq_sum]
      exact Finset.sum_congr rfl fun b _ ↦ by rw [Prod.orderOf_mk, orderOf_one, Nat.lcm_one_left]
    rw [hleft, Finset.sum_congr rfl fun b _ ↦ hcoset b, sum_orderOf_add_one_zmod_two_pow m]
    ring
  rw [hsum, mul_add, ← mul_assoc, mul_comm 3 2, mul_assoc,
    Nat.prime_two.add_one_mul_cyclicElementOrderSum_pow m]
  have hpow : 2 * 2 ^ (2 * m + 1) = 2 ^ (2 * n) := by
    rw [← pow_succ', show 2 * m + 1 + 1 = 2 * n by omega]
  omega

/-- For every $n \ge 1$,
$\psi'(C_2 \times C_{2^{n - 1}}) = (2^{2 n} + 5) / (2^{2 n + 1} + 1)$. -/
theorem Group.normalizedElementOrderSum_zmod_two_prod_two_pow {n : ℕ} (hn : 1 ≤ n) :
    Group.normalizedElementOrderSum
        (Multiplicative (ZMod 2) × Multiplicative (ZMod (2 ^ (n - 1)))) =
      ((2 : ℚ) ^ (2 * n) + 5) / ((2 : ℚ) ^ (2 * n + 1) + 1) := by
  have hcard :
      Nat.card (Multiplicative (ZMod 2) × Multiplicative (ZMod (2 ^ (n - 1)))) = 2 ^ n := by
    rw [Nat.card_prod, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
      Fintype.card_multiplicative, Fintype.card_multiplicative, ZMod.card, ZMod.card,
      ← pow_succ', Nat.sub_add_cancel hn]
  rw [Group.normalizedElementOrderSum_eq_of_card_eq_two_pow hcard
    (Monoid.three_mul_elementOrderSum_zmod_two_prod_two_pow hn)]
  push_cast; rfl

private lemma addOrderOf_mul_isUnit {R : Type*} [CommRing R] {x u : R} (hu : IsUnit u) :
    addOrderOf (x * u) = addOrderOf x :=
  addOrderOf_eq_addOrderOf_iff.mpr fun m ↦ by rw [← smul_mul_assoc, hu.mul_left_eq_zero]

private lemma orderOf_coset_modularMaximalCyclicGroup_two {k : ℕ} (hk : 1 ≤ k)
    (x : Multiplicative (ZMod (2 ^ (k + 2)))) :
    orderOf (⟨x, Multiplicative.ofAdd (1 : ZMod 2)⟩ : ModularMaximalCyclicGroup 2 k) =
      if x = 1 then 2 else orderOf x := by
  let g : ModularMaximalCyclicGroup 2 k := ⟨x, Multiplicative.ofAdd 1⟩
  have hg_ne : g ≠ 1 := fun h ↦ by
    have hr : Multiplicative.ofAdd (1 : ZMod 2) = 1 := congrArg SemidirectProduct.right h
    exact absurd (Multiplicative.ofAdd.injective hr) (by decide)
  have h2dvd : 2 ∣ orderOf g :=
    two_dvd_orderOf_of_card_two_pow (ModularMaximalCyclicGroup.nat_card 2 k) hg_ne
  have hg_ord : orderOf g = 2 * orderOf (g ^ 2) := by
    rw [orderOf_pow, Nat.gcd_eq_right h2dvd, Nat.mul_div_cancel' h2dvd]
  let i : ZMod (2 ^ (k + 2)) := Multiplicative.toAdd x
  have hg_sq : g ^ 2 = SemidirectProduct.inl (Multiplicative.ofAdd
      (2 * i * (1 + ((1 : ZMod 2).val : ZMod (2 ^ (k + 2))) *
        (2 : ZMod (2 ^ (k + 2))) ^ k))) := by
    simpa only [g, i, ofAdd_toAdd] using ModularMaximalCyclicGroup.sq_mk_two k i 1
  have hu : IsUnit (1 + ((1 : ZMod 2).val : ZMod (2 ^ (k + 2))) *
      (2 : ZMod (2 ^ (k + 2))) ^ k) :=
    ModularMaximalCyclicGroup.isUnit_one_add_val_mul_two_pow (by omega) 1
  have hord_sq : orderOf (g ^ 2) = addOrderOf i / Nat.gcd (addOrderOf i) 2 := by
    rw [hg_sq, orderOf_injective _ SemidirectProduct.inl_injective]
    change addOrderOf (2 * i * _) = _
    rw [addOrderOf_mul_isUnit hu, show (2 : ZMod (2 ^ (k + 2))) * i = 2 • i by
      rw [nsmul_eq_mul, Nat.cast_ofNat], addOrderOf_nsmul]
  have hord_x : orderOf x = addOrderOf i := rfl
  rw [hg_ord, hord_sq, hord_x]
  split_ifs with hx
  · have hi0 : i = 0 := by simp [i, hx]
    rw [hi0, addOrderOf_zero]; norm_num
  · have hcardH : Nat.card (Multiplicative (ZMod (2 ^ (k + 2)))) = 2 ^ (k + 2) := by
      rw [Nat.card_eq_fintype_card, Fintype.card_multiplicative, ZMod.card]
    have h2i : 2 ∣ addOrderOf i := two_dvd_orderOf_of_card_two_pow hcardH hx
    rw [Nat.gcd_eq_right h2i, Nat.mul_div_cancel' h2i]

/-- For every $k \ge 1$, $3 \psi(\mathrm{Mod}_{2, k}) = 2^{2 (k + 3)} + 5$. -/
theorem ModularMaximalCyclicGroup.three_mul_elementOrderSum_two {k : ℕ} (hk : 1 ≤ k) :
    3 * Monoid.elementOrderSum (ModularMaximalCyclicGroup 2 k) = 2 ^ (2 * (k + 3)) + 5 := by
  have hsum : Monoid.elementOrderSum (ModularMaximalCyclicGroup 2 k) =
      2 * Nat.cyclicElementOrderSum (2 ^ (k + 2)) + 1 := by
    rw [elementOrderSum_semidirect_zmod_two, ← Nat.cyclicElementOrderSum_def,
      Finset.sum_congr rfl fun x _ ↦ orderOf_coset_modularMaximalCyclicGroup_two hk x,
      sum_orderOf_add_one_zmod_two_pow (k + 2)]
    ring
  rw [hsum, mul_add, ← mul_assoc, mul_comm 3 2, mul_assoc,
    Nat.prime_two.add_one_mul_cyclicElementOrderSum_pow (k + 2)]
  have hpow : 2 * 2 ^ (2 * (k + 2) + 1) = 2 ^ (2 * (k + 3)) := by
    rw [← pow_succ', show 2 * (k + 2) + 1 + 1 = 2 * (k + 3) by omega]
  omega

/-- For every $k \ge 1$,
$\psi'(\mathrm{Mod}_{2, k}) = (2^{2 (k + 3)} + 5) / (2^{2 (k + 3) + 1} + 1)$. -/
theorem ModularMaximalCyclicGroup.normalizedElementOrderSum_two {k : ℕ} (hk : 1 ≤ k) :
    Group.normalizedElementOrderSum (ModularMaximalCyclicGroup 2 k) =
      ((2 : ℚ) ^ (2 * (k + 3)) + 5) / ((2 : ℚ) ^ (2 * (k + 3) + 1) + 1) := by
  rw [Group.normalizedElementOrderSum_eq_of_card_eq_two_pow
    (ModularMaximalCyclicGroup.nat_card 2 k)
    (ModularMaximalCyclicGroup.three_mul_elementOrderSum_two hk)]
  push_cast; rfl

/-- For every $n \ge 4$,
$3 \psi(M(2^n)) = 2^{2 n} + 5$, where $M(2^n) = \mathrm{Mod}_{2, n - 3}$. -/
theorem ModularMaximalCyclicGroup.three_mul_elementOrderSum_two_sub_three {n : ℕ} (hn : 4 ≤ n) :
    3 * Monoid.elementOrderSum (ModularMaximalCyclicGroup 2 (n - 3)) = 2 ^ (2 * n) + 5 := by
  simpa [show n - 3 + 3 = n by omega] using
    ModularMaximalCyclicGroup.three_mul_elementOrderSum_two (k := n - 3) (by omega)

/-- For every $n \ge 4$,
$\psi'(M(2^n)) = (2^{2 n} + 5) / (2^{2 n + 1} + 1)$, where $M(2^n) = \mathrm{Mod}_{2, n - 3}$. -/
theorem ModularMaximalCyclicGroup.normalizedElementOrderSum_two_sub_three {n : ℕ} (hn : 4 ≤ n) :
    Group.normalizedElementOrderSum (ModularMaximalCyclicGroup 2 (n - 3)) =
      ((2 : ℚ) ^ (2 * n) + 5) / ((2 : ℚ) ^ (2 * n + 1) + 1) := by
  simpa [show n - 3 + 3 = n by omega] using
    ModularMaximalCyclicGroup.normalizedElementOrderSum_two (k := n - 3) (by omega)

private lemma sum_range_two_mul_ite_even (m : ℕ) :
    ∑ j ∈ Finset.range (2 * m), (if Even j then 2 else 4) = 6 * m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show 2 * (m + 1) = 2 * m + 1 + 1 by omega, Finset.sum_range_succ, Finset.sum_range_succ,
      ih, ite_eq_left (even_two_mul m), ite_eq_right (Nat.not_even_iff_odd.mpr ⟨m, rfl⟩)]
    omega

/-- For every $k \in \mathbb{N}$,
$3 \psi(SD_{2^{k + 4}}) = 2^{2 (k + 4) - 1} + 9 \cdot 2^{k + 3} + 1$. -/
theorem SemidihedralGroup.three_mul_elementOrderSum (k : ℕ) :
    3 * Monoid.elementOrderSum (SemidihedralGroup k) =
      2 ^ (2 * (k + 4) - 1) + 9 * 2 ^ (k + 3) + 1 := by
  have hcoset :
      ∑ x : Multiplicative (ZMod (2 ^ (k + 3))),
          orderOf (⟨x, Multiplicative.ofAdd (1 : ZMod 2)⟩ : SemidihedralGroup k) =
        3 * 2 ^ (k + 3) := by
    have hterm : ∀ x : Multiplicative (ZMod (2 ^ (k + 3))),
        orderOf (⟨x, Multiplicative.ofAdd (1 : ZMod 2)⟩ : SemidihedralGroup k) =
          if Even (Multiplicative.toAdd x).val then 2 else 4 := fun x ↦ by
      rcases Nat.even_or_odd (Multiplicative.toAdd x).val with he | ho
      · rw [ite_eq_left he]
        simpa only [ofAdd_toAdd] using SemidihedralGroup.orderOf_coset_of_even k he
      · rw [ite_eq_right (Nat.not_even_iff_odd.mpr ho)]
        simpa only [ofAdd_toAdd] using SemidihedralGroup.orderOf_coset_of_odd k ho
    rw [Finset.sum_congr rfl fun x _ ↦ hterm x]
    let e : Multiplicative (ZMod (2 ^ (k + 3))) ≃ Fin (2 ^ (k + 3)) :=
      { toFun := fun x ↦ ⟨(Multiplicative.toAdd x).val, (Multiplicative.toAdd x).val_lt⟩
        invFun := fun j ↦ Multiplicative.ofAdd (j.val : ZMod (2 ^ (k + 3)))
        left_inv := fun x ↦ by simp
        right_inv := fun j ↦ Fin.ext (by simp [ZMod.val_natCast_of_lt j.isLt]) }
    rw [Fintype.sum_equiv e (fun x ↦ if Even (Multiplicative.toAdd x).val then 2 else 4)
      (fun j : Fin (2 ^ (k + 3)) ↦ if Even j.val then 2 else 4) (fun _ ↦ rfl),
      Fin.sum_univ_eq_sum_range (fun j ↦ if Even j then 2 else 4),
      pow_succ' 2 (k + 2), sum_range_two_mul_ite_even (2 ^ (k + 2))]
    ring
  rw [elementOrderSum_semidirect_zmod_two, ← Nat.cyclicElementOrderSum_def, hcoset, mul_add,
    Nat.prime_two.add_one_mul_cyclicElementOrderSum_pow (k + 3),
    show 2 * (k + 3) + 1 = 2 * (k + 4) - 1 by omega]
  ring

/-- For every $k \in \mathbb{N}$,
$\psi'(SD_{2^{k + 4}}) = (2^{2 (k + 4) - 1} + 9 \cdot 2^{k + 3} + 1) / (2^{2 (k + 4) + 1} + 1)$. -/
theorem SemidihedralGroup.normalizedElementOrderSum (k : ℕ) :
    Group.normalizedElementOrderSum (SemidihedralGroup k) =
      ((2 : ℚ) ^ (2 * (k + 4) - 1) + 9 * (2 : ℚ) ^ (k + 3) + 1) /
        ((2 : ℚ) ^ (2 * (k + 4) + 1) + 1) := by
  rw [Group.normalizedElementOrderSum_eq_of_card_eq_two_pow (SemidihedralGroup.nat_card k)
    (SemidihedralGroup.three_mul_elementOrderSum k)]
  push_cast; rfl

/-- For every $n \ge 4$,
$3 \psi(SD_{2^n}) = 2^{2 n - 1} + 9 \cdot 2^{n - 1} + 1$, where
$SD_{2^n} = \mathrm{SemidihedralGroup}\ (n - 4)$. -/
theorem SemidihedralGroup.three_mul_elementOrderSum_sub_four {n : ℕ} (hn : 4 ≤ n) :
    3 * Monoid.elementOrderSum (SemidihedralGroup (n - 4)) =
      2 ^ (2 * n - 1) + 9 * 2 ^ (n - 1) + 1 := by
  simpa [show n - 4 + 4 = n by omega, show n - 4 + 3 = n - 1 by omega] using
    SemidihedralGroup.three_mul_elementOrderSum (n - 4)

/-- For every $n \ge 4$,
$\psi'(SD_{2^n}) = (2^{2 n - 1} + 9 \cdot 2^{n - 1} + 1) / (2^{2 n + 1} + 1)$, where
$SD_{2^n} = \mathrm{SemidihedralGroup}\ (n - 4)$. -/
theorem SemidihedralGroup.normalizedElementOrderSum_sub_four {n : ℕ} (hn : 4 ≤ n) :
    Group.normalizedElementOrderSum (SemidihedralGroup (n - 4)) =
      ((2 : ℚ) ^ (2 * n - 1) + 9 * (2 : ℚ) ^ (n - 1) + 1) / ((2 : ℚ) ^ (2 * n + 1) + 1) := by
  simpa [show n - 4 + 4 = n by omega, show n - 4 + 3 = n - 1 by omega] using
    SemidihedralGroup.normalizedElementOrderSum (n - 4)

end MaximalCyclicTwoGroups
