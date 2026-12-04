module

public import PaperLib.GroupTheory.PGroup.CyclicMaximal
public import PaperLib.GroupTheory.PGroup.Frattini
public import PaperLib.GroupTheory.SpecificGroups.PrimeCube
public import PaperLib.GroupTheory.Subgroup.Cover.Defs
public import Mathlib.GroupTheory.SemidirectProduct
public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup

import Mathlib.GroupTheory.Nilpotent
import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card
import TauCeti.GroupTheory.SpecificGroups.Dihedral.Basic

/-!
# Odd $p$-Groups with Cyclic Maximal Subgroups and Quaternion Frattini Rigidity

Classifies non-cyclic odd $p$-groups possessing a cyclic maximal subgroup (Burnside--Rozenfeld),
proves cyclically embedded Frattini rigidity characterizing $Q_8$ among finite $p$-groups with
$\Phi(P) \neq 1$ and $|P / \Phi(P)| = p^2$, determines $|\mathrm{Aut}(Q_8)| = 24$ and odd-order
automorphisms of $Q_8$, and gives cover-count witnesses on $\mathrm{Mod}_{3, 0}$, $Q_8$, and
$Q_8 \rtimes \mathbb{Z}/3\mathbb{Z} \cong \mathrm{SL}_2(\mathbb{F}_3)$.

## Main definitions

* `PaperLib.QuaternionGroup.rotThreeAut`, `PaperLib.QuaternionGroup.swapTwoAut`,
  `PaperLib.QuaternionGroup.rotThreeAction`,
  `PaperLib.QuaternionGroup.semidirectRotThreeActionMulEquivSL2ZModThree`.

## Main results

* `PaperLib.IsPGroup.nonempty_mulEquiv_of_card_prime_pow_of_index_eq_prime_of_odd`,
  `PaperLib.IsPGroup.card_prime_pow_not_isCyclic_exists_index_prime_iff_of_odd`: Burnside--Rozenfeld
  classification of non-cyclic odd $p$-groups with a cyclic subgroup of index $p$.
* `PaperLib.QuaternionGroup.frattini_two`,
  `PaperLib.QuaternionGroup.frattini_two_isCyclicallyEmbedded`,
  `PaperLib.IsPGroup.frattini_isCyclicallyEmbedded_iff_quaternionGroup_two`: Frattini rigidity
  characterizing `QuaternionGroup 2` among finite $p$-groups with $|P / \Phi(P)| = p^2$.
* `PaperLib.QuaternionGroup.natCard_mulAut_two`,
  `PaperLib.QuaternionGroup.orderOf_eq_one_or_three_of_odd_mulAut_two`,
  `PaperLib.QuaternionGroup.orderOf_eq_three_iff_nontrivial_fixedPoints_quotient_frattini`,
  `PaperLib.QuaternionGroup.map_cyclicMaximal_ne_self_of_orderOf_eq_three`: odd-order
  automorphism rigidity of $Q_8$.
* `PaperLib.ModularMaximalCyclicGroup.not_frattini_isCyclicallyEmbedded_three_zero`,
  `PaperLib.Group.irredundantSubgroupCoverCount_modularMaximalCyclicGroup_three_zero`,
  `PaperLib.QuaternionGroup.irredundantSubgroupCoverCount_two`,
  `PaperLib.Group.irredundantSubgroupCoverCount_semidirect_rotThreeAction`,
  `PaperLib.Group.irredundantSubgroupCoverCount_sl_two_zmod_three`: sharpness and cover counts.

## References

* D. Gorenstein, *Finite Groups*, 2nd ed., AMS Chelsea Publishing, Vol. 301, 2007.
* D. J. S. Robinson, *A Course in the Theory of Groups*, Springer, 1982.
* M. J. Tomkinson, *Groups as the union of proper subgroups*, Math. Scand. 81 (1997), 191--198.
-/

public section

open Subgroup
open scoped commutatorElement

private lemma card_lt_of_lt_subgroup {G : Type*} [Group G] [Finite G] {H K : Subgroup G}
    (h : H < K) : Nat.card H < Nat.card K := by
  classical
  have : Fintype G := Fintype.ofFinite G; rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  exact Set.card_lt_card (SetLike.coe_ssubset_coe.mpr h)
private lemma card_lt_of_lt_top {G : Type*} [Group G] [Finite G] {H : Subgroup G} {n : ℕ}
    (h : H < ⊤) (hn : Nat.card G = n) : Nat.card H < n :=
  hn ▸ Subgroup.card_top (G := G) ▸ card_lt_of_lt_subgroup h
private lemma card_dvd_of_card_eq {G : Type*} [Group G] {H : Subgroup G} {n : ℕ}
    (hn : Nat.card G = n) : Nat.card H ∣ n := hn ▸ H.card_subgroup_dvd_card
private lemma not_isCyclic_card_ne_one_and_prime {G : Type*} [Group G] [Finite G]
    (hnc : ¬ IsCyclic G) {p : ℕ} (hp : p.Prime) : Nat.card G ≠ 1 ∧ Nat.card G ≠ p :=
  ⟨fun h1 ↦ hnc (@isCyclic_of_subsingleton _ _ (Finite.card_le_one_iff_subsingleton.mp h1.le)),
   fun hp' ↦ have : Fact p.Prime := ⟨hp⟩; hnc (isCyclic_of_prime_card hp')⟩
private lemma orderOf_eq_four_of_pow_four {G : Type*} [Group G] {g : G}
    (h4 : g ^ 4 = 1) (h2 : g ^ 2 ≠ 1) : orderOf g = 4 :=
  orderOf_eq_of_pow_and_pow_div_prime h4 fun p hp hdvd ↦ by
    rcases (Nat.dvd_prime Nat.prime_two).mp
      (hp.dvd_of_dvd_pow (hdvd.trans (by decide : 4 ∣ 2 ^ 2))) with rfl | rfl
    · exact absurd rfl hp.ne_one
    · exact h2
private lemma exists_zpowers_eq_of_isCyclic {G : Type*} [Group G] {A : Subgroup G} [IsCyclic A] :
    ∃ a : G, A = Subgroup.zpowers a := by
  obtain ⟨⟨a, ha⟩, hgen⟩ := isCyclic_iff_exists_zpowers_eq_top.mp (inferInstance : IsCyclic A)
  refine ⟨a, ext fun g ↦ ⟨fun hg ↦ ?_, fun hg ↦ zpowers_le.mpr ha hg⟩⟩
  obtain ⟨k, hk⟩ := mem_zpowers_iff.mp (hgen.symm ▸ mem_top (⟨g, hg⟩ : A))
  exact mem_zpowers_iff.mpr ⟨k, congrArg Subtype.val hk⟩
/-! ### 1. Burnside--Rozenfeld Classification of Odd $p$-Groups with a Cyclic Maximal Subgroup -/
namespace PaperLib.IsPGroup
section OddHelpers
private lemma prime_dvd_choose_two {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) : p ∣ p.choose 2 := by
  rw [Nat.choose_two_right,
    Nat.mul_div_assoc _ (Nat.Odd.sub_odd (hp.odd_of_ne_two hp2) odd_one).two_dvd]
  exact dvd_mul_right p _
private lemma two_le_of_card_prime_pow_not_isCyclic {G : Type*} [Group G] {p n : ℕ}
    (hp : p.Prime) (hcard : Nat.card G = p ^ n) (hnc : ¬ IsCyclic G) : 2 ≤ n := by
  have : Finite G := Nat.finite_of_card_ne_zero (by rw [hcard]; exact pow_ne_zero _ hp.ne_zero)
  have ⟨h1, hp'⟩ := not_isCyclic_card_ne_one_and_prime hnc hp
  by_contra hlt; have hle : n ≤ 1 := by omega
  interval_cases n <;> simp_all
private lemma int_isCoprime_of_not_dvd {p : ℕ} (hp : p.Prime) {c : ℤ}
    (hc : ¬ ((p : ℤ) ∣ c)) : IsCoprime c (p : ℤ) := by
  rw [Int.isCoprime_iff_gcd_eq_one, Int.gcd_comm]
  exact hp.coprime_iff_not_dvd.mpr fun h ↦ hc (Int.natCast_dvd.mpr h)
private lemma exists_pow_mul_not_dvd {p : ℕ} (hp : p.Prime) :
    ∀ {a : ℤ}, a ≠ 0 → ∃ (r : ℕ) (c : ℤ), ¬ ((p : ℤ) ∣ c) ∧ a = c * (p : ℤ) ^ r := fun ha ↦ by
  suffices h : ∀ m : ℕ, ∀ x : ℤ, x.natAbs = m → x ≠ 0 →
      ∃ r c, ¬ ((p : ℤ) ∣ c) ∧ x = c * (p : ℤ) ^ r from h _ _ rfl ha
  intro m; induction m using Nat.strong_induction_on with | ind m ih =>
    intro x hxm hx0; by_cases hdvd : (p : ℤ) ∣ x
    · obtain ⟨y, rfl⟩ := hdvd; have hy0 : y ≠ 0 := right_ne_zero_of_mul hx0
      obtain ⟨r, c, hc, rfl⟩ := ih y.natAbs (by
        rw [← hxm, Int.natAbs_mul, Int.natAbs_natCast]
        exact lt_mul_of_one_lt_left (Int.natAbs_pos.mpr hy0) hp.one_lt) y rfl hy0
      exact ⟨r + 1, c, hc, by rw [pow_succ']; ring⟩
    · exact ⟨0, x, hdvd, by simp⟩
private lemma zmod_pow_prime_eq_one_of_odd {p k : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    {u : ZMod (p ^ (k + 2))} (hu : u ^ p = 1) (hu1 : u ≠ 1) :
    ∃ c : ℤ, ¬ ((p : ℤ) ∣ c) ∧
      u = 1 + (c : ZMod (p ^ (k + 2))) * (p : ZMod (p ^ (k + 2))) ^ (k + 1) := by
  have : Fact p.Prime := ⟨hp⟩; obtain ⟨z, rfl⟩ := ZMod.intCast_surjective u
  have hdvd_pow : ((p ^ (k + 2) : ℕ) : ℤ) ∣ z ^ p - 1 := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; push_cast; rw [hu, sub_self]
  have hdvd_p1 : (p : ℤ) ∣ z - 1 := by
    have hz : (z : ZMod p) ^ p = 1 := sub_eq_zero.mp <| by
      simpa using (ZMod.intCast_zmod_eq_zero_iff_dvd (z ^ p - 1) p).mpr
        (dvd_trans (by exact_mod_cast dvd_pow_self p (by omega : k + 2 ≠ 0)) hdvd_pow)
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
      (by push_cast; exact sub_eq_zero.mpr (ZMod.pow_card (z : ZMod p) ▸ hz))
  have hndvd_m : ¬ (((p ^ (k + 2) : ℕ) : ℤ) ∣ z - 1) := fun h ↦ hu1 <| sub_eq_zero.mp <| by
    simpa using (ZMod.intCast_zmod_eq_zero_iff_dvd (z - 1) (p ^ (k + 2))).mpr h
  obtain ⟨r, c, hc_ndvd, hcr⟩ :=
    exists_pow_mul_not_dvd hp fun (h : z - 1 = 0) ↦ hndvd_m (h ▸ dvd_zero _)
  have hr1 : 1 ≤ r := Nat.pos_of_ne_zero fun h0 ↦
    hc_ndvd (by rw [h0, pow_zero, mul_one] at hcr; exact hcr ▸ hdvd_p1)
  have hr_lt : r < k + 2 := lt_of_not_ge fun hge ↦ by
    obtain ⟨t, ht⟩ := Nat.pow_dvd_pow p (by omega : k + 2 ≤ r)
    have ht' : (p : ℤ) ^ r = (p : ℤ) ^ (k + 2) * t := by exact_mod_cast ht
    exact hndvd_m (by rw [hcr]; exact ⟨c * t, by push_cast; linear_combination c * ht'⟩)
  have hbinom : (p : ℤ) ^ (r + 2) ∣ z ^ p - (1 + c * (p : ℤ) ^ (r + 1)) := by
    rw [show z = 1 + c * (p : ℤ) ^ r by linarith, add_comm 1, add_pow, Finset.range_eq_Ico,
      ← Finset.sum_Ico_consecutive _ (Nat.zero_le 2) (by have := hp.two_le; omega),
      show Finset.Ico 0 2 = {0, 1} by decide, Finset.sum_pair (by decide)]
    simp only [pow_zero, pow_one, one_pow, mul_one, Nat.choose_zero_right, Nat.choose_one_right,
      Nat.cast_one]
    rw [show 1 + c * (p : ℤ) ^ r * p = 1 + c * (p : ℤ) ^ (r + 1) by rw [pow_succ']; ring,
      add_sub_cancel_left]
    refine Finset.dvd_sum fun j hj ↦ ?_; rw [mul_pow, ← pow_mul]
    rcases eq_or_lt_of_le (Finset.mem_Ico.mp hj).1 with rfl | hj3
    · obtain ⟨q, hq⟩ := prime_dvd_choose_two hp hp2
      rw [show r + 2 = (r + 1) + 1 by omega, pow_add, pow_one, mul_assoc (c ^ 2)]
      exact dvd_mul_of_dvd_right (mul_dvd_mul (pow_dvd_pow (p : ℤ) (by omega))
        ⟨q, by exact_mod_cast hq⟩) _
    · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (pow_dvd_pow _
        (by have : 3 * r ≤ j * r := Nat.mul_le_mul_right r (by omega); nlinarith)) _) _
  have hr_eq : r = k + 1 := by
    by_contra hne
    have hdvd_term := (by ring : (z ^ p - 1) - (z ^ p - (1 + c * (p : ℤ) ^ (r + 1))) =
        c * (p : ℤ) ^ (r + 1)) ▸
      dvd_sub (dvd_trans (pow_dvd_pow (p : ℤ) (by omega : r + 2 ≤ k + 2))
        (Nat.cast_pow (α := ℤ) p (k + 2) ▸ hdvd_pow)) hbinom
    rw [show (p : ℤ) ^ (r + 2) = (p : ℤ) ^ (r + 1) * (p : ℤ) by rw [pow_succ], mul_comm c _,
      mul_dvd_mul_iff_left (pow_ne_zero _ (by exact_mod_cast hp.ne_zero))] at hdvd_term
    exact hc_ndvd hdvd_term
  exact ⟨c, hc_ndvd, by
    rw [show z = 1 + c * (p : ℤ) ^ (k + 1) by rw [hr_eq] at hcr; linarith]; push_cast; rfl⟩
private lemma mul_pow_eq_of_conj_central {G : Type*} [Group G] {a b u : G}
    (hconj : b * a = a * b * u) (hu : ∀ g : G, Commute u g) (n : ℕ) :
    (a * b) ^ n = a ^ n * b ^ n * u ^ n.choose 2 := by
  have hpow : ∀ k : ℕ, b ^ k * a = a * b ^ k * u ^ k := fun k ↦ by
    induction k with | zero => simp | succ k ih =>
      rw [pow_succ b k, mul_assoc (b ^ k), hconj]; simp only [mul_assoc]
      rw [← mul_assoc (b ^ k), ih, pow_succ u k]; simp only [mul_assoc]
      rw [← mul_assoc (u ^ k) b, ((hu b).pow_left k).eq]; simp only [mul_assoc]
  induction n with | zero => simp | succ n ih =>
    rw [pow_succ, ih, mul_assoc (a ^ n * b ^ n), ((hu (a * b)).pow_left _).eq,
      ← mul_assoc (a ^ n * b ^ n), ← mul_assoc (a ^ n * b ^ n) a b, mul_assoc (a ^ n) (b ^ n) a,
      hpow, pow_succ a, pow_succ b, Nat.choose_succ_succ' n 1, Nat.choose_one_right]
    simp only [mul_assoc]; rw [← mul_assoc (u ^ n) b, ((hu b).pow_left n).eq]
    simp only [mul_assoc, ← pow_add, add_comm n (n.choose 2)]
private lemma zmod_pow_mod {G : Type*} [Group G] {x : G} {m : ℕ} (hx : x ^ m = 1) (t : ℕ) :
    x ^ (t % m) = x ^ t := by
  conv_rhs => rw [← Nat.div_add_mod t m, pow_add, pow_mul, hx, one_pow, one_mul]
private lemma zmod_pow_val_add {G : Type*} [Group G] {x : G} {m : ℕ} [NeZero m]
    (hx : x ^ m = 1) (a b : ZMod m) : x ^ (a + b).val = x ^ a.val * x ^ b.val := by
  rw [ZMod.val_add, zmod_pow_mod hx, pow_add]
private lemma eq_zero_of_pow_mem_zpowers {G : Type*} [Group G] {p : ℕ} (hp : p.Prime)
    {a b : G} (hb_pow : b ^ p = 1) (hb_not : b ∉ Subgroup.zpowers a) {i : ℕ} (hi_lt : i < p)
    (hbi : b ^ i ∈ Subgroup.zpowers a) : i = 0 := by
  by_contra hne; obtain ⟨c, d, hcd⟩ := int_isCoprime_of_not_dvd hp fun h ↦
    Nat.not_dvd_of_pos_of_lt (Nat.pos_of_ne_zero hne) hi_lt (Int.natCast_dvd_natCast.mp h)
  have hpow_b : b = (b ^ i) ^ c * (b ^ p) ^ d := by
    rw [← zpow_natCast b i, ← zpow_natCast b p, ← zpow_mul, ← zpow_mul, ← zpow_add,
      mul_comm (i : ℤ) c, mul_comm (p : ℤ) d, hcd, zpow_one]
  rw [hpow_b, hb_pow, one_zpow, mul_one] at hb_not; exact hb_not (zpow_mem hbi c)
private lemma mulEquiv_of_injective_of_card_eq {A B : Type*} [Group A] [Group B] (f : A →* B)
    (hinj : Function.Injective f) (hcard : Nat.card A = Nat.card B) (hpos : Nat.card B ≠ 0) :
    Nonempty (B ≃* A) := by
  have : Finite A := Nat.finite_of_card_ne_zero (hcard.symm ▸ hpos)
  have : Finite B := Nat.finite_of_card_ne_zero hpos
  let _ := Fintype.ofFinite A; let _ := Fintype.ofFinite B
  exact ⟨(MulEquiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr
    ⟨hinj, by simpa [Nat.card_eq_fintype_card] using hcard⟩)).symm⟩
private lemma conj_pow_modular_k {G : Type*} [Group G] {p k : ℕ} {a b : G}
    (ha : a ^ (p ^ (k + 2)) = 1) (hba : b * a * b⁻¹ = a ^ (1 + p ^ (k + 1))) :
    ∀ j : ℕ, b ^ j * a * (b ^ j)⁻¹ = a ^ (1 + j * p ^ (k + 1)) := fun j ↦ by
  induction j with | zero => simp | succ j ih =>
    have hpow : a ^ (p ^ (k + 1) * p ^ (k + 1) * j) = 1 := by
      obtain ⟨q, hq⟩ := dvd_mul_of_dvd_left (by rw [← pow_add]; exact pow_dvd_pow p (by omega) :
        p ^ (k + 2) ∣ p ^ (k + 1) * p ^ (k + 1)) j
      rw [hq, pow_mul, ha, one_pow]
    calc b ^ (j + 1) * a * (b ^ (j + 1))⁻¹
        = b * (b ^ j * a * (b ^ j)⁻¹) * b⁻¹ := by rw [pow_succ', mul_inv_rev]; group
      _ = (b * a * b⁻¹) ^ (1 + j * p ^ (k + 1)) := by rw [ih, ← conj_pow]
      _ = a ^ (1 + (j + 1) * p ^ (k + 1) + p ^ (k + 1) * p ^ (k + 1) * j) := by
            rw [hba, ← pow_mul]; congr 1; ring
      _ = a ^ (1 + (j + 1) * p ^ (k + 1)) := by rw [pow_add, hpow, mul_one]

private lemma nonempty_mulEquiv_prod_of_prime {G : Type*} [Group G] {p n : ℕ}
    (hp : p.Prime) (hn2 : 2 ≤ n) (hcard : Nat.card G = p ^ n) {a b : G}
    (hord : orderOf a = p ^ (n - 1)) (hb_pow : b ^ p = 1) (hb_notMem : b ∉ Subgroup.zpowers a)
    (hcomm : b * a = a * b) :
    Nonempty (G ≃* Multiplicative (ZMod p) × Multiplicative (ZMod (p ^ (n - 1)))) := by
  have : NeZero p := ⟨hp.ne_zero⟩; have : NeZero (p ^ (n - 1)) := ⟨pow_ne_zero _ hp.ne_zero⟩
  have ha_pow : a ^ (p ^ (n - 1)) = 1 := hord ▸ pow_orderOf_eq_one a
  let φ : Multiplicative (ZMod p) × Multiplicative (ZMod (p ^ (n - 1))) →* G :=
    { toFun := fun q ↦ b ^ (Multiplicative.toAdd q.1).val * a ^ (Multiplicative.toAdd q.2).val
      map_one' := by simp
      map_mul' := fun q₁ q₂ ↦ by
        simp only [Prod.fst_mul, Prod.snd_mul, toAdd_mul,
          zmod_pow_val_add hb_pow, zmod_pow_val_add ha_pow]
        have hc := ((Commute.pow_left (show Commute b a from hcomm)
          (Multiplicative.toAdd q₂.1).val).pow_right (Multiplicative.toAdd q₁.2).val).eq
        rw [mul_assoc (b ^ _), ← mul_assoc (b ^ _) (a ^ _), hc, mul_assoc (a ^ _), ← mul_assoc] }
  refine mulEquiv_of_injective_of_card_eq φ ((injective_iff_map_eq_one φ).mpr fun ⟨x, y⟩ hxy ↦ ?_)
    (by rw [Nat.card_prod, Nat.card_congr Multiplicative.toAdd, Nat.card_congr Multiplicative.toAdd,
      Nat.card_zmod, Nat.card_zmod, hcard, ← pow_succ']; congr 1; omega)
    (by rw [hcard]; exact pow_ne_zero _ hp.ne_zero)
  change b ^ (Multiplicative.toAdd x).val * a ^ (Multiplicative.toAdd y).val = 1 at hxy
  have hi0 := eq_zero_of_pow_mem_zpowers hp hb_pow hb_notMem (Multiplicative.toAdd x).val_lt <|
    mem_zpowers_iff.mpr ⟨-((Multiplicative.toAdd y).val : ℤ),
      by rw [zpow_neg, zpow_natCast]; exact (eq_inv_of_mul_eq_one_left hxy).symm⟩
  have hj0 := Nat.eq_zero_of_dvd_of_lt
    (by simpa [hord] using orderOf_dvd_of_pow_eq_one (x := a) (by simpa [hi0] using hxy))
    (Multiplicative.toAdd y).val_lt
  exact Prod.ext (Multiplicative.toAdd.injective ((ZMod.val_eq_zero _).mp hi0))
    (Multiplicative.toAdd.injective ((ZMod.val_eq_zero _).mp hj0))

private lemma nonempty_mulEquiv_modular_of_prime_add {G : Type*} [Group G] {p k : ℕ}
    (hp : p.Prime) (hcard : Nat.card G = p ^ (k + 3)) {a b : G}
    (hord : orderOf a = p ^ (k + 2)) (hb_pow : b ^ p = 1) (hb_notMem : b ∉ Subgroup.zpowers a)
    (hba : b * a * b⁻¹ = a ^ (1 + p ^ (k + 1))) :
    Nonempty (G ≃* ModularMaximalCyclicGroup p k) := by
  have : NeZero p := ⟨hp.ne_zero⟩; have : NeZero (p ^ (k + 2)) := ⟨pow_ne_zero _ hp.ne_zero⟩
  have ha_pow : a ^ (p ^ (k + 2)) = 1 := hord ▸ pow_orderOf_eq_one a
  let φ : ModularMaximalCyclicGroup p k →* G :=
    SemidirectProduct.lift
      { toFun := fun x ↦ a ^ (Multiplicative.toAdd x).val, map_one' := by simp
        map_mul' := fun x₁ x₂ ↦ zmod_pow_val_add ha_pow _ _ }
      { toFun := fun y ↦ b ^ (Multiplicative.toAdd y).val, map_one' := by simp
        map_mul' := fun y₁ y₂ ↦ zmod_pow_val_add hb_pow _ _ }
      fun y ↦ MonoidHom.ext fun x ↦ by
        simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulAut.conj_apply,
          MonoidHom.coe_mk, OneHom.coe_mk, SplitMetacyclicGroup.action_apply_toAdd,
          ZMod.cast_eq_val, zpow_natCast, ModularMaximalCyclicGroup.val_scaleUnit_pow]
        have hmul : (1 + ((Multiplicative.toAdd y).val : ZMod (p ^ (k + 2))) *
              (p : ZMod (p ^ (k + 2))) ^ (k + 1)) * Multiplicative.toAdd x =
            (((1 + (Multiplicative.toAdd y).val * p ^ (k + 1)) *
              (Multiplicative.toAdd x).val : ℕ) : ZMod (p ^ (k + 2))) := by
          push_cast; rw [ZMod.natCast_zmod_val]
        rw [hmul, ZMod.val_natCast, zmod_pow_mod ha_pow, ← conj_pow,
          conj_pow_modular_k ha_pow hba, ← pow_mul]
  refine mulEquiv_of_injective_of_card_eq φ ((injective_iff_map_eq_one φ).mpr fun g hg ↦ ?_)
    (by rw [ModularMaximalCyclicGroup.nat_card, hcard])
    (by rw [hcard]; exact pow_ne_zero _ hp.ne_zero)
  change a ^ (Multiplicative.toAdd g.left).val * b ^ (Multiplicative.toAdd g.right).val = 1 at hg
  have hj0 := eq_zero_of_pow_mem_zpowers hp hb_pow hb_notMem (Multiplicative.toAdd g.right).val_lt
    (mem_zpowers_iff.mpr ⟨-((Multiplicative.toAdd g.left).val : ℤ),
      by rw [zpow_neg, zpow_natCast]; exact (eq_inv_of_mul_eq_one_right hg).symm⟩)
  have hi0 := Nat.eq_zero_of_dvd_of_lt
    (by simpa [hord] using orderOf_dvd_of_pow_eq_one (x := a) (by simpa [hj0] using hg))
    (Multiplicative.toAdd g.left).val_lt
  exact SemidirectProduct.ext (Multiplicative.toAdd.injective ((ZMod.val_eq_zero _).mp hi0))
    (Multiplicative.toAdd.injective ((ZMod.val_eq_zero _).mp hj0))

private lemma index_fst_ker (p m : ℕ) :
    (MonoidHom.fst (Multiplicative (ZMod p)) (Multiplicative (ZMod m))).ker.index = p := by
  rw [Subgroup.index_eq_card, Nat.card_congr (QuotientGroup.quotientKerEquivOfRightInverse
    (MonoidHom.fst (Multiplicative (ZMod p)) (Multiplicative (ZMod m))) (fun x ↦ (x, 1))
    fun _ ↦ rfl).toEquiv, Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]

end OddHelpers

/-- **Burnside--Rozenfeld classification of cyclic-maximal odd $p$-groups**: every non-cyclic
group $G$ of order $p^n$ ($p$ an odd prime) admitting a cyclic subgroup $A \le G$ of index $p$ is
isomorphic either to $(\mathbb{Z}/p\mathbb{Z}) \times (\mathbb{Z}/p^{n-1}\mathbb{Z})$ or to
`ModularMaximalCyclicGroup p (n - 3)` with $3 \le n$. -/
theorem nonempty_mulEquiv_of_card_prime_pow_of_index_eq_prime_of_odd
    {G : Type*} [Group G] {p n : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hcard : Nat.card G = p ^ n) (hnc : ¬ IsCyclic G) {A : Subgroup G} [IsCyclic A]
    (hA : A.index = p) :
    Nonempty (G ≃* Multiplicative (ZMod p) × Multiplicative (ZMod (p ^ (n - 1)))) ∨
      (3 ≤ n ∧ Nonempty (G ≃* ModularMaximalCyclicGroup p (n - 3))) := by
  have hn2 : 2 ≤ n := two_le_of_card_prime_pow_not_isCyclic hp hcard hnc
  have : Fact p.Prime := ⟨hp⟩; have hG : _root_.IsPGroup p G := _root_.IsPGroup.of_card hcard
  have : Finite G := Nat.finite_of_card_ne_zero (by rw [hcard]; exact pow_ne_zero _ hp.ne_zero)
  have : _root_.Group.IsNilpotent G := hG.isNilpotent
  have hAcoat : IsCoatom A := Subgroup.isCoatom_of_index_prime (hA ▸ hp)
  have : A.Normal := (hG.normal_and_index_eq_prime_of_isCoatom hAcoat).1
  have hcardA : Nat.card A = p ^ (n - 1) := Nat.mul_right_cancel hp.pos <| by
    have hm := A.card_mul_index
    rwa [hA, hcard, show p ^ n = p ^ (n - 1) * p by rw [← pow_succ]; congr 1; omega] at hm
  obtain ⟨a, hA_eq⟩ := exists_zpowers_eq_of_isCyclic (A := A)
  have hord : orderOf a = p ^ (n - 1) := by rw [← Nat.card_zpowers, ← hA_eq, hcardA]
  obtain ⟨x, hx_notA⟩ : ∃ x : G, x ∉ A := by
    by_contra! hall; rw [show A = ⊤ from eq_top_iff.mpr fun g _ ↦ hall g, index_top] at hA
    exact hp.ne_one hA.symm
  have hnotMem_mul : ∀ t : ℤ, x * a ^ t ∉ Subgroup.zpowers a := fun t h ↦ (hA_eq ▸ hx_notA) <| by
    simpa [mul_assoc, ← zpow_add] using mul_mem h (zpow_mem (mem_zpowers a) (-t))
  have hgen : Subgroup.closure ({a, x} : Set G) = ⊤ := hAcoat.2 _ <| lt_of_le_of_ne
    (hA_eq ▸ zpowers_le.mpr (subset_closure (by simp)))
    fun h ↦ hx_notA (h ▸ subset_closure (by simp))
  have hx_pow_mem : x ^ p ∈ Subgroup.zpowers a := by
    rw [← hA_eq, ← QuotientGroup.eq_one_iff, QuotientGroup.mk_pow]
    have : Fintype (G ⧸ A) := Fintype.ofFinite _
    simpa [← Nat.card_eq_fintype_card, ← Subgroup.index_eq_card, hA] using
      pow_card_eq_one (x := (QuotientGroup.mk x : G ⧸ A))
  obtain ⟨m, hm⟩ := mem_zpowers_iff.mp hx_pow_mem
  have hpdvd_m : (p : ℤ) ∣ m := Classical.byContradiction fun hndvd ↦ by
    obtain ⟨c, d, hcd⟩ :=
      ((int_isCoprime_of_not_dvd hp hndvd).pow_right : IsCoprime m ((p : ℤ) ^ (n - 1)))
    have ha_xp : (x ^ p) ^ c = a := by
      rw [← hm, ← zpow_mul, mul_comm m c, show c * m = 1 - d * (p : ℤ) ^ (n - 1) by linarith,
        zpow_sub, zpow_one, mul_comm d _, zpow_mul, ← Nat.cast_pow, zpow_natCast, ← hord,
        pow_orderOf_eq_one, one_zpow, inv_one, mul_one]
    exact hnc (isCyclic_iff_exists_zpowers_eq_top.mpr ⟨x, top_le_iff.mp <| by
      rw [← hgen, closure_le]; rintro z (rfl | rfl)
      · exact ha_xp ▸ zpow_mem (pow_mem (mem_zpowers _) p) c
      · exact mem_zpowers _⟩)
  obtain ⟨s, rfl⟩ := hpdvd_m
  obtain ⟨u₀, hu₀⟩ := mem_zpowers_iff.mp
    (hA_eq ▸ (inferInstance : A.Normal).conj_mem a (hA_eq ▸ mem_zpowers a) x)
  let u : ZMod (p ^ (n - 1)) := u₀
  have hu_pow : u ^ p = 1 := by
    have hcp : ∀ j : ℕ, (MulAut.conj x ^ j) a = a ^ (u₀ ^ j) := fun j ↦ by
      induction j with | zero => simp | succ j ih =>
        rw [pow_succ', MulAut.mul_apply, ih, map_zpow, MulAut.conj_apply, ← hu₀, ← zpow_mul,
          pow_succ', mul_comm u₀ _]
    have hmod : a ^ (u₀ ^ p) = a ^ (1 : ℤ) :=
      (hcp p).symm.trans (by rw [← map_pow, MulAut.conj_apply, ← hm]; group)
    rw [zpow_eq_zpow_iff_modEq, hord, ← ZMod.intCast_eq_intCast_iff] at hmod
    simpa only [u, Int.cast_pow, Int.cast_one] using hmod
  by_cases hu1 : u = 1
  · have hx_comm : x * a = a * x := mul_inv_eq_iff_eq_mul.mp <| hu₀.symm.trans <| by
      conv_rhs => rw [← zpow_one a]
      rw [zpow_eq_zpow_iff_modEq, hord, ← ZMod.intCast_eq_intCast_iff]; simpa [u] using hu1
    refine Or.inl (nonempty_mulEquiv_prod_of_prime hp hn2 hcard hord ?_ (hnotMem_mul (-s))
      (by rw [mul_assoc, (Commute.zpow_right (Commute.refl a) (-s)).eq.symm, ← mul_assoc,
        hx_comm, mul_assoc]))
    rw [(Commute.zpow_right hx_comm (-s)).mul_pow, ← hm, ← zpow_natCast (a ^ (-s)) p, ← zpow_mul,
      ← zpow_add, show (p : ℤ) * s + -s * (p : ℤ) = 0 by ring, zpow_zero]
  · have hn3 : 3 ≤ n := Classical.byContradiction fun hlt3 ↦ by
      have hn1 : n - 1 = 1 := by omega
      revert u hu_pow hu1; rw [hn1, pow_one]; intro u hu_pow hu1
      exact hu1 ((ZMod.pow_card u).symm.trans hu_pow)
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 3 := ⟨n - 3, by omega⟩
    have hord' : orderOf a = p ^ (k + 2) := hord
    obtain ⟨c, hc_ndvd, hcu⟩ :=
      zmod_pow_prime_eq_one_of_odd hp hp2 (hu_pow : (u : ZMod (p ^ (k + 2))) ^ p = 1) hu1
    have hx_conj : x * a * x⁻¹ = a ^ (1 + c * (p : ℤ) ^ (k + 1)) := by
      rw [← hu₀, zpow_eq_zpow_iff_modEq, hord', ← ZMod.intCast_eq_intCast_iff]; simpa [u] using hcu
    have hxa_p : x * a ^ p * x⁻¹ = a ^ p := by
      rw [← conj_pow, hx_conj, ← zpow_natCast, ← zpow_mul, show (1 + c * (p : ℤ) ^ (k + 1)) * p =
          p + (p : ℤ) ^ (k + 2) * c by rw [pow_succ]; ring, zpow_add, zpow_mul, ← Nat.cast_pow,
        zpow_natCast, zpow_natCast, ← hord', pow_orderOf_eq_one, one_zpow, mul_one]
    have hcenter_ap : a ^ p ∈ Subgroup.center G := mem_center_iff.mpr fun g ↦ by
      suffices Commute g (a ^ p) from this.eq
      induction (hgen ▸ mem_top g : g ∈ closure ({a, x} : Set G)) using closure_induction with
      | mem _ hz => rcases hz with rfl | rfl <;>
          [exact Commute.pow_right rfl p; exact mul_inv_eq_iff_eq_mul.mp hxa_p]
      | one => exact Commute.one_left _
      | mul _ _ _ _ ih1 ih2 => exact ih1.mul_left ih2
      | inv _ _ ih => exact ih.inv_left
    let w : G := a ^ (p ^ (k + 1))
    have hw_cent : w ∈ center G :=
      (by dsimp only [w]; rw [pow_succ', pow_mul] : w = (a ^ p) ^ p ^ k) ▸ pow_mem hcenter_ap _
    have hw_pow : w ^ p = 1 := by rw [← pow_mul, ← pow_succ, ← hord', pow_orderOf_eq_one]
    let y : G := x * a ^ (-s)
    have hy_pow : y ^ p = 1 := by
      let u₁ : G := w ^ (s * c)
      have hu₁_cent : ∀ g : G, Commute u₁ g := fun g ↦
        (mem_center_iff.mp (zpow_mem hw_cent _) g).symm
      have hconj_z : x * a ^ (-s) * x⁻¹ = a ^ (-s) * u₁⁻¹ := by
        rw [← conj_zpow, hx_conj, ← zpow_mul, show (1 + c * (p : ℤ) ^ (k + 1)) * -s =
          -s + (p : ℤ) ^ (k + 1) * (-(s * c)) by ring, zpow_add, zpow_mul, ← Nat.cast_pow,
          zpow_natCast, zpow_neg (a ^ p ^ (k + 1))]
      have hzx : a ^ (-s) * x = x * a ^ (-s) * u₁ := by
        rw [show a ^ (-s) * x = (a ^ (-s) * u₁⁻¹) * (u₁ * x) by group, ← hconj_z,
          (hu₁_cent x).eq]; group
      obtain ⟨q, hq⟩ := prime_dvd_choose_two hp hp2
      have hu₁_pow : u₁ ^ p = 1 := by
        rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, hw_pow, one_zpow]
      change (x * a ^ (-s)) ^ p = 1
      rw [mul_pow_eq_of_conj_central hzx hu₁_cent p, hq, pow_mul, hu₁_pow, one_pow, mul_one,
        ← hm, ← zpow_natCast (a ^ (-s)) p, ← zpow_mul, ← zpow_add,
        show (p : ℤ) * s + -s * (p : ℤ) = 0 by ring, zpow_zero]
    have hy_conj : y * a * y⁻¹ = a ^ (1 + c * (p : ℤ) ^ (k + 1)) := by
      rw [show y * a * y⁻¹ = x * (a ^ (-s) * a * (a ^ (-s))⁻¹) * x⁻¹ by dsimp only [y]; group,
        (Commute.zpow_left rfl (-s)).eq, mul_inv_cancel_right, hx_conj]
    have hc_ne0 : (c : ZMod p) ≠ 0 := fun h0 ↦
      hc_ndvd ((ZMod.intCast_zmod_eq_zero_iff_dvd c p).mp h0)
    let d : ℕ := ((c : ZMod p)⁻¹).val
    have hd_pos : 0 < d := Nat.pos_of_ne_zero fun h0 ↦
      hc_ne0 (inv_eq_zero.mp ((ZMod.val_eq_zero _).mp h0))
    have hdc : (p : ℤ) ∣ c * d - 1 := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; push_cast
      rw [show (d : ZMod p) = (c : ZMod p)⁻¹ from ZMod.natCast_zmod_val _,
        mul_inv_cancel₀ hc_ne0, sub_self]
    let b : G := y ^ d
    have hb_pow : b ^ p = 1 := by rw [← pow_mul, mul_comm d p, pow_mul, hy_pow, one_pow]
    have hb_notMem : b ∉ Subgroup.zpowers a := fun h ↦
      hd_pos.ne' (eq_zero_of_pow_mem_zpowers hp hy_pow (hnotMem_mul (-s)) ((c : ZMod p)⁻¹).val_lt h)
    have hconj_b : b * a * b⁻¹ = a ^ (1 + p ^ (k + 1)) := by
      have hy_pc : ∀ t : ℕ, y ^ t * a * (y ^ t)⁻¹ = a ^ ((1 + c * (p : ℤ) ^ (k + 1)) ^ t) :=
        fun t ↦ by induction t with | zero => simp | succ t ih =>
          rw [show y ^ (t + 1) * a * (y ^ (t + 1))⁻¹ = y * (y ^ t * a * (y ^ t)⁻¹) * y⁻¹ by
            rw [pow_succ', mul_inv_rev]; group, ih, ← conj_zpow, hy_conj, ← zpow_mul]; congr 2; ring
      rw [hy_pc d, ← zpow_natCast a (1 + p ^ (k + 1)), zpow_eq_zpow_iff_modEq, hord',
        ← ZMod.intCast_eq_intCast_iff]
      have hx2 : ((c : ZMod (p ^ (k + 2))) * (p : ZMod (p ^ (k + 2))) ^ (k + 1)) ^ 2 = 0 := by
        have h0 : (((p ^ ((k + 1) * 2) : ℕ) : ℤ) : ZMod (p ^ (k + 2))) = 0 :=
          (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr
            (by exact_mod_cast Nat.pow_dvd_pow p (by omega))
        push_cast at h0; rw [mul_pow, ← pow_mul, h0, mul_zero]
      have hpow_zm : ∀ z : ZMod (p ^ (k + 2)), z ^ 2 = 0 → ∀ m : ℕ, (1 + z) ^ m = 1 + m * z :=
        fun z hz m ↦ by induction m with | zero => simp | succ m ih =>
          rw [pow_succ (1 + z) m, ih]; push_cast; linear_combination (m : ZMod (p ^ (k + 2))) * hz
      push_cast; rw [hpow_zm _ hx2 d]; obtain ⟨q, hq⟩ := hdc
      have hz0 : ((1 + (d : ℤ) * (c * (p : ℤ) ^ (k + 1)) - (1 + (p : ℤ) ^ (k + 1)) : ℤ) :
          ZMod (p ^ (k + 2))) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ (p ^ (k + 2))).mpr
        ⟨q, by push_cast; rw [pow_succ']; linear_combination (p : ℤ) ^ (k + 1) * hq⟩
      push_cast at hz0; linear_combination hz0
    exact Or.inr ⟨by omega, nonempty_mulEquiv_modular_of_prime_add hp hcard hord' hb_pow
      hb_notMem hconj_b⟩

/-- For every prime $p$ and $n \ge 2$, $(\mathbb{Z}/p\mathbb{Z}) \times
(\mathbb{Z}/p^{n-1}\mathbb{Z})$ has order $p^n$, is non-cyclic, and admits an index-$p$ cyclic
subgroup. -/
theorem exists_isCyclic_index_eq_prime_prod_of_odd {p n : ℕ} (hp : p.Prime) (hn : 2 ≤ n) :
    Nat.card (Multiplicative (ZMod p) × Multiplicative (ZMod (p ^ (n - 1)))) = p ^ n ∧
      ¬ IsCyclic (Multiplicative (ZMod p) × Multiplicative (ZMod (p ^ (n - 1)))) ∧
      ∃ A : Subgroup (Multiplicative (ZMod p) × Multiplicative (ZMod (p ^ (n - 1)))),
        IsCyclic A ∧ A.index = p := by
  have : NeZero p := ⟨hp.ne_zero⟩; have : NeZero (p ^ (n - 1)) := ⟨pow_ne_zero _ hp.ne_zero⟩
  have hcard :
      Nat.card (Multiplicative (ZMod p) × Multiplicative (ZMod (p ^ (n - 1)))) = p ^ n := by
    rw [Nat.card_prod, Nat.card_congr Multiplicative.toAdd, Nat.card_congr Multiplicative.toAdd,
      Nat.card_zmod, Nat.card_zmod, ← pow_succ']; congr 1; omega
  let e : Multiplicative (ZMod (p ^ (n - 1))) ≃*
      (MonoidHom.fst (Multiplicative (ZMod p)) (Multiplicative (ZMod (p ^ (n - 1))))).ker :=
    { toFun := fun y ↦ ⟨(1, y), rfl⟩, invFun := fun x ↦ x.1.2, left_inv := fun _ ↦ rfl,
      right_inv := fun ⟨⟨_, _⟩, hx⟩ ↦ Subtype.ext (Prod.ext hx.symm rfl),
      map_mul' := fun _ _ ↦ Subtype.ext (Prod.ext (mul_one 1).symm rfl) }
  refine ⟨hcard, fun hcyc ↦ ?_, _, isCyclic_of_surjective e e.surjective,
    index_fst_ker p (p ^ (n - 1))⟩
  have hcop := (_root_.Group.isCyclic_prod_iff.mp hcyc).2.2
  rw [Nat.card_congr Multiplicative.toAdd, Nat.card_congr Multiplicative.toAdd,
    Nat.card_zmod, Nat.card_zmod] at hcop
  exact hp.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd dvd_rfl (dvd_pow_self p (by omega)))

/-- For every odd prime $p$ and $n \ge 3$, `ModularMaximalCyclicGroup p (n - 3)` has order $p^n$,
is non-cyclic, and admits an index-$p$ cyclic subgroup. -/
theorem exists_isCyclic_index_eq_prime_modular_of_odd {p n : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hn : 3 ≤ n) :
    Nat.card (ModularMaximalCyclicGroup p (n - 3)) = p ^ n ∧
      ¬ IsCyclic (ModularMaximalCyclicGroup p (n - 3)) ∧
      ∃ A : Subgroup (ModularMaximalCyclicGroup p (n - 3)), IsCyclic A ∧ A.index = p := by
  have : NeZero p := ⟨hp.ne_zero⟩
  have hcard : Nat.card (ModularMaximalCyclicGroup p (n - 3)) = p ^ n := by
    rw [ModularMaximalCyclicGroup.nat_card]; congr 1; omega
  refine ⟨hcard, fun ⟨⟨g, hg⟩⟩ ↦ ?_, SplitMetacyclicGroup.baseSubgroup _ _ _ _, inferInstance,
    SplitMetacyclicGroup.index_baseSubgroup _ _ _ _⟩
  have hpow : g ^ (p ^ (n - 1)) = 1 := by
    rw [show p ^ (n - 1) = p * p ^ (n - 2) by rw [← pow_succ']; congr 1; omega, pow_mul,
      ModularMaximalCyclicGroup.pow_of_odd (hp.odd_of_ne_two hp2), ← map_pow,
      show (Multiplicative.ofAdd ((p : ZMod (p ^ (n - 3 + 2))) *
          Multiplicative.toAdd g.left)) ^ (p ^ (n - 2)) = 1 from
        Multiplicative.toAdd.injective <| by
        simp only [toAdd_pow, toAdd_ofAdd, toAdd_one, nsmul_eq_mul, Nat.cast_pow]
        rw [← mul_assoc, ← pow_succ, show n - 2 + 1 = n - 3 + 2 by omega,
          ← Nat.cast_pow, ZMod.natCast_self, zero_mul], map_one]
  have hle : Nat.card (Subgroup.zpowers g) ≤ p ^ (n - 1) := by
    rw [Nat.card_zpowers]; exact orderOf_le_of_pow_eq_one (pow_pos hp.pos _) hpow
  rw [show Subgroup.zpowers g = ⊤ from top_unique fun x _ ↦ hg x, Subgroup.card_top, hcard] at hle
  exact not_le_of_gt (Nat.pow_lt_pow_right hp.one_lt (by omega : n - 1 < n)) hle

private lemma transport_cyclic_maximal_prime {G H : Type*} [Group G] [Group H] {p n : ℕ}
    (e : G ≃* H)
    (hH : Nat.card H = p ^ n ∧ ¬ IsCyclic H ∧ ∃ A : Subgroup H, IsCyclic A ∧ A.index = p) :
    Nat.card G = p ^ n ∧ ¬ IsCyclic G ∧ ∃ A : Subgroup G, IsCyclic A ∧ A.index = p := by
  rcases hH with ⟨hcard, hnc, A, _, hAidx⟩
  let eA : A.comap e.toMonoidHom ≃* A :=
    { toFun := fun x ↦ ⟨e x.1, x.2⟩, invFun := fun y ↦ ⟨e.symm y.1, by simp [y.2]⟩,
      left_inv := fun x ↦ Subtype.ext (e.symm_apply_apply x.1),
      right_inv := fun y ↦ Subtype.ext (e.apply_symm_apply y.1),
      map_mul' := fun x y ↦ Subtype.ext (map_mul e x.1 y.1) }
  exact ⟨(Nat.card_congr e.toEquiv).trans hcard,
    fun _ ↦ hnc (isCyclic_of_surjective e e.surjective), A.comap e.toMonoidHom,
    isCyclic_of_surjective eA.symm eA.symm.surjective,
    (Subgroup.index_comap_of_surjective A e.surjective).trans hAidx⟩

/-- **Complete iff form of the Burnside--Rozenfeld classification**: for an odd prime $p$, a group
$G$ has order $p^n$, is non-cyclic, and possesses a cyclic subgroup of index $p$ if and only if
either $n \ge 2$ and $G \cong \mathbb{Z}_p \times \mathbb{Z}_{p^{n-1}}$, or $n \ge 3$ and
$G \cong \mathrm{Mod}_{p, n-3}$. -/
theorem card_prime_pow_not_isCyclic_exists_index_prime_iff_of_odd {G : Type*} [Group G]
    {p n : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    (Nat.card G = p ^ n ∧ ¬ IsCyclic G ∧ ∃ A : Subgroup G, IsCyclic A ∧ A.index = p) ↔
      (2 ≤ n ∧ Nonempty (G ≃* Multiplicative (ZMod p) × Multiplicative (ZMod (p ^ (n - 1))))) ∨
        (3 ≤ n ∧ Nonempty (G ≃* ModularMaximalCyclicGroup p (n - 3))) :=
  ⟨fun ⟨hcard, hnc, _, _, hAidx⟩ ↦
    (nonempty_mulEquiv_of_card_prime_pow_of_index_eq_prime_of_odd hp hp2 hcard hnc hAidx).elim
      (fun h ↦ Or.inl ⟨two_le_of_card_prime_pow_not_isCyclic hp hcard hnc, h⟩) Or.inr,
    fun h ↦ h.elim
      (fun ⟨hn, ⟨e⟩⟩ ↦ transport_cyclic_maximal_prime e
        (exists_isCyclic_index_eq_prime_prod_of_odd hp hn))
      (fun ⟨hn, ⟨e⟩⟩ ↦ transport_cyclic_maximal_prime e
        (exists_isCyclic_index_eq_prime_modular_of_odd hp hp2 hn))⟩

end PaperLib.IsPGroup

/-! ### 2. Cyclically Embedded Frattini Rigidity for $Q_8$ -/

namespace PaperLib.QuaternionGroup

open _root_.QuaternionGroup

/-- The Frattini subgroup of `QuaternionGroup 2` ($Q_8$) equals
$\langle a_2 \rangle = \{\pm 1\}$. -/
theorem frattini_two : frattini (_root_.QuaternionGroup 2) = Subgroup.zpowers (a 2) :=
  (by simpa using (isMaximalClassPGroup_two_pow (k := 1) le_rfl).frattini_eq_commutator :
    frattini (_root_.QuaternionGroup 2) = _).trans (commutator_eq_zpowers_a_two 2)

/-- The Frattini subgroup of `QuaternionGroup 2` is cyclically embedded in `QuaternionGroup 2`. -/
theorem frattini_two_isCyclicallyEmbedded :
    PaperLib.Subgroup.IsCyclicallyEmbedded (frattini (_root_.QuaternionGroup 2)) := by
  rw [frattini_two, PaperLib.Subgroup.isCyclicallyEmbedded_iff]; intro x
  rcases (by revert x; decide : x = a 0 ∨ x = a 2 ∨ x ^ 2 = a 2) with rfl | rfl | hx2 <;>
    [rw [← one_def, Subgroup.zpowers_one_eq_bot, sup_bot_eq]; rw [sup_idem];
      rw [sup_of_le_right (Subgroup.zpowers_le.mpr (hx2 ▸ pow_mem (Subgroup.mem_zpowers x) 2))]] <;>
    exact Subgroup.isCyclic_zpowers _

end PaperLib.QuaternionGroup

namespace PaperLib.Subgroup

/-- Cyclically embedded subgroups are preserved and reflected under group isomorphisms. -/
theorem isCyclicallyEmbedded_map_iff {G H : Type*} [Group G] [Group H] (e : G ≃* H)
    {N : _root_.Subgroup G} :
    IsCyclicallyEmbedded (N.map e.toMonoidHom) ↔ IsCyclicallyEmbedded N := by
  have hsup : ∀ x : G, (N ⊔ zpowers x).map e.toMonoidHom = N.map e.toMonoidHom ⊔ zpowers (e x) :=
    fun x ↦ by rw [_root_.Subgroup.map_sup, MonoidHom.map_zpowers]; rfl
  simp only [isCyclicallyEmbedded_iff]; refine ⟨fun h x ↦ ?_, fun h y ↦ ?_⟩
  · have : IsCyclic ↥(N.map e.toMonoidHom ⊔ zpowers (e x)) := h (e x)
    exact isCyclic_of_surjective ((e.subgroupMap _).trans (MulEquiv.subgroupCongr (hsup x))).symm
      (MulEquiv.surjective _)
  · have : IsCyclic ↥(N ⊔ zpowers (e.symm y)) := h (e.symm y)
    exact isCyclic_of_surjective ((e.subgroupMap _).trans (MulEquiv.subgroupCongr
      (by simpa using hsup (e.symm y)))) (MulEquiv.surjective _)

end PaperLib.Subgroup

namespace PaperLib.IsPGroup

private lemma notMem_frattini_of_mulEquiv_index_prime {G H : Type*} [Group G] [Group H]
    {p : ℕ} (hp : p.Prime) (e : G ≃* H) {B : Subgroup H} (hB : B.index = p) {y : H}
    (hy : y ∉ B) : e.symm y ∉ frattini G := fun hmem ↦ hy <| by
  have hc := Subgroup.isCoatom_of_index_prime
    (((B.index_comap_of_surjective (f := e.toMonoidHom) e.surjective).trans hB) ▸ hp)
  rw [← e.apply_symm_apply y]; exact frattini_le_coatom hc hmem

private lemma orderOf_splitMetacyclic_s {m d : ℕ} (hd : d.Prime) {u : (ZMod m)ˣ}
    (hu : u ^ d = 1) :
    SplitMetacyclicGroup.s m d u hu ∉ SplitMetacyclicGroup.baseSubgroup m d u hu ∧
      orderOf (SplitMetacyclicGroup.s m d u hu) = d := by
  have : Fact (1 < d) := ⟨hd.one_lt⟩; have : Fact d.Prime := ⟨hd⟩; have : NeZero d := ⟨hd.ne_zero⟩
  have hyB : SplitMetacyclicGroup.s m d u hu ∉ SplitMetacyclicGroup.baseSubgroup m d u hu :=
    fun hy ↦ by simp at hy
  refine ⟨hyB, orderOf_eq_prime ?_ fun h1 ↦ hyB (h1 ▸ one_mem _)⟩
  rw [SplitMetacyclicGroup.s_def, ← map_pow, ← map_one SemidirectProduct.inr]
  congr 1; apply Multiplicative.toAdd.injective; simp [nsmul_eq_mul]

/-- **Cyclically embedded Frattini rigidity for $Q_8$**: let $G$ be a finite $p$-group ($p$ prime)
with $\Phi(G) \neq \bot$ and $|G / \Phi(G)| = p^2$. Then $\Phi(G)$ is cyclically embedded in $G$
if and only if $p = 2$ and $G \cong Q_8$. -/
theorem frattini_isCyclicallyEmbedded_iff_quaternionGroup_two {G : Type*} [Group G] {p : ℕ}
    (hp : p.Prime) (hG : _root_.IsPGroup p G) [Finite G] (hΦ_ne : frattini G ≠ ⊥)
    (hquot : Nat.card (G ⧸ frattini G) = p ^ 2) :
    PaperLib.Subgroup.IsCyclicallyEmbedded (frattini G) ↔
      p = 2 ∧ Nonempty (G ≃* _root_.QuaternionGroup 2) := by
  have : Fact p.Prime := ⟨hp⟩; have : _root_.Group.IsNilpotent G := hG.isNilpotent
  refine ⟨fun hce ↦ ?_, fun ⟨hp2, ⟨e⟩⟩ ↦ by
    subst hp2
    rw [← PaperLib.Subgroup.isCyclicallyEmbedded_map_iff e,
      hG.map_frattini_eq_of_surjective e.surjective]
    exact PaperLib.QuaternionGroup.frattini_two_isCyclicallyEmbedded⟩
  obtain ⟨n, hcard⟩ := _root_.IsPGroup.iff_card.mp hG
  have hcardΦ_mul : Nat.card (frattini G) * p ^ 2 = p ^ n := by
    have hm := (frattini G).card_mul_index; rwa [Subgroup.index_eq_card, hquot, hcard] at hm
  have hΦ_gt : 1 < Nat.card (frattini G) :=
    Finite.one_lt_card_iff_nontrivial.mpr ((Subgroup.nontrivial_iff_ne_bot _).mpr hΦ_ne)
  have hn3 : 3 ≤ n := le_of_not_gt fun hlt ↦ by
    have : p ^ n ≤ p ^ 2 := Nat.pow_le_pow_right hp.pos (by omega); nlinarith [pow_pos hp.pos 2]
  have hcardΦ : Nat.card (frattini G) = p ^ (n - 2) := Nat.mul_right_cancel (pow_pos hp.pos 2) <|
    by rwa [show p ^ n = p ^ (n - 2) * p ^ 2 by rw [← pow_add]; congr 1; omega] at hcardΦ_mul
  have : Nontrivial G := by
    rw [← Finite.one_lt_card_iff_nontrivial, hcard]; exact one_lt_pow₀ hp.one_lt (by omega)
  have hnc : ¬ IsCyclic G := fun hcyc ↦ by
    have hqp := hG.isCyclic_iff_natCard_quotient_frattini_eq_prime.mp hcyc
    rw [hquot] at hqp; nlinarith [hp.one_lt]
  have hmax_cyclic : ∀ M : Subgroup G, IsCoatom M → IsCyclic M ∧ M.index = p ∧
      (∀ x ∈ M, x ∉ frattini G → orderOf x = p ^ (n - 1)) := fun M hM ↦ by
    have hMidx := (hG.normal_and_index_eq_prime_of_isCoatom hM).2
    have hΦ_le : frattini G ≤ M := frattini_le_coatom hM
    have hcardM : Nat.card M = p ^ (n - 1) := Nat.mul_right_cancel hp.pos <| by
      have hm := M.card_mul_index
      rwa [hMidx, hcard, show p ^ n = p ^ (n - 1) * p by rw [← pow_succ]; congr 1; omega] at hm
    obtain ⟨x₀, hx₀M, hx₀Φ⟩ := IsConcreteLE.exists_of_lt <| lt_of_le_of_ne hΦ_le fun heq ↦ by
      rw [← heq, hcardΦ] at hcardM
      exact absurd (Nat.pow_right_injective hp.two_le hcardM) (by omega)
    have hsup : frattini G ⊔ zpowers x₀ = M := by
      have hle : frattini G ⊔ zpowers x₀ ≤ M := sup_le hΦ_le (zpowers_le.mpr hx₀M)
      obtain ⟨r, _, hr⟩ := (Nat.dvd_prime_pow hp).mp (hcardM ▸ card_dvd_of_le hle)
      have h1 : n - 2 < r := (Nat.pow_lt_pow_iff_right hp.one_lt).mp (hr ▸ hcardΦ ▸
        card_lt_of_lt_subgroup (lt_of_le_of_ne le_sup_left fun heq ↦
          hx₀Φ (heq ▸ mem_sup_right (mem_zpowers x₀))))
      have _h2 : r ≤ n - 1 := (Nat.pow_le_pow_iff_right hp.one_lt).mp
        (hr ▸ Nat.le_of_dvd (pow_pos hp.pos _) (hcardM ▸ card_dvd_of_le hle))
      exact eq_of_le_of_card_ge hle (by rw [hr, show r = n - 1 by omega, hcardM])
    refine ⟨hsup ▸ hce x₀, hMidx, fun x hxM hxΦ ↦ ?_⟩
    have : IsCyclic M := hsup ▸ hce x₀; obtain ⟨a₀, hM_eq⟩ := exists_zpowers_eq_of_isCyclic (A := M)
    have horda : orderOf a₀ = p ^ (n - 1) := by rw [← Nat.card_zpowers, ← hM_eq, hcardM]
    have hap_eq : zpowers (a₀ ^ p) = frattini G := eq_of_le_of_card_ge
      (zpowers_le.mpr ((QuotientGroup.eq_one_iff _).mp (hG.mk_quotient_frattini_pow_eq_one a₀))) <|
      by rw [Nat.card_zpowers, orderOf_pow' a₀ hp.ne_zero, horda,
          Nat.gcd_eq_right (dvd_pow_self p (by omega)), hcardΦ,
          show n - 1 = (n - 2) + 1 by omega, pow_succ, Nat.mul_div_cancel _ hp.pos]
    obtain ⟨k, hk⟩ := mem_zpowers_iff.mp (hM_eq ▸ hxM)
    have hndvd_k : ¬ ((p : ℤ) ∣ k) := fun ⟨q, hq⟩ ↦ hxΦ <| by
      rw [← hap_eq, ← hk, hq, zpow_mul, zpow_natCast]; exact zpow_mem (mem_zpowers (a₀ ^ p)) q
    have hcop : Nat.Coprime k.natAbs (p ^ (n - 1)) :=
      ((hp.coprime_iff_not_dvd.mpr fun h ↦ hndvd_k (Int.natCast_dvd.mpr h)).symm).pow_right _
    rw [← hk, orderOf_zpow, horda, hcop.symm.gcd_eq_one, Nat.div_one]
  have : Finite (Subgroup G) := Finite.of_injective _ SetLike.coe_injective
  have hord_notΦ : ∀ x : G, x ∉ frattini G → orderOf x = p ^ (n - 1) := fun x hxΦ ↦ by
    obtain ⟨M, hMcoat, hzxM⟩ := (IsCoatomic.eq_top_or_exists_le_coatom (zpowers x)).resolve_left
      fun htop ↦ hnc (isCyclic_iff_exists_zpowers_eq_top.mpr ⟨x, htop⟩)
    exact (hmax_cyclic M hMcoat).2.2 x (hzxM (mem_zpowers x)) hxΦ
  obtain ⟨M, hMcoat, _⟩ :=
    (IsCoatomic.eq_top_or_exists_le_coatom (⊥ : Subgroup G)).resolve_left bot_ne_top
  obtain ⟨_, hMidx, _⟩ := hmax_cyclic M hMcoat
  have hlt_pow : p < p ^ (n - 1) := by
    nth_rw 1 [← pow_one p]; exact Nat.pow_lt_pow_right hp.one_lt (by omega : 1 < n - 1)
  have hord_of : ∀ (H : Type) [Group H] (_e : G ≃* H) {B : Subgroup H}, B.index = p →
      ∀ {y : H}, y ∉ B → orderOf y = p ^ (n - 1) := fun H _ _e {B} hB {y} hyB ↦
    _e.symm.orderOf_eq _ ▸
      hord_notΦ (_e.symm y) (notMem_frattini_of_mulEquiv_index_prime hp _e hB hyB)
  have hbad_prod : ∀ _e : G ≃* Multiplicative (ZMod p) × Multiplicative (ZMod (p ^ (n - 1))),
      False := fun _e ↦ by
    have : NeZero p := ⟨hp.ne_zero⟩; have : NeZero (p ^ (n - 1)) := ⟨pow_ne_zero _ hp.ne_zero⟩
    have : Fact (1 < p) := ⟨hp.one_lt⟩
    let y : Multiplicative (ZMod p) × Multiplicative (ZMod (p ^ (n - 1))) :=
      (Multiplicative.ofAdd 1, 1)
    have hyB : y ∉ (MonoidHom.fst (Multiplicative (ZMod p))
        (Multiplicative (ZMod (p ^ (n - 1))))).ker := fun hy ↦
      one_ne_zero (Multiplicative.ofAdd.injective (MonoidHom.mem_ker.mp hy))
    exact hlt_pow.ne ((orderOf_eq_prime (x := y)
      (Prod.ext (Multiplicative.toAdd.injective (by simp [nsmul_eq_mul])) (one_pow p))
      fun h1 ↦ hyB (h1 ▸ one_mem _)).symm.trans (hord_of _ _e (index_fst_ker p _) hyB))
  have hbad_mod : ∀ _e : G ≃* ModularMaximalCyclicGroup p (n - 3), False := fun _e ↦ by
    obtain ⟨hyB, hy_ord⟩ :=
      orderOf_splitMetacyclic_s hp (ModularMaximalCyclicGroup.scaleUnit_pow p (n - 3))
    exact hlt_pow.ne
      (hy_ord.symm.trans (hord_of _ _e (SplitMetacyclicGroup.index_baseSubgroup _ _ _ _) hyB))
  have hp2 : p = 2 := Classical.byContradiction fun hne2 ↦
    (nonempty_mulEquiv_of_card_prime_pow_of_index_eq_prime_of_odd hp hne2 hcard hnc hMidx).elim
      (fun h ↦ hbad_prod h.some) fun ⟨_, h⟩ ↦ hbad_mod h.some
  subst hp2; refine ⟨rfl, ?_⟩
  rcases _root_.IsPGroup.nonempty_mulEquiv_of_card_two_pow_of_index_eq_two hcard hnc hMidx with
    h | ⟨_, ⟨e⟩⟩ | ⟨_, ⟨e⟩⟩ | ⟨_, ⟨e⟩⟩ | ⟨_, ⟨e⟩⟩
  · exact h.elim fun e ↦ (hbad_prod e).elim
  · exact (hbad_mod e).elim
  · exact (hlt_pow.ne ((DihedralGroup.orderOf_sr 0).symm.trans (hord_of _ e
      (TauCeti.index_dihedralRotations _) (TauCeti.sr_notMem_dihedralRotations 0)))).elim
  · have heq : 2 ^ 2 = 2 ^ (n - 1) :=
      (_root_.QuaternionGroup.orderOf_xa (n := 2 ^ (n - 2)) 0).symm.trans (hord_of _ e
        (TauCeti.index_quaternionRotations _) (TauCeti.xa_notMem_quaternionRotations 0))
    have hn3' : n = 3 := by have := Nat.pow_right_injective (by decide : 2 ≤ 2) heq; omega
    rw [hn3'] at e; exact ⟨e⟩
  · obtain ⟨hyB, hy_ord⟩ := orderOf_splitMetacyclic_s Nat.prime_two
      (SemidihedralGroup.scaleUnit_sq (n - 4))
    exact (hlt_pow.ne (hy_ord.symm.trans
      (hord_of _ e (SplitMetacyclicGroup.index_baseSubgroup _ _ _ _) hyB))).elim

end PaperLib.IsPGroup

/-! ### 3. Automorphisms of $Q_8$ -/

namespace PaperLib.QuaternionGroup
open _root_.QuaternionGroup

/-- The canonical order-$3$ automorphism $\theta \in \mathrm{Aut}(Q_8)$ cycling
`a 1 ↦ xa 0 ↦ xa 3 ↦ a 1` (where `a 1 * xa 0 = xa 3`). -/
@[expose] def rotThreeAut : MulAut (QuaternionGroup 2) :=
  let f : QuaternionGroup 2 →* QuaternionGroup 2 :=
    liftHom (c := xa 0) (x := xa 3) (by decide) (by decide) (by decide)
  let i : QuaternionGroup 2 →* QuaternionGroup 2 :=
    liftHom (c := xa 3) (x := a 1) (by decide) (by decide) (by decide)
  { toFun := f, invFun := i
    left_inv := DFunLike.congr_fun (hom_ext
      (by change i (f (a 1)) = a 1; dsimp only [f, i]; rw [liftHom_a_one, liftHom_xa_zero])
      (by change i (f (xa 0)) = xa 0; dsimp only [f]
          rw [liftHom_xa_zero, congrArg i (by decide : (xa 3 : QuaternionGroup 2) = a 1 * xa 0),
            map_mul]; dsimp only [i]; rw [liftHom_a_one, liftHom_xa_zero]; decide) :
      i.comp f = MonoidHom.id _)
    right_inv := DFunLike.congr_fun (hom_ext
      (by change f (i (a 1)) = a 1; dsimp only [i]
          rw [liftHom_a_one, congrArg f (by decide : (xa 3 : QuaternionGroup 2) = a 1 * xa 0),
            map_mul]; dsimp only [f]; rw [liftHom_a_one, liftHom_xa_zero]; decide)
      (by change f (i (xa 0)) = xa 0; dsimp only [f, i]; rw [liftHom_xa_zero, liftHom_a_one]) :
      f.comp i = MonoidHom.id _)
    map_mul' := f.map_mul }

/-- Function-level unfolding of `QuaternionGroup.rotThreeAut`. -/
theorem rotThreeAut_def : (rotThreeAut : QuaternionGroup 2 → QuaternionGroup 2) =
    liftHom (c := xa 0) (x := xa 3) (by decide) (by decide) (by decide) := rfl

@[simp, grind =] theorem rotThreeAut_a_one : rotThreeAut (a 1) = xa 0 := liftHom_a_one _ _ _
@[simp, grind =] theorem rotThreeAut_xa_zero : rotThreeAut (xa 0) = xa 3 := liftHom_xa_zero _ _ _
@[simp, grind =] theorem rotThreeAut_xa_three : rotThreeAut (xa 3) = a 1 := by
  rw [show (xa 3 : QuaternionGroup 2) = a 1 * xa 0 by decide, map_mul,
    rotThreeAut_a_one, rotThreeAut_xa_zero]; decide

/-- The automorphism `QuaternionGroup.rotThreeAut` has order $3$. -/
theorem orderOf_rotThreeAut : orderOf rotThreeAut = 3 :=
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  orderOf_eq_prime (MulEquiv.toMonoidHom_injective (hom_ext
    (by change rotThreeAut (rotThreeAut (rotThreeAut (a 1))) = a 1; simp)
    (by change rotThreeAut (rotThreeAut (rotThreeAut (xa 0))) = xa 0; simp))) fun h1 ↦
    absurd (rotThreeAut_a_one ▸ congrArg (fun α : MulAut (QuaternionGroup 2) ↦ α (a 1)) h1)
      (by decide)

/-- The order-$2$ automorphism $\tau \in \mathrm{Aut}(Q_8)$ swapping `a 1` and `xa 0`. -/
@[expose] def swapTwoAut : MulAut (QuaternionGroup 2) :=
  let f : QuaternionGroup 2 →* QuaternionGroup 2 :=
    liftHom (c := xa 0) (x := a 1) (by decide) (by decide) (by decide)
  have hf2 : f.comp f = MonoidHom.id _ := hom_ext
    (by change f (f (a 1)) = a 1; dsimp only [f]; rw [liftHom_a_one, liftHom_xa_zero])
    (by change f (f (xa 0)) = xa 0; dsimp only [f]; rw [liftHom_xa_zero, liftHom_a_one])
  { toFun := f, invFun := f, left_inv := DFunLike.congr_fun hf2,
    right_inv := DFunLike.congr_fun hf2, map_mul' := f.map_mul }

/-- Function-level unfolding of `QuaternionGroup.swapTwoAut`. -/
theorem swapTwoAut_def : (swapTwoAut : QuaternionGroup 2 → QuaternionGroup 2) =
    liftHom (c := xa 0) (x := a 1) (by decide) (by decide) (by decide) := rfl

@[simp, grind =] theorem swapTwoAut_a_one : swapTwoAut (a 1) = xa 0 := liftHom_a_one _ _ _
@[simp, grind =] theorem swapTwoAut_xa_zero : swapTwoAut (xa 0) = a 1 := liftHom_xa_zero _ _ _
@[simp, grind =] theorem swapTwoAut_xa_three : swapTwoAut (xa 3) = xa 1 := by
  rw [show (xa 3 : QuaternionGroup 2) = a 1 * xa 0 by decide, map_mul,
    swapTwoAut_a_one, swapTwoAut_xa_zero]; decide

/-- The automorphism `QuaternionGroup.swapTwoAut` has order $2$. -/
theorem orderOf_swapTwoAut : orderOf swapTwoAut = 2 :=
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  orderOf_eq_prime (MulEquiv.toMonoidHom_injective (hom_ext
    (by change swapTwoAut (swapTwoAut (a 1)) = a 1; simp)
    (by change swapTwoAut (swapTwoAut (xa 0)) = xa 0; simp))) fun h1 ↦
    absurd (swapTwoAut_a_one ▸ congrArg (fun α : MulAut (QuaternionGroup 2) ↦ α (a 1)) h1)
      (by decide)

private lemma isPGroup_two_two : _root_.IsPGroup 2 (QuaternionGroup 2) :=
  _root_.IsPGroup.of_card (n := 3) (by rw [nat_card]; decide)
private lemma orderOf_a_two_two : orderOf (a 2 : QuaternionGroup 2) = 2 :=
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩; orderOf_eq_prime (by decide) (by decide)
private lemma natCard_frattini_two : Nat.card (frattini (QuaternionGroup 2)) = 2 := by
  rw [frattini_two, Nat.card_zpowers, orderOf_a_two_two]

private lemma rank_two : _root_.Group.rank (QuaternionGroup 2) = 2 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hm := (frattini (QuaternionGroup 2)).card_mul_index
  rw [natCard_frattini_two, isPGroup_two_two.index_frattini_eq_pow_rank, nat_card] at hm
  exact Nat.pow_right_injective (by decide : 2 ≤ 2) (by omega : 2 ^ _root_.Group.rank _ = 2 ^ 2)

private lemma mem_frattini_two_iff (g : QuaternionGroup 2) :
    g ∈ frattini (QuaternionGroup 2) ↔ g = a 0 ∨ g = a 2 := by
  rw [frattini_two, Subgroup.mem_zpowers_iff]; refine ⟨fun ⟨k, hk⟩ ↦ ?_,
    fun h ↦ h.elim (fun e ↦ ⟨0, e.symm⟩) (fun e ↦ ⟨1, by simpa using e.symm⟩)⟩
  rw [← zpow_mod_orderOf, orderOf_a_two_two] at hk
  rcases (by omega : k % (2 : ℕ) = 0 ∨ k % (2 : ℕ) = 1) with h | h
  · rw [h, zpow_zero] at hk; exact Or.inl (hk.symm.trans one_def)
  · rw [h, zpow_one] at hk; exact Or.inr hk.symm

/-- The automorphism group of `QuaternionGroup 2` ($Q_8$) has cardinality $24$. -/
theorem natCard_mulAut_two : Nat.card (MulAut (QuaternionGroup 2)) = 24 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩; have : Fact (Nat.Prime 3) := ⟨by decide⟩
  let ρ := MulAut.mapQuotient (frattini (QuaternionGroup 2))
  have hker_dvd : Nat.card ρ.ker ∣ 4 := by
    simpa [natCard_frattini_two, rank_two] using
      MulAut.natCard_ker_mapQuotient_frattini_dvd (G := QuaternionGroup 2)
  let gKer : Fin 4 → QuaternionGroup 2 := ![1, a 1, xa 0, xa 3]
  let fKer : Fin 4 → ρ.ker := fun i ↦ ⟨MulAut.conj (gKer i),
    (MulAut.mem_ker_mapQuotient_iff _).mpr fun x ↦ by
      rw [QuotientGroup.eq, frattini_two, ← commutator_eq_zpowers_a_two 2, MulAut.conj_apply,
        show (gKer i * x * (gKer i)⁻¹)⁻¹ * x = ⁅gKer i, x⁻¹⁆ by rw [commutatorElement_def]; group]
      exact _root_.commutator_def (QuaternionGroup 2) ▸
        Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top x⁻¹)⟩
  have hker_eq : Nat.card ρ.ker = 4 := Nat.le_antisymm (Nat.le_of_dvd (by decide) hker_dvd) <| by
    have : Finite ρ.ker :=
      Nat.finite_of_card_ne_zero fun h0 ↦ by rw [h0] at hker_dvd; simp at hker_dvd
    have hfKer_inj : Function.Injective fKer := fun i j hij ↦ Classical.byContradiction fun hne ↦ by
      rcases (by decide : ∀ i j : Fin 4, i ≠ j →
          gKer i * a 1 * (gKer i)⁻¹ ≠ gKer j * a 1 * (gKer j)⁻¹ ∨
          gKer i * xa 0 * (gKer i)⁻¹ ≠ gKer j * xa 0 * (gKer j)⁻¹) i j hne with h | h
      · exact h (by simpa [fKer] using congrArg (fun α : ρ.ker ↦ α.1 (a 1)) hij)
      · exact h (by simpa [fKer] using congrArg (fun α : ρ.ker ↦ α.1 (xa 0)) hij)
    simpa using Nat.card_le_card_of_injective fKer hfKer_inj
  have hcod : Nat.card (MulAut (QuaternionGroup 2 ⧸ frattini (QuaternionGroup 2))) = 6 := by
    rw [isPGroup_two_two.natCard_mulAut_quotient_frattini, rank_two, Matrix.card_GL_field]; decide
  have hdvd_range : ∀ {α : MulAut (QuaternionGroup 2)} {q : ℕ}, [Fact q.Prime] →
      orderOf α = q → ρ α ≠ 1 → q ∣ Nat.card ρ.range := fun {α q _} hq hne ↦
    Nat.dvd_trans (dvd_of_eq ((orderOf_injective ρ.range.subtype Subtype.coe_injective
      (⟨ρ α, α, rfl⟩ : ρ.range)).symm.trans (orderOf_eq_prime
        (by change (ρ α) ^ q = 1; rw [← map_pow, ← hq, pow_orderOf_eq_one, map_one]) hne)).symm)
      (orderOf_dvd_natCard _)
  have hrange_eq : Nat.card ρ.range = 6 := Nat.dvd_antisymm
    (hcod ▸ Subgroup.card_subgroup_dvd_card ρ.range)
    ((by decide : Nat.Coprime 3 2).mul_dvd_of_dvd_of_dvd
      (hdvd_range orderOf_rotThreeAut fun h1 ↦ by
        have hrot1 := isPGroup_two_two.eq_one_of_mem_ker_mapQuotient_frattini_of_coprime
          (MonoidHom.mem_ker.mpr h1) (by rw [orderOf_rotThreeAut]; decide)
        have h0 := orderOf_rotThreeAut; rw [hrot1, orderOf_one] at h0; omega)
      (hdvd_range orderOf_swapTwoAut fun h1 ↦ by
        have hm := (MulAut.mem_ker_mapQuotient_iff _).mp (MonoidHom.mem_ker.mpr h1) (a 1)
        rw [QuotientGroup.eq, swapTwoAut_a_one, mem_frattini_two_iff] at hm
        rcases hm with h | h <;> exact absurd h (by decide)))
  rw [← ρ.ker.card_mul_index, Subgroup.index_ker, hker_eq, hrange_eq]

/-- There exists an automorphism of `QuaternionGroup 2` ($Q_8$) of order $3$. -/
theorem exists_orderOf_eq_three_mulAut_two : ∃ θ : MulAut (QuaternionGroup 2), orderOf θ = 3 :=
  ⟨rotThreeAut, orderOf_rotThreeAut⟩

/-- Every odd-order automorphism of `QuaternionGroup 2` ($Q_8$) has order $1$ or $3$. -/
theorem orderOf_eq_one_or_three_of_odd_mulAut_two (α : MulAut (QuaternionGroup 2))
    (hodd : Odd (orderOf α)) : orderOf α = 1 ∨ orderOf α = 3 := by
  have hdvd24 : orderOf α ∣ 24 := natCard_mulAut_two ▸ orderOf_dvd_natCard α
  rw [show (24 : ℕ) = 8 * 3 by decide] at hdvd24
  exact (Nat.dvd_prime (by decide : Nat.Prime 3)).mp
    (((show (8 : ℕ) = 2 ^ 3 by decide) ▸ (Nat.coprime_two_right.mpr hodd).pow_right 3
      : (orderOf α).Coprime 8).dvd_of_dvd_mul_left hdvd24)

/-- An odd-order automorphism $\alpha \in \mathrm{Aut}(Q_8)$ has order $3$ if and only if its
induced automorphism on $Q_8 / \Phi(Q_8)$ is nontrivial. -/
theorem orderOf_eq_three_iff_mapQuotient_frattini_ne_one {α : MulAut (QuaternionGroup 2)}
    (hodd : Odd (orderOf α)) :
    orderOf α = 3 ↔ MulAut.mapQuotient (frattini (QuaternionGroup 2)) α ≠ 1 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  refine ⟨fun h3 htriv ↦ ?_, fun hne ↦ ?_⟩
  · have h1 := isPGroup_two_two.eq_one_of_mem_ker_mapQuotient_frattini_of_coprime
      (MonoidHom.mem_ker.mpr htriv) (by rw [h3]; decide)
    rw [h1, orderOf_one] at h3; omega
  · exact (orderOf_eq_one_or_three_of_odd_mulAut_two α hodd).resolve_left fun h1 ↦
      hne (by rw [orderOf_eq_one_iff.mp h1, map_one])

/-- An odd-order automorphism $\alpha \in \mathrm{Aut}(Q_8)$ has order $3$ if and only if $\alpha$
acts without nontrivial fixed points on $Q_8 / \Phi(Q_8)$. -/
theorem orderOf_eq_three_iff_nontrivial_fixedPoints_quotient_frattini
    {α : MulAut (QuaternionGroup 2)} (hodd : Odd (orderOf α)) :
    orderOf α = 3 ↔
      ∀ q : QuaternionGroup 2 ⧸ frattini (QuaternionGroup 2),
        MulAut.mapQuotient (frattini (QuaternionGroup 2)) α q = q → q = 1 := by
  let Q := QuaternionGroup 2 ⧸ frattini (QuaternionGroup 2)
  let β := MulAut.mapQuotient (frattini (QuaternionGroup 2)) α
  have hcardQ : Nat.card Q = 4 := by
    have hm := (frattini (QuaternionGroup 2)).card_mul_index
    rw [natCard_frattini_two, Subgroup.index_eq_card, nat_card 2] at hm
    change 2 * Nat.card Q = 8 at hm; omega
  refine ⟨fun h3 q hfix ↦ Classical.byContradiction fun hq1 ↦ ?_, fun hnofix ↦
    (orderOf_eq_three_iff_mapQuotient_frattini_ne_one hodd).mpr fun h1 ↦ by
      have : Nontrivial Q := by rw [← Finite.one_lt_card_iff_nontrivial, hcardQ]; decide
      obtain ⟨q, hq1⟩ := exists_ne (1 : Q); exact hq1 (hnofix q (by rw [h1, MulAut.one_apply]))⟩
  have hβ3 : β ^ 3 = 1 := by rw [← map_pow, ← h3, pow_orderOf_eq_one, map_one]
  have hβ3x : ∀ x : Q, β (β (β x)) = x := fun x ↦ by simpa [pow_succ] using DFunLike.congr_fun hβ3 x
  obtain ⟨r, hr⟩ : ∃ r : Q, β r ≠ r := not_forall.mp fun hall ↦
    (orderOf_eq_three_iff_mapQuotient_frattini_ne_one hodd).mp h3 (MulEquiv.ext hall)
  have hβr : β (β r) ≠ β r := fun h ↦ hr (β.injective h)
  have hβ2r : β (β (β r)) ≠ β (β r) := fun h ↦ hβr (β.injective h)
  have hr_ne_β2 : r ≠ β (β r) := fun h ↦ hβ2r (by rw [hβ3x, ← h])
  have hne : ∀ {x y : Q}, β x = x → β y ≠ y → x ≠ y := fun hx hy h ↦ hy (h ▸ hx)
  classical
  have : Finite Q := Nat.finite_of_card_ne_zero (by omega); let _ := Fintype.ofFinite Q
  let S : Finset Q := {1, q, r, β r, β (β r)}
  have hS : S.card = 5 := by
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
      Finset.card_insert_of_notMem, Finset.card_singleton] <;>
      simp [Ne.symm hq1, hne (map_one β) hr, hne (map_one β) hβr, hne (map_one β) hβ2r,
        hne hfix hr, hne hfix hβr, hne hfix hβ2r, hr.symm, hβr.symm, hr_ne_β2]
  have hle := Finset.card_le_univ S; rw [hS, ← Nat.card_eq_fintype_card, hcardQ] at hle; omega

private lemma orderOf_a_one_two : orderOf (a 1 : QuaternionGroup 2) = 4 :=
  orderOf_eq_four_of_pow_four (by decide) (by decide)

private lemma coatom_quaternionTwo_iff (M : Subgroup (QuaternionGroup 2)) :
    IsCoatom M ↔ M = Subgroup.zpowers (a 1) ∨ M = Subgroup.zpowers (xa 0) ∨
      M = Subgroup.zpowers (xa 3) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have : _root_.Group.IsNilpotent (QuaternionGroup 2) := isPGroup_two_two.isNilpotent
  refine ⟨fun hM ↦ ?_, fun h ↦ ?_⟩
  · have hcardM : Nat.card M = 4 := by
      have hm := M.card_mul_index
      rw [(isPGroup_two_two.normal_and_index_eq_prime_of_isCoatom hM).2, nat_card] at hm; omega
    obtain ⟨x, hxM, hxΦ⟩ := IsConcreteLE.exists_of_lt <| lt_of_le_of_ne
      (frattini_two ▸ frattini_le_coatom hM) fun heq ↦ by
        have hc := natCard_frattini_two; rw [frattini_two, heq, hcardM] at hc; omega
    have hle : ∀ {g : QuaternionGroup 2}, orderOf g = 4 → g ∈ M → M = zpowers g := fun hg hM' ↦
      (Subgroup.eq_of_le_of_card_ge (zpowers_le.mpr hM')
        (by rw [Nat.card_zpowers, hg, hcardM])).symm
    have hdec : ∀ u : QuaternionGroup 2, u = a 0 ∨ u = a 2 ∨ (u = a 1 ∨ u⁻¹ = a 1) ∨
        (u = xa 0 ∨ u⁻¹ = xa 0) ∨ (u = xa 3 ∨ u⁻¹ = xa 3) := by decide
    rcases hdec x with rfl | rfl | h | h | h
    · exact absurd (one_mem _) hxΦ
    · exact absurd (mem_zpowers _) hxΦ
    · exact Or.inl (hle orderOf_a_one_two (h.elim (· ▸ hxM) (· ▸ inv_mem hxM)))
    · exact Or.inr (Or.inl (hle (orderOf_xa (n := 2) 0) (h.elim (· ▸ hxM) (· ▸ inv_mem hxM))))
    · exact Or.inr (Or.inr (hle (orderOf_xa (n := 2) 3) (h.elim (· ▸ hxM) (· ▸ inv_mem hxM))))
  · have hcoat : ∀ {g : QuaternionGroup 2}, orderOf g = 4 → IsCoatom (zpowers g) := fun {g} hg ↦
      isCoatom_of_index_prime (by
        have hm := (zpowers g).card_mul_index; rw [Nat.card_zpowers, hg, nat_card] at hm
        rw [show (zpowers g).index = 2 by omega]; exact Nat.prime_two)
    rcases h with rfl | rfl | rfl <;> first
      | exact hcoat orderOf_a_one_two | exact hcoat (orderOf_xa (n := 2) 0)
      | exact hcoat (orderOf_xa (n := 2) 3)

/-- Every automorphism of `QuaternionGroup 2` ($Q_8$) permutes the three cyclic maximal subgroups
`zpowers (a 1)`, `zpowers (xa 0)`, and `zpowers (xa 3)`. -/
theorem map_cyclicMaximal_mem_of_mulAut_two (α : MulAut (QuaternionGroup 2))
    {M : Subgroup (QuaternionGroup 2)}
    (hM : M ∈ ({Subgroup.zpowers (a 1), Subgroup.zpowers (xa 0),
      Subgroup.zpowers (xa 3)} : Set (Subgroup (QuaternionGroup 2)))) :
    M.map α.toMonoidHom ∈ ({Subgroup.zpowers (a 1), Subgroup.zpowers (xa 0),
      Subgroup.zpowers (xa 3)} : Set (Subgroup (QuaternionGroup 2))) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hMcoat : IsCoatom M := (coatom_quaternionTwo_iff M).mpr (by simpa using hM)
  have hidx : (M.map α.toMonoidHom).index = 2 := by
    have hm1 := M.card_mul_index; have hm2 := (M.map α.toMonoidHom).card_mul_index
    have : _root_.Group.IsNilpotent (QuaternionGroup 2) := isPGroup_two_two.isNilpotent
    rw [(isPGroup_two_two.normal_and_index_eq_prime_of_isCoatom hMcoat).2] at hm1
    have hcm : Nat.card ↥(M.map α.toMonoidHom) = Nat.card M :=
      Nat.card_congr (α.subgroupMap M).symm.toEquiv
    exact mul_left_cancel₀ Nat.card_pos.ne' ((hcm ▸ hm2).trans hm1.symm)
  simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using
    (coatom_quaternionTwo_iff _).mp (isCoatom_of_index_prime (by rw [hidx]; exact Nat.prime_two))

/-- Every order-$3$ automorphism of `QuaternionGroup 2` ($Q_8$) acts without fixed subgroup
among the three cyclic maximal subgroups `zpowers (a 1)`, `zpowers (xa 0)`, `zpowers (xa 3)`. -/
theorem map_cyclicMaximal_ne_self_of_orderOf_eq_three {α : MulAut (QuaternionGroup 2)}
    (hα : orderOf α = 3) {M : Subgroup (QuaternionGroup 2)}
    (hM : M ∈ ({Subgroup.zpowers (a 1), Subgroup.zpowers (xa 0),
      Subgroup.zpowers (xa 3)} : Set (Subgroup (QuaternionGroup 2)))) :
    M.map α.toMonoidHom ≠ M := fun heq ↦ by
  have hnofix := (orderOf_eq_three_iff_nontrivial_fixedPoints_quotient_frattini
    (by rw [hα]; decide)).mp hα
  have hstep : ∀ g : QuaternionGroup 2, g ∉ frattini (QuaternionGroup 2) → orderOf g = 4 →
      (zpowers g).map α.toMonoidHom = zpowers g → False := fun g hgΦ hg4 hfix ↦ by
    have hαg_ord : orderOf (α g) = 4 := by rw [α.orderOf_eq, hg4]
    obtain ⟨k, hk⟩ := mem_zpowers_iff.mp (hfix ▸ ⟨g, mem_zpowers g, rfl⟩ : α g ∈ zpowers g)
    rw [← zpow_mod_orderOf, hg4] at hk
    have hk0 : 0 ≤ k % 4 := Int.emod_nonneg k (by decide)
    have hk4 : k % 4 < 4 := Int.emod_lt_of_pos k (by decide)
    refine hgΦ ((QuotientGroup.eq_one_iff g).mp (hnofix _ ?_))
    rw [MulAut.mapQuotient_mk, QuotientGroup.eq]
    interval_cases hr : k % 4
    · simp only [zpow_zero] at hk; rw [← hk, orderOf_one] at hαg_ord; omega
    · simp only [zpow_one] at hk; rw [← hk, inv_mul_cancel]; exact one_mem _
    · rw [← hk, show (2 : ℤ) = (2 : ℕ) by rfl, zpow_natCast, orderOf_pow' g (by decide),
        hg4] at hαg_ord; simp at hαg_ord
    · have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
      have hg2 : g ^ 2 = a 2 := by
        simpa using (orderOf_eq_two_iff (n := 2) (by decide) (g := g ^ 2)).mp
          (by rw [orderOf_pow' g (by decide), hg4]; decide)
      have hinv : (g ^ (3 : ℤ))⁻¹ * g = g ^ 2 := by
        rw [show (g ^ (3 : ℤ))⁻¹ * g = (g ^ 3)⁻¹ * (g * g ^ 4) by
          rw [← hg4, pow_orderOf_eq_one, mul_one]; rfl]; group
      rw [← hk, hinv, hg2, frattini_two]; exact mem_zpowers (a 2)
  have hnotΦ : ∀ {g : QuaternionGroup 2}, (g ≠ a 0 ∧ g ≠ a 2) → g ∉ frattini (QuaternionGroup 2) :=
    fun hne hmem ↦ by rcases (mem_frattini_two_iff _).mp hmem with rfl | rfl <;> simp at hne
  rcases (by simpa using hM : M = zpowers (a 1) ∨ M = zpowers (xa 0) ∨ M = zpowers (xa 3)) with
    rfl | rfl | rfl <;> first
    | exact hstep (a 1) (hnotΦ (by decide)) orderOf_a_one_two heq
    | exact hstep (xa 0) (hnotΦ (by decide)) (orderOf_xa (n := 2) 0) heq
    | exact hstep (xa 3) (hnotΦ (by decide)) (orderOf_xa (n := 2) 3) heq

/-- `QuaternionGroup.rotThreeAut` maps $\langle a_1 \rangle$ onto $\langle x a_0 \rangle$. -/
theorem rotThreeAut_map_zpowers_a_one :
    (Subgroup.zpowers (a 1 : QuaternionGroup 2)).map rotThreeAut.toMonoidHom =
      Subgroup.zpowers (xa 0) := by rw [MonoidHom.map_zpowers]; simp

/-- `QuaternionGroup.rotThreeAut` maps $\langle x a_0 \rangle$ onto $\langle x a_3 \rangle$. -/
theorem rotThreeAut_map_zpowers_xa_zero :
    (Subgroup.zpowers (xa 0 : QuaternionGroup 2)).map rotThreeAut.toMonoidHom =
      Subgroup.zpowers (xa 3) := by rw [MonoidHom.map_zpowers]; simp

/-- `QuaternionGroup.rotThreeAut` maps $\langle x a_3 \rangle$ onto $\langle a_1 \rangle$. -/
theorem rotThreeAut_map_zpowers_xa_three :
    (Subgroup.zpowers (xa 3 : QuaternionGroup 2)).map rotThreeAut.toMonoidHom =
      Subgroup.zpowers (a 1) := by rw [MonoidHom.map_zpowers]; simp

end PaperLib.QuaternionGroup

/-! ### 4. Sharpness and Cover-Count Witnesses -/

namespace PaperLib.ModularMaximalCyclicGroup
open _root_.ModularMaximalCyclicGroup

private lemma three_zero_pow_three_eq_one_iff (g : ModularMaximalCyclicGroup 3 0) :
    g ^ 3 = 1 ↔ (3 : ZMod 9) * Multiplicative.toAdd g.left = 0 := by
  rw [pow_of_odd (by decide : Odd 3), ← map_one SemidirectProduct.inl,
    SemidirectProduct.inl_injective.eq_iff, ← ofAdd_zero, Multiplicative.ofAdd.injective.eq_iff]
  rfl
private lemma three_zero_orderOf_genU_cubed :
    orderOf ((genU 3) ^ 3 : ModularMaximalCyclicGroup 3 0) = 3 :=
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  orderOf_eq_prime (by rw [← pow_mul, show 3 * 3 = 3 ^ 2 by rfl, genU_pow_sq]) genU_pow_prime_ne_one
private lemma three_zero_orderOf_genV : orderOf (genV 3 : ModularMaximalCyclicGroup 3 0) = 3 :=
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  orderOf_eq_prime (genV_pow 3) fun h1 ↦ (one_ne_zero (α := ZMod 3))
    (Multiplicative.ofAdd.injective
      (by simpa [right_genV] using congrArg SemidirectProduct.right h1))
private def orderDiv3Subgroup : Subgroup (ModularMaximalCyclicGroup 3 0) where
  carrier := {g | g ^ 3 = 1}
  one_mem' := one_pow 3
  mul_mem' {x y} hx hy := by
    change x ^ 3 = 1 at hx; change y ^ 3 = 1 at hy; change (x * y) ^ 3 = 1
    rw [three_zero_pow_three_eq_one_iff] at hx hy ⊢
    rw [SemidirectProduct.mul_left, toAdd_mul, SplitMetacyclicGroup.action_apply_toAdd,
      ZMod.cast_eq_val, zpow_natCast, val_scaleUnit_pow]
    have h9 : (3 : ZMod 9) * (3 : ZMod 9) ^ (0 + 1) = 0 := by decide
    linear_combination hx + hy +
      ((Multiplicative.toAdd x.right).val : ZMod 9) * Multiplicative.toAdd y.left * h9
  inv_mem' {x} hx := by change x ^ 3 = 1 at hx; change x⁻¹ ^ 3 = 1; rw [inv_pow, hx, inv_one]
private def threeZeroNoncyclicSubgroup : Subgroup (ModularMaximalCyclicGroup 3 0) :=
  frattini (ModularMaximalCyclicGroup 3 0) ⊔ Subgroup.zpowers (genV 3)
private lemma mem_threeZeroNoncyclicSubgroup_iff (g : ModularMaximalCyclicGroup 3 0) :
    g ∈ threeZeroNoncyclicSubgroup ↔ g ^ 3 = 1 := by
  refine ⟨fun hg ↦ (show threeZeroNoncyclicSubgroup ≤ orderDiv3Subgroup from
    sup_le (frattini_zero_eq_zpowers 3 ▸ Subgroup.zpowers_le.mpr (by
      change ((genU 3 : ModularMaximalCyclicGroup 3 0) ^ 3) ^ 3 = 1
      rw [← pow_mul, show 3 * 3 = 3 ^ 2 by rfl, genU_pow_sq]))
      (Subgroup.zpowers_le.mpr (genV_pow 3))) hg, fun hg3 ↦ ?_⟩
  rw [three_zero_pow_three_eq_one_iff] at hg3
  obtain ⟨q, hq⟩ := (ZMod.natCast_eq_zero_iff _ _).mp (by push_cast; simpa using hg3 :
    ((3 * (Multiplicative.toAdd g.left).val : ℕ) : ZMod 9) = 0)
  have hl : ((genU 3) ^ 3) ^ q = SemidirectProduct.inl g.left := by
    rw [← pow_mul, genU_def, ← map_pow]; congr 1; apply Multiplicative.toAdd.injective
    simp only [toAdd_pow, toAdd_ofAdd, nsmul_eq_mul, mul_one]
    rw [show 3 * q = (Multiplicative.toAdd g.left).val by omega, ZMod.natCast_zmod_val]
  have hr : (genV 3) ^ (Multiplicative.toAdd g.right).val = SemidirectProduct.inr g.right := by
    rw [genV_def, ← map_pow]; congr 1; exact Multiplicative.toAdd.injective (by simp [nsmul_eq_mul])
  rw [show g = ((genU 3) ^ 3) ^ q * (genV 3) ^ (Multiplicative.toAdd g.right).val by
      rw [hl, hr]; exact SemidirectProduct.ext (by simp) (by simp),
    threeZeroNoncyclicSubgroup, frattini_zero_eq_zpowers 3]
  exact mul_mem (Subgroup.mem_sup_left (pow_mem (Subgroup.mem_zpowers _) q))
    (Subgroup.mem_sup_right (pow_mem (Subgroup.mem_zpowers _) _))
private lemma threeZeroNoncyclicSubgroup_props :
    3 < Nat.card threeZeroNoncyclicSubgroup ∧ ¬ IsCyclic threeZeroNoncyclicSubgroup := by
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  have hgt3 : 3 < Nat.card threeZeroNoncyclicSubgroup := by
    have hlt : frattini (ModularMaximalCyclicGroup 3 0) < threeZeroNoncyclicSubgroup :=
      lt_of_le_of_ne le_sup_left fun heq ↦ by
        have hmem : genV 3 ∈ frattini (ModularMaximalCyclicGroup 3 0) :=
          heq ▸ Subgroup.mem_sup_right (Subgroup.mem_zpowers (genV 3))
        obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp (frattini_zero_eq_zpowers 3 ▸ hmem)
        have hr := congrArg SemidirectProduct.rightHom hk
        simp only [map_zpow, genU_def, map_pow, SemidirectProduct.rightHom_inl, one_pow, one_zpow,
          SemidirectProduct.rightHom_eq_right, right_genV] at hr
        exact one_ne_zero (Multiplicative.ofAdd.injective hr.symm)
    simpa [frattini_zero_eq_zpowers 3, Nat.card_zpowers, three_zero_orderOf_genU_cubed] using
      card_lt_of_lt_subgroup hlt
  refine ⟨hgt3, fun hcyc ↦ ?_⟩
  obtain ⟨⟨z, hz⟩, hgen⟩ := isCyclic_iff_exists_zpowers_eq_top.mp hcyc
  have hle : Nat.card threeZeroNoncyclicSubgroup ≤ 3 := by
    rw [← Subgroup.card_top, ← hgen, Nat.card_zpowers]
    exact orderOf_le_of_pow_eq_one (by decide)
      (Subtype.ext ((mem_threeZeroNoncyclicSubgroup_iff z).mp hz))
  omega

/-- Sharpness witness for odd prime $p = 3$: in `ModularMaximalCyclicGroup 3 0` (of order $27$),
the Frattini subgroup $\Phi(\mathrm{Mod}_{3, 0}) = \langle u^3 \rangle$ is nontrivial and
$|G / \Phi(G)| = 3^2$, yet $\Phi(\mathrm{Mod}_{3, 0})$ is not cyclically embedded. -/
theorem not_frattini_isCyclicallyEmbedded_three_zero :
    ¬ PaperLib.Subgroup.IsCyclicallyEmbedded (frattini (_root_.ModularMaximalCyclicGroup 3 0)) :=
  fun hce ↦ threeZeroNoncyclicSubgroup_props.2 (hce (genV 3))

/-- In `ModularMaximalCyclicGroup 3 0`, the unique noncyclic proper subgroup containing a maximal
cyclic subgroup is $\Phi(\mathrm{Mod}_{3, 0}) \sqcup \langle v \rangle$. -/
theorem noncyclicCoverCandidates_three_zero :
    Group.noncyclicCoverCandidates (_root_.ModularMaximalCyclicGroup 3 0) =
      {frattini (_root_.ModularMaximalCyclicGroup 3 0) ⊔ Subgroup.zpowers (genV 3)} := by
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  have hLlt : threeZeroNoncyclicSubgroup < ⊤ := lt_top_iff_ne_top.mpr fun htop ↦
    genU_pow_prime_ne_one (p := 3)
      ((mem_threeZeroNoncyclicSubgroup_iff (genU 3)).mp (htop ▸ Subgroup.mem_top _))
  have hcardL : Nat.card threeZeroNoncyclicSubgroup = 9 :=
    (by decide : ∀ d : Fin 27, (d : ℕ) ∣ 27 → 3 < (d : ℕ) → (d : ℕ) = 9)
      ⟨Nat.card threeZeroNoncyclicSubgroup, card_lt_of_lt_top hLlt nat_card_three_zero⟩
      (card_dvd_of_card_eq nat_card_three_zero) threeZeroNoncyclicSubgroup_props.1
  ext H; rw [Group.mem_noncyclicCoverCandidates_iff, Set.mem_singleton_iff]
  refine ⟨fun ⟨hHlt, hHnc, _⟩ ↦ ?_, fun heq ↦ ?_⟩
  · have ⟨h1, h3⟩ := not_isCyclic_card_ne_one_and_prime hHnc (by decide : Nat.Prime 3)
    have hcardH : Nat.card H = 9 := (by decide : ∀ d : Fin 27, (d : ℕ) ∣ 27 →
        (d : ℕ) ≠ 1 → (d : ℕ) ≠ 3 → (d : ℕ) = 9) ⟨Nat.card H,
      card_lt_of_lt_top hHlt nat_card_three_zero⟩
      (card_dvd_of_card_eq nat_card_three_zero) h1 h3
    refine Subgroup.eq_of_le_of_card_ge (fun g hg ↦ ?_)
      (by change Nat.card ↥threeZeroNoncyclicSubgroup ≤ Nat.card ↥H; rw [hcardH, hcardL])
    change g ∈ threeZeroNoncyclicSubgroup; rw [mem_threeZeroNoncyclicSubgroup_iff]; by_contra hg3
    have hord_g : orderOf g ∣ 9 := by
      have h := orderOf_dvd_natCard (⟨g, hg⟩ : H); rwa [Subgroup.orderOf_mk, hcardH] at h
    have hord9 : orderOf g = 9 :=
      (by decide : ∀ d : Fin 10, (d : ℕ) ∣ 9 → (d : ℕ) ≠ 1 → (d : ℕ) ≠ 3 → (d : ℕ) = 9)
        ⟨orderOf g, Nat.lt_succ_of_le (Nat.le_of_dvd (by decide) hord_g)⟩ hord_g
        (fun h1 ↦ hg3 (by rw [orderOf_eq_one_iff.mp h1, one_pow]))
        fun h3 ↦ hg3 (by have h := pow_orderOf_eq_one g; rwa [show orderOf g = 3 from h3] at h)
    exact hHnc (isCyclic_iff_exists_zpowers_eq_top.mpr ⟨⟨g, hg⟩, Subgroup.eq_top_of_card_eq _
      (by rw [Nat.card_zpowers, Subgroup.orderOf_mk, hord9, hcardH])⟩)
  · rw [heq]; obtain ⟨C, hC, hvC⟩ :=
      Group.exists_isMaximalCyclicSubgroup_zpowers_le
        (genV 3 : _root_.ModularMaximalCyclicGroup 3 0)
    have hC_lt : C < ⊤ := lt_top_iff_ne_top.mpr fun htop ↦
      _root_.not_isMulCommutative_modularMaximalCyclicGroup_three_zero
        (Subgroup.topEquiv.isCyclic.mp (htop ▸ hC.isCyclic)).isMulCommutative
    have h3_dvd : 3 ∣ Nat.card C := by
      have hd := Subgroup.card_dvd_of_le hvC; rwa [Nat.card_zpowers, three_zero_orderOf_genV] at hd
    have hcardC3 : Nat.card C = 3 := (by decide : ∀ d : Fin 27, (d : ℕ) ∣ 27 → 3 ∣ (d : ℕ) →
        (d : ℕ) ≠ 9 → (d : ℕ) = 3) ⟨Nat.card C, card_lt_of_lt_top hC_lt nat_card_three_zero⟩
      (card_dvd_of_card_eq nat_card_three_zero) h3_dvd fun (h9 : Nat.card C = 9) ↦ by
        obtain ⟨⟨z, hz⟩, hzgen⟩ := isCyclic_iff_exists_zpowers_eq_top.mp hC.isCyclic
        have hz_ord : orderOf z = 9 := by
          rw [← Subgroup.orderOf_mk z hz, ← Nat.card_zpowers, hzgen, Subgroup.card_top, h9]
        obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp (hzgen.symm ▸ Subgroup.mem_top
          (⟨genV 3, hvC (Subgroup.mem_zpowers _)⟩ : C))
        have hv_z : z ^ k = genV 3 := congrArg Subtype.val hk
        have hz3_ord : orderOf (z ^ 3) = 3 := by rw [orderOf_pow' z (by decide), hz_ord]; decide
        obtain ⟨q, hq⟩ := hz3_ord ▸ orderOf_dvd_iff_zpow_eq_one.mpr (by
          rw [← zpow_natCast, ← zpow_mul, mul_comm _ k, zpow_mul, zpow_natCast, hv_z, genV_pow 3])
        have hv_base : genV 3 ∈ SplitMetacyclicGroup.baseSubgroup _ _ _ _ := by
          rw [← hv_z, hq, zpow_mul, zpow_natCast]; exact Subgroup.zpow_mem _ (by
            rw [SplitMetacyclicGroup.mem_baseSubgroup_iff, pow_of_odd (by decide : Odd 3)]; rfl) q
        rw [SplitMetacyclicGroup.mem_baseSubgroup_iff, right_genV] at hv_base
        exact one_ne_zero (Multiplicative.ofAdd.injective hv_base)
    exact ⟨hLlt, threeZeroNoncyclicSubgroup_props.2, C, hC, (Subgroup.eq_of_le_of_card_ge hvC
      (by rw [Nat.card_zpowers, three_zero_orderOf_genV, hcardC3])).symm ▸ le_sup_right⟩

end PaperLib.ModularMaximalCyclicGroup

namespace PaperLib.Group

/-- `ModularMaximalCyclicGroup 3 0` (order $27$) has irredundant subgroup cover count
$\beta(\mathrm{Mod}_{3, 0}) = 2$. -/
theorem irredundantSubgroupCoverCount_modularMaximalCyclicGroup_three_zero :
    irredundantSubgroupCoverCount (_root_.ModularMaximalCyclicGroup 3 0) = 2 := by
  refine irredundantSubgroupCoverCount_eq_two_iff.mpr ⟨fun hcyc ↦
    _root_.not_isMulCommutative_modularMaximalCyclicGroup_three_zero hcyc.isMulCommutative, ?_⟩
  rw [ModularMaximalCyclicGroup.noncyclicCoverCandidates_three_zero]; exact Nat.card_unique

end PaperLib.Group

namespace PaperLib.QuaternionGroup
open _root_.QuaternionGroup

private lemma not_isCyclic_of_card_four (H : Subgroup (QuaternionGroup 2))
    (h4 : Nat.card H = 4) : ¬ IsCyclic H → False := fun hHnc ↦ by
  obtain ⟨g, hgH, hg2⟩ : ∃ g ∈ H, g ^ 2 ≠ 1 := by
    by_contra! hall
    have hle := Nat.card_le_card_of_injective
      (fun x : H ↦ (⟨x.1, hall x.1 x.2⟩ : {g : QuaternionGroup 2 // g ^ 2 = 1}))
      fun _ _ hxy ↦ Subtype.ext (congrArg (fun u : {g : QuaternionGroup 2 // g ^ 2 = 1} ↦ u.1) hxy)
    rw [h4, natCard_sq_eq_one (by decide)] at hle; omega
  have hg4 : g ^ 4 = 1 := orderOf_dvd_iff_pow_eq_one.mp
    (by have h := orderOf_dvd_natCard (⟨g, hgH⟩ : H); rwa [Subgroup.orderOf_mk, h4] at h)
  exact hHnc (isCyclic_iff_exists_zpowers_eq_top.mpr ⟨⟨g, hgH⟩, Subgroup.eq_top_of_card_eq _
    (by rw [Nat.card_zpowers, Subgroup.orderOf_mk, orderOf_eq_four_of_pow_four hg4 hg2, h4])⟩)

/-- The classical quaternion group `QuaternionGroup 2` ($Q_8$) has irredundant subgroup cover
count $\beta(Q_8) = 1$. -/
theorem irredundantSubgroupCoverCount_two :
    Group.irredundantSubgroupCoverCount (_root_.QuaternionGroup 2) = 1 := by
  have hnc : ¬ IsCyclic (_root_.QuaternionGroup 2) := fun h ↦ by
    have := _root_.QuaternionGroup.isCyclic_iff.mp h; omega
  have hemp : Group.noncyclicCoverCandidates (QuaternionGroup 2) = ∅ := by
    ext H; simp only [Group.mem_noncyclicCoverCandidates_iff, Set.mem_empty_iff_false, iff_false]
    rintro ⟨hHlt, hHnc, _⟩; have ⟨h1, h2⟩ := not_isCyclic_card_ne_one_and_prime hHnc Nat.prime_two
    exact not_isCyclic_of_card_four H ((by decide : ∀ d : Fin 8, (d : ℕ) ∣ 8 → (d : ℕ) ≠ 1 →
      (d : ℕ) ≠ 2 → (d : ℕ) = 4) ⟨Nat.card H, card_lt_of_lt_top hHlt (by rw [nat_card])⟩
      (by have h := H.card_subgroup_dvd_card; rwa [nat_card] at h) h1 h2) hHnc
  have hlo := Group.card_noncyclicCoverCandidates_add_one_le hnc
  have hhi := Group.irredundantSubgroupCoverCount_le_two_pow hnc
  have h0 : Nat.card (Group.noncyclicCoverCandidates (QuaternionGroup 2)) = 0 := by simp [hemp]
  rw [h0] at hlo hhi; omega

/-- Action homomorphism $\mathbb{Z}/3\mathbb{Z} \to \mathrm{Aut}(Q_8)$ induced by the order-$3$
automorphism `QuaternionGroup.rotThreeAut`. -/
@[expose] noncomputable def rotThreeAction :
    Multiplicative (ZMod 3) →* MulAut (QuaternionGroup 2) where
  toFun x := rotThreeAut ^ (Multiplicative.toAdd x).val
  map_one' := by simp
  map_mul' _ _ := by rw [toAdd_mul, IsPGroup.zmod_pow_val_add
    (by simpa only [orderOf_rotThreeAut] using pow_orderOf_eq_one rotThreeAut)]

/-- Function-level unfolding of `QuaternionGroup.rotThreeAction`. -/
theorem rotThreeAction_def :
    (rotThreeAction : Multiplicative (ZMod 3) → MulAut (QuaternionGroup 2)) =
      fun x ↦ rotThreeAut ^ (Multiplicative.toAdd x).val := rfl

/-- Evaluation of `QuaternionGroup.rotThreeAction`. -/
@[simp, grind =] theorem rotThreeAction_apply (x : Multiplicative (ZMod 3)) :
    rotThreeAction x = rotThreeAut ^ (Multiplicative.toAdd x).val := rfl

/-- The semidirect product $Q_8 \rtimes_{\theta} \mathbb{Z}/3\mathbb{Z}$ has order $24$. -/
theorem natCard_semidirect_rotThreeAction :
    Nat.card (QuaternionGroup 2 ⋊[rotThreeAction] Multiplicative (ZMod 3)) = 24 := by
  rw [SemidirectProduct.card, nat_card, Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]

private lemma inr_one_conj_inl_a_one :
    (SemidirectProduct.inr (Multiplicative.ofAdd 1) :
        QuaternionGroup 2 ⋊[rotThreeAction] Multiplicative (ZMod 3)) *
      SemidirectProduct.inl (a 1) * (SemidirectProduct.inr (Multiplicative.ofAdd 1))⁻¹ =
      SemidirectProduct.inl (xa 0) := by
  rw [← SemidirectProduct.inr.map_inv, ← SemidirectProduct.inl_aut, rotThreeAction_apply,
    toAdd_ofAdd, ZMod.val_one, pow_one, rotThreeAut_a_one]

private lemma not_isMulCommutative_semidirect_rotThreeAction :
    ¬ IsMulCommutative (QuaternionGroup 2 ⋊[rotThreeAction] Multiplicative (ZMod 3)) := fun hc ↦
  absurd (SemidirectProduct.inl_injective (inr_one_conj_inl_a_one.symm.trans
    (by rw [hc.1.1 _ (SemidirectProduct.inl (a 1)), mul_inv_cancel_right]))) (by decide)

/-- The semidirect product $Q_8 \rtimes_{\theta} \mathbb{Z}/3\mathbb{Z}$ is non-nilpotent. -/
theorem not_isNilpotent_semidirect_rotThreeAction :
    ¬ _root_.Group.IsNilpotent
        (_root_.QuaternionGroup 2 ⋊[rotThreeAction] Multiplicative (ZMod 3)) := fun _ ↦ by
  let x : _root_.QuaternionGroup 2 ⋊[rotThreeAction] Multiplicative (ZMod 3) :=
    SemidirectProduct.inl (a 1)
  let y : _root_.QuaternionGroup 2 ⋊[rotThreeAction] Multiplicative (ZMod 3) :=
    SemidirectProduct.inr (Multiplicative.ofAdd 1)
  have hx : orderOf x = 4 := (orderOf_injective SemidirectProduct.inl
    SemidirectProduct.inl_injective _).trans orderOf_a_one_two
  have hy : orderOf y = 3 := have : Fact (Nat.Prime 3) := ⟨by decide⟩
    (orderOf_injective SemidirectProduct.inr SemidirectProduct.inr_injective _).trans
      (orderOf_eq_prime (by decide) (by decide))
  exact absurd (SemidirectProduct.inl_injective (inr_one_conj_inl_a_one.symm.trans (by
    rw [(_root_.Group.IsNilpotent.commute_of_orderOf_coprime (x := y) (y := x)
      (by rw [hx, hy]; decide)).eq, mul_inv_cancel_right]))) (by decide)

/-- Explicit isomorphism identifying $Q_8 \rtimes_{\theta} \mathbb{Z}/3\mathbb{Z}$ with
$\mathrm{SL}_2(\mathbb{F}_3)$. -/
noncomputable def semidirectRotThreeActionMulEquivSL2ZModThree :
    (_root_.QuaternionGroup 2 ⋊[rotThreeAction] Multiplicative (ZMod 3)) ≃*
      Matrix.SpecialLinearGroup (Fin 2) (ZMod 3) := by
  let G := _root_.QuaternionGroup 2 ⋊[rotThreeAction] Multiplicative (ZMod 3)
  let SL := Matrix.SpecialLinearGroup (Fin 2) (ZMod 3)
  let I₀ : SL := ⟨Matrix.of ![![1, 1], ![1, 2]], by decide⟩
  let J₀ : SL := ⟨Matrix.of ![![2, 1], ![1, 1]], by decide⟩
  let S : SL := ⟨Matrix.of ![![1, 1], ![0, 1]], by decide⟩
  have ⟨hI4, hJ4, hS3, hJ2⟩ : I₀ ^ 4 = 1 ∧ J₀ ^ 4 = 1 ∧ S ^ 3 = 1 ∧ J₀ ^ 2 = I₀ ^ 2 := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;>
      exact Subtype.ext (by ext i j; fin_cases i <;> fin_cases j <;> decide)
  have ⟨hJI, hSI, hSJ⟩ :
      J₀ * I₀ * J₀⁻¹ = I₀⁻¹ ∧ S * I₀ * S⁻¹ = J₀ ∧ S * J₀ * S⁻¹ = I₀ * J₀ := by
    rw [inv_eq_of_mul_eq_one_right (by rw [← pow_succ']; exact hJ4),
      inv_eq_of_mul_eq_one_right (by rw [← pow_succ']; exact hI4),
      inv_eq_of_mul_eq_one_right (by rw [← pow_succ']; exact hS3)]
    refine ⟨?_, ?_, ?_⟩ <;> exact Subtype.ext (by ext i j; fin_cases i <;> fin_cases j <;> decide)
  let φQ : _root_.QuaternionGroup 2 →* SL := liftHom hI4 hJ2 hJI
  have hφQ_rot : ∀ q : _root_.QuaternionGroup 2, φQ (rotThreeAut q) = S * φQ q * S⁻¹ := fun q ↦
    DFunLike.congr_fun (hom_ext
      (by change φQ (rotThreeAut (a 1)) = S * φQ (a 1) * S⁻¹; dsimp only [φQ]
          rw [rotThreeAut_a_one, liftHom_xa_zero, liftHom_a_one, hSI])
      (by change φQ (rotThreeAut (xa 0)) = S * φQ (xa 0) * S⁻¹; dsimp only [φQ]
          rw [rotThreeAut_xa_zero, show (xa 3 : _root_.QuaternionGroup 2) = a 1 * xa 0 by decide,
            map_mul, liftHom_a_one, liftHom_xa_zero, hSJ]) :
      φQ.comp rotThreeAut.toMonoidHom = (MulAut.conj S).toMonoidHom.comp φQ) q
  let φC : Multiplicative (ZMod 3) →* SL :=
    { toFun := fun x ↦ S ^ (Multiplicative.toAdd x).val, map_one' := by simp
      map_mul' := fun x y ↦ by rw [toAdd_mul, IsPGroup.zmod_pow_val_add hS3] }
  let Ψ : G →* SL := SemidirectProduct.lift φQ φC fun x ↦ MonoidHom.ext fun q ↦ by
    simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulAut.conj_apply,
      rotThreeAction_apply, φC, MonoidHom.coe_mk, OneHom.coe_mk]
    induction (Multiplicative.toAdd x).val generalizing q with | zero => simp | succ k ih =>
      rw [pow_succ', MulAut.mul_apply, hφQ_rot, ih, pow_succ']; group
  have hordI : orderOf I₀ = 4 := orderOf_eq_four_of_pow_four hI4 fun h ↦
    absurd (congrArg (fun M : SL ↦ M.1 0 0) h) (by decide)
  have hφQ_inj : Function.Injective φQ := liftHom_injective hordI hJ2 hJI fun h ↦ by
    obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp h
    rw [← zpow_mod_orderOf, hordI, ← Int.toNat_of_nonneg (Int.emod_nonneg k (by decide)),
      zpow_natCast] at hk
    have hlt : (k % (4 : ℕ)).toNat < 4 := by
      have := Int.emod_lt_of_pos k (by decide : (0 : ℤ) < (4 : ℕ)); omega
    interval_cases (k % (4 : ℕ)).toNat <;> exact absurd (congrArg (fun M : SL ↦ M.1) hk) (by decide)
  have hΨ_inj : Function.Injective Ψ := (injective_iff_map_eq_one Ψ).mpr fun ⟨q, x⟩ hqx ↦ by
    change φQ q * S ^ (Multiplicative.toAdd x).val = 1 at hqx
    have hS4 : (S ^ (Multiplicative.toAdd x).val) ^ 4 = 1 := by
      rw [eq_inv_of_mul_eq_one_right hqx, inv_pow, ← map_pow,
        (by decide : ∀ u : _root_.QuaternionGroup 2, u ^ 4 = 1) q, map_one, inv_one]
    have hx0 : (Multiplicative.toAdd x).val = 0 := by
      have := (Multiplicative.toAdd x).val_lt
      interval_cases (Multiplicative.toAdd x).val
      · rfl
      all_goals exact absurd (congrArg (fun M : SL ↦ M.1) hS4) (by decide)
    exact SemidirectProduct.ext (hφQ_inj (by simpa [hx0] using hqx))
      (Multiplicative.toAdd.injective ((ZMod.val_eq_zero _).mp hx0))
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  have : Finite G := Nat.finite_of_card_ne_zero (by rw [natCard_semidirect_rotThreeAction]; decide)
  let _ := Fintype.ofFinite G; let _ := Fintype.ofFinite SL
  exact MulEquiv.ofBijective Ψ ((Fintype.bijective_iff_injective_and_card Ψ).mpr ⟨hΨ_inj, by
    rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, natCard_semidirect_rotThreeAction,
      Matrix.card_SL_field (n := 2) (𝔽 := ZMod 3), ZMod.card 3, Fin.prod_univ_two]; decide⟩)

/-- Generator images of `PaperLib.QuaternionGroup.semidirectRotThreeActionMulEquivSL2ZModThree`. -/
theorem semidirectRotThreeActionMulEquivSL2ZModThree_eq :
    semidirectRotThreeActionMulEquivSL2ZModThree (SemidirectProduct.inl (a 1)) =
      ⟨Matrix.of ![![1, 1], ![1, 2]], by decide⟩ ∧
    semidirectRotThreeActionMulEquivSL2ZModThree (SemidirectProduct.inl (xa 0)) =
      ⟨Matrix.of ![![2, 1], ![1, 1]], by decide⟩ ∧
    semidirectRotThreeActionMulEquivSL2ZModThree (SemidirectProduct.inr (Multiplicative.ofAdd 1)) =
      ⟨Matrix.of ![![1, 1], ![0, 1]], by decide⟩ := by
  have : Fact (1 < 3) := ⟨by decide⟩; dsimp only [semidirectRotThreeActionMulEquivSL2ZModThree]
  exact ⟨by rw [MulEquiv.ofBijective_apply, SemidirectProduct.lift_inl]; exact liftHom_a_one _ _ _,
    by rw [MulEquiv.ofBijective_apply, SemidirectProduct.lift_inl]; exact liftHom_xa_zero _ _ _,
    by rw [MulEquiv.ofBijective_apply, SemidirectProduct.lift_inr]
       simp only [MonoidHom.coe_mk, OneHom.coe_mk, toAdd_ofAdd, ZMod.val_one]
       exact Subtype.ext (by ext i j; fin_cases i <;> fin_cases j <;> decide)⟩

private noncomputable def comap_inl_mulEquiv
    {K : Subgroup (_root_.QuaternionGroup 2 ⋊[rotThreeAction] Multiplicative (ZMod 3))}
    (hKQ : K ≤ SemidirectProduct.inl.range) : K.comap SemidirectProduct.inl ≃* K where
  toFun x := ⟨SemidirectProduct.inl x.1, x.2⟩
  invFun y := ⟨y.1.left, by
    obtain ⟨q, hq⟩ := hKQ y.2; change SemidirectProduct.inl y.1.left ∈ K
    rw [show SemidirectProduct.inl y.1.left = y.1 by rw [← hq]; rfl]; exact y.2⟩
  left_inv _ := Subtype.ext rfl
  right_inv y := Subtype.ext (by obtain ⟨q, hq⟩ := hKQ y.2; simp [← hq])
  map_mul' _ _ := Subtype.ext (map_mul _ _ _)
private lemma noncyclicCoverCandidates_semidirect_rotThreeAction :
    Group.noncyclicCoverCandidates
        (_root_.QuaternionGroup 2 ⋊[rotThreeAction] Multiplicative (ZMod 3)) =
      {SemidirectProduct.inl.range} := by
  let G := _root_.QuaternionGroup 2 ⋊[rotThreeAction] Multiplicative (ZMod 3)
  let Q : Subgroup G := SemidirectProduct.inl.range
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩; have : Fact (Nat.Prime 3) := ⟨by decide⟩
  have : Finite G := Nat.finite_of_card_ne_zero (by rw [natCard_semidirect_rotThreeAction]; decide)
  have hQ_eq : Q = SemidirectProduct.rightHom.ker := SemidirectProduct.range_inl_eq_ker_rightHom
  have : Q.Normal := hQ_eq ▸ SemidirectProduct.rightHom.normal_ker
  have heQ : _root_.QuaternionGroup 2 ≃* Q := MulEquiv.ofBijective
    (SemidirectProduct.inl.codRestrict Q fun q ↦ ⟨q, rfl⟩) ⟨fun _ _ h ↦
      SemidirectProduct.inl_injective (congrArg Subtype.val h), fun ⟨_, q, rfl⟩ ↦ ⟨q, rfl⟩⟩
  have hcardQ : Nat.card Q = 8 := by rw [← Nat.card_congr heQ.toEquiv, nat_card]
  have hinf_rel : ∀ H : Subgroup G,
      Nat.card ↥(H ⊓ Q) * Nat.card (SemidirectProduct.rightHom.domRestrict H).range = Nat.card H ∧
      Nat.card (SemidirectProduct.rightHom.domRestrict H).range ∣ 3 ∧
      Nat.card ↥(H ⊓ Q) ∣ 8 := fun H ↦ by
    let f := SemidirectProduct.rightHom.domRestrict H
    have hker : Nat.card f.ker = Nat.card ↥(H ⊓ Q) := Nat.card_congr <| Equiv.ofBijective
      (fun x ↦ ⟨x.1.1, x.1.2, hQ_eq ▸ x.2⟩)
      ⟨fun _ _ h ↦ Subtype.ext (Subtype.ext (congrArg (fun u : ↥(H ⊓ Q) ↦ u.1) h)),
        fun ⟨x, hxH, hxQ⟩ ↦ ⟨⟨⟨x, hxH⟩, MonoidHom.mem_ker.mpr (by
          change SemidirectProduct.rightHom x = 1; rwa [← MonoidHom.mem_ker, ← hQ_eq])⟩, rfl⟩⟩
    have hmul := f.ker.card_mul_index; rw [Subgroup.index_ker, hker] at hmul
    have hc := Subgroup.card_subgroup_dvd_card f.range
    rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod] at hc
    exact ⟨hmul, hc, hcardQ ▸ Subgroup.card_dvd_of_le inf_le_right⟩
  have hinf3 : ∀ H : Subgroup G, ∀ c : ℕ, Nat.card H = 3 * c → Nat.card ↥(H ⊓ Q) = c :=
    fun H c hHc ↦ by
      obtain ⟨hmul, hdvd3, hdvd8⟩ := hinf_rel H
      have hr3 : Nat.card (SemidirectProduct.rightHom.domRestrict H).range = 3 :=
        Nat.dvd_antisymm hdvd3
          ((Nat.Coprime.coprime_dvd_right hdvd8 (by decide : Nat.Coprime 3 8)).dvd_of_dvd_mul_left
            (hmul.symm ▸ hHc ▸ dvd_mul_right 3 c))
      rw [hr3, hHc] at hmul; omega
  have hsub8 : ∀ H : Subgroup G, Nat.card H ∣ 8 → H ≤ Q := fun H hH8 g hg ↦ by
    obtain ⟨hmul, hdvd3, _⟩ := hinf_rel H; let f := SemidirectProduct.rightHom.domRestrict H
    have hr1 : Nat.card f.range = 1 := Nat.dvd_one.mp (Nat.dvd_gcd
      (dvd_trans ⟨Nat.card ↥(H ⊓ Q), mul_comm (Nat.card ↥(H ⊓ Q)) _ ▸ hmul.symm⟩ hH8) hdvd3)
    exact hQ_eq ▸ Subgroup.mem_bot.mp
      ((Subgroup.eq_bot_of_card_eq f.range hr1) ▸ (⟨⟨g, hg⟩, rfl⟩ : _ ∈ f.range))
  have hno12 : ∀ H : Subgroup G, Nat.card H ≠ 12 := fun H h12 ↦ by
    have : H.Normal := Subgroup.normal_of_index_eq_two (by
      have hm := H.card_mul_index; rw [h12, natCard_semidirect_rotThreeAction] at hm; omega)
    have hN : (H ⊓ Q).Normal := inferInstance
    let M : Subgroup (_root_.QuaternionGroup 2) := (H ⊓ Q).comap SemidirectProduct.inl
    have hM_idx : M.index = 2 := by
      have hm := M.card_mul_index
      rw [(Nat.card_congr (comap_inl_mulEquiv inf_le_right).toEquiv).trans (hinf3 H 4 h12),
        nat_card] at hm; omega
    exact map_cyclicMaximal_ne_self_of_orderOf_eq_three orderOf_rotThreeAut (M := M)
      (by simpa using (coatom_quaternionTwo_iff M).mp (Subgroup.isCoatom_of_index_prime
        (by rw [hM_idx]; exact Nat.prime_two)))
      (Subgroup.eq_of_le_of_card_ge (fun _ ⟨q, hqM, hqeq⟩ ↦ hqeq ▸ by
        have hc := hN.conj_mem _ hqM (SemidirectProduct.inr (Multiplicative.ofAdd 1))
        rwa [← SemidirectProduct.inr.map_inv, ← SemidirectProduct.inl_aut, rotThreeAction_apply,
          toAdd_ofAdd, ZMod.val_one, pow_one] at hc)
        (Nat.card_congr (rotThreeAut.subgroupMap M).symm.toEquiv).ge)
  have ha2_center : SemidirectProduct.inl (a 2) ∈ Subgroup.center G := by
    rw [Subgroup.mem_center_iff]; rintro ⟨q, x⟩
    have hpr : ∀ m : ℕ, (rotThreeAut ^ m) (a 2) = a 2 := fun m ↦ by
      induction m with | zero => simp | succ m ih =>
        rw [pow_succ', MulAut.mul_apply, ih,
          show (a 2 : _root_.QuaternionGroup 2) = (a 1) ^ 2 by decide, map_pow, rotThreeAut_a_one]
        decide
    apply SemidirectProduct.ext <;>
      simp [rotThreeAction_apply, hpr,
        (by decide : ∀ u : _root_.QuaternionGroup 2, u * a 2 = a 2 * u)]
  ext H; rw [Group.mem_noncyclicCoverCandidates_iff, Set.mem_singleton_iff]
  refine ⟨fun ⟨hHlt, hHnc, _⟩ ↦ ?_, fun heq ↦ ?_⟩
  · have ⟨h1, h2⟩ := not_isCyclic_card_ne_one_and_prime hHnc Nat.prime_two
    have h3 := (not_isCyclic_card_ne_one_and_prime hHnc (by decide : Nat.Prime 3)).2
    rcases (by decide : ∀ d : Fin 24, (d : ℕ) ∣ 24 → (d : ℕ) ≠ 1 → (d : ℕ) ≠ 2 →
        (d : ℕ) ≠ 3 → (d : ℕ) ≠ 12 → (d : ℕ) = 4 ∨ (d : ℕ) = 6 ∨ (d : ℕ) = 8)
        ⟨Nat.card H, card_lt_of_lt_top hHlt natCard_semidirect_rotThreeAction⟩
        (card_dvd_of_card_eq natCard_semidirect_rotThreeAction)
        h1 h2 h3 (hno12 H) with
      (h4 : Nat.card H = 4) | (h6 : Nat.card H = 6) | (h8 : Nat.card H = 8)
    · exfalso; have eH := comap_inl_mulEquiv (hsub8 H (h4 ▸ by decide))
      exact not_isCyclic_of_card_four (H.comap SemidirectProduct.inl)
        ((Nat.card_congr eH.toEquiv).trans h4)
        fun _ ↦ hHnc (isCyclic_of_surjective eH eH.surjective)
    · exfalso
      obtain ⟨z, hz1⟩ := exists_prime_orderOf_dvd_card' (G := (H ⊓ Q).comap SemidirectProduct.inl) 2
        (by rw [(Nat.card_congr (comap_inl_mulEquiv inf_le_right).toEquiv).trans (hinf3 H 2 h6)])
      have ha2H : SemidirectProduct.inl (a 2) ∈ H := ((orderOf_eq_two_iff (n := 2) (by decide)
        (g := z.1)).mp (by rwa [← Subgroup.orderOf_mk z.1 z.2]) ▸ z.2).1
      obtain ⟨y, hy3⟩ := exists_prime_orderOf_dvd_card' (G := H) 3 (by rw [h6]; decide)
      have ha2_ord : orderOf (⟨SemidirectProduct.inl (a 2), ha2H⟩ : H) = 2 := by
        rw [Subgroup.orderOf_mk, orderOf_injective SemidirectProduct.inl
          SemidirectProduct.inl_injective, orderOf_a_two_two]
      exact hHnc (isCyclic_of_orderOf_eq_card (⟨SemidirectProduct.inl (a 2), ha2H⟩ * y) (by
        rw [(show Commute (⟨SemidirectProduct.inl (a 2), ha2H⟩ : H) y from Subtype.ext
          (Subgroup.mem_center_iff.mp ha2_center y.1).symm).orderOf_mul_eq_mul_orderOf_of_coprime
          (by rw [ha2_ord, hy3]; decide), ha2_ord, hy3, h6]))
    · exact Subgroup.eq_of_le_of_card_ge (hsub8 H (h8 ▸ dvd_rfl)) (by rw [h8, hcardQ])
  · rw [heq]
    have hQnc : ¬ IsCyclic Q := fun _ ↦ by
      have := _root_.QuaternionGroup.isCyclic_iff.mp
        (isCyclic_of_surjective heQ.symm heQ.symm.surjective); omega
    let C : Subgroup G := Subgroup.zpowers (SemidirectProduct.inl (a 1 : _root_.QuaternionGroup 2))
    have hC4 : Nat.card C = 4 := by
      rw [Nat.card_zpowers, orderOf_injective SemidirectProduct.inl SemidirectProduct.inl_injective,
        orderOf_a_one_two]
    refine ⟨lt_top_iff_ne_top.mpr fun htop ↦ by
        rw [show Q = ⊤ from htop, Subgroup.card_top, natCard_semidirect_rotThreeAction] at hcardQ
        omega, hQnc, C,
      _root_.Group.isMaximalCyclicSubgroup_iff.mpr ⟨Subgroup.isCyclic_zpowers _, fun K hK hCK ↦ ?_⟩,
      Subgroup.zpowers_le.mpr ⟨a 1, rfl⟩⟩
    have hdvd : Nat.card K ∣ 24 := card_dvd_of_card_eq natCard_semidirect_rotThreeAction
    have hK4 : Nat.card K = 4 := (by decide : ∀ d : Fin 25, (d : ℕ) ∣ 24 → 4 ∣ (d : ℕ) →
        (d : ℕ) ≠ 8 → (d : ℕ) ≠ 12 → (d : ℕ) ≠ 24 → (d : ℕ) = 4)
      ⟨Nat.card K, Nat.lt_succ_of_le (Nat.le_of_dvd (by decide) hdvd)⟩ hdvd
      (hC4 ▸ Subgroup.card_dvd_of_le hCK)
      (fun h8 ↦ hQnc ((Subgroup.eq_of_le_of_card_ge (hsub8 K ((show Nat.card K = 8 from h8) ▸
        dvd_rfl)) (by rw [show Nat.card K = 8 from h8, hcardQ])) ▸ hK)) (hno12 K)
      fun h24 ↦ not_isMulCommutative_semidirect_rotThreeAction <| (Subgroup.topEquiv.isCyclic.mp
        ((Subgroup.eq_top_of_card_eq K (h24.trans natCard_semidirect_rotThreeAction.symm)) ▸
          hK)).isMulCommutative
    exact Subgroup.eq_of_le_of_card_ge hCK (by rw [hC4, hK4])
end PaperLib.QuaternionGroup

namespace PaperLib.Group
/-- $Q_8 \rtimes_{\theta} \mathbb{Z}/3\mathbb{Z}$ has irredundant cover count $\beta = 2$. -/
theorem irredundantSubgroupCoverCount_semidirect_rotThreeAction :
    irredundantSubgroupCoverCount
        (_root_.QuaternionGroup 2 ⋊[QuaternionGroup.rotThreeAction]
          Multiplicative (ZMod 3)) = 2 := by
  have : Finite (_root_.QuaternionGroup 2 ⋊[QuaternionGroup.rotThreeAction]
      Multiplicative (ZMod 3)) :=
    Nat.finite_of_card_ne_zero (by rw [QuaternionGroup.natCard_semidirect_rotThreeAction]; decide)
  refine irredundantSubgroupCoverCount_eq_two_iff.mpr ⟨fun hcyc ↦
    QuaternionGroup.not_isMulCommutative_semidirect_rotThreeAction hcyc.isMulCommutative, ?_⟩
  rw [QuaternionGroup.noncyclicCoverCandidates_semidirect_rotThreeAction]; exact Nat.card_unique

/-- $\mathrm{SL}_2(\mathbb{F}_3)$ has irredundant subgroup cover count $\beta = 2$. -/
theorem irredundantSubgroupCoverCount_sl_two_zmod_three :
    irredundantSubgroupCoverCount (Matrix.SpecialLinearGroup (Fin 2) (ZMod 3)) = 2 := by
  rw [← PaperLib.MulEquiv.irredundantSubgroupCoverCount_eq
    QuaternionGroup.semidirectRotThreeActionMulEquivSL2ZModThree]
  exact irredundantSubgroupCoverCount_semidirect_rotThreeAction
end PaperLib.Group
