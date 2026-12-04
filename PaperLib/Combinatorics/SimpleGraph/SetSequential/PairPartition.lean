module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Set.Lattice.Indexed
public import Mathlib.Data.ZMod.Defs

import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Pair Partitions of Binary Vector Spaces

This module develops pair partitions of the $n$-dimensional binary vector space
$\mathbb{F}_2^n$ (`Fin n → ZMod 2`) into $2^{n-1}$ disjoint pairs summing to a prescribed
target family $v : \mathrm{Fin}(2^{n-1}) \to \mathbb{F}_2^n$, establishing the equivalence with
`Finset` partitions into pairs, the zero-sum necessity condition for $n \ge 2$, and the
Balister–Győri–Schelp (2011) pairing theorem for half-constant paired target families.

## Main declarations

* `PaperLib.ZMod.IsPairPartition`, `PaperLib.ZMod.isPairPartition_def`,
  `PaperLib.ZMod.isPairPartition_iff`, `PaperLib.ZMod.isPairPartition_iff_exists_finset_partition`:
  pair partition predicate via bijective pair parameterization and its equivalence to a partition
  into $2$-element `Finset`s for $n \ge 1$.
* `PaperLib.ZMod.IsPairPartition.ne_zero`, `PaperLib.ZMod.IsPairPartition.sum_eq_zero`: every
  target vector in a pair partition is nonzero, and for $n \ge 2$ the target family sums to zero.
* `PaperLib.ZMod.exists_isPairPartition_of_first_half_eq_of_pair_eq`: Balister–Győri–Schelp (2011)
  pairing theorem, proving `PaperLib.ZMod.IsPairPartition n v` whenever $n \ge 2$, every
  $v_i \ne 0$, the first half $v_0 = \cdots = v_{2^{n-2}-1}$ is constant, and consecutive pairs
  $v_{2i} = v_{2i+1}$ agree.
* `PaperLib.ZMod.not_isPairPartition_zero_mem`,
  `PaperLib.ZMod.not_isPairPartition_of_sum_ne_zero`: sharpness obstructions when a target vector
  vanishes or the sum is nonzero.

## References

* P. N. Balister, E. Győri, and R. H. Schelp, *Coloring vertices and edges of a graph by nonempty
  subsets of a set*, European J. Combin. **32** (2011), no. 4, 533–537.
-/

public section

namespace PaperLib.ZMod

/-! ### Core Definition and `Finset` Partition Equivalence -/

section Core

/-- A family `v : Fin (2 ^ (n - 1)) → Fin n → ZMod 2` admits a **pair partition** if
`Fin n → ZMod 2` can be partitioned into `2 ^ (n - 1)` pairs `(p i, q i)` with `p i + q i = v i`
for every `i`. -/
def IsPairPartition (n : ℕ) (v : Fin (2 ^ (n - 1)) → Fin n → ZMod 2) : Prop :=
  ∃ p q : Fin (2 ^ (n - 1)) → Fin n → ZMod 2,
    Function.Bijective (Sum.elim p q) ∧ ∀ i, p i + q i = v i

/-- Definitional characterization of `PaperLib.ZMod.IsPairPartition`. -/
theorem isPairPartition_def (n : ℕ) (v : Fin (2 ^ (n - 1)) → Fin n → ZMod 2) :
    IsPairPartition n v ↔
      ∃ p q : Fin (2 ^ (n - 1)) → Fin n → ZMod 2,
        Function.Bijective (Sum.elim p q) ∧ ∀ i, p i + q i = v i :=
  Iff.rfl

/-- Logical characterization of `PaperLib.ZMod.IsPairPartition`. -/
@[grind =]
theorem isPairPartition_iff {n : ℕ} {v : Fin (2 ^ (n - 1)) → Fin n → ZMod 2} :
    IsPairPartition n v ↔
      ∃ p q : Fin (2 ^ (n - 1)) → Fin n → ZMod 2,
        Function.Bijective (Sum.elim p q) ∧ ∀ i, p i + q i = v i :=
  Iff.rfl

private lemma neg_eq_self_vec {n : ℕ} (x : Fin n → ZMod 2) : -x = x :=
  funext fun k ↦ _root_.ZMod.neg_eq_self_mod_two (x k)

private lemma add_self_eq_zero_vec {n : ℕ} (x : Fin n → ZMod 2) : x + x = 0 := by
  nth_rw 1 [← neg_eq_self_vec x]
  exact neg_add_cancel x

private lemma add_cancel_right_vec {n : ℕ} (x y : Fin n → ZMod 2) : (x + y) + y = x := by
  rw [add_assoc, add_self_eq_zero_vec, add_zero]

private lemma add_cancel_left_vec {n : ℕ} (x y : Fin n → ZMod 2) : x + (x + y) = y := by
  rw [← add_assoc, add_self_eq_zero_vec, zero_add]

private lemma add_eq_zero_iff_eq_vec {n : ℕ} (x y : Fin n → ZMod 2) : x + y = 0 ↔ x = y := by
  rw [add_eq_zero_iff_eq_neg, neg_eq_self_vec]

private lemma zmod_two_eq_zero_or_one (a : ZMod 2) : a = 0 ∨ a = 1 := by
  fin_cases a
  · exact Or.inl rfl
  · exact Or.inr rfl

private lemma two_mul_pow_sub_one {n : ℕ} (hn : 1 ≤ n) : 2 * 2 ^ (n - 1) = 2 ^ n := by
  rw [← pow_succ', Nat.sub_add_cancel hn]

private lemma card_sum_fin_eq_pow {n : ℕ} (hn : 1 ≤ n) :
    Fintype.card (Fin (2 ^ (n - 1)) ⊕ Fin (2 ^ (n - 1))) =
      Fintype.card (Fin n → ZMod 2) := by
  simp only [Fintype.card_sum, Fintype.card_fin, Fintype.card_fun, _root_.ZMod.card]
  rw [← two_mul, two_mul_pow_sub_one hn]

/-- For `1 ≤ n`, `PaperLib.ZMod.IsPairPartition n v` is equivalent to partitioning `Fin n → ZMod 2`
into a family of `2 ^ (n - 1)` pairwise disjoint `2`-element `Finset`s whose element sums equal
`v i`. -/
theorem isPairPartition_iff_exists_finset_partition {n : ℕ} (hn : 1 ≤ n)
    (v : Fin (2 ^ (n - 1)) → Fin n → ZMod 2) :
    IsPairPartition n v ↔
      ∃ P : Fin (2 ^ (n - 1)) → Finset (Fin n → ZMod 2),
        (∀ i, (P i).card = 2) ∧ Pairwise (fun i j ↦ Disjoint (P i) (P j)) ∧
          (⋃ i, (P i : Set (Fin n → ZMod 2))) = Set.univ ∧ ∀ i, ∑ x ∈ P i, x = v i := by
  classical
  constructor
  · rintro ⟨p, q, hbij, hsum⟩
    have hpq : ∀ i, p i ≠ q i := fun i h ↦
      absurd (hbij.injective (show Sum.elim p q (Sum.inl i) = Sum.elim p q (Sum.inr i) from h))
        Sum.inl_ne_inr
    refine ⟨fun i ↦ {p i, q i}, fun i ↦ Finset.card_pair (hpq i), fun i j hij ↦ ?_,
      Set.eq_univ_iff_forall.mpr fun x ↦ ?_, fun i ↦ ?_⟩
    · dsimp only
      rw [Finset.disjoint_left]
      intro x hxi hxj
      simp only [Finset.mem_insert, Finset.mem_singleton] at hxi hxj
      rcases hxi with rfl | rfl <;> rcases hxj with h | h
      · exact hij (Sum.inl.inj (hbij.injective
          (show Sum.elim p q (Sum.inl i) = Sum.elim p q (Sum.inl j) from h)))
      · exact absurd (hbij.injective
          (show Sum.elim p q (Sum.inl i) = Sum.elim p q (Sum.inr j) from h)) Sum.inl_ne_inr
      · exact absurd (hbij.injective
          (show Sum.elim p q (Sum.inr i) = Sum.elim p q (Sum.inl j) from h)) Sum.inr_ne_inl
      · exact hij (Sum.inr.inj (hbij.injective
          (show Sum.elim p q (Sum.inr i) = Sum.elim p q (Sum.inr j) from h)))
    · obtain ⟨a, ha⟩ := hbij.surjective x
      rw [Set.mem_iUnion]
      rcases a with i | i
      · exact ⟨i, by rw [← ha]; exact Finset.mem_coe.mpr (Finset.mem_insert_self _ _)⟩
      · exact ⟨i, by
          rw [← ha]
          exact Finset.mem_coe.mpr (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))⟩
    · rw [Finset.sum_pair (hpq i), hsum i]
  · rintro ⟨P, hcard, hdisj, -, hsum⟩
    have htwo : ∀ i, ∃ a b, a ≠ b ∧ P i = {a, b} := fun i ↦ Finset.card_eq_two.mp (hcard i)
    let p : Fin (2 ^ (n - 1)) → Fin n → ZMod 2 := fun i ↦ (htwo i).choose
    let q : Fin (2 ^ (n - 1)) → Fin n → ZMod 2 := fun i ↦ (htwo i).choose_spec.choose
    have hpq : ∀ i, p i ≠ q i ∧ P i = {p i, q i} := fun i ↦ (htwo i).choose_spec.choose_spec
    have hp_mem : ∀ i, p i ∈ P i := fun i ↦ by rw [(hpq i).2]; exact Finset.mem_insert_self _ _
    have hq_mem : ∀ i, q i ∈ P i := fun i ↦ by
      rw [(hpq i).2]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
    have hinj : Function.Injective (Sum.elim p q) := by
      intro a b hab
      have hidx : Sum.elim id id a = Sum.elim id id b := by
        by_contra hne
        have hdis := @hdisj _ _ hne
        dsimp only at hdis
        rw [Finset.disjoint_left] at hdis
        rcases a with i | i <;> rcases b with j | j <;> simp only [Sum.elim_inl, Sum.elim_inr,
          id_eq] at hne hab
        · exact hdis (hp_mem i) (by rw [hab]; exact hp_mem j)
        · exact hdis (hp_mem i) (by rw [hab]; exact hq_mem j)
        · exact hdis (hq_mem i) (by rw [hab]; exact hp_mem j)
        · exact hdis (hq_mem i) (by rw [hab]; exact hq_mem j)
      rcases a with i | i <;> rcases b with j | j <;>
        simp only [Sum.elim_inl, Sum.elim_inr, id_eq] at hidx hab
      · subst hidx; rfl
      · subst hidx; exact absurd hab (hpq i).1
      · subst hidx; exact absurd hab.symm (hpq i).1
      · subst hidx; rfl
    refine ⟨p, q, (Fintype.bijective_iff_injective_and_card (Sum.elim p q)).mpr
      ⟨hinj, card_sum_fin_eq_pow hn⟩, fun i ↦ ?_⟩
    rw [← hsum i, (hpq i).2, Finset.sum_pair (hpq i).1]

/-- Every target vector in a pair partition is nonzero. -/
theorem IsPairPartition.ne_zero {n : ℕ} {v : Fin (2 ^ (n - 1)) → Fin n → ZMod 2}
    (hv : IsPairPartition n v) (i : Fin (2 ^ (n - 1))) : v i ≠ 0 := by
  obtain ⟨p, q, hbij, hsum⟩ := hv
  intro h0
  have hpq : p i = q i := (add_eq_zero_iff_eq_vec (p i) (q i)).mp (by rw [hsum i, h0])
  exact absurd (hbij.injective (show Sum.elim p q (Sum.inl i) = Sum.elim p q (Sum.inr i) from hpq))
    Sum.inl_ne_inr

private lemma filter_eq_one_eq_image_add {n : ℕ} (k : Fin n) (d : Fin n → ZMod 2) (hd : d k = 1) :
    Finset.univ.filter (fun x : Fin n → ZMod 2 ↦ x k = 1) =
      (Finset.univ.filter (fun x : Fin n → ZMod 2 ↦ x k = 0)).image (· + d) := by
  ext y
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
  constructor
  · intro hy
    refine ⟨y + d, ?_, add_cancel_right_vec y d⟩
    rw [Pi.add_apply, hy, hd]
    decide
  · rintro ⟨x, hx, rfl⟩
    rw [Pi.add_apply, hx, hd, zero_add]

private lemma sum_univ_fin_vec_eq_zero {n : ℕ} (hn : 2 ≤ n) :
    ∑ x : Fin n → ZMod 2, x = 0 := by
  ext k
  rw [Finset.sum_apply, Pi.zero_apply]
  let k' : Fin n := if k.val = 0 then ⟨1, by omega⟩ else ⟨0, by omega⟩
  have hk' : k' ≠ k := by
    intro h
    have hv := congrArg Fin.val h
    by_cases hk0 : k.val = 0
    · simp only [k', hk0, ↓reduceIte] at hv; omega
    · simp only [k', hk0, ↓reduceIte] at hv; exact hk0 hv.symm
  let d : Fin n → ZMod 2 := Pi.single k' 1
  have hdk' : d k' = 1 := Pi.single_eq_same k' 1
  have hdk : d k = 0 := Pi.single_eq_of_ne hk'.symm 1
  let S₀ : Finset (Fin n → ZMod 2) := Finset.univ.filter (fun x ↦ x k' = 0)
  let S₁ : Finset (Fin n → ZMod 2) := Finset.univ.filter (fun x ↦ x k' = 1)
  have hdisj : Disjoint S₀ S₁ := by
    rw [Finset.disjoint_left]
    intro x hx0 hx1
    simp only [S₀, S₁, Finset.mem_filter, Finset.mem_univ, true_and] at hx0 hx1
    exact zero_ne_one (hx0.symm.trans hx1)
  have huniv : S₀ ∪ S₁ = Finset.univ := by
    ext x
    simp only [S₀, S₁, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    exact zmod_two_eq_zero_or_one (x k')
  have hS₁ : S₁ = S₀.image (· + d) := filter_eq_one_eq_image_add k' d hdk'
  rw [← huniv, Finset.sum_union hdisj, hS₁,
    Finset.sum_image (fun a _ b _ hab ↦ add_right_cancel hab), ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun x _ ↦ ?_
  rw [Pi.add_apply, hdk, add_zero]
  exact add_eq_zero_iff_eq_neg.mpr (_root_.ZMod.neg_eq_self_mod_two (x k)).symm

/-- For `2 ≤ n`, the target vectors of any pair partition sum to zero. -/
theorem IsPairPartition.sum_eq_zero {n : ℕ} {v : Fin (2 ^ (n - 1)) → Fin n → ZMod 2}
    (hn : 2 ≤ n) (hv : IsPairPartition n v) : ∑ i, v i = 0 := by
  obtain ⟨p, q, hbij, hsum⟩ := hv
  calc
    ∑ i, v i = ∑ i, (p i + q i) := Finset.sum_congr rfl fun i _ ↦ (hsum i).symm
    _ = (∑ i, p i) + ∑ i, q i := Finset.sum_add_distrib
    _ = ∑ a : Fin (2 ^ (n - 1)) ⊕ Fin (2 ^ (n - 1)), Sum.elim p q a :=
      (Fintype.sum_sum_type (Sum.elim p q)).symm
    _ = ∑ x : Fin n → ZMod 2, x := Fintype.sum_bijective (Sum.elim p q) hbij _ _ (fun _ ↦ rfl)
    _ = 0 := sum_univ_fin_vec_eq_zero hn

end Core

/-! ### Balister–Győri–Schelp Pairing Theorem -/

section BalisterGyoriSchelp

private lemma card_halfCube_eq {n : ℕ} (hn : 1 ≤ n) (k : Fin n) (d : Fin n → ZMod 2)
    (hd : d k = 1) :
    (Finset.univ.filter (fun x : Fin n → ZMod 2 ↦ x k = 0)).card = 2 ^ (n - 1) := by
  let S₀ : Finset (Fin n → ZMod 2) := Finset.univ.filter (fun x ↦ x k = 0)
  let S₁ : Finset (Fin n → ZMod 2) := Finset.univ.filter (fun x ↦ x k = 1)
  have hdisj : Disjoint S₀ S₁ := by
    rw [Finset.disjoint_left]
    intro x hx0 hx1
    simp only [S₀, S₁, Finset.mem_filter, Finset.mem_univ, true_and] at hx0 hx1
    exact zero_ne_one (hx0.symm.trans hx1)
  have huniv : S₀ ∪ S₁ = Finset.univ := by
    ext x
    simp only [S₀, S₁, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    exact zmod_two_eq_zero_or_one (x k)
  have hS₁ : S₁ = S₀.image (· + d) := filter_eq_one_eq_image_add k d hd
  have hcard1 : S₁.card = S₀.card := by
    rw [hS₁, Finset.card_image_of_injective S₀ (add_left_injective d)]
  have hsum : S₀.card + S₁.card = 2 ^ n := by
    rw [← Finset.card_union_of_disjoint hdisj, huniv, Finset.card_univ, Fintype.card_fun,
      Fintype.card_fin, _root_.ZMod.card]
  have hpow : 2 * 2 ^ (n - 1) = 2 ^ n := two_mul_pow_sub_one hn
  rw [hcard1, ← two_mul, ← hpow] at hsum
  exact Nat.eq_of_mul_eq_mul_left zero_lt_two hsum

private lemma exists_const_pairPartition {n : ℕ} (hn : 1 ≤ n) (v₀ : Fin n → ZMod 2)
    (hv₀ : v₀ ≠ 0) :
    ∃ r s : Fin (2 ^ (n - 1)) → Fin n → ZMod 2,
      Function.Bijective (Sum.elim r s) ∧ ∀ m, r m + s m = v₀ := by
  obtain ⟨k₀, hk₀⟩ := Function.ne_iff.mp hv₀
  have hk₀1 : v₀ k₀ = 1 := (zmod_two_eq_zero_or_one (v₀ k₀)).resolve_left hk₀
  let S₀ : Finset (Fin n → ZMod 2) := Finset.univ.filter (fun x ↦ x k₀ = 0)
  have hcard : Fintype.card S₀ = 2 ^ (n - 1) := by
    rw [Fintype.card_coe]
    exact card_halfCube_eq hn k₀ v₀ hk₀1
  let e : Fin (2 ^ (n - 1)) ≃ S₀ := (Fintype.equivFinOfCardEq hcard).symm
  let r : Fin (2 ^ (n - 1)) → Fin n → ZMod 2 := fun m ↦ (e m).1
  let s : Fin (2 ^ (n - 1)) → Fin n → ZMod 2 := fun m ↦ r m + v₀
  have hinj : Function.Injective (Sum.elim r s) := by
    have hr0 : ∀ m, r m k₀ = 0 := fun m ↦ by
      have hm := (e m).2
      simp only [S₀, Finset.mem_filter, Finset.mem_univ, true_and] at hm
      exact hm
    have hs1 : ∀ m, s m k₀ = 1 := fun m ↦ by
      simp only [s, Pi.add_apply, hr0 m, hk₀1, zero_add]
    intro a b hab
    rcases a with m₁ | m₁ <;> rcases b with m₂ | m₂ <;>
      simp only [Sum.elim_inl, Sum.elim_inr] at hab
    · exact congrArg Sum.inl (e.injective (Subtype.ext hab))
    · exact absurd ((hr0 m₁).symm.trans ((congrFun hab k₀).trans (hs1 m₂))) zero_ne_one
    · exact absurd ((hs1 m₁).symm.trans ((congrFun hab k₀).trans (hr0 m₂))) one_ne_zero
    · exact congrArg Sum.inr (e.injective (Subtype.ext (add_right_cancel hab)))
  refine ⟨r, s, (Fintype.bijective_iff_injective_and_card (Sum.elim r s)).mpr
    ⟨hinj, card_sum_fin_eq_pow hn⟩, fun m ↦ ?_⟩
  exact add_cancel_left_vec (r m) v₀

private lemma pair_eq_of_mem_pair_add_eq {n : ℕ} {a b x v₀ : Fin n → ZMod 2}
    (hab : a + b = v₀) (hx : x ∈ ({a, b} : Finset (Fin n → ZMod 2))) :
    ({x, x + v₀} : Finset (Fin n → ZMod 2)) = {a, b} := by
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx
  rcases hx with rfl | rfl
  · rw [← hab, add_cancel_left_vec]
  · rw [← hab, add_comm _ x, add_cancel_left_vec, Finset.pair_comm]

private lemma compl_erase_erase {α : Type*} [Fintype α] [DecidableEq α] (U : Finset α)
    (a b : α) :
    ((U.erase a).erase b)ᶜ = insert b (insert a Uᶜ) := by
  ext m
  simp only [Finset.mem_compl, Finset.mem_insert, Finset.mem_erase, not_and]
  constructor
  · intro h
    by_cases hmb : m = b
    · exact Or.inl hmb
    · by_cases hma : m = a
      · exact Or.inr (Or.inl hma)
      · exact Or.inr (Or.inr (h hmb hma))
  · rintro (rfl | rfl | hm) hmb hma
    · exact absurd rfl hmb
    · exact absurd rfl hma
    · exact hm

private lemma card_avail_eq {n : ℕ} {r s : Fin (2 ^ (n - 1)) → Fin n → ZMod 2}
    (hbij : Function.Bijective (Sum.elim r s)) (hrs : ∀ m, r m ≠ s m)
    (U : Finset (Fin (2 ^ (n - 1)))) :
    (U.biUnion (fun m ↦ ({r m, s m} : Finset (Fin n → ZMod 2)))).card = 2 * U.card := by
  classical
  rw [Finset.card_biUnion]
  · simp only [Finset.sum_congr rfl fun m _ ↦ Finset.card_pair (hrs m), Finset.sum_const,
      smul_eq_mul, mul_comm]
  · intro m₁ _ m₂ _ hm
    dsimp [Function.onFun]
    rw [Finset.disjoint_left]
    intro x hx₁ hx₂
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx₁ hx₂
    rcases hx₁ with rfl | rfl <;> rcases hx₂ with h | h
    · exact hm (Sum.inl.inj (hbij.injective
        (show Sum.elim r s (Sum.inl m₁) = Sum.elim r s (Sum.inl m₂) from h)))
    · exact absurd (hbij.injective
        (show Sum.elim r s (Sum.inl m₁) = Sum.elim r s (Sum.inr m₂) from h)) Sum.inl_ne_inr
    · exact absurd (hbij.injective
        (show Sum.elim r s (Sum.inr m₁) = Sum.elim r s (Sum.inl m₂) from h)) Sum.inr_ne_inl
    · exact hm (Sum.inr.inj (hbij.injective
        (show Sum.elim r s (Sum.inr m₁) = Sum.elim r s (Sum.inr m₂) from h)))

private lemma step_update_pairPartition {n : ℕ} (hn : 3 ≤ n)
    (v : Fin (2 ^ (n - 1)) → Fin n → ZMod 2) (hne : ∀ i, v i ≠ 0)
    (v₀ : Fin n → ZMod 2) (r s : Fin (2 ^ (n - 1)) → Fin n → ZMod 2)
    (hbij : Function.Bijective (Sum.elim r s)) (hrs_sum : ∀ m, r m + s m = v₀)
    (hv₀ : v₀ ≠ 0) (t : ℕ) (ht : t < 2 ^ (n - 3))
    (U : Finset (Fin (2 ^ (n - 1)))) (hUcard : U.card = 2 ^ (n - 1) - 2 * t)
    (p q : Fin (2 ^ (n - 1)) → Fin n → ZMod 2)
    (j₀ j₁ : Fin (2 ^ (n - 1))) (hj₀₁_ne : j₁ ≠ j₀) (hj₀₁ : v j₁ = v j₀) :
    ∃ a ∈ U, ∃ b ∈ U, b ≠ a ∧
      ∃ p' q' : Fin (2 ^ (n - 1)) → Fin n → ZMod 2,
        p' j₀ + q' j₀ = v j₀ ∧ p' j₁ + q' j₁ = v j₁ ∧
        (∀ j, j ≠ j₀ → j ≠ j₁ → p' j = p j ∧ q' j = q j) ∧
        (({p' j₀, q' j₀} : Finset (Fin n → ZMod 2)) ∪ {p' j₁, q' j₁}) =
          {r a, s a} ∪ {r b, s b} := by
  classical
  have hrs_ne : ∀ m, r m ≠ s m := fun m h ↦
    hv₀ (by rw [← hrs_sum m, h, add_self_eq_zero_vec])
  let M : ℕ := 2 ^ (n - 3)
  have hM1 : 1 ≤ M := Nat.one_le_two_pow
  have hM4 : 2 ^ (n - 1) = 4 * M := by
    rw [show n - 1 = (n - 3) + 2 by omega, pow_add]
    ring
  have hM8 : 2 ^ n = 8 * M := by
    rw [show n = (n - 3) + 3 by omega, pow_add]
    ring
  let avail : Finset (Fin n → ZMod 2) := U.biUnion (fun m ↦ {r m, s m})
  have havail_card : avail.card = 2 ^ n - 4 * t := by
    rw [card_avail_eq hbij hrs_ne U, hUcard]
    omega
  have hcompl_card : availᶜ.card = 4 * t := by
    rw [Finset.card_compl, Fintype.card_fun, Fintype.card_fin, _root_.ZMod.card, havail_card]
    omega
  let w : Fin n → ZMod 2 := v j₀
  let B : Finset (Fin n → ZMod 2) := availᶜ ∪ availᶜ.image (· + w)
  have hBcard : B.card < (Finset.univ : Finset (Fin n → ZMod 2)).card := by
    have h1 : B.card ≤ availᶜ.card + (availᶜ.image (· + w)).card := Finset.card_union_le _ _
    have h2 : (availᶜ.image (· + w)).card ≤ availᶜ.card := Finset.card_image_le
    rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, _root_.ZMod.card, hM8]
    change t < M at ht
    omega
  obtain ⟨x, -, hxB⟩ := Finset.exists_mem_notMem_of_card_lt_card hBcard
  have hx_avail : x ∈ avail := by
    by_contra hx
    exact hxB (Finset.mem_union_left _ (Finset.mem_compl.mpr hx))
  have hxw_avail : x + w ∈ avail := by
    by_contra hxw
    apply hxB
    refine Finset.mem_union_right _ (Finset.mem_image.mpr ⟨x + w, Finset.mem_compl.mpr hxw, ?_⟩)
    exact add_cancel_right_vec x w
  obtain ⟨a, haU, hxa⟩ := Finset.mem_biUnion.mp hx_avail
  obtain ⟨b, hbU, hxwb⟩ := Finset.mem_biUnion.mp hxw_avail
  by_cases hab : a = b
  · subst hab
    have hxw_ne : x ≠ x + w := fun h ↦ hne j₀ (by
      have := congrArg (fun z ↦ x + z) h.symm
      simpa [add_cancel_left_vec, add_self_eq_zero_vec, w] using this)
    have hx1 : ({x, x + w} : Finset (Fin n → ZMod 2)) = {r a, s a} := by
      apply Finset.eq_of_subset_of_card_le
      · intro y hy
        simp only [Finset.mem_insert, Finset.mem_singleton] at hy
        rcases hy with rfl | rfl <;> assumption
      · rw [Finset.card_pair hxw_ne]
        exact Finset.card_le_two
    have hwv₀ : w = v₀ := by
      have hsum_pair : ∑ y ∈ ({x, x + w} : Finset _), y = ∑ y ∈ ({r a, s a} : Finset _), y := by
        rw [hx1]
      rw [Finset.sum_pair hxw_ne, Finset.sum_pair (hrs_ne a), add_cancel_left_vec, hrs_sum a]
        at hsum_pair
      exact hsum_pair
    have hUa_pos : 0 < (U.erase a).card := by
      rw [Finset.card_erase_of_mem haU, hUcard]
      change t < M at ht
      omega
    obtain ⟨b', hb'⟩ := Finset.card_pos.mp hUa_pos
    rw [Finset.mem_erase] at hb'
    refine ⟨a, haU, b', hb'.2, hb'.1,
      fun j ↦ if j = j₀ then r a else if j = j₁ then r b' else p j,
      fun j ↦ if j = j₀ then s a else if j = j₁ then s b' else q j,
      ?_, ?_, ?_, ?_⟩
    · simp only [↓reduceIte, hrs_sum a, hwv₀.symm, w]
    · simp only [hj₀₁_ne, ↓reduceIte, hrs_sum b', hwv₀.symm, hj₀₁, w]
    · intro j hj0 hj1
      simp only [hj0, ↓reduceIte, hj1, and_self]
    · simp only [↓reduceIte, hj₀₁_ne]
  · refine ⟨a, haU, b, hbU, Ne.symm hab,
      fun j ↦ if j = j₀ then x else if j = j₁ then x + v₀ else p j,
      fun j ↦ if j = j₀ then x + w else if j = j₁ then x + w + v₀ else q j,
      ?_, ?_, ?_, ?_⟩
    · simp only [↓reduceIte, add_cancel_left_vec, w]
    · simp only [hj₀₁_ne, ↓reduceIte]
      calc
        (x + v₀) + (x + w + v₀) = (x + x) + (v₀ + v₀) + w := by
          ext k; simp only [Pi.add_apply]; ring
        _ = w := by rw [add_self_eq_zero_vec, add_self_eq_zero_vec, zero_add, zero_add]
        _ = v j₁ := hj₀₁.symm
    · intro j hj0 hj1
      simp only [hj0, ↓reduceIte, hj1, and_self]
    · simp only [↓reduceIte, hj₀₁_ne]
      have hpa : ({x, x + v₀} : Finset (Fin n → ZMod 2)) = {r a, s a} :=
        pair_eq_of_mem_pair_add_eq (hrs_sum a) hxa
      have hpb : ({x + w, x + w + v₀} : Finset (Fin n → ZMod 2)) = {r b, s b} :=
        pair_eq_of_mem_pair_add_eq (hrs_sum b) hxwb
      rw [← hpa, ← hpb]
      ext z
      simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
      tauto

private lemma exists_pairPartition_steps {n : ℕ} (hn : 3 ≤ n)
    (v : Fin (2 ^ (n - 1)) → Fin n → ZMod 2) (hne : ∀ i, v i ≠ 0)
    (hpair : ∀ i : Fin (2 ^ (n - 2)),
      v ⟨2 * i.val, by have := i.isLt; rw [show n - 1 = (n - 2) + 1 by omega, pow_succ']; omega⟩ =
        v ⟨2 * i.val + 1, by
          have := i.isLt; rw [show n - 1 = (n - 2) + 1 by omega, pow_succ']; omega⟩)
    (v₀ : Fin n → ZMod 2) (r s : Fin (2 ^ (n - 1)) → Fin n → ZMod 2)
    (hbij : Function.Bijective (Sum.elim r s)) (hrs_sum : ∀ m, r m + s m = v₀)
    (hv₀ : v₀ ≠ 0) :
    ∀ t ≤ 2 ^ (n - 3),
      ∃ (U : Finset (Fin (2 ^ (n - 1)))) (p q : Fin (2 ^ (n - 1)) → Fin n → ZMod 2),
        U.card = 2 ^ (n - 1) - 2 * t ∧
        (∀ j : Fin (2 ^ (n - 1)), 2 ^ (n - 2) ≤ j.val → j.val < 2 ^ (n - 2) + 2 * t →
          p j + q j = v j) ∧
        (Finset.univ.filter (fun j : Fin (2 ^ (n - 1)) ↦
            2 ^ (n - 2) ≤ j.val ∧ j.val < 2 ^ (n - 2) + 2 * t)).biUnion
            (fun j ↦ ({p j, q j} : Finset (Fin n → ZMod 2))) =
          Uᶜ.biUnion (fun m ↦ ({r m, s m} : Finset (Fin n → ZMod 2))) := by
  classical
  let M : ℕ := 2 ^ (n - 3)
  have hM2 : 2 ^ (n - 2) = 2 * M := by
    rw [show n - 2 = (n - 3) + 1 by omega, pow_succ']
  have hM4 : 2 ^ (n - 1) = 4 * M := by
    rw [show n - 1 = (n - 3) + 2 by omega, pow_add]
    ring
  intro t ht
  induction t with
  | zero =>
    refine ⟨Finset.univ, r, s, by simp, fun j hj1 hj2 ↦ by omega, ?_⟩
    have hfilt : Finset.univ.filter (fun j : Fin (2 ^ (n - 1)) ↦
        2 ^ (n - 2) ≤ j.val ∧ j.val < 2 ^ (n - 2) + 2 * 0) = ∅ := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
      omega
    rw [hfilt, Finset.compl_univ, Finset.biUnion_empty]
  | succ t ih =>
    obtain ⟨U, p, q, hUcard, hsum, hun⟩ := ih (Nat.le_of_succ_le ht)
    have ht_lt : t < M := ht
    let j₀ : Fin (2 ^ (n - 1)) := ⟨2 ^ (n - 2) + 2 * t, by omega⟩
    let j₁ : Fin (2 ^ (n - 1)) := ⟨2 ^ (n - 2) + 2 * t + 1, by omega⟩
    have hj₀₁_ne : j₁ ≠ j₀ := by
      intro h
      have := congrArg Fin.val h
      dsimp [j₀, j₁] at this
      omega
    have hj₀₁ : v j₁ = v j₀ := by
      have hp := hpair ⟨M + t, by omega⟩
      have heq0 : (⟨2 * (M + t), by
          have := (⟨M + t, by omega⟩ : Fin (2 ^ (n - 2))).isLt
          rw [show n - 1 = (n - 2) + 1 by omega, pow_succ']; omega⟩ :
          Fin (2 ^ (n - 1))) = j₀ := Fin.ext (by dsimp [j₀]; omega)
      have heq1 : (⟨2 * (M + t) + 1, by
          have := (⟨M + t, by omega⟩ : Fin (2 ^ (n - 2))).isLt
          rw [show n - 1 = (n - 2) + 1 by omega, pow_succ']; omega⟩ :
          Fin (2 ^ (n - 1))) = j₁ := Fin.ext (by dsimp [j₁]; omega)
      rw [heq0, heq1] at hp
      exact hp.symm
    obtain ⟨a, haU, b, hbU, hba, p', q', hpq0, hpq1, hstay, hpair_union⟩ :=
      step_update_pairPartition hn v hne v₀ r s hbij hrs_sum hv₀ t ht_lt U hUcard p q j₀ j₁
        hj₀₁_ne hj₀₁
    let U' : Finset (Fin (2 ^ (n - 1))) := (U.erase a).erase b
    have hU'card : U'.card = 2 ^ (n - 1) - 2 * (t + 1) := by
      have hb_erase : b ∈ U.erase a := Finset.mem_erase.mpr ⟨hba, hbU⟩
      rw [Finset.card_erase_of_mem hb_erase, Finset.card_erase_of_mem haU, hUcard]
      omega
    let Jt := Finset.univ.filter (fun j : Fin (2 ^ (n - 1)) ↦
      2 ^ (n - 2) ≤ j.val ∧ j.val < 2 ^ (n - 2) + 2 * t)
    let Jt1 := Finset.univ.filter (fun j : Fin (2 ^ (n - 1)) ↦
      2 ^ (n - 2) ≤ j.val ∧ j.val < 2 ^ (n - 2) + 2 * (t + 1))
    have hJt1 : Jt1 = insert j₀ (insert j₁ Jt) := by
      ext j
      simp only [Jt1, Jt, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Fin.ext_iff]
      dsimp [j₀, j₁]
      omega
    refine ⟨U', p', q', hU'card, fun j hj1 hj2 ↦ ?_, ?_⟩
    · have hj_mem : j ∈ Jt1 := by
        simp only [Jt1, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨hj1, hj2⟩
      rw [hJt1] at hj_mem
      simp only [Finset.mem_insert] at hj_mem
      rcases hj_mem with rfl | rfl | hj_old
      · exact hpq0
      · exact hpq1
      · simp only [Jt, Finset.mem_filter, Finset.mem_univ, true_and] at hj_old
        have hne0 : j ≠ j₀ := fun h ↦ by subst h; dsimp [j₀] at hj_old; omega
        have hne1 : j ≠ j₁ := fun h ↦ by subst h; dsimp [j₁] at hj_old; omega
        rw [(hstay j hne0 hne1).1, (hstay j hne0 hne1).2]
        exact hsum j hj_old.1 hj_old.2
    · change Jt1.biUnion (fun j ↦ ({p' j, q' j} : Finset (Fin n → ZMod 2))) =
        U'ᶜ.biUnion (fun m ↦ ({r m, s m} : Finset (Fin n → ZMod 2)))
      have hJt_eq : Jt.biUnion (fun j ↦ ({p' j, q' j} : Finset (Fin n → ZMod 2))) =
          Jt.biUnion (fun j ↦ ({p j, q j} : Finset (Fin n → ZMod 2))) := by
        refine Finset.biUnion_congr rfl fun j hj ↦ ?_
        simp only [Jt, Finset.mem_filter, Finset.mem_univ, true_and] at hj
        have hne0 : j ≠ j₀ := fun h ↦ by subst h; dsimp [j₀] at hj; omega
        have hne1 : j ≠ j₁ := fun h ↦ by subst h; dsimp [j₁] at hj; omega
        rw [(hstay j hne0 hne1).1, (hstay j hne0 hne1).2]
      rw [hJt1, Finset.biUnion_insert, Finset.biUnion_insert, hJt_eq, hun,
        ← Finset.union_assoc, hpair_union]
      rw [show U'ᶜ = insert b (insert a Uᶜ) from compl_erase_erase U a b,
        Finset.biUnion_insert, Finset.biUnion_insert, ← Finset.union_assoc,
        Finset.union_comm ({r a, s a} : Finset _) {r b, s b}]

/-- **Balister–Győri–Schelp pairing theorem**: for `2 ≤ n`, any family `v` of `2 ^ (n - 1)`
nonzero vectors in `Fin n → ZMod 2` such that the first `2 ^ (n - 2)` entries are equal and
every consecutive pair `(v (2i), v (2i + 1))` agrees admits a pair partition. -/
theorem exists_isPairPartition_of_first_half_eq_of_pair_eq (n : ℕ) (hn : 2 ≤ n)
    (v : Fin (2 ^ (n - 1)) → Fin n → ZMod 2) (hne : ∀ i, v i ≠ 0)
    (hfst : ∀ i : Fin (2 ^ (n - 1)), i.val < 2 ^ (n - 2) → v i = v ⟨0, by positivity⟩)
    (hpair : ∀ i : Fin (2 ^ (n - 2)),
      v ⟨2 * i.val, by have := i.isLt; rw [show n - 1 = (n - 2) + 1 by omega, pow_succ']; omega⟩ =
        v ⟨2 * i.val + 1, by
          have := i.isLt; rw [show n - 1 = (n - 2) + 1 by omega, pow_succ']; omega⟩) :
    IsPairPartition n v := by
  classical
  let v₀ : Fin n → ZMod 2 := v ⟨0, by positivity⟩
  have hv₀ : v₀ ≠ 0 := hne ⟨0, by positivity⟩
  obtain ⟨r, s, hbij, hrs_sum⟩ := exists_const_pairPartition (by omega : 1 ≤ n) v₀ hv₀
  rcases Nat.eq_or_lt_of_le hn with rfl | hn3
  · refine ⟨r, s, hbij, fun i ↦ ?_⟩
    rw [hrs_sum i]
    fin_cases i
    · rfl
    · dsimp only
      exact hpair ⟨0, by decide⟩
  · obtain ⟨U, p, q, hUcard, hsum, hun⟩ :=
      exists_pairPartition_steps hn3 v hne hpair v₀ r s hbij hrs_sum hv₀ (2 ^ (n - 3)) le_rfl
    have hM2 : 2 ^ (n - 2) = 2 * 2 ^ (n - 3) := by
      rw [show n - 2 = (n - 3) + 1 by omega, pow_succ']
    have hM4 : 2 ^ (n - 1) = 4 * 2 ^ (n - 3) := by
      rw [show n - 1 = (n - 3) + 2 by omega, pow_add]
      ring
    let J := Finset.univ.filter (fun j : Fin (2 ^ (n - 1)) ↦
      2 ^ (n - 2) ≤ j.val ∧ j.val < 2 ^ (n - 2) + 2 * 2 ^ (n - 3))
    have hJ_eq : J = Finset.univ.filter (fun j : Fin (2 ^ (n - 1)) ↦ 2 ^ (n - 2) ≤ j.val) := by
      ext j
      simp only [J, Finset.mem_filter, Finset.mem_univ, true_and, and_iff_left_iff_imp]
      intro _
      have := j.isLt
      omega
    let Jc : Finset (Fin (2 ^ (n - 1))) := Jᶜ
    have hJc_eq : Jc = Finset.univ.filter (fun j : Fin (2 ^ (n - 1)) ↦ j.val < 2 ^ (n - 2)) := by
      ext j
      simp only [Jc, Finset.mem_compl, hJ_eq, Finset.mem_filter, Finset.mem_univ, true_and, not_le]
    have hJc_card : Jc.card = 2 ^ (n - 2) := by
      rw [← Fintype.card_coe]
      have heq : {j : Fin (2 ^ (n - 1)) // j ∈ Jc} ≃ Fin (2 ^ (n - 2)) :=
        { toFun := fun j ↦ ⟨j.1.val, by
            have h1 := Finset.mem_compl.mp j.2
            simp only [J, Finset.mem_filter, Finset.mem_univ, true_and, not_and] at h1
            have h2 := j.1.isLt
            omega⟩
          invFun := fun k ↦ ⟨⟨k.val, by have := k.isLt; omega⟩, by
            rw [hJc_eq]
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, k.isLt]⟩
          left_inv := fun j ↦ by ext; rfl
          right_inv := fun k ↦ by ext; rfl }
      rw [Fintype.card_congr heq, Fintype.card_fin]
    have hU_card_eq : U.card = 2 ^ (n - 2) := by
      rw [hUcard]
      omega
    let e : {j : Fin (2 ^ (n - 1)) // j ∈ Jc} ≃ {m : Fin (2 ^ (n - 1)) // m ∈ U} :=
      Finset.equivOfCardEq (hJc_card.trans hU_card_eq.symm)
    let p' : Fin (2 ^ (n - 1)) → Fin n → ZMod 2 := fun j ↦
      if hj : j ∈ J then p j else r (e ⟨j, Finset.mem_compl.mpr hj⟩).1
    let q' : Fin (2 ^ (n - 1)) → Fin n → ZMod 2 := fun j ↦
      if hj : j ∈ J then q j else s (e ⟨j, Finset.mem_compl.mpr hj⟩).1
    have hsurj : Function.Surjective (Sum.elim p' q') := by
      intro x
      obtain ⟨a, ha⟩ := hbij.surjective x
      let m : Fin (2 ^ (n - 1)) := Sum.elim id id a
      have hxms : x ∈ ({r m, s m} : Finset (Fin n → ZMod 2)) := by
        rcases a with m' | m'
        · simp only [m, Sum.elim_inl, id_eq, ← ha, Finset.mem_insert, Finset.mem_singleton,
            true_or]
        · simp only [m, Sum.elim_inr, id_eq, ← ha, Finset.mem_insert, Finset.mem_singleton,
            or_true]
      by_cases hmU : m ∈ U
      · let j := (e.symm ⟨m, hmU⟩).1
        have hjJc : j ∈ Jc := (e.symm ⟨m, hmU⟩).2
        have hjJ : j ∉ J := Finset.mem_compl.mp hjJc
        have hej : e ⟨j, hjJc⟩ = ⟨m, hmU⟩ := e.apply_symm_apply ⟨m, hmU⟩
        have hpj : p' j = r m := by simp only [p', hjJ, ↓reduceDIte, hej]
        have hqj : q' j = s m := by simp only [q', hjJ, ↓reduceDIte, hej]
        simp only [Finset.mem_insert, Finset.mem_singleton] at hxms
        rcases hxms with rfl | rfl
        · exact ⟨Sum.inl j, hpj⟩
        · exact ⟨Sum.inr j, hqj⟩
      · have hmUc : m ∈ Uᶜ := Finset.mem_compl.mpr hmU
        have hxU : x ∈ Uᶜ.biUnion (fun m' ↦ ({r m', s m'} : Finset (Fin n → ZMod 2))) :=
          Finset.mem_biUnion.mpr ⟨m, hmUc, hxms⟩
        have hxJ : x ∈ J.biUnion (fun j ↦ ({p j, q j} : Finset (Fin n → ZMod 2))) :=
          hun ▸ hxU
        obtain ⟨j, hjJ, hxj⟩ := Finset.mem_biUnion.mp hxJ
        simp only [Finset.mem_insert, Finset.mem_singleton] at hxj
        rcases hxj with rfl | rfl
        · exact ⟨Sum.inl j, by simp only [Sum.elim_inl, p', hjJ, ↓reduceDIte]⟩
        · exact ⟨Sum.inr j, by simp only [Sum.elim_inr, q', hjJ, ↓reduceDIte]⟩
    refine ⟨p', q', (Fintype.bijective_iff_surjective_and_card (Sum.elim p' q')).mpr
      ⟨hsurj, card_sum_fin_eq_pow (by omega)⟩, fun j ↦ ?_⟩
    by_cases hj : j ∈ J
    · simp only [p', q', hj, ↓reduceDIte]
      have hj' := hj
      simp only [J, Finset.mem_filter, Finset.mem_univ, true_and] at hj'
      exact hsum j hj'.1 hj'.2
    · simp only [p', q', hj, ↓reduceDIte, hrs_sum _]
      have hjc : j ∈ Jc := Finset.mem_compl.mpr hj
      rw [hJc_eq] at hjc
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hjc
      exact (hfst j hjc).symm

end BalisterGyoriSchelp

/-! ### Positive Witnesses and Sharpness Obstructions -/

section Witnesses

/-- Concrete `n = 2` positive witness: the constant family `(1, 1)` admits a pair partition of
`Fin 2 → ZMod 2`. -/
private theorem isPairPartition_two_witness :
    IsPairPartition 2 (fun (_ : Fin (2 ^ (2 - 1))) (_ : Fin 2) ↦ (1 : ZMod 2)) := by
  refine exists_isPairPartition_of_first_half_eq_of_pair_eq 2 (by decide) _ ?_ ?_ ?_
  · intro _ h0
    have h1 := congrFun h0 0
    exact one_ne_zero h1
  · intro _ _; rfl
  · intro _; rfl

/-- Concrete `n = 3` non-constant positive witness for
`PaperLib.ZMod.exists_isPairPartition_of_first_half_eq_of_pair_eq`:
`(1, 0, 0), (1, 0, 0), (0, 1, 0), (0, 1, 0)` admits a pair partition of `Fin 3 → ZMod 2`. -/
private theorem isPairPartition_three_witness :
    IsPairPartition 3 (fun (i : Fin (2 ^ (3 - 1))) (k : Fin 3) ↦
      if i.val < 2 then (if k.val = 0 then (1 : ZMod 2) else 0)
      else (if k.val = 1 then (1 : ZMod 2) else 0)) := by
  refine exists_isPairPartition_of_first_half_eq_of_pair_eq 3 (by decide) _ ?_ ?_ ?_
  · intro i
    fin_cases i <;> decide
  · intro i hi
    have hi2 : i.val < 2 := hi
    ext k
    simp only [hi2, ↓reduceIte, Nat.ofNat_pos]
  · intro i
    fin_cases i <;> decide

/-- Sharpness witness for nonvanishing: any family containing `0` admits no pair partition. -/
theorem not_isPairPartition_zero_mem {n : ℕ} {v : Fin (2 ^ (n - 1)) → Fin n → ZMod 2}
    {i : Fin (2 ^ (n - 1))} (hi : v i = 0) : ¬ IsPairPartition n v :=
  fun hv ↦ hv.ne_zero i hi

/-- Concrete `n = 2` sharpness witness for `not_isPairPartition_zero_mem`: the identically zero
family is constant and consecutive-pair equal and sums to `0`, yet admits no pair partition. -/
private theorem not_isPairPartition_two_zero_witness :
    ¬ IsPairPartition 2 (fun (_ : Fin (2 ^ (2 - 1))) (_ : Fin 2) ↦ (0 : ZMod 2)) :=
  not_isPairPartition_zero_mem (i := ⟨0, by decide⟩) rfl

/-- Sharpness witness for the zero-sum obstruction: for `2 ≤ n`, any family with nonzero sum
admits no pair partition. -/
theorem not_isPairPartition_of_sum_ne_zero {n : ℕ} (hn : 2 ≤ n)
    {v : Fin (2 ^ (n - 1)) → Fin n → ZMod 2} (hsum : ∑ i, v i ≠ 0) :
    ¬ IsPairPartition n v :=
  fun hv ↦ hsum (hv.sum_eq_zero hn)

/-- Concrete `n = 2` sharpness witness for `not_isPairPartition_of_sum_ne_zero`: the nonvanishing
family `(1, 0), (0, 1)` admits no pair partition because its sum `(1, 1)` is nonzero. -/
private theorem not_isPairPartition_two_sum_ne_zero_witness :
    ¬ IsPairPartition 2 (fun (i : Fin (2 ^ (2 - 1))) (k : Fin 2) ↦
      if i.val = k.val then (1 : ZMod 2) else 0) :=
  not_isPairPartition_of_sum_ne_zero (by decide) (by decide)

end Witnesses

end PaperLib.ZMod
