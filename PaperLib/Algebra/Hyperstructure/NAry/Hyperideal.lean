module

public import PaperLib.Algebra.Hyperstructure.NAry.Morphism
public import Mathlib.Order.CompleteLattice.Defs
public import Mathlib.Order.Disjoint

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.List.OfFn
import Mathlib.Data.Set.Disjoint
import Mathlib.Order.Zorn

/-!
# Hyperideals, Prime Spectrum, Radical, Primary, and $2$-Absorbing Hyperideals

This module develops the ideal theory of commutative unital Krasner $(m, n)$-hyperrings
(`m, n ≥ 2`), following Mirvakili--Davvaz and Ameri--Norouzi.

## Main declarations
1. **Hyperideals (`Hyperideal`)**: subsets containing `0` and closed under `haddN`, `-`, and
   slotwise `mulN`, with binary reconstruction (`ofBinary`), complete lattice structure
   (`instCompleteLattice`), principal hyperideals (`spanSingleton`), and homomorphic preimages
   (`comap`).
2. **Prime and maximal hyperideals (`IsPrime`, `IsMaximal`)**: equivalence of ideal-tuple,
   elementwise (`isPrime_iff_elem`), and binary slice (`isPrime_iff_mul2`) primality, complement
   multiplicative subsets (`IsPrime.complMultSubset`), `IsMaximal.isPrime`, and Krull's prime
   existence theorem (`exists_prime_le_disjoint`).
3. **Prime radical (`primeRadical`)**: binary-power (`mem_primeRadical_iff_exists_pow_mem`) and
   intrinsic $n$-ary (`mem_primeRadical_iff_nary`) characterizations.
4. **Primary and $2$-absorbing hyperideals (`IsPrimary`, `IsTwoAbsorbing`)**: binary slice
   characterization (`isPrimary_iff_mul2`), `IsPrimary.isPrime_primeRadical`, and
   `IsPrime.isTwoAbsorbing`.
-/

public section

namespace NAryHyperstructure

/-! ### Section 1: Hyperideals and Binary Reconstruction -/

/-- A hyperideal `I` of a commutative unital Krasner `(m, n)`-hyperring `R` is a subset containing
`0` and closed under `m`-ary hyperaddition `haddN`, unary negation `-`, and absorption by `n`-ary
multiplication `mulN` in every coordinate. -/
structure Hyperideal (R : Type*) (m n : ℕ) [CommKrasnerNAryHyperring R m n] where
  /-- Underlying carrier set. -/
  carrier : Set R
  /-- The additive scalar identity `0` belongs to `I`. -/
  zero_mem' : (0 : R) ∈ carrier
  /-- Closure under `m`-ary hyperaddition `haddN`. -/
  haddN_mem' : ∀ x : Fin m → R, (∀ i, x i ∈ carrier) → HasNAryHyperAdd.haddN x ⊆ carrier
  /-- Closure under additive inverses. -/
  neg_mem' : ∀ {x : R}, x ∈ carrier → -x ∈ carrier
  /-- Absorption under `n`-ary multiplication `mulN` in every slot `i`. -/
  mulN_mem' : ∀ (i : Fin n) (x : Fin n → R), x i ∈ carrier → HasNAryMul.mulN x ∈ carrier

namespace Hyperideal

section Basic
variable {R R₁ R₂ : Type*} {m n : ℕ}
variable [CommKrasnerNAryHyperring R m n]
variable [CommKrasnerNAryHyperring R₁ m n] [CommKrasnerNAryHyperring R₂ m n]

/-- `SetLike` instance viewing a `Hyperideal` as a subset of `R`. -/
instance instSetLike : SetLike (Hyperideal R m n) R where
  coe := carrier
  coe_injective I J h := by cases I; cases J; congr

/-- Inclusion partial order on hyperideals of `R`. -/
instance instPartialOrder : PartialOrder (Hyperideal R m n) := .ofSetLike (Hyperideal R m n)

/-- Extensionality for hyperideals: two hyperideals are equal iff they have the same elements. -/
@[ext] theorem ext {I J : Hyperideal R m n} (h : ∀ x, x ∈ I ↔ x ∈ J) : I = J := SetLike.ext h

/-- Zero belongs to every hyperideal. -/
@[simp] theorem zero_mem (I : Hyperideal R m n) : (0 : R) ∈ I := I.zero_mem'

/-- Closure of a hyperideal under `m`-ary hyperaddition `haddN`. -/
theorem haddN_mem (I : Hyperideal R m n) {x : Fin m → R} (hx : ∀ i, x i ∈ I) :
    HasNAryHyperAdd.haddN x ⊆ (I : Set R) := I.haddN_mem' x hx

/-- Closure of a hyperideal under unary negation. -/
theorem neg_mem (I : Hyperideal R m n) {x : R} (hx : x ∈ I) : -x ∈ I := I.neg_mem' hx

/-- Negation invariance of hyperideal membership. -/
@[simp] theorem neg_mem_iff (I : Hyperideal R m n) {x : R} : -x ∈ I ↔ x ∈ I :=
  ⟨fun h ↦ by simpa only [CanonicalNAryHypergroup.neg_neg (H := R) (m := m)] using I.neg_mem h,
    I.neg_mem⟩

/-- Absorption of `n`-ary multiplication `mulN` in coordinate `i`. -/
theorem mulN_mem (I : Hyperideal R m n) (i : Fin n) (x : Fin n → R) (hx : x i ∈ I) :
    HasNAryMul.mulN x ∈ I := I.mulN_mem' i x hx

/-- Closure of a hyperideal under binary slice hyperaddition `add2`. -/
theorem add2_mem (I : Hyperideal R m n) {a b : R} (ha : a ∈ I) (hb : b ∈ I) :
    add2 (m := m) a b ⊆ (I : Set R) := by
  have hm := CanonicalNAryHypergroup.two_le (H := R) (m := m)
  rw [add2_def]; refine I.haddN_mem fun i ↦ ?_
  by_cases h0 : i.1 = 0
  · rw [show i = ⟨0, by omega⟩ from Fin.ext h0, NAryTuple.pair_zero]; exact ha
  · by_cases h1 : i.1 = 1
    · rw [show i = ⟨1, by omega⟩ from Fin.ext h1, NAryTuple.pair_one]; exact hb
    · rw [NAryTuple.pair_of_two_le hm a b 0 (by omega)]; exact I.zero_mem

/-- Left absorption of binary slice multiplication `mul2`. -/
theorem mul2_mem_left (I : Hyperideal R m n) (a : R) {b : R} (hb : b ∈ I) :
    mul2 (m := m) (n := n) a b ∈ I := by
  have hn := KrasnerNAryHyperring.two_le_mul (R := R) (m := m) (n := n)
  rw [mul2_def]; exact I.mulN_mem ⟨1, by omega⟩ _ (by simpa only [NAryTuple.pair_one] using hb)

/-- Right absorption of binary slice multiplication `mul2`. -/
theorem mul2_mem_right (I : Hyperideal R m n) {a : R} (b : R) (ha : a ∈ I) :
    mul2 (m := m) (n := n) a b ∈ I := mul2_comm (m := m) (n := n) b a ▸ I.mul2_mem_left b ha

/-- If `z ∈ add2 a (-b)` with `z ∈ I` and `b ∈ I`, then `a ∈ I`. -/
theorem mem_of_mem_add2_neg (I : Hyperideal R m n) {a b z : R}
    (hz : z ∈ add2 (m := m) a (-b)) (hzI : z ∈ I) (hbI : b ∈ I) : a ∈ I := by
  have ha := (mem_add2_rev (m := m) hz).1
  rw [CanonicalNAryHypergroup.neg_neg (H := R) (m := m)] at ha
  exact I.add2_mem hzI hbI ha

/-- If `z ∈ add2 a b` with `z ∈ I` and `b ∈ I`, then `a ∈ I`. -/
theorem mem_of_mem_add2 (I : Hyperideal R m n) {a b z : R}
    (hz : z ∈ add2 (m := m) a b) (hzI : z ∈ I) (hbI : b ∈ I) : a ∈ I :=
  I.mem_of_mem_add2_neg (by rwa [CanonicalNAryHypergroup.neg_neg (H := R) (m := m)])
    hzI (I.neg_mem hbI)

private lemma haddList_subset_of_add2 {S : Set R} (h0 : (0 : R) ∈ S)
    (hadd : ∀ {a b : R}, a ∈ S → b ∈ S → add2 (m := m) a b ⊆ S) :
    ∀ {l : List (BinarySlice R m n)}, (∀ x ∈ l, x.val ∈ S) → BinarySlice.val '' haddList l ⊆ S
  | [], _ => by
    rintro _ ⟨z, hz, rfl⟩; obtain rfl : z = 0 := by simpa using hz
    exact h0
  | x :: xs, hl => by
    rintro _ ⟨z, hz, rfl⟩
    obtain ⟨y, hy, hzy⟩ := mem_haddLeft_iff.mp (Polygroup.haddList_cons x xs ▸ hz)
    have hyS : y.val ∈ S :=
      haddList_subset_of_add2 h0 hadd (fun u hu ↦ hl u (List.mem_cons_of_mem x hu)) ⟨y, hy, rfl⟩
    exact hadd (hl x List.mem_cons_self) hyS (BinarySlice.mem_hadd_iff.mp hzy)

/-- Closure of a hyperideal under finite hypersums `haddList` in `BinarySlice R m n`. -/
theorem haddList_mem (I : Hyperideal R m n) {l : List (BinarySlice R m n)}
    (hl : ∀ x ∈ l, x.val ∈ I) : BinarySlice.val '' haddList l ⊆ (I : Set R) :=
  haddList_subset_of_add2 I.zero_mem (fun ha hb ↦ I.add2_mem ha hb) hl

/-- Absorption of finite products in `BinarySlice R m n` whenever a factor lies in `I`. -/
theorem finset_prod_mem_of_mem (I : Hyperideal R m n) {ι : Type*} (s : Finset ι) (f : ι → R)
    {i : ι} (hi : i ∈ s) (hfi : f i ∈ I) :
    (∏ j ∈ s, BinarySlice.mk (m := m) (n := n) (f j)).val ∈ I := by
  classical
  rw [← Finset.mul_prod_erase s _ hi, BinarySlice.val_mul, BinarySlice.val_mk]
  exact I.mul2_mem_right _ hfi

/-- Slotwise reproductivity of a hyperideal as an `m`-ary subhypergroup: if `b ∈ I` and all
coordinates `a j` (`j ≠ i`) belong to `I`, then `b ∈ haddN (update a i x)` for some `x ∈ I`. -/
theorem reproductive_mem (I : Hyperideal R m n) (i : Fin m) {a : Fin m → R}
    (ha : ∀ j, j ≠ i → a j ∈ I) {b : R} (hb : b ∈ I) :
    ∃ x ∈ I, b ∈ HasNAryHyperAdd.haddN (Function.update a i x) := by
  let w : Fin m → R := Function.update (fun j ↦ -(a j)) i b
  have hw : ∀ j, w j ∈ I := fun j ↦ by
    by_cases hj : j = i
    · subst hj; simpa [w] using hb
    · simpa [w, hj] using I.neg_mem (ha j hj)
  obtain ⟨x, hx⟩ := NAryHyperop.isTotal_iff.mp
    (CanonicalNAryHypergroup.haddN_nonempty (H := R) (m := m)) w
  have hrev := CanonicalNAryHypergroup.reversible (H := R) (m := m) i hx
  have hw_upd : Function.update (fun j ↦ -(w j)) i x = Function.update a i x := funext fun j ↦ by
    by_cases hj : j = i
    · subst hj; simp
    · simp [w, hj, CanonicalNAryHypergroup.neg_neg (H := R) (m := m)]
  simp only [w, Function.update_self, hw_upd] at hrev
  exact ⟨x, I.haddN_mem hw hx, hrev⟩

/-- Construct a `Hyperideal R m n` from binary slice axioms: `0 ∈ S`, closure under `add2`,
closure under `-`, and left absorption under `mul2`. -/
def ofBinary (S : Set R) (h0 : (0 : R) ∈ S)
    (hadd : ∀ {a b : R}, a ∈ S → b ∈ S → add2 (m := m) a b ⊆ S)
    (hneg : ∀ {a : R}, a ∈ S → -a ∈ S)
    (hmul : ∀ (r : R) {a : R}, a ∈ S → mul2 (m := m) (n := n) r a ∈ S) :
    Hyperideal R m n where
  carrier := S
  zero_mem' := h0
  haddN_mem' x hx := by
    rw [haddN_eq_haddList (m := m) (n := n) x]
    refine haddList_subset_of_add2 (m := m) (n := n) h0 hadd fun u hu ↦ ?_
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hu; exact hx i
  neg_mem' hx := hneg hx
  mulN_mem' i x hxi := by
    classical
    rw [mulN_eq_finset_prod (m := m) (n := n) x,
      ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
      mul_comm, BinarySlice.val_mul, BinarySlice.val_mk]
    exact hmul _ hxi

/-- Membership in `ofBinary S ...` holds iff `x ∈ S`. -/
@[simp] theorem mem_ofBinary {S : Set R} {h0 hadd hneg hmul} {x : R} :
    x ∈ ofBinary (m := m) (n := n) S h0 hadd hneg hmul ↔ x ∈ S := by exact Iff.rfl

/-! ### Section 2: Complete Lattice, Principal Hyperideals, and Preimages -/

/-- The unit (top) hyperideal `⊤` with carrier `Set.univ`. -/
instance instTop : Top (Hyperideal R m n) where
  top := ⟨Set.univ, trivial, fun _ _ _ _ ↦ trivial, fun _ ↦ trivial, fun _ _ _ ↦ trivial⟩

/-- The zero (bottom) hyperideal `⊥` with carrier `{0}`. -/
instance instBot : Bot (Hyperideal R m n) where
  bot := ofBinary {0} rfl (by rintro _ _ rfl rfl; simp)
    (by rintro _ rfl; exact CanonicalNAryHypergroup.neg_zero (H := R) (m := m))
    (by rintro _ _ rfl; simp)

/-- Binary intersection `I ⊓ J` of two hyperideals. -/
instance instInf : Min (Hyperideal R m n) where
  min I J :=
    { carrier := (I : Set R) ∩ (J : Set R)
      zero_mem' := ⟨I.zero_mem, J.zero_mem⟩
      haddN_mem' := fun _ hx _ hz ↦
        ⟨I.haddN_mem (fun i ↦ (hx i).1) hz, J.haddN_mem (fun i ↦ (hx i).2) hz⟩
      neg_mem' := fun hx ↦ ⟨I.neg_mem hx.1, J.neg_mem hx.2⟩
      mulN_mem' := fun i x hx ↦ ⟨I.mulN_mem i x hx.1, J.mulN_mem i x hx.2⟩ }

/-- Arbitrary intersection `sInf s` of a set of hyperideals. -/
instance instInfSet : InfSet (Hyperideal R m n) where
  sInf s :=
    { carrier := ⋂ I ∈ s, (I : Set R)
      zero_mem' := Set.mem_iInter₂.mpr fun I _ ↦ I.zero_mem
      haddN_mem' := fun _ hx _ hz ↦ Set.mem_iInter₂.mpr fun I hI ↦
        I.haddN_mem (fun i ↦ Set.mem_iInter₂.mp (hx i) I hI) hz
      neg_mem' := fun hx ↦ Set.mem_iInter₂.mpr fun I hI ↦
        I.neg_mem (Set.mem_iInter₂.mp hx I hI)
      mulN_mem' := fun i x hx ↦ Set.mem_iInter₂.mpr fun I hI ↦
        I.mulN_mem i x (Set.mem_iInter₂.mp hx I hI) }

/-- Binary hypersum join `I ⊔ J = {x | ∃ a ∈ I, ∃ b ∈ J, x ∈ add2 a b}` of two hyperideals. -/
instance instSup : Max (Hyperideal R m n) where
  max I J := ofBinary {x : R | ∃ a ∈ I, ∃ b ∈ J, x ∈ add2 (m := m) a b}
    ⟨0, I.zero_mem, 0, J.zero_mem, by simp⟩
    (by
      rintro x₁ x₂ ⟨a₁, ha₁, b₁, hb₁, hx₁⟩ ⟨a₂, ha₂, b₂, hb₂, hx₂⟩ z hz
      let I' : Set (BinarySlice R m n) := BinarySlice.mk '' (I : Set R)
      let J' : Set (BinarySlice R m n) := BinarySlice.mk '' (J : Set R)
      have hm1 : BinarySlice.mk (m := m) (n := n) x₁ ∈ haddSet I' J' :=
        Hyperop.mem_hopSet_iff.mpr ⟨⟨a₁⟩, ⟨a₁, ha₁, rfl⟩, ⟨b₁⟩, ⟨b₁, hb₁, rfl⟩,
          BinarySlice.mem_hadd_iff.mpr hx₁⟩
      have hm2 : BinarySlice.mk (m := m) (n := n) x₂ ∈ haddSet I' J' :=
        Hyperop.mem_hopSet_iff.mpr ⟨⟨a₂⟩, ⟨a₂, ha₂, rfl⟩, ⟨b₂⟩, ⟨b₂, hb₂, rfl⟩,
          BinarySlice.mem_hadd_iff.mpr hx₂⟩
      have hz_set : BinarySlice.mk (m := m) (n := n) z ∈
          haddSet (haddSet I' I') (haddSet J' J') := by
        rw [← AddMartyHypergroup.haddSet_assoc, AddMartyHypergroup.haddSet_assoc I' I' J',
          AddCanonicalHypergroup.haddSet_comm I' J', ← AddMartyHypergroup.haddSet_assoc,
          AddMartyHypergroup.haddSet_assoc]
        exact Hyperop.mem_hopSet_iff.mpr ⟨⟨x₁⟩, hm1, ⟨x₂⟩, hm2, BinarySlice.mem_hadd_iff.mpr hz⟩
      obtain ⟨u, hu, v, hv, hzuv⟩ := Hyperop.mem_hopSet_iff.mp hz_set
      obtain ⟨_, ⟨u₁, hu₁, rfl⟩, _, ⟨u₂, hu₂, rfl⟩, hu12⟩ := Hyperop.mem_hopSet_iff.mp hu
      obtain ⟨_, ⟨v₁, hv₁, rfl⟩, _, ⟨v₂, hv₂, rfl⟩, hv12⟩ := Hyperop.mem_hopSet_iff.mp hv
      exact ⟨u.val, I.add2_mem hu₁ hu₂ (BinarySlice.mem_hadd_iff.mp hu12),
        v.val, J.add2_mem hv₁ hv₂ (BinarySlice.mem_hadd_iff.mp hv12),
        BinarySlice.mem_hadd_iff.mp hzuv⟩)
    (by
      rintro x ⟨a, ha, b, hb, hx⟩
      have hneg1 : ∀ u : R, mul2 (m := m) (n := n) (-1) u = -u := fun u ↦ by
        rw [neg_mul2, one_mul2]
      refine ⟨-a, I.neg_mem ha, -b, J.neg_mem hb, ?_⟩
      rw [← hneg1 a, ← hneg1 b, ← mul2_add2 (m := m) (n := n) (-1) a b]
      exact ⟨x, hx, hneg1 x⟩)
    (by
      rintro r x ⟨a, ha, b, hb, hx⟩
      refine ⟨mul2 (m := m) (n := n) r a, I.mul2_mem_left r ha,
        mul2 (m := m) (n := n) r b, J.mul2_mem_left r hb, ?_⟩
      rw [← mul2_add2 (m := m) (n := n) r a b]
      exact ⟨x, hx, rfl⟩)

/-- Arbitrary supremum `sSup s` of a set of hyperideals, defined via `sInf` of upper bounds. -/
instance instSupSet : SupSet (Hyperideal R m n) where
  sSup s := sInf {I : Hyperideal R m n | ∀ J ∈ s, J ≤ I}

/-- Membership in `(⊥ : Hyperideal R m n)` holds iff `x = 0`. -/
@[simp] theorem mem_bot {x : R} : x ∈ (⊥ : Hyperideal R m n) ↔ x = 0 := by exact Iff.rfl

/-- Every element of `R` belongs to `(⊤ : Hyperideal R m n)`. -/
@[simp] theorem mem_top {x : R} : x ∈ (⊤ : Hyperideal R m n) := trivial

/-- Membership in binary infimum `I ⊓ J`. -/
@[simp] theorem mem_inf {I J : Hyperideal R m n} {x : R} : x ∈ I ⊓ J ↔ x ∈ I ∧ x ∈ J := by
  exact Iff.rfl

/-- Membership in `sInf s` is pointwise intersection. -/
@[simp] theorem mem_sInf {s : Set (Hyperideal R m n)} {x : R} :
    x ∈ sInf s ↔ ∀ I ∈ s, x ∈ I := Set.mem_iInter₂

/-- Membership in indexed infimum `⨅ i, I i`. -/
@[simp] theorem mem_iInf {ι : Type*} {I : ι → Hyperideal R m n} {x : R} :
    x ∈ (⨅ i, I i) ↔ ∀ i, x ∈ I i := by simp [iInf, mem_sInf]

/-- Membership in binary supremum `I ⊔ J`: `x ∈ I ⊔ J ↔ ∃ a ∈ I, ∃ b ∈ J, x ∈ add2 a b`. -/
theorem mem_sup_iff {I J : Hyperideal R m n} {x : R} :
    x ∈ I ⊔ J ↔ ∃ a ∈ I, ∃ b ∈ J, x ∈ add2 (m := m) a b := by exact Iff.rfl

/-- Complete lattice structure on `Hyperideal R m n` ordered by inclusion. -/
instance instCompleteLattice : CompleteLattice (Hyperideal R m n) where
  sup := max
  le_sup_left I J a ha := mem_sup_iff.mpr ⟨a, ha, 0, J.zero_mem, by simp⟩
  le_sup_right I J b hb := mem_sup_iff.mpr ⟨0, I.zero_mem, b, hb, by simp⟩
  sup_le _ _ K hIK hJK _ hx := by
    obtain ⟨a, ha, b, hb, hzab⟩ := mem_sup_iff.mp hx; exact K.add2_mem (hIK ha) (hJK hb) hzab
  inf := min
  inf_le_left _ _ _ hx := hx.1
  inf_le_right _ _ _ hx := hx.2
  le_inf _ _ _ h₁ h₂ _ hx := ⟨h₁ hx, h₂ hx⟩
  isLUB_sSup _ :=
    ⟨fun J hJ _ hx ↦ mem_sInf.mpr fun _ hI ↦ hI J hJ hx, fun I hI _ hx ↦ mem_sInf.mp hx I hI⟩
  isGLB_sInf _ :=
    ⟨fun I hI _ hx ↦ mem_sInf.mp hx I hI, fun _ hI _ hx ↦ mem_sInf.mpr fun _ hJ ↦ hI hJ hx⟩
  le_top _ _ _ := trivial
  bot_le I _ hx := mem_bot.mp hx ▸ I.zero_mem

/-- A hyperideal equals `⊤` if and only if it contains `1`. -/
theorem eq_top_iff_one_mem {I : Hyperideal R m n} : I = ⊤ ↔ (1 : R) ∈ I := by
  refine ⟨fun h ↦ h ▸ mem_top, fun h1 ↦ ext fun x ↦ ?_⟩
  simp only [mem_top, iff_true]; exact mul2_one (m := m) (n := n) x ▸ I.mul2_mem_left x h1

/-- A hyperideal is proper (`I ≠ ⊤`) if and only if `1 ∉ I`. -/
theorem ne_top_iff_one_not_mem {I : Hyperideal R m n} : I ≠ ⊤ ↔ (1 : R) ∉ I :=
  eq_top_iff_one_mem.not

/-- The principal hyperideal generated by a single element `a : R`. -/
def spanSingleton (a : R) : Hyperideal R m n :=
  ofBinary {x : R | ∃ r : R, x = mul2 (m := m) (n := n) r a}
    ⟨0, (zero_mul2 a).symm⟩
    (by rintro _ _ ⟨r₁, rfl⟩ ⟨r₂, rfl⟩ z hz; rw [← add2_mul2] at hz; obtain ⟨w, _, rfl⟩ := hz
        exact ⟨w, rfl⟩)
    (by rintro _ ⟨r, rfl⟩; exact ⟨-r, (neg_mul2 r a).symm⟩)
    (by rintro s _ ⟨r, rfl⟩; exact ⟨mul2 (m := m) (n := n) s r, (mul2_assoc s r a).symm⟩)

/-- Membership in `spanSingleton a` holds iff `x = mul2 r a` for some `r : R`. -/
@[simp] theorem mem_spanSingleton {a x : R} :
    x ∈ spanSingleton (m := m) (n := n) a ↔ ∃ r : R, x = mul2 (m := m) (n := n) r a := by
  exact Iff.rfl

/-- Every element `a` belongs to `spanSingleton a`. -/
theorem self_mem_spanSingleton (a : R) : a ∈ spanSingleton (m := m) (n := n) a :=
  ⟨1, (one_mul2 a).symm⟩

/-- `spanSingleton a ≤ I` if and only if `a ∈ I`. -/
theorem spanSingleton_le_iff {a : R} {I : Hyperideal R m n} :
    spanSingleton (m := m) (n := n) a ≤ I ↔ a ∈ I :=
  ⟨fun h ↦ h (self_mem_spanSingleton a), by rintro ha _ ⟨r, rfl⟩; exact I.mul2_mem_left r ha⟩

/-- Preimage of a hyperideal `J` along a homomorphism `k` satisfying `k 0 = 0`. -/
def comap (k : NAryHyperringHom R₁ R₂ m n) (hk0 : k 0 = 0) (J : Hyperideal R₂ m n) :
    Hyperideal R₁ m n where
  carrier := k ⁻¹' (J : Set R₂)
  zero_mem' := by simp [hk0, J.zero_mem]
  haddN_mem' x hx z hz := J.haddN_mem hx (k.map_haddN x ▸ ⟨z, hz, rfl⟩)
  neg_mem' {x} hx := by change k (-x) ∈ J; rw [k.map_neg_of_map_zero hk0]; exact J.neg_mem hx
  mulN_mem' i x hx := by change k (HasNAryMul.mulN x) ∈ J; rw [k.map_mulN]; exact J.mulN_mem i _ hx

/-- Membership in `J.comap k hk0` holds iff `k x ∈ J`. -/
@[simp] theorem mem_comap (k : NAryHyperringHom R₁ R₂ m n) (hk0 : k 0 = 0)
    (J : Hyperideal R₂ m n) {x : R₁} : x ∈ J.comap k hk0 ↔ k x ∈ J := by exact Iff.rfl

end Basic

/-! ### Section 3: Prime Hyperideals -/

section Prime
variable {R : Type*} {m n : ℕ} [CommKrasnerNAryHyperring R m n]

/-- A hyperideal `I` is prime if `I ≠ ⊤` and whenever an `n`-tuple of hyperideals `J` satisfies
`mulN x ∈ I` for all `x ∈ ∏ J i`, we have `J i ≤ I` for some `i : Fin n`. -/
def IsPrime (I : Hyperideal R m n) : Prop :=
  I ≠ ⊤ ∧ ∀ J : Fin n → Hyperideal R m n,
    (∀ x : Fin n → R, (∀ i, x i ∈ J i) → HasNAryMul.mulN x ∈ I) → ∃ i : Fin n, J i ≤ I

/-- Unfolding characterization of `IsPrime`. -/
theorem isPrime_iff {I : Hyperideal R m n} :
    I.IsPrime ↔ I ≠ ⊤ ∧ ∀ J : Fin n → Hyperideal R m n,
      (∀ x : Fin n → R, (∀ i, x i ∈ J i) → HasNAryMul.mulN x ∈ I) → ∃ i : Fin n, J i ≤ I := by
  exact Iff.rfl

/-- Elementwise characterization of `IsPrime`: `I` is prime iff `I ≠ ⊤` and `mulN x ∈ I` implies
`x i ∈ I` for some coordinate `i : Fin n`. -/
theorem isPrime_iff_elem {I : Hyperideal R m n} :
    I.IsPrime ↔ I ≠ ⊤ ∧ ∀ x : Fin n → R, HasNAryMul.mulN x ∈ I → ∃ i : Fin n, x i ∈ I := by
  constructor
  · rintro ⟨hI, hJ⟩; refine ⟨hI, fun x hx ↦ ?_⟩
    obtain ⟨i, hi⟩ := hJ (fun i ↦ spanSingleton (m := m) (n := n) (x i)) (fun y hy ↦ by
      choose r hr using fun i ↦ mem_spanSingleton.mp (hy i)
      have hprod : BinarySlice.mk (m := m) (n := n) (HasNAryMul.mulN y) =
          (∏ i : Fin n, BinarySlice.mk (m := m) (n := n) (r i)) *
            BinarySlice.mk (m := m) (n := n) (HasNAryMul.mulN x) := by
        rw [mulN_eq_finset_prod (m := m) (n := n) y, mulN_eq_finset_prod (m := m) (n := n) x]
        simp only [BinarySlice.mk_val, ← Finset.prod_mul_distrib]
        exact Finset.prod_congr rfl fun i _ ↦ by
          rw [hr i, ← BinarySlice.val_mul ⟨r i⟩ ⟨x i⟩, BinarySlice.mk_val]
      have hval := congrArg BinarySlice.val hprod
      simp only [BinarySlice.val_mul] at hval
      exact hval ▸ I.mul2_mem_left _ hx)
    exact ⟨i, spanSingleton_le_iff.mp hi⟩
  · rintro ⟨hI, helem⟩; refine ⟨hI, fun J hJ ↦ ?_⟩
    by_contra! hnot
    choose x hxJ hxI using fun i ↦ Set.not_subset.mp (hnot i)
    obtain ⟨i, hi⟩ := helem x (hJ x hxJ); exact hxI i hi

/-- Binary slice characterization of `IsPrime`: `I` is prime iff `I ≠ ⊤` and `mul2 a b ∈ I`
implies `a ∈ I ∨ b ∈ I`. -/
theorem isPrime_iff_mul2 {I : Hyperideal R m n} :
    I.IsPrime ↔ I ≠ ⊤ ∧ ∀ a b : R, mul2 (m := m) (n := n) a b ∈ I → a ∈ I ∨ b ∈ I := by
  have hn := KrasnerNAryHyperring.two_le_mul (R := R) (m := m) (n := n)
  rw [isPrime_iff_elem]; constructor
  · rintro ⟨hI, helem⟩
    have h1 : (1 : R) ∉ I := ne_top_iff_one_not_mem.mp hI
    refine ⟨hI, fun a b hab ↦ ?_⟩
    obtain ⟨i, hi⟩ := helem (NAryTuple.pair hn a b 1) (mul2_def (m := m) (n := n) a b ▸ hab)
    by_cases h0 : i.1 = 0
    · left; rwa [show i = ⟨0, by omega⟩ from Fin.ext h0, NAryTuple.pair_zero] at hi
    · by_cases h1' : i.1 = 1
      · right; rwa [show i = ⟨1, by omega⟩ from Fin.ext h1', NAryTuple.pair_one] at hi
      · rw [NAryTuple.pair_of_two_le hn a b 1 (by omega)] at hi; exact (h1 hi).elim
  · rintro ⟨hI, hmul2⟩
    have h1 : (1 : R) ∉ I := ne_top_iff_one_not_mem.mp hI
    refine ⟨hI, fun x hx ↦ ?_⟩
    rw [mulN_eq_finset_prod (m := m) (n := n) x] at hx
    have haux : ∀ t : Finset (Fin n),
        (∏ i ∈ t, BinarySlice.mk (m := m) (n := n) (x i)).val ∈ I → ∃ i ∈ t, x i ∈ I := by
      intro t; classical
      induction t using Finset.induction_on with
      | empty => intro h; exact (h1 (by simpa using h)).elim
      | insert a s ha ih =>
        intro hprod
        rw [Finset.prod_insert ha, BinarySlice.val_mul, BinarySlice.val_mk] at hprod
        exact (hmul2 _ _ hprod).elim (fun haI ↦ ⟨a, Finset.mem_insert_self a s, haI⟩)
          fun hsI ↦ let ⟨i, hi, hiI⟩ := ih hsI; ⟨i, Finset.mem_insert_of_mem hi, hiI⟩
    obtain ⟨i, _, hi⟩ := haux Finset.univ hx; exact ⟨i, hi⟩

/-- The set-theoretic complement `R \ P` of a prime hyperideal `P` as an `n`-ary multiplicative
subset. -/
def IsPrime.complMultSubset {P : Hyperideal R m n} (hP : P.IsPrime) : NAryMultSubset R m n where
  carrier := {x : R | x ∉ P}
  one_mem' := ne_top_iff_one_not_mem.mp hP.1
  mulN_mem' x hx hmem := let ⟨i, hi⟩ := (isPrime_iff_elem.mp hP).2 x hmem; hx i hi

/-- Membership in `hP.complMultSubset` holds iff `x ∉ P`. -/
@[simp] theorem IsPrime.mem_complMultSubset_iff {P : Hyperideal R m n} (hP : P.IsPrime) {x : R} :
    x ∈ hP.complMultSubset ↔ x ∉ P := by exact Iff.rfl

/-! ### Section 4: Maximal Hyperideals and Krull Prime Existence -/

/-- A hyperideal `M` is maximal if `M ≠ ⊤` and there are no hyperideals strictly between `M` and
`⊤`. -/
def IsMaximal (M : Hyperideal R m n) : Prop :=
  M ≠ ⊤ ∧ ∀ I : Hyperideal R m n, M ≤ I → I = M ∨ I = ⊤

/-- Unfolding characterization of `IsMaximal`. -/
theorem isMaximal_iff {M : Hyperideal R m n} :
    M.IsMaximal ↔ M ≠ ⊤ ∧ ∀ I : Hyperideal R m n, M ≤ I → I = M ∨ I = ⊤ := by exact Iff.rfl

/-- Every maximal hyperideal of a commutative unital Krasner `(m, n)`-hyperring is prime. -/
theorem IsMaximal.isPrime {M : Hyperideal R m n} (hM : M.IsMaximal) : M.IsPrime := by
  rw [isPrime_iff_mul2]; refine ⟨hM.1, fun a b hab ↦ ?_⟩
  by_cases ha : a ∈ M
  · exact Or.inl ha
  · right
    let J := M ⊔ spanSingleton (m := m) (n := n) a
    rcases hM.2 J le_sup_left with hEq | hTop
    · have haJ : a ∈ J := (le_sup_right : spanSingleton (m := m) (n := n) a ≤ J)
        (self_mem_spanSingleton a)
      exact (ha (hEq ▸ haJ)).elim
    · obtain ⟨u, hu, _, ⟨r, rfl⟩, h1_mem⟩ := mem_sup_iff.mp (eq_top_iff_one_mem.mp hTop)
      have hb_mem : b ∈ add2 (m := m) (mul2 (m := m) (n := n) u b)
          (mul2 (m := m) (n := n) (mul2 (m := m) (n := n) r a) b) := by
        rw [← add2_mul2 (m := m) (n := n)]; exact ⟨1, h1_mem, one_mul2 (m := m) (n := n) b⟩
      exact M.add2_mem (M.mul2_mem_right b hu)
        (mul2_assoc (m := m) (n := n) r a b ▸ M.mul2_mem_left r hab) hb_mem

/-- Krull's prime existence theorem for `(m, n)`-hyperrings: if `I` is a hyperideal disjoint from
an `n`-ary multiplicative subset `S`, then there exists a prime hyperideal `P ≥ I` disjoint from
`S`. -/
theorem exists_prime_le_disjoint (I : Hyperideal R m n) (S : NAryMultSubset R m n)
    (hdisj : Disjoint (I : Set R) (S : Set R)) :
    ∃ P : Hyperideal R m n, I ≤ P ∧ P.IsPrime ∧ Disjoint (P : Set R) (S : Set R) := by
  let 𝒜 : Set (Hyperideal R m n) :=
    {J : Hyperideal R m n | I ≤ J ∧ Disjoint (J : Set R) (S : Set R)}
  have hchain : ∀ c ⊆ 𝒜, IsChain (· ≤ ·) c → ∀ J₀ ∈ c, ∃ ub ∈ 𝒜, ∀ J ∈ c, J ≤ ub := by
    intro c hc𝒜 hc J₀ hJ₀
    let U : Hyperideal R m n := ofBinary (⋃ J ∈ c, (J : Set R))
      (Set.mem_iUnion₂.mpr ⟨J₀, hJ₀, J₀.zero_mem⟩)
      (by rintro a b ha hb z hz
          obtain ⟨J₁, hJ₁, ha₁⟩ := Set.mem_iUnion₂.mp ha
          obtain ⟨J₂, hJ₂, hb₂⟩ := Set.mem_iUnion₂.mp hb
          rcases hc.total hJ₁ hJ₂ with h12 | h21
          · exact Set.mem_iUnion₂.mpr ⟨J₂, hJ₂, J₂.add2_mem (h12 ha₁) hb₂ hz⟩
          · exact Set.mem_iUnion₂.mpr ⟨J₁, hJ₁, J₁.add2_mem ha₁ (h21 hb₂) hz⟩)
      (fun {_} ha ↦ let ⟨J, hJ, haJ⟩ := Set.mem_iUnion₂.mp ha
        Set.mem_iUnion₂.mpr ⟨J, hJ, J.neg_mem haJ⟩)
      (fun r {_} ha ↦ let ⟨J, hJ, haJ⟩ := Set.mem_iUnion₂.mp ha
        Set.mem_iUnion₂.mpr ⟨J, hJ, J.mul2_mem_left r haJ⟩)
    refine ⟨U, ⟨(hc𝒜 hJ₀).1.trans fun _ hx ↦ Set.mem_iUnion₂.mpr ⟨J₀, hJ₀, hx⟩,
      Set.disjoint_left.mpr fun _ hxU hxS ↦ ?_⟩, fun J hJ _ hx ↦ Set.mem_iUnion₂.mpr ⟨J, hJ, hx⟩⟩
    obtain ⟨J, hJ, hxJ⟩ := Set.mem_iUnion₂.mp hxU
    exact Set.disjoint_left.mp (hc𝒜 hJ).2 hxJ hxS
  obtain ⟨P, hIP, hPmax⟩ := zorn_le_nonempty₀ 𝒜 hchain I ⟨le_rfl, hdisj⟩
  have hPS : Disjoint (P : Set R) (S : Set R) := hPmax.prop.2
  refine ⟨P, hIP, isPrime_iff_mul2.mpr ⟨ne_top_iff_one_not_mem.mpr fun h1P ↦
    Set.disjoint_left.mp hPS h1P S.one_mem, fun a b hab ↦ ?_⟩, hPS⟩
  by_contra! hnot; obtain ⟨haP, hbP⟩ := hnot
  have hex_inter : ∀ {x : R}, x ∉ P →
      ∃ s ∈ S, s ∈ P ⊔ spanSingleton (m := m) (n := n) x := fun {x} hxP ↦ by
    let Jx := P ⊔ spanSingleton (m := m) (n := n) x
    have hxJ : x ∈ Jx := (le_sup_right : spanSingleton (m := m) (n := n) x ≤ Jx)
      (self_mem_spanSingleton x)
    have hnd : ¬ Disjoint (Jx : Set R) (S : Set R) := fun hJd ↦
      hxP (hPmax.le_of_ge ⟨hIP.trans le_sup_left, hJd⟩ le_sup_left hxJ)
    obtain ⟨s, hsJ, hsS⟩ := Set.not_disjoint_iff.mp hnd; exact ⟨s, hsS, hsJ⟩
  obtain ⟨s₁, hs₁S, hs₁⟩ := hex_inter haP
  obtain ⟨s₂, hs₂S, hs₂⟩ := hex_inter hbP
  obtain ⟨p₁, hp₁, _, ⟨r₁, rfl⟩, hs₁_mem⟩ := mem_sup_iff.mp hs₁
  obtain ⟨p₂, hp₂, _, ⟨r₂, rfl⟩, hs₂_mem⟩ := mem_sup_iff.mp hs₂
  have hprod_mem : mul2 (m := m) (n := n) s₁ s₂ ∈
      add2 (m := m) (mul2 (m := m) (n := n) p₁ s₂)
        (mul2 (m := m) (n := n) (mul2 (m := m) (n := n) r₁ a) s₂) := by
    rw [← add2_mul2 (m := m) (n := n)]; exact ⟨s₁, hs₁_mem, rfl⟩
  have hsub2 : mul2 (m := m) (n := n) (mul2 (m := m) (n := n) r₁ a) s₂ ∈ P := by
    have hmem2 : mul2 (m := m) (n := n) (mul2 (m := m) (n := n) r₁ a) s₂ ∈
        add2 (m := m) (mul2 (m := m) (n := n) (mul2 (m := m) (n := n) r₁ a) p₂)
          (mul2 (m := m) (n := n) (mul2 (m := m) (n := n) r₁ a)
            (mul2 (m := m) (n := n) r₂ b)) := by
      rw [← mul2_add2 (m := m) (n := n)]; exact ⟨s₂, hs₂_mem, rfl⟩
    have hcomm4 := congrArg BinarySlice.val
      (mul_mul_mul_comm (BinarySlice.mk (m := m) (n := n) r₁) ⟨a⟩ ⟨r₂⟩ ⟨b⟩)
    simp only [BinarySlice.val_mul] at hcomm4
    exact P.add2_mem (P.mul2_mem_left _ hp₂) (hcomm4 ▸ P.mul2_mem_left _ hab) hmem2
  exact Set.disjoint_left.mp hPS
    (P.add2_mem (P.mul2_mem_right s₂ hp₁) hsub2 hprod_mem) (S.mul2_mem hs₁S hs₂S)

/-! ### Section 5: Prime Radical -/

/-- The prime radical of a hyperideal `I` is the infimum of all prime hyperideals containing `I`. -/
def primeRadical (I : Hyperideal R m n) : Hyperideal R m n :=
  sInf {P : Hyperideal R m n | I ≤ P ∧ P.IsPrime}

/-- Definitional unfolding of `primeRadical`. -/
lemma primeRadical_def (I : Hyperideal R m n) :
    I.primeRadical = sInf {P : Hyperideal R m n | I ≤ P ∧ P.IsPrime} := by rfl

/-- Membership in `I.primeRadical` holds iff `x ∈ P` for every prime hyperideal `P ≥ I`. -/
theorem mem_primeRadical_iff {I : Hyperideal R m n} {x : R} :
    x ∈ I.primeRadical ↔ ∀ P : Hyperideal R m n, I ≤ P → P.IsPrime → x ∈ P :=
  ⟨fun h P hIP hP ↦ mem_sInf.mp h P ⟨hIP, hP⟩, fun h ↦ mem_sInf.mpr fun P ⟨hIP, hP⟩ ↦ h P hIP hP⟩

/-- Every hyperideal is contained in its prime radical. -/
theorem le_primeRadical (I : Hyperideal R m n) : I ≤ I.primeRadical :=
  fun _ hx ↦ mem_primeRadical_iff.mpr fun _ hIP _ ↦ hIP hx

/-- Monotonicity of `primeRadical`. -/
theorem primeRadical_mono {I J : Hyperideal R m n} (h : I ≤ J) :
    I.primeRadical ≤ J.primeRadical :=
  fun _ hx ↦ mem_primeRadical_iff.mpr fun P hJP hP ↦ mem_primeRadical_iff.mp hx P (h.trans hJP) hP

private lemma mem_of_pow_mem_prime {P : Hyperideal R m n} (hP : P.IsPrime) {x : R} :
    ∀ {k : ℕ}, 1 ≤ k → ((BinarySlice.mk (m := m) (n := n) x) ^ k).val ∈ P → x ∈ P
  | 0, hk, _ => by omega
  | 1, _, hxP => by simpa using hxP
  | _ + 2, _, hxP => by
    rw [pow_succ, BinarySlice.val_mul, BinarySlice.val_mk] at hxP
    exact ((isPrime_iff_mul2.mp hP).2 _ _ hxP).elim (mem_of_pow_mem_prime hP (by omega)) id

/-- Binary-power characterization of the prime radical: `x ∈ I.primeRadical` iff `x ^ k ∈ I` in
`BinarySlice R m n` for some `k ≥ 1`. -/
theorem mem_primeRadical_iff_exists_pow_mem {I : Hyperideal R m n} {x : R} :
    x ∈ I.primeRadical ↔
      ∃ k : ℕ, 1 ≤ k ∧ ((BinarySlice.mk (m := m) (n := n) x) ^ k).val ∈ I := by
  constructor
  · intro hx
    by_cases h1 : (1 : R) ∈ I
    · exact ⟨1, le_rfl, by simp [eq_top_iff_one_mem.mpr h1]⟩
    · by_contra! hnot
      let S : NAryMultSubset R m n :=
        { carrier := {y : R | ∃ k : ℕ, y = ((BinarySlice.mk (m := m) (n := n) x) ^ k).val}
          one_mem' := ⟨0, by simp⟩
          mulN_mem' := fun v hv ↦ by
            choose e he using hv; refine ⟨∑ i : Fin n, e i, ?_⟩
            rw [mulN_eq_finset_prod (m := m) (n := n) v, ← Finset.prod_pow_eq_pow_sum]
            congr 1; exact Finset.prod_congr rfl fun i _ ↦ by rw [he i, BinarySlice.mk_val] }
      have hdisj : Disjoint (I : Set R) (S : Set R) := Set.disjoint_left.mpr fun y hyI hyS ↦ by
        obtain ⟨k, rfl⟩ : ∃ k : ℕ, y = ((BinarySlice.mk (m := m) (n := n) x) ^ k).val := hyS
        cases k with
        | zero => exact h1 (by simpa using hyI)
        | succ k => exact hnot (k + 1) (by omega) hyI
      obtain ⟨P, hIP, hP, hPS⟩ := exists_prime_le_disjoint I S hdisj
      exact Set.disjoint_left.mp hPS (mem_primeRadical_iff.mp hx P hIP hP) ⟨1, by simp⟩
  · rintro ⟨k, hk, hxI⟩
    exact mem_primeRadical_iff.mpr fun P hIP hP ↦ mem_of_pow_mem_prime hP hk (hIP hxI)

/-- Intrinsic `n`-ary characterization of `primeRadical`: `x ∈ I.primeRadical` iff either a
right-padded `k`-fold product (`1 ≤ k ≤ n`) lies in `I` or an iterated `n`-ary power
`NAryOp.iter mulN l (x, …, x)` lies in `I`. -/
theorem mem_primeRadical_iff_nary {I : Hyperideal R m n} {x : R} :
    x ∈ I.primeRadical ↔
      (∃ (k : ℕ) (hk : k ≤ n), 1 ≤ k ∧
        HasNAryMul.mulN (NAryTuple.padConst hk 1 (NAryTuple.const k x)) ∈ I) ∨
      (∃ l : ℕ,
        NAryOp.iter (HasNAryMul.mulN (R := R) (n := n)) l
          (NAryTuple.const (l * (n - 1) + 1) x) ∈ I) := by
  have hn := KrasnerNAryHyperring.two_le_mul (R := R) (m := m) (n := n)
  rw [mem_primeRadical_iff_exists_pow_mem]; constructor
  · rintro ⟨k, hk1, hpow⟩
    by_cases hkn : k ≤ n
    · refine Or.inl ⟨k, hkn, hk1, ?_⟩
      rw [mulN_padConst_eq_finset_prod (m := m) (n := n) hkn]
      simpa [NAryTuple.const_def, Finset.prod_const] using hpow
    · refine Or.inr ⟨k, ?_⟩
      rw [mulN_iter_const (m := m) (n := n) k x]
      have hle : k ≤ k * (n - 1) + 1 := by
        have := Nat.mul_le_mul_left k (show 1 ≤ n - 1 by omega); omega
      rw [← Nat.sub_add_cancel hle, pow_add, BinarySlice.val_mul]
      exact I.mul2_mem_left _ hpow
  · rintro (⟨k, hkn, hk1, hpad⟩ | ⟨l, hiter⟩)
    · rw [mulN_padConst_eq_finset_prod (m := m) (n := n) hkn] at hpad
      exact ⟨k, hk1, by simpa [NAryTuple.const_def, Finset.prod_const] using hpad⟩
    · rw [mulN_iter_const (m := m) (n := n) l x] at hiter
      exact ⟨l * (n - 1) + 1, by omega, hiter⟩

/-- A prime hyperideal coincides with its own prime radical. -/
theorem IsPrime.primeRadical_eq {P : Hyperideal R m n} (hP : P.IsPrime) : P.primeRadical = P :=
  le_antisymm (fun _ hx ↦ mem_primeRadical_iff.mp hx P le_rfl hP) P.le_primeRadical

/-- Idempotence of `primeRadical`. -/
@[simp] theorem primeRadical_idem (I : Hyperideal R m n) :
    I.primeRadical.primeRadical = I.primeRadical :=
  le_antisymm
    (fun _ hx ↦ mem_primeRadical_iff.mpr fun P hIP hP ↦
      mem_primeRadical_iff.mp hx P (hP.primeRadical_eq ▸ primeRadical_mono hIP) hP)
    I.primeRadical.le_primeRadical

/-! ### Section 6: Primary and $2$-Absorbing Hyperideals -/

/-- A hyperideal `Q` is primary if `Q ≠ ⊤` and whenever `mulN x ∈ Q` with `x i ∉ Q`, replacing
slot `i` by `1` lands in `Q.primeRadical`. -/
def IsPrimary (Q : Hyperideal R m n) : Prop :=
  Q ≠ ⊤ ∧ ∀ (x : Fin n → R) (i : Fin n),
    HasNAryMul.mulN x ∈ Q → x i ∉ Q → HasNAryMul.mulN (Function.update x i 1) ∈ Q.primeRadical

/-- Unfolding characterization of `IsPrimary`. -/
theorem isPrimary_iff {Q : Hyperideal R m n} :
    Q.IsPrimary ↔ Q ≠ ⊤ ∧ ∀ (x : Fin n → R) (i : Fin n),
      HasNAryMul.mulN x ∈ Q → x i ∉ Q →
        HasNAryMul.mulN (Function.update x i 1) ∈ Q.primeRadical := by exact Iff.rfl

private lemma mulN_eq_mul2_update_one (x : Fin n → R) (i : Fin n) :
    HasNAryMul.mulN x =
      mul2 (m := m) (n := n) (x i) (HasNAryMul.mulN (Function.update x i 1)) := by
  classical
  have h1 : BinarySlice.mk (m := m) (n := n) (HasNAryMul.mulN (Function.update x i 1)) =
      ∏ j ∈ Finset.univ.erase i, BinarySlice.mk (m := m) (n := n) (x j) := by
    rw [mulN_eq_finset_prod (m := m) (n := n) (Function.update x i 1), BinarySlice.mk_val,
      ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i), Function.update_self,
      show BinarySlice.mk (m := m) (n := n) (1 : R) = 1 from rfl, one_mul]
    exact Finset.prod_congr rfl fun j hj ↦ by rw [Function.update_of_ne (Finset.mem_erase.mp hj).1]
  have h2 : BinarySlice.mk (m := m) (n := n) (HasNAryMul.mulN x) =
      BinarySlice.mk (m := m) (n := n) (x i) *
        BinarySlice.mk (m := m) (n := n) (HasNAryMul.mulN (Function.update x i 1)) := by
    rw [h1, mulN_eq_finset_prod (m := m) (n := n) x, BinarySlice.mk_val,
      ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
  exact congrArg BinarySlice.val h2

/-- Binary slice characterization of `IsPrimary`: `Q` is primary iff `Q ≠ ⊤` and `mul2 a b ∈ Q`
with `a ∉ Q` implies `b ∈ Q.primeRadical`. -/
theorem isPrimary_iff_mul2 {Q : Hyperideal R m n} :
    Q.IsPrimary ↔
      Q ≠ ⊤ ∧ ∀ a b : R, mul2 (m := m) (n := n) a b ∈ Q → a ∉ Q → b ∈ Q.primeRadical := by
  have hn := KrasnerNAryHyperring.two_le_mul (R := R) (m := m) (n := n); constructor
  · rintro ⟨hQ, hprim⟩; refine ⟨hQ, fun a b hab ha ↦ ?_⟩
    have h := hprim (NAryTuple.pair hn a b 1) ⟨0, by omega⟩
      (by rwa [← mul2_def]) (by simpa only [NAryTuple.pair_zero] using ha)
    rwa [NAryTuple.update_pair_zero, ← mul2_def, one_mul2] at h
  · rintro ⟨hQ, hmul2⟩; refine ⟨hQ, fun x i hx hxi ↦ ?_⟩
    rw [mulN_eq_mul2_update_one (m := m) (n := n) x i] at hx
    exact hmul2 (x i) (HasNAryMul.mulN (Function.update x i 1)) hx hxi

/-- Every prime hyperideal is primary. -/
theorem IsPrime.isPrimary {P : Hyperideal R m n} (hP : P.IsPrime) : P.IsPrimary :=
  let ⟨hPne, hmul2⟩ := isPrime_iff_mul2.mp hP
  isPrimary_iff_mul2.mpr
    ⟨hPne, fun a b hab ha ↦ P.le_primeRadical ((hmul2 a b hab).resolve_left ha)⟩

/-- The prime radical of any primary hyperideal `Q` is a prime hyperideal. -/
theorem IsPrimary.isPrime_primeRadical {Q : Hyperideal R m n} (hQ : Q.IsPrimary) :
    Q.primeRadical.IsPrime := by
  obtain ⟨hQne, hmul2⟩ := isPrimary_iff_mul2.mp hQ
  rw [isPrime_iff_mul2]; refine ⟨ne_top_iff_one_not_mem.mpr fun h1 ↦ ?_, fun a b hab ↦ ?_⟩
  · obtain ⟨k, _, hk⟩ := mem_primeRadical_iff_exists_pow_mem.mp h1
    rw [show BinarySlice.mk (m := m) (n := n) (1 : R) = 1 from rfl, one_pow] at hk
    exact ne_top_iff_one_not_mem.mp hQne hk
  · by_cases ha : a ∈ Q.primeRadical
    · exact Or.inl ha
    · right; obtain ⟨k, hk1, hpow⟩ := mem_primeRadical_iff_exists_pow_mem.mp hab
      have heq : (BinarySlice.mk (m := m) (n := n) (mul2 (m := m) (n := n) a b)) ^ k =
          (BinarySlice.mk (m := m) (n := n) a) ^ k *
            (BinarySlice.mk (m := m) (n := n) b) ^ k := by
        rw [← BinarySlice.val_mul ⟨a⟩ ⟨b⟩, BinarySlice.mk_val, mul_pow]
      have hmul_pow : mul2 (m := m) (n := n) ((BinarySlice.mk (m := m) (n := n) a) ^ k).val
          ((BinarySlice.mk (m := m) (n := n) b) ^ k).val ∈ Q := by
        simpa only [heq, BinarySlice.val_mul] using hpow
      have ha_pow_not : ((BinarySlice.mk (m := m) (n := n) a) ^ k).val ∉ Q := fun haQ ↦
        ha (mem_primeRadical_iff_exists_pow_mem.mpr ⟨k, hk1, haQ⟩)
      obtain ⟨l, hl1, hlQ⟩ := mem_primeRadical_iff_exists_pow_mem.mp (hmul2 _ _ hmul_pow ha_pow_not)
      rw [BinarySlice.mk_val, ← pow_mul] at hlQ
      exact mem_primeRadical_iff_exists_pow_mem.mpr ⟨k * l, Nat.mul_pos hk1 hl1, hlQ⟩

/-- A hyperideal `I` is `2`-absorbing if `I ≠ ⊤` and `mulN x ∈ I` implies
`mulN (x i, x j, 1, …, 1) ∈ I` for some `i < j` in `Fin n`. -/
def IsTwoAbsorbing (I : Hyperideal R m n) : Prop :=
  I ≠ ⊤ ∧ ∀ x : Fin n → R, HasNAryMul.mulN x ∈ I →
    ∃ i j : Fin n, i < j ∧ HasNAryMul.mulN
      (NAryTuple.pair (KrasnerNAryHyperring.two_le_mul (R := R) (m := m) (n := n))
        (x i) (x j) 1) ∈ I

/-- Unfolding characterization of `IsTwoAbsorbing`. -/
theorem isTwoAbsorbing_iff {I : Hyperideal R m n} :
    I.IsTwoAbsorbing ↔ I ≠ ⊤ ∧ ∀ x : Fin n → R, HasNAryMul.mulN x ∈ I →
      ∃ i j : Fin n, i < j ∧ HasNAryMul.mulN
        (NAryTuple.pair (KrasnerNAryHyperring.two_le_mul (R := R) (m := m) (n := n))
          (x i) (x j) 1) ∈ I := by exact Iff.rfl

/-- Elementwise `mul2` reformulation of `IsTwoAbsorbing`. -/
theorem isTwoAbsorbing_iff_elem_mul2 {I : Hyperideal R m n} :
    I.IsTwoAbsorbing ↔ I ≠ ⊤ ∧ ∀ x : Fin n → R, HasNAryMul.mulN x ∈ I →
      ∃ i j : Fin n, i < j ∧ mul2 (m := m) (n := n) (x i) (x j) ∈ I := by
  simp only [isTwoAbsorbing_iff, mul2_def]

/-- Every prime hyperideal is `2`-absorbing. -/
theorem IsPrime.isTwoAbsorbing {P : Hyperideal R m n} (hP : P.IsPrime) : P.IsTwoAbsorbing := by
  have hn := KrasnerNAryHyperring.two_le_mul (R := R) (m := m) (n := n)
  obtain ⟨hPne, helem⟩ := isPrime_iff_elem.mp hP
  rw [isTwoAbsorbing_iff_elem_mul2]; refine ⟨hPne, fun x hx ↦ ?_⟩
  obtain ⟨k, hk⟩ := helem x hx
  by_cases hk0 : k.1 = 0
  · refine ⟨⟨0, by omega⟩, ⟨1, by omega⟩, by simp, ?_⟩
    rw [show (⟨0, by omega⟩ : Fin n) = k from Fin.ext hk0.symm]; exact P.mul2_mem_right _ hk
  · exact ⟨⟨0, by omega⟩, k, Fin.lt_def.mpr (by simp; omega), P.mul2_mem_left _ hk⟩

/-- At binary multiplication arity `n = 2`, every proper hyperideal is `2`-absorbing. -/
theorem isTwoAbsorbing_two_iff {R : Type*} {m : ℕ} [CommKrasnerNAryHyperring R m 2]
    {I : Hyperideal R m 2} : I.IsTwoAbsorbing ↔ I ≠ ⊤ := by
  rw [isTwoAbsorbing_iff_elem_mul2]
  refine ⟨And.left, fun hI ↦ ⟨hI, fun x hx ↦ ⟨0, 1, by decide, ?_⟩⟩⟩
  have hpair : NAryTuple.pair (KrasnerNAryHyperring.two_le_mul (R := R) (m := m) (n := 2))
      (x 0) (x 1) (1 : R) = x := funext fun
    | ⟨0, _⟩ => NAryTuple.pair_zero _ _ _ _
    | ⟨1, _⟩ => NAryTuple.pair_one _ _ _ _
  rwa [mul2_def, hpair]

end Prime
end Hyperideal
end NAryHyperstructure
end
