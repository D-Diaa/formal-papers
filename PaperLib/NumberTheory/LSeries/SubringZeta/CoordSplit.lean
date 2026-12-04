module

public import PaperLib.NumberTheory.LSeries.SubringZeta.Irreducible

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Coordinate-Congruence Classes, Idempotent Indicator Lifting, and Coordinate Splitting

This module establishes the algebraic ingredients for Liu's direct-product decomposition of
prime-power-index unital subrings of $\mathbb{Z}^n = (\mathrm{Fin}\ n \to \mathbb{Z})$:

1. **Coordinate-congruence equivalence (`Subring.coordRel`, `Subring.headCoordClass`)**:
   the equivalence relation $i \sim_{S, p} j \iff (\forall x \in S,\ x_i \equiv x_j \pmod{p})$ on
   coordinates $\mathrm{Fin}\ n$, characterizing `Subring.IsIrreducible p`, together with the
   equivalence class $C = [0]_{S, p} \subseteq \mathrm{Fin}\ (n + 1)$.
2. **Idempotent indicator lifting (`Subring.indicator_headCoordClass_mem`)**: whenever
   $S \le \mathbb{Z}^{n+1}$ has additive index $p^e$ for a prime $p$, Hensel-style $p^e$-th power
   lifting produces the exact indicator idempotent $\mathbf{1}_C \in S$.
3. **Coordinate-splitting ring isomorphism (`NumberTheory.coordSplitEquiv`,
   `NumberTheory.ringSplitEquiv`)**: canonical order-preserving coordinate splitting along any
   subset $C \subseteq \mathrm{Fin}\ n$ and the resulting ring isomorphism
   $\mathbb{Z}^n \simeq+* \mathbb{Z}^{|C|} \times \mathbb{Z}^{n - |C|}$, together with direct
   product decomposition of unital subrings containing $(1, 0)$.

## Main declarations

* `Subring.coordRel`, `Subring.coordRel_def`, `Subring.coordRel_iff`,
  `Subring.coordRel_equivalence`, `Subring.isIrreducible_iff_coordRel`,
  `Subring.headCoordClass`, `Subring.headCoordClass_def`, `Subring.mem_headCoordClass`,
  `Subring.zero_mem_headCoordClass`, `Subring.isIrreducible_iff_headCoordClass_eq_univ`.
* `Subring.indicator_headCoordClass_mem`.
* `NumberTheory.coordSplitEquiv`, `NumberTheory.ringSplitEquiv`,
  `NumberTheory.ringSplitEquiv_symm_one_zero`, `NumberTheory.subring_prod_eq_of_one_zero_mem`.
-/

@[expose] public section

namespace Subring

section CoordRel

/-- Two coordinates `i, j : Fin n` are congruent modulo `p` with respect to a subring
`S : Subring (Fin n → ℤ)` if `(x i : ZMod p) = (x j : ZMod p)` for every `x ∈ S`. -/
def coordRel {n : ℕ} (p : ℕ) (S : Subring (Fin n → ℤ)) : Fin n → Fin n → Prop :=
  fun i j ↦ ∀ x ∈ S, (x i : ZMod p) = (x j : ZMod p)

/-- Definitional unfolding of `Subring.coordRel`. -/
theorem coordRel_def {n : ℕ} (p : ℕ) (S : Subring (Fin n → ℤ)) :
    S.coordRel p = fun i j ↦ ∀ x ∈ S, (x i : ZMod p) = (x j : ZMod p) :=
  rfl

/-- Characterization of `Subring.coordRel`. -/
@[simp, grind =]
theorem coordRel_iff {n p : ℕ} {S : Subring (Fin n → ℤ)} {i j : Fin n} :
    S.coordRel p i j ↔ ∀ x ∈ S, (x i : ZMod p) = (x j : ZMod p) :=
  Iff.rfl

/-- Reflexivity, symmetry, and transitivity of `Subring.coordRel p S`. -/
theorem coordRel_equivalence {n : ℕ} (p : ℕ) (S : Subring (Fin n → ℤ)) :
    Equivalence (S.coordRel p) where
  refl _ _ _ := rfl
  symm h x hx := (h x hx).symm
  trans h₁ h₂ x hx := (h₁ x hx).trans (h₂ x hx)

/-- A subring `S : Subring (Fin n → ℤ)` is irreducible at `p` iff every pair of coordinates is
related by `S.coordRel p`. -/
theorem isIrreducible_iff_coordRel {n p : ℕ} {S : Subring (Fin n → ℤ)} :
    S.IsIrreducible p ↔ ∀ i j : Fin n, S.coordRel p i j := by
  rw [Subring.isIrreducible_iff]
  exact ⟨fun h i j x hx ↦ h x hx i j, fun h x hx i j ↦ h i j x hx⟩

/-- The equivalence class of coordinate `0` under `S.coordRel p` in `Fin (n + 1)`. -/
noncomputable def headCoordClass {n : ℕ} (p : ℕ) (S : Subring (Fin (n + 1) → ℤ)) :
    Finset (Fin (n + 1)) :=
  @Finset.filter (Fin (n + 1)) (fun k ↦ S.coordRel p 0 k) (Classical.decPred _) Finset.univ

/-- Definitional unfolding of `Subring.headCoordClass`. -/
theorem headCoordClass_def {n : ℕ} (p : ℕ) (S : Subring (Fin (n + 1) → ℤ)) :
    S.headCoordClass p =
      @Finset.filter (Fin (n + 1)) (fun k ↦ S.coordRel p 0 k) (Classical.decPred _) Finset.univ :=
  rfl

/-- Membership characterization for `Subring.headCoordClass`. -/
@[simp, grind =]
theorem mem_headCoordClass {n p : ℕ} {S : Subring (Fin (n + 1) → ℤ)} {k : Fin (n + 1)} :
    k ∈ S.headCoordClass p ↔ S.coordRel p 0 k := by
  rw [headCoordClass_def]
  simp only [@Finset.mem_filter (Fin (n + 1)) _ (Classical.decPred _), Finset.mem_univ, true_and]

/-- Coordinate `0` always belongs to `S.headCoordClass p`. -/
theorem zero_mem_headCoordClass {n : ℕ} (p : ℕ) (S : Subring (Fin (n + 1) → ℤ)) :
    0 ∈ S.headCoordClass p :=
  mem_headCoordClass.mpr ((coordRel_equivalence p S).refl 0)

/-- A subring `S : Subring (Fin (n + 1) → ℤ)` is irreducible at `p` iff `S.headCoordClass p`
equals `Finset.univ`. -/
theorem isIrreducible_iff_headCoordClass_eq_univ {n p : ℕ} {S : Subring (Fin (n + 1) → ℤ)} :
    S.IsIrreducible p ↔ S.headCoordClass p = Finset.univ := by
  rw [isIrreducible_iff_coordRel, Finset.eq_univ_iff_forall]
  have heqv := coordRel_equivalence p S
  exact ⟨fun h k ↦ mem_headCoordClass.mpr (h 0 k), fun h i j ↦
    heqv.trans (heqv.symm (mem_headCoordClass.mp (h i))) (mem_headCoordClass.mp (h j))⟩

end CoordRel

section IdempotentLifting

private lemma pow_dvd_one_add_mul_pow_sub_one (p m : ℕ) (hm : 1 ≤ m) (q : ℤ) :
    (p : ℤ) ^ (m + 1) ∣ (1 + (p : ℤ) ^ m * q) ^ p - 1 := by
  rcases Nat.eq_zero_or_pos p with rfl | hp
  · simp
  let a : ℤ := (p : ℤ) ^ m * q
  have hsum : (1 + a) ^ p - 1 = ∑ j ∈ Finset.Ico 1 (p + 1), a ^ j * (p.choose j : ℤ) := by
    rw [add_comm 1 a, add_pow, Finset.sum_range_eq_add_Ico _ (Nat.succ_pos p)]
    simp
  rw [hsum]
  refine Finset.dvd_sum fun j hj ↦ ?_
  have hj1 : 1 ≤ j := (Finset.mem_Ico.mp hj).1
  rcases eq_or_lt_of_le hj1 with rfl | hj2
  · simp only [pow_one, Nat.choose_one_right, a]
    exact ⟨q, by rw [pow_succ]; ring⟩
  · have hm_le : m + 1 ≤ m * j := by nlinarith
    have hdvd : (p : ℤ) ^ (m + 1) ∣ a ^ j := by
      rw [show a ^ j = (p : ℤ) ^ (m * j) * q ^ j by simp only [a, mul_pow, ← pow_mul]]
      exact dvd_mul_of_dvd_left (pow_dvd_pow (p : ℤ) hm_le) _
    exact dvd_mul_of_dvd_left hdvd _

private lemma prime_pow_dvd_one_add_mul_pow_sub_one (p e : ℕ) (t : ℤ) :
    (p : ℤ) ^ (e + 1) ∣ (1 + (p : ℤ) * t) ^ (p ^ e) - 1 := by
  induction e with
  | zero => simp
  | succ e ih =>
    obtain ⟨q, hq⟩ := ih
    have hpow : (1 + (p : ℤ) * t) ^ (p ^ (e + 1)) = (1 + (p : ℤ) ^ (e + 1) * q) ^ p := by
      rw [pow_succ, pow_mul, show (1 + (p : ℤ) * t) ^ (p ^ e) = 1 + (p : ℤ) ^ (e + 1) * q by
        linarith]
    rw [hpow]
    exact pow_dvd_one_add_mul_pow_sub_one p (e + 1) (by omega) q

private lemma exists_local_mod_idem {n p : ℕ} (hp : p.Prime) (S : Subring (Fin (n + 1) → ℤ))
    {k : Fin (n + 1)} (hk : k ∉ S.headCoordClass p) :
    ∃ y ∈ S, (∀ r ∈ S.headCoordClass p, (y r : ZMod p) = 1) ∧ (y k : ZMod p) = 0 := by
  rw [mem_headCoordClass, coordRel_iff] at hk
  push Not at hk
  rcases hk with ⟨x, hxS, hxk⟩
  let z : Fin (n + 1) → ℤ := x - (x 0) • (1 : Fin (n + 1) → ℤ)
  have hzS : z ∈ S := S.sub_mem hxS (S.zsmul_mem S.one_mem (x 0))
  have hz_eval : ∀ r : Fin (n + 1), (z r : ZMod p) = (x r : ZMod p) - (x 0 : ZMod p) := fun r ↦ by
    simp [z]
  refine ⟨1 - z ^ (p - 1), S.sub_mem S.one_mem (S.pow_mem hzS (p - 1)), fun r hr ↦ ?_, ?_⟩
  · have hxr : (x 0 : ZMod p) = (x r : ZMod p) := mem_headCoordClass.mp hr x hxS
    have hzr : (z r : ZMod p) = 0 := by rw [hz_eval r, hxr, sub_self]
    have hp1 : p - 1 ≠ 0 := Nat.sub_ne_zero_iff_lt.mpr hp.one_lt
    simp [hzr, zero_pow hp1]
  · have hzk : (z k : ZMod p) ≠ 0 := by
      rw [hz_eval k]
      exact sub_ne_zero.mpr (Ne.symm hxk)
    have hFact : Fact p.Prime := ⟨hp⟩
    simp [ZMod.pow_card_sub_one_eq_one hzk]

private lemma exists_mod_idem_on_subset {n p : ℕ} (hp : p.Prime)
    (S : Subring (Fin (n + 1) → ℤ)) :
    ∀ T : Finset (Fin (n + 1)), T ⊆ (S.headCoordClass p)ᶜ →
      ∃ u ∈ S, (∀ r ∈ S.headCoordClass p, (u r : ZMod p) = 1) ∧
        (∀ k ∈ T, (u k : ZMod p) = 0) := by
  classical
  intro T
  induction T using Finset.induction_on with
  | empty =>
    intro _
    exact ⟨1, S.one_mem, fun _ _ ↦ by simp, fun _ hk ↦ absurd hk (Finset.notMem_empty _)⟩
  | @insert k T hkT ih =>
    intro hsub
    have hk_not : k ∉ S.headCoordClass p :=
      Finset.mem_compl.mp (hsub (Finset.mem_insert_self k T))
    obtain ⟨u, huS, huC, huT⟩ := ih (Finset.Subset.trans (Finset.subset_insert k T) hsub)
    obtain ⟨y, hyS, hyC, hyk⟩ := exists_local_mod_idem hp S hk_not
    refine ⟨u * y, S.mul_mem huS hyS, fun r hr ↦ ?_, fun j hj ↦ ?_⟩
    · simp [huC r hr, hyC r hr]
    · rcases Finset.mem_insert.mp hj with rfl | hjT
      · simp [hyk]
      · simp [huT j hjT]

/-- **Idempotent indicator lifting theorem**: if `p` is prime and `S : Subring (Fin (n + 1) → ℤ)`
has additive index `p ^ e`, then the indicator vector of `S.headCoordClass p` belongs to `S`. -/
theorem indicator_headCoordClass_mem {n p e : ℕ} (hp : p.Prime)
    {S : Subring (Fin (n + 1) → ℤ)} (hS : S.toAddSubgroup.index = p ^ e) :
    (fun k ↦ if k ∈ S.headCoordClass p then (1 : ℤ) else 0) ∈ S := by
  let C := S.headCoordClass p
  obtain ⟨u, huS, huC, huCc⟩ := exists_mod_idem_on_subset hp S Cᶜ Finset.Subset.rfl
  let ind : Fin (n + 1) → ℤ := fun k ↦ if k ∈ C then 1 else 0
  let v : Fin (n + 1) → ℤ := u ^ (p ^ e)
  have hvS : v ∈ S := S.pow_mem huS (p ^ e)
  have hker : ind - v ∈ (NumberTheory.modRingHom (n + 1) (p ^ e)).toAddMonoidHom.ker := by
    rw [NumberTheory.mem_ker_modRingHom_iff]
    intro k
    by_cases hk : k ∈ C
    · have hk_mod : (u k : ZMod p) = 1 := huC k hk
      have hdvd : (p : ℤ) ∣ u k - 1 := by
        rw [← ZMod.intCast_eq_intCast_iff_dvd_sub]
        simpa using hk_mod.symm
      obtain ⟨t, ht⟩ := hdvd
      have huk_eq : u k = 1 + (p : ℤ) * t := by linarith
      have hdvd_e1 : (p : ℤ) ^ (e + 1) ∣ (u k) ^ (p ^ e) - 1 := by
        rw [huk_eq]
        exact prime_pow_dvd_one_add_mul_pow_sub_one p e t
      have hdvd_e : (p : ℤ) ^ e ∣ (u k) ^ (p ^ e) - 1 :=
        dvd_trans (pow_dvd_pow (p : ℤ) (Nat.le_succ e)) hdvd_e1
      have hwk : (ind - v) k = -((u k) ^ (p ^ e) - 1) := by
        simp [ind, v, hk]
      rw [hwk]
      simpa using dvd_neg.mpr hdvd_e
    · have hk_mod : (u k : ZMod p) = 0 := huCc k (Finset.mem_compl.mpr hk)
      have hdvd : (p : ℤ) ∣ u k := (ZMod.intCast_zmod_eq_zero_iff_dvd (u k) p).mp hk_mod
      obtain ⟨t, ht⟩ := hdvd
      have he_le : e ≤ p ^ e :=
        le_trans (Nat.lt_two_pow_self (n := e)).le (Nat.pow_le_pow_left hp.two_le e)
      have hdvd_pe : (p : ℤ) ^ e ∣ (u k) ^ (p ^ e) := by
        rw [ht, mul_pow]
        exact dvd_mul_of_dvd_left (pow_dvd_pow (p : ℤ) he_le) _
      have hwk : (ind - v) k = -(u k) ^ (p ^ e) := by
        simp [ind, v, hk]
      rw [hwk]
      simpa using dvd_neg.mpr hdvd_pe
  have hsub_mem : ind - v ∈ S := NumberTheory.ker_modRingHom_le_of_index_eq hS hker
  have hind_eq : ind = (ind - v) + v := (sub_add_cancel ind v).symm
  change ind ∈ S
  rw [hind_eq]
  exact S.add_mem hsub_mem hvS

end IdempotentLifting

end Subring

namespace NumberTheory

section SplittingEquiv

/-- Order-preserving disjoint splitting equivalence `Fin C.card ⊕ Fin (n - C.card) ≃ Fin n`
induced by `Finset.orderIsoOfFin` on `C` and `Cᶜ`. -/
def coordSplitEquiv {n : ℕ} (C : Finset (Fin n)) : Fin C.card ⊕ Fin (n - C.card) ≃ Fin n where
  toFun
    | Sum.inl i => C.orderEmbOfFin rfl i
    | Sum.inr j => Cᶜ.orderEmbOfFin (by simp [Finset.card_compl]) j
  invFun k :=
    if hk : k ∈ C then Sum.inl ((C.orderIsoOfFin rfl).symm ⟨k, hk⟩)
    else Sum.inr ((Cᶜ.orderIsoOfFin (by simp [Finset.card_compl])).symm
      ⟨k, Finset.mem_compl.mpr hk⟩)
  left_inv
    | Sum.inl i => by
      have hi : C.orderEmbOfFin rfl i ∈ C := C.orderEmbOfFin_mem rfl i
      simp only [hi, ↓reduceDIte, Sum.inl.injEq]
      exact (C.orderIsoOfFin rfl).symm_apply_apply i
    | Sum.inr j => by
      have hj : Cᶜ.orderEmbOfFin (by simp [Finset.card_compl]) j ∉ C :=
        Finset.mem_compl.mp (Cᶜ.orderEmbOfFin_mem (by simp [Finset.card_compl]) j)
      simp only [hj, ↓reduceDIte, Sum.inr.injEq]
      exact (Cᶜ.orderIsoOfFin (by simp [Finset.card_compl])).symm_apply_apply j
  right_inv k := by
    by_cases hk : k ∈ C
    · simp only [hk, ↓reduceDIte]
      change ↑(C.orderIsoOfFin rfl ((C.orderIsoOfFin rfl).symm ⟨k, hk⟩)) = k
      simp
    · simp only [hk, ↓reduceDIte]
      change ↑(Cᶜ.orderIsoOfFin (by simp [Finset.card_compl])
        ((Cᶜ.orderIsoOfFin (by simp [Finset.card_compl])).symm
          ⟨k, Finset.mem_compl.mpr hk⟩)) = k
      simp

/-- Definitional unfolding of `NumberTheory.coordSplitEquiv`. -/
theorem coordSplitEquiv_def {n : ℕ} (C : Finset (Fin n)) :
    coordSplitEquiv C = {
      toFun := fun
        | Sum.inl i => C.orderEmbOfFin rfl i
        | Sum.inr j => Cᶜ.orderEmbOfFin (by simp [Finset.card_compl]) j
      invFun := fun k ↦
        if hk : k ∈ C then Sum.inl ((C.orderIsoOfFin rfl).symm ⟨k, hk⟩)
        else Sum.inr ((Cᶜ.orderIsoOfFin (by simp [Finset.card_compl])).symm
          ⟨k, Finset.mem_compl.mpr hk⟩)
      left_inv := (coordSplitEquiv C).left_inv
      right_inv := (coordSplitEquiv C).right_inv } :=
  rfl

/-- Evaluation of `NumberTheory.coordSplitEquiv` on the left summand. -/
@[simp, grind =]
theorem coordSplitEquiv_inl {n : ℕ} (C : Finset (Fin n)) (i : Fin C.card) :
    coordSplitEquiv C (Sum.inl i) = C.orderEmbOfFin rfl i :=
  rfl

/-- Evaluation of `NumberTheory.coordSplitEquiv` on the right summand. -/
@[simp, grind =]
theorem coordSplitEquiv_inr {n : ℕ} (C : Finset (Fin n)) (j : Fin (n - C.card)) :
    coordSplitEquiv C (Sum.inr j) = Cᶜ.orderEmbOfFin (by simp [Finset.card_compl]) j :=
  rfl

/-- Images of the left summand under `NumberTheory.coordSplitEquiv C` lie in `C`. -/
lemma coordSplitEquiv_inl_mem {n : ℕ} (C : Finset (Fin n)) (i : Fin C.card) :
    coordSplitEquiv C (Sum.inl i) ∈ C :=
  C.orderEmbOfFin_mem rfl i

/-- Images of the right summand under `NumberTheory.coordSplitEquiv C` lie outside `C`. -/
lemma coordSplitEquiv_inr_notMem {n : ℕ} (C : Finset (Fin n)) (j : Fin (n - C.card)) :
    coordSplitEquiv C (Sum.inr j) ∉ C :=
  Finset.mem_compl.mp (Cᶜ.orderEmbOfFin_mem (by simp [Finset.card_compl]) j)

/-- Inverse characterization for `NumberTheory.coordSplitEquiv C`: `(coordSplitEquiv C).symm k`
lies in the left summand iff `k ∈ C`. -/
lemma coordSplitEquiv_symm_mem_iff {n : ℕ} (C : Finset (Fin n)) (k : Fin n) :
    (∃ i : Fin C.card, (coordSplitEquiv C).symm k = Sum.inl i) ↔ k ∈ C := by
  constructor
  · rintro ⟨i, hi⟩
    have hk : k = coordSplitEquiv C (Sum.inl i) := by
      simpa using congrArg (coordSplitEquiv C) hi
    rw [hk]
    exact coordSplitEquiv_inl_mem C i
  · intro hk
    rcases hx : (coordSplitEquiv C).symm k with i | j
    · exact ⟨i, rfl⟩
    · have hk' : k = coordSplitEquiv C (Sum.inr j) := by
        simpa using congrArg (coordSplitEquiv C) hx
      rw [hk'] at hk
      exact absurd hk (coordSplitEquiv_inr_notMem C j)

/-- Ring isomorphism `(Fin n → ℤ) ≃+* (Fin C.card → ℤ) × (Fin (n - C.card) → ℤ)` induced by
splitting coordinates along `C : Finset (Fin n)` via `NumberTheory.coordSplitEquiv`. -/
def ringSplitEquiv {n : ℕ} (C : Finset (Fin n)) :
    (Fin n → ℤ) ≃+* (Fin C.card → ℤ) × (Fin (n - C.card) → ℤ) where
  toFun x :=
    (fun i ↦ x (coordSplitEquiv C (Sum.inl i)),
     fun j ↦ x (coordSplitEquiv C (Sum.inr j)))
  invFun p k := match (coordSplitEquiv C).symm k with
    | Sum.inl i => p.1 i
    | Sum.inr j => p.2 j
  left_inv x := funext fun k ↦ by
    dsimp only
    rcases hk : (coordSplitEquiv C).symm k with i | j
    · change x (coordSplitEquiv C (Sum.inl i)) = x k
      rw [← hk, (coordSplitEquiv C).apply_symm_apply]
    · change x (coordSplitEquiv C (Sum.inr j)) = x k
      rw [← hk, (coordSplitEquiv C).apply_symm_apply]
  right_inv p := Prod.ext
    (funext fun i ↦ by dsimp only; simp only [(coordSplitEquiv C).symm_apply_apply])
    (funext fun j ↦ by dsimp only; simp only [(coordSplitEquiv C).symm_apply_apply])
  map_mul' _ _ := Prod.ext rfl rfl
  map_add' _ _ := Prod.ext rfl rfl

/-- Definitional unfolding of `NumberTheory.ringSplitEquiv`. -/
theorem ringSplitEquiv_def {n : ℕ} (C : Finset (Fin n)) :
    ringSplitEquiv C = {
      toFun := fun x ↦
        (fun i ↦ x (coordSplitEquiv C (Sum.inl i)),
         fun j ↦ x (coordSplitEquiv C (Sum.inr j)))
      invFun := fun p k ↦ match (coordSplitEquiv C).symm k with
        | Sum.inl i => p.1 i
        | Sum.inr j => p.2 j
      left_inv := (ringSplitEquiv C).left_inv
      right_inv := (ringSplitEquiv C).right_inv
      map_mul' := fun _ _ ↦ rfl
      map_add' := fun _ _ ↦ rfl } :=
  rfl

/-- First-component coordinate evaluation of `NumberTheory.ringSplitEquiv`. -/
@[simp, grind =]
theorem ringSplitEquiv_apply_fst {n : ℕ} (C : Finset (Fin n)) (x : Fin n → ℤ)
    (i : Fin C.card) :
    (ringSplitEquiv C x).1 i = x (coordSplitEquiv C (Sum.inl i)) :=
  rfl

/-- Second-component coordinate evaluation of `NumberTheory.ringSplitEquiv`. -/
@[simp, grind =]
theorem ringSplitEquiv_apply_snd {n : ℕ} (C : Finset (Fin n)) (x : Fin n → ℤ)
    (j : Fin (n - C.card)) :
    (ringSplitEquiv C x).2 j = x (coordSplitEquiv C (Sum.inr j)) :=
  rfl

/-- Inverse evaluation of `NumberTheory.ringSplitEquiv`. -/
@[simp, grind =]
theorem ringSplitEquiv_symm_apply {n : ℕ} (C : Finset (Fin n))
    (p : (Fin C.card → ℤ) × (Fin (n - C.card) → ℤ)) (k : Fin n) :
    (ringSplitEquiv C).symm p k = match (coordSplitEquiv C).symm k with
      | Sum.inl i => p.1 i
      | Sum.inr j => p.2 j :=
  rfl

/-- Evaluating `(NumberTheory.ringSplitEquiv C).symm (1, 0)` gives the indicator of `C`. -/
lemma ringSplitEquiv_symm_one_zero {n : ℕ} (C : Finset (Fin n)) :
    (ringSplitEquiv C).symm (1, 0) = fun k ↦ if k ∈ C then (1 : ℤ) else 0 := by
  ext k
  rw [ringSplitEquiv_symm_apply]
  split_ifs with hk
  · obtain ⟨i, hi⟩ := (coordSplitEquiv_symm_mem_iff C k).mpr hk
    rw [hi]
    rfl
  · rcases hx : (coordSplitEquiv C).symm k with i | j
    · exact absurd ((coordSplitEquiv_symm_mem_iff C k).mp ⟨i, hx⟩) hk
    · rfl

/-- Any subring of `R₁ × R₂` containing `(1, 0)` splits as the product of its projections. -/
lemma subring_prod_eq_of_one_zero_mem {R₁ R₂ : Type*} [Ring R₁] [Ring R₂]
    {T : Subring (R₁ × R₂)} (h10 : (1, 0) ∈ T) :
    T = (T.map (RingHom.fst R₁ R₂)).prod (T.map (RingHom.snd R₁ R₂)) := by
  have h01 : (0, 1) ∈ T := by
    have hsub : (1 : R₁ × R₂) - (1, 0) = (0, 1) := by ext <;> simp
    rw [← hsub]
    exact T.sub_mem T.one_mem h10
  ext ⟨a, b⟩
  rw [Subring.mem_prod]
  constructor
  · intro hab
    exact ⟨⟨(a, b), hab, rfl⟩, ⟨(a, b), hab, rfl⟩⟩
  · rintro ⟨⟨⟨a₁, b₁⟩, h₁, ha⟩, ⟨⟨a₂, b₂⟩, h₂, hb⟩⟩
    dsimp only [RingHom.coe_fst, RingHom.coe_snd] at ha hb
    subst ha hb
    have ha0 : (a₁, 0) ∈ T := by simpa using T.mul_mem h₁ h10
    have h0b : (0, b₂) ∈ T := by simpa using T.mul_mem h₂ h01
    simpa using T.add_mem ha0 h0b

/-- Congruence of `NumberTheory.coordSplitEquiv` on the left summand under finset equality. -/
lemma coordSplitEquiv_inl_congr {n : ℕ} {A B : Finset (Fin n)} (h : A = B) (t : Fin A.card) :
    coordSplitEquiv A (Sum.inl t) =
      coordSplitEquiv B (Sum.inl (t.cast (congrArg Finset.card h))) := by
  subst h
  rfl

/-- Congruence of `NumberTheory.coordSplitEquiv` on the right summand under finset equality. -/
lemma coordSplitEquiv_inr_congr {n : ℕ} {A B : Finset (Fin n)} (h : A = B)
    (t : Fin (n - A.card)) :
    coordSplitEquiv A (Sum.inr t) =
      coordSplitEquiv B (Sum.inr (t.cast (congrArg (fun D : Finset (Fin n) ↦ n - D.card) h))) := by
  subst h
  rfl

end SplittingEquiv

end NumberTheory
