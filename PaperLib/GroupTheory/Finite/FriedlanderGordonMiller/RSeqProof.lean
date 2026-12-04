/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.GroupTheory.Sequenceable.Basic

import PaperLib.GroupTheory.Sequenceable.AbelianInduction
import PaperLib.GroupTheory.Finite.FriedlanderGordonMiller.EvenCyclicProd
import PaperLib.GroupTheory.Finite.FriedlanderGordonMiller.EvenFourSplice
import PaperLib.GroupTheory.Finite.FriedlanderGordonMiller.OddAbelianSeq
import PaperLib.GroupTheory.Finite.FriedlanderGordonMiller.RotationalOrtho
import PaperLib.GroupTheory.Finite.FriedlanderGordonMiller.TwoGroupSeq
import PaperLib.GroupTheory.Sequenceable.SmallGroups
import Mathlib.Data.ZMod.QuotientRing

/-!
# Proof of the Friedlander–Gordon–Miller / Alspach–Kreher–Pastine Theorem

This module assembles the complete proof of
`PaperLib.FriedlanderGordonMiller.isRSequenceable_of_not_isBinaryGroup`:
every nontrivial finite commutative group `G` satisfying `¬ IsBinaryGroup G` is R-sequenceable.

## Proof architecture

Decomposing `Additive G` via `AddCommGroup.exists_addEquiv_pi_zmod_two_prod` and separating primary
factors yields `Additive G ≃+ S × K`, where:
- `S = ∀ i : Fin t, ZMod (2 ^ (e i))` (`∀ i, 1 ≤ e i`) is the Sylow $2$-subgroup of rank `t`, and
- `K = ∀ j : Fin s, ZMod (m_odd j)` (`∀ j, Odd (m_odd j) ∧ 1 < m_odd j`) is the odd-order Hall
  complement.

1. **`t = 1`**: `S ≃+ ZMod (2 ^ (e 0))` and `Odd (Fintype.card K)`, so `S × K` is additively binary
   (`isAddBinaryGroup_prod_of_odd_card`, `isAddBinaryGroup_zmod_two_pow`), contradicting
   `¬ IsBinaryGroup G`.
2. **`t = 0`**: `S` is trivial, `1 ≤ s` by `[Nontrivial G]`, and `K` is additively R-sequenceable by
   `isAddRSequenceable_pi_zmod_odd`.
3. **`t = 2` with `e 0 = e 1 = 1` (`S ≃+ ZMod 2 × ZMod 2`)**: if `s = 0`, `ZMod 2 × ZMod 2` is
   additively R-sequenceable (`isAddRSequenceable_zmod_two_prod`); if `s = s' + 1`, combining
   `(ZMod 2 × ZMod 2) × ZMod (m_odd 0) ≃+ ZMod 2 × ZMod (2 * m_odd 0)` via Chinese remainder yields
   an even four-point splice on `Q₀ = ZMod 2 × ZMod (2 * m_odd 0)` (`|Q₀| ≥ 12`) by
   `exists_evenFourSplice_zmod_two_prod`, which lifts across the remaining `s'` odd
   factors via `exists_evenFourSplice_prod`.
4. **`2 ≤ t` and `¬ (t = 2 ∧ ∀ i, e i = 1)`**: `S` (`8 ≤ |S|`, `Even |S|`) admits an even
   four-point splice by `exists_evenFourSplice_pi_two_pow`, which suffices directly
   when `s = 0` and lifts across `K` via `exists_evenFourSplice_prod` when `1 ≤ s`.
-/

public section

universe u

namespace PaperLib.FriedlanderGordonMiller

section SylowOddDecomposition

private def zmodEqEquiv {a b : ℕ} (h : a = b) : ZMod a ≃+ ZMod b :=
  h ▸ AddEquiv.refl (ZMod a)

private theorem zmodEqEquiv_apply_pi {α : Type*} (c : α → ℕ) (f : ∀ a, ZMod (c a)) {a b : α}
    (h : a = b) : zmodEqEquiv (congrArg c h) (f a) = f b := by
  subst h
  rfl

private def piSplitPredAddEquiv {ι : Type*} (p : ι → Prop) [DecidablePred p]
    (A : ι → Type*) [∀ i, AddCommGroup (A i)] :
    (∀ i, A i) ≃+ (∀ i : {i // p i}, A i.1) × (∀ i : {i // ¬ p i}, A i.1) where
  toFun f := (fun i ↦ f i.1, fun i ↦ f i.1)
  invFun g i := if h : p i then g.1 ⟨i, h⟩ else g.2 ⟨i, h⟩
  left_inv f := funext fun i ↦ by
    by_cases h : p i
    · simp [h]
    · simp [h]
  right_inv g :=
    Prod.ext (funext fun ⟨i, h⟩ ↦ by simp [h]) (funext fun ⟨i, h⟩ ↦ by simp [h])
  map_add' _ _ := rfl

private theorem zmodEqEquiv_trans_apply {a b : ℕ} (h₁ : a = b) (h₂ : b = a) (x : ZMod a) :
    zmodEqEquiv h₂ (zmodEqEquiv h₁ x) = x := by
  subst h₁
  rfl

private def zmodPiReindexAddEquiv {α β : Type*} (e : α ≃ β) (c : α → ℕ) :
    (∀ i : α, ZMod (c i)) ≃+ (∀ j : β, ZMod (c (e.symm j))) where
  toFun f j := f (e.symm j)
  invFun g i := zmodEqEquiv (congrArg c (e.symm_apply_apply i)) (g (e i))
  left_inv f := funext fun i ↦ zmodEqEquiv_apply_pi c f (e.symm_apply_apply i)
  right_inv g := funext fun j ↦
    zmodEqEquiv_apply_pi (fun b ↦ c (e.symm b)) g (e.apply_symm_apply j)
  map_add' _ _ := rfl

private def combineTwoPowExps {k r₂ : ℕ} (n : Fin r₂ → ℕ) : Fin (k + r₂) → ℕ :=
  Fin.addCases (fun _ ↦ 1) n

private def combineTwoPowAddEquiv {k r₂ : ℕ} (n : Fin r₂ → ℕ) :
    (Fin k → ZMod 2) × (∀ j : Fin r₂, ZMod (2 ^ (n j))) ≃+
      (∀ i : Fin (k + r₂), ZMod (2 ^ (combineTwoPowExps n i))) where
  toFun p := Fin.addCases
    (fun i ↦ zmodEqEquiv (by simp [combineTwoPowExps]) (p.1 i))
    (fun j ↦ zmodEqEquiv (by simp [combineTwoPowExps]) (p.2 j))
  invFun f :=
    (fun i ↦ zmodEqEquiv (by simp [combineTwoPowExps]) (f (Fin.castAdd r₂ i)),
     fun j ↦ zmodEqEquiv (by simp [combineTwoPowExps]) (f (Fin.natAdd k j)))
  left_inv p := by
    rcases p with ⟨f₁, f₂⟩
    ext i
    · dsimp only
      simp only [Fin.addCases_left]
      exact zmodEqEquiv_trans_apply _ _ (f₁ i)
    · dsimp only
      simp only [Fin.addCases_right]
      exact zmodEqEquiv_trans_apply _ _ (f₂ i)
  right_inv f := by
    funext i
    refine Fin.addCases (fun a ↦ ?_) (fun b ↦ ?_) i
    · dsimp only
      simp only [Fin.addCases_left]
      exact zmodEqEquiv_trans_apply _ _ (f (Fin.castAdd r₂ a))
    · dsimp only
      simp only [Fin.addCases_right]
      exact zmodEqEquiv_trans_apply _ _ (f (Fin.natAdd k b))
  map_add' p₁ p₂ := by
    funext i
    refine Fin.addCases (fun _ ↦ ?_) (fun _ ↦ ?_) i
    · simp only [Pi.add_apply, Prod.fst_add, Fin.addCases_left, map_add]
    · simp only [Pi.add_apply, Prod.snd_add, Fin.addCases_right, map_add]

private theorem exists_sylow_two_and_odd_addEquiv (A : Type u) [AddCommGroup A] [Finite A] :
    ∃ (t s : ℕ) (e : Fin t → ℕ) (m_odd : Fin s → ℕ),
      (∀ i, 1 ≤ e i) ∧
      (∀ j, Odd (m_odd j) ∧ 1 < m_odd j) ∧
      Nonempty (A ≃+ (∀ i : Fin t, ZMod (2 ^ (e i))) × (∀ j : Fin s, ZMod (m_odd j))) := by
  classical
  obtain ⟨k, r, m, hm, ⟨iso₀⟩⟩ := AddCommGroup.exists_addEquiv_pi_zmod_two_prod A
  let isOdd : Fin r → Prop := fun j ↦ Odd (m j)
  let eSplit := piSplitPredAddEquiv isOdd (fun j ↦ ZMod (m j))
  let s := Fintype.card {j : Fin r // isOdd j}
  let r₂ := Fintype.card {j : Fin r // ¬ isOdd j}
  let eqOdd : {j : Fin r // isOdd j} ≃ Fin s := Fintype.equivFin _
  let eqTwo : {j : Fin r // ¬ isOdd j} ≃ Fin r₂ := Fintype.equivFin _
  let m_odd : Fin s → ℕ := fun j ↦ m (eqOdd.symm j).1
  have hm_odd : ∀ j : Fin s, Odd (m_odd j) ∧ 1 < m_odd j := by
    intro j
    have hj_odd : Odd (m (eqOdd.symm j).1) := (eqOdd.symm j).2
    rcases hm (eqOdd.symm j).1 with h1 | ⟨n_pow, hn2, hmeq⟩
    · exact h1
    · exfalso
      have hev : Even (m (eqOdd.symm j).1) := by
        obtain ⟨u, hu⟩ : ∃ u, n_pow = u + 1 := ⟨n_pow - 1, by omega⟩
        rw [hmeq, hu, pow_succ']
        exact even_two_mul _
      exact (Nat.not_even_iff_odd.mpr hj_odd) hev
  have hex_two : ∀ j : Fin r₂, ∃ n, 2 ≤ n ∧ m (eqTwo.symm j).1 = 2 ^ n := by
    intro j
    have hj_not : ¬ Odd (m (eqTwo.symm j).1) := (eqTwo.symm j).2
    rcases hm (eqTwo.symm j).1 with ⟨hodd, _⟩ | h2
    · exact False.elim (hj_not hodd)
    · exact h2
  let n : Fin r₂ → ℕ := fun j ↦ Classical.choose (hex_two j)
  have hn_spec : ∀ j : Fin r₂, 2 ≤ n j ∧ m (eqTwo.symm j).1 = 2 ^ (n j) :=
    fun j ↦ Classical.choose_spec (hex_two j)
  let isoOdd : (∀ i : {j : Fin r // isOdd j}, ZMod (m i.1)) ≃+ (∀ j : Fin s, ZMod (m_odd j)) :=
    zmodPiReindexAddEquiv eqOdd (fun i ↦ m i.1)
  let isoTwoIdx : (∀ i : {j : Fin r // ¬ isOdd j}, ZMod (m i.1)) ≃+
      (∀ j : Fin r₂, ZMod (m (eqTwo.symm j).1)) :=
    zmodPiReindexAddEquiv eqTwo (fun i ↦ m i.1)
  let isoTwoPow : (∀ j : Fin r₂, ZMod (m (eqTwo.symm j).1)) ≃+
      (∀ j : Fin r₂, ZMod (2 ^ (n j))) :=
    AddEquiv.piCongrRight fun j ↦ zmodEqEquiv (hn_spec j).2
  let isoRight : (∀ j : Fin r, ZMod (m j)) ≃+
      (∀ j : Fin r₂, ZMod (2 ^ (n j))) × (∀ j : Fin s, ZMod (m_odd j)) :=
    (eSplit.trans (AddEquiv.prodCongr isoOdd (isoTwoIdx.trans isoTwoPow))).trans AddEquiv.prodComm
  let e : Fin (k + r₂) → ℕ := combineTwoPowExps n
  have he : ∀ i : Fin (k + r₂), 1 ≤ e i := by
    intro i
    refine Fin.addCases (fun _ ↦ ?_) (fun j ↦ ?_) i
    · simp [e, combineTwoPowExps]
    · simp only [e, combineTwoPowExps, Fin.addCases_right]
      have h2 := (hn_spec j).1
      omega
  let isoTotal : A ≃+ (∀ i : Fin (k + r₂), ZMod (2 ^ (e i))) × (∀ j : Fin s, ZMod (m_odd j)) :=
    ((iso₀.trans (AddEquiv.prodCongr (AddEquiv.refl _) isoRight)).trans
      AddEquiv.prodAssoc.symm).trans
      (AddEquiv.prodCongr (combineTwoPowAddEquiv n) (AddEquiv.refl _))
  exact ⟨k + r₂, s, e, m_odd, he, hm_odd, ⟨isoTotal⟩⟩

end SylowOddDecomposition

section MainAssembly

private def piZeroDropRight {G : Type*} [AddCommGroup G] (A : Fin 0 → Type*)
    [∀ j, AddCommGroup (A j)] : G × (∀ j : Fin 0, A j) ≃+ G where
  toFun p := p.1
  invFun g := (g, fun j ↦ Fin.elim0 j)
  left_inv _ := Prod.ext rfl (funext fun j ↦ Fin.elim0 j)
  right_inv _ := rfl
  map_add' _ _ := rfl

private def piZeroDropLeft {G : Type*} [AddCommGroup G] (A : Fin 0 → Type*)
    [∀ i, AddCommGroup (A i)] : (∀ i : Fin 0, A i) × G ≃+ G :=
  AddEquiv.prodComm.trans (piZeroDropRight A)

private def piConsEquiv {t : ℕ} (A : Fin (t + 1) → Type*) [∀ i, AddCommGroup (A i)] :
    (∀ i : Fin (t + 1), A i) ≃+ A 0 × (∀ j : Fin t, A j.succ) where
  toFun f := (f 0, fun j ↦ f j.succ)
  invFun p i := Fin.cases p.1 p.2 i
  left_inv _ := funext fun i ↦ Fin.cases rfl (fun _ ↦ rfl) i
  right_inv _ := Prod.ext rfl (funext fun _ ↦ rfl)
  map_add' _ _ := rfl

private def piOneEquiv (A : Fin 1 → Type*) [∀ i, AddCommGroup (A i)] :
    (∀ i : Fin 1, A i) ≃+ A 0 :=
  (piConsEquiv A).trans (piZeroDropRight _)

private def piTwoEquiv (A : Fin 2 → Type*) [∀ i, AddCommGroup (A i)] :
    (∀ i : Fin 2, A i) ≃+ A 0 × A 1 :=
  (piConsEquiv A).trans (AddEquiv.prodCongr (AddEquiv.refl _) (piOneEquiv _))

private theorem odd_card_pi_zmod :
    ∀ (s : ℕ) {m : Fin s → ℕ} (_hm : ∀ j, Odd (m j) ∧ 1 < m j) [∀ j, NeZero (m j)],
      Odd (Fintype.card (∀ j : Fin s, ZMod (m j)))
  | 0, m, _, _ => by
    have hc : Fintype.card (∀ j : Fin 0, ZMod (m j)) = 1 := by simp
    rw [hc]
    exact odd_one
  | s + 1, m, hm, _ => by
    let e := piConsEquiv (fun j ↦ ZMod (m j))
    rw [Fintype.card_congr e.toEquiv, Fintype.card_prod, ZMod.card]
    exact Odd.mul (hm 0).1 (odd_card_pi_zmod s (fun j ↦ hm j.succ))

private theorem card_ge_eight_and_even_of_two_pow {t : ℕ} (ht : 2 ≤ t) {e : Fin t → ℕ}
    (he : ∀ i, 1 ≤ e i) (hnotV4 : ¬ (t = 2 ∧ ∀ i, e i = 1)) [∀ i, NeZero (2 ^ (e i))] :
    8 ≤ Fintype.card (∀ i : Fin t, ZMod (2 ^ (e i))) ∧
      Even (Fintype.card (∀ i : Fin t, ZMod (2 ^ (e i)))) := by
  by_cases ht2 : t = 2
  · subst ht2
    have hsum : 3 ≤ e 0 + e 1 := by
      by_contra hlt
      have h0 : e 0 = 1 := by
        have := he 0
        have := he 1
        omega
      have h1 : e 1 = 1 := by
        have := he 0
        have := he 1
        omega
      refine hnotV4 ⟨rfl, fun i ↦ ?_⟩
      match i with
      | 0 => exact h0
      | 1 => exact h1
    let iso := piTwoEquiv (fun i ↦ ZMod (2 ^ (e i)))
    rw [Fintype.card_congr iso.toEquiv, Fintype.card_prod, ZMod.card, ZMod.card, ← pow_add]
    refine ⟨?_, ?_⟩
    · calc
        8 = 2 ^ 3 := by decide
        _ ≤ 2 ^ (e 0 + e 1) := Nat.pow_le_pow_right (by decide) hsum
    · obtain ⟨u, hu⟩ : ∃ u, e 0 + e 1 = u + 1 := ⟨e 0 + e 1 - 1, by omega⟩
      rw [hu, pow_succ']
      exact even_two_mul _
  · obtain ⟨r, rfl⟩ : ∃ r, t = r + 3 := ⟨t - 3, by omega⟩
    let e1 := piConsEquiv (fun i : Fin (r + 3) ↦ ZMod (2 ^ (e i)))
    let e2 := piConsEquiv (fun i : Fin (r + 2) ↦ ZMod (2 ^ (e i.succ)))
    let e3 := piConsEquiv (fun i : Fin (r + 1) ↦ ZMod (2 ^ (e i.succ.succ)))
    rw [Fintype.card_congr e1.toEquiv, Fintype.card_prod, ZMod.card,
      Fintype.card_congr e2.toEquiv, Fintype.card_prod, ZMod.card,
      Fintype.card_congr e3.toEquiv, Fintype.card_prod, ZMod.card]
    have hc0 : 2 ≤ 2 ^ (e 0) := by
      calc
        2 = 2 ^ 1 := rfl
        _ ≤ 2 ^ (e 0) := Nat.pow_le_pow_right (by decide) (he 0)
    have hc1 : 2 ≤ 2 ^ (e 1) := by
      calc
        2 = 2 ^ 1 := rfl
        _ ≤ 2 ^ (e 1) := Nat.pow_le_pow_right (by decide) (he 1)
    have hc2 : 2 ≤ 2 ^ (e 2) := by
      calc
        2 = 2 ^ 1 := rfl
        _ ≤ 2 ^ (e 2) := Nat.pow_le_pow_right (by decide) (he 2)
    have hrem : 1 ≤ Fintype.card (∀ j : Fin r, ZMod (2 ^ (e j.succ.succ.succ))) :=
      Fintype.card_pos
    refine ⟨?_, ?_⟩
    · calc
        8 = 2 * (2 * (2 * 1)) := by decide
        _ ≤ 2 ^ (e 0) * (2 ^ (e 1) * (2 ^ (e 2) *
              Fintype.card (∀ j : Fin r, ZMod (2 ^ (e j.succ.succ.succ))))) :=
          Nat.mul_le_mul hc0 (Nat.mul_le_mul hc1 (Nat.mul_le_mul hc2 hrem))
    · have he0 := he 0
      obtain ⟨u, hu⟩ : ∃ u, e 0 = u + 1 := ⟨e 0 - 1, by omega⟩
      rw [hu, pow_succ', mul_assoc]
      exact even_two_mul _

/-- Additive workhorse of the Friedlander–Gordon–Miller / Alspach–Kreher–Pastine theorem: every
nontrivial finite additive commutative group that is not additively binary is additively
R-sequenceable. -/
theorem isAddRSequenceable_of_not_isAddBinaryGroup {A : Type u} [AddCommGroup A] [Finite A]
    [Nontrivial A] (hnot : ¬ IsAddBinaryGroup A) : IsAddRSequenceable A := by
  obtain ⟨t, s, e, m_odd, he, hm_odd, ⟨iso⟩⟩ := exists_sylow_two_and_odd_addEquiv A
  have : ∀ i : Fin t, NeZero (2 ^ (e i)) := fun i ↦ ⟨pow_ne_zero (e i) (by decide)⟩
  have : ∀ j : Fin s, NeZero (m_odd j) := fun j ↦ ⟨by
    have := (hm_odd j).2
    omega⟩
  let S := ∀ i : Fin t, ZMod (2 ^ (e i))
  let K := ∀ j : Fin s, ZMod (m_odd j)
  have hnot_SK : ¬ IsAddBinaryGroup (S × K) := fun hbin ↦ hnot (iso.isAddBinaryGroup_iff.mpr hbin)
  suffices hSK : IsAddRSequenceable (S × K) from iso.isAddRSequenceable_iff.mpr hSK
  by_cases ht0 : t = 0
  · subst ht0
    let dropS : S × K ≃+ K := piZeroDropLeft _
    have : Nontrivial K := (iso.trans dropS).symm.toEquiv.nontrivial
    have hs1 : 1 ≤ s := by
      by_contra hs0
      have h0 : s = 0 := by omega
      subst h0
      exact not_subsingleton K ⟨fun _ _ ↦ funext fun j ↦ Fin.elim0 j⟩
    exact dropS.isAddRSequenceable_iff.mpr (isAddRSequenceable_pi_zmod_odd hs1 hm_odd)
  · by_cases ht1 : t = 1
    · exfalso
      subst ht1
      have hoddK : Odd (Fintype.card K) := odd_card_pi_zmod s hm_odd
      let isoBin : S × K ≃+ K × ZMod (2 ^ (e 0)) :=
        AddEquiv.prodComm.trans (AddEquiv.prodCongr (AddEquiv.refl K) (piOneEquiv _))
      have hbin_KZ : IsAddBinaryGroup (K × ZMod (2 ^ (e 0))) :=
        (isAddBinaryGroup_prod_of_odd_card hoddK).mpr (isAddBinaryGroup_zmod_two_pow (he 0))
      exact hnot_SK (isoBin.isAddBinaryGroup_iff.mpr hbin_KZ)
    · have ht2 : 2 ≤ t := by omega
      by_cases hV4 : t = 2 ∧ ∀ i, e i = 1
      · rcases hV4 with ⟨rfl, hall1⟩
        let isoV4 : S ≃+ ZMod 2 × ZMod 2 :=
          (piTwoEquiv _).trans
            (AddEquiv.prodCongr
              (zmodEqEquiv (by rw [hall1 0, pow_one]))
              (zmodEqEquiv (by rw [hall1 1, pow_one])))
        by_cases hs0 : s = 0
        · subst hs0
          let isoTot : S × K ≃+ ZMod 2 × ZMod 2 := (piZeroDropRight _).trans isoV4
          exact isoTot.isAddRSequenceable_iff.mpr isAddRSequenceable_zmod_two_prod
        · obtain ⟨s', rfl⟩ : ∃ s', s = s' + 1 := ⟨s - 1, by omega⟩
          have hm0_odd : Odd (m_odd 0) := (hm_odd 0).1
          have hm0_ge2 : 2 ≤ m_odd 0 := by
            have := (hm_odd 0).2
            omega
          have hcop : Nat.Coprime 2 (m_odd 0) := Nat.coprime_two_left.mpr hm0_odd
          let crt : ZMod 2 × ZMod (m_odd 0) ≃+ ZMod (2 * m_odd 0) :=
            (ZMod.chineseRemainder hcop).symm.toAddEquiv
          let Q₀ := ZMod 2 × ZMod (2 * m_odd 0)
          let K' := ∀ j : Fin s', ZMod (m_odd j.succ)
          let isoAbsorb : S × K ≃+ Q₀ × K' :=
            (((AddEquiv.prodCongr isoV4 (piConsEquiv _)).trans AddEquiv.prodAssoc.symm).trans
              (AddEquiv.prodCongr
                (AddEquiv.prodAssoc.trans (AddEquiv.prodCongr (AddEquiv.refl _) crt))
                (AddEquiv.refl K')))
          have : NeZero (2 * m_odd 0) := ⟨by omega⟩
          obtain ⟨α₀, hα₀, hsp₀⟩ := exists_evenFourSplice_zmod_two_prod hm0_ge2
          by_cases hs'0 : s' = 0
          · subst hs'0
            let isoOnlyQ : S × K ≃+ Q₀ := isoAbsorb.trans (piZeroDropRight _)
            exact isoOnlyQ.isAddRSequenceable_iff.mpr hα₀.isAddRSequenceable
          · have hs'1 : 1 ≤ s' := by omega
            have hm_tail : ∀ j : Fin s', Odd (m_odd j.succ) ∧ 1 < m_odd j.succ :=
              fun j ↦ hm_odd j.succ
            have hK' : IsAddRSequenceable K' := isAddRSequenceable_pi_zmod_odd hs'1 hm_tail
            have : Nontrivial K' := by
              let j₀ : Fin s' := ⟨0, by omega⟩
              have : Fact (1 < m_odd j₀.succ) := ⟨(hm_odd j₀.succ).2⟩
              refine ⟨0, Function.update 0 j₀ 1, fun h ↦ ?_⟩
              have hj := congrFun h j₀
              simp [K'] at hj
            have hcardQ₀ : 8 ≤ Fintype.card Q₀ := by
              rw [Fintype.card_prod, ZMod.card, ZMod.card]
              omega
            have hevenQ₀ : Even (Fintype.card Q₀) := by
              rw [Fintype.card_prod, ZMod.card, ZMod.card]
              exact even_two_mul _
            obtain ⟨Φ, hΦ, _⟩ := exists_evenFourSplice_prod hcardQ₀ hevenQ₀ hα₀ hsp₀ hK'
            exact isoAbsorb.isAddRSequenceable_iff.mpr hΦ.isAddRSequenceable
      · obtain ⟨α, hα, hsp⟩ := exists_evenFourSplice_pi_two_pow ht2 he hV4
        obtain ⟨hcardS, hevenS⟩ := card_ge_eight_and_even_of_two_pow ht2 he hV4
        by_cases hs0 : s = 0
        · subst hs0
          let isoOnlyS : S × K ≃+ S := piZeroDropRight _
          have : Nontrivial S := (iso.trans isoOnlyS).symm.toEquiv.nontrivial
          exact isoOnlyS.isAddRSequenceable_iff.mpr hα.isAddRSequenceable
        · have hs1 : 1 ≤ s := by omega
          have hK : IsAddRSequenceable K := isAddRSequenceable_pi_zmod_odd hs1 hm_odd
          have : Nontrivial K := by
            let j₀ : Fin s := ⟨0, by omega⟩
            have : Fact (1 < m_odd j₀) := ⟨(hm_odd j₀).2⟩
            refine ⟨0, Function.update 0 j₀ 1, fun h ↦ ?_⟩
            have hj := congrFun h j₀
            simp [K] at hj
          obtain ⟨Φ, hΦ, _⟩ := exists_evenFourSplice_prod hcardS hevenS hα hsp hK
          have : Nontrivial (S × K) := iso.symm.toEquiv.nontrivial
          exact hΦ.isAddRSequenceable

end MainAssembly

/-- **Friedlander–Gordon–Miller / Alspach–Kreher–Pastine Theorem**: every nontrivial finite
commutative group that is not binary (`¬ IsBinaryGroup G`) is R-sequenceable. -/
theorem isRSequenceable_of_not_isBinaryGroup {G : Type u} [CommGroup G] [Finite G]
    [Nontrivial G] (hnot : ¬ IsBinaryGroup G) : IsRSequenceable G := by
  have : Nontrivial (Additive G) := Additive.toMul.surjective.nontrivial
  have hnot_add : ¬ IsAddBinaryGroup (Additive G) := by
    rw [← isBinaryGroup_multiplicative_iff]
    exact fun hbin ↦ hnot ((MulEquiv.multiplicativeAdditive (H := G)).isBinaryGroup_iff.mp hbin)
  have hr_add : IsAddRSequenceable (Additive G) :=
    isAddRSequenceable_of_not_isAddBinaryGroup hnot_add
  exact (MulEquiv.multiplicativeAdditive (H := G)).isRSequenceable_iff.mp
    ((isRSequenceable_multiplicative_iff (Additive G)).mpr hr_add)

end PaperLib.FriedlanderGordonMiller
