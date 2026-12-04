module

public import PaperLib.GroupTheory.Braid.SalvettiMatching
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.RingTheory.Finiteness.Defs

import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Multiset.Defs
import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.Nat.Choose.Lucas
import Mathlib.Data.Nat.Log
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.RingTheory.Noetherian.Basic

/-!
# Mod-Two Cohomology of the De Concini–Salvetti Complex: Fuks's Dimension Theorem

This module proves, solely under standard Lean axioms (zero `megatheorem`s), Fuks's mod-$2$
cohomology dimension theorem for the De Concini–Salvetti cochain complex
`PaperLib.BraidGroup.SalvettiComplex` via Lucas's theorem, the dyadic-support multiset block
decomposition, and the discrete Morse matching machinery of
`PaperLib.GroupTheory.Braid.SalvettiMatching`:

- `PaperLib.BraidGroup.finite_and_finrank_salvettiCohomology_modTwo`: for every $n, k \in
  \mathbb{N}$, $H^k(C_{\mathrm{Sal}}^\bullet(n; \mathbb{F}_2))$ is finite-dimensional over
  $\mathbb{F}_2$ of dimension equal to the number of dyadic power multisets of cardinality
  $n - k$ summing to $n$ (for $k \le n$) and $0$ (for $k > n$).

## References

- D. B. Fuks, "Cohomology of the braid group mod 2", *Funktsional. Anal. i Prilozhen.* **4**
  (1970), no. 2, 62–73, Sections 2–3, Theorems 1–2.
- C. De Concini and M. Salvetti, "Cohomology of Artin groups", *Math. Res. Lett.* **3** (1996),
  no. 2, 293–297, Theorem 1 (DOI: `10.4310/MRL.1996.v3.n2.a13`).
- C. De Concini, C. Procesi, and M. Salvetti, "Arithmetic properties of the cohomology of braid
  groups", *Topology* **40** (2001), no. 4, 739–751, Sections 1–2
  (DOI: `10.1016/S0040-9383(99)00081-6`).
-/

public section

namespace PaperLib

namespace BraidGroup

section ModTwoFuks

private theorem testBit_eq_div_mod_two (a e : ℕ) :
    a.testBit e = decide ((a / 2 ^ e) % 2 = 1) := by
  induction e generalizing a with
  | zero => simp [Nat.testBit_zero]
  | succ e ih =>
    rw [← Nat.testBit_div_two, ih (a / 2), Nat.div_div_eq_div_mul, ← pow_succ']

private theorem choose_add_mod_two :
    ∀ s a b : ℕ, a + b = s → (a + b).choose a % 2 = if a &&& b = 0 then 1 else 0 := by
  intro s
  induction s using Nat.strong_induction_on with | ind s ih =>
  intro a b hs
  by_cases h0 : a + b = 0
  · have ha : a = 0 := by omega
    have hb : b = 0 := by omega
    subst ha hb; decide
  · have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    have hluc := Choose.choose_modEq_choose_mod_mul_choose_div_nat (n := a + b) (k := a) (p := 2)
    change (a + b).choose a % 2 =
      (((a + b) % 2).choose (a % 2) * ((a + b) / 2).choose (a / 2)) % 2 at hluc
    rw [hluc]
    by_cases h11 : a % 2 = 1 ∧ b % 2 = 1
    · have hmod : (a + b) % 2 = 0 := by omega
      have hand : (a &&& b) ≠ 0 := by
        intro h
        have hb0 := congrArg (fun n ↦ n.testBit 0) h
        simp [Nat.testBit_zero, h11.1, h11.2] at hb0
      simp [hmod, h11.1, hand]
    · have hdiv : (a + b) / 2 = a / 2 + b / 2 := by omega
      have hmod_c : ((a + b) % 2).choose (a % 2) = 1 := by
        have hmod : (a + b) % 2 = a % 2 + b % 2 := by omega
        rw [hmod]
        have ha2 : a % 2 < 2 := Nat.mod_lt _ (by omega)
        have hb2 : b % 2 < 2 := Nat.mod_lt _ (by omega)
        interval_cases (a % 2) <;> interval_cases (b % 2) <;> simp_all
      rw [hmod_c, one_mul, hdiv, ih (a / 2 + b / 2) (by omega) (a / 2) (b / 2) rfl]
      have hand_iff : a / 2 &&& b / 2 = 0 ↔ a &&& b = 0 := by
        constructor
        · intro h
          apply Nat.eq_of_testBit_eq fun i ↦ ?_
          cases i with
          | zero =>
            simp only [Nat.testBit_zero]
            have : a % 2 = 0 ∨ b % 2 = 0 := by omega
            rcases this with ha | hb
            · simp [ha]
            · simp [hb]
          | succ i' =>
            have hi := congrArg (fun n ↦ n.testBit i') h
            simpa [Nat.testBit_and, Nat.testBit_div_two] using hi
        · intro h
          apply Nat.eq_of_testBit_eq fun i ↦ ?_
          have hi := congrArg (fun n ↦ n.testBit (i + 1)) h
          simpa [Nat.testBit_and, Nat.testBit_div_two] using hi
      by_cases h : a &&& b = 0
      · simp [h, hand_iff.mpr h]
      · simp [h, mt hand_iff.mp h]

private theorem salvettiWeight_zmodTwo (a b : ℕ) :
    (salvettiWeight a b : ZMod 2) = if a &&& b = 0 then 1 else 0 := by
  have hmod : salvettiWeight a b % 2 = if a &&& b = 0 then 1 else 0 := by
    rw [salvettiWeight_def]
    by_cases hodd : Odd a ∧ Odd b
    · by_cases hand : a &&& b = 0
      · exfalso
        rw [Nat.odd_iff, Nat.odd_iff] at hodd
        have hb0 := congrArg (fun n ↦ n.testBit 0) hand
        simp [Nat.testBit_zero, hodd.1, hodd.2] at hb0
      · simp [hodd, hand]
    · have hdiv : (a + b) / 2 = a / 2 + b / 2 := by
        rw [Nat.odd_iff, Nat.odd_iff] at hodd; omega
      by_cases hand : a &&& b = 0
      · simp only [hodd, hand, ↓reduceIte, hdiv,
          choose_add_mod_two (a / 2 + b / 2) (a / 2) (b / 2) rfl]
        have hdiv_and : a / 2 &&& b / 2 = 0 := by
          apply Nat.eq_of_testBit_eq fun i ↦ ?_
          have hi := congrArg (fun n ↦ n.testBit (i + 1)) hand
          simpa [Nat.testBit_and, Nat.testBit_div_two] using hi
        simp [hdiv_and]
      · simp only [hodd, hand, ↓reduceIte, hdiv,
          choose_add_mod_two (a / 2 + b / 2) (a / 2) (b / 2) rfl]
        have hdiv_and : a / 2 &&& b / 2 ≠ 0 := by
          intro h
          apply hand
          apply Nat.eq_of_testBit_eq fun i ↦ ?_
          cases i with
          | zero =>
            rw [Nat.odd_iff, Nat.odd_iff] at hodd
            have : a % 2 = 0 ∨ b % 2 = 0 := by omega
            rcases this with ha | hb
            · simp [Nat.testBit_zero, ha]
            · simp [Nat.testBit_zero, hb]
          | succ i' =>
            have hi := congrArg (fun n ↦ n.testBit i') h
            simpa [Nat.testBit_and, Nat.testBit_div_two] using hi
        simp [hdiv_and]
  have hcast : (salvettiWeight a b : ZMod 2) = ((salvettiWeight a b % 2 : ℕ) : ZMod 2) := by
    conv_lhs => rw [← Nat.mod_add_div (salvettiWeight a b) 2]
    push_cast
    have h2 : (2 : ZMod 2) = 0 := rfl
    simp [h2]
  rw [hcast, hmod]
  split_ifs <;> simp

private theorem salvettiWeight_zmodTwo_ne_zero_iff (a b : ℕ) :
    (salvettiWeight a b : ZMod 2) ≠ 0 ↔ a &&& b = 0 := by
  rw [salvettiWeight_zmodTwo]
  split_ifs with h <;> simp [h]

private theorem testBit_add_of_and_eq_zero :
    ∀ s a b : ℕ, a + b = s → a &&& b = 0 →
      ∀ i : ℕ, (a + b).testBit i = (a.testBit i || b.testBit i) := by
  intro s
  induction s using Nat.strong_induction_on with | ind s ih =>
  intro a b hs hand i
  by_cases h0 : a + b = 0
  · have ha : a = 0 := by omega
    have hb : b = 0 := by omega
    subst ha hb; simp
  · have hno : ¬ (a % 2 = 1 ∧ b % 2 = 1) := by
      intro h11
      have hb0 := congrArg (fun n ↦ n.testBit 0) hand
      simp [Nat.testBit_zero, h11.1, h11.2] at hb0
    cases i with
    | zero =>
      simp only [Nat.testBit_zero]
      have ha2 : a % 2 < 2 := Nat.mod_lt _ (by omega)
      have hb2 : b % 2 < 2 := Nat.mod_lt _ (by omega)
      interval_cases ha : a % 2 <;> interval_cases hb : b % 2 <;> simp_all <;> omega
    | succ i' =>
      have hdiv : (a + b) / 2 = a / 2 + b / 2 := by omega
      have hand' : a / 2 &&& b / 2 = 0 := by
        apply Nat.eq_of_testBit_eq fun j ↦ ?_
        have hj := congrArg (fun n ↦ n.testBit (j + 1)) hand
        simpa [Nat.testBit_and, Nat.testBit_div_two] using hj
      rw [← Nat.testBit_div_two, hdiv,
        ih (a / 2 + b / 2) (by omega) (a / 2) (b / 2) rfl hand' i',
        Nat.testBit_div_two, Nat.testBit_div_two]

private theorem two_pow_nonsplit_zmodTwo (e a : ℕ) (ha1 : 1 ≤ a) (ha2 : a < 2 ^ e) :
    (salvettiWeight a (2 ^ e - a) : ZMod 2) = 0 := by
  by_contra hne
  have hand := (salvettiWeight_zmodTwo_ne_zero_iff a (2 ^ e - a)).mp hne
  have hbit := testBit_add_of_and_eq_zero _ a (2 ^ e - a) rfl hand e
  rw [Nat.add_sub_cancel' (Nat.le_of_lt ha2), Nat.testBit_two_pow_self] at hbit
  have ha_f : a.testBit e = false := Nat.testBit_eq_false_of_lt ha2
  have hb_f : (2 ^ e - a).testBit e = false := Nat.testBit_eq_false_of_lt (by omega)
  rw [ha_f, hb_f] at hbit
  exact Bool.noConfusion hbit

/-- The multiset of bit positions appearing in the binary expansion of `n : ℕ`. -/
private def natBits (n : ℕ) : Multiset ℕ :=
  ((Finset.range n).filter fun i ↦ n.testBit i).val

private theorem mem_natBits_iff {n i : ℕ} : i ∈ natBits n ↔ n.testBit i = true := by
  simp only [natBits, Finset.mem_val, Finset.mem_filter, Finset.mem_range, and_iff_right_iff_imp]
  intro h
  have hge : 2 ^ i ≤ n := Nat.ge_two_pow_of_testBit h
  exact Nat.lt_two_pow_self.trans_le hge

private theorem natBits_two_pow (e : ℕ) : natBits (2 ^ e) = {e} := by
  have hfin : ((Finset.range (2 ^ e)).filter fun i ↦ (2 ^ e).testBit i) = {e} := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton, Nat.testBit_two_pow,
      decide_eq_true_eq]
    exact ⟨fun ⟨_, h⟩ ↦ h.symm, fun h ↦ ⟨h ▸ Nat.lt_two_pow_self, h.symm⟩⟩
  simpa [natBits] using congrArg Finset.val hfin

private theorem natBits_add_of_and_eq_zero {a b : ℕ} (hand : a &&& b = 0) :
    natBits (a + b) = natBits a + natBits b := by
  let Sa := (Finset.range a).filter fun i ↦ a.testBit i
  let Sb := (Finset.range b).filter fun i ↦ b.testBit i
  let Sab := (Finset.range (a + b)).filter fun i ↦ (a + b).testBit i
  have hdisj : Disjoint Sa Sb := by
    rw [Finset.disjoint_left]
    intro i hia hib
    have ha : a.testBit i = true := (Finset.mem_filter.mp hia).2
    have hb : b.testBit i = true := (Finset.mem_filter.mp hib).2
    have h0 := congrArg (fun n ↦ n.testBit i) hand
    simp [Nat.testBit_and, ha, hb] at h0
  have hunion : Sab = Sa.disjUnion Sb hdisj := by
    ext i
    simp only [Sab, Sa, Sb, Finset.mem_disjUnion]
    change i ∈ natBits (a + b) ↔ i ∈ natBits a ∨ i ∈ natBits b
    rw [mem_natBits_iff, mem_natBits_iff, mem_natBits_iff,
      testBit_add_of_and_eq_zero _ a b rfl hand i, Bool.or_eq_true]
  change Sab.val = Sa.val + Sb.val
  rw [hunion, Finset.disjUnion_val]

private theorem sum_map_two_pow_natBits : ∀ n : ℕ, ((natBits n).map (2 ^ ·)).sum = n := by
  intro n
  induction n using Nat.strong_induction_on with | ind n ih =>
  by_cases h0 : n = 0
  · subst h0; simp [natBits]
  · let e := Nat.log 2 n
    have hle : 2 ^ e ≤ n := Nat.pow_log_le_self 2 h0
    have hlt : n < 2 ^ (e + 1) := Nat.lt_pow_succ_log_self (by decide) n
    let r := n - 2 ^ e
    have hr_lt : r < 2 ^ e := by simp only [r, pow_succ] at hlt ⊢; omega
    have hand : 2 ^ e &&& r = 0 := by
      apply Nat.eq_of_testBit_eq fun i ↦ ?_
      rw [Nat.testBit_and, Nat.testBit_two_pow, Nat.zero_testBit]
      by_cases hi : e = i
      · subst hi; simp [Nat.testBit_eq_false_of_lt hr_lt]
      · simp [hi]
    have hsplit : 2 ^ e + r = n := Nat.add_sub_cancel' hle
    have hbits := natBits_add_of_and_eq_zero hand
    rw [hsplit, natBits_two_pow] at hbits
    rw [hbits, Multiset.map_add, Multiset.sum_add]
    simp [ih r (by omega), hsplit]

private theorem mem_list_sum_multiset {x : ℕ} {l : List (Multiset ℕ)} :
    x ∈ l.sum ↔ ∃ s ∈ l, x ∈ s := by
  induction l with
  | nil => simp
  | cons a t ih => simp [ih]

private theorem card_le_sum_map_two_pow (M : Multiset ℕ) :
    M.card ≤ (M.map (2 ^ ·)).sum := by
  induction M using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    simp only [Multiset.card_cons, Multiset.map_cons, Multiset.sum_cons]
    have : 1 ≤ 2 ^ a := Nat.one_le_two_pow
    omega

/-- The dyadic power multiset of a Salvetti composition `c`, obtained by summing the binary
support multisets of all parts of `c`. -/
private def compDyadicMultiset {n k : ℕ} (c : SalvettiComp n k) : Multiset ℕ :=
  (c.1.map natBits).sum

private theorem sum_map_two_pow_compDyadicMultiset {n k : ℕ} (c : SalvettiComp n k) :
    ((compDyadicMultiset c).map (2 ^ ·)).sum = n := by
  have hgen : ∀ l : List ℕ, (((l.map natBits).sum).map (2 ^ ·)).sum = l.sum := by
    intro l
    induction l with
    | nil => simp
    | cons a t ih =>
      simp only [List.map_cons, List.sum_cons, Multiset.map_add, Multiset.sum_add,
        sum_map_two_pow_natBits, ih]
  exact (hgen c.1).trans c.2.2.1

private theorem compDyadicMultiset_splitComp {n k : ℕ} (c : SalvettiComp n (k + 1))
    (t : ℕ) (ht : t < c.1.length) (a : ℕ) (ha1 : 1 ≤ a) (ha2 : a < c.1[t])
    (hw : (salvettiWeight a (c.1[t] - a) : ZMod 2) ≠ 0) :
    compDyadicMultiset (splitComp c t ht a ha1 ha2) = compDyadicMultiset c := by
  have hand := (salvettiWeight_zmodTwo_ne_zero_iff a (c.1[t] - a)).mp hw
  have hbits : natBits a + natBits (c.1[t] - a) = natBits c.1[t] := by
    rw [← natBits_add_of_and_eq_zero hand, Nat.add_sub_cancel' (Nat.le_of_lt ha2)]
  dsimp only [compDyadicMultiset]
  rw [coe_splitComp]
  have hsplit_eq : splitList c.1 t a =
      c.1.take t ++ [a, c.1[t] - a] ++ c.1.drop (t + 1) := by
    have hlen : (splitList c.1 t a).length = c.1.length + 1 := length_splitList ht
    refine List.ext_getElem
      (by simp [hlen, Nat.min_eq_left (Nat.le_of_lt ht)]; omega) fun i h1 h2 ↦ ?_
    by_cases hlt1 : i < t
    · rw [getElem_splitList_lt hlt1 h1 (by omega)]
      simp [List.append_assoc, List.getElem_append_left, hlt1, Nat.min_eq_left (Nat.le_of_lt ht)]
    · by_cases heq1 : i = t
      · subst i
        rw [getElem_splitList_eq ht]
        simp [List.append_assoc, List.getElem_append_right, Nat.min_eq_left (Nat.le_of_lt ht)]
      · by_cases heq2 : i = t + 1
        · subst i
          rw [getElem_splitList_succ ht]
          simp [List.append_assoc, List.getElem_append_right, Nat.min_eq_left (Nat.le_of_lt ht)]
        · rw [getElem_splitList_gt ht (by omega) h1]
          have htake : (c.1.take t).length = t := by simp [Nat.min_eq_left (Nat.le_of_lt ht)]
          rw [List.getElem_append_right (by simp [htake]; omega)]
          simp only [List.length_append, List.length_cons, List.length_nil, htake,
            List.getElem_drop]
          congr 1; omega
  have horig : c.1 = c.1.take t ++ [c.1[t]] ++ c.1.drop (t + 1) := by
    conv_lhs => rw [← List.take_append_drop t c.1, List.drop_eq_getElem_cons ht]
    simp
  rw [hsplit_eq]
  conv_rhs => rw [horig]
  simp only [List.map_append, List.sum_append, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, add_zero, hbits]

private theorem compDyadicMultiset_mergeComp {n k : ℕ} (c : SalvettiComp n k)
    (t : ℕ) (ht : t + 1 < c.1.length) (hand : c.1[t] &&& c.1[t + 1] = 0) :
    compDyadicMultiset (mergeComp c t ht) = compDyadicMultiset c := by
  have hbits : natBits (c.1[t] + c.1[t + 1]) = natBits c.1[t] + natBits c.1[t + 1] :=
    natBits_add_of_and_eq_zero hand
  dsimp only [compDyadicMultiset]
  rw [coe_mergeComp]
  have hmerge_eq : mergeList c.1 t =
      c.1.take t ++ [c.1[t] + c.1[t + 1]] ++ c.1.drop (t + 2) := by
    have hlen : (mergeList c.1 t).length = c.1.length - 1 := mergeList_length ht
    refine List.ext_getElem (by simp [hlen, Nat.min_eq_left (by omega : t ≤ c.1.length)]; omega)
      fun i h1 h2 ↦ ?_
    by_cases hlt1 : i < t
    · rw [getElem_mergeList_lt hlt1 h1 (by omega)]
      simp [List.append_assoc, List.getElem_append_left, hlt1,
        Nat.min_eq_left (by omega : t ≤ c.1.length)]
    · by_cases heq1 : i = t
      · subst i
        rw [getElem_mergeList_eq ht]
        simp [List.append_assoc, List.getElem_append_right,
          Nat.min_eq_left (by omega : t ≤ c.1.length)]
      · rw [getElem_mergeList_gt ht (by omega) h1]
        have htake : (c.1.take t).length = t := by
          simp [Nat.min_eq_left (by omega : t ≤ c.1.length)]
        rw [List.getElem_append_right (by simp [htake]; omega)]
        simp only [List.length_append, List.length_cons, List.length_nil, htake,
          List.getElem_drop]
        congr 1; omega
  have horig : c.1 = c.1.take t ++ [c.1[t], c.1[t + 1]] ++ c.1.drop (t + 2) := by
    conv_lhs =>
      rw [← List.take_append_drop t c.1, List.drop_eq_getElem_cons (by omega : t < c.1.length),
        List.drop_eq_getElem_cons ht]
    simp
  rw [hmerge_eq]
  conv_rhs => rw [horig]
  simp only [List.map_append, List.sum_append, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, add_zero, hbits]

private noncomputable def blockCohomologyCastModTwo (n : ℕ)
    (P : ∀ j, SalvettiComp n j → Prop) [∀ j, DecidablePred (P j)] {k₁ k₂ : ℕ} (h : k₁ = k₂) :
    blockCohomology (ZMod 2) n P k₁ ≃ₗ[ZMod 2] blockCohomology (ZMod 2) n P k₂ :=
  h ▸ LinearEquiv.refl (ZMod 2) _

private theorem blockCohomology_dyadic_equiv :
    ∀ r (M : Multiset ℕ), M.card = r → ∀ (n k : ℕ),
      ((M.map (2 ^ ·)).sum = n ∧ k + M.card = n →
        Nonempty (blockCohomology (ZMod 2) n (fun _ c ↦ compDyadicMultiset c = M) k ≃ₗ[ZMod 2]
          ZMod 2)) ∧
      (¬ ((M.map (2 ^ ·)).sum = n ∧ k + M.card = n) →
        Subsingleton (blockCohomology (ZMod 2) n (fun _ c ↦ compDyadicMultiset c = M) k)) := by
  intro r
  induction r with
  | zero =>
    intro M hcard n k
    have hM0 : M = 0 := Multiset.card_eq_zero.mp hcard
    subst hM0
    constructor
    · rintro ⟨hn, hk⟩
      simp only [Multiset.map_zero, Multiset.sum_zero, Multiset.card_zero, add_zero] at hn hk
      subst hn; rw [hk]
      have hmem0 : ∀ j (c : SalvettiComp 0 j),
          compDyadicMultiset c ∈ ({0} : Finset (Multiset ℕ)) := by
        intro j c
        have hnil : c.1 = [] := by
          by_contra hne
          obtain ⟨a, l, hl⟩ := List.exists_cons_of_ne_nil hne
          have h1 := c.2.1 a (by rw [hl]; simp)
          have hs := c.2.2.1; rw [hl, List.sum_cons] at hs; omega
        simp [compDyadicMultiset, hnil]
      let eBlock := salvettiCohomologyBlockEquiv (ZMod 2) 0 {0}
        (fun _ c ↦ compDyadicMultiset c) hmem0
        (fun _ c t ht a ha1 ha2 hw ↦ compDyadicMultiset_splitComp c t ht a ha1 ha2 hw) 0
      let eSingle :
          (∀ i : ({0} : Finset (Multiset ℕ)),
            blockCohomology (ZMod 2) 0 (fun _ c ↦ compDyadicMultiset c = i.1) 0) ≃ₗ[ZMod 2]
          blockCohomology (ZMod 2) 0 (fun _ c ↦ compDyadicMultiset c = 0) 0 :=
        { toFun := fun f ↦ f ⟨0, Finset.mem_singleton_self 0⟩
          invFun := fun x i ↦
            Eq.mp (congrArg
              (fun M ↦ blockCohomology (ZMod 2) 0 (fun _ c ↦ compDyadicMultiset c = M) 0)
              (Finset.mem_singleton.mp i.2).symm) x
          map_add' := fun _ _ ↦ rfl
          map_smul' := fun _ _ ↦ rfl
          left_inv := fun f ↦ funext fun ⟨m, hm⟩ ↦ by
            have hm0 : m = 0 := Finset.mem_singleton.mp hm
            subst hm0; rfl
          right_inv := fun _ ↦ rfl }
      exact ⟨(eBlock.trans eSingle).symm.trans
        (salvettiCohomologyZeroLinearEquivOfLeOne (ZMod 2) (Nat.zero_le 1))⟩
    · intro hnot
      have hempty : IsEmpty { c : SalvettiComp n k // compDyadicMultiset c = 0 } :=
        ⟨fun ⟨c, hc⟩ ↦ hnot (by
          have hsum := sum_map_two_pow_compDyadicMultiset c
          rw [hc] at hsum
          simp only [Multiset.map_zero, Multiset.sum_zero, Multiset.card_zero, add_zero] at hsum ⊢
          have hlen := c.2.2.2
          have hnil : c.1 = [] := by
            by_contra hne
            obtain ⟨a, l, hl⟩ := List.exists_cons_of_ne_nil hne
            have h1 := c.2.1 a (by rw [hl]; simp)
            have hs := c.2.2.1; rw [hl, List.sum_cons] at hs; omega
          rw [hnil, List.length_nil] at hlen
          exact ⟨hsum, by omega⟩)⟩
      have : Subsingleton (BlockCochain (ZMod 2) n (fun _ c ↦ compDyadicMultiset c = 0) k) :=
        inferInstance
      have : Subsingleton (blockZ (ZMod 2) n (fun _ c ↦ compDyadicMultiset c = 0) k) :=
        inferInstance
      exact Submodule.Quotient.subsingleton_iff.mpr (Subsingleton.elim _ _)
  | succ r ih =>
    intro M hcard n k
    have hM_ne : M ≠ 0 := fun h ↦ by simp [h] at hcard
    let e := M.toFinset.min' (Multiset.toFinset_nonempty.mpr hM_ne)
    have he_mem : e ∈ M := Multiset.mem_toFinset.mp (Finset.min'_mem _ _)
    have he_le : ∀ x ∈ M, e ≤ x := fun x hx ↦ Finset.min'_le _ _ (Multiset.mem_toFinset.mpr hx)
    let E := 2 ^ e
    have hE_pos : 1 ≤ E := Nat.one_le_two_pow
    have hP_ge_E : ∀ j (c : SalvettiComp n j), compDyadicMultiset c = M →
        ∀ a ∈ c.1, E ≤ a := by
      intro j c hc a ha
      have ha_pos : 1 ≤ a := c.2.1 a ha
      have hnb_ne : natBits a ≠ 0 := by
        intro h0
        have hsum := sum_map_two_pow_natBits a
        rw [h0] at hsum; simp at hsum; omega
      obtain ⟨x, hx⟩ := Multiset.exists_mem_of_ne_zero hnb_ne
      have hxM : x ∈ M := by
        rw [← hc]
        dsimp only [compDyadicMultiset]
        exact mem_list_sum_multiset.mpr ⟨natBits a, List.mem_map_of_mem ha, hx⟩
      have hlex : e ≤ x := he_le x hxM
      have hpow : E ≤ 2 ^ x := Nat.pow_le_pow_right (by decide) hlex
      exact hpow.trans (Nat.ge_two_pow_of_testBit (mem_natBits_iff.mp hx))
    have hP_has_e : ∀ j (c : SalvettiComp n j), compDyadicMultiset c = M →
        ∃ a ∈ c.1, a.testBit e = true := by
      intro j c hc
      have hec : e ∈ (c.1.map natBits).sum := by
        change e ∈ compDyadicMultiset c; rw [hc]; exact he_mem
      obtain ⟨s, hs, hes⟩ := mem_list_sum_multiset.mp hec
      obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hs
      exact ⟨a, ha, mem_natBits_iff.mp hes⟩
    by_cases hsmall : n < E ∨ k < E - 1
    · have hempty : IsEmpty { c : SalvettiComp n k // compDyadicMultiset c = M } := by
        refine ⟨fun ⟨c, hc⟩ ↦ ?_⟩
        obtain ⟨a, ha, _⟩ := hP_has_e k c hc
        have hlen_pos : 1 ≤ c.1.length := Nat.succ_le_of_lt (List.length_pos_of_mem ha)
        have hsum_ge : E * c.1.length ≤ c.1.sum := by
          have := List.sum_le_sum (l := c.1) (f := fun _ ↦ E) (g := id) (hP_ge_E k c hc)
          simpa [List.sum_const_nat, mul_comm] using this
        rw [c.2.2.1] at hsum_ge
        have hlen_k := c.2.2.2
        rcases hsmall with hnE | hkE
        · have : E ≤ E * c.1.length := Nat.le_mul_of_pos_right E hlen_pos
          omega
        · have : (E - 1) * c.1.length ≤ k := by
            have hmul : E * c.1.length = (E - 1) * c.1.length + 1 * c.1.length := by
              rw [← Nat.add_mul, Nat.sub_add_cancel hE_pos]
            omega
          have : E - 1 ≤ (E - 1) * c.1.length := Nat.le_mul_of_pos_right (E - 1) hlen_pos
          omega
      have : Subsingleton (BlockCochain (ZMod 2) n (fun _ c ↦ compDyadicMultiset c = M) k) :=
        inferInstance
      have : Subsingleton (blockZ (ZMod 2) n (fun _ c ↦ compDyadicMultiset c = M) k) :=
        inferInstance
      have hsub :
          Subsingleton (blockCohomology (ZMod 2) n (fun _ c ↦ compDyadicMultiset c = M) k) :=
        Submodule.Quotient.subsingleton_iff.mpr (Subsingleton.elim _ _)
      refine ⟨fun ⟨hsum, hkcard⟩ ↦ ?_, fun _ ↦ hsub⟩
      exfalso
      have hMsum : E ≤ (M.map (2 ^ ·)).sum :=
        Multiset.single_le_sum (fun _ _ ↦ Nat.zero_le _) _ (Multiset.mem_map_of_mem (2 ^ ·) he_mem)
      rcases hsmall with hnE | hkE
      · omega
      · have hMsum2 : E + (M.card - 1) ≤ (M.map (2 ^ ·)).sum := by
          have hcons := Multiset.cons_erase he_mem
          rw [← hcons, Multiset.map_cons, Multiset.sum_cons, Multiset.card_cons]
          have hge1 := card_le_sum_map_two_pow (M.erase e)
          omega
        omega
    · push Not at hsmall
      obtain ⟨hnE, hkE⟩ := hsmall
      have hker :
          (∀ z : SalvettiCochain (ZMod 2) n 0,
            (∀ c, ¬ (compDyadicMultiset c = M ∧ c.1.getLast? ≠ some E) → z c = 0) →
            salvettiDiff (ZMod 2) n 0 z = 0 → z = 0) ∧
          (∀ m (z : SalvettiCochain (ZMod 2) n (m + 1)),
            (∀ c, ¬ (compDyadicMultiset c = M ∧ c.1.getLast? ≠ some E) → z c = 0) →
            salvettiDiff (ZMod 2) n (m + 1) z = 0 →
            ∃ y : SalvettiCochain (ZMod 2) n m,
              (∀ c, ¬ (compDyadicMultiset c = M ∧ c.1.getLast? ≠ some E) → y c = 0) ∧
                salvettiDiff (ZMod 2) n m y = z) := by
        refine exact_of_lastIdx_matching (ZMod 2) n (fun a ↦ a.testBit e) E hE_pos
          Nat.testBit_two_pow_self (fun _ c ↦ compDyadicMultiset c = M)
          hP_has_e hP_ge_E
          (fun j c t ht a ha1 ha2 hw ↦ by rw [compDyadicMultiset_splitComp c t ht a ha1 ha2 hw])
          (fun j c t ht hc hE hf ↦ by
            have hand : c.1[t] &&& c.1[t + 1] = 0 := by
              rw [hE]
              apply Nat.eq_of_testBit_eq fun i ↦ ?_
              rw [Nat.testBit_and, Nat.testBit_two_pow, Nat.zero_testBit]
              by_cases hi : e = i
              · subst hi; simp [hf]
              · simp [hi]
            rw [compDyadicMultiset_mergeComp c t ht hand]; exact hc)
          ?_ ?_ ?_ (two_pow_nonsplit_zmodTwo e) ?_
        · intro j c t ht a _ ha2 _ hw
          have hand := (salvettiWeight_zmodTwo_ne_zero_iff a (c.1[t] - a)).mp hw
          have hbit := testBit_add_of_and_eq_zero _ a (c.1[t] - a) rfl hand e
          rw [Nat.add_sub_cancel' (Nat.le_of_lt ha2)] at hbit
          have hboth : ¬ (a.testBit e = true ∧ (c.1[t] - a).testBit e = true) := by
            rintro ⟨h1, h2⟩
            have h0 := congrArg (fun x ↦ x.testBit e) hand
            simp [Nat.testBit_and, h1, h2] at h0
          exact ⟨by rw [hbit, Bool.or_eq_true], hboth⟩
        · intro b _ hb
          have hand : E &&& b = 0 := by
            apply Nat.eq_of_testBit_eq fun i ↦ ?_
            rw [Nat.testBit_and, Nat.testBit_two_pow, Nat.zero_testBit]
            by_cases hi : e = i
            · subst hi; simp [hb]
            · simp [hi]
          rw [testBit_add_of_and_eq_zero _ E b rfl hand e, Nat.testBit_two_pow_self, Bool.true_or]
        · intro a ha1 ha2
          have hq : (a / E) % 2 = 1 := by
            rw [testBit_eq_div_mod_two] at ha2
            exact of_decide_eq_true ha2
          have hsub_div : (a - E) / E = a / E - 1 := by
            have h1 : a = (a - E) + E := (Nat.sub_add_cancel (Nat.le_of_lt ha1)).symm
            have h2 := Nat.add_div_right (a - E) (by omega : 0 < E)
            rw [← h1] at h2
            rw [h2, Nat.add_sub_cancel]
          rw [testBit_eq_div_mod_two]
          change decide (((a - E) / E) % 2 = 1) = false
          rw [hsub_div, decide_eq_false_iff_not]
          omega
        · intro a ha1 ha2
          have hsub_f : (a - E).testBit e = false := by
            have hq : (a / E) % 2 = 1 := by
              rw [testBit_eq_div_mod_two] at ha2
              exact of_decide_eq_true ha2
            have hsub_div : (a - E) / E = a / E - 1 := by
              have h1 : a = (a - E) + E := (Nat.sub_add_cancel (Nat.le_of_lt ha1)).symm
              have h2 := Nat.add_div_right (a - E) (by omega : 0 < E)
              rw [← h1] at h2
              rw [h2, Nat.add_sub_cancel]
            rw [testBit_eq_div_mod_two]
            change decide (((a - E) / E) % 2 = 1) = false
            rw [hsub_div, decide_eq_false_iff_not]
            omega
          have hand : E &&& (a - E) = 0 := by
            apply Nat.eq_of_testBit_eq fun i ↦ ?_
            rw [Nat.testBit_and, Nat.testBit_two_pow, Nat.zero_testBit]
            by_cases hi : e = i
            · subst hi; simp [hsub_f]
            · simp [hi]
          rw [salvettiWeight_zmodTwo]
          simp only [hand, ↓reduceIte]
          exact isUnit_one
      let n₁ := n - E
      let k₁ := k - (E - 1)
      have hn_eq : n = n₁ + E := (Nat.sub_add_cancel hnE).symm
      have hk_eq : (E - 1) + k₁ = k := Nat.add_sub_cancel' hkE
      have hP_app : ∀ j (c : SalvettiComp n₁ j),
          compDyadicMultiset c = M.erase e ↔
            compDyadicMultiset (⟨c.1 ++ [E], by
              intro a ha
              rcases List.mem_append.mp ha with ha | ha
              · exact c.2.1 a ha
              · exact (List.mem_singleton.mp ha) ▸ hE_pos,
              by simp [c.2.2.1, hn_eq],
              by simp only [List.length_append, List.length_cons, List.length_nil]
                 have := c.2.2.2; omega⟩ : SalvettiComp n ((E - 1) + j)) = M := by
        intro j c
        dsimp only [compDyadicMultiset]
        simp only [List.map_append, List.sum_append, List.map_cons, List.map_nil, List.sum_cons,
          List.sum_nil, add_zero]
        have hbitsE : natBits E = {e} := natBits_two_pow e
        rw [hbitsE]
        have hcons : e ::ₘ M.erase e = M := Multiset.cons_erase he_mem
        constructor
        · intro h; rw [h, add_comm, Multiset.singleton_add]; exact hcons
        · intro h
          rw [add_comm, Multiset.singleton_add] at h
          have := congrArg (fun m ↦ m.erase e) h
          simpa using this
      let eApp : blockCohomology (ZMod 2) n (fun _ c ↦ compDyadicMultiset c = M) ((E - 1) + k₁)
          ≃ₗ[ZMod 2]
          blockCohomology (ZMod 2) n₁ (fun _ c ↦ compDyadicMultiset c = M.erase e) k₁ :=
        blockAppendRestrictCohomology (ZMod 2) hE_pos hn_eq
          (fun _ c ↦ compDyadicMultiset c = M.erase e)
          (fun _ c ↦ compDyadicMultiset c = M)
          (fun j c t ht a ha1 ha2 hw ↦ by rw [compDyadicMultiset_splitComp c t ht a ha1 ha2 hw])
          (two_pow_nonsplit_zmodTwo e) hP_app hker k₁
      let eStep : blockCohomology (ZMod 2) n (fun _ c ↦ compDyadicMultiset c = M) k ≃ₗ[ZMod 2]
          blockCohomology (ZMod 2) n₁ (fun _ c ↦ compDyadicMultiset c = M.erase e) k₁ :=
        (blockCohomologyCastModTwo n (fun _ c ↦ compDyadicMultiset c = M) hk_eq.symm).trans eApp
      have hMcard : M.card = (M.erase e).card + 1 := by
        have hcons := congrArg Multiset.card (Multiset.cons_erase he_mem)
        simpa using hcons.symm
      have hcard' : (M.erase e).card = r := by omega
      have hsum_iff : ((M.erase e).map (2 ^ ·)).sum = n₁ ∧ k₁ + (M.erase e).card = n₁ ↔
          (M.map (2 ^ ·)).sum = n ∧ k + M.card = n := by
        have hMsum : (M.map (2 ^ ·)).sum = E + ((M.erase e).map (2 ^ ·)).sum := by
          conv_lhs => rw [← Multiset.cons_erase he_mem]
          simp [E]
        dsimp only [n₁, k₁]
        constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> omega
      obtain ⟨ih_pos, ih_neg⟩ := ih (M.erase e) hcard' n₁ k₁
      refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
      · obtain ⟨eSub⟩ := ih_pos (hsum_iff.mpr h)
        exact ⟨eStep.trans eSub⟩
      · have : Subsingleton
            (blockCohomology (ZMod 2) n₁ (fun _ c ↦ compDyadicMultiset c = M.erase e) k₁) :=
          ih_neg (mt hsum_iff.mp h)
        exact eStep.toEquiv.subsingleton

private def boundedMultisets (B : ℕ) : ℕ → Finset (Multiset ℕ)
  | 0 => {0}
  | s + 1 => (boundedMultisets B s).biUnion fun m ↦ (Finset.range B).image fun i ↦ i ::ₘ m

private theorem mem_boundedMultisets_iff (B r : ℕ) (m : Multiset ℕ) :
    m ∈ boundedMultisets B r ↔ m.card = r ∧ ∀ i ∈ m, i < B := by
  induction r generalizing m with
  | zero =>
    simp only [boundedMultisets, Finset.mem_singleton, Multiset.card_eq_zero]
    exact ⟨fun h ↦ ⟨h, by simp [h]⟩, fun h ↦ h.1⟩
  | succ r ih =>
    simp only [boundedMultisets, Finset.mem_biUnion, Finset.mem_image, Finset.mem_range]
    constructor
    · rintro ⟨m', hm', i, hi, rfl⟩
      obtain ⟨hc, hlt⟩ := (ih m').mp hm'
      refine ⟨by simp [hc], fun j hj ↦ ?_⟩
      rcases Multiset.mem_cons.mp hj with rfl | hj'
      · exact hi
      · exact hlt j hj'
    · rintro ⟨hc, hlt⟩
      have hne : m ≠ 0 := fun h ↦ by simp [h] at hc
      obtain ⟨i, hi⟩ := Multiset.exists_mem_of_ne_zero hne
      have heq := Multiset.cons_erase hi
      rw [← heq] at hc hlt
      simp only [Multiset.card_cons, Nat.add_right_cancel_iff] at hc
      exact ⟨m.erase i, (ih _).mpr ⟨hc, fun j hj ↦ hlt j (Multiset.mem_cons_of_mem hj)⟩,
        i, hlt i (Multiset.mem_cons_self _ _), heq⟩

private def allDyadicMultisets (n : ℕ) : Finset (Multiset ℕ) :=
  (Finset.range (n + 1)).biUnion fun r ↦
    (boundedMultisets n r).filter fun m ↦ (m.map (2 ^ ·)).sum = n

private theorem mem_allDyadicMultisets_iff {n : ℕ} {m : Multiset ℕ} :
    m ∈ allDyadicMultisets n ↔ (m.map (2 ^ ·)).sum = n := by
  simp only [allDyadicMultisets, Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter,
    mem_boundedMultisets_iff]
  constructor
  · rintro ⟨_, _, _, hs⟩; exact hs
  · intro hs
    have hcard_le : m.card ≤ n := (card_le_sum_map_two_pow m).trans_eq hs
    refine ⟨m.card, by omega, ⟨rfl, fun i hi ↦ ?_⟩, hs⟩
    have hle : 2 ^ i ≤ (m.map (2 ^ ·)).sum :=
      Multiset.single_le_sum (fun _ _ ↦ Nat.zero_le _) _ (Multiset.mem_map_of_mem (2 ^ ·) hi)
    exact Nat.lt_two_pow_self.trans_le (hle.trans_eq hs)

/-- **Fuks's Mod-Two Cohomology Dimension Theorem (Salvetti Complex)**: for every $n, k \in
\mathbb{N}$ and any finite set `S` characterizing the dyadic power multisets of cardinality
$n - k$ summing to $n$, $H^k(C_{\mathrm{Sal}}^\bullet(n; \mathbb{F}_2))$ is finite-dimensional
over $\mathbb{F}_2$ of dimension `if k ≤ n then S.card else 0`. -/
theorem finite_and_finrank_salvettiCohomology_modTwo (n k : ℕ) (S : Finset (Multiset ℕ))
    (hS : ∀ m, m ∈ S ↔ m.card = n - k ∧ (m.map (2 ^ ·)).sum = n) :
    Module.Finite (ZMod 2) (salvettiCohomology (ZMod 2) n k) ∧
      Module.finrank (ZMod 2) (salvettiCohomology (ZMod 2) n k) =
        if k ≤ n then S.card else 0 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have : IsNoetherian (ZMod 2) (SalvettiCochain (ZMod 2) n k) :=
    isNoetherian_of_isNoetherianRing_of_finite _ _
  have : Module.Finite (ZMod 2) (salvettiZ (ZMod 2) n k) :=
    Module.Finite.iff_fg.mpr (IsNoetherian.noetherian _)
  have hfin_H : Module.Finite (ZMod 2) (salvettiCohomology (ZMod 2) n k) :=
    Module.Finite.of_surjective (Submodule.mkQ _) (Submodule.mkQ_surjective _)
  refine ⟨hfin_H, ?_⟩
  let eBlock := salvettiCohomologyBlockEquiv (ZMod 2) n (allDyadicMultisets n)
    (fun _ c ↦ compDyadicMultiset c)
    (fun _ c ↦ mem_allDyadicMultisets_iff.mpr (sum_map_two_pow_compDyadicMultiset c))
    (fun _ c t ht a ha1 ha2 hw ↦ compDyadicMultiset_splitComp c t ht a ha1 ha2 hw) k
  have hfin_b : ∀ M : allDyadicMultisets n,
      Module.Finite (ZMod 2)
        (blockCohomology (ZMod 2) n (fun _ c ↦ compDyadicMultiset c = M.1) k) := by
    intro M
    have : IsNoetherian (ZMod 2)
        (BlockCochain (ZMod 2) n (fun _ c ↦ compDyadicMultiset c = M.1) k) :=
      isNoetherian_of_isNoetherianRing_of_finite _ _
    have : Module.Finite (ZMod 2)
        (blockZ (ZMod 2) n (fun _ c ↦ compDyadicMultiset c = M.1) k) :=
      Module.Finite.iff_fg.mpr (IsNoetherian.noetherian _)
    exact Module.Finite.of_surjective (Submodule.mkQ _) (Submodule.mkQ_surjective _)
  rw [eBlock.finrank_eq, Module.finrank_pi_fintype (R := ZMod 2)]
  have hterm : ∀ M : allDyadicMultisets n,
      Module.finrank (ZMod 2)
        (blockCohomology (ZMod 2) n (fun _ c ↦ compDyadicMultiset c = M.1) k) =
      if k + M.1.card = n then 1 else 0 := by
    intro M
    have hMsum : (M.1.map (2 ^ ·)).sum = n := mem_allDyadicMultisets_iff.mp M.2
    obtain ⟨hpos, hneg⟩ := blockCohomology_dyadic_equiv M.1.card M.1 rfl n k
    split_ifs with hk
    · obtain ⟨e⟩ := hpos ⟨hMsum, hk⟩
      rw [e.finrank_eq, Module.finrank_self]
    · have : Subsingleton
          (blockCohomology (ZMod 2) n (fun _ c ↦ compDyadicMultiset c = M.1) k) :=
        hneg (fun ⟨_, h2⟩ ↦ hk h2)
      exact Module.finrank_eq_zero_of_subsingleton (ZMod 2) _
  simp_rw [hterm]
  rw [Finset.sum_coe_sort (allDyadicMultisets n) (fun M ↦ if k + M.card = n then 1 else 0),
    Finset.sum_boole, Nat.cast_id]
  split_ifs with hkn
  · congr 1
    ext M
    simp only [Finset.mem_filter, mem_allDyadicMultisets_iff, hS]
    constructor
    · rintro ⟨hs, hk⟩; exact ⟨by omega, hs⟩
    · rintro ⟨hc, hs⟩; exact ⟨hs, by omega⟩
  · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro M _; omega

end ModTwoFuks

end BraidGroup

end PaperLib
