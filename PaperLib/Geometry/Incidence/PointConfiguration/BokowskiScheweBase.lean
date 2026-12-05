module

public import PaperLib.Geometry.Incidence.PointConfiguration.BokowskiScheweCore
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Multiset.Sort
import Mathlib.Data.Nat.Bitwise

/-!
# Bokowski–Schewe Combinatorial Search Base: Catalog Isomorphism & Line-Key Invariant

This module provides the verified bit-level primitives (`ctz16`, `ctz17`, `popcount16`,
`popcount17`, sorting networks `sort3`/`sort4`/`sort6`), balanced catalog lookup tree (`CatTree`),
isomorphism certificate checker (`checkIso16`, `checkIso17`), isomorphism-invariant line-key
specification (`lineKeySpec`), and fast bitmask leaf verifiers (`checkLeaf16`, `checkLeaf17`)
for the formal proof of the Bokowski–Schewe `(16_4)` and `(17_4)` nonexistence theorem.

## References

- J. Bokowski and L. Schewe, *On the finite set of realizations of `(16_4)` and `(17_4)`
  configurations*, *Rev. Roumaine Math. Pures Appl.* **50** (2005), 483–493.
-/

public section

namespace PaperLib.PointConfiguration

/-! ### 1. Bit-Level Primitives and Sorting Networks -/

section BitPrimitives

/-- Count trailing zeros of a nonzero 8-bit natural number. -/
@[expose] def ctz8 (m : ℕ) : ℕ :=
  if Nat.beq (Nat.land m 0xf) 0 then
    if Nat.beq (Nat.land m 0x30) 0 then
      if Nat.beq (Nat.land m 0x40) 0 then 7 else 6
    else if Nat.beq (Nat.land m 0x10) 0 then 5 else 4
  else if Nat.beq (Nat.land m 0x3) 0 then
    if Nat.beq (Nat.land m 0x4) 0 then 3 else 2
  else if Nat.beq (Nat.land m 0x1) 0 then 1 else 0

/-- Count trailing zeros of a nonzero 16-bit natural number. -/
@[expose] def ctz16 (m : ℕ) : ℕ :=
  let lo := Nat.land m 0xff
  if Nat.beq lo 0 then Nat.add 8 (ctz8 (Nat.shiftRight m 8)) else ctz8 lo

/-- Count trailing zeros of a nonzero 17-bit natural number. -/
@[expose] def ctz17 (m : ℕ) : ℕ :=
  if Nat.beq (Nat.land m 0xffff) 0 then 16 else ctz16 m

/-- Bit-parallel popcount on 8-bit natural numbers. -/
@[expose] def pop8 (m : ℕ) : ℕ :=
  let m := Nat.sub m (Nat.land (Nat.shiftRight m 1) 0x55)
  let m := Nat.add (Nat.land m 0x33) (Nat.land (Nat.shiftRight m 2) 0x33)
  Nat.land (Nat.add m (Nat.shiftRight m 4)) 0xf

/-- Bit-parallel popcount on 16-bit natural numbers. -/
@[expose] def popcount16 (m : ℕ) : ℕ :=
  Nat.add (pop8 (Nat.land m 0xff)) (pop8 (Nat.shiftRight m 8))

/-- Bit-parallel popcount on 17-bit natural numbers. -/
@[expose] def popcount17 (m : ℕ) : ℕ :=
  Nat.add (popcount16 (Nat.land m 0xffff)) (Nat.land (Nat.shiftRight m 16) 1)

/-- Sort 2 natural numbers. -/
@[expose] def sort2 (a b : ℕ) : ℕ × ℕ :=
  if Nat.ble a b then (a, b) else (b, a)

/-- 3-element sorting network. -/
@[expose] def sort3 (a b c : ℕ) : ℕ × ℕ × ℕ :=
  let (a, b) := sort2 a b
  let (b, c) := sort2 b c
  let (a, b) := sort2 a b
  (a, b, c)

/-- 4-element sorting network. -/
@[expose] def sort4 (a b c d : ℕ) : ℕ × ℕ × ℕ × ℕ :=
  let (a, b) := sort2 a b
  let (c, d) := sort2 c d
  let (a, c) := sort2 a c
  let (b, d) := sort2 b d
  let (b, c) := sort2 b c
  (a, b, c, d)

/-- 6-element sorting network (12 comparators: two 3-element sorts plus 3 merge comparators). -/
@[expose] def sort6 (a b c d e f : ℕ) : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ :=
  let (a, b) := sort2 a b
  let (c, d) := sort2 c d
  let (e, f) := sort2 e f
  let (a, c) := sort2 a c
  let (c, e) := sort2 c e
  let (a, c) := sort2 a c
  let (b, d) := sort2 b d
  let (d, f) := sort2 d f
  let (b, d) := sort2 b d
  let (b, c) := sort2 b c
  let (d, e) := sort2 d e
  let (c, d) := sort2 c d
  (a, b, c, d, e, f)

lemma land_eq_zero_iff (m mask : ℕ) :
    (m &&& mask = 0) ↔ ∀ i, mask.testBit i = true → m.testBit i = false := by
  constructor
  · intro h i hi
    have := congrArg (fun x ↦ Nat.testBit x i) h
    simp only [Nat.testBit_and, hi, Bool.and_true, Nat.zero_testBit] at this
    exact this
  · intro h
    apply Nat.eq_of_testBit_eq; intro i
    simp only [Nat.testBit_and, Nat.zero_testBit]
    cases hm : mask.testBit i
    · simp
    · simp [h i hm]

lemma land_pow2_sub_one_eq_zero_iff (m n : ℕ) :
    (m &&& (2 ^ n - 1) = 0) ↔ ∀ i < n, m.testBit i = false := by
  rw [land_eq_zero_iff]
  constructor
  · intro h i hi; exact h i (by simp [Nat.testBit_two_pow_sub_one, hi])
  · intro h i hi
    rw [Nat.testBit_two_pow_sub_one] at hi
    exact h i (of_decide_eq_true hi)

private lemma nat_ne_zero_of_lt_pow2 {m n : ℕ} (h : m < 2 ^ n) (hne : m ≠ 0) :
    ∃ i < n, m.testBit i = true := by
  by_contra hall
  push Not at hall
  apply hne
  apply Nat.eq_of_testBit_eq; intro i
  simp only [Nat.zero_testBit]
  by_cases hi : i < n
  · cases hm : m.testBit i
    · rfl
    · exact absurd hm (hall i hi)
  · exact Nat.testBit_lt_two_pow (lt_of_lt_of_le h (Nat.pow_le_pow_right (by omega) (by omega)))

private lemma ctz8_spec_pair : ∀ hi lo : Fin 16,
    let x := 16 * hi.1 + lo.1
    x ≠ 0 → ctz8 x < 8 ∧ x.testBit (ctz8 x) = true ∧
      ∀ i : Fin 8, i.1 < ctz8 x → x.testBit i.1 = false := by
  decide

private lemma ctz8_spec_lt {x : ℕ} (hx : x < 256) (hne : x ≠ 0) :
    ctz8 x < 8 ∧ x.testBit (ctz8 x) = true ∧ ∀ i < ctz8 x, x.testBit i = false := by
  have hpair := ctz8_spec_pair ⟨x / 16, by omega⟩ ⟨x % 16, Nat.mod_lt x (by omega)⟩
  have hxeq : 16 * (x / 16) + x % 16 = x := Nat.div_add_mod x 16
  dsimp only at hpair
  rw [hxeq] at hpair
  obtain ⟨h1, h2, h3⟩ := hpair hne
  exact ⟨h1, h2, fun i hi ↦ h3 ⟨i, by omega⟩ hi⟩

private def bitSum8 (x : ℕ) : ℕ :=
  (if x.testBit 0 then 1 else 0) + (if x.testBit 1 then 1 else 0) +
  (if x.testBit 2 then 1 else 0) + (if x.testBit 3 then 1 else 0) +
  (if x.testBit 4 then 1 else 0) + (if x.testBit 5 then 1 else 0) +
  (if x.testBit 6 then 1 else 0) + (if x.testBit 7 then 1 else 0)

private lemma pop8_eq_bitSum8_pair : ∀ hi lo : Fin 16,
    pop8 (16 * hi.1 + lo.1) = bitSum8 (16 * hi.1 + lo.1) := by
  decide

private lemma pop8_eq_card_lt {x : ℕ} (hx : x < 256) :
    pop8 x = (Finset.univ.filter fun i : Fin 8 ↦ x.testBit i.1).card := by
  have hpair := pop8_eq_bitSum8_pair ⟨x / 16, by omega⟩ ⟨x % 16, Nat.mod_lt x (by omega)⟩
  dsimp only at hpair
  rw [Nat.div_add_mod x 16] at hpair
  rw [hpair, Finset.card_filter, Fin.sum_univ_eight]
  simp only [bitSum8, Fin.val_zero, Fin.val_one, Fin.val_two]
  rfl

private lemma ctz16_eq_ite (m : ℕ) :
    ctz16 m = if (m &&& 0xff) == 0 then 8 + ctz8 (m >>> 8) else ctz8 (m &&& 0xff) := rfl

private lemma ctz17_eq_ite (m : ℕ) :
    ctz17 m = if (m &&& 0xffff) == 0 then 16 else ctz16 m := rfl

lemma ctz16_spec {m : ℕ} (hlt : m < 2 ^ 16) (hne : m ≠ 0) :
    ctz16 m < 16 ∧ m.testBit (ctz16 m) = true ∧ ∀ i < ctz16 m, m.testBit i = false := by
  rw [ctz16_eq_ite]
  have h255 : (0xff : ℕ) = 2 ^ 8 - 1 := by norm_num
  have hlo_eq : m &&& 0xff = m % 256 := by rw [h255, Nat.and_two_pow_sub_one_eq_mod]
  have hhi_eq : m >>> 8 = m / 256 := Nat.shiftRight_eq_div_pow m 8
  by_cases h0 : m &&& 0xff = 0
  · simp only [beq_iff_eq, h0, ↓reduceIte]
    have hhi_lt : m >>> 8 < 256 := by rw [hhi_eq]; omega
    have hhi_ne : m >>> 8 ≠ 0 := by rw [hhi_eq]; rw [hlo_eq] at h0; omega
    obtain ⟨hc1, hc2, hc3⟩ := ctz8_spec_lt hhi_lt hhi_ne
    have z8 : ∀ i < 8, m.testBit i = false :=
      (land_pow2_sub_one_eq_zero_iff m 8).mp (by rwa [← h255])
    refine ⟨by omega, ?_, fun i hi ↦ ?_⟩
    · rw [Nat.testBit_shiftRight] at hc2
      exact hc2
    · by_cases hi8 : i < 8
      · exact z8 i hi8
      · have hci := hc3 (i - 8) (by omega)
        rw [Nat.testBit_shiftRight] at hci
        simpa [show 8 + (i - 8) = i by omega] using hci
  · simp only [beq_iff_eq, h0, ↓reduceIte]
    have hlo_lt : m &&& 0xff < 256 := by rw [hlo_eq]; exact Nat.mod_lt m (by omega)
    obtain ⟨hc1, hc2, hc3⟩ := ctz8_spec_lt hlo_lt h0
    refine ⟨by omega, ?_, fun i hi ↦ ?_⟩
    · rw [Nat.testBit_and, h255, Nat.testBit_two_pow_sub_one] at hc2
      simpa [hc1] using hc2
    · have hci := hc3 i hi
      rw [Nat.testBit_and, h255, Nat.testBit_two_pow_sub_one] at hci
      have hi8 : i < 8 := by omega
      simpa [hi8] using hci

lemma ctz17_spec {m : ℕ} (hlt : m < 2 ^ 17) (hne : m ≠ 0) :
    ctz17 m < 17 ∧ m.testBit (ctz17 m) = true ∧ ∀ i < ctz17 m, m.testBit i = false := by
  rw [ctz17_eq_ite]
  have h65535 : (0xffff : ℕ) = 2 ^ 16 - 1 := by norm_num
  have h255 : (0xff : ℕ) = 2 ^ 8 - 1 := by norm_num
  by_cases h : m &&& 0xffff = 0
  · simp only [beq_iff_eq, h, ↓reduceIte]
    have z16 : ∀ i < 16, m.testBit i = false :=
      (land_pow2_sub_one_eq_zero_iff m 16).mp (by rwa [← h65535])
    obtain ⟨i, hi17, hti⟩ := nat_ne_zero_of_lt_pow2 hlt hne
    have : i = 16 := by
      by_contra hne16
      exact absurd hti (by rw [z16 i (by omega)]; decide)
    subst this
    exact ⟨by omega, hti, z16⟩
  · simp only [beq_iff_eq, h, ↓reduceIte]
    have hlo_eq : ctz16 m = ctz16 (m &&& 0xffff) := by
      rw [ctz16_eq_ite, ctz16_eq_ite]
      have h1 : (m &&& 0xffff) &&& 0xff = m &&& 0xff := by
        apply Nat.eq_of_testBit_eq; intro i
        simp only [Nat.testBit_and, h65535, h255, Nat.testBit_two_pow_sub_one]
        by_cases h8 : i < 8
        · have h16 : i < 16 := by omega
          simp [h8, h16]
        · simp [h8]
      have h2 : ctz8 ((m &&& 0xffff) >>> 8) = ctz8 (m >>> 8) := by
        have ha : ∀ mask : ℕ, mask ≤ 0xff →
            (((m &&& 0xffff) >>> 8) &&& mask) = ((m >>> 8) &&& mask) := by
          intro mask hle
          apply Nat.eq_of_testBit_eq; intro i
          simp only [Nat.testBit_and, Nat.testBit_shiftRight, h65535, Nat.testBit_two_pow_sub_one]
          by_cases h8 : i < 8
          · have h16 : 8 + i < 16 := by omega
            simp [h16]
          · have hf : mask.testBit i = false :=
              Nat.testBit_lt_two_pow (lt_of_le_of_lt hle
                (lt_of_lt_of_le (by norm_num : 0xff < 2 ^ 8)
                  (Nat.pow_le_pow_right (by omega) (by omega))))
            simp [hf]
        unfold ctz8
        change (if (((m &&& 0xffff) >>> 8) &&& 0xf) == 0 then
          if (((m &&& 0xffff) >>> 8) &&& 0x30) == 0 then
            if (((m &&& 0xffff) >>> 8) &&& 0x40) == 0 then 7 else 6
          else if (((m &&& 0xffff) >>> 8) &&& 0x10) == 0 then 5 else 4
        else if (((m &&& 0xffff) >>> 8) &&& 0x3) == 0 then
          if (((m &&& 0xffff) >>> 8) &&& 0x4) == 0 then 3 else 2
        else if (((m &&& 0xffff) >>> 8) &&& 0x1) == 0 then 1 else 0) =
        (if ((m >>> 8) &&& 0xf) == 0 then
          if ((m >>> 8) &&& 0x30) == 0 then
            if ((m >>> 8) &&& 0x40) == 0 then 7 else 6
          else if ((m >>> 8) &&& 0x10) == 0 then 5 else 4
        else if ((m >>> 8) &&& 0x3) == 0 then
          if ((m >>> 8) &&& 0x4) == 0 then 3 else 2
        else if ((m >>> 8) &&& 0x1) == 0 then 1 else 0)
        simp only [ha 0xf (by omega), ha 0x30 (by omega), ha 0x40 (by omega),
          ha 0x10 (by omega), ha 0x3 (by omega), ha 0x4 (by omega), ha 0x1 (by omega)]
      rw [h1, h2]
    rw [hlo_eq]
    have hlt16 : m &&& 0xffff < 2 ^ 16 := by
      rw [h65535, Nat.and_two_pow_sub_one_eq_mod]
      exact Nat.mod_lt m (by norm_num)
    obtain ⟨hc1, hc2, hc3⟩ := ctz16_spec hlt16 h
    refine ⟨by omega, ?_, fun i hi ↦ ?_⟩
    · rw [Nat.testBit_and, h65535, Nat.testBit_two_pow_sub_one] at hc2
      simpa [hc1] using hc2
    · have hci := hc3 i hi
      rw [Nat.testBit_and, h65535, Nat.testBit_two_pow_sub_one] at hci
      have hi16 : i < 16 := by omega
      simpa [hi16] using hci

lemma popcount16_eq_card {m : ℕ} (hlt : m < 2 ^ 16) :
    popcount16 m = (Finset.univ.filter fun i : Fin 16 ↦ m.testBit i.1).card := by
  unfold popcount16
  change pop8 (m &&& 0xff) + pop8 (m >>> 8) = _
  have h255 : (0xff : ℕ) = 2 ^ 8 - 1 := by norm_num
  have hlo : m &&& 0xff < 256 := by
    rw [h255, Nat.and_two_pow_sub_one_eq_mod]; exact Nat.mod_lt m (by omega)
  have hhi : m >>> 8 < 256 := by rw [Nat.shiftRight_eq_div_pow]; omega
  rw [pop8_eq_card_lt hlo, pop8_eq_card_lt hhi]
  have h0 : (Finset.univ.filter fun i : Fin 8 ↦ (m &&& 0xff).testBit i.1).card =
      (Finset.univ.filter fun j : Fin 16 ↦ j.1 < 8 ∧ m.testBit j.1 = true).card := by
    refine Finset.card_bij (fun i _ ↦ (⟨i.1, by omega⟩ : Fin 16)) ?_
      (fun _ _ _ _ h ↦ Fin.ext (by simpa using congrArg Fin.val h)) ?_
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Nat.testBit_and, h255,
        Nat.testBit_two_pow_sub_one] at hi ⊢
      exact ⟨i.2, by simpa [i.2] using hi⟩
    · intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
      refine ⟨⟨j.1, hj.1⟩, ?_, by ext; rfl⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Nat.testBit_and, h255,
        Nat.testBit_two_pow_sub_one, hj.1, hj.2, decide_true, Bool.and_true]
  have h1 : (Finset.univ.filter fun i : Fin 8 ↦ (m >>> 8).testBit i.1).card =
      (Finset.univ.filter fun j : Fin 16 ↦ 8 ≤ j.1 ∧ m.testBit j.1 = true).card := by
    refine Finset.card_bij (fun i _ ↦ (⟨8 + i.1, by omega⟩ : Fin 16)) ?_ ?_ ?_
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Nat.testBit_shiftRight] at hi ⊢
      exact ⟨by omega, hi⟩
    · intro _ _ _ _ h; ext; have := congrArg Fin.val h; dsimp at this; omega
    · intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
      refine ⟨⟨j.1 - 8, by omega⟩, ?_, by ext; dsimp; omega⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Nat.testBit_shiftRight]
      simpa [show 8 + (j.1 - 8) = j.1 by omega] using hj.2
  rw [h0, h1]
  set s0 := Finset.univ.filter fun j : Fin 16 ↦ j.1 < 8 ∧ m.testBit j.1 = true
  set s1 := Finset.univ.filter fun j : Fin 16 ↦ 8 ≤ j.1 ∧ m.testBit j.1 = true
  have hu : (Finset.univ.filter fun i : Fin 16 ↦ m.testBit i.1 = true) = s0 ∪ s1 := by
    ext j; simp only [s0, s1, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    by_cases h8 : j.1 < 8 <;> simp [h8, show ¬ j.1 < 8 → 8 ≤ j.1 by omega]
  rw [hu, Finset.card_union_of_disjoint]
  rw [Finset.disjoint_left]; intro j hj0 hj1
  simp only [s0, s1, Finset.mem_filter] at hj0 hj1; omega

lemma popcount17_eq_card (m : ℕ) :
    popcount17 m = (Finset.univ.filter fun i : Fin 17 ↦ m.testBit i.1).card := by
  unfold popcount17
  change popcount16 (m &&& 0xffff) + ((m >>> 16) &&& 1) = _
  have h65535 : (0xffff : ℕ) = 2 ^ 16 - 1 := by norm_num
  have hlo : m &&& 0xffff < 2 ^ 16 := by
    rw [h65535, Nat.and_two_pow_sub_one_eq_mod]; exact Nat.mod_lt m (by norm_num)
  rw [popcount16_eq_card hlo]
  have hbij : (Finset.univ.filter fun i : Fin 16 ↦ (m &&& 0xffff).testBit i.1).card =
      (Finset.univ.filter fun j : Fin 17 ↦ j.1 < 16 ∧ m.testBit j.1 = true).card := by
    refine Finset.card_bij (fun i _ ↦ (⟨i.1, by omega⟩ : Fin 17)) ?_
      (fun _ _ _ _ h ↦ Fin.ext (by simpa using congrArg Fin.val h)) ?_
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Nat.testBit_and, h65535,
        Nat.testBit_two_pow_sub_one] at hi ⊢
      exact ⟨i.2, by simpa [i.2] using hi⟩
    · intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
      refine ⟨⟨j.1, hj.1⟩, ?_, by ext; rfl⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Nat.testBit_and, h65535,
        Nat.testBit_two_pow_sub_one, hj.1, hj.2, decide_true, Bool.and_true]
  rw [hbij]
  have h16 : ((m >>> 16) &&& 1) =
      (Finset.univ.filter fun j : Fin 17 ↦ j.1 = 16 ∧ m.testBit j.1 = true).card := by
    rw [Nat.and_one_is_mod]
    have ht : m.testBit 16 = ((m >>> 16) % 2 == 1) := by
      simp [Nat.testBit]
    cases hm16 : m.testBit 16
    · have h0 : (m >>> 16) % 2 = 0 := by
        rw [hm16] at ht; have : (m >>> 16) % 2 < 2 := Nat.mod_lt _ (by omega)
        rcases (by omega : (m >>> 16) % 2 = 0 ∨ (m >>> 16) % 2 = 1) with h | h
        · exact h
        · rw [h] at ht; cases ht
      rw [h0]; symm; rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro j _ h; rw [h.1, hm16] at h; cases h.2
    · have h1 : (m >>> 16) % 2 = 1 := by
        rw [hm16] at ht; exact of_decide_eq_true ht.symm
      rw [h1]; symm
      have heq : (Finset.univ.filter fun j : Fin 17 ↦ j.1 = 16 ∧ m.testBit j.1 = true) =
          {⟨16, by omega⟩} := by
        ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        exact ⟨fun h ↦ Fin.ext h.1, fun h ↦ h ▸ ⟨rfl, hm16⟩⟩
      rw [heq, Finset.card_singleton]
  rw [h16]
  set s0 := Finset.univ.filter fun j : Fin 17 ↦ j.1 < 16 ∧ m.testBit j.1 = true
  set s1 := Finset.univ.filter fun j : Fin 17 ↦ j.1 = 16 ∧ m.testBit j.1 = true
  have hu : (Finset.univ.filter fun i : Fin 17 ↦ m.testBit i.1 = true) = s0 ∪ s1 := by
    ext j; simp only [s0, s1, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    have hj := j.2
    by_cases h16' : j.1 < 16
    · simp [h16']
    · have : j.1 = 16 := by omega
      simp [this]
  rw [hu, Finset.card_union_of_disjoint]
  rw [Finset.disjoint_left]; intro j hj0 hj1
  simp only [s0, s1, Finset.mem_filter] at hj0 hj1; omega

private lemma sort2_spec (a b : ℕ) :
    (sort2 a b).1 = min a b ∧ (sort2 a b).2 = max a b ∧
    List.Perm [(sort2 a b).1, (sort2 a b).2] [a, b] := by
  unfold sort2
  by_cases h : a ≤ b
  · simp [Nat.ble_eq.mpr h, min_eq_left h, max_eq_right h]
  · have hf : Nat.ble a b = false := by
      cases hc : Nat.ble a b
      · rfl
      · exact absurd (Nat.ble_eq.mp hc) h
    simp only [hf, Bool.false_eq_true, ↓reduceIte]
    have hba : b ≤ a := by omega
    exact ⟨(min_eq_right hba).symm, (max_eq_left hba).symm, List.Perm.swap a b []⟩

private lemma sort2_threshold (t a b : ℕ) :
    decide (t ≤ (sort2 a b).1) = (decide (t ≤ a) && decide (t ≤ b)) ∧
    decide (t ≤ (sort2 a b).2) = (decide (t ≤ a) || decide (t ≤ b)) := by
  obtain ⟨h1, h2, _⟩ := sort2_spec a b
  rw [h1, h2]
  constructor
  · by_cases ha : t ≤ a <;> by_cases hb : t ≤ b <;> simp [ha, hb, le_min_iff]
  · by_cases ha : t ≤ a <;> by_cases hb : t ≤ b <;> simp [ha, hb, le_max_iff]

private lemma nat_le_of_threshold {x y : ℕ}
    (h : ∀ t : ℕ, decide (t ≤ x) = true → decide (t ≤ y) = true) : x ≤ y :=
  of_decide_eq_true (h x (decide_eq_true le_rfl))

private lemma sort_list_eq_of_perm_sorted {l₁ l₂ : List ℕ}
    (hp : l₁.Perm l₂) (hs : l₁.Pairwise (· ≤ ·)) :
    l₁ = (Multiset.ofList l₂).sort (· ≤ ·) := by
  have h2 : ((Multiset.ofList l₂).sort (· ≤ ·)).Perm l₂ :=
    Multiset.coe_eq_coe.mp (Multiset.sort_eq (Multiset.ofList l₂) (· ≤ ·))
  exact (hp.trans h2.symm).eq_of_pairwise (fun _ _ _ _ h1 h2 ↦ le_antisymm h1 h2) hs
    (Multiset.pairwise_sort _ _)

private def bsort2 (a b : Bool) : Bool × Bool := (a && b, a || b)

private def bsort3 (a b c : Bool) : List Bool :=
  let (a, b) := bsort2 a b
  let (b, c) := bsort2 b c
  let (a, b) := bsort2 a b
  [a, b, c]

private def bsort4 (a b c d : Bool) : List Bool :=
  let (a, b) := bsort2 a b
  let (c, d) := bsort2 c d
  let (a, c) := bsort2 a c
  let (b, d) := bsort2 b d
  let (b, c) := bsort2 b c
  [a, b, c, d]

private def bsort6 (a b c d e f : Bool) : List Bool :=
  let (a, b) := bsort2 a b
  let (c, d) := bsort2 c d
  let (e, f) := bsort2 e f
  let (a, c) := bsort2 a c
  let (c, e) := bsort2 c e
  let (a, c) := bsort2 a c
  let (b, d) := bsort2 b d
  let (d, f) := bsort2 d f
  let (b, d) := bsort2 b d
  let (b, c) := bsort2 b c
  let (d, e) := bsort2 d e
  let (c, d) := bsort2 c d
  [a, b, c, d, e, f]

private lemma bsort3_sorted : ∀ a b c : Bool,
    (bsort3 a b c).Pairwise (fun x y ↦ x = true → y = true) := by decide

private lemma bsort4_sorted : ∀ a b c d : Bool,
    (bsort4 a b c d).Pairwise (fun x y ↦ x = true → y = true) := by decide

private lemma bsort6_sorted : ∀ a b c d e f : Bool,
    (bsort6 a b c d e f).Pairwise (fun x y ↦ x = true → y = true) := by decide

private lemma pairwise_le_of_threshold {xs : List ℕ}
    (h : ∀ t : ℕ, (xs.map fun x ↦ decide (t ≤ x)).Pairwise
      (fun a b ↦ a = true → b = true)) :
    xs.Pairwise (· ≤ ·) := by
  induction xs with
  | nil => exact List.Pairwise.nil
  | cons x xs ih =>
    refine List.pairwise_cons.mpr ⟨fun y hy ↦ ?_,
      ih fun t ↦ (List.pairwise_cons.mp (h t)).2⟩
    exact nat_le_of_threshold fun t ht ↦
      (List.pairwise_cons.mp (h t)).1 (decide (t ≤ y)) (List.mem_map_of_mem hy) ht

lemma sort3_eq_sort (a b c : ℕ) :
    let (r0, r1, r2) := sort3 a b c
    [r0, r1, r2] = (Multiset.ofList [a, b, c]).sort (· ≤ ·) := by
  dsimp only [sort3]
  obtain ⟨_, _, p1⟩ := sort2_spec a b; set ab := sort2 a b
  obtain ⟨_, _, p2⟩ := sort2_spec ab.2 c; set bc := sort2 ab.2 c
  obtain ⟨_, _, p3⟩ := sort2_spec ab.1 bc.1; set ab2 := sort2 ab.1 bc.1
  apply sort_list_eq_of_perm_sorted
  · exact (p3.append_right [bc.2]).trans ((p2.cons ab.1).trans (p1.append_right [c]))
  · refine pairwise_le_of_threshold fun t ↦ ?_
    simpa only [List.map_cons, List.map_nil, bsort3, bsort2, ab2, bc, ab, sort2_threshold]
      using bsort3_sorted (decide (t ≤ a)) (decide (t ≤ b)) (decide (t ≤ c))

lemma sort4_eq_sort (a b c d : ℕ) :
    let (r0, r1, r2, r3) := sort4 a b c d
    [r0, r1, r2, r3] = (Multiset.ofList [a, b, c, d]).sort (· ≤ ·) := by
  dsimp only [sort4]
  obtain ⟨_, _, p1⟩ := sort2_spec a b; set s1 := sort2 a b
  obtain ⟨_, _, p2⟩ := sort2_spec c d; set s2 := sort2 c d
  obtain ⟨_, _, p3⟩ := sort2_spec s1.1 s2.1; set s3 := sort2 s1.1 s2.1
  obtain ⟨_, _, p4⟩ := sort2_spec s1.2 s2.2; set s4 := sort2 s1.2 s2.2
  obtain ⟨_, _, p5⟩ := sort2_spec s4.1 s3.2; set s5 := sort2 s4.1 s3.2
  apply sort_list_eq_of_perm_sorted
  · have q1 : [s1.1, s1.2, s2.1, s2.2].Perm [a, b, c, d] := p1.append p2
    have q2 : [s1.1, s2.1, s1.2, s2.2].Perm [s1.1, s1.2, s2.1, s2.2] :=
      (List.Perm.swap s1.2 s2.1 [s2.2]).cons s1.1
    have q3 : [s3.1, s3.2, s4.1, s4.2].Perm [s1.1, s2.1, s1.2, s2.2] := p3.append p4
    have q4 : [s3.1, s5.1, s5.2, s4.2].Perm [s3.1, s3.2, s4.1, s4.2] :=
      ((p5.append_right [s4.2]).trans (List.Perm.swap s3.2 s4.1 [s4.2])).cons s3.1
    exact q4.trans (q3.trans (q2.trans q1))
  · refine pairwise_le_of_threshold fun t ↦ ?_
    simpa only [List.map_cons, List.map_nil, bsort4, bsort2, s5, s4, s3, s2, s1, sort2_threshold]
      using bsort4_sorted (decide (t ≤ a)) (decide (t ≤ b))
        (decide (t ≤ c)) (decide (t ≤ d))

lemma sort6_eq_sort (a b c d e f : ℕ) :
    let (r0, r1, r2, r3, r4, r5) := sort6 a b c d e f
    [r0, r1, r2, r3, r4, r5] = (Multiset.ofList [a, b, c, d, e, f]).sort (· ≤ ·) := by
  dsimp only [sort6]
  obtain ⟨_, _, p1⟩ := sort2_spec a b; set w1 := sort2 a b
  obtain ⟨_, _, p2⟩ := sort2_spec c d; set w2 := sort2 c d
  obtain ⟨_, _, p3⟩ := sort2_spec e f; set w3 := sort2 e f
  obtain ⟨_, _, p4⟩ := sort2_spec w1.1 w2.1; set w4 := sort2 w1.1 w2.1
  obtain ⟨_, _, p5⟩ := sort2_spec w4.2 w3.1; set w5 := sort2 w4.2 w3.1
  obtain ⟨_, _, p6⟩ := sort2_spec w4.1 w5.1; set w6 := sort2 w4.1 w5.1
  obtain ⟨_, _, p7⟩ := sort2_spec w1.2 w2.2; set w7 := sort2 w1.2 w2.2
  obtain ⟨_, _, p8⟩ := sort2_spec w7.2 w3.2; set w8 := sort2 w7.2 w3.2
  obtain ⟨_, _, p9⟩ := sort2_spec w7.1 w8.1; set w9 := sort2 w7.1 w8.1
  obtain ⟨_, _, p10⟩ := sort2_spec w9.1 w6.2; set w10 := sort2 w9.1 w6.2
  obtain ⟨_, _, p11⟩ := sort2_spec w9.2 w5.2; set w11 := sort2 w9.2 w5.2
  obtain ⟨_, _, p12⟩ := sort2_spec w10.2 w11.1; set w12 := sort2 w10.2 w11.1
  apply sort_list_eq_of_perm_sorted
  · have q1 : [w1.1, w1.2, w2.1, w2.2, w3.1, w3.2].Perm [a, b, c, d, e, f] :=
      p1.append (p2.append p3)
    have hsplit : [w1.1, w2.1, w3.1, w1.2, w2.2, w3.2].Perm
        [w1.1, w1.2, w2.1, w2.2, w3.1, w3.2] := by
      have s1 : [w1.1, w2.1, w1.2, w2.2, w3.1, w3.2].Perm
          [w1.1, w1.2, w2.1, w2.2, w3.1, w3.2] :=
        (List.Perm.swap w1.2 w2.1 [w2.2, w3.1, w3.2]).cons w1.1
      have s2 : [w1.1, w2.1, w3.1, w1.2, w2.2, w3.2].Perm
          [w1.1, w2.1, w1.2, w2.2, w3.1, w3.2] :=
        ((List.Perm.swap w1.2 w3.1 [w2.2, w3.2]).trans
          ((List.Perm.swap w2.2 w3.1 [w3.2]).cons w1.2)).cons w2.1 |>.cons w1.1
      exact s2.trans s1
    have hodd : [w6.1, w6.2, w5.2].Perm [w1.1, w2.1, w3.1] :=
      (p6.append_right [w5.2]).trans ((p5.cons w4.1).trans (p4.append_right [w3.1]))
    have heven : [w9.1, w9.2, w8.2].Perm [w1.2, w2.2, w3.2] :=
      (p9.append_right [w8.2]).trans ((p8.cons w7.1).trans (p7.append_right [w3.2]))
    have hmerge : [w6.1, w9.1, w6.2, w9.2, w5.2, w8.2].Perm
        [w6.1, w6.2, w5.2, w9.1, w9.2, w8.2] := by
      have s1 : [w6.1, w9.1, w6.2, w5.2, w9.2, w8.2].Perm
          [w6.1, w6.2, w5.2, w9.1, w9.2, w8.2] :=
        ((List.Perm.swap w6.2 w9.1 [w5.2, w9.2, w8.2]).trans
          ((List.Perm.swap w5.2 w9.1 [w9.2, w8.2]).cons w6.2)).cons w6.1
      have s2 : [w6.1, w9.1, w6.2, w9.2, w5.2, w8.2].Perm
          [w6.1, w9.1, w6.2, w5.2, w9.2, w8.2] :=
        (((List.Perm.swap w5.2 w9.2 [w8.2]).cons w6.2).cons w9.1).cons w6.1
      exact s2.trans s1
    have hfin1 : [w6.1, w10.1, w10.2, w11.1, w11.2, w8.2].Perm
        [w6.1, w9.1, w6.2, w9.2, w5.2, w8.2] :=
      (p10.append (p11.append (List.Perm.refl [w8.2]))).cons w6.1
    have hfin2 : [w6.1, w10.1, w12.1, w12.2, w11.2, w8.2].Perm
        [w6.1, w10.1, w10.2, w11.1, w11.2, w8.2] :=
      ((p12.append_right [w11.2, w8.2]).cons w10.1).cons w6.1
    exact hfin2.trans (hfin1.trans (hmerge.trans ((hodd.append heven).trans (hsplit.trans q1))))
  · refine pairwise_le_of_threshold fun t ↦ ?_
    simpa only [List.map_cons, List.map_nil, bsort6, bsort2, w12, w11, w10, w9, w8, w7, w6, w5,
      w4, w3, w2, w1, sort2_threshold]
      using bsort6_sorted (decide (t ≤ a)) (decide (t ≤ b)) (decide (t ≤ c))
        (decide (t ≤ d)) (decide (t ≤ e)) (decide (t ≤ f))

end BitPrimitives

/-! ### 2. Balanced Catalog Tree and Isomorphism Verification -/

section CatalogIso
/-- Balanced binary lookup tree storing pairs `(primalPacked, dualPacked)`. -/
inductive CatTree where
  | leaf : ℕ → ℕ → CatTree
  | node : CatTree → CatTree → CatTree

/-- Look up index `idx` in `CatTree` by consuming low bits of `idx`. -/
@[expose] def getCat (t : CatTree) (idx : ℕ) : ℕ × ℕ :=
  match t with
  | .leaf p d => (p, d)
  | .node l r =>
    if Nat.beq (Nat.land idx 1) 0 then getCat l (Nat.shiftRight idx 1)
    else getCat r (Nat.shiftRight idx 1)

/-- Every non-zero primal and dual catalog entry in `t` has no real geometric realization. -/
def CatSafe (n : ℕ) (t : CatTree) : Prop :=
  ∀ idx,
    ((getCat t idx).1 ≠ 0 → ¬ HasRealGeom n (unpackInc n (getCat t idx).1)) ∧
    ((getCat t idx).2 ≠ 0 → ¬ HasRealGeom n (unpackInc n (getCat t idx).2))

theorem CatSafe.leaf_zero (n : ℕ) : CatSafe n (.leaf 0 0) := by
  intro _; exact ⟨fun h ↦ absurd rfl h, fun h ↦ absurd rfl h⟩

theorem CatSafe.node {n : ℕ} {l r : CatTree} (hl : CatSafe n l) (hr : CatSafe n r) :
    CatSafe n (.node l r) := by
  intro idx
  unfold getCat
  split_ifs
  · exact hl _
  · exact hr _

/-- Check whether `d` is the exact bit-matrix transpose of `p` for an `n × n` configuration. -/
@[expose] def isDualPackedRow (n p d i : ℕ) : ℕ → Bool
  | 0 => true
  | j + 1 =>
    let mp := getLineMask n p j
    let md := getLineMask n d i
    let bp := Nat.beq (Nat.land mp (Nat.shiftLeft 1 i)) 0
    let bd := Nat.beq (Nat.land md (Nat.shiftLeft 1 j)) 0
    if bp == bd then isDualPackedRow n p d i j else false

/-- Row loop checking packed matrix transposition for `isDualPacked`. -/
@[expose] def isDualPackedLoop (n p d : ℕ) : ℕ → Bool
  | 0 => true
  | i + 1 => if isDualPackedRow n p d i n then isDualPackedLoop n p d i else false

/-- Check whether `d` is the packed transpose (dual) of `p` on `n` points/lines. -/
@[expose] def isDualPacked (n p d : ℕ) : Bool :=
  isDualPackedLoop n p d n

private lemma beq_land_shiftLeft_one (m k : ℕ) :
    Nat.beq (Nat.land m (Nat.shiftLeft 1 k)) 0 = !m.testBit k := by
  change ((m &&& (1 <<< k)) == 0) = !m.testBit k
  have h : (m &&& (1 <<< k) = 0) ↔ m.testBit k = false := by
    rw [land_eq_zero_iff]
    constructor
    · intro h0; exact h0 k (by simp [Nat.testBit_shiftLeft])
    · intro h0 i hi
      rw [Nat.testBit_shiftLeft] at hi
      have hge : k ≤ i := of_decide_eq_true (Bool.and_eq_true_iff.mp hi).1
      have h1 : (1 : ℕ).testBit (i - k) = true := (Bool.and_eq_true_iff.mp hi).2
      rw [Nat.testBit_one_eq_true_iff_self_eq_zero] at h1
      have : i = k := by omega
      subst this; exact h0
  cases hm : m.testBit k
  · simp [h.mpr hm]
  · simp only [Bool.not_true, beq_eq_false_iff_ne]
    intro h0; rw [h.mp h0] at hm; cases hm

lemma isDualPacked_sound {n p d : ℕ} (h : isDualPacked n p d = true) :
    unpackInc n d = fun l pt ↦ unpackInc n p pt l := by
  have hloop : ∀ k, isDualPackedLoop n p d k = true →
      ∀ i < k, isDualPackedRow n p d i n = true := by
    intro k hk
    induction k with
    | zero => intro i hi; omega
    | succ k ih =>
      unfold isDualPackedLoop at hk
      split at hk
      · rename_i hrow
        intro i hi
        rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hi) with rfl | hlt
        · exact hrow
        · exact ih hk i hlt
      · cases hk
  have hrow : ∀ i k, isDualPackedRow n p d i k = true →
      ∀ j < k, (getLineMask n p j).testBit i = (getLineMask n d i).testBit j := by
    intro i k hk
    induction k with
    | zero => intro j hj; omega
    | succ k ih =>
      unfold isDualPackedRow at hk
      simp only [beq_land_shiftLeft_one] at hk
      split at hk
      · rename_i heq
        intro j hj
        rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hj) with rfl | hlt
        · have hnot := of_decide_eq_true heq
          cases h1 : (getLineMask n p j).testBit i <;>
            cases h2 : (getLineMask n d i).testBit j <;> simp_all
        · exact ih hk j hlt
      · cases hk
  funext pt l
  have hr := hloop n h l.1 l.2
  have heq := hrow l.1 n hr pt.1 pt.2
  change d.testBit (n * l.1 + pt.1) = p.testBit (n * pt.1 + l.1)
  rw [← testBit_getLineMask pt.2, ← testBit_getLineMask l.2]
  exact heq.symm

theorem CatSafe.leaf_of_dual {n p d : ℕ}
    (hp : ¬ HasRealGeom n (unpackInc n p))
    (hd : isDualPacked n p d = true) : CatSafe n (.leaf p d) := by
  intro _
  dsimp only [getCat]
  refine ⟨fun _ ↦ hp, fun _ hreal ↦ hp ?_⟩
  rw [isDualPacked_sound hd] at hreal
  exact hreal.dual

/-- Extract the `p`-th 5-bit image from a packed permutation `perm`. -/
@[expose] def permAt (perm p : ℕ) : ℕ :=
  Nat.land (Nat.shiftRight perm (Nat.mul p 5)) 0x1f

/-- Accumulate bitmask of images of the first `k` entries of packed permutation `p`. -/
@[expose] def checkPermBijAcc : ℕ → ℕ → ℕ → ℕ
  | 0, _, seen => seen
  | k + 1, p, seen =>
    let v := Nat.land p 0x1f
    checkPermBijAcc k (Nat.shiftRight p 5) (Nat.lor seen (Nat.shiftLeft 1 v))

/-- Check that a 5-bit-packed map `perm` is a bijection on `{0, ..., n - 1}`. -/
@[expose] def checkPermBij (n perm : ℕ) : Bool :=
  Nat.beq (checkPermBijAcc n perm 0) (Nat.sub (Nat.shiftLeft 1 n) 1)

private lemma testBit_checkPermBijAcc (k p seen j : ℕ) :
    (checkPermBijAcc k p seen).testBit j = true ↔
      seen.testBit j = true ∨ ∃ i < k, ((p >>> (i * 5)) &&& 0x1f) = j := by
  induction k generalizing p seen with
  | zero => simp [checkPermBijAcc]
  | succ k ih =>
    unfold checkPermBijAcc
    rw [ih]
    change ((seen ||| (1 <<< (p &&& 0x1f))).testBit j = true ∨
        ∃ i < k, (((p >>> 5) >>> (i * 5)) &&& 0x1f) = j) ↔ _
    rw [Nat.testBit_or, Bool.or_eq_true, Nat.testBit_shiftLeft]
    have h1bit : (decide (p &&& 0x1f ≤ j) && (1 : ℕ).testBit (j - (p &&& 0x1f))) = true ↔
        (p &&& 0x1f) = j := by
      rw [Bool.and_eq_true, decide_eq_true_eq, Nat.testBit_one_eq_true_iff_self_eq_zero]
      omega
    rw [h1bit]
    constructor
    · rintro ((hs | h0) | ⟨i, hi, heq⟩)
      · exact Or.inl hs
      · exact Or.inr ⟨0, by omega, by simpa using h0⟩
      · refine Or.inr ⟨i + 1, by omega, ?_⟩
        rw [← Nat.shiftRight_add] at heq
        simpa [Nat.succ_mul, Nat.add_comm] using heq
    · rintro (hs | ⟨i, hi, heq⟩)
      · exact Or.inl (Or.inl hs)
      · cases i with
        | zero => exact Or.inl (Or.inr (by simpa using heq))
        | succ i =>
          refine Or.inr ⟨i, by omega, ?_⟩
          rw [← Nat.shiftRight_add]
          simpa [Nat.succ_mul, Nat.add_comm] using heq

lemma checkPermBij_sound {n perm : ℕ} (h : checkPermBij n perm = true) :
    (∀ p : Fin n, permAt perm p.1 < n) ∧
    ∃ σ : Equiv.Perm (Fin n), ∀ p : Fin n, (σ p).1 = permAt perm p.1 := by
  unfold checkPermBij at h
  have heq : checkPermBijAcc n perm 0 = 2 ^ n - 1 := by
    have h1 := Nat.eq_of_beq_eq_true h
    simpa [Nat.shiftLeft_eq] using h1
  have hbit : ∀ j : ℕ, (∃ i < n, permAt perm i = j) ↔ j < n := by
    intro j
    have ht := testBit_checkPermBijAcc n perm 0 j
    rw [heq, Nat.testBit_two_pow_sub_one, decide_eq_true_eq] at ht
    simp only [Nat.zero_testBit, Bool.false_eq_true, false_or] at ht
    exact ht.symm
  have hlt : ∀ p : Fin n, permAt perm p.1 < n := fun p ↦
    (hbit (permAt perm p.1)).mp ⟨p.1, p.2, rfl⟩
  let f : Fin n → Fin n := fun p ↦ ⟨permAt perm p.1, hlt p⟩
  have hsurj : Function.Surjective f := by
    intro y
    obtain ⟨i, hi, heqi⟩ := (hbit y.1).mpr y.2
    exact ⟨⟨i, hi⟩, Fin.ext heqi⟩
  have hbij : Function.Bijective f :=
    ⟨Finite.injective_iff_surjective.mpr hsurj, hsurj⟩
  exact ⟨hlt, Equiv.ofBijective f hbij, fun _ ↦ rfl⟩

/-- Map a 4-point bitmask `m` under a packed permutation `perm` (`n = 16` or `n = 17`). -/
@[expose] def mapMask16 (m perm : ℕ) : ℕ :=
  let p0 := ctz16 m; let m1 := Nat.xor m (Nat.shiftLeft 1 p0)
  let p1 := ctz16 m1; let m2 := Nat.xor m1 (Nat.shiftLeft 1 p1)
  let p2 := ctz16 m2; let p3 := ctz16 (Nat.xor m2 (Nat.shiftLeft 1 p2))
  Nat.lor (Nat.shiftLeft 1 (permAt perm p0))
    (Nat.lor (Nat.shiftLeft 1 (permAt perm p1))
      (Nat.lor (Nat.shiftLeft 1 (permAt perm p2))
        (Nat.shiftLeft 1 (permAt perm p3))))

/-- Map a 4-point bitmask `m` under a packed permutation `perm` (`n = 17`). -/
@[expose] def mapMask17 (m perm : ℕ) : ℕ :=
  let p0 := ctz17 m; let m1 := Nat.xor m (Nat.shiftLeft 1 p0)
  let p1 := ctz17 m1; let m2 := Nat.xor m1 (Nat.shiftLeft 1 p1)
  let p2 := ctz17 m2; let p3 := ctz17 (Nat.xor m2 (Nat.shiftLeft 1 p2))
  Nat.lor (Nat.shiftLeft 1 (permAt perm p0))
    (Nat.lor (Nat.shiftLeft 1 (permAt perm p1))
      (Nat.lor (Nat.shiftLeft 1 (permAt perm p2))
        (Nat.shiftLeft 1 (permAt perm p3))))

private lemma lt_two_pow_of_testBit_false {x n : ℕ} (h : ∀ i ≥ n, x.testBit i = false) :
    x < 2 ^ n := by
  have heq : x &&& (2 ^ n - 1) = x := by
    apply Nat.eq_of_testBit_eq; intro i
    rw [Nat.testBit_and, Nat.testBit_two_pow_sub_one]
    by_cases hi : i < n
    · simp [hi]
    · simp [hi, h i (by omega)]
  rw [← heq, Nat.and_two_pow_sub_one_eq_mod]
  exact Nat.mod_lt x (Nat.two_pow_pos n)

private lemma xor_clear_bit_spec {m p n : ℕ} (hlt : m < 2 ^ n) (hp : p < n)
    (ht : m.testBit p = true) :
    (m ^^^ (1 <<< p)) < 2 ^ n ∧
    ∀ i, (m ^^^ (1 <<< p)).testBit i = (if i = p then false else m.testBit i) := by
  have htb : ∀ i, (m ^^^ (1 <<< p)).testBit i = (if i = p then false else m.testBit i) := by
    intro i
    rw [Nat.testBit_xor, Nat.testBit_shiftLeft]
    by_cases hip : i = p
    · subst hip; simp [ht]
    · have hf : (decide (p ≤ i) && (1 : ℕ).testBit (i - p)) = false := by
        by_cases hle : p ≤ i
        · have hne : i - p ≠ 0 := by omega
          simp [hle, Nat.testBit_one_eq_true_iff_self_eq_zero.not.mpr hne]
        · simp [hle]
      simp [hip, hf]
  refine ⟨?_, htb⟩
  apply lt_two_pow_of_testBit_false
  intro i hi
  rw [htb i]
  have hne : i ≠ p := by omega
  simp only [hne, ↓reduceIte]
  exact Nat.testBit_lt_two_pow (lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by omega) hi))

lemma extract4_bits {n : ℕ} (ctz : ℕ → ℕ)
    (hctz : ∀ {x : ℕ}, x < 2 ^ n → x ≠ 0 →
      ctz x < n ∧ x.testBit (ctz x) = true ∧ ∀ i < ctz x, x.testBit i = false)
    {m : ℕ} (hlt : m < 2 ^ n)
    (hcard : (Finset.univ.filter fun p : Fin n ↦ m.testBit p.1).card = 4) :
    let p0 := ctz m; let m1 := m ^^^ (1 <<< p0)
    let p1 := ctz m1; let m2 := m1 ^^^ (1 <<< p1)
    let p2 := ctz m2; let m3 := m2 ^^^ (1 <<< p2)
    let p3 := ctz m3
    p0 < n ∧ p1 < n ∧ p2 < n ∧ p3 < n ∧
    p0 < p1 ∧ p1 < p2 ∧ p2 < p3 ∧
    ∀ p : Fin n, m.testBit p.1 = true ↔ (p.1 = p0 ∨ p.1 = p1 ∨ p.1 = p2 ∨ p.1 = p3) := by
  have step_card : ∀ (x k : ℕ), x < 2 ^ n →
      (Finset.univ.filter fun p : Fin n ↦ x.testBit p.1).card = k + 1 →
      x ≠ 0 ∧ (Finset.univ.filter fun p : Fin n ↦
        (x ^^^ (1 <<< ctz x)).testBit p.1).card = k := by
    intro x k hx hcx
    have hne : x ≠ 0 := by
      intro h0; subst h0
      simp only [Nat.zero_testBit, Bool.false_eq_true, Finset.filter_false,
        Finset.card_empty] at hcx
      omega
    obtain ⟨hp, htp, _⟩ := hctz hx hne
    obtain ⟨_, htb⟩ := xor_clear_bit_spec hx hp htp
    have hset : (Finset.univ.filter fun p : Fin n ↦ (x ^^^ (1 <<< ctz x)).testBit p.1) =
        (Finset.univ.filter fun p : Fin n ↦ x.testBit p.1).erase ⟨ctz x, hp⟩ := by
      ext p; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, htb p.1]
      by_cases heq : p.1 = ctz x
      · simp [heq, Fin.ext_iff]
      · simp [heq, Fin.ext_iff]
    refine ⟨hne, ?_⟩
    rw [hset, Finset.card_erase_of_mem (by simp [htp])]; omega
  obtain ⟨hne0, hc1⟩ := step_card m 3 hlt hcard
  obtain ⟨hp0, ht0, hz0⟩ := hctz hlt hne0
  set p0 := ctz m; set m1 := m ^^^ (1 <<< p0)
  obtain ⟨hlt1, htb1⟩ := xor_clear_bit_spec hlt hp0 ht0
  obtain ⟨hne1, hc2⟩ := step_card m1 2 hlt1 hc1
  obtain ⟨hp1, ht1, hz1⟩ := hctz hlt1 hne1
  set p1 := ctz m1; set m2 := m1 ^^^ (1 <<< p1)
  obtain ⟨hlt2, htb2⟩ := xor_clear_bit_spec hlt1 hp1 ht1
  obtain ⟨hne2, hc3⟩ := step_card m2 1 hlt2 hc2
  obtain ⟨hp2, ht2, hz2⟩ := hctz hlt2 hne2
  set p2 := ctz m2; set m3 := m2 ^^^ (1 <<< p2)
  obtain ⟨hlt3, htb3⟩ := xor_clear_bit_spec hlt2 hp2 ht2
  obtain ⟨hne3, hc4⟩ := step_card m3 0 hlt3 hc3
  obtain ⟨hp3, ht3, hz3⟩ := hctz hlt3 hne3
  set p3 := ctz m3; set m4 := m3 ^^^ (1 <<< p3)
  obtain ⟨_, htb4⟩ := xor_clear_bit_spec hlt3 hp3 ht3
  have hlt01 : p0 < p1 := by
    by_contra hge
    rcases eq_or_lt_of_le (not_lt.mp hge) with heq | hlt'
    · have := ht1; rw [heq, htb1 p0] at this; simp at this
    · have := ht1; rw [htb1 p1] at this
      have hne : p1 ≠ p0 := by omega
      simp only [hne, ↓reduceIte] at this
      rw [hz0 p1 hlt'] at this; cases this
  have hlt12 : p1 < p2 := by
    by_contra hge
    rcases eq_or_lt_of_le (not_lt.mp hge) with heq | hlt'
    · have := ht2; rw [heq, htb2 p1] at this; simp at this
    · have := ht2; rw [htb2 p2] at this
      have hne : p2 ≠ p1 := by omega
      simp only [hne, ↓reduceIte] at this
      rw [hz1 p2 hlt'] at this; cases this
  have hlt23 : p2 < p3 := by
    by_contra hge
    rcases eq_or_lt_of_le (not_lt.mp hge) with heq | hlt'
    · have := ht3; rw [heq, htb3 p2] at this; simp at this
    · have := ht3; rw [htb3 p3] at this
      have hne : p3 ≠ p2 := by omega
      simp only [hne, ↓reduceIte] at this
      rw [hz2 p3 hlt'] at this; cases this
  have hm4_zero : ∀ p : Fin n, m4.testBit p.1 = false := by
    intro p
    have hemp := Finset.card_eq_zero.mp hc4
    have hnot : p ∉ Finset.univ.filter (fun q : Fin n ↦ m4.testBit q.1 = true) := by
      rw [hemp]; simp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hnot
    cases h : m4.testBit p.1 <;> simp_all
  refine ⟨hp0, hp1, hp2, hp3, hlt01, hlt12, hlt23, fun p ↦ ?_⟩
  constructor
  · intro htp
    by_contra hnone
    push Not at hnone
    have h4 := hm4_zero p
    rw [htb4 p.1, ite_eq_right_iff.mpr (fun h ↦ absurd h hnone.2.2.2),
      htb3 p.1, ite_eq_right_iff.mpr (fun h ↦ absurd h hnone.2.2.1),
      htb2 p.1, ite_eq_right_iff.mpr (fun h ↦ absurd h hnone.2.1),
      htb1 p.1, ite_eq_right_iff.mpr (fun h ↦ absurd h hnone.1)] at h4
    rw [htp] at h4; cases h4
  · rintro (h | h | h | h)
    · rw [h]; exact ht0
    · rw [h]; rw [htb1 p1, ite_eq_right_iff.mpr (fun he ↦ by omega)] at ht1; exact ht1
    · rw [h]
      rw [htb2 p2, ite_eq_right_iff.mpr (fun he ↦ by omega),
        htb1 p2, ite_eq_right_iff.mpr (fun he ↦ by omega)] at ht2
      exact ht2
    · rw [h]
      rw [htb3 p3, ite_eq_right_iff.mpr (fun he ↦ by omega),
        htb2 p3, ite_eq_right_iff.mpr (fun he ↦ by omega),
        htb1 p3, ite_eq_right_iff.mpr (fun he ↦ by omega)] at ht3
      exact ht3

private lemma testBit_lor4_shiftLeft (a b c d j : ℕ) :
    ((1 <<< a) ||| ((1 <<< b) ||| ((1 <<< c) ||| (1 <<< d)))).testBit j = true ↔
      j = a ∨ j = b ∨ j = c ∨ j = d := by
  have h1 : ∀ x : ℕ, (1 <<< x).testBit j = true ↔ j = x := by
    intro x; rw [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq,
      Nat.testBit_one_eq_true_iff_self_eq_zero]; omega
  simp only [Nat.testBit_or, Bool.or_eq_true, h1]

/-- Check if mask `m` appears among the `n` packed lines of `tgt`. -/
@[expose] def memLinesLoop (n m tgt : ℕ) : ℕ → Bool
  | 0 => false
  | k + 1 => if Nat.beq (getLineMask n tgt k) m then true else memLinesLoop n m tgt k

/-- Check whether mask `m` appears among the `n` packed lines of `tgt`. -/
@[expose] def memLines (n m tgt : ℕ) : Bool :=
  memLinesLoop n m tgt n

lemma memLines_sound {n m tgt : ℕ} (h : memLines n m tgt = true) :
    ∃ l : Fin n, getLineMask n tgt l.1 = m := by
  have hloop : ∀ k ≤ n, memLinesLoop n m tgt k = true →
      ∃ l : Fin n, getLineMask n tgt l.1 = m := by
    intro k hk hlk
    induction k with
    | zero => cases hlk
    | succ k ih =>
      unfold memLinesLoop at hlk
      split at hlk
      · rename_i heq
        exact ⟨⟨k, by omega⟩, Nat.eq_of_beq_eq_true heq⟩
      · exact ih (by omega) hlk
  exact hloop n le_rfl h

/-- Verify that each of the first `k` lines of `adjLn` maps into `tgt` under `perm`. -/
@[expose] def checkIsoLoop (n : ℕ) (mapFn : ℕ → ℕ → ℕ)
    (adjLn tgt perm : ℕ) : ℕ → Bool
  | 0 => true
  | k + 1 =>
    if memLines n (mapFn (getLineMask n adjLn k) perm) tgt then
      checkIsoLoop n mapFn adjLn tgt perm k
    else false

/-- Check isomorphism of a `(16_4)` configuration to primal/dual catalog entry `cid`. -/
@[expose] def checkIso16 (cat : CatTree) (adjLn cid isd perm : ℕ) : Bool :=
  if checkPermBij 16 perm then
    let (pm, dm) := getCat cat cid
    let tgt := if Nat.beq isd 0 then pm else dm
    if Nat.beq tgt 0 then false
    else checkIsoLoop 16 mapMask16 adjLn tgt perm 16
  else false

/-- Check isomorphism of a `(17_4)` configuration to primal/dual catalog entry `cid`. -/
@[expose] def checkIso17 (cat : CatTree) (adjLn cid isd perm : ℕ) : Bool :=
  if checkPermBij 17 perm then
    let (pm, dm) := getCat cat cid
    let tgt := if Nat.beq isd 0 then pm else dm
    if Nat.beq tgt 0 then false
    else checkIsoLoop 17 mapMask17 adjLn tgt perm 17
  else false

/-- Every extracted `n`-bit line mask is strictly less than `2 ^ n`. -/
@[simp] lemma getLineMask_lt (n packed l : ℕ) : getLineMask n packed l < 2 ^ n := by
  rw [getLineMask_def]
  change (packed >>> (n * l)) &&& ((1 <<< n) - 1) < 2 ^ n
  rw [Nat.shiftLeft_eq, one_mul, Nat.and_two_pow_sub_one_eq_mod]
  exact Nat.mod_lt _ (Nat.two_pow_pos n)

private lemma not_hasRealGeom_of_checkIso_core {n : ℕ}
    (mapFn : ℕ → ℕ → ℕ)
    (hmap : ∀ m perm, m < 2 ^ n →
      (Finset.univ.filter fun p : Fin n ↦ m.testBit p.1).card = 4 →
      ∀ j, (mapFn m perm).testBit j = true ↔
        ∃ p : Fin n, m.testBit p.1 = true ∧ permAt perm p.1 = j)
    {cat : CatTree} {adjLn cid isd perm : ℕ}
    (hc : IsCombConfig n (unpackInc n adjLn))
    (hcat : CatSafe n cat)
    (hbij : checkPermBij n perm = true)
    (htgt_ne : (if Nat.beq isd 0 then (getCat cat cid).1 else (getCat cat cid).2) ≠ 0)
    (hloop : checkIsoLoop n mapFn adjLn
      (if Nat.beq isd 0 then (getCat cat cid).1 else (getCat cat cid).2) perm n = true) :
    ¬ HasRealGeom n (unpackInc n adjLn) := by
  set tgt := if Nat.beq isd 0 then (getCat cat cid).1 else (getCat cat cid).2
  have htgt_noreal : ¬ HasRealGeom n (unpackInc n tgt) := by
    have hcs := hcat cid
    by_cases h0 : Nat.beq isd 0 = true
    · have ht1 : tgt = (getCat cat cid).1 := by simp [tgt, h0]
      rw [ht1]; exact hcs.1 (by rwa [← ht1])
    · have ht2 : tgt = (getCat cat cid).2 := by simp [tgt, h0]
      rw [ht2]; exact hcs.2 (by rwa [← ht2])
  obtain ⟨_, σ, hσ⟩ := checkPermBij_sound hbij
  have hall : ∀ l : Fin n, memLines n (mapFn (getLineMask n adjLn l.1) perm) tgt = true := by
    have hgo : ∀ k ≤ n, checkIsoLoop n mapFn adjLn tgt perm k = true →
        ∀ l : Fin n, l.1 < k →
        memLines n (mapFn (getLineMask n adjLn l.1) perm) tgt = true := by
      intro k hk hl
      induction k with
      | zero => intro l hl0; omega
      | succ k ih =>
        unfold checkIsoLoop at hl
        split at hl
        · rename_i hm
          intro l hlk
          rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hlk) with h1 | h2
          · simpa [h1] using hm
          · exact ih (by omega) hl l h2
        · cases hl
    intro l; exact hgo n le_rfl hloop l l.2
  have hline_map : ∀ l : Fin n, ∃ l' : Fin n, ∀ p : Fin n,
      unpackInc n adjLn p l = unpackInc n tgt (σ p) l' := by
    intro l
    obtain ⟨l', hl'⟩ := memLines_sound (hall l)
    refine ⟨l', fun p ↦ ?_⟩
    have hltm : getLineMask n adjLn l.1 < 2 ^ n := getLineMask_lt n adjLn l.1
    have hcard : (Finset.univ.filter fun q : Fin n ↦
        (getLineMask n adjLn l.1).testBit q.1).card = 4 := by
      have hset : (Finset.univ.filter fun q : Fin n ↦
          (getLineMask n adjLn l.1).testBit q.1 = true) =
          (Finset.univ.filter fun q : Fin n ↦ unpackInc n adjLn q l = true) := by
        congr 1; funext q; exact congrArg (· = true) (testBit_getLineMask q.2)
      rw [hset]; exact hc.card_pts l
    have hiff : unpackInc n tgt (σ p) l' = true ↔ unpackInc n adjLn p l = true := by
      change tgt.testBit (n * l'.1 + (σ p).1) = true ↔ adjLn.testBit (n * l.1 + p.1) = true
      rw [← testBit_getLineMask (σ p).2, hl', hmap _ _ hltm hcard]
      constructor
      · rintro ⟨q, hq, hqp⟩
        have heq : σ q = σ p := Fin.ext (by rw [hσ q]; exact hqp)
        have : q = p := σ.injective heq
        subst this; rwa [← testBit_getLineMask q.2]
      · intro hp
        exact ⟨p, by rwa [testBit_getLineMask p.2], (hσ p).symm⟩
    cases h1 : unpackInc n adjLn p l <;> cases h2 : unpackInc n tgt (σ p) l' <;> simp_all
  intro hr
  exact htgt_noreal (HasRealGeom.of_iso_lines hc hr σ hline_map)

private lemma mapMask_testBit_iff {n : ℕ} (ctz : ℕ → ℕ)
    (hctz : ∀ {x : ℕ}, x < 2 ^ n → x ≠ 0 →
      ctz x < n ∧ x.testBit (ctz x) = true ∧ ∀ i < ctz x, x.testBit i = false)
    {m perm j : ℕ} (hlt : m < 2 ^ n)
    (hcard : (Finset.univ.filter fun p : Fin n ↦ m.testBit p.1).card = 4) :
    let p0 := ctz m; let m1 := m ^^^ (1 <<< p0)
    let p1 := ctz m1; let m2 := m1 ^^^ (1 <<< p1)
    let p2 := ctz m2; let p3 := ctz (m2 ^^^ (1 <<< p2))
    ((1 <<< permAt perm p0) ||| ((1 <<< permAt perm p1) |||
      ((1 <<< permAt perm p2) ||| (1 <<< permAt perm p3)))).testBit j = true ↔
      ∃ p : Fin n, m.testBit p.1 = true ∧ permAt perm p.1 = j := by
  obtain ⟨hp0, hp1, hp2, hp3, _, _, _, hbits⟩ := extract4_bits ctz hctz hlt hcard
  dsimp only
  rw [testBit_lor4_shiftLeft]
  constructor
  · rintro (rfl | rfl | rfl | rfl)
    · exact ⟨⟨_, hp0⟩, (hbits ⟨_, hp0⟩).mpr (Or.inl rfl), rfl⟩
    · exact ⟨⟨_, hp1⟩, (hbits ⟨_, hp1⟩).mpr (Or.inr (Or.inl rfl)), rfl⟩
    · exact ⟨⟨_, hp2⟩, (hbits ⟨_, hp2⟩).mpr (Or.inr (Or.inr (Or.inl rfl))), rfl⟩
    · exact ⟨⟨_, hp3⟩, (hbits ⟨_, hp3⟩).mpr (Or.inr (Or.inr (Or.inr rfl))), rfl⟩
  · rintro ⟨p, hp, rfl⟩
    rcases (hbits p).mp hp with h | h | h | h <;> simp [h]

theorem not_hasRealGeom_of_checkIso16 {cat : CatTree} {adjLn cid isd perm : ℕ}
    (hc : IsCombConfig 16 (unpackInc 16 adjLn))
    (hcat : CatSafe 16 cat)
    (hchk : checkIso16 cat adjLn cid isd perm = true) :
    ¬ HasRealGeom 16 (unpackInc 16 adjLn) := by
  unfold checkIso16 at hchk
  cases hbij : checkPermBij 16 perm
  · simp [hbij] at hchk
  · simp only [hbij, ↓reduceIte] at hchk
    set tgt := if Nat.beq isd 0 then (getCat cat cid).1 else (getCat cat cid).2
    have ht0 : tgt ≠ 0 := by
      intro h0; have hb : Nat.beq tgt 0 = true := by change (tgt == 0) = true; simp [h0]
      change (if Nat.beq tgt 0 = true then false else _) = true at hchk
      rw [hb] at hchk; cases hchk
    have hloop : checkIsoLoop 16 mapMask16 adjLn tgt perm 16 = true := by
      have hb : Nat.beq tgt 0 = false := by change (tgt == 0) = false; simp [ht0]
      change (if Nat.beq tgt 0 = true then false else _) = true at hchk
      rwa [hb] at hchk
    exact not_hasRealGeom_of_checkIso_core mapMask16
      (fun m perm hlt hcard j ↦ mapMask_testBit_iff ctz16 ctz16_spec hlt hcard)
      hc hcat hbij ht0 hloop

theorem not_hasRealGeom_of_checkIso17 {cat : CatTree} {adjLn cid isd perm : ℕ}
    (hc : IsCombConfig 17 (unpackInc 17 adjLn))
    (hcat : CatSafe 17 cat)
    (hchk : checkIso17 cat adjLn cid isd perm = true) :
    ¬ HasRealGeom 17 (unpackInc 17 adjLn) := by
  unfold checkIso17 at hchk
  cases hbij : checkPermBij 17 perm
  · simp [hbij] at hchk
  · simp only [hbij, ↓reduceIte] at hchk
    set tgt := if Nat.beq isd 0 then (getCat cat cid).1 else (getCat cat cid).2
    have ht0 : tgt ≠ 0 := by
      intro h0; have hb : Nat.beq tgt 0 = true := by change (tgt == 0) = true; simp [h0]
      change (if Nat.beq tgt 0 = true then false else _) = true at hchk
      rw [hb] at hchk; cases hchk
    have hloop : checkIsoLoop 17 mapMask17 adjLn tgt perm 17 = true := by
      have hb : Nat.beq tgt 0 = false := by change (tgt == 0) = false; simp [ht0]
      change (if Nat.beq tgt 0 = true then false else _) = true at hchk
      rwa [hb] at hchk
    exact not_hasRealGeom_of_checkIso_core mapMask17
      (fun m perm hlt hcard j ↦ mapMask_testBit_iff ctz17 ctz17_spec hlt hcard)
      hc hcat hbij ht0 hloop

end CatalogIso

/-! ### 3. Isomorphism-Invariant Line Key and Fast Leaf Verification -/

section LineKey

/-- Upper `E`-structure portion of the isomorphism-invariant line key. -/
@[expose] def eKeySpec {n : ℕ} (inc : Fin n → Fin n → Bool) (l : Fin n) : ℕ :=
  let D : Finset (Fin n) := Finset.univ.filter fun l₂ ↦
    l₂ ≠ l ∧ ∀ p : Fin n, ¬(inc p l = true ∧ inc p l₂ = true)
  let rest : Finset (Fin n) := Finset.univ.filter fun p ↦ inc p l = false
  let deg (p : Fin n) : ℕ := (D.filter fun l₂ ↦ inc p l₂ = true).card
  let degCnt (d : ℕ) : ℕ := (rest.filter fun p ↦ deg p = d).card
  let eint : ℕ := degCnt 2 + 3 * degCnt 3 + 6 * degCnt 4
  let edegs : List ℕ :=
    (D.val.map fun l₁ ↦ (D.filter fun l₂ ↦ l₂ ≠ l₁ ∧
      ∃ p : Fin n, inc p l₁ = true ∧ inc p l₂ = true).card).sort (· ≤ ·)
  edegs.foldl (fun acc d ↦ acc * 8 + d)
    (((eint * 16 + (15 - degCnt 4)) * 16) + (15 - degCnt 3))

/-- Full isomorphism-invariant line key. -/
@[expose] def lineKeySpec {n : ℕ} (inc : Fin n → Fin n → Bool) (l : Fin n) : ℕ :=
  let pts : Finset (Fin n) := Finset.univ.filter fun p ↦ inc p l = true
  let fmask (p : Fin n) : Finset (Fin n) :=
    Finset.univ.filter fun q ↦ q ≠ p ∧
      ∃ l' : Fin n, l' ≠ l ∧ inc p l' = true ∧ inc q l' = true
  let pairs : List ℕ :=
    ((pts.powersetCard 2).val.map fun s ↦
      (Finset.univ.filter fun q ↦ ∀ p ∈ s, q ∈ fmask p).card).sort (· ≤ ·)
  pairs.foldl (fun acc c ↦ acc * 16 + c) (eKeySpec inc l)

/-- `lineKeySpec` is invariant under arbitrary point and line relabelings. -/
theorem lineKeySpec_relabel {n : ℕ} (inc : Fin n → Fin n → Bool)
    (σ τ : Equiv.Perm (Fin n)) (l : Fin n) :
    lineKeySpec (fun p l' ↦ inc (σ p) (τ l')) l = lineKeySpec inc (τ l) := by
  have he : eKeySpec (fun p l' ↦ inc (σ p) (τ l')) l = eKeySpec inc (τ l) := by
    unfold eKeySpec
    set D₁ := Finset.univ.filter fun l₂ : Fin n ↦
      l₂ ≠ l ∧ ∀ p : Fin n, ¬(inc (σ p) (τ l) = true ∧ inc (σ p) (τ l₂) = true)
    set D₂ := Finset.univ.filter fun l₂ : Fin n ↦
      l₂ ≠ τ l ∧ ∀ p : Fin n, ¬(inc p (τ l) = true ∧ inc p l₂ = true)
    have hD : D₂ = D₁.map τ.toEmbedding := by
      ext l₂; simp only [D₁, D₂, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
        Equiv.coe_toEmbedding]
      constructor
      · intro ⟨hne, hall⟩
        refine ⟨τ.symm l₂, ⟨fun h ↦ hne (by rw [← h]; simp), fun p ↦ ?_⟩,
          Equiv.apply_symm_apply _ _⟩
        rw [Equiv.apply_symm_apply]; exact hall (σ p)
      · rintro ⟨l₁, ⟨hne, hall⟩, rfl⟩
        exact ⟨fun h ↦ hne (τ.injective h), fun p ↦ by
          have := hall (σ.symm p); simpa [Equiv.apply_symm_apply] using this⟩
    have hdeg : ∀ p : Fin n,
        (D₁.filter fun l₂ ↦ inc (σ p) (τ l₂) = true).card =
        (D₂.filter fun l₂ ↦ inc (σ p) l₂ = true).card := by
      intro p; rw [hD, Finset.filter_map, Finset.card_map]; rfl
    have hdegCnt : ∀ d : ℕ,
        ((Finset.univ.filter fun p : Fin n ↦ inc (σ p) (τ l) = false).filter fun p ↦
          (D₁.filter fun l₂ ↦ inc (σ p) (τ l₂) = true).card = d).card =
        ((Finset.univ.filter fun p : Fin n ↦ inc p (τ l) = false).filter fun p ↦
          (D₂.filter fun l₂ ↦ inc p l₂ = true).card = d).card := by
      intro d
      refine Finset.card_bij (fun p _ ↦ σ p) ?_ (fun _ _ _ _ h ↦ σ.injective h) ?_
      · intro p hp
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
        exact ⟨hp.1, by rw [← hdeg p]; exact hp.2⟩
      · intro q hq
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq
        refine ⟨σ.symm q, ?_, Equiv.apply_symm_apply _ _⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Equiv.apply_symm_apply]
        have hdq := hdeg (σ.symm q)
        rw [Equiv.apply_symm_apply] at hdq
        exact ⟨hq.1, hdq.trans hq.2⟩
    have hed : (D₁.val.map fun l₁ ↦ (D₁.filter fun l₂ ↦ l₂ ≠ l₁ ∧
        ∃ p : Fin n, inc (σ p) (τ l₁) = true ∧ inc (σ p) (τ l₂) = true).card) =
        (D₂.val.map fun l₁ ↦ (D₂.filter fun l₂ ↦ l₂ ≠ l₁ ∧
          ∃ p : Fin n, inc p l₁ = true ∧ inc p l₂ = true).card) := by
      rw [hD, Finset.map_val, Multiset.map_map]
      congr 1; funext l₁; dsimp only [Function.comp_apply, Equiv.coe_toEmbedding]
      rw [Finset.filter_map, Finset.card_map]
      congr 1; ext l₂; simp only [Finset.mem_filter, Equiv.coe_toEmbedding, ne_eq]
      constructor
      · rintro ⟨hl2, hne, p, h1, h2⟩
        exact ⟨hl2, fun h ↦ hne (τ.injective h), σ p, h1, h2⟩
      · rintro ⟨hl2, hne, p, h1, h2⟩
        exact ⟨hl2, fun h ↦ hne (congrArg τ h), σ.symm p, by simpa using h1,
          by simpa using h2⟩
    simp only [hdegCnt 2, hdegCnt 3, hdegCnt 4, hed]
  unfold lineKeySpec
  dsimp only
  rw [he]
  congr 1; congr 1
  set pts₁ := Finset.univ.filter fun p : Fin n ↦ inc (σ p) (τ l) = true
  set pts₂ := Finset.univ.filter fun p : Fin n ↦ inc p (τ l) = true
  have hpts : pts₂ = pts₁.map σ.toEmbedding := by
    ext q; simp only [pts₁, pts₂, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
      Equiv.coe_toEmbedding]
    exact ⟨fun h ↦ ⟨σ.symm q, by simpa using h, Equiv.apply_symm_apply _ _⟩,
      fun ⟨p, hp, hq⟩ ↦ hq ▸ hp⟩
  rw [hpts, Finset.powersetCard_map, Finset.map_val, Multiset.map_map]
  congr 1; funext s
  dsimp only [Function.comp_apply, RelEmbedding.coe_toEmbedding, Finset.mapEmbedding_apply]
  refine Finset.card_bij (fun q _ ↦ σ q) ?_ (fun _ _ _ _ h ↦ σ.injective h) ?_
  · intro q hq
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
      Equiv.coe_toEmbedding] at hq ⊢
    rintro _ ⟨p, hp, rfl⟩
    obtain ⟨hne, l', hl', h1, h2⟩ := hq p hp
    exact ⟨fun h ↦ hne (σ.injective h), τ l', fun h ↦ hl' (τ.injective h), h1, h2⟩
  · intro q hq
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
      Equiv.coe_toEmbedding] at hq
    refine ⟨σ.symm q, ?_, Equiv.apply_symm_apply _ _⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    intro p hp
    obtain ⟨hne, l', hl', h1, h2⟩ := hq (σ p) ⟨p, hp, rfl⟩
    refine ⟨fun h ↦ hne (by rw [← h, Equiv.apply_symm_apply]), τ.symm l',
      fun h ↦ hl' (by rw [← h, Equiv.apply_symm_apply]),
      by simpa using h1, by simpa using h2⟩

/-- Any realizable combinatorial `(n_4)` configuration can be replaced (possibly passing to its
dual and relabeling) by one whose line `0` attains the global minimum `lineKeySpec` among all `n`
lines and all `n` points (lines of the dual). -/
theorem exists_min_lineKey {n : ℕ} (hn : 0 < n) {inc : Fin n → Fin n → Bool}
    (hc : IsCombConfig n inc) (hr : HasRealGeom n inc) :
    ∃ inc' : Fin n → Fin n → Bool,
      IsCombConfig n inc' ∧ HasRealGeom n inc' ∧
      (∀ l : Fin n, lineKeySpec inc' ⟨0, hn⟩ ≤ lineKeySpec inc' l) ∧
      (∀ p : Fin n, lineKeySpec inc' ⟨0, hn⟩ ≤ lineKeySpec (fun l q ↦ inc' q l) p) := by
  let f : Fin n ⊕ Fin n → ℕ := fun x ↦
    match x with
    | Sum.inl l => lineKeySpec inc l
    | Sum.inr p => lineKeySpec (fun l q ↦ inc q l) p
  have hne : (Finset.univ : Finset (Fin n ⊕ Fin n)).Nonempty :=
    ⟨Sum.inl ⟨0, hn⟩, Finset.mem_univ _⟩
  obtain ⟨x₀, _, hx₀⟩ := Finset.exists_min_image Finset.univ f hne
  rcases x₀ with l₀ | p₀
  · let τ : Equiv.Perm (Fin n) := Equiv.swap ⟨0, hn⟩ l₀
    refine ⟨fun p l ↦ inc p (τ l), hc.relabel (Equiv.refl _) τ,
      hr.relabel (Equiv.refl _) τ, ?_, ?_⟩
    · intro l
      have h0 : lineKeySpec (fun p l' ↦ inc p (τ l')) ⟨0, hn⟩ = lineKeySpec inc l₀ := by
        simpa [τ] using lineKeySpec_relabel inc (Equiv.refl _) τ ⟨0, hn⟩
      have hl : lineKeySpec (fun p l' ↦ inc p (τ l')) l = lineKeySpec inc (τ l) :=
        lineKeySpec_relabel inc (Equiv.refl _) τ l
      rw [h0, hl]; exact hx₀ (Sum.inl (τ l)) (Finset.mem_univ _)
    · intro p
      have h0 : lineKeySpec (fun p l' ↦ inc p (τ l')) ⟨0, hn⟩ = lineKeySpec inc l₀ := by
        simpa [τ] using lineKeySpec_relabel inc (Equiv.refl _) τ ⟨0, hn⟩
      have hp : lineKeySpec (fun l q ↦ inc q (τ l)) p =
          lineKeySpec (fun l q ↦ inc q l) p := by
        simpa using lineKeySpec_relabel (fun l q ↦ inc q l) τ (Equiv.refl _) p
      rw [h0, hp]; exact hx₀ (Sum.inr p) (Finset.mem_univ _)
  · let incD : Fin n → Fin n → Bool := fun l q ↦ inc q l
    let τ : Equiv.Perm (Fin n) := Equiv.swap ⟨0, hn⟩ p₀
    refine ⟨fun p l ↦ incD p (τ l), hc.dual.relabel (Equiv.refl _) τ,
      hr.dual.relabel (Equiv.refl _) τ, ?_, ?_⟩
    · intro l
      have h0 : lineKeySpec (fun p l' ↦ incD p (τ l')) ⟨0, hn⟩ = lineKeySpec incD p₀ := by
        simpa [τ] using lineKeySpec_relabel incD (Equiv.refl _) τ ⟨0, hn⟩
      have hl : lineKeySpec (fun p l' ↦ incD p (τ l')) l = lineKeySpec incD (τ l) :=
        lineKeySpec_relabel incD (Equiv.refl _) τ l
      rw [h0, hl]; exact hx₀ (Sum.inr (τ l)) (Finset.mem_univ _)
    · intro p
      have h0 : lineKeySpec (fun p l' ↦ incD p (τ l')) ⟨0, hn⟩ = lineKeySpec incD p₀ := by
        simpa [τ] using lineKeySpec_relabel incD (Equiv.refl _) τ ⟨0, hn⟩
      have hp : lineKeySpec (fun l q ↦ incD q (τ l)) p = lineKeySpec inc p := by
        simpa [incD] using lineKeySpec_relabel inc τ (Equiv.refl _) p
      rw [h0, hp]; exact hx₀ (Sum.inl p) (Finset.mem_univ _)

private lemma foldl_mul16_bounds (k : ℕ) (xs : List ℕ) (hlen : xs.length = 6)
    (hbd : ∀ c ∈ xs, c < 16) :
    k * 2 ^ 24 ≤ xs.foldl (fun acc c ↦ acc * 16 + c) k ∧
    xs.foldl (fun acc c ↦ acc * 16 + c) k < (k + 1) * 2 ^ 24 := by
  rcases xs with
    _ | ⟨c0, _ | ⟨c1, _ | ⟨c2, _ | ⟨c3, _ | ⟨c4, _ | ⟨c5, _ | _⟩⟩⟩⟩⟩⟩ <;>
    simp only [List.length_nil, List.length_cons] at hlen <;> try omega
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hbd
  rcases hbd with ⟨h0, h1, h2, h3, h4, h5⟩
  simp only [List.foldl_cons, List.foldl_nil]; omega

/-- If `eKeySpec inc l < lineKeySpec inc l₀ >>> 24`, then
`lineKeySpec inc l < lineKeySpec inc l₀`. -/
theorem lineKeySpec_lt_of_eKeySpec_lt {n : ℕ} {inc : Fin n → Fin n → Bool}
    (hc : IsCombConfig n inc) (l l₀ : Fin n)
    (he : eKeySpec inc l < lineKeySpec inc l₀ >>> 24) :
    lineKeySpec inc l < lineKeySpec inc l₀ := by
  have hbounds : ∀ l' : Fin n,
      eKeySpec inc l' * 2 ^ 24 ≤ lineKeySpec inc l' ∧
      lineKeySpec inc l' < (eKeySpec inc l' + 1) * 2 ^ 24 := by
    intro l'
    unfold lineKeySpec
    apply foldl_mul16_bounds
    · rw [Multiset.length_sort, Multiset.card_map, Finset.card_val, Finset.card_powersetCard,
        hc.card_pts l']
      decide
    · intro c hc_mem
      rw [Multiset.mem_sort, Multiset.mem_map] at hc_mem
      rcases hc_mem with ⟨s, hs, rfl⟩
      rw [Finset.mem_val, Finset.mem_powersetCard] at hs
      obtain ⟨p, hp⟩ := Finset.card_pos.mp (by omega : 0 < s.card)
      set L := Finset.univ.filter fun l₂ : Fin n ↦ l₂ ≠ l' ∧ inc p l₂ = true
      have hsub : (Finset.univ.filter fun q : Fin n ↦ ∀ p' ∈ s,
          q ∈ Finset.univ.filter fun q' : Fin n ↦ q' ≠ p' ∧
            ∃ l₂ : Fin n, l₂ ≠ l' ∧ inc p' l₂ = true ∧ inc q' l₂ = true) ⊆
          L.biUnion (fun l₂ ↦
            (Finset.univ.filter fun q : Fin n ↦ inc q l₂ = true).erase p) := by
        intro q hq
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq
        obtain ⟨hne, l₂, hl₂, h1, h2⟩ := hq p hp
        exact Finset.mem_biUnion.mpr ⟨l₂, by simp [L, hl₂, h1],
          Finset.mem_erase.mpr ⟨hne, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2⟩⟩⟩
      have hcard_le := Finset.card_le_card hsub
      have hbi := Finset.card_biUnion_le (s := L)
        (t := fun l₂ ↦ (Finset.univ.filter fun q : Fin n ↦ inc q l₂ = true).erase p)
      have hsum : ∑ l₂ ∈ L,
          ((Finset.univ.filter fun q : Fin n ↦ inc q l₂ = true).erase p).card ≤ 9 := by
        have heach : ∀ l₂ ∈ L,
            ((Finset.univ.filter fun q : Fin n ↦ inc q l₂ = true).erase p).card = 3 := by
          intro l₂ hl₂
          have hmem : p ∈ Finset.univ.filter fun q : Fin n ↦ inc q l₂ = true := by
            simp [(Finset.mem_filter.mp hl₂).2.2]
          rw [Finset.card_erase_of_mem hmem, hc.card_pts l₂]
        rw [Finset.sum_congr rfl heach, Finset.sum_const, smul_eq_mul]
        have hfl : L.card ≤ 3 := by
          have hp_on : inc p l' = true := by have := hs.1 hp; simpa using this
          have her : L = (Finset.univ.filter fun l₂ : Fin n ↦ inc p l₂ = true).erase l' := by
            ext l₂; simp [L, and_comm]
          rw [her, Finset.card_erase_of_mem (by simp [hp_on]), hc.card_lns p]
        omega
      dsimp only
      omega
  obtain ⟨_, hlu⟩ := hbounds l
  obtain ⟨hl0, _⟩ := hbounds l₀
  rw [Nat.shiftRight_eq_div_pow] at he
  omega

/-- Public defining equation for `eKeySpec`. -/
theorem eKeySpec_def {n : ℕ} (inc : Fin n → Fin n → Bool) (l : Fin n) :
    eKeySpec inc l =
      let D : Finset (Fin n) := Finset.univ.filter fun l₂ ↦
        l₂ ≠ l ∧ ∀ p : Fin n, ¬(inc p l = true ∧ inc p l₂ = true)
      let rest : Finset (Fin n) := Finset.univ.filter fun p ↦ inc p l = false
      let deg (p : Fin n) : ℕ := (D.filter fun l₂ ↦ inc p l₂ = true).card
      let degCnt (d : ℕ) : ℕ := (rest.filter fun p ↦ deg p = d).card
      let eint : ℕ := degCnt 2 + 3 * degCnt 3 + 6 * degCnt 4
      let edegs : List ℕ :=
        (D.val.map fun l₁ ↦ (D.filter fun l₂ ↦ l₂ ≠ l₁ ∧
          ∃ p : Fin n, inc p l₁ = true ∧ inc p l₂ = true).card).sort (· ≤ ·)
      edegs.foldl (fun acc d ↦ acc * 8 + d)
        (((eint * 16 + (15 - degCnt 4)) * 16) + (15 - degCnt 3)) := rfl

/-- Public defining equation for `lineKeySpec`. -/
theorem lineKeySpec_def {n : ℕ} (inc : Fin n → Fin n → Bool) (l : Fin n) :
    lineKeySpec inc l =
      let pts : Finset (Fin n) := Finset.univ.filter fun p ↦ inc p l = true
      let fmask (p : Fin n) : Finset (Fin n) :=
        Finset.univ.filter fun q ↦ q ≠ p ∧
          ∃ l' : Fin n, l' ≠ l ∧ inc p l' = true ∧ inc q l' = true
      let pairs : List ℕ :=
        ((pts.powersetCard 2).val.map fun s ↦
          (Finset.univ.filter fun q ↦ ∀ p ∈ s, q ∈ fmask p).card).sort (· ≤ ·)
      pairs.foldl (fun acc c ↦ acc * 16 + c) (eKeySpec inc l) := rfl

end LineKey

end PaperLib.PointConfiguration
