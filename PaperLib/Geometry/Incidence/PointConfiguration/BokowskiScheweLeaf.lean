module

public import PaperLib.Geometry.Incidence.PointConfiguration.BokowskiScheweBase

/-!
# Leaf-Verification Soundness for Bokowski–Schewe `(16_4)` Search and Shared Core

This module defines the packed bitmask routines `getLine16`, `findDisj16`, `eKey16`,
`lineKey16`, `addLineToPt16`, and `buildAdjPt16`, and proves their exact equivalence
with the isomorphism-invariant specifications `eKeySpec` and `lineKeySpec` from
`BokowskiScheweBase`. It also proves the general disjoint-line counting identity
`card_disjoint_lines_general` for finite linear incidence structures and the generic
leaf-verification soundness core `not_hasRealGeom_of_checkLeaf_core` (reused for
`n = 17` in `BokowskiScheweLeaf17`), then defines `checkLeaf16` and proves its
unconditional soundness (`not_hasRealGeom_of_checkLeaf16`).
-/

public section

namespace PaperLib.PointConfiguration

/-! ### 1. Bit-Extraction and Transposition Lemmas -/

section Helpers

/-- Fast 16-bit packed line lookup (`getLineMask 16`). -/
@[expose] def getLine16 (adj l : ℕ) : ℕ :=
  Nat.land (Nat.shiftRight adj (Nat.shiftLeft l 4)) 0xffff

/-- Collect the `3` lines disjoint from line mask `lm` in a packed `(16_4)` table. -/
@[expose] def findDisj16 (adjLn lm : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ × ℕ × ℕ
  | 0, d0, d1, d2 => (d0, d1, d2)
  | k + 1, d0, d1, d2 =>
    let m := getLine16 adjLn k
    if Nat.beq (Nat.land m lm) 0 then findDisj16 adjLn lm k m d0 d1
    else findDisj16 adjLn lm k d0 d1 d2

/-- Compute the `E`-line intersection invariant for line `l` in a `(16_4)` table. -/
@[expose] def eKey16 (adjLn l : ℕ) : ℕ :=
  let lm := getLine16 adjLn l
  let (d0, d1, d2) := findDisj16 adjLn lm 16 0 0 0
  let a01 := Nat.land d0 d1
  let a02 := Nat.land d0 d2
  let a12 := Nat.land d1 d2
  let c3 := popcount16 (Nat.land a01 d2)
  let i01 := if Nat.beq a01 0 then 0 else 1
  let i02 := if Nat.beq a02 0 then 0 else 1
  let i12 := if Nat.beq a12 0 then 0 else 1
  let eint := Nat.add i01 (Nat.add i02 i12)
  let (e0, e1, e2) := sort3 (Nat.add i01 i02) (Nat.add i01 i12) (Nat.add i02 i12)
  let key := Nat.add (Nat.shiftLeft eint 4) 15
  let key := Nat.add (Nat.shiftLeft key 4) (Nat.sub 15 c3)
  let key := Nat.add (Nat.shiftLeft key 3) e0
  let key := Nat.add (Nat.shiftLeft key 3) e1
  Nat.add (Nat.shiftLeft key 3) e2

/-- Compute the full isomorphism-invariant key of line `l` in a `(16_4)` table. -/
@[expose] def lineKey16 (adjLn adjPt l : ℕ) : ℕ :=
  let lm := getLine16 adjLn l
  let p0 := ctz16 lm; let lm1 := Nat.xor lm (Nat.shiftLeft 1 p0)
  let p1 := ctz16 lm1; let lm2 := Nat.xor lm1 (Nat.shiftLeft 1 p1)
  let p2 := ctz16 lm2; let p3 := ctz16 (Nat.xor lm2 (Nat.shiftLeft 1 p2))
  let fmask (p : ℕ) : ℕ :=
    let pm := Nat.xor (getLine16 adjPt p) (Nat.shiftLeft 1 l)
    let l0 := ctz16 pm; let pm1 := Nat.xor pm (Nat.shiftLeft 1 l0)
    let l1 := ctz16 pm1; let l2 := ctz16 (Nat.xor pm1 (Nat.shiftLeft 1 l1))
    Nat.xor (Nat.lor (getLine16 adjLn l0)
      (Nat.lor (getLine16 adjLn l1) (getLine16 adjLn l2))) (Nat.shiftLeft 1 p)
  let fm0 := fmask p0; let fm1 := fmask p1; let fm2 := fmask p2; let fm3 := fmask p3
  let (k0, k1, k2, k3, k4, k5) := sort6
    (popcount16 (Nat.land fm0 fm1)) (popcount16 (Nat.land fm0 fm2))
    (popcount16 (Nat.land fm0 fm3)) (popcount16 (Nat.land fm1 fm2))
    (popcount16 (Nat.land fm1 fm3)) (popcount16 (Nat.land fm2 fm3))
  let key := eKey16 adjLn l
  let key := Nat.add (Nat.shiftLeft key 4) k0
  let key := Nat.add (Nat.shiftLeft key 4) k1
  let key := Nat.add (Nat.shiftLeft key 4) k2
  let key := Nat.add (Nat.shiftLeft key 4) k3
  let key := Nat.add (Nat.shiftLeft key 4) k4
  Nat.add (Nat.shiftLeft key 4) k5

/-- Insert line `l` into the packed point-adjacency table for its `4` points (`n = 16`). -/
@[expose] def addLineToPt16 (adjPt l mask : ℕ) : ℕ :=
  let p0 := ctz16 mask; let m1 := Nat.xor mask (Nat.shiftLeft 1 p0)
  let p1 := ctz16 m1; let m2 := Nat.xor m1 (Nat.shiftLeft 1 p1)
  let p2 := ctz16 m2; let p3 := ctz16 (Nat.xor m2 (Nat.shiftLeft 1 p2))
  let lb := Nat.shiftLeft 1 l
  let a := Nat.lor adjPt (Nat.shiftLeft lb (Nat.shiftLeft p0 4))
  let a := Nat.lor a (Nat.shiftLeft lb (Nat.shiftLeft p1 4))
  let a := Nat.lor a (Nat.shiftLeft lb (Nat.shiftLeft p2 4))
  Nat.lor a (Nat.shiftLeft lb (Nat.shiftLeft p3 4))

/-- Accumulator loop building the packed point-adjacency table for `(16_4)`. -/
@[expose] def buildAdjPt16Loop (adjLn : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, acc => acc
  | k + 1, l, acc => buildAdjPt16Loop adjLn k (Nat.add l 1)
      (addLineToPt16 acc l (getLine16 adjLn l))

/-- Build the packed point-adjacency table from packed line masks (`n = 16`). -/
@[expose] def buildAdjPt16 (adjLn : ℕ) : ℕ :=
  buildAdjPt16Loop adjLn 16 0 0

@[simp] lemma getLine16_eq (adj l : ℕ) : getLine16 adj l = getLineMask 16 adj l := by
  unfold getLine16; rw [getLineMask_def]
  change (adj >>> (l <<< 4)) &&& 0xffff = (adj >>> (16 * l)) &&& ((1 <<< 16) - 1)
  rw [Nat.shiftLeft_eq]
  have h1 : l * 2 ^ 4 = 16 * l := by ring
  have h2 : (1 <<< 16) - 1 = 0xffff := by decide
  rw [h1, h2]

lemma testBit_getLine16 {adj l p : ℕ} (hp : p < 16) :
    (getLine16 adj l).testBit p = adj.testBit (16 * l + p) := by
  rw [getLine16_eq, testBit_getLineMask hp]

lemma getLine16_lt (adj l : ℕ) : getLine16 adj l < 2 ^ 16 := by
  rw [getLine16_eq]; exact getLineMask_lt 16 adj l

private lemma xor_clear_bit {n x p : ℕ} (hx : x < 2 ^ n) (hp : p < n)
    (ht : x.testBit p = true) :
    x ^^^ (1 <<< p) < 2 ^ n ∧
    ∀ i, (x ^^^ (1 <<< p)).testBit i = (decide (i ≠ p) && x.testBit i) := by
  refine ⟨?_, ?_⟩
  · have hlt2 : 1 <<< p < 2 ^ n := by
      rw [Nat.shiftLeft_eq, one_mul]; exact Nat.pow_lt_pow_right (by omega) hp
    exact Nat.xor_lt_two_pow hx hlt2
  · intro i
    rw [Nat.testBit_xor, Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow]
    by_cases hi : i = p
    · subst hi; simp [ht]
    · simp [hi, Ne.symm hi]

lemma extract3_bits {n : ℕ} (ctz : ℕ → ℕ)
    (hctz : ∀ {x : ℕ}, x < 2 ^ n → x ≠ 0 →
      ctz x < n ∧ x.testBit (ctz x) = true ∧ ∀ i < ctz x, x.testBit i = false)
    {m : ℕ} (hlt : m < 2 ^ n)
    (hcard : (Finset.univ.filter fun p : Fin n ↦ m.testBit p.1).card = 3) :
    let p0 := ctz m; let m1 := m ^^^ (1 <<< p0)
    let p1 := ctz m1; let m2 := m1 ^^^ (1 <<< p1)
    let p2 := ctz m2
    p0 < n ∧ p1 < n ∧ p2 < n ∧ p0 < p1 ∧ p1 < p2 ∧
    ∀ p : Fin n, m.testBit p.1 = true ↔ (p.1 = p0 ∨ p.1 = p1 ∨ p.1 = p2) := by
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
    obtain ⟨_, htb⟩ := xor_clear_bit hx hp htp
    have hset : (Finset.univ.filter fun p : Fin n ↦ (x ^^^ (1 <<< ctz x)).testBit p.1) =
        (Finset.univ.filter fun p : Fin n ↦ x.testBit p.1).erase ⟨ctz x, hp⟩ := by
      ext p; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, htb p.1]
      by_cases heq : p.1 = ctz x <;> simp [heq, Fin.ext_iff]
    refine ⟨hne, ?_⟩
    rw [hset, Finset.card_erase_of_mem (by simp [htp]), hcx]; omega
  obtain ⟨hne0, hc1⟩ := step_card m 2 hlt hcard
  obtain ⟨hp0, ht0, hmin0⟩ := hctz hlt hne0
  obtain ⟨hlt1, htb1⟩ := xor_clear_bit hlt hp0 ht0
  set p0 := ctz m; set m1 := m ^^^ (1 <<< p0)
  obtain ⟨hne1, hc2⟩ := step_card m1 1 hlt1 hc1
  obtain ⟨hp1, ht1, hmin1⟩ := hctz hlt1 hne1
  obtain ⟨hlt2, htb2⟩ := xor_clear_bit hlt1 hp1 ht1
  set p1 := ctz m1; set m2 := m1 ^^^ (1 <<< p1)
  obtain ⟨hne2, hc3⟩ := step_card m2 0 hlt2 hc2
  obtain ⟨hp2, ht2, _⟩ := hctz hlt2 hne2
  obtain ⟨_, htb3⟩ := xor_clear_bit hlt2 hp2 ht2
  set p2 := ctz m2
  have hm3 : ∀ p : Fin n, (m2 ^^^ (1 <<< p2)).testBit p.1 = false := by
    intro p
    have hempty := Finset.card_eq_zero.mp hc3
    have hnot : p ∉ Finset.univ.filter fun q : Fin n ↦
        (m2 ^^^ (1 <<< p2)).testBit q.1 := by rw [hempty]; exact Finset.notMem_empty _
    simpa only [Finset.mem_filter, Finset.mem_univ, true_and, Bool.not_eq_true] using hnot
  have hp01 : p0 < p1 := by
    have hne : p1 ≠ p0 := by
      intro h; rw [htb1 p1] at ht1; simp [h] at ht1
    have htm1 : m.testBit p1 = true := by
      rw [htb1 p1] at ht1; simpa [hne] using ht1
    by_contra hle
    have := hmin0 p1 (by omega)
    rw [this] at htm1; cases htm1
  have hp12 : p1 < p2 := by
    have hne : p2 ≠ p1 := by
      intro h; rw [htb2 p2] at ht2; simp [h] at ht2
    have htm2 : m1.testBit p2 = true := by
      rw [htb2 p2] at ht2; simpa [hne] using ht2
    by_contra hle
    have := hmin1 p2 (by omega)
    rw [this] at htm2; cases htm2
  refine ⟨hp0, hp1, hp2, hp01, hp12, fun p ↦ ?_⟩
  have h0 := hm3 p
  rw [htb3 p.1, htb2 p.1, htb1 p.1] at h0
  constructor
  · intro hm
    by_contra hnone
    push Not at hnone
    rcases hnone with ⟨h0', h1', h2'⟩
    change p.1 ≠ p1 at h1'
    change p.1 ≠ p2 at h2'
    simp [h0', h1', h2', hm] at h0
  · rintro (h | h | h)
    · rw [h]; exact ht0
    · rw [h]; rw [htb1 p1] at ht1; exact (Bool.and_eq_true _ _ |>.mp ht1).2
    · rw [h]; rw [htb2 p2, htb1 p2] at ht2
      exact (Bool.and_eq_true _ _ |>.mp (Bool.and_eq_true _ _ |>.mp ht2).2).2

private lemma testBit_shiftLeft_one_shiftLeft (l s k : ℕ) :
    ((1 <<< l) <<< s).testBit k = decide (k = s + l) := by
  rw [← Nat.shiftLeft_add, Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow, Nat.add_comm l s]
  by_cases h : k = s + l <;> simp [h, eq_comm]

lemma addLineToPt_testBit_core {n : ℕ} (ctz : ℕ → ℕ)
    (hctz : ∀ {x : ℕ}, x < 2 ^ n → x ≠ 0 →
      ctz x < n ∧ x.testBit (ctz x) = true ∧ ∀ i < ctz x, x.testBit i = false)
    (acc : ℕ) {l mask : ℕ} (hl : l < n) (hlt : mask < 2 ^ n)
    (hcard : (Finset.univ.filter fun p : Fin n ↦ mask.testBit p.1).card = 4)
    (p j : Fin n) :
    let p0 := ctz mask; let m1 := mask ^^^ (1 <<< p0)
    let p1 := ctz m1; let m2 := m1 ^^^ (1 <<< p1)
    let p2 := ctz m2; let p3 := ctz (m2 ^^^ (1 <<< p2))
    let lb := 1 <<< l
    let res := (((acc ||| (lb <<< (n * p0))) ||| (lb <<< (n * p1))) |||
      (lb <<< (n * p2))) ||| (lb <<< (n * p3))
    res.testBit (n * p.1 + j.1) =
      (acc.testBit (n * p.1 + j.1) || (decide (j.1 = l) && mask.testBit p.1)) := by
  obtain ⟨hp0, hp1, hp2, hp3, _, _, _, hbits⟩ := extract4_bits ctz hctz hlt hcard
  dsimp only
  simp only [Nat.testBit_or, testBit_shiftLeft_one_shiftLeft]
  have heq : ∀ q : ℕ, (n * p.1 + j.1 = n * q + l) ↔ (p.1 = q ∧ j.1 = l) := by
    intro q
    constructor
    · intro h
      have h1 : (n * p.1 + j.1) / n = (n * q + l) / n := congrArg (· / n) h
      have h2 : (n * p.1 + j.1) % n = (n * q + l) % n := congrArg (· % n) h
      have hn : 0 < n := by omega
      rw [Nat.mul_add_div hn, Nat.mul_add_div hn, Nat.div_eq_of_lt j.2,
        Nat.div_eq_of_lt hl] at h1
      rw [Nat.mul_add_mod, Nat.mul_add_mod, Nat.mod_eq_of_lt j.2,
        Nat.mod_eq_of_lt hl] at h2
      omega
    · rintro ⟨rfl, rfl⟩; rfl
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, heq, hbits p]
  tauto

/-- `buildAdjPt16` computes the exact dual (point-to-line) packed incidence table of a `(16_4)`
configuration. -/
theorem buildAdjPt16_sound {adjLn : ℕ} (hc : IsCombConfig 16 (unpackInc 16 adjLn)) :
    unpackInc 16 (buildAdjPt16 adjLn) = fun l p ↦ unpackInc 16 adjLn p l := by
  have hadd : ∀ (acc l : ℕ) (hl : l < 16) (p j : Fin 16),
      (addLineToPt16 acc l (getLine16 adjLn l)).testBit (16 * p.1 + j.1) =
        (acc.testBit (16 * p.1 + j.1) ||
          (decide (j.1 = l) && unpackInc 16 adjLn p ⟨l, hl⟩)) := by
    intro acc l hl p j
    have hcard : (Finset.univ.filter fun q : Fin 16 ↦
        (getLine16 adjLn l).testBit q.1).card = 4 := by
      convert hc.card_pts ⟨l, hl⟩ using 2
      congr 1; funext q; exact congrArg (· = true) (testBit_getLine16 q.2)
    have hcore := addLineToPt_testBit_core ctz16 ctz16_spec acc hl (getLine16_lt adjLn l) hcard p j
    have hsh : ∀ x : ℕ, Nat.shiftLeft x 4 = 16 * x := fun x ↦ by
      change x <<< 4 = 16 * x; rw [Nat.shiftLeft_eq]; ring
    have heq_add : addLineToPt16 acc l (getLine16 adjLn l) =
        let m := getLine16 adjLn l; let p0 := ctz16 m; let m1 := m ^^^ (1 <<< p0)
        let p1 := ctz16 m1; let m2 := m1 ^^^ (1 <<< p1)
        let p2 := ctz16 m2; let p3 := ctz16 (m2 ^^^ (1 <<< p2)); let lb := 1 <<< l
        (((acc ||| (lb <<< (16 * p0))) ||| (lb <<< (16 * p1))) |||
          (lb <<< (16 * p2))) ||| (lb <<< (16 * p3)) := by
      unfold addLineToPt16; simp only [hsh]; rfl
    rw [heq_add, hcore, testBit_getLine16 p.2]; rfl
  have hloop : ∀ (k l₀ acc : ℕ), l₀ + k = 16 →
      (∀ p j : Fin 16, acc.testBit (16 * p.1 + j.1) =
        (decide (j.1 < l₀) && unpackInc 16 adjLn p j)) →
      ∀ p j : Fin 16, (buildAdjPt16Loop adjLn k l₀ acc).testBit (16 * p.1 + j.1) =
        unpackInc 16 adjLn p j := by
    intro k; induction k with
    | zero =>
      intro l₀ acc hlk hacc p j
      unfold buildAdjPt16Loop; rw [hacc p j, show l₀ = 16 by omega, decide_eq_true j.2]; simp
    | succ k ih =>
      intro l₀ acc hlk hacc p j
      unfold buildAdjPt16Loop; refine ih (l₀ + 1) _ (by omega) (fun q r ↦ ?_) p j
      rw [hadd acc l₀ (by omega) q r, hacc q r]
      by_cases hr : r.1 = l₀
      · rw [show r = ⟨l₀, by omega⟩ from Fin.ext hr]; simp
      · simp [hr, show (r.1 < l₀ + 1) ↔ (r.1 < l₀) by omega]
  funext l p; unfold buildAdjPt16; simp only [unpackInc_def]
  exact hloop 16 0 0 rfl (fun _ _ ↦ by simp) p l

end Helpers

/-! ### 2. Disjoint-Line Cardinality and `findDisj` Specifications -/

section DisjLines

/-- In any finite linear incidence structure with `m` points and `n` lines where line `l`
contains `k` points, every point on `l` lies on `r` lines, and no two distinct points lie on
two distinct lines, the number of lines disjoint from `l` satisfies
`|D(l)| + (k * (r - 1) + 1) = n`. -/
theorem card_disjoint_lines_general {m n k r : ℕ} {inc : Fin m → Fin n → Bool}
    (l : Fin n)
    (hpts : (Finset.univ.filter fun p : Fin m ↦ inc p l = true).card = k)
    (hlns : ∀ p : Fin m, inc p l = true →
      (Finset.univ.filter fun l₂ : Fin n ↦ inc p l₂ = true).card = r)
    (huniq : ∀ (p₁ p₂ : Fin m) (l₁ l₂ : Fin n),
      inc p₁ l₁ = true → inc p₂ l₁ = true → inc p₁ l₂ = true → inc p₂ l₂ = true →
      p₁ = p₂ ∨ l₁ = l₂) :
    (Finset.univ.filter fun l₂ : Fin n ↦
      l₂ ≠ l ∧ ∀ p : Fin m, ¬(inc p l = true ∧ inc p l₂ = true)).card +
      (k * (r - 1) + 1) = n := by
  set P := Finset.univ.filter fun p : Fin m ↦ inc p l = true
  set D := Finset.univ.filter fun l₂ : Fin n ↦
    l₂ ≠ l ∧ ∀ p : Fin m, ¬(inc p l = true ∧ inc p l₂ = true)
  set I := Finset.univ.filter fun l₂ : Fin n ↦
    l₂ ≠ l ∧ ∃ p : Fin m, inc p l = true ∧ inc p l₂ = true
  have hI_eq : I = P.biUnion (fun p ↦
      (Finset.univ.filter fun l₂ : Fin n ↦ inc p l₂ = true).erase l) := by
    ext l₂
    simp only [I, P, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
      Finset.mem_erase]
    constructor
    · rintro ⟨hne, p, h1, h2⟩; exact ⟨p, h1, hne, h2⟩
    · rintro ⟨p, h1, hne, h2⟩; exact ⟨hne, p, h1, h2⟩
  have hI_card : I.card = k * (r - 1) := by
    rw [hI_eq, Finset.card_biUnion]
    · have heach : ∀ p ∈ P,
          ((Finset.univ.filter fun l₂ : Fin n ↦ inc p l₂ = true).erase l).card = r - 1 := by
        intro p hp
        have hpl : inc p l = true := (Finset.mem_filter.mp hp).2
        have hmem : l ∈ Finset.univ.filter fun l₂ : Fin n ↦ inc p l₂ = true := by
          simp [hpl]
        rw [Finset.card_erase_of_mem hmem, hlns p hpl]
      rw [Finset.sum_congr rfl heach, Finset.sum_const, smul_eq_mul, hpts]
    · intro p₁ hp₁ p₂ hp₂ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro l₂ h1 h2
      simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
      have hp1l : inc p₁ l = true := (Finset.mem_filter.mp hp₁).2
      have hp2l : inc p₂ l = true := (Finset.mem_filter.mp hp₂).2
      exact h1.1 ((huniq p₁ p₂ l₂ l h1.2 h2.2 hp1l hp2l).resolve_left hne)
  have hdisj1 : Disjoint ({l} : Finset (Fin n)) I := by
    rw [Finset.disjoint_singleton_left]; simp [I]
  have hdisj2 : Disjoint ({l} ∪ I) D := by
    rw [Finset.disjoint_left]
    intro l₂ h1 h2
    simp only [Finset.mem_union, Finset.mem_singleton, I, D, Finset.mem_filter,
      Finset.mem_univ, true_and] at h1 h2
    rcases h1 with rfl | ⟨_, p, hp1, hp2⟩
    · exact h2.1 rfl
    · exact h2.2 p ⟨hp1, hp2⟩
  have hunion : ({l} ∪ I) ∪ D = Finset.univ := by
    ext l₂
    simp only [Finset.mem_union, Finset.mem_singleton, I, D, Finset.mem_filter,
      Finset.mem_univ, true_and, iff_true]
    by_cases h : l₂ = l
    · exact Or.inl (Or.inl h)
    · by_cases hex : ∃ p : Fin m, inc p l = true ∧ inc p l₂ = true
      · exact Or.inl (Or.inr ⟨h, hex⟩)
      · push Not at hex
        exact Or.inr ⟨h, fun p hp ↦ hex p hp.1 hp.2⟩
  have htot := congrArg Finset.card hunion
  rw [Finset.card_union_of_disjoint hdisj2, Finset.card_union_of_disjoint hdisj1,
    Finset.card_singleton, hI_card, Finset.card_univ, Fintype.card_fin] at htot
  omega

/-- In any combinatorial `(n_4)` configuration, exactly `n - 13` lines are disjoint from a
given line `l`. -/
lemma card_disjoint_lines {n : ℕ} {inc : Fin n → Fin n → Bool}
    (hc : IsCombConfig n inc) (l : Fin n) :
    (Finset.univ.filter fun l₂ : Fin n ↦
      l₂ ≠ l ∧ ∀ p : Fin n, ¬(inc p l = true ∧ inc p l₂ = true)).card + 13 = n :=
  card_disjoint_lines_general l (hc.card_pts l) (fun p _ ↦ hc.card_lns p) hc.unique_pair

lemma land_getLine_eq_zero_iff {n adjLn : ℕ} (hc : IsCombConfig n (unpackInc n adjLn))
    (l l₂ : Fin n) :
    (getLineMask n adjLn l₂.1 &&& getLineMask n adjLn l.1) = 0 ↔
      (l₂ ≠ l ∧ ∀ p : Fin n,
        ¬(unpackInc n adjLn p l = true ∧ unpackInc n adjLn p l₂ = true)) := by
  rw [land_eq_zero_iff]
  constructor
  · intro hall
    have hno : ∀ p : Fin n,
        ¬(unpackInc n adjLn p l = true ∧ unpackInc n adjLn p l₂ = true) := by
      intro p ⟨h1, h2⟩
      have h := hall p.1
      rw [testBit_getLineMask p.2, testBit_getLineMask p.2] at h
      exact absurd h (by simp [unpackInc_def] at h1 h2; simp [h1, h2])
    have hne : l₂ ≠ l := by
      intro heq; subst heq
      obtain ⟨p, hp⟩ := Finset.card_pos.mp (by rw [hc.card_pts l₂]; omega)
      have hpl : unpackInc n adjLn p l₂ = true := (Finset.mem_filter.mp hp).2
      exact hno p ⟨hpl, hpl⟩
    exact ⟨hne, hno⟩
  · rintro ⟨_, hno⟩ i
    by_cases hi : i < n
    · rw [testBit_getLineMask hi, testBit_getLineMask hi]
      have := hno ⟨i, hi⟩
      simp only [unpackInc_def] at this
      cases h1 : adjLn.testBit (n * l.1 + i) <;> cases h2 : adjLn.testBit (n * l₂.1 + i) <;>
        simp_all
    · have hlt := getLineMask_lt n adjLn l₂.1
      have hf : (getLineMask n adjLn l₂.1).testBit i = false :=
        Nat.testBit_lt_two_pow (lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by omega) (by omega)))
      simp [hf]

/-- List of lines disjoint from `lm` among `0 .. k-1`. -/
@[expose] def disjList (n adjLn lm : ℕ) : ℕ → List ℕ
  | 0 => []
  | k + 1 =>
    if (getLineMask n adjLn k &&& lm) == 0 then disjList n adjLn lm k ++ [k]
    else disjList n adjLn lm k

/-- Recursive step equation for `disjList`. -/
theorem disjList_succ (n adjLn lm k : ℕ) :
    disjList n adjLn lm (k + 1) =
      if (getLineMask n adjLn k &&& lm) == 0 then disjList n adjLn lm k ++ [k]
      else disjList n adjLn lm k := rfl

lemma disjList_spec (n adjLn lm : ℕ) : ∀ k,
    (∀ j ∈ disjList n adjLn lm k, j < k ∧ (getLineMask n adjLn j &&& lm) = 0) ∧
    (∀ j < k, (getLineMask n adjLn j &&& lm) = 0 → j ∈ disjList n adjLn lm k) ∧
    (disjList n adjLn lm k).Pairwise (· < ·) := by
  intro k
  induction k with
  | zero => simp [disjList]
  | succ k ih =>
    rcases ih with ⟨h1, h2, hpw⟩
    unfold disjList
    by_cases htest : (getLineMask n adjLn k &&& lm) = 0
    · have hbeq : ((getLineMask n adjLn k &&& lm) == 0) = true := by simp [htest]
      simp only [hbeq, ↓reduceIte]
      refine ⟨?_, ?_, ?_⟩
      · intro j hj
        simp only [List.mem_append, List.mem_singleton] at hj
        rcases hj with hj | rfl
        · exact ⟨Nat.lt_succ_of_lt (h1 j hj).1, (h1 j hj).2⟩
        · exact ⟨Nat.lt_succ_self j, htest⟩
      · intro j hjk hj0
        simp only [List.mem_append, List.mem_singleton]
        rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hjk) with rfl | hlt
        · exact Or.inr rfl
        · exact Or.inl (h2 j hlt hj0)
      · exact List.pairwise_append.mpr
          ⟨hpw, List.pairwise_singleton _ _, fun a ha b hb ↦ by
            simp only [List.mem_singleton] at hb; subst hb; exact (h1 a ha).1⟩
    · have hbeq : ((getLineMask n adjLn k &&& lm) == 0) = false := by simp [htest]
      simp only [hbeq, Bool.false_eq_true, ↓reduceIte]
      refine ⟨fun j hj ↦ ⟨Nat.lt_succ_of_lt (h1 j hj).1, (h1 j hj).2⟩, ?_, hpw⟩
      intro j hjk hj0
      rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hjk) with rfl | hlt
      · exact absurd hj0 htest
      · exact h2 j hlt hj0

lemma disjList_length {n adjLn : ℕ} (hc : IsCombConfig n (unpackInc n adjLn))
    (l : Fin n) :
    (disjList n adjLn (getLineMask n adjLn l.1) n).length + 13 = n := by
  set D := Finset.univ.filter fun l₂ : Fin n ↦ l₂ ≠ l ∧
    ∀ p : Fin n, ¬(unpackInc n adjLn p l = true ∧ unpackInc n adjLn p l₂ = true)
  obtain ⟨h1, h2, hpw⟩ := disjList_spec n adjLn (getLineMask n adjLn l.1) n
  have hnd : (disjList n adjLn (getLineMask n adjLn l.1) n).Nodup :=
    hpw.imp (fun {a b} h ↦ Nat.ne_of_lt h)
  have hcard : (disjList n adjLn (getLineMask n adjLn l.1) n).length = D.card := by
    rw [← List.toFinset_card_of_nodup hnd]
    refine Finset.card_bij (fun j hj ↦ ⟨j, (h1 j (List.mem_toFinset.mp hj)).1⟩) ?_ ?_ ?_
    · intro j hj
      have hj' := h1 j (List.mem_toFinset.mp hj)
      simp only [D, Finset.mem_filter, Finset.mem_univ, true_and]
      exact (land_getLine_eq_zero_iff hc l ⟨j, hj'.1⟩).mp hj'.2
    · intro a _ b _ h; exact congrArg Fin.val h
    · intro l₂ hl₂
      simp only [D, Finset.mem_filter, Finset.mem_univ, true_and] at hl₂
      have hz := (land_getLine_eq_zero_iff hc l l₂).mpr hl₂
      exact ⟨l₂.1, List.mem_toFinset.mpr (h2 l₂.1 l₂.2 hz), Fin.ext rfl⟩
  rw [hcard]; exact card_disjoint_lines hc l

private def take3 : List ℕ → ℕ × ℕ × ℕ
  | a :: b :: c :: _ => (a, b, c)
  | _ => (0, 0, 0)

/-- `findDisj16` collects the masks of the three lines disjoint from `l` in a `(16_4)`
configuration in ascending index order. -/
lemma findDisj16_spec {adjLn : ℕ} (hc : IsCombConfig 16 (unpackInc 16 adjLn)) (l : Fin 16) :
    ∃ j0 j1 j2 : Fin 16, j0 < j1 ∧ j1 < j2 ∧
      (Finset.univ.filter fun l₂ : Fin 16 ↦
        l₂ ≠ l ∧ ∀ p : Fin 16,
          ¬(unpackInc 16 adjLn p l = true ∧ unpackInc 16 adjLn p l₂ = true)) =
        {j0, j1, j2} ∧
      findDisj16 adjLn (getLine16 adjLn l.1) 16 0 0 0 =
        (getLine16 adjLn j0.1, getLine16 adjLn j1.1, getLine16 adjLn j2.1) := by
  set lm := getLine16 adjLn l.1
  have hlm : lm = getLineMask 16 adjLn l.1 := getLine16_eq adjLn l.1
  have hgo : ∀ k (a b c : ℕ) (rest : List ℕ),
      findDisj16 adjLn lm k a b c =
        take3 ((disjList 16 adjLn lm k).map (getLine16 adjLn) ++ a :: b :: c :: rest) := by
    intro k
    induction k with
    | zero => intro a b c rest; rfl
    | succ k ih =>
      intro a b c rest
      unfold findDisj16 disjList
      dsimp only
      have h16 : getLine16 adjLn k = getLineMask 16 adjLn k := getLine16_eq adjLn k
      by_cases htest : (getLine16 adjLn k &&& lm) = 0
      · have h1 : Nat.beq (Nat.land (getLine16 adjLn k) lm) 0 = true :=
          beq_iff_eq.mpr htest
        have h2 : ((getLineMask 16 adjLn k &&& lm) == 0) = true := by rw [← h16]; exact h1
        simp only [h1, h2, ↓reduceIte, List.map_append, List.map_singleton, List.append_assoc,
          List.singleton_append]
        exact ih (getLine16 adjLn k) a b (c :: rest)
      · have h1 : Nat.beq (Nat.land (getLine16 adjLn k) lm) 0 = false :=
          beq_false_of_ne htest
        have h2 : ((getLineMask 16 adjLn k &&& lm) == 0) = false := by rw [← h16]; exact h1
        simp only [h1, h2, Bool.false_eq_true, ↓reduceIte]
        exact ih a b c rest
  have hlen : (disjList 16 adjLn lm 16).length = 3 := by
    rw [hlm]; have := disjList_length hc l; omega
  obtain ⟨h1, h2, hpw⟩ := disjList_spec 16 adjLn lm 16
  rcases hlist : disjList 16 adjLn lm 16 with _ | ⟨a0, _ | ⟨a1, _ | ⟨a2, _ | _⟩⟩⟩ <;>
    simp only [hlist, List.length_nil, List.length_cons] at hlen <;> try omega
  rw [hlist] at h1 h2 hpw
  have ha0 : a0 < 16 := (h1 a0 (by simp)).1
  have ha1 : a1 < 16 := (h1 a1 (by simp)).1
  have ha2 : a2 < 16 := (h1 a2 (by simp)).1
  simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
    forall_eq_or_imp, forall_eq, List.Pairwise.nil, and_true] at hpw
  refine ⟨⟨a0, ha0⟩, ⟨a1, ha1⟩, ⟨a2, ha2⟩, hpw.1.1, hpw.2.1, ?_, ?_⟩
  · ext l₂
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton, Fin.ext_iff]
    rw [← land_getLine_eq_zero_iff hc l l₂, ← hlm]
    constructor
    · intro hz; simpa using h2 l₂.1 l₂.2 hz
    · rintro (h | h | h) <;> rw [h]
      · exact (h1 a0 (by simp)).2
      · exact (h1 a1 (by simp)).2
      · exact (h1 a2 (by simp)).2
  · rw [hgo 16 0 0 0 [], hlist]; rfl

end DisjLines

/-! ### 3. Exact Equivalence of `eKey16`, `lineKey_core_eq`, and `lineKey16` -/

section KeyEquiv

lemma pair_ind_eq_sum {n adjLn : ℕ} (hc : IsCombConfig n (unpackInc n adjLn))
    {l j₁ j₂ : Fin n} (hne : j₁ ≠ j₂)
    (hd₁ : ∀ p : Fin n, ¬(unpackInc n adjLn p l = true ∧ unpackInc n adjLn p j₁ = true)) :
    (if Nat.beq (Nat.land (getLineMask n adjLn j₁.1) (getLineMask n adjLn j₂.1)) 0
      then 0 else 1) =
      ∑ p ∈ Finset.univ.filter (fun p : Fin n ↦ unpackInc n adjLn p l = false),
        if unpackInc n adjLn p j₁ = true ∧ unpackInc n adjLn p j₂ = true then 1 else 0 := by
  set S := (Finset.univ.filter fun p : Fin n ↦ unpackInc n adjLn p l = false).filter
    fun p ↦ unpackInc n adjLn p j₁ = true ∧ unpackInc n adjLn p j₂ = true
  rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
  change _ = S.card
  have hsub : S.card ≤ 1 := by
    refine Finset.card_le_one.mpr fun p₁ hp₁ p₂ hp₂ ↦ ?_
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hp₁ hp₂
    by_contra hpne
    exact hne
      ((hc.unique_pair p₁ p₂ j₁ j₂ hp₁.2.1 hp₂.2.1 hp₁.2.2 hp₂.2.2).resolve_left hpne)
  set m := getLineMask n adjLn j₁.1 &&& getLineMask n adjLn j₂.1
  have hzero : m = 0 ↔ S.card = 0 := by
    rw [land_eq_zero_iff, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    constructor
    · intro hall p hp
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hp
      have h := hall p.1
      rw [testBit_getLineMask p.2, testBit_getLineMask p.2] at h
      exact absurd h (by simp [unpackInc_def] at hp; simp [hp.2.1, hp.2.2])
    · intro hall i
      by_cases hi : i < n
      · rw [testBit_getLineMask hi, testBit_getLineMask hi]
        have hnot := hall ⟨i, hi⟩
        cases h1 : adjLn.testBit (n * j₁.1 + i)
        · simp
        · cases h2 : adjLn.testBit (n * j₂.1 + i)
          · simp
          · exfalso
            have hl0 : adjLn.testBit (n * l.1 + i) = false := by
              cases hl' : adjLn.testBit (n * l.1 + i)
              · rfl
              · exact absurd ⟨hl', h1⟩ (hd₁ ⟨i, hi⟩)
            exact hnot (Finset.mem_filter.mpr
              ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hl0⟩, h1, h2⟩)
      · have hlt := getLineMask_lt n adjLn j₁.1
        have hf : (getLineMask n adjLn j₁.1).testBit i = false :=
          Nat.testBit_lt_two_pow (lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by omega) (by omega)))
        simp [hf]
  by_cases hz : m = 0
  · have hb : Nat.beq m 0 = true := by change (m == 0) = true; simp [hz]
    change (if Nat.beq m 0 then 0 else 1) = S.card
    simp only [hb, ↓reduceIte, hzero.mp hz]
  · have hb : Nat.beq m 0 = false := by change (m == 0) = false; simp [hz]
    change (if Nat.beq m 0 then 0 else 1) = S.card
    simp only [hb, Bool.false_eq_true, ↓reduceIte]
    have hne0 : S.card ≠ 0 := mt hzero.mpr hz
    omega

private lemma land_ne_zero_iff_exists_inc {n adjLn : ℕ} (j₁ j₂ : Fin n) :
    (getLineMask n adjLn j₁.1 &&& getLineMask n adjLn j₂.1) ≠ 0 ↔
      ∃ p : Fin n, unpackInc n adjLn p j₁ = true ∧ unpackInc n adjLn p j₂ = true := by
  rw [ne_eq, land_eq_zero_iff]
  constructor
  · intro h
    push Not at h
    rcases h with ⟨i, hi⟩
    have hi_lt : i < n := by
      by_contra hge
      have hlt := getLineMask_lt n adjLn j₁.1
      have hf : (getLineMask n adjLn j₁.1).testBit i = false :=
        Nat.testBit_lt_two_pow (lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by omega) (by omega)))
      simp [hf] at hi
    rw [testBit_getLineMask hi_lt, testBit_getLineMask hi_lt] at hi
    exact ⟨⟨i, hi_lt⟩, by simpa [unpackInc_def] using hi.2, by simpa [unpackInc_def] using hi.1⟩
  · rintro ⟨p, h1, h2⟩ hall
    have h := hall p.1
    rw [testBit_getLineMask p.2, testBit_getLineMask p.2] at h
    exact absurd h (by simp [unpackInc_def] at h1 h2; simp [h1, h2])

lemma pair_ind_eq_exists {n adjLn : ℕ} (a b : Fin n) :
    (if Nat.beq (Nat.land (getLineMask n adjLn a.1) (getLineMask n adjLn b.1)) 0 then 0 else 1) =
    (if ∃ p : Fin n, unpackInc n adjLn p a = true ∧ unpackInc n adjLn p b = true
      then 1 else 0) := by
  set m := getLineMask n adjLn a.1 &&& getLineMask n adjLn b.1
  have hiff : m ≠ 0 ↔
      ∃ p : Fin n, unpackInc n adjLn p a = true ∧ unpackInc n adjLn p b = true :=
    land_ne_zero_iff_exists_inc a b
  by_cases hz : m = 0
  · have hb : Nat.beq m 0 = true := by change (m == 0) = true; simp [hz]
    have hnex : ¬∃ p : Fin n, unpackInc n adjLn p a = true ∧ unpackInc n adjLn p b = true := by
      rw [← hiff]; exact not_not.mpr hz
    change (if Nat.beq m 0 then 0 else 1) = _
    simp only [hb, hnex, ↓reduceIte]
  · have hb : Nat.beq m 0 = false := by change (m == 0) = false; simp [hz]
    change (if Nat.beq m 0 then 0 else 1) = _
    simp only [hb, Bool.false_eq_true, hiff.mp hz, ↓reduceIte]

private lemma bool3_pairs_eq (b0 b1 b2 : Bool) :
    (if b0 = true ∧ b1 = true then 1 else 0) +
    ((if b0 = true ∧ b2 = true then 1 else 0) +
     (if b1 = true ∧ b2 = true then 1 else 0)) =
    (if (if b0 then 1 else 0) + (if b1 then 1 else 0) + (if b2 then 1 else 0) = 2 then 1 else 0) +
    3 * (if (if b0 then 1 else 0) + (if b1 then 1 else 0) + (if b2 then 1 else 0) = 3
      then 1 else 0) := by
  cases b0 <;> cases b1 <;> cases b2 <;> decide

lemma bool4_pairs_eq (b0 b1 b2 b3 : Bool) :
    (((if b0 = true ∧ b1 = true then 1 else 0) + (if b0 = true ∧ b2 = true then 1 else 0)) +
     ((if b0 = true ∧ b3 = true then 1 else 0) + (if b1 = true ∧ b2 = true then 1 else 0))) +
    ((if b1 = true ∧ b3 = true then 1 else 0) + (if b2 = true ∧ b3 = true then 1 else 0)) =
    (if (if b0 then 1 else 0) + (if b1 then 1 else 0) +
        (if b2 then 1 else 0) + (if b3 then 1 else 0) = 2 then 1 else 0) +
    3 * (if (if b0 then 1 else 0) + (if b1 then 1 else 0) +
        (if b2 then 1 else 0) + (if b3 then 1 else 0) = 3 then 1 else 0) +
    6 * (if (if b0 then 1 else 0) + (if b1 then 1 else 0) +
        (if b2 then 1 else 0) + (if b3 then 1 else 0) = 4 then 1 else 0) := by
  cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> decide

lemma bool4_deg3_iff (b0 b1 b2 b3 : Bool) :
    ((((b0 && b1) && b2) || ((b0 && b1) && b3) ||
      ((b0 && b2) && b3) || ((b1 && b2) && b3)) ^^ ((b0 && b1) && (b2 && b3))) =
    decide ((if b0 then 1 else 0) + (if b1 then 1 else 0) +
      (if b2 then 1 else 0) + (if b3 then 1 else 0) = 3) := by
  cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> decide

lemma bool4_deg4_iff (b0 b1 b2 b3 : Bool) :
    ((b0 && b1) && (b2 && b3)) =
    decide ((if b0 then 1 else 0) + (if b1 then 1 else 0) +
      (if b2 then 1 else 0) + (if b3 then 1 else 0) = 4) := by
  cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> decide

private lemma deg_card3 {n : ℕ} (inc : Fin n → Fin n → Bool) {j0 j1 j2 : Fin n}
    (h01 : j0 ≠ j1) (h02 : j0 ≠ j2) (h12 : j1 ≠ j2) (p : Fin n) :
    (({j0, j1, j2} : Finset (Fin n)).filter fun l₂ ↦ inc p l₂ = true).card =
      (if inc p j0 then 1 else 0) + (if inc p j1 then 1 else 0) +
      (if inc p j2 then 1 else 0) := by
  rw [Finset.card_filter, Finset.sum_insert (by simp [h01, h02]),
    Finset.sum_insert (by simp [h12]), Finset.sum_singleton]
  omega

lemma deg_card4 {n : ℕ} (inc : Fin n → Fin n → Bool) {j0 j1 j2 j3 : Fin n}
    (h01 : j0 ≠ j1) (h02 : j0 ≠ j2) (h03 : j0 ≠ j3)
    (h12 : j1 ≠ j2) (h13 : j1 ≠ j3) (h23 : j2 ≠ j3) (p : Fin n) :
    (({j0, j1, j2, j3} : Finset (Fin n)).filter fun l₂ ↦ inc p l₂ = true).card =
      (if inc p j0 then 1 else 0) + (if inc p j1 then 1 else 0) +
      (if inc p j2 then 1 else 0) + (if inc p j3 then 1 else 0) := by
  rw [Finset.card_filter, Finset.sum_insert (by simp [h01, h02, h03]),
    Finset.sum_insert (by simp [h12, h13]), Finset.sum_insert (by simp [h23]),
    Finset.sum_singleton]
  omega

/-- For any `(16_4)` configuration, the fast bitmask function `eKey16` equals the
isomorphism-invariant specification `eKeySpec`. -/
theorem eKey16_eq_spec {adjLn : ℕ} (hc : IsCombConfig 16 (unpackInc 16 adjLn)) (l : Fin 16) :
    eKey16 adjLn l.1 = eKeySpec (unpackInc 16 adjLn) l := by
  obtain ⟨j0, j1, j2, h01, h12, hD, hfind⟩ := findDisj16_spec hc l
  have h02 : j0 < j2 := lt_trans h01 h12
  have hn01 : j0 ≠ j1 := ne_of_lt h01
  have hn02 : j0 ≠ j2 := ne_of_lt h02
  have hn12 : j1 ≠ j2 := ne_of_lt h12
  set inc := unpackInc 16 adjLn
  set rest := Finset.univ.filter fun p : Fin 16 ↦ inc p l = false
  have hmemD : ∀ j ∈ ({j0, j1, j2} : Finset (Fin 16)),
      ∀ p : Fin 16, ¬(inc p l = true ∧ inc p j = true) := by
    intro j hj
    rw [← hD] at hj
    exact (Finset.mem_filter.mp hj).2.2
  have hd0 := hmemD j0 (by simp)
  have hd1 := hmemD j1 (by simp)
  have hd2 := hmemD j2 (by simp)
  unfold eKey16; rw [eKeySpec_def]
  dsimp only
  rw [hfind]
  dsimp only
  simp only [hD]
  set d0 := getLine16 adjLn j0.1
  set d1 := getLine16 adjLn j1.1
  set d2 := getLine16 adjLn j2.1
  have hd0m : d0 = getLineMask 16 adjLn j0.1 := getLine16_eq adjLn j0.1
  have hd1m : d1 = getLineMask 16 adjLn j1.1 := getLine16_eq adjLn j1.1
  have hd2m : d2 = getLineMask 16 adjLn j2.1 := getLine16_eq adjLn j2.1
  have hdeg : ∀ p : Fin 16,
      (({j0, j1, j2} : Finset (Fin 16)).filter fun l₂ ↦ inc p l₂ = true).card =
        (if inc p j0 then 1 else 0) + (if inc p j1 then 1 else 0) +
        (if inc p j2 then 1 else 0) := deg_card3 inc hn01 hn02 hn12
  have hc4 : (rest.filter fun p ↦
      (({j0, j1, j2} : Finset (Fin 16)).filter
        fun l₂ ↦ inc p l₂ = true).card = 4).card = 0 := by
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro p _; rw [hdeg p]
    cases inc p j0 <;> cases inc p j1 <;> cases inc p j2 <;> decide
  have hc3 : popcount16 (Nat.land (Nat.land d0 d1) d2) =
      (rest.filter fun p ↦
        (({j0, j1, j2} : Finset (Fin 16)).filter
          fun l₂ ↦ inc p l₂ = true).card = 3).card := by
    have hlt : Nat.land (Nat.land d0 d1) d2 < 2 ^ 16 := by
      change (d0 &&& d1) &&& d2 < 2 ^ 16
      exact lt_of_le_of_lt Nat.and_le_right (getLine16_lt adjLn j2.1)
    rw [popcount16_eq_card hlt]
    congr 1; ext p
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, rest, hdeg p]
    change ((d0 &&& d1) &&& d2).testBit p.1 = true ↔ _
    rw [Nat.testBit_and, Nat.testBit_and, testBit_getLine16 p.2, testBit_getLine16 p.2,
      testBit_getLine16 p.2]
    change ((inc p j0 && inc p j1) && inc p j2) = true ↔ _
    constructor
    · intro h
      have ⟨⟨h0, h1⟩, h2⟩ : (inc p j0 = true ∧ inc p j1 = true) ∧ inc p j2 = true := by
        simpa [Bool.and_eq_true] using h
      have hpl : inc p l = false := by
        cases hx : inc p l
        · rfl
        · exact absurd ⟨hx, h0⟩ (hd0 p)
      exact ⟨hpl, by simp [h0, h1, h2]⟩
    · rintro ⟨_, hsum⟩
      cases h0 : inc p j0 <;> cases h1 : inc p j1 <;> cases h2 : inc p j2 <;>
        simp [h0, h1, h2] at hsum ⊢
  set i01 := if Nat.beq (Nat.land d0 d1) 0 then 0 else 1
  set i02 := if Nat.beq (Nat.land d0 d2) 0 then 0 else 1
  set i12 := if Nat.beq (Nat.land d1 d2) 0 then 0 else 1
  have heint : Nat.add i01 (Nat.add i02 i12) =
      (rest.filter fun p ↦
        (({j0, j1, j2} : Finset (Fin 16)).filter fun l₂ ↦ inc p l₂ = true).card = 2).card +
      3 * (rest.filter fun p ↦
        (({j0, j1, j2} : Finset (Fin 16)).filter fun l₂ ↦ inc p l₂ = true).card = 3).card +
      6 * (rest.filter fun p ↦
        (({j0, j1, j2} : Finset (Fin 16)).filter
          fun l₂ ↦ inc p l₂ = true).card = 4).card := by
    rw [hc4, mul_zero, add_zero]
    have s01 : i01 = ∑ p ∈ rest, if inc p j0 = true ∧ inc p j1 = true then 1 else 0 := by
      simpa only [i01, hd0m, hd1m] using pair_ind_eq_sum hc hn01 hd0
    have s02 : i02 = ∑ p ∈ rest, if inc p j0 = true ∧ inc p j2 = true then 1 else 0 := by
      simpa only [i02, hd0m, hd2m] using pair_ind_eq_sum hc hn02 hd0
    have s12 : i12 = ∑ p ∈ rest, if inc p j1 = true ∧ inc p j2 = true then 1 else 0 := by
      simpa only [i12, hd1m, hd2m] using pair_ind_eq_sum hc hn12 hd1
    change i01 + (i02 + i12) = _
    rw [s01, s02, s12, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    have hcongr : ∀ p ∈ rest,
        (if inc p j0 = true ∧ inc p j1 = true then 1 else 0) +
        ((if inc p j0 = true ∧ inc p j2 = true then 1 else 0) +
         (if inc p j1 = true ∧ inc p j2 = true then 1 else 0)) =
        (if (({j0, j1, j2} : Finset (Fin 16)).filter fun l₂ ↦ inc p l₂ = true).card = 2
          then 1 else 0) +
        3 * (if (({j0, j1, j2} : Finset (Fin 16)).filter fun l₂ ↦ inc p l₂ = true).card = 3
          then 1 else 0) := fun p _ ↦ by
      rw [hdeg p]; exact bool3_pairs_eq (inc p j0) (inc p j1) (inc p j2)
    rw [Finset.sum_congr rfl hcongr, Finset.sum_add_distrib, ← Finset.mul_sum,
      ← Finset.card_filter, ← Finset.card_filter]
  have hpair_iff : ∀ (a b : Fin 16),
      (if Nat.beq (Nat.land (getLine16 adjLn a.1) (getLine16 adjLn b.1)) 0 then 0 else 1) =
      (if ∃ p : Fin 16, inc p a = true ∧ inc p b = true then 1 else 0) := fun a b ↦ by
    simpa only [getLine16_eq] using pair_ind_eq_exists (n := 16) (adjLn := adjLn) a b
  have hdeg_ex : ∀ (a b c : Fin 16), a ≠ b → a ≠ c → b ≠ c →
      (({a, b, c} : Finset (Fin 16)).filter fun l₂ ↦ l₂ ≠ a ∧
        ∃ p : Fin 16, inc p a = true ∧ inc p l₂ = true).card =
      (if ∃ p : Fin 16, inc p a = true ∧ inc p b = true then 1 else 0) +
      (if ∃ p : Fin 16, inc p a = true ∧ inc p c = true then 1 else 0) := by
    intro a b c hab hac hbc
    rw [Finset.card_filter, Finset.sum_insert (by simp [hab, hac]),
      Finset.sum_insert (by simp [hbc]), Finset.sum_singleton]
    simp [hab.symm, hac.symm]
  have hcomm_ex : ∀ a b : Fin 16,
      (∃ p : Fin 16, inc p a = true ∧ inc p b = true) ↔
      (∃ p : Fin 16, inc p b = true ∧ inc p a = true) := fun a b ↦ by
    exact ⟨fun ⟨p, h1, h2⟩ ↦ ⟨p, h2, h1⟩, fun ⟨p, h1, h2⟩ ↦ ⟨p, h2, h1⟩⟩
  have hms : (({j0, j1, j2} : Finset (Fin 16)).val.map fun l₁ ↦
      (({j0, j1, j2} : Finset (Fin 16)).filter fun l₂ ↦ l₂ ≠ l₁ ∧
        ∃ p : Fin 16, inc p l₁ = true ∧ inc p l₂ = true).card) =
      Multiset.ofList [Nat.add i01 i02, Nat.add i01 i12, Nat.add i02 i12] := by
    have hv : ({j0, j1, j2} : Finset (Fin 16)).val = Multiset.ofList [j0, j1, j2] := by
      rw [Finset.insert_val_of_notMem (by simp [hn01, hn02]),
        Finset.insert_val_of_notMem (by simp [hn12]), Finset.singleton_val]
      rfl
    rw [hv, Multiset.map_coe, List.map_cons, List.map_cons, List.map_singleton]
    congr 1; congr 1
    · rw [hdeg_ex j0 j1 j2 hn01 hn02 hn12, ← hpair_iff j0 j1, ← hpair_iff j0 j2]; rfl
    · congr 1
      · have hset : ({j0, j1, j2} : Finset (Fin 16)) = {j1, j0, j2} := by ext x; simp; tauto
        rw [hset, hdeg_ex j1 j0 j2 hn01.symm hn12 hn02]
        simp only [hcomm_ex j1 j0, ← hpair_iff j0 j1, ← hpair_iff j1 j2]; rfl
      · congr 1
        have hset : ({j0, j1, j2} : Finset (Fin 16)) = {j2, j0, j1} := by ext x; simp; tauto
        rw [hset, hdeg_ex j2 j0 j1 hn02.symm hn12.symm hn01]
        simp only [hcomm_ex j2 j0, hcomm_ex j2 j1, ← hpair_iff j0 j2, ← hpair_iff j1 j2]; rfl
  have hsort := sort3_eq_sort (Nat.add i01 i02) (Nat.add i01 i12) (Nat.add i02 i12)
  rcases hs : sort3 (Nat.add i01 i02) (Nat.add i01 i12) (Nat.add i02 i12) with ⟨e0, e1, e2⟩
  rw [hs] at hsort
  dsimp only at hsort
  rw [hms, ← hsort, ← heint, hc4, ← hc3]
  simp only [List.foldl_cons, List.foldl_nil]
  change ((((((((Nat.add i01 (Nat.add i02 i12)) <<< 4) + 15) <<< 4) +
    (15 - popcount16 (Nat.land (Nat.land d0 d1) d2))) <<< 3) + e0) <<< 3 + e1) <<< 3 + e2 = _
  simp only [Nat.shiftLeft_eq]

private lemma powersetCard_two_of_four {α : Type*} [DecidableEq α] {a b c d : α}
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    (({a, b, c, d} : Finset α).powersetCard 2).val =
      Multiset.ofList [{a, b}, {a, c}, {a, d}, {b, c}, {b, d}, {c, d}] := by
  have hset : ({a, b, c, d} : Finset α).powersetCard 2 =
      {{a, b}, {a, c}, {a, d}, {b, c}, {b, d}, {c, d}} := by
    ext s; simp only [Finset.mem_powersetCard, Finset.subset_iff, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · rintro ⟨hsub, hcard⟩
      obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.mp hcard
      rcases hsub (by simp : x ∈ ({x, y} : Finset α)) with rfl | rfl | rfl | rfl <;>
        rcases hsub (by simp : y ∈ ({x, y} : Finset α)) with rfl | rfl | rfl | rfl <;>
        first | exact absurd rfl hxy | (simp [Finset.pair_comm])
    · rintro (rfl | rfl | rfl | rfl | rfl | rfl) <;>
        exact ⟨by simp, Finset.card_pair (by assumption)⟩
  rw [hset]
  have hne : ∀ {x y u v : α}, x ≠ y → u ≠ v →
      ({x, y} : Finset α) = {u, v} → (x = u ∧ y = v) ∨ (x = v ∧ y = u) := by
    intro x y u v hxy _ h
    have hx : x ∈ ({u, v} : Finset α) := by rw [← h]; simp
    have hy : y ∈ ({u, v} : Finset α) := by rw [← h]; simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;>
      first | exact absurd rfl hxy | exact Or.inl ⟨rfl, rfl⟩ | exact Or.inr ⟨rfl, rfl⟩
  have h1 : ({a, b} : Finset α) ∉ ({{a, c}, {a, d}, {b, c}, {b, d}, {c, d}} : Finset _) := by
    simp only [Finset.mem_insert, Finset.mem_singleton]; rintro (h | h | h | h | h) <;>
      (rcases hne hab (by assumption) h with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ <;> simp_all)
  have h2 : ({a, c} : Finset α) ∉ ({{a, d}, {b, c}, {b, d}, {c, d}} : Finset _) := by
    simp only [Finset.mem_insert, Finset.mem_singleton]; rintro (h | h | h | h) <;>
      (rcases hne hac (by assumption) h with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ <;> simp_all)
  have h3 : ({a, d} : Finset α) ∉ ({{b, c}, {b, d}, {c, d}} : Finset _) := by
    simp only [Finset.mem_insert, Finset.mem_singleton]; rintro (h | h | h) <;>
      (rcases hne had (by assumption) h with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ <;> simp_all)
  have h4 : ({b, c} : Finset α) ∉ ({{b, d}, {c, d}} : Finset _) := by
    simp only [Finset.mem_insert, Finset.mem_singleton]; rintro (h | h) <;>
      (rcases hne hbc (by assumption) h with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ <;> simp_all)
  have h5 : ({b, d} : Finset α) ∉ ({{c, d}} : Finset _) := by
    simp only [Finset.mem_singleton]; intro h
    rcases hne hbd hcd h with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ <;> simp_all
  change (insert {a, b} (insert {a, c} (insert {a, d}
    (insert {b, c} (insert {b, d} {{c, d}})))) : Finset (Finset α)).val = _
  rw [Finset.insert_val_of_notMem h1, Finset.insert_val_of_notMem h2,
    Finset.insert_val_of_notMem h3, Finset.insert_val_of_notMem h4,
    Finset.insert_val_of_notMem h5, Finset.singleton_val]; rfl

private lemma fmask_testBit_core {n adjLn adjPt : ℕ}
    (ctz : ℕ → ℕ)
    (hctz : ∀ {x : ℕ}, x < 2 ^ n → x ≠ 0 →
      ctz x < n ∧ x.testBit (ctz x) = true ∧ ∀ i < ctz x, x.testBit i = false)
    (hc : IsCombConfig n (unpackInc n adjLn))
    (hadjPt : unpackInc n adjPt = fun l p ↦ unpackInc n adjLn p l)
    {l p : Fin n} (hpl : unpackInc n adjLn p l = true) :
    let pm := getLineMask n adjPt p.1 ^^^ (1 <<< l.1)
    let l0 := ctz pm; let pm1 := pm ^^^ (1 <<< l0)
    let l1 := ctz pm1; let l2 := ctz (pm1 ^^^ (1 <<< l1))
    let fm := (getLineMask n adjLn l0 |||
      (getLineMask n adjLn l1 ||| getLineMask n adjLn l2)) ^^^ (1 <<< p.1)
    fm < 2 ^ n ∧
    ∀ q : Fin n, fm.testBit q.1 = true ↔
      (q ≠ p ∧ ∃ l' : Fin n, l' ≠ l ∧
        unpackInc n adjLn p l' = true ∧ unpackInc n adjLn q l' = true) := by
  have hlt_pt : getLineMask n adjPt p.1 < 2 ^ n := getLineMask_lt n adjPt p.1
  have hbit_l : (getLineMask n adjPt p.1).testBit l.1 = true := by
    rw [testBit_getLineMask l.2]
    change unpackInc n adjPt l p = true
    rw [hadjPt]; exact hpl
  obtain ⟨hlt_pm, htb_pm⟩ := xor_clear_bit hlt_pt l.2 hbit_l
  have hcard_pm : (Finset.univ.filter fun l' : Fin n ↦
      (getLineMask n adjPt p.1 ^^^ (1 <<< l.1)).testBit l'.1).card = 3 := by
    have hset : (Finset.univ.filter fun l' : Fin n ↦
        (getLineMask n adjPt p.1 ^^^ (1 <<< l.1)).testBit l'.1 = true) =
        (Finset.univ.filter fun l' : Fin n ↦ unpackInc n adjLn p l' = true).erase l := by
      ext l'
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, htb_pm l'.1,
        Bool.and_eq_true, decide_eq_true_eq, testBit_getLineMask l'.2]
      change (l'.1 ≠ l.1 ∧ unpackInc n adjPt l' p = true) ↔ _
      rw [hadjPt]; simp [Fin.ext_iff]
    rw [hset, Finset.card_erase_of_mem (by simp [hpl]), hc.card_lns p]
  obtain ⟨hl0, hl1, hl2, _, _, hbits⟩ := extract3_bits ctz hctz hlt_pm hcard_pm
  dsimp only
  set pm := getLineMask n adjPt p.1 ^^^ (1 <<< l.1)
  set l0 := ctz pm; set pm1 := pm ^^^ (1 <<< l0)
  set l1 := ctz pm1; set l2 := ctz (pm1 ^^^ (1 <<< l1))
  have hpm_iff : ∀ l' : Fin n,
      (l'.1 = l0 ∨ l'.1 = l1 ∨ l'.1 = l2) ↔ (l' ≠ l ∧ unpackInc n adjLn p l' = true) := by
    intro l'
    rw [← hbits l', htb_pm l'.1, Bool.and_eq_true, decide_eq_true_eq, testBit_getLineMask l'.2]
    change (l'.1 ≠ l.1 ∧ unpackInc n adjPt l' p = true) ↔ _
    rw [hadjPt]; simp [Fin.ext_iff]
  have hu_lt : (getLineMask n adjLn l0 |||
      (getLineMask n adjLn l1 ||| getLineMask n adjLn l2)) < 2 ^ n :=
    Nat.or_lt_two_pow (getLineMask_lt n adjLn l0)
      (Nat.or_lt_two_pow (getLineMask_lt n adjLn l1) (getLineMask_lt n adjLn l2))
  have hp_in : (getLineMask n adjLn l0 |||
      (getLineMask n adjLn l1 ||| getLineMask n adjLn l2)).testBit p.1 = true := by
    have h0 : unpackInc n adjLn p ⟨l0, hl0⟩ = true :=
      ((hpm_iff ⟨l0, hl0⟩).mp (Or.inl rfl)).2
    rw [Nat.testBit_or, testBit_getLineMask p.2]
    change unpackInc n adjLn p ⟨l0, hl0⟩ || _ = true
    simp [h0]
  obtain ⟨hfm_lt, htb_fm⟩ := xor_clear_bit hu_lt p.2 hp_in
  refine ⟨hfm_lt, fun q ↦ ?_⟩
  rw [htb_fm q.1, Bool.and_eq_true, decide_eq_true_eq, Nat.testBit_or, Nat.testBit_or,
    testBit_getLineMask q.2, testBit_getLineMask q.2, testBit_getLineMask q.2,
    Bool.or_eq_true, Bool.or_eq_true]
  constructor
  · rintro ⟨hqne, hq⟩
    refine ⟨Fin.ne_of_val_ne hqne, ?_⟩
    rcases hq with h | h | h
    · exact ⟨⟨l0, hl0⟩, ((hpm_iff ⟨l0, hl0⟩).mp (Or.inl rfl)).1,
        ((hpm_iff ⟨l0, hl0⟩).mp (Or.inl rfl)).2, h⟩
    · exact ⟨⟨l1, hl1⟩, ((hpm_iff ⟨l1, hl1⟩).mp (Or.inr (Or.inl rfl))).1,
        ((hpm_iff ⟨l1, hl1⟩).mp (Or.inr (Or.inl rfl))).2, h⟩
    · exact ⟨⟨l2, hl2⟩, ((hpm_iff ⟨l2, hl2⟩).mp (Or.inr (Or.inr rfl))).1,
        ((hpm_iff ⟨l2, hl2⟩).mp (Or.inr (Or.inr rfl))).2, h⟩
  · rintro ⟨hqne, l', hl', hp', hq'⟩
    refine ⟨Fin.val_ne_of_ne hqne, ?_⟩
    rcases (hpm_iff l').mpr ⟨hl', hp'⟩ with h | h | h
    · exact Or.inl (by rw [← h]; exact hq')
    · exact Or.inr (Or.inl (by rw [← h]; exact hq'))
    · exact Or.inr (Or.inr (by rw [← h]; exact hq'))

/-- Generic `n`-parametric equivalence showing that the packed `fmask`/`sort6` bitmask
computation agrees with `lineKeySpec` whenever `ctz`, `pop`, `adjPt`, and `ek` satisfy their
specifications. -/
lemma lineKey_core_eq {n adjLn adjPt : ℕ}
    (ctz pop : ℕ → ℕ)
    (hctz : ∀ {x : ℕ}, x < 2 ^ n → x ≠ 0 →
      ctz x < n ∧ x.testBit (ctz x) = true ∧ ∀ i < ctz x, x.testBit i = false)
    (hpop : ∀ {m : ℕ}, m < 2 ^ n →
      pop m = (Finset.univ.filter fun q : Fin n ↦ m.testBit q.1 = true).card)
    (hc : IsCombConfig n (unpackInc n adjLn))
    (hadjPt : unpackInc n adjPt = fun l p ↦ unpackInc n adjLn p l)
    (l : Fin n) (ek : ℕ) (hek : ek = eKeySpec (unpackInc n adjLn) l) :
    let lm := getLineMask n adjLn l.1
    let p0 := ctz lm; let lm1 := lm ^^^ (1 <<< p0)
    let p1 := ctz lm1; let lm2 := lm1 ^^^ (1 <<< p1)
    let p2 := ctz lm2; let p3 := ctz (lm2 ^^^ (1 <<< p2))
    let fmask (p : ℕ) : ℕ :=
      let pm := getLineMask n adjPt p ^^^ (1 <<< l.1)
      let l0 := ctz pm; let pm1 := pm ^^^ (1 <<< l0)
      let l1 := ctz pm1; let l2 := ctz (pm1 ^^^ (1 <<< l1))
      (getLineMask n adjLn l0 |||
        (getLineMask n adjLn l1 ||| getLineMask n adjLn l2)) ^^^ (1 <<< p)
    let fm0 := fmask p0; let fm1 := fmask p1; let fm2 := fmask p2; let fm3 := fmask p3
    let (k0, k1, k2, k3, k4, k5) := sort6
      (pop (fm0 &&& fm1)) (pop (fm0 &&& fm2)) (pop (fm0 &&& fm3))
      (pop (fm1 &&& fm2)) (pop (fm1 &&& fm3)) (pop (fm2 &&& fm3))
    ((((((ek <<< 4) + k0) <<< 4 + k1) <<< 4 + k2) <<< 4 + k3) <<< 4 + k4) <<< 4 + k5 =
      lineKeySpec (unpackInc n adjLn) l := by
  have hcard_lm : (Finset.univ.filter fun q : Fin n ↦
      (getLineMask n adjLn l.1).testBit q.1).card = 4 := by
    have hset : (Finset.univ.filter fun q : Fin n ↦
        (getLineMask n adjLn l.1).testBit q.1 = true) =
        (Finset.univ.filter fun q : Fin n ↦ unpackInc n adjLn q l = true) := by
      congr 1; funext q; exact congrArg (· = true) (testBit_getLineMask q.2)
    rw [hset]; exact hc.card_pts l
  obtain ⟨hp0, hp1, hp2, hp3, h01, h12, h23, hbits⟩ :=
    extract4_bits ctz hctz (getLineMask_lt n adjLn l.1) hcard_lm
  dsimp only
  set lm := getLineMask n adjLn l.1
  set p0 := ctz lm; set lm1 := lm ^^^ (1 <<< p0)
  set p1 := ctz lm1; set lm2 := lm1 ^^^ (1 <<< p1)
  set p2 := ctz lm2; set p3 := ctz (lm2 ^^^ (1 <<< p2))
  set f0 : Fin n := ⟨p0, hp0⟩; set f1 : Fin n := ⟨p1, hp1⟩
  set f2 : Fin n := ⟨p2, hp2⟩; set f3 : Fin n := ⟨p3, hp3⟩
  have hpts : (Finset.univ.filter fun p : Fin n ↦ unpackInc n adjLn p l = true) =
      {f0, f1, f2, f3} := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton, Fin.ext_iff, f0, f1, f2, f3]
    change adjLn.testBit (n * l.1 + p.1) = true ↔ _
    rw [← testBit_getLineMask p.2]; exact hbits p
  have hpl : ∀ f ∈ ({f0, f1, f2, f3} : Finset (Fin n)), unpackInc n adjLn f l = true := by
    intro f hf; rw [← hpts] at hf; exact (Finset.mem_filter.mp hf).2
  set fmask := fun p : ℕ ↦
    let pm := getLineMask n adjPt p ^^^ (1 <<< l.1)
    let l0 := ctz pm; let pm1 := pm ^^^ (1 <<< l0)
    let l1 := ctz pm1; let l2 := ctz (pm1 ^^^ (1 <<< l1))
    (getLineMask n adjLn l0 |||
      (getLineMask n adjLn l1 ||| getLineMask n adjLn l2)) ^^^ (1 <<< p)
  have hfm : ∀ f : Fin n, unpackInc n adjLn f l = true →
      fmask f.1 < 2 ^ n ∧
      ∀ q : Fin n, (fmask f.1).testBit q.1 = true ↔
        (q ≠ f ∧ ∃ l' : Fin n, l' ≠ l ∧
          unpackInc n adjLn f l' = true ∧ unpackInc n adjLn q l' = true) :=
    fun f hf ↦ fmask_testBit_core ctz hctz hc hadjPt hf
  have hpair : ∀ (a b : Fin n), unpackInc n adjLn a l = true → unpackInc n adjLn b l = true →
      pop (fmask a.1 &&& fmask b.1) =
        (Finset.univ.filter fun q : Fin n ↦ ∀ p ∈ ({a, b} : Finset (Fin n)),
          q ∈ Finset.univ.filter fun q' : Fin n ↦ q' ≠ p ∧
            ∃ l' : Fin n, l' ≠ l ∧
              unpackInc n adjLn p l' = true ∧ unpackInc n adjLn q' l' = true).card := by
    intro a b ha hb
    obtain ⟨ha_lt, ha_iff⟩ := hfm a ha
    obtain ⟨_, hb_iff⟩ := hfm b hb
    rw [hpop (lt_of_le_of_lt Nat.and_le_left ha_lt)]
    congr 1; ext q
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Nat.testBit_and, Bool.and_eq_true,
      ha_iff q, hb_iff q, Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq]
  have hn01 : f0 ≠ f1 := Fin.ne_of_val_ne (ne_of_lt h01)
  have hn02 : f0 ≠ f2 := Fin.ne_of_val_ne (ne_of_lt (lt_trans h01 h12))
  have hn03 : f0 ≠ f3 := Fin.ne_of_val_ne (ne_of_lt (lt_trans (lt_trans h01 h12) h23))
  have hn12 : f1 ≠ f2 := Fin.ne_of_val_ne (ne_of_lt h12)
  have hn13 : f1 ≠ f3 := Fin.ne_of_val_ne (ne_of_lt (lt_trans h12 h23))
  have hn23 : f2 ≠ f3 := Fin.ne_of_val_ne (ne_of_lt h23)
  rw [lineKeySpec_def]
  dsimp only
  rw [hpts, powersetCard_two_of_four hn01 hn02 hn03 hn12 hn13 hn23, Multiset.map_coe,
    List.map_cons, List.map_cons, List.map_cons, List.map_cons, List.map_cons, List.map_singleton]
  rw [← hpair f0 f1 (hpl f0 (by simp)) (hpl f1 (by simp)),
    ← hpair f0 f2 (hpl f0 (by simp)) (hpl f2 (by simp)),
    ← hpair f0 f3 (hpl f0 (by simp)) (hpl f3 (by simp)),
    ← hpair f1 f2 (hpl f1 (by simp)) (hpl f2 (by simp)),
    ← hpair f1 f3 (hpl f1 (by simp)) (hpl f3 (by simp)),
    ← hpair f2 f3 (hpl f2 (by simp)) (hpl f3 (by simp))]
  have hsort := sort6_eq_sort
    (pop (fmask p0 &&& fmask p1)) (pop (fmask p0 &&& fmask p2)) (pop (fmask p0 &&& fmask p3))
    (pop (fmask p1 &&& fmask p2)) (pop (fmask p1 &&& fmask p3)) (pop (fmask p2 &&& fmask p3))
  rcases hs : sort6
    (pop (fmask p0 &&& fmask p1)) (pop (fmask p0 &&& fmask p2)) (pop (fmask p0 &&& fmask p3))
    (pop (fmask p1 &&& fmask p2)) (pop (fmask p1 &&& fmask p3)) (pop (fmask p2 &&& fmask p3)) with
    ⟨k0, k1, k2, k3, k4, k5⟩
  rw [hs] at hsort
  dsimp only at hsort
  rw [← hsort, ← hek]
  simp only [List.foldl_cons, List.foldl_nil, Nat.shiftLeft_eq]

/-- For any `(16_4)` configuration and its transposed point-adjacency table `adjPt`,
`lineKey16` equals the isomorphism-invariant specification `lineKeySpec`. -/
theorem lineKey16_eq_spec {adjLn adjPt : ℕ}
    (hc : IsCombConfig 16 (unpackInc 16 adjLn))
    (hadjPt : unpackInc 16 adjPt = fun l p ↦ unpackInc 16 adjLn p l)
    (l : Fin 16) :
    lineKey16 adjLn adjPt l.1 = lineKeySpec (unpackInc 16 adjLn) l := by
  have hcore := lineKey_core_eq ctz16 popcount16 ctz16_spec
    (fun {m} hlt ↦ popcount16_eq_card hlt) hc hadjPt l (eKey16 adjLn l.1) (eKey16_eq_spec hc l)
  rw [← hcore]
  unfold lineKey16
  simp only [getLine16_eq]
  rfl

end KeyEquiv

/-! ### 4. Generic Leaf-Verifier Core, `checkLeaf16`, and Soundness -/

section LeafVerify

private lemma not_le_of_eKeySpec_lt_shift24 {n : ℕ} {inc : Fin n → Fin n → Bool}
    (hc : IsCombConfig n inc) {l : Fin n} {k0 : ℕ}
    (hle : k0 ≤ lineKeySpec inc l) (hlt : eKeySpec inc l < k0 >>> 24) : False := by
  have hupper : lineKeySpec inc l < (eKeySpec inc l + 1) * 2 ^ 24 := by
    by_contra hge
    push Not at hge
    have hdiv := (Nat.le_div_iff_mul_le (by positivity : 0 < 2 ^ 24)).mpr hge
    have hlt' := lineKeySpec_lt_of_eKeySpec_lt hc l l (by rw [Nat.shiftRight_eq_div_pow]; omega)
    omega
  rw [Nat.shiftRight_eq_div_pow] at hlt
  have hmul : (eKeySpec inc l + 1) * 2 ^ 24 ≤ k0 :=
    le_trans (Nat.mul_le_mul_right _ hlt) (Nat.div_mul_le_self _ _)
  omega

/-- Leaf verifier for `n = 16`:
- Even `wit = 2 * w`: verifies that line `w` (`w < 16`) or dual point `w - 16` (`16 ≤ w < 32`)
  has strictly smaller `lineKey` than `k0`, checking the cheap upper key `eKey16` first.
- Odd `wit = 1 + 2 * (cid + 2048 * (isd + 2 * perm))`: verifies isomorphism onto the catalog
  entry `(cid, isd)` via `checkIso16`. -/
@[expose] def checkLeaf16 (cat : CatTree) (adjLn k0 wit : ℕ) : Bool :=
  if Nat.beq (Nat.land wit 1) 0 then
    let w := Nat.shiftRight wit 1
    if Nat.blt w 32 then
      if Nat.blt w 16 then
        let ek := eKey16 adjLn w
        if Nat.blt ek (Nat.shiftRight k0 24) then true
        else Nat.blt (lineKey16 adjLn (buildAdjPt16 adjLn) w) k0
      else
        let adjPt := buildAdjPt16 adjLn
        let p := Nat.sub w 16
        let ek := eKey16 adjPt p
        if Nat.blt ek (Nat.shiftRight k0 24) then true
        else Nat.blt (lineKey16 adjPt adjLn p) k0
    else false
  else
    let cid := Nat.land (Nat.shiftRight wit 1) 0x7ff
    let isd := Nat.land (Nat.shiftRight wit 12) 1
    let perm := Nat.shiftRight wit 13
    checkIso16 cat adjLn cid isd perm

/-- Generic `n`-parametric soundness theorem for packed leaf verifiers: if line `0` minimizes
`lineKeySpec` across all lines and dual points of a combinatorial `(n_4)` configuration and
the leaf verifier returns `true` for a safe catalog `cat`, then the configuration has no real
geometric realization. -/
theorem not_hasRealGeom_of_checkLeaf_core {n : ℕ} (hn : 0 < n)
    (eKey : ℕ → ℕ → ℕ) (lineKey : ℕ → ℕ → ℕ → ℕ) (buildAdjPt : ℕ → ℕ)
    (checkIso : CatTree → ℕ → ℕ → ℕ → ℕ → Bool)
    (heKey : ∀ {a}, IsCombConfig n (unpackInc n a) → ∀ l : Fin n,
      eKey a l.1 = eKeySpec (unpackInc n a) l)
    (hlineKey : ∀ {a b}, IsCombConfig n (unpackInc n a) →
      unpackInc n b = (fun l p ↦ unpackInc n a p l) → ∀ l : Fin n,
      lineKey a b l.1 = lineKeySpec (unpackInc n a) l)
    (hbuild : ∀ {a}, IsCombConfig n (unpackInc n a) →
      unpackInc n (buildAdjPt a) = fun l p ↦ unpackInc n a p l)
    (hiso : ∀ {cat a cid isd perm}, IsCombConfig n (unpackInc n a) → CatSafe n cat →
      checkIso cat a cid isd perm = true → ¬ HasRealGeom n (unpackInc n a))
    {cat : CatTree} {adjLn k0 wit : ℕ}
    (hc : IsCombConfig n (unpackInc n adjLn)) (hcat : CatSafe n cat)
    (hminL : ∀ l : Fin n,
      lineKeySpec (unpackInc n adjLn) ⟨0, hn⟩ ≤ lineKeySpec (unpackInc n adjLn) l)
    (hminP : ∀ p : Fin n,
      lineKeySpec (unpackInc n adjLn) ⟨0, hn⟩ ≤
        lineKeySpec (fun l q ↦ unpackInc n adjLn q l) p)
    (hk0 : k0 = lineKeySpec (unpackInc n adjLn) ⟨0, hn⟩)
    (hchk : (if Nat.beq (Nat.land wit 1) 0 then
        let w := Nat.shiftRight wit 1
        if Nat.blt w (2 * n) then
          if Nat.blt w n then
            let ek := eKey adjLn w
            if Nat.blt ek (Nat.shiftRight k0 24) then true
            else Nat.blt (lineKey adjLn (buildAdjPt adjLn) w) k0
          else
            let adjPt := buildAdjPt adjLn
            let p := Nat.sub w n
            let ek := eKey adjPt p
            if Nat.blt ek (Nat.shiftRight k0 24) then true
            else Nat.blt (lineKey adjPt adjLn p) k0
        else false
      else
        let cid := Nat.land (Nat.shiftRight wit 1) 0x7ff
        let isd := Nat.land (Nat.shiftRight wit 12) 1
        let perm := Nat.shiftRight wit 13
        checkIso cat adjLn cid isd perm) = true) :
    ¬ HasRealGeom n (unpackInc n adjLn) := by
  split at hchk
  · dsimp only at hchk
    set w := Nat.shiftRight wit 1
    split at hchk
    · rename_i hw2n
      have hw2n' : w < 2 * n := Nat.blt_eq.mp hw2n
      split at hchk
      · rename_i hwn
        have hwn' : w < n := Nat.blt_eq.mp hwn
        exfalso
        have hle := hminL ⟨w, hwn'⟩
        split at hchk
        · rename_i hek
          have hek' : eKey adjLn w < k0 >>> 24 := Nat.blt_eq.mp hek
          rw [heKey hc ⟨w, hwn'⟩, hk0] at hek'
          exact not_le_of_eKeySpec_lt_shift24 hc hle hek'
        · have hlt : lineKey adjLn (buildAdjPt adjLn) w < k0 := Nat.blt_eq.mp hchk
          rw [hlineKey hc (hbuild hc) ⟨w, hwn'⟩, hk0] at hlt
          omega
      · rename_i hgen
        have hgen' : n ≤ w := by
          have : ¬(w < n) := fun h ↦ hgen (Nat.blt_eq.mpr h)
          omega
        set p := w - n
        have hpn : p < n := by omega
        exfalso
        have hle := hminP ⟨p, hpn⟩
        have hadjPt := hbuild hc
        have hcD : IsCombConfig n (unpackInc n (buildAdjPt adjLn)) := by
          rw [hadjPt]; exact hc.dual
        have hadjLnD : unpackInc n adjLn =
            fun l q ↦ unpackInc n (buildAdjPt adjLn) q l := by rw [hadjPt]
        split at hchk
        · rename_i hek
          have hek' : eKey (buildAdjPt adjLn) p < k0 >>> 24 := Nat.blt_eq.mp hek
          rw [heKey hcD ⟨p, hpn⟩, hadjPt, hk0] at hek'
          exact not_le_of_eKeySpec_lt_shift24 hc.dual hle hek'
        · have hlt : lineKey (buildAdjPt adjLn) adjLn p < k0 := Nat.blt_eq.mp hchk
          rw [hlineKey hcD hadjLnD ⟨p, hpn⟩, hadjPt, hk0] at hlt
          omega
    · cases hchk
  · exact hiso hc hcat hchk

/-- Unconditional soundness of `checkLeaf16`: any `(16_4)` configuration whose line `0`
minimizes `lineKeySpec` over all lines and dual points and that is accepted by `checkLeaf16`
against a safe catalog admits no real geometric realization. -/
theorem not_hasRealGeom_of_checkLeaf16 {cat : CatTree} {adjLn k0 wit : ℕ}
    (hc : IsCombConfig 16 (unpackInc 16 adjLn))
    (hcat : CatSafe 16 cat)
    (hminL : ∀ l : Fin 16,
      lineKeySpec (unpackInc 16 adjLn) ⟨0, by omega⟩ ≤ lineKeySpec (unpackInc 16 adjLn) l)
    (hminP : ∀ p : Fin 16,
      lineKeySpec (unpackInc 16 adjLn) ⟨0, by omega⟩ ≤
        lineKeySpec (fun l q ↦ unpackInc 16 adjLn q l) p)
    (hk0 : k0 = lineKeySpec (unpackInc 16 adjLn) ⟨0, by omega⟩)
    (hchk : checkLeaf16 cat adjLn k0 wit = true) :
    ¬ HasRealGeom 16 (unpackInc 16 adjLn) :=
  not_hasRealGeom_of_checkLeaf_core (by omega) eKey16 lineKey16 buildAdjPt16 checkIso16
    eKey16_eq_spec lineKey16_eq_spec buildAdjPt16_sound not_hasRealGeom_of_checkIso16
    hc hcat hminL hminP hk0 hchk


end LeafVerify

end PaperLib.PointConfiguration
