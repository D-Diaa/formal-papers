module

public import PaperLib.Geometry.Incidence.PointConfiguration.BokowskiScheweLeaf

/-!
# Leaf-Verification Soundness for Bokowski–Schewe `(17_4)` Search

Specializes the general `(n_4)` packed-incidence leaf-verification framework from
`BokowskiScheweLeaf` to `n = 17` (where every line has `17 - 13 = 4` disjoint lines).

Provides:
* Generic `n`-bit packed transposition loop (`buildAdjPtLoopN`, `buildAdjPtLoopN_sound`) and
  general `(n_4)` disjoint-line list characterization (`disjList_config_spec`).
* Executable `n = 17` bitmask routines (`getLine17`, `findDisj17`, `eKey17`, `lineKey17`,
  `addLineToPt17`, `buildAdjPt17Loop`, `buildAdjPt17`, `checkLeaf17`) tailored to the packed
  witness bit-layout.
* Equivalence proofs (`buildAdjPt17_sound`, `findDisj17_spec`, `eKey17_eq_spec`,
  `lineKey17_eq_spec`) and leaf-verification soundness (`not_hasRealGeom_of_checkLeaf17`)
  under combinatorial `(17_4)` validity, catalog safety, and line/point `lineKeySpec` minimality.
-/

public section

namespace PaperLib.PointConfiguration

section Leaf17

/-- Fast 17-bit packed line lookup (`getLineMask 17`). -/
@[expose] def getLine17 (adj l : ℕ) : ℕ :=
  Nat.land (Nat.shiftRight adj (Nat.mul l 17)) 0x1ffff

/-- Collect the `4` lines disjoint from line mask `lm` in a packed `(17_4)` table. -/
@[expose] def findDisj17 (adjLn lm : ℕ) :
    ℕ → ℕ → ℕ → ℕ → ℕ → ℕ × ℕ × ℕ × ℕ
  | 0, d0, d1, d2, d3 => (d0, d1, d2, d3)
  | k + 1, d0, d1, d2, d3 =>
    let m := getLine17 adjLn k
    if Nat.beq (Nat.land m lm) 0 then findDisj17 adjLn lm k m d0 d1 d2
    else findDisj17 adjLn lm k d0 d1 d2 d3

/-- Compute the `E`-line intersection invariant for line `l` in a `(17_4)` table. -/
@[expose] def eKey17 (adjLn l : ℕ) : ℕ :=
  let lm := getLine17 adjLn l
  let (d0, d1, d2, d3) := findDisj17 adjLn lm 17 0 0 0 0
  let a01 := Nat.land d0 d1; let a02 := Nat.land d0 d2; let a03 := Nat.land d0 d3
  let a12 := Nat.land d1 d2; let a13 := Nat.land d1 d3; let a23 := Nat.land d2 d3
  let m4 := Nat.land a01 a23
  let m34 := Nat.lor (Nat.land a01 d2)
    (Nat.lor (Nat.land a01 d3) (Nat.lor (Nat.land a02 d3) (Nat.land a12 d3)))
  let c4 := popcount17 m4
  let c3 := popcount17 (Nat.xor m34 m4)
  let i01 := if Nat.beq a01 0 then 0 else 1
  let i02 := if Nat.beq a02 0 then 0 else 1
  let i03 := if Nat.beq a03 0 then 0 else 1
  let i12 := if Nat.beq a12 0 then 0 else 1
  let i13 := if Nat.beq a13 0 then 0 else 1
  let i23 := if Nat.beq a23 0 then 0 else 1
  let eint := Nat.add (Nat.add (Nat.add i01 i02) (Nat.add i03 i12)) (Nat.add i13 i23)
  let (e0, e1, e2, e3) := sort4
    (Nat.add i01 (Nat.add i02 i03))
    (Nat.add i01 (Nat.add i12 i13))
    (Nat.add i02 (Nat.add i12 i23))
    (Nat.add i03 (Nat.add i13 i23))
  let key := Nat.add (Nat.shiftLeft eint 4) (Nat.sub 15 c4)
  let key := Nat.add (Nat.shiftLeft key 4) (Nat.sub 15 c3)
  let key := Nat.add (Nat.shiftLeft key 3) e0
  let key := Nat.add (Nat.shiftLeft key 3) e1
  let key := Nat.add (Nat.shiftLeft key 3) e2
  Nat.add (Nat.shiftLeft key 3) e3

/-- Compute the full isomorphism-invariant key of line `l` in a `(17_4)` table. -/
@[expose] def lineKey17 (adjLn adjPt l : ℕ) : ℕ :=
  let lm := getLine17 adjLn l
  let p0 := ctz17 lm; let lm1 := Nat.xor lm (Nat.shiftLeft 1 p0)
  let p1 := ctz17 lm1; let lm2 := Nat.xor lm1 (Nat.shiftLeft 1 p1)
  let p2 := ctz17 lm2; let p3 := ctz17 (Nat.xor lm2 (Nat.shiftLeft 1 p2))
  let fmask (p : ℕ) : ℕ :=
    let pm := Nat.xor (getLine17 adjPt p) (Nat.shiftLeft 1 l)
    let l0 := ctz17 pm; let pm1 := Nat.xor pm (Nat.shiftLeft 1 l0)
    let l1 := ctz17 pm1; let l2 := ctz17 (Nat.xor pm1 (Nat.shiftLeft 1 l1))
    Nat.xor (Nat.lor (getLine17 adjLn l0)
      (Nat.lor (getLine17 adjLn l1) (getLine17 adjLn l2))) (Nat.shiftLeft 1 p)
  let fm0 := fmask p0; let fm1 := fmask p1; let fm2 := fmask p2; let fm3 := fmask p3
  let (k0, k1, k2, k3, k4, k5) := sort6
    (popcount17 (Nat.land fm0 fm1)) (popcount17 (Nat.land fm0 fm2))
    (popcount17 (Nat.land fm0 fm3)) (popcount17 (Nat.land fm1 fm2))
    (popcount17 (Nat.land fm1 fm3)) (popcount17 (Nat.land fm2 fm3))
  let key := eKey17 adjLn l
  let key := Nat.add (Nat.shiftLeft key 4) k0
  let key := Nat.add (Nat.shiftLeft key 4) k1
  let key := Nat.add (Nat.shiftLeft key 4) k2
  let key := Nat.add (Nat.shiftLeft key 4) k3
  let key := Nat.add (Nat.shiftLeft key 4) k4
  Nat.add (Nat.shiftLeft key 4) k5

/-- Insert line `l` into the packed point-adjacency table for its `4` points (`n = 17`). -/
@[expose] def addLineToPt17 (adjPt l mask : ℕ) : ℕ :=
  let p0 := ctz17 mask; let m1 := Nat.xor mask (Nat.shiftLeft 1 p0)
  let p1 := ctz17 m1; let m2 := Nat.xor m1 (Nat.shiftLeft 1 p1)
  let p2 := ctz17 m2; let p3 := ctz17 (Nat.xor m2 (Nat.shiftLeft 1 p2))
  let lb := Nat.shiftLeft 1 l
  let a := Nat.lor adjPt (Nat.shiftLeft lb (Nat.mul p0 17))
  let a := Nat.lor a (Nat.shiftLeft lb (Nat.mul p1 17))
  let a := Nat.lor a (Nat.shiftLeft lb (Nat.mul p2 17))
  Nat.lor a (Nat.shiftLeft lb (Nat.mul p3 17))

/-- Accumulator loop building the packed point-adjacency table for `(17_4)`. -/
@[expose] def buildAdjPt17Loop (adjLn : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, acc => acc
  | k + 1, l, acc => buildAdjPt17Loop adjLn k (Nat.add l 1)
      (addLineToPt17 acc l (getLine17 adjLn l))

/-- Build the packed point-adjacency table from packed line masks (`n = 17`). -/
@[expose] def buildAdjPt17 (adjLn : ℕ) : ℕ :=
  buildAdjPt17Loop adjLn 17 0 0

/-- Generic accumulator loop applying a per-line update `step acc l` for `k` consecutive lines
starting at `l₀`. -/
@[expose] def buildAdjPtLoopN (step : ℕ → ℕ → ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, acc => acc
  | k + 1, l, acc => buildAdjPtLoopN step k (l + 1) (step acc l)

/-- Soundness of `buildAdjPtLoopN` for an `n`-bit packed incidence table: if `step acc l` sets bit
`n * p + l` whenever point `p` is incident to line `l` while preserving all existing bits, then
iterating `step` over `l = 0, ..., n - 1` from `0` yields the transposed incidence relation. -/
theorem buildAdjPtLoopN_sound {n adjLn : ℕ} {step : ℕ → ℕ → ℕ}
    (hstep : ∀ (acc l : ℕ) (hl : l < n) (p j : Fin n),
      (step acc l).testBit (n * p.1 + j.1) =
        (acc.testBit (n * p.1 + j.1) ||
          (decide (j.1 = l) && unpackInc n adjLn p ⟨l, hl⟩))) :
    unpackInc n (buildAdjPtLoopN step n 0 0) = fun l p ↦ unpackInc n adjLn p l := by
  have hloop : ∀ (k l₀ acc : ℕ), l₀ + k = n →
      (∀ p j : Fin n, acc.testBit (n * p.1 + j.1) =
        (decide (j.1 < l₀) && unpackInc n adjLn p j)) →
      ∀ p j : Fin n, (buildAdjPtLoopN step k l₀ acc).testBit (n * p.1 + j.1) =
        unpackInc n adjLn p j := by
    intro k; induction k with
    | zero =>
      intro l₀ acc hlk hacc p j
      unfold buildAdjPtLoopN; rw [hacc p j, show l₀ = n by omega, decide_eq_true j.2]; simp
    | succ k ih =>
      intro l₀ acc hlk hacc p j
      unfold buildAdjPtLoopN; refine ih (l₀ + 1) _ (by omega) (fun q r ↦ ?_) p j
      rw [hstep acc l₀ (by omega) q r, hacc q r]
      by_cases hr : r.1 = l₀
      · rw [show r = ⟨l₀, by omega⟩ from Fin.ext hr]; simp
      · simp [hr, show (r.1 < l₀ + 1) ↔ (r.1 < l₀) by omega]
  funext l p; simp only [unpackInc_def]
  exact hloop n 0 0 (Nat.zero_add n) (fun _ _ ↦ by simp) p l

/-- `getLine17` agrees with the generic `n = 17` line-mask extractor `getLineMask 17`. -/
@[simp] lemma getLine17_eq (adj l : ℕ) : getLine17 adj l = getLineMask 17 adj l := by
  unfold getLine17; rw [getLineMask_def]
  change (adj >>> (l * 17)) &&& 0x1ffff = (adj >>> (17 * l)) &&& ((1 <<< 17) - 1)
  have h1 : l * 17 = 17 * l := by ring
  have h2 : (1 <<< 17) - 1 = 0x1ffff := by decide
  rw [h1, h2]

/-- Bit `p < 17` of `getLine17 adj l` equals bit `17 * l + p` of the packed table `adj`. -/
lemma testBit_getLine17 {adj l p : ℕ} (hp : p < 17) :
    (getLine17 adj l).testBit p = adj.testBit (17 * l + p) := by
  rw [getLine17_eq, testBit_getLineMask hp]

/-- Every mask returned by `getLine17` fits in `17` bits. -/
lemma getLine17_lt (adj l : ℕ) : getLine17 adj l < 2 ^ 17 := by
  rw [getLine17_eq]; exact getLineMask_lt 17 adj l

/-- For any combinatorial `(17_4)` configuration packed in `adjLn`, `buildAdjPt17 adjLn` encodes
its dual (transposed) incidence relation `fun l p ↦ unpackInc 17 adjLn p l`. -/
theorem buildAdjPt17_sound {adjLn : ℕ} (hc : IsCombConfig 17 (unpackInc 17 adjLn)) :
    unpackInc 17 (buildAdjPt17 adjLn) = fun l p ↦ unpackInc 17 adjLn p l := by
  have hadd : ∀ (acc l : ℕ) (hl : l < 17) (p j : Fin 17),
      (addLineToPt17 acc l (getLine17 adjLn l)).testBit (17 * p.1 + j.1) =
        (acc.testBit (17 * p.1 + j.1) ||
          (decide (j.1 = l) && unpackInc 17 adjLn p ⟨l, hl⟩)) := by
    intro acc l hl p j
    have hcard : (Finset.univ.filter fun q : Fin 17 ↦
        (getLine17 adjLn l).testBit q.1).card = 4 := by
      convert hc.card_pts ⟨l, hl⟩ using 2
      congr 1; funext q; exact congrArg (· = true) (testBit_getLine17 q.2)
    have hcore := addLineToPt_testBit_core ctz17 ctz17_spec acc hl (getLine17_lt adjLn l) hcard p j
    have hmul : ∀ x : ℕ, Nat.mul x 17 = 17 * x := fun x ↦ Nat.mul_comm x 17
    have heq_add : addLineToPt17 acc l (getLine17 adjLn l) =
        let m := getLine17 adjLn l; let p0 := ctz17 m; let m1 := m ^^^ (1 <<< p0)
        let p1 := ctz17 m1; let m2 := m1 ^^^ (1 <<< p1)
        let p2 := ctz17 m2; let p3 := ctz17 (m2 ^^^ (1 <<< p2)); let lb := 1 <<< l
        (((acc ||| (lb <<< (17 * p0))) ||| (lb <<< (17 * p1))) |||
          (lb <<< (17 * p2))) ||| (lb <<< (17 * p3)) := by
      unfold addLineToPt17; simp only [hmul]; rfl
    rw [heq_add, hcore, testBit_getLine17 p.2]; rfl
  have hloop_eq : ∀ k l₀ acc,
      buildAdjPt17Loop adjLn k l₀ acc =
        buildAdjPtLoopN (fun a l ↦ addLineToPt17 a l (getLine17 adjLn l)) k l₀ acc := by
    intro k; induction k with
    | zero => intro _ _; rfl
    | succ k ih => intro l₀ acc; exact ih (l₀ + 1) _
  unfold buildAdjPt17
  rw [hloop_eq]
  exact buildAdjPtLoopN_sound hadd

private def take4 : List ℕ → ℕ × ℕ × ℕ × ℕ
  | a :: b :: c :: d :: _ => (a, b, c, d)
  | _ => (0, 0, 0, 0)

/-- For any combinatorial `(n_4)` configuration packed in `adjLn` and any line `l : Fin n`,
`disjList n adjLn (getLineMask n adjLn l.1) n` is a strictly increasing list of length `n - 13`
consisting of all indices `< n` whose corresponding lines are disjoint from `l`. -/
theorem disjList_config_spec {n adjLn : ℕ} (hc : IsCombConfig n (unpackInc n adjLn)) (l : Fin n) :
    (disjList n adjLn (getLineMask n adjLn l.1) n).length = n - 13 ∧
      (disjList n adjLn (getLineMask n adjLn l.1) n).Pairwise (· < ·) ∧
      (∀ x ∈ disjList n adjLn (getLineMask n adjLn l.1) n, x < n) ∧
      ∀ l₂ : Fin n, l₂.1 ∈ disjList n adjLn (getLineMask n adjLn l.1) n ↔
        (l₂ ≠ l ∧ ∀ p : Fin n,
          ¬(unpackInc n adjLn p l = true ∧ unpackInc n adjLn p l₂ = true)) := by
  obtain ⟨h1, h2, hpw⟩ := disjList_spec n adjLn (getLineMask n adjLn l.1) n
  refine ⟨by have := disjList_length hc l; omega, hpw, fun x hx ↦ (h1 x hx).1, fun l₂ ↦ ?_⟩
  rw [← land_getLine_eq_zero_iff hc l l₂]
  exact ⟨fun hm ↦ (h1 l₂.1 hm).2, fun hz ↦ h2 l₂.1 l₂.2 hz⟩

/-- In a combinatorial `(17_4)` configuration packed in `adjLn`, `findDisj17` returns the packed
masks of the `4` lines disjoint from `l` in strictly increasing index order. -/
lemma findDisj17_spec {adjLn : ℕ} (hc : IsCombConfig 17 (unpackInc 17 adjLn)) (l : Fin 17) :
    ∃ j0 j1 j2 j3 : Fin 17, j0 < j1 ∧ j1 < j2 ∧ j2 < j3 ∧
      (Finset.univ.filter fun l₂ : Fin 17 ↦
        l₂ ≠ l ∧ ∀ p : Fin 17,
          ¬(unpackInc 17 adjLn p l = true ∧ unpackInc 17 adjLn p l₂ = true)) =
        {j0, j1, j2, j3} ∧
      findDisj17 adjLn (getLine17 adjLn l.1) 17 0 0 0 0 =
        (getLine17 adjLn j0.1, getLine17 adjLn j1.1,
          getLine17 adjLn j2.1, getLine17 adjLn j3.1) := by
  set lm := getLine17 adjLn l.1
  have hlm : lm = getLineMask 17 adjLn l.1 := getLine17_eq adjLn l.1
  have hgo : ∀ k (a b c d : ℕ) (rest : List ℕ),
      findDisj17 adjLn lm k a b c d =
        take4 ((disjList 17 adjLn lm k).map (getLine17 adjLn) ++ a :: b :: c :: d :: rest) := by
    intro k
    induction k with
    | zero => intro a b c d rest; rfl
    | succ k ih =>
      intro a b c d rest
      unfold findDisj17
      rw [disjList_succ]
      dsimp only
      have h17 : getLine17 adjLn k = getLineMask 17 adjLn k := getLine17_eq adjLn k
      by_cases htest : (getLine17 adjLn k &&& lm) = 0
      · have h1 : Nat.beq (Nat.land (getLine17 adjLn k) lm) 0 = true :=
          beq_iff_eq.mpr htest
        have h2 : ((getLineMask 17 adjLn k &&& lm) == 0) = true := by rw [← h17]; exact h1
        simp only [h1, h2, ↓reduceIte, List.map_append, List.map_singleton, List.append_assoc,
          List.singleton_append]
        exact ih (getLine17 adjLn k) a b c (d :: rest)
      · have h1 : Nat.beq (Nat.land (getLine17 adjLn k) lm) 0 = false :=
          beq_false_of_ne htest
        have h2 : ((getLineMask 17 adjLn k &&& lm) == 0) = false := by rw [← h17]; exact h1
        simp only [h1, h2, Bool.false_eq_true, ↓reduceIte]
        exact ih a b c d rest
  obtain ⟨hlen, hpw, hlt, hmem⟩ := disjList_config_spec hc l
  rw [← hlm] at hlen hpw hlt hmem
  rcases hlist : disjList 17 adjLn lm 17 with
    _ | ⟨a0, _ | ⟨a1, _ | ⟨a2, _ | ⟨a3, _ | _⟩⟩⟩⟩ <;>
    simp only [hlist, List.length_nil, List.length_cons] at hlen <;> try omega
  rw [hlist] at hpw hlt hmem
  have ha0 : a0 < 17 := hlt a0 (by simp)
  have ha1 : a1 < 17 := hlt a1 (by simp)
  have ha2 : a2 < 17 := hlt a2 (by simp)
  have ha3 : a3 < 17 := hlt a3 (by simp)
  simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
    forall_eq_or_imp, forall_eq, List.Pairwise.nil, and_true] at hpw
  refine ⟨⟨a0, ha0⟩, ⟨a1, ha1⟩, ⟨a2, ha2⟩, ⟨a3, ha3⟩,
    hpw.1.1, hpw.2.1.1, hpw.2.2.1, ?_, ?_⟩
  · ext l₂
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton, Fin.ext_iff]
    rw [← hmem l₂]
    simp only [List.mem_cons, List.not_mem_nil, or_false]
  · rw [hgo 17 0 0 0 0 [], hlist]; rfl

/-- For any combinatorial `(17_4)` configuration packed in `adjLn` and any line `l : Fin 17`,
the executable bitmask invariant `eKey17 adjLn l.1` equals the specification `eKeySpec`. -/
theorem eKey17_eq_spec {adjLn : ℕ} (hc : IsCombConfig 17 (unpackInc 17 adjLn)) (l : Fin 17) :
    eKey17 adjLn l.1 = eKeySpec (unpackInc 17 adjLn) l := by
  obtain ⟨j0, j1, j2, j3, h01, h12, h23, hD, hfind⟩ := findDisj17_spec hc l
  have h02 : j0 < j2 := lt_trans h01 h12
  have h03 : j0 < j3 := lt_trans h02 h23
  have h13 : j1 < j3 := lt_trans h12 h23
  have hn01 : j0 ≠ j1 := ne_of_lt h01; have hn02 : j0 ≠ j2 := ne_of_lt h02
  have hn03 : j0 ≠ j3 := ne_of_lt h03; have hn12 : j1 ≠ j2 := ne_of_lt h12
  have hn13 : j1 ≠ j3 := ne_of_lt h13; have hn23 : j2 ≠ j3 := ne_of_lt h23
  set inc := unpackInc 17 adjLn
  set rest := Finset.univ.filter fun p : Fin 17 ↦ inc p l = false
  have hmemD : ∀ j ∈ ({j0, j1, j2, j3} : Finset (Fin 17)),
      ∀ p : Fin 17, ¬(inc p l = true ∧ inc p j = true) := by
    intro j hj; rw [← hD] at hj; exact (Finset.mem_filter.mp hj).2.2
  have hd0 := hmemD j0 (by simp); have hd1 := hmemD j1 (by simp)
  have hd2 := hmemD j2 (by simp); have hd3 := hmemD j3 (by simp)
  unfold eKey17; rw [eKeySpec_def]
  dsimp only
  rw [hfind]
  dsimp only
  simp only [hD]
  set d0 := getLine17 adjLn j0.1; set d1 := getLine17 adjLn j1.1
  set d2 := getLine17 adjLn j2.1; set d3 := getLine17 adjLn j3.1
  have hd0m : d0 = getLineMask 17 adjLn j0.1 := getLine17_eq adjLn j0.1
  have hd1m : d1 = getLineMask 17 adjLn j1.1 := getLine17_eq adjLn j1.1
  have hd2m : d2 = getLineMask 17 adjLn j2.1 := getLine17_eq adjLn j2.1
  have hd3m : d3 = getLineMask 17 adjLn j3.1 := getLine17_eq adjLn j3.1
  have hdeg : ∀ p : Fin 17,
      (({j0, j1, j2, j3} : Finset (Fin 17)).filter fun l₂ ↦ inc p l₂ = true).card =
        (if inc p j0 then 1 else 0) + (if inc p j1 then 1 else 0) +
        (if inc p j2 then 1 else 0) + (if inc p j3 then 1 else 0) :=
    deg_card4 inc hn01 hn02 hn03 hn12 hn13 hn23
  set a01 := Nat.land d0 d1; set a02 := Nat.land d0 d2; set a03 := Nat.land d0 d3
  set a12 := Nat.land d1 d2; set a13 := Nat.land d1 d3; set a23 := Nat.land d2 d3
  set m4 := Nat.land a01 a23
  set m34 := Nat.lor (Nat.land a01 d2)
    (Nat.lor (Nat.land a01 d3) (Nat.lor (Nat.land a02 d3) (Nat.land a12 d3)))
  have hc4 : popcount17 m4 =
      (rest.filter fun p ↦
        (({j0, j1, j2, j3} : Finset (Fin 17)).filter
          fun l₂ ↦ inc p l₂ = true).card = 4).card := by
    rw [popcount17_eq_card]
    congr 1; ext p
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, rest, hdeg p]
    change ((d0 &&& d1) &&& (d2 &&& d3)).testBit p.1 = true ↔ _
    simp only [d0, d1, d2, d3, Nat.testBit_and, testBit_getLine17 p.2]
    change ((inc p j0 && inc p j1) && (inc p j2 && inc p j3)) = true ↔ _
    rw [bool4_deg4_iff, decide_eq_true_eq]
    constructor
    · intro h
      have h0 : inc p j0 = true := by
        cases hx : inc p j0 <;> cases h1 : inc p j1 <;> cases h2 : inc p j2 <;>
          cases h3 : inc p j3 <;> simp [hx, h1, h2, h3] at h ⊢
      have hpl : inc p l = false := by
        cases hx : inc p l
        · rfl
        · exact absurd ⟨hx, h0⟩ (hd0 p)
      exact ⟨hpl, h⟩
    · exact And.right
  have hc3 : popcount17 (Nat.xor m34 m4) =
      (rest.filter fun p ↦
        (({j0, j1, j2, j3} : Finset (Fin 17)).filter
          fun l₂ ↦ inc p l₂ = true).card = 3).card := by
    rw [popcount17_eq_card]
    congr 1; ext p
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, rest, hdeg p]
    change ((((d0 &&& d1) &&& d2) ||| (((d0 &&& d1) &&& d3) |||
      (((d0 &&& d2) &&& d3) ||| ((d1 &&& d2) &&& d3)))) ^^^ ((d0 &&& d1) &&& (d2 &&& d3))).testBit
      p.1 = true ↔ _
    simp only [d0, d1, d2, d3, Nat.testBit_xor, Nat.testBit_or, Nat.testBit_and,
      testBit_getLine17 p.2]
    change ((((inc p j0 && inc p j1) && inc p j2) || (((inc p j0 && inc p j1) && inc p j3) ||
      (((inc p j0 && inc p j2) && inc p j3) || ((inc p j1 && inc p j2) && inc p j3)))) ^^
      ((inc p j0 && inc p j1) && (inc p j2 && inc p j3))) = true ↔ _
    have hassoc : ∀ x y z w : Bool, (x || (y || (z || w))) = (((x || y) || z) || w) := by
      intro x y z w; cases x <;> cases y <;> cases z <;> cases w <;> decide
    rw [hassoc, bool4_deg3_iff, decide_eq_true_eq]
    constructor
    · intro h
      have hpl : inc p l = false := by
        cases hx : inc p l
        · rfl
        · exfalso
          cases h0 : inc p j0
          · cases h1 : inc p j1
            · cases h2 : inc p j2 <;> cases h3 : inc p j3 <;> simp [h0, h1, h2, h3] at h
            · exact hd1 p ⟨hx, h1⟩
          · exact hd0 p ⟨hx, h0⟩
      exact ⟨hpl, h⟩
    · exact And.right
  set i01 := if Nat.beq a01 0 then 0 else 1; set i02 := if Nat.beq a02 0 then 0 else 1
  set i03 := if Nat.beq a03 0 then 0 else 1; set i12 := if Nat.beq a12 0 then 0 else 1
  set i13 := if Nat.beq a13 0 then 0 else 1; set i23 := if Nat.beq a23 0 then 0 else 1
  have heint : Nat.add (Nat.add (Nat.add i01 i02) (Nat.add i03 i12)) (Nat.add i13 i23) =
      (rest.filter fun p ↦
        (({j0, j1, j2, j3} : Finset (Fin 17)).filter
          fun l₂ ↦ inc p l₂ = true).card = 2).card +
      3 * (rest.filter fun p ↦
        (({j0, j1, j2, j3} : Finset (Fin 17)).filter
          fun l₂ ↦ inc p l₂ = true).card = 3).card +
      6 * (rest.filter fun p ↦
        (({j0, j1, j2, j3} : Finset (Fin 17)).filter
          fun l₂ ↦ inc p l₂ = true).card = 4).card := by
    have s01 : i01 = ∑ p ∈ rest, if inc p j0 = true ∧ inc p j1 = true then 1 else 0 := by
      simpa only [i01, a01, hd0m, hd1m] using pair_ind_eq_sum hc hn01 hd0
    have s02 : i02 = ∑ p ∈ rest, if inc p j0 = true ∧ inc p j2 = true then 1 else 0 := by
      simpa only [i02, a02, hd0m, hd2m] using pair_ind_eq_sum hc hn02 hd0
    have s03 : i03 = ∑ p ∈ rest, if inc p j0 = true ∧ inc p j3 = true then 1 else 0 := by
      simpa only [i03, a03, hd0m, hd3m] using pair_ind_eq_sum hc hn03 hd0
    have s12 : i12 = ∑ p ∈ rest, if inc p j1 = true ∧ inc p j2 = true then 1 else 0 := by
      simpa only [i12, a12, hd1m, hd2m] using pair_ind_eq_sum hc hn12 hd1
    have s13 : i13 = ∑ p ∈ rest, if inc p j1 = true ∧ inc p j3 = true then 1 else 0 := by
      simpa only [i13, a13, hd1m, hd3m] using pair_ind_eq_sum hc hn13 hd1
    have s23 : i23 = ∑ p ∈ rest, if inc p j2 = true ∧ inc p j3 = true then 1 else 0 := by
      simpa only [i23, a23, hd2m, hd3m] using pair_ind_eq_sum hc hn23 hd2
    change ((i01 + i02) + (i03 + i12)) + (i13 + i23) = _
    rw [s01, s02, s03, s12, s13, s23]
    simp only [← Finset.sum_add_distrib]
    have hcongr : ∀ p ∈ rest,
        (((if inc p j0 = true ∧ inc p j1 = true then 1 else 0) +
          (if inc p j0 = true ∧ inc p j2 = true then 1 else 0)) +
         ((if inc p j0 = true ∧ inc p j3 = true then 1 else 0) +
          (if inc p j1 = true ∧ inc p j2 = true then 1 else 0))) +
        ((if inc p j1 = true ∧ inc p j3 = true then 1 else 0) +
         (if inc p j2 = true ∧ inc p j3 = true then 1 else 0)) =
        (if (({j0, j1, j2, j3} : Finset (Fin 17)).filter fun l₂ ↦ inc p l₂ = true).card = 2
          then 1 else 0) +
        3 * (if (({j0, j1, j2, j3} : Finset (Fin 17)).filter
          fun l₂ ↦ inc p l₂ = true).card = 3 then 1 else 0) +
        6 * (if (({j0, j1, j2, j3} : Finset (Fin 17)).filter
          fun l₂ ↦ inc p l₂ = true).card = 4 then 1 else 0) := fun p _ ↦ by
      rw [hdeg p]; exact bool4_pairs_eq (inc p j0) (inc p j1) (inc p j2) (inc p j3)
    rw [Finset.sum_congr rfl hcongr, Finset.sum_add_distrib, Finset.sum_add_distrib,
      ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.card_filter, ← Finset.card_filter,
      ← Finset.card_filter]
  have hpair_iff : ∀ (a b : Fin 17),
      (if Nat.beq (Nat.land (getLine17 adjLn a.1) (getLine17 adjLn b.1)) 0 then 0 else 1) =
      (if ∃ p : Fin 17, inc p a = true ∧ inc p b = true then 1 else 0) := fun a b ↦ by
    simpa only [getLine17_eq] using pair_ind_eq_exists (n := 17) (adjLn := adjLn) a b
  have hdeg_ex : ∀ (a b c d : Fin 17),
      a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
      (({a, b, c, d} : Finset (Fin 17)).filter fun l₂ ↦ l₂ ≠ a ∧
        ∃ p : Fin 17, inc p a = true ∧ inc p l₂ = true).card =
      (if ∃ p : Fin 17, inc p a = true ∧ inc p b = true then 1 else 0) +
      ((if ∃ p : Fin 17, inc p a = true ∧ inc p c = true then 1 else 0) +
       (if ∃ p : Fin 17, inc p a = true ∧ inc p d = true then 1 else 0)) := by
    intro a b c d hab hac had hbc hbd hcd
    rw [Finset.card_filter, Finset.sum_insert (by simp [hab, hac, had]),
      Finset.sum_insert (by simp [hbc, hbd]), Finset.sum_insert (by simp [hcd]),
      Finset.sum_singleton]
    simp [hab.symm, hac.symm, had.symm]
  have hcomm_ex : ∀ a b : Fin 17,
      (∃ p : Fin 17, inc p a = true ∧ inc p b = true) ↔
      (∃ p : Fin 17, inc p b = true ∧ inc p a = true) := fun a b ↦ by
    exact ⟨fun ⟨p, h1, h2⟩ ↦ ⟨p, h2, h1⟩, fun ⟨p, h1, h2⟩ ↦ ⟨p, h2, h1⟩⟩
  have hms : (({j0, j1, j2, j3} : Finset (Fin 17)).val.map fun l₁ ↦
      (({j0, j1, j2, j3} : Finset (Fin 17)).filter fun l₂ ↦ l₂ ≠ l₁ ∧
        ∃ p : Fin 17, inc p l₁ = true ∧ inc p l₂ = true).card) =
      Multiset.ofList [Nat.add i01 (Nat.add i02 i03), Nat.add i01 (Nat.add i12 i13),
        Nat.add i02 (Nat.add i12 i23), Nat.add i03 (Nat.add i13 i23)] := by
    have hv : ({j0, j1, j2, j3} : Finset (Fin 17)).val = Multiset.ofList [j0, j1, j2, j3] := by
      rw [Finset.insert_val_of_notMem (by simp [hn01, hn02, hn03]),
        Finset.insert_val_of_notMem (by simp [hn12, hn13]),
        Finset.insert_val_of_notMem (by simp [hn23]), Finset.singleton_val]
      rfl
    rw [hv, Multiset.map_coe, List.map_cons, List.map_cons, List.map_cons, List.map_singleton]
    congr 1; congr 1
    · rw [hdeg_ex j0 j1 j2 j3 hn01 hn02 hn03 hn12 hn13 hn23,
        ← hpair_iff j0 j1, ← hpair_iff j0 j2, ← hpair_iff j0 j3]; rfl
    · congr 1
      · have hset : ({j0, j1, j2, j3} : Finset (Fin 17)) = {j1, j0, j2, j3} := by
          ext x; simp; tauto
        rw [hset, hdeg_ex j1 j0 j2 j3 hn01.symm hn12 hn13 hn02 hn03 hn23]
        simp only [hcomm_ex j1 j0, ← hpair_iff j0 j1, ← hpair_iff j1 j2,
          ← hpair_iff j1 j3]; rfl
      · congr 1
        · have hset : ({j0, j1, j2, j3} : Finset (Fin 17)) = {j2, j0, j1, j3} := by
            ext x; simp; tauto
          rw [hset, hdeg_ex j2 j0 j1 j3 hn02.symm hn12.symm hn23 hn01 hn03 hn13]
          simp only [hcomm_ex j2 j0, hcomm_ex j2 j1, ← hpair_iff j0 j2, ← hpair_iff j1 j2,
            ← hpair_iff j2 j3]; rfl
        · congr 1
          have hset : ({j0, j1, j2, j3} : Finset (Fin 17)) = {j3, j0, j1, j2} := by
            ext x; simp; tauto
          rw [hset, hdeg_ex j3 j0 j1 j2 hn03.symm hn13.symm hn23.symm hn01 hn02 hn12]
          simp only [hcomm_ex j3 j0, hcomm_ex j3 j1, hcomm_ex j3 j2, ← hpair_iff j0 j3,
            ← hpair_iff j1 j3, ← hpair_iff j2 j3]; rfl
  have hsort := sort4_eq_sort
    (Nat.add i01 (Nat.add i02 i03)) (Nat.add i01 (Nat.add i12 i13))
    (Nat.add i02 (Nat.add i12 i23)) (Nat.add i03 (Nat.add i13 i23))
  rcases hs : sort4
    (Nat.add i01 (Nat.add i02 i03)) (Nat.add i01 (Nat.add i12 i13))
    (Nat.add i02 (Nat.add i12 i23)) (Nat.add i03 (Nat.add i13 i23)) with ⟨e0, e1, e2, e3⟩
  rw [hs] at hsort
  dsimp only at hsort
  rw [hms, ← hsort, ← heint, ← hc4, ← hc3]
  simp only [List.foldl_cons, List.foldl_nil]
  change ((((((((((Nat.add (Nat.add (Nat.add i01 i02) (Nat.add i03 i12)) (Nat.add i13 i23)) <<< 4)
    + (15 - popcount17 m4)) <<< 4) + (15 - popcount17 (Nat.xor m34 m4))) <<< 3) + e0) <<< 3)
    + e1) <<< 3 + e2) <<< 3 + e3 = _
  simp only [Nat.shiftLeft_eq]

/-- For any combinatorial `(17_4)` configuration packed in `adjLn` and its transposed table `adjPt`,
the executable bitmask key `lineKey17 adjLn adjPt l.1` equals `lineKeySpec`. -/
theorem lineKey17_eq_spec {adjLn adjPt : ℕ}
    (hc : IsCombConfig 17 (unpackInc 17 adjLn))
    (hadjPt : unpackInc 17 adjPt = fun l p ↦ unpackInc 17 adjLn p l)
    (l : Fin 17) :
    lineKey17 adjLn adjPt l.1 = lineKeySpec (unpackInc 17 adjLn) l := by
  have hcore := lineKey_core_eq ctz17 popcount17 ctz17_spec
    (fun {m} _ ↦ popcount17_eq_card m) hc hadjPt l (eKey17 adjLn l.1) (eKey17_eq_spec hc l)
  rw [← hcore]
  unfold lineKey17
  simp only [getLine17_eq]
  rfl

/-- Executable leaf verifier for `(17_4)` backtrack search.
* When bit `0` of `wit` is `0`, `w = wit >>> 1 < 34` witnesses non-minimality against `k0`:
  `w < 17` checks line `w` of `adjLn`, and `17 ≤ w < 34` checks line `w - 17` of the dual table
  `buildAdjPt17 adjLn`, fast-rejecting if `eKey17 < k0 >>> 24` and otherwise comparing `lineKey17`
  against `k0`.
* When bit `0` of `wit` is `1`, `wit` encodes an 11-bit catalog ID `(wit >>> 1) &&& 0x7ff`,
  a duality bit `(wit >>> 12) &&& 1`, and a permutation `wit >>> 13`, checked via `checkIso17`. -/
@[expose] def checkLeaf17 (cat : CatTree) (adjLn k0 wit : ℕ) : Bool :=
  if Nat.beq (Nat.land wit 1) 0 then
    let w := Nat.shiftRight wit 1
    if Nat.blt w 34 then
      if Nat.blt w 17 then
        let ek := eKey17 adjLn w
        if Nat.blt ek (Nat.shiftRight k0 24) then true
        else Nat.blt (lineKey17 adjLn (buildAdjPt17 adjLn) w) k0
      else
        let adjPt := buildAdjPt17 adjLn
        let p := Nat.sub w 17
        let ek := eKey17 adjPt p
        if Nat.blt ek (Nat.shiftRight k0 24) then true
        else Nat.blt (lineKey17 adjPt adjLn p) k0
    else false
  else
    let cid := Nat.land (Nat.shiftRight wit 1) 0x7ff
    let isd := Nat.land (Nat.shiftRight wit 12) 1
    let perm := Nat.shiftRight wit 13
    checkIso17 cat adjLn cid isd perm

/-- Soundness of the `(17_4)` leaf verifier `checkLeaf17`: if `adjLn` encodes a combinatorial
`(17_4)` configuration, `cat` is a safe catalog of non-realizable `(17_4)` configurations
(`CatSafe 17 cat`), line `0` attains the minimum `lineKeySpec` value `k0` across all `17` lines
and all `17` dual lines (points), and `checkLeaf17 cat adjLn k0 wit = true`, then the configuration
has no real geometric realization (`¬ HasRealGeom 17 (unpackInc 17 adjLn)`). -/
theorem not_hasRealGeom_of_checkLeaf17 {cat : CatTree} {adjLn k0 wit : ℕ}
    (hc : IsCombConfig 17 (unpackInc 17 adjLn))
    (hcat : CatSafe 17 cat)
    (hminL : ∀ l : Fin 17,
      lineKeySpec (unpackInc 17 adjLn) ⟨0, by omega⟩ ≤ lineKeySpec (unpackInc 17 adjLn) l)
    (hminP : ∀ p : Fin 17,
      lineKeySpec (unpackInc 17 adjLn) ⟨0, by omega⟩ ≤
        lineKeySpec (fun l q ↦ unpackInc 17 adjLn q l) p)
    (hk0 : k0 = lineKeySpec (unpackInc 17 adjLn) ⟨0, by omega⟩)
    (hchk : checkLeaf17 cat adjLn k0 wit = true) :
    ¬ HasRealGeom 17 (unpackInc 17 adjLn) :=
  not_hasRealGeom_of_checkLeaf_core (by omega) eKey17 lineKey17 buildAdjPt17 checkIso17
    eKey17_eq_spec lineKey17_eq_spec buildAdjPt17_sound not_hasRealGeom_of_checkIso17
    hc hcat hminL hminP hk0 hchk

end Leaf17

end PaperLib.PointConfiguration
