module

public import PaperLib.Geometry.Incidence.PointConfiguration.BokowskiScheweDecomp

/-!
# Bit-Packed Search State, Symmetry Breaking, and Step Invariants

This module provides the bit-packed state primitives, initial state builders, and invariant step
lemmas for depth-`4` backtracking over the `4` line families of a `Decomp M E` decomposition
(`M = 9 + E`, specializing to `M ≤ 13` and `E ≤ 4`, e.g. `(16_4)` with `(M, E) = (12, 3)` and
`(17_4)` with `(M, E) = (13, 4)`), verified under standard Lean axioms. Backtrack search
execution and `(16_4)`/`(17_4)` soundness theorems live downstream in `BokowskiScheweCanon` and
`BokowskiScheweSound`.

## Bit-packing layout (`M ≤ 13`, `E ≤ 4`)

* **Forbidden-neighbor table (`forb`)**: `M` rows of `13` bits each (point `q < M` at offset
  `13 * q`), tracking pairs of points off `L_0` joined by an `E`-line or assigned triple.
* **Fixed-position point colors (`pcol`)**: `M` words of `16` bits each (point `q < M` at offset
  `16 * q`), storing `pm q` in bits `0..3`, `em q` in bits `4..7` (for `E ≤ 4`), and the `2`-bit
  depth-`j` `tripleCode` in bits `8 + 2 * j .. 9 + 2 * j` for `j < 3`.
* **Color-predecessor sentinel (`15`)**: `findPred` and `okPair` use `15 > M` (`M ≤ 13`) as the
  no-predecessor marker when ordering canonical triple assignments.
* **Incidence table (`adj`)**: `M + 4` rows of `M + 4` bits each (stride `n = M + 4`), packing
  line `0` at index `0`, the `4` families of `3` triples at indices `1 .. 12`, and the `E` disjoint
  lines at indices `13 .. 13 + E - 1`.

## Main definitions

* `forbAt`, `addForb3`: `13`-bit forbidden-neighbor extraction and triple collinearity insertion.
* `colAt`, `updCol3`: `16`-bit per-point color extraction and depth-`j` (`j < 3`) triple-code
  update.
* `findPredGo`, `findPred`, `okPair`: color-predecessor lookup (sentinel `15 > M`) and triple-order
  compatibility check across `(t0, t1, t2)`.
* `mkEForb`, `mkPcol0`, `mkAdjBase`, `packTriples`, `fptsList`, `ordOk`: depth-`0` state
  constructors, family incidence packing, sorted `9`-point family extraction, and order check.
* `tripleCode`, `ForbSpec`, `ColSpec`, `AdjSpec`: `2`-bit triple-membership code and depth-indexed
  representation invariants for `forb`, `pcol`, and `adj`.

## Main results

* `findPred_spec`: prefix soundness of `findPred` whenever it returns a non-sentinel (`≠ 15`).
* `tripleCode_lt`, `tripleCode_eq_iff_testBit`: `2`-bit range bound and disjoint-triple
  characterization of `tripleCode`.
* `colSpec_eq_imp`: color equality under `ColSpec` (`E ≤ 4`) implies identical `em`, `pm`, and
  assigned triple memberships at all depths `< depth`.
* `forbSpec_false_of_same_triple`: distinct points in the same triple of `ord depth` cannot be
  marked forbidden under `ForbSpec` when `ord` is injective.
* `forbSpec_step`, `colSpec_step`, `adjSpec_step`: depth-`depth` to `depth + 1` preservation of
  `ForbSpec` (`M ≤ 13`), `ColSpec` (`depth < 3`), and `AdjSpec` (`depth < 4`).
* `ordOk_spec`, `mkEForb_spec`, `mkPcol0_spec`, `mkAdjBase_spec`, `fptsList_spec`: correctness of
  family-order validation, depth-`0` invariant initialization, and `fptsList`.

## References

- J. Bokowski and L. Schewe, *There are no realizable `15_4`- and `16_4`-configurations*,
  Rev. Roumaine Math. Pures Appl. **50** (2005), 483–493.
- J. Bokowski and L. Schewe, *On the finite set of missing geometric configurations `(n_4)`*,
  Computational Geometry **46** (2013), 532–540, DOI `10.1016/j.comgeo.2011.11.001`.
-/

public section

namespace PaperLib.PointConfiguration

section PackedState

/-! ### 1. Bit-Packed Forbidding & Fixed-Position Color State -/

/-- Extract the `13`-bit forbidden-neighbor mask of point `q` from the packed `forb` bitmask
(`13` bits per point, supporting `M ≤ 13` off-`L_0` points with `E ≤ 4`). -/
@[expose] def forbAt (forb q : ℕ) : ℕ :=
  Nat.land (Nat.shiftRight forb (Nat.mul q 13)) 0x1fff

/-- Record pairwise collinearities for the three points `p0, p1, p2` (given their `13`-bit
mask `t < 2 ^ M` with `M ≤ 13`) in the packed `forb` bitmask (`13` bits per point). -/
@[expose] def addForb3 (forb p0 p1 p2 t : ℕ) : ℕ :=
  Nat.lor forb
    (Nat.lor (Nat.shiftLeft t (Nat.mul p0 13))
      (Nat.lor (Nat.shiftLeft t (Nat.mul p1 13))
               (Nat.shiftLeft t (Nat.mul p2 13))))

/-- Extract the `16`-bit fixed-position color word of point `q` from the packed `pcol` bitmask
(bits `0..3`: `pm q`; bits `4..7`: `em q` for `E ≤ 4`; bits `8 + 2*j .. 9 + 2*j`: depth-`j`
triple code for `j < 3`). -/
@[expose] def colAt (pcol q : ℕ) : ℕ :=
  Nat.land (Nat.shiftRight pcol (Nat.shiftLeft q 4)) 0xffff

/-- Record the `2`-bit depth-`depth` triple code `k ∈ {1, 2, 3}` (`depth < 3`) at bit offset
`8 + 2 * depth` within the `16`-bit color slots of points `p0, p1, p2` in `pcol`
(`M ≤ 13`, `E ≤ 4`). -/
@[expose] def updCol3 (pcol depth p0 p1 p2 k : ℕ) : ℕ :=
  let sh := Nat.add 8 (Nat.shiftLeft depth 1)
  Nat.lor pcol
    (Nat.lor (Nat.shiftLeft k (Nat.add (Nat.shiftLeft p0 4) sh))
      (Nat.lor (Nat.shiftLeft k (Nat.add (Nat.shiftLeft p1 4) sh))
               (Nat.shiftLeft k (Nat.add (Nat.shiftLeft p2 4) sh))))

/-- Auxiliary accumulator walk for `findPred`: scans the maximal leading prefix of elements
`< x` in the remaining list, updating `acc` whenever `colAt pcol y = cx` and stopping at the
first element `≥ x`. When the input list is sorted strictly ascending (`Pairwise (· < ·)`), this
returns the largest matching predecessor `< x` (or the initial sentinel `15 > M` for `M ≤ 13`). -/
@[expose] def findPredGo (pcol x cx : ℕ) : List ℕ → ℕ → ℕ
  | [], acc => acc
  | y :: ys, acc =>
    if Nat.blt y x then
      if Nat.beq (colAt pcol y) cx then findPredGo pcol x cx ys y
      else findPredGo pcol x cx ys acc
    else acc

/-- Scan the maximal leading prefix of points `< x` in `pts` and return the last `y` with
`colAt pcol y = colAt pcol x`, or the no-predecessor sentinel `15` (`> M` for `M ≤ 13`) if none.
When `pts` is sorted strictly ascending (`pts.Pairwise (· < ·)`), this is the largest `y < x` in
`pts` with `colAt pcol y = colAt pcol x`; on an arbitrary list `pts`, it only scans the leading
prefix `< x` (matching the guarantee in `findPred_spec`). -/
@[expose] def findPred (pcol : ℕ) (pts : List ℕ) (x : ℕ) : ℕ :=
  findPredGo pcol x (colAt pcol x) pts 15

/-- Check that predecessor `y` either equals the no-predecessor sentinel `15` (`> M` for
`M ≤ 13`) or has triple index `≤` that of `x` in the partition `(t0, t1, t2)` (falling back to
triple `2` when neither `t0` nor `t1` contains the point). -/
@[expose] def okPair (x y t0 t1 : ℕ) : Bool :=
  if Nat.beq y 15 then true
  else
    let bx := Nat.shiftLeft 1 x
    let by_ := Nat.shiftLeft 1 y
    let ix := if !Nat.beq (Nat.land t0 bx) 0 then 0
      else if !Nat.beq (Nat.land t1 bx) 0 then 1 else 2
    let iy := if !Nat.beq (Nat.land t0 by_) 0 then 0
      else if !Nat.beq (Nat.land t1 by_) 0 then 1 else 2
    Nat.ble iy ix

/-! ### 2. Initial State Construction & Incidence Packing -/

/-- Compute the initial packed forbidden-neighbor bitmask (`13` bits per point, `M ≤ 13`) induced
by the `E` disjoint lines. -/
@[expose] def mkEForb (M : ℕ) (em : List ℕ) : ℕ :=
  (List.range M).foldl (fun acc p ↦
    let ep := em.getD p 0
    let row := (List.range M).foldl (fun r q ↦
      if Nat.beq (Nat.land ep (em.getD q 0)) 0 then r else Nat.lor r (Nat.shiftLeft 1 q)) 0
    Nat.lor acc (Nat.shiftLeft row (Nat.mul p 13))) 0

/-- Compute the initial packed point-color bitmask (`(em[p] <<< 4) ||| pm[p]` at offset
`16 * p`, `E ≤ 4`). -/
@[expose] def mkPcol0 (M : ℕ) (em pm : List ℕ) : ℕ :=
  (List.range M).foldl (fun acc p ↦
    let c := Nat.lor (Nat.shiftLeft (em.getD p 0) 4) (pm.getD p 0)
    Nat.lor acc (Nat.shiftLeft c (Nat.shiftLeft p 4))) 0

/-- Compute the initial `(M + 4)`-stride packed incidence bitmask containing line `0` and the `E`
disjoint lines (`M = 9 + E`). -/
@[expose] def mkAdjBase (M E : ℕ) (em : List ℕ) : ℕ :=
  let n := Nat.add M 4
  let l0 := Nat.shiftLeft 0xf M
  (List.range E).foldl (fun acc r ↦
    let lm := (List.range M).foldl (fun m q ↦
      if Nat.beq (Nat.land (Nat.shiftRight (em.getD q 0) r) 1) 0 then m
      else Nat.lor m (Nat.shiftLeft 1 q)) 0
    Nat.lor acc (Nat.shiftLeft lm (Nat.mul n (Nat.add 13 r)))) l0

/-- Pack the three triples `(t0, t1, t2)` of family `F` into the incidence bitmask `adjBase`. -/
@[expose] def packTriples (n M adjBase F t0 t1 t2 : ℕ) : ℕ :=
  let bitF := Nat.shiftLeft 1 (Nat.add M F)
  let base := Nat.add 1 (Nat.mul 3 F)
  let a := Nat.lor adjBase (Nat.shiftLeft (Nat.lor t0 bitF) (Nat.mul n base))
  let a := Nat.lor a (Nat.shiftLeft (Nat.lor t1 bitF) (Nat.mul n (Nat.add base 1)))
  Nat.lor a (Nat.shiftLeft (Nat.lor t2 bitF) (Nat.mul n (Nat.add base 2)))

/-- Extract the sorted list of points `q < M` whose `pm` bit at family `F` is `0`. -/
@[expose] def fptsList (M : ℕ) (pm : List ℕ) (F : ℕ) : List ℕ :=
  (List.range M).filter fun q ↦ Nat.beq (Nat.land (Nat.shiftRight (pm.getD q 0) F) 1) 0

/-- Check that `(F0, F1, F2, F3)` is a permutation of `{0, 1, 2, 3}`. -/
@[expose] def ordOk (F0 F1 F2 F3 : ℕ) : Bool :=
  Nat.blt F0 4 && Nat.blt F1 4 && Nat.blt F2 4 && Nat.blt F3 4 &&
  Nat.beq (Nat.lor (Nat.shiftLeft 1 F0) (Nat.lor (Nat.shiftLeft 1 F1)
    (Nat.lor (Nat.shiftLeft 1 F2) (Nat.shiftLeft 1 F3)))) 15

end PackedState

section InvariantSpecs

/-! ### 3. Bitwise & Invariant Specification Lemmas -/

@[local simp] private lemma testBit_forbAt {forb q j : ℕ} (hj : j < 13) :
    (forbAt forb q).testBit j = forb.testBit (q * 13 + j) := by
  change ((forb >>> (q * 13)) &&& 8191).testBit j = _
  rw [Nat.testBit_and, Nat.testBit_shiftRight, show (8191 : ℕ) = 2 ^ 13 - 1 by norm_num,
    Nat.testBit_two_pow_sub_one, decide_eq_true hj, Bool.and_true]

private lemma testBit_addForb3_mp {forb p0 p1 p2 t q j : ℕ} (ht : t < 2 ^ 13) (hj : j < 13)
    (h : (forbAt (addForb3 forb p0 p1 p2 t) q).testBit j = true) :
    (forbAt forb q).testBit j = true ∨ ((q = p0 ∨ q = p1 ∨ q = p2) ∧ t.testBit j = true) := by
  rw [testBit_forbAt hj] at h ⊢
  change (forb ||| ((t <<< (p0 * 13)) ||| ((t <<< (p1 * 13)) ||| (t <<< (p2 * 13))))).testBit
    (q * 13 + j) = true at h
  simp only [Nat.testBit_or, Bool.or_eq_true] at h
  have hterm : ∀ p, (t <<< (p * 13)).testBit (q * 13 + j) = true →
      q = p ∧ t.testBit j = true := by
    intro p hp
    rw [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq] at hp
    rcases hp with ⟨hle, htb⟩
    have hlt : q * 13 + j - p * 13 < 13 := by
      by_contra hge
      have hge13 : 13 ≤ q * 13 + j - p * 13 := by omega
      have htb0 := Nat.testBit_lt_two_pow
        (lt_of_lt_of_le ht (Nat.pow_le_pow_right (by omega) hge13))
      rw [htb0] at htb; cases htb
    have hqp : q = p := by omega
    subst hqp
    simpa [Nat.add_sub_cancel_left] using htb
  rcases h with h | h | h | h
  · exact Or.inl h
  · rcases hterm p0 h with ⟨rfl, ht1⟩; exact Or.inr ⟨Or.inl rfl, ht1⟩
  · rcases hterm p1 h with ⟨rfl, ht1⟩; exact Or.inr ⟨Or.inr (Or.inl rfl), ht1⟩
  · rcases hterm p2 h with ⟨rfl, ht1⟩; exact Or.inr ⟨Or.inr (Or.inr rfl), ht1⟩

private lemma testBit_colAt {pcol q b : ℕ} (hb : b < 16) :
    (colAt pcol q).testBit b = pcol.testBit (16 * q + b) := by
  change ((pcol >>> (q <<< 4)) &&& 65535).testBit b = _
  rw [Nat.testBit_and, Nat.testBit_shiftRight, show (65535 : ℕ) = 2 ^ 16 - 1 by norm_num,
    Nat.testBit_two_pow_sub_one, decide_eq_true hb, Bool.and_true, Nat.shiftLeft_eq]
  congr 1; ring

private lemma testBit_updCol3 {pcol depth p0 p1 p2 k q b : ℕ}
    (hd : depth < 3) (hk : k < 4) (hb : b < 16) :
    (colAt (updCol3 pcol depth p0 p1 p2 k) q).testBit b =
      ((colAt pcol q).testBit b ||
        (decide (q = p0 ∨ q = p1 ∨ q = p2) &&
          decide (8 + 2 * depth ≤ b) && k.testBit (b - (8 + 2 * depth)))) := by
  rw [testBit_colAt hb, testBit_colAt hb]
  change (pcol ||| ((k <<< ((p0 <<< 4) + (8 + (depth <<< 1)))) |||
    ((k <<< ((p1 <<< 4) + (8 + (depth <<< 1)))) |||
      (k <<< ((p2 <<< 4) + (8 + (depth <<< 1))))))).testBit (16 * q + b) = _
  simp only [Nat.testBit_or]
  have hterm : ∀ p, (k <<< ((p <<< 4) + (8 + (depth <<< 1)))).testBit (16 * q + b) =
      (decide (q = p) && decide (8 + 2 * depth ≤ b) && k.testBit (b - (8 + 2 * depth))) := by
    intro p
    rw [Nat.testBit_shiftLeft, Nat.shiftLeft_eq, Nat.shiftLeft_eq]
    have hsh : p * 2 ^ 4 + (8 + depth * 2 ^ 1) = 16 * p + (8 + 2 * depth) := by ring
    rw [hsh]
    by_cases hqp : q = p
    · subst hqp
      by_cases hle : 8 + 2 * depth ≤ b
      · have hle' : 16 * q + (8 + 2 * depth) ≤ 16 * q + b := by omega
        have hsub : 16 * q + b - (16 * q + (8 + 2 * depth)) = b - (8 + 2 * depth) := by omega
        simp [hle, hle', hsub]
      · have hle' : ¬(16 * q + (8 + 2 * depth) ≤ 16 * q + b) := by omega
        simp [hle, hle']
    · simp only [hqp, decide_false, Bool.false_and]
      by_cases hle' : 16 * p + (8 + 2 * depth) ≤ 16 * q + b
      · have hge2 : 2 ≤ 16 * q + b - (16 * p + (8 + 2 * depth)) := by omega
        have hlt : k < 2 ^ (16 * q + b - (16 * p + (8 + 2 * depth))) :=
          lt_of_lt_of_le (show k < 2 ^ 2 by omega) (Nat.pow_le_pow_right (by omega) hge2)
        simp [hle', Nat.testBit_lt_two_pow hlt]
      · simp [hle']
  rw [hterm p0, hterm p1, hterm p2]
  simp only [Bool.decide_or]
  cases decide (q = p0) <;> cases decide (q = p1) <;> cases decide (q = p2) <;> simp

/-- If `findPred pcol pts x` does not return the sentinel `15`, then the returned index lies
in `pts`, is strictly less than `x`, and agrees with `x` under `colAt pcol`. -/
theorem findPred_spec (pcol : ℕ) (pts : List ℕ) (x : ℕ) :
    findPred pcol pts x ≠ 15 →
      findPred pcol pts x ∈ pts ∧ findPred pcol pts x < x ∧
        colAt pcol (findPred pcol pts x) = colAt pcol x := by
  have hgo : ∀ (L : List ℕ) (acc : ℕ),
      (acc ≠ 15 → acc ∈ pts ∧ acc < x ∧ colAt pcol acc = colAt pcol x) →
      (∀ y ∈ L, y ∈ pts) →
      findPredGo pcol x (colAt pcol x) L acc ≠ 15 →
      findPredGo pcol x (colAt pcol x) L acc ∈ pts ∧
        findPredGo pcol x (colAt pcol x) L acc < x ∧
        colAt pcol (findPredGo pcol x (colAt pcol x) L acc) = colAt pcol x := by
    intro L
    induction L with
    | nil => intro acc hacc _ hne; exact hacc hne
    | cons y ys ih =>
      intro acc hacc hsub hne
      dsimp only [findPredGo] at hne ⊢
      split_ifs at hne ⊢ with hlt hcol
      · have hlt' : y < x := Nat.blt_eq.mp hlt
        have hcol' : colAt pcol y = colAt pcol x := Nat.beq_eq.mp hcol
        exact ih y (fun _ ↦ ⟨hsub y List.mem_cons_self, hlt', hcol'⟩)
          (fun z hz ↦ hsub z (List.mem_cons_of_mem _ hz)) hne
      · exact ih acc hacc (fun z hz ↦ hsub z (List.mem_cons_of_mem _ hz)) hne
      · exact hacc hne
  exact hgo pts 15 (fun h ↦ absurd rfl h) (fun _ h ↦ h)

/-- Triple membership code `∈ {0, 1, 2, 3}` of point `q` in family `F`. -/
@[expose] def tripleCode {M E : ℕ} (d : Decomp M E) (F : Fin 4) (q : Fin M) : ℕ :=
  if (d.triples F 0).testBit q.1 then 1
  else if (d.triples F 1).testBit q.1 then 2
  else if (d.triples F 2).testBit q.1 then 3
  else 0

/-- Every `tripleCode` value is strictly less than `4`, fitting in `2` bits. -/
theorem tripleCode_lt {M E : ℕ} (d : Decomp M E) (F : Fin 4) (q : Fin M) :
    tripleCode d F q < 4 := by
  unfold tripleCode; split_ifs <;> omega

/-- Under `Decomp.triples_disj`, equal `tripleCode` values in family `F` imply identical
membership bits in every triple `k : Fin 3` of `F`. -/
theorem tripleCode_eq_iff_testBit {M E : ℕ} (d : Decomp M E) (F : Fin 4)
    {q₁ q₂ : Fin M} (h : tripleCode d F q₁ = tripleCode d F q₂) (k : Fin 3) :
    (d.triples F k).testBit q₁.1 = (d.triples F k).testBit q₂.1 := by
  have hdisj := d.triples_disj F
  fin_cases k
  · simp only [tripleCode] at h
    cases h01 : (d.triples F 0).testBit q₁.1 <;> cases h02 : (d.triples F 0).testBit q₂.1 <;>
      simp_all
    all_goals split_ifs at h <;> omega
  · simp only [tripleCode] at h
    cases h11 : (d.triples F 1).testBit q₁.1 <;> cases h12 : (d.triples F 1).testBit q₂.1
    · simp [h11, h12]
    · have h02 : (d.triples F 0).testBit q₂.1 = false := by
        cases hc : (d.triples F 0).testBit q₂.1
        · rfl
        · exact absurd ⟨hc, h12⟩ (hdisj 0 1 (by decide) q₂)
      simp only [h11, h12, h02, Bool.false_eq_true, ↓reduceIte] at h
      split_ifs at h <;> omega
    · have h01 : (d.triples F 0).testBit q₁.1 = false := by
        cases hc : (d.triples F 0).testBit q₁.1
        · rfl
        · exact absurd ⟨hc, h11⟩ (hdisj 0 1 (by decide) q₁)
      simp only [h11, h12, h01, Bool.false_eq_true, ↓reduceIte] at h
      split_ifs at h <;> omega
    · simp [h11, h12]
  · simp only [tripleCode] at h
    cases h21 : (d.triples F 2).testBit q₁.1 <;> cases h22 : (d.triples F 2).testBit q₂.1
    · simp [h21, h22]
    · have h02 : (d.triples F 0).testBit q₂.1 = false := by
        cases hc : (d.triples F 0).testBit q₂.1
        · rfl
        · exact absurd ⟨hc, h22⟩ (hdisj 0 2 (by decide) q₂)
      have h12 : (d.triples F 1).testBit q₂.1 = false := by
        cases hc : (d.triples F 1).testBit q₂.1
        · rfl
        · exact absurd ⟨hc, h22⟩ (hdisj 1 2 (by decide) q₂)
      simp only [h21, h22, h02, h12, Bool.false_eq_true, ↓reduceIte] at h
      split_ifs at h <;> omega
    · have h01 : (d.triples F 0).testBit q₁.1 = false := by
        cases hc : (d.triples F 0).testBit q₁.1
        · rfl
        · exact absurd ⟨hc, h21⟩ (hdisj 0 2 (by decide) q₁)
      have h11 : (d.triples F 1).testBit q₁.1 = false := by
        cases hc : (d.triples F 1).testBit q₁.1
        · rfl
        · exact absurd ⟨hc, h21⟩ (hdisj 1 2 (by decide) q₁)
      simp only [h21, h22, h01, h11, Bool.false_eq_true, ↓reduceIte] at h
      split_ifs at h <;> omega
    · simp [h21, h22]

/-- Soundness invariant for the packed `forb` bitmask at search depth `depth`. -/
@[expose] def ForbSpec {M E : ℕ} (d : Decomp M E) (ord : Fin 4 → Fin 4)
    (depth : ℕ) (forb : ℕ) : Prop :=
  ∀ p q : Fin M, p ≠ q → (forbAt forb p.1).testBit q.1 = true →
    (∃ r : Fin E, (d.em p).testBit r.1 = true ∧ (d.em q).testBit r.1 = true) ∨
    (∃ j : Fin 4, j.1 < depth ∧ ∃ k : Fin 3,
      (d.triples (ord j) k).testBit p.1 = true ∧ (d.triples (ord j) k).testBit q.1 = true)

/-- Soundness invariant for the packed `pcol` bitmask at search depth `depth`. -/
@[expose] def ColSpec {M E : ℕ} (d : Decomp M E) (ord : Fin 4 → Fin 4)
    (depth : ℕ) (pcol : ℕ) : Prop :=
  ∀ q : Fin M,
    (∀ b < 4, (colAt pcol q.1).testBit b = (d.pm q).testBit b) ∧
    (∀ b < 4, (colAt pcol q.1).testBit (4 + b) = (d.em q).testBit b) ∧
    (∀ j : Fin 4, j.1 < depth → ∀ r < 2,
      (colAt pcol q.1).testBit (8 + 2 * j.1 + r) = (tripleCode d (ord j) q).testBit r) ∧
    (∀ b, 8 + 2 * depth ≤ b → b < 16 → (colAt pcol q.1).testBit b = false)

/-- Soundness invariant for the packed `adj` incidence bitmask at search depth `depth`. -/
@[expose] def AdjSpec {M E : ℕ} (hME : M = 9 + E) (d : Decomp M E)
    (ord : Fin 4 → Fin 4) (depth : ℕ) (adj : ℕ) : Prop :=
  ∀ p l : Fin (M + 4),
    adj.testBit ((M + 4) * l.1 + p.1) =
      if l.1 = 0 ∨ 13 ≤ l.1 ∨ ∃ j : Fin 4, j.1 < depth ∧ (l.1 - 1) / 3 = (ord j).1 then
        decompInc hME d p l
      else false

/-- Under `ColSpec d ord depth pcol` (with `E ≤ 4`), equal `16`-bit color words at `x` and `y`
imply identical `em`, `pm`, and triple-membership bits across all depths `< depth`. -/
theorem colSpec_eq_imp {M E : ℕ} {d : Decomp M E} {ord : Fin 4 → Fin 4}
    {depth pcol : ℕ} (hE : E ≤ 4) (hcol : ColSpec d ord depth pcol) {x y : Fin M}
    (heq : colAt pcol y.1 = colAt pcol x.1) :
    d.em y = d.em x ∧ d.pm y = d.pm x ∧
      ∀ j : Fin 4, j.1 < depth → ∀ k : Fin 3,
        (d.triples (ord j) k).testBit y.1 = (d.triples (ord j) k).testBit x.1 := by
  have hy := hcol y
  have hx := hcol x
  have hem : d.em y = d.em x := by
    apply Nat.eq_of_testBit_eq; intro b
    by_cases hb : b < 4
    · rw [← hy.2.1 b hb, ← hx.2.1 b hb, heq]
    · have h1 : d.em y < 2 ^ b := lt_of_lt_of_le (d.em_lt y)
        (Nat.pow_le_pow_right (by omega) (by omega))
      have h2 : d.em x < 2 ^ b := lt_of_lt_of_le (d.em_lt x)
        (Nat.pow_le_pow_right (by omega) (by omega))
      rw [Nat.testBit_lt_two_pow h1, Nat.testBit_lt_two_pow h2]
  have hpm : d.pm y = d.pm x := by
    apply Nat.eq_of_testBit_eq; intro b
    by_cases hb : b < 4
    · rw [← hy.1 b hb, ← hx.1 b hb, heq]
    · have h1 : d.pm y < 2 ^ b := lt_of_lt_of_le (d.pm_lt y)
        (Nat.pow_le_pow_right (by omega) (by omega))
      have h2 : d.pm x < 2 ^ b := lt_of_lt_of_le (d.pm_lt x)
        (Nat.pow_le_pow_right (by omega) (by omega))
      rw [Nat.testBit_lt_two_pow h1, Nat.testBit_lt_two_pow h2]
  refine ⟨hem, hpm, fun j hj k ↦ ?_⟩
  apply tripleCode_eq_iff_testBit d (ord j)
  apply Nat.eq_of_testBit_eq; intro b
  by_cases hb : b < 2
  · rw [← hy.2.2.1 j hj b hb, ← hx.2.2.1 j hj b hb, heq]
  · have h1 : tripleCode d (ord j) y < 2 ^ b :=
      lt_of_lt_of_le (show tripleCode d (ord j) y < 2 ^ 2 from tripleCode_lt d _ y)
        (Nat.pow_le_pow_right (by omega) (by omega))
    have h2 : tripleCode d (ord j) x < 2 ^ b :=
      lt_of_lt_of_le (show tripleCode d (ord j) x < 2 ^ 2 from tripleCode_lt d _ x)
        (Nat.pow_le_pow_right (by omega) (by omega))
    rw [Nat.testBit_lt_two_pow h1, Nat.testBit_lt_two_pow h2]

/-- If `ord` is injective and `ForbSpec d ord depth forb` holds (`depth < 4`), then two
distinct points `p ≠ q` in the same triple `k` of family `ord depth` cannot be marked
forbidden in `forb`. -/
theorem forbSpec_false_of_same_triple {M E : ℕ} {d : Decomp M E}
    {ord : Fin 4 → Fin 4} (hord : Function.Injective ord) {depth forb : ℕ} (hd : depth < 4)
    (hforb : ForbSpec d ord depth forb) {k : Fin 3} {p q : Fin M} (hne : p ≠ q)
    (hp : (d.triples (ord ⟨depth, hd⟩) k).testBit p.1 = true)
    (hq : (d.triples (ord ⟨depth, hd⟩) k).testBit q.1 = true) :
    (forbAt forb p.1).testBit q.1 = false := by
  cases hf : (forbAt forb p.1).testBit q.1
  · rfl
  · exfalso
    rcases hforb p q hne hf with ⟨r, hrp, hrq⟩ | ⟨j, hj, k', hkp, hkq⟩
    · have hle := d.pair_e_f r (ord ⟨depth, hd⟩) k
      have hsub : ({p, q} : Finset (Fin M)) ⊆ Finset.univ.filter (fun x : Fin M ↦
          (d.em x).testBit r.1 = true ∧ (d.triples (ord ⟨depth, hd⟩) k).testBit x.1 = true) := by
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        rcases hx with rfl | rfl <;> exact ⟨‹_›, ‹_›⟩
      have hcard : ({p, q} : Finset (Fin M)).card = 2 := Finset.card_pair hne
      have := Finset.card_le_card hsub
      omega
    · have hneF : ord j ≠ ord ⟨depth, hd⟩ := fun h ↦ by
        have := congrArg Fin.val (hord h); dsimp only at this; omega
      have hle := d.pair_f_f (ord j) (ord ⟨depth, hd⟩) hneF k' k
      have hsub : ({p, q} : Finset (Fin M)) ⊆ Finset.univ.filter (fun x : Fin M ↦
          (d.triples (ord j) k').testBit x.1 = true ∧
          (d.triples (ord ⟨depth, hd⟩) k).testBit x.1 = true) := by
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        rcases hx with rfl | rfl <;> exact ⟨‹_›, ‹_›⟩
      have hcard : ({p, q} : Finset (Fin M)).card = 2 := Finset.card_pair hne
      have := Finset.card_le_card hsub
      omega

/-- Adding the three triples of family `ord depth` via `addForb3` preserves `ForbSpec` from
`depth` to `depth + 1` when `M ≤ 13` and `depth < 4`. -/
theorem forbSpec_step {M E : ℕ} (hM : M ≤ 13) {d : Decomp M E}
    {ord : Fin 4 → Fin 4} {depth forb : ℕ} (hd : depth < 4)
    (hforb : ForbSpec d ord depth forb)
    {p0 p1 p2 q0 q1 q2 s0 s1 s2 t0 t1 t2 : ℕ}
    (ht0 : t0 = d.triples (ord ⟨depth, hd⟩) 0)
    (ht1 : t1 = d.triples (ord ⟨depth, hd⟩) 1)
    (ht2 : t2 = d.triples (ord ⟨depth, hd⟩) 2)
    (hp0 : t0.testBit p0 = true) (hp1 : t0.testBit p1 = true) (hp2 : t0.testBit p2 = true)
    (hq0 : t1.testBit q0 = true) (hq1 : t1.testBit q1 = true) (hq2 : t1.testBit q2 = true)
    (hs0 : t2.testBit s0 = true) (hs1 : t2.testBit s1 = true) (hs2 : t2.testBit s2 = true) :
    ForbSpec d ord (depth + 1)
      (addForb3 (addForb3 (addForb3 forb p0 p1 p2 t0) q0 q1 q2 t1) s0 s1 s2 t2) := by
  have htlt : ∀ k : Fin 3, d.triples (ord ⟨depth, hd⟩) k < 2 ^ 13 := fun k ↦
    lt_of_lt_of_le (d.triples_lt _ k) (Nat.pow_le_pow_right (by omega) hM)
  intro p q hne hbit
  have hq13 : q.1 < 13 := lt_of_lt_of_le q.2 hM
  rcases testBit_addForb3_mp (ht2 ▸ htlt 2) hq13 hbit with hbit2 | ⟨hp_in, hq_in⟩
  · rcases testBit_addForb3_mp (ht1 ▸ htlt 1) hq13 hbit2 with hbit1 | ⟨hp_in, hq_in⟩
    · rcases testBit_addForb3_mp (ht0 ▸ htlt 0) hq13 hbit1 with hbit0 | ⟨hp_in, hq_in⟩
      · rcases hforb p q hne hbit0 with hE | ⟨j, hj, k, hkp, hkq⟩
        · exact Or.inl hE
        · exact Or.inr ⟨j, by omega, k, hkp, hkq⟩
      · refine Or.inr ⟨⟨depth, hd⟩, Nat.lt_succ_self depth, 0, ?_, ht0 ▸ hq_in⟩
        rcases hp_in with h | h | h <;> rw [h, ← ht0] <;> assumption
    · refine Or.inr ⟨⟨depth, hd⟩, Nat.lt_succ_self depth, 1, ?_, ht1 ▸ hq_in⟩
      rcases hp_in with h | h | h <;> rw [h, ← ht1] <;> assumption
  · refine Or.inr ⟨⟨depth, hd⟩, Nat.lt_succ_self depth, 2, ?_, ht2 ▸ hq_in⟩
    rcases hp_in with h | h | h <;> rw [h, ← ht2] <;> assumption

/-- Updating `pcol` with the three triples of family `ord depth` (codes `1`, `2`, `3`) via
`updCol3` advances `ColSpec` from `depth` to `depth + 1` when `depth < 3`. -/
theorem colSpec_step {M E : ℕ} {d : Decomp M E} {ord : Fin 4 → Fin 4}
    {depth pcol : ℕ} (hd : depth < 3) (hcol : ColSpec d ord depth pcol)
    {p0 p1 p2 q0 q1 q2 s0 s1 s2 : ℕ}
    (ht0 : ∀ q : Fin M, (d.triples (ord ⟨depth, by omega⟩) 0).testBit q.1 =
      decide (q.1 = p0 ∨ q.1 = p1 ∨ q.1 = p2))
    (ht1 : ∀ q : Fin M, (d.triples (ord ⟨depth, by omega⟩) 1).testBit q.1 =
      decide (q.1 = q0 ∨ q.1 = q1 ∨ q.1 = q2))
    (ht2 : ∀ q : Fin M, (d.triples (ord ⟨depth, by omega⟩) 2).testBit q.1 =
      decide (q.1 = s0 ∨ q.1 = s1 ∨ q.1 = s2)) :
    ColSpec d ord (depth + 1)
      (updCol3 (updCol3 (updCol3 pcol depth p0 p1 p2 1) depth q0 q1 q2 2) depth s0 s1 s2 3) := by
  intro q
  have hq := hcol q
  have hbit : ∀ b < 16,
      (colAt (updCol3 (updCol3 (updCol3 pcol depth p0 p1 p2 1) depth q0 q1 q2 2)
        depth s0 s1 s2 3) q.1).testBit b =
      ((colAt pcol q.1).testBit b ||
        ((d.triples (ord ⟨depth, by omega⟩) 0).testBit q.1 &&
          decide (8 + 2 * depth ≤ b) && (1 : ℕ).testBit (b - (8 + 2 * depth))) ||
        ((d.triples (ord ⟨depth, by omega⟩) 1).testBit q.1 &&
          decide (8 + 2 * depth ≤ b) && (2 : ℕ).testBit (b - (8 + 2 * depth))) ||
        ((d.triples (ord ⟨depth, by omega⟩) 2).testBit q.1 &&
          decide (8 + 2 * depth ≤ b) && (3 : ℕ).testBit (b - (8 + 2 * depth)))) := by
    intro b hb
    rw [testBit_updCol3 hd (by omega) hb, testBit_updCol3 hd (by omega) hb,
      testBit_updCol3 hd (by omega) hb, ← ht0 q, ← ht1 q, ← ht2 q]
  refine ⟨fun b hb ↦ ?_, fun b hb ↦ ?_, fun j hj r hr ↦ ?_, fun b hb1 hb2 ↦ ?_⟩
  · rw [hbit b (by omega), decide_eq_false (show ¬(8 + 2 * depth ≤ b) by omega)]
    simp [hq.1 b hb]
  · rw [hbit (4 + b) (by omega), decide_eq_false (show ¬(8 + 2 * depth ≤ 4 + b) by omega)]
    simp [hq.2.1 b hb]
  · by_cases hlt : j.1 < depth
    · rw [hbit (8 + 2 * j.1 + r) (by omega),
        decide_eq_false (show ¬(8 + 2 * depth ≤ 8 + 2 * j.1 + r) by omega)]
      simp [hq.2.2.1 j hlt r hr]
    · have hjeq : j = ⟨depth, by omega⟩ := Fin.ext (by dsimp only; omega)
      rw [hjeq]
      rw [hbit (8 + 2 * depth + r) (by omega), hq.2.2.2 (8 + 2 * depth + r) (by omega) (by omega)]
      simp only [show 8 + 2 * depth ≤ 8 + 2 * depth + r by omega, decide_true, Bool.and_true,
        Nat.add_sub_cancel_left, Bool.false_or]
      have hdisj := d.triples_disj (ord ⟨depth, by omega⟩)
      unfold tripleCode
      cases h0 : (d.triples (ord ⟨depth, by omega⟩) 0).testBit q.1
      · cases h1 : (d.triples (ord ⟨depth, by omega⟩) 1).testBit q.1
        · cases h2 : (d.triples (ord ⟨depth, by omega⟩) 2).testBit q.1 <;>
            interval_cases r <;> simp
        · have h2 : (d.triples (ord ⟨depth, by omega⟩) 2).testBit q.1 = false := by
            cases hc : (d.triples (ord ⟨depth, by omega⟩) 2).testBit q.1
            · rfl
            · exact absurd ⟨h1, hc⟩ (hdisj 1 2 (by decide) q)
          rw [h2]; interval_cases r <;> simp
      · have h1 : (d.triples (ord ⟨depth, by omega⟩) 1).testBit q.1 = false := by
          cases hc : (d.triples (ord ⟨depth, by omega⟩) 1).testBit q.1
          · rfl
          · exact absurd ⟨h0, hc⟩ (hdisj 0 1 (by decide) q)
        have h2 : (d.triples (ord ⟨depth, by omega⟩) 2).testBit q.1 = false := by
          cases hc : (d.triples (ord ⟨depth, by omega⟩) 2).testBit q.1
          · rfl
          · exact absurd ⟨h0, hc⟩ (hdisj 0 2 (by decide) q)
        rw [h1, h2]; interval_cases r <;> simp
  · rw [hbit b hb2, hq.2.2.2 b (by omega) hb2]
    have hge2 : 2 ≤ b - (8 + 2 * depth) := by omega
    have h1 : (1 : ℕ).testBit (b - (8 + 2 * depth)) = false :=
      Nat.testBit_lt_two_pow (lt_of_lt_of_le (show (1 : ℕ) < 2 ^ 2 by norm_num)
        (Nat.pow_le_pow_right (by omega) hge2))
    have h2 : (2 : ℕ).testBit (b - (8 + 2 * depth)) = false :=
      Nat.testBit_lt_two_pow (lt_of_lt_of_le (show (2 : ℕ) < 2 ^ 2 by norm_num)
        (Nat.pow_le_pow_right (by omega) hge2))
    have h3 : (3 : ℕ).testBit (b - (8 + 2 * depth)) = false :=
      Nat.testBit_lt_two_pow (lt_of_lt_of_le (show (3 : ℕ) < 2 ^ 2 by norm_num)
        (Nat.pow_le_pow_right (by omega) hge2))
    simp [h1, h2, h3]

/-- Packing the three triples `(t0, t1, t2)` of family `ord depth` via `packTriples` advances
`AdjSpec` from `depth` to `depth + 1` when `depth < 4`. -/
theorem adjSpec_step {M E : ℕ} {hME : M = 9 + E} {d : Decomp M E}
    {ord : Fin 4 → Fin 4} {depth adj : ℕ} (hd : depth < 4)
    (hadj : AdjSpec hME d ord depth adj)
    {t0 t1 t2 : ℕ}
    (ht0 : t0 = d.triples (ord ⟨depth, hd⟩) 0)
    (ht1 : t1 = d.triples (ord ⟨depth, hd⟩) 1)
    (ht2 : t2 = d.triples (ord ⟨depth, hd⟩) 2) :
    AdjSpec hME d ord (depth + 1)
      (packTriples (M + 4) M adj (ord ⟨depth, hd⟩).1 t0 t1 t2) := by
  set F := ord ⟨depth, hd⟩
  intro p l
  unfold packTriples
  dsimp only
  change (((adj ||| ((t0 ||| (1 <<< (M + F.1))) <<< ((M + 4) * (1 + 3 * F.1)))) |||
      ((t1 ||| (1 <<< (M + F.1))) <<< ((M + 4) * (1 + 3 * F.1 + 1)))) |||
      ((t2 ||| (1 <<< (M + F.1))) <<< ((M + 4) * (1 + 3 * F.1 + 2)))).testBit
    ((M + 4) * l.1 + p.1) = _
  have hline : ∀ (k : Fin 3) (tk : ℕ), tk = d.triples F k →
      ((tk ||| (1 <<< (M + F.1))) <<< ((M + 4) * (1 + 3 * F.1 + k.1))).testBit
        ((M + 4) * l.1 + p.1) =
      if l.1 = 1 + 3 * F.1 + k.1 then decompInc hME d p l else false := by
    intro k tk htk
    have hlt_mask : tk ||| (1 <<< (M + F.1)) < 2 ^ (M + 4) := by
      have h1 : tk < 2 ^ (M + 4) := lt_of_lt_of_le (htk ▸ d.triples_lt F k)
        (Nat.pow_le_pow_right (by omega) (by omega))
      have h2 : 1 <<< (M + F.1) < 2 ^ (M + 4) := by
        rw [Nat.shiftLeft_eq, one_mul]; exact Nat.pow_lt_pow_right (by omega) (by omega)
      exact Nat.or_lt_two_pow h1 h2
    rw [Nat.testBit_shiftLeft]
    by_cases hl : l.1 = 1 + 3 * F.1 + k.1
    · have hle : (M + 4) * l.1 + p.1 ≥ (M + 4) * (1 + 3 * F.1 + k.1) := by rw [hl]; omega
      have hsub : (M + 4) * l.1 + p.1 - (M + 4) * (1 + 3 * F.1 + k.1) = p.1 := by rw [hl]; omega
      rw [decide_eq_true hle, Bool.true_and, hsub, Nat.testBit_or]
      simp only [hl, ↓reduceIte]
      have hl0 : l.1 ≠ 0 := by omega
      have hl13 : l.1 < 13 := by omega
      have hdiv : (l.1 - 1) / 3 = F.1 := by omega
      have hmod : (l.1 - 1) % 3 = k.1 := by omega
      simp only [decompInc_def, hl0, ↓reduceIte, hl13, ↓reduceDIte]
      have hFeq : (⟨(l.1 - 1) / 3, by omega⟩ : Fin 4) = F := Fin.ext hdiv
      have hkeq : (⟨(l.1 - 1) % 3, by omega⟩ : Fin 3) = k := Fin.ext hmod
      by_cases hp : p.1 < M
      · simp only [hp, ↓reduceIte]
        have htr : d.triples ⟨(l.1 - 1) / 3, by omega⟩ ⟨(l.1 - 1) % 3, by omega⟩ = tk := by
          rw [hFeq, hkeq, ← htk]
        rw [htr, Nat.testBit_shiftLeft]
        have : ¬(M + F.1 ≤ p.1) := by omega
        simp [this]
      · simp only [hp, ↓reduceIte, hdiv]
        have htk0 : tk.testBit p.1 = false :=
          Nat.testBit_lt_two_pow (lt_of_lt_of_le (htk ▸ d.triples_lt F k)
            (Nat.pow_le_pow_right (by omega) (by omega)))
        rw [htk0, Bool.false_or, Nat.testBit_shiftLeft]
        by_cases hpf : p.1 = M + F.1
        · simp [hpf]
        · by_cases hge : M + F.1 ≤ p.1
          · have hpos : p.1 - (M + F.1) ≠ 0 := by omega
            simp only [hpf, hge, decide_true, decide_false, Bool.true_and]
            exact Bool.eq_false_iff.mpr fun h ↦
              hpos (Nat.testBit_one_eq_true_iff_self_eq_zero.mp h)
          · simp [hpf, hge]
    · simp only [hl, ↓reduceIte]
      by_cases hle : (M + 4) * l.1 + p.1 ≥ (M + 4) * (1 + 3 * F.1 + k.1)
      · have hgt : 1 + 3 * F.1 + k.1 < l.1 := by
          by_contra hle'
          have : (M + 4) * l.1 + p.1 < (M + 4) * (1 + 3 * F.1 + k.1) := by
            have hp := p.2; have h1 : l.1 + 1 ≤ 1 + 3 * F.1 + k.1 := by omega
            calc (M + 4) * l.1 + p.1 < (M + 4) * l.1 + (M + 4) := by omega
              _ = (M + 4) * (l.1 + 1) := by ring
              _ ≤ (M + 4) * (1 + 3 * F.1 + k.1) := Nat.mul_le_mul_left _ h1
          omega
        have hge : M + 4 ≤ (M + 4) * l.1 + p.1 - (M + 4) * (1 + 3 * F.1 + k.1) := by
          have h1 : (1 + 3 * F.1 + k.1) + 1 ≤ l.1 := by omega
          have h2 : (M + 4) * (1 + 3 * F.1 + k.1) + (M + 4) ≤ (M + 4) * l.1 := by
            calc (M + 4) * (1 + 3 * F.1 + k.1) + (M + 4)
                = (M + 4) * ((1 + 3 * F.1 + k.1) + 1) := by ring
              _ ≤ (M + 4) * l.1 := Nat.mul_le_mul_left _ h1
          omega
        have hlt := lt_of_lt_of_le hlt_mask (Nat.pow_le_pow_right (by omega) hge)
        simp [hle, Nat.testBit_lt_two_pow hlt]
      · simp [hle]
  simp only [Nat.testBit_or, hadj p l]
  have h0 := hline 0 t0 ht0
  have h1 := hline 1 t1 ht1
  have h2 := hline 2 t2 ht2
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, Nat.add_zero] at h0 h1 h2
  rw [h0, h1, h2]
  by_cases hF : l.1 ≠ 0 ∧ l.1 < 13 ∧ (l.1 - 1) / 3 = F.1
  · have hcases : l.1 = 1 + 3 * F.1 ∨ l.1 = 1 + 3 * F.1 + 1 ∨ l.1 = 1 + 3 * F.1 + 2 := by
      omega
    have hex : ∃ j : Fin 4, j.1 < depth + 1 ∧ (l.1 - 1) / 3 = (ord j).1 :=
      ⟨⟨depth, hd⟩, by dsimp only; omega, hF.2.2⟩
    simp only [hex, or_true, ↓reduceIte]
    rcases hcases with h | h | h
    · simp only [h, ↓reduceIte, show ¬(1 + 3 * F.1 = 1 + 3 * F.1 + 1) by omega,
        show ¬(1 + 3 * F.1 = 1 + 3 * F.1 + 2) by omega, Bool.or_false]
      split_ifs <;> simp
    · simp only [h, ↓reduceIte, show ¬(1 + 3 * F.1 + 1 = 1 + 3 * F.1) by omega,
        show ¬(1 + 3 * F.1 + 1 = 1 + 3 * F.1 + 2) by omega, Bool.or_false]
      split_ifs <;> simp
    · simp only [h, ↓reduceIte, show ¬(1 + 3 * F.1 + 2 = 1 + 3 * F.1) by omega,
        show ¬(1 + 3 * F.1 + 2 = 1 + 3 * F.1 + 1) by omega, Bool.or_false]
      split_ifs <;> simp
  · have h0' : l.1 ≠ 1 + 3 * F.1 := fun h ↦ hF ⟨by omega, by omega, by omega⟩
    have h1' : l.1 ≠ 1 + 3 * F.1 + 1 := fun h ↦ hF ⟨by omega, by omega, by omega⟩
    have h2' : l.1 ≠ 1 + 3 * F.1 + 2 := fun h ↦ hF ⟨by omega, by omega, by omega⟩
    simp only [h0', h1', h2', ↓reduceIte, Bool.or_false]
    have hiff : (l.1 = 0 ∨ 13 ≤ l.1 ∨ ∃ j : Fin 4, j.1 < depth + 1 ∧ (l.1 - 1) / 3 = (ord j).1) ↔
        (l.1 = 0 ∨ 13 ≤ l.1 ∨ ∃ j : Fin 4, j.1 < depth ∧ (l.1 - 1) / 3 = (ord j).1) := by
      constructor
      · rintro (h | h | ⟨j, hj, hdiv⟩)
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · by_cases hjd : j.1 < depth
          · exact Or.inr (Or.inr ⟨j, hjd, hdiv⟩)
          · have hjeq : j = ⟨depth, hd⟩ := Fin.ext (by dsimp only; omega)
            subst hjeq
            by_cases hl0 : l.1 = 0
            · exact Or.inl hl0
            · by_cases hl13 : 13 ≤ l.1
              · exact Or.inr (Or.inl hl13)
              · exact absurd ⟨hl0, by omega, hdiv⟩ hF
      · rintro (h | h | ⟨j, hj, hdiv⟩)
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr ⟨j, by omega, hdiv⟩)
    simp only [hiff]

/-- If `ordOk F0 F1 F2 F3 = true`, then `(F0, F1, F2, F3)` defines a bijection
`ord : Fin 4 → Fin 4`. -/
theorem ordOk_spec {F0 F1 F2 F3 : ℕ} (h : ordOk F0 F1 F2 F3 = true) :
    ∃ ord : Fin 4 → Fin 4, Function.Bijective ord ∧
      (ord 0).1 = F0 ∧ (ord 1).1 = F1 ∧ (ord 2).1 = F2 ∧ (ord 3).1 = F3 := by
  unfold ordOk at h
  simp only [Bool.and_eq_true, Nat.blt_eq, Nat.beq_eq] at h
  rcases h with ⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, hmask⟩
  let ord : Fin 4 → Fin 4 := ![⟨F0, h0⟩, ⟨F1, h1⟩, ⟨F2, h2⟩, ⟨F3, h3⟩]
  have hsurj : Function.Surjective ord := by
    intro y
    have hbit : (15 : ℕ).testBit y.1 = true := by
      have := y.2; interval_cases y.1 <;> decide
    rw [← hmask] at hbit
    change ((1 <<< F0) ||| ((1 <<< F1) ||| ((1 <<< F2) ||| (1 <<< F3)))).testBit y.1 = true at hbit
    simp only [Nat.testBit_or, Bool.or_eq_true, Nat.testBit_shiftLeft,
      Nat.testBit_one_eq_true_iff_self_eq_zero, Bool.and_eq_true, decide_eq_true_eq] at hbit
    rcases hbit with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩
    · exact ⟨0, Fin.ext (by dsimp [ord]; omega)⟩
    · exact ⟨1, Fin.ext (by dsimp [ord]; omega)⟩
    · exact ⟨2, Fin.ext (by dsimp [ord]; omega)⟩
    · exact ⟨3, Fin.ext (by dsimp [ord]; omega)⟩
  exact ⟨ord, ⟨Finite.injective_iff_surjective.mpr hsurj, hsurj⟩, rfl, rfl, rfl, rfl⟩

/-- For `M ≤ 13` and `E ≤ 4`, `mkEForb M (List.ofFn d.em)` satisfies `ForbSpec` at depth `0`. -/
theorem mkEForb_spec {M E : ℕ} (hM : M ≤ 13) (_hE : E ≤ 4)
    (d : Decomp M E) (ord : Fin 4 → Fin 4) :
    ForbSpec d ord 0 (mkEForb M (List.ofFn d.em)) := by
  set em := List.ofFn d.em
  have hrow : ∀ (p : Fin M) (k : ℕ) (hk : k ≤ M) (q : ℕ),
      ((List.range k).foldl (fun r q' ↦
        if Nat.beq (Nat.land (em.getD p.1 0) (em.getD q' 0)) 0 then r
        else Nat.lor r (Nat.shiftLeft 1 q')) 0).testBit q = true →
      ∃ hqk : q < k, (d.em p &&& d.em ⟨q, by omega⟩) ≠ 0 := by
    intro p k
    induction k with
    | zero => intro _ q h; simp at h
    | succ k ih =>
      intro hk q h
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil] at h
      split at h
      · rcases ih (by omega) q h with ⟨hqk, hne⟩; exact ⟨by omega, hne⟩
      · rename_i hne
        change (_ ||| (1 <<< k)).testBit q = true at h
        rw [Nat.testBit_or, Bool.or_eq_true] at h
        rcases h with h | h
        · rcases ih (by omega) q h with ⟨hqk, hne'⟩; exact ⟨by omega, hne'⟩
        · rw [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq,
            Nat.testBit_one_eq_true_iff_self_eq_zero] at h
          have hqk : q = k := by omega
          subst hqk
          refine ⟨by omega, ?_⟩
          have hne' : em.getD p.1 0 &&& em.getD q 0 ≠ 0 := fun hz ↦ hne (Nat.beq_eq.mpr hz)
          simpa [em, List.getD_eq_getElem?_getD, p.2, show q < M by omega] using hne'
  have hrow_lt : ∀ (p : Fin M) (k : ℕ) (hk : k ≤ M),
      (List.range k).foldl (fun r q' ↦
        if Nat.beq (Nat.land (em.getD p.1 0) (em.getD q' 0)) 0 then r
        else Nat.lor r (Nat.shiftLeft 1 q')) 0 < 2 ^ 13 := by
    intro p k
    induction k with
    | zero => intro _; simp
    | succ k ih =>
      intro hk
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      split
      · exact ih (by omega)
      · exact Nat.or_lt_two_pow (ih (by omega))
          (by change 1 <<< k < 2 ^ 13; rw [Nat.shiftLeft_eq, one_mul]
              exact Nat.pow_lt_pow_right (by omega) (by omega))
  have houter : ∀ (k : ℕ) (hk : k ≤ M) (p q : Fin M),
      (forbAt ((List.range k).foldl (fun acc p' ↦
        let ep := em.getD p' 0
        let row := (List.range M).foldl (fun r q' ↦
          if Nat.beq (Nat.land ep (em.getD q' 0)) 0 then r
          else Nat.lor r (Nat.shiftLeft 1 q')) 0
        Nat.lor acc (Nat.shiftLeft row (Nat.mul p' 13))) 0) p.1).testBit q.1 = true →
      (d.em p &&& d.em q) ≠ 0 := by
    intro k
    induction k with
    | zero => intro _ p q h; rw [testBit_forbAt (by omega)] at h; simp at h
    | succ k ih =>
      intro hk p q h
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
        testBit_forbAt (by omega)] at h
      change (_ ||| (_ <<< (k * 13))).testBit (p.1 * 13 + q.1) = true at h
      rw [Nat.testBit_or, Bool.or_eq_true] at h
      rcases h with h | h
      · exact ih (by omega) p q (by rw [testBit_forbAt (by omega)]; exact h)
      · rw [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq] at h
        have hlt : p.1 * 13 + q.1 - k * 13 < 13 := by
          by_contra hge
          have hge13 : 13 ≤ p.1 * 13 + q.1 - k * 13 := by omega
          have h0 := Nat.testBit_lt_two_pow (lt_of_lt_of_le (hrow_lt ⟨k, by omega⟩ M le_rfl)
            (Nat.pow_le_pow_right (by omega) hge13))
          rw [h0] at h; cases h.2
        rcases p with ⟨pv, hpv⟩
        simp only at hlt h ⊢
        have hpk : pv = k := by omega
        subst hpk
        have hsub : pv * 13 + q.1 - pv * 13 = q.1 := Nat.add_sub_cancel_left _ _
        rw [hsub] at h
        exact (hrow ⟨pv, hpv⟩ M le_rfl q.1 h.2).2
  intro p q _ hbit
  left
  have hne := houter M le_rfl p q hbit
  by_contra hno
  push Not at hno
  apply hne
  apply Nat.eq_of_testBit_eq; intro r
  rw [Nat.testBit_and, Nat.zero_testBit]
  by_cases hr : r < E
  · cases h1 : (d.em p).testBit r
    · simp
    · cases h2 : (d.em q).testBit r
      · simp
      · exact absurd h2 (hno ⟨r, hr⟩ h1)
  · have hEr : E ≤ r := by omega
    have h1 : (d.em p).testBit r = false :=
      Nat.testBit_lt_two_pow (lt_of_lt_of_le (d.em_lt p) (Nat.pow_le_pow_right (by omega) hEr))
    simp [h1]

/-- For `E ≤ 4`, `mkPcol0 M (List.ofFn d.em) (List.ofFn d.pm)` satisfies `ColSpec` at depth
`0`. -/
theorem mkPcol0_spec {M E : ℕ} (hE : E ≤ 4) (d : Decomp M E) (ord : Fin 4 → Fin 4) :
    ColSpec d ord 0 (mkPcol0 M (List.ofFn d.em) (List.ofFn d.pm)) := by
  set em := List.ofFn d.em
  set pm := List.ofFn d.pm
  have hstep : ∀ (k : ℕ) (hk : k ≤ M) (q : Fin M) (b : ℕ) (hb : b < 16),
      (colAt ((List.range k).foldl (fun acc p ↦
        let c := Nat.lor (Nat.shiftLeft (em.getD p 0) 4) (pm.getD p 0)
        Nat.lor acc (Nat.shiftLeft c (Nat.shiftLeft p 4))) 0) q.1).testBit b =
      if q.1 < k then ((d.em q <<< 4) ||| d.pm q).testBit b else false := by
    intro k
    induction k with
    | zero => intro _ q b hb; rw [testBit_colAt hb]; simp
    | succ k ih =>
      intro hk q b hb
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, testBit_colAt hb]
      change (_ ||| (((em.getD k 0 <<< 4) ||| pm.getD k 0) <<< (k <<< 4))).testBit
        (16 * q.1 + b) = _
      rw [Nat.testBit_or, ← testBit_colAt hb, ih (by omega) q b hb,
        Nat.testBit_shiftLeft, show k <<< 4 = k * 2 ^ 4 from Nat.shiftLeft_eq k 4]
      have hk_lt : (em.getD k 0 <<< 4) ||| pm.getD k 0 < 2 ^ 16 := by
        have h1 : em.getD k 0 < 16 := by
          simpa [em, List.getD_eq_getElem?_getD, show k < M by omega] using
            lt_of_lt_of_le (d.em_lt ⟨k, by omega⟩) (Nat.pow_le_pow_right (by omega) hE)
        have h2 : pm.getD k 0 < 16 := by
          simpa [pm, List.getD_eq_getElem?_getD, show k < M by omega] using d.pm_lt ⟨k, by omega⟩
        exact Nat.or_lt_two_pow (by rw [Nat.shiftLeft_eq]; omega) (by omega)
      by_cases hqk : q.1 = k
      · rcases q with ⟨qv, hqv⟩
        simp only at hqk ⊢
        subst hqk
        simp only [lt_irrefl, ↓reduceIte, Bool.false_or, Nat.lt_succ_self,
          show 16 * qv + b ≥ qv * 2 ^ 4 by omega, decide_true, Bool.true_and,
          show 16 * qv + b - qv * 2 ^ 4 = b by omega]
        simp [em, pm, List.getD_eq_getElem?_getD, show qv < M by omega]
      · have hiff : q.1 < k + 1 ↔ q.1 < k := by omega
        simp only [hiff]
        by_cases hle : 16 * q.1 + b ≥ k * 2 ^ 4
        · have hge : 16 ≤ 16 * q.1 + b - k * 2 ^ 4 := by omega
          have h0 : ((em.getD k 0 <<< 4) ||| pm.getD k 0).testBit (16 * q.1 + b - k * 2 ^ 4) =
              false := Nat.testBit_lt_two_pow (lt_of_lt_of_le hk_lt
                (Nat.pow_le_pow_right (by omega) hge))
          rw [decide_eq_true hle, Bool.true_and, h0, Bool.or_false]
        · rw [decide_eq_false hle, Bool.false_and, Bool.or_false]
  intro q
  have hq : ∀ b < 16, (colAt (mkPcol0 M em pm) q.1).testBit b =
      ((d.em q <<< 4) ||| d.pm q).testBit b := fun b hb ↦ by
    simpa [mkPcol0, q.2] using hstep M le_rfl q b hb
  refine ⟨fun b hb ↦ ?_, fun b hb ↦ ?_, fun j hj ↦ by omega, fun b hb1 hb2 ↦ ?_⟩
  · rw [hq b (by omega), Nat.testBit_or, Nat.testBit_shiftLeft,
      decide_eq_false (show ¬(4 ≤ b) by omega)]
    simp
  · rw [hq (4 + b) (by omega), Nat.testBit_or, Nat.testBit_shiftLeft]
    have hpm0 : (d.pm q).testBit (4 + b) = false :=
      Nat.testBit_lt_two_pow (lt_of_lt_of_le (d.pm_lt q)
        (Nat.pow_le_pow_right (by omega) (by omega)))
    simp [hpm0]
  · rw [hq b hb2, Nat.testBit_or, Nat.testBit_shiftLeft]
    have hem0 : (d.em q).testBit (b - 4) = false :=
      Nat.testBit_lt_two_pow (lt_of_lt_of_le (d.em_lt q)
        (Nat.pow_le_pow_right (by omega) (by omega)))
    have hpm0 : (d.pm q).testBit b = false :=
      Nat.testBit_lt_two_pow (lt_of_lt_of_le (d.pm_lt q)
        (Nat.pow_le_pow_right (by omega) (by omega)))
    simp [hem0, hpm0]

/-- `mkAdjBase M E (List.ofFn d.em)` satisfies `AdjSpec` at depth `0`. -/
theorem mkAdjBase_spec {M E : ℕ} {hME : M = 9 + E} (d : Decomp M E)
    (ord : Fin 4 → Fin 4) :
    AdjSpec hME d ord 0 (mkAdjBase M E (List.ofFn d.em)) := by
  set em := List.ofFn d.em
  have hinner : ∀ (r k : ℕ) (hk : k ≤ M) (q : ℕ),
      ((List.range k).foldl (fun m q' ↦
        if Nat.beq (Nat.land (Nat.shiftRight (em.getD q' 0) r) 1) 0 then m
        else Nat.lor m (Nat.shiftLeft 1 q')) 0).testBit q =
      if hq : q < k then (d.em ⟨q, by omega⟩).testBit r else false := by
    intro r k
    induction k with
    | zero => intro _ q; simp
    | succ k ih =>
      intro hk q
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      have hbit0 : Nat.beq (Nat.land (Nat.shiftRight (em.getD k 0) r) 1) 0 =
          !(d.em ⟨k, by omega⟩).testBit r := by
        rw [Nat.testBit_eq_decide_div_mod_eq, ← Nat.shiftRight_eq_div_pow]
        change (((em.getD k 0 >>> r) &&& 1) == 0) = _
        have hget : em.getD k 0 = d.em ⟨k, by omega⟩ := by
          simp [em, List.getD_eq_getElem?_getD, show k < M by omega]
        rw [hget, Nat.and_one_is_mod]
        have : (d.em ⟨k, by omega⟩ >>> r) % 2 < 2 := Nat.mod_lt _ (by omega)
        interval_cases ((d.em ⟨k, by omega⟩ >>> r) % 2) <;> rfl
      rw [hbit0]
      by_cases hqk : q = k
      · subst hqk
        cases htb : (d.em ⟨q, by omega⟩).testBit r
        · simp only [Bool.not_false, ↓reduceIte, Nat.lt_succ_self, ↓reduceDIte]
          rw [ih (by omega) q, htb]
          simp
        · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, Nat.lt_succ_self, ↓reduceDIte]
          rw [htb]
          change ((List.foldl _ 0 (List.range q)) ||| (1 <<< q)).testBit q = true
          rw [Nat.testBit_or, Nat.testBit_shiftLeft]
          simp
      · have hiff : q < k + 1 ↔ q < k := by omega
        cases htb : (d.em ⟨k, by omega⟩).testBit r
        · simp only [Bool.not_false, ↓reduceIte]
          rw [ih (by omega) q]
          by_cases hq : q < k <;> simp [hq, hiff]
        · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          change ((List.foldl _ 0 (List.range k)) ||| (1 <<< k)).testBit q = _
          rw [Nat.testBit_or, ih (by omega) q, Nat.testBit_shiftLeft]
          have hbitk : (decide (q ≥ k) && (1 : ℕ).testBit (q - k)) = false := by
            by_cases hle : q ≥ k
            · have hpos : q - k ≠ 0 := by omega
              rw [decide_eq_true hle, Bool.true_and]
              exact Bool.eq_false_iff.mpr fun h ↦
                hpos ((Nat.testBit_one_eq_true_iff_self_eq_zero).mp h)
            · rw [decide_eq_false hle, Bool.false_and]
          rw [hbitk, Bool.or_false]
          by_cases hq : q < k <;> simp [hq, hiff]
  have hinner_lt : ∀ (r k : ℕ) (hk : k ≤ M),
      (List.range k).foldl (fun m q' ↦
        if Nat.beq (Nat.land (Nat.shiftRight (em.getD q' 0) r) 1) 0 then m
        else Nat.lor m (Nat.shiftLeft 1 q')) 0 < 2 ^ (M + 4) := by
    intro r k
    induction k with
    | zero => intro _; simp
    | succ k ih =>
      intro hk
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      split
      · exact ih (by omega)
      · exact Nat.or_lt_two_pow (ih (by omega))
          (by change 1 <<< k < 2 ^ (M + 4); rw [Nat.shiftLeft_eq, one_mul]
              exact Nat.pow_lt_pow_right (by omega) (by omega))
  have houter : ∀ (k : ℕ) (hk : k ≤ E) (p l : Fin (M + 4)),
      ((List.range k).foldl (fun acc r ↦
        let lm := (List.range M).foldl (fun m q ↦
          if Nat.beq (Nat.land (Nat.shiftRight (em.getD q 0) r) 1) 0 then m
          else Nat.lor m (Nat.shiftLeft 1 q)) 0
        Nat.lor acc (Nat.shiftLeft lm (Nat.mul (M + 4) (Nat.add 13 r))))
          (Nat.shiftLeft 0xf M)).testBit ((M + 4) * l.1 + p.1) =
      if l.1 = 0 ∨ (13 ≤ l.1 ∧ l.1 < 13 + k) then decompInc hME d p l else false := by
    intro k
    induction k with
    | zero =>
      intro _ p l
      simp only [List.range_zero, List.foldl_nil, Nat.add_zero, show ¬(13 ≤ l.1 ∧ l.1 < 13) by
        omega, or_false]
      change (15 <<< M).testBit ((M + 4) * l.1 + p.1) = _
      rw [Nat.testBit_shiftLeft]
      by_cases hl0 : l.1 = 0
      · simp only [hl0, mul_zero, zero_add, ↓reduceIte, decompInc_def]
        by_cases hp : M ≤ p.1
        · have hsub : p.1 - M < 4 := by omega
          have h15 : (15 : ℕ).testBit (p.1 - M) = true := by
            interval_cases (p.1 - M) <;> decide
          simp [hp, h15]
        · simp [hp]
      · simp only [hl0, ↓reduceIte]
        have hle1 : M + 4 ≤ (M + 4) * l.1 := Nat.le_mul_of_pos_right _ (by omega)
        have hge : 4 ≤ (M + 4) * l.1 + p.1 - M := by omega
        by_cases hle : M ≤ (M + 4) * l.1 + p.1
        · have h0 := Nat.testBit_lt_two_pow (lt_of_lt_of_le (show (15 : ℕ) < 2 ^ 4 by norm_num)
            (Nat.pow_le_pow_right (by omega) hge))
          simp [hle, h0]
        · simp [hle]
    | succ k ih =>
      intro hk p l
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      change (_ ||| (_ <<< ((M + 4) * (13 + k)))).testBit ((M + 4) * l.1 + p.1) = _
      rw [Nat.testBit_or, ih (by omega) p l, Nat.testBit_shiftLeft]
      by_cases hlk : l.1 = 13 + k
      · have hle : (M + 4) * l.1 + p.1 ≥ (M + 4) * (13 + k) := by rw [hlk]; omega
        have hsub : (M + 4) * l.1 + p.1 - (M + 4) * (13 + k) = p.1 := by rw [hlk]; omega
        simp only [show ¬(l.1 = 0 ∨ 13 ≤ l.1 ∧ l.1 < 13 + k) by omega,
          show l.1 = 0 ∨ 13 ≤ l.1 ∧ l.1 < 13 + (k + 1) by omega, ↓reduceIte, Bool.false_or,
          hle, decide_true, Bool.true_and, hsub, hinner k M le_rfl p.1]
        simp only [decompInc_def, hlk, show 13 + k ≠ 0 by omega, show ¬(13 + k < 13) by omega,
          ↓reduceIte, ↓reduceDIte, Nat.add_sub_cancel_left]
      · have hiff : (l.1 = 0 ∨ 13 ≤ l.1 ∧ l.1 < 13 + (k + 1)) ↔
            (l.1 = 0 ∨ 13 ≤ l.1 ∧ l.1 < 13 + k) := by omega
        simp only [hiff]
        by_cases hle : (M + 4) * l.1 + p.1 ≥ (M + 4) * (13 + k)
        · have hgt : 13 + k < l.1 := by
            by_contra hle'
            have : (M + 4) * l.1 + p.1 < (M + 4) * (13 + k) := by
              have hp := p.2; have h1 : l.1 + 1 ≤ 13 + k := by omega
              calc (M + 4) * l.1 + p.1 < (M + 4) * l.1 + (M + 4) := by omega
                _ = (M + 4) * (l.1 + 1) := by ring
                _ ≤ (M + 4) * (13 + k) := Nat.mul_le_mul_left _ h1
            omega
          have hge : M + 4 ≤ (M + 4) * l.1 + p.1 - (M + 4) * (13 + k) := by
            have h1 : (13 + k) + 1 ≤ l.1 := by omega
            have h2 : (M + 4) * (13 + k) + (M + 4) ≤ (M + 4) * l.1 := by
              calc (M + 4) * (13 + k) + (M + 4) = (M + 4) * ((13 + k) + 1) := by ring
                _ ≤ (M + 4) * l.1 := Nat.mul_le_mul_left _ h1
            omega
          have h0 : ((List.range M).foldl (fun m q ↦
              if Nat.beq (Nat.land (Nat.shiftRight (em.getD q 0) k) 1) 0 then m
              else Nat.lor m (Nat.shiftLeft 1 q)) 0).testBit
              ((M + 4) * l.1 + p.1 - (M + 4) * (13 + k)) = false :=
            Nat.testBit_lt_two_pow (lt_of_lt_of_le (hinner_lt k M le_rfl)
              (Nat.pow_le_pow_right (by omega) hge))
          rw [decide_eq_true hle, Bool.true_and, h0, Bool.or_false]
        · rw [decide_eq_false hle, Bool.false_and, Bool.or_false]
  intro p l
  have h1 := houter E le_rfl p l
  have hiff : (l.1 = 0 ∨ 13 ≤ l.1 ∧ l.1 < 13 + E) ↔
      (l.1 = 0 ∨ 13 ≤ l.1 ∨ ∃ j : Fin 4, j.1 < 0 ∧ (l.1 - 1) / 3 = (ord j).1) := by
    have := l.2; omega
  unfold mkAdjBase
  dsimp only
  rw [h1]
  by_cases hcond : l.1 = 0 ∨ 13 ≤ l.1 ∧ l.1 < 13 + E
  · simp only [hcond, hiff.mp hcond, ↓reduceIte]
  · simp only [hcond, mt hiff.mpr hcond, ↓reduceIte]

/-- `fptsList M (List.ofFn d.pm) F.1` is strictly ascending, has length `9`, and contains
exactly the points `q : Fin M` with `(d.pm q).testBit F.1 = false`. -/
theorem fptsList_spec {M E : ℕ} {hME : M = 9 + E} (d : Decomp M E) (F : Fin 4) :
    let pts := fptsList M (List.ofFn d.pm) F.1
    pts.Pairwise (· < ·) ∧ pts.length = 9 ∧
      ∀ q : Fin M, q.1 ∈ pts ↔ (d.pm q).testBit F.1 = false := by
  set pm := List.ofFn d.pm
  have hbit0 : ∀ q : Fin M,
      Nat.beq (Nat.land (Nat.shiftRight (pm.getD q.1 0) F.1) 1) 0 =
        !(d.pm q).testBit F.1 := by
    intro q
    rw [Nat.testBit_eq_decide_div_mod_eq, ← Nat.shiftRight_eq_div_pow]
    change (((pm.getD q.1 0 >>> F.1) &&& 1) == 0) = _
    have hget : pm.getD q.1 0 = d.pm q := by
      simp [pm, List.getD_eq_getElem?_getD, q.2]
    rw [hget, Nat.and_one_is_mod]
    have : (d.pm q >>> F.1) % 2 < 2 := Nat.mod_lt _ (by omega)
    interval_cases ((d.pm q >>> F.1) % 2) <;> rfl
  have hpw : (fptsList M pm F.1).Pairwise (· < ·) :=
    List.Pairwise.filter _ List.pairwise_lt_range
  have hmem : ∀ q : Fin M, q.1 ∈ fptsList M pm F.1 ↔ (d.pm q).testBit F.1 = false := by
    intro q
    simp only [fptsList, List.mem_filter, List.mem_range, q.2, true_and, hbit0 q,
      Bool.not_eq_true']
  have hlen : (fptsList M pm F.1).length = 9 := by
    have hnodup : (fptsList M pm F.1).Nodup := hpw.imp (fun h ↦ ne_of_lt h)
    have hcard_eq : (fptsList M pm F.1).toFinset.card =
        (Finset.univ.filter fun q : Fin M ↦ (d.pm q).testBit F.1 = false).card := by
      refine Finset.card_bij (fun x hx ↦ ⟨x, ?_⟩) ?_ (fun _ _ _ _ h ↦ congrArg Fin.val h) ?_
      · exact List.mem_range.mp (List.mem_filter.mp (List.mem_toFinset.mp hx)).1
      · intro x hx
        have hlt := List.mem_range.mp (List.mem_filter.mp (List.mem_toFinset.mp hx)).1
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact (hmem ⟨x, hlt⟩).mp (List.mem_toFinset.mp hx)
      · intro q hq
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq
        exact ⟨q.1, List.mem_toFinset.mpr ((hmem q).mpr hq), rfl⟩
    rw [← List.toFinset_card_of_nodup hnodup, hcard_eq]
    have hmiss := d.fam_miss_card hME F
    have hsum : (Finset.univ.filter fun q : Fin M ↦ (d.pm q).testBit F.1 = false).card +
        (Finset.univ.filter fun q : Fin M ↦ (d.pm q).testBit F.1 = true).card = M := by
      have hdisj : Disjoint (Finset.univ.filter fun q : Fin M ↦ (d.pm q).testBit F.1 = false)
          (Finset.univ.filter fun q : Fin M ↦ (d.pm q).testBit F.1 = true) :=
        Finset.disjoint_filter.mpr fun q _ hf ht ↦ by rw [hf] at ht; cases ht
      have hunion : (Finset.univ.filter fun q : Fin M ↦ (d.pm q).testBit F.1 = false) ∪
          (Finset.univ.filter fun q : Fin M ↦ (d.pm q).testBit F.1 = true) = Finset.univ := by
        ext q; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
        cases (d.pm q).testBit F.1 <;> simp
      rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fin]
    omega
  exact ⟨hpw, hlen, hmem⟩

end InvariantSpecs

end PaperLib.PointConfiguration
