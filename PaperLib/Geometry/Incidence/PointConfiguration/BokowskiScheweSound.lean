module

public import PaperLib.Geometry.Incidence.PointConfiguration.BokowskiScheweCanon
public import PaperLib.Geometry.Incidence.PointConfiguration.BokowskiScheweLeaf17
public import PaperLib.Geometry.Incidence.PointConfiguration.BokowskiScheweTypes

/-!
# Triple-Partition Backtrack Verifier and Soundness

This module defines the computable depth-`4` triple-partition backtrack verifier
`checkParts9Sym` / `checkMCore` over `Decomp M E` (`M = 9 + E`, `E ≤ 4`) and proves its general
soundness theorems (`checkMCore_sound`, `not_decompGood_of_checkMCore`), together with the
specializations `checkM16`, `checkM17Mask`, `checkM17`, `not_decompGood_of_checkM16`,
`not_decompGood_of_checkM17`, and `not_decompGood_of_checkM17Split` for `(16_4)` and `(17_4)`
configurations.

## References

- J. Bokowski and L. Schewe, *There are no realizable `15_4`- and `16_4`-configurations*,
  Rev. Roumaine Math. Pures Appl. **50** (2005), 483–493.
- J. Bokowski and L. Schewe, *On the finite set of missing geometric configurations `(n_4)`*,
  Computational Geometry **46** (2013), 532–540, DOI `10.1016/j.comgeo.2011.11.001`.
-/

public section

namespace PaperLib.PointConfiguration

section BacktrackCore

/-! ## 1. Triple-Partition Backtrack Verifier and General Soundness -/

/-- Sentinel index returned by `findPred` when no smaller point shares the same color
(`M ≤ 13 < 15`). -/
@[expose] def noPredSentinel : ℕ := 15

/-- Full `28`-bit mask (`2 ^ 28 - 1`) covering all `28 = C(8, 2)` depth-`0` triple-pair
branches of `checkParts9Sym`. -/
@[expose] def allBranchMask28 : ℕ := 0xfffffff

/-- Enumerate all `28 × 10 = 280` canonical partitions of `9` sorted points `v0 < ... < v8`
into three triples `(t0, t1, t2)` with `v0 ∈ t0`, breaking point-color symmetries via `findPred`
and updating `forb` and `pcol` at `depth` (unless `isLeaf = true`). -/
@[expose] def checkParts9Sym (forb pcol depth : ℕ)
    (v0 v1 v2 v3 v4 v5 v6 v7 v8 : ℕ) (isLeaf : Bool) (mask : ℕ)
    (cont : ℕ → ℕ → ℕ → ℕ → ℕ → List ℕ → Option (List ℕ))
    (st : List ℕ) : Option (List ℕ) :=
  let b0 := Nat.shiftLeft 1 v0; let b1 := Nat.shiftLeft 1 v1; let b2 := Nat.shiftLeft 1 v2
  let b3 := Nat.shiftLeft 1 v3; let b4 := Nat.shiftLeft 1 v4; let b5 := Nat.shiftLeft 1 v5
  let b6 := Nat.shiftLeft 1 v6; let b7 := Nat.shiftLeft 1 v7; let b8 := Nat.shiftLeft 1 v8
  let f0 := forbAt forb v0; let f1 := forbAt forb v1; let f2 := forbAt forb v2
  let f3 := forbAt forb v3; let f4 := forbAt forb v4; let f5 := forbAt forb v5
  let f6 := forbAt forb v6; let f7 := forbAt forb v7
  let pts := [v0, v1, v2, v3, v4, v5, v6, v7, v8]
  let pr1 := findPred pcol pts v1; let pr2 := findPred pcol pts v2
  let pr3 := findPred pcol pts v3; let pr4 := findPred pcol pts v4
  let pr5 := findPred pcol pts v5; let pr6 := findPred pcol pts v6
  let pr7 := findPred pcol pts v7; let pr8 := findPred pcol pts v8
  let step (bitIdx p1 bp1 fp1 prp1 p2 bp2 prp2
      u0 bu0 fu0 u1 bu1 fu1 u2 bu2 fu2 u3 bu3 fu3 u4 bu4 fu4 u5 bu5 : ℕ)
      (st : List ℕ) : Option (List ℕ) :=
    if Nat.beq (Nat.land mask (Nat.shiftLeft 1 bitIdx)) 0 then some st
    else if (!Nat.beq prp1 noPredSentinel && !Nat.beq prp1 v0) ||
       (!Nat.beq prp2 noPredSentinel && !Nat.beq prp2 v0 && !Nat.beq prp2 p1) ||
       !Nat.beq (Nat.land fp1 bp2) 0 then some st
    else
      let t0 := Nat.lor b0 (Nat.lor bp1 bp2)
      let vsym (t1 _t2 : ℕ) : Bool :=
        okPair v1 pr1 t0 t1 && okPair v2 pr2 t0 t1 && okPair v3 pr3 t0 t1 &&
        okPair v4 pr4 t0 t1 && okPair v5 pr5 t0 t1 && okPair v6 pr6 t0 t1 &&
        okPair v7 pr7 t0 t1 && okPair v8 pr8 t0 t1
      check6Sym u0 bu0 u1 bu1 u2 bu2 u3 bu3 u4 bu4 u5 bu5 fu0 fu1 fu2 fu3 fu4 vsym
        (fun q0 q1 q2 t1 s0 s1 s2 t2 st2 ↦
          if isLeaf then cont forb pcol t0 t1 t2 st2
          else
            let nf := addForb3 (addForb3 (addForb3 forb v0 p1 p2 t0) q0 q1 q2 t1) s0 s1 s2 t2
            let nc := updCol3 (updCol3 (updCol3 pcol depth v0 p1 p2 1) depth q0 q1 q2 2)
              depth s0 s1 s2 3
            cont nf nc t0 t1 t2 st2) st
  let r1 (st : List ℕ) :=
    if Nat.beq (Nat.land f0 b1) 0 then
      Option.bind (if Nat.beq (Nat.land f0 b2) 0 then
        step 0 v1 b1 f1 pr1 v2 b2 pr2 v3 b3 f3 v4 b4 f4 v5 b5 f5 v6 b6 f6 v7 b7 f7 v8 b8 st
        else some st) fun st ↦
      Option.bind (if Nat.beq (Nat.land f0 b3) 0 then
        step 1 v1 b1 f1 pr1 v3 b3 pr3 v2 b2 f2 v4 b4 f4 v5 b5 f5 v6 b6 f6 v7 b7 f7 v8 b8 st
        else some st) fun st ↦
      Option.bind (if Nat.beq (Nat.land f0 b4) 0 then
        step 2 v1 b1 f1 pr1 v4 b4 pr4 v2 b2 f2 v3 b3 f3 v5 b5 f5 v6 b6 f6 v7 b7 f7 v8 b8 st
        else some st) fun st ↦
      Option.bind (if Nat.beq (Nat.land f0 b5) 0 then
        step 3 v1 b1 f1 pr1 v5 b5 pr5 v2 b2 f2 v3 b3 f3 v4 b4 f4 v6 b6 f6 v7 b7 f7 v8 b8 st
        else some st) fun st ↦
      Option.bind (if Nat.beq (Nat.land f0 b6) 0 then
        step 4 v1 b1 f1 pr1 v6 b6 pr6 v2 b2 f2 v3 b3 f3 v4 b4 f4 v5 b5 f5 v7 b7 f7 v8 b8 st
        else some st) fun st ↦
      Option.bind (if Nat.beq (Nat.land f0 b7) 0 then
        step 5 v1 b1 f1 pr1 v7 b7 pr7 v2 b2 f2 v3 b3 f3 v4 b4 f4 v5 b5 f5 v6 b6 f6 v8 b8 st
        else some st) fun st ↦
      if Nat.beq (Nat.land f0 b8) 0 then
        step 6 v1 b1 f1 pr1 v8 b8 pr8 v2 b2 f2 v3 b3 f3 v4 b4 f4 v5 b5 f5 v6 b6 f6 v7 b7 st
      else some st
    else some st
  let r2 (st : List ℕ) :=
    if Nat.beq (Nat.land f0 b2) 0 then
      Option.bind (if Nat.beq (Nat.land f0 b3) 0 then
        step 7 v2 b2 f2 pr2 v3 b3 pr3 v1 b1 f1 v4 b4 f4 v5 b5 f5 v6 b6 f6 v7 b7 f7 v8 b8 st
        else some st) fun st ↦
      Option.bind (if Nat.beq (Nat.land f0 b4) 0 then
        step 8 v2 b2 f2 pr2 v4 b4 pr4 v1 b1 f1 v3 b3 f3 v5 b5 f5 v6 b6 f6 v7 b7 f7 v8 b8 st
        else some st) fun st ↦
      Option.bind (if Nat.beq (Nat.land f0 b5) 0 then
        step 9 v2 b2 f2 pr2 v5 b5 pr5 v1 b1 f1 v3 b3 f3 v4 b4 f4 v6 b6 f6 v7 b7 f7 v8 b8 st
        else some st) fun st ↦
      Option.bind (if Nat.beq (Nat.land f0 b6) 0 then
        step 10 v2 b2 f2 pr2 v6 b6 pr6 v1 b1 f1 v3 b3 f3 v4 b4 f4 v5 b5 f5 v7 b7 f7 v8 b8 st
        else some st) fun st ↦
      Option.bind (if Nat.beq (Nat.land f0 b7) 0 then
        step 11 v2 b2 f2 pr2 v7 b7 pr7 v1 b1 f1 v3 b3 f3 v4 b4 f4 v5 b5 f5 v6 b6 f6 v8 b8 st
        else some st) fun st ↦
      if Nat.beq (Nat.land f0 b8) 0 then
        step 12 v2 b2 f2 pr2 v8 b8 pr8 v1 b1 f1 v3 b3 f3 v4 b4 f4 v5 b5 f5 v6 b6 f6 v7 b7 st
      else some st
    else some st
  let r3 (st : List ℕ) :=
    if Nat.beq (Nat.land f0 b3) 0 then
      Option.bind (if Nat.beq (Nat.land f0 b4) 0 then
        step 13 v3 b3 f3 pr3 v4 b4 pr4 v1 b1 f1 v2 b2 f2 v5 b5 f5 v6 b6 f6 v7 b7 f7 v8 b8 st
        else some st) fun st ↦
      Option.bind (if Nat.beq (Nat.land f0 b5) 0 then
        step 14 v3 b3 f3 pr3 v5 b5 pr5 v1 b1 f1 v2 b2 f2 v4 b4 f4 v6 b6 f6 v7 b7 f7 v8 b8 st
        else some st) fun st ↦
      Option.bind (if Nat.beq (Nat.land f0 b6) 0 then
        step 15 v3 b3 f3 pr3 v6 b6 pr6 v1 b1 f1 v2 b2 f2 v4 b4 f4 v5 b5 f5 v7 b7 f7 v8 b8 st
        else some st) fun st ↦
      Option.bind (if Nat.beq (Nat.land f0 b7) 0 then
        step 16 v3 b3 f3 pr3 v7 b7 pr7 v1 b1 f1 v2 b2 f2 v4 b4 f4 v5 b5 f5 v6 b6 f6 v8 b8 st
        else some st) fun st ↦
      if Nat.beq (Nat.land f0 b8) 0 then
        step 17 v3 b3 f3 pr3 v8 b8 pr8 v1 b1 f1 v2 b2 f2 v4 b4 f4 v5 b5 f5 v6 b6 f6 v7 b7 st
      else some st
    else some st
  let r4 (st : List ℕ) :=
    if Nat.beq (Nat.land f0 b4) 0 then
      Option.bind (if Nat.beq (Nat.land f0 b5) 0 then
        step 18 v4 b4 f4 pr4 v5 b5 pr5 v1 b1 f1 v2 b2 f2 v3 b3 f3 v6 b6 f6 v7 b7 f7 v8 b8 st
        else some st) fun st ↦
      Option.bind (if Nat.beq (Nat.land f0 b6) 0 then
        step 19 v4 b4 f4 pr4 v6 b6 pr6 v1 b1 f1 v2 b2 f2 v3 b3 f3 v5 b5 f5 v7 b7 f7 v8 b8 st
        else some st) fun st ↦
      Option.bind (if Nat.beq (Nat.land f0 b7) 0 then
        step 20 v4 b4 f4 pr4 v7 b7 pr7 v1 b1 f1 v2 b2 f2 v3 b3 f3 v5 b5 f5 v6 b6 f6 v8 b8 st
        else some st) fun st ↦
      if Nat.beq (Nat.land f0 b8) 0 then
        step 21 v4 b4 f4 pr4 v8 b8 pr8 v1 b1 f1 v2 b2 f2 v3 b3 f3 v5 b5 f5 v6 b6 f6 v7 b7 st
      else some st
    else some st
  let r5 (st : List ℕ) :=
    if Nat.beq (Nat.land f0 b5) 0 then
      Option.bind (if Nat.beq (Nat.land f0 b6) 0 then
        step 22 v5 b5 f5 pr5 v6 b6 pr6 v1 b1 f1 v2 b2 f2 v3 b3 f3 v4 b4 f4 v7 b7 f7 v8 b8 st
        else some st) fun st ↦
      Option.bind (if Nat.beq (Nat.land f0 b7) 0 then
        step 23 v5 b5 f5 pr5 v7 b7 pr7 v1 b1 f1 v2 b2 f2 v3 b3 f3 v4 b4 f4 v6 b6 f6 v8 b8 st
        else some st) fun st ↦
      if Nat.beq (Nat.land f0 b8) 0 then
        step 24 v5 b5 f5 pr5 v8 b8 pr8 v1 b1 f1 v2 b2 f2 v3 b3 f3 v4 b4 f4 v6 b6 f6 v7 b7 st
      else some st
    else some st
  let r6 (st : List ℕ) :=
    if Nat.beq (Nat.land f0 b6) 0 then
      Option.bind (if Nat.beq (Nat.land f0 b7) 0 then
        step 25 v6 b6 f6 pr6 v7 b7 pr7 v1 b1 f1 v2 b2 f2 v3 b3 f3 v4 b4 f4 v5 b5 f5 v8 b8 st
        else some st) fun st ↦
      if Nat.beq (Nat.land f0 b8) 0 then
        step 26 v6 b6 f6 pr6 v8 b8 pr8 v1 b1 f1 v2 b2 f2 v3 b3 f3 v4 b4 f4 v5 b5 f5 v7 b7 st
      else some st
    else some st
  let r7 (st : List ℕ) :=
    if Nat.beq (Nat.land f0 b7) 0 then
      if Nat.beq (Nat.land f0 b8) 0 then
        step 27 v7 b7 f7 pr7 v8 b8 pr8 v1 b1 f1 v2 b2 f2 v3 b3 f3 v4 b4 f4 v5 b5 f5 v6 b6 st
      else some st
    else some st
  Option.bind (r1 st) fun st ↦ Option.bind (r2 st) fun st ↦ Option.bind (r3 st) fun st ↦
  Option.bind (r4 st) fun st ↦ Option.bind (r5 st) fun st ↦ Option.bind (r6 st) r7

/-- Generic depth-`4` triple-partition backtrack verifier for `n = M + 4` with a leaf checker
`chkLeaf` and depth-`0` branch mask `mask`. -/
@[expose] def checkMCore (M E : ℕ) (chkLeaf : ℕ → ℕ → ℕ → Bool)
    (em pm : List ℕ) (F0 F1 F2 F3 mask : ℕ) (wits : List ℕ) : Bool :=
  if !ordOk F0 F1 F2 F3 then false
  else
    let eForb := mkEForb M em
    let pcol0 := mkPcol0 M em pm
    let adjBase := mkAdjBase M E em
    let k0 := lineKey0 M E em pm
    let n := Nat.add M 4
    match fptsList M pm F0, fptsList M pm F1, fptsList M pm F2, fptsList M pm F3 with
    | [a0, a1, a2, a3, a4, a5, a6, a7, a8],
      [b0, b1, b2, b3, b4, b5, b6, b7, b8],
      [c0, c1, c2, c3, c4, c5, c6, c7, c8],
      [d0, d1, d2, d3, d4, d5, d6, d7, d8] =>
      let res :=
        checkParts9Sym eForb pcol0 0 a0 a1 a2 a3 a4 a5 a6 a7 a8 false mask
          (fun f1 pc1 t00 t01 t02 st1 ↦
            let adj1 := packTriples n M adjBase F0 t00 t01 t02
            checkParts9Sym f1 pc1 1 b0 b1 b2 b3 b4 b5 b6 b7 b8 false allBranchMask28
              (fun f2 pc2 t10 t11 t12 st2 ↦
                let adj2 := packTriples n M adj1 F1 t10 t11 t12
                checkParts9Sym f2 pc2 2 c0 c1 c2 c3 c4 c5 c6 c7 c8 false allBranchMask28
                  (fun f3 pc3 t20 t21 t22 st3 ↦
                    let adj3 := packTriples n M adj2 F2 t20 t21 t22
                    checkParts9Sym f3 pc3 3 d0 d1 d2 d3 d4 d5 d6 d7 d8 true allBranchMask28
                      (fun _ _ t30 t31 t32 st4 ↦
                        match st4 with
                        | [] => none
                        | w :: ws =>
                          let adj4 := packTriples n M adj3 F3 t30 t31 t32
                          if chkLeaf adj4 k0 w then some ws else none)
                      st3) st2) st1) wits
      match res with
      | some [] => true
      | _ => false
    | _, _, _, _ => false

private def t0BitIdx (v1 v2 v3 v4 v5 v6 v7 _v8 t0 : ℕ) : ℕ :=
  if t0.testBit v1 then
    if t0.testBit v2 then 0 else if t0.testBit v3 then 1 else if t0.testBit v4 then 2
    else if t0.testBit v5 then 3 else if t0.testBit v6 then 4 else if t0.testBit v7 then 5 else 6
  else if t0.testBit v2 then
    if t0.testBit v3 then 7 else if t0.testBit v4 then 8 else if t0.testBit v5 then 9
    else if t0.testBit v6 then 10 else if t0.testBit v7 then 11 else 12
  else if t0.testBit v3 then
    if t0.testBit v4 then 13 else if t0.testBit v5 then 14 else if t0.testBit v6 then 15
    else if t0.testBit v7 then 16 else 17
  else if t0.testBit v4 then
    if t0.testBit v5 then 18 else if t0.testBit v6 then 19 else if t0.testBit v7 then 20 else 21
  else if t0.testBit v5 then
    if t0.testBit v6 then 22 else if t0.testBit v7 then 23 else 24
  else if t0.testBit v6 then
    if t0.testBit v7 then 25 else 26
  else 27

private lemma t0BitIdx_lt (v1 v2 v3 v4 v5 v6 v7 v8 t0 : ℕ) :
    t0BitIdx v1 v2 v3 v4 v5 v6 v7 v8 t0 < 28 := by
  unfold t0BitIdx; split_ifs <;> omega

private lemma okPair_true_of_mono {M E : ℕ} {d : Decomp M E} {F : Fin 4} {pcol : ℕ}
    {pts : List ℕ} (hpts_lt : ∀ q ∈ pts, q < M)
    (hpts_pm : ∀ q : Fin M, q.1 ∈ pts ↔ (d.pm q).testBit F.1 = false)
    (hmono : ∀ y x : Fin M, (d.pm y).testBit F.1 = false → (d.pm x).testBit F.1 = false →
      y.1 < x.1 → colAt pcol y.1 = colAt pcol x.1 → tripleIdx d F y ≤ tripleIdx d F x)
    {x : ℕ} (hx : x ∈ pts) :
    okPair x (findPred pcol pts x) (d.triples F 0) (d.triples F 1) = true := by
  set y := findPred pcol pts x
  have hok : okPair x y (d.triples F 0) (d.triples F 1) =
      (if Nat.beq y 15 then true
       else
         let bx := Nat.shiftLeft 1 x
         let by_ := Nat.shiftLeft 1 y
         let ix := if !Nat.beq (Nat.land (d.triples F 0) bx) 0 then 0
           else if !Nat.beq (Nat.land (d.triples F 1) bx) 0 then 1 else 2
         let iy := if !Nat.beq (Nat.land (d.triples F 0) by_) 0 then 0
           else if !Nat.beq (Nat.land (d.triples F 1) by_) 0 then 1 else 2
         Nat.ble iy ix) := rfl
  rw [hok]
  by_cases hy15 : y = noPredSentinel
  · simp [hy15, noPredSentinel]
  · have hbeq : Nat.beq y 15 = false := by
      cases hc : Nat.beq y 15
      · rfl
      · exact absurd (Nat.beq_eq.mp hc) hy15
    simp only [hbeq, Bool.false_eq_true, ↓reduceIte]
    rcases findPred_spec pcol pts x hy15 with ⟨hy_mem, hy_lt, hy_col⟩
    have hxM : x < M := hpts_lt x hx
    have hyM : y < M := hpts_lt y hy_mem
    have hidx : ∀ q : Fin M,
        (if !Nat.beq (Nat.land (d.triples F 0) (Nat.shiftLeft 1 q.1)) 0 then 0
         else if !Nat.beq (Nat.land (d.triples F 1) (Nat.shiftLeft 1 q.1)) 0 then 1 else 2) =
        tripleIdx d F q := by
      intro q
      rw [tripleIdx_def]
      cases h0 : (d.triples F 0).testBit q.1
      · rw [nat_land_bit_eq_zero h0]
        cases h1 : (d.triples F 1).testBit q.1
        · rw [nat_land_bit_eq_zero h1]; rfl
        · rw [nat_land_bit_ne_zero h1]; rfl
      · rw [nat_land_bit_ne_zero h0]; rfl
    rw [hidx ⟨x, hxM⟩, hidx ⟨y, hyM⟩, Nat.ble_eq]
    exact hmono ⟨y, hyM⟩ ⟨x, hxM⟩ ((hpts_pm ⟨y, hyM⟩).mp hy_mem)
      ((hpts_pm ⟨x, hxM⟩).mp hx) hy_lt hy_col

private lemma filter_length_eq_card {M : ℕ} {pts : List ℕ} {t : ℕ}
    (hpw : pts.Pairwise (· < ·)) (hlt : ∀ q ∈ pts, q < M)
    (ht_sub : ∀ q : Fin M, t.testBit q.1 = true → q.1 ∈ pts) :
    (pts.filter fun q ↦ t.testBit q).length =
      (Finset.univ.filter fun q : Fin M ↦ t.testBit q.1 = true).card := by
  have hnodup : (pts.filter fun q ↦ t.testBit q).Nodup :=
    (hpw.imp fun h ↦ ne_of_lt h).filter _
  rw [← List.toFinset_card_of_nodup hnodup]
  refine Finset.card_bij (fun x hx ↦ ⟨x, hlt x (List.mem_filter.mp (List.mem_toFinset.mp hx)).1⟩)
    ?_ (fun _ _ _ _ h ↦ congrArg Fin.val h) ?_
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact (List.mem_filter.mp (List.mem_toFinset.mp hx)).2
  · intro q hq
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq
    exact ⟨q.1, List.mem_toFinset.mpr (List.mem_filter.mpr ⟨ht_sub q hq, hq⟩), rfl⟩

private lemma ite5_eq {α : Type*} (f : ℕ → α) {u0 u1 u2 u3 u4 u5 x y : ℕ}
    (hpw : [u0, u1, u2, u3, u4, u5].Pairwise (· < ·))
    (hx : x ∈ [u0, u1, u2, u3, u4, u5]) (hy : y ∈ [u0, u1, u2, u3, u4, u5]) (hlt : x < y) :
    (if x = u0 then f u0 else if x = u1 then f u1
     else if x = u2 then f u2 else if x = u3 then f u3 else f u4) = f x := by
  split_ifs with h0 h1 h2 h3
  · rw [h0]
  · rw [h1]
  · rw [h2]
  · rw [h3]
  · simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq_or_imp, forall_eq, List.Pairwise.nil, and_true] at hpw
    rcases hpw with ⟨⟨_, _, _, _, h05⟩, ⟨_, _, _, h15⟩, ⟨_, _, h25⟩, ⟨_, h35⟩, h45, _⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx hy
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    · exact absurd rfl h0
    · exact absurd rfl h1
    · exact absurd rfl h2
    · exact absurd rfl h3
    · rfl
    · exfalso
      rcases hy with rfl | rfl | rfl | rfl | rfl | rfl
      · exact lt_asymm h05 hlt
      · exact lt_asymm h15 hlt
      · exact lt_asymm h25 hlt
      · exact lt_asymm h35 hlt
      · exact lt_asymm h45 hlt
      · exact lt_irrefl _ hlt

private lemma triple_eq_of_three_bits {M : ℕ} {t a b c : ℕ}
    (ht_lt : t < 2 ^ M)
    (ht_card : (Finset.univ.filter fun q : Fin M ↦ t.testBit q.1 = true).card = 3)
    (haM : a < M) (hbM : b < M) (hcM : c < M) (hab : a < b) (hbc : b < c)
    (ha : t.testBit a = true) (hb : t.testBit b = true) (hc : t.testBit c = true) :
    t = Nat.lor (Nat.shiftLeft 1 a) (Nat.lor (Nat.shiftLeft 1 b) (Nat.shiftLeft 1 c)) := by
  have hcard_eq : ({⟨a, haM⟩, ⟨b, hbM⟩, ⟨c, hcM⟩} : Finset (Fin M)) =
      Finset.univ.filter fun q : Fin M ↦ t.testBit q.1 = true := by
    apply Finset.eq_of_subset_of_card_le
    · intro q hq
      simp only [Finset.mem_insert, Finset.mem_singleton] at hq
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rcases hq with rfl | rfl | rfl <;> assumption
    · rw [ht_card, Finset.card_insert_of_notMem, Finset.card_pair]
      · intro h; have := congrArg Fin.val h; dsimp only at this; omega
      · simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]; omega
  refine eq_tripleMask ht_lt haM hbM hcM fun q ↦ ?_
  have hmem_iff : t.testBit q.1 = true ↔ (q.1 = a ∨ q.1 = b ∨ q.1 = c) := by
    have := Finset.ext_iff.mp hcard_eq q
    simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_filter, Finset.mem_univ,
      true_and, Fin.ext_iff] at this
    exact this.symm
  cases hq : t.testBit q.1
  · have hne : ¬(q.1 = a ∨ q.1 = b ∨ q.1 = c) := fun h ↦ by rw [hmem_iff.mpr h] at hq; cases hq
    simp [hne]
  · simp [hmem_iff.mp hq]

/-- Key step lemma: if the canonicalized `d'` has `t0 = {v0, p1, p2}` and remaining 6 sorted
points `u0 < u1 < u2 < u3 < u4 < u5`, then the corresponding `step` call inside `checkParts9Sym`
evaluates to `none`. -/
private lemma checkParts9Sym_step_none {M E : ℕ} (hM : M ≤ 13)
    {d : Decomp M E} {ord : Fin 4 → Fin 4} (hord : Function.Injective ord)
    {depth forb pcol mask : ℕ} (hd : depth < 4) (isLeaf : Bool)
    (hforb : ForbSpec d ord depth forb) (hcol : ColSpec d ord depth pcol)
    {v0 v1 v2 v3 v4 v5 v6 v7 v8 : ℕ}
    (hpts_pw : [v0, v1, v2, v3, v4, v5, v6, v7, v8].Pairwise (· < ·))
    (hpts_lt : ∀ q ∈ [v0, v1, v2, v3, v4, v5, v6, v7, v8], q < M)
    (hpts_pm : ∀ q : Fin M,
      q.1 ∈ [v0, v1, v2, v3, v4, v5, v6, v7, v8] ↔ (d.pm q).testBit (ord ⟨depth, hd⟩).1 = false)
    (hmono : ∀ y x : Fin M, (d.pm y).testBit (ord ⟨depth, hd⟩).1 = false →
      (d.pm x).testBit (ord ⟨depth, hd⟩).1 = false → y.1 < x.1 →
      colAt pcol y.1 = colAt pcol x.1 →
      tripleIdx d (ord ⟨depth, hd⟩) y ≤ tripleIdx d (ord ⟨depth, hd⟩) x)
    (hv0_t0 : (d.triples (ord ⟨depth, hd⟩) 0).testBit v0 = true)
    (hu0_t1 : ∀ u0 : Fin M, (d.pm u0).testBit (ord ⟨depth, hd⟩).1 = false →
      (d.triples (ord ⟨depth, hd⟩) 0).testBit u0.1 = false →
      (∀ q : Fin M, (d.pm q).testBit (ord ⟨depth, hd⟩).1 = false →
        (d.triples (ord ⟨depth, hd⟩) 0).testBit q.1 = false → u0.1 ≤ q.1) →
      (d.triples (ord ⟨depth, hd⟩) 1).testBit u0.1 = true)
    {bitIdx p1 p2 u0 u1 u2 u3 u4 u5 : ℕ}
    (hmask_bit : mask.testBit bitIdx = true)
    (hp12 : p1 < p2)
    (hu_pw : [u0, u1, u2, u3, u4, u5].Pairwise (· < ·))
    (hsplit : ∀ q, q ∈ [v0, v1, v2, v3, v4, v5, v6, v7, v8] ↔
      q = v0 ∨ q = p1 ∨ q = p2 ∨ q ∈ [u0, u1, u2, u3, u4, u5])
    (hp1_t0 : (d.triples (ord ⟨depth, hd⟩) 0).testBit p1 = true)
    (hp2_t0 : (d.triples (ord ⟨depth, hd⟩) 0).testBit p2 = true)
    (hu_not0 : ∀ u ∈ [u0, u1, u2, u3, u4, u5], (d.triples (ord ⟨depth, hd⟩) 0).testBit u = false)
    {cont : ℕ → ℕ → ℕ → ℕ → ℕ → List ℕ → Option (List ℕ)}
    (hcont : ∀ nf nc st,
      (isLeaf = true ∨ (ForbSpec d ord (depth + 1) nf ∧
        (depth < 3 → ColSpec d ord (depth + 1) nc))) →
      cont nf nc (d.triples (ord ⟨depth, hd⟩) 0) (d.triples (ord ⟨depth, hd⟩) 1)
        (d.triples (ord ⟨depth, hd⟩) 2) st = none)
    (st : List ℕ) :
    let pts := [v0, v1, v2, v3, v4, v5, v6, v7, v8]
    let prp1 := findPred pcol pts p1
    let prp2 := findPred pcol pts p2
    (if Nat.beq (Nat.land mask (Nat.shiftLeft 1 bitIdx)) 0 then some st
     else if (!Nat.beq prp1 noPredSentinel && !Nat.beq prp1 v0) ||
        (!Nat.beq prp2 noPredSentinel && !Nat.beq prp2 v0 && !Nat.beq prp2 p1) ||
        !Nat.beq (Nat.land (forbAt forb p1) (Nat.shiftLeft 1 p2)) 0 then some st
     else
       let t0 := Nat.lor (Nat.shiftLeft 1 v0)
         (Nat.lor (Nat.shiftLeft 1 p1) (Nat.shiftLeft 1 p2))
       let vsym (t1 _t2 : ℕ) : Bool :=
         okPair v1 (findPred pcol pts v1) t0 t1 && okPair v2 (findPred pcol pts v2) t0 t1 &&
         okPair v3 (findPred pcol pts v3) t0 t1 && okPair v4 (findPred pcol pts v4) t0 t1 &&
         okPair v5 (findPred pcol pts v5) t0 t1 && okPair v6 (findPred pcol pts v6) t0 t1 &&
         okPair v7 (findPred pcol pts v7) t0 t1 && okPair v8 (findPred pcol pts v8) t0 t1
       check6Sym u0 (Nat.shiftLeft 1 u0) u1 (Nat.shiftLeft 1 u1) u2 (Nat.shiftLeft 1 u2)
         u3 (Nat.shiftLeft 1 u3) u4 (Nat.shiftLeft 1 u4) u5 (Nat.shiftLeft 1 u5)
         (forbAt forb u0) (forbAt forb u1) (forbAt forb u2) (forbAt forb u3) (forbAt forb u4)
         vsym
         (fun q0 q1 q2 t1 s0 s1 s2 t2 st2 ↦
           if isLeaf then cont forb pcol t0 t1 t2 st2
           else
             let nf := addForb3 (addForb3 (addForb3 forb v0 p1 p2 t0) q0 q1 q2 t1) s0 s1 s2 t2
             let nc := updCol3 (updCol3 (updCol3 pcol depth v0 p1 p2 1) depth q0 q1 q2 2)
               depth s0 s1 s2 3
             cont nf nc t0 t1 t2 st2) st) = none := by
  set F := ord ⟨depth, hd⟩
  set pts := [v0, v1, v2, v3, v4, v5, v6, v7, v8]
  have hv0_mem : v0 ∈ pts := by simp [pts]
  have hp1_mem : p1 ∈ pts := (hsplit p1).mpr (Or.inr (Or.inl rfl))
  have hp2_mem : p2 ∈ pts := (hsplit p2).mpr (Or.inr (Or.inr (Or.inl rfl)))
  have hv0_lt_all : ∀ q ∈ pts, q ≠ v0 → v0 < q := by
    have h1 := (List.pairwise_cons.mp hpts_pw).1
    intro q hq hne
    rcases List.mem_cons.mp hq with rfl | hq'
    · exact absurd rfl hne
    · exact h1 q hq'
  have hv0_lt_p1 : v0 < p1 := hv0_lt_all p1 hp1_mem (by
    intro h; subst h
    have ht0_sub : ∀ q : Fin M, (d.triples F 0).testBit q.1 = true → q.1 ∈ pts := fun q hq ↦
      (hpts_pm q).mpr ((d.triples_cover F q).mpr ⟨0, hq⟩)
    have hflt := filter_length_eq_card hpts_pw hpts_lt ht0_sub
    rw [d.triples_card F 0] at hflt
    have hle2 : (pts.filter fun q ↦ (d.triples F 0).testBit q).length ≤ 2 := by
      have hsub : (pts.filter fun q ↦ (d.triples F 0).testBit q).toFinset ⊆ {p1, p2} := by
        intro q hq
        have ⟨hq1, hq2⟩ := List.mem_filter.mp (List.mem_toFinset.mp hq)
        rcases (hsplit q).mp hq1 with rfl | rfl | rfl | hqu
        · simp
        · simp
        · simp
        · rw [hu_not0 q hqu] at hq2; cases hq2
      rw [← List.toFinset_card_of_nodup ((hpts_pw.imp fun h ↦ ne_of_lt h).filter _)]
      exact le_trans (Finset.card_le_card hsub) (Finset.card_le_two)
    omega)
  have ht0_eq : d.triples F 0 =
      Nat.lor (Nat.shiftLeft 1 v0) (Nat.lor (Nat.shiftLeft 1 p1) (Nat.shiftLeft 1 p2)) :=
    triple_eq_of_three_bits (d.triples_lt F 0) (d.triples_card F 0)
      (hpts_lt v0 hv0_mem) (hpts_lt p1 hp1_mem) (hpts_lt p2 hp2_mem)
      hv0_lt_p1 hp12 hv0_t0 hp1_t0 hp2_t0
  have ht0_iff : ∀ q : Fin M, (d.triples F 0).testBit q.1 =
      decide (q.1 = v0 ∨ q.1 = p1 ∨ q.1 = p2) := fun q ↦ by
    rw [ht0_eq, testBit_tripleMask]
  have hmask_false : Nat.beq (Nat.land mask (Nat.shiftLeft 1 bitIdx)) 0 = false :=
    nat_land_bit_ne_zero hmask_bit
  have hpr1_ok : (!Nat.beq (findPred pcol pts p1) noPredSentinel &&
      !Nat.beq (findPred pcol pts p1) v0) = false := by
    set y := findPred pcol pts p1
    by_cases hy15 : y = noPredSentinel
    · simp [hy15, noPredSentinel]
    · rcases findPred_spec pcol pts p1 hy15 with ⟨hy_mem, hy_lt, hy_col⟩
      change y < p1 at hy_lt
      have hle := hmono ⟨y, hpts_lt y hy_mem⟩ ⟨p1, hpts_lt p1 hp1_mem⟩
        ((hpts_pm _).mp hy_mem) ((hpts_pm _).mp hp1_mem) hy_lt hy_col
      have h0p1 : tripleIdx d F ⟨p1, hpts_lt p1 hp1_mem⟩ = 0 :=
        (tripleIdx_eq_zero_iff d F _).mpr hp1_t0
      have hy_t0 : (d.triples F 0).testBit y = true :=
        (tripleIdx_eq_zero_iff d F ⟨y, hpts_lt y hy_mem⟩).mp (by omega)
      have hy_eq : y = v0 := by
        have := ht0_iff ⟨y, hpts_lt y hy_mem⟩
        rw [hy_t0] at this
        rcases of_decide_eq_true this.symm with h | h | h
        · exact h
        · exact absurd h (ne_of_lt hy_lt)
        · exact absurd h (ne_of_lt (lt_trans hy_lt hp12))
      simp [hy_eq]
  have hpr2_ok : (!Nat.beq (findPred pcol pts p2) noPredSentinel &&
      !Nat.beq (findPred pcol pts p2) v0 &&
      !Nat.beq (findPred pcol pts p2) p1) = false := by
    set y := findPred pcol pts p2
    by_cases hy15 : y = noPredSentinel
    · simp [hy15, noPredSentinel]
    · rcases findPred_spec pcol pts p2 hy15 with ⟨hy_mem, hy_lt, hy_col⟩
      change y < p2 at hy_lt
      have hle := hmono ⟨y, hpts_lt y hy_mem⟩ ⟨p2, hpts_lt p2 hp2_mem⟩
        ((hpts_pm _).mp hy_mem) ((hpts_pm _).mp hp2_mem) hy_lt hy_col
      have h0p2 : tripleIdx d F ⟨p2, hpts_lt p2 hp2_mem⟩ = 0 :=
        (tripleIdx_eq_zero_iff d F _).mpr hp2_t0
      have hy_t0 : (d.triples F 0).testBit y = true :=
        (tripleIdx_eq_zero_iff d F ⟨y, hpts_lt y hy_mem⟩).mp (by omega)
      have hy_eq : y = v0 ∨ y = p1 := by
        have := ht0_iff ⟨y, hpts_lt y hy_mem⟩
        rw [hy_t0] at this
        rcases of_decide_eq_true this.symm with h | h | h
        · exact Or.inl h
        · exact Or.inr h
        · exact absurd h (ne_of_lt hy_lt)
      rcases hy_eq with h | h <;> simp [h]
  have hf12 : Nat.beq (Nat.land (forbAt forb p1) (Nat.shiftLeft 1 p2)) 0 = true :=
    nat_land_bit_eq_zero (forbSpec_false_of_same_triple hord hd hforb
      (p := ⟨p1, hpts_lt p1 hp1_mem⟩) (q := ⟨p2, hpts_lt p2 hp2_mem⟩)
      (fun h ↦ by have := congrArg Fin.val h; dsimp only at this; omega) hp1_t0 hp2_t0)
  dsimp only
  simp only [hmask_false, hpr1_ok, hpr2_ok, hf12, Bool.not_true, Bool.or_self,
    Bool.false_eq_true, ↓reduceIte, ← ht0_eq]
  have hu_mem_pts : ∀ u ∈ [u0, u1, u2, u3, u4, u5], u ∈ pts := fun u hu ↦
    (hsplit u).mpr (Or.inr (Or.inr (Or.inr hu)))
  have hu0_mem : u0 ∈ pts := hu_mem_pts u0 (by simp)
  have hu0_min : ∀ q : Fin M, (d.pm q).testBit F.1 = false →
      (d.triples F 0).testBit q.1 = false → u0 ≤ q.1 := by
    intro q hpm h0
    have hq_pts := (hpts_pm q).mpr hpm
    rcases (hsplit q.1).mp hq_pts with h | h | h | h
    · rw [h, hv0_t0] at h0; cases h0
    · rw [h, hp1_t0] at h0; cases h0
    · rw [h, hp2_t0] at h0; cases h0
    · rcases List.mem_cons.mp h with rfl | h'
      · exact le_rfl
      · exact le_of_lt ((List.pairwise_cons.mp hu_pw).1 q.1 h')
  have h10 : (d.triples F 1).testBit u0 = true :=
    hu0_t1 ⟨u0, hpts_lt u0 hu0_mem⟩ ((hpts_pm _).mp hu0_mem) (hu_not0 u0 (by simp)) hu0_min
  have h1_sub_u : ∀ q : Fin M, (d.triples F 1).testBit q.1 = true →
      q.1 ∈ [u0, u1, u2, u3, u4, u5] := by
    intro q hq
    have hq_pts := (hpts_pm q).mpr ((d.triples_cover F q).mpr ⟨1, hq⟩)
    rcases (hsplit q.1).mp hq_pts with h | h | h | h
    · exact absurd ⟨h ▸ hv0_t0, hq⟩ (d.triples_disj F 0 1 (by decide) q)
    · exact absurd ⟨h ▸ hp1_t0, hq⟩ (d.triples_disj F 0 1 (by decide) q)
    · exact absurd ⟨h ▸ hp2_t0, hq⟩ (d.triples_disj F 0 1 (by decide) q)
    · exact h
  have hcard1 : ([u0, u1, u2, u3, u4, u5].filter fun x ↦ (d.triples F 1).testBit x).length = 3 := by
    rw [filter_length_eq_card hu_pw (fun u hu ↦ hpts_lt u (hu_mem_pts u hu)) h1_sub_u,
      d.triples_card F 1]
  have hdisj_u : ∀ x ∈ [u0, u1, u2, u3, u4, u5],
      (d.triples F 2).testBit x = !(d.triples F 1).testBit x := by
    intro x hx
    have hxM := hpts_lt x (hu_mem_pts x hx)
    have hcov := (d.triples_cover F ⟨x, hxM⟩).mp ((hpts_pm ⟨x, hxM⟩).mp (hu_mem_pts x hx))
    rcases hcov with ⟨⟨kv, hkv⟩, hk⟩
    interval_cases kv
    · change (d.triples F 0).testBit x = true at hk
      rw [hu_not0 x hx] at hk; cases hk
    · change (d.triples F 1).testBit x = true at hk
      have h2 : (d.triples F 2).testBit x = false := by
        cases hc : (d.triples F 2).testBit x
        · rfl
        · exact absurd ⟨hk, hc⟩ (d.triples_disj F 1 2 (by decide) ⟨x, hxM⟩)
      simp [hk, h2]
    · change (d.triples F 2).testBit x = true at hk
      have h1 : (d.triples F 1).testBit x = false := by
        cases hc : (d.triples F 1).testBit x
        · rfl
        · exact absurd ⟨hc, hk⟩ (d.triples_disj F 1 2 (by decide) ⟨x, hxM⟩)
      simp [hk, h1]
  have hpair_u : ∀ x y, x ∈ [u0, u1, u2, u3, u4, u5] → y ∈ [u0, u1, u2, u3, u4, u5] → x < y →
      (((d.triples F 1).testBit x = true ∧ (d.triples F 1).testBit y = true) ∨
       ((d.triples F 2).testBit x = true ∧ (d.triples F 2).testBit y = true)) →
      (if x = u0 then forbAt forb u0 else if x = u1 then forbAt forb u1
       else if x = u2 then forbAt forb u2 else if x = u3 then forbAt forb u3
       else forbAt forb u4).testBit y = false := by
    intro x y hx hy hlt hsame
    have hxM := hpts_lt x (hu_mem_pts x hx)
    have hyM := hpts_lt y (hu_mem_pts y hy)
    have hne : (⟨x, hxM⟩ : Fin M) ≠ ⟨y, hyM⟩ := fun h ↦ by
      have := congrArg Fin.val h; dsimp only at this; omega
    rw [ite5_eq (forbAt forb) hu_pw hx hy hlt]
    rcases hsame with ⟨hx1, hy1⟩ | ⟨hx2, hy2⟩
    · exact forbSpec_false_of_same_triple hord hd hforb (k := 1)
        (p := ⟨x, hxM⟩) (q := ⟨y, hyM⟩) hne hx1 hy1
    · exact forbSpec_false_of_same_triple hord hd hforb (k := 2)
        (p := ⟨x, hxM⟩) (q := ⟨y, hyM⟩) hne hx2 hy2
  have ht1_eq : ∀ q1 q2, (d.triples F 1).testBit q1 = true → (d.triples F 1).testBit q2 = true →
      q1 ∈ [u1, u2, u3, u4, u5] → q2 ∈ [u1, u2, u3, u4, u5] → q1 < q2 →
      d.triples F 1 =
        Nat.lor (Nat.shiftLeft 1 u0) (Nat.lor (Nat.shiftLeft 1 q1) (Nat.shiftLeft 1 q2)) :=
    fun q1 q2 hq1 hq2 hq1m hq2m hq12 ↦
      triple_eq_of_three_bits (d.triples_lt F 1) (d.triples_card F 1)
        (hpts_lt u0 hu0_mem) (hpts_lt q1 (hu_mem_pts q1 (List.mem_cons_of_mem _ hq1m)))
        (hpts_lt q2 (hu_mem_pts q2 (List.mem_cons_of_mem _ hq2m)))
        ((List.pairwise_cons.mp hu_pw).1 q1 hq1m) hq12 h10 hq1 hq2
  have ht2_eq : ∀ s0 s1 s2, (d.triples F 2).testBit s0 = true → (d.triples F 2).testBit s1 = true →
      (d.triples F 2).testBit s2 = true → s0 ∈ [u1, u2, u3, u4, u5] → s1 ∈ [u1, u2, u3, u4, u5] →
      s2 ∈ [u1, u2, u3, u4, u5] → s0 < s1 → s1 < s2 →
      d.triples F 2 =
        Nat.lor (Nat.shiftLeft 1 s0) (Nat.lor (Nat.shiftLeft 1 s1) (Nat.shiftLeft 1 s2)) :=
    fun s0 s1 s2 hs0 hs1 hs2 hs0m hs1m hs2m hs01 hs12 ↦
      triple_eq_of_three_bits (d.triples_lt F 2) (d.triples_card F 2)
        (hpts_lt s0 (hu_mem_pts s0 (List.mem_cons_of_mem _ hs0m)))
        (hpts_lt s1 (hu_mem_pts s1 (List.mem_cons_of_mem _ hs1m)))
        (hpts_lt s2 (hu_mem_pts s2 (List.mem_cons_of_mem _ hs2m))) hs01 hs12 hs0 hs1 hs2
  have hvsym :
      (okPair v1 (findPred pcol pts v1) (d.triples F 0) (d.triples F 1) &&
       okPair v2 (findPred pcol pts v2) (d.triples F 0) (d.triples F 1) &&
       okPair v3 (findPred pcol pts v3) (d.triples F 0) (d.triples F 1) &&
       okPair v4 (findPred pcol pts v4) (d.triples F 0) (d.triples F 1) &&
       okPair v5 (findPred pcol pts v5) (d.triples F 0) (d.triples F 1) &&
       okPair v6 (findPred pcol pts v6) (d.triples F 0) (d.triples F 1) &&
       okPair v7 (findPred pcol pts v7) (d.triples F 0) (d.triples F 1) &&
       okPair v8 (findPred pcol pts v8) (d.triples F 0) (d.triples F 1)) = true := by
    simp only [Bool.and_eq_true]
    exact ⟨⟨⟨⟨⟨⟨⟨okPair_true_of_mono hpts_lt hpts_pm hmono (by simp [pts]),
      okPair_true_of_mono hpts_lt hpts_pm hmono (by simp [pts])⟩,
      okPair_true_of_mono hpts_lt hpts_pm hmono (by simp [pts])⟩,
      okPair_true_of_mono hpts_lt hpts_pm hmono (by simp [pts])⟩,
      okPair_true_of_mono hpts_lt hpts_pm hmono (by simp [pts])⟩,
      okPair_true_of_mono hpts_lt hpts_pm hmono (by simp [pts])⟩,
      okPair_true_of_mono hpts_lt hpts_pm hmono (by simp [pts])⟩,
      okPair_true_of_mono hpts_lt hpts_pm hmono (by simp [pts])⟩
  refine check6Sym_eq_none hu_pw hpair_u h10 hcard1 hdisj_u ht1_eq ht2_eq hvsym
    (fun qa qb sa sb sc st2 ht1_m ht2_m ↦ ?_) st
  cases isLeaf
  · simp only [Bool.false_eq_true, ↓reduceIte]
    have hq_iff : ∀ q : Fin M, (d.triples F 1).testBit q.1 =
        decide (q.1 = u0 ∨ q.1 = qa ∨ q.1 = qb) := fun q ↦ by
      rw [ht1_m, testBit_tripleMask]
    have hs_iff : ∀ q : Fin M, (d.triples F 2).testBit q.1 =
        decide (q.1 = sa ∨ q.1 = sb ∨ q.1 = sc) := fun q ↦ by
      rw [ht2_m, testBit_tripleMask]
    have hq0_b : (d.triples F 1).testBit u0 = true := by rw [ht1_m, testBit_tripleMask]; simp
    have hqa_b : (d.triples F 1).testBit qa = true := by rw [ht1_m, testBit_tripleMask]; simp
    have hqb_b : (d.triples F 1).testBit qb = true := by rw [ht1_m, testBit_tripleMask]; simp
    have hsa_b : (d.triples F 2).testBit sa = true := by rw [ht2_m, testBit_tripleMask]; simp
    have hsb_b : (d.triples F 2).testBit sb = true := by rw [ht2_m, testBit_tripleMask]; simp
    have hsc_b : (d.triples F 2).testBit sc = true := by rw [ht2_m, testBit_tripleMask]; simp
    exact hcont _ _ st2 (Or.inr ⟨forbSpec_step hM hd hforb rfl rfl rfl
      hv0_t0 hp1_t0 hp2_t0 hq0_b hqa_b hqb_b hsa_b hsb_b hsc_b,
      fun hd3 ↦ colSpec_step hd3 hcol ht0_iff hq_iff hs_iff⟩)
  · simp only [↓reduceIte]
    exact hcont forb pcol st2 (Or.inl rfl)

private lemma filter_len2_of_list8 {p : ℕ → Bool} {a1 a2 a3 a4 a5 a6 a7 a8 : ℕ}
    (hlen : ([a1, a2, a3, a4, a5, a6, a7, a8].filter p).length = 2) :
    (p a1 = true ∧ p a2 = true ∧ p a3 = false ∧ p a4 = false ∧
      p a5 = false ∧ p a6 = false ∧ p a7 = false ∧ p a8 = false) ∨
    (p a1 = true ∧ p a2 = false ∧ p a3 = true ∧ p a4 = false ∧
      p a5 = false ∧ p a6 = false ∧ p a7 = false ∧ p a8 = false) ∨
    (p a1 = true ∧ p a2 = false ∧ p a3 = false ∧ p a4 = true ∧
      p a5 = false ∧ p a6 = false ∧ p a7 = false ∧ p a8 = false) ∨
    (p a1 = true ∧ p a2 = false ∧ p a3 = false ∧ p a4 = false ∧
      p a5 = true ∧ p a6 = false ∧ p a7 = false ∧ p a8 = false) ∨
    (p a1 = true ∧ p a2 = false ∧ p a3 = false ∧ p a4 = false ∧
      p a5 = false ∧ p a6 = true ∧ p a7 = false ∧ p a8 = false) ∨
    (p a1 = true ∧ p a2 = false ∧ p a3 = false ∧ p a4 = false ∧
      p a5 = false ∧ p a6 = false ∧ p a7 = true ∧ p a8 = false) ∨
    (p a1 = true ∧ p a2 = false ∧ p a3 = false ∧ p a4 = false ∧
      p a5 = false ∧ p a6 = false ∧ p a7 = false ∧ p a8 = true) ∨
    (p a1 = false ∧ p a2 = true ∧ p a3 = true ∧ p a4 = false ∧
      p a5 = false ∧ p a6 = false ∧ p a7 = false ∧ p a8 = false) ∨
    (p a1 = false ∧ p a2 = true ∧ p a3 = false ∧ p a4 = true ∧
      p a5 = false ∧ p a6 = false ∧ p a7 = false ∧ p a8 = false) ∨
    (p a1 = false ∧ p a2 = true ∧ p a3 = false ∧ p a4 = false ∧
      p a5 = true ∧ p a6 = false ∧ p a7 = false ∧ p a8 = false) ∨
    (p a1 = false ∧ p a2 = true ∧ p a3 = false ∧ p a4 = false ∧
      p a5 = false ∧ p a6 = true ∧ p a7 = false ∧ p a8 = false) ∨
    (p a1 = false ∧ p a2 = true ∧ p a3 = false ∧ p a4 = false ∧
      p a5 = false ∧ p a6 = false ∧ p a7 = true ∧ p a8 = false) ∨
    (p a1 = false ∧ p a2 = true ∧ p a3 = false ∧ p a4 = false ∧
      p a5 = false ∧ p a6 = false ∧ p a7 = false ∧ p a8 = true) ∨
    (p a1 = false ∧ p a2 = false ∧ p a3 = true ∧ p a4 = true ∧
      p a5 = false ∧ p a6 = false ∧ p a7 = false ∧ p a8 = false) ∨
    (p a1 = false ∧ p a2 = false ∧ p a3 = true ∧ p a4 = false ∧
      p a5 = true ∧ p a6 = false ∧ p a7 = false ∧ p a8 = false) ∨
    (p a1 = false ∧ p a2 = false ∧ p a3 = true ∧ p a4 = false ∧
      p a5 = false ∧ p a6 = true ∧ p a7 = false ∧ p a8 = false) ∨
    (p a1 = false ∧ p a2 = false ∧ p a3 = true ∧ p a4 = false ∧
      p a5 = false ∧ p a6 = false ∧ p a7 = true ∧ p a8 = false) ∨
    (p a1 = false ∧ p a2 = false ∧ p a3 = true ∧ p a4 = false ∧
      p a5 = false ∧ p a6 = false ∧ p a7 = false ∧ p a8 = true) ∨
    (p a1 = false ∧ p a2 = false ∧ p a3 = false ∧ p a4 = true ∧
      p a5 = true ∧ p a6 = false ∧ p a7 = false ∧ p a8 = false) ∨
    (p a1 = false ∧ p a2 = false ∧ p a3 = false ∧ p a4 = true ∧
      p a5 = false ∧ p a6 = true ∧ p a7 = false ∧ p a8 = false) ∨
    (p a1 = false ∧ p a2 = false ∧ p a3 = false ∧ p a4 = true ∧
      p a5 = false ∧ p a6 = false ∧ p a7 = true ∧ p a8 = false) ∨
    (p a1 = false ∧ p a2 = false ∧ p a3 = false ∧ p a4 = true ∧
      p a5 = false ∧ p a6 = false ∧ p a7 = false ∧ p a8 = true) ∨
    (p a1 = false ∧ p a2 = false ∧ p a3 = false ∧ p a4 = false ∧
      p a5 = true ∧ p a6 = true ∧ p a7 = false ∧ p a8 = false) ∨
    (p a1 = false ∧ p a2 = false ∧ p a3 = false ∧ p a4 = false ∧
      p a5 = true ∧ p a6 = false ∧ p a7 = true ∧ p a8 = false) ∨
    (p a1 = false ∧ p a2 = false ∧ p a3 = false ∧ p a4 = false ∧
      p a5 = true ∧ p a6 = false ∧ p a7 = false ∧ p a8 = true) ∨
    (p a1 = false ∧ p a2 = false ∧ p a3 = false ∧ p a4 = false ∧
      p a5 = false ∧ p a6 = true ∧ p a7 = true ∧ p a8 = false) ∨
    (p a1 = false ∧ p a2 = false ∧ p a3 = false ∧ p a4 = false ∧
      p a5 = false ∧ p a6 = true ∧ p a7 = false ∧ p a8 = true) ∨
    (p a1 = false ∧ p a2 = false ∧ p a3 = false ∧ p a4 = false ∧
      p a5 = false ∧ p a6 = false ∧ p a7 = true ∧ p a8 = true) := by
  have h1 : ∀ b1 b2 b3 b4 b5 b6 b7 b8 : Bool,
      ([b1, b2, b3, b4, b5, b6, b7, b8].filter id).length = 2 →
      (b1 = true ∧ b2 = true ∧ b3 = false ∧ b4 = false ∧
        b5 = false ∧ b6 = false ∧ b7 = false ∧ b8 = false) ∨
      (b1 = true ∧ b2 = false ∧ b3 = true ∧ b4 = false ∧
        b5 = false ∧ b6 = false ∧ b7 = false ∧ b8 = false) ∨
      (b1 = true ∧ b2 = false ∧ b3 = false ∧ b4 = true ∧
        b5 = false ∧ b6 = false ∧ b7 = false ∧ b8 = false) ∨
      (b1 = true ∧ b2 = false ∧ b3 = false ∧ b4 = false ∧
        b5 = true ∧ b6 = false ∧ b7 = false ∧ b8 = false) ∨
      (b1 = true ∧ b2 = false ∧ b3 = false ∧ b4 = false ∧
        b5 = false ∧ b6 = true ∧ b7 = false ∧ b8 = false) ∨
      (b1 = true ∧ b2 = false ∧ b3 = false ∧ b4 = false ∧
        b5 = false ∧ b6 = false ∧ b7 = true ∧ b8 = false) ∨
      (b1 = true ∧ b2 = false ∧ b3 = false ∧ b4 = false ∧
        b5 = false ∧ b6 = false ∧ b7 = false ∧ b8 = true) ∨
      (b1 = false ∧ b2 = true ∧ b3 = true ∧ b4 = false ∧
        b5 = false ∧ b6 = false ∧ b7 = false ∧ b8 = false) ∨
      (b1 = false ∧ b2 = true ∧ b3 = false ∧ b4 = true ∧
        b5 = false ∧ b6 = false ∧ b7 = false ∧ b8 = false) ∨
      (b1 = false ∧ b2 = true ∧ b3 = false ∧ b4 = false ∧
        b5 = true ∧ b6 = false ∧ b7 = false ∧ b8 = false) ∨
      (b1 = false ∧ b2 = true ∧ b3 = false ∧ b4 = false ∧
        b5 = false ∧ b6 = true ∧ b7 = false ∧ b8 = false) ∨
      (b1 = false ∧ b2 = true ∧ b3 = false ∧ b4 = false ∧
        b5 = false ∧ b6 = false ∧ b7 = true ∧ b8 = false) ∨
      (b1 = false ∧ b2 = true ∧ b3 = false ∧ b4 = false ∧
        b5 = false ∧ b6 = false ∧ b7 = false ∧ b8 = true) ∨
      (b1 = false ∧ b2 = false ∧ b3 = true ∧ b4 = true ∧
        b5 = false ∧ b6 = false ∧ b7 = false ∧ b8 = false) ∨
      (b1 = false ∧ b2 = false ∧ b3 = true ∧ b4 = false ∧
        b5 = true ∧ b6 = false ∧ b7 = false ∧ b8 = false) ∨
      (b1 = false ∧ b2 = false ∧ b3 = true ∧ b4 = false ∧
        b5 = false ∧ b6 = true ∧ b7 = false ∧ b8 = false) ∨
      (b1 = false ∧ b2 = false ∧ b3 = true ∧ b4 = false ∧
        b5 = false ∧ b6 = false ∧ b7 = true ∧ b8 = false) ∨
      (b1 = false ∧ b2 = false ∧ b3 = true ∧ b4 = false ∧
        b5 = false ∧ b6 = false ∧ b7 = false ∧ b8 = true) ∨
      (b1 = false ∧ b2 = false ∧ b3 = false ∧ b4 = true ∧
        b5 = true ∧ b6 = false ∧ b7 = false ∧ b8 = false) ∨
      (b1 = false ∧ b2 = false ∧ b3 = false ∧ b4 = true ∧
        b5 = false ∧ b6 = true ∧ b7 = false ∧ b8 = false) ∨
      (b1 = false ∧ b2 = false ∧ b3 = false ∧ b4 = true ∧
        b5 = false ∧ b6 = false ∧ b7 = true ∧ b8 = false) ∨
      (b1 = false ∧ b2 = false ∧ b3 = false ∧ b4 = true ∧
        b5 = false ∧ b6 = false ∧ b7 = false ∧ b8 = true) ∨
      (b1 = false ∧ b2 = false ∧ b3 = false ∧ b4 = false ∧
        b5 = true ∧ b6 = true ∧ b7 = false ∧ b8 = false) ∨
      (b1 = false ∧ b2 = false ∧ b3 = false ∧ b4 = false ∧
        b5 = true ∧ b6 = false ∧ b7 = true ∧ b8 = false) ∨
      (b1 = false ∧ b2 = false ∧ b3 = false ∧ b4 = false ∧
        b5 = true ∧ b6 = false ∧ b7 = false ∧ b8 = true) ∨
      (b1 = false ∧ b2 = false ∧ b3 = false ∧ b4 = false ∧
        b5 = false ∧ b6 = true ∧ b7 = true ∧ b8 = false) ∨
      (b1 = false ∧ b2 = false ∧ b3 = false ∧ b4 = false ∧
        b5 = false ∧ b6 = true ∧ b7 = false ∧ b8 = true) ∨
      (b1 = false ∧ b2 = false ∧ b3 = false ∧ b4 = false ∧
        b5 = false ∧ b6 = false ∧ b7 = true ∧ b8 = true) := by
    intro b1 b2 b3 b4 b5 b6 b7 b8
    cases b1 <;> cases b2 <;> cases b3 <;> cases b4 <;>
      cases b5 <;> cases b6 <;> cases b7 <;> cases b8 <;> simp
  apply h1 (p a1) (p a2) (p a3) (p a4) (p a5) (p a6) (p a7) (p a8)
  have hlen' : ([p a1, p a2, p a3, p a4, p a5, p a6, p a7, p a8].filter id).length =
      ([a1, a2, a3, a4, a5, a6, a7, a8].filter p).length := by
    have hmap : [p a1, p a2, p a3, p a4, p a5, p a6, p a7, p a8] =
        [a1, a2, a3, a4, a5, a6, a7, a8].map p := rfl
    rw [hmap, List.filter_map, List.length_map]
    rfl
  rw [hlen', hlen]

private lemma pairwise_of_chain {a0 a1 a2 a3 a4 a5 : ℕ}
    (h01 : a0 < a1) (h12 : a1 < a2) (h23 : a2 < a3) (h34 : a3 < a4) (h45 : a4 < a5) :
    [a0, a1, a2, a3, a4, a5].Pairwise (· < ·) := by
  have h02 := h01.trans h12
  have h03 := h02.trans h23
  have h04 := h03.trans h34
  have h13 := h12.trans h23
  have h14 := h13.trans h34
  have h24 := h23.trans h34
  simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
    forall_eq_or_imp, forall_eq, forall_false, List.Pairwise.nil, and_true]
  exact ⟨⟨h01, h02, h03, h04, h04.trans h45⟩, ⟨h12, h13, h14, h14.trans h45⟩,
    ⟨h23, h24, h24.trans h45⟩, ⟨h34, h34.trans h45⟩, h45, fun _ ↦ trivial⟩

private lemma forall_mem6 {p : ℕ → Prop} {a0 a1 a2 a3 a4 a5 : ℕ}
    (h0 : p a0) (h1 : p a1) (h2 : p a2) (h3 : p a3) (h4 : p a4) (h5 : p a5) :
    ∀ u ∈ [a0, a1, a2, a3, a4, a5], p u := by
  intro u hu
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
  rcases hu with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption

private lemma checkParts9Sym_eq_none {M E : ℕ} (hM : M ≤ 13)
    {d : Decomp M E} {ord : Fin 4 → Fin 4} (hord : Function.Injective ord)
    {depth forb pcol mask : ℕ} (hd : depth < 4) (isLeaf : Bool)
    (hforb : ForbSpec d ord depth forb) (hcol : ColSpec d ord depth pcol)
    {v0 v1 v2 v3 v4 v5 v6 v7 v8 : ℕ}
    (hpts_pw : [v0, v1, v2, v3, v4, v5, v6, v7, v8].Pairwise (· < ·))
    (hpts_lt : ∀ q ∈ [v0, v1, v2, v3, v4, v5, v6, v7, v8], q < M)
    (hpts_pm : ∀ q : Fin M,
      q.1 ∈ [v0, v1, v2, v3, v4, v5, v6, v7, v8] ↔
        (d.pm q).testBit (ord ⟨depth, hd⟩).1 = false)
    (hmono : ∀ y x : Fin M, (d.pm y).testBit (ord ⟨depth, hd⟩).1 = false →
      (d.pm x).testBit (ord ⟨depth, hd⟩).1 = false → y.1 < x.1 →
      colAt pcol y.1 = colAt pcol x.1 →
      tripleIdx d (ord ⟨depth, hd⟩) y ≤ tripleIdx d (ord ⟨depth, hd⟩) x)
    (hv0_t0 : (d.triples (ord ⟨depth, hd⟩) 0).testBit v0 = true)
    (hu0_t1 : ∀ u0 : Fin M, (d.pm u0).testBit (ord ⟨depth, hd⟩).1 = false →
      (d.triples (ord ⟨depth, hd⟩) 0).testBit u0.1 = false →
      (∀ q : Fin M, (d.pm q).testBit (ord ⟨depth, hd⟩).1 = false →
        (d.triples (ord ⟨depth, hd⟩) 0).testBit q.1 = false → u0.1 ≤ q.1) →
      (d.triples (ord ⟨depth, hd⟩) 1).testBit u0.1 = true)
    (hmask : mask.testBit (t0BitIdx v1 v2 v3 v4 v5 v6 v7 v8 (d.triples (ord ⟨depth, hd⟩) 0)) =
      true)
    {cont : ℕ → ℕ → ℕ → ℕ → ℕ → List ℕ → Option (List ℕ)}
    (hcont : ∀ nf nc st,
      (isLeaf = true ∨ (ForbSpec d ord (depth + 1) nf ∧
        (depth < 3 → ColSpec d ord (depth + 1) nc))) →
      cont nf nc (d.triples (ord ⟨depth, hd⟩) 0) (d.triples (ord ⟨depth, hd⟩) 1)
        (d.triples (ord ⟨depth, hd⟩) 2) st = none)
    (st : List ℕ) :
    checkParts9Sym forb pcol depth v0 v1 v2 v3 v4 v5 v6 v7 v8 isLeaf mask cont st = none := by
  set F := ord ⟨depth, hd⟩
  set t0 := d.triples F 0
  have hv0_t0' : t0.testBit v0 = true := hv0_t0
  have hlen3 : ([v0, v1, v2, v3, v4, v5, v6, v7, v8].filter fun q ↦ t0.testBit q).length = 3 := by
    rw [filter_length_eq_card hpts_pw hpts_lt (fun q hq ↦
      (hpts_pm q).mpr ((d.triples_cover F q).mpr ⟨0, hq⟩)), d.triples_card F 0]
  have hlen2 : ([v1, v2, v3, v4, v5, v6, v7, v8].filter fun q ↦ t0.testBit q).length = 2 := by
    rw [List.filter_cons_of_pos hv0_t0', List.length_cons] at hlen3
    exact Nat.succ.inj hlen3
  have hpw := hpts_pw
  simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
    forall_eq_or_imp, forall_eq, List.Pairwise.nil, and_true] at hpw
  rcases hpw with ⟨_, ⟨p12, p13, p14, p15, p16, p17, p18⟩, ⟨p23, p24, p25, p26, p27, p28⟩,
    ⟨p34, p35, p36, p37, p38⟩, ⟨p45, p46, p47, p48⟩, ⟨p56, p57, p58⟩, ⟨p67, p68⟩, p78, _⟩
  have hforb0 : ∀ p, p ∈ [v1, v2, v3, v4, v5, v6, v7, v8] → t0.testBit p = true →
      Nat.beq (Nat.land (forbAt forb v0) (Nat.shiftLeft 1 p)) 0 = true := by
    intro p hp hpt
    have hv0_lt_p : v0 < p := (List.pairwise_cons.mp hpts_pw).1 p hp
    exact nat_land_bit_eq_zero (forbSpec_false_of_same_triple hord hd hforb
      (p := ⟨v0, hpts_lt v0 (by simp)⟩) (q := ⟨p, hpts_lt p (List.mem_cons_of_mem _ hp)⟩)
      (fun h ↦ by have := congrArg Fin.val h; dsimp only at this; omega) hv0_t0 hpt)
  have hstep := fun (bitIdx p1 p2 u0 u1 u2 u3 u4 u5 : ℕ) hm hp12 hu hsp hp1 hp2 hun st' ↦
    checkParts9Sym_step_none (mask := mask) (bitIdx := bitIdx) (p1 := p1) (p2 := p2)
      (u0 := u0) (u1 := u1) (u2 := u2) (u3 := u3) (u4 := u4) (u5 := u5)
      hM hord hd isLeaf hforb hcol hpts_pw hpts_lt hpts_pm hmono
      hv0_t0 hu0_t1 hm hp12 hu hsp hp1 hp2 hun hcont st'
  have hcases := filter_len2_of_list8 hlen2
  have hbindL : ∀ {o : Option (List ℕ)} {k : List ℕ → Option (List ℕ)},
      o = none → Option.bind o k = none := fun h ↦ by rw [h, Option.bind_none]
  have hbindR : ∀ {o : Option (List ℕ)} {k : List ℕ → Option (List ℕ)},
      (∀ st, k st = none) → Option.bind o k = none :=
    fun h ↦ Option.bind_eq_none_iff.mpr fun st _ ↦ h st
  unfold checkParts9Sym
  rcases hcases with
    ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ | ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ |
    ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ | ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ |
    ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ | ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ |
    ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ | ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ |
    ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ | ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ |
    ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ | ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ |
    ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ | ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ |
    ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ | ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ |
    ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ | ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ |
    ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ | ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ |
    ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ | ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ |
    ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ | ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ |
    ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ | ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ |
    ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ | ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩
  all_goals
    simp only [t0BitIdx, h1, h2, h3, h4, h5, h6, h7, ↓reduceIte, Bool.false_eq_true] at hmask
  · apply hbindL
    simp only [hforb0 v1 (by simp) h1, hforb0 v2 (by simp) h2, ↓reduceIte]
    apply hbindL
    exact hstep 0 v1 v2 v3 v4 v5 v6 v7 v8 hmask p12 (pairwise_of_chain p34 p45 p56 p67 p78)
      (fun _ ↦ iff_of_eq (by simp only [List.mem_cons, List.not_mem_nil, or_false]))
      h1 h2 (forall_mem6 h3 h4 h5 h6 h7 h8) _
  · apply hbindL
    simp only [hforb0 v1 (by simp) h1, hforb0 v3 (by simp) h3, ↓reduceIte]
    apply hbindR; intro _; apply hbindL
    exact hstep 1 v1 v3 v2 v4 v5 v6 v7 v8 hmask p13 (pairwise_of_chain p24 p45 p56 p67 p78)
      (fun _ ↦ iff_of_eq (by simp only [List.mem_cons, List.not_mem_nil, or_false]; ac_rfl))
      h1 h3 (forall_mem6 h2 h4 h5 h6 h7 h8) _
  · apply hbindL
    simp only [hforb0 v1 (by simp) h1, hforb0 v4 (by simp) h4, ↓reduceIte]
    apply hbindR; intro _; apply hbindR; intro _
    apply hbindL
    exact hstep 2 v1 v4 v2 v3 v5 v6 v7 v8 hmask p14 (pairwise_of_chain p23 p35 p56 p67 p78)
      (fun _ ↦ iff_of_eq (by simp only [List.mem_cons, List.not_mem_nil, or_false]; ac_rfl))
      h1 h4 (forall_mem6 h2 h3 h5 h6 h7 h8) _
  · apply hbindL
    simp only [hforb0 v1 (by simp) h1, hforb0 v5 (by simp) h5, ↓reduceIte]
    apply hbindR; intro _; apply hbindR; intro _
    apply hbindR; intro _; apply hbindL
    exact hstep 3 v1 v5 v2 v3 v4 v6 v7 v8 hmask p15 (pairwise_of_chain p23 p34 p46 p67 p78)
      (fun _ ↦ iff_of_eq (by simp only [List.mem_cons, List.not_mem_nil, or_false]; ac_rfl))
      h1 h5 (forall_mem6 h2 h3 h4 h6 h7 h8) _
  · apply hbindL
    simp only [hforb0 v1 (by simp) h1, hforb0 v6 (by simp) h6, ↓reduceIte]
    apply hbindR; intro _; apply hbindR; intro _
    apply hbindR; intro _; apply hbindR; intro _
    apply hbindL
    exact hstep 4 v1 v6 v2 v3 v4 v5 v7 v8 hmask p16 (pairwise_of_chain p23 p34 p45 p57 p78)
      (fun _ ↦ iff_of_eq (by simp only [List.mem_cons, List.not_mem_nil, or_false]; ac_rfl))
      h1 h6 (forall_mem6 h2 h3 h4 h5 h7 h8) _
  · apply hbindL
    simp only [hforb0 v1 (by simp) h1, hforb0 v7 (by simp) h7, ↓reduceIte]
    apply hbindR; intro _; apply hbindR; intro _
    apply hbindR; intro _; apply hbindR; intro _
    apply hbindR; intro _; apply hbindL
    exact hstep 5 v1 v7 v2 v3 v4 v5 v6 v8 hmask p17 (pairwise_of_chain p23 p34 p45 p56 p68)
      (fun _ ↦ iff_of_eq (by simp only [List.mem_cons, List.not_mem_nil, or_false]; ac_rfl))
      h1 h7 (forall_mem6 h2 h3 h4 h5 h6 h8) _
  · apply hbindL
    simp only [hforb0 v1 (by simp) h1, hforb0 v8 (by simp) h8, ↓reduceIte]
    apply hbindR; intro _; apply hbindR; intro _
    apply hbindR; intro _; apply hbindR; intro _
    apply hbindR; intro _; apply hbindR; intro _
    exact hstep 6 v1 v8 v2 v3 v4 v5 v6 v7 hmask p18 (pairwise_of_chain p23 p34 p45 p56 p67)
      (fun _ ↦ iff_of_eq (by simp only [List.mem_cons, List.not_mem_nil, or_false]; ac_rfl))
      h1 h8 (forall_mem6 h2 h3 h4 h5 h6 h7) _
  · apply hbindR; intro _; apply hbindL
    simp only [hforb0 v2 (by simp) h2, hforb0 v3 (by simp) h3, ↓reduceIte]
    apply hbindL
    exact hstep 7 v2 v3 v1 v4 v5 v6 v7 v8 hmask p23 (pairwise_of_chain p14 p45 p56 p67 p78)
      (fun _ ↦ iff_of_eq (by simp only [List.mem_cons, List.not_mem_nil, or_false]; ac_rfl))
      h2 h3 (forall_mem6 h1 h4 h5 h6 h7 h8) _
  · apply hbindR; intro _; apply hbindL
    simp only [hforb0 v2 (by simp) h2, hforb0 v4 (by simp) h4, ↓reduceIte]
    apply hbindR; intro _; apply hbindL
    exact hstep 8 v2 v4 v1 v3 v5 v6 v7 v8 hmask p24 (pairwise_of_chain p13 p35 p56 p67 p78)
      (fun _ ↦ iff_of_eq (by simp only [List.mem_cons, List.not_mem_nil, or_false]; ac_rfl))
      h2 h4 (forall_mem6 h1 h3 h5 h6 h7 h8) _
  · apply hbindR; intro _; apply hbindL
    simp only [hforb0 v2 (by simp) h2, hforb0 v5 (by simp) h5, ↓reduceIte]
    apply hbindR; intro _; apply hbindR; intro _
    apply hbindL
    exact hstep 9 v2 v5 v1 v3 v4 v6 v7 v8 hmask p25 (pairwise_of_chain p13 p34 p46 p67 p78)
      (fun _ ↦ iff_of_eq (by simp only [List.mem_cons, List.not_mem_nil, or_false]; ac_rfl))
      h2 h5 (forall_mem6 h1 h3 h4 h6 h7 h8) _
  · apply hbindR; intro _; apply hbindL
    simp only [hforb0 v2 (by simp) h2, hforb0 v6 (by simp) h6, ↓reduceIte]
    apply hbindR; intro _; apply hbindR; intro _
    apply hbindR; intro _; apply hbindL
    exact hstep 10 v2 v6 v1 v3 v4 v5 v7 v8 hmask p26 (pairwise_of_chain p13 p34 p45 p57 p78)
      (fun _ ↦ iff_of_eq (by simp only [List.mem_cons, List.not_mem_nil, or_false]; ac_rfl))
      h2 h6 (forall_mem6 h1 h3 h4 h5 h7 h8) _
  · apply hbindR; intro _; apply hbindL
    simp only [hforb0 v2 (by simp) h2, hforb0 v7 (by simp) h7, ↓reduceIte]
    apply hbindR; intro _; apply hbindR; intro _
    apply hbindR; intro _; apply hbindR; intro _
    apply hbindL
    exact hstep 11 v2 v7 v1 v3 v4 v5 v6 v8 hmask p27 (pairwise_of_chain p13 p34 p45 p56 p68)
      (fun _ ↦ iff_of_eq (by simp only [List.mem_cons, List.not_mem_nil, or_false]; ac_rfl))
      h2 h7 (forall_mem6 h1 h3 h4 h5 h6 h8) _
  · apply hbindR; intro _; apply hbindL
    simp only [hforb0 v2 (by simp) h2, hforb0 v8 (by simp) h8, ↓reduceIte]
    apply hbindR; intro _; apply hbindR; intro _
    apply hbindR; intro _; apply hbindR; intro _
    apply hbindR; intro _
    exact hstep 12 v2 v8 v1 v3 v4 v5 v6 v7 hmask p28 (pairwise_of_chain p13 p34 p45 p56 p67)
      (fun _ ↦ iff_of_eq (by simp only [List.mem_cons, List.not_mem_nil, or_false]; ac_rfl))
      h2 h8 (forall_mem6 h1 h3 h4 h5 h6 h7) _
  · apply hbindR; intro _; apply hbindR; intro _
    apply hbindL
    simp only [hforb0 v3 (by simp) h3, hforb0 v4 (by simp) h4, ↓reduceIte]
    apply hbindL
    exact hstep 13 v3 v4 v1 v2 v5 v6 v7 v8 hmask p34 (pairwise_of_chain p12 p25 p56 p67 p78)
      (fun _ ↦ iff_of_eq (by simp only [List.mem_cons, List.not_mem_nil, or_false]; ac_rfl))
      h3 h4 (forall_mem6 h1 h2 h5 h6 h7 h8) _
  · apply hbindR; intro _; apply hbindR; intro _
    apply hbindL
    simp only [hforb0 v3 (by simp) h3, hforb0 v5 (by simp) h5, ↓reduceIte]
    apply hbindR; intro _; apply hbindL
    exact hstep 14 v3 v5 v1 v2 v4 v6 v7 v8 hmask p35 (pairwise_of_chain p12 p24 p46 p67 p78)
      (fun _ ↦ iff_of_eq (by simp only [List.mem_cons, List.not_mem_nil, or_false]; ac_rfl))
      h3 h5 (forall_mem6 h1 h2 h4 h6 h7 h8) _
  · apply hbindR; intro _; apply hbindR; intro _
    apply hbindL
    simp only [hforb0 v3 (by simp) h3, hforb0 v6 (by simp) h6, ↓reduceIte]
    apply hbindR; intro _; apply hbindR; intro _
    apply hbindL
    exact hstep 15 v3 v6 v1 v2 v4 v5 v7 v8 hmask p36 (pairwise_of_chain p12 p24 p45 p57 p78)
      (fun _ ↦ iff_of_eq (by simp only [List.mem_cons, List.not_mem_nil, or_false]; ac_rfl))
      h3 h6 (forall_mem6 h1 h2 h4 h5 h7 h8) _
  · apply hbindR; intro _; apply hbindR; intro _
    apply hbindL
    simp only [hforb0 v3 (by simp) h3, hforb0 v7 (by simp) h7, ↓reduceIte]
    apply hbindR; intro _; apply hbindR; intro _
    apply hbindR; intro _; apply hbindL
    exact hstep 16 v3 v7 v1 v2 v4 v5 v6 v8 hmask p37 (pairwise_of_chain p12 p24 p45 p56 p68)
      (fun _ ↦ iff_of_eq (by simp only [List.mem_cons, List.not_mem_nil, or_false]; ac_rfl))
      h3 h7 (forall_mem6 h1 h2 h4 h5 h6 h8) _
  · apply hbindR; intro _; apply hbindR; intro _
    apply hbindL
    simp only [hforb0 v3 (by simp) h3, hforb0 v8 (by simp) h8, ↓reduceIte]
    apply hbindR; intro _; apply hbindR; intro _
    apply hbindR; intro _; apply hbindR; intro _
    exact hstep 17 v3 v8 v1 v2 v4 v5 v6 v7 hmask p38 (pairwise_of_chain p12 p24 p45 p56 p67)
      (fun _ ↦ iff_of_eq (by simp only [List.mem_cons, List.not_mem_nil, or_false]; ac_rfl))
      h3 h8 (forall_mem6 h1 h2 h4 h5 h6 h7) _
  · apply hbindR; intro _; apply hbindR; intro _
    apply hbindR; intro _; apply hbindL
    simp only [hforb0 v4 (by simp) h4, hforb0 v5 (by simp) h5, ↓reduceIte]
    apply hbindL
    exact hstep 18 v4 v5 v1 v2 v3 v6 v7 v8 hmask p45 (pairwise_of_chain p12 p23 p36 p67 p78)
      (fun _ ↦ iff_of_eq (by simp only [List.mem_cons, List.not_mem_nil, or_false]; ac_rfl))
      h4 h5 (forall_mem6 h1 h2 h3 h6 h7 h8) _
  · apply hbindR; intro _; apply hbindR; intro _
    apply hbindR; intro _; apply hbindL
    simp only [hforb0 v4 (by simp) h4, hforb0 v6 (by simp) h6, ↓reduceIte]
    apply hbindR; intro _; apply hbindL
    exact hstep 19 v4 v6 v1 v2 v3 v5 v7 v8 hmask p46 (pairwise_of_chain p12 p23 p35 p57 p78)
      (fun _ ↦ iff_of_eq (by simp only [List.mem_cons, List.not_mem_nil, or_false]; ac_rfl))
      h4 h6 (forall_mem6 h1 h2 h3 h5 h7 h8) _
  · apply hbindR; intro _; apply hbindR; intro _
    apply hbindR; intro _; apply hbindL
    simp only [hforb0 v4 (by simp) h4, hforb0 v7 (by simp) h7, ↓reduceIte]
    apply hbindR; intro _; apply hbindR; intro _
    apply hbindL
    exact hstep 20 v4 v7 v1 v2 v3 v5 v6 v8 hmask p47 (pairwise_of_chain p12 p23 p35 p56 p68)
      (fun _ ↦ iff_of_eq (by simp only [List.mem_cons, List.not_mem_nil, or_false]; ac_rfl))
      h4 h7 (forall_mem6 h1 h2 h3 h5 h6 h8) _
  · apply hbindR; intro _; apply hbindR; intro _
    apply hbindR; intro _; apply hbindL
    simp only [hforb0 v4 (by simp) h4, hforb0 v8 (by simp) h8, ↓reduceIte]
    apply hbindR; intro _; apply hbindR; intro _
    apply hbindR; intro _
    exact hstep 21 v4 v8 v1 v2 v3 v5 v6 v7 hmask p48 (pairwise_of_chain p12 p23 p35 p56 p67)
      (fun _ ↦ iff_of_eq (by simp only [List.mem_cons, List.not_mem_nil, or_false]; ac_rfl))
      h4 h8 (forall_mem6 h1 h2 h3 h5 h6 h7) _
  · apply hbindR; intro _; apply hbindR; intro _
    apply hbindR; intro _; apply hbindR; intro _
    apply hbindL
    simp only [hforb0 v5 (by simp) h5, hforb0 v6 (by simp) h6, ↓reduceIte]
    apply hbindL
    exact hstep 22 v5 v6 v1 v2 v3 v4 v7 v8 hmask p56 (pairwise_of_chain p12 p23 p34 p47 p78)
      (fun _ ↦ iff_of_eq (by simp only [List.mem_cons, List.not_mem_nil, or_false]; ac_rfl))
      h5 h6 (forall_mem6 h1 h2 h3 h4 h7 h8) _
  · apply hbindR; intro _; apply hbindR; intro _
    apply hbindR; intro _; apply hbindR; intro _
    apply hbindL
    simp only [hforb0 v5 (by simp) h5, hforb0 v7 (by simp) h7, ↓reduceIte]
    apply hbindR; intro _; apply hbindL
    exact hstep 23 v5 v7 v1 v2 v3 v4 v6 v8 hmask p57 (pairwise_of_chain p12 p23 p34 p46 p68)
      (fun _ ↦ iff_of_eq (by simp only [List.mem_cons, List.not_mem_nil, or_false]; ac_rfl))
      h5 h7 (forall_mem6 h1 h2 h3 h4 h6 h8) _
  · apply hbindR; intro _; apply hbindR; intro _
    apply hbindR; intro _; apply hbindR; intro _
    apply hbindL
    simp only [hforb0 v5 (by simp) h5, hforb0 v8 (by simp) h8, ↓reduceIte]
    apply hbindR; intro _; apply hbindR; intro _
    exact hstep 24 v5 v8 v1 v2 v3 v4 v6 v7 hmask p58 (pairwise_of_chain p12 p23 p34 p46 p67)
      (fun _ ↦ iff_of_eq (by simp only [List.mem_cons, List.not_mem_nil, or_false]; ac_rfl))
      h5 h8 (forall_mem6 h1 h2 h3 h4 h6 h7) _
  · apply hbindR; intro _; apply hbindR; intro _
    apply hbindR; intro _; apply hbindR; intro _
    apply hbindR; intro _; apply hbindL
    simp only [hforb0 v6 (by simp) h6, hforb0 v7 (by simp) h7, ↓reduceIte]
    apply hbindL
    exact hstep 25 v6 v7 v1 v2 v3 v4 v5 v8 hmask p67 (pairwise_of_chain p12 p23 p34 p45 p58)
      (fun _ ↦ iff_of_eq (by simp only [List.mem_cons, List.not_mem_nil, or_false]; ac_rfl))
      h6 h7 (forall_mem6 h1 h2 h3 h4 h5 h8) _
  · apply hbindR; intro _; apply hbindR; intro _
    apply hbindR; intro _; apply hbindR; intro _
    apply hbindR; intro _; apply hbindL
    simp only [hforb0 v6 (by simp) h6, hforb0 v8 (by simp) h8, ↓reduceIte]
    apply hbindR; intro _
    exact hstep 26 v6 v8 v1 v2 v3 v4 v5 v7 hmask p68 (pairwise_of_chain p12 p23 p34 p45 p57)
      (fun _ ↦ iff_of_eq (by simp only [List.mem_cons, List.not_mem_nil, or_false]; ac_rfl))
      h6 h8 (forall_mem6 h1 h2 h3 h4 h5 h7) _
  · apply hbindR; intro _; apply hbindR; intro _
    apply hbindR; intro _; apply hbindR; intro _
    apply hbindR; intro _; apply hbindR; intro _
    simp only [hforb0 v7 (by simp) h7, hforb0 v8 (by simp) h8, ↓reduceIte]
    exact hstep 27 v7 v8 v1 v2 v3 v4 v5 v6 hmask p78 (pairwise_of_chain p12 p23 p34 p45 p56)
      (fun _ ↦ iff_of_eq (by simp only [List.mem_cons, List.not_mem_nil, or_false]; ac_rfl))
      h7 h8 (forall_mem6 h1 h2 h3 h4 h5 h6) _

private lemma depthEquiv_preserves_specs {M E : ℕ} {hME : M = 9 + E} {d d' : Decomp M E}
    {ord : Fin 4 → Fin 4} {depth forb pcol adj : ℕ}
    (heq : DepthEquiv (hME := hME) d ord depth d')
    (hforb : ForbSpec d ord depth forb) (hcol : ColSpec d ord depth pcol)
    (hadj : AdjSpec hME d ord depth adj) :
    ForbSpec d' ord depth forb ∧ ColSpec d' ord depth pcol ∧ AdjSpec hME d' ord depth adj := by
  rcases heq with ⟨_, hem, hpm, htr⟩
  refine ⟨?_, ?_, ?_⟩
  · intro p q hne hbit
    rcases hforb p q hne hbit with ⟨r, hr1, hr2⟩ | ⟨j, hj, k, hk1, hk2⟩
    · exact Or.inl ⟨r, hem ▸ hr1, hem ▸ hr2⟩
    · exact Or.inr ⟨j, hj, k, htr j hj k ▸ hk1, htr j hj k ▸ hk2⟩
  · intro q
    have hq := hcol q
    refine ⟨by simpa [hpm] using hq.1, by simpa [hem] using hq.2.1, fun j hj r hr ↦ ?_, hq.2.2.2⟩
    have htc : tripleCode d' (ord j) q = tripleCode d (ord j) q := by
      have h1 : tripleCode d' (ord j) q =
          (if (d'.triples (ord j) 0).testBit q.1 then 1
           else if (d'.triples (ord j) 1).testBit q.1 then 2
           else if (d'.triples (ord j) 2).testBit q.1 then 3 else 0) := rfl
      have h2 : tripleCode d (ord j) q =
          (if (d.triples (ord j) 0).testBit q.1 then 1
           else if (d.triples (ord j) 1).testBit q.1 then 2
           else if (d.triples (ord j) 2).testBit q.1 then 3 else 0) := rfl
      rw [h1, h2, htr j hj 0, htr j hj 1, htr j hj 2]
    rw [htc]; exact hq.2.2.1 j hj r hr
  · intro p l
    rw [hadj p l]
    split_ifs with hcond
    · rcases hcond with hl0 | hl13 | ⟨j, hj, hdiv⟩
      · simp [decompInc_def, hl0]
      · simp [decompInc_def, show l.1 ≠ 0 by omega, show ¬(l.1 < 13) by omega, hem]
      · by_cases hl0 : l.1 = 0
        · simp [decompInc_def, hl0]
        · by_cases hl13 : l.1 < 13
          · simp only [decompInc_def, hl0, ↓reduceIte, hl13, ↓reduceDIte]
            by_cases hp : p.1 < M
            · have hFeq : (⟨(l.1 - 1) / 3, by omega⟩ : Fin 4) = ord j := Fin.ext hdiv
              have htr' : d'.triples ⟨(l.1 - 1) / 3, by omega⟩ ⟨(l.1 - 1) % 3, by omega⟩ =
                  d.triples ⟨(l.1 - 1) / 3, by omega⟩ ⟨(l.1 - 1) % 3, by omega⟩ := by
                rw [hFeq, htr j hj]
              simp [hp, htr']
            · simp [hp]
          · simp [decompInc_def, hl0, hl13, hem]
    · rfl

/-- Every bit index `i < 28` is set in `allBranchMask28`. -/
@[simp] theorem testBit_allBranchMask28 {i : ℕ} (hi : i < 28) :
    allBranchMask28.testBit i = true := by
  rw [show allBranchMask28 = 2 ^ 28 - 1 by norm_num [allBranchMask28],
    Nat.testBit_two_pow_sub_one, decide_eq_true hi]

/-- Soundness of the generic triple-partition backtrack verifier `checkMCore` over a list of
masked depth-`0` branch chunks `(mask, wits)` jointly covering `allBranchMask28`. -/
theorem checkMCore_sound {M E : ℕ} (hME : M = 9 + E) (hE : E ≤ 4)
    {chkLeaf : ℕ → ℕ → ℕ → Bool}
    (hleaf : ∀ {adjLn k0 wit : ℕ},
      IsCombConfig (M + 4) (unpackInc (M + 4) adjLn) →
      (∀ l : Fin (M + 4),
        lineKeySpec (unpackInc (M + 4) adjLn) ⟨0, by omega⟩ ≤
          lineKeySpec (unpackInc (M + 4) adjLn) l) →
      (∀ p : Fin (M + 4),
        lineKeySpec (unpackInc (M + 4) adjLn) ⟨0, by omega⟩ ≤
          lineKeySpec (fun l q ↦ unpackInc (M + 4) adjLn q l) p) →
      k0 = lineKeySpec (unpackInc (M + 4) adjLn) ⟨0, by omega⟩ →
      chkLeaf adjLn k0 wit = true →
      ¬ HasRealGeom (M + 4) (unpackInc (M + 4) adjLn))
    {em pm : List ℕ} {F0 F1 F2 F3 : ℕ} {parts : List (ℕ × List ℕ)}
    (hord : ordOk F0 F1 F2 F3 = true)
    (hcov : (parts.foldl (fun acc p ↦ Nat.lor acc p.1) 0 &&& allBranchMask28) =
      allBranchMask28)
    (hparts : ∀ p ∈ parts, checkMCore M E chkLeaf em pm F0 F1 F2 F3 p.1 p.2 = true) :
    ∀ d : Decomp M E,
      List.ofFn d.em = em → List.ofFn d.pm = pm → ¬ DecompGood hME d := by
  rcases ordOk_spec hord with ⟨ord, hbij, hF0, hF1, hF2, hF3⟩
  have hinj : Function.Injective ord := hbij.1
  intro d hem hpm hg
  have hM13 : M ≤ 13 := by omega
  -- Canonicalize at depth 0 FIRST to find which depth-0 branch bitIdx < 28 is hit!
  have hcol0 := mkPcol0_spec hE d ord
  have hforb0 := mkEForb_spec hM13 hE d ord
  have hadj0 := mkAdjBase_spec (hME := hME) d ord
  rcases canonicalizeAtDepth hE hg hinj (by omega : 0 < 4) hcol0 with
    ⟨d0, hd0_eq, hv0_0, hu0_0, hmono0⟩
  rcases depthEquiv_preserves_specs hd0_eq hforb0 hcol0 hadj0 with ⟨hforb0', hcol0', hadj0'⟩
  have hem0 : List.ofFn d0.em = em := by rw [hd0_eq.2.1, hem]
  have hpm0 : List.ofFn d0.pm = pm := by rw [hd0_eq.2.2.1, hpm]
  have hfpts0 := fptsList_spec (hME := hME) d0 (ord 0)
  have hfpts1 := fptsList_spec (hME := hME) d0 (ord 1)
  have hfpts2 := fptsList_spec (hME := hME) d0 (ord 2)
  have hfpts3 := fptsList_spec (hME := hME) d0 (ord 3)
  rw [hpm0, hF0] at hfpts0
  rw [hpm0, hF1] at hfpts1
  rw [hpm0, hF2] at hfpts2
  rw [hpm0, hF3] at hfpts3
  obtain ⟨a0, a1, a2, a3, a4, a5, a6, a7, a8, ha⟩ :
      ∃ a0 a1 a2 a3 a4 a5 a6 a7 a8, fptsList M pm F0 = [a0, a1, a2, a3, a4, a5, a6, a7, a8] := by
    rcases hL : fptsList M pm F0 with _ | ⟨x0, _ | ⟨x1, _ | ⟨x2, _ | ⟨x3, _ | ⟨x4, _ | ⟨x5, _ |
      ⟨x6, _ | ⟨x7, _ | ⟨x8, _ | _⟩⟩⟩⟩⟩⟩⟩⟩⟩ <;> simp [hL] at hfpts0
    exact ⟨x0, x1, x2, x3, x4, x5, x6, x7, x8, rfl⟩
  obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8, hb⟩ :
      ∃ b0 b1 b2 b3 b4 b5 b6 b7 b8, fptsList M pm F1 = [b0, b1, b2, b3, b4, b5, b6, b7, b8] := by
    rcases hL : fptsList M pm F1 with _ | ⟨x0, _ | ⟨x1, _ | ⟨x2, _ | ⟨x3, _ | ⟨x4, _ | ⟨x5, _ |
      ⟨x6, _ | ⟨x7, _ | ⟨x8, _ | _⟩⟩⟩⟩⟩⟩⟩⟩⟩ <;> simp [hL] at hfpts1
    exact ⟨x0, x1, x2, x3, x4, x5, x6, x7, x8, rfl⟩
  obtain ⟨c0, c1, c2, c3, c4, c5, c6, c7, c8, hc⟩ :
      ∃ c0 c1 c2 c3 c4 c5 c6 c7 c8, fptsList M pm F2 = [c0, c1, c2, c3, c4, c5, c6, c7, c8] := by
    rcases hL : fptsList M pm F2 with _ | ⟨x0, _ | ⟨x1, _ | ⟨x2, _ | ⟨x3, _ | ⟨x4, _ | ⟨x5, _ |
      ⟨x6, _ | ⟨x7, _ | ⟨x8, _ | _⟩⟩⟩⟩⟩⟩⟩⟩⟩ <;> simp [hL] at hfpts2
    exact ⟨x0, x1, x2, x3, x4, x5, x6, x7, x8, rfl⟩
  obtain ⟨e0, e1, e2, e3, e4, e5, e6, e7, e8, he⟩ :
      ∃ e0 e1 e2 e3 e4 e5 e6 e7 e8, fptsList M pm F3 = [e0, e1, e2, e3, e4, e5, e6, e7, e8] := by
    rcases hL : fptsList M pm F3 with _ | ⟨x0, _ | ⟨x1, _ | ⟨x2, _ | ⟨x3, _ | ⟨x4, _ | ⟨x5, _ |
      ⟨x6, _ | ⟨x7, _ | ⟨x8, _ | _⟩⟩⟩⟩⟩⟩⟩⟩⟩ <;> simp [hL] at hfpts3
    exact ⟨x0, x1, x2, x3, x4, x5, x6, x7, x8, rfl⟩
  -- Pick the chunk `(mask, wits) ∈ parts` covering `bIdx := t0BitIdx a1..a8 (d0.triples (ord 0) 0)`
  set bIdx := t0BitIdx a1 a2 a3 a4 a5 a6 a7 a8 (d0.triples (ord 0) 0)
  have hbIdx_lt : bIdx < 28 := t0BitIdx_lt _ _ _ _ _ _ _ _ _
  have hfold_bit : ∀ (L : List (ℕ × List ℕ)) (init : ℕ),
      (L.foldl (fun acc p ↦ Nat.lor acc p.1) init).testBit bIdx = true →
      init.testBit bIdx = true ∨ ∃ p ∈ L, p.1.testBit bIdx = true := by
    intro L
    induction L with
    | nil => intro init h; exact Or.inl h
    | cons p ps ih =>
      intro init h
      rcases ih (Nat.lor init p.1) h with h1 | ⟨q, hq, hqb⟩
      · change (init ||| p.1).testBit bIdx = true at h1
        rw [Nat.testBit_or, Bool.or_eq_true] at h1
        rcases h1 with h1 | h1
        · exact Or.inl h1
        · exact Or.inr ⟨p, List.mem_cons_self, h1⟩
      · exact Or.inr ⟨q, List.mem_cons_of_mem _ hq, hqb⟩
  have hbit_cov : (parts.foldl (fun acc p ↦ Nat.lor acc p.1) 0).testBit bIdx = true := by
    have h1 := congrArg (fun x ↦ x.testBit bIdx) hcov
    rw [Nat.testBit_and, testBit_allBranchMask28 hbIdx_lt, Bool.and_true] at h1
    exact h1
  rcases hfold_bit parts 0 hbit_cov with h0 | ⟨⟨mask, wits⟩, hp_mem, hmask_b⟩
  · simp at h0
  change mask.testBit bIdx = true at hmask_b
  have hchk := hparts ⟨mask, wits⟩ hp_mem
  unfold checkMCore at hchk
  simp only [hord, Bool.not_true, Bool.false_eq_true, ↓reduceIte, ha, hb, hc, he] at hchk
  have hpts_lt : ∀ {F : ℕ}, ∀ q ∈ fptsList M pm F, q < M := fun q hq ↦
    List.mem_range.mp (List.mem_filter.mp hq).1
  have h0_lt : ∀ q ∈ [a0, a1, a2, a3, a4, a5, a6, a7, a8], q < M := by rw [← ha]; exact hpts_lt
  have h1_lt : ∀ q ∈ [b0, b1, b2, b3, b4, b5, b6, b7, b8], q < M := by rw [← hb]; exact hpts_lt
  have h2_lt : ∀ q ∈ [c0, c1, c2, c3, c4, c5, c6, c7, c8], q < M := by rw [← hc]; exact hpts_lt
  have h3_lt : ∀ q ∈ [e0, e1, e2, e3, e4, e5, e6, e7, e8], q < M := by rw [← he]; exact hpts_lt
  have h0_pm : ∀ q : Fin M, q.1 ∈ [a0, a1, a2, a3, a4, a5, a6, a7, a8] ↔
      (d0.pm q).testBit (ord 0).1 = false := by rw [hF0]; exact ha ▸ hfpts0.2.2
  have ha0_t0 : (d0.triples (ord 0) 0).testBit a0 = true := by
    have ha0_mem : a0 ∈ [a0, a1, a2, a3, a4, a5, a6, a7, a8] := by simp
    refine hv0_0 ⟨a0, h0_lt a0 ha0_mem⟩ ((h0_pm _).mp ha0_mem) fun q hq ↦ ?_
    rcases List.mem_cons.mp ((h0_pm q).mpr hq) with heq | hq'
    · exact le_of_eq heq.symm
    · exact le_of_lt ((List.pairwise_cons.mp (ha ▸ hfpts0.1)).1 q.1 hq')
  set res :=
      checkParts9Sym (mkEForb M em) (mkPcol0 M em pm) 0 a0 a1 a2 a3 a4 a5 a6 a7 a8 false mask
        (fun f1 pc1 t00 t01 t02 st1 ↦
          let adj1 := packTriples (Nat.add M 4) M (mkAdjBase M E em) F0 t00 t01 t02
          checkParts9Sym f1 pc1 1 b0 b1 b2 b3 b4 b5 b6 b7 b8 false allBranchMask28
            (fun f2 pc2 t10 t11 t12 st2 ↦
              let adj2 := packTriples (Nat.add M 4) M adj1 F1 t10 t11 t12
              checkParts9Sym f2 pc2 2 c0 c1 c2 c3 c4 c5 c6 c7 c8 false allBranchMask28
                (fun f3 pc3 t20 t21 t22 st3 ↦
                  let adj3 := packTriples (Nat.add M 4) M adj2 F2 t20 t21 t22
                  checkParts9Sym f3 pc3 3 e0 e1 e2 e3 e4 e5 e6 e7 e8 true allBranchMask28
                    (fun _ _ t30 t31 t32 st4 ↦
                      match st4 with
                      | [] => none
                      | w :: ws =>
                        let adj4 := packTriples (Nat.add M 4) M adj3 F3 t30 t31 t32
                        if chkLeaf adj4 (lineKey0 M E em pm) w then some ws else none)
                    st3) st2) st1) wits
  have hnone : res = none := by
    dsimp only [res]
    rw [← hem, ← hpm]
    refine checkParts9Sym_eq_none hM13 hinj (by omega : 0 < 4) false hforb0' hcol0'
      (ha ▸ hfpts0.1) h0_lt h0_pm hmono0 ha0_t0 hu0_0 hmask_b
      (fun f1 pc1 st1 hspec1 ↦ ?_) wits
    rcases hspec1 with hfls | ⟨hforb1, hcol1⟩
    · cases hfls
    set adj1 := packTriples (M + 4) M (mkAdjBase M E (List.ofFn d.em)) F0
      (d0.triples (ord 0) 0) (d0.triples (ord 0) 1) (d0.triples (ord 0) 2)
    have hadj1 : AdjSpec hME d0 ord 1 adj1 := by
      dsimp only [adj1]; rw [← hF0]
      exact adjSpec_step (by omega : 0 < 4) hadj0' rfl rfl rfl
    rcases canonicalizeAtDepth hE hd0_eq.1 hinj (by omega : 1 < 4) (hcol1 (by omega)) with
      ⟨d1, hd1_eq, hv0_1, hu0_1, hmono1⟩
    rcases depthEquiv_preserves_specs hd1_eq hforb1 (hcol1 (by omega)) hadj1 with
      ⟨hforb1', hcol1', hadj1'⟩
    have hpm1 : d1.pm = d0.pm := hd1_eq.2.2.1
    have h1_pm : ∀ q : Fin M, q.1 ∈ [b0, b1, b2, b3, b4, b5, b6, b7, b8] ↔
        (d1.pm q).testBit (ord 1).1 = false := by rw [hpm1, hF1]; exact hb ▸ hfpts1.2.2
    have hb0_t0 : (d1.triples (ord 1) 0).testBit b0 = true := by
      have hb0_mem : b0 ∈ [b0, b1, b2, b3, b4, b5, b6, b7, b8] := by simp
      refine hv0_1 ⟨b0, h1_lt b0 hb0_mem⟩ ((h1_pm _).mp hb0_mem) fun q hq ↦ ?_
      rcases List.mem_cons.mp ((h1_pm q).mpr hq) with heq | hq'
      · exact le_of_eq heq.symm
      · exact le_of_lt ((List.pairwise_cons.mp (hb ▸ hfpts1.1)).1 q.1 hq')
    refine checkParts9Sym_eq_none hM13 hinj (by omega : 1 < 4) false hforb1' hcol1'
      (hb ▸ hfpts1.1) h1_lt h1_pm hmono1 hb0_t0 hu0_1
      (testBit_allBranchMask28 (t0BitIdx_lt _ _ _ _ _ _ _ _ _))
      (fun f2 pc2 st2 hspec2 ↦ ?_) st1
    rcases hspec2 with hfls | ⟨hforb2, hcol2⟩
    · cases hfls
    set adj2 := packTriples (M + 4) M adj1 F1
      (d1.triples (ord 1) 0) (d1.triples (ord 1) 1) (d1.triples (ord 1) 2)
    have hadj2 : AdjSpec hME d1 ord 2 adj2 := by
      dsimp only [adj2]; rw [← hF1]
      exact adjSpec_step (by omega : 1 < 4) hadj1' rfl rfl rfl
    rcases canonicalizeAtDepth hE hd1_eq.1 hinj (by omega : 2 < 4) (hcol2 (by omega)) with
      ⟨d2, hd2_eq, hv0_2, hu0_2, hmono2⟩
    rcases depthEquiv_preserves_specs hd2_eq hforb2 (hcol2 (by omega)) hadj2 with
      ⟨hforb2', hcol2', hadj2'⟩
    have hpm2 : d2.pm = d0.pm := hd2_eq.2.2.1.trans hpm1
    have h2_pm : ∀ q : Fin M, q.1 ∈ [c0, c1, c2, c3, c4, c5, c6, c7, c8] ↔
        (d2.pm q).testBit (ord 2).1 = false := by rw [hpm2, hF2]; exact hc ▸ hfpts2.2.2
    have hc0_t0 : (d2.triples (ord 2) 0).testBit c0 = true := by
      have hc0_mem : c0 ∈ [c0, c1, c2, c3, c4, c5, c6, c7, c8] := by simp
      refine hv0_2 ⟨c0, h2_lt c0 hc0_mem⟩ ((h2_pm _).mp hc0_mem) fun q hq ↦ ?_
      rcases List.mem_cons.mp ((h2_pm q).mpr hq) with heq | hq'
      · exact le_of_eq heq.symm
      · exact le_of_lt ((List.pairwise_cons.mp (hc ▸ hfpts2.1)).1 q.1 hq')
    refine checkParts9Sym_eq_none hM13 hinj (by omega : 2 < 4) false hforb2' hcol2'
      (hc ▸ hfpts2.1) h2_lt h2_pm hmono2 hc0_t0 hu0_2
      (testBit_allBranchMask28 (t0BitIdx_lt _ _ _ _ _ _ _ _ _))
      (fun f3 pc3 st3 hspec3 ↦ ?_) st2
    rcases hspec3 with hfls | ⟨hforb3, hcol3⟩
    · cases hfls
    set adj3 := packTriples (M + 4) M adj2 F2
      (d2.triples (ord 2) 0) (d2.triples (ord 2) 1) (d2.triples (ord 2) 2)
    have hadj3 : AdjSpec hME d2 ord 3 adj3 := by
      dsimp only [adj3]; rw [← hF2]
      exact adjSpec_step (by omega : 2 < 4) hadj2' rfl rfl rfl
    rcases canonicalizeAtDepth hE hd2_eq.1 hinj (by omega : 3 < 4) (hcol3 (by omega)) with
      ⟨d3, hd3_eq, hv0_3, hu0_3, hmono3⟩
    rcases depthEquiv_preserves_specs hd3_eq hforb3 (hcol3 (by omega)) hadj3 with
      ⟨hforb3', hcol3', hadj3'⟩
    have hpm3 : d3.pm = d0.pm := hd3_eq.2.2.1.trans hpm2
    have h3_pm : ∀ q : Fin M, q.1 ∈ [e0, e1, e2, e3, e4, e5, e6, e7, e8] ↔
        (d3.pm q).testBit (ord 3).1 = false := by rw [hpm3, hF3]; exact he ▸ hfpts3.2.2
    have he0_t0 : (d3.triples (ord 3) 0).testBit e0 = true := by
      have he0_mem : e0 ∈ [e0, e1, e2, e3, e4, e5, e6, e7, e8] := by simp
      refine hv0_3 ⟨e0, h3_lt e0 he0_mem⟩ ((h3_pm _).mp he0_mem) fun q hq ↦ ?_
      rcases List.mem_cons.mp ((h3_pm q).mpr hq) with heq | hq'
      · exact le_of_eq heq.symm
      · exact le_of_lt ((List.pairwise_cons.mp (he ▸ hfpts3.1)).1 q.1 hq')
    refine checkParts9Sym_eq_none hM13 hinj (by omega : 3 < 4) true hforb3' hcol3'
      (he ▸ hfpts3.1) h3_lt h3_pm hmono3 he0_t0 hu0_3
      (testBit_allBranchMask28 (t0BitIdx_lt _ _ _ _ _ _ _ _ _))
      (fun _ _ st4 _ ↦ ?_) st3
    cases st4 with
    | nil => rfl
    | cons w ws =>
      dsimp only
      set adj4 := packTriples (M + 4) M adj3 F3
        (d3.triples (ord 3) 0) (d3.triples (ord 3) 1) (d3.triples (ord 3) 2)
      have hadj4 : AdjSpec hME d3 ord 4 adj4 := by
        dsimp only [adj4]; rw [← hF3]
        exact adjSpec_step (by omega : 3 < 4) hadj3' rfl rfl rfl
      have hunpack : unpackInc (M + 4) adj4 = decompInc hME d3 := by
        funext p l
        change adj4.testBit ((M + 4) * l.1 + p.1) = _
        rw [hadj4 p l]
        have hcond : l.1 = 0 ∨ 13 ≤ l.1 ∨
            ∃ j : Fin 4, j.1 < 4 ∧ (l.1 - 1) / 3 = (ord j).1 := by
          by_cases hl0 : l.1 = 0
          · exact Or.inl hl0
          · by_cases hl13 : 13 ≤ l.1
            · exact Or.inr (Or.inl hl13)
            · rcases hbij.2 ⟨(l.1 - 1) / 3, by omega⟩ with ⟨j, hj⟩
              exact Or.inr (Or.inr ⟨j, j.2, (congrArg Fin.val hj).symm⟩)
        simp only [hcond, ↓reduceIte]
      have hk0 : lineKey0 M E (List.ofFn d.em) (List.ofFn d.pm) =
          lineKeySpec (unpackInc (M + 4) adj4) ⟨0, by omega⟩ := by
        have hem3 : d3.em = d.em :=
          hd3_eq.2.1.trans (hd2_eq.2.1.trans (hd1_eq.2.1.trans hd0_eq.2.1))
        have hpm3' : d3.pm = d.pm := hpm3.trans hd0_eq.2.2.1
        rw [hunpack, lineKey0_eq_spec hE d3, hem3, hpm3']
      change (if chkLeaf adj4 (lineKey0 M E (List.ofFn d.em) (List.ofFn d.pm)) w then
        some ws else none) = none
      cases hcl : chkLeaf adj4 (lineKey0 M E (List.ofFn d.em) (List.ofFn d.pm)) w
      · rfl
      · exfalso
        have hg3 := hd3_eq.1
        have hnot := hleaf (hunpack ▸ hg3.1) (hunpack ▸ hg3.2.2.1) (hunpack ▸ hg3.2.2.2) hk0 hcl
        exact hnot (hunpack ▸ hg3.2.1)
  rw [hnone] at hchk
  cases hchk

/-- Single-pass soundness of `checkMCore` under the full `28`-branch depth-`0` mask
`allBranchMask28`. -/
theorem not_decompGood_of_checkMCore {M E : ℕ} (hME : M = 9 + E) (hE : E ≤ 4)
    {chkLeaf : ℕ → ℕ → ℕ → Bool}
    (hleaf : ∀ {adjLn k0 wit : ℕ},
      IsCombConfig (M + 4) (unpackInc (M + 4) adjLn) →
      (∀ l : Fin (M + 4),
        lineKeySpec (unpackInc (M + 4) adjLn) ⟨0, by omega⟩ ≤
          lineKeySpec (unpackInc (M + 4) adjLn) l) →
      (∀ p : Fin (M + 4),
        lineKeySpec (unpackInc (M + 4) adjLn) ⟨0, by omega⟩ ≤
          lineKeySpec (fun l q ↦ unpackInc (M + 4) adjLn q l) p) →
      k0 = lineKeySpec (unpackInc (M + 4) adjLn) ⟨0, by omega⟩ →
      chkLeaf adjLn k0 wit = true →
      ¬ HasRealGeom (M + 4) (unpackInc (M + 4) adjLn))
    {em pm : List ℕ} {F0 F1 F2 F3 : ℕ} {wits : List ℕ}
    (hchk : checkMCore M E chkLeaf em pm F0 F1 F2 F3 allBranchMask28 wits = true) :
    ∀ d : Decomp M E,
      List.ofFn d.em = em → List.ofFn d.pm = pm → ¬ DecompGood hME d := by
  have hord : ordOk F0 F1 F2 F3 = true := by
    unfold checkMCore at hchk
    cases ho : ordOk F0 F1 F2 F3
    · simp [ho] at hchk
    · rfl
  exact checkMCore_sound hME hE hleaf (parts := [(allBranchMask28, wits)]) hord
    (by simp only [List.foldl_cons, List.foldl_nil]; decide)
    (fun p hp ↦ by rcases List.mem_singleton.mp hp with rfl; exact hchk)

end BacktrackCore

section ConfigurationVerifiers

/-! ## 2. Specialization to `(16_4)` and `(17_4)` Configurations -/

/-- Leaf-witnessed backtrack verifier for `(16_4)` configurations (`M = 12, E = 3`). -/
@[expose] def checkM16 (cat : CatTree) (em pm : List ℕ)
    (F0 F1 F2 F3 : ℕ) (wits : List ℕ) : Bool :=
  checkMCore 12 3 (checkLeaf16 cat) em pm F0 F1 F2 F3 allBranchMask28 wits

/-- Masked depth-`0` backtrack verifier for `(17_4)` configurations (`M = 13, E = 4`). -/
@[expose] def checkM17Mask (cat : CatTree) (em pm : List ℕ)
    (F0 F1 F2 F3 mask : ℕ) (wits : List ℕ) : Bool :=
  checkMCore 13 4 (checkLeaf17 cat) em pm F0 F1 F2 F3 mask wits

/-- Full leaf-witnessed backtrack verifier for `(17_4)` configurations (`M = 13, E = 4`). -/
@[expose] def checkM17 (cat : CatTree) (em pm : List ℕ)
    (F0 F1 F2 F3 : ℕ) (wits : List ℕ) : Bool :=
  checkM17Mask cat em pm F0 F1 F2 F3 allBranchMask28 wits

/-- `checkM17` specializes `checkM17Mask` to the full `28`-branch depth-`0` mask
`allBranchMask28`. -/
theorem checkM17_eq_checkM17Mask (cat : CatTree) (em pm : List ℕ)
    (F0 F1 F2 F3 : ℕ) (wits : List ℕ) :
    checkM17 cat em pm F0 F1 F2 F3 wits =
      checkM17Mask cat em pm F0 F1 F2 F3 allBranchMask28 wits := rfl

/-- Soundness of the backtrack verifier `checkM16` for `(16_4)` configurations. -/
theorem not_decompGood_of_checkM16 {cat : CatTree} {em pm : List ℕ}
    {F0 F1 F2 F3 : ℕ} {wits : List ℕ}
    (hcat : CatSafe 16 cat)
    (hchk : checkM16 cat em pm F0 F1 F2 F3 wits = true) :
    ∀ d : Decomp 12 3,
      List.ofFn d.em = em → List.ofFn d.pm = pm → ¬ DecompGood (by omega) d := by
  unfold checkM16 at hchk
  exact not_decompGood_of_checkMCore (by omega) (by omega)
    (fun hc hmL hmP hk0 hl ↦ not_hasRealGeom_of_checkLeaf16 hc hcat hmL hmP hk0 hl)
    hchk

/-- Soundness of the backtrack verifier `checkM17` for `(17_4)` configurations. -/
theorem not_decompGood_of_checkM17 {cat : CatTree} {em pm : List ℕ}
    {F0 F1 F2 F3 : ℕ} {wits : List ℕ}
    (hcat : CatSafe 17 cat)
    (hchk : checkM17 cat em pm F0 F1 F2 F3 wits = true) :
    ∀ d : Decomp 13 4,
      List.ofFn d.em = em → List.ofFn d.pm = pm → ¬ DecompGood (by omega) d := by
  unfold checkM17 checkM17Mask at hchk
  exact not_decompGood_of_checkMCore (by omega) (by omega)
    (fun hc hmL hmP hk0 hl ↦ not_hasRealGeom_of_checkLeaf17 hc hcat hmL hmP hk0 hl)
    hchk

/-- Soundness of splitting depth-`0` branches of `(17_4)` across multiple masked witness
chunks jointly covering `allBranchMask28`. -/
theorem not_decompGood_of_checkM17Split {cat : CatTree} {em pm : List ℕ}
    {F0 F1 F2 F3 : ℕ} {parts : List (ℕ × List ℕ)}
    (hcat : CatSafe 17 cat)
    (hord : ordOk F0 F1 F2 F3 = true)
    (hcov : (parts.foldl (fun acc p ↦ Nat.lor acc p.1) 0 &&& allBranchMask28) =
      allBranchMask28)
    (hparts : ∀ p ∈ parts, checkM17Mask cat em pm F0 F1 F2 F3 p.1 p.2 = true) :
    ∀ d : Decomp 13 4,
      List.ofFn d.em = em → List.ofFn d.pm = pm → ¬ DecompGood (by omega) d :=
  checkMCore_sound (by omega) (by omega)
    (fun hc hmL hmP hk0 hl ↦ not_hasRealGeom_of_checkLeaf17 hc hcat hmL hmP hk0 hl)
    hord hcov hparts

end ConfigurationVerifiers

end PaperLib.PointConfiguration
