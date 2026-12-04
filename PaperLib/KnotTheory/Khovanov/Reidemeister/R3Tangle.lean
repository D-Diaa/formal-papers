/-
Copyright (c) 2026 PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.KnotTheory.Khovanov.Reidemeister.AdjoinCircle
public import TauCeti.KnotTheory.PDCode.Reidemeister.Three.Planar

/-!
# Local Tangle Combinatorics for Reidemeister III Invariance

This module develops the finite 12-slot combinatorics and circle-set equivalences for the braid
form of the third Reidemeister move (`σ₁ σ₂ σ₁ ↦ σ₂ σ₁ σ₂`, `TauCeti.PDCode.reidemeisterThree`):

- `Sm3`: a computable triple of Booleans representing local smoothing choices or over-pair
  indicators at the three triangle crossings.
- `r3ExtSlot`, `r3IntArc`, `r3PortOf`, `r3PortMatch`, `r3LoopFree`: finite 12-slot boundary-port
  matching and loop detection for the 3-crossing tangle before (`isDp = false`) and after
  (`isDp = true`) the move.
- `r3CrossPerm`, `r3CornerSm`, `r3TIso`: for each of the 6 acyclic over-pair triples, explicit
  permutations of the 3 triangle crossings placing the loop corner at `B01` and aligning the
  remaining 5 corners with `R3Algebra.r3RightContractionIso` (`r3TIso = true`) or
  `R3Algebra.r3LeftContractionIso` (`r3TIso = false`).
- `tangleResolvedCircleEquiv`: unified resolved-circle bijection between ANY two loop-free
  smoothings of `D` or `D.reidemeisterThree c` sharing the same exterior state and boundary-port
  matching.
- `tangleResolvedCircleEquiv_resolutionEdgeMap`: generic saddle-commutation theorem showing that
  any pair of loop-free single-crossing edges with matching boundary-port bijections intertwine
  their Khovanov saddle maps `resolutionEdgeMap` (covers both exterior cube edges and all
  interior Bar-Natan square/corner equations uniformly).
- `tangleLoopResolvedCircleEquiv`: resolved-circle bijection from the unique loop corner `B01` to
  `base ⊕ Unit`, together with its split-projection (`projEpsLinear`) and merge-inclusion
  (`inclOneLinear`) identities.

## References

- M. Khovanov, *A categorification of the Jones polynomial*, Duke Math. J. **101** (2000),
  no. 3, 359–426, §5.3.
- D. Bar-Natan, *On Khovanov's categorification of the Jones polynomial*, Algebr. Geom. Topol.
  **2** (2002), 337–370, §3.5.3.
- D. Bar-Natan, *Khovanov's homology for tangles and cobordisms*, Geom. Topol. **9** (2005),
  1443–1499, §4.3.
-/

public section

open Finset PiTensorProduct DualNumber TauCeti TauCeti.Khovanov TauCeti.PDCode

namespace PaperLib.KhovanovReidemeister

/-! ### Finite 12-slot combinatorics -/

/-- A computable triple of Booleans indexing local smoothing choices or over-pair indicators
at the three crossings of an R3 triangle. -/
abbrev Sm3 := Bool × Bool × Bool

/-- Evaluate a `Sm3` triple at a `Fin 3` index. -/
def Sm3.apply (sm : Sm3) : Fin 3 → Bool
  | ⟨0, _⟩ => sm.1
  | ⟨1, _⟩ => sm.2.1
  | ⟨2, _⟩ => sm.2.2

/-- Construct a `Sm3` triple from a function `Fin 3 → Bool`. -/
def Sm3.ofFn (f : Fin 3 → Bool) : Sm3 := (f 0, f 1, f 2)

@[simp]
theorem Sm3.apply_ofFn (f : Fin 3 → Bool) (i : Fin 3) : (Sm3.ofFn f).apply i = f i := by
  fin_cases i <;> rfl

/-- Computable local slot pairing matching `TauCeti.PDCode.slotSmoothing`. -/
def r3SlotSm (b : Bool) (k : Fin 4) : Fin 4 :=
  if b then ![1, 0, 3, 2] k else ![3, 2, 1, 0] k

theorem r3SlotSm_eq_slotSmoothing (b : Bool) (k : Fin 4) :
    r3SlotSm b k = slotSmoothing b k := by
  cases b <;> fin_cases k <;>
    simp only [r3SlotSm, slotSmoothing_true, slotSmoothing_false, Equiv.Perm.coe_mul,
      Function.comp_apply, Equiv.swap_apply_def, ↓reduceIte] <;> decide

/-- The 6 external boundary ports of the R3 tangle before (`isDp = false`) and after
(`isDp = true`) the move. -/
def r3ExtSlot (isDp : Bool) (p : Fin 6) : Fin 3 × Fin 4 :=
  if isDp then
    ![(1, 0), (0, 0), (2, 2), (0, 3), (1, 1), (2, 1)] p
  else
    ![(0, 0), (0, 3), (1, 2), (1, 3), (2, 1), (2, 2)] p

theorem r3ExtSlot_true_eq (p : Fin 6) :
    r3ExtSlot true p = reidemeisterThreeSlots (r3ExtSlot false p) := by
  fin_cases p <;> simp [r3ExtSlot, reidemeisterThreeSlots_apply]

/-- Look up the external boundary port index `0..5` of a local slot, or `none` if internal. -/
def r3ExtIdx (isDp : Bool) (z : Fin 3 × Fin 4) : Option (Fin 6) :=
  (List.finRange 6).find? fun p ↦ decide (r3ExtSlot isDp p = z)

/-- The internal triangle arc partner of a local slot, or `none` for an external port. -/
def r3IntArc (isDp : Bool) (z : Fin 3 × Fin 4) : Option (Fin 3 × Fin 4) :=
  if isDp then
    match z with
    | (0, 1) => some (1, 3) | (1, 3) => some (0, 1)
    | (1, 2) => some (2, 0) | (2, 0) => some (1, 2)
    | (0, 2) => some (2, 3) | (2, 3) => some (0, 2)
    | _ => none
  else
    match z with
    | (0, 2) => some (1, 0) | (1, 0) => some (0, 2)
    | (1, 1) => some (2, 3) | (2, 3) => some (1, 1)
    | (0, 1) => some (2, 0) | (2, 0) => some (0, 1)
    | _ => none

/-- Walk alternating `r3SlotSm` and `r3IntArc` starting from a local slot, returning the
external port reached within `k` steps, or `none` if the component is a closed internal loop. -/
def r3Walk (isDp : Bool) (sm : Sm3) : ℕ → Fin 3 × Fin 4 → Option (Fin 6)
  | 0, _ => none
  | k + 1, z =>
    let z' := (z.1, r3SlotSm (sm.apply z.1) z.2)
    match r3ExtIdx isDp z' with
    | some p => some p
    | none =>
      match r3IntArc isDp z' with
      | some w => r3Walk isDp sm k w
      | none => none

/-- Canonical minimum external port `0..5` in the local component of slot `z`, or `none` if `z`
lies on an internal closed loop. -/
def r3PortOf (isDp : Bool) (sm : Sm3) (z : Fin 3 × Fin 4) : Option (Fin 6) :=
  let a := r3Walk isDp sm 6 z
  let b := match r3ExtIdx isDp z with
    | some p => some p
    | none => match r3IntArc isDp z with
      | some w => r3Walk isDp sm 6 w
      | none => none
  match a, b with
  | some p, some q => some (min p q)
  | some p, none => some p
  | none, some q => some q
  | none, none => none

/-- The boundary-port matching induced by `(isDp, sm)`: pairs each external port `p` with the
external port at the other end of its tangle strand. -/
def r3PortMatch (isDp : Bool) (sm : Sm3) (p : Fin 6) : Fin 6 :=
  (r3Walk isDp sm 6 (r3ExtSlot isDp p)).getD p

/-- A local smoothing is loop-free when every one of the 12 local slots reaches an external port. -/
def r3LoopFree (isDp : Bool) (sm : Sm3) : Bool :=
  (List.finRange 3).all fun i ↦ (List.finRange 4).all fun k ↦ (r3PortOf isDp sm (i, k)).isSome

/-- The unique local smoothing with an internal closed loop. -/
def r3LoopSm : Sm3 := (false, true, false)

/-- Acyclicity predicate for a triple of over-pair indicators at an R3 triangle. -/
def r3Acyclic (o : Sm3) : Bool := !(o.1 == o.2.2 && o.2.1 != o.1)

/-- Selects `r3RightContractionIso` (`true`) vs `r3LeftContractionIso` (`false`). -/
def r3TIso (o : Sm3) : Bool := (o.1 != o.2.1) != o.2.2

/-- Computable map `Fin 3 → Fin 3` sending cube positions `(0, 1, 2) = (bit_c, bit_b, bit_a)` to
the original triangle crossing indices of `D` (`isDp = false`) or `D.reidemeisterThree c`
(`isDp = true`). -/
def r3PosToOrig (o : Sm3) (isDp : Bool) (pos : Fin 3) : Fin 3 :=
  let d : Fin 3 :=
    match o with
    | (false, false, false) => ![1, 2, 0] pos
    | (false, false, true)  => ![2, 0, 1] pos
    | (false, true,  true)  => ![2, 1, 0] pos
    | (true,  false, false) => ![1, 2, 0] pos
    | (true,  true,  false) => ![0, 2, 1] pos
    | (true,  true,  true)  => ![2, 1, 0] pos
    | _ => pos
  if isDp then ![2, 1, 0] d else d

/-- Inverse of `r3PosToOrig`: maps original triangle crossing index to its cube position
`0` (`bit_c`), `1` (`bit_b`), or `2` (`bit_a`). -/
def r3OrigToPos (o : Sm3) (isDp : Bool) (orig : Fin 3) : Fin 3 :=
  let orig' : Fin 3 := if isDp then ![2, 1, 0] orig else orig
  match o with
  | (false, false, false) => ![2, 0, 1] orig'
  | (false, false, true)  => ![1, 2, 0] orig'
  | (false, true,  true)  => ![2, 1, 0] orig'
  | (true,  false, false) => ![2, 0, 1] orig'
  | (true,  true,  false) => ![0, 2, 1] orig'
  | (true,  true,  true)  => ![2, 1, 0] orig'
  | _ => orig'

/-- Equivalence of `Fin 3` sending original triangle crossing index to cube position `(c, b, a)`. -/
def r3CrossPerm (o : Sm3) (isDp : Bool) : Equiv.Perm (Fin 3) where
  toFun := r3OrigToPos o isDp
  invFun := r3PosToOrig o isDp
  left_inv := by intro x; revert o isDp x; decide
  right_inv := by intro x; revert o isDp x; decide

/-- Local smoothing triple of `D` (`isDp = false`) or `D.reidemeisterThree c` (`isDp = true`)
at cube corner bits `(a, b, c)` after reordering by `r3CrossPerm o isDp`. -/
def r3CornerSm (o : Sm3) (isDp : Bool) (a b c : Bool) : Sm3 :=
  let o' : Sm3 := if isDp then (o.2.2, o.2.1, o.1) else o
  let bitOf (k : Fin 3) : Bool :=
    match r3OrigToPos o isDp k with
    | ⟨0, _⟩ => c
    | ⟨1, _⟩ => b
    | ⟨2, _⟩ => a
  let smAt (k : Fin 3) : Bool := if bitOf k then !o'.apply k else o'.apply k
  (smAt 0, smAt 1, smAt 2)

/-- Extensionality for `Sm3` triples via `Sm3.apply`. -/
theorem Sm3.ext {s₁ s₂ : Sm3} (h : ∀ k : Fin 3, s₁.apply k = s₂.apply k) : s₁ = s₂ := by
  have h0 := h 0; have h1 := h 1; have h2 := h 2
  rcases s₁ with ⟨a₁, b₁, c₁⟩
  rcases s₂ with ⟨a₂, b₂, c₂⟩
  simp only [Sm3.apply] at h0 h1 h2
  simp [h0, h1, h2]

/-- Acyclicity criterion for an over-strand triple `o : Sm3`. -/
theorem r3Acyclic_of_imp {o : Sm3} (h : o.apply 0 = o.apply 2 → o.apply 1 = o.apply 0) :
    r3Acyclic o = true := by
  rcases o with ⟨a, b, c⟩
  simp only [Sm3.apply] at h
  simp only [r3Acyclic]
  cases a <;> cases b <;> cases c <;> simp_all

/-- Evaluation of `r3CrossPerm` at `k : Fin 3`. -/
theorem r3CrossPerm_apply (o : Sm3) (isDp : Bool) (k : Fin 3) :
    r3CrossPerm o isDp k = r3OrigToPos o isDp k := by rfl

/-- Evaluation of `(r3CornerSm o isDp a b c).apply k`. -/
theorem r3CornerSm_apply (o : Sm3) (isDp : Bool) (a b c : Bool) (k : Fin 3) :
    (r3CornerSm o isDp a b c).apply k =
      let bit : Bool :=
        match r3CrossPerm o isDp k with
        | ⟨0, _⟩ => c
        | ⟨1, _⟩ => b
        | ⟨2, _⟩ => a
      let ov : Bool :=
        if isDp then o.apply (![2, 1, 0] k) else o.apply k
      if bit then !ov else ov := by
  revert o isDp a b c k; decide

/-! ### Decidable finite properties of the 12-slot tangle -/

theorem r3ExtSlot_injective (isDp : Bool) : Function.Injective (r3ExtSlot isDp) := by
  intro p q h; revert isDp p q h; decide

theorem r3ExtIdx_r3ExtSlot (isDp : Bool) (p : Fin 6) :
    r3ExtIdx isDp (r3ExtSlot isDp p) = some p := by
  revert isDp p; decide

theorem r3ExtIdx_eq_some_iff (isDp : Bool) (z : Fin 3 × Fin 4) (p : Fin 6) :
    r3ExtIdx isDp z = some p ↔ z = r3ExtSlot isDp p := by
  revert isDp z p; decide

theorem r3ExtIdx_none_iff_intArc_isSome (isDp : Bool) (z : Fin 3 × Fin 4) :
    (r3ExtIdx isDp z).isNone = (r3IntArc isDp z).isSome := by
  revert isDp z; decide

theorem r3IntArc_symm (isDp : Bool) (z w : Fin 3 × Fin 4) :
    r3IntArc isDp z = some w ↔ r3IntArc isDp w = some z := by
  revert isDp z w; decide

theorem r3PortOf_r3SlotSm (isDp : Bool) (sm : Sm3) (z : Fin 3 × Fin 4) :
    r3PortOf isDp sm (z.1, r3SlotSm (sm.apply z.1) z.2) = r3PortOf isDp sm z := by
  revert isDp sm z; decide

theorem r3PortOf_intArc (isDp : Bool) (sm : Sm3) (z w : Fin 3 × Fin 4)
    (h : r3IntArc isDp z = some w) :
    r3PortOf isDp sm w = r3PortOf isDp sm z := by
  revert isDp sm z w h; decide

theorem r3PortOf_extSlot (isDp : Bool) (sm : Sm3) (p : Fin 6) :
    r3PortOf isDp sm (r3ExtSlot isDp p) = some (min (r3PortMatch isDp sm p) p) := by
  revert isDp sm p; decide

theorem r3PortMatch_involutive (isDp : Bool) (sm : Sm3) (p : Fin 6) :
    r3PortMatch isDp sm (r3PortMatch isDp sm p) = p := by
  revert isDp sm p; decide

theorem r3Walk_extSlot (isDp : Bool) (sm : Sm3) (p : Fin 6) :
    r3Walk isDp sm 6 (r3ExtSlot isDp p) = some (r3PortMatch isDp sm p) := by
  revert isDp sm p; decide

theorem r3PortOf_eq_some_of_loopFree (isDp : Bool) (sm : Sm3) (h : r3LoopFree isDp sm = true)
    (z : Fin 3 × Fin 4) : (r3PortOf isDp sm z).isSome = true := by
  revert isDp sm h z; decide

theorem r3PortOf_loopRep (isDp : Bool) : r3PortOf isDp r3LoopSm (0, 2) = none := by
  revert isDp; decide

theorem r3LoopSlot_connected (isDp : Bool) (z : Fin 3 × Fin 4)
    (hz : r3PortOf isDp r3LoopSm z = none) :
    (z = (0, 2)) ∨
    (z = (0, 1)) ∨
    (z = (if isDp then (2, 3) else (2, 0))) ∨
    (z = (if isDp then (2, 0) else (2, 3))) ∨
    (z = (if isDp then (1, 2) else (1, 1))) ∨
    (z = (if isDp then (1, 3) else (1, 0))) := by
  revert isDp z hz; decide

/-! ### Finite corner verification for all 6 acyclic over-pair triples -/

theorem r3Corner_B01_eq_loopSm (o : Sm3) (ho : r3Acyclic o = true) (isDp : Bool) :
    r3CornerSm o isDp (r3TIso o) false true = r3LoopSm := by
  revert o ho isDp; decide

theorem r3Corner_loopFree_nonB01 (o : Sm3) (ho : r3Acyclic o = true) (isDp : Bool)
    (a b c : Bool) (h : !(a == r3TIso o && b == false && c == true) = true) :
    r3LoopFree isDp (r3CornerSm o isDp a b c) = true := by
  revert o ho isDp a b c h; decide

theorem r3Corner_A00_match (o : Sm3) (ho : r3Acyclic o = true) (p : Fin 6) :
    r3PortMatch false (r3CornerSm o false (!r3TIso o) false false) p =
      r3PortMatch true (r3CornerSm o true (!r3TIso o) false false) p := by
  revert o ho p; decide

theorem r3Corner_A01_A10'_match (o : Sm3) (ho : r3Acyclic o = true) (p : Fin 6) :
    r3PortMatch false (r3CornerSm o false (!r3TIso o) false true) p =
      r3PortMatch true (r3CornerSm o true (!r3TIso o) true false) p := by
  revert o ho p; decide

theorem r3Corner_A10_A01'_match (o : Sm3) (ho : r3Acyclic o = true) (p : Fin 6) :
    r3PortMatch false (r3CornerSm o false (!r3TIso o) true false) p =
      r3PortMatch true (r3CornerSm o true (!r3TIso o) false true) p := by
  revert o ho p; decide

theorem r3Corner_A11_match (o : Sm3) (ho : r3Acyclic o = true) (p : Fin 6) :
    r3PortMatch false (r3CornerSm o false (!r3TIso o) true true) p =
      r3PortMatch true (r3CornerSm o true (!r3TIso o) true true) p := by
  revert o ho p; decide

theorem r3Corner_B10_match (o : Sm3) (ho : r3Acyclic o = true) (p : Fin 6) :
    r3PortMatch false (r3CornerSm o false (r3TIso o) true false) p =
      r3PortMatch true (r3CornerSm o true (r3TIso o) true false) p := by
  revert o ho p; decide

theorem r3Corner_B00_B01_match (o : Sm3) (ho : r3Acyclic o = true) (isDp : Bool) (p : Fin 6) :
    r3PortMatch isDp (r3CornerSm o isDp (r3TIso o) false false) p =
      r3PortMatch isDp (r3CornerSm o isDp (r3TIso o) false true) p := by
  revert o ho isDp p; decide

theorem r3Corner_B11_B01_match (o : Sm3) (ho : r3Acyclic o = true) (isDp : Bool) (p : Fin 6) :
    r3PortMatch isDp (r3CornerSm o isDp (r3TIso o) true true) p =
      r3PortMatch isDp (r3CornerSm o isDp (r3TIso o) false true) p := by
  revert o ho isDp p; decide

theorem r3Corner_A01_B01_match (o : Sm3) (ho : r3Acyclic o = true) (isDp : Bool) (p : Fin 6) :
    r3PortMatch isDp (r3CornerSm o isDp (!r3TIso o) false true) p =
      r3PortMatch isDp (r3CornerSm o isDp (r3TIso o) false true) p := by
  revert o ho isDp p; decide

/-! ### Connecting 12-slot combinatorics to `PDCode.CircleStep` -/

noncomputable section

section BasicR3Code

variable {n : ℕ} (D : PDCode n) (c : Fin 3 ↪ Fin n)

/-- Select `D` (`isDp = false`) or `D.reidemeisterThree c` (`isDp = true`). -/
def r3Code (isDp : Bool) : PDCode n :=
  if isDp then D.reidemeisterThree c else D

@[simp]
theorem r3Code_false : r3Code D c false = D := by simp [r3Code]

@[simp]
theorem r3Code_true : r3Code D c true = D.reidemeisterThree c := by simp [r3Code]

theorem r3Code_crossing (isDp : Bool) (i : Fin n) (k : Fin 4) :
    (r3Code D c isDp).crossing i k = D.crossing i k := by
  cases isDp
  · simp [r3Code]
  · rw [r3Code_true]; exact D.reidemeisterThree_crossing c i k

@[simp]
theorem r3Code_halfEdge (isDp : Bool) : (r3Code D c isDp).halfEdge = D.halfEdge := by
  cases isDp <;> simp [r3Code]

@[simp]
theorem r3Code_crossinglessComponentCount (isDp : Bool) :
    (r3Code D c isDp).crossinglessComponentCount = D.crossinglessComponentCount := by
  cases isDp <;> simp [r3Code]

theorem r3Code_overPair_of_notMem (isDp : Bool) {i : Fin n} (hi : i ∉ Set.range c) :
    (r3Code D c isDp).overPair i = D.overPair i := by
  cases isDp
  · simp [r3Code]
  · simp only [r3Code_true, reidemeisterThree_overPair]
    have h0 : i ≠ c 0 := fun h ↦ hi ⟨0, h.symm⟩
    have h2 : i ≠ c 2 := fun h ↦ hi ⟨2, h.symm⟩
    rw [Equiv.swap_apply_of_ne_of_ne h0 h2]

theorem r3Code_isPlanar (h : D.HasReidemeisterThreeTriangleArcs c) (hD : D.IsPlanar)
    (isDp : Bool) : (r3Code D c isDp).IsPlanar := by
  cases isDp
  · simpa [r3Code] using hD
  · simpa [r3Code] using (isPlanar_reidemeisterThree_iff D c h).mpr hD

/-- The local smoothing triple of `r3Code D c isDp` at state `s`. -/
def r3LocalSm (isDp : Bool) (s : Fin n → Bool) : Sm3 :=
  Sm3.ofFn fun i ↦ (r3Code D c isDp).smoothingChoice s (c i)

theorem r3LocalSm_apply (isDp : Bool) (s : Fin n → Bool) (i : Fin 3) :
    (r3LocalSm D c isDp s).apply i = (r3Code D c isDp).smoothingChoice s (c i) := by
  simp [r3LocalSm]

/-- Ambient half-edge of external boundary port `p` in `r3Code D c isDp`. -/
def r3ExtHalf (isDp : Bool) (p : Fin 6) : Fin (4 * n) :=
  D.crossing (c (r3ExtSlot isDp p).1) (r3ExtSlot isDp p).2

theorem r3ExtHalf_def (isDp : Bool) (p : Fin 6) :
    r3ExtHalf D c isDp p = D.crossing (c (r3ExtSlot isDp p).1) (r3ExtSlot isDp p).2 := by
  simp [r3ExtHalf]

private theorem r3IntArc_false_cases (z w : Fin 3 × Fin 4) (h : r3IntArc false z = some w) :
    (z = (0, 2) ∧ w = (1, 0)) ∨ (z = (1, 0) ∧ w = (0, 2)) ∨
    (z = (1, 1) ∧ w = (2, 3)) ∨ (z = (2, 3) ∧ w = (1, 1)) ∨
    (z = (0, 1) ∧ w = (2, 0)) ∨ (z = (2, 0) ∧ w = (0, 1)) := by
  revert z w h; decide

private theorem r3IntArc_true_cases (z w : Fin 3 × Fin 4) (h : r3IntArc true z = some w) :
    (z = (0, 1) ∧ w = (1, 3)) ∨ (z = (1, 3) ∧ w = (0, 1)) ∨
    (z = (1, 2) ∧ w = (2, 0)) ∨ (z = (2, 0) ∧ w = (1, 2)) ∨
    (z = (0, 2) ∧ w = (2, 3)) ∨ (z = (2, 3) ∧ w = (0, 2)) := by
  revert z w h; decide

/-- Internal arcs of `r3Code D c isDp` match `r3IntArc isDp`. -/
theorem r3Code_edgePair_intArc (h : D.HasReidemeisterThreeTriangleArcs c) (isDp : Bool)
    {z w : Fin 3 × Fin 4} (harc : r3IntArc isDp z = some w) :
    (r3Code D c isDp).edgePair.val (D.crossing (c z.1) z.2) = D.crossing (c w.1) w.2 := by
  obtain ⟨h1, h2, h3⟩ := (hasReidemeisterThreeTriangleArcs_iff D c).mp h
  have h1' : D.edgePair.val (D.crossing (c 1) 0) = D.crossing (c 0) 2 := by
    rw [← h1, D.edgePair.prop.apply_apply]
  have h2' : D.edgePair.val (D.crossing (c 2) 3) = D.crossing (c 1) 1 := by
    rw [← h2, D.edgePair.prop.apply_apply]
  have h3' : D.edgePair.val (D.crossing (c 2) 0) = D.crossing (c 0) 1 := by
    rw [← h3, D.edgePair.prop.apply_apply]
  cases isDp
  · simp only [r3Code_false]
    rcases r3IntArc_false_cases z w harc with
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact h1
    · exact h1'
    · exact h2
    · exact h2'
    · exact h3
    · exact h3'
  · have ⟨hp1, hp2, hp3⟩ := D.reidemeisterThree_triangleArcs c h
    have hp1' : (D.reidemeisterThree c).edgePair.val (D.crossing (c 1) 3) = D.crossing (c 0) 1 := by
      rw [← hp1, (D.reidemeisterThree c).edgePair.prop.apply_apply]
    have hp2' : (D.reidemeisterThree c).edgePair.val (D.crossing (c 2) 0) = D.crossing (c 1) 2 := by
      rw [← hp2, (D.reidemeisterThree c).edgePair.prop.apply_apply]
    have hp3' : (D.reidemeisterThree c).edgePair.val (D.crossing (c 2) 3) = D.crossing (c 0) 2 := by
      rw [← hp3, (D.reidemeisterThree c).edgePair.prop.apply_apply]
    simp only [r3Code_true]
    rcases r3IntArc_true_cases z w harc with
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hp1
    · exact hp1'
    · exact hp2
    · exact hp2'
    · exact hp3
    · exact hp3'

theorem circleStep_r3SlotSm (isDp : Bool) (s : Fin n → Bool) (i : Fin 3) (k : Fin 4) :
    (r3Code D c isDp).CircleStep s (D.crossing (c i) k)
      (D.crossing (c i) (r3SlotSm ((r3LocalSm D c isDp s).apply i) k)) := by
  right
  rw [r3SlotSm_eq_slotSmoothing, r3LocalSm_apply, ← r3Code_crossing D c isDp,
    ← r3Code_crossing D c isDp]
  simp only [crossing_apply, smoothingTurn_crossing]

/-- Walking `r3Walk` produces a `CircleStep` equivalence to the reached external boundary port. -/
theorem eqvGen_circleStep_of_r3Walk (h : D.HasReidemeisterThreeTriangleArcs c) (isDp : Bool)
    (s : Fin n → Bool) :
    ∀ (k : ℕ) (z : Fin 3 × Fin 4) (p : Fin 6),
      r3Walk isDp (r3LocalSm D c isDp s) k z = some p →
      Relation.EqvGen ((r3Code D c isDp).CircleStep s)
        (D.crossing (c z.1) z.2) (r3ExtHalf D c isDp p)
  | 0, _, _, hw => by simp [r3Walk] at hw
  | k + 1, z, p, hw => by
    let z' : Fin 3 × Fin 4 := (z.1, r3SlotSm ((r3LocalSm D c isDp s).apply z.1) z.2)
    have hstep1 : Relation.EqvGen ((r3Code D c isDp).CircleStep s)
        (D.crossing (c z.1) z.2) (D.crossing (c z'.1) z'.2) :=
      Relation.EqvGen.rel _ _ (circleStep_r3SlotSm D c isDp s z.1 z.2)
    have hw' : (match r3ExtIdx isDp z' with
      | some q => some q
      | none => match r3IntArc isDp z' with
        | some w => r3Walk isDp (r3LocalSm D c isDp s) k w
        | none => none) = some p := hw
    cases hidx : r3ExtIdx isDp z' with
    | some q =>
      rw [hidx] at hw'
      have hqp : q = p := Option.some.inj hw'
      subst hqp
      have hz' : z' = r3ExtSlot isDp q := (r3ExtIdx_eq_some_iff isDp z' q).mp hidx
      simpa [r3ExtHalf, hz'] using hstep1
    | none =>
      rw [hidx] at hw'
      cases harc : r3IntArc isDp z' with
      | none => rw [harc] at hw'; cases hw'
      | some w =>
        rw [harc] at hw'
        have hstep2 : Relation.EqvGen ((r3Code D c isDp).CircleStep s)
            (D.crossing (c z'.1) z'.2) (D.crossing (c w.1) w.2) :=
          Relation.EqvGen.rel _ _ (Or.inl (r3Code_edgePair_intArc D c h isDp harc).symm)
        exact Relation.EqvGen.trans _ _ _ hstep1
          (Relation.EqvGen.trans _ _ _ hstep2 (eqvGen_circleStep_of_r3Walk h isDp s k w p hw'))

/-- Whenever `r3PortOf` returns `some p`, the local slot is `CircleStep`-equivalent to external
port `p`. -/
theorem eqvGen_circleStep_of_r3PortOf (h : D.HasReidemeisterThreeTriangleArcs c) (isDp : Bool)
    (s : Fin n → Bool) (z : Fin 3 × Fin 4) (p : Fin 6)
    (hp : r3PortOf isDp (r3LocalSm D c isDp s) z = some p) :
    Relation.EqvGen ((r3Code D c isDp).CircleStep s)
      (D.crossing (c z.1) z.2) (r3ExtHalf D c isDp p) := by
  have hrelA : ∀ q, r3Walk isDp (r3LocalSm D c isDp s) 6 z = some q →
      Relation.EqvGen ((r3Code D c isDp).CircleStep s)
        (D.crossing (c z.1) z.2) (r3ExtHalf D c isDp q) :=
    fun q hq ↦ eqvGen_circleStep_of_r3Walk D c h isDp s 6 z q hq
  have hrelB : ∀ q, (match r3ExtIdx isDp z with
      | some r => some r
      | none => match r3IntArc isDp z with
        | some w => r3Walk isDp (r3LocalSm D c isDp s) 6 w
        | none => none) = some q →
      Relation.EqvGen ((r3Code D c isDp).CircleStep s)
        (D.crossing (c z.1) z.2) (r3ExtHalf D c isDp q) := by
    intro q hq
    cases hidx : r3ExtIdx isDp z with
    | some r =>
      rw [hidx] at hq
      have hrq : r = q := Option.some.inj hq
      subst hrq
      have hz := (r3ExtIdx_eq_some_iff isDp z r).mp hidx
      rw [r3ExtHalf, ← hz]; exact Relation.EqvGen.refl _
    | none =>
      rw [hidx] at hq
      cases harc : r3IntArc isDp z with
      | none => rw [harc] at hq; cases hq
      | some w =>
        rw [harc] at hq
        exact Relation.EqvGen.trans _ _ _
          (Relation.EqvGen.rel _ _ (Or.inl (r3Code_edgePair_intArc D c h isDp harc).symm))
          (eqvGen_circleStep_of_r3Walk D c h isDp s 6 w q hq)
  dsimp only [r3PortOf] at hp
  generalize ha_eq : r3Walk isDp (r3LocalSm D c isDp s) 6 z = a at hp
  generalize hb_eq : (match r3ExtIdx isDp z with
      | some r => some r
      | none => match r3IntArc isDp z with
        | some w => r3Walk isDp (r3LocalSm D c isDp s) 6 w
        | none => none) = b at hp
  rcases a with _ | p1 <;> rcases b with _ | q1
  · cases hp
  · cases Option.some.inj hp; exact hrelB p hb_eq
  · cases Option.some.inj hp; exact hrelA p ha_eq
  · cases Option.some.inj hp
    rcases min_choice p1 q1 with hmin | hmin
    · rw [hmin]; exact hrelA p1 ha_eq
    · rw [hmin]; exact hrelB q1 hb_eq

/-- Every external port `p` is `CircleStep`-equivalent to its matched port `r3PortMatch`. -/
theorem eqvGen_circleStep_portMatch (h : D.HasReidemeisterThreeTriangleArcs c) (isDp : Bool)
    (s : Fin n → Bool) (p : Fin 6) :
    Relation.EqvGen ((r3Code D c isDp).CircleStep s)
      (r3ExtHalf D c isDp p)
      (r3ExtHalf D c isDp (r3PortMatch isDp (r3LocalSm D c isDp s) p)) :=
  eqvGen_circleStep_of_r3Walk D c h isDp s 6 (r3ExtSlot isDp p) _ (r3Walk_extSlot isDp _ p)

theorem edgePair_ext_or_outside (h : D.HasReidemeisterThreeTriangleArcs c) (isDp : Bool)
    (x : Fin (4 * n))
    (hx : ∀ z : Fin 3 × Fin 4, r3IntArc isDp z ≠ none → x ≠ D.crossing (c z.1) z.2) :
    ∀ w : Fin 3 × Fin 4, r3IntArc isDp w ≠ none →
      (r3Code D c isDp).edgePair.val x ≠ D.crossing (c w.1) w.2 := by
  intro w hw heq
  obtain ⟨z, hz⟩ := Option.ne_none_iff_exists'.mp hw
  have hzw : r3IntArc isDp z = some w := (r3IntArc_symm isDp z w).mpr hz
  have h1 := r3Code_edgePair_intArc D c h isDp hz
  have hx' : x = D.crossing (c z.1) z.2 := by
    calc x = (r3Code D c isDp).edgePair.val ((r3Code D c isDp).edgePair.val x) :=
            ((r3Code D c isDp).edgePair.prop.apply_apply x).symm
      _ = (r3Code D c isDp).edgePair.val (D.crossing (c w.1) w.2) := by rw [heq]
      _ = D.crossing (c z.1) z.2 := h1
  exact hx z (by simp [hzw]) hx'

private def r3BdryTransport (isDp₁ isDp₂ : Bool) (x : Fin (4 * n)) : Fin (4 * n) :=
  match isDp₁, isDp₂ with
  | false, true  => D.reidemeisterThreePerm c x
  | true,  false => (D.reidemeisterThreePerm c).symm x
  | _,     _     => x

private theorem r3BdryTransport_outside (isDp₁ isDp₂ : Bool) {i : Fin n} (hi : i ∉ Set.range c)
    (k : Fin 4) :
    r3BdryTransport D c isDp₁ isDp₂ (D.crossing i k) = D.crossing i k := by
  cases isDp₁ <;> cases isDp₂
  · rfl
  · exact D.reidemeisterThreePerm_crossing_of_notMem c hi k
  · rw [r3BdryTransport, Equiv.symm_apply_eq]
    exact (D.reidemeisterThreePerm_crossing_of_notMem c hi k).symm
  · rfl

private theorem r3BdryTransport_extHalf (isDp₁ isDp₂ : Bool) (p : Fin 6) :
    r3BdryTransport D c isDp₁ isDp₂ (r3ExtHalf D c isDp₁ p) = r3ExtHalf D c isDp₂ p := by
  cases isDp₁ <;> cases isDp₂
  · rfl
  · simp only [r3BdryTransport, r3ExtHalf, r3ExtSlot_true_eq, reidemeisterThreePerm_apply_crossing]
  · rw [r3BdryTransport, Equiv.symm_apply_eq]
    simp only [r3ExtHalf, r3ExtSlot_true_eq, reidemeisterThreePerm_apply_crossing]
  · rfl

private theorem r3BdryTransport_edgePair (isDp₁ isDp₂ : Bool) (x : Fin (4 * n)) :
    (r3Code D c isDp₂).edgePair.val (r3BdryTransport D c isDp₁ isDp₂ x) =
      r3BdryTransport D c isDp₁ isDp₂ ((r3Code D c isDp₁).edgePair.val x) := by
  cases isDp₁ <;> cases isDp₂
  · rfl
  · exact D.reidemeisterThree_edgePair_transport c x
  · have h := D.reidemeisterThree_edgePair_transport c ((D.reidemeisterThreePerm c).symm x)
    rw [Equiv.apply_symm_apply] at h
    simpa [r3BdryTransport, r3Code] using congrArg (D.reidemeisterThreePerm c).symm h.symm
  · rfl

/-! ### Unified loop-free circle bijection `tangleResolvedCircleEquiv` -/

/-- Half-edge map from `(isDp₁, sm₁)` to `(isDp₂, sm₂)`: fixes half-edges outside `c`, and maps
each local triangle slot `z` to external port `r3PortOf isDp₁ sm₁ z` of `isDp₂`. -/
def r3HalfMap (isDp₁ isDp₂ : Bool) (sm₁ : Sm3) (x : Fin (4 * n)) : Fin (4 * n) :=
  let pos := (crossingSlotEquiv n).symm (D.halfEdge.symm x)
  if hi : pos.1 ∈ Set.range c then
    let j := Classical.choose hi
    match r3PortOf isDp₁ sm₁ (j, pos.2) with
    | some p => r3ExtHalf D c isDp₂ p
    | none => x
  else
    x

theorem r3HalfMap_outside (isDp₁ isDp₂ : Bool) (sm₁ : Sm3) {i : Fin n} (hi : i ∉ Set.range c)
    (k : Fin 4) : r3HalfMap D c isDp₁ isDp₂ sm₁ (D.crossing i k) = D.crossing i k := by
  unfold r3HalfMap
  have hpos : (crossingSlotEquiv n).symm (D.halfEdge.symm (D.crossing i k)) = (i, k) := by
    simp [crossing_apply]
  simp only [hpos, hi, ↓reduceDIte]

theorem r3HalfMap_triangle (isDp₁ isDp₂ : Bool) (sm₁ : Sm3) (j : Fin 3) (k : Fin 4) :
    r3HalfMap D c isDp₁ isDp₂ sm₁ (D.crossing (c j) k) =
      match r3PortOf isDp₁ sm₁ (j, k) with
      | some p => r3ExtHalf D c isDp₂ p
      | none => D.crossing (c j) k := by
  unfold r3HalfMap
  have hpos : (crossingSlotEquiv n).symm (D.halfEdge.symm (D.crossing (c j) k)) = (c j, k) := by
    simp [crossing_apply]
  have hmem : c j ∈ Set.range c := ⟨j, rfl⟩
  simp only [hpos, hmem, ↓reduceDIte]
  have hj : Classical.choose hmem = j := c.injective (Classical.choose_spec hmem)
  rw [hj]
  rfl

theorem r3HalfMap_extHalf (isDp₁ isDp₂ : Bool) (sm₁ : Sm3) (p : Fin 6) :
    r3HalfMap D c isDp₁ isDp₂ sm₁ (r3ExtHalf D c isDp₁ p) =
      r3ExtHalf D c isDp₂ (min (r3PortMatch isDp₁ sm₁ p) p) := by
  rw [r3ExtHalf, r3HalfMap_triangle, Prod.mk.eta, r3PortOf_extSlot]

private theorem r3HalfMap_eqv_bdry (h : D.HasReidemeisterThreeTriangleArcs c) (isDp₁ isDp₂ : Bool)
    (s₁ s₂ : Fin n → Bool)
    (hm : ∀ p, r3PortMatch isDp₁ (r3LocalSm D c isDp₁ s₁) p =
      r3PortMatch isDp₂ (r3LocalSm D c isDp₂ s₂) p)
    (x : Fin (4 * n))
    (hx : ∀ z : Fin 3 × Fin 4, r3IntArc isDp₁ z ≠ none → x ≠ D.crossing (c z.1) z.2) :
    Relation.EqvGen ((r3Code D c isDp₂).CircleStep s₂)
      (r3HalfMap D c isDp₁ isDp₂ (r3LocalSm D c isDp₁ s₁) x)
      (r3BdryTransport D c isDp₁ isDp₂ x) := by
  obtain ⟨⟨i, k⟩, rfl⟩ : ∃ ik : Fin n × Fin 4, D.crossing ik.1 ik.2 = x :=
    ⟨(crossingSlotEquiv n).symm (D.halfEdge.symm x), by simp [crossing_apply]⟩
  by_cases hi : i ∈ Set.range c
  · obtain ⟨j, rfl⟩ := hi
    have hnone : r3IntArc isDp₁ (j, k) = none := by
      by_contra hne; exact hx (j, k) hne rfl
    have hsome : (r3ExtIdx isDp₁ (j, k)).isSome := by
      have h1 := r3ExtIdx_none_iff_intArc_isSome isDp₁ (j, k)
      cases hidx : r3ExtIdx isDp₁ (j, k) <;> simp_all
    obtain ⟨p, hp⟩ := Option.isSome_iff_exists.mp hsome
    have hjk : (j, k) = r3ExtSlot isDp₁ p := (r3ExtIdx_eq_some_iff isDp₁ (j, k) p).mp hp
    have hxext : D.crossing (c j) k = r3ExtHalf D c isDp₁ p := by simp [r3ExtHalf, ← hjk]
    rw [hxext, r3HalfMap_extHalf, r3BdryTransport_extHalf]
    rcases min_choice (r3PortMatch isDp₁ (r3LocalSm D c isDp₁ s₁) p) p with hmin | hmin
    · rw [hmin, hm p]
      exact Relation.EqvGen.symm _ _ (eqvGen_circleStep_portMatch D c h isDp₂ s₂ p)
    · rw [hmin]; exact Relation.EqvGen.refl _
  · rw [r3HalfMap_outside D c isDp₁ isDp₂ _ hi, r3BdryTransport_outside D c isDp₁ isDp₂ hi]
    exact Relation.EqvGen.refl _

theorem r3HalfMap_respects_circleStep (h : D.HasReidemeisterThreeTriangleArcs c)
    (isDp₁ isDp₂ : Bool) (s₁ s₂ : Fin n → Bool)
    (hout : ∀ i, i ∉ Set.range c → s₁ i = s₂ i)
    (hlf₁ : r3LoopFree isDp₁ (r3LocalSm D c isDp₁ s₁) = true)
    (hm : ∀ p, r3PortMatch isDp₁ (r3LocalSm D c isDp₁ s₁) p =
      r3PortMatch isDp₂ (r3LocalSm D c isDp₂ s₂) p)
    {x y : Fin (4 * n)} (hstep : (r3Code D c isDp₁).CircleStep s₁ x y) :
    Relation.EqvGen ((r3Code D c isDp₂).CircleStep s₂)
      (r3HalfMap D c isDp₁ isDp₂ (r3LocalSm D c isDp₁ s₁) x)
      (r3HalfMap D c isDp₁ isDp₂ (r3LocalSm D c isDp₁ s₁) y) := by
  obtain ⟨⟨i, k⟩, rfl⟩ : ∃ ik : Fin n × Fin 4, D.crossing ik.1 ik.2 = x :=
    ⟨(crossingSlotEquiv n).symm (D.halfEdge.symm x), by simp [crossing_apply]⟩
  rcases hstep with hedge | hturn
  · subst hedge
    by_cases hi : i ∈ Set.range c
    · obtain ⟨j, rfl⟩ := hi
      cases harc : r3IntArc isDp₁ (j, k) with
      | some w =>
        have hw := r3Code_edgePair_intArc D c h isDp₁ harc
        rw [hw, r3HalfMap_triangle, r3HalfMap_triangle, Prod.mk.eta]
        have hport := r3PortOf_intArc isDp₁ (r3LocalSm D c isDp₁ s₁) (j, k) w harc
        obtain ⟨p, hp⟩ := Option.isSome_iff_exists.mp
          (r3PortOf_eq_some_of_loopFree isDp₁ _ hlf₁ (j, k))
        have hpw : r3PortOf isDp₁ (r3LocalSm D c isDp₁ s₁) w = some p := hport.trans hp
        rw [hp, hpw]
        exact Relation.EqvGen.refl _
      | none =>
        have hx : ∀ z : Fin 3 × Fin 4, r3IntArc isDp₁ z ≠ none →
            D.crossing (c j) k ≠ D.crossing (c z.1) z.2 := by
          intro z hz heq
          rw [crossing_apply, crossing_apply] at heq
          have heq' := (crossingSlotEquiv n).injective (D.halfEdge.injective heq)
          have hjkz : (j, k) = z := Prod.ext (c.injective (Prod.mk.inj heq').1) (Prod.mk.inj heq').2
          rw [← hjkz, harc] at hz; exact hz rfl
        have hy := edgePair_ext_or_outside D c h isDp₁ (D.crossing (c j) k) hx
        have h1 := r3HalfMap_eqv_bdry D c h isDp₁ isDp₂ s₁ s₂ hm (D.crossing (c j) k) hx
        have h2 := r3HalfMap_eqv_bdry D c h isDp₁ isDp₂ s₁ s₂ hm
          ((r3Code D c isDp₁).edgePair.val (D.crossing (c j) k)) hy
        have h3 : (r3Code D c isDp₂).CircleStep s₂
            (r3BdryTransport D c isDp₁ isDp₂ (D.crossing (c j) k))
            (r3BdryTransport D c isDp₁ isDp₂
              ((r3Code D c isDp₁).edgePair.val (D.crossing (c j) k))) :=
          Or.inl (r3BdryTransport_edgePair D c isDp₁ isDp₂ (D.crossing (c j) k)).symm
        exact Relation.EqvGen.trans _ _ _ h1
          (Relation.EqvGen.trans _ _ _ (Relation.EqvGen.rel _ _ h3)
            (Relation.EqvGen.symm _ _ h2))
    · have hx : ∀ z : Fin 3 × Fin 4, r3IntArc isDp₁ z ≠ none →
          D.crossing i k ≠ D.crossing (c z.1) z.2 := by
        intro z _ heq
        rw [crossing_apply, crossing_apply] at heq
        have heq' := (crossingSlotEquiv n).injective (D.halfEdge.injective heq)
        exact hi ⟨z.1, (Prod.mk.inj heq').1.symm⟩
      have hy := edgePair_ext_or_outside D c h isDp₁ (D.crossing i k) hx
      have h1 := r3HalfMap_eqv_bdry D c h isDp₁ isDp₂ s₁ s₂ hm (D.crossing i k) hx
      have h2 := r3HalfMap_eqv_bdry D c h isDp₁ isDp₂ s₁ s₂ hm
        ((r3Code D c isDp₁).edgePair.val (D.crossing i k)) hy
      have h3 : (r3Code D c isDp₂).CircleStep s₂
          (r3BdryTransport D c isDp₁ isDp₂ (D.crossing i k))
          (r3BdryTransport D c isDp₁ isDp₂
            ((r3Code D c isDp₁).edgePair.val (D.crossing i k))) :=
        Or.inl (r3BdryTransport_edgePair D c isDp₁ isDp₂ (D.crossing i k)).symm
      exact Relation.EqvGen.trans _ _ _ h1
        (Relation.EqvGen.trans _ _ _ (Relation.EqvGen.rel _ _ h3)
          (Relation.EqvGen.symm _ _ h2))
  · subst hturn
    have hturn_eq : (r3Code D c isDp₁).smoothingTurn ((r3Code D c isDp₁).smoothingChoice s₁)
        (D.crossing i k) =
        D.crossing i (slotSmoothing ((r3Code D c isDp₁).smoothingChoice s₁ i) k) := by
      rw [← r3Code_crossing D c isDp₁, ← r3Code_crossing D c isDp₁]
      simp only [crossing_apply, smoothingTurn_crossing]
    rw [hturn_eq]
    by_cases hi : i ∈ Set.range c
    · obtain ⟨j, rfl⟩ := hi
      rw [r3HalfMap_triangle, r3HalfMap_triangle, ← r3LocalSm_apply D c isDp₁ s₁ j,
        ← r3SlotSm_eq_slotSmoothing]
      have hport := r3PortOf_r3SlotSm isDp₁ (r3LocalSm D c isDp₁ s₁) (j, k)
      obtain ⟨p, hp⟩ := Option.isSome_iff_exists.mp
        (r3PortOf_eq_some_of_loopFree isDp₁ _ hlf₁ (j, k))
      have hps : r3PortOf isDp₁ (r3LocalSm D c isDp₁ s₁)
          (j, r3SlotSm ((r3LocalSm D c isDp₁ s₁).apply j) k) = some p := hport.trans hp
      rw [hp, hps]
      exact Relation.EqvGen.refl _
    · rw [r3HalfMap_outside D c isDp₁ isDp₂ _ hi, r3HalfMap_outside D c isDp₁ isDp₂ _ hi]
      have hsm : (r3Code D c isDp₁).smoothingChoice s₁ i =
          (r3Code D c isDp₂).smoothingChoice s₂ i := by
        cases hs₁ : s₁ i
        · have hs₂ : s₂ i = false := (hout i hi).symm.trans hs₁
          simp [hs₁, hs₂, r3Code_overPair_of_notMem D c isDp₁ hi,
            r3Code_overPair_of_notMem D c isDp₂ hi]
        · have hs₂ : s₂ i = true := (hout i hi).symm.trans hs₁
          simp [hs₁, hs₂, r3Code_overPair_of_notMem D c isDp₁ hi,
            r3Code_overPair_of_notMem D c isDp₂ hi]
      rw [hsm]
      refine Relation.EqvGen.rel _ _ (Or.inr ?_)
      rw [← r3Code_crossing D c isDp₂, ← r3Code_crossing D c isDp₂]
      simp only [crossing_apply, smoothingTurn_crossing]

private theorem r3HalfMap_respects_eqvGen (h : D.HasReidemeisterThreeTriangleArcs c)
    (isDp₁ isDp₂ : Bool) (s₁ s₂ : Fin n → Bool)
    (hout : ∀ i, i ∉ Set.range c → s₁ i = s₂ i)
    (hlf₁ : r3LoopFree isDp₁ (r3LocalSm D c isDp₁ s₁) = true)
    (hm : ∀ p, r3PortMatch isDp₁ (r3LocalSm D c isDp₁ s₁) p =
      r3PortMatch isDp₂ (r3LocalSm D c isDp₂ s₂) p)
    {x y : Fin (4 * n)} (heqv : Relation.EqvGen ((r3Code D c isDp₁).CircleStep s₁) x y) :
    Relation.EqvGen ((r3Code D c isDp₂).CircleStep s₂)
      (r3HalfMap D c isDp₁ isDp₂ (r3LocalSm D c isDp₁ s₁) x)
      (r3HalfMap D c isDp₁ isDp₂ (r3LocalSm D c isDp₁ s₁) y) := by
  induction heqv with
  | rel _ _ hstep => exact r3HalfMap_respects_circleStep D c h isDp₁ isDp₂ s₁ s₂ hout hlf₁ hm hstep
  | refl _ => exact Relation.EqvGen.refl _
  | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
  | trans _ _ _ _ _ ih1 ih2 => exact Relation.EqvGen.trans _ _ _ ih1 ih2

private def tangleCrossingCircleFun (h : D.HasReidemeisterThreeTriangleArcs c)
    (isDp₁ isDp₂ : Bool) (s₁ s₂ : Fin n → Bool)
    (hout : ∀ i, i ∉ Set.range c → s₁ i = s₂ i)
    (hlf₁ : r3LoopFree isDp₁ (r3LocalSm D c isDp₁ s₁) = true)
    (hm : ∀ p, r3PortMatch isDp₁ (r3LocalSm D c isDp₁ s₁) p =
      r3PortMatch isDp₂ (r3LocalSm D c isDp₂ s₂) p) :
    (r3Code D c isDp₁).CrossingCircle s₁ → (r3Code D c isDp₂).CrossingCircle s₂ :=
  Quotient.lift
    (fun x ↦ (Quotient.mk (Relation.EqvGen.setoid ((r3Code D c isDp₂).CircleStep s₂))
      (r3HalfMap D c isDp₁ isDp₂ (r3LocalSm D c isDp₁ s₁) x) :
        (r3Code D c isDp₂).CrossingCircle s₂))
    fun _ _ heqv ↦ Quotient.sound
      (r3HalfMap_respects_eqvGen D c h isDp₁ isDp₂ s₁ s₂ hout hlf₁ hm heqv)

private theorem tangleCrossingCircleFun_comp (h : D.HasReidemeisterThreeTriangleArcs c)
    (isDp₁ isDp₂ : Bool) (s₁ s₂ : Fin n → Bool)
    (hout : ∀ i, i ∉ Set.range c → s₁ i = s₂ i)
    (hlf₁ : r3LoopFree isDp₁ (r3LocalSm D c isDp₁ s₁) = true)
    (hlf₂ : r3LoopFree isDp₂ (r3LocalSm D c isDp₂ s₂) = true)
    (hm : ∀ p, r3PortMatch isDp₁ (r3LocalSm D c isDp₁ s₁) p =
      r3PortMatch isDp₂ (r3LocalSm D c isDp₂ s₂) p)
    (C : (r3Code D c isDp₁).CrossingCircle s₁) :
    tangleCrossingCircleFun D c h isDp₂ isDp₁ s₂ s₁ (fun i hi ↦ (hout i hi).symm) hlf₂
      (fun p ↦ (hm p).symm)
      (tangleCrossingCircleFun D c h isDp₁ isDp₂ s₁ s₂ hout hlf₁ hm C) = C := by
  refine Quotient.inductionOn C fun x ↦ ?_
  obtain ⟨⟨i, k⟩, rfl⟩ : ∃ ik : Fin n × Fin 4, D.crossing ik.1 ik.2 = x :=
    ⟨(crossingSlotEquiv n).symm (D.halfEdge.symm x), by simp [crossing_apply]⟩
  simp only [tangleCrossingCircleFun, Quotient.lift_mk]
  by_cases hi : i ∈ Set.range c
  · obtain ⟨j, rfl⟩ := hi
    rw [r3HalfMap_triangle]
    obtain ⟨p, hp⟩ := Option.isSome_iff_exists.mp
      (r3PortOf_eq_some_of_loopFree isDp₁ _ hlf₁ (j, k))
    rw [hp, r3HalfMap_extHalf]
    apply Quotient.sound
    have h1 := eqvGen_circleStep_of_r3PortOf D c h isDp₁ s₁ (j, k) p hp
    rcases min_choice (r3PortMatch isDp₂ (r3LocalSm D c isDp₂ s₂) p) p with hmin | hmin
    · rw [hmin, ← hm p]
      exact Relation.EqvGen.symm _ _
        (Relation.EqvGen.trans _ _ _ h1 (eqvGen_circleStep_portMatch D c h isDp₁ s₁ p))
    · rw [hmin]
      exact Relation.EqvGen.symm _ _ h1
  · rw [r3HalfMap_outside D c isDp₁ isDp₂ _ hi, r3HalfMap_outside D c isDp₂ isDp₁ _ hi]

/-- Unified bijection of crossing circles between ANY two loop-free smoothings of `D` or
`D.reidemeisterThree c` sharing the same exterior state and boundary-port matching. -/
def tangleCrossingCircleEquiv (h : D.HasReidemeisterThreeTriangleArcs c) (isDp₁ isDp₂ : Bool)
    (s₁ s₂ : Fin n → Bool)
    (hout : ∀ i, i ∉ Set.range c → s₁ i = s₂ i)
    (hlf₁ : r3LoopFree isDp₁ (r3LocalSm D c isDp₁ s₁) = true)
    (hlf₂ : r3LoopFree isDp₂ (r3LocalSm D c isDp₂ s₂) = true)
    (hm : ∀ p, r3PortMatch isDp₁ (r3LocalSm D c isDp₁ s₁) p =
      r3PortMatch isDp₂ (r3LocalSm D c isDp₂ s₂) p) :
    (r3Code D c isDp₁).CrossingCircle s₁ ≃ (r3Code D c isDp₂).CrossingCircle s₂ where
  toFun := tangleCrossingCircleFun D c h isDp₁ isDp₂ s₁ s₂ hout hlf₁ hm
  invFun := tangleCrossingCircleFun D c h isDp₂ isDp₁ s₂ s₁ (fun i hi ↦ (hout i hi).symm) hlf₂
    (fun p ↦ (hm p).symm)
  left_inv := tangleCrossingCircleFun_comp D c h isDp₁ isDp₂ s₁ s₂ hout hlf₁ hlf₂ hm
  right_inv := tangleCrossingCircleFun_comp D c h isDp₂ isDp₁ s₂ s₁ (fun i hi ↦ (hout i hi).symm)
    hlf₂ hlf₁ (fun p ↦ (hm p).symm)

/-- Unified bijection of resolved circles (including crossing-free components) between ANY two
loop-free smoothings of `D` or `D.reidemeisterThree c` with matching exterior state and ports. -/
def tangleResolvedCircleEquiv (h : D.HasReidemeisterThreeTriangleArcs c) (isDp₁ isDp₂ : Bool)
    (s₁ s₂ : Fin n → Bool)
    (hout : ∀ i, i ∉ Set.range c → s₁ i = s₂ i)
    (hlf₁ : r3LoopFree isDp₁ (r3LocalSm D c isDp₁ s₁) = true)
    (hlf₂ : r3LoopFree isDp₂ (r3LocalSm D c isDp₂ s₂) = true)
    (hm : ∀ p, r3PortMatch isDp₁ (r3LocalSm D c isDp₁ s₁) p =
      r3PortMatch isDp₂ (r3LocalSm D c isDp₂ s₂) p) :
    (r3Code D c isDp₁).ResolvedCircle s₁ ≃ (r3Code D c isDp₂).ResolvedCircle s₂ :=
  Equiv.sumCongr
    (tangleCrossingCircleEquiv D c h isDp₁ isDp₂ s₁ s₂ hout hlf₁ hlf₂ hm)
    (Equiv.cast (by simp [r3Code_crossinglessComponentCount]))

theorem tangleResolvedCircleEquiv_inl_outside (h : D.HasReidemeisterThreeTriangleArcs c)
    (isDp₁ isDp₂ : Bool) (s₁ s₂ : Fin n → Bool)
    (hout : ∀ i, i ∉ Set.range c → s₁ i = s₂ i)
    (hlf₁ : r3LoopFree isDp₁ (r3LocalSm D c isDp₁ s₁) = true)
    (hlf₂ : r3LoopFree isDp₂ (r3LocalSm D c isDp₂ s₂) = true)
    (hm : ∀ p, r3PortMatch isDp₁ (r3LocalSm D c isDp₁ s₁) p =
      r3PortMatch isDp₂ (r3LocalSm D c isDp₂ s₂) p)
    {i : Fin n} (hi : i ∉ Set.range c) (k : Fin 4) :
    tangleResolvedCircleEquiv D c h isDp₁ isDp₂ s₁ s₂ hout hlf₁ hlf₂ hm
      (.inl ⟦D.crossing i k⟧) = .inl ⟦D.crossing i k⟧ := by
  change Sum.inl (tangleCrossingCircleFun D c h isDp₁ isDp₂ s₁ s₂ hout hlf₁ hm
    ⟦D.crossing i k⟧) = _
  simp only [tangleCrossingCircleFun, Quotient.lift_mk, r3HalfMap_outside D c isDp₁ isDp₂ _ hi]

theorem tangleResolvedCircleEquiv_inl_extHalf (h : D.HasReidemeisterThreeTriangleArcs c)
    (isDp₁ isDp₂ : Bool) (s₁ s₂ : Fin n → Bool)
    (hout : ∀ i, i ∉ Set.range c → s₁ i = s₂ i)
    (hlf₁ : r3LoopFree isDp₁ (r3LocalSm D c isDp₁ s₁) = true)
    (hlf₂ : r3LoopFree isDp₂ (r3LocalSm D c isDp₂ s₂) = true)
    (hm : ∀ p, r3PortMatch isDp₁ (r3LocalSm D c isDp₁ s₁) p =
      r3PortMatch isDp₂ (r3LocalSm D c isDp₂ s₂) p)
    (p : Fin 6) :
    tangleResolvedCircleEquiv D c h isDp₁ isDp₂ s₁ s₂ hout hlf₁ hlf₂ hm
      (.inl ⟦r3ExtHalf D c isDp₁ p⟧) = .inl ⟦r3ExtHalf D c isDp₂ p⟧ := by
  change Sum.inl (tangleCrossingCircleFun D c h isDp₁ isDp₂ s₁ s₂ hout hlf₁ hm
    ⟦r3ExtHalf D c isDp₁ p⟧) = _
  simp only [tangleCrossingCircleFun, Quotient.lift_mk, r3HalfMap_extHalf]
  congr 1
  apply Quotient.sound
  rcases min_choice (r3PortMatch isDp₁ (r3LocalSm D c isDp₁ s₁) p) p with hmin | hmin
  · rw [hmin, hm p]
    exact Relation.EqvGen.symm _ _ (eqvGen_circleStep_portMatch D c h isDp₂ s₂ p)
  · rw [hmin]

theorem tangleResolvedCircleEquiv_inr (h : D.HasReidemeisterThreeTriangleArcs c)
    (isDp₁ isDp₂ : Bool) (s₁ s₂ : Fin n → Bool)
    (hout : ∀ i, i ∉ Set.range c → s₁ i = s₂ i)
    (hlf₁ : r3LoopFree isDp₁ (r3LocalSm D c isDp₁ s₁) = true)
    (hlf₂ : r3LoopFree isDp₂ (r3LocalSm D c isDp₂ s₂) = true)
    (hm : ∀ p, r3PortMatch isDp₁ (r3LocalSm D c isDp₁ s₁) p =
      r3PortMatch isDp₂ (r3LocalSm D c isDp₂ s₂) p)
    (u : Fin (r3Code D c isDp₁).crossinglessComponentCount) :
    tangleResolvedCircleEquiv D c h isDp₁ isDp₂ s₁ s₂ hout hlf₁ hlf₂ hm (.inr u) =
      .inr (Equiv.cast (by simp [r3Code_crossinglessComponentCount]) u) := by
  simp [tangleResolvedCircleEquiv]

/-- Every circle in a loop-free smoothing is represented either by a crossing-free component, an
outside half-edge, or an external boundary port. -/
theorem loopFree_resolvedCircle_cases (h : D.HasReidemeisterThreeTriangleArcs c) (isDp : Bool)
    (s : Fin n → Bool) (hlf : r3LoopFree isDp (r3LocalSm D c isDp s) = true)
    (C : (r3Code D c isDp).ResolvedCircle s) :
    (∃ u, C = .inr u) ∨
    (∃ (i : Fin n) (_ : i ∉ Set.range c) (k : Fin 4), C = .inl ⟦D.crossing i k⟧) ∨
    (∃ p : Fin 6, C = .inl ⟦r3ExtHalf D c isDp p⟧) := by
  rcases C with C | u
  · refine Quotient.inductionOn C fun x ↦ ?_
    obtain ⟨⟨i, k⟩, rfl⟩ : ∃ ik : Fin n × Fin 4, D.crossing ik.1 ik.2 = x :=
      ⟨(crossingSlotEquiv n).symm (D.halfEdge.symm x), by simp [crossing_apply]⟩
    by_cases hi : i ∈ Set.range c
    · obtain ⟨j, rfl⟩ := hi
      obtain ⟨p, hp⟩ := Option.isSome_iff_exists.mp
        (r3PortOf_eq_some_of_loopFree isDp _ hlf (j, k))
      right; right
      refine ⟨p, ?_⟩
      congr 1
      exact Quotient.sound (eqvGen_circleStep_of_r3PortOf D c h isDp s (j, k) p hp)
    · right; left; exact ⟨i, hi, k, rfl⟩
  · left; exact ⟨u, rfl⟩

/-- Transitivity of `tangleResolvedCircleEquiv`. -/
theorem tangleResolvedCircleEquiv_trans (h : D.HasReidemeisterThreeTriangleArcs c)
    (isDp₁ isDp₂ isDp₃ : Bool) (s₁ s₂ s₃ : Fin n → Bool)
    (hout₁₂ : ∀ i, i ∉ Set.range c → s₁ i = s₂ i)
    (hout₂₃ : ∀ i, i ∉ Set.range c → s₂ i = s₃ i)
    (hlf₁ : r3LoopFree isDp₁ (r3LocalSm D c isDp₁ s₁) = true)
    (hlf₂ : r3LoopFree isDp₂ (r3LocalSm D c isDp₂ s₂) = true)
    (hlf₃ : r3LoopFree isDp₃ (r3LocalSm D c isDp₃ s₃) = true)
    (hm₁₂ : ∀ p, r3PortMatch isDp₁ (r3LocalSm D c isDp₁ s₁) p =
      r3PortMatch isDp₂ (r3LocalSm D c isDp₂ s₂) p)
    (hm₂₃ : ∀ p, r3PortMatch isDp₂ (r3LocalSm D c isDp₂ s₂) p =
      r3PortMatch isDp₃ (r3LocalSm D c isDp₃ s₃) p) :
    (tangleResolvedCircleEquiv D c h isDp₁ isDp₂ s₁ s₂ hout₁₂ hlf₁ hlf₂ hm₁₂).trans
      (tangleResolvedCircleEquiv D c h isDp₂ isDp₃ s₂ s₃ hout₂₃ hlf₂ hlf₃ hm₂₃) =
    tangleResolvedCircleEquiv D c h isDp₁ isDp₃ s₁ s₃
      (fun i hi ↦ (hout₁₂ i hi).trans (hout₂₃ i hi)) hlf₁ hlf₃
      (fun p ↦ (hm₁₂ p).trans (hm₂₃ p)) := by
  ext C
  rcases loopFree_resolvedCircle_cases D c h isDp₁ s₁ hlf₁ C with
    ⟨u, rfl⟩ | ⟨i, hi, k, rfl⟩ | ⟨p, rfl⟩
  · simp [tangleResolvedCircleEquiv_inr]
  · simp only [Equiv.trans_apply]
    rw [tangleResolvedCircleEquiv_inl_outside D c h _ _ _ _ _ _ _ _ hi,
      tangleResolvedCircleEquiv_inl_outside D c h _ _ _ _ _ _ _ _ hi,
      tangleResolvedCircleEquiv_inl_outside D c h _ _ _ _ _ _ _ _ hi]
  · simp [tangleResolvedCircleEquiv_inl_extHalf]

/-- Reflexivity of `tangleResolvedCircleEquiv`. -/
theorem tangleResolvedCircleEquiv_refl (h : D.HasReidemeisterThreeTriangleArcs c) (isDp : Bool)
    (s : Fin n → Bool) (hlf : r3LoopFree isDp (r3LocalSm D c isDp s) = true) :
    tangleResolvedCircleEquiv D c h isDp isDp s s (fun _ _ ↦ rfl) hlf hlf (fun _ ↦ rfl) =
      Equiv.refl _ := by
  ext C
  rcases loopFree_resolvedCircle_cases D c h isDp s hlf C with
    ⟨u, rfl⟩ | ⟨i, hi, k, rfl⟩ | ⟨p, rfl⟩
  · simp [tangleResolvedCircleEquiv_inr]
  · simp only [Equiv.refl_apply]
    exact tangleResolvedCircleEquiv_inl_outside D c h _ _ _ _ _ _ _ _ hi k
  · simp [tangleResolvedCircleEquiv_inl_extHalf]

/-! ### Generic saddle-commutation theorem for loop-free edges -/

theorem tangleResolvedCircleEquiv_saddleResolvedCircleMap
    (h : D.HasReidemeisterThreeTriangleArcs c) (isDp₁ isDp₂ : Bool)
    {s₁ t₁ s₂ t₂ : Fin n → Bool} {c₁ c₂ : Fin n}
    (hst₁ : ∀ j, j ≠ c₁ → s₁ j = t₁ j) (ht₁ : #((r3Code D c isDp₁).circlesAt t₁ c₁) = 1)
    (hst₂ : ∀ j, j ≠ c₂ → s₂ j = t₂ j) (ht₂ : #((r3Code D c isDp₂).circlesAt t₂ c₂) = 1)
    (houts : ∀ i, i ∉ Set.range c → s₁ i = s₂ i)
    (houtt : ∀ i, i ∉ Set.range c → t₁ i = t₂ i)
    (hlfs₁ : r3LoopFree isDp₁ (r3LocalSm D c isDp₁ s₁) = true)
    (hlfs₂ : r3LoopFree isDp₂ (r3LocalSm D c isDp₂ s₂) = true)
    (hlft₁ : r3LoopFree isDp₁ (r3LocalSm D c isDp₁ t₁) = true)
    (hlft₂ : r3LoopFree isDp₂ (r3LocalSm D c isDp₂ t₂) = true)
    (hms : ∀ p, r3PortMatch isDp₁ (r3LocalSm D c isDp₁ s₁) p =
      r3PortMatch isDp₂ (r3LocalSm D c isDp₂ s₂) p)
    (hmt : ∀ p, r3PortMatch isDp₁ (r3LocalSm D c isDp₁ t₁) p =
      r3PortMatch isDp₂ (r3LocalSm D c isDp₂ t₂) p)
    (C : (r3Code D c isDp₁).ResolvedCircle s₁) :
    tangleResolvedCircleEquiv D c h isDp₁ isDp₂ t₁ t₂ houtt hlft₁ hlft₂ hmt
      ((r3Code D c isDp₁).saddleResolvedCircleMap hst₁ ht₁ C) =
    (r3Code D c isDp₂).saddleResolvedCircleMap hst₂ ht₂
      (tangleResolvedCircleEquiv D c h isDp₁ isDp₂ s₁ s₂ houts hlfs₁ hlfs₂ hms C) := by
  rcases loopFree_resolvedCircle_cases D c h isDp₁ s₁ hlfs₁ C with
    ⟨u, rfl⟩ | ⟨i, hi, k, rfl⟩ | ⟨p, rfl⟩
  · simp [saddleResolvedCircleMap_inr, tangleResolvedCircleEquiv_inr]
  · simp only [saddleResolvedCircleMap_inl, saddleCircleMap_mk]
    rw [tangleResolvedCircleEquiv_inl_outside D c h _ _ _ _ _ _ _ _ hi,
      tangleResolvedCircleEquiv_inl_outside D c h _ _ _ _ _ _ _ _ hi]
    simp only [saddleResolvedCircleMap_inl, saddleCircleMap_mk]
  · simp [saddleResolvedCircleMap_inl, saddleCircleMap_mk,
      tangleResolvedCircleEquiv_inl_extHalf]

/-- **Generic loop-free saddle commutation**: ANY two loop-free single-crossing edges
`s₁ → t₁` (in `r3Code D c isDp₁`) and `s₂ → t₂` (in `r3Code D c isDp₂`) whose endpoints match via
`tangleResolvedCircleEquiv` intertwine `resolutionEdgeMap`. -/
theorem tangleResolvedCircleEquiv_resolutionEdgeMap
    (h : D.HasReidemeisterThreeTriangleArcs c) (isDp₁ isDp₂ : Bool)
    {s₁ t₁ s₂ t₂ : Fin n → Bool} {c₁ c₂ : Fin n}
    (hst₁ : ∀ j, j ≠ c₁ → s₁ j = t₁ j) (hc₁ : s₁ c₁ ≠ t₁ c₁)
    (h₁ : #((r3Code D c isDp₁).circlesAt s₁ c₁) = 2 ∨
      #((r3Code D c isDp₁).circlesAt t₁ c₁) = 2)
    (hst₂ : ∀ j, j ≠ c₂ → s₂ j = t₂ j) (hc₂ : s₂ c₂ ≠ t₂ c₂)
    (h₂ : #((r3Code D c isDp₂).circlesAt s₂ c₂) = 2 ∨
      #((r3Code D c isDp₂).circlesAt t₂ c₂) = 2)
    (houts : ∀ i, i ∉ Set.range c → s₁ i = s₂ i)
    (houtt : ∀ i, i ∉ Set.range c → t₁ i = t₂ i)
    (hlfs₁ : r3LoopFree isDp₁ (r3LocalSm D c isDp₁ s₁) = true)
    (hlfs₂ : r3LoopFree isDp₂ (r3LocalSm D c isDp₂ s₂) = true)
    (hlft₁ : r3LoopFree isDp₁ (r3LocalSm D c isDp₁ t₁) = true)
    (hlft₂ : r3LoopFree isDp₂ (r3LocalSm D c isDp₂ t₂) = true)
    (hms : ∀ p, r3PortMatch isDp₁ (r3LocalSm D c isDp₁ s₁) p =
      r3PortMatch isDp₂ (r3LocalSm D c isDp₂ s₂) p)
    (hmt : ∀ p, r3PortMatch isDp₁ (r3LocalSm D c isDp₁ t₁) p =
      r3PortMatch isDp₂ (r3LocalSm D c isDp₂ t₂) p)
    (R : Type*) [CommRing R] :
    (reindex R (fun _ ↦ R[ε])
        (tangleResolvedCircleEquiv D c h isDp₁ isDp₂ t₁ t₂ houtt hlft₁ hlft₂ hmt)).toLinearMap.comp
      ((r3Code D c isDp₁).resolutionEdgeMap hst₁ hc₁ h₁ R) =
    ((r3Code D c isDp₂).resolutionEdgeMap hst₂ hc₂ h₂ R).comp
      (reindex R (fun _ ↦ R[ε])
        (tangleResolvedCircleEquiv D c h isDp₁ isDp₂ s₁ s₂ houts hlfs₁ hlfs₂ hms)).toLinearMap := by
  let es := tangleResolvedCircleEquiv D c h isDp₁ isDp₂ s₁ s₂ houts hlfs₁ hlfs₂ hms
  let et := tangleResolvedCircleEquiv D c h isDp₁ isDp₂ t₁ t₂ houtt hlft₁ hlft₂ hmt
  have hcards : Fintype.card ((r3Code D c isDp₁).ResolvedCircle s₁) =
      Fintype.card ((r3Code D c isDp₂).ResolvedCircle s₂) := Fintype.card_congr es
  have hcardt : Fintype.card ((r3Code D c isDp₁).ResolvedCircle t₁) =
      Fintype.card ((r3Code D c isDp₂).ResolvedCircle t₂) := Fintype.card_congr et
  have hcase₁ := (r3Code D c isDp₁).card_resolvedCircle_of_saddle hst₁ hc₁ h₁
  have hcase₂ := (r3Code D c isDp₂).card_resolvedCircle_of_saddle hst₂ hc₂ h₂
  rcases hcase₁ with ⟨hs₁, hcs₁⟩ | ⟨ht₁, hct₁⟩ <;>
  rcases hcase₂ with ⟨hs₂, hcs₂⟩ | ⟨ht₂, hct₂⟩
  · rw [(r3Code D c isDp₁).resolutionEdgeMap_eq_resolutionMergeMap hst₁ hc₁ h₁ R hs₁,
      (r3Code D c isDp₂).resolutionEdgeMap_eq_resolutionMergeMap hst₂ hc₂ h₂ R hs₂,
      resolutionMergeMap_def, resolutionMergeMap_def]
    refine LinearMap.ext fun x ↦ ?_
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, AlgHom.toLinearMap_apply]
    have hcomm : et ∘ (r3Code D c isDp₁).saddleResolvedCircleMap hst₁
        ((r3Code D c isDp₁).card_circlesAt_eq_one_of_card_circlesAt_eq_two hst₁ hc₁ hs₁) =
      (r3Code D c isDp₂).saddleResolvedCircleMap hst₂
        ((r3Code D c isDp₂).card_circlesAt_eq_one_of_card_circlesAt_eq_two hst₂ hc₂ hs₂) ∘ es := by
      funext C
      exact tangleResolvedCircleEquiv_saddleResolvedCircleMap D c h isDp₁ isDp₂
        hst₁ _ hst₂ _ houts houtt hlfs₁ hlfs₂ hlft₁ hlft₂ hms hmt C
    exact reindex_fiberwiseMul es et hcomm x
  · omega
  · omega
  · rw [(r3Code D c isDp₁).resolutionEdgeMap_eq_resolutionSplitMap hst₁ hc₁ h₁ R ht₁,
      (r3Code D c isDp₂).resolutionEdgeMap_eq_resolutionSplitMap hst₂ hc₂ h₂ R ht₂,
      resolutionSplitMap_def, resolutionSplitMap_def]
    refine LinearMap.ext fun x ↦ ?_
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe]
    have hcomm : es ∘ (r3Code D c isDp₁).saddleResolvedCircleMap (fun j hj ↦ (hst₁ j hj).symm)
        ((r3Code D c isDp₁).card_circlesAt_eq_one_of_card_circlesAt_eq_two
          (fun j hj ↦ (hst₁ j hj).symm) hc₁.symm ht₁) =
      (r3Code D c isDp₂).saddleResolvedCircleMap (fun j hj ↦ (hst₂ j hj).symm)
        ((r3Code D c isDp₂).card_circlesAt_eq_one_of_card_circlesAt_eq_two
          (fun j hj ↦ (hst₂ j hj).symm) hc₂.symm ht₂) ∘ et := by
      funext C
      exact tangleResolvedCircleEquiv_saddleResolvedCircleMap D c h isDp₁ isDp₂
        (fun j hj ↦ (hst₁ j hj).symm) _ (fun j hj ↦ (hst₂ j hj).symm) _
        houtt houts hlft₁ hlft₂ hlfs₁ hlfs₂ hmt hms C
    exact reindex_fiberwiseSplit (R := R) et es hcomm x

/-- The canonical half-edge `(0, 2)` lying on the unique closed internal loop of `r3LoopSm`. -/
def r3LoopRep : Fin (4 * n) := D.crossing (c 0) 2

theorem r3LoopRep_def : r3LoopRep D c = D.crossing (c 0) 2 := by
  simp [r3LoopRep]

/-- All 6 slots of the closed internal loop of `r3LoopSm` are `CircleStep`-equivalent to
`r3LoopRep D c`. -/
theorem eqvGen_circleStep_loopRep (h : D.HasReidemeisterThreeTriangleArcs c) (isDp : Bool)
    (s : Fin n → Bool) (hsm : r3LocalSm D c isDp s = r3LoopSm)
    (z : Fin 3 × Fin 4) (hz : r3PortOf isDp r3LoopSm z = none) :
    Relation.EqvGen ((r3Code D c isDp).CircleStep s)
      (D.crossing (c z.1) z.2) (r3LoopRep D c) := by
  have hturn : ∀ i : Fin 3, ∀ k : Fin 4,
      Relation.EqvGen ((r3Code D c isDp).CircleStep s)
        (D.crossing (c i) k) (D.crossing (c i) (r3SlotSm (r3LoopSm.apply i) k)) := by
    intro i k
    have hsi : (r3LocalSm D c isDp s).apply i = r3LoopSm.apply i := by rw [hsm]
    rw [← hsi]
    exact Relation.EqvGen.rel _ _ (circleStep_r3SlotSm D c isDp s i k)
  have harc : ∀ u v : Fin 3 × Fin 4, r3IntArc isDp u = some v →
      Relation.EqvGen ((r3Code D c isDp).CircleStep s)
        (D.crossing (c u.1) u.2) (D.crossing (c v.1) v.2) := fun u v huv ↦
    Relation.EqvGen.rel _ _ (Or.inl (r3Code_edgePair_intArc D c h isDp huv).symm)
  have h01_02 : Relation.EqvGen ((r3Code D c isDp).CircleStep s)
      (D.crossing (c 0) 1) (D.crossing (c 0) 2) := hturn 0 1
  rcases r3LoopSlot_connected isDp z hz with rfl | rfl | rfl | rfl | rfl | rfl
  · exact Relation.EqvGen.refl _
  · exact h01_02
  · cases isDp
    · simp only [Bool.false_eq_true, ↓reduceIte]
      exact Relation.EqvGen.trans _ _ _ (harc (2, 0) (0, 1) rfl) h01_02
    · simp only [↓reduceIte]
      exact harc (2, 3) (0, 2) rfl
  · cases isDp
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have h23_20 : Relation.EqvGen ((r3Code D c false).CircleStep s)
          (D.crossing (c 2) 3) (D.crossing (c 2) 0) := hturn 2 3
      exact Relation.EqvGen.trans _ _ _ h23_20
        (Relation.EqvGen.trans _ _ _ (harc (2, 0) (0, 1) rfl) h01_02)
    · simp only [↓reduceIte]
      have h20_23 : Relation.EqvGen ((r3Code D c true).CircleStep s)
          (D.crossing (c 2) 0) (D.crossing (c 2) 3) := hturn 2 0
      exact Relation.EqvGen.trans _ _ _ h20_23 (harc (2, 3) (0, 2) rfl)
  · cases isDp
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have h23_20 : Relation.EqvGen ((r3Code D c false).CircleStep s)
          (D.crossing (c 2) 3) (D.crossing (c 2) 0) := hturn 2 3
      exact Relation.EqvGen.trans _ _ _ (harc (1, 1) (2, 3) rfl)
        (Relation.EqvGen.trans _ _ _ h23_20
          (Relation.EqvGen.trans _ _ _ (harc (2, 0) (0, 1) rfl) h01_02))
    · simp only [↓reduceIte]
      have h20_23 : Relation.EqvGen ((r3Code D c true).CircleStep s)
          (D.crossing (c 2) 0) (D.crossing (c 2) 3) := hturn 2 0
      exact Relation.EqvGen.trans _ _ _ (harc (1, 2) (2, 0) rfl)
        (Relation.EqvGen.trans _ _ _ h20_23 (harc (2, 3) (0, 2) rfl))
  · cases isDp
    · simp only [Bool.false_eq_true, ↓reduceIte]
      exact harc (1, 0) (0, 2) rfl
    · simp only [↓reduceIte]
      exact Relation.EqvGen.trans _ _ _ (harc (1, 3) (0, 1) rfl) h01_02

end BasicR3Code

end

end PaperLib.KhovanovReidemeister
