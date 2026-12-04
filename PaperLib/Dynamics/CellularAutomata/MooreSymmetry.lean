/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.GroupAction.Quotient

import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Ring

/-!
# Two-Dimensional Moore Cellular Automata, Lattice Equivariance, and Burnside Rule Enumeration

Develops the general theory of two-dimensional cellular automata on `ℤ × ℤ` with `3 × 3` Moore
neighborhoods over an arbitrary state alphabet `α`, proved unconditionally under standard Lean
axioms:

1. **Lattice isometries and Moore windows**: translations `translate2D`, counter-clockwise
   quarter-turn lattice rotation `rot90CCW : (x, y) ↦ (-y, x)` of order `4`, horizontal reflection
   `reflectX : (x, y) ↦ (-x, y)`, and `3 × 3` neighborhood extraction `mooreWindow` indexed by
   `Fin 3 × Fin 3` via centered offsets `{-1, 0, 1}`.
2. **Shift, rotation, and reflection equivariance**: every local rule `f : MooreWindow α → α`
   induces a shift-equivariant global transition operator `globalStep f : (ℤ × ℤ → α) → (ℤ × ℤ → α)`
   satisfying finite speed-of-light (`ℓ_∞` radius `t` after `t` steps). Moreover, `globalStep f`
   commutes with `rotConfigCCW` (and its iterates commute with all translations and `90°` rotations)
   if and only if `f` is rotationally symmetric (`∀ w, f (rotWindowCCW w) = f w`), and similarly
   for mirror reflection.
3. **Burnside enumeration of `C₄`-symmetric Moore rules**: under the `Multiplicative (ZMod 4)`
   quarter-turn rotation action on `MooreWindow α`, the fixed-window sets have cardinalities
   `|α|^9`, `|α|^3`, `|α|^5`, and `|α|^3`, yielding
   `(|α|^9 + |α|^5 + 2 * |α|^3) / 4` rotation orbits and
   `|α| ^ ((|α|^9 + |α|^5 + 2 * |α|^3) / 4)` rotationally symmetric local rules (`140` orbits and
   `2 ^ 140` rules for binary state alphabet `Bool`).
4. **Moore adjacency graph and clusters**: defines the King's graph `mooreAdjGraph` on `ℤ × ℤ`
   (`ℓ_∞` distance `1`) and characterizes isolated active-cell clusters relative to a quiescent
   state `q₀ : α`.

## Main definitions

* `PaperLib.CellularAutomaton.MooreWindow`, `PaperLib.CellularAutomaton.LocalRule2D`:
  `3 × 3` Moore neighborhood windows and local transition rules over `α`.
* `PaperLib.CellularAutomaton.rot90CCW`, `PaperLib.CellularAutomaton.reflectX`,
  `PaperLib.CellularAutomaton.translateConfig2D`, `PaperLib.CellularAutomaton.rotConfigCCW`,
  `PaperLib.CellularAutomaton.reflectConfigX`: lattice isometries and induced configuration maps.
* `PaperLib.CellularAutomaton.rotWindowCCW`, `PaperLib.CellularAutomaton.reflectWindowX`,
  `PaperLib.CellularAutomaton.instMulActionRotC4`: `90°` rotation, reflection, and `C₄` group
  action on `MooreWindow α`.
* `PaperLib.CellularAutomaton.mooreWindow`, `PaperLib.CellularAutomaton.globalStep`:
  neighborhood extraction and global cellular automaton evolution on `ℤ × ℤ → α`.
* `PaperLib.CellularAutomaton.IsRotationallySymmetric`,
  `PaperLib.CellularAutomaton.IsMirrorSymmetric`, `PaperLib.CellularAutomaton.IsQuiescentAt`:
  rotational symmetry, mirror symmetry, and quiescence predicates for local rules.
* `PaperLib.CellularAutomaton.mooreAdjGraph`, `PaperLib.CellularAutomaton.activeCells`,
  `PaperLib.CellularAutomaton.IsIsolatedMooreCluster`: Moore adjacency graph on `ℤ × ℤ` and
  isolated connected clusters of active cells.

## Main results

* `PaperLib.CellularAutomaton.globalStep_translateConfig2D`,
  `PaperLib.CellularAutomaton.iterate_globalStep_translateConfig2D`: translation equivariance of
  `globalStep f` and `(globalStep f)^[t]`.
* `PaperLib.CellularAutomaton.isRotationallySymmetric_iff_globalStep_rotConfigCCW`,
  `PaperLib.CellularAutomaton.IsRotationallySymmetric.iterate_globalStep_rotConfigCCW`: exact
  characterization of global `90°` rotation equivariance by local rotational symmetry.
* `PaperLib.CellularAutomaton.isMirrorSymmetric_iff_globalStep_reflectConfigX`: exact
  characterization of global reflection equivariance by local mirror symmetry.
* `PaperLib.CellularAutomaton.iterate_globalStep_eq_of_eq_on_box`: causal `ℓ_∞`-cone locality for
  `t`-step cellular automaton evolution.
* `PaperLib.CellularAutomaton.card_mooreRotOrbits`,
  `PaperLib.CellularAutomaton.rotationallySymmetricRuleEquiv`,
  `PaperLib.CellularAutomaton.card_rotationallySymmetricRules`,
  `PaperLib.CellularAutomaton.card_mooreRotOrbits_bool`,
  `PaperLib.CellularAutomaton.card_rotationallySymmetricRules_bool`: Burnside orbit-counting
  formula for `C₄`-symmetric `3 × 3` Moore rules over any finite alphabet and specialization to
  `140` orbits and `2 ^ 140` binary rules.

## References

* [T. Ceccherini-Silberstein and M. Coornaert, *Cellular Automata and Groups*][ceccherini2010]
  (2010), Springer Monographs in Mathematics, Ch. 1, ISBN 978-3-642-14033-4,
  doi:10.1007/978-3-642-14034-1.
* [J. Kari, *Theory of cellular automata: A survey*][kari2005] (2005), Theoretical Computer Science
  334(1–3), 3–33, doi:10.1016/j.tcs.2004.11.021.

## Tags

cellular automata, Moore neighborhood, rotational symmetry, Burnside lemma, King graph
-/

public section

namespace PaperLib.CellularAutomaton

universe u

section LatticeGeometry

/-- Centered integer offset `{-1, 0, 1}` corresponding to `Fin 3`. -/
@[expose] def mooreOffset (i : Fin 3) : ℤ :=
  (i.val : ℤ) - 1

@[simp]
theorem mooreOffset_zero : mooreOffset 0 = -1 := rfl

@[simp]
theorem mooreOffset_one : mooreOffset 1 = 0 := rfl

@[simp]
theorem mooreOffset_two : mooreOffset 2 = 1 := rfl

/-- Reversing a `Fin 3` index negates its centered integer offset. -/
@[simp]
theorem mooreOffset_rev (i : Fin 3) : mooreOffset i.rev = -mooreOffset i := by
  fin_cases i <;> rfl

/-- Every centered offset lies in `[-1, 1]`. -/
theorem abs_mooreOffset_le_one (i : Fin 3) : |mooreOffset i| ≤ 1 := by
  fin_cases i <;> decide

/-- Inverse lookup sending `d ∈ {-1, 0, 1}` to its `Fin 3` coordinate. -/
private def intToFin3 (d : ℤ) : Fin 3 :=
  if d ≤ -1 then 0 else if d = 0 then 1 else 2

private theorem mooreOffset_intToFin3 {d : ℤ} (hlo : -1 ≤ d) (hhi : d ≤ 1) :
    mooreOffset (intToFin3 d) = d := by
  unfold intToFin3 mooreOffset
  split_ifs with h1 h2
  · have hd : d = -1 := by omega
    subst hd
    rfl
  · subst h2
    rfl
  · have hd : d = 1 := by omega
    subst hd
    rfl

/-- Counter-clockwise `90°` lattice rotation `(x, y) ↦ (-y, x)` on `ℤ × ℤ`. -/
@[expose, simps]
def rot90CCW : ℤ × ℤ ≃ ℤ × ℤ where
  toFun p := (-p.2, p.1)
  invFun p := (p.2, -p.1)
  left_inv p := by ext <;> simp
  right_inv p := by ext <;> simp

/-- Four counter-clockwise quarter-turns on `ℤ × ℤ` yield the identity. -/
theorem rot90CCW_iterate_four : (rot90CCW^[4]) = id := by
  funext p
  ext <;> simp [Function.iterate_succ_apply']

/-- Horizontal reflection `(x, y) ↦ (-x, y)` on `ℤ × ℤ`. -/
@[expose, simps]
def reflectX : ℤ × ℤ ≃ ℤ × ℤ where
  toFun p := (-p.1, p.2)
  invFun p := (-p.1, p.2)
  left_inv p := by ext <;> simp
  right_inv p := by ext <;> simp

/-- Translation of a two-dimensional configuration by a lattice vector `v : ℤ × ℤ`
(pushforward `(translateConfig2D v c) (p + v) = c p`). -/
@[expose] def translateConfig2D {α : Type u} (v : ℤ × ℤ) (c : ℤ × ℤ → α) : ℤ × ℤ → α :=
  fun p ↦ c (p.1 - v.1, p.2 - v.2)

@[simp]
theorem translateConfig2D_apply {α : Type u} (v p : ℤ × ℤ) (c : ℤ × ℤ → α) :
    translateConfig2D v c p = c (p.1 - v.1, p.2 - v.2) := rfl

@[simp]
theorem translateConfig2D_zero {α : Type u} (c : ℤ × ℤ → α) :
    translateConfig2D (0, 0) c = c := by
  funext p
  simp [translateConfig2D]

theorem translateConfig2D_add {α : Type u} (u v : ℤ × ℤ) (c : ℤ × ℤ → α) :
    translateConfig2D u (translateConfig2D v c) = translateConfig2D (u.1 + v.1, u.2 + v.2) c := by
  funext p
  simp only [translateConfig2D_apply]
  congr 1
  ext <;> omega

/-- Counter-clockwise `90°` rotation of a two-dimensional configuration on `ℤ × ℤ`. -/
@[expose] def rotConfigCCW {α : Type u} (c : ℤ × ℤ → α) : ℤ × ℤ → α :=
  fun p ↦ c (rot90CCW.symm p)

@[simp]
theorem rotConfigCCW_apply {α : Type u} (c : ℤ × ℤ → α) (p : ℤ × ℤ) :
    rotConfigCCW c p = c (p.2, -p.1) := rfl

theorem rotConfigCCW_rot90CCW {α : Type u} (c : ℤ × ℤ → α) (p : ℤ × ℤ) :
    rotConfigCCW c (rot90CCW p) = c p := by
  simp [rotConfigCCW]

@[simp]
theorem rotConfigCCW_iterate_four {α : Type u} (c : ℤ × ℤ → α) :
    (rotConfigCCW^[4]) c = c := by
  funext p
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, rotConfigCCW_apply,
    neg_neg]

/-- Horizontal reflection of a two-dimensional configuration on `ℤ × ℤ`. -/
@[expose] def reflectConfigX {α : Type u} (c : ℤ × ℤ → α) : ℤ × ℤ → α :=
  fun p ↦ c (reflectX.symm p)

@[simp]
theorem reflectConfigX_apply {α : Type u} (c : ℤ × ℤ → α) (p : ℤ × ℤ) :
    reflectConfigX c p = c (-p.1, p.2) := rfl

end LatticeGeometry

section MooreDynamics

/-- A `3 × 3` Moore neighborhood window over state alphabet `α`. -/
abbrev MooreWindow (α : Type u) : Type u :=
  Fin 3 × Fin 3 → α

/-- A two-dimensional Moore-neighborhood local transition rule over state alphabet `α`. -/
abbrev LocalRule2D (α : Type u) : Type u :=
  MooreWindow α → α

/-- Counter-clockwise `90°` rotation of a `3 × 3` Moore window. -/
@[expose, simps]
def rotWindowCCW {α : Type u} : MooreWindow α ≃ MooreWindow α where
  toFun w ij := w (ij.2, ij.1.rev)
  invFun w ij := w (ij.2.rev, ij.1)
  left_inv w := by
    funext ij
    simp
  right_inv w := by
    funext ij
    simp

/-- Four quarter-turns on `MooreWindow α` yield the identity. -/
@[simp]
theorem rotWindowCCW_iterate_four {α : Type u} (w : MooreWindow α) :
    ((rotWindowCCW (α := α))^[4]) w = w := by
  funext ij
  rcases ij with ⟨i, j⟩
  fin_cases i <;> fin_cases j <;> rfl

/-- Horizontal reflection of a `3 × 3` Moore window. -/
@[expose, simps]
def reflectWindowX {α : Type u} : MooreWindow α ≃ MooreWindow α where
  toFun w ij := w (ij.1.rev, ij.2)
  invFun w ij := w (ij.1.rev, ij.2)
  left_inv w := by
    funext ij
    simp
  right_inv w := by
    funext ij
    simp

/-- Extract the `3 × 3` Moore window of configuration `c` centered at `p : ℤ × ℤ`. -/
@[expose] def mooreWindow {α : Type u} (c : ℤ × ℤ → α) (p : ℤ × ℤ) : MooreWindow α :=
  fun ij ↦ c (p.1 + mooreOffset ij.1, p.2 + mooreOffset ij.2)

@[simp]
theorem mooreWindow_apply {α : Type u} (c : ℤ × ℤ → α) (p : ℤ × ℤ) (ij : Fin 3 × Fin 3) :
    mooreWindow c p ij = c (p.1 + mooreOffset ij.1, p.2 + mooreOffset ij.2) := rfl

theorem mooreWindow_translateConfig2D {α : Type u} (v p : ℤ × ℤ) (c : ℤ × ℤ → α) :
    mooreWindow (translateConfig2D v c) p = mooreWindow c (p.1 - v.1, p.2 - v.2) := by
  funext ij
  simp only [mooreWindow_apply, translateConfig2D_apply]
  congr 1
  ext <;> omega

theorem mooreWindow_rotConfigCCW {α : Type u} (c : ℤ × ℤ → α) (p : ℤ × ℤ) :
    mooreWindow (rotConfigCCW c) p = rotWindowCCW (mooreWindow c (rot90CCW.symm p)) := by
  funext ij
  simp only [mooreWindow_apply, rotConfigCCW_apply, rotWindowCCW_apply, rot90CCW_symm_apply,
    mooreOffset_rev]
  congr 1
  ext <;> omega

theorem mooreWindow_reflectConfigX {α : Type u} (c : ℤ × ℤ → α) (p : ℤ × ℤ) :
    mooreWindow (reflectConfigX c) p = reflectWindowX (mooreWindow c (reflectX.symm p)) := by
  funext ij
  simp only [mooreWindow_apply, reflectConfigX_apply, reflectWindowX_apply, reflectX_symm_apply,
    mooreOffset_rev]
  congr 1
  ext <;> omega

/-- Every `3 × 3` window arises as the Moore window at `(0, 0)` of an explicit configuration. -/
private noncomputable def configOfWindow {α : Type u} [Nonempty α]
    (w : MooreWindow α) : ℤ × ℤ → α :=
  fun p ↦
    if (-1 ≤ p.1 ∧ p.1 ≤ 1) ∧ (-1 ≤ p.2 ∧ p.2 ≤ 1) then
      w (intToFin3 p.1, intToFin3 p.2)
    else
      Classical.arbitrary α

private theorem mooreWindow_configOfWindow {α : Type u} [Nonempty α] (w : MooreWindow α) :
    mooreWindow (configOfWindow w) (0, 0) = w := by
  funext ij
  rcases ij with ⟨i, j⟩
  fin_cases i <;> fin_cases j <;> rfl

/-- Global transition operator on `ℤ × ℤ → α` induced by a local Moore rule `f`. -/
@[expose] def globalStep {α : Type u} (f : LocalRule2D α) (c : ℤ × ℤ → α) : ℤ × ℤ → α :=
  fun p ↦ f (mooreWindow c p)

@[simp]
theorem globalStep_apply {α : Type u} (f : LocalRule2D α) (c : ℤ × ℤ → α) (p : ℤ × ℤ) :
    globalStep f c p = f (mooreWindow c p) := rfl

/-- Global cellular automaton evolution commutes with lattice translations. -/
theorem globalStep_translateConfig2D {α : Type u} (f : LocalRule2D α) (v : ℤ × ℤ)
    (c : ℤ × ℤ → α) :
    globalStep f (translateConfig2D v c) = translateConfig2D v (globalStep f c) := by
  funext p
  simp [globalStep, mooreWindow_translateConfig2D]

/-- Iterated cellular automaton evolution commutes with lattice translations. -/
theorem iterate_globalStep_translateConfig2D {α : Type u} (f : LocalRule2D α) (t : ℕ)
    (v : ℤ × ℤ) (c : ℤ × ℤ → α) :
    ((globalStep f)^[t]) (translateConfig2D v c) =
      translateConfig2D v (((globalStep f)^[t]) c) := by
  induction t generalizing c with
  | zero => rfl
  | succ t ih =>
    simp only [Function.iterate_succ_apply, globalStep_translateConfig2D, ih]

/-- A local Moore rule is rotationally symmetric if it is invariant under `90°` window rotation. -/
def IsRotationallySymmetric {α : Type u} (f : LocalRule2D α) : Prop :=
  ∀ w : MooreWindow α, f (rotWindowCCW w) = f w

theorem isRotationallySymmetric_iff {α : Type u} (f : LocalRule2D α) :
    IsRotationallySymmetric f ↔ ∀ w : MooreWindow α, f (rotWindowCCW w) = f w := Iff.rfl

instance instDecidableIsRotationallySymmetric {α : Type u} [Fintype α] [DecidableEq α]
    (f : LocalRule2D α) : Decidable (IsRotationallySymmetric f) :=
  decidable_of_iff (∀ w : MooreWindow α, f (rotWindowCCW w) = f w)
    (isRotationallySymmetric_iff f).symm

/-- If `f` is rotationally symmetric, `globalStep f` commutes with `90°` configuration rotation. -/
theorem IsRotationallySymmetric.globalStep_rotConfigCCW {α : Type u} {f : LocalRule2D α}
    (hf : IsRotationallySymmetric f) (c : ℤ × ℤ → α) :
    globalStep f (rotConfigCCW c) = rotConfigCCW (globalStep f c) := by
  funext p
  rw [globalStep_apply, mooreWindow_rotConfigCCW, hf, rotConfigCCW_apply, globalStep_apply,
    rot90CCW_symm_apply]

/-- Over a nonempty alphabet, a local rule is rotationally symmetric if and only if its global
transition operator commutes with counter-clockwise `90°` lattice rotations. -/
theorem isRotationallySymmetric_iff_globalStep_rotConfigCCW {α : Type u} [Nonempty α]
    (f : LocalRule2D α) :
    IsRotationallySymmetric f ↔
      ∀ c : ℤ × ℤ → α, globalStep f (rotConfigCCW c) = rotConfigCCW (globalStep f c) := by
  constructor
  · exact fun hf c ↦ hf.globalStep_rotConfigCCW c
  · intro hcomm w
    have h0 := congrFun (hcomm (configOfWindow w)) (0, 0)
    have hsymm : rot90CCW.symm (0, 0) = (0, 0) := by ext <;> simp
    simpa only [globalStep_apply, mooreWindow_rotConfigCCW, rotConfigCCW_apply, hsymm, neg_zero,
      mooreWindow_configOfWindow] using h0

/-- Iterated evolution under a rotationally symmetric rule commutes with `k` quarter-turn
rotations. -/
theorem IsRotationallySymmetric.iterate_globalStep_rotConfigCCW {α : Type u} {f : LocalRule2D α}
    (hf : IsRotationallySymmetric f) (t k : ℕ) (c : ℤ × ℤ → α) :
    ((globalStep f)^[t]) ((rotConfigCCW^[k]) c) =
      (rotConfigCCW^[k]) (((globalStep f)^[t]) c) := by
  induction k generalizing c with
  | zero => rfl
  | succ k ihk =>
    simp only [Function.iterate_succ_apply']
    have h1 : ∀ n (d : ℤ × ℤ → α),
        ((globalStep f)^[n]) (rotConfigCCW d) = rotConfigCCW (((globalStep f)^[n]) d) := by
      intro n
      induction n with
      | zero => intro _; rfl
      | succ n ihn =>
        intro d
        simp only [Function.iterate_succ_apply, hf.globalStep_rotConfigCCW, ihn]
    rw [h1, ihk]

/-- A local Moore rule is mirror-symmetric if it is invariant under horizontal reflection. -/
def IsMirrorSymmetric {α : Type u} (f : LocalRule2D α) : Prop :=
  ∀ w : MooreWindow α, f (reflectWindowX w) = f w

theorem isMirrorSymmetric_iff {α : Type u} (f : LocalRule2D α) :
    IsMirrorSymmetric f ↔ ∀ w : MooreWindow α, f (reflectWindowX w) = f w := Iff.rfl

instance instDecidableIsMirrorSymmetric {α : Type u} [Fintype α] [DecidableEq α]
    (f : LocalRule2D α) : Decidable (IsMirrorSymmetric f) :=
  decidable_of_iff (∀ w : MooreWindow α, f (reflectWindowX w) = f w)
    (isMirrorSymmetric_iff f).symm

/-- Over a nonempty alphabet, a local rule is mirror-symmetric if and only if its global
transition operator commutes with horizontal reflection on `ℤ × ℤ`. -/
theorem isMirrorSymmetric_iff_globalStep_reflectConfigX {α : Type u} [Nonempty α]
    (f : LocalRule2D α) :
    IsMirrorSymmetric f ↔
      ∀ c : ℤ × ℤ → α, globalStep f (reflectConfigX c) = reflectConfigX (globalStep f c) := by
  constructor
  · intro hf c
    funext p
    rw [globalStep_apply, mooreWindow_reflectConfigX, hf, reflectConfigX_apply, globalStep_apply,
      reflectX_symm_apply]
  · intro hcomm w
    have h0 := congrFun (hcomm (configOfWindow w)) (0, 0)
    have hsymm : reflectX.symm (0, 0) = (0, 0) := by ext <;> simp
    simpa only [globalStep_apply, mooreWindow_reflectConfigX, reflectConfigX_apply, hsymm, neg_zero,
      mooreWindow_configOfWindow] using h0

/-- A local rule is quiescent at state `q₀ : α` if the uniform `q₀`-window maps to `q₀`. -/
def IsQuiescentAt {α : Type u} (f : LocalRule2D α) (q₀ : α) : Prop :=
  f (fun _ ↦ q₀) = q₀

theorem isQuiescentAt_iff {α : Type u} (f : LocalRule2D α) (q₀ : α) :
    IsQuiescentAt f q₀ ↔ f (fun _ ↦ q₀) = q₀ := Iff.rfl

/-- A quiescent state gives a global fixed point of `globalStep f`. -/
theorem IsQuiescentAt.globalStep_const {α : Type u} {f : LocalRule2D α} {q₀ : α}
    (hq : IsQuiescentAt f q₀) :
    globalStep f (fun _ ↦ q₀) = fun _ ↦ q₀ := by
  funext _
  exact hq

/-- One step of `globalStep f` at `p` depends only on cells within `ℓ_∞`-distance `1` of `p`. -/
theorem globalStep_eq_of_eq_on_moore {α : Type u} (f : LocalRule2D α) {c₁ c₂ : ℤ × ℤ → α}
    {p : ℤ × ℤ}
    (h : ∀ q : ℤ × ℤ, |q.1 - p.1| ≤ 1 → |q.2 - p.2| ≤ 1 → c₁ q = c₂ q) :
    globalStep f c₁ p = globalStep f c₂ p := by
  simp only [globalStep_apply]
  congr 1
  funext ij
  apply h
  · simpa using abs_mooreOffset_le_one ij.1
  · simpa using abs_mooreOffset_le_one ij.2

/-- Causal `ℓ_∞`-cone locality: `t` steps of `globalStep f` at `p` depend only on cells within
`ℓ_∞`-distance `t` of `p`. -/
theorem iterate_globalStep_eq_of_eq_on_box {α : Type u} (f : LocalRule2D α) (t : ℕ)
    {c₁ c₂ : ℤ × ℤ → α} {p : ℤ × ℤ}
    (h : ∀ q : ℤ × ℤ, |q.1 - p.1| ≤ (t : ℤ) → |q.2 - p.2| ≤ (t : ℤ) → c₁ q = c₂ q) :
    ((globalStep f)^[t]) c₁ p = ((globalStep f)^[t]) c₂ p := by
  induction t generalizing p with
  | zero =>
    apply h <;> simp
  | succ t ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    apply globalStep_eq_of_eq_on_moore
    intro r hr1 hr2
    apply ih
    intro q hq1 hq2
    apply h
    · have : |q.1 - p.1| ≤ |q.1 - r.1| + |r.1 - p.1| := by
        simpa [sub_add_sub_cancel] using abs_add_le (q.1 - r.1) (r.1 - p.1)
      omega
    · have : |q.2 - p.2| ≤ |q.2 - r.2| + |r.2 - p.2| := by
        simpa [sub_add_sub_cancel] using abs_add_le (q.2 - r.2) (r.2 - p.2)
      omega

end MooreDynamics

section BurnsideEnumeration

/-- Cyclic group `C₄` of quarter-turn rotations acting on `MooreWindow α`. -/
abbrev RotGroupC4 : Type :=
  Multiplicative (ZMod 4)

instance instFintypeRotGroupC4 : Fintype RotGroupC4 :=
  Fintype.ofEquiv (ZMod 4) Multiplicative.ofAdd

private theorem rotWindowCCW_iterate_four_mul {α : Type u} (k : ℕ) (w : MooreWindow α) :
    ((rotWindowCCW (α := α))^[4 * k]) w = w := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Nat.mul_succ, add_comm, Function.iterate_add_apply, rotWindowCCW_iterate_four, ih]

private theorem rotWindowCCW_iterate_mod_four {α : Type u} (n : ℕ) (w : MooreWindow α) :
    ((rotWindowCCW (α := α))^[n]) w = ((rotWindowCCW (α := α))^[n % 4]) w := by
  conv_lhs => rw [← Nat.div_add_mod n 4, Function.iterate_add_apply]
  exact rotWindowCCW_iterate_four_mul (n / 4) _

/-- `MulAction` of `RotGroupC4 = Multiplicative (ZMod 4)` on `MooreWindow α` via `90°` rotations. -/
instance instMulActionRotC4 {α : Type u} : MulAction RotGroupC4 (MooreWindow α) where
  smul g w := ((rotWindowCCW (α := α))^[g.toAdd.val]) w
  one_smul w := by
    change ((rotWindowCCW (α := α))^[(0 : ZMod 4).val]) w = w
    rfl
  mul_smul g₁ g₂ w := by
    change ((rotWindowCCW (α := α))^[(g₁.toAdd + g₂.toAdd).val]) w =
      ((rotWindowCCW (α := α))^[g₁.toAdd.val]) (((rotWindowCCW (α := α))^[g₂.toAdd.val]) w)
    rw [← Function.iterate_add_apply, ZMod.val_add,
      rotWindowCCW_iterate_mod_four (g₁.toAdd.val + g₂.toAdd.val)]

instance instDecidableRelMooreOrbit {α : Type u} [DecidableEq α] :
    DecidableRel (MulAction.orbitRel RotGroupC4 (MooreWindow α)).r :=
  fun _ _ ↦ Fintype.decidableExistsFintype

/-- All `3 × 3` windows are fixed by the identity rotation `0 : ZMod 4`. -/
private def fixedByZeroEquiv (α : Type u) :
    MulAction.fixedBy (MooreWindow α) (Multiplicative.ofAdd (0 : ZMod 4)) ≃ MooreWindow α where
  toFun w := w.1
  invFun w := ⟨w, rfl⟩
  left_inv _ := rfl
  right_inv _ := rfl

private def fixedByOneFun {α : Type u} (f : Fin 3 → α) : MooreWindow α
  | (⟨1, _⟩, ⟨1, _⟩) => f 0
  | (⟨0, _⟩, ⟨0, _⟩) | (⟨2, _⟩, ⟨0, _⟩) | (⟨2, _⟩, ⟨2, _⟩) | (⟨0, _⟩, ⟨2, _⟩) => f 1
  | (⟨0, _⟩, ⟨1, _⟩) | (⟨1, _⟩, ⟨0, _⟩) | (⟨2, _⟩, ⟨1, _⟩) | (⟨1, _⟩, ⟨2, _⟩) => f 2

/-- Windows fixed by a `90°` rotation correspond bijectively to
`(center, corner, edge) : Fin 3 → α`. -/
private def fixedByOneEquiv (α : Type u) :
    MulAction.fixedBy (MooreWindow α) (Multiplicative.ofAdd (1 : ZMod 4)) ≃ (Fin 3 → α) where
  toFun w k :=
    match k with
    | ⟨0, _⟩ => w.1 (1, 1)
    | ⟨1, _⟩ => w.1 (0, 0)
    | ⟨2, _⟩ => w.1 (0, 1)
  invFun f :=
    ⟨fixedByOneFun f, by
      funext ⟨i, j⟩
      fin_cases i <;> fin_cases j <;> rfl⟩
  left_inv := by
    rintro ⟨w, hw⟩
    have hrot : ∀ i j : Fin 3, w (j, i.rev) = w (i, j) := fun i j ↦ congrFun hw (i, j)
    have h02 : w (0, 2) = w (0, 0) := hrot 0 0
    have h22 : w (2, 2) = w (0, 0) := (hrot 0 2).trans h02
    have h20 : w (2, 0) = w (0, 0) := (hrot 2 2).trans h22
    have h10 : w (1, 0) = w (0, 1) := (hrot 1 0).symm
    have h21 : w (2, 1) = w (0, 1) := (hrot 2 1).symm.trans h10
    have h12 : w (1, 2) = w (0, 1) := (hrot 1 2).symm.trans h21
    ext ⟨i, j⟩
    fin_cases i <;> fin_cases j
    · rfl
    · rfl
    · exact h02.symm
    · exact h10.symm
    · rfl
    · exact h12.symm
    · exact h20.symm
    · exact h21.symm
    · exact h22.symm
  right_inv f := by
    funext k
    fin_cases k <;> rfl

private def fixedByTwoFun {α : Type u} (f : Fin 5 → α) : MooreWindow α
  | (⟨1, _⟩, ⟨1, _⟩) => f 0
  | (⟨0, _⟩, ⟨0, _⟩) | (⟨2, _⟩, ⟨2, _⟩) => f 1
  | (⟨0, _⟩, ⟨2, _⟩) | (⟨2, _⟩, ⟨0, _⟩) => f 2
  | (⟨0, _⟩, ⟨1, _⟩) | (⟨2, _⟩, ⟨1, _⟩) => f 3
  | (⟨1, _⟩, ⟨0, _⟩) | (⟨1, _⟩, ⟨2, _⟩) => f 4

/-- Windows fixed by a `180°` rotation correspond bijectively to `Fin 5 → α`. -/
private def fixedByTwoEquiv (α : Type u) :
    MulAction.fixedBy (MooreWindow α) (Multiplicative.ofAdd (2 : ZMod 4)) ≃ (Fin 5 → α) where
  toFun w k :=
    match k with
    | ⟨0, _⟩ => w.1 (1, 1)
    | ⟨1, _⟩ => w.1 (0, 0)
    | ⟨2, _⟩ => w.1 (0, 2)
    | ⟨3, _⟩ => w.1 (0, 1)
    | ⟨4, _⟩ => w.1 (1, 0)
  invFun f :=
    ⟨fixedByTwoFun f, by
      funext ⟨i, j⟩
      fin_cases i <;> fin_cases j <;> rfl⟩
  left_inv := by
    rintro ⟨w, hw⟩
    have hrot : ∀ i j : Fin 3, w (i.rev, j.rev) = w (i, j) := fun i j ↦ congrFun hw (i, j)
    have h22 : w (2, 2) = w (0, 0) := hrot 0 0
    have h20 : w (2, 0) = w (0, 2) := hrot 0 2
    have h21 : w (2, 1) = w (0, 1) := hrot 0 1
    have h12 : w (1, 2) = w (1, 0) := hrot 1 0
    ext ⟨i, j⟩
    fin_cases i <;> fin_cases j
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · exact h12.symm
    · exact h20.symm
    · exact h21.symm
    · exact h22.symm
  right_inv f := by
    funext k
    fin_cases k <;> rfl

/-- Windows fixed by a `270°` rotation coincide with windows fixed by a `90°` rotation. -/
private def fixedByThreeEquiv (α : Type u) :
    MulAction.fixedBy (MooreWindow α) (Multiplicative.ofAdd (3 : ZMod 4)) ≃
      MulAction.fixedBy (MooreWindow α) (Multiplicative.ofAdd (1 : ZMod 4)) where
  toFun w :=
    ⟨w.1, by
      have hw : ((rotWindowCCW (α := α))^[3]) w.1 = w.1 := w.2
      calc
        rotWindowCCW w.1 = rotWindowCCW (((rotWindowCCW (α := α))^[3]) w.1) := by rw [hw]
        _ = ((rotWindowCCW (α := α))^[4]) w.1 := rfl
        _ = w.1 := rotWindowCCW_iterate_four w.1⟩
  invFun w :=
    ⟨w.1, by
      have hw : rotWindowCCW w.1 = w.1 := w.2
      change rotWindowCCW (rotWindowCCW (rotWindowCCW w.1)) = w.1
      rw [hw, hw, hw]⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Four times the number of `C₄` rotation orbits on `MooreWindow α` equals
`|α|^9 + |α|^5 + 2 * |α|^3`. -/
theorem four_mul_card_mooreRotOrbits (α : Type u) [Fintype α] [DecidableEq α] :
    Fintype.card (Quotient (MulAction.orbitRel RotGroupC4 (MooreWindow α))) * 4 =
      Fintype.card α ^ 9 + Fintype.card α ^ 5 + 2 * Fintype.card α ^ 3 := by
  classical
  have hburn :=
    MulAction.sum_card_fixedBy_eq_card_orbits_mul_card_group (G := RotGroupC4) (X := MooreWindow α)
  have hcardG : Fintype.card RotGroupC4 = 4 := by
    rw [Fintype.card_congr Multiplicative.ofAdd.symm]
    exact ZMod.card 4
  rw [hcardG] at hburn
  rw [← hburn]
  have hsum :
      (∑ g : RotGroupC4, Fintype.card (MulAction.fixedBy (MooreWindow α) g)) =
        Fintype.card (MulAction.fixedBy (MooreWindow α) (Multiplicative.ofAdd (0 : ZMod 4))) +
          Fintype.card (MulAction.fixedBy (MooreWindow α) (Multiplicative.ofAdd (1 : ZMod 4))) +
          Fintype.card (MulAction.fixedBy (MooreWindow α) (Multiplicative.ofAdd (2 : ZMod 4))) +
          Fintype.card (MulAction.fixedBy (MooreWindow α) (Multiplicative.ofAdd (3 : ZMod 4))) := by
    rw [← Equiv.sum_comp Multiplicative.ofAdd]
    let f4 : ZMod 4 → ℕ := fun x ↦
      Fintype.card (MulAction.fixedBy (MooreWindow α) (Multiplicative.ofAdd x))
    change ∑ x : ZMod 4, f4 x = f4 0 + f4 1 + f4 2 + f4 3
    have hu : (Finset.univ : Finset (ZMod 4)) = {0, 1, 2, 3} := by decide
    rw [hu, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_singleton]
    omega
  rw [hsum, Fintype.card_congr (fixedByZeroEquiv α), Fintype.card_congr (fixedByOneEquiv α),
    Fintype.card_congr (fixedByTwoEquiv α),
    Fintype.card_congr ((fixedByThreeEquiv α).trans (fixedByOneEquiv α))]
  have h9 : Fintype.card (MooreWindow α) = Fintype.card α ^ 9 := by
    rw [Fintype.card_fun, Fintype.card_prod, Fintype.card_fin]
  have h3 : Fintype.card (Fin 3 → α) = Fintype.card α ^ 3 := by
    rw [Fintype.card_fun, Fintype.card_fin]
  have h5 : Fintype.card (Fin 5 → α) = Fintype.card α ^ 5 := by
    rw [Fintype.card_fun, Fintype.card_fin]
  rw [h9, h3, h5]
  ring

/-- Burnside formula for the number of `C₄` rotation orbits of `3 × 3` Moore windows over `α`. -/
theorem card_mooreRotOrbits (α : Type u) [Fintype α] [DecidableEq α] :
    Fintype.card (Quotient (MulAction.orbitRel RotGroupC4 (MooreWindow α))) =
      (Fintype.card α ^ 9 + Fintype.card α ^ 5 + 2 * Fintype.card α ^ 3) / 4 := by
  have h := four_mul_card_mooreRotOrbits α
  omega

/-- Bijection between rotationally symmetric local rules on `MooreWindow α` and functions on the
`C₄`-orbit quotient. -/
def rotationallySymmetricRuleEquiv (α : Type u) :
    {f : LocalRule2D α // IsRotationallySymmetric f} ≃
      (Quotient (MulAction.orbitRel RotGroupC4 (MooreWindow α)) → α) where
  toFun f :=
    Quotient.lift f.1 (by
      intro a b hab
      rcases hab with ⟨g, rfl⟩
      change f.1 (((rotWindowCCW (α := α))^[g.toAdd.val]) b) = f.1 b
      induction g.toAdd.val generalizing b with
      | zero => rfl
      | succ k ih =>
        rw [Function.iterate_succ_apply', f.2, ih])
  invFun q :=
    ⟨fun w ↦ q (Quotient.mk _ w), fun w ↦ by
      dsimp
      congr 1
      apply Quotient.sound
      exact ⟨Multiplicative.ofAdd 1, rfl⟩⟩
  left_inv f := by
    ext w
    rfl
  right_inv q := by
    funext x
    induction x using Quotient.ind with
    | _ w => rfl

/-- Exact cardinality of the space of rotationally symmetric `3 × 3` Moore cellular automaton
rules over a finite alphabet `α`. -/
theorem card_rotationallySymmetricRules (α : Type u) [Fintype α] [DecidableEq α] :
    Fintype.card {f : LocalRule2D α // IsRotationallySymmetric f} =
      Fintype.card α ^
        ((Fintype.card α ^ 9 + Fintype.card α ^ 5 + 2 * Fintype.card α ^ 3) / 4) := by
  classical
  rw [Fintype.card_congr (rotationallySymmetricRuleEquiv α), Fintype.card_fun,
    card_mooreRotOrbits α]

/-- There are `140` quarter-turn rotation orbits of binary `3 × 3` Moore neighborhoods. -/
theorem card_mooreRotOrbits_bool :
    Fintype.card (Quotient (MulAction.orbitRel RotGroupC4 (MooreWindow Bool))) = 140 := by
  rw [card_mooreRotOrbits Bool, Fintype.card_bool]
  norm_num

/-- The space of rotationally symmetric binary `2`D Moore cellular automaton rules has exact
cardinality `2 ^ 140`. -/
theorem card_rotationallySymmetricRules_bool :
    Fintype.card {f : LocalRule2D Bool // IsRotationallySymmetric f} = 2 ^ 140 := by
  rw [card_rotationallySymmetricRules Bool, Fintype.card_bool]
  norm_num

end BurnsideEnumeration

section MooreClusters

/-- The Moore adjacency graph (King's graph) on `ℤ × ℤ`: two distinct cells are adjacent when
their `ℓ_∞`-distance is `1`. -/
def mooreAdjGraph : SimpleGraph (ℤ × ℤ) where
  Adj p q := p ≠ q ∧ |p.1 - q.1| ≤ 1 ∧ |p.2 - q.2| ≤ 1
  symm := ⟨fun _ _ ⟨hne, h1, h2⟩ ↦
    ⟨hne.symm, by rw [abs_sub_comm]; exact h1, by rw [abs_sub_comm]; exact h2⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

theorem mooreAdjGraph_adj_iff (p q : ℤ × ℤ) :
    mooreAdjGraph.Adj p q ↔ p ≠ q ∧ |p.1 - q.1| ≤ 1 ∧ |p.2 - q.2| ≤ 1 := Iff.rfl

/-- Set of active (non-quiescent) cells of `c : ℤ × ℤ → α` relative to quiescent state `q₀`. -/
@[expose] def activeCells {α : Type u} (q₀ : α) (c : ℤ × ℤ → α) : Set (ℤ × ℤ) :=
  {p : ℤ × ℤ | c p ≠ q₀}

@[simp]
theorem mem_activeCells_iff {α : Type u} (q₀ : α) (c : ℤ × ℤ → α) (p : ℤ × ℤ) :
    p ∈ activeCells q₀ c ↔ c p ≠ q₀ := Iff.rfl

/-- A set `S ⊆ ℤ × ℤ` is an isolated Moore cluster of `c` (relative to quiescent state `q₀`) if
`S` is nonempty, consists of active cells, induces a connected subgraph of `mooreAdjGraph`, and has
no Moore-adjacent active cell outside `S`. -/
def IsIsolatedMooreCluster {α : Type u} (q₀ : α) (c : ℤ × ℤ → α) (S : Set (ℤ × ℤ)) : Prop :=
  S ⊆ activeCells q₀ c ∧
    (mooreAdjGraph.induce S).Connected ∧
    ∀ p ∈ S, ∀ q ∈ activeCells q₀ c, mooreAdjGraph.Adj p q → q ∈ S

theorem isIsolatedMooreCluster_iff {α : Type u} (q₀ : α) (c : ℤ × ℤ → α) (S : Set (ℤ × ℤ)) :
    IsIsolatedMooreCluster q₀ c S ↔
      S ⊆ activeCells q₀ c ∧
        (mooreAdjGraph.induce S).Connected ∧
        ∀ p ∈ S, ∀ q ∈ activeCells q₀ c, mooreAdjGraph.Adj p q → q ∈ S := Iff.rfl

/-- An isolated Moore cluster is maximal among connected induced subgraphs of active cells, hence
coincides with the support of a connected component of `mooreAdjGraph.induce (activeCells q₀ c)`. -/
theorem isIsolatedMooreCluster_iff_exists_connectedComponent {α : Type u} (q₀ : α)
    (c : ℤ × ℤ → α) (S : Set (ℤ × ℤ)) :
    IsIsolatedMooreCluster q₀ c S ↔
      ∃ K : (mooreAdjGraph.induce (activeCells q₀ c)).ConnectedComponent,
        Subtype.val '' K.supp = S := by
  constructor
  · rintro ⟨hsub, hconn, hiso⟩
    obtain ⟨p₀, hp₀⟩ := hconn.nonempty
    let u₀ : activeCells q₀ c := ⟨p₀, hsub hp₀⟩
    refine ⟨(mooreAdjGraph.induce (activeCells q₀ c)).connectedComponentMk u₀, ?_⟩
    ext q
    constructor
    · rintro ⟨⟨q, hqact⟩, hqsupp, rfl⟩
      rw [SimpleGraph.ConnectedComponent.mem_supp_iff,
        SimpleGraph.ConnectedComponent.eq, SimpleGraph.reachable_comm,
        SimpleGraph.reachable_iff_reflTransGen] at hqsupp
      suffices ∀ x : activeCells q₀ c,
          Relation.ReflTransGen (mooreAdjGraph.induce (activeCells q₀ c)).Adj u₀ x → x.1 ∈ S from
        this ⟨q, hqact⟩ hqsupp
      intro x hx
      induction hx with
      | refl => exact hp₀
      | @tail z y _ hadj ih => exact hiso z.1 ih y.1 y.2 hadj
    · intro hqS
      refine ⟨⟨q, hsub hqS⟩, ?_, rfl⟩
      rw [SimpleGraph.ConnectedComponent.mem_supp_iff, SimpleGraph.ConnectedComponent.eq]
      have hreach : (mooreAdjGraph.induce S).Reachable ⟨q, hqS⟩ ⟨p₀, hp₀⟩ :=
        hconn ⟨q, hqS⟩ ⟨p₀, hp₀⟩
      obtain ⟨w⟩ := hreach
      let incHom : mooreAdjGraph.induce S →g mooreAdjGraph.induce (activeCells q₀ c) :=
        { toFun := Set.inclusion hsub
          map_rel' := fun h ↦ h }
      exact ⟨w.map incHom⟩
  · rintro ⟨K, rfl⟩
    refine ⟨?_, ?_, ?_⟩
    · rintro _ ⟨u, _, rfl⟩
      exact u.2
    · have hK := K.connected_toSimpleGraph
      obtain ⟨⟨u₀, hu₀⟩⟩ := hK.nonempty
      refine SimpleGraph.connected_iff _ |>.mpr ⟨?_, ⟨⟨u₀.1, u₀, hu₀, rfl⟩⟩⟩
      rintro ⟨_, u₁, hu₁, rfl⟩ ⟨_, u₂, hu₂, rfl⟩
      obtain ⟨w⟩ := K.reachable_toSimpleGraph hu₁ hu₂
      let hom : K.toSimpleGraph →g mooreAdjGraph.induce (Subtype.val '' K.supp) :=
        { toFun := fun v ↦ ⟨v.1.1, v.1, v.2, rfl⟩
          map_rel' := fun {_ _} h ↦ h }
      exact ⟨w.map hom⟩
    · rintro _ ⟨u, hu, rfl⟩ q hq hadj
      refine ⟨⟨q, hq⟩, ?_, rfl⟩
      rw [SimpleGraph.ConnectedComponent.mem_supp_iff] at hu ⊢
      rw [← hu]
      exact SimpleGraph.ConnectedComponent.sound (SimpleGraph.Adj.reachable hadj.symm)

-- Non-vacuity witness: a non-degenerate two-cell horizontal domino is an isolated Moore cluster.
private theorem domino_isIsolatedMooreCluster :
    IsIsolatedMooreCluster false
      (fun p : ℤ × ℤ ↦ decide (p = (0, 0) ∨ p = (1, 0)))
      {(0, 0), (1, 0)} := by
  refine ⟨?_, ?_, ?_⟩
  · intro p hp
    rcases hp with rfl | rfl <;> simp
  · refine SimpleGraph.connected_iff _ |>.mpr ⟨?_, ⟨⟨(0, 0), Or.inl rfl⟩⟩⟩
    rintro ⟨p, hp⟩ ⟨q, hq⟩
    have hadj01 : (mooreAdjGraph.induce {(0, 0), (1, 0)}).Adj
        ⟨(0, 0), Or.inl rfl⟩ ⟨(1, 0), Or.inr rfl⟩ := by
      rw [SimpleGraph.induce_adj, mooreAdjGraph_adj_iff]
      decide
    rcases hp with rfl | hp' <;> rcases hq with rfl | hq'
    · exact SimpleGraph.Reachable.refl _
    · rw [Set.mem_singleton_iff] at hq'
      subst hq'
      exact hadj01.reachable
    · rw [Set.mem_singleton_iff] at hp'
      subst hp'
      exact hadj01.symm.reachable
    · rw [Set.mem_singleton_iff] at hp' hq'
      subst hp'
      subst hq'
      exact SimpleGraph.Reachable.refl _
  · intro _ _ q hq _
    simp only [mem_activeCells_iff, Bool.not_eq_false, decide_eq_true_eq] at hq
    exact hq

end MooreClusters

end PaperLib.CellularAutomaton
