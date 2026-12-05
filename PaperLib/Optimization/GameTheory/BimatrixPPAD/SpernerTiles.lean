module

public import PaperLib.Computability.Complexity.PPAD

import Mathlib.Tactic.FinCases

/-!
# Two-Dimensional Signed-Bank Tile Embedding of `EndOfTheLine` into Discrete Sperner Colorings

This module formalizes the Chen–Deng / Chen–Deng–Teng signed-bank $16 \times 16$ tile
embedding of Papadimitriou's $\textsc{End-Of-The-Line}$ directed graph into a $3$-coloring
the finite two-dimensional grid $\{0, \dots, M\}^2$ with `M = 2 ^ (n + 5) - 1`, and proves that
every trichromatic grid triangle yields a valid `Computability.IsEndOfTheLineSolution` witness
whenever the origin `0^n` is a standard degree-`(0, 1)` source.

## Main declarations

- `PaperLib.Optimization.GameTheory.BimatrixPPAD.GridTriangle`,
  `PaperLib.Optimization.GameTheory.BimatrixPPAD.GridTriangle.corner`,
  `PaperLib.Optimization.GameTheory.BimatrixPPAD.Trichromatic`: main-diagonal triangulation of the
  integer grid and trichromatic triangle predicate.
- `PaperLib.Optimization.GameTheory.BimatrixPPAD.boundaryColor`,
  `PaperLib.Optimization.GameTheory.BimatrixPPAD.TileKind`,
  `PaperLib.Optimization.GameTheory.BimatrixPPAD.tileColor`,
  `PaperLib.Optimization.GameTheory.BimatrixPPAD.activeOut`,
  `PaperLib.Optimization.GameTheory.BimatrixPPAD.activeIn`,
  `PaperLib.Optimization.GameTheory.BimatrixPPAD.tileKind`,
  `PaperLib.Optimization.GameTheory.BimatrixPPAD.marginTailColor`,
  `PaperLib.Optimization.GameTheory.BimatrixPPAD.graphInteriorColor`,
  `PaperLib.Optimization.GameTheory.BimatrixPPAD.graphColor`: signed-bank $16 \times 16$ tile
  library and global grid coloring.
- `PaperLib.Optimization.GameTheory.BimatrixPPAD.trichromatic_graphColor_imp`,
  `PaperLib.Optimization.GameTheory.BimatrixPPAD.trichromatic_imp_isEndOfTheLineSolution`:
  trichromatic triangles occur only at unbalanced `EndOfTheLine` vertices.
-/

public section

namespace PaperLib.Optimization.GameTheory.BimatrixPPAD

open Computability

/-! ### Grid Triangulation and Boundary Coloring -/

/-- A triangle in the main-diagonal triangulation of the unit-square grid: `lower = true` selects
`{(x, y), (x + 1, y), (x + 1, y + 1)}` and `lower = false` selects
`{(x, y), (x + 1, y + 1), (x, y + 1)}`. -/
@[ext]
structure GridTriangle where
  /-- Whether the triangle lies below (`true`) or above (`false`) the main diagonal. -/
  lower : Bool
  /-- Leftmost integer grid `x`-coordinate of the unit square containing the triangle. -/
  x : ℕ
  /-- Bottom integer grid `y`-coordinate of the unit square containing the triangle. -/
  y : ℕ
  deriving DecidableEq

/-- The three vertices of `t : GridTriangle`. -/
def GridTriangle.corner (t : GridTriangle) : Fin 3 → ℕ × ℕ
  | 0 => (t.x, t.y)
  | 1 => if t.lower then (t.x + 1, t.y) else (t.x + 1, t.y + 1)
  | 2 => if t.lower then (t.x + 1, t.y + 1) else (t.x, t.y + 1)

/-- Definitional formula for `GridTriangle.corner`. -/
theorem GridTriangle.corner_def (t : GridTriangle) (k : Fin 3) :
    t.corner k =
      match k with
      | 0 => (t.x, t.y)
      | 1 => if t.lower then (t.x + 1, t.y) else (t.x + 1, t.y + 1)
      | 2 => if t.lower then (t.x + 1, t.y + 1) else (t.x, t.y + 1) := by
  fin_cases k <;> rfl

/-- A grid triangle `t` is trichromatic under `c : ℕ × ℕ → Fin 3` iff its three vertices have
three distinct colors. -/
def Trichromatic (c : ℕ × ℕ → Fin 3) (t : GridTriangle) : Prop :=
  Function.Injective (c ∘ t.corner)

/-- Definitional formula for `Trichromatic`. -/
theorem trichromatic_def (c : ℕ × ℕ → Fin 3) (t : GridTriangle) :
    Trichromatic c t = Function.Injective (c ∘ t.corner) := by rfl

/-- A unit grid square `[x, x + 1] × [y, y + 1]` is *panchromatic* under `c : ℕ × ℕ → Fin 3` iff
all three colors `{0, 1, 2}` appear among its four corners. -/
def PanchromaticSquare (c : ℕ × ℕ → Fin 3) (x y : ℕ) : Prop :=
  ∀ a : Fin 3,
    c (x, y) = a ∨ c (x + 1, y) = a ∨ c (x, y + 1) = a ∨ c (x + 1, y + 1) = a

/-- Definitional formula for `PanchromaticSquare`. -/
theorem panchromaticSquare_def (c : ℕ × ℕ → Fin 3) (x y : ℕ) :
    PanchromaticSquare c x y =
      ∀ a : Fin 3,
        c (x, y) = a ∨ c (x + 1, y) = a ∨ c (x, y + 1) = a ∨ c (x + 1, y + 1) = a := by rfl

/-- Every trichromatic triangle lies inside a panchromatic unit square. -/
theorem panchromaticSquare_of_trichromatic {c : ℕ × ℕ → Fin 3} {t : GridTriangle}
    (ht : Trichromatic c t) : PanchromaticSquare c t.x t.y := by
  intro a
  obtain ⟨k, hk⟩ := Finite.surjective_of_injective ht a
  rcases t with ⟨_ | _, x, y⟩ <;> fin_cases k <;>
    simp only [Function.comp_apply, GridTriangle.corner, Bool.false_eq_true, ↓reduceIte] at hk
  · exact Or.inl hk
  · exact Or.inr (Or.inr (Or.inr hk))
  · exact Or.inr (Or.inr (Or.inl hk))
  · exact Or.inl hk
  · exact Or.inr (Or.inl hk)
  · exact Or.inr (Or.inr (Or.inr hk))

/-- Standard 2D Sperner boundary coloring: bottom edge `y = 0` has color `2`, left edge
`x = 0, y > 0` has color `1`, and top/right edges have color `0`. -/
def boundaryColor (p : ℕ × ℕ) : Fin 3 :=
  if p.2 = 0 then 2 else if p.1 = 0 then 1 else 0

/-- Definitional formula for `boundaryColor`. -/
theorem boundaryColor_def (p : ℕ × ℕ) :
    boundaryColor p = if p.2 = 0 then 2 else if p.1 = 0 then 1 else 0 := by rfl

/-! ### Signed-Bank `16 × 16` Tile Library -/

/-- Port polarity on each side of a `16 × 16` signed-bank tile. -/
inductive Port : Type
  | none | pos | neg
  deriving DecidableEq

/-- The 19 tile types used to route directed paths, crossings, corners, and terminal caps. -/
inductive TileKind : Type
  | empty | lr | rl | bt | tb
  | wn | nw | es | se | sw | ne
  | crossLB | crossRT | crossLT | crossRB
  | capS | capN | capE | capW
  deriving DecidableEq

/-- Indicator for the four terminal cap tile kinds (`capS`, `capN`, `capE`, `capW`). -/
def TileKind.isCap : TileKind → Bool
  | .capS | .capN | .capE | .capW => true
  | _ => false

/-- West, east, south, and north port polarities of a `TileKind`. -/
def tilePorts : TileKind → Port × Port × Port × Port
  | .empty   => (.none, .none, .none, .none)
  | .lr      => (.pos,  .pos,  .none, .none)
  | .rl      => (.neg,  .neg,  .none, .none)
  | .bt      => (.none, .none, .pos,  .pos)
  | .tb      => (.none, .none, .neg,  .neg)
  | .wn      => (.pos,  .none, .none, .pos)
  | .nw      => (.neg,  .none, .none, .neg)
  | .es      => (.none, .neg,  .neg,  .none)
  | .se      => (.none, .pos,  .pos,  .none)
  | .sw      => (.neg,  .none, .pos,  .none)
  | .ne      => (.none, .pos,  .none, .neg)
  | .crossLB => (.pos,  .pos,  .pos,  .pos)
  | .crossRT => (.neg,  .neg,  .neg,  .neg)
  | .crossLT => (.pos,  .pos,  .neg,  .neg)
  | .crossRB => (.neg,  .neg,  .pos,  .pos)
  | .capS    => (.none, .none, .pos,  .none)
  | .capN    => (.none, .none, .none, .neg)
  | .capE    => (.none, .pos,  .none, .none)
  | .capW    => (.neg,  .none, .none, .none)

private def portColor (p : Port) (i : ℕ) : Fin 3 :=
  match p with
  | .none => 0
  | .pos => if i = 7 then 2 else if i = 8 then 1 else 0
  | .neg => if i = 7 then 1 else if i = 8 then 2 else 0

private def portColorV (p : Port) (i : ℕ) : Fin 3 :=
  match p with
  | .none => 0
  | .pos => if i = 7 then 1 else if i = 8 then 2 else 0
  | .neg => if i = 7 then 2 else if i = 8 then 1 else 0

private def flipColor : Fin 3 → Fin 3
  | 0 => 0 | 1 => 2 | 2 => 1

private def hseg (x0 x1 y0 : ℕ) (pos : Bool) (dx dy : ℕ) : Fin 3 :=
  if x0 ≤ dx ∧ dx ≤ x1 then
    if dy = y0 + 1 then (if pos then 1 else 2)
    else if dy = y0 then (if pos then 2 else 1)
    else 0
  else 0

private def vseg (y0 y1 x0 : ℕ) (pos : Bool) (dx dy : ℕ) : Fin 3 :=
  if y0 ≤ dy ∧ dy ≤ y1 then
    if dx = x0 then (if pos then 1 else 2)
    else if dx = x0 + 1 then (if pos then 2 else 1)
    else 0
  else 0

private def turnBox (cx cy : ℕ) (ix iy ox oy : Int) (dx dy : ℕ) : Fin 3 :=
  if (dx = cx ∨ dx = cx + 1) ∧ (dy = cy ∨ dy = cy + 1) then
    let inCol : Fin 3 := if ix * oy - iy * ox > 0 then 1 else 2
    let sx : Int := if dx = cx then -1 else 1
    let sy : Int := if dy = cy then -1 else 1
    if sx * (-ix + ox) > 0 ∧ sy * (-iy + oy) > 0 then inCol else flipColor inCol
  else 0

private def orCol (a b : Fin 3) : Fin 3 := if a ≠ 0 then a else b

private def firstNZ (l : List (Fin 3)) : Fin 3 := l.foldr orCol 0

private def qWN (rev : Bool) (dx dy : ℕ) : Fin 3 :=
  let c := firstNZ [hseg 0 1 7 true dx dy, turnBox 2 7 1 0 0 1 dx dy,
    vseg 9 11 2 true dx dy, turnBox 2 12 0 1 1 0 dx dy,
    hseg 4 6 12 true dx dy, turnBox 7 12 1 0 0 1 dx dy, vseg 14 15 7 true dx dy]
  if rev then flipColor c else c

private def qSE (rev : Bool) (dx dy : ℕ) : Fin 3 :=
  let c := firstNZ [vseg 0 1 7 true dx dy, turnBox 7 2 0 1 1 0 dx dy,
    hseg 9 11 2 true dx dy, turnBox 12 2 1 0 0 1 dx dy,
    vseg 4 6 12 true dx dy, turnBox 12 7 0 1 1 0 dx dy, hseg 14 15 7 true dx dy]
  if rev then flipColor c else c

private def qWS (rev : Bool) (dx dy : ℕ) : Fin 3 :=
  let c := firstNZ [hseg 0 1 7 true dx dy, turnBox 2 7 1 0 0 (-1) dx dy,
    vseg 4 6 2 false dx dy, turnBox 2 2 0 (-1) 1 0 dx dy,
    hseg 4 6 2 true dx dy, turnBox 7 2 1 0 0 (-1) dx dy, vseg 0 1 7 false dx dy]
  if rev then flipColor c else c

private def qNE (rev : Bool) (dx dy : ℕ) : Fin 3 :=
  let c := firstNZ [vseg 14 15 7 false dx dy, turnBox 7 12 0 (-1) 1 0 dx dy,
    hseg 9 11 12 true dx dy, turnBox 12 12 1 0 0 (-1) dx dy,
    vseg 9 11 12 false dx dy, turnBox 12 7 0 (-1) 1 0 dx dy, hseg 14 15 7 true dx dy]
  if rev then flipColor c else c

private def wnBase (dx dy : ℕ) : Fin 3 :=
  firstNZ [hseg 0 6 7 true dx dy, turnBox 7 7 1 0 0 1 dx dy, vseg 9 15 7 true dx dy]

private def esBase (dx dy : ℕ) : Fin 3 :=
  firstNZ [hseg 9 15 7 false dx dy, turnBox 7 7 (-1) 0 0 (-1) dx dy, vseg 0 6 7 false dx dy]

/-- Local color of a `16 × 16` tile of kind `k` at local coordinates `(dx, dy)`. -/
def tileColor : TileKind → ℕ → ℕ → Fin 3
  | .empty, _, _ => 0
  | .lr, dx, dy => hseg 0 15 7 true dx dy
  | .rl, dx, dy => hseg 0 15 7 false dx dy
  | .bt, dx, dy => vseg 0 15 7 true dx dy
  | .tb, dx, dy => vseg 0 15 7 false dx dy
  | .wn, dx, dy => wnBase dx dy
  | .nw, dx, dy => flipColor (wnBase dx dy)
  | .es, dx, dy => esBase dx dy
  | .se, dx, dy => flipColor (esBase dx dy)
  | .sw, dx, dy =>
      firstNZ [vseg 0 6 7 true dx dy, turnBox 7 7 0 1 (-1) 0 dx dy, hseg 0 6 7 false dx dy]
  | .ne, dx, dy =>
      firstNZ [vseg 9 15 7 false dx dy, turnBox 7 7 0 (-1) 1 0 dx dy, hseg 9 15 7 true dx dy]
  | .crossLB, dx, dy => orCol (qWN false dx dy) (qSE false dx dy)
  | .crossRT, dx, dy => orCol (qWN true dx dy) (qSE true dx dy)
  | .crossLT, dx, dy => orCol (qWS false dx dy) (qNE false dx dy)
  | .crossRB, dx, dy => orCol (qWS true dx dy) (qNE true dx dy)
  | .capS, dx, dy => vseg 0 7 7 true dx dy
  | .capN, dx, dy => vseg 8 15 7 false dx dy
  | .capE, dx, dy => hseg 8 15 7 true dx dy
  | .capW, dx, dy => hseg 0 7 7 false dx dy

private def cellNotPanchromatic (c : ℕ × ℕ → Fin 3) (x y : ℕ) : Bool :=
  let c00 := c (x, y)
  let c10 := c (x + 1, y)
  let c01 := c (x, y + 1)
  let c11 := c (x + 1, y + 1)
  !(c00 == 0 || c10 == 0 || c01 == 0 || c11 == 0) ||
  !(c00 == 1 || c10 == 1 || c01 == 1 || c11 == 1) ||
  !(c00 == 2 || c10 == 2 || c01 == 2 || c11 == 2)

private lemma not_panchromatic_of_cellNotPanchromatic {c : ℕ × ℕ → Fin 3} {x y : ℕ}
    (h : cellNotPanchromatic c x y = true) : ¬PanchromaticSquare c x y := by
  intro hp
  simp only [cellNotPanchromatic, Bool.or_eq_true, Bool.not_eq_true', Bool.or_eq_false_iff,
    beq_eq_false_iff_ne] at h
  rcases h with (⟨⟨⟨h0, h1⟩, h2⟩, h3⟩ | ⟨⟨⟨h0, h1⟩, h2⟩, h3⟩) | ⟨⟨⟨h0, h1⟩, h2⟩, h3⟩
  · rcases hp 0 with hc | hc | hc | hc <;>
      first | exact h0 hc | exact h1 hc | exact h2 hc | exact h3 hc
  · rcases hp 1 with hc | hc | hc | hc <;>
      first | exact h0 hc | exact h1 hc | exact h2 hc | exact h3 hc
  · rcases hp 2 with hc | hc | hc | hc <;>
      first | exact h0 hc | exact h1 hc | exact h2 hc | exact h3 hc

private def tileBorderOK (k : TileKind) : Bool :=
  (List.range 16).all fun i ↦
    decide (tileColor k 0 i = portColor (tilePorts k).1 i) &&
    decide (tileColor k 15 i = portColor (tilePorts k).2.1 i) &&
    decide (tileColor k i 0 = portColorV (tilePorts k).2.2.1 i) &&
    decide (tileColor k i 15 = portColorV (tilePorts k).2.2.2 i)

private def tileNoSpuriousOK (k : TileKind) : Bool :=
  k.isCap || (List.range 15).all fun x ↦ (List.range 15).all fun y ↦
    cellNotPanchromatic (fun p ↦ tileColor k p.1 p.2) x y

private lemma tileBorderOK_eq_true (k : TileKind) : tileBorderOK k = true := by
  cases k <;> decide

private lemma tileNoSpuriousOK_eq_true (k : TileKind) : tileNoSpuriousOK k = true := by
  cases k <;> decide

private lemma tileColor_border (k : TileKind) {i : ℕ} (hi : i < 16) :
    (tileColor k 0 i = portColor (tilePorts k).1 i ∧
      tileColor k 15 i = portColor (tilePorts k).2.1 i) ∧
      tileColor k i 0 = portColorV (tilePorts k).2.2.1 i ∧
      tileColor k i 15 = portColorV (tilePorts k).2.2.2 i := by
  have h := List.all_eq_true.mp (tileBorderOK_eq_true k) i (List.mem_range.mpr hi)
  simpa only [Bool.and_eq_true, decide_eq_true_eq, and_assoc] using h

private lemma tileColor_west {k : TileKind} {i : ℕ} (hi : i < 16) :
    tileColor k 0 i = portColor (tilePorts k).1 i := (tileColor_border k hi).1.1

private lemma tileColor_east {k : TileKind} {i : ℕ} (hi : i < 16) :
    tileColor k 15 i = portColor (tilePorts k).2.1 i := (tileColor_border k hi).1.2

private lemma tileColor_south {k : TileKind} {i : ℕ} (hi : i < 16) :
    tileColor k i 0 = portColorV (tilePorts k).2.2.1 i := (tileColor_border k hi).2.1

private lemma tileColor_north {k : TileKind} {i : ℕ} (hi : i < 16) :
    tileColor k i 15 = portColorV (tilePorts k).2.2.2 i := (tileColor_border k hi).2.2

private lemma not_panchromatic_of_all_range {W H : ℕ} {c : ℕ × ℕ → Fin 3}
    (hall : ((List.range W).all fun x ↦ (List.range H).all fun y ↦
      cellNotPanchromatic c x y) = true)
    {x y : ℕ} (hx : x < W) (hy : y < H) : ¬PanchromaticSquare c x y :=
  not_panchromatic_of_cellNotPanchromatic
    (List.all_eq_true.mp (List.all_eq_true.mp hall x (List.mem_range.mpr hx))
      y (List.mem_range.mpr hy))

private lemma isCap_of_panchromatic_tileColor {k : TileKind} {x y : ℕ}
    (hx : x < 15) (hy : y < 15)
    (hp : PanchromaticSquare (fun p ↦ tileColor k p.1 p.2) x y) : k.isCap = true := by
  rcases Bool.or_eq_true_iff.mp (tileNoSpuriousOK_eq_true k) with hcap | hno
  · exact hcap
  · exact absurd hp (not_panchromatic_of_all_range hno hx hy)

/-! ### Grid Embedding of Bounded Directed End-of-Line Graphs -/

/-- Whether vertex `u` has a valid outgoing edge to a nonzero vertex `< N`. -/
def activeOut (N : ℕ) (P S : ℕ → ℕ) (u : ℕ) : Bool :=
  decide (S u < N ∧ S u ≠ u ∧ S u ≠ 0 ∧ P (S u) = u)

theorem activeOut_def (N : ℕ) (P S : ℕ → ℕ) (u : ℕ) :
    activeOut N P S u = decide (S u < N ∧ S u ≠ u ∧ S u ≠ 0 ∧ P (S u) = u) := by rfl

/-- Whether nonzero vertex `u` has a valid incoming edge from a vertex `< N`. -/
def activeIn (N : ℕ) (P S : ℕ → ℕ) (u : ℕ) : Bool :=
  decide (P u < N ∧ P u ≠ u ∧ u ≠ 0 ∧ S (P u) = u)

theorem activeIn_def (N : ℕ) (P S : ℕ → ℕ) (u : ℕ) :
    activeIn N P S u = decide (P u < N ∧ P u ≠ u ∧ u ≠ 0 ∧ S (P u) = u) := by rfl

private lemma activeIn_of_activeOut {N : ℕ} {P S : ℕ → ℕ} {Y : ℕ} (hY : Y < N)
    (ho : activeOut N P S Y = true) : activeIn N P S (S Y) = true ∧ P (S Y) = Y := by
  simp only [activeOut, decide_eq_true_eq] at ho
  obtain ⟨_, hne, hnz, hp⟩ := ho
  simp only [activeIn, decide_eq_true_eq]
  exact ⟨⟨by rw [hp]; exact hY, by rw [hp]; exact hne.symm, hnz, by rw [hp]⟩, hp⟩

private lemma activeOut_of_activeIn {N : ℕ} {P S : ℕ → ℕ} {X : ℕ} (hX : X < N)
    (hi : activeIn N P S X = true) : activeOut N P S (P X) = true ∧ S (P X) = X := by
  simp only [activeIn, decide_eq_true_eq] at hi
  obtain ⟨_, hne, hnz, hs⟩ := hi
  simp only [activeOut, decide_eq_true_eq]
  exact ⟨⟨by rw [hs]; exact hX, by rw [hs]; exact hne.symm,
    by rw [hs]; exact hnz, by rw [hs]⟩, hs⟩

/-- Diagonal tile selector from local Boolean flags. -/
def tileKindDiag (ho0 ho hi ltXv ltXu isZero : Bool) : TileKind :=
  let inDir : Option Bool :=
    if isZero && ho0 then some false else if hi then some ltXu else none
  let outDir : Option Bool := if ho then some ltXv else none
  match inDir, outDir with
  | none, none => .empty
  | some false, some true => .se
  | some false, some false => .sw
  | some true, some true => .ne
  | some true, some false => .nw
  | some false, none => .capS
  | some true, none => .capN
  | none, some true => .capE
  | none, some false => .capW

theorem tileKindDiag_def (ho0 ho hi ltXv ltXu isZero : Bool) :
    tileKindDiag ho0 ho hi ltXv ltXu isZero =
      match (if isZero && ho0 then some false else if hi then some ltXu else none : Option Bool),
            (if ho then some ltXv else none : Option Bool) with
      | none, none => .empty
      | some false, some true => .se
      | some false, some false => .sw
      | some true, some true => .ne
      | some true, some false => .nw
      | some false, none => .capS
      | some true, none => .capN
      | none, some true => .capE
      | none, some false => .capW := by rfl

/-- Off-diagonal tile selector from local Boolean flags. -/
def tileKindOff (ho hi eqv ltYX ltXv ltvX ltXu ltYu : Bool) : TileKind :=
  if ho && eqv then
    if ltYX then .wn else .es
  else
    let hp : Option Bool :=
      if ho then (if ltYX && ltXv then some true else if ltvX && !ltYX then some false else none)
      else none
    let vp : Option Bool :=
      if hi then (if ltXu && ltYX then some true else if !ltYX && ltYu then some false else none)
      else none
    match hp, vp with
    | none, none => .empty
    | some true, none => .lr
    | some false, none => .rl
    | none, some true => .bt
    | none, some false => .tb
    | some true, some true => .crossLB
    | some false, some false => .crossRT
    | some true, some false => .crossLT
    | some false, some true => .crossRB

theorem tileKindOff_def (ho hi eqv ltYX ltXv ltvX ltXu ltYu : Bool) :
    tileKindOff ho hi eqv ltYX ltXv ltvX ltXu ltYu =
      if ho && eqv then
        if ltYX then .wn else .es
      else
        match (if ho then (if ltYX && ltXv then some true
                else if ltvX && !ltYX then some false else none) else none : Option Bool),
              (if hi then (if ltXu && ltYX then some true
                else if !ltYX && ltYu then some false else none) else none : Option Bool) with
        | none, none => .empty
        | some true, none => .lr
        | some false, none => .rl
        | none, some true => .bt
        | none, some false => .tb
        | some true, some true => .crossLB
        | some false, some false => .crossRT
        | some true, some false => .crossLT
        | some false, some true => .crossRB := by rfl

/-- Tile kind assigned to coarse grid cell `(X, Y)` for bounded graph `(N, P, S)`. -/
def tileKind (N : ℕ) (P S : ℕ → ℕ) (X Y : ℕ) : TileKind :=
  let ho := activeOut N P S Y
  let hi := activeIn N P S X
  if X = Y then
    tileKindDiag (activeOut N P S 0) ho hi (decide (X < S Y)) (decide (X < P X)) (decide (X = 0))
  else
    tileKindOff ho hi (decide (S Y = X)) (decide (Y < X)) (decide (X < S Y)) (decide (S Y < X))
      (decide (P X < Y)) (decide (Y < P X))

theorem tileKind_def (N : ℕ) (P S : ℕ → ℕ) (X Y : ℕ) :
    tileKind N P S X Y =
      let ho := activeOut N P S Y
      let hi := activeIn N P S X
      if X = Y then
        tileKindDiag (activeOut N P S 0) ho hi (decide (X < S Y)) (decide (X < P X))
          (decide (X = 0))
      else
        tileKindOff ho hi (decide (S Y = X)) (decide (Y < X)) (decide (X < S Y)) (decide (S Y < X))
          (decide (P X < Y)) (decide (Y < P X)) := by rfl

private def westPort (N : ℕ) (P S : ℕ → ℕ) (X Y : ℕ) : Port :=
  if activeOut N P S Y then
    if Y < X ∧ X ≤ S Y then .pos else if S Y < X ∧ X ≤ Y then .neg else .none
  else .none

private def eastPort (N : ℕ) (P S : ℕ → ℕ) (X Y : ℕ) : Port :=
  if activeOut N P S Y then
    if Y ≤ X ∧ X < S Y then .pos else if S Y ≤ X ∧ X < Y then .neg else .none
  else .none

private def southPort (N : ℕ) (P S : ℕ → ℕ) (X Y : ℕ) : Port :=
  if X = 0 ∧ Y = 0 ∧ activeOut N P S 0 then .pos
  else if activeIn N P S X then
    if P X < Y ∧ Y ≤ X then .pos else if X < Y ∧ Y ≤ P X then .neg else .none
  else .none

private def northPort (N : ℕ) (P S : ℕ → ℕ) (X Y : ℕ) : Port :=
  if activeIn N P S X then
    if P X ≤ Y ∧ Y < X then .pos else if X ≤ Y ∧ Y < P X then .neg else .none
  else .none

private def portsOff (ho hi eqv ltYX ltXv ltvX ltPY ltYP : Bool) :
    Port × Port × Port × Port :=
  let w := if ho then (if ltYX && !ltvX then .pos else if ltvX && !ltYX then .neg else .none)
    else .none
  let e := if ho then (if ltYX && ltXv then .pos else if (eqv || ltvX) && !ltYX then .neg
    else .none) else .none
  let s := if hi then (if ltPY && ltYX then .pos else if !ltYX && !ltPY then .neg else .none)
    else .none
  let n := if hi then (if !ltYP && ltYX then .pos else if !ltYX && ltYP then .neg else .none)
    else .none
  (w, e, s, n)

private def validOff (ho hi eqv _ltYX ltXv ltvX ltPY ltYP : Bool) : Bool :=
  (if eqv then !ltXv && !ltvX else ltXv != ltvX) &&
  (!(ltPY && ltYP)) &&
  (!(ho && eqv) || hi) &&
  (!hi || (if ho && eqv then !ltPY && !ltYP else ltPY != ltYP))

private lemma tilePorts_tileKindOff_check (ho hi eqv ltYX ltXv ltvX ltPY ltYP : Bool) :
    (!validOff ho hi eqv ltYX ltXv ltvX ltPY ltYP) ||
      decide (tilePorts (tileKindOff ho hi eqv ltYX ltXv ltvX ltPY ltYP) =
        portsOff ho hi eqv ltYX ltXv ltvX ltPY ltYP) = true := by
  revert ho hi eqv ltYX ltXv ltvX ltPY ltYP
  decide

private lemma tilePorts_tileKind {N : ℕ} {P S : ℕ → ℕ} {X Y : ℕ}
    (hX : X < N) (hY : Y < N) :
    tilePorts (tileKind N P S X Y) =
      (westPort N P S X Y, eastPort N P S X Y, southPort N P S X Y, northPort N P S X Y) := by
  unfold tileKind
  by_cases hxy : X = Y
  · subst hxy
    unfold westPort eastPort southPort northPort
    simp only [↓reduceIte, tileKindDiag]
    by_cases hz : X = 0
    · subst hz
      have hi0 : activeIn N P S 0 = false := by simp [activeIn]
      rw [hi0]
      rcases ho0 : activeOut N P S 0 with _ | _
      · simp [tilePorts]
      · have hpos : 0 < S 0 := Nat.pos_of_ne_zero (of_decide_eq_true ho0).2.2.1
        simp [hpos, tilePorts]
    · have hS (h : activeOut N P S X = true) : S X < X ∨ X < S X :=
        lt_or_gt_of_ne (of_decide_eq_true h).2.1
      have hP (h : activeIn N P S X = true) : P X < X ∨ X < P X :=
        lt_or_gt_of_ne (of_decide_eq_true h).2.1
      rcases hi : activeIn N P S X with _ | _ <;> rcases ho : activeOut N P S X with _ | _
      · simp [hz, tilePorts]
      · rcases hS ho with h | h <;> simp [hz, h, Nat.not_lt.mpr h.le, tilePorts]
      · rcases hP hi with h | h <;> simp [hz, h, Nat.not_lt.mpr h.le, tilePorts]
      · rcases hS ho with hs | hs <;> rcases hP hi with hp | hp <;>
          simp [hz, hs, hp, Nat.not_lt.mpr hs.le, Nat.not_lt.mpr hp.le, tilePorts]
  · simp only [hxy, ↓reduceIte]
    have hval : validOff (activeOut N P S Y) (activeIn N P S X) (decide (S Y = X))
        (decide (Y < X)) (decide (X < S Y)) (decide (S Y < X))
        (decide (P X < Y)) (decide (Y < P X)) = true := by
      simp only [validOff, Bool.and_eq_true, Bool.not_eq_true']
      refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
      · rcases Nat.lt_trichotomy (S Y) X with hlt | heq | hgt
        · simp [hlt, Nat.ne_of_lt hlt, Nat.not_lt.mpr hlt.le]
        · simp [heq]
        · simp [hgt, Nat.ne_of_gt hgt, Nat.not_lt.mpr hgt.le]
      · rcases Nat.lt_trichotomy (P X) Y with hlt | heq | hgt
        · simp [hlt, Nat.not_lt.mpr hlt.le]
        · simp [heq]
        · simp [hgt, Nat.not_lt.mpr hgt.le]
      · by_cases hboth : activeOut N P S Y = true ∧ S Y = X
        · have ⟨hi', _⟩ := activeIn_of_activeOut hY hboth.1
          rw [hboth.2] at hi'
          simp [hi']
        · cases ho : activeOut N P S Y <;> by_cases hs : S Y = X <;> simp_all
      · rcases hi : activeIn N P S X with _ | _
        · simp
        · simp only [Bool.not_true, Bool.false_or]
          by_cases hboth : activeOut N P S Y = true ∧ S Y = X
          · have hpx : P X = Y := by
              have ⟨_, hp⟩ := activeIn_of_activeOut hY hboth.1
              rw [← hboth.2, hp]
            simp [hboth.1, hboth.2, hpx]
          · have hne : P X ≠ Y := by
              intro hpx
              have ⟨ho', hs'⟩ := activeOut_of_activeIn hX hi
              exact hboth ⟨hpx ▸ ho', hpx ▸ hs'⟩
            have hnot' : ¬(activeOut N P S Y = true ∧ decide (S Y = X) = true) := by
              simp only [decide_eq_true_eq]; exact hboth
            simp only [hnot', ↓reduceIte]
            rcases Nat.lt_trichotomy (P X) Y with hlt | heq | hgt
            · simp [hlt, Nat.not_lt.mpr hlt.le]
            · exact absurd heq hne
            · simp [hgt, Nat.not_lt.mpr hgt.le]
    have hchk := tilePorts_tileKindOff_check (activeOut N P S Y) (activeIn N P S X)
      (decide (S Y = X)) (decide (Y < X)) (decide (X < S Y)) (decide (S Y < X))
      (decide (P X < Y)) (decide (Y < P X))
    simp only [hval, Bool.not_true, Bool.false_or, decide_eq_true_eq] at hchk
    rw [hchk]
    simp only [portsOff, westPort, eastPort, southPort, northPort]
    have h0 : ¬ (X = 0 ∧ Y = 0 ∧ activeOut N P S 0 = true) := by
      rintro ⟨rfl, rfl, _⟩; exact hxy rfl
    simp only [h0, ↓reduceIte]
    cases activeOut N P S Y <;> cases activeIn N P S X
    · rfl
    · refine Prod.ext rfl (Prod.ext rfl (Prod.ext ?_ ?_)) <;>
        simp only [↓reduceIte] <;> split_ifs <;>
        first | rfl | (simp only [Bool.and_eq_true, Bool.not_eq_true',
          decide_eq_true_eq, decide_eq_false_iff_not] at *; omega)
    · refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext rfl rfl)) <;>
        simp only [↓reduceIte] <;> split_ifs <;>
        first | rfl | (simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
          decide_eq_true_eq, decide_eq_false_iff_not] at *; omega)
    · refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_)) <;>
        simp only [↓reduceIte] <;> split_ifs <;>
        first | rfl | (simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
          decide_eq_true_eq, decide_eq_false_iff_not] at *; omega)

private lemma eastPort_eq_westPort (N : ℕ) (P S : ℕ → ℕ) (X Y : ℕ) :
    eastPort N P S X Y = westPort N P S (X + 1) Y := by
  unfold eastPort westPort
  cases activeOut N P S Y
  · rfl
  · simp only [↓reduceIte]; split_ifs <;> first | rfl | omega

private lemma northPort_eq_southPort (N : ℕ) (P S : ℕ → ℕ) (X Y : ℕ) :
    northPort N P S X Y = southPort N P S X (Y + 1) := by
  unfold northPort southPort
  have h0 : ¬ (X = 0 ∧ Y + 1 = 0 ∧ activeOut N P S 0 = true) := by omega
  simp only [h0, ↓reduceIte]
  cases activeIn N P S X
  · rfl
  · simp only [↓reduceIte]; split_ifs <;> first | rfl | omega

private lemma westPort_zero (N : ℕ) (P S : ℕ → ℕ) (Y : ℕ) :
    westPort N P S 0 Y = .none := by simp [westPort]

private lemma eastPort_top {N : ℕ} {P S : ℕ → ℕ} {Y : ℕ} (hY : Y < N) :
    eastPort N P S (N - 1) Y = .none := by
  unfold eastPort
  rcases ho : activeOut N P S Y with _ | _
  · rfl
  · have := (of_decide_eq_true ho).1
    simp only [↓reduceIte]; split_ifs <;> first | rfl | omega

private lemma northPort_top {N : ℕ} {P S : ℕ → ℕ} {X : ℕ} (hX : X < N) :
    northPort N P S X (N - 1) = .none := by
  unfold northPort
  rcases hi : activeIn N P S X with _ | _
  · rfl
  · have := (of_decide_eq_true hi).1
    simp only [↓reduceIte]; split_ifs <;> first | rfl | omega

private lemma southPort_zero (N : ℕ) (P S : ℕ → ℕ) (X : ℕ) :
    southPort N P S X 0 = if X = 0 ∧ activeOut N P S 0 = true then .pos else .none := by
  unfold southPort
  by_cases h : X = 0 ∧ activeOut N P S 0 = true <;> simp [h]

/-! ### Margin Strip and Global Grid Coloring -/

private def marginColor (ho0 : Bool) (x y : ℕ) : Fin 3 :=
  if y = 0 then 2
  else if x = 0 then 1
  else if ho0 then
    if y = 1 ∧ x ≤ 23 then 1
    else if y = 1 ∧ x = 24 then 2
    else if 2 ≤ y ∧ y ≤ 16 ∧ x = 23 then 1
    else if 2 ≤ y ∧ y ≤ 16 ∧ x = 24 then 2
    else 0
  else 0

private lemma margin_no_panchromatic :
    ((List.range 26).all fun x ↦ (List.range 16).all fun y ↦
      cellNotPanchromatic (fun p ↦ marginColor true p.1 p.2) x y) = true := by
  decide

private lemma panchromatic_marginColor_imp {ho0 : Bool} {x y : ℕ}
    (hx : x < 26) (hy : y < 16)
    (hp : PanchromaticSquare (fun p ↦ marginColor ho0 p.1 p.2) x y) : ho0 = false := by
  cases ho0
  · rfl
  · exact absurd hp (not_panchromatic_of_all_range margin_no_panchromatic hx hy)

/-- Tail-channel coloring in the lower-left margin connecting the entrance to tile `(0, 0)`. -/
def marginTailColor (ho0 : Bool) (x y : ℕ) : Fin 3 :=
  if ho0 then
    if y = 1 ∧ x ≤ 23 then 1
    else if y = 1 ∧ x = 24 then 2
    else if 2 ≤ y ∧ y < 16 ∧ x = 23 then 1
    else if 2 ≤ y ∧ y < 16 ∧ x = 24 then 2
    else 0
  else 0

theorem marginTailColor_def (ho0 : Bool) (x y : ℕ) :
    marginTailColor ho0 x y =
      if ho0 then
        if y = 1 ∧ x ≤ 23 then 1
        else if y = 1 ∧ x = 24 then 2
        else if 2 ≤ y ∧ y < 16 ∧ x = 23 then 1
        else if 2 ≤ y ∧ y < 16 ∧ x = 24 then 2
        else 0
      else 0 := by rfl

/-- Interior coloring of the grid `[1, M - 1]^2` for bounded directed graph `(N, P, S)`. -/
def graphInteriorColor (N : ℕ) (P S : ℕ → ℕ) (x y : ℕ) : Fin 3 :=
  if 16 ≤ x ∧ x < 16 * (N + 1) ∧ 16 ≤ y ∧ y < 16 * (N + 1) then
    tileColor (tileKind N P S (x / 16 - 1) (y / 16 - 1)) (x % 16) (y % 16)
  else marginTailColor (activeOut N P S 0) x y

theorem graphInteriorColor_def (N : ℕ) (P S : ℕ → ℕ) (x y : ℕ) :
    graphInteriorColor N P S x y =
      if 16 ≤ x ∧ x < 16 * (N + 1) ∧ 16 ≤ y ∧ y < 16 * (N + 1) then
        tileColor (tileKind N P S (x / 16 - 1) (y / 16 - 1)) (x % 16) (y % 16)
      else marginTailColor (activeOut N P S 0) x y := by rfl

theorem tileColor_empty (dx dy : ℕ) : tileColor .empty dx dy = 0 := by rfl

/-- Global Sperner coloring of `{0, ..., M}^2` embedding the directed graph `(N, P, S)`. -/
def graphColor (N : ℕ) (P S : ℕ → ℕ) (M : ℕ) (p : ℕ × ℕ) : Fin 3 :=
  if p.1 = 0 ∨ p.2 = 0 ∨ p.1 = M ∨ p.2 = M then boundaryColor p
  else graphInteriorColor N P S p.1 p.2

/-- Definitional formula for `graphColor`. -/
theorem graphColor_def (N : ℕ) (P S : ℕ → ℕ) (M : ℕ) (p : ℕ × ℕ) :
    graphColor N P S M p =
      if p.1 = 0 ∨ p.2 = 0 ∨ p.1 = M ∨ p.2 = M then boundaryColor p
      else graphInteriorColor N P S p.1 p.2 := by rfl

private lemma graphColor_eq_tile {N : ℕ} {P S : ℕ → ℕ} {M x y : ℕ}
    (hM : 16 * (N + 1) ≤ M)
    (hx0 : 16 ≤ x) (hx1 : x < 16 * (N + 1)) (hy0 : 16 ≤ y) (hy1 : y < 16 * (N + 1)) :
    graphColor N P S M (x, y) =
      tileColor (tileKind N P S (x / 16 - 1) (y / 16 - 1)) (x % 16) (y % 16) := by
  have hbd : ¬(x = 0 ∨ y = 0 ∨ x = M ∨ y = M) := by omega
  simp [graphColor, graphInteriorColor, hbd, hx0, hx1, hy0, hy1]

private lemma graphColor_east_edge {N : ℕ} {P S : ℕ → ℕ} {M y : ℕ}
    (hN : 1 ≤ N) (hM : 16 * (N + 1) ≤ M) (hy0 : 16 ≤ y) (hy1 : y < 16 * (N + 1)) :
    graphColor N P S M (16 * (N + 1) - 1, y) = 0 := by
  have hbnd : 16 ≤ 16 * (N + 1) - 1 ∧ 16 * (N + 1) - 1 < 16 * (N + 1) ∧
      y / 16 - 1 < N ∧ N - 1 < N := by omega
  have hdiv : (16 * (N + 1) - 1) / 16 - 1 = N - 1 := by omega
  have hmod : (16 * (N + 1) - 1) % 16 = 15 := by omega
  rw [graphColor_eq_tile hM hbnd.1 hbnd.2.1 hy0 hy1, hdiv, hmod,
    tileColor_east (Nat.mod_lt y (by decide)), tilePorts_tileKind hbnd.2.2.2 hbnd.2.2.1,
    eastPort_top hbnd.2.2.1]
  rfl

private lemma graphColor_north_edge {N : ℕ} {P S : ℕ → ℕ} {M x : ℕ}
    (hN : 1 ≤ N) (hM : 16 * (N + 1) ≤ M) (hx0 : 16 ≤ x) (hx1 : x < 16 * (N + 1)) :
    graphColor N P S M (x, 16 * (N + 1) - 1) = 0 := by
  have hbnd : 16 ≤ 16 * (N + 1) - 1 ∧ 16 * (N + 1) - 1 < 16 * (N + 1) ∧
      x / 16 - 1 < N ∧ N - 1 < N := by omega
  have hdiv : (16 * (N + 1) - 1) / 16 - 1 = N - 1 := by omega
  have hmod : (16 * (N + 1) - 1) % 16 = 15 := by omega
  rw [graphColor_eq_tile hM hx0 hx1 hbnd.1 hbnd.2.1, hdiv, hmod,
    tileColor_north (Nat.mod_lt x (by decide)), tilePorts_tileKind hbnd.2.2.1 hbnd.2.2.2,
    northPort_top hbnd.2.2.1]
  rfl

private lemma graphColor_west_edge {N : ℕ} {P S : ℕ → ℕ} {M y : ℕ}
    (hN : 1 ≤ N) (hM : 16 * (N + 1) ≤ M) (hy0 : 16 ≤ y) (hy1 : y < 16 * (N + 1)) :
    graphColor N P S M (16, y) = 0 := by
  have hbnd : 16 < 16 * (N + 1) ∧ y / 16 - 1 < N := by omega
  rw [graphColor_eq_tile hM le_rfl hbnd.1 hy0 hy1, tileColor_west (Nat.mod_lt y (by decide)),
    tilePorts_tileKind hN hbnd.2, westPort_zero]
  rfl

private lemma graphColor_south_edge {N : ℕ} {P S : ℕ → ℕ} {M x : ℕ}
    (hN : 1 ≤ N) (hM : 16 * (N + 1) ≤ M) (hx0 : 16 ≤ x) (hx1 : x < 16 * (N + 1)) :
    graphColor N P S M (x, 16) =
      if activeOut N P S 0 then (if x = 23 then 1 else if x = 24 then 2 else 0) else 0 := by
  have hbnd : 16 < 16 * (N + 1) ∧ x / 16 - 1 < N := by omega
  rw [graphColor_eq_tile hM hx0 hx1 le_rfl hbnd.1, tileColor_south (Nat.mod_lt x (by decide)),
    tilePorts_tileKind hbnd.2 hN, southPort_zero]
  by_cases hX0 : x / 16 - 1 = 0
  · have hm : (x % 16 = 7 ↔ x = 23) ∧ (x % 16 = 8 ↔ x = 24) := by omega
    cases activeOut N P S 0 <;> simp [hX0, portColorV, hm.1, hm.2]
  · have hnot : x ≠ 23 ∧ x ≠ 24 := by omega
    cases activeOut N P S 0 <;> simp [hX0, portColorV, hnot.1, hnot.2]

private lemma graphColor_eq_marginColor {N : ℕ} {P S : ℕ → ℕ} {M x y : ℕ}
    (hN : 1 ≤ N) (hM : 16 * (N + 1) ≤ M) (hx : x ≤ 26) (hy : y ≤ 16) :
    graphColor N P S M (x, y) = marginColor (activeOut N P S 0) x y := by
  have hxltM : x < M := by omega
  have hyltM : y < M := by omega
  by_cases hy0 : y = 0
  · subst hy0; simp [graphColor, marginColor, boundaryColor]
  · by_cases hx0 : x = 0
    · subst hx0; simp [graphColor, marginColor, boundaryColor, hy0]
    · by_cases hy16 : y = 16
      · subst hy16
        by_cases hx16 : 16 ≤ x
        · have hx1 : x < 16 * (N + 1) := by omega
          rw [graphColor_south_edge hN hM hx16 hx1]
          by_cases ho : activeOut N P S 0
          · by_cases h23 : x = 23 <;> by_cases h24 : x = 24 <;>
              simp [marginColor, hx0, ho, h23, h24]
          · simp [marginColor, hx0, ho]
        · have hx23 : x ≠ 23 := by omega
          have hx24 : x ≠ 24 := by omega
          simp [graphColor, graphInteriorColor, marginTailColor, marginColor, hx0, hxltM.ne,
            hyltM.ne, hx16, hx23, hx24]
      · have hy15 : y < 16 := by omega
        have hnot : ¬ (16 ≤ x ∧ x < 16 * (N + 1) ∧ 16 ≤ y ∧ y < 16 * (N + 1)) := by omega
        simp [graphColor, graphInteriorColor, marginTailColor, marginColor, hx0, hy0, hxltM.ne,
          hyltM.ne, hnot, hy15, hy15.le]

private lemma graphColor_outer_twoColors {N : ℕ} {P S : ℕ → ℕ} {M x y : ℕ}
    (hN : 1 ≤ N) (hM : 16 * (N + 1) ≤ M)
    (hhi : 16 * (N + 1) - 1 ≤ x ∨ 16 * (N + 1) - 1 ≤ y) :
    graphColor N P S M (x, y) = 0 ∨ (y = 0 ∧ graphColor N P S M (x, y) = 2) ∨
      (x = 0 ∧ y ≠ 0 ∧ graphColor N P S M (x, y) = 1) := by
  have hM0 : M ≠ 0 := by omega
  by_cases hy0 : y = 0
  · right; left; exact ⟨hy0, by simp [graphColor, hy0, boundaryColor]⟩
  · by_cases hx0 : x = 0
    · right; right; exact ⟨hx0, hy0, by simp [graphColor, hx0, hy0, boundaryColor]⟩
    · left
      by_cases hxM : x = M
      · simp [graphColor, hxM, hM0, hy0, boundaryColor]
      · by_cases hyM : y = M
        · simp [graphColor, hyM, hM0, hx0, boundaryColor]
        · by_cases hin : 16 ≤ x ∧ x < 16 * (N + 1) ∧ 16 ≤ y ∧ y < 16 * (N + 1)
          · rcases hhi with hxhi | hyhi
            · have hxedge : x = 16 * (N + 1) - 1 := by omega
              rw [hxedge]; exact graphColor_east_edge hN hM hin.2.2.1 hin.2.2.2
            · have hyedge : y = 16 * (N + 1) - 1 := by omega
              rw [hyedge]; exact graphColor_north_edge hN hM hin.1 hin.2.1
          · simp only [graphColor, graphInteriorColor, marginTailColor, hx0, hy0, hxM, hyM,
              or_self, ↓reduceIte, hin]
            rcases hhi with hxhi | hyhi
            · have hx25 : 25 ≤ x := by omega
              split_ifs <;> first | rfl | omega
            · have hy16 : 16 ≤ y := by omega
              split_ifs <;> first | rfl | omega

private lemma not_panchromatic_of_twoColors {c : ℕ × ℕ → Fin 3} {x y : ℕ}
    (a : Fin 3) (h00 : c (x, y) ≠ a) (h10 : c (x + 1, y) ≠ a)
    (h01 : c (x, y + 1) ≠ a) (h11 : c (x + 1, y + 1) ≠ a) : ¬PanchromaticSquare c x y := fun hp ↦ by
  rcases hp a with h | h | h | h
  · exact h00 h
  · exact h10 h
  · exact h01 h
  · exact h11 h

private lemma not_panchromatic_of_two_values {c : ℕ × ℕ → Fin 3} {x y : ℕ}
    (h1 : c (x, y) = c (x + 1, y) ∧ c (x, y + 1) = c (x + 1, y + 1) ∨
          c (x, y) = c (x, y + 1) ∧ c (x + 1, y) = c (x + 1, y + 1)) :
    ¬PanchromaticSquare c x y := fun hp ↦ by
  rcases h1 with ⟨ha, hb⟩ | ⟨ha, hb⟩
  · have h0 := hp 0; have h1' := hp 1; have h2 := hp 2
    rw [ha, hb] at h0 h1' h2
    generalize c (x + 1, y) = u at h0 h1' h2
    generalize c (x + 1, y + 1) = v at h0 h1' h2
    fin_cases u <;> fin_cases v <;> simp at h0 h1' h2
  · have h0 := hp 0; have h1' := hp 1; have h2 := hp 2
    rw [ha, hb] at h0 h1' h2
    generalize c (x, y + 1) = u at h0 h1' h2
    generalize c (x + 1, y + 1) = v at h0 h1' h2
    fin_cases u <;> fin_cases v <;> simp at h0 h1' h2

private lemma panchromatic_of_corner_congr {c₁ c₂ : ℕ × ℕ → Fin 3} {x y : ℕ}
    (h : ∀ dx ≤ 1, ∀ dy ≤ 1, c₁ (x + dx, y + dy) = c₂ (x + dx, y + dy))
    (hp : PanchromaticSquare c₁ x y) : PanchromaticSquare c₂ x y := fun a ↦ by
  have h00 := h 0 (by omega) 0 (by omega)
  have h10 := h 1 (by omega) 0 (by omega)
  have h01 := h 0 (by omega) 1 (by omega)
  have h11 := h 1 (by omega) 1 (by omega)
  simp only [add_zero] at h00 h10 h01
  simpa only [h00, h10, h01, h11] using hp a

private lemma not_panchromatic_outside_box {N : ℕ} {P S : ℕ → ℕ} {M x y : ℕ}
    (hN : 1 ≤ N) (hM : 16 * (N + 1) ≤ M)
    (hhi : 16 * (N + 1) - 1 ≤ x ∨ 16 * (N + 1) - 1 ≤ y) :
    ¬PanchromaticSquare (graphColor N P S M) x y := by
  by_cases hy0 : y = 0
  · have hne1 (dx dy : ℕ) : graphColor N P S M (x + dx, y + dy) ≠ 1 := by
      rcases graphColor_outer_twoColors hN hM (x := x + dx) (y := y + dy) (by omega) with
        h | ⟨_, h⟩ | ⟨hx0, _, _⟩
      · rw [h]; decide
      · rw [h]; decide
      · omega
    exact not_panchromatic_of_twoColors 1 (hne1 0 0) (hne1 1 0) (hne1 0 1) (hne1 1 1)
  · have hne2 (dx dy : ℕ) : graphColor N P S M (x + dx, y + dy) ≠ 2 := by
      rcases graphColor_outer_twoColors hN hM (x := x + dx) (y := y + dy) (by omega) with
        h | ⟨hy', _⟩ | ⟨_, _, h⟩
      · rw [h]; decide
      · omega
      · rw [h]; decide
    exact not_panchromatic_of_twoColors 2 (hne2 0 0) (hne2 1 0) (hne2 0 1) (hne2 1 1)

private lemma not_panchromatic_low_strip {N : ℕ} {P S : ℕ → ℕ} {M x y : ℕ}
    (hN : 1 ≤ N) (hM : 16 * (N + 1) ≤ M) (hxM : x < M) (hyM : y < M)
    (hlow : x < 16 ∨ y < 16) :
    x < 26 ∧ y < 16 ∧ activeOut N P S 0 = false ∨
      ¬PanchromaticSquare (graphColor N P S M) x y := by
  have hMne0 : M ≠ 0 := by omega
  by_cases hbox : x < 26 ∧ y < 16
  · by_cases hp : PanchromaticSquare (graphColor N P S M) x y
    · refine .inl ⟨hbox.1, hbox.2, panchromatic_marginColor_imp hbox.1 hbox.2 ?_⟩
      exact panchromatic_of_corner_congr
        (fun dx hdx dy hdy ↦ graphColor_eq_marginColor hN hM (by omega) (by omega)) hp
    · exact .inr hp
  · refine .inr ?_
    rcases hlow with hx16 | hy16
    · have hyge : 16 ≤ y := by omega
      have hne2 (dx dy : ℕ) (hdx : dx ≤ 1) (hdy : dy ≤ 1) :
          graphColor N P S M (x + dx, y + dy) ≠ 2 := by
        have hxneM : x + dx ≠ M := by omega
        have hyne0 : y + dy ≠ 0 := by omega
        by_cases hx0 : x + dx = 0
        · simp only [graphColor, boundaryColor, hx0, hyne0, true_or, ↓reduceIte]; decide
        · by_cases hyEqM : y + dy = M
          · simp only [graphColor, boundaryColor, hyEqM, hx0, hMne0, or_true, ↓reduceIte]; decide
          · by_cases hxEq16 : x + dx = 16
            · by_cases hyhi : y + dy < 16 * (N + 1)
              · rw [hxEq16, graphColor_west_edge hN hM (by omega) hyhi]; decide
              · simp only [graphColor, graphInteriorColor, marginTailColor, hx0, hyne0, hxneM,
                  hyEqM, or_self, ↓reduceIte, hyhi, and_false]
                split_ifs <;> first | decide | omega
            · have hnot : ¬ (16 ≤ x + dx ∧ x + dx < 16 * (N + 1) ∧
                  16 ≤ y + dy ∧ y + dy < 16 * (N + 1)) := by omega
              simp only [graphColor, graphInteriorColor, marginTailColor, hx0, hyne0, hxneM,
                hyEqM, or_self, ↓reduceIte, hnot]
              split_ifs <;> first | decide | omega
      exact not_panchromatic_of_twoColors 2
        (hne2 0 0 (by omega) (by omega)) (hne2 1 0 (by omega) (by omega))
        (hne2 0 1 (by omega) (by omega)) (hne2 1 1 (by omega) (by omega))
    · have hxge : 26 ≤ x := by omega
      have hne1 (dx dy : ℕ) (hdx : dx ≤ 1) (hdy : dy ≤ 1) :
          graphColor N P S M (x + dx, y + dy) ≠ 1 := by
        have hxne0 : x + dx ≠ 0 := by omega
        have hyneM : y + dy ≠ M := by omega
        by_cases hy0 : y + dy = 0
        · simp only [graphColor, boundaryColor, hy0, true_or, or_true, ↓reduceIte]; decide
        · by_cases hxEqM : x + dx = M
          · simp only [graphColor, boundaryColor, hxEqM, hy0, hMne0, true_or, or_true, ↓reduceIte]
            decide
          · by_cases hboth : y + dy = 16 ∧ x + dx < 16 * (N + 1)
            · have hxlo : 16 ≤ x + dx := by omega
              have hx23 : x + dx ≠ 23 := by omega
              have hx24 : x + dx ≠ 24 := by omega
              rw [hboth.1, graphColor_south_edge hN hM hxlo hboth.2]
              cases activeOut N P S 0 <;> simp [hx23, hx24]
            · have hnot : ¬ (16 ≤ x + dx ∧ x + dx < 16 * (N + 1) ∧
                  16 ≤ y + dy ∧ y + dy < 16 * (N + 1)) := by omega
              simp only [graphColor, graphInteriorColor, marginTailColor, hxne0, hy0, hxEqM,
                hyneM, or_self, ↓reduceIte, hnot]
              split_ifs <;> first | decide | omega
      exact not_panchromatic_of_twoColors 1
        (hne1 0 0 (by omega) (by omega)) (hne1 1 0 (by omega) (by omega))
        (hne1 0 1 (by omega) (by omega)) (hne1 1 1 (by omega) (by omega))

private lemma not_panchromatic_east_seam {N : ℕ} {P S : ℕ → ℕ} {M x y : ℕ}
    (hM : 16 * (N + 1) ≤ M)
    (hx0 : 16 ≤ x) (hx1 : x < 16 * (N + 1) - 1)
    (hy0 : 16 ≤ y) (hy1 : y < 16 * (N + 1) - 1)
    (hmod : x % 16 = 15) : ¬PanchromaticSquare (graphColor N P S M) x y := by
  have heq (y' : ℕ) (hy'0 : 16 ≤ y') (hy'1 : y' < 16 * (N + 1)) :
      graphColor N P S M (x, y') = graphColor N P S M (x + 1, y') := by
    rw [graphColor_eq_tile hM hx0 (by omega) hy'0 hy'1,
      graphColor_eq_tile hM (by omega) (by omega) hy'0 hy'1]
    have hY : y' / 16 - 1 < N := by omega
    have hmY : y' % 16 < 16 := Nat.mod_lt y' (by decide)
    rw [hmod, tileColor_east hmY, tilePorts_tileKind (by omega) hY,
      show (x + 1) / 16 - 1 = x / 16 - 1 + 1 by omega,
      show (x + 1) % 16 = 0 by omega,
      tileColor_west hmY, tilePorts_tileKind (by omega) hY, eastPort_eq_westPort]
  exact not_panchromatic_of_two_values
    (.inl ⟨heq y hy0 (by omega), heq (y + 1) (by omega) (by omega)⟩)

private lemma not_panchromatic_north_seam {N : ℕ} {P S : ℕ → ℕ} {M x y : ℕ}
    (hM : 16 * (N + 1) ≤ M)
    (hx0 : 16 ≤ x) (hx1 : x < 16 * (N + 1) - 1)
    (hy0 : 16 ≤ y) (hy1 : y < 16 * (N + 1) - 1)
    (hmod : y % 16 = 15) : ¬PanchromaticSquare (graphColor N P S M) x y := by
  have heq (x' : ℕ) (hx'0 : 16 ≤ x') (hx'1 : x' < 16 * (N + 1)) :
      graphColor N P S M (x', y) = graphColor N P S M (x', y + 1) := by
    rw [graphColor_eq_tile hM hx'0 hx'1 hy0 (by omega),
      graphColor_eq_tile hM hx'0 hx'1 (by omega) (by omega)]
    have hX : x' / 16 - 1 < N := by omega
    have hmX : x' % 16 < 16 := Nat.mod_lt x' (by decide)
    rw [hmod, tileColor_north hmX, tilePorts_tileKind hX (by omega),
      show (y + 1) / 16 - 1 = y / 16 - 1 + 1 by omega,
      show (y + 1) % 16 = 0 by omega,
      tileColor_south hmX, tilePorts_tileKind hX (by omega), northPort_eq_southPort]
  exact not_panchromatic_of_two_values
    (.inr ⟨heq x hx0 (by omega), heq (x + 1) (by omega) (by omega)⟩)

private lemma tileKindOff_isCap_false (a b c d e f g h : Bool) :
    (tileKindOff a b c d e f g h).isCap = false := by revert a b c d e f g h; decide

private lemma tileKindDiag_zero_isCap_false (ho0 a b : Bool) :
    (tileKindDiag ho0 ho0 false a b true).isCap = false := by revert ho0 a b; decide

private lemma tileKindDiag_diag_isCap_false (ho0 b0 a b : Bool) :
    (tileKindDiag ho0 b0 b0 a b false).isCap = false := by revert ho0 b0 a b; decide

private lemma isCap_imp {N : ℕ} {P S : ℕ → ℕ} {X Y : ℕ}
    (hcap : (tileKind N P S X Y).isCap = true) :
    X = Y ∧ X ≠ 0 ∧ activeIn N P S X ≠ activeOut N P S X := by
  by_cases hxy : X = Y
  · subst hxy
    have hne0 : X ≠ 0 := by
      rintro rfl
      have hi0 : activeIn N P S 0 = false := by simp [activeIn]
      simp only [tileKind, ↓reduceIte, hi0, decide_true, tileKindDiag_zero_isCap_false] at hcap
      cases hcap
    refine ⟨rfl, hne0, fun heq ↦ ?_⟩
    simp only [tileKind, ↓reduceIte, decide_eq_false hne0, ← heq,
      tileKindDiag_diag_isCap_false] at hcap
    cases hcap
  · simp only [tileKind, hxy, ↓reduceIte, tileKindOff_isCap_false] at hcap; cases hcap

/-- **Signed-bank tile soundness (panchromatic unit square)**: every panchromatic unit square
`[x, x + 1] × [y, y + 1]` of `graphColor N P S M` inside `{0, ..., M}^2` either witnesses
`activeOut N P S 0 = false` or lies inside a diagonal cap tile `(X, X)` representing an
unbalanced nonzero vertex `X < N`. -/
theorem panchromaticSquare_graphColor_imp {N : ℕ} {P S : ℕ → ℕ} {M x y : ℕ}
    (hN : 1 ≤ N) (hM : 16 * (N + 1) ≤ M) (hxM : x < M) (hyM : y < M)
    (hp : PanchromaticSquare (graphColor N P S M) x y) :
    (x < 26 ∧ y < 16 ∧ activeOut N P S 0 = false) ∨
      (16 ≤ x ∧ x < 16 * (N + 1) - 1 ∧ x % 16 < 15 ∧
        16 ≤ y ∧ y < 16 * (N + 1) - 1 ∧ y % 16 < 15 ∧
        let X := x / 16 - 1
        X < N ∧ X ≠ 0 ∧ activeIn N P S X ≠ activeOut N P S X) := by
  by_cases hhi : 16 * (N + 1) - 1 ≤ x ∨ 16 * (N + 1) - 1 ≤ y
  · exact absurd hp (not_panchromatic_outside_box hN hM hhi)
  · by_cases hlow : x < 16 ∨ y < 16
    · rcases not_panchromatic_low_strip hN hM hxM hyM hlow with h | h
      · exact .inl h
      · exact absurd hp h
    · have hx0 : 16 ≤ x := by omega
      have hx1 : x < 16 * (N + 1) - 1 := by omega
      have hy0 : 16 ≤ y := by omega
      have hy1 : y < 16 * (N + 1) - 1 := by omega
      by_cases hxm : x % 16 = 15
      · exact absurd hp (not_panchromatic_east_seam hM hx0 hx1 hy0 hy1 hxm)
      · by_cases hym : y % 16 = 15
        · exact absurd hp (not_panchromatic_north_seam hM hx0 hx1 hy0 hy1 hym)
        · have hxm15 : x % 16 < 15 := by omega
          have hym15 : y % 16 < 15 := by omega
          let X := x / 16 - 1; let Y := y / 16 - 1
          have hcorner (dx dy : ℕ) (hdx : dx ≤ 1) (hdy : dy ≤ 1) :
              graphColor N P S M (x + dx, y + dy) =
                tileColor (tileKind N P S X Y) (x % 16 + dx) (y % 16 + dy) := by
            rw [graphColor_eq_tile hM (by omega) (by omega) (by omega) (by omega)]
            have hXeq : (x + dx) / 16 - 1 = X := by omega
            have hYeq : (y + dy) / 16 - 1 = Y := by omega
            have hux : (x + dx) % 16 = x % 16 + dx := by omega
            have huy : (y + dy) % 16 = y % 16 + dy := by omega
            rw [hXeq, hYeq, hux, huy]
          have hp' : PanchromaticSquare (fun p ↦ tileColor (tileKind N P S X Y) p.1 p.2)
              (x % 16) (y % 16) := by
            intro a
            have ha := hp a
            have h00 := hcorner 0 0 (by omega) (by omega)
            have h10 := hcorner 1 0 (by omega) (by omega)
            have h01 := hcorner 0 1 (by omega) (by omega)
            have h11 := hcorner 1 1 (by omega) (by omega)
            simp only [add_zero] at h00 h10 h01
            simpa only [h00, h10, h01, h11] using ha
          have hcap := isCap_of_panchromatic_tileColor hxm15 hym15 hp'
          obtain ⟨_, hne0, hneq⟩ := isCap_imp hcap
          exact .inr ⟨hx0, hx1, hxm15, hy0, hy1, hym15, by omega, hne0, hneq⟩

/-- **Signed-bank tile soundness**: every trichromatic triangle of `graphColor N P S M` inside
`{0, ..., M}^2` either witnesses `activeOut N P S 0 = false` or lies inside a diagonal cap tile
`(X, X)` representing an unbalanced nonzero vertex `X < N`. -/
theorem trichromatic_graphColor_imp {N : ℕ} {P S : ℕ → ℕ} {M : ℕ} {t : GridTriangle}
    (hN : 1 ≤ N) (hM : 16 * (N + 1) ≤ M) (htx : t.x < M) (hty : t.y < M)
    (htri : Trichromatic (graphColor N P S M) t) :
    (t.x < 26 ∧ t.y < 16 ∧ activeOut N P S 0 = false) ∨
      (16 ≤ t.x ∧ t.x < 16 * (N + 1) - 1 ∧ t.x % 16 < 15 ∧
        16 ≤ t.y ∧ t.y < 16 * (N + 1) - 1 ∧ t.y % 16 < 15 ∧
        let X := t.x / 16 - 1
        X < N ∧ X ≠ 0 ∧ activeIn N P S X ≠ activeOut N P S X) :=
  panchromaticSquare_graphColor_imp hN hM htx hty (panchromaticSquare_of_trichromatic htri)

/-! ### Bridge to `Computability.IsEndOfTheLineSolution` -/

/-- LSB-first `n`-bit vector representation of a natural number `u`. -/
def natToBits (n u : ℕ) : Fin n → Bool := fun i ↦ u.testBit i.1

/-- Natural number decoded from an LSB-first `n`-bit vector `v : Fin n → Bool`. -/
def bitsToNat (n : ℕ) (v : Fin n → Bool) : ℕ :=
  ∑ i : Fin n, if v i then 2 ^ i.1 else 0

/-- Definitional formula for `natToBits`. -/
theorem natToBits_def (n u : ℕ) (i : Fin n) : natToBits n u i = u.testBit i.1 := by rfl

/-- Definitional formula for `bitsToNat`. -/
theorem bitsToNat_def (n : ℕ) (v : Fin n → Bool) :
    bitsToNat n v = ∑ i : Fin n, if v i then 2 ^ i.1 else 0 := by rfl

/-- `bitsToNat n v` is strictly below `2 ^ n`. -/
theorem bitsToNat_lt (n : ℕ) (v : Fin n → Bool) : bitsToNat n v < 2 ^ n := by
  induction n with
  | zero => simp [bitsToNat]
  | succ k ih =>
    rw [bitsToNat, Fin.sum_univ_castSucc]
    have hprev : (∑ i : Fin k, if v i.castSucc then 2 ^ i.1 else 0) < 2 ^ k :=
      ih (fun i ↦ v i.castSucc)
    have hlast : (if v (Fin.last k) then 2 ^ k else 0) ≤ 2 ^ k := by split_ifs <;> omega
    have hpow : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by ring
    simp only [Fin.val_castSucc, Fin.val_last] at *
    omega

/-- `natToBits` is a left inverse to `bitsToNat`. -/
theorem natToBits_bitsToNat (n : ℕ) (v : Fin n → Bool) :
    natToBits n (bitsToNat n v) = v := by
  induction n with
  | zero => ext i; exact Fin.elim0 i
  | succ k ih =>
    ext ⟨j, hj⟩
    rw [natToBits_def, bitsToNat, Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    set s := ∑ i : Fin k, if v i.castSucc then 2 ^ i.1 else 0
    have hs : s < 2 ^ k := bitsToNat_lt k (fun i ↦ v i.castSucc)
    by_cases hjk : j < k
    · have hih := congrFun (ih (fun i ↦ v i.castSucc)) ⟨j, hjk⟩
      simp only [natToBits_def, bitsToNat] at hih
      cases hv : v (Fin.last k)
      · simp only [Bool.false_eq_true, ↓reduceIte, add_zero]
        exact hih
      · simp only [↓reduceIte]
        have htb : (s + 2 ^ k).testBit j = s.testBit j := by
          rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
          have hpow : 2 ^ k = 2 ^ j * (2 * 2 ^ (k - j - 1)) := by
            rw [← pow_succ', ← Nat.pow_add]; congr 1; omega
          rw [hpow, mul_comm (2 ^ j), Nat.add_mul_div_right _ _ (Nat.two_pow_pos j),
            Nat.add_mul_mod_self_left]
        rw [htb]
        exact hih
    · have hjeq : j = k := by omega
      subst j
      have hlo : s.testBit k = false := Nat.testBit_lt_two_pow hs
      have hfin : (⟨k, hj⟩ : Fin (k + 1)) = Fin.last k := Fin.ext rfl
      rw [hfin]
      cases hv : v (Fin.last k)
      · simp only [Bool.false_eq_true, ↓reduceIte, add_zero]
        exact hlo
      · simp only [↓reduceIte]
        rw [Nat.testBit_eq_decide_div_mod_eq]
        have hdiv : (s + 2 ^ k) / 2 ^ k = 1 := by
          rw [Nat.add_div_right _ (Nat.two_pow_pos k), Nat.div_eq_of_lt hs]
        rw [hdiv]; rfl

/-- `bitsToNat` is a left inverse to `natToBits` for `u < 2 ^ n`. -/
theorem bitsToNat_natToBits {n u : ℕ} (hu : u < 2 ^ n) :
    bitsToNat n (natToBits n u) = u := by
  apply Nat.eq_of_testBit_eq
  intro j
  by_cases hj : j < n
  · have h := congrFun (natToBits_bitsToNat n (natToBits n u)) ⟨j, hj⟩
    simpa [natToBits_def] using h
  · have hle : 2 ^ n ≤ 2 ^ j := Nat.pow_le_pow_right (by decide) (by omega)
    rw [Nat.testBit_lt_two_pow ((bitsToNat_lt n _).trans_le hle),
      Nat.testBit_lt_two_pow (hu.trans_le hle)]

/-- `bitsToNat n v = 0` iff `v = zeroVertex`. -/
theorem bitsToNat_eq_zero_iff (n : ℕ) (v : Fin n → Bool) :
    bitsToNat n v = 0 ↔ v = zeroVertex := by
  constructor
  · intro h
    rw [← natToBits_bitsToNat n v, h]
    ext i; simp [natToBits_def, zeroVertex_apply]
  · intro h; subst h; simp [bitsToNat, zeroVertex_apply]

/-- Evaluates a `MultiCircuit n n` as a function `ℕ → ℕ` via LSB-first `n`-bit encoding. -/
def evalCircuitNat {n : ℕ} (C : MultiCircuit n n) (u : ℕ) : ℕ :=
  bitsToNat n (C.eval (natToBits n u))

/-- Definitional formula for `evalCircuitNat`. -/
theorem evalCircuitNat_def {n : ℕ} (C : MultiCircuit n n) (u : ℕ) :
    evalCircuitNat C u = bitsToNat n (C.eval (natToBits n u)) := by rfl

/-- If `0^n` is NOT already an `EndOfTheLine` solution of `I` (so `0^n` is a degree-`(0, 1)`
source), then any panchromatic unit square `[x, x + 1] × [y, y + 1]` of `graphColor` on
`{0, ..., 2 ^ (I.dim + 5) - 1}^2` yields a valid `IsEndOfTheLineSolution I` witness at
`X = x / 16 - 1`. -/
theorem panchromaticSquare_imp_isEndOfTheLineSolution (I : EndOfTheLineInstance)
    (h0not : ¬ IsEndOfTheLineSolution I (List.replicate I.dim false))
    {x y : ℕ} (hx : x < 2 ^ (I.dim + 5) - 1) (hy : y < 2 ^ (I.dim + 5) - 1)
    (hp : PanchromaticSquare
      (graphColor (2 ^ I.dim) (evalCircuitNat I.predCircuit) (evalCircuitNat I.succCircuit)
        (2 ^ (I.dim + 5) - 1)) x y) :
    IsEndOfTheLineSolution I ((List.finRange I.dim).map (natToBits I.dim (x / 16 - 1))) := by
  set n := I.dim
  set N := 2 ^ n
  set M := 2 ^ (n + 5) - 1
  set P := evalCircuitNat I.predCircuit
  set S := evalCircuitNat I.succCircuit
  have h0_src : (outNeighbor? I zeroVertex).isSome ∧ (inNeighbor? I zeroVertex).isNone := by
    by_contra h
    apply h0not
    rw [isEndOfTheLineSolution_iff]
    refine ⟨List.length_replicate, Or.inl ⟨?_, h⟩⟩
    ext i
    rw [List.getD_eq_getElem?_getD, List.getElem?_replicate]
    rw [zeroVertex_apply]; split_ifs <;> rfl
  have hN1 : 1 ≤ N := Nat.one_le_two_pow
  have hM : 16 * (N + 1) ≤ M := by
    have hN2 : 2 ≤ N := by
      have hn1 : 1 ≤ n := I.one_le_dim
      calc (2 : ℕ) = 2 ^ 1 := by decide
        _ ≤ 2 ^ n := Nat.pow_le_pow_right (by decide) hn1
    have hpow : 2 ^ (n + 5) = 32 * N := by simp only [N, Nat.pow_add]; ring
    omega
  have hS_lt (u : ℕ) : S u < N := bitsToNat_lt n _
  have hP_lt (u : ℕ) : P u < N := bitsToNat_lt n _
  have hno_in0 : ∀ u : Fin n → Bool, I.succCircuit.eval u = zeroVertex →
      I.predCircuit.eval zeroVertex = u → u = zeroVertex := by
    intro u hsu hpu
    by_contra hne
    have his : (inNeighbor? I zeroVertex).isSome = true :=
      (isSome_inNeighbor?_iff I zeroVertex).mpr ⟨by rw [hpu]; exact hne, by rw [hpu]; exact hsu⟩
    rw [Option.isNone_iff_eq_none.mp h0_src.2] at his
    cases his
  have hactOut_iff {u : ℕ} (hu : u < N) :
      activeOut N P S u = (outNeighbor? I (natToBits n u)).isSome := by
    rw [Bool.eq_iff_iff, activeOut, decide_eq_true_eq, isSome_outNeighbor?_iff]
    have hSu_bits : natToBits n (S u) = I.succCircuit.eval (natToBits n u) :=
      natToBits_bitsToNat n _
    constructor
    · rintro ⟨_, hne, _, hp⟩
      refine ⟨fun heq ↦ hne ?_, ?_⟩
      · change evalCircuitNat I.succCircuit u = u
        rw [evalCircuitNat_def, heq, bitsToNat_natToBits hu]
      · have hp' : bitsToNat n (I.predCircuit.eval (natToBits n (S u))) = u := hp
        rw [← hSu_bits, ← natToBits_bitsToNat n (I.predCircuit.eval (natToBits n (S u))), hp']
    · rintro ⟨hne, hp⟩
      refine ⟨hS_lt u, fun heq ↦ hne (by rw [← hSu_bits, heq]), fun hsz ↦ ?_, ?_⟩
      · have hsu0 : I.succCircuit.eval (natToBits n u) = zeroVertex :=
          (bitsToNat_eq_zero_iff n _).mp hsz
        have hpu0 : I.predCircuit.eval zeroVertex = natToBits n u := by rw [← hsu0]; exact hp
        have hu0 : natToBits n u = zeroVertex := hno_in0 _ hsu0 hpu0
        exact hne (by rw [hsu0, hu0])
      · change bitsToNat n (I.predCircuit.eval (natToBits n (S u))) = u
        rw [hSu_bits, hp, bitsToNat_natToBits hu]
  have hactIn_iff {u : ℕ} (hu : u < N) :
      activeIn N P S u = (inNeighbor? I (natToBits n u)).isSome := by
    rw [Bool.eq_iff_iff, activeIn, decide_eq_true_eq, isSome_inNeighbor?_iff]
    have hPu_bits : natToBits n (P u) = I.predCircuit.eval (natToBits n u) :=
      natToBits_bitsToNat n _
    constructor
    · rintro ⟨_, hne, _, hs⟩
      refine ⟨fun heq ↦ hne ?_, ?_⟩
      · change evalCircuitNat I.predCircuit u = u
        rw [evalCircuitNat_def, heq, bitsToNat_natToBits hu]
      · have hs' : bitsToNat n (I.succCircuit.eval (natToBits n (P u))) = u := hs
        rw [← hPu_bits, ← natToBits_bitsToNat n (I.succCircuit.eval (natToBits n (P u))), hs']
    · rintro ⟨hne, hs⟩
      refine ⟨hP_lt u, fun heq ↦ hne (by rw [← hPu_bits, heq]), fun hu0 ↦ ?_, ?_⟩
      · subst hu0
        have hz : natToBits n 0 = zeroVertex := by ext i; simp [natToBits_def, zeroVertex_apply]
        rw [hz] at hne hs
        exact hne (hno_in0 _ hs rfl)
      · change bitsToNat n (I.succCircuit.eval (natToBits n (P u))) = u
        rw [hPu_bits, hs, bitsToNat_natToBits hu]
  have ho0_true : activeOut N P S 0 = true := by
    rw [hactOut_iff (Nat.two_pow_pos n)]
    have hz : natToBits n 0 = zeroVertex := by ext i; simp [natToBits_def, zeroVertex_apply]
    rw [hz]; exact h0_src.1
  rcases panchromaticSquare_graphColor_imp hN1 hM hx hy hp with
    ⟨_, _, hfalse⟩ | ⟨_, _, _, _, _, _, hXlt, hXne, hneq⟩
  · rw [ho0_true] at hfalse; cases hfalse
  · set X := x / 16 - 1
    rw [isEndOfTheLineSolution_iff]
    refine ⟨by simp [n], Or.inr ?_⟩
    have hv_eq : (fun i : Fin n ↦ ((List.finRange n).map (natToBits n X)).getD i.1 false) =
        natToBits n X := by
      ext i
      rw [List.getD_eq_getElem?_getD, List.getElem?_map,
        List.getElem?_eq_getElem (by simp [i.isLt])]
      simp
    rw [hv_eq]
    refine ⟨fun heq ↦ hXne ?_, ?_⟩
    · have := (bitsToNat_eq_zero_iff n (natToBits n X)).mpr heq
      rwa [bitsToNat_natToBits hXlt] at this
    · rw [← hactOut_iff hXlt, ← hactIn_iff hXlt]
      exact Ne.symm hneq

/-- If `0^n` is NOT already an `EndOfTheLine` solution of `I` (so `0^n` is a degree-`(0, 1)`
source), then any trichromatic triangle `t` of `graphColor` on `{0, ..., 2 ^ (I.dim + 5) - 1}^2`
yields a valid `IsEndOfTheLineSolution I` witness at `X = t.x / 16 - 1`. -/
theorem trichromatic_imp_isEndOfTheLineSolution (I : EndOfTheLineInstance)
    (h0not : ¬ IsEndOfTheLineSolution I (List.replicate I.dim false))
    {t : GridTriangle} (htx : t.x < 2 ^ (I.dim + 5) - 1) (hty : t.y < 2 ^ (I.dim + 5) - 1)
    (htri : Trichromatic
      (graphColor (2 ^ I.dim) (evalCircuitNat I.predCircuit) (evalCircuitNat I.succCircuit)
        (2 ^ (I.dim + 5) - 1)) t) :
    IsEndOfTheLineSolution I ((List.finRange I.dim).map (natToBits I.dim (t.x / 16 - 1))) :=
  panchromaticSquare_imp_isEndOfTheLineSolution I h0not htx hty
    (panchromaticSquare_of_trichromatic htri)

end PaperLib.Optimization.GameTheory.BimatrixPPAD

end
