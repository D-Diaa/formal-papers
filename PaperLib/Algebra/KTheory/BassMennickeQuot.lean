module

public import Mathlib.Algebra.Group.TypeTags.Basic
public import Mathlib.GroupTheory.FreeAbelianGroup
public import Mathlib.GroupTheory.QuotientGroup.Basic
public import Mathlib.GroupTheory.SpecificGroups.Cyclic
public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
public import Mathlib.NumberTheory.Cyclotomic.Basic
public import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol
public import Mathlib.NumberTheory.NumberField.Basic
public import Mathlib.NumberTheory.NumberField.Cyclotomic.Basic
public import Mathlib.NumberTheory.NumberField.Cyclotomic.Embeddings
public import Mathlib.NumberTheory.NumberField.InfinitePlace.Basic
public import Mathlib.NumberTheory.NumberField.InfinitePlace.TotallyRealComplex
public import Mathlib.NumberTheory.NumberField.Units.Basic
public import Mathlib.RingTheory.Coprime.Basic
public import Mathlib.RingTheory.RootsOfUnity.Basic

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NormNum.LegendreSymbol
import Mathlib.Tactic.Ring

/-!
# Universal Mennicke Symbols, Unimodular Congruence Rows, and Number-Field Reciprocity

This module develops unimodular congruence rows, universal Mennicke symbols, unconditional derived
first-coordinate multiplicativity, and the archimedean dichotomy for global number-field
reciprocity groups, following H. Bass, J. Milnor, and J.-P. Serre, Publ. Math. IHÉS **33** (1967),
59–137 (Theorems 3.6 and 4.1), and J. Milnor, *Introduction to Algebraic $K$-Theory*, Ann. of Math.
Stud. **72**, Princeton University Press (1971), §§12–16 (Theorem 12.1):

1. `IsUnimodularPair`, `IsAdmissiblePair`, `AdmissibleRow`, shears, and Bézout `SL₂` completions.
2. `IsMennickeSymbol`, `auxRow`, `map_auxRow_swap`, `map_mulFstRow`, `MennickeQuot`, `mennickeLift`,
   and `mennickeMapIdeal`.
3. `fieldTorsionEquiv`, real infinite places, `BmsReciprocityGroup`, `bmsTotallyImagEquiv`,
   cyclotomic orders `4` and `6`, and the Jacobi reciprocity symbol `jacobiRowSym`.
4. Non-twin ground configurations `ratModThreeSpec`, `ratModFiveSpec`, and sharpness theorems.
-/

@[expose] public section

open scoped NumberField

namespace Algebra.KTheory.BassMennickeQuot

/-! ### Section 1: Unimodular Pairs, Congruence-Admissible Rows, and SL₂ Completions -/

section UnimodularAndCongruenceRows

/-- Second-slot shear preservation of coprimality. -/
theorem isCoprime_add_mul_right {R : Type*} [CommRing R] {a b : R}
    (h : IsCoprime a b) (t : R) : IsCoprime a (b + t * a) :=
  let ⟨u, v, huv⟩ := h
  ⟨u - v * t, v, by linear_combination huv⟩

/-- First-slot shear preservation of coprimality. -/
theorem isCoprime_add_mul_left {R : Type*} [CommRing R] {a b : R}
    (h : IsCoprime a b) (t : R) : IsCoprime (a + t * b) b :=
  let ⟨u, v, huv⟩ := h
  ⟨u, v - u * t, by linear_combination huv⟩

/-- A pair `(a, b)` over a commutative ring `R` is unimodular when `IsCoprime a b`. -/
def IsUnimodularPair (R : Type*) [CommRing R] (p : R × R) : Prop := IsCoprime p.1 p.2

/-- Bézout cofactor characterization of `IsUnimodularPair`. -/
theorem isUnimodularPair_iff_bezout {R : Type*} [CommRing R] {p : R × R} :
    IsUnimodularPair R p ↔ ∃ u v : R, u * p.1 + v * p.2 = 1 := Iff.rfl

/-- Ideal-span characterization of `IsUnimodularPair`: `Ideal.span {a, b} = ⊤`. -/
theorem isUnimodularPair_iff_span_top {R : Type*} [CommRing R] {p : R × R} :
    IsUnimodularPair R p ↔ Ideal.span {p.1, p.2} = ⊤ := by
  rw [IsUnimodularPair, Ideal.eq_top_iff_one, Ideal.mem_span_pair]
  exact ⟨fun ⟨u, v, huv⟩ => ⟨u, v, huv⟩, fun ⟨u, v, huv⟩ => ⟨u, v, huv⟩⟩

/-- Every pair `(1, b)` with first coordinate `1` is unimodular. -/
theorem isUnimodularPair_one_left {R : Type*} [CommRing R] (b : R) :
    IsUnimodularPair R (1, b) := isCoprime_one_left

/-- Symmetry of unimodular pairs under coordinate transposition. -/
theorem isUnimodularPair_swap {R : Type*} [CommRing R] {p : R × R}
    (hp : IsUnimodularPair R p) : IsUnimodularPair R (p.2, p.1) := hp.symm

/-- First-coordinate shear `(a, b) ↦ (a + t * b, b)` preserves unimodularity. -/
theorem isUnimodularPair_add_mul_fst {R : Type*} [CommRing R] {p : R × R}
    (hp : IsUnimodularPair R p) (t : R) : IsUnimodularPair R (p.1 + t * p.2, p.2) :=
  isCoprime_add_mul_left hp t

/-- Second-coordinate shear `(a, b) ↦ (a, b + s * a)` preserves unimodularity. -/
theorem isUnimodularPair_add_mul_snd {R : Type*} [CommRing R] {p : R × R}
    (hp : IsUnimodularPair R p) (s : R) : IsUnimodularPair R (p.1, p.2 + s * p.1) :=
  isCoprime_add_mul_right hp s

/-- Every matrix in `Matrix.SpecialLinearGroup (Fin 2) R` has unimodular first column. -/
theorem isUnimodularPair_firstColSL2 {R : Type*} [CommRing R]
    (M : Matrix.SpecialLinearGroup (Fin 2) R) : IsUnimodularPair R (M.1 0 0, M.1 1 0) := by
  have hdet : M.1.det = 1 := M.2
  rw [Matrix.det_fin_two] at hdet
  exact ⟨M.1 1 1, -M.1 0 1, by linear_combination hdet⟩

/-- Congruence-admissible unimodular pair `(a, b)` modulo an ideal `m : Ideal R`. -/
def IsAdmissiblePair {R : Type*} [CommRing R] (m : Ideal R) (p : R × R) : Prop :=
  IsCoprime p.1 p.2 ∧ p.1 - 1 ∈ m ∧ p.2 ∈ m

/-- Every congruence-admissible pair is unimodular. -/
theorem isUnimodular_of_admissible {R : Type*} [CommRing R] {m : Ideal R} {p : R × R}
    (hp : IsAdmissiblePair m p) : IsUnimodularPair R p := hp.1

/-- When `m ≠ ⊤`, the first coordinate of any `m`-admissible pair lies outside `m`. -/
theorem fst_notMem_of_admissible {R : Type*} [CommRing R] {m : Ideal R} (hm : m ≠ ⊤)
    {p : R × R} (hp : IsAdmissiblePair m p) : p.1 ∉ m :=
  fun ha => hm ((Ideal.eq_top_iff_one m).mpr (by simpa using m.sub_mem ha hp.2.1))

/-- Modulo `m`, the first coordinate of an `m`-admissible pair maps to a unit in `R ⧸ m`. -/
theorem isUnit_mk_fst_of_admissible {R : Type*} [CommRing R] {m : Ideal R}
    {p : R × R} (hp : IsAdmissiblePair m p) : IsUnit (Ideal.Quotient.mk m p.1) := by
  have hmk : Ideal.Quotient.mk m p.1 = 1 := Ideal.Quotient.eq.mpr (by simpa using hp.2.1)
  exact hmk ▸ isUnit_one

/-- The standard pair `(1, 0)` is `m`-admissible for every ideal `m`. -/
theorem isAdmissiblePair_one_zero {R : Type*} [CommRing R] (m : Ideal R) :
    IsAdmissiblePair m (1, 0) := ⟨isCoprime_one_left, by simp, m.zero_mem⟩

/-- For every `b ∈ m`, the pair `(1, b)` is `m`-admissible. -/
theorem isAdmissiblePair_one_left {R : Type*} [CommRing R] {m : Ideal R} {b : R}
    (hb : b ∈ m) : IsAdmissiblePair m (1, b) := ⟨isCoprime_one_left, by simp, hb⟩

/-- For every `a : R` with `a - 1 ∈ m`, the pair `(a, 1 - a)` is `m`-admissible. -/
theorem isAdmissiblePair_one_sub {R : Type*} [CommRing R] {m : Ideal R} {a : R}
    (ha : a - 1 ∈ m) : IsAdmissiblePair m (a, 1 - a) := by
  have hneg : -(a - 1) ∈ m := m.neg_mem ha
  exact ⟨⟨1, 1, by ring⟩, ha, by rwa [neg_sub] at hneg⟩

/-- First-coordinate transvection `(a, b) ↦ (a + t * b, b)` preserves `IsAdmissiblePair m`. -/
theorem isAdmissiblePair_shiftFirst {R : Type*} [CommRing R] {m : Ideal R} {p : R × R}
    (hp : IsAdmissiblePair m p) (t : R) : IsAdmissiblePair m (p.1 + t * p.2, p.2) := by
  have hrew : p.1 + t * p.2 - 1 = (p.1 - 1) + t * p.2 := by ring
  exact ⟨isCoprime_add_mul_left hp.1 t, hrew ▸ m.add_mem hp.2.1 (m.mul_mem_left t hp.2.2), hp.2.2⟩

/-- Second-coordinate transvection `(a, b) ↦ (a, b + s * a)` preserves `IsAdmissiblePair m`. -/
theorem isAdmissiblePair_shiftSecond {R : Type*} [CommRing R] {m : Ideal R} {p : R × R}
    (hp : IsAdmissiblePair m p) {s : R} (hs : s ∈ m) : IsAdmissiblePair m (p.1, p.2 + s * p.1) :=
  ⟨isCoprime_add_mul_right hp.1 s, hp.2.1, m.add_mem hp.2.2 (m.mul_mem_right p.1 hs)⟩

/-- Negating the second coordinate preserves `IsAdmissiblePair m`. -/
theorem isAdmissiblePair_neg_snd {R : Type*} [CommRing R] {m : Ideal R} {p : R × R}
    (hp : IsAdmissiblePair m p) : IsAdmissiblePair m (p.1, -p.2) :=
  ⟨hp.1.neg_right, hp.2.1, m.neg_mem hp.2.2⟩

/-- Multiplying second coordinates at a common first coordinate preserves `IsAdmissiblePair m`. -/
theorem isAdmissiblePair_mul_snd {R : Type*} [CommRing R] {m : Ideal R} {a b₁ b₂ : R}
    (h₁ : IsAdmissiblePair m (a, b₁)) (h₂ : IsAdmissiblePair m (a, b₂)) :
    IsAdmissiblePair m (a, b₁ * b₂) :=
  ⟨h₁.1.mul_right h₂.1, h₁.2.1, m.mul_mem_left b₁ h₂.2.2⟩

/-- Multiplying first coordinates at a common second coordinate preserves `IsAdmissiblePair m`. -/
theorem isAdmissiblePair_mul_fst {R : Type*} [CommRing R] {m : Ideal R} {a₁ a₂ b : R}
    (h₁ : IsAdmissiblePair m (a₁, b)) (h₂ : IsAdmissiblePair m (a₂, b)) :
    IsAdmissiblePair m (a₁ * a₂, b) := by
  have hrew : a₁ * a₂ - 1 = (a₁ - 1) * a₂ + (a₂ - 1) := by ring
  exact ⟨h₁.1.mul_left h₂.1, hrew ▸ m.add_mem (m.mul_mem_right a₂ h₁.2.1) h₂.2.1, h₁.2.2⟩

/-- Monotonicity of `IsAdmissiblePair` along an ideal inclusion `m₁ ≤ m₂`. -/
theorem isAdmissiblePair_mono {R : Type*} [CommRing R] {m₁ m₂ : Ideal R} (hle : m₁ ≤ m₂)
    {p : R × R} (hp : IsAdmissiblePair m₁ p) : IsAdmissiblePair m₂ p :=
  ⟨hp.1, hle hp.2.1, hle hp.2.2⟩

/-- The Bass–Milnor–Serre set `W_m(R)` of congruence-admissible unimodular rows modulo `m`. -/
def AdmissibleRow (R : Type*) [CommRing R] (m : Ideal R) : Type _ :=
  {p : R × R // IsAdmissiblePair m p}

/-- Extensionality for `AdmissibleRow R m`. -/
theorem admissibleRow_ext {R : Type*} [CommRing R] {m : Ideal R}
    {x y : AdmissibleRow R m} (h : x.1 = y.1) : x = y := Subtype.ext h

/-- The base admissible row `(1, 0) ∈ W_m(R)`. -/
def oneZeroRow (R : Type*) [CommRing R] (m : Ideal R) : AdmissibleRow R m :=
  ⟨(1, 0), isAdmissiblePair_one_zero m⟩

/-- Default `(1, 0)` witness on `AdmissibleRow R m`. -/
scoped instance instInhabitedAdmissibleRow {R : Type*} [CommRing R] {m : Ideal R} :
    Inhabited (AdmissibleRow R m) := ⟨oneZeroRow R m⟩

/-- The admissible row `(1, b) ∈ W_m(R)` attached to `b ∈ m`. -/
def oneRow {R : Type*} [CommRing R] (m : Ideal R) {b : R} (hb : b ∈ m) :
    AdmissibleRow R m := ⟨(1, b), isAdmissiblePair_one_left hb⟩

/-- The admissible row `(a, 1 - a) ∈ W_m(R)` attached to `a - 1 ∈ m`. -/
def oneSubRow {R : Type*} [CommRing R] (m : Ideal R) {a : R} (ha : a - 1 ∈ m) :
    AdmissibleRow R m := ⟨(a, 1 - a), isAdmissiblePair_one_sub ha⟩

/-- Negation of the second coordinate `(a, b) ↦ (a, -b)` on `AdmissibleRow R m`. -/
def negSndRow {R : Type*} [CommRing R] {m : Ideal R} (x : AdmissibleRow R m) :
    AdmissibleRow R m := ⟨(x.1.1, -x.1.2), isAdmissiblePair_neg_snd x.2⟩

/-- Elementary first-coordinate transvection `(a, b) ↦ (a + t * b, b)` on `AdmissibleRow R m`. -/
def shiftFirst {R : Type*} [CommRing R] {m : Ideal R} (t : R) (x : AdmissibleRow R m) :
    AdmissibleRow R m := ⟨(x.1.1 + t * x.1.2, x.1.2), isAdmissiblePair_shiftFirst x.2 t⟩

/-- Elementary second-coordinate transvection `(a, b) ↦ (a, b + s * a)` for `s ∈ m`. -/
def shiftSecond {R : Type*} [CommRing R] {m : Ideal R} {s : R} (hs : s ∈ m)
    (x : AdmissibleRow R m) : AdmissibleRow R m :=
  ⟨(x.1.1, x.1.2 + s * x.1.1), isAdmissiblePair_shiftSecond x.2 hs⟩

/-- Product in the second coordinate `(a, b₁ * b₂)` of two admissible rows sharing `a`. -/
def mulSndRow {R : Type*} [CommRing R] {m : Ideal R} (x y : AdmissibleRow R m)
    (h : x.1.1 = y.1.1) : AdmissibleRow R m :=
  ⟨(x.1.1, x.1.2 * y.1.2), by
    rcases y with ⟨⟨a₂, b₂⟩, hy₂⟩
    dsimp at h
    subst h
    exact isAdmissiblePair_mul_snd x.2 hy₂⟩

/-- Product in the first coordinate `(a₁ * a₂, b)` of two admissible rows sharing `b`. -/
def mulFstRow {R : Type*} [CommRing R] {m : Ideal R} (x y : AdmissibleRow R m)
    (h : x.1.2 = y.1.2) : AdmissibleRow R m :=
  ⟨(x.1.1 * y.1.1, x.1.2), by
    rcases y with ⟨⟨a₂, b₂⟩, hy₂⟩
    dsimp at h
    exact isAdmissiblePair_mul_fst x.2 (h.symm ▸ hy₂)⟩

/-- Inclusion map `W_{m₁}(R) → W_{m₂}(R)` induced by an ideal inclusion `m₁ ≤ m₂`. -/
def mapIdealRow {R : Type*} [CommRing R] {m₁ m₂ : Ideal R} (hle : m₁ ≤ m₂)
    (x : AdmissibleRow R m₁) : AdmissibleRow R m₂ := ⟨x.1, isAdmissiblePair_mono hle x.2⟩

/-- Pure-data carrier for Bézout completions `(a, b)` with cofactors `(u, v)`. -/
structure BezoutRowLift (R : Type*) where
  /-- Upper-left entry `a`. -/ a : R
  /-- Lower-left entry `b`. -/ b : R
  /-- Lower-right cofactor `u`. -/ u : R
  /-- Negated upper-right cofactor `v`. -/ v : R

/-- Identity-matrix Bézout lift `(1, 0, 1, 0)`. -/
scoped instance instInhabitedBezoutRowLift (R : Type*) [CommRing R] :
    Inhabited (BezoutRowLift R) := ⟨⟨1, 0, 1, 0⟩⟩

/-- Congruence-admissible Bézout completion predicate modulo `m`. -/
def IsBezoutRowLift {R : Type*} [CommRing R] (m : Ideal R) (L : BezoutRowLift R) : Prop :=
  L.u * L.a + L.v * L.b = 1 ∧ IsAdmissiblePair m (L.a, L.b) ∧ L.v ∈ m

/-- In any `m`-admissible Bézout lift `L`, the cofactor `u` satisfies `u - 1 ∈ m`. -/
theorem u_sub_one_mem_of_bezout {R : Type*} [CommRing R] {m : Ideal R}
    {L : BezoutRowLift R} (hL : IsBezoutRowLift m L) : L.u - 1 ∈ m := by
  have hrew : L.u - 1 = (-L.u) * (L.a - 1) - L.v * L.b := by linear_combination hL.1
  rw [hrew]
  exact m.sub_mem (m.mul_mem_left (-L.u) hL.2.1.2.1) (m.mul_mem_left L.v hL.2.1.2.2)

/-- The `2 × 2` matrix `![![a, -v], ![b, u]]` associated to a `BezoutRowLift`. -/
def bezoutMatrix {R : Type*} [CommRing R] (L : BezoutRowLift R) : Matrix (Fin 2) (Fin 2) R :=
  Matrix.of ![![L.a, -L.v], ![L.b, L.u]]

@[scoped simp] theorem det_bezoutMatrix {R : Type*} [CommRing R] (L : BezoutRowLift R) :
    (bezoutMatrix L).det = L.u * L.a + L.v * L.b := by
  rw [bezoutMatrix, Matrix.det_fin_two]
  simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

/-- Canonical lift of a verified `BezoutRowLift` into `Matrix.SpecialLinearGroup (Fin 2) R`. -/
def bezoutSL2 {R : Type*} [CommRing R] {m : Ideal R} (L : BezoutRowLift R)
    (hL : IsBezoutRowLift m L) : Matrix.SpecialLinearGroup (Fin 2) R :=
  ⟨bezoutMatrix L, by rw [det_bezoutMatrix, hL.1]⟩

/-- Every entry of `bezoutMatrix L - 1` lies in `m` when `IsBezoutRowLift m L` holds. -/
theorem bezoutMatrix_sub_one_mem {R : Type*} [CommRing R] {m : Ideal R}
    {L : BezoutRowLift R} (hL : IsBezoutRowLift m L) (i j : Fin 2) :
    (bezoutMatrix L - 1) i j ∈ m := by
  fin_cases i
  · fin_cases j
    · simpa [bezoutMatrix, Matrix.one_apply] using hL.2.1.2.1
    · simpa [bezoutMatrix, Matrix.one_apply] using m.neg_mem hL.2.2
  · fin_cases j
    · simpa [bezoutMatrix, Matrix.one_apply] using hL.2.1.2.2
    · simpa [bezoutMatrix, Matrix.one_apply] using u_sub_one_mem_of_bezout hL

/-- Every admissible row `x : AdmissibleRow R m` lifts to an explicit `BezoutRowLift R` satisfying
`IsBezoutRowLift m` via `(u, v) ↦ (u + v * b, v * (1 - a))`. -/
theorem exists_bezoutRowLift {R : Type*} [CommRing R] {m : Ideal R}
    (x : AdmissibleRow R m) :
    ∃ L : BezoutRowLift R, (L.a, L.b) = x.1 ∧ IsBezoutRowLift m L := by
  rcases x with ⟨⟨a, b⟩, ⟨⟨u, v, huv⟩, ha, hb⟩⟩
  refine ⟨⟨a, b, u + v * b, v * (1 - a)⟩, rfl, ?_, ⟨⟨u, v, huv⟩, ha, hb⟩, ?_⟩
  · dsimp
    linear_combination huv
  · dsimp
    have hneg := m.neg_mem ha
    rw [neg_sub] at hneg
    exact m.mul_mem_left v hneg

/-- First-column extraction from any matrix in `Matrix.SpecialLinearGroup (Fin 2) R` congruent
to `1` modulo `m`. -/
def admissibleRowOfSL2 {R : Type*} [CommRing R] {m : Ideal R}
    (M : Matrix.SpecialLinearGroup (Fin 2) R)
    (hcongr : ∀ i j : Fin 2, (M.1 - 1) i j ∈ m) : AdmissibleRow R m :=
  ⟨(M.1 0 0, M.1 1 0), ⟨isUnimodularPair_firstColSL2 M,
    by simpa [Matrix.one_apply] using hcongr 0 0,
    by simpa [Matrix.one_apply] using hcongr 1 0⟩⟩

/-- Extracting the first column of `bezoutSL2 L hL` recovers `(L.a, L.b)`. -/
theorem admissibleRowOfSL2_bezout {R : Type*} [CommRing R] {m : Ideal R}
    {L : BezoutRowLift R} (hL : IsBezoutRowLift m L) :
    admissibleRowOfSL2 (bezoutSL2 L hL) (bezoutMatrix_sub_one_mem hL) = ⟨(L.a, L.b), hL.2.1⟩ :=
  admissibleRow_ext rfl

/-- Over `𝓞 F` of a field `F`, any admissible row for `m ≠ ⊤` has nonzero first entry. -/
theorem ringOfIntegers_fst_ne_zero {F : Type*} [Field F]
    {m : Ideal (𝓞 F)} (hm : m ≠ ⊤) (x : AdmissibleRow (𝓞 F) m) : x.1.1 ≠ 0 :=
  fun h0 => fst_notMem_of_admissible hm x.2 (h0 ▸ m.zero_mem)

end UnimodularAndCongruenceRows

/-! ### Section 2: Mennicke Symbols, Derived Multiplicativity, and `MennickeQuot` -/

section UniversalMennickeQuotient

/-- **(MS1a)** Invariance under first-coordinate shears `(a, b) ↦ (a + t * b, b)` for `t : R`. -/
def HasFirstShiftInv {R G : Type*} [CommRing R] (m : Ideal R)
    (f : AdmissibleRow R m → G) : Prop :=
  ∀ (x : AdmissibleRow R m) (t : R), f (shiftFirst t x) = f x

/-- **(MS1b)** Invariance under second-coordinate shears `(a, b) ↦ (a, b + s * a)` for `s ∈ m`. -/
def HasSecondShiftInv {R G : Type*} [CommRing R] (m : Ideal R)
    (f : AdmissibleRow R m → G) : Prop :=
  ∀ (x : AdmissibleRow R m) {s : R} (hs : s ∈ m), f (shiftSecond hs x) = f x

/-- **(MS2)** Multiplicativity in the second coordinate `[(a, b₁ * b₂)] = [(a, b₁)] * [(a, b₂)]`. -/
def HasSecondMul {R G : Type*} [CommRing R] [CommGroup G] (m : Ideal R)
    (f : AdmissibleRow R m → G) : Prop :=
  ∀ (x y : AdmissibleRow R m) (h : x.1.1 = y.1.1), f (mulSndRow x y h) = f x * f y

/-- Bass–Milnor–Serre Mennicke symbol predicate on `AdmissibleRow R m → G` into a commutative
group `G`, combining `(MS1a)`, `(MS1b)`, and `(MS2)`. -/
def IsMennickeSymbol {R G : Type*} [CommRing R] [CommGroup G] (m : Ideal R)
    (f : AdmissibleRow R m → G) : Prop :=
  HasFirstShiftInv m f ∧ HasSecondShiftInv m f ∧ HasSecondMul m f

/-- The trivial constant-`1` map is a Mennicke symbol into every commutative group `G`. -/
theorem isMennickeSymbol_const_one {R G : Type*} [CommRing R] [CommGroup G] (m : Ideal R) :
    IsMennickeSymbol m (fun _ : AdmissibleRow R m => (1 : G)) :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ => (mul_one 1).symm⟩

/-- First-shift invariance extracted from `IsMennickeSymbol`. -/
theorem hasFirstShiftInv_of_symbol {R G : Type*} [CommRing R] [CommGroup G] {m : Ideal R}
    {f : AdmissibleRow R m → G} (hf : IsMennickeSymbol m f) : HasFirstShiftInv m f := hf.1

/-- Second-shift invariance extracted from `IsMennickeSymbol`. -/
theorem hasSecondShiftInv_of_symbol {R G : Type*} [CommRing R] [CommGroup G] {m : Ideal R}
    {f : AdmissibleRow R m → G} (hf : IsMennickeSymbol m f) : HasSecondShiftInv m f := hf.2.1

/-- Second-coordinate multiplicativity extracted from `IsMennickeSymbol`. -/
theorem hasSecondMul_of_symbol {R G : Type*} [CommRing R] [CommGroup G] {m : Ideal R}
    {f : AdmissibleRow R m → G} (hf : IsMennickeSymbol m f) : HasSecondMul m f := hf.2.2

/-- Post-composition of a Mennicke symbol with `φ : G →* H` is a Mennicke symbol. -/
theorem isMennickeSymbol_comp_hom {R G H : Type*} [CommRing R] [CommGroup G] [CommGroup H]
    {m : Ideal R} {f : AdmissibleRow R m → G} (hf : IsMennickeSymbol m f) (φ : G →* H) :
    IsMennickeSymbol m (fun x => φ (f x)) :=
  ⟨fun x t => congrArg φ (hf.1 x t),
   fun x _ hs => congrArg φ (hf.2.1 x hs),
   fun x y h => (congrArg φ (hf.2.2 x y h)).trans (map_mul φ (f x) (f y))⟩

/-- Restriction of a Mennicke symbol along an ideal inclusion `m₁ ≤ m₂` is a Mennicke symbol. -/
theorem isMennickeSymbol_comap_ideal {R G : Type*} [CommRing R] [CommGroup G]
    {m₁ m₂ : Ideal R} (hle : m₁ ≤ m₂) {f : AdmissibleRow R m₂ → G}
    (hf : IsMennickeSymbol m₂ f) :
    IsMennickeSymbol m₁ (fun x => f (mapIdealRow hle x)) :=
  ⟨fun x t => hf.1 (mapIdealRow hle x) t,
   fun x _ hs => hf.2.1 (mapIdealRow hle x) (hle hs),
   fun x y h => hf.2.2 (mapIdealRow hle x) (mapIdealRow hle y) h⟩

/-- Every Mennicke symbol sends any admissible row `(a, 0)` to `1`. -/
theorem map_snd_zero {R G : Type*} [CommRing R] [CommGroup G]
    {m : Ideal R} {f : AdmissibleRow R m → G} (hf : IsMennickeSymbol m f)
    (x : AdmissibleRow R m) (hx : x.1.2 = 0) : f x = 1 := by
  have hmul : mulSndRow x x rfl = x := Subtype.ext (Prod.ext rfl (by dsimp [mulSndRow]
                                                                     rw [hx, zero_mul]))
  have hidem : f x * f x = f x := (hmul ▸ hf.2.2 x x rfl).symm
  simpa [← mul_assoc] using congrArg ((f x)⁻¹ * ·) hidem

/-- Normalization `f (1, 0) = 1` for any Mennicke symbol. -/
theorem map_oneZeroRow {R G : Type*} [CommRing R] [CommGroup G]
    {m : Ideal R} {f : AdmissibleRow R m → G} (hf : IsMennickeSymbol m f) :
    f (oneZeroRow R m) = 1 := map_snd_zero hf (oneZeroRow R m) rfl

/-- Normalization `f (1, b) = 1` for every `b ∈ m`. -/
theorem map_oneRow {R G : Type*} [CommRing R] [CommGroup G]
    {m : Ideal R} {f : AdmissibleRow R m → G} (hf : IsMennickeSymbol m f)
    {b : R} (hb : b ∈ m) : f (oneRow m hb) = 1 := by
  have hshift : shiftSecond hb (oneZeroRow R m) = oneRow m hb :=
    Subtype.ext (Prod.ext rfl (by dsimp [shiftSecond, oneZeroRow, oneRow]
                                  ring))
  rw [← hshift, hf.2.1 (oneZeroRow R m) hb, map_oneZeroRow hf]

/-- Every Mennicke symbol evaluates to `1` whenever the first coordinate is `1`. -/
theorem map_fst_one {R G : Type*} [CommRing R] [CommGroup G]
    {m : Ideal R} {f : AdmissibleRow R m → G} (hf : IsMennickeSymbol m f)
    (x : AdmissibleRow R m) (hx : x.1.1 = 1) : f x = 1 :=
  (congrArg f (Subtype.ext (Prod.ext hx rfl) : x = oneRow m x.2.2.2)).trans (map_oneRow hf x.2.2.2)

/-- Steinberg-type Mennicke relation `f (a, 1 - a) = 1` for every `a` with `a - 1 ∈ m`. -/
theorem map_oneSubRow {R G : Type*} [CommRing R] [CommGroup G]
    {m : Ideal R} {f : AdmissibleRow R m → G} (hf : IsMennickeSymbol m f)
    {a : R} (ha : a - 1 ∈ m) : f (oneSubRow m ha) = 1 :=
  (hf.1 (oneSubRow m ha) 1).symm.trans (map_fst_one hf _ (by dsimp [shiftFirst, oneSubRow]
                                                             ring))

private theorem map_subOne_pair {R G : Type*} [CommRing R] [CommGroup G]
    {m : Ideal R} {f : AdmissibleRow R m → G} (hf : IsMennickeSymbol m f)
    {a : R} (ha : a - 1 ∈ m) : f ⟨(a, a - 1), ⟨⟨1, -1, by ring⟩, ha, ha⟩⟩ = 1 :=
  let r : AdmissibleRow R m := ⟨(a, a - 1), ⟨⟨1, -1, by ring⟩, ha, ha⟩⟩
  (hf.1 r (-1)).symm.trans (map_fst_one hf _ (by dsimp [shiftFirst, r]
                                                 ring))

/-- Sign-invariance `f (a, -b) = f (a, b)` in the second coordinate over every commutative ring. -/
theorem map_negSndRow {R G : Type*} [CommRing R] [CommGroup G]
    {m : Ideal R} {f : AdmissibleRow R m → G} (hf : IsMennickeSymbol m f)
    (x : AdmissibleRow R m) : f (negSndRow x) = f x := by
  let r : AdmissibleRow R m := ⟨(x.1.1, x.1.1 - 1), ⟨⟨1, -1, by ring⟩, x.2.2.1, x.2.2.1⟩⟩
  have hshift : shiftSecond x.2.2.2 (negSndRow x) = mulSndRow x r rfl :=
    Subtype.ext (Prod.ext rfl (by dsimp [shiftSecond, negSndRow, mulSndRow, r]
                                  ring))
  rw [← hf.2.1 (negSndRow x) x.2.2.2, hshift, hf.2.2 x r rfl, map_subOne_pair hf x.2.2.1, mul_one]

/-- Kubota–Milnor auxiliary admissible row `(a, c * (1 - a)) ∈ W_m(R)` attached to `(a, c)`. -/
def auxRow {R : Type*} [CommRing R] (m : Ideal R) {a c : R}
    (ha : a - 1 ∈ m) (hc : IsCoprime a c) : AdmissibleRow R m :=
  ⟨(a, c * (1 - a)), ⟨hc.mul_right ⟨1, 1, by ring⟩, ha, by
    have hneg := m.neg_mem ha
    rw [neg_sub] at hneg
    exact m.mul_mem_left c hneg⟩⟩

/-- On pairs `(a, b)` already in `W_m(R)`, `auxRow` agrees with `(a, b)` under `f`. -/
theorem map_auxRow_eq {R G : Type*} [CommRing R] [CommGroup G]
    {m : Ideal R} {f : AdmissibleRow R m → G} (hf : IsMennickeSymbol m f)
    (x : AdmissibleRow R m) : f (auxRow m x.2.2.1 x.2.1) = f x := by
  have hprod : auxRow m x.2.2.1 x.2.1 = mulSndRow x (oneSubRow m x.2.2.1) rfl :=
    admissibleRow_ext rfl
  rw [hprod, hf.2.2 x (oneSubRow m x.2.2.1) rfl, map_oneSubRow hf x.2.2.1, mul_one]

/-- Full second-slot shift invariance of `f (auxRow ...)` under `c ↦ c + t * a` for `t : R`. -/
theorem map_auxRow_add_mul {R G : Type*} [CommRing R] [CommGroup G]
    {m : Ideal R} {f : AdmissibleRow R m → G} (hf : IsMennickeSymbol m f)
    {a c : R} (ha : a - 1 ∈ m) (hc : IsCoprime a c) (t : R) :
    f (auxRow m ha (isCoprime_add_mul_right hc t)) = f (auxRow m ha hc) := by
  have hs : t * (1 - a) ∈ m := by
    have hneg := m.neg_mem ha
    rw [neg_sub] at hneg
    exact m.mul_mem_left t hneg
  have hshift : shiftSecond hs (auxRow m ha hc) = auxRow m ha (isCoprime_add_mul_right hc t) :=
    Subtype.ext (Prod.ext rfl (by dsimp [shiftSecond, auxRow]
                                  ring))
  rw [← hshift, hf.2.1 (auxRow m ha hc) hs]

/-- Multiplicativity of `f (auxRow ...)` in the unrestricted second coordinate `c`. -/
theorem map_auxRow_mul {R G : Type*} [CommRing R] [CommGroup G]
    {m : Ideal R} {f : AdmissibleRow R m → G} (hf : IsMennickeSymbol m f)
    {a c₁ c₂ : R} (ha : a - 1 ∈ m) (hc₁ : IsCoprime a c₁) (hc₂ : IsCoprime a c₂) :
    f (auxRow m ha (hc₁.mul_right hc₂)) = f (auxRow m ha hc₁) * f (auxRow m ha hc₂) := by
  have heq : mulSndRow (auxRow m ha hc₁) (auxRow m ha hc₂) rfl =
      mulSndRow (auxRow m ha (hc₁.mul_right hc₂)) (oneSubRow m ha) rfl :=
    Subtype.ext (Prod.ext rfl (by dsimp [mulSndRow, auxRow, oneSubRow]
                                  ring))
  have h1 := hf.2.2 (auxRow m ha hc₁) (auxRow m ha hc₂) rfl
  rwa [heq, hf.2.2 (auxRow m ha (hc₁.mul_right hc₂)) (oneSubRow m ha) rfl,
    map_oneSubRow hf ha, mul_one] at h1

private theorem map_auxRow_neg_one {R G : Type*} [CommRing R] [CommGroup G]
    {m : Ideal R} {f : AdmissibleRow R m → G} (hf : IsMennickeSymbol m f)
    {a : R} (ha : a - 1 ∈ m) :
    f (auxRow m ha (⟨0, -1, by ring⟩ : IsCoprime a (-1))) = 1 := by
  have heq : auxRow m ha (⟨0, -1, by ring⟩ : IsCoprime a (-1)) =
      ⟨(a, a - 1), ⟨⟨1, -1, by ring⟩, ha, ha⟩⟩ :=
    Subtype.ext (Prod.ext rfl (by dsimp [auxRow]
                                  ring))
  exact (congrArg f heq).trans (map_subOne_pair hf ha)

/-- **Congruence Swap Reciprocity**: for coprime `a, c : R` both congruent to `1` modulo `m`,
`f (a, c * (1 - a)) = f (c, a * (1 - c))`. -/
theorem map_auxRow_swap {R G : Type*} [CommRing R] [CommGroup G]
    {m : Ideal R} {f : AdmissibleRow R m → G} (hf : IsMennickeSymbol m f)
    {a c : R} (ha : a - 1 ∈ m) (hc : c - 1 ∈ m) (hcop : IsCoprime a c) :
    f (auxRow m ha hcop) = f (auxRow m hc hcop.symm) := by
  have hneg1 : IsCoprime a (-1) := ⟨0, -1, by ring⟩
  have hstep1 : f (auxRow m ha hcop) = f (auxRow m ha (hneg1.mul_right hcop)) := by
    rw [map_auxRow_mul hf ha hneg1 hcop, map_auxRow_neg_one hf ha, one_mul]
  have hcop_neg : IsCoprime a (-c) := hcop.neg_right
  have hcongr_neg : auxRow m ha (hneg1.mul_right hcop) = auxRow m ha hcop_neg :=
    Subtype.ext (Prod.ext rfl (by dsimp [auxRow]
                                  ring))
  have hstep2 := (map_auxRow_add_mul hf ha hcop_neg 1).symm
  have hac_mem : a - c ∈ m := by
    have hrew : a - c = (a - 1) - (c - 1) := by ring
    exact hrew ▸ m.sub_mem ha hc
  have hcop_ac : IsCoprime a (a - c) :=
    let ⟨u, v, huv⟩ := hcop
    ⟨u + v, -v, by linear_combination huv⟩
  have hcop_ca : IsCoprime c (a - c) :=
    let ⟨u, v, huv⟩ := hcop
    ⟨u + v, u, by linear_combination huv⟩
  let rowA : AdmissibleRow R m := ⟨(a, a - c), ⟨hcop_ac, ha, hac_mem⟩⟩
  let rowC : AdmissibleRow R m := ⟨(c, a - c), ⟨hcop_ca, hc, hac_mem⟩⟩
  have hrowA : auxRow m ha (isCoprime_add_mul_right hcop_neg 1) = auxRow m rowA.2.2.1 rowA.2.1 :=
    Subtype.ext (Prod.ext rfl (by dsimp [auxRow, rowA]
                                  ring))
  have hshift_ac : shiftFirst (-1) rowA = rowC :=
    Subtype.ext (Prod.ext (by dsimp [shiftFirst, rowA, rowC]
                              ring) rfl)
  have hstep3 : f rowA = f rowC := by rw [← hshift_ac, hf.1 rowA (-1)]
  have hstep4 := (map_auxRow_add_mul hf hc hcop_ca 1).symm
  have hend : auxRow m hc (isCoprime_add_mul_right hcop_ca 1) = auxRow m hc hcop.symm :=
    Subtype.ext (Prod.ext rfl (by dsimp [auxRow]
                                  ring))
  rw [hstep1, hcongr_neg, hstep2, hrowA, map_auxRow_eq hf rowA, hstep3,
    ← map_auxRow_eq hf rowC, hstep4, hend]

/-- **Derived First-Coordinate Multiplicativity**: over every commutative ring `R` and ideal `m`,
every Mennicke symbol `f` satisfies `f (a₁ * a₂, b) = f (a₁, b) * f (a₂, b)`. -/
theorem map_mulFstRow {R G : Type*} [CommRing R] [CommGroup G]
    {m : Ideal R} {f : AdmissibleRow R m → G} (hf : IsMennickeSymbol m f)
    (x y : AdmissibleRow R m) (h : x.1.2 = y.1.2) :
    f (mulFstRow x y h) = f x * f y := by
  let a₁ : R := x.1.1
  let a₂ : R := y.1.1
  let b : R := x.1.2
  have ha₁₂ : a₁ * a₂ - 1 ∈ m := (mulFstRow x y h).2.2.1
  have hcop₁₂ : IsCoprime (a₁ * a₂) b := (mulFstRow x y h).2.1
  let c : R := b + a₁ * a₂
  have hc_mem : c - 1 ∈ m := by
    have hrew : c - 1 = b + (a₁ * a₂ - 1) := by ring
    exact hrew ▸ m.add_mem x.2.2.2 ha₁₂
  have hcop_xy_c : IsCoprime (a₁ * a₂) c := by
    have hc0 : c = b + 1 * (a₁ * a₂) := by dsimp [c]
                                           ring
    exact hc0 ▸ isCoprime_add_mul_right hcop₁₂ 1
  have hcop_x_c : IsCoprime a₁ c := by
    have hc1 : c = b + a₂ * a₁ := by dsimp [c]
                                     ring
    exact hc1 ▸ isCoprime_add_mul_right x.2.1 a₂
  have hcop_y_c : IsCoprime a₂ c := isCoprime_add_mul_right (by
    dsimp [a₂, b]
    rw [h]
    exact y.2.1) a₁
  have hlhs : f (mulFstRow x y h) = f (auxRow m ha₁₂ hcop_xy_c) := by
    rw [← map_auxRow_eq hf (mulFstRow x y h)]
    have heq : auxRow m ha₁₂ (isCoprime_add_mul_right hcop₁₂ 1) = auxRow m ha₁₂ hcop_xy_c :=
      Subtype.ext (Prod.ext rfl (by dsimp [auxRow, c]
                                    ring))
    exact heq ▸ (map_auxRow_add_mul hf ha₁₂ hcop₁₂ 1).symm
  have hfx : f x = f (auxRow m x.2.2.1 hcop_x_c) := by
    rw [← map_auxRow_eq hf x]
    have heq : auxRow m x.2.2.1 (isCoprime_add_mul_right x.2.1 a₂) = auxRow m x.2.2.1 hcop_x_c :=
      Subtype.ext (Prod.ext rfl (by dsimp [auxRow, c, a₁, b]
                                    ring))
    exact heq ▸ (map_auxRow_add_mul hf x.2.2.1 x.2.1 a₂).symm
  have hfy : f y = f (auxRow m y.2.2.1 hcop_y_c) := by
    rw [← map_auxRow_eq hf y]
    have heq : auxRow m y.2.2.1 (isCoprime_add_mul_right y.2.1 a₁) = auxRow m y.2.2.1 hcop_y_c :=
      Subtype.ext (Prod.ext rfl (by dsimp [auxRow, c, a₂, b]
                                    rw [h]))
    exact heq ▸ (map_auxRow_add_mul hf y.2.2.1 y.2.1 a₁).symm
  have hmul_c : auxRow m hc_mem hcop_xy_c.symm =
      auxRow m hc_mem (hcop_x_c.symm.mul_right hcop_y_c.symm) := admissibleRow_ext rfl
  rw [hlhs, map_auxRow_swap hf ha₁₂ hc_mem hcop_xy_c, hmul_c,
    map_auxRow_mul hf hc_mem hcop_x_c.symm hcop_y_c.symm,
    map_auxRow_swap hf hc_mem x.2.2.1 hcop_x_c.symm,
    map_auxRow_swap hf hc_mem y.2.2.1 hcop_y_c.symm, ← hfx, ← hfy]

/-- **Bézout Second-Coordinate Inverse Law**: `f (a, v) = (f (a, b))⁻¹`. -/
theorem map_bezout_snd_inv {R G : Type*} [CommRing R] [CommGroup G]
    {m : Ideal R} {f : AdmissibleRow R m → G} (hf : IsMennickeSymbol m f)
    {L : BezoutRowLift R} (hL : IsBezoutRowLift m L) :
    f ⟨(L.a, L.v), ⟨⟨L.u, L.b, by linear_combination hL.1⟩, hL.2.1.2.1, hL.2.2⟩⟩ =
      (f ⟨(L.a, L.b), hL.2.1⟩)⁻¹ := by
  let rowB : AdmissibleRow R m := ⟨(L.a, L.b), hL.2.1⟩
  let rowV : AdmissibleRow R m :=
    ⟨(L.a, L.v), ⟨⟨L.u, L.b, by linear_combination hL.1⟩, hL.2.1.2.1, hL.2.2⟩⟩
  apply eq_inv_of_mul_eq_one_left
  rw [← hf.2.2 rowV rowB rfl]
  have hu1 : L.u - 1 ∈ m := u_sub_one_mem_of_bezout hL
  have hshift : shiftSecond hu1 (mulSndRow rowV rowB rfl) = oneSubRow m hL.2.1.2.1 :=
    Subtype.ext (Prod.ext rfl (by
      dsimp [shiftSecond, mulSndRow, rowV, rowB, oneSubRow]
      linear_combination hL.1))
  rw [← hf.2.1 (mulSndRow rowV rowB rfl) hu1, hshift, map_oneSubRow hf hL.2.1.2.1]

/-- **Bézout First-Coordinate Inverse Law**: `f (u, b) = (f (a, b))⁻¹`. -/
theorem map_bezout_fst_inv {R G : Type*} [CommRing R] [CommGroup G]
    {m : Ideal R} {f : AdmissibleRow R m → G} (hf : IsMennickeSymbol m f)
    {L : BezoutRowLift R} (hL : IsBezoutRowLift m L) :
    f ⟨(L.u, L.b), ⟨⟨L.a, L.v, by linear_combination hL.1⟩,
      u_sub_one_mem_of_bezout hL, hL.2.1.2.2⟩⟩ = (f ⟨(L.a, L.b), hL.2.1⟩)⁻¹ := by
  let rowA : AdmissibleRow R m := ⟨(L.a, L.b), hL.2.1⟩
  let rowU : AdmissibleRow R m :=
    ⟨(L.u, L.b), ⟨⟨L.a, L.v, by linear_combination hL.1⟩,
      u_sub_one_mem_of_bezout hL, hL.2.1.2.2⟩⟩
  apply eq_inv_of_mul_eq_one_left
  rw [← map_mulFstRow hf rowU rowA rfl, ← hf.1 (mulFstRow rowU rowA rfl) L.v]
  apply map_fst_one hf
  dsimp [shiftFirst, mulFstRow, rowU, rowA]
  linear_combination hL.1

/-- **Opposite-Column Agreement**: `f (u, -v) = f (a, b)` for any Bézout completion in `SL₂(R)`. -/
theorem map_bezout_opposite {R G : Type*} [CommRing R] [CommGroup G]
    {m : Ideal R} {f : AdmissibleRow R m → G} (hf : IsMennickeSymbol m f)
    {L : BezoutRowLift R} (hL : IsBezoutRowLift m L) :
    f ⟨(L.u, -L.v), ⟨⟨L.a, -L.b, by linear_combination hL.1⟩,
      u_sub_one_mem_of_bezout hL, m.neg_mem hL.2.2⟩⟩ = f ⟨(L.a, L.b), hL.2.1⟩ := by
  let L' : BezoutRowLift R := ⟨L.u, L.b, L.a, L.v⟩
  have hL' : IsBezoutRowLift m L' :=
    ⟨by
      dsimp [L']
      linear_combination hL.1,
     ⟨⟨L.a, L.v, by linear_combination hL.1⟩, u_sub_one_mem_of_bezout hL, hL.2.1.2.2⟩,
     hL.2.2⟩
  let rowUV : AdmissibleRow R m :=
    ⟨(L.u, L.v), ⟨⟨L.a, L.b, by linear_combination hL.1⟩, u_sub_one_mem_of_bezout hL, hL.2.2⟩⟩
  have hneg : (⟨(L.u, -L.v), ⟨⟨L.a, -L.b, by linear_combination hL.1⟩,
      u_sub_one_mem_of_bezout hL, m.neg_mem hL.2.2⟩⟩ : AdmissibleRow R m) = negSndRow rowUV :=
    admissibleRow_ext rfl
  rw [hneg, map_negSndRow hf rowUV]
  have h1 := map_bezout_snd_inv hf hL'
  have h2 := map_bezout_fst_inv hf hL
  dsimp [rowUV, L'] at h1 ⊢
  rw [h1, h2, inv_inv]

/-- Defining relation set in `FreeAbelianGroup (AdmissibleRow R m)` generated by `(MS1a)`,
`(MS1b)`, and `(MS2)`. -/
def mennickeRelSet (R : Type*) [CommRing R] (m : Ideal R) :
    Set (FreeAbelianGroup (AdmissibleRow R m)) :=
  {z | ∃ (x : AdmissibleRow R m) (t : R),
      z = FreeAbelianGroup.of (shiftFirst t x) - FreeAbelianGroup.of x} ∪
  {z | ∃ (x : AdmissibleRow R m) (s : R) (hs : s ∈ m),
      z = FreeAbelianGroup.of (shiftSecond hs x) - FreeAbelianGroup.of x} ∪
  {z | ∃ (x y : AdmissibleRow R m) (h : x.1.1 = y.1.1),
      z = FreeAbelianGroup.of (mulSndRow x y h) - FreeAbelianGroup.of x - FreeAbelianGroup.of y}

/-- Additive relation subgroup of `FreeAbelianGroup (AdmissibleRow R m)`. -/
def mennickeRelSubgroup (R : Type*) [CommRing R] (m : Ideal R) :
    AddSubgroup (FreeAbelianGroup (AdmissibleRow R m)) :=
  AddSubgroup.closure (mennickeRelSet R m)

/-- Every generator in `mennickeRelSet R m` belongs to `mennickeRelSubgroup R m`. -/
theorem subset_mennickeRelSubgroup (R : Type*) [CommRing R] (m : Ideal R) :
    mennickeRelSet R m ⊆ (mennickeRelSubgroup R m : Set (FreeAbelianGroup (AdmissibleRow R m))) :=
  AddSubgroup.subset_closure

/-- The Bass–Milnor–Serre universal Mennicke reciprocity group `C(R, m)`. -/
structure MennickeQuot (R : Type*) [CommRing R] (m : Ideal R) where
  /-- Underlying coset in `FreeAbelianGroup (AdmissibleRow R m) ⧸ mennickeRelSubgroup R m`. -/
  toQuot : FreeAbelianGroup (AdmissibleRow R m) ⧸ mennickeRelSubgroup R m

/-- Extensionality for `MennickeQuot R m`. -/
theorem mennickeQuot_ext {R : Type*} [CommRing R] {m : Ideal R}
    {q₁ q₂ : MennickeQuot R m} (h : q₁.toQuot = q₂.toQuot) : q₁ = q₂ := by
  cases q₁
  cases q₂
  congr

/-- Multiplicative commutative group structure on `MennickeQuot R m`. -/
scoped instance instCommGroupMennickeQuot (R : Type*) [CommRing R] (m : Ideal R) :
    CommGroup (MennickeQuot R m) where
  mul q₁ q₂ := ⟨q₁.toQuot + q₂.toQuot⟩
  one := ⟨0⟩
  inv q := ⟨-q.toQuot⟩
  mul_assoc _ _ _ := mennickeQuot_ext (add_assoc _ _ _)
  one_mul _ := mennickeQuot_ext (zero_add _)
  mul_one _ := mennickeQuot_ext (add_zero _)
  inv_mul_cancel _ := mennickeQuot_ext (neg_add_cancel _)
  mul_comm _ _ := mennickeQuot_ext (add_comm _ _)

/-- Pointed identity witness on `MennickeQuot R m`. -/
scoped instance instInhabitedMennickeQuot (R : Type*) [CommRing R] (m : Ideal R) :
    Inhabited (MennickeQuot R m) := ⟨1⟩

/-- The universal Mennicke symbol `[(b / a)]_m : AdmissibleRow R m → MennickeQuot R m`. -/
def mennickeSym (R : Type*) [CommRing R] (m : Ideal R) (x : AdmissibleRow R m) :
    MennickeQuot R m := ⟨QuotientAddGroup.mk (FreeAbelianGroup.of x)⟩

private theorem mk_eq_zero_of_mem_relSet {R : Type*} [CommRing R] {m : Ideal R}
    {z : FreeAbelianGroup (AdmissibleRow R m)} (hz : z ∈ mennickeRelSet R m) :
    (QuotientAddGroup.mk z :
      FreeAbelianGroup (AdmissibleRow R m) ⧸ mennickeRelSubgroup R m) = 0 :=
  (QuotientAddGroup.eq_zero_iff z).mpr (AddSubgroup.subset_closure hz)

/-- The universal map `mennickeSym R m` satisfies `IsMennickeSymbol m`. -/
theorem isMennickeSymbol_mennickeSym (R : Type*) [CommRing R] (m : Ideal R) :
    IsMennickeSymbol m (mennickeSym R m) := by
  refine ⟨fun x t => mennickeQuot_ext ?_, fun x s hs => mennickeQuot_ext ?_,
    fun x y h => mennickeQuot_ext ?_⟩
  · have hq := mk_eq_zero_of_mem_relSet (Or.inl (Or.inl ⟨x, t, rfl⟩))
    rwa [QuotientAddGroup.mk_sub, sub_eq_zero] at hq
  · have hq := mk_eq_zero_of_mem_relSet (Or.inl (Or.inr ⟨x, s, hs, rfl⟩))
    rwa [QuotientAddGroup.mk_sub, sub_eq_zero] at hq
  · have hq := mk_eq_zero_of_mem_relSet (Or.inr ⟨x, y, h, rfl⟩)
    rwa [QuotientAddGroup.mk_sub, QuotientAddGroup.mk_sub, sub_sub, sub_eq_zero] at hq

@[scoped simp] theorem mennickeSym_oneZeroRow (R : Type*) [CommRing R] (m : Ideal R) :
    mennickeSym R m (oneZeroRow R m) = 1 := map_oneZeroRow (isMennickeSymbol_mennickeSym R m)

@[scoped simp] theorem mennickeSym_oneRow {R : Type*} [CommRing R] {m : Ideal R} {b : R}
    (hb : b ∈ m) : mennickeSym R m (oneRow m hb) = 1 :=
  map_oneRow (isMennickeSymbol_mennickeSym R m) hb

@[scoped simp] theorem mennickeSym_oneSubRow {R : Type*} [CommRing R] {m : Ideal R} {a : R}
    (ha : a - 1 ∈ m) : mennickeSym R m (oneSubRow m ha) = 1 :=
  map_oneSubRow (isMennickeSymbol_mennickeSym R m) ha

@[scoped simp] theorem mennickeSym_shiftFirst {R : Type*} [CommRing R] {m : Ideal R}
    (t : R) (x : AdmissibleRow R m) : mennickeSym R m (shiftFirst t x) = mennickeSym R m x :=
  (isMennickeSymbol_mennickeSym R m).1 x t

@[scoped simp] theorem mennickeSym_shiftSecond {R : Type*} [CommRing R] {m : Ideal R}
    {s : R} (hs : s ∈ m) (x : AdmissibleRow R m) :
    mennickeSym R m (shiftSecond hs x) = mennickeSym R m x :=
  (isMennickeSymbol_mennickeSym R m).2.1 x hs

@[scoped simp] theorem mennickeSym_negSndRow {R : Type*} [CommRing R] {m : Ideal R}
    (x : AdmissibleRow R m) : mennickeSym R m (negSndRow x) = mennickeSym R m x :=
  map_negSndRow (isMennickeSymbol_mennickeSym R m) x

/-- Second-coordinate multiplicativity in `MennickeQuot R m`. -/
theorem mennickeSym_mul_snd {R : Type*} [CommRing R] {m : Ideal R}
    (x y : AdmissibleRow R m) (h : x.1.1 = y.1.1) :
    mennickeSym R m (mulSndRow x y h) = mennickeSym R m x * mennickeSym R m y :=
  (isMennickeSymbol_mennickeSym R m).2.2 x y h

/-- Derived first-coordinate multiplicativity in `MennickeQuot R m`. -/
theorem mennickeSym_mul_fst {R : Type*} [CommRing R] {m : Ideal R}
    (x y : AdmissibleRow R m) (h : x.1.2 = y.1.2) :
    mennickeSym R m (mulFstRow x y h) = mennickeSym R m x * mennickeSym R m y :=
  map_mulFstRow (isMennickeSymbol_mennickeSym R m) x y h

/-- Bézout inverse identity `[(a, v)]_m = [(a, b)]_m⁻¹` in `MennickeQuot R m`. -/
theorem mennickeSym_bezout_inv {R : Type*} [CommRing R] {m : Ideal R}
    {L : BezoutRowLift R} (hL : IsBezoutRowLift m L) :
    mennickeSym R m ⟨(L.a, L.v), ⟨⟨L.u, L.b, by linear_combination hL.1⟩, hL.2.1.2.1, hL.2.2⟩⟩ =
      (mennickeSym R m ⟨(L.a, L.b), hL.2.1⟩)⁻¹ :=
  map_bezout_snd_inv (isMennickeSymbol_mennickeSym R m) hL

/-- Universal lift of any Mennicke symbol `f : AdmissibleRow R m → G` to `MennickeQuot R m →* G`. -/
noncomputable def mennickeLift {R G : Type*} [CommRing R] [CommGroup G] {m : Ideal R}
    {f : AdmissibleRow R m → G} (hf : IsMennickeSymbol m f) :
    MennickeQuot R m →* G :=
  let liftFree : FreeAbelianGroup (AdmissibleRow R m) →+ Additive G :=
    FreeAbelianGroup.lift (fun x => Additive.ofMul (f x))
  have hker : mennickeRelSubgroup R m ≤ liftFree.ker := by
    refine (AddSubgroup.closure_le liftFree.ker).mpr ?_
    intro z hz
    change liftFree z = 0
    rcases hz with (⟨x, t, rfl⟩ | ⟨x, s, hs, rfl⟩) | ⟨x, y, h, rfl⟩
    · simp only [liftFree, map_sub, FreeAbelianGroup.lift_apply_of, sub_eq_zero]
      exact congrArg Additive.ofMul (hf.1 x t)
    · simp only [liftFree, map_sub, FreeAbelianGroup.lift_apply_of, sub_eq_zero]
      exact congrArg Additive.ofMul (hf.2.1 x hs)
    · simp only [liftFree, map_sub, FreeAbelianGroup.lift_apply_of]
      rw [hf.2.2 x y h, ofMul_mul, sub_sub, sub_self]
  let descAdd : (FreeAbelianGroup (AdmissibleRow R m) ⧸ mennickeRelSubgroup R m) →+ Additive G :=
    QuotientAddGroup.lift (mennickeRelSubgroup R m) liftFree hker
  { toFun := fun q => Additive.toMul (descAdd q.toQuot)
    map_one' := by
      change Additive.toMul (descAdd 0) = 1
      rw [map_zero, toMul_zero]
    map_mul' := fun q₁ q₂ => by
      change Additive.toMul (descAdd (q₁.toQuot + q₂.toQuot)) =
        Additive.toMul (descAdd q₁.toQuot) * Additive.toMul (descAdd q₂.toQuot)
      rw [map_add, toMul_add] }

@[scoped simp] theorem mennickeLift_sym {R G : Type*} [CommRing R] [CommGroup G] {m : Ideal R}
    {f : AdmissibleRow R m → G} (hf : IsMennickeSymbol m f) (x : AdmissibleRow R m) :
    mennickeLift hf (mennickeSym R m x) = f x := by
  change Additive.toMul ((FreeAbelianGroup.lift fun y => Additive.ofMul (f y))
    (FreeAbelianGroup.of x)) = f x
  rw [FreeAbelianGroup.lift_apply_of, toMul_ofMul]

/-- Homomorphism extensionality on `MennickeQuot R m`. -/
theorem mennickeQuot_hom_ext {R G : Type*} [CommRing R] [CommGroup G] {m : Ideal R}
    {φ₁ φ₂ : MennickeQuot R m →* G}
    (h : ∀ x : AdmissibleRow R m, φ₁ (mennickeSym R m x) = φ₂ (mennickeSym R m x)) :
    φ₁ = φ₂ := by
  ext ⟨c⟩
  obtain ⟨w, rfl⟩ := QuotientAddGroup.mk_surjective c
  let mkHom (φ : MennickeQuot R m →* G) : FreeAbelianGroup (AdmissibleRow R m) →+ Additive G :=
    { toFun := fun z => Additive.ofMul (φ ⟨QuotientAddGroup.mk z⟩)
      map_zero' := by change Additive.ofMul (φ 1) = 0
                      rw [map_one, ofMul_one]
      map_add' := fun z₁ z₂ => by
        have hmul : (⟨QuotientAddGroup.mk (z₁ + z₂)⟩ : MennickeQuot R m) =
            ⟨QuotientAddGroup.mk z₁⟩ * ⟨QuotientAddGroup.mk z₂⟩ :=
          mennickeQuot_ext (QuotientAddGroup.mk_add _ z₁ z₂)
        rw [hmul, map_mul, ofMul_mul] }
  have hψ := FreeAbelianGroup.lift_ext (mkHom φ₁) (mkHom φ₂)
    (fun x => congrArg Additive.ofMul (h x))
  exact congrArg Additive.toMul (DFunLike.congr_fun hψ w)

/-- Uniqueness in the universal property of `MennickeQuot R m`. -/
theorem mennickeLift_unique {R G : Type*} [CommRing R] [CommGroup G] {m : Ideal R}
    {f : AdmissibleRow R m → G} (hf : IsMennickeSymbol m f) (φ : MennickeQuot R m →* G)
    (hφ : ∀ x : AdmissibleRow R m, φ (mennickeSym R m x) = f x) : φ = mennickeLift hf :=
  mennickeQuot_hom_ext (fun x => (hφ x).trans (mennickeLift_sym hf x).symm)

/-- Covariant functoriality `MennickeQuot R m₁ →* MennickeQuot R m₂` along `m₁ ≤ m₂`. -/
noncomputable def mennickeMapIdeal {R : Type*} [CommRing R] {m₁ m₂ : Ideal R}
    (hle : m₁ ≤ m₂) : MennickeQuot R m₁ →* MennickeQuot R m₂ :=
  mennickeLift (isMennickeSymbol_comap_ideal hle (isMennickeSymbol_mennickeSym R m₂))

@[scoped simp] theorem mennickeMapIdeal_sym {R : Type*} [CommRing R] {m₁ m₂ : Ideal R}
    (hle : m₁ ≤ m₂) (x : AdmissibleRow R m₁) :
    mennickeMapIdeal hle (mennickeSym R m₁ x) = mennickeSym R m₂ (mapIdealRow hle x) :=
  mennickeLift_sym _ x

/-- Identity functoriality law `mennickeMapIdeal (le_refl m) = MonoidHom.id _`. -/
theorem mennickeMapIdeal_refl {R : Type*} [CommRing R] (m : Ideal R) :
    mennickeMapIdeal (le_refl m) = MonoidHom.id (MennickeQuot R m) :=
  mennickeQuot_hom_ext (fun x => by rw [mennickeMapIdeal_sym]
                                    rfl)

/-- Composition law for `mennickeMapIdeal` along `m₁ ≤ m₂ ≤ m₃`. -/
theorem mennickeMapIdeal_comp {R : Type*} [CommRing R] {m₁ m₂ m₃ : Ideal R}
    (h₁₂ : m₁ ≤ m₂) (h₂₃ : m₂ ≤ m₃) :
    (mennickeMapIdeal h₂₃).comp (mennickeMapIdeal h₁₂) = mennickeMapIdeal (h₁₂.trans h₂₃) :=
  mennickeQuot_hom_ext (fun x => by simp only [MonoidHom.comp_apply, mennickeMapIdeal_sym]
                                    rfl)

/-- At the zero ideal `⊥`, `MennickeQuot R ⊥` is trivial (`Subsingleton`). -/
theorem subsingleton_mennickeQuot_bot (R : Type*) [CommRing R] :
    Subsingleton (MennickeQuot R ⊥) := by
  have hid : MonoidHom.id (MennickeQuot R ⊥) = 1 := mennickeQuot_hom_ext (fun x => by
    simpa using map_fst_one (isMennickeSymbol_mennickeSym R ⊥) x
      (sub_eq_zero.mp (Ideal.mem_bot.mp x.2.2.1)))
  refine ⟨fun x y => ?_⟩
  simpa using (DFunLike.congr_fun hid x).trans (DFunLike.congr_fun hid y).symm

/-- Over any field `K` and any ideal `m : Ideal K`, `MennickeQuot K m` is trivial. -/
theorem subsingleton_mennickeQuot_field (K : Type*) [Field K] (m : Ideal K) :
    Subsingleton (MennickeQuot K m) := by
  rcases Ideal.eq_bot_or_top m with rfl | rfl
  · exact subsingleton_mennickeQuot_bot K
  · have hid : MonoidHom.id (MennickeQuot K ⊤) = 1 := mennickeQuot_hom_ext (fun x => by
      change mennickeSym K ⊤ x = 1
      by_cases hx : x.1.1 = 0
      · have hb : x.1.2 ≠ 0 := fun hb0 => by
          rcases x.2.1 with ⟨u, v, huv⟩
          rw [hx, hb0, mul_zero, mul_zero, add_zero] at huv
          exact zero_ne_one huv
        rcases Ne.isUnit hb with ⟨v, hv⟩
        rw [← mennickeSym_shiftFirst ((1 - x.1.1) * (↑v⁻¹ : K)) x]
        refine map_fst_one (isMennickeSymbol_mennickeSym K ⊤) _ ?_
        dsimp [shiftFirst]
        rw [← hv, mul_assoc, Units.inv_mul, mul_one]
        ring
      · rcases Ne.isUnit hx with ⟨u, hu⟩
        have hs : (1 - x.1.2) * (↑u⁻¹ : K) ∈ (⊤ : Ideal K) := Submodule.mem_top
        let y : AdmissibleRow K ⊤ := shiftSecond hs x
        have hy2 : y.1.2 = 1 := by
          dsimp [y, shiftSecond]
          rw [← hu, mul_assoc, Units.inv_mul, mul_one]
          ring
        rw [← mennickeSym_shiftSecond hs x, ← mennickeSym_shiftFirst (1 - y.1.1) y]
        refine map_fst_one (isMennickeSymbol_mennickeSym K ⊤) _ ?_
        dsimp [shiftFirst]
        rw [hy2]
        ring)
    refine ⟨fun q₁ q₂ => ?_⟩
    simpa using (DFunLike.congr_fun hid q₁).trans (DFunLike.congr_fun hid q₂).symm

end UniversalMennickeQuotient

/-! ### Section 3: Number-Field Roots of Unity, Real Places, and `BmsReciprocityGroup` -/

section NumberFieldReciprocity

private theorem isIntegral_of_pow_eq_one {F : Type*} [Field F] {x : F} {n : ℕ}
    (hn : 0 < n) (hx : x ^ n = 1) : IsIntegral ℤ x :=
  ⟨Polynomial.X ^ n - 1, Polynomial.monic_X_pow_sub_C 1 hn.ne', by simp [hx]⟩

/-- Canonical group isomorphism `NumberField.Units.torsion F ≃* CommGroup.torsion Fˣ` identifying
integer torsion units of `𝓞 F` with all roots of unity in `F`. -/
noncomputable def fieldTorsionEquiv (F : Type*) [Field F] :
    NumberField.Units.torsion F ≃* CommGroup.torsion Fˣ where
  toFun ζ := ⟨Units.map (algebraMap (𝓞 F) F).toMonoidHom ζ.1, by
    rw [CommGroup.mem_torsion]
    obtain ⟨n, hn, hpow⟩ := isOfFinOrder_iff_pow_eq_one.mp ((CommGroup.mem_torsion ζ.1).mp ζ.2)
    exact isOfFinOrder_iff_pow_eq_one.mpr ⟨n, hn, by rw [← map_pow, hpow, map_one]⟩⟩
  invFun u :=
    let hfin : IsOfFinOrder u.1 := (CommGroup.mem_torsion u.1).mp u.2
    let hint_u : IsIntegral ℤ (u.1 : F) := by
      obtain ⟨n, hn, hp⟩ := isOfFinOrder_iff_pow_eq_one.mp hfin
      have hv : (u.1 : F) ^ n = 1 := by
        simpa [Units.val_pow_eq_pow_val] using congrArg Units.val hp
      exact isIntegral_of_pow_eq_one hn hv
    let hint_inv : IsIntegral ℤ ((u.1⁻¹ : Fˣ) : F) := by
      obtain ⟨n, hn, hp⟩ := isOfFinOrder_iff_pow_eq_one.mp hfin
      have hv : (u.1 : F) ^ n = 1 := by
        simpa [Units.val_pow_eq_pow_val] using congrArg Units.val hp
      exact isIntegral_of_pow_eq_one hn (by simp [hv])
    let uInt : (𝓞 F)ˣ := ⟨⟨(u.1 : F), hint_u⟩, ⟨((u.1⁻¹ : Fˣ) : F), hint_inv⟩,
      Subtype.ext (by change (u.1 : F) * ((u.1⁻¹ : Fˣ) : F) = 1
                      simp),
      Subtype.ext (by change ((u.1⁻¹ : Fˣ) : F) * (u.1 : F) = 1
                      simp)⟩
    ⟨uInt, (CommGroup.mem_torsion uInt).mpr <| by
      obtain ⟨n, hn, hp⟩ := isOfFinOrder_iff_pow_eq_one.mp hfin
      refine isOfFinOrder_iff_pow_eq_one.mpr ⟨n, hn, Units.ext (Subtype.ext ?_)⟩
      change (u.1 : F) ^ n = 1
      simpa [Units.val_pow_eq_pow_val] using congrArg Units.val hp⟩
  left_inv _ := Subtype.ext (Units.ext (Subtype.ext rfl))
  right_inv _ := Subtype.ext (Units.ext rfl)
  map_mul' _ _ := Subtype.ext (Units.ext rfl)

/-- Surjectivity of `fieldTorsionEquiv F` onto `CommGroup.torsion Fˣ`. -/
theorem surjective_fieldTorsionEquiv (F : Type*) [Field F] :
    Function.Surjective (fieldTorsionEquiv F) := (fieldTorsionEquiv F).surjective

scoped instance instFiniteFieldTorsion (F : Type*) [Field F] [NumberField F] :
    Finite (CommGroup.torsion Fˣ) :=
  Finite.of_equiv (NumberField.Units.torsion F) (fieldTorsionEquiv F).toEquiv

scoped instance instIsCyclicFieldTorsion (F : Type*) [Field F] [NumberField F] :
    IsCyclic (CommGroup.torsion Fˣ) :=
  isCyclic_of_surjective (fieldTorsionEquiv F).toMonoidHom (fieldTorsionEquiv F).surjective

/-- Over a number field `F`, `Nat.card (CommGroup.torsion Fˣ) = torsionOrder F` is positive. -/
theorem card_fieldTorsion_eq_order (F : Type*) [Field F] [NumberField F] :
    Nat.card (CommGroup.torsion Fˣ) = NumberField.Units.torsionOrder F ∧
      0 < Nat.card (CommGroup.torsion Fˣ) :=
  ⟨(Nat.card_congr (fieldTorsionEquiv F).symm.toEquiv).trans rfl, Nat.card_pos⟩

/-- Real infinite place attached to a real field embedding `σ : F →+* ℝ`. -/
noncomputable def realPlaceOfHom {F : Type*} [Field F] (σ : F →+* ℝ) :
    NumberField.InfinitePlace F := NumberField.InfinitePlace.mk (Complex.ofRealHom.comp σ)

/-- Every `realPlaceOfHom σ` is a real infinite place (`InfinitePlace.IsReal`). -/
theorem isReal_realPlaceOfHom {F : Type*} [Field F] (σ : F →+* ℝ) :
    (realPlaceOfHom σ).IsReal := by
  rw [realPlaceOfHom, NumberField.InfinitePlace.isReal_mk_iff,
    NumberField.ComplexEmbedding.isReal_iff]
  ext x
  simp

/-- A field `F` has a real embedding `F →+* ℝ` iff it has a real `InfinitePlace`. -/
theorem nonempty_realHom_iff_isReal {F : Type*} [Field F] :
    Nonempty (F →+* ℝ) ↔ ∃ w : NumberField.InfinitePlace F, w.IsReal :=
  ⟨fun ⟨σ⟩ => ⟨realPlaceOfHom σ, isReal_realPlaceOfHom σ⟩,
   fun ⟨_, hw⟩ => ⟨NumberField.InfinitePlace.embedding_of_isReal hw⟩⟩

/-- For a number field `F`, `0 < nrRealPlaces F` holds iff `Nonempty (F →+* ℝ)`. -/
theorem nrRealPlaces_pos_iff_realHom {F : Type*} [Field F] [NumberField F] :
    0 < NumberField.InfinitePlace.nrRealPlaces F ↔ Nonempty (F →+* ℝ) := by
  classical
  rw [Fintype.card_pos_iff, nonempty_subtype, nonempty_realHom_iff_isReal]

/-- A field `F` satisfies `NumberField.IsTotallyComplex F` iff `IsEmpty (F →+* ℝ)`. -/
theorem isTotallyComplex_iff_no_realHom {F : Type*} [Field F] :
    NumberField.IsTotallyComplex F ↔ IsEmpty (F →+* ℝ) := by
  rw [NumberField.isTotallyComplex_iff]
  refine ⟨fun h => ⟨fun σ => (NumberField.InfinitePlace.not_isReal_iff_isComplex.mpr
    (h (realPlaceOfHom σ))) (isReal_realPlaceOfHom σ)⟩, fun h w => ?_⟩
  rw [← NumberField.InfinitePlace.not_isReal_iff_isComplex]
  exact fun hw => h.false (NumberField.InfinitePlace.embedding_of_isReal hw)

/-- Under a real embedding `σ : F →+* ℝ`, every root of unity `ζ : Fˣ` satisfies `ζ ^ 2 = 1`. -/
theorem sq_eq_one_of_realHom {F : Type*} [Field F] (σ : F →+* ℝ) {ζ : Fˣ}
    (hζ : IsOfFinOrder ζ) : ζ ^ 2 = 1 := by
  obtain ⟨n, hn, hpow⟩ := isOfFinOrder_iff_pow_eq_one.mp hζ
  have hv : (ζ : F) ^ n = 1 := by simpa [Units.val_pow_eq_pow_val] using congrArg Units.val hpow
  have habs_pow : |σ (ζ : F)| ^ n = 1 := by rw [← abs_pow, ← map_pow, hv, map_one, abs_one]
  have habs : |σ (ζ : F)| = 1 := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · linarith [pow_lt_one₀ (abs_nonneg _) hlt hn.ne']
    · linarith [one_lt_pow₀ hgt hn.ne']
  have hsq_real : σ ((ζ : F) ^ 2) = σ 1 := by rw [map_pow, map_one, ← sq_abs, habs, one_pow]
  exact Units.ext (by simpa [Units.val_pow_eq_pow_val] using σ.injective hsq_real)

/-- Under a real embedding `σ : F →+* ℝ`, any root of unity `ζ : Fˣ` with `0 < σ ζ` equals `1`. -/
theorem eq_one_of_realHom_pos {F : Type*} [Field F] (σ : F →+* ℝ) {ζ : Fˣ}
    (hζ : IsOfFinOrder ζ) (hpos : 0 < σ (ζ : F)) : ζ = 1 := by
  have hsq : (ζ : F) ^ 2 = 1 := by
    simpa [Units.val_pow_eq_pow_val] using congrArg Units.val (sq_eq_one_of_realHom σ hζ)
  have hfac : (σ (ζ : F) - 1) * (σ (ζ : F) + 1) = 0 := by
    linear_combination (by rw [← map_pow, hsq, map_one] : (σ (ζ : F)) ^ 2 = 1)
  rcases mul_eq_zero.mp hfac with h1 | h2
  · apply Units.ext
    apply σ.injective
    rw [Units.val_one, map_one]
    linarith
  · linarith

/-- If a number field `F` has a real infinite place `w`, then `torsionOrder F = 2`. -/
theorem torsionOrder_eq_two_of_isReal {F : Type*} [Field F] [NumberField F]
    {w : NumberField.InfinitePlace F} (hw : w.IsReal) :
    NumberField.Units.torsionOrder F = 2 := by
  let σ : F →+* ℝ := NumberField.InfinitePlace.embedding_of_isReal hw
  obtain ⟨g, hg⟩ : ∃ g : NumberField.Units.torsion F,
      orderOf g = NumberField.Units.torsionOrder F := IsCyclic.exists_ofOrder_eq_natCard
  have hg_sq : g ^ 2 = 1 := (fieldTorsionEquiv F).injective (by
    rw [map_pow, map_one]
    exact Subtype.ext (sq_eq_one_of_realHom σ
      ((CommGroup.mem_torsion (fieldTorsionEquiv F g).1).mp (fieldTorsionEquiv F g).2)))
  exact Nat.dvd_antisymm (hg ▸ orderOf_dvd_of_pow_eq_one hg_sq)
    (even_iff_two_dvd.mp (NumberField.Units.even_torsionOrder F))

/-- Intrinsic Bass–Milnor–Serre reciprocity subgroup inside `NumberField.Units.torsion F`. -/
def bmsReciprocitySubgroup (F : Type*) [Field F] : Subgroup (NumberField.Units.torsion F) where
  carrier := {ζ | ∀ σ : F →+* ℝ, σ (ζ.1 : F) = 1}
  one_mem' σ := by change σ (((1 : (𝓞 F)ˣ) : (𝓞 F)ˣ) : F) = 1
                   rw [NumberField.Units.coe_one, map_one]
  mul_mem' {a b} ha hb σ := by change σ ((a.1 * b.1 : (𝓞 F)ˣ) : F) = 1
                               rw [NumberField.Units.coe_mul, map_mul, ha σ, hb σ, mul_one]
  inv_mem' {a} ha σ := by
    have hmul : σ (a.1 : F) * σ ((a.1⁻¹ : (𝓞 F)ˣ) : F) = 1 := by
      rw [← map_mul, ← NumberField.Units.coe_mul, mul_inv_cancel,
        NumberField.Units.coe_one, map_one]
    rwa [ha σ, one_mul] at hmul

/-- If `F` has a real embedding `σ : F →+* ℝ`, then `bmsReciprocitySubgroup F = ⊥`. -/
theorem bmsReciprocitySubgroup_eq_bot {F : Type*} [Field F] (σ : F →+* ℝ) :
    bmsReciprocitySubgroup F = ⊥ := by
  rw [eq_bot_iff]
  intro ζ hζ
  apply Subtype.ext
  apply NumberField.Units.coe_injective F
  change (ζ.1 : F) = ((1 : (𝓞 F)ˣ) : F)
  rw [NumberField.Units.coe_one]
  exact σ.injective ((hζ σ).trans (map_one σ).symm)

/-- Over any totally complex field `F`, `bmsReciprocitySubgroup F = ⊤`. -/
theorem bmsReciprocitySubgroup_eq_top (F : Type*) [Field F]
    [NumberField.IsTotallyComplex F] : bmsReciprocitySubgroup F = ⊤ := by
  ext ζ
  exact ⟨fun _ => trivial, fun _ σ => (isTotallyComplex_iff_no_realHom.mp ‹_›).elim σ⟩

/-- Real-positivity characterization of `bmsReciprocitySubgroup F`. -/
theorem mem_bmsReciprocity_iff_realPos {F : Type*} [Field F]
    (ζ : NumberField.Units.torsion F) :
    ζ ∈ bmsReciprocitySubgroup F ↔
      ∀ (w : NumberField.InfinitePlace F) (hw : w.IsReal),
        0 < NumberField.InfinitePlace.embedding_of_isReal hw (ζ.1 : F) := by
  refine ⟨fun h _ hw => by rw [h (NumberField.InfinitePlace.embedding_of_isReal hw)]
                           exact zero_lt_one, fun h σ => ?_⟩
  have hw : (realPlaceOfHom σ).IsReal := isReal_realPlaceOfHom σ
  have hemb : NumberField.InfinitePlace.embedding_of_isReal hw = σ := by
    ext x
    apply Complex.ofReal_injective
    rw [NumberField.InfinitePlace.embedding_of_isReal_apply hw x]
    have hreal : NumberField.ComplexEmbedding.IsReal (Complex.ofRealHom.comp σ) := by
      rw [NumberField.ComplexEmbedding.isReal_iff]
      ext y
      simp
    change (NumberField.InfinitePlace.embedding (NumberField.InfinitePlace.mk
      (Complex.ofRealHom.comp σ))) x = Complex.ofRealHom (σ x)
    rw [NumberField.InfinitePlace.embedding_mk_eq_of_isReal hreal]
    rfl
  have hpos : 0 < σ (ζ.1 : F) := hemb ▸ h (realPlaceOfHom σ) hw
  let u : CommGroup.torsion Fˣ := fieldTorsionEquiv F ζ
  have hu1 : u.1 = 1 := eq_one_of_realHom_pos σ ((CommGroup.mem_torsion u.1).mp u.2) hpos
  simpa [u, fieldTorsionEquiv] using congrArg (fun x : Fˣ => σ (x : F)) hu1

/-- The global Bass–Milnor–Serre reciprocity group `C_F` of a number field `F`. -/
def BmsReciprocityGroup (F : Type*) [Field F] : Type _ := ↥(bmsReciprocitySubgroup F)

/-- Commutative group structure on `BmsReciprocityGroup F`. -/
scoped instance instCommGroupBmsReciprocity (F : Type*) [Field F] :
    CommGroup (BmsReciprocityGroup F) := inferInstanceAs (CommGroup ↥(bmsReciprocitySubgroup F))

/-- Pointed identity witness on `BmsReciprocityGroup F`. -/
scoped instance instInhabitedBmsReciprocity (F : Type*) [Field F] :
    Inhabited (BmsReciprocityGroup F) := ⟨1⟩

scoped instance instFiniteBmsReciprocity (F : Type*) [Field F] [NumberField F] :
    Finite (BmsReciprocityGroup F) := Subtype.finite

scoped instance instIsCyclicBmsReciprocity (F : Type*) [Field F] [NumberField F] :
    IsCyclic (BmsReciprocityGroup F) := Subgroup.isCyclic (bmsReciprocitySubgroup F)

/-- **Real-Place Collapse**: for any `σ : F →+* ℝ`, `BmsReciprocityGroup F` is `Subsingleton`. -/
theorem subsingleton_bms_of_realHom {F : Type*} [Field F] (σ : F →+* ℝ) :
    Subsingleton (BmsReciprocityGroup F) :=
  ⟨fun ⟨_, h₁⟩ ⟨_, h₂⟩ => Subtype.ext (Subtype.ext
    (NumberField.Units.coe_injective F (σ.injective ((h₁ σ).trans (h₂ σ).symm))))⟩

/-- When `0 < nrRealPlaces F`, `BmsReciprocityGroup F` has cardinality `1`. -/
theorem card_bms_eq_one_of_realPlaces {F : Type*} [Field F] [NumberField F]
    (h : 0 < NumberField.InfinitePlace.nrRealPlaces F) :
    Nat.card (BmsReciprocityGroup F) = 1 := by
  obtain ⟨σ⟩ := nrRealPlaces_pos_iff_realHom.mp h
  have := subsingleton_bms_of_realHom σ
  exact Nat.card_unique

/-- Concrete real-place collapse over `ℚ` (via `Rat.castHom ℝ : ℚ →+* ℝ`). -/
theorem subsingleton_bms_rat : Subsingleton (BmsReciprocityGroup ℚ) :=
  subsingleton_bms_of_realHom (Rat.castHom ℝ)

/-- Over `ℚ`, `Nat.card (BmsReciprocityGroup ℚ) = 1`. -/
theorem card_bms_rat : Nat.card (BmsReciprocityGroup ℚ) = 1 := by
  have := subsingleton_bms_rat
  exact Nat.card_unique

/-- **Totally Imaginary Reciprocity Isomorphism**: when `F` is totally complex (`r₁(F) = 0`),
`BmsReciprocityGroup F` is canonically isomorphic to `rootsOfUnity (torsionOrder F) (𝓞 F)`. -/
noncomputable def bmsTotallyImagEquiv (F : Type*) [Field F] [NumberField F]
    [NumberField.IsTotallyComplex F] :
    BmsReciprocityGroup F ≃* rootsOfUnity (NumberField.Units.torsionOrder F) (𝓞 F) where
  toFun z := ⟨z.1.1, (NumberField.Units.rootsOfUnity_eq_torsion F).symm ▸ z.1.2⟩
  invFun w := ⟨⟨w.1, NumberField.Units.rootsOfUnity_eq_torsion F ▸ w.2⟩,
    fun σ => (isTotallyComplex_iff_no_realHom.mp ‹_›).elim σ⟩
  left_inv _ := Subtype.ext (Subtype.ext rfl)
  right_inv _ := Subtype.ext rfl
  map_mul' _ _ := Subtype.ext rfl

/-- Surjectivity of `bmsTotallyImagEquiv F`. -/
theorem surjective_bmsTotallyImagEquiv (F : Type*) [Field F] [NumberField F]
    [NumberField.IsTotallyComplex F] : Function.Surjective (bmsTotallyImagEquiv F) :=
  (bmsTotallyImagEquiv F).surjective

/-- Over totally complex `F`, `Nat.card (BmsReciprocityGroup F) = torsionOrder F`. -/
theorem card_bms_of_isTotallyComplex (F : Type*) [Field F] [NumberField F]
    [NumberField.IsTotallyComplex F] :
    Nat.card (BmsReciprocityGroup F) = NumberField.Units.torsionOrder F :=
  (Nat.card_congr (bmsTotallyImagEquiv F).toEquiv).trans
    (Nat.card_congr (MulEquiv.subgroupCongr (NumberField.Units.rootsOfUnity_eq_torsion F)).toEquiv)

/-- Over totally complex `F`, `Nat.card (BmsReciprocityGroup F)` is even. -/
theorem even_card_bms_totallyComplex (F : Type*) [Field F] [NumberField F]
    [NumberField.IsTotallyComplex F] : Even (Nat.card (BmsReciprocityGroup F)) :=
  (card_bms_of_isTotallyComplex F).symm ▸ NumberField.Units.even_torsionOrder F

scoped instance instCyclotomicFourRat :
    IsCyclotomicExtension {(4 : ℕ)} ℚ (CyclotomicField 4 ℚ) := by
  have : NeZero ((4 : ℕ) : ℚ) := ⟨by norm_num⟩
  exact CyclotomicField.isCyclotomicExtension 4 ℚ

scoped instance instCyclotomicSixRat :
    IsCyclotomicExtension {(6 : ℕ)} ℚ (CyclotomicField 6 ℚ) := by
  have : NeZero ((6 : ℕ) : ℚ) := ⟨by norm_num⟩
  exact CyclotomicField.isCyclotomicExtension 6 ℚ

scoped instance instTotallyComplexCycFour :
    NumberField.IsTotallyComplex (CyclotomicField 4 ℚ) :=
  IsCyclotomicExtension.Rat.isTotallyComplex (n := 4) (CyclotomicField 4 ℚ) (by decide)

scoped instance instTotallyComplexCycSix :
    NumberField.IsTotallyComplex (CyclotomicField 6 ℚ) :=
  IsCyclotomicExtension.Rat.isTotallyComplex (n := 6) (CyclotomicField 6 ℚ) (by decide)

/-- Over `ℚ(i)` (`CyclotomicField 4 ℚ`), `BmsReciprocityGroup` has order `4`. -/
theorem card_bms_cyclotomicFour : Nat.card (BmsReciprocityGroup (CyclotomicField 4 ℚ)) = 4 := by
  rw [card_bms_of_isTotallyComplex (CyclotomicField 4 ℚ),
    IsCyclotomicExtension.Rat.torsionOrder_eq (n := 4) (K := CyclotomicField 4 ℚ)]
  decide

/-- Over `ℚ(ω)` (`CyclotomicField 6 ℚ`), `BmsReciprocityGroup` has order `6`. -/
theorem card_bms_cyclotomicSix : Nat.card (BmsReciprocityGroup (CyclotomicField 6 ℚ)) = 6 := by
  rw [card_bms_of_isTotallyComplex (CyclotomicField 6 ℚ),
    IsCyclotomicExtension.Rat.torsionOrder_eq (n := 6) (K := CyclotomicField 6 ℚ)]
  decide

/-- Local residue unit isomorphism `(ZMod 5)ˣ ≃* BmsReciprocityGroup (CyclotomicField 4 ℚ)`. -/
noncomputable def modFiveBmsEquiv :
    (ZMod 5)ˣ ≃* BmsReciprocityGroup (CyclotomicField 4 ℚ) := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  refine mulEquivOfCyclicCardEq ?_
  rw [card_bms_cyclotomicFour, Nat.card_eq_fintype_card, ZMod.card_units_eq_totient]
  decide

/-- Local residue unit isomorphism `(ZMod 7)ˣ ≃* BmsReciprocityGroup (CyclotomicField 6 ℚ)`. -/
noncomputable def modSevenBmsEquiv :
    (ZMod 7)ˣ ≃* BmsReciprocityGroup (CyclotomicField 6 ℚ) := by
  have : Fact (Nat.Prime 7) := ⟨by decide⟩
  refine mulEquivOfCyclicCardEq ?_
  rw [card_bms_cyclotomicSix, Nat.card_eq_fintype_card, ZMod.card_units_eq_totient]
  decide

/-- Surjectivity of `modFiveBmsEquiv`. -/
theorem surjective_modFiveBmsEquiv : Function.Surjective modFiveBmsEquiv :=
  modFiveBmsEquiv.surjective

/-- Surjectivity of `modSevenBmsEquiv`. -/
theorem surjective_modSevenBmsEquiv : Function.Surjective modSevenBmsEquiv :=
  modSevenBmsEquiv.surjective

/-- Totally positive `4ℤ`-congruence unimodular pair `(a, b) ∈ ℤ × ℤ`. -/
def IsPosFourRow (p : ℤ × ℤ) : Prop :=
  IsCoprime p.1 p.2 ∧ p.1 - 1 ∈ Ideal.span {(4 : ℤ)} ∧ 0 < p.1

/-- The base pair `(1, 0)` satisfies `IsPosFourRow`. -/
theorem isPosFourRow_one_zero : IsPosFourRow (1, 0) := ⟨isCoprime_one_left, by simp, zero_lt_one⟩

/-- Type of totally positive `4ℤ`-congruence unimodular rows over `ℤ`. -/
def PosFourRow : Type := {p : ℤ × ℤ // IsPosFourRow p}

/-- The base row `(1, 0)` in `PosFourRow`. -/
def basePosFourRow : PosFourRow := ⟨(1, 0), isPosFourRow_one_zero⟩

/-- Default `(1, 0)` witness on `PosFourRow`. -/
scoped instance instInhabitedPosFourRow : Inhabited PosFourRow := ⟨basePosFourRow⟩

/-- For coprime integers `a, b`, the Jacobi symbol `J(b | |a|)` squares to `1`. -/
theorem jacobi_sq_eq_one_of_coprime {a b : ℤ} (hcop : IsCoprime a b) :
    jacobiSym b a.natAbs ^ 2 = 1 := by
  have hgcd : b.gcd a.natAbs = 1 := by
    rw [Int.gcd_comm]
    have h1 : a.gcd b = 1 := Int.isCoprime_iff_gcd_eq_one.mp hcop
    rwa [Int.gcd_eq_natAbs, Int.natAbs_natCast, ← Int.gcd_eq_natAbs]
  rcases jacobiSym.eq_one_or_neg_one hgcd with h | h
  · rw [h, one_pow]
  · rw [h, neg_one_sq]

/-- Concrete Jacobi quadratic reciprocity symbol `PosFourRow → rootsOfUnity 2 ℤ`. -/
def jacobiRowSym (x : PosFourRow) : rootsOfUnity 2 ℤ :=
  let j : ℤ := jacobiSym x.1.2 x.1.1.natAbs
  have hj2 : j ^ 2 = 1 := jacobi_sq_eq_one_of_coprime x.2.1
  let u : ℤˣ := ⟨j, j, by linear_combination hj2, by linear_combination hj2⟩
  ⟨u, (mem_rootsOfUnity 2 u).mpr (Units.ext (by change j ^ 2 = 1
                                                exact hj2))⟩

@[scoped simp] theorem jacobiRowSym_basePosFourRow : jacobiRowSym basePosFourRow = 1 :=
  Subtype.ext (Units.ext (by change jacobiSym 0 (1 : ℤ).natAbs = 1
                             norm_num))

/-- **(MS1a)** for `jacobiRowSym`: invariance under `(a, b) ↦ (a, b + t * a)` for `t : ℤ`. -/
theorem jacobiRowSym_shift_snd (x : PosFourRow) (t : ℤ) :
    jacobiRowSym ⟨(x.1.1, x.1.2 + t * x.1.1),
      ⟨isCoprime_add_mul_right x.2.1 t, x.2.2.1, x.2.2.2⟩⟩ = jacobiRowSym x :=
  Subtype.ext (Units.ext (by
    change jacobiSym (x.1.2 + t * x.1.1) x.1.1.natAbs = jacobiSym x.1.2 x.1.1.natAbs
    rw [jacobiSym.mod_left (x.1.2 + t * x.1.1) x.1.1.natAbs,
      jacobiSym.mod_left x.1.2 x.1.1.natAbs, Int.natAbs_of_nonneg x.2.2.2.le,
      Int.add_mul_emod_self_right]))

private theorem odd_natAbs_of_four_span {a : ℤ} (hpos : 0 < a)
    (hmem : a - 1 ∈ Ideal.span {(4 : ℤ)}) : Odd a.natAbs := by
  obtain ⟨k, hk⟩ := Ideal.mem_span_singleton.mp hmem
  exact ⟨2 * k.toNat, by omega⟩

/-- **(MS1b)** for `jacobiRowSym`: invariance under `(a, b) ↦ (a + s * b, b)` for `s ∈ (4)`. -/
theorem jacobiRowSym_shift_fst (x : PosFourRow) {s : ℤ}
    (hs : s ∈ Ideal.span {(4 : ℤ)}) (hpos : 0 < x.1.1 + s * x.1.2) :
    jacobiRowSym ⟨(x.1.1 + s * x.1.2, x.1.2),
      ⟨isCoprime_add_mul_left x.2.1 s, by
        have hrew : x.1.1 + s * x.1.2 - 1 = (x.1.1 - 1) + x.1.2 * s := by ring
        exact hrew ▸ Submodule.add_mem _ x.2.2.1 (Ideal.mul_mem_left _ x.1.2 hs), hpos⟩⟩ =
      jacobiRowSym x := by
  apply Subtype.ext
  apply Units.ext
  change jacobiSym x.1.2 (x.1.1 + s * x.1.2).natAbs = jacobiSym x.1.2 x.1.1.natAbs
  obtain ⟨m, rfl⟩ := Ideal.mem_span_singleton.mp hs
  have hab_mem : x.1.1 + 4 * m * x.1.2 - 1 ∈ Ideal.span {(4 : ℤ)} := by
    obtain ⟨k, hk⟩ := Ideal.mem_span_singleton.mp x.2.2.1
    exact Ideal.mem_span_singleton.mpr ⟨k + m * x.1.2, by linear_combination hk⟩
  rw [jacobiSym.mod_right x.1.2 (odd_natAbs_of_four_span x.2.2.2 x.2.2.1),
    jacobiSym.mod_right x.1.2 (odd_natAbs_of_four_span hpos hab_mem)]
  congr 1
  have hmod_int : ((x.1.1 + 4 * m * x.1.2).natAbs : ℤ) % (4 * (x.1.2.natAbs : ℤ)) =
      (x.1.1.natAbs : ℤ) % (4 * (x.1.2.natAbs : ℤ)) := by
    rw [Int.natAbs_of_nonneg hpos.le, Int.natAbs_of_nonneg x.2.2.2.le]
    rcases Int.natAbs_eq x.1.2 with hb_eq | hb_eq
    · have hrew : x.1.1 + 4 * m * x.1.2 = x.1.1 + m * (4 * (x.1.2.natAbs : ℤ)) := by
        linear_combination 4 * m * hb_eq
      rw [hrew, Int.add_mul_emod_self_right]
    · have hrew : x.1.1 + 4 * m * x.1.2 = x.1.1 + (-m) * (4 * (x.1.2.natAbs : ℤ)) := by
        linear_combination 4 * m * hb_eq
      rw [hrew, Int.add_mul_emod_self_right]
  exact_mod_cast hmod_int

/-- **(MS2)** for `jacobiRowSym`: multiplicativity in the second coordinate. -/
theorem jacobiRowSym_mul_snd (x y : PosFourRow) (h : x.1.1 = y.1.1) :
    jacobiRowSym ⟨(x.1.1, x.1.2 * y.1.2),
      ⟨x.2.1.mul_right (h ▸ y.2.1), x.2.2.1, x.2.2.2⟩⟩ =
      jacobiRowSym x * jacobiRowSym y :=
  Subtype.ext (Units.ext (by
    change jacobiSym (x.1.2 * y.1.2) x.1.1.natAbs =
      jacobiSym x.1.2 x.1.1.natAbs * jacobiSym y.1.2 y.1.1.natAbs
    rw [h, jacobiSym.mul_left]))

/-- Surjectivity of `jacobiRowSym` onto `rootsOfUnity 2 ℤ = {±1}`. -/
theorem jacobiRowSym_surjective : Function.Surjective jacobiRowSym := by
  intro ζ
  rcases Int.units_eq_one_or (ζ : ℤˣ) with h1 | hneg1
  · exact ⟨⟨(1, 3), ⟨isCoprime_one_left, by simp, zero_lt_one⟩⟩, Subtype.ext (by
      rw [h1]
      exact Units.ext (by change jacobiSym 3 (1 : ℤ).natAbs = 1
                          norm_num))⟩
  · exact ⟨⟨(17, 3), ⟨⟨-1, 6, by norm_num⟩,
      Ideal.mem_span_singleton.mpr ⟨4, by norm_num⟩, by norm_num⟩⟩, Subtype.ext (by
      rw [hneg1]
      exact Units.ext (by change jacobiSym 3 (17 : ℤ).natAbs = -1
                          norm_num))⟩

end NumberFieldReciprocity

/-! ### Section 4: Concrete Ground Configurations over `RingOfIntegers ℚ` and Sharpness -/

section GroundConfigurationsAndSharpness

/-- Pure-data ground configuration for an explicit `SL₂` congruence Bézout lift over `𝓞 ℚ`. -/
structure RatModulusSpec where
  /-- Rational integer modulus generator `n`. -/ modulusNat : ℕ
  /-- Admissible first entry `a ∈ 𝓞 ℚ`. -/ rowFst : 𝓞 ℚ
  /-- Admissible second entry `b ∈ 𝓞 ℚ`. -/ rowSnd : 𝓞 ℚ
  /-- Bézout cofactor `u ∈ 𝓞 ℚ`. -/ bezoutU : 𝓞 ℚ
  /-- Bézout cofactor `v ∈ 𝓞 ℚ`. -/ bezoutV : 𝓞 ℚ

/-- Validity predicate for `RatModulusSpec` modulo `(modulusNat)` in `𝓞 ℚ`. -/
def IsRatModulusSpec (S : RatModulusSpec) : Prop :=
  Ideal.span {(S.modulusNat : 𝓞 ℚ)} ≠ ⊥ ∧
    IsBezoutRowLift (Ideal.span {(S.modulusNat : 𝓞 ℚ)})
      ⟨S.rowFst, S.rowSnd, S.bezoutU, S.bezoutV⟩ ∧
    S.rowSnd ≠ 0

/-- Ground configuration 1: modulus `(3)` in `𝓞 ℚ` with row `(4, 3)` and cofactors `(-2, 3)`. -/
def ratModThreeSpec : RatModulusSpec := ⟨3, 4, 3, -2, 3⟩

/-- Default modulus-`(3)` witness on `RatModulusSpec`. -/
scoped instance instInhabitedRatModulusSpec : Inhabited RatModulusSpec := ⟨ratModThreeSpec⟩

/-- Ground configuration 2 (non-twin): modulus `(5)` in `𝓞 ℚ` with row `(11, 15)`. -/
def ratModFiveSpec : RatModulusSpec := ⟨5, 11, 15, 41, -30⟩

/-- The two ground configurations `ratModThreeSpec` and `ratModFiveSpec` are distinct. -/
theorem ratModThreeSpec_ne_five : ratModThreeSpec ≠ ratModFiveSpec := by
  intro h
  have hm : ratModThreeSpec.modulusNat = ratModFiveSpec.modulusNat := congrArg _ h
  dsimp [ratModThreeSpec, ratModFiveSpec] at hm
  omega

/-- Verification that `ratModThreeSpec` satisfies `IsRatModulusSpec`. -/
theorem isRatModulusSpec_three : IsRatModulusSpec ratModThreeSpec := by
  dsimp [IsRatModulusSpec, IsBezoutRowLift, IsAdmissiblePair, ratModThreeSpec]
  refine ⟨by rw [Ideal.span_singleton_eq_bot]
             norm_num, ⟨by norm_num, ⟨⟨-2, 3, by norm_num⟩,
    Ideal.mem_span_singleton.mpr ⟨1, by norm_num⟩,
    Ideal.mem_span_singleton.mpr ⟨1, by norm_num⟩⟩,
    Ideal.mem_span_singleton.mpr ⟨1, by norm_num⟩⟩, by norm_num⟩

/-- Verification that `ratModFiveSpec` satisfies `IsRatModulusSpec`. -/
theorem isRatModulusSpec_five : IsRatModulusSpec ratModFiveSpec := by
  dsimp [IsRatModulusSpec, IsBezoutRowLift, IsAdmissiblePair, ratModFiveSpec]
  refine ⟨by rw [Ideal.span_singleton_eq_bot]
             norm_num, ⟨by norm_num, ⟨⟨41, -30, by norm_num⟩,
    Ideal.mem_span_singleton.mpr ⟨2, by norm_num⟩,
    Ideal.mem_span_singleton.mpr ⟨3, by norm_num⟩⟩,
    Ideal.mem_span_singleton.mpr ⟨-6, by norm_num⟩⟩, by norm_num⟩

/-- Admissible row `(4, 3)` in `W_{(3)}(𝓞 ℚ)` extracted from `ratModThreeSpec`. -/
def ratModThreeRow : AdmissibleRow (𝓞 ℚ) (Ideal.span {(3 : 𝓞 ℚ)}) :=
  ⟨(4, 3), isRatModulusSpec_three.2.1.2.1⟩

/-- Admissible row `(11, 15)` in `W_{(5)}(𝓞 ℚ)` extracted from `ratModFiveSpec`. -/
def ratModFiveRow : AdmissibleRow (𝓞 ℚ) (Ideal.span {(5 : 𝓞 ℚ)}) :=
  ⟨(11, 15), isRatModulusSpec_five.2.1.2.1⟩

/-- Explicit Mennicke evaluation `[(3 / 4)]_{(3)} = 1` in `MennickeQuot (𝓞 ℚ) (3)`. -/
theorem mennickeSym_ratModThreeRow :
    mennickeSym (𝓞 ℚ) (Ideal.span {(3 : 𝓞 ℚ)}) ratModThreeRow = 1 := by
  rw [← mennickeSym_shiftFirst (-1) ratModThreeRow]
  apply map_fst_one (isMennickeSymbol_mennickeSym (𝓞 ℚ) _)
  dsimp [shiftFirst, ratModThreeRow]
  norm_num

/-- Explicit 3-step Euclidean Mennicke evaluation `[(15 / 11)]_{(5)} = 1` in
`MennickeQuot (𝓞 ℚ) (5)`. -/
theorem mennickeSym_ratModFiveRow :
    mennickeSym (𝓞 ℚ) (Ideal.span {(5 : 𝓞 ℚ)}) ratModFiveRow = 1 := by
  let r₁ := shiftFirst (-1) ratModFiveRow
  have hs₅ : (5 : 𝓞 ℚ) ∈ Ideal.span {(5 : 𝓞 ℚ)} := Ideal.mem_span_singleton_self 5
  let r₂ := shiftSecond hs₅ r₁
  rw [← mennickeSym_shiftFirst (-1) ratModFiveRow]
  change mennickeSym (𝓞 ℚ) _ r₁ = 1
  rw [← mennickeSym_shiftSecond hs₅ r₁]
  change mennickeSym (𝓞 ℚ) _ r₂ = 1
  rw [← mennickeSym_shiftFirst (-1) r₂]
  apply map_fst_one (isMennickeSymbol_mennickeSym (𝓞 ℚ) _)
  dsimp [r₂, r₁, shiftFirst, shiftSecond, ratModFiveRow]
  norm_num

/-- **Sharpness 1 (`r₁(F) ≥ 1` is indispensable)**: for totally complex `F`, `1 < |C_F|`. -/
theorem one_lt_card_bms_totallyComplex (F : Type*) [Field F] [NumberField F]
    [NumberField.IsTotallyComplex F] : 1 < Nat.card (BmsReciprocityGroup F) := by
  have hpos : 0 < Nat.card (BmsReciprocityGroup F) := Nat.card_pos
  obtain ⟨k, hk⟩ := even_card_bms_totallyComplex F
  omega

/-- Concrete `Nontrivial` witness for `BmsReciprocityGroup (CyclotomicField 4 ℚ)`. -/
theorem nontrivial_bms_cyclotomicFour :
    Nontrivial (BmsReciprocityGroup (CyclotomicField 4 ℚ)) :=
  Finite.one_lt_card_iff_nontrivial.mp (by rw [card_bms_cyclotomicFour]
                                           decide)

/-- **Sharpness 2 (`s ∈ m` is indispensable)**: dropping `s ∈ Ideal.span {4}` exits `IsPosFourRow`
and flips the Jacobi symbol at `(1, 3)` with `s = 2`. -/
theorem jacobiRowSym_unrestricted_ne :
    (2 : ℤ) ∉ Ideal.span {(4 : ℤ)} ∧ ¬ IsPosFourRow (1 + 2 * 3, 3) ∧
      ((jacobiRowSym ⟨(1, 3), ⟨isCoprime_one_left, by simp, zero_lt_one⟩⟩ : ℤˣ) : ℤ) ≠
        jacobiSym 3 (1 + 2 * 3 : ℤ).natAbs := by
  refine ⟨?_, ?_, ?_⟩
  · intro hmem
    obtain ⟨k, hk⟩ := Ideal.mem_span_singleton.mp hmem
    omega
  · intro hpos4
    obtain ⟨k, hk⟩ := Ideal.mem_span_singleton.mp hpos4.2.1
    omega
  · change jacobiSym 3 (1 : ℤ).natAbs ≠ jacobiSym 3 (1 + 2 * 3 : ℤ).natAbs
    norm_num

/-- **Sharpness 3a (Coprimality `IsCoprime a b` is indispensable for Bézout completion)**:
`¬ IsUnimodularPair ℤ (2, 2)` and `∀ c d : ℤ, 2 * d - 2 * c ≠ 1`. -/
theorem not_unimodular_two_two :
    ¬ IsUnimodularPair ℤ (2, 2) ∧ ∀ c d : ℤ, 2 * d - 2 * c ≠ 1 := by
  refine ⟨?_, fun c d => by omega⟩
  rintro ⟨u, v, huv⟩
  omega

/-- **Sharpness 3b (Congruence obstruction in `SL₂(ℤ)` without coprimality)**:
`(3, 6)` is congruent to `(1, 0)` modulo `(2)` yet fails `IsUnimodularPair` and has no lift to
`Matrix.SpecialLinearGroup (Fin 2) ℤ`. -/
theorem not_exists_sl2_three_six :
    ¬ IsUnimodularPair ℤ (3, 6) ∧ (3 : ℤ) - 1 ∈ Ideal.span {(2 : ℤ)} ∧
      (6 : ℤ) ∈ Ideal.span {(2 : ℤ)} ∧
      ¬ ∃ M : Matrix.SpecialLinearGroup (Fin 2) ℤ, (M.1 0 0, M.1 1 0) = (3, 6) := by
  refine ⟨fun ⟨u, v, huv⟩ => by omega, Ideal.mem_span_singleton.mpr ⟨1, by norm_num⟩,
    Ideal.mem_span_singleton.mpr ⟨3, by norm_num⟩, ?_⟩
  rintro ⟨M, hpair⟩
  have h0 : M.1 0 0 = 3 := congrArg Prod.fst hpair
  have h1 : M.1 1 0 = 6 := congrArg Prod.snd hpair
  have hdet : M.1.det = 1 := M.2
  rw [Matrix.det_fin_two, h0, h1] at hdet
  omega

end GroundConfigurationsAndSharpness

end Algebra.KTheory.BassMennickeQuot
