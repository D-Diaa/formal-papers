module

public import PaperLib.Combinatorics.Tiling.Sl2Tiling.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.GroupAction.Basic

import Mathlib.Algebra.GroupWithZero.Units.Fintype
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination

/-!
# Friezes over Commutative Rings, Tameness, and Unit Scaling

Algebraic foundations of friezes of width `m : ℕ` over arbitrary commutative rings `R` in
diagonal-row coordinates `(i : ℤ) (r : Fin (m + 1))` (corresponding to `(i, i + r)` in an
$\mathrm{SL}_2$-tiling): the diamond determinant condition `a * d - b * c = 1`, zero border rows,
semiregularity, regularity, and tameness (vanishing of every `3 × 3` contiguous diamond
determinant); restriction of tame $\mathrm{SL}_2$-tilings with vanishing boundaries; the bundled
types `TameFrieze`, `SemiregularTameFrieze`, and `RegularTameFrieze`; invertibility and
`2`-periodicity of the second and second-last rows; the free alternating unit scaling action of
`Rˣ` on `Frieze R m` and `TameFrieze R m`, yielding the product equivalence
`TameFrieze R m ≃ Rˣ × SemiregularTameFrieze R m` and orbit-quotient equivalence
`Quotient (MulAction.orbitRel Rˣ (TameFrieze R m)) ≃ SemiregularTameFrieze R m`; global
uniqueness of a tame frieze from its two initial diagonals `(F.entry 0, F.entry 1)` and `Fintype`
instances over finite rings; and concrete witnesses including the canonical width-`2` anti-periodic
regular tame frieze over any commutative ring and a width-`6` semiregular non-regular tame frieze
over `ZMod 5`.

## Main declarations

- `PaperLib.Frieze`, `PaperLib.Frieze.block2x2`, `PaperLib.Frieze.block3x3`,
  `PaperLib.Frieze.IsSemiregular`, `PaperLib.Frieze.IsRegular`,
  `PaperLib.Frieze.IsTame`, `PaperLib.Frieze.ofSl2Tiling`,
  `PaperLib.Frieze.ofTameSl2Tiling`
- `PaperLib.TameFrieze`, `PaperLib.SemiregularTameFrieze`,
  `PaperLib.RegularTameFrieze`
- `PaperLib.Frieze.row_one_mul_succ`, `PaperLib.Frieze.row_one_add_two`,
  `PaperLib.Frieze.row_penultimate_mul_succ`, `PaperLib.Frieze.row_penultimate_add_two`,
  `PaperLib.Frieze.rowOneUnit`, `PaperLib.Frieze.rowPenultimateUnit`
- `PaperLib.Frieze.instMulActionUnits`, `PaperLib.Frieze.smul_eq_self_iff`,
  `PaperLib.Frieze.isTame_smul_iff`, `PaperLib.TameFrieze.instMulActionUnits`,
  `PaperLib.TameFrieze.smul_eq_self_iff`,
  `PaperLib.Frieze.tameFriezeEquivProdSemiregular`,
  `PaperLib.Frieze.quotientUnitEquivSemiregular`
- `PaperLib.Frieze.IsTame.ext_zero_one`, `PaperLib.TameFrieze.ext_zero_one`,
  `PaperLib.TameFrieze.instFintype`, `PaperLib.SemiregularTameFrieze.instFintype`,
  `PaperLib.RegularTameFrieze.instFintype`
- `PaperLib.Frieze.antiPeriodicFrieze`, `PaperLib.Frieze.zmodFiveWidthSixFrieze`,
  `PaperLib.Frieze.zmodFiveWidthSixFrieze_isSemiregular`,
  `PaperLib.Frieze.not_zmodFiveWidthSixFrieze_isRegular`

## References

- H. S. M. Coxeter, *Frieze patterns*, Acta Arith. **18** (1971), 297–310,
  DOI `10.4064/aa-18-1-297-310`.
- J. H. Conway and H. S. M. Coxeter, *Triangulated polygons and frieze patterns*,
  Math. Gaz. **57** (1973), no. 400–401, 87–94 and 175–183, DOI `10.2307/3615561`.
- J. H. Conway and R. K. Guy, *The Book of Numbers*, Springer, 1996,
  DOI `10.1007/978-1-4612-4072-3`.
- S. Morier-Genoud, V. Ovsienko, and S. Tabachnikov, *2-frieze patterns and the cluster
  structure of the space of polygons*, Ann. Inst. Fourier (Grenoble) **62** (2012), no. 3,
  937–987, DOI `10.5802/aif.2713`.
- S. Morier-Genoud, *Coxeter's frieze patterns at the crossroads of algebra, geometry and
  combinatorics*, Bull. Lond. Math. Soc. **47** (2015), no. 6, 895–938,
  DOI `10.1112/blms/bdv070`.
- M. Cuntz and T. Holm, *Frieze patterns over integers and other subsets of the complex numbers*,
  J. Comb. Algebra **3** (2019), no. 2, 153–188, DOI `10.4171/jca/29`.
-/

public section

open Matrix

namespace PaperLib

/-- A frieze of width `m` over a commutative ring `R`, parameterized in diagonal-row coordinates
`(i : ℤ) (r : Fin (m + 1))` corresponding to entry `(i, i + r)` of an $\mathrm{SL}_2$-tiling.
Rows `0` and `m` vanish identically, and every `2 × 2` diamond satisfies `a * d - b * c = 1`. -/
@[ext]
structure Frieze (R : Type*) [CommRing R] (m : ℕ) where
  /-- The entry in diagonal shift `i : ℤ` and row `r : Fin (m + 1)`. -/
  entry : ℤ → Fin (m + 1) → R
  /-- The top border row (`r = 0`) vanishes identically. -/
  border_zero_top : ∀ i : ℤ, entry i 0 = 0
  /-- The bottom border row (`r = m`) vanishes identically. -/
  border_zero_bot : ∀ i : ℤ, entry i (Fin.last m) = 0
  /-- Every `2 × 2` diamond of four contiguous entries satisfies `a * d - b * c = 1`. -/
  diamond_det_one : ∀ (i : ℤ) (r : ℕ) (h1 : 1 ≤ r) (h2 : r + 1 ≤ m),
    entry i ⟨r, by omega⟩ * entry (i + 1) ⟨r, by omega⟩ -
      entry (i + 1) ⟨r - 1, by omega⟩ * entry i ⟨r + 1, by omega⟩ = 1

namespace Frieze

attribute [simp, grind =] border_zero_top border_zero_bot

section BasicAPI

variable {R S : Type*} [CommRing R] [CommRing S] {m : ℕ}

/-- Explicit `2 × 2` matrix of a diamond in `F : Frieze R m` with left corner `(i, r)`
(`1 ≤ r` and `r + 1 ≤ m`), matching `PaperLib.Matrix.sl2Block2x2 M i (i + r)`. -/
@[expose]
def block2x2 (F : Frieze R m) (i : ℤ) (r : ℕ) (h1 : 1 ≤ r) (h2 : r + 1 ≤ m) :
    Matrix (Fin 2) (Fin 2) R :=
  Matrix.of ![![F.entry i ⟨r, by omega⟩, F.entry i ⟨r + 1, by omega⟩],
    ![F.entry (i + 1) ⟨r - 1, by omega⟩, F.entry (i + 1) ⟨r, by omega⟩]]

theorem block2x2_def (F : Frieze R m) (i : ℤ) (r : ℕ) (h1 : 1 ≤ r) (h2 : r + 1 ≤ m) :
    F.block2x2 i r h1 h2 =
      Matrix.of ![![F.entry i ⟨r, by omega⟩, F.entry i ⟨r + 1, by omega⟩],
        ![F.entry (i + 1) ⟨r - 1, by omega⟩, F.entry (i + 1) ⟨r, by omega⟩]] := rfl

@[simp, grind =]
theorem block2x2_apply (F : Frieze R m) (i : ℤ) (r : ℕ) (h1 : 1 ≤ r) (h2 : r + 1 ≤ m)
    (a b : Fin 2) :
    F.block2x2 i r h1 h2 a b =
      ![![F.entry i ⟨r, by omega⟩, F.entry i ⟨r + 1, by omega⟩],
        ![F.entry (i + 1) ⟨r - 1, by omega⟩, F.entry (i + 1) ⟨r, by omega⟩]] a b := rfl

/-- Every `2 × 2` diamond block of a frieze has determinant `1`. -/
@[simp, grind =]
theorem det_block2x2 (F : Frieze R m) (i : ℤ) (r : ℕ) (h1 : 1 ≤ r) (h2 : r + 1 ≤ m) :
    (F.block2x2 i r h1 h2).det = 1 := by
  rw [block2x2, det_fin_two]
  simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [mul_comm (F.entry i ⟨r + 1, by omega⟩)]
  exact F.diamond_det_one i r h1 h2

/-- Entrywise evaluation of `F.border_zero_bot` using `⟨m, Nat.lt_succ_self m⟩`. -/
theorem entry_last_mk (F : Frieze R m) (i : ℤ) :
    F.entry i ⟨m, Nat.lt_succ_self m⟩ = 0 := F.border_zero_bot i

/-- The `3 × 3` contiguous diamond block of `F : Frieze R m` with top-left corner `(i, r)`
(`2 ≤ r` and `r + 2 ≤ m`), matching `PaperLib.Matrix.centeredBlock3x3 M (i + 1) (i + 1 + r)`. -/
@[expose]
def block3x3 (F : Frieze R m) (i : ℤ) (r : ℕ) (h1 : 2 ≤ r) (h2 : r + 2 ≤ m) :
    Matrix (Fin 3) (Fin 3) R :=
  Matrix.of
    ![![F.entry i ⟨r, by omega⟩, F.entry i ⟨r + 1, by omega⟩, F.entry i ⟨r + 2, by omega⟩],
      ![F.entry (i + 1) ⟨r - 1, by omega⟩, F.entry (i + 1) ⟨r, by omega⟩,
        F.entry (i + 1) ⟨r + 1, by omega⟩],
      ![F.entry (i + 2) ⟨r - 2, by omega⟩, F.entry (i + 2) ⟨r - 1, by omega⟩,
        F.entry (i + 2) ⟨r, by omega⟩]]

theorem block3x3_def (F : Frieze R m) (i : ℤ) (r : ℕ) (h1 : 2 ≤ r) (h2 : r + 2 ≤ m) :
    F.block3x3 i r h1 h2 =
      Matrix.of
        ![![F.entry i ⟨r, by omega⟩, F.entry i ⟨r + 1, by omega⟩, F.entry i ⟨r + 2, by omega⟩],
          ![F.entry (i + 1) ⟨r - 1, by omega⟩, F.entry (i + 1) ⟨r, by omega⟩,
            F.entry (i + 1) ⟨r + 1, by omega⟩],
          ![F.entry (i + 2) ⟨r - 2, by omega⟩, F.entry (i + 2) ⟨r - 1, by omega⟩,
            F.entry (i + 2) ⟨r, by omega⟩]] := rfl

@[simp, grind =]
theorem block3x3_apply (F : Frieze R m) (i : ℤ) (r : ℕ) (h1 : 2 ≤ r) (h2 : r + 2 ≤ m)
    (a b : Fin 3) :
    F.block3x3 i r h1 h2 a b =
      ![![F.entry i ⟨r, by omega⟩, F.entry i ⟨r + 1, by omega⟩, F.entry i ⟨r + 2, by omega⟩],
        ![F.entry (i + 1) ⟨r - 1, by omega⟩, F.entry (i + 1) ⟨r, by omega⟩,
          F.entry (i + 1) ⟨r + 1, by omega⟩],
        ![F.entry (i + 2) ⟨r - 2, by omega⟩, F.entry (i + 2) ⟨r - 1, by omega⟩,
          F.entry (i + 2) ⟨r, by omega⟩]] a b := rfl

/-- Laplace expansion of `(F.block3x3 i r h1 h2).det` along the top row (`i`). -/
theorem det_block3x3_row0 (F : Frieze R m) (i : ℤ) (r : ℕ) (h1 : 2 ≤ r) (h2 : r + 2 ≤ m) :
    (F.block3x3 i r h1 h2).det =
      F.entry i ⟨r, by omega⟩ *
        (F.entry (i + 1) ⟨r, by omega⟩ * F.entry (i + 2) ⟨r, by omega⟩ -
          F.entry (i + 1) ⟨r + 1, by omega⟩ * F.entry (i + 2) ⟨r - 1, by omega⟩) -
      F.entry i ⟨r + 1, by omega⟩ *
        (F.entry (i + 1) ⟨r - 1, by omega⟩ * F.entry (i + 2) ⟨r, by omega⟩ -
          F.entry (i + 1) ⟨r + 1, by omega⟩ * F.entry (i + 2) ⟨r - 2, by omega⟩) +
      F.entry i ⟨r + 2, by omega⟩ *
        (F.entry (i + 1) ⟨r - 1, by omega⟩ * F.entry (i + 2) ⟨r - 1, by omega⟩ -
          F.entry (i + 1) ⟨r, by omega⟩ * F.entry (i + 2) ⟨r - 2, by omega⟩) := by
  rw [block3x3, det_fin_three]
  simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

/-- Laplace expansion of `(F.block3x3 i r h1 h2).det` along the bottom row (`i + 2`). -/
theorem det_block3x3_row2 (F : Frieze R m) (i : ℤ) (r : ℕ) (h1 : 2 ≤ r) (h2 : r + 2 ≤ m) :
    (F.block3x3 i r h1 h2).det =
      F.entry (i + 2) ⟨r - 2, by omega⟩ *
        (F.entry i ⟨r + 1, by omega⟩ * F.entry (i + 1) ⟨r + 1, by omega⟩ -
          F.entry i ⟨r + 2, by omega⟩ * F.entry (i + 1) ⟨r, by omega⟩) -
      F.entry (i + 2) ⟨r - 1, by omega⟩ *
        (F.entry i ⟨r, by omega⟩ * F.entry (i + 1) ⟨r + 1, by omega⟩ -
          F.entry i ⟨r + 2, by omega⟩ * F.entry (i + 1) ⟨r - 1, by omega⟩) +
      F.entry (i + 2) ⟨r, by omega⟩ *
        (F.entry i ⟨r, by omega⟩ * F.entry (i + 1) ⟨r, by omega⟩ -
          F.entry i ⟨r + 1, by omega⟩ * F.entry (i + 1) ⟨r - 1, by omega⟩) := by
  rw [block3x3, det_fin_three]
  simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

/-- A frieze `F : Frieze R m` is *semiregular* if its second row (`r = 1`) consists solely of `1`s
whenever `1 ≤ m`. -/
@[expose]
def IsSemiregular (F : Frieze R m) : Prop :=
  ∀ (h : 1 ≤ m) (i : ℤ), F.entry i ⟨1, Nat.lt_succ_of_le h⟩ = 1

theorem isSemiregular_def (F : Frieze R m) :
    F.IsSemiregular = ∀ (h : 1 ≤ m) (i : ℤ), F.entry i ⟨1, Nat.lt_succ_of_le h⟩ = 1 := rfl

theorem isSemiregular_iff (F : Frieze R m) (hm : 1 ≤ m) :
    F.IsSemiregular ↔ ∀ i : ℤ, F.entry i ⟨1, Nat.lt_succ_of_le hm⟩ = 1 :=
  ⟨fun h ↦ h hm, fun h _ ↦ h⟩

theorem IsSemiregular.entry_one {F : Frieze R m} (hF : F.IsSemiregular) (hm : 1 ≤ m) (i : ℤ) :
    F.entry i ⟨1, Nat.lt_succ_of_le hm⟩ = 1 := hF hm i

/-- A frieze `F : Frieze R m` is *regular* if both its second row (`r = 1`) and its second-last
row (`r = m - 1`) consist solely of `1`s whenever `1 ≤ m`. -/
@[expose]
def IsRegular (F : Frieze R m) : Prop :=
  F.IsSemiregular ∧ ∀ (h : 1 ≤ m) (i : ℤ), F.entry i ⟨m - 1, by omega⟩ = 1

theorem isRegular_def (F : Frieze R m) :
    F.IsRegular =
      (F.IsSemiregular ∧ ∀ (h : 1 ≤ m) (i : ℤ), F.entry i ⟨m - 1, by omega⟩ = 1) := rfl

theorem IsRegular.isSemiregular {F : Frieze R m} (hF : F.IsRegular) : F.IsSemiregular := hF.1

theorem IsRegular.entry_one {F : Frieze R m} (hF : F.IsRegular) (hm : 1 ≤ m) (i : ℤ) :
    F.entry i ⟨1, Nat.lt_succ_of_le hm⟩ = 1 := hF.1 hm i

theorem IsRegular.entry_penultimate {F : Frieze R m} (hF : F.IsRegular) (hm : 1 ≤ m) (i : ℤ) :
    F.entry i ⟨m - 1, by omega⟩ = 1 := hF.2 hm i

theorem isRegular_iff (F : Frieze R m) (hm : 1 ≤ m) :
    F.IsRegular ↔
      (∀ i : ℤ, F.entry i ⟨1, Nat.lt_succ_of_le hm⟩ = 1) ∧
        (∀ i : ℤ, F.entry i ⟨m - 1, by omega⟩ = 1) :=
  ⟨fun h ↦ ⟨h.1 hm, h.2 hm⟩, fun ⟨h1, h2⟩ ↦ ⟨fun _ ↦ h1, fun _ ↦ h2⟩⟩

/-- For `m = 1` over a nontrivial commutative ring, no frieze is semiregular. -/
theorem not_isSemiregular_of_eq_one [Nontrivial R] (F : Frieze R 1) : ¬F.IsSemiregular := by
  intro h
  have h1 := h (le_refl 1) 0
  have h0 : F.entry 0 ⟨1, by omega⟩ = 0 := F.border_zero_bot 0
  rw [h0] at h1
  exact zero_ne_one h1

/-- For `m = 1` over a nontrivial commutative ring, no frieze is regular. -/
theorem not_isRegular_of_eq_one [Nontrivial R] (F : Frieze R 1) : ¬F.IsRegular :=
  fun h ↦ not_isSemiregular_of_eq_one F h.1

/-- For width `m = 2`, regularity coincides with semiregularity. -/
theorem isRegular_iff_isSemiregular_of_eq_two (F : Frieze R 2) :
    F.IsRegular ↔ F.IsSemiregular :=
  ⟨fun h ↦ h.1, fun h ↦ ⟨h, fun hm i ↦ h hm i⟩⟩

/-- A frieze `F : Frieze R m` is *tame* if every `3 × 3` diamond of nine contiguous entries inside
the frieze has determinant `0`. -/
@[expose]
def IsTame (F : Frieze R m) : Prop :=
  ∀ (i : ℤ) (r : ℕ) (h1 : 2 ≤ r) (h2 : r + 2 ≤ m), (F.block3x3 i r h1 h2).det = 0

theorem isTame_def (F : Frieze R m) :
    F.IsTame =
      ∀ (i : ℤ) (r : ℕ) (h1 : 2 ≤ r) (h2 : r + 2 ≤ m), (F.block3x3 i r h1 h2).det = 0 := rfl

theorem IsTame.det_block3x3_eq_zero {F : Frieze R m} (hF : F.IsTame) (i : ℤ) (r : ℕ)
    (h1 : 2 ≤ r) (h2 : r + 2 ≤ m) : (F.block3x3 i r h1 h2).det = 0 := hF i r h1 h2

/-- Pushforward of a frieze along a ring homomorphism `φ : R →+* S`. -/
@[expose]
def map (φ : R →+* S) (F : Frieze R m) : Frieze S m where
  entry i r := φ (F.entry i r)
  border_zero_top i := by simp
  border_zero_bot i := by simp
  diamond_det_one i r h1 h2 := by
    have h := congrArg φ (F.diamond_det_one i r h1 h2)
    simpa [map_sub, map_mul, map_one] using h

@[simp, grind =]
theorem map_entry (φ : R →+* S) (F : Frieze R m) (i : ℤ) (r : Fin (m + 1)) :
    (F.map φ).entry i r = φ (F.entry i r) := rfl

theorem IsTame.map {F : Frieze R m} (hF : F.IsTame) (φ : R →+* S) : (F.map φ).IsTame := by
  intro i r h1 h2
  have hblk : (F.map φ).block3x3 i r h1 h2 = (F.block3x3 i r h1 h2).map φ := by
    ext a b; fin_cases a <;> fin_cases b <;> rfl
  rw [hblk, ← RingHom.mapMatrix_apply, ← RingHom.map_det, hF i r h1 h2, map_zero]

theorem IsSemiregular.map {F : Frieze R m} (hF : F.IsSemiregular) (φ : R →+* S) :
    (F.map φ).IsSemiregular := fun hm i ↦ by
  simp [hF hm i]

theorem IsRegular.map {F : Frieze R m} (hF : F.IsRegular) (φ : R →+* S) :
    (F.map φ).IsRegular :=
  ⟨hF.1.map φ, fun hm i ↦ by simp [hF.2 hm i]⟩

end BasicAPI

section OfSl2Tiling

variable {R : Type*} [CommRing R] {m : ℕ}

/-- Restrict an $\mathrm{SL}_2$-tiling `M : Matrix ℤ ℤ R` vanishing on diagonals `j = i` and
`j = i + m` to a `Frieze R m` via `(i, r) ↦ M i (i + r)`. -/
@[expose]
def ofSl2Tiling (M : Matrix ℤ ℤ R) (hM : PaperLib.Matrix.IsSl2Tiling M)
    (htop : ∀ i : ℤ, M i i = 0) (hbot : ∀ i : ℤ, M i (i + m) = 0) : Frieze R m where
  entry i r := M i (i + (r : ℤ))
  border_zero_top i := by simpa using htop i
  border_zero_bot i := by simpa using hbot i
  diamond_det_one i r h1 h2 := by
    have hd := PaperLib.Matrix.isSl2Tiling_iff.mp hM i (i + (r : ℤ))
    have hrm1 : i + 1 + ((r - 1 : ℕ) : ℤ) = i + (r : ℤ) := by omega
    have hrp1 : i + ((r + 1 : ℕ) : ℤ) = i + (r : ℤ) + 1 := by omega
    have hir : i + 1 + (r : ℤ) = i + (r : ℤ) + 1 := by omega
    rw [hrm1, hrp1, hir]
    linear_combination hd

@[simp, grind =]
theorem ofSl2Tiling_entry (M : Matrix ℤ ℤ R) (hM : PaperLib.Matrix.IsSl2Tiling M)
    (htop : ∀ i : ℤ, M i i = 0) (hbot : ∀ i : ℤ, M i (i + m) = 0)
    (i : ℤ) (r : Fin (m + 1)) :
    (ofSl2Tiling M hM htop hbot).entry i r = M i (i + (r : ℤ)) := rfl

/-- The `2 × 2` blocks of `ofSl2Tiling` coincide with `PaperLib.Matrix.sl2Block2x2 M i (i + r)`.
-/
theorem block2x2_ofSl2Tiling (M : Matrix ℤ ℤ R) (hM : PaperLib.Matrix.IsSl2Tiling M)
    (htop : ∀ i : ℤ, M i i = 0) (hbot : ∀ i : ℤ, M i (i + m) = 0)
    (i : ℤ) (r : ℕ) (h1 : 1 ≤ r) (h2 : r + 1 ≤ m) :
    (ofSl2Tiling M hM htop hbot).block2x2 i r h1 h2 =
      PaperLib.Matrix.sl2Block2x2 M i (i + (r : ℤ)) := by
  ext a b
  fin_cases a <;> fin_cases b
  · rfl
  · exact congrArg (M i) (by dsimp; omega)
  · exact congrArg (M (i + 1)) (by dsimp; omega)
  · exact congrArg (M (i + 1)) (by dsimp; omega)

/-- The `3 × 3` blocks of `ofSl2Tiling` coincide with
`PaperLib.Matrix.centeredBlock3x3 M (i + 1) (i + 1 + r)`. -/
theorem block3x3_ofSl2Tiling (M : Matrix ℤ ℤ R) (hM : PaperLib.Matrix.IsSl2Tiling M)
    (htop : ∀ i : ℤ, M i i = 0) (hbot : ∀ i : ℤ, M i (i + m) = 0)
    (i : ℤ) (r : ℕ) (h1 : 2 ≤ r) (h2 : r + 2 ≤ m) :
    (ofSl2Tiling M hM htop hbot).block3x3 i r h1 h2 =
      PaperLib.Matrix.centeredBlock3x3 M (i + 1) (i + 1 + (r : ℤ)) := by
  ext a b
  fin_cases a <;> fin_cases b
  · exact congrArg₂ (fun x y ↦ M x y) (by dsimp; omega) (by dsimp; omega)
  · exact congrArg₂ (fun x y ↦ M x y) (by dsimp; omega) (by dsimp; omega)
  · exact congrArg₂ (fun x y ↦ M x y) (by dsimp; omega) (by dsimp; omega)
  · exact congrArg (M (i + 1)) (by dsimp; omega)
  · rfl
  · exact congrArg (M (i + 1)) (by dsimp; omega)
  · exact congrArg₂ (fun x y ↦ M x y) (by dsimp; omega) (by dsimp; omega)
  · exact congrArg₂ (fun x y ↦ M x y) (by dsimp; omega) (by dsimp; omega)
  · exact congrArg₂ (fun x y ↦ M x y) (by dsimp; omega) (by dsimp; omega)

/-- Restricting a tame $\mathrm{SL}_2$-tiling yields a tame frieze. -/
theorem isTame_ofSl2Tiling (M : Matrix ℤ ℤ R) (hM : PaperLib.Matrix.IsTameSl2Tiling M)
    (htop : ∀ i : ℤ, M i i = 0) (hbot : ∀ i : ℤ, M i (i + m) = 0) :
    (ofSl2Tiling M hM.isSl2Tiling htop hbot).IsTame := by
  intro i r h1 h2
  rw [block3x3_ofSl2Tiling]
  exact hM.det_centeredBlock3x3_eq_zero (i + 1) (i + 1 + (r : ℤ))

/-- Restrict a tame $\mathrm{SL}_2$-tiling `M : Matrix ℤ ℤ R` vanishing on diagonals `j = i` and
`j = i + m` to a `Frieze R m`. -/
@[expose]
def ofTameSl2Tiling (M : Matrix ℤ ℤ R) (hM : PaperLib.Matrix.IsTameSl2Tiling M)
    (htop : ∀ i : ℤ, M i i = 0) (hbot : ∀ i : ℤ, M i (i + m) = 0) : Frieze R m :=
  ofSl2Tiling M hM.isSl2Tiling htop hbot

@[simp, grind =]
theorem ofTameSl2Tiling_entry (M : Matrix ℤ ℤ R) (hM : PaperLib.Matrix.IsTameSl2Tiling M)
    (htop : ∀ i : ℤ, M i i = 0) (hbot : ∀ i : ℤ, M i (i + m) = 0)
    (i : ℤ) (r : Fin (m + 1)) :
    (ofTameSl2Tiling M hM htop hbot).entry i r = M i (i + (r : ℤ)) := rfl

theorem isTame_ofTameSl2Tiling (M : Matrix ℤ ℤ R) (hM : PaperLib.Matrix.IsTameSl2Tiling M)
    (htop : ∀ i : ℤ, M i i = 0) (hbot : ∀ i : ℤ, M i (i + m) = 0) :
    (ofTameSl2Tiling M hM htop hbot).IsTame :=
  isTame_ofSl2Tiling M hM htop hbot

end OfSl2Tiling

end Frieze

/-! ### Bundled Tame, Semiregular Tame, and Regular Tame Friezes -/

/-- A bundled tame frieze of width `m` over `R`. -/
@[ext]
structure TameFrieze (R : Type*) [CommRing R] (m : ℕ) where
  /-- The underlying frieze. -/
  toFrieze : Frieze R m
  /-- Vanishing of all `3 × 3` diamond determinants. -/
  isTame : toFrieze.IsTame

/-- A bundled semiregular tame frieze of width `m` over `R`. -/
@[ext]
structure SemiregularTameFrieze (R : Type*) [CommRing R] (m : ℕ) where
  /-- The underlying frieze. -/
  toFrieze : Frieze R m
  /-- Vanishing of all `3 × 3` diamond determinants. -/
  isTame : toFrieze.IsTame
  /-- Row `1` equals `1` everywhere (when `1 ≤ m`). -/
  isSemiregular : toFrieze.IsSemiregular

/-- A bundled regular tame frieze of width `m` over `R`. -/
@[ext]
structure RegularTameFrieze (R : Type*) [CommRing R] (m : ℕ) where
  /-- The underlying frieze. -/
  toFrieze : Frieze R m
  /-- Vanishing of all `3 × 3` diamond determinants. -/
  isTame : toFrieze.IsTame
  /-- Rows `1` and `m - 1` equal `1` everywhere (when `1 ≤ m`). -/
  isRegular : toFrieze.IsRegular

section BundledCoe

variable {R : Type*} [CommRing R] {m : ℕ}

instance TameFrieze.instCoeFrieze : Coe (TameFrieze R m) (Frieze R m) :=
  ⟨TameFrieze.toFrieze⟩

instance SemiregularTameFrieze.instCoeFrieze : Coe (SemiregularTameFrieze R m) (Frieze R m) :=
  ⟨SemiregularTameFrieze.toFrieze⟩

instance RegularTameFrieze.instCoeFrieze : Coe (RegularTameFrieze R m) (Frieze R m) :=
  ⟨RegularTameFrieze.toFrieze⟩

/-- Forget semiregularity to view a `SemiregularTameFrieze` as a `TameFrieze`. -/
@[expose]
def SemiregularTameFrieze.toTameFrieze (F : SemiregularTameFrieze R m) : TameFrieze R m :=
  ⟨F.toFrieze, F.isTame⟩

theorem SemiregularTameFrieze.toTameFrieze_injective :
    Function.Injective (SemiregularTameFrieze.toTameFrieze (R := R) (m := m)) := by
  intro F G h
  ext i r
  exact congrArg (fun X : TameFrieze R m ↦ X.toFrieze.entry i r) h

/-- Forget row `m - 1 = 1` to view a `RegularTameFrieze` as a `SemiregularTameFrieze`. -/
@[expose]
def RegularTameFrieze.toSemiregularTameFrieze (F : RegularTameFrieze R m) :
    SemiregularTameFrieze R m :=
  ⟨F.toFrieze, F.isTame, F.isRegular.isSemiregular⟩

theorem RegularTameFrieze.toSemiregularTameFrieze_injective :
    Function.Injective (RegularTameFrieze.toSemiregularTameFrieze (R := R) (m := m)) := by
  intro F G h
  ext i r
  exact congrArg (fun X : SemiregularTameFrieze R m ↦ X.toFrieze.entry i r) h

/-- Forget regularity to view a `RegularTameFrieze` as a `TameFrieze`. -/
@[expose]
def RegularTameFrieze.toTameFrieze (F : RegularTameFrieze R m) : TameFrieze R m :=
  ⟨F.toFrieze, F.isTame⟩

theorem RegularTameFrieze.toTameFrieze_injective :
    Function.Injective (RegularTameFrieze.toTameFrieze (R := R) (m := m)) := by
  intro F G h
  ext i r
  exact congrArg (fun X : TameFrieze R m ↦ X.toFrieze.entry i r) h

/-- Construct a `TameFrieze R m` by restricting a tame $\mathrm{SL}_2$-tiling with vanishing
boundaries. -/
@[expose]
def TameFrieze.ofTameSl2Tiling (M : Matrix ℤ ℤ R) (hM : PaperLib.Matrix.IsTameSl2Tiling M)
    (htop : ∀ i : ℤ, M i i = 0) (hbot : ∀ i : ℤ, M i (i + m) = 0) : TameFrieze R m :=
  ⟨Frieze.ofTameSl2Tiling M hM htop hbot, Frieze.isTame_ofTameSl2Tiling M hM htop hbot⟩

end BundledCoe

namespace Frieze

/-! ### Row-One and Penultimate-Row Invertibility and `2`-Periodicity -/

section BoundaryRows

variable {R : Type*} [CommRing R] {m : ℕ}

private lemma periodic_two_of_add_two {α : Type*} (f : ℤ → α) (hf : ∀ i : ℤ, f (i + 2) = f i) :
    ∀ i : ℤ, f i = if Even i then f 0 else f 1 := by
  have hpos : ∀ (b : ℤ) (n : ℕ), f (2 * (n : ℤ) + b) = f b := by
    intro b n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [show 2 * ((n + 1 : ℕ) : ℤ) + b = (2 * (n : ℤ) + b) + 2 by push_cast; ring, hf, ih]
  have hneg : ∀ (b : ℤ) (n : ℕ), f (2 * (-(n : ℤ)) + b) = f b := by
    intro b n
    induction n with
    | zero => simp
    | succ n ih =>
      have h2 := hf (2 * (-((n + 1 : ℕ) : ℤ)) + b)
      rw [show 2 * (-((n + 1 : ℕ) : ℤ)) + b + 2 = 2 * (-(n : ℤ)) + b by push_cast; ring] at h2
      rw [← h2, ih]
  have hstep : ∀ (b k : ℤ), f (2 * k + b) = f b := by
    intro b k
    by_cases hk : 0 ≤ k
    · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hk
      exact hpos b n
    · obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ -k by omega)
      rw [show k = -(n : ℤ) by omega]
      exact hneg b n
  intro i
  by_cases hi : Even i
  · have hite : (if Even i then f 0 else f 1) = f 0 := by simp [hi]
    rw [hite]
    obtain ⟨k, hk⟩ := hi
    rw [hk, show k + k = 2 * k + 0 by ring, hstep 0 k]
  · have hite : (if Even i then f 0 else f 1) = f 1 := by simp [hi]
    rw [hite]
    obtain ⟨k, hk⟩ := Int.not_even_iff_odd.mp hi
    rw [hk, hstep 1 k]

/-- Consecutive entries in row `1` multiply to `1` whenever `2 ≤ m`. -/
theorem row_one_mul_succ (F : Frieze R m) (hm : 2 ≤ m) (i : ℤ) :
    F.entry i ⟨1, by omega⟩ * F.entry (i + 1) ⟨1, by omega⟩ = 1 := by
  have hd := F.diamond_det_one i 1 (le_refl 1) hm
  have hzero : F.entry (i + 1) ⟨1 - 1, by omega⟩ = 0 := by
    simp
  rw [hzero, zero_mul, sub_zero] at hd
  exact hd

/-- Every entry in row `1` is a unit whenever `2 ≤ m`. -/
theorem isUnit_entry_one (F : Frieze R m) (hm : 2 ≤ m) (i : ℤ) :
    IsUnit (F.entry i ⟨1, by omega⟩) :=
  IsUnit.of_mul_eq_one _ (F.row_one_mul_succ hm i)

/-- The explicit unit in `Rˣ` given by row `1` at shift `i`, with inverse at shift `i + 1`. -/
@[expose]
def rowOneUnit (F : Frieze R m) (hm : 2 ≤ m) (i : ℤ) : Rˣ where
  val := F.entry i ⟨1, by omega⟩
  inv := F.entry (i + 1) ⟨1, by omega⟩
  val_inv := F.row_one_mul_succ hm i
  inv_val := by rw [mul_comm]; exact F.row_one_mul_succ hm i

@[simp, grind =]
theorem val_rowOneUnit (F : Frieze R m) (hm : 2 ≤ m) (i : ℤ) :
    (F.rowOneUnit hm i : R) = F.entry i ⟨1, by omega⟩ := rfl

@[simp, grind =]
theorem val_inv_rowOneUnit (F : Frieze R m) (hm : 2 ≤ m) (i : ℤ) :
    ((F.rowOneUnit hm i)⁻¹ : Rˣ).val = F.entry (i + 1) ⟨1, by omega⟩ := rfl

/-- Row `1` is `2`-periodic whenever `2 ≤ m`. -/
theorem row_one_add_two (F : Frieze R m) (hm : 2 ≤ m) (i : ℤ) :
    F.entry (i + 2) ⟨1, by omega⟩ = F.entry i ⟨1, by omega⟩ := by
  have h1 := F.row_one_mul_succ hm i
  have h2 := F.row_one_mul_succ hm (i + 1)
  rw [show i + 1 + 1 = i + 2 by ring] at h2
  linear_combination -F.entry (i + 2) ⟨1, by omega⟩ * h1 + F.entry i ⟨1, by omega⟩ * h2

/-- Evaluation of row `1` by parity of `i` whenever `2 ≤ m`. -/
theorem entry_one_eq_ite (F : Frieze R m) (hm : 2 ≤ m) (i : ℤ) :
    F.entry i ⟨1, by omega⟩ =
      if Even i then F.entry 0 ⟨1, by omega⟩ else F.entry 1 ⟨1, by omega⟩ :=
  periodic_two_of_add_two (fun k ↦ F.entry k ⟨1, by omega⟩) (F.row_one_add_two hm) i

theorem entry_one_eq_of_even (F : Frieze R m) (hm : 2 ≤ m) {i : ℤ} (hi : Even i) :
    F.entry i ⟨1, by omega⟩ = F.entry 0 ⟨1, by omega⟩ := by
  rw [F.entry_one_eq_ite hm i]; simp [hi]

theorem entry_one_eq_of_not_even (F : Frieze R m) (hm : 2 ≤ m) {i : ℤ} (hi : ¬Even i) :
    F.entry i ⟨1, by omega⟩ = F.entry 1 ⟨1, by omega⟩ := by
  rw [F.entry_one_eq_ite hm i]; simp [hi]

/-- For `2 ≤ m`, semiregularity reduces to `F.entry 0 ⟨1, _⟩ = 1`. -/
theorem isSemiregular_iff_entry_zero_one (F : Frieze R m) (hm : 2 ≤ m) :
    F.IsSemiregular ↔ F.entry 0 ⟨1, by omega⟩ = 1 := by
  constructor
  · intro h; exact h (by omega) 0
  · intro h0 _ i
    have h1 : F.entry 1 ⟨1, by omega⟩ = 1 := by
      have hm1 := F.row_one_mul_succ hm 0
      simpa [h0] using hm1
    rw [F.entry_one_eq_ite hm i]
    split_ifs <;> assumption

/-- Consecutive entries in the second-last row (`r = m - 1`) multiply to `1` whenever `2 ≤ m`. -/
theorem row_penultimate_mul_succ (F : Frieze R m) (hm : 2 ≤ m) (i : ℤ) :
    F.entry i ⟨m - 1, by omega⟩ * F.entry (i + 1) ⟨m - 1, by omega⟩ = 1 := by
  have hd := F.diamond_det_one i (m - 1) (by omega) (by omega)
  have hbot : F.entry i ⟨(m - 1) + 1, by omega⟩ = 0 := by
    have hfin : (⟨(m - 1) + 1, by omega⟩ : Fin (m + 1)) = Fin.last m := by
      ext; simp; omega
    rw [hfin]
    exact F.border_zero_bot i
  rw [hbot, mul_zero, sub_zero] at hd
  exact hd

/-- Every entry in row `m - 1` is a unit whenever `2 ≤ m`. -/
theorem isUnit_entry_penultimate (F : Frieze R m) (hm : 2 ≤ m) (i : ℤ) :
    IsUnit (F.entry i ⟨m - 1, by omega⟩) :=
  IsUnit.of_mul_eq_one _ (F.row_penultimate_mul_succ hm i)

/-- The explicit unit in `Rˣ` given by row `m - 1` at shift `i`, with inverse at `i + 1`. -/
@[expose]
def rowPenultimateUnit (F : Frieze R m) (hm : 2 ≤ m) (i : ℤ) : Rˣ where
  val := F.entry i ⟨m - 1, by omega⟩
  inv := F.entry (i + 1) ⟨m - 1, by omega⟩
  val_inv := F.row_penultimate_mul_succ hm i
  inv_val := by rw [mul_comm]; exact F.row_penultimate_mul_succ hm i

/-- Row `m - 1` is `2`-periodic whenever `2 ≤ m`. -/
theorem row_penultimate_add_two (F : Frieze R m) (hm : 2 ≤ m) (i : ℤ) :
    F.entry (i + 2) ⟨m - 1, by omega⟩ = F.entry i ⟨m - 1, by omega⟩ := by
  have h1 := F.row_penultimate_mul_succ hm i
  have h2 := F.row_penultimate_mul_succ hm (i + 1)
  rw [show i + 1 + 1 = i + 2 by ring] at h2
  linear_combination
    -F.entry (i + 2) ⟨m - 1, by omega⟩ * h1 + F.entry i ⟨m - 1, by omega⟩ * h2

/-- Evaluation of row `m - 1` by parity of `i` whenever `2 ≤ m`. -/
theorem entry_penultimate_eq_ite (F : Frieze R m) (hm : 2 ≤ m) (i : ℤ) :
    F.entry i ⟨m - 1, by omega⟩ =
      if Even i then F.entry 0 ⟨m - 1, by omega⟩ else F.entry 1 ⟨m - 1, by omega⟩ :=
  periodic_two_of_add_two (fun k ↦ F.entry k ⟨m - 1, by omega⟩)
    (F.row_penultimate_add_two hm) i

/-- For `2 ≤ m`, regularity reduces to `F.entry 0 ⟨1, _⟩ = 1` and `F.entry 0 ⟨m - 1, _⟩ = 1`. -/
theorem isRegular_iff_entry_zero (F : Frieze R m) (hm : 2 ≤ m) :
    F.IsRegular ↔ F.entry 0 ⟨1, by omega⟩ = 1 ∧ F.entry 0 ⟨m - 1, by omega⟩ = 1 := by
  rw [isRegular_def, F.isSemiregular_iff_entry_zero_one hm]
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨h1, h2 (by omega) 0⟩
  · rintro ⟨h1, h2⟩
    refine ⟨h1, fun _ i ↦ ?_⟩
    have hm1 : F.entry 1 ⟨m - 1, by omega⟩ = 1 := by
      have hp := F.row_penultimate_mul_succ hm 0
      simpa [h2] using hp
    rw [F.entry_penultimate_eq_ite hm i]
    split_ifs <;> assumption

end BoundaryRows

/-! ### Alternating Unit Scaling `MulAction` and Equivariant Decompositions -/

section UnitAction

variable {R : Type*} [CommRing R] {m : ℕ}

private lemma alt_unit_mul_succ (u : Rˣ) (i : ℤ) :
    (if Even i then (u : R) else ((u⁻¹ : Rˣ) : R)) *
        (if Even (i + 1) then (u : R) else ((u⁻¹ : Rˣ) : R)) = 1 := by
  by_cases hi : Even i
  · have hi1 : ¬Even (i + 1) := by simpa [Int.even_add_one] using hi
    simp only [hi, hi1, ↓reduceIte]
    exact Units.mul_inv u
  · have hi1 : Even (i + 1) := by simpa [Int.even_add_one] using hi
    simp only [hi, hi1, ↓reduceIte]
    exact Units.inv_mul u

/-- Alternating scaling of a frieze by a unit `u : Rˣ`: even diagonals are multiplied by `u`
and odd diagonals by `u⁻¹`. -/
instance instSMulUnits : SMul Rˣ (Frieze R m) where
  smul u F :=
    { entry := fun i r ↦ (if Even i then (u : R) else ((u⁻¹ : Rˣ) : R)) * F.entry i r
      border_zero_top := fun i ↦ by simp
      border_zero_bot := fun i ↦ by simp
      diamond_det_one := fun i r h1 h2 ↦ by
        have hdet := F.diamond_det_one i r h1 h2
        have hunit := alt_unit_mul_succ u i
        set s0 : R := if Even i then (u : R) else ((u⁻¹ : Rˣ) : R)
        set s1 : R := if Even (i + 1) then (u : R) else ((u⁻¹ : Rˣ) : R)
        calc
          (s0 * F.entry i ⟨r, by omega⟩) * (s1 * F.entry (i + 1) ⟨r, by omega⟩) -
              (s1 * F.entry (i + 1) ⟨r - 1, by omega⟩) * (s0 * F.entry i ⟨r + 1, by omega⟩)
            = (s0 * s1) * (F.entry i ⟨r, by omega⟩ * F.entry (i + 1) ⟨r, by omega⟩ -
                F.entry (i + 1) ⟨r - 1, by omega⟩ * F.entry i ⟨r + 1, by omega⟩) := by ring
          _ = 1 * 1 := by rw [hunit, hdet]
          _ = 1 := one_mul 1 }

@[simp, grind =]
theorem smul_entry (u : Rˣ) (F : Frieze R m) (i : ℤ) (r : Fin (m + 1)) :
    (u • F).entry i r = (if Even i then (u : R) else ((u⁻¹ : Rˣ) : R)) * F.entry i r := rfl

instance instMulActionUnits : MulAction Rˣ (Frieze R m) where
  one_smul F := by
    ext i r
    simp only [smul_entry, Units.val_one, inv_one, ite_self, one_mul]
  mul_smul u v F := by
    ext i r
    simp only [smul_entry]
    split_ifs
    · rw [Units.val_mul, mul_assoc]
    · rw [mul_inv, Units.val_mul]; ring

/-- Alternating unit scaling preserves and reflects tameness of a frieze. -/
@[simp]
theorem isTame_smul_iff (u : Rˣ) (F : Frieze R m) : (u • F).IsTame ↔ F.IsTame := by
  have hdet : ∀ (w : Rˣ) (G : Frieze R m) (i : ℤ) (r : ℕ) (h1 : 2 ≤ r) (h2 : r + 2 ≤ m),
      ((w • G).block3x3 i r h1 h2).det =
        (if Even i then (w : R) else ((w⁻¹ : Rˣ) : R)) *
          (if Even (i + 1) then (w : R) else ((w⁻¹ : Rˣ) : R)) *
          (if Even (i + 2) then (w : R) else ((w⁻¹ : Rˣ) : R)) *
          (G.block3x3 i r h1 h2).det := by
    intro w G i r h1 h2
    rw [block3x3, block3x3, det_fin_three, det_fin_three]
    simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      smul_entry]
    ring
  constructor
  · intro h i r h1 h2
    have h0 := h i r h1 h2
    rw [hdet u F i r h1 h2, alt_unit_mul_succ u i, one_mul] at h0
    have hm1 : (if Even (i + 2) then ((u⁻¹ : Rˣ) : R) else (u : R)) *
        (if Even (i + 2) then (u : R) else ((u⁻¹ : Rˣ) : R)) = 1 := by
      split_ifs
      · exact Units.inv_mul u
      · exact Units.mul_inv u
    calc
      (F.block3x3 i r h1 h2).det = 1 * (F.block3x3 i r h1 h2).det := (one_mul _).symm
      _ = ((if Even (i + 2) then ((u⁻¹ : Rˣ) : R) else (u : R)) *
            (if Even (i + 2) then (u : R) else ((u⁻¹ : Rˣ) : R))) *
            (F.block3x3 i r h1 h2).det := by rw [hm1]
      _ = (if Even (i + 2) then ((u⁻¹ : Rˣ) : R) else (u : R)) *
            ((if Even (i + 2) then (u : R) else ((u⁻¹ : Rˣ) : R)) *
              (F.block3x3 i r h1 h2).det) := by ring
      _ = (if Even (i + 2) then ((u⁻¹ : Rˣ) : R) else (u : R)) * 0 := by rw [h0]
      _ = 0 := mul_zero _
  · intro h i r h1 h2
    rw [hdet u F i r h1 h2, h i r h1 h2, mul_zero]

theorem IsTame.smul {F : Frieze R m} (hF : F.IsTame) (u : Rˣ) : (u • F).IsTame :=
  (isTame_smul_iff u F).mpr hF

/-- For `2 ≤ m`, the alternating `Rˣ` action on `Frieze R m` is free: `u • F = F ↔ u = 1`. -/
theorem smul_eq_self_iff (hm : 2 ≤ m) {u : Rˣ} {F : Frieze R m} : u • F = F ↔ u = 1 := by
  refine ⟨fun h ↦ Units.ext ?_, fun h ↦ by rw [h, one_smul]⟩
  have he := congrArg (fun X : Frieze R m ↦ X.entry 0 ⟨1, by omega⟩) h
  simp only [smul_entry, Even.zero, ↓reduceIte] at he
  have h1 := F.row_one_mul_succ hm 0
  rw [Units.val_one]
  linear_combination F.entry (0 + 1) ⟨1, by omega⟩ * he - ((u : R) - 1) * h1

/-- For `2 ≤ m`, the map `u ↦ u • F` is injective on `Rˣ`. -/
theorem smul_left_injective (hm : 2 ≤ m) (F : Frieze R m) :
    Function.Injective (· • F : Rˣ → Frieze R m) := by
  intro u v huv
  dsimp at huv
  have h1 : (v⁻¹ * u) • F = F := by
    rw [mul_smul, huv, inv_smul_smul]
  have hvu := (smul_eq_self_iff hm).mp h1
  exact (inv_mul_eq_one.mp hvu).symm

@[simp]
theorem smul_eq_iff (hm : 2 ≤ m) {u v : Rˣ} {F : Frieze R m} :
    u • F = v • F ↔ u = v :=
  (smul_left_injective hm F).eq_iff

end UnitAction

end Frieze

namespace TameFrieze

variable {R : Type*} [CommRing R] {m : ℕ}

instance instSMulUnits : SMul Rˣ (TameFrieze R m) where
  smul u F := ⟨u • F.toFrieze, F.isTame.smul u⟩

@[simp, grind =]
theorem smul_toFrieze (u : Rˣ) (F : TameFrieze R m) : (u • F).toFrieze = u • F.toFrieze := rfl

@[simp, grind =]
theorem smul_entry (u : Rˣ) (F : TameFrieze R m) (i : ℤ) (r : Fin (m + 1)) :
    (u • F).toFrieze.entry i r =
      (if Even i then (u : R) else ((u⁻¹ : Rˣ) : R)) * F.toFrieze.entry i r := rfl

instance instMulActionUnits : MulAction Rˣ (TameFrieze R m) where
  one_smul F := by ext i r; simp
  mul_smul u v F := by ext i r; exact congrArg (fun X : Frieze R m ↦ X.entry i r) (mul_smul u v F.1)

/-- For `2 ≤ m`, the alternating `Rˣ` action on `TameFrieze R m` is free: `u • F = F ↔ u = 1`. -/
theorem smul_eq_self_iff (hm : 2 ≤ m) {u : Rˣ} {F : TameFrieze R m} :
    u • F = F ↔ u = 1 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h, one_smul]⟩
  exact (Frieze.smul_eq_self_iff hm).mp (congrArg TameFrieze.toFrieze h)

/-- For `2 ≤ m`, the map `u ↦ u • F` is injective on `Rˣ` for tame friezes. -/
theorem smul_left_injective (hm : 2 ≤ m) (F : TameFrieze R m) :
    Function.Injective (· • F : Rˣ → TameFrieze R m) := by
  intro u v huv
  exact F.toFrieze.smul_left_injective hm (congrArg TameFrieze.toFrieze huv)

@[simp]
theorem smul_eq_iff (hm : 2 ≤ m) {u v : Rˣ} {F : TameFrieze R m} :
    u • F = v • F ↔ u = v :=
  (smul_left_injective hm F).eq_iff

end TameFrieze

namespace Frieze

section UnitDecomp

variable {R : Type*} [CommRing R] {m : ℕ}

theorem normalize_isSemiregular (F : Frieze R m) (hm : 2 ≤ m) :
    ((F.rowOneUnit hm 0)⁻¹ • F).IsSemiregular := by
  rw [isSemiregular_iff_entry_zero_one _ hm]
  simp only [smul_entry, Even.zero, ↓reduceIte]
  exact (F.rowOneUnit hm 0).inv_val

theorem rowOneUnit_smul (u : Rˣ) (F : Frieze R m) (hm : 2 ≤ m) :
    (u • F).rowOneUnit hm 0 = u * F.rowOneUnit hm 0 := by
  apply Units.ext
  simp [smul_entry]

theorem rowOneUnit_of_isSemiregular {F : Frieze R m} (hF : F.IsSemiregular) (hm : 2 ≤ m) :
    F.rowOneUnit hm 0 = 1 := by
  apply Units.ext
  simpa [val_rowOneUnit] using hF.entry_one (by omega) 0

/-- For `2 ≤ m`, every tame frieze decomposes uniquely as a unit factor in `Rˣ` acting on a
semiregular tame frieze. -/
@[expose]
def tameFriezeEquivProdSemiregular (hm : 2 ≤ m) :
    TameFrieze R m ≃ Rˣ × SemiregularTameFrieze R m where
  toFun F :=
    (F.1.rowOneUnit hm 0,
      ⟨(F.1.rowOneUnit hm 0)⁻¹ • F.1, F.2.smul _, normalize_isSemiregular F.1 hm⟩)
  invFun p := p.1 • p.2.toTameFrieze
  left_inv F := by
    ext i r
    simp [SemiregularTameFrieze.toTameFrieze]
  right_inv p := by
    rcases p with ⟨u, S⟩
    have hu : (u • S.toFrieze).rowOneUnit hm 0 = u := by
      rw [rowOneUnit_smul, rowOneUnit_of_isSemiregular S.isSemiregular hm, mul_one]
    apply Prod.ext
    · exact hu
    · ext i r
      simp [SemiregularTameFrieze.toTameFrieze, hu]

@[simp]
theorem tameFriezeEquivProdSemiregular_apply_fst (hm : 2 ≤ m) (F : TameFrieze R m) :
    (tameFriezeEquivProdSemiregular hm F).1 = F.1.rowOneUnit hm 0 := rfl

@[simp]
theorem tameFriezeEquivProdSemiregular_symm_apply (hm : 2 ≤ m)
    (p : Rˣ × SemiregularTameFrieze R m) :
    (tameFriezeEquivProdSemiregular hm).symm p = p.1 • p.2.toTameFrieze := rfl

/-- For `2 ≤ m`, the orbit space of `TameFrieze R m` under the alternating `Rˣ` action is
canonically equivalent to `SemiregularTameFrieze R m`. -/
@[expose]
def quotientUnitEquivSemiregular (hm : 2 ≤ m) :
    Quotient (MulAction.orbitRel Rˣ (TameFrieze R m)) ≃ SemiregularTameFrieze R m where
  toFun := Quotient.lift (fun F ↦ (tameFriezeEquivProdSemiregular hm F).2) fun F₁ F₂ h ↦ by
    rcases h with ⟨u, rfl⟩
    ext i r
    simp only [tameFriezeEquivProdSemiregular, Equiv.coe_fn_mk, TameFrieze.smul_toFrieze]
    rw [rowOneUnit_smul, mul_inv, ← mul_smul]
    have hu : u⁻¹ * (F₂.toFrieze.rowOneUnit hm 0)⁻¹ * u =
        (F₂.toFrieze.rowOneUnit hm 0)⁻¹ := by
      rw [mul_right_comm, inv_mul_cancel, one_mul]
    rw [hu]
  invFun S := Quotient.mk (MulAction.orbitRel Rˣ (TameFrieze R m)) S.toTameFrieze
  left_inv q := by
    induction q using Quotient.inductionOn with
    | h F =>
      change Quotient.mk (MulAction.orbitRel Rˣ (TameFrieze R m))
          (tameFriezeEquivProdSemiregular hm F).2.toTameFrieze =
        Quotient.mk (MulAction.orbitRel Rˣ (TameFrieze R m)) F
      apply Quotient.sound
      exact ⟨(F.1.rowOneUnit hm 0)⁻¹, rfl⟩
  right_inv S := by
    ext i r
    have h1 : S.toFrieze.rowOneUnit hm 0 = 1 := rowOneUnit_of_isSemiregular S.isSemiregular hm
    simp [tameFriezeEquivProdSemiregular, SemiregularTameFrieze.toTameFrieze, h1]

end UnitDecomp

/-! ### Uniqueness from Diagonals `0` and `1` and `Fintype` Instances -/

section ExtZeroOneAndFintype

variable {R : Type*} [CommRing R] {m : ℕ}

/-- Forward propagation formula for a tame frieze: `F.entry (i + 2) r` (`2 ≤ r`, `r + 2 ≤ m`) is
a polynomial in rows `i`, `i + 1`, and earlier entries `r - 2`, `r - 1` of row `i + 2`. -/
theorem IsTame.entry_add_two_eq {F : Frieze R m} (hF : F.IsTame) (i : ℤ) (r : ℕ)
    (h1 : 2 ≤ r) (h2 : r + 2 ≤ m) :
    F.entry (i + 2) ⟨r, by omega⟩ =
      F.entry (i + 2) ⟨r - 1, by omega⟩ *
        (F.entry i ⟨r, by omega⟩ * F.entry (i + 1) ⟨r + 1, by omega⟩ -
          F.entry i ⟨r + 2, by omega⟩ * F.entry (i + 1) ⟨r - 1, by omega⟩) -
      F.entry (i + 2) ⟨r - 2, by omega⟩ *
        (F.entry i ⟨r + 1, by omega⟩ * F.entry (i + 1) ⟨r + 1, by omega⟩ -
          F.entry i ⟨r + 2, by omega⟩ * F.entry (i + 1) ⟨r, by omega⟩) := by
  have hdet := hF.det_block3x3_eq_zero i r h1 h2
  rw [F.det_block3x3_row2 i r h1 h2] at hdet
  have hdia := F.diamond_det_one i r (by omega) (by omega)
  linear_combination hdet - F.entry (i + 2) ⟨r, by omega⟩ * hdia

/-- Backward propagation formula for a tame frieze: `F.entry i r` (`2 ≤ r`, `r + 2 ≤ m`) is a
polynomial in rows `i + 1`, `i + 2`, and later entries `r + 1`, `r + 2` of row `i`. -/
theorem IsTame.entry_eq_of_add_two {F : Frieze R m} (hF : F.IsTame) (i : ℤ) (r : ℕ)
    (h1 : 2 ≤ r) (h2 : r + 2 ≤ m) :
    F.entry i ⟨r, by omega⟩ =
      F.entry i ⟨r + 1, by omega⟩ *
        (F.entry (i + 1) ⟨r - 1, by omega⟩ * F.entry (i + 2) ⟨r, by omega⟩ -
          F.entry (i + 1) ⟨r + 1, by omega⟩ * F.entry (i + 2) ⟨r - 2, by omega⟩) -
      F.entry i ⟨r + 2, by omega⟩ *
        (F.entry (i + 1) ⟨r - 1, by omega⟩ * F.entry (i + 2) ⟨r - 1, by omega⟩ -
          F.entry (i + 1) ⟨r, by omega⟩ * F.entry (i + 2) ⟨r - 2, by omega⟩) := by
  have hdet := hF.det_block3x3_eq_zero i r h1 h2
  rw [F.det_block3x3_row0 i r h1 h2] at hdet
  have hdia := F.diamond_det_one (i + 1) r (by omega) (by omega)
  rw [show i + 1 + 1 = i + 2 by ring] at hdia
  linear_combination hdet - F.entry i ⟨r, by omega⟩ * hdia

private lemma IsTame.step_fwd {F G : Frieze R m} (hF : F.IsTame) (hG : G.IsTame) (i : ℤ)
    (hi0 : F.entry i = G.entry i) (hi1 : F.entry (i + 1) = G.entry (i + 1)) :
    F.entry (i + 2) = G.entry (i + 2) := by
  ext ⟨r, hr⟩
  have haux : ∀ (k : ℕ) (hk : k ≤ m),
      F.entry (i + 2) ⟨k, Nat.lt_succ_of_le hk⟩ =
        G.entry (i + 2) ⟨k, Nat.lt_succ_of_le hk⟩ := by
    intro k hk
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      by_cases hk0 : k = 0
      · subst hk0
        exact (F.border_zero_top (i + 2)).trans (G.border_zero_top (i + 2)).symm
      · by_cases hkm : k = m
        · subst hkm
          exact (F.entry_last_mk (i + 2)).trans (G.entry_last_mk (i + 2)).symm
        · by_cases hk1 : k = 1
          · subst hk1
            have hm2 : 2 ≤ m := by omega
            rw [F.row_one_add_two hm2 i, G.row_one_add_two hm2 i, hi0]
          · by_cases hkpm : k = m - 1
            · subst hkpm
              have hm2 : 2 ≤ m := by omega
              rw [F.row_penultimate_add_two hm2 i, G.row_penultimate_add_two hm2 i, hi0]
            · have hk_ge : 2 ≤ k := by omega
              have hk_le : k + 2 ≤ m := by omega
              have hm1 := ih (k - 1) (by omega) (by omega)
              have hm2 := ih (k - 2) (by omega) (by omega)
              rw [hF.entry_add_two_eq i k hk_ge hk_le, hG.entry_add_two_eq i k hk_ge hk_le]
              simp only [hi0, hi1, hm1, hm2]
  exact haux r (by omega)

private lemma IsTame.step_bwd {F G : Frieze R m} (hF : F.IsTame) (hG : G.IsTame) (i : ℤ)
    (hi1 : F.entry (i + 1) = G.entry (i + 1)) (hi2 : F.entry (i + 2) = G.entry (i + 2)) :
    F.entry i = G.entry i := by
  ext ⟨r, hr⟩
  have haux : ∀ (d : ℕ) (hd : d ≤ m),
      F.entry i ⟨m - d, by omega⟩ = G.entry i ⟨m - d, by omega⟩ := by
    intro d hd
    induction d using Nat.strong_induction_on with
    | ind d ih =>
      by_cases hd0 : d = 0
      · subst hd0
        simpa using (F.entry_last_mk i).trans (G.entry_last_mk i).symm
      · by_cases hdm : d = m
        · subst hdm
          simp
        · by_cases hd1 : d = 1
          · subst hd1
            have hm2 : 2 ≤ m := by omega
            rw [← F.row_penultimate_add_two hm2 i, ← G.row_penultimate_add_two hm2 i, hi2]
          · by_cases hdpm : d = m - 1
            · subst hdpm
              have hm2 : 2 ≤ m := by omega
              have hm_sub : m - (m - 1) = 1 := by omega
              simp only [hm_sub]
              rw [← F.row_one_add_two hm2 i, ← G.row_one_add_two hm2 i, hi2]
            · set k : ℕ := m - d
              have hk_ge : 2 ≤ k := by omega
              have hk_le : k + 2 ≤ m := by omega
              have hp1 : F.entry i ⟨k + 1, by omega⟩ = G.entry i ⟨k + 1, by omega⟩ := by
                have h_eq := ih (d - 1) (by omega) (by omega)
                have hk1 : m - (d - 1) = k + 1 := by omega
                simpa [hk1] using h_eq
              have hp2 : F.entry i ⟨k + 2, by omega⟩ = G.entry i ⟨k + 2, by omega⟩ := by
                have h_eq := ih (d - 2) (by omega) (by omega)
                have hk2 : m - (d - 2) = k + 2 := by omega
                simpa [hk2] using h_eq
              rw [show (⟨m - d, by omega⟩ : Fin (m + 1)) = ⟨k, by omega⟩ from rfl]
              rw [hF.entry_eq_of_add_two i k hk_ge hk_le, hG.entry_eq_of_add_two i k hk_ge hk_le]
              simp only [hi1, hi2, hp1, hp2]
  have hsub := haux (m - r) (by omega)
  have hr_eq : (⟨m - (m - r), by omega⟩ : Fin (m + 1)) = ⟨r, hr⟩ := by ext; simp; omega
  rwa [hr_eq] at hsub

/-- Two tame friezes over a commutative ring `R` agree globally if and only if they agree on
diagonals `i = 0` and `i = 1`. -/
theorem IsTame.ext_zero_one {F G : Frieze R m} (hF : F.IsTame) (hG : G.IsTame)
    (h0 : F.entry 0 = G.entry 0) (h1 : F.entry 1 = G.entry 1) : F = G := by
  have hfwd : ∀ n : ℕ, F.entry n = G.entry n ∧ F.entry ((n : ℤ) + 1) = G.entry ((n : ℤ) + 1) := by
    intro n
    induction n with
    | zero => simpa using ⟨h0, h1⟩
    | succ n ih =>
      have hcur : F.entry ((n + 1 : ℕ) : ℤ) = G.entry ((n + 1 : ℕ) : ℤ) := by
        simpa [Nat.cast_add, Nat.cast_one] using ih.2
      refine ⟨hcur, ?_⟩
      have hs := hF.step_fwd hG (n : ℤ) ih.1 ih.2
      rwa [show (n : ℤ) + 2 = ((n + 1 : ℕ) : ℤ) + 1 by push_cast; ring] at hs
  have hbwd : ∀ n : ℕ,
      F.entry (-↑n) = G.entry (-↑n) ∧ F.entry (-↑n + 1) = G.entry (-↑n + 1) := by
    intro n
    induction n with
    | zero => simpa using ⟨h0, h1⟩
    | succ n ih =>
      have hnext : F.entry (-((n + 1 : ℕ) : ℤ) + 1) = G.entry (-((n + 1 : ℕ) : ℤ) + 1) := by
        rw [show -((n + 1 : ℕ) : ℤ) + 1 = -(n : ℤ) by push_cast; ring]
        exact ih.1
      refine ⟨?_, hnext⟩
      exact hF.step_bwd hG (-((n + 1 : ℕ) : ℤ))
        (by rw [show -((n + 1 : ℕ) : ℤ) + 1 = -(n : ℤ) by push_cast; ring]; exact ih.1)
        (by rw [show -((n + 1 : ℕ) : ℤ) + 2 = -(n : ℤ) + 1 by push_cast; ring]; exact ih.2)
  ext i r
  by_cases hi : 0 ≤ i
  · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hi
    exact congrFun (hfwd n).1 r
  · obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ -i by omega)
    have hin : i = -(n : ℤ) := by omega
    rw [hin]
    exact congrFun (hbwd n).1 r

end ExtZeroOneAndFintype

end Frieze

namespace TameFrieze

variable {R : Type*} [CommRing R] {m : ℕ}

/-- Two `TameFrieze R m` values are equal whenever their diagonals `0` and `1` coincide. -/
theorem ext_zero_one {F G : TameFrieze R m}
    (h0 : F.toFrieze.entry 0 = G.toFrieze.entry 0)
    (h1 : F.toFrieze.entry 1 = G.toFrieze.entry 1) : F = G := by
  ext i r
  exact congrArg (fun X : Frieze R m ↦ X.entry i r) (F.isTame.ext_zero_one G.isTame h0 h1)

instance instFinite [Finite R] : Finite (TameFrieze R m) :=
  Finite.of_injective
    (fun F : TameFrieze R m ↦ (F.toFrieze.entry 0, F.toFrieze.entry 1))
    (fun _ _ h ↦ ext_zero_one (congrArg Prod.fst h) (congrArg Prod.snd h))

noncomputable instance instFintype [Fintype R] : Fintype (TameFrieze R m) :=
  Fintype.ofFinite (TameFrieze R m)

noncomputable instance instFintypeQuotient [Fintype R] :
    Fintype (Quotient (MulAction.orbitRel Rˣ (TameFrieze R m))) :=
  Fintype.ofFinite (Quotient (MulAction.orbitRel Rˣ (TameFrieze R m)))

end TameFrieze

namespace SemiregularTameFrieze

variable {R : Type*} [CommRing R] {m : ℕ}

instance instFinite [Finite R] : Finite (SemiregularTameFrieze R m) :=
  Finite.of_injective SemiregularTameFrieze.toTameFrieze toTameFrieze_injective

noncomputable instance instFintype [Fintype R] : Fintype (SemiregularTameFrieze R m) :=
  Fintype.ofFinite (SemiregularTameFrieze R m)

end SemiregularTameFrieze

namespace RegularTameFrieze

variable {R : Type*} [CommRing R] {m : ℕ}

instance instFinite [Finite R] : Finite (RegularTameFrieze R m) :=
  Finite.of_injective RegularTameFrieze.toTameFrieze toTameFrieze_injective

noncomputable instance instFintype [Fintype R] : Fintype (RegularTameFrieze R m) :=
  Fintype.ofFinite (RegularTameFrieze R m)

end RegularTameFrieze

namespace Frieze

section Cardinalities

variable {R : Type*} [CommRing R] {m : ℕ}

/-- Cardinality decomposition `|TameFrieze R m| = |Rˣ| * |SemiregularTameFrieze R m|` for `2 ≤ m`
and finite `R`. -/
theorem card_tameFrieze_eq [Fintype R] [DecidableEq R] (hm : 2 ≤ m) :
    Fintype.card (TameFrieze R m) =
      Fintype.card Rˣ * Fintype.card (SemiregularTameFrieze R m) := by
  rw [Fintype.card_congr (tameFriezeEquivProdSemiregular (R := R) hm), Fintype.card_prod]

/-- Cardinality of the `Rˣ`-orbit quotient of `TameFrieze R m` equals
`|SemiregularTameFrieze R m|` for `2 ≤ m` and finite `R`. -/
theorem card_quotient_tameFrieze_eq [Fintype R] (hm : 2 ≤ m) :
    Fintype.card (Quotient (MulAction.orbitRel Rˣ (TameFrieze R m))) =
      Fintype.card (SemiregularTameFrieze R m) :=
  Fintype.card_congr (quotientUnitEquivSemiregular (R := R) hm)

end Cardinalities

/-! ### Concrete Witnesses -/

section Witnesses

/-- The canonical width-`2` anti-periodic regular tame frieze over any commutative ring `R`,
obtained by restricting `-PaperLib.Matrix.antiPeriodicIdTiling R` (with row `0` = `0`,
row `1` = `1`, row `2` = `0`). -/
@[expose]
def antiPeriodicFrieze (R : Type*) [CommRing R] : RegularTameFrieze R 2 :=
  let M : Matrix ℤ ℤ R := -PaperLib.Matrix.antiPeriodicIdTiling R
  let hM : PaperLib.Matrix.IsTameSl2Tiling M :=
    (PaperLib.Matrix.isTameSl2Tiling_antiPeriodicIdTiling R).neg
  { toFrieze := ofTameSl2Tiling M hM (fun i ↦ by simp [M]) (fun i ↦ by simp [M])
    isTame := isTame_ofTameSl2Tiling M hM (fun i ↦ by simp [M]) (fun i ↦ by simp [M])
    isRegular := by
      refine ⟨fun _ i ↦ ?_, fun _ i ↦ ?_⟩ <;> simp [M] }

@[simp, grind =]
theorem antiPeriodicFrieze_entry (R : Type*) [CommRing R] (i : ℤ) (r : Fin 3) :
    (antiPeriodicFrieze R).toFrieze.entry i r = if r = 1 then 1 else 0 := by
  fin_cases r
  · simp
  · simp [antiPeriodicFrieze]
  · exact (antiPeriodicFrieze R).toFrieze.border_zero_bot i

/-- Every width-`2` semiregular tame frieze over `R` equals `(antiPeriodicFrieze R)`. -/
theorem semiregularTameFrieze_two_eq {R : Type*} [CommRing R]
    (F : SemiregularTameFrieze R 2) :
    F = (antiPeriodicFrieze R).toSemiregularTameFrieze := by
  ext i r
  fin_cases r
  · simp
  · rw [RegularTameFrieze.toSemiregularTameFrieze, antiPeriodicFrieze_entry]
    simpa using F.isSemiregular (by omega) i
  · rw [RegularTameFrieze.toSemiregularTameFrieze, antiPeriodicFrieze_entry]
    simpa using F.toFrieze.border_zero_bot i

/-- An explicit width-`6` semiregular non-regular tame frieze over `ZMod 5`: row `1` is
identically `1`, row `2` is `4`-periodic `(1, 2, 4, 3)`, row `3` is `2`-periodic `(1, 2)`,
row `4` is `4`-periodic `(3, 4, 2, 1)`, and row `5` is `2`-periodic `(3, 2)`. -/
@[expose]
def zmodFiveWidthSixFrieze : TameFrieze (ZMod 5) 6 :=
  let tbl : ZMod 4 → Fin 7 → ZMod 5 := fun k r ↦
    (![![0, 1, 1, 1, 3, 3, 0],
       ![0, 1, 2, 2, 4, 2, 0],
       ![0, 1, 4, 1, 2, 3, 0],
       ![0, 1, 3, 2, 1, 2, 0]] : Fin 4 → Fin 7 → ZMod 5) ⟨k.val, k.val_lt⟩ r
  have htop : ∀ k : ZMod 4, tbl k 0 = 0 := by dsimp only [tbl]; clear * -; decide
  have hbot : ∀ k : ZMod 4, tbl k (Fin.last 6) = 0 := by dsimp only [tbl]; clear * -; decide
  have hd : ∀ (k : ZMod 4) (s : Fin 5),
      tbl k ⟨s.1 + 1, by omega⟩ * tbl (k + 1) ⟨s.1 + 1, by omega⟩ -
        tbl (k + 1) ⟨s.1, by omega⟩ * tbl k ⟨s.1 + 2, by omega⟩ = 1 := by
    dsimp only [tbl]; clear * -; decide
  have ht : ∀ (k : ZMod 4) (s : Fin 3),
      (Matrix.of
        ![![tbl k ⟨s.1 + 2, by omega⟩, tbl k ⟨s.1 + 3, by omega⟩, tbl k ⟨s.1 + 4, by omega⟩],
          ![tbl (k + 1) ⟨s.1 + 1, by omega⟩, tbl (k + 1) ⟨s.1 + 2, by omega⟩,
            tbl (k + 1) ⟨s.1 + 3, by omega⟩],
          ![tbl (k + 2) ⟨s.1, by omega⟩, tbl (k + 2) ⟨s.1 + 1, by omega⟩,
            tbl (k + 2) ⟨s.1 + 2, by omega⟩]]).det = 0 := by
    dsimp only [tbl]; clear * -; decide
  let raw : Frieze (ZMod 5) 6 :=
    { entry := fun i r ↦ tbl (i : ZMod 4) r
      border_zero_top := fun i ↦ htop (i : ZMod 4)
      border_zero_bot := fun i ↦ hbot (i : ZMod 4)
      diamond_det_one := fun i r h1 h2 ↦ by
        have h := hd (i : ZMod 4) ⟨r - 1, by omega⟩
        have hk : ((i + 1 : ℤ) : ZMod 4) = (i : ZMod 4) + 1 := by push_cast; rfl
        have hr1 : (⟨(r - 1) + 1, by omega⟩ : Fin 7) = ⟨r, by omega⟩ := by ext; simp; omega
        have hr2 : (⟨(r - 1) + 2, by omega⟩ : Fin 7) = ⟨r + 1, by omega⟩ := by ext; simp; omega
        simpa [hk, hr1, hr2] using h }
  { toFrieze := raw
    isTame := fun i r h1 h2 ↦ by
      have h := ht (i : ZMod 4) ⟨r - 2, by omega⟩
      have hk1 : ((i + 1 : ℤ) : ZMod 4) = (i : ZMod 4) + 1 := by push_cast; rfl
      have hk2 : ((i + 2 : ℤ) : ZMod 4) = (i : ZMod 4) + 2 := by push_cast; rfl
      have hmat :
          raw.block3x3 i r h1 h2 =
            Matrix.of
              ![![tbl (i : ZMod 4) ⟨(r - 2) + 2, by omega⟩,
                  tbl (i : ZMod 4) ⟨(r - 2) + 3, by omega⟩,
                  tbl (i : ZMod 4) ⟨(r - 2) + 4, by omega⟩],
                ![tbl ((i : ZMod 4) + 1) ⟨(r - 2) + 1, by omega⟩,
                  tbl ((i : ZMod 4) + 1) ⟨(r - 2) + 2, by omega⟩,
                  tbl ((i : ZMod 4) + 1) ⟨(r - 2) + 3, by omega⟩],
                ![tbl ((i : ZMod 4) + 2) ⟨r - 2, by omega⟩,
                  tbl ((i : ZMod 4) + 2) ⟨(r - 2) + 1, by omega⟩,
                  tbl ((i : ZMod 4) + 2) ⟨(r - 2) + 2, by omega⟩]] := by
        ext a b
        fin_cases a <;> fin_cases b
        · exact congrArg (tbl _) (Fin.ext (by dsimp; omega))
        · exact congrArg (tbl _) (Fin.ext (by dsimp; omega))
        · exact congrArg (tbl _) (Fin.ext (by dsimp; omega))
        · exact congrArg₂ tbl hk1 (Fin.ext (by dsimp; omega))
        · exact congrArg₂ tbl hk1 (Fin.ext (by dsimp; omega))
        · exact congrArg₂ tbl hk1 (Fin.ext (by dsimp; omega))
        · exact congrArg₂ tbl hk2 rfl
        · exact congrArg₂ tbl hk2 (Fin.ext (by dsimp; omega))
        · exact congrArg₂ tbl hk2 (Fin.ext (by dsimp; omega))
      rw [hmat]
      exact h }

/-- `zmodFiveWidthSixFrieze` is semiregular: its row `1` is identically `1`. -/
theorem zmodFiveWidthSixFrieze_isSemiregular :
    zmodFiveWidthSixFrieze.toFrieze.IsSemiregular := fun _ i ↦
  (by decide : ∀ k : ZMod 4,
    (![![0, 1, 1, 1, 3, 3, 0],
       ![0, 1, 2, 2, 4, 2, 0],
       ![0, 1, 4, 1, 2, 3, 0],
       ![0, 1, 3, 2, 1, 2, 0]] : Fin 4 → Fin 7 → ZMod 5) ⟨k.val, k.val_lt⟩ 1 = 1) (i : ZMod 4)

/-- `zmodFiveWidthSixFrieze` is not regular: its penultimate row (`r = 5`) is `(3, 2)`. -/
theorem not_zmodFiveWidthSixFrieze_isRegular : ¬zmodFiveWidthSixFrieze.toFrieze.IsRegular := by
  intro h
  have h5 := h.entry_penultimate (by omega) 0
  have hval : zmodFiveWidthSixFrieze.toFrieze.entry 0 ⟨6 - 1, by omega⟩ = (3 : ZMod 5) := by decide
  rw [hval] at h5
  exact (by decide : (3 : ZMod 5) ≠ 1) h5

end Witnesses

end Frieze

end PaperLib
