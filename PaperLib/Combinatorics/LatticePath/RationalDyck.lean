module

public import PaperLib.Combinatorics.Enumerative.CylindricPartition.LatticePath
public import PaperLib.Combinatorics.LatticePath.Kreweras
public import PaperLib.Combinatorics.Enumerative.NoncrossingPartition.BoxedConvolution
public import Mathlib.Combinatorics.Enumerative.Catalan.Basic
public import Mathlib.Combinatorics.Enumerative.Partition.Basic
public import TauCeti.RingTheory.PowerSeries.Expand

import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
public import PaperLib.Combinatorics.LatticePath.Bizley

/-!
# Rational-Slope Dyck Paths, Raney's Cycle Lemma, and Bizley's Formula

Develops East--North lattice paths on `ℤ × ℤ` staying weakly below a rational line `y = (r / m) x`,
their Kreweras determinant formula, Raney's cycle lemma for integral slopes `m = 1` (yielding
Fuss--Catalan and Catalan enumeration), and Bizley's (1954) partition-sum formula for coprime
rational slopes `(m, r)`.

## Main declarations and source correspondence

tex`, Section
`\label{rdyck:sec-rational-dyck}`:
- `\label{rdyck:def-stays-below-slope}`: `PaperLib.CylindricPartition.LatticePath.StaysBelowSlope`,
  `staysBelowSlope_iff_rat`, `staysBelowSlope_iff_eastHeight`.
- `\label{rdyck:def-rational-dyck-path}`: `Combinatorics.RationalSlopePath`,
  `Combinatorics.RationalDyckPath`, `Combinatorics.rationalDyckPathEquivMonotone`,
  `Combinatorics.card_rationalDyckPath_zero`,
  `Combinatorics.card_rationalDyckPath_eq_det_krewerasMatrix`.
- `\label{rdyck:thm-raney-fuss-catalan}`: `Combinatorics.mul_card_rationalDyckPath_one_eq_choose`,
  `Combinatorics.card_rationalDyckPath_one_eq_fussCatalan`,
  `Combinatorics.card_rationalDyckPath_one_one_eq_catalan`.
- `\label{rdyck:def-bizley-sum}`: `Combinatorics.bizleyTerm`, `Combinatorics.bizleySum`,
  `Combinatorics.bizleySum_zero`, `Combinatorics.bizleySum_one`,
  `Combinatorics.bizleySum_eq_weightedFinsuppAntidiag`.
- `\label{rdyck:thm-bizley-recurrence}`: `Combinatorics.mul_card_rationalDyckPath_eq_sum`.
- `\label{rdyck:thm-bizley-formula}`: `Combinatorics.card_rationalDyckPath_eq_bizleySum`.
- `\label{rdyck:prop-rational-dyck-witnesses}`: `Combinatorics.card_rationalDyckPath_two_three_two`,
  `Combinatorics.exists_not_coprime_bizleySum_ne_card`.
-/

@[expose] public section

/-! ### Slope-Bounded East--North Lattice Paths -/

namespace PaperLib.CylindricPartition.LatticePath

/-- An East--North lattice path `P` stays weakly below the line of slope `r / m` through the origin
if every vertex `(x, y)` of `P` satisfies `m * y ≤ r * x`. -/
def StaysBelowSlope (m r : ℕ) {A E : ℤ × ℤ} (P : LatticePath A E) : Prop :=
  ∀ p ∈ P.vertices, (m : ℤ) * p.2 ≤ (r : ℤ) * p.1

/-- Unfolding equation for `PaperLib.CylindricPartition.LatticePath.StaysBelowSlope`. -/
theorem staysBelowSlope_def (m r : ℕ) {A E : ℤ × ℤ} (P : LatticePath A E) :
    P.StaysBelowSlope m r = ∀ p ∈ P.vertices, (m : ℤ) * p.2 ≤ (r : ℤ) * p.1 := rfl

@[simp, grind =]
theorem staysBelowSlope_iff (m r : ℕ) {A E : ℤ × ℤ} (P : LatticePath A E) :
    P.StaysBelowSlope m r ↔ ∀ p ∈ P.vertices, (m : ℤ) * p.2 ≤ (r : ℤ) * p.1 := Iff.rfl

/-- Rational-slope formulation of `StaysBelowSlope`: for `m > 0`, `P.StaysBelowSlope m r` holds
if and only if every vertex `(x, y)` of `P` satisfies `y ≤ (r / m) * x` in `ℚ`. -/
theorem staysBelowSlope_iff_rat {m : ℕ} (hm : 0 < m) (r : ℕ) {A E : ℤ × ℤ} (P : LatticePath A E) :
    P.StaysBelowSlope m r ↔
      ∀ p ∈ P.vertices, (p.2 : ℚ) ≤ ((r : ℚ) / (m : ℚ)) * (p.1 : ℚ) := by
  have hmQ : (0 : ℚ) < (m : ℚ) := Nat.cast_pos.mpr hm
  rw [staysBelowSlope_iff]; refine forall₂_congr fun p _ ↦ ?_
  rw [div_mul_eq_mul_div, le_div_iff₀ hmQ, mul_comm (p.2 : ℚ) (m : ℚ)]
  exact_mod_cast Iff.rfl

/-- `StaysBelowSlope m r` is decidable on finite East--North lattice paths. -/
instance instDecidablePredStaysBelowSlope (m r : ℕ) {A E : ℤ × ℤ} :
    DecidablePred (StaysBelowSlope m r (A := A) (E := E)) := fun P ↦
  decidable_of_iff (∀ p ∈ P.vertices, (m : ℤ) * p.2 ≤ (r : ℤ) * p.1)
    (staysBelowSlope_iff m r P).symm

/-- East-step height characterization of `StaysBelowSlope`: for `m > 0` and endpoint `(X, Y)`
satisfying `m * Y ≤ r * X`, a path `P` from `(0, 0)` to `(X, Y)` stays weakly below slope `r / m`
if and only if its `t`-th East-step height lies in `[0, ⌊r * t / m⌋]` for every `t : Fin X`. -/
theorem staysBelowSlope_iff_eastHeight {m r X Y : ℕ} (hm : 0 < m) (hXY : m * Y ≤ r * X)
    (P : LatticePath (0, 0) ((X : ℤ), (Y : ℤ))) :
    P.StaysBelowSlope m r ↔
      ∀ t : Fin X, 0 ≤ P.eastHeight ⟨t.val, by omega⟩ ∧
        P.eastHeight ⟨t.val, by omega⟩ ≤ ((r * t.val / m : ℕ) : ℤ) := by
  rw [staysBelowSlope_iff]
  constructor
  · intro hP t
    have hbd := P.eastHeight_bounds ⟨t.val, by omega⟩
    have hyMax : P.yMax (t.val : ℤ) = P.eastHeight ⟨t.val, by omega⟩ := by
      rw [P.yMax_def, dite_eq_left ⟨Nat.cast_nonneg t.val, Nat.cast_lt.mpr t.isLt⟩]; congr 1
    have hmem : ((t.val : ℤ), P.eastHeight ⟨t.val, by omega⟩) ∈ P.vertices := by
      rw [P.mem_vertices_iff]
      exact ⟨Nat.cast_nonneg t.val, Nat.cast_le.mpr t.isLt.le, hyMax ▸ P.yMin_le_yMax _, hyMax.ge⟩
    have hslope : (m : ℤ) * P.eastHeight ⟨t.val, by omega⟩ ≤ (r : ℤ) * (t.val : ℤ) := hP _ hmem
    refine ⟨hbd.1, ?_⟩
    set y : ℕ := (P.eastHeight ⟨t.val, by omega⟩).toNat
    have hy : (y : ℤ) = P.eastHeight ⟨t.val, by omega⟩ := Int.toNat_of_nonneg hbd.1
    rw [← hy] at hslope ⊢
    exact Nat.cast_le.mpr ((Nat.le_div_iff_mul_le hm).mpr (by rw [mul_comm]; exact_mod_cast hslope))
  · intro hE p hp
    have hbd := P.mem_vertices_bounds hp
    rcases eq_or_lt_of_le hbd.2.1 with hEq | hLt
    · have hp2 : p.2 ≤ (Y : ℤ) := (by rw [hEq, P.yMax_end] : P.yMax p.1 = Y) ▸ hbd.2.2.2
      dsimp only at hEq; rw [hEq]
      exact (mul_le_mul_of_nonneg_left hp2 (Nat.cast_nonneg m)).trans (by exact_mod_cast hXY)
    · set x : ℕ := p.1.toNat; have hx : (x : ℤ) = p.1 := Int.toNat_of_nonneg hbd.1
      have hyMax : P.yMax p.1 = P.eastHeight ⟨x, by omega⟩ := by
        rw [P.yMax_def, dite_eq_left ⟨hbd.1, hLt⟩]; congr 1; apply Fin.ext; dsimp only; omega
      have hp2 : p.2 ≤ ((r * x / m : ℕ) : ℤ) := (hyMax ▸ hbd.2.2.2).trans (hE ⟨x, by omega⟩).2
      rw [← hx]
      exact (mul_le_mul_of_nonneg_left hp2 (Nat.cast_nonneg m)).trans
        (by exact_mod_cast Nat.mul_div_le (r * x) m)

end PaperLib.CylindricPartition.LatticePath

/-! ### Rational-Slope Paths, Rational Dyck Paths, and Kreweras Determinant -/

namespace Combinatorics

section RationalDyckCarriers

/-- East--North lattice paths from `(0, 0)` to `(X, Y)` staying weakly below `m * y = r * x`. -/
def RationalSlopePath (m r X Y : ℕ) : Type :=
  {P : PaperLib.CylindricPartition.LatticePath (0, 0) ((X : ℤ), (Y : ℤ)) // P.StaysBelowSlope m r}

/-- `Fintype` instance on `RationalSlopePath m r X Y`. -/
noncomputable instance instFintypeRationalSlopePath (m r X Y : ℕ) :
    Fintype (RationalSlopePath m r X Y) :=
  Subtype.fintype (PaperLib.CylindricPartition.LatticePath.StaysBelowSlope m r)

/-- Rational-slope Dyck paths of slope `r / m` and size `n`: East--North paths from `(0, 0)` to
`(m * n, r * n)` staying weakly below `m * y = r * x`. -/
abbrev RationalDyckPath (m r n : ℕ) : Type := RationalSlopePath m r (m * n) (r * n)

/-- Canonical bijection between `RationalDyckPath m r n` (`m > 0`) and bounded weakly increasing
integer tuples `y : Fin (m * n) → ℤ` with `0 ≤ y t ≤ ⌊r * t / m⌋`. -/
def rationalDyckPathEquivMonotone {m : ℕ} (hm : 0 < m) (r n : ℕ) :
    RationalDyckPath m r n ≃
      BoundedMonotoneTuple (fun t : Fin (m * n) ↦ ((r * t.val / m : ℕ) : ℤ)) 0 where
  toFun P :=
    ⟨fun t ↦ P.1.eastHeight ⟨t.val, by omega⟩,
      fun _ _ ht ↦ P.1.eastHeight_mono (Fin.le_def.mpr ht),
      (PaperLib.CylindricPartition.LatticePath.staysBelowSlope_iff_eastHeight hm
        (by rw [mul_left_comm]) P.1).mp P.2⟩
  invFun y :=
    let hx : (0 : ℤ) ≤ ((m * n : ℕ) : ℤ) := Nat.cast_nonneg _
    let hy : (0 : ℤ) ≤ ((r * n : ℕ) : ℤ) := Nat.cast_nonneg _
    let e := PaperLib.CylindricPartition.LatticePath.equivMonotone
      (A := (0, 0)) (E := (((m * n : ℕ) : ℤ), ((r * n : ℕ) : ℤ))) hx hy
    let f : {h : Fin (((m * n : ℕ) : ℤ) - 0).toNat → ℤ //
        Monotone h ∧ ∀ t, (0 : ℤ) ≤ h t ∧ h t ≤ ((r * n : ℕ) : ℤ)} :=
      ⟨fun t ↦ y.1 ⟨t.val, by have := t.isLt; omega⟩,
        fun _ _ ht ↦ y.2.1 (Fin.le_def.mpr ht), fun t ↦
          have ht_lt : t.val < m * n := by have := t.isLt; omega
          ⟨(y.2.2 ⟨t.val, ht_lt⟩).1,
            (y.2.2 ⟨t.val, ht_lt⟩).2.trans (Nat.cast_le.mpr (Nat.div_le_of_le_mul (by nlinarith)))⟩⟩
    ⟨e.symm f, (PaperLib.CylindricPartition.LatticePath.staysBelowSlope_iff_eastHeight hm
      (by rw [mul_left_comm]) (e.symm f)).mpr fun t ↦ by
        rw [← PaperLib.CylindricPartition.LatticePath.equivMonotone_apply hx hy (e.symm f),
          Equiv.apply_symm_apply]; exact y.2.2 t⟩
  left_inv P := by
    apply Subtype.ext; dsimp only
    convert Equiv.symm_apply_apply (PaperLib.CylindricPartition.LatticePath.equivMonotone
      (Nat.cast_nonneg (m * n)) (Nat.cast_nonneg (r * n))) P.1 using 2
    exact Subtype.ext (funext fun t ↦ (PaperLib.CylindricPartition.LatticePath.equivMonotone_apply
      (Nat.cast_nonneg (m * n)) (Nat.cast_nonneg (r * n)) P.1 t).symm)
  right_inv y := by
    apply Subtype.ext; funext t; dsimp only
    rw [← PaperLib.CylindricPartition.LatticePath.equivMonotone_apply
      (Nat.cast_nonneg (m * n)) (Nat.cast_nonneg (r * n)) _ ⟨t.val, by omega⟩,
      Equiv.apply_symm_apply]

@[simp, grind =]
theorem rationalDyckPathEquivMonotone_apply {m : ℕ} (hm : 0 < m) (r n : ℕ)
    (P : RationalDyckPath m r n) (t : Fin (m * n)) :
    (rationalDyckPathEquivMonotone hm r n P).1 t = P.1.eastHeight ⟨t.val, by omega⟩ := rfl

/-- There is a unique size-`0` rational-slope Dyck path (the empty path at the origin). -/
theorem card_rationalDyckPath_zero (m r : ℕ) : Fintype.card (RationalDyckPath m r 0) = 1 := by
  rw [Fintype.card_eq_one_iff]
  let P0 : PaperLib.CylindricPartition.LatticePath (0, 0) (((m * 0 : ℕ) : ℤ), ((r * 0 : ℕ) : ℤ)) :=
    PaperLib.CylindricPartition.LatticePath.nilPath (0, 0)
  refine ⟨⟨P0, fun p hp ↦ ?_⟩,
    fun Q ↦ Subtype.ext (PaperLib.CylindricPartition.LatticePath.eq_nilPath Q.1)⟩
  rcases P0.mem_vertices.mp hp with ⟨k, hk, rfl⟩
  simp only [P0, PaperLib.CylindricPartition.LatticePath.nilPath_steps, List.length_nil,
    Nat.le_zero] at hk
  subst hk; simp

/-- **Kreweras determinant formula for rational-slope Dyck paths**: for `m > 0`, the cardinality
of `RationalDyckPath m r n` equals the determinant of the `(m * n) × (m * n)` Kreweras matrix
with upper boundary `t ↦ ⌊r * t / m⌋` and lower boundary `0`. -/
theorem card_rationalDyckPath_eq_det_krewerasMatrix {m : ℕ} (hm : 0 < m) (r n : ℕ) :
    (Fintype.card (RationalDyckPath m r n) : ℤ) =
      (krewerasMatrix (fun t : Fin (m * n) ↦ ((r * t.val / m : ℕ) : ℤ)) 0).det := by
  rw [Fintype.card_congr (rationalDyckPathEquivMonotone hm r n)]
  exact card_boundedMonotoneTuple_eq_det_krewerasMatrix
    (fun _ _ ht ↦ Nat.cast_le.mpr (Nat.div_le_div_right (Nat.mul_le_mul_left r (Fin.le_def.mp ht))))
    (fun _ _ _ ↦ le_rfl) fun _ ↦ Nat.cast_nonneg _

end RationalDyckCarriers

/-! ### Slope Height, Cyclic Shifts, and Unique First Maximizer -/

section CyclicShiftToolkit

private def mkPath {X Y : ℕ} (s : List Bool) (hcf : s.count false = X) (hct : s.count true = Y) :
    PaperLib.CylindricPartition.LatticePath (0, 0) ((X : ℤ), (Y : ℤ)) :=
  ⟨s, by ext <;> simp only [PaperLib.CylindricPartition.endPoint_def, hcf, hct] <;> omega⟩

private lemma lp_count_false {X Y : ℕ}
    (P : PaperLib.CylindricPartition.LatticePath (0, 0) ((X : ℤ), (Y : ℤ))) :
    P.steps.count false = X := by have := P.count_false; omega

private lemma lp_count_true {X Y : ℕ}
    (P : PaperLib.CylindricPartition.LatticePath (0, 0) ((X : ℤ), (Y : ℤ))) :
    P.steps.count true = Y := by have := P.count_true; omega

private lemma card_latticePath_zero (X Y : ℕ) :
    Fintype.card (PaperLib.CylindricPartition.LatticePath (0, 0) ((X : ℤ), (Y : ℤ))) =
      (X + Y).choose X := by
  have h := PaperLib.CylindricPartition.LatticePath.sum_zpow_eastHeightSum_eq_qBinom (K := ℚ) (q :=
    1)
    one_ne_zero (A := (0, 0)) (E := ((X : ℤ), (Y : ℤ))) (Nat.cast_nonneg X) (Nat.cast_nonneg Y)
  simp only [one_zpow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, one_mul, sub_zero,
    QAnalogue.qBinom_one_left] at h
  rw [show ((X : ℤ) + (Y : ℤ)).toNat = X + Y by omega, Int.toNat_natCast] at h; exact_mod_cast h

/-- Signed height `m * y_t - r * x_t` above the line `m * y = r * x` after `t` steps of `s`. -/
private def slopeHeight (m r : ℕ) (s : List Bool) (t : ℕ) : ℤ :=
  (m : ℤ) * ((s.take t).count true : ℤ) - (r : ℤ) * ((s.take t).count false : ℤ)

private lemma slopeHeight_zero (m r : ℕ) (s : List Bool) :
    slopeHeight m r s 0 = 0 := by simp [slopeHeight]

private lemma slopeHeight_of_length_le (m r : ℕ) (s : List Bool) {t : ℕ} (ht : s.length ≤ t) :
    slopeHeight m r s t = (m : ℤ) * (s.count true : ℤ) - (r : ℤ) * (s.count false : ℤ) := by
  simp [slopeHeight, List.take_of_length_le ht]

private lemma slopeHeight_take (m r : ℕ) (s : List Bool) {a b : ℕ} (hab : b ≤ a) :
    slopeHeight m r (s.take a) b = slopeHeight m r s b := by
  simp [slopeHeight, List.take_take, Nat.min_eq_left hab]

private lemma slopeHeight_append_left (m r : ℕ) (s₁ s₂ : List Bool) {t : ℕ} (ht : t ≤ s₁.length) :
    slopeHeight m r (s₁ ++ s₂) t = slopeHeight m r s₁ t := by
  simp [slopeHeight, List.take_append_of_le_length ht]

private lemma slopeHeight_append_right (m r : ℕ) (s₁ s₂ : List Bool) (t : ℕ) :
    slopeHeight m r (s₁ ++ s₂) (s₁.length + t) =
      slopeHeight m r s₁ s₁.length + slopeHeight m r s₂ t := by
  have htake : (s₁ ++ s₂).take (s₁.length + t) = s₁ ++ s₂.take t := by
    rw [List.take_append, List.take_of_length_le (by omega), Nat.add_sub_cancel_left]
  simp only [slopeHeight, htake, List.count_append, List.take_length, Nat.cast_add]; ring

private lemma slopeHeight_eq_vertex (m r : ℕ) {E : ℤ × ℤ}
    (P : PaperLib.CylindricPartition.LatticePath (0, 0) E) (t : ℕ) :
    slopeHeight m r P.steps t = (m : ℤ) * (P.vertex t).2 - (r : ℤ) * (P.vertex t).1 := by
  simp [slopeHeight, PaperLib.CylindricPartition.LatticePath.vertex_def,
    PaperLib.CylindricPartition.endPoint_def]

private lemma staysBelowSlope_iff_slopeHeight (m r : ℕ) {E : ℤ × ℤ}
    (P : PaperLib.CylindricPartition.LatticePath (0, 0) E) :
    P.StaysBelowSlope m r ↔ ∀ t ≤ P.steps.length, slopeHeight m r P.steps t ≤ 0 := by
  rw [PaperLib.CylindricPartition.LatticePath.staysBelowSlope_iff]
  refine ⟨fun hP t ht ↦ ?_, fun hS p hp ↦ ?_⟩
  · rw [slopeHeight_eq_vertex]; have := hP _ (P.mem_vertices.mpr ⟨t, ht, rfl⟩); omega
  · rcases P.mem_vertices.mp hp with ⟨t, ht, rfl⟩
    have := hS t ht; rw [slopeHeight_eq_vertex] at this; omega

private lemma latticePath_mul_length (m r n : ℕ)
    (Q : PaperLib.CylindricPartition.LatticePath (0, 0) (((m * n : ℕ) : ℤ), ((r * n : ℕ) : ℤ))) :
    Q.steps.length = n * (m + r) := by
  rw [← PaperLib.CylindricPartition.count_false_add_count_true, lp_count_false, lp_count_true]; ring

private lemma slopeHeight_end_eq_zero (m r n : ℕ)
    (Q : PaperLib.CylindricPartition.LatticePath (0, 0) (((m * n : ℕ) : ℤ), ((r * n : ℕ) : ℤ))) :
    slopeHeight m r Q.steps Q.steps.length = 0 := by
  rw [slopeHeight_of_length_le m r Q.steps le_rfl, lp_count_true, lp_count_false]; push_cast; ring

/-- Cyclic left shift of a boolean step sequence by `j` positions. -/
private def shiftLeft (j : ℕ) (s : List Bool) : List Bool := s.drop j ++ s.take j

private lemma shiftLeft_length (j : ℕ) (s : List Bool) : (shiftLeft j s).length = s.length := by
  simp only [shiftLeft, List.length_append, List.length_drop, List.length_take]; omega

private lemma shiftLeft_count (j : ℕ) (s : List Bool) (b : Bool) :
    (shiftLeft j s).count b = s.count b := by
  rw [shiftLeft, List.count_append, add_comm, ← List.count_append, List.take_append_drop]

private def shiftPath {X Y : ℕ} (j : ℕ)
    (P : PaperLib.CylindricPartition.LatticePath (0, 0) ((X : ℤ), (Y : ℤ))) :
    PaperLib.CylindricPartition.LatticePath (0, 0) ((X : ℤ), (Y : ℤ)) :=
  mkPath (shiftLeft j P.steps) (by rw [shiftLeft_count, lp_count_false])
    (by rw [shiftLeft_count, lp_count_true])

private lemma negMod_negMod {L j : ℕ} (hj : j < L) : (L - (L - j) % L) % L = j := by
  rcases Nat.eq_zero_or_pos j with rfl | _
  · simp
  · rw [Nat.mod_eq_of_lt (show L - j < L by omega), Nat.sub_sub_self hj.le, Nat.mod_eq_of_lt hj]

private lemma add_negMod_mod {L j : ℕ} (hj : j < L) : (j + (L - j) % L) % L = 0 := by
  rcases Nat.eq_zero_or_pos j with rfl | _
  · simp
  · rw [Nat.mod_eq_of_lt (show L - j < L by omega), Nat.add_sub_of_le hj.le, Nat.mod_self]

private lemma shiftLeft_inv {j : ℕ} {s : List Bool} (hj : j < s.length) :
    shiftLeft ((s.length - j) % s.length) (shiftLeft j s) = s := by
  rcases Nat.eq_zero_or_pos j with rfl | _
  · simp [shiftLeft]
  · rw [Nat.mod_eq_of_lt (show s.length - j < s.length by omega), shiftLeft, shiftLeft,
      ← List.length_drop (l := s) (i := j), List.drop_left, List.take_left, List.take_append_drop]

private lemma slopeHeight_shiftLeft_le (m r : ℕ) {s : List Bool} {j u : ℕ}
    (hu : u ≤ s.length - j) :
    slopeHeight m r (shiftLeft j s) u = slopeHeight m r s (j + u) - slopeHeight m r s j := by
  have htake : (shiftLeft j s).take u = (s.drop j).take u := by
    rw [shiftLeft, List.take_append_of_le_length (by rw [List.length_drop]; exact hu)]
  simp only [slopeHeight, htake, List.take_add, List.count_append, Nat.cast_add]; ring

private lemma slopeHeight_shiftLeft_ge (m r : ℕ) {s : List Bool} {j u : ℕ}
    (hj : j ≤ s.length) (hu1 : s.length - j ≤ u) (hu2 : u ≤ s.length) :
    slopeHeight m r (shiftLeft j s) u =
      slopeHeight m r s s.length - slopeHeight m r s j +
        slopeHeight m r s (u - (s.length - j)) := by
  have htake : (shiftLeft j s).take u = s.drop j ++ s.take (u - (s.length - j)) := by
    rw [shiftLeft, List.take_append, List.take_of_length_le (by rw [List.length_drop]; omega),
      List.length_drop, List.take_take, Nat.min_eq_left (by omega)]
  have hcnt (b : Bool) : (s.count b : ℤ) = ((s.take j).count b : ℤ) + ((s.drop j).count b : ℤ) := by
    conv_lhs => rw [← List.take_append_drop j s]
    rw [List.count_append, Nat.cast_add]
  simp only [slopeHeight, htake, List.count_append, List.take_length, Nat.cast_add, hcnt]; ring

private lemma slopeHeight_shiftLeft_mod (m r : ℕ) {s : List Bool} {j u : ℕ}
    (hj : j < s.length) (hu : u < s.length) (h0 : slopeHeight m r s s.length = 0) :
    slopeHeight m r (shiftLeft j s) u =
      slopeHeight m r s ((j + u) % s.length) - slopeHeight m r s j := by
  by_cases hlt : u < s.length - j
  · rw [slopeHeight_shiftLeft_le m r hlt.le, Nat.mod_eq_of_lt (by omega)]
  · rw [slopeHeight_shiftLeft_ge m r hj.le (by omega) hu.le, h0, zero_sub,
      show (j + u) % s.length = u - (s.length - j) by
        rw [show j + u = s.length + (u - (s.length - j)) by omega, Nat.add_mod_left,
          Nat.mod_eq_of_lt (by omega)]]; ring

/-- Predicate asserting that `j` is the unique smallest maximizer of `f : Fin L → ℤ`. -/
private def IsFirstMax {L : ℕ} (f : Fin L → ℤ) (j : Fin L) : Prop :=
  (∀ t : Fin L, t < j → f t < f j) ∧ (∀ t : Fin L, f t ≤ f j)

/-- Unique smallest maximizer of `f : Fin L → ℤ` for `L > 0`. -/
private def firstMaxIdx {L : ℕ} (hL : 0 < L) (f : Fin L → ℤ) : Fin L :=
  let _ : Nonempty (Fin L) := ⟨⟨0, hL⟩⟩
  (Finset.univ.filter fun t ↦ f t = Finset.univ.sup' Finset.univ_nonempty f).min' <| by
    obtain ⟨t, _, ht⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty f
    exact ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_univ t, ht.symm⟩⟩

private lemma isFirstMax_firstMaxIdx {L : ℕ} (hL : 0 < L) (f : Fin L → ℤ) :
    IsFirstMax f (firstMaxIdx hL f) := by
  let _ : Nonempty (Fin L) := ⟨⟨0, hL⟩⟩
  set S := Finset.univ.filter fun t ↦ f t = Finset.univ.sup' Finset.univ_nonempty f
  have hS : S.Nonempty := by
    obtain ⟨t, _, ht⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty f
    exact ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_univ t, ht.symm⟩⟩
  have hfM : f (S.min' hS) = Finset.univ.sup' Finset.univ_nonempty f :=
    (Finset.mem_filter.mp (Finset.min'_mem S hS)).2
  exact ⟨fun t ht ↦ lt_of_le_of_ne (hfM.symm ▸ Finset.le_sup' f (Finset.mem_univ t)) fun heq ↦
    not_le_of_gt ht (Finset.min'_le S t (Finset.mem_filter.mpr ⟨Finset.mem_univ t, heq.trans hfM⟩)),
    fun t ↦ hfM.symm ▸ Finset.le_sup' f (Finset.mem_univ t)⟩

private lemma eq_firstMaxIdx_of_isFirstMax {L : ℕ} (hL : 0 < L) {f : Fin L → ℤ} {j : Fin L}
    (hj : IsFirstMax f j) : j = firstMaxIdx hL f := by
  have h0 := isFirstMax_firstMaxIdx hL f
  rcases lt_trichotomy j (firstMaxIdx hL f) with hlt | rfl | hgt
  · exact absurd (h0.1 _ hlt) (not_lt_of_ge (hj.2 _))
  · rfl
  · exact absurd (hj.1 _ hgt) (not_lt_of_ge (h0.2 _))

end CyclicShiftToolkit

/-! ### Raney's Cycle Lemma and Fuss--Catalan Path Enumeration -/

section RaneyFussCatalan

private lemma raney_length (k n : ℕ)
    (Q : PaperLib.CylindricPartition.LatticePath (0, 0) ((n : ℤ), ((k * n + 1 : ℕ) : ℤ))) :
    Q.steps.length = (k + 1) * n + 1 := by
  rw [← PaperLib.CylindricPartition.count_false_add_count_true, lp_count_false, lp_count_true]; ring

private lemma raney_shiftLeft_nonpos_iff (k n : ℕ)
    (Q : PaperLib.CylindricPartition.LatticePath (0, 0) ((n : ℤ), ((k * n + 1 : ℕ) : ℤ)))
    (j : Fin ((k + 1) * n + 1)) :
    (∀ u < (k + 1) * n + 1, slopeHeight 1 k (shiftLeft j.val Q.steps) u ≤ 0) ↔
      IsFirstMax (fun u : Fin ((k + 1) * n + 1) ↦ slopeHeight 1 k Q.steps u.val) j := by
  have hlen : Q.steps.length = (k + 1) * n + 1 := raney_length k n Q
  have htot : slopeHeight 1 k Q.steps Q.steps.length = 1 := by
    rw [slopeHeight_of_length_le 1 k Q.steps le_rfl, lp_count_true, lp_count_false]; push_cast; ring
  have hjlt : j.val < Q.steps.length := by omega
  constructor
  · intro hall
    refine ⟨fun t ht ↦ ?_, fun t ↦ ?_⟩
    · dsimp only
      have h1 := hall (Q.steps.length - j.val + t.val) (by have := Fin.lt_def.mp ht; omega)
      rw [slopeHeight_shiftLeft_ge 1 k hjlt.le (by omega) (by have := Fin.lt_def.mp ht; omega),
        htot, Nat.add_sub_cancel_left] at h1; omega
    · dsimp only
      by_cases htj : j.val ≤ t.val
      · have h1 := hall (t.val - j.val) (by omega)
        rw [slopeHeight_shiftLeft_le 1 k (by omega), Nat.add_sub_cancel' htj] at h1; omega
      · have h1 := hall (Q.steps.length - j.val + t.val) (by omega)
        rw [slopeHeight_shiftLeft_ge 1 k hjlt.le (by omega) (by omega), htot,
          Nat.add_sub_cancel_left] at h1; omega
  · rintro ⟨hgt, hge⟩ u hu
    by_cases hle : u < Q.steps.length - j.val
    · rw [slopeHeight_shiftLeft_le 1 k hle.le]
      have := hge ⟨j.val + u, by omega⟩; dsimp only at this; omega
    · rw [slopeHeight_shiftLeft_ge 1 k hjlt.le (by omega) (by omega), htot]
      have := hgt ⟨u - (Q.steps.length - j.val), by omega⟩
        (Fin.lt_def.mpr (show u - (Q.steps.length - j.val) < j.val by omega))
      dsimp only at this; omega

private lemma raney_split (k n : ℕ)
    (Q : PaperLib.CylindricPartition.LatticePath (0, 0) ((n : ℤ), ((k * n + 1 : ℕ) : ℤ))) :
    let j := firstMaxIdx (Nat.succ_pos ((k + 1) * n))
      (fun u : Fin ((k + 1) * n + 1) ↦ slopeHeight 1 k Q.steps u.val)
    let s' := shiftLeft j.val Q.steps
    (∀ u < (k + 1) * n + 1, slopeHeight 1 k s' u ≤ 0) ∧ s'.take ((k + 1) * n) ++ [true] = s' := by
  intro j s'
  have hnonpos : ∀ u < (k + 1) * n + 1, slopeHeight 1 k s' u ≤ 0 :=
    (raney_shiftLeft_nonpos_iff k n Q j).mpr (isFirstMax_firstMaxIdx _ _)
  refine ⟨hnonpos, ?_⟩
  have hlen : s'.length = (k + 1) * n + 1 := by rw [shiftLeft_length, raney_length]
  have h1 : slopeHeight 1 k s' ((k + 1) * n) ≤ 0 := hnonpos ((k + 1) * n) (by omega)
  have htot : slopeHeight 1 k s' ((k + 1) * n + 1) = 1 := by
    rw [slopeHeight_of_length_le 1 k s' hlen.le, shiftLeft_count, shiftLeft_count,
      lp_count_true, lp_count_false]; push_cast; ring
  have hsplit := List.take_succ_eq_append_getElem (l := s') (i := (k + 1) * n) (by omega)
  rw [show (k + 1) * n + 1 = s'.length by omega, List.take_length] at hsplit
  cases hb : s'[(k + 1) * n]'(by omega)
  · exfalso; rw [hb] at hsplit
    have hlen1 : (s'.take ((k + 1) * n)).length = (k + 1) * n := List.length_take_of_le (by omega)
    have hstep : slopeHeight 1 k s' ((k + 1) * n + 1) =
        slopeHeight 1 k s' ((k + 1) * n) - (k : ℤ) := by
      conv_lhs => rw [hsplit, show (k + 1) * n + 1 = (s'.take ((k + 1) * n)).length + 1 by omega]
      rw [slopeHeight_append_right, hlen1, slopeHeight_take 1 k s' le_rfl]; simp [slopeHeight]; ring
    omega
  · rw [hb] at hsplit; exact hsplit.symm

/-- Raney's cycle-lemma bijection: pairing an integral-slope Dyck path of slope `k` and size `n`
with a cyclic rotation offset in `Fin ((k + 1) * n + 1)` yields all East--North lattice paths from
`(0, 0)` to `(n, k * n + 1)`. -/
private def raneyEquiv (k n : ℕ) :
    RationalDyckPath 1 k n × Fin ((k + 1) * n + 1) ≃
      PaperLib.CylindricPartition.LatticePath (0, 0) ((n : ℤ), ((k * n + 1 : ℕ) : ℤ)) where
  toFun Pj :=
    let L := (k + 1) * n + 1
    mkPath (shiftLeft ((L - Pj.2.val) % L) (Pj.1.1.steps ++ [true]))
      (by rw [shiftLeft_count, List.count_append, lp_count_false]; simp)
      (by rw [shiftLeft_count, List.count_append, lp_count_true]; simp)
  invFun Q :=
    let j := firstMaxIdx (Nat.succ_pos ((k + 1) * n))
      (fun u : Fin ((k + 1) * n + 1) ↦ slopeHeight 1 k Q.steps u.val)
    let s' := shiftLeft j.val Q.steps
    have ⟨hnonpos, hsplit⟩ := raney_split k n Q
    let P : PaperLib.CylindricPartition.LatticePath (0, 0) (((1 * n : ℕ) : ℤ), ((k * n : ℕ) : ℤ)) :=
      mkPath (s'.take ((k + 1) * n))
        (by have h := congrArg (List.count false) hsplit
            simp [s', shiftLeft_count, lp_count_false] at h ⊢; omega)
        (by have h := congrArg (List.count true) hsplit
            simp [s', shiftLeft_count, lp_count_true] at h ⊢; omega)
    have hP : P.StaysBelowSlope 1 k := by
      rw [staysBelowSlope_iff_slopeHeight]; intro t ht
      have hlen : s'.length = (k + 1) * n + 1 := by rw [shiftLeft_length, raney_length]
      have ht' : t ≤ (k + 1) * n := ht.trans (List.length_take_of_le (by omega)).le
      change slopeHeight 1 k (s'.take ((k + 1) * n)) t ≤ 0
      rw [slopeHeight_take 1 k s' ht']; exact hnonpos t (by omega)
    (⟨P, hP⟩, j)
  left_inv := by
    rintro ⟨P, j⟩
    let L := (k + 1) * n + 1; have hL : 0 < L := Nat.succ_pos _
    let s₀ := P.1.steps ++ [true]
    have hPlen : P.1.steps.length = (k + 1) * n := by
      have := latticePath_mul_length 1 k n P.1; linarith
    have hs₀len : s₀.length = L := by simp [s₀, hPlen, L]
    set Q := mkPath (X := n) (Y := k * n + 1) (shiftLeft ((L - j.val) % L) s₀)
      (by rw [shiftLeft_count, List.count_append, lp_count_false]; simp)
      (by rw [shiftLeft_count, List.count_append, lp_count_true]; simp)
    have hrot : shiftLeft j.val Q.steps = s₀ := by
      have hinv := shiftLeft_inv (s := s₀) (j := (L - j.val) % L)
        (by rw [hs₀len]; exact Nat.mod_lt _ hL)
      rwa [hs₀len, negMod_negMod j.isLt] at hinv
    have hnonpos : ∀ u < L, slopeHeight 1 k (shiftLeft j.val Q.steps) u ≤ 0 := fun u hu ↦ by
      rw [hrot, slopeHeight_append_left 1 k P.1.steps [true] (by omega)]
      exact (staysBelowSlope_iff_slopeHeight 1 k P.1).mp P.2 u (by omega)
    have hj_eq : firstMaxIdx hL (fun u : Fin L ↦ slopeHeight 1 k Q.steps u.val) = j :=
      (eq_firstMaxIdx_of_isFirstMax hL ((raney_shiftLeft_nonpos_iff k n Q j).mp hnonpos)).symm
    exact Prod.ext (Subtype.ext (PaperLib.CylindricPartition.LatticePath.ext <| by
      change (shiftLeft (firstMaxIdx hL (fun u : Fin L ↦ slopeHeight 1 k Q.steps u.val)).val
        Q.steps).take ((k + 1) * n) = P.1.steps
      rw [hj_eq, hrot]; simp [s₀, hPlen])) hj_eq
  right_inv Q := by
    apply PaperLib.CylindricPartition.LatticePath.ext
    let L := (k + 1) * n + 1
    let j := firstMaxIdx (Nat.succ_pos ((k + 1) * n))
      (fun u : Fin L ↦ slopeHeight 1 k Q.steps u.val)
    have hQlen : Q.steps.length = L := raney_length k n Q
    change shiftLeft ((L - j.val) % L) ((shiftLeft j.val Q.steps).take ((k + 1) * n) ++ [true]) =
      Q.steps
    rw [(raney_split k n Q).2]
    simpa [hQlen] using shiftLeft_inv (s := Q.steps) (j := j.val) (by omega)

/-- **Raney's cycle-lemma identity for integral-slope Dyck paths**: for all `k, n : ℕ`,
`(k * n + 1) * Fintype.card (RationalDyckPath 1 k n) = ((k + 1) * n).choose n`. -/
theorem mul_card_rationalDyckPath_one_eq_choose (k n : ℕ) :
    (k * n + 1) * Fintype.card (RationalDyckPath 1 k n) = ((k + 1) * n).choose n := by
  have hcard := Fintype.card_congr (raneyEquiv k n)
  rw [Fintype.card_prod, Fintype.card_fin, card_latticePath_zero,
    show n + (k * n + 1) = (k + 1) * n + 1 by ring] at hcard
  have hbinom := Nat.choose_mul_succ_eq ((k + 1) * n) n
  rw [show (k + 1) * n + 1 - n = k * n + 1 by rw [Nat.succ_mul]; omega, ← hcard] at hbinom
  exact Nat.mul_left_cancel (Nat.succ_pos ((k + 1) * n)) (by linarith)

/-- Integral-slope Dyck paths of slope `k` and size `n` are enumerated by the Fuss--Catalan number
`PaperLib.Nat.fussCatalan k n`. -/
theorem card_rationalDyckPath_one_eq_fussCatalan (k n : ℕ) :
    Fintype.card (RationalDyckPath 1 k n) = PaperLib.Nat.fussCatalan k n := by
  apply Nat.mul_left_cancel (Nat.succ_pos (k * n))
  rw [mul_card_rationalDyckPath_one_eq_choose, PaperLib.Nat.mul_fussCatalan_eq_choose]

/-- Slope-`1` Dyck paths of size `n` are enumerated by the Catalan number `catalan n`. -/
theorem card_rationalDyckPath_one_one_eq_catalan (n : ℕ) :
    Fintype.card (RationalDyckPath 1 1 n) = catalan n := by
  rw [card_rationalDyckPath_one_eq_fussCatalan, PaperLib.Nat.fussCatalan_one_left]

end RaneyFussCatalan

/-! ### Bizley's Partition-Sum Formula for Coprime Rational-Slope Dyck Paths -/

section BizleyFormula

theorem bizleyTerm_def' (m r i : ℕ) :
    bizleyTerm m r i = (((i * (m + r)).choose (i * m) : ℚ) / ((i * (m + r) : ℕ) : ℚ)) := rfl

/-- Bizley's partition sum over integer partitions of `n`:
`∑_{p ⊢ n} ∏_{i=1}^n (bizleyTerm m r i) ^ (c_i(p)) / c_i(p)!`, where `c_i(p) = p.parts.count i`. -/
def bizleySum (m r n : ℕ) : ℚ :=
  ∑ p : Nat.Partition n, ∏ i ∈ Finset.Icc 1 n,
    (bizleyTerm m r i) ^ (p.parts.count i) / ((p.parts.count i).factorial : ℚ)

/-- Unfolding equation for `Combinatorics.bizleySum`. -/
theorem bizleySum_def (m r n : ℕ) :
    bizleySum m r n = ∑ p : Nat.Partition n, ∏ i ∈ Finset.Icc 1 n,
      (bizleyTerm m r i) ^ (p.parts.count i) / ((p.parts.count i).factorial : ℚ) := rfl

@[simp, grind =]
theorem bizleySum_zero (m r : ℕ) : bizleySum m r 0 = 1 := by rw [bizleySum_def]; simp

@[simp, grind =]
theorem bizleySum_one (m r : ℕ) : bizleySum m r 1 = bizleyTerm m r 1 := by
  rw [bizleySum_def, Fintype.sum_unique]; simp [Nat.Partition.partition_one_parts]

private lemma sum_mul_count_parts {n : ℕ} (p : Nat.Partition n) :
    ∑ i ∈ Finset.Icc 1 n, i * p.parts.count i = n := by
  have hsub : p.parts.toFinset ⊆ Finset.Icc 1 n := fun x hx ↦ by
    rw [Multiset.mem_toFinset] at hx
    exact Finset.mem_Icc.mpr ⟨p.parts_pos hx, Nat.Partition.le_of_mem_parts hx⟩
  rw [(Finset.sum_subset hsub fun x _ hx ↦ by
      rw [Multiset.mem_toFinset] at hx; rw [Multiset.count_eq_zero.mpr hx, mul_zero]).symm,
    Finset.sum_congr rfl fun _ _ ↦ (mul_comm _ _).trans (smul_eq_mul ..).symm,
    ← Finset.sum_multiset_count p.parts, p.parts_sum]

private lemma count_sum_replicate (n : ℕ) (f : ℕ → ℕ) (j : ℕ) :
    (∑ i ∈ Finset.Icc 1 n, Multiset.replicate (f i) i).count j =
      if j ∈ Finset.Icc 1 n then f j else 0 := by
  simp only [Multiset.count_sum', Multiset.count_replicate]
  split_ifs with hj
  · rw [Finset.sum_eq_single j (fun b _ hbj ↦ by simp [hbj]) (fun h ↦ absurd hj h)]; simp
  · exact Finset.sum_eq_zero fun b hb ↦ by simp [show b ≠ j from fun h ↦ hj (h ▸ hb)]

/-- Multiplicity-vector (`Finset.weightedFinsuppAntidiag`) reformulation of `bizleySum m r n`. -/
theorem bizleySum_eq_weightedFinsuppAntidiag (m r n : ℕ) :
    bizleySum m r n =
      ∑ a ∈ (Finset.Icc 1 n).weightedFinsuppAntidiag (fun i ↦ ⟨max 1 i, by omega⟩) n,
        ∏ i ∈ Finset.Icc 1 n, (bizleyTerm m r i) ^ (a i) / ((a i).factorial : ℚ) := by
  rw [bizleySum_def]
  let wt : ℕ → ℕ+ := fun i ↦ ⟨max 1 i, by omega⟩
  let toAntidiag (p : Nat.Partition n) : ℕ →₀ ℕ :=
    Finsupp.onFinset (Finset.Icc 1 n) (fun i ↦ p.parts.count i) fun i hi ↦ by
      have hmem : i ∈ p.parts := Multiset.count_pos.mp (Nat.pos_of_ne_zero hi)
      exact Finset.mem_Icc.mpr ⟨p.parts_pos hmem, Nat.Partition.le_of_mem_parts hmem⟩
  have hto_mem (p : Nat.Partition n) :
      toAntidiag p ∈ (Finset.Icc 1 n).weightedFinsuppAntidiag wt n := by
    rw [Finset.mem_weightedFinsuppAntidiag]
    refine ⟨Finsupp.support_onFinset_subset, (Finset.sum_congr rfl fun i hi ↦ ?_).trans
      (sum_mul_count_parts p)⟩
    simp only [wt, toAntidiag, Finsupp.onFinset_apply, PNat.mk_coe,
      max_eq_right (Finset.mem_Icc.mp hi).1]
  let ofAntidiag (a : ℕ →₀ ℕ) (ha : a ∈ (Finset.Icc 1 n).weightedFinsuppAntidiag wt n) :
      Nat.Partition n :=
    ⟨∑ i ∈ Finset.Icc 1 n, Multiset.replicate (a i) i, by
      intro x hx; rw [Multiset.mem_sum] at hx; rcases hx with ⟨i, hi, hxi⟩
      rw [Multiset.mem_replicate] at hxi; have := (Finset.mem_Icc.mp hi).1; omega, by
      rw [Multiset.sum_sum]
      exact (Finset.sum_congr rfl fun i hi ↦ by
        simp only [Multiset.sum_replicate, smul_eq_mul, wt, PNat.mk_coe,
          max_eq_right (Finset.mem_Icc.mp hi).1, mul_comm]).trans
        (Finset.mem_weightedFinsuppAntidiag.mp ha).2⟩
  refine Finset.sum_nbij' (fun p ↦ toAntidiag p)
    (fun a ↦ if ha : a ∈ (Finset.Icc 1 n).weightedFinsuppAntidiag wt n
      then ofAntidiag a ha else default)
    (fun p _ ↦ hto_mem p) (fun _ _ ↦ Finset.mem_univ _) ?_ ?_
    (fun p _ ↦ Finset.prod_congr rfl fun i _ ↦ by simp [toAntidiag])
  · intro p _; rw [dite_eq_left (hto_mem p)]; apply Nat.Partition.ext; ext j
    simp only [ofAntidiag, count_sum_replicate, toAntidiag, Finsupp.onFinset_apply]
    split_ifs with hj
    · rfl
    · exact (Multiset.count_eq_zero.mpr fun hmem ↦
        hj (Finset.mem_Icc.mpr ⟨p.parts_pos hmem, Nat.Partition.le_of_mem_parts hmem⟩)).symm
  · intro a ha; rw [dite_eq_left ha]; ext j
    simp only [toAntidiag, Finsupp.onFinset_apply, ofAntidiag, count_sum_replicate]
    split_ifs with hj
    · rfl
    · by_contra hne
      exact hj ((Finset.mem_weightedFinsuppAntidiag.mp ha).1
        (Finsupp.mem_support_iff.mpr (Ne.symm hne)))

private lemma mul_bizleySum_eq_sum (m r n : ℕ) :
    (n : ℚ) * bizleySum m r n =
      ∑ i ∈ Finset.Icc 1 n, (i : ℚ) * bizleyTerm m r i * bizleySum m r (n - i) := by
  let term (j c : ℕ) : ℚ := (bizleyTerm m r j) ^ c / (c.factorial : ℚ)
  let W (k : ℕ) (p : Nat.Partition k) : ℚ := ∏ j ∈ Finset.Icc 1 k, term j (p.parts.count j)
  have h1 : (n : ℚ) * bizleySum m r n =
      ∑ i ∈ Finset.Icc 1 n, (i : ℚ) * ∑ p : Nat.Partition n, (p.parts.count i : ℚ) * W n p := by
    rw [bizleySum_def, Finset.mul_sum, Finset.sum_congr rfl fun p _ ↦ (by
        rw [show (n : ℚ) = ∑ i ∈ Finset.Icc 1 n, (i : ℚ) * (p.parts.count i : ℚ) by
          exact_mod_cast (sum_mul_count_parts p).symm, Finset.sum_mul]
        exact Finset.sum_congr rfl fun _ _ ↦ mul_assoc _ _ _ :
          (n : ℚ) * W n p = ∑ i ∈ Finset.Icc 1 n, (i : ℚ) * ((p.parts.count i : ℚ) * W n p)),
      Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ ↦ (Finset.mul_sum _ _ _).symm
  rw [h1]; refine Finset.sum_congr rfl fun i hi ↦ ?_; rw [mul_assoc]; congr 1
  rcases Finset.mem_Icc.mp hi with ⟨hi1, hin⟩
  have hfilt : ∑ p : Nat.Partition n, (p.parts.count i : ℚ) * W n p =
      ∑ p : {p : Nat.Partition n // i ∈ p.parts}, (p.1.parts.count i : ℚ) * W n p.1 := by
    rw [← Finset.sum_filter_of_ne (p := fun p : Nat.Partition n ↦ i ∈ p.parts)
      fun p _ hne ↦ Multiset.count_pos.mp (Nat.pos_of_ne_zero fun h0 ↦ hne (by simp [h0]))]
    exact (Finset.sum_nbij Subtype.val (fun p _ ↦ by simp [p.2]) (fun _ _ _ _ h ↦ Subtype.ext h)
      (fun p hp ↦ ⟨⟨p, (Finset.mem_filter.mp hp).2⟩, by simp⟩) (fun _ _ ↦ rfl)).symm
  rw [hfilt, bizleySum_def, Finset.mul_sum]
  refine Fintype.sum_equiv (Nat.Partition.partitionWithPartEquiv hi1 hin) _ _ fun p ↦ ?_
  set q := Nat.Partition.partitionWithPartEquiv hi1 hin p
  have hq_parts : q.parts = p.1.parts.erase i :=
    Nat.Partition.partitionWithPartEquiv_apply_parts hi1 hin p
  have hc_pos : 1 ≤ p.1.parts.count i := Nat.succ_le_of_lt (Multiset.count_pos.mpr p.2)
  set d : ℕ := p.1.parts.count i - 1; have hc_eq : p.1.parts.count i = d + 1 := by omega
  have hsplit_p : W n p.1 = term i (d + 1) * ∏ j ∈ (Finset.Icc 1 n).erase i,
      term j (p.1.parts.count j) := by
    dsimp only [W]; rw [← Finset.mul_prod_erase (Finset.Icc 1 n) _ hi, hc_eq]
  have hsplit_q : W (n - i) q = term i d * ∏ j ∈ (Finset.Icc 1 n).erase i,
      term j (p.1.parts.count j) := by
    have hprod_eq : W (n - i) q = ∏ j ∈ Finset.Icc 1 n, term j (q.parts.count j) :=
      Finset.prod_subset (Finset.Icc_subset_Icc_right (by omega)) fun j hj1 hj2 ↦ by
        have hj_not : j ∉ q.parts := fun hmem ↦ by
          simp only [Finset.mem_Icc] at hj1 hj2
          exact not_le_of_gt (show n - i < j by omega) (Nat.Partition.le_of_mem_parts hmem)
        simp [term, Multiset.count_eq_zero.mpr hj_not]
    rw [hprod_eq, ← Finset.mul_prod_erase (Finset.Icc 1 n) _ hi, hq_parts,
      Multiset.count_erase_self]
    exact congrArg _ (Finset.prod_congr rfl fun j hj ↦ by
      rw [Multiset.count_erase_of_ne (Finset.ne_of_mem_erase hj)])
  change (p.1.parts.count i : ℚ) * W n p.1 = bizleyTerm m r i * W (n - i) q
  rw [hsplit_p, hsplit_q, hc_eq]; simp only [term, Nat.factorial_succ, Nat.cast_mul, pow_succ']
  have hd1 : ((d + 1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero d)
  field_simp [hd1]

/-- Pairs `(Q, t*)` of a lattice path `Q` to `(m * n, r * n)` and a maximizer `t*` of
`slopeHeight m r Q.steps` on `Fin (n * (m + r))`. -/
private abbrev MaxMarkedPath (m r n : ℕ) :=
  {p : PaperLib.CylindricPartition.LatticePath (0, 0) (((m * n : ℕ) : ℤ), ((r * n : ℕ) : ℤ)) ×
      Fin (n * (m + r)) //
    ∀ u : Fin (n * (m + r)), slopeHeight m r p.1.steps u.val ≤ slopeHeight m r p.1.steps p.2.val}

/-- Cyclic-rotation bijection `(RationalDyckPath m r n) × Fin (n * (m + r)) ≃ MaxMarkedPath m r n`
sending the origin of a Dyck path to a marked maximizer. -/
private def rationalDyckProdEquivMaxMarked {m r n : ℕ} (hL : 0 < n * (m + r)) :
    RationalDyckPath m r n × Fin (n * (m + r)) ≃ MaxMarkedPath m r n where
  toFun Pj :=
    let L := n * (m + r); let tStar : Fin L := ⟨(L - Pj.2.val) % L, Nat.mod_lt _ hL⟩
    have hPlen : Pj.1.1.steps.length = L := latticePath_mul_length m r n Pj.1.1
    ⟨(shiftPath Pj.2.val Pj.1.1, tStar), fun u ↦ by
      have h0 := slopeHeight_end_eq_zero m r n Pj.1.1
      have hQu := slopeHeight_shiftLeft_mod m r (s := Pj.1.1.steps) (j := Pj.2.val) (u := u.val)
        (by omega) (by omega) h0
      have hQt := slopeHeight_shiftLeft_mod m r (s := Pj.1.1.steps) (j := Pj.2.val)
        (u := tStar.val) (by omega) (by omega) h0
      have hle0 := (staysBelowSlope_iff_slopeHeight m r Pj.1.1).mp Pj.1.2
        ((Pj.2.val + u.val) % Pj.1.1.steps.length) (Nat.mod_lt _ (by omega)).le
      change slopeHeight m r (shiftLeft Pj.2.val Pj.1.1.steps) u.val ≤
        slopeHeight m r (shiftLeft Pj.2.val Pj.1.1.steps) tStar.val
      rw [hQu, hQt, show (Pj.2.val + tStar.val) % Pj.1.1.steps.length = 0 by
        rw [hPlen]; exact add_negMod_mod Pj.2.isLt, slopeHeight_zero]; linarith⟩
  invFun Qt :=
    let L := n * (m + r); let P := shiftPath Qt.1.2.val Qt.1.1
    have hQlen : Qt.1.1.steps.length = L := latticePath_mul_length m r n Qt.1.1
    have hP : P.StaysBelowSlope m r := by
      rw [staysBelowSlope_iff_slopeHeight]; intro u hu
      have hPlen : P.steps.length = L := latticePath_mul_length m r n P
      rcases eq_or_lt_of_le hu with rfl | hlt
      · rw [slopeHeight_end_eq_zero m r n P]
      · have hPu := slopeHeight_shiftLeft_mod m r (s := Qt.1.1.steps) (j := Qt.1.2.val) (u := u)
          (by omega) (by omega) (slopeHeight_end_eq_zero m r n Qt.1.1)
        have hmax := Qt.2 ⟨(Qt.1.2.val + u) % L, Nat.mod_lt _ hL⟩
        change slopeHeight m r (shiftLeft Qt.1.2.val Qt.1.1.steps) u ≤ 0
        rw [hPu, hQlen]; linarith
    (⟨P, hP⟩, ⟨(L - Qt.1.2.val) % L, Nat.mod_lt _ hL⟩)
  left_inv := by
    rintro ⟨P, j⟩; have hPlen : P.1.steps.length = n * (m + r) := latticePath_mul_length m r n P.1
    refine Prod.ext (Subtype.ext (PaperLib.CylindricPartition.LatticePath.ext ?_))
      (Fin.ext (negMod_negMod j.isLt))
    simpa [shiftPath, mkPath, hPlen] using shiftLeft_inv (s := P.1.steps) (j := j.val) (by omega)
  right_inv := by
    rintro ⟨⟨Q, t⟩, _⟩; have hQlen : Q.steps.length = n * (m + r) := latticePath_mul_length m r n Q
    refine Subtype.ext (Prod.ext (PaperLib.CylindricPartition.LatticePath.ext ?_)
      (Fin.ext (negMod_negMod t.isLt)))
    simpa [shiftPath, mkPath, hQlen] using shiftLeft_inv (s := Q.steps) (j := t.val) (by omega)

private lemma maxMarked_cut_props {m r n : ℕ} (hm : 0 < m) (hcop : Nat.Coprime m r)
    (hL : 0 < n * (m + r))
    (Q : PaperLib.CylindricPartition.LatticePath (0, 0) (((m * n : ℕ) : ℤ), ((r * n : ℕ) : ℤ)))
    (tStar : Fin (n * (m + r)))
    (ht : ∀ u : Fin (n * (m + r)),
      slopeHeight m r Q.steps u.val ≤ slopeHeight m r Q.steps tStar.val) :
    let t0 := firstMaxIdx hL (fun u : Fin (n * (m + r)) ↦ slopeHeight m r Q.steps u.val)
    let B := (Q.steps.drop t0.val).take (tStar.val - t0.val)
    t0.val ≤ tStar.val ∧ slopeHeight m r B B.length = 0 ∧
      B.count false = m * (B.count false / m) ∧ B.count true = r * (B.count false / m) ∧
      B.length = (B.count false / m) * (m + r) ∧ B.count false / m < n := by
  intro t0 B
  have hQlen : Q.steps.length = n * (m + r) := latticePath_mul_length m r n Q
  let f : Fin (n * (m + r)) → ℤ := fun u ↦ slopeHeight m r Q.steps u.val
  have ht0_max : IsFirstMax f t0 := isFirstMax_firstMaxIdx hL f
  have ht0_le : t0.val ≤ tStar.val := by
    by_contra hgt; exact not_lt_of_ge (ht t0) (ht0_max.1 tStar (Fin.lt_def.mpr (by omega)))
  have hf_eq : f t0 = f tStar := le_antisymm (ht t0) (ht0_max.2 tStar)
  let A := Q.steps.take t0.val; have hAlen : A.length = t0.val := List.length_take_of_le (by omega)
  have hBlen : B.length = tStar.val - t0.val := by
    rw [List.length_take, List.length_drop, hQlen]; omega
  have hAB : A ++ B = Q.steps.take tStar.val := by
    dsimp only [A, B]; rw [← List.take_add, Nat.add_sub_cancel' ht0_le]
  have hB_slope : slopeHeight m r B B.length = 0 := by
    have h := slopeHeight_append_right m r A B B.length
    rw [hAB, hAlen, hBlen, Nat.add_sub_cancel' ht0_le,
      slopeHeight_take m r Q.steps le_rfl, slopeHeight_take m r Q.steps le_rfl] at h
    rw [hBlen]; linarith [show slopeHeight m r Q.steps t0.val = slopeHeight m r Q.steps tStar.val
      from hf_eq]
  have hB_eq : m * B.count true = r * B.count false := by
    rw [slopeHeight_of_length_le m r B le_rfl] at hB_slope
    exact_mod_cast (show (m : ℤ) * (B.count true : ℤ) = (r : ℤ) * (B.count false : ℤ) by linarith)
  have hB_cf : B.count false = m * (B.count false / m) :=
    (Nat.mul_div_cancel' (hcop.dvd_of_dvd_mul_left ⟨B.count true, hB_eq.symm⟩)).symm
  have hB_ct : B.count true = r * (B.count false / m) := by
    apply Nat.mul_left_cancel hm; rw [hB_eq]; conv_lhs => rw [hB_cf]
    ring
  have hB_len_k : B.length = (B.count false / m) * (m + r) := by
    have := PaperLib.CylindricPartition.count_false_add_count_true B; rw [hB_cf,
      hB_ct] at this; linarith
  exact ⟨ht0_le, hB_slope, hB_cf, hB_ct, hB_len_k,
    Nat.lt_of_mul_lt_mul_right (show (B.count false / m) * (m + r) < n * (m + r) by omega)⟩

private lemma slopeHeight_splice_le (m r : ℕ) {A B C : List Bool} {u : ℕ} (hu : u ≤ A.length) :
    slopeHeight m r (A ++ B ++ C) u = slopeHeight m r (A ++ C) u := by
  rw [List.append_assoc, slopeHeight_append_left _ _ _ _ hu, slopeHeight_append_left _ _ _ _ hu]

private lemma slopeHeight_splice_ge (m r : ℕ) {A B C : List Bool}
    (hB0 : slopeHeight m r B B.length = 0) (w : ℕ) :
    slopeHeight m r (A ++ B ++ C) (A.length + B.length + w) =
      slopeHeight m r (A ++ C) (A.length + w) := by
  rw [← List.length_append (as := A) (bs := B), slopeHeight_append_right, List.length_append,
    slopeHeight_append_right, hB0, add_zero, slopeHeight_append_right]

private lemma isFirstMax_remove_segment {m r L L1 : ℕ} {A B C : List Bool} {t0 : ℕ}
    (hL : (A ++ B ++ C).length = L) (hL1 : (A ++ C).length = L1) (hAlen : A.length = t0)
    (ht0_ltL : t0 < L) (ht0_ltL1 : t0 < L1) (hB0 : slopeHeight m r B B.length = 0)
    (hmax : IsFirstMax (fun u : Fin L ↦ slopeHeight m r (A ++ B ++ C) u.val) ⟨t0, ht0_ltL⟩) :
    IsFirstMax (fun u : Fin L1 ↦ slopeHeight m r (A ++ C) u.val) ⟨t0, ht0_ltL1⟩ := by
  refine ⟨fun u hu ↦ ?_, fun u ↦ ?_⟩
  · dsimp only; have hult : u.val < t0 := Fin.lt_def.mp hu
    rw [← slopeHeight_splice_le m r (B := B) (u := u.val) (by omega),
      ← slopeHeight_splice_le m r (B := B) (u := t0) hAlen.ge]
    exact hmax.1 ⟨u.val, by omega⟩ (Fin.lt_def.mpr hult)
  · dsimp only; rw [← slopeHeight_splice_le m r (B := B) (u := t0) hAlen.ge]
    by_cases hule : u.val ≤ t0
    · rw [← slopeHeight_splice_le m r (B := B) (u := u.val) (by omega)]
      exact hmax.2 ⟨u.val, by omega⟩
    · rw [show u.val = A.length + (u.val - t0) by omega, ← slopeHeight_splice_ge m r hB0]
      exact hmax.2 ⟨A.length + B.length + (u.val - t0), by
        simp only [List.length_append] at hL hL1; have := u.isLt; omega⟩

private lemma isFirstMax_insert_segment {m r L L1 : ℕ} {A B C : List Bool} {t0 : ℕ}
    (hL : (A ++ B ++ C).length = L) (hL1 : (A ++ C).length = L1) (hAlen : A.length = t0)
    (ht0_ltL1 : t0 < L1) (ht0_ltL : t0 < L) (hB0 : slopeHeight m r B B.length = 0)
    (hB_le : ∀ v ≤ B.length, slopeHeight m r B v ≤ 0)
    (hmax : IsFirstMax (fun u : Fin L1 ↦ slopeHeight m r (A ++ C) u.val) ⟨t0, ht0_ltL1⟩) :
    IsFirstMax (fun u : Fin L ↦ slopeHeight m r (A ++ B ++ C) u.val) ⟨t0, ht0_ltL⟩ ∧
      slopeHeight m r (A ++ B ++ C) (t0 + B.length) = slopeHeight m r (A ++ B ++ C) t0 := by
  have hmid : slopeHeight m r (A ++ B ++ C) (t0 + B.length) = slopeHeight m r (A ++ B ++ C) t0 := by
    rw [← hAlen, ← add_zero (A.length + B.length), slopeHeight_splice_ge m r hB0 0,
      add_zero, slopeHeight_splice_le m r le_rfl]
  refine ⟨⟨fun u hu ↦ ?_, fun u ↦ ?_⟩, hmid⟩
  · dsimp only; have hult : u.val < t0 := Fin.lt_def.mp hu
    rw [slopeHeight_splice_le m r (u := u.val) (by omega),
      slopeHeight_splice_le m r (u := t0) hAlen.ge]
    exact hmax.1 ⟨u.val, by omega⟩ (Fin.lt_def.mpr hult)
  · dsimp only; rw [slopeHeight_splice_le m r (u := t0) hAlen.ge]
    by_cases hu1 : u.val ≤ t0
    · rw [slopeHeight_splice_le m r (u := u.val) (by omega)]; exact hmax.2 ⟨u.val, by omega⟩
    · by_cases hu2 : u.val ≤ t0 + B.length
      · rw [slopeHeight_append_left m r (A ++ B) C (by rw [List.length_append, hAlen]; exact hu2),
          show u.val = A.length + (u.val - t0) by omega, slopeHeight_append_right, hAlen,
          slopeHeight_append_left m r A C hAlen.ge]
        linarith [hB_le (u.val - t0) (by omega)]
      · rw [show u.val = A.length + B.length + (u.val - (t0 + B.length)) by omega,
          slopeHeight_splice_ge m r hB0]
        exact hmax.2 ⟨A.length + (u.val - (t0 + B.length)), by
          simp only [List.length_append] at hL hL1; have := u.isLt; omega⟩

private lemma maxMarked_insert_props {m r n i : ℕ} (hm : 0 < m) (hr : 0 < r)
    (hi : i ∈ Finset.Icc 1 n)
    (Q1 : PaperLib.CylindricPartition.LatticePath (0, 0) (((m * i : ℕ) : ℤ), ((r * i : ℕ) : ℤ)))
    (P2 : RationalDyckPath m r (n - i)) :
    let hL1 : 0 < i * (m + r) := Nat.mul_pos (Finset.mem_Icc.mp hi).1 (by omega)
    let t0 := firstMaxIdx hL1 (fun u : Fin (i * (m + r)) ↦ slopeHeight m r Q1.steps u.val)
    let s := Q1.steps.take t0.val ++ P2.1.steps ++ Q1.steps.drop t0.val
    s.count false = m * n ∧ s.count true = r * n ∧
      t0.val + (n - i) * (m + r) < n * (m + r) ∧
      IsFirstMax (fun u : Fin (n * (m + r)) ↦ slopeHeight m r s u.val)
        ⟨t0.val, by have := (Finset.mem_Icc.mp hi).2; have := t0.isLt; nlinarith⟩ ∧
      slopeHeight m r s (t0.val + (n - i) * (m + r)) = slopeHeight m r s t0.val := by
  have hi1 : 1 ≤ i := (Finset.mem_Icc.mp hi).1; have hin : i ≤ n := (Finset.mem_Icc.mp hi).2
  have hL1 : 0 < i * (m + r) := Nat.mul_pos hi1 (by omega)
  let t0 := firstMaxIdx hL1 (fun u : Fin (i * (m + r)) ↦ slopeHeight m r Q1.steps u.val)
  let A := Q1.steps.take t0.val; let B := P2.1.steps; let C := Q1.steps.drop t0.val
  have hQ1len := latticePath_mul_length m r i Q1
  have hP2len := latticePath_mul_length m r (n - i) P2.1
  have hAlen : A.length = t0.val := List.length_take_of_le (by omega)
  have hAC : A ++ C = Q1.steps := List.take_append_drop t0.val Q1.steps
  have hL_eq : i * (m + r) + (n - i) * (m + r) = n * (m + r) := by
    rw [← Nat.add_mul, Nat.add_sub_of_le hin]
  have hcnt (b : Bool) : (A ++ B ++ C).count b = Q1.steps.count b + B.count b := by
    have : A.count b + C.count b = Q1.steps.count b := by rw [← List.count_append, hAC]
    simp only [List.count_append]; omega
  have hcf : (A ++ B ++ C).count false = m * n := by
    rw [hcnt, lp_count_false, lp_count_false, ← Nat.mul_add, Nat.add_sub_of_le hin]
  have hct : (A ++ B ++ C).count true = r * n := by
    rw [hcnt, lp_count_true, lp_count_true, ← Nat.mul_add, Nat.add_sub_of_le hin]
  have hQlen : (A ++ B ++ C).length = n * (m + r) := by
    rw [← PaperLib.CylindricPartition.count_false_add_count_true, hcf, hct]; ring
  have hmax1 : IsFirstMax (fun u : Fin (i * (m + r)) ↦ slopeHeight m r (A ++ C) u.val) t0 := by
    simpa [hAC] using isFirstMax_firstMaxIdx hL1
      (fun u : Fin (i * (m + r)) ↦ slopeHeight m r Q1.steps u.val)
  have hins := isFirstMax_insert_segment hQlen (by rw [hAC, hQ1len]) hAlen t0.isLt (by omega)
    (slopeHeight_end_eq_zero m r (n - i) P2.1)
    ((staysBelowSlope_iff_slopeHeight m r P2.1).mp P2.2) hmax1
  exact ⟨hcf, hct, by omega, hins.1, by simpa [B, hP2len] using hins.2⟩

private lemma sigma_pair_ext {m r n : ℕ} {i₁ i₂ : Finset.Icc 1 n}
    {Q₁ : PaperLib.CylindricPartition.LatticePath (0, 0) (((m * i₁.1 : ℕ) : ℤ),
      ((r * i₁.1 : ℕ) : ℤ))}
    {Q₂ : PaperLib.CylindricPartition.LatticePath (0, 0) (((m * i₂.1 : ℕ) : ℤ),
      ((r * i₂.1 : ℕ) : ℤ))}
    {P₁ : RationalDyckPath m r (n - i₁.1)} {P₂ : RationalDyckPath m r (n - i₂.1)}
    (hi : i₁.1 = i₂.1) (hQ : Q₁.steps = Q₂.steps) (hP : P₁.1.steps = P₂.1.steps) :
    (⟨i₁, (Q₁, P₁)⟩ : Σ i : Finset.Icc 1 n,
      PaperLib.CylindricPartition.LatticePath (0, 0) (((m * i.1 : ℕ) : ℤ), ((r * i.1 : ℕ) : ℤ)) ×
        RationalDyckPath m r (n - i.1)) = ⟨i₂, (Q₂, P₂)⟩ := by
  have hi' : i₁ = i₂ := Subtype.ext hi; subst hi'
  exact congrArg (Sigma.mk i₁) (Prod.ext (PaperLib.CylindricPartition.LatticePath.ext hQ)
    (Subtype.ext (PaperLib.CylindricPartition.LatticePath.ext hP)))

/-- Decomposition bijection for coprime `(m, r)`: cutting a max-marked path `(Q, t*)` between its
first maximizer `t₀` and `t*` extracts a size-`(n - i)` rational Dyck path `P₂` and an
unrestricted lattice path `Q₁` of size `i ∈ {1, ..., n}` with the same first maximizer `t₀`. -/
private def maxMarkedEquivSigma {m r n : ℕ} (hm : 0 < m) (hr : 0 < r) (hcop : Nat.Coprime m r)
    (hn : 1 ≤ n) :
    MaxMarkedPath m r n ≃
      Σ i : Finset.Icc 1 n,
        PaperLib.CylindricPartition.LatticePath (0, 0) (((m * i.1 : ℕ) : ℤ), ((r * i.1 : ℕ) : ℤ)) ×
          RationalDyckPath m r (n - i.1) where
  toFun := fun ⟨⟨Q, tStar⟩, ht⟩ ↦
    have hL : 0 < n * (m + r) := Nat.mul_pos (by omega) (by omega)
    have hQlen := latticePath_mul_length m r n Q
    let t0 := firstMaxIdx hL (fun u : Fin (n * (m + r)) ↦ slopeHeight m r Q.steps u.val)
    let A := Q.steps.take t0.val; let B := (Q.steps.drop t0.val).take (tStar.val - t0.val)
    let C := Q.steps.drop tStar.val
    have hcut := maxMarked_cut_props hm hcop hL Q tStar ht
    let k := B.count false / m; let i := n - k
    have ht0_le : t0.val ≤ tStar.val := hcut.1; have hk_lt : k < n := hcut.2.2.2.2.2
    have hB_cf : B.count false = m * k := hcut.2.2.1
    have hB_ct : B.count true = r * k := hcut.2.2.2.1
    have hi : i ∈ Finset.Icc 1 n := Finset.mem_Icc.mpr ⟨by omega, Nat.sub_le n k⟩
    have hni : n - i = k := Nat.sub_sub_self hk_lt.le
    have hAB : A ++ B = Q.steps.take tStar.val := by
      dsimp only [A, B]; rw [← List.take_add, Nat.add_sub_cancel' ht0_le]
    have hABC : A ++ B ++ C = Q.steps := by rw [hAB]; exact List.take_append_drop tStar.val Q.steps
    have hcnt (b : Bool) : (A ++ C).count b + B.count b = Q.steps.count b := by
      have := congrArg (List.count b) hABC; simp only [List.count_append] at this ⊢; omega
    let Q1 := mkPath (X := m * i) (Y := r * i) (A ++ C)
      (by have := hcnt false; rw [hB_cf, lp_count_false] at this
          have : m * i + m * k = m * n := by rw [← Nat.mul_add, Nat.sub_add_cancel hk_lt.le]
          omega)
      (by have := hcnt true; rw [hB_ct, lp_count_true] at this
          have : r * i + r * k = r * n := by rw [← Nat.mul_add, Nat.sub_add_cancel hk_lt.le]
          omega)
    let P2raw := mkPath (X := m * (n - i)) (Y := r * (n - i)) B
      (by rw [hni]; exact hB_cf) (by rw [hni]; exact hB_ct)
    have hP2 : P2raw.StaysBelowSlope m r := by
      rw [staysBelowSlope_iff_slopeHeight]; intro u hu
      dsimp only [P2raw, mkPath] at hu ⊢
      have hAlen : A.length = t0.val := List.length_take_of_le (by omega)
      have hBlen : B.length = tStar.val - t0.val := by
        rw [List.length_take, List.length_drop, hQlen]; omega
      have h1 := slopeHeight_append_right m r A B u
      rw [hAB, hAlen, slopeHeight_take m r Q.steps (show t0.val + u ≤ tStar.val by omega),
        slopeHeight_take m r Q.steps le_rfl] at h1
      have hmax := (isFirstMax_firstMaxIdx hL
        (fun v : Fin (n * (m + r)) ↦ slopeHeight m r Q.steps v.val)).2 ⟨t0.val + u, by omega⟩
      dsimp only at hmax; linarith
    ⟨⟨i, hi⟩, (Q1, ⟨P2raw, hP2⟩)⟩
  invFun := fun ⟨⟨i, hi⟩, ⟨Q1, P2⟩⟩ ↦
    have hL1 : 0 < i * (m + r) := Nat.mul_pos (Finset.mem_Icc.mp hi).1 (by omega)
    let t0 := firstMaxIdx hL1 (fun u : Fin (i * (m + r)) ↦ slopeHeight m r Q1.steps u.val)
    have ⟨hcf, hct, ht_lt, hmax, heq⟩ := maxMarked_insert_props hm hr hi Q1 P2
    ⟨(mkPath (Q1.steps.take t0.val ++ P2.1.steps ++ Q1.steps.drop t0.val) hcf hct,
      ⟨t0.val + (n - i) * (m + r), ht_lt⟩), fun u ↦ by
        dsimp only [mkPath]; exact (hmax.2 u).trans_eq heq.symm⟩
  left_inv := by
    rintro ⟨⟨Q, tStar⟩, ht⟩
    have hL : 0 < n * (m + r) := Nat.mul_pos (by omega) (by omega)
    have hQlen := latticePath_mul_length m r n Q
    let t0 := firstMaxIdx hL (fun u : Fin (n * (m + r)) ↦ slopeHeight m r Q.steps u.val)
    let A := Q.steps.take t0.val; let B := (Q.steps.drop t0.val).take (tStar.val - t0.val)
    let C := Q.steps.drop tStar.val
    have hcut := maxMarked_cut_props hm hcop hL Q tStar ht
    set k := B.count false / m; set i := n - k
    have ht0_le : t0.val ≤ tStar.val := hcut.1
    have hB0 : slopeHeight m r B B.length = 0 := hcut.2.1
    have hB_len_k : B.length = k * (m + r) := hcut.2.2.2.2.1; have hk_lt : k < n := hcut.2.2.2.2.2
    have hL1 : 0 < i * (m + r) := Nat.mul_pos (by omega) (by omega)
    have hAlen : A.length = t0.val := List.length_take_of_le (by omega)
    have hBlen : B.length = tStar.val - t0.val := by
      rw [List.length_take, List.length_drop, hQlen]; omega
    have hABC : A ++ B ++ C = Q.steps := by
      rw [show A ++ B = Q.steps.take tStar.val by
        dsimp only [A, B]; rw [← List.take_add, Nat.add_sub_cancel' ht0_le]]
      exact List.take_append_drop tStar.val Q.steps
    have hL1_eq : i * (m + r) + k * (m + r) = n * (m + r) := by
      rw [← Nat.add_mul, Nat.sub_add_cancel hk_lt.le]
    have hAClen : (A ++ C).length = i * (m + r) := by
      have h1 := congrArg List.length hABC; simp only [List.length_append] at h1 ⊢; omega
    have ht0_lt1 : t0.val < i * (m + r) := by have := tStar.isLt; omega
    have ht0_eq : firstMaxIdx hL1 (fun u : Fin (i * (m + r)) ↦ slopeHeight m r (A ++ C) u.val) =
        ⟨t0.val, ht0_lt1⟩ := (eq_firstMaxIdx_of_isFirstMax hL1 (isFirstMax_remove_segment
          (by rw [hABC, hQlen]) hAClen hAlen t0.isLt ht0_lt1 hB0 (by
            simpa [hABC] using isFirstMax_firstMaxIdx hL
              (fun u : Fin (n * (m + r)) ↦ slopeHeight m r Q.steps u.val)))).symm
    refine Subtype.ext (Prod.ext (PaperLib.CylindricPartition.LatticePath.ext ?_) (Fin.ext ?_))
    · dsimp only [mkPath]; rw [ht0_eq]
      change (A ++ C).take t0.val ++ B ++ (A ++ C).drop t0.val = Q.steps
      rw [← hAlen, List.take_left, List.drop_left, hABC]
    · dsimp only [mkPath]; rw [ht0_eq]; dsimp only
      rw [Nat.sub_sub_self hk_lt.le, ← hB_len_k, hBlen, Nat.add_sub_cancel' ht0_le]
  right_inv := by
    rintro ⟨⟨i, hi⟩, ⟨Q1, P2⟩⟩
    have hi1 : 1 ≤ i := (Finset.mem_Icc.mp hi).1; have hin : i ≤ n := (Finset.mem_Icc.mp hi).2
    have hL : 0 < n * (m + r) := Nat.mul_pos (by omega) (by omega)
    have hL1 : 0 < i * (m + r) := Nat.mul_pos hi1 (by omega)
    have hQ1len := latticePath_mul_length m r i Q1
    have hP2len := latticePath_mul_length m r (n - i) P2.1
    let t0 := firstMaxIdx hL1 (fun u : Fin (i * (m + r)) ↦ slopeHeight m r Q1.steps u.val)
    let A := Q1.steps.take t0.val; let B := P2.1.steps; let C := Q1.steps.drop t0.val
    have hAlen : A.length = t0.val := List.length_take_of_le (by omega)
    have hmax := (maxMarked_insert_props hm hr hi Q1 P2).2.2.2.1
    have ht0_eq : firstMaxIdx hL (fun u : Fin (n * (m + r)) ↦ slopeHeight m r (A ++ B ++ C) u.val) =
        ⟨t0.val, by have := t0.isLt; nlinarith⟩ := (eq_firstMaxIdx_of_isFirstMax hL hmax).symm
    have hB_ex : ((A ++ B ++ C).drop t0.val).take (t0.val + (n - i) * (m + r) - t0.val) = B := by
      rw [Nat.add_sub_cancel_left, List.append_assoc, ← hAlen, List.drop_left,
        ← hP2len, List.take_left]
    have hi_eq : n - B.count false / m = i := by
      have hcf : B.count false = m * (n - i) := lp_count_false P2.1
      rw [hcf, Nat.mul_div_cancel_left _ hm]; omega
    exact sigma_pair_ext
      (by dsimp only [mkPath]; rw [ht0_eq]; dsimp only; rw [hB_ex, hi_eq])
      (by dsimp only [mkPath]; rw [ht0_eq]
          rw [show (A ++ B ++ C).take t0.val = A by rw [List.append_assoc, ← hAlen, List.take_left],
            show (A ++ B ++ C).drop (t0.val + (n - i) * (m + r)) = C by
              rw [show t0.val + (n - i) * (m + r) = (A ++ B).length by
                rw [List.length_append, hAlen, hP2len], List.drop_left]]
          exact List.take_append_drop t0.val Q1.steps)
      (by dsimp only [mkPath]; rw [ht0_eq]; exact hB_ex)

/-- **Bizley's cyclic-maxima recurrence** for coprime rational-slope Dyck paths: for `m > 0`,
`r > 0`, `Nat.Coprime m r`, and `1 ≤ n`, `n * (m + r) * |RationalDyckPath m r n|` equals
`∑_{i=1}^n ((i * (m + r)).choose (i * m)) * |RationalDyckPath m r (n - i)|`. -/
theorem mul_card_rationalDyckPath_eq_sum {m r : ℕ} (hm : 0 < m) (hr : 0 < r)
    (hcop : Nat.Coprime m r) {n : ℕ} (hn : 1 ≤ n) :
    n * (m + r) * Fintype.card (RationalDyckPath m r n) =
      ∑ i ∈ Finset.Icc 1 n,
        (i * (m + r)).choose (i * m) * Fintype.card (RationalDyckPath m r (n - i)) := by
  have hL : 0 < n * (m + r) := Nat.mul_pos (by omega) (by omega)
  have hcard := Fintype.card_congr
    ((rationalDyckProdEquivMaxMarked hL).trans (maxMarkedEquivSigma hm hr hcop hn))
  rw [Fintype.card_prod, Fintype.card_fin, mul_comm, Fintype.card_sigma] at hcard
  rw [hcard, Finset.univ_eq_attach, Finset.sum_attach (Finset.Icc 1 n)
    (fun i ↦ Fintype.card (PaperLib.CylindricPartition.LatticePath (0, 0)
      (((m * i : ℕ) : ℤ), ((r * i : ℕ) : ℤ)) × RationalDyckPath m r (n - i)))]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Fintype.card_prod, card_latticePath_zero, show m * i + r * i = i * (m + r) by ring,
    mul_comm m i]

/-- **Bizley's (1954) Formula** for coprime rational-slope Dyck paths: for `m > 0`, `r > 0`,
`Nat.Coprime m r`, and every `n : ℕ`, the number of rational-slope Dyck paths from `(0, 0)` to
`(m * n, r * n)` equals `bizleySum m r n`. -/
theorem card_rationalDyckPath_eq_bizleySum {m r : ℕ} (hm : 0 < m) (hr : 0 < r)
    (hcop : Nat.Coprime m r) (n : ℕ) :
    (Fintype.card (RationalDyckPath m r n) : ℚ) = bizleySum m r n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · rw [card_rationalDyckPath_zero, bizleySum_zero, Nat.cast_one]
    · have hrecQ : (n : ℚ) * ((m + r : ℕ) : ℚ) * (Fintype.card (RationalDyckPath m r n) : ℚ) =
          ∑ i ∈ Finset.Icc 1 n, ((i * (m + r)).choose (i * m) : ℚ) *
            (Fintype.card (RationalDyckPath m r (n - i)) : ℚ) := by
        exact_mod_cast mul_card_rationalDyckPath_eq_sum hm hr hcop hn
      have hmr_ne : ((m + r : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      apply mul_left_cancel₀ (Nat.cast_ne_zero.mpr hn.ne')
      apply mul_left_cancel₀ hmr_ne
      rw [show ((m + r : ℕ) : ℚ) * ((n : ℚ) * (Fintype.card (RationalDyckPath m r n) : ℚ)) =
        (n : ℚ) * ((m + r : ℕ) : ℚ) * (Fintype.card (RationalDyckPath m r n) : ℚ) by ring,
        hrecQ, mul_bizleySum_eq_sum m r n, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      rcases Finset.mem_Icc.mp hi with ⟨hi1, hin⟩
      rw [ih (n - i) (by omega), bizleyTerm_def', Nat.cast_mul i (m + r)]
      have hi_ne : (i : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      field_simp [hi_ne, hmr_ne]

end BizleyFormula

/-! ### Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- Concrete coprime rational-slope witness: there are exactly `23` rational-slope Dyck paths of
slope `3 / 2` and size `2` (from `(0, 0)` to `(4, 6)`). -/
theorem card_rationalDyckPath_two_three_two :
    Fintype.card (RationalDyckPath 2 3 2) = 23 := by
  have h0 : Fintype.card (RationalDyckPath 2 3 0) = 1 := card_rationalDyckPath_zero 2 3
  have h1_rec := mul_card_rationalDyckPath_eq_sum (by decide : 0 < 2) (by decide : 0 < 3)
    (by decide : Nat.Coprime 2 3) (n := 1) le_rfl
  simp only [Finset.Icc_self, Finset.sum_singleton, Nat.sub_self, h0, mul_one] at h1_rec
  have h1 : Fintype.card (RationalDyckPath 2 3 1) = 2 := by norm_num [Nat.choose] at h1_rec; omega
  have h2_rec := mul_card_rationalDyckPath_eq_sum (by decide : 0 < 2) (by decide : 0 < 3)
    (by decide : Nat.Coprime 2 3) (n := 2) (by decide)
  rw [show Finset.Icc 1 2 = {1, 2} by decide, Finset.sum_pair (by decide : (1 : ℕ) ≠ 2)] at h2_rec
  simp only [show 2 - 1 = 1 by rfl, Nat.sub_self, h1, h0,
    show (1 * (2 + 3)).choose (1 * 2) = 10 by decide,
    show (2 * (2 + 3)).choose (2 * 2) = 210 by decide] at h2_rec
  omega

/-- Sharpness of the coprimality hypothesis in Bizley's formula: for `m = 2`, `r = 2`, `n = 1`,
`bizleySum 2 2 1 = 3 / 2 ≠ 2 = Fintype.card (RationalDyckPath 2 2 1)`. -/
theorem exists_not_coprime_bizleySum_ne_card :
    ∃ m r n : ℕ, 0 < m ∧ 0 < r ∧ 1 ≤ n ∧ ¬ Nat.Coprime m r ∧
      bizleySum m r n ≠ (Fintype.card (RationalDyckPath m r n) : ℚ) := by
  refine ⟨2, 2, 1, by decide, by decide, le_rfl, by decide, ?_⟩
  have hdet := card_rationalDyckPath_eq_det_krewerasMatrix (by decide : 0 < 2) 2 1
  have hval : (krewerasMatrix (fun t : Fin (2 * 1) ↦ ((2 * t.val / 2 : ℕ) : ℤ)) 0).det = 2 := by
    rw [Matrix.det_fin_two]; simp [krewerasMatrix_apply, Int.posChoose_def]
  rw [show Fintype.card (RationalDyckPath 2 2 1) = 2 by omega, bizleySum_one, bizleyTerm_def',
    show Nat.choose (1 * (2 + 2)) (1 * 2) = 6 by decide]
  norm_num

end Witnesses

end Combinatorics
