module

public import PaperLib.NumberTheory.ClassFieldHecke.ExtremalSeries
public import PaperLib.NumberTheory.ClassFieldHecke.WeakJacobiStructure

import Mathlib.NumberTheory.ModularForms.EisensteinSeries.QExpansion
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Explicit Extremal Elliptic Genus Witnesses for the GGKMO Indices

Relocates `TauCeti.HasExtremalEllipticGenus` together with its `m = 0` base and sharpness results,
and constructs explicit rational linear combinations in the Eichler–Zagier basis
$E_4^a E_6^b \varphi_{-2, 1}^j \varphi_{0, 1}^{m - j}$ establishing the reverse direction of the
GGKMO classification: for every $m \in \{1, 2, 3, 4, 5, 7, 8, 11, 13\}$, there exists a weight-`0`,
index-`m` weak Jacobi form whose polar Fourier coefficients match `superVirasoroVacuumCoeff m n l`.

## Main declarations

- `TauCeti.HasExtremalEllipticGenus`, `TauCeti.hasExtremalEllipticGenus_iff`
- `TauCeti.hasExtremalEllipticGenus_zero`, `TauCeti.not_hasExtremalEllipticGenus_zero_iff_mem_ggkmo`
- `TauCeti.hasExtremalEllipticGenus_of_mem_ggkmo`
-/

@[expose] public section

open Complex Filter Finset Topology
open UpperHalfPlane hiding I
open scoped BigOperators MatrixGroups ModularForm Real

local notation "𝕢" => Function.Periodic.qParam

namespace TauCeti

/-! ### 1. Extremal Elliptic Genus Definition and $m = 0$ Base Case -/

/-- Existence of an extremal $\mathcal{N} = (2, 2)$ elliptic genus at index $m$ ($c = 6m$). -/
def HasExtremalEllipticGenus (m : ℕ) : Prop :=
  ∃ (φ : ℍ → ℂ → ℂ) (c : ℕ → ℤ → ℂ),
    IsWeakJacobiFormZero m φ ∧ IsWeakJacobiExpansion φ c ∧
      ∀ (n : ℕ) (l : ℤ), -(m : ℤ) ≤ l → l ≤ -1 → 4 * (m : ℤ) * (n : ℤ) - l ^ 2 < 0 →
        c n l = (superVirasoroVacuumCoeff m n l : ℂ)

@[simp, grind =] theorem hasExtremalEllipticGenus_iff (m : ℕ) :
    HasExtremalEllipticGenus m ↔ ∃ (φ : ℍ → ℂ → ℂ) (c : ℕ → ℤ → ℂ),
      IsWeakJacobiFormZero m φ ∧ IsWeakJacobiExpansion φ c ∧
        ∀ (n : ℕ) (l : ℤ), -(m : ℤ) ≤ l → l ≤ -1 → 4 * (m : ℤ) * (n : ℤ) - l ^ 2 < 0 →
          c n l = (superVirasoroVacuumCoeff m n l : ℂ) := Iff.rfl

/-- Base case (under standard Lean axioms): $1 \in J_{0,0}^{\mathrm{wk}}$ gives
`HasExtremalEllipticGenus 0`. -/
theorem hasExtremalEllipticGenus_zero : HasExtremalEllipticGenus 0 :=
  ⟨fun _ _ ↦ 1, fun n l ↦ if n = 0 ∧ l = 0 then 1 else 0,
    isWeakJacobiFormZero_const_zero_index 1, isWeakJacobiExpansion_const 1,
    fun _ _ hl0 hl1 _ ↦ by omega⟩

/-- Sharpness (under standard Lean axioms) at $m = 0$: `HasExtremalEllipticGenus 0` holds while
$0 \notin \mathrm{ggkmoExtremalIndices}$, so $1 \le m$ cannot be dropped. -/
theorem not_hasExtremalEllipticGenus_zero_iff_mem_ggkmo :
    ¬ (HasExtremalEllipticGenus 0 ↔ 0 ∈ ggkmoExtremalIndices) := fun h ↦
  absurd (h.mp hasExtremalEllipticGenus_zero) (by decide)

/-! ### 2. Small Vacuum and Eisenstein Coefficients ($n \le 3$) -/

section SmallCoefficients

private def svVacSmall (n : ℕ) (d : ℤ) : ℤ :=
  match n with
  | 0 => if d = 0 then 1 else 0
  | 1 => if d = 0 then 1 else if d = 1 then -1 else 0
  | 2 => if d = -1 then -1 else if d = 0 then 3 else if d = 1 then -2 else 0
  | 3 => if d = -1 then -2 else if d = 0 then 6 else if d = 1 then -5 else
      if d = 2 then 1 else 0
  | _ => 0

private lemma card_partition_small :
    Nat.card (Nat.Partition 0) = 1 ∧ Nat.card (Nat.Partition 1) = 1 ∧
    Nat.card (Nat.Partition 2) = 2 ∧ Nat.card (Nat.Partition 3) = 3 := by
  have h0 : Nat.card (Nat.Partition 0) = 1 := by simp
  have h1 : Nat.card (Nat.Partition 1) = 1 := by simp
  have hf0 : Fintype.card (Nat.Partition 0) = 1 := by simp
  have hf1 : Fintype.card (Nat.Partition 1) = 1 := by simp
  have hp_neg1 : pentagonal (-1) = 2 := by simp [pentagonal_def]
  have hp_one : pentagonal 1 = 1 := by simp [pentagonal_def]
  have hf2 : Fintype.card (Nat.Partition 2) = 2 := by
    have h := Nat.Partition.card_partition_eq_sum_pentagonal (n := 2) (by decide)
    have hset : (Finset.Icc (-2 : ℤ) 2).filter (fun k ↦ k ≠ 0 ∧ pentagonal k ≤ 2) = {-1, 1} := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · intro ⟨⟨h1, h2⟩, hne, hle⟩
        interval_cases k <;> simp_all [pentagonal_def]
      · rintro (rfl | rfl) <;> simp [pentagonal_def]
    simp only [Nat.cast_ofNat] at h
    rw [hset, Finset.sum_pair (by decide : (-1 : ℤ) ≠ 1), hp_neg1, hp_one] at h
    simp only [Nat.sub_self, show 2 - 1 = 1 by decide, hf0, hf1] at h
    have he1 : (Int.negOnePow (-1 - 1) : ℤ) = 1 := by decide
    have he2 : (Int.negOnePow (1 - 1) : ℤ) = 1 := by decide
    rw [he1, he2] at h
    omega
  have hf3 : Fintype.card (Nat.Partition 3) = 3 := by
    have h := Nat.Partition.card_partition_eq_sum_pentagonal (n := 3) (by decide)
    have hset : (Finset.Icc (-3 : ℤ) 3).filter (fun k ↦ k ≠ 0 ∧ pentagonal k ≤ 3) = {-1, 1} := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · intro ⟨⟨h1, h2⟩, hne, hle⟩
        interval_cases k <;> simp_all [pentagonal_def]
      · rintro (rfl | rfl) <;> simp [pentagonal_def]
    simp only [Nat.cast_ofNat] at h
    rw [hset, Finset.sum_pair (by decide : (-1 : ℤ) ≠ 1), hp_neg1, hp_one] at h
    simp only [show 3 - 2 = 1 by decide, show 3 - 1 = 2 by decide, hf1, hf2] at h
    have he1 : (Int.negOnePow (-1 - 1) : ℤ) = 1 := by decide
    have he2 : (Int.negOnePow (1 - 1) : ℤ) = 1 := by decide
    rw [he1, he2] at h
    omega
  exact ⟨h0, h1, by rw [Nat.card_eq_fintype_card, hf2], by rw [Nat.card_eq_fintype_card, hf3]⟩

private lemma superVirasoroVacuumCoeff_small {n : ℕ} (hn : n ≤ 3) (d : ℤ) :
    superVirasoroVacuumCoeff 0 n d = svVacSmall n d := by
  by_cases hd : 3 < d.natAbs
  · rw [superVirasoroVacuumCoeff_eq_zero_of_lt_natAbs (by simp; omega)]
    interval_cases n <;> simp only [svVacSmall] <;> split_ifs <;> first | rfl | omega
  · have hrange : d ∈ Finset.Icc (-3 : ℤ) 3 := Finset.mem_Icc.mpr (by omega)
    obtain ⟨p0, p1, p2, p3⟩ := card_partition_small
    rw [superVirasoroVacuumCoeff_def]
    interval_cases n <;>
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
        Nat.sub_zero, Nat.sub_self, show 3 - 1 = 2 by decide, show 3 - 2 = 1 by decide,
        p0, p1, p2, p3, Nat.cast_zero, add_zero, Nat.cast_one, Nat.cast_ofNat] <;>
      (fin_cases hrange <;> decide)

private lemma bernoulli_four_six : bernoulli 4 = -1 / 30 ∧ bernoulli 6 = 1 / 42 := by
  have hb0 : bernoulli 0 = 1 := bernoulli_zero
  have hb1 : bernoulli 1 = -1 / 2 := bernoulli_one
  have hb2 : bernoulli 2 = 1 / 6 := by rw [bernoulli_two]; norm_num
  have hb3 : bernoulli 3 = 0 := bernoulli_eq_zero_of_odd (by decide) (by decide)
  have hb5 : bernoulli 5 = 0 := bernoulli_eq_zero_of_odd (by decide) (by decide)
  have h4 : bernoulli 4 = -1 / 30 := by
    have hs := sum_bernoulli 5
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      hb0, hb1, hb2, hb3] at hs
    norm_num [Nat.choose] at hs
    linarith
  have h6 : bernoulli 6 = 1 / 42 := by
    have hs := sum_bernoulli 7
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      hb0, hb1, hb2, hb3, h4, hb5] at hs
    norm_num [Nat.choose] at hs
    linarith
  exact ⟨h4, h6⟩

private lemma E4_qExpansion_coeffs :
    (qExpansion 1 ModularForm.E₄).coeff 0 = 1 ∧
    (qExpansion 1 ModularForm.E₄).coeff 1 = 240 ∧
    (qExpansion 1 ModularForm.E₄).coeff 2 = 2160 ∧
    (qExpansion 1 ModularForm.E₄).coeff 3 = 6720 := by
  have hb4 : (bernoulli 4 : ℂ) = -1 / 30 := by
    rw [bernoulli_four_six.1]; push_cast; ring
  have hgen : ∀ m : ℕ, (qExpansion 1 ModularForm.E₄).coeff m =
      if m = 0 then 1 else 240 * (ArithmeticFunction.sigma 3 m : ℂ) := fun m ↦ by
    have h := EisensteinSeries.E_qExpansion_coeff (k := 4) (by simp) (by decide) m
    rw [hb4] at h
    change (qExpansion 1 (ModularForm.E (by simp : 3 ≤ 4))).coeff m = _
    rw [h]
    split_ifs <;> [rfl; (push_cast; ring)]
  have hs1 : ArithmeticFunction.sigma 3 1 = 1 := by decide
  have hs2 : ArithmeticFunction.sigma 3 2 = 9 := by decide
  have hs3 : ArithmeticFunction.sigma 3 3 = 28 := by decide
  refine ⟨by rw [hgen 0]; simp, ?_, ?_, ?_⟩
  · rw [hgen 1]; simp [hs1]
  · rw [hgen 2]; simp [hs2]; norm_num
  · rw [hgen 3]; simp [hs3]; norm_num

private lemma E6_qExpansion_coeffs :
    (qExpansion 1 ModularForm.E₆).coeff 0 = 1 ∧
    (qExpansion 1 ModularForm.E₆).coeff 1 = -504 ∧
    (qExpansion 1 ModularForm.E₆).coeff 2 = -16632 ∧
    (qExpansion 1 ModularForm.E₆).coeff 3 = -122976 := by
  have hb6 : (bernoulli 6 : ℂ) = 1 / 42 := by
    rw [bernoulli_four_six.2]; push_cast; ring
  have hgen : ∀ m : ℕ, (qExpansion 1 ModularForm.E₆).coeff m =
      if m = 0 then 1 else -504 * (ArithmeticFunction.sigma 5 m : ℂ) := fun m ↦ by
    have h := EisensteinSeries.E_qExpansion_coeff (k := 6) (by simp) (by decide) m
    rw [hb6] at h
    change (qExpansion 1 (ModularForm.E (by simp : 3 ≤ 6))).coeff m = _
    rw [h]
    split_ifs <;> [rfl; (push_cast; ring)]
  have hs1 : ArithmeticFunction.sigma 5 1 = 1 := by decide
  have hs2 : ArithmeticFunction.sigma 5 2 = 33 := by decide
  have hs3 : ArithmeticFunction.sigma 5 3 = 244 := by decide
  refine ⟨by rw [hgen 0]; simp, ?_, ?_, ?_⟩
  · rw [hgen 1]; simp [hs1]
  · rw [hgen 2]; simp [hs2]; norm_num
  · rw [hgen 3]; simp [hs3]; norm_num

end SmallCoefficients

/-! ### 3. Truncated $q$-Series ($n \le 3$) and Unified-Offset Laurent Arithmetic -/

section TruncatedArithmetic

private abbrev Q4 := ℤ × ℤ × ℤ × ℤ

private def q4Zero : Q4 := (0, 0, 0, 0)

private def q4One : Q4 := (1, 0, 0, 0)

private def q4E4 : Q4 := (1, 240, 2160, 6720)

private def q4E6 : Q4 := (1, -504, -16632, -122976)

private def q4Eval (u : Q4) : ℕ → ℤ
  | 0 => u.1
  | 1 => u.2.1
  | 2 => u.2.2.1
  | 3 => u.2.2.2
  | _ => 0

private def q4Add (a b : Q4) : Q4 :=
  (a.1 + b.1, a.2.1 + b.2.1, a.2.2.1 + b.2.2.1, a.2.2.2 + b.2.2.2)

private def q4Smul (c : ℤ) (a : Q4) : Q4 :=
  (c * a.1, c * a.2.1, c * a.2.2.1, c * a.2.2.2)

private def q4Mul (a b : Q4) : Q4 :=
  (a.1 * b.1,
   a.1 * b.2.1 + a.2.1 * b.1,
   a.1 * b.2.2.1 + a.2.1 * b.2.1 + a.2.2.1 * b.1,
   a.1 * b.2.2.2 + a.2.1 * b.2.2.1 + a.2.2.1 * b.2.1 + a.2.2.2 * b.1)

private def q4Pow (a : Q4) : ℕ → Q4
  | 0 => q4One
  | n + 1 => q4Mul (q4Pow a n) a

private def mkQ4 (w : ℕ) : List (ℤ × ℕ × ℕ) → Q4
  | [] => q4Zero
  | (c, a, b) :: rest =>
      if 4 * a + 6 * b = w then
        q4Add (q4Smul c (q4Mul (q4Pow q4E4 a) (q4Pow q4E6 b))) (mkQ4 w rest)
      else
        mkQ4 w rest

private def listAt : List ℤ → ℕ → ℤ
  | [], _ => 0
  | x :: _, 0 => x
  | _ :: xs, i + 1 => listAt xs i

private def listCoeff (off : ℕ) (xs : List ℤ) (l : ℤ) : ℤ :=
  let idx := l + (off : ℤ)
  if 0 ≤ idx then listAt xs idx.toNat else 0

private def constList (a : ℤ) : List ℤ := if a = 0 then [] else [a]

private lemma listCoeff_const (a : ℤ) (l : ℤ) :
    listCoeff 0 (constList a) l = if l = 0 then a else 0 := by
  simp only [constList, listCoeff, Nat.cast_zero, add_zero]
  by_cases ha : a = 0
  · subst ha; simp only [ite_true, ite_self]; split_ifs <;> rfl
  · simp only [ha, ite_false]
    by_cases hl : l = 0
    · subst hl; simp [listAt]
    · simp only [hl, ite_false]
      split_ifs with h0
      · cases hm : l.toNat with
        | zero => omega
        | succ m => rfl
      · rfl

private lemma listCoeff_cons_zero (off : ℕ) (xs : List ℤ) (l : ℤ) :
    listCoeff (off + 1) (0 :: xs) l = listCoeff off xs l := by
  simp only [listCoeff]
  split_ifs with h1 h2 h2
  · have heq : (l + ((off + 1 : ℕ) : ℤ)).toNat = (l + (off : ℤ)).toNat + 1 := by omega
    rw [heq]; rfl
  · have heq : (l + ((off + 1 : ℕ) : ℤ)).toNat = 0 := by omega
    rw [heq]; rfl
  · omega
  · rfl

private def zipAdd : List ℤ → List ℤ → List ℤ
  | [], ys => ys
  | xs, [] => xs
  | x :: xs, y :: ys => (x + y) :: zipAdd xs ys

private lemma listAt_zipAdd : ∀ (xs ys : List ℤ) (i : ℕ),
    listAt (zipAdd xs ys) i = listAt xs i + listAt ys i
  | [], ys, i => by simp [zipAdd, listAt]
  | x :: xs, [], i => by simp [zipAdd, listAt]
  | x :: xs, y :: ys, 0 => rfl
  | x :: xs, y :: ys, i + 1 => listAt_zipAdd xs ys i

private lemma listCoeff_zipAdd (off : ℕ) (xs ys : List ℤ) (l : ℤ) :
    listCoeff off (zipAdd xs ys) l = listCoeff off xs l + listCoeff off ys l := by
  simp only [listCoeff]
  split_ifs with h0
  · exact listAt_zipAdd xs ys _
  · rfl

private def scaleList (a : ℤ) (xs : List ℤ) : List ℤ :=
  if a = 0 then [] else xs.map (a * ·)

private lemma listAt_map_mul (a : ℤ) : ∀ (xs : List ℤ) (i : ℕ),
    listAt (xs.map (a * ·)) i = a * listAt xs i
  | [], _ => by simp [listAt]
  | _ :: _, 0 => rfl
  | _ :: xs, i + 1 => listAt_map_mul a xs i

private lemma listCoeff_scaleList (off : ℕ) (a : ℤ) (xs : List ℤ) (l : ℤ) :
    listCoeff off (scaleList a xs) l = a * listCoeff off xs l := by
  unfold scaleList
  split_ifs with ha
  · subst ha; simp [listCoeff, listAt]
  · simp only [listCoeff]
    split_ifs with h0
    · exact listAt_map_mul a xs _
    · ring

private def convSym1 (a0 a1 : ℤ) : ℤ → ℤ → List ℤ → List ℤ
  | p2, p1, [] => [a0 * p1 + a1 * p2, a1 * p1]
  | p2, p1, x :: xs => (a1 * x + a0 * p1 + a1 * p2) :: convSym1 a0 a1 p1 x xs

private lemma listAt_convSym1 (a0 a1 : ℤ) : ∀ (xs : List ℤ) (p2 p1 : ℤ) (i : ℕ),
    listAt (convSym1 a0 a1 p2 p1 xs) i =
      a1 * listAt xs i + a0 * listAt (p1 :: xs) i + a1 * listAt (p2 :: p1 :: xs) i
  | [], p2, p1, 0 => by simp [convSym1, listAt]
  | [], p2, p1, 1 => by simp [convSym1, listAt]
  | [], p2, p1, i + 2 => by simp [convSym1, listAt]
  | x :: xs, p2, p1, 0 => rfl
  | x :: xs, p2, p1, i + 1 => listAt_convSym1 a0 a1 xs p1 x i

private lemma listCoeff_convSym1 (off : ℕ) (a0 a1 : ℤ) (xs : List ℤ) (l : ℤ) :
    listCoeff (off + 1) (convSym1 a0 a1 0 0 xs) l =
      a0 * listCoeff off xs l + a1 * listCoeff off xs (l - 1) +
        a1 * listCoeff off xs (l + 1) := by
  have h1 : listCoeff (off + 1) (0 :: xs) (l - 1) = listCoeff off xs (l - 1) :=
    listCoeff_cons_zero off xs (l - 1)
  have h2 : listCoeff (off + 1) (0 :: 0 :: xs) (l - 1) = listCoeff off (0 :: xs) (l - 1) :=
    listCoeff_cons_zero off (0 :: xs) (l - 1)
  conv_lhs => simp only [listCoeff]
  split_ifs with h0
  · rw [listAt_convSym1]
    have e0 : listAt xs (l + ((off + 1 : ℕ) : ℤ)).toNat = listCoeff off xs (l + 1) := by
      simp only [listCoeff]
      rw [ite_eq_left_iff.mpr fun h ↦ absurd (by omega : 0 ≤ l + 1 + (off : ℤ)) h]
      congr 1; omega
    have e1 : listAt (0 :: xs) (l + ((off + 1 : ℕ) : ℤ)).toNat = listCoeff off xs l := by
      have := listCoeff_cons_zero off xs l
      simp only [listCoeff] at this
      rw [ite_eq_left_iff.mpr fun h ↦ absurd h0 h] at this
      exact this
    have e2 : listAt (0 :: 0 :: xs) (l + ((off + 1 : ℕ) : ℤ)).toNat =
        listCoeff off xs (l - 1) := by
      have ha : listCoeff (off + 2) (0 :: 0 :: xs) (l - 1) = listCoeff off xs (l - 1) := by
        rw [listCoeff_cons_zero, listCoeff_cons_zero]
      simp only [listCoeff] at ha
      rw [ite_eq_left_iff.mpr fun h ↦
        absurd (by omega : 0 ≤ l - 1 + ((off + 2 : ℕ) : ℤ)) h] at ha
      rw [show (l + ((off + 1 : ℕ) : ℤ)).toNat = (l - 1 + ((off + 2 : ℕ) : ℤ)).toNat by omega]
      exact ha
    rw [e0, e1, e2]; ring
  · have hm1 : ¬ 0 ≤ l + (off : ℤ) := by omega
    have hm2 : ¬ 0 ≤ l - 1 + (off : ℤ) := by omega
    have hm3 : ¬ 0 ≤ l + 1 + (off : ℤ) := by omega
    simp [listCoeff, hm1, hm2, hm3]

private def convSym3 (a0 a1 a2 a3 : ℤ) : ℤ → ℤ → ℤ → ℤ → ℤ → ℤ → List ℤ → List ℤ
  | p6, p5, p4, p3, p2, p1, [] =>
      [ a2 * p1 + a1 * p2 + a0 * p3 + a1 * p4 + a2 * p5 + a3 * p6,
        a1 * p1 + a0 * p2 + a1 * p3 + a2 * p4 + a3 * p5,
        a0 * p1 + a1 * p2 + a2 * p3 + a3 * p4,
        a1 * p1 + a2 * p2 + a3 * p3,
        a2 * p1 + a3 * p2,
        a3 * p1 ]
  | p6, p5, p4, p3, p2, p1, x :: xs =>
      (a3 * x + a2 * p1 + a1 * p2 + a0 * p3 + a1 * p4 + a2 * p5 + a3 * p6) ::
        convSym3 a0 a1 a2 a3 p5 p4 p3 p2 p1 x xs

private lemma listAt_convSym3 (a0 a1 a2 a3 : ℤ) :
    ∀ (xs : List ℤ) (p6 p5 p4 p3 p2 p1 : ℤ) (i : ℕ),
      listAt (convSym3 a0 a1 a2 a3 p6 p5 p4 p3 p2 p1 xs) i =
        a3 * listAt xs i + a2 * listAt (p1 :: xs) i + a1 * listAt (p2 :: p1 :: xs) i +
        a0 * listAt (p3 :: p2 :: p1 :: xs) i + a1 * listAt (p4 :: p3 :: p2 :: p1 :: xs) i +
        a2 * listAt (p5 :: p4 :: p3 :: p2 :: p1 :: xs) i +
        a3 * listAt (p6 :: p5 :: p4 :: p3 :: p2 :: p1 :: xs) i
  | [], p6, p5, p4, p3, p2, p1, 0 => by simp [convSym3, listAt]
  | [], p6, p5, p4, p3, p2, p1, 1 => by simp [convSym3, listAt]
  | [], p6, p5, p4, p3, p2, p1, 2 => by simp [convSym3, listAt]
  | [], p6, p5, p4, p3, p2, p1, 3 => by simp [convSym3, listAt]
  | [], p6, p5, p4, p3, p2, p1, 4 => by simp [convSym3, listAt]
  | [], p6, p5, p4, p3, p2, p1, 5 => by simp [convSym3, listAt]
  | [], p6, p5, p4, p3, p2, p1, i + 6 => by simp [convSym3, listAt]
  | x :: xs, p6, p5, p4, p3, p2, p1, 0 => rfl
  | x :: xs, p6, p5, p4, p3, p2, p1, i + 1 =>
      listAt_convSym3 a0 a1 a2 a3 xs p5 p4 p3 p2 p1 x i

private lemma listAt_zero_prefix (off k : ℕ) (xs : List ℤ) (l : ℤ) (h : 0 ≤ l + ((off + 3 : ℕ) : ℤ))
    (ys : List ℤ) (hys : ∀ m : ℤ, listCoeff (off + k) ys m = listCoeff off xs m) :
    listAt ys (l + ((off + 3 : ℕ) : ℤ)).toNat = listCoeff off xs (l + 3 - k) := by
  have hm := hys (l + 3 - k)
  simp only [listCoeff] at hm
  rw [ite_eq_left_iff.mpr fun h' ↦
    absurd (by omega : 0 ≤ l + 3 - (k : ℤ) + ((off + k : ℕ) : ℤ)) h'] at hm
  rw [show (l + ((off + 3 : ℕ) : ℤ)).toNat =
    (l + 3 - (k : ℤ) + ((off + k : ℕ) : ℤ)).toNat by omega]
  exact hm

private lemma listCoeff_convSym3 (off : ℕ) (a0 a1 a2 a3 : ℤ) (xs : List ℤ) (l : ℤ) :
    listCoeff (off + 3) (convSym3 a0 a1 a2 a3 0 0 0 0 0 0 xs) l =
      a0 * listCoeff off xs l + a1 * listCoeff off xs (l - 1) + a1 * listCoeff off xs (l + 1) +
      a2 * listCoeff off xs (l - 2) + a2 * listCoeff off xs (l + 2) +
      a3 * listCoeff off xs (l - 3) + a3 * listCoeff off xs (l + 3) := by
  conv_lhs => simp only [listCoeff]
  split_ifs with h0
  · rw [listAt_convSym3]
    have e0 := listAt_zero_prefix off 0 xs l h0 xs (fun _ ↦ rfl)
    have e1 := listAt_zero_prefix off 1 xs l h0 (0 :: xs)
      (fun m ↦ listCoeff_cons_zero off xs m)
    have e2 := listAt_zero_prefix off 2 xs l h0 (0 :: 0 :: xs)
      (fun m ↦ by rw [listCoeff_cons_zero, listCoeff_cons_zero])
    have e3 := listAt_zero_prefix off 3 xs l h0 (0 :: 0 :: 0 :: xs)
      (fun m ↦ by rw [listCoeff_cons_zero, listCoeff_cons_zero, listCoeff_cons_zero])
    have e4 := listAt_zero_prefix off 4 xs l h0 (0 :: 0 :: 0 :: 0 :: xs)
      (fun m ↦ by
        rw [listCoeff_cons_zero, listCoeff_cons_zero, listCoeff_cons_zero, listCoeff_cons_zero])
    have e5 := listAt_zero_prefix off 5 xs l h0 (0 :: 0 :: 0 :: 0 :: 0 :: xs)
      (fun m ↦ by
        rw [listCoeff_cons_zero, listCoeff_cons_zero, listCoeff_cons_zero, listCoeff_cons_zero,
          listCoeff_cons_zero])
    have e6 := listAt_zero_prefix off 6 xs l h0 (0 :: 0 :: 0 :: 0 :: 0 :: 0 :: xs)
      (fun m ↦ by
        rw [listCoeff_cons_zero, listCoeff_cons_zero, listCoeff_cons_zero, listCoeff_cons_zero,
          listCoeff_cons_zero, listCoeff_cons_zero])
    rw [e0, e1, e2, e3, e4, e5, e6]
    simp only [Nat.cast_zero, sub_zero, Nat.cast_one, Nat.cast_ofNat,
      show l + 3 - 1 = l + 2 by ring, show l + 3 - 2 = l + 1 by ring,
      show l + 3 - 3 = l by ring, show l + 3 - 4 = l - 1 by ring,
      show l + 3 - 5 = l - 2 by ring, show l + 3 - 6 = l - 3 by ring]
    ring
  · have h1 : ¬ 0 ≤ l + (off : ℤ) := by omega
    have h2 : ¬ 0 ≤ l - 1 + (off : ℤ) := by omega
    have h3 : ¬ 0 ≤ l + 1 + (off : ℤ) := by omega
    have h4 : ¬ 0 ≤ l - 2 + (off : ℤ) := by omega
    have h5 : ¬ 0 ≤ l + 2 + (off : ℤ) := by omega
    have h6 : ¬ 0 ≤ l - 3 + (off : ℤ) := by omega
    have h7 : ¬ 0 ≤ l + 3 + (off : ℤ) := by omega
    simp [listCoeff, h1, h2, h3, h4, h5, h6, h7]

private structure JSeries4 where
  q0 : List ℤ
  q1 : List ℤ
  q2 : List ℤ
  q3 : List ℤ

private def JSeries4.coeff (off : ℕ) (S : JSeries4) (n : ℕ) (l : ℤ) : ℤ :=
  match n with
  | 0 => listCoeff off S.q0 l
  | 1 => listCoeff off S.q1 l
  | 2 => listCoeff off S.q2 l
  | 3 => listCoeff off S.q3 l
  | _ => 0

private def j4One : JSeries4 :=
  ⟨constList 1, [], [], []⟩

private def j4OfQ4 (u : Q4) : JSeries4 :=
  ⟨constList u.1, constList u.2.1, constList u.2.2.1, constList u.2.2.2⟩

private def j4Add (A B : JSeries4) : JSeries4 :=
  ⟨zipAdd A.q0 B.q0, zipAdd A.q1 B.q1, zipAdd A.q2 B.q2, zipAdd A.q3 B.q3⟩

private def j4MulQ4 (u : Q4) (S : JSeries4) : JSeries4 :=
  ⟨scaleList u.1 S.q0,
   zipAdd (scaleList u.1 S.q1) (scaleList u.2.1 S.q0),
   zipAdd (zipAdd (scaleList u.1 S.q2) (scaleList u.2.1 S.q1)) (scaleList u.2.2.1 S.q0),
   zipAdd (zipAdd (scaleList u.1 S.q3) (scaleList u.2.1 S.q2))
     (zipAdd (scaleList u.2.2.1 S.q1) (scaleList u.2.2.2 S.q0))⟩

private def mulSym1Pad (a0 a1 : ℤ) (xs : List ℤ) : List ℤ :=
  0 :: 0 :: convSym1 a0 a1 0 0 xs

private lemma listCoeff_mulSym1Pad (off : ℕ) (a0 a1 : ℤ) (xs : List ℤ) (l : ℤ) :
    listCoeff (off + 3) (mulSym1Pad a0 a1 xs) l =
      a0 * listCoeff off xs l + a1 * listCoeff off xs (l - 1) +
        a1 * listCoeff off xs (l + 1) := by
  rw [mulSym1Pad, listCoeff_cons_zero, listCoeff_cons_zero, listCoeff_convSym1]

private def j4MulPhiNegTwo (S : JSeries4) : JSeries4 :=
  ⟨mulSym1Pad (-2) 1 S.q0,
   zipAdd (mulSym1Pad (-2) 1 S.q1) (convSym3 (-12) 8 (-2) 0 0 0 0 0 0 0 S.q0),
   zipAdd
     (zipAdd (mulSym1Pad (-2) 1 S.q2) (convSym3 (-12) 8 (-2) 0 0 0 0 0 0 0 S.q1))
     (convSym3 (-56) 39 (-12) 1 0 0 0 0 0 0 S.q0),
   zipAdd
     (zipAdd (mulSym1Pad (-2) 1 S.q3) (convSym3 (-12) 8 (-2) 0 0 0 0 0 0 0 S.q2))
     (zipAdd (convSym3 (-56) 39 (-12) 1 0 0 0 0 0 0 S.q1)
       (convSym3 (-208) 152 (-56) 8 0 0 0 0 0 0 S.q0))⟩

private def j4MulPhiZero (S : JSeries4) : JSeries4 :=
  ⟨mulSym1Pad 10 1 S.q0,
   zipAdd (mulSym1Pad 10 1 S.q1) (convSym3 108 (-64) 10 0 0 0 0 0 0 0 S.q0),
   zipAdd
     (zipAdd (mulSym1Pad 10 1 S.q2) (convSym3 108 (-64) 10 0 0 0 0 0 0 0 S.q1))
     (convSym3 808 (-513) 108 1 0 0 0 0 0 0 S.q0),
   zipAdd
     (zipAdd (mulSym1Pad 10 1 S.q3) (convSym3 108 (-64) 10 0 0 0 0 0 0 0 S.q2))
     (zipAdd (convSym3 808 (-513) 108 1 0 0 0 0 0 0 S.q1)
       (convSym3 4016 (-2752) 808 (-64) 0 0 0 0 0 0 S.q0))⟩

private def evalPair (u : ℕ → Q4) : ℕ → JSeries4 × JSeries4
  | 0 => (j4OfQ4 (u 0), j4One)
  | k + 1 =>
      let prev := evalPair u k
      let p' := j4MulPhiNegTwo prev.2
      (j4Add (j4MulPhiZero prev.1) (j4MulQ4 (u (k + 1)) p'), p')

private def checkWitness (m D : ℕ) (spec : List (List (ℤ × ℕ × ℕ))) : Bool :=
  let S := (evalPair (fun j ↦ mkQ4 (2 * j) (spec.getD j [])) m).1
  (List.range 4).all fun n ↦
    (List.range m).all fun i ↦
      let l : ℤ := -((i + 1 : ℕ) : ℤ)
      if 4 * (m : ℤ) * (n : ℤ) - l ^ 2 < 0 then
        decide (S.coeff (3 * m) n l = (D : ℤ) * svVacSmall n (l + (m : ℤ)))
      else true

end TruncatedArithmetic

/-! ### 4. Soundness of Truncated Evaluation against `HasJacobiSeries` -/

section Soundness

private def MatchesQ4 {k : ℤ} (f : ModularForm 𝒮ℒ k) (u : Q4) : Prop :=
  ∀ n ≤ 3, (qExpansion 1 f).coeff n = (q4Eval u n : ℂ)

private noncomputable def eisMonom (a b : ℕ) :
    ModularForm 𝒮ℒ ((4 * a + 6 * b : ℕ) : ℤ) :=
  ModularForm.mcast (by push_cast; ring)
    ((ModularForm.E₄.pow a).mul (ModularForm.E₆.pow b))

private noncomputable def mkModForm (w : ℕ) : List (ℤ × ℕ × ℕ) → ModularForm 𝒮ℒ (w : ℤ)
  | [] => 0
  | (c, a, b) :: rest =>
      if h : 4 * a + 6 * b = w then
        (c : ℂ) • ModularForm.mcast (by exact_mod_cast h) (eisMonom a b) + mkModForm w rest
      else
        mkModForm w rest

private lemma matchesQ4_mul {k₁ k₂ : ℤ} {f : ModularForm 𝒮ℒ k₁} {g : ModularForm 𝒮ℒ k₂}
    {u v : Q4} (hf : MatchesQ4 f u) (hg : MatchesQ4 g v) :
    MatchesQ4 (f.mul g) (q4Mul u v) := by
  intro n hn
  rw [ModularForm.qExpansion_mul one_pos one_mem_strictPeriods_SL, PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  interval_cases n <;>
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      Nat.sub_zero, Nat.sub_self, show 3 - 1 = 2 by decide, show 3 - 2 = 1 by decide,
      hf 0 (by decide), hf 1 (by decide), hf 2 (by decide), hf 3 (by decide),
      hg 0 (by decide), hg 1 (by decide), hg 2 (by decide), hg 3 (by decide),
      q4Eval, q4Mul] <;>
    push_cast <;> ring

private lemma matchesQ4_pow {k : ℤ} {f : ModularForm 𝒮ℒ k} {u : Q4} (hf : MatchesQ4 f u) :
    ∀ e : ℕ, MatchesQ4 (f.pow e) (q4Pow u e)
  | 0 => by
      intro n hn
      rw [ModularForm.qExpansion_pow one_pos one_mem_strictPeriods_SL, pow_zero]
      interval_cases n <;> simp [q4Pow, q4One, q4Eval]
  | e + 1 => by
      intro n hn
      have ih := matchesQ4_pow hf e
      have hmul := matchesQ4_mul ih hf n hn
      rw [ModularForm.qExpansion_pow one_pos one_mem_strictPeriods_SL, pow_succ,
        ← ModularForm.qExpansion_pow one_pos one_mem_strictPeriods_SL,
        ← ModularForm.qExpansion_mul one_pos one_mem_strictPeriods_SL]
      exact hmul

private lemma matchesQ4_E4 : MatchesQ4 ModularForm.E₄ q4E4 := by
  obtain ⟨h0, h1, h2, h3⟩ := E4_qExpansion_coeffs
  intro n hn; interval_cases n <;> simp [q4E4, q4Eval, h0, h1, h2, h3]

private lemma matchesQ4_E6 : MatchesQ4 ModularForm.E₆ q4E6 := by
  obtain ⟨h0, h1, h2, h3⟩ := E6_qExpansion_coeffs
  intro n hn; interval_cases n <;> simp [q4E6, q4Eval, h0, h1, h2, h3]

private lemma matchesQ4_mkModForm (w : ℕ) :
    ∀ L : List (ℤ × ℕ × ℕ), MatchesQ4 (mkModForm w L) (mkQ4 w L)
  | [] => by
      intro n hn
      simp only [mkModForm, mkQ4, q4Zero, FunLike.coe_zero, UpperHalfPlane.qExpansion_zero,
        map_zero]
      interval_cases n <;> simp [q4Eval]
  | (c, a, b) :: rest => by
      have ih := matchesQ4_mkModForm w rest
      simp only [mkModForm, mkQ4]
      split_ifs with hw
      · intro n hn
        rw [FunLike.coe_add, ModularForm.qExpansion_add one_pos one_mem_strictPeriods_SL,
          FunLike.coe_smul, ModularForm.qExpansion_smul one_pos one_mem_strictPeriods_SL,
          ModularForm.qExpansion_mcast, map_add, map_smul, smul_eq_mul, ih n hn]
        have hm := matchesQ4_mul (matchesQ4_pow matchesQ4_E4 a) (matchesQ4_pow matchesQ4_E6 b) n hn
        have heis : (qExpansion 1 (eisMonom a b)).coeff n =
            (q4Eval (q4Mul (q4Pow q4E4 a) (q4Pow q4E6 b)) n : ℂ) := by
          simpa [eisMonom] using hm
        rw [heis]
        interval_cases n <;> simp [q4Add, q4Smul, q4Eval]
      · exact ih

private lemma hasJacobiSeries_modularForm {k : ℤ} (f : ModularForm 𝒮ℒ k) :
    HasJacobiSeries (fun τ _ ↦ f τ)
      (fun n l ↦ if l = 0 then (qExpansion 1 f).coeff n else 0) := by
  have hdiff : DifferentiableOn ℂ (UpperHalfPlane.cuspFunction 1 f) (Metric.ball 0 1) :=
    fun q hq ↦ (ModularFormClass.differentiableAt_cuspFunction f one_pos one_mem_strictPeriods_SL
      (mem_ball_zero_iff.mp hq)).differentiableWithinAt
  obtain ⟨a, _, ha⟩ := hasJacobiSeries_of_differentiableOn_ball hdiff
  have hfeq : (fun (τ : ℍ) (_ : ℂ) ↦ UpperHalfPlane.cuspFunction 1 f (𝕢 (1 : ℝ) (τ : ℂ))) =
      fun τ _ ↦ f τ := funext fun τ ↦ funext fun _ ↦
    SlashInvariantFormClass.eq_cuspFunction f τ one_mem_strictPeriods_SL one_ne_zero
  have ha' : HasJacobiSeries (fun τ _ ↦ f τ) (fun n l ↦ if l = 0 then a n else 0) := hfeq ▸ ha
  obtain ⟨hfn, hh, hq⟩ := (isWeakJacobiExpansion_iff _ _).mp ha'.isWeakJacobiExpansion
  have hh0 : ∀ n : ℕ, hfn n 0 = a n := fun n ↦ by
    have hs := hasSum_single (0 : ℤ)
      (f := fun l : ℤ ↦ (if l = 0 then a n else 0) * exp (2 * π * I * (l : ℂ) * 0))
      (fun l hl ↦ by simp [hl])
    exact (hh n 0).unique (by simpa using hs)
  have ha_eq : ∀ n : ℕ, a n = (qExpansion 1 f).coeff n := fun n ↦
    ModularFormClass.qExpansion_coeff_unique one_pos one_mem_strictPeriods_SL
      (fun τ ↦ by simpa [hh0, smul_eq_mul] using hq τ 0) n
  have hceq : (fun (n : ℕ) (l : ℤ) ↦ if l = 0 then a n else 0) =
      fun n l ↦ if l = 0 then (qExpansion 1 f).coeff n else 0 := by
    funext n l; simp [ha_eq n]
  exact hceq ▸ ha'

private lemma summable_norm_qSeries_of_hasSum {g : ℍ → ℂ} {a : ℕ → ℂ}
    (ha : ∀ τ : ℍ, HasSum (fun n : ℕ ↦ a n * 𝕢 (1 : ℝ) (τ : ℂ) ^ n) (g τ)) (τ : ℍ) :
    Summable fun n : ℕ ↦ ‖a n * 𝕢 (1 : ℝ) (τ : ℂ) ^ n‖ := by
  let τ' : ℍ := ⟨(τ : ℂ) / 2, by simp [UpperHalfPlane.im_pos]⟩
  have hqsq : 𝕢 (1 : ℝ) (τ : ℂ) = 𝕢 (1 : ℝ) (τ' : ℂ) ^ 2 := by
    simp only [Function.Periodic.qParam, τ', Complex.ofReal_one, div_one, sq, ← Complex.exp_add]
    congr 1; ring
  have hlt : ‖𝕢 (1 : ℝ) (τ' : ℂ)‖ < 1 := by
    simpa [Function.Periodic.qParam] using UpperHalfPlane.norm_exp_two_pi_I_lt_one τ'
  have hbd : ∀ᶠ n : ℕ in cofinite, ‖a n * 𝕢 (1 : ℝ) (τ' : ℂ) ^ n‖ ≤ 1 := by
    have ht := (ha τ').summable.tendsto_cofinite_zero.norm
    rw [norm_zero] at ht
    exact (ht.eventually (gt_mem_nhds zero_lt_one)).mono fun _ h ↦ h.le
  refine Summable.of_norm_bounded_eventually (g := fun n : ℕ ↦ ‖𝕢 (1 : ℝ) (τ' : ℂ)‖ ^ n)
    (summable_geometric_of_lt_one (norm_nonneg _) hlt) (hbd.mono fun n hn ↦ ?_)
  rw [Real.norm_of_nonneg (norm_nonneg _), hqsq, ← pow_mul, mul_comm 2 n, pow_mul, sq,
    ← mul_assoc, norm_mul, norm_pow]
  calc ‖a n * 𝕢 (1 : ℝ) (τ' : ℂ) ^ n‖ * ‖𝕢 (1 : ℝ) (τ' : ℂ)‖ ^ n
      ≤ 1 * ‖𝕢 (1 : ℝ) (τ' : ℂ)‖ ^ n := mul_le_mul_of_nonneg_right hn (by positivity)
    _ = ‖𝕢 (1 : ℝ) (τ' : ℂ)‖ ^ n := one_mul _

private lemma isWeakJacobiExpansion_mul_coeff {φ₁ φ₂ : ℍ → ℂ → ℂ} {c₁ c₂ c : ℕ → ℤ → ℂ}
    (h₁ : IsWeakJacobiExpansion φ₁ c₁) (h₂ : IsWeakJacobiExpansion φ₂ c₂)
    (h : IsWeakJacobiExpansion (fun τ z ↦ φ₁ τ z * φ₂ τ z) c)
    (n B : ℕ) (hsupp : ∀ k ≤ n, ∀ j : ℤ, B < j.natAbs → c₁ k j = 0) (l : ℤ) :
    c n l = ∑ k ∈ Finset.range (n + 1),
      ∑ j ∈ Finset.Icc (-(B : ℤ)) (B : ℤ), c₁ k j * c₂ (n - k) (l - j) := by
  obtain ⟨f₁, hf₁, hq₁⟩ := (isWeakJacobiExpansion_iff _ _).mp h₁
  obtain ⟨f₂, hf₂, hq₂⟩ := (isWeakJacobiExpansion_iff _ _).mp h₂
  obtain ⟨f, hf, hq⟩ := (isWeakJacobiExpansion_iff _ _).mp h
  have hfn_eq : ∀ z : ℂ, f n z = ∑ k ∈ Finset.range (n + 1), f₁ k z * f₂ (n - k) z := by
    intro z
    have hcauchy : ∀ τ : ℍ,
        HasSum (fun m : ℕ ↦ (∑ k ∈ Finset.range (m + 1), f₁ k z * f₂ (m - k) z) *
          𝕢 (1 : ℝ) (τ : ℂ) ^ m) (φ₁ τ z * φ₂ τ z) := fun τ ↦ by
      have hp := hasSum_sum_range_mul_of_summable_norm
        (summable_norm_qSeries_of_hasSum (fun ξ ↦ hq₁ ξ z) τ)
        (summable_norm_qSeries_of_hasSum (fun ξ ↦ hq₂ ξ z) τ)
      rw [(hq₁ τ z).tsum_eq, (hq₂ τ z).tsum_eq] at hp
      refine hp.congr_fun fun m ↦ ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hk' : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      rw [show 𝕢 (1 : ℝ) (τ : ℂ) ^ m = 𝕢 (1 : ℝ) (τ : ℂ) ^ k * 𝕢 (1 : ℝ) (τ : ℂ) ^ (m - k) by
        rw [← pow_add, Nat.add_sub_cancel' hk']]
      ring
    have mk : ∀ u : ℕ → ℂ, (∀ τ : ℍ, HasSum (fun m ↦ u m * 𝕢 (1 : ℝ) (τ : ℂ) ^ m)
        (φ₁ τ z * φ₂ τ z)) →
        IsWeakJacobiExpansion (fun τ _ ↦ φ₁ τ z * φ₂ τ z) (fun m r ↦ if r = 0 then u m else 0) :=
      fun u hu ↦ (isWeakJacobiExpansion_iff _ _).mpr ⟨fun m _ ↦ u m, fun m w ↦ by
        have hs := hasSum_single (0 : ℤ)
          (f := fun r : ℤ ↦ (if r = 0 then u m else 0) * exp (2 * π * I * (r : ℂ) * w))
          (fun r hr ↦ by simp [hr])
        simpa using hs, fun τ _ ↦ hu τ⟩
    have hu := (mk (fun m ↦ f m z) (fun τ ↦ hq τ z)).unique (mk _ hcauchy)
    simpa using congrFun (congrFun hu n) 0
  let d : ℤ → ℂ := fun r ↦ ∑ k ∈ Finset.range (n + 1),
    ∑ j ∈ Finset.Icc (-(B : ℤ)) (B : ℤ), c₁ k j * c₂ (n - k) (r - j)
  have hd_sum : ∀ z : ℂ, HasSum (fun r : ℤ ↦ d r * exp (2 * π * I * (r : ℂ) * z)) (f n z) := by
    intro z
    have h1 : ∀ k ∈ Finset.range (n + 1),
        f₁ k z = ∑ j ∈ Finset.Icc (-(B : ℤ)) (B : ℤ), c₁ k j * exp (2 * π * I * (j : ℂ) * z) := by
      intro k hk
      have hk' : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      refine (hf₁ k z).unique (hasSum_sum_of_ne_finset_zero fun j hj ↦ ?_)
      simp only [Finset.mem_Icc, not_and_or, not_le] at hj
      rw [hsupp k hk' j (by omega), zero_mul]
    have hterm : ∀ (k : ℕ) (j : ℤ),
        HasSum (fun r : ℤ ↦ (c₁ k j * c₂ (n - k) (r - j)) * exp (2 * π * I * (r : ℂ) * z))
          (c₁ k j * exp (2 * π * I * (j : ℂ) * z) * f₂ (n - k) z) := fun k j ↦ by
      have hs := ((Equiv.subRight j).hasSum_iff).mpr
        ((hf₂ (n - k) z).mul_left (c₁ k j * exp (2 * π * I * (j : ℂ) * z)))
      refine hs.congr_fun fun r ↦ ?_
      simp only [Function.comp_apply, Equiv.subRight_apply]
      have hexp : exp (2 * π * I * (j : ℂ) * z) * exp (2 * π * I * ((r - j : ℤ) : ℂ) * z) =
          exp (2 * π * I * (r : ℂ) * z) := by
        rw [← Complex.exp_add]; congr 1; push_cast; ring
      rw [← hexp]; ring
    have hs_all := hasSum_sum fun k (_ : k ∈ Finset.range (n + 1)) ↦
      hasSum_sum fun j (_ : j ∈ Finset.Icc (-(B : ℤ)) (B : ℤ)) ↦ hterm k j
    have hval : ∑ k ∈ Finset.range (n + 1), ∑ j ∈ Finset.Icc (-(B : ℤ)) (B : ℤ),
        c₁ k j * exp (2 * π * I * (j : ℂ) * z) * f₂ (n - k) z = f n z := by
      rw [hfn_eq z]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [h1 k hk, Finset.sum_mul]
    rw [hval] at hs_all
    refine hs_all.congr_fun fun r ↦ ?_
    simp only [d, Finset.sum_mul]
  have mkz : ∀ u : ℤ → ℂ,
      (∀ z : ℂ, HasSum (fun r : ℤ ↦ u r * exp (2 * π * I * (r : ℂ) * z)) (f n z)) →
      IsWeakJacobiExpansion (fun _ z ↦ f n z) (fun m r ↦ if m = 0 then u r else 0) :=
    fun u hu ↦ (isWeakJacobiExpansion_iff _ _).mpr ⟨fun m z ↦ if m = 0 then f n z else 0,
      fun m z ↦ by by_cases hm : m = 0 <;> simp [hm, hu z, hasSum_zero],
      fun τ z ↦ by
        have hs := hasSum_single (0 : ℕ)
          (f := fun m ↦ (if m = 0 then f n z else 0) * 𝕢 (1 : ℝ) (τ : ℂ) ^ m)
          (fun m hm ↦ by simp [hm])
        simpa using hs⟩
  have hu := (mkz (c n) (hf n)).unique (mkz d hd_sum)
  simpa [d] using congrFun (congrFun hu 0) l

private def MatchesJ4 (off : ℕ) (φ : ℍ → ℂ → ℂ) (S : JSeries4) : Prop :=
  ∃ c : ℕ → ℤ → ℂ, HasJacobiSeries φ c ∧ ∀ n ≤ 3, ∀ l : ℤ, c n l = (S.coeff off n l : ℂ)

private lemma matchesJ4_one : MatchesJ4 0 (fun _ _ ↦ 1) j4One := by
  refine ⟨_, HasJacobiSeries.const 1, fun n hn l ↦ ?_⟩
  interval_cases n
  · simp [JSeries4.coeff, j4One, listCoeff_const]
  · simp [JSeries4.coeff, j4One, listCoeff, listAt]
  · simp [JSeries4.coeff, j4One, listCoeff, listAt]
  · simp [JSeries4.coeff, j4One, listCoeff, listAt]

private lemma matchesJ4_ofQ4 {k : ℤ} {f : ModularForm 𝒮ℒ k} {u : Q4} (hf : MatchesQ4 f u) :
    MatchesJ4 0 (fun τ _ ↦ f τ) (j4OfQ4 u) := by
  refine ⟨_, hasJacobiSeries_modularForm f, fun n hn l ↦ ?_⟩
  interval_cases n <;>
    simp only [JSeries4.coeff, j4OfQ4, listCoeff_const, hf 0 (by decide), hf 1 (by decide),
      hf 2 (by decide), hf 3 (by decide), q4Eval] <;>
    split_ifs <;> simp

private lemma matchesJ4_add {off : ℕ} {φ₁ φ₂ : ℍ → ℂ → ℂ} {S₁ S₂ : JSeries4}
    (h₁ : MatchesJ4 off φ₁ S₁) (h₂ : MatchesJ4 off φ₂ S₂) :
    MatchesJ4 off (fun τ z ↦ φ₁ τ z + φ₂ τ z) (j4Add S₁ S₂) := by
  obtain ⟨c₁, hc₁, he₁⟩ := h₁
  obtain ⟨c₂, hc₂, he₂⟩ := h₂
  refine ⟨_, hc₁.add hc₂, fun n hn l ↦ ?_⟩
  rw [he₁ n hn l, he₂ n hn l]
  interval_cases n <;> simp [JSeries4.coeff, j4Add, listCoeff_zipAdd]

private lemma matchesJ4_mulQ4 {off : ℕ} {k : ℤ} {f : ModularForm 𝒮ℒ k} {u : Q4}
    {φ : ℍ → ℂ → ℂ} {S : JSeries4} (hf : MatchesQ4 f u) (hφ : MatchesJ4 off φ S) :
    MatchesJ4 off (fun τ z ↦ f τ * φ τ z) (j4MulQ4 u S) := by
  obtain ⟨c₂, hc₂, he₂⟩ := hφ
  have hc₁ := hasJacobiSeries_modularForm f
  obtain ⟨c, hc⟩ := hc₁.mul hc₂
  refine ⟨c, hc, fun n hn l ↦ ?_⟩
  have hmul := isWeakJacobiExpansion_mul_coeff hc₁.isWeakJacobiExpansion
    hc₂.isWeakJacobiExpansion hc.isWeakJacobiExpansion n 0
    (fun k _ j hj ↦ by simp [show j ≠ 0 by omega]) l
  rw [hmul]
  interval_cases n <;>
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      Nat.cast_zero, neg_zero, Finset.Icc_self, Finset.sum_singleton, ite_true, sub_zero,
      Nat.sub_zero, Nat.sub_self, show 3 - 1 = 2 by decide, show 3 - 2 = 1 by decide,
      hf 0 (by decide), hf 1 (by decide), hf 2 (by decide), hf 3 (by decide),
      he₂ 0 (by decide), he₂ 1 (by decide), he₂ 2 (by decide), he₂ 3 (by decide),
      q4Eval, JSeries4.coeff, j4MulQ4, listCoeff_zipAdd, listCoeff_scaleList] <;>
    push_cast <;> ring

private lemma sum_Icc_sym3 (a0 a1 a2 a3 : ℂ) (g : ℤ → ℂ) :
    (∑ j ∈ Finset.Icc (-3 : ℤ) 3,
        (if j = 3 ∨ j = -3 then a3 else if j = 2 ∨ j = -2 then a2 else
          if j = 1 ∨ j = -1 then a1 else if j = 0 then a0 else 0) * g j) =
      a0 * g 0 + a1 * g 1 + a1 * g (-1) + a2 * g 2 + a2 * g (-2) + a3 * g 3 + a3 * g (-3) := by
  rw [show Finset.Icc (-3 : ℤ) 3 = {-3, -2, -1, 0, 1, 2, 3} by decide]
  simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
    Int.reduceNeg, Int.reduceEq, OfNat.ofNat_ne_zero, or_self, or_true, or_false,
    not_false_eq_true, ite_true, ite_false]
  ring

private lemma matchesJ4_mulPhiNegTwo {off : ℕ} {φ : ℍ → ℂ → ℂ} {S : JSeries4}
    (hφ : MatchesJ4 off φ S) :
    MatchesJ4 (off + 3) (fun τ z ↦ jacobiPhiNegTwo τ z * φ τ z) (j4MulPhiNegTwo S) := by
  obtain ⟨c₁, hc₁⟩ := exists_hasJacobiSeries_jacobiPhiNegTwo
  obtain ⟨h0, h1, h2, h3⟩ := jacobiPhiNegTwo_coeffs_le_three hc₁.isWeakJacobiExpansion
  obtain ⟨c₂, hc₂, he₂⟩ := hφ
  obtain ⟨c, hc⟩ := hc₁.mul hc₂
  refine ⟨c, hc, fun n hn l ↦ ?_⟩
  have hsupp : ∀ k ≤ n, ∀ j : ℤ, 3 < j.natAbs → c₁ k j = 0 := fun k hk j hj ↦ by
    have hk3 : k ≤ 3 := le_trans hk hn
    interval_cases k
    · rw [h0]; split_ifs <;> first | rfl | omega
    · rw [h1]; split_ifs <;> first | rfl | omega
    · rw [h2]; split_ifs <;> first | rfl | omega
    · rw [h3]; split_ifs <;> first | rfl | omega
  have hmul := isWeakJacobiExpansion_mul_coeff hc₁.isWeakJacobiExpansion
    hc₂.isWeakJacobiExpansion hc.isWeakJacobiExpansion n 3 hsupp l
  have hs0 : ∀ m : ℕ, ∑ j ∈ Finset.Icc (-3 : ℤ) 3, c₁ 0 j * c₂ m (l - j) =
      (-2) * c₂ m l + 1 * c₂ m (l - 1) + 1 * c₂ m (l + 1) := fun m ↦ by
    have hrw : ∀ j : ℤ, c₁ 0 j = if j = 3 ∨ j = -3 then 0 else if j = 2 ∨ j = -2 then 0 else
        if j = 1 ∨ j = -1 then 1 else if j = 0 then -2 else 0 := fun j ↦ by
      rw [h0]; split_ifs <;> first | rfl | omega
    simp_rw [hrw]; rw [sum_Icc_sym3]; simp [sub_neg_eq_add]
  have hs1 : ∀ m : ℕ, ∑ j ∈ Finset.Icc (-3 : ℤ) 3, c₁ 1 j * c₂ m (l - j) =
      (-12) * c₂ m l + 8 * c₂ m (l - 1) + 8 * c₂ m (l + 1) +
        (-2) * c₂ m (l - 2) + (-2) * c₂ m (l + 2) := fun m ↦ by
    have hrw : ∀ j : ℤ, c₁ 1 j = if j = 3 ∨ j = -3 then 0 else if j = 2 ∨ j = -2 then -2 else
        if j = 1 ∨ j = -1 then 8 else if j = 0 then -12 else 0 := fun j ↦ by
      rw [h1]; split_ifs <;> first | rfl | omega
    simp_rw [hrw]; rw [sum_Icc_sym3]; simp [sub_neg_eq_add]
  have hs2 : ∀ m : ℕ, ∑ j ∈ Finset.Icc (-3 : ℤ) 3, c₁ 2 j * c₂ m (l - j) =
      (-56) * c₂ m l + 39 * c₂ m (l - 1) + 39 * c₂ m (l + 1) +
        (-12) * c₂ m (l - 2) + (-12) * c₂ m (l + 2) +
        1 * c₂ m (l - 3) + 1 * c₂ m (l + 3) := fun m ↦ by
    simp_rw [h2]; rw [sum_Icc_sym3]; simp [sub_neg_eq_add]
  have hs3 : ∀ m : ℕ, ∑ j ∈ Finset.Icc (-3 : ℤ) 3, c₁ 3 j * c₂ m (l - j) =
      (-208) * c₂ m l + 152 * c₂ m (l - 1) + 152 * c₂ m (l + 1) +
        (-56) * c₂ m (l - 2) + (-56) * c₂ m (l + 2) +
        8 * c₂ m (l - 3) + 8 * c₂ m (l + 3) := fun m ↦ by
    simp_rw [h3]; rw [sum_Icc_sym3]; simp [sub_neg_eq_add]
  rw [hmul]
  interval_cases n <;>
    (simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
        Nat.sub_zero, Nat.sub_self, show 3 - 1 = 2 by decide, show 3 - 2 = 1 by decide,
        Nat.cast_ofNat, hs0, hs1, hs2, hs3];
      simp only [he₂ 0 (by decide), he₂ 1 (by decide), he₂ 2 (by decide), he₂ 3 (by decide),
        JSeries4.coeff, j4MulPhiNegTwo, listCoeff_zipAdd, listCoeff_mulSym1Pad,
        listCoeff_convSym3];
      push_cast; ring)

private lemma matchesJ4_mulPhiZero {off : ℕ} {φ : ℍ → ℂ → ℂ} {S : JSeries4}
    (hφ : MatchesJ4 off φ S) :
    MatchesJ4 (off + 3) (fun τ z ↦ jacobiPhiZero τ z * φ τ z) (j4MulPhiZero S) := by
  obtain ⟨c₁, hc₁⟩ := exists_hasJacobiSeries_jacobiPhiZero
  obtain ⟨h0, h1, h2, h3⟩ := jacobiPhiZero_coeffs_le_three hc₁.isWeakJacobiExpansion
  obtain ⟨c₂, hc₂, he₂⟩ := hφ
  obtain ⟨c, hc⟩ := hc₁.mul hc₂
  refine ⟨c, hc, fun n hn l ↦ ?_⟩
  have hsupp : ∀ k ≤ n, ∀ j : ℤ, 3 < j.natAbs → c₁ k j = 0 := fun k hk j hj ↦ by
    have hk3 : k ≤ 3 := le_trans hk hn
    interval_cases k
    · rw [h0]; split_ifs <;> first | rfl | omega
    · rw [h1]; split_ifs <;> first | rfl | omega
    · rw [h2]; split_ifs <;> first | rfl | omega
    · rw [h3]; split_ifs <;> first | rfl | omega
  have hmul := isWeakJacobiExpansion_mul_coeff hc₁.isWeakJacobiExpansion
    hc₂.isWeakJacobiExpansion hc.isWeakJacobiExpansion n 3 hsupp l
  have hs0 : ∀ m : ℕ, ∑ j ∈ Finset.Icc (-3 : ℤ) 3, c₁ 0 j * c₂ m (l - j) =
      10 * c₂ m l + 1 * c₂ m (l - 1) + 1 * c₂ m (l + 1) := fun m ↦ by
    have hrw : ∀ j : ℤ, c₁ 0 j = if j = 3 ∨ j = -3 then 0 else if j = 2 ∨ j = -2 then 0 else
        if j = 1 ∨ j = -1 then 1 else if j = 0 then 10 else 0 := fun j ↦ by
      rw [h0]; split_ifs <;> first | rfl | omega
    simp_rw [hrw]; rw [sum_Icc_sym3]; simp [sub_neg_eq_add]
  have hs1 : ∀ m : ℕ, ∑ j ∈ Finset.Icc (-3 : ℤ) 3, c₁ 1 j * c₂ m (l - j) =
      108 * c₂ m l + (-64) * c₂ m (l - 1) + (-64) * c₂ m (l + 1) +
        10 * c₂ m (l - 2) + 10 * c₂ m (l + 2) := fun m ↦ by
    have hrw : ∀ j : ℤ, c₁ 1 j = if j = 3 ∨ j = -3 then 0 else if j = 2 ∨ j = -2 then 10 else
        if j = 1 ∨ j = -1 then -64 else if j = 0 then 108 else 0 := fun j ↦ by
      rw [h1]; split_ifs <;> first | rfl | omega
    simp_rw [hrw]; rw [sum_Icc_sym3]; simp [sub_neg_eq_add]
  have hs2 : ∀ m : ℕ, ∑ j ∈ Finset.Icc (-3 : ℤ) 3, c₁ 2 j * c₂ m (l - j) =
      808 * c₂ m l + (-513) * c₂ m (l - 1) + (-513) * c₂ m (l + 1) +
        108 * c₂ m (l - 2) + 108 * c₂ m (l + 2) +
        1 * c₂ m (l - 3) + 1 * c₂ m (l + 3) := fun m ↦ by
    simp_rw [h2]; rw [sum_Icc_sym3]; simp [sub_neg_eq_add]
  have hs3 : ∀ m : ℕ, ∑ j ∈ Finset.Icc (-3 : ℤ) 3, c₁ 3 j * c₂ m (l - j) =
      4016 * c₂ m l + (-2752) * c₂ m (l - 1) + (-2752) * c₂ m (l + 1) +
        808 * c₂ m (l - 2) + 808 * c₂ m (l + 2) +
        (-64) * c₂ m (l - 3) + (-64) * c₂ m (l + 3) := fun m ↦ by
    simp_rw [h3]; rw [sum_Icc_sym3]; simp [sub_neg_eq_add]
  rw [hmul]
  interval_cases n <;>
    (simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
        Nat.sub_zero, Nat.sub_self, show 3 - 1 = 2 by decide, show 3 - 2 = 1 by decide,
        Nat.cast_ofNat, hs0, hs1, hs2, hs3];
      simp only [he₂ 0 (by decide), he₂ 1 (by decide), he₂ 2 (by decide), he₂ 3 (by decide),
        JSeries4.coeff, j4MulPhiZero, listCoeff_zipAdd, listCoeff_mulSym1Pad,
        listCoeff_convSym3];
      push_cast; ring)

private lemma matchesJ4_evalPair (spec : List (List (ℤ × ℕ × ℕ))) :
    ∀ k : ℕ,
      MatchesJ4 (3 * k)
        (fun τ z ↦ ∑ j ∈ Finset.range (k + 1),
          mkModForm (2 * j) (spec.getD j []) τ *
            jacobiPhiNegTwo τ z ^ j * jacobiPhiZero τ z ^ (k - j))
        (evalPair (fun j ↦ mkQ4 (2 * j) (spec.getD j [])) k).1 ∧
      MatchesJ4 (3 * k) (fun τ z ↦ jacobiPhiNegTwo τ z ^ k)
        (evalPair (fun j ↦ mkQ4 (2 * j) (spec.getD j [])) k).2
  | 0 => by
      refine ⟨?_, ?_⟩
      · simpa [evalPair] using matchesJ4_ofQ4 (matchesQ4_mkModForm 0 (spec.getD 0 []))
      · simpa [evalPair] using matchesJ4_one
  | k + 1 => by
      obtain ⟨hacc, hp⟩ := matchesJ4_evalPair spec k
      have hp' : MatchesJ4 (3 * (k + 1)) (fun τ z ↦ jacobiPhiNegTwo τ z ^ (k + 1))
          (j4MulPhiNegTwo (evalPair (fun j ↦ mkQ4 (2 * j) (spec.getD j [])) k).2) := by
        have h := matchesJ4_mulPhiNegTwo hp
        simpa [Nat.mul_succ, pow_succ'] using h
      have hterm := matchesJ4_mulQ4
        (matchesQ4_mkModForm (2 * (k + 1)) (spec.getD (k + 1) [])) hp'
      have hleft : MatchesJ4 (3 * (k + 1))
          (fun τ z ↦ jacobiPhiZero τ z *
            ∑ j ∈ Finset.range (k + 1),
              mkModForm (2 * j) (spec.getD j []) τ *
                jacobiPhiNegTwo τ z ^ j * jacobiPhiZero τ z ^ (k - j))
          (j4MulPhiZero (evalPair (fun j ↦ mkQ4 (2 * j) (spec.getD j [])) k).1) := by
        simpa [Nat.mul_succ] using matchesJ4_mulPhiZero hacc
      have hcomb := matchesJ4_add hleft hterm
      refine ⟨?_, hp'⟩
      have hfun : (fun τ z ↦
          jacobiPhiZero τ z *
            (∑ j ∈ Finset.range (k + 1),
              mkModForm (2 * j) (spec.getD j []) τ *
                jacobiPhiNegTwo τ z ^ j * jacobiPhiZero τ z ^ (k - j)) +
          mkModForm (2 * (k + 1)) (spec.getD (k + 1) []) τ *
            jacobiPhiNegTwo τ z ^ (k + 1)) =
          fun τ z ↦ ∑ j ∈ Finset.range (k + 2),
            mkModForm (2 * j) (spec.getD j []) τ *
              jacobiPhiNegTwo τ z ^ j * jacobiPhiZero τ z ^ (k + 1 - j) := by
        funext τ z
        conv_rhs => rw [Finset.sum_range_succ]
        rw [Nat.sub_self, pow_zero, mul_one, Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        rw [show k + 1 - j = (k - j) + 1 by omega, pow_succ]
        ring
      rw [← hfun]
      exact hcomb

private lemma hasExtremalEllipticGenus_of_checkWitness
    {m D : ℕ} (hm : m ≤ 13) (hD : D ≠ 0) (spec : List (List (ℤ × ℕ × ℕ)))
    (hchk : checkWitness m D spec = true) :
    HasExtremalEllipticGenus m := by
  let g : ∀ j : Fin (m + 1), ModularForm (CongruenceSubgroup.Gamma 1) (2 * (j : ℕ)) :=
    fun j ↦ (mkModForm (2 * (j : ℕ)) (spec.getD j.1 [])).copy _ (by push_cast; rfl)
      CongruenceSubgroup.Gamma_one_coe_eq_SL
  let φ₀ : ℍ → ℂ → ℂ := (eichlerZagierMap m g).1
  have hform₀ : IsWeakJacobiFormZero m φ₀ :=
    (mem_weakJacobiSubmodule_iff).mp (eichlerZagierMap m g).2
  have hφ₀_eq : φ₀ = fun τ z ↦ ∑ j ∈ Finset.range (m + 1),
      mkModForm (2 * j) (spec.getD j []) τ *
        jacobiPhiNegTwo τ z ^ j * jacobiPhiZero τ z ^ (m - j) := by
    funext τ z
    have hg : ∀ j : Fin (m + 1), g j τ = mkModForm (2 * (j : ℕ)) (spec.getD j.1 []) τ :=
      fun _ ↦ rfl
    simp only [φ₀, eichlerZagierMap_apply]
    simp_rw [hg]
    exact Fin.sum_univ_eq_sum_range (fun j ↦
      mkModForm (2 * j) (spec.getD j []) τ *
        jacobiPhiNegTwo τ z ^ j * jacobiPhiZero τ z ^ (m - j)) (m + 1)
  obtain ⟨c₀, hc₀, hmatch⟩ := (matchesJ4_evalPair spec m).1
  rw [← hφ₀_eq] at hc₀
  have hD_ne : (D : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hD
  refine ⟨((D : ℂ)⁻¹) • φ₀, fun n l ↦ (D : ℂ)⁻¹ * c₀ n l, hform₀.smul _,
    (hc₀.const_mul (D : ℂ)⁻¹).isWeakJacobiExpansion, fun n l hlm hl1 hdisc ↦ ?_⟩
  have hn3 : n ≤ 3 := by
    have hsq : l ^ 2 ≤ (m : ℤ) ^ 2 := by nlinarith
    have hmn : 4 * (m : ℤ) * (n : ℤ) < (m : ℤ) ^ 2 := by linarith
    have hm_pos : (0 : ℤ) < (m : ℤ) := by omega
    have hm13 : (m : ℤ) ≤ 13 := by exact_mod_cast hm
    have h4n : 4 * (n : ℤ) < (m : ℤ) := by nlinarith
    omega
  let i : ℕ := (-l - 1).toNat
  have him : i < m := by omega
  have hl_eq : l = -((i + 1 : ℕ) : ℤ) := by omega
  have hstep1 := List.all_eq_true.mp hchk n (List.mem_range.mpr (by omega))
  have hstep2 := List.all_eq_true.mp hstep1 i (List.mem_range.mpr him)
  simp only [← hl_eq, hdisc, ↓reduceIte, decide_eq_true_eq] at hstep2
  dsimp only
  rw [hmatch n hn3 l, hstep2, superVirasoroVacuumCoeff_eq_zero_left m n l,
    superVirasoroVacuumCoeff_small hn3 (l + (m : ℤ))]
  push_cast
  rw [inv_mul_cancel_left₀ hD_ne]

end Soundness

/-! ### 5. Explicit Witness Specifications and Main Theorem -/

section Witnesses

private def witnessSpec1 : List (List (ℤ × ℕ × ℕ)) := [
  [(1, 0, 0)],
  []
]

private def witnessSpec2 : List (List (ℤ × ℕ × ℕ)) := [
  [(1, 0, 0)],
  [],
  [(5, 1, 0)]
]

private def witnessSpec3 : List (List (ℤ × ℕ × ℕ)) := [
  [(1, 0, 0)],
  [],
  [(21, 1, 0)],
  [(26, 0, 1)]
]

private def witnessSpec4 : List (List (ℤ × ℕ × ℕ)) := [
  [(1, 0, 0)],
  [],
  [(54, 1, 0)],
  [(176, 0, 1)],
  [(201, 2, 0)]
]

private def witnessSpec5 : List (List (ℤ × ℕ × ℕ)) := [
  [(5, 0, 0)],
  [],
  [(550, 1, 0)],
  [(3340, 0, 1)],
  [(8925, 2, 0)],
  [(7916, 1, 1)]
]

private def witnessSpec7 : List (List (ℤ × ℕ × ℕ)) := [
  [(7, 0, 0)],
  [],
  [(2205, 1, 0)],
  [(31066, 0, 1)],
  [(216321, 2, 0)],
  [(739116, 1, 1)],
  [(858987, 3, 0), (362128, 0, 2)],
  [(776154, 2, 1)]
]

private def witnessSpec8 : List (List (ℤ × ℕ × ℕ)) := [
  [(1, 0, 0)],
  [],
  [(476, 1, 0)],
  [(9184, 0, 1)],
  [(89430, 2, 0)],
  [(453248, 1, 1)],
  [(862992, 3, 0), (376492, 0, 2)],
  [(1726752, 2, 1)],
  [(484893, 4, 0), (475508, 1, 2)]
]

private def witnessSpec11 : List (List (ℤ × ℕ × ℕ)) := [
  [(11, 0, 0)],
  [],
  [(13915, 1, 0)],
  [(552486, 0, 1)],
  [(11384406, 2, 0)],
  [(131989704, 1, 1)],
  [(632917422, 3, 0), (296020896, 0, 2)],
  [(4104157860, 2, 1)],
  [(5593381695, 4, 0), (5833534080, 1, 2)],
  [(17601251400, 3, 1), (1834956160, 0, 3)],
  [(6510702807, 5, 0), (11913805152, 2, 2)],
  [(5879556774, 4, 1), (1573139456, 1, 3)]
]

private def witnessSpec13 : List (List (ℤ × ℕ × ℕ)) := [
  [(13, 0, 0)],
  [],
  [(27378, 1, 0)],
  [(1568996, 0, 1)],
  [(47041995, 2, 0)],
  [(812122740, 1, 1)],
  [(5917901148, 3, 0), (2851732608, 0, 2)],
  [(62037201096, 2, 1)],
  [(142206145587, 4, 0), (152340692544, 1, 2)],
  [(850902863112, 3, 1), (92945093888, 0, 3)],
  [(696881090898, 5, 0), (1314834559488, 2, 2)],
  [(2135108120148, 4, 1), (595255322880, 1, 3)],
  [(534173725269, 6, 0), (1538614737216, 3, 2), (60882325504, 0, 4)],
  [(482478389892, 5, 1), (247809785856, 2, 3)]
]

/-- Reverse direction of the GGKMO extremal elliptic genus classification:
every index $m \in \{1, 2, 3, 4, 5, 7, 8, 11, 13\}$ admits an extremal $\mathcal{N} = (2, 2)$
elliptic genus in $J_{0, m}^{\mathrm{wk}}$. -/
theorem hasExtremalEllipticGenus_of_mem_ggkmo {m : ℕ} (hm : m ∈ ggkmoExtremalIndices) :
    HasExtremalEllipticGenus m := by
  rw [ggkmoExtremalIndices_def] at hm
  simp only [Finset.mem_insert, Finset.mem_singleton] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact hasExtremalEllipticGenus_of_checkWitness (D := 1) (by decide) (by decide)
      witnessSpec1 (by decide)
  · exact hasExtremalEllipticGenus_of_checkWitness (D := 6) (by decide) (by decide)
      witnessSpec2 (by decide)
  · exact hasExtremalEllipticGenus_of_checkWitness (D := 48) (by decide) (by decide)
      witnessSpec3 (by decide)
  · exact hasExtremalEllipticGenus_of_checkWitness (D := 432) (by decide) (by decide)
      witnessSpec4 (by decide)
  · exact hasExtremalEllipticGenus_of_checkWitness (D := 20736) (by decide) (by decide)
      witnessSpec5 (by decide)
  · exact hasExtremalEllipticGenus_of_checkWitness (D := 2985984) (by decide) (by decide)
      witnessSpec7 (by decide)
  · exact hasExtremalEllipticGenus_of_checkWitness (D := 4478976) (by decide) (by decide)
      witnessSpec8 (by decide)
  · exact hasExtremalEllipticGenus_of_checkWitness (D := 61917364224) (by decide) (by decide)
      witnessSpec11 (by decide)
  · exact hasExtremalEllipticGenus_of_checkWitness (D := 8916100448256) (by decide) (by decide)
      witnessSpec13 (by decide)

end Witnesses

end TauCeti
