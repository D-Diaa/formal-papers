/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.SymplecticGroup

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Genus-Two Theta Characteristics, Weil Pairing, Göpel Tetrads, and Rosenhain Systems

Formalizes the foundational combinatorics and symplectic geometry of genus-$2$ half-integer theta
characteristics (Igusa, *Theta Functions*, Ch. V, §6; Bruinier–van der Geer–Harder–Zagier):

1. **Theta Characteristics and Arf Parity**: defines
   `ThetaChar2 := (ZMod 2 × ZMod 2) × (ZMod 2 × ZMod 2)`, Arf parity $q(m) = m' \cdot m''$ and
   sign $e(m) = (-1)^{m' \cdot m''}$, proving exact counts of $10$ even and $6$ odd
   characteristics and the Arf sum $\sum_{m} e(m) = 4$.
2. **Weil Pairing and Polarization**: defines $\langle m, n \rangle = m' \cdot n'' + m'' \cdot n'$
   and proves bilinearity, nondegeneracy, and $q(m + n) = q(m) + q(n) + \langle m, n \rangle$.
3. **Syzygetic/Azygetic Triples, Göpel Tetrads, and Rosenhain Systems**: proves $60$ syzygetic
   and $60$ azygetic even triples, $15$ Lagrangian Göpel subgroups, $60$ Göpel tetrads ($15$
   all-even, $45$ mixed, $0$ all-odd), and $16$ Rosenhain fundamental systems (translates of the
   $6$ odd characteristics), together with the odd-triple and syntheme bijections.
-/

open Matrix Finset
open scoped BigOperators

namespace PaperLib.NumberTheory.Automorphic.SiegelThreefold

public section

/-! ### Section 1: Genus-Two Theta Characteristics and Arf Parity Invariant -/

private lemma zmod2_cases (x : ZMod 2) : x = 0 ∨ x = 1 := by
  fin_cases x
  · exact Or.inl rfl
  · exact Or.inr rfl

private lemma zmod2_add_self (x : ZMod 2) : x + x = 0 := by
  rcases zmod2_cases x with rfl | rfl <;> rfl

/-- A genus-$2$ half-integer theta characteristic
$m = ((m'_{0}, m'_{1}), (m''_{0}, m''_{1})) \in \mathbb{F}_{2}^{2} \times \mathbb{F}_{2}^{2}$. -/
abbrev ThetaChar2 : Type := (ZMod 2 × ZMod 2) × (ZMod 2 × ZMod 2)

/-- Convert a genus-$2$ theta characteristic to a $4$-vector on `Fin 2 ⊕ Fin 2`. -/
@[expose]
def thetaCharToVec (m : ThetaChar2) : Fin 2 ⊕ Fin 2 → ZMod 2
  | Sum.inl 0 => m.1.1
  | Sum.inl 1 => m.1.2
  | Sum.inr 0 => m.2.1
  | Sum.inr 1 => m.2.2

/-- Convert a $4$-vector on `Fin 2 ⊕ Fin 2` back to a genus-$2$ theta characteristic. -/
@[expose]
def vecToThetaChar (v : Fin 2 ⊕ Fin 2 → ZMod 2) : ThetaChar2 :=
  ((v (Sum.inl 0), v (Sum.inl 1)), (v (Sum.inr 0), v (Sum.inr 1)))

@[simp]
theorem thetaCharToVec_inl_zero (m : ThetaChar2) : thetaCharToVec m (Sum.inl 0) = m.1.1 := rfl

@[simp]
theorem thetaCharToVec_inl_one (m : ThetaChar2) : thetaCharToVec m (Sum.inl 1) = m.1.2 := rfl

@[simp]
theorem thetaCharToVec_inr_zero (m : ThetaChar2) : thetaCharToVec m (Sum.inr 0) = m.2.1 := rfl

@[simp]
theorem thetaCharToVec_inr_one (m : ThetaChar2) : thetaCharToVec m (Sum.inr 1) = m.2.2 := rfl

theorem vecToThetaChar_eq (v : Fin 2 ⊕ Fin 2 → ZMod 2) :
    vecToThetaChar v = ((v (Sum.inl 0), v (Sum.inl 1)), (v (Sum.inr 0), v (Sum.inr 1))) := rfl

@[simp]
theorem vecToThetaChar_thetaCharToVec (m : ThetaChar2) :
    vecToThetaChar (thetaCharToVec m) = m := rfl

@[simp]
theorem thetaCharToVec_vecToThetaChar (v : Fin 2 ⊕ Fin 2 → ZMod 2) :
    thetaCharToVec (vecToThetaChar v) = v := by
  funext x; rcases x with i | i <;> fin_cases i <;> rfl

/-- Additive equivalence between `ThetaChar2` and `Fin 2 ⊕ Fin 2 → ZMod 2`. -/
@[expose]
def thetaCharEquivVec : ThetaChar2 ≃+ (Fin 2 ⊕ Fin 2 → ZMod 2) where
  toFun := thetaCharToVec
  invFun := vecToThetaChar
  left_inv := vecToThetaChar_thetaCharToVec
  right_inv := thetaCharToVec_vecToThetaChar
  map_add' _ _ := by funext x; rcases x with i | i <;> fin_cases i <;> rfl

@[simp]
theorem thetaCharToVec_add (m n : ThetaChar2) :
    thetaCharToVec (m + n) = thetaCharToVec m + thetaCharToVec n :=
  thetaCharEquivVec.map_add m n

@[simp]
theorem thetaCharToVec_zero : thetaCharToVec 0 = 0 := thetaCharEquivVec.map_zero

@[simp]
theorem thetaCharToVec_smul (c : ZMod 2) (m : ThetaChar2) :
    thetaCharToVec (c • m) = c • thetaCharToVec m := by
  funext x; rcases x with i | i <;> fin_cases i <;> rfl

@[simp]
theorem vecToThetaChar_add (u v : Fin 2 ⊕ Fin 2 → ZMod 2) :
    vecToThetaChar (u + v) = vecToThetaChar u + vecToThetaChar v :=
  thetaCharEquivVec.symm.map_add u v

@[simp]
theorem vecToThetaChar_zero : vecToThetaChar 0 = 0 := thetaCharEquivVec.symm.map_zero

@[simp]
theorem thetaChar2_add_self (m : ThetaChar2) : m + m = 0 := by
  rcases m with ⟨⟨_, _⟩, ⟨_, _⟩⟩; ext <;> exact zmod2_add_self _

theorem thetaChar2_add_cancel_left (a b : ThetaChar2) : a + (a + b) = b := by
  rw [← add_assoc, thetaChar2_add_self, zero_add]

theorem thetaChar2_add_cancel_right (a b : ThetaChar2) : a + b + b = a := by
  rw [add_assoc, thetaChar2_add_self, add_zero]

theorem thetaChar2_add_cancel_pair (m a b : ThetaChar2) : (m + a) + (m + b) = a + b := by
  rw [add_assoc m a, add_left_comm a m b, ← add_assoc m m, thetaChar2_add_self, zero_add]

theorem card_thetaChar2 : Fintype.card ThetaChar2 = 16 := by decide

/-- The Arf quadratic parity bit $q(m) = m'_{0} m''_{0} + m'_{1} m''_{1} \in \mathbb{F}_{2}$. -/
@[expose]
def thetaParityBit (m : ThetaChar2) : ZMod 2 := m.1.1 * m.2.1 + m.1.2 * m.2.2

theorem thetaParityBit_eq (m : ThetaChar2) :
    thetaParityBit m = m.1.1 * m.2.1 + m.1.2 * m.2.2 := rfl

@[simp]
theorem thetaParityBit_zero : thetaParityBit 0 = 0 := by simp [thetaParityBit]

@[simp]
theorem thetaParityBit_smul (c : ZMod 2) (m : ThetaChar2) :
    thetaParityBit (c • m) = c * thetaParityBit m := by
  rcases zmod2_cases c with rfl | rfl <;> simp

/-- The Arf parity sign $e(m) = (-1)^{m' \cdot m''} \in \{1, -1\}$. -/
@[expose]
def thetaParitySign (m : ThetaChar2) : ℤ := if thetaParityBit m = 0 then 1 else -1

/-- Predicate that a genus-$2$ theta characteristic is even ($q(m) = 0$). -/
@[expose]
def IsEvenThetaChar (m : ThetaChar2) : Prop := thetaParityBit m = 0

/-- Predicate that a genus-$2$ theta characteristic is odd ($q(m) = 1$). -/
@[expose]
def IsOddThetaChar (m : ThetaChar2) : Prop := thetaParityBit m = 1

theorem isEvenThetaChar_iff (m : ThetaChar2) : IsEvenThetaChar m ↔ thetaParityBit m = 0 := Iff.rfl

theorem isOddThetaChar_iff (m : ThetaChar2) : IsOddThetaChar m ↔ thetaParityBit m = 1 := Iff.rfl

instance : DecidablePred IsEvenThetaChar := fun m =>
  inferInstanceAs (Decidable (thetaParityBit m = 0))

instance : DecidablePred IsOddThetaChar := fun m =>
  inferInstanceAs (Decidable (thetaParityBit m = 1))

/-- Subtype of even genus-$2$ theta characteristics. -/
abbrev EvenThetaChar2 : Type := { m : ThetaChar2 // IsEvenThetaChar m }

/-- Subtype of odd genus-$2$ theta characteristics. -/
abbrev OddThetaChar2 : Type := { m : ThetaChar2 // IsOddThetaChar m }

/-- The finite set of all even genus-$2$ theta characteristics. -/
@[expose]
def evenThetaChars : Finset ThetaChar2 := Finset.univ.filter IsEvenThetaChar

/-- The finite set of all odd genus-$2$ theta characteristics. -/
@[expose]
def oddThetaChars : Finset ThetaChar2 := Finset.univ.filter IsOddThetaChar

@[simp]
theorem mem_evenThetaChars {m : ThetaChar2} : m ∈ evenThetaChars ↔ IsEvenThetaChar m := by
  simp [evenThetaChars]

@[simp]
theorem mem_oddThetaChars {m : ThetaChar2} : m ∈ oddThetaChars ↔ IsOddThetaChar m := by
  simp [oddThetaChars]

theorem isOddThetaChar_iff_not_even (m : ThetaChar2) :
    IsOddThetaChar m ↔ ¬ IsEvenThetaChar m := by
  unfold IsOddThetaChar IsEvenThetaChar
  rcases zmod2_cases (thetaParityBit m) with h | h <;> rw [h] <;> decide

theorem thetaParitySign_sq (m : ThetaChar2) : thetaParitySign m ^ 2 = 1 := by
  unfold thetaParitySign; split_ifs <;> norm_num

theorem thetaParitySign_eq_one_iff (m : ThetaChar2) :
    thetaParitySign m = 1 ↔ IsEvenThetaChar m := by
  unfold thetaParitySign IsEvenThetaChar; split_ifs with h <;> simp [h]

theorem thetaParitySign_eq_neg_one_iff (m : ThetaChar2) :
    thetaParitySign m = -1 ↔ IsOddThetaChar m := by
  rw [isOddThetaChar_iff_not_even]; unfold thetaParitySign IsEvenThetaChar
  split_ifs with h <;> simp [h]

theorem card_evenThetaChars : evenThetaChars.card = 10 := by decide

theorem card_oddThetaChars : oddThetaChars.card = 6 := by decide

theorem card_evenThetaChar2 : Fintype.card EvenThetaChar2 = 10 := by
  rw [Fintype.card_subtype]; exact card_evenThetaChars

theorem card_oddThetaChar2 : Fintype.card OddThetaChar2 = 6 := by
  rw [Fintype.card_subtype]; exact card_oddThetaChars

theorem disjoint_evenThetaChars_oddThetaChars : Disjoint evenThetaChars oddThetaChars :=
  Finset.disjoint_left.mpr fun m hm ho =>
    (isOddThetaChar_iff_not_even m).mp (mem_oddThetaChars.mp ho) (mem_evenThetaChars.mp hm)

theorem evenThetaChars_union_oddThetaChars : evenThetaChars ∪ oddThetaChars = Finset.univ := by
  ext m
  simp only [mem_union, mem_evenThetaChars, mem_oddThetaChars, mem_univ, iff_true,
    isOddThetaChar_iff_not_even]
  exact em (IsEvenThetaChar m)

/-- The Arf character sum $\sum_{m \in \mathbb{F}_{2}^{4}} e(m) = 10 - 6 = 4$. -/
theorem sum_thetaParitySign : ∑ m : ThetaChar2, thetaParitySign m = 4 := by decide

/-! ### Section 2: Symplectic Weil Pairing and Arf Polarization -/

/-- The symplectic Weil pairing $\langle m, n \rangle = m' \cdot n'' + m'' \cdot n'$. -/
@[expose]
def thetaWeilBit (m n : ThetaChar2) : ZMod 2 :=
  (m.1.1 * n.2.1 + m.1.2 * n.2.2) + (m.2.1 * n.1.1 + m.2.2 * n.1.2)

theorem thetaWeilBit_eq (m n : ThetaChar2) :
    thetaWeilBit m n = (m.1.1 * n.2.1 + m.1.2 * n.2.2) + (m.2.1 * n.1.1 + m.2.2 * n.1.2) := rfl

/-- The multiplicative Weil pairing sign $e_{*}(m, n) = (-1)^{\langle m, n \rangle}$. -/
@[expose]
def thetaWeilSign (m n : ThetaChar2) : ℤ := if thetaWeilBit m n = 0 then 1 else -1

theorem thetaWeilBit_comm (m n : ThetaChar2) : thetaWeilBit m n = thetaWeilBit n m := by
  unfold thetaWeilBit; ring

@[simp]
theorem thetaWeilBit_self (m : ThetaChar2) : thetaWeilBit m m = 0 :=
  (by decide : ∀ a b c d : ZMod 2, (a * c + b * d) + (c * a + d * b) = 0) _ _ _ _

theorem thetaWeilBit_add_left (m₁ m₂ n : ThetaChar2) :
    thetaWeilBit (m₁ + m₂) n = thetaWeilBit m₁ n + thetaWeilBit m₂ n := by
  simp only [thetaWeilBit, Prod.fst_add, Prod.snd_add]; ring

theorem thetaWeilBit_add_right (m n₁ n₂ : ThetaChar2) :
    thetaWeilBit m (n₁ + n₂) = thetaWeilBit m n₁ + thetaWeilBit m n₂ := by
  rw [thetaWeilBit_comm, thetaWeilBit_add_left, thetaWeilBit_comm n₁, thetaWeilBit_comm n₂]

theorem thetaWeilBit_smul_left (c : ZMod 2) (m n : ThetaChar2) :
    thetaWeilBit (c • m) n = c * thetaWeilBit m n := by
  simp only [thetaWeilBit, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring

theorem thetaWeilBit_smul_right (c : ZMod 2) (m n : ThetaChar2) :
    thetaWeilBit m (c • n) = c * thetaWeilBit m n := by
  rw [thetaWeilBit_comm, thetaWeilBit_smul_left, thetaWeilBit_comm]

theorem thetaWeilBit_nondegenerate {m : ThetaChar2}
    (h : ∀ n : ThetaChar2, thetaWeilBit m n = 0) : m = 0 := by
  have h1 := h ((0, 0), (1, 0)); have h2 := h ((0, 0), (0, 1))
  have h3 := h ((1, 0), (0, 0)); have h4 := h ((0, 1), (0, 0))
  simp only [thetaWeilBit, mul_one, mul_zero, add_zero, zero_add] at h1 h2 h3 h4
  rcases m with ⟨⟨_, _⟩, ⟨_, _⟩⟩; ext <;> assumption

theorem thetaWeilBit_eq_dotProduct_J (m n : ThetaChar2) :
    thetaWeilBit m n =
      dotProduct (thetaCharToVec m) (Matrix.J (Fin 2) (ZMod 2) *ᵥ thetaCharToVec n) := by
  have hneg : (-1 : ZMod 2) = 1 := by decide
  simp only [thetaWeilBit, thetaCharToVec, Matrix.J, dotProduct, Matrix.mulVec,
    Fintype.sum_sum_type, Fin.sum_univ_two, Matrix.fromBlocks_apply₁₁,
    Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
    Matrix.zero_apply, Matrix.neg_apply, Matrix.one_apply, Fin.isValue, ite_true,
    show (0 : Fin 2) ≠ 1 by decide, show (1 : Fin 2) ≠ 0 by decide, ite_false,
    zero_mul, neg_zero, hneg, one_mul, add_zero, zero_add]

/-- The Arf polarization identity: $q(m + n) = q(m) + q(n) + \langle m, n \rangle$. -/
theorem thetaParityBit_add (m n : ThetaChar2) :
    thetaParityBit (m + n) = thetaParityBit m + thetaParityBit n + thetaWeilBit m n := by
  simp only [thetaParityBit, thetaWeilBit, Prod.fst_add, Prod.snd_add]; ring

theorem thetaWeilSign_add_left (m₁ m₂ n : ThetaChar2) :
    thetaWeilSign (m₁ + m₂) n = thetaWeilSign m₁ n * thetaWeilSign m₂ n := by
  unfold thetaWeilSign; rw [thetaWeilBit_add_left]
  exact (by decide : ∀ a b : ZMod 2, (if a + b = 0 then (1 : ℤ) else -1) =
    (if a = 0 then 1 else -1) * (if b = 0 then 1 else -1)) _ _

/-- Multiplicative Arf polarization: $e(m + n) = e(m) e(n) e_{*}(m, n)$. -/
theorem thetaParitySign_add (m n : ThetaChar2) :
    thetaParitySign (m + n) = thetaParitySign m * thetaParitySign n * thetaWeilSign m n := by
  unfold thetaParitySign thetaWeilSign; rw [thetaParityBit_add]
  exact (by decide : ∀ a b c : ZMod 2, (if a + b + c = 0 then (1 : ℤ) else -1) =
    (if a = 0 then 1 else -1) * (if b = 0 then 1 else -1) * (if c = 0 then 1 else -1)) _ _ _

/-! ### Section 3: Syzygetic/Azygetic Triples, Göpel Tetrads, and Rosenhain Systems -/

/-- The Igusa triple invariant $q(m_{1}) + q(m_{2}) + q(m_{3}) + q(m_{1} + m_{2} + m_{3})$. -/
@[expose]
def thetaTripleBit (m₁ m₂ m₃ : ThetaChar2) : ZMod 2 :=
  thetaParityBit m₁ + thetaParityBit m₂ + thetaParityBit m₃ + thetaParityBit (m₁ + m₂ + m₃)

/-- Multiplicative triple sign $e(m_{1}, m_{2}, m_{3}) \in \{1, -1\}$. -/
@[expose]
def thetaTripleSign (m₁ m₂ m₃ : ThetaChar2) : ℤ :=
  if thetaTripleBit m₁ m₂ m₃ = 0 then 1 else -1

/-- The triple invariant equals the Weil pairing $\langle m_{1} + m_{2}, m_{1} + m_{3} \rangle$. -/
theorem thetaTripleBit_eq_weil (m₁ m₂ m₃ : ThetaChar2) :
    thetaTripleBit m₁ m₂ m₃ = thetaWeilBit (m₁ + m₂) (m₁ + m₃) := by
  unfold thetaTripleBit
  rw [thetaParityBit_add (m₁ + m₂) m₃, thetaParityBit_add m₁ m₂,
    thetaWeilBit_add_left m₁ m₂ m₃, thetaWeilBit_add_left m₁ m₂ (m₁ + m₃),
    thetaWeilBit_add_right m₁ m₁ m₃, thetaWeilBit_add_right m₂ m₁ m₃, thetaWeilBit_self,
    thetaWeilBit_comm m₂ m₁]
  exact (by decide : ∀ a b c u v w : ZMod 2,
    a + b + c + (a + b + u + c + (v + w)) = 0 + v + (u + w)) _ _ _ _ _ _

theorem thetaTripleBit_add_const (m₁ m₂ m₃ c : ThetaChar2) :
    thetaTripleBit (m₁ + c) (m₂ + c) (m₃ + c) = thetaTripleBit m₁ m₂ m₃ := by
  rw [thetaTripleBit_eq_weil, thetaTripleBit_eq_weil, add_comm m₁ c, add_comm m₂ c, add_comm m₃ c,
    thetaChar2_add_cancel_pair, thetaChar2_add_cancel_pair]

/-- A triple $(m_{1}, m_{2}, m_{3})$ is syzygetic iff its triple invariant vanishes. -/
@[expose]
def IsSyzygeticTriple (m₁ m₂ m₃ : ThetaChar2) : Prop := thetaTripleBit m₁ m₂ m₃ = 0

/-- A triple $(m_{1}, m_{2}, m_{3})$ is azygetic iff its triple invariant equals $1$. -/
@[expose]
def IsAzygeticTriple (m₁ m₂ m₃ : ThetaChar2) : Prop := thetaTripleBit m₁ m₂ m₃ = 1

theorem isSyzygeticTriple_iff (m₁ m₂ m₃ : ThetaChar2) :
    IsSyzygeticTriple m₁ m₂ m₃ ↔ thetaTripleBit m₁ m₂ m₃ = 0 := Iff.rfl

theorem isAzygeticTriple_iff (m₁ m₂ m₃ : ThetaChar2) :
    IsAzygeticTriple m₁ m₂ m₃ ↔ thetaTripleBit m₁ m₂ m₃ = 1 := Iff.rfl

instance (m₁ m₂ m₃ : ThetaChar2) : Decidable (IsSyzygeticTriple m₁ m₂ m₃) :=
  inferInstanceAs (Decidable (thetaTripleBit m₁ m₂ m₃ = 0))

instance (m₁ m₂ m₃ : ThetaChar2) : Decidable (IsAzygeticTriple m₁ m₂ m₃) :=
  inferInstanceAs (Decidable (thetaTripleBit m₁ m₂ m₃ = 1))

theorem isAzygeticTriple_iff_not_syzygetic (m₁ m₂ m₃ : ThetaChar2) :
    IsAzygeticTriple m₁ m₂ m₃ ↔ ¬ IsSyzygeticTriple m₁ m₂ m₃ := by
  unfold IsAzygeticTriple IsSyzygeticTriple
  rcases zmod2_cases (thetaTripleBit m₁ m₂ m₃) with h | h <;> rw [h] <;> decide

/-- Syzygetic unordered triples of distinct even theta characteristics. -/
@[expose]
def syzygeticEvenTriples : Finset (Finset ThetaChar2) :=
  (evenThetaChars.powersetCard 3).filter fun T =>
    ∀ a ∈ T, ∀ b ∈ T, ∀ c ∈ T, IsSyzygeticTriple a b c

/-- Azygetic unordered triples of distinct even theta characteristics. -/
@[expose]
def azygeticEvenTriples : Finset (Finset ThetaChar2) :=
  (evenThetaChars.powersetCard 3).filter fun T =>
    ∀ a ∈ T, ∀ b ∈ T, ∀ c ∈ T, a ≠ b → a ≠ c → b ≠ c → IsAzygeticTriple a b c

theorem card_syzygeticEvenTriples : syzygeticEvenTriples.card = 60 := by decide

theorem card_azygeticEvenTriples : azygeticEvenTriples.card = 60 := by decide

theorem card_evenTriples_partition :
    syzygeticEvenTriples.card + azygeticEvenTriples.card = 120 := by
  rw [card_syzygeticEvenTriples, card_azygeticEvenTriples]

/-- A Rosenhain fundamental system: a $6$-element subset in which every distinct triple is
azygetic. -/
@[expose]
def IsRosenhainSystem (F : Finset ThetaChar2) : Prop :=
  F.card = 6 ∧ ∀ a ∈ F, ∀ b ∈ F, ∀ c ∈ F, a ≠ b → a ≠ c → b ≠ c → IsAzygeticTriple a b c

theorem oddThetaChars_isRosenhainSystem : IsRosenhainSystem oddThetaChars :=
  ⟨card_oddThetaChars, by decide⟩

theorem sum_oddThetaChars : ∑ o ∈ oddThetaChars, o = 0 := by decide

theorem translate_oddThetaChars_isRosenhainSystem (m : ThetaChar2) :
    IsRosenhainSystem (oddThetaChars.image (m + ·)) := by
  refine ⟨by rw [Finset.card_image_of_injective _ (fun _ _ h => add_left_cancel h),
    card_oddThetaChars], ?_⟩
  intro a ha b hb c hc hab hac hbc
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp ha
  obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hb
  obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hc
  rw [IsAzygeticTriple, add_comm m x, add_comm m y, add_comm m z, thetaTripleBit_add_const]
  exact oddThetaChars_isRosenhainSystem.2 x hx y hy z hz
    (fun h => hab (congrArg (m + ·) h)) (fun h => hac (congrArg (m + ·) h))
    (fun h => hbc (congrArg (m + ·) h))

theorem translate_oddThetaChars_injective :
    Function.Injective (fun m : ThetaChar2 => oddThetaChars.image (m + ·)) :=
  fun _ _ hEq => (by decide : ∀ m₁ m₂ : ThetaChar2,
    oddThetaChars.image (m₁ + ·) = oddThetaChars.image (m₂ + ·) → m₁ = m₂) _ _ hEq

/-- The finite set of the $16$ Rosenhain fundamental systems (translates of `oddThetaChars`). -/
@[expose]
def rosenhainSystems : Finset (Finset ThetaChar2) :=
  Finset.univ.image fun m : ThetaChar2 => oddThetaChars.image (m + ·)

theorem card_rosenhainSystems : rosenhainSystems.card = 16 := by
  rw [rosenhainSystems, Finset.card_image_of_injective _ translate_oddThetaChars_injective]
  exact card_thetaChar2

/-- Every nonzero characteristic is uniquely the sum of two distinct odd characteristics. -/
theorem exists_unique_odd_pair_sum {x : ThetaChar2} (hx : x ≠ 0) :
    ∃! P : Finset ThetaChar2, P ⊆ oddThetaChars ∧ P.card = 2 ∧ ∑ o ∈ P, o = x := by
  have hall : ∀ y : ThetaChar2, y ≠ 0 →
      ((oddThetaChars.powersetCard 2).filter fun P => ∑ o ∈ P, o = y).card = 1 := by decide
  obtain ⟨P, hP⟩ := Finset.card_eq_one.mp (hall x hx)
  refine ⟨P, ?_, fun Q ⟨hQsub, hQcard, hQsum⟩ => ?_⟩
  · have hm := hP ▸ Finset.mem_singleton_self P
    simp only [Finset.mem_filter, Finset.mem_powersetCard] at hm
    exact ⟨hm.1.1, hm.1.2, hm.2⟩
  · exact Finset.mem_singleton.mp (hP ▸ Finset.mem_filter.mpr
      ⟨Finset.mem_powersetCard.mpr ⟨hQsub, hQcard⟩, hQsum⟩)

/-- The sum of any three distinct odd characteristics is an even theta characteristic. -/
theorem sum_three_odd_isEven {o₁ o₂ o₃ : ThetaChar2}
    (h₁ : IsOddThetaChar o₁) (h₂ : IsOddThetaChar o₂) (h₃ : IsOddThetaChar o₃)
    (h12 : o₁ ≠ o₂) (h13 : o₁ ≠ o₃) (h23 : o₂ ≠ o₃) :
    IsEvenThetaChar (o₁ + o₂ + o₃) := by
  have hazy : thetaTripleBit o₁ o₂ o₃ = 1 :=
    oddThetaChars_isRosenhainSystem.2 o₁ (mem_oddThetaChars.mpr h₁)
      o₂ (mem_oddThetaChars.mpr h₂) o₃ (mem_oddThetaChars.mpr h₃) h12 h13 h23
  unfold thetaTripleBit at hazy; rw [h₁, h₂, h₃] at hazy
  rcases zmod2_cases (thetaParityBit (o₁ + o₂ + o₃)) with h0 | h0
  · exact h0
  · rw [h0] at hazy; exact absurd hazy (by decide)

/-- Canonical ordering of the $6$ odd genus-$2$ theta characteristics. -/
@[expose]
def oddCharFin6 : Fin 6 → ThetaChar2
  | 0 => ((0, 1), (0, 1))
  | 1 => ((0, 1), (1, 1))
  | 2 => ((1, 0), (1, 0))
  | 3 => ((1, 0), (1, 1))
  | 4 => ((1, 1), (0, 1))
  | 5 => ((1, 1), (1, 0))

theorem oddCharFin6_isOdd (i : Fin 6) : IsOddThetaChar (oddCharFin6 i) := by
  fin_cases i <;> decide

theorem oddCharFin6_injective : Function.Injective oddCharFin6 := by decide

theorem sum_oddCharFin6 : ∑ i : Fin 6, oddCharFin6 i = 0 := by decide

theorem sum_compl_oddCharFin6 (S : Finset (Fin 6)) :
    (∑ i ∈ Sᶜ, oddCharFin6 i) = ∑ i ∈ S, oddCharFin6 i := by
  have hadd := Finset.sum_add_sum_compl S oddCharFin6
  rw [sum_oddCharFin6] at hadd
  rw [← thetaChar2_add_cancel_left (∑ i ∈ S, oddCharFin6 i) (∑ i ∈ Sᶜ, oddCharFin6 i),
    hadd, add_zero]

/-- Canonical equivalence `Fin 6 ≃ OddThetaChar2`. -/
@[expose]
noncomputable def oddCharEquivFin6 : Fin 6 ≃ OddThetaChar2 :=
  Equiv.ofBijective (fun i => ⟨oddCharFin6 i, oddCharFin6_isOdd i⟩) <|
    (Fintype.bijective_iff_injective_and_card _).mpr
      ⟨fun _ _ h => oddCharFin6_injective (congrArg Subtype.val h),
        by rw [Fintype.card_fin, card_oddThetaChar2]⟩

@[simp]
theorem oddCharEquivFin6_apply_val (i : Fin 6) : (oddCharEquivFin6 i).1 = oddCharFin6 i := rfl

/-- The $10$ three-element subsets of `Fin 6` containing `0` (unordered $3 + 3$ partitions). -/
abbrev PartitionHalf6 : Type := { S : Finset (Fin 6) // S.card = 3 ∧ (0 : Fin 6) ∈ S }

/-- Finite set of all $10$ three-element subsets of `Fin 6` containing `0`. -/
@[expose]
def partitionHalf6Finset : Finset (Finset (Fin 6)) :=
  (Finset.powersetCard 3 (Finset.univ : Finset (Fin 6))).filter fun T => (0 : Fin 6) ∈ T

/-- Map a $3$-subset $S \subset \mathrm{Fin}\,6$ containing $0$ to
$\sum_{i \in S} \mathrm{odd}_{i}$. -/
@[expose]
def oddTripleToEven (S : PartitionHalf6) : EvenThetaChar2 :=
  ⟨∑ i ∈ S.1, oddCharFin6 i,
    (by decide : ∀ T ∈ partitionHalf6Finset, IsEvenThetaChar (∑ i ∈ T, oddCharFin6 i)) S.1
      (Finset.mem_filter.mpr
        ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, S.2.1⟩, S.2.2⟩)⟩

@[simp]
theorem oddTripleToEven_val (S : PartitionHalf6) :
    (oddTripleToEven S).1 = ∑ i ∈ S.1, oddCharFin6 i := rfl

/-- Canonical bijection between unordered $3 + 3$ partitions of `Fin 6` and the $10$ even
theta characteristics. -/
@[expose]
noncomputable def partitionHalf6EquivEven : PartitionHalf6 ≃ EvenThetaChar2 :=
  Equiv.ofBijective oddTripleToEven <| (Fintype.bijective_iff_injective_and_card _).mpr <| by
    refine ⟨fun S T hST => Subtype.ext ?_, ?_⟩
    · have h : ∀ A ∈ partitionHalf6Finset, ∀ B ∈ partitionHalf6Finset,
          (∑ i ∈ A, oddCharFin6 i) = (∑ i ∈ B, oddCharFin6 i) → A = B := by decide
      exact h S.1 (Finset.mem_filter.mpr
          ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, S.2.1⟩, S.2.2⟩)
        T.1 (Finset.mem_filter.mpr
          ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, T.2.1⟩, T.2.2⟩)
        (congrArg Subtype.val hST)
    · rw [card_evenThetaChar2]
      have hc : partitionHalf6Finset.card = 10 := by decide
      have heq : Fintype.card PartitionHalf6 = partitionHalf6Finset.card := by
        rw [Fintype.card_subtype]; congr 1; ext S; simp [partitionHalf6Finset]
      rw [heq, hc]

@[simp]
theorem sum_partitionHalf6EquivEven_symm (e : EvenThetaChar2) :
    ∑ i ∈ (partitionHalf6EquivEven.symm e).1, oddCharFin6 i = e.1 :=
  congrArg Subtype.val (partitionHalf6EquivEven.apply_symm_apply e)

/-- A syntheme of `Fin 6`: a partition of `Fin 6` into three disjoint pairs. -/
@[expose]
def IsSyntheme6 (P : Finset (Finset (Fin 6))) : Prop :=
  P.card = 3 ∧ (∀ e ∈ P, e.card = 2) ∧ (∀ e₁ ∈ P, ∀ e₂ ∈ P, e₁ ≠ e₂ → Disjoint e₁ e₂)

/-- Indexed enumeration of all $15$ synthemes on `Fin 6`. -/
@[expose]
def synthemeFin15 : Fin 15 → Finset (Finset (Fin 6))
  | 0 => {{0, 1}, {2, 3}, {4, 5}}
  | 1 => {{0, 1}, {2, 4}, {3, 5}}
  | 2 => {{0, 1}, {2, 5}, {3, 4}}
  | 3 => {{0, 2}, {1, 3}, {4, 5}}
  | 4 => {{0, 2}, {1, 4}, {3, 5}}
  | 5 => {{0, 2}, {1, 5}, {3, 4}}
  | 6 => {{0, 3}, {1, 2}, {4, 5}}
  | 7 => {{0, 3}, {1, 4}, {2, 5}}
  | 8 => {{0, 3}, {1, 5}, {2, 4}}
  | 9 => {{0, 4}, {1, 2}, {3, 5}}
  | 10 => {{0, 4}, {1, 3}, {2, 5}}
  | 11 => {{0, 4}, {1, 5}, {2, 3}}
  | 12 => {{0, 5}, {1, 2}, {3, 4}}
  | 13 => {{0, 5}, {1, 3}, {2, 4}}
  | 14 => {{0, 5}, {1, 4}, {2, 3}}

/-- The finite set of all $15$ synthemes on `Fin 6`. -/
@[expose]
def synthemes6 : Finset (Finset (Finset (Fin 6))) := Finset.univ.image synthemeFin15

theorem synthemeFin15_injective : Function.Injective synthemeFin15 := by decide

theorem card_synthemes6 : synthemes6.card = 15 := by
  rw [synthemes6, Finset.card_image_of_injective _ synthemeFin15_injective, Finset.card_univ,
    Fintype.card_fin]

@[simp]
theorem mem_synthemes6 {P : Finset (Finset (Fin 6))} : P ∈ synthemes6 ↔ IsSyntheme6 P := by
  constructor
  · intro hP; obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hP
    fin_cases i <;> exact ⟨by decide, by decide, fun e₁ h1 e₂ h2 hne =>
      Finset.disjoint_iff_inter_eq_empty.mpr ((by decide : ∀ x ∈ _, ∀ y ∈ _, x ≠ y →
        x ∩ y = ∅) e₁ h1 e₂ h2 hne)⟩
  · rintro ⟨hcard, hpair, hdisj⟩
    have hunion : P.biUnion (fun e => e) = Finset.univ := Finset.eq_univ_of_card _ <| by
      rw [Finset.card_biUnion (fun e₁ h1 e₂ h2 hne => hdisj e₁ h1 e₂ h2 hne),
        Finset.sum_const_nat hpair, hcard]; rfl
    obtain ⟨u, huP, h0u⟩ := Finset.mem_biUnion.mp (hunion.symm ▸ Finset.mem_univ (0 : Fin 6))
    obtain ⟨v, w, hvw, hP2⟩ := Finset.card_eq_two.mp (by rw [Finset.card_erase_of_mem huP, hcard])
    have hPeq : P = {u, v, w} := by rw [← Finset.insert_erase huP, hP2]
    have hvP : v ∈ P := by rw [hPeq]; simp
    have hwP : w ∈ P := by rw [hPeq]; simp
    have huv : u ≠ v := (Finset.ne_of_mem_erase (hP2 ▸ Finset.mem_insert_self v {w})).symm
    have huw : u ≠ w :=
      (Finset.ne_of_mem_erase (hP2 ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self w))).symm
    obtain ⟨b, hb⟩ := Finset.card_eq_one.mp (by rw [Finset.card_erase_of_mem h0u, hpair u huP])
    have huEq : u = {0, b} := by rw [← Finset.insert_erase h0u, hb]
    have h0b : (0 : Fin 6) ≠ b := (Finset.ne_of_mem_erase (hb ▸ Finset.mem_singleton_self b)).symm
    obtain ⟨c, d, hcd, hvEq⟩ := Finset.card_eq_two.mp (hpair v hvP)
    have hduv : u ∩ v = ∅ := Finset.disjoint_iff_inter_eq_empty.mp (hdisj u huP v hvP huv)
    have hcompl : w = Finset.univ \ (u ∪ v) := by
      have hduw := Finset.disjoint_iff_inter_eq_empty.mp (hdisj u huP w hwP huw)
      have hdvw := Finset.disjoint_iff_inter_eq_empty.mp (hdisj v hvP w hwP hvw)
      ext x
      have hx : x ∈ u ∨ x ∈ v ∨ x ∈ w := by
        have := hunion.symm ▸ Finset.mem_univ x; rw [hPeq] at this; simpa using this
      simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_union, not_or]
      exact ⟨fun hxw => ⟨fun hxu => absurd (hduw ▸ Finset.mem_inter.mpr ⟨hxu, hxw⟩) (by simp),
        fun hxv => absurd (hdvw ▸ Finset.mem_inter.mpr ⟨hxv, hxw⟩) (by simp)⟩,
        fun ⟨hxu, hxv⟩ => hx.elim (absurd · hxu) (·.elim (absurd · hxv) id)⟩
    rw [hPeq, hcompl, huEq, hvEq]; rw [huEq, hvEq] at hduv
    have hall : ∀ b c d : Fin 6, (0 ≠ b ∧ c ≠ d ∧ ({0, b} : Finset (Fin 6)) ∩ {c, d} = ∅) →
        ∃ i : Fin 15, ({({0, b} : Finset (Fin 6)), {c, d}, Finset.univ \ ({0, b} ∪ {c, d})} :
          Finset (Finset (Fin 6))) = synthemeFin15 i := by decide
    obtain ⟨i, hi⟩ := hall b c d ⟨h0b, hcd, hduv⟩
    exact Finset.mem_image.mpr ⟨i, Finset.mem_univ i, hi.symm⟩

/-- A Göpel subgroup (maximal isotropic / Lagrangian $2$-plane) in $\mathbb{F}_{2}^{4}$. -/
@[expose]
def IsGopelSubgroup (K : Finset ThetaChar2) : Prop :=
  K.card = 4 ∧ 0 ∈ K ∧ (∀ x ∈ K, ∀ y ∈ K, x + y ∈ K) ∧
    (∀ x ∈ K, ∀ y ∈ K, thetaWeilBit x y = 0)

instance : DecidablePred IsGopelSubgroup := fun K =>
  @instDecidableAnd _ _ (instDecidableEqNat K.card 4) <|
    @instDecidableAnd _ _ (Finset.decidableMem 0 K) <|
      @instDecidableAnd _ _
        (@Finset.decidableDforallFinset _ K _ fun _ _ =>
          @Finset.decidableDforallFinset _ K _ fun _ _ => Finset.decidableMem _ K)
        (@Finset.decidableDforallFinset _ K _ fun _ _ =>
          @Finset.decidableDforallFinset _ K _ fun _ _ => inferInstance)

/-- A Göpel tetrad: a $4$-element affine syzygetic subset closed under $a + b + c$. -/
@[expose]
def IsGopelTetrad (G : Finset ThetaChar2) : Prop :=
  G.card = 4 ∧ (∀ a ∈ G, ∀ b ∈ G, ∀ c ∈ G, a + b + c ∈ G) ∧
    (∀ a ∈ G, ∀ b ∈ G, ∀ c ∈ G, IsSyzygeticTriple a b c)

instance : DecidablePred IsGopelTetrad := fun G =>
  @instDecidableAnd _ _ (instDecidableEqNat G.card 4) <|
    @instDecidableAnd _ _
      (@Finset.decidableDforallFinset _ G _ fun _ _ =>
        @Finset.decidableDforallFinset _ G _ fun _ _ =>
          @Finset.decidableDforallFinset _ G _ fun _ _ => Finset.decidableMem _ G)
      (@Finset.decidableDforallFinset _ G _ fun _ _ =>
        @Finset.decidableDforallFinset _ G _ fun _ _ =>
          @Finset.decidableDforallFinset _ G _ fun _ _ => inferInstance)

/-- An even Göpel tetrad: a Göpel tetrad consisting solely of even theta characteristics. -/
@[expose]
def IsEvenGopelTetrad (G : Finset ThetaChar2) : Prop :=
  IsGopelTetrad G ∧ ∀ m ∈ G, IsEvenThetaChar m

/-- A mixed Göpel tetrad: a Göpel tetrad containing $2$ even and $2$ odd characteristics. -/
@[expose]
def IsMixedGopelTetrad (G : Finset ThetaChar2) : Prop :=
  IsGopelTetrad G ∧ (G.filter IsEvenThetaChar).card = 2

instance : DecidablePred IsEvenGopelTetrad := fun G =>
  @instDecidableAnd _ _ (inferInstanceAs (Decidable (IsGopelTetrad G)))
    (@Finset.decidableDforallFinset _ G _ fun _ _ => inferInstance)

instance : DecidablePred IsMixedGopelTetrad := fun G =>
  @instDecidableAnd _ _ (inferInstanceAs (Decidable (IsGopelTetrad G)))
    (instDecidableEqNat (G.filter IsEvenThetaChar).card 2)

/-- The Lagrangian Göpel subgroup $\{0\} \cup \{\sum_{i \in e} o_{i} : e \in P\}$ of a syntheme. -/
@[expose]
def synthemeToGopelSubgroup (P : Finset (Finset (Fin 6))) : Finset ThetaChar2 :=
  insert 0 (P.image fun e => ∑ i ∈ e, oddCharFin6 i)

theorem synthemeToGopelSubgroup_eq (P : Finset (Finset (Fin 6))) :
    synthemeToGopelSubgroup P = insert 0 (P.image fun e => ∑ i ∈ e, oddCharFin6 i) := rfl

/-- The difference set $\{a + b : a, b \in G\}$ of a Göpel tetrad (its underlying Göpel
subgroup). -/
@[expose]
def gopelSubgroupOf (G : Finset ThetaChar2) : Finset ThetaChar2 :=
  G.biUnion fun a => G.image (a + ·)

private def gopelSubgroupToSyntheme (K : Finset ThetaChar2) : Finset (Finset (Fin 6)) :=
  ((Finset.univ : Finset (Fin 6)).powersetCard 2).filter fun e => (∑ i ∈ e, oddCharFin6 i) ∈ K

private lemma gopelSubgroupToSyntheme_leftInv (i : Fin 15) :
    gopelSubgroupToSyntheme (synthemeToGopelSubgroup (synthemeFin15 i)) = synthemeFin15 i := by
  fin_cases i <;> decide

/-- The finite set of all $15$ Lagrangian Göpel subgroups of $\mathbb{F}_{2}^{4}$. -/
@[expose]
def gopelSubgroups : Finset (Finset ThetaChar2) :=
  Finset.univ.image fun i : Fin 15 => synthemeToGopelSubgroup (synthemeFin15 i)

theorem card_gopelSubgroups : gopelSubgroups.card = 15 := by
  have hinj : Function.Injective (fun i : Fin 15 => synthemeToGopelSubgroup (synthemeFin15 i)) :=
    fun i j h => synthemeFin15_injective <| by
      dsimp only at h
      rw [← gopelSubgroupToSyntheme_leftInv i, ← gopelSubgroupToSyntheme_leftInv j, h]
  rw [gopelSubgroups, Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]

@[simp]
theorem mem_gopelSubgroups {K : Finset ThetaChar2} : K ∈ gopelSubgroups ↔ IsGopelSubgroup K := by
  constructor
  · intro hK; obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hK; fin_cases i <;> decide
  · rintro ⟨hcard, h0, hadd, hweil⟩
    obtain ⟨x, y, z, hxy, _, _, hK3⟩ := Finset.card_eq_three.mp (show (K.erase 0).card = 3 by
      rw [Finset.card_erase_of_mem h0, hcard])
    have hxK : x ∈ K := Finset.mem_of_mem_erase (hK3 ▸ Finset.mem_insert_self x _)
    have hyK : y ∈ K :=
      Finset.mem_of_mem_erase (hK3 ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self y _))
    have hx0 : x ≠ 0 := Finset.ne_of_mem_erase (hK3 ▸ Finset.mem_insert_self x _)
    have hy0 : y ≠ 0 :=
      Finset.ne_of_mem_erase (hK3 ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self y _))
    have hxy_mem : x + y ∈ K.erase 0 := Finset.mem_erase.mpr
      ⟨fun h => hxy (by rw [← thetaChar2_add_cancel_right x y, h, zero_add]), hadd x hxK y hyK⟩
    rw [hK3] at hxy_mem
    have hz_eq : z = x + y := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hxy_mem
      rcases hxy_mem with h1 | h2 | h3
      · exact absurd (by rw [← thetaChar2_add_cancel_left x y, h1, thetaChar2_add_self]) hy0
      · exact absurd (by rw [← thetaChar2_add_cancel_right x y, h2, thetaChar2_add_self]) hx0
      · exact h3.symm
    rw [← Finset.insert_erase h0, hK3, hz_eq]
    have hall : ∀ u ∈ (Finset.univ : Finset ThetaChar2), ∀ v ∈ (Finset.univ : Finset ThetaChar2),
        (u ≠ 0 ∧ v ≠ 0 ∧ u ≠ v ∧ thetaWeilBit u v = 0) →
        ({0, u, v, u + v} : Finset ThetaChar2) ∈ gopelSubgroups := by decide
    exact hall x (Finset.mem_univ _) y (Finset.mem_univ _) ⟨hx0, hy0, hxy, hweil x hxK y hyK⟩

/-- Characterization of Göpel tetrads as cosets of Lagrangian Göpel subgroups. -/
theorem isGopelTetrad_iff_coset (G : Finset ThetaChar2) :
    IsGopelTetrad G ↔ ∃ m : ThetaChar2, ∃ K : Finset ThetaChar2,
      IsGopelSubgroup K ∧ G = K.image (m + ·) := by
  have hinj (m : ThetaChar2) : Function.Injective (fun x : ThetaChar2 => m + x) :=
    fun _ _ h => add_left_cancel h
  constructor
  · rintro ⟨hcard, hclosed, hsyz⟩
    obtain ⟨m, hm⟩ : G.Nonempty := Finset.card_pos.mp (by omega)
    refine ⟨m, G.image (m + ·), ⟨by rw [Finset.card_image_of_injective _ (hinj m), hcard],
      Finset.mem_image.mpr ⟨m, hm, thetaChar2_add_self m⟩, ?_, ?_⟩, ?_⟩
    · intro x hx y hy
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx; obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hy
      exact Finset.mem_image.mpr ⟨m + a + b, hclosed m hm a ha b hb, by
        rw [← add_assoc m (m + a), thetaChar2_add_cancel_left, thetaChar2_add_cancel_pair]⟩
    · intro x hx y hy
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx; obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hy
      have h := hsyz m hm a ha b hb; rwa [IsSyzygeticTriple, thetaTripleBit_eq_weil] at h
    · ext x; simp only [Finset.mem_image]
      exact ⟨fun hx => ⟨m + x, ⟨x, hx, rfl⟩, thetaChar2_add_cancel_left m x⟩,
        fun ⟨_, ⟨a, ha, rfl⟩, h⟩ => by rwa [← h, thetaChar2_add_cancel_left]⟩
  · rintro ⟨m, K, ⟨hKcard, _, hKadd, hKweil⟩, rfl⟩
    refine ⟨by rw [Finset.card_image_of_injective _ (hinj m), hKcard], ?_, ?_⟩
    · intro a ha b hb c hc
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp ha; obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hb
      obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hc
      refine Finset.mem_image.mpr ⟨x + y + z, hKadd _ (hKadd x hx y hy) z hz, ?_⟩
      calc m + (x + y + z) = (m + m) + (m + (x + y + z)) := by rw [thetaChar2_add_self, zero_add]
        _ = (m + x) + (m + y) + (m + z) := by abel
    · intro a ha b hb c hc
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp ha; obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hb
      obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hc
      rw [IsSyzygeticTriple, thetaTripleBit_eq_weil, thetaChar2_add_cancel_pair,
        thetaChar2_add_cancel_pair]
      exact hKweil _ (hKadd x hx y hy) _ (hKadd x hx z hz)

theorem gopelSubgroupOf_coset {K : Finset ThetaChar2} (m : ThetaChar2)
    (hK : IsGopelSubgroup K) : gopelSubgroupOf (K.image (m + ·)) = K := by
  ext z; simp only [gopelSubgroupOf, Finset.mem_biUnion, Finset.mem_image]
  refine ⟨?_, fun hz => ⟨m, ⟨0, hK.2.1, add_zero m⟩, m + z, ⟨z, hz, rfl⟩,
    thetaChar2_add_cancel_left m z⟩⟩
  rintro ⟨_, ⟨x, hx, rfl⟩, _, ⟨y, hy, rfl⟩, rfl⟩
  rw [thetaChar2_add_cancel_pair]; exact hK.2.2.1 x hx y hy

theorem add_mem_gopelSubgroupOf {G : Finset ThetaChar2} {a b : ThetaChar2}
    (ha : a ∈ G) (hb : b ∈ G) : a + b ∈ gopelSubgroupOf G :=
  Finset.mem_biUnion.mpr ⟨a, ha, Finset.mem_image.mpr ⟨b, hb, rfl⟩⟩

/-- Finite set of all $60$ Göpel tetrads in $\mathbb{F}_{2}^{4}$. -/
@[expose]
def gopelTetrads : Finset (Finset ThetaChar2) :=
  gopelSubgroups.biUnion fun K => Finset.univ.image fun m : ThetaChar2 => K.image (m + ·)

/-- The even Göpel tetrad associated to a syntheme $P$. -/
@[expose]
def synthemeToEvenGopel (P : Finset (Finset (Fin 6))) : Finset ThetaChar2 :=
  evenThetaChars.filter fun m =>
    ∃ S ∈ partitionHalf6Finset, (∀ e ∈ P, (S ∩ e).card = 1) ∧ ∑ i ∈ S, oddCharFin6 i = m

theorem mem_synthemeToEvenGopel_of_isSyntheme {P : Finset (Finset (Fin 6))} (hP : IsSyntheme6 P)
    {m : ThetaChar2} :
    m ∈ synthemeToEvenGopel P ↔ IsEvenThetaChar m ∧
      ∃ S : Finset (Fin 6), S.card = 3 ∧ (∀ e ∈ P, (S ∩ e).card = 1) ∧
        ∑ i ∈ S, oddCharFin6 i = m := by
  simp only [synthemeToEvenGopel, partitionHalf6Finset, Finset.mem_filter, mem_evenThetaChars,
    Finset.mem_powersetCard, Finset.subset_univ, true_and]
  refine ⟨fun ⟨he, S, ⟨hSc, _⟩, hSi, hSm⟩ => ⟨he, S, hSc, hSi, hSm⟩,
    fun ⟨he, S, hSc, hSi, hSm⟩ => ⟨he, ?_⟩⟩
  by_cases h0 : (0 : Fin 6) ∈ S
  · exact ⟨S, ⟨hSc, h0⟩, hSi, hSm⟩
  · refine ⟨Sᶜ, ⟨by rw [Finset.card_compl, Fintype.card_fin, hSc], Finset.mem_compl.mpr h0⟩,
      fun e heP => ?_, (sum_compl_oddCharFin6 S).trans hSm⟩
    have htot := Finset.card_inter_add_card_sdiff e S
    rw [Finset.inter_comm, hSi e heP, Finset.sdiff_eq_inter_compl, Finset.inter_comm,
      hP.2.1 e heP] at htot; omega

/-- Finite set of all $15$ even Göpel tetrads. -/
@[expose]
def evenGopelTetrads : Finset (Finset ThetaChar2) :=
  Finset.univ.image fun i : Fin 15 => synthemeToEvenGopel (synthemeFin15 i)

/-- Finite set of all $45$ mixed Göpel tetrads. -/
@[expose]
def mixedGopelTetrads : Finset (Finset ThetaChar2) := gopelTetrads.filter IsMixedGopelTetrad

private lemma gopelSubgroupOf_evenGopel (i : Fin 15) :
    gopelSubgroupOf (synthemeToEvenGopel (synthemeFin15 i)) =
      synthemeToGopelSubgroup (synthemeFin15 i) := by
  fin_cases i <;> decide

private lemma synthemeToEvenGopel_fin15_inj :
    Function.Injective (fun i : Fin 15 => synthemeToEvenGopel (synthemeFin15 i)) := fun i j h =>
  synthemeFin15_injective <| by
    dsimp only at h
    rw [← gopelSubgroupToSyntheme_leftInv i, ← gopelSubgroupToSyntheme_leftInv j,
      ← gopelSubgroupOf_evenGopel i, ← gopelSubgroupOf_evenGopel j, h]

@[simp]
theorem mem_gopelTetrads {G : Finset ThetaChar2} : G ∈ gopelTetrads ↔ IsGopelTetrad G := by
  rw [isGopelTetrad_iff_coset]
  simp only [gopelTetrads, mem_biUnion, mem_gopelSubgroups, mem_image, mem_univ, true_and]
  exact ⟨fun ⟨K, hK, m, hEq⟩ => ⟨m, K, hK, hEq.symm⟩, fun ⟨m, K, hK, hEq⟩ => ⟨K, hK, m, hEq.symm⟩⟩

/-- Exact count: each Göpel subgroup has $4$ cosets, giving $15 \times 4 = 60$ Göpel tetrads. -/
theorem card_gopelTetrads : gopelTetrads.card = 60 := by
  have hcoset : ∀ K ∈ gopelSubgroups, (Finset.univ.image fun m : ThetaChar2 =>
      K.image (m + ·)).card = 4 := by
    intro K hK; obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hK; fin_cases i <;> decide
  have hdisj : (gopelSubgroups : Set (Finset ThetaChar2)).PairwiseDisjoint
      (fun K => Finset.univ.image fun m : ThetaChar2 => K.image (m + ·)) := by
    intro K₁ hK₁ K₂ hK₂ hne
    change Disjoint _ _; rw [Finset.disjoint_left]
    intro G h1 h2
    obtain ⟨m₁, _, rfl⟩ := Finset.mem_image.mp h1; obtain ⟨m₂, _, hEq⟩ := Finset.mem_image.mp h2
    have hK : K₁ = K₂ := by
      rw [← gopelSubgroupOf_coset m₁ (mem_gopelSubgroups.mp hK₁), ← hEq,
        gopelSubgroupOf_coset m₂ (mem_gopelSubgroups.mp hK₂)]
    exact hne hK
  rw [gopelTetrads, Finset.card_biUnion hdisj, Finset.sum_const_nat hcoset, card_gopelSubgroups]

theorem card_evenGopelTetrads : evenGopelTetrads.card = 15 := by
  rw [evenGopelTetrads, Finset.card_image_of_injective _ synthemeToEvenGopel_fin15_inj,
    Finset.card_univ, Fintype.card_fin]

private lemma gopelSubgroup_maximal_isotropic (i : Fin 15) :
    ∀ d : ThetaChar2, (∀ x ∈ synthemeToGopelSubgroup (synthemeFin15 i), thetaWeilBit d x = 0) →
      d ∈ synthemeToGopelSubgroup (synthemeFin15 i) := by
  fin_cases i <;> decide

@[simp]
theorem mem_evenGopelTetrads {G : Finset ThetaChar2} :
    G ∈ evenGopelTetrads ↔ IsEvenGopelTetrad G := by
  have hsynEven : ∀ i : Fin 15, IsEvenGopelTetrad (synthemeToEvenGopel (synthemeFin15 i)) := by
    intro i; fin_cases i <;> decide
  constructor
  · intro hG; obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hG; exact hsynEven i
  · intro hG
    obtain ⟨m, K, hK, rfl⟩ := (isGopelTetrad_iff_coset G).mp hG.1
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp (mem_gopelSubgroups.mpr hK)
    set Ki := synthemeToGopelSubgroup (synthemeFin15 i)
    obtain ⟨m', K', hK', hGiEq⟩ :=
      (isGopelTetrad_iff_coset (synthemeToEvenGopel (synthemeFin15 i))).mp (hsynEven i).1
    have hK'eq : K' = Ki := by
      rw [← gopelSubgroupOf_coset m' hK', ← hGiEq, gopelSubgroupOf_evenGopel]
    subst hK'eq
    have hdiff : m + m' ∈ Ki := gopelSubgroup_maximal_isotropic i (m + m') fun x hx => by
      have h1 : thetaParityBit (m + x) = 0 := hG.2 _ (Finset.mem_image_of_mem _ hx)
      have h2 : thetaParityBit m = 0 := by
        have := hG.2 _ (Finset.mem_image_of_mem (m + ·) hK.2.1); rwa [add_zero] at this
      have h3 : thetaParityBit (m' + x) = 0 :=
        (hsynEven i).2 _ (hGiEq.symm ▸ Finset.mem_image_of_mem _ hx)
      have h4 : thetaParityBit m' = 0 := by
        have := (hsynEven i).2 _ (hGiEq.symm ▸ Finset.mem_image_of_mem (m' + ·) hK.2.1)
        rwa [add_zero] at this
      rw [thetaParityBit_add, h2, zero_add] at h1
      rw [thetaParityBit_add, h4, zero_add] at h3
      rw [thetaWeilBit_add_left]
      exact (by decide : ∀ q a b : ZMod 2, q + a = 0 → q + b = 0 → a + b = 0) _ _ _ h1 h3
    refine Finset.mem_image.mpr ⟨i, Finset.mem_univ i, ?_⟩
    rw [hGiEq]; ext z; simp only [Finset.mem_image]
    refine ⟨fun ⟨x, hx, hzx⟩ => ⟨m + m' + x, hK.2.2.1 _ hdiff x hx, by
        rw [← hzx, add_comm m m', add_assoc m' m x, add_left_comm m m',
          thetaChar2_add_cancel_left]⟩,
      fun ⟨x, hx, hzx⟩ => ⟨m + m' + x, hK.2.2.1 _ hdiff x hx, by
        rw [← hzx, add_comm m m', add_assoc m' m x, thetaChar2_add_cancel_left]⟩⟩

@[simp]
theorem mem_mixedGopelTetrads {G : Finset ThetaChar2} :
    G ∈ mixedGopelTetrads ↔ IsMixedGopelTetrad G := by
  simp only [mixedGopelTetrads, mem_filter, mem_gopelTetrads]
  exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨h.1, h⟩⟩

/-- Every Göpel tetrad is either all-even or mixed ($2$ even, $2$ odd); no all-odd Göpel tetrad
exists. -/
theorem gopelTetrad_parity_dichotomy {G : Finset ThetaChar2} (hG : IsGopelTetrad G) :
    IsEvenGopelTetrad G ∨ IsMixedGopelTetrad G := by
  obtain ⟨m, K, hK, rfl⟩ := (isGopelTetrad_iff_coset G).mp hG
  by_cases hconst : ∀ x ∈ K, thetaParityBit (m + x) = thetaParityBit m
  · rcases zmod2_cases (thetaParityBit m) with hm0 | hm1
    · left; refine ⟨hG, fun z hz => ?_⟩
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hz
      rw [IsEvenThetaChar, hconst x hx, hm0]
    · exfalso
      obtain ⟨a, ha⟩ := Finset.card_pos.mp (show 0 < (K.image (m + ·)).card by rw [hG.1]; decide)
      obtain ⟨b, hb⟩ := Finset.card_pos.mp (show 0 < ((K.image (m + ·)).erase a).card by
        rw [Finset.card_erase_of_mem ha, hG.1]; decide)
      obtain ⟨c, hc⟩ := Finset.card_pos.mp (show 0 < (((K.image (m + ·)).erase a).erase b).card by
        rw [Finset.card_erase_of_mem hb, Finset.card_erase_of_mem ha, hG.1]; decide)
      have hbG : b ∈ K.image (m + ·) := Finset.mem_of_mem_erase hb
      have hcG : c ∈ K.image (m + ·) := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hc)
      have hodd : ∀ z ∈ K.image (m + ·), z ∈ oddThetaChars := fun z hz => by
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hz
        rw [mem_oddThetaChars, IsOddThetaChar, hconst x hx, hm1]
      have hazy := oddThetaChars_isRosenhainSystem.2 a (hodd a ha) b (hodd b hbG) c (hodd c hcG)
        (Finset.ne_of_mem_erase hb).symm
        (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hc)).symm
        (Finset.ne_of_mem_erase hc).symm
      exact (isAzygeticTriple_iff_not_syzygetic a b c).mp hazy (hG.2.2 a ha b hbG c hcG)
  · right; push Not at hconst
    obtain ⟨x₀, hx₀, hne⟩ := hconst
    have hflip : ∀ z ∈ K.image (m + ·),
        (z + x₀ ∈ K.image (m + ·)) ∧ (IsEvenThetaChar (z + x₀) ↔ ¬ IsEvenThetaChar z) := by
      intro z hz; obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hz
      refine ⟨Finset.mem_image.mpr ⟨x + x₀, hK.2.2.1 x hx x₀ hx₀, by abel⟩, ?_⟩
      have hadd : thetaParityBit (m + x + x₀) =
          thetaParityBit (m + x) + (thetaParityBit (m + x₀) + thetaParityBit m) := by
        rw [thetaParityBit_add (m + x) x₀, thetaParityBit_add m x₀,
          thetaWeilBit_add_left m x x₀, hK.2.2.2 x hx x₀ hx₀, add_zero]
        exact (by decide : ∀ a b c d : ZMod 2, a + b + c = a + (d + b + c + d)) _ _ _ _
      have hd1 : thetaParityBit (m + x₀) + thetaParityBit m = 1 := by
        rcases zmod2_cases (thetaParityBit (m + x₀)) with h1 | h1 <;>
          rcases zmod2_cases (thetaParityBit m) with h2 | h2 <;> simp_all
      rw [IsEvenThetaChar, IsEvenThetaChar, hadd, hd1]
      rcases zmod2_cases (thetaParityBit (m + x)) with h1 | h1 <;> rw [h1] <;> decide
    have hcard_eq : ((K.image (m + ·)).filter IsEvenThetaChar).card =
        ((K.image (m + ·)).filter fun z => ¬ IsEvenThetaChar z).card :=
      Finset.card_bij (fun z _ => z + x₀)
        (fun z hz => Finset.mem_filter.mpr
          ⟨(hflip z (Finset.mem_filter.mp hz).1).1,
            mt (hflip z (Finset.mem_filter.mp hz).1).2.mp
              (not_not.mpr (Finset.mem_filter.mp hz).2)⟩)
        (fun _ _ _ _ h => add_right_cancel h)
        (fun z hz => ⟨z + x₀, Finset.mem_filter.mpr
          ⟨(hflip z (Finset.mem_filter.mp hz).1).1,
            (hflip z (Finset.mem_filter.mp hz).1).2.mpr (Finset.mem_filter.mp hz).2⟩,
          thetaChar2_add_cancel_right z x₀⟩)
    have hsum :=
      Finset.card_filter_add_card_filter_not (s := K.image (m + ·)) (p := IsEvenThetaChar)
    rw [hG.1] at hsum
    exact ⟨hG, by omega⟩

theorem card_mixedGopelTetrads : mixedGopelTetrads.card = 45 := by
  have hunion : evenGopelTetrads ∪ mixedGopelTetrads = gopelTetrads := by
    ext G; simp only [mem_union, mem_evenGopelTetrads, mem_mixedGopelTetrads, mem_gopelTetrads]
    exact ⟨fun h => h.elim (·.1) (·.1), gopelTetrad_parity_dichotomy⟩
  have hdisj : Disjoint evenGopelTetrads mixedGopelTetrads :=
    Finset.disjoint_left.mpr fun G hE hM => by
      rw [mem_evenGopelTetrads] at hE; rw [mem_mixedGopelTetrads] at hM
      have := hM.2; rw [Finset.filter_true_of_mem hE.2, hE.1.1] at this; omega
  have hsum := Finset.card_union_of_disjoint hdisj
  rw [hunion, card_gopelTetrads, card_evenGopelTetrads] at hsum; omega

/-- `synthemeToEvenGopel` maps synthemes bijectively onto the $15$ even Göpel tetrads. -/
theorem synthemeToEvenGopel_bijOn :
    Set.BijOn synthemeToEvenGopel (synthemes6 : Set (Finset (Finset (Fin 6))))
      (evenGopelTetrads : Set (Finset ThetaChar2)) :=
  ⟨fun _ hP => by
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hP
      exact Finset.mem_image_of_mem _ (Finset.mem_univ i),
    fun _ hP _ hQ hEq => by
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hP; obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hQ
      exact congrArg synthemeFin15 (synthemeToEvenGopel_fin15_inj hEq),
    fun _ hG => by
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hG
      exact ⟨synthemeFin15 i, Finset.mem_image_of_mem _ (Finset.mem_univ i), rfl⟩⟩

private lemma azygetic_four_basis {v₁ v₂ v₃ v₄ : ThetaChar2}
    (h12 : thetaWeilBit v₁ v₂ = 1) (h13 : thetaWeilBit v₁ v₃ = 1) (h14 : thetaWeilBit v₁ v₄ = 1)
    (h23 : thetaWeilBit v₂ v₃ = 1) (h24 : thetaWeilBit v₂ v₄ = 1) (h34 : thetaWeilBit v₃ v₄ = 1) :
    ∃ c : ThetaChar2,
      thetaParityBit c = 1 ∧ thetaParityBit (c + v₁) = 1 ∧ thetaParityBit (c + v₂) = 1 ∧
      thetaParityBit (c + v₃) = 1 ∧ thetaParityBit (c + v₄) = 1 ∧
      thetaParityBit (c + (v₁ + v₂ + v₃ + v₄)) = 1 ∧
      ∀ w : ThetaChar2, thetaWeilBit w v₁ = 1 → thetaWeilBit w v₂ = 1 →
        thetaWeilBit w v₃ = 1 → thetaWeilBit w v₄ = 1 → w = v₁ + v₂ + v₃ + v₄ := by
  let lin : ThetaChar2 → ThetaChar2 := fun a => a.1.1 • v₁ + a.1.2 • v₂ + a.2.1 • v₃ + a.2.2 • v₄
  have hpair : ∀ a : ThetaChar2,
      thetaWeilBit (lin a) v₁ = a.1.2 + a.2.1 + a.2.2 ∧
      thetaWeilBit (lin a) v₂ = a.1.1 + a.2.1 + a.2.2 ∧
      thetaWeilBit (lin a) v₃ = a.1.1 + a.1.2 + a.2.2 ∧
      thetaWeilBit (lin a) v₄ = a.1.1 + a.1.2 + a.2.1 := fun a => by
    refine ⟨?_, ?_, ?_, ?_⟩ <;>
      simp only [lin, thetaWeilBit_add_left, thetaWeilBit_smul_left, thetaWeilBit_self,
        h12, h13, h14, h23, h24, h34, thetaWeilBit_comm v₂ v₁, thetaWeilBit_comm v₃ v₁,
        thetaWeilBit_comm v₄ v₁, thetaWeilBit_comm v₃ v₂, thetaWeilBit_comm v₄ v₂,
        thetaWeilBit_comm v₄ v₃, mul_zero, mul_one, zero_add, add_zero]
  have hlin_inj : Function.Injective lin := fun a b hab =>
    (by decide : ∀ x y : ThetaChar2,
      (x.1.2 + x.2.1 + x.2.2 = y.1.2 + y.2.1 + y.2.2 ∧
       x.1.1 + x.2.1 + x.2.2 = y.1.1 + y.2.1 + y.2.2 ∧
       x.1.1 + x.1.2 + x.2.2 = y.1.1 + y.1.2 + y.2.2 ∧
       x.1.1 + x.1.2 + x.2.1 = y.1.1 + y.1.2 + y.2.1) → x = y) a b
      ⟨(hpair a).1.symm.trans ((congrArg (thetaWeilBit · v₁) hab).trans (hpair b).1),
       (hpair a).2.1.symm.trans ((congrArg (thetaWeilBit · v₂) hab).trans (hpair b).2.1),
       (hpair a).2.2.1.symm.trans ((congrArg (thetaWeilBit · v₃) hab).trans (hpair b).2.2.1),
       (hpair a).2.2.2.symm.trans ((congrArg (thetaWeilBit · v₄) hab).trans (hpair b).2.2.2)⟩
  have hlin_bij := (Fintype.bijective_iff_injective_and_card lin).mpr ⟨hlin_inj, rfl⟩
  let q1 := thetaParityBit v₁; let q2 := thetaParityBit v₂
  let q3 := thetaParityBit v₃; let q4 := thetaParityBit v₄
  let s := q1 + q2 + q3 + q4
  let c : ThetaChar2 := lin ((s + q1, s + q2), (s + q3, s + q4))
  have hcw : ∀ a b c' d : ZMod 2,
      (a + b + c' + d + b) + (a + b + c' + d + c') + (a + b + c' + d + d) = a ∧
      (a + b + c' + d + a) + (a + b + c' + d + c') + (a + b + c' + d + d) = b ∧
      (a + b + c' + d + a) + (a + b + c' + d + b) + (a + b + c' + d + d) = c' ∧
      (a + b + c' + d + a) + (a + b + c' + d + b) + (a + b + c' + d + c') = d := by decide
  have hc1 : thetaWeilBit c v₁ = q1 := (hpair _).1.trans (hcw q1 q2 q3 q4).1
  have hc2 : thetaWeilBit c v₂ = q2 := (hpair _).2.1.trans (hcw q1 q2 q3 q4).2.1
  have hc3 : thetaWeilBit c v₃ = q3 := (hpair _).2.2.1.trans (hcw q1 q2 q3 q4).2.2.1
  have hc4 : thetaWeilBit c v₄ = q4 := (hpair _).2.2.2.trans (hcw q1 q2 q3 q4).2.2.2
  have hqa : ∀ a : ThetaChar2,
      thetaParityBit (c + lin a) = thetaParityBit c +
        (a.1.1 * a.1.2 + a.1.1 * a.2.1 + a.1.1 * a.2.2 +
         a.1.2 * a.2.1 + a.1.2 * a.2.2 + a.2.1 * a.2.2) := fun a => by
    rw [thetaParityBit_add]
    simp only [lin, q1, q2, q3, q4, thetaParityBit_add, thetaParityBit_smul,
      thetaWeilBit_add_left, thetaWeilBit_add_right, thetaWeilBit_smul_left,
      thetaWeilBit_smul_right, h12, h13, h14, h23, h24, h34, hc1, hc2, hc3, hc4, mul_one]
    set L := a.1.1 * thetaParityBit v₁ + a.1.2 * thetaParityBit v₂ +
      a.2.1 * thetaParityBit v₃ + a.2.2 * thetaParityBit v₄
    calc thetaParityBit c +
          (a.1.1 * thetaParityBit v₁ + a.1.2 * thetaParityBit v₂ + a.1.2 * a.1.1 +
            a.2.1 * thetaParityBit v₃ + a.2.1 * (a.1.1 + a.1.2) +
            a.2.2 * thetaParityBit v₄ + a.2.2 * (a.1.1 + a.1.2 + a.2.1)) + L
        = thetaParityBit c + (a.1.1 * a.1.2 + a.1.1 * a.2.1 + a.1.1 * a.2.2 +
            a.1.2 * a.2.1 + a.1.2 * a.2.2 + a.2.1 * a.2.2) + (L + L) := by ring
      _ = _ := by rw [zmod2_add_self, add_zero]
  have hqc1 : thetaParityBit c = 1 := by
    rcases zmod2_cases (thetaParityBit c) with hqc | hqc
    · exfalso
      let T : Finset ThetaChar2 := Finset.univ.filter fun a =>
        a.1.1 * a.1.2 + a.1.1 * a.2.1 + a.1.1 * a.2.2 +
          a.1.2 * a.2.1 + a.1.2 * a.2.2 + a.2.1 * a.2.2 = 1
      have hTcard : T.card = 10 := by decide
      have himg : T.image (fun a => c + lin a) ⊆ oddThetaChars := fun y hy => by
        obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hy
        rw [mem_oddThetaChars, IsOddThetaChar, hqa a, hqc, zero_add]
        exact (Finset.mem_filter.mp ha).2
      have hle := Finset.card_le_card himg
      rw [Finset.card_image_of_injective _ (fun _ _ h => hlin_inj (add_left_cancel h)),
        hTcard, card_oddThetaChars] at hle; omega
    · exact hqc
  refine ⟨c, hqc1, ?_, ?_, ?_, ?_, ?_, fun w hw1 hw2 hw3 hw4 => ?_⟩
  · simpa [lin] using (hqa ((1, 0), (0, 0))).trans (by rw [hqc1]; decide)
  · simpa [lin] using (hqa ((0, 1), (0, 0))).trans (by rw [hqc1]; decide)
  · simpa [lin] using (hqa ((0, 0), (1, 0))).trans (by rw [hqc1]; decide)
  · simpa [lin] using (hqa ((0, 0), (0, 1))).trans (by rw [hqc1]; decide)
  · simpa [lin] using (hqa ((1, 1), (1, 1))).trans (by rw [hqc1]; decide)
  · obtain ⟨a, rfl⟩ := hlin_bij.surjective w
    have hall : ∀ b : ThetaChar2,
        (b.1.2 + b.2.1 + b.2.2 = 1 ∧ b.1.1 + b.2.1 + b.2.2 = 1 ∧
         b.1.1 + b.1.2 + b.2.2 = 1 ∧ b.1.1 + b.1.2 + b.2.1 = 1) → b = ((1, 1), (1, 1)) := by decide
    rw [hall a ⟨(hpair a).1 ▸ hw1, (hpair a).2.1 ▸ hw2, (hpair a).2.2.1 ▸ hw3,
      (hpair a).2.2.2 ▸ hw4⟩]; simp [lin]

/-- Every Rosenhain fundamental system is a unique translate of `oddThetaChars`. -/
theorem isRosenhainSystem_iff_mem_rosenhainSystems (F : Finset ThetaChar2) :
    IsRosenhainSystem F ↔ F ∈ rosenhainSystems := by
  constructor
  · rintro ⟨hcard, hazy⟩
    obtain ⟨a₀, ha₀⟩ : F.Nonempty := Finset.card_pos.mp (by omega)
    let F' : Finset ThetaChar2 := F.image (a₀ + ·)
    have hF'card : F'.card = 6 := by
      rw [Finset.card_image_of_injective _ (fun _ _ h => add_left_cancel h), hcard]
    have h0F' : (0 : ThetaChar2) ∈ F' := Finset.mem_image.mpr ⟨a₀, ha₀, thetaChar2_add_self a₀⟩
    let S := F'.erase 0
    have hScard : S.card = 5 := by rw [Finset.card_erase_of_mem h0F', hF'card]
    have hSw : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → thetaWeilBit x y = 1 := fun x hx y hy hxy => by
      obtain ⟨b, hb, hbx⟩ := Finset.mem_image.mp (Finset.mem_of_mem_erase hx)
      obtain ⟨c, hc, hcy⟩ := Finset.mem_image.mp (Finset.mem_of_mem_erase hy)
      have htr := hazy a₀ ha₀ b hb c hc
        (fun h => Finset.ne_of_mem_erase hx (hbx ▸ h ▸ thetaChar2_add_self a₀))
        (fun h => Finset.ne_of_mem_erase hy (hcy ▸ h ▸ thetaChar2_add_self a₀))
        (fun h => hxy (by rw [← hbx, ← hcy, h]))
      rwa [IsAzygeticTriple, thetaTripleBit_eq_weil, hbx, hcy] at htr
    obtain ⟨v₁, hv₁⟩ := Finset.card_pos.mp (show 0 < S.card by omega)
    obtain ⟨v₂, hv₂⟩ := Finset.card_pos.mp (show 0 < (S.erase v₁).card by
      rw [Finset.card_erase_of_mem hv₁, hScard]; omega)
    obtain ⟨v₃, hv₃⟩ := Finset.card_pos.mp (show 0 < ((S.erase v₁).erase v₂).card by
      rw [Finset.card_erase_of_mem hv₂, Finset.card_erase_of_mem hv₁, hScard]; omega)
    obtain ⟨v₄, hv₄⟩ := Finset.card_pos.mp (show 0 < (((S.erase v₁).erase v₂).erase v₃).card by
      rw [Finset.card_erase_of_mem hv₃, Finset.card_erase_of_mem hv₂,
        Finset.card_erase_of_mem hv₁, hScard]; omega)
    have hv2S := Finset.mem_of_mem_erase hv₂
    have hv3S := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hv₃)
    have hv4S := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hv₄))
    obtain ⟨c, hc0, hc1, hc2, hc3, hc4, hc5, huniq⟩ := azygetic_four_basis
      (hSw v₁ hv₁ v₂ hv2S (Finset.ne_of_mem_erase hv₂).symm)
      (hSw v₁ hv₁ v₃ hv3S (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hv₃)).symm)
      (hSw v₁ hv₁ v₄ hv4S
        (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hv₄))).symm)
      (hSw v₂ hv2S v₃ hv3S (Finset.ne_of_mem_erase hv₃).symm)
      (hSw v₂ hv2S v₄ hv4S (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hv₄)).symm)
      (hSw v₃ hv3S v₄ hv4S (Finset.ne_of_mem_erase hv₄).symm)
    have hsub : F'.image (c + ·) ⊆ oddThetaChars := fun y hy => by
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
      rw [mem_oddThetaChars, IsOddThetaChar]
      by_cases hx0 : x = 0; · subst hx0; simpa using hc0
      have hxS : x ∈ S := Finset.mem_erase.mpr ⟨hx0, hx⟩
      by_cases h1x : x = v₁; · subst h1x; exact hc1
      by_cases h2x : x = v₂; · subst h2x; exact hc2
      by_cases h3x : x = v₃; · subst h3x; exact hc3
      by_cases h4x : x = v₄; · subst h4x; exact hc4
      rw [huniq x (hSw x hxS v₁ hv₁ h1x) (hSw x hxS v₂ hv2S h2x)
        (hSw x hxS v₃ hv3S h3x) (hSw x hxS v₄ hv4S h4x)]; exact hc5
    have hEq : F'.image (c + ·) = oddThetaChars := Finset.eq_of_subset_of_card_le hsub
      (by rw [Finset.card_image_of_injective _ (fun _ _ h => add_left_cancel h), hF'card,
        card_oddThetaChars])
    refine Finset.mem_image.mpr ⟨a₀ + c, Finset.mem_univ _, ?_⟩
    ext x; rw [← hEq]; simp only [F', Finset.mem_image]
    refine ⟨fun ⟨_, ⟨_, ⟨b, hb, rfl⟩, rfl⟩, h⟩ => ?_, fun hx =>
      ⟨c + (a₀ + x), ⟨a₀ + x, ⟨x, hx, rfl⟩, rfl⟩, by
        rw [add_assoc a₀ c, thetaChar2_add_cancel_left c, thetaChar2_add_cancel_left a₀]⟩⟩
    rw [← h, add_assoc a₀ c, thetaChar2_add_cancel_left c, thetaChar2_add_cancel_left a₀]; exact hb
  · intro hF; obtain ⟨m, _, rfl⟩ := Finset.mem_image.mp hF
    exact translate_oddThetaChars_isRosenhainSystem m

end

end PaperLib.NumberTheory.Automorphic.SiegelThreefold
