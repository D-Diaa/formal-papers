module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Int.Interval
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.ToLin

import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Admissible Discrete Branching Multiplicities for Corank-1 Unitary Pairs
Finite-multiplicity Blattner-alternating branching theory of discrete cohomologically induced
modules $A_{\mathfrak{b}}(\lambda)$ under corank-1 unitary restriction
$U(p_0 + 1, q_0) \downarrow U(p_0, q_0)$ in compatible chambers (Kobayashi 1998, Gross-Prasad 1992):
1. Dominant unitary signatures, contragredient duality, Harish-Chandra $\rho$-shifts, parity-coset
   order isomorphism, and equivalence of Gelfand-Tsetlin / Pieri and Harish-Chandra interlacing.
2. Affine Weyl dot-action, Weyl alternants, $\{0, 1\}$-step determinants, and compact multiplicity
   one for $U(p_0 + 1) \downarrow U(p_0)$ and product unitary pairs.
3. Contingency-matrix Kostant partition function and corank-1 symmetric-algebra convolution.
4. Koszul exterior-algebra alternating inversion, unipotent filtration operators, and Blattner's
   $K$-multiplicity formula with lowest-$K$-type multiplicity one.
5. Compatible holomorphic/anti-holomorphic chambers, multiplicity-free discrete branching
   $m \in \{0, 1\}$, formal-character filtrations, and corank-1 / corank-2 sharpness witnesses.
-/

@[expose] public section

namespace RepresentationTheory.RealReductive.AdmissibleBranchMult

/-! ### Dominant Unitary Signatures and Shifted Harish-Chandra Coordinates -/
/-- Dominant highest-weight signature `a : Fin m → ℤ` for $U(m)$ (`i ≤ j → a j ≤ a i`). -/
def IsDominantSig {m : ℕ} (a : Fin m → ℤ) : Prop := ∀ i j : Fin m, i ≤ j → a j ≤ a i
/-- Decidability of unitary highest-weight dominance on `Fin m → ℤ`. -/
scoped instance instDecidableDominantSig {m : ℕ} (a : Fin m → ℤ) : Decidable (IsDominantSig a) :=
  inferInstanceAs (Decidable (∀ i j : Fin m, i ≤ j → a j ≤ a i))
/-- Unitary signature dominance coincides with `Antitone` on `Fin m → ℤ`. -/
theorem isDominantSig_iff_antitone {m : ℕ} (a : Fin m → ℤ) : IsDominantSig a ↔ Antitone a :=
  Iff.rfl
/-- Adjacent-coordinate characterization of dominance on `Fin (n + 1) → ℤ`. -/
theorem isDominantSig_succ_iff {n : ℕ} (a : Fin (n + 1) → ℤ) :
    IsDominantSig a ↔ ∀ i : Fin n, a i.succ ≤ a i.castSucc := Fin.antitone_iff_succ_le
/-- Contragredient dual signature `i ↦ -a i.rev` of `a : Fin m → ℤ`. -/
def dualSig {m : ℕ} (a : Fin m → ℤ) : Fin m → ℤ := fun i ↦ -a i.rev
/-- Coordinate evaluation of `dualSig`. -/
@[scoped simp] theorem dualSig_apply {m : ℕ} (a : Fin m → ℤ) (i : Fin m) :
    dualSig a i = -a i.rev := rfl
/-- Contragredient signature duality is involutive on `Fin m → ℤ`. -/
@[scoped simp] theorem dualSig_dualSig {m : ℕ} (a : Fin m → ℤ) : dualSig (dualSig a) = a :=
  funext fun i ↦ by rw [dualSig_apply, dualSig_apply, Fin.rev_rev, neg_neg]
/-- Contragredient duality preserves unitary signature dominance. -/
theorem isDominantSig_dualSig {m : ℕ} {a : Fin m → ℤ} (ha : IsDominantSig a) :
    IsDominantSig (dualSig a) := fun i j hij ↦ by
  rw [dualSig_apply, dualSig_apply]
  exact Int.neg_le_neg (ha j.rev i.rev (Fin.rev_anti hij))
/-- Integer staircase shift `i ↦ a i - i` converting weak decrease into strict decrease. -/
def intRhoShift {m : ℕ} (a : Fin m → ℤ) : Fin m → ℤ := fun i ↦ a i - (i : ℤ)
/-- Coordinate evaluation of `intRhoShift`. -/
@[scoped simp] theorem intRhoShift_apply {m : ℕ} (a : Fin m → ℤ) (i : Fin m) :
    intRhoShift a i = a i - (i : ℤ) := rfl
/-- A unitary weight tuple is dominant iff `intRhoShift a` is strictly decreasing. -/
theorem strictAnti_intRhoShift_iff {m : ℕ} (a : Fin m → ℤ) :
    StrictAnti (intRhoShift a) ↔ IsDominantSig a := by
  refine ⟨fun hs i j hij ↦ ?_, fun ha i j hlt ↦ ?_⟩
  · have hstep : ∀ (k : ℕ) (hk : k < m), i.val ≤ k → a ⟨k, hk⟩ ≤ a i := fun k ↦ by
      induction k with
      | zero => exact fun hk hik ↦ by rw [(Fin.ext (Nat.le_zero.mp hik) : i = ⟨0, hk⟩)]
      | succ k ih =>
        intro hk hik
        rcases eq_or_lt_of_le hik with heq | hlt
        · rw [(Fin.ext heq : i = ⟨k + 1, hk⟩)]
        · have hk' : k < m := Nat.lt_of_succ_lt hk
          have hadj := hs (Fin.lt_def.mpr (Nat.lt_succ_self k) : (⟨k, hk'⟩ : Fin m) < ⟨k + 1, hk⟩)
          simp only [intRhoShift_apply] at hadj
          exact le_trans (by omega) (ih hk' (Nat.lt_succ_iff.mp hlt))
    exact hstep j.val j.isLt (Fin.le_def.mp hij)
  · have hle := ha i j (le_of_lt hlt)
    have hij_val : i.val < j.val := Fin.lt_def.mp hlt
    simp only [intRhoShift_apply]
    omega
/-- Doubled compact Harish-Chandra parameter `2 * a i + m - 1 - 2 * i`. -/
def rhoDoubled {m : ℕ} (a : Fin m → ℤ) : Fin m → ℤ := fun i ↦ 2 * a i + (m : ℤ) - 1 - 2 * (i : ℤ)
/-- Coordinate evaluation of `rhoDoubled`. -/
@[scoped simp] theorem rhoDoubled_apply {m : ℕ} (a : Fin m → ℤ) (i : Fin m) :
    rhoDoubled a i = 2 * a i + (m : ℤ) - 1 - 2 * (i : ℤ) := rfl
/-- Simplified formula `2 * a i + n - 2 * i` for `rhoDoubled` on `Fin (n + 1) → ℤ`. -/
theorem rhoDoubled_succ_apply {n : ℕ} (a : Fin (n + 1) → ℤ) (i : Fin (n + 1)) :
    rhoDoubled a i = 2 * a i + (n : ℤ) - 2 * (i : ℤ) := by
  rw [rhoDoubled_apply]
  push_cast
  ring
/-- Parity congruence `rhoDoubled a i ≡ m - 1 (mod 2)` separating consecutive unitary ranks. -/
theorem rhoDoubled_parity {m : ℕ} (a : Fin m → ℤ) (i : Fin m) :
    (rhoDoubled a i - (m : ℤ) + 1) % 2 = 0 := by
  rw [rhoDoubled_apply]
  omega
/-- Contragredient anti-symmetry `rhoDoubled (dualSig a) i = -rhoDoubled a i.rev`. -/
theorem rhoDoubled_dualSig {m : ℕ} (a : Fin m → ℤ) (i : Fin m) :
    rhoDoubled (dualSig a) i = -rhoDoubled a i.rev := by
  rw [rhoDoubled_apply, dualSig_apply, rhoDoubled_apply]
  have hrev : (i.rev : ℕ) + (i : ℕ) + 1 = m := by
    have hi : (i : ℕ) < m := i.isLt
    rw [Fin.val_rev]
    omega
  have hrev_int : ((i.rev : ℕ) : ℤ) + (i : ℤ) + 1 = (m : ℤ) := by exact_mod_cast hrev
  linarith
/-- Dominance of `a` is equivalent to strict decrease of `rhoDoubled a`. -/
theorem strictAnti_rhoDoubled_iff {m : ℕ} (a : Fin m → ℤ) :
    StrictAnti (rhoDoubled a) ↔ IsDominantSig a := by
  rw [← strictAnti_intRhoShift_iff]
  refine ⟨fun hs i j hlt ↦ ?_, fun hs i j hlt ↦ ?_⟩
  · have hlt' := hs hlt
    simp only [rhoDoubled_apply, intRhoShift_apply] at hlt' ⊢
    omega
  · have hlt' := hs hlt
    simp only [rhoDoubled_apply, intRhoShift_apply] at hlt' ⊢
    omega
/-- Order-preserving bijection (`OrderIso`) onto the `(m - 1) mod 2` coset via `rhoDoubled`. -/
def rhoCosetOrderIso (m : ℕ) :
    (Fin m → ℤ) ≃o { A : Fin m → ℤ // ∀ i : Fin m, (A i - (m : ℤ) + 1) % 2 = 0 } where
  toFun a := ⟨rhoDoubled a, rhoDoubled_parity a⟩
  invFun A i := (A.val i - (m : ℤ) + 1 + 2 * (i : ℤ)) / 2
  left_inv a := funext fun i ↦ by
    simp only [rhoDoubled_apply]
    omega
  right_inv A := Subtype.ext (funext fun i ↦ by
    have hpar := A.property i
    simp only [rhoDoubled_apply]
    omega)
  map_rel_iff' {a₁ a₂} := ⟨fun h i ↦ by
    have hi : rhoDoubled a₁ i ≤ rhoDoubled a₂ i := h i
    simp only [rhoDoubled_apply] at hi
    linarith, fun h i ↦ by
    have hi := h i
    change 2 * a₁ i + (m : ℤ) - 1 - 2 * (i : ℤ) ≤ 2 * a₂ i + (m : ℤ) - 1 - 2 * (i : ℤ)
    linarith⟩
/-- Half-integer Harish-Chandra coordinate `(2 * a i + m - 1 - 2 * i) / 2` in `[CharZero R]`. -/
def rhoHalfCoord (R : Type*) [Field R] [CharZero R] {m : ℕ} (a : Fin m → ℤ) (i : Fin m) : R :=
  (rhoDoubled a i : R) * ((Units.mk0 (2 : R) two_ne_zero)⁻¹ : Rˣ)
/-- Doubling `rhoHalfCoord` in characteristic zero recovers `rhoDoubled`. -/
theorem two_mul_rhoHalfCoord (R : Type*) [Field R] [CharZero R] {m : ℕ}
    (a : Fin m → ℤ) (i : Fin m) : 2 * rhoHalfCoord R a i = (rhoDoubled a i : R) := by
  rw [rhoHalfCoord, Units.val_inv_eq_inv_val, Units.val_mk0, mul_comm, mul_assoc,
    inv_mul_cancel₀ two_ne_zero, mul_one]
/-- Explicit formula `(2 * a i + n - 2 * i) / 2` for `rhoHalfCoord` on `Fin (n + 1) → ℤ`. -/
theorem rhoHalfCoord_succ (R : Type*) [Field R] [CharZero R] {n : ℕ}
    (a : Fin (n + 1) → ℤ) (i : Fin (n + 1)) :
    rhoHalfCoord R a i = (2 * (a i : R) + (n : R) - 2 * (i : R)) / 2 := by
  rw [rhoHalfCoord, Units.val_inv_eq_inv_val, Units.val_mk0, ← div_eq_mul_inv,
    rhoDoubled_succ_apply]
  push_cast
  ring

/-! ### Gelfand-Tsetlin and Dual-Pieri Interlacing vs. Strict Harish-Chandra Interlacing -/
/-- Non-strict Gelfand-Tsetlin interlacing `a_0 ≥ b_0 ≥ a_1 ≥ … ≥ b_{n-1} ≥ a_n`. -/
def InterlacesSig {n : ℕ} (a : Fin (n + 1) → ℤ) (b : Fin n → ℤ) : Prop :=
  ∀ j : Fin n, b j ≤ a j.castSucc ∧ a j.succ ≤ b j
/-- Decidability of `InterlacesSig`. -/
scoped instance instDecidableInterlacesSig {n : ℕ} (a : Fin (n + 1) → ℤ) (b : Fin n → ℤ) :
    Decidable (InterlacesSig a b) :=
  inferInstanceAs (Decidable (∀ j : Fin n, b j ≤ a j.castSucc ∧ a j.succ ≤ b j))
/-- Strict Harish-Chandra parameter interlacing `A_0 > B_0 > A_1 > … > B_{n-1} > A_n`. -/
def StrictInterlaces {n : ℕ} (A : Fin (n + 1) → ℤ) (B : Fin n → ℤ) : Prop :=
  ∀ j : Fin n, B j < A j.castSucc ∧ A j.succ < B j
/-- Decidability of `StrictInterlaces`. -/
scoped instance instDecidableStrictInterlaces {n : ℕ} (A : Fin (n + 1) → ℤ) (B : Fin n → ℤ) :
    Decidable (StrictInterlaces A B) :=
  inferInstanceAs (Decidable (∀ j : Fin n, B j < A j.castSucc ∧ A j.succ < B j))
/-- Any Gelfand-Tsetlin interlacing witness `InterlacesSig a b` forces `a` to be dominant. -/
theorem isDominantSig_of_interlaces {n : ℕ} {a : Fin (n + 1) → ℤ} {b : Fin n → ℤ}
    (h : InterlacesSig a b) : IsDominantSig a :=
  (isDominantSig_succ_iff a).mpr fun j ↦ (h j).2.trans (h j).1
/-- Equivalence between `InterlacesSig a b` and `StrictInterlaces (rhoDoubled a) (rhoDoubled b)`. -/
theorem interlacesSig_iff_strictHC {n : ℕ} (a : Fin (n + 1) → ℤ) (b : Fin n → ℤ) :
    InterlacesSig a b ↔ StrictInterlaces (rhoDoubled a) (rhoDoubled b) := by
  refine ⟨fun h j ↦ ?_, fun h j ↦ ?_⟩
  · obtain ⟨h₁, h₂⟩ := h j
    simp only [rhoDoubled_succ_apply, rhoDoubled_apply, Fin.val_castSucc, Fin.val_succ,
      Nat.cast_add, Nat.cast_one]
    omega
  · obtain ⟨h₁, h₂⟩ := h j
    simp only [rhoDoubled_succ_apply, rhoDoubled_apply, Fin.val_castSucc, Fin.val_succ,
      Nat.cast_add, Nat.cast_one] at h₁ h₂
    omega
/-- Equivalence between `InterlacesSig a b` and strict interlacing of `rhoHalfCoord R`. -/
theorem interlacesSig_iff_rhoHalf (R : Type*) [Field R] [LinearOrder R] [IsStrictOrderedRing R]
    {n : ℕ} (a : Fin (n + 1) → ℤ) (b : Fin n → ℤ) :
    InterlacesSig a b ↔ ∀ j : Fin n,
      rhoHalfCoord R b j < rhoHalfCoord R a j.castSucc ∧
        rhoHalfCoord R a j.succ < rhoHalfCoord R b j := by
  rw [interlacesSig_iff_strictHC]
  simp only [rhoHalfCoord, Units.val_inv_eq_inv_val, Units.val_mk0, ← div_eq_mul_inv]
  refine ⟨fun h j ↦ ⟨div_lt_div_of_pos_right (by exact_mod_cast (h j).1) two_pos,
    div_lt_div_of_pos_right (by exact_mod_cast (h j).2) two_pos⟩, fun h j ↦ ?_⟩
  obtain ⟨h₁, h₂⟩ := h j
  rw [div_lt_div_iff_of_pos_right two_pos] at h₁ h₂
  exact ⟨Int.cast_lt.mp h₁, Int.cast_lt.mp h₂⟩
/-- Contragredient invariance of Gelfand-Tsetlin interlacing. -/
theorem interlacesSig_dualSig_iff {n : ℕ} (a : Fin (n + 1) → ℤ) (b : Fin n → ℤ) :
    InterlacesSig (dualSig a) (dualSig b) ↔ InterlacesSig a b := by
  have fwd : ∀ {x : Fin (n + 1) → ℤ} {y : Fin n → ℤ},
      InterlacesSig x y → InterlacesSig (dualSig x) (dualSig y) := fun hxy j ↦ by
    simp only [dualSig_apply]
    exact ⟨Fin.rev_castSucc j ▸ Int.neg_le_neg (hxy j.rev).2,
      Fin.rev_succ j ▸ Int.neg_le_neg (hxy j.rev).1⟩
  exact ⟨fun h ↦ by simpa [dualSig_dualSig] using fwd h, fwd⟩
/-- Transverse dual-Pieri horizontal-strip interlacing on `Fin q₀ → ℤ`. -/
def PieriInterlaces {q₀ : ℕ} (β δ : Fin q₀ → ℤ) : Prop :=
  (∀ j : Fin q₀, δ j ≤ β j) ∧
    ∀ (k : ℕ) (hk : k + 1 < q₀), β ⟨k + 1, hk⟩ ≤ δ ⟨k, Nat.lt_of_succ_lt hk⟩
/-- Decidability of `PieriInterlaces`. -/
scoped instance instDecidablePieriInterlaces {q₀ : ℕ} (β δ : Fin q₀ → ℤ) :
    Decidable (PieriInterlaces β δ) :=
  decidable_of_iff ((∀ j : Fin q₀, δ j ≤ β j) ∧ ∀ i j : Fin q₀, i.val + 1 = j.val → β j ≤ δ i)
    ⟨fun ⟨h₁, h₂⟩ ↦ ⟨h₁, fun k hk ↦ h₂ ⟨k, Nat.lt_of_succ_lt hk⟩ ⟨k + 1, hk⟩ rfl⟩,
      fun ⟨h₁, h₂⟩ ↦ ⟨h₁, fun i j hij ↦
        (Fin.ext hij.symm : j = ⟨i.val + 1, hij ▸ j.isLt⟩) ▸ h₂ i.val (hij ▸ j.isLt)⟩⟩
/-- Contragredient symmetry `PieriInterlaces (dualSig δ) (dualSig β) ↔ PieriInterlaces β δ`. -/
theorem pieriInterlaces_dualSig_iff {q₀ : ℕ} (β δ : Fin q₀ → ℤ) :
    PieriInterlaces (dualSig δ) (dualSig β) ↔ PieriInterlaces β δ := by
  have fwd : ∀ {x y : Fin q₀ → ℤ},
      PieriInterlaces x y → PieriInterlaces (dualSig y) (dualSig x) := by
    rintro x y ⟨h₁, h₂⟩
    refine ⟨fun j ↦ Int.neg_le_neg (h₁ j.rev), fun k hk ↦ ?_⟩
    simp only [dualSig_apply]
    let j₁ : Fin q₀ := ⟨k + 1, hk⟩
    have hrev_lt : j₁.rev.val + 1 < q₀ := by
      simp only [j₁, Fin.val_rev]
      omega
    have hj₀ : (⟨k, Nat.lt_of_succ_lt hk⟩ : Fin q₀).rev = ⟨j₁.rev.val + 1, hrev_lt⟩ := Fin.ext (by
      simp only [j₁, Fin.val_rev]
      omega)
    exact hj₀ ▸ Int.neg_le_neg (h₂ j₁.rev.val hrev_lt)
  exact ⟨fun h ↦ by simpa [dualSig_dualSig] using fwd h, fwd⟩
/-- Strict Harish-Chandra Pieri interlacing `A_0 > B_0 > A_1 > … > A_{q₀-1} > B_{q₀-1}`. -/
def StrictPieri {q₀ : ℕ} (A B : Fin q₀ → ℤ) : Prop :=
  (∀ j : Fin q₀, B j < A j) ∧
    ∀ (k : ℕ) (hk : k + 1 < q₀), A ⟨k + 1, hk⟩ < B ⟨k, Nat.lt_of_succ_lt hk⟩
/-- Decidability of `StrictPieri`. -/
scoped instance instDecidableStrictPieri {q₀ : ℕ} (A B : Fin q₀ → ℤ) :
    Decidable (StrictPieri A B) :=
  decidable_of_iff ((∀ j : Fin q₀, B j < A j) ∧ ∀ i j : Fin q₀, i.val + 1 = j.val → A j < B i)
    ⟨fun ⟨h₁, h₂⟩ ↦ ⟨h₁, fun k hk ↦ h₂ ⟨k, Nat.lt_of_succ_lt hk⟩ ⟨k + 1, hk⟩ rfl⟩,
      fun ⟨h₁, h₂⟩ ↦ ⟨h₁, fun i j hij ↦
        (Fin.ext hij.symm : j = ⟨i.val + 1, hij ▸ j.isLt⟩) ▸ h₂ i.val (hij ▸ j.isLt)⟩⟩

/-! ### Weyl Affine Dot-Action, Alternants, and Step-Matrix Determinants -/
/-- Affine Weyl dot-action `(w · μ)_i = μ (w.symm i) - w.symm i + i` on `Fin m → ℤ`. -/
def weylDot {m : ℕ} (w : Equiv.Perm (Fin m)) (μ : Fin m → ℤ) : Fin m → ℤ :=
  fun i ↦ μ (w.symm i) - (w.symm i : ℤ) + (i : ℤ)
/-- Coordinate evaluation of `weylDot`. -/
@[scoped simp] theorem weylDot_apply {m : ℕ} (w : Equiv.Perm (Fin m)) (μ : Fin m → ℤ) (i : Fin m) :
    weylDot w μ i = μ (w.symm i) - (w.symm i : ℤ) + (i : ℤ) := rfl
/-- Identity law `1 · μ = μ` for `weylDot`. -/
@[scoped simp] theorem weylDot_one {m : ℕ} (μ : Fin m → ℤ) : weylDot 1 μ = μ :=
  funext fun i ↦ sub_add_cancel (μ i) (i : ℤ)
/-- Associativity `u · (v · μ) = (u * v) · μ` of `weylDot`. -/
theorem weylDot_mul {m : ℕ} (u v : Equiv.Perm (Fin m)) (μ : Fin m → ℤ) :
    weylDot u (weylDot v μ) = weylDot (u * v) μ := funext fun i ↦ by
  simp only [weylDot_apply, Equiv.Perm.mul_def, Equiv.symm_trans_apply]
  ring
/-- The affine Weyl dot-action permutes `intRhoShift` via `w.symm`. -/
theorem intRhoShift_weylDot {m : ℕ} (w : Equiv.Perm (Fin m)) (μ : Fin m → ℤ) (i : Fin m) :
    intRhoShift (weylDot w μ) i = intRhoShift μ (w.symm i) := by
  rw [intRhoShift_apply, weylDot_apply, intRhoShift_apply]
  ring
/-- Preservation of total coordinate sum under `weylDot`. -/
theorem sum_weylDot {m : ℕ} (w : Equiv.Perm (Fin m)) (μ : Fin m → ℤ) :
    ∑ i : Fin m, weylDot w μ i = ∑ i : Fin m, μ i := by
  have h₁ := Equiv.sum_comp w.symm μ
  have h₂ := Equiv.sum_comp w.symm (fun j : Fin m ↦ (j : ℤ))
  simp only [weylDot_apply, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  linarith
private theorem id_le_of_strictMono_perm {m : ℕ} (u : Equiv.Perm (Fin m))
    (hu : StrictMono u) (i : Fin m) : i ≤ u i := by
  have hstep : ∀ (k : ℕ) (hk : k < m), k ≤ (u ⟨k, hk⟩).val := fun k ↦ by
    induction k with
    | zero => exact fun hk ↦ Nat.zero_le (u ⟨0, hk⟩).val
    | succ k ih =>
      intro hk
      have hprev := ih (Nat.lt_of_succ_lt hk)
      have hlt := Fin.lt_def.mp (hu (Fin.lt_def.mpr (Nat.lt_succ_self k) :
        (⟨k, Nat.lt_of_succ_lt hk⟩ : Fin m) < ⟨k + 1, hk⟩))
      omega
  exact Fin.le_def.mpr (hstep i.val i.isLt)
/-- If `α` and `μ` are dominant and `w · μ = α`, then `w = 1` and `μ = α`. -/
theorem eq_one_of_weylDot_eq {m : ℕ} {w : Equiv.Perm (Fin m)} {α μ : Fin m → ℤ}
    (hα : IsDominantSig α) (hμ : IsDominantSig μ) (hw : weylDot w μ = α) : w = 1 ∧ μ = α := by
  have hsα := (strictAnti_intRhoShift_iff α).mpr hα
  have hsμ := (strictAnti_intRhoShift_iff μ).mpr hμ
  have hmono_inv : StrictMono w.symm := fun i j hij ↦ hsμ.lt_iff_gt.mp (by
    rw [← intRhoShift_weylDot, ← intRhoShift_weylDot, hw]
    exact hsα hij)
  have hmono_w : StrictMono w := fun i j hij ↦ by
    by_contra hge
    rcases eq_or_lt_of_le (le_of_not_gt hge) with heq | hlt
    · exact absurd (w.injective heq) (ne_of_gt hij)
    · have hlt' := hmono_inv hlt
      rw [w.symm_apply_apply, w.symm_apply_apply] at hlt'
      exact lt_asymm hij hlt'
  have hw_eq : w = 1 := Equiv.ext fun i ↦ le_antisymm
    (by simpa using id_le_of_strictMono_perm w.symm hmono_inv (w i))
    (id_le_of_strictMono_perm w hmono_w i)
  subst hw_eq
  exact ⟨rfl, (weylDot_one μ).symm.trans hw⟩
/-- Weyl alternant matrix `((z_j)^{e_i})` associated to `e : Fin m → ℕ` and `z : Fin m → R`. -/
def weylAltMatrix {R : Type*} [CommRing R] {m : ℕ} (e : Fin m → ℕ) (z : Fin m → R) :
    Matrix (Fin m) (Fin m) R := Matrix.of fun i j ↦ (z j) ^ (e i)
/-- Determinant expansion of `weylAltMatrix` as the alternating Weyl character numerator sum. -/
theorem det_weylAltMatrix {R : Type*} [CommRing R] {m : ℕ} (e : Fin m → ℕ) (z : Fin m → R) :
    (weylAltMatrix e z).det =
      ∑ w : Equiv.Perm (Fin m), Equiv.Perm.sign w • ∏ i : Fin m, (z i) ^ (e (w i)) := by
  rw [Matrix.det_apply]
  rfl
/-- Dual-Pieri `{0, 1}`-step matrix `L(β, δ)` with entry `1` when `δ_j - j ≤ β_i - i`. -/
def pieriStepMat {q₀ : ℕ} (β δ : Fin q₀ → ℤ) : Matrix (Fin q₀) (Fin q₀) ℤ :=
  Matrix.of fun i j ↦ if intRhoShift δ j ≤ intRhoShift β i then 1 else 0
/-- Alternating Weyl-sum formula for `(pieriStepMat β δ).det`. -/
theorem det_pieriStepMat_eq_sum {q₀ : ℕ} (β δ : Fin q₀ → ℤ) :
    (pieriStepMat β δ).det = ∑ w : Equiv.Perm (Fin q₀),
      Equiv.Perm.sign w • ∏ i : Fin q₀, (if (weylDot w δ) i ≤ β i then (1 : ℤ) else 0) := by
  rw [Matrix.det_apply]
  refine Finset.sum_congr rfl fun w _ ↦ congrArg (Equiv.Perm.sign w • ·) ?_
  refine (Finset.prod_congr rfl fun j _ ↦ ?_).trans
    (Equiv.prod_comp w fun i : Fin q₀ ↦ if (weylDot w δ) i ≤ β i then (1 : ℤ) else 0)
  simp only [pieriStepMat, Matrix.of_apply]
  refine if_congr ?_ rfl rfl
  rw [intRhoShift_apply, intRhoShift_apply, weylDot_apply, w.symm_apply_apply]
  omega
private theorem det_eq_zero_of_lowerLeft_zero {m : ℕ} (M : Matrix (Fin m) (Fin m) ℤ)
    (k : Fin m) (hzero : ∀ i j : Fin m, k ≤ i → j ≤ k → M i j = 0) : M.det = 0 := by
  rw [Matrix.det_apply]
  refine Finset.sum_eq_zero fun w _ ↦ ?_
  have hex : ∃ j : Fin m, j ≤ k ∧ k ≤ w j := by
    by_contra hall
    push Not at hall
    let S := Finset.univ.filter fun j : Fin m ↦ j ≤ k
    let T := Finset.univ.filter fun i : Fin m ↦ i < k
    have himg : S.image w ⊆ T := fun x hx ↦ by
      rcases Finset.mem_image.mp hx with ⟨j, hjS, rfl⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hall j (Finset.mem_filter.mp hjS).2⟩
    have hlt : T.card < S.card := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
      ⟨fun x hx ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_of_lt (Finset.mem_filter.mp hx).2⟩,
        fun heq ↦ by
          have hkS : k ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ k, le_rfl⟩
          rw [← heq] at hkS
          exact lt_irrefl k (Finset.mem_filter.mp hkS).2⟩)
    have hle : S.card ≤ T.card :=
      Finset.card_image_of_injective S w.injective ▸ Finset.card_le_card himg
    omega
  obtain ⟨j₀, hj₀, hwj₀⟩ := hex
  have hprod : (∏ i : Fin m, M (w i) i) = 0 :=
    Finset.prod_eq_zero (Finset.mem_univ j₀) (hzero (w j₀) j₀ hwj₀ hj₀)
  rw [hprod, smul_zero]
/-- When `β` is dominant and `PieriInterlaces β δ` holds, `(pieriStepMat β δ).det = 1`. -/
theorem det_pieriStepMat_of_pieri {q₀ : ℕ} {β δ : Fin q₀ → ℤ}
    (hβ : IsDominantSig β) (hp : PieriInterlaces β δ) : (pieriStepMat β δ).det = 1 := by
  have htri : (pieriStepMat β δ).IsUpperTriangular := fun i j hij ↦ by
    have hij_val : j.val < i.val := Fin.lt_def.mp hij
    have hk : j.val + 1 < q₀ := Nat.lt_of_le_of_lt (Nat.succ_le_of_lt hij_val) i.isLt
    have hstep : β ⟨j.val + 1, hk⟩ ≤ δ j := hp.2 j.val hk
    have hβ_le := hβ ⟨j.val + 1, hk⟩ i (Fin.le_def.mpr (Nat.succ_le_of_lt hij_val))
    simp only [pieriStepMat, Matrix.of_apply]
    exact ite_eq_right_iff.mpr fun hc ↦ absurd hc (by
      rw [intRhoShift_apply, intRhoShift_apply]
      omega)
  rw [Matrix.det_of_isUpperTriangular htri]
  refine Finset.prod_eq_one fun i _ ↦ ?_
  have hdi := hp.1 i
  simp only [pieriStepMat, Matrix.of_apply]
  exact ite_eq_left_iff.mpr fun hc ↦ absurd (by
    rw [intRhoShift_apply, intRhoShift_apply]
    omega) hc
/-- When `β, δ` are dominant and `PieriInterlaces β δ` fails, `(pieriStepMat β δ).det = 0`. -/
theorem det_pieriStepMat_of_not_pieri {q₀ : ℕ} {β δ : Fin q₀ → ℤ}
    (hβ : IsDominantSig β) (hδ : IsDominantSig δ) (hnp : ¬ PieriInterlaces β δ) :
    (pieriStepMat β δ).det = 0 := by
  have hsβ := (strictAnti_intRhoShift_iff β).mpr hβ
  have hsδ := (strictAnti_intRhoShift_iff δ).mpr hδ
  by_cases hdiag : ∀ j : Fin q₀, δ j ≤ β j
  · let bad := Finset.univ.filter fun i : Fin q₀ ↦ ∃ hi : i.val + 1 < q₀, δ i < β ⟨i.val + 1, hi⟩
    have hbad_ne : bad.Nonempty := by
      by_contra hem
      rw [Finset.not_nonempty_iff_eq_empty] at hem
      refine hnp ⟨hdiag, fun k hk ↦ le_of_not_gt fun hlt ↦ ?_⟩
      have hm : (⟨k, Nat.lt_of_succ_lt hk⟩ : Fin q₀) ∈ bad :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨hk, hlt⟩⟩
      rw [hem] at hm
      exact Finset.notMem_empty _ hm
    let k₀ := bad.min' hbad_ne
    obtain ⟨hk₀_lt, hk₀_fail⟩ := (Finset.mem_filter.mp (bad.min'_mem hbad_ne)).2
    let k₁ : Fin q₀ := ⟨k₀.val + 1, hk₀_lt⟩
    have hk₁_val : k₁.val = k₀.val + 1 := rfl
    have hne_row : k₀ ≠ k₁ := fun heq ↦ by
      have hv := congrArg Fin.val heq
      omega
    refine Matrix.det_zero_of_row_eq hne_row (funext fun j ↦ ?_)
    simp only [pieriStepMat, Matrix.of_apply]
    have hβ_lt : intRhoShift β k₁ < intRhoShift β k₀ := hsβ (Fin.lt_def.mpr (by omega))
    rcases lt_or_ge j k₀ with hjk | hjk
    · have hjv : j.val < k₀.val := Fin.lt_def.mp hjk
      obtain ⟨m₀, hm₀⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k₀.val ≠ 0)
      let km : Fin q₀ := ⟨m₀, by omega⟩
      have hkm_lt : km < k₀ := Fin.lt_def.mpr (Nat.lt_of_lt_of_eq (Nat.lt_succ_self m₀) hm₀.symm)
      have hkm_not : km ∉ bad := fun hm ↦ not_le_of_gt hkm_lt (bad.min'_le km hm)
      have hkm_succ : km.val + 1 < q₀ := by
        have hk₀_b := k₀.isLt
        change m₀ + 1 < q₀
        omega
      have hk₀_eq : (⟨km.val + 1, hkm_succ⟩ : Fin q₀) = k₀ := Fin.ext hm₀.symm
      have hprev : β k₀ ≤ δ km := hk₀_eq ▸ le_of_not_gt fun hlt ↦
        hkm_not (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨hkm_succ, hlt⟩⟩)
      have hδ_le : δ km ≤ δ j := hδ j km (Fin.le_def.mpr (Nat.le_of_lt_succ (hm₀ ▸ hjv)))
      have h₁ : ¬ (intRhoShift δ j ≤ intRhoShift β k₀) := by
        simp only [intRhoShift_apply]
        have hkm_v : km.val = m₀ := rfl
        omega
      exact if_congr (iff_of_false h₁ (by omega)) rfl rfl
    · have hδ_le := hsδ.antitone hjk
      have hk₀_f : δ k₀ < β k₁ := hk₀_fail
      have hk_le : intRhoShift δ k₀ ≤ intRhoShift β k₁ := by
        rw [intRhoShift_apply, intRhoShift_apply, hk₁_val]
        push_cast
        omega
      exact if_congr (iff_of_true (hδ_le.trans (hk_le.trans hβ_lt.le))
        (hδ_le.trans hk_le)) rfl rfl
  · push Not at hdiag
    obtain ⟨k, hk⟩ := hdiag
    refine det_eq_zero_of_lowerLeft_zero (pieriStepMat β δ) k fun i j hik hjk ↦ ?_
    have h₁ := hsβ.antitone hik
    have h₂ := hsδ.antitone hjk
    have h₃ : intRhoShift β k < intRhoShift δ k := by
      simp only [intRhoShift_apply]
      omega
    simp only [pieriStepMat, Matrix.of_apply]
    exact ite_eq_right_iff.mpr fun hc ↦ absurd hc (by omega)
/-- Exact `{0, 1}` evaluation of `(pieriStepMat β δ).det` for dominant signatures `β, δ`. -/
theorem det_pieriStepMat_eq_ite {q₀ : ℕ} {β δ : Fin q₀ → ℤ}
    (hβ : IsDominantSig β) (hδ : IsDominantSig δ) :
    (pieriStepMat β δ).det = if PieriInterlaces β δ then 1 else 0 :=
  if hp : PieriInterlaces β δ then
    (det_pieriStepMat_of_pieri hβ hp).trans (ite_eq_left_iff.mpr fun hc ↦ absurd hp hc).symm
  else
    (det_pieriStepMat_of_not_pieri hβ hδ hp).trans (ite_eq_right_iff.mpr fun hc ↦ absurd hc hp).symm
/-- Compact corank-1 Kostant step matrix `C(α, γ)` of size `(p₀ + 1) × (p₀ + 1)`. -/
def compactStepMat {p₀ : ℕ} (α : Fin (p₀ + 1) → ℤ) (γ : Fin p₀ → ℤ) :
    Matrix (Fin (p₀ + 1)) (Fin (p₀ + 1)) ℤ :=
  Matrix.of fun i j ↦ Fin.lastCases 1 (fun k ↦ if intRhoShift γ k ≤ intRhoShift α i then 1 else 0) j
/-- Alternating Weyl-Kostant branching sum representation of `(compactStepMat α γ).det`. -/
theorem det_compactStepMat_eq_sum {p₀ : ℕ} (α : Fin (p₀ + 1) → ℤ) (γ : Fin p₀ → ℤ) :
    (compactStepMat α γ).det = ∑ w : Equiv.Perm (Fin (p₀ + 1)), Equiv.Perm.sign w •
      ∏ k : Fin p₀, (if γ k ≤ (weylDot w.symm α) k.castSucc then (1 : ℤ) else 0) := by
  rw [Matrix.det_apply]
  refine Finset.sum_congr rfl fun w _ ↦ congrArg (Equiv.Perm.sign w • ·) ?_
  rw [Fin.prod_univ_castSucc]
  simp only [compactStepMat, Matrix.of_apply, Fin.lastCases_last, Fin.lastCases_castSucc, mul_one]
  refine Finset.prod_congr rfl fun k _ ↦ if_congr ?_ rfl rfl
  rw [intRhoShift_apply, intRhoShift_apply, weylDot_apply, Equiv.symm_symm, Fin.val_castSucc]
  omega
/-- Reduction of `compactStepMat α γ` to `pieriStepMat` via last-coordinate padding. -/
theorem compactStepMat_eq_pieri {p₀ : ℕ} {α : Fin (p₀ + 1) → ℤ} (hα : IsDominantSig α)
    (γ : Fin p₀ → ℤ) : compactStepMat α γ = pieriStepMat α (Fin.lastCases (α (Fin.last p₀)) γ) := by
  ext i j
  simp only [compactStepMat, pieriStepMat, Matrix.of_apply]
  rcases Fin.eq_castSucc_or_eq_last j with ⟨k, rfl⟩ | rfl
  · simp [intRhoShift_apply]
  · simp only [Fin.lastCases_last, intRhoShift_apply, Fin.val_last]
    have hle := hα i (Fin.last p₀) (Fin.le_last i)
    have hiv : i.val ≤ p₀ := Fin.le_last i
    exact (ite_eq_left_iff.mpr fun hc ↦ absurd (by omega) hc).symm
/-- When `InterlacesSig α γ` holds, `(compactStepMat α γ).det = 1`. -/
theorem det_compactStepMat_of_interlaces {p₀ : ℕ} {α : Fin (p₀ + 1) → ℤ} {γ : Fin p₀ → ℤ}
    (hi : InterlacesSig α γ) : (compactStepMat α γ).det = 1 := by
  have hα := isDominantSig_of_interlaces hi
  rw [compactStepMat_eq_pieri hα γ]
  refine det_pieriStepMat_of_pieri hα ⟨fun j ↦ ?_, fun k hk ↦ ?_⟩
  · rcases Fin.eq_castSucc_or_eq_last j with ⟨r, rfl⟩ | rfl
    · simpa using (hi r).1
    · simp
  · let kf : Fin p₀ := ⟨k, Nat.succ_lt_succ_iff.mp hk⟩
    have hc : (⟨k, Nat.lt_of_succ_lt hk⟩ : Fin (p₀ + 1)) = kf.castSucc := rfl
    rw [hc]
    dsimp only
    rw [Fin.lastCases_castSucc]
    exact (hi kf).2
/-- Exact `{0, 1}` evaluation of `(compactStepMat α γ).det` for dominant signatures `α, γ`. -/
theorem det_compactStepMat_eq_ite {p₀ : ℕ} {α : Fin (p₀ + 1) → ℤ} {γ : Fin p₀ → ℤ}
    (hα : IsDominantSig α) (hγ : IsDominantSig γ) :
    (compactStepMat α γ).det = if InterlacesSig α γ then 1 else 0 := by
  by_cases hi : InterlacesSig α γ
  · exact (det_compactStepMat_of_interlaces hi).trans
      (ite_eq_left_iff.mpr fun hc ↦ absurd hi hc).symm
  · rw [ite_eq_right_iff.mpr fun hc ↦ absurd hc hi]
    rcases p₀ with _ | m
    · exact absurd (fun j ↦ nomatch j) hi
    · let lastIdx : Fin (m + 1) := Fin.last m
      by_cases htail : α (Fin.last (m + 1)) ≤ γ lastIdx
      · let γPad : Fin (m + 2) → ℤ := Fin.lastCases (α (Fin.last (m + 1))) γ
        have hpad_dom : IsDominantSig γPad := (isDominantSig_succ_iff γPad).mpr fun k ↦ by
          rcases Fin.eq_castSucc_or_eq_last k with ⟨r, rfl⟩ | rfl
          · have hs : r.castSucc.succ = r.succ.castSucc := rfl
            rw [hs]
            simp only [γPad, Fin.lastCases_castSucc]
            exact hγ r.castSucc r.succ Fin.castSucc_lt_succ.le
          · have hs : (Fin.last m).succ = Fin.last (m + 1) := rfl
            rw [hs]
            simp only [γPad, Fin.lastCases_last, Fin.lastCases_castSucc]
            exact htail
        have hnp : ¬ PieriInterlaces α γPad := fun ⟨h₁, h₂⟩ ↦ hi fun k ↦ by
          have h₂' : α k.succ ≤ γPad k.castSucc := h₂ k.val (Nat.succ_lt_succ k.isLt)
          exact ⟨by simpa [γPad] using h₁ k.castSucc, by simpa [γPad] using h₂'⟩
        rw [compactStepMat_eq_pieri hα γ]
        exact det_pieriStepMat_of_not_pieri hα hpad_dom hnp
      · push Not at htail
        rw [← Matrix.det_transpose]
        have hcol_ne : lastIdx.castSucc ≠ Fin.last (m + 1) := fun heq ↦ by
          have hv := congrArg Fin.val heq
          simp only [Fin.val_castSucc, Fin.val_last, lastIdx] at hv
          omega
        refine Matrix.det_zero_of_row_eq hcol_ne (funext fun i ↦ ?_)
        simp only [Matrix.transpose_apply, compactStepMat, Matrix.of_apply,
          Fin.lastCases_castSucc, Fin.lastCases_last]
        have hle := hα i _ (Fin.le_last i)
        have hiv : i.val ≤ m + 1 := Fin.le_last i
        exact ite_eq_left_iff.mpr fun hc ↦ absurd (by
          rw [intRhoShift_apply, intRhoShift_apply]
          have hlv : lastIdx.val = m := rfl
          rw [hlv]
          omega) hc
/-- Compact corank-1 Weyl-Kostant branching multiplicity for $U(p_0 + 1) \downarrow U(p_0)$. -/
def compactBranchMult {p₀ : ℕ} (α : Fin (p₀ + 1) → ℤ) (γ : Fin p₀ → ℤ) : ℤ :=
  (compactStepMat α γ).det
/-- Compact product branching multiplicity for `(U(p₀ + 1) × U(q₀), U(p₀) × U(q₀))`. -/
def compactProdMult {p₀ q₀ : ℕ}
    (α : Fin (p₀ + 1) → ℤ) (β : Fin q₀ → ℤ) (γ : Fin p₀ → ℤ) (δ : Fin q₀ → ℤ) : ℤ :=
  if β = δ then compactBranchMult α γ else 0
/-- Compact corank-1 multiplicity one for dominant signatures `α, γ`. -/
theorem compactBranchMult_bounds_and_iff {p₀ : ℕ} {α : Fin (p₀ + 1) → ℤ} {γ : Fin p₀ → ℤ}
    (hα : IsDominantSig α) (hγ : IsDominantSig γ) :
    0 ≤ compactBranchMult α γ ∧ compactBranchMult α γ ≤ 1 ∧
      (compactBranchMult α γ = 1 ↔ StrictInterlaces (rhoDoubled α) (rhoDoubled γ)) := by
  rw [compactBranchMult, det_compactStepMat_eq_ite hα hγ, ← interlacesSig_iff_strictHC]
  exact if hi : InterlacesSig α γ then by simp [hi] else by simp [hi]
/-- Compact product restriction is multiplicity-free (`0 ≤ m ≤ 1`) via interlacing and `β = δ`. -/
theorem compactProdMult_bounds_and_iff {p₀ q₀ : ℕ}
    {α : Fin (p₀ + 1) → ℤ} {β : Fin q₀ → ℤ} {γ : Fin p₀ → ℤ} {δ : Fin q₀ → ℤ}
    (hα : IsDominantSig α) (hγ : IsDominantSig γ) :
    0 ≤ compactProdMult α β γ δ ∧ compactProdMult α β γ δ ≤ 1 ∧
      (compactProdMult α β γ δ = 1 ↔ β = δ ∧ InterlacesSig α γ) := by
  rw [compactProdMult, compactBranchMult, det_compactStepMat_eq_ite hα hγ]
  by_cases hβδ : β = δ
  · exact if hi : InterlacesSig α γ then by simp [hβδ, hi] else by simp [hβδ, hi]
  · simp [hβδ]

/-! ### Noncompact Kostant Partition Matrices and Corank-1 Factorization -/
/-- Row-sum weight vector `i ↦ ∑ j, M i j` of `M : Matrix (Fin p) (Fin q) ℕ`. -/
def rowWeight {p q : ℕ} (M : Matrix (Fin p) (Fin q) ℕ) : Fin p → ℤ :=
  fun i ↦ ∑ j : Fin q, (M i j : ℤ)
/-- Column-sum weight vector `j ↦ ∑ i, M i j` of `M : Matrix (Fin p) (Fin q) ℕ`. -/
def colWeight {p q : ℕ} (M : Matrix (Fin p) (Fin q) ℕ) : Fin q → ℤ :=
  fun j ↦ ∑ i : Fin p, (M i j : ℤ)
/-- Central-character balance `∑ i, rowWeight M i = ∑ j, colWeight M j`. -/
theorem sum_rowWeight_eq_sum_colWeight {p q : ℕ} (M : Matrix (Fin p) (Fin q) ℕ) :
    ∑ i : Fin p, rowWeight M i = ∑ j : Fin q, colWeight M j := Finset.sum_comm
/-- Finite set of noncompact partition matrices `M` with `rowWeight M = ξ` and `colWeight M = η`. -/
def kostantFinset {p q : ℕ} (ξ : Fin p → ℤ) (η : Fin q → ℤ) : Finset (Matrix (Fin p) (Fin q) ℕ) :=
  (((Fintype.piFinset fun _ : Fin p × Fin q ↦
      Finset.range ((∑ i : Fin p, (ξ i).natAbs) + 1)).image
    fun f ↦ Matrix.of fun i j ↦ f (i, j))).filter fun M ↦ rowWeight M = ξ ∧ colWeight M = η
/-- Exact membership characterization of `kostantFinset ξ η`. -/
@[scoped simp] theorem mem_kostantFinset_iff {p q : ℕ} {ξ : Fin p → ℤ} {η : Fin q → ℤ}
    {M : Matrix (Fin p) (Fin q) ℕ} :
    M ∈ kostantFinset ξ η ↔ rowWeight M = ξ ∧ colWeight M = η := by
  unfold kostantFinset
  rw [Finset.mem_filter]
  refine ⟨fun h ↦ h.2, fun ⟨hξ, hη⟩ ↦ ⟨Finset.mem_image.mpr ⟨fun ij ↦ M ij.1 ij.2, ?_, ?_⟩, hξ, hη⟩⟩
  · rw [Fintype.mem_piFinset]
    intro ij
    have hle_row : (M ij.1 ij.2 : ℤ) ≤ ξ ij.1 := hξ ▸
      Finset.single_le_sum (fun k _ ↦ Int.natCast_nonneg (M ij.1 k)) (Finset.mem_univ ij.2)
    have hle_sum : (ξ ij.1).natAbs ≤ ∑ k : Fin p, (ξ k).natAbs :=
      Finset.single_le_sum (f := fun k : Fin p ↦ (ξ k).natAbs)
        (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ ij.1)
    exact Finset.mem_range.mpr (by omega)
  · ext i j
    rfl
/-- Kostant noncompact partition multiplicity `𝒫_{p, q}(ξ, η)` in `S(𝔲 ∩ 𝔭_ℂ)`. -/
def kostantPartNum {p q : ℕ} (ξ : Fin p → ℤ) (η : Fin q → ℤ) : ℕ := (kostantFinset ξ η).card
/-- Zero-weight evaluation `𝒫_{p, q}(0, 0) = 1`. -/
theorem kostantPartNum_zero (p q : ℕ) : kostantPartNum (0 : Fin p → ℤ) (0 : Fin q → ℤ) = 1 := by
  unfold kostantPartNum
  have heq : kostantFinset (0 : Fin p → ℤ) (0 : Fin q → ℤ) = {0} := Finset.ext fun M ↦ by
    rw [mem_kostantFinset_iff, Finset.mem_singleton]
    refine ⟨fun ⟨hξ, _⟩ ↦ Matrix.ext fun i j ↦ ?_, fun h0 ↦ h0 ▸
      ⟨funext fun _ ↦ by simp [rowWeight], funext fun _ ↦ by simp [colWeight]⟩⟩
    simpa using (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ Int.natCast_nonneg (M i k)).mp
      (congrFun hξ i) j (Finset.mem_univ j)
  rw [heq, Finset.card_singleton]
/-- Vanishing of `kostantPartNum ξ η` whenever some column sum `η j` is negative. -/
theorem kostantPartNum_eq_zero_of_neg_col {p q : ℕ} {ξ : Fin p → ℤ} {η : Fin q → ℤ}
    {j : Fin q} (hj : η j < 0) : kostantPartNum ξ η = 0 := by
  unfold kostantPartNum
  refine Finset.card_eq_zero.mpr (Finset.eq_empty_iff_forall_notMem.mpr fun M hM ↦ ?_)
  have hnn : 0 ≤ η j := (mem_kostantFinset_iff.mp hM).2 ▸
    Finset.sum_nonneg fun i _ ↦ Int.natCast_nonneg (M i j)
  omega
/-- Finite set of transverse multi-indices `ν : Fin q₀ → ℕ` of degree `d` bounded by `η`. -/
def transverseBox {q₀ : ℕ} (d : ℤ) (η : Fin q₀ → ℤ) : Finset (Fin q₀ → ℕ) :=
  (Fintype.piFinset fun _ : Fin q₀ ↦ Finset.range (d.natAbs + 1)).filter
    fun ν ↦ (∑ j : Fin q₀, (ν j : ℤ)) = d ∧ ∀ j : Fin q₀, (ν j : ℤ) ≤ η j
/-- Exact membership characterization of `transverseBox d η`. -/
@[scoped simp] theorem mem_transverseBox_iff {q₀ : ℕ} {d : ℤ} {η : Fin q₀ → ℤ} {ν : Fin q₀ → ℕ} :
    ν ∈ transverseBox d η ↔ (∑ j : Fin q₀, (ν j : ℤ)) = d ∧ ∀ j : Fin q₀, (ν j : ℤ) ≤ η j := by
  unfold transverseBox
  rw [Finset.mem_filter, Fintype.mem_piFinset]
  refine ⟨fun h ↦ h.2, fun ⟨hd, hle⟩ ↦ ⟨fun j ↦ Finset.mem_range.mpr ?_, hd, hle⟩⟩
  have hν : (ν j : ℤ) ≤ d := hd ▸
    Finset.single_le_sum (fun k _ ↦ Int.natCast_nonneg (ν k)) (Finset.mem_univ j)
  omega
/-- Corank-1 symmetric-algebra convolution formula for `kostantPartNum` over `transverseBox`. -/
theorem kostantPartNum_succ_eq_sum {p₀ q₀ : ℕ} (ξ : Fin (p₀ + 1) → ℤ) (η : Fin q₀ → ℤ) :
    kostantPartNum ξ η = ∑ ν ∈ transverseBox (ξ (Fin.last p₀)) η,
      kostantPartNum (fun i : Fin p₀ ↦ ξ i.castSucc) (fun j : Fin q₀ ↦ η j - (ν j : ℤ)) := by
  unfold kostantPartNum
  rw [← Finset.card_sigma]
  refine Finset.card_bij
    (fun M _ ↦ ⟨fun j ↦ M (Fin.last p₀) j, Matrix.of fun i j ↦ M i.castSucc j⟩)
    (fun M hM ↦ ?_) (fun M₁ _ M₂ _ heq ↦ ?_) (fun ⟨ν, M'⟩ hmem ↦ ?_)
  · obtain ⟨hξ, hη⟩ := mem_kostantFinset_iff.mp hM
    rw [Finset.mem_sigma, mem_transverseBox_iff, mem_kostantFinset_iff]
    dsimp only
    refine ⟨⟨congrFun hξ (Fin.last p₀), fun j ↦ ?_⟩,
      funext fun i ↦ (congrFun hξ i.castSucc).symm ▸ rfl, funext fun j ↦ ?_⟩
    · rw [← congrFun hη j]
      unfold colWeight
      rw [Fin.sum_univ_castSucc]
      have hnn : 0 ≤ ∑ i : Fin p₀, (M i.castSucc j : ℤ) :=
        Finset.sum_nonneg fun i _ ↦ Int.natCast_nonneg _
      omega
    · rw [← congrFun hη j]
      unfold colWeight
      rw [Fin.sum_univ_castSucc]
      simp only [Matrix.of_apply]
      ring
  · injection heq with hlast htop
    exact Matrix.ext fun i j ↦ Fin.lastCases (congrFun hlast j)
      (fun k ↦ congrArg (fun N : Matrix (Fin p₀) (Fin q₀) ℕ ↦ N k j) htop) i
  · rw [Finset.mem_sigma, mem_transverseBox_iff, mem_kostantFinset_iff] at hmem
    obtain ⟨⟨hd, _⟩, hξ', hη'⟩ := hmem
    let M : Matrix (Fin (p₀ + 1)) (Fin q₀) ℕ :=
      Matrix.of fun i j ↦ Fin.lastCases (ν j) (fun k ↦ M' k j) i
    refine ⟨M, mem_kostantFinset_iff.mpr ⟨funext fun i ↦ Fin.lastCases
      (by simpa [rowWeight, M] using hd) (fun k ↦ by simpa [rowWeight, M] using congrFun hξ' k) i,
      funext fun j ↦ ?_⟩, Sigma.ext (funext fun _ ↦ by simp [M])
        (heq_of_eq (Matrix.ext fun _ _ ↦ by simp [M]))⟩
    have hcol : colWeight M' j = η j - (ν j : ℤ) := congrFun hη' j
    unfold colWeight at hcol ⊢
    rw [Fin.sum_univ_castSucc]
    simp only [M, Matrix.of_apply, Fin.lastCases_castSucc, Fin.lastCases_last]
    linarith

/-! ### Koszul Alternating Inversion, Filtration Operators, and Blattner Multiplicities -/
/-- Row incidence weight of an exterior subset `S : Finset (Fin p × Fin q)` in `⋀•(𝔲 ∩ 𝔭_ℂ)`. -/
def rowInc {p q : ℕ} (S : Finset (Fin p × Fin q)) : Fin p → ℤ :=
  fun i ↦ ∑ j : Fin q, if (i, j) ∈ S then 1 else 0
/-- Column incidence weight of an exterior subset `S : Finset (Fin p × Fin q)` in `⋀•(𝔲 ∩ 𝔭_ℂ)`. -/
def colInc {p q : ℕ} (S : Finset (Fin p × Fin q)) : Fin q → ℤ :=
  fun j ↦ ∑ i : Fin p, if (i, j) ∈ S then 1 else 0
private theorem sum_powerset_neg_one {α : Type*} [DecidableEq α] (A : Finset α) :
    (∑ S ∈ A.powerset, (-1 : ℤ) ^ S.card) = if A = ∅ then 1 else 0 := by
  induction A using Finset.induction with
  | empty => simp
  | insert a B haB _ =>
    rw [Finset.powerset_insert, Finset.sum_union]
    · have himg : (∑ S ∈ B.powerset.image (insert a), (-1 : ℤ) ^ S.card) =
          ∑ T ∈ B.powerset, (-1 : ℤ) ^ (T.card + 1) := by
        rw [Finset.sum_image]
        · exact Finset.sum_congr rfl fun T hT ↦ by
            rw [Finset.card_insert_of_notMem fun hm ↦ haB (Finset.mem_powerset.mp hT hm)]
        · intro T₁ hT₁ T₂ hT₂ heq
          have ha₁ : a ∉ T₁ := fun hm ↦ haB (Finset.mem_powerset.mp hT₁ hm)
          have ha₂ : a ∉ T₂ := fun hm ↦ haB (Finset.mem_powerset.mp hT₂ hm)
          exact Finset.ext fun x ↦ if hxa : x = a then hxa ▸ iff_of_false ha₁ ha₂ else
            ⟨fun hx₁ ↦ (Finset.mem_insert.mp (heq ▸ Finset.mem_insert_of_mem hx₁)).resolve_left hxa,
              fun hx₂ ↦ (Finset.mem_insert.mp
                (heq.symm ▸ Finset.mem_insert_of_mem hx₂)).resolve_left hxa⟩
      have h0 : (∑ T ∈ B.powerset, ((-1 : ℤ) ^ T.card + (-1 : ℤ) ^ (T.card + 1))) = 0 :=
        Finset.sum_eq_zero fun T _ ↦ by
          rw [pow_succ]
          ring
      rw [himg, ← Finset.sum_add_distrib, h0]
      exact (ite_eq_right_iff.mpr fun hc ↦ absurd hc (Finset.insert_ne_empty a B)).symm
    · rw [Finset.disjoint_left]
      intro S hS₁ hS₂
      rcases Finset.mem_image.mp hS₂ with ⟨T, _, rfl⟩
      exact haB (Finset.mem_powerset.mp hS₁ (Finset.mem_insert_self a T))
private def predAtSet {p q : ℕ} (M : Matrix (Fin p) (Fin q) ℕ)
    (S : Finset (Fin p × Fin q)) : Matrix (Fin p) (Fin q) ℕ :=
  Matrix.of fun i j ↦ if (i, j) ∈ S then match M i j with | 0 => 0 | k + 1 => k else M i j
private def succAtSet {p q : ℕ} (N : Matrix (Fin p) (Fin q) ℕ)
    (S : Finset (Fin p × Fin q)) : Matrix (Fin p) (Fin q) ℕ :=
  Matrix.of fun i j ↦ if (i, j) ∈ S then N i j + 1 else N i j
private def nzSupport {p q : ℕ} (M : Matrix (Fin p) (Fin q) ℕ) : Finset (Fin p × Fin q) :=
  Finset.univ.filter fun ij : Fin p × Fin q ↦ 1 ≤ M ij.1 ij.2
private theorem predAtSet_cast_of_sub {p q : ℕ} {M : Matrix (Fin p) (Fin q) ℕ}
    {S : Finset (Fin p × Fin q)} (hsub : S ⊆ nzSupport M) (i : Fin p) (j : Fin q) :
    (predAtSet M S i j : ℤ) = (M i j : ℤ) - if (i, j) ∈ S then 1 else 0 := by
  simp only [predAtSet, Matrix.of_apply]
  by_cases hij : (i, j) ∈ S
  · have hpos : 1 ≤ M i j := (Finset.mem_filter.mp (hsub hij)).2
    obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : M i j ≠ 0)
    simp [hij, hk]
  · simp [hij]
private theorem succAtSet_predAtSet {p q : ℕ} {M : Matrix (Fin p) (Fin q) ℕ}
    {S : Finset (Fin p × Fin q)} (hsub : S ⊆ nzSupport M) :
    succAtSet (predAtSet M S) S = M := Matrix.ext fun i j ↦ by
  have h := predAtSet_cast_of_sub hsub i j
  simp only [succAtSet, Matrix.of_apply]
  exact if hij : (i, j) ∈ S then by
    simp only [hij, ite_true] at h ⊢
    omega
  else by
    simp only [hij, ite_false, sub_zero] at h ⊢
    exact Int.ofNat.inj h
private theorem sum_ite_succ_cast {ι : Type*} (s : Finset ι) (p : ι → Prop) [DecidablePred p]
    (f : ι → ℕ) : (∑ x ∈ s, ((if p x then f x + 1 else f x : ℕ) : ℤ)) =
      (∑ x ∈ s, (f x : ℤ)) + ∑ x ∈ s, if p x then 1 else 0 := by
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun x _ ↦ if hx : p x then by simp [hx] else by simp [hx]
/-- Exact Koszul-Euler alternating inversion of `kostantPartNum` over `S ⊆ Fin p × Fin q`. -/
theorem koszul_kostant_inversion {p q : ℕ} (ξ : Fin p → ℤ) (η : Fin q → ℤ) :
    (∑ S : Finset (Fin p × Fin q),
        (-1 : ℤ) ^ S.card * (kostantPartNum (ξ - rowInc S) (η - colInc S) : ℤ)) =
      if ξ = 0 ∧ η = 0 then 1 else 0 := by
  have hterm : ∀ S : Finset (Fin p × Fin q),
      (-1 : ℤ) ^ S.card * (kostantPartNum (ξ - rowInc S) (η - colInc S) : ℤ) =
        ∑ N ∈ kostantFinset (ξ - rowInc S) (η - colInc S), (-1 : ℤ) ^ S.card := fun S ↦ by
    unfold kostantPartNum
    rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
  simp_rw [hterm]
  rw [← Finset.sum_sigma (Finset.univ : Finset (Finset (Fin p × Fin q)))
    (fun S ↦ kostantFinset (ξ - rowInc S) (η - colInc S)) (fun x ↦ (-1 : ℤ) ^ x.1.card)]
  have hbij : (∑ x ∈ (Finset.univ : Finset (Finset (Fin p × Fin q))).sigma
        (fun S ↦ kostantFinset (ξ - rowInc S) (η - colInc S)), (-1 : ℤ) ^ x.1.card) =
      ∑ y ∈ (kostantFinset ξ η).sigma (fun M ↦ (nzSupport M).powerset), (-1 : ℤ) ^ y.2.card := by
    refine Finset.sum_bij (fun x _ ↦ ⟨succAtSet x.2 x.1, x.1⟩)
      (fun ⟨S, N⟩ hx ↦ ?_) (fun ⟨S₁, N₁⟩ _ ⟨S₂, N₂⟩ _ heq ↦ ?_)
      (fun ⟨M, S⟩ hy ↦ ?_) (fun _ _ ↦ rfl)
    · obtain ⟨hNξ, hNη⟩ := mem_kostantFinset_iff.mp (Finset.mem_sigma.mp hx).2
      rw [Finset.mem_sigma, mem_kostantFinset_iff, Finset.mem_powerset]
      refine ⟨⟨funext fun i ↦ ?_, funext fun j ↦ ?_⟩, fun ij hij ↦ ?_⟩
      · have hi : rowWeight N i = ξ i - rowInc S i := congrFun hNξ i
        unfold rowWeight rowInc at hi
        unfold rowWeight succAtSet
        simp only [Matrix.of_apply, sum_ite_succ_cast]
        linarith
      · have hj : colWeight N j = η j - colInc S j := congrFun hNη j
        unfold colWeight colInc at hj
        unfold colWeight succAtSet
        simp only [Matrix.of_apply, sum_ite_succ_cast]
        linarith
      · refine Finset.mem_filter.mpr ⟨Finset.mem_univ ij, ?_⟩
        simp only [succAtSet, Matrix.of_apply, ite_eq_left_iff.mpr fun hc ↦ absurd hij hc]
        omega
    · dsimp only at heq ⊢
      injection heq with hM hS
      subst hS
      refine Sigma.ext rfl (heq_of_eq (Matrix.ext fun i j ↦ ?_))
      change N₁ i j = N₂ i j
      have hij_eq := congrArg (fun M : Matrix (Fin p) (Fin q) ℕ ↦ M i j) hM
      simp only [succAtSet, Matrix.of_apply] at hij_eq
      exact if hm : (i, j) ∈ S₁ then by
        simp only [ite_eq_left_iff.mpr fun hc ↦ absurd hm hc] at hij_eq
        omega
      else by
        rwa [ite_eq_right_iff.mpr fun hc ↦ absurd hc hm,
          ite_eq_right_iff.mpr fun hc ↦ absurd hc hm] at hij_eq
    · rw [Finset.mem_sigma, mem_kostantFinset_iff, Finset.mem_powerset] at hy
      obtain ⟨⟨hMξ, hMη⟩, hsub⟩ := hy
      refine ⟨⟨S, predAtSet M S⟩, Finset.mem_sigma.mpr ⟨Finset.mem_univ S,
        mem_kostantFinset_iff.mpr ⟨funext fun i ↦ ?_, funext fun j ↦ ?_⟩⟩,
        Sigma.ext (succAtSet_predAtSet hsub) (heq_of_eq rfl)⟩
      · rw [Pi.sub_apply, ← congrFun hMξ i]
        unfold rowWeight rowInc
        rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun j _ ↦ predAtSet_cast_of_sub hsub i j
      · rw [Pi.sub_apply, ← congrFun hMη j]
        unfold colWeight colInc
        rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun i _ ↦ predAtSet_cast_of_sub hsub i j
  rw [hbij, Finset.sum_sigma]
  have hinner : ∀ M ∈ kostantFinset ξ η,
      (∑ S ∈ (nzSupport M).powerset, (-1 : ℤ) ^ S.card) = if M = 0 then 1 else 0 := fun M _ ↦ by
    rw [sum_powerset_neg_one]
    refine if_congr (Finset.eq_empty_iff_forall_notMem.trans ⟨fun hall ↦ Matrix.ext fun i j ↦ ?_,
      fun h0 ↦ ?_⟩) rfl rfl
    · by_contra hne
      exact hall (i, j) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.one_le_iff_ne_zero.mpr hne⟩)
    · subst h0
      rintro ⟨i, j⟩ hm
      exact Nat.not_succ_le_zero 0 (Finset.mem_filter.mp hm).2
  rw [Finset.sum_congr rfl hinner]
  by_cases h0 : ξ = 0 ∧ η = 0
  · obtain ⟨rfl, rfl⟩ := h0
    rw [ite_eq_left_iff.mpr fun hc ↦ absurd ⟨rfl, rfl⟩ hc,
      Finset.sum_ite_eq' (kostantFinset 0 0) 0 (fun _ ↦ (1 : ℤ))]
    have hmem0 : (0 : Matrix (Fin p) (Fin q) ℕ) ∈ kostantFinset 0 0 :=
      mem_kostantFinset_iff.mpr ⟨funext fun _ ↦ by simp [rowWeight],
        funext fun _ ↦ by simp [colWeight]⟩
    exact ite_eq_left_iff.mpr fun hc ↦ absurd hmem0 hc
  · rw [ite_eq_right_iff.mpr fun hc ↦ absurd hc h0]
    refine Finset.sum_eq_zero fun M hM ↦ ite_eq_right_iff.mpr fun hm0 ↦ ?_
    subst hm0
    obtain ⟨hξ, hη⟩ := mem_kostantFinset_iff.mp hM
    exact absurd ⟨hξ.symm.trans (funext fun _ ↦ by simp [rowWeight]),
      hη.symm.trans (funext fun _ ↦ by simp [colWeight])⟩ h0
/-- Corank-1 Koszul cancellation isolating the unique transverse root weight `ν = η`. -/
theorem corankOne_koszul_extract {p₀ q₀ : ℕ} (ξ : Fin (p₀ + 1) → ℤ) (η : Fin q₀ → ℤ) :
    (∑ S : Finset (Fin p₀ × Fin q₀), (-1 : ℤ) ^ S.card *
        (kostantPartNum (Fin.lastCases (ξ (Fin.last p₀)) (fun i ↦ ξ i.castSucc - rowInc S i))
          (η - colInc S) : ℤ)) =
      if (∀ i : Fin p₀, ξ i.castSucc = 0) ∧ (∀ j : Fin q₀, 0 ≤ η j) ∧
          (∑ j : Fin q₀, η j) = ξ (Fin.last p₀) then 1 else 0 := by
  have hstep : ∀ S : Finset (Fin p₀ × Fin q₀),
      kostantPartNum (Fin.lastCases (ξ (Fin.last p₀)) (fun i ↦ ξ i.castSucc - rowInc S i))
        (η - colInc S) = ∑ ν ∈ transverseBox (ξ (Fin.last p₀)) η,
        kostantPartNum (fun i : Fin p₀ ↦ ξ i.castSucc - rowInc S i)
          (fun j : Fin q₀ ↦ (η j - (ν j : ℤ)) - colInc S j) := fun S ↦ by
    rw [kostantPartNum_succ_eq_sum]
    simp only [Fin.lastCases_last, Fin.lastCases_castSucc]
    have hsub : transverseBox (ξ (Fin.last p₀)) (η - colInc S) ⊆
        transverseBox (ξ (Fin.last p₀)) η := fun ν hν ↦ by
      rw [mem_transverseBox_iff] at hν ⊢
      refine ⟨hν.1, fun j ↦ ?_⟩
      have hj := hν.2 j
      have hcol_nn : 0 ≤ colInc S j := Finset.sum_nonneg fun i _ ↦
        if hij : (i, j) ∈ S then by simp [hij] else by simp [hij]
      simp only [Pi.sub_apply] at hj
      omega
    have hcol_comm : ∀ ν : Fin q₀ → ℕ, (fun j : Fin q₀ ↦ (η - colInc S) j - (ν j : ℤ)) =
        (fun j : Fin q₀ ↦ (η j - (ν j : ℤ)) - colInc S j) := fun _ ↦ funext fun _ ↦ by
      simp only [Pi.sub_apply]
      ring
    simp_rw [hcol_comm]
    refine Finset.sum_subset hsub fun ν hν hnot ↦ ?_
    rw [mem_transverseBox_iff] at hν hnot
    push Not at hnot
    obtain ⟨j₀, hj₀⟩ := hnot hν.1
    apply kostantPartNum_eq_zero_of_neg_col (j := j₀)
    simp only [Pi.sub_apply] at hj₀
    omega
  simp_rw [hstep, Nat.cast_sum, Finset.mul_sum]
  rw [Finset.sum_comm, Finset.sum_congr rfl fun ν _ ↦ koszul_kostant_inversion
    (fun i : Fin p₀ ↦ ξ i.castSucc) (fun j : Fin q₀ ↦ η j - (ν j : ℤ))]
  by_cases hcond : (∀ i : Fin p₀, ξ i.castSucc = 0) ∧ (∀ j : Fin q₀, 0 ≤ η j) ∧
      (∑ j : Fin q₀, η j) = ξ (Fin.last p₀)
  · rw [ite_eq_left_iff.mpr fun hc ↦ absurd hcond hc]
    obtain ⟨hξ0, hη_nn, hsum⟩ := hcond
    let ν₀ : Fin q₀ → ℕ := fun j ↦ (η j).natAbs
    have hν₀_cast : ∀ j : Fin q₀, (ν₀ j : ℤ) = η j := fun j ↦ by
      have hj := hη_nn j
      dsimp only [ν₀]
      omega
    have hν₀_mem : ν₀ ∈ transverseBox (ξ (Fin.last p₀)) η :=
      mem_transverseBox_iff.mpr ⟨(Finset.sum_congr rfl fun j _ ↦ hν₀_cast j).trans hsum,
        fun j ↦ (hν₀_cast j).le⟩
    rw [Finset.sum_eq_single ν₀]
    · have h0b : (fun j : Fin q₀ ↦ η j - (ν₀ j : ℤ)) = 0 := funext fun j ↦ by
        change η j - (ν₀ j : ℤ) = 0
        rw [hν₀_cast j, sub_self]
      exact ite_eq_left_iff.mpr fun hc ↦ False.elim (hc ⟨funext hξ0, h0b⟩)
    · intro ν _ hne
      refine ite_eq_right_iff.mpr fun ⟨_, hη_eq⟩ ↦ False.elim (hne (funext fun j : Fin q₀ ↦ ?_))
      have hj : η j - (ν j : ℤ) = 0 := congrFun hη_eq j
      have hj' : (ν j : ℤ) = (ν₀ j : ℤ) := by
        rw [hν₀_cast j]
        omega
      exact Int.ofNat.inj hj'
    · exact fun hnot ↦ absurd hν₀_mem hnot
  · rw [ite_eq_right_iff.mpr fun hc ↦ absurd hc hcond]
    refine Finset.sum_eq_zero fun ν hν ↦ ite_eq_right_iff.mpr fun ⟨hξ0, hη_eq⟩ ↦ False.elim ?_
    obtain ⟨hd, _⟩ := mem_transverseBox_iff.mp hν
    have hν_eq : ∀ j : Fin q₀, η j = (ν j : ℤ) := fun j ↦ sub_eq_zero.mp (congrFun hη_eq j)
    exact hcond ⟨fun i ↦ congrFun hξ0 i, fun j ↦ hν_eq j ▸ Int.natCast_nonneg (ν j),
      (Finset.sum_congr rfl fun j _ ↦ hν_eq j).trans hd⟩
/-- Unipotent lower-triangular accumulation matrix `(1_{j ≤ i})` on `Fin (D + 1) → R`. -/
def accumMatrix (R : Type*) [CommRing R] (D : ℕ) : Matrix (Fin (D + 1)) (Fin (D + 1)) R :=
  Matrix.of fun i j ↦ if j ≤ i then 1 else 0
/-- Unimodular determinant `(accumMatrix R D).det = 1` of `accumMatrix`. -/
theorem det_accumMatrix (R : Type*) [CommRing R] (D : ℕ) : (accumMatrix R D).det = 1 := by
  have hlow : (accumMatrix R D).IsLowerTriangular := fun i j hij ↦ by
    simp only [accumMatrix, Matrix.of_apply]
    exact ite_eq_right_iff.mpr fun hle ↦ absurd (hij : i < j) (not_lt_of_ge hle)
  rw [Matrix.det_of_isLowerTriangular (accumMatrix R D) hlow]
  exact Finset.prod_eq_one fun _ _ ↦ by simp [accumMatrix]
/-- Invertibility (`IsUnit det`) of `accumMatrix R D`. -/
theorem isUnit_det_accumMatrix (R : Type*) [CommRing R] (D : ℕ) :
    IsUnit (accumMatrix R D).det := det_accumMatrix R D ▸ isUnit_one
/-- Linear operator `transverseAccumMap R D` accumulating formal character degrees `k ≤ d`. -/
def transverseAccumMap (R : Type*) [CommRing R] (D : ℕ) :
    (Fin (D + 1) → R) →ₗ[R] (Fin (D + 1) → R) := Matrix.toLin' (accumMatrix R D)
/-- Linear Koszul backward-difference operator on `Fin (D + 1) → R`. -/
def koszulDiffMap (R : Type*) [CommRing R] (D : ℕ) :
    (Fin (D + 1) → R) →ₗ[R] (Fin (D + 1) → R) where
  toFun f d := Fin.cases (f 0) (fun k ↦ f k.succ - f k.castSucc) d
  map_add' f g := funext fun d ↦ Fin.cases rfl (fun k ↦ by
    simp only [Fin.cases_succ, Pi.add_apply]
    ring) d
  map_smul' c f := funext fun d ↦ Fin.cases rfl (fun k ↦ by
    simp only [Fin.cases_succ, Pi.smul_apply, RingHom.id_apply, smul_eq_mul]
    ring) d
/-- Exact left-inverse identity `koszulDiffMap ∘ₗ transverseAccumMap = LinearMap.id`. -/
theorem koszulDiff_comp_accum (R : Type*) [CommRing R] (D : ℕ) :
    koszulDiffMap R D ∘ₗ transverseAccumMap R D = LinearMap.id := by
  refine LinearMap.ext fun f ↦ funext fun d ↦ ?_
  simp only [LinearMap.comp_apply, LinearMap.id_apply, koszulDiffMap, LinearMap.coe_mk,
    AddHom.coe_mk, transverseAccumMap, Matrix.toLin'_apply, Matrix.mulVec, dotProduct,
    accumMatrix, Matrix.of_apply]
  refine Fin.cases ?_ (fun k ↦ ?_) d
  · simp only [Fin.cases_zero]
    rw [Finset.sum_eq_single 0]
    · simp
    · exact fun j _ hj0 ↦ by
        rw [ite_eq_right_iff.mpr fun hle ↦ False.elim (hj0 (le_antisymm hle (Fin.zero_le j))),
          zero_mul]
    · exact fun h0 ↦ absurd (Finset.mem_univ 0) h0
  · simp only [Fin.cases_succ]
    have hsucc : ∀ j : Fin (D + 1), (if j ≤ k.succ then (1 : R) else 0) * f j =
        (if j ≤ k.castSucc then (1 : R) else 0) * f j +
          (if j = k.succ then f k.succ else 0) := fun j ↦ by
      rcases lt_trichotomy j k.succ with hlt | rfl | hgt
      · simp [le_of_lt hlt, Fin.le_castSucc_iff.mpr hlt, ne_of_lt hlt]
      · simp [not_le_of_gt (Fin.castSucc_lt_succ : k.castSucc < k.succ)]
      · simp [not_le_of_gt hgt, not_le_of_gt (Fin.castSucc_lt_succ.trans hgt), ne_of_gt hgt]
    simp_rw [hsucc, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    ring
/-- Right-inverse identity `transverseAccumMap ∘ₗ koszulDiffMap = LinearMap.id`. -/
theorem accum_comp_koszulDiff (R : Type*) [CommRing R] (D : ℕ) :
    transverseAccumMap R D ∘ₗ koszulDiffMap R D = LinearMap.id := by
  have hleft : Matrix.toLin' (LinearMap.toMatrix' (koszulDiffMap R D) * accumMatrix R D) =
      LinearMap.id := by
    rw [Matrix.toLin'_mul, Matrix.toLin'_toMatrix']
    exact koszulDiff_comp_accum R D
  have hmat := Matrix.toLin'.injective (hleft.trans Matrix.toLin'_one.symm)
  have hu := isUnit_det_accumMatrix R D
  have hinv : LinearMap.toMatrix' (koszulDiffMap R D) = (accumMatrix R D)⁻¹ := by
    rw [← Matrix.mul_one (LinearMap.toMatrix' (koszulDiffMap R D)),
      ← Matrix.mul_nonsing_inv _ hu, ← Matrix.mul_assoc, hmat, Matrix.one_mul]
  calc transverseAccumMap R D ∘ₗ koszulDiffMap R D
      = Matrix.toLin' (accumMatrix R D * LinearMap.toMatrix' (koszulDiffMap R D)) := by
        rw [Matrix.toLin'_mul, Matrix.toLin'_toMatrix']
        rfl
    _ = LinearMap.id := by rw [hinv, Matrix.mul_nonsing_inv _ hu, Matrix.toLin'_one]
/-- Full Blattner $K$-multiplicity formula for $A_{\mathfrak{b}}(\alpha, \beta)$ at `(\mu, \nu)`. -/
def blattnerMult {p q : ℕ} (α : Fin p → ℤ) (β : Fin q → ℤ) (μ : Fin p → ℤ) (ν : Fin q → ℤ) : ℤ :=
  ∑ w₁ : Equiv.Perm (Fin p), ∑ w₂ : Equiv.Perm (Fin q),
    (Equiv.Perm.sign w₁ * Equiv.Perm.sign w₂) •
      (kostantPartNum (weylDot w₁ μ - α) (β - weylDot w₂ ν) : ℤ)
private theorem zero_diff_eq_one_of_nonneg {m : ℕ} {w : Equiv.Perm (Fin m)} {α : Fin m → ℤ}
    (hα : IsDominantSig α) {v : Fin m → ℤ} (hsum : ∑ i : Fin m, v i = 0)
    (hnn : ∀ i : Fin m, 0 ≤ v i) (hv : ∀ i : Fin m, v i = weylDot w α i - α i ∨
      v i = α i - weylDot w α i) : w = 1 := by
  have hall0 := (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ hnn i).mp hsum
  refine (eq_one_of_weylDot_eq hα hα (funext fun i ↦ ?_)).1
  have hi0 := hall0 i (Finset.mem_univ i)
  exact (hv i).elim (fun _ ↦ by omega) (fun _ ↦ by omega)
/-- Lowest $K$-type multiplicity-one theorem: for dominant `(α, β)`, `blattnerMult α β α β = 1`. -/
theorem blattnerMult_self {p q : ℕ} {α : Fin p → ℤ} {β : Fin q → ℤ}
    (hα : IsDominantSig α) (hβ : IsDominantSig β) : blattnerMult α β α β = 1 := by
  unfold blattnerMult
  rw [Finset.sum_eq_single 1]
  · rw [Finset.sum_eq_single 1]
    · simp [weylDot_one, sub_self, kostantPartNum_zero]
    · intro w₂ _ hw₂
      have hk0 : kostantPartNum (weylDot 1 α - α) (β - weylDot w₂ β) = 0 :=
        Finset.card_eq_zero.mpr (Finset.eq_empty_iff_forall_notMem.mpr fun M hM ↦ hw₂
          (zero_diff_eq_one_of_nonneg hβ (v := β - weylDot w₂ β)
            (by simp only [Pi.sub_apply, Finset.sum_sub_distrib, sum_weylDot, sub_self])
            (fun j ↦ congrFun (mem_kostantFinset_iff.mp hM).2 j ▸
              Finset.sum_nonneg fun i _ ↦ Int.natCast_nonneg (M i j)) fun _ ↦ Or.inr rfl))
      rw [hk0, Nat.cast_zero, smul_zero]
    · exact fun hnot ↦ absurd (Finset.mem_univ 1) hnot
  · intro w₁ _ hw₁
    refine Finset.sum_eq_zero fun w₂ _ ↦ ?_
    have hk0 : kostantPartNum (weylDot w₁ α - α) (β - weylDot w₂ β) = 0 :=
      Finset.card_eq_zero.mpr (Finset.eq_empty_iff_forall_notMem.mpr fun M hM ↦ hw₁
        (zero_diff_eq_one_of_nonneg hα (v := weylDot w₁ α - α)
          (by simp only [Pi.sub_apply, Finset.sum_sub_distrib, sum_weylDot, sub_self])
          (fun i ↦ congrFun (mem_kostantFinset_iff.mp hM).1 i ▸
            Finset.sum_nonneg fun j _ ↦ Int.natCast_nonneg (M i j)) fun _ ↦ Or.inl rfl))
    rw [hk0, Nat.cast_zero, smul_zero]
  · exact fun hnot ↦ absurd (Finset.mem_univ 1) hnot

/-! ### Holomorphic Compatible Chambers and Corank-1 Discrete Branching -/
/-- Parameter record for $A_{\mathfrak{b}}(\lambda)$ on $U(p, q)$ in a compatible Borel chamber. -/
structure HolomorphicChamber (p q : ℕ) where
  /-- Compact $U(p)$ minimal-$K$-type highest-weight signature. -/
  cptWeight : Fin p → ℤ
  /-- Compact $U(q)$ minimal-$K$-type highest-weight signature. -/
  ncptWeight : Fin q → ℤ
  /-- Noncompact chamber orientation sign `ε ∈ {1, -1}`. -/
  chamberSign : ℤ
/-- Doubled compact-sector Harish-Chandra parameter `2 * λ_{HC, e_i}` of `C`. -/
def hcCompactCoord {p q : ℕ} (C : HolomorphicChamber p q) : Fin p → ℤ :=
  fun i ↦ rhoDoubled C.cptWeight i - C.chamberSign * (q : ℤ)
/-- Doubled noncompact-sector Harish-Chandra parameter `2 * λ_{HC, f_j}` of `C`. -/
def hcTransCoord {p q : ℕ} (C : HolomorphicChamber p q) : Fin q → ℤ :=
  fun j ↦ rhoDoubled C.ncptWeight j + C.chamberSign * (p : ℤ)
/-- Regular chamber condition: dominant signatures, unit sign, and noncompact positivity. -/
def IsRegularChamber {p q : ℕ} (C : HolomorphicChamber p q) : Prop :=
  IsDominantSig C.cptWeight ∧ IsDominantSig C.ncptWeight ∧ C.chamberSign * C.chamberSign = 1 ∧
    ∀ (i : Fin p) (j : Fin q), 0 < C.chamberSign * (hcCompactCoord C i - hcTransCoord C j)
/-- Decidability of `IsRegularChamber`. -/
scoped instance instDecidableRegularChamber {p q : ℕ} (C : HolomorphicChamber p q) :
    Decidable (IsRegularChamber C) :=
  inferInstanceAs (Decidable (IsDominantSig C.cptWeight ∧ IsDominantSig C.ncptWeight ∧
    C.chamberSign * C.chamberSign = 1 ∧
      ∀ (i : Fin p) (j : Fin q), 0 < C.chamberSign * (hcCompactCoord C i - hcTransCoord C j)))
/-- Contragredient chamber involution negating `chamberSign` and dualizing compact signatures. -/
def dualChamber {p q : ℕ} (C : HolomorphicChamber p q) : HolomorphicChamber p q :=
  ⟨dualSig C.cptWeight, dualSig C.ncptWeight, -C.chamberSign⟩
/-- Contragredient chamber duality is involutive. -/
@[scoped simp] theorem dualChamber_dualChamber {p q : ℕ} (C : HolomorphicChamber p q) :
    dualChamber (dualChamber C) = C := by
  cases C
  simp [dualChamber]
/-- Contragredient chamber duality preserves `IsRegularChamber`. -/
theorem isRegularChamber_dualChamber {p q : ℕ} {C : HolomorphicChamber p q}
    (hC : IsRegularChamber C) : IsRegularChamber (dualChamber C) := by
  obtain ⟨hα, hβ, hε, hreg⟩ := hC
  refine ⟨isDominantSig_dualSig hα, isDominantSig_dualSig hβ,
    (neg_mul_neg C.chamberSign C.chamberSign).trans hε, fun i j ↦ ?_⟩
  have hij := hreg i.rev j.rev
  unfold hcCompactCoord hcTransCoord at hij ⊢
  dsimp only [dualChamber]
  rw [rhoDoubled_dualSig, rhoDoubled_dualSig]
  linarith
/-- Corank-1 restriction pair on `(U(p₀ + 1, q₀), U(p₀, q₀))` with degree cutoff `truncDeg`. -/
structure CorankOneBranch (p₀ q₀ : ℕ) where
  /-- Ambient representation parameter on $U(p_0 + 1, q_0)$. -/
  parent : HolomorphicChamber (p₀ + 1) q₀
  /-- Restricted representation parameter on $U(p_0, q_0)$. -/
  child : HolomorphicChamber p₀ q₀
  /-- Transverse degree filtration bound $D$. -/
  truncDeg : ℕ
/-- Chamber compatibility between parent and child representations (`chamberSign ∈ {±1}`). -/
def IsChamberCompat {p₀ q₀ : ℕ} (P : HolomorphicChamber (p₀ + 1) q₀)
    (Q : HolomorphicChamber p₀ q₀) : Prop :=
  P.chamberSign = Q.chamberSign ∧ P.chamberSign * P.chamberSign = 1
/-- Decidability of `IsChamberCompat`. -/
scoped instance instDecidableChamberCompat {p₀ q₀ : ℕ}
    (P : HolomorphicChamber (p₀ + 1) q₀) (Q : HolomorphicChamber p₀ q₀) :
    Decidable (IsChamberCompat P Q) :=
  inferInstanceAs (Decidable (P.chamberSign = Q.chamberSign ∧ P.chamberSign * P.chamberSign = 1))
/-- Kobayashi-Gross-Prasad corank-1 discrete branching multiplicity `m(A_𝔟(P), A_{𝔟'}(Q))`. -/
def corankOneMult {p₀ q₀ : ℕ}
    (P : HolomorphicChamber (p₀ + 1) q₀) (Q : HolomorphicChamber p₀ q₀) : ℤ :=
  if P.chamberSign = 1 ∧ Q.chamberSign = 1 then
    (compactStepMat P.cptWeight Q.cptWeight).det * (pieriStepMat P.ncptWeight Q.ncptWeight).det
  else if P.chamberSign = -1 ∧ Q.chamberSign = -1 then
    (compactStepMat (dualSig P.cptWeight) (dualSig Q.cptWeight)).det *
      (pieriStepMat (dualSig P.ncptWeight) (dualSig Q.ncptWeight)).det
  else 0
/-- Transverse filtration degree `(∑ j, P.ncptWeight j - Q.ncptWeight j).natAbs`. -/
def transverseDeg {p₁ p₂ q₀ : ℕ}
    (P : HolomorphicChamber p₁ q₀) (Q : HolomorphicChamber p₂ q₀) : ℕ :=
  (∑ j : Fin q₀, (P.ncptWeight j - Q.ncptWeight j)).natAbs
/-- Truncated branching multiplicity `pairBranchMult B` within degree cutoff `B.truncDeg`. -/
def pairBranchMult {p₀ q₀ : ℕ} (B : CorankOneBranch p₀ q₀) : ℤ :=
  if transverseDeg B.parent B.child ≤ B.truncDeg then corankOneMult B.parent B.child else 0
/-- Contragredient invariance of the corank-1 discrete branching multiplicity. -/
theorem corankOneMult_dualChamber {p₀ q₀ : ℕ}
    (P : HolomorphicChamber (p₀ + 1) q₀) (Q : HolomorphicChamber p₀ q₀) :
    corankOneMult (dualChamber P) (dualChamber Q) = corankOneMult P Q := by
  unfold corankOneMult dualChamber
  dsimp only
  rw [dualSig_dualSig, dualSig_dualSig, dualSig_dualSig, dualSig_dualSig]
  by_cases h1 : P.chamberSign = 1 ∧ Q.chamberSign = 1
  · simp [h1.1, h1.2]
  · by_cases h2 : P.chamberSign = -1 ∧ Q.chamberSign = -1
    · simp [h2.1, h2.2]
    · have hn1 : ¬ (-P.chamberSign = 1 ∧ -Q.chamberSign = 1) := by omega
      simp [h1, h2, hn1]
/-- Equivalence between signature interlacing and strict Harish-Chandra interlacing at `+1`. -/
theorem holomorphic_hc_interlacing_iff {p₀ q₀ : ℕ}
    {P : HolomorphicChamber (p₀ + 1) q₀} {Q : HolomorphicChamber p₀ q₀}
    (hP : P.chamberSign = 1) (hQ : Q.chamberSign = 1) :
    (InterlacesSig P.cptWeight Q.cptWeight ∧ PieriInterlaces P.ncptWeight Q.ncptWeight) ↔
      (StrictInterlaces (hcCompactCoord P) (hcCompactCoord Q) ∧
        StrictPieri (hcTransCoord P) (hcTransCoord Q)) := by
  refine and_congr ?_ ?_
  · rw [interlacesSig_iff_strictHC]
    unfold StrictInterlaces hcCompactCoord
    rw [hP, hQ]
    exact forall_congr' fun _ ↦ ⟨fun ⟨h₁, h₂⟩ ↦ ⟨by linarith, by linarith⟩,
      fun ⟨h₁, h₂⟩ ↦ ⟨by linarith, by linarith⟩⟩
  · unfold PieriInterlaces StrictPieri hcTransCoord
    rw [hP, hQ]
    simp only [rhoDoubled_apply, one_mul, Nat.cast_add, Nat.cast_one]
    exact and_congr (forall_congr' fun _ ↦ by omega)
      (forall_congr' fun _ ↦ forall_congr' fun _ ↦ by omega)
/-- Kobayashi-Gross-Prasad multiplicity-one theorem: `corankOneMult P Q ∈ {0, 1}`. -/
theorem corankOneMult_bounds {p₀ q₀ : ℕ}
    {P : HolomorphicChamber (p₀ + 1) q₀} {Q : HolomorphicChamber p₀ q₀}
    (hPα : IsDominantSig P.cptWeight) (hPβ : IsDominantSig P.ncptWeight)
    (hQα : IsDominantSig Q.cptWeight) (hQβ : IsDominantSig Q.ncptWeight) :
    0 ≤ corankOneMult P Q ∧ corankOneMult P Q ≤ 1 ∧
      (corankOneMult P Q = 0 ∨ corankOneMult P Q = 1) := by
  unfold corankOneMult
  by_cases h1 : P.chamberSign = 1 ∧ Q.chamberSign = 1
  · rw [ite_eq_left_iff.mpr fun hc ↦ absurd h1 hc,
      det_compactStepMat_eq_ite hPα hQα, det_pieriStepMat_eq_ite hPβ hQβ]
    by_cases hc : InterlacesSig P.cptWeight Q.cptWeight
    · exact if hp : PieriInterlaces P.ncptWeight Q.ncptWeight then by simp [hc, hp]
        else by simp [hc, hp]
    · simp [hc]
  · rw [ite_eq_right_iff.mpr fun hc ↦ absurd hc h1]
    by_cases h2 : P.chamberSign = -1 ∧ Q.chamberSign = -1
    · rw [ite_eq_left_iff.mpr fun hc ↦ absurd h2 hc,
        det_compactStepMat_eq_ite (isDominantSig_dualSig hPα) (isDominantSig_dualSig hQα),
        det_pieriStepMat_eq_ite (isDominantSig_dualSig hPβ) (isDominantSig_dualSig hQβ)]
      by_cases hc : InterlacesSig (dualSig P.cptWeight) (dualSig Q.cptWeight)
      · exact if hp : PieriInterlaces (dualSig P.ncptWeight) (dualSig Q.ncptWeight) then
          by simp [hc, hp] else by simp [hc, hp]
      · simp [hc]
    · simp [h2]
/-- Exact Harish-Chandra criterion for `corankOneMult P Q = 1` in the holomorphic chamber. -/
theorem corankOneMult_eq_one_iff_hc {p₀ q₀ : ℕ}
    {P : HolomorphicChamber (p₀ + 1) q₀} {Q : HolomorphicChamber p₀ q₀}
    (hP : IsRegularChamber P) (hPsgn : P.chamberSign = 1)
    (hQα : IsDominantSig Q.cptWeight) (hQβ : IsDominantSig Q.ncptWeight) :
    corankOneMult P Q = 1 ↔
      IsChamberCompat P Q ∧ StrictInterlaces (hcCompactCoord P) (hcCompactCoord Q) ∧
        StrictPieri (hcTransCoord P) (hcTransCoord Q) := by
  obtain ⟨hPα, hPβ, _, _⟩ := hP
  by_cases hQsgn : Q.chamberSign = 1
  · have hcompat : IsChamberCompat P Q := ⟨hPsgn.trans hQsgn.symm, by
      rw [hPsgn]
      norm_num⟩
    rw [← holomorphic_hc_interlacing_iff hPsgn hQsgn]
    unfold corankOneMult
    rw [ite_eq_left_iff.mpr fun hc ↦ absurd ⟨hPsgn, hQsgn⟩ hc,
      det_compactStepMat_eq_ite hPα hQα, det_pieriStepMat_eq_ite hPβ hQβ]
    by_cases hc : InterlacesSig P.cptWeight Q.cptWeight
    · exact if hp : PieriInterlaces P.ncptWeight Q.ncptWeight then by simp [hc, hp, hcompat]
        else by simp [hc, hp]
    · simp [hc]
  · have hncompat : ¬ IsChamberCompat P Q := fun ⟨heq, _⟩ ↦ hQsgn (heq.symm.trans hPsgn)
    have hn1 : ¬ (P.chamberSign = 1 ∧ Q.chamberSign = 1) := fun h ↦ hQsgn h.2
    have hn2 : ¬ (P.chamberSign = -1 ∧ Q.chamberSign = -1) := fun _ ↦ by omega
    unfold corankOneMult
    simp [hn1, hn2, hncompat]
/-- Chamber regularity inheritance: every dominant summand `Q` with `m = 1` is regular. -/
theorem isRegularChamber_of_branch {p₀ q₀ : ℕ}
    {P : HolomorphicChamber (p₀ + 1) q₀} {Q : HolomorphicChamber p₀ q₀}
    (hP : IsRegularChamber P) (hPsgn : P.chamberSign = 1)
    (hQα : IsDominantSig Q.cptWeight) (hQβ : IsDominantSig Q.ncptWeight)
    (hm : corankOneMult P Q = 1) : IsRegularChamber Q := by
  obtain ⟨hcompat, hsc, hsp⟩ := (corankOneMult_eq_one_iff_hc hP hPsgn hQα hQβ).mp hm
  have hQsgn : Q.chamberSign = 1 := hcompat.1.symm.trans hPsgn
  refine ⟨hQα, hQβ, hQsgn.symm ▸ one_mul 1, fun i j ↦ ?_⟩
  have hQ_gt_P := (hsc i).2
  have hP_reg := hP.2.2.2 i.succ j
  have hP_gt_Qtr := hsp.1 j
  rw [hPsgn] at hP_reg
  rw [hQsgn]
  linarith

/-! ### Truncated Formal-Character Filtration and Sharpness Counterexamples -/
/-- Finite set of compact signatures `γ : Fin p₀ → ℤ` interlacing `α : Fin (p₀ + 1) → ℤ`. -/
def compactBranchSet {p₀ : ℕ} (α : Fin (p₀ + 1) → ℤ) : Finset (Fin p₀ → ℤ) :=
  Fintype.piFinset fun j : Fin p₀ ↦ Finset.Icc (α j.succ) (α j.castSucc)
/-- Exact membership characterization of `compactBranchSet α`. -/
@[scoped simp] theorem mem_compactBranchSet_iff {p₀ : ℕ} {α : Fin (p₀ + 1) → ℤ} {γ : Fin p₀ → ℤ} :
    γ ∈ compactBranchSet α ↔ InterlacesSig α γ := by
  unfold compactBranchSet InterlacesSig
  rw [Fintype.mem_piFinset]
  exact forall_congr' fun _ ↦ by rw [Finset.mem_Icc, and_comm]
/-- Finite set of Pieri signatures `δ : Fin q₀ → ℤ` interlacing `β` up to transverse degree `D`. -/
def pieriFiltrationSet {q₀ : ℕ} (β : Fin q₀ → ℤ) (D : ℕ) : Finset (Fin q₀ → ℤ) :=
  (Fintype.piFinset fun j : Fin q₀ ↦ Finset.Icc (β j - (D : ℤ)) (β j)).filter
    fun δ ↦ PieriInterlaces β δ ∧ (∑ j : Fin q₀, (β j - δ j)) ≤ (D : ℤ)
/-- Exact membership characterization of `pieriFiltrationSet β D`. -/
@[scoped simp] theorem mem_pieriFiltrationSet_iff {q₀ : ℕ} {β : Fin q₀ → ℤ} {D : ℕ}
    {δ : Fin q₀ → ℤ} : δ ∈ pieriFiltrationSet β D ↔
      PieriInterlaces β δ ∧ (∑ j : Fin q₀, (β j - δ j)) ≤ (D : ℤ) := by
  unfold pieriFiltrationSet
  rw [Finset.mem_filter, Fintype.mem_piFinset]
  refine ⟨fun h ↦ h.2, fun ⟨hp, hsum⟩ ↦ ⟨fun j ↦ Finset.mem_Icc.mpr ⟨?_, hp.1 j⟩, hp, hsum⟩⟩
  have hsingle := Finset.single_le_sum (fun k _ ↦ sub_nonneg.mpr (hp.1 k)) (Finset.mem_univ j)
  linarith
/-- Truncated formal-character identity decomposing degree-`≤ D` multiplicities with `m = 1`. -/
theorem formalChar_filtration_decomp {p₀ q₀ : ℕ} {P : HolomorphicChamber (p₀ + 1) q₀}
    (hP : IsRegularChamber P) (hPsgn : P.chamberSign = 1) (D : ℕ)
    (μ : Fin p₀ → ℤ) (ν : Fin q₀ → ℤ) :
    (∑ γ ∈ compactBranchSet P.cptWeight, ∑ δ ∈ pieriFiltrationSet P.ncptWeight D,
        corankOneMult P ⟨γ, δ, 1⟩ * blattnerMult γ δ μ ν) =
      ∑ γ ∈ compactBranchSet P.cptWeight, ∑ δ ∈ pieriFiltrationSet P.ncptWeight D,
        blattnerMult γ δ μ ν :=
  Finset.sum_congr rfl fun γ hγ ↦ Finset.sum_congr rfl fun δ hδ ↦ by
    have hm1 : corankOneMult P ⟨γ, δ, 1⟩ = 1 := by
      unfold corankOneMult
      rw [ite_eq_left_iff.mpr fun hc ↦ absurd ⟨hPsgn, rfl⟩ hc,
        det_compactStepMat_of_interlaces (mem_compactBranchSet_iff.mp hγ),
        det_pieriStepMat_of_pieri hP.2.1 (mem_pieriFiltrationSet_iff.mp hδ).1, mul_one]
    rw [hm1, one_mul]
/-- Sharpness (i-a): single-index compact Harish-Chandra interlacing failure forces `m = 0`. -/
theorem corankOneMult_zero_of_cpt_fail {p₀ q₀ : ℕ} {P : HolomorphicChamber (p₀ + 1) q₀}
    {Q : HolomorphicChamber p₀ q₀} (hP : IsRegularChamber P) (hPsgn : P.chamberSign = 1)
    (hQα : IsDominantSig Q.cptWeight) (hQβ : IsDominantSig Q.ncptWeight) (k : Fin p₀)
    (hfail : hcCompactCoord P k.castSucc ≤ hcCompactCoord Q k ∨
      hcCompactCoord Q k ≤ hcCompactCoord P k.succ) : corankOneMult P Q = 0 := by
  rcases (corankOneMult_bounds hP.1 hP.2.1 hQα hQβ).2.2 with h0 | h1
  · exact h0
  · obtain ⟨h₁, h₂⟩ := ((corankOneMult_eq_one_iff_hc hP hPsgn hQα hQβ).mp h1).2.1 k
    exact hfail.elim (fun _ ↦ by linarith) (fun _ ↦ by linarith)
/-- Sharpness (i-b): single-index transverse Harish-Chandra Pieri failure forces `m = 0`. -/
theorem corankOneMult_zero_of_trans_fail {p₀ q₀ : ℕ} {P : HolomorphicChamber (p₀ + 1) q₀}
    {Q : HolomorphicChamber p₀ q₀} (hP : IsRegularChamber P) (hPsgn : P.chamberSign = 1)
    (hQα : IsDominantSig Q.cptWeight) (hQβ : IsDominantSig Q.ncptWeight) (j : Fin q₀)
    (hfail : hcTransCoord P j ≤ hcTransCoord Q j) : corankOneMult P Q = 0 :=
  (corankOneMult_bounds hP.1 hP.2.1 hQα hQβ).2.2.elim id fun h1 ↦
    absurd (((corankOneMult_eq_one_iff_hc hP hPsgn hQα hQβ).mp h1).2.2.1 j) (not_lt_of_ge hfail)
/-- Corank-2 branching multiplicity across intermediate $U(p_0 + 1, q_0)$ discrete summands. -/
def corankTwoMult {p₀ q₀ : ℕ} (P : HolomorphicChamber (p₀ + 2) q₀)
    (R : HolomorphicChamber p₀ q₀) : ℤ :=
  ∑ γ ∈ compactBranchSet P.cptWeight, ∑ κ ∈ pieriFiltrationSet P.ncptWeight (transverseDeg P R),
    corankOneMult P ⟨γ, κ, P.chamberSign⟩ * corankOneMult ⟨γ, κ, P.chamberSign⟩ R
private def dropLastVec {q' : ℕ} (c : ℤ) (k : ℕ) : Fin (q' + 1) → ℤ :=
  Fin.lastCases (c - (k : ℤ)) (fun _ ↦ c)
private theorem dropLastVec_last {q' : ℕ} (c : ℤ) (k : ℕ) :
    dropLastVec c k (Fin.last q') = c - (k : ℤ) := Fin.lastCases_last
private theorem dropLastVec_castSucc {q' : ℕ} (c : ℤ) (k : ℕ) (r : Fin q') :
    dropLastVec c k r.castSucc = c := Fin.lastCases_castSucc r
private theorem isDominantSig_lastDrop {q' : ℕ} (c : ℤ) (k : ℕ) :
    IsDominantSig (dropLastVec (q' := q') c k) := by
  rw [isDominantSig_succ_iff]
  rcases q' with _ | m
  · exact fun j ↦ nomatch j
  · exact fun j ↦ Fin.lastCases (by
      rw [Fin.succ_last, dropLastVec_last, dropLastVec_castSucc]
      omega) (fun r ↦ by
      have hs : r.castSucc.succ = r.succ.castSucc := rfl
      rw [hs, dropLastVec_castSucc, dropLastVec_castSucc]) j
private theorem dropLastVec_zero {q' : ℕ} (c : ℤ) :
    dropLastVec (q' := q') c 0 = fun _ ↦ c := funext fun j ↦
  Fin.lastCases (by rw [dropLastVec_last, Nat.cast_zero, sub_zero]) (dropLastVec_castSucc c 0) j
private theorem pieri_dropLastVec {q' : ℕ} (c : ℤ) {a b : ℕ} (hab : a ≤ b) :
    PieriInterlaces (dropLastVec (q' := q') c a) (dropLastVec c b) :=
  ⟨fun j ↦ Fin.lastCases (by
    rw [dropLastVec_last, dropLastVec_last]
    omega) (fun r ↦ by rw [dropLastVec_castSucc, dropLastVec_castSucc]) j, fun m hm ↦ by
    let mf : Fin q' := ⟨m, Nat.succ_lt_succ_iff.mp hm⟩
    have hc : (⟨m, Nat.lt_of_succ_lt hm⟩ : Fin (q' + 1)) = mf.castSucc := rfl
    rw [hc, dropLastVec_castSucc]
    exact Fin.lastCases (by
      rw [dropLastVec_last]
      omega) (fun r ↦ by rw [dropLastVec_castSucc]) (⟨m + 1, hm⟩ : Fin (q' + 1))⟩
/-- Sharpness (ii): corank-`2` restriction yields multiplicity `≥ d + 1` (`≥ 2` for `d ≥ 1`). -/
theorem corankTwoMult_ge_succ (p₀ q' d : ℕ) (c : ℤ) :
    ((d + 1 : ℕ) : ℤ) ≤ corankTwoMult (p₀ := p₀) (q₀ := q' + 1)
      ⟨fun _ ↦ c + (p₀ : ℤ) + (q' : ℤ) + 4, fun _ ↦ c, 1⟩
      ⟨fun _ ↦ c + (p₀ : ℤ) + (q' : ℤ) + 4, Fin.lastCases (c - (d : ℤ)) (fun _ ↦ c), 1⟩ := by
  let v₀ : ℤ := c + (p₀ : ℤ) + (q' : ℤ) + 4
  let P : HolomorphicChamber (p₀ + 2) (q' + 1) := ⟨fun _ ↦ v₀, fun _ ↦ c, 1⟩
  let R : HolomorphicChamber p₀ (q' + 1) := ⟨fun _ ↦ v₀, dropLastVec c d, 1⟩
  let γ₀ : Fin (p₀ + 1) → ℤ := fun _ ↦ v₀
  have hγ₀_mem : γ₀ ∈ compactBranchSet P.cptWeight :=
    mem_compactBranchSet_iff.mpr fun _ ↦ ⟨le_rfl, le_rfl⟩
  have hPnc : P.ncptWeight = dropLastVec c 0 := (dropLastVec_zero c).symm
  have hdeg : transverseDeg P R = d := by
    unfold transverseDeg
    dsimp only [P, R]
    rw [Fin.sum_univ_castSucc, dropLastVec_last,
      Finset.sum_eq_zero fun i _ ↦ by rw [dropLastVec_castSucc, sub_self], zero_add]
    omega
  have hκ_nn : ∀ γ ∈ compactBranchSet P.cptWeight, ∀ κ ∈ pieriFiltrationSet P.ncptWeight
      (transverseDeg P R), 0 ≤ corankOneMult P ⟨γ, κ, P.chamberSign⟩ *
        corankOneMult ⟨γ, κ, P.chamberSign⟩ R := fun γ hγ κ hκ ↦ by
    have hiγ := mem_compactBranchSet_iff.mp hγ
    have hγ_dom : IsDominantSig γ := fun i j _ ↦ (hiγ j).1.trans (hiγ i).2
    have hpκ := (mem_pieriFiltrationSet_iff.mp hκ).1
    have hκ_dom : IsDominantSig κ := (isDominantSig_succ_iff κ).mpr fun j ↦
      (hpκ.1 j.succ).trans (hpκ.2 j.val j.succ.isLt)
    exact mul_nonneg
      (corankOneMult_bounds (fun _ _ _ ↦ le_rfl) (fun _ _ _ ↦ le_rfl) hγ_dom hκ_dom).1
      (corankOneMult_bounds hγ_dom hκ_dom (fun _ _ _ ↦ le_rfl) (isDominantSig_lastDrop c d)).1
  change ((d + 1 : ℕ) : ℤ) ≤ corankTwoMult P R
  unfold corankTwoMult
  refine le_trans ?_ (Finset.single_le_sum
    (fun γ hγ ↦ Finset.sum_nonneg fun κ hκ ↦ hκ_nn γ hγ κ hκ) hγ₀_mem)
  let emb : ℕ ↪ (Fin (q' + 1) → ℤ) := ⟨dropLastVec c, fun k₁ k₂ heq ↦ by
    have hl := congrFun heq (Fin.last q')
    rw [dropLastVec_last, dropLastVec_last] at hl
    omega⟩
  have hemb : ∀ k : ℕ, emb k = dropLastVec c k := fun _ ↦ rfl
  have hsub : (Finset.range (d + 1)).map emb ⊆
      pieriFiltrationSet P.ncptWeight (transverseDeg P R) := by
    rw [hdeg]
    intro κ hκ
    rcases Finset.mem_map.mp hκ with ⟨k, hk, rfl⟩
    rw [hemb k]
    refine mem_pieriFiltrationSet_iff.mpr ⟨hPnc ▸ pieri_dropLastVec c (Nat.zero_le k), ?_⟩
    dsimp only [P]
    rw [Fin.sum_univ_castSucc, dropLastVec_last,
      Finset.sum_eq_zero fun i _ ↦ by rw [dropLastVec_castSucc, sub_self], zero_add]
    have hk' := Finset.mem_range.mp hk
    omega
  refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg hsub fun κ hκ _ ↦ hκ_nn γ₀ hγ₀_mem κ hκ)
  rw [Finset.sum_map]
  have hone : ∀ k ∈ Finset.range (d + 1), corankOneMult P ⟨γ₀, emb k, P.chamberSign⟩ *
      corankOneMult ⟨γ₀, emb k, P.chamberSign⟩ R = 1 := fun k hk ↦ by
    rw [hemb k]
    have hk' : k ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hm₁ : corankOneMult P ⟨γ₀, dropLastVec c k, 1⟩ = 1 := by
      unfold corankOneMult
      dsimp only [P]
      rw [ite_eq_left_iff.mpr fun hc ↦ absurd ⟨rfl, rfl⟩ hc,
        det_compactStepMat_of_interlaces (fun _ ↦ ⟨le_rfl, le_rfl⟩),
        det_pieriStepMat_of_pieri (fun _ _ _ ↦ le_rfl)
          (dropLastVec_zero c ▸ pieri_dropLastVec c (Nat.zero_le k)), mul_one]
    have hm₂ : corankOneMult ⟨γ₀, dropLastVec c k, 1⟩ R = 1 := by
      unfold corankOneMult
      dsimp only [R]
      rw [ite_eq_left_iff.mpr fun hc ↦ absurd ⟨rfl, rfl⟩ hc,
        det_compactStepMat_of_interlaces (fun _ ↦ ⟨le_rfl, le_rfl⟩),
        det_pieriStepMat_of_pieri (isDominantSig_lastDrop c k) (pieri_dropLastVec c hk'), mul_one]
    exact (congrArg₂ (· * ·) hm₁ hm₂).trans (mul_one 1)
  rw [Finset.sum_congr rfl hone, Finset.sum_const, Finset.card_range, nsmul_one]

/-! ### Non-Degenerate Ground Instances and Closed Verifications -/
/-- First non-degenerate ground `HolomorphicChamber` on $U(3, 2)$ (`chamberSign = 1`). -/
def groundParentHol : HolomorphicChamber 3 2 := ⟨![9, 7, 6], ![0, -2], 1⟩
/-- Second non-degenerate ground `HolomorphicChamber` on $U(3, 2)$ (`chamberSign = -1`). -/
def groundParentAnti : HolomorphicChamber 3 2 := ⟨![-5, -7, -10], ![3, 1], -1⟩
/-- Non-degenerate occurring child `HolomorphicChamber` on $U(2, 2)$. -/
def groundChildHol : HolomorphicChamber 2 2 := ⟨![8, 6], ![-1, -3], 1⟩
/-- Non-degenerate non-interlacing child `HolomorphicChamber` on $U(2, 2)$ failing at index `0`. -/
def groundChildFail : HolomorphicChamber 2 2 := ⟨![10, 6], ![-1, -3], 1⟩
/-- Active ground `CorankOneBranch 2 2` instance with multiplicity `1` within cutoff `4`. -/
def groundBranchOne : CorankOneBranch 2 2 := ⟨groundParentHol, groundChildHol, 4⟩
/-- Vanishing ground `CorankOneBranch 2 2` instance with multiplicity `0` within cutoff `3`. -/
def groundBranchZero : CorankOneBranch 2 2 := ⟨groundParentHol, groundChildFail, 3⟩
/-- Closed verification of regular chamber conditions and chamber compatibility on ground pairs. -/
theorem regular_groundChambers :
    IsRegularChamber groundParentHol ∧ IsRegularChamber groundParentAnti ∧
      IsChamberCompat groundParentHol groundChildHol := by decide
/-- Closed verification of signature interlacing and strict Harish-Chandra parameter interlacing. -/
theorem hcInterlacing_groundPair :
    InterlacesSig groundParentHol.cptWeight groundChildHol.cptWeight ∧
      PieriInterlaces groundParentHol.ncptWeight groundChildHol.ncptWeight ∧
      StrictInterlaces (hcCompactCoord groundParentHol) (hcCompactCoord groundChildHol) ∧
      StrictPieri (hcTransCoord groundParentHol) (hcTransCoord groundChildHol) := by decide
/-- Closed verification of `rhoCosetOrderIso`, `rhoHalfCoord ℚ`, and `dualChamber`. -/
theorem rhoOrderIso_and_half_ground :
    (rhoCosetOrderIso 3 groundParentHol.cptWeight).val 0 = 20 ∧
      rhoHalfCoord ℚ groundParentHol.cptWeight 1 < rhoHalfCoord ℚ groundParentHol.cptWeight 0 ∧
      (dualChamber groundChildFail).chamberSign = -1 := by
  refine ⟨by decide, ?_, by decide⟩
  simp only [rhoHalfCoord, Units.val_inv_eq_inv_val, Units.val_mk0, groundParentHol]
  norm_num [rhoDoubled]
/-- Closed verification of `weylAltMatrix`, `compactBranchMult`, `compactProdMult`, `rowInc`. -/
theorem compact_and_koszul_ground :
    (weylAltMatrix ![2, 0] ![3, 1]).det = (8 : ℤ) ∧
      compactBranchMult groundParentHol.cptWeight groundChildHol.cptWeight = 1 ∧
      compactProdMult groundParentHol.cptWeight groundParentHol.ncptWeight
        groundChildHol.cptWeight groundParentHol.ncptWeight = 1 ∧
      rowInc ({(0, 1)} : Finset (Fin 2 × Fin 2)) 0 +
        colInc ({(0, 1)} : Finset (Fin 2 × Fin 2)) 1 = 2 := by decide
/-- Closed verification of `pairBranchMult`, `transverseDeg`, and finite filtration supports. -/
theorem pairBranchMult_ground :
    pairBranchMult groundBranchOne = 1 ∧ pairBranchMult groundBranchZero = 0 ∧
      transverseDeg groundParentHol groundChildHol = 2 ∧
      (compactBranchSet groundParentHol.cptWeight).card *
        (pieriFiltrationSet groundParentHol.ncptWeight 2).card > 0 :=
  ⟨by decide, by decide, by decide, Nat.mul_pos
    (Finset.card_pos.mpr ⟨groundChildHol.cptWeight, mem_compactBranchSet_iff.mpr (by decide)⟩)
    (Finset.card_pos.mpr ⟨groundChildHol.ncptWeight, mem_pieriFiltrationSet_iff.mpr (by decide)⟩)⟩
/-- Closed verification of `blattnerMult`, `transverseBox`, filtration maps, and `m ≥ 2`. -/
theorem blattner_and_corankTwo_ground :
    blattnerMult groundChildHol.cptWeight groundChildHol.ncptWeight
        groundChildHol.cptWeight groundChildHol.ncptWeight = 1 ∧
      (transverseBox 2 (![2, 1] : Fin 2 → ℤ)).card = 2 ∧
      transverseAccumMap ℤ 2 (koszulDiffMap ℤ 2 ![3, 7, 12]) = ![3, 7, 12] ∧
      2 ≤ corankTwoMult
        (⟨fun _ ↦ 7, fun _ ↦ 0, 1⟩ : HolomorphicChamber 4 2)
        (⟨fun _ ↦ 7, Fin.lastCases (-1) (fun _ ↦ 0), 1⟩ : HolomorphicChamber 2 2) :=
  ⟨blattnerMult_self (by decide) (by decide), by decide, by decide, corankTwoMult_ge_succ 2 1 1 0⟩

end RepresentationTheory.RealReductive.AdmissibleBranchMult
