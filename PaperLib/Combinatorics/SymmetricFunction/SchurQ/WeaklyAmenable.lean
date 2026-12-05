module

public import PaperLib.Combinatorics.SymmetricFunction.SchurQ.SkewDiagram
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.RingTheory.MvPowerSeries.Basic

import Mathlib.Tactic.Positivity

/-!
# Weakly Amenable Tableaux and Skew Schur $Q$-Polynomials

Combinatorial theory of weakly amenable tableaux and skew Schur $Q$-polynomials over arbitrary
finite cell sets `S : Finset (ℕ × ℕ)` (covering ordinary, ribbon, and shifted skew diagrams),
translation invariance, the single-variable Euler-characteristic bijection and disconnected
component additivity, and squarefree-monomial positivity.

## Main declarations

* `SchurQ.SignedLetter`, `SignedLetter.orderIsoNat`, `BoundedSignedLetter`,
  `boundedSignedLetterEquivProd`, `boundedSignedLetterOrderIsoFin`.
* `IsRowColConvex`, `IsSkewDiagram.isRowColConvex`, `IsWeaklyAmenable`,
  `isWeaklyAmenable_iff_adjacent`, `WeaklyAmenableTableau`, `BoundedWAT`,
  `contentFiberEquivBounded`.
* `skewSchurQPoly`, `BoundedWAT.translateEquiv`, `skewSchurQPoly_shiftCells`,
  `schurQSeries`, `coeff_schurQSeries_mapDomain`.
* `vertEdges`, `horizEdges`, `vertEdges_shiftCells`, `horizEdges_shiftCells`, `vertEdges_union`,
  `horizEdges_union`, `card_sub_vertEdges_horizEdges_union`, `one_le_card_sub_vertEdges_horizEdges`,
  `isEmpty_boundedWAT_one_of_containsTwoByTwo`, `skewSchurQPoly_one_eq_zero_of_containsTwoByTwo`,
  `boundedWATOneEquiv`, `card_boundedWAT_one`, `skewSchurQPoly_one_eq_smul_X_pow`.
* `pow_two_le_coeff_skewSchurQPoly_ones`, `skewSchurQPoly_ne_zero`, `skewSchurQPoly_add_ne_zero`.
* Witnesses: `twoByTwo`, `hookThree`, `containsTwoByTwo_twoByTwo`, `not_containsTwoByTwo_hookThree`,
  `skewSchurQPoly_one_twoByTwo`, `card_boundedWAT_one_hookThree`, `skewSchurQPoly_one_hookThree`,
  `exists_weaklyAmenable_and_not`.
-/

public section

namespace SchurQ
open Finset MvPolynomial

/-! ### 1. Signed letters and bounded signed letters -/

/-- A signed letter in `0' < 0 < 1' < 1 < ⋯`: `isUnprimed = false` is `k'`, `true` is `k`. -/
@[ext] structure SignedLetter where
  /-- Natural-number rank `k` of `k'` or `k`. -/
  rank : ℕ
  /-- `false` for primed `k'`, `true` for unprimed `k`. -/
  isUnprimed : Bool
  deriving DecidableEq, Repr

namespace SignedLetter
/-- The primed letter `k'` of rank `k`. -/
def primed (k : ℕ) : SignedLetter := ⟨k, false⟩

/-- The unprimed letter `k` of rank `k`. -/
def unprimed (k : ℕ) : SignedLetter := ⟨k, true⟩

/-- Whether a signed letter is primed (`!a.isUnprimed`). -/
def isPrimed (a : SignedLetter) : Bool := !a.isUnprimed

theorem primed_def (k : ℕ) : primed k = ⟨k, false⟩ := (rfl)

theorem unprimed_def (k : ℕ) : unprimed k = ⟨k, true⟩ := (rfl)

theorem isPrimed_def (a : SignedLetter) : a.isPrimed = !a.isUnprimed := (rfl)

@[simp, grind =] theorem rank_primed (k : ℕ) : (primed k).rank = k := (rfl)

@[simp, grind =] theorem isUnprimed_primed (k : ℕ) : (primed k).isUnprimed = false := (rfl)

@[simp, grind =] theorem isPrimed_primed (k : ℕ) : (primed k).isPrimed = true := (rfl)

@[simp, grind =] theorem rank_unprimed (k : ℕ) : (unprimed k).rank = k := (rfl)

@[simp, grind =] theorem isUnprimed_unprimed (k : ℕ) : (unprimed k).isUnprimed = true := (rfl)

@[simp, grind =] theorem isPrimed_unprimed (k : ℕ) : (unprimed k).isPrimed = false := (rfl)

@[simp] theorem primed_ne_unprimed (j k : ℕ) : primed j ≠ unprimed k := fun h ↦ by
  simpa using congrArg isUnprimed h

@[simp] theorem unprimed_ne_primed (j k : ℕ) : unprimed j ≠ primed k :=
  (primed_ne_unprimed k j).symm

/-- Canonical position in `ℕ`: `a ↦ 2 * a.rank + a.isUnprimed.toNat`. -/
def toNat (a : SignedLetter) : ℕ := 2 * a.rank + a.isUnprimed.toNat

/-- Inverse of `SignedLetter.toNat`: `2k ↦ k'` and `2k + 1 ↦ k`. -/
def ofNat (m : ℕ) : SignedLetter := ⟨m / 2, decide (m % 2 = 1)⟩

theorem toNat_def (a : SignedLetter) : a.toNat = 2 * a.rank + a.isUnprimed.toNat := (rfl)

theorem ofNat_def (m : ℕ) : ofNat m = ⟨m / 2, decide (m % 2 = 1)⟩ := (rfl)

@[simp, grind =] theorem toNat_primed (k : ℕ) : (primed k).toNat = 2 * k := by simp [toNat_def]

@[simp, grind =] theorem toNat_unprimed (k : ℕ) : (unprimed k).toNat = 2 * k + 1 := by
  simp [toNat_def]

@[simp] theorem ofNat_toNat (a : SignedLetter) : ofNat a.toNat = a := by
  rcases a with ⟨k, b⟩; cases b <;> ext <;> simp [toNat_def, ofNat_def]
  omega

@[simp] theorem toNat_ofNat (m : ℕ) : (ofNat m).toNat = m := by
  simp only [toNat_def, ofNat_def]; by_cases hm : m % 2 = 1 <;> simp [hm] <;> omega

theorem toNat_injective : Function.Injective toNat := Function.LeftInverse.injective ofNat_toNat

/-- Linear order on `SignedLetter` matching `0' < 0 < 1' < 1 < ⋯`. -/
instance instLinearOrder : LinearOrder SignedLetter := LinearOrder.lift' toNat toNat_injective

/-- Decidable `≤` on `SignedLetter` via `SignedLetter.toNat`. -/
instance instDecidableLE : DecidableLE SignedLetter := fun a b ↦
  inferInstanceAs (Decidable (a.toNat ≤ b.toNat))

/-- Decidable `<` on `SignedLetter` via `SignedLetter.toNat`. -/
instance instDecidableLT : DecidableLT SignedLetter := fun a b ↦
  inferInstanceAs (Decidable (a.toNat < b.toNat))

@[simp, grind =] theorem le_iff_toNat_le (a b : SignedLetter) : a ≤ b ↔ a.toNat ≤ b.toNat :=
  (Iff.rfl)

@[simp, grind =] theorem lt_iff_toNat_lt (a b : SignedLetter) : a < b ↔ a.toNat < b.toNat :=
  (Iff.rfl)

/-- Explicit order isomorphism `SignedLetter ≃o ℕ`. -/
def orderIsoNat : SignedLetter ≃o ℕ :=
  ⟨⟨toNat, ofNat, ofNat_toNat, toNat_ofNat⟩, Iff.rfl⟩

@[simp, grind =] theorem orderIsoNat_apply (a : SignedLetter) : orderIsoNat a = a.toNat := (rfl)

@[simp, grind =] theorem orderIsoNat_symm_apply (m : ℕ) : orderIsoNat.symm m = ofNat m := (rfl)

/-- Lexicographic characterization of `≤` on `SignedLetter`. -/
theorem le_iff (a b : SignedLetter) :
    a ≤ b ↔ a.rank < b.rank ∨ (a.rank = b.rank ∧ a.isUnprimed ≤ b.isUnprimed) := by
  rcases a with ⟨_, b₁⟩; rcases b with ⟨_, b₂⟩
  cases b₁ <;> cases b₂ <;> simp [toNat_def] <;> omega

/-- Lexicographic characterization of `<` on `SignedLetter`. -/
theorem lt_iff (a b : SignedLetter) :
    a < b ↔ a.rank < b.rank ∨ (a.rank = b.rank ∧ a.isUnprimed = false ∧ b.isUnprimed = true) := by
  rcases a with ⟨_, b₁⟩; rcases b with ⟨_, b₂⟩
  cases b₁ <;> cases b₂ <;> simp [toNat_def] <;> omega

theorem rank_le_of_le {a b : SignedLetter} (h : a ≤ b) : a.rank ≤ b.rank := by
  rw [le_iff] at h; omega

theorem lt_of_rank_lt {a b : SignedLetter} (h : a.rank < b.rank) : a < b :=
  (lt_iff a b).mpr (.inl h)

theorem primed_lt_unprimed (k : ℕ) : primed k < unprimed k := by simp [toNat_def]

theorem unprimed_lt_primed_succ (k : ℕ) : unprimed k < primed (k + 1) := by
  rw [lt_iff_toNat_lt, toNat_unprimed, toNat_primed]; omega

theorem eq_primed_zero_of_le {a : SignedLetter} (h : a ≤ primed 0) : a = primed 0 := by
  rcases a with ⟨_, b⟩; cases b <;> simp [toNat_def, primed_def] at h ⊢; omega

theorem eq_primed_or_unprimed_of_rank_eq (a : SignedLetter) (k : ℕ) (h : a.rank = k) :
    a = primed k ∨ a = unprimed k := by
  rcases a with ⟨_, b⟩; dsimp at h; subst h; cases b <;> simp [primed_def, unprimed_def]
end SignedLetter

open SignedLetter (primed unprimed)

/-- Signed letters whose underlying rank is strictly less than `n`. -/
abbrev BoundedSignedLetter (n : ℕ) : Type := {a : SignedLetter // a.rank < n}

/-- Explicit bijection `BoundedSignedLetter n ≃ Fin n × Bool`. -/
def boundedSignedLetterEquivProd (n : ℕ) : BoundedSignedLetter n ≃ Fin n × Bool :=
  ⟨fun a ↦ (⟨a.1.rank, a.2⟩, a.1.isUnprimed), fun p ↦ ⟨⟨p.1.1, p.2⟩, p.1.2⟩,
   fun ⟨⟨_, _⟩, _⟩ ↦ rfl, fun ⟨⟨_, _⟩, _⟩ ↦ rfl⟩

@[simp] theorem boundedSignedLetterEquivProd_apply (n : ℕ) (a : BoundedSignedLetter n) :
    boundedSignedLetterEquivProd n a = (⟨a.1.rank, a.2⟩, a.1.isUnprimed) := (rfl)

@[simp] theorem boundedSignedLetterEquivProd_symm_apply (n : ℕ) (p : Fin n × Bool) :
    (boundedSignedLetterEquivProd n).symm p = ⟨⟨p.1.1, p.2⟩, p.1.2⟩ := (rfl)

/-- Explicit order isomorphism `BoundedSignedLetter n ≃o Fin (2 * n)`. -/
def boundedSignedLetterOrderIsoFin (n : ℕ) : BoundedSignedLetter n ≃o Fin (2 * n) where
  toFun a := ⟨a.1.toNat, by
    rw [SignedLetter.toNat_def]; have := a.2; cases a.1.isUnprimed <;> simp <;> omega⟩
  invFun m := ⟨SignedLetter.ofNat m.1, by rw [SignedLetter.ofNat_def]; dsimp; have := m.2; omega⟩
  left_inv a := Subtype.ext (SignedLetter.ofNat_toNat a.1)
  right_inv m := Fin.ext (SignedLetter.toNat_ofNat m.1)
  map_rel_iff' := Iff.rfl

@[simp] theorem coe_boundedSignedLetterOrderIsoFin_apply (n : ℕ) (a : BoundedSignedLetter n) :
    ((boundedSignedLetterOrderIsoFin n a : Fin (2 * n)) : ℕ) = a.1.toNat := (rfl)

@[simp] theorem coe_boundedSignedLetterOrderIsoFin_symm_apply (n : ℕ) (m : Fin (2 * n)) :
    ((boundedSignedLetterOrderIsoFin n).symm m : SignedLetter) = SignedLetter.ofNat m.1 := (rfl)

/-- Computable `Fintype` instance on `BoundedSignedLetter n`. -/
instance instFintypeBoundedSignedLetter (n : ℕ) : Fintype (BoundedSignedLetter n) :=
  Fintype.ofEquiv (Fin n × Bool) (boundedSignedLetterEquivProd n).symm

/-- There are `2 * n` signed letters of rank `< n`. -/
theorem card_boundedSignedLetter (n : ℕ) : Fintype.card (BoundedSignedLetter n) = 2 * n := by
  rw [Fintype.card_congr (boundedSignedLetterEquivProd n), Fintype.card_prod,
    Fintype.card_fin, Fintype.card_bool, mul_comm]

/-! ### 2. Convexity and weakly amenable fillings -/

/-- `S` is **row- and column-convex** if every horizontal or vertical segment in `S` lies in `S`. -/
def IsRowColConvex (S : Finset (ℕ × ℕ)) : Prop :=
  (∀ i j₁ j₂ j : ℕ, (i, j₁) ∈ S → (i, j₂) ∈ S → j₁ ≤ j → j ≤ j₂ → (i, j) ∈ S) ∧
  (∀ i₁ i₂ i j : ℕ, (i₁, j) ∈ S → (i₂, j) ∈ S → i₁ ≤ i → i ≤ i₂ → (i, j) ∈ S)

theorem isRowColConvex_def (S : Finset (ℕ × ℕ)) :
    IsRowColConvex S ↔
      (∀ i j₁ j₂ j : ℕ, (i, j₁) ∈ S → (i, j₂) ∈ S → j₁ ≤ j → j ≤ j₂ → (i, j) ∈ S) ∧
      (∀ i₁ i₂ i j : ℕ, (i₁, j) ∈ S → (i₂, j) ∈ S → i₁ ≤ i → i ≤ i₂ → (i, j) ∈ S) := (Iff.rfl)

theorem IsSkewDiagram.isRowColConvex {S : Finset (ℕ × ℕ)} (h : IsSkewDiagram S) :
    IsRowColConvex S :=
  ⟨fun i j₁ j₂ j h₁ h₂ a b ↦ h (i, j₁) h₁ (i, j₂) h₂ (i, j) le_rfl le_rfl a b,
   fun i₁ i₂ i j h₁ h₂ a b ↦ h (i₁, j) h₁ (i₂, j) h₂ (i, j) a b le_rfl le_rfl⟩

/-- A filling `T : ℕ × ℕ → SignedLetter` of `S` is **weakly amenable** if rows and columns weakly
increase, primed entries are strict in rows, and unprimed entries are strict in columns. -/
def IsWeaklyAmenable (S : Finset (ℕ × ℕ)) (T : ℕ × ℕ → SignedLetter) : Prop :=
  (∀ i j₁ j₂ : ℕ, (i, j₁) ∈ S → (i, j₂) ∈ S → j₁ < j₂ →
    T (i, j₁) ≤ T (i, j₂) ∧ (T (i, j₁) = T (i, j₂) → (T (i, j₁)).isUnprimed = true)) ∧
  (∀ i₁ i₂ j : ℕ, (i₁, j) ∈ S → (i₂, j) ∈ S → i₁ < i₂ →
    T (i₁, j) ≤ T (i₂, j) ∧ (T (i₁, j) = T (i₂, j) → (T (i₁, j)).isUnprimed = false))

theorem isWeaklyAmenable_def (S : Finset (ℕ × ℕ)) (T : ℕ × ℕ → SignedLetter) :
    IsWeaklyAmenable S T ↔
      (∀ i j₁ j₂ : ℕ, (i, j₁) ∈ S → (i, j₂) ∈ S → j₁ < j₂ →
        T (i, j₁) ≤ T (i, j₂) ∧ (T (i, j₁) = T (i, j₂) → (T (i, j₁)).isUnprimed = true)) ∧
      (∀ i₁ i₂ j : ℕ, (i₁, j) ∈ S → (i₂, j) ∈ S → i₁ < i₂ →
        T (i₁, j) ≤ T (i₂, j) ∧ (T (i₁, j) = T (i₂, j) → (T (i₁, j)).isUnprimed = false)) :=
  (Iff.rfl)

theorem IsWeaklyAmenable.row {S : Finset (ℕ × ℕ)} {T : ℕ × ℕ → SignedLetter}
    (h : IsWeaklyAmenable S T) {i j₁ j₂ : ℕ} (h₁ : (i, j₁) ∈ S) (h₂ : (i, j₂) ∈ S)
    (hj : j₁ < j₂) :
    T (i, j₁) ≤ T (i, j₂) ∧ (T (i, j₁) = T (i, j₂) → (T (i, j₁)).isUnprimed = true) :=
  h.1 i j₁ j₂ h₁ h₂ hj

theorem IsWeaklyAmenable.col {S : Finset (ℕ × ℕ)} {T : ℕ × ℕ → SignedLetter}
    (h : IsWeaklyAmenable S T) {i₁ i₂ j : ℕ} (h₁ : (i₁, j) ∈ S) (h₂ : (i₂, j) ∈ S)
    (hi : i₁ < i₂) :
    T (i₁, j) ≤ T (i₂, j) ∧ (T (i₁, j) = T (i₂, j) → (T (i₁, j)).isUnprimed = false) :=
  h.2 i₁ i₂ j h₁ h₂ hi

theorem IsWeaklyAmenable.mono {S₁ S₂ : Finset (ℕ × ℕ)} {T : ℕ × ℕ → SignedLetter}
    (hsub : S₁ ⊆ S₂) (h : IsWeaklyAmenable S₂ T) : IsWeaklyAmenable S₁ T :=
  ⟨fun i j₁ j₂ h₁ h₂ hj ↦ h.1 i j₁ j₂ (hsub h₁) (hsub h₂) hj,
   fun i₁ i₂ j h₁ h₂ hi ↦ h.2 i₁ i₂ j (hsub h₁) (hsub h₂) hi⟩

theorem isWeaklyAmenable_congr {S : Finset (ℕ × ℕ)} {T U : ℕ × ℕ → SignedLetter}
    (h : ∀ c ∈ S, T c = U c) : IsWeaklyAmenable S T ↔ IsWeaklyAmenable S U := by
  constructor <;> intro hwa <;> refine ⟨fun i j₁ j₂ h₁ h₂ hj ↦ ?_, fun i₁ i₂ j h₁ h₂ hi ↦ ?_⟩
  · simpa only [← h _ h₁, ← h _ h₂] using hwa.1 i j₁ j₂ h₁ h₂ hj
  · simpa only [← h _ h₁, ← h _ h₂] using hwa.2 i₁ i₂ j h₁ h₂ hi
  · simpa only [h _ h₁, h _ h₂] using hwa.1 i j₁ j₂ h₁ h₂ hj
  · simpa only [h _ h₁, h _ h₂] using hwa.2 i₁ i₂ j h₁ h₂ hi

/-- On a skew diagram (order-convex cell set) `S`, entries of a weakly amenable filling are
monotone with respect to the product order on `ℕ × ℕ`. -/
theorem IsWeaklyAmenable.entry_le_of_le {S : Finset (ℕ × ℕ)} (hconv : IsSkewDiagram S)
    {T : ℕ × ℕ → SignedLetter} (hT : IsWeaklyAmenable S T) {c₁ c₂ : ℕ × ℕ}
    (h₁ : c₁ ∈ S) (h₂ : c₂ ∈ S) (hle : c₁ ≤ c₂) : T c₁ ≤ T c₂ := by
  have hm := hconv c₁ h₁ c₂ h₂ (c₁.1, c₂.2) le_rfl hle.1 hle.2 le_rfl
  exact (hle.2.eq_or_lt.elim (fun he ↦ by rw [show c₁ = (c₁.1, c₂.2) from Prod.ext rfl he])
      fun hlt ↦ (hT.1 c₁.1 c₁.2 c₂.2 h₁ hm hlt).1).trans
    (hle.1.eq_or_lt.elim (fun he ↦ by rw [show (c₁.1, c₂.2) = c₂ from Prod.ext he rfl])
      fun hlt ↦ (hT.2 c₁.1 c₂.1 c₂.2 hm h₂ hlt).1)

private lemma wa_chain {P : ℕ → Prop} {f : ℕ → SignedLetter} {flag : Bool}
    (hconv : ∀ a b c, P a → P b → a ≤ c → c ≤ b → P c)
    (hadj : ∀ k, P k → P (k + 1) → f k ≤ f (k + 1) ∧ (f k = f (k + 1) → (f k).isUnprimed = flag))
    {a b : ℕ} (ha : P a) (hb : P b) (hlt : a < b) :
    f a ≤ f b ∧ (f a = f b → (f a).isUnprimed = flag) := by
  induction b, hlt using Nat.le_induction with
  | base => exact hadj a ha hb
  | succ k hk ih =>
    have hm := hconv a (k + 1) k ha hb (Nat.le_of_succ_le hk) (Nat.le_succ k)
    obtain ⟨hle₁, heq₁⟩ := ih hm; obtain ⟨hle₂, _⟩ := hadj k hm hb
    exact ⟨hle₁.trans hle₂, fun heq ↦ heq₁ (le_antisymm hle₁ (heq ▸ hle₂))⟩

/-- On any row- and column-convex `S`, `IsWeaklyAmenable S T` is equivalent to the nearest-neighbor
row and column conditions. -/
theorem isWeaklyAmenable_iff_adjacent {S : Finset (ℕ × ℕ)} (hconv : IsRowColConvex S)
    {T : ℕ × ℕ → SignedLetter} :
    IsWeaklyAmenable S T ↔
      (∀ i j : ℕ, (i, j) ∈ S → (i, j + 1) ∈ S →
        T (i, j) ≤ T (i, j + 1) ∧ (T (i, j) = T (i, j + 1) → (T (i, j)).isUnprimed = true)) ∧
      (∀ i j : ℕ, (i, j) ∈ S → (i + 1, j) ∈ S →
        T (i, j) ≤ T (i + 1, j) ∧ (T (i, j) = T (i + 1, j) → (T (i, j)).isUnprimed = false)) :=
  ⟨fun h ↦ ⟨fun i j h₁ h₂ ↦ h.1 i j (j + 1) h₁ h₂ (Nat.lt_succ_self _),
     fun i j h₁ h₂ ↦ h.2 i (i + 1) j h₁ h₂ (Nat.lt_succ_self _)⟩,
   fun ⟨hr, hc⟩ ↦ ⟨fun i _ _ h₁ h₂ hj ↦ wa_chain (hconv.1 i) (hr i) h₁ h₂ hj,
     fun _ _ j h₁ h₂ hi ↦ wa_chain (fun a b c ↦ hconv.2 a b c j) (fun k ↦ hc k j) h₁ h₂ hi⟩⟩

/-- A **weakly amenable tableau** of shape `S : Finset (ℕ × ℕ)`, defaulting to `0'` outside `S`. -/
@[ext] structure WeaklyAmenableTableau (S : Finset (ℕ × ℕ)) where
  /-- Entry function `ℕ × ℕ → SignedLetter`. -/
  entry : ℕ × ℕ → SignedLetter
  /-- Weak amenability on `S`. -/
  isWeaklyAmenable : IsWeaklyAmenable S entry
  /-- Default value `0'` outside `S`. -/
  out_of_bounds : ∀ {c : ℕ × ℕ}, c ∉ S → entry c = primed 0

namespace WeaklyAmenableTableau
variable {S : Finset (ℕ × ℕ)}
theorem ext_of_mem {T U : WeaklyAmenableTableau S} (h : ∀ c ∈ S, T.entry c = U.entry c) : T = U :=
  WeaklyAmenableTableau.ext (funext fun c ↦ if hc : c ∈ S then h c hc
    else by rw [T.out_of_bounds hc, U.out_of_bounds hc])

/-- Content `T.content k`: number of cells of `S` carrying rank `k`. -/
noncomputable def content (T : WeaklyAmenableTableau S) : ℕ →₀ ℕ :=
  (S.val.map fun c ↦ (T.entry c).rank).toFinsupp

theorem content_def (T : WeaklyAmenableTableau S) :
    T.content = (S.val.map fun c ↦ (T.entry c).rank).toFinsupp := (rfl)

@[simp, grind =] theorem content_apply (T : WeaklyAmenableTableau S) (k : ℕ) :
    T.content k = (S.filter fun c ↦ (T.entry c).rank = k).card := by
  rw [content_def, Multiset.toFinsupp_apply, Multiset.count_map]
  simp [Finset.card, Finset.filter_val, eq_comm]

theorem sum_content (T : WeaklyAmenableTableau S) : (T.content.sum fun _ m ↦ m) = S.card := by
  refine (Finsupp.card_toMultiset T.content).symm.trans ?_
  rw [content_def, Multiset.toFinsupp_toMultiset, Multiset.card_map, ← card_def]

theorem content_pos_iff (T : WeaklyAmenableTableau S) (k : ℕ) :
    0 < T.content k ↔ ∃ c ∈ S, (T.entry c).rank = k := by
  rw [content_apply, card_pos]; exact filter_nonempty_iff

theorem rank_mem_support_content (T : WeaklyAmenableTableau S) {c : ℕ × ℕ} (hc : c ∈ S) :
    (T.entry c).rank ∈ T.content.support :=
  Finsupp.mem_support_iff.mpr (Nat.ne_of_gt ((T.content_pos_iff _).mpr ⟨c, hc, rfl⟩))

/-- The empty shape admits a unique weakly amenable tableau. -/
instance instUniqueEmpty : Unique (WeaklyAmenableTableau ∅) where
  default := ⟨fun _ ↦ primed 0, (isWeaklyAmenable_def _ _).mpr
    ⟨fun _ _ _ h _ _ ↦ by simp at h, fun _ _ _ h _ _ ↦ by simp at h⟩, fun _ ↦ rfl⟩
  uniq _ := ext_of_mem fun _ h ↦ by simp at h
end WeaklyAmenableTableau

/-- A **bounded weakly amenable tableau** of shape `S` with all entry ranks strictly below `n`. -/
structure BoundedWAT (n : ℕ) (S : Finset (ℕ × ℕ)) extends WeaklyAmenableTableau S where
  /-- Every cell of `S` carries a signed letter of rank `< n`. -/
  rank_lt : ∀ {c : ℕ × ℕ}, c ∈ S → (entry c).rank < n

namespace BoundedWAT
variable {n : ℕ} {S : Finset (ℕ × ℕ)}
@[ext] theorem ext {T U : BoundedWAT n S} (h : ∀ c ∈ S, T.entry c = U.entry c) : T = U := by
  cases T; cases U; congr; exact WeaklyAmenableTableau.ext_of_mem h

/-- Finite carrier instance on `BoundedWAT n S`. -/
instance instFinite (n : ℕ) (S : Finset (ℕ × ℕ)) : Finite (BoundedWAT n S) :=
  Finite.of_injective (β := ↥S → BoundedSignedLetter n) (fun T c ↦ ⟨T.entry c.1, T.rank_lt c.2⟩)
    fun _ _ h ↦ ext fun c hc ↦ congrArg Subtype.val (congrFun h ⟨c, hc⟩)

/-- Noncomputable `Fintype` structure on `BoundedWAT n S`. -/
noncomputable instance instFintype (n : ℕ) (S : Finset (ℕ × ℕ)) : Fintype (BoundedWAT n S) :=
  .ofFinite _

/-- Monomial weight of `T : BoundedWAT n S` on `Fin n`. -/
noncomputable def weight (T : BoundedWAT n S) : Fin n →₀ ℕ :=
  Finsupp.comapDomain Fin.val T.toWeaklyAmenableTableau.content Fin.val_injective.injOn

theorem weight_def (T : BoundedWAT n S) : T.weight =
    Finsupp.comapDomain Fin.val T.toWeaklyAmenableTableau.content Fin.val_injective.injOn := (rfl)

@[simp, grind =] theorem weight_apply (T : BoundedWAT n S) (k : Fin n) :
    T.weight k = (S.filter fun c ↦ (T.entry c).rank = k).card := by
  rw [weight_def, Finsupp.comapDomain_apply, WeaklyAmenableTableau.content_apply]

theorem mapDomain_weight (T : BoundedWAT n S) :
    Finsupp.mapDomain Fin.val T.weight = T.toWeaklyAmenableTableau.content := by
  apply Finsupp.mapDomain_comapDomain _ Fin.val_injective; intro k hk
  obtain ⟨c, hc, hck⟩ := (T.toWeaklyAmenableTableau.content_pos_iff k).mp
    (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hk))
  exact ⟨⟨k, hck ▸ T.rank_lt hc⟩, rfl⟩

theorem sum_weight (T : BoundedWAT n S) : ∑ i : Fin n, T.weight i = S.card := by
  have h := T.toWeaklyAmenableTableau.sum_content
  rw [← T.mapDomain_weight, Finsupp.sum_mapDomain_index (fun _ ↦ rfl) (fun _ _ _ ↦ rfl)] at h
  exact (Finsupp.sum_fintype _ _ (fun _ ↦ rfl)).symm.trans h

/-- The empty shape admits a unique bounded weakly amenable tableau. -/
instance instUniqueEmpty (n : ℕ) : Unique (BoundedWAT n ∅) where
  default := ⟨default, fun h ↦ by simp at h⟩; uniq _ := ext fun _ h ↦ by simp at h

theorem isEmpty_zero_of_nonempty {S : Finset (ℕ × ℕ)} (h : S.Nonempty) :
    IsEmpty (BoundedWAT 0 S) := ⟨fun T ↦ let ⟨_, hc⟩ := h; Nat.not_lt_zero _ (T.rank_lt hc)⟩
end BoundedWAT

/-- Every content fiber `{T : WeaklyAmenableTableau S // T.content = d}` is finite. -/
instance instFiniteContentFiber (S : Finset (ℕ × ℕ)) (d : ℕ →₀ ℕ) :
    Finite {T : WeaklyAmenableTableau S // T.content = d} := by
  let N : ℕ := d.support.sup (· + 1)
  refine Finite.of_injective (β := BoundedWAT N S) (fun T ↦ ⟨T.1, fun {c} hc ↦ ?_⟩)
    fun _ _ h ↦ Subtype.ext <| WeaklyAmenableTableau.ext_of_mem fun c _ ↦ by
      simpa using congrArg (fun X ↦ X.entry c) h
  have hmem : (T.1.entry c).rank ∈ d.support := by
    have := T.1.rank_mem_support_content hc; rwa [T.2] at this
  have hle : (T.1.entry c).rank + 1 ≤ N := le_sup (f := (· + 1)) hmem; omega

/-- Bijection between unbounded tableaux of content supported below `n` and `BoundedWAT n S`. -/
noncomputable def contentFiberEquivBounded (n : ℕ) (S : Finset (ℕ × ℕ)) (d : Fin n →₀ ℕ) :
    {T : WeaklyAmenableTableau S // T.content = Finsupp.mapDomain Fin.val d} ≃
      {T : BoundedWAT n S // T.weight = d} where
  toFun T :=
    ⟨⟨T.1, fun {c} hc ↦ by
      have hmem : (T.1.entry c).rank ∈ (Finsupp.mapDomain Fin.val d).support := by
        have := T.1.rank_mem_support_content hc; rwa [T.2] at this
      by_contra hlt
      exact (Finsupp.mem_support_iff.mp hmem)
        (Finsupp.mapDomain_of_notMem_range d _ fun ⟨i, hi⟩ ↦ hlt (hi ▸ i.isLt))⟩,
     Finsupp.mapDomain_injective Fin.val_injective (by rw [BoundedWAT.mapDomain_weight]; exact T.2)⟩
  invFun B := ⟨B.1.toWeaklyAmenableTableau, by rw [← B.1.mapDomain_weight, B.2]⟩
  left_inv _ := Subtype.ext rfl
  right_inv _ := Subtype.ext (BoundedWAT.ext fun _ _ ↦ rfl)

/-! ### 3. Skew Schur $Q$-polynomials, translation invariance, and formal power series -/

section Poly
variable (n : ℕ) (R : Type*) [CommSemiring R] (S : Finset (ℕ × ℕ))
/-- The **skew Schur $Q$-polynomial** of a finite cell set `S` in `n` variables over `R`. -/
noncomputable def skewSchurQPoly : MvPolynomial (Fin n) R :=
  ∑ T : BoundedWAT n S, monomial T.weight 1

theorem skewSchurQPoly_eq_sum :
    skewSchurQPoly n R S = ∑ T : BoundedWAT n S, monomial T.weight 1 := (rfl)
variable {n R S}
/-- Coefficient of `d` in `skewSchurQPoly n R S` counts bounded tableaux of weight `d`. -/
theorem coeff_skewSchurQPoly (d : Fin n →₀ ℕ) :
    (skewSchurQPoly n R S).coeff d = (Nat.card {T : BoundedWAT n S // T.weight = d} : R) := by
  classical
  simp [skewSchurQPoly_eq_sum, coeff_monomial, Nat.card_eq_fintype_card,
    Fintype.card_subtype, sum_boole]

@[simp] theorem map_skewSchurQPoly {S' : Type*} [CommSemiring S'] (f : R →+* S') :
    map f (skewSchurQPoly n R S) = skewSchurQPoly n S' S := by
  simp [skewSchurQPoly_eq_sum, map_sum, map_monomial]

@[simp] theorem skewSchurQPoly_empty : skewSchurQPoly n R ∅ = 1 := by
  have hw (T : BoundedWAT n ∅) : T.weight = 0 := by ext i; simp [BoundedWAT.weight_apply]
  simp [skewSchurQPoly_eq_sum, hw]

theorem skewSchurQPoly_zero : skewSchurQPoly 0 R S = if S = ∅ then 1 else 0 := by
  by_cases hS : S = ∅; · subst hS; simp
  have := BoundedWAT.isEmpty_zero_of_nonempty (nonempty_iff_ne_empty.mpr hS)
  simp [skewSchurQPoly_eq_sum, hS]

/-- `skewSchurQPoly n R S` is homogeneous of degree `S.card`. -/
theorem isHomogeneous_skewSchurQPoly : (skewSchurQPoly n R S).IsHomogeneous S.card :=
  IsHomogeneous.sum _ _ _ fun T _ ↦
    isHomogeneous_monomial _ ((Finsupp.degree_eq_sum _).trans T.sum_weight)

theorem eval_skewSchurQPoly (x : Fin n → R) :
    eval x (skewSchurQPoly n R S) = ∑ T : BoundedWAT n S, ∏ i, x i ^ T.weight i := by
  rw [skewSchurQPoly_eq_sum, map_sum]
  exact sum_congr rfl fun _ _ ↦ by
    rw [eval_monomial, one_mul]; exact Finsupp.prod_fintype _ _ fun _ ↦ pow_zero _

@[simp] theorem eval_one_skewSchurQPoly :
    eval (fun _ ↦ (1 : R)) (skewSchurQPoly n R S) = (Nat.card (BoundedWAT n S) : R) := by
  simp [eval_skewSchurQPoly, Nat.card_eq_fintype_card]
end Poly

private lemma untranslate_mem {dr dc : ℕ} {S : Finset (ℕ × ℕ)} {c : ℕ × ℕ}
    (hc : c ∈ shiftCells dr dc S) : (c.1 - dr, c.2 - dc) ∈ S ∧ dr ≤ c.1 ∧ dc ≤ c.2 := by
  obtain ⟨⟨r, s⟩, ha, hr, hs⟩ := mem_shiftCells.mp hc; dsimp at hr hs
  exact ⟨(show (c.1 - dr, c.2 - dc) = (r, s) from Prod.ext (by omega) (by omega)) ▸ ha,
    by omega, by omega⟩

/-- Translating cells by `(dr, dc)` induces a weight-preserving bijection on `BoundedWAT`. -/
def BoundedWAT.translateEquiv (n dr dc : ℕ) (S : Finset (ℕ × ℕ)) :
    BoundedWAT n S ≃ BoundedWAT n (shiftCells dr dc S) where
  toFun T :=
    { entry := fun c ↦
        if c ∈ shiftCells dr dc S then T.entry (c.1 - dr, c.2 - dc) else primed 0
      isWeaklyAmenable := ⟨fun i j₁ j₂ h₁ h₂ hj ↦ by
          obtain ⟨ha₁, _, _⟩ := untranslate_mem h₁; obtain ⟨ha₂, _, _⟩ := untranslate_mem h₂
          dsimp only; rw [ite_eq_left h₁, ite_eq_left h₂]
          exact T.isWeaklyAmenable.1 _ _ _ ha₁ ha₂ (by omega),
        fun i₁ i₂ j h₁ h₂ hi ↦ by
          obtain ⟨ha₁, _, _⟩ := untranslate_mem h₁; obtain ⟨ha₂, _, _⟩ := untranslate_mem h₂
          dsimp only; rw [ite_eq_left h₁, ite_eq_left h₂]
          exact T.isWeaklyAmenable.2 _ _ _ ha₁ ha₂ (by omega)⟩
      out_of_bounds := fun hc ↦ ite_eq_right hc
      rank_lt := fun hc ↦ by rw [ite_eq_left hc]; exact T.rank_lt (untranslate_mem hc).1 }
  invFun U :=
    { entry := fun c ↦ if c ∈ S then U.entry (c.1 + dr, c.2 + dc) else primed 0
      isWeaklyAmenable := ⟨fun i j₁ j₂ h₁ h₂ hj ↦ by
          dsimp only; rw [ite_eq_left h₁, ite_eq_left h₂]
          exact U.isWeaklyAmenable.1 (i + dr) (j₁ + dc) (j₂ + dc)
            (mem_shiftCells.mpr ⟨_, h₁, rfl, rfl⟩)
            (mem_shiftCells.mpr ⟨_, h₂, rfl, rfl⟩) (by omega),
        fun i₁ i₂ j h₁ h₂ hi ↦ by
          dsimp only; rw [ite_eq_left h₁, ite_eq_left h₂]
          exact U.isWeaklyAmenable.2 (i₁ + dr) (i₂ + dr) (j + dc)
            (mem_shiftCells.mpr ⟨_, h₁, rfl, rfl⟩)
            (mem_shiftCells.mpr ⟨_, h₂, rfl, rfl⟩) (by omega)⟩
      out_of_bounds := fun hc ↦ ite_eq_right hc
      rank_lt := fun hc ↦ by
        rw [ite_eq_left hc]; exact U.rank_lt (mem_shiftCells.mpr ⟨_, hc, rfl, rfl⟩) }
  left_inv T := BoundedWAT.ext fun c hc ↦ by
    dsimp only; rw [ite_eq_left hc, ite_eq_left (mem_shiftCells.mpr ⟨c, hc, rfl, rfl⟩)]
    exact congrArg T.entry (Prod.ext (Nat.add_sub_cancel _ _) (Nat.add_sub_cancel _ _))
  right_inv U := BoundedWAT.ext fun c hc ↦ by
    obtain ⟨ha, hdr, hdc⟩ := untranslate_mem hc; dsimp only; rw [ite_eq_left hc, ite_eq_left ha]
    exact congrArg U.entry (Prod.ext (Nat.sub_add_cancel hdr) (Nat.sub_add_cancel hdc))

@[simp] theorem BoundedWAT.weight_translateEquiv (n dr dc : ℕ) (S : Finset (ℕ × ℕ))
    (T : BoundedWAT n S) : (translateEquiv n dr dc S T).weight = T.weight := by
  ext k; rw [weight_apply, weight_apply]
  refine card_bij (fun c _ ↦ (c.1 - dr, c.2 - dc)) (fun c hc ↦ ?_) (fun c₁ hc₁ c₂ hc₂ heq ↦ ?_)
    fun a ha ↦ ?_
  · obtain ⟨hcS, hv⟩ := mem_filter.mp hc; dsimp [translateEquiv] at hv; rw [ite_eq_left hcS] at hv
    exact mem_filter.mpr ⟨(untranslate_mem hcS).1, hv⟩
  · obtain ⟨_, _, _⟩ := untranslate_mem (mem_filter.mp hc₁).1
    obtain ⟨_, _, _⟩ := untranslate_mem (mem_filter.mp hc₂).1
    have h1 := congrArg Prod.fst heq; have h2 := congrArg Prod.snd heq
    dsimp at h1 h2; ext <;> omega
  · obtain ⟨haS, hv⟩ := mem_filter.mp ha
    have hm : (a.1 + dr, a.2 + dc) ∈ shiftCells dr dc S :=
      mem_shiftCells.mpr ⟨a, haS, rfl, rfl⟩
    refine ⟨(a.1 + dr, a.2 + dc), mem_filter.mpr ⟨hm, ?_⟩, Prod.ext (by simp) (by simp)⟩
    dsimp [translateEquiv]; rw [ite_eq_left hm]; simpa using hv

/-- **Translation invariance**: `skewSchurQPoly` is invariant under translating the cells of `S`. -/
@[simp] theorem skewSchurQPoly_shiftCells (n dr dc : ℕ) (R : Type*) [CommSemiring R]
    (S : Finset (ℕ × ℕ)) :
    skewSchurQPoly n R (shiftCells dr dc S) = skewSchurQPoly n R S := by
  rw [skewSchurQPoly_eq_sum, skewSchurQPoly_eq_sum]
  exact (Fintype.sum_equiv (BoundedWAT.translateEquiv n dr dc S) _ _ fun T ↦ by
    rw [BoundedWAT.weight_translateEquiv]).symm

/-- The **skew Schur $Q$-series** in countably many variables `ℕ`. -/
noncomputable def schurQSeries (R : Type*) [CommSemiring R] (S : Finset (ℕ × ℕ)) :
    MvPowerSeries ℕ R :=
  fun d ↦ (Nat.card {T : WeaklyAmenableTableau S // T.content = d} : R)

theorem coeff_schurQSeries (R : Type*) [CommSemiring R] (S : Finset (ℕ × ℕ)) (d : ℕ →₀ ℕ) :
    MvPowerSeries.coeff d (schurQSeries R S) =
      (Nat.card {T : WeaklyAmenableTableau S // T.content = d} : R) := (rfl)

/-- On monomials supported below `n`, `schurQSeries R S` agrees with `skewSchurQPoly n R S`. -/
theorem coeff_schurQSeries_mapDomain (n : ℕ) (R : Type*) [CommSemiring R]
    (S : Finset (ℕ × ℕ)) (d : Fin n →₀ ℕ) :
    MvPowerSeries.coeff (Finsupp.mapDomain Fin.val d) (schurQSeries R S) =
      (skewSchurQPoly n R S).coeff d := by
  rw [coeff_schurQSeries, coeff_skewSchurQPoly]
  exact congrArg Nat.cast (Nat.card_congr (contentFiberEquivBounded n S d))

/-! ### 4. Single-variable `2×2`-free / Euler-characteristic bijection -/

/-- Top endpoints of vertical edges inside `S`: cells `(i, j) ∈ S` with `(i + 1, j) ∈ S`. -/
def vertEdges (S : Finset (ℕ × ℕ)) : Finset (ℕ × ℕ) := S.filter fun c ↦ (c.1 + 1, c.2) ∈ S

/-- Right endpoints of horizontal edges inside `S`: `(i, j) ∈ S` with `(i, j - 1) ∈ S`. -/
def horizEdges (S : Finset (ℕ × ℕ)) : Finset (ℕ × ℕ) :=
  S.filter fun c ↦ 0 < c.2 ∧ (c.1, c.2 - 1) ∈ S

theorem vertEdges_def (S : Finset (ℕ × ℕ)) :
    vertEdges S = S.filter fun c ↦ (c.1 + 1, c.2) ∈ S := (rfl)

theorem horizEdges_def (S : Finset (ℕ × ℕ)) :
    horizEdges S = S.filter fun c ↦ 0 < c.2 ∧ (c.1, c.2 - 1) ∈ S := (rfl)

@[simp, grind =] theorem mem_vertEdges {S : Finset (ℕ × ℕ)} {c : ℕ × ℕ} :
    c ∈ vertEdges S ↔ c ∈ S ∧ (c.1 + 1, c.2) ∈ S := mem_filter

@[simp, grind =] theorem mem_horizEdges {S : Finset (ℕ × ℕ)} {c : ℕ × ℕ} :
    c ∈ horizEdges S ↔ c ∈ S ∧ 0 < c.2 ∧ (c.1, c.2 - 1) ∈ S := mem_filter

theorem vertEdges_subset (S : Finset (ℕ × ℕ)) : vertEdges S ⊆ S := filter_subset _ _

theorem horizEdges_subset (S : Finset (ℕ × ℕ)) : horizEdges S ⊆ S := filter_subset _ _

theorem vertEdges_mono {S₁ S₂ : Finset (ℕ × ℕ)} (h : S₁ ⊆ S₂) : vertEdges S₁ ⊆ vertEdges S₂ :=
  fun _ hc ↦ mem_vertEdges.mpr ⟨h (mem_vertEdges.mp hc).1, h (mem_vertEdges.mp hc).2⟩

theorem horizEdges_mono {S₁ S₂ : Finset (ℕ × ℕ)} (h : S₁ ⊆ S₂) : horizEdges S₁ ⊆ horizEdges S₂ :=
  fun _ hc ↦
    let ⟨h1, hp, h2⟩ := mem_horizEdges.mp hc
    mem_horizEdges.mpr ⟨h h1, hp, h h2⟩

@[simp] theorem vertEdges_shiftCells (dr dc : ℕ) (S : Finset (ℕ × ℕ)) :
    vertEdges (shiftCells dr dc S) = shiftCells dr dc (vertEdges S) := by
  ext ⟨i, j⟩; simp only [mem_vertEdges, mem_shiftCells]
  refine ⟨fun ⟨⟨a, ha, ha1, ha2⟩, ⟨b, hb, hb1, hb2⟩⟩ ↦ ?_,
    fun ⟨a, ⟨ha1, ha2⟩, ha3, ha4⟩ ↦
      ⟨⟨a, ha1, ha3, ha4⟩, ⟨(a.1 + 1, a.2), ha2, by omega, ha4⟩⟩⟩
  have hba : b = (a.1 + 1, a.2) := Prod.ext (by omega) (by omega)
  exact ⟨a, ⟨ha, hba ▸ hb⟩, ha1, ha2⟩

@[simp] theorem horizEdges_shiftCells (dr dc : ℕ) (S : Finset (ℕ × ℕ)) :
    horizEdges (shiftCells dr dc S) = shiftCells dr dc (horizEdges S) := by
  ext ⟨i, j⟩; simp only [mem_horizEdges, mem_shiftCells]
  refine ⟨fun ⟨⟨a, ha, ha1, ha2⟩, hj, ⟨b, hb, hb1, hb2⟩⟩ ↦ ?_,
    fun ⟨a, ⟨ha1, hp, ha2⟩, ha3, ha4⟩ ↦
      ⟨⟨a, ha1, ha3, ha4⟩, by omega, ⟨(a.1, a.2 - 1), ha2, ha3, by dsimp; omega⟩⟩⟩
  have hba : b = (a.1, a.2 - 1) := Prod.ext (by omega) (by omega)
  exact ⟨a, ⟨ha, by omega, hba ▸ hb⟩, ha1, ha2⟩

/-- When `A` and `B` have no vertical edge between them, `vertEdges` distributes over `A ∪ B`. -/
theorem vertEdges_union {A B : Finset (ℕ × ℕ)}
    (hAB : ∀ i j : ℕ, (i, j) ∈ A → (i + 1, j) ∉ B)
    (hBA : ∀ i j : ℕ, (i, j) ∈ B → (i + 1, j) ∉ A) :
    vertEdges (A ∪ B) = vertEdges A ∪ vertEdges B := by
  ext ⟨i, j⟩; simp only [mem_vertEdges, mem_union]
  refine ⟨fun ⟨h1, h2⟩ ↦ ?_, fun h ↦ h.elim
    (fun ⟨h1, h2⟩ ↦ ⟨.inl h1, .inl h2⟩) (fun ⟨h1, h2⟩ ↦ ⟨.inr h1, .inr h2⟩)⟩
  rcases h1 with hA | hB
  · exact .inl ⟨hA, h2.resolve_right (hAB i j hA)⟩
  · exact .inr ⟨hB, h2.resolve_left (hBA i j hB)⟩

/-- When `A` and `B` have no horizontal edge between them, `horizEdges` distributes over `A ∪ B`. -/
theorem horizEdges_union {A B : Finset (ℕ × ℕ)}
    (hAB : ∀ i j : ℕ, (i, j) ∈ A → (i, j + 1) ∉ B)
    (hBA : ∀ i j : ℕ, (i, j) ∈ B → (i, j + 1) ∉ A) :
    horizEdges (A ∪ B) = horizEdges A ∪ horizEdges B := by
  ext ⟨i, k⟩; simp only [mem_horizEdges, mem_union]
  refine ⟨fun ⟨h1, hk, h2⟩ ↦ ?_, fun h ↦ h.elim
    (fun ⟨h1, hk, h2⟩ ↦ ⟨.inl h1, hk, .inl h2⟩) (fun ⟨h1, hk, h2⟩ ↦ ⟨.inr h1, hk, .inr h2⟩)⟩
  have hik : (i, k - 1 + 1) = (i, k) := Prod.ext rfl (Nat.sub_add_cancel hk)
  rcases h2 with hA | hB
  · exact .inl ⟨h1.resolve_right (hik ▸ hAB i (k - 1) hA), hk, hA⟩
  · exact .inr ⟨h1.resolve_left (hik ▸ hBA i (k - 1) hB), hk, hB⟩

/-- Additivity of `#S - #(vertEdges S) - #(horizEdges S)` across disjoint cell sets `A` and `B`
with no vertical or horizontal edges between them and disjoint edge endpoints on each piece. -/
theorem card_sub_vertEdges_horizEdges_union {A B : Finset (ℕ × ℕ)} (hdisj : Disjoint A B)
    (hvAB : ∀ i j : ℕ, (i, j) ∈ A → (i + 1, j) ∉ B)
    (hvBA : ∀ i j : ℕ, (i, j) ∈ B → (i + 1, j) ∉ A)
    (hhAB : ∀ i j : ℕ, (i, j) ∈ A → (i, j + 1) ∉ B)
    (hhBA : ∀ i j : ℕ, (i, j) ∈ B → (i, j + 1) ∉ A)
    (hdA : Disjoint (vertEdges A) (horizEdges A))
    (hdB : Disjoint (vertEdges B) (horizEdges B)) :
    (A ∪ B).card - (vertEdges (A ∪ B)).card - (horizEdges (A ∪ B)).card =
      (A.card - (vertEdges A).card - (horizEdges A).card) +
        (B.card - (vertEdges B).card - (horizEdges B).card) := by
  have hleA : (vertEdges A).card + (horizEdges A).card ≤ A.card := by
    rw [← card_union_of_disjoint hdA]
    exact card_le_card (union_subset (vertEdges_subset A) (horizEdges_subset A))
  have hleB : (vertEdges B).card + (horizEdges B).card ≤ B.card := by
    rw [← card_union_of_disjoint hdB]
    exact card_le_card (union_subset (vertEdges_subset B) (horizEdges_subset B))
  rw [vertEdges_union hvAB hvBA, horizEdges_union hhAB hhBA, card_union_of_disjoint hdisj,
    card_union_of_disjoint (hdisj.mono (vertEdges_subset A) (vertEdges_subset B)),
    card_union_of_disjoint (hdisj.mono (horizEdges_subset A) (horizEdges_subset B))]
  omega

/-- Every nonempty finite cell set `S` contains at least one cell outside
`vertEdges S ∪ horizEdges S` (namely the leftmost cell in the bottommost row of `S`). -/
theorem sdiff_vertEdges_horizEdges_nonempty {S : Finset (ℕ × ℕ)} (hS : S.Nonempty) :
    (S \ (vertEdges S ∪ horizEdges S)).Nonempty := by
  let M : ℕ := S.sup Prod.snd + 1
  have hM : 0 < M := Nat.succ_pos _
  obtain ⟨⟨r, s⟩, hrs, hmax⟩ := S.exists_max_image (fun c ↦ c.1 * M + (M - c.2)) hS
  have hsM : s < M := Nat.lt_succ_of_le (le_sup (f := Prod.snd) hrs)
  refine ⟨(r, s), mem_sdiff.mpr ⟨hrs, fun hu ↦ ?_⟩⟩
  rcases mem_union.mp hu with hv | hh
  · have hm := hmax (r + 1, s) (mem_vertEdges.mp hv).2
    dsimp only at hm; rw [Nat.succ_mul] at hm; omega
  · obtain ⟨_, hspos, hleft⟩ := mem_horizEdges.mp hh
    have hm := hmax (r, s - 1) hleft; dsimp only at hm; omega

/-- When `S` is nonempty and `vertEdges S`, `horizEdges S` are disjoint,
`1 ≤ S.card - (vertEdges S).card - (horizEdges S).card`. -/
theorem one_le_card_sub_vertEdges_horizEdges {S : Finset (ℕ × ℕ)} (hS : S.Nonempty)
    (hd : Disjoint (vertEdges S) (horizEdges S)) :
    1 ≤ S.card - (vertEdges S).card - (horizEdges S).card := by
  have hpos : 0 < (S \ (vertEdges S ∪ horizEdges S)).card :=
    card_pos.mpr (sdiff_vertEdges_horizEdges_nonempty hS)
  rwa [card_sdiff_of_subset (union_subset (vertEdges_subset S) (horizEdges_subset S)),
    card_union_of_disjoint hd, Nat.sub_add_eq] at hpos

/-- In a 1-variable weakly amenable tableau, every cell of `vertEdges S` is forced to be `0'`. -/
theorem entry_eq_primed_zero_of_mem_vertEdges {S : Finset (ℕ × ℕ)} (T : BoundedWAT 1 S)
    {c : ℕ × ℕ} (hc : c ∈ vertEdges S) : T.entry c = primed 0 := by
  obtain ⟨hcS, hd⟩ := mem_vertEdges.mp hc
  obtain ⟨hle, heq⟩ := T.isWeaklyAmenable.2 c.1 (c.1 + 1) c.2 hcS hd (Nat.lt_succ_self c.1)
  have h1 := Nat.lt_one_iff.mp (T.rank_lt hcS); have h2 := Nat.lt_one_iff.mp (T.rank_lt hd)
  rcases h1' : T.entry c with ⟨_, b1⟩; rcases h2' : T.entry (c.1 + 1, c.2) with ⟨_, b2⟩
  rw [h1'] at h1 hle heq; rw [h2'] at h2 hle heq
  cases b1 <;> cases b2 <;> simp_all [SignedLetter.toNat_def, SignedLetter.primed_def]

/-- In a 1-variable weakly amenable tableau, every cell of `horizEdges S` is forced to be `0`. -/
theorem entry_eq_unprimed_zero_of_mem_horizEdges {S : Finset (ℕ × ℕ)} (T : BoundedWAT 1 S)
    {c : ℕ × ℕ} (hc : c ∈ horizEdges S) : T.entry c = unprimed 0 := by
  obtain ⟨hcS, hpos, hl⟩ := mem_horizEdges.mp hc
  obtain ⟨hle, heq⟩ := T.isWeaklyAmenable.1 c.1 (c.2 - 1) c.2 hl hcS (by omega)
  have h1 := Nat.lt_one_iff.mp (T.rank_lt hl); have h2 := Nat.lt_one_iff.mp (T.rank_lt hcS)
  rcases h1' : T.entry (c.1, c.2 - 1) with ⟨_, b1⟩; rcases h2' : T.entry c with ⟨_, b2⟩
  rw [h1'] at h1 hle heq; rw [h2'] at h2 hle heq
  cases b1 <;> cases b2 <;> simp_all [SignedLetter.toNat_def, SignedLetter.unprimed_def]

/-- If `S` contains a `2×2` block, there are no 1-variable weakly amenable tableaux of shape `S`. -/
theorem isEmpty_boundedWAT_one_of_containsTwoByTwo {S : Finset (ℕ × ℕ)}
    (h : ContainsTwoByTwo S) : IsEmpty (BoundedWAT 1 S) :=
  let ⟨_, j, h00, h01, _, h11⟩ := h
  ⟨fun T ↦ SignedLetter.primed_ne_unprimed 0 0 <|
    (entry_eq_primed_zero_of_mem_vertEdges T (mem_vertEdges.mpr ⟨h01, h11⟩)).symm.trans
      (entry_eq_unprimed_zero_of_mem_horizEdges T
        (mem_horizEdges.mpr ⟨h01, Nat.succ_pos j, by simpa using h00⟩))⟩

/-- If `S` contains a `2×2` block, its 1-variable skew Schur $Q$-polynomial vanishes. -/
theorem skewSchurQPoly_one_eq_zero_of_containsTwoByTwo (R : Type*) [CommSemiring R]
    {S : Finset (ℕ × ℕ)} (h : ContainsTwoByTwo S) : skewSchurQPoly 1 R S = 0 := by
  have := isEmpty_boundedWAT_one_of_containsTwoByTwo h; simp [skewSchurQPoly_eq_sum]

/-- For any skew diagram (order-convex) `2×2`-free `S`, `vertEdges S` and `horizEdges S` are
disjoint. -/
theorem disjoint_vertEdges_horizEdges {S : Finset (ℕ × ℕ)} (hconv : IsSkewDiagram S)
    (hfree : ¬ ContainsTwoByTwo S) : Disjoint (vertEdges S) (horizEdges S) :=
  disjoint_left.mpr fun c hv hh ↦ by
    obtain ⟨hcS, hdown⟩ := mem_vertEdges.mp hv; obtain ⟨_, hpos, hleft⟩ := mem_horizEdges.mp hh
    obtain ⟨j, hj⟩ : ∃ j, c.2 = j + 1 := ⟨c.2 - 1, by omega⟩
    have hl' : (c.1, j) ∈ S := by rwa [hj, Nat.add_sub_cancel] at hleft
    have hc' : (c.1, j + 1) ∈ S := by rwa [← hj]
    have hd' : (c.1 + 1, j + 1) ∈ S := by rwa [← hj]
    exact hfree ⟨c.1, j, hl', hc',
      hconv _ hl' _ hd' _ (Nat.le_succ c.1) le_rfl le_rfl (Nat.le_succ j), hd'⟩

/-- Explicit bijection **`boundedWATOneEquiv`**: for a skew diagram `2×2`-free cell set `S`,
1-variable weakly amenable tableaux correspond to `Bool` assignments on
`S \ (vertEdges S ∪ horizEdges S)`. -/
def boundedWATOneEquiv {S : Finset (ℕ × ℕ)} (hconv : IsSkewDiagram S)
    (hfree : ¬ ContainsTwoByTwo S) :
    BoundedWAT 1 S ≃ (↥(S \ (vertEdges S ∪ horizEdges S)) → Bool) where
  toFun T c := (T.entry c.1).isUnprimed
  invFun f :=
    { entry := fun c ↦ if hv : c ∈ vertEdges S then primed 0 else if hh : c ∈ horizEdges S then
        unprimed 0 else if hc : c ∈ S then ⟨0, f ⟨c, mem_sdiff.mpr ⟨hc, by simp [hv, hh]⟩⟩⟩
        else primed 0
      isWeaklyAmenable :=
        (isWeaklyAmenable_iff_adjacent hconv.isRowColConvex).mpr ⟨fun i j h₁ h₂ ↦ by
          have hmH : (i, j + 1) ∈ horizEdges S :=
            mem_horizEdges.mpr ⟨h₂, Nat.succ_pos j, by simpa using h₁⟩
          rw [dite_eq_right (disjoint_right.mp (disjoint_vertEdges_horizEdges hconv hfree) hmH),
            dite_eq_left hmH]
          by_cases hv : (i, j) ∈ vertEdges S; · simp [hv, SignedLetter.toNat_def]
          by_cases hh : (i, j) ∈ horizEdges S; · simp [hv, hh]
          simp only [hv, hh, ↓reduceDIte, h₁]
          cases f _ <;> simp [SignedLetter.toNat_def, SignedLetter.unprimed_def],
        fun i j h₁ h₂ ↦ by
          rw [dite_eq_left (mem_vertEdges.mpr ⟨h₁, h₂⟩)]
          by_cases hv : (i + 1, j) ∈ vertEdges S; · simp [hv]
          by_cases hh : (i + 1, j) ∈ horizEdges S; · simp [hv, hh, SignedLetter.toNat_def]
          simp only [hv, hh, ↓reduceDIte, h₂]
          cases f _ <;> simp [SignedLetter.toNat_def, SignedLetter.primed_def]⟩
      out_of_bounds := fun hc ↦ by
        rw [dite_eq_right fun h ↦ hc (vertEdges_subset S h),
          dite_eq_right fun h ↦ hc (horizEdges_subset S h), dite_eq_right hc]
      rank_lt := fun {c} hc ↦ by
        by_cases hv : c ∈ vertEdges S <;> by_cases hh : c ∈ horizEdges S <;> simp [hv, hh, hc] }
  left_inv T := BoundedWAT.ext fun c hc ↦ by
    dsimp only; by_cases hv : c ∈ vertEdges S
    · rw [dite_eq_left hv, entry_eq_primed_zero_of_mem_vertEdges T hv]
    · by_cases hh : c ∈ horizEdges S
      · rw [dite_eq_right hv, dite_eq_left hh, entry_eq_unprimed_zero_of_mem_horizEdges T hh]
      · rw [dite_eq_right hv, dite_eq_right hh, dite_eq_left hc]
        exact SignedLetter.ext (Nat.lt_one_iff.mp (T.rank_lt hc)).symm rfl
  right_inv f := funext fun c ↦ by
    obtain ⟨hcS, hnot⟩ := mem_sdiff.mp c.2; rw [mem_union, not_or] at hnot
    simp [hnot.1, hnot.2, hcS]

@[simp] theorem boundedWATOneEquiv_apply {S : Finset (ℕ × ℕ)} (hconv : IsSkewDiagram S)
    (hfree : ¬ ContainsTwoByTwo S) (T : BoundedWAT 1 S)
    (c : ↥(S \ (vertEdges S ∪ horizEdges S))) :
    boundedWATOneEquiv hconv hfree T c = (T.entry c.1).isUnprimed := (rfl)

/-- Exact Euler-characteristic cardinality formula for `BoundedWAT 1 S`. -/
theorem card_boundedWAT_one {S : Finset (ℕ × ℕ)} (hconv : IsSkewDiagram S)
    (hfree : ¬ ContainsTwoByTwo S) :
    Fintype.card (BoundedWAT 1 S) = 2 ^ (S.card - (vertEdges S).card - (horizEdges S).card) := by
  rw [Fintype.card_congr (boundedWATOneEquiv hconv hfree), Fintype.card_fun, Fintype.card_bool,
    Fintype.card_coe,
    card_sdiff_of_subset (union_subset (vertEdges_subset S) (horizEdges_subset S)),
    card_union_of_disjoint (disjoint_vertEdges_horizEdges hconv hfree), Nat.sub_add_eq]

/-- Exact 1-variable skew Schur $Q$-polynomial for a skew diagram `2×2`-free cell set `S`. -/
theorem skewSchurQPoly_one_eq_smul_X_pow (R : Type*) [CommSemiring R] {S : Finset (ℕ × ℕ)}
    (hconv : IsSkewDiagram S) (hfree : ¬ ContainsTwoByTwo S) : skewSchurQPoly 1 R S =
      (2 ^ (S.card - (vertEdges S).card - (horizEdges S).card) : R) • (X 0 ^ S.card) := by
  have hw (T : BoundedWAT 1 S) : T.weight = Finsupp.single 0 S.card :=
    Finsupp.ext fun i ↦ by fin_cases i; simpa [Finsupp.single_eq_same] using T.sum_weight
  rw [skewSchurQPoly_eq_sum]; simp_rw [hw, ← X_pow_eq_monomial]
  rw [sum_const, card_univ, card_boundedWAT_one hconv hfree,
    ← Nat.cast_smul_eq_nsmul R, Nat.cast_pow, Nat.cast_ofNat]

/-- Specialization of `skewSchurQPoly_one_eq_smul_X_pow` to ordinary skew shapes. -/
theorem skewSchurQPoly_one_sdiff (R : Type*) [CommSemiring R] {inner outer : YoungDiagram}
    (hfree : ¬ ContainsTwoByTwo (outer.cells \ inner.cells)) :
    skewSchurQPoly 1 R (outer.cells \ inner.cells) =
      (2 ^ ((outer.cells \ inner.cells).card - (vertEdges (outer.cells \ inner.cells)).card -
        (horizEdges (outer.cells \ inner.cells)).card) : R) •
          (X 0 ^ (outer.cells \ inner.cells).card) :=
  skewSchurQPoly_one_eq_smul_X_pow R (isSkewDiagram_sdiff inner outer) hfree

/-! ### 5. Positivity and nonvanishing -/

/-- Lower bound on the squarefree coefficient `(1, …, 1)` of `skewSchurQPoly n ℕ S`. -/
theorem pow_two_le_coeff_skewSchurQPoly_ones {n : ℕ} {S : Finset (ℕ × ℕ)} (hcard : S.card = n) :
    2 ^ n ≤ (skewSchurQPoly n ℕ S).coeff (Finsupp.equivFunOnFinite.symm fun _ ↦ 1) := by
  classical
  let Slex : Finset (ℕ ×ₗ ℕ) := S.image toLex
  have hlexCard : Slex.card = n := by rw [card_image_of_injective _ toLex.injective, hcard]
  let iso : Fin n ≃o ↥Slex := Slex.orderIsoOfFin hlexCard
  let ord : ↥S ≃ Fin n :=
    { toFun := fun c ↦ iso.symm ⟨toLex c.1, mem_image_of_mem _ c.2⟩
      invFun := fun k ↦ ⟨ofLex (iso k).1, by
        obtain ⟨a, ha, heq⟩ := mem_image.mp (iso k).2; simpa [← heq] using ha⟩
      left_inv := fun _ ↦ Subtype.ext (by simp)
      right_inv := fun k ↦ by change iso.symm ⟨toLex (ofLex (iso k).1), _⟩ = k; simp }
  have hstep {b : Fin n → Bool} {c₁ c₂ : ℕ × ℕ} (h₁ : c₁ ∈ S) (h₂ : c₂ ∈ S)
      (hlex : toLex c₁ < toLex c₂) :
      (⟨(ord ⟨c₁, h₁⟩ : ℕ), b (ord ⟨c₁, h₁⟩)⟩ : SignedLetter) <
        ⟨(ord ⟨c₂, h₂⟩ : ℕ), b (ord ⟨c₂, h₂⟩)⟩ :=
    SignedLetter.lt_of_rank_lt <|
      iso.symm.strictMono (show (⟨toLex c₁, _⟩ : ↥Slex) < ⟨_, _⟩ from hlex)
  let mkTab (b : Fin n → Bool) :
      {T : BoundedWAT n S // T.weight = Finsupp.equivFunOnFinite.symm fun _ ↦ 1} :=
    ⟨{ entry := fun c ↦ if hc : c ∈ S then ⟨(ord ⟨c, hc⟩ : ℕ), b (ord ⟨c, hc⟩)⟩ else primed 0
       isWeaklyAmenable := ⟨fun i j₁ j₂ h₁ h₂ hj ↦ by
          dsimp only; rw [dite_eq_left h₁, dite_eq_left h₂]
          have hlt := hstep (b := b) h₁ h₂ (Prod.Lex.toLex_lt_toLex.mpr (.inr ⟨rfl, hj⟩))
          exact ⟨hlt.le, fun h ↦ absurd h hlt.ne⟩,
        fun i₁ i₂ j h₁ h₂ hi ↦ by
          dsimp only; rw [dite_eq_left h₁, dite_eq_left h₂]
          have hlt := hstep (b := b) h₁ h₂ (Prod.Lex.toLex_lt_toLex.mpr (.inl hi))
          exact ⟨hlt.le, fun h ↦ absurd h hlt.ne⟩⟩
       out_of_bounds := fun hc ↦ dite_eq_right hc
       rank_lt := fun hc ↦ by rw [dite_eq_left hc]; exact (ord ⟨_, hc⟩).isLt },
     by
      ext k; rw [BoundedWAT.weight_apply]
      refine card_eq_one.mpr ⟨(ord.symm k).1, ext fun c ↦ ?_⟩; simp only [mem_filter, mem_singleton]
      exact ⟨fun ⟨hc, hr⟩ ↦ by
          rw [dite_eq_left hc] at hr
          exact congrArg Subtype.val (ord.eq_symm_apply.mpr (Fin.ext hr)),
        fun h ↦ h ▸ ⟨(ord.symm k).2, by rw [dite_eq_left (ord.symm k).2]; simp⟩⟩⟩
  have hinj : Function.Injective mkTab := fun b₁ b₂ h ↦ funext fun k ↦ by
    have hv := congrArg (fun X ↦ X.1.entry (ord.symm k).1) h
    have hm := (ord.symm k).2; dsimp [mkTab] at hv; rw [ite_eq_left hm, ite_eq_left hm] at hv
    simpa only [Subtype.coe_eta, ord.apply_symm_apply] using congrArg SignedLetter.isUnprimed hv
  rw [coeff_skewSchurQPoly, Nat.cast_id, Nat.card_eq_fintype_card]
  exact (by simp : 2 ^ n = Fintype.card (Fin n → Bool)).trans_le
    (Fintype.card_le_of_injective mkTab hinj)

/-- Over `ℤ`, the squarefree coefficient `(1, …, 1)` of `skewSchurQPoly n ℤ S` is `≥ 2 ^ n`. -/
theorem pow_two_le_coeff_skewSchurQPoly_int_ones {n : ℕ} {S : Finset (ℕ × ℕ)} (hcard : S.card = n) :
    (2 ^ n : ℤ) ≤ (skewSchurQPoly n ℤ S).coeff (Finsupp.equivFunOnFinite.symm fun _ ↦ 1) := by
  have h := pow_two_le_coeff_skewSchurQPoly_ones hcard
  rw [← map_skewSchurQPoly (Nat.castRingHom ℤ), coeff_map]; simpa using Int.ofNat_le.mpr h

/-- For any finite cell set `S` with `S.card = n`, `skewSchurQPoly n ℤ S ≠ 0`. -/
theorem skewSchurQPoly_ne_zero {n : ℕ} {S : Finset (ℕ × ℕ)} (hcard : S.card = n) :
    skewSchurQPoly n ℤ S ≠ 0 := fun hz ↦ by
  have h := pow_two_le_coeff_skewSchurQPoly_int_ones hcard
  have h0 := congrArg (lcoeff ℤ (Finsupp.equivFunOnFinite.symm fun _ ↦ 1)) hz
  rw [lcoeff_apply, map_zero] at h0; have : (0 : ℤ) < 2 ^ n := by positivity
  omega

/-- For any `S₁, S₂` of cardinality `n`, `skewSchurQPoly n ℤ S₁ + skewSchurQPoly n ℤ S₂ ≠ 0`. -/
theorem skewSchurQPoly_add_ne_zero {n : ℕ} {S₁ S₂ : Finset (ℕ × ℕ)}
    (h₁ : S₁.card = n) (h₂ : S₂.card = n) :
    skewSchurQPoly n ℤ S₁ + skewSchurQPoly n ℤ S₂ ≠ 0 := fun hz ↦ by
  have hc₁ := pow_two_le_coeff_skewSchurQPoly_int_ones h₁
  have hc₂ := pow_two_le_coeff_skewSchurQPoly_int_ones h₂
  have hs := congrArg (lcoeff ℤ (Finsupp.equivFunOnFinite.symm fun _ ↦ 1)) hz
  rw [map_add, map_zero, lcoeff_apply, lcoeff_apply] at hs; have : (0 : ℤ) < 2 ^ n := by positivity
  omega

/-! ### 6. Concrete witnesses and non-vacuity checks -/

/-- The `2×2` square Young diagram `{(0,0), (0,1), (1,0), (1,1)}`. -/
def twoByTwo : YoungDiagram := YoungDiagram.ofRowLens [2, 2] (by decide)

/-- The 3-cell hook Young diagram `(2, 1) = {(0,0), (0,1), (1,0)}`. -/
def hookThree : YoungDiagram := YoungDiagram.ofRowLens [2, 1] (by decide)

theorem twoByTwo_cells : twoByTwo.cells = {(0, 0), (0, 1), (1, 0), (1, 1)} := by decide

theorem hookThree_cells : hookThree.cells = {(0, 0), (0, 1), (1, 0)} := by decide

theorem containsTwoByTwo_twoByTwo : ContainsTwoByTwo twoByTwo.cells :=
  ⟨0, 0, by simp [twoByTwo_cells], by simp [twoByTwo_cells],
    by simp [twoByTwo_cells], by simp [twoByTwo_cells]⟩

/-- The 1-variable skew Schur $Q$-polynomial of the `2×2` square vanishes. -/
theorem skewSchurQPoly_one_twoByTwo (R : Type*) [CommSemiring R] :
    skewSchurQPoly 1 R twoByTwo.cells = 0 :=
  skewSchurQPoly_one_eq_zero_of_containsTwoByTwo R containsTwoByTwo_twoByTwo

/-- In 4 variables, the `2×2` square polynomial is nonzero over `ℤ`. -/
theorem skewSchurQPoly_four_twoByTwo_ne_zero : skewSchurQPoly 4 ℤ twoByTwo.cells ≠ 0 :=
  skewSchurQPoly_ne_zero (by rw [twoByTwo_cells]; decide)

theorem not_containsTwoByTwo_hookThree : ¬ ContainsTwoByTwo hookThree.cells := by
  rintro ⟨i, j, h00, h01, h10, h11⟩; rw [hookThree_cells] at h00 h01 h10 h11
  simp only [mem_insert, mem_singleton, Prod.mk.injEq] at h00 h01 h10 h11; omega

theorem vertEdges_hookThree : vertEdges hookThree.cells = {(0, 0)} := by
  rw [vertEdges_def, hookThree_cells]; decide

theorem horizEdges_hookThree : horizEdges hookThree.cells = {(0, 1)} := by
  rw [horizEdges_def, hookThree_cells]; decide

/-- The 3-cell hook has exactly `2` weakly amenable tableaux in 1 variable. -/
theorem card_boundedWAT_one_hookThree : Fintype.card (BoundedWAT 1 hookThree.cells) = 2 := by
  rw [card_boundedWAT_one (isSkewDiagram_cells hookThree) not_containsTwoByTwo_hookThree,
    vertEdges_hookThree, horizEdges_hookThree, hookThree_cells]; decide

/-- Exact 1-variable skew Schur $Q$-polynomial of the 3-cell hook: `2 • X 0 ^ 3`. -/
theorem skewSchurQPoly_one_hookThree (R : Type*) [CommSemiring R] :
    skewSchurQPoly 1 R hookThree.cells = (2 : R) • (X 0 ^ 3) := by
  rw [skewSchurQPoly_one_eq_smul_X_pow R (isSkewDiagram_cells hookThree)
      not_containsTwoByTwo_hookThree, vertEdges_hookThree, horizEdges_hookThree, hookThree_cells]
  norm_num

/-- Non-vacuity witness for `IsWeaklyAmenable` on `hookThree.cells`. -/
theorem exists_weaklyAmenable_and_not :
    (∃ T : ℕ × ℕ → SignedLetter, IsWeaklyAmenable hookThree.cells T) ∧
      (∃ T : ℕ × ℕ → SignedLetter, ¬ IsWeaklyAmenable hookThree.cells T) :=
  ⟨⟨_, ((boundedWATOneEquiv (isSkewDiagram_cells hookThree)
      not_containsTwoByTwo_hookThree).symm fun _ ↦ false).isWeaklyAmenable⟩,
   ⟨fun _ ↦ primed 0, fun h ↦ by
     have ht := (h.1 0 0 1 (by simp [hookThree_cells]) (by simp [hookThree_cells]) (by omega)).2 rfl
     simp at ht⟩⟩
end SchurQ
