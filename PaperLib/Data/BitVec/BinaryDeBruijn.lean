module

public import Mathlib.Logic.Equiv.Defs
public import Mathlib.SetTheory.Cardinal.Finite

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Data.BitVec
import Mathlib.Data.Fintype.BigOperators
import Mathlib.GroupTheory.Perm.Cycle.Concrete
import Mathlib.GroupTheory.Perm.List
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.LinearAlgebra.Charpoly.Basic
import Mathlib.LinearAlgebra.Charpoly.ToMatrix
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.Charpoly.LinearMap

/-!
# Binary De Bruijn Cycles and Flye Sainte-Marie–de Bruijn / BEST Enumeration

This module develops the theory and exact enumeration of binary de Bruijn cycles under standard
Lean axioms.

## Main definitions

- `PaperLib.Data.BitVec.BinaryDeBruijn.deBruijnWindow`: cyclic length-`n` sliding window of a
  cyclic binary sequence `Fin (2 ^ n) → Bool`.
- `PaperLib.Data.BitVec.BinaryDeBruijn.IsBinaryDeBruijnCycle`: predicate asserting that the
  sliding-window map is bijective.
- `PaperLib.Data.BitVec.BinaryDeBruijn.deBruijnWindowEquiv`: induced equivalence
  `Fin (2 ^ n) ≃ BitVec n`.
- `PaperLib.Data.BitVec.BinaryDeBruijn.rotateDeBruijnSeq` and
  `PaperLib.Data.BitVec.BinaryDeBruijn.deBruijnCycleEquivRootedProdFin`: cyclic rotation and
  canonical rooted-phase product decomposition.

## Main results

- `PaperLib.Data.BitVec.BinaryDeBruijn.deBruijnCycle_binaryWindow_exactBijection`: exact
  sliding-window bijection criterion, together with cyclic-rotation invariance and unique
  `0#n`-rooting (`PaperLib.Data.BitVec.BinaryDeBruijn.existsUnique_rotateDeBruijnSeq_window_zero`).
- `PaperLib.Data.BitVec.BinaryDeBruijn.flySpeckBest_eulerianDeBruijn_count`:
  Flye Sainte-Marie–de Bruijn / BEST exact count `2 ^ (2 ^ (n - 1) - n)` of `0#n`-rooted binary
  de Bruijn cycles of order `n ≥ 1`, proved via the spectral Laplacian of the de Bruijn digraph,
  the directed Matrix-Tree theorem, and the BEST correspondence with spanning in-trees
  (arborescences).
- `PaperLib.Data.BitVec.BinaryDeBruijn.card_isBinaryDeBruijnCycle`: total count
  `2 ^ (2 ^ (n - 1))` of phase-labelled binary de Bruijn cycles of order `n ≥ 1`.
- `PaperLib.Data.BitVec.BinaryDeBruijn.exists_isBinaryDeBruijnCycle_rooted` and
  `PaperLib.Data.BitVec.BinaryDeBruijn.exists_isBinaryDeBruijnCycle`: existence for every order.

## References

- C. Flye Sainte-Marie, *Solution to question nr. 48*, L'Intermédiaire des Mathématiciens 1
  (1894), 107–110.
- N. G. de Bruijn, *A combinatorial problem*, Proc. Koninklijke Nederlandse Akademie van
  Wetenschappen 49 (1946), 758–764.
- T. van Aardenne-Ehrenfest and N. G. de Bruijn, *Circuits and Trees in Oriented Linear Graphs*
  (1951), reprinted in *Classic Papers in Combinatorics*, Birkhäuser Boston (2009),
  DOI `10.1007/978-0-8176-4842-8_12`.
- H. Fredricksen and J. Maiorana, *Necklaces of beads in k colors and k-ary de Bruijn sequences*,
  Discrete Mathematics (1978), DOI `10.1016/0012-365x(78)90002-x`.
- D. E. Knuth, *The Art of Computer Programming, Volume 4A: Combinatorial Algorithms, Part 1*,
  Addison-Wesley, Upper Saddle River, NJ (2011), ISBN `978-0-201-03804-0`.
-/

public section

namespace PaperLib.Data.BitVec.BinaryDeBruijn

/-! ### 1. Binary De Bruijn Cycles and Flye Sainte-Marie–de Bruijn / BEST Enumeration -/

section BinaryDeBruijn
private local instance instFintypeBitVec (m : ℕ) : Fintype (BitVec m) :=
  Fintype.ofEquiv (Fin (2 ^ m))
    ⟨BitVec.ofFin, BitVec.toFin, BitVec.toFin_ofFin, BitVec.ofFin_toFin⟩

private lemma card_bitVec (m : ℕ) : Fintype.card (BitVec m) = 2 ^ m := by
  rw [Fintype.ofEquiv_card, Fintype.card_fin]

/-- Cyclic length-`n` sliding window of `s : Fin (2 ^ n) → Bool` starting at `i`, with `s i` at
the MSB and `s ((i + n - 1) % 2 ^ n)` at the LSB. -/
def deBruijnWindow (n : ℕ) (s : Fin (2 ^ n) → Bool) (i : Fin (2 ^ n)) : BitVec n :=
  (BitVec.ofBoolListLE (List.ofFn fun j : Fin n ↦
    s ⟨(i.1 + (n - 1 - j.1)) % 2 ^ n, Nat.mod_lt _ (by positivity)⟩)).cast List.length_ofFn

/-- Definitional unfolding of `deBruijnWindow`. -/
theorem deBruijnWindow_def (n : ℕ) (s : Fin (2 ^ n) → Bool) (i : Fin (2 ^ n)) :
    deBruijnWindow n s i = (BitVec.ofBoolListLE (List.ofFn fun j : Fin n ↦
      s ⟨(i.1 + (n - 1 - j.1)) % 2 ^ n, Nat.mod_lt _ (by positivity)⟩)).cast List.length_ofFn := by
  rfl

@[simp]
theorem getLsbD_deBruijnWindow (n : ℕ) (s : Fin (2 ^ n) → Bool) (i : Fin (2 ^ n)) (j : ℕ) :
    (deBruijnWindow n s i).getLsbD j =
      if _ : j < n then s ⟨(i.1 + (n - 1 - j)) % 2 ^ n, Nat.mod_lt _ (by positivity)⟩
      else false := by
  rw [deBruijnWindow_def, BitVec.getLsbD_cast, BitVec.getLsbD_ofBoolListLE,
    List.getD_eq_getElem?_getD, List.getElem?_ofFn]
  split_ifs <;> rfl

@[simp]
theorem getMsbD_deBruijnWindow (n : ℕ) (s : Fin (2 ^ n) → Bool) (i : Fin (2 ^ n)) (t : ℕ) :
    (deBruijnWindow n s i).getMsbD t =
      if _ : t < n then s ⟨(i.1 + t) % 2 ^ n, Nat.mod_lt _ (by positivity)⟩
      else false := by
  rw [BitVec.getMsbD_eq_getLsbD, getLsbD_deBruijnWindow]
  by_cases ht : t < n
  · have hlt : n - 1 - t < n := by omega
    simp only [ht, hlt, ↓reduceDIte, decide_true, Bool.true_and]
    congr 1; ext; dsimp only; rw [Nat.sub_sub_self (by omega)]
  · simp [ht]

@[simp]
theorem msb_deBruijnWindow (k : ℕ) (s : Fin (2 ^ (k + 1)) → Bool) (i : Fin (2 ^ (k + 1))) :
    (deBruijnWindow (k + 1) s i).msb = s i := by
  rw [BitVec.msb_eq_getLsbD_last, getLsbD_deBruijnWindow]
  simp [Nat.mod_eq_of_lt i.2]

/-- Advancing the cyclic index by `1` drops the MSB and shifts the next bit into the LSB:
`((deBruijnWindow (k + 1) s (i + 1)) >>> 1).setWidth k = (deBruijnWindow (k + 1) s i).setWidth k`.
-/
theorem deBruijnWindow_shift_eq (k : ℕ) (s : Fin (2 ^ (k + 1)) → Bool)
    (i : Fin (2 ^ (k + 1))) :
    ((deBruijnWindow (k + 1) s (i + 1)) >>> 1).setWidth k =
      (deBruijnWindow (k + 1) s i).setWidth k := by
  refine BitVec.eq_of_getLsbD_eq fun j hj ↦ ?_
  simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight, getLsbD_deBruijnWindow, hj,
    decide_true, Bool.true_and, show 1 + j < k + 1 by omega, show j < k + 1 by omega, ↓reduceDIte]
  refine congrArg s (Fin.ext <| by
    dsimp only; rw [Fin.val_add, show (1 : Fin (2 ^ (k + 1))).1 = 1 from
      Nat.mod_eq_of_lt (Nat.one_lt_two_pow k.succ_ne_zero), Nat.mod_add_mod]; congr 1; omega)

/-- A sequence `s : Fin (2 ^ n) → Bool` is a binary de Bruijn cycle of order `n` if its cyclic
length-`n` sliding window map `deBruijnWindow n s` is bijective. -/
def IsBinaryDeBruijnCycle (n : ℕ) (s : Fin (2 ^ n) → Bool) : Prop :=
  Function.Bijective (deBruijnWindow n s)

/-- Definitional unfolding of `IsBinaryDeBruijnCycle`. -/
theorem isBinaryDeBruijnCycle_def (n : ℕ) (s : Fin (2 ^ n) → Bool) :
    IsBinaryDeBruijnCycle n s = Function.Bijective (deBruijnWindow n s) := by rfl

/-- Characterization of `IsBinaryDeBruijnCycle` as bijectivity of the sliding window map. -/
theorem isBinaryDeBruijnCycle_iff (n : ℕ) (s : Fin (2 ^ n) → Bool) :
    IsBinaryDeBruijnCycle n s ↔ Function.Bijective (deBruijnWindow n s) := Iff.rfl

/-- Explicit equivalence `Fin (2 ^ n) ≃ BitVec n` induced by a binary de Bruijn cycle `s`. -/
noncomputable def deBruijnWindowEquiv {n : ℕ} {s : Fin (2 ^ n) → Bool}
    (hs : IsBinaryDeBruijnCycle n s) : Fin (2 ^ n) ≃ BitVec n :=
  Equiv.ofBijective (deBruijnWindow n s) hs

@[simp]
theorem deBruijnWindowEquiv_apply {n : ℕ} {s : Fin (2 ^ n) → Bool}
    (hs : IsBinaryDeBruijnCycle n s) (i : Fin (2 ^ n)) :
    deBruijnWindowEquiv hs i = deBruijnWindow n s i := by rfl

/-- Injectivity suffices for `IsBinaryDeBruijnCycle` by finiteness of `BitVec n`. -/
theorem isBinaryDeBruijnCycle_iff_injective {n : ℕ} (s : Fin (2 ^ n) → Bool) :
    IsBinaryDeBruijnCycle n s ↔ Function.Injective (deBruijnWindow n s) := by
  rw [isBinaryDeBruijnCycle_iff, Fintype.bijective_iff_injective_and_card,
    Fintype.card_fin, card_bitVec, and_iff_left rfl]

/-- Decidability of `IsBinaryDeBruijnCycle n s` via injectivity on `Fin (2 ^ n)`. -/
scoped instance instDecidableIsBinaryDeBruijnCycle (n : ℕ) (s : Fin (2 ^ n) → Bool) :
    Decidable (IsBinaryDeBruijnCycle n s) :=
  decidable_of_iff (∀ a b : Fin (2 ^ n), deBruijnWindow n s a = deBruijnWindow n s b → a = b)
    (isBinaryDeBruijnCycle_iff_injective s).symm

/-- Surjectivity suffices for `IsBinaryDeBruijnCycle` by finiteness of `BitVec n`. -/
theorem isBinaryDeBruijnCycle_iff_surjective {n : ℕ} (s : Fin (2 ^ n) → Bool) :
    IsBinaryDeBruijnCycle n s ↔ Function.Surjective (deBruijnWindow n s) := by
  rw [isBinaryDeBruijnCycle_iff, Fintype.bijective_iff_surjective_and_card,
    Fintype.card_fin, card_bitVec, and_iff_left rfl]

/-- **Exact window-bijection characterization**: `s : Fin (2 ^ n) → Bool` is a binary de Bruijn
cycle of order `n` iff `deBruijnWindow n s` visits every `n`-bit vector `w : BitVec n` at a unique
cyclic position `i : Fin (2 ^ n)`. -/
theorem deBruijnCycle_binaryWindow_exactBijection {n : ℕ} (s : Fin (2 ^ n) → Bool) :
    IsBinaryDeBruijnCycle n s ↔
      ∀ w : BitVec n, ∃! i : Fin (2 ^ n), deBruijnWindow n s i = w :=
  Function.bijective_iff_existsUnique _

/-- Cyclic rotation of `s : Fin (2 ^ n) → Bool` by `r : Fin (2 ^ n)` positions. -/
def rotateDeBruijnSeq {n : ℕ} (s : Fin (2 ^ n) → Bool) (r : Fin (2 ^ n)) :
    Fin (2 ^ n) → Bool := fun i ↦ s (i + r)

/-- Definitional unfolding of `rotateDeBruijnSeq`. -/
theorem rotateDeBruijnSeq_def {n : ℕ} (s : Fin (2 ^ n) → Bool) (r : Fin (2 ^ n)) :
    rotateDeBruijnSeq s r = fun i ↦ s (i + r) := by rfl

/-- Pointwise evaluation of `rotateDeBruijnSeq`. -/
@[simp]
theorem rotateDeBruijnSeq_apply {n : ℕ} (s : Fin (2 ^ n) → Bool) (r i : Fin (2 ^ n)) :
    rotateDeBruijnSeq s r i = s (i + r) := by rfl

@[simp]
theorem deBruijnWindow_rotateDeBruijnSeq {n : ℕ} (s : Fin (2 ^ n) → Bool) (r i : Fin (2 ^ n)) :
    deBruijnWindow n (rotateDeBruijnSeq s r) i = deBruijnWindow n s (i + r) := by
  refine BitVec.eq_of_getLsbD_eq fun j hj ↦ ?_
  simp only [getLsbD_deBruijnWindow, hj, ↓reduceDIte, rotateDeBruijnSeq]
  exact congrArg s (Fin.ext (by simp only [Fin.val_add, Nat.mod_add_mod]; ring_nf))

@[simp]
theorem isBinaryDeBruijnCycle_rotate_iff {n : ℕ} (s : Fin (2 ^ n) → Bool) (r : Fin (2 ^ n)) :
    IsBinaryDeBruijnCycle n (rotateDeBruijnSeq s r) ↔ IsBinaryDeBruijnCycle n s := by
  let e : Fin (2 ^ n) ≃ Fin (2 ^ n) :=
    ⟨(· + r), (· - r), fun i ↦ add_sub_cancel_right i r, fun i ↦ sub_add_cancel i r⟩
  rw [isBinaryDeBruijnCycle_iff, show deBruijnWindow n (rotateDeBruijnSeq s r) =
      deBruijnWindow n s ∘ e from funext (deBruijnWindow_rotateDeBruijnSeq s r),
    isBinaryDeBruijnCycle_iff]
  exact ⟨fun h ↦ by simpa [Function.comp_def, e] using h.comp e.symm.bijective,
    fun h ↦ h.comp e.bijective⟩

/-- Every binary de Bruijn cycle has a unique cyclic shift whose window at `0` equals `0#n`. -/
theorem existsUnique_rotateDeBruijnSeq_window_zero {n : ℕ} {s : Fin (2 ^ n) → Bool}
    (hs : IsBinaryDeBruijnCycle n s) :
    ∃! r : Fin (2 ^ n), deBruijnWindow n (rotateDeBruijnSeq s r) 0 = 0#n := by
  simpa [deBruijnWindow_rotateDeBruijnSeq] using
    (deBruijnCycle_binaryWindow_exactBijection s).mp hs 0#n

/-- Rooted cyclic decomposition: all order-`n` binary de Bruijn cycles split into `0#n`-rooted
cycles paired with a cyclic phase `r : Fin (2 ^ n)`. -/
noncomputable def deBruijnCycleEquivRootedProdFin (n : ℕ) :
    {s : Fin (2 ^ n) → Bool // IsBinaryDeBruijnCycle n s} ≃
      {s : Fin (2 ^ n) → Bool // IsBinaryDeBruijnCycle n s ∧ deBruijnWindow n s 0 = 0#n} ×
        Fin (2 ^ n) where
  toFun s :=
    let r := (deBruijnWindowEquiv s.2).symm 0#n
    (⟨rotateDeBruijnSeq s.1 r, (isBinaryDeBruijnCycle_rotate_iff s.1 r).mpr s.2, by
      rw [deBruijnWindow_rotateDeBruijnSeq, zero_add]
      exact (deBruijnWindowEquiv s.2).apply_symm_apply 0#n⟩, r)
  invFun p := ⟨rotateDeBruijnSeq p.1.1 (-p.2), (isBinaryDeBruijnCycle_rotate_iff _ _).mpr p.1.2.1⟩
  left_inv s := Subtype.ext <| funext fun i ↦ by
    dsimp [rotateDeBruijnSeq]; rw [add_assoc, neg_add_cancel, add_zero]
  right_inv := fun ⟨⟨s₀, hs₀, h0⟩, r⟩ ↦ by
    have hr : (deBruijnWindowEquiv ((isBinaryDeBruijnCycle_rotate_iff s₀ (-r)).mpr hs₀)).symm 0#n =
        r := (Equiv.symm_apply_eq _).mpr <| by
      change 0#n = deBruijnWindow n (rotateDeBruijnSeq s₀ (-r)) r
      rw [deBruijnWindow_rotateDeBruijnSeq, add_neg_cancel, h0]
    exact Prod.ext (Subtype.ext <| funext fun i ↦ by
      dsimp only [rotateDeBruijnSeq]; rw [hr, add_assoc, add_neg_cancel, add_zero]) hr

/-- Underlying rooted sequence of `deBruijnCycleEquivRootedProdFin`. -/
@[simp]
theorem deBruijnCycleEquivRootedProdFin_apply_fst_val {n : ℕ}
    (s : {s : Fin (2 ^ n) → Bool // IsBinaryDeBruijnCycle n s}) :
    (deBruijnCycleEquivRootedProdFin n s).1.1 =
      rotateDeBruijnSeq s.1 ((deBruijnWindowEquiv s.2).symm 0#n) := by rfl

/-- Cyclic phase component of `deBruijnCycleEquivRootedProdFin`. -/
@[simp]
theorem deBruijnCycleEquivRootedProdFin_apply_snd {n : ℕ}
    (s : {s : Fin (2 ^ n) → Bool // IsBinaryDeBruijnCycle n s}) :
    (deBruijnCycleEquivRootedProdFin n s).2 = (deBruijnWindowEquiv s.2).symm 0#n := by rfl

/-- Forward evaluation of `deBruijnCycleEquivRootedProdFin` on underlying sequence and phase. -/
theorem deBruijnCycleEquivRootedProdFin_apply {n : ℕ}
    (s : {s : Fin (2 ^ n) → Bool // IsBinaryDeBruijnCycle n s}) :
    ((deBruijnCycleEquivRootedProdFin n s).1.1, (deBruijnCycleEquivRootedProdFin n s).2) =
      (rotateDeBruijnSeq s.1 ((deBruijnWindowEquiv s.2).symm 0#n),
        (deBruijnWindowEquiv s.2).symm 0#n) := by rfl

/-- Inverse evaluation of `deBruijnCycleEquivRootedProdFin` on underlying sequence. -/
@[simp]
theorem deBruijnCycleEquivRootedProdFin_symm_apply {n : ℕ}
    (p : {s : Fin (2 ^ n) → Bool // IsBinaryDeBruijnCycle n s ∧ deBruijnWindow n s 0 = 0#n} ×
      Fin (2 ^ n)) :
    ((deBruijnCycleEquivRootedProdFin n).symm p).1 = rotateDeBruijnSeq p.1.1 (-p.2) := by rfl

/-- For order `n = 0`, every `s : Fin (2 ^ 0) → Bool` is a binary de Bruijn cycle. -/
theorem isBinaryDeBruijnCycle_zero (s : Fin (2 ^ 0) → Bool) : IsBinaryDeBruijnCycle 0 s :=
  ⟨fun a b _ ↦ Fin.ext (by omega), fun w ↦ ⟨0, Subsingleton.elim _ w⟩⟩

private def stepBitVec {k : ℕ} (u : BitVec k) (b : Bool) : BitVec k :=
  (u.concat b).setWidth k

private lemma concat_src {k : ℕ} (u : BitVec k) (b : Bool) :
    ((u.concat b) >>> 1).setWidth k = u := BitVec.eq_of_getLsbD_eq fun j hj ↦ by
  simp [BitVec.getLsbD_ushiftRight, BitVec.getLsbD_concat, hj]

private lemma concat_inj {k : ℕ} (u : BitVec k) {b₁ b₂ : Bool}
    (h : u.concat b₁ = u.concat b₂) : b₁ = b₂ := by
  simpa [BitVec.getLsbD_concat] using congrArg (fun z : BitVec (k + 1) ↦ z.getLsbD 0) h

private lemma concat_surj {k : ℕ} {u : BitVec k} {e : BitVec (k + 1)}
    (h : (e >>> 1).setWidth k = u) : ∃ b : Bool, u.concat b = e := by
  refine ⟨e.getLsbD 0, BitVec.eq_of_getLsbD_eq fun j hj ↦ ?_⟩
  rw [BitVec.getLsbD_concat]; split_ifs with hj0
  · subst hj0; rfl
  · have hbit := congrArg (fun v : BitVec k ↦ v.getLsbD (j - 1)) h
    rw [BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight] at hbit
    simp only [show j - 1 < k by omega, decide_true, Bool.true_and] at hbit
    rw [show 1 + (j - 1) = j by omega] at hbit; exact hbit.symm

private lemma filter_src_eq_pair (k : ℕ) (u : BitVec k) :
    (Finset.univ.filter fun e : BitVec (k + 1) ↦ (e >>> 1).setWidth k = u) =
      {u.concat false, u.concat true} := by
  ext e; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
    Finset.mem_singleton]
  refine ⟨fun h ↦ ?_, fun h ↦ by rcases h with rfl | rfl <;> exact concat_src u _⟩
  obtain ⟨b, rfl⟩ := concat_surj h; cases b <;> simp

private lemma filter_tgt_eq_pair (k : ℕ) (v : BitVec k) :
    (Finset.univ.filter fun e : BitVec (k + 1) ↦ e.setWidth k = v) =
      {BitVec.cons false v, BitVec.cons true v} := by
  ext e; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
    Finset.mem_singleton]
  refine ⟨fun h ↦ ?_, fun h ↦ by rcases h with rfl | rfl <;> exact BitVec.setWidth_cons⟩
  cases hb : e.msb <;> [left; right] <;> simpa [hb, h] using (BitVec.cons_msb_setWidth e).symm

private def deBruijnAdjMatrix (k : ℕ) : Matrix (BitVec k) (BitVec k) ℚ :=
  Matrix.of fun u v : BitVec k ↦
    ((Finset.univ.filter fun e : BitVec (k + 1) ↦
      (e >>> 1).setWidth k = u ∧ e.setWidth k = v).card : ℚ)

private lemma deBruijnAdjMatrix_apply_eq_sum_bool (k : ℕ) (u v : BitVec k) :
    deBruijnAdjMatrix k u v = ∑ b : Bool, if stepBitVec u b = v then (1 : ℚ) else 0 := by
  have hcard : (Finset.univ.filter fun e : BitVec (k + 1) ↦
      (e >>> 1).setWidth k = u ∧ e.setWidth k = v).card =
      (Finset.univ.filter fun b : Bool ↦ stepBitVec u b = v).card := by
    refine (Finset.card_bij (fun b _ ↦ u.concat b)
      (fun b hb ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, concat_src u b,
        (Finset.mem_filter.mp hb).2⟩) (fun _ _ _ _ h ↦ concat_inj u h) (fun e he ↦ ?_)).symm
    rcases Finset.mem_filter.mp he with ⟨_, hsrc, htgt⟩
    obtain ⟨b, rfl⟩ := concat_surj hsrc
    exact ⟨b, Finset.mem_filter.mpr ⟨Finset.mem_univ _, htgt⟩, rfl⟩
  rw [deBruijnAdjMatrix, Matrix.of_apply, hcard, Finset.card_filter, Nat.cast_sum]; simp

private lemma row_sum_deBruijnAdjMatrix (k : ℕ) (u : BitVec k) :
    ∑ v : BitVec k, deBruijnAdjMatrix k u v = 2 := by
  simp_rw [deBruijnAdjMatrix_apply_eq_sum_bool]; rw [Finset.sum_comm]; simp

private lemma col_sum_deBruijnAdjMatrix (k : ℕ) (v : BitVec k) :
    ∑ u : BitVec k, deBruijnAdjMatrix k u v = 2 := by
  simp only [deBruijnAdjMatrix, Matrix.of_apply, ← Nat.cast_sum]
  have hfib := Finset.card_eq_sum_card_fiberwise
    (f := fun e : BitVec (k + 1) ↦ (e >>> 1).setWidth k)
    (s := Finset.univ.filter fun e : BitVec (k + 1) ↦ e.setWidth k = v)
    (t := (Finset.univ : Finset (BitVec k))) (fun _ _ ↦ Finset.mem_univ _)
  rw [show (∑ u : BitVec k, (Finset.univ.filter fun e : BitVec (k + 1) ↦
        (e >>> 1).setWidth k = u ∧ e.setWidth k = v).card) =
      ∑ u : BitVec k, ((Finset.univ.filter fun e : BitVec (k + 1) ↦ e.setWidth k = v).filter
        fun e : BitVec (k + 1) ↦ (e >>> 1).setWidth k = u).card from
      Finset.sum_congr rfl fun u _ ↦ congrArg Finset.card (by ext e; simp [and_comm]),
    ← hfib, filter_tgt_eq_pair, Finset.card_pair fun h ↦
      Bool.false_ne_true (by simpa using congrArg BitVec.msb h)]
  norm_num

private lemma toLin'_deBruijnAdjMatrix_apply (k : ℕ) (x : BitVec k → ℚ) (u : BitVec k) :
    (Matrix.toLin' (deBruijnAdjMatrix k) x) u =
      x (stepBitVec u false) + x (stepBitVec u true) := by
  simp only [Matrix.toLin'_apply, Matrix.mulVec, dotProduct, deBruijnAdjMatrix_apply_eq_sum_bool,
    Finset.sum_mul]
  rw [Finset.sum_comm]; simp [ite_mul, add_comm]

private lemma toLin'_deBruijnAdjMatrix_pow_apply (k m : ℕ) (x : BitVec k → ℚ) (u : BitVec k) :
    ((Matrix.toLin' (deBruijnAdjMatrix k) ^ m) x) u =
      ∑ t : Fin (2 ^ m), x (BitVec.ofNat k (u.toNat * 2 ^ m + t.1)) := by
  induction m generalizing u with
  | zero => simp
  | succ m ih =>
    rw [pow_succ', mul_apply_eq_comp, toLin'_deBruijnAdjMatrix_apply, ih, ih]
    have hstep (b : Bool) (t : Fin (2 ^ m)) :
        BitVec.ofNat k ((stepBitVec u b).toNat * 2 ^ m + t.1) =
          BitVec.ofNat k (u.toNat * 2 ^ (m + 1) + (b.toNat * 2 ^ m + t.1)) :=
      BitVec.eq_of_toNat_eq <| by
        simp only [stepBitVec, BitVec.toNat_setWidth, BitVec.toNat_concat, BitVec.toNat_ofNat]
        rw [Nat.add_mod, Nat.mod_mul_mod, ← Nat.add_mod, pow_succ']; congr 1; ring
    simp_rw [hstep]
    let f : ℕ → ℚ := fun t ↦ x (BitVec.ofNat k (u.toNat * 2 ^ (m + 1) + t))
    change _ = ∑ t : Fin (2 ^ (m + 1)), f t.1
    conv_rhs =>
      rw [Fin.sum_univ_eq_sum_range f, show 2 ^ (m + 1) = 2 ^ m + 2 ^ m by rw [pow_succ', two_mul],
        Finset.sum_range_add, ← Fin.sum_univ_eq_sum_range f,
        ← Fin.sum_univ_eq_sum_range (fun t ↦ f (2 ^ m + t))]
    simp [f]

private def deBruijnLap (k : ℕ) : Matrix (BitVec k) (BitVec k) ℚ :=
  (2 : ℚ) • (1 : Matrix (BitVec k) (BitVec k) ℚ) - deBruijnAdjMatrix k

private lemma det_deBruijnLap_add_ones (k : ℕ) :
    (deBruijnLap k + Matrix.of fun _ _ : BitVec k ↦ (1 : ℚ)).det =
      (2 ^ k : ℚ) * (2 : ℚ) ^ (2 ^ k - 1) := by
  let fA := Matrix.toLin' (deBruijnAdjMatrix k)
  let fL : (BitVec k → ℚ) →ₗ[ℚ] (BitVec k → ℚ) := (2 : ℚ) • LinearMap.id - fA
  let J : Matrix (BitVec k) (BitVec k) ℚ := Matrix.of fun _ _ ↦ 1
  let fJ := Matrix.toLin' J; let c1 : BitVec k → ℚ := fun _ ↦ 1
  let phi : (BitVec k → ℚ) →ₗ[ℚ] ℚ :=
    ⟨⟨fun x ↦ ∑ u : BitVec k, x u, fun _ _ ↦ Finset.sum_add_distrib⟩,
      fun c x ↦ by simp [smul_eq_mul, Finset.mul_sum]⟩
  let H := LinearMap.ker phi
  have hphi_c1 : phi c1 = (2 ^ k : ℚ) := by simp [phi, c1, card_bitVec]
  have h2k_ne : (2 ^ k : ℚ) ≠ 0 := by positivity
  have hfA_c1 : fA c1 = (2 : ℚ) • c1 := funext fun u ↦ by
    simpa [fA, c1, Matrix.toLin'_apply, Matrix.mulVec, dotProduct] using
      row_sum_deBruijnAdjMatrix k u
  have hphi_fA (x : BitVec k → ℚ) : phi (fA x) = 2 * phi x := by
    change ∑ u, ∑ v, deBruijnAdjMatrix k u v * x v = 2 * ∑ v, x v
    rw [Finset.sum_comm, Finset.mul_sum]
    exact Finset.sum_congr rfl fun v _ ↦ by rw [← Finset.sum_mul, col_sum_deBruijnAdjMatrix]
  have hH_invA : ∀ x ∈ H, fA x ∈ H := fun x hx ↦ by
    change phi (fA x) = 0; rw [hphi_fA, show phi x = 0 from hx, mul_zero]
  have hH_invL : ∀ x ∈ H, fL x ∈ H := fun x hx ↦ H.sub_mem (H.smul_mem _ hx) (hH_invA x hx)
  let fAH := fA.restrict hH_invA; let fLH := fL.restrict hH_invL
  let e : (ℚ × H) ≃ₗ[ℚ] (BitVec k → ℚ) :=
    { toFun := fun p ↦ p.1 • c1 + p.2.1
      invFun := fun x ↦ (phi x / (2 ^ k : ℚ), ⟨x - (phi x / (2 ^ k : ℚ)) • c1, by
        change phi (x - (phi x / (2 ^ k : ℚ)) • c1) = 0
        rw [map_sub, map_smul, smul_eq_mul, hphi_c1, div_mul_cancel₀ _ h2k_ne, sub_self]⟩)
      map_add' := fun _ _ ↦ by simp [add_smul]; abel
      map_smul' := fun _ _ ↦ by simp [smul_add, smul_smul]
      left_inv := fun ⟨c, y⟩ ↦ by
        have hp : phi (c • c1 + y.1) = c * (2 ^ k : ℚ) := by
          rw [map_add, map_smul, smul_eq_mul, hphi_c1, show phi y.1 = 0 from y.2, add_zero]
        exact Prod.ext (by dsimp; rw [hp, mul_div_cancel_right₀ _ h2k_ne])
          (Subtype.ext <| by dsimp; rw [hp, mul_div_cancel_right₀ _ h2k_ne]; abel)
      right_inv := fun _ ↦ by dsimp; abel }
  have hfJ_eq (x : BitVec k → ℚ) : fJ x = phi x • c1 := funext fun u ↦ by
    simp [fJ, J, phi, c1, Matrix.toLin'_apply, Matrix.mulVec, dotProduct]
  have hconj : e.symm.conj (fL + fJ) = ((2 ^ k : ℚ) • LinearMap.id).prodMap fLH :=
    LinearMap.ext fun ⟨c, y⟩ ↦ by
      have hfl_c1 : fL c1 = 0 := by simp [fL, hfA_c1]
      have hval : (fL + fJ) (c • c1 + y.1) = (c * (2 ^ k : ℚ)) • c1 + fL y.1 := by
        simp only [LinearMap.add_apply, map_add, map_smul, hfl_c1, hfJ_eq, hphi_c1,
          show phi y.1 = 0 from y.2, zero_smul, zero_add, add_zero]
        rw [smul_smul, add_comm]
      have hphi_val : phi ((fL + fJ) (c • c1 + y.1)) = c * (2 ^ k : ℚ) * (2 ^ k : ℚ) := by
        rw [hval, map_add, map_smul, smul_eq_mul, hphi_c1, hH_invL y.1 y.2, add_zero]
      exact Prod.ext (by
        change phi ((fL + fJ) (c • c1 + y.1)) / (2 ^ k : ℚ) = (2 ^ k : ℚ) * c
        rw [hphi_val, mul_div_cancel_right₀ _ h2k_ne, mul_comm]) (Subtype.ext <| by
          change (fL + fJ) (c • c1 + y.1) -
            (phi ((fL + fJ) (c • c1 + y.1)) / (2 ^ k : ℚ)) • c1 = fL y.1
          rw [hphi_val, mul_div_cancel_right₀ _ h2k_ne, hval, add_sub_cancel_left])
  have hdimH : Module.finrank ℚ H = 2 ^ k - 1 := by
    have hfin := e.finrank_eq
    simp only [Module.finrank_prod, Module.finrank_self, Module.finrank_pi_fintype,
      Finset.sum_const, Finset.card_univ, card_bitVec, smul_eq_mul, mul_one] at hfin
    exact Nat.eq_sub_of_add_eq' hfin
  have hfAH_pow : fAH ^ k = 0 := LinearMap.ext fun z ↦ Subtype.ext <| funext fun u ↦ by
    have hpow (m : ℕ) (w : H) : ((fAH ^ m) w).1 = (fA ^ m) w.1 := by
      induction m generalizing w with | zero => rfl | succ m ihm => simp [pow_succ, ihm, fAH]
    rw [hpow, show (fA ^ k) z.1 u = ((Matrix.toLin' (deBruijnAdjMatrix k) ^ k) z.1) u from rfl,
      toLin'_deBruijnAdjMatrix_pow_apply]
    let eBV : Fin (2 ^ k) ≃ BitVec k :=
      ⟨BitVec.ofFin, BitVec.toFin, BitVec.toFin_ofFin, BitVec.ofFin_toFin⟩
    rw [Fintype.sum_equiv eBV _ (fun v ↦ z.1 v) fun t ↦ congrArg z.1 <| BitVec.eq_of_toNat_eq <| by
      simp [eBV, BitVec.toNat_ofFin, Nat.mod_eq_of_lt t.2]]; exact z.2
  have hfLH_char : fLH.charpoly = (Polynomial.X - Polynomial.C 2) ^ (2 ^ k - 1) := by
    let b := Module.Free.chooseBasis ℚ H
    have hneg_nil : IsNilpotent (LinearMap.toMatrix b b (-fAH)) := ⟨k, by
      change (LinearMap.toMatrixAlgEquiv b (-fAH)) ^ k = 0
      rw [← map_pow, (neg_one_smul ℚ fAH).symm, smul_pow, hfAH_pow, smul_zero, map_zero]⟩
    have hneg_char := (Matrix.isNilpotent_charpoly_sub_pow_of_isNilpotent hneg_nil).eq_zero
    rw [sub_eq_zero, LinearMap.charpoly_toMatrix, ← Module.finrank_eq_card_chooseBasisIndex,
      hdimH] at hneg_char
    rw [show fLH = -fAH - (-2 : ℚ) • 1 from LinearMap.ext fun z ↦ Subtype.ext (by
      simp [fLH, fAH, fL]; ring), LinearMap.charpoly_sub_smul, hneg_char, Polynomial.pow_comp,
      Polynomial.X_comp, Polynomial.C_neg, ← sub_eq_add_neg]
  have hid_char : ((2 ^ k : ℚ) • (LinearMap.id : ℚ →ₗ[ℚ] ℚ)).charpoly =
      Polynomial.X - Polynomial.C (2 ^ k : ℚ) := by
    let b := Module.Basis.singleton Unit ℚ
    have hmat : LinearMap.toMatrix b b ((2 ^ k : ℚ) • (LinearMap.id : ℚ →ₗ[ℚ] ℚ)) =
        Matrix.diagonal (fun _ : Unit ↦ (2 ^ k : ℚ)) := by ext _ _; simp [b]
    rw [← LinearMap.charpoly_toMatrix _ b, hmat, Matrix.charpoly_diagonal, Finset.univ_unique,
      Finset.prod_singleton]
  have hchar_eq : (deBruijnLap k + J).charpoly =
      (Polynomial.X - Polynomial.C (2 ^ k : ℚ)) * (Polynomial.X - Polynomial.C 2) ^ (2 ^ k - 1) :=
    by rw [← Matrix.charpoly_toLin', show Matrix.toLin' (deBruijnLap k + J) = fL + fJ from
      LinearMap.ext fun x ↦ funext fun u ↦ by simp [deBruijnLap, fL, fA, fJ, J],
      ← e.symm.charpoly_conj (fL + fJ), hconj, LinearMap.charpoly_prodMap, hid_char, hfLH_char]
  rw [Matrix.det_eq_sign_charpoly_coeff, card_bitVec, hchar_eq, Polynomial.coeff_zero_eq_eval_zero]
  simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X,
    Polynomial.eval_C, zero_sub]
  rw [show (-(2 ^ k : ℚ)) = (-1) * (2 ^ k : ℚ) by ring, show (-2 : ℚ) = (-1) * 2 by ring, mul_pow]
  have hsign : (-1 : ℚ) ^ (2 ^ k) * ((-1 : ℚ) * (-1 : ℚ) ^ (2 ^ k - 1)) = 1 := by
    have hpow1 : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    rw [← pow_succ', ← pow_add, show 2 ^ k + (2 ^ k - 1 + 1) = 2 * 2 ^ k by omega, pow_mul]
    norm_num
  calc (-1 : ℚ) ^ 2 ^ k * ((-1 * (2 ^ k : ℚ)) * ((-1) ^ (2 ^ k - 1) * 2 ^ (2 ^ k - 1)))
      = ((-1 : ℚ) ^ 2 ^ k * ((-1) * (-1) ^ (2 ^ k - 1))) *
          ((2 ^ k : ℚ) * 2 ^ (2 ^ k - 1)) := by ring
    _ = (2 ^ k : ℚ) * 2 ^ (2 ^ k - 1) := by rw [hsign, one_mul]

private lemma det_eq_one_of_diag_one_row_or_col {V : Type*} [Fintype V] [DecidableEq V]
    (M : Matrix V V ℚ) (r : V) (hdiag : ∀ u, M u u = 1)
    (hoff : (∀ u v, u ≠ v → u ≠ r → M u v = 0) ∨ (∀ u v, u ≠ v → v ≠ r → M u v = 0)) :
    M.det = 1 := by
  rw [← Matrix.det_transpose, Matrix.det_apply', Finset.sum_eq_single (1 : Equiv.Perm V)]
  · simp [hdiag]
  · intro σ _ hσ1; suffices h0 : ∏ u : V, M u (σ u) = 0 by simp [h0]
    obtain ⟨u₀, hu₀⟩ : ∃ u₀ : V, σ u₀ ≠ u₀ := by
      by_contra h1; push Not at h1; exact hσ1 (Equiv.Perm.ext h1)
    rcases hoff with hrow | hcol
    · by_cases hur : u₀ = r
      · subst hur; exact Finset.prod_eq_zero (Finset.mem_univ (σ u₀))
          (hrow (σ u₀) _ (Ne.symm fun h ↦ hu₀ (σ.injective h)) hu₀)
      · exact Finset.prod_eq_zero (Finset.mem_univ u₀) (hrow u₀ _ hu₀.symm hur)
    · by_cases hσr : σ r = r
      · exact Finset.prod_eq_zero (Finset.mem_univ u₀) (hcol u₀ _ hu₀.symm
          fun h ↦ hu₀ (by rw [σ.injective (h.trans hσr.symm), hσr]))
      · exact Finset.prod_eq_zero (Finset.mem_univ r) (hcol r _ (Ne.symm hσr) hσr)
  · exact fun h ↦ False.elim (h (Finset.mem_univ _))

private lemma det_submatrix_deBruijnLap_zero (k : ℕ) :
    (2 ^ k : ℚ) * ((deBruijnLap k).submatrix
      (Subtype.val : {u : BitVec k // u ≠ 0#k} → BitVec k) Subtype.val).det =
      (2 : ℚ) ^ (2 ^ k - 1) := by
  let J : Matrix (BitVec k) (BitVec k) ℚ := Matrix.of fun _ _ ↦ 1
  let P₁ : Matrix (BitVec k) (BitVec k) ℚ :=
    Matrix.of fun u v ↦ if u = v then 1 else if u = 0#k then 1 else 0
  let P₂ : Matrix (BitVec k) (BitVec k) ℚ :=
    Matrix.of fun u v ↦ if u = v then 1 else if v = 0#k then -(1 / (2 ^ k : ℚ)) else 0
  let Q : Matrix (BitVec k) (BitVec k) ℚ :=
    Matrix.of fun u v ↦ if u = v then 1 else if v = 0#k then 1 else 0
  have hP₁ : P₁.det = 1 := det_eq_one_of_diag_one_row_or_col P₁ 0#k
    (fun u ↦ by simp [P₁]) (Or.inl fun u v huv hur ↦ by simp [P₁, huv, hur])
  have hP₂ : P₂.det = 1 := det_eq_one_of_diag_one_row_or_col P₂ 0#k
    (fun u ↦ by simp [P₂]) (Or.inr fun u v huv hvr ↦ by simp [P₂, huv, hvr])
  have hQ : Q.det = 1 := det_eq_one_of_diag_one_row_or_col Q 0#k
    (fun u ↦ by simp [Q]) (Or.inr fun u v huv hvr ↦ by simp [Q, huv, hvr])
  have h2k_ne : (2 ^ k : ℚ) ≠ 0 := by positivity
  have hM₁_zero (v : BitVec k) : (P₁ * (deBruijnLap k + J)) 0#k v = (2 ^ k : ℚ) := by
    rw [Matrix.mul_apply]; have hP (w : BitVec k) : P₁ 0#k w = 1 := by simp [P₁]
    simp_rw [hP, one_mul, Matrix.add_apply, deBruijnLap, Matrix.sub_apply, Matrix.smul_apply,
      Matrix.one_apply, smul_eq_mul, J, Matrix.of_apply, Finset.sum_add_distrib,
      Finset.sum_sub_distrib]
    have h1 : ∑ w : BitVec k, (2 : ℚ) * (if w = v then 1 else 0) = 2 := by simp
    have h3 : ∑ _w : BitVec k, (1 : ℚ) = (2 ^ k : ℚ) := by simp [card_bitVec]
    rw [h1, col_sum_deBruijnAdjMatrix k v, h3]; ring
  have hM₁_ne {u : BitVec k} (hu : u ≠ 0#k) (v : BitVec k) :
      (P₁ * (deBruijnLap k + J)) u v = deBruijnLap k u v + 1 := by
    rw [Matrix.mul_apply, Finset.sum_eq_single u]
    · simp [P₁, J]
    · intro w _ hwu; simp [P₁, hwu.symm, hu]
    · exact fun h ↦ False.elim (h (Finset.mem_univ _))
  have hM₂_zero (v : BitVec k) : (P₂ * (P₁ * (deBruijnLap k + J))) 0#k v = (2 ^ k : ℚ) := by
    rw [Matrix.mul_apply, Finset.sum_eq_single 0#k]
    · simp [P₂, hM₁_zero v]
    · intro w _ hw0; simp [P₂, hw0, hw0.symm]
    · exact fun h ↦ False.elim (h (Finset.mem_univ _))
  have hM₂_ne {u : BitVec k} (hu : u ≠ 0#k) (v : BitVec k) :
      (P₂ * (P₁ * (deBruijnLap k + J))) u v = deBruijnLap k u v := by
    rw [Matrix.mul_apply, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ 0#k)]
    have hrest : ∑ w ∈ Finset.univ.erase 0#k, P₂ u w * (P₁ * (deBruijnLap k + J)) w v =
        (P₁ * (deBruijnLap k + J)) u v := by
      rw [Finset.sum_eq_single u]
      · simp [P₂]
      · intro w hw hwu; simp [P₂, hwu.symm, (Finset.mem_erase.mp hw).1]
      · exact fun h ↦ False.elim (h (Finset.mem_erase.mpr ⟨hu, Finset.mem_univ _⟩))
    rw [hrest, hM₁_ne hu v, hM₁_zero v]; simp [P₂, hu]
  let M₃ := P₂ * (P₁ * (deBruijnLap k + J)) * Q
  have hM₃_00 : M₃ 0#k 0#k = (2 ^ k : ℚ) ^ 2 := by
    dsimp only [M₃]; rw [Matrix.mul_apply]; have hQ0 (w : BitVec k) : Q w 0#k = 1 := by simp [Q]
    simp_rw [hQ0, mul_one, hM₂_zero, Finset.sum_const, Finset.card_univ, card_bitVec, nsmul_eq_mul]
    push_cast; ring
  have hM₃_u0 {u : BitVec k} (hu : u ≠ 0#k) : M₃ u 0#k = 0 := by
    dsimp only [M₃]; rw [Matrix.mul_apply]; have hQ0 (w : BitVec k) : Q w 0#k = 1 := by simp [Q]
    simp_rw [hQ0, mul_one, hM₂_ne hu]
    simp [deBruijnLap, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply,
      row_sum_deBruijnAdjMatrix]
  have hM₃_sub (u v : {w : BitVec k // w ≠ 0#k}) : M₃ u.1 v.1 = deBruijnLap k u.1 v.1 := by
    dsimp only [M₃]; rw [Matrix.mul_apply, Finset.sum_eq_single v.1]
    · simp [Q, hM₂_ne u.2 v.1]
    · intro w _ hwv; simp [Q, hwv, v.2]
    · exact fun h ↦ False.elim (h (Finset.mem_univ _))
  have hdet_M₃ : M₃.det = (2 ^ k : ℚ) ^ 2 *
      ((deBruijnLap k).submatrix (Subtype.val : {u // u ≠ 0#k} → BitVec k) Subtype.val).det := by
    rw [Matrix.det_apply', ← Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun σ : Equiv.Perm (BitVec k) ↦ σ 0#k = 0#k)]
    have hzero : ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (BitVec k) ↦ σ 0#k ≠ 0#k),
        (Equiv.Perm.sign σ : ℚ) * ∏ i : BitVec k, M₃ (σ i) i = 0 := Finset.sum_eq_zero fun σ hσ ↦ by
      have h0 : ∏ i : BitVec k, M₃ (σ i) i = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ 0#k) (hM₃_u0 (Finset.mem_filter.mp hσ).2)
      rw [h0, mul_zero]
    rw [hzero, add_zero, Matrix.det_apply', Finset.mul_sum]
    have hex (e : Equiv.Perm {u : BitVec k // u ≠ 0#k}) {u : BitVec k} (hu : u ≠ 0#k) :
        (e.extendDomain (Equiv.refl {u : BitVec k // u ≠ 0#k})) u = (e ⟨u, hu⟩).1 :=
      Equiv.Perm.extendDomain_apply_subtype e (Equiv.refl _) hu
    refine (Finset.sum_bij (fun (τ : Equiv.Perm {u : BitVec k // u ≠ 0#k}) _ ↦
        τ.extendDomain (Equiv.refl {u : BitVec k // u ≠ 0#k}))
      (fun τ _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        simp [Equiv.Perm.extendDomain_apply_not_subtype]⟩)
      (fun τ₁ _ τ₂ _ h ↦ Equiv.Perm.ext fun ⟨u, hu⟩ ↦ Subtype.ext <| by
        have heq := Equiv.Perm.ext_iff.mp h u; rwa [hex τ₁ hu, hex τ₂ hu] at heq)
      (fun σ hσ ↦ ?_) (fun τ _ ↦ ?_)).symm
    · have hσr : σ 0#k = 0#k := (Finset.mem_filter.mp hσ).2
      have hinv (u : BitVec k) : σ u ≠ 0#k ↔ u ≠ 0#k :=
        ⟨fun h h0 ↦ h (h0 ▸ hσr), fun h h0 ↦ h (σ.injective (h0.trans hσr.symm))⟩
      refine ⟨σ.subtypePerm hinv, Finset.mem_univ _, Equiv.Perm.ext fun u ↦ ?_⟩
      by_cases hu : u ≠ 0#k
      · rw [hex (σ.subtypePerm hinv) hu]; rfl
      · rw [not_not.mp hu, Equiv.Perm.extendDomain_apply_not_subtype
          (p := fun x : BitVec k ↦ x ≠ 0#k) (σ.subtypePerm hinv) (Equiv.refl _) (not_not.mpr rfl),
          hσr]
    · rw [Equiv.Perm.sign_extendDomain, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ 0#k)]
      have h00 : M₃ ((τ.extendDomain (Equiv.refl _)) 0#k) 0#k = (2 ^ k : ℚ) ^ 2 := by
        simp [Equiv.Perm.extendDomain_apply_not_subtype, hM₃_00]
      have hprod_sub : ∏ u : {u : BitVec k // u ≠ 0#k},
            (deBruijnLap k).submatrix Subtype.val Subtype.val (τ u) u =
          ∏ i ∈ Finset.univ.erase 0#k, M₃ ((τ.extendDomain (Equiv.refl _)) i) i :=
        Finset.prod_bij (fun u _ ↦ u.1) (fun u _ ↦ Finset.mem_erase.mpr ⟨u.2, Finset.mem_univ _⟩)
          (fun _ _ _ _ h ↦ Subtype.ext h)
          (fun i hi ↦ ⟨⟨i, (Finset.mem_erase.mp hi).1⟩, Finset.mem_univ _, rfl⟩)
          fun u _ ↦ by rw [hex τ u.2]; exact (hM₃_sub (τ u) u).symm
      rw [h00, ← hprod_sub]; ring
  have hdet_eq : M₃.det = (deBruijnLap k + J).det := by
    simp only [M₃, Matrix.det_mul, hP₁, hP₂, hQ, mul_one, one_mul]
  have hdet_full := det_deBruijnLap_add_ones k
  rw [← hdet_eq, hdet_M₃, pow_two, mul_assoc] at hdet_full
  exact mul_left_cancel₀ h2k_ne hdet_full

private inductive ArborescenceReach {k : ℕ} (c : {u : BitVec k // u ≠ 0#k} → Bool) :
    {u : BitVec k // u ≠ 0#k} → Prop
  | root (u) (h : stepBitVec u.1 (c u) = 0#k) : ArborescenceReach c u
  | step (u) (hne : stepBitVec u.1 (c u) ≠ 0#k)
      (ih : ArborescenceReach c ⟨stepBitVec u.1 (c u), hne⟩) : ArborescenceReach c u

private def IsDeBruijnArborescence (k : ℕ) (c : {u : BitVec k // u ≠ 0#k} → Bool) : Prop :=
  ∀ u, ArborescenceReach c u

private noncomputable instance instDecidableIsDeBruijnArborescence (k : ℕ) :
    DecidablePred (IsDeBruijnArborescence k) := fun _ ↦ Classical.propDecidable _

private lemma arbStep_ne_self_of_reach {k : ℕ} {c : {u : BitVec k // u ≠ 0#k} → Bool}
    (hc : IsDeBruijnArborescence k c) (u : {u : BitVec k // u ≠ 0#k}) :
    stepBitVec u.1 (c u) ≠ u.1 := by
  by_contra heq
  have hfalse : ∀ v, ArborescenceReach c v → v ≠ u := fun v hv ↦ by
    induction hv with
    | root v h0 => intro hvu; subst hvu; exact v.2 (heq.symm.trans h0)
    | step v hne _ ih => intro hvu; subst hvu; exact ih (Subtype.ext heq)
  exact hfalse u (hc u) rfl

private lemma formPerm_sign_eq {α : Type*} [Fintype α] [DecidableEq α] :
    ∀ (l : List α), l.Nodup → 1 ≤ l.length →
      (Equiv.Perm.sign l.formPerm : ℚ) = (-1 : ℚ) ^ (l.length - 1)
  | [], _, h => by simp at h
  | [_], _, _ => by simp
  | a :: b :: t, hnd, _ => by
    have hnd' : (b :: t).Nodup := (List.nodup_cons.mp hnd).2
    have hne : a ≠ b := fun hab ↦ (List.nodup_cons.mp hnd).1 (hab ▸ List.mem_cons_self)
    have hrec := formPerm_sign_eq (b :: t) hnd' (by simp)
    have hfp : (a :: b :: t).formPerm = Equiv.swap a b * (b :: t).formPerm := by simp
    rw [hfp, map_mul, Units.val_mul, Equiv.Perm.sign_swap hne]; simp [hrec, pow_succ']

private lemma exists_cycle_of_not_arborescence {k : ℕ} {c : {u : BitVec k // u ≠ 0#k} → Bool}
    (hnc : ¬ IsDeBruijnArborescence k c) :
    ∃ l : List {u : BitVec k // u ≠ 0#k}, l.Nodup ∧ 1 ≤ l.length ∧
      ∀ i : Fin l.length,
        stepBitVec (l[i.1]'i.2).1 (c (l[i.1]'i.2)) =
          (l[(i.1 + 1) % l.length]'(Nat.mod_lt _ (Fin.pos i))).1 := by
  classical
  let V' := {u : BitVec k // u ≠ 0#k}
  obtain ⟨u₀, hu₀⟩ : ∃ u : V', ¬ ArborescenceReach c u := by
    by_contra hall; push Not at hall; exact hnc hall
  let stepF : {u : V' // ¬ ArborescenceReach c u} → {u : V' // ¬ ArborescenceReach c u} :=
    fun ⟨u, hu⟩ ↦
      have hne : stepBitVec u.1 (c u) ≠ 0#k := fun h0 ↦ hu (ArborescenceReach.root u h0)
      ⟨⟨stepBitVec u.1 (c u), hne⟩, fun hr ↦ hu (ArborescenceReach.step u hne hr)⟩
  let seq : ℕ → V' := fun n ↦ ((stepF^[n]) ⟨u₀, hu₀⟩).1
  have hstep_seq (n : ℕ) : stepBitVec (seq n).1 (c (seq n)) = (seq (n + 1)).1 := by
    simp [seq, Function.iterate_succ_apply', stepF]
  obtain ⟨a, b, hab_lt, heq⟩ : ∃ a b : ℕ, a < b ∧ seq a = seq b := by
    by_contra hinj
    exact not_injective_infinite_finite seq fun i j hij ↦ by
      rcases lt_trichotomy i j with hlt | rfl | hgt
      · exact False.elim (hinj ⟨i, j, hlt, hij⟩)
      · rfl
      · exact False.elim (hinj ⟨j, i, hgt, hij.symm⟩)
  have hex_per : ∃ m : ℕ, 1 ≤ m ∧ seq (a + m) = seq a := ⟨b - a, by omega, by
    rw [Nat.add_sub_cancel' hab_lt.le]; exact heq.symm⟩
  let m := Nat.find hex_per
  have hm : 1 ≤ m ∧ seq (a + m) = seq a := Nat.find_spec hex_per
  have hmin : ∀ d < m, ¬ (1 ≤ d ∧ seq (a + d) = seq a) := fun d hd ↦ Nat.find_min hex_per hd
  let l : List V' := List.ofFn fun i : Fin m ↦ seq (a + i.1)
  have hlen : l.length = m := List.length_ofFn
  have hnodup : l.Nodup := List.nodup_ofFn.mpr fun i j helem ↦ by
    by_contra hij
    wlog hlt : i.1 < j.1 generalizing i j
    · exact this j i helem.symm (Ne.symm hij)
        (Nat.lt_of_le_of_ne (not_lt.mp hlt) fun h ↦ hij (Fin.ext h.symm))
    have hdiff : ∀ t : ℕ, seq (a + (j.1 + t)) = seq (a + (i.1 + t)) := fun t ↦ by
      induction t with
      | zero => exact helem.symm
      | succ t ih =>
        have hr := congrArg (fun v : V' ↦ stepBitVec v.1 (c v)) ih
        rw [hstep_seq, hstep_seq] at hr
        rw [show a + (j.1 + (t + 1)) = a + (j.1 + t) + 1 by omega,
          show a + (i.1 + (t + 1)) = a + (i.1 + t) + 1 by omega]
        exact Subtype.ext hr
    have hper : seq (a + (m - (j.1 - i.1))) = seq a := by
      have h1 := hdiff (m - j.1)
      rw [show j.1 + (m - j.1) = m by omega, hm.2,
        show i.1 + (m - j.1) = m - (j.1 - i.1) by omega] at h1; exact h1.symm
    exact hmin (m - (j.1 - i.1)) (by omega) ⟨by omega, hper⟩
  refine ⟨l, hnodup, by rw [hlen]; exact hm.1, fun i ↦ ?_⟩
  set idx := i.1; have hi : idx < m := hlen ▸ i.2
  simp only [l, List.getElem_ofFn, hstep_seq]
  by_cases hlast : idx + 1 < m
  · have hmod : (idx + 1) % l.length = idx + 1 := Nat.mod_eq_of_lt (by rw [hlen]; exact hlast)
    rw [hmod]; congr 2
  · have heq_last : idx + 1 = m := by omega
    have hmod : (idx + 1) % l.length = 0 := by rw [hlen, heq_last, Nat.mod_self]
    rw [hmod, show a + idx + 1 = a + m by omega, hm.2, Nat.add_zero]

private lemma det_submatrix_deBruijnLap_eq_card_arborescence (k : ℕ) :
    ((deBruijnLap k).submatrix (Subtype.val : {u : BitVec k // u ≠ 0#k} → BitVec k)
      Subtype.val).det =
      (Fintype.card {c : {u : BitVec k // u ≠ 0#k} → Bool // IsDeBruijnArborescence k c} : ℚ) := by
  classical
  let V' := {u : BitVec k // u ≠ 0#k}
  let M : Matrix V' V' ℚ := (deBruijnLap k).submatrix Subtype.val Subtype.val
  have hM (u v : V') : M u v = ∑ b : Bool,
      ((if u = v then (1 : ℚ) else 0) - if stepBitVec u.1 b = v.1 then 1 else 0) := by
    simp only [M, Matrix.submatrix_apply, deBruijnLap, Matrix.sub_apply, Matrix.smul_apply,
      Matrix.one_apply, smul_eq_mul, deBruijnAdjMatrix_apply_eq_sum_bool, Finset.sum_sub_distrib,
      Finset.sum_const]
    by_cases huv : u = v <;> simp [huv, ← Subtype.ext_iff]
  rw [← Matrix.det_transpose M, Matrix.det_apply']
  simp_rw [Matrix.transpose_apply, hM, Fintype.prod_sum, Finset.mul_sum]; rw [Finset.sum_comm]
  have hpart (c : V' → Bool) :
      (∑ σ : Equiv.Perm V', (Equiv.Perm.sign σ : ℚ) *
        ∏ u : V', ((if u = σ u then (1 : ℚ) else 0) -
          if stepBitVec u.1 (c u) = (σ u).1 then 1 else 0)) =
        if IsDeBruijnArborescence k c then (1 : ℚ) else 0 := by
    let w (u v : V') : ℚ :=
      (if u = v then (1 : ℚ) else 0) - if stepBitVec u.1 (c u) = v.1 then 1 else 0
    change (∑ σ : Equiv.Perm V', (Equiv.Perm.sign σ : ℚ) * ∏ u : V', w u (σ u)) = _
    by_cases hc : IsDeBruijnArborescence k c
    · simp only [hc, ↓reduceIte]; rw [Finset.sum_eq_single (1 : Equiv.Perm V')]
      · simp only [Equiv.Perm.sign_one, Units.val_one, Int.cast_one, Equiv.Perm.one_apply, one_mul]
        exact Finset.prod_eq_one fun u _ ↦ by simp [w, arbStep_ne_self_of_reach hc u]
      · intro σ _ hσ1; by_contra hnz
        have hnz' : ∏ u : V', w u (σ u) ≠ 0 := fun h0 ↦ hnz (by simp [h0])
        have hstep : ∀ u : V', σ u ≠ u → stepBitVec u.1 (c u) = (σ u).1 := fun u hu ↦ by
          have hw := Finset.prod_ne_zero_iff.mp hnz' u (Finset.mem_univ u)
          dsimp only [w] at hw; have hne : u ≠ σ u := hu.symm
          simp only [hne, ↓reduceIte, zero_sub] at hw
          split_ifs at hw with h2
          · exact h2
          · norm_num at hw
        obtain ⟨u₀, hu₀⟩ : ∃ u₀ : V', σ u₀ ≠ u₀ := by
          by_contra h1; push Not at h1; exact hσ1 (Equiv.Perm.ext h1)
        have hmov : ∀ v : V', (∃ n : ℕ, (σ ^ n) u₀ = v) → σ v ≠ v := by
          rintro v ⟨n, rfl⟩ heq; exact hu₀ ((σ ^ n).injective (by
            simpa only [← Equiv.Perm.mul_apply, ← pow_succ, pow_succ'] using heq))
        have hbad : ∀ v : V', ArborescenceReach c v → ¬ ∃ n : ℕ, (σ ^ n) u₀ = v := fun v hv ↦ by
          induction hv with
          | root v h0 =>
            rintro ⟨n, rfl⟩
            exact (σ ((σ ^ n) u₀)).2 ((hstep _ (hmov _ ⟨n, rfl⟩)).symm.trans h0)
          | step v hne _ ih =>
            rintro ⟨n, hn⟩
            have hs : ⟨stepBitVec v.1 (c v), hne⟩ = σ v := Subtype.ext (hstep v (hmov v ⟨n, hn⟩))
            rw [hs] at ih; exact ih ⟨n + 1, by simp [pow_succ', hn]⟩
        exact hbad u₀ (hc u₀) ⟨0, rfl⟩
      · exact fun h ↦ False.elim (h (Finset.mem_univ _))
    · simp only [hc, ↓reduceIte]
      obtain ⟨l, hnd, hlen, hcyc⟩ := exists_cycle_of_not_arborescence hc
      rcases Nat.eq_or_lt_of_le hlen with hl1 | hl2
      · obtain ⟨p, rfl⟩ := List.length_eq_one_iff.mp hl1.symm
        have hp_fix : stepBitVec p.1 (c p) = p.1 := by simpa using hcyc ⟨0, by simp⟩
        exact Finset.sum_eq_zero fun σ _ ↦ by
          have hw0 : w p (σ p) = 0 := by
            dsimp only [w]; rw [hp_fix]; by_cases hσp : p = σ p
            · rw [← hσp]; simp
            · have hne : p.1 ≠ (σ p).1 := fun h ↦ hσp (Subtype.ext h); simp [hσp, hne]
          rw [(Finset.prod_eq_zero (Finset.mem_univ p) hw0 : ∏ u : V', w u (σ u) = 0), mul_zero]
      · let γ : Equiv.Perm V' := l.formPerm
        have hγ_mem (x : V') (hx : x ∈ l) :
            γ x ∈ l ∧ γ x ≠ x ∧ stepBitVec x.1 (c x) = (γ x).1 := by
          obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
          have happly : γ l[i] = l[(i + 1) % l.length]'(Nat.mod_lt _ (by omega)) :=
            List.formPerm_apply_getElem l hnd i hi
          refine ⟨happly ▸ List.getElem_mem _, fun heq ↦ ?_, ?_⟩
          · rw [happly] at heq; have hidx := (List.Nodup.getElem_inj_iff hnd).mp heq
            by_cases h1 : i + 1 < l.length
            · rw [Nat.mod_eq_of_lt h1] at hidx; omega
            · rw [show i + 1 = l.length by omega, Nat.mod_self] at hidx; omega
          · rw [happly]; exact hcyc ⟨i, hi⟩
        let toggle (σ : Equiv.Perm V') : Equiv.Perm V' :=
          if ∀ x ∈ l, σ x = x then γ * σ else if ∀ x ∈ l, σ x = γ x then γ⁻¹ * σ else σ
        have htoggle_fix {σ : Equiv.Perm V'} (h : ∀ x ∈ l, σ x = x) : toggle σ = γ * σ := by
          dsimp only [toggle]; split_ifs; rfl
        have htoggle_shift {σ : Equiv.Perm V'} (h1 : ¬ ∀ x ∈ l, σ x = x)
            (h2 : ∀ x ∈ l, σ x = γ x) : toggle σ = γ⁻¹ * σ := by
          dsimp only [toggle]; split_ifs; rfl
        have htoggle_else {σ : Equiv.Perm V'} (h1 : ¬ ∀ x ∈ l, σ x = x)
            (h2 : ¬ ∀ x ∈ l, σ x = γ x) : toggle σ = σ := by
          dsimp only [toggle]; split_ifs; rfl
        have htoggle_invol (σ : Equiv.Perm V') : toggle (toggle σ) = σ := by
          by_cases h1 : ∀ x ∈ l, σ x = x
          · have h2 : ¬ ∀ x ∈ l, (γ * σ) x = x := fun h ↦ by
              obtain ⟨x₀, hx₀⟩ := List.exists_mem_of_length_pos (by omega : 0 < l.length)
              have := h x₀ hx₀; rw [Equiv.Perm.mul_apply, h1 x₀ hx₀] at this
              exact (hγ_mem x₀ hx₀).2.1 this
            have h3 : ∀ x ∈ l, (γ * σ) x = γ x := fun x hx ↦ by rw [Equiv.Perm.mul_apply, h1 x hx]
            rw [htoggle_fix h1, htoggle_shift h2 h3, ← mul_assoc, inv_mul_cancel, one_mul]
          · by_cases h2 : ∀ x ∈ l, σ x = γ x
            · have h3 : ∀ x ∈ l, (γ⁻¹ * σ) x = x := fun x hx ↦ by
                rw [Equiv.Perm.mul_apply, h2 x hx]; exact γ.symm_apply_apply x
              rw [htoggle_shift h1 h2, htoggle_fix h3, ← mul_assoc, mul_inv_cancel, one_mul]
            · rw [htoggle_else h1 h2, htoggle_else h1 h2]
        let term (σ : Equiv.Perm V') : ℚ := (Equiv.Perm.sign σ : ℚ) * ∏ u : V', w u (σ u)
        have hneg_case1 {σ : Equiv.Perm V'} (h1 : ∀ x ∈ l, σ x = x) :
            term (γ * σ) = -term σ := by
          have hsign : (Equiv.Perm.sign (γ * σ) : ℚ) =
              (-1 : ℚ) ^ (l.length - 1) * (Equiv.Perm.sign σ : ℚ) := by
            rw [map_mul, Units.val_mul, Int.cast_mul, formPerm_sign_eq l hnd hlen]
          have hprod_eq : ∏ u : V', w u ((γ * σ) u) =
              (-1 : ℚ) ^ l.length * ∏ u : V', w u (σ u) := by
            rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (· ∈ l),
              ← Finset.prod_filter_mul_prod_filter_not Finset.univ (· ∈ l)]
            have hout : ∏ u ∈ Finset.univ.filter (· ∉ l), w u ((γ * σ) u) =
                ∏ u ∈ Finset.univ.filter (· ∉ l), w u (σ u) :=
              Finset.prod_congr rfl fun u hu ↦ by
                have hu_not : u ∉ l := (Finset.mem_filter.mp hu).2
                have hσu_not : σ u ∉ l := fun hmem ↦
                  hu_not ((σ.injective (h1 (σ u) hmem)) ▸ hmem)
                rw [Equiv.Perm.mul_apply, List.formPerm_apply_of_notMem hσu_not]
            have hin : ∏ u ∈ Finset.univ.filter (· ∈ l), w u ((γ * σ) u) =
                (-1 : ℚ) ^ l.length * ∏ u ∈ Finset.univ.filter (· ∈ l), w u (σ u) := by
              have hfl : (Finset.univ.filter (· ∈ l)).card = l.length := by
                rw [show Finset.univ.filter (· ∈ l) = l.toFinset by ext x; simp,
                  List.toFinset_card_of_nodup hnd]
              have hterm_in : ∀ u ∈ Finset.univ.filter (· ∈ l),
                  w u ((γ * σ) u) = (-1 : ℚ) * w u (σ u) := fun u hu ↦ by
                have hul := (Finset.mem_filter.mp hu).2; have hgu := hγ_mem u hul
                rw [Equiv.Perm.mul_apply, h1 u hul]
                have hne1 : u ≠ γ u := hgu.2.1.symm
                have hne2 : (γ u).1 ≠ u.1 := fun h ↦ hgu.2.1 (Subtype.ext h)
                simp [w, hne1, hgu.2.2, hne2]
              rw [Finset.prod_congr rfl hterm_in, Finset.prod_mul_distrib, Finset.prod_const, hfl]
            rw [hin, hout]; ring
          have hodd : (-1 : ℚ) ^ (l.length - 1) * (-1 : ℚ) ^ l.length = -1 := by
            rw [← pow_add, show l.length - 1 + l.length = 2 * (l.length - 1) + 1 by omega,
              pow_add, pow_mul]; norm_num
          dsimp only [term]; rw [hsign, hprod_eq]
          calc ((-1 : ℚ) ^ (l.length - 1) * (Equiv.Perm.sign σ : ℚ)) *
                ((-1 : ℚ) ^ l.length * ∏ u : V', w u (σ u))
              = ((-1 : ℚ) ^ (l.length - 1) * (-1 : ℚ) ^ l.length) *
                  ((Equiv.Perm.sign σ : ℚ) * ∏ u : V', w u (σ u)) := by ring
            _ = -((Equiv.Perm.sign σ : ℚ) * ∏ u : V', w u (σ u)) := by rw [hodd, neg_one_mul]
        have htoggle_neg (σ : Equiv.Perm V') : term (toggle σ) = -term σ := by
          by_cases h1 : ∀ x ∈ l, σ x = x
          · rw [htoggle_fix h1]; exact hneg_case1 h1
          · by_cases h2 : ∀ x ∈ l, σ x = γ x
            · have hfix : ∀ x ∈ l, (γ⁻¹ * σ) x = x := fun x hx ↦ by
                rw [Equiv.Perm.mul_apply, h2 x hx]; exact γ.symm_apply_apply x
              rw [htoggle_shift h1 h2]
              have h1' := hneg_case1 hfix; rw [show γ * (γ⁻¹ * σ) = σ by simp] at h1'; linarith
            · have hzero_σ : ∏ u : V', w u (σ u) = 0 := by
                by_contra hnz
                have hchoice : ∀ x ∈ l, σ x = x ∨ σ x = γ x := fun x hx ↦ by
                  have hw := Finset.prod_ne_zero_iff.mp hnz x (Finset.mem_univ x)
                  by_cases heq : σ x = x
                  · exact Or.inl heq
                  · right; dsimp only [w] at hw; have hne : x ≠ σ x := Ne.symm heq
                    simp only [hne, ↓reduceIte, zero_sub] at hw
                    split_ifs at hw with h2'
                    · exact Subtype.ext (h2'.symm.trans (hγ_mem x hx).2.2)
                    · norm_num at hw
                obtain ⟨x₀, hx₀, hx₀_ne⟩ : ∃ x ∈ l, σ x ≠ x := by
                  by_contra hall; push Not at hall; exact h1 hall
                have hx₀_γ : σ x₀ = γ x₀ := (hchoice x₀ hx₀).resolve_left hx₀_ne
                have hstep_γ : ∀ x ∈ l, σ x = γ x → σ (γ x) = γ (γ x) := fun x hx hσx ↦ by
                  rcases hchoice (γ x) (hγ_mem x hx).1 with hfix | hok
                  · exact False.elim ((hγ_mem x hx).2.1 (σ.injective (hfix.trans hσx.symm)))
                  · exact hok
                have ht_mem : ∀ s : ℕ, (γ ^ s) x₀ ∈ l := fun s ↦ by
                  induction s with | zero => simpa using hx₀ | succ s ihs =>
                    simpa [pow_succ'] using (hγ_mem _ ihs).1
                have hall_γ : ∀ t : ℕ, σ ((γ ^ t) x₀) = γ ((γ ^ t) x₀) := fun t ↦ by
                  induction t with | zero => simpa using hx₀_γ | succ t ih =>
                    simpa [pow_succ'] using hstep_γ _ (ht_mem t) ih
                have hreach : ∀ y ∈ l, ∃ t : ℕ, (γ ^ t) x₀ = y := fun y hy ↦ by
                  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx₀
                  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hy
                  have hpow (t : ℕ) :
                      (γ ^ t) l[i] = l[(i + t) % l.length]'(Nat.mod_lt _ (by omega)) := by
                    induction t with | zero => simp [Nat.mod_eq_of_lt hi] | succ t iht =>
                      rw [pow_succ', Equiv.Perm.mul_apply, iht,
                        List.formPerm_apply_getElem l hnd _ (Nat.mod_lt _ (by omega))]
                      congr 1; simp [Nat.mod_add_mod, add_assoc]
                  refine ⟨(j + l.length - i) % l.length, ?_⟩
                  rw [hpow]; congr 1
                  rw [Nat.add_mod_mod, show i + (j + l.length - i) = j + l.length by omega,
                    Nat.add_mod_right, Nat.mod_eq_of_lt hj]
                exact h2 fun y hy ↦ by obtain ⟨t, rfl⟩ := hreach y hy; exact hall_γ t
              have ht0 : term σ = 0 := by simp [term, hzero_σ]
              rw [htoggle_else h1 h2, ht0, neg_zero]
        have hsum2 : (2 : ℚ) * ∑ σ : Equiv.Perm V', term σ = 0 := by
          have hrev := Fintype.sum_bijective toggle (Function.Involutive.bijective htoggle_invol)
            term (fun σ ↦ -term σ) fun σ ↦ by
              calc term σ = term (toggle (toggle σ)) := congrArg term (htoggle_invol σ).symm
                _ = -term (toggle σ) := htoggle_neg _
          rw [Finset.sum_neg_distrib] at hrev; linarith
        linarith
  simp_rw [hpart]
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one, Fintype.card_subtype]

private lemma card_isDeBruijnArborescence (k : ℕ) :
    Fintype.card {c : {u : BitVec k // u ≠ 0#k} → Bool // IsDeBruijnArborescence k c} =
      2 ^ (2 ^ k - (k + 1)) := by
  have h1 := det_submatrix_deBruijnLap_zero k
  rw [det_submatrix_deBruijnLap_eq_card_arborescence] at h1
  have hnat : 2 ^ k * Fintype.card
      {c : {u : BitVec k // u ≠ 0#k} → Bool // IsDeBruijnArborescence k c} = 2 ^ (2 ^ k - 1) := by
    exact_mod_cast h1
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simpa using hnat
  · have hle : k ≤ 2 ^ k - 1 := Nat.le_sub_one_of_lt Nat.lt_two_pow_self
    have hmul : 2 ^ k * 2 ^ (2 ^ k - (k + 1)) = 2 ^ (2 ^ k - 1) := by
      rw [← pow_add, show k + (2 ^ k - (k + 1)) = 2 ^ k - 1 by omega]
    exact Nat.eq_of_mul_eq_mul_left (by positivity) (hnat.trans hmul.symm)

private def deBruijnNextEdge (k : ℕ) (c : {u : BitVec k // u ≠ 0#k} → Bool)
    (vis : Finset (BitVec (k + 1))) (cur : BitVec (k + 1)) : BitVec (k + 1) :=
  let v := cur.setWidth k
  if hv : v = 0#k then
    if (0#k).concat false ∈ vis then (0#k).concat true else (0#k).concat false
  else
    if v.concat (!(c ⟨v, hv⟩)) ∈ vis then v.concat (c ⟨v, hv⟩) else v.concat (!(c ⟨v, hv⟩))

private lemma deBruijnNextEdge_src (k : ℕ) (c : {u : BitVec k // u ≠ 0#k} → Bool)
    (vis : Finset (BitVec (k + 1))) (cur : BitVec (k + 1)) :
    ((deBruijnNextEdge k c vis cur) >>> 1).setWidth k = cur.setWidth k := by
  dsimp only [deBruijnNextEdge]; split_ifs with hv _ _ <;> simp only [concat_src, hv]

private def deBruijnTourState (k : ℕ) (c : {u : BitVec k // u ≠ 0#k} → Bool) :
    ℕ → Finset (BitVec (k + 1)) × BitVec (k + 1)
  | 0 => (∅, 0#(k + 1))
  | t + 1 => let p := deBruijnTourState k c t; let vis' := insert p.2 p.1
      (vis', deBruijnNextEdge k c vis' p.2)

private lemma deBruijnTourState_succ_snd (k : ℕ) (c : {u : BitVec k // u ≠ 0#k} → Bool) (t : ℕ) :
    (deBruijnTourState k c (t + 1)).2 =
      deBruijnNextEdge k c (deBruijnTourState k c (t + 1)).1 (deBruijnTourState k c t).2 := rfl

private lemma deBruijnTourState_fst (k : ℕ) (c : {u : BitVec k // u ≠ 0#k} → Bool) (t : ℕ) :
    (deBruijnTourState k c t).1 = (Finset.range t).image fun i ↦ (deBruijnTourState k c i).2 := by
  induction t with | zero => simp [deBruijnTourState] | succ t ih =>
    simp [deBruijnTourState, Finset.range_add_one, ih]

private lemma zero_concat_false (k : ℕ) : (0#k).concat false = 0#(k + 1) :=
  BitVec.eq_of_toNat_eq (by simp)

private lemma deBruijnTour_flow (k : ℕ) (c : {u : BitVec k // u ≠ 0#k} → Bool) (T : ℕ)
    (hT : 0 < T) (w : BitVec k) :
    (((Finset.range T).filter fun i ↦ (deBruijnTourState k c i).2.setWidth k = w).erase
      (T - 1)).card =
      (((Finset.range T).filter fun i ↦
        ((deBruijnTourState k c i).2 >>> 1).setWidth k = w).erase 0).card := by
  refine Finset.card_bij (fun i _ ↦ i + 1) (fun i hi ↦ ?_) (fun _ _ _ _ h ↦ by omega)
    (fun j hj ↦ ?_)
  · rcases Finset.mem_erase.mp hi with ⟨hine, hi'⟩
    have hif := Finset.mem_filter.mp hi'; have hir := Finset.mem_range.mp hif.1
    refine Finset.mem_erase.mpr ⟨by omega, Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (by omega), ?_⟩⟩
    rw [deBruijnTourState_succ_snd, deBruijnNextEdge_src]; exact hif.2
  · rcases Finset.mem_erase.mp hj with ⟨hjne, hj'⟩
    have hjf := Finset.mem_filter.mp hj'; have hjr := Finset.mem_range.mp hjf.1
    refine ⟨j - 1, Finset.mem_erase.mpr ⟨by omega, Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (by omega), ?_⟩⟩, by omega⟩
    have hss := deBruijnTourState_succ_snd k c (j - 1)
    rw [show j - 1 + 1 = j by omega] at hss
    have hsrc := deBruijnNextEdge_src k c (deBruijnTourState k c j).1
      (deBruijnTourState k c (j - 1)).2
    rw [← hss] at hsrc; rw [← hsrc]; exact hjf.2

private lemma deBruijnTour_distinct {k : ℕ} {c : {u : BitVec k // u ≠ 0#k} → Bool}
    (hc : IsDeBruijnArborescence k c) :
    ∀ t < 2 ^ (k + 1), (deBruijnTourState k c t).2 ∉ (deBruijnTourState k c t).1 := by
  classical
  let walk (i : ℕ) := (deBruijnTourState k c i).2
  by_contra hex; push Not at hex
  have hex' : ∃ t, t < 2 ^ (k + 1) ∧ walk t ∈ (deBruijnTourState k c t).1 := hex
  let T := Nat.find hex'
  have hT : T < 2 ^ (k + 1) ∧ walk T ∈ (deBruijnTourState k c T).1 := Nat.find_spec hex'
  have hTmin : ∀ i < T, walk i ∉ (deBruijnTourState k c i).1 := fun i hi hmem ↦
    Nat.find_min hex' hi ⟨hi.trans hT.1, hmem⟩
  have hTpos : 0 < T := by
    by_contra h0; have hTeq : T = 0 := by omega
    have := hT.2; simp [hTeq, deBruijnTourState] at this
  have hwalk_inj : Set.InjOn walk (Finset.range T : Set ℕ) := fun i hi j hj hij ↦ by
    rcases lt_trichotomy i j with hlt | rfl | hgt
    · exact False.elim (hTmin j (Finset.mem_range.mp hj) <| by
        rw [deBruijnTourState_fst, ← hij]
        exact Finset.mem_image_of_mem walk (Finset.mem_range.mpr hlt))
    · rfl
    · exact False.elim (hTmin i (Finset.mem_range.mp hi) <| by
        rw [deBruijnTourState_fst, hij]
        exact Finset.mem_image_of_mem walk (Finset.mem_range.mpr hgt))
  have hvisT : (deBruijnTourState k c T).1 = (Finset.range T).image walk :=
    deBruijnTourState_fst k c T
  let v := (walk (T - 1)).setWidth k
  have hboth_out_v : ∀ b : Bool, v.concat b ∈ (deBruijnTourState k c T).1 := fun b ↦ by
    have hstep : walk T = deBruijnNextEdge k c (deBruijnTourState k c T).1 (walk (T - 1)) := by
      have hss := deBruijnTourState_succ_snd k c (T - 1); rwa [show T - 1 + 1 = T by omega] at hss
    have hmemT := hT.2; rw [hstep] at hmemT; dsimp only [deBruijnNextEdge, v] at hmemT ⊢
    by_cases hv : (walk (T - 1)).setWidth k = 0#k
    · simp only [hv, ↓reduceDIte] at hmemT; split_ifs at hmemT with h0
      · cases b <;> [exact hv ▸ zero_concat_false k ▸ h0; exact hv ▸ hmemT]
      · exact False.elim (h0 hmemT)
    · simp only [hv, ↓reduceDIte] at hmemT; split_ifs at hmemT with h1
      · by_cases hb : b = !(c ⟨(walk (T - 1)).setWidth k, hv⟩)
        · subst hb; exact h1
        · have hbe : b = c ⟨(walk (T - 1)).setWidth k, hv⟩ := by
            cases b <;> cases hcv : c ⟨(walk (T - 1)).setWidth k, hv⟩ <;>
              first | rfl | exact (hb (by simp [hcv])).elim
          subst hbe; exact hmemT
      · exact False.elim (h1 hmemT)
  let inS (w : BitVec k) := (Finset.range T).filter fun i ↦ (walk i).setWidth k = w
  let outS (w : BitVec k) := (Finset.range T).filter fun i ↦ ((walk i) >>> 1).setWidth k = w
  have hin_img_sub (w : BitVec k) :
      (inS w).image walk ⊆ {BitVec.cons false w, BitVec.cons true w} := fun e he ↦ by
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp he
    rw [← filter_tgt_eq_pair k w]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      (Finset.mem_filter.mp hi).2⟩
  have hin_le_two (w : BitVec k) : (inS w).card ≤ 2 := by
    have hcard_img : ((inS w).image walk).card = (inS w).card :=
      Finset.card_image_of_injOn (fun i hi j hj ↦ hwalk_inj (Finset.mem_coe.mpr
        (Finset.mem_filter.mp hi).1) (Finset.mem_coe.mpr (Finset.mem_filter.mp hj).1))
    rw [← hcard_img]; exact (Finset.card_le_card (hin_img_sub w)).trans Finset.card_le_two
  have hout_eq_two (w : BitVec k) (h : ∀ b : Bool, w.concat b ∈ (deBruijnTourState k c T).1) :
      (outS w).card = 2 := by
    have hsub : {w.concat false, w.concat true} ⊆ (outS w).image walk := fun e he ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton] at he
      have hevis : e ∈ (deBruijnTourState k c T).1 := by rcases he with rfl | rfl <;> exact h _
      rw [hvisT] at hevis; obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hevis
      refine Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨hi, ?_⟩, rfl⟩
      rcases he with he | he <;> [rw [he]; rw [he]] <;> exact concat_src w _
    have himg : (outS w).image walk ⊆ {w.concat false, w.concat true} := fun e he ↦ by
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp he; rw [← filter_src_eq_pair k w]
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2⟩
    have hcard_img : ((outS w).image walk).card = (outS w).card :=
      Finset.card_image_of_injOn (fun i hi j hj ↦ hwalk_inj (Finset.mem_coe.mpr
        (Finset.mem_filter.mp hi).1) (Finset.mem_coe.mpr (Finset.mem_filter.mp hj).1))
    have h2 : 2 ≤ ((outS w).image walk).card := by
      rw [← Finset.card_pair (fun heq ↦ Bool.false_ne_true (concat_inj w heq))]
      exact Finset.card_le_card hsub
    have h2' : ((outS w).image walk).card ≤ 2 := (Finset.card_le_card himg).trans Finset.card_le_two
    omega
  have hwalk0_src : ((walk 0) >>> 1).setWidth k = 0#k := by
    change ((0#(k + 1)) >>> 1).setWidth k = 0#k; rw [← zero_concat_false k, concat_src]
  have hv0 : v = 0#k := by
    by_contra hvne; have hout_v := hout_eq_two v hboth_out_v
    have h0_not : 0 ∉ outS v := fun h ↦ hvne ((Finset.mem_filter.mp h).2.symm.trans hwalk0_src)
    have hT_mem : T - 1 ∈ inS v := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), rfl⟩
    have hf := deBruijnTour_flow k c T hTpos v
    rw [Finset.erase_eq_of_notMem h0_not, Finset.card_erase_of_mem hT_mem] at hf
    have hin_v := hin_le_two v; omega
  have hin_eq_out_ne {w : BitVec k} (hw : w ≠ 0#k) : (inS w).card = (outS w).card := by
    have h0_not : 0 ∉ outS w := fun h ↦ hw ((Finset.mem_filter.mp h).2.symm.trans hwalk0_src)
    have hT_not : T - 1 ∉ inS w := fun h ↦ hw ((Finset.mem_filter.mp h).2.symm.trans hv0)
    have hf := deBruijnTour_flow k c T hTpos w
    rwa [Finset.erase_eq_of_notMem h0_not, Finset.erase_eq_of_notMem hT_not] at hf
  have hin_full {w : BitVec k} (hcard : (inS w).card = 2) :
      ∀ e : BitVec (k + 1), e.setWidth k = w → e ∈ (deBruijnTourState k c T).1 := fun e he ↦ by
    have himg : (inS w).image walk = {BitVec.cons false w, BitVec.cons true w} := by
      refine Finset.eq_of_subset_of_card_le (hin_img_sub w) ?_
      rw [Finset.card_image_of_injOn (fun i hi j hj ↦ hwalk_inj (Finset.mem_coe.mpr
        (Finset.mem_filter.mp hi).1) (Finset.mem_coe.mpr (Finset.mem_filter.mp hj).1)), hcard]
      exact Finset.card_le_two
    have he' : e ∈ (inS w).image walk := by
      rw [himg, ← filter_tgt_eq_pair k w]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, he⟩
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp he'
    rw [hvisT]; exact Finset.mem_image_of_mem walk (Finset.mem_filter.mp hi).1
  have hin_zero : (inS 0#k).card = 2 := by
    have hout0 := hout_eq_two 0#k (hv0 ▸ hboth_out_v)
    have h0_mem : 0 ∈ outS 0#k := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hTpos, hwalk0_src⟩
    have hT_mem : T - 1 ∈ inS 0#k := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hv0⟩
    have hf := deBruijnTour_flow k c T hTpos 0#k
    rw [Finset.card_erase_of_mem h0_mem, Finset.card_erase_of_mem hT_mem] at hf; omega
  have hall_out_zero : ∀ b : Bool, (0#k).concat b ∈ (deBruijnTourState k c T).1 :=
    hv0 ▸ hboth_out_v
  have hvis_lt :
      (deBruijnTourState k c T).1.card < (Finset.univ : Finset (BitVec (k + 1))).card := by
    rw [hvisT, Finset.card_image_of_injOn hwalk_inj, Finset.card_range, Finset.card_univ,
      card_bitVec]; exact hT.1
  obtain ⟨eStar, _, heStar⟩ := Finset.exists_mem_notMem_of_card_lt_card hvis_lt
  have hsrcStar : (eStar >>> 1).setWidth k ≠ 0#k := fun h0 ↦ by
    have hpair : eStar ∈ ({(0#k).concat false, (0#k).concat true} : Finset (BitVec (k + 1))) := by
      rw [← filter_src_eq_pair]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hpair
    rcases hpair with h | h
    · exact heStar (h.symm ▸ hall_out_zero false)
    · exact heStar (h.symm ▸ hall_out_zero true)
  have hlast_not_vis : ∀ {u : {u : BitVec k // u ≠ 0#k}},
      (∃ b : Bool, u.1.concat b ∉ (deBruijnTourState k c T).1) →
        u.1.concat (c u) ∉ (deBruijnTourState k c T).1 := fun {u} ⟨b, hb⟩ hmem ↦ by
    rw [hvisT] at hmem; obtain ⟨i, hi, hi_eq⟩ := Finset.mem_image.mp hmem
    have hi_pos : 0 < i := by
      by_contra h0; have hieq : i = 0 := by omega
      subst hieq; exact u.2 ((hi_eq ▸ concat_src u.1 (c u)).symm.trans hwalk0_src)
    have hstep_i : walk i = deBruijnNextEdge k c (deBruijnTourState k c i).1 (walk (i - 1)) := by
      have hss := deBruijnTourState_succ_snd k c (i - 1); rwa [show i - 1 + 1 = i by omega] at hss
    have hsrc_i : (walk (i - 1)).setWidth k = u.1 := by
      have hsrc := deBruijnNextEdge_src k c (deBruijnTourState k c i).1 (walk (i - 1))
      rw [← hstep_i, hi_eq, concat_src] at hsrc; exact hsrc.symm
    have hvis_i : u.1.concat (!(c u)) ∈ (deBruijnTourState k c i).1 := by
      rw [hstep_i] at hi_eq; dsimp only [deBruijnNextEdge] at hi_eq
      have hne0 : (walk (i - 1)).setWidth k ≠ 0#k := hsrc_i ▸ u.2
      simp only [hne0, ↓reduceDIte] at hi_eq
      have hu_eq : (⟨(walk (i - 1)).setWidth k, hne0⟩ : {v : BitVec k // v ≠ 0#k}) = u :=
        Subtype.ext hsrc_i
      rw [hu_eq, hsrc_i] at hi_eq; split_ifs at hi_eq with hpre
      · exact hpre
      · have hcon := concat_inj u.1 hi_eq; cases hc_val : c u <;> simp [hc_val] at hcon
    have hsub_vis : (deBruijnTourState k c i).1 ⊆ (deBruijnTourState k c T).1 := by
      rw [deBruijnTourState_fst, hvisT]
      exact Finset.image_subset_image (Finset.range_mono (Nat.le_of_lt (Finset.mem_range.mp hi)))
    exact hb (by
      rcases eq_or_ne b (c u) with rfl | hb'
      · rw [hvisT, ← hi_eq]; exact Finset.mem_image_of_mem walk hi
      · have hbe : b = !(c u) := by
          cases b <;> cases hcu : c u <;> first | rfl | exact (hb' (by simp [hcu])).elim
        subst hbe; exact hsub_vis hvis_i)
  have hcontra : ∀ u : {u : BitVec k // u ≠ 0#k}, ArborescenceReach c u →
      (∃ b : Bool, u.1.concat b ∉ (deBruijnTourState k c T).1) → False := fun u hreach ↦ by
    induction hreach with
    | root u h0 => intro hexu; exact hlast_not_vis hexu (hin_full hin_zero _ h0)
    | step u hne _ ih =>
      intro hexu; have hnl := hlast_not_vis hexu
      let w : {w : BitVec k // w ≠ 0#k} := ⟨stepBitVec u.1 (c u), hne⟩
      have hin_lt : (inS w.1).card < 2 := by
        by_contra hge; have heq2 : (inS w.1).card = 2 := by have := hin_le_two w.1; omega
        exact hnl (hin_full heq2 _ rfl)
      have hout_lt : (outS w.1).card < 2 := by rwa [← hin_eq_out_ne w.2]
      have hnot_both : ¬ ∀ b : Bool, w.1.concat b ∈ (deBruijnTourState k c T).1 := fun hboth ↦ by
        have := hout_eq_two w.1 hboth; omega
      push Not at hnot_both; exact ih hnot_both
  obtain ⟨bStar, hbStar⟩ := concat_surj
    (show (eStar >>> 1).setWidth k = (eStar >>> 1).setWidth k from rfl)
  have hnot_star : (⟨(eStar >>> 1).setWidth k, hsrcStar⟩ : {u : BitVec k // u ≠ 0#k}).1.concat
      bStar ∉ (deBruijnTourState k c T).1 := by dsimp; rw [hbStar]; exact heStar
  exact hcontra ⟨(eStar >>> 1).setWidth k, hsrcStar⟩ (hc _) ⟨bStar, hnot_star⟩

private lemma deBruijnTour_injOn {k : ℕ} {c : {u : BitVec k // u ≠ 0#k} → Bool}
    (hc : IsDeBruijnArborescence k c) :
    Set.InjOn (fun i ↦ (deBruijnTourState k c i).2) (Finset.range (2 ^ (k + 1)) : Set ℕ) :=
  fun i hi j hj hij ↦ by
    change (deBruijnTourState k c i).2 = (deBruijnTourState k c j).2 at hij
    rcases lt_trichotomy i j with hlt | rfl | hgt
    · exact False.elim (deBruijnTour_distinct hc j (Finset.mem_range.mp hj) <| by
        rw [deBruijnTourState_fst, ← hij]
        exact Finset.mem_image_of_mem (fun t ↦ (deBruijnTourState k c t).2)
          (Finset.mem_range.mpr hlt))
    · rfl
    · exact False.elim (deBruijnTour_distinct hc i (Finset.mem_range.mp hi) <| by
        rw [deBruijnTourState_fst, hij]
        exact Finset.mem_image_of_mem (fun t ↦ (deBruijnTourState k c t).2)
          (Finset.mem_range.mpr hgt))

private lemma deBruijnWindow_msb_fn_eq (k : ℕ) (w : Fin (2 ^ (k + 1)) → BitVec (k + 1))
    (hw : ∀ i : Fin (2 ^ (k + 1)), (w i).setWidth k = (w (i + 1) >>> 1).setWidth k)
    (i : Fin (2 ^ (k + 1))) :
    deBruijnWindow (k + 1) (fun j ↦ (w j).msb) i = w i := by
  refine BitVec.eq_of_getMsbD_eq fun t ht ↦ ?_
  simp only [getMsbD_deBruijnWindow, ht, ↓reduceDIte]
  have hget (t : ℕ) (ht : t < k + 1) (j : Fin (2 ^ (k + 1))) :
      (w j).getMsbD t = (w ⟨(j.1 + t) % 2 ^ (k + 1), Nat.mod_lt _ (by positivity)⟩).msb := by
    induction t generalizing j with
    | zero =>
      simp only [BitVec.getMsbD_eq_getLsbD, Nat.zero_lt_succ, decide_true, Bool.true_and,
        Nat.sub_zero, Nat.add_zero, Nat.mod_eq_of_lt j.2, Fin.eta, Nat.add_sub_cancel]
      rw [BitVec.msb_eq_getLsbD_last]; rfl
    | succ t ih =>
      have hlt : k - 1 - t < k := by omega
      have hbit := congrArg (fun z : BitVec k ↦ z.getLsbD (k - 1 - t)) (hw j)
      simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight, hlt, decide_true,
        Bool.true_and] at hbit
      have hlhs : (w j).getMsbD (t + 1) = (w j).getLsbD (k - 1 - t) := by
        simp [BitVec.getMsbD_eq_getLsbD, ht]; congr 1; omega
      have hrhs : (w (j + 1)).getMsbD t = (w (j + 1)).getLsbD (1 + (k - 1 - t)) := by
        simp [BitVec.getMsbD_eq_getLsbD, show t < k + 1 by omega]; congr 1; omega
      rw [hlhs, hbit, ← hrhs, ih (Nat.lt_of_succ_lt ht) (j + 1)]
      refine congrArg (fun z : Fin (2 ^ (k + 1)) ↦ (w z).msb) (Fin.ext ?_)
      dsimp only; rw [Fin.val_add, show (1 : Fin (2 ^ (k + 1))).1 = 1 from
        Nat.mod_eq_of_lt (Nat.one_lt_two_pow k.succ_ne_zero), Nat.mod_add_mod]; congr 1; omega
  exact (hget t ht i).symm

private noncomputable def deBruijnTourSeq (k : ℕ)
    (c : {u : BitVec k // u ≠ 0#k} → Bool) : Fin (2 ^ (k + 1)) → Bool :=
  fun i ↦ (deBruijnTourState k c i.1).2.msb

private lemma deBruijnTour_wrap {k : ℕ} {c : {u : BitVec k // u ≠ 0#k} → Bool}
    (hc : IsDeBruijnArborescence k c) :
    ((deBruijnTourState k c (2 ^ (k + 1) - 1)).2).setWidth k = 0#k := by
  classical
  let walk (i : ℕ) := (deBruijnTourState k c i).2
  have hwalk_inj : Set.InjOn walk (Finset.range (2 ^ (k + 1)) : Set ℕ) := deBruijnTour_injOn hc
  have hsurj : ∀ e : BitVec (k + 1), ∃ i < 2 ^ (k + 1), walk i = e := fun e ↦ by
    have hcard : ((Finset.range (2 ^ (k + 1))).image walk).card =
        (Finset.univ : Finset (BitVec (k + 1))).card := by
      rw [Finset.card_image_of_injOn hwalk_inj, Finset.card_range, Finset.card_univ, card_bitVec]
    have heq : (Finset.range (2 ^ (k + 1))).image walk = Finset.univ :=
      Finset.eq_of_subset_of_card_le (Finset.subset_univ _) hcard.ge
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp (heq ▸ Finset.mem_univ e)
    exact ⟨i, Finset.mem_range.mp hi, rfl⟩
  let v := (walk (2 ^ (k + 1) - 1)).setWidth k
  by_contra hvne; let T := 2 ^ (k + 1)
  let inS := (Finset.range T).filter fun i ↦ (walk i).setWidth k = v
  let outS := (Finset.range T).filter fun i ↦ ((walk i) >>> 1).setWidth k = v
  have hcard_in : inS.card = 2 := by
    have himg : inS.image walk = {BitVec.cons false v, BitVec.cons true v} := by
      ext e; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_range, inS,
        ← filter_tgt_eq_pair k v, Finset.mem_univ, true_and]
      exact ⟨fun ⟨_i, ⟨_, he⟩, h⟩ ↦ h ▸ he,
        fun he ↦ by obtain ⟨i, hi, rfl⟩ := hsurj e; exact ⟨i, ⟨hi, he⟩, rfl⟩⟩
    rw [← Finset.card_image_of_injOn (fun i hi j hj ↦ hwalk_inj (Finset.mem_coe.mpr
      (Finset.mem_filter.mp hi).1) (Finset.mem_coe.mpr (Finset.mem_filter.mp hj).1)), himg]
    exact Finset.card_pair fun h ↦ Bool.false_ne_true (by simpa using congrArg BitVec.msb h)
  have hcard_out : outS.card = 2 := by
    have himg : outS.image walk = {v.concat false, v.concat true} := by
      ext e; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_range, outS,
        ← filter_src_eq_pair k v, Finset.mem_univ, true_and]
      exact ⟨fun ⟨_i, ⟨_, he⟩, h⟩ ↦ h ▸ he,
        fun he ↦ by obtain ⟨i, hi, rfl⟩ := hsurj e; exact ⟨i, ⟨hi, he⟩, rfl⟩⟩
    rw [← Finset.card_image_of_injOn (fun i hi j hj ↦ hwalk_inj (Finset.mem_coe.mpr
      (Finset.mem_filter.mp hi).1) (Finset.mem_coe.mpr (Finset.mem_filter.mp hj).1)), himg]
    exact Finset.card_pair fun h ↦ Bool.false_ne_true (concat_inj v h)
  have h0_not : 0 ∉ outS := fun h ↦ hvne <| by
    have h0' := (Finset.mem_filter.mp h).2
    have h0'' : ((walk 0) >>> 1).setWidth k = 0#k := by
      change ((0#(k + 1)) >>> 1).setWidth k = 0#k; rw [← zero_concat_false k, concat_src]
    exact h0'.symm.trans h0''
  have hTpos : 0 < T := by simp [T]
  have hT_mem : T - 1 ∈ inS := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), rfl⟩
  have hflow := deBruijnTour_flow k c T hTpos v
  rw [Finset.erase_eq_of_notMem h0_not, Finset.card_erase_of_mem hT_mem] at hflow
  change inS.card - 1 = outS.card at hflow; omega

private lemma deBruijnTourSeq_window {k : ℕ} {c : {u : BitVec k // u ≠ 0#k} → Bool}
    (hc : IsDeBruijnArborescence k c) :
    deBruijnWindow (k + 1) (deBruijnTourSeq k c) = fun i ↦ (deBruijnTourState k c i.1).2 :=
  funext (deBruijnWindow_msb_fn_eq k (fun i ↦ (deBruijnTourState k c i.1).2) fun i ↦ by
    by_cases hlast : i.1 + 1 < 2 ^ (k + 1)
    · rw [show (i + 1).1 = i.1 + 1 by simp [Fin.val_add, Nat.mod_eq_of_lt hlast]]
      exact (deBruijnNextEdge_src k c _ _).symm
    · have heq : i.1 + 1 = 2 ^ (k + 1) := by have := i.2; omega
      have h0 : (i + 1).1 = 0 := by simp [Fin.val_add, heq]
      rw [h0, show i.1 = 2 ^ (k + 1) - 1 by omega, deBruijnTour_wrap hc]
      change _ = ((0#(k + 1)) >>> 1).setWidth k; rw [← zero_concat_false k, concat_src])

private lemma isBinaryDeBruijnCycle_deBruijnTourSeq {k : ℕ} {c : {u : BitVec k // u ≠ 0#k} → Bool}
    (hc : IsDeBruijnArborescence k c) :
    IsBinaryDeBruijnCycle (k + 1) (deBruijnTourSeq k c) := by
  rw [isBinaryDeBruijnCycle_iff_injective, deBruijnTourSeq_window hc]
  intro i j hij
  exact Fin.ext (deBruijnTour_injOn hc (Finset.mem_range.mpr i.2) (Finset.mem_range.mpr j.2) hij)

private noncomputable def deBruijnRootedEquivArborescence (k : ℕ) :
    {s : Fin (2 ^ (k + 1)) → Bool //
        IsBinaryDeBruijnCycle (k + 1) s ∧ deBruijnWindow (k + 1) s 0 = 0#(k + 1)} ≃
      {c : {u : BitVec k // u ≠ 0#k} → Bool // IsDeBruijnArborescence k c} where
  toFun s :=
    let c : {u : BitVec k // u ≠ 0#k} → Bool := fun u ↦
      decide (((deBruijnWindowEquiv s.2.1).symm (u.1.concat false)).1 <
        ((deBruijnWindowEquiv s.2.1).symm (u.1.concat true)).1)
    ⟨c, fun u ↦ by
      let idx (w : {v : BitVec k // v ≠ 0#k}) (b : Bool) : Fin (2 ^ (k + 1)) :=
        (deBruijnWindowEquiv s.2.1).symm (w.1.concat b)
      let lastPos (w : {v : BitVec k // v ≠ 0#k}) : ℕ := (idx w (c w)).1
      have hbound : ∀ d : ℕ, ∀ w : {v : BitVec k // v ≠ 0#k},
          2 ^ (k + 1) - lastPos w ≤ d → ArborescenceReach c w := fun d ↦ by
        induction d with
        | zero => intro w hw; have hlt : lastPos w < 2 ^ (k + 1) := (idx w (c w)).2; omega
        | succ d ih =>
          intro w hw
          by_cases h0 : stepBitVec w.1 (c w) = 0#k
          · exact ArborescenceReach.root w h0
          · refine ArborescenceReach.step w h0 (ih ⟨stepBitVec w.1 (c w), h0⟩ ?_)
            let i₀ := idx w (c w)
            have hi₀_win : deBruijnWindow (k + 1) s.1 i₀ = w.1.concat (c w) :=
              (deBruijnWindowEquiv s.2.1).apply_symm_apply _
            have hshift := deBruijnWindow_shift_eq k s.1 i₀; rw [hi₀_win] at hshift
            have hne0 : i₀ + 1 ≠ 0 := fun hadd ↦ by
              have hshift' := hshift
              rw [hadd, s.2.2, ← zero_concat_false k, concat_src] at hshift'; exact h0 hshift'.symm
            have hnext_val : (i₀ + 1).1 = i₀.1 + 1 := by
              have hlt : i₀.1 + 1 < 2 ^ (k + 1) := by
                by_contra hge; have heq : i₀.1 + 1 = 2 ^ (k + 1) := by have := i₀.2; omega
                exact hne0 (Fin.ext (by simp [Fin.val_add, heq]))
              simp [Fin.val_add, Nat.mod_eq_of_lt hlt]
            let w' : {v : BitVec k // v ≠ 0#k} := ⟨stepBitVec w.1 (c w), h0⟩
            have hwin_next : w'.1.concat ((deBruijnWindow (k + 1) s.1 (i₀ + 1)).getLsbD 0) =
                deBruijnWindow (k + 1) s.1 (i₀ + 1) := by
              obtain ⟨b, hb⟩ := concat_surj hshift
              have hw' : w'.1 = (w.1.concat (c w)).setWidth k := rfl
              rw [hw', ← hb, BitVec.getLsbD_concat]; simp
            have hidx_next : idx w' ((deBruijnWindow (k + 1) s.1 (i₀ + 1)).getLsbD 0) = i₀ + 1 := by
              dsimp only [idx]; rw [Equiv.symm_apply_eq, deBruijnWindowEquiv_apply, hwin_next]
            have hle_last : (i₀ + 1).1 ≤ lastPos w' := by
              have hpos_eq : (i₀ + 1).1 =
                  (idx w' ((deBruijnWindow (k + 1) s.1 (i₀ + 1)).getLsbD 0)).1 :=
                congrArg Fin.val hidx_next.symm
              rw [hpos_eq]
              cases hb : (deBruijnWindow (k + 1) s.1 (i₀ + 1)).getLsbD 0 <;> cases hcw : c w'
              · dsimp only [lastPos]; rw [hcw]
              · dsimp only [lastPos]; rw [hcw]; dsimp only [c] at hcw
                rw [decide_eq_true_eq] at hcw; exact hcw.le
              · dsimp only [lastPos]; rw [hcw]; dsimp only [c] at hcw
                rw [decide_eq_false_iff_not, not_lt] at hcw; exact hcw
              · dsimp only [lastPos]; rw [hcw]
            have hlt_last : lastPos w < lastPos w' := by
              have hi0_eq : lastPos w = i₀.1 := rfl; rw [hnext_val] at hle_last; omega
            change 2 ^ (k + 1) - lastPos w' ≤ d; omega
      exact hbound (2 ^ (k + 1)) u (Nat.sub_le _ _)⟩
  invFun c := ⟨deBruijnTourSeq k c.1, isBinaryDeBruijnCycle_deBruijnTourSeq c.2,
    by rw [deBruijnTourSeq_window c.2]; rfl⟩
  left_inv s := Subtype.ext <| funext fun j ↦ by
    classical
    let c : {u : BitVec k // u ≠ 0#k} → Bool := fun u ↦
      decide (((deBruijnWindowEquiv s.2.1).symm (u.1.concat false)).1 <
        ((deBruijnWindowEquiv s.2.1).symm (u.1.concat true)).1)
    have hagree : ∀ (t : ℕ) (ht : t < 2 ^ (k + 1)),
        (deBruijnTourState k c t).2 = deBruijnWindow (k + 1) s.1 ⟨t, ht⟩ := by
      intro t; induction t using Nat.strong_induction_on with | ind t ih =>
        intro ht; rcases t with _ | t
        · exact s.2.2.symm
        · have ht0 : t < 2 ^ (k + 1) := Nat.lt_of_succ_lt ht
          let i₀ : Fin (2 ^ (k + 1)) := ⟨t, ht0⟩; let i₁ : Fin (2 ^ (k + 1)) := ⟨t + 1, ht⟩
          have iht : (deBruijnTourState k c t).2 = deBruijnWindow (k + 1) s.1 i₀ :=
            ih t (Nat.lt_succ_self t) ht0
          have hstep : (deBruijnTourState k c (t + 1)).2 =
              deBruijnNextEdge k c (insert (deBruijnWindow (k + 1) s.1 i₀)
                (deBruijnTourState k c t).1) (deBruijnWindow (k + 1) s.1 i₀) := by
            simp [deBruijnTourState, iht]
          have hvis_eq : insert (deBruijnWindow (k + 1) s.1 i₀) (deBruijnTourState k c t).1 =
              (Finset.range (t + 1)).image (fun r ↦ deBruijnWindow (k + 1) s.1
                ⟨r % 2 ^ (k + 1), Nat.mod_lt _ (by positivity)⟩) := by
            rw [deBruijnTourState_fst, Finset.range_add_one, Finset.image_insert]; congr 1
            · simp [i₀, Nat.mod_eq_of_lt ht0]
            · refine Finset.image_congr fun r hr ↦ ?_; have hr' := Finset.mem_range.mp hr
              rw [ih r (by omega) (by omega)]
              simp [Nat.mod_eq_of_lt (show r < 2 ^ (k + 1) by omega)]
          have hsrc_w : (deBruijnWindow (k + 1) s.1 i₁ >>> 1).setWidth k =
              (deBruijnWindow (k + 1) s.1 i₀).setWidth k := by
            have := deBruijnWindow_shift_eq k s.1 i₀
            rwa [show i₀ + 1 = i₁ from Fin.ext (by
              simp [i₀, i₁, Fin.val_add, Nat.mod_eq_of_lt ht])] at this
          obtain ⟨b₁, hb₁⟩ := concat_surj hsrc_w
          have hnot_mem : deBruijnWindow (k + 1) s.1 i₁ ∉
              insert (deBruijnWindow (k + 1) s.1 i₀) (deBruijnTourState k c t).1 := by
            rw [hvis_eq]; intro hmem; obtain ⟨r, hr, hr_eq⟩ := Finset.mem_image.mp hmem
            have hr' := Finset.mem_range.mp hr; have := congrArg Fin.val (s.2.1.1 hr_eq)
            simp [i₁, Nat.mod_eq_of_lt (show r < 2 ^ (k + 1) by omega)] at this; omega
          rw [hstep, ← hb₁]
          let v := (deBruijnWindow (k + 1) s.1 i₀).setWidth k
          dsimp only [deBruijnNextEdge]
          by_cases hv : v = 0#k
          · have hv' : (deBruijnWindow (k + 1) s.1 i₀).setWidth k = 0#k := hv
            simp only [hv', ↓reduceDIte]
            have h0mem : (0#k).concat false ∈
                insert (deBruijnWindow (k + 1) s.1 i₀) (deBruijnTourState k c t).1 := by
              rw [hvis_eq]
              refine Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (by positivity), ?_⟩
              simp [s.2.2]
            simp only [h0mem, ↓reduceIte]; cases b₁
            · rw [← hv] at h0mem; exact False.elim (hnot_mem (hb₁ ▸ h0mem))
            · rfl
          · have hv' : (deBruijnWindow (k + 1) s.1 i₀).setWidth k ≠ 0#k := hv
            simp only [hv', ↓reduceDIte]
            let w : {w : BitVec k // w ≠ 0#k} := ⟨v, hv⟩
            have hid_eq : (deBruijnWindowEquiv s.2.1).symm (w.1.concat b₁) = i₁ :=
              (Equiv.symm_apply_eq _).mpr (by rw [deBruijnWindowEquiv_apply, ← hb₁])
            have hw_eq : (⟨(deBruijnWindow (k + 1) s.1 i₀).setWidth k, hv'⟩ :
                {w : BitVec k // w ≠ 0#k}) = w := rfl
            have hv_eq : (deBruijnWindow (k + 1) s.1 i₀).setWidth k = w.1 := rfl
            rw [hw_eq, hv_eq]
            by_cases hb_flip : b₁ = !(c w)
            · have hmem_not : w.1.concat (!(c w)) ∉
                  insert (deBruijnWindow (k + 1) s.1 i₀) (deBruijnTourState k c t).1 := by
                rwa [← hb_flip, hb₁]
              simp only [hmem_not, ↓reduceIte, hb_flip]
            · have hbe : b₁ = c w := by
                cases b₁ <;> cases hcw : c w <;>
                  first | rfl | exact (hb_flip (by simp [hcw])).elim
              have hlt_idx :
                  ((deBruijnWindowEquiv s.2.1).symm (w.1.concat (!(c w)))).1 < t + 1 := by
                have hlt' : ((deBruijnWindowEquiv s.2.1).symm (w.1.concat (!(c w)))).1 <
                    ((deBruijnWindowEquiv s.2.1).symm (w.1.concat (c w))).1 := by
                  cases hcw : c w <;> dsimp [c] at hcw ⊢
                  · rw [decide_eq_false_iff_not, not_lt] at hcw
                    exact lt_of_le_of_ne hcw fun heq ↦ Bool.false_ne_true <|
                      (concat_inj w.1 ((Equiv.symm (deBruijnWindowEquiv s.2.1)).injective
                        (Fin.ext heq))).symm
                  · exact decide_eq_true_eq.mp hcw
                have hcw' : w.1.concat (c w) = w.1.concat b₁ := by rw [hbe]
                rw [hcw', hid_eq] at hlt'; exact hlt'
              have hmem_other : w.1.concat (!(c w)) ∈
                  insert (deBruijnWindow (k + 1) s.1 i₀) (deBruijnTourState k c t).1 := by
                rw [hvis_eq]; let r := (deBruijnWindowEquiv s.2.1).symm (w.1.concat (!(c w)))
                refine Finset.mem_image.mpr ⟨r.1, Finset.mem_range.mpr hlt_idx, ?_⟩
                have hr_win : deBruijnWindow (k + 1) s.1 r = w.1.concat (!(c w)) :=
                  (deBruijnWindowEquiv s.2.1).apply_symm_apply _
                simpa [Nat.mod_eq_of_lt r.2] using hr_win
              simp only [hmem_other, ↓reduceIte, hbe]
    change (deBruijnTourState k c j.1).2.msb = s.1 j
    rw [hagree j.1 j.2, msb_deBruijnWindow]
  right_inv c := Subtype.ext <| funext fun u ↦ by
    classical
    let walk (i : ℕ) := (deBruijnTourState k c.1 i).2
    have hwin := deBruijnTourSeq_window c.2
    have hs_bij := isBinaryDeBruijnCycle_deBruijnTourSeq c.2
    let idx (b : Bool) : Fin (2 ^ (k + 1)) := (deBruijnWindowEquiv hs_bij).symm (u.1.concat b)
    have hwalk_idx (b : Bool) : walk (idx b).1 = u.1.concat b := by
      have := (deBruijnWindowEquiv hs_bij).apply_symm_apply (u.1.concat b)
      rwa [deBruijnWindowEquiv_apply, hwin] at this
    have hidx_pos (b : Bool) : 0 < (idx b).1 := by
      by_contra h0; have h0' : (idx b).1 = 0 := by omega
      have hw0 := hwalk_idx b; rw [h0'] at hw0
      have := congrArg (fun z : BitVec (k + 1) ↦ (z >>> 1).setWidth k) hw0; rw [concat_src] at this
      change ((0#(k + 1)) >>> 1).setWidth k = u.1 at this
      rw [← zero_concat_false k, concat_src] at this; exact u.2 this.symm
    have hstep_last : walk (idx (c.1 u)).1 =
        deBruijnNextEdge k c.1 (deBruijnTourState k c.1 (idx (c.1 u)).1).1
          (walk ((idx (c.1 u)).1 - 1)) := by
      have hss := deBruijnTourState_succ_snd k c.1 ((idx (c.1 u)).1 - 1)
      rwa [show (idx (c.1 u)).1 - 1 + 1 = (idx (c.1 u)).1 by have := hidx_pos (c.1 u); omega] at hss
    have hsrc_prev : (walk ((idx (c.1 u)).1 - 1)).setWidth k = u.1 := by
      have hsrc := deBruijnNextEdge_src k c.1 (deBruijnTourState k c.1 (idx (c.1 u)).1).1
        (walk ((idx (c.1 u)).1 - 1))
      rw [← hstep_last, hwalk_idx (c.1 u), concat_src] at hsrc; exact hsrc.symm
    have hpre_mem : u.1.concat (!(c.1 u)) ∈ (deBruijnTourState k c.1 (idx (c.1 u)).1).1 := by
      rw [hwalk_idx (c.1 u)] at hstep_last; dsimp only [deBruijnNextEdge] at hstep_last
      have hne_prev : (walk ((idx (c.1 u)).1 - 1)).setWidth k ≠ 0#k := hsrc_prev ▸ u.2
      simp only [hne_prev, ↓reduceDIte] at hstep_last
      have hu_eq : (⟨(walk ((idx (c.1 u)).1 - 1)).setWidth k, hne_prev⟩ :
          {v : BitVec k // v ≠ 0#k}) = u := Subtype.ext hsrc_prev
      rw [hu_eq, hsrc_prev] at hstep_last; split_ifs at hstep_last with hpre
      · exact hpre
      · have hcon := concat_inj u.1 hstep_last; cases hc_val : c.1 u <;> simp [hc_val] at hcon
    rw [deBruijnTourState_fst] at hpre_mem
    obtain ⟨r, hr, hr_eq⟩ := Finset.mem_image.mp hpre_mem
    have hre_idx : idx (!(c.1 u)) = ⟨r, (Finset.mem_range.mp hr).trans (idx (c.1 u)).2⟩ :=
      (Equiv.symm_apply_eq _).mpr (by rw [deBruijnWindowEquiv_apply, hwin]; exact hr_eq.symm)
    have hlt_both : (idx (!(c.1 u))).1 < (idx (c.1 u)).1 := by
      rw [hre_idx]; exact Finset.mem_range.mp hr
    change decide ((idx false).1 < (idx true).1) = c.1 u
    cases hcu : c.1 u
    · rw [hcu] at hlt_both; simp only [Bool.not_false] at hlt_both
      exact decide_eq_false (not_lt.mpr hlt_both.le)
    · rw [hcu] at hlt_both; simp only [Bool.not_true] at hlt_both
      exact decide_eq_true hlt_both

/-- **Flyspeck / BEST enumeration of cyclic binary de Bruijn sequences**: for every order `n ≥ 1`,
the number of `0#n`-rooted (equivalently, rotation-equivalence-class) binary de Bruijn cycles of
order `n` equals `2 ^ (2 ^ (n - 1) - n)`. -/
theorem flySpeckBest_eulerianDeBruijn_count {n : ℕ} (hn : 1 ≤ n) :
    Nat.card {s : Fin (2 ^ n) → Bool //
        IsBinaryDeBruijnCycle n s ∧ deBruijnWindow n s 0 = 0#n} =
      2 ^ (2 ^ (n - 1) - n) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [Nat.card_congr (deBruijnRootedEquivArborescence k), Nat.card_eq_fintype_card,
    card_isDeBruijnArborescence, Nat.add_sub_cancel]

/-- Total number of unrooted (phase-labelled) binary de Bruijn sequences of order `n ≥ 1` equals
`2 ^ (2 ^ (n - 1))`. -/
theorem card_isBinaryDeBruijnCycle {n : ℕ} (hn : 1 ≤ n) :
    Nat.card {s : Fin (2 ^ n) → Bool // IsBinaryDeBruijnCycle n s} = 2 ^ (2 ^ (n - 1)) := by
  rw [Nat.card_congr (deBruijnCycleEquivRootedProdFin n), Nat.card_prod, Nat.card_fin,
    flySpeckBest_eulerianDeBruijn_count hn, ← pow_add]
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  simp only [Nat.add_sub_cancel]
  have hle : k + 1 ≤ 2 ^ k := by
    rcases k with _ | k
    · decide
    · have := Nat.lt_two_pow_self (n := k + 1); omega
  congr 1; omega

/-- Every order `n : ℕ` admits a `0#n`-rooted binary de Bruijn cycle. -/
theorem exists_isBinaryDeBruijnCycle_rooted (n : ℕ) :
    ∃ s : Fin (2 ^ n) → Bool, IsBinaryDeBruijnCycle n s ∧ deBruijnWindow n s 0 = 0#n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact ⟨fun _ ↦ false, isBinaryDeBruijnCycle_zero _, Subsingleton.elim _ _⟩
  · have hpos : 0 < Nat.card {s : Fin (2 ^ n) → Bool //
        IsBinaryDeBruijnCycle n s ∧ deBruijnWindow n s 0 = 0#n} := by
      rw [flySpeckBest_eulerianDeBruijn_count hn]; positivity
    obtain ⟨⟨s, hs, h0⟩⟩ := (Nat.card_pos_iff.mp hpos).1
    exact ⟨s, hs, h0⟩

/-- Every order `n : ℕ` admits a binary de Bruijn cycle visiting every `BitVec n` window once. -/
theorem exists_isBinaryDeBruijnCycle (n : ℕ) :
    ∃ s : Fin (2 ^ n) → Bool, IsBinaryDeBruijnCycle n s := by
  obtain ⟨s, hs, _⟩ := exists_isBinaryDeBruijnCycle_rooted n; exact ⟨s, hs⟩

end BinaryDeBruijn

end PaperLib.Data.BitVec.BinaryDeBruijn
