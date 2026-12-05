module

public import PaperLib.Combinatorics.Grid.RectGrid
public import PaperLib.Combinatorics.Tiling.KasteleynDominoConway.KasteleynPfaffian

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Ring.Parity
import Mathlib.Data.Finset.Interval
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Tauto

/-!
# Rectangular Grid Domino Tilings and Kasteleyn Pfaffian Orientation

Formalization of Kasteleyn's alternating-row Pfaffian orientation on the canonical `m × n`
rectangular grid graph `Combinatorics.Grid.rectGridGraph m n` on `Fin m × Fin n`, proving that
every alternating cycle encloses an odd-parity sum of interior cells and hence has edge-sign
product `-1`.

## Main declarations
- `Combinatorics.KasteleynConleyBellman.gridKasteleynSign`,
  `Combinatorics.KasteleynConleyBellman.gridKasteleynSign_def`,
  `Combinatorics.KasteleynConleyBellman.gridKasteleynSign_apply`: alternating-row Kasteleyn sign
  assignment on `Combinatorics.Grid.rectGridGraph m n`.
- `Combinatorics.KasteleynConleyBellman.isSkewOrientation_gridKasteleynSign`: proof that
  `gridKasteleynSign m n` is a skew orientation of `Combinatorics.Grid.rectGridGraph m n`.
- `Combinatorics.KasteleynConleyBellman.isPfaffianOrientation_rectGridGraph`: proof that
  `gridKasteleynSign m n` is a Pfaffian orientation of `Combinatorics.Grid.rectGridGraph m n` via
  `ZMod 2` cycle-boundary homological parity.
-/

public section

namespace Combinatorics.KasteleynConleyBellman

open scoped Combinatorics.KasteleynConleyBellman

/-! ### Section 1: Alternating-Row Pfaffian Orientation on `Combinatorics.Grid.rectGridGraph` -/

section RectGrid

/-- Alternating-row Kasteleyn sign assignment on `Combinatorics.Grid.rectGridGraph m n`: vertical
steps `(r, c) → (r + 1, c)` have sign `+1`, and horizontal steps `(r, c) → (r, c + 1)` have sign
`(-1) ^ r`. -/
def gridKasteleynSign (m n : ℕ) (u v : Fin m × Fin n) : ℤ :=
  if u.2 = v.2 ∧ u.1.1 + 1 = v.1.1 then 1
  else if u.2 = v.2 ∧ v.1.1 + 1 = u.1.1 then -1
  else if u.1 = v.1 ∧ u.2.1 + 1 = v.2.1 then (-1 : ℤ) ^ u.1.1
  else if u.1 = v.1 ∧ v.2.1 + 1 = u.2.1 then -((-1 : ℤ) ^ u.1.1) else 0

/-- Unapplied definitional formula for `gridKasteleynSign`. -/
theorem gridKasteleynSign_def (m n : ℕ) :
    gridKasteleynSign m n = fun u v ↦
      if u.2 = v.2 ∧ u.1.1 + 1 = v.1.1 then 1
      else if u.2 = v.2 ∧ v.1.1 + 1 = u.1.1 then -1
      else if u.1 = v.1 ∧ u.2.1 + 1 = v.2.1 then (-1 : ℤ) ^ u.1.1
      else if u.1 = v.1 ∧ v.2.1 + 1 = u.2.1 then -((-1 : ℤ) ^ u.1.1) else 0 := by
  unfold gridKasteleynSign; rfl

/-- Pointwise evaluation formula for `gridKasteleynSign`. -/
@[simp] theorem gridKasteleynSign_apply (m n : ℕ) (u v : Fin m × Fin n) :
    gridKasteleynSign m n u v =
      if u.2 = v.2 ∧ u.1.1 + 1 = v.1.1 then 1
      else if u.2 = v.2 ∧ v.1.1 + 1 = u.1.1 then -1
      else if u.1 = v.1 ∧ u.2.1 + 1 = v.2.1 then (-1 : ℤ) ^ u.1.1
      else if u.1 = v.1 ∧ v.2.1 + 1 = u.2.1 then -((-1 : ℤ) ^ u.1.1) else 0 := by
  unfold gridKasteleynSign; rfl

/-- The alternating-row sign function `gridKasteleynSign` is a skew orientation of
`Combinatorics.Grid.rectGridGraph m n`. -/
theorem isSkewOrientation_gridKasteleynSign (m n : ℕ) :
    IsSkewOrientation (Combinatorics.Grid.rectGridGraph m n) (gridKasteleynSign m n) := by
  rw [isSkewOrientation_iff]
  refine ⟨fun u v hadj ↦ ?_, fun u v ↦ ?_, fun u v hnot ↦ ?_⟩
  · rw [Combinatorics.Grid.rectGridGraph_adj_iff] at hadj; rw [gridKasteleynSign_apply]
    rcases hadj with ⟨h1, h2 | h2⟩ | ⟨h1, h2 | h2⟩
    · have hne : u.2 ≠ v.2 := fun h ↦ by have := congrArg Fin.val h; omega
      simp only [hne, false_and, ↓reduceIte, h1, h2, true_and]; exact neg_one_pow_eq_or ℤ v.1.1
    · have hne : u.2 ≠ v.2 := fun h ↦ by have := congrArg Fin.val h; omega
      simp only [hne, false_and, ↓reduceIte, h1, show ¬ u.2.1 + 1 = v.2.1 by omega, and_false, h2,
        and_self]
      rcases neg_one_pow_eq_or ℤ v.1.1 with hp | hp <;> simp [hp]
    · simp only [h1, h2, and_self, ↓reduceIte, true_or]
    · simp only [h1, show ¬ u.1.1 + 1 = v.1.1 by omega, and_false, ↓reduceIte, h2, and_self,
        or_true]
  · simp only [gridKasteleynSign_apply]
    split_ifs <;> first | rfl | (simp only [neg_neg, neg_zero]; grind) | grind
  · rw [Combinatorics.Grid.rectGridGraph_adj_iff] at hnot; rw [gridKasteleynSign_apply]
    split_ifs <;> first | rfl | (exfalso; apply hnot; tauto)

end RectGrid

section GridPfaffianProof

private def zmod2Sign (x : ZMod 2) : ℤ := if x = 0 then 1 else -1

private theorem zmod2_add_self (a : ZMod 2) : a + a = 0 := by fin_cases a <;> rfl

private theorem zmod2_eq_iff (a b : ZMod 2) : a = b ↔ a + b = 0 := by revert a b; decide

private theorem zmod2_add_cancel_left (a b : ZMod 2) : a + b + a = b := by
  fin_cases a <;> fin_cases b <;> rfl

private theorem zmod2Sign_add (a b : ZMod 2) :
    zmod2Sign (a + b) = zmod2Sign a * zmod2Sign b := by fin_cases a <;> fin_cases b <;> rfl

private theorem zmod2Sign_sum {α : Type*} (s : Finset α) (f : α → ZMod 2) :
    zmod2Sign (∑ x ∈ s, f x) = ∏ x ∈ s, zmod2Sign (f x) := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.prod_insert ha, zmod2Sign_add, ih]

private theorem zmod2Sign_natCast (n : ℕ) : zmod2Sign (n : ZMod 2) = (-1 : ℤ) ^ n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Nat.cast_succ, zmod2Sign_add, ih, show zmod2Sign 1 = -1 from rfl, pow_succ]

private def GridAdj (p q : ℤ × ℤ) : Prop :=
  (p.1 = q.1 ∧ (p.2 + 1 = q.2 ∨ q.2 + 1 = p.2)) ∨ (p.2 = q.2 ∧ (p.1 + 1 = q.1 ∨ q.1 + 1 = p.1))

private theorem gridAdj_symm {p q : ℤ × ℤ} (h : GridAdj p q) : GridAdj q p := by
  rcases h with ⟨h1, h2 | h2⟩ | ⟨h1, h2 | h2⟩ <;> tauto

private def isHEdgeAt (p q : ℤ × ℤ) (r c : ℤ) : Prop :=
  (p = (r, c) ∧ q = (r, c + 1)) ∨ (p = (r, c + 1) ∧ q = (r, c))

private def isVEdgeAt (p q : ℤ × ℤ) (r c : ℤ) : Prop :=
  (p = (r, c) ∧ q = (r + 1, c)) ∨ (p = (r + 1, c) ∧ q = (r, c))

private instance (p q : ℤ × ℤ) (r c : ℤ) : Decidable (isHEdgeAt p q r c) := by
  unfold isHEdgeAt; infer_instance

private instance (p q : ℤ × ℤ) (r c : ℤ) : Decidable (isVEdgeAt p q r c) := by
  unfold isVEdgeAt; infer_instance

private theorem isHEdgeAt_symm (p q : ℤ × ℤ) (r c : ℤ) :
    isHEdgeAt p q r c ↔ isHEdgeAt q p r c := by unfold isHEdgeAt; tauto

private theorem isHEdgeAt_iff_e (a b r c : ℤ) : isHEdgeAt (a, b) (a, b + 1) r c ↔ a = r ∧ b = c :=
  by unfold isHEdgeAt; simp only [Prod.mk.injEq]; omega

private theorem isHEdgeAt_iff_w (a b r c : ℤ) : isHEdgeAt (a, b + 1) (a, b) r c ↔ a = r ∧ b = c :=
  by unfold isHEdgeAt; simp only [Prod.mk.injEq]; omega

private theorem not_isHEdgeAt_s (a b r c : ℤ) : ¬ isHEdgeAt (a, b) (a + 1, b) r c := by
  unfold isHEdgeAt; simp only [Prod.mk.injEq]; omega

private theorem not_isHEdgeAt_n (a b r c : ℤ) : ¬ isHEdgeAt (a + 1, b) (a, b) r c := by
  unfold isHEdgeAt; simp only [Prod.mk.injEq]; omega

private theorem isVEdgeAt_iff_s (a b r c : ℤ) : isVEdgeAt (a, b) (a + 1, b) r c ↔ a = r ∧ b = c :=
  by unfold isVEdgeAt; simp only [Prod.mk.injEq]; omega

private theorem isVEdgeAt_iff_n (a b r c : ℤ) : isVEdgeAt (a + 1, b) (a, b) r c ↔ a = r ∧ b = c :=
  by unfold isVEdgeAt; simp only [Prod.mk.injEq]; omega

private theorem not_isVEdgeAt_e (a b r c : ℤ) : ¬ isVEdgeAt (a, b) (a, b + 1) r c := by
  unfold isVEdgeAt; simp only [Prod.mk.injEq]; omega

private theorem not_isVEdgeAt_w (a b r c : ℤ) : ¬ isVEdgeAt (a, b + 1) (a, b) r c := by
  unfold isVEdgeAt; simp only [Prod.mk.injEq]; omega

private structure GridCycle (m n d : ℕ) where
  v : Fin (2 * d + 4) → ℤ × ℤ
  inj : Function.Injective v
  adj : ∀ i : Fin (2 * d + 4), GridAdj (v i) (v (i + 1))
  inBounds : ∀ i : Fin (2 * d + 4), 0 ≤ (v i).1 ∧ (v i).1 < m ∧ 0 ≤ (v i).2 ∧ (v i).2 < n

private def GridCycle.verts {m n d : ℕ} (C : GridCycle m n d) : Finset (ℤ × ℤ) :=
  Finset.univ.image C.v

private def hEdge {m n d : ℕ} (C : GridCycle m n d) (r c : ℤ) : ZMod 2 :=
  ∑ i : Fin (2 * d + 4), if isHEdgeAt (C.v i) (C.v (i + 1)) r c then (1 : ZMod 2) else 0

private def vEdge {m n d : ℕ} (C : GridCycle m n d) (r c : ℤ) : ZMod 2 :=
  ∑ i : Fin (2 * d + 4), if isVEdgeAt (C.v i) (C.v (i + 1)) r c then (1 : ZMod 2) else 0

private def sqIn {m n d : ℕ} (C : GridCycle m n d) (r c : ℤ) : ZMod 2 :=
  if r < 0 then 0 else ∑ r' ∈ Finset.range (r.toNat + 1), hEdge C (r' : ℤ) c

private theorem fin_val_one_cyc (d : ℕ) : (1 : Fin (2 * d + 4)).1 = 1 := by
  change 1 % (2 * d + 4) = 1; exact Nat.mod_eq_of_lt (by omega)

private theorem fin_val_two_cyc (d : ℕ) : (2 : Fin (2 * d + 4)).1 = 2 := by
  change 2 % (2 * d + 4) = 2; exact Nat.mod_eq_of_lt (by omega)

private theorem fin_val_neg_one_cyc (d : ℕ) : (-1 : Fin (2 * d + 4)).1 = 2 * d + 3 := by
  rw [Fin.val_neg, fin_val_one_cyc]; simp

private theorem fin_val_neg_two_cyc (d : ℕ) : (-2 : Fin (2 * d + 4)).1 = 2 * d + 2 := by
  rw [Fin.val_neg, ite_eq_right_iff.mpr fun h ↦ by
    have := congrArg Fin.val h; rw [fin_val_two_cyc, Fin.val_zero] at this; omega, fin_val_two_cyc]
  omega

private theorem fin_add_two_ne_self_cyc (d : ℕ) (i : Fin (2 * d + 4)) : i + 1 + 1 ≠ i := fun h ↦ by
  have h2 : (1 : Fin (2 * d + 4)) + 1 = 0 := by
    have := congrArg (· - i) h; simpa [add_assoc] using this
  have hv := congrArg Fin.val h2
  rw [Fin.val_add, fin_val_one_cyc, Nat.mod_eq_of_lt (by omega), Fin.val_zero] at hv; omega

private theorem hEdge_eq_ite_exists {m n d : ℕ} (C : GridCycle m n d) (r c : ℤ) :
    hEdge C r c = if ∃ i : Fin (2 * d + 4), isHEdgeAt (C.v i) (C.v (i + 1)) r c then 1 else 0 := by
  classical
  by_cases hex : ∃ i : Fin (2 * d + 4), isHEdgeAt (C.v i) (C.v (i + 1)) r c
  · rw [ite_eq_left_iff.mpr fun h ↦ (h hex).elim]; obtain ⟨i₀, hi₀⟩ := hex; unfold hEdge
    rw [Finset.sum_eq_single i₀ (fun i _ hne ↦ ite_eq_right_iff.mpr fun hi ↦ by
      exfalso; rcases hi₀ with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases hi with ⟨g1, g2⟩ | ⟨g1, g2⟩
      · exact hne (C.inj (g1.trans h1.symm))
      · exact fin_add_two_ne_self_cyc d i₀ ((C.inj (g1.trans h2.symm)) ▸ C.inj (g2.trans h1.symm))
      · exact fin_add_two_ne_self_cyc d i₀ ((C.inj (g1.trans h2.symm)) ▸ C.inj (g2.trans h1.symm))
      · exact hne (C.inj (g1.trans h1.symm)))
      (fun h ↦ (h (Finset.mem_univ _)).elim)]; simp [hi₀]
  · rw [ite_eq_right_iff.mpr fun h ↦ (hex h).elim]; unfold hEdge
    exact Finset.sum_eq_zero fun i _ ↦ ite_eq_right_iff.mpr fun h ↦ (hex ⟨i, h⟩).elim

private theorem hEdge_eq_zero_of_not_mem {m n d : ℕ} (C : GridCycle m n d) {r c : ℤ}
    (h : (r, c) ∉ C.verts ∨ (r, c + 1) ∉ C.verts) : hEdge C r c = 0 := by
  classical
  rw [hEdge_eq_ite_exists, ite_eq_right_iff]
  rintro ⟨i, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ <;> rcases h with h | h <;>
    exact (h (Finset.mem_image.mpr ⟨_, Finset.mem_univ _, by assumption⟩)).elim

private theorem vEdge_eq_zero_of_not_mem {m n d : ℕ} (C : GridCycle m n d) {r c : ℤ}
    (h : (r, c) ∉ C.verts ∨ (r + 1, c) ∉ C.verts) : vEdge C r c = 0 := by
  unfold vEdge; refine Finset.sum_eq_zero fun i _ ↦ ite_eq_right_iff.mpr ?_
  rintro (⟨h1, h2⟩ | ⟨h1, h2⟩) <;> rcases h with h | h <;>
    exact (h (Finset.mem_image.mpr ⟨_, Finset.mem_univ _, by assumption⟩)).elim

private theorem not_mem_verts_of_bounds {m n d : ℕ} (C : GridCycle m n d) {r c : ℤ}
    (h : r < 0 ∨ (m : ℤ) ≤ r ∨ c < 0 ∨ (n : ℤ) ≤ c) : (r, c) ∉ C.verts := fun hm ↦ by
  obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hm; have hb := C.inBounds i; rw [hi] at hb; omega

private theorem edge_incidence_parity {p q : ℤ × ℤ} (hadj : GridAdj p q) (r c : ℤ) :
    (if isHEdgeAt p q r (c - 1) then (1 : ZMod 2) else 0) + (if isHEdgeAt p q r c then 1 else 0) +
    (if isVEdgeAt p q (r - 1) c then 1 else 0) + (if isVEdgeAt p q r c then 1 else 0) =
    (if p = (r, c) then 1 else 0) + (if q = (r, c) then 1 else 0) := by
  rcases p with ⟨pr, pc⟩; rcases q with ⟨qr, qc⟩
  rcases hadj with ⟨h1, h2 | h2⟩ | ⟨h1, h2 | h2⟩ <;> dsimp only at h1 h2 <;> subst h1 h2
  · simp only [isHEdgeAt_iff_e, not_isVEdgeAt_e, ↓reduceIte, Prod.mk.injEq,
      show (pr = r ∧ pc = c - 1) ↔ (pr = r ∧ pc + 1 = c) from by omega]; ring
  · simp only [isHEdgeAt_iff_w, not_isVEdgeAt_w, ↓reduceIte, Prod.mk.injEq,
      show (pr = r ∧ qc = c - 1) ↔ (pr = r ∧ qc + 1 = c) from by omega]; ring
  · simp only [not_isHEdgeAt_s, isVEdgeAt_iff_s, ↓reduceIte, Prod.mk.injEq,
      show (pr = r - 1 ∧ pc = c) ↔ (pr + 1 = r ∧ pc = c) from by omega]; ring
  · simp only [not_isHEdgeAt_n, isVEdgeAt_iff_n, ↓reduceIte, Prod.mk.injEq,
      show (qr = r - 1 ∧ pc = c) ↔ (qr + 1 = r ∧ pc = c) from by omega]; ring

private theorem deg_parity {m n d : ℕ} (C : GridCycle m n d) (r c : ℤ) :
    hEdge C r (c - 1) + hEdge C r c + vEdge C (r - 1) c + vEdge C r c = 0 := by
  unfold hEdge vEdge; simp only [← Finset.sum_add_distrib]
  rw [Finset.sum_congr rfl fun i _ ↦ edge_incidence_parity (C.adj i) r c, Finset.sum_add_distrib]
  have hrot : (∑ i : Fin (2 * d + 4), if C.v (i + 1) = (r, c) then (1 : ZMod 2) else 0) =
      ∑ i : Fin (2 * d + 4), if C.v i = (r, c) then (1 : ZMod 2) else 0 :=
    Equiv.sum_comp (Equiv.addRight (1 : Fin (2 * d + 4)))
      (fun i ↦ if C.v i = (r, c) then (1 : ZMod 2) else 0)
  rw [hrot, zmod2_add_self]

private theorem sqIn_add_prev_row {m n d : ℕ} (C : GridCycle m n d) (r c : ℤ) :
    sqIn C r c + sqIn C (r - 1) c = hEdge C r c := by
  by_cases hr : r < 0
  · simp [sqIn, hr, show r - 1 < 0 by omega,
      hEdge_eq_zero_of_not_mem C (Or.inl (not_mem_verts_of_bounds C (Or.inl hr)))]
  · by_cases hr0 : r = 0
    · subst hr0; simp [sqIn]
    · simp only [sqIn, hr, show ¬ r - 1 < 0 by omega, ↓reduceIte,
        show r.toNat = (r - 1).toNat + 1 by omega, Finset.sum_range_succ,
        show (((r - 1).toNat + 1 : ℕ) : ℤ) = r by omega]; exact zmod2_add_cancel_left _ _

private theorem sqIn_eq_zero_of_col_neg {m n d : ℕ} (C : GridCycle m n d) (r c : ℤ)
    (hc : c < 0) : sqIn C r c = 0 := by
  unfold sqIn; split_ifs
  · rfl
  · exact Finset.sum_eq_zero fun _ _ ↦
      hEdge_eq_zero_of_not_mem C (Or.inl (not_mem_verts_of_bounds C (Or.inr (Or.inr (Or.inl hc)))))

private theorem sqIn_add_prev_col {m n d : ℕ} (C : GridCycle m n d) (r c : ℤ) :
    sqIn C r c + sqIn C r (c - 1) = vEdge C r c := by
  by_cases hr : r < 0
  · simp [sqIn, hr, vEdge_eq_zero_of_not_mem C (Or.inl (not_mem_verts_of_bounds C (Or.inl hr)))]
  · simp only [sqIn, hr, ↓reduceIte, ← Finset.sum_add_distrib]
    suffices h : ∀ t : ℕ, (∑ r' ∈ Finset.range (t + 1),
        (hEdge C (r' : ℤ) c + hEdge C (r' : ℤ) (c - 1))) = vEdge C (t : ℤ) c by
      have h' := h r.toNat; rwa [Int.toNat_of_nonneg (by omega)] at h'
    intro t; induction t with
    | zero =>
      rw [zero_add, Finset.sum_range_one, Nat.cast_zero]; have hd := deg_parity C 0 c
      have hv0 : vEdge C (-1) c = 0 :=
        vEdge_eq_zero_of_not_mem C (Or.inl (not_mem_verts_of_bounds C (Or.inl (by omega))))
      rw [show (0 : ℤ) - 1 = -1 from rfl, hv0, add_zero] at hd
      rw [zmod2_eq_iff]; convert hd using 1; ring
    | succ t ih =>
      rw [Finset.sum_range_succ, ih]; have hd := deg_parity C ((t + 1 : ℕ) : ℤ) c
      rw [show ((t + 1 : ℕ) : ℤ) - 1 = (t : ℤ) by push_cast; ring] at hd
      rw [zmod2_eq_iff]; convert hd using 1; ring

private theorem sqIn_eq_zero_of_ge_row {m n d : ℕ} (C : GridCycle m n d) (r c : ℤ)
    (hr : (m : ℤ) - 1 ≤ r) : sqIn C r c = 0 := by
  by_cases hc : c < 0
  · exact sqIn_eq_zero_of_col_neg C r c hc
  · suffices h : ∀ t : ℕ, sqIn C r (t : ℤ) = 0 by
      have h' := h c.toNat; rwa [Int.toNat_of_nonneg (by omega)] at h'
    have hv : ∀ t : ℤ, vEdge C r t = 0 := fun _ ↦
      vEdge_eq_zero_of_not_mem C (Or.inr (not_mem_verts_of_bounds C (Or.inr (Or.inl (by omega)))))
    intro t; induction t with
    | zero =>
      have hstep := sqIn_add_prev_col C r 0
      rwa [show (0 : ℤ) - 1 = -1 from rfl, sqIn_eq_zero_of_col_neg C r (-1) (by omega),
        add_zero, hv] at hstep
    | succ t ih =>
      have hstep := sqIn_add_prev_col C r ((t + 1 : ℕ) : ℤ)
      rwa [show ((t + 1 : ℕ) : ℤ) - 1 = (t : ℤ) by push_cast; ring, ih, add_zero, hv] at hstep

private theorem sqIn_eq_of_gridAdj_not_mem {m n d : ℕ} (C : GridCycle m n d) {p q : ℤ × ℤ}
    (hadj : GridAdj p q) (hp : p ∉ C.verts) (hq : q ∉ C.verts) :
    sqIn C p.1 p.2 = sqIn C q.1 q.2 := by
  rcases p with ⟨pr, pc⟩; rcases q with ⟨qr, qc⟩
  rcases hadj with ⟨h1, h2 | h2⟩ | ⟨h1, h2 | h2⟩ <;> dsimp only at h1 h2 <;> subst h1 h2
  · have h := sqIn_add_prev_col C pr (pc + 1)
    rw [show pc + 1 - 1 = pc by omega, vEdge_eq_zero_of_not_mem C (Or.inl hq)] at h
    exact ((zmod2_eq_iff _ _).mpr h).symm
  · have h := sqIn_add_prev_col C pr (qc + 1)
    rw [show qc + 1 - 1 = qc by omega, vEdge_eq_zero_of_not_mem C (Or.inl hp)] at h
    exact (zmod2_eq_iff _ _).mpr h
  · have h := sqIn_add_prev_row C (pr + 1) pc
    rw [show pr + 1 - 1 = pr by omega, hEdge_eq_zero_of_not_mem C (Or.inl hq)] at h
    exact ((zmod2_eq_iff _ _).mpr h).symm
  · have h := sqIn_add_prev_row C (qr + 1) pc
    rw [show qr + 1 - 1 = qr by omega, hEdge_eq_zero_of_not_mem C (Or.inl hp)] at h
    exact (zmod2_eq_iff _ _).mpr h

private theorem sqIn_sum_flip {r₀ c₀ : ℤ} (hr₀ : 0 ≤ r₀) (f : ℤ → ℤ → ZMod 2)
    (hf : ∀ r c, f r c = if c = c₀ ∧ (r = r₀ ∨ r = r₀ + 1) then (1 : ZMod 2) else 0) (r c : ℤ) :
    (if r < 0 then 0 else ∑ r' ∈ Finset.range (r.toNat + 1), f (r' : ℤ) c) =
      if (r, c) = (r₀, c₀) then (1 : ZMod 2) else 0 := by
  by_cases hr : r < 0
  · simp only [hr, show (r, c) ≠ (r₀, c₀) from fun h ↦ by cases h; omega, ↓reduceIte]
  · simp only [hr, ↓reduceIte]
    by_cases hrc : (r, c) = (r₀, c₀)
    · simp only [hrc, ↓reduceIte]; rcases Prod.mk.inj hrc with ⟨rfl, rfl⟩
      rw [Finset.sum_eq_single r.toNat
        (fun b hb hne ↦ by rw [hf, ite_eq_right_iff]; rintro ⟨_, h1 | h1⟩ <;>
          [exact (hne (by omega)).elim; exact (by rw [Finset.mem_range] at hb; omega)])
        (fun h ↦ (h (Finset.mem_range.mpr (by omega))).elim), hf, Int.toNat_of_nonneg hr₀]; simp
    · simp only [hrc, ↓reduceIte]
      by_cases hc : c = c₀
      · subst hc; by_cases hlt : r < r₀
        · exact Finset.sum_eq_zero fun b hb ↦ by
            rw [hf, ite_eq_right_iff]; rintro ⟨_, h1 | h1⟩ <;> (rw [Finset.mem_range] at hb; omega)
        · have hgt : r₀ + 1 ≤ r := by have : r ≠ r₀ := fun h ↦ hrc (by rw [h]); omega
          rw [Finset.sum_eq_add r₀.toNat (r₀.toNat + 1) (by omega)
            (fun b _ hne ↦ by rw [hf, ite_eq_right_iff]; rintro ⟨_, h1 | h1⟩ <;> omega)
            (fun h ↦ (h (Finset.mem_range.mpr (by omega))).elim)
            (fun h ↦ (h (Finset.mem_range.mpr (by omega))).elim),
            hf, hf, Int.toNat_of_nonneg hr₀, show ((r₀.toNat + 1 : ℕ) : ℤ) = r₀ + 1 by omega]
          simp [zmod2_add_self]
      · exact Finset.sum_eq_zero fun _ _ ↦ by rw [hf, ite_eq_right_iff.mpr fun h ↦ (hc h.1).elim]

private theorem sqIn_flip {m n d d' : ℕ} {C : GridCycle m n d} {C' : GridCycle m n d'}
    {r₀ c₀ : ℤ} (hr₀ : 0 ≤ r₀)
    (hh : ∀ r c, hEdge C' r c =
      hEdge C r c + if c = c₀ ∧ (r = r₀ ∨ r = r₀ + 1) then (1 : ZMod 2) else 0) (r c : ℤ) :
    sqIn C' r c = sqIn C r c + if (r, c) = (r₀, c₀) then 1 else 0 := by
  have h1 := sqIn_sum_flip hr₀ (fun r' c' ↦ hEdge C' r' c' + hEdge C r' c') (fun r' c' ↦ by
    rw [hh r' c', add_comm (hEdge C _ _), add_assoc, zmod2_add_self, add_zero]) r c
  rw [← h1]; unfold sqIn; split_ifs
  · simp
  · rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by
      rw [add_comm (hEdge C' _ _), ← add_assoc, zmod2_add_self, zero_add]

private theorem sqIn_split {m n d d₁ d₂ : ℕ} {C : GridCycle m n d} {C₁ : GridCycle m n d₁}
    {C₂ : GridCycle m n d₂} {r₀ c₀ : ℤ} (hr₀ : 0 ≤ r₀)
    (hh : ∀ r c, hEdge C₁ r c + hEdge C₂ r c =
      hEdge C r c + if c = c₀ ∧ (r = r₀ ∨ r = r₀ + 1) then (1 : ZMod 2) else 0) (r c : ℤ) :
    sqIn C₁ r c + sqIn C₂ r c = sqIn C r c + if (r, c) = (r₀, c₀) then 1 else 0 := by
  have h1 := sqIn_sum_flip hr₀ (fun r' c' ↦ hEdge C₁ r' c' + hEdge C₂ r' c' + hEdge C r' c')
    (fun r' c' ↦ by rw [hh r' c', add_comm (hEdge C _ _), add_assoc, zmod2_add_self, add_zero]) r c
  rw [← h1]; unfold sqIn; split_ifs
  · simp
  · simp only [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by
      rw [add_comm (hEdge C₁ _ _ + hEdge C₂ _ _), ← add_assoc, zmod2_add_self, zero_add]

private theorem sum_sqIn_eq_sum_row_hEdge {m n d : ℕ} (C : GridCycle m n d) :
    (∑ r ∈ Finset.range m, ∑ c ∈ Finset.range n, sqIn C (r : ℤ) (c : ℤ)) =
      ∑ r ∈ Finset.range m, ∑ c ∈ Finset.range n,
        ((r : ℕ) : ZMod 2) * hEdge C (r : ℤ) (c : ℤ) := by
  rw [Finset.sum_comm, Finset.sum_comm (s := Finset.range m)]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  have hpos : 0 < m := by have := C.inBounds 0; omega
  have hsq : ∀ r : ℕ, sqIn C (r : ℤ) (c : ℤ) =
      ∑ r' ∈ Finset.range (r + 1), hEdge C (r' : ℤ) (c : ℤ) := fun r ↦ by unfold sqIn; simp
  simp_rw [hsq]
  have hswap : (∑ r ∈ Finset.range m, ∑ r' ∈ Finset.range (r + 1), hEdge C (r' : ℤ) (c : ℤ)) =
      ∑ r' ∈ Finset.range m, ((m - r' : ℕ) : ZMod 2) * hEdge C (r' : ℤ) (c : ℤ) := by
    trans ∑ r ∈ Finset.range m, ∑ r' ∈ Finset.range m,
        if r' ≤ r then hEdge C (r' : ℤ) (c : ℤ) else 0
    · refine Finset.sum_congr rfl fun r hr ↦ ?_
      rw [Finset.mem_range] at hr; rw [← Finset.sum_filter]
      exact Finset.sum_congr (by ext x; simp only [Finset.mem_range, Finset.mem_filter]; omega)
        fun _ _ ↦ rfl
    · rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun r' hr' ↦ ?_
      rw [Finset.mem_range] at hr'; rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      congr 2; rw [show (Finset.range m).filter (fun r ↦ r' ≤ r) = Finset.Ico r' m from by
        ext x; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]; omega, Nat.card_Ico]
  rw [hswap]
  have hvan : (∑ r' ∈ Finset.range m, hEdge C (r' : ℤ) (c : ℤ)) = 0 := by
    have h0 := sqIn_eq_zero_of_ge_row C ((m - 1 : ℕ) : ℤ) (c : ℤ) (by omega)
    rwa [hsq, show m - 1 + 1 = m by omega] at h0
  calc _ = ∑ r' ∈ Finset.range m, ((m : ZMod 2) * hEdge C (r' : ℤ) (c : ℤ) +
        (r' : ZMod 2) * hEdge C (r' : ℤ) (c : ℤ)) := Finset.sum_congr rfl fun r' hr' ↦ by
        rw [Finset.mem_range] at hr'
        have h1 : ((m - r' : ℕ) : ZMod 2) + (r' : ZMod 2) = (m : ZMod 2) := by
          rw [← Nat.cast_add, Nat.sub_add_cancel (by omega)]
        rw [show ((m - r' : ℕ) : ZMod 2) = (m : ZMod 2) + (r' : ZMod 2) by
          rw [← h1, add_assoc, zmod2_add_self, add_zero], add_mul]
    _ = (m : ZMod 2) * (∑ r' ∈ Finset.range m, hEdge C (r' : ℤ) (c : ℤ)) + _ := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    _ = _ := by rw [hvan, mul_zero, zero_add]

private def lexVal (n : ℕ) (p : ℤ × ℤ) : ℕ := p.1.toNat * n + p.2.toNat

private theorem lexVal_lt_iff {n : ℕ} {p q : ℤ × ℤ} (hp : 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.2 < n)
    (hq : 0 ≤ q.1 ∧ 0 ≤ q.2 ∧ q.2 < n) :
    lexVal n p < lexVal n q ↔ p.1 < q.1 ∨ (p.1 = q.1 ∧ p.2 < q.2) := by
  unfold lexVal; constructor
  · intro h; by_cases h1 : p.1 < q.1
    · exact Or.inl h1
    · by_cases h2 : p.1 = q.1
      · exact Or.inr ⟨h2, by rw [h2] at h; omega⟩
      · have := Nat.mul_le_mul_right n (show q.1.toNat + 1 ≤ p.1.toNat by omega)
        nlinarith [show q.2.toNat < n by omega]
  · rintro (h | ⟨h1, h2⟩)
    · have := Nat.mul_le_mul_right n (show p.1.toNat + 1 ≤ q.1.toNat by omega)
      nlinarith [show p.2.toNat < n by omega]
    · rw [h1]; omega

private theorem lexVal_eq_iff {n : ℕ} {p q : ℤ × ℤ} (hp : 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.2 < n)
    (hq : 0 ≤ q.1 ∧ 0 ≤ q.2 ∧ q.2 < n) : lexVal n p = lexVal n q ↔ p = q := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ rfl⟩
  by_contra hne; have hlt := lexVal_lt_iff hp hq; have hgt := lexVal_lt_iff hq hp
  rcases lt_trichotomy p.1 q.1 with h1 | h1 | h1
  · exact absurd (hlt.mpr (Or.inl h1)) (by omega)
  · rcases lt_trichotomy p.2 q.2 with h2 | h2 | h2
    · exact absurd (hlt.mpr (Or.inr ⟨h1, h2⟩)) (by omega)
    · exact hne (Prod.ext h1 h2)
    · exact absurd (hgt.mpr (Or.inr ⟨h1.symm, h2⟩)) (by omega)
  · exact absurd (hgt.mpr (Or.inl h1)) (by omega)

private def GridCycle.rotate {m n d : ℕ} (C : GridCycle m n d) (i₀ : Fin (2 * d + 4)) :
    GridCycle m n d where
  v i := C.v (i + i₀)
  inj _ _ h := by have := C.inj h; simpa using this
  adj i := by have h1 : i + 1 + i₀ = (i + i₀) + 1 := by abel
              simpa [h1] using C.adj (i + i₀)
  inBounds i := C.inBounds (i + i₀)

private def GridCycle.reverse {m n d : ℕ} (C : GridCycle m n d) : GridCycle m n d where
  v i := C.v (-i)
  inj _ _ h := neg_injective (C.inj h)
  adj i := by have h1 : -(i + 1) + 1 = -i := by abel
              exact gridAdj_symm (h1 ▸ C.adj (-(i + 1)))
  inBounds i := C.inBounds (-i)

private theorem verts_rotate {m n d : ℕ} (C : GridCycle m n d) (i₀ : Fin (2 * d + 4)) :
    (C.rotate i₀).verts = C.verts := by
  ext p; simp only [GridCycle.verts, Finset.mem_image, Finset.mem_univ, true_and]
  exact ⟨fun ⟨i, hi⟩ ↦ ⟨i + i₀, hi⟩, fun ⟨j, hj⟩ ↦ ⟨j - i₀, by simpa [GridCycle.rotate] using hj⟩⟩

private theorem verts_reverse {m n d : ℕ} (C : GridCycle m n d) : C.reverse.verts = C.verts := by
  ext p; simp only [GridCycle.verts, Finset.mem_image, Finset.mem_univ, true_and]
  exact ⟨fun ⟨i, hi⟩ ↦ ⟨-i, hi⟩, fun ⟨j, hj⟩ ↦ ⟨-j, by simpa [GridCycle.reverse] using hj⟩⟩

private theorem hEdge_rotate {m n d : ℕ} (C : GridCycle m n d) (i₀ : Fin (2 * d + 4)) (r c : ℤ) :
    hEdge (C.rotate i₀) r c = hEdge C r c := by
  unfold hEdge
  have h : ∀ i : Fin (2 * d + 4), i + 1 + i₀ = (i + i₀) + 1 := fun _ ↦ by abel
  have h2 : (∑ i : Fin (2 * d + 4),
      if isHEdgeAt ((C.rotate i₀).v i) ((C.rotate i₀).v (i + 1)) r c then (1 : ZMod 2) else 0) =
      ∑ i : Fin (2 * d + 4),
        if isHEdgeAt (C.v (i + i₀)) (C.v ((i + i₀) + 1)) r c then (1 : ZMod 2) else 0 :=
    Finset.sum_congr rfl fun i _ ↦ by simp only [GridCycle.rotate, h i]
  rw [h2]; exact Equiv.sum_comp (Equiv.addRight i₀)
    (fun i ↦ if isHEdgeAt (C.v i) (C.v (i + 1)) r c then (1 : ZMod 2) else 0)

private theorem hEdge_reverse {m n d : ℕ} (C : GridCycle m n d) (r c : ℤ) :
    hEdge C.reverse r c = hEdge C r c := by
  unfold hEdge
  have h1 : ∀ i : Fin (2 * d + 4), -(i + 1) + 1 = -i := fun _ ↦ by abel
  have h2 : (∑ i : Fin (2 * d + 4),
      if isHEdgeAt (C.reverse.v i) (C.reverse.v (i + 1)) r c then (1 : ZMod 2) else 0) =
      ∑ i : Fin (2 * d + 4),
        if isHEdgeAt (C.v (-(i + 1))) (C.v (-(i + 1) + 1)) r c then (1 : ZMod 2) else 0 :=
    Finset.sum_congr rfl fun i _ ↦ by
      simp only [GridCycle.reverse]; rw [h1 i]; exact if_congr (isHEdgeAt_symm _ _ _ _) rfl rfl
  rw [h2]
  have hc := Equiv.sum_comp ((Equiv.addRight (1 : Fin (2 * d + 4))).trans (Equiv.neg _))
    (fun i ↦ if isHEdgeAt (C.v i) (C.v (i + 1)) r c then (1 : ZMod 2) else 0)
  simpa only [Equiv.trans_apply, Equiv.coe_addRight, Equiv.neg_apply] using hc

private theorem sqIn_rotate {m n d : ℕ} (C : GridCycle m n d) (i₀ : Fin (2 * d + 4)) (r c : ℤ) :
    sqIn (C.rotate i₀) r c = sqIn C r c := by unfold sqIn; simp only [hEdge_rotate]

private theorem sqIn_reverse {m n d : ℕ} (C : GridCycle m n d) (r c : ℤ) :
    sqIn C.reverse r c = sqIn C r c := by unfold sqIn; simp only [hEdge_reverse]

private def finIco (N a b : ℕ) : Finset (Fin N) :=
  Finset.univ.filter (fun i : Fin N ↦ a ≤ i.1 ∧ i.1 < b)

private theorem mem_finIco {N a b : ℕ} {i : Fin N} : i ∈ finIco N a b ↔ a ≤ i.1 ∧ i.1 < b := by
  simp [finIco]

private theorem finIco_congr {N a b a' b' : ℕ} (ha : a = a') (hb : b = b') :
    finIco N a b = finIco N a' b' := by subst ha hb; rfl

private theorem finIco_split {N : ℕ} (a b c : ℕ) (h1 : a ≤ b) (h2 : b ≤ c) (f : Fin N → ZMod 2) :
    (∑ i ∈ finIco N a c, f i) = (∑ i ∈ finIco N a b, f i) + (∑ i ∈ finIco N b c, f i) := by
  unfold finIco; rw [← Finset.sum_union (Finset.disjoint_filter.mpr fun _ _ ha hb ↦ by omega)]
  exact Finset.sum_congr (by ext i; simp only [Finset.mem_union, Finset.mem_filter,
    Finset.mem_univ, true_and]; omega) fun _ _ ↦ rfl

private def GridCycle.sub {m n d : ℕ} (C : GridCycle m n d) (a d' : ℕ)
    (hb : a + (2 * d' + 4) ≤ 2 * d + 4)
    (hclose : GridAdj (C.v ⟨a + (2 * d' + 3), by omega⟩) (C.v ⟨a, by omega⟩)) :
    GridCycle m n d' where
  v i := C.v ⟨a + i.1, by omega⟩
  inj _ _ h := Fin.ext (by have := congrArg Fin.val (C.inj h); dsimp only at this; omega)
  adj i := by
    by_cases hl : i.1 + 1 < 2 * d' + 4
    · have h1 : (i + 1).1 = i.1 + 1 := by rw [Fin.val_add, fin_val_one_cyc, Nat.mod_eq_of_lt hl]
      have h2 : (⟨a + i.1, by omega⟩ : Fin (2 * d + 4)) + 1 = ⟨a + (i + 1).1, by omega⟩ :=
        Fin.ext (by change (a + i.1 + (1 : Fin (2 * d + 4)).1) % (2 * d + 4) = a + (i + 1).1
                    rw [fin_val_one_cyc, Nat.mod_eq_of_lt (by omega), h1]; omega)
      exact h2 ▸ C.adj ⟨a + i.1, by omega⟩
    · have h1 : (i + 1).1 = 0 := by
        rw [Fin.val_add, fin_val_one_cyc, show i.1 + 1 = 2 * d' + 4 by omega, Nat.mod_self]
      rw [show (⟨a + i.1, by omega⟩ : Fin (2 * d + 4)) = ⟨a + (2 * d' + 3), by omega⟩ from
          Fin.ext (by dsimp only; omega),
        show (⟨a + (i + 1).1, by omega⟩ : Fin (2 * d + 4)) = ⟨a, by omega⟩ from
          Fin.ext (by dsimp only; omega)]
      exact hclose
  inBounds _ := C.inBounds _

private theorem hEdge_sub_eq {m n d : ℕ} (C : GridCycle m n d) (a d' : ℕ)
    (hb : a + (2 * d' + 4) ≤ 2 * d + 4)
    (hclose : GridAdj (C.v ⟨a + (2 * d' + 3), by omega⟩) (C.v ⟨a, by omega⟩)) (r c : ℤ) :
    hEdge (C.sub a d' hb hclose) r c =
      (if isHEdgeAt (C.v ⟨a + (2 * d' + 3), by omega⟩) (C.v ⟨a, by omega⟩) r c then 1 else 0) +
      ∑ i ∈ finIco (2 * d + 4) a (a + (2 * d' + 3)),
        if isHEdgeAt (C.v i) (C.v (i + 1)) r c then (1 : ZMod 2) else 0 := by
  unfold hEdge; set last : Fin (2 * d' + 4) := ⟨2 * d' + 3, by omega⟩
  rw [show (Finset.univ : Finset (Fin (2 * d' + 4))) =
      insert last (finIco (2 * d' + 4) 0 (2 * d' + 3)) from by
    ext i; simp only [Finset.mem_univ, Finset.mem_insert, mem_finIco, Fin.ext_iff, last,
      true_iff]; omega, Finset.sum_insert (by simp [last, mem_finIco])]
  congr 1
  · have h1 : (last + 1).1 = 0 := by rw [Fin.val_add, fin_val_one_cyc]; simp [last]
    have hp2 : (C.sub a d' hb hclose).v (last + 1) = C.v ⟨a, by omega⟩ := by
      change C.v ⟨a + (last + 1).1, _⟩ = _; congr 1; exact Fin.ext (by dsimp only; omega)
    rw [hp2]; rfl
  · refine Finset.sum_bij (fun i hi ↦ ⟨a + i.1, by have := (mem_finIco.mp hi).2; omega⟩)
      (fun i hi ↦ by rw [mem_finIco] at hi ⊢; dsimp only; omega)
      (fun _ _ _ _ h ↦ Fin.ext (by have := congrArg Fin.val h; dsimp only at this; omega))
      (fun j hj ↦ by
        rw [mem_finIco] at hj
        exact ⟨⟨j.1 - a, by omega⟩, by rw [mem_finIco]; dsimp only; omega,
          Fin.ext (by dsimp only; omega)⟩)
      (fun i hi ↦ by
        rw [mem_finIco] at hi
        have h1 : (i + 1).1 = i.1 + 1 := by
          rw [Fin.val_add, fin_val_one_cyc, Nat.mod_eq_of_lt (by omega)]
        have h2 : (⟨a + i.1, by omega⟩ : Fin (2 * d + 4)) + 1 = ⟨a + (i + 1).1, by omega⟩ :=
          Fin.ext (by change (a + i.1 + (1 : Fin (2 * d + 4)).1) % (2 * d + 4) = a + (i + 1).1
                      rw [fin_val_one_cyc, Nat.mod_eq_of_lt (by omega), h1]; omega)
        change (if isHEdgeAt (C.v ⟨a + i.1, _⟩) (C.v ⟨a + (i + 1).1, _⟩) r c then _ else _) = _
        rw [← h2])

private theorem zmod2_flip_ite {a b : Prop} [Decidable a] [Decidable b] (hab : ¬ (a ∧ b))
    (S : ZMod 2) :
    ((if b then (1 : ZMod 2) else 0) + S) =
      ((if a then 1 else 0) + S) + (if a ∨ b then 1 else 0) := by
  by_cases ha : a <;> by_cases hb : b
  · exact (hab ⟨ha, hb⟩).elim
  · simp only [ha, hb, or_false, ↓reduceIte, zero_add]
    rw [add_comm (1 : ZMod 2) S, add_assoc, zmod2_add_self, add_zero]
  · simp only [ha, hb, false_or, ↓reduceIte, zero_add]; ring
  · simp only [ha, hb, or_self, ↓reduceIte, zero_add, add_zero]

private theorem zmod2_drop_ite {a b : Prop} [Decidable a] [Decidable b] (hab : ¬ (a ∧ b))
    (S : ZMod 2) :
    S = ((if a then (1 : ZMod 2) else 0) + (if b then 1 else 0) + S) +
      (if a ∨ b then 1 else 0) := by
  by_cases ha : a <;> by_cases hb : b
  · exact (hab ⟨ha, hb⟩).elim
  · simp only [ha, hb, or_false, ↓reduceIte, add_zero]
    rw [add_comm (1 : ZMod 2) S, add_assoc, zmod2_add_self, add_zero]
  · simp only [ha, hb, false_or, ↓reduceIte, zero_add]
    rw [add_comm (1 : ZMod 2) S, add_assoc, zmod2_add_self, add_zero]
  · simp only [ha, hb, or_self, ↓reduceIte, zero_add, add_zero]

private def minLex {m n d : ℕ} (C : GridCycle m n d) : ℕ :=
  C.verts.inf' ⟨C.v 0, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩ (lexVal n)

private theorem minLex_lt_mul {m n d : ℕ} (C : GridCycle m n d) : minLex C < m * n := by
  have h0 : minLex C ≤ lexVal n (C.v 0) :=
    Finset.inf'_le _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))
  have hb := C.inBounds 0; unfold lexVal at h0
  have := Nat.mul_le_mul_right n (show (C.v 0).1.toNat + 1 ≤ m by omega)
  nlinarith [show (C.v 0).2.toNat < n by omega]

private theorem exists_normalized {m n d : ℕ} (C : GridCycle m n d) :
    ∃ C' : GridCycle m n d, minLex C' = minLex C ∧
      (∑ i : Fin (2 * d + 4), sqIn C' (C'.v i).1 (C'.v i).2) =
        ∑ i : Fin (2 * d + 4), sqIn C (C.v i).1 (C.v i).2 ∧
      (∀ i : Fin (2 * d + 4), lexVal n (C'.v 0) ≤ lexVal n (C'.v i)) ∧
      C'.v 1 = ((C'.v 0).1, (C'.v 0).2 + 1) ∧ C'.v (-1) = ((C'.v 0).1 + 1, (C'.v 0).2) := by
  obtain ⟨p₀, hp₀_mem, hp₀⟩ := Finset.exists_mem_eq_inf'
    (s := C.verts) ⟨C.v 0, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩ (lexVal n)
  obtain ⟨i₀, _, rfl⟩ := Finset.mem_image.mp hp₀_mem; set C₁ := C.rotate i₀
  have h0 : C₁.v 0 = C.v i₀ := by change C.v (0 + i₀) = _; rw [zero_add]
  have hmin1 : ∀ i, lexVal n (C₁.v 0) ≤ lexVal n (C₁.v i) := fun i ↦ by
    rw [h0, ← hp₀]; exact Finset.inf'_le _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))
  have hml1 : minLex C₁ = minLex C := by unfold minLex; simp only [C₁, verts_rotate]
  have hsum1 : (∑ i : Fin (2 * d + 4), sqIn C₁ (C₁.v i).1 (C₁.v i).2) =
      ∑ i : Fin (2 * d + 4), sqIn C (C.v i).1 (C.v i).2 := by
    simp only [C₁, sqIn_rotate]
    exact Equiv.sum_comp (Equiv.addRight i₀) (fun i ↦ sqIn C (C.v i).1 (C.v i).2)
  have hnbr : ∀ q, GridAdj (C₁.v 0) q → 0 ≤ q.1 ∧ q.1 < m ∧ 0 ≤ q.2 ∧ q.2 < n →
      lexVal n (C₁.v 0) ≤ lexVal n q →
      q = ((C₁.v 0).1, (C₁.v 0).2 + 1) ∨ q = ((C₁.v 0).1 + 1, (C₁.v 0).2) := fun q ha hbq hle ↦ by
    have hbp := C₁.inBounds 0
    rcases ha with ⟨h1, h2 | h2⟩ | ⟨h1, h2 | h2⟩
    · exact Or.inl (Prod.ext h1.symm h2.symm)
    · exfalso; have := (lexVal_lt_iff ⟨hbq.1, hbq.2.2.1, hbq.2.2.2⟩
        ⟨hbp.1, hbp.2.2.1, hbp.2.2.2⟩).mpr (Or.inr ⟨h1.symm, by omega⟩); omega
    · exact Or.inr (Prod.ext h2.symm h1.symm)
    · exfalso; have := (lexVal_lt_iff ⟨hbq.1, hbq.2.2.1, hbq.2.2.2⟩
        ⟨hbp.1, hbp.2.2.1, hbp.2.2.2⟩).mpr (Or.inl (by omega)); omega
  have hne : C₁.v 1 ≠ C₁.v (-1) := fun h ↦ fin_add_two_ne_self_cyc d 0 (by
    rw [zero_add]; have := congrArg (· + 1) (C₁.inj h); simpa using this)
  rcases hnbr _ (by simpa using C₁.adj 0) (C₁.inBounds 1) (hmin1 1) with hv1 | hv1 <;>
    rcases hnbr _ (gridAdj_symm (by simpa using C₁.adj (-1))) (C₁.inBounds (-1))
      (hmin1 (-1)) with hv2 | hv2
  · exact (hne (hv1.trans hv2.symm)).elim
  · exact ⟨C₁, hml1, hsum1, hmin1, hv1, hv2⟩
  · refine ⟨C₁.reverse, by unfold minLex; simp only [verts_reverse]; exact hml1, ?_,
      fun i ↦ by change lexVal n (C₁.v (-0)) ≤ lexVal n (C₁.v (-i)); rw [neg_zero]; exact hmin1 _,
      by change C₁.v (-1) = ((C₁.v (-0)).1, (C₁.v (-0)).2 + 1); rw [neg_zero]; exact hv2,
      by change C₁.v (-(-1)) = ((C₁.v (-0)).1 + 1, (C₁.v (-0)).2)
         rw [neg_neg, neg_zero]; exact hv1⟩
    simp only [sqIn_reverse]
    exact (Equiv.sum_comp (Equiv.neg (Fin (2 * d + 4)))
      (fun i ↦ sqIn C₁ (C₁.v i).1 (C₁.v i).2)).trans hsum1
  · exact (hne (hv1.trans hv2.symm)).elim

private theorem bipartite_parity {m n d : ℕ} (C : GridCycle m n d) (t : ℕ) (ht : t < 2 * d + 4) :
    (((C.v ⟨t, ht⟩).1 + (C.v ⟨t, ht⟩).2 : ℤ) : ZMod 2) =
      (((C.v 0).1 + (C.v 0).2 : ℤ) : ZMod 2) + (t : ZMod 2) := by
  induction t with
  | zero => simp
  | succ t ih =>
    have ht' : t < 2 * d + 4 := by omega
    have hsucc : (⟨t, ht'⟩ : Fin (2 * d + 4)) + 1 = ⟨t + 1, ht⟩ :=
      Fin.ext (by rw [Fin.val_add, fin_val_one_cyc, Nat.mod_eq_of_lt ht])
    have hstep : (((C.v ⟨t + 1, ht⟩).1 + (C.v ⟨t + 1, ht⟩).2 : ℤ) : ZMod 2) =
        (((C.v ⟨t, ht'⟩).1 + (C.v ⟨t, ht'⟩).2 : ℤ) : ZMod 2) + 1 := by
      rcases (hsucc ▸ C.adj ⟨t, ht'⟩) with ⟨h1, h2 | h2⟩ | ⟨h1, h2 | h2⟩ <;>
        (rw [← h1, ← h2]; push_cast; rw [zmod2_eq_iff]; ring_nf; exact zmod2_add_self _)
    rw [hstep, ih ht', Nat.cast_succ, add_assoc]

private theorem sqIn_eq_zero_of_lt_minRow {m n d : ℕ} (C : GridCycle m n d) {r₀ : ℤ}
    (hmin : ∀ i : Fin (2 * d + 4), r₀ ≤ (C.v i).1) {r c : ℤ} (hr : r < r₀) : sqIn C r c = 0 := by
  unfold sqIn; split_ifs
  · rfl
  · refine Finset.sum_eq_zero fun r' hr' ↦ hEdge_eq_zero_of_not_mem C (Or.inl fun h ↦ ?_)
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp h
    have := hmin i; rw [hi] at this; rw [Finset.mem_range] at hr'; omega

private theorem hEdge_split_0_L {m n d : ℕ} (C : GridCycle m n d) (r c : ℤ) :
    hEdge C r c = (if isHEdgeAt (C.v 0) (C.v 1) r c then (1 : ZMod 2) else 0) +
      (if isHEdgeAt (C.v (-1)) (C.v 0) r c then 1 else 0) +
      ∑ i ∈ finIco (2 * d + 4) 1 (2 * d + 3),
        if isHEdgeAt (C.v i) (C.v (i + 1)) r c then (1 : ZMod 2) else 0 := by
  unfold hEdge; have hL := fin_val_neg_one_cyc d
  have h01 : (0 : Fin (2 * d + 4)) ≠ -1 := fun h ↦ by
    have := congrArg Fin.val h; rw [Fin.val_zero, hL] at this; omega
  have hu : (Finset.univ : Finset (Fin (2 * d + 4))) =
      insert 0 (insert (-1) (finIco (2 * d + 4) 1 (2 * d + 3))) := by
    ext i; simp only [Finset.mem_univ, Finset.mem_insert, mem_finIco, Fin.ext_iff, Fin.val_zero,
      hL, true_iff]; omega
  conv_lhs => rw [hu]
  rw [Finset.sum_insert (by simp only [Finset.mem_insert, mem_finIco, Fin.val_zero]; rintro (h | h)
                            · exact h01 h
                            · omega),
    Finset.sum_insert (by simp only [mem_finIco, hL]; omega),
    zero_add, neg_add_cancel, ← add_assoc]

private theorem sum_sub_eq {m n d : ℕ} (C : GridCycle m n d) (a d' : ℕ)
    (hb : a + (2 * d' + 4) ≤ 2 * d + 4)
    (hcl : GridAdj (C.v ⟨a + (2 * d' + 3), by omega⟩) (C.v ⟨a, by omega⟩)) (f : ℤ × ℤ → ZMod 2) :
    (∑ i : Fin (2 * d' + 4), f ((C.sub a d' hb hcl).v i)) =
      ∑ i ∈ finIco (2 * d + 4) a (a + (2 * d' + 4)), f (C.v i) :=
  Finset.sum_bij (fun i _ ↦ ⟨a + i.1, by omega⟩) (fun i _ ↦ by rw [mem_finIco]; dsimp only; omega)
    (fun _ _ _ _ h ↦ Fin.ext (by have := congrArg Fin.val h; dsimp only at this; omega))
    (fun j hj ↦ by
      rw [mem_finIco] at hj
      exact ⟨⟨j.1 - a, by omega⟩, Finset.mem_univ _, Fin.ext (by dsimp only; omega)⟩)
    (fun _ _ ↦ rfl)

private theorem sum_sqIn_flip_sub {m n d a d' : ℕ} (C : GridCycle m n d) (ha : 1 ≤ a)
    (hb : a + (2 * d' + 4) ≤ 2 * d + 4)
    (hcl : GridAdj (C.v ⟨a + (2 * d' + 3), by omega⟩) (C.v ⟨a, by omega⟩))
    (hh : ∀ r c, hEdge (C.sub a d' hb hcl) r c =
      hEdge C r c + if c = (C.v 0).2 ∧ (r = (C.v 0).1 ∨ r = (C.v 0).1 + 1) then 1 else 0) :
    (∑ i : Fin (2 * d' + 4), sqIn (C.sub a d' hb hcl) ((C.sub a d' hb hcl).v i).1
        ((C.sub a d' hb hcl).v i).2) =
      ∑ i ∈ finIco (2 * d + 4) a (a + (2 * d' + 4)), sqIn C (C.v i).1 (C.v i).2 := by
  rw [sum_sub_eq C a d' hb hcl (fun p ↦ sqIn (C.sub a d' hb hcl) p.1 p.2)]
  refine Finset.sum_congr rfl fun i hi ↦ ?_; rw [mem_finIco] at hi
  rw [sqIn_flip (C.inBounds 0).1 hh, ite_eq_right_iff.mpr fun h ↦ by
    have := congrArg Fin.val (C.inj (Prod.ext (Prod.mk.inj h).1 (Prod.mk.inj h).2))
    rw [Fin.val_zero] at this; omega, add_zero]

private theorem sqIn_zero_chain {m n d : ℕ} (C : GridCycle m n d) (L : ℕ) (p : ℕ → ℤ × ℤ)
    (h0 : sqIn C (p 0).1 (p 0).2 = 0) (hadj : ∀ t < L, GridAdj (p t) (p (t + 1)))
    (hnot : ∀ t ≤ L, p t ∉ C.verts) : ∀ t ≤ L, sqIn C (p t).1 (p t).2 = 0 := by
  intro t; induction t with
  | zero => intro _; exact h0
  | succ t ih =>
    intro ht
    rw [← sqIn_eq_of_gridAdj_not_mem C (hadj t (by omega)) (hnot t (by omega)) (hnot (t + 1) ht),
      ih (by omega)]

private theorem hEdge_eq_one_of_mem {m n d : ℕ} (C : GridCycle m n d) {r c : ℤ}
    (i : Fin (2 * d + 4)) (hi : isHEdgeAt (C.v i) (C.v (i + 1)) r c) : hEdge C r c = 1 := by
  classical
  rw [hEdge_eq_ite_exists, ite_eq_left_iff.mpr fun h ↦ (h ⟨i, hi⟩).elim]

private theorem sum_sqIn_case1 {m n : ℕ} (C : GridCycle m n 0)
    (hv1 : C.v 1 = ((C.v 0).1, (C.v 0).2 + 1)) (hvL : C.v (-1) = ((C.v 0).1 + 1, (C.v 0).2))
    (hv2 : C.v 2 = ((C.v 0).1 + 1, (C.v 0).2 + 1)) (hsq0 : sqIn C (C.v 0).1 (C.v 0).2 = 1) :
    (∑ i : Fin 4, sqIn C (C.v i).1 (C.v i).2) = ((3 : ℕ) : ZMod 2) := by
  set r₀ := (C.v 0).1; set c₀ := (C.v 0).2
  have hsq_c1 : ∀ r' : ℤ, sqIn C r' (c₀ + 1) = 0 := fun r' ↦ by
    unfold sqIn; split_ifs
    · rfl
    · refine Finset.sum_eq_zero fun _ _ ↦ hEdge_eq_zero_of_not_mem C (Or.inr fun h ↦ ?_)
      obtain ⟨i, _, hi⟩ := Finset.mem_image.mp h
      fin_cases i
      · change (r₀, c₀) = _ at hi; rcases Prod.mk.inj hi; omega
      · change C.v 1 = _ at hi; rw [hv1] at hi; rcases Prod.mk.inj hi; omega
      · change C.v 2 = _ at hi; rw [hv2] at hi; rcases Prod.mk.inj hi; omega
      · change C.v (-1) = _ at hi; rw [hvL] at hi; rcases Prod.mk.inj hi; omega
  have hsq3 : sqIn C (r₀ + 1) c₀ = 0 := by
    have hstep := sqIn_add_prev_row C (r₀ + 1) c₀
    have hh1 := hEdge_eq_one_of_mem C 2 (Or.inr ⟨hv2, by convert hvL using 2; decide⟩)
    rw [show r₀ + 1 - 1 = r₀ by omega, hsq0, hh1] at hstep
    exact (zmod2_eq_iff _ _).mpr (by simpa [add_comm] using hstep)
  rw [Fin.sum_univ_four, show (3 : Fin 4) = -1 from rfl, hv1, hv2, hvL, hsq0, hsq_c1, hsq_c1, hsq3]
  decide

private theorem sum_sqIn_case2 {m n d' : ℕ} (C : GridCycle m n (d' + 1))
    (hminRow : ∀ i, (C.v 0).1 ≤ (C.v i).1) (hlt : ∀ i, i ≠ 0 → lexVal n (C.v 0) < lexVal n (C.v i))
    (hv1 : C.v 1 = ((C.v 0).1, (C.v 0).2 + 1)) (hvL : C.v (-1) = ((C.v 0).1 + 1, (C.v 0).2))
    (hv2 : C.v 2 = ((C.v 0).1 + 1, (C.v 0).2 + 1)) (hsq0 : sqIn C (C.v 0).1 (C.v 0).2 = 1)
    (hih : ∀ C' : GridCycle m n d', (∀ i, lexVal n (C.v 0) < lexVal n (C'.v i)) →
      (∑ i : Fin (2 * d' + 4), sqIn C' (C'.v i).1 (C'.v i).2) = ((d' + 3 : ℕ) : ZMod 2)) :
    (∑ i : Fin (2 * (d' + 1) + 4), sqIn C (C.v i).1 (C.v i).2) = ((d' + 1 + 3 : ℕ) : ZMod 2) := by
  set r₀ := (C.v 0).1; set c₀ := (C.v 0).2
  have hval1 := fin_val_one_cyc (d' + 1); have hval2 := fin_val_two_cyc (d' + 1)
  have hvalL := fin_val_neg_one_cyc (d' + 1)
  have h11 : (1 : Fin (2 * (d' + 1) + 4)) + 1 = 2 :=
    Fin.ext (by rw [Fin.val_add, hval1, hval2, Nat.mod_eq_of_lt (by omega)])
  have hL_eq : C.v ⟨2 + (2 * d' + 3), by omega⟩ = (r₀ + 1, c₀) := by
    convert hvL using 2; exact Fin.ext (by dsimp only; omega)
  have h2_eq : C.v ⟨2, by omega⟩ = (r₀ + 1, c₀ + 1) := by
    convert hv2 using 2; exact Fin.ext (by dsimp only; omega)
  have hcl : GridAdj (C.v ⟨2 + (2 * d' + 3), by omega⟩) (C.v ⟨2, by omega⟩) := by
    rw [hL_eq, h2_eq]; exact Or.inl ⟨rfl, Or.inl rfl⟩
  let C' := C.sub 2 d' (by omega) hcl
  have hh_flip : ∀ r c, hEdge C' r c =
      hEdge C r c + if c = c₀ ∧ (r = r₀ ∨ r = r₀ + 1) then (1 : ZMod 2) else 0 := fun r c ↦ by
    rw [hEdge_sub_eq, hEdge_split_0_L, finIco_split 1 2 (2 * (d' + 1) + 3) (by omega) (by omega),
      show finIco (2 * (d' + 1) + 4) 1 2 = {1} from by
        ext i; simp only [mem_finIco, Finset.mem_singleton, Fin.ext_iff, hval1]; omega,
      Finset.sum_singleton, finIco_congr rfl (show 2 + (2 * d' + 3) = 2 * (d' + 1) + 3 by omega),
      h11, show C.v 0 = (r₀, c₀) from rfl, hv1, hv2, hvL, hL_eq, h2_eq]
    simp only [isHEdgeAt_iff_e, not_isHEdgeAt_s, not_isHEdgeAt_n, ↓reduceIte, add_zero, zero_add,
      show (c = c₀ ∧ (r = r₀ ∨ r = r₀ + 1)) ↔ (r₀ = r ∧ c₀ = c) ∨ (r₀ + 1 = r ∧ c₀ = c) by omega]
    exact zmod2_flip_ite (by omega) _
  have hsq1 : sqIn C r₀ (c₀ + 1) = 0 := by
    have hstep := sqIn_add_prev_row C r₀ (c₀ + 1)
    have hprev := sqIn_eq_zero_of_lt_minRow C hminRow (c := c₀ + 1) (by omega : r₀ - 1 < r₀)
    have hh1 : hEdge C r₀ (c₀ + 1) = 0 := by
      classical
      rw [hEdge_eq_ite_exists, ite_eq_right_iff]; rintro ⟨i, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
      · have hi1 : i = 1 := C.inj (h1.trans hv1.symm); subst hi1
        rw [h11, hv2] at h2; rcases Prod.mk.inj h2; omega
      · have hi0 : i = 0 := by
          have := congrArg (· - 1) (C.inj (h2.trans hv1.symm)); simpa using this
        subst hi0; change (r₀, c₀) = _ at h1; rcases Prod.mk.inj h1; omega
    rw [hprev, add_zero, hh1] at hstep; exact hstep
  have hih' := hih C' (fun i ↦ hlt ⟨2 + i.1, by omega⟩ (fun h ↦ by
    have := congrArg Fin.val h; rw [Fin.val_zero] at this; dsimp only at this; omega))
  have hsub := sum_sqIn_flip_sub C (by omega) (by omega) hcl hh_flip
  have huniv : (Finset.univ : Finset (Fin (2 * (d' + 1) + 4))) =
      insert 0 (insert 1 (finIco (2 * (d' + 1) + 4) 2 (2 + (2 * d' + 4)))) := by
    ext i; simp only [Finset.mem_univ, Finset.mem_insert, mem_finIco, Fin.ext_iff, Fin.val_zero,
      hval1, true_iff]; omega
  rw [huniv, Finset.sum_insert (by
      simp only [Finset.mem_insert, mem_finIco, Fin.ext_iff, Fin.val_zero, hval1]; omega),
    Finset.sum_insert (by simp only [mem_finIco, hval1]; omega), ← hsub, hih', hv1, hsq0, hsq1]
  push_cast; ring

private theorem sum_sqIn_case3 {m n d' : ℕ} (C : GridCycle m n (d' + 1))
    (hlt : ∀ i, i ≠ 0 → lexVal n (C.v 0) < lexVal n (C.v i))
    (hv1 : C.v 1 = ((C.v 0).1, (C.v 0).2 + 1)) (hvL : C.v (-1) = ((C.v 0).1 + 1, (C.v 0).2))
    (hvL2 : C.v (-2) = ((C.v 0).1 + 1, (C.v 0).2 + 1)) (hsq0 : sqIn C (C.v 0).1 (C.v 0).2 = 1)
    (hih : ∀ C' : GridCycle m n d', (∀ i, lexVal n (C.v 0) < lexVal n (C'.v i)) →
      (∑ i : Fin (2 * d' + 4), sqIn C' (C'.v i).1 (C'.v i).2) = ((d' + 3 : ℕ) : ZMod 2)) :
    (∑ i : Fin (2 * (d' + 1) + 4), sqIn C (C.v i).1 (C.v i).2) = ((d' + 1 + 3 : ℕ) : ZMod 2) := by
  set r₀ := (C.v 0).1; set c₀ := (C.v 0).2
  have hval1 := fin_val_one_cyc (d' + 1); have hvalL := fin_val_neg_one_cyc (d' + 1)
  have hvalL2 := fin_val_neg_two_cyc (d' + 1)
  have hm21 : (-2 : Fin (2 * (d' + 1) + 4)) + 1 = -1 := Fin.ext (by
    rw [Fin.val_add, hvalL2, hval1, hvalL, Nat.mod_eq_of_lt (by omega)])
  have hL2_eq : C.v ⟨1 + (2 * d' + 3), by omega⟩ = (r₀ + 1, c₀ + 1) := by
    convert hvL2 using 2; exact Fin.ext (by dsimp only; omega)
  have h1_eq : C.v ⟨1, by omega⟩ = (r₀, c₀ + 1) := by
    convert hv1 using 2; exact Fin.ext (by dsimp only; omega)
  have hcl : GridAdj (C.v ⟨1 + (2 * d' + 3), by omega⟩) (C.v ⟨1, by omega⟩) := by
    rw [hL2_eq, h1_eq]; exact Or.inr ⟨rfl, Or.inr rfl⟩
  let C' := C.sub 1 d' (by omega) hcl
  have hh_flip : ∀ r c, hEdge C' r c =
      hEdge C r c + if c = c₀ ∧ (r = r₀ ∨ r = r₀ + 1) then (1 : ZMod 2) else 0 := fun r c ↦ by
    rw [hEdge_sub_eq, hEdge_split_0_L,
      finIco_split 1 (2 * (d' + 1) + 2) (2 * (d' + 1) + 3) (by omega) (by omega),
      show finIco (2 * (d' + 1) + 4) (2 * (d' + 1) + 2) (2 * (d' + 1) + 3) = {-2} from by
        ext i; simp only [mem_finIco, Finset.mem_singleton, Fin.ext_iff, hvalL2]; omega,
      Finset.sum_singleton, finIco_congr rfl (show 1 + (2 * d' + 3) = 2 * (d' + 1) + 2 by omega),
      hm21, show C.v 0 = (r₀, c₀) from rfl, hv1, hvL2, hvL, hL2_eq, h1_eq]
    simp only [isHEdgeAt_iff_e, isHEdgeAt_iff_w, not_isHEdgeAt_n, ↓reduceIte, add_zero, zero_add,
      show (c = c₀ ∧ (r = r₀ ∨ r = r₀ + 1)) ↔ (r₀ = r ∧ c₀ = c) ∨ (r₀ + 1 = r ∧ c₀ = c) by omega]
    convert zmod2_drop_ite (a := r₀ = r ∧ c₀ = c) (b := r₀ + 1 = r ∧ c₀ = c) (by omega) _ using 1
    ring
  have hsqL : sqIn C (r₀ + 1) c₀ = 0 := by
    have hstep := sqIn_add_prev_row C (r₀ + 1) c₀
    have hh1 := hEdge_eq_one_of_mem C (-2) (Or.inr ⟨hvL2, by rw [hm21]; exact hvL⟩)
    rw [show r₀ + 1 - 1 = r₀ by omega, hsq0, hh1] at hstep
    exact (zmod2_eq_iff _ _).mpr (by simpa [add_comm] using hstep)
  have hih' := hih C' (fun i ↦ hlt ⟨1 + i.1, by omega⟩ (fun h ↦ by
    have := congrArg Fin.val h; rw [Fin.val_zero] at this; dsimp only at this; omega))
  have hsub := sum_sqIn_flip_sub C (by omega) (by omega) hcl hh_flip
  have huniv : (Finset.univ : Finset (Fin (2 * (d' + 1) + 4))) =
      insert 0 (insert (-1) (finIco (2 * (d' + 1) + 4) 1 (1 + (2 * d' + 4)))) := by
    ext i; simp only [Finset.mem_univ, Finset.mem_insert, mem_finIco, Fin.ext_iff, Fin.val_zero,
      hvalL, true_iff]; omega
  rw [huniv, Finset.sum_insert (by
      simp only [Finset.mem_insert, mem_finIco, Fin.ext_iff, Fin.val_zero, hvalL]; omega),
    Finset.sum_insert (by simp only [mem_finIco, hvalL]; omega), ← hsub, hih', hvL, hsq0, hsqL]
  push_cast; ring

private theorem sum_sqIn_case4b {m n d : ℕ} (C : GridCycle m n d)
    (hminRow : ∀ i, (C.v 0).1 ≤ (C.v i).1) (hlt : ∀ i, i ≠ 0 → lexVal n (C.v 0) < lexVal n (C.v i))
    (hv1 : C.v 1 = ((C.v 0).1, (C.v 0).2 + 1)) (hvL : C.v (-1) = ((C.v 0).1 + 1, (C.v 0).2))
    (hne2 : C.v 2 ≠ ((C.v 0).1 + 1, (C.v 0).2 + 1))
    (hneL2 : C.v (-2) ≠ ((C.v 0).1 + 1, (C.v 0).2 + 1))
    (hsq0 : sqIn C (C.v 0).1 (C.v 0).2 = 1) (j : Fin (2 * d + 4))
    (hj : C.v j = ((C.v 0).1 + 1, (C.v 0).2 + 1))
    (hih : ∀ {d'} (C' : GridCycle m n d'), (∀ i, lexVal n (C.v 0) < lexVal n (C'.v i)) →
      (∑ i : Fin (2 * d' + 4), sqIn C' (C'.v i).1 (C'.v i).2) = ((d' + 3 : ℕ) : ZMod 2)) :
    (∑ i : Fin (2 * d + 4), sqIn C (C.v i).1 (C.v i).2) = ((d + 3 : ℕ) : ZMod 2) := by
  set r₀ := (C.v 0).1; set c₀ := (C.v 0).2; set q : ℤ × ℤ := (r₀ + 1, c₀ + 1)
  have hr₀_ge := (C.inBounds 0).1; have hval1 := fin_val_one_cyc d
  have hval2 := fin_val_two_cyc d; have hvalL := fin_val_neg_one_cyc d
  have hvalL2 := fin_val_neg_two_cyc d
  have hj_ne0 : j.1 ≠ 0 := fun h ↦ by
    have : j = 0 := Fin.ext h; subst this; change (r₀, c₀) = _ at hj; rcases Prod.mk.inj hj; omega
  have hj_ne1 : j.1 ≠ 1 := fun h ↦ by
    have : j = 1 := Fin.ext (by omega); subst this; rw [hv1] at hj; rcases Prod.mk.inj hj; omega
  have hj_ne2 : j.1 ≠ 2 := fun h ↦ hne2 (by convert hj using 2; exact Fin.ext (by omega))
  have hj_neL1 : j.1 ≠ 2 * d + 2 := fun h ↦ hneL2 (by convert hj using 2; exact Fin.ext (by omega))
  have hj_neL : j.1 ≠ 2 * d + 3 := fun h ↦ by
    have : j = -1 := Fin.ext (by omega); subst this; rw [hvL] at hj; rcases Prod.mk.inj hj; omega
  have hj_even : j.1 % 2 = 0 := by
    have hbp := bipartite_parity C j.1 j.2
    rw [show C.v ⟨j.1, j.2⟩ = (r₀ + 1, c₀ + 1) from hj, show C.v 0 = (r₀, c₀) from rfl,
      show (((r₀ + 1) + (c₀ + 1) : ℤ) : ZMod 2) = (((r₀ + c₀ : ℤ) : ZMod 2)) from by
        push_cast; rw [zmod2_eq_iff]; ring_nf; exact zmod2_add_self _] at hbp
    have hzero : (j.1 : ZMod 2) = 0 := by
      have h' := congrArg (· + (((r₀ + c₀ : ℤ) : ZMod 2))) hbp
      simpa only [add_comm (((r₀ + c₀ : ℤ) : ZMod 2)) (j.1 : ZMod 2), add_assoc, zmod2_add_self,
        add_zero] using h'.symm
    have := (ZMod.natCast_eq_zero_iff j.1 2).mp hzero; omega
  set d₁ := j.1 / 2 - 2; set d₂ := d - d₁ - 2
  have hj_eq : j.1 = 2 * d₁ + 4 := by omega
  have hd_sum : d₁ + d₂ + 2 = d := by omega
  have hj_mk : C.v ⟨2 * d₁ + 4, by omega⟩ = q := by
    convert hj using 2; exact Fin.ext (by dsimp only; omega)
  have h1_mk : C.v ⟨1, by omega⟩ = (r₀, c₀ + 1) := by
    convert hv1 using 2; exact Fin.ext (by dsimp only; omega)
  have hL_mk : C.v ⟨2 * d + 3, by omega⟩ = (r₀ + 1, c₀) := by
    convert hvL using 2; exact Fin.ext (by dsimp only; omega)
  have hcl1_v : C.v ⟨1 + (2 * d₁ + 3), by omega⟩ = q := by
    convert hj_mk using 2; exact Fin.ext (by dsimp only; omega)
  have hcl2_v : C.v ⟨(2 * d₁ + 4) + (2 * d₂ + 3), by omega⟩ = (r₀ + 1, c₀) := by
    convert hL_mk using 2; exact Fin.ext (by dsimp only; omega)
  have hcl1 : GridAdj (C.v ⟨1 + (2 * d₁ + 3), by omega⟩) (C.v ⟨1, by omega⟩) := by
    rw [hcl1_v, h1_mk]; exact Or.inr ⟨rfl, Or.inr rfl⟩
  have hcl2 : GridAdj (C.v ⟨(2 * d₁ + 4) + (2 * d₂ + 3), by omega⟩)
      (C.v ⟨2 * d₁ + 4, by omega⟩) := by rw [hcl2_v, hj_mk]; exact Or.inl ⟨rfl, Or.inl rfl⟩
  let C₁ := C.sub 1 d₁ (by omega) hcl1; let C₂ := C.sub (2 * d₁ + 4) d₂ (by omega) hcl2
  have hh_split : ∀ r c, hEdge C₁ r c + hEdge C₂ r c =
      hEdge C r c + if c = c₀ ∧ (r = r₀ ∨ r = r₀ + 1) then (1 : ZMod 2) else 0 := fun r c ↦ by
    rw [hEdge_sub_eq, hEdge_sub_eq, hEdge_split_0_L,
      finIco_split 1 (2 * d₁ + 4) (2 * d + 3) (by omega) (by omega), hcl1_v, hcl2_v, hj_mk, h1_mk,
      show C.v 0 = (r₀, c₀) from rfl, hv1, hvL,
      finIco_congr rfl (show 1 + (2 * d₁ + 3) = 2 * d₁ + 4 by omega),
      finIco_congr rfl (show 2 * d₁ + 4 + (2 * d₂ + 3) = 2 * d + 3 by omega)]
    simp only [q, isHEdgeAt_iff_e, not_isHEdgeAt_n, ↓reduceIte, add_zero, zero_add,
      show (c = c₀ ∧ (r = r₀ ∨ r = r₀ + 1)) ↔ (r₀ = r ∧ c₀ = c) ∨ (r₀ + 1 = r ∧ c₀ = c) by omega]
    have hf := zmod2_flip_ite (a := r₀ = r ∧ c₀ = c) (b := r₀ + 1 = r ∧ c₀ = c) (by omega)
      ((∑ i ∈ finIco (2 * d + 4) 1 (2 * d₁ + 4),
          if isHEdgeAt (C.v i) (C.v (i + 1)) r c then (1 : ZMod 2) else 0) +
       ∑ i ∈ finIco (2 * d + 4) (2 * d₁ + 4) (2 * d + 3),
          if isHEdgeAt (C.v i) (C.v (i + 1)) r c then (1 : ZMod 2) else 0)
    calc _ = (if r₀ + 1 = r ∧ c₀ = c then (1 : ZMod 2) else 0) + _ := by ring
      _ = _ := hf
      _ = _ := by ring
  have hA : ∀ t (ht : t ≤ 2 * d₁ + 2),
      sqIn C₂ (C.v ⟨1 + t, by omega⟩).1 (C.v ⟨1 + t, by omega⟩).2 = 0 := fun t ht ↦ by
    have hch := sqIn_zero_chain C₂ (2 * d₁ + 2)
      (fun s ↦ if hs : s ≤ 2 * d₁ + 2 then C.v ⟨1 + s, by omega⟩ else (0, 0))
      (by
        simp only [Nat.zero_le, ↓reduceDIte, add_zero, h1_mk]
        have hstep := sqIn_add_prev_row C₂ r₀ (c₀ + 1)
        have hprev := sqIn_eq_zero_of_lt_minRow C₂ (fun _ ↦ hminRow _) (c := c₀ + 1)
          (by omega : r₀ - 1 < r₀)
        have hnot : (r₀, c₀ + 1) ∉ C₂.verts := fun h ↦ by
          obtain ⟨b, _, hb⟩ := Finset.mem_image.mp h
          have := congrArg Fin.val (C.inj (hb.trans hv1.symm)); dsimp only at this; omega
        rw [hprev, add_zero, hEdge_eq_zero_of_not_mem C₂ (Or.inl hnot)] at hstep; exact hstep)
      (fun s hs ↦ by
        simp only [show s ≤ 2 * d₁ + 2 by omega, show s + 1 ≤ 2 * d₁ + 2 by omega, ↓reduceDIte]
        have hsucc : (⟨1 + s, by omega⟩ : Fin (2 * d + 4)) + 1 = ⟨1 + (s + 1), by omega⟩ :=
          Fin.ext (by change (1 + s + (1 : Fin (2 * d + 4)).1) % (2 * d + 4) = 1 + (s + 1)
                      rw [hval1, Nat.mod_eq_of_lt (by omega)]; omega)
        exact hsucc ▸ C.adj ⟨1 + s, by omega⟩)
      (fun s hs hmem ↦ by
        simp only [hs, ↓reduceDIte] at hmem; obtain ⟨b, _, hb⟩ := Finset.mem_image.mp hmem
        have := congrArg Fin.val (C.inj hb); dsimp only at this; omega) t ht
    simpa only [ht, ↓reduceDIte] using hch
  have hB : ∀ s (hs : s ≤ 2 * d₂ + 2),
      sqIn C₁ (C.v ⟨2 * d + 3 - s, by omega⟩).1 (C.v ⟨2 * d + 3 - s, by omega⟩).2 = 0 :=
    fun s hs ↦ by
    have hch := sqIn_zero_chain C₁ (2 * d₂ + 2)
      (fun u ↦ if hu : u ≤ 2 * d₂ + 2 then C.v ⟨2 * d + 3 - u, by omega⟩ else (0, 0))
      (by
        simp only [Nat.zero_le, ↓reduceDIte, Nat.sub_zero, hL_mk]
        have hstep1 := sqIn_add_prev_row C₁ (r₀ + 1) c₀; have hstep0 := sqIn_add_prev_row C₁ r₀ c₀
        have hprev := sqIn_eq_zero_of_lt_minRow C₁ (fun _ ↦ hminRow _) (c := c₀)
          (by omega : r₀ - 1 < r₀)
        have hnot0 : (r₀, c₀) ∉ C₁.verts := fun h ↦ by
          obtain ⟨a, _, ha⟩ := Finset.mem_image.mp h
          have := congrArg Fin.val (C.inj ha); rw [Fin.val_zero] at this; dsimp only at this; omega
        have hnot1 : (r₀ + 1, c₀) ∉ C₁.verts := fun h ↦ by
          obtain ⟨a, _, ha⟩ := Finset.mem_image.mp h
          have := congrArg Fin.val (C.inj (ha.trans hvL.symm)); dsimp only at this; omega
        rw [hprev, add_zero, hEdge_eq_zero_of_not_mem C₁ (Or.inl hnot0)] at hstep0
        rw [show r₀ + 1 - 1 = r₀ by omega, hstep0, add_zero,
          hEdge_eq_zero_of_not_mem C₁ (Or.inl hnot1)] at hstep1; exact hstep1)
      (fun u hu ↦ by
        simp only [show u ≤ 2 * d₂ + 2 by omega, show u + 1 ≤ 2 * d₂ + 2 by omega, ↓reduceDIte]
        have hsucc : (⟨2 * d + 3 - (u + 1), by omega⟩ : Fin (2 * d + 4)) + 1 =
            ⟨2 * d + 3 - u, by omega⟩ :=
          Fin.ext (by change (2 * d + 3 - (u + 1) + (1 : Fin (2 * d + 4)).1) % (2 * d + 4) =
                        2 * d + 3 - u; rw [hval1, Nat.mod_eq_of_lt (by omega)]; omega)
        exact gridAdj_symm (hsucc ▸ C.adj ⟨2 * d + 3 - (u + 1), by omega⟩))
      (fun u hu hmem ↦ by
        simp only [hu, ↓reduceDIte] at hmem; obtain ⟨a, _, ha⟩ := Finset.mem_image.mp hmem
        have := congrArg Fin.val (C.inj ha); dsimp only at this; omega) s hs
    simpa only [hs, ↓reduceDIte] using hch
  have hih1 := hih C₁ (fun a ↦ hlt ⟨1 + a.1, by omega⟩ (fun h ↦ by
    have := congrArg Fin.val h; rw [Fin.val_zero] at this; dsimp only at this; omega))
  have hih2 := hih C₂ (fun b ↦ hlt ⟨2 * d₁ + 4 + b.1, by omega⟩ (fun h ↦ by
    have := congrArg Fin.val h; rw [Fin.val_zero] at this; dsimp only at this; omega))
  have hfltj : finIco (2 * d + 4) (2 * d₁ + 4) (2 * d₁ + 5) = {j} := by
    ext i; simp only [mem_finIco, Finset.mem_singleton, Fin.ext_iff]; omega
  rw [sum_sub_eq C 1 d₁ (by omega) hcl1 (fun p ↦ sqIn C₁ p.1 p.2),
    finIco_congr rfl (show 1 + (2 * d₁ + 4) = 2 * d₁ + 5 by omega),
    finIco_split 1 (2 * d₁ + 4) (2 * d₁ + 5) (by omega) (by omega), hfltj,
    Finset.sum_singleton] at hih1
  rw [sum_sub_eq C (2 * d₁ + 4) d₂ (by omega) hcl2 (fun p ↦ sqIn C₂ p.1 p.2),
    finIco_congr rfl (show 2 * d₁ + 4 + (2 * d₂ + 4) = 2 * d + 4 by omega),
    finIco_split (2 * d₁ + 4) (2 * d₁ + 5) (2 * d + 4) (by omega) (by omega), hfltj,
    Finset.sum_singleton] at hih2
  have hsum1 : (∑ i ∈ finIco (2 * d + 4) 1 (2 * d₁ + 4), sqIn C (C.v i).1 (C.v i).2) =
      ∑ i ∈ finIco (2 * d + 4) 1 (2 * d₁ + 4), sqIn C₁ (C.v i).1 (C.v i).2 := by
    refine Finset.sum_congr rfl fun i hi ↦ ?_; rw [mem_finIco] at hi
    have hsp := sqIn_split hr₀_ge hh_split (C.v i).1 (C.v i).2
    have ha := hA (i.1 - 1) (by omega)
    rw [show (⟨1 + (i.1 - 1), by omega⟩ : Fin (2 * d + 4)) = i from
      Fin.ext (by dsimp only; omega)] at ha
    rw [ite_eq_right_iff.mpr fun h ↦ by
      have := congrArg Fin.val (C.inj (Prod.ext (Prod.mk.inj h).1 (Prod.mk.inj h).2))
      rw [Fin.val_zero] at this; omega, add_zero, ha, add_zero] at hsp; exact hsp.symm
  have hsum2 : (∑ i ∈ finIco (2 * d + 4) (2 * d₁ + 5) (2 * d + 4), sqIn C (C.v i).1 (C.v i).2) =
      ∑ i ∈ finIco (2 * d + 4) (2 * d₁ + 5) (2 * d + 4), sqIn C₂ (C.v i).1 (C.v i).2 := by
    refine Finset.sum_congr rfl fun i hi ↦ ?_; rw [mem_finIco] at hi
    have hsp := sqIn_split hr₀_ge hh_split (C.v i).1 (C.v i).2
    have hb := hB (2 * d + 3 - i.1) (by omega)
    rw [show (⟨2 * d + 3 - (2 * d + 3 - i.1), by omega⟩ : Fin (2 * d + 4)) = i from
      Fin.ext (by dsimp only; omega)] at hb
    rw [ite_eq_right_iff.mpr fun h ↦ by
      have := congrArg Fin.val (C.inj (Prod.ext (Prod.mk.inj h).1 (Prod.mk.inj h).2))
      rw [Fin.val_zero] at this; omega, add_zero, hb, zero_add] at hsp; exact hsp.symm
  have hqj : sqIn C (C.v j).1 (C.v j).2 =
      sqIn C₁ (C.v j).1 (C.v j).2 + sqIn C₂ (C.v j).1 (C.v j).2 := by
    have hsp := sqIn_split hr₀_ge hh_split (C.v j).1 (C.v j).2
    rw [ite_eq_right_iff.mpr (by rw [hj]; simp only [q, Prod.mk.injEq]; omega), add_zero] at hsp
    exact hsp.symm
  rw [show (Finset.univ : Finset (Fin (2 * d + 4))) =
        insert 0 (finIco (2 * d + 4) 1 (2 * d + 4)) from by
      ext i; simp only [Finset.mem_univ, Finset.mem_insert, mem_finIco, Fin.ext_iff, Fin.val_zero,
        true_iff]; omega,
    Finset.sum_insert (by simp only [mem_finIco, Fin.val_zero]; omega),
    finIco_split 1 (2 * d₁ + 4) (2 * d + 4) (by omega) (by omega),
    finIco_split (2 * d₁ + 4) (2 * d₁ + 5) (2 * d + 4) (by omega) (by omega),
    hfltj, Finset.sum_singleton, hsq0, hsum1, hsum2, hqj]
  set s1 := ∑ i ∈ finIco (2 * d + 4) 1 (2 * d₁ + 4), sqIn C₁ (C.v i).1 (C.v i).2
  set s2 := ∑ i ∈ finIco (2 * d + 4) (2 * d₁ + 5) (2 * d + 4), sqIn C₂ (C.v i).1 (C.v i).2
  have hre : (1 : ZMod 2) + (s1 + (sqIn C₁ (C.v j).1 (C.v j).2 + sqIn C₂ (C.v j).1 (C.v j).2 +
      s2)) = 1 + (s1 + sqIn C₁ (C.v j).1 (C.v j).2) + (sqIn C₂ (C.v j).1 (C.v j).2 + s2) := by ring
  rw [hre, hih1, hih2, ← hd_sum]; push_cast; rw [zmod2_eq_iff]; ring_nf; exact zmod2_add_self _

private theorem sum_sqIn_case4a {m n d : ℕ} (C : GridCycle m n d)
    (hlt : ∀ i, i ≠ 0 → lexVal n (C.v 0) < lexVal n (C.v i))
    (hv1 : C.v 1 = ((C.v 0).1, (C.v 0).2 + 1)) (hvL : C.v (-1) = ((C.v 0).1 + 1, (C.v 0).2))
    (hsq0 : sqIn C (C.v 0).1 (C.v 0).2 = 1) (hq_mem : ((C.v 0).1 + 1, (C.v 0).2 + 1) ∉ C.verts)
    (hih : ∀ C' : GridCycle m n d, (∀ i, lexVal n (C.v 0) < lexVal n (C'.v i)) →
      (∑ i : Fin (2 * d + 4), sqIn C' (C'.v i).1 (C'.v i).2) = ((d + 3 : ℕ) : ZMod 2)) :
    (∑ i : Fin (2 * d + 4), sqIn C (C.v i).1 (C.v i).2) = ((d + 3 : ℕ) : ZMod 2) := by
  set r₀ := (C.v 0).1; set c₀ := (C.v 0).2; set q : ℤ × ℤ := (r₀ + 1, c₀ + 1)
  have hbp₀ := C.inBounds 0; have hbv1 := C.inBounds 1; have hbvL := C.inBounds (-1)
  have hr₀_ge := hbp₀.1; have hr₀_lt : r₀ + 1 < m := by rw [hvL] at hbvL; exact hbvL.2.1
  have hc₀_lt : c₀ + 1 < n := by rw [hv1] at hbv1; exact hbv1.2.2.2
  have hval1 := fin_val_one_cyc d; have hvalL := fin_val_neg_one_cyc d
  have h1_ne0 : (1 : Fin (2 * d + 4)) ≠ 0 := fun h ↦ by
    have := congrArg Fin.val h; rw [hval1, Fin.val_zero] at this; omega
  have hL_ne0 : (-1 : Fin (2 * d + 4)) ≠ 0 := fun h ↦ by
    have := congrArg Fin.val h; rw [hvalL, Fin.val_zero] at this; omega
  let C' : GridCycle m n d :=
    { v := fun i ↦ if i = 0 then q else C.v i
      inj := fun a b h ↦ by
        dsimp only at h; split_ifs at h with ha hb hb
        · exact ha.trans hb.symm
        · exact (hq_mem (Finset.mem_image.mpr ⟨b, Finset.mem_univ _, h.symm⟩)).elim
        · exact (hq_mem (Finset.mem_image.mpr ⟨a, Finset.mem_univ _, h⟩)).elim
        · exact C.inj h
      adj := fun i ↦ by
        by_cases hi0 : i = 0
        · subst hi0; simp only [↓reduceIte, zero_add, h1_ne0, hv1, q]
          exact Or.inr ⟨rfl, Or.inr rfl⟩
        · by_cases hiL : i = -1
          · subst hiL; simp only [hi0, ↓reduceIte, neg_add_cancel, hvL, q]
            exact Or.inl ⟨rfl, Or.inl rfl⟩
          · have hn : i + 1 ≠ 0 := fun h ↦ hiL (by have := congrArg (· - 1) h; simpa using this)
            simp only [hi0, hn, ↓reduceIte]; exact C.adj i
      inBounds := fun i ↦ by
        by_cases hi : i = 0
        · simp only [hi, ↓reduceIte, q]; exact ⟨by omega, hr₀_lt, by omega, hc₀_lt⟩
        · simp only [hi, ↓reduceIte]; exact C.inBounds i }
  have hC'0 : C'.v 0 = q := by simp [C']
  have hC'1 : C'.v 1 = (r₀, c₀ + 1) := by simp [C', h1_ne0, hv1]
  have hC'L : C'.v (-1) = (r₀ + 1, c₀) := by simp [C', hL_ne0, hvL]
  have hh_flip : ∀ r c, hEdge C' r c =
      hEdge C r c + if c = c₀ ∧ (r = r₀ ∨ r = r₀ + 1) then (1 : ZMod 2) else 0 := fun r c ↦ by
    rw [hEdge_split_0_L C', hEdge_split_0_L C]
    have hmid : (∑ i ∈ finIco (2 * d + 4) 1 (2 * d + 3),
          if isHEdgeAt (C'.v i) (C'.v (i + 1)) r c then (1 : ZMod 2) else 0) =
        ∑ i ∈ finIco (2 * d + 4) 1 (2 * d + 3),
          if isHEdgeAt (C.v i) (C.v (i + 1)) r c then (1 : ZMod 2) else 0 := by
      refine Finset.sum_congr rfl fun i hi ↦ ?_; rw [mem_finIco] at hi
      have hi0 : i ≠ 0 := fun h ↦ by have := congrArg Fin.val h; rw [Fin.val_zero] at this; omega
      have hin : i + 1 ≠ 0 := fun h ↦ by
        have := congrArg Fin.val h
        rw [Fin.val_add, hval1, Nat.mod_eq_of_lt (by omega), Fin.val_zero] at this; omega
      simp [C', hi0, hin]
    rw [hmid, hC'0, hC'1, hC'L, show C.v 0 = (r₀, c₀) from rfl, hv1, hvL]
    simp only [q, isHEdgeAt_iff_e, not_isHEdgeAt_n, ↓reduceIte, add_zero, zero_add,
      show (c = c₀ ∧ (r = r₀ ∨ r = r₀ + 1)) ↔ (r₀ = r ∧ c₀ = c) ∨ (r₀ + 1 = r ∧ c₀ = c) by omega]
    exact zmod2_flip_ite (by omega) _
  have hsqq : sqIn C (r₀ + 1) (c₀ + 1) = 1 := by
    have h1 := sqIn_add_prev_row C (r₀ + 1) c₀
    rw [show r₀ + 1 - 1 = r₀ by omega, hsq0, hEdge_eq_zero_of_not_mem C (Or.inr hq_mem)] at h1
    have h2 := sqIn_add_prev_col C (r₀ + 1) (c₀ + 1)
    rw [show c₀ + 1 - 1 = c₀ by omega, (zmod2_eq_iff _ _).mpr h1,
      vEdge_eq_zero_of_not_mem C (Or.inl hq_mem)] at h2
    exact (zmod2_eq_iff _ _).mpr h2
  have hih' := hih C' (fun i ↦ by
    change lexVal n (C.v 0) < lexVal n (if i = 0 then q else C.v i)
    split_ifs with hi
    · exact (lexVal_lt_iff ⟨hr₀_ge, hbp₀.2.2.1, hbp₀.2.2.2⟩
        ⟨by simp only [q]; omega, by simp only [q]; omega, by simp only [q]; omega⟩).mpr
        (Or.inl (by simp only [q]; omega))
    · exact hlt i hi)
  rw [← hih', ← Finset.add_sum_erase _ (fun i : Fin (2 * d + 4) ↦ sqIn C (C.v i).1 (C.v i).2)
      (Finset.mem_univ 0),
    ← Finset.add_sum_erase _ (fun i : Fin (2 * d + 4) ↦ sqIn C' (C'.v i).1 (C'.v i).2)
      (Finset.mem_univ 0)]
  congr 1
  · rw [hC'0, sqIn_flip hr₀_ge hh_flip,
      ite_eq_right_iff.mpr (by simp only [q, Prod.mk.injEq]; omega), add_zero, hsq0, hsqq]
  · refine Finset.sum_congr rfl fun i hi ↦ ?_; have hi0 : i ≠ 0 := (Finset.mem_erase.mp hi).1
    rw [show C'.v i = C.v i from by simp [C', hi0], sqIn_flip hr₀_ge hh_flip,
      ite_eq_right_iff.mpr fun h ↦ (hi0
        (C.inj (Prod.ext (Prod.mk.inj h).1 (Prod.mk.inj h).2))).elim, add_zero]

private theorem sum_sqIn_vertices_aux {m n : ℕ} :
    ∀ μ : ℕ, ∀ {d : ℕ} (C : GridCycle m n d), m * n - minLex C ≤ μ →
      (∑ i : Fin (2 * d + 4), sqIn C (C.v i).1 (C.v i).2) = ((d + 3 : ℕ) : ZMod 2) := by
  intro μ; induction μ with
  | zero => intro d C hμ; have := minLex_lt_mul C; omega
  | succ μ ih =>
    intro d C₀ hμ₀
    obtain ⟨C, hmlEq, hsumEq, hmin, hv1, hvL⟩ := exists_normalized C₀; rw [← hsumEq]
    have hμ : m * n - minLex C ≤ μ + 1 := hmlEq ▸ hμ₀; have hbp₀ := C.inBounds 0
    have hmin_eq : minLex C = lexVal n (C.v 0) := le_antisymm
      (Finset.inf'_le _ (Finset.mem_image_of_mem _ (Finset.mem_univ _)))
      (Finset.le_inf' _ _ fun p hp ↦ by obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hp; exact hmin i)
    have hminRow : ∀ i, (C.v 0).1 ≤ (C.v i).1 := fun i ↦ by
      by_contra hlt; have hb := C.inBounds i
      have := (lexVal_lt_iff ⟨hb.1, hb.2.2.1, hb.2.2.2⟩ ⟨hbp₀.1, hbp₀.2.2.1, hbp₀.2.2.2⟩).mpr
        (Or.inl (by omega))
      have := hmin i; omega
    have hlt_lex : ∀ i, i ≠ 0 → lexVal n (C.v 0) < lexVal n (C.v i) := fun i hne ↦
      lt_of_le_of_ne (hmin i) fun heq ↦ by
        have hb := C.inBounds i
        exact hne (C.inj ((lexVal_eq_iff ⟨hbp₀.1, hbp₀.2.2.1, hbp₀.2.2.2⟩
          ⟨hb.1, hb.2.2.1, hb.2.2.2⟩).mp heq).symm)
    have hsq0 : sqIn C (C.v 0).1 (C.v 0).2 = 1 := by
      have hstep := sqIn_add_prev_row C (C.v 0).1 (C.v 0).2
      have hprev := sqIn_eq_zero_of_lt_minRow C hminRow (c := (C.v 0).2)
        (by omega : (C.v 0).1 - 1 < (C.v 0).1)
      have hh0 := hEdge_eq_one_of_mem C 0 (Or.inl ⟨rfl, by simpa using hv1⟩)
      rw [hprev, add_zero, hh0] at hstep; exact hstep
    have hih : ∀ {d'} (C' : GridCycle m n d'), (∀ i, lexVal n (C.v 0) < lexVal n (C'.v i)) →
        (∑ i : Fin (2 * d' + 4), sqIn C' (C'.v i).1 (C'.v i).2) = ((d' + 3 : ℕ) : ZMod 2) :=
      fun C' hgt ↦ ih C' (by
        have hml : lexVal n (C.v 0) < minLex C' := by
          obtain ⟨p, hp, hpeq⟩ := Finset.exists_mem_eq_inf'
            (s := C'.verts) ⟨C'.v 0, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩ (lexVal n)
          obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hp
          rw [show minLex C' = lexVal n (C'.v i) from hpeq]; exact hgt i
        have hltm := minLex_lt_mul C; omega)
    by_cases hv2 : C.v 2 = ((C.v 0).1 + 1, (C.v 0).2 + 1)
    · cases d with
      | zero => exact sum_sqIn_case1 C hv1 hvL hv2 hsq0
      | succ d' => exact sum_sqIn_case2 C hminRow hlt_lex hv1 hvL hv2 hsq0 (fun C' h ↦ hih C' h)
    · by_cases hvL2 : C.v (-2) = ((C.v 0).1 + 1, (C.v 0).2 + 1)
      · cases d with
        | zero => exfalso; exact hv2 (by convert hvL2 using 2; decide)
        | succ d' => exact sum_sqIn_case3 C hlt_lex hv1 hvL hvL2 hsq0 (fun C' h ↦ hih C' h)
      · by_cases hq : ((C.v 0).1 + 1, (C.v 0).2 + 1) ∈ C.verts
        · obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hq
          exact sum_sqIn_case4b C hminRow hlt_lex hv1 hvL hv2 hvL2 hsq0 j hj (fun C' h ↦ hih C' h)
        · exact sum_sqIn_case4a C hlt_lex hv1 hvL hsq0 hq (fun C' h ↦ hih C' h)

private theorem sum_sqIn_vertices {m n d : ℕ} (C : GridCycle m n d) :
    (∑ i : Fin (2 * d + 4), sqIn C (C.v i).1 (C.v i).2) = ((d + 3 : ℕ) : ZMod 2) :=
  sum_sqIn_vertices_aux (m * n - minLex C) C le_rfl

private theorem rectGridGraph_adj_to_gridAdj {m n : ℕ} {a b : Fin m × Fin n}
    (h : (Combinatorics.Grid.rectGridGraph m n).Adj a b) :
    GridAdj ((a.1.1 : ℤ), (a.2.1 : ℤ)) ((b.1.1 : ℤ), (b.2.1 : ℤ)) := by
  rcases Combinatorics.Grid.rectGridGraph_adj_iff.mp h with ⟨h1, h2 | h2⟩ | ⟨h1, h2 | h2⟩
  · exact Or.inl ⟨congrArg (fun x : Fin m ↦ (x.1 : ℤ)) h1, Or.inl (by omega)⟩
  · exact Or.inl ⟨congrArg (fun x : Fin m ↦ (x.1 : ℤ)) h1, Or.inr (by omega)⟩
  · exact Or.inr ⟨congrArg (fun x : Fin n ↦ (x.1 : ℤ)) h1, Or.inl (by omega)⟩
  · exact Or.inr ⟨congrArg (fun x : Fin n ↦ (x.1 : ℤ)) h1, Or.inr (by omega)⟩

private theorem sum_row_isHEdgeAt_eq {m n : ℕ} (a b : Fin m × Fin n)
    (h : (Combinatorics.Grid.rectGridGraph m n).Adj a b) :
    (∑ r ∈ Finset.range m, ∑ c ∈ Finset.range n,
      (r : ZMod 2) * if isHEdgeAt ((a.1.1 : ℤ), (a.2.1 : ℤ))
        ((b.1.1 : ℤ), (b.2.1 : ℤ)) (r : ℤ) (c : ℤ) then (1 : ZMod 2) else 0) =
      if a.1 = b.1 then (a.1.1 : ZMod 2) else 0 := by
  have hpick : ∀ (r₀ : Fin m) (c₀ : Fin n), (∑ r ∈ Finset.range m, ∑ c ∈ Finset.range n,
      (r : ZMod 2) * if (r₀.1 : ℤ) = r ∧ (c₀.1 : ℤ) = c then (1 : ZMod 2) else 0) =
      (r₀.1 : ZMod 2) := fun r₀ c₀ ↦ by
    rw [Finset.sum_eq_single r₀.1 (fun _ _ hne ↦ Finset.sum_eq_zero fun _ _ ↦ by
          rw [ite_eq_right_iff.mpr (by omega), mul_zero])
        (fun g ↦ (g (Finset.mem_range.mpr r₀.2)).elim),
      Finset.sum_eq_single c₀.1 (fun _ _ hne ↦ by rw [ite_eq_right_iff.mpr (by omega), mul_zero])
        (fun g ↦ (g (Finset.mem_range.mpr c₀.2)).elim)]; simp
  rcases Combinatorics.Grid.rectGridGraph_adj_iff.mp h with ⟨h1, h2 | h2⟩ | ⟨h1, h2 | h2⟩
  · have hb : ((b.1.1 : ℤ), (b.2.1 : ℤ)) = ((a.1.1 : ℤ), (a.2.1 : ℤ) + 1) :=
      Prod.ext (congrArg (fun x : Fin m ↦ (x.1 : ℤ)) h1.symm) (by omega)
    simp_rw [ite_eq_left_iff.mpr fun g ↦ (g h1).elim, hb, isHEdgeAt_iff_e]; exact hpick a.1 a.2
  · have ha : ((a.1.1 : ℤ), (a.2.1 : ℤ)) = ((b.1.1 : ℤ), (b.2.1 : ℤ) + 1) :=
      Prod.ext (congrArg (fun x : Fin m ↦ (x.1 : ℤ)) h1) (by omega)
    simp_rw [ite_eq_left_iff.mpr fun g ↦ (g h1).elim, ha, isHEdgeAt_iff_w, h1]; exact hpick b.1 b.2
  · have hne : a.1 ≠ b.1 := fun g ↦ by have := congrArg Fin.val g; omega
    have hb : ((b.1.1 : ℤ), (b.2.1 : ℤ)) = ((a.1.1 : ℤ) + 1, (a.2.1 : ℤ)) :=
      Prod.ext (by omega) (congrArg (fun x : Fin n ↦ (x.1 : ℤ)) h1.symm)
    simp [hne, hb, not_isHEdgeAt_s]
  · have hne : a.1 ≠ b.1 := fun g ↦ by have := congrArg Fin.val g; omega
    have ha : ((a.1.1 : ℤ), (a.2.1 : ℤ)) = ((b.1.1 : ℤ) + 1, (b.2.1 : ℤ)) :=
      Prod.ext (by omega) (congrArg (fun x : Fin n ↦ (x.1 : ℤ)) h1)
    simp [hne, ha, not_isHEdgeAt_n]

private theorem sign_prod_eq {m n d k : ℕ} (hk : 2 ≤ k) (u : Fin (2 * k) → Fin m × Fin n)
    (C : GridCycle m n d) (hCd : 2 * d + 4 = 2 * k)
    (hCv : ∀ i : Fin (2 * k), C.v (finCongr hCd.symm i) = (((u i).1.1 : ℤ), ((u i).2.1 : ℤ)))
    (hadj : ∀ i : Fin (2 * k),
      (Combinatorics.Grid.rectGridGraph m n).Adj (u i)
        (u ⟨(i.1 + 1) % (2 * k), Nat.mod_lt _ (by omega)⟩)) :
    (∏ i : Fin (2 * k),
        gridKasteleynSign m n (u i) (u ⟨(i.1 + 1) % (2 * k), Nat.mod_lt _ (by omega)⟩)) =
      (-1 : ℤ) ^ k *
        zmod2Sign (∑ r ∈ Finset.range m, ∑ c ∈ Finset.range n, sqIn C (r : ℤ) (c : ℤ)) := by
  let _ : NeZero (2 * k) := ⟨by omega⟩
  have hval1 : (1 : Fin (2 * k)).1 = 1 := by
    change 1 % (2 * k) = 1; exact Nat.mod_eq_of_lt (by omega)
  have hnext : ∀ i : Fin (2 * k),
      (⟨(i.1 + 1) % (2 * k), Nat.mod_lt _ (by omega)⟩ : Fin (2 * k)) = i + 1 := fun i ↦
    Fin.ext (by rw [Fin.val_add, hval1])
  simp_rw [hnext] at hadj ⊢
  let dirNeg : Fin (2 * k) → Bool := fun i ↦
    decide (((u (i + 1)).1.1 + 1 = (u i).1.1) ∨ ((u (i + 1)).2.1 + 1 = (u i).2.1))
  let isHoriz : Fin (2 * k) → Bool := fun i ↦ decide ((u i).1 = (u (i + 1)).1)
  have hfac : ∀ i : Fin (2 * k), gridKasteleynSign m n (u i) (u (i + 1)) =
      (if dirNeg i then (-1 : ℤ) else 1) * (if isHoriz i then (-1 : ℤ) ^ (u i).1.1 else 1) :=
    fun i ↦ by
      rw [gridKasteleynSign_apply]
      rcases Combinatorics.Grid.rectGridGraph_adj_iff.mp (hadj i) with
        ⟨h1, h2 | h2⟩ | ⟨h1, h2 | h2⟩
      · have hne2 : (u i).2 ≠ (u (i + 1)).2 := fun h ↦ by have := congrArg Fin.val h; omega
        have hdn : dirNeg i = false := by
          simp only [dirNeg, decide_eq_false_iff_not]; rw [h1]; omega
        simp [hne2, h1, h2, hdn, isHoriz]
      · have hne2 : (u i).2 ≠ (u (i + 1)).2 := fun h ↦ by have := congrArg Fin.val h; omega
        have hdn : dirNeg i = true := by simp only [dirNeg, decide_eq_true_eq]; exact Or.inr h2
        simp [hne2, h1, h2, show ¬ (u i).2.1 + 1 = (u (i + 1)).2.1 by omega, hdn, isHoriz]
      · have hne1 : (u i).1 ≠ (u (i + 1)).1 := fun h ↦ by have := congrArg Fin.val h; omega
        have hdn : dirNeg i = false := by
          simp only [dirNeg, decide_eq_false_iff_not]; rw [h1]; omega
        simp [h1, h2, hdn, isHoriz, hne1]
      · have hne1 : (u i).1 ≠ (u (i + 1)).1 := fun h ↦ by have := congrArg Fin.val h; omega
        have hdn : dirNeg i = true := by simp only [dirNeg, decide_eq_true_eq]; exact Or.inl h2
        simp [h1, h2, show ¬ (u i).1.1 + 1 = (u (i + 1)).1.1 by omega, hdn, isHoriz, hne1]
  simp_rw [hfac, Finset.prod_mul_distrib]; congr 1
  · set P := Finset.univ.filter (fun i : Fin (2 * k) ↦ dirNeg i = true)
    have hdelta : ∀ i : Fin (2 * k),
        (((u (i + 1)).1.1 : ℤ) + (u (i + 1)).2.1) - (((u i).1.1 : ℤ) + (u i).2.1) =
          if dirNeg i then -1 else 1 := fun i ↦ by
      rcases Combinatorics.Grid.rectGridGraph_adj_iff.mp (hadj i) with
        ⟨h1, h2 | h2⟩ | ⟨h1, h2 | h2⟩ <;>
        (simp only [dirNeg, decide_eq_true_eq]; split_ifs <;> (rw [h1] at *; omega))
    have hsum0 : (∑ i : Fin (2 * k), if dirNeg i then (-1 : ℤ) else 1) = 0 := by
      simp_rw [← hdelta, Finset.sum_sub_distrib]
      have hrot : (∑ i : Fin (2 * k), (((u (i + 1)).1.1 : ℤ) + (u (i + 1)).2.1)) =
          ∑ i : Fin (2 * k), (((u i).1.1 : ℤ) + (u i).2.1) :=
        Equiv.sum_comp (Equiv.addRight (1 : Fin (2 * k))) (fun i ↦ ((u i).1.1 : ℤ) + (u i).2.1)
      rw [hrot, sub_self]
    let Q := Finset.univ.filter (fun i : Fin (2 * k) ↦ ¬ dirNeg i = true)
    rw [← Finset.sum_filter_add_sum_filter_not (s := Finset.univ)
      (p := fun i : Fin (2 * k) ↦ dirNeg i = true)] at hsum0
    have h1 : (∑ i ∈ P, if dirNeg i = true then (-1 : ℤ) else 1) = -(P.card : ℤ) := by
      rw [Finset.sum_congr rfl fun i hi ↦ ite_eq_left_iff.mpr fun h ↦
        (h (Finset.mem_filter.mp hi).2).elim, Finset.sum_const, nsmul_eq_mul, mul_neg_one]
    have h2 : (∑ i ∈ Q, if dirNeg i = true then (-1 : ℤ) else 1) = (Q.card : ℤ) := by
      rw [Finset.sum_congr rfl fun i hi ↦ ite_eq_right_iff.mpr fun h ↦
        ((Finset.mem_filter.mp hi).2 h).elim, Finset.sum_const, nsmul_eq_mul, mul_one]
    have htot : P.card + Q.card = 2 * k := by
      rw [Finset.card_filter_add_card_filter_not, Finset.card_univ, Fintype.card_fin]
    have hcard : P.card = k := by rw [h1, h2] at hsum0; omega
    rw [← Finset.prod_filter_mul_prod_filter_not (s := Finset.univ)
      (p := fun i : Fin (2 * k) ↦ dirNeg i = true)]
    change (∏ i ∈ P, if dirNeg i = true then (-1 : ℤ) else 1) *
      (∏ i ∈ Q, if dirNeg i = true then (-1 : ℤ) else 1) = (-1 : ℤ) ^ k
    rw [Finset.prod_congr rfl fun i hi ↦ ite_eq_left_iff.mpr fun h ↦
        (h (Finset.mem_filter.mp hi).2).elim, Finset.prod_const, hcard,
      Finset.prod_eq_one fun i hi ↦ ite_eq_right_iff.mpr fun h ↦
        ((Finset.mem_filter.mp hi).2 h).elim, mul_one]
  · rw [sum_sqIn_eq_sum_row_hEdge]; unfold hEdge; simp_rw [Finset.mul_sum, zmod2Sign_sum]
    rw [Finset.prod_comm]; simp_rw [Finset.prod_comm (s := Finset.range n)]; rw [Finset.prod_comm]
    let eC : Fin (2 * k) ≃ Fin (2 * d + 4) := finCongr hCd.symm
    refine Fintype.prod_equiv eC _ _ fun i ↦ ?_; simp_rw [← zmod2Sign_sum]
    have hstep : C.v (eC i + 1) = (((u (i + 1)).1.1 : ℤ), ((u (i + 1)).2.1 : ℤ)) := by
      have h := hCv (i + 1); convert h using 2; apply Fin.ext
      change (i.1 + (1 : Fin (2 * d + 4)).1) % (2 * d + 4) = (i.1 + (1 : Fin (2 * k)).1) % (2 * k)
      rw [fin_val_one_cyc, hval1, hCd]
    rw [hstep, hCv i, sum_row_isHEdgeAt_eq (u i) (u (i + 1)) (hadj i)]
    by_cases heq : (u i).1 = (u (i + 1)).1
    · simp [isHoriz, heq, zmod2Sign_natCast]
    · simp [isHoriz, heq, zmod2Sign]
end GridPfaffianProof

/-- The alternating-row sign assignment `gridKasteleynSign` is a Pfaffian orientation of the
`m × n` rectangular grid graph `Combinatorics.Grid.rectGridGraph m n`. -/
theorem isPfaffianOrientation_rectGridGraph (m n : ℕ) :
    IsPfaffianOrientation (Combinatorics.Grid.rectGridGraph m n) (gridKasteleynSign m n) := by
  rw [isPfaffianOrientation_iff]
  refine ⟨isSkewOrientation_gridKasteleynSign m n, fun {k} hk u hu ↦ ?_⟩
  obtain ⟨M, hM, hM_even⟩ := hu.exists_perfectMatching
  have hCd : 2 * (k - 2) + 4 = 2 * k := by omega
  let C : GridCycle m n (k - 2) :=
    { v := fun i ↦ ((u (finCongr hCd i)).1.1, (u (finCongr hCd i)).2.1)
      inj := fun _ _ h ↦ by
        rcases Prod.mk.inj h; exact (finCongr hCd).injective (hu.injective
          (Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))))
      adj := fun i ↦ by
        have hstep : finCongr hCd (i + 1) =
            ⟨((finCongr hCd i).1 + 1) % (2 * k), Nat.mod_lt _ (by omega)⟩ := Fin.ext (by
          have hi : (i + 1).1 = (i.1 + 1) % (2 * (k - 2) + 4) := by
            rw [Fin.val_add, fin_val_one_cyc]
          change (i + 1).1 = (i.1 + 1) % (2 * k); rw [hi]; exact congrArg ((i.1 + 1) % ·) hCd)
        rw [hstep]; exact rectGridGraph_adj_to_gridAdj (hu.adj (finCongr hCd i))
      inBounds := fun _ ↦ ⟨Nat.cast_nonneg _, Nat.cast_lt.mpr (u _).1.2,
        Nat.cast_nonneg _, Nat.cast_lt.mpr (u _).2.2⟩ }
  rw [sign_prod_eq hk u C hCd (fun i ↦ by dsimp [C]; simp) hu.adj]
  classical
  let pm := @SimpleGraph.Subgraph.isPerfectMatching_iff (Fin m × Fin n)
    (Combinatorics.Grid.rectGridGraph m n)
  let f : Fin m × Fin n → Fin m × Fin n := fun p ↦ Classical.choose (pm.mp hM p).exists
  have hf_adj : ∀ p, M.Adj p (f p) := fun p ↦ Classical.choose_spec (pm.mp hM p).exists
  have hf_inv : ∀ p, f (f p) = p := fun p ↦
    ((pm.mp hM (f p)).unique (M.symm.symm _ _ (hf_adj p)) (hf_adj (f p))).symm
  have hf_ne : ∀ p, f p ≠ p := fun p h ↦ by
    have ha := M.adj_sub (hf_adj p); rw [h] at ha
    exact (Combinatorics.Grid.rectGridGraph m n).loopless.irrefl p ha
  let S : Finset (Fin m × Fin n) := Finset.univ.image u
  have hf_memS : ∀ p, p ∈ S → f p ∈ S := fun p hp ↦ by
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hp
    rcases Nat.even_or_odd i.1 with ⟨a, ha⟩ | ⟨a, ha⟩
    · have h1 : u i = u ⟨2 * a, by omega⟩ := congrArg u (Fin.ext (by dsimp only; omega))
      rw [(pm.mp hM (u i)).unique (hf_adj (u i)) (h1 ▸ hM_even ⟨a, by omega⟩)]
      exact Finset.mem_image_of_mem u (Finset.mem_univ _)
    · have h1 : u i = u ⟨2 * a + 1, by omega⟩ := congrArg u (Fin.ext (by dsimp only; omega))
      rw [(pm.mp hM (u i)).unique (hf_adj (u i)) (h1 ▸ M.symm.symm _ _ (hM_even ⟨a, by omega⟩))]
      exact Finset.mem_image_of_mem u (Finset.mem_univ _)
  have hf_notS : ∀ p, p ∉ S → f p ∉ S := fun p hp hfp ↦ hp (hf_inv p ▸ hf_memS (f p) hfp)
  let g : Fin m × Fin n → ZMod 2 := fun p ↦ sqIn C (p.1.1 : ℤ) (p.2.1 : ℤ)
  have hsum_all : (∑ r ∈ Finset.range m, ∑ c ∈ Finset.range n, sqIn C (r : ℤ) (c : ℤ)) =
      ∑ p : Fin m × Fin n, g p := by
    rw [Fintype.sum_prod_type]
    trans ∑ r : Fin m, ∑ c ∈ Finset.range n, sqIn C (r.1 : ℤ) (c : ℤ)
    · exact (Fin.sum_univ_eq_sum_range (fun r ↦ ∑ c ∈ Finset.range n,
        sqIn C (r : ℤ) (c : ℤ)) m).symm
    · exact Finset.sum_congr rfl fun r _ ↦
        (Fin.sum_univ_eq_sum_range (fun c ↦ sqIn C (r.1 : ℤ) (c : ℤ)) n).symm
  have hsum_S : (∑ p ∈ S, g p) = ((k + 1 : ℕ) : ZMod 2) := by
    rw [Finset.sum_image (fun a _ b _ h ↦ hu.injective h),
      show ((k + 1 : ℕ) : ZMod 2) = (((k - 2) + 3 : ℕ) : ZMod 2) by congr 1; omega,
      ← sum_sqIn_vertices C]
    exact Fintype.sum_equiv (finCongr hCd.symm) _ _ fun i ↦ by dsimp [C, g]; simp
  have hsum_Sc : (∑ p ∈ Finset.univ.filter (fun p ↦ p ∉ S), g p) = 0 := by
    let idx : Fin m × Fin n → ℕ := fun p ↦ p.1.1 * n + p.2.1
    have hidx_inj : Function.Injective idx := fun a b h ↦ by
      have ha2 := a.2.2; have hb2 := b.2.2; dsimp only [idx] at h
      have h1 : a.1.1 = b.1.1 := by
        by_contra hne; rcases lt_or_gt_of_ne hne with hlt | hgt
        · have := Nat.mul_le_mul_right n (show a.1.1 + 1 ≤ b.1.1 by omega); nlinarith
        · have := Nat.mul_le_mul_right n (show b.1.1 + 1 ≤ a.1.1 by omega); nlinarith
      exact Prod.ext (Fin.ext h1) (Fin.ext (by rw [h1] at h; omega))
    let T := Finset.univ.filter (fun p : Fin m × Fin n ↦ p ∉ S)
    rw [← Finset.sum_filter_add_sum_filter_not (s := T) (p := fun p ↦ idx p < idx (f p))]
    have hnotC : ∀ p ∉ S, ((p.1.1 : ℤ), (p.2.1 : ℤ)) ∉ C.verts := fun p hp h ↦ by
      obtain ⟨i, _, hi⟩ := Finset.mem_image.mp h; rcases Prod.mk.inj hi
      exact hp (Finset.mem_image.mpr ⟨finCongr hCd i, Finset.mem_univ _,
        Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))⟩)
    have hpair : (∑ p ∈ T.filter (fun p ↦ ¬ idx p < idx (f p)), g p) =
        ∑ p ∈ T.filter (fun p ↦ idx p < idx (f p)), g p :=
      (Finset.sum_bij (fun p _ ↦ f p)
        (fun p hp ↦ by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, T] at hp ⊢
          exact ⟨hf_notS p hp.1, by rw [hf_inv]; omega⟩)
        (fun _ _ _ _ h ↦ by have := congrArg f h; rwa [hf_inv, hf_inv] at this)
        (fun q hq ↦ by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, T] at hq
          have hne : idx (f q) ≠ idx q := fun h ↦ hf_ne q (hidx_inj h)
          exact ⟨f q, by simp only [Finset.mem_filter, Finset.mem_univ, true_and, T]
                         exact ⟨hf_notS q hq.1, by rw [hf_inv]; omega⟩, hf_inv q⟩)
        (fun p hp ↦ by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, T] at hp
          exact sqIn_eq_of_gridAdj_not_mem C (rectGridGraph_adj_to_gridAdj (M.adj_sub (hf_adj p)))
            (hnotC p hp.1) (hnotC (f p) (hf_notS p hp.1)))).symm
    rw [hpair, zmod2_add_self]
  have hsum_tot : (∑ r ∈ Finset.range m, ∑ c ∈ Finset.range n, sqIn C (r : ℤ) (c : ℤ)) =
      ((k + 1 : ℕ) : ZMod 2) := by
    rw [hsum_all, ← Finset.sum_filter_add_sum_filter_not (s := Finset.univ) (p := fun p ↦ p ∈ S),
      show Finset.univ.filter (fun p : Fin m × Fin n ↦ p ∈ S) = S from by ext p; simp,
      hsum_S, hsum_Sc, add_zero]
  rw [hsum_tot, zmod2Sign_natCast, ← pow_add, show k + (k + 1) = 2 * k + 1 by omega, pow_succ,
    pow_mul, neg_one_sq, one_pow, one_mul]

end Combinatorics.KasteleynConleyBellman
