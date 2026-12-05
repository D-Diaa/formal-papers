module

public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Image
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Fin

/-!
# Combinatorial Cyclic-Interleaving Pach–Tóth Half-Edge Bound

Purely combinatorial half-edge counting bound for non-incident corner–side pairs on an `s`-gon
(`3 ≤ s`) with cyclic interleaving constraints for `k ≤ 4`. Main declarations:
`SimpleGraph.CyclicInterleaves`, dihedral invariance (`cyclicInterleaves_rotate`,
`cyclicInterleaves_reflect`), strict alternation (`CyclicInterleaves.exists_strict_order`),
triangle interleaving (`cyclicInterleaves_three_of_noninc`), the main bound
`SimpleGraph.card_le_pachToth_of_cyclicInterleaves` (`H.card ≤ k * (s - 2) + s - 3`), and
sharpness witnesses (`exists_card_eq_pachToth_three`, `exists_card_gt_pachToth_five`).

All results are proved under standard Lean axioms.
-/

public section

namespace SimpleGraph

/-- Two corner–side pairs `(i₁, j₁)` and `(i₂, j₂)` on an `s`-gon cyclically interleave when
`i₁ ≠ i₂`, `j₁ ≠ j₂`, and exactly one of `2 * i₂`, `2 * j₂ + 1` lies strictly between `2 * i₁`
and `2 * j₁ + 1`. -/
def CyclicInterleaves (s : ℕ) (i₁ j₁ i₂ j₂ : Fin s) : Prop :=
  i₁ ≠ i₂ ∧ j₁ ≠ j₂ ∧
    ¬ ((min (2 * i₁.1) (2 * j₁.1 + 1) < 2 * i₂.1 ∧ 2 * i₂.1 < max (2 * i₁.1) (2 * j₁.1 + 1)) ↔
       (min (2 * i₁.1) (2 * j₁.1 + 1) < 2 * j₂.1 + 1 ∧
        2 * j₂.1 + 1 < max (2 * i₁.1) (2 * j₁.1 + 1)))

/-- Unfolding equation for `CyclicInterleaves`. -/
theorem cyclicInterleaves_def (s : ℕ) (i₁ j₁ i₂ j₂ : Fin s) :
    CyclicInterleaves s i₁ j₁ i₂ j₂ = (i₁ ≠ i₂ ∧ j₁ ≠ j₂ ∧
      ¬ ((min (2 * i₁.1) (2 * j₁.1 + 1) < 2 * i₂.1 ∧ 2 * i₂.1 < max (2 * i₁.1) (2 * j₁.1 + 1)) ↔
         (min (2 * i₁.1) (2 * j₁.1 + 1) < 2 * j₂.1 + 1 ∧
          2 * j₂.1 + 1 < max (2 * i₁.1) (2 * j₁.1 + 1)))) := by rfl

/-- Characterization of `CyclicInterleaves` via `min` and `max` on `2 * i` and `2 * j + 1`. -/
@[simp, grind =]
theorem cyclicInterleaves_iff (s : ℕ) (i₁ j₁ i₂ j₂ : Fin s) :
    CyclicInterleaves s i₁ j₁ i₂ j₂ ↔ i₁ ≠ i₂ ∧ j₁ ≠ j₂ ∧
      ¬ ((min (2 * i₁.1) (2 * j₁.1 + 1) < 2 * i₂.1 ∧ 2 * i₂.1 < max (2 * i₁.1) (2 * j₁.1 + 1)) ↔
         (min (2 * i₁.1) (2 * j₁.1 + 1) < 2 * j₂.1 + 1 ∧
          2 * j₂.1 + 1 < max (2 * i₁.1) (2 * j₁.1 + 1))) := by rfl

instance instDecidableCyclicInterleaves (s : ℕ) (i₁ j₁ i₂ j₂ : Fin s) :
    Decidable (CyclicInterleaves s i₁ j₁ i₂ j₂) :=
  decidable_of_iff _ (cyclicInterleaves_iff s i₁ j₁ i₂ j₂).symm

/-- Cyclic interleaving is equivalent to strict alternation of the endpoint intervals. -/
theorem cyclicInterleaves_iff_strict_order (s : ℕ) (i₁ j₁ i₂ j₂ : Fin s) :
    CyclicInterleaves s i₁ j₁ i₂ j₂ ↔
      (min (2 * i₁.1) (2 * j₁.1 + 1) < min (2 * i₂.1) (2 * j₂.1 + 1) ∧
       min (2 * i₂.1) (2 * j₂.1 + 1) < max (2 * i₁.1) (2 * j₁.1 + 1) ∧
       max (2 * i₁.1) (2 * j₁.1 + 1) < max (2 * i₂.1) (2 * j₂.1 + 1)) ∨
      (min (2 * i₂.1) (2 * j₂.1 + 1) < min (2 * i₁.1) (2 * j₁.1 + 1) ∧
       min (2 * i₁.1) (2 * j₁.1 + 1) < max (2 * i₂.1) (2 * j₂.1 + 1) ∧
       max (2 * i₂.1) (2 * j₂.1 + 1) < max (2 * i₁.1) (2 * j₁.1 + 1)) := by
  rw [cyclicInterleaves_iff]
  refine ⟨fun ⟨hi, hj, h⟩ ↦ by
    have : i₁.1 ≠ i₂.1 := fun e ↦ hi (Fin.ext e)
    have : j₁.1 ≠ j₂.1 := fun e ↦ hj (Fin.ext e); omega,
    fun h ↦ ⟨fun e ↦ by subst e; omega, fun e ↦ by subst e; omega, by omega⟩⟩

/-- Endpoint intervals of cyclically interleaving pairs strictly alternate in `<` order. -/
theorem CyclicInterleaves.exists_strict_order {s : ℕ} {i₁ j₁ i₂ j₂ : Fin s}
    (h : CyclicInterleaves s i₁ j₁ i₂ j₂) :
    (min (2 * i₁.1) (2 * j₁.1 + 1) < min (2 * i₂.1) (2 * j₂.1 + 1) ∧
     min (2 * i₂.1) (2 * j₂.1 + 1) < max (2 * i₁.1) (2 * j₁.1 + 1) ∧
     max (2 * i₁.1) (2 * j₁.1 + 1) < max (2 * i₂.1) (2 * j₂.1 + 1)) ∨
    (min (2 * i₂.1) (2 * j₂.1 + 1) < min (2 * i₁.1) (2 * j₁.1 + 1) ∧
     min (2 * i₁.1) (2 * j₁.1 + 1) < max (2 * i₂.1) (2 * j₂.1 + 1) ∧
     max (2 * i₂.1) (2 * j₂.1 + 1) < max (2 * i₁.1) (2 * j₁.1 + 1)) :=
  (cyclicInterleaves_iff_strict_order s i₁ j₁ i₂ j₂).mp h

/-- Symmetry of cyclic interleaving. -/
theorem CyclicInterleaves.symm {s : ℕ} {i₁ j₁ i₂ j₂ : Fin s}
    (h : CyclicInterleaves s i₁ j₁ i₂ j₂) : CyclicInterleaves s i₂ j₂ i₁ j₁ :=
  (cyclicInterleaves_iff_strict_order ..).mpr
    ((cyclicInterleaves_iff_strict_order ..).mp h).symm

/-- Commutativity of cyclic interleaving. -/
theorem cyclicInterleaves_comm (s : ℕ) (i₁ j₁ i₂ j₂ : Fin s) :
    CyclicInterleaves s i₁ j₁ i₂ j₂ ↔ CyclicInterleaves s i₂ j₂ i₁ j₁ :=
  ⟨CyclicInterleaves.symm, CyclicInterleaves.symm⟩

/-- Irreflexivity of cyclic interleaving. -/
theorem CyclicInterleaves.irrefl (s : ℕ) (i j : Fin s) : ¬ CyclicInterleaves s i j i j :=
  fun h ↦ ((cyclicInterleaves_iff ..).mp h).1 rfl

/-! ### Dihedral invariance and triangle interleaving -/

private theorem add_mod_eq_ite {M a t : ℕ} (ha : a < M) (ht : t < M) :
    (a + t) % M = if a + t < M then a + t else a + t - M := by
  split_ifs with hc
  · exact Nat.mod_eq_of_lt hc
  · rw [Nat.mod_eq_sub_mod (by omega)]; exact Nat.mod_eq_of_lt (by omega)

private theorem sub_mod_eq_ite {M a : ℕ} (ha : a < M) :
    (M - a) % M = if a = 0 then 0 else M - a := by
  split_ifs with hc <;> [simp [hc]; exact Nat.mod_eq_of_lt (by omega)]

private theorem add_mod_cancel {s c a b : ℕ} (ha : a < s) (hb : b < s) (hc : c < s)
    (h : (a + c) % s = (b + c) % s) : a = b := by
  rw [add_mod_eq_ite ha hc, add_mod_eq_ite hb hc] at h; split_ifs at h <;> omega

private theorem rot_inv {s : ℕ} (c x : Fin s) :
    (⟨((x.1 + c.1) % s + (s - c.1) % s) % s, Nat.mod_lt _ x.pos⟩ : Fin s) = x := by
  apply Fin.ext; dsimp only
  rw [Nat.add_mod, Nat.mod_mod, Nat.mod_mod, ← Nat.add_mod,
      show x.1 + c.1 + (s - c.1) = x.1 + s by omega, Nat.add_mod_right, Nat.mod_eq_of_lt x.2]

private theorem rot_inv' {s : ℕ} (c x : Fin s) :
    (⟨((x.1 + (s - c.1) % s) % s + c.1) % s, Nat.mod_lt _ x.pos⟩ : Fin s) = x := by
  apply Fin.ext; dsimp only
  rw [Nat.mod_add_mod, Nat.add_assoc, ← Nat.add_mod_mod x.1, Nat.mod_add_mod,
      show s - c.1 + c.1 = s by omega, Nat.mod_self, Nat.add_zero, Nat.mod_eq_of_lt x.2]

private theorem reflCorner_invol {s : ℕ} (x : Fin s) :
    (⟨(s - (s - x.1) % s) % s, Nat.mod_lt _ x.pos⟩ : Fin s) = x := by
  apply Fin.ext; dsimp only; rw [sub_mod_eq_ite x.2]
  split_ifs with hx <;> [simp [hx]; rw [show s - (s - x.1) = x.1 by omega, Nat.mod_eq_of_lt x.2]]

private theorem reflSide_invol {s : ℕ} (x : Fin s) :
    (⟨(s - 1 - (s - 1 - x.1) % s) % s, Nat.mod_lt _ x.pos⟩ : Fin s) = x := by
  apply Fin.ext; dsimp only
  rw [Nat.mod_eq_of_lt (by omega : s - 1 - x.1 < s),
      show s - 1 - (s - 1 - x.1) = x.1 by omega, Nat.mod_eq_of_lt x.2]

/-- Rotation invariance of cyclic interleaving on `Fin s`. -/
theorem cyclicInterleaves_rotate {s : ℕ} (c i₁ j₁ i₂ j₂ : Fin s) :
    CyclicInterleaves s
      ⟨(i₁.1 + c.1) % s, Nat.mod_lt _ i₁.pos⟩ ⟨(j₁.1 + c.1) % s, Nat.mod_lt _ j₁.pos⟩
      ⟨(i₂.1 + c.1) % s, Nat.mod_lt _ i₂.pos⟩ ⟨(j₂.1 + c.1) % s, Nat.mod_lt _ j₂.pos⟩ ↔
    CyclicInterleaves s i₁ j₁ i₂ j₂ := by
  have hmp : ∀ (d a₁ b₁ a₂ b₂ : Fin s), CyclicInterleaves s a₁ b₁ a₂ b₂ →
      CyclicInterleaves s
        ⟨(a₁.1 + d.1) % s, Nat.mod_lt _ a₁.pos⟩ ⟨(b₁.1 + d.1) % s, Nat.mod_lt _ b₁.pos⟩
        ⟨(a₂.1 + d.1) % s, Nat.mod_lt _ a₂.pos⟩ ⟨(b₂.1 + d.1) % s, Nat.mod_lt _ b₂.pos⟩ := by
    intro d a₁ b₁ a₂ b₂ h; rw [cyclicInterleaves_iff_strict_order] at h ⊢
    have heven : ∀ a : ℕ, 2 * ((a + d.1) % s) = (2 * a + 2 * d.1) % (2 * s) := fun a ↦ by
      rw [show 2 * a + 2 * d.1 = 2 * (a + d.1) by omega, Nat.mul_mod_mul_left]
    have hodd : ∀ a : ℕ, 2 * ((a + d.1) % s) + 1 = (2 * a + 1 + 2 * d.1) % (2 * s) := fun a ↦ by
      have hlt : 2 * ((a + d.1) % s) + 1 < 2 * s := by have := Nat.mod_lt (a + d.1) a₁.pos; omega
      have hq : 2 * a + 1 + 2 * d.1 = 2 * ((a + d.1) % s) + 1 + 2 * s * ((a + d.1) / s) := by
        have := Nat.div_add_mod (a + d.1) s; rw [Nat.mul_assoc]; omega
      rw [hq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt]
    dsimp only; rw [hodd, hodd, heven, heven,
      add_mod_eq_ite (by omega : 2 * a₁.1 < 2 * s) (by omega),
      add_mod_eq_ite (by omega : 2 * b₁.1 + 1 < 2 * s) (by omega),
      add_mod_eq_ite (by omega : 2 * a₂.1 < 2 * s) (by omega),
      add_mod_eq_ite (by omega : 2 * b₂.1 + 1 < 2 * s) (by omega)]
    split_ifs <;> omega
  refine ⟨fun h ↦ ?_, hmp c i₁ j₁ i₂ j₂⟩
  have hrot := hmp ⟨(s - c.1) % s, Nat.mod_lt _ c.pos⟩ _ _ _ _ h
  dsimp only at hrot; rwa [rot_inv c i₁, rot_inv c j₁, rot_inv c i₂, rot_inv c j₂] at hrot

/-- Reflection invariance of cyclic interleaving on `Fin s`. -/
theorem cyclicInterleaves_reflect {s : ℕ} (i₁ j₁ i₂ j₂ : Fin s) :
    CyclicInterleaves s
      ⟨(s - i₁.1) % s, Nat.mod_lt _ i₁.pos⟩ ⟨(s - 1 - j₁.1) % s, Nat.mod_lt _ j₁.pos⟩
      ⟨(s - i₂.1) % s, Nat.mod_lt _ i₂.pos⟩ ⟨(s - 1 - j₂.1) % s, Nat.mod_lt _ j₂.pos⟩ ↔
    CyclicInterleaves s i₁ j₁ i₂ j₂ := by
  have hmp : ∀ (a₁ b₁ a₂ b₂ : Fin s), CyclicInterleaves s a₁ b₁ a₂ b₂ →
      CyclicInterleaves s
        ⟨(s - a₁.1) % s, Nat.mod_lt _ a₁.pos⟩ ⟨(s - 1 - b₁.1) % s, Nat.mod_lt _ b₁.pos⟩
        ⟨(s - a₂.1) % s, Nat.mod_lt _ a₂.pos⟩ ⟨(s - 1 - b₂.1) % s, Nat.mod_lt _ b₂.pos⟩ := by
    intro a₁ b₁ a₂ b₂ h; rw [cyclicInterleaves_iff_strict_order] at h ⊢
    have := a₁.2; have := b₁.2; have := a₂.2; have := b₂.2
    have heven : ∀ a : ℕ, 2 * ((s - a) % s) = (2 * s - 2 * a) % (2 * s) := fun a ↦ by
      rw [show 2 * s - 2 * a = 2 * (s - a) by omega, Nat.mul_mod_mul_left]
    have hodd : ∀ a < s, 2 * ((s - 1 - a) % s) + 1 = 2 * s - (2 * a + 1) := fun a ha ↦ by
      rw [Nat.mod_eq_of_lt (by omega : s - 1 - a < s)]; omega
    dsimp only; rw [hodd b₁.1 b₁.2, hodd b₂.1 b₂.2, heven, heven,
      sub_mod_eq_ite (by omega : 2 * a₁.1 < 2 * s), sub_mod_eq_ite (by omega : 2 * a₂.1 < 2 * s)]
    split_ifs <;> omega
  refine ⟨fun h ↦ ?_, hmp i₁ j₁ i₂ j₂⟩
  have hrefl := hmp _ _ _ _ h; dsimp only at hrefl
  rwa [reflCorner_invol i₁, reflSide_invol j₁, reflCorner_invol i₂, reflSide_invol j₂] at hrefl

/-- On a triangle (`s = 3`), any two non-incident pairs with distinct corners interleave. -/
theorem cyclicInterleaves_three_of_noninc {i₁ j₁ i₂ j₂ : Fin 3}
    (h₁ : j₁ ≠ i₁ ∧ (j₁.1 + 1) % 3 ≠ i₁.1) (h₂ : j₂ ≠ i₂ ∧ (j₂.1 + 1) % 3 ≠ i₂.1)
    (hne : i₁ ≠ i₂) : CyclicInterleaves 3 i₁ j₁ i₂ j₂ := by
  rw [cyclicInterleaves_iff]
  have : j₁.1 ≠ i₁.1 := fun e ↦ h₁.1 (Fin.ext e); have : j₂.1 ≠ i₂.1 := fun e ↦ h₂.1 (Fin.ext e)
  have : i₁.1 ≠ i₂.1 := fun e ↦ hne (Fin.ext e)
  exact ⟨hne, fun heq ↦ by have := congrArg Fin.val heq; omega, by omega⟩

/-! ### Private distance, dihedral transport, and contraction helpers -/

private def cwDist (s : ℕ) (i j : Fin s) : ℕ := (j.1 + s - i.1) % s

private def ccwDist (s : ℕ) (i j : Fin s) : ℕ := (i.1 + s - 1 - j.1) % s

private def halfSpan (s : ℕ) (i j : Fin s) : ℕ := min (cwDist s i j) (ccwDist s i j)

private theorem dist_cases {s : ℕ} {i j : Fin s} (hni : j ≠ i ∧ (j.1 + 1) % s ≠ i.1) :
    (i.1 < j.1 ∧ cwDist s i j = j.1 - i.1 ∧ ccwDist s i j = i.1 + s - 1 - j.1 ∧
      ¬ (j.1 + 1 = s ∧ i.1 = 0)) ∨
    (j.1 + 1 < i.1 ∧ cwDist s i j = j.1 + s - i.1 ∧ ccwDist s i j = i.1 - 1 - j.1) := by
  have : j.1 ≠ i.1 := fun e ↦ hni.1 (Fin.ext e); have h2 := hni.2; unfold cwDist ccwDist
  by_cases hlt : i.1 < j.1
  · have hns : ¬ (j.1 + 1 = s ∧ i.1 = 0) := fun ⟨hjs, hi0⟩ ↦ by
      rw [hjs, Nat.mod_self] at h2; exact h2 hi0.symm
    exact Or.inl ⟨hlt, by rw [show j.1 + s - i.1 = j.1 - i.1 + s by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt (by omega)], Nat.mod_eq_of_lt (by omega), hns⟩
  · have : (j.1 + 1) % s = j.1 + 1 := Nat.mod_eq_of_lt (by omega)
    exact Or.inr ⟨by omega, Nat.mod_eq_of_lt (by omega), by
      rw [show i.1 + s - 1 - j.1 = i.1 - 1 - j.1 + s by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega)]⟩

private theorem mod_eq_of_add_eq {s a b : ℕ} (h : a = b ∨ a = b + s ∨
    b = a + s) : a % s = b % s := by
  rcases h with rfl | rfl | rfl <;>
    [rfl; exact Nat.add_mod_right b s; exact (Nat.add_mod_right a s).symm]

private theorem halfSpan_rotate {s : ℕ} (c i j : Fin s) :
    halfSpan s ⟨(i.1 + c.1) % s, Nat.mod_lt _ i.pos⟩
      ⟨(j.1 + c.1) % s, Nat.mod_lt _ j.pos⟩ = halfSpan s i j := by
  unfold halfSpan cwDist ccwDist; dsimp only; rw [add_mod_eq_ite i.2 c.2, add_mod_eq_ite j.2 c.2]
  split_ifs <;> congr 1 <;> exact mod_eq_of_add_eq (by omega)

private theorem cwDist_reflect {s : ℕ} (i j : Fin s) :
    cwDist s ⟨(s - i.1) % s, Nat.mod_lt _ i.pos⟩
      ⟨(s - 1 - j.1) % s, Nat.mod_lt _ j.pos⟩ = ccwDist s i j := by
  unfold cwDist ccwDist; dsimp only
  rw [Nat.mod_eq_of_lt (by omega : s - 1 - j.1 < s), sub_mod_eq_ite i.2]
  split_ifs <;> exact mod_eq_of_add_eq (by omega)

private theorem halfSpan_reflect {s : ℕ} (i j : Fin s) :
    halfSpan s ⟨(s - i.1) % s, Nat.mod_lt _ i.pos⟩
      ⟨(s - 1 - j.1) % s, Nat.mod_lt _ j.pos⟩ = halfSpan s i j := by
  unfold halfSpan; rw [cwDist_reflect, Nat.min_comm]; congr 1; unfold cwDist ccwDist; dsimp only
  rw [Nat.mod_eq_of_lt (by omega : s - 1 - j.1 < s), sub_mod_eq_ite i.2]
  split_ifs <;> exact mod_eq_of_add_eq (by omega)

private theorem noninc_rotate {s : ℕ} (c i j : Fin s) (hni : j ≠ i ∧ (j.1 + 1) % s ≠ i.1) :
    (⟨(j.1 + c.1) % s, Nat.mod_lt _ j.pos⟩ : Fin s) ≠ ⟨(i.1 + c.1) % s, Nat.mod_lt _ i.pos⟩ ∧
    ((j.1 + c.1) % s + 1) % s ≠ (i.1 + c.1) % s := by
  have hjne : j.1 ≠ i.1 := fun e ↦ hni.1 (Fin.ext e)
  refine ⟨fun e ↦ hjne (add_mod_cancel j.2 i.2 c.2 (congrArg Fin.val e)), fun e ↦ ?_⟩
  have h1 : ((j.1 + c.1) % s + 1) % s = ((j.1 + 1) % s + c.1) % s := by
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
        Nat.add_mod ((j.1 + 1) % s), Nat.mod_mod, ← Nat.add_mod]; congr 1; omega
  exact hni.2 (add_mod_cancel (Nat.mod_lt _ i.pos) i.2 c.2 (h1 ▸ e))

private theorem noninc_reflect {s : ℕ} (i j : Fin s) (hni : j ≠ i ∧ (j.1 + 1) % s ≠ i.1) :
    (⟨(s - 1 - j.1) % s, Nat.mod_lt _ j.pos⟩ : Fin s) ≠ ⟨(s - i.1) % s, Nat.mod_lt _ i.pos⟩ ∧
    ((s - 1 - j.1) % s + 1) % s ≠ (s - i.1) % s := by
  have hjne : j.1 ≠ i.1 := fun e ↦ hni.1 (Fin.ext e)
  have h2 := hni.2; have hmj : (s - 1 - j.1) % s = s - 1 - j.1 := Nat.mod_eq_of_lt (by omega)
  refine ⟨fun e ↦ ?_, ?_⟩
  · have hv := congrArg Fin.val e; dsimp only at hv
    rw [hmj, sub_mod_eq_ite i.2] at hv; split_ifs at hv with hi
    · rw [show j.1 + 1 = s by omega, Nat.mod_self] at h2; exact h2 hi.symm
    · rw [show j.1 + 1 = i.1 by omega, Nat.mod_eq_of_lt i.2] at h2; exact h2 rfl
  · rw [hmj, show s - 1 - j.1 + 1 = s - j.1 by omega, sub_mod_eq_ite j.2, sub_mod_eq_ite i.2]
    split_ifs <;> omega

private structure HalfEdgeHyps {ι E : Type*} [DecidableEq E] (s k : ℕ)
    (H : Finset ι) (corner side : ι → Fin s) (edge : ι → E) : Prop where
  noninc : ∀ h ∈ H, side h ≠ corner h ∧ ((side h).1 + 1) % s ≠ (corner h).1
  inj_corner : ∀ h₁ ∈ H, ∀ h₂ ∈ H, corner h₁ = corner h₂ → edge h₁ = edge h₂ → h₁ = h₂
  side_cap : ∀ j : Fin s, ((H.filter fun h ↦ side h = j).image edge).card ≤ k
  cross : ∀ h₀ ∈ H, (H.filter fun h' ↦
      CyclicInterleaves s (corner h₀) (side h₀) (corner h') (side h')).card ≤ k - 1
  max : ∀ i j : Fin s, 2 ≤ (H.filter fun h ↦ corner h = i ∧ side h = j).card →
      (H.filter fun h' ↦ CyclicInterleaves s i j (corner h') (side h')).card ≤ k - 2

private theorem transport_hyps {ι E : Type*} [DecidableEq E] {s k r : ℕ}
    {H : Finset ι} {corner side : ι → Fin s} {edge : ι → E} (fc fc' fs fs' : Fin s → Fin s)
    (hfc : ∀ x, fc' (fc x) = x) (hfc' : ∀ x, fc (fc' x) = x)
    (hfs : ∀ x, fs' (fs x) = x) (hfs' : ∀ x, fs (fs' x) = x)
    (hni_f : ∀ i j, j ≠ i ∧ (j.1 + 1) % s ≠ i.1 → fs j ≠ fc i ∧ ((fs j).1 + 1) % s ≠ (fc i).1)
    (hci_f : ∀ i₁ j₁ i₂ j₂,
      CyclicInterleaves s (fc i₁) (fs j₁) (fc i₂) (fs j₂) ↔ CyclicInterleaves s i₁ j₁ i₂ j₂)
    (hhs_f : ∀ i j, halfSpan s (fc i) (fs j) = halfSpan s i j)
    (hy : HalfEdgeHyps s k H corner side edge)
    (hmin : ∀ h ∈ H, r ≤ halfSpan s (corner h) (side h)) :
    HalfEdgeHyps s k H (fc ∘ corner) (fs ∘ side) edge ∧
      (∀ h ∈ H, r ≤ halfSpan s (fc (corner h)) (fs (side h))) := by
  refine ⟨⟨fun h hh ↦ hni_f _ _ (hy.noninc h hh),
           fun h₁ hh₁ h₂ hh₂ hce ↦ hy.inj_corner h₁ hh₁ h₂ hh₂ (by
             have := congrArg fc' hce; dsimp only [Function.comp_apply] at this
             rwa [hfc, hfc] at this),
           fun j ↦ ?_, fun h₀ hh₀ ↦ ?_, fun i j hge ↦ ?_⟩,
          fun h hh ↦ by rw [hhs_f]; exact hmin h hh⟩
  · have heq := Finset.filter_congr (s := H) (p := fun h ↦ fs (side h) = j)
      (q := fun h ↦ side h = fs' j) fun _ _ ↦ ⟨fun h ↦ by rw [← h, hfs], fun h ↦ by rw [h, hfs']⟩
    simpa only [Function.comp_apply, heq] using hy.side_cap (fs' j)
  · have heq := Finset.filter_congr (s := H)
      (p := fun h' ↦ CyclicInterleaves s (fc (corner h₀)) (fs (side h₀))
        (fc (corner h')) (fs (side h')))
      (q := fun h' ↦ CyclicInterleaves s (corner h₀) (side h₀) (corner h') (side h'))
      fun _ _ ↦ hci_f _ _ _ _
    simpa only [Function.comp_apply, heq] using hy.cross h₀ hh₀
  · have heq1 := Finset.filter_congr (s := H) (p := fun h ↦ fc (corner h) = i ∧ fs (side h) = j)
      (q := fun h ↦ corner h = fc' i ∧ side h = fs' j) fun _ _ ↦
      ⟨fun ⟨h1, h2⟩ ↦ ⟨by rw [← h1, hfc], by rw [← h2, hfs]⟩,
       fun ⟨h1, h2⟩ ↦ ⟨by rw [h1, hfc'], by rw [h2, hfs']⟩⟩
    have heq2 := Finset.filter_congr (s := H)
      (p := fun h' ↦ CyclicInterleaves s i j (fc (corner h')) (fs (side h')))
      (q := fun h' ↦ CyclicInterleaves s (fc' i) (fs' j) (corner h') (side h')) fun _ _ ↦ by
        conv_lhs => rw [← hfc' i, ← hfs' j]
        exact hci_f _ _ _ _
    simpa only [Function.comp_apply, heq2] using hy.max (fc' i) (fs' j) (heq1 ▸ hge)

private theorem card_le_pachToth_base {ι E : Type*} [DecidableEq E]
    {k : ℕ} (hk1 : 1 ≤ k) (hk4 : k ≤ 4) {H : Finset ι} {corner side : ι → Fin 3} {edge : ι → E}
    (hy : HalfEdgeHyps 3 k H corner side edge) : H.card ≤ k := by
  classical
  let Hc (c : Fin 3) := H.filter fun h ↦ corner h = c
  let c0 : Fin 3 := ⟨0, by decide⟩; let c1 : Fin 3 := ⟨1, by decide⟩; let c2 : Fin 3 :=
    ⟨2, by decide⟩
  have hsd : ∀ c s' : Fin 3, s'.1 = (c.1 + 1) % 3 → ∀ h ∈ H, corner h = c → side h = s' := by
    intro c s' hsc h hh hc; have ⟨h1, h2⟩ := hy.noninc h hh
    have : (side h).1 ≠ (corner h).1 := fun e ↦ h1 (Fin.ext e)
    have := congrArg Fin.val hc; exact Fin.ext (by omega)
  have hpart : H.card = (Hc c0).card + (Hc c1).card + (Hc c2).card := by
    have hu : H = (Hc c0 ∪ Hc c1) ∪ Hc c2 := by
      ext h; simp only [Hc, Finset.mem_union, Finset.mem_filter]
      refine ⟨fun hh ↦ ?_, fun h' ↦ by rcases h' with (⟨hh, _⟩ | ⟨hh, _⟩) | ⟨hh, _⟩ <;> exact hh⟩
      rcases (by omega : (corner h).1 = 0 ∨ (corner h).1 = 1 ∨ (corner h).1 = 2) with hc | hc | hc
      · exact Or.inl (Or.inl ⟨hh, Fin.ext hc⟩)
      · exact Or.inl (Or.inr ⟨hh, Fin.ext hc⟩)
      · exact Or.inr ⟨hh, Fin.ext hc⟩
    have hd : ∀ a b : Fin 3, a ≠ b → Disjoint (Hc a) (Hc b) := fun a b hab ↦
      Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ hab (h1.symm.trans h2)
    conv_lhs => rw [hu]
    rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr
          ⟨hd c0 c2 (by decide), hd c1 c2 (by decide)⟩),
        Finset.card_union_of_disjoint (hd c0 c1 (by decide))]
  have hcorner : ∀ c s' : Fin 3, s'.1 = (c.1 + 1) % 3 →
      (Hc c).card ≤ k ∧ (Hc c).card + (H.filter fun h ↦ corner h ≠ c).card = H.card ∧
      (1 ≤ (Hc c).card → (H.filter fun h ↦ corner h ≠ c).card ≤ k - 1) ∧
      (2 ≤ (Hc c).card → (H.filter fun h ↦ corner h ≠ c).card ≤ k - 2) := fun c s' hsc ↦ by
    refine ⟨?_, ?_, ?_, ?_⟩
    · have hinj : Set.InjOn edge (Hc c) := fun x hx y hy' hxy ↦ by
        simp only [Hc, Finset.mem_coe, Finset.mem_filter] at hx hy'
        exact hy.inj_corner x hx.1 y hy'.1 (hx.2.trans hy'.2.symm) hxy
      rw [← Finset.card_image_of_injOn hinj]
      exact (Finset.card_le_card (Finset.image_subset_image fun h hh ↦ by
        simp only [Hc, Finset.mem_filter] at hh ⊢
        exact ⟨hh.1, hsd c s' hsc h hh.1 hh.2⟩)).trans (hy.side_cap s')
    · rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ h2 h1)]
      congr 1; ext h; simp only [Finset.mem_union, Finset.mem_filter]; tauto
    · intro hpos; obtain ⟨h₀, hh₀⟩ :=
      Finset.card_pos.mp hpos; simp only [Hc, Finset.mem_filter] at hh₀
      refine (Finset.card_le_card fun h' hh' ↦ ?_).trans (hy.cross h₀ hh₀.1)
      simp only [Finset.mem_filter] at hh' ⊢
      exact ⟨hh'.1, cyclicInterleaves_three_of_noninc (hy.noninc h₀ hh₀.1) (hy.noninc h' hh'.1)
        (hh₀.2 ▸ Ne.symm hh'.2)⟩
    · intro hge2
      have heq : Hc c = (H.filter fun h ↦ corner h = c ∧ side h = s') :=
        Finset.filter_congr fun h hh ↦ ⟨fun hc ↦ ⟨hc, hsd c s' hsc h hh hc⟩, And.left⟩
      obtain ⟨h₀, hh₀⟩ := Finset.card_pos.mp (by omega : 0 < (Hc c).card)
      simp only [Hc, Finset.mem_filter] at hh₀
      have hni_cs : s' ≠ c ∧ (s'.1 + 1) % 3 ≠ c.1 := by
        have := hy.noninc h₀ hh₀.1; rwa [hh₀.2, hsd c s' hsc h₀ hh₀.1 hh₀.2] at this
      refine (Finset.card_le_card fun h' hh' ↦ ?_).trans (hy.max c s' (heq ▸ hge2))
      simp only [Finset.mem_filter] at hh' ⊢
      exact ⟨hh'.1, cyclicInterleaves_three_of_noninc hni_cs (hy.noninc h' hh'.1) (Ne.symm hh'.2)⟩
  have := hcorner c0 c1 (by decide); have := hcorner c1 c2 (by decide)
  have := hcorner c2 c0 (by decide); omega

private theorem contract_cyclicInterleaves_iff {s r : ℕ} (hr : 1 ≤ r) (hsr : 3 ≤ s - r)
    {i₁ j₁ i₂ j₂ : Fin s} (hi₁ : i₁.1 = 0 ∨ r < i₁.1) (hj₁ : r ≤ j₁.1)
    (hi₂ : i₂.1 = 0 ∨ r < i₂.1) (hj₂ : r ≤ j₂.1) :
    CyclicInterleaves (s - r)
      (if i₁.1 = 0 then ⟨0, by omega⟩ else ⟨i₁.1 - r, by omega⟩) ⟨j₁.1 - r, by omega⟩
      (if i₂.1 = 0 then ⟨0, by omega⟩ else ⟨i₂.1 - r, by omega⟩) ⟨j₂.1 - r, by omega⟩ ↔
    CyclicInterleaves s i₁ j₁ i₂ j₂ := by
  rw [cyclicInterleaves_iff_strict_order, cyclicInterleaves_iff_strict_order]
  split_ifs <;> dsimp only <;> omega

private theorem card_le_pachToth_normalized {ι E : Type*} [DecidableEq E]
    {s k r : ℕ} (hs : 4 ≤ s) (hk1 : 1 ≤ k) (hk4 : k ≤ 4) (hr1 : 1 ≤ r) (hr2 : 2 * r ≤ s - 1)
    {H : Finset ι} {corner side : ι → Fin s} {edge : ι → E}
    (hy : HalfEdgeHyps s k H corner side edge)
    (h₀ : ι) (hh₀ : h₀ ∈ H) (hc₀ : (corner h₀).1 = 0) (hs₀ : (side h₀).1 = r)
    (hmin : ∀ h ∈ H, r ≤ halfSpan s (corner h) (side h))
    (ih : ∀ (H' : Finset ι) (cr' sd' : ι → Fin (s - r)),
      HalfEdgeHyps (s - r) k H' cr' sd' edge → H'.card ≤ k * (s - r - 2) + (s - r) - 3) :
    H.card ≤ k * (s - 2) + s - 3 := by
  classical
  let c0 : Fin s := ⟨0, by omega⟩; let sr : Fin s := ⟨r, by omega⟩
  let S0 := H.filter fun h ↦ corner h = c0 ∧ side h = sr
  let Sbd := H.filter fun h ↦ (1 ≤ (corner h).1 ∧ (corner h).1 ≤ r) ∨ (side h).1 < r
  let Sdel := S0 ∪ Sbd; let H' := H \ Sdel
  have hdisj : Disjoint S0 Sbd := Finset.disjoint_filter.mpr fun h _ h0 _ ↦ by
    have := congrArg Fin.val h0.1; have := congrArg Fin.val h0.2; dsimp only [c0, sr] at *; omega
  have hinter : ∀ h ∈ Sbd, CyclicInterleaves s c0 sr (corner h) (side h) := fun h hh ↦ by
    simp only [Sbd, Finset.mem_filter] at hh
    have hmn := hmin h hh.1; have hd := dist_cases (hy.noninc h hh.1); unfold halfSpan at hmn
    rw [cyclicInterleaves_iff]
    exact ⟨fun heq ↦ by have := congrArg Fin.val heq; dsimp only [c0] at this; omega,
           fun heq ↦ by have := congrArg Fin.val heq; dsimp only [sr] at this; omega,
           by dsimp only [c0, sr]; omega⟩
  have ha_pos : 1 ≤ S0.card := Finset.card_pos.mpr ⟨h₀, Finset.mem_filter.mpr
    ⟨hh₀, Fin.ext hc₀, Fin.ext hs₀⟩⟩
  have ha_le_k : S0.card ≤ k := by
    have hinj : Set.InjOn edge S0 := fun x hx y hy' hxy ↦ by
      simp only [S0, Finset.mem_coe, Finset.mem_filter] at hx hy'
      exact hy.inj_corner x hx.1 y hy'.1 (hx.2.1.trans hy'.2.1.symm) hxy
    rw [← Finset.card_image_of_injOn hinj]
    exact (Finset.card_le_card (Finset.image_subset_image fun h hh ↦ by
      simp only [S0, Finset.mem_filter] at hh ⊢; exact ⟨hh.1, hh.2.2⟩)).trans (hy.side_cap sr)
  have hsub_inter : Sbd ⊆ H.filter (fun h' ↦ CyclicInterleaves s c0 sr (corner h') (side h')) :=
    fun h hh ↦ Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hh).1, hinter h hh⟩
  have hb_le : Sbd.card ≤ k - 1 := (Finset.card_le_card hsub_inter).trans (by
    have := hy.cross h₀ hh₀
    rwa [show corner h₀ = c0 from Fin.ext hc₀, show side h₀ = sr from Fin.ext hs₀] at this)
  have ha_of_b : 1 ≤ Sbd.card → S0.card ≤ k - 1 := fun hbpos ↦ by
    obtain ⟨h₁, hh₁⟩ := Finset.card_pos.mp hbpos
    refine (Finset.card_le_card fun h hh ↦ ?_).trans (hy.cross h₁ (Finset.mem_filter.mp hh₁).1)
    simp only [S0, Finset.mem_filter] at hh ⊢; exact ⟨hh.1, hh.2.1 ▸ hh.2.2 ▸ (hinter h₁ hh₁).symm⟩
  have hb_of_a : 2 ≤ S0.card → Sbd.card ≤ k - 2 := fun ha2 ↦
    (Finset.card_le_card hsub_inter).trans (hy.max c0 sr ha2)
  have hdel_le : Sdel.card ≤ (k + 1) * r :=
    (show Sdel.card ≤ k + 1 by rw [Finset.card_union_of_disjoint hdisj]; omega).trans
      (by simpa only [Nat.mul_one] using Nat.mul_le_mul_left (k + 1) hr1)
  have hH'_b : ∀ h ∈ H', h ∈ H ∧ ((corner h).1 = 0 ∨ r < (corner h).1) ∧
      r ≤ (side h).1 ∧ ¬ ((corner h).1 = 0 ∧ (side h).1 = r) := fun h hh ↦ by
    simp only [H', Sdel, S0, Sbd, Finset.mem_sdiff, Finset.mem_union, Finset.mem_filter] at hh
    refine ⟨hh.1, ?_, ?_, fun ⟨hc, hs'⟩ ↦ hh.2 (Or.inl ⟨hh.1, Fin.ext hc, Fin.ext hs'⟩)⟩ <;>
    · by_contra hno; push Not at hno
      first | exact hh.2 (Or.inr ⟨hh.1, Or.inl ⟨by omega, by omega⟩⟩)
            | exact hh.2 (Or.inr ⟨hh.1, Or.inr (by omega)⟩)
  let corner' : ι → Fin (s - r) := fun h ↦
    if (corner h).1 = 0 then ⟨0, by omega⟩ else ⟨(corner h).1 - r, by omega⟩
  let side' : ι → Fin (s - r) := fun h ↦ ⟨(side h).1 - r, by omega⟩
  have hcr'_eq : ∀ {h₁ h₂}, h₁ ∈ H' → h₂ ∈ H' → corner' h₁ = corner' h₂ → corner h₁ = corner h₂ :=
    fun hh₁ hh₂ hceq ↦ by
      have := (hH'_b _ hh₁).2.1; have := (hH'_b _ hh₂).2.1
      have hv := congrArg Fin.val hceq; dsimp only [corner'] at hv
      exact Fin.ext (by split_ifs at hv <;> dsimp only at hv <;> omega)
  have hsd'_eq : ∀ {h₁ h₂}, h₁ ∈ H' → h₂ ∈ H' → side' h₁ = side' h₂ → side h₁ = side h₂ :=
    fun hh₁ hh₂ hseq ↦ by
      have := (hH'_b _ hh₁).2.2.1; have := (hH'_b _ hh₂).2.2.1
      have := congrArg Fin.val hseq; dsimp only [side'] at this; exact Fin.ext (by omega)
  have hsr3 : 3 ≤ s - r := by omega
  have hH'_card : H'.card ≤ k * (s - r - 2) + (s - r) - 3 := by
    refine ih H' corner' side' ⟨?_, fun h₁ hh₁ h₂ hh₂ hce ↦
      hy.inj_corner h₁ (hH'_b h₁ hh₁).1 h₂ (hH'_b h₂ hh₂).1 (hcr'_eq hh₁ hh₂ hce), ?_, ?_, ?_⟩
    · intro h hh; obtain ⟨hhH, hci, hsj, hnot0r⟩ := hH'_b h hh
      have ⟨h1, h2⟩ := hy.noninc h hhH; have : (side h).1 ≠ (corner h).1 := fun e ↦ h1 (Fin.ext e)
      refine ⟨fun heq ↦ by
        have hv := congrArg Fin.val heq; dsimp only [corner', side'] at hv
        split_ifs at hv <;> dsimp only at hv <;> omega, ?_⟩
      dsimp only [corner', side']; split_ifs with hc0'
      · dsimp only
        have : (side h).1 + 1 < s := by
          by_contra hge
          rw [show (side h).1 + 1 = s by omega, Nat.mod_self] at h2; exact h2 hc0'.symm
        rw [Nat.mod_eq_of_lt (by omega : (side h).1 - r + 1 < s - r)]; omega
      · dsimp only; by_cases hjs : (side h).1 + 1 = s
        · rw [show (side h).1 - r + 1 = s - r by omega, Nat.mod_self]; omega
        · rw [Nat.mod_eq_of_lt (by omega : (side h).1 + 1 < s)] at h2
          rw [Nat.mod_eq_of_lt (by omega : (side h).1 - r + 1 < s - r)]; omega
    · intro j'; let j : Fin s := ⟨j'.1 + r, by omega⟩
      exact (Finset.card_le_card (Finset.image_subset_image fun h hh ↦ by
        simp only [Finset.mem_filter] at hh ⊢; obtain ⟨hhH, _, hsj, _⟩ := hH'_b h hh.1
        have : (side h).1 - r = j'.1 := congrArg Fin.val hh.2
        exact ⟨hhH, Fin.ext (by dsimp only [j]; omega)⟩)).trans (hy.side_cap j)
    · intro h' hh'; obtain ⟨hh'H, hc', hs', _⟩ := hH'_b h' hh'
      refine (Finset.card_le_card fun h'' hh'' ↦ ?_).trans (hy.cross h' hh'H)
      simp only [Finset.mem_filter] at hh'' ⊢; obtain ⟨hh''H, hc'', hs'', _⟩ := hH'_b h'' hh''.1
      exact ⟨hh''H, (contract_cyclicInterleaves_iff hr1 hsr3 hc' hs' hc'' hs'').mp hh''.2⟩
    · intro i' j' hge2
      obtain ⟨w, hw⟩ := Finset.card_pos.mp (by omega :
        0 < (H'.filter fun h ↦ corner' h = i' ∧ side' h = j').card)
      simp only [Finset.mem_filter] at hw; obtain ⟨_, hcw, hsw, _⟩ := hH'_b w hw.1
      refine (Finset.card_le_card fun h'' hh'' ↦ ?_).trans
        (hy.max (corner w) (side w) (hge2.trans (Finset.card_le_card fun h hh ↦ by
          simp only [Finset.mem_filter] at hh ⊢
          exact ⟨(hH'_b h hh.1).1, hcr'_eq hh.1 hw.1 (hh.2.1.trans hw.2.1.symm),
            hsd'_eq hh.1 hw.1 (hh.2.2.trans hw.2.2.symm)⟩)))
      simp only [Finset.mem_filter] at hh'' ⊢; obtain ⟨hh''H, hc'', hs'', _⟩ := hH'_b h'' hh''.1
      rw [← hw.2.1, ← hw.2.2] at hh''
      exact ⟨hh''H, (contract_cyclicInterleaves_iff hr1 hsr3 hcw hsw hc'' hs'').mp hh''.2⟩
  have hsplit : H'.card + Sdel.card = H.card := Finset.card_sdiff_add_card_eq_card
    (Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _))
  have : k * (s - r - 2) + k * r = k * (s - 2) := by rw [← Nat.mul_add]; congr 1; omega
  have : (k + 1) * r = k * r + r := by rw [Nat.add_mul, Nat.one_mul]
  omega

/-! ### Main combinatorial Pach–Tóth bound -/

/-- Purely combinatorial Pach–Tóth half-edge counting bound: for `3 ≤ s` and `k ≤ 4`,
any finite set `H` of non-incident corner–side half-edges on an `s`-gon satisfying corner
injectivity, side capacity `≤ k`, pairwise cyclic-interleaving bound `≤ k - 1`, and
multiplicity-`≥ 2` cyclic-interleaving bound `≤ k - 2` has cardinality at most
`k * (s - 2) + s - 3`. -/
theorem card_le_pachToth_of_cyclicInterleaves {ι E : Type*} [DecidableEq E]
    {s k : ℕ} (hs : 3 ≤ s) (hk : k ≤ 4)
    (H : Finset ι) (corner side : ι → Fin s) (edge : ι → E)
    (hnoninc : ∀ h ∈ H, side h ≠ corner h ∧ ((side h).1 + 1) % s ≠ (corner h).1)
    (hinj_corner : ∀ h₁ ∈ H, ∀ h₂ ∈ H, corner h₁ = corner h₂ → edge h₁ = edge h₂ → h₁ = h₂)
    (hside_cap : ∀ j : Fin s, ((H.filter fun h ↦ side h = j).image edge).card ≤ k)
    (hcross : ∀ h₀ ∈ H, (H.filter fun h' ↦
        CyclicInterleaves s (corner h₀) (side h₀) (corner h') (side h')).card ≤ k - 1)
    (hmax : ∀ i j : Fin s, 2 ≤ (H.filter fun h ↦ corner h = i ∧ side h = j).card →
        (H.filter fun h' ↦ CyclicInterleaves s i j (corner h') (side h')).card ≤ k - 2) :
    H.card ≤ k * (s - 2) + s - 3 := by
  by_cases hk0 : k = 0
  · subst hk0
    have : H = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun h hh ↦ by
      have := hside_cap (side h)
      have : 0 < ((H.filter fun x ↦ side x = side h).image edge).card :=
        Finset.card_pos.mpr ⟨edge h, Finset.mem_image.mpr ⟨h, Finset.mem_filter.mpr ⟨hh, rfl⟩, rfl⟩⟩
      omega
    simp [this]
  have hk1 : 1 ≤ k := by omega
  have hy0 : HalfEdgeHyps s k H corner side edge := ⟨hnoninc, hinj_corner, hside_cap, hcross, hmax⟩
  clear hnoninc hinj_corner hside_cap hcross hmax; revert hs H corner side hy0
  induction s using Nat.strong_induction_on with
  | ind s ih =>
    intro hs H corner side hy
    by_cases hs3 : s = 3
    · subst hs3; have := card_le_pachToth_base hk1 hk hy; omega
    by_cases hHne : H.Nonempty
    · obtain ⟨h₀, hh₀, hmin⟩ :=
        Finset.exists_min_image H (fun h ↦ halfSpan s (corner h) (side h)) hHne
      let r := halfSpan s (corner h₀) (side h₀)
      have ⟨hr1, hr2⟩ : 1 ≤ r ∧ 2 * r ≤ s - 1 := by
        have := dist_cases (hy.noninc h₀ hh₀); dsimp only [r]; unfold halfSpan; omega
      let rot (c x : Fin s) : Fin s := ⟨(x.1 + c.1) % s, Nat.mod_lt _ x.pos⟩
      have finish : ∀ (cr sd : ι → Fin s), HalfEdgeHyps s k H cr sd edge →
          (∀ h ∈ H, r ≤ halfSpan s (cr h) (sd h)) → cwDist s (cr h₀) (sd h₀) = r →
          H.card ≤ k * (s - 2) + s - 3 := fun cr sd hy1 hmn1 hcw ↦ by
        let c : Fin s := ⟨(s - (cr h₀).1) % s, Nat.mod_lt _ (cr h₀).pos⟩
        have ⟨hy2, hmn2⟩ := transport_hyps (rot c) (rot ⟨(s - c.1) % s, Nat.mod_lt _ c.pos⟩)
          (rot c) (rot ⟨(s - c.1) % s, Nat.mod_lt _ c.pos⟩) (rot_inv c) (rot_inv' c) (rot_inv c)
          (rot_inv' c) (noninc_rotate c) (cyclicInterleaves_rotate c) (halfSpan_rotate c) hy1 hmn1
        exact card_le_pachToth_normalized (by omega) hk1 hk hr1 hr2 hy2 h₀ hh₀
          (by dsimp only [Function.comp_apply, rot, c]
              rw [Nat.add_mod_mod, show (cr h₀).1 + (s - (cr h₀).1) = s by omega, Nat.mod_self])
          (by rw [← hcw]; unfold cwDist; dsimp only [Function.comp_apply, rot, c]
              rw [Nat.add_mod_mod]; congr 1; omega)
          hmn2 (fun H' cr' sd' hy' ↦ ih (s - r) (by omega) (by omega) H' cr' sd' hy')
      by_cases hdir : cwDist s (corner h₀) (side h₀) ≤ ccwDist s (corner h₀) (side h₀)
      · exact finish corner side hy hmin (by dsimp only [r, halfSpan]; rw [Nat.min_eq_left hdir])
      · let rc (x : Fin s) : Fin s := ⟨(s - x.1) % s, Nat.mod_lt _ x.pos⟩
        let rs (x : Fin s) : Fin s := ⟨(s - 1 - x.1) % s, Nat.mod_lt _ x.pos⟩
        have ⟨hyr, hmnr⟩ := transport_hyps rc rc rs rs reflCorner_invol reflCorner_invol
          reflSide_invol reflSide_invol noninc_reflect cyclicInterleaves_reflect halfSpan_reflect
          hy hmin
        exact finish (rc ∘ corner) (rs ∘ side) hyr hmnr (by
          dsimp only [Function.comp_apply, r, halfSpan]
          rw [cwDist_reflect, Nat.min_eq_right (by omega)])
    · rw [Finset.not_nonempty_iff_eq_empty] at hHne; simp [hHne]

/-- Sharpness at `s = 3`: for every `k : ℕ`, `k` half-edges on a triangle satisfy all hypotheses
of `card_le_pachToth_of_cyclicInterleaves` with `H.card = k = k * (3 - 2) + 3 - 3`. -/
theorem exists_card_eq_pachToth_three (k : ℕ) :
    ∃ (H : Finset (Fin k)) (corner side : Fin k → Fin 3) (edge : Fin k → Fin k),
      (∀ h ∈ H, side h ≠ corner h ∧ ((side h).1 + 1) % 3 ≠ (corner h).1) ∧
      (∀ h₁ ∈ H, ∀ h₂ ∈ H, corner h₁ = corner h₂ → edge h₁ = edge h₂ → h₁ = h₂) ∧
      (∀ j : Fin 3, ((H.filter fun h ↦ side h = j).image edge).card ≤ k) ∧
      (∀ h₀ ∈ H, (H.filter fun h' ↦
          CyclicInterleaves 3 (corner h₀) (side h₀) (corner h') (side h')).card ≤ k - 1) ∧
      (∀ i j : Fin 3, 2 ≤ (H.filter fun h ↦ corner h = i ∧ side h = j).card →
          (H.filter fun h' ↦ CyclicInterleaves 3 i j (corner h') (side h')).card ≤ k - 2) ∧
      H.card = k * (3 - 2) + 3 - 3 := by
  have he : (Finset.univ.filter fun (_ : Fin k) ↦
      CyclicInterleaves 3 ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩) = ∅ :=
    Finset.filter_eq_empty_iff.mpr fun _ _ ↦ CyclicInterleaves.irrefl 3 _ _
  refine ⟨Finset.univ, fun _ ↦ ⟨0, by decide⟩, fun _ ↦ ⟨1, by decide⟩, id,
    fun _ _ ↦ by dsimp only; exact ⟨by decide, by decide⟩, fun _ _ _ _ _ h ↦ h, fun j ↦ by
      rw [Finset.image_id]; exact (Finset.card_le_card (Finset.filter_subset _ _)).trans (by simp),
    fun _ _ ↦ by dsimp only; rw [he, Finset.card_empty]; omega, fun i j hge ↦ by
      dsimp only at hge
      obtain ⟨_, hm⟩ := Finset.card_pos.mp (by omega : 0 < (Finset.univ.filter fun (_ : Fin k) ↦
        (⟨0, by decide⟩ : Fin 3) = i ∧ (⟨1, by decide⟩ : Fin 3) = j).card)
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hm
      rcases hm with ⟨rfl, rfl⟩; rw [he, Finset.card_empty]; omega, by simp⟩

/-- Necessity of `k ≤ 4`: at `s = 3, k = 5`, six half-edges satisfy all five hypotheses of
`card_le_pachToth_of_cyclicInterleaves` yet `5 * (3 - 2) + 3 - 3 < H.card`. -/
theorem exists_card_gt_pachToth_five :
    ∃ (H : Finset (Fin 6)) (corner side : Fin 6 → Fin 3) (edge : Fin 6 → Fin 6),
      (∀ h ∈ H, side h ≠ corner h ∧ ((side h).1 + 1) % 3 ≠ (corner h).1) ∧
      (∀ h₁ ∈ H, ∀ h₂ ∈ H, corner h₁ = corner h₂ → edge h₁ = edge h₂ → h₁ = h₂) ∧
      (∀ j : Fin 3, ((H.filter fun h ↦ side h = j).image edge).card ≤ 5) ∧
      (∀ h₀ ∈ H, (H.filter fun h' ↦
          CyclicInterleaves 3 (corner h₀) (side h₀) (corner h') (side h')).card ≤ 5 - 1) ∧
      (∀ i j : Fin 3, 2 ≤ (H.filter fun h ↦ corner h = i ∧ side h = j).card →
          (H.filter fun h' ↦ CyclicInterleaves 3 i j (corner h') (side h')).card ≤ 5 - 2) ∧
      5 * (3 - 2) + 3 - 3 < H.card :=
  ⟨Finset.univ, fun x ↦ if x.1 < 3 then ⟨0, by decide⟩ else ⟨1, by decide⟩,
    fun x ↦ if x.1 < 3 then ⟨1, by decide⟩ else ⟨2, by decide⟩, id,
    by decide, fun _ _ _ _ _ h ↦ h, by decide, by decide, by decide, by decide⟩

end SimpleGraph
