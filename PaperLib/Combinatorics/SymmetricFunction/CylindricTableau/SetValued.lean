module

public import PaperLib.Combinatorics.SymmetricFunction.CylindricTableau.Loop

import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Powerset

/-!
# Cylindric Set-Valued Tableaux and the Loop-Chain Bijection

Cylindric set-valued tableaux (CSVTs) of skew shape `θ / η` with entries in `Fin r`, their
cardinality and excess statistics, single-letter horizontal-strip characterization, shift
equivalences, and the bijection (`PaperLib.CylindricSetValuedTableau.equivLoopChain`) with chains
of cylindric loops interleaved by cylindric rook and horizontal strips.

## Main definitions

- `PaperLib.CylindricLoop.downBox`, `PaperLib.CylindricLoop.upBox`: vertical adjacency on the
  `(k, m)` cylinder wrapping across the seam `(k - 1, j) ↔ (0, j + m)`.
- `PaperLib.CylindricSetValuedTableau`, `PaperLib.CylindricLoopChain`,
  `PaperLib.CylindricSetValuedTableau.equivLoopChain`: CSVTs (`entryCount`, `excess`), loop chains,
  and the explicit bijection between them.
- `PaperLib.CylindricSetValuedTableau.ofHorizStrip`, `shiftValEquiv`, `shiftRowEquiv`,
  `shiftDiagEquiv`: single-letter CSVTs and shift equivalences.

## Main results

- `PaperLib.CylindricSetValuedTableau.row_max'_le_min'`, `col_max'_lt_min'`, `seam_max'_lt_min'`,
  `skewCard_add_excess`, `mem_entry_iff_mem_skewBoxes_equivLoopChain`,
  `entryCount_eq_sum_equivLoopChain`, `excess_eq_sum_equivLoopChain`,
  `prod_entries_eq_prod_equivLoopChain`, `nonempty_one_iff`, `subsingleton_one`.

## References

- A. S. Buch, *A Littlewood–Richardson rule for the K-theory of Grassmannians*, Acta Math. **189**
  (2002), 37–78, DOI `10.1007/bf02392644`.
- P. McNamara, *Cylindric skew Schur functions*, Adv. Math. **205** (2006), 275–312,
  DOI `10.1016/j.aim.2005.07.011`.
- P. J. McNamara, *Factorial Grothendieck polynomials*, Electron. J. Combin. **13** (2006), R71,
  DOI `10.37236/1097`.
-/

public section

namespace PaperLib

namespace CylindricLoop

section DownBox

variable {k m : ℕ}

/-- The box directly below `b = (i, j)` in the fundamental strip `Fin k × ℤ` of a `(k, m)`
cylinder: `(i + 1, j)` if `i + 1 < k`, and `(0, j + m)` across the seam when `i = k - 1`. -/
def downBox [NeZero k] (m : ℕ) (b : Fin k × ℤ) : Fin k × ℤ :=
  if h : b.1.val + 1 < k then (⟨b.1.val + 1, h⟩, b.2)
  else (⟨0, NeZero.pos k⟩, b.2 + m)

/-- Unfolds `CylindricLoop.downBox` for interior rows `i.val + 1 < k`. -/
theorem downBox_of_lt [NeZero k] {i : Fin k} (h : i.val + 1 < k) (j : ℤ) :
    downBox m (i, j) = (⟨i.val + 1, h⟩, j) := by
  simp [downBox, h]

/-- Unfolds `CylindricLoop.downBox` across the cylinder seam `i = k - 1`. -/
theorem downBox_last [NeZero k] (j : ℤ) :
    downBox m (⟨k - 1, Nat.sub_lt (NeZero.pos k) Nat.one_pos⟩, j) =
      (⟨0, NeZero.pos k⟩, j + m) := by
  have hk := NeZero.pos k
  have hnot : ¬ (k - 1 + 1 < k) := by omega
  simp [downBox, hnot]

/-- Membership of `downBox m (i, j)` in `η.skewBoxes θ` is equivalent to
`η (i + 1) ≤ j < θ (i + 1)`. -/
@[grind =]
theorem downBox_mem_skewBoxes_iff [NeZero k] {η θ : CylindricLoop k m} {b : Fin k × ℤ} :
    downBox m b ∈ η.skewBoxes θ ↔ η ((b.1 : ℤ) + 1) ≤ b.2 ∧ b.2 < θ ((b.1 : ℤ) + 1) := by
  rcases b with ⟨i, j⟩
  unfold downBox
  dsimp only
  split_ifs with h
  · rw [mem_skewBoxes_iff]
    have hcast : ((⟨i.val + 1, h⟩ : Fin k) : ℤ) = (i : ℤ) + 1 := by push_cast; rfl
    dsimp only; rw [hcast]
  · rw [mem_skewBoxes_iff]
    have hlast : (i : ℤ) + 1 = (0 : ℤ) + k := by have := i.isLt; omega
    have h0 : ((⟨0, NeZero.pos k⟩ : Fin k) : ℤ) = 0 := rfl
    dsimp only; rw [hlast, η.periodic, θ.periodic, h0]
    omega

/-- The box directly above `b = (i, j)` in the fundamental strip `Fin k × ℤ` of a `(k, m)`
cylinder: `(i - 1, j)` if `0 < i`, and `(k - 1, j - m)` across the seam when `i = 0`. -/
def upBox [NeZero k] (m : ℕ) (b : Fin k × ℤ) : Fin k × ℤ :=
  if h : 0 < b.1.val then (⟨b.1.val - 1, by omega⟩, b.2)
  else (⟨k - 1, Nat.sub_lt (NeZero.pos k) Nat.one_pos⟩, b.2 - m)

/-- `upBox` is the left inverse of `downBox`. -/
@[simp]
theorem upBox_downBox [NeZero k] (m : ℕ) (b : Fin k × ℤ) : upBox m (downBox m b) = b := by
  rcases b with ⟨i, j⟩
  unfold downBox upBox
  dsimp only
  split_ifs with h1 h2 h3
  · apply Prod.ext
    · apply Fin.ext; dsimp only; omega
    · rfl
  · dsimp only at h2; omega
  · dsimp only at h3; omega
  · apply Prod.ext
    · apply Fin.ext; dsimp only; have := i.isLt; omega
    · dsimp only; omega

/-- `downBox` is the left inverse of `upBox`. -/
@[simp]
theorem downBox_upBox [NeZero k] (m : ℕ) (b : Fin k × ℤ) : downBox m (upBox m b) = b := by
  rcases b with ⟨i, j⟩
  unfold upBox downBox
  dsimp only
  split_ifs with h1 h2 h3
  · apply Prod.ext
    · apply Fin.ext; dsimp only; omega
    · rfl
  · dsimp only at h2; have := i.isLt; omega
  · dsimp only at h3; have := NeZero.pos k; omega
  · apply Prod.ext
    · apply Fin.ext; dsimp only; omega
    · dsimp only; omega

/-- Membership of `upBox m (i, j)` in `η.skewBoxes θ` is equivalent to
`η (i - 1) ≤ j < θ (i - 1)`. -/
@[grind =]
theorem upBox_mem_skewBoxes_iff [NeZero k] {η θ : CylindricLoop k m} {b : Fin k × ℤ} :
    upBox m b ∈ η.skewBoxes θ ↔ η ((b.1 : ℤ) - 1) ≤ b.2 ∧ b.2 < θ ((b.1 : ℤ) - 1) := by
  rcases b with ⟨i, j⟩
  unfold upBox
  dsimp only
  split_ifs with hpos
  · rw [mem_skewBoxes_iff]
    dsimp only
    have hcast : ((⟨i.val - 1, by omega⟩ : Fin k) : ℤ) = (i : ℤ) - 1 := by dsimp only; omega
    rw [hcast]
  · rw [mem_skewBoxes_iff]
    dsimp only
    have hk1 : ((⟨k - 1, Nat.sub_lt (NeZero.pos k) Nat.one_pos⟩ : Fin k) : ℤ) =
        ((i : ℤ) - 1) + k := by have := NeZero.pos k; dsimp only; omega
    rw [hk1, η.periodic, θ.periodic]
    omega

end DownBox

end CylindricLoop

/-- A cylindric set-valued tableau of skew shape `θ / η` on a `(k, m)` cylinder with entries in
`Fin r`: a valid skew shape `η ≤ θ` together with an assignment of a nonempty subset of `Fin r`
to every fundamental-strip box `b ∈ η.skewBoxes θ`, weakly increasing along rows and strictly
increasing along columns (including across the cylinder seam). -/
@[ext]
structure CylindricSetValuedTableau {k m : ℕ} [NeZero k]
    (η θ : CylindricLoop k m) (r : ℕ) where
  /-- Validity of the skew shape `η ≤ θ`. -/
  le : η ≤ θ
  /-- Nonempty set of entries in each box of `θ / η`. -/
  entry : η.skewBoxes θ → Finset (Fin r)
  /-- Every box contains at least one entry. -/
  nonempty' : ∀ b : η.skewBoxes θ, (entry b).Nonempty
  /-- Weak increase along rows: `max T(i, j) ≤ min T(i, j + 1)`. -/
  row_weak' : ∀ (i : Fin k) (j : ℤ) (h₁ : (i, j) ∈ η.skewBoxes θ)
      (h₂ : (i, j + 1) ∈ η.skewBoxes θ),
      ∀ a ∈ entry ⟨(i, j), h₁⟩, ∀ c ∈ entry ⟨(i, j + 1), h₂⟩, a ≤ c
  /-- Strict increase along columns (including across the seam `(k - 1, j) ↦ (0, j + m)`):
  `max T(b) < min T(downBox m b)`. -/
  col_strict' : ∀ (b : Fin k × ℤ) (h₁ : b ∈ η.skewBoxes θ)
      (h₂ : CylindricLoop.downBox m b ∈ η.skewBoxes θ),
      ∀ a ∈ entry ⟨b, h₁⟩, ∀ c ∈ entry ⟨CylindricLoop.downBox m b, h₂⟩, a < c

namespace CylindricSetValuedTableau

section Basic

variable {k m r : ℕ} [NeZero k] {η θ : CylindricLoop k m}

/-- Every box of a cylindric set-valued tableau has a nonempty entry set. -/
theorem nonempty (T : CylindricSetValuedTableau η θ r) (b : η.skewBoxes θ) :
    (T.entry b).Nonempty := T.nonempty' b

/-- Weak row increase in `max' ≤ min'` form. -/
theorem row_max'_le_min' (T : CylindricSetValuedTableau η θ r) (i : Fin k) (j : ℤ)
    (h₁ : (i, j) ∈ η.skewBoxes θ) (h₂ : (i, j + 1) ∈ η.skewBoxes θ) :
    (T.entry ⟨(i, j), h₁⟩).max' (T.nonempty _) ≤
      (T.entry ⟨(i, j + 1), h₂⟩).min' (T.nonempty _) :=
  T.row_weak' i j h₁ h₂ _ (Finset.max'_mem _ (T.nonempty _)) _ (Finset.min'_mem _ (T.nonempty _))

/-- Strict column increase in `max' < min'` form (for interior rows `i.val + 1 < k`). -/
theorem col_max'_lt_min' (T : CylindricSetValuedTableau η θ r) (i : Fin k) (hi : i.val + 1 < k)
    (j : ℤ) (h₁ : (i, j) ∈ η.skewBoxes θ) (h₂ : (⟨i.val + 1, hi⟩, j) ∈ η.skewBoxes θ) :
    (T.entry ⟨(i, j), h₁⟩).max' (T.nonempty _) <
      (T.entry ⟨(⟨i.val + 1, hi⟩, j), h₂⟩).min' (T.nonempty _) := by
  have hdown : CylindricLoop.downBox m (i, j) = (⟨i.val + 1, hi⟩, j) :=
    CylindricLoop.downBox_of_lt hi j
  have h₂' : CylindricLoop.downBox m (i, j) ∈ η.skewBoxes θ := hdown.symm ▸ h₂
  have hlt := T.col_strict' (i, j) h₁ h₂'
    ((T.entry ⟨(i, j), h₁⟩).max' (T.nonempty _)) (Finset.max'_mem _ (T.nonempty _))
    ((T.entry ⟨CylindricLoop.downBox m (i, j), h₂'⟩).min' (T.nonempty _))
    (Finset.min'_mem _ (T.nonempty _))
  have heq : (⟨CylindricLoop.downBox m (i, j), h₂'⟩ : η.skewBoxes θ) =
      ⟨(⟨i.val + 1, hi⟩, j), h₂⟩ := Subtype.ext hdown
  simpa [heq] using hlt

/-- Strict column increase across the cylinder seam `(k - 1, j)` to `(0, j + m)`. -/
theorem seam_max'_lt_min' (T : CylindricSetValuedTableau η θ r) (j : ℤ)
    (h₁ : (⟨k - 1, Nat.sub_lt (NeZero.pos k) Nat.one_pos⟩, j) ∈ η.skewBoxes θ)
    (h₂ : (⟨0, NeZero.pos k⟩, j + m) ∈ η.skewBoxes θ) :
    (T.entry ⟨(⟨k - 1, Nat.sub_lt (NeZero.pos k) Nat.one_pos⟩, j), h₁⟩).max' (T.nonempty _) <
      (T.entry ⟨(⟨0, NeZero.pos k⟩, j + m), h₂⟩).min' (T.nonempty _) := by
  have hdown : CylindricLoop.downBox m (⟨k - 1, Nat.sub_lt (NeZero.pos k) Nat.one_pos⟩, j) =
      (⟨0, NeZero.pos k⟩, j + m) := CylindricLoop.downBox_last j
  have h₂' : CylindricLoop.downBox m (⟨k - 1, Nat.sub_lt (NeZero.pos k) Nat.one_pos⟩, j) ∈
      η.skewBoxes θ := hdown.symm ▸ h₂
  have hlt := T.col_strict' _ h₁ h₂'
    ((T.entry ⟨(⟨k - 1, Nat.sub_lt (NeZero.pos k) Nat.one_pos⟩, j), h₁⟩).max' (T.nonempty _))
    (Finset.max'_mem _ (T.nonempty _))
    ((T.entry ⟨CylindricLoop.downBox m (⟨k - 1, Nat.sub_lt (NeZero.pos k) Nat.one_pos⟩, j),
      h₂'⟩).min' (T.nonempty _))
    (Finset.min'_mem _ (T.nonempty _))
  have heq : (⟨CylindricLoop.downBox m (⟨k - 1, Nat.sub_lt (NeZero.pos k) Nat.one_pos⟩, j),
      h₂'⟩ : η.skewBoxes θ) = ⟨(⟨0, NeZero.pos k⟩, j + m), h₂⟩ := Subtype.ext hdown
  simpa [heq] using hlt

/-- Constructive decidable equality on `CylindricSetValuedTableau η θ r`. -/
instance instDecidableEq : DecidableEq (CylindricSetValuedTableau η θ r) := fun T₁ T₂ ↦
  decidable_of_iff (T₁.entry = T₂.entry)
    ⟨fun h ↦ CylindricSetValuedTableau.ext h, fun h ↦ congrArg CylindricSetValuedTableau.entry h⟩

/-- Constructive `Fintype` instance on `CylindricSetValuedTableau η θ r`. -/
instance instFintype : Fintype (CylindricSetValuedTableau η θ r) := by
  by_cases hle : η ≤ θ
  · let P : (η.skewBoxes θ → Finset (Fin r)) → Prop := fun f ↦
      (∀ b, (f b).Nonempty) ∧
      (∀ (b : η.skewBoxes θ) (h₂ : (b.1.1, b.1.2 + 1) ∈ η.skewBoxes θ),
        ∀ a ∈ f b, ∀ c ∈ f ⟨(b.1.1, b.1.2 + 1), h₂⟩, a ≤ c) ∧
      (∀ (b : η.skewBoxes θ) (h₂ : CylindricLoop.downBox m b.1 ∈ η.skewBoxes θ),
        ∀ a ∈ f b, ∀ c ∈ f ⟨CylindricLoop.downBox m b.1, h₂⟩, a < c)
    have : DecidablePred P := fun f ↦ inferInstanceAs (Decidable (_ ∧ _ ∧ _))
    refine Fintype.ofEquiv {f : η.skewBoxes θ → Finset (Fin r) // P f}
      { toFun := fun ⟨f, hf⟩ ↦
          { le := hle
            entry := f
            nonempty' := hf.1
            row_weak' := fun i j h₁ h₂ ↦ hf.2.1 ⟨(i, j), h₁⟩ h₂
            col_strict' := fun b h₁ h₂ ↦ hf.2.2 ⟨b, h₁⟩ h₂ }
        invFun := fun T ↦ ⟨T.entry, T.nonempty',
          fun ⟨⟨i, j⟩, h₁⟩ h₂ ↦ T.row_weak' i j h₁ h₂,
          fun ⟨b, h₁⟩ h₂ ↦ T.col_strict' b h₁ h₂⟩
        left_inv := fun ⟨_, _⟩ ↦ rfl
        right_inv := fun _ ↦ rfl }
  · have : IsEmpty (CylindricSetValuedTableau η θ r) := ⟨fun T ↦ hle T.le⟩
    exact Fintype.ofIsEmpty

/-- Total number of entries `#T = ∑ b ∈ θ / η, |T(b)|` in the fundamental strip. -/
def entryCount (T : CylindricSetValuedTableau η θ r) : ℕ :=
  ∑ b : η.skewBoxes θ, (T.entry b).card

/-- Unfolds `CylindricSetValuedTableau.entryCount`. -/
theorem entryCount_def (T : CylindricSetValuedTableau η θ r) :
    T.entryCount = ∑ b : η.skewBoxes θ, (T.entry b).card := (rfl)

/-- Every CSVT has at least as many entries as boxes (`|θ / η| ≤ #T`). -/
theorem skewCard_le_entryCount (T : CylindricSetValuedTableau η θ r) :
    η.skewCard θ ≤ T.entryCount := by
  rw [CylindricLoop.skewCard_def, entryCount_def]
  calc (η.skewBoxes θ).card
      = ∑ _b : η.skewBoxes θ, 1 := by simp
    _ ≤ ∑ b : η.skewBoxes θ, (T.entry b).card :=
        Finset.sum_le_sum fun b _ ↦ Finset.Nonempty.card_pos (T.nonempty b)

/-- Excess `#T - |θ / η|` of a cylindric set-valued tableau, giving the exponent of `β`. -/
def excess (T : CylindricSetValuedTableau η θ r) : ℕ :=
  T.entryCount - η.skewCard θ

/-- Unfolds `CylindricSetValuedTableau.excess`. -/
theorem excess_def (T : CylindricSetValuedTableau η θ r) :
    T.excess = T.entryCount - η.skewCard θ := (rfl)

/-- `|θ / η| + T.excess = T.entryCount`. -/
theorem skewCard_add_excess (T : CylindricSetValuedTableau η θ r) :
    η.skewCard θ + T.excess = T.entryCount :=
  Nat.add_sub_of_le T.skewCard_le_entryCount

/-- Excess equals `∑ b ∈ θ / η, (|T(b)| - 1)`. -/
theorem excess_eq_sum (T : CylindricSetValuedTableau η θ r) :
    T.excess = ∑ b : η.skewBoxes θ, ((T.entry b).card - 1) := by
  have h1 : η.skewCard θ = ∑ _b : η.skewBoxes θ, 1 := by
    rw [CylindricLoop.skewCard_def]; simp
  have hadd : η.skewCard θ + ∑ b : η.skewBoxes θ, ((T.entry b).card - 1) = T.entryCount := by
    rw [h1, entryCount_def, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    have hpos := Finset.Nonempty.card_pos (T.nonempty b)
    omega
  rw [excess_def]; omega

/-- A CSVT has `excess = 0` iff every box contains a singleton set (semi-standard tableau). -/
theorem excess_eq_zero_iff (T : CylindricSetValuedTableau η θ r) :
    T.excess = 0 ↔ ∀ b : η.skewBoxes θ, (T.entry b).card = 1 := by
  rw [excess_eq_sum, Finset.sum_eq_zero_iff]
  refine ⟨fun h b ↦ ?_, fun h b _ ↦ by rw [h b]; rfl⟩
  have h1 := h b (Finset.mem_univ b)
  have hpos := Finset.Nonempty.card_pos (T.nonempty b)
  omega

end Basic

end CylindricSetValuedTableau

/-! ### Cylindric loop chains and Lemma 7.1 bijection -/

/-- A sequence `(τ, ρ)` of `r + 1` pairs of `(k, m)`-cylindric loops representing a cylindric
set-valued tableau of shape `θ / η` with entries in `Fin r`:
- `τ 0 = ρ 0 = η` and `τ r = ρ r = θ`;
- `η ≤ ρ a` and `τ a / ρ a` is a cylindric rook strip for every `a : Fin (r + 1)`;
- both `τ (a + 1) / τ a` and `τ (a + 1) / ρ a` are cylindric horizontal strips for every
  `a : Fin r`. -/
@[ext]
structure CylindricLoopChain {k m : ℕ} (η θ : CylindricLoop k m) (r : ℕ) where
  /-- Outer loops `τ^{(a)}` (`0 ≤ a ≤ r`). -/
  tau : Fin (r + 1) → CylindricLoop k m
  /-- Inner rook-removed loops `ρ^{(a)}` (`0 ≤ a ≤ r`). -/
  rho : Fin (r + 1) → CylindricLoop k m
  /-- Initial boundary `τ^{(0)} = η`. -/
  tau_zero : tau 0 = η
  /-- Initial boundary `ρ^{(0)} = η`. -/
  rho_zero : rho 0 = η
  /-- Terminal boundary `τ^{(r)} = θ`. -/
  tau_last : tau (Fin.last r) = θ
  /-- Terminal boundary `ρ^{(r)} = θ`. -/
  rho_last : rho (Fin.last r) = θ
  /-- Containment above the inner boundary: `η ≤ ρ^{(a)}`. -/
  eta_le_rho : ∀ a : Fin (r + 1), η ≤ rho a
  /-- Each `τ^{(a)} / ρ^{(a)}` is a cylindric rook strip. -/
  rook_strip : ∀ a : Fin (r + 1), (rho a).IsCylindricRookStrip (tau a)
  /-- Each `τ^{(a + 1)} / τ^{(a)}` is a cylindric horizontal strip. -/
  horiz_tau : ∀ a : Fin r, (tau a.castSucc).IsCylindricHorizStrip (tau a.succ)
  /-- Each `τ^{(a + 1)} / ρ^{(a)}` is a cylindric horizontal strip. -/
  horiz_rho : ∀ a : Fin r, (rho a.castSucc).IsCylindricHorizStrip (tau a.succ)

namespace CylindricLoopChain

section Basic

variable {k m r : ℕ} {η θ : CylindricLoop k m}

/-- Monotonicity of the outer loop sequence `τ`. -/
theorem tau_mono (C : CylindricLoopChain η θ r) : Monotone C.tau := by
  intro a b hab
  induction b using Fin.inductionOn with
  | zero =>
    have ha : a = 0 := Fin.le_zero_iff.mp hab
    subst ha; exact le_rfl
  | succ b ih =>
    rcases eq_or_lt_of_le hab with rfl | hlt
    · exact le_rfl
    · have hle : a ≤ b.castSucc := Fin.le_castSucc_iff.mpr hlt
      exact (ih hle).trans (CylindricLoop.isCylindricHorizStrip_iff.mp (C.horiz_tau b)).1

/-- Every outer loop satisfies `η ≤ τ^{(a)} ≤ θ`. -/
theorem eta_le_tau_le_theta (C : CylindricLoopChain η θ r) (a : Fin (r + 1)) :
    η ≤ C.tau a ∧ C.tau a ≤ θ :=
  ⟨C.tau_zero.symm.trans_le (C.tau_mono (Fin.zero_le a)),
   (C.tau_mono (Fin.le_last a)).trans_eq C.tau_last⟩

/-- Every inner loop satisfies `η ≤ ρ^{(a)} ≤ τ^{(a)} ≤ θ`. -/
theorem rho_le_tau (C : CylindricLoopChain η θ r) (a : Fin (r + 1)) : C.rho a ≤ C.tau a :=
  (C.rook_strip a).le

/-- Any valid loop chain witnesses `η ≤ θ`. -/
theorem le (C : CylindricLoopChain η θ r) : η ≤ θ := by
  have h := (C.eta_le_tau_le_theta (Fin.last r)).1
  rwa [C.tau_last] at h

/-- Telescoping sum of `|τ^{(a + 1)} / τ^{(a)}|` equals `|θ / η|`. -/
theorem sum_skewCard_tau (C : CylindricLoopChain η θ r) :
    ∑ a : Fin r, (C.tau a.castSucc).skewCard (C.tau a.succ) = η.skewCard θ := by
  have h : ∀ n (hn : n ≤ r),
      ∑ a : Fin n, (C.tau ⟨a.val, by omega⟩).skewCard (C.tau ⟨a.val + 1, by omega⟩) =
        η.skewCard (C.tau ⟨n, by omega⟩) := by
    intro n hn
    induction n with
    | zero =>
      simp only [Finset.univ_eq_empty, Finset.sum_empty]
      have h0 : (⟨0, by omega⟩ : Fin (r + 1)) = 0 := rfl
      rw [h0, C.tau_zero, CylindricLoop.skewCard_self]
    | succ n ih =>
      rw [Fin.sum_univ_castSucc]
      have hcast : ∑ i : Fin n,
          (C.tau ⟨i.castSucc.val, by omega⟩).skewCard (C.tau ⟨i.castSucc.val + 1, by omega⟩) =
          η.skewCard (C.tau ⟨n, by omega⟩) := ih (by omega)
      rw [hcast]
      have h1 : η ≤ C.tau ⟨n, by omega⟩ := (C.eta_le_tau_le_theta ⟨n, by omega⟩).1
      have h2 : C.tau ⟨n, by omega⟩ ≤ C.tau ⟨n + 1, by omega⟩ :=
        C.tau_mono (Fin.le_def.mpr (Nat.le_succ n))
      exact CylindricLoop.skewCard_add h1 h2
  have hr := h r le_rfl
  rw [show (⟨r, Nat.lt_succ_self r⟩ : Fin (r + 1)) = Fin.last r from rfl, C.tau_last] at hr
  exact hr

end Basic

end CylindricLoopChain

namespace CylindricSetValuedTableau

section LoopChainEquiv

variable {k m r : ℕ} [NeZero k] {η θ : CylindricLoop k m}

private lemma row_le_of_lt {T : CylindricSetValuedTableau η θ r} {i : Fin k} {j₁ j₂ : ℤ}
    (h12 : j₁ < j₂) (h₁ : (i, j₁) ∈ η.skewBoxes θ) (h₂ : (i, j₂) ∈ η.skewBoxes θ)
    {a c : Fin r} (ha : a ∈ T.entry ⟨(i, j₁), h₁⟩) (hc : c ∈ T.entry ⟨(i, j₂), h₂⟩) :
    a ≤ c := by
  have haux : ∀ d : ℕ, ∀ (h₂ : (i, j₁ + 1 + (d : ℤ)) ∈ η.skewBoxes θ) (c : Fin r),
      c ∈ T.entry ⟨(i, j₁ + 1 + (d : ℤ)), h₂⟩ → a ≤ c := by
    intro d
    induction d with
    | zero =>
      intro h₂ c hc
      have heq : j₁ + 1 + ((0 : ℕ) : ℤ) = j₁ + 1 := by simp
      have h₂' : (i, j₁ + 1) ∈ η.skewBoxes θ := heq ▸ h₂
      have hc' : c ∈ T.entry ⟨(i, j₁ + 1), h₂'⟩ := by
        have hsub : (⟨(i, j₁ + 1 + ((0 : ℕ) : ℤ)), h₂⟩ : η.skewBoxes θ) = ⟨(i, j₁ + 1), h₂'⟩ :=
          Subtype.ext (Prod.ext rfl heq)
        exact hsub ▸ hc
      exact T.row_weak' i j₁ h₁ h₂' a ha c hc'
    | succ d ih =>
      intro h₂ c hc
      have hb₁ := CylindricLoop.mem_skewBoxes_iff.mp h₁
      have hb₂ := CylindricLoop.mem_skewBoxes_iff.mp h₂
      dsimp only at hb₁ hb₂
      have hmid : (i, j₁ + 1 + (d : ℤ)) ∈ η.skewBoxes θ :=
        CylindricLoop.mem_skewBoxes_iff.mpr (by dsimp only; omega)
      obtain ⟨b, hb⟩ := T.nonempty ⟨(i, j₁ + 1 + (d : ℤ)), hmid⟩
      have h1 : a ≤ b := ih hmid b hb
      have hstep : j₁ + 1 + ((d + 1 : ℕ) : ℤ) = (j₁ + 1 + (d : ℤ)) + 1 := by push_cast; ring
      have h₂' : (i, (j₁ + 1 + (d : ℤ)) + 1) ∈ η.skewBoxes θ := hstep ▸ h₂
      have hc' : c ∈ T.entry ⟨(i, (j₁ + 1 + (d : ℤ)) + 1), h₂'⟩ := by
        have hsub : (⟨(i, j₁ + 1 + ((d + 1 : ℕ) : ℤ)), h₂⟩ : η.skewBoxes θ) =
            ⟨(i, (j₁ + 1 + (d : ℤ)) + 1), h₂'⟩ := Subtype.ext (Prod.ext rfl hstep)
        exact hsub ▸ hc
      exact h1.trans (T.row_weak' i (j₁ + 1 + (d : ℤ)) hmid h₂' b hb c hc')
  obtain ⟨d, hd⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.mpr (Int.add_one_le_of_lt h12))
  have hj2 : j₂ = j₁ + 1 + (d : ℤ) := by omega
  subst hj2
  exact haux d h₂ c hc

private def tauVal (T : CylindricSetValuedTableau η θ r) (a : Fin (r + 1)) (i : Fin k) : ℤ :=
  η i + ((Finset.Ico (η i) (θ i)).filter fun j ↦
    ∃ h : (i, j) ∈ η.skewBoxes θ, ∃ x ∈ T.entry ⟨(i, j), h⟩, (x : ℕ) < a.val).card

private def rhoVal (T : CylindricSetValuedTableau η θ r) (a : Fin (r + 1)) (i : Fin k) : ℤ :=
  η i + ((Finset.Ico (η i) (θ i)).filter fun j ↦
    ∃ h : (i, j) ∈ η.skewBoxes θ,
      (∃ x ∈ T.entry ⟨(i, j), h⟩, (x : ℕ) < a.val) ∧
        ∀ ha : a.val < r, ⟨a.val, ha⟩ ∉ T.entry ⟨(i, j), h⟩).card

private lemma card_filter_Ico_eq_iff {l u : ℤ} {P : ℤ → Prop} [DecidablePred P]
    (hdown : ∀ j₁ j₂, l ≤ j₁ → j₁ < j₂ → j₂ < u → P j₂ → P j₁) (j : ℤ)
    (hj1 : l ≤ j) (hj2 : j < u) :
    j < l + ((Finset.Ico l u).filter P).card ↔ P j := by
  set S := (Finset.Ico l u).filter P
  constructor
  · intro hlt
    by_contra hnot
    have hsub : S ⊆ Finset.Ico l j := by
      intro x hx
      rw [Finset.mem_filter, Finset.mem_Ico] at hx
      rw [Finset.mem_Ico]
      refine ⟨hx.1.1, ?_⟩
      by_contra hge
      push Not at hge
      rcases eq_or_lt_of_le hge with rfl | hgt
      · exact hnot hx.2
      · exact hnot (hdown j x hj1 hgt hx.1.2 hx.2)
    have hcard := Finset.card_le_card hsub
    rw [Int.card_Ico] at hcard
    omega
  · intro hP
    have hsub : Finset.Ico l (j + 1) ⊆ S := by
      intro x hx
      rw [Finset.mem_Ico] at hx
      rw [Finset.mem_filter, Finset.mem_Ico]
      refine ⟨⟨hx.1, by omega⟩, ?_⟩
      rcases eq_or_lt_of_le (Int.le_of_lt_add_one hx.2) with rfl | hlt
      · exact hP
      · exact hdown x j hx.1 hlt hj2 hP
    have hcard := Finset.card_le_card hsub
    rw [Int.card_Ico] at hcard
    omega

private lemma lt_tauVal_iff (T : CylindricSetValuedTableau η θ r) (a : Fin (r + 1)) (i : Fin k)
    (j : ℤ) (h : (i, j) ∈ η.skewBoxes θ) :
    j < tauVal T a i ↔ ∃ x ∈ T.entry ⟨(i, j), h⟩, (x : ℕ) < a.val := by
  have hb := CylindricLoop.mem_skewBoxes_iff.mp h
  dsimp only at hb
  unfold tauVal
  rw [card_filter_Ico_eq_iff _ j hb.1 hb.2]
  · exact ⟨fun ⟨_, hx⟩ ↦ hx, fun hx ↦ ⟨h, hx⟩⟩
  · rintro j₁ j₂ h1 h12 h2 ⟨h₂, x, hx, hxa⟩
    have h₁ : (i, j₁) ∈ η.skewBoxes θ :=
      CylindricLoop.mem_skewBoxes_iff.mpr (by dsimp only; omega)
    obtain ⟨y, hy⟩ := T.nonempty ⟨(i, j₁), h₁⟩
    have hle : y.val ≤ x.val := row_le_of_lt h12 h₁ h₂ hy hx
    exact ⟨h₁, y, hy, hle.trans_lt hxa⟩

private lemma lt_rhoVal_iff (T : CylindricSetValuedTableau η θ r) (a : Fin (r + 1)) (i : Fin k)
    (j : ℤ) (h : (i, j) ∈ η.skewBoxes θ) :
    j < rhoVal T a i ↔
      (∃ x ∈ T.entry ⟨(i, j), h⟩, (x : ℕ) < a.val) ∧
        ∀ ha : a.val < r, ⟨a.val, ha⟩ ∉ T.entry ⟨(i, j), h⟩ := by
  have hb := CylindricLoop.mem_skewBoxes_iff.mp h
  dsimp only at hb
  unfold rhoVal
  rw [card_filter_Ico_eq_iff _ j hb.1 hb.2]
  · exact ⟨fun ⟨_, hx⟩ ↦ hx, fun hx ↦ ⟨h, hx⟩⟩
  · rintro j₁ j₂ h1 h12 h2 ⟨h₂, ⟨x, hx, hxa⟩, _⟩
    have h₁ : (i, j₁) ∈ η.skewBoxes θ :=
      CylindricLoop.mem_skewBoxes_iff.mpr (by dsimp only; omega)
    obtain ⟨y, hy⟩ := T.nonempty ⟨(i, j₁), h₁⟩
    have hle : y.val ≤ x.val := row_le_of_lt h12 h₁ h₂ hy hx
    refine ⟨h₁, ⟨y, hy, hle.trans_lt hxa⟩, fun ha hmem ↦ ?_⟩
    have hle' : a.val ≤ x.val := row_le_of_lt h12 h₁ h₂ hmem hx
    omega

private lemma eta_le_tauVal_le_theta (T : CylindricSetValuedTableau η θ r) (a : Fin (r + 1))
    (i : Fin k) : η i ≤ tauVal T a i ∧ tauVal T a i ≤ θ i := by
  unfold tauVal
  have hle : η i ≤ θ i := T.le i
  have hcard : ((Finset.Ico (η i) (θ i)).filter (fun j ↦
      ∃ h : (i, j) ∈ η.skewBoxes θ, ∃ x ∈ T.entry ⟨(i, j), h⟩, (x : ℕ) < a.val)).card ≤
      (Finset.Ico (η i) (θ i)).card := Finset.card_filter_le _ _
  rw [Int.card_Ico] at hcard
  omega

private lemma eta_le_rhoVal_le_tauVal (T : CylindricSetValuedTableau η θ r) (a : Fin (r + 1))
    (i : Fin k) : η i ≤ rhoVal T a i ∧ rhoVal T a i ≤ tauVal T a i := by
  unfold rhoVal tauVal
  have hsub : (Finset.Ico (η i) (θ i)).filter (fun j ↦
      ∃ h : (i, j) ∈ η.skewBoxes θ,
        (∃ x ∈ T.entry ⟨(i, j), h⟩, (x : ℕ) < a.val) ∧
          ∀ ha : a.val < r, ⟨a.val, ha⟩ ∉ T.entry ⟨(i, j), h⟩) ⊆
      (Finset.Ico (η i) (θ i)).filter (fun j ↦
        ∃ h : (i, j) ∈ η.skewBoxes θ, ∃ x ∈ T.entry ⟨(i, j), h⟩, (x : ℕ) < a.val) := by
    intro j hj
    rw [Finset.mem_filter] at hj ⊢
    exact ⟨hj.1, hj.2.1, hj.2.2.1⟩
  have hcard := Finset.card_le_card hsub
  omega

private lemma downBox_witness_of_lt {T : CylindricSetValuedTableau η θ r} {a : Fin (r + 1)}
    {i : Fin k} {j : ℤ} (hj_ge : η i ≤ j)
    (hlt : j < if h : i.val + 1 < k then tauVal T a ⟨i.val + 1, h⟩
      else tauVal T a ⟨0, NeZero.pos k⟩ - m) :
    (i, j) ∈ η.skewBoxes θ ∧
      ∃ (hb₂ : CylindricLoop.downBox m (i, j) ∈ η.skewBoxes θ) (x : Fin r),
        x ∈ T.entry ⟨CylindricLoop.downBox m (i, j), hb₂⟩ ∧ (x : ℕ) < a.val := by
  have hbd : j < θ ((i : ℤ) + 1) := by
    split_ifs at hlt with h
    · have h2 := (eta_le_tauVal_le_theta T a ⟨i.val + 1, h⟩).2
      have hcast : ((⟨i.val + 1, h⟩ : Fin k) : ℤ) = (i : ℤ) + 1 := by push_cast; rfl
      rw [hcast] at h2; omega
    · have h2 := (eta_le_tauVal_le_theta T a ⟨0, NeZero.pos k⟩).2
      have hlast : (i : ℤ) + 1 = (0 : ℤ) + k := by have := i.isLt; omega
      have h0 : ((⟨0, NeZero.pos k⟩ : Fin k) : ℤ) = 0 := rfl
      rw [hlast, θ.periodic, ← h0]; omega
  have hj_lt : j < θ i := hbd.trans_le (θ.antitone (by omega))
  have hb₁ : (i, j) ∈ η.skewBoxes θ :=
    CylindricLoop.mem_skewBoxes_iff.mpr (by dsimp only; exact ⟨hj_ge, hj_lt⟩)
  have hb₂ : CylindricLoop.downBox m (i, j) ∈ η.skewBoxes θ :=
    CylindricLoop.downBox_mem_skewBoxes_iff.mpr (by
      dsimp only; exact ⟨(η.antitone (by omega)).trans hj_ge, hbd⟩)
  refine ⟨hb₁, hb₂, ?_⟩
  split_ifs at hlt with h
  · have hdown : CylindricLoop.downBox m (i, j) = (⟨i.val + 1, h⟩, j) :=
      CylindricLoop.downBox_of_lt h j
    have hb₂' : (⟨i.val + 1, h⟩, j) ∈ η.skewBoxes θ := hdown ▸ hb₂
    obtain ⟨x, hx, hxa⟩ := (lt_tauVal_iff T a ⟨i.val + 1, h⟩ j hb₂').mp hlt
    have heq : (⟨(⟨i.val + 1, h⟩, j), hb₂'⟩ : η.skewBoxes θ) =
        ⟨CylindricLoop.downBox m (i, j), hb₂⟩ := Subtype.ext hdown.symm
    exact ⟨x, heq ▸ hx, hxa⟩
  · have hi_last : i = ⟨k - 1, Nat.sub_lt (NeZero.pos k) Nat.one_pos⟩ := by
      apply Fin.ext; dsimp only; have := i.isLt; omega
    subst hi_last
    have hdown : CylindricLoop.downBox m (⟨k - 1, Nat.sub_lt (NeZero.pos k) Nat.one_pos⟩, j) =
        (⟨0, NeZero.pos k⟩, j + m) := CylindricLoop.downBox_last j
    have hb₂' : (⟨0, NeZero.pos k⟩, j + m) ∈ η.skewBoxes θ := hdown ▸ hb₂
    obtain ⟨x, hx, hxa⟩ := (lt_tauVal_iff T a ⟨0, NeZero.pos k⟩ (j + m) hb₂').mp (by omega)
    have heq : (⟨(⟨0, NeZero.pos k⟩, j + m), hb₂'⟩ : η.skewBoxes θ) =
        ⟨CylindricLoop.downBox m (⟨k - 1, Nat.sub_lt (NeZero.pos k) Nat.one_pos⟩, j), hb₂⟩ :=
      Subtype.ext hdown.symm
    exact ⟨x, heq ▸ hx, hxa⟩

private lemma step_down_tauVal (T : CylindricSetValuedTableau η θ r) (a : Fin (r + 1))
    (i : Fin k) :
    (if h : i.val + 1 < k then tauVal T a ⟨i.val + 1, h⟩
      else tauVal T a ⟨0, NeZero.pos k⟩ - m) ≤ tauVal T a i := by
  by_contra hlt
  push Not at hlt
  obtain ⟨hb₁, hb₂, x, hx, hxa⟩ :=
    downBox_witness_of_lt (T := T) (a := a) (eta_le_tauVal_le_theta T a i).1 hlt
  obtain ⟨y, hy⟩ := T.nonempty ⟨(i, tauVal T a i), hb₁⟩
  have hyx : y.val < x.val := T.col_strict' (i, tauVal T a i) hb₁ hb₂ y hy x hx
  exact lt_irrefl _ ((lt_tauVal_iff T a i (tauVal T a i) hb₁).mpr ⟨y, hy, hyx.trans hxa⟩)

private lemma step_down_rhoVal (T : CylindricSetValuedTableau η θ r) (a : Fin (r + 1))
    (i : Fin k) :
    (if h : i.val + 1 < k then rhoVal T a ⟨i.val + 1, h⟩
      else rhoVal T a ⟨0, NeZero.pos k⟩ - m) ≤ rhoVal T a i := by
  by_contra hlt
  push Not at hlt
  have hlt' : rhoVal T a i < if h : i.val + 1 < k then tauVal T a ⟨i.val + 1, h⟩
      else tauVal T a ⟨0, NeZero.pos k⟩ - m := by
    split_ifs at hlt ⊢ with h
    · exact hlt.trans_le (eta_le_rhoVal_le_tauVal T a ⟨i.val + 1, h⟩).2
    · have := (eta_le_rhoVal_le_tauVal T a ⟨0, NeZero.pos k⟩).2; omega
  obtain ⟨hb₁, hb₂, x, hx, hxa⟩ :=
    downBox_witness_of_lt (T := T) (a := a) (eta_le_rhoVal_le_tauVal T a i).1 hlt'
  obtain ⟨y, hy⟩ := T.nonempty ⟨(i, rhoVal T a i), hb₁⟩
  have hyx : y.val < x.val := T.col_strict' (i, rhoVal T a i) hb₁ hb₂ y hy x hx
  have hnot_a : ∀ ha : a.val < r, ⟨a.val, ha⟩ ∉ T.entry ⟨(i, rhoVal T a i), hb₁⟩ :=
    fun ha hmem ↦ by
      have hlt_ax : a.val < x.val := T.col_strict' (i, rhoVal T a i) hb₁ hb₂ ⟨a.val, ha⟩ hmem x hx
      omega
  exact lt_irrefl _
    ((lt_rhoVal_iff T a i (rhoVal T a i) hb₁).mpr ⟨⟨y, hy, hyx.trans hxa⟩, hnot_a⟩)

omit [NeZero k] in
private lemma antitone_of_step_fin {f : Fin k → ℤ}
    (hstep : ∀ i : Fin k, (h : i.val + 1 < k) → f ⟨i.val + 1, h⟩ ≤ f i) : Antitone f := by
  intro i j hij
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hij
  have haux : ∀ n (hn : i.val + n < k), f ⟨i.val + n, hn⟩ ≤ f i := by
    intro n
    induction n with
    | zero => intro _; exact le_rfl
    | succ n ih =>
      intro hn
      have h1 := hstep ⟨i.val + n, by omega⟩ hn
      exact h1.trans (ih (by omega))
  have hj : j = ⟨i.val + d, by omega⟩ := Fin.ext (by omega)
  rw [hj]
  exact haux d (by omega)

private def tauLoop (T : CylindricSetValuedTableau η θ r) (a : Fin (r + 1)) :
    CylindricLoop k m :=
  CylindricLoop.ofFin (tauVal T a)
    (antitone_of_step_fin fun i h ↦ by simpa [h] using step_down_tauVal T a i)
    (by
      have h := step_down_tauVal T a ⟨k - 1, Nat.sub_lt (NeZero.pos k) Nat.one_pos⟩
      have hnot : ¬ (k - 1 + 1 < k) := by have := NeZero.pos k; omega
      simpa [hnot] using h)

private def rhoLoop (T : CylindricSetValuedTableau η θ r) (a : Fin (r + 1)) :
    CylindricLoop k m :=
  CylindricLoop.ofFin (rhoVal T a)
    (antitone_of_step_fin fun i h ↦ by simpa [h] using step_down_rhoVal T a i)
    (by
      have h := step_down_rhoVal T a ⟨k - 1, Nat.sub_lt (NeZero.pos k) Nat.one_pos⟩
      have hnot : ¬ (k - 1 + 1 < k) := by have := NeZero.pos k; omega
      simpa [hnot] using h)

private lemma tauLoop_succ_apply (T : CylindricSetValuedTableau η θ r) (a : Fin (r + 1))
    (i : Fin k) :
    tauLoop T a ((i : ℤ) + 1) =
      if h : i.val + 1 < k then tauVal T a ⟨i.val + 1, h⟩
      else tauVal T a ⟨0, NeZero.pos k⟩ - m := by
  split_ifs with h
  · have hcast : ((⟨i.val + 1, h⟩ : Fin k) : ℤ) = (i : ℤ) + 1 := by push_cast; rfl
    rw [← hcast, tauLoop, CylindricLoop.ofFin_apply_fin]
  · have hlast : (i : ℤ) + 1 = (0 : ℤ) + k := by have := i.isLt; omega
    have h0 : ((⟨0, NeZero.pos k⟩ : Fin k) : ℤ) = 0 := rfl
    rw [hlast, (tauLoop T a).periodic, ← h0, tauLoop, CylindricLoop.ofFin_apply_fin]

private lemma mem_entry_iff_mem_tau_rho (T : CylindricSetValuedTableau η θ r)
    (a : Fin r) (b : Fin k × ℤ) (hb : b ∈ η.skewBoxes θ) :
    a ∈ T.entry ⟨b, hb⟩ ↔ b ∈ (rhoLoop T a.castSucc).skewBoxes (tauLoop T a.succ) := by
  rw [CylindricLoop.mem_skewBoxes_iff, rhoLoop, tauLoop, CylindricLoop.ofFin_apply_fin,
    CylindricLoop.ofFin_apply_fin, ← not_lt, lt_rhoVal_iff T a.castSucc b.1 b.2 hb,
    lt_tauVal_iff T a.succ b.1 b.2 hb]
  constructor
  · intro ha
    refine ⟨fun ⟨_, hnot⟩ ↦ hnot a.isLt ha, ⟨a, ha, Nat.lt_succ_self a.val⟩⟩
  · rintro ⟨hnot, ⟨x, hx, hxa⟩⟩
    rcases eq_or_lt_of_le (Nat.le_of_lt_succ hxa) with heq | hlt
    · have hxa' : x = a := Fin.ext heq
      exact hxa' ▸ hx
    · by_contra ha
      exact hnot ⟨⟨x, hx, hlt⟩, fun _ hmem ↦ ha hmem⟩

private lemma tauVal_mono_succ (T : CylindricSetValuedTableau η θ r) (a : Fin r) (i : Fin k) :
    tauVal T a.castSucc i ≤ tauVal T a.succ i := by
  unfold tauVal
  have hsub : (Finset.Ico (η i) (θ i)).filter (fun j ↦
      ∃ h : (i, j) ∈ η.skewBoxes θ, ∃ x ∈ T.entry ⟨(i, j), h⟩, (x : ℕ) < a.castSucc.val) ⊆
    (Finset.Ico (η i) (θ i)).filter (fun j ↦
      ∃ h : (i, j) ∈ η.skewBoxes θ, ∃ x ∈ T.entry ⟨(i, j), h⟩, (x : ℕ) < a.succ.val) := by
    intro j hj
    rw [Finset.mem_filter] at hj ⊢
    obtain ⟨h, x, hx, hlt⟩ := hj.2
    exact ⟨hj.1, h, x, hx, Nat.lt_succ_of_lt hlt⟩
  have hcard := Finset.card_le_card hsub
  omega

private def toLoopChain (T : CylindricSetValuedTableau η θ r) : CylindricLoopChain η θ r where
  tau := tauLoop T
  rho := rhoLoop T
  tau_zero := CylindricLoop.ext_fin fun i ↦ by
    rw [tauLoop, CylindricLoop.ofFin_apply_fin]; unfold tauVal; simp
  rho_zero := CylindricLoop.ext_fin fun i ↦ by
    rw [rhoLoop, CylindricLoop.ofFin_apply_fin]; unfold rhoVal; simp
  tau_last := CylindricLoop.ext_fin fun i ↦ by
    rw [tauLoop, CylindricLoop.ofFin_apply_fin]
    unfold tauVal
    have hfilt : (Finset.Ico (η i) (θ i)).filter (fun j ↦
        ∃ h : (i, j) ∈ η.skewBoxes θ,
          ∃ x ∈ T.entry ⟨(i, j), h⟩, (x : ℕ) < (Fin.last r).val) =
        Finset.Ico (η i) (θ i) := by
      refine Finset.filter_true_of_mem fun j hj ↦ ?_
      have hb : (i, j) ∈ η.skewBoxes θ :=
        CylindricLoop.mem_skewBoxes_iff.mpr (Finset.mem_Ico.mp hj)
      obtain ⟨x, hx⟩ := T.nonempty ⟨(i, j), hb⟩
      exact ⟨hb, x, hx, x.isLt⟩
    rw [hfilt, Int.card_Ico]
    have hle : η i ≤ θ i := T.le i
    omega
  rho_last := CylindricLoop.ext_fin fun i ↦ by
    rw [rhoLoop, CylindricLoop.ofFin_apply_fin]
    unfold rhoVal
    have hfilt : (Finset.Ico (η i) (θ i)).filter (fun j ↦
        ∃ h : (i, j) ∈ η.skewBoxes θ,
          (∃ x ∈ T.entry ⟨(i, j), h⟩, (x : ℕ) < (Fin.last r).val) ∧
            ∀ ha : (Fin.last r).val < r, ⟨(Fin.last r).val, ha⟩ ∉ T.entry ⟨(i, j), h⟩) =
        Finset.Ico (η i) (θ i) := by
      refine Finset.filter_true_of_mem fun j hj ↦ ?_
      have hb : (i, j) ∈ η.skewBoxes θ :=
        CylindricLoop.mem_skewBoxes_iff.mpr (Finset.mem_Ico.mp hj)
      obtain ⟨x, hx⟩ := T.nonempty ⟨(i, j), hb⟩
      exact ⟨hb, ⟨x, hx, x.isLt⟩, fun ha ↦ absurd ha (lt_irrefl r)⟩
    rw [hfilt, Int.card_Ico]
    have hle : η i ≤ θ i := T.le i
    omega
  eta_le_rho a := CylindricLoop.le_iff_fin.mpr fun i ↦ by
    rw [rhoLoop, CylindricLoop.ofFin_apply_fin]
    exact (eta_le_rhoVal_le_tauVal T a i).1
  rook_strip a := CylindricLoop.isCylindricRookStrip_iff_fin.mpr fun i ↦ by
    refine ⟨?_, ?_, ?_⟩
    · rw [rhoLoop, tauLoop, CylindricLoop.ofFin_apply_fin, CylindricLoop.ofFin_apply_fin]
      exact (eta_le_rhoVal_le_tauVal T a i).2
    · rw [tauLoop_succ_apply, rhoLoop, CylindricLoop.ofFin_apply_fin]
      by_contra hlt
      push Not at hlt
      obtain ⟨hb₁, hb₂, x, hx, hxa⟩ :=
        downBox_witness_of_lt (T := T) (a := a) (eta_le_rhoVal_le_tauVal T a i).1 hlt
      obtain ⟨y, hy⟩ := T.nonempty ⟨(i, rhoVal T a i), hb₁⟩
      have hyx : y.val < x.val := T.col_strict' (i, rhoVal T a i) hb₁ hb₂ y hy x hx
      have hnot_a : ∀ ha : a.val < r, ⟨a.val, ha⟩ ∉ T.entry ⟨(i, rhoVal T a i), hb₁⟩ :=
        fun ha hmem ↦ by
          have hlt' : a.val < x.val :=
            T.col_strict' (i, rhoVal T a i) hb₁ hb₂ ⟨a.val, ha⟩ hmem x hx
          omega
      exact lt_irrefl _
        ((lt_rhoVal_iff T a i (rhoVal T a i) hb₁).mpr ⟨⟨y, hy, hyx.trans hxa⟩, hnot_a⟩)
    · rw [rhoLoop, tauLoop, CylindricLoop.ofFin_apply_fin, CylindricLoop.ofFin_apply_fin]
      by_contra hlt
      push Not at hlt
      set j := rhoVal T a i
      have hj_ge : η i ≤ j := (eta_le_rhoVal_le_tauVal T a i).1
      have hj1_lt : j + 1 < θ i := by have := (eta_le_tauVal_le_theta T a i).2; omega
      have hb₁ : (i, j) ∈ η.skewBoxes θ :=
        CylindricLoop.mem_skewBoxes_iff.mpr (by dsimp only; omega)
      have hb₂ : (i, j + 1) ∈ η.skewBoxes θ :=
        CylindricLoop.mem_skewBoxes_iff.mpr (by dsimp only; omega)
      obtain ⟨x, hx, hxa⟩ := (lt_tauVal_iff T a i (j + 1) hb₂).mp (by omega)
      obtain ⟨y, hy⟩ := T.nonempty ⟨(i, j), hb₁⟩
      have hyx : y.val ≤ x.val := T.row_weak' i j hb₁ hb₂ y hy x hx
      have hnot_a : ∀ ha : a.val < r, ⟨a.val, ha⟩ ∉ T.entry ⟨(i, j), hb₁⟩ := fun ha hmem ↦ by
        have hle' : a.val ≤ x.val := T.row_weak' i j hb₁ hb₂ ⟨a.val, ha⟩ hmem x hx
        omega
      exact lt_irrefl j ((lt_rhoVal_iff T a i j hb₁).mpr ⟨⟨y, hy, hyx.trans_lt hxa⟩, hnot_a⟩)
  horiz_tau a := CylindricLoop.isCylindricHorizStrip_iff_fin.mpr fun i ↦ by
    refine ⟨?_, ?_⟩
    · rw [tauLoop, tauLoop, CylindricLoop.ofFin_apply_fin, CylindricLoop.ofFin_apply_fin]
      exact tauVal_mono_succ T a i
    · rw [tauLoop_succ_apply, tauLoop, CylindricLoop.ofFin_apply_fin]
      by_contra hlt
      push Not at hlt
      obtain ⟨hb₁, hb₂, x, hx, hxa⟩ :=
        downBox_witness_of_lt (T := T) (a := a.succ) (eta_le_tauVal_le_theta T a.castSucc i).1 hlt
      obtain ⟨y, hy⟩ := T.nonempty ⟨(i, tauVal T a.castSucc i), hb₁⟩
      have hyx : y.val < x.val := T.col_strict' (i, tauVal T a.castSucc i) hb₁ hb₂ y hy x hx
      have hya : y.val < a.castSucc.val := by
        have hx' : x.val < a.val + 1 := hxa
        change y.val < a.val; omega
      exact lt_irrefl _
        ((lt_tauVal_iff T a.castSucc i (tauVal T a.castSucc i) hb₁).mpr ⟨y, hy, hya⟩)
  horiz_rho a := CylindricLoop.isCylindricHorizStrip_iff_fin.mpr fun i ↦ by
    refine ⟨?_, ?_⟩
    · rw [rhoLoop, tauLoop, CylindricLoop.ofFin_apply_fin, CylindricLoop.ofFin_apply_fin]
      exact (eta_le_rhoVal_le_tauVal T a.castSucc i).2.trans (tauVal_mono_succ T a i)
    · rw [tauLoop_succ_apply, rhoLoop, CylindricLoop.ofFin_apply_fin]
      by_contra hlt
      push Not at hlt
      obtain ⟨hb₁, hb₂, x, hx, hxa⟩ :=
        downBox_witness_of_lt (T := T) (a := a.succ) (eta_le_rhoVal_le_tauVal T a.castSucc i).1 hlt
      obtain ⟨y, hy⟩ := T.nonempty ⟨(i, rhoVal T a.castSucc i), hb₁⟩
      have hyx : y.val < x.val := T.col_strict' (i, rhoVal T a.castSucc i) hb₁ hb₂ y hy x hx
      have hya : y.val < a.castSucc.val := by
        have hx' : x.val < a.val + 1 := hxa
        change y.val < a.val; omega
      have hnot_a : ∀ ha : a.castSucc.val < r,
          ⟨a.castSucc.val, ha⟩ ∉ T.entry ⟨(i, rhoVal T a.castSucc i), hb₁⟩ := fun ha hmem ↦ by
        have hlt' : a.castSucc.val < x.val :=
          T.col_strict' (i, rhoVal T a.castSucc i) hb₁ hb₂ ⟨a.castSucc.val, ha⟩ hmem x hx
        have hax : a.val < x.val := hlt'
        have hx' : x.val < a.val + 1 := hxa
        omega
      exact lt_irrefl _
        ((lt_rhoVal_iff T a.castSucc i (rhoVal T a.castSucc i) hb₁).mpr ⟨⟨y, hy, hya⟩, hnot_a⟩)

omit [NeZero k] in
private lemma exists_least_tau_lt (C : CylindricLoopChain η θ r) (a : Fin (r + 1)) (i : Fin k)
    (j : ℤ) (hj1 : η i ≤ j) (hj2 : j < C.tau a i) :
    ∃ x : Fin r, x.val < a.val ∧ C.rho x.castSucc i ≤ j ∧ j < C.tau x.succ i := by
  have hEx : ∃ n : ℕ, ∃ h : n < a.val, j < C.tau ⟨n + 1, by have := a.isLt; omega⟩ i := by
    rcases Nat.eq_zero_or_pos a.val with ha0 | ha_pos
    · exfalso
      have ha' : a = 0 := Fin.ext ha0
      rw [ha', C.tau_zero] at hj2; omega
    · refine ⟨a.val - 1, Nat.sub_lt ha_pos Nat.one_pos, ?_⟩
      have heq : (⟨a.val - 1 + 1, by have := a.isLt; omega⟩ : Fin (r + 1)) = a :=
        Fin.ext (by dsimp only; omega)
      rw [heq]; exact hj2
  classical
  let n := Nat.find hEx
  obtain ⟨hn_lt, hn_bd⟩ := Nat.find_spec hEx
  have hn_r : n < r := lt_of_lt_of_le hn_lt (Nat.le_of_lt_succ a.isLt)
  have hn_ge : C.tau ⟨n, by omega⟩ i ≤ j := by
    rcases Nat.eq_zero_or_pos n with hn0 | hn_pos
    · have h0 : (⟨n, by omega⟩ : Fin (r + 1)) = 0 := Fin.ext hn0
      rw [h0, C.tau_zero]; exact hj1
    · have hmin := Nat.find_min hEx (Nat.sub_lt hn_pos Nat.one_pos)
      push Not at hmin
      have h1 := hmin (by omega)
      have heq : (⟨n - 1 + 1, by have := a.isLt; omega⟩ : Fin (r + 1)) = ⟨n, by omega⟩ :=
        Fin.ext (by dsimp only; omega)
      rw [heq] at h1; exact h1
  refine ⟨⟨n, hn_r⟩, hn_lt, (C.rho_le_tau ⟨n, by omega⟩ i).trans hn_ge, hn_bd⟩

private def ofLoopChain (C : CylindricLoopChain η θ r) : CylindricSetValuedTableau η θ r where
  le := C.le
  entry b := Finset.univ.filter fun a : Fin r ↦
    b.1 ∈ (C.rho a.castSucc).skewBoxes (C.tau a.succ)
  nonempty' b := by
    obtain ⟨hb1, hb2⟩ := CylindricLoop.mem_skewBoxes_iff.mp b.2
    have hbd : b.1.2 < C.tau (Fin.last r) b.1.1 := by rw [C.tau_last]; exact hb2
    obtain ⟨x, _, hx1, hx2⟩ := exists_least_tau_lt C (Fin.last r) b.1.1 b.1.2 hb1 hbd
    exact ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ x,
      CylindricLoop.mem_skewBoxes_iff.mpr ⟨hx1, hx2⟩⟩⟩
  row_weak' i j _ _ a ha c hc := by
    rw [Finset.mem_filter, CylindricLoop.mem_skewBoxes_iff] at ha hc
    dsimp only at ha hc
    by_contra hlt
    push Not at hlt
    have hca : c.succ ≤ a.castSucc := Fin.le_def.mpr (Nat.succ_le_of_lt hlt)
    have h1 : j + 1 < C.tau a.castSucc i := hc.2.2.trans_le (C.tau_mono hca i)
    have h2 : C.tau a.castSucc i ≤ C.rho a.castSucc i + 1 :=
      (CylindricLoop.isCylindricRookStrip_iff.mp (C.rook_strip a.castSucc)).2 i
    omega
  col_strict' b _ _ a ha c hc := by
    rw [Finset.mem_filter, CylindricLoop.mem_skewBoxes_iff] at ha
    rw [Finset.mem_filter, CylindricLoop.downBox_mem_skewBoxes_iff] at hc
    dsimp only at ha hc
    by_contra hle
    push Not at hle
    have hca : c.succ ≤ a.succ := Fin.le_def.mpr (Nat.succ_le_succ hle)
    have h1 : b.2 < C.tau a.succ ((b.1 : ℤ) + 1) :=
      hc.2.2.trans_le (C.tau_mono hca ((b.1 : ℤ) + 1))
    have h2 : C.tau a.succ ((b.1 : ℤ) + 1) ≤ C.rho a.castSucc b.1 :=
      (CylindricLoop.isCylindricHorizStrip_iff.mp (C.horiz_rho a)).2 b.1
    omega

/-- Canonical bijection between cylindric set-valued tableaux of shape `θ / η` with entries in
`Fin r` and cylindric loop chains `CylindricLoopChain η θ r`. -/
def equivLoopChain : CylindricSetValuedTableau η θ r ≃ CylindricLoopChain η θ r where
  toFun := toLoopChain
  invFun := ofLoopChain
  left_inv T := by
    ext b a
    simp only [ofLoopChain, Finset.mem_filter, Finset.mem_univ, true_and]
    exact (mem_entry_iff_mem_tau_rho T a b.1 b.2).symm
  right_inv C := by
    have htau : ∀ a : Fin (r + 1), tauLoop (ofLoopChain C) a = C.tau a := fun a ↦ by
      refine CylindricLoop.ext_fin fun i ↦ ?_
      rw [tauLoop, CylindricLoop.ofFin_apply_fin]
      have h1 : η i ≤ C.tau a i := (C.eta_le_tau_le_theta a).1 i
      have h2 : C.tau a i ≤ θ i := (C.eta_le_tau_le_theta a).2 i
      have hfilt : (Finset.Ico (η i) (θ i)).filter (fun j ↦
          ∃ h : (i, j) ∈ η.skewBoxes θ,
            ∃ x ∈ (ofLoopChain C).entry ⟨(i, j), h⟩, (x : ℕ) < a.val) =
          Finset.Ico (η i) (C.tau a i) := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_Ico, ofLoopChain, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨⟨hj1, _⟩, ⟨_, x, hx_mem, hxa⟩⟩
          rw [CylindricLoop.mem_skewBoxes_iff] at hx_mem
          have hle : x.succ ≤ a := Fin.le_def.mpr hxa
          exact ⟨hj1, hx_mem.2.trans_le (C.tau_mono hle i)⟩
        · rintro ⟨hj1, hj2⟩
          have hb : (i, j) ∈ η.skewBoxes θ :=
            CylindricLoop.mem_skewBoxes_iff.mpr (by dsimp only; exact ⟨hj1, hj2.trans_le h2⟩)
          obtain ⟨x, hxa, hx1, hx2⟩ := exists_least_tau_lt C a i j hj1 hj2
          refine ⟨⟨hj1, hj2.trans_le h2⟩, hb, x,
            CylindricLoop.mem_skewBoxes_iff.mpr (by dsimp only; exact ⟨hx1, hx2⟩), hxa⟩
      unfold tauVal
      rw [hfilt, Int.card_Ico]; omega
    have hrho : ∀ a : Fin (r + 1), rhoLoop (ofLoopChain C) a = C.rho a := fun a ↦ by
      refine CylindricLoop.ext_fin fun i ↦ ?_
      rw [rhoLoop, CylindricLoop.ofFin_apply_fin]
      have h1 : η i ≤ C.rho a i := C.eta_le_rho a i
      have h2 : C.rho a i ≤ θ i := (C.rho_le_tau a i).trans ((C.eta_le_tau_le_theta a).2 i)
      have hfilt : (Finset.Ico (η i) (θ i)).filter (fun j ↦
          ∃ h : (i, j) ∈ η.skewBoxes θ,
            (∃ x ∈ (ofLoopChain C).entry ⟨(i, j), h⟩, (x : ℕ) < a.val) ∧
              ∀ ha : a.val < r, ⟨a.val, ha⟩ ∉ (ofLoopChain C).entry ⟨(i, j), h⟩) =
          Finset.Ico (η i) (C.rho a i) := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_Ico]
        constructor
        · rintro ⟨⟨hj1, _⟩, ⟨hb, hx, hnot⟩⟩
          have hj_tau : j < C.tau a i := by
            have hlt := (lt_tauVal_iff (ofLoopChain C) a i j hb).mpr hx
            have heq := congrArg (fun f : CylindricLoop k m ↦ f i) (htau a)
            rw [tauLoop, CylindricLoop.ofFin_apply_fin] at heq
            omega
          refine ⟨hj1, ?_⟩
          rcases lt_or_ge a.val r with ha | ha
          · by_contra hge
            push Not at hge
            have hmem : (⟨a.val, ha⟩ : Fin r) ∈ (ofLoopChain C).entry ⟨(i, j), hb⟩ := by
              simp only [ofLoopChain, Finset.mem_filter, Finset.mem_univ, true_and,
                CylindricLoop.mem_skewBoxes_iff]
              have ha_cast : (⟨a.val, ha⟩ : Fin r).castSucc = a := Fin.ext rfl
              rw [ha_cast]
              exact ⟨hge, hj_tau.trans_le (C.tau_mono (Fin.le_def.mpr (Nat.le_succ a.val)) i)⟩
            exact hnot ha hmem
          · have ha_last : a = Fin.last r := Fin.ext (by
              have := a.isLt; change a.val = r; omega)
            rw [ha_last, C.rho_last]
            rw [ha_last, C.tau_last] at hj_tau
            exact hj_tau
        · rintro ⟨hj1, hj2⟩
          have hb : (i, j) ∈ η.skewBoxes θ :=
            CylindricLoop.mem_skewBoxes_iff.mpr (by dsimp only; exact ⟨hj1, hj2.trans_le h2⟩)
          have hj_tau : j < tauVal (ofLoopChain C) a i := by
            have heq := congrArg (fun f : CylindricLoop k m ↦ f i) (htau a)
            rw [tauLoop, CylindricLoop.ofFin_apply_fin] at heq
            exact (hj2.trans_le (C.rho_le_tau a i)).trans_eq heq.symm
          refine ⟨⟨hj1, hj2.trans_le h2⟩, ⟨hb, (lt_tauVal_iff (ofLoopChain C) a i j hb).mp hj_tau,
            fun ha hmem ↦ ?_⟩⟩
          simp only [ofLoopChain, Finset.mem_filter, Finset.mem_univ, true_and,
            CylindricLoop.mem_skewBoxes_iff] at hmem
          have ha_cast : (⟨a.val, ha⟩ : Fin r).castSucc = a := Fin.ext rfl
          rw [ha_cast] at hmem
          omega
      unfold rhoVal
      rw [hfilt, Int.card_Ico]; omega
    exact CylindricLoopChain.ext (funext htau) (funext hrho)

/-- Exact entry-membership correspondence under `equivLoopChain`:
letter `a : Fin r` appears in box `b` of `T` iff `b ∈ τ^{(a + 1)} / ρ^{(a)}`. -/
@[simp, grind =]
theorem mem_entry_iff_mem_skewBoxes_equivLoopChain (T : CylindricSetValuedTableau η θ r)
    (a : Fin r) (b : η.skewBoxes θ) :
    a ∈ T.entry b ↔
      b.1 ∈ ((equivLoopChain T).rho a.castSucc).skewBoxes ((equivLoopChain T).tau a.succ) :=
  mem_entry_iff_mem_tau_rho T a b.1 b.2

/-- Total entry count `#T` equals `∑ a : Fin r, |τ^{(a + 1)} / ρ^{(a)}|`. -/
theorem entryCount_eq_sum_equivLoopChain (T : CylindricSetValuedTableau η θ r) :
    T.entryCount =
      ∑ a : Fin r,
        ((equivLoopChain T).rho a.castSucc).skewCard ((equivLoopChain T).tau a.succ) := by
  rw [entryCount_def]
  have h1 : ∀ b : η.skewBoxes θ, (T.entry b).card =
      ∑ a : Fin r, if b.1 ∈ ((equivLoopChain T).rho a.castSucc).skewBoxes
          ((equivLoopChain T).tau a.succ) then 1 else 0 := fun b ↦ by
    rw [← Finset.card_filter]
    refine congrArg Finset.card (Finset.ext fun a ↦ ?_)
    simp [mem_entry_iff_mem_skewBoxes_equivLoopChain]
  simp_rw [h1]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [CylindricLoop.skewCard_def, Finset.sum_boole, Nat.cast_id]
  have hsub : ((equivLoopChain T).rho a.castSucc).skewBoxes ((equivLoopChain T).tau a.succ) ⊆
      η.skewBoxes θ :=
    CylindricLoop.skewBoxes_subset_skewBoxes ((equivLoopChain T).eta_le_rho a.castSucc)
      ((equivLoopChain T).eta_le_tau_le_theta a.succ).2
  refine Finset.card_bij (fun b _ ↦ b.1) (fun b hb ↦ (Finset.mem_filter.mp hb).2)
    (fun _ _ _ _ h ↦ Subtype.ext h) (fun b hb ↦ ⟨⟨b, hsub hb⟩, Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, hb⟩, rfl⟩)

/-- Excess `#T - |θ / η|` equals `∑ a : Fin r, |τ^{(a)} / ρ^{(a)}|`. -/
theorem excess_eq_sum_equivLoopChain (T : CylindricSetValuedTableau η θ r) :
    T.excess =
      ∑ a : Fin r, ((equivLoopChain T).rho a.castSucc).skewCard
        ((equivLoopChain T).tau a.castSucc) := by
  set C := equivLoopChain T
  have hsum : ∑ a : Fin r, (C.rho a.castSucc).skewCard (C.tau a.succ) =
      ∑ a : Fin r, ((C.rho a.castSucc).skewCard (C.tau a.castSucc) +
        (C.tau a.castSucc).skewCard (C.tau a.succ)) :=
    Finset.sum_congr rfl fun a _ ↦
      (CylindricLoop.skewCard_add (C.rho_le_tau a.castSucc)
        (CylindricLoop.isCylindricHorizStrip_iff.mp (C.horiz_tau a)).1).symm
  rw [excess_def, entryCount_eq_sum_equivLoopChain, hsum, Finset.sum_add_distrib,
    C.sum_skewCard_tau]
  omega

/-- Product factorization of any box-entry weight along `equivLoopChain`. -/
theorem prod_entries_eq_prod_equivLoopChain {R : Type*} [CommMonoid R]
    (T : CylindricSetValuedTableau η θ r) (w : Fin r → Fin k × ℤ → R) :
    ∏ b : η.skewBoxes θ, ∏ a ∈ T.entry b, w a b.1 =
      ∏ a : Fin r, ∏ b ∈ ((equivLoopChain T).rho a.castSucc).skewBoxes
          ((equivLoopChain T).tau a.succ), w a b := by
  set C := equivLoopChain T
  have h1 : ∀ b : η.skewBoxes θ, ∏ a ∈ T.entry b, w a b.1 =
      ∏ a : Fin r, if b.1 ∈ (C.rho a.castSucc).skewBoxes (C.tau a.succ) then w a b.1 else 1 := by
    intro b
    rw [← Finset.prod_filter]
    refine Finset.prod_congr (Finset.ext fun a ↦ ?_) fun _ _ ↦ rfl
    simp [mem_entry_iff_mem_skewBoxes_equivLoopChain, C]
  simp_rw [h1]
  rw [Finset.prod_comm]
  refine Finset.prod_congr rfl fun a _ ↦ ?_
  rw [← Finset.prod_filter]
  have hsub : (C.rho a.castSucc).skewBoxes (C.tau a.succ) ⊆ η.skewBoxes θ :=
    CylindricLoop.skewBoxes_subset_skewBoxes (C.eta_le_rho a.castSucc)
      (C.eta_le_tau_le_theta a.succ).2
  refine Finset.prod_bij (fun b _ ↦ b.1) (fun b hb ↦ (Finset.mem_filter.mp hb).2)
    (fun _ _ _ _ h ↦ Subtype.ext h) (fun b hb ↦ ⟨⟨b, hsub hb⟩, Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, hb⟩, rfl⟩)
    (fun _ _ ↦ rfl)

end LoopChainEquiv

end CylindricSetValuedTableau

namespace CylindricLoopChain

/-- `Fintype` instance on `CylindricLoopChain η θ r`, transported along `equivLoopChain`. -/
instance instFintype {k m : ℕ} [NeZero k] {η θ : CylindricLoop k m} {r : ℕ} :
    Fintype (CylindricLoopChain η θ r) :=
  Fintype.ofEquiv (CylindricSetValuedTableau η θ r) CylindricSetValuedTableau.equivLoopChain

end CylindricLoopChain

namespace CylindricSetValuedTableau

/-! ### Single-letter CSVTs and horizontal strips -/

section SingleLetter

variable {k m : ℕ} [NeZero k] {η θ : CylindricLoop k m}

/-- Every single-letter CSVT (`r = 1`) puts `{0}` in every box, hence is unique. -/
theorem entry_eq_singleton_zero (T : CylindricSetValuedTableau η θ 1) (b : η.skewBoxes θ) :
    T.entry b = {0} := by
  obtain ⟨x, hx⟩ := T.nonempty b
  ext y
  have hy : y = 0 := Subsingleton.elim y 0
  have hx0 : x = 0 := Subsingleton.elim x 0
  subst hy hx0
  simp [hx]

/-- There is at most one cylindric set-valued tableau of shape `θ / η` with entries in `Fin 1`. -/
instance subsingleton_one : Subsingleton (CylindricSetValuedTableau η θ 1) :=
  ⟨fun T₁ T₂ ↦ CylindricSetValuedTableau.ext (funext fun b ↦ by
    rw [entry_eq_singleton_zero T₁ b, entry_eq_singleton_zero T₂ b])⟩

/-- The unique single-letter cylindric set-valued tableau on a cylindric horizontal strip `θ / η`.
-/
def ofHorizStrip (h : η.IsCylindricHorizStrip θ) : CylindricSetValuedTableau η θ 1 where
  le := (CylindricLoop.isCylindricHorizStrip_iff.mp h).1
  entry _ := {0}
  nonempty' _ := Finset.singleton_nonempty 0
  row_weak' _ _ _ _ _ _ _ _ := le_of_eq (Subsingleton.elim _ _)
  col_strict' b h₁ h₂ _ _ _ _ := by
    exfalso
    rw [CylindricLoop.mem_skewBoxes_iff] at h₁
    rw [CylindricLoop.downBox_mem_skewBoxes_iff] at h₂
    have hstep := (CylindricLoop.isCylindricHorizStrip_iff.mp h).2 b.1
    omega

@[simp]
theorem excess_ofHorizStrip (h : η.IsCylindricHorizStrip θ) : (ofHorizStrip h).excess = 0 :=
  (excess_eq_zero_iff _).mpr fun _ ↦ Finset.card_singleton 0

/-- A cylindric skew shape `θ / η` admits a single-letter CSVT iff it is a cylindric horizontal
strip. -/
theorem nonempty_one_iff :
    Nonempty (CylindricSetValuedTableau η θ 1) ↔ η.IsCylindricHorizStrip θ := by
  refine ⟨fun ⟨T⟩ ↦ CylindricLoop.isCylindricHorizStrip_iff_fin.mpr fun i ↦ ⟨T.le i, ?_⟩,
    fun h ↦ ⟨ofHorizStrip h⟩⟩
  by_contra hlt
  push Not at hlt
  have h1 : (i, η i) ∈ η.skewBoxes θ :=
    CylindricLoop.mem_skewBoxes_iff.mpr (by
      dsimp only; exact ⟨le_rfl, hlt.trans_le (θ.antitone (by omega))⟩)
  have h2 : CylindricLoop.downBox m (i, η i) ∈ η.skewBoxes θ :=
    CylindricLoop.downBox_mem_skewBoxes_iff.mpr (by
      dsimp only; exact ⟨η.antitone (by omega), hlt⟩)
  have hlt0 := T.col_strict' (i, η i) h1 h2 0
    (by rw [entry_eq_singleton_zero]; exact Finset.mem_singleton_self 0) 0
    (by rw [entry_eq_singleton_zero]; exact Finset.mem_singleton_self 0)
  exact lt_irrefl 0 hlt0

end SingleLetter

/-! ### Shift equivalences on cylindric set-valued tableaux -/

section Shifts

variable {k m : ℕ}

/-- Value-shift bijection on fundamental-strip boxes `(i, j) ↦ (i, j + d)`. -/
def shiftValBoxEquiv (η θ : CylindricLoop k m) (d : ℤ) :
    η.skewBoxes θ ≃ (η.shiftVal d).skewBoxes (θ.shiftVal d) where
  toFun b := ⟨(b.1.1, b.1.2 + d), by
    have hb := CylindricLoop.mem_skewBoxes_iff.mp b.2
    rw [CylindricLoop.mem_skewBoxes_iff]
    dsimp only
    rw [CylindricLoop.shiftVal_apply, CylindricLoop.shiftVal_apply]
    omega⟩
  invFun b := ⟨(b.1.1, b.1.2 - d), by
    have hb := CylindricLoop.mem_skewBoxes_iff.mp b.2
    rw [CylindricLoop.mem_skewBoxes_iff]
    dsimp only
    rw [CylindricLoop.shiftVal_apply, CylindricLoop.shiftVal_apply] at hb
    omega⟩
  left_inv b := Subtype.ext (Prod.ext rfl (by dsimp only; omega))
  right_inv b := Subtype.ext (Prod.ext rfl (by dsimp only; omega))

@[simp]
theorem coe_shiftValBoxEquiv (η θ : CylindricLoop k m) (d : ℤ) (b : η.skewBoxes θ) :
    (shiftValBoxEquiv η θ d b).1 = (b.1.1, b.1.2 + d) := (rfl)

@[simp]
theorem coe_shiftValBoxEquiv_symm (η θ : CylindricLoop k m) (d : ℤ)
    (b : (η.shiftVal d).skewBoxes (θ.shiftVal d)) :
    ((shiftValBoxEquiv η θ d).symm b).1 = (b.1.1, b.1.2 - d) := (rfl)

theorem boxContent_shiftValBoxEquiv (η θ : CylindricLoop k m) (d : ℤ) (b : η.skewBoxes θ) :
    CylindricLoop.boxContent (shiftValBoxEquiv η θ d b).1 =
      CylindricLoop.boxContent b.1 + d := by
  rcases b with ⟨⟨i, j⟩, _⟩
  rw [coe_shiftValBoxEquiv, CylindricLoop.boxContent_apply, CylindricLoop.boxContent_apply]
  ring

variable [NeZero k]

/-- Value shift induces an equivalence on cylindric set-valued tableaux. -/
def shiftValEquiv (η θ : CylindricLoop k m) (r : ℕ) (d : ℤ) :
    CylindricSetValuedTableau η θ r ≃
      CylindricSetValuedTableau (η.shiftVal d) (θ.shiftVal d) r where
  toFun T :=
    { le := CylindricLoop.shiftVal_le_shiftVal_iff.mpr T.le
      entry := fun b ↦ T.entry ((shiftValBoxEquiv η θ d).symm b)
      nonempty' := fun b ↦ T.nonempty _
      row_weak' := fun i j h₁ h₂ a ha c hc ↦ by
        have h1' : (i, j - d) ∈ η.skewBoxes θ := ((shiftValBoxEquiv η θ d).symm ⟨(i, j), h₁⟩).2
        have h2' : (i, j - d + 1) ∈ η.skewBoxes θ := by
          have h := ((shiftValBoxEquiv η θ d).symm ⟨(i, j + 1), h₂⟩).2
          rw [coe_shiftValBoxEquiv_symm] at h
          have heq : j + 1 - d = j - d + 1 := by ring
          exact heq ▸ h
        refine T.row_weak' i (j - d) h1' h2' a ha c ?_
        have heq : (shiftValBoxEquiv η θ d).symm ⟨(i, j + 1), h₂⟩ = ⟨(i, j - d + 1), h2'⟩ :=
          Subtype.ext (by rw [coe_shiftValBoxEquiv_symm]; exact Prod.ext rfl (by ring))
        exact heq ▸ hc
      col_strict' := fun b h₁ h₂ a ha c hc ↦ by
        have h1' := ((shiftValBoxEquiv η θ d).symm ⟨b, h₁⟩).2
        have hdown : ((shiftValBoxEquiv η θ d).symm ⟨CylindricLoop.downBox m b, h₂⟩).1 =
            CylindricLoop.downBox m ((shiftValBoxEquiv η θ d).symm ⟨b, h₁⟩).1 := by
          rcases b with ⟨i, j⟩
          rw [coe_shiftValBoxEquiv_symm, coe_shiftValBoxEquiv_symm]
          unfold CylindricLoop.downBox
          dsimp only
          split_ifs <;> exact Prod.ext rfl (by ring)
        have h2' : CylindricLoop.downBox m ((shiftValBoxEquiv η θ d).symm ⟨b, h₁⟩).1 ∈
            η.skewBoxes θ :=
          hdown ▸ ((shiftValBoxEquiv η θ d).symm ⟨CylindricLoop.downBox m b, h₂⟩).2
        refine T.col_strict' _ h1' h2' a ha c ?_
        have heq : (shiftValBoxEquiv η θ d).symm ⟨CylindricLoop.downBox m b, h₂⟩ =
            ⟨CylindricLoop.downBox m ((shiftValBoxEquiv η θ d).symm ⟨b, h₁⟩).1, h2'⟩ :=
          Subtype.ext hdown
        exact heq ▸ hc }
  invFun T :=
    { le := CylindricLoop.shiftVal_le_shiftVal_iff.mp T.le
      entry := fun b ↦ T.entry (shiftValBoxEquiv η θ d b)
      nonempty' := fun b ↦ T.nonempty _
      row_weak' := fun i j h₁ h₂ a ha c hc ↦ by
        have h1' := (shiftValBoxEquiv η θ d ⟨(i, j), h₁⟩).2
        have h2' : (i, j + d + 1) ∈ (η.shiftVal d).skewBoxes (θ.shiftVal d) := by
          have h := (shiftValBoxEquiv η θ d ⟨(i, j + 1), h₂⟩).2
          rw [coe_shiftValBoxEquiv] at h
          have heq : j + 1 + d = j + d + 1 := by ring
          exact heq ▸ h
        refine T.row_weak' i (j + d) h1' h2' a ha c ?_
        have heq : shiftValBoxEquiv η θ d ⟨(i, j + 1), h₂⟩ = ⟨(i, j + d + 1), h2'⟩ :=
          Subtype.ext (by rw [coe_shiftValBoxEquiv]; exact Prod.ext rfl (by ring))
        exact heq ▸ hc
      col_strict' := fun b h₁ h₂ a ha c hc ↦ by
        have h1' := (shiftValBoxEquiv η θ d ⟨b, h₁⟩).2
        have hdown : (shiftValBoxEquiv η θ d ⟨CylindricLoop.downBox m b, h₂⟩).1 =
            CylindricLoop.downBox m (shiftValBoxEquiv η θ d ⟨b, h₁⟩).1 := by
          rcases b with ⟨i, j⟩
          rw [coe_shiftValBoxEquiv, coe_shiftValBoxEquiv]
          unfold CylindricLoop.downBox
          dsimp only
          split_ifs <;> exact Prod.ext rfl (by ring)
        have h2' : CylindricLoop.downBox m (shiftValBoxEquiv η θ d ⟨b, h₁⟩).1 ∈
            (η.shiftVal d).skewBoxes (θ.shiftVal d) :=
          hdown ▸ (shiftValBoxEquiv η θ d ⟨CylindricLoop.downBox m b, h₂⟩).2
        refine T.col_strict' _ h1' h2' a ha c ?_
        have heq : shiftValBoxEquiv η θ d ⟨CylindricLoop.downBox m b, h₂⟩ =
            ⟨CylindricLoop.downBox m (shiftValBoxEquiv η θ d ⟨b, h₁⟩).1, h2'⟩ :=
          Subtype.ext hdown
        exact heq ▸ hc }
  left_inv T := CylindricSetValuedTableau.ext (funext fun b ↦ by simp)
  right_inv T := CylindricSetValuedTableau.ext (funext fun b ↦ by simp)

@[simp]
theorem entry_shiftValEquiv {η θ : CylindricLoop k m} {r : ℕ}
    (T : CylindricSetValuedTableau η θ r) (d : ℤ) (b : (η.shiftVal d).skewBoxes (θ.shiftVal d)) :
    (shiftValEquiv η θ r d T).entry b = T.entry ((shiftValBoxEquiv η θ d).symm b) := (rfl)

@[simp]
theorem excess_shiftValEquiv {η θ : CylindricLoop k m} {r : ℕ}
    (T : CylindricSetValuedTableau η θ r) (d : ℤ) :
    (shiftValEquiv η θ r d T).excess = T.excess := by
  rw [excess_def, excess_def, CylindricLoop.skewCard_shiftVal, entryCount_def, entryCount_def]
  congr 1
  exact Fintype.sum_equiv (shiftValBoxEquiv η θ d).symm _ _ fun _ ↦ rfl

private def shiftRowCoord (m : ℕ) (s : ℤ) (b : Fin k × ℤ) : Fin k × ℤ :=
  (⟨(((b.1 : ℤ) + s) % k).toNat, by
    have hk : (0 : ℤ) < k := Nat.cast_pos.mpr (NeZero.pos k)
    have := Int.emod_nonneg ((b.1 : ℤ) + s) (ne_of_gt hk)
    have := Int.emod_lt_of_pos ((b.1 : ℤ) + s) hk
    omega⟩,
   b.2 + (((b.1 : ℤ) + s) / k) * m)

private lemma shiftRowCoord_neg (m : ℕ) (s : ℤ) (b : Fin k × ℤ) :
    shiftRowCoord m (-s) (shiftRowCoord m s b) = b := by
  rcases b with ⟨i, j⟩
  have hk : (0 : ℤ) < k := Nat.cast_pos.mpr (NeZero.pos k)
  set q := ((i : ℤ) + s) / k
  set rem := ((i : ℤ) + s) % k
  have hrem_nn : 0 ≤ rem := Int.emod_nonneg ((i : ℤ) + s) (ne_of_gt hk)
  have hdiv : rem + q * k = (i : ℤ) + s := by linarith [Int.emod_add_mul_ediv ((i : ℤ) + s) k]
  have hrem_sub : rem + (-s) = (i : ℤ) + (-q) * k := by linarith
  have hmod2 : (rem + (-s)) % k = i := by
    rw [hrem_sub, Int.add_mul_emod_self_right,
      Int.emod_eq_of_lt (Int.natCast_nonneg i.val) (by exact_mod_cast i.isLt)]
  have hdiv2 : (rem + (-s)) / k = -q := by
    have h1 := Int.emod_add_mul_ediv (rem + (-s)) k
    rw [hmod2] at h1
    have h3 : (k : ℤ) * ((rem + (-s)) / k - (-q)) = 0 := by linarith
    rcases mul_eq_zero.mp h3 with hk0 | hdiff <;> omega
  unfold shiftRowCoord
  apply Prod.ext
  · apply Fin.ext
    dsimp only
    rw [Int.toNat_of_nonneg hrem_nn, hmod2]
    simp
  · dsimp only
    rw [Int.toNat_of_nonneg hrem_nn, hdiv2]
    ring

private lemma shiftRowCoord_mem_iff {η θ : CylindricLoop k m} (s : ℤ) (b : Fin k × ℤ) :
    shiftRowCoord m s b ∈ (η.shiftRow s).skewBoxes (θ.shiftRow s) ↔ b ∈ η.skewBoxes θ := by
  rcases b with ⟨i, j⟩
  have hk : (0 : ℤ) < k := Nat.cast_pos.mpr (NeZero.pos k)
  set q := ((i : ℤ) + s) / k
  set rem := ((i : ℤ) + s) % k
  have hrem_nn : 0 ≤ rem := Int.emod_nonneg ((i : ℤ) + s) (ne_of_gt hk)
  have hdiv : rem - s = (i : ℤ) + (-q) * k := by linarith [Int.emod_add_mul_ediv ((i : ℤ) + s) k]
  rw [CylindricLoop.mem_skewBoxes_iff, CylindricLoop.mem_skewBoxes_iff]
  unfold shiftRowCoord
  dsimp only
  rw [CylindricLoop.shiftRow_apply, CylindricLoop.shiftRow_apply, Int.toNat_of_nonneg hrem_nn,
    hdiv, η.periodic_add_mul, θ.periodic_add_mul]
  constructor <;> intro ⟨h1, h2⟩ <;> constructor <;> linarith

private lemma shiftRowCoord_downBox (m : ℕ) (s : ℤ) (b : Fin k × ℤ) :
    shiftRowCoord m s (CylindricLoop.downBox m b) =
      CylindricLoop.downBox m (shiftRowCoord m s b) := by
  rcases b with ⟨i, j⟩
  have hk : (0 : ℤ) < k := Nat.cast_pos.mpr (NeZero.pos k)
  set i' := ((i : ℤ) + s) % k
  set q := ((i : ℤ) + s) / k
  have hi'_nn : 0 ≤ i' := Int.emod_nonneg ((i : ℤ) + s) (ne_of_gt hk)
  have hi'_lt : i' < k := Int.emod_lt_of_pos ((i : ℤ) + s) hk
  have hstep_mod : ((i : ℤ) + 1 + s) % k = (i' + 1) % k := by
    have h1 : (i : ℤ) + 1 + s = (i : ℤ) + s + 1 := by ring
    rw [h1]; simp [Int.add_emod, i']
  have hstep_eq : shiftRowCoord m s (CylindricLoop.downBox m (i, j)) =
      (⟨(((i : ℤ) + 1 + s) % k).toNat, by
        have := Int.emod_nonneg ((i : ℤ) + 1 + s) (ne_of_gt hk)
        have := Int.emod_lt_of_pos ((i : ℤ) + 1 + s) hk
        omega⟩,
       j + (((i : ℤ) + 1 + s) / k) * m) := by
    unfold CylindricLoop.downBox shiftRowCoord
    dsimp only
    split_ifs with h
    · apply Prod.ext
      · apply Fin.ext; dsimp only; push_cast; rfl
      · dsimp only; push_cast; rfl
    · have hlast : (i : ℤ) + 1 = k := by have := i.isLt; omega
      have h0 : ((⟨0, NeZero.pos k⟩ : Fin k) : ℤ) = 0 := rfl
      have hmod_eq : (s % k) = ((i : ℤ) + 1 + s) % k := by
        rw [hlast, add_comm, Int.add_emod_right]
      have hdiv_eq : s / k + 1 = ((i : ℤ) + 1 + s) / k := by
        have h1 := Int.emod_add_mul_ediv s k; have h2 := Int.emod_add_mul_ediv ((i : ℤ) + 1 + s) k
        rw [← hmod_eq] at h2
        rcases mul_eq_zero.mp (show (k : ℤ) * (((i : ℤ) + 1 + s) / k - (s / k + 1)) = 0 by linarith)
          with hk0 | hdiff <;> omega
      exact Prod.ext (Fin.ext (by dsimp only; rw [h0, zero_add, hmod_eq]))
        (by dsimp only; rw [h0, zero_add, ← hdiv_eq]; ring)
  rw [hstep_eq]
  unfold shiftRowCoord CylindricLoop.downBox; dsimp only
  split_ifs with h
  · have hmod' : ((i : ℤ) + 1 + s) % k = i' + 1 := by
      rw [hstep_mod, Int.emod_eq_of_lt (by omega) (by omega)]
    have hdiv' : ((i : ℤ) + 1 + s) / k = q := by
      have h1 := Int.emod_add_mul_ediv ((i : ℤ) + s) k
      have h2 := Int.emod_add_mul_ediv ((i : ℤ) + 1 + s) k
      rw [hmod'] at h2
      rcases mul_eq_zero.mp (show (k : ℤ) * (((i : ℤ) + 1 + s) / k - q) = 0 by linarith)
        with hk0 | hdiff <;> omega
    exact Prod.ext (Fin.ext (by dsimp only; rw [hmod']; omega)) (by rw [hdiv'])
  · have heq' : i' + 1 = k := by omega
    have hmod' : ((i : ℤ) + 1 + s) % k = 0 := by rw [hstep_mod, heq', Int.emod_self]
    have hdiv' : ((i : ℤ) + 1 + s) / k = q + 1 := by
      have h1 := Int.emod_add_mul_ediv ((i : ℤ) + s) k
      have h2 := Int.emod_add_mul_ediv ((i : ℤ) + 1 + s) k
      rw [hmod'] at h2
      rcases mul_eq_zero.mp (show (k : ℤ) * (((i : ℤ) + 1 + s) / k - (q + 1)) = 0 by linarith)
        with hk0 | hdiff <;> omega
    exact Prod.ext (Fin.ext (by dsimp only; rw [hmod']; simp)) (by rw [hdiv']; ring)

/-- Row-shift bijection on fundamental-strip boxes. -/
def shiftRowBoxEquiv (η θ : CylindricLoop k m) (s : ℤ) :
    η.skewBoxes θ ≃ (η.shiftRow s).skewBoxes (θ.shiftRow s) where
  toFun b := ⟨shiftRowCoord m s b.1, (shiftRowCoord_mem_iff (η := η) (θ := θ) s b.1).mpr b.2⟩
  invFun b := ⟨shiftRowCoord m (-s) b.1, by
    have h := (shiftRowCoord_mem_iff (η := η) (θ := θ) s (shiftRowCoord m (-s) b.1)).mp
    have hinv : shiftRowCoord m s (shiftRowCoord m (-s) b.1) = b.1 := by
      simpa using shiftRowCoord_neg m (-s) b.1
    rw [hinv] at h
    exact h b.2⟩
  left_inv b := Subtype.ext (shiftRowCoord_neg m s b.1)
  right_inv b := Subtype.ext (by simpa using shiftRowCoord_neg m (-s) b.1)

private lemma coe_shiftRowBoxEquiv (η θ : CylindricLoop k m) (s : ℤ) (b : η.skewBoxes θ) :
    (shiftRowBoxEquiv η θ s b).1 = shiftRowCoord m s b.1 := rfl

private lemma coe_shiftRowBoxEquiv_symm (η θ : CylindricLoop k m) (s : ℤ)
    (b : (η.shiftRow s).skewBoxes (θ.shiftRow s)) :
    ((shiftRowBoxEquiv η θ s).symm b).1 = shiftRowCoord m (-s) b.1 := rfl

/-- Under `shiftRowBoxEquiv s`, the content shifts by `-s` modulo `k + m`:
`boxContent (shiftRowBoxEquiv s b) = boxContent b - s + q * (k + m)` where `q = (b.1 + s) / k`. -/
theorem boxContent_shiftRowBoxEquiv (η θ : CylindricLoop k m) (s : ℤ) (b : η.skewBoxes θ) :
    CylindricLoop.boxContent (shiftRowBoxEquiv η θ s b).1 =
      CylindricLoop.boxContent b.1 - s + (((b.1.1 : ℤ) + s) / k) * ((k + m : ℕ) : ℤ) := by
  rcases b with ⟨⟨i, j⟩, _⟩
  have hk : (0 : ℤ) < k := Nat.cast_pos.mpr (NeZero.pos k)
  have hnn : 0 ≤ ((i : ℤ) + s) % k := Int.emod_nonneg _ (ne_of_gt hk)
  have hdiv := Int.emod_add_mul_ediv ((i : ℤ) + s) k
  rw [coe_shiftRowBoxEquiv]
  unfold shiftRowCoord
  rw [CylindricLoop.boxContent_apply, CylindricLoop.boxContent_apply]
  dsimp only
  rw [Int.toNat_of_nonneg hnn]
  push_cast
  linarith

/-- Row shift induces an equivalence on cylindric set-valued tableaux. -/
def shiftRowEquiv (η θ : CylindricLoop k m) (r : ℕ) (s : ℤ) :
    CylindricSetValuedTableau η θ r ≃
      CylindricSetValuedTableau (η.shiftRow s) (θ.shiftRow s) r where
  toFun T :=
    { le := CylindricLoop.shiftRow_le_shiftRow_iff.mpr T.le
      entry := fun b ↦ T.entry ((shiftRowBoxEquiv η θ s).symm b)
      nonempty' := fun b ↦ T.nonempty _
      row_weak' := fun i j h₁ h₂ a ha c hc ↦ by
        set b₁ := (shiftRowBoxEquiv η θ s).symm ⟨(i, j), h₁⟩
        have hstep : ((shiftRowBoxEquiv η θ s).symm ⟨(i, j + 1), h₂⟩).1 =
            (b₁.1.1, b₁.1.2 + 1) := by
          rw [coe_shiftRowBoxEquiv_symm, show b₁.1 = shiftRowCoord m (-s) (i, j) from rfl]
          unfold shiftRowCoord; exact Prod.ext rfl (by ring)
        have h₂' : (b₁.1.1, b₁.1.2 + 1) ∈ η.skewBoxes θ :=
          hstep ▸ ((shiftRowBoxEquiv η θ s).symm ⟨(i, j + 1), h₂⟩).2
        refine T.row_weak' b₁.1.1 b₁.1.2 b₁.2 h₂' a ha c ?_
        have heq : (shiftRowBoxEquiv η θ s).symm ⟨(i, j + 1), h₂⟩ = ⟨(b₁.1.1, b₁.1.2 + 1), h₂'⟩ :=
          Subtype.ext hstep
        exact heq ▸ hc
      col_strict' := fun b h₁ h₂ a ha c hc ↦ by
        set b₁ := (shiftRowBoxEquiv η θ s).symm ⟨b, h₁⟩
        have hdown : ((shiftRowBoxEquiv η θ s).symm ⟨CylindricLoop.downBox m b, h₂⟩).1 =
            CylindricLoop.downBox m b₁.1 := shiftRowCoord_downBox m (-s) b
        have h₂' : CylindricLoop.downBox m b₁.1 ∈ η.skewBoxes θ :=
          hdown ▸ ((shiftRowBoxEquiv η θ s).symm ⟨CylindricLoop.downBox m b, h₂⟩).2
        refine T.col_strict' b₁.1 b₁.2 h₂' a ha c ?_
        have heq : (shiftRowBoxEquiv η θ s).symm ⟨CylindricLoop.downBox m b, h₂⟩ =
            ⟨CylindricLoop.downBox m b₁.1, h₂'⟩ := Subtype.ext hdown
        exact heq ▸ hc }
  invFun T :=
    { le := CylindricLoop.shiftRow_le_shiftRow_iff.mp T.le
      entry := fun b ↦ T.entry (shiftRowBoxEquiv η θ s b)
      nonempty' := fun b ↦ T.nonempty _
      row_weak' := fun i j h₁ h₂ a ha c hc ↦ by
        set b₁ := shiftRowBoxEquiv η θ s ⟨(i, j), h₁⟩
        have hstep : (shiftRowBoxEquiv η θ s ⟨(i, j + 1), h₂⟩).1 = (b₁.1.1, b₁.1.2 + 1) := by
          rw [coe_shiftRowBoxEquiv, show b₁.1 = shiftRowCoord m s (i, j) from rfl]
          unfold shiftRowCoord; exact Prod.ext rfl (by ring)
        have h₂' : (b₁.1.1, b₁.1.2 + 1) ∈ (η.shiftRow s).skewBoxes (θ.shiftRow s) :=
          hstep ▸ (shiftRowBoxEquiv η θ s ⟨(i, j + 1), h₂⟩).2
        refine T.row_weak' b₁.1.1 b₁.1.2 b₁.2 h₂' a ha c ?_
        have heq : shiftRowBoxEquiv η θ s ⟨(i, j + 1), h₂⟩ = ⟨(b₁.1.1, b₁.1.2 + 1), h₂'⟩ :=
          Subtype.ext hstep
        exact heq ▸ hc
      col_strict' := fun b h₁ h₂ a ha c hc ↦ by
        set b₁ := shiftRowBoxEquiv η θ s ⟨b, h₁⟩
        have hdown : (shiftRowBoxEquiv η θ s ⟨CylindricLoop.downBox m b, h₂⟩).1 =
            CylindricLoop.downBox m b₁.1 := shiftRowCoord_downBox m s b
        have h₂' : CylindricLoop.downBox m b₁.1 ∈ (η.shiftRow s).skewBoxes (θ.shiftRow s) :=
          hdown ▸ (shiftRowBoxEquiv η θ s ⟨CylindricLoop.downBox m b, h₂⟩).2
        refine T.col_strict' b₁.1 b₁.2 h₂' a ha c ?_
        have heq : shiftRowBoxEquiv η θ s ⟨CylindricLoop.downBox m b, h₂⟩ =
            ⟨CylindricLoop.downBox m b₁.1, h₂'⟩ := Subtype.ext hdown
        exact heq ▸ hc }
  left_inv T := CylindricSetValuedTableau.ext (funext fun b ↦ by simp)
  right_inv T := CylindricSetValuedTableau.ext (funext fun b ↦ by simp)

@[simp]
theorem entry_shiftRowEquiv {η θ : CylindricLoop k m} {r : ℕ}
    (T : CylindricSetValuedTableau η θ r) (s : ℤ) (b : (η.shiftRow s).skewBoxes (θ.shiftRow s)) :
    (shiftRowEquiv η θ r s T).entry b = T.entry ((shiftRowBoxEquiv η θ s).symm b) := (rfl)

@[simp]
theorem excess_shiftRowEquiv {η θ : CylindricLoop k m} {r : ℕ}
    (T : CylindricSetValuedTableau η θ r) (s : ℤ) :
    (shiftRowEquiv η θ r s T).excess = T.excess := by
  rw [excess_def, excess_def, CylindricLoop.skewCard_shiftRow, entryCount_def, entryCount_def]
  congr 1
  exact Fintype.sum_equiv (shiftRowBoxEquiv η θ s).symm _ _ fun _ ↦ rfl

private theorem excess_cast {η₁ η₂ θ₁ θ₂ : CylindricLoop k m} {r : ℕ}
    (h₁ : η₁ = η₂) (h₂ : θ₁ = θ₂) (T : CylindricSetValuedTableau η₁ θ₁ r) :
    (Equiv.cast (by rw [h₁, h₂]) T : CylindricSetValuedTableau η₂ θ₂ r).excess = T.excess := by
  subst h₁; subst h₂; rfl

/-- Diagonal `(1, 1)` shift induces an equivalence on cylindric set-valued tableaux. -/
def shiftDiagEquiv (η θ : CylindricLoop k m) (r : ℕ) (d : ℤ) :
    CylindricSetValuedTableau η θ r ≃
      CylindricSetValuedTableau (η.shiftDiag d) (θ.shiftDiag d) r :=
  ((shiftRowEquiv η θ r d).trans (shiftValEquiv (η.shiftRow d) (θ.shiftRow d) r d)).trans
    (Equiv.cast (by rw [CylindricLoop.shiftDiag_def, CylindricLoop.shiftDiag_def]))

@[simp]
theorem excess_shiftDiagEquiv {η θ : CylindricLoop k m} {r : ℕ}
    (T : CylindricSetValuedTableau η θ r) (d : ℤ) :
    (shiftDiagEquiv η θ r d T).excess = T.excess := by
  rw [shiftDiagEquiv, Equiv.trans_apply, Equiv.trans_apply,
    excess_cast (CylindricLoop.shiftDiag_def η d).symm (CylindricLoop.shiftDiag_def θ d).symm,
    excess_shiftValEquiv, excess_shiftRowEquiv]

end Shifts

end CylindricSetValuedTableau

end PaperLib
