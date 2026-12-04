module

public import PaperLib.Algebra.Lie.Conformal.Coboundary
public import PaperLib.GroupTheory.Perm.UnshuffleBlock

import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import TauCeti.Algebra.Ring.NegOnePow

/-!
# Lie Conformal Algebra Cohomology (Bakalov--Kac--Voronov Complex)

This module proves the explicit Bakalov--Kac--Voronov (BKV) coboundary formula `bkvDiff_apply`
and `bkvDiff_one_apply`, proves `d₁ ∘ d₀ = 0` (`bkvDiff_comp_bkvDiffZero`), constructs the BKV
cohomology submodules and quotients `bkvCocycle`, `bkvCoboundary`, `bkvCohomologyZero`, and
`bkvCohomology`, and provides Virasoro nontriviality witnesses over commutative rings, under
standard Lean axioms.

## Main declarations

* `LieConformal.bkvDropPair`, `LieConformal.bkvBracketMap`, `LieConformal.bkvActionTerm`,
  `LieConformal.bkvBracketTerm`: pair-removal embedding and signed BKV action and bracket terms.
* `LieConformal.bkvDiff_apply`, `LieConformal.bkvDiff_one_apply`: explicit BKV coboundary
  formulas (`k ≥ 1` and `k = 1`).
* `LieConformal.bkvDiff_comp_bkvDiffZero`: degree-`0` square-zero identity `d₁ ∘ d₀ = 0`.
* `LieConformal.bkvCocycle`, `LieConformal.bkvCoboundary`,
  `LieConformal.bkvCoboundary_le_bkvCocycle`, `LieConformal.bkvCohomologyZero`,
  `LieConformal.bkvCohomology`: BKV cocycles, coboundaries, and cohomology `R`-modules.
* `LieConformal.virasoroBkvDiffZero_one_ne_zero`,
  `LieConformal.virasoroBkvDiffOne_bkvDiffZero_eq_zero`,
  `LieConformal.virasoroBkvCohomologyZero_trivial_nontrivial`: Virasoro cohomology witnesses.
-/

public section

open scoped Polynomial TensorProduct BigOperators
open PaperLib

namespace LieConformal

private lemma lm_units_smul {R V W : Type*} [Semiring R] [AddCommGroup V] [AddCommGroup W]
    [Module R V] [Module R W] (L : V →ₗ[R] W) (u : ℤˣ) (v : V) : L (u • v) = u • L v := by
  rw [Units.smul_def, map_zsmul, Units.smul_def]

/-! ### 2. Signed BKV coboundary terms and explicit unshuffle bijections -/

section BKVTerms

private lemma permCongr_mem_unshuffle {p N₁ N₂ : ℕ} (h : N₁ = N₂)
    {σ : Equiv.Perm (Fin N₁)} :
    (finCongr h).permCongr σ ∈ Equiv.Perm.unshuffleFinset p N₂ ↔
      σ ∈ Equiv.Perm.unshuffleFinset p N₁ := by
  subst h
  rw [show (finCongr rfl : Fin N₁ ≃ Fin N₁).permCongr σ = σ from Equiv.ext fun _ ↦ rfl]

private def bkvActionPerm (k : ℕ) (i : Fin (k + 1)) : Equiv.Perm (Fin (k + 1)) :=
  (Fin.cycleRange i).symm * finRotate (k + 1)

private lemma bkvActionPerm_castSucc (k : ℕ) (i : Fin (k + 1)) (j : Fin k) :
    bkvActionPerm k i j.castSucc = i.succAbove j := by
  have hrot : finRotate (k + 1) j.castSucc = j.succ := by
    rw [← Fin.cycleRange_last, Fin.cycleRange_of_lt (Fin.castSucc_lt_last j)]
    exact Fin.ext (by simp)
  rw [bkvActionPerm, Equiv.Perm.mul_apply, hrot, Fin.cycleRange_symm_succ]

private lemma bkvActionPerm_last (k : ℕ) (i : Fin (k + 1)) :
    bkvActionPerm k i (Fin.last k) = i := by
  rw [bkvActionPerm, Equiv.Perm.mul_apply, finRotate_last]; exact Fin.cycleRange_symm_zero i

private lemma bkvActionPerm_sign (k : ℕ) (i : Fin (k + 1)) :
    Equiv.Perm.sign (bkvActionPerm k i) = (-1 : ℤˣ) ^ i.1 * (-1 : ℤˣ) ^ k := by
  rw [bkvActionPerm, Equiv.Perm.sign_mul, show Equiv.Perm.sign i.cycleRange.symm =
      (-1 : ℤˣ) ^ i.1 from (Equiv.Perm.sign_inv i.cycleRange).trans (Fin.sign_cycleRange i),
    sign_finRotate, Nat.add_sub_cancel]

private lemma bkvActionPerm_mem (k : ℕ) (i : Fin (k + 1)) :
    bkvActionPerm k i ∈ Equiv.Perm.unshuffleFinset k (k + 1) := by
  rw [Equiv.Perm.mem_unshuffleFinset, Equiv.Perm.isUnshuffle_iff]
  refine ⟨fun a b ha hb hab ↦ ?_, fun a b ha hb hab ↦ ?_⟩
  · have ha' : a = (⟨a.1, ha⟩ : Fin k).castSucc := Fin.ext rfl
    have hb' : b = (⟨b.1, hb⟩ : Fin k).castSucc := Fin.ext rfl
    rw [ha', hb', bkvActionPerm_castSucc, bkvActionPerm_castSucc]
    exact Fin.succAbove_lt_succAbove_iff.mpr (Fin.castSucc_lt_castSucc_iff.mp (ha' ▸ hb' ▸ hab))
  · exact absurd (Fin.ext (by omega) : a = b) hab.ne

private lemma bkvActionPerm_inj (k : ℕ) : Function.Injective (bkvActionPerm k) := fun _ _ h ↦ by
  simpa [bkvActionPerm_last] using congrArg (fun σ : Equiv.Perm (Fin (k + 1)) ↦ σ (Fin.last k)) h

private lemma bkvActionPerm_surj (k : ℕ) {σ : Equiv.Perm (Fin (k + 1))}
    (hσ : σ ∈ Equiv.Perm.unshuffleFinset k (k + 1)) :
    ∃ i : Fin (k + 1), bkvActionPerm k i = σ := by
  refine ⟨σ (Fin.last k), Equiv.ext fun x ↦ ?_⟩
  cases x using Fin.lastCases with
  | last => exact bkvActionPerm_last k _
  | cast j =>
    rw [bkvActionPerm_castSucc]
    have hmem := (Equiv.Perm.isUnshuffle_iff.mp (Equiv.Perm.mem_unshuffleFinset.mp hσ)).1
    have hmono : StrictMono (fun r : Fin k ↦ σ r.castSucc) := fun r s hrs ↦
      @hmem r.castSucc s.castSucc r.isLt s.isLt (Fin.castSucc_lt_castSucc_iff.mpr hrs)
    have hset : Set.range (fun r : Fin k ↦ σ r.castSucc) = {σ (Fin.last k)}ᶜ := by
      ext y; constructor
      · rintro ⟨r, rfl⟩; exact σ.injective.ne (Fin.castSucc_lt_last r).ne
      · intro hy
        cases hinv : σ.symm y using Fin.lastCases with
        | last =>
          have h1 := σ.apply_symm_apply y; rw [hinv] at h1
          exact absurd h1.symm (Set.mem_compl_singleton_iff.mp hy)
        | cast r => exact ⟨r, (congrArg σ hinv).symm.trans (σ.apply_symm_apply y)⟩
    have hbij : Set.range (σ (Fin.last k)).succAbove = {σ (Fin.last k)}ᶜ := by ext y; simp
    exact congrFun (((Fin.strictMono_succAbove _).range_inj_of_wellFoundedLT hmono).mp
      (hbij.trans hset.symm)) j

/-- Pair-removal embedding `Fin (k - 1) → Fin (k + 1)` omitting `i < j` in strictly increasing
order. -/
def bkvDropPair {k : ℕ} (hk : 1 ≤ k) {i j : Fin (k + 1)} (hij : i < j)
    (r : Fin (k - 1)) : Fin (k + 1) :=
  j.succAbove (Fin.cast (Nat.sub_add_cancel hk)
    ((Fin.cast (Nat.sub_add_cancel hk).symm (i.castPred (Fin.ne_last_of_lt hij))).succAbove r))

private lemma bkvDropPair_strictMono {k : ℕ} (hk : 1 ≤ k) {i j : Fin (k + 1)} (hij : i < j) :
    StrictMono (bkvDropPair hk hij) := fun _ _ hr ↦
  Fin.strictMono_succAbove j <| Fin.lt_def.mpr <|
    (Fin.strictMono_succAbove
      (Fin.cast (Nat.sub_add_cancel hk).symm (i.castPred (Fin.ne_last_of_lt hij)))) hr

private lemma bkvDropPair_ne_left {k : ℕ} (hk : 1 ≤ k) {i j : Fin (k + 1)} (hij : i < j)
    (r : Fin (k - 1)) : bkvDropPair hk hij r ≠ i := by
  intro h
  have h1 : Fin.cast (Nat.sub_add_cancel hk)
      ((Fin.cast (Nat.sub_add_cancel hk).symm (i.castPred (Fin.ne_last_of_lt hij))).succAbove r) =
      i.castPred (Fin.ne_last_of_lt hij) :=
    Fin.succAbove_right_injective (h.trans (Fin.succAbove_castPred_of_lt j i hij).symm)
  have h1val := congrArg Fin.val h1
  rw [Fin.val_cast] at h1val
  have h2val := Fin.val_cast (Nat.sub_add_cancel hk).symm (i.castPred (Fin.ne_last_of_lt hij))
  exact Fin.succAbove_ne _ r (Fin.ext (h1val.trans h2val.symm))

private lemma bkvDropPair_ne_right {k : ℕ} (hk : 1 ≤ k) {i j : Fin (k + 1)} (hij : i < j)
    (r : Fin (k - 1)) : bkvDropPair hk hij r ≠ j := Fin.succAbove_ne j _

private lemma bkvDropPair_lt_iff {k : ℕ} (hk : 1 ≤ k) {i j : Fin (k + 1)} (hij : i < j)
    {r₁ r₂ : Fin (k - 1)} : bkvDropPair hk hij r₁ < bkvDropPair hk hij r₂ ↔ r₁ < r₂ :=
  (bkvDropPair_strictMono hk hij).lt_iff_lt

private noncomputable def bkvBracketPerm {k : ℕ} (hk : 1 ≤ k) {i j : Fin (k + 1)} (hij : i < j) :
    Equiv.Perm (Fin (k + 1)) :=
  (Fin.cycleRange j).symm *
    Equiv.Perm.padZero (by omega : 1 ≤ k + 1)
      (Fin.cycleRange (i.castPred (Fin.ne_last_of_lt hij))).symm *
    Equiv.swap ⟨0, by omega⟩ ⟨1, by omega⟩

private lemma bkvBracketPerm_zero {k : ℕ} (hk : 1 ≤ k) {i j : Fin (k + 1)} (hij : i < j) :
    bkvBracketPerm hk hij ⟨0, by omega⟩ = i := by
  rw [bkvBracketPerm, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, Equiv.swap_apply_left]
  have h1 : (Equiv.Perm.padZero (by omega : 1 ≤ k + 1)
      (Fin.cycleRange (i.castPred (Fin.ne_last_of_lt hij))).symm) ⟨1, by omega⟩ =
      ((i.castPred (Fin.ne_last_of_lt hij)).succ) := Fin.ext <| by
    rw [Equiv.Perm.padZero_val]
    simp only [one_ne_zero, ↓reduceDIte, Nat.sub_self, Fin.val_succ]
    have : NeZero k := ⟨by omega⟩
    change ((Fin.cycleRange (i.castPred (Fin.ne_last_of_lt hij))).symm 0).1 + 1 = _
    rw [Fin.cycleRange_symm_zero]
  rw [h1]
  change (Equiv.symm j.cycleRange) (Fin.succ (i.castPred (Fin.ne_last_of_lt hij))) = i
  rw [Fin.cycleRange_symm_succ, Fin.succAbove_castPred_of_lt j i hij]

private lemma bkvBracketPerm_one {k : ℕ} (hk : 1 ≤ k) {i j : Fin (k + 1)} (hij : i < j) :
    bkvBracketPerm hk hij ⟨1, by omega⟩ = j := by
  rw [bkvBracketPerm, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, Equiv.swap_apply_right,
    show (Equiv.Perm.padZero (by omega : 1 ≤ k + 1)
        (Fin.cycleRange (i.castPred (Fin.ne_last_of_lt hij))).symm) ⟨0, by omega⟩ =
      ⟨0, by omega⟩ from Fin.ext (by rw [Equiv.Perm.padZero_val]; simp)]
  exact Fin.cycleRange_symm_zero j

private lemma bkvBracketPerm_drop {k : ℕ} (hk : 1 ≤ k) {i j : Fin (k + 1)} (hij : i < j)
    (r : Fin (k - 1)) :
    bkvBracketPerm hk hij ⟨2 + r.1, by omega⟩ = bkvDropPair hk hij r := by
  rw [bkvBracketPerm, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne
    (Fin.ne_of_val_ne (by dsimp; omega)) (Fin.ne_of_val_ne (by dsimp; omega))]
  dsimp [bkvDropPair]
  let i' := Fin.cast (Nat.sub_add_cancel hk).symm (i.castPred (Fin.ne_last_of_lt hij))
  have hpad : Equiv.Perm.padZero (by omega : 1 ≤ k + 1)
      (Fin.cycleRange (i.castPred (Fin.ne_last_of_lt hij))).symm ⟨2 + r.1, by omega⟩ =
      (Fin.cast (Nat.sub_add_cancel hk) (i'.succAbove r)).succ := Fin.ext <| by
    rw [Equiv.Perm.padZero_val]
    simp only [show 2 + r.1 ≠ 0 by omega, ↓reduceDIte, Fin.val_succ, Fin.val_cast]
    have hr : (⟨2 + r.1 - 1, by omega⟩ : Fin k) = Fin.cast (Nat.sub_add_cancel hk) r.succ :=
      Fin.ext (by simp; omega)
    have hsub : ∀ {n m : ℕ} (hn : n = m) (p : Fin m) (q : Fin n),
        ((Fin.cycleRange p).symm (Fin.cast hn q)).1 =
          ((Fin.cycleRange (Fin.cast hn.symm p)).symm q).1 := by
      intro n m hn p q; subst hn; rfl
    rw [hr, hsub (Nat.sub_add_cancel hk) (i.castPred (Fin.ne_last_of_lt hij)) r.succ,
      Fin.cycleRange_symm_succ]
  rw [hpad]; exact Fin.cycleRange_symm_succ j _

private lemma bkvBracketPerm_sign {k : ℕ} (hk : 1 ≤ k) {i j : Fin (k + 1)} (hij : i < j) :
    Equiv.Perm.sign (bkvBracketPerm hk hij) = (-1 : ℤˣ) ^ (i.1 + j.1 + 1) := by
  dsimp [bkvBracketPerm]
  rw [Equiv.Perm.sign_mul, Equiv.Perm.sign_mul, Equiv.Perm.padZero_sign,
    show Equiv.Perm.sign j.cycleRange.symm = (-1 : ℤˣ) ^ j.1 from
      (Equiv.Perm.sign_inv j.cycleRange).trans (Fin.sign_cycleRange j),
    show Equiv.Perm.sign (i.castPred (Fin.ne_last_of_lt hij)).cycleRange.symm =
      (-1 : ℤˣ) ^ i.1 from
      ((Equiv.Perm.sign_inv _).trans (Fin.sign_cycleRange _)).trans (by simp),
    Equiv.Perm.sign_swap (Fin.ne_of_val_ne (by dsimp; omega)), ← pow_add, ← pow_succ]
  congr 1; omega

private lemma bkvBracketPerm_mem {k : ℕ} (hk : 1 ≤ k) {i j : Fin (k + 1)} (hij : i < j) :
    bkvBracketPerm hk hij ∈ Equiv.Perm.unshuffleFinset 2 (k + 1) := by
  rw [Equiv.Perm.mem_unshuffleFinset, Equiv.Perm.isUnshuffle_iff]
  refine ⟨fun a b ha hb hab ↦ ?_, fun a b ha hb hab ↦ ?_⟩
  · have ha0 : a = ⟨0, by omega⟩ := Fin.ext (by have := Fin.lt_def.mp hab; dsimp at *; omega)
    have hb1 : b = ⟨1, by omega⟩ := Fin.ext (by have := Fin.lt_def.mp hab; dsimp at *; omega)
    rw [ha0, hb1, bkvBracketPerm_zero, bkvBracketPerm_one]; exact hij
  · rw [show a = ⟨2 + (a.1 - 2), by omega⟩ from Fin.ext (by dsimp; omega),
      show b = ⟨2 + (b.1 - 2), by omega⟩ from Fin.ext (by dsimp; omega),
      bkvBracketPerm_drop hk hij ⟨a.1 - 2, by omega⟩,
      bkvBracketPerm_drop hk hij ⟨b.1 - 2, by omega⟩, bkvDropPair_lt_iff]
    exact Fin.lt_def.mpr (by dsimp; omega)

private lemma bkvBracketPerm_surj {k : ℕ} (hk : 1 ≤ k) {σ : Equiv.Perm (Fin (k + 1))}
    (hσ : σ ∈ Equiv.Perm.unshuffleFinset 2 (k + 1)) :
    ∃ (i j : Fin (k + 1)) (hij : i < j), bkvBracketPerm hk hij = σ := by
  have hmem := Equiv.Perm.isUnshuffle_iff.mp (Equiv.Perm.mem_unshuffleFinset.mp hσ)
  have hij : σ ⟨0, by omega⟩ < σ ⟨1, by omega⟩ :=
    @hmem.1 ⟨0, by omega⟩ ⟨1, by omega⟩ (by dsimp; omega) (by dsimp; omega)
      (Fin.mk_lt_mk.mpr (by omega))
  refine ⟨σ ⟨0, by omega⟩, σ ⟨1, by omega⟩, hij, Equiv.ext fun x ↦ ?_⟩
  by_cases hx0 : x.1 = 0
  · rw [show x = ⟨0, by omega⟩ from Fin.ext hx0, bkvBracketPerm_zero]
  · by_cases hx1 : x.1 = 1
    · rw [show x = ⟨1, by omega⟩ from Fin.ext hx1, bkvBracketPerm_one]
    · rw [show x = ⟨2 + (x.1 - 2), by omega⟩ from Fin.ext (by dsimp; omega),
        bkvBracketPerm_drop hk hij ⟨x.1 - 2, by omega⟩]
      have hmono₁ : StrictMono (fun r : Fin (k - 1) ↦ σ ⟨2 + r.1, by omega⟩) :=
        fun r s hrs ↦ @hmem.2 ⟨2 + r.1, by omega⟩ ⟨2 + s.1, by omega⟩ (by dsimp; omega)
          (by dsimp; omega) (Fin.lt_def.mpr (by dsimp; exact Nat.add_lt_add_left hrs 2))
      have hset₁ : Set.range (fun r : Fin (k - 1) ↦ σ ⟨2 + r.1, by omega⟩) =
          {σ ⟨0, by omega⟩, σ ⟨1, by omega⟩}ᶜ := by
        ext y; simp only [Set.mem_range, Set.mem_compl_iff, Set.mem_insert_iff,
          Set.mem_singleton_iff, not_or]; constructor
        · rintro ⟨r, rfl⟩
          exact ⟨σ.injective.ne (Fin.ne_of_val_ne (by dsimp; omega)),
            σ.injective.ne (Fin.ne_of_val_ne (by dsimp; omega))⟩
        · intro hy
          have hge2 : 2 ≤ (σ.symm y).1 := by
            by_contra hlt; have hinv := σ.apply_symm_apply y
            rcases (by omega : (σ.symm y).1 = 0 ∨ (σ.symm y).1 = 1) with hv | hv
            · exact hy.1 ((congrArg σ (Fin.ext hv)).symm.trans hinv).symm
            · exact hy.2 ((congrArg σ (Fin.ext hv)).symm.trans hinv).symm
          exact ⟨⟨(σ.symm y).1 - 2, by have := (σ.symm y).2; omega⟩,
            (congrArg σ (Fin.ext (by dsimp; omega))).trans (σ.apply_symm_apply y)⟩
      have hset₂ : Set.range (bkvDropPair hk hij) =
          {σ ⟨0, by omega⟩, σ ⟨1, by omega⟩}ᶜ := by
        ext y; simp only [Set.mem_range, Set.mem_compl_iff, Set.mem_insert_iff,
          Set.mem_singleton_iff, not_or]; constructor
        · rintro ⟨r, rfl⟩; exact ⟨bkvDropPair_ne_left hk hij r, bkvDropPair_ne_right hk hij r⟩
        · intro hy
          obtain ⟨y', rfl⟩ : y ∈ Set.range (σ ⟨1, by omega⟩).succAbove := by
            rw [show Set.range (σ ⟨1, by omega⟩).succAbove = {σ ⟨1, by omega⟩}ᶜ by ext z; simp]
            exact hy.2
          let i0 := (σ ⟨0, by omega⟩).castPred (Fin.ne_last_of_lt hij)
          let i'' := Fin.cast (Nat.sub_add_cancel hk).symm i0
          have hy'_ne : Fin.cast (Nat.sub_add_cancel hk).symm y' ≠ i'' := fun heq ↦ hy.1 <| by
            have heq' : y' = i0 := Fin.ext (by simpa [i'', Fin.val_cast] using congrArg Fin.val heq)
            rw [heq', Fin.succAbove_castPred_of_lt (σ ⟨1, by omega⟩) (σ ⟨0, by omega⟩) hij]
          obtain ⟨r, hr⟩ : Fin.cast (Nat.sub_add_cancel hk).symm y' ∈ Set.range i''.succAbove := by
            rw [show Set.range i''.succAbove = {i''}ᶜ by ext z; simp]; exact hy'_ne
          exact ⟨r, congrArg (σ ⟨1, by omega⟩).succAbove
            (Fin.ext (by simpa only [i'', Fin.val_cast] using congrArg Fin.val hr))⟩
      exact congrFun (((bkvDropPair_strictMono hk hij).range_inj_of_wellFoundedLT hmono₁).mp
        (hset₂.trans hset₁.symm)) ⟨x.1 - 2, by omega⟩

end BKVTerms

section BKVTermsDefs

variable {R A M : Type*} [CommRing R] [AddCommGroup A] [Module R A]
  [AddCommGroup M] [Module R M] [Module R[X] M]

/-- Linear map evaluating the outer `k`-cochain `f` at `u` in slot `0` and `tail` in remaining
slots. -/
noncomputable def bkvBracketMap [Module R[X] A] [IsScalarTower R R[X] M]
    {k : ℕ} (hk : 1 ≤ k) (f : Cochain R A M k) (tail : Fin (k - 1) → A) :
    A →ₗ[R] (MvPolynomial (Fin (k - 1)) R ⊗[R] M) where
  toFun u := f (fun r : Fin k ↦ if hr : r.1 = 0 then u else tail ⟨r.1 - 1, by omega⟩)
  map_add' u₁ u₂ := by
    have hu (w : A) : Function.update
        (fun r : Fin k ↦ if hr : r.1 = 0 then (0 : A) else tail ⟨r.1 - 1, by omega⟩) ⟨0, hk⟩ w =
        (fun r : Fin k ↦ if hr : r.1 = 0 then w else tail ⟨r.1 - 1, by omega⟩) :=
      funext fun r ↦ by by_cases hr : r.1 = 0 <;> simp [hr, Function.update_apply, Fin.ext_iff]
    change f _ = f _ + f _
    rw [← hu (u₁ + u₂), ← hu u₁, ← hu u₂, f.map_update_add]
  map_smul' c u := by
    have hu (w : A) : Function.update
        (fun r : Fin k ↦ if hr : r.1 = 0 then (0 : A) else tail ⟨r.1 - 1, by omega⟩) ⟨0, hk⟩ w =
        (fun r : Fin k ↦ if hr : r.1 = 0 then w else tail ⟨r.1 - 1, by omega⟩) :=
      funext fun r ↦ by by_cases hr : r.1 = 0 <;> simp [hr, Function.update_apply, Fin.ext_iff]
    change f _ = c • f _
    rw [← hu (c • u), ← hu u, f.map_update_smul]

/-- Pointwise evaluation of `LieConformal.bkvBracketMap`. -/
@[simp] theorem bkvBracketMap_apply [Module R[X] A]
    [IsScalarTower R R[X] M] {k : ℕ} (hk : 1 ≤ k) (f : Cochain R A M k)
    (tail : Fin (k - 1) → A) (u : A) :
    bkvBracketMap hk f tail u =
      f (fun r : Fin k ↦ if _hr : r.1 = 0 then u else tail ⟨r.1 - 1, by omega⟩) := by
  unfold bkvBracketMap; rfl

/-- The `i`-th signed action term in the BKV coboundary formula for `k ≥ 1` (`0`-based
`i : Fin (k + 1)` so `(-1)^i` equals `(-1)^{i_1based + 1}`), matching `(eq:coboundary LCA)` and
`pro:CE-operator`:
`(-1)^i ρ(aᵢ)_{λᵢ} (f(a₀, ..., âᵢ, ..., aₖ)|_{λ_r ↦ λ_{i.succAbove r}})`. -/
noncomputable def bkvActionTerm [Module R[X] A] [IsScalarTower R R[X] M]
    {k : ℕ} (ρ : A →ₗ[R] M →ₗ[R] (R[X] ⊗[R] M)) (f : Cochain R A M k)
    (a : Fin (k + 1) → A) (i : Fin (k + 1)) : MvPolynomial (Fin k) R ⊗[R] M :=
  let ψ_in : MvPolynomial (Fin (k - 1)) R →ₐ[R] MvPolynomial (Option (Fin k)) R :=
    MvPolynomial.aeval (fun r : Fin (k - 1) ↦
      if h : r.1 < k then lambdaTuple R (k + 1) (i.succAbove ⟨r.1, h⟩) else 0)
  let ψ_out : MvPolynomial (Fin 1) R →ₐ[R] MvPolynomial (Option (Fin k)) R :=
    MvPolynomial.aeval (fun _ : Fin 1 ↦ lambdaTuple R (k + 1) i)
  let ρ_mv : M →ₗ[R] (MvPolynomial (Fin 1) R ⊗[R] M) :=
    (polyTensorEquivMvOne R M).toLinearMap.comp (ρ (a i))
  (-1 : ℤˣ) ^ i.1 • applySubstMulti R ψ_in ψ_out ρ_mv (f (a ∘ i.succAbove))

/-- Definitional unfolding of `LieConformal.bkvActionTerm`. -/
theorem bkvActionTerm_def [Module R[X] A] [IsScalarTower R R[X] M]
    {k : ℕ} (ρ : A →ₗ[R] M →ₗ[R] (R[X] ⊗[R] M)) (f : Cochain R A M k)
    (a : Fin (k + 1) → A) (i : Fin (k + 1)) :
    bkvActionTerm ρ f a i =
      (-1 : ℤˣ) ^ i.1 • applySubstMulti R
        (MvPolynomial.aeval (fun r : Fin (k - 1) ↦
          if h : r.1 < k then lambdaTuple R (k + 1) (i.succAbove ⟨r.1, h⟩) else 0))
        (MvPolynomial.aeval (fun _ : Fin 1 ↦ lambdaTuple R (k + 1) i))
        ((polyTensorEquivMvOne R M).toLinearMap.comp (ρ (a i)))
        (f (a ∘ i.succAbove)) := by unfold bkvActionTerm; rfl

/-- The `(i, j)` (`i < j`) signed bracket term in the BKV coboundary formula for `k ≥ 1`,
`(-1)^{i + j} f_{λᵢ + λⱼ, ...}([aᵢ_{λᵢ} aⱼ], a₀, ..., âᵢ, ..., âⱼ, ..., aₖ)`
with `0`-based `i < j : Fin (k + 1)` so `(-1)^{i + j} = (-1)^{i_1based + j_1based}`. -/
noncomputable def bkvBracketTerm [Module R[X] A] [IsScalarTower R R[X] M]
    {k : ℕ} (hk : 1 ≤ k) (br : A →ₗ[R] A →ₗ[R] (R[X] ⊗[R] A)) (f : Cochain R A M k)
    (a : Fin (k + 1) → A) (i j : Fin (k + 1)) (hij : i < j) :
    MvPolynomial (Fin k) R ⊗[R] M :=
  let dropPair (r : Fin (k - 1)) : Fin (k + 1) := bkvDropPair hk hij r
  let ψ_in : MvPolynomial (Fin 1) R →ₐ[R] MvPolynomial (Option (Fin k)) R :=
    MvPolynomial.aeval (fun _ : Fin 1 ↦ lambdaTuple R (k + 1) i)
  let ψ_out : MvPolynomial (Fin (k - 1)) R →ₐ[R] MvPolynomial (Option (Fin k)) R :=
    MvPolynomial.aeval (fun r : Fin (k - 1) ↦
      if _hr : r.1 = 0 then lambdaTuple R (k + 1) i + lambdaTuple R (k + 1) j
      else lambdaTuple R (k + 1) (dropPair ⟨r.1 - 1, by omega⟩))
  let F : A →ₗ[R] (MvPolynomial (Fin (k - 1)) R ⊗[R] M) :=
    bkvBracketMap hk f (fun r ↦ a (dropPair r))
  (-1 : ℤˣ) ^ (i.1 + j.1) •
    applySubstMulti R ψ_in ψ_out F ((polyTensorEquivMvOne R A) (br (a i) (a j)))

/-- Definitional unfolding of `LieConformal.bkvBracketTerm`. -/
theorem bkvBracketTerm_def [Module R[X] A] [IsScalarTower R R[X] M]
    {k : ℕ} (hk : 1 ≤ k) (br : A →ₗ[R] A →ₗ[R] (R[X] ⊗[R] A)) (f : Cochain R A M k)
    (a : Fin (k + 1) → A) (i j : Fin (k + 1)) (hij : i < j) :
    bkvBracketTerm hk br f a i j hij =
      (-1 : ℤˣ) ^ (i.1 + j.1) •
        applySubstMulti R
          (MvPolynomial.aeval (fun _ : Fin 1 ↦ lambdaTuple R (k + 1) i))
          (MvPolynomial.aeval (fun r : Fin (k - 1) ↦
            if _hr : r.1 = 0 then lambdaTuple R (k + 1) i + lambdaTuple R (k + 1) j
            else lambdaTuple R (k + 1) (bkvDropPair hk hij ⟨r.1 - 1, by omega⟩)))
          (bkvBracketMap hk f (fun r ↦ a (bkvDropPair hk hij r)))
          ((polyTensorEquivMvOne R A) (br (a i) (a j))) := by
  unfold bkvBracketTerm; rfl

end BKVTermsDefs
section BKVExplicit

variable {R A M : Type*} [CommRing R]
  [AddCommGroup A] [Module R A] [Module R[X] A] [IsScalarTower R R[X] A]
  [AddCommGroup M] [Module R M] [Module R[X] M] [IsScalarTower R R[X] M]

private lemma evalSubst_applySubstMulti_rename {σ₁ σ₂ : Type*} {n₁ n₂ : ℕ} (h : n₁ = n₂)
    (ψ₁ : MvPolynomial σ₁ R →ₐ[R] MvPolynomial (Option (Fin n₁)) R)
    (ψ₂ : MvPolynomial σ₂ R →ₐ[R] MvPolynomial (Option (Fin n₁)) R)
    {M₁ N₁ : Type*} [AddCommGroup M₁] [Module R M₁]
    [AddCommGroup N₁] [Module R N₁] [Module R[X] N₁] [IsScalarTower R R[X] N₁]
    (G : M₁ →ₗ[R] (MvPolynomial σ₂ R ⊗[R] N₁)) (z : MvPolynomial σ₁ R ⊗[R] M₁) :
    TensorProduct.map (MvPolynomial.rename (finCongr h)).toLinearMap LinearMap.id
      (applySubstMulti R ψ₁ ψ₂ G z) =
      applySubstMulti R
        ((MvPolynomial.rename (Option.map (finCongr h)) :
            MvPolynomial (Option (Fin n₁)) R →ₐ[R] MvPolynomial (Option (Fin n₂)) R).comp ψ₁)
        ((MvPolynomial.rename (Option.map (finCongr h)) :
            MvPolynomial (Option (Fin n₁)) R →ₐ[R] MvPolynomial (Option (Fin n₂)) R).comp ψ₂)
        G z := by
  subst h
  have h1 : (finCongr rfl : Fin n₁ ≃ Fin n₁) = Equiv.refl _ := Equiv.ext fun _ ↦ rfl
  have h3 : (MvPolynomial.rename (finCongr (rfl : n₁ = n₁)) :
      MvPolynomial (Fin n₁) R →ₐ[R] MvPolynomial (Fin n₁) R) = AlgHom.id R _ := by
    rw [h1]; exact MvPolynomial.algHom_ext fun _ ↦ by simp
  have h4 : (MvPolynomial.rename (Option.map (finCongr (rfl : n₁ = n₁))) :
      MvPolynomial (Option (Fin n₁)) R →ₐ[R] MvPolynomial (Option (Fin n₁)) R) = AlgHom.id R _ :=
    MvPolynomial.algHom_ext fun x ↦ by cases x <;> simp
  rw [h3, h4, AlgHom.id_comp, AlgHom.id_comp, AlgHom.toLinearMap_id, TensorProduct.map_id,
    LinearMap.id_apply]

private lemma rename_lambdaTuple {n₁ n₂ : ℕ} (h : n₁ = n₂) (r : Fin (n₁ + 1)) :
    MvPolynomial.rename (Option.map (finCongr h)) (lambdaTuple R (n₁ + 1) r) =
      lambdaTuple R (n₂ + 1) (finCongr (congrArg (· + 1) h) r) := by
  subst h; simp [MvPolynomial.rename_id]

private lemma lambdaTuple_finCongr {n₁ n₂ : ℕ} (h : n₁ = n₂) (r : Fin n₁) :
    MvPolynomial.rename (Option.map (finCongr (congrArg (· - 1) h))) (lambdaTuple R n₁ r) =
      lambdaTuple R n₂ (finCongr h r) := by
  subst h; simp [MvPolynomial.rename_id]

omit [Module R[X] A] [IsScalarTower R R[X] A] in
private lemma bkv_eval_action_outer {k : ℕ} (hk : 1 ≤ k)
    (ρ : A →ₗ[R] M →ₗ[R] (R[X] ⊗[R] M)) (a : Fin (k + 1) → A) (i : Fin (k + 1)) (m : M) :
    evalSubst R M ((MvPolynomial.rename (Option.map (finCongr (by omega : 2 + k - 1 - 1 = k))) :
          MvPolynomial (Option (Fin (2 + k - 1 - 1))) R →ₐ[R]
            MvPolynomial (Option (Fin k)) R).comp
        (nrOuterSubst R 2 k
          ((finCongr (by omega : k + 1 = 2 + k - 1)).permCongr (bkvActionPerm k i))))
      (bkvActionOuterLin ρ (a i) m) =
      -(evalSubst R M (MvPolynomial.aeval (fun _ : Fin 1 ↦ lambdaTuple R (k + 1) i))
        ((polyTensorEquivMvOne R M) (ρ (a i) m))) := by
  let σ : Equiv.Perm (Fin (2 + k - 1)) :=
    (finCongr (by omega : k + 1 = 2 + k - 1)).permCongr (bkvActionPerm k i)
  rw [bkvActionOuterLin_apply]
  rw [map_neg]
  congr 1
  rw [flipLambda_def, evalSubstOne_def, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    LinearEquiv.apply_symm_apply, ← LinearMap.comp_apply, evalSubst_comp_evalSubstPoly]
  have halg : (substLift R
        ((MvPolynomial.rename (Option.map (finCongr (by omega : 2 + k - 1 - 1 = k))) :
            MvPolynomial (Option (Fin (2 + k - 1 - 1))) R →ₐ[R]
              MvPolynomial (Option (Fin k)) R).comp
          (nrOuterSubst R 2 k σ))).comp
      (Polynomial.aeval (-MvPolynomial.X (some (0 : Fin 1)) - MvPolynomial.X none)) =
      (MvPolynomial.aeval (fun _ : Fin 1 ↦ lambdaTuple R (k + 1) i)).comp
        (MvPolynomial.uniqueAlgEquiv R (Fin 1)).symm.toAlgHom := by
    apply Polynomial.algHom_ext
    simp only [AlgHom.comp_apply, Polynomial.aeval_X, map_sub, map_neg, substLift_X_some,
      substLift_X_none, nrOuterSubst_X R (by omega : 1 ≤ 2) hk, Fin.val_zero, ↓reduceIte]
    have hsum := sum_lambdaTuple_perm R (by omega : 1 ≤ k + 1) (bkvActionPerm k i)
    rw [Fin.sum_univ_castSucc, bkvActionPerm_last] at hsum
    have hsum' : (∑ j : Fin k,
        MvPolynomial.rename (Option.map (finCongr (by omega : 2 + k - 1 - 1 = k)))
          (lambdaTuple R (2 + k - 1) (σ ⟨j.1, by omega⟩))) =
        -MvPolynomial.X none - lambdaTuple R (k + 1) i := by
      rw [← eq_sub_of_add_eq hsum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [lambdaTuple_finCongr (R := R) (by omega : 2 + k - 1 = k + 1)]
      have harg : finCongr (by omega : 2 + k - 1 = k + 1) (σ ⟨j.1, by omega⟩) =
          (bkvActionPerm k i) j.castSucc := by
        dsimp [σ]
        apply Fin.ext
        simpa [Fin.val_cast] using congrArg Fin.val
          (congrArg (bkvActionPerm k i) (Fin.ext rfl : (⟨j.1, _⟩ : Fin (k + 1)) = j.castSucc))
      rw [harg]
    rw [map_sum, hsum', AlgEquiv.coe_toAlgHom,
      show (MvPolynomial.uniqueAlgEquiv R (Fin 1)).symm Polynomial.X = MvPolynomial.X (0 : Fin 1)
        from (MvPolynomial.uniqueAlgEquiv R (Fin 1)).symm_apply_eq.mpr (by simp),
      MvPolynomial.aeval_X]
    abel
  rw [halg, evalSubstPoly_def]
  change (evalSubst R M (((MvPolynomial.aeval (fun _ : Fin 1 ↦ lambdaTuple R (k + 1) i)).comp
        (MvPolynomial.uniqueAlgEquiv R (Fin 1)).symm.toAlgHom).comp
      (MvPolynomial.uniqueAlgEquiv R (Fin 1)).toAlgHom))
      ((polyTensorEquivMvOne R M) (ρ (a i) m)) = _
  have hid2 : ((MvPolynomial.uniqueAlgEquiv R (Fin 1)).symm.toAlgHom).comp
      (MvPolynomial.uniqueAlgEquiv R (Fin 1)).toAlgHom = AlgHom.id R (MvPolynomial (Fin 1) R) :=
    MvPolynomial.algHom_ext fun r ↦ by rw [Fin.eq_zero r]; simp
  rw [AlgHom.comp_assoc, hid2, AlgHom.comp_id]

omit [Module R[X] A] [IsScalarTower R R[X] A] in
private lemma applySubstMulti_bkvAction {k : ℕ} (hk : 1 ≤ k)
    (ρ : A →ₗ[R] M →ₗ[R] (R[X] ⊗[R] M)) (a : Fin (k + 1) → A) (i : Fin (k + 1))
    (z : MvPolynomial (Fin (k - 1)) R ⊗[R] M) :
    applySubstMulti R
      ((MvPolynomial.rename (Option.map (finCongr (by omega : 2 + k - 1 - 1 = k))) :
          MvPolynomial (Option (Fin (2 + k - 1 - 1))) R →ₐ[R] MvPolynomial (Option (Fin k)) R).comp
        (nrInnerSubst R 2 k
          ((finCongr (by omega : k + 1 = 2 + k - 1)).permCongr (bkvActionPerm k i))))
      ((MvPolynomial.rename (Option.map (finCongr (by omega : 2 + k - 1 - 1 = k))) :
          MvPolynomial (Option (Fin (2 + k - 1 - 1))) R →ₐ[R] MvPolynomial (Option (Fin k)) R).comp
        (nrOuterSubst R 2 k
          ((finCongr (by omega : k + 1 = 2 + k - 1)).permCongr (bkvActionPerm k i))))
      (bkvActionOuterLin ρ (a i)) z =
      -(applySubstMulti R
        (MvPolynomial.aeval (fun r : Fin (k - 1) ↦
          if h : r.1 < k then lambdaTuple R (k + 1) (i.succAbove ⟨r.1, h⟩) else 0))
        (MvPolynomial.aeval (fun _ : Fin 1 ↦ lambdaTuple R (k + 1) i))
        ((polyTensorEquivMvOne R M).toLinearMap.comp (ρ (a i))) z) := by
  have hψ : (MvPolynomial.rename (Option.map (finCongr (by omega : 2 + k - 1 - 1 = k))) :
        MvPolynomial (Option (Fin (2 + k - 1 - 1))) R →ₐ[R] MvPolynomial (Option (Fin k)) R).comp
      (nrInnerSubst R 2 k
        ((finCongr (by omega : k + 1 = 2 + k - 1)).permCongr (bkvActionPerm k i))) =
      MvPolynomial.aeval (fun r : Fin (k - 1) ↦
        if h : r.1 < k then lambdaTuple R (k + 1) (i.succAbove ⟨r.1, h⟩) else 0) := by
    apply MvPolynomial.algHom_ext; intro r
    simp only [AlgHom.comp_apply, nrInnerSubst_X R (by omega : 1 ≤ 2) hk, MvPolynomial.aeval_X,
      show r.1 < k by omega, ↓reduceDIte,
      lambdaTuple_finCongr (R := R) (by omega : 2 + k - 1 = k + 1)]
    congr 1; apply Fin.ext
    simp only [Equiv.permCongr_apply]
    exact congrArg Fin.val (bkvActionPerm_castSucc k i ⟨r.1, by omega⟩)
  induction z using TensorProduct.inductionOn with
  | tmul p m =>
    rw [applySubstMulti_tmul, applySubstMulti_tmul, bkv_eval_action_outer hk ρ a i m, map_neg, hψ]
    rfl
  | add _ _ h₁ h₂ => simp only [map_add, h₁, h₂, neg_add]

/-- Explicit Bakalov--Kac--Voronov coboundary formula `(eq:coboundary LCA)` / `pro:CE-operator`
for `bkvDiff` (`k ≥ 1`), over any commutative ring `R`. -/
theorem bkvDiff_apply {br : A →ₗ[R] A →ₗ[R] (R[X] ⊗[R] A)}
    {ρ : A →ₗ[R] M →ₗ[R] (R[X] ⊗[R] M)}
    (hbr_ses : IsConformalSesquilinear br) (hbr_skew : IsConformalSkew br)
    (hρ_ses : IsConformalSesquilinear ρ) {k : ℕ} (hk : 1 ≤ k) (f : Cochain R A M k)
    (a : Fin (k + 1) → A) :
    bkvDiff hbr_ses hbr_skew hρ_ses k f a =
      (∑ i : Fin (k + 1), bkvActionTerm ρ f a i) +
      (∑ i : Fin (k + 1), ∑ j : Fin (k + 1),
        if hij : i < j then bkvBracketTerm hk br f a i j hij else 0) := by
  rw [bkvDiff_def hbr_ses hbr_skew hρ_ses hk, Cochain.units_smul_apply,
    semidirectCochainProj_apply, Cochain.cast_apply]
  let x : Fin (k + 1) → A × M := fun r ↦ (a r, 0)
  rw [nrBracket_semidirect_eq_lift hbr_ses hbr_skew hρ_ses hk f
    (x ∘ ⇑(finCongr (by omega : 2 + k - 1 = k + 1))), snd_rename_inrAMMap]
  have hid_eq : k + 2 - 1 = 2 + k - 1 := by rw [Nat.add_comm]
  rw [map_sub, lm_units_smul, Units.smul_def, Units.smul_def, smul_sub, ← mul_smul,
    ← Units.val_mul, Int.units_mul_self, Units.val_one, one_zsmul, ← Units.smul_def]
  have hact : ((k : ℤ) - 1).negOnePow • TensorProduct.map (MvPolynomial.rename
      (finCongr (congrArg (· - 1) (by omega : 2 + k - 1 = k + 1)))).toLinearMap LinearMap.id
      (∑ σ ∈ Equiv.Perm.unshuffleFinset k (2 + k - 1), Equiv.Perm.sign σ •
        applySubstMulti R (nrInnerSubst R 2 k σ) (nrOuterSubst R 2 k σ)
          (bkvActionOuterLin ρ (x (finCongr (by omega : 2 + k - 1 = k + 1) (σ ⟨k, by omega⟩))).1)
          (f (fun j : Fin k ↦ (x (finCongr (by omega : 2 + k - 1 = k + 1)
            (σ ⟨j.1, by omega⟩))).1))) =
      ∑ i : Fin (k + 1), bkvActionTerm ρ f a i := by
    rw [map_sum, Finset.smul_sum]
    refine (Finset.sum_bij
      (fun i _ ↦ (finCongr (by omega : k + 1 = 2 + k - 1)).permCongr (bkvActionPerm k i))
      (fun i _ ↦ (permCongr_mem_unshuffle _).mpr (bkvActionPerm_mem k i))
      (fun _ _ _ _ h ↦ bkvActionPerm_inj k ((finCongr _).permCongr.injective h))
      (fun σ hσ ↦ by
        obtain ⟨i, hi⟩ := bkvActionPerm_surj k
          ((permCongr_mem_unshuffle (by omega : 2 + k - 1 = k + 1)).mpr hσ)
        exact ⟨i, Finset.mem_univ _, by
          ext r; dsimp [Equiv.permCongr_apply, finCongr_apply]; rw [hi]; simp⟩)
      (fun i _ ↦ ?_)).symm
    let σ : Equiv.Perm (Fin (2 + k - 1)) :=
      (finCongr (by omega : k + 1 = 2 + k - 1)).permCongr (bkvActionPerm k i)
    have hsign : Equiv.Perm.sign σ = (-1 : ℤˣ) ^ i.1 * (-1 : ℤˣ) ^ k := by
      rw [Equiv.Perm.sign_permCongr, bkvActionPerm_sign]
    have ha1 : (x (finCongr (by omega : 2 + k - 1 = k + 1) (σ ⟨k, by omega⟩))).1 = a i := by
      dsimp [x, σ]; congr 1
      simp only [finCongr_apply]
      exact bkvActionPerm_last k i
    have ha2 : (fun j : Fin k ↦ (x (finCongr (by omega : 2 + k - 1 = k + 1)
        (σ ⟨j.1, by omega⟩))).1) = a ∘ i.succAbove := funext fun j ↦ by
      dsimp [x, σ]; congr 1
      simp only [finCongr_apply]
      exact bkvActionPerm_castSucc k i j
    rw [lm_units_smul, hsign, smul_smul,
      evalSubst_applySubstMulti_rename (by omega : 2 + k - 1 - 1 = k),
      ha1, ha2, applySubstMulti_bkvAction hk ρ a i, smul_neg, ← Units.neg_smul, bkvActionTerm_def]
    congr 1
    have hpow : ∀ n : ℕ, (-1 : ℤˣ) ^ n = (n : ℤ).negOnePow := fun n ↦ by
      induction n with
      | zero => simp
      | succ m ih => rw [pow_succ, ih, Nat.cast_succ, Int.negOnePow_add, Int.negOnePow_one]
    rw [hpow k, mul_left_comm ((k : ℤ) - 1).negOnePow, ← Int.negOnePow_add,
      show (k : ℤ) - 1 + k = 2 * (k : ℤ) - 1 by ring,
      Int.negOnePow_eq_neg_of_odd_sub (a := 2 * (k : ℤ) - 1) (b := 0) ⟨(k : ℤ) - 1, by ring⟩,
      Int.negOnePow_zero, mul_neg_one, neg_neg]
  have hbr : -((TensorProduct.map
      (MvPolynomial.rename (finCongr (congrArg (· - 1) (by omega : 2 + k - 1 = k + 1)))).toLinearMap
      LinearMap.id)
      (TensorProduct.map
        (MvPolynomial.rename (finCongr (congrArg (· - 1) hid_eq))).toLinearMap LinearMap.id
        (∑ σ ∈ Equiv.Perm.unshuffleFinset 2 (k + 2 - 1), Equiv.Perm.sign σ •
          applySubstMulti R (nrInnerSubst R k 2 σ) (nrOuterSubst R k 2 σ)
            (bkvBracketOuterLin hk f σ (fun i ↦
              ((x ∘ ⇑(finCongr (by omega : 2 + k - 1 = k + 1)))
                (finCongr hid_eq i)).1))
            (polyTensorEquivMvOne R A
              (br ((x ∘ ⇑(finCongr (by omega : 2 + k - 1 = k + 1)))
                    (finCongr hid_eq (σ ⟨0, by omega⟩))).1
                  ((x ∘ ⇑(finCongr (by omega : 2 + k - 1 = k + 1)))
                    (finCongr hid_eq (σ ⟨1, by omega⟩))).1))))) =
      ∑ i : Fin (k + 1), ∑ j : Fin (k + 1),
        if hij : i < j then bkvBracketTerm hk br f a i j hij else 0 := by
    rw [← LinearMap.comp_apply, ← TensorProduct.map_comp, LinearMap.comp_id,
      show (MvPolynomial.rename (finCongr (congrArg (· - 1)
              (by omega : 2 + k - 1 = k + 1))) :
              MvPolynomial (Fin (2 + k - 1 - 1)) R →ₐ[R] MvPolynomial (Fin k) R).toLinearMap.comp
            (MvPolynomial.rename (finCongr (congrArg (· - 1) hid_eq)) :
              MvPolynomial (Fin (k + 2 - 1 - 1)) R →ₐ[R]
                MvPolynomial (Fin (2 + k - 1 - 1)) R).toLinearMap =
          (MvPolynomial.rename (finCongr (by omega : k + 2 - 1 - 1 = k)) :
            MvPolynomial (Fin (k + 2 - 1 - 1)) R →ₐ[R] MvPolynomial (Fin k) R).toLinearMap from
        LinearMap.ext fun p ↦ AlgHom.congr_fun
          (MvPolynomial.algHom_ext fun _ ↦ by simp :
            ((MvPolynomial.rename (finCongr (congrArg (· - 1)
                (by omega : 2 + k - 1 = k + 1))) :
                MvPolynomial (Fin (2 + k - 1 - 1)) R →ₐ[R] MvPolynomial (Fin k) R).comp
              (MvPolynomial.rename (finCongr (congrArg (· - 1) hid_eq)) :
                MvPolynomial (Fin (k + 2 - 1 - 1)) R →ₐ[R]
                  MvPolynomial (Fin (2 + k - 1 - 1)) R)) =
            (MvPolynomial.rename (finCongr (by omega : k + 2 - 1 - 1 = k)) :
              MvPolynomial (Fin (k + 2 - 1 - 1)) R →ₐ[R] MvPolynomial (Fin k) R)) p,
      map_sum, ← Finset.sum_neg_distrib]
    have hsplit : (∑ i : Fin (k + 1), ∑ j : Fin (k + 1),
        if hij : i < j then bkvBracketTerm hk br f a i j hij else 0) =
        ∑ p ∈ Finset.univ.filter (fun p : Fin (k + 1) × Fin (k + 1) ↦ p.1 < p.2),
          if hij : p.1 < p.2 then bkvBracketTerm hk br f a p.1 p.2 hij else 0 := by
      rw [← Fintype.sum_prod_type', Finset.sum_filter]
      exact Finset.sum_congr rfl fun p _ ↦ by split_ifs <;> rfl
    rw [hsplit]
    refine Finset.sum_bij
      (fun σ _ ↦ (finCongr (by omega : k + 2 - 1 = k + 1) (σ ⟨0, by omega⟩),
        finCongr (by omega : k + 2 - 1 = k + 1) (σ ⟨1, by omega⟩)))
      (fun σ hσ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        Fin.lt_def.mpr <| Fin.lt_def.mp ((Equiv.Perm.isUnshuffle_iff.mp
          (Equiv.Perm.mem_unshuffleFinset.mp hσ)).1 (by dsimp; omega) (by dsimp; omega)
          (Fin.mk_lt_mk.mpr (by omega)))⟩)
      (fun σ₁ hσ₁ σ₂ hσ₂ h ↦ by
        obtain ⟨i₁, j₁, hij₁, h1⟩ := bkvBracketPerm_surj hk hσ₁
        obtain ⟨i₂, j₂, hij₂, h2⟩ := bkvBracketPerm_surj hk hσ₂
        have hpair : i₁ = i₂ ∧ j₁ = j₂ := by
          have hi1 : i₁ = finCongr (by omega : k + 2 - 1 = k + 1) (σ₁ ⟨0, by omega⟩) := by
            simpa [Fin.ext_iff] using
              (bkvBracketPerm_zero hk hij₁).symm.trans (congrArg (· ⟨0, by omega⟩) h1)
          have hj1 : j₁ = finCongr (by omega : k + 2 - 1 = k + 1) (σ₁ ⟨1, by omega⟩) := by
            simpa [Fin.ext_iff] using
              (bkvBracketPerm_one hk hij₁).symm.trans (congrArg (· ⟨1, by omega⟩) h1)
          have hi2 : i₂ = finCongr (by omega : k + 2 - 1 = k + 1) (σ₂ ⟨0, by omega⟩) := by
            simpa [Fin.ext_iff] using
              (bkvBracketPerm_zero hk hij₂).symm.trans (congrArg (· ⟨0, by omega⟩) h2)
          have hj2 : j₂ = finCongr (by omega : k + 2 - 1 = k + 1) (σ₂ ⟨1, by omega⟩) := by
            simpa [Fin.ext_iff] using
              (bkvBracketPerm_one hk hij₂).symm.trans (congrArg (· ⟨1, by omega⟩) h2)
          rw [hi1, hj1, hi2, hj2]; exact ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩
        rcases hpair with ⟨rfl, rfl⟩
        exact h1.symm.trans h2)
      (fun p hp ↦ ⟨bkvBracketPerm hk (Finset.mem_filter.mp hp).2,
        bkvBracketPerm_mem hk (Finset.mem_filter.mp hp).2,
        Prod.ext
          (Fin.ext (congrArg Fin.val (bkvBracketPerm_zero hk (Finset.mem_filter.mp hp).2)))
          (Fin.ext (congrArg Fin.val (bkvBracketPerm_one hk (Finset.mem_filter.mp hp).2)))⟩)
      (fun σ hσ ↦ ?_)
    dsimp only
    have hij : finCongr (by omega : k + 2 - 1 = k + 1) (σ ⟨0, by omega⟩) <
        finCongr (by omega : k + 2 - 1 = k + 1) (σ ⟨1, by omega⟩) :=
      Fin.lt_def.mpr <| Fin.lt_def.mp ((Equiv.Perm.isUnshuffle_iff.mp
        (Equiv.Perm.mem_unshuffleFinset.mp hσ)).1 (by dsimp; omega) (by dsimp; omega)
        (Fin.mk_lt_mk.mpr (by omega)))
    simp only [hij, ↓reduceDIte]
    set i := finCongr (by omega : k + 2 - 1 = k + 1) (σ ⟨0, by omega⟩)
    set j := finCongr (by omega : k + 2 - 1 = k + 1) (σ ⟨1, by omega⟩)
    obtain ⟨i₀, j₀, _, hσeq⟩ := bkvBracketPerm_surj hk hσ
    have hi_eq : i₀ = i := by
      simpa [i, Fin.ext_iff] using
        (bkvBracketPerm_zero hk _).symm.trans (congrArg (· ⟨0, by omega⟩) hσeq)
    have hj_eq : j₀ = j := by
      simpa [j, Fin.ext_iff] using
        (bkvBracketPerm_one hk _).symm.trans (congrArg (· ⟨1, by omega⟩) hσeq)
    subst hi_eq hj_eq
    have hsign : Equiv.Perm.sign σ = (-1 : ℤˣ) ^ (i.1 + j.1 + 1) :=
      (congrArg Equiv.Perm.sign hσeq.symm).trans (bkvBracketPerm_sign hk _)
    rw [lm_units_smul, hsign, ← Units.neg_smul,
      show -((-1 : ℤˣ) ^ (i.1 + j.1 + 1)) = (-1 : ℤˣ) ^ (i.1 + j.1) by
        apply Units.ext; push_cast; rw [pow_succ]; ring,
      bkvBracketTerm_def, evalSubst_applySubstMulti_rename (by omega : k + 2 - 1 - 1 = k)]
    congr 1
    have hdrop (r : Fin (k - 1)) :
        finCongr (by omega : k + 2 - 1 = k + 1) (σ ⟨2 + r.1, by omega⟩) =
          bkvDropPair hk hij r := by
      simpa [Fin.ext_iff] using
        (congrArg (· ⟨2 + r.1, by omega⟩) hσeq).symm.trans (bkvBracketPerm_drop hk hij r)
    have hψ1 : ((MvPolynomial.rename (Option.map (finCongr (by omega : k + 2 - 1 - 1 = k))) :
          MvPolynomial (Option (Fin (k + 2 - 1 - 1))) R →ₐ[R]
            MvPolynomial (Option (Fin k)) R).comp
        (nrInnerSubst R k 2 σ)) =
        MvPolynomial.aeval (fun _ : Fin 1 ↦ lambdaTuple R (k + 1) i) :=
      MvPolynomial.algHom_ext fun r ↦ by
        simp only [AlgHom.comp_apply, nrInnerSubst_X R hk (by omega : 1 ≤ 2), MvPolynomial.aeval_X,
          lambdaTuple_finCongr (R := R) (by omega : k + 2 - 1 = k + 1)]
        congr 1; simp [i, Fin.eq_zero r]
    have hψ2 : ((MvPolynomial.rename (Option.map (finCongr (by omega : k + 2 - 1 - 1 = k))) :
          MvPolynomial (Option (Fin (k + 2 - 1 - 1))) R →ₐ[R]
            MvPolynomial (Option (Fin k)) R).comp
        (nrOuterSubst R k 2 σ)) =
        MvPolynomial.aeval (fun r : Fin (k - 1) ↦
          if _hr : r.1 = 0 then lambdaTuple R (k + 1) i + lambdaTuple R (k + 1) j
          else lambdaTuple R (k + 1) (bkvDropPair hk hij ⟨r.1 - 1, by omega⟩)) :=
      MvPolynomial.algHom_ext fun r ↦ by
        simp only [AlgHom.comp_apply, nrOuterSubst_X R hk (by omega : 1 ≤ 2), MvPolynomial.aeval_X]
        split_ifs with hr
        · rw [Fin.sum_univ_two, map_add,
            lambdaTuple_finCongr (R := R) (by omega : k + 2 - 1 = k + 1),
            lambdaTuple_finCongr (R := R) (by omega : k + 2 - 1 = k + 1)]
          congr 1
        · rw [lambdaTuple_finCongr (R := R) (by omega : k + 2 - 1 = k + 1), ← hdrop]
          congr 2; exact congrArg σ (Fin.ext (by dsimp; omega))
    have hF : bkvBracketOuterLin hk f σ (fun r ↦
        ((x ∘ ⇑(finCongr (by omega : 2 + k - 1 = k + 1))) (finCongr hid_eq r)).1) =
        bkvBracketMap hk f (fun r ↦ a (bkvDropPair hk hij r)) := by
      ext u; rw [bkvBracketOuterLin_apply, bkvBracketMap_apply]; congr 1; funext r
      by_cases hr : r.1 = 0
      · simp [nrOuterTuple_def, hr]
      · simp only [nrOuterTuple_def, hr, ↓reduceDIte, Function.comp_apply, x]
        rw [← hdrop ⟨r.1 - 1, by omega⟩]
        exact congrArg a (Fin.ext (congrArg (fun q ↦ (σ q).1) (Fin.ext (by dsimp))))
    have ha0 : (x (finCongr (by omega : 2 + k - 1 = k + 1)
        (finCongr hid_eq (σ ⟨0, by omega⟩)))).1 = a i := by
      dsimp [x, i]; congr 1
    have ha1' : (x (finCongr (by omega : 2 + k - 1 = k + 1)
        (finCongr hid_eq (σ ⟨1, by omega⟩)))).1 = a j := by
      dsimp [x, j]; congr 1
    rw [hψ1, hψ2, hF]
    dsimp only [Function.comp_apply]
    rw [ha0, ha1']
  dsimp only [Function.comp_apply] at hact hbr ⊢
  rw [hact, sub_eq_add_neg, hbr]

/-- Degree-`1` specialization of `bkvDiff_apply`:
`(d₁ f)_λ(a, b) = ρ(a)_λ (f b) - ρ(b)_{-λ - ∂} (f a) - f([a_λ b])`. -/
theorem bkvDiff_one_apply {br : A →ₗ[R] A →ₗ[R] (R[X] ⊗[R] A)}
    {ρ : A →ₗ[R] M →ₗ[R] (R[X] ⊗[R] M)}
    (hbr_ses : IsConformalSesquilinear br) (hbr_skew : IsConformalSkew br)
    (hρ_ses : IsConformalSesquilinear ρ) (f : A →ₗ[R[X]] M) (a b : A) :
    (polyTensorEquivMvOne R M).symm
        (bkvDiff hbr_ses hbr_skew hρ_ses 1 ((cochainOneEquiv R A M).symm f) ![a, b]) =
      ρ a (f b) - flipLambda R M (ρ b (f a)) -
        TensorProduct.map LinearMap.id (f.restrictScalars R) (br a b) := by
  rw [bkvDiff_apply hbr_ses hbr_skew hρ_ses (le_refl 1), Fin.sum_univ_two, Fin.sum_univ_two,
    Fin.sum_univ_two, Fin.sum_univ_two]
  have hlt01 : (0 : Fin 2) < 1 := by omega
  simp only [lt_irrefl, show ¬ ((1 : Fin 2) < 0) by omega, hlt01, ↓reduceDIte, add_zero, zero_add]
  have hid : (MvPolynomial.aeval (fun _ : Fin 1 ↦ lambdaTuple R 2 0) :
      MvPolynomial (Fin 1) R →ₐ[R] MvPolynomial (Option (Fin 1)) R) = MvPolynomial.rename some :=
    MvPolynomial.algHom_ext fun r ↦ by rw [Fin.eq_zero r]; simp [lambdaTuple_of_lt]
  have hact0 : (polyTensorEquivMvOne R M).symm
      (bkvActionTerm ρ ((cochainOneEquiv R A M).symm f) ![a, b] 0) = ρ a (f b) := by
    rw [bkvActionTerm_def]
    simp only [Fin.val_zero, pow_zero, one_smul, cochainOneEquiv_symm_apply, Function.comp_apply,
      Fin.succAbove_zero, Matrix.cons_val_zero, applySubstMulti_tmul, map_one, one_apply_eq_self,
      LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
    change (polyTensorEquivMvOne R M).symm (evalSubst R M
      (MvPolynomial.aeval (fun _ : Fin 1 ↦ lambdaTuple R 2 0))
      ((polyTensorEquivMvOne R M) (ρ a (f b)))) = ρ a (f b)
    rw [hid, evalSubst_id, LinearMap.id_apply, LinearEquiv.symm_apply_apply]
  have hact1 : (polyTensorEquivMvOne R M).symm
      (bkvActionTerm ρ ((cochainOneEquiv R A M).symm f) ![a, b] 1) =
      -flipLambda R M (ρ b (f a)) := by
    rw [bkvActionTerm_def]
    simp only [Fin.val_one, pow_one, Units.neg_smul, one_smul, map_neg,
      cochainOneEquiv_symm_apply, Function.comp_apply, Matrix.cons_val_one, Matrix.cons_val_zero,
      applySubstMulti_tmul, map_one, one_apply_eq_self, LinearMap.comp_apply,
      LinearEquiv.coe_toLinearMap]
    rw [show ![a, b] (Fin.succAbove 1 0) = a from rfl]
    congr 1
    have hφ : (MvPolynomial.aeval (fun _ : Fin 1 ↦ lambdaTuple R 2 1) :
        MvPolynomial (Fin 1) R →ₐ[R] MvPolynomial (Option (Fin 1)) R) =
        (Polynomial.aeval (-MvPolynomial.X (some (0 : Fin 1)) - MvPolynomial.X none)).comp
          (MvPolynomial.uniqueAlgEquiv R (Fin 1)).toAlgHom :=
      MvPolynomial.algHom_ext fun r ↦ by
        rw [Fin.eq_zero r]
        simp [lambdaTuple_of_eq R (by decide : (1 : Fin 2).1 = 2 - 1)]
    rw [flipLambda_def, evalSubstOne_def, evalSubstPoly_def]
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, hφ]
  have hbr01 : (polyTensorEquivMvOne R M).symm
      (bkvBracketTerm (le_refl 1) br ((cochainOneEquiv R A M).symm f) ![a, b] 0 1 hlt01) =
      -TensorProduct.map LinearMap.id (f.restrictScalars R) (br a b) := by
    rw [bkvBracketTerm_def]
    simp only [Fin.val_zero, Fin.val_one, zero_add, pow_one, Units.neg_smul, one_smul, map_neg,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    congr 1
    induction br a b using TensorProduct.inductionOn with
    | tmul p u =>
      simp only [polyTensorEquivMvOne_tmul, applySubstMulti_tmul, TensorProduct.map_tmul,
        LinearMap.id_apply, LinearMap.restrictScalars_apply, bkvBracketMap_apply]
      rw [show (fun r : Fin 1 ↦ if _ : r.1 = 0 then u else
            ![a, b] (bkvDropPair (le_refl 1) hlt01 ⟨r.1 - 1, by omega⟩)) = fun _ ↦ u from
          funext fun r ↦ by rw [Fin.eq_zero r]; rfl,
        cochainOneEquiv_symm_apply, evalSubst_one_tmul, hid, actPoly_rename_some,
        TensorProduct.smul_tmul', smul_eq_mul, mul_one, polyTensorEquivMvOne_symm_tmul,
        AlgEquiv.apply_symm_apply]
    | add _ _ h₁ h₂ => simp only [map_add, h₁, h₂]
  rw [map_add, map_add, hact0, hact1, hbr01]; abel

private lemma evalNegPartial_shifted_action {br : A →ₗ[R] A →ₗ[R] (R[X] ⊗[R] A)}
    {ρ : A →ₗ[R] M →ₗ[R] (R[X] ⊗[R] M)}
    (_hbr : IsLieConformalBracket br) (hρ : IsLieConformalModule br ρ) (a b : A) (m₀ : M) :
    ρ a (evalNegPartial R M (ρ b m₀)) - flipLambda R M (ρ b (evalNegPartial R M (ρ a m₀))) -
      TensorProduct.map LinearMap.id
        ((cochainOneEquiv R A M (bkvDiffZero hρ.sesqui
          (CochainZero.mk R M m₀))).restrictScalars R) (br a b) = 0 := by
  let L0 : MvPolynomial (Option (Fin 1)) R := MvPolynomial.X (some 0)
  let D0 : MvPolynomial (Option (Fin 1)) R := MvPolynomial.X none
  let α : MvPolynomial (Fin 2) R →ₐ[R] MvPolynomial (Option (Fin 1)) R :=
    MvPolynomial.aeval (fun i : Fin 2 ↦ if i = 0 then L0 else -L0 - D0)
  have hL0 : α (MvPolynomial.X 0) = L0 := by simp [α]
  have hM0 : α (MvPolynomial.X 1) = -L0 - D0 := by simp [α]
  have hx1 : (MvPolynomial.uniqueAlgEquiv R (Fin 1)).symm Polynomial.X =
      MvPolynomial.X (0 : Fin 1) :=
    (MvPolynomial.uniqueAlgEquiv R (Fin 1)).symm_apply_eq.mpr (by simp)
  have hid_eq : ((MvPolynomial.uniqueAlgEquiv R (Fin 1)).symm.toAlgHom).comp
      (MvPolynomial.uniqueAlgEquiv R (Fin 1)).toAlgHom = AlgHom.id R (MvPolynomial (Fin 1) R) :=
    MvPolynomial.algHom_ext fun i ↦ by rw [Fin.eq_zero i]; simp
  have hα₀ : (substLift R α).comp (Polynomial.aeval (MvPolynomial.X (some (0 : Fin 2)))) =
      (MvPolynomial.rename (some : Fin 1 → Option (Fin 1))).comp
        (MvPolynomial.uniqueAlgEquiv R (Fin 1)).symm.toAlgHom :=
    Polynomial.algHom_ext <| by
      simp only [AlgHom.comp_apply, Polynomial.aeval_X, substLift_X_some, hL0, L0,
        AlgEquiv.coe_toAlgHom, hx1, MvPolynomial.rename_X]
  have hα₁ : (substLift R α).comp (Polynomial.aeval (MvPolynomial.X (some (1 : Fin 2)))) =
      Polynomial.aeval (-L0 - D0) :=
    Polynomial.algHom_ext <| by simp [substLift_X_some, hM0]
  have hα_add : (substLift R α).comp
      (Polynomial.aeval (MvPolynomial.X (some (0 : Fin 2)) + MvPolynomial.X (some 1))) =
      Polynomial.aeval (-D0) :=
    Polynomial.algHom_ext <| by
      simp only [AlgHom.comp_apply, Polynomial.aeval_X, map_add, substLift_X_some, hL0, hM0]; abel
  have hsmul (q : MvPolynomial (Fin 1) R) (z : R[X] ⊗[R] M) :
      (polyTensorEquivMvOne R M).symm (q • (polyTensorEquivMvOne R M) z) =
        MvPolynomial.uniqueAlgEquiv R (Fin 1) q • z := by
    induction z using TensorProduct.inductionOn with
    | tmul p m =>
      rw [polyTensorEquivMvOne_tmul, TensorProduct.smul_tmul', polyTensorEquivMvOne_symm_tmul,
        smul_eq_mul, map_mul, AlgEquiv.apply_symm_apply, TensorProduct.smul_tmul', smul_eq_mul]
    | add _ _ h₁ h₂ => simp only [smul_add, map_add, h₁, h₂]
  have hpart_mv (z : R[X] ⊗[R] M) :
      (polyTensorEquivMvOne R M).symm (tensorPartial R (Fin 1) M ((polyTensorEquivMvOne R M) z)) =
        polyTensorPartial R M z := by
    induction z using TensorProduct.inductionOn with
    | tmul p m =>
      rw [polyTensorEquivMvOne_tmul, tensorPartial_tmul, polyTensorEquivMvOne_symm_tmul,
        AlgEquiv.apply_symm_apply, polyTensorPartial_tmul]
    | add _ _ h₁ h₂ => simp only [map_add, h₁, h₂]
  have hact_L0 (z : R[X] ⊗[R] M) :
      (polyTensorEquivMvOne R M).symm (actPoly R (Fin 1) M L0 ((polyTensorEquivMvOne R M) z)) =
        (Polynomial.X : R[X]) • z := by rw [actPoly_X_some, hsmul]; simp
  have hact_D0 (z : R[X] ⊗[R] M) :
      (polyTensorEquivMvOne R M).symm (actPoly R (Fin 1) M D0 ((polyTensorEquivMvOne R M) z)) =
        polyTensorPartial R M z := by rw [actPoly_X_none, hpart_mv]
  have hact_aeval (Q : MvPolynomial (Option (Fin 1)) R) (fQ : (R[X] ⊗[R] M) →ₗ[R] (R[X] ⊗[R] M))
      (hfQ : ∀ w, (polyTensorEquivMvOne R M).symm
        (actPoly R (Fin 1) M Q ((polyTensorEquivMvOne R M) w)) = fQ w)
      (h : M →ₗ[R] (R[X] ⊗[R] M)) (gM : M →ₗ[R] M)
      (hg : ∀ u, h (gM u) = fQ (h u)) (p : R[X]) (u : M) :
      (polyTensorEquivMvOne R M).symm
        (actPoly R (Fin 1) M (Polynomial.aeval Q p) ((polyTensorEquivMvOne R M) (h u))) =
        h (Polynomial.aeval gM p u) := by
    induction p using Polynomial.induction_on generalizing u with
    | C c => simp [Polynomial.aeval_C, Algebra.algebraMap_eq_smul_one]
    | add p₁ p₂ hp₁ hp₂ => simp only [map_add, LinearMap.add_apply, hp₁, hp₂]
    | monomial n c ih =>
      rw [pow_succ, ← mul_assoc, mul_comm _ Polynomial.X, Polynomial.aeval_mul,
        Polynomial.aeval_X, map_mul, mul_apply_eq_comp]
      nth_rw 2 [Polynomial.aeval_mul]
      rw [Polynomial.aeval_X, mul_apply_eq_comp,
        ← LinearEquiv.apply_symm_apply (polyTensorEquivMvOne R M)
          (actPoly R (Fin 1) M (Polynomial.aeval Q _) _),
        hfQ, ih u, ← hg]
  have hact_negLD (h : M →ₗ[R] (R[X] ⊗[R] M))
      (hh : ∀ u, h (partialOp R M u) = polyTensorPartial R M (h u) + (Polynomial.X : R[X]) • h u)
      (p : R[X]) (m : M) :
      (polyTensorEquivMvOne R M).symm
        (actPoly R (Fin 1) M (Polynomial.aeval (-L0 - D0) p) ((polyTensorEquivMvOne R M) (h m))) =
        h (Polynomial.aeval (-(partialOp R M).restrictScalars R) p m) :=
    hact_aeval (-L0 - D0) (-(Algebra.lsmul R R (R[X] ⊗[R] M) Polynomial.X + polyTensorPartial R M))
      (fun w ↦ by
        rw [map_sub, map_neg, LinearMap.sub_apply, LinearMap.neg_apply, map_sub, map_neg,
          hact_L0, hact_D0, LinearMap.neg_apply, LinearMap.add_apply, Algebra.lsmul_coe]; abel)
      h (-(partialOp R M).restrictScalars R)
      (fun u ↦ by
        rw [LinearMap.neg_apply, LinearMap.restrictScalars_apply, map_neg, hh u,
          LinearMap.neg_apply, LinearMap.add_apply, Algebra.lsmul_coe]; abel) p m
  have hemb : ∀ w : R[X] ⊗[R] M,
      evalSubst R M α (embedFst R M w) = (polyTensorEquivMvOne R M) w := fun w ↦ by
    rw [embedFst_def, ← LinearMap.comp_apply (evalSubst R M α), evalSubst_comp_evalSubstPoly, hα₀,
      evalSubstPoly_def]
    change evalSubst R M (((MvPolynomial.rename some).comp
        (MvPolynomial.uniqueAlgEquiv R (Fin 1)).symm.toAlgHom).comp
      (MvPolynomial.uniqueAlgEquiv R (Fin 1)).toAlgHom) ((polyTensorEquivMvOne R M) w) = _
    rw [AlgHom.comp_assoc, hid_eq, AlgHom.comp_id, evalSubst_id, LinearMap.id_apply]
  have hright (h : M →ₗ[R] (R[X] ⊗[R] M))
      (hh : ∀ u, h (partialOp R M u) = polyTensorPartial R M (h u) + (Polynomial.X : R[X]) • h u)
      (z : R[X] ⊗[R] M) :
      (polyTensorEquivMvOne R M).symm (evalSubst R M α (applyRight₁ R h z)) =
        h (evalNegPartial R M z) := by
    induction z using TensorProduct.inductionOn with
    | tmul p m =>
      rw [applyRight₁_def, applySubstTwo_tmul, evalSubst_actPoly, ← embedFst_def, hemb,
        show (substLift R α) ((Polynomial.aeval (MvPolynomial.X (some (1 : Fin 2)))) p) =
          Polynomial.aeval (-L0 - D0) p from AlgHom.congr_fun hα₁ p,
        evalNegPartial_tmul, hact_negLD h hh]
    | add _ _ h₁ h₂ => simp only [map_add, h₁, h₂]
  have hflip_mv : ∀ w : R[X] ⊗[R] M,
      evalSubst R M α (embedSnd R M w) = (polyTensorEquivMvOne R M) (flipLambda R M w) := fun w ↦ by
    rw [embedSnd_def, ← LinearMap.comp_apply (evalSubst R M α), evalSubst_comp_evalSubstPoly, hα₁,
      show (-L0 - D0 : MvPolynomial (Option (Fin 1)) R) =
        -MvPolynomial.X (some (0 : Fin 1)) - MvPolynomial.X none from rfl,
      flipLambda_def, evalSubstOne_def, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
      LinearEquiv.apply_symm_apply]
  have hleft (h : M →ₗ[R] (R[X] ⊗[R] M))
      (hh : ∀ u, h (partialOp R M u) = polyTensorPartial R M (h u) + (Polynomial.X : R[X]) • h u)
      (z : R[X] ⊗[R] M) :
      (polyTensorEquivMvOne R M).symm (evalSubst R M α (applyLeft₁ R h z)) =
        flipLambda R M (h (evalNegPartial R M z)) := by
    have hflip_part : ∀ u : M, flipLambda R M (h (partialOp R M u)) =
        (-Polynomial.X : R[X]) • flipLambda R M (h u) := fun u ↦ by
      rw [hh, map_add, flipLambda_partial, flipLambda_smul_X]; abel
    have hact_L : ∀ (p : R[X]) (u : M), (polyTensorEquivMvOne R M).symm
        (actPoly R (Fin 1) M (Polynomial.aeval L0 p)
          ((polyTensorEquivMvOne R M) (flipLambda R M (h u)))) =
        flipLambda R M (h (Polynomial.aeval (-(partialOp R M).restrictScalars R) p u)) :=
      hact_aeval L0 (Algebra.lsmul R R (R[X] ⊗[R] M) Polynomial.X)
        (fun w ↦ by rw [hact_L0, Algebra.lsmul_coe])
        ((flipLambda R M).comp h) (-(partialOp R M).restrictScalars R)
        (fun u ↦ by
          rw [LinearMap.comp_apply, LinearMap.neg_apply, LinearMap.restrictScalars_apply,
            map_neg, map_neg, hflip_part, neg_smul, neg_neg, Algebra.lsmul_coe]; rfl)
    induction z using TensorProduct.inductionOn with
    | tmul p m =>
      rw [applyLeft₁_def, applySubstTwo_tmul, evalSubst_actPoly, ← embedSnd_def, hflip_mv,
        show (substLift R α) ((Polynomial.aeval (MvPolynomial.X (some (0 : Fin 2)))) p) =
          Polynomial.aeval L0 p from
          AlgHom.congr_fun
            (Polynomial.algHom_ext (by simp [substLift_X_some, hL0]) :
              (substLift R α).comp (Polynomial.aeval (MvPolynomial.X (some (0 : Fin 2)))) =
                Polynomial.aeval L0) p,
        evalNegPartial_tmul, hact_L]
    | add _ _ h₁ h₂ => simp only [map_add, h₁, h₂]
  have hemb_add : ∀ w : R[X] ⊗[R] M,
      (polyTensorEquivMvOne R M).symm (evalSubst R M α (embedAdd R M w)) =
        (1 : R[X]) ⊗ₜ[R] evalNegPartial R M w := fun w ↦ by
    rw [embedAdd_def, ← LinearMap.comp_apply (evalSubst R M α),
      evalSubst_comp_evalSubstPoly, hα_add]
    induction w using TensorProduct.inductionOn with
    | tmul q n =>
      rw [evalSubstPoly_tmul, evalNegPartial_tmul,
        show (1 : MvPolynomial (Fin 1) R) ⊗ₜ[R] n = (polyTensorEquivMvOne R M) ((1 : R[X]) ⊗ₜ[R] n)
          from by rw [polyTensorEquivMvOne_tmul, map_one]]
      exact hact_aeval (-D0) (-polyTensorPartial R M)
        (fun z ↦ by
          rw [map_neg, LinearMap.neg_apply, map_neg, hact_D0, LinearMap.neg_apply])
        (TensorProduct.mk R R[X] M 1) (-(partialOp R M).restrictScalars R)
        (fun u ↦ by
          simp only [LinearMap.neg_apply, LinearMap.restrictScalars_apply, TensorProduct.mk_apply,
            polyTensorPartial_tmul, TensorProduct.tmul_neg]) q n
    | add _ _ h₁ h₂ => simp only [map_add, TensorProduct.tmul_add, h₁, h₂]
  have hadd_eval (h : A →ₗ[R] (R[X] ⊗[R] M)) (z : R[X] ⊗[R] A) :
      (polyTensorEquivMvOne R M).symm (evalSubst R M α (applyLeftAdd R h z)) =
        TensorProduct.map LinearMap.id (LinearMap.comp (evalNegPartial R M) h) z := by
    induction z using TensorProduct.inductionOn with
    | tmul p u =>
      rw [applyLeftAdd_def, applySubstTwo_tmul, evalSubst_actPoly,
        show (substLift R α) ((Polynomial.aeval (MvPolynomial.X (some (0 : Fin 2)))) p) =
          (((MvPolynomial.rename (some : Fin 1 → Option (Fin 1))).comp
            (MvPolynomial.uniqueAlgEquiv R (Fin 1)).symm.toAlgHom)) p from AlgHom.congr_fun hα₀ p,
        ← embedAdd_def]
      induction p using Polynomial.induction_on generalizing u with
      | C c =>
        rw [Polynomial.C_eq_algebraMap, Algebra.algebraMap_eq_smul_one, map_smul, map_smul,
          LinearMap.smul_apply, map_one, map_one, one_apply_eq_self, map_smul, hemb_add,
          TensorProduct.map_tmul, LinearMap.id_apply, LinearMap.comp_apply,
          TensorProduct.smul_tmul']
      | add p₁ p₂ hp₁ hp₂ =>
        rw [map_add, map_add, LinearMap.add_apply, map_add, hp₁, hp₂, TensorProduct.add_tmul,
          map_add]
      | monomial n c ih =>
        rw [pow_succ, ← mul_assoc, mul_comm _ Polynomial.X]
        have hact_mul : actPoly R (Fin 1) M
            (((MvPolynomial.rename (some : Fin 1 → Option (Fin 1))).comp
              (MvPolynomial.uniqueAlgEquiv R (Fin 1)).symm.toAlgHom)
                (Polynomial.X * (Polynomial.C c * Polynomial.X ^ n)))
            (evalSubst R M α (embedAdd R M (h u))) =
            actPoly R (Fin 1) M L0 (actPoly R (Fin 1) M
              (((MvPolynomial.rename (some : Fin 1 → Option (Fin 1))).comp
                (MvPolynomial.uniqueAlgEquiv R (Fin 1)).symm.toAlgHom)
                  (Polynomial.C c * Polynomial.X ^ n))
              (evalSubst R M α (embedAdd R M (h u)))) := by
          rw [map_mul, map_mul, mul_apply_eq_comp]; congr 2; simp [L0, hx1]
        have ih' := congrArg ((Polynomial.X : R[X]) • ·) (ih u)
        rw [← hact_L0, LinearEquiv.apply_symm_apply] at ih'
        rw [hact_mul, ih', TensorProduct.map_tmul, TensorProduct.map_tmul, LinearMap.id_apply,
          LinearMap.id_apply, LinearMap.comp_apply, TensorProduct.smul_tmul', smul_eq_mul]
    | add _ _ h₁ h₂ => simp only [map_add, h₁, h₂]
  have hmain := congrArg (fun z ↦ (polyTensorEquivMvOne R M).symm (evalSubst R M α z))
    (hρ.leibniz a b m₀)
  rw [map_sub, map_sub, hright (ρ a) (hρ.sesqui.map_partial_right a),
    hleft (ρ b) (hρ.sesqui.map_partial_right b), hadd_eval (ρ.flip m₀)] at hmain
  have hf_eq : (cochainOneEquiv R A M (bkvDiffZero hρ.sesqui
      (CochainZero.mk R M m₀))).restrictScalars R = (evalNegPartial R M).comp (ρ.flip m₀) :=
    LinearMap.ext fun a₁ ↦ bkvDiffZero_mk hρ.sesqui m₀ a₁
  rw [hf_eq]
  exact sub_eq_zero.mpr hmain

/-- Degree-`0` square-zero identity `d₁ ∘ d₀ = 0` over any commutative ring `R`. -/
theorem bkvDiff_comp_bkvDiffZero {br : A →ₗ[R] A →ₗ[R] (R[X] ⊗[R] A)}
    {ρ : A →ₗ[R] M →ₗ[R] (R[X] ⊗[R] M)}
    (hbr : IsLieConformalBracket br) (hρ : IsLieConformalModule br ρ) (m : CochainZero R M) :
    bkvDiff hbr.sesqui hbr.skew hρ.sesqui 1 (bkvDiffZero hρ.sesqui m) = 0 := by
  obtain ⟨m₀, rfl⟩ := CochainZero.mk_surjective R M m
  ext x
  have hx : x = ![x 0, x 1] := funext fun i ↦ by fin_cases i <;> rfl
  rw [hx, Cochain.zero_apply]
  apply (polyTensorEquivMvOne R M).symm.injective
  rw [map_zero]
  rw [← (cochainOneEquiv R A M).symm_apply_apply
      (bkvDiffZero hρ.sesqui (CochainZero.mk R M m₀)),
    bkvDiff_one_apply hbr.sesqui hbr.skew hρ.sesqui]
  simp only [bkvDiffZero_mk]
  exact evalNegPartial_shifted_action hbr hρ (x 0) (x 1) m₀

end BKVExplicit
/-! ### 5. BKV cocycles, coboundaries, and cohomology modules -/

section CohomologyModules

variable (R : Type*) {A M : Type*} [CommRing R]
  [AddCommGroup A] [Module R A] [Module R[X] A] [IsScalarTower R R[X] A]
  [AddCommGroup M] [Module R M] [Module R[X] M] [IsScalarTower R R[X] M]

/-- The `R`-submodule of `k`-cocycles `Z^k(A, M) = ker(d_k)`. -/
noncomputable def bkvCocycle {br : A →ₗ[R] A →ₗ[R] (R[X] ⊗[R] A)}
    {ρ : A →ₗ[R] M →ₗ[R] (R[X] ⊗[R] M)}
    (hbr_ses : IsConformalSesquilinear br) (hbr_skew : IsConformalSkew br)
    (hρ_ses : IsConformalSesquilinear ρ) (k : ℕ) :
    Submodule R (Cochain R A M k) :=
  LinearMap.ker (bkvDiff hbr_ses hbr_skew hρ_ses k)

/-- Membership characterization for `LieConformal.bkvCocycle`. -/
@[simp] theorem mem_bkvCocycle_iff {br : A →ₗ[R] A →ₗ[R] (R[X] ⊗[R] A)}
    {ρ : A →ₗ[R] M →ₗ[R] (R[X] ⊗[R] M)}
    (hbr_ses : IsConformalSesquilinear br) (hbr_skew : IsConformalSkew br)
    (hρ_ses : IsConformalSesquilinear ρ) {k : ℕ} (f : Cochain R A M k) :
    f ∈ bkvCocycle R hbr_ses hbr_skew hρ_ses k ↔
      bkvDiff hbr_ses hbr_skew hρ_ses k f = 0 := Iff.rfl

/-- The `R`-submodule of `k`-coboundaries `B^k(A, M)`: `⊥` at `k = 0`, `range d₀` at `k = 1`,
and `range d_{k-1}` for `k ≥ 2`. -/
noncomputable def bkvCoboundary {br : A →ₗ[R] A →ₗ[R] (R[X] ⊗[R] A)}
    {ρ : A →ₗ[R] M →ₗ[R] (R[X] ⊗[R] M)}
    (hbr_ses : IsConformalSesquilinear br) (hbr_skew : IsConformalSkew br)
    (hρ_ses : IsConformalSesquilinear ρ) :
    (k : ℕ) → Submodule R (Cochain R A M k)
  | 0 => ⊥
  | 1 => LinearMap.range (bkvDiffZero hρ_ses)
  | k + 2 => LinearMap.range (bkvDiff hbr_ses hbr_skew hρ_ses (k + 1))

/-- Degree-`0` coboundaries are trivial (`B^0(A, M) = ⊥`). -/
@[simp] theorem bkvCoboundary_zero {br : A →ₗ[R] A →ₗ[R] (R[X] ⊗[R] A)}
    {ρ : A →ₗ[R] M →ₗ[R] (R[X] ⊗[R] M)}
    (hbr_ses : IsConformalSesquilinear br) (hbr_skew : IsConformalSkew br)
    (hρ_ses : IsConformalSesquilinear ρ) :
    bkvCoboundary R hbr_ses hbr_skew hρ_ses 0 = ⊥ := by unfold bkvCoboundary; rfl

/-- Degree-`1` coboundaries equal the range of `d₀`. -/
@[simp] theorem bkvCoboundary_one {br : A →ₗ[R] A →ₗ[R] (R[X] ⊗[R] A)}
    {ρ : A →ₗ[R] M →ₗ[R] (R[X] ⊗[R] M)}
    (hbr_ses : IsConformalSesquilinear br) (hbr_skew : IsConformalSkew br)
    (hρ_ses : IsConformalSesquilinear ρ) :
    bkvCoboundary R hbr_ses hbr_skew hρ_ses 1 = LinearMap.range (bkvDiffZero hρ_ses) := by
  unfold bkvCoboundary; rfl

/-- Positive-degree coboundaries (`k ≥ 2`) equal the range of `d_{k-1}`. -/
@[simp] theorem bkvCoboundary_succ_succ {br : A →ₗ[R] A →ₗ[R] (R[X] ⊗[R] A)}
    {ρ : A →ₗ[R] M →ₗ[R] (R[X] ⊗[R] M)}
    (hbr_ses : IsConformalSesquilinear br) (hbr_skew : IsConformalSkew br)
    (hρ_ses : IsConformalSesquilinear ρ) (k : ℕ) :
    bkvCoboundary R hbr_ses hbr_skew hρ_ses (k + 2) =
      LinearMap.range (bkvDiff hbr_ses hbr_skew hρ_ses (k + 1)) := by
  unfold bkvCoboundary; rfl

/-- Every BKV `k`-coboundary is a `k`-cocycle (`B^k(A, M) ≤ Z^k(A, M)`). -/
theorem bkvCoboundary_le_bkvCocycle {br : A →ₗ[R] A →ₗ[R] (R[X] ⊗[R] A)}
    {ρ : A →ₗ[R] M →ₗ[R] (R[X] ⊗[R] M)}
    (hbr : IsLieConformalBracket br) (hρ : IsLieConformalModule br ρ) (k : ℕ) :
    bkvCoboundary R hbr.sesqui hbr.skew hρ.sesqui k ≤
      bkvCocycle R hbr.sesqui hbr.skew hρ.sesqui k := by
  cases k with
  | zero => exact bot_le
  | succ k =>
    cases k with
    | zero => rintro _ ⟨m, rfl⟩; exact bkvDiff_comp_bkvDiffZero hbr hρ m
    | succ k => rintro _ ⟨f, rfl⟩; exact bkvDiff_comp_bkvDiff hbr hρ (k + 1) f

/-- Degree-`0` BKV cohomology `R`-module `H^0(A, M) = ker(d₀ : C^0(A, M) → C^1(A, M))`. -/
noncomputable abbrev bkvCohomologyZero {ρ : A →ₗ[R] M →ₗ[R] (R[X] ⊗[R] M)}
    (hρ_ses : IsConformalSesquilinear ρ) : Type _ :=
  LinearMap.ker (bkvDiffZero (A := A) hρ_ses)

/-- Positive-degree BKV cohomology `R`-module `H^k(A, M) = Z^k(A, M) / B^k(A, M)` (`k ≥ 1`). -/
noncomputable abbrev bkvCohomology {br : A →ₗ[R] A →ₗ[R] (R[X] ⊗[R] A)}
    {ρ : A →ₗ[R] M →ₗ[R] (R[X] ⊗[R] M)}
    (hbr : IsLieConformalBracket br) (hρ : IsLieConformalModule br ρ) (k : ℕ) : Type _ :=
  @HasQuotient.Quotient
    (↥(bkvCocycle R hbr.sesqui hbr.skew hρ.sesqui k))
    (Submodule R ↥(bkvCocycle R hbr.sesqui hbr.skew hρ.sesqui k))
    (@Submodule.hasQuotient R (↥(bkvCocycle R hbr.sesqui hbr.skew hρ.sesqui k))
      _ inferInstance inferInstance)
    ((bkvCoboundary R hbr.sesqui hbr.skew hρ.sesqui k).comap
      (bkvCocycle R hbr.sesqui hbr.skew hρ.sesqui k).subtype)

end CohomologyModules

/-! ### 6. Virasoro nontriviality witnesses -/

section Witnesses

/-- In the adjoint Virasoro complex, `d₀(1̄)(1) ≠ 0` over any nontrivial ring `R`. -/
theorem virasoroBkvDiffZero_one_ne_zero (R : Type*) [CommRing R] [Nontrivial R] :
    cochainOneEquiv R R[X] R[X]
      (bkvDiffZero (isLieConformalBracket_virasoroBracket R).sesqui
        (CochainZero.mk R R[X] (1 : R[X]))) 1 ≠ 0 := by
  rw [bkvDiffZero_mk, virasoroBracket_one_one, map_add, map_smul, evalNegPartial_tmul,
    evalNegPartial_tmul, Polynomial.aeval_one, one_apply_eq_self, Polynomial.aeval_X,
    LinearMap.neg_apply, LinearMap.restrictScalars_apply, partialOp_poly, mul_one,
    smul_neg]
  intro h
  have h1 := congrArg (fun p : R[X] ↦ p.coeff 1) h
  simp only [Polynomial.coeff_add, Polynomial.coeff_X_one, AddMonoidAlgebra.coeff_smul_apply,
    Polynomial.coeff_neg, smul_eq_mul, mul_one, Polynomial.coeff_zero] at h1
  have h2 : (-1 : R) = 0 := by
    calc (-1 : R) = 1 + -2 := by ring
    _ = 0 := h1
  exact one_ne_zero (neg_eq_zero.mp h2)

/-- Degree-`0` Virasoro `d₁ ∘ d₀ = 0` holds at `m = 1̄`. -/
theorem virasoroBkvDiffOne_bkvDiffZero_eq_zero (R : Type*) [CommRing R] :
    bkvDiff (isLieConformalBracket_virasoroBracket R).sesqui
      (isLieConformalBracket_virasoroBracket R).skew
      (isLieConformalBracket_virasoroBracket R).sesqui 1
      (bkvDiffZero (isLieConformalBracket_virasoroBracket R).sesqui
        (CochainZero.mk R R[X] (1 : R[X]))) = 0 :=
  bkvDiff_comp_bkvDiffZero (isLieConformalBracket_virasoroBracket R)
    (isLieConformalModule_virasoroAdjoint R) _

/-- With trivial Virasoro module `R[X]` replaced by `Module.AEval' 0`, `H^0(Vir, M_0)` is
nontrivial over any nontrivial ring `R`. -/
theorem virasoroBkvCohomologyZero_trivial_nontrivial (R : Type*) [CommRing R] [Nontrivial R] :
    Nontrivial (bkvCohomologyZero R (A := R[X])
      (show IsConformalSesquilinear
        (0 : R[X] →ₗ[R] Module.AEval' (0 : Module.End R R) →ₗ[R]
          (R[X] ⊗[R] Module.AEval' (0 : Module.End R R))) from
        (isConformalSesquilinear_iff _).mpr ⟨fun _ _ ↦ by simp, fun _ _ ↦ by simp⟩)) := by
  refine ⟨⟨⟨CochainZero.mk R _ (Module.AEval'.of (0 : Module.End R R) (1 : R)), ?_⟩, 0, ?_⟩⟩
  · apply (cochainOneEquiv R R[X] (Module.AEval' (0 : Module.End R R))).injective
    exact LinearMap.ext fun a ↦ by simp
  · intro h
    have heq := congrArg Subtype.val h
    rw [ZeroMemClass.coe_zero, CochainZero.mk_eq_zero_iff] at heq
    rcases heq with ⟨m, hm⟩
    rw [LinearMap.restrictScalars_apply, partialOp_aeval'_zero] at hm
    have h1 := congrArg (Module.AEval'.of (0 : Module.End R R)).symm hm
    simp at h1

end Witnesses

end LieConformal
