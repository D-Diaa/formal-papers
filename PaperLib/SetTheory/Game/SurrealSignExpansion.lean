module

public import PaperLib.SetTheory.Game.Birthday
public import PaperLib.SetTheory.Game.Dyadic
public import PaperLib.SetTheory.Game.Surreal

import Mathlib.Data.Fintype.Basic
import Mathlib.SetTheory.Ordinal.Arithmetic
import Mathlib.SetTheory.Ordinal.Exponential

/-!
# Gonshor Sign-Expansions, Conway Simplicity, and Ordinal Sign-Expansions

This module develops Gonshor's sign-expansion representation of surreal numbers `SetTheory.Surreal`,
connects sign-expansion length to minimal pre-game birthday and Conway's Simplicity Theorem,
and computes canonical sign-expansions of ordinals.

## Main declarations

- `SetTheory.Sign`, `SetTheory.SignSeq`, `SetTheory.SignSeq.at`, `SetTheory.SignSeq.prefix`,
  `SetTheory.SignSeq.instLinearOrder`, `SetTheory.SignSeq.PrefixLe`, `SetTheory.SignSeq.PrefixLT`,
  `SetTheory.SignSeq.wellFounded_prefixLT`: binary sign sequences of arbitrary ordinal length,
  lexicographic linear order (`some .minus < none < some .plus`), and well-founded prefix
  simplicity.
- `SetTheory.SignSeq.toPGame`, `SetTheory.SignSeq.birthday_toPGame`,
  `SetTheory.SignSeq.instIsNumericToPGame`, `SetTheory.SignSeq.toPGame_lt_of_lt`,
  `SetTheory.SignSeq.toSurreal`, `SetTheory.SignSeq.toSurrealOrderIso`: canonical pre-game
  realization, exact birthday equality, numericity, and Gonshor's order isomorphism
  `SignSeq.{u} ≃o SetTheory.Surreal.{u}`.
- `SetTheory.Surreal.birthday`, `SetTheory.SignSeq.birthday_toSurreal`,
  `SetTheory.Surreal.Fits`, `SetTheory.Surreal.simplicity_birthday_le`,
  `SetTheory.Surreal.exists_simplest_between`: minimal-representative surreal birthday and Conway's
  Simplicity Theorem on `SetTheory.Surreal`.
- `Ordinal.toSignSeq`, `Ordinal.toSurreal_toSignSeq`, `Ordinal.birthday_toSurreal`: canonical
  ordinal sign-expansions, relabelling equivalence with `Ordinal.toPGame`, and exact birthday.
-/

public section

open Order Set
open scoped Ordinal

universe u

namespace SetTheory

/-! ### 1. Gonshor Sign-Expansions (`Sign` and `SignSeq`) -/

/-- A binary sign (`minus` or `plus`) in Gonshor's sign-expansion of a surreal number. -/
inductive Sign : Type
  | minus
  | plus
  deriving DecidableEq, Inhabited

namespace Sign

instance instFintype : Fintype Sign where
  elems := {.minus, .plus}
  complete c := by cases c <;> simp

/-- Order-preserving Boolean encoding of `Sign` (`minus ↦ false`, `plus ↦ true`). -/
@[expose] def toBool : Sign → Bool
  | minus => false
  | plus => true

theorem toBool_injective : Function.Injective toBool := by
  rintro ⟨⟩ ⟨⟩ h <;> first | rfl | contradiction

instance instLinearOrder : LinearOrder Sign :=
  LinearOrder.lift' toBool toBool_injective

@[simp] theorem minus_lt_plus : Sign.minus < Sign.plus := by decide

/-- Opposite sign involution (`minus ↔ plus`). -/
@[expose] def neg : Sign → Sign
  | minus => plus
  | plus => minus

instance instNeg : Neg Sign := ⟨neg⟩

@[simp, grind =] theorem neg_minus : -(Sign.minus) = Sign.plus := rfl

@[simp, grind =] theorem neg_plus : -(Sign.plus) = Sign.minus := rfl

@[simp, grind =] theorem neg_neg (c : Sign) : -(-c) = c := by cases c <;> rfl

end Sign

/-- A Gonshor sign-expansion of ordinal length `len : Ordinal.{u}`. -/
@[ext]
structure SignSeq : Type (u + 1) where
  /-- Ordinal length of the sign-expansion. -/
  len : Ordinal.{u}
  /-- Entry function assigning `-` or `+` to each position `< len`. -/
  seq : len.ToType → Sign

namespace SignSeq

/-- Surreal birthday alias for the ordinal length `s.len` of a sign-expansion `s`. -/
abbrev birthday (s : SignSeq.{u}) : Ordinal.{u} := s.len

/-- Extensionality for `SignSeq` avoiding heterogeneous equality on `seq`. -/
theorem ext_of_toOrd {s t : SignSeq.{u}} (hlen : s.len = t.len)
    (hseq : ∀ (α : Ordinal.{u}) (hs : α < s.len) (ht : α < t.len),
      s.seq (Ordinal.ToType.mk ⟨α, hs⟩) = t.seq (Ordinal.ToType.mk ⟨α, ht⟩)) : s = t := by
  rcases s with ⟨l₁, f₁⟩; rcases t with ⟨l₂, f₂⟩
  dsimp at hlen; subst hlen; congr 1; funext i
  obtain ⟨⟨α, hα⟩, rfl⟩ := Ordinal.ToType.mk.surjective i
  exact hseq α hα hα

/-- Entry of `s` at ordinal coordinate `α`, returning `some (s.seq α)` for `α < s.len` and `none`
for `s.len ≤ α`. -/
noncomputable def «at» (s : SignSeq.{u}) (α : Ordinal.{u}) : Option Sign :=
  if h : α < s.len then some (s.seq (Ordinal.ToType.mk ⟨α, h⟩)) else none

@[simp, grind =]
theorem at_of_lt {s : SignSeq.{u}} {α : Ordinal.{u}} (h : α < s.len) :
    s.at α = some (s.seq (Ordinal.ToType.mk ⟨α, h⟩)) := by
  rw [«at»]; split_ifs; rfl

@[simp, grind =]
theorem at_of_le {s : SignSeq.{u}} {α : Ordinal.{u}} (h : s.len ≤ α) : s.at α = none := by
  rw [«at»]; split_ifs with hlt
  · exact absurd hlt h.not_gt
  · rfl

@[simp, grind =]
theorem at_eq_none_iff {s : SignSeq.{u}} {α : Ordinal.{u}} : s.at α = none ↔ s.len ≤ α := by
  by_cases h : α < s.len
  · simp [at_of_lt h, h.not_ge]
  · exact ⟨fun _ ↦ not_lt.mp h, fun hle ↦ at_of_le hle⟩

/-- Pointwise extensionality of sign-expansions via `SignSeq.at`. -/
theorem ext_iff_at {s t : SignSeq.{u}} : s = t ↔ ∀ α : Ordinal.{u}, s.at α = t.at α := by
  refine ⟨fun h _ ↦ h ▸ rfl, fun h ↦ ?_⟩
  have hlen : s.len = t.len := by
    refine le_antisymm (not_lt.mp fun hlt ↦ ?_) (not_lt.mp fun hlt ↦ ?_)
    · have h1 := h t.len; rw [at_of_lt hlt, at_of_le le_rfl] at h1; cases h1
    · have h1 := h s.len; rw [at_of_le le_rfl, at_of_lt hlt] at h1; cases h1
  refine ext_of_toOrd hlen fun α hs ht ↦ ?_
  have h1 := h α; rw [at_of_lt hs, at_of_lt ht] at h1; exact Option.some.inj h1

/-- Rank encoding for `Option Sign` ordered as `some .minus < none < some .plus`. -/
@[expose] def optRank : Option Sign → Fin 3
  | some .minus => 0
  | none => 1
  | some .plus => 2

private theorem optRank_injective : Function.Injective optRank := by
  rintro (_ | ⟨_ | _⟩) (_ | ⟨_ | _⟩) h <;> first | rfl | exact absurd h (by decide)

/-- Strict order on `Option Sign` ordered by `some .minus < none < some .plus`. -/
@[expose] def OptLt (a b : Option Sign) : Prop := (optRank a : ℕ) < (optRank b : ℕ)

theorem optLt_iff {a b : Option Sign} :
    OptLt a b ↔
      (a = some .minus ∧ b = none) ∨
      (a = none ∧ b = some .plus) ∨
      (a = some .minus ∧ b = some .plus) := by
  rcases a with _ | ⟨_ | _⟩ <;> rcases b with _ | ⟨_ | _⟩ <;>
    simp [OptLt, optRank]

@[simp] theorem optLt_minus_none : OptLt (some .minus) none := by
  simp [OptLt, optRank]

@[simp] theorem optLt_none_plus : OptLt none (some .plus) := by
  simp [OptLt, optRank]

@[simp] theorem optLt_minus_plus : OptLt (some .minus) (some .plus) := by
  simp [OptLt, optRank]

/-- Lexicographic strict comparison on `SignSeq.{u}`. -/
@[expose] def seqLt (s t : SignSeq.{u}) : Prop :=
  ∃ α : Ordinal.{u}, (∀ β < α, s.at β = t.at β) ∧ OptLt (s.at α) (t.at α)

private theorem seqLt_trans {s t u : SignSeq.{u}} (hst : seqLt s t) (htu : seqLt t u) :
    seqLt s u := by
  rcases hst with ⟨α, hpre₁, h₁⟩; rcases htu with ⟨γ, hpre₂, h₂⟩
  rcases lt_trichotomy α γ with hαγ | rfl | hγα
  · refine ⟨α, fun β hβ ↦ (hpre₁ β hβ).trans (hpre₂ β (hβ.trans hαγ)), ?_⟩
    change (optRank (s.at α) : ℕ) < (optRank (u.at α) : ℕ)
    rw [← hpre₂ α hαγ]; exact h₁
  · exact ⟨α, fun β hβ ↦ (hpre₁ β hβ).trans (hpre₂ β hβ), Nat.lt_trans h₁ h₂⟩
  · refine ⟨γ, fun β hβ ↦ (hpre₁ β (hβ.trans hγα)).trans (hpre₂ β hβ), ?_⟩
    change (optRank (s.at γ) : ℕ) < (optRank (u.at γ) : ℕ)
    rw [hpre₁ γ hγα]; exact h₂

private theorem seqLt_irrefl (s : SignSeq.{u}) : ¬ seqLt s s := by
  rintro ⟨α, _, hlt⟩
  exact Nat.lt_irrefl _ hlt

private theorem seq_trichotomy (s t : SignSeq.{u}) : s = t ∨ seqLt s t ∨ seqLt t s := by
  by_cases hst : s = t
  · exact Or.inl hst
  · refine Or.inr ?_
    let S : Set Ordinal.{u} := {α : Ordinal.{u} | s.at α ≠ t.at α}
    have hne : S.Nonempty := by
      by_contra hempty; rw [Set.not_nonempty_iff_eq_empty] at hempty
      exact hst (ext_iff_at.mpr fun α ↦ by
        by_contra hneq; have hmem : α ∈ S := hneq
        rw [hempty] at hmem; exact hmem)
    let α := WellFounded.min wellFounded_lt S hne
    have hmin : ∀ β < α, s.at β = t.at β := fun β hβ ↦ by
      by_contra hmem
      exact WellFounded.not_lt_min wellFounded_lt S (by exact hmem) hβ
    have hdiff : optRank (s.at α) ≠ optRank (t.at α) :=
      fun heq ↦ WellFounded.min_mem wellFounded_lt S hne (optRank_injective heq)
    rcases lt_trichotomy (optRank (s.at α) : ℕ) (optRank (t.at α) : ℕ) with hlt | heq | hgt
    · exact Or.inl ⟨α, hmin, hlt⟩
    · exact (hdiff (Fin.ext heq)).elim
    · exact Or.inr ⟨α, fun β hβ ↦ (hmin β hβ).symm, hgt⟩

/-- Gonshor's lexicographic linear order on `SignSeq.{u}` (`some .minus < none < some .plus`). -/
noncomputable instance instLinearOrder : LinearOrder SignSeq.{u} where
  le s t := s = t ∨ seqLt s t
  lt := seqLt
  le_refl _ := Or.inl rfl
  le_trans _ _ _ hst htu := by
    rcases hst with rfl | hst; · exact htu
    rcases htu with rfl | htu; · exact Or.inr hst
    exact Or.inr (seqLt_trans hst htu)
  lt_iff_le_not_ge s t := by
    refine ⟨fun hst ↦ ⟨Or.inr hst, ?_⟩, fun ⟨hle, hnot⟩ ↦ ?_⟩
    · rintro (heq | hts)
      · exact seqLt_irrefl s (heq ▸ hst)
      · exact seqLt_irrefl s (seqLt_trans hst hts)
    · rcases hle with rfl | hst; · exact (hnot (Or.inl rfl)).elim
      exact hst
  le_antisymm := by
    intro s t hst hts
    rcases hst with rfl | hst; · rfl
    rcases hts with rfl | hts; · rfl
    exact (seqLt_irrefl s (seqLt_trans hst hts)).elim
  le_total s t := by
    rcases seq_trichotomy s t with rfl | hst | hts
    · exact Or.inl (Or.inl rfl)
    · exact Or.inl (Or.inr hst)
    · exact Or.inr (Or.inr hts)
  toDecidableLE := Classical.decRel _

/-- Characterization of `<` on `SignSeq.{u}` via the first differing ordinal coordinate. -/
theorem lt_iff {s t : SignSeq.{u}} :
    s < t ↔ ∃ α : Ordinal.{u}, (∀ β < α, s.at β = t.at β) ∧ OptLt (s.at α) (t.at α) :=
  Iff.rfl

/-- Truncation of a sign-expansion `s` to initial segment length `min α s.len` (equal to `α`
whenever `α ≤ s.len`). -/
noncomputable def «prefix» (s : SignSeq.{u}) (α : Ordinal.{u}) : SignSeq.{u} where
  len := min α s.len
  seq i := s.seq (Ordinal.ToType.mk ⟨i.toOrd.1, i.toOrd.2.trans_le (min_le_right α s.len)⟩)

@[simp, grind =]
theorem len_prefix (s : SignSeq.{u}) (α : Ordinal.{u}) : (s.prefix α).len = min α s.len := by
  rw [«prefix»]

theorem len_prefix_of_le {s : SignSeq.{u}} {α : Ordinal.{u}} (h : α ≤ s.len) :
    (s.prefix α).len = α :=
  (len_prefix s α).trans (min_eq_left h)

@[simp, grind =]
theorem at_prefix (s : SignSeq.{u}) (α β : Ordinal.{u}) :
    (s.prefix α).at β = if β < α then s.at β else none := by
  split_ifs with hβα
  · by_cases hβs : β < s.len
    · have hmin : β < (s.prefix α).len := (len_prefix s α) ▸ lt_min hβα hβs
      rw [at_of_lt hmin, at_of_lt hβs]
      congr 1
      have hseq : (s.prefix α).seq (Ordinal.ToType.mk ⟨β, hmin⟩) =
          s.seq (Ordinal.ToType.mk ⟨β, hβs⟩) := by
        change s.seq (Ordinal.ToType.mk ⟨(Ordinal.ToType.mk ⟨β, hmin⟩).toOrd.1, _⟩) =
          s.seq (Ordinal.ToType.mk ⟨β, hβs⟩)
        congr 1
        exact Ordinal.ToType.mk.symm.injective (Subtype.ext (by simp))
      exact hseq
    · have hmin : (s.prefix α).len ≤ β :=
        (len_prefix s α) ▸ (min_le_right α s.len).trans (not_lt.mp hβs)
      rw [at_of_le hmin, at_of_le (not_lt.mp hβs)]
  · exact at_of_le ((len_prefix s α) ▸ (min_le_left α s.len).trans (not_lt.mp hβα))

@[simp, grind =]
theorem prefix_prefix (s : SignSeq.{u}) (α β : Ordinal.{u}) :
    (s.prefix α).prefix β = s.prefix (min α β) := by
  refine ext_iff_at.mpr fun γ ↦ ?_
  simp only [at_prefix]
  by_cases hγβ : γ < β <;> by_cases hγα : γ < α <;> simp [hγβ, hγα]

@[simp, grind =]
theorem prefix_self (s : SignSeq.{u}) : s.prefix s.len = s := by
  refine ext_iff_at.mpr fun β ↦ ?_
  rw [at_prefix]; split_ifs with h
  · rfl
  · exact (at_of_le (not_lt.mp h)).symm

theorem prefix_lt_of_eq_plus {s : SignSeq.{u}} {α : Ordinal.{u}} (h : α < s.len)
    (hp : s.seq (Ordinal.ToType.mk ⟨α, h⟩) = .plus) : s.prefix α < s := by
  refine lt_iff.mpr ⟨α, fun β hβ ↦ by rw [at_prefix, ite_eq_left_iff.mpr fun hn ↦ (hn hβ).elim], ?_⟩
  rw [at_prefix, ite_eq_right_iff.mpr fun hn ↦ (lt_irrefl α hn).elim, at_of_lt h, hp]; simp

theorem lt_prefix_of_eq_minus {s : SignSeq.{u}} {α : Ordinal.{u}} (h : α < s.len)
    (hm : s.seq (Ordinal.ToType.mk ⟨α, h⟩) = .minus) : s < s.prefix α := by
  refine lt_iff.mpr ⟨α, fun β hβ ↦ by rw [at_prefix, ite_eq_left_iff.mpr fun hn ↦ (hn hβ).elim], ?_⟩
  rw [at_prefix, ite_eq_right_iff.mpr fun hn ↦ (lt_irrefl α hn).elim, at_of_lt h, hm]; simp

/-- Prefix simplicity preorder on sign-expansions: `s.PrefixLe t` means `s` is an initial segment
of `t` (`t.prefix s.len = s`). -/
def PrefixLe (s t : SignSeq.{u}) : Prop :=
  t.prefix s.len = s

theorem prefixLe_iff {s t : SignSeq.{u}} :
    s.PrefixLe t ↔ s.len ≤ t.len ∧ ∀ α < s.len, s.at α = t.at α := by
  refine ⟨fun h ↦ ?_, fun ⟨hlen, hag⟩ ↦ ?_⟩
  · have hlen : s.len ≤ t.len := by
      have h1 := congrArg SignSeq.len h; rw [len_prefix] at h1; exact h1 ▸ min_le_right s.len t.len
    refine ⟨hlen, fun α hα ↦ ?_⟩
    have h1 : (t.prefix s.len).at α = s.at α := congrArg (fun u ↦ u.at α) h
    rw [at_prefix, ite_eq_left_iff.mpr (fun hn ↦ (hn hα).elim), eq_comm] at h1
    exact h1
  · refine ext_iff_at.mpr fun α ↦ ?_
    rw [at_prefix]; split_ifs with hα
    · exact (hag α hα).symm
    · exact (at_of_le (not_lt.mp hα)).symm

/-- Strict prefix simplicity order on sign-expansions: `s.PrefixLT t` means `s` is a proper initial
segment of `t`. -/
def PrefixLT (s t : SignSeq.{u}) : Prop :=
  s.PrefixLe t ∧ s.len < t.len

theorem prefixLT_iff_exists_prefix {s t : SignSeq.{u}} :
    s.PrefixLT t ↔ ∃ α < t.len, s = t.prefix α := by
  refine ⟨fun ⟨hle, hlt⟩ ↦ ⟨s.len, hlt, hle.symm⟩, ?_⟩
  rintro ⟨α, hα, rfl⟩
  exact ⟨by simp [PrefixLe, hα.le], by simp [hα]⟩

/-- Strict prefix simplicity `SignSeq.PrefixLT` is well-founded. -/
theorem wellFounded_prefixLT : WellFounded (PrefixLT : SignSeq.{u} → SignSeq.{u} → Prop) :=
  Subrelation.wf (fun h ↦ h.2) (InvImage.wf SignSeq.len wellFounded_lt)

/-! ### 2. Canonical Pre-Game Realization and Gonshor's Order Isomorphism -/

private noncomputable def toPGameStep (s : SignSeq.{u})
    (ih : ∀ y : SignSeq.{u}, InvImage (· < ·) SignSeq.len y s → PGame.{u}) : PGame.{u} :=
  PGame.mk
    {i : s.len.ToType // s.seq i = .plus}
    {j : s.len.ToType // s.seq j = .minus}
    (fun i ↦ ih (s.prefix i.1.toOrd.1) (by
      change (s.prefix i.1.toOrd.1).len < s.len
      rw [len_prefix_of_le i.1.toOrd.2.le]; exact i.1.toOrd.2))
    (fun j ↦ ih (s.prefix j.1.toOrd.1) (by
      change (s.prefix j.1.toOrd.1).len < s.len
      rw [len_prefix_of_le j.1.toOrd.2.le]; exact j.1.toOrd.2))

/-- Canonical numeric pre-game associated to a sign-expansion `s`. -/
noncomputable def toPGame (s : SignSeq.{u}) : PGame.{u} :=
  (InvImage.wf SignSeq.len wellFounded_lt).fix toPGameStep s

theorem toPGame_def (s : SignSeq.{u}) :
    s.toPGame =
      PGame.mk
        {i : s.len.ToType // s.seq i = .plus}
        {j : s.len.ToType // s.seq j = .minus}
        (fun i ↦ (s.prefix i.1.toOrd.1).toPGame)
        (fun j ↦ (s.prefix j.1.toOrd.1).toPGame) :=
  WellFounded.fix_eq (InvImage.wf SignSeq.len wellFounded_lt) toPGameStep s

@[simp, grind =]
theorem leftMoves_toPGame (s : SignSeq.{u}) :
    s.toPGame.LeftMoves = {i : s.len.ToType // s.seq i = .plus} := by
  rw [toPGame_def, PGame.leftMoves_mk]

@[simp, grind =]
theorem rightMoves_toPGame (s : SignSeq.{u}) :
    s.toPGame.RightMoves = {j : s.len.ToType // s.seq j = .minus} := by
  rw [toPGame_def, PGame.rightMoves_mk]

private theorem exists_prefix_of_moveLeft {s : SignSeq.{u}} (i : s.toPGame.LeftMoves) :
    ∃ (α : Ordinal.{u}) (h : α < s.len),
      s.seq (Ordinal.ToType.mk ⟨α, h⟩) = .plus ∧ s.toPGame.moveLeft i = (s.prefix α).toPGame := by
  let i' := Equiv.cast (leftMoves_toPGame s) i
  exact ⟨i'.1.toOrd.1, i'.1.toOrd.2, by simpa [Equiv.apply_symm_apply] using i'.2,
    PGame.moveLeft_of_eq_mk (toPGame_def s) (leftMoves_toPGame s) i⟩

private theorem exists_prefix_of_moveRight {s : SignSeq.{u}} (j : s.toPGame.RightMoves) :
    ∃ (α : Ordinal.{u}) (h : α < s.len),
      s.seq (Ordinal.ToType.mk ⟨α, h⟩) = .minus ∧ s.toPGame.moveRight j = (s.prefix α).toPGame := by
  let j' := Equiv.cast (rightMoves_toPGame s) j
  exact ⟨j'.1.toOrd.1, j'.1.toOrd.2, by simpa [Equiv.apply_symm_apply] using j'.2,
    PGame.moveRight_of_eq_mk (toPGame_def s) (rightMoves_toPGame s) j⟩

private theorem moveLeft_of_eq_plus {s : SignSeq.{u}} {α : Ordinal.{u}} (h : α < s.len)
    (hp : s.seq (Ordinal.ToType.mk ⟨α, h⟩) = .plus) :
    ∃ i : s.toPGame.LeftMoves, s.toPGame.moveLeft i = (s.prefix α).toPGame := by
  let i' : {k : s.len.ToType // s.seq k = .plus} := ⟨Ordinal.ToType.mk ⟨α, h⟩, hp⟩
  refine ⟨(Equiv.cast (leftMoves_toPGame s)).symm i', ?_⟩
  have h1 := PGame.moveLeft_of_eq_mk (toPGame_def s)
    (leftMoves_toPGame s) ((Equiv.cast (leftMoves_toPGame s)).symm i')
  rw [Equiv.apply_symm_apply] at h1
  simpa [i'] using h1

private theorem moveRight_of_eq_minus {s : SignSeq.{u}} {α : Ordinal.{u}} (h : α < s.len)
    (hm : s.seq (Ordinal.ToType.mk ⟨α, h⟩) = .minus) :
    ∃ j : s.toPGame.RightMoves, s.toPGame.moveRight j = (s.prefix α).toPGame := by
  let j' : {k : s.len.ToType // s.seq k = .minus} := ⟨Ordinal.ToType.mk ⟨α, h⟩, hm⟩
  refine ⟨(Equiv.cast (rightMoves_toPGame s)).symm j', ?_⟩
  have h1 := PGame.moveRight_of_eq_mk (toPGame_def s)
    (rightMoves_toPGame s) ((Equiv.cast (rightMoves_toPGame s)).symm j')
  rw [Equiv.apply_symm_apply] at h1
  simpa [j'] using h1

/-- The pre-game birthday of `s.toPGame` equals the ordinal length `s.len`. -/
@[simp, grind =]
theorem birthday_toPGame (s : SignSeq.{u}) : s.toPGame.birthday = s.len := by
  refine (InvImage.wf SignSeq.len wellFounded_lt).induction
    (C := fun s ↦ s.toPGame.birthday = s.len) s fun t ih ↦ le_antisymm ?_ ?_
  · refine PGame.birthday_le_iff.mpr ⟨fun i ↦ ?_, fun j ↦ ?_⟩
    · obtain ⟨α, hα, _, hi⟩ := exists_prefix_of_moveLeft i
      have hlt : InvImage (· < ·) SignSeq.len (t.prefix α) t := by
        change (t.prefix α).len < t.len
        rw [len_prefix_of_le hα.le]; exact hα
      rw [hi, ih (t.prefix α) hlt, len_prefix_of_le hα.le]
      exact hα
    · obtain ⟨β, hβ, _, hj⟩ := exists_prefix_of_moveRight j
      have hlt : InvImage (· < ·) SignSeq.len (t.prefix β) t := by
        change (t.prefix β).len < t.len
        rw [len_prefix_of_le hβ.le]; exact hβ
      rw [hj, ih (t.prefix β) hlt, len_prefix_of_le hβ.le]
      exact hβ
  · refine le_of_forall_lt fun α hα ↦ ?_
    cases hc : t.seq (Ordinal.ToType.mk ⟨α, hα⟩) with
    | plus =>
      obtain ⟨i, hi⟩ := moveLeft_of_eq_plus hα hc
      have hlt : InvImage (· < ·) SignSeq.len (t.prefix α) t := by
        change (t.prefix α).len < t.len
        rw [len_prefix_of_le hα.le]; exact hα
      refine PGame.lt_birthday_iff.mpr (Or.inl ⟨i, ?_⟩)
      rw [hi, ih (t.prefix α) hlt, len_prefix_of_le hα.le]
    | minus =>
      obtain ⟨j, hj⟩ := moveRight_of_eq_minus hα hc
      have hlt : InvImage (· < ·) SignSeq.len (t.prefix α) t := by
        change (t.prefix α).len < t.len
        rw [len_prefix_of_le hα.le]; exact hα
      refine PGame.lt_birthday_iff.mpr (Or.inr ⟨j, ?_⟩)
      rw [hj, ih (t.prefix α) hlt, len_prefix_of_le hα.le]

private theorem isNumeric_and_lt_of_len_le (o : Ordinal.{u}) :
    (∀ s : SignSeq.{u}, s.len ≤ o → PGame.IsNumeric s.toPGame) ∧
      (∀ s t : SignSeq.{u}, s.len ≤ o → t.len ≤ o → s < t → s.toPGame < t.toPGame) := by
  refine WellFoundedLT.induction
    (motive := fun o ↦ (∀ s : SignSeq.{u}, s.len ≤ o → PGame.IsNumeric s.toPGame) ∧
      (∀ s t : SignSeq.{u}, s.len ≤ o → t.len ≤ o → s < t → s.toPGame < t.toPGame)) o fun o ih ↦ ?_
  have hnum : ∀ s : SignSeq.{u}, s.len ≤ o → PGame.IsNumeric s.toPGame := by
    intro s hs
    rw [toPGame_def, PGame.isNumeric_mk_iff]
    refine ⟨fun i j ↦ ?_, fun i ↦ ?_, fun j ↦ ?_⟩
    · let α := i.1.toOrd.1; let β := j.1.toOrd.1
      have hαs : α < s.len := i.1.toOrd.2; have hβs : β < s.len := j.1.toOrd.2
      have hi' : s.seq (Ordinal.ToType.mk ⟨α, hαs⟩) = .plus := by
        have hmk : Ordinal.ToType.mk ⟨α, hαs⟩ = i.1 := by
          obtain ⟨⟨α₀, hα₀⟩, hEq⟩ := Ordinal.ToType.mk.surjective i.1
          have hαeq : α = α₀ := by
            change (i.1.toOrd).1 = α₀
            rw [← hEq]
            simp
          subst hαeq
          exact hEq
        exact hmk ▸ i.2
      have hj' : s.seq (Ordinal.ToType.mk ⟨β, hβs⟩) = .minus := by
        have hmk : Ordinal.ToType.mk ⟨β, hβs⟩ = j.1 := by
          obtain ⟨⟨β₀, hβ₀⟩, hEq⟩ := Ordinal.ToType.mk.surjective j.1
          have hβeq : β = β₀ := by
            change (j.1.toOrd).1 = β₀
            rw [← hEq]
            simp
          subst hβeq
          exact hEq
        exact hmk ▸ j.2
      have hlt_seq : s.prefix α < s.prefix β := by
        rcases lt_trichotomy α β with hαβ | heq | hβα
        · refine lt_iff.mpr ⟨α, fun γ hγ ↦ ?_, ?_⟩
          · rw [at_prefix, ite_eq_left_iff.mpr fun hn ↦ (hn hγ).elim,
              at_prefix, ite_eq_left_iff.mpr fun hn ↦ (hn (hγ.trans hαβ)).elim]
          · rw [at_prefix, ite_eq_right_iff.mpr fun hn ↦ (lt_irrefl α hn).elim,
              at_prefix, ite_eq_left_iff.mpr fun hn ↦ (hn hαβ).elim, at_of_lt hαs, hi']
            simp
        · exact False.elim (Sign.noConfusion (i.2.symm.trans
            ((Ordinal.ToType.mk.symm.injective (Subtype.ext heq)) ▸ j.2)))
        · refine lt_iff.mpr ⟨β, fun γ hγ ↦ ?_, ?_⟩
          · rw [at_prefix, ite_eq_left_iff.mpr fun hn ↦ (hn (hγ.trans hβα)).elim,
              at_prefix, ite_eq_left_iff.mpr fun hn ↦ (hn hγ).elim]
          · rw [at_prefix, ite_eq_left_iff.mpr fun hn ↦ (hn hβα).elim,
              at_prefix, ite_eq_right_iff.mpr fun hn ↦ (lt_irrefl β hn).elim, at_of_lt hβs, hj']
            simp
      exact (ih (max α β) (max_lt (hαs.trans_le hs) (hβs.trans_le hs))).2 (s.prefix α)
        (s.prefix β) ((len_prefix_of_le hαs.le).trans_le (le_max_left α β))
        ((len_prefix_of_le hβs.le).trans_le (le_max_right α β)) hlt_seq
    · exact (ih i.1.toOrd.1 (i.1.toOrd.2.trans_le hs)).1 (s.prefix i.1.toOrd.1)
        (len_prefix_of_le i.1.toOrd.2.le).le
    · exact (ih j.1.toOrd.1 (j.1.toOrd.2.trans_le hs)).1 (s.prefix j.1.toOrd.1)
        (len_prefix_of_le j.1.toOrd.2.le).le
  refine ⟨hnum, fun s t hs ht hst ↦ ?_⟩
  have _ : PGame.IsNumeric s.toPGame := hnum s hs
  have _ : PGame.IsNumeric t.toPGame := hnum t ht
  obtain ⟨α, hpre, hdiff⟩ := lt_iff.mp hst
  rcases optLt_iff.mp hdiff with ⟨hsα, htα⟩ | ⟨hsα, htα⟩ | ⟨hsα, htα⟩
  · have hαs : α < s.len := not_le.mp fun hle ↦ by rw [at_of_le hle] at hsα; cases hsα
    have hαt : t.len ≤ α := at_eq_none_iff.mp htα
    have ht_eq : t = s.prefix α := ext_iff_at.mpr fun β ↦ by
      rw [at_prefix]; split_ifs with hβα
      · exact (hpre β hβα).symm
      · exact at_of_le (hαt.trans (not_lt.mp hβα))
    obtain ⟨j, hj⟩ := moveRight_of_eq_minus hαs (Option.some.inj (at_of_lt hαs ▸ hsα))
    rw [ht_eq, ← hj]; exact PGame.IsNumeric.lt_moveRight s.toPGame j
  · have hαt : α < t.len := not_le.mp fun hle ↦ by rw [at_of_le hle] at htα; cases htα
    have hαs : s.len ≤ α := at_eq_none_iff.mp hsα
    have hs_eq : s = t.prefix α := ext_iff_at.mpr fun β ↦ by
      rw [at_prefix]; split_ifs with hβα
      · exact hpre β hβα
      · exact at_of_le (hαs.trans (not_lt.mp hβα))
    obtain ⟨i, hi⟩ := moveLeft_of_eq_plus hαt (Option.some.inj (at_of_lt hαt ▸ htα))
    rw [hs_eq, ← hi]; exact PGame.IsNumeric.moveLeft_lt t.toPGame i
  · have hαs : α < s.len := not_le.mp fun hle ↦ by rw [at_of_le hle] at hsα; cases hsα
    have hαt : α < t.len := not_le.mp fun hle ↦ by rw [at_of_le hle] at htα; cases htα
    have hpre_eq : s.prefix α = t.prefix α := ext_iff_at.mpr fun β ↦ by
      rw [at_prefix, at_prefix]
      split_ifs with hβα
      · exact hpre β hβα
      · rfl
    obtain ⟨j, hj⟩ := moveRight_of_eq_minus hαs (Option.some.inj (at_of_lt hαs ▸ hsα))
    obtain ⟨i, hi⟩ := moveLeft_of_eq_plus hαt (Option.some.inj (at_of_lt hαt ▸ htα))
    have h1 : s.toPGame < (s.prefix α).toPGame := hj ▸ PGame.IsNumeric.lt_moveRight s.toPGame j
    have h2 : (t.prefix α).toPGame < t.toPGame := hi ▸ PGame.IsNumeric.moveLeft_lt t.toPGame i
    rw [hpre_eq] at h1; exact h1.trans h2

/-- Every sign-expansion pre-game `s.toPGame` is numeric. -/
instance instIsNumericToPGame (s : SignSeq.{u}) : PGame.IsNumeric s.toPGame :=
  (isNumeric_and_lt_of_len_le s.len).1 s le_rfl

/-- Strict order preservation from `SignSeq.{u}` into `PGame.{u}`. -/
theorem toPGame_lt_of_lt {s t : SignSeq.{u}} (h : s < t) : s.toPGame < t.toPGame :=
  (isNumeric_and_lt_of_len_le (max s.len t.len)).2 s t (le_max_left _ _) (le_max_right _ _) h

/-- Canonical surreal evaluation `SignSeq.toSurreal` sending `s` to `Surreal.mk s.toPGame`. -/
noncomputable def toSurreal (s : SignSeq.{u}) : Surreal.{u} :=
  Surreal.mk s.toPGame

theorem toSurreal_def (s : SignSeq.{u}) : s.toSurreal = Surreal.mk s.toPGame := by rw [toSurreal]

/-- `SignSeq.toSurreal` is strictly monotone. -/
theorem strictMono_toSurreal : StrictMono (toSurreal : SignSeq.{u} → Surreal.{u}) :=
  fun _ _ h ↦ Surreal.mk_lt_mk.mpr (toPGame_lt_of_lt h)

private noncomputable def signSeqPrefixStep (x : Surreal.{u}) (α : Ordinal.{u})
    (ih : ∀ β < α, SignSeq.{u}) : SignSeq.{u} :=
  ⟨α, fun i ↦ if (ih i.toOrd.1 i.toOrd.2).toSurreal < x then Sign.plus else Sign.minus⟩

private noncomputable def signSeqPrefix (x : Surreal.{u}) : Ordinal.{u} → SignSeq.{u} :=
  WellFoundedLT.fix (signSeqPrefixStep x)

private theorem signSeqPrefix_eq (x : Surreal.{u}) (α : Ordinal.{u}) :
    signSeqPrefix x α =
      ⟨α, fun i ↦ if (signSeqPrefix x i.toOrd.1).toSurreal < x then Sign.plus else Sign.minus⟩ :=
  WellFoundedLT.fix_eq (signSeqPrefixStep x) α

@[simp]
private theorem len_signSeqPrefix (x : Surreal.{u}) (α : Ordinal.{u}) :
    (signSeqPrefix x α).len = α := by
  rw [signSeqPrefix_eq]

private theorem at_signSeqPrefix_lt (x : Surreal.{u}) {β α : Ordinal.{u}} (h : β < α) :
    (signSeqPrefix x α).at β =
      some (if (signSeqPrefix x β).toSurreal < x then Sign.plus else Sign.minus) := by
  have hlen : β < (signSeqPrefix x α).len := by rw [len_signSeqPrefix]; exact h
  rw [at_of_lt hlen]
  congr 1
  have hEq : signSeqPrefix x α =
      ⟨α, fun i ↦ if (signSeqPrefix x i.toOrd.1).toSurreal < x then Sign.plus else Sign.minus⟩ :=
    signSeqPrefix_eq x α
  have hcast : ∀ (s : SignSeq.{u}) (hs : s = signSeqPrefix x α) (hβs : β < s.len),
      s.seq (Ordinal.ToType.mk ⟨β, hβs⟩) =
        (signSeqPrefix x α).seq (Ordinal.ToType.mk ⟨β, hlen⟩) := by
    rintro s rfl hβs
    rfl
  rw [← hcast _ hEq.symm h]
  simp

private theorem prefix_signSeqPrefix (x : Surreal.{u}) {β α : Ordinal.{u}} (h : β ≤ α) :
    (signSeqPrefix x α).prefix β = signSeqPrefix x β := by
  refine ext_iff_at.mpr fun γ ↦ ?_
  rw [at_prefix]; split_ifs with hγβ
  · rw [at_signSeqPrefix_lt x (hγβ.trans_le h), at_signSeqPrefix_lt x hγβ]
  · rw [at_of_le (by rw [len_signSeqPrefix]; exact not_lt.mp hγβ)]

private theorem signSeqPrefix_lt_of_fits_left {x : Surreal.{u}} {b β : Ordinal.{u}}
    (hβb : β < b) (hlt : (signSeqPrefix x β).toSurreal < x)
    {w : PGame.{u}} [PGame.IsNumeric w] (hw : w.Fits (signSeqPrefix x b).toPGame) :
    (signSeqPrefix x β).toSurreal < Surreal.mk w := by
  have hβz : β < (signSeqPrefix x b).len := by simpa using hβb
  have hp : (signSeqPrefix x b).seq (Ordinal.ToType.mk ⟨β, hβz⟩) = .plus := by
    have h1 := at_signSeqPrefix_lt x hβb
    rw [ite_eq_left_iff.mpr fun h ↦ absurd hlt h, at_of_lt hβz] at h1
    exact Option.some.inj h1
  obtain ⟨i, hi⟩ := moveLeft_of_eq_plus hβz hp
  have h1 := hw.1 i
  rwa [hi, prefix_signSeqPrefix x hβb.le] at h1

private theorem lt_signSeqPrefix_of_fits_right {x : Surreal.{u}} {b β : Ordinal.{u}}
    (hβb : β < b) (hnlt : ¬ (signSeqPrefix x β).toSurreal < x)
    {w : PGame.{u}} [PGame.IsNumeric w] (hw : w.Fits (signSeqPrefix x b).toPGame) :
    Surreal.mk w < (signSeqPrefix x β).toSurreal := by
  have hβz : β < (signSeqPrefix x b).len := by simpa using hβb
  have hm : (signSeqPrefix x b).seq (Ordinal.ToType.mk ⟨β, hβz⟩) = .minus := by
    have h1 := at_signSeqPrefix_lt x hβb
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hnlt, at_of_lt hβz] at h1
    exact Option.some.inj h1
  obtain ⟨j, hj⟩ := moveRight_of_eq_minus hβz hm
  have h1 := hw.2 j
  rwa [hj, prefix_signSeqPrefix x hβb.le] at h1

private theorem exists_signSeqPrefix_eq_of_birthday_le (o : Ordinal.{u}) :
    ∀ (g : PGame.{u}) [PGame.IsNumeric g],
      g.birthday ≤ o →
        ∃ α ≤ g.birthday, (signSeqPrefix (Surreal.mk g) α).toSurreal = Surreal.mk g := by
  refine WellFoundedLT.induction
    (motive := fun o ↦ ∀ (g : PGame.{u}) [PGame.IsNumeric g],
      g.birthday ≤ o →
        ∃ α ≤ g.birthday, (signSeqPrefix (Surreal.mk g) α).toSurreal = Surreal.mk g)
    o fun o ih g hg hbo ↦ ?_
  set x : Surreal.{u} := Surreal.mk g
  by_contra hno; push Not at hno
  set z : SignSeq.{u} := signSeqPrefix x g.birthday
  have hfits : g.Fits z.toPGame := by
    refine PGame.fits_iff.mpr ⟨fun i ↦ ?_, fun j ↦ ?_⟩
    · obtain ⟨α, hα, hp, hi⟩ := exists_prefix_of_moveLeft i
      have hαb : α < g.birthday := by simpa [z] using hα
      have hzα : z.at α = some .plus := by rw [at_of_lt hα, hp]
      have hlt : (signSeqPrefix x α).toSurreal < x := by
        have h2 := Option.some.inj ((at_signSeqPrefix_lt x hαb).symm.trans hzα)
        by_contra hnot
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h hnot] at h2
        cases h2
      rw [hi, prefix_signSeqPrefix x hαb.le]; exact Surreal.mk_lt_mk.mp hlt
    · obtain ⟨β, hβ, hm, hj⟩ := exists_prefix_of_moveRight j
      have hβb : β < g.birthday := by simpa [z] using hβ
      have hzβ : z.at β = some .minus := by rw [at_of_lt hβ, hm]
      have hnot : ¬ (signSeqPrefix x β).toSurreal < x := by
        have h2 := Option.some.inj ((at_signSeqPrefix_lt x hβb).symm.trans hzβ)
        intro hlt; rw [ite_eq_left_iff.mpr fun h ↦ absurd hlt h] at h2; cases h2
      rw [hj, prefix_signSeqPrefix x hβb.le]
      exact Surreal.mk_lt_mk.mp (lt_of_le_of_ne (not_lt.mp hnot) (hno β hβb.le).symm)
  have hmin : ∀ (w : PGame.{u}) [PGame.IsNumeric w], w.Fits z.toPGame →
    g.birthday ≤ w.birthday := by
    intro w hw hwfits
    by_contra hwlt; rw [not_le] at hwlt
    obtain ⟨γ, hγw, hγeq⟩ := ih w.birthday (hwlt.trans_le hbo) w le_rfl
    have hagree : ∀ δ : Ordinal.{u}, δ ≤ γ →
        signSeqPrefix (Surreal.mk w) δ = signSeqPrefix x δ := by
      intro δ
      refine WellFoundedLT.induction
        (motive := fun δ ↦ δ ≤ γ → signSeqPrefix (Surreal.mk w) δ = signSeqPrefix x δ)
        δ fun δ ihδ hδγ ↦ ext_iff_at.mpr fun η ↦ ?_
      by_cases hηδ : η < δ
      · have hηb : η < g.birthday :=
          (hηδ.trans_le hδγ).trans (hγw.trans_lt hwlt)
        have hih : signSeqPrefix (Surreal.mk w) η = signSeqPrefix x η :=
          ihδ η hηδ (hηδ.le.trans hδγ)
        have hwη := at_signSeqPrefix_lt (Surreal.mk w) hηδ
        have hxη := at_signSeqPrefix_lt x hηδ
        rw [hwη, hxη, hih]
        by_cases hlt : (signSeqPrefix x η).toSurreal < x
        · have hltw := signSeqPrefix_lt_of_fits_left (w := w) hηb hlt hwfits
          rw [ite_eq_left_iff.mpr fun h ↦ absurd hlt h,
            ite_eq_left_iff.mpr fun h ↦ absurd hltw h]
        · have hgtw := lt_signSeqPrefix_of_fits_right (w := w) hηb hlt hwfits
          rw [ite_eq_right_iff.mpr fun h ↦ absurd h hlt,
            ite_eq_right_iff.mpr fun h ↦ absurd h hgtw.not_gt]
      · rw [at_of_le (by rw [len_signSeqPrefix]; exact not_lt.mp hηδ),
          at_of_le (by rw [len_signSeqPrefix]; exact not_lt.mp hηδ)]
    have hγx : (signSeqPrefix x γ).toSurreal = Surreal.mk w := by rw [← hagree γ le_rfl, hγeq]
    have hγb : γ < g.birthday := hγw.trans_lt hwlt
    by_cases hlt : (signSeqPrefix x γ).toSurreal < x
    · exact lt_irrefl (Surreal.mk w) (hγx ▸ signSeqPrefix_lt_of_fits_left (w := w) hγb hlt hwfits)
    · exact lt_irrefl (Surreal.mk w)
        (hγx ▸ lt_signSeqPrefix_of_fits_right (w := w) hγb hlt hwfits)
  exact hno g.birthday le_rfl
    (Surreal.mk_eq_mk.mpr (PGame.IsNumeric.equiv_of_fits_minimal_birthday hfits hmin).symm)

/-- Gonshor's sign-extraction surjectivity theorem: every surreal number is `s.toSurreal` for some
sign-expansion `s : SignSeq.{u}`. -/
theorem surjective_toSurreal : Function.Surjective (toSurreal : SignSeq.{u} → Surreal.{u}) := by
  intro x
  induction x using Surreal.ind with
  | h g =>
    obtain ⟨α, _, hα⟩ := exists_signSeqPrefix_eq_of_birthday_le g.birthday g le_rfl
    exact ⟨signSeqPrefix (Surreal.mk g) α, hα⟩

/-- **Gonshor's Order Isomorphism Theorem.** `SignSeq.{u}` under lexicographic order is
order-isomorphic to `SetTheory.Surreal.{u}`. -/
@[expose] noncomputable def toSurrealOrderIso : SignSeq.{u} ≃o Surreal.{u} where
  toEquiv := Equiv.ofBijective toSurreal ⟨strictMono_toSurreal.injective, surjective_toSurreal⟩
  map_rel_iff' := strictMono_toSurreal.le_iff_le

@[simp, grind =]
theorem toSurrealOrderIso_apply (s : SignSeq.{u}) : toSurrealOrderIso s = s.toSurreal := rfl

end SignSeq

/-! ### 3. Surreal Birthday and Conway's Simplicity Theorem on `Surreal` -/

namespace Surreal

/-- The ordinal birthday of a surreal number `x`, defined as the minimal `PGame.birthday` among
all numeric pre-game representatives of `x`. -/
noncomputable def birthday (x : Surreal.{u}) : Ordinal.{u} :=
  sInf {o : Ordinal.{u} | ∃ g : PGame.{u}, ∃ _ : PGame.IsNumeric g,
    Surreal.mk g = x ∧ g.birthday = o}

private theorem birthday_mk_le (g : PGame.{u}) [PGame.IsNumeric g] :
    (Surreal.mk g).birthday ≤ g.birthday :=
  csInf_le (OrderBot.bddBelow _) ⟨g, inferInstance, rfl, rfl⟩

private theorem exists_numeric_birthday_eq (x : Surreal.{u}) :
    ∃ g : PGame.{u}, ∃ _ : PGame.IsNumeric g, Surreal.mk g = x ∧ g.birthday = x.birthday := by
  have hne : {o : Ordinal.{u} | ∃ g : PGame.{u}, ∃ _ : PGame.IsNumeric g,
      Surreal.mk g = x ∧ g.birthday = o}.Nonempty := by
    induction x using Surreal.ind with
    | h g => exact ⟨g.birthday, g, inferInstance, rfl, rfl⟩
  exact csInf_mem hne

end Surreal

namespace SignSeq

/-- The surreal birthday of `s.toSurreal` equals the ordinal length `s.len`. -/
@[simp, grind =]
theorem birthday_toSurreal (s : SignSeq.{u}) : s.toSurreal.birthday = s.len := by
  refine le_antisymm ((Surreal.birthday_mk_le s.toPGame).trans_eq s.birthday_toPGame) ?_
  obtain ⟨g, _, hmk, hbday⟩ := Surreal.exists_numeric_birthday_eq s.toSurreal
  obtain ⟨α, hα, hseq⟩ := exists_signSeqPrefix_eq_of_birthday_le g.birthday g le_rfl
  rw [hmk] at hseq
  have heq : signSeqPrefix s.toSurreal α = s := strictMono_toSurreal.injective hseq
  rw [← hbday, ← heq, len_signSeqPrefix]
  exact hα

end SignSeq

namespace Surreal

@[simp, grind =]
theorem birthday_toSurrealOrderIso_symm (x : Surreal.{u}) :
    (SignSeq.toSurrealOrderIso.symm x).len = x.birthday := by
  rw [← SignSeq.birthday_toSurreal, ← SignSeq.toSurrealOrderIso_apply, OrderIso.apply_symm_apply]

/-- A surreal number `z` *fits* a pair of sets `(L, R)` of surreal numbers (`z.Fits L R`) if
`l < z` for every `l ∈ L` and `z < r` for every `r ∈ R`. -/
def Fits (z : Surreal.{u}) (L R : Set Surreal.{u}) : Prop :=
  (∀ l ∈ L, l < z) ∧ (∀ r ∈ R, z < r)

@[simp, grind =]
theorem fits_iff {z : Surreal.{u}} {L R : Set Surreal.{u}} :
    z.Fits L R ↔ (∀ l ∈ L, l < z) ∧ (∀ r ∈ R, z < r) :=
  Iff.rfl

private theorem exists_fits_birthday_lt_of_eq_birthday_lt {L R : Set Surreal.{u}}
    {z₁ z₂ : Surreal.{u}} (hz₁ : z₁.Fits L R) (hz₂ : z₂.Fits L R)
    (hb : z₁.birthday = z₂.birthday) (hlt : z₁ < z₂) :
    ∃ u : Surreal.{u}, u.Fits L R ∧ u.birthday < z₁.birthday := by
  obtain ⟨s₁, rfl⟩ := SignSeq.toSurrealOrderIso.surjective z₁
  obtain ⟨s₂, rfl⟩ := SignSeq.toSurrealOrderIso.surjective z₂
  have hlen : s₁.len = s₂.len := by simpa using hb
  obtain ⟨α, hpre, hdiff⟩ := SignSeq.lt_iff.mp (SignSeq.toSurrealOrderIso.lt_iff_lt.mp hlt)
  rcases SignSeq.optLt_iff.mp hdiff with ⟨hs₁α, hs₂α⟩ | ⟨hs₁α, hs₂α⟩ | ⟨hs₁α, hs₂α⟩
  · have h1 : α < s₁.len := not_le.mp fun hle ↦ by
      have hnone := SignSeq.at_of_le hle; rw [hnone] at hs₁α; cases hs₁α
    have h2 : s₂.len ≤ α := SignSeq.at_eq_none_iff.mp hs₂α
    exact absurd (hlen.symm ▸ h2) h1.not_ge
  · have h2 : α < s₂.len := not_le.mp fun hle ↦ by
      have hnone := SignSeq.at_of_le hle; rw [hnone] at hs₂α; cases hs₂α
    have h1 : s₁.len ≤ α := SignSeq.at_eq_none_iff.mp hs₁α
    exact absurd (hlen ▸ h1) h2.not_ge
  · have hα₁ : α < s₁.len := not_le.mp fun hle ↦ by
      have hnone := SignSeq.at_of_le hle; rw [hnone] at hs₁α; cases hs₁α
    have hα₂ : α < s₂.len := hlen ▸ hα₁
    have hm : s₁.seq (Ordinal.ToType.mk ⟨α, hα₁⟩) = .minus :=
      Option.some.inj (SignSeq.at_of_lt hα₁ ▸ hs₁α)
    have hp : s₂.seq (Ordinal.ToType.mk ⟨α, hα₂⟩) = .plus :=
      Option.some.inj (SignSeq.at_of_lt hα₂ ▸ hs₂α)
    have hpre_eq : s₁.prefix α = s₂.prefix α := SignSeq.ext_iff_at.mpr fun β ↦ by
      rw [SignSeq.at_prefix, SignSeq.at_prefix]
      split_ifs with hβα
      · exact hpre β hβα
      · rfl
    let u : Surreal.{u} := (s₁.prefix α).toSurreal
    have hzu₁ : SignSeq.toSurrealOrderIso s₁ < u :=
      SignSeq.strictMono_toSurreal (SignSeq.lt_prefix_of_eq_minus hα₁ hm)
    have hzu₂ : u < SignSeq.toSurrealOrderIso s₂ := by
      have hlt' := SignSeq.strictMono_toSurreal (SignSeq.prefix_lt_of_eq_plus hα₂ hp)
      rwa [← hpre_eq] at hlt'
    refine ⟨u, ⟨fun l hl ↦ (hz₁.1 l hl).trans hzu₁, fun r hr ↦ hzu₂.trans (hz₂.2 r hr)⟩, ?_⟩
    rw [SignSeq.toSurrealOrderIso_apply, SignSeq.birthday_toSurreal, SignSeq.birthday_toSurreal,
      SignSeq.len_prefix_of_le hα₁.le]
    exact hα₁

private theorem exists_fits_birthday_lt_of_eq_birthday {L R : Set Surreal.{u}}
    {z₁ z₂ : Surreal.{u}} (hz₁ : z₁.Fits L R) (hz₂ : z₂.Fits L R)
    (hb : z₁.birthday = z₂.birthday) (hne : z₁ ≠ z₂) :
    ∃ u : Surreal.{u}, u.Fits L R ∧ u.birthday < z₁.birthday := by
  rcases lt_trichotomy z₁ z₂ with hlt | rfl | hgt
  · exact exists_fits_birthday_lt_of_eq_birthday_lt hz₁ hz₂ hb hlt
  · exact (hne rfl).elim
  · simpa [hb] using exists_fits_birthday_lt_of_eq_birthday_lt hz₂ hz₁ hb.symm hgt

/-- **Conway's Simplicity Theorem on `Surreal` (uniqueness and minimal birthday).** If `z` fits
`(L, R)` and minimizes `Surreal.birthday` among all surreals fitting `(L, R)`, then `z` is unique
and `z.birthday ≤ w.birthday` for every `w` fitting `(L, R)`. -/
theorem simplicity_birthday_le {L R : Set Surreal.{u}} {z : Surreal.{u}}
    (hz : z.Fits L R) (hmin : ∀ w : Surreal.{u}, w.Fits L R → z.birthday ≤ w.birthday) :
    (∀ w : Surreal.{u}, w.Fits L R → z.birthday ≤ w.birthday) ∧
      ∀ w : Surreal.{u}, w.Fits L R → w.birthday ≤ z.birthday → w = z := by
  refine ⟨hmin, fun w hw hwle ↦ ?_⟩
  by_contra hne
  obtain ⟨u, hu, hub⟩ :=
    exists_fits_birthday_lt_of_eq_birthday hz hw (le_antisymm (hmin w hw) hwle) (Ne.symm hne)
  exact not_le_of_gt hub (hmin u hu)

/-- **Existence and uniqueness of the simplest surreal between `L` and `R`.** For any small sets
`L, R : Set Surreal.{u}` with `∀ l ∈ L, ∀ r ∈ R, l < r`, there exists a unique surreal `z` fitting
`(L, R)` of minimal ordinal birthday. -/
theorem exists_simplest_between {L R : Set Surreal.{u}} [Small.{u} L] [Small.{u} R]
    (hLR : ∀ l ∈ L, ∀ r ∈ R, l < r) :
    ∃! z : Surreal.{u}, z.Fits L R ∧ ∀ w : Surreal.{u}, w.Fits L R → z.birthday ≤ w.birthday := by
  let repL : Shrink.{u} L → {x : PGame.{u} // PGame.IsNumeric x} :=
    fun i ↦ Classical.choose (Quotient.exists_rep ((equivShrink L).symm i).1)
  let repR : Shrink.{u} R → {x : PGame.{u} // PGame.IsNumeric x} :=
    fun j ↦ Classical.choose (Quotient.exists_rep ((equivShrink R).symm j).1)
  have hrepL : ∀ i, @Surreal.mk (repL i).1 (repL i).2 = ((equivShrink L).symm i).1 :=
    fun i ↦ Classical.choose_spec (Quotient.exists_rep ((equivShrink L).symm i).1)
  have hrepR : ∀ j, @Surreal.mk (repR j).1 (repR j).2 = ((equivShrink R).symm j).1 :=
    fun j ↦ Classical.choose_spec (Quotient.exists_rep ((equivShrink R).symm j).1)
  let g : PGame.{u} :=
    PGame.mk (Shrink.{u} L) (Shrink.{u} R) (fun i ↦ (repL i).1) (fun j ↦ (repR j).1)
  have hg : PGame.IsNumeric g := by
    rw [PGame.isNumeric_mk_iff]
    refine ⟨fun i j ↦ ?_, fun i ↦ (repL i).2, fun j ↦ (repR j).2⟩
    have hi := (repL i).2; have hj := (repR j).2
    rw [← Surreal.mk_lt_mk (x := (repL i).1) (y := (repR j).1), hrepL i, hrepR j]
    exact hLR _ ((equivShrink L).symm i).2 _ ((equivShrink R).symm j).2
  have hwfits : (Surreal.mk g).Fits L R := by
    refine ⟨fun l hl ↦ ?_, fun r hr ↦ ?_⟩
    · let i : g.LeftMoves := (Equiv.cast (PGame.leftMoves_mk _ _ _ _)).symm (equivShrink L ⟨l, hl⟩)
      have hiNum : PGame.IsNumeric (g.moveLeft i) := PGame.IsNumeric.moveLeft g i
      have hl_eq : l = @Surreal.mk (g.moveLeft i) hiNum := by
        have hml : g.moveLeft i = (repL (equivShrink L ⟨l, hl⟩)).1 :=
          PGame.moveLeft_of_eq_mk rfl (PGame.leftMoves_mk _ _ _ _) i
        have hnum_eq : @Surreal.mk (g.moveLeft i) hiNum =
            @Surreal.mk (repL (equivShrink L ⟨l, hl⟩)).1 (repL (equivShrink L ⟨l, hl⟩)).2 :=
          (@Surreal.mk_eq_mk (g.moveLeft i) (repL (equivShrink L ⟨l, hl⟩)).1
            hiNum (repL (equivShrink L ⟨l, hl⟩)).2).mpr (by rw [hml])
        rw [hnum_eq, hrepL, Equiv.symm_apply_apply]
      have hlt : @Surreal.mk (g.moveLeft i) hiNum < Surreal.mk g :=
        (@Surreal.mk_lt_mk (g.moveLeft i) g hiNum hg).mpr (PGame.IsNumeric.moveLeft_lt g i)
      exact hl_eq ▸ hlt
    · let j : g.RightMoves :=
        (Equiv.cast (PGame.rightMoves_mk _ _ _ _)).symm (equivShrink R ⟨r, hr⟩)
      have hjNum : PGame.IsNumeric (g.moveRight j) := PGame.IsNumeric.moveRight g j
      have hr_eq : r = @Surreal.mk (g.moveRight j) hjNum := by
        have hmr : g.moveRight j = (repR (equivShrink R ⟨r, hr⟩)).1 :=
          PGame.moveRight_of_eq_mk rfl (PGame.rightMoves_mk _ _ _ _) j
        have hnum_eq : @Surreal.mk (g.moveRight j) hjNum =
            @Surreal.mk (repR (equivShrink R ⟨r, hr⟩)).1 (repR (equivShrink R ⟨r, hr⟩)).2 :=
          (@Surreal.mk_eq_mk (g.moveRight j) (repR (equivShrink R ⟨r, hr⟩)).1
            hjNum (repR (equivShrink R ⟨r, hr⟩)).2).mpr (by rw [hmr])
        rw [hnum_eq, hrepR, Equiv.symm_apply_apply]
      have hlt : Surreal.mk g < @Surreal.mk (g.moveRight j) hjNum :=
        (@Surreal.mk_lt_mk g (g.moveRight j) hg hjNum).mpr (PGame.IsNumeric.lt_moveRight g j)
      exact hr_eq ▸ hlt
  let S : Set Ordinal.{u} := {o | ∃ w : Surreal.{u}, w.Fits L R ∧ w.birthday = o}
  obtain ⟨z, hzfits, hzbday⟩ :=
    csInf_mem (⟨(Surreal.mk g).birthday, Surreal.mk g, hwfits, rfl⟩ : S.Nonempty)
  have hzmin : ∀ w : Surreal.{u}, w.Fits L R → z.birthday ≤ w.birthday :=
    fun w hw ↦ hzbday ▸ csInf_le (OrderBot.bddBelow S) ⟨w, hw, rfl⟩
  refine ⟨z, ⟨hzfits, hzmin⟩, fun w ⟨hwfits, hwmin⟩ ↦ ?_⟩
  exact (simplicity_birthday_le hzfits hzmin).2 w hwfits (hwmin z hzfits)

end Surreal

end SetTheory

/-! ### 4. Ordinal Sign-Expansions -/

namespace Ordinal

/-- Canonical Gonshor sign-expansion of an ordinal `o`, consisting of `o` consecutive `plus`
signs. -/
@[expose] def toSignSeq (o : Ordinal.{u}) : SetTheory.SignSeq.{u} :=
  ⟨o, fun _ ↦ SetTheory.Sign.plus⟩

@[simp, grind =]
theorem len_toSignSeq (o : Ordinal.{u}) : o.toSignSeq.len = o := rfl

@[simp, grind =]
theorem prefix_toSignSeq {a b : Ordinal.{u}} (h : a ≤ b) : b.toSignSeq.prefix a = a.toSignSeq := by
  refine SetTheory.SignSeq.ext_iff_at.mpr fun β ↦ ?_
  rw [SetTheory.SignSeq.at_prefix]; split_ifs with hβa
  · rw [SetTheory.SignSeq.at_of_lt (show β < b.toSignSeq.len from hβa.trans_le h),
      SetTheory.SignSeq.at_of_lt (show β < a.toSignSeq.len from hβa)]
    rfl
  · rw [SetTheory.SignSeq.at_of_le (show a.toSignSeq.len ≤ β from not_lt.mp hβa)]

/-- Structural relabelling identifying `o.toSignSeq.toPGame` with Conway's `o.toPGame`. -/
noncomputable def toSignSeqPGameRelabelling (o : Ordinal.{u}) :
    SetTheory.PGame.Relabelling o.toSignSeq.toPGame o.toPGame :=
  WellFoundedLT.fix
    (motive := fun x : Ordinal.{u} ↦
      SetTheory.PGame.Relabelling (toSignSeq x).toPGame x.toPGame)
    (fun (x : Ordinal.{u})
      (ih : ∀ y < x, SetTheory.PGame.Relabelling (toSignSeq y).toPGame y.toPGame) ↦
      let L1 : (toSignSeq x).toPGame.LeftMoves ≃ {i : (toSignSeq x).len.ToType //
          (toSignSeq x).seq i = SetTheory.Sign.plus} :=
        Equiv.cast (SetTheory.SignSeq.leftMoves_toPGame (toSignSeq x))
      let L2 : {i : (toSignSeq x).len.ToType // (toSignSeq x).seq i = SetTheory.Sign.plus} ≃
          (toSignSeq x).len.ToType :=
        Equiv.subtypeUnivEquiv fun _ ↦ rfl
      let L3 : (toSignSeq x).len.ToType ≃ Set.Iio x :=
        Ordinal.ToType.mk.symm.toEquiv
      let L4 : Set.Iio x ≃ x.toPGame.LeftMoves :=
        (toLeftMovesToPGame x).symm
      let L : (toSignSeq x).toPGame.LeftMoves ≃ x.toPGame.LeftMoves :=
        L1.trans (L2.trans (L3.trans L4))
      let _ : IsEmpty (toSignSeq x).toPGame.RightMoves :=
        ⟨fun j ↦ SetTheory.Sign.noConfusion
          (Equiv.cast (SetTheory.SignSeq.rightMoves_toPGame (toSignSeq x)) j).2⟩
      let R : (toSignSeq x).toPGame.RightMoves ≃ x.toPGame.RightMoves :=
        @Equiv.equivOfIsEmpty _ _ inferInstance (instIsEmptyRightMovesToPGame x)
      SetTheory.PGame.Relabelling.mk L R
        (fun i ↦ by
          let i' := Equiv.cast (SetTheory.SignSeq.leftMoves_toPGame (toSignSeq x)) i
          have hml : (toSignSeq x).toPGame.moveLeft i =
              ((toSignSeq x).prefix i'.1.toOrd.1).toPGame :=
            SetTheory.PGame.moveLeft_of_eq_mk (SetTheory.SignSeq.toPGame_def (toSignSeq x))
              (SetTheory.SignSeq.leftMoves_toPGame (toSignSeq x)) i
          have hL : L i = (toLeftMovesToPGame x).symm (Ordinal.ToType.mk.symm i'.1) := rfl
          have hmr : x.toPGame.moveLeft (L i) = i'.1.toOrd.1.toPGame := by
            rw [hL]
            exact toPGame_moveLeft (Ordinal.ToType.mk.symm i'.1)
          have hpre : (toSignSeq x).prefix i'.1.toOrd.1 = toSignSeq i'.1.toOrd.1 :=
            prefix_toSignSeq i'.1.toOrd.2.le
          rw [hml, hmr, hpre]
          exact ih i'.1.toOrd.1 i'.1.toOrd.2)
        (fun j ↦ False.elim (SetTheory.Sign.noConfusion
          (Equiv.cast (SetTheory.SignSeq.rightMoves_toPGame (toSignSeq x)) (R.symm j)).2))) o

/-- Evaluation of `o.toSignSeq` in `SetTheory.Surreal.{u}` coincides with `Ordinal.toSurreal o`. -/
@[simp, grind =]
theorem toSurreal_toSignSeq (o : Ordinal.{u}) : o.toSignSeq.toSurreal = o.toSurreal :=
  SetTheory.Surreal.mk_eq_mk.mpr (toSignSeqPGameRelabelling o).equiv

/-- The surreal birthday of `Ordinal.toSurreal o` is `o`. -/
@[simp, grind =]
theorem birthday_toSurreal (o : Ordinal.{u}) : o.toSurreal.birthday = o := by
  rw [← toSurreal_toSignSeq, SetTheory.SignSeq.birthday_toSurreal, len_toSignSeq]

end Ordinal
