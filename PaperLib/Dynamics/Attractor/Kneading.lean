module

public import PaperLib.Dynamics.IntervalMap.MonotoneBranch
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Basic

import Mathlib.Data.Finset.Card
import Mathlib.Data.Nat.Find
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Milnor--Thurston Kneading Symbolic Dynamics

Reusable symbolic dynamics of unimodal maps on $\mathbb{R}$ in the Milnor--Thurston kneading
formalism:

1. **Alphabet, shift, and kneading order**: `Symbol` ($L < C < R$), `Seq`, `shift`, `countR`,
   `wordCountR`, `kneadingLt`, `kneadingLe`, total-order and prefix-parity laws.
2. **Itineraries and shift maximality**: `address`, `itinerary`, `kneadingInvariant`,
   `IsShiftMaximal`, `kneadingLe_itinerary_of_le`, `isShiftMaximal_kneadingInvariant`.
3. **Saddle-node Misiurewicz sequences and border sharpness**: `periodicSeq`, `tailConstSeq`,
   `constRSeq`, `saddleNodeTailSymbol`, `repeatList`, `misiurewiczSeq`, `HasNoDominatingBorder`,
   prefix agreement, strict order chain, `isShiftMaximal_misiurewiczSeq_iff`, and counterexamples.
4. **Concrete witnesses**: `Dynamics.tentMap` at $c = 1/2$, $L R^\infty$, $W = R L^{m - 1}$, and
   $W = R L$.
-/

@[expose] public section

namespace Dynamics.Kneading

/-! ### 1. Symbol Alphabet, Shift, and Kneading Order -/

/-- The three-symbol kneading alphabet $\{L, C, R\}$ for unimodal maps. -/
inductive Symbol | L | C | R deriving DecidableEq, Repr

namespace Symbol

/-- `Symbol` is finite with elements $\{L, C, R\}$. -/
instance instFintype : Fintype Symbol := ⟨{.L, .C, .R}, fun x ↦ by cases x <;> decide⟩

/-- Numerical rank of a kneading symbol ($L \mapsto 0$, $C \mapsto 1$, $R \mapsto 2$). -/
def rank : Symbol → ℕ | .L => 0 | .C => 1 | .R => 2

@[simp, grind =] lemma rank_L : rank .L = 0 := rfl

@[simp, grind =] lemma rank_C : rank .C = 1 := rfl

@[simp, grind =] lemma rank_R : rank .R = 2 := rfl

lemma rank_injective : Function.Injective rank := fun a b h ↦ by
  cases a <;> cases b <;> first | rfl | exact absurd h (by decide)

/-- The canonical linear order $L < C < R$ on `Symbol`. -/
instance instLinearOrder : LinearOrder Symbol where
  le a b := a.rank ≤ b.rank
  lt a b := a.rank < b.rank
  le_refl a := le_refl a.rank
  le_trans _ _ _ := le_trans
  lt_iff_le_not_ge a b := lt_iff_le_not_ge (a := a.rank) (b := b.rank)
  le_antisymm _ _ h₁ h₂ := rank_injective (le_antisymm h₁ h₂)
  le_total a b := le_total a.rank b.rank
  toDecidableLE a b := inferInstanceAs (Decidable (a.rank ≤ b.rank))
  toDecidableEq := inferInstance
  toDecidableLT a b := inferInstanceAs (Decidable (a.rank < b.rank))
  min a b := if a.rank ≤ b.rank then a else b
  max a b := if a.rank ≤ b.rank then b else a
  compare a b := compare a.rank b.rank

@[simp] lemma L_lt_C : Symbol.L < Symbol.C := by decide

@[simp] lemma C_lt_R : Symbol.C < Symbol.R := by decide

@[simp] lemma L_lt_R : Symbol.L < Symbol.R := by decide

@[simp] lemma L_le (s : Symbol) : Symbol.L ≤ s := by cases s <;> decide

@[simp] lemma le_R (s : Symbol) : s ≤ Symbol.R := by cases s <;> decide

end Symbol

private lemma eq_R_of_ne_L_ne_C {a : Symbol} (hL : a ≠ Symbol.L) (hC : a ≠ Symbol.C) :
    a = Symbol.R := by cases a <;> simp_all

private lemma sym_cmp_of_ne_C {a b : Symbol} (ha : a ≠ Symbol.C) (hab : a ≠ b) :
    (Symbol.C < b → a < b) ∧ (b < Symbol.C → b < a) := by
  cases a <;> cases b <;> simp_all

/-- Infinite kneading sequences over `Symbol`. -/
abbrev Seq := ℕ → Symbol

/-- The left shift map $\sigma : \Sigma^{\mathbb{N}} \to \Sigma^{\mathbb{N}}$. -/
def shift (s : Seq) : Seq := fun n ↦ s (n + 1)

lemma shift_def (s : Seq) : shift s = fun n ↦ s (n + 1) := rfl

@[simp, grind =] lemma shift_apply (s : Seq) (n : ℕ) : shift s n = s (n + 1) := rfl

/-- The $k$-fold iterate of `shift` evaluates at index $n$ by shifting by $k$. -/
@[simp, grind =] theorem shift_iterate (s : Seq) (k n : ℕ) : (shift^[k]) s n = s (n + k) := by
  induction k generalizing s with
  | zero => simp
  | succ k ih => rw [Function.iterate_succ_apply, ih, shift_apply, Nat.add_assoc]

/-- The prefix $R$-count $\#_R(s, n) = |\{i < n \mid s_i = R\}|$ of a sequence $s$. -/
def countR (s : Seq) (n : ℕ) : ℕ := ((Finset.range n).filter (fun i ↦ s i = Symbol.R)).card

lemma countR_def (s : Seq) (n : ℕ) :
    countR s n = ((Finset.range n).filter (fun i ↦ s i = Symbol.R)).card := rfl

@[simp] lemma countR_zero (s : Seq) : countR s 0 = 0 := by simp [countR]

lemma countR_succ (s : Seq) (n : ℕ) :
    countR s (n + 1) = countR s n + if s n = Symbol.R then 1 else 0 := by
  simp only [countR, Finset.range_add_one, Finset.filter_insert]
  split_ifs with h
  · rw [Finset.card_insert_of_notMem]; simp
  · rfl

lemma countR_congr {s t : Seq} {n : ℕ} (h : ∀ i < n, s i = t i) : countR s n = countR t n := by
  simp only [countR]; congr 1; ext i; simp only [Finset.mem_filter, Finset.mem_range]
  exact and_congr_right fun hi ↦ by rw [h i hi]

lemma countR_add (s : Seq) (m n : ℕ) :
    countR s (m + n) = countR s m + countR ((shift^[m]) s) n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [← Nat.add_assoc, countR_succ, ih, countR_succ, shift_iterate, Nat.add_comm n m,
      Nat.add_assoc]

/-- The $R$-count $\#_R(w)$ of a finite word $w \in \Sigma^*$. -/
def wordCountR (w : List Symbol) : ℕ := w.count Symbol.R

lemma wordCountR_def (w : List Symbol) : wordCountR w = w.count Symbol.R := rfl

@[simp] lemma wordCountR_nil : wordCountR [] = 0 := rfl

@[simp] lemma wordCountR_cons (a : Symbol) (w : List Symbol) :
    wordCountR (a :: w) = wordCountR w + if a = Symbol.R then 1 else 0 := by
  cases a <;> simp [wordCountR]

@[simp] lemma wordCountR_append (u v : List Symbol) :
    wordCountR (u ++ v) = wordCountR u + wordCountR v := by simp [wordCountR, List.count_append]

lemma countR_eq_wordCountR {s : Seq} {w : List Symbol}
    (h : ∀ i (hi : i < w.length), s i = w[i]) : countR s w.length = wordCountR w := by
  induction w generalizing s with
  | nil => simp
  | cons a w ih =>
    rw [List.length_cons, Nat.add_comm w.length 1, countR_add, countR_succ, countR_zero,
      Nat.zero_add, h 0 (by simp), List.getElem_cons_zero, Function.iterate_one,
      ih fun i hi ↦ by simpa [shift_apply] using h (i + 1) (Nat.succ_lt_succ hi),
      wordCountR_cons, Nat.add_comm]

/-- The strict Milnor--Thurston kneading order $s \prec t$ on `Seq`. -/
def kneadingLt (s t : Seq) : Prop :=
  ∃ n : ℕ, (∀ i < n, s i = t i) ∧
    ((Even (countR s n) ∧ s n < t n) ∨ (Odd (countR s n) ∧ t n < s n))

lemma kneadingLt_def (s t : Seq) : kneadingLt s t ↔ ∃ n : ℕ, (∀ i < n, s i = t i) ∧
    ((Even (countR s n) ∧ s n < t n) ∨ (Odd (countR s n) ∧ t n < s n)) := Iff.rfl

/-- The nonstrict Milnor--Thurston kneading order $s \preceq t$ on `Seq`. -/
def kneadingLe (s t : Seq) : Prop := s = t ∨ kneadingLt s t

lemma kneadingLe_def (s t : Seq) : kneadingLe s t ↔ s = t ∨ kneadingLt s t := Iff.rfl

lemma kneadingLt_of_even_prefix {s t : Seq} {n : ℕ}
    (hpre : ∀ i < n, s i = t i) (heven : Even (countR s n)) (hlt : s n < t n) : kneadingLt s t :=
  ⟨n, hpre, Or.inl ⟨heven, hlt⟩⟩

lemma kneadingLt_of_odd_prefix {s t : Seq} {n : ℕ}
    (hpre : ∀ i < n, s i = t i) (hodd : Odd (countR s n)) (hlt : t n < s n) : kneadingLt s t :=
  ⟨n, hpre, Or.inr ⟨hodd, hlt⟩⟩

/-- Under an even common prefix $R$-count, symbols order as $L \prec C \prec R$. -/
theorem kneadingLt_L_C_R_of_even_prefix {s u t : Seq} {n : ℕ}
    (hsu : ∀ i < n, s i = u i) (hut : ∀ i < n, u i = t i) (heven : Even (countR s n))
    (hs : s n = Symbol.L) (hu : u n = Symbol.C) (ht : t n = Symbol.R) :
    kneadingLt s u ∧ kneadingLt u t ∧ kneadingLt s t :=
  ⟨kneadingLt_of_even_prefix hsu heven (by rw [hs, hu]; exact Symbol.L_lt_C),
   kneadingLt_of_even_prefix hut (countR_congr hsu ▸ heven) (by rw [hu, ht]; exact Symbol.C_lt_R),
   kneadingLt_of_even_prefix (fun i hi ↦ (hsu i hi).trans (hut i hi)) heven
     (by rw [hs, ht]; exact Symbol.L_lt_R)⟩

/-- Under an odd common prefix $R$-count, symbols order in reverse as $R \prec C \prec L$. -/
theorem kneadingLt_R_C_L_of_odd_prefix {s u t : Seq} {n : ℕ}
    (hsu : ∀ i < n, s i = u i) (hut : ∀ i < n, u i = t i) (hodd : Odd (countR s n))
    (hs : s n = Symbol.R) (hu : u n = Symbol.C) (ht : t n = Symbol.L) :
    kneadingLt s u ∧ kneadingLt u t ∧ kneadingLt s t :=
  ⟨kneadingLt_of_odd_prefix hsu hodd (by rw [hs, hu]; exact Symbol.C_lt_R),
   kneadingLt_of_odd_prefix hut (countR_congr hsu ▸ hodd) (by rw [hu, ht]; exact Symbol.L_lt_C),
   kneadingLt_of_odd_prefix (fun i hi ↦ (hsu i hi).trans (hut i hi)) hodd
     (by rw [hs, ht]; exact Symbol.L_lt_R)⟩

/-- `kneadingLt` is irreflexive. -/
theorem kneadingLt_irrefl (s : Seq) : ¬ kneadingLt s s := by
  rintro ⟨_, _, ⟨_, h⟩ | ⟨_, h⟩⟩ <;> exact lt_irrefl _ h

private lemma ne_at_of_cmp {s t : Seq} {n : ℕ}
    (h : (Even (countR s n) ∧ s n < t n) ∨ (Odd (countR s n) ∧ t n < s n)) : s n ≠ t n :=
  h.elim (fun h ↦ h.2.ne) (fun h ↦ h.2.ne')

/-- `kneadingLt` is asymmetric. -/
theorem kneadingLt_asymm {s t : Seq} (h : kneadingLt s t) : ¬ kneadingLt t s := by
  rintro ⟨m, hmpre, hm⟩; rcases h with ⟨n, hnpre, hn⟩
  have hmn : m = n := (lt_trichotomy m n).elim (fun h ↦ absurd (hnpre m h).symm (ne_at_of_cmp hm))
    (·.elim id fun h ↦ absurd (hmpre n h).symm (ne_at_of_cmp hn))
  subst hmn; rw [countR_congr hnpre] at hn; simp only [Nat.even_iff, Nat.odd_iff] at hn hm
  rcases hn with ⟨_, hlt⟩ | ⟨_, hlt⟩ <;> rcases hm with ⟨_, hlt'⟩ | ⟨_, hlt'⟩ <;>
    first | exact lt_asymm hlt hlt' | omega

/-- `kneadingLt` is transitive. -/
theorem kneadingLt_trans {s t u : Seq} (h₁ : kneadingLt s t) (h₂ : kneadingLt t u) :
    kneadingLt s u := by
  rcases h₁ with ⟨n₁, hpre₁, hcmp₁⟩; rcases h₂ with ⟨n₂, hpre₂, hcmp₂⟩
  rcases lt_trichotomy n₁ n₂ with hlt | rfl | hgt
  · exact ⟨n₁, fun i hi ↦ (hpre₁ i hi).trans (hpre₂ i (hi.trans hlt)),
      by rwa [← hpre₂ n₁ hlt]⟩
  · refine ⟨n₁, fun i hi ↦ (hpre₁ i hi).trans (hpre₂ i hi), ?_⟩
    rw [countR_congr hpre₁] at hcmp₁ ⊢
    simp only [Nat.even_iff, Nat.odd_iff] at hcmp₁ hcmp₂ ⊢
    rcases hcmp₁ with ⟨he, hst⟩ | ⟨ho, hts⟩ <;>
      rcases hcmp₂ with ⟨_, htu⟩ | ⟨_, hut⟩ <;>
      first | exact Or.inl ⟨he, hst.trans htu⟩ | exact Or.inr ⟨ho, hut.trans hts⟩ | omega
  · refine ⟨n₂, fun i hi ↦ (hpre₁ i (hi.trans hgt)).trans (hpre₂ i hi), ?_⟩
    rwa [countR_congr fun i hi ↦ hpre₁ i (hi.trans hgt), hpre₁ n₂ hgt]

/-- `kneadingLt` is trichotomous on `Seq`. -/
theorem kneadingLt_trichotomous (s t : Seq) : kneadingLt s t ∨ s = t ∨ kneadingLt t s := by
  classical
  by_cases h : s = t
  · exact Or.inr (Or.inl h)
  · have hex : ∃ n, s n ≠ t n := by by_contra hall; push Not at hall; exact h (funext hall)
    let n := Nat.find hex; have hne := Nat.find_spec hex
    have hpre : ∀ i < n, s i = t i := fun i hi ↦ by by_contra h'; exact Nat.find_min hex hi h'
    have hcnt := countR_congr hpre
    rcases Nat.even_or_odd (countR s n) with he | ho <;> rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact Or.inl (kneadingLt_of_even_prefix hpre he hlt)
    · exact Or.inr (Or.inr (kneadingLt_of_even_prefix (fun i hi ↦ (hpre i hi).symm)
        (hcnt ▸ he) hgt))
    · exact Or.inr (Or.inr (kneadingLt_of_odd_prefix (fun i hi ↦ (hpre i hi).symm)
        (hcnt ▸ ho) hlt))
    · exact Or.inl (kneadingLt_of_odd_prefix hpre ho hgt)

/-- `kneadingLe` is reflexive. -/
theorem kneadingLe_refl (s : Seq) : kneadingLe s s := Or.inl rfl

/-- `kneadingLe` is antisymmetric. -/
theorem kneadingLe_antisymm {s t : Seq} (h₁ : kneadingLe s t) (h₂ : kneadingLe t s) : s = t :=
  h₁.elim id fun h₁ ↦ h₂.elim Eq.symm fun h₂ ↦ absurd h₂ (kneadingLt_asymm h₁)

/-- `kneadingLe` is transitive. -/
theorem kneadingLe_trans {s t u : Seq} (h₁ : kneadingLe s t) (h₂ : kneadingLe t u) :
    kneadingLe s u :=
  h₁.elim (fun h ↦ h ▸ h₂) fun h₁ ↦
    h₂.elim (fun h ↦ Or.inr (h ▸ h₁)) fun h₂ ↦ Or.inr (kneadingLt_trans h₁ h₂)

/-- `kneadingLe` is total on `Seq`. -/
theorem kneadingLe_total (s t : Seq) : kneadingLe s t ∨ kneadingLe t s :=
  (kneadingLt_trichotomous s t).elim (Or.inl ∘ Or.inr)
    (·.elim (Or.inl ∘ Or.inl) (Or.inr ∘ Or.inr))

lemma kneadingLt_of_kneadingLt_of_kneadingLe {s t u : Seq}
    (h₁ : kneadingLt s t) (h₂ : kneadingLe t u) : kneadingLt s u :=
  h₂.elim (fun h ↦ h ▸ h₁) (kneadingLt_trans h₁)

lemma not_kneadingLe_of_kneadingLt {s t : Seq} (h : kneadingLt t s) : ¬ kneadingLe s t :=
  fun hle ↦ hle.elim (fun heq ↦ kneadingLt_irrefl _ (heq ▸ h)) (kneadingLt_asymm h)

private lemma kneadingLt_shift_mp {s t : Seq} {m : ℕ} (hpre : ∀ i < m, s i = t i)
    (h : kneadingLt s t) : ∃ k, (∀ i < k, (shift^[m]) s i = (shift^[m]) t i) ∧
      ((Even (countR s m + countR ((shift^[m]) s) k) ∧ (shift^[m]) s k < (shift^[m]) t k) ∨
       (Odd (countR s m + countR ((shift^[m]) s) k) ∧ (shift^[m]) t k < (shift^[m]) s k)) := by
  rcases h with ⟨n, hnpre, hcmp⟩
  have hmn : m ≤ n := by by_contra h; exact ne_at_of_cmp hcmp (hpre n (Nat.lt_of_not_ge h))
  refine ⟨n - m, fun i hi ↦ by simpa [shift_iterate] using hnpre (i + m) (by omega), ?_⟩
  have hcnt := countR_add s m (n - m); rw [Nat.add_sub_of_le hmn] at hcnt
  simpa [shift_iterate, Nat.sub_add_cancel hmn, hcnt] using hcmp

private lemma kneadingLt_shift_mpr {s t : Seq} {m k : ℕ} (hpre : ∀ i < m, s i = t i)
    (hkpre : ∀ i < k, (shift^[m]) s i = (shift^[m]) t i)
    (hcmp : (Even (countR s m + countR ((shift^[m]) s) k) ∧ (shift^[m]) s k < (shift^[m]) t k) ∨
      (Odd (countR s m + countR ((shift^[m]) s) k) ∧ (shift^[m]) t k < (shift^[m]) s k)) :
    kneadingLt s t := by
  refine ⟨m + k, fun i hi ↦ if him : i < m then hpre i him else by
    simpa [shift_iterate, Nat.sub_add_cancel (Nat.le_of_not_lt him)] using
      hkpre (i - m) (by omega), ?_⟩
  simpa [countR_add, shift_iterate, Nat.add_comm k m] using hcmp

lemma kneadingLt_iff_shift_of_even_prefix {s t : Seq} {m : ℕ}
    (hpre : ∀ i < m, s i = t i) (heven : Even (countR s m)) :
    kneadingLt s t ↔ kneadingLt ((shift^[m]) s) ((shift^[m]) t) := by
  rw [Nat.even_iff] at heven; constructor
  · intro h; rcases kneadingLt_shift_mp hpre h with ⟨k, hk, hc⟩
    simp only [Nat.even_iff, Nat.odd_iff] at hc
    exact ⟨k, hk, hc.imp (fun ⟨_, h⟩ ↦ ⟨Nat.even_iff.mpr (by omega), h⟩)
      (fun ⟨_, h⟩ ↦ ⟨Nat.odd_iff.mpr (by omega), h⟩)⟩
  · rintro ⟨k, hk, hc⟩; simp only [Nat.even_iff, Nat.odd_iff] at hc
    exact kneadingLt_shift_mpr hpre hk
      (hc.imp (fun ⟨_, h⟩ ↦ ⟨Nat.even_iff.mpr (by omega), h⟩)
        (fun ⟨_, h⟩ ↦ ⟨Nat.odd_iff.mpr (by omega), h⟩))

lemma kneadingLt_iff_shift_of_odd_prefix {s t : Seq} {m : ℕ}
    (hpre : ∀ i < m, s i = t i) (hodd : Odd (countR s m)) :
    kneadingLt s t ↔ kneadingLt ((shift^[m]) t) ((shift^[m]) s) := by
  rw [Nat.odd_iff] at hodd; constructor
  · intro h; rcases kneadingLt_shift_mp hpre h with ⟨k, hk, hc⟩
    rw [countR_congr hk] at hc; simp only [Nat.even_iff, Nat.odd_iff] at hc
    exact ⟨k, fun i hi ↦ (hk i hi).symm,
      hc.elim (fun ⟨_, h⟩ ↦ Or.inr ⟨Nat.odd_iff.mpr (by omega), h⟩)
        (fun ⟨_, h⟩ ↦ Or.inl ⟨Nat.even_iff.mpr (by omega), h⟩)⟩
  · rintro ⟨k, hk, hc⟩
    have hk' : ∀ i < k, (shift^[m]) s i = (shift^[m]) t i := fun i hi ↦ (hk i hi).symm
    rw [countR_congr hk] at hc; simp only [Nat.even_iff, Nat.odd_iff] at hc
    exact kneadingLt_shift_mpr hpre hk'
      (hc.elim (fun ⟨_, h⟩ ↦ Or.inr ⟨Nat.odd_iff.mpr (by omega), h⟩)
        (fun ⟨_, h⟩ ↦ Or.inl ⟨Nat.even_iff.mpr (by omega), h⟩))

lemma kneadingLe_iff_shift_of_odd_prefix {s t : Seq} {m : ℕ}
    (hpre : ∀ i < m, s i = t i) (hodd : Odd (countR s m)) :
    kneadingLe s t ↔ kneadingLe ((shift^[m]) t) ((shift^[m]) s) := by
  have heq : s = t ↔ (shift^[m]) t = (shift^[m]) s :=
    ⟨fun h ↦ h ▸ rfl, fun h ↦ funext fun i ↦ if hi : i < m then hpre i hi else by
      simpa [shift_iterate, Nat.sub_add_cancel (Nat.le_of_not_lt hi)] using
        (congr_fun h (i - m)).symm⟩
  simp only [kneadingLe_def, heq, kneadingLt_iff_shift_of_odd_prefix hpre hodd]

/-! ### 2. Itinerary, Kneading Invariant, and Shift Maximality -/

/-- The address $A_c(x) \in \{L, C, R\}$ of $x \in \mathbb{R}$ relative to turning point $c$. -/
noncomputable def address (c x : ℝ) : Symbol :=
  if x < c then Symbol.L else if x = c then Symbol.C else Symbol.R

lemma address_def (c x : ℝ) :
    address c x = if x < c then Symbol.L else if x = c then Symbol.C else Symbol.R := rfl

lemma address_of_lt {c x : ℝ} (h : x < c) : address c x = Symbol.L := by simp [address, h]

@[simp] lemma address_self (c : ℝ) : address c c = Symbol.C := by simp [address]

lemma address_of_gt {c x : ℝ} (h : c < x) : address c x = Symbol.R := by
  simp [address, not_lt_of_gt h, ne_of_gt h]

lemma address_eq_L_iff {c x : ℝ} : address c x = Symbol.L ↔ x < c := by
  unfold address; split_ifs with h₁ h₂ <;> simp [h₁]

lemma address_eq_C_iff {c x : ℝ} : address c x = Symbol.C ↔ x = c := by
  unfold address; split_ifs with h₁ h₂ <;> simp [*, ne_of_lt]

lemma address_eq_R_iff {c x : ℝ} : address c x = Symbol.R ↔ c < x := by
  unfold address; split_ifs with h₁ h₂
  · exact iff_of_false (by decide) (not_lt_of_gt h₁)
  · exact iff_of_false (by decide) (h₂ ▸ lt_irrefl c)
  · exact iff_of_true rfl (lt_of_le_of_ne (not_lt.mp h₁) (Ne.symm h₂))

/-- The address map $x \mapsto A_c(x)$ is monotonically nondecreasing. -/
theorem monotone_address (c : ℝ) : Monotone (address c) := fun x y hxy ↦ by
  rcases lt_trichotomy x c with hx | rfl | hx
  · rw [address_of_lt hx]; exact Symbol.L_le _
  · rcases lt_or_eq_of_le hxy with hy | rfl
    · rw [address_self, address_of_gt hy]; decide
    · exact le_rfl
  · rw [address_of_gt (hx.trans_le hxy)]; exact Symbol.le_R _

/-- The itinerary $I_f(x) = (A_c(f^n(x)))_{n \ge 0}$ of $x \in \mathbb{R}$ under $(f, c)$. -/
noncomputable def itinerary (f : ℝ → ℝ) (c x : ℝ) : Seq := fun n ↦ address c ((f^[n]) x)

lemma itinerary_def (f : ℝ → ℝ) (c x : ℝ) :
    itinerary f c x = fun n ↦ address c ((f^[n]) x) := rfl

@[simp, grind =] lemma itinerary_apply (f : ℝ → ℝ) (c x : ℝ) (n : ℕ) :
    itinerary f c x n = address c ((f^[n]) x) := rfl

@[simp] lemma shift_iterate_itinerary (f : ℝ → ℝ) (c x : ℝ) (k : ℕ) :
    (shift^[k]) (itinerary f c x) = itinerary f c ((f^[k]) x) := by
  funext n; simp [shift_iterate, itinerary_apply, Function.iterate_add_apply]

/-- The kneading invariant $K(f, c) = I_f(f(c))$ of $(f, c)$. -/
noncomputable def kneadingInvariant (f : ℝ → ℝ) (c : ℝ) : Seq := itinerary f c (f c)

lemma kneadingInvariant_def (f : ℝ → ℝ) (c : ℝ) :
    kneadingInvariant f c = itinerary f c (f c) := rfl

@[simp, grind =] lemma kneadingInvariant_apply (f : ℝ → ℝ) (c : ℝ) (n : ℕ) :
    kneadingInvariant f c n = address c ((f^[n + 1]) c) := by
  simp [kneadingInvariant, itinerary_apply, Function.iterate_succ_apply]

@[simp] lemma shift_iterate_kneadingInvariant (f : ℝ → ℝ) (c : ℝ) (k : ℕ) :
    (shift^[k]) (kneadingInvariant f c) = itinerary f c ((f^[k + 1]) c) := by
  simp [kneadingInvariant, shift_iterate_itinerary, Function.iterate_succ_apply]

/-- A sequence $K \in \Sigma^{\mathbb{N}}$ is shift-maximal if $\sigma^k(K) \preceq K$ for all
$k \ge 1$. -/
def IsShiftMaximal (K : Seq) : Prop := ∀ k : ℕ, 1 ≤ k → kneadingLe ((shift^[k]) K) K

lemma isShiftMaximal_def (K : Seq) :
    IsShiftMaximal K ↔ ∀ k : ℕ, 1 ≤ k → kneadingLe ((shift^[k]) K) K := Iff.rfl

/-- **Monotonicity of unimodal itineraries**: if $f$ is strictly increasing on $(-\infty, c]$ and
strictly decreasing on $[c, \infty)$, then $x \le y \implies I_f(x) \preceq I_f(y)$. -/
theorem kneadingLe_itinerary_of_le {f : ℝ → ℝ} {c x y : ℝ}
    (hL : StrictMonoOn f (Set.Iic c)) (hR : StrictAntiOn f (Set.Ici c)) (hxy : x ≤ y) :
    kneadingLe (itinerary f c x) (itinerary f c y) := by
  classical
  by_cases heq : itinerary f c x = itinerary f c y
  · exact Or.inl heq
  · have hlt_xy : x < y := lt_of_le_of_ne hxy fun h ↦ heq (h ▸ rfl)
    have hex : ∃ i, itinerary f c x i ≠ itinerary f c y i := by
      by_contra hall; push Not at hall; exact heq (funext hall)
    have hne := Nat.find_spec hex
    have hpre : ∀ i < Nat.find hex, itinerary f c x i = itinerary f c y i := fun i hi ↦ by
      by_contra h'; exact Nat.find_min hex hi h'
    generalize Nat.find hex = n at hne hpre
    have hind : ∀ k ≤ n, (Even (countR (itinerary f c x) k) → (f^[k]) x < (f^[k]) y) ∧
        (Odd (countR (itinerary f c x) k) → (f^[k]) y < (f^[k]) x) := by
      intro k hk; induction k with
      | zero =>
        exact ⟨fun _ ↦ hlt_xy, fun ho ↦ by
          rw [countR_zero] at ho; exact absurd ho (by decide)⟩
      | succ k ih =>
        have hkn := Nat.lt_of_succ_le hk
        obtain ⟨ihE, ihO⟩ := ih hkn.le
        have hs_eq := hpre k hkn
        cases hsk : itinerary f c x k with
        | C =>
          have hfn : (f^[n]) x = (f^[n]) y := by
            rw [← Nat.sub_add_cancel hkn.le, Function.iterate_add_apply,
              Function.iterate_add_apply, address_eq_C_iff.mp hsk,
              address_eq_C_iff.mp (hs_eq.symm.trans hsk)]
          exact absurd (by simp [itinerary_apply, hfn]) hne
        | L =>
          rw [countR_succ, hsk, Function.iterate_succ_apply', Function.iterate_succ_apply']
          simp only [reduceCtorEq, ↓reduceIte, Nat.add_zero]
          exact ⟨fun he ↦ hL (address_eq_L_iff.mp hsk).le
              (address_eq_L_iff.mp (hs_eq.symm.trans hsk)).le (ihE he),
            fun ho ↦ hL (address_eq_L_iff.mp (hs_eq.symm.trans hsk)).le
              (address_eq_L_iff.mp hsk).le (ihO ho)⟩
        | R =>
          rw [countR_succ, hsk, Function.iterate_succ_apply', Function.iterate_succ_apply']
          simp only [↓reduceIte]
          exact ⟨fun he ↦ hR (address_eq_R_iff.mp (hs_eq.symm.trans hsk)).le
              (address_eq_R_iff.mp hsk).le
              (ihO (by rw [Nat.even_iff] at he; rw [Nat.odd_iff]; omega)),
            fun ho ↦ hR (address_eq_R_iff.mp hsk).le
              (address_eq_R_iff.mp (hs_eq.symm.trans hsk)).le
              (ihE (by rw [Nat.odd_iff] at ho; rw [Nat.even_iff]; omega))⟩
    obtain ⟨hnE, hnO⟩ := hind n le_rfl
    exact (Nat.even_or_odd (countR (itinerary f c x) n)).elim
      (fun he ↦ Or.inr (kneadingLt_of_even_prefix hpre he
        (lt_of_le_of_ne (monotone_address c (hnE he).le) hne)))
      (fun ho ↦ Or.inr (kneadingLt_of_odd_prefix hpre ho
        (lt_of_le_of_ne (monotone_address c (hnO ho).le) hne.symm)))

/-- **Shift maximality of the kneading invariant** for any unimodal map strictly increasing on
$(-\infty, c]$ and strictly decreasing on $[c, \infty)$. -/
theorem isShiftMaximal_kneadingInvariant {f : ℝ → ℝ} {c : ℝ}
    (hL : StrictMonoOn f (Set.Iic c)) (hR : StrictAntiOn f (Set.Ici c)) :
    IsShiftMaximal (kneadingInvariant f c) := fun k _ ↦ by
  rw [shift_iterate_kneadingInvariant, kneadingInvariant_def, Function.iterate_succ_apply']
  exact kneadingLe_itinerary_of_le hL hR ((lt_trichotomy ((f^[k]) c) c).elim
    (fun h ↦ (hL h.le le_rfl h).le)
    (·.elim (fun h ↦ by rw [h]) fun h ↦ (hR le_rfl h.le h).le))

/-! ### 3. Saddle-Node Pre-Bifurcation Misiurewicz Sequences and Border Sharpness -/

/-- Positive length of `W ++ [a]`. -/
lemma length_append_singleton_pos (W : List Symbol) (a : Symbol) : 0 < (W ++ [a]).length := by simp

/-- The periodic sequence $w^\infty$ generated by a nonempty word $w \in \Sigma^+$. -/
def periodicSeq (w : List Symbol) (hw : 0 < w.length) : Seq :=
  fun n ↦ w[n % w.length]'(Nat.mod_lt n hw)

lemma periodicSeq_def (w : List Symbol) (hw : 0 < w.length) :
    periodicSeq w hw = fun n ↦ w[n % w.length]'(Nat.mod_lt n hw) := rfl

@[simp, grind =] lemma periodicSeq_apply (w : List Symbol) (hw : 0 < w.length) (n : ℕ) :
    periodicSeq w hw n = w[n % w.length]'(Nat.mod_lt n hw) := rfl

lemma periodicSeq_apply_of_lt {w : List Symbol} {hw : 0 < w.length} {n : ℕ} (hn : n < w.length) :
    periodicSeq w hw n = w[n] := by simp [periodicSeq_apply, Nat.mod_eq_of_lt hn]

lemma periodicSeq_append_left {W : List Symbol} (a : Symbol) {i : ℕ} (hi : i < W.length) :
    periodicSeq (W ++ [a]) (length_append_singleton_pos W a) i = W[i] := by
  rw [periodicSeq_apply_of_lt (by simp; omega), List.getElem_append_left hi]

lemma periodicSeq_append_self (W : List Symbol) (a : Symbol) :
    periodicSeq (W ++ [a]) (length_append_singleton_pos W a) W.length = a := by
  rw [periodicSeq_apply_of_lt (by simp), List.getElem_append_right le_rfl]; simp

lemma shift_iterate_periodicSeq_mul (w : List Symbol) (hw : 0 < w.length) (q : ℕ) :
    (shift^[q * w.length]) (periodicSeq w hw) = periodicSeq w hw := by
  funext n; simp [shift_iterate, periodicSeq_apply, Nat.add_mul_mod_self_right]

/-- The eventually constant sequence $u a^\infty$ with finite prefix $u$ and constant tail $a$. -/
def tailConstSeq (u : List Symbol) (a : Symbol) : Seq :=
  fun n ↦ if h : n < u.length then u[n] else a

lemma tailConstSeq_def (u : List Symbol) (a : Symbol) :
    tailConstSeq u a = fun n ↦ if h : n < u.length then u[n] else a := rfl

@[simp] lemma tailConstSeq_apply_of_lt {u : List Symbol} {a : Symbol} {n : ℕ}
    (hn : n < u.length) : tailConstSeq u a n = u[n] := by simp [tailConstSeq, hn]

@[simp] lemma tailConstSeq_apply_of_le {u : List Symbol} {a : Symbol} {n : ℕ}
    (hn : u.length ≤ n) : tailConstSeq u a n = a := by simp [tailConstSeq, not_lt_of_ge hn]

/-- The constant all-$R$ sequence $R^\infty$. -/
def constRSeq : Seq := fun _ ↦ Symbol.R

lemma constRSeq_def : constRSeq = fun _ ↦ Symbol.R := rfl

@[simp, grind =] lemma constRSeq_apply (n : ℕ) : constRSeq n = Symbol.R := rfl

@[simp] lemma shift_iterate_constRSeq (k : ℕ) : (shift^[k]) constRSeq = constRSeq := by
  funext n; simp [shift_iterate]

private lemma kneadingLt_constRSeq_of_first_L {u : Seq} {t : ℕ}
    (hR : ∀ i < t, u i = Symbol.R) (hL : u t = Symbol.L) :
    (Even t → kneadingLt u constRSeq) ∧ (Odd t → kneadingLt constRSeq u) := by
  have hcntR : countR constRSeq t = t := by simp [countR]
  have hcntu : countR u t = t := (countR_congr hR).trans hcntR
  exact ⟨fun he ↦ kneadingLt_of_even_prefix hR (by rw [hcntu]; exact he)
      (by rw [hL, constRSeq_apply]; exact Symbol.L_lt_R),
    fun ho ↦ kneadingLt_of_odd_prefix (fun i hi ↦ (hR i hi).symm) (by rw [hcntR]; exact ho)
      (by rw [hL, constRSeq_apply]; exact Symbol.L_lt_R)⟩

/-- The even-parity closing symbol $E \in \{L, R\}$ for a finite word $W$. -/
def saddleNodeTailSymbol (W : List Symbol) : Symbol :=
  if Even (wordCountR W) then Symbol.L else Symbol.R

lemma saddleNodeTailSymbol_def (W : List Symbol) :
    saddleNodeTailSymbol W = if Even (wordCountR W) then Symbol.L else Symbol.R := rfl

lemma saddleNodeTailSymbol_ne_C (W : List Symbol) : saddleNodeTailSymbol W ≠ Symbol.C := by
  unfold saddleNodeTailSymbol; split_ifs <;> decide

lemma even_wordCountR_append_saddleNodeTailSymbol (W : List Symbol) :
    Even (wordCountR (W ++ [saddleNodeTailSymbol W])) := by
  rw [wordCountR_append, wordCountR_cons, wordCountR_nil, Nat.zero_add, saddleNodeTailSymbol_def]
  by_cases h : Even (wordCountR W)
  · simp [h]
  · simp only [h, ↓reduceIte]; rw [Nat.even_iff] at h ⊢; omega

/-- The $n$-fold concatenation $w^n$ of a finite word $w \in \Sigma^*$. -/
def repeatList (w : List Symbol) : ℕ → List Symbol | 0 => [] | n + 1 => w ++ repeatList w n

@[simp] lemma repeatList_zero (w : List Symbol) : repeatList w 0 = [] := rfl

@[simp] lemma repeatList_succ (w : List Symbol) (n : ℕ) :
    repeatList w (n + 1) = w ++ repeatList w n := rfl

@[simp] lemma length_repeatList (w : List Symbol) (n : ℕ) :
    (repeatList w n).length = n * w.length := by
  induction n with | zero => simp | succ n ih => simp [ih, Nat.succ_mul, Nat.add_comm]

lemma wordCountR_repeatList (w : List Symbol) (n : ℕ) :
    wordCountR (repeatList w n) = n * wordCountR w := by
  induction n with | zero => simp | succ n ih => simp [ih, Nat.succ_mul, Nat.add_comm]

lemma getElem_repeatList (w : List Symbol) (n i : ℕ) (hi : i < (repeatList w n).length) :
    (repeatList w n)[i] = w[i % w.length]'(Nat.mod_lt i (by
      rw [length_repeatList] at hi; exact Nat.pos_of_ne_zero fun h0 ↦ by simp [h0] at hi)) := by
  induction n generalizing i with
  | zero => simp at hi
  | succ n ih =>
    simp only [repeatList_succ]; by_cases hw : i < w.length
    · rw [List.getElem_append_left hw]; congr 1; exact (Nat.mod_eq_of_lt hw).symm
    · have hge := Nat.le_of_not_lt hw
      rw [List.getElem_append_right hge, ih (i - w.length) (by
        simp only [length_repeatList, Nat.succ_mul] at hi ⊢; omega)]
      congr 1; conv_rhs => rw [← Nat.sub_add_cancel hge, Nat.add_mod_right]

/-- The saddle-node pre-bifurcation Misiurewicz sequence $M^{(n)} = (W E)^{n + 1} R^\infty$. -/
def misiurewiczSeq (W : List Symbol) (n : ℕ) : Seq :=
  tailConstSeq (repeatList (W ++ [saddleNodeTailSymbol W]) (n + 1)) Symbol.R

lemma misiurewiczSeq_def (W : List Symbol) (n : ℕ) :
    misiurewiczSeq W n =
      tailConstSeq (repeatList (W ++ [saddleNodeTailSymbol W]) (n + 1)) Symbol.R := rfl

private abbrev pWE (W : List Symbol) : Seq :=
  periodicSeq (W ++ [saddleNodeTailSymbol W]) (length_append_singleton_pos W _)

private abbrev pWC (W : List Symbol) : Seq :=
  periodicSeq (W ++ [Symbol.C]) (length_append_singleton_pos W _)

private lemma len_rep_mis (W : List Symbol) (n : ℕ) :
    (repeatList (W ++ [saddleNodeTailSymbol W]) (n + 1)).length = (n + 1) * (W.length + 1) := by
  rw [length_repeatList, List.length_append, List.length_singleton]

/-- Prefix agreement: $M^{(n)}$ agrees with $(W E)^\infty$ on the first $(n + 1)(|W| + 1)$
coordinates. -/
theorem misiurewiczSeq_eq_periodicSeq_of_lt (W : List Symbol) (n i : ℕ)
    (hi : i < (n + 1) * (W.length + 1)) :
    misiurewiczSeq W n i =
      periodicSeq (W ++ [saddleNodeTailSymbol W]) (length_append_singleton_pos W _) i := by
  rw [misiurewiczSeq, tailConstSeq_apply_of_lt ((len_rep_mis W n).symm ▸ hi), getElem_repeatList]
  rfl

lemma misiurewiczSeq_eq_R_of_le (W : List Symbol) (n i : ℕ)
    (hi : (n + 1) * (W.length + 1) ≤ i) :
    misiurewiczSeq W n i = Symbol.R := by
  rw [misiurewiczSeq, tailConstSeq_apply_of_le ((len_rep_mis W n).symm ▸ hi)]

lemma shift_iterate_misiurewiczSeq_of_le (W : List Symbol) (n k : ℕ)
    (hk : (n + 1) * (W.length + 1) ≤ k) : (shift^[k]) (misiurewiczSeq W n) = constRSeq := by
  funext i; simp [shift_iterate, misiurewiczSeq_eq_R_of_le W n (i + k) (by omega)]

lemma shift_iterate_misiurewiczSeq_mul (W : List Symbol) (n q : ℕ) (hq : q ≤ n) :
    (shift^[q * (W.length + 1)]) (misiurewiczSeq W n) = misiurewiczSeq W (n - q) := by
  funext i; rw [shift_iterate]
  have hsum : (n - q + 1) * (W.length + 1) + q * (W.length + 1) = (n + 1) * (W.length + 1) := by
    rw [← Nat.add_mul]; congr 1; omega
  by_cases hi : i < (n - q + 1) * (W.length + 1)
  · rw [misiurewiczSeq_eq_periodicSeq_of_lt W n _ (by omega),
      misiurewiczSeq_eq_periodicSeq_of_lt W (n - q) _ hi]
    simp [periodicSeq_apply, Nat.add_mul_mod_self_right]
  · rw [misiurewiczSeq_eq_R_of_le W n _ (by omega),
      misiurewiczSeq_eq_R_of_le W (n - q) _ (Nat.le_of_not_lt hi)]

private lemma misiurewiczSeq_shift_block (W : List Symbol) (n q r : ℕ)
    (hq : q ≤ n) (hr : r ≤ W.length) :
    (∀ i (hi : i < W.length - r),
      (shift^[q * (W.length + 1) + r]) (misiurewiczSeq W n) i = W[r + i]'(by omega)) ∧
    (shift^[q * (W.length + 1) + r]) (misiurewiczSeq W n) (W.length - r) =
      saddleNodeTailSymbol W := by
  have hqp : q * (W.length + 1) + (W.length + 1) ≤ (n + 1) * (W.length + 1) := by
    rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ (Nat.succ_le_succ hq)
  have hmod : ∀ j ≤ W.length - r, (j + (q * (W.length + 1) + r)) %
      (W ++ [saddleNodeTailSymbol W]).length = r + j := fun j hj ↦ by
    rw [List.length_append, List.length_singleton,
      show j + (q * (W.length + 1) + r) = (r + j) + q * (W.length + 1) by omega,
      Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
  refine ⟨fun i hi ↦ ?_, ?_⟩
  · rw [shift_iterate, misiurewiczSeq_eq_periodicSeq_of_lt W n _ (by omega), periodicSeq_apply]
    exact (by congr 1; exact hmod i hi.le : _ =
      (W ++ [saddleNodeTailSymbol W])[r + i]'(by simp; omega)).trans
      (List.getElem_append_left (by omega))
  · rw [shift_iterate, misiurewiczSeq_eq_periodicSeq_of_lt W n _ (by omega), periodicSeq_apply]
    have hidx : (W ++ [saddleNodeTailSymbol W])[(W.length - r + (q * (W.length + 1) + r)) %
        (W ++ [saddleNodeTailSymbol W]).length]'(Nat.mod_lt _ (by simp)) =
        (W ++ [saddleNodeTailSymbol W])[W.length]'(by simp) := by
      congr 1; exact (hmod _ le_rfl).trans (by omega)
    rw [hidx, List.getElem_append_right le_rfl]; simp

private lemma kneadingLt_constRSeq_of_RL {s : Seq} (h0 : s 0 = Symbol.R) (h1 : s 1 = Symbol.L) :
    kneadingLt constRSeq s :=
  (kneadingLt_constRSeq_of_first_L (t := 1)
    (fun i hi ↦ by have hi0 : i = 0 := by omega
                   subst hi0; exact h0) h1).2 odd_one

/-- Unconditional strict order chain for saddle-node Misiurewicz sequences:
$R^\infty \prec M^{(n)} \prec M^{(n + 1)} \prec (W E)^\infty \prec (W C)^\infty$. -/
theorem kneadingLt_chain_misiurewiczSeq {W : List Symbol}
    (hlen : 2 ≤ W.length) (h0 : W[0] = Symbol.R) (h1 : W[1] = Symbol.L) (n : ℕ) :
    kneadingLt constRSeq (misiurewiczSeq W n) ∧
    kneadingLt (misiurewiczSeq W n) (misiurewiczSeq W (n + 1)) ∧
    kneadingLt (misiurewiczSeq W (n + 1))
      (periodicSeq (W ++ [saddleNodeTailSymbol W]) (length_append_singleton_pos W _)) ∧
    kneadingLt
      (periodicSeq (W ++ [saddleNodeTailSymbol W]) (length_append_singleton_pos W _))
      (periodicSeq (W ++ [Symbol.C]) (length_append_singleton_pos W _)) := by
  have h1bd : ∀ k, 1 < (k + 1) * (W.length + 1) := fun k ↦
    lt_of_lt_of_le (by omega : 1 < W.length + 1) (Nat.le_mul_of_pos_left _ (Nat.succ_pos k))
  have hWE0 : pWE W 0 = Symbol.R := (periodicSeq_append_left _ (by omega)).trans h0
  have hWE1 : pWE W 1 = Symbol.L := (periodicSeq_append_left _ (by omega)).trans h1
  have hM0 : ∀ k, misiurewiczSeq W k 0 = Symbol.R := fun k ↦
    (misiurewiczSeq_eq_periodicSeq_of_lt W k 0 (by positivity)).trans hWE0
  have hM1 : ∀ k, misiurewiczSeq W k 1 = Symbol.L := fun k ↦
    (misiurewiczSeq_eq_periodicSeq_of_lt W k 1 (h1bd k)).trans hWE1
  have heven : ∀ k, Even (countR (misiurewiczSeq W k) ((k + 1) * (W.length + 1))) := fun k ↦ by
    rw [← len_rep_mis W k,
      countR_eq_wordCountR fun i hi ↦ by rw [misiurewiczSeq, tailConstSeq_apply_of_lt hi],
      wordCountR_repeatList]
    exact (even_wordCountR_append_saddleNodeTailSymbol W).mul_left (k + 1)
  refine ⟨kneadingLt_constRSeq_of_RL (hM0 n) (hM1 n), ?_, ?_, ?_⟩
  · have hpre : ∀ i < (n + 1) * (W.length + 1),
        misiurewiczSeq W n i = misiurewiczSeq W (n + 1) i := fun i hi ↦ by
      rw [misiurewiczSeq_eq_periodicSeq_of_lt W n i hi,
        misiurewiczSeq_eq_periodicSeq_of_lt W (n + 1) i (by rw [Nat.succ_mul]; omega)]
    rw [kneadingLt_iff_shift_of_even_prefix hpre (heven n),
      shift_iterate_misiurewiczSeq_of_le W n _ le_rfl,
      shift_iterate_misiurewiczSeq_mul W (n + 1) (n + 1) le_rfl, Nat.sub_self]
    exact kneadingLt_constRSeq_of_RL (hM0 0) (hM1 0)
  · rw [kneadingLt_iff_shift_of_even_prefix (misiurewiczSeq_eq_periodicSeq_of_lt W (n + 1))
        (heven (n + 1)), shift_iterate_misiurewiczSeq_of_le W (n + 1) _ le_rfl]
    have hsh := shift_iterate_periodicSeq_mul (W ++ [saddleNodeTailSymbol W])
      (length_append_singleton_pos W _) (n + 2)
    rw [List.length_append, List.length_singleton] at hsh; rw [hsh]
    exact kneadingLt_constRSeq_of_RL hWE0 hWE1
  · have hpre : ∀ i < W.length, pWE W i = pWC W i := fun i hi ↦
      (periodicSeq_append_left _ hi).trans (periodicSeq_append_left _ hi).symm
    have hcnt := countR_eq_wordCountR (s := pWE W) fun i hi ↦ periodicSeq_append_left _ hi
    rcases Nat.even_or_odd (wordCountR W) with he | ho
    · exact kneadingLt_of_even_prefix hpre (hcnt ▸ he)
        (by rw [periodicSeq_append_self, periodicSeq_append_self, saddleNodeTailSymbol_def]
            simp [he])
    · exact kneadingLt_of_odd_prefix hpre (hcnt ▸ ho)
        (by rw [periodicSeq_append_self, periodicSeq_append_self, saddleNodeTailSymbol_def]
            simp [Nat.not_even_iff_odd.mpr ho])

/-- Exact border condition governing shift maximality of saddle-node Misiurewicz sequences. -/
def HasNoDominatingBorder (W : List Symbol) : Prop :=
  ∀ v : List Symbol, 0 < v.length → v.length < W.length →
    v <:+ W → (v ++ [saddleNodeTailSymbol W]) <+: W →
    kneadingLe ((shift^[v.length + 1])
      (periodicSeq (W ++ [saddleNodeTailSymbol W]) (length_append_singleton_pos W _))) constRSeq

lemma hasNoDominatingBorder_def (W : List Symbol) : HasNoDominatingBorder W ↔
    ∀ v : List Symbol, 0 < v.length → v.length < W.length →
      v <:+ W → (v ++ [saddleNodeTailSymbol W]) <+: W →
      kneadingLe ((shift^[v.length + 1])
        (periodicSeq (W ++ [saddleNodeTailSymbol W]) (length_append_singleton_pos W _)))
        constRSeq := Iff.rfl

private lemma isSuffix_eq_drop {W v : List Symbol} (hv : v <:+ W) :
    v = W.drop (W.length - v.length) := by rcases hv with ⟨u, rfl⟩; simp

private lemma getElem_drop_of_prefix {W : List Symbol} {r i : ℕ}
    (hv : W.drop r <+: W) (hi : i < W.length - r) : W[i + r]'(by omega) = W[i]'(by omega) := by
  have h := List.IsPrefix.getElem hv (i := i) (by simp; omega)
  rw [List.getElem_drop] at h
  exact (by congr 1; omega : W[i + r]'(by omega) = W[r + i]'(by omega)).trans h

private lemma odd_wordCountR_border {W : List Symbol} (hP : IsShiftMaximal (pWC W))
    {r : ℕ} (hr1 : 1 ≤ r) (hrm : r ≤ W.length)
    (hvE : (W.drop r ++ [saddleNodeTailSymbol W]) <+: W) :
    Odd (wordCountR (W.drop r ++ [saddleNodeTailSymbol W])) := by
  have hpre : ∀ i < W.length - r, (shift^[r]) (pWC W) i = pWC W i := fun i hi ↦ by
    rw [shift_iterate, pWC, periodicSeq_append_left _ (by omega),
      periodicSeq_append_left _ (by omega)]
    exact getElem_drop_of_prefix ((List.prefix_append _ _).trans hvE) hi
  have hsh_C : (shift^[r]) (pWC W) (W.length - r) = Symbol.C := by
    rw [shift_iterate, Nat.sub_add_cancel hrm, pWC, periodicSeq_append_self]
  have hP_E : pWC W (W.length - r) = saddleNodeTailSymbol W := by
    rw [pWC, periodicSeq_append_left _ (by omega)]
    have hget := List.IsPrefix.getElem hvE (i := W.length - r) (by simp)
    rw [List.getElem_append_right (by simp)] at hget; simpa using hget.symm
  rcases (hP r hr1).elim (fun heq ↦ absurd
      ((hsh_C.symm.trans (congr_fun heq (W.length - r))).trans hP_E).symm
      (saddleNodeTailSymbol_ne_C W)) id with ⟨j, hjpre, hjcmp⟩
  have hcnt : countR ((shift^[r]) (pWC W)) (W.length - r) = wordCountR (W.drop r) := by
    rw [← List.length_drop (i := r) (l := W)]
    exact countR_eq_wordCountR fun i hi ↦ by
      rw [shift_iterate, pWC, periodicSeq_append_left _ (by simp at hi; omega), List.getElem_drop]
      congr 1; omega
  have hj_eq : j = W.length - r := (lt_trichotomy j (W.length - r)).elim
    (fun h ↦ absurd (hpre j h) (ne_at_of_cmp hjcmp)) (·.elim id fun h ↦ by
      have := hjpre (W.length - r) h; rw [hsh_C, hP_E] at this
      exact absurd this.symm (saddleNodeTailSymbol_ne_C W))
  subst hj_eq; rw [hcnt, hsh_C, hP_E] at hjcmp
  rw [wordCountR_append, wordCountR_cons, wordCountR_nil, Nat.zero_add]
  rcases hjcmp with ⟨he, hCE⟩ | ⟨ho, hEC⟩
  · cases hE : saddleNodeTailSymbol W <;> rw [hE] at hCE
    · exact absurd hCE (by decide)
    · exact absurd hCE (by decide)
    · rw [Nat.even_iff] at he; rw [Nat.odd_iff]; simp; omega
  · cases hE : saddleNodeTailSymbol W <;> rw [hE] at hEC
    · simpa using ho
    · exact absurd hEC (by decide)
    · exact absurd hEC (by decide)

private lemma border_idx_lt {W : List Symbol} {r t : ℕ} (hrm : r < W.length) (ht : t < r) :
    W.length - r + 1 + t < (W ++ [saddleNodeTailSymbol W]).length := by
  rw [List.length_append, List.length_singleton]; omega

private lemma getElem_append_tail_ne_C {W : List Symbol} (hC : Symbol.C ∉ W) {idx : ℕ}
    (hidx : idx < (W ++ [saddleNodeTailSymbol W]).length) :
    (W ++ [saddleNodeTailSymbol W])[idx]'hidx ≠ Symbol.C := by
  by_cases hlt : idx < W.length
  · rw [List.getElem_append_left hlt]; exact fun h ↦ hC (h ▸ List.getElem_mem hlt)
  · rw [List.getElem_append_right (Nat.le_of_not_lt hlt)]
    have : idx < W.length + 1 := by simpa using hidx
    simpa [show idx - W.length = 0 by omega] using saddleNodeTailSymbol_ne_C W

private lemma border_exists_L_after {W : List Symbol}
    (hC : Symbol.C ∉ W) (hlen : 2 ≤ W.length) (h1 : W[1] = Symbol.L)
    {r : ℕ} (hr1 : 1 ≤ r) (hrm : r < W.length)
    (hvE : (W.drop r ++ [saddleNodeTailSymbol W]) <+: W) :
    ∃ t, ∃ ht : t < r,
      (W ++ [saddleNodeTailSymbol W])[W.length - r + 1 + t]'(border_idx_lt hrm ht) = Symbol.L := by
  by_contra hnoL; push Not at hnoL
  have hR : ∀ t (ht : t < r), (W ++ [saddleNodeTailSymbol W])[W.length - r + 1 + t]'(
      border_idx_lt hrm ht) = Symbol.R := fun t ht ↦
    eq_R_of_ne_L_ne_C (hnoL t ht) (getElem_append_tail_ne_C hC _)
  have hER : saddleNodeTailSymbol W = Symbol.R := by
    have hlast := hR (r - 1) (by omega); rw [List.getElem_append_right (by omega)] at hlast
    simpa [show W.length - r + 1 + (r - 1) - W.length = 0 by omega] using hlast
  have hW_tail : ∀ j (hj : j < W.length), W.length - r ≤ j → W[j] = Symbol.R := by
    intro j hj hge
    rcases eq_or_lt_of_le hge with rfl | hgt
    · have hget := List.IsPrefix.getElem hvE (i := W.length - r) (by simp)
      rw [List.getElem_append_right (by simp)] at hget; simpa [hER] using hget.symm
    · have h := hR (j - (W.length - r + 1)) (by omega)
      rw [List.getElem_append_left (by omega)] at h
      simpa [show W.length - r + 1 + (j - (W.length - r + 1)) = j by omega] using h
  have hW_all : ∀ d, ∀ i (hi : i < W.length), W.length - 1 - i ≤ d → W[i] = Symbol.R := by
    intro d; induction d with
    | zero => exact fun i hi _ ↦ hW_tail i hi (by omega)
    | succ d ih =>
      intro i hi hle; by_cases hge : W.length - r ≤ i
      · exact hW_tail i hi hge
      · rw [← getElem_drop_of_prefix ((List.prefix_append _ _).trans hvE) (by omega)]
        exact ih (i + r) (by omega) (by omega)
  exact absurd (h1.symm.trans (hW_all W.length 1 (by omega) (by omega))) (by decide)

private lemma border_shift_compare_equiv {W : List Symbol}
    (hC : Symbol.C ∉ W) (hlen : 2 ≤ W.length) (h1 : W[1] = Symbol.L)
    {r : ℕ} (hr1 : 1 ≤ r) (hrm : r < W.length)
    (hvE : (W.drop r ++ [saddleNodeTailSymbol W]) <+: W) (n : ℕ) :
    let s := W.length - r + 1
    (kneadingLe ((shift^[s]) (pWE W)) constRSeq →
      kneadingLt ((shift^[s]) (misiurewiczSeq W n)) constRSeq) ∧
    (kneadingLe ((shift^[s]) (misiurewiczSeq W n)) constRSeq →
      kneadingLe ((shift^[s]) (pWE W)) constRSeq) := by
  classical
  have hp_le_M : W.length + 1 ≤ (n + 1) * (W.length + 1) :=
    Nat.le_mul_of_pos_left _ (Nat.succ_pos n)
  have hex := border_exists_L_after hC hlen h1 hr1 hrm hvE
  let t := Nat.find hex; obtain ⟨ht_lt, ht_L⟩ := Nat.find_spec hex
  set s := W.length - r + 1; have hst_lt : s + t < W.length + 1 := by omega
  have hR_lt : ∀ i (hi : i < t), (W ++ [saddleNodeTailSymbol W])[s + i]'(
      border_idx_lt hrm (hi.trans ht_lt)) = Symbol.R := fun i hi ↦
    eq_R_of_ne_L_ne_C (fun hL ↦ Nat.find_min hex hi ⟨hi.trans ht_lt, hL⟩)
      (getElem_append_tail_ne_C hC _)
  have hWE := kneadingLt_constRSeq_of_first_L (u := (shift^[s]) (pWE W)) (t := t)
    (fun i hi ↦ by
      rw [shift_iterate, Nat.add_comm i s, pWE,
        periodicSeq_apply_of_lt (border_idx_lt hrm (hi.trans ht_lt)), hR_lt i hi])
    (by
      rw [shift_iterate, Nat.add_comm t s, pWE,
        periodicSeq_apply_of_lt (border_idx_lt hrm ht_lt), ht_L])
  have hM := kneadingLt_constRSeq_of_first_L (u := (shift^[s]) (misiurewiczSeq W n)) (t := t)
    (fun i hi ↦ by
      rw [shift_iterate, Nat.add_comm i s, misiurewiczSeq_eq_periodicSeq_of_lt W n _ (by omega),
        periodicSeq_apply_of_lt (border_idx_lt hrm (hi.trans ht_lt)), hR_lt i hi])
    (by rw [shift_iterate, Nat.add_comm t s, misiurewiczSeq_eq_periodicSeq_of_lt W n _ (by omega),
          periodicSeq_apply_of_lt (border_idx_lt hrm ht_lt), ht_L])
  refine ⟨fun hle ↦ ?_, fun hle ↦ ?_⟩ <;> rcases Nat.even_or_odd t with he | ho
  · exact hM.1 he
  · exact absurd hle (not_kneadingLe_of_kneadingLt (hWE.2 ho))
  · exact Or.inr (hWE.1 he)
  · exact absurd hle (not_kneadingLe_of_kneadingLt (hM.2 ho))

private lemma misiurewiczSeq_strict_mono {W : List Symbol}
    (hlen : 2 ≤ W.length) (h0 : W[0] = Symbol.R) (h1 : W[1] = Symbol.L)
    {a b : ℕ} (hab : a < b) :
    kneadingLt (misiurewiczSeq W a) (misiurewiczSeq W b) := by
  induction b with
  | zero => omega
  | succ b ih =>
    exact (eq_or_lt_of_le (Nat.le_of_lt_succ hab)).elim
      (fun h ↦ h ▸ (kneadingLt_chain_misiurewiczSeq hlen h0 h1 a).2.1)
      (fun hlt ↦ kneadingLt_trans (ih hlt) (kneadingLt_chain_misiurewiczSeq hlen h0 h1 b).2.1)

private lemma misiurewiczSeq_border_block_agree {W : List Symbol} (n q r : ℕ)
    (hq : q ≤ n) (hr1 : 1 ≤ r) (hrm : r ≤ W.length)
    (hvE : (W.drop r ++ [saddleNodeTailSymbol W]) <+: W) :
    (∀ i < W.length - r + 1,
      (shift^[q * (W.length + 1) + r]) (misiurewiczSeq W n) i = misiurewiczSeq W n i) ∧
    countR ((shift^[q * (W.length + 1) + r]) (misiurewiczSeq W n)) (W.length - r + 1) =
      wordCountR (W.drop r ++ [saddleNodeTailSymbol W]) := by
  have hp_le_M : W.length + 1 ≤ (n + 1) * (W.length + 1) :=
    Nat.le_mul_of_pos_left _ (Nat.succ_pos n)
  obtain ⟨hblk, hblk_E⟩ := misiurewiczSeq_shift_block W n q r hq hrm
  have hpre_s : ∀ i < W.length - r + 1,
      (shift^[q * (W.length + 1) + r]) (misiurewiczSeq W n) i = misiurewiczSeq W n i := by
    intro i hi
    rw [misiurewiczSeq_eq_periodicSeq_of_lt W n i (by omega), periodicSeq_append_left _ (by omega)]
    rcases lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hlt | rfl
    · rw [hblk i hlt]
      exact (by congr 1; omega : W[r + i]'(by omega) = W[i + r]'(by omega)).trans
        (getElem_drop_of_prefix ((List.prefix_append _ _).trans hvE) hlt)
    · rw [hblk_E]
      have hget := List.IsPrefix.getElem hvE (i := W.length - r) (by simp)
      rw [List.getElem_append_right (by simp)] at hget; simpa using hget
  refine ⟨hpre_s, ?_⟩
  rw [show W.length - r + 1 = (W.drop r ++ [saddleNodeTailSymbol W]).length by simp]
  exact countR_eq_wordCountR fun i hi ↦ by
    have hi_le : i ≤ W.length - r := by simp at hi; omega
    rw [hpre_s i (by omega), misiurewiczSeq_eq_periodicSeq_of_lt W n i (by omega),
      periodicSeq_append_left _ (by omega)]
    exact (List.IsPrefix.getElem hvE hi).symm

/-- Under `HasNoDominatingBorder W`, every Misiurewicz sequence $M^{(n)}$ is strictly
shift-maximal: $\sigma^k(M^{(n)}) \prec M^{(n)}$ for all $k \ge 1$. -/
theorem kneadingLt_shift_misiurewiczSeq_of_hasNoDominatingBorder {W : List Symbol}
    (hC : Symbol.C ∉ W) (hlen : 2 ≤ W.length) (h0 : W[0] = Symbol.R) (h1 : W[1] = Symbol.L)
    (hP : IsShiftMaximal (periodicSeq (W ++ [Symbol.C]) (length_append_singleton_pos W _)))
    (hnb : HasNoDominatingBorder W) (n k : ℕ) (hk : 1 ≤ k) :
    kneadingLt ((shift^[k]) (misiurewiczSeq W n)) (misiurewiczSeq W n) := by
  have hp_le_M : W.length + 1 ≤ (n + 1) * (W.length + 1) :=
    Nat.le_mul_of_pos_left _ (Nat.succ_pos n)
  by_cases hbig : (n + 1) * (W.length + 1) ≤ k
  · rw [shift_iterate_misiurewiczSeq_of_le W n k hbig]
    exact (kneadingLt_chain_misiurewiczSeq hlen h0 h1 n).1
  · have hk_lt := Nat.lt_of_not_ge hbig
    set q := k / (W.length + 1); set r := k % (W.length + 1)
    have hk_eq : k = q * (W.length + 1) + r := by
      rw [Nat.mul_comm]; exact (Nat.div_add_mod k (W.length + 1)).symm
    have hr_lt : r < W.length + 1 := Nat.mod_lt k (Nat.succ_pos W.length)
    have hq_le : q ≤ n := Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul (Nat.succ_pos _)).mpr hk_lt)
    rcases Nat.eq_zero_or_pos r with hr0 | hr_pos
    · have hk_mul : k = q * (W.length + 1) := by omega
      have hq_pos : 0 < q :=
        Nat.pos_of_ne_zero fun hq0 ↦ by rw [hq0, Nat.zero_mul] at hk_mul; omega
      rw [hk_mul, shift_iterate_misiurewiczSeq_mul W n q hq_le]
      exact misiurewiczSeq_strict_mono hlen h0 h1 (by omega)
    · have hrm : r ≤ W.length := by omega
      obtain ⟨hblk, hblk_E⟩ := misiurewiczSeq_shift_block W n q r hq_le hrm
      have hP_ne_C : pWC W (W.length - r) ≠ Symbol.C := by
        rw [pWC, periodicSeq_append_left _ (by omega)]
        exact fun h ↦ hC (h ▸ List.getElem_mem (by omega))
      have hshP_C : (shift^[r]) (pWC W) (W.length - r) = Symbol.C := by
        rw [shift_iterate, Nat.sub_add_cancel hrm, pWC, periodicSeq_append_self]
      rcases (hP r hr_pos).elim (fun heq ↦ absurd
          (hshP_C.symm.trans (congr_fun heq (W.length - r))) hP_ne_C.symm) id with
        ⟨j, hjpre, hjcmp⟩
      have hj_le : j ≤ W.length - r := by
        by_contra hgt; have := hjpre (W.length - r) (Nat.lt_of_not_ge hgt)
        rw [hshP_C] at this; exact hP_ne_C this.symm
      have hM_agree : ∀ i < W.length - r,
          (shift^[k]) (misiurewiczSeq W n) i = (shift^[r]) (pWC W) i ∧
          misiurewiczSeq W n i = pWC W i := fun i hi ↦
        ⟨by
          rw [hk_eq, hblk i hi, shift_iterate, pWC, periodicSeq_append_left _ (by omega)]
          congr 1; omega,
         by
          rw [misiurewiczSeq_eq_periodicSeq_of_lt W n i (by omega), pWC,
            periodicSeq_append_left _ (by omega), periodicSeq_append_left _ (by omega)]⟩
      rcases lt_or_eq_of_le hj_le with hj_lt | rfl
      · refine ⟨j, fun i hi ↦ by
          rw [(hM_agree i (hi.trans hj_lt)).1, (hM_agree i (hi.trans hj_lt)).2, hjpre i hi], ?_⟩
        rw [countR_congr fun i hi ↦ (hM_agree i (hi.trans hj_lt)).1,
          (hM_agree j hj_lt).1, (hM_agree j hj_lt).2]; exact hjcmp
      · have hpre_M : ∀ i < W.length - r,
            (shift^[k]) (misiurewiczSeq W n) i = misiurewiczSeq W n i := fun i hi ↦ by
          rw [(hM_agree i hi).1, (hM_agree i hi).2, hjpre i hi]
        have hcnt_M := countR_congr fun i hi ↦ (hM_agree i hi).1
        have hshM_E : (shift^[k]) (misiurewiczSeq W n) (W.length - r) = saddleNodeTailSymbol W :=
          hk_eq ▸ hblk_E
        have hM_W : misiurewiczSeq W n (W.length - r) = W[W.length - r]'(by omega) := by
          rw [misiurewiczSeq_eq_periodicSeq_of_lt W n _ (by omega),
            periodicSeq_append_left _ (by omega)]
        by_cases hEW : saddleNodeTailSymbol W = W[W.length - r]'(by omega)
        · have hvE : (W.drop r ++ [saddleNodeTailSymbol W]) <+: W := by
            rw [List.prefix_iff_getElem]; refine ⟨by simp; omega, fun i hi ↦ ?_⟩
            by_cases hiv : i < (W.drop r).length
            · rw [List.getElem_append_left hiv, List.getElem_drop]
              have h := hjpre i (by simp at hiv; omega)
              rw [shift_iterate, periodicSeq_append_left _ (by simp at hiv; omega),
                periodicSeq_append_left _ (by simp at hiv; omega)] at h
              exact (by congr 1; omega : W[r + i]'(by simp at hiv; omega) =
                W[i + r]'(by simp at hiv; omega)).trans h
            · have hi_eq : i = W.length - r := by simp at hi hiv; omega
              subst hi_eq; rw [List.getElem_append_right (by simp)]; simpa using hEW
          obtain ⟨hpre_s, hcnt_s⟩ :=
            misiurewiczSeq_border_block_agree n q r hq_le hr_pos hrm hvE
          rw [← hk_eq] at hpre_s hcnt_s; set s := W.length - r + 1
          rw [kneadingLt_iff_shift_of_odd_prefix hpre_s
            (hcnt_s ▸ odd_wordCountR_border hP hr_pos hrm hvE)]
          have hsh_ks : (shift^[s]) ((shift^[k]) (misiurewiczSeq W n)) =
              (shift^[(q + 1) * (W.length + 1)]) (misiurewiczSeq W n) := by
            rw [← Function.iterate_add_apply]; congr 1
            rw [hk_eq, Nat.add_mul, Nat.one_mul]; omega
          have hR_le_A : kneadingLe constRSeq ((shift^[s]) ((shift^[k]) (misiurewiczSeq W n))) := by
            rw [hsh_ks]; rcases eq_or_lt_of_le hq_le with hqn | hq_lt
            · rw [hqn, shift_iterate_misiurewiczSeq_of_le W n _ le_rfl]; exact kneadingLe_refl _
            · rw [shift_iterate_misiurewiczSeq_mul W n (q + 1) (by omega)]
              exact Or.inr (kneadingLt_chain_misiurewiczSeq hlen h0 h1 _).1
          refine kneadingLt_of_kneadingLt_of_kneadingLe ?_ hR_le_A
          rcases eq_or_lt_of_le hrm with hreq | hr_lt_m
          · rw [show s = 1 by omega]
            exact (kneadingLt_constRSeq_of_first_L (t := 0)
              (fun _ h ↦ absurd h (Nat.not_lt_zero _))
              (by rw [shift_iterate, Nat.zero_add, misiurewiczSeq_eq_periodicSeq_of_lt W n 1
                    (by omega), periodicSeq_append_left _ (by omega), h1])).1 Even.zero
          · have hborder := hnb (W.drop r) (by simp; omega) (by simp; omega)
              (List.drop_suffix r W) hvE
            rw [List.length_drop] at hborder
            exact (border_shift_compare_equiv hC hlen h1 hr_pos hr_lt_m hvE n).1 hborder
        · rw [hshP_C, periodicSeq_append_left _ (by omega)] at hjcmp
          have hcmp := sym_cmp_of_ne_C (saddleNodeTailSymbol_ne_C W) hEW
          exact hjcmp.elim
            (fun ⟨he, hCW⟩ ↦ kneadingLt_of_even_prefix hpre_M (hcnt_M ▸ he)
              (by rw [hshM_E, hM_W]; exact hcmp.1 hCW))
            (fun ⟨ho, hWC⟩ ↦ kneadingLt_of_odd_prefix hpre_M (hcnt_M ▸ ho)
              (by rw [hshM_E, hM_W]; exact hcmp.2 hWC))

/-- **Exact characterization of shift maximality for saddle-node Misiurewicz sequences**:
$M^{(n)} = (W E)^{n + 1} R^\infty$ is shift-maximal if and only if `HasNoDominatingBorder W`. -/
theorem isShiftMaximal_misiurewiczSeq_iff {W : List Symbol}
    (hC : Symbol.C ∉ W) (hlen : 2 ≤ W.length) (h0 : W[0] = Symbol.R) (h1 : W[1] = Symbol.L)
    (hP : IsShiftMaximal (periodicSeq (W ++ [Symbol.C]) (length_append_singleton_pos W _)))
    (n : ℕ) : IsShiftMaximal (misiurewiczSeq W n) ↔ HasNoDominatingBorder W := by
  refine ⟨fun hM v hv_pos hv_lt hv_suf hvE ↦ ?_, fun hnb k hk ↦
    Or.inr (kneadingLt_shift_misiurewiczSeq_of_hasNoDominatingBorder hC hlen h0 h1 hP hnb n k hk)⟩
  set r := W.length - v.length; have hv_eq := isSuffix_eq_drop hv_suf
  have hr_pos : 1 ≤ r := by omega
  have hr_lt : r < W.length := by omega
  have hvE' : (W.drop r ++ [saddleNodeTailSymbol W]) <+: W := hv_eq ▸ hvE
  obtain ⟨hpre_s, hcnt_s⟩ := misiurewiczSeq_border_block_agree n n r le_rfl hr_pos hr_lt.le hvE'
  have hle := hM (n * (W.length + 1) + r) (by omega)
  rw [kneadingLe_iff_shift_of_odd_prefix hpre_s
    (hcnt_s ▸ odd_wordCountR_border hP hr_pos hr_lt.le hvE'),
    ← Function.iterate_add_apply] at hle
  have hsh : (shift^[W.length - r + 1 + (n * (W.length + 1) + r)]) (misiurewiczSeq W n) =
      constRSeq :=
    shift_iterate_misiurewiczSeq_of_le W n _ (by rw [Nat.add_mul, Nat.one_mul]; omega)
  rw [hsh] at hle; rw [show v.length + 1 = W.length - r + 1 by omega]
  exact (border_shift_compare_equiv hC hlen h1 hr_pos hr_lt hvE' n).2 hle

/-- If $W$ has no proper nonempty suffix $v$ with $v E$ a prefix of $W$, then
`HasNoDominatingBorder W` holds vacuously. -/
theorem hasNoDominatingBorder_of_no_border {W : List Symbol}
    (hnb : ∀ v : List Symbol, 0 < v.length → v.length < W.length →
      v <:+ W → ¬ (v ++ [saddleNodeTailSymbol W]) <+: W) : HasNoDominatingBorder W :=
  fun v hv1 hv2 hsuf hpre ↦ absurd hpre (hnb v hv1 hv2 hsuf)

/-- Corollary: when $W$ has no proper nonempty suffix $v$ with $v E$ a prefix of $W$, every
Misiurewicz sequence $M^{(n)}$ is shift-maximal. -/
theorem isShiftMaximal_misiurewiczSeq_of_no_border {W : List Symbol}
    (hC : Symbol.C ∉ W) (hlen : 2 ≤ W.length) (h0 : W[0] = Symbol.R) (h1 : W[1] = Symbol.L)
    (hP : IsShiftMaximal (periodicSeq (W ++ [Symbol.C]) (length_append_singleton_pos W _)))
    (hnb : ∀ v : List Symbol, 0 < v.length → v.length < W.length →
      v <:+ W → ¬ (v ++ [saddleNodeTailSymbol W]) <+: W) (n : ℕ) :
    IsShiftMaximal (misiurewiczSeq W n) :=
  (isShiftMaximal_misiurewiczSeq_iff hC hlen h0 h1 hP n).mpr
    (hasNoDominatingBorder_of_no_border hnb)

private def periodicShiftLt (w : List Symbol) (hw : 0 < w.length) (r i : ℕ) (odd : Bool) :
    ℕ → Bool
  | 0 => false
  | fuel + 1 =>
    let a := w[(i + r) % w.length]'(Nat.mod_lt _ hw)
    let b := w[i % w.length]'(Nat.mod_lt _ hw)
    if a == b then periodicShiftLt w hw r (i + 1) (xor odd (a == Symbol.R)) fuel
    else if odd then decide (b < a) else decide (a < b)

private lemma periodicShiftLt_sound {w : List Symbol} {hw : 0 < w.length} {r : ℕ} :
    ∀ fuel i odd,
      (∀ j < i, (shift^[r]) (periodicSeq w hw) j = periodicSeq w hw j) →
      (odd = true ↔ Odd (countR ((shift^[r]) (periodicSeq w hw)) i)) →
      periodicShiftLt w hw r i odd fuel = true →
      kneadingLt ((shift^[r]) (periodicSeq w hw)) (periodicSeq w hw)
  | 0, _, _, _, _, h => by simp [periodicShiftLt] at h
  | fuel + 1, i, odd, hpre, hodd, h => by
    simp only [periodicShiftLt] at h
    set a := w[(i + r) % w.length]'(Nat.mod_lt _ hw)
    set b := w[i % w.length]'(Nat.mod_lt _ hw)
    have ha : (shift^[r]) (periodicSeq w hw) i = a := by simp [a]
    have hb : periodicSeq w hw i = b := rfl
    by_cases hab : a = b
    · simp only [hab, beq_self_eq_true, ↓reduceIte] at h
      refine periodicShiftLt_sound fuel (i + 1) (xor odd (b == Symbol.R))
        (fun j hj ↦ (lt_or_eq_of_le (Nat.le_of_lt_succ hj)).elim (hpre j)
          fun hjeq ↦ hjeq ▸ ha.trans (hab.trans hb.symm)) ?_ h
      rw [countR_succ, ha, hab]
      rcases eq_or_ne b Symbol.R with hR | hR <;> cases odd <;> simp_all [Nat.odd_iff] <;> omega
    · simp only [beq_false_of_ne hab, Bool.false_eq_true, ↓reduceIte] at h
      cases odd
      · simp only [Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq] at h
        exact kneadingLt_of_even_prefix hpre
          (Nat.not_odd_iff_even.mp fun ho ↦ Bool.false_ne_true (hodd.mpr ho)) (ha ▸ hb ▸ h)
      · simp only [↓reduceIte, decide_eq_true_eq] at h
        exact kneadingLt_of_odd_prefix hpre (hodd.mp rfl) (ha ▸ hb ▸ h)

private lemma isShiftMaximal_periodicSeq_of_lt {w : List Symbol} (hw : 0 < w.length)
    (h : ∀ r : Fin w.length, 1 ≤ r.val →
      kneadingLe ((shift^[r.val]) (periodicSeq w hw)) (periodicSeq w hw)) :
    IsShiftMaximal (periodicSeq w hw) := fun k _ ↦ by
  have hk : (shift^[k]) (periodicSeq w hw) = (shift^[k % w.length]) (periodicSeq w hw) := by
    funext i; simp [shift_iterate, periodicSeq_apply, Nat.add_mod]
  rw [hk]; exact (Nat.eq_zero_or_pos (k % w.length)).elim
    (fun h0 ↦ by rw [h0]; exact kneadingLe_refl _)
    (fun hpos ↦ h ⟨k % w.length, Nat.mod_lt k hw⟩ hpos)

private lemma isShiftMaximal_periodicSeq_of_decide {w : List Symbol} (hw : 0 < w.length)
    (h : ∀ r : Fin w.length, 1 ≤ r.val → periodicShiftLt w hw r.val 0 false w.length = true) :
    IsShiftMaximal (periodicSeq w hw) :=
  isShiftMaximal_periodicSeq_of_lt hw fun r hr ↦ Or.inr (periodicShiftLt_sound w.length 0 false
    (fun _ hi ↦ absurd hi (Nat.not_lt_zero _)) (by simp) (h r hr))

/-- The period-doubled saddle-node periodic sequence $(R L R C)^\infty$ is shift-maximal. -/
theorem isShiftMaximal_periodicSeq_RLRC :
    IsShiftMaximal (periodicSeq ([Symbol.R, Symbol.L, Symbol.R] ++ [Symbol.C])
      (length_append_singleton_pos _ _)) :=
  isShiftMaximal_periodicSeq_of_decide _ (by decide)

/-- Border sharpness ($W = R L R$): $(R L R C)^\infty$ is shift-maximal, yet $M^{(n)}$ fails shift
maximality for every $n \in \mathbb{N}$. -/
theorem not_isShiftMaximal_misiurewiczSeq_RLR (n : ℕ) :
    ¬ IsShiftMaximal (misiurewiczSeq [Symbol.R, Symbol.L, Symbol.R] n) := by
  rw [isShiftMaximal_misiurewiczSeq_iff (by decide) (by decide) rfl rfl
    isShiftMaximal_periodicSeq_RLRC]
  exact fun hnb ↦ not_kneadingLe_of_kneadingLt
    (kneadingLt_constRSeq_of_RL (by decide) (by decide))
    (hnb [Symbol.R] (by decide) (by decide) ⟨[Symbol.R, Symbol.L], rfl⟩ ⟨[Symbol.R], rfl⟩)

/-- The primitive saddle-node periodic sequence $(R L R R R C)^\infty$ is shift-maximal. -/
theorem isShiftMaximal_periodicSeq_RLRRRC :
    IsShiftMaximal (periodicSeq ([Symbol.R, Symbol.L, Symbol.R, Symbol.R, Symbol.R] ++ [Symbol.C])
      (length_append_singleton_pos _ _)) :=
  isShiftMaximal_periodicSeq_of_decide _ (by decide)

/-- Border sharpness ($W = R L R R R$): $(R L R R R C)^\infty$ is shift-maximal, yet $M^{(n)}$
fails shift maximality for every $n \in \mathbb{N}$. -/
theorem not_isShiftMaximal_misiurewiczSeq_RLRRR (n : ℕ) :
    ¬ IsShiftMaximal (misiurewiczSeq [Symbol.R, Symbol.L, Symbol.R, Symbol.R, Symbol.R] n) := by
  rw [isShiftMaximal_misiurewiczSeq_iff (by decide) (by decide) rfl rfl
    isShiftMaximal_periodicSeq_RLRRRC]
  exact fun hnb ↦ not_kneadingLe_of_kneadingLt
    ((kneadingLt_constRSeq_of_first_L (t := 3)
      (u := (shift^[2]) (pWE [Symbol.R, Symbol.L, Symbol.R, Symbol.R, Symbol.R]))
      (fun i hi ↦ by match i, hi with | 0, _ | 1, _ | 2, _ => decide) (by decide)).2 (by decide))
    (hnb [Symbol.R] (by decide) (by decide)
      ⟨[Symbol.R, Symbol.L, Symbol.R, Symbol.R], rfl⟩ ⟨[Symbol.R, Symbol.R, Symbol.R], rfl⟩)

/-- The odd-parity saddle-node periodic sequence $(R L R R R L R C)^\infty$ is shift-maximal. -/
theorem isShiftMaximal_periodicSeq_RLRRRLRC :
    IsShiftMaximal
      (periodicSeq ([Symbol.R, Symbol.L, Symbol.R, Symbol.R, Symbol.R, Symbol.L, Symbol.R] ++
        [Symbol.C]) (length_append_singleton_pos _ _)) :=
  isShiftMaximal_periodicSeq_of_decide _ (by decide)

/-- Border sharpness ($W = R L R R R L R$): $(R L R R R L R C)^\infty$ is shift-maximal, yet
$M^{(n)}$ fails shift maximality for every $n \in \mathbb{N}$. -/
theorem not_isShiftMaximal_misiurewiczSeq_RLRRRLR (n : ℕ) :
    ¬ IsShiftMaximal (misiurewiczSeq
      [Symbol.R, Symbol.L, Symbol.R, Symbol.R, Symbol.R, Symbol.L, Symbol.R] n) := by
  rw [isShiftMaximal_misiurewiczSeq_iff (by decide) (by decide) rfl rfl
    isShiftMaximal_periodicSeq_RLRRRLRC]
  exact fun hnb ↦ not_kneadingLe_of_kneadingLt
    (kneadingLt_constRSeq_of_RL (by decide) (by decide))
    (hnb [Symbol.R, Symbol.L, Symbol.R] (by decide) (by decide)
      ⟨[Symbol.R, Symbol.L, Symbol.R, Symbol.R], rfl⟩ ⟨[Symbol.R, Symbol.L, Symbol.R], rfl⟩)

/-! ### 4. Concrete Witnesses -/

/-- `Dynamics.tentMap` is strictly increasing on $(-\infty, 1 / 2]$. -/
theorem strictMonoOn_tentMap_Iic : StrictMonoOn Dynamics.tentMap (Set.Iic (1 / 2 : ℝ)) := by
  intro x hx y hy hxy; have hx' : x ≤ 1 / 2 := hx; have hy' : y ≤ 1 / 2 := hy
  rw [Dynamics.tentMap_apply, Dynamics.tentMap_apply,
    abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]; linarith

/-- `Dynamics.tentMap` is strictly decreasing on $[1 / 2, \infty)$. -/
theorem strictAntiOn_tentMap_Ici : StrictAntiOn Dynamics.tentMap (Set.Ici (1 / 2 : ℝ)) := by
  intro x hx y hy hxy; have hx' : 1 / 2 ≤ x := hx; have hy' : 1 / 2 ≤ y := hy
  rw [Dynamics.tentMap_apply, Dynamics.tentMap_apply,
    abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]; linarith

/-- The kneading invariant of `Dynamics.tentMap` at $c = 1 / 2$ equals $R L^\infty$. -/
theorem kneadingInvariant_tentMap :
    kneadingInvariant Dynamics.tentMap (1 / 2) = tailConstSeq [Symbol.R] Symbol.L := by
  have hiter : ∀ n : ℕ, (Dynamics.tentMap^[n + 2]) (1 / 2) = 0 := fun n ↦ by
    induction n with
    | zero =>
      simp only [Nat.zero_add, Function.iterate_succ_apply, Function.iterate_zero_apply,
        Dynamics.tentMap_half, Dynamics.tentMap_one]
    | succ n ih => rw [Function.iterate_succ_apply', ih, Dynamics.tentMap_zero]
  funext n; cases n with
  | zero =>
    rw [kneadingInvariant_apply, Function.iterate_one, Dynamics.tentMap_half,
      address_of_gt (by norm_num), tailConstSeq_apply_of_lt (by simp)]; rfl
  | succ n =>
    rw [kneadingInvariant_apply, hiter n, address_of_lt (by norm_num),
      tailConstSeq_apply_of_le (by simp)]

/-- The sequence $R L^\infty$ is the maximum element of `(Seq, kneadingLe)`. -/
theorem kneadingLe_tailConstSeq_R_L (s : Seq) :
    kneadingLe s (tailConstSeq [Symbol.R] Symbol.L) := by
  classical
  have hcnt_RL : ∀ k : ℕ, countR (tailConstSeq [Symbol.R] Symbol.L) (k + 1) = 1 := fun k ↦ by
    induction k with
    | zero => simp [countR_succ]
    | succ k ih => rw [countR_succ, ih, tailConstSeq_apply_of_le (by simp)]; simp
  by_cases heq : s = tailConstSeq [Symbol.R] Symbol.L
  · exact Or.inl heq
  · have hex : ∃ n, s n ≠ tailConstSeq [Symbol.R] Symbol.L n := by
      by_contra hall; push Not at hall; exact heq (funext hall)
    have hne := Nat.find_spec hex
    have hpre : ∀ i < Nat.find hex, s i = tailConstSeq [Symbol.R] Symbol.L i := fun i hi ↦ by
      by_contra h'; exact Nat.find_min hex hi h'
    generalize Nat.find hex = n at hne hpre
    cases n with
    | zero =>
      refine Or.inr (kneadingLt_of_even_prefix hpre (by simp) ?_)
      rw [tailConstSeq_apply_of_lt (by simp)] at hne ⊢; exact lt_of_le_of_ne (Symbol.le_R _) hne
    | succ n =>
      refine Or.inr (kneadingLt_of_odd_prefix hpre
        (by rw [countR_congr hpre, hcnt_RL]; exact odd_one) ?_)
      rw [tailConstSeq_apply_of_le (by simp)] at hne ⊢
      exact lt_of_le_of_ne (Symbol.L_le _) hne.symm

/-- The kneading invariant of `Dynamics.tentMap` at $c = 1 / 2$ is shift-maximal. -/
theorem isShiftMaximal_kneadingInvariant_tentMap :
    IsShiftMaximal (kneadingInvariant Dynamics.tentMap (1 / 2)) :=
  isShiftMaximal_kneadingInvariant strictMonoOn_tentMap_Iic strictAntiOn_tentMap_Ici

/-- Negative witness: the sequence $L R^\infty$ is not shift-maximal. -/
theorem not_isShiftMaximal_tailConstSeq_L_R :
    ¬ IsShiftMaximal (tailConstSeq [Symbol.L] Symbol.R) := fun h ↦
  not_kneadingLe_of_kneadingLt
    (kneadingLt_of_even_prefix (n := 0) (fun _ hi ↦ absurd hi (Nat.not_lt_zero _))
      (by simp) (by simp)) (h 1 le_rfl)

/-- Every word $W = R L^{m - 1}$ ($m \ge 2$) has shift-maximal periodic extension $(W C)^\infty$. -/
theorem isShiftMaximal_periodicSeq_R_replicate_L {m : ℕ} (hm : 2 ≤ m) :
    IsShiftMaximal (periodicSeq ((Symbol.R :: List.replicate (m - 1) Symbol.L) ++ [Symbol.C])
      (length_append_singleton_pos _ _)) := by
  set W := Symbol.R :: List.replicate (m - 1) Symbol.L
  have hWlen : W.length = m := by simp [W]; omega
  refine isShiftMaximal_periodicSeq_of_lt _ fun r hr ↦
    Or.inr (kneadingLt_of_even_prefix (n := 0) (fun _ hi ↦ absurd hi (Nat.not_lt_zero _))
      (by simp) ?_)
  rw [shift_iterate, Nat.zero_add, periodicSeq_apply_of_lt r.isLt,
    periodicSeq_append_left _ (by omega)]
  change _ < Symbol.R
  by_cases hrm : r.val < m
  · rw [List.getElem_append_left (by omega)]
    obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r.val ≠ 0); simp [hk, W]
  · have hreq : r.val = m := by
      have := r.isLt; simp only [List.length_append, List.length_singleton, hWlen] at this; omega
    rw [List.getElem_append_right (by omega)]; simp [hreq, hWlen]

/-- Every word $W = R L^{m - 1}$ ($m \ge 2$) satisfies `HasNoDominatingBorder`. -/
theorem hasNoDominatingBorder_R_replicate_L {m : ℕ} (hm : 2 ≤ m) :
    HasNoDominatingBorder (Symbol.R :: List.replicate (m - 1) Symbol.L) := by
  refine hasNoDominatingBorder_of_no_border fun v hv_pos hv_lt hv_suf hv_pre ↦ ?_
  set W := Symbol.R :: List.replicate (m - 1) Symbol.L
  have hWlen : W.length = m := by simp [W]; omega
  have hv_eq := isSuffix_eq_drop hv_suf
  have h0_pre : v[0]'hv_pos = Symbol.R :=
    List.IsPrefix.getElem ((List.prefix_append _ _).trans hv_pre) hv_pos
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : W.length - v.length ≠ 0)
  have hget : W[W.length - v.length]'(by omega) = Symbol.L := by
    simp only [hk, W, List.getElem_cons_succ, List.getElem_replicate]
  have h0_suf : v[0]'hv_pos = Symbol.L :=
    (by congr 1 : v[0]'hv_pos =
      (W.drop (W.length - v.length))[0]'(by rw [List.length_drop]; omega)).trans
      (by rw [List.getElem_drop]; exact hget)
  exact absurd (h0_pre.symm.trans h0_suf) (by decide)

/-- Every word $W = R L^{m - 1}$ ($m \ge 2$) produces shift-maximal Misiurewicz sequences
$M^{(n)}$ for all $n \in \mathbb{N}$. -/
theorem isShiftMaximal_misiurewiczSeq_R_replicate_L {m : ℕ} (hm : 2 ≤ m) (n : ℕ) :
    IsShiftMaximal (misiurewiczSeq (Symbol.R :: List.replicate (m - 1) Symbol.L) n) := by
  set W := Symbol.R :: List.replicate (m - 1) Symbol.L
  have hC : Symbol.C ∉ W := by
    simp only [W, List.mem_cons, List.mem_replicate]
    rintro (h | ⟨_, h⟩) <;> exact absurd h (by decide)
  exact (isShiftMaximal_misiurewiczSeq_iff hC (by simp [W]; omega) rfl (by simp [W])
    (isShiftMaximal_periodicSeq_R_replicate_L hm) n).mpr (hasNoDominatingBorder_R_replicate_L hm)

/-- The period-$3$ saddle-node periodic sequence $(R L C)^\infty$ is shift-maximal. -/
theorem isShiftMaximal_periodicSeq_RLC :
    IsShiftMaximal (periodicSeq ([Symbol.R, Symbol.L] ++ [Symbol.C])
      (length_append_singleton_pos _ _)) :=
  isShiftMaximal_periodicSeq_R_replicate_L (m := 2) le_rfl

/-- The period-$3$ saddle-node word $W = R L$ satisfies `HasNoDominatingBorder`. -/
theorem hasNoDominatingBorder_RL : HasNoDominatingBorder [Symbol.R, Symbol.L] :=
  hasNoDominatingBorder_R_replicate_L (m := 2) le_rfl

/-- The period-$3$ saddle-node Misiurewicz sequences $M^{(n)} = (R L R)^{n + 1} R^\infty$ are
shift-maximal for all $n \in \mathbb{N}$. -/
theorem isShiftMaximal_misiurewiczSeq_RL (n : ℕ) :
    IsShiftMaximal (misiurewiczSeq [Symbol.R, Symbol.L] n) :=
  isShiftMaximal_misiurewiczSeq_R_replicate_L (m := 2) le_rfl n

end Dynamics.Kneading

end
