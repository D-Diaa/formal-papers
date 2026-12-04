module

public import PaperLib.Combinatorics.Words.Period

import Mathlib.Data.Finset.Max
import Mathlib.Data.List.Lex

/-!
# Local Periods, Critical Points, and the Critical Factorisation Theorem

This module develops local periods, minimal repetition words, critical factorisations, and the
Critical Factorisation Theorem of Cesari–Vincent and Duval (with Crochemore–Perrin's
maximal-suffix proof) for finite words `w : List α` over an arbitrary alphabet `α : Type*`.

All theorems are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `List.hasBoundedPeriod_iff_exists_prefix_replicate`,
  `List.isBifixFree_iff_minimalPeriod_eq_length`, `List.minimalPeriod_eq_iff`,
  `List.hasBoundedPeriod_map_iff_of_injOn`, `List.minimalPeriod_map_of_injOn`,
  `List.minimalPeriod_map_of_injective`:
  prefix-replication, unborderedness, minimal-period, and map-invariance bridges with `Period` and
  `Bifix`.
- `List.IsRepetitionWord`, `List.HasLeftOverflow`, `List.HasRightOverflow`,
  `List.isRepetitionWord_reverse_iff`:
  repetition words straddling a cut `p` (`1 ≤ p < w.length`), left/right overflows, and duality
  under word reversal.
- `List.IsLocalPeriod`, `List.isLocalPeriod_iff_take_drop`, `List.localPeriod`,
  `List.localPeriod_le_minimalPeriod`, `List.localPeriod_eq_iff`,
  `List.existsUnique_isRepetitionWord_localPeriod`,
  `List.isBifixFree_of_isRepetitionWord_localPeriod`:
  local periods at `p`, decidable `take`/`drop` characterization, uniqueness and unborderedness of
  the minimal repetition word of length `localPeriod w p`.
- `List.IsCriticalPoint`, `List.criticalPoints`, `List.criticalPointCount`,
  `List.isCriticalPoint_of_both_overflows`, `List.exists_isCriticalPoint_le_minimalPeriod`:
  critical points (`localPeriod w p = minimalPeriod w`), overflow criterion, and the Critical
  Factorisation Theorem asserting a critical point `p ≤ minimalPeriod w` whenever `2 ≤ w.length`.
- Concrete witnesses on `[0, 1, 0]`, `[0, 1, 2]`, `[0, 0]`, and `[0, 0, 1]`.
-/

public section

namespace List

section PeriodBridges

variable {α β : Type*}

private lemma getElem_of_eq_append_left {a b c : List α} (h : a ++ b = c)
    {i : ℕ} (hi : i < a.length) (hc : i < c.length) :
    c[i] = a[i] := by
  subst h; exact getElem_append_left hi

private lemma getElem_of_eq_append_right {a b c : List α} (h : a ++ b = c)
    {i k : ℕ} (hi : i < b.length) (hk : k = a.length + i) (hc : k < c.length) :
    c[k] = b[i] := by
  subst hk; subst h; simp

private lemma getElem_flatten_replicate {n : ℕ} {u : List α} (hu : 0 < u.length)
    {i : ℕ} (hi : i < (replicate n u).flatten.length) :
    (replicate n u).flatten[i] = u[i % u.length]'(Nat.mod_lt i hu) := by
  induction n generalizing i with
  | zero => simp at hi
  | succ n ih =>
    have hrec : (replicate (n + 1) u).flatten = u ++ (replicate n u).flatten := by
      rw [replicate_succ, flatten_cons]
    by_cases hiu : i < u.length
    · rw [getElem_of_eq_append_left hrec.symm hiu hi]; congr 1
      exact (Nat.mod_eq_of_lt hiu).symm
    · have hi_ge : u.length ≤ i := Nat.le_of_not_lt hiu
      have hi' : i - u.length < (replicate n u).flatten.length := by
        have hlen := congrArg length hrec
        rw [length_append] at hlen; omega
      have h1 := getElem_of_eq_append_right hrec.symm hi' (by omega) hi
      have hmod : (i - u.length) % u.length = i % u.length := by
        calc (i - u.length) % u.length
            = ((i - u.length) + u.length) % u.length := (Nat.add_mod_right _ _).symm
          _ = i % u.length := by rw [Nat.sub_add_cancel hi_ge]
      rw [h1, ih hi']; congr 1

/-- A positive integer `p` is a bounded period of `w` iff `1 ≤ p ≤ w.length` and `w` is a prefix
of some iterated replication `(replicate n (w.take p)).flatten`. -/
theorem hasBoundedPeriod_iff_exists_prefix_replicate {w : List α} {p : ℕ} :
    HasBoundedPeriod w p ↔
      1 ≤ p ∧ p ≤ w.length ∧ ∃ n : ℕ, w <+: (replicate n (w.take p)).flatten := by
  constructor
  · intro hp
    refine ⟨hp.pos, hp.le_length, w.length, ?_⟩
    have hulen : (w.take p).length = p := length_take_of_le hp.le_length
    have hlen : w.length ≤ (replicate w.length (w.take p)).flatten.length := by
      rw [length_flatten, map_replicate, sum_replicate, nsmul_eq_mul, Nat.cast_id, hulen]
      exact Nat.le_mul_of_pos_right w.length hp.pos
    rw [prefix_iff_eq_take]
    refine ext_getElem (by rw [length_take, Nat.min_eq_left hlen]) fun i hi₁ hi₂ ↦ ?_
    rw [getElem_take, getElem_flatten_replicate (by rw [hulen]; exact hp.pos)]
    simp only [hulen, getElem_take]
    exact hp.getElem_eq_mod i hi₁
  · rintro ⟨hp1, hplen, n, hpref⟩
    have hulen : (w.take p).length = p := length_take_of_le hplen
    refine hasBoundedPeriod_iff_getElem.mpr ⟨hp1, hplen, fun i hi ↦ ?_⟩
    have hi1 : i < (replicate n (w.take p)).flatten.length :=
      lt_of_lt_of_le (by omega) hpref.length_le
    have hi2 : i + p < (replicate n (w.take p)).flatten.length :=
      lt_of_lt_of_le hi hpref.length_le
    rw [hpref.getElem (by omega), hpref.getElem hi,
      getElem_flatten_replicate (by rw [hulen]; exact hp1) hi1,
      getElem_flatten_replicate (by rw [hulen]; exact hp1) hi2]
    simp only [hulen, Nat.add_mod_right]

/-- A finite word is bifix-free iff its minimal period equals its length. -/
theorem isBifixFree_iff_minimalPeriod_eq_length {w : List α} :
    IsBifixFree w ↔ minimalPeriod w = w.length := by
  by_cases hw : w = []
  · subst hw; simp
  constructor
  · intro hbf
    refine le_antisymm (minimalPeriod_le_length w) ?_
    by_contra hlt
    have hlt' : minimalPeriod w < w.length := Nat.lt_of_not_ge hlt
    have hper := hasBoundedPeriod_minimalPeriod
      ⟨w.length, hasBoundedPeriod_length (length_pos_of_ne_nil hw)⟩
    have htd := (hasBoundedPeriod_iff_take_eq_drop.mp hper).2.2
    have hpos : 0 < w.length - minimalPeriod w := by omega
    have hlt_u : w.length - minimalPeriod w < w.length := by have := hper.pos; omega
    have hu_len : (w.take (w.length - minimalPeriod w)).length = w.length - minimalPeriod w :=
      length_take_of_le (Nat.sub_le _ _)
    have hdrop_eq : w.drop (w.length - (w.take (w.length - minimalPeriod w)).length) =
        w.take (w.length - minimalPeriod w) := by
      rw [hu_len, show w.length - (w.length - minimalPeriod w) = minimalPeriod w by omega, ← htd]
    exact hbf (w.take (w.length - minimalPeriod w))
      (isProperBifix_iff_take_eq_drop.mpr
        ⟨by rw [hu_len]; exact hpos, by rw [hu_len]; exact hlt_u, by rw [hu_len], hdrop_eq⟩)
  · intro hmin u hu
    rcases isProperBifix_iff_take_eq_drop.mp hu with ⟨hpos, hlt, htake, hdrop⟩
    have hp : HasBoundedPeriod w (w.length - u.length) :=
      hasBoundedPeriod_iff_take_eq_drop.mpr ⟨by omega, Nat.sub_le _ _, by
        rw [show w.length - (w.length - u.length) = u.length by omega, htake, hdrop]⟩
    have hle := minimalPeriod_le hp
    omega

/-- Characterization of `minimalPeriod w = d` for nonempty words `w`. -/
theorem minimalPeriod_eq_iff {w : List α} (hw : w ≠ []) {d : ℕ} :
    minimalPeriod w = d ↔
      HasBoundedPeriod w d ∧ ∀ q : ℕ, 1 ≤ q → q < d → ¬ HasBoundedPeriod w q := by
  constructor
  · rintro rfl
    refine ⟨hasBoundedPeriod_minimalPeriod
        ⟨w.length, hasBoundedPeriod_length (length_pos_of_ne_nil hw)⟩,
      fun q _ hq hper ↦ absurd (minimalPeriod_le hper) (not_le_of_gt hq)⟩
  · rintro ⟨hd, hmin⟩
    have hper := hasBoundedPeriod_minimalPeriod ⟨d, hd⟩
    refine le_antisymm (minimalPeriod_le hd) ?_
    by_contra hlt
    exact hmin (minimalPeriod w) hper.pos (Nat.lt_of_not_ge hlt) hper

private lemma hasBoundedPeriod_reverse_iff {w : List α} {p : ℕ} :
    HasBoundedPeriod w.reverse p ↔ HasBoundedPeriod w p :=
  ⟨fun h ↦ by simpa only [reverse_reverse] using h.reverse, HasBoundedPeriod.reverse⟩

private lemma minimalPeriod_reverse (w : List α) :
    minimalPeriod w.reverse = minimalPeriod w := by
  rw [minimalPeriod_def, minimalPeriod_def]
  congr 1; ext p; exact hasBoundedPeriod_reverse_iff

/-- Mapping a word by a function injective on its letters preserves and reflects bounded periods.
-/
lemma hasBoundedPeriod_map_iff_of_injOn {f : α → β} {w : List α} {p : ℕ}
    (hf : Set.InjOn f {a | a ∈ w}) : HasBoundedPeriod (w.map f) p ↔ HasBoundedPeriod w p := by
  simp only [hasBoundedPeriod_iff_getElem, length_map]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  constructor
  · intro h i hi
    have hget := h i hi
    rw [getElem_map, getElem_map] at hget
    exact hf (getElem_mem _) (getElem_mem _) hget
  · intro h i hi
    rw [getElem_map, getElem_map]
    exact congrArg f (h i hi)

/-- Mapping a word by an injective function preserves and reflects bounded periods. -/
lemma hasBoundedPeriod_map_iff_of_injective {f : α → β} (hf : Function.Injective f)
    {w : List α} {p : ℕ} : HasBoundedPeriod (w.map f) p ↔ HasBoundedPeriod w p :=
  hasBoundedPeriod_map_iff_of_injOn hf.injOn

/-- Mapping a word by a function injective on its letters preserves `minimalPeriod`. -/
lemma minimalPeriod_map_of_injOn {f : α → β} {w : List α}
    (hf : Set.InjOn f {a | a ∈ w}) : minimalPeriod (w.map f) = minimalPeriod w := by
  rw [minimalPeriod_def, minimalPeriod_def]
  congr 1; ext p; exact hasBoundedPeriod_map_iff_of_injOn hf

/-- Mapping a word by an injective function preserves `minimalPeriod`. -/
lemma minimalPeriod_map_of_injective {f : α → β} (hf : Function.Injective f)
    (w : List α) : minimalPeriod (w.map f) = minimalPeriod w :=
  minimalPeriod_map_of_injOn hf.injOn

end PeriodBridges

section RepetitionWords

variable {α β : Type*}

/-- A nonempty word `u` is a repetition word at position `p` (`1 ≤ p < w.length`) in `w` if `u`
is suffix-comparable with `w.take p` and prefix-comparable with `w.drop p`. -/
def IsRepetitionWord (w : List α) (p : ℕ) (u : List α) : Prop :=
  1 ≤ p ∧ p < w.length ∧ u ≠ [] ∧
    (u <:+ w.take p ∨ w.take p <:+ u) ∧ (u <+: w.drop p ∨ w.drop p <+: u)

/-- Definitional equation for `List.IsRepetitionWord`. -/
lemma isRepetitionWord_def (w : List α) (p : ℕ) (u : List α) :
    IsRepetitionWord w p u =
      (1 ≤ p ∧ p < w.length ∧ u ≠ [] ∧
        (u <:+ w.take p ∨ w.take p <:+ u) ∧ (u <+: w.drop p ∨ w.drop p <+: u)) :=
  (rfl)

/-- Equivalence characterization of `List.IsRepetitionWord`. -/
@[simp, grind =] lemma isRepetitionWord_iff {w : List α} {p : ℕ} {u : List α} :
    IsRepetitionWord w p u ↔
      1 ≤ p ∧ p < w.length ∧ u ≠ [] ∧
        (u <:+ w.take p ∨ w.take p <:+ u) ∧ (u <+: w.drop p ∨ w.drop p <+: u) :=
  Iff.rfl

/-- Every repetition word occurs at a strictly positive cut `0 < p`. -/
lemma IsRepetitionWord.pos {w : List α} {p : ℕ} {u : List α} (h : IsRepetitionWord w p u) :
    0 < p := h.1

/-- Every repetition word occurs at a cut `p < w.length`. -/
lemma IsRepetitionWord.lt_length {w : List α} {p : ℕ} {u : List α} (h : IsRepetitionWord w p u) :
    p < w.length := h.2.1

/-- Every repetition word is nonempty. -/
lemma IsRepetitionWord.ne_nil {w : List α} {p : ℕ} {u : List α} (h : IsRepetitionWord w p u) :
    u ≠ [] := h.2.2.1

/-- Every repetition word has strictly positive length. -/
lemma IsRepetitionWord.length_pos {w : List α} {p : ℕ} {u : List α}
    (h : IsRepetitionWord w p u) : 0 < u.length :=
  length_pos_of_ne_nil h.ne_nil

/-- A repetition word at `p` is suffix-comparable with `w.take p`. -/
lemma IsRepetitionWord.suffix_comp {w : List α} {p : ℕ} {u : List α}
    (h : IsRepetitionWord w p u) : u <:+ w.take p ∨ w.take p <:+ u :=
  h.2.2.2.1

/-- A repetition word at `p` is prefix-comparable with `w.drop p`. -/
lemma IsRepetitionWord.prefix_comp {w : List α} {p : ℕ} {u : List α}
    (h : IsRepetitionWord w p u) : u <+: w.drop p ∨ w.drop p <+: u :=
  h.2.2.2.2

private lemma take_reverse_sub (w : List α) (p : ℕ) :
    w.reverse.take (w.length - p) = (w.drop p).reverse := by
  have hlen : (w.drop p).reverse.length = w.length - p := by simp [length_reverse, length_drop]
  conv_lhs => rhs; rw [← take_append_drop p w, reverse_append]
  rw [← hlen, take_left]

private lemma drop_reverse_sub (w : List α) (p : ℕ) :
    w.reverse.drop (w.length - p) = (w.take p).reverse := by
  have hlen : (w.drop p).reverse.length = w.length - p := by simp [length_reverse, length_drop]
  conv_lhs => rhs; rw [← take_append_drop p w, reverse_append]
  rw [← hlen, drop_left]

/-- Reversal sends a repetition word `u` at cut `p` in `w` to `u.reverse` at cut `w.length - p`
in `w.reverse`. -/
lemma IsRepetitionWord.reverse {w : List α} {p : ℕ} {u : List α}
    (h : IsRepetitionWord w p u) :
    IsRepetitionWord w.reverse (w.length - p) u.reverse := by
  refine ⟨by have := h.lt_length; omega,
    by rw [length_reverse]; have := h.pos; have := h.lt_length; omega,
    reverse_ne_nil_iff.mpr h.ne_nil, ?_, ?_⟩
  · rw [take_reverse_sub w p]
    exact h.prefix_comp.imp (fun hx ↦ reverse_suffix.mpr hx) (fun hx ↦ reverse_suffix.mpr hx)
  · rw [drop_reverse_sub w p]
    exact h.suffix_comp.imp (fun hx ↦ reverse_prefix.mpr hx) (fun hx ↦ reverse_prefix.mpr hx)

/-- Duality of repetition words under word reversal. -/
lemma isRepetitionWord_reverse_iff {w : List α} {p : ℕ} {u : List α} :
    IsRepetitionWord w.reverse (w.length - p) u.reverse ↔ IsRepetitionWord w p u := by
  refine ⟨fun h ↦ ?_, IsRepetitionWord.reverse⟩
  have h1 : 1 ≤ w.length - p := h.pos
  have h2 : w.length - p < w.reverse.length := h.lt_length
  rw [length_reverse] at h2
  have hsub : w.reverse.length - (w.length - p) = p := by rw [length_reverse]; omega
  have hrev := h.reverse
  rwa [reverse_reverse, reverse_reverse, hsub] at hrev

private lemma isPrefix_map_iff_of_injective {f : α → β} (hf : Function.Injective f)
    {a b : List α} : a.map f <+: b.map f ↔ a <+: b := by
  refine ⟨fun ⟨r, hr⟩ ↦ ?_, fun h ↦ h.map f⟩
  have htake : (b.map f).take a.length = a.map f := by
    rw [← hr, ← length_map (f := f) (as := a), take_left]
  rw [← map_take] at htake
  exact (map_injective_iff.mpr hf htake) ▸ take_prefix a.length b

private lemma isSuffix_map_iff_of_injective {f : α → β} (hf : Function.Injective f)
    {a b : List α} : a.map f <:+ b.map f ↔ a <:+ b := by
  rw [← reverse_prefix, ← reverse_prefix, ← map_reverse, ← map_reverse]
  exact isPrefix_map_iff_of_injective hf

/-- Letterwise mapping by an arbitrary function preserves repetition words. -/
lemma IsRepetitionWord.map {f : α → β} {w : List α} {p : ℕ} {u : List α}
    (h : IsRepetitionWord w p u) : IsRepetitionWord (w.map f) p (u.map f) :=
  ⟨h.pos, by rw [length_map]; exact h.lt_length, mt map_eq_nil_iff.mp h.ne_nil,
    by rw [← map_take]; exact h.suffix_comp.imp (fun hx ↦ hx.map f) (fun hx ↦ hx.map f),
    by rw [← map_drop]; exact h.prefix_comp.imp (fun hx ↦ hx.map f) (fun hx ↦ hx.map f)⟩

/-- Letterwise mapping by an injective function preserves and reflects repetition words. -/
lemma isRepetitionWord_map_iff_of_injective {f : α → β} (hf : Function.Injective f)
    {w : List α} {p : ℕ} {u : List α} :
    IsRepetitionWord (w.map f) p (u.map f) ↔ IsRepetitionWord w p u := by
  simp only [isRepetitionWord_iff, length_map, ne_eq, map_eq_nil_iff, ← map_take, ← map_drop,
    isSuffix_map_iff_of_injective hf, isPrefix_map_iff_of_injective hf]

/-- Letterwise mapping by an injective function preserves repetition words. -/
lemma IsRepetitionWord.map_of_injective {f : α → β} (hf : Function.Injective f)
    {w : List α} {p : ℕ} {u : List α} (h : IsRepetitionWord w p u) :
    IsRepetitionWord (w.map f) p (u.map f) :=
  (isRepetitionWord_map_iff_of_injective hf).mpr h

/-- A repetition word `u` at `p` has left overflow if it strictly overflows `w.take p` to the
left (`p < u.length`). -/
def HasLeftOverflow (_w : List α) (p : ℕ) (u : List α) : Prop := p < u.length

/-- Definitional equation for `List.HasLeftOverflow`. -/
lemma hasLeftOverflow_def (w : List α) (p : ℕ) (u : List α) :
    HasLeftOverflow w p u = (p < u.length) := (rfl)

/-- Equivalence characterization of `List.HasLeftOverflow`. -/
@[simp, grind =] lemma hasLeftOverflow_iff {w : List α} {p : ℕ} {u : List α} :
    HasLeftOverflow w p u ↔ p < u.length := Iff.rfl

/-- Characterization of left overflow via `(w.take p).length` whenever `p ≤ w.length`. -/
lemma hasLeftOverflow_iff_length_take {w : List α} {p : ℕ} (hp : p ≤ w.length) (u : List α) :
    HasLeftOverflow w p u ↔ (w.take p).length < u.length := by
  rw [hasLeftOverflow_iff, length_take_of_le hp]

/-- A repetition word `u` at `p` has right overflow if it strictly overflows `w.drop p` to the
right (`w.length - p < u.length`). -/
def HasRightOverflow (w : List α) (p : ℕ) (u : List α) : Prop := w.length - p < u.length

/-- Definitional equation for `List.HasRightOverflow`. -/
lemma hasRightOverflow_def (w : List α) (p : ℕ) (u : List α) :
    HasRightOverflow w p u = (w.length - p < u.length) := (rfl)

/-- Equivalence characterization of `List.HasRightOverflow`. -/
@[simp, grind =] lemma hasRightOverflow_iff {w : List α} {p : ℕ} {u : List α} :
    HasRightOverflow w p u ↔ w.length - p < u.length := Iff.rfl

/-- Characterization of right overflow via `(w.drop p).length`. -/
lemma hasRightOverflow_iff_length_drop (w : List α) (p : ℕ) (u : List α) :
    HasRightOverflow w p u ↔ (w.drop p).length < u.length := by
  rw [hasRightOverflow_iff, length_drop]

/-- Reversal turns right overflow at `p` into left overflow at `w.length - p`. -/
lemma hasLeftOverflow_reverse_iff (w : List α) (p : ℕ) (u : List α) :
    HasLeftOverflow w.reverse (w.length - p) u.reverse ↔ HasRightOverflow w p u := by
  simp only [hasLeftOverflow_iff, hasRightOverflow_iff, length_reverse]

/-- Reversal turns left overflow at `p` (`p ≤ w.length`) into right overflow at `w.length - p`. -/
lemma hasRightOverflow_reverse_iff {w : List α} {p : ℕ} (hp : p ≤ w.length) (u : List α) :
    HasRightOverflow w.reverse (w.length - p) u.reverse ↔ HasLeftOverflow w p u := by
  simp only [hasRightOverflow_iff, hasLeftOverflow_iff, length_reverse]
  rw [show w.length - (w.length - p) = p by omega]

end RepetitionWords

section LocalPeriods

variable {α β : Type*}

/-- A positive integer `d` is a local period of `w` at cut `p` if there exists a repetition word
of length `d` at `p`. -/
def IsLocalPeriod (w : List α) (p d : ℕ) : Prop :=
  ∃ u : List α, u.length = d ∧ IsRepetitionWord w p u

/-- Definitional equation for `List.IsLocalPeriod`. -/
lemma isLocalPeriod_def (w : List α) (p d : ℕ) :
    IsLocalPeriod w p d = ∃ u : List α, u.length = d ∧ IsRepetitionWord w p u := (rfl)

/-- Equivalence characterization of `List.IsLocalPeriod`. -/
@[simp, grind =] lemma isLocalPeriod_iff {w : List α} {p d : ℕ} :
    IsLocalPeriod w p d ↔ ∃ u : List α, u.length = d ∧ IsRepetitionWord w p u := Iff.rfl

/-- Every local period is strictly positive. -/
lemma IsLocalPeriod.pos {w : List α} {p d : ℕ} (h : IsLocalPeriod w p d) : 0 < d := by
  rcases h with ⟨u, rfl, hu⟩; exact hu.length_pos

/-- Decidable `take`/`drop` characterization of `IsLocalPeriod w p d` for `1 ≤ p < w.length` and
`1 ≤ d ≤ w.length`: two length-`d` windows aligned at `p` agree on their overlap. -/
theorem isLocalPeriod_iff_take_drop {w : List α} {p d : ℕ}
    (hp1 : 1 ≤ p) (hp2 : p < w.length) (hd1 : 1 ≤ d) (hd2 : d ≤ w.length) :
    IsLocalPeriod w p d ↔
      ((w.take p).drop (p - d)).take (w.length - p - (d - p)) =
        ((w.drop p).take d).drop (d - p) := by
  have hlen_l : (((w.take p).drop (p - d)).take (w.length - p - (d - p))).length =
      min d (w.length - p) - (d - p) := by
    simp only [length_take, length_drop, Nat.min_eq_left hp2.le]; omega
  have hlen_r : (((w.drop p).take d).drop (d - p)).length = min d (w.length - p) - (d - p) := by
    simp only [length_drop, length_take]
  constructor
  · rintro ⟨u, hu_len, hu⟩
    refine ext_getElem (hlen_l.trans hlen_r.symm) fun j hj1 hj2 ↦ ?_
    rw [hlen_l] at hj1
    have hj_dp : j + (d - p) < min d (w.length - p) := by omega
    rw [getElem_take, getElem_drop, getElem_take, getElem_drop, getElem_take, getElem_drop]
    have hu_r : u[d - p + j]'(by omega) = w[p + (d - p + j)]'(by omega) := by
      rcases hu.prefix_comp with hpre | hpre
      · have h1 := hpre.getElem (i := d - p + j) (by omega)
        rw [getElem_drop] at h1; exact h1
      · have h1 := hpre.getElem (i := d - p + j) (by simp only [length_drop]; omega)
        rw [getElem_drop] at h1; exact h1.symm
    have hu_l : u[d - p + j]'(by omega) = w[(p - d) + j]'(by omega) := by
      rcases hu.suffix_comp with ⟨l, hl⟩ | ⟨l, hl⟩
      · have hll_eq := congrArg length hl
        simp only [length_append, length_take, Nat.min_eq_left hp2.le, hu_len] at hll_eq
        have hdp : d - p = 0 := by omega
        have hu1 : u[d - p + j]'(by omega) = (w.take p)[p - d + j]'(by
            rw [length_take_of_le hp2.le]; omega) :=
          (getElem_of_eq_append_right hl (by omega) (by omega)
            (by rw [length_take_of_le hp2.le]; omega)).symm
        rw [getElem_take] at hu1; exact hu1
      · have hll_eq := congrArg length hl
        simp only [length_append, length_take, Nat.min_eq_left hp2.le, hu_len] at hll_eq
        have hpd : p - d = 0 := by omega
        have hw1 : u[d - p + j]'(by omega) = (w.take p)[j]'(by
            rw [length_take_of_le hp2.le]; omega) :=
          getElem_of_eq_append_right hl (by rw [length_take_of_le hp2.le]; omega) (by omega)
            (by omega)
        rw [getElem_take] at hw1; simpa only [hpd, Nat.zero_add] using hw1
    exact hu_l.symm.trans hu_r
  · intro heq
    by_cases hdp : d ≤ p
    · refine ⟨(w.take p).drop (p - d), by simp [length_drop, length_take]; omega,
        hp1, hp2, ?_, Or.inl (drop_suffix _ _), ?_⟩
      · exact ne_nil_of_length_pos (by simp [length_drop, length_take]; omega)
      · have hzero : d - p = 0 := Nat.sub_eq_zero_of_le hdp
        rw [hzero, Nat.sub_zero, drop_zero] at heq
        by_cases hdw : d ≤ w.length - p
        · left
          have htk : ((w.take p).drop (p - d)).take (w.length - p) = (w.take p).drop (p - d) :=
            take_of_length_le (by simp [length_drop, length_take]; omega)
          rw [htk] at heq; rw [heq]; exact take_prefix d (w.drop p)
        · right
          have htk : (w.drop p).take d = w.drop p :=
            take_of_length_le (by rw [length_drop]; omega)
          rw [htk] at heq; rw [← heq]; exact take_prefix _ _
    · have hpd : p < d := Nat.lt_of_not_ge hdp
      by_cases hdw : d ≤ w.length - p
      · refine ⟨(w.drop p).take d, by simp [length_take, length_drop]; omega,
          hp1, hp2, ?_, Or.inr ?_, Or.inl (take_prefix _ _)⟩
        · exact ne_nil_of_length_pos (by simp [length_take, length_drop]; omega)
        · have hsub : p - d = 0 := Nat.sub_eq_zero_of_le hpd.le
          rw [hsub, drop_zero] at heq
          have htk : (w.take p).take (w.length - p - (d - p)) = w.take p :=
            take_of_length_le (by rw [length_take]; omega)
          rw [htk] at heq; rw [heq]; exact drop_suffix _ _
      · have hwd : w.length - p < d := Nat.lt_of_not_ge hdw
        let u := w.drop p ++ (w.take p).drop (w.length - d)
        have hu_eq : w.drop p ++ (w.take p).drop (w.length - d) = u := rfl
        have hlen_u : u.length = d := by
          simp only [u, length_append, length_drop, length_take]; omega
        refine ⟨u, hlen_u, hp1, hp2, ne_nil_of_length_pos (by omega), Or.inr ?_,
          Or.inr ⟨(w.take p).drop (w.length - d), rfl⟩⟩
        have hdrop_u : u.drop (d - p) = w.take p := by
          refine ext_getElem (by simp only [length_drop, hlen_u, length_take]; omega)
            fun k hk1 hk2 ↦ ?_
          rw [length_take, Nat.min_eq_left hp2.le] at hk2
          rw [getElem_drop, getElem_take]
          by_cases hk_lt : (d - p) + k < w.length - p
          · have h1 : u[d - p + k]'(by omega) =
                (w.drop p)[d - p + k]'(by rw [length_drop]; exact hk_lt) :=
              getElem_of_eq_append_left hu_eq (by rw [length_drop]; exact hk_lt)
                (by rw [hlen_u]; omega)
            have hk_sub : k < w.length - d := by omega
            have hget := congrArg (fun s : List α ↦ s[k]?) heq
            have hi1 : k < (((w.take p).drop (p - d)).take (w.length - p - (d - p))).length := by
              rw [hlen_l]; omega
            have hi2 : k < (((w.drop p).take d).drop (d - p)).length := by
              rw [hlen_r]; omega
            rw [getElem?_eq_getElem hi1, getElem?_eq_getElem hi2, Option.some.injEq,
              getElem_take, getElem_drop, getElem_take, getElem_drop] at hget
            simp only [show p - d = 0 by omega, Nat.zero_add, getElem_take] at hget
            exact h1.trans hget.symm
          · have hge : (w.drop p).length ≤ (d - p) + k := by rw [length_drop]; omega
            have hright := getElem_of_eq_append_right hu_eq
              (i := (d - p) + k - (w.drop p).length) (k := (d - p) + k)
              (by simp only [length_drop, length_take]; omega)
              (by rw [length_drop]; omega) (by rw [hlen_u]; omega)
            rw [hright, getElem_drop, getElem_take]
            congr 1; rw [length_drop]; omega
        exact hdrop_u ▸ drop_suffix (d - p) u

/-- Any bounded period `d` of `w` is a local period at every internal cut `1 ≤ p < w.length`. -/
lemma isLocalPeriod_of_hasBoundedPeriod {w : List α} {p d : ℕ}
    (hp1 : 1 ≤ p) (hp2 : p < w.length) (hd : HasBoundedPeriod w d) : IsLocalPeriod w p d := by
  rw [isLocalPeriod_iff_take_drop hp1 hp2 hd.pos hd.le_length]
  have hlen_l : (((w.take p).drop (p - d)).take (w.length - p - (d - p))).length =
      min d (w.length - p) - (d - p) := by
    simp only [length_take, length_drop, Nat.min_eq_left hp2.le]; omega
  have hlen_r : (((w.drop p).take d).drop (d - p)).length = min d (w.length - p) - (d - p) := by
    simp only [length_drop, length_take]
  refine ext_getElem (hlen_l.trans hlen_r.symm) fun j hj1 hj2 ↦ ?_
  rw [hlen_l] at hj1
  rw [getElem_take, getElem_drop, getElem_take, getElem_drop, getElem_take, getElem_drop]
  by_cases hdp : d ≤ p
  · have h1 : d - p = 0 := Nat.sub_eq_zero_of_le hdp
    have hidx : (p - d) + j + d = p + ((d - p) + j) := by omega
    simpa only [hidx] using hd.getElem_eq_add (i := (p - d) + j) (by omega)
  · have h1 : p - d = 0 := Nat.sub_eq_zero_of_le (le_of_not_ge hdp)
    have hidx : j + d = p + ((d - p) + j) := by omega
    simpa only [h1, Nat.zero_add, hidx] using hd.getElem_eq_add (i := j) (by omega)

/-- The minimal period of `w` is a local period at every cut `1 ≤ p < w.length`. -/
theorem isLocalPeriod_minimalPeriod {w : List α} {p : ℕ}
    (hp1 : 1 ≤ p) (hp2 : p < w.length) : IsLocalPeriod w p (minimalPeriod w) :=
  isLocalPeriod_of_hasBoundedPeriod hp1 hp2
    (hasBoundedPeriod_minimalPeriod ⟨w.length, hasBoundedPeriod_length (by omega)⟩)

/-- The local period of `w` at cut `p` (taking value `0` outside `1 ≤ p < w.length`). -/
noncomputable def localPeriod (w : List α) (p : ℕ) : ℕ := sInf {d : ℕ | IsLocalPeriod w p d}

/-- Definitional equation for `List.localPeriod`. -/
lemma localPeriod_def (w : List α) (p : ℕ) :
    localPeriod w p = sInf {d : ℕ | IsLocalPeriod w p d} := (rfl)

/-- At every internal cut `1 ≤ p < w.length`, `localPeriod w p` is indeed a local period. -/
theorem isLocalPeriod_localPeriod {w : List α} {p : ℕ} (hp1 : 1 ≤ p) (hp2 : p < w.length) :
    IsLocalPeriod w p (localPeriod w p) := by
  rw [localPeriod_def]
  exact Nat.sInf_mem (show {d : ℕ | IsLocalPeriod w p d}.Nonempty from
    ⟨minimalPeriod w, isLocalPeriod_minimalPeriod hp1 hp2⟩)

/-- At every internal cut `1 ≤ p < w.length`, `0 < localPeriod w p`. -/
lemma localPeriod_pos {w : List α} {p : ℕ} (hp1 : 1 ≤ p) (hp2 : p < w.length) :
    0 < localPeriod w p :=
  (isLocalPeriod_localPeriod hp1 hp2).pos

/-- Every local period at `p` is at least `localPeriod w p`. -/
lemma localPeriod_le {w : List α} {p d : ℕ} (h : IsLocalPeriod w p d) : localPeriod w p ≤ d :=
  Nat.sInf_le h

/-- At every internal cut `1 ≤ p < w.length`, `localPeriod w p ≤ minimalPeriod w`. -/
theorem localPeriod_le_minimalPeriod {w : List α} {p : ℕ} (hp1 : 1 ≤ p) (hp2 : p < w.length) :
    localPeriod w p ≤ minimalPeriod w :=
  localPeriod_le (isLocalPeriod_minimalPeriod hp1 hp2)

/-- Characterization of `localPeriod w p = d` at an internal cut `1 ≤ p < w.length`. -/
theorem localPeriod_eq_iff {w : List α} {p d : ℕ} (hp1 : 1 ≤ p) (hp2 : p < w.length) :
    localPeriod w p = d ↔
      IsLocalPeriod w p d ∧ ∀ q : ℕ, 1 ≤ q → q < d → ¬ IsLocalPeriod w p q := by
  constructor
  · rintro rfl
    exact ⟨isLocalPeriod_localPeriod hp1 hp2,
      fun q _ hq hloc ↦ absurd (localPeriod_le hloc) (not_le_of_gt hq)⟩
  · rintro ⟨hd, hmin⟩
    have hloc := isLocalPeriod_localPeriod hp1 hp2
    refine le_antisymm (localPeriod_le hd) ?_
    by_contra hlt
    exact hmin (localPeriod w p) hloc.pos (Nat.lt_of_not_ge hlt) hloc

private lemma isLocalPeriod_reverse_iff {w : List α} {p d : ℕ} :
    IsLocalPeriod w.reverse (w.length - p) d ↔ IsLocalPeriod w p d := by
  constructor
  · rintro ⟨u, hu_len, hu⟩
    refine ⟨u.reverse, by rw [length_reverse, hu_len], isRepetitionWord_reverse_iff.mp ?_⟩
    simpa only [reverse_reverse] using hu
  · rintro ⟨u, hu_len, hu⟩
    exact ⟨u.reverse, by rw [length_reverse, hu_len], hu.reverse⟩

/-- Reversal symmetry of local periods:
`localPeriod w.reverse (w.length - p) = localPeriod w p`. -/
theorem localPeriod_reverse (w : List α) (p : ℕ) :
    localPeriod w.reverse (w.length - p) = localPeriod w p := by
  rw [localPeriod_def, localPeriod_def]
  congr 1; ext d; exact isLocalPeriod_reverse_iff

private lemma isLocalPeriod_map_iff_of_injOn {f : α → β} {w : List α} {p d : ℕ}
    (hf : Set.InjOn f {a | a ∈ w}) :
    IsLocalPeriod (w.map f) p d ↔ IsLocalPeriod w p d := by
  constructor
  · intro hd
    have hd_pos : 0 < d := hd.pos
    rcases hd with ⟨u', rfl, hu'⟩
    have hp1 : 1 ≤ p := hu'.pos
    have hp2 : p < w.length := by rw [← length_map (f := f)]; exact hu'.lt_length
    by_cases hdw : u'.length ≤ w.length
    · have hu'_loc : IsLocalPeriod (w.map f) p u'.length := ⟨u', rfl, hu'⟩
      rw [isLocalPeriod_iff_take_drop hp1 (by rw [length_map]; exact hp2) hd_pos
        (by rw [length_map]; exact hdw)] at hu'_loc
      rw [isLocalPeriod_iff_take_drop hp1 hp2 hd_pos hdw]
      simp only [length_map, ← map_take, ← map_drop] at hu'_loc
      refine ext_getElem ?_ fun k hk1 hk2 ↦ ?_
      · have := congrArg length hu'_loc; simpa only [length_map] using this
      · have hget := congrArg (fun s : List β ↦ s[k]?) hu'_loc
        rw [getElem?_eq_getElem (by simpa only [length_map] using hk1),
          getElem?_eq_getElem (by simpa only [length_map] using hk2),
          Option.some.injEq, getElem_map, getElem_map] at hget
        exact hf (mem_of_mem_take (mem_of_mem_drop (mem_of_mem_take (getElem_mem hk1))))
          (mem_of_mem_drop (mem_of_mem_take (mem_of_mem_drop (getElem_mem hk2)))) hget
    · have hwd : w.length < u'.length := Nat.lt_of_not_ge hdw
      let a₀ := w[0]'(by omega)
      let u := w.drop p ++ replicate (u'.length - w.length) a₀ ++ w.take p
      refine ⟨u, by simp only [u, length_append, length_drop, length_replicate,
        length_take, Nat.min_eq_left hp2.le]; omega, hp1, hp2, ?_, Or.inr ?_, Or.inr ?_⟩
      · exact ne_nil_of_length_pos (by simp only [u, length_append, length_drop,
          length_replicate, length_take, Nat.min_eq_left hp2.le]; omega)
      · exact ⟨w.drop p ++ replicate (u'.length - w.length) a₀, rfl⟩
      · exact ⟨replicate (u'.length - w.length) a₀ ++ w.take p, by simp only [u, append_assoc]⟩
  · rintro ⟨u, rfl, hu⟩
    exact ⟨u.map f, length_map (f := f), hu.map⟩

/-- Mapping a word by a function injective on its letters preserves `localPeriod`. -/
lemma localPeriod_map_of_injOn {f : α → β} {w : List α} (p : ℕ)
    (hf : Set.InjOn f {a | a ∈ w}) : localPeriod (w.map f) p = localPeriod w p := by
  rw [localPeriod_def, localPeriod_def]
  congr 1; ext d; exact isLocalPeriod_map_iff_of_injOn hf

/-- Mapping a word by an injective function preserves `localPeriod`. -/
lemma localPeriod_map_of_injective {f : α → β} (hf : Function.Injective f)
    (w : List α) (p : ℕ) : localPeriod (w.map f) p = localPeriod w p :=
  localPeriod_map_of_injOn p hf.injOn

/-- Existence of a minimal repetition word of length `localPeriod w p`. -/
lemma exists_isRepetitionWord_localPeriod {w : List α} {p : ℕ}
    (hp1 : 1 ≤ p) (hp2 : p < w.length) :
    ∃ u : List α, u.length = localPeriod w p ∧ IsRepetitionWord w p u :=
  isLocalPeriod_localPeriod hp1 hp2

/-- Uniqueness of repetition words of given length `d ≤ w.length` at cut `p`. -/
theorem eq_of_isRepetitionWord_of_length_eq {w : List α} {p : ℕ} {u v : List α}
    (hu : IsRepetitionWord w p u) (hv : IsRepetitionWord w p v)
    (hlen : u.length = v.length) (hle : u.length ≤ w.length) : u = v := by
  have hp2 : p < w.length := hu.lt_length
  by_cases hup : u.length ≤ p
  · have hus : u <:+ w.take p := by
      rcases hu.suffix_comp with h | h
      · exact h
      · have := h.length_le; rw [length_take_of_le hp2.le] at this
        exact (h.eq_of_length (by rw [length_take_of_le hp2.le]; omega)) ▸ suffix_rfl
    have hvs : v <:+ w.take p := by
      rcases hv.suffix_comp with h | h
      · exact h
      · have := h.length_le; rw [length_take_of_le hp2.le] at this
        exact (h.eq_of_length (by rw [length_take_of_le hp2.le]; omega)) ▸ suffix_rfl
    rcases hus with ⟨l₁, hl₁⟩
    rcases hvs with ⟨l₂, hl₂⟩
    have hl₁_len : l₁.length = p - u.length := by
      have := congrArg length hl₁; simp only [length_append, length_take_of_le hp2.le] at this
      omega
    have hl₂_len : l₂.length = p - u.length := by
      have := congrArg length hl₂; simp only [length_append, length_take_of_le hp2.le] at this
      omega
    have h1 : (w.take p).drop (p - u.length) = u := by rw [← hl₁, ← hl₁_len, drop_left]
    have h2 : (w.take p).drop (p - u.length) = v := by rw [← hl₂, ← hl₂_len, drop_left]
    exact h1.symm.trans h2
  · have hpu : p < u.length := Nat.lt_of_not_ge hup
    by_cases hud : u.length ≤ w.length - p
    · have hupre : u <+: w.drop p := by
        rcases hu.prefix_comp with h | h
        · exact h
        · have := h.length_le; rw [length_drop] at this
          exact (h.eq_of_length (by rw [length_drop]; omega)) ▸ prefix_rfl
      have hvpre : v <+: w.drop p := by
        rcases hv.prefix_comp with h | h
        · exact h
        · have := h.length_le; rw [length_drop] at this
          exact (h.eq_of_length (by rw [length_drop]; omega)) ▸ prefix_rfl
      rcases hupre with ⟨r₁, hr₁⟩
      rcases hvpre with ⟨r₂, hr₂⟩
      have h1 : (w.drop p).take u.length = u := by rw [← hr₁, take_left]
      have h2 : (w.drop p).take u.length = v := by rw [← hr₂, hlen, take_left]
      exact h1.symm.trans h2
    · have hdw : w.length - p < u.length := Nat.lt_of_not_ge hud
      have hus : w.take p <:+ u := by
        rcases hu.suffix_comp with h | h
        · exfalso; have := h.length_le; rw [length_take_of_le hp2.le] at this; omega
        · exact h
      have hvs : w.take p <:+ v := by
        rcases hv.suffix_comp with h | h
        · exfalso; have := h.length_le; rw [length_take_of_le hp2.le] at this; omega
        · exact h
      have hupre : w.drop p <+: u := by
        rcases hu.prefix_comp with h | h
        · exfalso; have := h.length_le; rw [length_drop] at this; omega
        · exact h
      have hvpre : w.drop p <+: v := by
        rcases hv.prefix_comp with h | h
        · exfalso; have := h.length_le; rw [length_drop] at this; omega
        · exact h
      refine ext_getElem hlen fun i hi₁ hi₂ ↦ ?_
      by_cases hi_r : i < w.length - p
      · have h1 := hupre.getElem (by rw [length_drop]; exact hi_r)
        have h2 := hvpre.getElem (by rw [length_drop]; exact hi_r)
        exact h1.symm.trans h2
      · have hi_s : u.length - p ≤ i := by omega
        rcases hus with ⟨l₁, hl₁⟩
        rcases hvs with ⟨l₂, hl₂⟩
        have hl₁_len : l₁.length = u.length - p := by
          have := congrArg length hl₁; simp only [length_append, length_take_of_le hp2.le] at this
          omega
        have hl₂_len : l₂.length = u.length - p := by
          have := congrArg length hl₂; simp only [length_append, length_take_of_le hp2.le] at this
          omega
        have h1 : u[i] = (w.take p)[i - (u.length - p)]'(by
            rw [length_take_of_le hp2.le]; omega) :=
          getElem_of_eq_append_right hl₁ (by rw [length_take_of_le hp2.le]; omega) (by omega) hi₁
        have h2 : v[i] = (w.take p)[i - (u.length - p)]'(by
            rw [length_take_of_le hp2.le]; omega) :=
          getElem_of_eq_append_right hl₂ (by rw [length_take_of_le hp2.le]; omega) (by omega) hi₂
        exact h1.trans h2.symm

/-- Unique existence of the minimal repetition word at any internal cut `1 ≤ p < w.length`. -/
theorem existsUnique_isRepetitionWord_localPeriod {w : List α} {p : ℕ}
    (hp1 : 1 ≤ p) (hp2 : p < w.length) :
    ∃! u : List α, u.length = localPeriod w p ∧ IsRepetitionWord w p u := by
  obtain ⟨u, hu_len, hu⟩ := exists_isRepetitionWord_localPeriod hp1 hp2
  refine ⟨u, ⟨hu_len, hu⟩, fun v ⟨hv_len, hv⟩ ↦ ?_⟩
  exact eq_of_isRepetitionWord_of_length_eq hv hu (hv_len.trans hu_len.symm)
    (hv_len ▸ (localPeriod_le_minimalPeriod hp1 hp2).trans (minimalPeriod_le_length w))

private lemma isSuffix_of_isSuffix_of_length_le {a b c : List α}
    (ha : a <:+ c) (hb : b <:+ c) (hle : a.length ≤ b.length) : a <:+ b := by
  rcases ha with ⟨la, hla⟩
  rcases hb with ⟨lb, hlb⟩
  have hlen : lb.length ≤ la.length := by
    have h1 := congrArg length hla; have h2 := congrArg length hlb
    simp only [length_append] at h1 h2; omega
  have hdrop : (la ++ a).drop lb.length = (lb ++ b).drop lb.length := by rw [hla, hlb]
  rw [drop_left, drop_append_of_le_length hlen] at hdrop
  exact ⟨la.drop lb.length, hdrop⟩

private lemma isPrefix_of_isPrefix_of_length_le {a b c : List α}
    (ha : a <+: c) (hb : b <+: c) (hle : a.length ≤ b.length) : a <+: b := by
  rcases ha with ⟨ra, hra⟩
  rcases hb with ⟨rb, hrb⟩
  have htake : (a ++ ra).take a.length = (b ++ rb).take a.length := by rw [hra, hrb]
  rw [take_left, take_append_of_le_length hle] at htake
  exact htake ▸ take_prefix a.length b

/-- Every minimal repetition word of length `localPeriod w p` is bifix-free. -/
theorem isBifixFree_of_isRepetitionWord_localPeriod {w : List α} {p : ℕ} {u : List α}
    (hu : IsRepetitionWord w p u) (hlen : u.length = localPeriod w p) : IsBifixFree u := by
  intro z hz
  have hz_suf : z <:+ w.take p ∨ w.take p <:+ z := by
    rcases hu.suffix_comp with h | h
    · exact Or.inl (hz.isSuffix.trans h)
    · by_cases hle : z.length ≤ (w.take p).length
      · exact Or.inl (isSuffix_of_isSuffix_of_length_le hz.isSuffix h hle)
      · exact Or.inr (isSuffix_of_isSuffix_of_length_le h hz.isSuffix (le_of_not_ge hle))
  have hz_pre : z <+: w.drop p ∨ w.drop p <+: z := by
    rcases hu.prefix_comp with h | h
    · exact Or.inl (hz.isPrefix.trans h)
    · by_cases hle : z.length ≤ (w.drop p).length
      · exact Or.inl (isPrefix_of_isPrefix_of_length_le hz.isPrefix h hle)
      · exact Or.inr (isPrefix_of_isPrefix_of_length_le h hz.isPrefix (le_of_not_ge hle))
  have hz_rep : IsRepetitionWord w p z := ⟨hu.pos, hu.lt_length, hz.ne_nil, hz_suf, hz_pre⟩
  have hle : localPeriod w p ≤ z.length := localPeriod_le ⟨z, rfl, hz_rep⟩
  have hlt := hz.length_lt
  omega

end LocalPeriods

section CriticalPoints

variable {α β : Type*}

/-- A cut `p` (`1 ≤ p < w.length`) is a critical point of `w` if the local period at `p` equals
the global minimal period `minimalPeriod w`. -/
def IsCriticalPoint (w : List α) (p : ℕ) : Prop :=
  1 ≤ p ∧ p < w.length ∧ localPeriod w p = minimalPeriod w

/-- Definitional equation for `List.IsCriticalPoint`. -/
lemma isCriticalPoint_def (w : List α) (p : ℕ) :
    IsCriticalPoint w p = (1 ≤ p ∧ p < w.length ∧ localPeriod w p = minimalPeriod w) := (rfl)

/-- Equivalence characterization of `List.IsCriticalPoint`. -/
@[simp, grind =] lemma isCriticalPoint_iff {w : List α} {p : ℕ} :
    IsCriticalPoint w p ↔ 1 ≤ p ∧ p < w.length ∧ localPeriod w p = minimalPeriod w := Iff.rfl

/-- Every critical point satisfies `0 < p`. -/
lemma IsCriticalPoint.pos {w : List α} {p : ℕ} (h : IsCriticalPoint w p) : 0 < p := h.1

/-- Every critical point satisfies `p < w.length`. -/
lemma IsCriticalPoint.lt_length {w : List α} {p : ℕ} (h : IsCriticalPoint w p) :
    p < w.length := h.2.1

/-- At a critical point `p`, `localPeriod w p = minimalPeriod w`. -/
lemma IsCriticalPoint.localPeriod_eq {w : List α} {p : ℕ} (h : IsCriticalPoint w p) :
    localPeriod w p = minimalPeriod w := h.2.2

/-- Reversal symmetry of critical points: `p` is critical in `w` iff `w.length - p` is critical
in `w.reverse`. -/
theorem isCriticalPoint_reverse_iff {w : List α} {p : ℕ} :
    IsCriticalPoint w.reverse (w.length - p) ↔ IsCriticalPoint w p := by
  simp only [isCriticalPoint_iff, length_reverse, localPeriod_reverse, minimalPeriod_reverse]
  constructor
  · rintro ⟨h1, h2, h3⟩; exact ⟨by omega, by omega, h3⟩
  · rintro ⟨h1, h2, h3⟩; exact ⟨by omega, by omega, h3⟩

/-- Letterwise mapping by a function injective on `w` preserves and reflects critical points. -/
lemma isCriticalPoint_map_iff_of_injOn {f : α → β} {w : List α} {p : ℕ}
    (hf : Set.InjOn f {a | a ∈ w}) :
    IsCriticalPoint (w.map f) p ↔ IsCriticalPoint w p := by
  simp only [isCriticalPoint_iff, length_map, localPeriod_map_of_injOn p hf,
    minimalPeriod_map_of_injOn hf]

/-- Letterwise mapping by an injective function preserves and reflects critical points. -/
lemma isCriticalPoint_map_iff_of_injective {f : α → β} (hf : Function.Injective f)
    {w : List α} {p : ℕ} : IsCriticalPoint (w.map f) p ↔ IsCriticalPoint w p :=
  isCriticalPoint_map_iff_of_injOn hf.injOn

/-- The finite set of all critical points of `w`. -/
noncomputable def criticalPoints (w : List α) : Finset ℕ := by
  classical exact (Finset.Ico 1 w.length).filter (IsCriticalPoint w)

/-- Definitional equation for `List.criticalPoints`. -/
lemma criticalPoints_def (w : List α) :
    criticalPoints w = by
      classical exact (Finset.Ico 1 w.length).filter (IsCriticalPoint w) :=
  (rfl)

/-- Membership characterization for `List.criticalPoints`. -/
@[simp, grind =] lemma mem_criticalPoints {w : List α} {p : ℕ} :
    p ∈ criticalPoints w ↔ IsCriticalPoint w p := by
  classical
  simp only [criticalPoints, Finset.mem_filter, Finset.mem_Ico]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨⟨h.pos, h.lt_length⟩, h⟩⟩

/-- The number of critical points of `w`. -/
noncomputable def criticalPointCount (w : List α) : ℕ := (criticalPoints w).card

/-- Definitional equation for `List.criticalPointCount`. -/
lemma criticalPointCount_def (w : List α) :
    criticalPointCount w = (criticalPoints w).card := (rfl)

/-- Every word has at most `w.length - 1` critical points. -/
lemma criticalPointCount_le (w : List α) : criticalPointCount w ≤ w.length - 1 := by
  classical
  rw [criticalPointCount_def, criticalPoints_def]
  exact (Finset.card_filter_le _ _).trans (by rw [Nat.card_Ico])

/-- Reversal preserves the number of critical points. -/
theorem criticalPointCount_reverse (w : List α) :
    criticalPointCount w.reverse = criticalPointCount w := by
  rw [criticalPointCount_def, criticalPointCount_def]
  symm
  refine Finset.card_bij (fun p _ ↦ w.length - p) ?_ ?_ ?_
  · intro p hp
    rw [mem_criticalPoints] at hp ⊢
    exact isCriticalPoint_reverse_iff.mpr hp
  · intro p₁ hp₁ p₂ hp₂ heq
    rw [mem_criticalPoints] at hp₁ hp₂
    have h1 := hp₁.lt_length; have h2 := hp₂.lt_length; omega
  · intro q hq
    rw [mem_criticalPoints] at hq
    have hq_pos := hq.pos; have hq_lt := hq.lt_length; rw [length_reverse] at hq_lt
    refine ⟨w.length - q, mem_criticalPoints.mpr ?_, by omega⟩
    rw [← isCriticalPoint_reverse_iff, show w.length - (w.length - q) = q by omega]
    exact hq

/-- Letterwise mapping by a function injective on `w` preserves `criticalPointCount`. -/
lemma criticalPointCount_map_of_injOn {f : α → β} {w : List α}
    (hf : Set.InjOn f {a | a ∈ w}) :
    criticalPointCount (w.map f) = criticalPointCount w := by
  rw [criticalPointCount_def, criticalPointCount_def]
  congr 1; ext p; simp only [mem_criticalPoints, isCriticalPoint_map_iff_of_injOn hf]

/-- Letterwise mapping by an injective function preserves `criticalPointCount`. -/
lemma criticalPointCount_map_of_injective {f : α → β} (hf : Function.Injective f)
    (w : List α) : criticalPointCount (w.map f) = criticalPointCount w :=
  criticalPointCount_map_of_injOn hf.injOn

private lemma hasBoundedPeriod_of_repWord_ge_bounds {w : List α} {p : ℕ} {u : List α}
    (hu : IsRepetitionWord w p u) (hulen : u.length ≤ w.length)
    (hleft : p ≤ u.length) (hright : w.length - p ≤ u.length) :
    HasBoundedPeriod w u.length := by
  have hp2 : p < w.length := hu.lt_length
  have hus : w.take p <:+ u := by
    rcases hu.suffix_comp with h | h
    · have := h.length_le; rw [length_take_of_le hp2.le] at this
      exact (h.eq_of_length (by rw [length_take_of_le hp2.le]; omega)) ▸ suffix_rfl
    · exact h
  have hupre : w.drop p <+: u := by
    rcases hu.prefix_comp with h | h
    · have := h.length_le; rw [length_drop] at this
      exact (h.eq_of_length (by rw [length_drop]; omega)) ▸ prefix_rfl
    · exact h
  rcases hus with ⟨l, hl⟩
  have hl_len : l.length = u.length - p := by
    have := congrArg length hl; simp only [length_append, length_take_of_le hp2.le] at this; omega
  refine hasBoundedPeriod_iff_getElem.mpr ⟨le_trans hu.pos hleft, hulen, fun i hi ↦ ?_⟩
  have hip : i < p := by omega
  have h1 : w[i] = (w.take p)[i]'(by rw [length_take_of_le hp2.le]; exact hip) :=
    getElem_take.symm
  have h2 : (w.take p)[i]'(by rw [length_take_of_le hp2.le]; exact hip) =
      u[u.length - p + i]'(by omega) :=
    (getElem_of_eq_append_right hl (by rw [length_take_of_le hp2.le]; exact hip)
      (by omega) (by omega)).symm
  have h3 : u[u.length - p + i]'(by omega) =
      (w.drop p)[u.length - p + i]'(by rw [length_drop]; omega) :=
    (hupre.getElem (by rw [length_drop]; omega)).symm
  have h4 : (w.drop p)[u.length - p + i]'(by rw [length_drop]; omega) = w[i + u.length] := by
    rw [getElem_drop]; congr 1; omega
  exact h1.trans (h2.trans (h3.trans h4))

/-- Any repetition word `u` at `p` of length `u.length ≤ w.length` exhibiting both left and
right overflows determines a global bounded period `u.length` of `w`. -/
theorem hasBoundedPeriod_of_both_overflows {w : List α} {p : ℕ} {u : List α}
    (hu : IsRepetitionWord w p u) (hulen : u.length ≤ w.length)
    (hleft : HasLeftOverflow w p u) (hright : HasRightOverflow w p u) :
    HasBoundedPeriod w u.length :=
  hasBoundedPeriod_of_repWord_ge_bounds hu hulen (le_of_lt hleft) (le_of_lt hright)

/-- If the minimal repetition word at `p` exhibits both left and right overflows, then `p` is a
critical point of `w`. -/
theorem isCriticalPoint_of_both_overflows {w : List α} {p : ℕ} {u : List α}
    (hu : IsRepetitionWord w p u) (hlen : u.length = localPeriod w p)
    (hleft : HasLeftOverflow w p u) (hright : HasRightOverflow w p u) :
    IsCriticalPoint w p := by
  have hle : u.length ≤ w.length :=
    hlen ▸ (localPeriod_le_minimalPeriod hu.pos hu.lt_length).trans (minimalPeriod_le_length w)
  have hper := hasBoundedPeriod_of_both_overflows hu hle hleft hright
  refine ⟨hu.pos, hu.lt_length, le_antisymm (localPeriod_le_minimalPeriod hu.pos hu.lt_length) ?_⟩
  rw [← hlen]; exact minimalPeriod_le hper

end CriticalPoints

section CriticalFactorisationTheorem

variable {α : Type*}

private lemma lex_append_right_of_ne_nil {r : α → α → Prop} (a : List α) {t : List α}
    (ht : t ≠ []) : List.Lex r a (a ++ t) := by
  induction a with
  | nil =>
    rcases t with _ | ⟨x, xs⟩
    · exact absurd rfl ht
    · exact List.Lex.nil
  | cons a as ih =>
    rw [cons_append]
    exact List.Lex.cons ih

private lemma lex_of_isPrefix_ne {r : α → α → Prop} {a b : List α}
    (hab : a <+: b) (hne : a ≠ b) : List.Lex r a b := by
  rcases hab with ⟨t, rfl⟩
  exact lex_append_right_of_ne_nil a fun h ↦ hne (by rw [h, append_nil])

private lemma lex_append_left_iff {r : α → α → Prop} [Std.Irrefl r] {t u v : List α} :
    List.Lex r (t ++ u) (t ++ v) ↔ List.Lex r u v := by
  induction t with
  | nil => rw [nil_append, nil_append]
  | cons a t ih =>
    rw [cons_append, cons_append, List.lex_cons_iff, ih]

private lemma isPrefix_of_not_lex_lt_and_gt [LinearOrder α] {a b : List α}
    (hlt : ¬ List.Lex (· < ·) b a) (hgt : ¬ List.Lex (· > ·) b a) : a <+: b := by
  induction a generalizing b with
  | nil => exact nil_prefix
  | cons c a' ih =>
    rcases b with _ | ⟨d, b'⟩
    · exact absurd List.Lex.nil hlt
    · rcases lt_trichotomy d c with hdc | rfl | hcd
      · exact absurd (List.Lex.rel hdc) hlt
      · rw [List.lex_cons_iff] at hlt hgt
        rcases ih hlt hgt with ⟨t, ht⟩
        exact ⟨t, by rw [cons_append, ht]⟩
      · exact absurd (List.Lex.rel (r := (· > ·)) hcd) hgt

private lemma lex_map_toDual_iff [LinearOrder α] {u v : List α} :
    List.Lex (· < ·) (u.map OrderDual.toDual) (v.map OrderDual.toDual) ↔
      List.Lex (· > ·) u v := by
  induction u generalizing v with
  | nil => cases v <;> simp
  | cons a u ih =>
    cases v with
    | nil => simp
    | cons b v =>
      simp only [map_cons]
      constructor
      · intro h
        cases h with
        | rel hab => exact List.Lex.rel (OrderDual.toDual_lt_toDual.mp hab)
        | cons h' => exact List.Lex.cons (ih.mp h')
      · intro h
        cases h with
        | rel hab => exact List.Lex.rel (OrderDual.toDual_lt_toDual.mpr hab)
        | cons h' => exact List.Lex.cons (ih.mpr h')

private lemma lex_gt_map_toDual_iff [LinearOrder α] {u v : List α} :
    List.Lex (· > ·) (u.map OrderDual.toDual) (v.map OrderDual.toDual) ↔
      List.Lex (· < ·) u v := by
  induction u generalizing v with
  | nil => cases v <;> simp
  | cons a u ih =>
    cases v with
    | nil => simp
    | cons b v =>
      simp only [map_cons]
      constructor
      · intro h
        cases h with
        | rel hab => exact List.Lex.rel (OrderDual.toDual_lt_toDual.mp hab)
        | cons h' => exact List.Lex.cons (ih.mp h')
      · intro h
        cases h with
        | rel hab => exact List.Lex.rel (OrderDual.toDual_lt_toDual.mpr hab)
        | cons h' => exact List.Lex.cons (ih.mpr h')

private lemma cft_linearOrder_lt [LinearOrder α] {w : List α}
    {p₁ p₂ : ℕ} (hp₁ : p₁ < w.length) (hp₂ : p₂ < w.length)
    (hp₁_max : ∀ i < w.length, ¬ List.Lex (· < ·) (w.drop p₁) (w.drop i))
    (hp₂_max : ∀ i < w.length, ¬ List.Lex (· > ·) (w.drop p₂) (w.drop i))
    (h12 : p₁ < p₂) :
    IsCriticalPoint w p₂ ∧ p₂ ≤ minimalPeriod w := by
  have hp₂_pos : 1 ≤ p₂ := by omega
  let x := w.take p₂
  let u₁ := w.drop p₁
  let u₂ := w.drop p₂
  let t := (w.drop p₁).take (p₂ - p₁)
  have hx_len : x.length = p₂ := length_take_of_le hp₂.le
  have hu₂_len : u₂.length = w.length - p₂ := length_drop
  have ht_len : t.length = p₂ - p₁ := by simp only [t, length_take, length_drop]; omega
  have ht_ne : t ≠ [] := ne_nil_of_length_pos (by omega)
  have hu₂_ne : u₂ ≠ [] := ne_nil_of_length_pos (by omega)
  have hu₁_eq : u₁ = t ++ u₂ := by
    have hsplit := take_append_drop (p₂ - p₁) (w.drop p₁)
    rw [drop_drop, show p₁ + (p₂ - p₁) = p₂ by omega] at hsplit
    exact hsplit.symm
  have ht_suf_x : t <:+ x := by
    have hsplit : x = w.take p₁ ++ t := by
      have h1 : x.take p₁ = w.take p₁ := by simp only [x, take_take, Nat.min_eq_left h12.le]
      have h2 : x.drop p₁ = t := by simp only [x, t, drop_take]
      rw [← h1, ← h2, take_append_drop]
    exact ⟨w.take p₁, hsplit.symm⟩
  obtain ⟨r, hr_len, hr_rep⟩ := exists_isRepetitionWord_localPeriod hp₂_pos hp₂
  have hr_le_min : r.length ≤ minimalPeriod w := hr_len ▸ localPeriod_le_minimalPeriod hp₂_pos hp₂
  have hr_le_w : r.length ≤ w.length := hr_le_min.trans (minimalPeriod_le_length w)
  have hleft_ov : x.length < r.length := by
    by_contra hle
    have hr_le_x : r.length ≤ x.length := Nat.le_of_not_lt hle
    have hr_suf_x : r <:+ x := by
      rcases hr_rep.suffix_comp with h | h
      · exact h
      · have := h.length_le; rw [hx_len] at this
        exact (h.eq_of_length (by rw [hx_len]; omega)) ▸ suffix_rfl
    rcases hr_suf_x with ⟨z, hz⟩
    have hz_len : z.length = p₂ - r.length := by
      have := congrArg length hz; simp only [length_append, hx_len] at this; omega
    have hz_lt : z.length < w.length := by omega
    have hw_drop_z : w.drop z.length = r ++ u₂ := by
      have h1 : w = z ++ (r ++ u₂) := by
        calc w = x ++ u₂ := (take_append_drop p₂ w).symm
          _ = z ++ r ++ u₂ := by rw [← hz]
          _ = z ++ (r ++ u₂) := append_assoc z r u₂
      conv_lhs => rw [h1, drop_left]
    have hmax_z := hp₂_max z.length hz_lt
    rw [hw_drop_z] at hmax_z
    change ¬ List.Lex (· > ·) u₂ (r ++ u₂) at hmax_z
    rcases hr_rep.prefix_comp with hpre | hpre
    · rcases hpre with ⟨u₂', hu₂'⟩
      change r ++ u₂' = u₂ at hu₂'
      have hdrop_u₂' : u₂' = w.drop (p₂ + r.length) := by
        have hlen_u₂' : u₂.drop r.length = u₂' := by rw [← hu₂', drop_left]
        simpa only [u₂, drop_drop] using hlen_u₂'.symm
      have hlex_step : ¬ List.Lex (· > ·) u₂' u₂ := by
        intro hlex
        apply hmax_z
        conv_lhs => rw [← hu₂']
        exact lex_append_left_iff.mpr hlex
      by_cases hu₂'_nil : u₂' = []
      · have hpre_r : u₂ <+: r ++ u₂ := ⟨u₂, by rw [← hu₂', hu₂'_nil, append_nil]⟩
        have hne_r : u₂ ≠ r ++ u₂ := by
          intro h; have := congrArg length h; simp only [length_append] at this
          exact hr_rep.ne_nil (length_eq_zero_iff.mp (by omega))
        exact hmax_z (lex_of_isPrefix_ne hpre_r hne_r)
      · have hidx_lt : p₂ + r.length < w.length := by
          have hlen_eq := congrArg length hu₂'
          have := length_pos_of_ne_nil hu₂'_nil
          simp only [length_append, hu₂_len] at hlen_eq; omega
        have hmax_u₂' := hp₂_max (p₂ + r.length) hidx_lt
        rw [← hdrop_u₂'] at hmax_u₂'
        have heq_u₂ : u₂' = u₂ :=
          (List.Lex.trichotomous (· > ·)).trichotomous u₂' u₂ hlex_step hmax_u₂'
        have := congrArg length heq_u₂
        have hlen_eq := congrArg length hu₂'
        simp only [length_append] at hlen_eq
        exact hr_rep.ne_nil (length_eq_zero_iff.mp (by omega))
    · rcases hpre with ⟨z', hz'⟩
      have hpref : u₂ <+: r ++ u₂ := ⟨z' ++ u₂, by rw [← hz', append_assoc]⟩
      have hne : u₂ ≠ r ++ u₂ := by
        intro h; have := congrArg length h; simp only [length_append] at this
        exact hr_rep.ne_nil (length_eq_zero_iff.mp (by omega))
      exact hmax_z (lex_of_isPrefix_ne hpref hne)
  have hper_r : HasBoundedPeriod w r.length := by
    by_cases hru₂ : u₂.length ≤ r.length
    · rw [hu₂_len] at hru₂
      exact hasBoundedPeriod_of_repWord_ge_bounds hr_rep hr_le_w (by omega) hru₂
    · have hr_lt_u₂ : r.length < u₂.length := Nat.lt_of_not_ge hru₂
      have hr_pre_u₂ : r <+: u₂ := by
        rcases hr_rep.prefix_comp with h | h
        · exact h
        · exfalso; have := h.length_le; rw [hu₂_len] at this; omega
      have hx_suf_r : x <:+ r := by
        rcases hr_rep.suffix_comp with h | h
        · exfalso; have := h.length_le; rw [hx_len] at this; omega
        · exact h
      have ht_suf_r : t <:+ r := ht_suf_x.trans hx_suf_r
      rcases hr_pre_u₂ with ⟨u₂', hu₂'⟩
      change r ++ u₂' = u₂ at hu₂'
      have hu₂'_ne : u₂' ≠ [] := by
        intro h; have := congrArg length hu₂'; simp only [h, append_nil] at this; omega
      rcases ht_suf_r with ⟨s, hs⟩
      have hs_len : s.length = r.length - t.length := by
        have := congrArg length hs; simp only [length_append] at this; omega
      have ht_u₂'_drop : w.drop (p₁ + r.length) = t ++ u₂' := by
        have hdrop_u₁ : w.drop (p₁ + r.length) = u₁.drop r.length := by
          simp only [u₁, drop_drop]
        have hlen_ts : (t ++ s).length = r.length := by
          simp only [length_append, hs_len, ht_len]; omega
        rw [hdrop_u₁, hu₁_eq, ← hu₂']
        have hsplit : t ++ (r ++ u₂') = (t ++ s) ++ (t ++ u₂') := by
          rw [← hs, append_assoc, append_assoc, ← append_assoc s t u₂']
        rw [hsplit, ← hlen_ts, drop_left]
      have hp₁r_lt : p₁ + r.length < w.length := by
        have h1 := congrArg length hu₂'
        simp only [length_append, hu₂_len] at h1
        omega
      have hp₂r_lt : p₂ + r.length < w.length := by
        have h1 := congrArg length hu₂'
        simp only [length_append, hu₂_len] at h1
        omega
      have hmax₁ := hp₁_max (p₁ + r.length) hp₁r_lt
      rw [ht_u₂'_drop] at hmax₁
      change ¬ List.Lex (· < ·) u₁ (t ++ u₂') at hmax₁
      rw [hu₁_eq, lex_append_left_iff] at hmax₁
      have hmax₂ := hp₂_max (p₂ + r.length) hp₂r_lt
      have hu₂'_drop : w.drop (p₂ + r.length) = u₂' := by
        have h1 : u₂.drop r.length = u₂' := by rw [← hu₂', drop_left]
        simpa only [u₂, drop_drop] using h1
      rw [hu₂'_drop] at hmax₂
      have hu₂'_pre_u₂ : u₂' <+: u₂ := isPrefix_of_not_lex_lt_and_gt hmax₁ hmax₂
      have hper_u₂ : HasBoundedPeriod u₂ r.length := by
        rw [hasBoundedPeriod_iff_take_eq_drop]
        refine ⟨hr_rep.length_pos, hr_lt_u₂.le, ?_⟩
        have hdrop_u₂ : u₂.drop r.length = u₂' := by rw [← hu₂', drop_left]
        have hlen_u₂' : u₂'.length = u₂.length - r.length := by
          have := congrArg length hu₂'; simp only [length_append] at this; omega
        rcases hu₂'_pre_u₂ with ⟨q, hq⟩
        rw [hdrop_u₂, ← hlen_u₂', ← hq, take_left]
      refine hasBoundedPeriod_iff_getElem.mpr ⟨hr_rep.length_pos, hr_le_w, fun i hi ↦ ?_⟩
      by_cases hip : p₂ ≤ i
      · have h1 : w[i] = u₂[i - p₂]'(by rw [hu₂_len]; omega) := by
          simp only [u₂, getElem_drop, show p₂ + (i - p₂) = i by omega]
        have h2 : w[i + r.length] = u₂[(i - p₂) + r.length]'(by rw [hu₂_len]; omega) := by
          simp only [u₂, getElem_drop, show p₂ + ((i - p₂) + r.length) = i + r.length by omega]
        rw [h1, h2]
        exact hper_u₂.getElem_eq_add (by rw [hu₂_len]; omega)
      · have hip' : i < p₂ := Nat.lt_of_not_ge hip
        rcases hx_suf_r with ⟨l, hl⟩
        have hl_len : l.length = r.length - p₂ := by
          have := congrArg length hl; simp only [length_append, hx_len] at this; omega
        have h1 : w[i] = x[i]'(by rw [hx_len]; exact hip') := getElem_take.symm
        have h2 : x[i]'(by rw [hx_len]; exact hip') = r[r.length - p₂ + i]'(by omega) :=
          (getElem_of_eq_append_right hl (by rw [hx_len]; exact hip') (by omega)
            (by omega)).symm
        have h3 : r[r.length - p₂ + i]'(by omega) =
            u₂[r.length - p₂ + i]'(by rw [hu₂_len]; omega) :=
          (getElem_of_eq_append_left hu₂' (by omega) (by rw [hu₂_len]; omega)).symm
        have h4 : u₂[r.length - p₂ + i]'(by rw [hu₂_len]; omega) = w[i + r.length] := by
          simp only [u₂, getElem_drop]; congr 1; omega
        exact h1.trans (h2.trans (h3.trans h4))
  have hmin_eq : localPeriod w p₂ = minimalPeriod w :=
    le_antisymm (localPeriod_le_minimalPeriod hp₂_pos hp₂)
      (by rw [← hr_len]; exact minimalPeriod_le hper_r)
  refine ⟨⟨hp₂_pos, hp₂, hmin_eq⟩, ?_⟩
  rw [← hmin_eq, ← hr_len, ← hx_len]
  exact hleft_ov.le

private lemma cft_linearOrder [LinearOrder α] {w : List α} (hw : 2 ≤ w.length) :
    ∃ p : ℕ, IsCriticalPoint w p ∧ p ≤ minimalPeriod w := by
  have hne : (Finset.range w.length).Nonempty := ⟨0, Finset.mem_range.mpr (by omega)⟩
  obtain ⟨p₁, hp₁_mem, hp₁_le⟩ :=
    Finset.exists_max_image (Finset.range w.length) (fun i ↦ w.drop i) hne
  obtain ⟨p₂, hp₂_mem, hp₂_le⟩ :=
    Finset.exists_max_image (Finset.range w.length)
      (fun i ↦ (w.drop i).map OrderDual.toDual) hne
  rw [Finset.mem_range] at hp₁_mem hp₂_mem
  have hp₁_max : ∀ i < w.length, ¬ List.Lex (· < ·) (w.drop p₁) (w.drop i) := fun i hi hlex ↦
    not_le_of_gt ((List.lt_iff_lex_lt _ _).mpr hlex)
      (hp₁_le i (Finset.mem_range.mpr hi))
  have hp₂_max : ∀ i < w.length, ¬ List.Lex (· > ·) (w.drop p₂) (w.drop i) := fun i hi hlex ↦
    not_le_of_gt ((List.lt_iff_lex_lt _ _).mpr (lex_map_toDual_iff.mpr hlex))
      (hp₂_le i (Finset.mem_range.mpr hi))
  rcases lt_trichotomy p₁ p₂ with h12 | rfl | h21
  · exact ⟨p₂, cft_linearOrder_lt hp₁_mem hp₂_mem hp₁_max hp₂_max h12⟩
  · by_cases hp1_0 : p₁ = 0
    · subst hp1_0
      have hper1 : HasBoundedPeriod w 1 := by
        refine hasBoundedPeriod_iff_getElem.mpr ⟨le_rfl, by omega, fun i hi ↦ ?_⟩
        have hsuf1 : w.drop i <+: w :=
          isPrefix_of_not_lex_lt_and_gt (by simpa using hp₁_max i (by omega))
            (by simpa using hp₂_max i (by omega))
        have hsuf2 : w.drop (i + 1) <+: w :=
          isPrefix_of_not_lex_lt_and_gt (by simpa using hp₁_max (i + 1) hi)
            (by simpa using hp₂_max (i + 1) hi)
        have h1 : (w.drop i)[0]'(by rw [length_drop]; omega) = w[0]'(by omega) :=
          hsuf1.getElem (by rw [length_drop]; omega)
        have h2 : (w.drop (i + 1))[0]'(by rw [length_drop]; omega) = w[0]'(by omega) :=
          hsuf2.getElem (by rw [length_drop]; omega)
        simp only [getElem_drop, Nat.add_zero] at h1 h2
        exact h1.trans h2.symm
      have hmin1 : minimalPeriod w = 1 :=
        le_antisymm (minimalPeriod_le hper1) (minimalPeriod_pos (by intro h; simp [h] at hw))
      have hloc1 : localPeriod w 1 = 1 :=
        le_antisymm (hmin1 ▸ localPeriod_le_minimalPeriod (by omega) (by omega))
          (localPeriod_pos (by omega) (by omega))
      exact ⟨1, ⟨le_rfl, by omega, hloc1.trans hmin1.symm⟩, by rw [hmin1]⟩
    · exfalso
      have hsuf : w.drop (p₁ - 1) <+: w.drop p₁ :=
        isPrefix_of_not_lex_lt_and_gt (hp₁_max (p₁ - 1) (by omega)) (hp₂_max (p₁ - 1) (by omega))
      have := hsuf.length_le
      simp only [length_drop] at this
      omega
  · let w' : List αᵒᵈ := w.map OrderDual.toDual
    have hp₁' : p₁ < w'.length := by simpa only [w', length_map] using hp₁_mem
    have hp₂' : p₂ < w'.length := by simpa only [w', length_map] using hp₂_mem
    have hp₂'_max : ∀ i < w'.length, ¬ List.Lex (· < ·) (w'.drop p₂) (w'.drop i) := by
      intro i hi hlex
      simp only [w', length_map, ← map_drop] at hi hlex
      exact hp₂_max i hi (lex_map_toDual_iff.mp hlex)
    have hp₁'_max : ∀ i < w'.length, ¬ List.Lex (· > ·) (w'.drop p₁) (w'.drop i) := by
      intro i hi hlex
      simp only [w', length_map, ← map_drop] at hi hlex
      exact hp₁_max i hi (lex_gt_map_toDual_iff.mp hlex)
    obtain ⟨hc_w', hle_w'⟩ := cft_linearOrder_lt hp₂' hp₁' hp₂'_max hp₁'_max h21
    have hinj : Function.Injective (OrderDual.toDual : α → αᵒᵈ) := OrderDual.toDual.injective
    exact ⟨p₁, (isCriticalPoint_map_iff_of_injective hinj).mp hc_w',
      by rwa [minimalPeriod_map_of_injective hinj] at hle_w'⟩

/-- **Critical Factorisation Theorem**: every finite word `w : List α` of length at least `2`
admits a critical point `p` (`1 ≤ p < w.length` with `localPeriod w p = minimalPeriod w`)
satisfying `p ≤ minimalPeriod w`. -/
theorem exists_isCriticalPoint_le_minimalPeriod {w : List α} (hw : 2 ≤ w.length) :
    ∃ p : ℕ, IsCriticalPoint w p ∧ p ≤ minimalPeriod w := by
  classical
  let f : α → ℕ := w.idxOf
  have hf : Set.InjOn f {a | a ∈ w} := fun _ ha _ _ h ↦ (idxOf_inj ha).mp h
  obtain ⟨p, hcrit, hle⟩ := cft_linearOrder (w := w.map f) (by rw [length_map]; exact hw)
  exact ⟨p, (isCriticalPoint_map_iff_of_injOn hf).mp hcrit,
    by rwa [minimalPeriod_map_of_injOn hf] at hle⟩

end CriticalFactorisationTheorem

section ConcreteWitnesses

/-- Positive local-period witness: `2` is a local period of `[0, 1, 0]` at cut `1`. -/
lemma isLocalPeriod_witness_010 : IsLocalPeriod ([0, 1, 0] : List (Fin 2)) 1 2 := by
  rw [isLocalPeriod_iff_take_drop (by omega) (by decide) (by omega) (by decide)]
  decide

/-- Negative local-period witness: `1` is not a local period of `[0, 1, 0]` at cut `1`. -/
lemma not_isLocalPeriod_witness_010 : ¬ IsLocalPeriod ([0, 1, 0] : List (Fin 2)) 1 1 := by
  rw [isLocalPeriod_iff_take_drop (by omega) (by decide) (by omega) (by decide)]
  decide

/-- Exact local period value: `localPeriod ([0, 1, 0] : List (Fin 2)) 1 = 2`. -/
lemma localPeriod_witness_010 : localPeriod ([0, 1, 0] : List (Fin 2)) 1 = 2 := by
  rw [localPeriod_eq_iff (by omega) (by decide)]
  refine ⟨isLocalPeriod_witness_010, fun q hq1 hq2 ↦ ?_⟩
  have hq : q = 1 := by omega
  subst hq; exact not_isLocalPeriod_witness_010

/-- Critical-point witness: `1` is a critical point of `[0, 1, 0]` over `Fin 2`. -/
lemma isCriticalPoint_witness_010 : IsCriticalPoint ([0, 1, 0] : List (Fin 2)) 1 := by
  refine ⟨by omega, by decide, ?_⟩
  rw [localPeriod_witness_010]
  symm
  rw [minimalPeriod_eq_iff (by decide)]
  refine ⟨hasBoundedPeriod_zero_one_zero_two, fun q hq1 hq2 ↦ ?_⟩
  have hq : q = 1 := by omega
  subst hq; decide

/-- Critical-point witness on an unbordered word: `1` is a critical point of `[0, 1, 2]` over
`Fin 3`. -/
lemma isCriticalPoint_witness_012 : IsCriticalPoint ([0, 1, 2] : List (Fin 3)) 1 := by
  have hmin : minimalPeriod ([0, 1, 2] : List (Fin 3)) = 3 := by
    rw [minimalPeriod_eq_iff (by decide)]
    refine ⟨by decide, fun q hq1 hq2 ↦ ?_⟩
    rcases (show q = 1 ∨ q = 2 by omega) with rfl | rfl <;> decide
  have hloc : localPeriod ([0, 1, 2] : List (Fin 3)) 1 = 3 := by
    rw [localPeriod_eq_iff (by omega) (by decide)]
    refine ⟨?_, fun q hq1 hq2 ↦ ?_⟩
    · rw [isLocalPeriod_iff_take_drop (by omega) (by decide) (by omega) (by decide)]; decide
    · rcases (show q = 1 ∨ q = 2 by omega) with rfl | rfl <;>
        (rw [isLocalPeriod_iff_take_drop (by omega) (by decide) (by omega) (by decide)]; decide)
  exact ⟨by omega, by decide, hloc.trans hmin.symm⟩

/-- Critical-point witness on a constant word: `1` is a critical point of `[0, 0]` over
`Fin 2`. -/
lemma isCriticalPoint_witness_00 : IsCriticalPoint ([0, 0] : List (Fin 2)) 1 := by
  have hmin : minimalPeriod ([0, 0] : List (Fin 2)) = 1 := by
    rw [minimalPeriod_eq_iff (by decide)]
    exact ⟨by decide, fun q hq1 hq2 ↦ by omega⟩
  have hloc : localPeriod ([0, 0] : List (Fin 2)) 1 = 1 := by
    rw [localPeriod_eq_iff (by omega) (by decide)]
    refine ⟨?_, fun q hq1 hq2 ↦ by omega⟩
    rw [isLocalPeriod_iff_take_drop (by omega) (by decide) (by omega) (by decide)]; decide
  exact ⟨by omega, by decide, hloc.trans hmin.symm⟩

/-- Non-critical-point witness: `1` is not a critical point of `[0, 0, 1]` over `Fin 2`
(`localPeriod` is `1` while `minimalPeriod` is `3`). -/
lemma not_isCriticalPoint_witness_001 : ¬ IsCriticalPoint ([0, 0, 1] : List (Fin 2)) 1 := by
  intro h
  have hloc : localPeriod ([0, 0, 1] : List (Fin 2)) 1 = 1 := by
    rw [localPeriod_eq_iff (by omega) (by decide)]
    refine ⟨?_, fun q hq1 hq2 ↦ by omega⟩
    rw [isLocalPeriod_iff_take_drop (by omega) (by decide) (by omega) (by decide)]; decide
  have hper1 :
      HasBoundedPeriod ([0, 0, 1] : List (Fin 2)) (minimalPeriod ([0, 0, 1] : List (Fin 2))) :=
    hasBoundedPeriod_minimalPeriod ⟨3, by decide⟩
  rw [← h.localPeriod_eq, hloc] at hper1
  revert hper1; decide

/-- Critical-point witness: `2` is a critical point of `[0, 0, 1]` over `Fin 2`. -/
lemma isCriticalPoint_witness_001 : IsCriticalPoint ([0, 0, 1] : List (Fin 2)) 2 := by
  have hmin : minimalPeriod ([0, 0, 1] : List (Fin 2)) = 3 := by
    rw [minimalPeriod_eq_iff (by decide)]
    refine ⟨by decide, fun q hq1 hq2 ↦ ?_⟩
    rcases (show q = 1 ∨ q = 2 by omega) with rfl | rfl <;> decide
  have hloc : localPeriod ([0, 0, 1] : List (Fin 2)) 2 = 3 := by
    rw [localPeriod_eq_iff (by omega) (by decide)]
    refine ⟨?_, fun q hq1 hq2 ↦ ?_⟩
    · rw [isLocalPeriod_iff_take_drop (by omega) (by decide) (by omega) (by decide)]; decide
    · rcases (show q = 1 ∨ q = 2 by omega) with rfl | rfl <;>
        (rw [isLocalPeriod_iff_take_drop (by omega) (by decide) (by omega) (by decide)]; decide)
  exact ⟨by omega, by decide, hloc.trans hmin.symm⟩

end ConcreteWitnesses

end List
