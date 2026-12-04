module

import Mathlib.Data.List.Infix
import Mathlib.Data.List.TakeDrop

/-!
# Lempel--Ziv (LZ76) Reproducibility, Exhaustive Parsing, and Periodicity Bounds

This module develops the Lempel--Ziv (1976) exhaustive phrase decomposition (LZ76) over an
arbitrary alphabet $\alpha$, establishing structural invariants, injectivity/bit-flip invariance,
the periodicity complexity upper bound, the non-final phrase distinctness lower bound, and concrete
periodic and aperiodic binary witnesses.

1. **Reproducibility and exhaustive phrase length**: `PaperLib.InformationTheory.lzReproducible`,
   its computable `Decidable` instance `PaperLib.InformationTheory.instDecidableLzReproducible`,
   its infix characterization `PaperLib.InformationTheory.lzReproducible_iff_isInfix`, and the
   greedy exhaustive phrase-length operator `PaperLib.InformationTheory.lzPhraseLen` with boundary,
   reproducibility, and non-reproducibility characterizations.
2. **Exhaustive parsing and complexity**: `PaperLib.InformationTheory.lzParseAux`,
   `PaperLib.InformationTheory.lzParse`, and `PaperLib.InformationTheory.lzComplexity`, together
   with lossless reconstruction (`PaperLib.InformationTheory.lzParse_flatten`), nonemptiness of
   every phrase (`PaperLib.InformationTheory.forall_ne_nil_mem_lzParse`), length bounds, invariance
   under injective alphabet maps (`PaperLib.InformationTheory.lzComplexity_map_of_injective`), and
   exact parsing of constant lists (`PaperLib.InformationTheory.lzComplexity_replicate`).
3. **Periodicity upper bound and phrase distinctness**:
   `PaperLib.InformationTheory.lzComplexity_le_of_periodic` (any $T$-periodic sequence with
   $T \ge 1$ has LZ76 complexity at most $T + 1$),
   `PaperLib.InformationTheory.nodup_dropLast_lzParse` (all non-final phrases in the LZ76 parse are
   pairwise distinct), and the contrapositive non-periodicity certificate
   `PaperLib.InformationTheory.not_periodic_of_lt_lzComplexity`.
4. **Domain-authentic binary witnesses**: `PaperLib.InformationTheory.altBoolList` (alternating
   binary words with `lzComplexity (altBoolList n) ≤ 3` for all $n$, sharp at $n = 3$) and
   `PaperLib.InformationTheory.aperiodicBoolWitness` (length-$13$ binary word with
   `6 ≤ lzComplexity aperiodicBoolWitness`, hence not $T$-periodic for any $1 \le T \le 4$).

## Main declarations

- `PaperLib.InformationTheory.lzReproducible`, `PaperLib.InformationTheory.lzReproducible_def`,
  `PaperLib.InformationTheory.lzReproducible_iff`,
  `PaperLib.InformationTheory.instDecidableLzReproducible`,
  `PaperLib.InformationTheory.lzReproducible_iff_isInfix`.
- `PaperLib.InformationTheory.lzPhraseLen`, `PaperLib.InformationTheory.lzPhraseLen_of_le`,
  `PaperLib.InformationTheory.one_le_lzPhraseLen`, `PaperLib.InformationTheory.add_lzPhraseLen_le`,
  `PaperLib.InformationTheory.lzReproducible_pred_lzPhraseLen`,
  `PaperLib.InformationTheory.not_lzReproducible_lzPhraseLen_of_lt`,
  `PaperLib.InformationTheory.lt_lzPhraseLen_iff`.
- `PaperLib.InformationTheory.lzParseAux`, `PaperLib.InformationTheory.lzParse`,
  `PaperLib.InformationTheory.lzComplexity`, `PaperLib.InformationTheory.lzParse_flatten`,
  `PaperLib.InformationTheory.forall_ne_nil_mem_lzParse`,
  `PaperLib.InformationTheory.lzComplexity_nil`,
  `PaperLib.InformationTheory.lzComplexity_singleton`,
  `PaperLib.InformationTheory.one_le_lzComplexity_of_ne_nil`,
  `PaperLib.InformationTheory.lzComplexity_le_length`,
  `PaperLib.InformationTheory.lzComplexity_map_of_injective`,
  `PaperLib.InformationTheory.lzComplexity_replicate`.
- `PaperLib.InformationTheory.lzComplexity_le_of_periodic`,
  `PaperLib.InformationTheory.nodup_dropLast_lzParse`,
  `PaperLib.InformationTheory.not_periodic_of_lt_lzComplexity`.
- `PaperLib.InformationTheory.altBoolList`,
  `PaperLib.InformationTheory.lzComplexity_altBoolList_le`,
  `PaperLib.InformationTheory.aperiodicBoolWitness`,
  `PaperLib.InformationTheory.six_le_lzComplexity_aperiodicBoolWitness`,
  `PaperLib.InformationTheory.not_periodic_aperiodicBoolWitness`.

## References

- A. Lempel and J. Ziv, *On the Complexity of Finite Sequences*, IEEE Trans. Inform. Theory
  22(1) (1976), 75–81.
- T. M. Cover and J. A. Thomas, *Elements of Information Theory*, 2nd ed., Wiley-Interscience,
  2006, ISBN 978-0-471-24195-9, doi:10.1002/047174882x.
-/

public section

namespace PaperLib.InformationTheory

/-! ### 1. Reproducibility and infix characterization -/

section Reproducibility

variable {α : Type*}

/-- The factor of length `k` at position `p` in `S` is **LZ-reproducible** from an earlier
position if there exists `j < p` such that `(S.drop j).take k = (S.drop p).take k`. -/
@[expose]
def lzReproducible (S : List α) (p k : ℕ) : Prop :=
  ∃ j < p, (S.drop j).take k = (S.drop p).take k

/-- Definitional unfolding of `lzReproducible`. -/
theorem lzReproducible_def (S : List α) (p k : ℕ) :
    lzReproducible S p k = (∃ j < p, (S.drop j).take k = (S.drop p).take k) := rfl

/-- Equivalence characterization of `lzReproducible`. -/
@[grind =]
theorem lzReproducible_iff {S : List α} {p k : ℕ} :
    lzReproducible S p k ↔ ∃ j < p, (S.drop j).take k = (S.drop p).take k := Iff.rfl

/-- Computable decidability of `lzReproducible` via bounded existential search below `p`. -/
instance instDecidableLzReproducible [DecidableEq α] (S : List α) (p k : ℕ) :
    Decidable (lzReproducible S p k) :=
  Nat.decidableExistsLT (p := fun j ↦ (S.drop j).take k = (S.drop p).take k) p

/-- Nothing is reproducible starting at index `0`. -/
theorem lzReproducible_zero_left (S : List α) (k : ℕ) : ¬ lzReproducible S 0 k := by
  simp [lzReproducible_iff]

/-- The empty prefix of length `0` is reproducible from any strictly positive index `p > 0`. -/
theorem lzReproducible_zero_right (S : List α) {p : ℕ} (hp : 0 < p) :
    lzReproducible S p 0 :=
  ⟨0, hp, by simp⟩

/-- Reproducibility is antitone in the factor length `k`. -/
theorem lzReproducible_of_le {S : List α} {p k₁ k₂ : ℕ} (hk : k₁ ≤ k₂)
    (h : lzReproducible S p k₂) : lzReproducible S p k₁ := by
  rcases h with ⟨j, hjp, hj⟩
  refine ⟨j, hjp, ?_⟩
  have htake := congrArg (List.take k₁) hj
  simpa [List.take_take, Nat.min_eq_left hk] using htake

/-- For `1 ≤ k` and `p + k ≤ S.length`, `lzReproducible S p k` holds if and only if the length-`k`
factor at `p` appears as an infix of the strict prefix `S.take (p + k - 1)`. -/
theorem lzReproducible_iff_isInfix {S : List α} {p k : ℕ} (hk : 1 ≤ k)
    (hpk : p + k ≤ S.length) :
    lzReproducible S p k ↔ (S.drop p).take k <:+: S.take (p + k - 1) := by
  constructor
  · rintro ⟨j, hjp, hj⟩
    have hle : k ≤ p + k - 1 - j := by omega
    have hdrop : ((S.take (p + k - 1)).drop j).take k = (S.drop j).take k := by
      rw [List.drop_take, List.take_take, Nat.min_eq_left hle]
    rw [← hj, ← hdrop]
    refine ⟨(S.take (p + k - 1)).take j, ((S.take (p + k - 1)).drop j).drop k, ?_⟩
    rw [List.append_assoc, List.take_append_drop, List.take_append_drop]
  · rintro ⟨u, v, huv⟩
    have hlen :
        u.length + ((S.drop p).take k).length + v.length = (S.take (p + k - 1)).length := by
      simpa [List.length_append, Nat.add_assoc] using congrArg List.length huv
    have hlen_w : ((S.drop p).take k).length = k := by simp; omega
    have hlen_pre : (S.take (p + k - 1)).length = p + k - 1 := by simp; omega
    rw [hlen_w, hlen_pre] at hlen
    have hj_lt : u.length < p := by omega
    have hle : k ≤ p + k - 1 - u.length := by omega
    refine ⟨u.length, hj_lt, ?_⟩
    have hdrop := congrArg (fun l ↦ (l.drop u.length).take k) huv
    rw [List.append_assoc, List.drop_left' rfl, List.take_append_of_le_length (by omega),
      List.take_of_length_le (by omega), List.drop_take, List.take_take,
      Nat.min_eq_left hle] at hdrop
    exact hdrop.symm

/-- Reproducibility is invariant under postcomposition with an injective alphabet map. -/
theorem lzReproducible_map_of_injective {β : Type*} (S : List α) {f : α → β}
    (hf : Function.Injective f) (p k : ℕ) :
    lzReproducible (S.map f) p k ↔ lzReproducible S p k := by
  simp only [lzReproducible_iff, ← List.map_drop, ← List.map_take]
  refine exists_congr fun j ↦ and_congr_right fun _ ↦ ?_
  exact ⟨fun h ↦ List.map_injective_iff.mpr hf h, fun h ↦ congrArg (List.map f) h⟩

end Reproducibility

/-! ### 2. Exhaustive LZ76 phrase length -/

section PhraseLen

variable {α : Type*} [DecidableEq α]

/-- Fuel-bounded greedy search helper for `lzPhraseLen`, testing candidate lengths `k, k + 1, ...`
until reaching the end of `S` or a non-reproducible factor. -/
@[expose]
def lzPhraseLenLoop (S : List α) (p : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | fuel + 1, k =>
    if S.length ≤ p + k then S.length - p
    else if lzReproducible S p k then lzPhraseLenLoop S p fuel (k + 1)
    else k

private lemma lzPhraseLenLoop_spec (S : List α) (p fuel k : ℕ)
    (hpk : p + k ≤ S.length) (hfuel : S.length + 1 = p + k + fuel) (hk : 1 ≤ k) :
    k ≤ lzPhraseLenLoop S p fuel k ∧
      p + lzPhraseLenLoop S p fuel k ≤ S.length ∧
      (p + lzPhraseLenLoop S p fuel k = S.length ∨
        ¬ lzReproducible S p (lzPhraseLenLoop S p fuel k)) ∧
      ∀ m, k ≤ m → m < lzPhraseLenLoop S p fuel k → lzReproducible S p m := by
  induction fuel generalizing k with
  | zero => omega
  | succ fuel ih =>
    unfold lzPhraseLenLoop
    split_ifs with hle hrep
    · exact ⟨by omega, by omega, Or.inl (by omega), fun m hm1 hm2 ↦ by omega⟩
    · have hih := ih (k + 1) (by omega) (by omega) (by omega)
      refine ⟨by omega, hih.2.1, hih.2.2.1, fun m hm1 hm2 ↦ ?_⟩
      rcases Nat.eq_or_lt_of_le hm1 with rfl | hlt
      · exact hrep
      · exact hih.2.2.2 m hlt hm2
    · exact ⟨le_rfl, hpk, Or.inr hrep, fun m hm1 hm2 ↦ by omega⟩

/-- Length of the next LZ76 phrase in `S` starting at index `p`: returns `0` when `S.length ≤ p`,
and otherwise returns the least `k ≥ 1` such that `p + k = S.length ∨ ¬ lzReproducible S p k`. -/
@[expose]
def lzPhraseLen (S : List α) (p : ℕ) : ℕ :=
  if S.length ≤ p then 0 else lzPhraseLenLoop S p (S.length - p) 1

/-- When `S.length ≤ p`, `lzPhraseLen S p = 0`. -/
theorem lzPhraseLen_of_le {S : List α} {p : ℕ} (hp : S.length ≤ p) : lzPhraseLen S p = 0 := by
  simp [lzPhraseLen, hp]

/-- The empty list has phrase length `0` at every position. -/
@[simp, grind =]
theorem lzPhraseLen_nil (p : ℕ) : lzPhraseLen ([] : List α) p = 0 :=
  lzPhraseLen_of_le (Nat.zero_le p)

/-- At any valid index `p < S.length`, the LZ76 phrase length is at least `1`. -/
theorem one_le_lzPhraseLen {S : List α} {p : ℕ} (hp : p < S.length) : 1 ≤ lzPhraseLen S p := by
  simp only [lzPhraseLen, Nat.not_le_of_gt hp, ↓reduceIte]
  exact (lzPhraseLenLoop_spec S p (S.length - p) 1 hp (by omega) le_rfl).1

/-- For `p ≤ S.length`, the next phrase endpoint `p + lzPhraseLen S p` never exceeds `S.length`. -/
theorem add_lzPhraseLen_le {S : List α} {p : ℕ} (hp : p ≤ S.length) :
    p + lzPhraseLen S p ≤ S.length := by
  by_cases hlt : p < S.length
  · simp only [lzPhraseLen, Nat.not_le_of_gt hlt, ↓reduceIte]
    exact (lzPhraseLenLoop_spec S p (S.length - p) 1 hlt (by omega) le_rfl).2.1
  · have hle : S.length ≤ p := Nat.le_of_not_lt hlt
    rw [lzPhraseLen_of_le hle]
    omega

/-- Bound `lzPhraseLen S p ≤ S.length - p` valid for all indices `p`. -/
theorem lzPhraseLen_le_sub (S : List α) (p : ℕ) : lzPhraseLen S p ≤ S.length - p := by
  by_cases hp : p ≤ S.length
  · have := add_lzPhraseLen_le hp
    omega
  · rw [lzPhraseLen_of_le (Nat.le_of_not_ge hp)]
    exact Nat.zero_le _

/-- At any `p < S.length`, either the phrase reaches the end of `S` or the full phrase of length
`lzPhraseLen S p` is not LZ-reproducible. -/
theorem lzPhraseLen_eq_sub_or_not_lzReproducible {S : List α} {p : ℕ} (hp : p < S.length) :
    p + lzPhraseLen S p = S.length ∨ ¬ lzReproducible S p (lzPhraseLen S p) := by
  simp only [lzPhraseLen, Nat.not_le_of_gt hp, ↓reduceIte]
  exact (lzPhraseLenLoop_spec S p (S.length - p) 1 hp (by omega) le_rfl).2.2.1

/-- Whenever a phrase ends strictly before the end of `S` (`p + lzPhraseLen S p < S.length`), the
full phrase is not LZ-reproducible from an earlier position. -/
theorem not_lzReproducible_lzPhraseLen_of_lt {S : List α} {p : ℕ}
    (h : p + lzPhraseLen S p < S.length) : ¬ lzReproducible S p (lzPhraseLen S p) := by
  have hp : p < S.length := Nat.lt_of_le_of_lt (Nat.le_add_right p _) h
  rcases lzPhraseLen_eq_sub_or_not_lzReproducible hp with heq | hnot
  · omega
  · exact hnot

/-- Every proper nonempty prefix of length `1 ≤ m < lzPhraseLen S p` is LZ-reproducible. -/
theorem lzReproducible_of_lt_lzPhraseLen {S : List α} {p m : ℕ} (hm : 1 ≤ m)
    (h : m < lzPhraseLen S p) : lzReproducible S p m := by
  by_cases hp : S.length ≤ p
  · rw [lzPhraseLen_of_le hp] at h
    omega
  · have hlt : p < S.length := Nat.lt_of_not_le hp
    simp only [lzPhraseLen, hp, ↓reduceIte] at h
    exact (lzPhraseLenLoop_spec S p (S.length - p) 1 hlt (by omega) le_rfl).2.2.2 m hm h

/-- At any strictly positive index `0 < p`, the prefix of length `lzPhraseLen S p - 1` is
LZ-reproducible from an earlier position. -/
theorem lzReproducible_pred_lzPhraseLen {S : List α} {p : ℕ} (hp : 0 < p) :
    lzReproducible S p (lzPhraseLen S p - 1) := by
  by_cases hlen : lzPhraseLen S p ≤ 1
  · have hsub : lzPhraseLen S p - 1 = 0 := by omega
    rw [hsub]
    exact lzReproducible_zero_right S hp
  · have hm : 1 ≤ lzPhraseLen S p - 1 := by omega
    have hlt : lzPhraseLen S p - 1 < lzPhraseLen S p := by omega
    exact lzReproducible_of_lt_lzPhraseLen hm hlt

/-- Exact threshold characterization of strict lower bounds on `lzPhraseLen S p`. -/
theorem lt_lzPhraseLen_iff {S : List α} {p m : ℕ} (hp : p < S.length) (hm : 1 ≤ m) :
    m < lzPhraseLen S p ↔ p + m < S.length ∧ lzReproducible S p m := by
  constructor
  · intro hlt
    have hle := add_lzPhraseLen_le hp.le
    exact ⟨by omega, lzReproducible_of_lt_lzPhraseLen hm hlt⟩
  · rintro ⟨hpm, hrep⟩
    by_contra hge
    have hle : lzPhraseLen S p ≤ m := Nat.le_of_not_lt hge
    have hnot : ¬ lzReproducible S p (lzPhraseLen S p) :=
      not_lzReproducible_lzPhraseLen_of_lt (by omega)
    exact hnot (lzReproducible_of_le hle hrep)

/-- Exact characterization of `lzPhraseLen S p = k` at a valid index `p < S.length`. -/
theorem lzPhraseLen_eq_iff {S : List α} {p k : ℕ} (hp : p < S.length) (hk : 1 ≤ k)
    (hpk : p + k ≤ S.length) :
    lzPhraseLen S p = k ↔
      (p + k = S.length ∨ ¬ lzReproducible S p k) ∧
      ∀ m, 1 ≤ m → m < k → lzReproducible S p m := by
  constructor
  · rintro rfl
    exact ⟨lzPhraseLen_eq_sub_or_not_lzReproducible hp,
      fun m hm1 hm2 ↦ lzReproducible_of_lt_lzPhraseLen hm1 hm2⟩
  · rintro ⟨hstop, hprev⟩
    have h1 := one_le_lzPhraseLen hp
    have hle := add_lzPhraseLen_le hp.le
    rcases Nat.lt_trichotomy (lzPhraseLen S p) k with hlt | heq | hgt
    · have hnot : ¬ lzReproducible S p (lzPhraseLen S p) :=
        not_lzReproducible_lzPhraseLen_of_lt (by omega)
      exact absurd (hprev (lzPhraseLen S p) h1 hlt) hnot
    · exact heq
    · have hrep : lzReproducible S p k := lzReproducible_of_lt_lzPhraseLen hk hgt
      rcases hstop with heq | hnot
      · omega
      · exact absurd hrep hnot

/-- At position `0` of any nonempty list, the first LZ76 phrase always has length `1`. -/
theorem lzPhraseLen_zero_of_ne_nil {S : List α} (hS : S ≠ []) : lzPhraseLen S 0 = 1 := by
  have hp : 0 < S.length := List.length_pos_of_ne_nil hS
  rw [lzPhraseLen_eq_iff hp le_rfl (by omega)]
  exact ⟨Or.inr (lzReproducible_zero_left S 1), fun m hm1 hm2 ↦ by omega⟩

/-- At position `0` of a cons list, the first LZ76 phrase has length `1`. -/
@[simp, grind =]
theorem lzPhraseLen_cons_zero (a : α) (S : List α) : lzPhraseLen (a :: S) 0 = 1 :=
  lzPhraseLen_zero_of_ne_nil (List.cons_ne_nil a S)

end PhraseLen

/-! ### 3. Exhaustive LZ76 parsing and structural properties -/

section Parsing

variable {α : Type*} [DecidableEq α]

/-- Fuel-bounded tail decomposition helper for `lzParseAux`. -/
@[expose]
def lzParseLoop (S : List α) : ℕ → ℕ → List (List α)
  | 0, _ => []
  | fuel + 1, p =>
    if S.length ≤ p then []
    else
      let k := lzPhraseLen S p
      (S.drop p).take k :: lzParseLoop S fuel (p + k)

/-- Recursive LZ76 exhaustive phrase decomposition of `S` starting from position `p`. Returns `[]`
when `S.length ≤ p`, and otherwise prepends `(S.drop p).take (lzPhraseLen S p)` and recurses at
`p + lzPhraseLen S p`. -/
@[expose]
def lzParseAux (S : List α) (p : ℕ) : List (List α) :=
  lzParseLoop S (S.length - p) p

private lemma lzParseLoop_eq_of_le (S : List α) :
    ∀ fuel₁ fuel₂ p : ℕ, S.length - p ≤ fuel₁ → S.length - p ≤ fuel₂ →
      lzParseLoop S fuel₁ p = lzParseLoop S fuel₂ p
  | 0, 0, _, _, _ => rfl
  | 0, fuel₂ + 1, p, h₁, _ => by
    have hp : S.length ≤ p := by omega
    simp [lzParseLoop, hp]
  | fuel₁ + 1, 0, p, _, h₂ => by
    have hp : S.length ≤ p := by omega
    simp [lzParseLoop, hp]
  | fuel₁ + 1, fuel₂ + 1, p, h₁, h₂ => by
    by_cases hp : S.length ≤ p
    · simp [lzParseLoop, hp]
    · have hlt : p < S.length := Nat.lt_of_not_le hp
      have hk := one_le_lzPhraseLen hlt
      simp only [lzParseLoop, hp, ↓reduceIte]
      congr 1
      exact lzParseLoop_eq_of_le S fuel₁ fuel₂ (p + lzPhraseLen S p) (by omega) (by omega)

/-- When `S.length ≤ p`, `lzParseAux S p = []`. -/
theorem lzParseAux_of_le {S : List α} {p : ℕ} (hp : S.length ≤ p) : lzParseAux S p = [] := by
  have hsub : S.length - p = 0 := Nat.sub_eq_zero_of_le hp
  rw [lzParseAux, hsub, lzParseLoop]

/-- Unfolding equation for `lzParseAux S p` when `p < S.length`. -/
theorem lzParseAux_of_lt {S : List α} {p : ℕ} (hp : p < S.length) :
    lzParseAux S p =
      (S.drop p).take (lzPhraseLen S p) :: lzParseAux S (p + lzPhraseLen S p) := by
  have hpos : 0 < S.length - p := Nat.sub_pos_of_lt hp
  obtain ⟨fuel, hfuel⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
  have hnle : ¬ S.length ≤ p := Nat.not_le_of_gt hp
  simp only [lzParseAux, hfuel, lzParseLoop, hnle, ↓reduceIte]
  congr 1
  have hk := one_le_lzPhraseLen hp
  exact lzParseLoop_eq_of_le S fuel (S.length - (p + lzPhraseLen S p)) (p + lzPhraseLen S p)
    (by omega) le_rfl

/-- Full piecewise recurrence equation for `lzParseAux`. -/
theorem lzParseAux_eq (S : List α) (p : ℕ) :
    lzParseAux S p =
      if S.length ≤ p then []
      else (S.drop p).take (lzPhraseLen S p) :: lzParseAux S (p + lzPhraseLen S p) := by
  by_cases hp : S.length ≤ p
  · simp [hp, lzParseAux_of_le hp]
  · simp [hp, lzParseAux_of_lt (Nat.lt_of_not_le hp)]

/-- The empty list has empty `lzParseAux` at every position. -/
@[simp, grind =]
theorem lzParseAux_nil (p : ℕ) : lzParseAux ([] : List α) p = [] :=
  lzParseAux_of_le (Nat.zero_le p)

private lemma lzParseAux_recOn (S : List α) (P : ℕ → Prop)
    (hle : ∀ p, S.length ≤ p → P p)
    (hlt : ∀ p, p < S.length → P (p + lzPhraseLen S p) → P p) : ∀ p, P p := by
  intro p
  have hstrong : ∀ n q, S.length - q ≤ n → P q := by
    intro n
    induction n with
    | zero => intro q hq; exact hle q (by omega)
    | succ n ih =>
      intro q hq
      by_cases hlt_q : q < S.length
      · have hk := one_le_lzPhraseLen hlt_q
        exact hlt q hlt_q (ih (q + lzPhraseLen S q) (by omega))
      · exact hle q (Nat.le_of_not_lt hlt_q)
  exact hstrong (S.length - p) p le_rfl

/-- Exhaustive Lempel--Ziv (LZ76) phrase decomposition of `S`. -/
@[expose]
def lzParse (S : List α) : List (List α) :=
  lzParseAux S 0

/-- Definitional unfolding of `lzParse`. -/
theorem lzParse_def (S : List α) : lzParse S = lzParseAux S 0 := rfl

/-- The LZ76 parse of the empty list is empty. -/
@[simp, grind =]
theorem lzParse_nil : lzParse ([] : List α) = [] := by
  simp [lzParse_def]

/-- The LZ76 parse of a singleton list `[a]` is `[[a]]`. -/
@[simp, grind =]
theorem lzParse_singleton (a : α) : lzParse [a] = [[a]] := by
  rw [lzParse_def, lzParseAux_of_lt (by simp)]
  simp [lzParseAux_of_le]

/-- The Lempel--Ziv (LZ76) complexity of `S`, defined as the number of phrases
`(lzParse S).length`. -/
@[expose]
def lzComplexity (S : List α) : ℕ :=
  (lzParse S).length

/-- Definitional unfolding of `lzComplexity`. -/
theorem lzComplexity_def (S : List α) : lzComplexity S = (lzParse S).length := rfl

/-- The empty list has LZ76 complexity `0`. -/
@[simp, grind =]
theorem lzComplexity_nil : lzComplexity ([] : List α) = 0 := by
  simp [lzComplexity_def]

/-- Every singleton list `[a]` has LZ76 complexity `1`. -/
@[simp, grind =]
theorem lzComplexity_singleton (a : α) : lzComplexity [a] = 1 := by
  simp [lzComplexity_def]

private lemma lzParseAux_flatten (S : List α) (p : ℕ) : (lzParseAux S p).flatten = S.drop p := by
  refine lzParseAux_recOn S (fun q ↦ (lzParseAux S q).flatten = S.drop q) ?_ ?_ p
  · intro q hq
    rw [lzParseAux_of_le hq, List.flatten_nil, List.drop_of_length_le hq]
  · intro q hq ih
    rw [lzParseAux_of_lt hq, List.flatten_cons, ih, List.drop_take_append_drop]

/-- Lossless reconstruction: flattening the LZ76 parse recovers the original list `S`. -/
@[simp, grind =]
theorem lzParse_flatten (S : List α) : (lzParse S).flatten = S := by
  simpa [lzParse_def] using lzParseAux_flatten S 0

private lemma forall_ne_nil_mem_lzParseAux (S : List α) (p : ℕ) :
    ∀ w ∈ lzParseAux S p, w ≠ [] := by
  refine lzParseAux_recOn S (fun q ↦ ∀ w ∈ lzParseAux S q, w ≠ []) ?_ ?_ p
  · intro q hq w hw
    rw [lzParseAux_of_le hq] at hw
    cases hw
  · intro q hq ih w hw
    rw [lzParseAux_of_lt hq, List.mem_cons] at hw
    rcases hw with rfl | hw
    · intro hnil
      have hlen : ((S.drop q).take (lzPhraseLen S q)).length = lzPhraseLen S q := by
        have := add_lzPhraseLen_le hq.le
        simp; omega
      have h1 := one_le_lzPhraseLen hq
      rw [hnil, List.length_nil] at hlen
      omega
    · exact ih w hw

/-- Every phrase produced by the LZ76 parse is nonempty. -/
theorem forall_ne_nil_mem_lzParse (S : List α) : ∀ w ∈ lzParse S, w ≠ [] :=
  forall_ne_nil_mem_lzParseAux S 0

/-- Every nonempty list has LZ76 complexity at least `1`. -/
theorem one_le_lzComplexity_of_ne_nil {S : List α} (hS : S ≠ []) : 1 ≤ lzComplexity S := by
  refine Nat.pos_of_ne_zero fun hz ↦ hS ?_
  have hnil : lzParse S = [] := List.eq_nil_of_length_eq_zero (by simpa [lzComplexity_def] using hz)
  have hflat := lzParse_flatten S
  rw [hnil, List.flatten_nil] at hflat
  exact hflat.symm

private lemma length_lzParseAux_le (S : List α) (p : ℕ) :
    (lzParseAux S p).length ≤ S.length - p := by
  refine lzParseAux_recOn S (fun q ↦ (lzParseAux S q).length ≤ S.length - q) ?_ ?_ p
  · intro q hq
    simp [lzParseAux_of_le hq]
  · intro q hq ih
    rw [lzParseAux_of_lt hq, List.length_cons]
    have h1 := one_le_lzPhraseLen hq
    omega

/-- The LZ76 complexity of a list never exceeds its length. -/
theorem lzComplexity_le_length (S : List α) : lzComplexity S ≤ S.length := by
  simpa [lzComplexity_def, lzParse_def] using length_lzParseAux_le S 0

/-- The LZ76 parse of a constant list `List.replicate n a` of length `n ≥ 2` consists of two
phrases: `[a]` followed by `List.replicate (n - 1) a`. -/
theorem lzParse_replicate (a : α) {n : ℕ} (hn : 2 ≤ n) :
    lzParse (List.replicate n a) = [[a], List.replicate (n - 1) a] := by
  let S := List.replicate n a
  have hlen : S.length = n := List.length_replicate
  have hp0 : 0 < S.length := by omega
  have h0 : lzPhraseLen S 0 = 1 := lzPhraseLen_zero_of_ne_nil (by simp [S]; omega)
  have hp1 : 1 < S.length := by omega
  have h1 : lzPhraseLen S 1 = n - 1 := by
    rw [lzPhraseLen_eq_iff hp1 (by omega) (by omega)]
    refine ⟨Or.inl (by omega), fun m _hm1 hm2 ↦ ?_⟩
    refine ⟨0, Nat.zero_lt_one, ?_⟩
    simp [S, List.drop_replicate, List.take_replicate, Nat.min_eq_left (show m ≤ n by omega),
      Nat.min_eq_left (show m ≤ n - 1 by omega)]
  have hdrop0 : (S.drop 0).take 1 = [a] := by
    simp [S, List.take_replicate, Nat.min_eq_left (show 1 ≤ n by omega)]
  have hdrop1 : (S.drop 1).take (n - 1) = List.replicate (n - 1) a := by
    simp [S, List.drop_replicate, List.take_replicate]
  rw [lzParse_def, lzParseAux_of_lt hp0, h0, hdrop0, Nat.zero_add, lzParseAux_of_lt hp1, h1,
    hdrop1, lzParseAux_of_le (by omega)]

/-- Any constant list `List.replicate n a` of length `n ≥ 2` has LZ76 complexity `2`. -/
theorem lzComplexity_replicate (a : α) {n : ℕ} (hn : 2 ≤ n) :
    lzComplexity (List.replicate n a) = 2 := by
  rw [lzComplexity_def, lzParse_replicate a hn]
  rfl

end Parsing

/-! ### 4. Functoriality under injective alphabet maps -/

section Map

variable {α β : Type*} [DecidableEq α] [DecidableEq β]

private lemma lzPhraseLen_map_of_injective (S : List α) {f : α → β}
    (hf : Function.Injective f) (p : ℕ) :
    lzPhraseLen (S.map f) p = lzPhraseLen S p := by
  by_cases hp : S.length ≤ p
  · rw [lzPhraseLen_of_le (by simpa using hp), lzPhraseLen_of_le hp]
  · have hlt : p < S.length := Nat.lt_of_not_le hp
    have hlt_map : p < (S.map f).length := by simpa using hlt
    rw [lzPhraseLen_eq_iff hlt_map (one_le_lzPhraseLen hlt)
      (by simpa using add_lzPhraseLen_le hlt.le)]
    refine ⟨?_, fun m hm1 hm2 ↦ ?_⟩
    · rcases lzPhraseLen_eq_sub_or_not_lzReproducible hlt with heq | hnot
      · exact Or.inl (by simpa using heq)
      · exact Or.inr (by rwa [lzReproducible_map_of_injective S hf])
    · exact (lzReproducible_map_of_injective S hf p m).mpr
        (lzReproducible_of_lt_lzPhraseLen hm1 hm2)

/-- Mapping a list through an injective alphabet function maps the LZ76 parse phrasewise. -/
theorem lzParse_map_of_injective (S : List α) {f : α → β} (hf : Function.Injective f) :
    lzParse (S.map f) = (lzParse S).map (List.map f) := by
  suffices h : ∀ p, lzParseAux (S.map f) p = (lzParseAux S p).map (List.map f) by
    simpa [lzParse_def] using h 0
  refine lzParseAux_recOn S
    (fun q ↦ lzParseAux (S.map f) q = (lzParseAux S q).map (List.map f)) ?_ ?_
  · intro q hq
    rw [lzParseAux_of_le (by simpa using hq), lzParseAux_of_le hq, List.map_nil]
  · intro q hq ih
    rw [lzParseAux_of_lt (by simpa using hq), lzParseAux_of_lt hq,
      lzPhraseLen_map_of_injective S hf q, ih, List.map_cons, List.map_take, List.map_drop]

/-- LZ76 complexity is invariant under injective relabelings of the alphabet. -/
theorem lzComplexity_map_of_injective (S : List α) {f : α → β} (hf : Function.Injective f) :
    lzComplexity (S.map f) = lzComplexity S := by
  simp [lzComplexity_def, lzParse_map_of_injective S hf]

/-- LZ76 complexity of binary words is invariant under bitwise complementation. -/
theorem lzComplexity_map_not (S : List Bool) : lzComplexity (S.map Bool.not) = lzComplexity S :=
  lzComplexity_map_of_injective S fun _ _ h ↦
    Bool.not_eq_not.mp (by simpa using congrArg Bool.not h)

end Map

/-! ### 5. Periodicity upper bound and distinctness lower bounds -/

section PeriodicityAndDistinctness

variable {α : Type*} [DecidableEq α]

private lemma lzPhraseLen_of_periodic {S : List α} {T p : ℕ}
    (hT : 1 ≤ T) (hper : ∀ (i : ℕ) (hi : i + T < S.length), S[i + T] = S[i])
    (hTp : T ≤ p) (hp : p < S.length) :
    lzPhraseLen S p = S.length - p := by
  rw [lzPhraseLen_eq_iff hp (by omega) (by omega)]
  refine ⟨Or.inl (by omega), fun m _hm1 hm2 ↦ ?_⟩
  refine ⟨p - T, by omega, ?_⟩
  refine List.ext_getElem ?_ fun t ht1 ht2 ↦ ?_
  · have h1 : m ≤ S.length - (p - T) := by omega
    have h2 : m ≤ S.length - p := by omega
    simp [h1, h2]
  · simp only [List.getElem_take, List.getElem_drop]
    have hidx : p - T + t + T = p + t := by omega
    have hlt_len : p - T + t + T < S.length := by
      have : t < m := by
        simpa [Nat.min_eq_left (show m ≤ S.length - (p - T) by omega)] using ht1
      omega
    have heq := hper (p - T + t) hlt_len
    simpa [hidx, Nat.add_assoc] using heq.symm

/-- **Periodicity upper bound**: if `S` is eventually `T`-periodic with period `T ≥ 1` (meaning
`S[i + T] = S[i]` whenever `i + T < S.length`), then `lzComplexity S ≤ T + 1`. -/
theorem lzComplexity_le_of_periodic {S : List α} {T : ℕ} (hT : 1 ≤ T)
    (hper : ∀ (i : ℕ) (hi : i + T < S.length), S[i + T] = S[i]) :
    lzComplexity S ≤ T + 1 := by
  suffices h : ∀ p, (lzParseAux S p).length ≤ T - p + 1 by
    simpa [lzComplexity_def, lzParse_def] using h 0
  refine lzParseAux_recOn S (fun q ↦ (lzParseAux S q).length ≤ T - q + 1) ?_ ?_
  · intro q hq
    simp [lzParseAux_of_le hq]
  · intro q hq ih
    rw [lzParseAux_of_lt hq, List.length_cons]
    by_cases hTq : T ≤ q
    · have hlen := lzPhraseLen_of_periodic hT hper hTq hq
      rw [hlen, Nat.add_sub_of_le hq.le, lzParseAux_of_le le_rfl, List.length_nil]
      omega
    · have hk := one_le_lzPhraseLen hq
      omega

private lemma nodup_dropLast_lzParseAux (S : List α) (p : ℕ) :
    (lzParseAux S p).dropLast.Nodup ∧
      ∀ w ∈ (lzParseAux S p).dropLast, ∀ j < p, (S.drop j).take w.length ≠ w := by
  refine lzParseAux_recOn S
    (fun q ↦ (lzParseAux S q).dropLast.Nodup ∧
      ∀ w ∈ (lzParseAux S q).dropLast, ∀ j < q, (S.drop j).take w.length ≠ w) ?_ ?_ p
  · intro q hq
    simp [lzParseAux_of_le hq]
  · intro q hq ih
    rw [lzParseAux_of_lt hq]
    set k := lzPhraseLen S q
    set w := (S.drop q).take k
    set rest := lzParseAux S (q + k)
    by_cases hrest : rest = []
    · simp [hrest]
    · have hqk : q + k < S.length := by
        by_contra hge
        exact hrest (lzParseAux_of_le (Nat.le_of_not_lt hge))
      have hw_len : w.length = k := by
        have := add_lzPhraseLen_le hq.le
        simp [w]; omega
      have hnot : ¬ lzReproducible S q k := not_lzReproducible_lzPhraseLen_of_lt hqk
      have hw_not_prev : ∀ j < q, (S.drop j).take w.length ≠ w := by
        intro j hjq heq
        exact hnot ⟨j, hjq, by simpa [hw_len] using heq⟩
      have hw_not_mem : w ∉ rest.dropLast := by
        intro hwmem
        have h1 : 1 ≤ k := one_le_lzPhraseLen hq
        exact ih.2 w hwmem q (by omega) (by rw [hw_len])
      rw [List.dropLast_cons_of_ne_nil hrest]
      refine ⟨List.nodup_cons.mpr ⟨hw_not_mem, ih.1⟩, fun u hu j hjq ↦ ?_⟩
      rcases List.mem_cons.mp hu with rfl | hu_rest
      · exact hw_not_prev j hjq
      · exact ih.2 u hu_rest j (by omega)

/-- **Phrase distinctness**: all non-final phrases in `lzParse S` are pairwise distinct, i.e.,
`(lzParse S).dropLast.Nodup`. -/
theorem nodup_dropLast_lzParse (S : List α) : (lzParse S).dropLast.Nodup :=
  (nodup_dropLast_lzParseAux S 0).1

/-- **Non-periodicity lower bound**: if `1 ≤ T` and `T + 1 < lzComplexity S`, then `S` fails to be
`T`-periodic at some index `i` with `i + T < S.length`. -/
theorem not_periodic_of_lt_lzComplexity {S : List α} {T : ℕ} (hT : 1 ≤ T)
    (h : T + 1 < lzComplexity S) :
    ∃ (i : ℕ) (hi : i + T < S.length), S[i + T] ≠ S[i] := by
  by_contra hper
  push Not at hper
  have hle := lzComplexity_le_of_periodic hT hper
  omega

end PeriodicityAndDistinctness

/-! ### 6. Concrete periodic and aperiodic binary witnesses -/

section Witnesses

/-- Alternating binary list `[false, true, false, true, ...]` of length `n`. -/
@[expose]
def altBoolList (n : ℕ) : List Bool :=
  List.ofFn fun i : Fin n ↦ decide (i.1 % 2 = 1)

/-- Definitional unfolding of `altBoolList`. -/
theorem altBoolList_def (n : ℕ) :
    altBoolList n = List.ofFn (fun i : Fin n ↦ decide (i.1 % 2 = 1)) := rfl

/-- The alternating binary list `altBoolList n` has length `n`. -/
@[simp, grind =]
theorem length_altBoolList (n : ℕ) : (altBoolList n).length = n := by
  simp [altBoolList]

/-- Element lookup in `altBoolList n` at index `i < (altBoolList n).length`. -/
@[simp, grind =]
theorem getElem_altBoolList (n i : ℕ) (hi : i < (altBoolList n).length) :
    (altBoolList n)[i] = decide (i % 2 = 1) := by
  simp [altBoolList]

/-- Every alternating binary list `altBoolList n` has LZ76 complexity at most `3`. -/
theorem lzComplexity_altBoolList_le (n : ℕ) : lzComplexity (altBoolList n) ≤ 3 := by
  refine lzComplexity_le_of_periodic (T := 2) (by decide) fun i hi ↦ ?_
  simp [Nat.add_mod_right]

/-- Sharpness witness for the alternating complexity bound: `lzComplexity (altBoolList 3) = 3`. -/
theorem lzComplexity_altBoolList_three : lzComplexity (altBoolList 3) = 3 := by
  decide

/-- Concrete length-`13` binary witness with high LZ76 complexity (`6`). -/
@[expose]
def aperiodicBoolWitness : List Bool :=
  [false, true, true, false, false, true, false, true, true, true, false, false, false]

/-- Definitional unfolding of `aperiodicBoolWitness`. -/
theorem aperiodicBoolWitness_def :
    aperiodicBoolWitness =
      [false, true, true, false, false, true, false, true, true, true, false, false, false] :=
  rfl

/-- `aperiodicBoolWitness` has length `13`. -/
theorem length_aperiodicBoolWitness : aperiodicBoolWitness.length = 13 := rfl

/-- Exact LZ76 complexity of `aperiodicBoolWitness`: `lzComplexity aperiodicBoolWitness = 6`. -/
theorem lzComplexity_aperiodicBoolWitness : lzComplexity aperiodicBoolWitness = 6 := by
  decide

/-- `aperiodicBoolWitness` has LZ76 complexity at least `6`. -/
theorem six_le_lzComplexity_aperiodicBoolWitness : 6 ≤ lzComplexity aperiodicBoolWitness := by
  rw [lzComplexity_aperiodicBoolWitness]

/-- `aperiodicBoolWitness` is not `T`-periodic for any period `1 ≤ T ≤ 4`. -/
theorem not_periodic_aperiodicBoolWitness {T : ℕ} (hT1 : 1 ≤ T) (hT4 : T ≤ 4) :
    ∃ (i : ℕ) (hi : i + T < aperiodicBoolWitness.length),
      aperiodicBoolWitness[i + T] ≠ aperiodicBoolWitness[i] :=
  not_periodic_of_lt_lzComplexity hT1 (by rw [lzComplexity_aperiodicBoolWitness]; omega)

/-- Existence of a binary list of length `≤ 20` with LZ76 complexity `≥ 6`, certifying
non-periodicity for every period `1 ≤ T ≤ 4`. -/
theorem exists_bool_high_lzComplexity_not_periodic :
    ∃ w : List Bool, w.length ≤ 20 ∧ 6 ≤ lzComplexity w ∧
      ∀ T : ℕ, 1 ≤ T → T ≤ 4 → ∃ (i : ℕ) (hi : i + T < w.length), w[i + T] ≠ w[i] :=
  ⟨aperiodicBoolWitness, by rw [length_aperiodicBoolWitness]; omega,
    six_le_lzComplexity_aperiodicBoolWitness,
    fun _ h1 h4 ↦ not_periodic_aperiodicBoolWitness h1 h4⟩

end Witnesses

end PaperLib.InformationTheory
