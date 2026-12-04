module

public import PaperLib.Combinatorics.Words.BlockSubstitution.Basic
public import PaperLib.Combinatorics.Words.Period
public import PaperLib.Combinatorics.Words.Primitivity
public import Mathlib.Basic.ENNReal.Real
public import Mathlib.Order.LiminfLimsup

import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Finite-Word Exponents, Asymptotic Critical Exponents, and Long Fractional Powers

This module develops exact minimal-period exponents of finite words (`List.wordExponentRat`,
`List.wordExponent`), bridges them to `PaperLib.InfiniteWord.criticalExponent`, defines the
asymptotic critical exponent `InfiniteWord.asymptoticCriticalExponent` (`E*(v)`) of a
right-infinite word `v : ℕ → α`, proves the unconditional equality between the period-length
`limsup` definition and the factor-length `⨅ m, ⨆_{|w| ≥ m}` characterization, and establishes
the exhaustive dichotomy between long `α`-powers and long `α⁺`-powers when `E*(v) = α < ∞`.

## Main declarations

- `List.wordExponentRat`, `List.wordExponent`: exact ratio `|w| / w.minimalPeriod` in `ℚ` and `ℝ`,
  lower/upper bounds `1 ≤ w.wordExponent ≤ |w|` on nonempty words, invariance under reversal and
  injective letter maps, and exact evaluation `(u.wordPow k).wordExponent = k` for primitive `u` and
  `2 ≤ k` via Fine and Wilf's theorem.
- `InfiniteWord.criticalExponent_eq_iSup_wordExponent`: identifies
  `PaperLib.InfiniteWord.criticalExponent` with the supremum of `ENNReal.ofReal w.wordExponent`
  over nonempty factors `w` of `v`.
- `InfiniteWord.periodExponentSup`, `InfiniteWord.asymptoticCriticalExponent`: per-period supremum
  of fractional power exponents and asymptotic critical exponent
  `Filter.limsup (periodExponentSup v) Filter.atTop` in `ENNReal`, together with rational-power and
  bounded-period characterizations and the factor-length identity
  `InfiniteWord.asymptoticCriticalExponent_eq_iInf_iSup_wordExponent`.
- `InfiniteWord.HasLongPowers`, `InfiniteWord.HasLongPlusPowers`: existence of arbitrarily long
  factors of exponent `≥ α` (resp. `≥ α + ε` for some `ε > 0`), uniform factor-length bounds under
  negation, and the exhaustive case split
  `InfiniteWord.hasLongPowers_dichotomy_of_asymptoticCriticalExponent_eq`.
-/

@[expose] public section

namespace List

section WordExponent

variable {α β : Type*}

/-- Rational exponent `|w| / w.minimalPeriod` of a finite word `w` (`0` on `[]`). -/
noncomputable def wordExponentRat (w : List α) : ℚ :=
  (w.length : ℚ) / (w.minimalPeriod : ℚ)

/-- Real exponent `|w| / w.minimalPeriod` of a finite word `w` (`0` on `[]`). -/
noncomputable def wordExponent (w : List α) : ℝ :=
  (w.length : ℝ) / (w.minimalPeriod : ℝ)

lemma wordExponentRat_def (w : List α) :
    wordExponentRat w = (w.length : ℚ) / (w.minimalPeriod : ℚ) := rfl

lemma wordExponent_def (w : List α) :
    wordExponent w = (w.length : ℝ) / (w.minimalPeriod : ℝ) := rfl

/-- `wordExponent w` equals the coercion of `wordExponentRat w` to `ℝ`. -/
lemma wordExponent_eq_cast_wordExponentRat (w : List α) :
    wordExponent w = (wordExponentRat w : ℝ) := by
  simp [wordExponent, wordExponentRat]

@[simp, grind =] lemma wordExponentRat_nil : wordExponentRat ([] : List α) = 0 := by
  simp [wordExponentRat]

@[simp, grind =] lemma wordExponent_nil : wordExponent ([] : List α) = 0 := by
  simp [wordExponent]

@[simp, grind =] lemma minimalPeriod_singleton (a : α) : [a].minimalPeriod = 1 := by
  have hp : 0 < [a].minimalPeriod := minimalPeriod_pos (cons_ne_nil a [])
  have hle : [a].minimalPeriod ≤ 1 := by simpa using minimalPeriod_le_length [a]
  omega

@[simp, grind =] lemma wordExponentRat_singleton (a : α) : wordExponentRat [a] = 1 := by
  simp [wordExponentRat]

@[simp, grind =] lemma wordExponent_singleton (a : α) : wordExponent [a] = 1 := by
  simp [wordExponent]

/-- `wordExponent w` is nonnegative for every word `w`. -/
lemma wordExponent_nonneg (w : List α) : 0 ≤ wordExponent w := by
  rw [wordExponent_def]; positivity

/-- Every nonempty word `w` has `1 ≤ wordExponent w`. -/
theorem one_le_wordExponent {w : List α} (hw : w ≠ []) : 1 ≤ wordExponent w := by
  have hp : (0 : ℝ) < (w.minimalPeriod : ℝ) := Nat.cast_pos.mpr (minimalPeriod_pos hw)
  have hle : (w.minimalPeriod : ℝ) ≤ (w.length : ℝ) := Nat.cast_le.mpr (minimalPeriod_le_length w)
  rw [wordExponent_def, one_le_div hp]
  exact hle

/-- Every finite word `w` satisfies `wordExponent w ≤ w.length`. -/
lemma wordExponent_le_length (w : List α) : wordExponent w ≤ (w.length : ℝ) := by
  by_cases hw : w = []
  · subst hw; simp
  · have hp1 : (1 : ℝ) ≤ (w.minimalPeriod : ℝ) := by
      exact_mod_cast (Nat.succ_le_of_lt (minimalPeriod_pos hw))
    rw [wordExponent_def]
    exact div_le_self (Nat.cast_nonneg _) hp1

/-- Any bounded period `p` of `w` yields the lower bound `|w| / p ≤ wordExponent w`. -/
theorem div_le_wordExponent_of_hasBoundedPeriod {w : List α} {p : ℕ}
    (hp : HasBoundedPeriod w p) : (w.length : ℝ) / (p : ℝ) ≤ wordExponent w := by
  have hw : w ≠ [] := ne_nil_of_length_pos (lt_of_lt_of_le hp.pos hp.le_length)
  have hmp_pos : (0 : ℝ) < (w.minimalPeriod : ℝ) := Nat.cast_pos.mpr (minimalPeriod_pos hw)
  have hmp_le : (w.minimalPeriod : ℝ) ≤ (p : ℝ) := Nat.cast_le.mpr (minimalPeriod_le hp)
  rw [wordExponent_def]
  exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) hmp_pos hmp_le

/-- Any positive period `p` (`PaperLib.InfiniteWord.HasWordPeriod w p`) of a nonempty word `w`
satisfies `|w| / p ≤ wordExponent w`. -/
theorem div_le_wordExponent_of_hasWordPeriod {w : List α} (hw : w ≠ []) {p : ℕ}
    (hp : PaperLib.InfiniteWord.HasWordPeriod w p) :
    (w.length : ℝ) / (p : ℝ) ≤ wordExponent w := by
  rw [PaperLib.InfiniteWord.hasWordPeriod_iff] at hp
  by_cases hle : p ≤ w.length
  · have hbp : HasBoundedPeriod w p := by
      rw [hasBoundedPeriod_iff_getElem]
      exact ⟨hp.1, hle, hp.2⟩
    exact div_le_wordExponent_of_hasBoundedPeriod hbp
  · push Not at hle
    have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.1
    have hlt1 : (w.length : ℝ) / (p : ℝ) ≤ 1 := by
      rw [div_le_one hp_pos]; exact_mod_cast (le_of_lt hle)
    exact le_trans hlt1 (one_le_wordExponent hw)

private lemma minimalPeriod_reverse_eq (w : List α) :
    w.reverse.minimalPeriod = w.minimalPeriod := by
  by_cases hw : w = []
  · subst hw; simp
  · have hwr : w.reverse ≠ [] := by simpa using hw
    refine le_antisymm ?_ ?_
    · have hbp := hasBoundedPeriod_minimalPeriod
        ⟨w.length, hasBoundedPeriod_length (length_pos_of_ne_nil hw)⟩
      simpa using minimalPeriod_le hbp.reverse
    · have hbp := hasBoundedPeriod_minimalPeriod
        ⟨w.reverse.length, hasBoundedPeriod_length (length_pos_of_ne_nil hwr)⟩
      exact minimalPeriod_le (by simpa using hbp.reverse)

/-- `wordExponent` is invariant under list reversal. -/
theorem wordExponent_reverse (w : List α) : wordExponent w.reverse = wordExponent w := by
  simp [wordExponent, minimalPeriod_reverse_eq]

private lemma minimalPeriod_map_of_injective {f : α → β} (hf : Function.Injective f) (w : List α) :
    (w.map f).minimalPeriod = w.minimalPeriod := by
  have hbp_iff : ∀ p : ℕ, HasBoundedPeriod (w.map f) p ↔ HasBoundedPeriod w p := by
    intro p
    simp only [hasBoundedPeriod_iff_take_eq_drop, length_map, ← map_take, ← map_drop,
      (map_injective_iff.mpr hf).eq_iff]
  by_cases hw : w = []
  · subst hw; simp
  · have hwm : w.map f ≠ [] := by simpa using hw
    refine le_antisymm ?_ ?_
    · have hbp := hasBoundedPeriod_minimalPeriod
        ⟨w.length, hasBoundedPeriod_length (length_pos_of_ne_nil hw)⟩
      exact minimalPeriod_le ((hbp_iff _).mpr hbp)
    · have hbp := hasBoundedPeriod_minimalPeriod
        ⟨(w.map f).length, hasBoundedPeriod_length (length_pos_of_ne_nil hwm)⟩
      exact minimalPeriod_le ((hbp_iff _).mp hbp)

/-- `wordExponent` is preserved under an injective letter map. -/
theorem wordExponent_map_of_injective {f : α → β} (hf : Function.Injective f) (w : List α) :
    wordExponent (w.map f) = wordExponent w := by
  simp [wordExponent, minimalPeriod_map_of_injective hf]

/-- For every nonempty word `u` and `1 ≤ k`, `u.length` is a bounded period of `u.wordPow k`. -/
lemma hasBoundedPeriod_wordPow {u : List α} (hu : u ≠ []) {k : ℕ} (hk : 1 ≤ k) :
    HasBoundedPeriod (u.wordPow k) u.length := by
  have hu_pos : 0 < u.length := length_pos_of_ne_nil hu
  rw [hasBoundedPeriod_iff_getElem]
  refine ⟨hu_pos, ?_, fun i hi ↦ ?_⟩
  · rw [length_wordPow]; exact Nat.le_mul_of_pos_left u.length hk
  · have hi1 : i < (u.wordPow k).length := by omega
    rw [getElem_wordPow hi1, getElem_wordPow hi]
    congr 1
    exact (Nat.add_mod_right i u.length).symm

/-- For every nonempty word `u` and `1 ≤ k`, `(k : ℝ) ≤ wordExponent (u.wordPow k)`. -/
theorem natCast_le_wordExponent_wordPow {u : List α} (hu : u ≠ []) {k : ℕ} (hk : 1 ≤ k) :
    (k : ℝ) ≤ wordExponent (u.wordPow k) := by
  have hle := div_le_wordExponent_of_hasBoundedPeriod (hasBoundedPeriod_wordPow hu hk)
  have hu_pos : (u.length : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (length_pos_of_ne_nil hu).ne'
  rw [length_wordPow, Nat.cast_mul, mul_div_cancel_right₀ _ hu_pos] at hle
  exact hle

/-- If `d` is a bounded period of `u` dividing `u.length`, then
`u = (u.take d).wordPow (|u| / d)`. -/
private lemma eq_wordPow_take_of_hasBoundedPeriod_dvd {u : List α} {d : ℕ}
    (hbp : HasBoundedPeriod u d) (hdvd : d ∣ u.length) :
    u = (u.take d).wordPow (u.length / d) := by
  have hp := (hasPeriod_iff_periodicPrefix hbp.pos hbp.le_length).mp hbp.hasPeriod
  have htake_len : (u.take d).length = d := length_take_of_le hbp.le_length
  obtain ⟨q, hq⟩ := hdvd
  have hdiv : u.length / d = q := by rw [hq, Nat.mul_div_cancel_left q hbp.pos]
  conv_lhs => rw [← hp]
  rw [hdiv, show u.length = q * (u.take d).length by rw [htake_len, hq, mul_comm],
    periodicPrefix_mul_length]

/-- For a primitive word `u` and `2 ≤ k`, the minimal period of `u.wordPow k` is `u.length`. -/
theorem minimalPeriod_wordPow_of_isPrimitive {u : List α} (hu : u.IsPrimitive) {k : ℕ}
    (hk : 2 ≤ k) : (u.wordPow k).minimalPeriod = u.length := by
  have hu_ne : u ≠ [] := hu.ne_nil
  have hu_pos : 0 < u.length := hu.length_pos
  have hbp_u : HasBoundedPeriod (u.wordPow k) u.length :=
    hasBoundedPeriod_wordPow hu_ne (by omega)
  have hmp_le : (u.wordPow k).minimalPeriod ≤ u.length := minimalPeriod_le hbp_u
  have hbp_mp : HasBoundedPeriod (u.wordPow k) (u.wordPow k).minimalPeriod :=
    hasBoundedPeriod_minimalPeriod ⟨u.length, hbp_u⟩
  have hfw : (u.wordPow k).minimalPeriod + u.length -
      Nat.gcd (u.wordPow k).minimalPeriod u.length ≤ (u.wordPow k).length := by
    have hg_pos : 0 < Nat.gcd (u.wordPow k).minimalPeriod u.length :=
      Nat.gcd_pos_of_pos_right _ hu_pos
    have h2len : 2 * u.length ≤ (u.wordPow k).length := by
      rw [length_wordPow]; exact Nat.mul_le_mul_right u.length hk
    omega
  have hbp_gcd : HasBoundedPeriod (u.wordPow k) (Nat.gcd (u.wordPow k).minimalPeriod u.length) :=
    hbp_mp.gcd hbp_u hfw
  set d := Nat.gcd (u.wordPow k).minimalPeriod u.length
  have hd_le : d ≤ u.length := Nat.le_of_dvd hu_pos (Nat.gcd_dvd_right _ _)
  have hbp_u_d : HasBoundedPeriod u d := by
    have htake : (u.wordPow k).take u.length = u := by
      obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le (show 1 ≤ k by omega)
      rw [Nat.add_comm 1 r, wordPow_succ, take_left]
    simpa [htake] using hbp_gcd.take hd_le
  have hd_eq : d = u.length := by
    by_contra hne
    have hd_lt : d < u.length := lt_of_le_of_ne hd_le hne
    have hpow := eq_wordPow_take_of_hasBoundedPeriod_dvd hbp_u_d (Nat.gcd_dvd_right _ _)
    have hq_ge2 : 2 ≤ u.length / d := by
      obtain ⟨q, hq⟩ := Nat.gcd_dvd_right (u.wordPow k).minimalPeriod u.length
      have hdiv : u.length / d = q := by rw [hq, Nat.mul_div_cancel_left q hbp_gcd.pos]
      rw [hdiv]
      rcases q with _ | _ | q
      · rw [mul_zero] at hq; omega
      · have : u.length = d := by simpa using hq
        omega
      · omega
    exact (isPrimitive_iff_not_exists_wordPow.mp hu).2 ⟨u.take d, u.length / d, hq_ge2, hpow⟩
  have hu_le_mp : u.length ≤ (u.wordPow k).minimalPeriod := by
    have hdvd : d ∣ (u.wordPow k).minimalPeriod := Nat.gcd_dvd_left _ _
    rw [hd_eq] at hdvd
    exact Nat.le_of_dvd hbp_mp.pos hdvd
  exact le_antisymm hmp_le hu_le_mp

/-- For a primitive word `u` and `2 ≤ k`, `wordExponent (u.wordPow k) = k`. -/
theorem wordExponent_wordPow_of_isPrimitive {u : List α} (hu : u.IsPrimitive) {k : ℕ}
    (hk : 2 ≤ k) : wordExponent (u.wordPow k) = (k : ℝ) := by
  have hu_pos : (u.length : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hu.length_pos.ne'
  rw [wordExponent_def, minimalPeriod_wordPow_of_isPrimitive hu hk, length_wordPow, Nat.cast_mul,
    mul_div_cancel_right₀ _ hu_pos]

end WordExponent

section Witnesses

/-- The primitive word `[false, true, false]` of length `3` and minimal period `2` has exponent
`3 / 2`. -/
lemma wordExponent_zero_one_zero_eq :
    wordExponent [false, true, false] = (3 : ℝ) / 2 := by
  have hmp : [false, true, false].minimalPeriod = 2 := by
    refine le_antisymm (minimalPeriod_le (by decide : HasBoundedPeriod [false, true, false] 2)) ?_
    by_contra hlt
    have hp := hasBoundedPeriod_minimalPeriod
      ⟨2, (by decide : HasBoundedPeriod [false, true, false] 2)⟩
    have h1 : [false, true, false].minimalPeriod = 1 := by have := hp.pos; omega
    rw [h1] at hp
    exact (by decide : ¬ HasBoundedPeriod [false, true, false] 1) hp
  rw [wordExponent_def, hmp]
  norm_num

/-- Its square `[false, true, false, false, true, false]` has minimal period `3` and exact exponent
`2`. -/
lemma wordExponent_aba_aba_eq :
    wordExponent [false, true, false, false, true, false] = 2 := by
  have hprim : [false, true, false].IsPrimitive := by
    rw [isPrimitive_iff_not_exists_wordPow]
    refine ⟨by decide, ?_⟩
    rintro ⟨z, k, hk2, hz⟩
    have hlen := congrArg length hz
    simp only [length_cons, length_nil, length_wordPow] at hlen
    rcases z with _ | ⟨a, _ | ⟨b, t⟩⟩
    · simp at hlen
    · have hk3 : k = 3 := by simp at hlen; omega
      rw [hk3] at hz
      cases a <;> simp [wordPow_def] at hz
    · simp only [length_cons] at hlen
      have hge4 : 2 * 2 ≤ k * (t.length + 1 + 1) := Nat.mul_le_mul hk2 (by omega)
      omega
  simpa [wordPow_def] using wordExponent_wordPow_of_isPrimitive hprim (k := 2) (by decide)

end Witnesses

end List

namespace InfiniteWord

open PaperLib.InfiniteWord

section CriticalAndAsymptoticExponent

variable {α β : Type*}

private lemma ennreal_div_eq_ofReal_div (a : ℕ) {b : ℕ} (hb : 0 < b) :
    (a : ENNReal) / (b : ENNReal) = ENNReal.ofReal ((a : ℝ) / (b : ℝ)) := by
  rw [ENNReal.ofReal_div_of_pos (Nat.cast_pos.mpr hb), ENNReal.ofReal_natCast,
    ENNReal.ofReal_natCast]

private lemma eq_top_of_forall_nat_le {x : ENNReal} (h : ∀ T : ℕ, (T : ENNReal) ≤ x) :
    x = ⊤ := by
  by_contra hne
  set T : ℕ := ⌊x.toReal⌋₊ + 1
  have hlt : x.toReal < (T : ℝ) := by exact_mod_cast Nat.lt_floor_add_one x.toReal
  have heq : ENNReal.ofReal x.toReal = x := ENNReal.ofReal_toReal hne
  have hlt_enn : x < (T : ENNReal) := by
    rw [← heq, ← ENNReal.ofReal_natCast]
    exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr hlt
  exact not_le_of_gt hlt_enn (h T)

/-- `PaperLib.InfiniteWord.criticalExponent v` equals the supremum of
`ENNReal.ofReal w.wordExponent` over all nonempty factors `w` of `v`. -/
theorem criticalExponent_eq_iSup_wordExponent (v : ℕ → α) :
    criticalExponent v =
      ⨆ (w : List α) (_ : List.IsFactorOfInf w v) (_ : w ≠ []),
        ENNReal.ofReal (List.wordExponent w) := by
  refine le_antisymm ?_ ?_
  · rw [criticalExponent_def]
    refine sSup_le ?_
    rintro _ ⟨w, p, hw, hfac, hper, rfl⟩
    rw [ennreal_div_eq_ofReal_div w.length (hasWordPeriod_iff.mp hper).1]
    refine le_trans (ENNReal.ofReal_le_ofReal (List.div_le_wordExponent_of_hasWordPeriod hw hper))
      ?_
    exact le_iSup₂_of_le w hfac (le_iSup_of_le hw le_rfl)
  · refine iSup₂_le fun w hfac ↦ iSup_le fun hw ↦ ?_
    have hbp := List.hasBoundedPeriod_minimalPeriod
      ⟨w.length, List.hasBoundedPeriod_length (List.length_pos_of_ne_nil hw)⟩
    rw [List.hasBoundedPeriod_iff_getElem] at hbp
    have hwp : HasWordPeriod w w.minimalPeriod := hasWordPeriod_iff.mpr ⟨hbp.1, hbp.2.2⟩
    have hle := le_criticalExponent_of_isFactorOfInf_hasWordPeriod hw hfac hwp
    rwa [ennreal_div_eq_ofReal_div w.length hbp.1, ← List.wordExponent_def] at hle

/-- Every right-infinite word `v` has `1 ≤ criticalExponent v`. -/
theorem one_le_criticalExponent (v : ℕ → α) : 1 ≤ criticalExponent v := by
  rw [criticalExponent_eq_iSup_wordExponent]
  have hw_ne : List.infPrefix v 1 ≠ [] := by simp
  have h1 : (1 : ENNReal) ≤ ENNReal.ofReal (List.wordExponent (List.infPrefix v 1)) := by
    have := ENNReal.ofReal_le_ofReal (List.one_le_wordExponent hw_ne)
    rwa [ENNReal.ofReal_one] at this
  exact le_trans h1 (le_iSup₂_of_le (List.infPrefix v 1) (List.isFactorOfInf_infPrefix v 1)
    (le_iSup_of_le hw_ne le_rfl))

/-- `criticalExponent` is invariant under injective letter maps `f : α → β`. -/
theorem criticalExponent_comp_of_injective {f : α → β} (hf : Function.Injective f) (v : ℕ → α) :
    criticalExponent (f ∘ v) = criticalExponent v := by
  rw [criticalExponent_eq_iSup_wordExponent, criticalExponent_eq_iSup_wordExponent]
  refine le_antisymm ?_ ?_
  · refine iSup₂_le fun w' hw' ↦ iSup_le fun hw'_ne ↦ ?_
    obtain ⟨w, hw, rfl⟩ := List.isFactorOfInf_comp_iff.mp hw'
    have hw_ne : w ≠ [] := fun h ↦ hw'_ne (by simp [h])
    rw [List.wordExponent_map_of_injective hf]
    exact le_iSup₂_of_le w hw (le_iSup_of_le hw_ne le_rfl)
  · refine iSup₂_le fun w hw ↦ iSup_le fun hw_ne ↦ ?_
    have hwm_ne : w.map f ≠ [] := by simpa using hw_ne
    rw [← List.wordExponent_map_of_injective hf w]
    exact le_iSup₂_of_le (w.map f) (hw.map_comp f) (le_iSup_of_le hwm_ne le_rfl)

/-- Supremum of fractional-power exponents `m / n` over all factors `u.periodicPrefix m` of `v`
with period-word length `|u| = n`. -/
noncomputable def periodExponentSup (v : ℕ → α) (n : ℕ) : ENNReal :=
  sSup { r : ENNReal | ∃ (u : List α) (m : ℕ),
    u.length = n ∧ List.IsFactorOfInf (u.periodicPrefix m) v ∧
      r = (m : ENNReal) / (n : ENNReal) }

lemma periodExponentSup_def (v : ℕ → α) (n : ℕ) :
    periodExponentSup v n =
      sSup { r : ENNReal | ∃ (u : List α) (m : ℕ),
        u.length = n ∧ List.IsFactorOfInf (u.periodicPrefix m) v ∧
          r = (m : ENNReal) / (n : ENNReal) } := rfl

@[simp, grind =] lemma periodExponentSup_zero (v : ℕ → α) : periodExponentSup v 0 = ⊤ := by
  rw [periodExponentSup_def, eq_top_iff]
  exact le_sSup ⟨[], 1, rfl, by simp, by simp⟩

/-- For every `1 ≤ n`, `1 ≤ periodExponentSup v n`. -/
theorem one_le_periodExponentSup (v : ℕ → α) {n : ℕ} (hn : 1 ≤ n) :
    1 ≤ periodExponentSup v n := by
  set u := List.infPrefix v n
  have hu_len : u.length = n := List.length_infPrefix v n
  have hpp : u.periodicPrefix n = u := by
    simpa [hu_len] using List.periodicPrefix_mul_length u 1
  have hfac_pp : List.IsFactorOfInf (u.periodicPrefix n) v := by
    rw [hpp]; exact List.isFactorOfInf_infPrefix v n
  have hdiv : (n : ENNReal) / (n : ENNReal) = 1 :=
    ENNReal.div_self (Nat.cast_ne_zero.mpr (by omega)) (ENNReal.natCast_ne_top n)
  rw [← hdiv]
  exact le_sSup ⟨u, n, hu_len, hfac_pp, rfl⟩

/-- Rational-power characterization of `periodExponentSup v n` (`1 ≤ n`) via `List.ratPow`. -/
theorem periodExponentSup_eq_sSup_ratPow (v : ℕ → α) {n : ℕ} (hn : 1 ≤ n) :
    periodExponentSup v n =
      sSup { r : ENNReal | ∃ (u : List α) (e : ℚ),
        0 ≤ e ∧ (∃ m : ℕ, e * (u.length : ℚ) = (m : ℚ)) ∧ u.length = n ∧
          List.IsFactorOfInf (u.ratPow e) v ∧ r = ENNReal.ofReal (e : ℝ) } := by
  refine le_antisymm (sSup_le ?_) (sSup_le ?_)
  · rintro _ ⟨u, m, rfl, hfac, rfl⟩
    have hu_ne : u ≠ [] := List.ne_nil_of_length_pos (by omega)
    have hpos_q : (0 : ℚ) < (u.length : ℚ) := Nat.cast_pos.mpr (by omega)
    set e : ℚ := (m : ℚ) / (u.length : ℚ)
    refine le_sSup ⟨u, e, by positivity, ⟨m, div_mul_cancel₀ _ hpos_q.ne'⟩, rfl, ?_, ?_⟩
    · simpa [e, List.ratPow_div_length hu_ne m] using hfac
    · rw [ennreal_div_eq_ofReal_div m (by omega)]
      congr 1; push_cast [e]; rfl
  · rintro _ ⟨u, e, he0, ⟨m, hm⟩, rfl, hfac, rfl⟩
    have hu_ne : u ≠ [] := List.ne_nil_of_length_pos (by omega)
    have hpos_q : (0 : ℚ) < (u.length : ℚ) := Nat.cast_pos.mpr (by omega)
    have he_eq : e = (m : ℚ) / (u.length : ℚ) := (eq_div_iff hpos_q.ne').mpr hm
    rw [he_eq, List.ratPow_div_length hu_ne m] at hfac
    refine le_sSup ⟨u, m, rfl, hfac, ?_⟩
    rw [ennreal_div_eq_ofReal_div m (by omega), he_eq]
    congr 1; push_cast; rfl

/-- Bounded-period characterization of `periodExponentSup v n` (`1 ≤ n`):
`periodExponentSup v n` equals the supremum of `|w| / n` over factors `w` of `v` with bounded
period `n`. -/
theorem periodExponentSup_eq_sSup_hasBoundedPeriod (v : ℕ → α) {n : ℕ} (hn : 1 ≤ n) :
    periodExponentSup v n =
      sSup { r : ENNReal | ∃ w : List α,
        List.IsFactorOfInf w v ∧ List.HasBoundedPeriod w n ∧
          r = (w.length : ENNReal) / (n : ENNReal) } := by
  set S := { r : ENNReal | ∃ w : List α,
    List.IsFactorOfInf w v ∧ List.HasBoundedPeriod w n ∧
      r = (w.length : ENNReal) / (n : ENNReal) }
  have h1_le_S : 1 ≤ sSup S := by
    set w₀ := List.infPrefix v n
    have hw₀_len : w₀.length = n := List.length_infPrefix v n
    have hbp₀ : List.HasBoundedPeriod w₀ n := by
      rw [← hw₀_len]; exact List.hasBoundedPeriod_length (by omega)
    have hdiv : (w₀.length : ENNReal) / (n : ENNReal) = 1 := by
      rw [hw₀_len]
      exact ENNReal.div_self (Nat.cast_ne_zero.mpr (by omega)) (ENNReal.natCast_ne_top n)
    rw [← hdiv]
    exact le_sSup ⟨w₀, List.isFactorOfInf_infPrefix v n, hbp₀, rfl⟩
  refine le_antisymm (sSup_le ?_) (sSup_le ?_)
  · rintro _ ⟨u, m, rfl, hfac, rfl⟩
    have hu_ne : u ≠ [] := List.ne_nil_of_length_pos (by omega)
    by_cases hle : u.length ≤ m
    · set w := u.periodicPrefix m
      have hw_len : w.length = m := List.length_periodicPrefix hu_ne m
      have htake_w : w.take u.length = u := by
        have hpref : u.periodicPrefix u.length <+: w := List.periodicPrefix_isPrefix_of_le u hle
        have hu1 : u.periodicPrefix u.length = u := by
          simpa using List.periodicPrefix_mul_length u 1
        rw [hu1] at hpref
        rcases hpref with ⟨r, hr⟩
        rw [← hr, List.take_left]
      have hper_w : w.HasPeriod u.length := by
        rw [List.hasPeriod_iff_periodicPrefix (by omega) (by omega), htake_w, hw_len]
      have hbp_w : List.HasBoundedPeriod w u.length := ⟨by omega, by omega, hper_w⟩
      exact le_sSup ⟨w, hfac, hbp_w, by rw [hw_len]⟩
    · push Not at hle
      have hlt1 : (m : ENNReal) / (u.length : ENNReal) ≤ 1 := by
        rw [ennreal_div_eq_ofReal_div m (by omega), ← ENNReal.ofReal_one]
        refine ENNReal.ofReal_le_ofReal ?_
        rw [div_le_one (Nat.cast_pos.mpr (by omega))]
        exact_mod_cast (le_of_lt hle)
      exact le_trans hlt1 h1_le_S
  · rintro _ ⟨w, hfac, hbp, rfl⟩
    have hu_len : (w.take n).length = n := List.length_take_of_le hbp.le_length
    have hpp : (w.take n).periodicPrefix w.length = w :=
      (List.hasPeriod_iff_periodicPrefix hbp.pos hbp.le_length).mp hbp.hasPeriod
    exact le_sSup ⟨w.take n, w.length, hu_len, hpp.symm ▸ hfac, rfl⟩

/-- For every `1 ≤ n`, `periodExponentSup v n ≤ criticalExponent v`. -/
lemma periodExponentSup_le_criticalExponent (v : ℕ → α) {n : ℕ} (hn : 1 ≤ n) :
    periodExponentSup v n ≤ criticalExponent v := by
  rw [periodExponentSup_eq_sSup_hasBoundedPeriod v hn, criticalExponent_eq_iSup_wordExponent]
  refine sSup_le ?_
  rintro _ ⟨w, hfac, hbp, rfl⟩
  have hw_ne : w ≠ [] := List.ne_nil_of_length_pos (lt_of_lt_of_le hbp.pos hbp.le_length)
  rw [ennreal_div_eq_ofReal_div w.length hbp.pos]
  refine le_trans (ENNReal.ofReal_le_ofReal (List.div_le_wordExponent_of_hasBoundedPeriod hbp)) ?_
  exact le_iSup₂_of_le w hfac (le_iSup_of_le hw_ne le_rfl)

/-- The asymptotic critical exponent `E*(v) = limsup_{n → ∞} periodExponentSup v n` of a
right-infinite word `v : ℕ → α`, valued in `ENNReal`. -/
noncomputable def asymptoticCriticalExponent (v : ℕ → α) : ENNReal :=
  Filter.limsup (periodExponentSup v) Filter.atTop

lemma asymptoticCriticalExponent_def (v : ℕ → α) :
    asymptoticCriticalExponent v = Filter.limsup (periodExponentSup v) Filter.atTop := rfl

/-- Explicit `⨅ N, ⨆ n ≥ N` unfolding of `asymptoticCriticalExponent v`. -/
lemma asymptoticCriticalExponent_eq_iInf_iSup (v : ℕ → α) :
    asymptoticCriticalExponent v = ⨅ N : ℕ, ⨆ n ≥ N, periodExponentSup v n := by
  rw [asymptoticCriticalExponent_def, Filter.limsup_eq_iInf_iSup_of_nat]

/-- Every right-infinite word `v` satisfies `1 ≤ asymptoticCriticalExponent v`. -/
theorem one_le_asymptoticCriticalExponent (v : ℕ → α) :
    1 ≤ asymptoticCriticalExponent v := by
  rw [asymptoticCriticalExponent_eq_iInf_iSup]
  refine le_iInf fun N ↦ ?_
  exact le_iSup₂_of_le (max N 1) (le_max_left N 1) (one_le_periodExponentSup v (le_max_right N 1))

/-- Every right-infinite word `v` satisfies `asymptoticCriticalExponent v ≤ criticalExponent v`. -/
theorem asymptoticCriticalExponent_le_criticalExponent (v : ℕ → α) :
    asymptoticCriticalExponent v ≤ criticalExponent v := by
  rw [asymptoticCriticalExponent_eq_iInf_iSup]
  refine iInf_le_of_le 1 (iSup₂_le fun n hn ↦ periodExponentSup_le_criticalExponent v hn)

/-- Unconditional identity between `asymptoticCriticalExponent v` (`limsup_{n → ∞}`) and the
factor-length characterization `⨅ m : ℕ, ⨆_{|w| ≥ m, w ≠ []} ENNReal.ofReal w.wordExponent`. -/
theorem asymptoticCriticalExponent_eq_iInf_iSup_wordExponent (v : ℕ → α) :
    asymptoticCriticalExponent v =
      ⨅ m : ℕ, ⨆ (w : List α) (_ : List.IsFactorOfInf w v) (_ : m ≤ w.length) (_ : w ≠ []),
        ENNReal.ofReal (List.wordExponent w) := by
  set R : ENNReal :=
    ⨅ m : ℕ, ⨆ (w : List α) (_ : List.IsFactorOfInf w v) (_ : m ≤ w.length) (_ : w ≠ []),
      ENNReal.ofReal (List.wordExponent w)
  refine le_antisymm ?_ ?_
  · refine le_iInf fun m ↦ ?_
    rw [asymptoticCriticalExponent_eq_iInf_iSup]
    refine iInf_le_of_le (max m 1) (iSup₂_le fun n hn ↦ ?_)
    have hn1 : 1 ≤ n := le_trans (le_max_right m 1) hn
    rw [periodExponentSup_eq_sSup_hasBoundedPeriod v hn1]
    refine sSup_le ?_
    rintro _ ⟨w, hfac, hbp, rfl⟩
    have hw_len : m ≤ w.length := le_trans (le_trans (le_max_left m 1) hn) hbp.le_length
    have hw_ne : w ≠ [] := List.ne_nil_of_length_pos (lt_of_lt_of_le hbp.pos hbp.le_length)
    rw [ennreal_div_eq_ofReal_div w.length hbp.pos]
    refine le_trans (ENNReal.ofReal_le_ofReal (List.div_le_wordExponent_of_hasBoundedPeriod hbp)) ?_
    exact le_iSup₂_of_le w hfac (le_iSup₂_of_le hw_len hw_ne le_rfl)
  · refine le_of_forall_lt fun c hc ↦ ?_
    by_cases hc1 : c < 1
    · exact lt_of_lt_of_le hc1 (one_le_asymptoticCriticalExponent v)
    · push Not at hc1
      have hc_top : c ≠ ⊤ := ne_top_of_lt hc
      obtain ⟨d, hd_c, hd_R⟩ := exists_between hc
      have hex : ∀ m : ℕ, ∃ w : List α,
          List.IsFactorOfInf w v ∧ m ≤ w.length ∧ w ≠ [] ∧ d < ENNReal.ofReal w.wordExponent := by
        intro m
        have hm : d < ⨆ (w : List α) (_ : List.IsFactorOfInf w v) (_ : m ≤ w.length) (_ : w ≠ []),
            ENNReal.ofReal (List.wordExponent w) := lt_of_lt_of_le hd_R (iInf_le _ m)
        simp only [lt_iSup_iff] at hm
        rcases hm with ⟨w, hfac, hlen, hw_ne, hlt⟩
        exact ⟨w, hfac, hlen, hw_ne, hlt⟩
      choose wm hfac_m hlen_m hne_m hexp_m using hex
      by_cases hunb : ∀ N : ℕ, ∃ m : ℕ, N ≤ (wm m).minimalPeriod
      · rw [asymptoticCriticalExponent_eq_iInf_iSup]
        refine lt_of_lt_of_le hd_c (le_iInf fun N ↦ ?_)
        obtain ⟨m, hmN⟩ := hunb (max N 1)
        set p := (wm m).minimalPeriod
        have hp1 : 1 ≤ p := List.minimalPeriod_pos (hne_m m)
        have hpN : N ≤ p := le_trans (le_max_left N 1) hmN
        refine le_iSup₂_of_le p hpN ?_
        rw [periodExponentSup_eq_sSup_hasBoundedPeriod v hp1]
        have hbp := List.hasBoundedPeriod_minimalPeriod
          ⟨(wm m).length, List.hasBoundedPeriod_length (List.length_pos_of_ne_nil (hne_m m))⟩
        have hmem : ((wm m).length : ENNReal) / (p : ENNReal) ≤
            sSup { r : ENNReal | ∃ w : List α, List.IsFactorOfInf w v ∧ List.HasBoundedPeriod w p ∧
              r = (w.length : ENNReal) / (p : ENNReal) } :=
          le_sSup ⟨wm m, hfac_m m, hbp, rfl⟩
        rw [ennreal_div_eq_ofReal_div (wm m).length hp1, ← List.wordExponent_def] at hmem
        exact le_trans (le_of_lt (hexp_m m)) hmem
      · push Not at hunb
        rcases hunb with ⟨P, hP⟩
        set Q := Nat.factorial P
        have hQ_pos : 0 < Q := Nat.factorial_pos P
        have htop_mul : ∀ k : ℕ, 1 ≤ k → periodExponentSup v (k * Q) = ⊤ := by
          intro k hk
          have hkQ_pos : 1 ≤ k * Q := Nat.mul_pos hk hQ_pos
          rw [periodExponentSup_eq_sSup_hasBoundedPeriod v hkQ_pos]
          refine eq_top_of_forall_nat_le fun T ↦ ?_
          set m := max 1 T * (k * Q)
          have hbp_mp := List.hasBoundedPeriod_minimalPeriod
            ⟨(wm m).length, List.hasBoundedPeriod_length (List.length_pos_of_ne_nil (hne_m m))⟩
          have hdvd_kQ : (wm m).minimalPeriod ∣ k * Q :=
            dvd_mul_of_dvd_right (Nat.dvd_factorial hbp_mp.pos (le_of_lt (hP m))) k
          have hkQ_le_len : k * Q ≤ (wm m).length :=
            le_trans (Nat.le_mul_of_pos_left (k * Q) (by positivity)) (hlen_m m)
          have hbp_kQ : List.HasBoundedPeriod (wm m) (k * Q) := by
            obtain ⟨q, hq⟩ := hdvd_kQ
            have hq_pos : 1 ≤ q := by
              rcases Nat.eq_zero_or_pos q with rfl | hpos
              · rw [mul_zero] at hq; omega
              · exact hpos
            have hkQ_eq : k * Q = q * (wm m).minimalPeriod := by rw [hq, mul_comm]
            rw [hkQ_eq]
            exact hbp_mp.of_dvd hq_pos (hkQ_eq ▸ hkQ_le_len)
          refine le_trans ?_ (le_sSup ⟨wm m, hfac_m m, hbp_kQ, rfl⟩)
          set kQ : ℕ := k * Q
          have hT_mul : T * kQ ≤ (wm m).length :=
            le_trans (Nat.mul_le_mul_right _ (le_max_right 1 T)) (hlen_m m)
          have hcast : (T : ENNReal) * (kQ : ENNReal) ≤ ((wm m).length : ENNReal) := by
            exact_mod_cast hT_mul
          have hkQ_ne0 : (kQ : ENNReal) ≠ 0 :=
            Nat.cast_ne_zero.mpr (Nat.mul_pos hk hQ_pos).ne'
          have hkQ_netop : (kQ : ENNReal) ≠ ⊤ := ENNReal.natCast_ne_top kQ
          calc (T : ENNReal)
              = (T : ENNReal) * (kQ : ENNReal) / (kQ : ENNReal) :=
                (ENNReal.mul_div_cancel_right hkQ_ne0 hkQ_netop).symm
            _ ≤ ((wm m).length : ENNReal) / (kQ : ENNReal) :=
                ENNReal.div_le_div_right hcast _
        have hE_top : asymptoticCriticalExponent v = ⊤ := by
          rw [asymptoticCriticalExponent_eq_iInf_iSup, eq_top_iff]
          refine le_iInf fun N ↦ ?_
          set k := N + 1
          have hkN : N ≤ k * Q :=
            le_trans (Nat.le_succ N) (Nat.le_mul_of_pos_right k hQ_pos)
          refine le_iSup₂_of_le (k * Q) hkN ?_
          rw [htop_mul k (by omega)]
        rw [hE_top]
        exact lt_top_iff_ne_top.mpr hc_top

/-- `asymptoticCriticalExponent` is invariant under injective letter maps `f : α → β`. -/
theorem asymptoticCriticalExponent_comp_of_injective {f : α → β} (hf : Function.Injective f)
    (v : ℕ → α) : asymptoticCriticalExponent (f ∘ v) = asymptoticCriticalExponent v := by
  rw [asymptoticCriticalExponent_eq_iInf_iSup_wordExponent,
    asymptoticCriticalExponent_eq_iInf_iSup_wordExponent]
  refine iInf_congr fun m ↦ le_antisymm ?_ ?_
  · refine iSup₂_le fun w' hw' ↦ iSup₂_le fun hlen' hw'_ne ↦ ?_
    obtain ⟨w, hw, rfl⟩ := List.isFactorOfInf_comp_iff.mp hw'
    rw [List.length_map] at hlen'
    have hw_ne : w ≠ [] := fun h ↦ hw'_ne (by simp [h])
    rw [List.wordExponent_map_of_injective hf]
    exact le_iSup₂_of_le w hw (le_iSup₂_of_le hlen' hw_ne le_rfl)
  · refine iSup₂_le fun w hw ↦ iSup₂_le fun hlen hw_ne ↦ ?_
    have hwm_ne : w.map f ≠ [] := by simpa using hw_ne
    have hlen' : m ≤ (w.map f).length := by simpa using hlen
    rw [← List.wordExponent_map_of_injective hf w]
    exact le_iSup₂_of_le (w.map f) (hw.map_comp f) (le_iSup₂_of_le hlen' hwm_ne le_rfl)

end CriticalAndAsymptoticExponent

section LongPowers

variable {α β : Type*}

/-- A right-infinite word `v : ℕ → α` has long `a`-powers (`a : ℝ`) if for every `m : ℕ`, there
exists a nonempty factor `w` of `v` of length `m ≤ w.length` with `a ≤ w.wordExponent`. -/
def HasLongPowers (v : ℕ → α) (a : ℝ) : Prop :=
  ∀ m : ℕ, ∃ w : List α, List.IsFactorOfInf w v ∧ m ≤ w.length ∧ w ≠ [] ∧ a ≤ List.wordExponent w

lemma hasLongPowers_def (v : ℕ → α) (a : ℝ) :
    HasLongPowers v a =
      ∀ m : ℕ, ∃ w : List α,
        List.IsFactorOfInf w v ∧ m ≤ w.length ∧ w ≠ [] ∧ a ≤ List.wordExponent w := rfl

@[grind =] lemma hasLongPowers_iff {v : ℕ → α} {a : ℝ} :
    HasLongPowers v a ↔
      ∀ m : ℕ, ∃ w : List α,
        List.IsFactorOfInf w v ∧ m ≤ w.length ∧ w ≠ [] ∧ a ≤ List.wordExponent w := Iff.rfl

/-- Equivalent formulation omitting `w ≠ []` by testing lengths `m ≥ 1`. -/
lemma hasLongPowers_iff_forall_pos_len {v : ℕ → α} {a : ℝ} :
    HasLongPowers v a ↔
      ∀ m : ℕ, 1 ≤ m → ∃ w : List α,
        List.IsFactorOfInf w v ∧ m ≤ w.length ∧ a ≤ List.wordExponent w := by
  constructor
  · intro h m _
    obtain ⟨w, hfac, hlen, _, hexp⟩ := h m
    exact ⟨w, hfac, hlen, hexp⟩
  · intro h m
    obtain ⟨w, hfac, hlen, hexp⟩ := h (max m 1) (le_max_right m 1)
    exact ⟨w, hfac, le_trans (le_max_left m 1) hlen,
      List.ne_nil_of_length_pos (lt_of_lt_of_le Nat.zero_lt_one (le_trans (le_max_right m 1) hlen)),
      hexp⟩

/-- Monotonicity of `HasLongPowers v a` in decreasing `a`. -/
lemma HasLongPowers.mono {v : ℕ → α} {a b : ℝ} (hab : a ≤ b) (hb : HasLongPowers v b) :
    HasLongPowers v a := fun m ↦ by
  obtain ⟨w, hfac, hlen, hw_ne, hexp⟩ := hb m
  exact ⟨w, hfac, hlen, hw_ne, le_trans hab hexp⟩

/-- Every right-infinite word has long `1`-powers. -/
theorem hasLongPowers_one (v : ℕ → α) : HasLongPowers v 1 := fun m ↦ by
  set n := max m 1
  have hw_ne : List.infPrefix v n ≠ [] := by simp [n]
  exact ⟨List.infPrefix v n, List.isFactorOfInf_infPrefix v n, by simp [n], hw_ne,
    List.one_le_wordExponent hw_ne⟩

/-- Uniform length bound characterization of `¬ HasLongPowers v a`: `v` does not have long
`a`-powers iff there exists `M : ℕ` such that every nonempty factor `w` of `v` with
`a ≤ w.wordExponent` has `w.length ≤ M`. -/
theorem not_hasLongPowers_iff_exists_length_bound {v : ℕ → α} {a : ℝ} :
    ¬ HasLongPowers v a ↔
      ∃ M : ℕ, ∀ w : List α, List.IsFactorOfInf w v → w ≠ [] → a ≤ List.wordExponent w →
        w.length ≤ M := by
  rw [hasLongPowers_iff]
  push Not
  constructor
  · rintro ⟨m, hm⟩
    refine ⟨m, fun w hfac hw_ne hexp ↦ ?_⟩
    by_contra hgt
    linarith [hm w hfac (by omega) hw_ne]
  · rintro ⟨M, hM⟩
    refine ⟨M + 1, fun w hfac hlen hw_ne ↦ ?_⟩
    by_contra hge
    push Not at hge
    have := hM w hfac hw_ne hge
    omega

/-- If `HasLongPowers v a`, then `ENNReal.ofReal a ≤ asymptoticCriticalExponent v`. -/
theorem HasLongPowers.le_asymptoticCriticalExponent {v : ℕ → α} {a : ℝ}
    (h : HasLongPowers v a) : ENNReal.ofReal a ≤ asymptoticCriticalExponent v := by
  rw [asymptoticCriticalExponent_eq_iInf_iSup_wordExponent]
  refine le_iInf fun m ↦ ?_
  obtain ⟨w, hfac, hlen, hw_ne, hexp⟩ := h m
  exact le_iSup₂_of_le w hfac (le_iSup₂_of_le hlen hw_ne (ENNReal.ofReal_le_ofReal hexp))

/-- `HasLongPowers` is invariant under injective letter maps `f : α → β`. -/
theorem hasLongPowers_comp_iff_of_injective {f : α → β} (hf : Function.Injective f)
    {v : ℕ → α} {a : ℝ} : HasLongPowers (f ∘ v) a ↔ HasLongPowers v a := by
  constructor
  · intro h m
    obtain ⟨w', hw', hlen', hw'_ne, hexp'⟩ := h m
    obtain ⟨w, hw, rfl⟩ := List.isFactorOfInf_comp_iff.mp hw'
    rw [List.length_map] at hlen'
    rw [List.wordExponent_map_of_injective hf] at hexp'
    exact ⟨w, hw, hlen', fun hnil ↦ hw'_ne (by simp [hnil]), hexp'⟩
  · intro h m
    obtain ⟨w, hw, hlen, hw_ne, hexp⟩ := h m
    exact ⟨w.map f, hw.map_comp f, by simpa using hlen, by simpa using hw_ne,
      by simpa [List.wordExponent_map_of_injective hf] using hexp⟩

/-- A right-infinite word `v : ℕ → α` has long `a⁺`-powers if there exists `ε > 0` such that
`HasLongPowers v (a + ε)`. -/
def HasLongPlusPowers (v : ℕ → α) (a : ℝ) : Prop :=
  ∃ ε : ℝ, 0 < ε ∧ HasLongPowers v (a + ε)

lemma hasLongPlusPowers_def (v : ℕ → α) (a : ℝ) :
    HasLongPlusPowers v a = ∃ ε : ℝ, 0 < ε ∧ HasLongPowers v (a + ε) := rfl

@[grind =] lemma hasLongPlusPowers_iff {v : ℕ → α} {a : ℝ} :
    HasLongPlusPowers v a ↔ ∃ ε : ℝ, 0 < ε ∧ HasLongPowers v (a + ε) := Iff.rfl

/-- Having long `a⁺`-powers implies having long `a`-powers. -/
lemma HasLongPlusPowers.hasLongPowers {v : ℕ → α} {a : ℝ} (h : HasLongPlusPowers v a) :
    HasLongPowers v a := by
  rcases h with ⟨ε, hε, haε⟩
  exact haε.mono (by linarith)

/-- Uniform `ε`-dependent length bound characterization of `¬ HasLongPlusPowers v a`: for every
`ε > 0`, there exists `M : ℕ` bounding the length of every nonempty factor `w` of `v` with
`a + ε ≤ w.wordExponent`. -/
theorem not_hasLongPlusPowers_iff {v : ℕ → α} {a : ℝ} :
    ¬ HasLongPlusPowers v a ↔
      ∀ ε : ℝ, 0 < ε → ∃ M : ℕ, ∀ w : List α, List.IsFactorOfInf w v → w ≠ [] →
        a + ε ≤ List.wordExponent w → w.length ≤ M := by
  rw [hasLongPlusPowers_iff]
  push Not
  exact forall₂_congr fun _ _ ↦ not_hasLongPowers_iff_exists_length_bound

/-- `HasLongPlusPowers` is invariant under injective letter maps `f : α → β`. -/
theorem hasLongPlusPowers_comp_iff_of_injective {f : α → β} (hf : Function.Injective f)
    {v : ℕ → α} {a : ℝ} : HasLongPlusPowers (f ∘ v) a ↔ HasLongPlusPowers v a := by
  simp only [hasLongPlusPowers_iff, hasLongPowers_comp_iff_of_injective hf]

/-- Whenever `asymptoticCriticalExponent v = ENNReal.ofReal a`, necessarily `1 ≤ a`. -/
theorem one_le_of_asymptoticCriticalExponent_eq {v : ℕ → α} {a : ℝ}
    (hE : asymptoticCriticalExponent v = ENNReal.ofReal a) : 1 ≤ a := by
  have h1 : (1 : ENNReal) ≤ ENNReal.ofReal a := hE ▸ one_le_asymptoticCriticalExponent v
  have ha_pos : 0 < a := ENNReal.ofReal_pos.mp (lt_of_lt_of_le zero_lt_one h1)
  rw [← ENNReal.ofReal_one] at h1
  exact (ENNReal.ofReal_le_ofReal_iff (le_of_lt ha_pos)).mp h1

/-- Whenever `asymptoticCriticalExponent v = ENNReal.ofReal a`, `v` cannot have long
`a⁺`-powers. -/
theorem not_hasLongPlusPowers_of_asymptoticCriticalExponent_eq {v : ℕ → α} {a : ℝ}
    (hE : asymptoticCriticalExponent v = ENNReal.ofReal a) : ¬ HasLongPlusPowers v a := by
  have ha1 : 1 ≤ a := one_le_of_asymptoticCriticalExponent_eq hE
  rintro ⟨ε, hε, hlong⟩
  have hle := hlong.le_asymptoticCriticalExponent
  rw [hE] at hle
  have ha_le : a + ε ≤ a := (ENNReal.ofReal_le_ofReal_iff (by linarith)).mp hle
  linarith

/-- Whenever `asymptoticCriticalExponent v = ENNReal.ofReal a`, `v` has long `(a - ε)`-powers for
every `ε > 0`. -/
theorem hasLongPowers_sub_of_asymptoticCriticalExponent_eq {v : ℕ → α} {a ε : ℝ}
    (hE : asymptoticCriticalExponent v = ENNReal.ofReal a) (hε : 0 < ε) :
    HasLongPowers v (a - ε) := by
  have ha1 : 1 ≤ a := one_le_of_asymptoticCriticalExponent_eq hE
  intro m
  have hlt : ENNReal.ofReal (a - ε) < asymptoticCriticalExponent v := by
    rw [hE]
    exact (ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr (by linarith)
  rw [asymptoticCriticalExponent_eq_iInf_iSup_wordExponent] at hlt
  have hm := lt_of_lt_of_le hlt (iInf_le _ m)
  simp only [lt_iSup_iff] at hm
  rcases hm with ⟨w, hfac, hlen, hw_ne, hw_lt⟩
  have hexp_pos : 0 ≤ List.wordExponent w := List.wordExponent_nonneg w
  have hreal_lt : a - ε < List.wordExponent w := by
    by_contra hge
    push Not at hge
    exact not_le_of_gt hw_lt (ENNReal.ofReal_le_ofReal hge)
  exact ⟨w, hfac, hlen, hw_ne, le_of_lt hreal_lt⟩

/-- Exhaustive case split for any infinite word `v` with finite asymptotic critical exponent
`asymptoticCriticalExponent v = ENNReal.ofReal a`: either `v` has long `a`-powers and does not
have long `a⁺`-powers, or `v` has long `(a - ε)`-powers for every `ε > 0` and does not have long
`a`-powers. -/
theorem hasLongPowers_dichotomy_of_asymptoticCriticalExponent_eq {v : ℕ → α} {a : ℝ}
    (hE : asymptoticCriticalExponent v = ENNReal.ofReal a) :
    (HasLongPowers v a ∧ ¬ HasLongPlusPowers v a) ∨
      ((∀ ε : ℝ, 0 < ε → HasLongPowers v (a - ε)) ∧ ¬ HasLongPowers v a) := by
  by_cases ha : HasLongPowers v a
  · exact Or.inl ⟨ha, not_hasLongPlusPowers_of_asymptoticCriticalExponent_eq hE⟩
  · exact Or.inr ⟨fun _ hε ↦ hasLongPowers_sub_of_asymptoticCriticalExponent_eq hE hε, ha⟩

end LongPowers

section InfiniteWordWitnesses

/-- The constant infinite word `fun _ ↦ a` has `asymptoticCriticalExponent = ⊤`. -/
theorem asymptoticCriticalExponent_const {α : Type*} (a : α) :
    asymptoticCriticalExponent (fun _ : ℕ ↦ a) = ⊤ := by
  rw [asymptoticCriticalExponent_eq_iInf_iSup_wordExponent, eq_top_iff]
  refine le_iInf fun m ↦ ?_
  have htop := eq_top_of_forall_nat_le (x :=
    ⨆ (w : List α) (_ : List.IsFactorOfInf w (fun _ : ℕ ↦ a)) (_ : m ≤ w.length) (_ : w ≠ []),
      ENNReal.ofReal (List.wordExponent w)) fun T ↦ ?_
  · exact htop ▸ le_rfl
  · set k := max (max m T) 1
    set w := ([a]).wordPow k
    have hfac : List.IsFactorOfInf w (fun _ : ℕ ↦ a) := by
      refine ⟨0, ?_⟩
      refine List.ext_getElem (by simp [w]) fun i hi1 hi2 ↦ ?_
      rw [List.getElem_infSlice]
      have hi_wp : i < ([a].wordPow k).length := by simpa [w] using hi2
      rw [List.getElem_wordPow hi_wp]
      simp
    have hlen : m ≤ w.length := by simp [w, k]
    have hw_ne : w ≠ [] := List.ne_nil_of_length_pos (by simp [w, k])
    have hexp : (T : ℝ) ≤ List.wordExponent w := by
      have hk_le := List.natCast_le_wordExponent_wordPow (List.cons_ne_nil a [])
        (show 1 ≤ k by simp [k])
      have hT_k : (T : ℝ) ≤ (k : ℝ) := by
        exact_mod_cast (le_trans (le_max_right m T) (le_max_left _ 1))
      exact le_trans hT_k hk_le
    have henn : (T : ENNReal) ≤ ENNReal.ofReal (List.wordExponent w) := by
      simpa using ENNReal.ofReal_le_ofReal hexp
    exact le_trans henn (le_iSup₂_of_le w hfac (le_iSup₂_of_le hlen hw_ne le_rfl))

/-- The strictly increasing word `id : ℕ → ℕ` has `criticalExponent id = 1`. -/
theorem criticalExponent_id : criticalExponent (id : ℕ → ℕ) = 1 := by
  refine le_antisymm ?_ (one_le_criticalExponent id)
  rw [criticalExponent_eq_iSup_wordExponent]
  refine iSup₂_le fun w hfac ↦ iSup_le fun hw_ne ↦ ?_
  rcases hfac with ⟨i, hi⟩
  have hmp : w.minimalPeriod = w.length := by
    refine le_antisymm (List.minimalPeriod_le_length w) ?_
    by_contra hlt
    have hbp := List.hasBoundedPeriod_minimalPeriod
      ⟨w.length, List.hasBoundedPeriod_length (List.length_pos_of_ne_nil hw_ne)⟩
    rw [List.hasBoundedPeriod_iff_getElem] at hbp
    have hp_lt : 0 + w.minimalPeriod < w.length := by omega
    have heq := hbp.2.2 0 hp_lt
    have h0 : w[0]'(by omega) = i := by
      have := congrArg (fun l ↦ l[0]?) hi
      rw [List.getElem?_eq_getElem (by rw [List.length_infSlice]; omega),
        List.getElem?_eq_getElem (by omega), List.getElem_infSlice] at this
      simpa using Option.some.inj this.symm
    have hp_val : w[0 + w.minimalPeriod]'hp_lt = i + w.minimalPeriod := by
      have := congrArg (fun l ↦ l[0 + w.minimalPeriod]?) hi
      rw [List.getElem?_eq_getElem (by rw [List.length_infSlice]; omega),
        List.getElem?_eq_getElem hp_lt, List.getElem_infSlice] at this
      simpa using Option.some.inj this.symm
    rw [h0, hp_val] at heq
    have := hbp.1; omega
  have hexp1 : List.wordExponent w = 1 := by
    rw [List.wordExponent_def, hmp, div_self (Nat.cast_ne_zero.mpr
      (List.length_pos_of_ne_nil hw_ne).ne')]
  simp [hexp1]

/-- Consequently, `id : ℕ → ℕ` has `asymptoticCriticalExponent id = 1`. -/
theorem asymptoticCriticalExponent_id : asymptoticCriticalExponent (id : ℕ → ℕ) = 1 :=
  le_antisymm (criticalExponent_id ▸ asymptoticCriticalExponent_le_criticalExponent id)
    (one_le_asymptoticCriticalExponent id)

end InfiniteWordWitnesses

end InfiniteWord
