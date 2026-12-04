module

public import PaperLib.Combinatorics.Words.Bifix
public import PaperLib.NumberTheory.DiophantineApproximation.RationalBase.Odometer

/-!
# Saturated Numbers, Prefix Stabilization, and Asymptotic Growth in Rational Base

This module develops saturated integers `IsSaturated p q n`, the saturated sequence
`sat p q k := sSup {n : ℕ | (rep p q n).length = k}`, the unique admissible large-digit
word characterization under `Nat.Coprime p q`, prefix stabilization and the exact integer
recurrence for `sat p q (k + 1)`, the infinite saturated limit word `satInfWord`, its
asymptotic growth factor `sat p q (k + 1) / sat p q k → p / q`, and concrete witnesses in
base $3/2$ and base $10$.

## Main declarations

* `PaperLib.RationalBase.IsSaturated`, `PaperLib.RationalBase.isSaturated_def`,
  `PaperLib.RationalBase.isSaturated_iff`, `PaperLib.RationalBase.isSaturated_iff_length_lt_succ`,
  `PaperLib.RationalBase.isSaturated_iff_forall_digit_ge`:
  the saturated-integer predicate and its exact characterizations via single-step length jumps
  and digit lower bounds `p - q ≤ d.val`.
* `PaperLib.RationalBase.sat`, `PaperLib.RationalBase.sat_def`,
  `PaperLib.RationalBase.nonempty_length_rep_eq`,
  `PaperLib.RationalBase.lt_pow_succ_of_length_rep_eq`,
  `PaperLib.RationalBase.bddAbove_length_rep_eq`, `PaperLib.RationalBase.sat_zero`,
  `PaperLib.RationalBase.isGreatest_sat`, `PaperLib.RationalBase.length_rep_sat`,
  `PaperLib.RationalBase.le_sat_of_length_eq`, `PaperLib.RationalBase.sat_pos`,
  `PaperLib.RationalBase.isSaturated_sat`, `PaperLib.RationalBase.sat_eq_of_isSaturated`,
  `PaperLib.RationalBase.sat_length_rep_eq_of_forall_ge`, `PaperLib.RationalBase.sat_lt_sat_succ`,
  `PaperLib.RationalBase.strictMono_sat`:
  the maximal length-`k` integer `sat p q k` with guarded `sSup` bounds, saturation, and
  strict monotonicity.
* `PaperLib.RationalBase.forall_digit_ge_rep_sat`,
  `PaperLib.RationalBase.eq_rep_sat_of_isAdmissible`,
  `PaperLib.RationalBase.existsUnique_isAdmissible_length_eq_and_forall_ge`:
  uniqueness of `rep p q (sat p q k)` among admissible length-`k` words with digits `≥ p - q`.
* `PaperLib.RationalBase.existsUnique_digit_ge_dvd`,
  `PaperLib.RationalBase.rep_sat_succ_eq_append`, `PaperLib.RationalBase.rep_sat_prefix_of_le`:
  unique large-digit extension mod `q`, one-step prefix append and recurrence for `sat`, and
  prefix stabilization across all `m ≤ k`.
* `PaperLib.RationalBase.satInfWord`, `PaperLib.RationalBase.satInfWord_def`,
  `PaperLib.RationalBase.infPrefix_satInfWord`, `PaperLib.RationalBase.sub_le_satInfWord`,
  `PaperLib.RationalBase.satInfDigitWord`, `PaperLib.RationalBase.satInfDigitWord_def`,
  `PaperLib.RationalBase.val_satInfDigitWord`, `PaperLib.RationalBase.tendsto_sat_ratio`:
  the infinite saturated limit word over `Fin p` and `{d : Fin p // p - q ≤ d.val}`, and
  the asymptotic growth limit `sat p q (k + 1) / sat p q k → p / q`.
* Concrete witnesses: base-$3/2$ values `sat_three_two_one`–`sat_three_two_seven` and their
  canonical words (`rep_three_two_seven`, `rep_three_two_eleven`, `rep_three_two_seventeen`,
  `rep_three_two_twenty_six`), `infPrefix_satInfWord_three_two_seven`, integer-base formula
  `sat_base_one_eq`, base-$10$ witnesses `sat_ten_one_eq` and `sat_ten_one_two`, and
  non-saturation witnesses `not_isSaturated_zero` and `not_isSaturated_three_two_three`.

## References

* S. Akiyama, C. Frougny, and J. Sakarovitch, *Powers of rationals modulo 1 and rational base
  number systems*, Israel J. Math. **168** (2008), 53–91, `doi:10.1007/s11856-008-1056-4`.
-/

public section

namespace PaperLib.RationalBase

section Saturated

/-- A natural number `n` is *saturated* in rational base `p / q` if `n ≥ 1` and every strictly
larger integer `m ≥ n + 1` has a strictly longer canonical representation `rep p q m`. -/
def IsSaturated (p q n : ℕ) : Prop :=
  1 ≤ n ∧ ∀ m : ℕ, n + 1 ≤ m → (rep p q n).length < (rep p q m).length

/-- Definitional unfolding of `PaperLib.RationalBase.IsSaturated`. -/
lemma isSaturated_def (p q n : ℕ) :
    IsSaturated p q n =
      (1 ≤ n ∧ ∀ m : ℕ, n + 1 ≤ m → (rep p q n).length < (rep p q m).length) := by rfl

/-- Unfolding characterization of `PaperLib.RationalBase.IsSaturated`. -/
@[grind =]
theorem isSaturated_iff {p q n : ℕ} :
    IsSaturated p q n ↔
      1 ≤ n ∧ ∀ m : ℕ, n + 1 ≤ m → (rep p q n).length < (rep p q m).length :=
  Iff.rfl

/-- By monotonicity of representation length, `n` is saturated iff `n ≥ 1` and `rep p q` jumps
in length from `n` to `n + 1`. -/
theorem isSaturated_iff_length_lt_succ (p q n : ℕ) :
    IsSaturated p q n ↔ 1 ≤ n ∧ (rep p q n).length < (rep p q (n + 1)).length := by
  rw [isSaturated_iff]
  refine ⟨fun ⟨hn, hlt⟩ ↦ ⟨hn, hlt (n + 1) le_rfl⟩, fun ⟨hn, hlt⟩ ↦ ⟨hn, fun m hm ↦ ?_⟩⟩
  exact lt_of_lt_of_le hlt (monotone_length_rep p q hm)

/-- For `0 < q < p` and `Nat.Coprime p q`, `n` is saturated iff `n ≥ 1` and every digit of
`rep p q n` is at least `p - q`. -/
theorem isSaturated_iff_forall_digit_ge {p q n : ℕ} (hq : 0 < q) (hpq : q < p)
    (hcop : Nat.Coprime p q) :
    IsSaturated p q n ↔ 1 ≤ n ∧ ∀ d ∈ rep p q n, p - q ≤ d.val := by
  rw [isSaturated_iff_length_lt_succ, length_rep_lt_succ_iff hq hpq hcop]

/-- The largest natural number whose canonical base-`p/q` representation has length `k`,
defined as `sSup {n : ℕ | (rep p q n).length = k}` (guarded for `0 < q < p` below). -/
noncomputable def sat (p q k : ℕ) : ℕ :=
  sSup {n : ℕ | (rep p q n).length = k}

/-- Definitional unfolding of `PaperLib.RationalBase.sat`. -/
lemma sat_def (p q k : ℕ) : sat p q k = sSup {n : ℕ | (rep p q n).length = k} := by rfl

/-- For `0 < q < p`, every length `k : ℕ` is attained by at least one `n : ℕ`. -/
theorem nonempty_length_rep_eq {p q : ℕ} (hq : 0 < q) (hpq : q < p) (k : ℕ) :
    {n : ℕ | (rep p q n).length = k}.Nonempty :=
  exists_rep_length_eq hq hpq k

/-- Elementary upper bound: for `0 < q < p`, any `n` with `(rep p q n).length = k` satisfies
`n < p ^ (k + 1)`. -/
theorem lt_pow_succ_of_length_rep_eq {p q n k : ℕ} (hq : 0 < q) (hpq : q < p)
    (hk : (rep p q n).length = k) : n < p ^ (k + 1) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact pow_pos (hq.trans hpq) _
  · have hne : rep p q n ≠ [] := by
      intro hnil
      have := (rep_eq_nil_iff hq hpq).mp hnil
      omega
    have hk_pos : 1 ≤ k := by rw [← hk]; exact List.length_pos_of_ne_nil hne
    have hlt := eval_lt_of_length hq hpq hne
    rw [eval_rep hq hpq n, hk] at hlt
    have hq_ge : (1 : ℚ) ≤ q := by exact_mod_cast hq
    have hpq_ge : (1 : ℚ) ≤ (p : ℚ) - q := by
      have : q + 1 ≤ p := hpq
      have hcast : ((q : ℚ) + 1) ≤ p := by exact_mod_cast this
      linarith
    have hden_ge : (1 : ℚ) ≤ (q : ℚ) * ((p : ℚ) - q) := by nlinarith
    have hp_nonneg : (0 : ℚ) ≤ p := Nat.cast_nonneg p
    have _hnum_le : (p : ℚ) * ((p : ℚ) - 1) ≤ (p : ℚ) * p := by nlinarith
    have hcoeff_le :
        ((p : ℚ) * ((p : ℚ) - 1)) / ((q : ℚ) * ((p : ℚ) - q)) ≤ (p : ℚ) * p :=
      (div_le_iff₀ (zero_lt_one.trans_le hden_ge)).mpr (by nlinarith)
    have hratio_le : (p : ℚ) / q ≤ p := div_le_self hp_nonneg hq_ge
    have hpow_le : ((p : ℚ) / q) ^ (k - 1) ≤ (p : ℚ) ^ (k - 1) :=
      pow_le_pow_left₀ (by positivity) hratio_le (k - 1)
    have hprod_le :
        ((p : ℚ) * ((p : ℚ) - 1)) / ((q : ℚ) * ((p : ℚ) - q)) * ((p : ℚ) / q) ^ (k - 1) ≤
          (p : ℚ) * p * (p : ℚ) ^ (k - 1) :=
      mul_le_mul hcoeff_le hpow_le (by positivity) (by positivity)
    have hpow_eq : (p : ℚ) * p * (p : ℚ) ^ (k - 1) = (p : ℚ) ^ (k + 1) := by
      have hexp : 2 + (k - 1) = k + 1 := by omega
      calc (p : ℚ) * p * (p : ℚ) ^ (k - 1)
          = (p : ℚ) ^ 2 * (p : ℚ) ^ (k - 1) := by ring
        _ = (p : ℚ) ^ (2 + (k - 1)) := (pow_add _ _ _).symm
        _ = (p : ℚ) ^ (k + 1) := by rw [hexp]
    have hltQ : (n : ℚ) < ((p ^ (k + 1) : ℕ) : ℚ) := by
      push_cast
      exact hlt.trans_le (hprod_le.trans_eq hpow_eq)
    exact_mod_cast hltQ

/-- For `0 < q < p`, the fiber `{n : ℕ | (rep p q n).length = k}` is bounded above. -/
theorem bddAbove_length_rep_eq {p q : ℕ} (hq : 0 < q) (hpq : q < p) (k : ℕ) :
    BddAbove {n : ℕ | (rep p q n).length = k} :=
  ⟨p ^ (k + 1), fun _ hn ↦ (lt_pow_succ_of_length_rep_eq hq hpq hn).le⟩

/-- At length `0`, the unique and maximal integer is `sat p q 0 = 0` when `0 < q < p`. -/
theorem sat_zero {p q : ℕ} (hq : 0 < q) (hpq : q < p) : sat p q 0 = 0 := by
  have hset : {n : ℕ | (rep p q n).length = 0} = {0} := by
    ext n
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, List.length_eq_zero_iff,
      rep_eq_nil_iff hq hpq]
  rw [sat_def, hset, csSup_singleton]

/-- For `0 < q < p`, `sat p q k` is the greatest element of `{n : ℕ | (rep p q n).length = k}`. -/
theorem isGreatest_sat {p q : ℕ} (hq : 0 < q) (hpq : q < p) (k : ℕ) :
    IsGreatest {n : ℕ | (rep p q n).length = k} (sat p q k) := by
  rw [sat_def]
  exact ⟨Nat.sSup_mem (nonempty_length_rep_eq hq hpq k) (bddAbove_length_rep_eq hq hpq k),
    fun _ hn ↦ le_csSup (bddAbove_length_rep_eq hq hpq k) hn⟩

/-- For `0 < q < p`, `rep p q (sat p q k)` has length `k`. -/
theorem length_rep_sat {p q : ℕ} (hq : 0 < q) (hpq : q < p) (k : ℕ) :
    (rep p q (sat p q k)).length = k :=
  (isGreatest_sat hq hpq k).1

/-- For `0 < q < p`, every `n` with `(rep p q n).length = k` satisfies `n ≤ sat p q k`. -/
theorem le_sat_of_length_eq {p q n k : ℕ} (hq : 0 < q) (hpq : q < p)
    (hk : (rep p q n).length = k) : n ≤ sat p q k :=
  (isGreatest_sat hq hpq k).2 hk

/-- For `0 < q < p` and `1 ≤ k`, `sat p q k` is positive. -/
theorem sat_pos {p q k : ℕ} (hq : 0 < q) (hpq : q < p) (hk : 1 ≤ k) : 1 ≤ sat p q k := by
  by_contra h0
  have hz : sat p q k = 0 := by omega
  have hlen := length_rep_sat hq hpq k
  rw [hz, rep_zero, List.length_nil] at hlen
  omega

/-- For `0 < q < p` and `1 ≤ k`, `sat p q k` is saturated. -/
theorem isSaturated_sat {p q k : ℕ} (hq : 0 < q) (hpq : q < p) (hk : 1 ≤ k) :
    IsSaturated p q (sat p q k) := by
  refine (isSaturated_iff_length_lt_succ p q (sat p q k)).mpr ⟨sat_pos hq hpq hk, ?_⟩
  have hle : (rep p q (sat p q k)).length ≤ (rep p q (sat p q k + 1)).length :=
    monotone_length_rep p q (Nat.le_add_right _ 1)
  rw [length_rep_sat hq hpq k] at hle ⊢
  by_contra hnot
  have heq : (rep p q (sat p q k + 1)).length = k := by omega
  have hle2 := le_sat_of_length_eq hq hpq heq
  omega

/-- For `0 < q < p`, every saturated number equals `sat p q (rep p q n).length`. -/
theorem sat_eq_of_isSaturated {p q n : ℕ} (hq : 0 < q) (hpq : q < p)
    (hsat : IsSaturated p q n) : n = sat p q (rep p q n).length := by
  have hle : n ≤ sat p q (rep p q n).length := le_sat_of_length_eq hq hpq rfl
  by_contra hne
  have hlt : n + 1 ≤ sat p q (rep p q n).length := by omega
  have hlen := (isSaturated_iff.mp hsat).2 (sat p q (rep p q n).length) hlt
  rw [length_rep_sat hq hpq] at hlen
  exact lt_irrefl _ hlen

/-- For `0 < q < p` and `Nat.Coprime p q`, if `1 ≤ n` and every digit of `rep p q n` is at
least `p - q`, then `sat p q (rep p q n).length = n`. -/
theorem sat_length_rep_eq_of_forall_ge {p q n : ℕ} (hq : 0 < q) (hpq : q < p)
    (hcop : Nat.Coprime p q) (hn : 1 ≤ n) (hge : ∀ d ∈ rep p q n, p - q ≤ d.val) :
    sat p q (rep p q n).length = n :=
  (sat_eq_of_isSaturated hq hpq
    ((isSaturated_iff_forall_digit_ge hq hpq hcop).mpr ⟨hn, hge⟩)).symm

/-- For `0 < q < p`, the saturated sequence is strictly increasing at every step `k ↦ k + 1`. -/
theorem sat_lt_sat_succ {p q : ℕ} (hq : 0 < q) (hpq : q < p) (k : ℕ) :
    sat p q k < sat p q (k + 1) := by
  by_contra hnot
  have hle : (rep p q (sat p q (k + 1))).length ≤ (rep p q (sat p q k)).length :=
    monotone_length_rep p q (Nat.le_of_not_lt hnot)
  rw [length_rep_sat hq hpq (k + 1), length_rep_sat hq hpq k] at hle
  omega

/-- For `0 < q < p`, `sat p q : ℕ → ℕ` is strictly monotone. -/
theorem strictMono_sat {p q : ℕ} (hq : 0 < q) (hpq : q < p) : StrictMono (sat p q) :=
  strictMono_nat_of_lt_succ (sat_lt_sat_succ hq hpq)

end Saturated

section UniqueWord

/-- For `0 < q < p` and `Nat.Coprime p q`, every digit of `rep p q (sat p q k)` is at least
`p - q`. -/
theorem forall_digit_ge_rep_sat {p q : ℕ} (hq : 0 < q) (hpq : q < p)
    (hcop : Nat.Coprime p q) (k : ℕ) :
    ∀ d ∈ rep p q (sat p q k), p - q ≤ d.val := by
  have hlt : (rep p q (sat p q k)).length < (rep p q (sat p q k + 1)).length := by
    have hle : (rep p q (sat p q k)).length ≤ (rep p q (sat p q k + 1)).length :=
      monotone_length_rep p q (Nat.le_add_right _ 1)
    rw [length_rep_sat hq hpq k] at hle ⊢
    by_contra hnot
    have heq : (rep p q (sat p q k + 1)).length = k := by omega
    have hle2 := le_sat_of_length_eq hq hpq heq
    omega
  exact (length_rep_lt_succ_iff hq hpq hcop).mp hlt

/-- For `0 < q < p` and `Nat.Coprime p q`, any admissible word of length `k` whose digits are
all at least `p - q` equals `rep p q (sat p q k)`. -/
theorem eq_rep_sat_of_isAdmissible {p q k : ℕ} (hq : 0 < q) (hpq : q < p)
    (hcop : Nat.Coprime p q) {w : List (Fin p)} (hadm : IsAdmissible p q w)
    (hlen : w.length = k) (hge : ∀ d ∈ w, p - q ≤ d.val) :
    w = rep p q (sat p q k) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · rw [List.length_eq_zero_iff.mp hlen, sat_zero hq hpq, rep_zero]
  · have hc : IsCanonical w := by
      cases w with
      | nil => exact isCanonical_nil p
      | cons d u =>
        rw [isCanonical_cons]
        have hd := hge d (by simp)
        omega
    obtain ⟨n, rfl⟩ := isCanonicalAdmissible_iff.mp
      ((isCanonicalAdmissible_iff_isAdmissible_and_isCanonical p q w).mpr ⟨hadm, hc⟩)
    have hn : 1 ≤ n := by
      by_contra h0
      have hn0 : n = 0 := by omega
      rw [hn0, rep_zero, List.length_nil] at hlen
      omega
    have hsat : IsSaturated p q n :=
      (isSaturated_iff_forall_digit_ge hq hpq hcop).mpr ⟨hn, hge⟩
    rw [← hlen, ← sat_eq_of_isSaturated hq hpq hsat]

/-- For `0 < q < p` and `Nat.Coprime p q`, there is a unique admissible word of length `k`
whose digits are all at least `p - q` (namely `rep p q (sat p q k)`). -/
theorem existsUnique_isAdmissible_length_eq_and_forall_ge {p q : ℕ} (hq : 0 < q)
    (hpq : q < p) (hcop : Nat.Coprime p q) (k : ℕ) :
    ∃! w : List (Fin p), IsAdmissible p q w ∧ w.length = k ∧ ∀ d ∈ w, p - q ≤ d.val :=
  ⟨rep p q (sat p q k),
    ⟨((isCanonicalAdmissible_iff_isAdmissible_and_isCanonical p q _).mp
        (isCanonicalAdmissible_iff.mpr ⟨sat p q k, rfl⟩)).1,
      length_rep_sat hq hpq k, forall_digit_ge_rep_sat hq hpq hcop k⟩,
    fun _ ⟨hadm, hlen, hge⟩ ↦ eq_rep_sat_of_isAdmissible hq hpq hcop hadm hlen hge⟩

end UniqueWord

section PrefixExtension

/-- For `0 < q < p` and any `n : ℕ`, there is a unique digit `a : Fin p` with `p - q ≤ a.val`
such that `q ∣ p * n + a.val`. -/
theorem existsUnique_digit_ge_dvd {p q : ℕ} (hq : 0 < q) (hpq : q < p) (n : ℕ) :
    ∃! a : Fin p, p - q ≤ a.val ∧ q ∣ p * n + a.val := by
  set m : ℕ := p * n + (p - 1)
  have _hm_eq : m = p * n + (p - 1) := rfl
  have hmod : m % q < q := Nat.mod_lt m hq
  let a : Fin p := ⟨p - 1 - m % q, by omega⟩
  have ha_val : a.val = p - 1 - m % q := rfl
  have ha_ge : p - q ≤ a.val := by omega
  have ha_dvd : q ∣ p * n + a.val := by
    refine ⟨m / q, ?_⟩
    have hdiv := Nat.div_add_mod m q
    omega
  refine ⟨a, ⟨ha_ge, ha_dvd⟩, fun b ⟨_hb_ge, hb_dvd⟩ ↦ ?_⟩
  rcases ha_dvd with ⟨ma, hma⟩
  rcases hb_dvd with ⟨mb, hmb⟩
  rcases lt_trichotomy ma mb with hlt | rfl | hgt
  · have hmul : q * ma + q ≤ q * mb := by
      calc q * ma + q = q * (ma + 1) := by ring
        _ ≤ q * mb := Nat.mul_le_mul_left q hlt
    omega
  · ext; omega
  · have hmul : q * mb + q ≤ q * ma := by
      calc q * mb + q = q * (mb + 1) := by ring
        _ ≤ q * ma := Nat.mul_le_mul_left q hgt
    omega

/-- One-step prefix extension and exact integer recurrence for `sat p q`: for `0 < q < p`,
`Nat.Coprime p q`, and every `k : ℕ`, `rep p q (sat p q (k + 1))` extends
`rep p q (sat p q k)` on the right by a digit `a ≥ p - q` with `q ∣ p * sat p q k + a.val`
and `sat p q (k + 1) = (p * sat p q k + a.val) / q`. -/
theorem rep_sat_succ_eq_append {p q : ℕ} (hq : 0 < q) (hpq : q < p)
    (hcop : Nat.Coprime p q) (k : ℕ) :
    ∃ a : Fin p, p - q ≤ a.val ∧ q ∣ p * sat p q k + a.val ∧
      rep p q (sat p q (k + 1)) = rep p q (sat p q k) ++ [a] ∧
      sat p q (k + 1) = (p * sat p q k + a.val) / q := by
  have hs_pos : 0 < sat p q (k + 1) := sat_pos hq hpq (by omega)
  have hrec := rep_pos_rec hs_pos hq hpq
  set m : ℕ := (q * sat p q (k + 1)) / p
  set a : Fin p := ⟨(q * sat p q (k + 1)) % p, Nat.mod_lt _ (hq.trans hpq)⟩
  have hge_all : ∀ d ∈ rep p q m ++ [a], p - q ≤ d.val := by
    rw [← hrec]
    exact forall_digit_ge_rep_sat hq hpq hcop (k + 1)
  have ha_ge : p - q ≤ a.val := hge_all a (by simp)
  have hm_ge : ∀ d ∈ rep p q m, p - q ≤ d.val := fun d hd ↦
    hge_all d (List.mem_append_left [a] hd)
  have hm_len : (rep p q m).length = k := by
    have hlen := congrArg List.length hrec
    rw [length_rep_sat hq hpq (k + 1), List.length_append, List.length_singleton] at hlen
    omega
  have hm_adm : IsAdmissible p q (rep p q m) :=
    ((isCanonicalAdmissible_iff_isAdmissible_and_isCanonical p q _).mp
      (isCanonicalAdmissible_iff.mpr ⟨m, rfl⟩)).1
  have hm_rep : rep p q m = rep p q (sat p q k) :=
    eq_rep_sat_of_isAdmissible hq hpq hcop hm_adm hm_len hm_ge
  have hm_eq : m = sat p q k := rep_injective hq hpq hm_rep
  have hmul : p * sat p q k + a.val = q * sat p q (k + 1) := by
    rw [← hm_eq]
    exact Nat.div_add_mod (q * sat p q (k + 1)) p
  refine ⟨a, ha_ge, ⟨sat p q (k + 1), hmul⟩, ?_, ?_⟩
  · rw [hrec, hm_rep]
  · rw [hmul, Nat.mul_div_right _ hq]

/-- Prefix stabilization of saturated words: for `0 < q < p`, `Nat.Coprime p q`, and `m ≤ k`,
`rep p q (sat p q m)` is a prefix of `rep p q (sat p q k)`. -/
theorem rep_sat_prefix_of_le {p q : ℕ} (hq : 0 < q) (hpq : q < p)
    (hcop : Nat.Coprime p q) {m k : ℕ} (hmk : m ≤ k) :
    rep p q (sat p q m) <+: rep p q (sat p q k) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hmk
  clear hmk
  induction d with
  | zero => simp
  | succ d ih =>
    obtain ⟨a, _, _, hrep, _⟩ := rep_sat_succ_eq_append hq hpq hcop (m + d)
    exact ih.trans ⟨[a], hrep.symm⟩

end PrefixExtension

section InfiniteWord

/-- The infinite saturated word `satInfWord hq hpq : ℕ → Fin p` for `0 < q < p`, whose `i`-th
letter is the `i`-th digit of `rep p q (sat p q (i + 1))`. -/
noncomputable def satInfWord {p q : ℕ} (hq : 0 < q) (hpq : q < p) (i : ℕ) : Fin p :=
  (rep p q (sat p q (i + 1)))[i]'(by rw [length_rep_sat hq hpq]; omega)

/-- Definitional unfolding of `PaperLib.RationalBase.satInfWord`. -/
lemma satInfWord_def {p q : ℕ} (hq : 0 < q) (hpq : q < p) (i : ℕ) :
    satInfWord hq hpq i =
      (rep p q (sat p q (i + 1)))[i]'(by rw [length_rep_sat hq hpq]; omega) := by rfl

/-- Under `0 < q < p` and `Nat.Coprime p q`, the length-`k` prefix of `satInfWord hq hpq`
equals `rep p q (sat p q k)`. -/
theorem infPrefix_satInfWord {p q : ℕ} (hq : 0 < q) (hpq : q < p)
    (hcop : Nat.Coprime p q) (k : ℕ) :
    List.infPrefix (satInfWord hq hpq) k = rep p q (sat p q k) := by
  refine List.ext_getElem (by rw [List.length_infPrefix, length_rep_sat hq hpq]) fun i hi _ ↦ ?_
  rw [List.length_infPrefix] at hi
  rw [List.getElem_infPrefix, satInfWord_def]
  have hpref := rep_sat_prefix_of_le hq hpq hcop (by omega : i + 1 ≤ k)
  exact hpref.getElem (i := i) (by rw [length_rep_sat hq hpq]; omega)

/-- Every letter of `satInfWord hq hpq` is at least `p - q` when `0 < q < p` and
`Nat.Coprime p q`. -/
theorem sub_le_satInfWord {p q : ℕ} (hq : 0 < q) (hpq : q < p)
    (hcop : Nat.Coprime p q) (i : ℕ) :
    p - q ≤ (satInfWord hq hpq i).val := by
  rw [satInfWord_def]
  exact forall_digit_ge_rep_sat hq hpq hcop (i + 1) _ (List.getElem_mem _)

/-- The infinite saturated word viewed as a sequence over the restricted large-digit alphabet
`{d : Fin p // p - q ≤ d.val}`. -/
noncomputable def satInfDigitWord {p q : ℕ} (hq : 0 < q) (hpq : q < p)
    (hcop : Nat.Coprime p q) (i : ℕ) : {d : Fin p // p - q ≤ d.val} :=
  ⟨satInfWord hq hpq i, sub_le_satInfWord hq hpq hcop i⟩

/-- Definitional unfolding of `PaperLib.RationalBase.satInfDigitWord`. -/
lemma satInfDigitWord_def {p q : ℕ} (hq : 0 < q) (hpq : q < p)
    (hcop : Nat.Coprime p q) (i : ℕ) :
    satInfDigitWord hq hpq hcop i =
      ⟨satInfWord hq hpq i, sub_le_satInfWord hq hpq hcop i⟩ := by rfl

/-- Coercion of `satInfDigitWord` to `Fin p` recovers `satInfWord`. -/
@[simp, grind =]
theorem val_satInfDigitWord {p q : ℕ} (hq : 0 < q) (hpq : q < p)
    (hcop : Nat.Coprime p q) (i : ℕ) :
    (satInfDigitWord hq hpq hcop i).val = satInfWord hq hpq i := by rfl

/-- Asymptotic growth factor: for `0 < q < p` and `Nat.Coprime p q`, the consecutive ratios
`sat p q (k + 1) / sat p q k` converge to `p / q` in `ℝ`. -/
theorem tendsto_sat_ratio {p q : ℕ} (hq : 0 < q) (hpq : q < p) (hcop : Nat.Coprime p q) :
    Filter.Tendsto (fun k : ℕ ↦ (sat p q (k + 1) : ℝ) / (sat p q k : ℝ))
      Filter.atTop (nhds ((p : ℝ) / q)) := by
  have hqR : (0 : ℝ) < q := Nat.cast_pos.mpr hq
  have hp_div_tendsto :
      Filter.Tendsto (fun k : ℕ ↦ (p : ℝ) / ((q : ℝ) * (k : ℝ))) Filter.atTop (nhds 0) := by
    have hmul : Filter.Tendsto (fun k : ℕ ↦ (q : ℝ) * (k : ℝ)) Filter.atTop Filter.atTop :=
      Filter.Tendsto.const_mul_atTop hqR tendsto_natCast_atTop_atTop
    exact tendsto_const_nhds.div_atTop hmul
  have hdiff :
      Filter.Tendsto (fun k : ℕ ↦ (sat p q (k + 1) : ℝ) / (sat p q k : ℝ) - (p : ℝ) / q)
        Filter.atTop (nhds 0) := by
    refine squeeze_zero_norm' ?_ hp_div_tendsto
    filter_upwards [Filter.eventually_ge_atTop 1] with k hk
    have hk_le : k ≤ sat p q k := (strictMono_sat hq hpq).id_le k
    have hs_pos : (0 : ℝ) < (sat p q k : ℝ) := Nat.cast_pos.mpr (by omega)
    obtain ⟨a, -, hdvd, -, hdiv⟩ := rep_sat_succ_eq_append hq hpq hcop k
    have hmul : q * sat p q (k + 1) = p * sat p q k + a.val := by
      rw [hdiv]
      exact Nat.mul_div_cancel' hdvd
    have hmulR : (q : ℝ) * (sat p q (k + 1) : ℝ) = (p : ℝ) * (sat p q k : ℝ) + (a.val : ℝ) := by
      exact_mod_cast hmul
    have hdiff_eq :
        (sat p q (k + 1) : ℝ) / (sat p q k : ℝ) - (p : ℝ) / q =
          (a.val : ℝ) / ((q : ℝ) * (sat p q k : ℝ)) := by
      have hq0 : (q : ℝ) ≠ 0 := hqR.ne'
      have hs0 : (sat p q k : ℝ) ≠ 0 := hs_pos.ne'
      field_simp
      linarith
    rw [Real.norm_eq_abs, hdiff_eq, abs_of_nonneg (by positivity)]
    have ha_le : (a.val : ℝ) ≤ (p : ℝ) := by exact_mod_cast a.isLt.le
    have hden_le : (q : ℝ) * (k : ℝ) ≤ (q : ℝ) * (sat p q k : ℝ) :=
      mul_le_mul_of_nonneg_left (by exact_mod_cast hk_le) hqR.le
    have hden_pos : (0 : ℝ) < (q : ℝ) * (k : ℝ) :=
      mul_pos hqR (Nat.cast_pos.mpr (by omega))
    calc (a.val : ℝ) / ((q : ℝ) * (sat p q k : ℝ))
        ≤ (p : ℝ) / ((q : ℝ) * (sat p q k : ℝ)) :=
          div_le_div_of_nonneg_right ha_le (by positivity)
      _ ≤ (p : ℝ) / ((q : ℝ) * (k : ℝ)) :=
          div_le_div_of_nonneg_left (Nat.cast_nonneg p) hden_pos hden_le
  simpa using hdiff.add_const ((p : ℝ) / q)

end InfiniteWord

section Witnesses

private lemma rep_three_two_step (n : ℕ) {m : ℕ} {u : List (Fin 3)} {d : Fin 3} (hn : 0 < n)
    (hdiv : (2 * n) / 3 = m) (hmod : (2 * n) % 3 = d.val) (hm : rep 3 2 m = u) :
    rep 3 2 n = u ++ [d] := by
  rw [rep_pos_rec hn (by omega) (by omega), hdiv, hm]
  congr 2
  exact Fin.ext hmod

private lemma sat_three_two_of_rep {n : ℕ} (hn : 1 ≤ n) {w : List (Fin 3)}
    (hrep : rep 3 2 n = w) (hge : ∀ d ∈ w, 1 ≤ d.val) :
    sat 3 2 w.length = n := by
  have hs := sat_length_rep_eq_of_forall_ge (by omega : 0 < 2) (by omega : 2 < 3)
    (by decide) hn (fun d hd ↦ hge d (hrep ▸ hd))
  simpa [hrep] using hs

/-- Base-$3/2$ witness: `rep 3 2 7 = [2, 1, 2, 2]`. -/
theorem rep_three_two_seven :
    rep 3 2 7 = [⟨2, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩, ⟨2, by omega⟩] :=
  rep_three_two_step 7 (by omega) rfl rfl rep_three_two_four

/-- Base-$3/2$ witness: `rep 3 2 11 = [2, 1, 2, 2, 1]`. -/
theorem rep_three_two_eleven :
    rep 3 2 11 =
      [⟨2, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩, ⟨2, by omega⟩, ⟨1, by omega⟩] :=
  rep_three_two_step 11 (by omega) rfl rfl rep_three_two_seven

/-- Base-$3/2$ witness: `rep 3 2 17 = [2, 1, 2, 2, 1, 1]`. -/
theorem rep_three_two_seventeen :
    rep 3 2 17 =
      [⟨2, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩, ⟨2, by omega⟩, ⟨1, by omega⟩,
        ⟨1, by omega⟩] :=
  rep_three_two_step 17 (by omega) rfl rfl rep_three_two_eleven

/-- Base-$3/2$ witness: `rep 3 2 26 = [2, 1, 2, 2, 1, 1, 1]`. -/
theorem rep_three_two_twenty_six :
    rep 3 2 26 =
      [⟨2, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩, ⟨2, by omega⟩, ⟨1, by omega⟩,
        ⟨1, by omega⟩, ⟨1, by omega⟩] :=
  rep_three_two_step 26 (by omega) rfl rfl rep_three_two_seventeen

/-- Base-$3/2$ saturated value at length `1`: `sat 3 2 1 = 1`. -/
theorem sat_three_two_one : sat 3 2 1 = 1 :=
  sat_three_two_of_rep (by omega) rep_three_two_one (by decide)

/-- Base-$3/2$ saturated value at length `2`: `sat 3 2 2 = 2`. -/
theorem sat_three_two_two : sat 3 2 2 = 2 :=
  sat_three_two_of_rep (by omega) rep_three_two_two (by decide)

/-- Base-$3/2$ saturated value at length `3`: `sat 3 2 3 = 4`. -/
theorem sat_three_two_three : sat 3 2 3 = 4 :=
  sat_three_two_of_rep (by omega) rep_three_two_four (by decide)

/-- Base-$3/2$ saturated value at length `4`: `sat 3 2 4 = 7`. -/
theorem sat_three_two_four : sat 3 2 4 = 7 :=
  sat_three_two_of_rep (by omega) rep_three_two_seven (by decide)

/-- Base-$3/2$ saturated value at length `5`: `sat 3 2 5 = 11`. -/
theorem sat_three_two_five : sat 3 2 5 = 11 :=
  sat_three_two_of_rep (by omega) rep_three_two_eleven (by decide)

/-- Base-$3/2$ saturated value at length `6`: `sat 3 2 6 = 17`. -/
theorem sat_three_two_six : sat 3 2 6 = 17 :=
  sat_three_two_of_rep (by omega) rep_three_two_seventeen (by decide)

/-- Base-$3/2$ saturated value at length `7`: `sat 3 2 7 = 26`. -/
theorem sat_three_two_seven : sat 3 2 7 = 26 :=
  sat_three_two_of_rep (by omega) rep_three_two_twenty_six (by decide)

/-- First seven digits of the infinite saturated word in base `3/2`:
`List.infPrefix (satInfWord _ _) 7 = [2, 1, 2, 2, 1, 1, 1]`. -/
theorem infPrefix_satInfWord_three_two_seven :
    List.infPrefix (satInfWord (by omega : 0 < 2) (by omega : 2 < 3)) 7 =
      [⟨2, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩, ⟨2, by omega⟩, ⟨1, by omega⟩,
        ⟨1, by omega⟩, ⟨1, by omega⟩] := by
  rw [infPrefix_satInfWord _ _ (by decide), sat_three_two_seven, rep_three_two_twenty_six]

/-- Explicit closed form in integer base `p ≥ 2` (`q = 1`): `sat p 1 k = p ^ k - 1`. -/
theorem sat_base_one_eq {p : ℕ} (hp : 1 < p) (k : ℕ) : sat p 1 k = p ^ k - 1 := by
  induction k with
  | zero => rw [sat_zero Nat.one_pos hp, pow_zero, Nat.sub_self]
  | succ k ih =>
    obtain ⟨a, ha_ge, -, -, hsat⟩ :=
      rep_sat_succ_eq_append Nat.one_pos hp (Nat.coprime_one_right p) k
    have ha_val : a.val = p - 1 := by have := a.isLt; omega
    have hpow : 1 ≤ p ^ k := Nat.one_le_pow k p (by omega)
    have hpow_succ : 1 ≤ p * p ^ k := Nat.mul_pos (by omega) hpow
    rw [hsat, ih, ha_val, Nat.div_one, pow_succ']
    zify [hpow, hpow_succ, (by omega : 1 ≤ p)]
    ring

/-- Base-$10$ saturated formula: `sat 10 1 k = 10 ^ k - 1` for all `k : ℕ`. -/
theorem sat_ten_one_eq (k : ℕ) : sat 10 1 k = 10 ^ k - 1 :=
  sat_base_one_eq (by omega) k

/-- Base-$10$ saturated witness at length `2`: `sat 10 1 2 = 99`. -/
theorem sat_ten_one_two : sat 10 1 2 = 99 := by
  rw [sat_ten_one_eq]; norm_num

/-- Non-saturation witness at `0`: `0` is never saturated, even though `rep p q 0 = []` jumps
in length at `n = 1` when `0 < q < p`. -/
theorem not_isSaturated_zero (p q : ℕ) : ¬ IsSaturated p q 0 := by
  intro hsat
  exact Nat.not_succ_le_zero 0 (isSaturated_iff.mp hsat).1

/-- Non-saturation witness in base `3/2`: `3` is not saturated because `rep 3 2 3 = [2, 1, 0]`
contains `0 < 1` and has the same length `3` as `rep 3 2 4 = [2, 1, 2]`. -/
theorem not_isSaturated_three_two_three : ¬ IsSaturated 3 2 3 := by
  intro hsat
  have hlt := (isSaturated_iff_length_lt_succ 3 2 3).mp hsat |>.2
  rw [rep_three_two_three, rep_three_two_four] at hlt
  simp only [List.length_cons, List.length_nil] at hlt
  omega

end Witnesses

end PaperLib.RationalBase
