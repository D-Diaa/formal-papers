module

public import PaperLib.Combinatorics.Words.Christoffel
public import PaperLib.Combinatorics.Words.FibonacciWord
public import PaperLib.Combinatorics.Words.OverlapFree
public import PaperLib.Combinatorics.Words.Period

import PaperLib.Combinatorics.Words.Bifix
import PaperLib.Combinatorics.Words.OverlapSuffix
import PaperLib.Combinatorics.Words.Pirillo
import PaperLib.Computability.AutomaticSequence.ThueMorse
import PaperLib.Computability.AutomaticSequence.UniformMorphism
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Nat.Fib.Basic
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Set.Card
import Mathlib.NumberTheory.Real.GoldenRatio
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Zify

/-!
# Fine–Wilf Periodicity, Thue–Morse Overlap-Freeness, and 1-Balanced Binary Complexity

Foundational combinatorics on words under standard Lean axioms:
1. **Sharp Fine–Wilf Periodicity**:
  `PaperLib.Combinatorics.Words.fineWilfTheorem_twoPeriods_gcdThreshold_sharp`,
  `PaperLib.Combinatorics.Words.fineWilf_parametric_sharpness`,
  `PaperLib.Combinatorics.Words.minimalPeriod_dvd_of_threshold`.
2. **Thue–Morse Overlap-Freeness & Cube-Freeness**:
  `PaperLib.Combinatorics.Words.thueMorseWord_isOverlapFree_cubeFree`,
  `PaperLib.Combinatorics.Words.isOverlapFree_expandWord_iff`,
  `PaperLib.Combinatorics.Words.IsWordCubeFree`,
  `PaperLib.Combinatorics.Words.IsInfCubeFree`.
3. **1-Balanced Binary Complexity & Sturmian Equivalence**:
  `PaperLib.Combinatorics.Words.IsBalancedBinary`,
  `PaperLib.Combinatorics.Words.IsSturmianBinary`,
  `PaperLib.Combinatorics.Words.balancedBinaryWord_subwordComplexity_leNPlus1`,
  `PaperLib.Combinatorics.Words.morse_hedlund_eventuallyPeriodic_iff`,
  `PaperLib.Combinatorics.Words.isSturmianBinary_iff_isBalancedBinary_and_not_eventuallyPeriodic`,
  `PaperLib.Combinatorics.Words.isBalancedBinary_fibonacciWord`.

Corresponds 1-to-1
(`\label{sec:tmsfw_main}`).
-/

public section

namespace PaperLib.Combinatorics.Words

/-! ### 1. Sharp Fine–Wilf Periodicity Theorem -/

section FineWilfSharpness

/-- For `p, q ≥ 1`, `Nat.gcd p q < min p q` holds iff neither `p` nor `q` divides the other. -/
theorem fineWilf_not_dvd_iff_gcd_lt_min {p q : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q) :
    Nat.gcd p q < min p q ↔ ¬ p ∣ q ∧ ¬ q ∣ p := by
  have hle : Nat.gcd p q ≤ min p q := le_min (Nat.gcd_le_left q hp) (Nat.gcd_le_right p hq)
  refine ⟨fun hlt ↦ ⟨fun h ↦ by have := Nat.gcd_eq_left h; omega,
    fun h ↦ by have := Nat.gcd_eq_right h; omega⟩, fun ⟨hpq, hqp⟩ ↦ lt_of_le_of_ne hle fun heq ↦ ?_⟩
  rcases eq_or_lt_of_le (min_le_left p q) with hmp | _
  · exact hpq (Nat.gcd_eq_left_iff_dvd.mp (heq.trans hmp))
  · exact hqp (Nat.gcd_eq_right_iff_dvd.mp (heq.trans (by omega : min p q = q)))

private lemma bool_count_false_add_count_true (w : List Bool) :
    w.count false + w.count true = w.length := by
  induction w with | nil => rfl | cons b w ih => cases b <;> [
    (rw [List.count_cons_self, List.count_cons_of_ne (by decide), List.length_cons]; omega);
    (rw [List.count_cons_of_ne (by decide), List.count_cons_self, List.length_cons]; omega)]

/-- Number of `true` entries in `List.centralWord a b` for `a, b ≥ 1`. -/
theorem centralWord_count_true {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    (List.centralWord a b).count true = b - 1 := by
  have hc := congrArg (List.count true)
    (List.lowerChristoffel_eq_false_append_central_append_true ha hb)
  have hct : (List.lowerChristoffel a b).count true = b := by
    rw [← List.countTrue_def, List.countTrue_lowerChristoffel (by omega)]
  rw [hct, List.cons_append, List.count_cons, List.count_append, List.count_singleton] at hc
  simp only [beq_iff_eq, Bool.false_eq_true, ↓reduceIte, add_zero] at hc; omega

/-- Number of `false` entries in `List.centralWord a b` for `a, b ≥ 1`. -/
theorem centralWord_count_false {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    (List.centralWord a b).count false = a - 1 := by
  have := bool_count_false_add_count_true (List.centralWord a b)
  have := List.length_centralWord a b; have := centralWord_count_true ha hb; omega

/-- For `a, b ≥ 2`, `List.centralWord a b` contains both `false` and `true`. -/
theorem centralWord_mem_false_and_true {a b : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b) :
    false ∈ List.centralWord a b ∧ true ∈ List.centralWord a b :=
  ⟨List.count_pos_iff.mp (by rw [centralWord_count_false (by omega) (by omega)]; omega),
    List.count_pos_iff.mp (by rw [centralWord_count_true (by omega) (by omega)]; omega)⟩

/-- For coprime `p, q ≥ 2`, there exist coprime `a, b ≥ 2` summing to `p + q` such that
`List.centralWord a b` has length `p + q - 2`, bounded periods `p` and `q`, and both letters. -/
theorem centralWord_hasBoundedPeriod_pair_of_coprime {p q : ℕ} (hp : 2 ≤ p) (hq : 2 ≤ q)
    (hcop : Nat.Coprime p q) :
    ∃ a b : ℕ, 2 ≤ a ∧ 2 ≤ b ∧ a + b = p + q ∧ Nat.Coprime a b ∧
      (List.centralWord a b).length = p + q - 2 ∧
      (List.centralWord a b).HasBoundedPeriod p ∧ (List.centralWord a b).HasBoundedPeriod q ∧
      false ∈ List.centralWord a b ∧ true ∈ List.centralWord a b := by
  obtain ⟨a, b, ha1, _, hb1, _, _, hcop_ab, ha_mod, hb_mod⟩ :=
    List.exists_mod_inverses_coprime_add (by omega : 1 ≤ q) (by omega : 1 ≤ p) hcop.symm
  have hsum_eq : a + b = p + q := by omega
  have ha2 : 2 ≤ a := by
    by_contra! ha; have : a = 1 := (by omega); subst this; have heq := ha_mod
    rw [Nat.ModEq, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at heq; omega
  have hb2 : 2 ≤ b := by
    by_contra! hb; have : b = 1 := (by omega); subst this; have heq := hb_mod
    rw [Nat.ModEq, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at heq; omega
  have hpb_mod : p * b ≡ 1 [MOD a + b] := by
    rw [hsum_eq, Nat.mul_comm]; simpa [Nat.add_comm] using hb_mod
  have hqb_mod : q * b ≡ a + b - 1 [MOD a + b] := by
    have hq_nat : q * b + p * b = (a + b) * b := by rw [← Nat.add_mul, add_comm q p, ← hsum_eq]
    exact Nat.ModEq.add_right_cancel' 1 <| (hpb_mod.symm.add_left (q * b)).trans <| by
      rw [hq_nat, Nat.ModEq, Nat.mul_mod_right, show a + b - 1 + 1 = a + b by omega, Nat.mod_self]
  obtain ⟨hmem_f, hmem_t⟩ := centralWord_mem_false_and_true ha2 hb2
  exact ⟨a, b, ha2, hb2, hsum_eq, hcop_ab, by rw [List.length_centralWord, hsum_eq],
    List.centralWord_hasBoundedPeriod_inv_right ha2 hb1 hcop_ab (by omega) hpb_mod,
    List.centralWord_hasBoundedPeriod_inv_left ha1 hb2 hcop_ab (by omega) hqb_mod, hmem_f, hmem_t⟩

/-- Minimal period divisibility under the Fine–Wilf threshold. -/
theorem minimalPeriod_dvd_of_threshold {α : Type*} {w : List α} {q : ℕ}
    (hq : w.HasBoundedPeriod q)
    (hlen : w.minimalPeriod + q - Nat.gcd w.minimalPeriod q ≤ w.length) :
    w.minimalPeriod ∣ q := List.minimalPeriod_dvd hq hlen

/-- **Fine–Wilf Periodicity Theorem**: two bounded periods `p, q` on a word of length
`≥ p + q - Nat.gcd p q` imply bounded period `Nat.gcd p q`. -/
theorem fineWilfTheorem_twoPeriods_gcdThreshold {α : Type*} {w : List α} {p q : ℕ}
    (hp : w.HasBoundedPeriod p) (hq : w.HasBoundedPeriod q)
    (hlen : p + q - Nat.gcd p q ≤ w.length) : w.HasBoundedPeriod (Nat.gcd p q) := hp.gcd hq hlen

private lemma div_lt_of_lt_mul_add_pred {d m i : ℕ}
    (hi : i < d * m + (d - 1)) (hmod : i % d = d - 1) : i / d < m := by
  have hdecomp := (Nat.div_add_mod i d).symm; rw [hmod] at hdecomp
  by_contra! hge; have := Nat.mul_le_mul_left d hge; omega

private def inflateBool (d : ℕ) (w₀ : List Bool) : List Bool :=
  List.ofFn fun i : Fin (d * w₀.length + (d - 1)) ↦
    if h : i.1 % d = d - 1 then w₀[i.1 / d]'(div_lt_of_lt_mul_add_pred i.2 h) else false

private lemma length_inflateBool (d : ℕ) (w₀ : List Bool) :
    (inflateBool d w₀).length = d * w₀.length + (d - 1) := by simp [inflateBool]

private lemma getElem_inflateBool {d : ℕ} (w₀ : List Bool) {i : ℕ}
    (hi : i < (inflateBool d w₀).length) : (inflateBool d w₀)[i] = if h : i % d = d - 1 then
      w₀[i / d]'(div_lt_of_lt_mul_add_pred (by simpa [length_inflateBool] using hi) h)
    else false := by simp only [inflateBool, List.getElem_ofFn]

private lemma inflateBool_hasBoundedPeriod {d r : ℕ} (hd : 1 ≤ d) {w₀ : List Bool}
    (hr : w₀.HasBoundedPeriod r) : (inflateBool d w₀).HasBoundedPeriod (d * r) := by
  rw [List.hasBoundedPeriod_iff_getElem]; have hlen := length_inflateBool d w₀
  refine ⟨Nat.mul_pos hd hr.pos, by have := Nat.mul_le_mul_left d hr.le_length; omega,
    fun i hi ↦ ?_⟩
  rw [getElem_inflateBool w₀ (by omega), getElem_inflateBool w₀ hi]
  have hmod_eq : (i + d * r) % d = i % d := Nat.add_mul_mod_self_left i d r
  have hdiv_eq : (i + d * r) / d = i / d + r := Nat.add_mul_div_left i r hd
  by_cases hmod : i % d = d - 1
  · have hmod' : (i + d * r) % d = d - 1 := hmod_eq.trans hmod
    simp only [hmod, hmod', ↓reduceDIte]
    have hlt' : i / d + r < w₀.length := by
      have := div_lt_of_lt_mul_add_pred (by simpa [hlen] using hi) hmod'; rwa [hdiv_eq] at this
    exact (hr.getElem_eq_add hlt').trans (by congr 1; exact hdiv_eq.symm)
  · simp only [hmod, show (i + d * r) % d ≠ d - 1 by rwa [hmod_eq], ↓reduceDIte]

private lemma inflateBool_not_hasBoundedPeriod {d : ℕ} (hd : 1 ≤ d) {w₀ : List Bool}
    (hf : false ∈ w₀) (ht : true ∈ w₀) : ¬ (inflateBool d w₀).HasBoundedPeriod d := by
  intro hper; obtain ⟨i₀, hi₀, hw₀_f⟩ := List.getElem_of_mem hf
  obtain ⟨i₁, hi₁, hw₀_t⟩ := List.getElem_of_mem ht
  have hrem : d - 1 < d := Nat.sub_lt hd Nat.zero_lt_one; have hlen := length_inflateBool d w₀
  have hmod (i : ℕ) : (d * i + (d - 1)) % d = d - 1 := by
    rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hrem]
  have hval {i : ℕ} (hi : i < w₀.length) :
      (inflateBool d w₀)[d * i + (d - 1)]'(by rw [hlen]; nlinarith) = w₀[i] := by
    rw [getElem_inflateBool]; simp only [hmod i, ↓reduceDIte]
    have hdiv : (d * i + (d - 1)) / d = i := by
      rw [Nat.mul_add_div hd, Nat.div_eq_of_lt hrem, Nat.add_zero]
    have hopt := congrArg (w₀[·]?) hdiv
    rw [List.getElem?_eq_getElem (div_lt_of_lt_mul_add_pred (by nlinarith) (hmod i)),
      List.getElem?_eq_getElem hi] at hopt; exact Option.some.inj hopt
  have heq := hper.getElem_eq_of_mod_eq (by rw [hlen]; nlinarith) (by rw [hlen]; nlinarith)
    ((hmod i₀).trans (hmod i₁).symm)
  rw [hval hi₀, hval hi₁, hw₀_f, hw₀_t] at heq; exact Bool.false_ne_true heq

/-- **Parametric Sharpness of Fine–Wilf's Theorem**. -/
theorem fineWilf_parametric_sharpness {p q : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q)
    (hlt : Nat.gcd p q < min p q) :
    ∃ w : List Bool, w.length = p + q - Nat.gcd p q - 1 ∧
      w.HasBoundedPeriod p ∧ w.HasBoundedPeriod q ∧ ¬ w.HasBoundedPeriod (Nat.gcd p q) := by
  set d := Nat.gcd p q; have hd : 1 ≤ d := Nat.gcd_pos_of_pos_left q hp
  have hd' : 1 ≤ d := Nat.gcd_pos_of_pos_right p hq; set p' := p / d; set q' := q / d
  have hp_eq : d * p' = p := Nat.mul_div_cancel' (Nat.gcd_dvd_left p q)
  have hq_eq : d * q' = q := Nat.mul_div_cancel' (Nat.gcd_dvd_right p q)
  have hdp_lt : d < p := lt_of_lt_of_le hlt (min_le_left p q)
  have hdq_lt : d < q := lt_of_lt_of_le hlt (min_le_right p q)
  have hp'2 : 2 ≤ p' := by by_contra! h; nlinarith [Nat.mul_le_mul_left d (by omega : p' ≤ 1)]
  have hq'2 : 2 ≤ q' := by by_contra! h; nlinarith [Nat.mul_le_mul_left d (by omega : q' ≤ 1)]
  obtain ⟨a, b, _, _, _, _, hlen_cw, hper_p', hper_q', hf, ht⟩ :=
    centralWord_hasBoundedPeriod_pair_of_coprime hp'2 hq'2 (Nat.coprime_div_gcd_div_gcd hd')
  refine ⟨inflateBool d (List.centralWord a b), ?_, ?_, ?_,
    inflateBool_not_hasBoundedPeriod hd hf ht⟩
  · rw [length_inflateBool, hlen_cw]
    have hmul : d * (p' + q' - 2) = p + q - 2 * d := by
      zify [show 2 ≤ p' + q' by omega, show 2 * d ≤ p + q by omega]; nlinarith
    rw [hmul]; omega
  · rw [← hp_eq]; exact inflateBool_hasBoundedPeriod hd hper_p'
  · rw [← hq_eq]; exact inflateBool_hasBoundedPeriod hd hper_q'

/-- Divisibility-negated formulation of parametric Fine–Wilf sharpness. -/
theorem fineWilf_parametric_sharpness_of_not_dvd {p q : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q)
    (hpq : ¬ p ∣ q) (hqp : ¬ q ∣ p) :
    ∃ w : List Bool, w.length = p + q - Nat.gcd p q - 1 ∧
      w.HasBoundedPeriod p ∧ w.HasBoundedPeriod q ∧ ¬ w.HasBoundedPeriod (Nat.gcd p q) :=
  fineWilf_parametric_sharpness hp hq ((fineWilf_not_dvd_iff_gcd_lt_min hp hq).mpr ⟨hpq, hqp⟩)

/-- **Sharp Fine–Wilf Periodicity Theorem (packaged)**. -/
theorem fineWilfTheorem_twoPeriods_gcdThreshold_sharp.{u} :
    (∀ {α : Type u} {w : List α} {p q : ℕ},
      w.HasBoundedPeriod p → w.HasBoundedPeriod q →
      p + q - Nat.gcd p q ≤ w.length → w.HasBoundedPeriod (Nat.gcd p q)) ∧
    (∀ {p q : ℕ}, 1 ≤ p → 1 ≤ q → Nat.gcd p q < min p q →
      ∃ w : List Bool, w.length = p + q - Nat.gcd p q - 1 ∧
        w.HasBoundedPeriod p ∧ w.HasBoundedPeriod q ∧ ¬ w.HasBoundedPeriod (Nat.gcd p q)) :=
  ⟨fun hp hq hlen ↦ fineWilfTheorem_twoPeriods_gcdThreshold hp hq hlen,
    fun hp hq hlt ↦ fineWilf_parametric_sharpness hp hq hlt⟩

/-- Concrete `(3, 5)` sharpness witness: `[false, true, false, false, true, false]`. -/
private theorem fineWilf_three_five_sharpness_witness :
    let w : List Bool := [false, true, false, false, true, false]
    w = List.centralWord 5 3 ∧ w.length = 3 + 5 - Nat.gcd 3 5 - 1 ∧
      w.HasBoundedPeriod 3 ∧ w.HasBoundedPeriod 5 ∧ ¬ w.HasBoundedPeriod (Nat.gcd 3 5) ∧
      w.minimalPeriod = 3 := by
  intro w; have hp3 : w.HasBoundedPeriod 3 := by decide
  have hnp1 : ¬ w.HasBoundedPeriod (Nat.gcd 3 5) := by decide
  have hmin : w.minimalPeriod = 3 := by
    have hle := List.minimalPeriod_le hp3; have hmp := List.hasBoundedPeriod_minimalPeriod ⟨3, hp3⟩
    have h1 : w.minimalPeriod ≠ 1 := fun h1 ↦ (by decide : ¬ w.HasBoundedPeriod 1) (h1 ▸ hmp)
    have h2 : w.minimalPeriod ≠ 2 := fun h2 ↦ (by decide : ¬ w.HasBoundedPeriod 2) (h2 ▸ hmp)
    have hpos := hmp.pos; omega
  exact ⟨by decide, by decide, hp3, by decide, hnp1, hmin⟩

end FineWilfSharpness

/-! ### 2. Axel Thue's Overlap-Free & Cube-Free Thue–Morse Theorem -/

section ThueMorseOverlapFreeCubeFree

variable {α : Type*}

/-- A finite word `w : List α` is cube-free if no nonempty `u` satisfies `(u ++ u ++ u) <:+: w`. -/
def IsWordCubeFree (w : List α) : Prop := ∀ u : List α, u ≠ [] → ¬ (u ++ u ++ u) <:+: w

/-- Definitional unfolding of `IsWordCubeFree`. -/
theorem isWordCubeFree_def (w : List α) :
    IsWordCubeFree w = (∀ u : List α, u ≠ [] → ¬ (u ++ u ++ u) <:+: w) := by rfl

/-- Characterization of `IsWordCubeFree`. -/
theorem isWordCubeFree_iff {w : List α} :
    IsWordCubeFree w ↔ ∀ u : List α, u ≠ [] → ¬ (u ++ u ++ u) <:+: w := by rfl

/-- Negated-existential characterization of `IsWordCubeFree`. -/
theorem isWordCubeFree_iff_not_exists_cube {w : List α} :
    IsWordCubeFree w ↔ ¬ ∃ u : List α, u ≠ [] ∧ (u ++ u ++ u) <:+: w := by
  simp only [isWordCubeFree_iff, not_exists, not_and]

/-- An infinite word `w : ℕ → α` is cube-free if no nonempty `u` has `u ++ u ++ u` as a factor. -/
def IsInfCubeFree (w : ℕ → α) : Prop := ∀ u : List α, u ≠ [] → ¬ List.IsFactorOfInf (u ++ u ++ u) w

/-- Definitional unfolding of `IsInfCubeFree`. -/
theorem isInfCubeFree_def (w : ℕ → α) :
    IsInfCubeFree w = (∀ u : List α, u ≠ [] → ¬ List.IsFactorOfInf (u ++ u ++ u) w) := by rfl

/-- Characterization of `IsInfCubeFree`. -/
theorem isInfCubeFree_iff {w : ℕ → α} :
    IsInfCubeFree w ↔ ∀ u : List α, u ≠ [] → ¬ List.IsFactorOfInf (u ++ u ++ u) w := by rfl

/-- Slice characterization of `IsInfCubeFree`. -/
theorem isInfCubeFree_iff_forall_infSlice {w : ℕ → α} : IsInfCubeFree w ↔
    ∀ u : List α, u ≠ [] → ¬ ∃ i : ℕ, List.infSlice w i (3 * u.length) = u ++ u ++ u := by
  rw [isInfCubeFree_iff]; simp only [List.isFactorOfInf_iff, List.length_append,
    show ∀ n : ℕ, n + n + n = 3 * n from fun n ↦ by omega]

/-- Prefix characterization of `IsInfCubeFree`. -/
theorem isInfCubeFree_iff_forall_infPrefix {w : ℕ → α} :
    IsInfCubeFree w ↔ ∀ n : ℕ, IsWordCubeFree (List.infPrefix w n) := by
  simp only [isInfCubeFree_iff, List.isFactorOfInf_iff_exists_infix_infPrefix, isWordCubeFree_iff]
  exact ⟨fun h n u hu hinf ↦ h u hu ⟨n, hinf⟩, fun h u hu ⟨n, hinf⟩ ↦ h n u hu hinf⟩

/-- Every overlap-free finite word is cube-free. -/
theorem isWordCubeFree_of_isOverlapFreeWord {w : List α} (hw : w.IsOverlapFreeWord) :
    IsWordCubeFree w := fun u hu hinf ↦ by
  obtain ⟨a, u', rfl⟩ := List.exists_cons_of_ne_nil hu
  exact hw ([a] ++ u' ++ [a] ++ u' ++ [a]) (List.IsInfix.trans
    ⟨[], u', by simp only [List.nil_append, List.cons_append, List.append_assoc]⟩ hinf) ⟨a, u', rfl⟩

/-- Every overlap-free infinite word is cube-free. -/
theorem isInfCubeFree_of_isOverlapFreeInf {w : ℕ → α} (hw : List.IsOverlapFreeInf w) :
    IsInfCubeFree w := by
  rw [List.isOverlapFreeInf_iff_forall_infPrefix] at hw; rw [isInfCubeFree_iff_forall_infPrefix]
  exact fun n ↦ isWordCubeFree_of_isOverlapFreeWord (hw n)

private lemma isOverlapFree_iff_isOverlapFreeWord {w : List α} :
    List.IsOverlapFree w ↔ w.IsOverlapFreeWord := by
  rw [List.isOverlapFree_iff_forall_singleton, List.isOverlapFreeWord_iff]
  exact ⟨fun h _ hinf ⟨a, z, hz⟩ ↦ h a z (hz ▸ hinf),
    fun h a z hinf ↦ h ([a] ++ z ++ [a] ++ z ++ [a]) hinf ⟨a, z, rfl⟩⟩

/-- `TauCeti.thueMorseMorphism.expandWord` preserves and reflects overlap-freeness. -/
theorem isOverlapFree_expandWord_iff {x : List Bool} :
    (TauCeti.thueMorseMorphism.expandWord x).IsOverlapFreeWord ↔ x.IsOverlapFreeWord := by
  simpa only [← isOverlapFree_iff_isOverlapFreeWord] using
    (List.isOverlapFree_expandWord_thueMorseMorphism_iff (w := x))

/-- `TauCeti.thueMorseMorphism` is prolongable at `false` with fixed point `TauCeti.thueMorse`. -/
theorem thueMorse_isProlongable_and_fixedPoint :
    TauCeti.thueMorseMorphism.IsProlongable false ∧
      TauCeti.thueMorseMorphism.fixedPoint false = TauCeti.thueMorse :=
  ⟨TauCeti.isProlongable_thueMorseMorphism, TauCeti.fixedPoint_thueMorseMorphism⟩

/-- **Axel Thue's Overlap-Free and Cube-Free Theorem for Thue–Morse**. -/
theorem thueMorseWord_isOverlapFree_cubeFree :
    TauCeti.thueMorseMorphism.IsProlongable false ∧
      TauCeti.thueMorseMorphism.fixedPoint false = TauCeti.thueMorse ∧
      List.IsOverlapFreeInf TauCeti.thueMorse ∧ IsInfCubeFree TauCeti.thueMorse ∧
      (∀ u : List Bool, u ≠ [] →
        ¬ ∃ i : ℕ, List.infSlice TauCeti.thueMorse i (3 * u.length) = u ++ u ++ u) := by
  have hovf : List.IsOverlapFreeInf TauCeti.thueMorse :=
    List.isOverlapFreeInf_iff_forall_infPrefix.mpr fun n ↦ by
      rw [← List.infSlice_zero_left]
      exact isOverlapFree_iff_isOverlapFreeWord.mp (List.isOverlapFree_infSlice_thueMorse 0 n)
  have hcube := isInfCubeFree_of_isOverlapFreeInf hovf
  exact ⟨TauCeti.isProlongable_thueMorseMorphism, TauCeti.fixedPoint_thueMorseMorphism,
    hovf, hcube, isInfCubeFree_iff_forall_infSlice.mp hcube⟩

/-- Separation witness: `[false, true, false, true, false]` is an overlap that is cube-free. -/
private theorem overlap_not_cube_witness :
    let w : List Bool := [false, true, false, true, false]
    List.IsWordOverlap w ∧ ¬ w.IsOverlapFreeWord ∧ IsWordCubeFree w := by
  intro w; refine ⟨⟨false, [true], rfl⟩, fun h ↦ h w List.infix_rfl ⟨false, [true], rfl⟩, ?_⟩
  intro u hu hinf; have hlen := hinf.length_le; have := List.length_pos_of_ne_nil hu
  simp only [List.length_append, w, List.length_cons, List.length_nil] at hlen
  obtain ⟨a, rfl⟩ := List.length_eq_one_iff.mp (by omega : u.length = 1)
  cases a <;> [exact (by decide : ¬ ([false, false, false] <:+: w)) hinf;
    exact (by decide : ¬ ([true, true, true] <:+: w)) hinf]

/-- Concrete cube witness: `[false, false, false]`. -/
private theorem cube_word_witness :
    let w : List Bool := [false, false, false]
    (∃ u : List Bool, u ≠ [] ∧ (u ++ u ++ u) <:+: w) ∧
      ¬ IsWordCubeFree w ∧ ¬ w.IsOverlapFreeWord := by
  intro w; have hncf : ¬ IsWordCubeFree w := fun h ↦ h [false] (by decide) List.infix_rfl
  exact ⟨⟨[false], by decide, List.infix_rfl⟩, hncf,
    fun h ↦ hncf (isWordCubeFree_of_isOverlapFreeWord h)⟩

/-- Concrete Thue–Morse prefix witness: `[false, true, true, false]`. -/
private theorem overlapFree_four_witness :
    let w : List Bool := [false, true, true, false]
    w = List.infSlice TauCeti.thueMorse 0 4 ∧ w.IsOverlapFreeWord ∧ IsWordCubeFree w := by
  intro w; have htm2 : TauCeti.thueMorse 2 = true := by
    simpa only [mul_one] using (TauCeti.thueMorse_two_mul 1).trans TauCeti.thueMorse_one
  have htm3 : TauCeti.thueMorse 3 = false :=
    (TauCeti.thueMorse_two_mul_add_one 1).trans (by simp [TauCeti.thueMorse_one])
  have hslice : w = List.infSlice TauCeti.thueMorse 0 4 := by
    rw [List.infSlice_def]; change w = [0, 1, 2, 3].map TauCeti.thueMorse
    simp [TauCeti.thueMorse_zero, TauCeti.thueMorse_one, htm2, htm3, w]
  have hovf : w.IsOverlapFreeWord := by
    rw [hslice, List.infSlice_zero_left]
    exact List.isOverlapFreeInf_iff_forall_infPrefix.mp List.isOverlapFreeInf_thueMorse 4
  exact ⟨hslice, hovf, isWordCubeFree_of_isOverlapFreeWord hovf⟩

/-- Constant infinite words are not cube-free. -/
theorem not_isInfCubeFree_const : ¬ IsInfCubeFree (fun _ : ℕ ↦ false) := fun h ↦
  h [false] (by decide) (List.isFactorOfInf_iff.mpr ⟨0, by simp [List.infSlice_def]⟩)

end ThueMorseOverlapFreeCubeFree

/-! ### 3. 1-Balanced Binary Words, Morse–Hedlund Theorem, and Sturmian Equivalence -/

section BalancedBinarySturmian

variable {α : Type*}

/-- The set of length-`n` contiguous factors of a right-infinite word `w : ℕ → α`. -/
def factorSetOfLength (w : ℕ → α) (n : ℕ) : Set (List α) :=
  {u | u.length = n ∧ List.IsFactorOfInf u w}

/-- Definitional unfolding of `factorSetOfLength`. -/
theorem factorSetOfLength_def (w : ℕ → α) (n : ℕ) :
    factorSetOfLength w n = {u | u.length = n ∧ List.IsFactorOfInf u w} := by rfl

/-- Membership characterization of `factorSetOfLength` via `List.infSlice`. -/
@[grind =] theorem mem_factorSetOfLength_iff {w : ℕ → α} {n : ℕ} {u : List α} :
    u ∈ factorSetOfLength w n ↔ ∃ i : ℕ, List.infSlice w i n = u := by
  change (u.length = n ∧ List.IsFactorOfInf u w) ↔ ∃ i : ℕ, List.infSlice w i n = u
  rw [List.isFactorOfInf_iff]
  exact ⟨fun ⟨hlen, i, hi⟩ ↦ ⟨i, hlen ▸ hi⟩,
    fun ⟨i, hi⟩ ↦ ⟨hi ▸ List.length_infSlice w i n, i, by rw [← hi, List.length_infSlice]⟩⟩

/-- Subword complexity `p_w(n)` of a right-infinite word `w : ℕ → α`. -/
noncomputable def subwordComplexity (w : ℕ → α) (n : ℕ) : ℕ := (factorSetOfLength w n).ncard

/-- Definitional unfolding of `subwordComplexity`. -/
theorem subwordComplexity_def (w : ℕ → α) (n : ℕ) :
    subwordComplexity w n = (factorSetOfLength w n).ncard := by rfl

/-- A binary word `w : ℕ → Bool` is `1`-balanced if equal-length slices differ in
`true`-count by at most `1`. -/
def IsBalancedBinary (w : ℕ → Bool) : Prop :=
  ∀ n i j : ℕ, (List.infSlice w i n).count true ≤ (List.infSlice w j n).count true + 1

/-- Definitional unfolding of `IsBalancedBinary`. -/
theorem isBalancedBinary_def (w : ℕ → Bool) : IsBalancedBinary w =
    (∀ n i j : ℕ, (List.infSlice w i n).count true ≤ (List.infSlice w j n).count true + 1) := by
  rfl

/-- Characterization of `IsBalancedBinary`. -/
@[grind =] theorem isBalancedBinary_iff {w : ℕ → Bool} : IsBalancedBinary w ↔
    ∀ n i j : ℕ, (List.infSlice w i n).count true ≤ (List.infSlice w j n).count true + 1 := by
  rfl

/-- Factor-set characterization of `IsBalancedBinary`. -/
theorem isBalancedBinary_iff_factorSetOfLength {w : ℕ → Bool} :
    IsBalancedBinary w ↔ ∀ n : ℕ, ∀ u ∈ factorSetOfLength w n, ∀ v ∈ factorSetOfLength w n,
      (u.count true : ℤ) - (v.count true : ℤ) ≤ 1 := by
  simp only [isBalancedBinary_iff, mem_factorSetOfLength_iff]
  refine ⟨fun h n u ⟨i, hi⟩ v ⟨j, hj⟩ ↦ by subst hi hj; have := h n i j; omega, fun h n i j ↦ ?_⟩
  have := h n (List.infSlice w i n) ⟨i, rfl⟩ (List.infSlice w j n) ⟨j, rfl⟩; omega

/-- A right-infinite word `w : ℕ → α` is eventually periodic if `w (n + p) = w n` for some
`p > 0` and all sufficiently large `n`. -/
def IsEventuallyPeriodicInf (w : ℕ → α) : Prop :=
  ∃ N p : ℕ, 0 < p ∧ ∀ n : ℕ, N ≤ n → w (n + p) = w n

/-- Definitional unfolding of `IsEventuallyPeriodicInf`. -/
theorem isEventuallyPeriodicInf_def (w : ℕ → α) : IsEventuallyPeriodicInf w =
    (∃ N p : ℕ, 0 < p ∧ ∀ n : ℕ, N ≤ n → w (n + p) = w n) := by rfl

/-- Characterization of `IsEventuallyPeriodicInf`. -/
@[grind =] theorem isEventuallyPeriodicInf_iff {w : ℕ → α} : IsEventuallyPeriodicInf w ↔
    ∃ N p : ℕ, 0 < p ∧ ∀ n : ℕ, N ≤ n → w (n + p) = w n := by rfl

/-- A binary word `w : ℕ → Bool` is Sturmian if `subwordComplexity w n = n + 1` for all `n`. -/
def IsSturmianBinary (w : ℕ → Bool) : Prop := ∀ n : ℕ, subwordComplexity w n = n + 1

/-- Definitional unfolding of `IsSturmianBinary`. -/
theorem isSturmianBinary_def (w : ℕ → Bool) :
    IsSturmianBinary w = (∀ n : ℕ, subwordComplexity w n = n + 1) := by rfl

/-- Characterization of `IsSturmianBinary`. -/
@[grind =] theorem isSturmianBinary_iff {w : ℕ → Bool} :
    IsSturmianBinary w ↔ ∀ n : ℕ, subwordComplexity w n = n + 1 := by rfl

/-- A finite word `u` is a right-special factor of `w` if distinct letters `a ≠ b` extend it. -/
def IsRightSpecialFactor (w : ℕ → α) (u : List α) : Prop :=
  ∃ a b : α, a ≠ b ∧ (u ++ [a]) ∈ factorSetOfLength w (u.length + 1) ∧
    (u ++ [b]) ∈ factorSetOfLength w (u.length + 1)

/-- Definitional unfolding of `IsRightSpecialFactor`. -/
theorem isRightSpecialFactor_def (w : ℕ → α) (u : List α) : IsRightSpecialFactor w u =
    (∃ a b : α, a ≠ b ∧ (u ++ [a]) ∈ factorSetOfLength w (u.length + 1) ∧
      (u ++ [b]) ∈ factorSetOfLength w (u.length + 1)) := by rfl

/-- Characterization of `IsRightSpecialFactor`. -/
theorem isRightSpecialFactor_iff {w : ℕ → α} {u : List α} : IsRightSpecialFactor w u ↔
    ∃ a b : α, a ≠ b ∧ (u ++ [a]) ∈ factorSetOfLength w (u.length + 1) ∧
      (u ++ [b]) ∈ factorSetOfLength w (u.length + 1) := by rfl

/-- Boolean specialization of `IsRightSpecialFactor`. -/
theorem isRightSpecialFactor_bool_iff {w : ℕ → Bool} {u : List Bool} :
    IsRightSpecialFactor w u ↔ (u ++ [false]) ∈ factorSetOfLength w (u.length + 1) ∧
      (u ++ [true]) ∈ factorSetOfLength w (u.length + 1) :=
  ⟨fun ⟨a, b, hab, ha, hb⟩ ↦ by
     cases a <;> cases b <;> first | exact absurd rfl hab | exact ⟨ha, hb⟩ | exact ⟨hb, ha⟩,
   fun ⟨hf, ht⟩ ↦ ⟨false, true, by decide, hf, ht⟩⟩

private lemma length_eq_of_mem_factorSet {w : ℕ → α} {n : ℕ} {u : List α}
    (hu : u ∈ factorSetOfLength w n) : u.length = n := by
  obtain ⟨i, rfl⟩ := mem_factorSetOfLength_iff.mp hu; exact List.length_infSlice w i n

private lemma factorSetOfLength_finite [Finite α] (w : ℕ → α) (n : ℕ) :
    (factorSetOfLength w n).Finite :=
  (Set.finite_range (List.ofFn : (Fin n → α) → List α)).subset fun _ h ↦ by
    obtain ⟨i, rfl⟩ := mem_factorSetOfLength_iff.mp h
    exact ⟨fun k : Fin n ↦ w (i + k.1), (List.infSlice_eq_ofFn w i n).symm⟩

@[simp] theorem subwordComplexity_zero (w : ℕ → α) : subwordComplexity w 0 = 1 := by
  have h0 : factorSetOfLength w 0 = {[]} := by ext u; simp [mem_factorSetOfLength_iff, eq_comm]
  rw [subwordComplexity_def, h0, Set.ncard_singleton]

private lemma take_image_factorSetOfLength (w : ℕ → α) {m n : ℕ} (hmn : m ≤ n) :
    List.take m '' factorSetOfLength w n = factorSetOfLength w m := by
  ext u; simp only [Set.mem_image, mem_factorSetOfLength_iff]
  exact ⟨fun ⟨_, ⟨i, rfl⟩, hu⟩ ↦ ⟨i, by rw [← hu, List.infSlice_take, Nat.min_eq_left hmn]⟩,
    fun ⟨i, hi⟩ ↦ ⟨_, ⟨i, rfl⟩, by rw [List.infSlice_take, Nat.min_eq_left hmn, hi]⟩⟩

/-- Subword complexity over a finite alphabet is monotone in length. -/
theorem subwordComplexity_mono [Finite α] (w : ℕ → α) : Monotone (subwordComplexity w) :=
  fun _ _ hmn ↦ by
    rw [subwordComplexity_def, subwordComplexity_def, ← take_image_factorSetOfLength w hmn]
    exact Set.ncard_image_le (factorSetOfLength_finite w _)

private lemma factorSetOfLength_take {w : ℕ → α} {m k : ℕ} {x : List α}
    (hx : x ∈ factorSetOfLength w m) (hk : k ≤ m) : x.take k ∈ factorSetOfLength w k := by
  obtain ⟨i, rfl⟩ := mem_factorSetOfLength_iff.mp hx
  exact mem_factorSetOfLength_iff.mpr ⟨i, by rw [List.infSlice_take, Nat.min_eq_left hk]⟩

private lemma factorSetOfLength_drop {w : ℕ → α} {n k : ℕ} {x : List α}
    (hx : x ∈ factorSetOfLength w n) : x.drop k ∈ factorSetOfLength w (n - k) := by
  obtain ⟨i, rfl⟩ := mem_factorSetOfLength_iff.mp hx
  exact mem_factorSetOfLength_iff.mpr ⟨i + k, (List.infSlice_drop w i n k).symm⟩

private lemma infSlice_succ_right (w : ℕ → α) (i k : ℕ) :
    List.infSlice w i (k + 1) = List.infSlice w i k ++ [w (i + k)] := by
  simpa [List.infSlice_one] using List.infSlice_add w i k 1

private lemma infSlice_succ_left (w : ℕ → α) (i k : ℕ) :
    List.infSlice w i (k + 1) = w i :: List.infSlice w (i + 1) k := by
  have := List.infSlice_add w i 1 k
  rw [show 1 + k = k + 1 by omega, List.infSlice_one] at this; simpa using this

private lemma filter_take_subset_pair (w : ℕ → Bool) (n : ℕ) (E : Finset (List Bool))
    (hE : ∀ e ∈ E, e ∈ factorSetOfLength w (n + 1)) (u : List Bool) :
    E.filter (fun e ↦ e.take n = u) ⊆ {u ++ [false], u ++ [true]} := fun e he ↦ by
  rw [Finset.mem_filter] at he; obtain ⟨i, hi⟩ := mem_factorSetOfLength_iff.mp (hE e he.1)
  have htk := he.2; rw [← hi, List.infSlice_take, Nat.min_eq_left (by omega)] at htk
  rw [← hi, infSlice_succ_right, htk]; cases w (i + n) <;> simp

private lemma filter_pi_card_sum {V E : Finset (List Bool)} (π : List Bool → List Bool)
    (hmap : ∀ e ∈ E, π e ∈ V) : ∑ u ∈ V, (E.filter fun e ↦ π e = u).card = E.card := by
  rw [← Finset.card_biUnion]
  · congr 1; ext e; simp only [Finset.mem_biUnion, Finset.mem_filter]
    exact ⟨fun ⟨_, _, he, _⟩ ↦ he, fun he ↦ ⟨π e, hmap e he, he, rfl⟩⟩
  · intro u _ v _ huv; exact Finset.disjoint_left.2 fun e heu hev ↦ by
      simp only [Finset.mem_filter] at heu hev; exact huv (heu.2.symm.trans hev.2)

private lemma not_balanced_pair_mem {w : ℕ → Bool} (hw : IsBalancedBinary w) {n : ℕ}
    {s : List Bool} (ht : (true :: s ++ [true]) ∈ factorSetOfLength w n)
    (hf : (false :: s ++ [false]) ∈ factorSetOfLength w n) : False := by
  have hle := isBalancedBinary_iff_factorSetOfLength.mp hw n _ ht _ hf
  simp only [List.cons_append, List.count_cons, List.count_append] at hle; simp at hle; omega

/-- **Right-special uniqueness in `1`-balanced binary words**. -/
theorem rightSpecial_subsingleton_of_isBalancedOne {w : ℕ → Bool} (hw : IsBalancedBinary w)
    {n : ℕ} {u v : List Bool} (hu_len : u.length = n) (hv_len : v.length = n)
    (hu : IsRightSpecialFactor w u) (hv : IsRightSpecialFactor w v) : u = v := by
  by_contra hne; rw [isRightSpecialFactor_bool_iff, hu_len] at hu
  rw [isRightSpecialFactor_bool_iff, hv_len] at hv
  let S : Finset (Fin n) := Finset.univ.filter fun k : Fin n ↦
    u[k.1]'(hu_len ▸ k.2) ≠ v[k.1]'(hv_len ▸ k.2)
  have hS_ne : S.Nonempty := by
    by_contra! h_empty; exact hne (List.ext_getElem (hu_len.trans hv_len.symm) fun k hk₁ _ ↦ by
      simpa [S] using (by rw [h_empty]; simp : (⟨k, hu_len ▸ hk₁⟩ : Fin n) ∉ S))
  let jm := S.max' hS_ne; set j : ℕ := jm.1; have hj_lt : j < n := jm.2
  have hj_ne : u[j]'(by omega) ≠ v[j]'(by omega) :=
    (Finset.mem_filter.mp (Finset.max'_mem S hS_ne)).2
  have hdrop_eq : u.drop (j + 1) = v.drop (j + 1) := by
    refine List.ext_getElem (by simp [hu_len, hv_len]) fun t ht _ ↦ ?_
    simp only [List.length_drop, hu_len] at ht; simp only [List.getElem_drop]; by_contra hne_t
    have hle := Finset.le_max' S ⟨j + 1 + t, by omega⟩
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne_t⟩)
    simp [Fin.le_def, j] at hle; omega
  set s := u.drop (j + 1)
  have hdrop_u : u.drop j = u[j]'(by omega) :: s := List.drop_eq_getElem_cons (by omega)
  have hdrop_v : v.drop j = v[j]'(by omega) :: s := by
    rw [hdrop_eq]; exact List.drop_eq_getElem_cons (by omega)
  have hkill {x y : List Bool} (hx : x.length = n) (hxd : x.drop j = false :: s)
      (hyd : y.drop j = true :: s) (hxf : (x ++ [false]) ∈ factorSetOfLength w (n + 1))
      (hyt : (y ++ [true]) ∈ factorSetOfLength w (n + 1)) (hy : y.length = n) : False := by
    have hf := factorSetOfLength_drop (k := j) hxf; have ht := factorSetOfLength_drop (k := j) hyt
    rw [List.drop_append_of_le_length (by omega), hxd] at hf
    rw [List.drop_append_of_le_length (by omega), hyd] at ht; exact not_balanced_pair_mem hw ht hf
  cases hu0 : u[j]'(by omega) <;> cases hv0 : v[j]'(by omega) <;> first
    | exact hj_ne (hu0.trans hv0.symm)
    | exact hkill hu_len (hu0 ▸ hdrop_u) (hv0 ▸ hdrop_v) hu.1 hv.2 hv_len
    | exact hkill hv_len (hv0 ▸ hdrop_v) (hu0 ▸ hdrop_u) hv.1 hu.2 hu_len

/-- Set-theoretic subsingleton formulation of right-special uniqueness at length `n`. -/
theorem rightSpecialFactors_subsingleton_of_isBalancedOne {w : ℕ → Bool}
    (hw : IsBalancedBinary w) (n : ℕ) :
    {u : List Bool | u.length = n ∧ IsRightSpecialFactor w u}.Subsingleton :=
  fun _ ⟨hu_len, hu⟩ _ ⟨hv_len, hv⟩ ↦
    rightSpecial_subsingleton_of_isBalancedOne hw hu_len hv_len hu hv

/-- **Complexity upper bound for `1`-balanced binary words**. -/
theorem balancedBinaryWord_subwordComplexity_leNPlus1 {w : ℕ → Bool} (hw : IsBalancedBinary w) :
    ∀ n : ℕ, subwordComplexity w n ≤ n + 1 := by
  intro n; induction n with | zero => simp | succ n ih =>
    classical
    have hfin_n := factorSetOfLength_finite w n; have hfin_n1 := factorSetOfLength_finite w (n + 1)
    let V := hfin_n.toFinset; let E := hfin_n1.toFinset
    let ext : List Bool → Finset (List Bool) := fun u ↦ E.filter fun e ↦ e.take n = u
    have hsub_pair := filter_take_subset_pair w n E fun _ he ↦ hfin_n1.mem_toFinset.mp he
    have hpart : ∑ u ∈ V, (ext u).card = E.card := filter_pi_card_sum (List.take n) fun _ he ↦
      hfin_n.mem_toFinset.mpr (factorSetOfLength_take (hfin_n1.mem_toFinset.mp he) (by omega))
    let R : Finset (List Bool) := V.filter fun u ↦ (ext u).card = 2
    have hR_sub : R.card ≤ 1 := Finset.card_le_one.2 fun u hu v hv ↦ by
      simp only [R, Finset.mem_filter, V, hfin_n.mem_toFinset] at hu hv
      have hpair_eq {x : List Bool} (hx2 : (ext x).card = 2) :
          (x ++ [false]) ∈ factorSetOfLength w (n + 1) ∧
          (x ++ [true]) ∈ factorSetOfLength w (n + 1) := by
        have hpair := Finset.eq_of_subset_of_card_le (hsub_pair x)
          (by rw [Finset.card_pair (by simp : x ++ [false] ≠ x ++ [true]), hx2])
        have h0 : x ++ [false] ∈ ext x := by dsimp only [ext]; rw [hpair]; simp
        have h1 : x ++ [true] ∈ ext x := by dsimp only [ext]; rw [hpair]; simp
        exact ⟨hfin_n1.mem_toFinset.1 (Finset.mem_filter.1 h0).1,
          hfin_n1.mem_toFinset.1 (Finset.mem_filter.1 h1).1⟩
      exact rightSpecial_subsingleton_of_isBalancedOne hw (length_eq_of_mem_factorSet hu.1)
        (length_eq_of_mem_factorSet hv.1)
        (isRightSpecialFactor_bool_iff.mpr (length_eq_of_mem_factorSet hu.1 ▸ hpair_eq hu.2))
        (isRightSpecialFactor_bool_iff.mpr (length_eq_of_mem_factorSet hv.1 ▸ hpair_eq hv.2))
    have hsum_le : ∑ u ∈ V, (ext u).card ≤ ∑ u ∈ V, (1 + if (ext u).card = 2 then 1 else 0) :=
      Finset.sum_le_sum fun u _ ↦ by
        have hle2 := (Finset.card_le_card (hsub_pair u)).trans Finset.card_le_two
        change (ext u).card ≤ 2 at hle2; split_ifs <;> omega
    rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one, ← Finset.card_filter,
      hpart, ← Set.ncard_eq_toFinset_card _ hfin_n1, ← subwordComplexity_def,
      ← Set.ncard_eq_toFinset_card _ hfin_n, ← subwordComplexity_def] at hsum_le
    change subwordComplexity w (n + 1) ≤ subwordComplexity w n + R.card at hsum_le; omega

private lemma infSlice_getElem_of_eq {w : ℕ → α} {k n r : ℕ} {u : List α}
    (heq : List.infSlice w k n = u) (hr : r < n) :
    w (k + r) = u[r]'(by rw [← heq, List.length_infSlice]; exact hr) := by
  have h := congrArg (·[r]?) heq
  rw [List.getElem?_eq_getElem (by simp [hr]), List.getElem_infSlice,
    List.getElem?_eq_getElem (by rw [← heq, List.length_infSlice]; exact hr)] at h
  exact Option.some.inj h

private lemma exists_complexity_succ_eq_of_le {p : ℕ → ℕ} (hp0 : p 0 = 1) (hmono : Monotone p)
    {n : ℕ} (hn : p n ≤ n) : ∃ k < n, p (k + 1) = p k := by
  have hn_pos : 0 < n := by cases n with | zero => simp [hp0] at hn | succ _ => omega
  by_contra hno; push Not at hno
  have hge : ∀ k ≤ n, k + 1 ≤ p k := fun k ↦ by induction k with
    | zero => intro _; omega
    | succ k ih => intro _; have := ih (by omega); have := hmono (Nat.le_add_right k 1)
                   have := hno k (by omega); omega
  have := hge n le_rfl; omega

private lemma oneSided_eq_tail_of_succ_eq [Finite α] (w : ℕ → α) {n : ℕ}
    (h : subwordComplexity w (n + 1) = subwordComplexity w n)
    {i j : ℕ} (hij : List.infSlice w i n = List.infSlice w j n) :
    ∀ d : ℕ, w (i + d) = w (j + d) := by
  have hinj := Set.injOn_of_ncard_image_eq
    (by rw [take_image_factorSetOfLength w (Nat.le_succ n)]; exact h.symm)
    (factorSetOfLength_finite w (n + 1))
  have hdet (a b : ℕ) (hab : List.infSlice w a n = List.infSlice w b n) :
      List.infSlice w a (n + 1) = List.infSlice w b (n + 1) :=
    hinj (mem_factorSetOfLength_iff.mpr ⟨a, rfl⟩) (mem_factorSetOfLength_iff.mpr ⟨b, rfl⟩)
      (by rw [List.infSlice_take, List.infSlice_take, Nat.min_eq_left (Nat.le_succ n), hab])
  have hstep (d : ℕ) : List.infSlice w (i + d) n = List.infSlice w (j + d) n := by
    induction d with | zero => simpa using hij | succ d ih =>
      have hd := congrArg (List.drop 1) (hdet (i + d) (j + d) ih)
      simpa only [List.infSlice_drop, Nat.add_sub_cancel, Nat.add_assoc] using hd
  exact fun d ↦ by simpa only [Nat.add_zero, List.getElem_infSlice] using
    infSlice_getElem_of_eq (hdet _ _ (hstep d)) (Nat.zero_lt_succ n)

/-- **Elementary Morse–Hedlund Periodicity Theorem**: over any finite alphabet `α`, `w : ℕ → α`
is eventually periodic iff `subwordComplexity w n ≤ n` for some `n : ℕ`. -/
theorem morse_hedlund_eventuallyPeriodic_iff [Finite α] (w : ℕ → α) :
    IsEventuallyPeriodicInf w ↔ ∃ n : ℕ, subwordComplexity w n ≤ n := by
  constructor
  · rintro ⟨N, p, hp, hper⟩; refine ⟨N + p, ?_⟩
    have hsub : factorSetOfLength w (N + p) ⊆
        (fun i : Fin (N + p) ↦ List.infSlice w i.1 (N + p)) '' Set.univ := by
      rintro u hu; obtain ⟨i, rfl⟩ := mem_factorSetOfLength_iff.mp hu
      refine ⟨⟨if i < N then i else N + (i - N) % p, by split_ifs with h <;>
        [omega; (have := Nat.mod_lt (i - N) hp; omega)]⟩, Set.mem_univ _, ?_⟩
      refine List.ext_getElem (by simp) fun j _ _ ↦ ?_
      simp only [List.getElem_infSlice]; split_ifs with h; · rfl
      have hmul (m k : ℕ) (hk : N ≤ k) : w (k + m * p) = w k := by
        induction m with | zero => simp | succ m ih =>
          rw [Nat.succ_mul, ← Nat.add_assoc, hper _ (by omega), ih]
      have hdiv := Nat.div_add_mod (i - N) p
      rw [show i + j = (N + (i - N) % p + j) + p * ((i - N) / p) by omega,
        ← Nat.mul_comm ((i - N) / p) p, hmul _ _ (by omega)]
    rw [subwordComplexity_def]; exact ((Set.ncard_le_ncard hsub (Set.finite_univ.image _)).trans
      (Set.ncard_image_le Set.finite_univ)).trans_eq
      (by rw [Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin])
  · rintro ⟨n, hn⟩
    obtain ⟨k, _, hk⟩ :=
      exists_complexity_succ_eq_of_le (subwordComplexity_zero w) (subwordComplexity_mono w) hn
    have hfin_k := factorSetOfLength_finite w k
    obtain ⟨a, _, b, _, hab_ne, hab_eq⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to
      (by simp : hfin_k.toFinset.card <
        (Finset.univ : Finset (Fin (hfin_k.toFinset.card + 1))).card)
      (fun i _ ↦ hfin_k.mem_toFinset.2 (mem_factorSetOfLength_iff.mpr ⟨i.1, rfl⟩))
    have hmk {i j : ℕ} (hij : i < j) (heq : List.infSlice w i k = List.infSlice w j k) :
        IsEventuallyPeriodicInf w := ⟨i, j - i, by omega, fun t _ ↦ by
      have h1 := oneSided_eq_tail_of_succ_eq w hk heq (t - i)
      rw [show i + (t - i) = t by omega, show j + (t - i) = t + (j - i) by omega] at h1
      exact h1.symm⟩
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hab_ne) with h | h <;>
      [exact hmk h hab_eq; exact hmk h hab_eq.symm]

private lemma add_one_le_subwordComplexity_of_not_eventuallyPeriodic [Finite α] (w : ℕ → α)
    (hw : ¬ IsEventuallyPeriodicInf w) (n : ℕ) : n + 1 ≤ subwordComplexity w n := by
  by_contra! hlt; exact hw ((morse_hedlund_eventuallyPeriodic_iff w).mpr ⟨n, by omega⟩)

/-! #### Rauzy-graph proof that binary Sturmian words are `1`-balanced -/

private lemma list_eq_cons_mid_append {x y : Bool} {u : List Bool} {m : ℕ} (hm : 2 ≤ m)
    (hlen : u.length = m) (h0 : u[0]'(by omega) = x) (hm1 : u[m - 1]'(by omega) = y) :
    u = x :: (u.drop 1).take (m - 2) ++ [y] := by
  have hhd : u.take 1 = [x] := by cases u with | nil => simp at hlen; omega | cons c _ => simp_all
  have htl : u.drop (m - 1) = [y] := by
    rw [List.drop_eq_getElem_cons (by omega), List.drop_of_length_le (by simp [hlen]; omega), hm1]
  have hmid : u.take (m - 1) = x :: (u.drop 1).take (m - 2) := by
    conv_lhs => rw [← List.take_append_drop 1 u, List.take_append, hhd, List.length_singleton]
    rw [List.take_of_length_le (by simp; omega : ([x] : List Bool).length ≤ m - 1),
      show m - 1 - 1 = m - 2 by omega, List.singleton_append]
  rw [← hmid, ← htl, List.take_append_drop]

private lemma count_true_head_drop_one {x : List Bool} {m : ℕ} (hm : 1 ≤ m) (hx : x.length = m) :
    x.count true = (if x[0]'(by omega) = true then 1 else 0) + (x.drop 1).count true := by
  cases x with | nil => simp at hx; omega | cons c _ => cases c <;> simp [Nat.add_comm]

private lemma count_true_take_last {x : List Bool} {m : ℕ} (hm : 2 ≤ m) (hx : x.length = m) :
    x.count true = (x.take (m - 1)).count true + (if x[m - 1]'(by omega) = true then 1 else 0) := by
  have hdr : x.drop (m - 1) = [x[m - 1]'(by omega)] := by
    rw [List.drop_eq_getElem_cons (by omega : m - 1 < x.length),
      List.drop_of_length_le (by simp [hx]; omega)]
  have hsp : x.count true = (x.take (m - 1)).count true + (x.drop (m - 1)).count true := by
    conv_lhs => rw [← List.take_append_drop (m - 1) x, List.count_append]
  rw [hsp, hdr]; cases x[m - 1]'(by omega) <;> simp

private lemma exists_minimal_unbalanced_witness {w : ℕ → Bool} (hunbal : ¬ IsBalancedBinary w) :
    ∃ (m : ℕ) (s : List Bool), 2 ≤ m ∧ s.length = m - 2 ∧
      (true :: s ++ [true]) ∈ factorSetOfLength w m ∧
      (false :: s ++ [false]) ∈ factorSetOfLength w m := by
  let P : Set ℕ := {m : ℕ | ∃ u ∈ factorSetOfLength w m,
    ∃ v ∈ factorSetOfLength w m, 2 ≤ (u.count true : ℤ) - (v.count true : ℤ)}
  have hne : P.Nonempty := by
    rw [isBalancedBinary_iff_factorSetOfLength] at hunbal; push Not at hunbal
    obtain ⟨m, u, hu, v, hv, hgt⟩ := hunbal; exact ⟨m, u, hu, v, hv, by omega⟩
  set m : ℕ := sInf P; obtain ⟨u, hu, v, hv, hdiff⟩ := Nat.sInf_mem hne
  have hmin (k : ℕ) (hk : k < m) u' (hu' : u' ∈ factorSetOfLength w k)
      v' (hv' : v' ∈ factorSetOfLength w k) : (u'.count true : ℤ) - (v'.count true : ℤ) ≤ 1 := by
    by_contra hgt; exact not_lt_of_ge (Nat.sInf_le (s := P) ⟨u', hu', v', hv', by omega⟩) hk
  have hlen_u := length_eq_of_mem_factorSet hu; have hlen_v := length_eq_of_mem_factorSet hv
  have hm2 : 2 ≤ m := by have : u.count true ≤ m := List.count_le_length.trans_eq hlen_u; omega
  have hhead : u[0]'(by omega) = true ∧ v[0]'(by omega) = false := by
    have h1 := hmin (m - 1) (by omega) _ (factorSetOfLength_drop (k := 1) hu) _
      (factorSetOfLength_drop (k := 1) hv)
    have hcu := count_true_head_drop_one (by omega) hlen_u
    have hcv := count_true_head_drop_one (by omega) hlen_v
    cases hu0 : u[0]'(by omega) <;> cases hv0 : v[0]'(by omega) <;>
      simp only [hu0, hv0, Bool.false_eq_true, ↓reduceIte] at hcu hcv <;>
      first | exact ⟨rfl, rfl⟩ | omega
  have hlast : u[m - 1]'(by omega) = true ∧ v[m - 1]'(by omega) = false := by
    have h1 := hmin (m - 1) (by omega) _ (factorSetOfLength_take hu (by omega)) _
      (factorSetOfLength_take hv (by omega))
    have hcu := count_true_take_last hm2 hlen_u; have hcv := count_true_take_last hm2 hlen_v
    cases hum : u[m - 1]'(by omega) <;> cases hvm : v[m - 1]'(by omega) <;>
      simp only [hum, hvm, Bool.false_eq_true, ↓reduceIte] at hcu hcv <;>
      first | exact ⟨rfl, rfl⟩ | omega
  have hmid_eq : ∀ (j : ℕ) (_ : 1 ≤ j) (_ : j < m - 1), u[j]'(by omega) = v[j]'(by omega) := by
    by_contra hne_mid; push Not at hne_mid
    let Q : Set ℕ := {j : ℕ | 1 ≤ j ∧ j < m - 1 ∧ u.getD j false ≠ v.getD j false}
    have hgd {l : List Bool} {j : ℕ} (hj : j < l.length) : l.getD j false = l[j] := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]; rfl
    have hQ_ne : Q.Nonempty := by
      obtain ⟨j, hj1, hj2, hne⟩ := hne_mid
      exact ⟨j, hj1, hj2, by rwa [hgd (by omega), hgd (by omega)]⟩
    set k : ℕ := sInf Q; obtain ⟨hk1, hk2, hk_gd⟩ := Nat.sInf_mem hQ_ne
    have hk_neq : u[k]'(by omega) ≠ v[k]'(by omega) := by
      rwa [hgd (by omega), hgd (by omega)] at hk_gd
    have hprev (j : ℕ) (hj1 : 1 ≤ j) (hjk : j < k) : u[j]'(by omega) = v[j]'(by omega) := by
      by_contra hneq; exact not_lt_of_ge (Nat.sInf_le (s := Q) ⟨hj1, by omega, by
        rwa [hgd (by omega), hgd (by omega)]⟩) hjk
    have hmid_pref : (u.drop 1).take (k - 1) = (v.drop 1).take (k - 1) :=
      List.ext_getElem (by simp [hlen_u, hlen_v]) fun j hj1 _ ↦ by
        simp only [List.length_take, List.length_drop, hlen_u] at hj1
        simp only [List.getElem_take, List.getElem_drop]; exact hprev (1 + j) (by omega) (by omega)
    have htk_cnt {x : List Bool} (hx : x.length = m) : (x.take (k + 1)).count true =
        (if x[0]'(by omega) = true then 1 else 0) + ((x.drop 1).take (k - 1)).count true +
        (if x[k]'(by omega) = true then 1 else 0) := by
      have h1 := count_true_head_drop_one (x := x.take k) (m := k) (by omega) (by simp [hx]; omega)
      have h2 := count_true_take_last (x := x.take (k + 1)) (m := k + 1) (by omega)
        (by simp [hx]; omega)
      simp only [Nat.add_sub_cancel, List.take_take, Nat.min_eq_left (by omega : k ≤ k + 1),
        List.getElem_take, List.drop_take] at h1 h2; omega
    have hu_c := htk_cnt hlen_u; have hv_c := htk_cnt hlen_v
    rw [hhead.1, hmid_pref] at hu_c; rw [hhead.2] at hv_c
    have h1 := hmin (k + 1) (by omega) _ (factorSetOfLength_take hu (by omega)) _
      (factorSetOfLength_take hv (by omega))
    have h2 := hmin (m - (k + 1)) (by omega) _ (factorSetOfLength_drop (k := k + 1) hu) _
      (factorSetOfLength_drop (k := k + 1) hv)
    have hsu := congrArg (List.count true) (List.take_append_drop (k + 1) u)
    have hsv := congrArg (List.count true) (List.take_append_drop (k + 1) v)
    rw [List.count_append] at hsu hsv
    cases huk : u[k]'(by omega) <;> cases hvk : v[k]'(by omega) <;>
      simp only [huk, hvk, Bool.false_eq_true, ↓reduceIte, add_zero] at hu_c hv_c <;>
      first | exact hk_neq (huk.trans hvk.symm) | omega
  set s : List Bool := (u.drop 1).take (m - 2)
  have hs_v : (v.drop 1).take (m - 2) = s :=
    List.ext_getElem (by simp [s, hlen_u, hlen_v]) fun j hj1 _ ↦ by
      simp only [List.length_take, List.length_drop, hlen_v] at hj1
      simp only [s, List.getElem_take, List.getElem_drop]
      exact (hmid_eq (1 + j) (by omega) (by omega)).symm
  exact ⟨m, s, hm2, by simp [s, hlen_u]; omega,
    (list_eq_cons_mid_append hm2 hlen_u hhead.1 hlast.1) ▸ hu,
    (hs_v ▸ list_eq_cons_mid_append hm2 hlen_v hhead.2 hlast.2) ▸ hv⟩

private lemma isSturmianBinary_isRecurrent {w : ℕ → Bool} (hw : IsSturmianBinary w)
    {n : ℕ} {u : List Bool} (hu : u ∈ factorSetOfLength w n) (N : ℕ) :
    ∃ i ≥ N, List.infSlice w i n = u := by
  let wN : ℕ → Bool := fun k ↦ w (k + N)
  have hsh (k : ℕ) : List.infSlice wN k n = List.infSlice w (k + N) n :=
    List.ext_getElem (by simp) fun j _ _ ↦ by simp only [List.getElem_infSlice, wN]; congr 1; omega
  have hnot_ep : ¬ IsEventuallyPeriodicInf wN := fun ⟨M, p, hp, hper⟩ ↦ by
    obtain ⟨m, hm⟩ := (morse_hedlund_eventuallyPeriodic_iff w).mp ⟨M + N, p, hp, fun i hi ↦ by
      have h1 := hper (i - N) (by omega); dsimp [wN] at h1
      rwa [show i - N + p + N = i + p by omega, show i - N + N = i by omega] at h1⟩
    have := hw m; omega
  have hsub : factorSetOfLength wN n ⊆ factorSetOfLength w n := fun _ hv ↦ by
    obtain ⟨k, rfl⟩ := mem_factorSetOfLength_iff.mp hv
    exact mem_factorSetOfLength_iff.mpr ⟨k + N, (hsh k).symm⟩
  have heq : factorSetOfLength wN n = factorSetOfLength w n := Set.eq_of_subset_of_ncard_le hsub
    (by rw [← subwordComplexity_def, ← subwordComplexity_def, hw n]
        exact add_one_le_subwordComplexity_of_not_eventuallyPeriodic wN hnot_ep n)
    (factorSetOfLength_finite w n)
  obtain ⟨k, hk⟩ := mem_factorSetOfLength_iff.mp (heq ▸ hu : u ∈ factorSetOfLength wN n)
  exact ⟨k + N, by omega, (hsh k).symm.trans hk⟩

private lemma unique_two_fiber_of_card_succ {k : ℕ} (V E : Finset (List Bool))
    (hVk : V.card = k + 1) (hEk : E.card = k + 2) (π b₀ b₁ : List Bool → List Bool)
    (hmap : ∀ e ∈ E, π e ∈ V) (hsub : ∀ u ∈ V, E.filter (fun e ↦ π e = u) ⊆ {b₀ u, b₁ u})
    (hb : ∀ u ∈ V, b₀ u ≠ b₁ u ∧ π (b₀ u) = u ∧ π (b₁ u) = u)
    (hpos : ∀ u ∈ V, 1 ≤ (E.filter fun e ↦ π e = u).card) : ∃! u ∈ V, b₀ u ∈ E ∧ b₁ u ∈ E := by
  let ext : List Bool → Finset (List Bool) := fun u ↦ E.filter fun e ↦ π e = u
  have hle2 (u : List Bool) (hu : u ∈ V) : (ext u).card ≤ 2 :=
    (Finset.card_le_card (hsub u hu)).trans Finset.card_le_two
  have hcard_one : (V.filter fun u ↦ (ext u).card = 2).card = 1 := by
    have h1 : ∑ u ∈ V, (ext u).card = ∑ u ∈ V, (1 + if (ext u).card = 2 then 1 else 0) :=
      Finset.sum_congr rfl fun u hu ↦ by
        have hp : 1 ≤ (ext u).card := hpos u hu; have hl := hle2 u hu; split_ifs <;> omega
    rw [filter_pi_card_sum π hmap, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one,
      ← Finset.card_filter, hVk, hEk] at h1; omega
  obtain ⟨r, hr_eq⟩ := Finset.card_eq_one.1 hcard_one
  have hr_mem : r ∈ V.filter fun u ↦ (ext u).card = 2 := by rw [hr_eq]; simp
  simp only [Finset.mem_filter] at hr_mem
  have hr_spec (u : List Bool) (hu : u ∈ V) : (ext u).card = 2 ↔ b₀ u ∈ E ∧ b₁ u ∈ E := by
    obtain ⟨hne_b, hπ0, hπ1⟩ := hb u hu; refine ⟨fun hc2 ↦ ?_, fun ⟨h0, h1⟩ ↦ ?_⟩
    · have hp := Finset.eq_of_subset_of_card_le (hsub u hu) (by rw [Finset.card_pair hne_b, hc2])
      have hb0 : b₀ u ∈ ext u := by dsimp only [ext]; rw [hp]; simp
      have hb1 : b₁ u ∈ ext u := by dsimp only [ext]; rw [hp]; simp
      exact ⟨(Finset.mem_filter.1 hb0).1, (Finset.mem_filter.1 hb1).1⟩
    · have hp : {b₀ u, b₁ u} ⊆ ext u := fun e he ↦ by
        rcases Finset.mem_insert.1 he with rfl | he1
        · exact Finset.mem_filter.2 ⟨h0, hπ0⟩
        · rw [Finset.mem_singleton.1 he1]; exact Finset.mem_filter.2 ⟨h1, hπ1⟩
      exact le_antisymm (hle2 u hu)
        ((Finset.card_pair hne_b).symm.le.trans (Finset.card_le_card hp))
  exact ⟨r, ⟨hr_mem.1, (hr_spec r hr_mem.1).1 hr_mem.2⟩, fun u ⟨hu, hsp⟩ ↦ by
    have hm : u ∈ V.filter fun v ↦ (ext v).card = 2 :=
      Finset.mem_filter.2 ⟨hu, (hr_spec u hu).2 hsp⟩
    simpa [hr_eq] using hm⟩

private lemma ncard_toFinset_sturmian {w : ℕ → Bool} (hw : IsSturmianBinary w) (m : ℕ)
    (hm : (factorSetOfLength w m).Finite) : hm.toFinset.card = m + 1 := by
  rw [← Set.ncard_eq_toFinset_card _ hm, ← subwordComplexity_def, hw m]

private lemma sturmian_unique_right_special {w : ℕ → Bool} (hw : IsSturmianBinary w) (k : ℕ) :
    ∃! r ∈ factorSetOfLength w k,
      (r ++ [false]) ∈ factorSetOfLength w (k + 1) ∧
        (r ++ [true]) ∈ factorSetOfLength w (k + 1) := by
  classical
  have hk := factorSetOfLength_finite w k; have hk1 := factorSetOfLength_finite w (k + 1)
  simpa [hk.mem_toFinset, hk1.mem_toFinset] using unique_two_fiber_of_card_succ hk.toFinset
    hk1.toFinset (ncard_toFinset_sturmian hw k hk) (ncard_toFinset_sturmian hw (k + 1) hk1)
    (List.take k) (· ++ [false]) (· ++ [true])
    (fun _ he ↦ hk.mem_toFinset.mpr (factorSetOfLength_take (hk1.mem_toFinset.mp he) (by omega)))
    (fun u _ ↦ filter_take_subset_pair w k hk1.toFinset (fun _ h ↦ hk1.mem_toFinset.mp h) u)
    (fun u hu ↦ by
      have := length_eq_of_mem_factorSet (hk.mem_toFinset.mp hu)
      exact ⟨by simp, by simp [*], by simp [*]⟩)
    (fun u hu ↦ by
      obtain ⟨i, rfl⟩ := mem_factorSetOfLength_iff.mp (hk.mem_toFinset.mp hu)
      exact Finset.card_pos.2 ⟨List.infSlice w i (k + 1), Finset.mem_filter.2
        ⟨hk1.mem_toFinset.2 (mem_factorSetOfLength_iff.mpr ⟨i, rfl⟩),
          by rw [List.infSlice_take, Nat.min_eq_left (by omega)]⟩⟩)

private lemma sturmian_unique_left_special {w : ℕ → Bool} (hw : IsSturmianBinary w) (k : ℕ) :
    ∃! l ∈ factorSetOfLength w k,
      (false :: l) ∈ factorSetOfLength w (k + 1) ∧ (true :: l) ∈ factorSetOfLength w (k + 1) := by
  classical
  have hk := factorSetOfLength_finite w k; have hk1 := factorSetOfLength_finite w (k + 1)
  simpa [hk.mem_toFinset, hk1.mem_toFinset] using unique_two_fiber_of_card_succ hk.toFinset
    hk1.toFinset (ncard_toFinset_sturmian hw k hk) (ncard_toFinset_sturmian hw (k + 1) hk1)
    (List.drop 1) (false :: ·) (true :: ·)
    (fun _ he ↦ hk.mem_toFinset.mpr
      (by simpa using factorSetOfLength_drop (k := 1) (hk1.mem_toFinset.mp he)))
    (fun _ _ e he ↦ by
      simp only [Finset.mem_filter, hk1.mem_toFinset] at he
      obtain ⟨i, hi⟩ := mem_factorSetOfLength_iff.mp he.1; have hdr := he.2
      rw [← hi, List.infSlice_drop, Nat.add_sub_cancel] at hdr
      rw [← hi, infSlice_succ_left, hdr]; cases w i <;> simp)
    (fun _ _ ↦ ⟨by simp, rfl, rfl⟩)
    (fun u hu ↦ by
      obtain ⟨i, _, hi⟩ := isSturmianBinary_isRecurrent hw (hk.mem_toFinset.mp hu) 1
      exact Finset.card_pos.2 ⟨List.infSlice w (i - 1) (k + 1), Finset.mem_filter.2
        ⟨hk1.mem_toFinset.2 (mem_factorSetOfLength_iff.mpr ⟨i - 1, rfl⟩),
          by rw [List.infSlice_drop, show i - 1 + 1 = i by omega, Nat.add_sub_cancel, hi]⟩⟩)

private lemma rauzy_shift_contradiction {w : ℕ → Bool} {a b : Bool} (hab : a ≠ b) {m d q i₀ j₀ : ℕ}
    (hm : 2 ≤ m) (hd : 1 ≤ d) (hdm : d + q + 1 = m) {s : List Bool} (hs_len : s.length = m - 2)
    (hi₀_va : List.infSlice w i₀ (m - 1) = a :: s) (hi₀_b : w (i₀ + (m - 1)) = b)
    (hC1_end : List.infSlice w (i₀ + d) (m - 1) = a :: s)
    (hj₀_va : List.infSlice w j₀ (m - 1) = a :: s) (hj₀_a : w (j₀ + (m - 1)) = a)
    (hq_vb : List.infSlice w (j₀ + 1 + q) (m - 1) = b :: s) : False := by
  by_cases hq0 : q = 0
  · have h0 := infSlice_getElem_of_eq hC1_end (r := 0) (by omega)
    rw [Nat.add_zero, List.getElem_cons_zero, show d = m - 1 by omega, hi₀_b] at h0
    exact hab h0.symm
  · by_cases hd1 : d = 1
    · have h0 := infSlice_getElem_of_eq hq_vb (r := 0) (by omega)
      rw [Nat.add_zero, List.getElem_cons_zero, show j₀ + 1 + q = j₀ + (m - 1) by omega,
        hj₀_a] at h0; exact hab h0
    · have hX_va (i : ℕ) (hi : i < m - 1) : w (j₀ + i) = w (i₀ + i) :=
        (infSlice_getElem_of_eq hj₀_va hi).trans (infSlice_getElem_of_eq hi₀_va hi).symm
      have hR1 (i : ℕ) (hi : i < q) : w (j₀ + i) = w (j₀ + (i + d)) := by
        have h1 := (infSlice_getElem_of_eq hi₀_va (r := i) (by omega)).trans
          (infSlice_getElem_of_eq hC1_end (r := i) (by omega)).symm
        rw [show i₀ + d + i = i₀ + (i + d) by omega] at h1
        rw [hX_va i (by omega), h1, ← hX_va (i + d) (by omega)]
      have hXq : w (j₀ + q) = b := by
        have h1 := (infSlice_getElem_of_eq hi₀_va (r := q) (by omega)).trans
          (infSlice_getElem_of_eq hC1_end (r := q) (by omega)).symm
        rw [show i₀ + d + q = i₀ + (m - 1) by omega, hi₀_b] at h1
        exact (hX_va q (by omega)).trans h1
      have hXq1 : w (j₀ + (q + 1)) = b := by
        have h0 := infSlice_getElem_of_eq hq_vb (r := 0) (by omega)
        simp only [Nat.add_zero, List.getElem_cons_zero] at h0
        rwa [show j₀ + 1 + q = j₀ + (q + 1) by omega] at h0
      have hR2 (j : ℕ) (hj1 : 1 ≤ j) (hj2 : j ≤ d - 1) : w (j₀ + j) = w (j₀ + (j + q + 1)) := by
        have hcons : (a :: s)[j]'(by simp [hs_len]; omega) =
            (b :: s)[j]'(by simp [hs_len]; omega) := by
          cases j with | zero => omega | succ _ => simp
        rw [infSlice_getElem_of_eq hj₀_va (by omega), hcons,
          ← infSlice_getElem_of_eq hq_vb (by omega)]
        congr 1; omega
      let σ : Fin m ≃ Fin m :=
        { toFun := fun i ↦ ⟨(i.1 + d) % m, Nat.mod_lt _ (by omega)⟩
          invFun := fun i ↦ ⟨(i.1 + (q + 1)) % m, Nat.mod_lt _ (by omega)⟩
          left_inv := fun i ↦ Fin.ext <| by dsimp; rw [Nat.mod_add_mod,
            show i.1 + d + (q + 1) = i.1 + m by omega, Nat.add_mod_right, Nat.mod_eq_of_lt i.2]
          right_inv := fun i ↦ Fin.ext <| by dsimp; rw [Nat.mod_add_mod,
            show i.1 + (q + 1) + d = i.1 + m by omega, Nat.add_mod_right, Nat.mod_eq_of_lt i.2] }
      let f : Fin m → ℤ := fun i ↦ if w (j₀ + i.1) = a then 1 else 0
      let iq : Fin m := ⟨q, by omega⟩; let iq1 : Fin m := ⟨q + 1, by omega⟩
      have hiq_ne : iq ≠ iq1 := fun h ↦ by
        have := congrArg Fin.val h; dsimp [iq, iq1] at this; omega
      have hdiff (i : Fin m) : f (σ i) - f i = if i = iq ∨ i = iq1 then 1 else 0 := by
        by_cases h1 : i = iq
        · subst h1; have h1' : w (j₀ + (iq.1 + d) % m) = a := by
            dsimp [iq]; rw [show q + d = m - 1 by omega, Nat.mod_eq_of_lt (by omega)]; exact hj₀_a
          simp [f, σ, iq, h1', hXq, hab.symm]
        · by_cases h2 : i = iq1
          · subst h2; have h1' : w (j₀ + (iq1.1 + d) % m) = a := by
              dsimp [iq1]; rw [show q + 1 + d = m by omega, Nat.mod_self]
              simpa using infSlice_getElem_of_eq hj₀_va (r := 0) (by omega)
            simp [f, σ, iq1, h1', hXq1, hab.symm]
          · have hv1 : i.1 ≠ q := fun h ↦ h1 (Fin.ext h)
            have hv2 : i.1 ≠ q + 1 := fun h ↦ h2 (Fin.ext h)
            have hXeq : w (j₀ + (i.1 + d) % m) = w (j₀ + i.1) := by
              by_cases hlt : i.1 < q
              · rw [Nat.mod_eq_of_lt (by omega)]; exact (hR1 i.1 hlt).symm
              · rw [show i.1 + d = (i.1 - (q + 1)) + m by omega, Nat.add_mod_right,
                  Nat.mod_eq_of_lt (by omega)]
                simpa [show i.1 - (q + 1) + q + 1 = i.1 by omega] using
                  hR2 (i.1 - (q + 1)) (by omega) (by omega)
            simp [f, σ, h1, h2, hXeq]
      have hsum0 : ∑ i : Fin m, (f (σ i) - f i) = 0 := by
        rw [Finset.sum_sub_distrib, Fintype.sum_equiv σ (fun i ↦ f (σ i)) f (fun _ ↦ rfl), sub_self]
      have hsum2 : ∑ i : Fin m, (f (σ i) - f i) = 2 := by
        simp_rw [hdiff, Finset.sum_boole]
        have hf_eq : Finset.univ.filter (fun i : Fin m ↦ i = iq ∨ i = iq1) = {iq, iq1} := by
          ext x; simp
        rw [hf_eq, Finset.card_pair hiq_ne]; norm_num
      omega

private lemma bool_pair_of_ne {a b x y : Bool} (hab : a ≠ b) (hxy : x ≠ y)
    (hrange : ∀ c : Bool, c = a ∨ c = b) {P : Bool → Prop} (hx : P x) (hy : P y) : P a ∧ P b := by
  rcases hrange x with rfl | rfl <;> rcases hrange y with rfl | rfl <;>
    first | exact absurd rfl hxy | exact ⟨hx, hy⟩ | exact ⟨hy, hx⟩

private lemma rauzy_walk_step {w : ℕ → Bool} (hw : IsSturmianBinary w) {a b : Bool} (hab : a ≠ b)
    {m : ℕ} (hm : 2 ≤ m) {s : List Bool} (hs_len : s.length = m - 2)
    (hea : (a :: s ++ [a]) ∈ factorSetOfLength w m)
    (heb : (b :: s ++ [b]) ∈ factorSetOfLength w m)
    (hr_va : ((a :: s) ++ [a]) ∈ factorSetOfLength w m ∧
      ((a :: s) ++ [b]) ∈ factorSetOfLength w m) : False := by
  classical
  have hrange : ∀ c : Bool, c = a ∨ c = b := fun c ↦ by
    cases a <;> cases b <;> first | exact absurd rfl hab | cases c <;> simp
  set va := a :: s; set vb := b :: s; set wa := s ++ [a]; set wb := s ++ [b]
  have hne_m : m - 1 + 1 = m := by omega
  have htake_eq (x y : Bool) : ((x :: s) ++ [y]).take (m - 1) = x :: s := by
    rw [List.take_append_of_le_length (by simp [hs_len]; omega),
      List.take_of_length_le (by simp [hs_len]; omega)]
  have hva_mem : va ∈ factorSetOfLength w (m - 1) := by
    have h := factorSetOfLength_take hea (k := m - 1) (by omega); rwa [htake_eq] at h
  have hwb_mem : wb ∈ factorSetOfLength w (m - 1) := by
    simpa [vb, wb] using factorSetOfLength_drop (k := 1) heb
  have heab : (a :: s ++ [b]) ∈ factorSetOfLength w m := by simpa [va] using hr_va.2
  have hpair_sw {P : Bool → Prop} (h : P a ∧ P b) : P false ∧ P true := by
    cases a <;> cases b <;> first | exact absurd rfl hab | exact h | exact h.symm
  have hr_is_va : ∀ u ∈ factorSetOfLength w (m - 1),
      (u ++ [a]) ∈ factorSetOfLength w m ∧ (u ++ [b]) ∈ factorSetOfLength w m → u = va := by
    obtain ⟨r, _, hr3⟩ := sturmian_unique_right_special hw (m - 1)
    have hr_eq : va = r := hr3 va ⟨hva_mem, by
      rw [hne_m]; exact hpair_sw (P := fun c ↦ (va ++ [c]) ∈ factorSetOfLength w m) ⟨hea, heab⟩⟩
    exact fun u hu hsp ↦ (hr3 u ⟨hu, by
      rw [hne_m]; exact hpair_sw (P := fun c ↦ (u ++ [c]) ∈ factorSetOfLength w m) hsp⟩).trans
      hr_eq.symm
  have hl_is_wb : ∀ u ∈ factorSetOfLength w (m - 1),
      (a :: u) ∈ factorSetOfLength w m ∧ (b :: u) ∈ factorSetOfLength w m → u = wb := by
    obtain ⟨l, _, hl3⟩ := sturmian_unique_left_special hw (m - 1)
    have hl_eq : wb = l := hl3 wb ⟨hwb_mem, by
      rw [hne_m]; exact hpair_sw (P := fun c ↦ (c :: wb) ∈ factorSetOfLength w m) ⟨heab, heb⟩⟩
    exact fun u hu hsp ↦ (hl3 u ⟨hu, by
      rw [hne_m]; exact hpair_sw (P := fun c ↦ (c :: u) ∈ factorSetOfLength w m) hsp⟩).trans
      hl_eq.symm
  have hstep_right {i j : ℕ} (heq : List.infSlice w i (m - 1) = List.infSlice w j (m - 1))
      (hne : List.infSlice w j (m - 1) ≠ va) :
      List.infSlice w (i + 1) (m - 1) = List.infSlice w (j + 1) (m - 1) := by
    have hlet : w (i + (m - 1)) = w (j + (m - 1)) := by
      by_contra hdiff
      refine hne (hr_is_va _ (mem_factorSetOfLength_iff.mpr ⟨j, rfl⟩) (bool_pair_of_ne hab hdiff
        hrange (P := fun c ↦ (List.infSlice w j (m - 1) ++ [c]) ∈ factorSetOfLength w m)
        (mem_factorSetOfLength_iff.mpr ⟨i, by conv_lhs => rw [← hne_m]
                                              rw [infSlice_succ_right, heq]⟩)
        (mem_factorSetOfLength_iff.mpr ⟨j, by conv_lhs => rw [← hne_m]
                                              rw [infSlice_succ_right]⟩)))
    have hdr := congrArg (List.drop 1) ((infSlice_succ_right w i (m - 1)).trans
      (by rw [heq, hlet, ← infSlice_succ_right]))
    rwa [List.infSlice_drop, List.infSlice_drop, Nat.add_sub_cancel] at hdr
  have hstep_left {i j : ℕ} (heq : List.infSlice w (i + 1) (m - 1) =
        List.infSlice w (j + 1) (m - 1)) (hne : List.infSlice w (j + 1) (m - 1) ≠ wb) :
      List.infSlice w i (m - 1) = List.infSlice w j (m - 1) := by
    have hlet : w i = w j := by
      by_contra hdiff
      refine hne (hl_is_wb _ (mem_factorSetOfLength_iff.mpr ⟨j + 1, rfl⟩) (bool_pair_of_ne hab
        hdiff hrange (P := fun c ↦ (c :: List.infSlice w (j + 1) (m - 1)) ∈ factorSetOfLength w m)
        (mem_factorSetOfLength_iff.mpr ⟨i, by conv_lhs => rw [← hne_m]
                                              rw [infSlice_succ_left, heq]⟩)
        (mem_factorSetOfLength_iff.mpr ⟨j, by conv_lhs => rw [← hne_m]
                                              rw [infSlice_succ_left]⟩)))
    have htk := congrArg (List.take (m - 1)) ((infSlice_succ_left w i (m - 1)).trans
      (by rw [heq, hlet, ← infSlice_succ_left]))
    rwa [List.infSlice_take, List.infSlice_take, Nat.min_eq_left (by omega)] at htk
  have hwalk {x y t : ℕ} (heq : List.infSlice w x (m - 1) = List.infSlice w y (m - 1))
      (hne : ∀ k < t, List.infSlice w (y + k) (m - 1) ≠ va) :
      List.infSlice w (x + t) (m - 1) = List.infSlice w (y + t) (m - 1) := by
    induction t with | zero => simpa using heq | succ t ih =>
      simpa only [Nat.add_assoc] using hstep_right
        (ih fun k hk ↦ hne k (Nat.lt_succ_of_lt hk)) (hne t (Nat.lt_succ_self t))
  have hlast_of_eq {k : ℕ} {x y : Bool} (hk : List.infSlice w k m = x :: s ++ [y]) :
      List.infSlice w k (m - 1) = x :: s ∧ List.infSlice w (k + 1) (m - 1) = s ++ [y] ∧
      w (k + (m - 1)) = y :=
    ⟨by have := congrArg (List.take (m - 1)) hk
        rwa [List.infSlice_take, Nat.min_eq_left (by omega), htake_eq] at this,
     by have := congrArg (List.drop 1) hk; rw [List.infSlice_drop] at this; simpa using this,
     by have := infSlice_getElem_of_eq hk (r := m - 1) (by omega)
        simpa [show m - 1 = s.length + 1 by omega] using this⟩
  obtain ⟨i₀, hi₀⟩ := mem_factorSetOfLength_iff.mp heab
  obtain ⟨hi₀_va, hi₀_wb, hi₀_b⟩ := hlast_of_eq hi₀
  obtain ⟨j₀, hj₀⟩ := mem_factorSetOfLength_iff.mp hea
  obtain ⟨hj₀_va, hj₀_wa, hj₀_a⟩ := hlast_of_eq hj₀
  have hp_ne : {k : ℕ | List.infSlice w (i₀ + 1 + k) (m - 1) = va}.Nonempty := by
    obtain ⟨j, _, hj⟩ := isSturmianBinary_isRecurrent hw hva_mem (i₀ + 1)
    exact ⟨j - (i₀ + 1), by simpa [show i₀ + 1 + (j - (i₀ + 1)) = j by omega] using hj⟩
  set p : ℕ := sInf {k : ℕ | List.infSlice w (i₀ + 1 + k) (m - 1) = va}
  have hp_va : List.infSlice w (i₀ + 1 + p) (m - 1) = va := Nat.sInf_mem hp_ne
  have hp_min (k : ℕ) (hk : k < p) : List.infSlice w (i₀ + 1 + k) (m - 1) ≠ va :=
    fun h ↦ not_lt_of_ge (Nat.sInf_le h) hk
  have hC1_nodup (k₁ k₂ : ℕ) (h12 : k₁ < k₂) (h2p : k₂ ≤ p) :
      List.infSlice w (i₀ + 1 + k₁) (m - 1) ≠ List.infSlice w (i₀ + 1 + k₂) (m - 1) := fun heq ↦
    hp_min (k₁ + (p - k₂)) (by omega) <| by
      have hne : ∀ k < p - k₂, List.infSlice w (i₀ + 1 + k₂ + k) (m - 1) ≠ va := fun k hk ↦ by
        rw [Nat.add_assoc]; exact hp_min (k₂ + k) (by omega)
      have hbad := hwalk heq hne
      rw [Nat.add_assoc (i₀ + 1), Nat.add_assoc (i₀ + 1), show k₂ + (p - k₂) = p by omega,
        hp_va] at hbad; exact hbad
  have hwa_ne_wb : wa ≠ wb := fun h ↦ hab (by simpa [wa, wb] using h)
  have hwa_not_C1 (k : ℕ) (hk : k ≤ p) : List.infSlice w (i₀ + 1 + k) (m - 1) ≠ wa := fun hwa_k ↦ by
    rcases Nat.eq_zero_or_pos k with rfl | hk_pos
    · rw [Nat.add_zero, hi₀_wb] at hwa_k; exact hwa_ne_wb hwa_k.symm
    · have h1 := hstep_left (i := i₀ + k) (j := j₀) (by rw [show i₀ + k + 1 = i₀ + 1 + k by omega,
        hwa_k, hj₀_wa]) (by rw [hj₀_wa]; exact hwa_ne_wb)
      rw [hj₀_va, show i₀ + k = i₀ + 1 + (k - 1) by omega] at h1; exact hp_min (k - 1) (by omega) h1
  let S_hit : Set ℕ :=
    {r : ℕ | ∃ k ≤ p, List.infSlice w (j₀ + 1 + r) (m - 1) = List.infSlice w (i₀ + 1 + k) (m - 1)}
  have hhit_ne : S_hit.Nonempty := by
    obtain ⟨j, _, hj⟩ := isSturmianBinary_isRecurrent hw hwb_mem (j₀ + 1)
    exact ⟨j - (j₀ + 1), 0, Nat.zero_le p, by
      rw [show j₀ + 1 + (j - (j₀ + 1)) = j by omega, Nat.add_zero, hi₀_wb, hj]⟩
  let r : ℕ := sInf S_hit; obtain ⟨k_hit, hk_hit_le, hhit_eq⟩ := Nat.sInf_mem hhit_ne
  change List.infSlice w (j₀ + 1 + r) (m - 1) = List.infSlice w (i₀ + 1 + k_hit) (m - 1) at hhit_eq
  have hr_min (t : ℕ) (ht : t < r) (k : ℕ) (hk : k ≤ p) :
      List.infSlice w (j₀ + 1 + t) (m - 1) ≠ List.infSlice w (i₀ + 1 + k) (m - 1) :=
    fun h ↦ not_lt_of_ge (Nat.sInf_le (s := S_hit) ⟨k, hk, h⟩) ht
  have hr_pos : 1 ≤ r := by
    by_contra h0; have hr0 : r = 0 := by omega
    rw [hr0, Nat.add_zero, hj₀_wa] at hhit_eq; exact hwa_not_C1 k_hit hk_hit_le hhit_eq.symm
  have hk_hit_zero : k_hit = 0 := by
    by_contra hk_pos
    have h1 := hstep_left (i := j₀ + r) (j := i₀ + k_hit)
      (by rwa [show j₀ + r + 1 = j₀ + 1 + r by omega,
        show i₀ + k_hit + 1 = i₀ + 1 + k_hit by omega])
      (by rw [show i₀ + k_hit + 1 = i₀ + 1 + k_hit by omega]
          exact fun h ↦ hC1_nodup 0 k_hit (by omega) hk_hit_le (by simpa [hi₀_wb] using h.symm))
    have hbad := hr_min (r - 1) (by omega) (k_hit - 1) (by omega)
    rw [show j₀ + 1 + (r - 1) = j₀ + r by omega,
      show i₀ + 1 + (k_hit - 1) = i₀ + k_hit by omega] at hbad; exact hbad h1
  subst hk_hit_zero; rw [Nat.add_zero, hi₀_wb] at hhit_eq
  set q : ℕ := r - 1; have hq_succ : q + 1 = r := by omega
  have hq_vb : List.infSlice w (j₀ + 1 + q) (m - 1) = vb := by
    have htk := congrArg (List.take (m - 1)) (infSlice_succ_left w (j₀ + 1 + q) (m - 1))
    rw [hne_m, List.infSlice_take, Nat.min_eq_left (by omega),
      show j₀ + 1 + q + 1 = j₀ + 1 + r by omega, hhit_eq] at htk
    rcases hrange (w (j₀ + 1 + q)) with ha_q | hb_q
    · rw [ha_q, show a :: wb = (a :: s) ++ [b] from rfl, htake_eq] at htk
      exact absurd (htk.trans hp_va.symm) (hr_min q (by omega) p le_rfl)
    · rwa [hb_q, show b :: wb = (b :: s) ++ [b] from rfl, htake_eq] at htk
  have hQ_nodup (t₁ t₂ : ℕ) (h12 : t₁ < t₂) (h2q : t₂ ≤ q) :
      List.infSlice w (j₀ + 1 + t₁) (m - 1) ≠ List.infSlice w (j₀ + 1 + t₂) (m - 1) := fun heq ↦
    hr_min (t₁ + (r - t₂)) (by omega) 0 (Nat.zero_le p) <| by
      have hne : ∀ k < r - t₂, List.infSlice w (j₀ + 1 + t₂ + k) (m - 1) ≠ va := fun k hk ↦ by
        rw [Nat.add_assoc, ← hp_va]; exact hr_min (t₂ + k) (by omega) p le_rfl
      have hbad := hwalk heq hne
      rw [Nat.add_assoc (j₀ + 1), Nat.add_assoc (j₀ + 1), show t₂ + (r - t₂) = r by omega,
        hhit_eq, ← hi₀_wb, show i₀ + 1 = i₀ + 1 + 0 from rfl] at hbad; exact hbad
  have hcard_img {base N : ℕ} (hnodup : ∀ k₁ k₂ : ℕ, k₁ < k₂ → k₂ ≤ N →
      List.infSlice w (base + k₁) (m - 1) ≠ List.infSlice w (base + k₂) (m - 1)) :
      ((Finset.range (N + 1)).image fun k ↦ List.infSlice w (base + k) (m - 1)).card = N + 1 :=
    (Finset.card_image_of_injOn fun k₁ hk₁ k₂ hk₂ heq ↦ by
      rw [Finset.mem_coe, Finset.mem_range] at hk₁ hk₂; by_contra hne
      rcases lt_or_gt_of_ne hne with h | h
      · exact hnodup k₁ k₂ h (by omega) heq
      · exact hnodup k₂ k₁ h (by omega) heq.symm).trans (Finset.card_range _)
  let S_C1 := (Finset.range (p + 1)).image fun k ↦ List.infSlice w (i₀ + 1 + k) (m - 1)
  let S_Q := (Finset.range (q + 1)).image fun t ↦ List.infSlice w (j₀ + 1 + t) (m - 1)
  let U := S_C1 ∪ S_Q
  have mem_C1 {k : ℕ} (hk : k ≤ p) : List.infSlice w (i₀ + 1 + k) (m - 1) ∈ U :=
    Finset.mem_union_left _ (Finset.mem_image.2 ⟨k, Finset.mem_range.2 (by omega), rfl⟩)
  have mem_Q {t : ℕ} (ht : t ≤ q) : List.infSlice w (j₀ + 1 + t) (m - 1) ∈ U :=
    Finset.mem_union_right _ (Finset.mem_image.2 ⟨t, Finset.mem_range.2 (by omega), rfl⟩)
  have hdisj : Disjoint S_C1 S_Q := Finset.disjoint_left.2 fun _ hx1 hx2 ↦ by
    simp only [S_C1, S_Q, Finset.mem_image, Finset.mem_range] at hx1 hx2
    obtain ⟨k, _, rfl⟩ := hx1; obtain ⟨t, _, heq⟩ := hx2; exact hr_min t (by omega) k (by omega) heq
  have hclosed (i : ℕ) (hi : List.infSlice w i (m - 1) ∈ U) :
      List.infSlice w (i + 1) (m - 1) ∈ U := by
    by_cases hva_i : List.infSlice w i (m - 1) = va
    · have hdr := congrArg (List.drop 1) (infSlice_succ_right w i (m - 1))
      rw [List.infSlice_drop, Nat.add_sub_cancel, hva_i] at hdr
      rcases hrange (w (i + (m - 1))) with hc | hc <;> rw [hc] at hdr
      · have h0 := mem_Q (Nat.zero_le q)
        rw [Nat.add_zero, hj₀_wa, show s ++ [a] = (va ++ [a]).drop 1 from rfl, ← hdr] at h0
        exact h0
      · have h0 := mem_C1 (Nat.zero_le p)
        rw [Nat.add_zero, hi₀_wb, show s ++ [b] = (va ++ [b]).drop 1 from rfl, ← hdr] at h0
        exact h0
    · rcases Finset.mem_union.1 hi with h1 | h2
      · obtain ⟨k, hk, heq⟩ := Finset.mem_image.1 h1; rw [Finset.mem_range] at hk
        have hlt : k < p := lt_of_le_of_ne (by omega) fun h ↦ hva_i (heq.symm.trans (h ▸ hp_va))
        have hnx := hstep_right heq.symm (heq.symm ▸ hva_i); rw [Nat.add_assoc] at hnx
        exact hnx ▸ mem_C1 (by omega : k + 1 ≤ p)
      · obtain ⟨t, ht, heq⟩ := Finset.mem_image.1 h2; rw [Finset.mem_range] at ht
        have hnx := hstep_right heq.symm (heq.symm ▸ hva_i)
        by_cases htq : t < q
        · rw [Nat.add_assoc] at hnx; exact hnx ▸ mem_Q (by omega : t + 1 ≤ q)
        · have hhit_sb : List.infSlice w (j₀ + 1 + r) (m - 1) = s ++ [b] := hhit_eq
          have h0 := mem_C1 (Nat.zero_le p)
          rw [Nat.add_zero, hi₀_wb, ← hhit_sb, show r = t + 1 by omega] at h0
          rw [Nat.add_assoc] at hnx; exact hnx ▸ h0
  have hfin_m1 := factorSetOfLength_finite w (m - 1)
  have htot_eq : hfin_m1.toFinset = U := Finset.Subset.antisymm (fun u hu ↦ by
    obtain ⟨j, _, hj⟩ := isSturmianBinary_isRecurrent hw (hfin_m1.mem_toFinset.1 hu) (i₀ + 1)
    have hreach (t : ℕ) : List.infSlice w (i₀ + 1 + t) (m - 1) ∈ U := by
      induction t with | zero => exact mem_C1 (Nat.zero_le p) | succ t ih => exact hclosed _ ih
    simpa [show i₀ + 1 + (j - (i₀ + 1)) = j by omega, hj] using hreach (j - (i₀ + 1)))
    (fun u hu ↦ hfin_m1.mem_toFinset.2 <| by
      rcases Finset.mem_union.1 hu with h | h <;> obtain ⟨k, _, rfl⟩ := Finset.mem_image.1 h <;>
        exact mem_factorSetOfLength_iff.mpr ⟨_, rfl⟩)
  have htot_card : (p + 1) + (q + 1) = m := by
    have hc := congrArg Finset.card htot_eq
    rw [Finset.card_union_of_disjoint hdisj, hcard_img hC1_nodup, hcard_img hQ_nodup,
      ncard_toFinset_sturmian hw (m - 1) hfin_m1] at hc; omega
  exact rauzy_shift_contradiction hab hm (d := p + 1) (q := q) (by omega) (by omega) hs_len
    hi₀_va hi₀_b (by rwa [show i₀ + (p + 1) = i₀ + 1 + p by omega]) hj₀_va hj₀_a hq_vb

private lemma isSturmianBinary_isBalancedBinary {w : ℕ → Bool} (hw : IsSturmianBinary w) :
    IsBalancedBinary w := by
  by_contra hunbal
  obtain ⟨m, s, hm2, hs_len, hea, heb⟩ := exists_minimal_unbalanced_witness hunbal
  have hs_mem : s ∈ factorSetOfLength w (m - 2) := by
    have h1 : (s ++ [true]) ∈ factorSetOfLength w (m - 1) := by
      simpa using factorSetOfLength_drop (k := 1) hea
    have h2 := factorSetOfLength_take h1 (k := m - 2) (by omega)
    rwa [List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)] at h2
  obtain ⟨r, ⟨hr_mem, hrf, hrt⟩, _⟩ := sturmian_unique_right_special hw (m - 1)
  have hne_m : m - 1 + 1 = m := by omega
  rw [hne_m] at hrf hrt
  have hr_len := length_eq_of_mem_factorSet hr_mem
  have hr_drop_rs : r.drop 1 = s := by
    obtain ⟨r0, _, hr0_uniq⟩ := sturmian_unique_right_special hw (m - 2)
    have hm21 : m - 2 + 1 = m - 1 := by omega
    have hrd {c : Bool} (hrc : (r ++ [c]) ∈ factorSetOfLength w m) :
        (r.drop 1 ++ [c]) ∈ factorSetOfLength w (m - 1) := by
      have h1 := factorSetOfLength_drop (k := 1) hrc
      rwa [List.drop_append_of_le_length (by omega)] at h1
    exact (hr0_uniq (r.drop 1) ⟨factorSetOfLength_drop (k := 1) hr_mem,
      by simpa [hm21] using hrd hrf, by simpa [hm21] using hrd hrt⟩).trans
      (hr0_uniq s ⟨hs_mem, by simpa [← hm21] using factorSetOfLength_drop (k := 1) heb,
        by simpa [← hm21] using factorSetOfLength_drop (k := 1) hea⟩).symm
  have hr_eq : r = true :: s ∨ r = false :: s := by
    obtain ⟨i, hi⟩ := mem_factorSetOfLength_iff.mp hr_mem
    have hsp := infSlice_succ_left w i (m - 2); rw [show m - 2 + 1 = m - 1 by omega, hi] at hsp
    have hdr : r.drop 1 = List.infSlice w (i + 1) (m - 2) := by
      have := congrArg (List.drop 1) hsp; simpa using this
    rw [← hdr, hr_drop_rs] at hsp; cases hwi : w i <;> [right; left] <;> rwa [hwi] at hsp
  rcases hr_eq with rfl | rfl
  · exact rauzy_walk_step hw (by decide : true ≠ false) hm2 hs_len hea heb ⟨hrt, hrf⟩
  · exact rauzy_walk_step hw (by decide : false ≠ true) hm2 hs_len heb hea ⟨hrf, hrt⟩

/-- **Morse–Hedlund Characterization of Binary Sturmian Words**: `w : ℕ → Bool` is Sturmian
(`subwordComplexity w n = n + 1` for all `n`) iff it is `1`-balanced and not eventually periodic. -/
theorem isSturmianBinary_iff_isBalancedBinary_and_not_eventuallyPeriodic {w : ℕ → Bool} :
    IsSturmianBinary w ↔ IsBalancedBinary w ∧ ¬ IsEventuallyPeriodicInf w := by
  constructor
  · intro hw; refine ⟨isSturmianBinary_isBalancedBinary hw, fun hep ↦ ?_⟩
    obtain ⟨n, hn⟩ := (morse_hedlund_eventuallyPeriodic_iff w).mp hep; have := hw n; omega
  · rintro ⟨hbal, hnot_ep⟩ n
    exact le_antisymm (balancedBinaryWord_subwordComplexity_leNPlus1 hbal n)
      (add_one_le_subwordComplexity_of_not_eventuallyPeriodic w hnot_ep n)

/-! ### 4. Concrete Sturmian Witness: the Infinite Fibonacci Word -/

private lemma fib_sub_goldenRatio_mul_fib (j : ℕ) :
    (Nat.fib j : ℝ) - (1 - 1 / Real.goldenRatio) * (Nat.fib (j + 2) : ℝ) =
      -Real.goldenConj ^ (j + 2) := by
  have hα_eq : 1 - 1 / Real.goldenRatio = (-Real.goldenConj) ^ 2 := by
    rw [one_div, Real.inv_goldenRatio]
    linarith [Real.goldenConj_sq, show (-Real.goldenConj) ^ 2 = Real.goldenConj ^ 2 by ring]
  induction j using Nat.strong_induction_on with | ind j ih => match j with
    | 0 => rw [hα_eq]; simp
    | 1 => rw [hα_eq]; norm_num [Nat.fib_add_two]; nlinarith [Real.goldenConj_sq]
    | j + 2 =>
      have h1 := ih j (by omega); have h2 := ih (j + 1) (by omega)
      have hf1 : (Nat.fib (j + 2) : ℝ) = Nat.fib j + Nat.fib (j + 1) := by
        exact_mod_cast Nat.fib_add_two (n := j)
      have hf2 : (Nat.fib (j + 4) : ℝ) = Nat.fib (j + 2) + Nat.fib (j + 3) := by
        exact_mod_cast Nat.fib_add_two (n := j + 2)
      have hsq : Real.goldenConj ^ (j + 4) =
          Real.goldenConj ^ (j + 2) + Real.goldenConj ^ (j + 3) := by
        rw [show j + 4 = (j + 2) + 2 by omega, pow_add, Real.goldenConj_sq]; ring
      rw [show j + 2 + 2 = j + 4 from rfl, hf1, hf2, mul_add]; linarith

private lemma infSlice_fibonacciWord_eq_take_iter (N : ℕ) :
    List.infSlice List.fibonacciWord 0 N = (List.fibonacciWordIter N).take N := by
  have hle : N ≤ Nat.fib (N + 2) := by
    induction N with | zero => simp [Nat.fib_add_two] | succ n ih => cases n with
      | zero => simp [Nat.fib_add_two] | succ m =>
        have hf := Nat.fib_add_two (n := m + 2)
        change m + 2 ≤ Nat.fib (m + 2 + 2)
        have : 0 < Nat.fib (m + 2) := Nat.fib_pos.2 (by omega)
        change Nat.fib (m + 2 + 2) = Nat.fib (m + 2) + Nat.fib (m + 1 + 2) at hf; omega
  refine List.ext_getElem (by
    rw [List.length_infSlice, List.length_take, List.length_fibonacciWordIter, Nat.min_eq_left hle])
    fun k hk₁ _ ↦ ?_
  rw [List.getElem_infSlice, Nat.zero_add, List.getElem_take]
  exact List.fibonacciWord_eq_getElem
    (by rw [List.length_fibonacciWordIter]; simp only [List.length_infSlice] at hk₁; omega)

private lemma fibonacciWord_prefix_count_eq_floor (N : ℕ) :
    ((List.infSlice List.fibonacciWord 0 N).count true : ℤ) =
      ⌊((N + 1 : ℕ) : ℝ) * (1 - 1 / Real.goldenRatio)⌋ := by
  set α : ℝ := 1 - 1 / Real.goldenRatio; set r : ℝ := -Real.goldenConj with hr_def
  have hr_pos : 0 < r := by linarith [Real.goldenConj_neg]
  have hr_sq : r ^ 2 = 1 - r := by
    rw [hr_def]
    linarith [Real.goldenConj_sq, show (-Real.goldenConj) ^ 2 = Real.goldenConj ^ 2 by ring]
  have hα_eq : α = r ^ 2 := by dsimp only [α]; rw [one_div, Real.inv_goldenRatio, ← hr_def, hr_sq]
  have hr_dec (a : ℕ) : r ^ (a + 2) ≤ r ^ a := by rw [pow_add]; nlinarith [pow_nonneg hr_pos.le a]
  have hind : ∀ (n m : ℕ), m ≤ Nat.fib (n + 2) →
      (if Even n then r ^ (n + 2) else r ^ (n + 3)) ≤
        ((m + 1 : ℕ) : ℝ) * α - (((List.fibonacciWordIter n).take m).count true : ℝ) ∧
      ((m + 1 : ℕ) : ℝ) * α - (((List.fibonacciWordIter n).take m).count true : ℝ) ≤
        (if Even n then 1 - r ^ (n + 3) else 1 - r ^ (n + 2)) := fun n ↦ by
    induction n using Nat.strong_induction_on with | ind n ih => intro m hm; match n with
      | 0 =>
        have hm1 : m ≤ 1 := hm.trans_eq (by decide)
        have h2r2 : 2 * r ^ 2 = 1 - r ^ 3 := by nlinarith
        have hev : Even 0 := ⟨0, rfl⟩
        have hc0 : ([false].take 0).count true = 0 := rfl
        have hc1 : ([false].take 1).count true = 0 := rfl
        rw [show List.fibonacciWordIter 0 = [false] from rfl, hα_eq]
        rcases (by omega : m = 0 ∨ m = 1) with rfl | rfl
        · simp only [hev, ↓reduceIte, hc0]; push_cast; exact ⟨by nlinarith, by nlinarith⟩
        · simp only [hev, ↓reduceIte, hc1]; push_cast; exact ⟨by nlinarith, by nlinarith⟩
      | 1 =>
        have hm2 : m ≤ 2 := hm.trans_eq (by decide); have hne1 : ¬ Even 1 := Nat.not_even_one
        have h23 : 2 * r ^ 2 = 1 - r ^ 3 ∧ 3 * r ^ 2 - 1 = r ^ 4 := ⟨by nlinarith, by nlinarith⟩
        have hc0 : ([false, true].take 0).count true = 0 := rfl
        have hc1 : ([false, true].take 1).count true = 0 := rfl
        have hc2 : ([false, true].take 2).count true = 1 := rfl
        rw [show List.fibonacciWordIter 1 = [false, true] from rfl, hα_eq]
        rcases (by omega : m = 0 ∨ m = 1 ∨ m = 2) with rfl | rfl | rfl
        · simp only [hne1, ↓reduceIte, hc0]; push_cast; exact ⟨by nlinarith, by nlinarith⟩
        · simp only [hne1, ↓reduceIte, hc1]; push_cast; exact ⟨by nlinarith, by nlinarith⟩
        · simp only [hne1, ↓reduceIte, hc2]; push_cast; exact ⟨by nlinarith, by nlinarith⟩
      | k + 2 =>
        rw [List.fibonacciWordIter_add_two]
        have hev_iff : Even (k + 2) ↔ Even k := by simp [Nat.even_add]
        have hodd_iff : Even (k + 1) ↔ ¬ Even k := by simp [Nat.even_add]
        by_cases hle : m ≤ Nat.fib (k + 3)
        · rw [List.take_append_of_le_length (by rw [List.length_fibonacciWordIter]; exact hle)]
          have hstep := ih (k + 1) (by omega) m hle; have hdec := hr_dec (k + 3)
          by_cases hk : Even k <;> simp only [hev_iff, hodd_iff, hk, not_true_eq_false,
            not_false_eq_true, ↓reduceIte] at hstep ⊢
          · exact ⟨hstep.1, hstep.2.trans (by linarith)⟩
          · exact ⟨hdec.trans hstep.1, hstep.2⟩
        · push Not at hle; set m' : ℕ := m - Nat.fib (k + 3)
          have hfib_step := Nat.fib_add_two (n := k + 2)
          rw [show k + 2 + 1 = k + 3 from rfl] at hfib_step
          have hm' : m' ≤ Nat.fib (k + 2) := by omega
          have htake : (List.fibonacciWordIter (k + 1) ++ List.fibonacciWordIter k).take m =
              List.fibonacciWordIter (k + 1) ++ (List.fibonacciWordIter k).take m' := by
            rw [List.take_append, List.length_fibonacciWordIter,
              List.take_of_length_le (by rw [List.length_fibonacciWordIter]; exact hle.le)]
          rw [htake, List.count_append, List.count_true_fibonacciWordIter]
          have hdecomp : ((m + 1 : ℕ) : ℝ) * α -
              ((Nat.fib (k + 1) + ((List.fibonacciWordIter k).take m').count true : ℕ) : ℝ) =
              Real.goldenConj ^ (k + 3) + (((m' + 1 : ℕ) : ℝ) * α -
                (((List.fibonacciWordIter k).take m').count true : ℝ)) := by
            have hf := fib_sub_goldenRatio_mul_fib (k + 1)
            have hm_r : (m : ℝ) = Nat.fib (k + 3) + m' := by
              exact_mod_cast (by omega : m = Nat.fib (k + 3) + m')
            push_cast; rw [hm_r]; dsimp only [α]; linarith
          rw [hdecomp]; have hstep := ih k (by omega) m' hm'; have hdec := hr_dec (k + 3)
          have hpsi_pow : Real.goldenConj ^ (k + 3) = (-1 : ℝ) ^ (k + 3) * r ^ (k + 3) := by
            rw [← mul_pow, hr_def]; ring_nf
          have hdiff_r : r ^ (k + 2) - r ^ (k + 3) = r ^ (k + 4) := by
            calc r ^ (k + 2) - r ^ (k + 3) = r ^ (k + 2) * (1 - r) := by ring
              _ = r ^ (k + 4) := by rw [← hr_sq]; ring
          have hneg1 : (-1 : ℝ) ^ (k + 3) = if Even k then -1 else 1 := by
            rw [pow_add, show (-1 : ℝ) ^ 3 = -1 by norm_num]
            by_cases hk : Even k
            · simp [hk, hk.neg_one_pow]
            · simp [hk, (Nat.not_even_iff_odd.1 hk).neg_one_pow]
          rw [hpsi_pow, hneg1]
          by_cases hk : Even k <;> simp only [hev_iff, hk, ↓reduceIte] at hstep ⊢ <;>
            constructor <;> linarith [pow_nonneg hr_pos.le (k + 3)]
  have hle : N ≤ Nat.fib (N + 2) := by
    rw [← List.length_fibonacciWordIter N]
    have := congrArg List.length (infSlice_fibonacciWord_eq_take_iter N)
    simp only [List.length_infSlice, List.length_take] at this; omega
  obtain ⟨h1, h2⟩ := hind N N hle; rw [← infSlice_fibonacciWord_eq_take_iter N] at h1 h2
  have htight1 : (0 : ℝ) < ((N + 1 : ℕ) : ℝ) * α -
      ((List.infSlice List.fibonacciWord 0 N).count true : ℝ) := by
    split_ifs at h1 <;> exact lt_of_lt_of_le (pow_pos hr_pos _) h1
  have htight2 : ((N + 1 : ℕ) : ℝ) * α -
      ((List.infSlice List.fibonacciWord 0 N).count true : ℝ) < 1 := by
    split_ifs at h2 <;>
      exact lt_of_le_of_lt h2 (by linarith [pow_pos hr_pos (N + 2), pow_pos hr_pos (N + 3)])
  push_cast at htight1 htight2
  exact (Int.floor_eq_iff.2 ⟨by push_cast; linarith, by push_cast; linarith⟩).symm

/-- `List.fibonacciWord : ℕ → Bool` is `1`-balanced (`IsBalancedBinary List.fibonacciWord`). -/
theorem isBalancedBinary_fibonacciWord : IsBalancedBinary List.fibonacciWord := by
  set α : ℝ := 1 - 1 / Real.goldenRatio; rw [isBalancedBinary_iff]; intro n i j
  have hslice (m : ℕ) : ((List.infSlice List.fibonacciWord m n).count true : ℤ) =
      ⌊((m + n + 1 : ℕ) : ℝ) * α⌋ - ⌊((m + 1 : ℕ) : ℝ) * α⌋ := by
    have hadd := congrArg (List.count true) (List.infSlice_add List.fibonacciWord 0 m n)
    rw [List.count_append, Nat.zero_add] at hadd
    have := fibonacciWord_prefix_count_eq_floor (m + n)
    have := fibonacciWord_prefix_count_eq_floor m; dsimp only [α] at *; omega
  have hbd (m : ℕ) : ⌊(n : ℝ) * α⌋ ≤
        ⌊((m + n + 1 : ℕ) : ℝ) * α⌋ - ⌊((m + 1 : ℕ) : ℝ) * α⌋ ∧
      ⌊((m + n + 1 : ℕ) : ℝ) * α⌋ - ⌊((m + 1 : ℕ) : ℝ) * α⌋ ≤ ⌊(n : ℝ) * α⌋ + 1 := by
    have hsum : ((m + n + 1 : ℕ) : ℝ) * α = ((m + 1 : ℕ) : ℝ) * α + (n : ℝ) * α := by
      push_cast; ring
    have hlo : ⌊((m + 1 : ℕ) : ℝ) * α⌋ + ⌊(n : ℝ) * α⌋ ≤ ⌊((m + n + 1 : ℕ) : ℝ) * α⌋ :=
      Int.le_floor.2 <| by
        rw [Int.cast_add]
        linarith [hsum, Int.floor_le (((m + 1 : ℕ) : ℝ) * α), Int.floor_le ((n : ℝ) * α)]
    have hhi : ⌊((m + n + 1 : ℕ) : ℝ) * α⌋ < ⌊((m + 1 : ℕ) : ℝ) * α⌋ + ⌊(n : ℝ) * α⌋ + 2 :=
      Int.floor_lt.2 <| by
        rw [Int.cast_add, Int.cast_add, Int.cast_two]
        linarith [hsum, Int.lt_floor_add_one (((m + 1 : ℕ) : ℝ) * α),
          Int.lt_floor_add_one ((n : ℝ) * α)]
    omega
  have := hslice i; have := hslice j; have := hbd i; have := hbd j; omega

/-- **Fibonacci Sturmian Witness**: `List.fibonacciWord : ℕ → Bool` is Sturmian, has complexity
`n + 1` for all `n : ℕ`, is `1`-balanced, is not eventually periodic, and has values `1, 2, 3,
4`. -/
private theorem fibonacciWord_sturmianComplexity_nPlus1_witness :
    IsSturmianBinary List.fibonacciWord ∧
      (∀ n : ℕ, subwordComplexity List.fibonacciWord n = n + 1) ∧
      IsBalancedBinary List.fibonacciWord ∧ ¬ IsEventuallyPeriodicInf List.fibonacciWord ∧
      subwordComplexity List.fibonacciWord 0 = 1 ∧ subwordComplexity List.fibonacciWord 1 = 2 ∧
      subwordComplexity List.fibonacciWord 2 = 3 ∧ subwordComplexity List.fibonacciWord 3 = 4 := by
  have hbal := isBalancedBinary_fibonacciWord
  have hnep : ¬ IsEventuallyPeriodicInf List.fibonacciWord := fun ⟨N, p, hp, hper⟩ ↦
    List.fibonacciWord_not_eventually_periodic p hp N hper
  have hst := isSturmianBinary_iff_isBalancedBinary_and_not_eventuallyPeriodic.mpr ⟨hbal, hnep⟩
  have hcomp := isSturmianBinary_iff.mp hst
  exact ⟨hst, hcomp, hbal, hnep, hcomp 0, hcomp 1, hcomp 2, hcomp 3⟩

/-- Explicit small-factor witness for `List.fibonacciWord`. -/
private theorem fibonacciWord_small_factors_witness :
    List.infSlice List.fibonacciWord 0 7 = [false, true, false, false, true, false, true] ∧
    [false, true, false] ∈ factorSetOfLength List.fibonacciWord 3 ∧
    [true, false, false] ∈ factorSetOfLength List.fibonacciWord 3 ∧
    [false, false, true] ∈ factorSetOfLength List.fibonacciWord 3 ∧
    [true, false, true] ∈ factorSetOfLength List.fibonacciWord 3 := by
  have hiter4 : List.fibonacciWordIter 4 =
      [false, true, false, false, true, false, true, false] := rfl
  have hpref : List.infSlice List.fibonacciWord 0 7 =
      [false, true, false, false, true, false, true] := by
    refine List.ext_getElem (by simp) fun j hj₁ _ ↦ ?_
    simp only [List.length_infSlice] at hj₁
    have hlen : j < (List.fibonacciWordIter 4).length := by
      rw [List.length_fibonacciWordIter, show Nat.fib (4 + 2) = 8 by decide]; omega
    have hj := List.fibonacciWord_eq_getElem hlen; simp only [hiter4] at hj
    rw [List.getElem_infSlice, Nat.zero_add, hj]; interval_cases j <;> rfl
  have hslice_from (i : ℕ) (_ : i + 3 ≤ 7) : List.infSlice List.fibonacciWord i 3 =
      (([false, true, false, false, true, false, true] : List Bool).drop i).take 3 := by
    rw [← hpref, List.infSlice_drop, List.infSlice_take, Nat.zero_add, Nat.min_eq_left (by omega)]
  exact ⟨hpref, mem_factorSetOfLength_iff.mpr ⟨0, by rw [hslice_from 0 (by omega)]; rfl⟩,
    mem_factorSetOfLength_iff.mpr ⟨1, by rw [hslice_from 1 (by omega)]; rfl⟩,
    mem_factorSetOfLength_iff.mpr ⟨2, by rw [hslice_from 2 (by omega)]; rfl⟩,
    mem_factorSetOfLength_iff.mpr ⟨4, by rw [hslice_from 4 (by omega)]; rfl⟩⟩

/-- `[false]` is a right-special factor of `List.fibonacciWord`, whereas `[true]` is not. -/
private theorem rightSpecial_fibonacci_false_witness :
    IsRightSpecialFactor List.fibonacciWord [false] ∧
      ¬ IsRightSpecialFactor List.fibonacciWord [true] := by
  refine ⟨isRightSpecialFactor_bool_iff.mpr ⟨?_, ?_⟩, fun h ↦ ?_⟩
  · exact mem_factorSetOfLength_iff.mpr ⟨2, by
      simp [List.infSlice_def, List.range_succ, List.fibonacciWord_two, List.fibonacciWord_three]⟩
  · exact mem_factorSetOfLength_iff.mpr ⟨0, by
      simp [List.infSlice_def, List.range_succ, List.fibonacciWord_zero, List.fibonacciWord_one]⟩
  · obtain ⟨i, hi⟩ := mem_factorSetOfLength_iff.mp (isRightSpecialFactor_bool_iff.mp h).2
    exact List.fibonacciWord_no_adj_true i
      ⟨by simpa using infSlice_getElem_of_eq hi (r := 0) (by decide),
       by simpa using infSlice_getElem_of_eq hi (r := 1) (by decide)⟩

/-- The `4`-periodic word `true, true, false, false, ...` is not `1`-balanced. -/
theorem not_isBalancedBinary_periodic_four :
    ¬ IsBalancedBinary (fun n : ℕ ↦ decide (n % 4 < 2)) := fun h ↦ by
  have := h 2 0 2
  have : (List.infSlice (fun n : ℕ ↦ decide (n % 4 < 2)) 0 2).count true = 2 := by decide
  have : (List.infSlice (fun n : ℕ ↦ decide (n % 4 < 2)) 2 2).count true = 0 := by decide
  omega

/-- Constant words are not Sturmian. -/
theorem not_isSturmianBinary_const : ¬ IsSturmianBinary (fun _ : ℕ ↦ false) := fun h ↦
  (isSturmianBinary_iff_isBalancedBinary_and_not_eventuallyPeriodic.mp h).2
    ⟨0, 1, Nat.one_pos, fun _ _ ↦ rfl⟩

end BalancedBinarySturmian

end PaperLib.Combinatorics.Words
