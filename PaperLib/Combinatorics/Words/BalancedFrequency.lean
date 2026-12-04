module

public import PaperLib.Combinatorics.Words.SturmianRotation
public import PaperLib.Dynamics.Torus.KroneckerClosure
public import Mathlib.LinearAlgebra.Dimension.Finrank

import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.RingTheory.Finiteness.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Letter-Frequency Span of 1-Balanced Words

This module proves Hubert's lemma on the rational rank of letter frequencies of `1`-balanced
one-sided infinite words under standard Lean axioms (Hubert 2000, *Suites équilibrées*, Lemma 4.1):
for any alphabet `α` with decidable equality and any globally `1`-balanced word `w : ℕ → α`, the
`ℚ`-linear subspace of `ℝ` spanned by `{letterFrequency w a | a : α}` has dimension at most `2`.
Consequently, whenever `α` is finite of cardinality at least `3`, no `1`-balanced word over `α`
can have `ℚ`-linearly independent (or rationally independent) letter frequencies.

The proof reduces each letter `a : α` to its Boolean indicator word `n ↦ decide (w n = a)`:
* if the indicator word is eventually periodic, then `letterFrequency w a ∈ ℚ`;
* otherwise the indicator word is Sturmian, so it admits an irrational circle-rotation coding
  with slope `letterFrequency w a`, and Kronecker's forward-orbit density theorem on
  `UnitAddTorus (Fin 2)` rules out non-resonance modulo `ℤ` between any two distinct aperiodic
  letters, forcing every letter frequency to lie in `Submodule.span ℚ {1, letterFrequency w a₀}`
  once at least one aperiodic letter `a₀` exists.

## Main declarations

* `InfiniteWord.hasLetterFrequency_decide_eq`,
  `InfiniteWord.admitsLetterFrequencies_decide_eq`,
  `InfiniteWord.letterFrequency_decide_eq`,
  `InfiniteWord.letterFrequency_eq_letterFrequency_decide_eq`,
  `InfiniteWord.isBalancedWord_decide_eq_of_isBalancedOnLetter`: indicator-word reduction for
  frequencies and `C`-balancedness.
* `InfiniteWord.not_isNonResonantModZ_of_two_isBalancedOnLetter_not_eventually_periodic`,
  `InfiniteWord.exists_rat_combination_of_two_isBalancedOnLetter_not_eventually_periodic`,
  `InfiniteWord.letterFrequency_mem_span_one_of_isBalancedOnLetter`: Kronecker non-resonance
  obstruction and `ℚ`-span containment for two `1`-balanced letters.
* `InfiniteWord.finrank_span_letterFrequency_le_two_of_isBalancedWord`,
  `InfiniteWord.not_linearIndependent_rat_letterFrequency_of_isBalancedWord`,
  `InfiniteWord.not_hasRationallyIndependentFrequencies_of_isBalancedWord`: Hubert's rank-`2`
  theorem and its rational-dependence corollaries for `3 ≤ Fintype.card α`.
* `InfiniteWord.balancedFrequency_binary_sharpness`,
  `InfiniteWord.balancedFrequency_ternary_sharpness`,
  `InfiniteWord.balancedFrequency_altBool_finrank`: concrete binary, surjective ternary, and
  periodic rank-`1` sharpness witnesses.
-/

public section

open Filter

namespace InfiniteWord

/-! ### 1. Indicator-Word Decoloring for Frequencies and Balance -/

section Decoloring

variable {α : Type*} [DecidableEq α]

private lemma infSlice_decide_eq (w : ℕ → α) (a : α) (i n : ℕ) :
    infSlice (fun k ↦ decide (w k = a)) i n = (infSlice w i n).map (fun x ↦ decide (x = a)) := by
  refine List.ext_getElem (by simp) fun j _ _ ↦ ?_
  simp only [getElem_infSlice, List.getElem_map]

private lemma count_true_map_decide_eq (u : List α) (a : α) :
    (u.map (fun x ↦ decide (x = a))).count true = u.count a := by
  induction u with
  | nil => simp
  | cons x u ih =>
    simp only [List.map_cons, List.count_cons, ih, beq_iff_eq, decide_eq_true_eq]

private lemma count_true_infSlice_decide_eq (w : ℕ → α) (a : α) (i n : ℕ) :
    (infSlice (fun k ↦ decide (w k = a)) i n).count true = (infSlice w i n).count a := by
  rw [infSlice_decide_eq, count_true_map_decide_eq]

private lemma count_false_add_count_true_bool (u : List Bool) :
    u.count false + u.count true = u.length := by
  induction u with
  | nil => simp
  | cons b u ih =>
    cases b <;> simp <;> omega

private lemma count_false_infSlice_decide_eq (w : ℕ → α) (a : α) (i n : ℕ) :
    (infSlice (fun k ↦ decide (w k = a)) i n).count false + (infSlice w i n).count a = n := by
  have hlen := count_false_add_count_true_bool (infSlice (fun k ↦ decide (w k = a)) i n)
  rwa [count_true_infSlice_decide_eq, length_infSlice] at hlen

/-- If `w : ℕ → α` admits letter frequencies, then the Boolean indicator word
`n ↦ decide (w n = a)` has frequency `letterFrequency w a` on `true` and
`1 - letterFrequency w a` on `false`. -/
theorem hasLetterFrequency_decide_eq {w : ℕ → α} (hw : AdmitsLetterFrequencies w) (a : α) :
    HasLetterFrequency (fun n ↦ decide (w n = a))
      (fun t : Bool ↦ if t then letterFrequency w a else 1 - letterFrequency w a) := by
  have hf := hasLetterFrequency_iff.1 (hasLetterFrequency_letterFrequency_of_admits hw)
  rw [hasLetterFrequency_iff]
  intro t
  cases t
  · simp only [Bool.false_eq_true, ↓reduceIte]
    refine (tendsto_const_nhds.sub (hf a)).congr' ((eventually_ge_atTop 1).mono fun n hn ↦ ?_)
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
    have hsum : ((infSlice (fun k ↦ decide (w k = a)) 0 n).count false : ℝ) +
        ((infSlice w 0 n).count a : ℝ) = (n : ℝ) := by
      exact_mod_cast count_false_infSlice_decide_eq w a 0 n
    dsimp only
    field_simp [hn0]
    linarith
  · simp only [↓reduceIte]
    refine (hf a).congr fun n ↦ ?_
    rw [count_true_infSlice_decide_eq]

/-- If `w : ℕ → α` admits letter frequencies, then so does `n ↦ decide (w n = a)`. -/
theorem admitsLetterFrequencies_decide_eq {w : ℕ → α} (hw : AdmitsLetterFrequencies w) (a : α) :
    AdmitsLetterFrequencies (fun n ↦ decide (w n = a)) :=
  admitsLetterFrequencies_iff.2 ⟨_, hasLetterFrequency_decide_eq hw a⟩

/-- Frequency formula for the Boolean indicator word `n ↦ decide (w n = a)`. -/
theorem letterFrequency_decide_eq {w : ℕ → α} (hw : AdmitsLetterFrequencies w) (a : α) :
    letterFrequency (fun n ↦ decide (w n = a)) =
      fun t : Bool ↦ if t then letterFrequency w a else 1 - letterFrequency w a :=
  (hasLetterFrequency_decide_eq hw a).letterFrequency_eq

/-- Unconditional identification
`letterFrequency w a = letterFrequency (fun n ↦ decide (w n = a)) true`. -/
theorem letterFrequency_eq_letterFrequency_decide_eq (w : ℕ → α) (a : α) :
    letterFrequency w a = letterFrequency (fun n ↦ decide (w n = a)) true := by
  simp only [letterFrequency_def, count_true_infSlice_decide_eq]

/-- If `w : ℕ → α` is `C`-balanced on a letter `a`, then the Boolean indicator word
`n ↦ decide (w n = a)` is globally `C`-balanced. -/
theorem isBalancedWord_decide_eq_of_isBalancedOnLetter {w : ℕ → α} {a : α} {C : ℕ}
    (ha : IsBalancedOnLetter w a C) :
    IsBalancedWord (fun n ↦ decide (w n = a)) C := by
  have htrue : IsBalancedOnLetter (fun n ↦ decide (w n = a)) true C :=
    isBalancedOnLetter_iff.2 fun n i j ↦ by
      rw [count_true_infSlice_decide_eq, count_true_infSlice_decide_eq]
      exact isBalancedOnLetter_iff.1 ha n i j
  refine isBalancedWord_iff.2 fun t ↦ ?_
  cases t
  · exact (isBalancedOnLetter_bool_iff (fun n ↦ decide (w n = a)) C).1 htrue
  · exact htrue

end Decoloring

/-! ### 2. Kronecker Obstruction for Two Aperiodic 1-Balanced Letters -/

section KroneckerObstruction

variable {α : Type*} [DecidableEq α]

private lemma exists_open_interval_coding_of_isBalancedOnLetter {w : ℕ → α} {a : α}
    (ha : IsBalancedOnLetter w a 1)
    (hna : ¬ IsEventuallyPeriodicOneSided (fun n ↦ decide (w n = a))) :
    ∃ x α₀ : ℝ, 0 ≤ x ∧ x < 1 ∧ 0 < α₀ ∧ α₀ < 1 ∧ Irrational α₀ ∧
      letterFrequency w a = α₀ ∧
      ∀ n : ℕ, 1 - α₀ < Int.fract (x + (n : ℝ) * α₀) → w n = a := by
  have hbal : IsBalancedWord (fun n ↦ decide (w n = a)) 1 :=
    isBalancedWord_decide_eq_of_isBalancedOnLetter ha
  have hst : IsSturmianOneSided (fun n ↦ decide (w n = a)) :=
    (isSturmianOneSided_iff_binary_isBalancedWord_and_not_eventually_periodic (by decide)).2
      ⟨hbal, hna⟩
  obtain ⟨x, α₀, hx0, hx1, hα0, hα1, hirr, hfreq, -, hopen⟩ :=
    hst.exists_rotation_coding_open_interval Bool.false_ne_true fun n ↦ by
      cases decide (w n = a) <;> simp
  have hlf : letterFrequency w a = α₀ := by
    rw [letterFrequency_eq_letterFrequency_decide_eq, hfreq.letterFrequency_eq]
    simp
  exact ⟨x, α₀, hx0, hx1, hα0, hα1, hirr, hlf, fun n hn ↦ of_decide_eq_true (hopen n hn)⟩

/-- **Kronecker obstruction for disjoint balanced letters**: if `a ≠ b` are both `1`-balanced
letters in `w : ℕ → α` whose Boolean indicator words are not eventually periodic, then
`![letterFrequency w a, letterFrequency w b]` cannot be non-resonant modulo `ℤ` on
`UnitAddTorus (Fin 2)`. -/
theorem not_isNonResonantModZ_of_two_isBalancedOnLetter_not_eventually_periodic
    {w : ℕ → α} {a b : α} (hab : a ≠ b) (ha : IsBalancedOnLetter w a 1)
    (hb : IsBalancedOnLetter w b 1)
    (hna : ¬ IsEventuallyPeriodicOneSided (fun n ↦ decide (w n = a)))
    (hnb : ¬ IsEventuallyPeriodicOneSided (fun n ↦ decide (w n = b))) :
    ¬ UnitAddTorus.IsNonResonantModZ ![letterFrequency w a, letterFrequency w b] := by
  obtain ⟨x₀, α₀, _, _, hα₀_pos, hα₀_lt, _, hfa, hopen_a⟩ :=
    exists_open_interval_coding_of_isBalancedOnLetter ha hna
  obtain ⟨x₁, α₁, _, _, hα₁_pos, hα₁_lt, _, hfb, hopen_b⟩ :=
    exists_open_interval_coding_of_isBalancedOnLetter hb hnb
  rw [hfa, hfb]
  intro hnonres
  let αVec : Fin 2 → ℝ := ![α₀, α₁]
  let xVec : Fin 2 → ℝ := ![x₀, x₁]
  let U : Set (Fin 2 → ℝ) := Set.univ.pi fun i ↦ Set.Ioo (1 - αVec i) 1
  have hU_open : IsOpen U := isOpen_set_pi Set.finite_univ fun _ _ ↦ isOpen_Ioo
  let yMid : Fin 2 → ℝ := ![1 - α₀ / 2, 1 - α₁ / 2]
  have hyMid : yMid ∈ U := fun i _ ↦ by
    fin_cases i <;> simp [yMid, αVec] <;> linarith
  let V : Set (UnitAddTorus (Fin 2)) := UnitAddTorus.torusMk '' U
  have hV_open : IsOpen V := UnitAddTorus.isOpenQuotientMap_torusMk.isOpenMap U hU_open
  have hV_ne : V.Nonempty := ⟨UnitAddTorus.torusMk yMid, yMid, hyMid, rfl⟩
  have h_dense := UnitAddTorus.denseRange_add_nsmul_torusMk_of_isNonResonantModZ
    hnonres (UnitAddTorus.torusMk xVec)
  obtain ⟨n, hn⟩ := h_dense.exists_mem_open hV_open hV_ne
  obtain ⟨y, hyU, hy_eq⟩ := hn
  rw [← UnitAddTorus.torusMk_nsmul, ← UnitAddTorus.torusMk_add] at hy_eq
  obtain ⟨m, hm⟩ := UnitAddTorus.torusMk_eq_iff.1 hy_eq.symm
  have hy0 : 1 - α₀ < y 0 ∧ y 0 < 1 := by
    simpa [αVec] using hyU 0 (Set.mem_univ 0)
  have hy1 : 1 - α₁ < y 1 ∧ y 1 < 1 := by
    simpa [αVec] using hyU 1 (Set.mem_univ 1)
  have hm0 : y 0 = x₀ + (n : ℝ) * α₀ + (m 0 : ℝ) := by
    have := congr_fun hm 0
    simpa [xVec, αVec, nsmul_eq_mul] using this
  have hm1 : y 1 = x₁ + (n : ℝ) * α₁ + (m 1 : ℝ) := by
    have := congr_fun hm 1
    simpa [xVec, αVec, nsmul_eq_mul] using this
  have hfr0 : 1 - α₀ < Int.fract (x₀ + (n : ℝ) * α₀) := by
    rw [← Int.fract_add_intCast (x₀ + (n : ℝ) * α₀) (m 0), ← hm0,
      Int.fract_eq_self.2 ⟨by linarith, hy0.2⟩]
    exact hy0.1
  have hfr1 : 1 - α₁ < Int.fract (x₁ + (n : ℝ) * α₁) := by
    rw [← Int.fract_add_intCast (x₁ + (n : ℝ) * α₁) (m 1), ← hm1,
      Int.fract_eq_self.2 ⟨by linarith, hy1.2⟩]
    exact hy1.1
  exact hab ((hopen_a n hfr0).symm.trans (hopen_b n hfr1))

/-- **Explicit integer relation between two aperiodic 1-balanced letters**: if `a ≠ b` are both
`1`-balanced letters in `w : ℕ → α` whose Boolean indicator words are not eventually periodic, then
there exist nonzero integers `γ₀, γ₁` and `m : ℤ` such that
`γ₀ * letterFrequency w a + γ₁ * letterFrequency w b = m`. -/
theorem exists_rat_combination_of_two_isBalancedOnLetter_not_eventually_periodic
    {w : ℕ → α} {a b : α} (hab : a ≠ b) (ha : IsBalancedOnLetter w a 1)
    (hb : IsBalancedOnLetter w b 1)
    (hna : ¬ IsEventuallyPeriodicOneSided (fun n ↦ decide (w n = a)))
    (hnb : ¬ IsEventuallyPeriodicOneSided (fun n ↦ decide (w n = b))) :
    ∃ m γ₀ γ₁ : ℤ, γ₀ ≠ 0 ∧ γ₁ ≠ 0 ∧
      (γ₀ : ℝ) * letterFrequency w a + (γ₁ : ℝ) * letterFrequency w b = (m : ℝ) := by
  obtain ⟨_, α₀, _, _, _, _, hirr_a_val, hfa, _⟩ :=
    exists_open_interval_coding_of_isBalancedOnLetter ha hna
  obtain ⟨_, α₁, _, _, _, _, hirr_b_val, hfb, _⟩ :=
    exists_open_interval_coding_of_isBalancedOnLetter hb hnb
  have hirr_a : Irrational (letterFrequency w a) := hfa ▸ hirr_a_val
  have hirr_b : Irrational (letterFrequency w b) := hfb ▸ hirr_b_val
  have hnot := not_isNonResonantModZ_of_two_isBalancedOnLetter_not_eventually_periodic
    hab ha hb hna hnb
  rw [UnitAddTorus.isNonResonantModZ_iff] at hnot
  push Not at hnot
  obtain ⟨γ, hγ_ne, m, hm⟩ := hnot
  rw [Fin.sum_univ_two] at hm
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hm
  have hγ0_ne : γ 0 ≠ 0 := by
    intro h0
    have h1 : γ 1 ≠ 0 := fun h1 ↦ hγ_ne (by ext i; fin_cases i <;> assumption)
    rw [h0, Int.cast_zero, zero_mul, zero_add] at hm
    refine hirr_b ⟨(m : ℚ) / (γ 1 : ℚ), ?_⟩
    push_cast
    exact (eq_div_of_mul_eq (Int.cast_ne_zero.2 h1) (by linarith)).symm
  have hγ1_ne : γ 1 ≠ 0 := by
    intro h1
    rw [h1, Int.cast_zero, zero_mul, add_zero] at hm
    refine hirr_a ⟨(m : ℚ) / (γ 0 : ℚ), ?_⟩
    push_cast
    exact (eq_div_of_mul_eq (Int.cast_ne_zero.2 hγ0_ne) (by linarith)).symm
  exact ⟨m, γ 0, γ 1, hγ0_ne, hγ1_ne, hm⟩

/-- If `a` is an aperiodic `1`-balanced letter in `w : ℕ → α` and `b` is any `1`-balanced letter
in `w`, then `letterFrequency w b` lies in `Submodule.span ℚ {(1 : ℝ), letterFrequency w a}`. -/
theorem letterFrequency_mem_span_one_of_isBalancedOnLetter {w : ℕ → α} {a b : α}
    (ha : IsBalancedOnLetter w a 1) (hb : IsBalancedOnLetter w b 1)
    (hna : ¬ IsEventuallyPeriodicOneSided (fun n ↦ decide (w n = a))) :
    letterFrequency w b ∈ Submodule.span ℚ {(1 : ℝ), letterFrequency w a} := by
  by_cases hba : b = a
  · subst hba
    exact Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))
  · by_cases hep : IsEventuallyPeriodicOneSided (fun n ↦ decide (w n = b))
    · obtain ⟨_, hrat⟩ := exists_rat_letterFrequency_of_isEventuallyPeriodicOneSided hep
      obtain ⟨q, hq⟩ := hrat true
      rw [letterFrequency_eq_letterFrequency_decide_eq w b, hq]
      simpa [Rat.smul_def] using
        Submodule.smul_mem _ q (Submodule.subset_span (Set.mem_insert (1 : ℝ) _))
    · obtain ⟨m, γ₀, γ₁, _, hγ₁, hcomb⟩ :=
        exists_rat_combination_of_two_isBalancedOnLetter_not_eventually_periodic
          (Ne.symm hba) ha hb hna hep
      have hγ₁R : (γ₁ : ℝ) ≠ 0 := Int.cast_ne_zero.2 hγ₁
      have heq : letterFrequency w b =
          ((m : ℚ) / (γ₁ : ℚ)) • (1 : ℝ) +
            (-(γ₀ : ℚ) / (γ₁ : ℚ)) • letterFrequency w a := by
        rw [Rat.smul_def, Rat.smul_def]
        push_cast
        field_simp [hγ₁R]
        linarith
      rw [heq]
      exact Submodule.add_mem _
        (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert (1 : ℝ) _)))
        (Submodule.smul_mem _ _
          (Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))))

end KroneckerObstruction

/-! ### 3. Hubert's Rank-2 Theorem and Linear Dependence Corollaries -/

section HubertRankTwo

variable {α : Type*} [DecidableEq α]

/-- **Hubert's rank-2 lemma (Hubert 2000, Lemma 4.1)**: for any globally `1`-balanced one-sided
infinite word `w : ℕ → α`, the `ℚ`-linear subspace of `ℝ` spanned by its asymptotic letter
frequencies has dimension at most `2`. -/
theorem finrank_span_letterFrequency_le_two_of_isBalancedWord {w : ℕ → α}
    (hw : IsBalancedWord w 1) :
    Module.finrank ℚ (Submodule.span ℚ (Set.range (letterFrequency w))) ≤ 2 := by
  classical
  by_cases hex : ∃ a₀ : α, ¬ IsEventuallyPeriodicOneSided (fun n ↦ decide (w n = a₀))
  · obtain ⟨a₀, ha₀⟩ := hex
    let s : Set ℝ := {(1 : ℝ), letterFrequency w a₀}
    have hs_fin : s.Finite := (Set.finite_singleton _).insert _
    have hs_ncard : s.ncard ≤ 2 := by
      calc s.ncard ≤ ({letterFrequency w a₀} : Set ℝ).ncard + 1 := Set.ncard_insert_le _ _
        _ = 2 := by rw [Set.ncard_singleton]
    have hsub : Submodule.span ℚ (Set.range (letterFrequency w)) ≤ Submodule.span ℚ s := by
      refine Submodule.span_le.2 ?_
      rintro _ ⟨b, rfl⟩
      exact letterFrequency_mem_span_one_of_isBalancedOnLetter
        (isBalancedWord_iff.1 hw a₀) (isBalancedWord_iff.1 hw b) ha₀
    have : Module.Finite ℚ (Submodule.span ℚ s) := Module.Finite.span_of_finite ℚ hs_fin
    calc Module.finrank ℚ (Submodule.span ℚ (Set.range (letterFrequency w)))
        ≤ Module.finrank ℚ (Submodule.span ℚ s) := Submodule.finrank_mono hsub
      _ ≤ s.ncard := finrank_span_le_ncard s hs_fin
      _ ≤ 2 := hs_ncard
  · push Not at hex
    let s : Set ℝ := {(1 : ℝ)}
    have hs_fin : s.Finite := Set.finite_singleton _
    have hsub : Submodule.span ℚ (Set.range (letterFrequency w)) ≤ Submodule.span ℚ s := by
      refine Submodule.span_le.2 ?_
      rintro _ ⟨b, rfl⟩
      obtain ⟨_, hrat⟩ := exists_rat_letterFrequency_of_isEventuallyPeriodicOneSided (hex b)
      obtain ⟨q, hq⟩ := hrat true
      rw [letterFrequency_eq_letterFrequency_decide_eq, hq]
      simpa [s, Rat.smul_def] using
        Submodule.smul_mem _ q (Submodule.subset_span (Set.mem_singleton (1 : ℝ)))
    have : Module.Finite ℚ (Submodule.span ℚ s) := Module.Finite.span_of_finite ℚ hs_fin
    calc Module.finrank ℚ (Submodule.span ℚ (Set.range (letterFrequency w)))
        ≤ Module.finrank ℚ (Submodule.span ℚ s) := Submodule.finrank_mono hsub
      _ ≤ s.ncard := finrank_span_le_ncard s hs_fin
      _ ≤ 2 := by rw [Set.ncard_singleton]; decide

/-- Over a finite alphabet `α` of cardinality at least `3`, no globally `1`-balanced word
`w : ℕ → α` can have `ℚ`-linearly independent letter frequencies. -/
theorem not_linearIndependent_rat_letterFrequency_of_isBalancedWord [Fintype α]
    (hcard : 3 ≤ Fintype.card α) {w : ℕ → α} (hw : IsBalancedWord w 1) :
    ¬ LinearIndependent ℚ (letterFrequency w) := by
  intro hli
  have hle := finrank_span_letterFrequency_le_two_of_isBalancedWord hw
  rw [finrank_span_eq_card hli] at hle
  omega

/-- Over a finite alphabet `α` of cardinality at least `3`, no globally `1`-balanced word
`w : ℕ → α` can have rationally independent letter frequencies. -/
theorem not_hasRationallyIndependentFrequencies_of_isBalancedWord [Fintype α]
    (hcard : 3 ≤ Fintype.card α) {w : ℕ → α} (hw : IsBalancedWord w 1) :
    ¬ HasRationallyIndependentFrequencies w := fun hri ↦
  not_linearIndependent_rat_letterFrequency_of_isBalancedWord hcard hw
    (hasRationallyIndependentFrequencies_iff.1 hri).2

end HubertRankTwo

/-! ### 4. Binary and Ternary Sharpness Witnesses -/

section SharpnessWitnesses

/-- **Binary sharpness witness**: for `List.fibonacciWord : ℕ → Bool` (`Fintype.card Bool = 2`),
the word is globally `1`-balanced, the `ℚ`-linear span of its letter frequencies attains rank `2`,
and its letter frequencies are rationally independent, showing sharpness of both the rank bound `2`
and the alphabet-size threshold `3 ≤ Fintype.card α`. -/
theorem balancedFrequency_binary_sharpness :
    IsBalancedWord List.fibonacciWord 1 ∧
      Module.finrank ℚ (Submodule.span ℚ (Set.range (letterFrequency List.fibonacciWord))) = 2 ∧
      HasRationallyIndependentFrequencies List.fibonacciWord := by
  have hst : IsSturmianOneSided List.fibonacciWord := isSturmianOneSided_fibonacciWord
  have hbal : IsBalancedWord List.fibonacciWord 1 := hst.isBalancedWord
  have hri : HasRationallyIndependentFrequencies List.fibonacciWord :=
    ((isSturmianOneSided_iff_abelianComplexity_two_and_rationally_independent
      (by decide) List.fibonacciWord).1 hst).2
  have hrank :
      Module.finrank ℚ (Submodule.span ℚ (Set.range (letterFrequency List.fibonacciWord))) = 2 := by
    rw [finrank_span_eq_card (hasRationallyIndependentFrequencies_iff.1 hri).2]
    decide
  exact ⟨hbal, hrank, hri⟩

private def hubertFibonacciTernary (k : ℕ) : Fin 3 :=
  if List.fibonacciWord k then
    if (infSlice List.fibonacciWord 0 k).count true % 2 = 0 then 1 else 2
  else 0

private lemma count_true_infSlice_fib_succ (k : ℕ) :
    (infSlice List.fibonacciWord 0 (k + 1)).count true =
      (infSlice List.fibonacciWord 0 k).count true +
        if List.fibonacciWord k then 1 else 0 := by
  have hsp := infSlice_add List.fibonacciWord 0 k 1
  rw [Nat.zero_add, infSlice_one] at hsp
  rw [hsp, List.count_append, List.count_singleton]
  cases List.fibonacciWord k <;> simp

private lemma count_hubertFibonacciTernary_zero (i n : ℕ) :
    (infSlice hubertFibonacciTernary i n).count 0 =
      (infSlice List.fibonacciWord i n).count false := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hsp₁ := infSlice_add hubertFibonacciTernary i n 1
    have hsp₂ := infSlice_add List.fibonacciWord i n 1
    rw [infSlice_one] at hsp₁ hsp₂
    rw [hsp₁, hsp₂, List.count_append, List.count_append, List.count_singleton,
      List.count_singleton, ih]
    have hdef : hubertFibonacciTernary (i + n) =
        if List.fibonacciWord (i + n) then
          if (infSlice List.fibonacciWord 0 (i + n)).count true % 2 = 0 then 1 else 2
        else 0 := rfl
    rw [hdef]
    cases hfib : List.fibonacciWord (i + n)
    · simp
    · by_cases hev : (infSlice List.fibonacciWord 0 (i + n)).count true % 2 = 0 <;> simp [hev]

private lemma count_hubertFibonacciTernary_one_two (i n : ℕ) :
    (infSlice hubertFibonacciTernary i n).count 1 =
        ((infSlice List.fibonacciWord 0 (i + n)).count true + 1) / 2 -
          ((infSlice List.fibonacciWord 0 i).count true + 1) / 2 ∧
      (infSlice hubertFibonacciTernary i n).count 2 =
        (infSlice List.fibonacciWord 0 (i + n)).count true / 2 -
          (infSlice List.fibonacciWord 0 i).count true / 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hsp := infSlice_add hubertFibonacciTernary i n 1
    rw [infSlice_one] at hsp
    rw [hsp, List.count_append, List.count_append, List.count_singleton, List.count_singleton]
    have hc := count_true_infSlice_fib_succ (i + n)
    have hmono : (infSlice List.fibonacciWord 0 i).count true ≤
        (infSlice List.fibonacciWord 0 (i + n)).count true := by
      have hsub := infSlice_add List.fibonacciWord 0 i n
      rw [Nat.zero_add] at hsub
      have hcnt := congrArg (List.count true) hsub
      rw [List.count_append] at hcnt
      omega
    rw [← Nat.add_assoc, hc]
    rcases ih with ⟨ih1, ih2⟩
    have hdef : hubertFibonacciTernary (i + n) =
        if List.fibonacciWord (i + n) then
          if (infSlice List.fibonacciWord 0 (i + n)).count true % 2 = 0 then 1 else 2
        else 0 := rfl
    rw [hdef]
    cases hfib : List.fibonacciWord (i + n)
    · simp only [Bool.false_eq_true, ↓reduceIte, beq_iff_eq, Fin.reduceEq]
      rw [ih1, ih2]
      omega
    · by_cases hev : (infSlice List.fibonacciWord 0 (i + n)).count true % 2 = 0
      · simp only [↓reduceIte, hev, beq_self_eq_true, beq_iff_eq, Fin.reduceEq]
        rw [ih1, ih2]
        omega
      · simp only [↓reduceIte, hev, beq_iff_eq, Fin.reduceEq, beq_self_eq_true]
        rw [ih1, ih2]
        omega

private lemma half_add_sub_half_diff_le_one {a₁ c₁ a₂ c₂ : ℕ}
    (hc : |(c₁ : ℤ) - (c₂ : ℤ)| ≤ 1) :
    ((a₁ + c₁) / 2 - a₁ / 2 : ℤ) - ((a₂ + c₂) / 2 - a₂ / 2 : ℤ) ≤ 1 := by
  have hc' := abs_le.1 hc
  omega

private lemma count_true_infSlice_add_sub (i n : ℕ) :
    (infSlice List.fibonacciWord 0 (i + n)).count true =
      (infSlice List.fibonacciWord 0 i).count true +
        (infSlice List.fibonacciWord i n).count true := by
  have hsp := infSlice_add List.fibonacciWord 0 i n
  rw [Nat.zero_add] at hsp
  rw [hsp, List.count_append]

private lemma linearIndependent_one_irrational {α₀ : ℝ} (hirr : Irrational α₀) :
    LinearIndependent ℚ ![1, α₀] := by
  rw [Fintype.linearIndependent_iff]
  intro c hsum
  rw [Fin.sum_univ_two] at hsum
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Rat.smul_def, mul_one] at hsum
  have hc1 : c 1 = 0 := by
    by_contra h1
    refine hirr ⟨-(c 0) / (c 1), ?_⟩
    push_cast
    have h1R : (c 1 : ℝ) ≠ 0 := Rat.cast_ne_zero.2 h1
    field_simp [h1R]
    linarith
  have hc0 : c 0 = 0 := by
    rw [hc1, Rat.cast_zero, zero_mul, add_zero] at hsum
    exact_mod_cast hsum
  intro i
  fin_cases i <;> [exact hc0; exact hc1]

/-- **Ternary sharpness witness**: the word `w : ℕ → Fin 3` obtained from `List.fibonacciWord` by
mapping `false ↦ 0` and splitting occurrences of `true` alternately into `1` and `2` uses all
three letters (`Set.range w = Set.univ`), is globally `1`-balanced, attains `finrank = 2` on its
letter-frequency `ℚ`-span, and fails to have `ℚ`-linearly independent or rationally independent
letter frequencies. -/
theorem balancedFrequency_ternary_sharpness :
    let w : ℕ → Fin 3 := fun k ↦
      if List.fibonacciWord k then
        if (infSlice List.fibonacciWord 0 k).count true % 2 = 0 then 1 else 2
      else 0
    IsBalancedWord w 1 ∧ Set.range w = Set.univ ∧
      Module.finrank ℚ (Submodule.span ℚ (Set.range (letterFrequency w))) = 2 ∧
      ¬ LinearIndependent ℚ (letterFrequency w) ∧
      ¬ HasRationallyIndependentFrequencies w := by
  change IsBalancedWord hubertFibonacciTernary 1 ∧ Set.range hubertFibonacciTernary = Set.univ ∧
    Module.finrank ℚ (Submodule.span ℚ (Set.range (letterFrequency hubertFibonacciTernary))) = 2 ∧
    ¬ LinearIndependent ℚ (letterFrequency hubertFibonacciTernary) ∧
    ¬ HasRationallyIndependentFrequencies hubertFibonacciTernary
  have hbal_fib : IsBalancedWord List.fibonacciWord 1 :=
    isSturmianOneSided_fibonacciWord.isBalancedWord
  have hbal : IsBalancedWord hubertFibonacciTernary 1 := by
    refine isBalancedWord_iff.2 fun a ↦ isBalancedOnLetter_iff.2 fun n i j ↦ ?_
    have hmono : ∀ m : ℕ, (infSlice List.fibonacciWord 0 m).count true ≤
        (infSlice List.fibonacciWord 0 (m + n)).count true := fun m ↦ by
      rw [count_true_infSlice_add_sub]; omega
    fin_cases a
    · change ((infSlice hubertFibonacciTernary i n).count 0 : ℤ) -
        ((infSlice hubertFibonacciTernary j n).count 0 : ℤ) ≤ 1
      rw [count_hubertFibonacciTernary_zero, count_hubertFibonacciTernary_zero]
      exact isBalancedOnLetter_iff.1 (isBalancedWord_iff.1 hbal_fib false) n i j
    · change ((infSlice hubertFibonacciTernary i n).count 1 : ℤ) -
        ((infSlice hubertFibonacciTernary j n).count 1 : ℤ) ≤ 1
      rw [(count_hubertFibonacciTernary_one_two i n).1,
        (count_hubertFibonacciTernary_one_two j n).1]
      have hle_i : ((infSlice List.fibonacciWord 0 i).count true + 1) / 2 ≤
          ((infSlice List.fibonacciWord 0 (i + n)).count true + 1) / 2 := by
        have := hmono i; omega
      have hle_j : ((infSlice List.fibonacciWord 0 j).count true + 1) / 2 ≤
          ((infSlice List.fibonacciWord 0 (j + n)).count true + 1) / 2 := by
        have := hmono j; omega
      rw [Nat.cast_sub hle_i, Nat.cast_sub hle_j,
        count_true_infSlice_add_sub i n, count_true_infSlice_add_sub j n,
        show (infSlice List.fibonacciWord 0 i).count true +
          (infSlice List.fibonacciWord i n).count true + 1 =
          ((infSlice List.fibonacciWord 0 i).count true + 1) +
            (infSlice List.fibonacciWord i n).count true by omega,
        show (infSlice List.fibonacciWord 0 j).count true +
          (infSlice List.fibonacciWord j n).count true + 1 =
          ((infSlice List.fibonacciWord 0 j).count true + 1) +
            (infSlice List.fibonacciWord j n).count true by omega]
      simpa using half_add_sub_half_diff_le_one
        (a₁ := (infSlice List.fibonacciWord 0 i).count true + 1)
        (a₂ := (infSlice List.fibonacciWord 0 j).count true + 1)
        (isBalancedOnLetter_iff_abs.1 (isBalancedWord_iff.1 hbal_fib true) n i j)
    · change ((infSlice hubertFibonacciTernary i n).count 2 : ℤ) -
        ((infSlice hubertFibonacciTernary j n).count 2 : ℤ) ≤ 1
      rw [(count_hubertFibonacciTernary_one_two i n).2,
        (count_hubertFibonacciTernary_one_two j n).2]
      have hle_i : (infSlice List.fibonacciWord 0 i).count true / 2 ≤
          (infSlice List.fibonacciWord 0 (i + n)).count true / 2 := by
        have := hmono i; omega
      have hle_j : (infSlice List.fibonacciWord 0 j).count true / 2 ≤
          (infSlice List.fibonacciWord 0 (j + n)).count true / 2 := by
        have := hmono j; omega
      rw [Nat.cast_sub hle_i, Nat.cast_sub hle_j,
        count_true_infSlice_add_sub i n, count_true_infSlice_add_sub j n]
      simpa using half_add_sub_half_diff_le_one
        (a₁ := (infSlice List.fibonacciWord 0 i).count true)
        (a₂ := (infSlice List.fibonacciWord 0 j).count true)
        (isBalancedOnLetter_iff_abs.1 (isBalancedWord_iff.1 hbal_fib true) n i j)
  have hrange : Set.range hubertFibonacciTernary = Set.univ := by
    ext c
    simp only [Set.mem_range, Set.mem_univ, iff_true]
    fin_cases c
    · exact ⟨0, by decide⟩
    · exact ⟨1, by decide⟩
    · exact ⟨4, by decide⟩
  have hadm : AdmitsLetterFrequencies hubertFibonacciTernary :=
    admitsLetterFrequencies_of_isBalancedWord hbal
  have hfreq_zero : letterFrequency hubertFibonacciTernary 0 =
      letterFrequency List.fibonacciWord false := by
    simp only [letterFrequency_def, count_hubertFibonacciTernary_zero]
  have hst : IsSturmianOneSided List.fibonacciWord := isSturmianOneSided_fibonacciWord
  obtain ⟨_, α₀, _, _, _, _, hirr_α, hfreq_fib, _⟩ :=
    hst.exists_rotation_coding Bool.false_ne_true fun n ↦ by cases List.fibonacciWord n <;> simp
  have hlf_zero : letterFrequency hubertFibonacciTernary 0 = 1 - α₀ := by
    rw [hfreq_zero, hfreq_fib.letterFrequency_eq]
    simp
  have hone_mem :
      (1 : ℝ) ∈ Submodule.span ℚ (Set.range (letterFrequency hubertFibonacciTernary)) := by
    have hsum : ∑ c : Fin 3, letterFrequency hubertFibonacciTernary c = 1 :=
      (hasLetterFrequency_letterFrequency_of_admits hadm).sum_eq_one
    rw [← hsum]
    exact Submodule.sum_mem _ fun c _ ↦ Submodule.subset_span ⟨c, rfl⟩
  have hα_mem : α₀ ∈ Submodule.span ℚ (Set.range (letterFrequency hubertFibonacciTernary)) := by
    have h0_mem :
        1 - α₀ ∈ Submodule.span ℚ (Set.range (letterFrequency hubertFibonacciTernary)) := by
      rw [← hlf_zero]
      exact Submodule.subset_span ⟨0, rfl⟩
    have : α₀ = (1 : ℝ) - (1 - α₀) := by ring
    rw [this]
    exact Submodule.sub_mem _ hone_mem h0_mem
  have hsub : Submodule.span ℚ (Set.range ![1, α₀]) ≤
      Submodule.span ℚ (Set.range (letterFrequency hubertFibonacciTernary)) := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨k, rfl⟩
    fin_cases k
    · exact hone_mem
    · exact hα_mem
  have : Module.Finite ℚ (Submodule.span ℚ (Set.range (letterFrequency hubertFibonacciTernary))) :=
    Module.Finite.span_of_finite ℚ (Set.finite_range _)
  have hge2 :
      2 ≤ Module.finrank ℚ
        (Submodule.span ℚ (Set.range (letterFrequency hubertFibonacciTernary))) := by
    have hcard2 :
        Module.finrank ℚ (Submodule.span ℚ (Set.range ![1, α₀])) = 2 := by
      rw [finrank_span_eq_card (linearIndependent_one_irrational hirr_α)]
      decide
    rw [← hcard2]
    exact Submodule.finrank_mono hsub
  have hle2 := finrank_span_letterFrequency_le_two_of_isBalancedWord hbal
  have hrank :
      Module.finrank ℚ
        (Submodule.span ℚ (Set.range (letterFrequency hubertFibonacciTernary))) = 2 :=
    le_antisymm hle2 hge2
  have hnli := not_linearIndependent_rat_letterFrequency_of_isBalancedWord (by decide) hbal
  have hnri := not_hasRationallyIndependentFrequencies_of_isBalancedWord (by decide) hbal
  exact ⟨hbal, hrange, hrank, hnli, hnri⟩

/-- **Periodic rank-1 sharpness witness**: the `2`-periodic alternating binary word
`n ↦ decide (n % 2 = 0)` is `1`-balanced and has `ℚ`-linear letter-frequency span of dimension `1`,
showing that `finrank < 2` is also attained by `1`-balanced words. -/
theorem balancedFrequency_altBool_finrank :
    IsBalancedWord (fun n : ℕ ↦ decide (n % 2 = 0)) 1 ∧
      Module.finrank ℚ
        (Submodule.span ℚ (Set.range (letterFrequency (fun n : ℕ ↦ decide (n % 2 = 0))))) = 1 := by
  let w : ℕ → Bool := fun n ↦ decide (n % 2 = 0)
  have hbal : IsBalancedWord w 1 := altBool_witness_properties.2.2.1
  have hper : IsEventuallyPeriodicOneSided w :=
    ⟨2, by decide, 0, fun i _ ↦ by simp [w]⟩
  have hfreq_val : ∀ t : Bool, letterFrequency w t = (1 / 2 : ℝ) := by
    have hadm := (exists_rat_letterFrequency_of_isEventuallyPeriodicOneSided hper).1
    have hf := hasLetterFrequency_letterFrequency_of_admits hadm
    have hev : ∀ m : ℕ, (infSlice w 0 (2 * m)).count true = m ∧
        (infSlice w 0 (2 * m)).count false = m := fun m ↦ by
      induction m with
      | zero => simp
      | succ m ih =>
        have hsp := infSlice_add w 0 (2 * m) 2
        rw [Nat.zero_add] at hsp
        have h2 : infSlice w (2 * m) 2 = [true, false] := by
          refine List.ext_getElem (by simp) fun j hj _ ↦ ?_
          simp only [length_infSlice] at hj
          interval_cases j <;> simp [w, Nat.add_mod]
        rw [show 2 * (m + 1) = 2 * m + 2 by omega, hsp, h2, List.count_append, List.count_append,
          ih.1, ih.2]
        simp
    intro t
    have hseq : Filter.Tendsto (fun m : ℕ ↦ 2 * m) Filter.atTop Filter.atTop :=
      Filter.tendsto_atTop_atTop.2 fun b ↦ ⟨b, fun m hm ↦ by omega⟩
    have hlim₁ : Filter.Tendsto (fun _ : ℕ ↦ (1 / 2 : ℝ))
        Filter.atTop (nhds (letterFrequency w t)) := by
      refine ((hasLetterFrequency_iff.1 hf t).comp hseq).congr'
        ((eventually_ge_atTop 1).mono fun m hm ↦ ?_)
      dsimp only [Function.comp_apply]
      have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
      cases t
      · rw [(hev m).2]; push_cast; field_simp [hm0]
      · rw [(hev m).1]; push_cast; field_simp [hm0]
    exact tendsto_nhds_unique hlim₁ tendsto_const_nhds
  have hrange : Set.range (letterFrequency w) = {(1 / 2 : ℝ)} := by
    ext x
    simp only [Set.mem_range, Set.mem_singleton_iff]
    exact ⟨fun ⟨t, ht⟩ ↦ ht ▸ hfreq_val t, fun hx ↦ ⟨true, hx ▸ hfreq_val true⟩⟩
  have hrank : Module.finrank ℚ (Submodule.span ℚ (Set.range (letterFrequency w))) = 1 := by
    rw [hrange]
    exact finrank_span_singleton (by norm_num)
  exact ⟨hbal, hrank⟩

end SharpnessWitnesses

end InfiniteWord
