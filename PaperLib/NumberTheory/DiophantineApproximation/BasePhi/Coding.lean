module

public import PaperLib.NumberTheory.DiophantineApproximation.BasePhi.Basic
public import PaperLib.NumberTheory.Beatty.Basic

import PaperLib.NumberTheory.DiophantineApproximation.BasePhi.Bergman
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Dekking's Four-Letter Coding and Golden-Ratio Beatty Characterizations

This module formalizes Allouche–Dekking generalized Beatty sequences `PaperLib.Beatty.genSeq`,
Dekking's four-letter coding `PaperLib.BasePhi.dekkingCoding` ($T : \mathbb{N} \to \{\mathrm{A},
\mathrm{B}, \mathrm{C}, \mathrm{D}\}$) of the Bergman representation around the radix point, the
absence of the forbidden central digit block $10\cdot 1$
(`PaperLib.BasePhi.not_one_and_neg_one_mem_bergmanRep`), the exact successor law
$T(N) = \mathrm{A} \iff T(N + 1) = \mathrm{B}$ for $N \ge 1$
(`PaperLib.BasePhi.dekkingCoding_eq_A_iff_succ_eq_B`), and the complete generalized Beatty
characterizations of types $\mathrm{A}, \mathrm{B}, \mathrm{C}, \mathrm{D}$ and central Bergman
digits $d_1, d_0, d_{-1}$ (Dekking 2020, Theorems 5.1–5.2 and Remarks 5.1, 5.4).

## Main declarations

- `PaperLib.Beatty.genSeq`: Allouche–Dekking generalized Beatty sequence
  $V_\alpha(p, q, r)(n) = p \lfloor n\alpha \rfloor + q n + r$.
- `PaperLib.BasePhi.DekkingLetter`, `PaperLib.BasePhi.dekkingCoding`: four-letter Bergman
  central-digit coding $T(N) \in \{\mathrm{A}, \mathrm{B}, \mathrm{C}, \mathrm{D}\}$.
- `PaperLib.BasePhi.not_one_and_neg_one_mem_bergmanRep`,
  `PaperLib.BasePhi.no_one_zero_dot_one_bergmanRep`:
  impossibility of $d_1 d_0 \cdot d_{-1} = 10\cdot 1$ in $\beta(N)$.
- `PaperLib.BasePhi.dekkingCoding_eq_A_iff_beatty`,
  `PaperLib.BasePhi.dekkingCoding_eq_B_iff_beatty`,
  `PaperLib.BasePhi.dekkingCoding_eq_C_iff_beatty`,
  `PaperLib.BasePhi.dekkingCoding_eq_D_iff_beatty`:
  exact generalized Beatty characterizations of $T(N) = \mathrm{A}, \mathrm{B}, \mathrm{C},
  \mathrm{D}$.
- `PaperLib.BasePhi.zero_mem_bergmanRep_iff_beatty`,
  `PaperLib.BasePhi.neg_one_mem_bergmanRep_iff_beatty`:
  exact generalized Beatty characterizations of $0 \in \beta(N)$ and $-1 \in \beta(N)$.
- `PaperLib.BasePhi.dekkingCoding_eq_A_iff_succ_eq_B`:
  $T(N) = \mathrm{A} \iff T(N + 1) = \mathrm{B}$ for $N \ge 1$.
-/

public section

open scoped goldenRatio

namespace PaperLib.Beatty

open _root_.Beatty

/-- The Allouche–Dekking generalized Beatty sequence $V_\alpha(p, q, r) : \mathbb{N} \to \mathbb{Z}$
associated with parameters $p, q, r \in \mathbb{Z}$ and slope $\alpha \in \mathbb{R}$, sending
$n \mapsto p \lfloor n \alpha \rfloor + q n + r$. -/
noncomputable def genSeq (p q r : ℤ) (α : ℝ) (n : ℕ) : ℤ :=
  p * ⌊(n : ℝ) * α⌋ + q * (n : ℤ) + r

/-- Definitional unfolding of `PaperLib.Beatty.genSeq`. -/
theorem genSeq_def (p q r : ℤ) (α : ℝ) (n : ℕ) :
    genSeq p q r α n = p * ⌊(n : ℝ) * α⌋ + q * (n : ℤ) + r := by
  rfl

@[simp, grind =]
theorem genSeq_zero (p q r : ℤ) (α : ℝ) : genSeq p q r α 0 = r := by
  simp [genSeq]

/-- Expresses `PaperLib.Beatty.genSeq` in terms of `Beatty.natSeq` when $0 \le \alpha$. -/
theorem genSeq_eq_natSeq {α : ℝ} (hα : 0 ≤ α) (p q r : ℤ) (n : ℕ) :
    genSeq p q r α n = p * (natSeq α n : ℤ) + q * (n : ℤ) + r := by
  rw [genSeq_def, natSeq_def, Int.natCast_floor_eq_floor (mul_nonneg n.cast_nonneg hα)]

end PaperLib.Beatty

namespace PaperLib.BasePhi

/-! ### Dekking's four-letter coding and central-digit invariance -/

/-- The four-letter alphabet $\{\mathrm{A}, \mathrm{B}, \mathrm{C}, \mathrm{D}\}$ coding natural
numbers by the central digits $(d_1, d_0, d_{-1})$ of their Bergman representation. -/
inductive DekkingLetter : Type
  /-- Type `A`: $d_1 d_0(N) = 10$. -/
  | A
  /-- Type `B`: $d_1 d_0 \cdot d_{-1}(N) = 00\cdot 0$. -/
  | B
  /-- Type `C`: $d_0(N) = 1$. -/
  | C
  /-- Type `D`: $d_1 d_0 \cdot d_{-1}(N) = 00\cdot 1$. -/
  | D
  deriving DecidableEq, Repr

/-- Dekking's central-digit coding $T : \mathbb{N} \to \{\mathrm{A}, \mathrm{B}, \mathrm{C},
\mathrm{D}\}$ of the Bergman representation $\beta(N)$. -/
noncomputable def dekkingCoding (N : ℕ) : DekkingLetter :=
  if 0 ∈ PaperLib.Nat.bergmanRep N then .C
  else if 1 ∈ PaperLib.Nat.bergmanRep N then .A
  else if -1 ∈ PaperLib.Nat.bergmanRep N then .D
  else .B

/-- Definitional unfolding of `PaperLib.BasePhi.dekkingCoding`. -/
theorem dekkingCoding_def (N : ℕ) :
    dekkingCoding N =
      if 0 ∈ PaperLib.Nat.bergmanRep N then .C
      else if 1 ∈ PaperLib.Nat.bergmanRep N then .A
      else if -1 ∈ PaperLib.Nat.bergmanRep N then .D
      else .B := by
  rfl

private lemma lucas_three : Nat.lucas 3 = 4 := by
  rw [show (3 : ℕ) = 1 + 2 by rfl, Nat.lucas_add_two, Nat.lucas_one, Nat.lucas_two]

private lemma lucas_four : Nat.lucas 4 = 7 := by
  rw [show (4 : ℕ) = 2 + 2 by rfl, Nat.lucas_add_two, Nat.lucas_two, lucas_three]

private lemma lucas_five : Nat.lucas 5 = 11 := by
  rw [show (5 : ℕ) = 3 + 2 by rfl, Nat.lucas_add_two, lucas_three, lucas_four]

private lemma lucas_mono_of_one_le {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) :
    Nat.lucas a ≤ Nat.lucas b := by
  rcases eq_or_lt_of_le hab with rfl | hlt
  · exact le_rfl
  · exact (Nat.lucas_strictMonoOn ha (le_trans ha hlt.le) hlt).le

private lemma add_two_le_lucas_add_two (k : ℕ) : k + 2 ≤ Nat.lucas (k + 2) := by
  induction k with
  | zero => change 2 ≤ Nat.lucas 2; rw [Nat.lucas_two]; decide
  | succ k ih =>
    have h1 : 1 ≤ Nat.lucas (k + 1) := Nat.one_le_lucas _
    have h2 : Nat.lucas (k + 3) = Nat.lucas (k + 1) + Nat.lucas (k + 2) := Nat.lucas_add_two (k + 1)
    change k + 3 ≤ Nat.lucas (k + 3); omega

private lemma bergmanLambda_partition_two_le (N : ℕ) (hN : 2 ≤ N) :
    (∃ n ≥ 1, N ∈ bergmanLambda (2 * n)) ∨ (∃ n : ℕ, N ∈ bergmanLambda (2 * n + 1)) := by
  classical
  have hex : ∃ m : ℕ, N < Nat.lucas m := by
    refine ⟨N + 3, ?_⟩
    have h := add_two_le_lucas_add_two (N + 1)
    rw [show N + 1 + 2 = N + 3 by omega] at h; omega
  set m := Nat.find hex
  have hm_hi : N < Nat.lucas m := Nat.find_spec hex
  have hm2 : 2 ≤ m := by
    by_contra hlt
    have hle : m ≤ 1 := by omega
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hle with h0 | h1
    · rw [h0, Nat.lucas_zero] at hm_hi; omega
    · rw [h1, Nat.lucas_one] at hm_hi; omega
  have hm_lo : Nat.lucas (m - 1) ≤ N := by
    have hnot := Nat.find_min hex (show m - 1 < m by omega); omega
  rcases Nat.even_or_odd' m with ⟨r, hr | hr⟩
  · have hr1 : 1 ≤ r := by omega
    rw [show m - 1 = 2 * r - 1 by omega] at hm_lo
    rw [hr] at hm_hi
    by_cases hEq : N = Nat.lucas (2 * r - 1)
    · rcases eq_or_ne r 1 with rfl | hr_ne1
      · rw [show 2 * 1 - 1 = 1 by decide, Nat.lucas_one] at hEq; omega
      · left; refine ⟨r - 1, by omega, ?_⟩
        rw [bergmanLambda_even (by omega), Set.mem_Icc, hEq,
          show 2 * (r - 1) + 1 = 2 * r - 1 by omega]
        exact ⟨lucas_mono_of_one_le (by omega) (by omega), le_rfl⟩
    · right; refine ⟨r - 1, ?_⟩
      rw [bergmanLambda_odd, Set.mem_Icc,
        show 2 * (r - 1) + 2 = 2 * r by omega, show 2 * (r - 1) + 1 = 2 * r - 1 by omega]
      omega
  · have hr1 : 1 ≤ r := by omega
    left; refine ⟨r, hr1, ?_⟩
    rw [bergmanLambda_even hr1, Set.mem_Icc]
    rw [show m - 1 = 2 * r by omega] at hm_lo
    rw [hr] at hm_hi; omega

private lemma central_mem_lucasEven {n : ℕ} (hn : 1 ≤ n) {i : ℤ} (hi : -1 ≤ i ∧ i ≤ 1) :
    i ∉ PaperLib.Nat.bergmanRep (Nat.lucas (2 * n)) := by
  rw [bergmanRep_lucasEven hn]
  simp only [Finset.mem_insert, Finset.mem_singleton]
  rintro (rfl | rfl) <;> omega

private lemma central_mem_lucasEven_add {n k : ℕ} (hn : 1 ≤ n) (hk1 : 1 ≤ k)
    (hk_le : k ≤ Nat.lucas (2 * n - 1)) {i : ℤ} (hi : -1 ≤ i ∧ i ≤ 1) :
    i ∈ PaperLib.Nat.bergmanRep (Nat.lucas (2 * n) + k) ↔ i ∈ PaperLib.Nat.bergmanRep k := by
  rw [bergmanRep_lucasEven_add hn hk1 hk_le]
  simp only [Finset.mem_insert]
  exact ⟨fun h ↦ by rcases h with rfl | rfl | hk <;> [omega; omega; exact hk],
    fun h ↦ Or.inr (Or.inr h)⟩

private lemma central_mem_I {n k : ℕ} (hn : 2 ≤ n) (hk1 : 1 ≤ k)
    (hk_lt : k < Nat.lucas (2 * n - 2)) {i : ℤ} (hi : -1 ≤ i ∧ i ≤ 1) :
    i ∈ PaperLib.Nat.bergmanRep (Nat.lucas (2 * n + 1) + k) ↔
      i ∈ PaperLib.Nat.bergmanRep (Nat.lucas (2 * n - 1) + k) := by
  rw [bergmanRep_I hn hk1 hk_lt]
  simp only [Finset.mem_union, Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro (⟨_, _, hm⟩ | rfl | rfl | rfl) <;> [exact hm; omega; omega; omega]
  · intro hm; exact Or.inl ⟨by omega, by omega, hm⟩

private lemma central_mem_J {n k : ℕ} (hn : 2 ≤ n) (hk_le : k ≤ Nat.lucas (2 * n - 3)) {i : ℤ}
    (hi : -1 ≤ i ∧ i ≤ 1) :
    i ∈ PaperLib.Nat.bergmanRep (Nat.lucas (2 * n + 1) + Nat.lucas (2 * n - 2) + k) ↔
      i ∈ PaperLib.Nat.bergmanRep (Nat.lucas (2 * n - 2) + k) := by
  rw [bergmanRep_J hn hk_le]
  simp only [Finset.mem_union, Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro (⟨_, hm⟩ | rfl | rfl | rfl) <;> [exact hm; omega; omega; omega]
  · intro hm; exact Or.inl ⟨by omega, hm⟩

private lemma central_mem_K {n k : ℕ} (hn : 2 ≤ n) (hk1 : 1 ≤ k)
    (hk_lt : k < Nat.lucas (2 * n - 2)) {i : ℤ} (hi : -1 ≤ i ∧ i ≤ 1) :
    i ∈ PaperLib.Nat.bergmanRep (Nat.lucas (2 * n + 1) + Nat.lucas (2 * n - 1) + k) ↔
      i ∈ PaperLib.Nat.bergmanRep (Nat.lucas (2 * n - 1) + k) := by
  rw [bergmanRep_K hn hk1 hk_lt]
  simp only [Finset.mem_union, Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro (⟨_, hm⟩ | rfl | rfl) <;> [exact hm; omega; omega]
  · intro hm; exact Or.inl ⟨by omega, hm⟩

/-- Recursive invariance of `dekkingCoding` across even Lucas intervals $\Lambda_{2n}$. -/
theorem dekkingCoding_lucasEven {n : ℕ} (hn : 1 ≤ n) :
    dekkingCoding (Nat.lucas (2 * n)) = .B := by
  have h0 := central_mem_lucasEven hn (i := 0) ⟨by decide, by decide⟩
  have h1 := central_mem_lucasEven hn (i := 1) ⟨by decide, by decide⟩
  have hm1 := central_mem_lucasEven hn (i := -1) ⟨by decide, by decide⟩
  simp [dekkingCoding_def, h0, h1, hm1]

/-- Recursive invariance of `dekkingCoding` across `L_{2n} + k` ($1 \le k \le L_{2n - 1}$). -/
theorem dekkingCoding_lucasEven_add {n k : ℕ} (hn : 1 ≤ n) (hk1 : 1 ≤ k)
    (hk_le : k ≤ Nat.lucas (2 * n - 1)) :
    dekkingCoding (Nat.lucas (2 * n) + k) = dekkingCoding k := by
  simp only [dekkingCoding_def,
    central_mem_lucasEven_add hn hk1 hk_le (i := 0) ⟨by decide, by decide⟩,
    central_mem_lucasEven_add hn hk1 hk_le (i := 1) ⟨by decide, by decide⟩,
    central_mem_lucasEven_add hn hk1 hk_le (i := -1) ⟨by decide, by decide⟩]

/-- Recursive invariance of `dekkingCoding` on $I_n^B$. -/
theorem dekkingCoding_I {n k : ℕ} (hn : 2 ≤ n) (hk1 : 1 ≤ k)
    (hk_lt : k < Nat.lucas (2 * n - 2)) :
    dekkingCoding (Nat.lucas (2 * n + 1) + k) =
      dekkingCoding (Nat.lucas (2 * n - 1) + k) := by
  simp only [dekkingCoding_def,
    central_mem_I hn hk1 hk_lt (i := 0) ⟨by decide, by decide⟩,
    central_mem_I hn hk1 hk_lt (i := 1) ⟨by decide, by decide⟩,
    central_mem_I hn hk1 hk_lt (i := -1) ⟨by decide, by decide⟩]

/-- Recursive invariance of `dekkingCoding` on $J_n^B$. -/
theorem dekkingCoding_J {n k : ℕ} (hn : 2 ≤ n) (hk_le : k ≤ Nat.lucas (2 * n - 3)) :
    dekkingCoding (Nat.lucas (2 * n + 1) + Nat.lucas (2 * n - 2) + k) =
      dekkingCoding (Nat.lucas (2 * n - 2) + k) := by
  simp only [dekkingCoding_def,
    central_mem_J hn hk_le (i := 0) ⟨by decide, by decide⟩,
    central_mem_J hn hk_le (i := 1) ⟨by decide, by decide⟩,
    central_mem_J hn hk_le (i := -1) ⟨by decide, by decide⟩]

/-- Recursive invariance of `dekkingCoding` on $K_n^B$. -/
theorem dekkingCoding_K {n k : ℕ} (hn : 2 ≤ n) (hk1 : 1 ≤ k)
    (hk_lt : k < Nat.lucas (2 * n - 2)) :
    dekkingCoding (Nat.lucas (2 * n + 1) + Nat.lucas (2 * n - 1) + k) =
      dekkingCoding (Nat.lucas (2 * n - 1) + k) := by
  simp only [dekkingCoding_def,
    central_mem_K hn hk1 hk_lt (i := 0) ⟨by decide, by decide⟩,
    central_mem_K hn hk1 hk_lt (i := 1) ⟨by decide, by decide⟩,
    central_mem_K hn hk1 hk_lt (i := -1) ⟨by decide, by decide⟩]

/-- **Impossibility of simultaneous exponents $1$ and $-1$ in $\beta(N)$** (Dekking 2020,
Remark 5.4): no natural number has both $1 \in \beta(N)$ and $-1 \in \beta(N)$. -/
theorem not_one_and_neg_one_mem_bergmanRep (N : ℕ) :
    ¬ (1 ∈ PaperLib.Nat.bergmanRep N ∧ -1 ∈ PaperLib.Nat.bergmanRep N) := by
  induction N using Nat.strongRecOn with
  | ind N ih =>
    have hs := (⟨PaperLib.Nat.bergmanRep_zero, PaperLib.Nat.bergmanRep_one,
      PaperLib.Nat.bergmanRep_two, PaperLib.Nat.bergmanRep_three, PaperLib.Nat.bergmanRep_four,
      PaperLib.Nat.bergmanRep_five, PaperLib.Nat.bergmanRep_six⟩ :
      PaperLib.Nat.bergmanRep 0 = ∅ ∧ PaperLib.Nat.bergmanRep 1 = {0} ∧
        PaperLib.Nat.bergmanRep 2 = {1, -2} ∧ PaperLib.Nat.bergmanRep 3 = {2, -2} ∧
        PaperLib.Nat.bergmanRep 4 = {2, 0, -2} ∧ PaperLib.Nat.bergmanRep 5 = {3, -1, -4} ∧
        PaperLib.Nat.bergmanRep 6 = {3, 1, -4})
    by_cases hN6 : N ≤ 6
    · interval_cases N
      · rw [hs.1]; decide
      · rw [hs.2.1]; decide
      · rw [hs.2.2.1]; decide
      · rw [hs.2.2.2.1]; decide
      · rw [hs.2.2.2.2.1]; decide
      · rw [hs.2.2.2.2.2.1]; decide
      · rw [hs.2.2.2.2.2.2]; decide
    · rcases bergmanLambda_partition_two_le N (by omega) with ⟨n, hn1, hmem⟩ | ⟨n, hmem⟩
      · rw [bergmanLambda_even hn1, Set.mem_Icc] at hmem
        have hstep := (Nat.lucas_add_two (2 * n - 1)).symm
        rw [show 2 * n - 1 + 1 = 2 * n by omega, show 2 * n - 1 + 2 = 2 * n + 1 by omega] at hstep
        by_cases hEq : N = Nat.lucas (2 * n)
        · rw [hEq]; rintro ⟨h1, _⟩
          exact central_mem_lucasEven hn1 ⟨by decide, by decide⟩ h1
        · let k := N - Nat.lucas (2 * n)
          have hNeq : N = Nat.lucas (2 * n) + k := by omega
          rw [hNeq, central_mem_lucasEven_add hn1 (by omega) (by omega) ⟨by decide, by decide⟩,
            central_mem_lucasEven_add hn1 (by omega) (by omega) ⟨by decide, by decide⟩]
          exact ih k (by have := Nat.lucas_pos (2 * n); omega)
      · have hn2 : 2 ≤ n := by
          by_contra hlt
          have hn1 : n ≤ 1 := by omega
          interval_cases n
          · rw [bergmanLambda_odd, Set.mem_Icc, Nat.lucas_one, Nat.lucas_two] at hmem; omega
          · rw [bergmanLambda_odd, Set.mem_Icc, lucas_three, lucas_four] at hmem; omega
        rw [bergmanLambda_odd, Set.mem_Icc] at hmem
        have hsub0 : Nat.lucas (2 * n - 3) + Nat.lucas (2 * n - 2) = Nat.lucas (2 * n - 1) := by
          have h := (Nat.lucas_add_two (2 * n - 3)).symm
          rwa [show 2 * n - 3 + 1 = 2 * n - 2 by omega,
            show 2 * n - 3 + 2 = 2 * n - 1 by omega] at h
        have hsub1 : Nat.lucas (2 * n - 2) + Nat.lucas (2 * n - 1) = Nat.lucas (2 * n) := by
          have h := (Nat.lucas_add_two (2 * n - 2)).symm
          rwa [show 2 * n - 2 + 1 = 2 * n - 1 by omega,
            show 2 * n - 2 + 2 = 2 * n by omega] at h
        have hsub2 : Nat.lucas (2 * n - 1) + Nat.lucas (2 * n) = Nat.lucas (2 * n + 1) := by
          have h := (Nat.lucas_add_two (2 * n - 1)).symm
          rwa [show 2 * n - 1 + 1 = 2 * n by omega,
            show 2 * n - 1 + 2 = 2 * n + 1 by omega] at h
        have hsub3 : Nat.lucas (2 * n) + Nat.lucas (2 * n + 1) = Nat.lucas (2 * n + 2) :=
          (Nat.lucas_add_two (2 * n)).symm
        let k := N - Nat.lucas (2 * n + 1)
        by_cases hkI : k < Nat.lucas (2 * n - 2)
        · have hNeq : N = Nat.lucas (2 * n + 1) + k := by omega
          rw [hNeq, central_mem_I hn2 (by omega) hkI ⟨by decide, by decide⟩,
            central_mem_I hn2 (by omega) hkI ⟨by decide, by decide⟩]
          exact ih (Nat.lucas (2 * n - 1) + k) (by omega)
        · by_cases hkJ : k ≤ Nat.lucas (2 * n - 1)
          · let k' := k - Nat.lucas (2 * n - 2)
            have hNeq : N = Nat.lucas (2 * n + 1) + Nat.lucas (2 * n - 2) + k' := by omega
            rw [hNeq, central_mem_J hn2 (by omega) ⟨by decide, by decide⟩,
              central_mem_J hn2 (by omega) ⟨by decide, by decide⟩]
            exact ih (Nat.lucas (2 * n - 2) + k') (by omega)
          · let k' := k - Nat.lucas (2 * n - 1)
            have hNeq : N = Nat.lucas (2 * n + 1) + Nat.lucas (2 * n - 1) + k' := by omega
            rw [hNeq, central_mem_K hn2 (by omega) (by omega) ⟨by decide, by decide⟩,
              central_mem_K hn2 (by omega) (by omega) ⟨by decide, by decide⟩]
            exact ih (Nat.lucas (2 * n - 1) + k') (by omega)

/-- **Forbidden central block $10\cdot 1$** (Dekking 2020, Remark 5.4): no Bergman representation
satisfies $d_1(N) = 1$, $d_0(N) = 0$, and $d_{-1}(N) = 1$. -/
theorem no_one_zero_dot_one_bergmanRep (N : ℕ) :
    ¬ (1 ∈ PaperLib.Nat.bergmanRep N ∧ 0 ∉ PaperLib.Nat.bergmanRep N ∧
      -1 ∈ PaperLib.Nat.bergmanRep N) :=
  fun ⟨h1, _, hm1⟩ ↦ not_one_and_neg_one_mem_bergmanRep N ⟨h1, hm1⟩

/-- Exact digit characterization of $T(N) = \mathrm{A}$. -/
@[simp, grind =]
theorem dekkingCoding_eq_A_iff {N : ℕ} :
    dekkingCoding N = .A ↔ 1 ∈ PaperLib.Nat.bergmanRep N := by
  rw [dekkingCoding_def]
  have hadj := isBergman_iff.mp (PaperLib.Nat.isBergman_bergmanRep N)
  constructor
  · split_ifs with h0 h1 hm1 <;> simp_all
  · intro h1
    have h0 : 0 ∉ PaperLib.Nat.bergmanRep N := fun h0 ↦ hadj 0 h0 (by simpa using h1)
    simp [h0, h1]

/-- Exact digit characterization of $T(N) = \mathrm{B}$ ($d_1 d_0 \cdot d_{-1} = 00\cdot 0$). -/
@[grind =]
theorem dekkingCoding_eq_B_iff {N : ℕ} :
    dekkingCoding N = .B ↔
      1 ∉ PaperLib.Nat.bergmanRep N ∧ 0 ∉ PaperLib.Nat.bergmanRep N ∧
        -1 ∉ PaperLib.Nat.bergmanRep N := by
  rw [dekkingCoding_def]
  split_ifs with h0 h1 hm1 <;> simp_all

/-- Exact digit characterization of $T(N) = \mathrm{C}$ ($d_0 = 1$). -/
@[simp, grind =]
theorem dekkingCoding_eq_C_iff {N : ℕ} :
    dekkingCoding N = .C ↔ 0 ∈ PaperLib.Nat.bergmanRep N := by
  rw [dekkingCoding_def]
  split_ifs with h0 h1 hm1 <;> simp_all

/-- Exact digit characterization of $T(N) = \mathrm{D}$ ($d_1 d_0 \cdot d_{-1} = 00\cdot 1$,
equivalently $-1 \in \beta(N)$). -/
@[simp, grind =]
theorem dekkingCoding_eq_D_iff {N : ℕ} :
    dekkingCoding N = .D ↔ -1 ∈ PaperLib.Nat.bergmanRep N := by
  rw [dekkingCoding_def]
  have hadj := isBergman_iff.mp (PaperLib.Nat.isBergman_bergmanRep N)
  have hno := not_one_and_neg_one_mem_bergmanRep N
  constructor
  · split_ifs with h0 h1 hm1 <;> simp_all
  · intro hm1
    have h0 : 0 ∉ PaperLib.Nat.bergmanRep N := fun h0 ↦ hadj (-1) hm1 (by simpa using h0)
    have h1 : 1 ∉ PaperLib.Nat.bergmanRep N := fun h1 ↦ hno ⟨h1, hm1⟩
    simp [h0, h1, hm1]

/-! ### Four-way golden-ratio Beatty partition and norm bounds -/

private noncomputable def seqA (m : ℕ) : ℕ :=
  Beatty.natSeq φ m + 2 * m - 1

private noncomputable def seqB (m : ℕ) : ℕ :=
  Beatty.natSeq φ m + 2 * m

private noncomputable def seqC (m : ℕ) : ℕ :=
  Beatty.natSeq φ m + 2 * m + 1

private noncomputable def seqD (r : ℕ) : ℕ :=
  3 * Beatty.natSeq φ r + r + 1

private lemma natSeq_phi_pos {m : ℕ} (hm : 1 ≤ m) : 1 ≤ Beatty.natSeq φ m :=
  Beatty.natSeq_pos Real.one_lt_goldenRatio.le hm

private lemma irrational_phi : Irrational φ := by
  rw [← Beatty.fraenkelAlpha_one]
  exact Beatty.irrational_fraenkelAlpha le_rfl

private lemma mul_phi_ne_natCast {m : ℕ} (hm : 1 ≤ m) (a : ℕ) : (m : ℝ) * φ ≠ (a : ℝ) := by
  intro h
  have hm0 : (m : ℝ) ≠ 0 := by positivity
  have hrat : φ = ((a : ℚ) / (m : ℚ) : ℚ) := by
    push_cast
    rw [eq_div_iff hm0, mul_comm, h]
  exact irrational_phi ⟨(a : ℚ) / (m : ℚ), hrat.symm⟩

private lemma natSeq_phi_bounds {m : ℕ} (hm : 1 ≤ m) :
    (Beatty.natSeq φ m : ℝ) < (m : ℝ) * φ ∧
      (m : ℝ) * φ < (Beatty.natSeq φ m : ℝ) + 1 := by
  have hnn : 0 ≤ (m : ℝ) * φ := mul_nonneg m.cast_nonneg Real.goldenRatio_pos.le
  rw [Beatty.natSeq_def]
  refine ⟨lt_of_le_of_ne (Nat.floor_le hnn) (Ne.symm (mul_phi_ne_natCast hm _)),
    Nat.lt_floor_add_one _⟩

private lemma natSeq_phi_comp_phi {r : ℕ} (hr : 1 ≤ r) :
    Beatty.natSeq φ (Beatty.natSeq φ r) = Beatty.natSeq φ r + r - 1 ∧
      Beatty.natSeq φ (Beatty.natSeq φ r + 1) = Beatty.natSeq φ r + r + 1 := by
  set k := Beatty.natSeq φ r
  have hk1 : 1 ≤ k := natSeq_phi_pos hr
  obtain ⟨hlo, hhi⟩ := natSeq_phi_bounds hr
  have hsq : φ ^ 2 = φ + 1 := Real.goldenRatio_sq
  have h1lt : 1 < φ := Real.one_lt_goldenRatio
  have hlt2 : φ < 2 := by
    have _h2 : φ ^ 2 < 4 := by
      nlinarith [Real.goldenRatio_pos,
        show (Real.sqrt 5) ^ 2 = 5 from Real.sq_sqrt (by norm_num),
        show φ = (1 + Real.sqrt 5) / 2 from rfl]
    nlinarith
  set δ := (r : ℝ) * φ - (k : ℝ)
  have hδ0 : 0 < δ := by linarith
  have hδ1 : δ < 1 := by linarith
  have hkφ : (k : ℝ) * φ = (k : ℝ) + (r : ℝ) - δ * (φ - 1) := by
    have hrφ : (k : ℝ) = (r : ℝ) * φ - δ := by ring
    calc
      (k : ℝ) * φ = ((r : ℝ) * φ - δ) * φ := by rw [hrφ]
      _ = (r : ℝ) * φ ^ 2 - δ * φ := by ring
      _ = (r : ℝ) * (φ + 1) - δ * φ := by rw [hsq]
      _ = ((r : ℝ) * φ - δ) + (r : ℝ) - δ * (φ - 1) := by ring
      _ = (k : ℝ) + (r : ℝ) - δ * (φ - 1) := by rw [← hrφ]
  have hprod_pos : 0 < δ * (φ - 1) := mul_pos hδ0 (by linarith)
  have hprod_lt_phi : δ * (φ - 1) < φ - 1 := by
    simpa only [one_mul] using mul_lt_mul_of_pos_right hδ1 (show 0 < φ - 1 by linarith)
  refine ⟨?_, ?_⟩
  · rw [Beatty.natSeq_def, Nat.floor_eq_iff (mul_nonneg k.cast_nonneg Real.goldenRatio_pos.le)]
    have hcast : ((k + r - 1 : ℕ) : ℝ) = (k : ℝ) + (r : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_one]
    rw [hcast, hkφ]
    exact ⟨by linarith, by linarith⟩
  · rw [Beatty.natSeq_def,
      Nat.floor_eq_iff (mul_nonneg (k + 1).cast_nonneg Real.goldenRatio_pos.le)]
    push_cast
    rw [add_mul, one_mul, hkφ]
    exact ⟨by linarith, by linarith⟩

private lemma natSeq_phi_comp_phiSq {r : ℕ} (hr : 1 ≤ r) :
    Beatty.natSeq φ (Beatty.natSeq φ r + r) = 2 * Beatty.natSeq φ r + r ∧
      Beatty.natSeq φ (Beatty.natSeq φ r + r + 1) = 2 * Beatty.natSeq φ r + r + 1 := by
  set k := Beatty.natSeq φ r
  obtain ⟨hlo, hhi⟩ := natSeq_phi_bounds hr
  have hsq : φ ^ 2 = φ + 1 := Real.goldenRatio_sq
  have h1lt : 1 < φ := Real.one_lt_goldenRatio
  have hlt2 : φ < 2 := by
    have _h2 : φ ^ 2 < 4 := by
      nlinarith [Real.goldenRatio_pos,
        show (Real.sqrt 5) ^ 2 = 5 from Real.sq_sqrt (by norm_num),
        show φ = (1 + Real.sqrt 5) / 2 from rfl]
    nlinarith
  set δ := (r : ℝ) * φ - (k : ℝ)
  have hδ0 : 0 < δ := by linarith
  have hδ1 : δ < 1 := by linarith
  have hmφ : ((k + r : ℕ) : ℝ) * φ = 2 * (k : ℝ) + (r : ℝ) + δ * (2 - φ) := by
    have hrφ : (k : ℝ) = (r : ℝ) * φ - δ := by ring
    push_cast
    calc
      ((k : ℝ) + (r : ℝ)) * φ = ((r : ℝ) * φ - δ + (r : ℝ)) * φ := by rw [hrφ]
      _ = (r : ℝ) * φ ^ 2 + (r : ℝ) * φ - δ * φ := by ring
      _ = (r : ℝ) * (φ + 1) + (r : ℝ) * φ - δ * φ := by rw [hsq]
      _ = 2 * ((r : ℝ) * φ - δ) + (r : ℝ) + δ * (2 - φ) := by ring
      _ = 2 * (k : ℝ) + (r : ℝ) + δ * (2 - φ) := by rw [← hrφ]
  have hprod_pos : 0 < δ * (2 - φ) := mul_pos hδ0 (by linarith)
  have hprod_lt : δ * (2 - φ) < 2 - φ := by
    simpa only [one_mul] using mul_lt_mul_of_pos_right hδ1 (show 0 < 2 - φ by linarith)
  refine ⟨?_, ?_⟩
  · rw [Beatty.natSeq_def,
      Nat.floor_eq_iff (mul_nonneg (k + r).cast_nonneg Real.goldenRatio_pos.le)]
    rw [hmφ]; push_cast
    exact ⟨by linarith, by linarith⟩
  · rw [Beatty.natSeq_def,
      Nat.floor_eq_iff (mul_nonneg (k + r + 1).cast_nonneg Real.goldenRatio_pos.le)]
    have hstep : ((k + r + 1 : ℕ) : ℝ) * φ = ((k + r : ℕ) : ℝ) * φ + φ := by
      push_cast; ring
    rw [hstep, hmφ]; push_cast
    exact ⟨by linarith, by linarith⟩

private lemma seqC_step (m : ℕ) :
    (seqC (m + 1) = seqC m + 3 ∧ ∀ r ≥ 1, Beatty.natSeq φ r ≠ m) ∨
      ∃ r ≥ 1, Beatty.natSeq φ r = m ∧ seqC (m + 1) = seqC m + 4 ∧ seqD r = seqC m + 1 := by
  rcases eq_or_ne m 0 with rfl | hm0
  · left
    have h0 : Beatty.natSeq φ 0 = 0 := Beatty.natSeq_zero φ
    have h1 : Beatty.natSeq φ 1 = 1 := by
      rw [← Beatty.fraenkelAlpha_one]
      exact Beatty.natSeq_fraenkelAlpha_one_values.2.1
    refine ⟨?_, fun r hr h ↦ by have := natSeq_phi_pos hr; omega⟩
    dsimp [seqC]; rw [h0, h1]
  · have hrs := Beatty.holderConjugate_fraenkel 1
    have hirr := Beatty.irrational_fraenkelAlpha (le_refl 1)
    have hcov : m ∈ Beatty.natSeq (Beatty.fraenkelAlpha 1) '' Set.Ioi 0 ∪
        Beatty.natSeq (Beatty.fraenkelBeta 1) '' Set.Ioi 0 := by
      rw [Beatty.natSeq_pos_union hrs hirr]
      exact Nat.pos_of_ne_zero hm0
    have hdisj := Beatty.disjoint_natSeq_pos hrs hirr
    rcases hcov with ⟨r, hr0, hrm⟩ | ⟨r, hr0, hrm⟩
    · right
      rw [Set.mem_Ioi] at hr0
      have hrm' := hrm
      rw [Beatty.fraenkelAlpha_one] at hrm'
      obtain ⟨h1, h2⟩ := natSeq_phi_comp_phi hr0
      refine ⟨r, hr0, hrm', ?_, ?_⟩
      · rw [← hrm']; dsimp [seqC]
        rw [h1, h2]; have := natSeq_phi_pos hr0; omega
      · rw [← hrm']; dsimp [seqD, seqC]
        rw [h1]; have := natSeq_phi_pos hr0; omega
    · left
      rw [Set.mem_Ioi] at hr0
      have hrm' : Beatty.natSeq φ r + r = m := by
        have hb := Beatty.natSeq_fraenkelBeta 1 r
        rw [Beatty.fraenkelAlpha_one, one_mul] at hb
        omega
      obtain ⟨h1, h2⟩ := natSeq_phi_comp_phiSq hr0
      refine ⟨?_, fun r' hr' h' ↦ ?_⟩
      · rw [← hrm']; dsimp [seqC]
        rw [h1, h2]; omega
      · rw [← Beatty.fraenkelAlpha_one] at h'
        exact Set.disjoint_left.mp hdisj ⟨r', hr', h'⟩ ⟨r, hr0, hrm⟩

private lemma seqC_strictMono : StrictMono seqC :=
  strictMono_nat_of_lt_succ fun m ↦ by
    rcases seqC_step m with ⟨h, _⟩ | ⟨_, _, _, h, _⟩ <;> omega

private lemma seqA_B_C_rel {m : ℕ} (hm : 1 ≤ m) :
    seqA m + 2 = seqC m ∧ seqB m + 1 = seqC m ∧ seqC (m - 1) < seqA m := by
  have hp := natSeq_phi_pos hm
  have ha : seqA m + 2 = seqC m := by dsimp [seqA, seqC]; omega
  have hstep := seqC_step (m - 1)
  rw [show m - 1 + 1 = m by omega] at hstep
  refine ⟨ha, rfl, ?_⟩
  rcases hstep with ⟨h, _⟩ | ⟨_, _, _, h, _⟩ <;> omega

private noncomputable def beattyCoding (N : ℕ) : DekkingLetter :=
  @ite _ (∃ m ≥ 1, N = seqA m) (Classical.dec _) .A
    (@ite _ (∃ m ≥ 1, N = seqB m) (Classical.dec _) .B
      (@ite _ (∃ m : ℕ, N = seqC m) (Classical.dec _) .C .D))

private lemma beattyCoding_congr {M u : ℕ}
    (hA : (∃ m ≥ 1, M = seqA m) ↔ (∃ m ≥ 1, u = seqA m))
    (hB : (∃ m ≥ 1, M = seqB m) ↔ (∃ m ≥ 1, u = seqB m))
    (hC : (∃ m : ℕ, M = seqC m) ↔ (∃ m : ℕ, u = seqC m)) :
    beattyCoding M = beattyCoding u := by
  dsimp only [beattyCoding]
  rw [propext hA, propext hB, propext hC]

private lemma beatty_partition {N : ℕ} (hN : 1 ≤ N) :
    ((∃ m ≥ 1, N = seqA m) ∧ ¬ (∃ m ≥ 1, N = seqB m) ∧ ¬ (∃ m, N = seqC m) ∧
        ¬ (∃ r ≥ 1, N = seqD r)) ∨
      (¬ (∃ m ≥ 1, N = seqA m) ∧ (∃ m ≥ 1, N = seqB m) ∧ ¬ (∃ m, N = seqC m) ∧
        ¬ (∃ r ≥ 1, N = seqD r)) ∨
      (¬ (∃ m ≥ 1, N = seqA m) ∧ ¬ (∃ m ≥ 1, N = seqB m) ∧ (∃ m, N = seqC m) ∧
        ¬ (∃ r ≥ 1, N = seqD r)) ∨
      (¬ (∃ m ≥ 1, N = seqA m) ∧ ¬ (∃ m ≥ 1, N = seqB m) ∧ ¬ (∃ m, N = seqC m) ∧
        (∃ r ≥ 1, N = seqD r)) := by
  classical
  have hex : ∃ m : ℕ, N ≤ seqC m := ⟨N, by dsimp [seqC]; omega⟩
  set m := Nat.find hex
  have hm_le : N ≤ seqC m := Nat.find_spec hex
  have hdisj_AB : ∀ k₁ ≥ 1, ∀ k₂ ≥ 1, seqA k₁ ≠ seqB k₂ := by
    intro k₁ hk₁ k₂ hk₂ heq
    obtain ⟨ha1, hb1, hc1⟩ := seqA_B_C_rel hk₁
    obtain ⟨ha2, hb2, hc2⟩ := seqA_B_C_rel hk₂
    rcases lt_trichotomy k₁ k₂ with hlt | rfl | hgt
    · have := seqC_strictMono.monotone (show k₁ ≤ k₂ - 1 by omega); omega
    · omega
    · have := seqC_strictMono.monotone (show k₂ ≤ k₁ - 1 by omega); omega
  have hdisj_AC : ∀ k₁ ≥ 1, ∀ k₂, seqA k₁ ≠ seqC k₂ := by
    intro k₁ hk₁ k₂ heq
    obtain ⟨ha1, _, hc1⟩ := seqA_B_C_rel hk₁
    rcases lt_or_ge k₂ k₁ with hlt | hge
    · have := seqC_strictMono.monotone (show k₂ ≤ k₁ - 1 by omega); omega
    · have := seqC_strictMono.monotone hge; omega
  have hdisj_BC : ∀ k₁ ≥ 1, ∀ k₂, seqB k₁ ≠ seqC k₂ := by
    intro k₁ hk₁ k₂ heq
    obtain ⟨_, hb1, hc1⟩ := seqA_B_C_rel hk₁
    rcases lt_or_ge k₂ k₁ with hlt | hge
    · have := seqC_strictMono.monotone (show k₂ ≤ k₁ - 1 by omega); omega
    · have := seqC_strictMono.monotone hge; omega
  have hdisj_D : ∀ r ≥ 1, (∀ k ≥ 1, seqD r ≠ seqA k) ∧ (∀ k ≥ 1, seqD r ≠ seqB k) ∧
      (∀ k, seqD r ≠ seqC k) := by
    intro r hr
    set m₀ := Beatty.natSeq φ r
    have hm₀_pos : 1 ≤ m₀ := natSeq_phi_pos hr
    rcases seqC_step m₀ with ⟨_, hno⟩ | ⟨r', _, hr'eq, hc_step, hd_eq⟩
    · exact False.elim (hno r hr rfl)
    · have hrr' : r' = r :=
        (Beatty.natSeq_injective Real.one_lt_goldenRatio) hr'eq
      subst hrr'
      refine ⟨fun k hk heq ↦ ?_, fun k hk heq ↦ ?_, fun k heq ↦ ?_⟩
      · obtain ⟨hak, _, _⟩ := seqA_B_C_rel hk
        rcases le_or_gt k m₀ with hle | hgt
        · have := seqC_strictMono.monotone hle; omega
        · have := seqC_strictMono.monotone (show m₀ + 1 ≤ k by omega); omega
      · obtain ⟨_, hbk, _⟩ := seqA_B_C_rel hk
        rcases le_or_gt k m₀ with hle | hgt
        · have := seqC_strictMono.monotone hle; omega
        · have := seqC_strictMono.monotone (show m₀ + 1 ≤ k by omega); omega
      · rcases le_or_gt k m₀ with hle | hgt
        · have := seqC_strictMono.monotone hle; omega
        · have := seqC_strictMono.monotone (show m₀ + 1 ≤ k by omega); omega
  rcases eq_or_ne m 0 with h0 | hm_pos
  · have hc0 : seqC 0 = 1 := by dsimp [seqC]; rw [Beatty.natSeq_zero]
    rw [h0, hc0] at hm_le
    have hN1 : N = seqC 0 := by omega
    right; right; left
    exact ⟨fun ⟨k, hk, hk'⟩ ↦ hdisj_AC k hk 0 (hk'.symm.trans hN1),
      fun ⟨k, hk, hk'⟩ ↦ hdisj_BC k hk 0 (hk'.symm.trans hN1),
      ⟨0, hN1⟩,
      fun ⟨r, hr, hr'⟩ ↦ (hdisj_D r hr).2.2 0 (hr'.symm.trans hN1)⟩
  · have hm1 : 1 ≤ m := by omega
    have hm_gt : seqC (m - 1) < N := not_le.mp (Nat.find_min hex (by omega))
    obtain ⟨ha, hb, _⟩ := seqA_B_C_rel hm1
    have hstep := seqC_step (m - 1)
    rw [show m - 1 + 1 = m by omega] at hstep
    by_cases hC : N = seqC m
    · right; right; left
      exact ⟨fun ⟨k, hk, hk'⟩ ↦ hdisj_AC k hk m (hk'.symm.trans hC),
        fun ⟨k, hk, hk'⟩ ↦ hdisj_BC k hk m (hk'.symm.trans hC),
        ⟨m, hC⟩,
        fun ⟨r, hr, hr'⟩ ↦ (hdisj_D r hr).2.2 m (hr'.symm.trans hC)⟩
    · by_cases hB : N = seqB m
      · right; left
        exact ⟨fun ⟨k, hk, hk'⟩ ↦ hdisj_AB k hk m hm1 (hk'.symm.trans hB),
          ⟨m, hm1, hB⟩,
          fun ⟨k, hk'⟩ ↦ hdisj_BC m hm1 k (hB.symm.trans hk'),
          fun ⟨r, hr, hr'⟩ ↦ (hdisj_D r hr).2.1 m hm1 (hr'.symm.trans hB)⟩
      · by_cases hA : N = seqA m
        · left
          exact ⟨⟨m, hm1, hA⟩,
            fun ⟨k, hk, hk'⟩ ↦ hdisj_AB m hm1 k hk (hA.symm.trans hk'),
            fun ⟨k, hk'⟩ ↦ hdisj_AC m hm1 k (hA.symm.trans hk'),
            fun ⟨r, hr, hr'⟩ ↦ (hdisj_D r hr).1 m hm1 (hr'.symm.trans hA)⟩
        · have hN_lt_A : N < seqA m := by
            have hneC : N ≠ seqC m := hC
            have hneB : N ≠ seqB m := hB
            have hneA : N ≠ seqA m := hA
            omega
          rcases hstep with ⟨h3, _⟩ | ⟨r, hr, _, h4, hd⟩
          · exfalso
            omega
          · have hD : N = seqD r := by omega
            right; right; right
            exact ⟨fun ⟨k, hk, hk'⟩ ↦ (hdisj_D r hr).1 k hk (hD.symm.trans hk'),
              fun ⟨k, hk, hk'⟩ ↦ (hdisj_D r hr).2.1 k hk (hD.symm.trans hk'),
              fun ⟨k, hk'⟩ ↦ (hdisj_D r hr).2.2 k (hD.symm.trans hk'),
              ⟨r, hr, hD⟩⟩

private lemma beattyCoding_eq_iff {N : ℕ} (hN : 1 ≤ N) :
    (beattyCoding N = .A ↔ ∃ m ≥ 1, N = seqA m) ∧
      (beattyCoding N = .B ↔ ∃ m ≥ 1, N = seqB m) ∧
      (beattyCoding N = .C ↔ ∃ m : ℕ, N = seqC m) ∧
      (beattyCoding N = .D ↔ ∃ r ≥ 1, N = seqD r) := by
  dsimp only [beattyCoding]
  rcases beatty_partition hN with ⟨hA, hB, hC, hD⟩ | ⟨hA, hB, hC, hD⟩ |
    ⟨hA, hB, hC, hD⟩ | ⟨hA, hB, hC, hD⟩ <;> simp [hA, hB, hC, hD]

/-! ### Diophantine norm bounds and Fibonacci–Lucas shifts of `beattyCoding` -/

private lemma fib_mul_goldenRatio (k : ℕ) :
    (Nat.fib k : ℝ) * φ = (Nat.fib (k + 1) : ℝ) - ψ ^ k := by
  induction k using Nat.twoStepInduction with
  | zero => simp
  | one =>
    change (Nat.fib 1 : ℝ) * φ = (Nat.fib 2 : ℝ) - ψ ^ 1
    simp only [Nat.fib_one, Nat.fib_two, Nat.cast_one, one_mul, pow_one]
    linarith [Real.goldenRatio_add_goldenConj]
  | more k ih0 ih1 =>
    have hf1 : (Nat.fib (k + 2) : ℝ) = Nat.fib k + Nat.fib (k + 1) := by
      exact_mod_cast Nat.fib_add_two (n := k)
    have hf2 : (Nat.fib (k + 3) : ℝ) = Nat.fib (k + 1) + Nat.fib (k + 2) := by
      exact_mod_cast Nat.fib_add_two (n := k + 1)
    have hψ : ψ ^ (k + 2) = ψ ^ k + ψ ^ (k + 1) := by
      calc
        ψ ^ (k + 2) = ψ ^ k * ψ ^ 2 := by ring
        _ = ψ ^ k * (ψ + 1) := by rw [Real.goldenConj_sq]
        _ = ψ ^ k + ψ ^ (k + 1) := by ring
    change (Nat.fib (k + 2) : ℝ) * φ = (Nat.fib (k + 3) : ℝ) - ψ ^ (k + 2)
    rw [hf1, hf2, hψ, add_mul, ih0, ih1]
    ring

private lemma fib_succ_add_mul_inv_phi (k : ℕ) :
    (Nat.fib (k + 1) : ℝ) + (Nat.fib k : ℝ) * φ⁻¹ = φ ^ k := by
  have hpow : ∀ j : ℕ, (Nat.fib (j + 1) : ℝ) * φ + (Nat.fib j : ℝ) = φ ^ (j + 1) := by
    intro j
    induction j using Nat.twoStepInduction with
    | zero => simp
    | one =>
      change (Nat.fib 2 : ℝ) * φ + (Nat.fib 1 : ℝ) = φ ^ 2
      simp only [Nat.fib_two, Nat.fib_one, Nat.cast_one, one_mul]
      exact Real.goldenRatio_sq.symm
    | more j ih0 ih1 =>
      have hf1 : (Nat.fib (j + 2) : ℝ) = Nat.fib j + Nat.fib (j + 1) := by
        exact_mod_cast Nat.fib_add_two (n := j)
      have hf2 : (Nat.fib (j + 3) : ℝ) = Nat.fib (j + 1) + Nat.fib (j + 2) := by
        exact_mod_cast Nat.fib_add_two (n := j + 1)
      have hφ : φ ^ (j + 3) = φ ^ (j + 1) + φ ^ (j + 2) := by
        calc
          φ ^ (j + 3) = φ ^ (j + 1) * φ ^ 2 := by ring
          _ = φ ^ (j + 1) * (φ + 1) := by rw [Real.goldenRatio_sq]
          _ = φ ^ (j + 1) + φ ^ (j + 2) := by ring
      change (Nat.fib (j + 2) : ℝ) * φ + (Nat.fib (j + 1) : ℝ) = φ ^ (j + 2) at ih1
      change (Nat.fib (j + 3) : ℝ) * φ + (Nat.fib (j + 2) : ℝ) = φ ^ (j + 3)
      rw [hf2, add_mul, hφ]; linarith
  have h0 : φ ≠ 0 := Real.goldenRatio_ne_zero
  apply mul_right_cancel₀ h0
  calc
    ((Nat.fib (k + 1) : ℝ) + (Nat.fib k : ℝ) * φ⁻¹) * φ
      = (Nat.fib (k + 1) : ℝ) * φ + (Nat.fib k : ℝ) * (φ⁻¹ * φ) := by ring
    _ = (Nat.fib (k + 1) : ℝ) * φ + (Nat.fib k : ℝ) := by rw [inv_mul_cancel₀ h0, mul_one]
    _ = φ ^ (k + 1) := hpow k
    _ = φ ^ k * φ := pow_succ φ k

private lemma one_le_norm_prod {m a : ℕ} (hm : 1 ≤ m) :
    1 ≤ |(m : ℝ) * φ - (a : ℝ)| * ((a : ℝ) + (m : ℝ) * φ⁻¹) := by
  set z : ℤ := (a : ℤ) ^ 2 - (a : ℤ) * (m : ℤ) - (m : ℤ) ^ 2
  have hprod : ((m : ℝ) * φ - (a : ℝ)) * ((m : ℝ) * ψ - (a : ℝ)) = (z : ℝ) := by
    have hsum : φ + ψ = 1 := Real.goldenRatio_add_goldenConj
    have hmul : φ * ψ = -1 := Real.goldenRatio_mul_goldenConj
    push_cast [z]
    calc
      ((m : ℝ) * φ - (a : ℝ)) * ((m : ℝ) * ψ - (a : ℝ))
        = (a : ℝ) ^ 2 - (a : ℝ) * (m : ℝ) * (φ + ψ) + (m : ℝ) ^ 2 * (φ * ψ) := by ring
      _ = (a : ℝ) ^ 2 - (a : ℝ) * (m : ℝ) * 1 + (m : ℝ) ^ 2 * (-1) := by rw [hsum, hmul]
      _ = (a : ℝ) ^ 2 - (a : ℝ) * (m : ℝ) - (m : ℝ) ^ 2 := by ring
  have hzne : z ≠ 0 := by
    intro hz
    have h0 : ((m : ℝ) * φ - (a : ℝ)) * ((m : ℝ) * ψ - (a : ℝ)) = 0 := by
      rw [hprod, hz, Int.cast_zero]
    rcases mul_eq_zero.mp h0 with h1 | h2
    · exact mul_phi_ne_natCast hm a (by linarith)
    · have hm0 : (m : ℝ) ≠ 0 := by positivity
      have hψ : ψ = 1 - φ := by linarith [Real.goldenRatio_add_goldenConj]
      rw [hψ] at h2
      have hrat : φ = (((m : ℤ) - (a : ℤ) : ℚ) / (m : ℚ) : ℚ) := by
        push_cast
        rw [eq_div_iff hm0]
        linarith
      exact irrational_phi ⟨((m : ℤ) - (a : ℤ) : ℚ) / (m : ℚ), hrat.symm⟩
  have hz1 : (1 : ℝ) ≤ |(z : ℝ)| := by
    have : (1 : ℤ) ≤ |z| := Int.one_le_abs hzne
    exact_mod_cast this
  have hconj : |(m : ℝ) * ψ - (a : ℝ)| = (a : ℝ) + (m : ℝ) * φ⁻¹ := by
    have hneg : ψ = -φ⁻¹ := by linarith [Real.inv_goldenRatio]
    rw [hneg]
    have hlt : (m : ℝ) * (-φ⁻¹) - (a : ℝ) < 0 := by
      have : 0 < (m : ℝ) * φ⁻¹ := mul_pos (by positivity) (inv_pos.mpr Real.goldenRatio_pos)
      linarith
    rw [abs_of_neg hlt]
    ring
  calc
    (1 : ℝ) ≤ |(z : ℝ)| := hz1
    _ = |((m : ℝ) * φ - (a : ℝ)) * ((m : ℝ) * ψ - (a : ℝ))| := by rw [hprod]
    _ = |(m : ℝ) * φ - (a : ℝ)| * |(m : ℝ) * ψ - (a : ℝ)| := abs_mul _ _
    _ = |(m : ℝ) * φ - (a : ℝ)| * ((a : ℝ) + (m : ℝ) * φ⁻¹) := by rw [hconj]

private lemma fib_odd_mul_phi {n : ℕ} (hn : 1 ≤ n) :
    (Nat.fib (2 * n - 1) : ℝ) * φ =
      (Nat.fib (2 * n) : ℝ) + (φ ^ (2 * n - 1))⁻¹ := by
  have h := fib_mul_goldenRatio (2 * n - 1)
  rw [show 2 * n - 1 + 1 = 2 * n by omega] at h
  have hneg : ψ = -φ⁻¹ := by linarith [Real.inv_goldenRatio]
  have hodd : Odd (2 * n - 1) := ⟨n - 1, by omega⟩
  have hψ : ψ ^ (2 * n - 1) = -(φ ^ (2 * n - 1))⁻¹ := by
    rw [hneg, neg_pow, hodd.neg_one_pow, neg_one_mul, inv_pow]
  linarith

private lemma fib_even_mul_phi (n : ℕ) :
    (Nat.fib (2 * n) : ℝ) * φ =
      (Nat.fib (2 * n + 1) : ℝ) - (φ ^ (2 * n))⁻¹ := by
  have h := fib_mul_goldenRatio (2 * n)
  have hneg : ψ = -φ⁻¹ := by linarith [Real.inv_goldenRatio]
  have hψ : ψ ^ (2 * n) = (φ ^ (2 * n))⁻¹ := by
    rw [hneg, neg_pow, (even_two_mul n).neg_one_pow, one_mul, inv_pow]
  linarith

private lemma natSeq_phi_fib_odd {n : ℕ} (hn : 1 ≤ n) :
    Beatty.natSeq φ (Nat.fib (2 * n - 1)) = Nat.fib (2 * n) := by
  rw [Beatty.natSeq_def, Nat.floor_eq_iff (by positivity)]
  have h := fib_odd_mul_phi hn
  have hgt1 : 1 < φ ^ (2 * n - 1) := one_lt_pow₀ Real.one_lt_goldenRatio (by omega)
  have hinv_pos : 0 < (φ ^ (2 * n - 1))⁻¹ := by positivity
  have hinv_lt1 : (φ ^ (2 * n - 1))⁻¹ < 1 := inv_lt_one_of_one_lt₀ hgt1
  exact ⟨by linarith, by linarith⟩

private lemma natSeq_phi_fib_even {n : ℕ} (hn : 1 ≤ n) :
    Beatty.natSeq φ (Nat.fib (2 * n)) = Nat.fib (2 * n + 1) - 1 := by
  rw [Beatty.natSeq_def, Nat.floor_eq_iff (by positivity)]
  have h := fib_even_mul_phi n
  have hgt1 : 1 < φ ^ (2 * n) := one_lt_pow₀ Real.one_lt_goldenRatio (by omega)
  have hinv_pos : 0 < (φ ^ (2 * n))⁻¹ := by positivity
  have hinv_lt1 : (φ ^ (2 * n))⁻¹ < 1 := inv_lt_one_of_one_lt₀ hgt1
  have hf_pos : 1 ≤ Nat.fib (2 * n + 1) := Nat.fib_pos.mpr (by omega)
  have hcast : ((Nat.fib (2 * n + 1) - 1 : ℕ) : ℝ) = (Nat.fib (2 * n + 1) : ℝ) - 1 := by
    rw [Nat.cast_sub hf_pos, Nat.cast_one]
  rw [hcast]
  exact ⟨by linarith, by linarith⟩

private lemma natSeq_phi_add_fib_odd {n m : ℕ} (hn : 1 ≤ n)
    (hm : m < Nat.fib (2 * n - 1) ∨ (2 ≤ n ∧ m = Nat.fib (2 * n - 1))) :
    Beatty.natSeq φ (m + Nat.fib (2 * n - 1)) =
      Beatty.natSeq φ m + Nat.fib (2 * n) := by
  rcases eq_or_ne m 0 with rfl | hm0
  · simp [Beatty.natSeq_zero, natSeq_phi_fib_odd hn]
  · have hm1 : 1 ≤ m := Nat.pos_of_ne_zero hm0
    have h_frac_lt : (m : ℝ) * φ - (Beatty.natSeq φ m : ℝ) + (φ ^ (2 * n - 1))⁻¹ < 1 := by
      rcases hm with hlt | ⟨hn2, rfl⟩
      · set a := Beatty.natSeq φ m + 1
        obtain ⟨hlo, hhi⟩ := natSeq_phi_bounds hm1
        have hm_le : (m : ℝ) + 1 ≤ (Nat.fib (2 * n - 1) : ℝ) := by exact_mod_cast hlt
        have hgt1 : 1 < φ ^ (2 * n - 1) := one_lt_pow₀ Real.one_lt_goldenRatio (by omega)
        have hinv_lt1 : (φ ^ (2 * n - 1))⁻¹ < 1 := inv_lt_one_of_one_lt₀ hgt1
        have hmφ_lt : (m : ℝ) * φ < (Nat.fib (2 * n) : ℝ) := by
          have hf := fib_odd_mul_phi hn
          have h1lt : 1 < φ := Real.one_lt_goldenRatio
          nlinarith
        have ha_le : a ≤ Nat.fib (2 * n) := by
          have hfl_lt : (Beatty.natSeq φ m : ℝ) < (Nat.fib (2 * n) : ℝ) := lt_trans hlo hmφ_lt
          have : Beatty.natSeq φ m < Nat.fib (2 * n) := by exact_mod_cast hfl_lt
          omega
        have ha_bound : (a : ℝ) + (m : ℝ) * φ⁻¹ < φ ^ (2 * n - 1) := by
          have hfib_pow := fib_succ_add_mul_inv_phi (2 * n - 1)
          rw [show 2 * n - 1 + 1 = 2 * n by omega] at hfib_pow
          have ha_cast : (a : ℝ) ≤ (Nat.fib (2 * n) : ℝ) := by exact_mod_cast ha_le
          have hinv_pos : 0 < φ⁻¹ := inv_pos.mpr Real.goldenRatio_pos
          nlinarith
        have hnorm := one_le_norm_prod (m := m) (a := a) hm1
        have habs : |(m : ℝ) * φ - (a : ℝ)| = (a : ℝ) - (m : ℝ) * φ := by
          have ha_gt : (m : ℝ) * φ < (a : ℝ) := by push_cast [a]; exact hhi
          rw [abs_of_neg (by linarith)]; ring
        rw [habs] at hnorm
        have hgap_pos : 0 < (a : ℝ) - (m : ℝ) * φ := by push_cast [a]; linarith
        have hmul_gt : 1 < ((a : ℝ) - (m : ℝ) * φ) * φ ^ (2 * n - 1) := by nlinarith
        have hpow_pos : 0 < φ ^ (2 * n - 1) := by positivity
        have hinv_lt : (φ ^ (2 * n - 1))⁻¹ < (a : ℝ) - (m : ℝ) * φ := by
          rw [inv_eq_one_div, div_lt_iff₀ hpow_pos]; linarith
        push_cast [a] at hinv_lt
        linarith
      · rw [natSeq_phi_fib_odd hn, fib_odd_mul_phi hn]
        have h3 : φ ^ 3 = 2 * φ + 1 := by
          calc
            φ ^ 3 = φ ^ 2 * φ := by ring
            _ = (φ + 1) * φ := by rw [Real.goldenRatio_sq]
            _ = φ ^ 2 + φ := by ring
            _ = 2 * φ + 1 := by rw [Real.goldenRatio_sq]; ring
        have hle_pow : φ ^ 3 ≤ φ ^ (2 * n - 1) :=
          pow_le_pow_right₀ Real.one_lt_goldenRatio.le (by omega)
        have hgt2 : 2 < φ ^ (2 * n - 1) := by linarith [Real.one_lt_goldenRatio]
        have hpos : 0 < φ ^ (2 * n - 1) := by positivity
        have hinv_lt : (φ ^ (2 * n - 1))⁻¹ < 1 / 2 := by
          rw [inv_eq_one_div, div_lt_div_iff₀ hpos (by norm_num)]; linarith
        linarith
    obtain ⟨hlo, _⟩ := natSeq_phi_bounds hm1
    have hinv_pos : 0 < (φ ^ (2 * n - 1))⁻¹ := by positivity
    rw [Beatty.natSeq_def, Nat.floor_eq_iff (by positivity)]
    push_cast
    rw [add_mul, fib_odd_mul_phi hn]
    exact ⟨by linarith, by linarith⟩

private lemma natSeq_phi_add_fib_even {n m : ℕ} (hm1 : 1 ≤ m)
    (hlt : m < Nat.fib (2 * n)) :
    Beatty.natSeq φ (m + Nat.fib (2 * n)) =
      Beatty.natSeq φ m + Nat.fib (2 * n + 1) := by
  set a := Beatty.natSeq φ m
  obtain ⟨hlo, hhi⟩ := natSeq_phi_bounds hm1
  have hm_le : (m : ℝ) + 1 ≤ (Nat.fib (2 * n) : ℝ) := by exact_mod_cast hlt
  have hinv_pos : 0 < (φ ^ (2 * n))⁻¹ := by positivity
  have hmφ_lt : (m : ℝ) * φ < (Nat.fib (2 * n + 1) : ℝ) := by
    have hf := fib_even_mul_phi n
    have h1lt : 1 < φ := Real.one_lt_goldenRatio
    nlinarith
  have ha_bound : (a : ℝ) + (m : ℝ) * φ⁻¹ < φ ^ (2 * n) := by
    have hfib_pow := fib_succ_add_mul_inv_phi (2 * n)
    have hphi_inv_pos : 0 < φ⁻¹ := inv_pos.mpr Real.goldenRatio_pos
    nlinarith
  have hnorm := one_le_norm_prod (m := m) (a := a) hm1
  have habs : |(m : ℝ) * φ - (a : ℝ)| = (m : ℝ) * φ - (a : ℝ) :=
    abs_of_pos (by linarith)
  rw [habs] at hnorm
  have hpow_pos : 0 < φ ^ (2 * n) := by positivity
  have hmul_gt : 1 < ((m : ℝ) * φ - (a : ℝ)) * φ ^ (2 * n) := by nlinarith
  have hinv_lt : (φ ^ (2 * n))⁻¹ < (m : ℝ) * φ - (a : ℝ) := by
    rw [inv_eq_one_div, div_lt_iff₀ hpow_pos]; linarith
  rw [Beatty.natSeq_def, Nat.floor_eq_iff (by positivity)]
  push_cast
  rw [add_mul, fib_even_mul_phi n]
  exact ⟨by linarith, by linarith⟩

private lemma lucas_even_eq_fib {n : ℕ} (hn : 1 ≤ n) :
    Nat.lucas (2 * n) = Nat.fib (2 * n) + 2 * Nat.fib (2 * n - 1) := by
  have h1 := Nat.lucas_succ_eq_fib_add_fib_add_two (2 * n - 1)
  have h2 : Nat.fib (2 * n + 1) = Nat.fib (2 * n - 1) + Nat.fib (2 * n) := by
    have := Nat.fib_add_two (n := 2 * n - 1)
    rwa [show 2 * n - 1 + 2 = 2 * n + 1 by omega, show 2 * n - 1 + 1 = 2 * n by omega] at this
  rw [show 2 * n - 1 + 1 = 2 * n by omega, show 2 * n - 1 + 2 = 2 * n + 1 by omega] at h1
  omega

private lemma lucas_odd_eq_fib (n : ℕ) :
    Nat.lucas (2 * n + 1) = Nat.fib (2 * n + 1) + 2 * Nat.fib (2 * n) := by
  have h1 := Nat.lucas_succ_eq_fib_add_fib_add_two (2 * n)
  have h2 : Nat.fib (2 * n + 2) = Nat.fib (2 * n) + Nat.fib (2 * n + 1) :=
    Nat.fib_add_two (n := 2 * n)
  omega

private lemma seqB_fib_odd {n : ℕ} (hn : 1 ≤ n) :
    seqB (Nat.fib (2 * n - 1)) = Nat.lucas (2 * n) := by
  dsimp [seqB]
  rw [natSeq_phi_fib_odd hn, lucas_even_eq_fib hn]

private lemma seqC_fib_even {n : ℕ} (hn : 1 ≤ n) :
    seqC (Nat.fib (2 * n)) = Nat.lucas (2 * n + 1) := by
  dsimp [seqC]
  rw [natSeq_phi_fib_even hn, lucas_odd_eq_fib n]
  have : 1 ≤ Nat.fib (2 * n + 1) := Nat.fib_pos.mpr (by omega)
  omega

private lemma fib_pred_even_lt_odd {n : ℕ} (hn : 2 ≤ n) :
    Nat.fib (2 * n - 2) < Nat.fib (2 * n - 1) ∧
      Nat.fib (2 * n - 2) + Nat.fib (2 * n - 1) = Nat.fib (2 * n) := by
  have hf1 := Nat.fib_add_two (n := 2 * n - 3)
  rw [show 2 * n - 3 + 1 = 2 * n - 2 by omega, show 2 * n - 3 + 2 = 2 * n - 1 by omega] at hf1
  have hf2 := Nat.fib_add_two (n := 2 * n - 2)
  rw [show 2 * n - 2 + 1 = 2 * n - 1 by omega, show 2 * n - 2 + 2 = 2 * n by omega] at hf2
  have hp : 1 ≤ Nat.fib (2 * n - 3) := Nat.fib_pos.mpr (by omega)
  omega

private lemma beattyCoding_lucasEven {n : ℕ} (hn : 1 ≤ n) :
    beattyCoding (Nat.lucas (2 * n)) = .B := by
  have hpos : 1 ≤ Nat.lucas (2 * n) := Nat.one_le_lucas _
  rw [(beattyCoding_eq_iff hpos).2.1]
  exact ⟨Nat.fib (2 * n - 1), Nat.fib_pos.mpr (by omega), (seqB_fib_odd hn).symm⟩

private lemma lucasEven_shift_cond {n u : ℕ} (hn : 1 ≤ n)
    (hu_hi : u ≤ Nat.lucas (2 * n - 1) ∨ (2 ≤ n ∧ u < Nat.lucas (2 * n)))
    (m : ℕ) (hm_u : seqA m ≤ u ∨ seqB m ≤ u ∨ seqC m ≤ u) :
    m = 0 ∨ m < Nat.fib (2 * n - 1) ∨ (2 ≤ n ∧ m = Nat.fib (2 * n - 1)) := by
  set Fodd := Nat.fib (2 * n - 1)
  have hFodd_pos : 1 ≤ Fodd := Nat.fib_pos.mpr (by omega)
  have hB_top : seqB Fodd = Nat.lucas (2 * n) := seqB_fib_odd hn
  obtain ⟨ha_Fodd, hb_Fodd, _⟩ := seqA_B_C_rel hFodd_pos
  rcases eq_or_ne m 0 with rfl | hm0
  · exact Or.inl rfl
  · have hm1 : 1 ≤ m := Nat.pos_of_ne_zero hm0
    obtain ⟨ha_m, hb_m, hc_m⟩ := seqA_B_C_rel hm1
    rcases hu_hi with hle | ⟨hn2, _⟩
    · rcases eq_or_ne n 1 with rfl | hn_ne1
      · rw [show 2 * 1 - 1 = 1 by decide, Nat.lucas_one] at hle
        have hc0 : seqC 0 = 1 := by dsimp [seqC]; rw [Beatty.natSeq_zero]
        have : seqC 0 ≤ seqC (m - 1) := seqC_strictMono.monotone (by omega)
        rcases hm_u with h | h | h <;> omega
      · have hn2 : 2 ≤ n := by omega
        have hC_prev : seqC (Nat.fib (2 * (n - 1))) = Nat.lucas (2 * n - 1) := by
          simpa [show 2 * (n - 1) + 1 = 2 * n - 1 by omega] using
            seqC_fib_even (n := n - 1) (by omega)
        have hm_le_fev : m ≤ Nat.fib (2 * (n - 1)) := by
          by_contra hgt
          have : seqC (Nat.fib (2 * (n - 1))) ≤ seqC (m - 1) :=
            seqC_strictMono.monotone (by omega)
          rcases hm_u with h | h | h <;> omega
        have hfev_lt : Nat.fib (2 * (n - 1)) < Fodd := by
          obtain ⟨hlt_f, _⟩ := fib_pred_even_lt_odd hn2
          rwa [show 2 * n - 2 = 2 * (n - 1) by omega] at hlt_f
        exact Or.inr (Or.inl (lt_of_le_of_lt hm_le_fev hfev_lt))
    · have hm_le_Fodd : m ≤ Fodd := by
        by_contra hgt
        have : seqC Fodd ≤ seqC (m - 1) := seqC_strictMono.monotone (by omega)
        rcases hm_u with h | h | h <;> omega
      rcases eq_or_lt_of_le hm_le_Fodd with rfl | hlt'
      · exact Or.inr (Or.inr ⟨hn2, rfl⟩)
      · exact Or.inr (Or.inl hlt')

private lemma lucasEven_shift_m_lt_Fodd {n u m' : ℕ} (hn : 1 ≤ n)
    (hu_hi : u ≤ Nat.lucas (2 * n - 1) ∨ (2 ≤ n ∧ u < Nat.lucas (2 * n)))
    (hgt : Nat.fib (2 * n - 1) < m')
    (hle_sum : seqA m' ≤ Nat.lucas (2 * n) + u) :
    m' - Nat.fib (2 * n - 1) < Nat.fib (2 * n - 1) ∨
      (2 ≤ n ∧ m' - Nat.fib (2 * n - 1) = Nat.fib (2 * n - 1) ∧
        Nat.lucas (2 * n) + u = seqA m') := by
  set Fodd := Nat.fib (2 * n - 1)
  have hFodd_pos : 1 ≤ Fodd := Nat.fib_pos.mpr (by omega)
  have hB_top : seqB Fodd = Nat.lucas (2 * n) := seqB_fib_odd hn
  obtain ⟨ha_Fodd, hb_Fodd, _⟩ := seqA_B_C_rel hFodd_pos
  have hstep_L : Nat.lucas (2 * n) + Nat.lucas (2 * n - 1) = Nat.lucas (2 * n + 1) := by
    have h := (Nat.lucas_add_two (2 * n - 1)).symm
    rw [show 2 * n - 1 + 1 = 2 * n by omega, show 2 * n - 1 + 2 = 2 * n + 1 by omega] at h
    omega
  rcases hu_hi with hle | ⟨hn2, hlt⟩
  · have hC_top : seqC (Nat.fib (2 * n)) = Nat.lucas (2 * n + 1) := seqC_fib_even hn
    have hm'_le : m' ≤ Nat.fib (2 * n) := by
      by_contra hgt_fev
      obtain ⟨_, _, hc'⟩ := seqA_B_C_rel (m := m') (by omega)
      have : seqC (Nat.fib (2 * n)) ≤ seqC (m' - 1) := seqC_strictMono.monotone (by omega)
      omega
    rcases eq_or_ne n 1 with rfl | hn_ne1
    · change 1 < m' at hgt; change m' ≤ 1 at hm'_le; omega
    · obtain ⟨hlt_f, hsum_f⟩ := fib_pred_even_lt_odd (show 2 ≤ n by omega)
      exact Or.inl (by dsimp [Fodd] at *; omega)
  · have h2Fodd_eq : seqB (Fodd + Fodd) = Nat.lucas (2 * n) + Nat.lucas (2 * n) := by
      dsimp [seqB]
      rw [natSeq_phi_add_fib_odd hn (Or.inr ⟨hn2, rfl⟩), natSeq_phi_fib_odd hn,
        lucas_even_eq_fib hn]; omega
    have hm'_le : m' ≤ Fodd + Fodd := by
      by_contra hgt2
      obtain ⟨_, _, hc'⟩ := seqA_B_C_rel (m := m') (by omega)
      obtain ⟨_, hb2, _⟩ := seqA_B_C_rel (m := Fodd + Fodd) (by omega)
      have : seqC (Fodd + Fodd) ≤ seqC (m' - 1) := seqC_strictMono.monotone (by omega)
      omega
    rcases eq_or_lt_of_le (show m' - Fodd ≤ Fodd by omega) with heq_m | hlt_m
    · have hA_2F : seqA (Fodd + Fodd) = Nat.lucas (2 * n) + Nat.lucas (2 * n) - 1 := by
        dsimp [seqA]
        rw [natSeq_phi_add_fib_odd hn (Or.inr ⟨hn2, rfl⟩), natSeq_phi_fib_odd hn,
          lucas_even_eq_fib hn]
        have := natSeq_phi_pos (show 1 ≤ Fodd + Fodd by omega); omega
      have hm'_eq : m' = Fodd + Fodd := by omega
      have hA_eq : seqA m' = Nat.lucas (2 * n) + Nat.lucas (2 * n) - 1 := hm'_eq ▸ hA_2F
      exact Or.inr ⟨hn2, heq_m, by omega⟩
    · exact Or.inl hlt_m

private lemma lucasEven_shift_seqA_iff {n u : ℕ} (hn : 1 ≤ n) (hu1 : 1 ≤ u)
    (hu_hi : u ≤ Nat.lucas (2 * n - 1) ∨ (2 ≤ n ∧ u < Nat.lucas (2 * n))) :
    (∃ m' ≥ 1, Nat.lucas (2 * n) + u = seqA m') ↔ (∃ m ≥ 1, u = seqA m) := by
  set Fodd := Nat.fib (2 * n - 1)
  have hFodd_pos : 1 ≤ Fodd := Nat.fib_pos.mpr (by omega)
  have hB_top : seqB Fodd = Nat.lucas (2 * n) := seqB_fib_odd hn
  obtain ⟨ha_Fodd, hb_Fodd, _⟩ := seqA_B_C_rel hFodd_pos
  constructor
  · rintro ⟨m', hm'1, hm'eq⟩
    have hm'_gt : Fodd < m' := by
      by_contra hle
      obtain ⟨ha', _, _⟩ := seqA_B_C_rel hm'1
      have : seqC m' ≤ seqC Fodd := seqC_strictMono.monotone (not_lt.mp hle)
      omega
    set m := m' - Fodd
    have hm1 : 1 ≤ m := by omega
    have hm_lt_u : m < Fodd ∨ (2 ≤ n ∧ m = Fodd) := by
      rcases lucasEven_shift_m_lt_Fodd hn hu_hi hm'_gt hm'eq.ge with hlt | ⟨hn2, heq, _⟩
      · exact Or.inl hlt
      · exact Or.inr ⟨hn2, heq⟩
    have hsh := natSeq_phi_add_fib_odd hn hm_lt_u
    rw [show m + Fodd = m' by omega] at hsh
    refine ⟨m, hm1, ?_⟩
    dsimp [seqA] at hm'eq ⊢
    have := natSeq_phi_pos hm1; have hL := lucas_even_eq_fib hn; omega
  · rintro ⟨m, hm1, rfl⟩
    have hmc := lucasEven_shift_cond hn hu_hi m (Or.inl le_rfl)
    have hm_lt : m < Fodd ∨ (2 ≤ n ∧ m = Fodd) := by
      rcases hmc with rfl | h | h <;> [omega; exact Or.inl h; exact Or.inr h]
    refine ⟨m + Fodd, by omega, ?_⟩
    dsimp [seqA]
    rw [natSeq_phi_add_fib_odd hn hm_lt, lucas_even_eq_fib hn]
    have := natSeq_phi_pos hm1; omega

private lemma lucasEven_shift_seqB_iff {n u : ℕ} (hn : 1 ≤ n) (hu1 : 1 ≤ u)
    (hu_hi : u ≤ Nat.lucas (2 * n - 1) ∨ (2 ≤ n ∧ u < Nat.lucas (2 * n))) :
    (∃ m' ≥ 1, Nat.lucas (2 * n) + u = seqB m') ↔ (∃ m ≥ 1, u = seqB m) := by
  set Fodd := Nat.fib (2 * n - 1)
  have hFodd_pos : 1 ≤ Fodd := Nat.fib_pos.mpr (by omega)
  have hB_top : seqB Fodd = Nat.lucas (2 * n) := seqB_fib_odd hn
  obtain ⟨_, hb_Fodd, _⟩ := seqA_B_C_rel hFodd_pos
  constructor
  · rintro ⟨m', hm'1, hm'eq⟩
    have hm'_gt : Fodd < m' := by
      by_contra hle
      obtain ⟨_, hb', _⟩ := seqA_B_C_rel hm'1
      have : seqC m' ≤ seqC Fodd := seqC_strictMono.monotone (not_lt.mp hle)
      omega
    obtain ⟨ha', _, _⟩ := seqA_B_C_rel hm'1
    set m := m' - Fodd
    have hm_lt : m < Fodd := by
      rcases lucasEven_shift_m_lt_Fodd hn hu_hi hm'_gt (by omega) with hlt | ⟨_, _, hAeq⟩
      · exact hlt
      · exfalso; omega
    have hsh := natSeq_phi_add_fib_odd hn (Or.inl hm_lt)
    rw [show m + Fodd = m' by omega] at hsh
    refine ⟨m, by omega, ?_⟩
    dsimp [seqB] at hm'eq ⊢
    have hL := lucas_even_eq_fib hn; omega
  · rintro ⟨m, hm1, rfl⟩
    have hmc := lucasEven_shift_cond hn hu_hi m (Or.inr (Or.inl le_rfl))
    have hm_lt : m < Fodd ∨ (2 ≤ n ∧ m = Fodd) := by
      rcases hmc with rfl | h | h <;> [omega; exact Or.inl h; exact Or.inr h]
    refine ⟨m + Fodd, by omega, ?_⟩
    dsimp [seqB]
    rw [natSeq_phi_add_fib_odd hn hm_lt, lucas_even_eq_fib hn]; omega

private lemma lucasEven_shift_seqC_iff {n u : ℕ} (hn : 1 ≤ n)
    (hu_hi : u ≤ Nat.lucas (2 * n - 1) ∨ (2 ≤ n ∧ u < Nat.lucas (2 * n))) :
    (∃ m' : ℕ, Nat.lucas (2 * n) + u = seqC m') ↔ (∃ m : ℕ, u = seqC m) := by
  set Fodd := Nat.fib (2 * n - 1)
  have hFodd_pos : 1 ≤ Fodd := Nat.fib_pos.mpr (by omega)
  have hB_top : seqB Fodd = Nat.lucas (2 * n) := seqB_fib_odd hn
  obtain ⟨ha_Fodd, hb_Fodd, _⟩ := seqA_B_C_rel hFodd_pos
  constructor
  · rintro ⟨m', hm'eq⟩
    have hm'_ge : Fodd ≤ m' := by
      by_contra hlt
      have : seqC m' ≤ seqC (Fodd - 1) := seqC_strictMono.monotone (by omega)
      obtain ⟨_, _, _hcF⟩ := seqA_B_C_rel hFodd_pos
      omega
    have hm'1 : 1 ≤ m' := by omega
    obtain ⟨ha', hb', _⟩ := seqA_B_C_rel hm'1
    set m := m' - Fodd
    have hm_lt : m < Fodd := by
      rcases eq_or_lt_of_le hm'_ge with rfl | hm'_gt
      · omega
      · rcases lucasEven_shift_m_lt_Fodd hn hu_hi hm'_gt (by omega) with hlt | ⟨_, _, hAeq⟩
        · exact hlt
        · exfalso; omega
    have hsh := natSeq_phi_add_fib_odd hn (Or.inl hm_lt)
    rw [show m + Fodd = m' by omega] at hsh
    refine ⟨m, ?_⟩
    dsimp [seqC] at hm'eq ⊢
    have hL := lucas_even_eq_fib hn; omega
  · rintro ⟨m, rfl⟩
    have hmc := lucasEven_shift_cond hn hu_hi m (Or.inr (Or.inr le_rfl))
    have hm_lt : m < Fodd ∨ (2 ≤ n ∧ m = Fodd) := by
      rcases hmc with rfl | h | h
      · exact Or.inl hFodd_pos
      · exact Or.inl h
      · exact Or.inr h
    refine ⟨m + Fodd, ?_⟩
    dsimp [seqC]
    rw [natSeq_phi_add_fib_odd hn hm_lt, lucas_even_eq_fib hn]; omega

private lemma beattyCoding_lucasEven_shift {n u : ℕ} (hn : 1 ≤ n) (hu1 : 1 ≤ u)
    (hu_hi : u ≤ Nat.lucas (2 * n - 1) ∨ (2 ≤ n ∧ u < Nat.lucas (2 * n))) :
    beattyCoding (Nat.lucas (2 * n) + u) = beattyCoding u :=
  beattyCoding_congr
    (lucasEven_shift_seqA_iff hn hu1 hu_hi)
    (lucasEven_shift_seqB_iff hn hu1 hu_hi)
    (lucasEven_shift_seqC_iff hn hu_hi)

private lemma beattyCoding_lucasOdd_shift {n u : ℕ} (hn : 2 ≤ n) (hu2 : 2 ≤ u)
    (hu_lt : u < Nat.lucas (2 * n)) :
    beattyCoding (Nat.lucas (2 * n + 1) + u) = beattyCoding u := by
  set Feven := Nat.fib (2 * n)
  set Fodd := Nat.fib (2 * n - 1)
  have hFodd_lt_Feven : Fodd < Feven := by
    have hf := Nat.fib_add_two (n := 2 * n - 2)
    rw [show 2 * n - 2 + 1 = 2 * n - 1 by omega, show 2 * n - 2 + 2 = 2 * n by omega] at hf
    have : 1 ≤ Nat.fib (2 * n - 2) := Nat.fib_pos.mpr (by omega)
    dsimp [Fodd, Feven]; omega
  have hFodd_pos : 1 ≤ Fodd := Nat.fib_pos.mpr (by omega)
  have hB_Fodd : seqB Fodd = Nat.lucas (2 * n) := seqB_fib_odd (by omega)
  have hC_Feven : seqC Feven = Nat.lucas (2 * n + 1) := seqC_fib_even (by omega)
  obtain ⟨_, hb_Fodd, _⟩ := seqA_B_C_rel hFodd_pos
  have hm_lt_Feven : ∀ m : ℕ, seqA m ≤ u ∨ seqB m ≤ u ∨ seqC m ≤ u → m < Feven := by
    intro m hm_u
    have hm_le_Fodd : m ≤ Fodd := by
      by_contra hgt
      have hm1 : 1 ≤ m := by omega
      obtain ⟨ha_m, hb_m, hc_m⟩ := seqA_B_C_rel hm1
      have : seqC Fodd ≤ seqC (m - 1) := seqC_strictMono.monotone (by omega)
      rcases hm_u with h | h | h <;> omega
    exact lt_of_le_of_lt hm_le_Fodd hFodd_lt_Feven
  have hB_top2 : seqB (Nat.fib (2 * n + 1)) = Nat.lucas (2 * n + 2) := by
    simpa [show 2 * (n + 1) - 1 = 2 * n + 1 by omega,
      show 2 * (n + 1) = 2 * n + 2 by omega] using seqB_fib_odd (n := n + 1) (by omega)
  have hL_sum : Nat.lucas (2 * n + 1) + Nat.lucas (2 * n) = Nat.lucas (2 * n + 2) := by
    rw [Nat.lucas_add_two, add_comm]
  have hf_sum : Fodd + Feven = Nat.fib (2 * n + 1) := by
    have hf := Nat.fib_add_two (n := 2 * n - 1)
    rw [show 2 * n - 1 + 1 = 2 * n by omega, show 2 * n - 1 + 2 = 2 * n + 1 by omega] at hf
    dsimp [Fodd, Feven]; omega
  have hm'_bounds : ∀ m' : ℕ, 1 ≤ m' →
      seqA m' = Nat.lucas (2 * n + 1) + u ∨ seqB m' = Nat.lucas (2 * n + 1) + u ∨
        seqC m' = Nat.lucas (2 * n + 1) + u →
      Feven < m' ∧ m' - Feven < Feven := by
    intro m' hm'1 hm'eq
    obtain ⟨ha', hb', hc'⟩ := seqA_B_C_rel hm'1
    have hgt : Feven < m' := by
      by_contra hle
      have : seqC m' ≤ seqC Feven := seqC_strictMono.monotone (not_lt.mp hle)
      rcases hm'eq with h | h | h <;> omega
    have hle_top : m' ≤ Nat.fib (2 * n + 1) := by
      by_contra hgt2
      obtain ⟨_, hb_top, _⟩ := seqA_B_C_rel (m := Nat.fib (2 * n + 1)) (Nat.fib_pos.mpr (by omega))
      have : seqC (Nat.fib (2 * n + 1)) ≤ seqC (m' - 1) := seqC_strictMono.monotone (by omega)
      rcases hm'eq with h | h | h <;> omega
    exact ⟨hgt, by omega⟩
  have hA_iff : (∃ m' ≥ 1, Nat.lucas (2 * n + 1) + u = seqA m') ↔ (∃ m ≥ 1, u = seqA m) := by
    constructor
    · rintro ⟨m', hm'1, hm'eq⟩
      obtain ⟨hgt, hlt⟩ := hm'_bounds m' hm'1 (Or.inl hm'eq.symm)
      set m := m' - Feven
      have hm1 : 1 ≤ m := by omega
      have hsh := natSeq_phi_add_fib_even hm1 hlt
      rw [show m + Feven = m' by omega] at hsh
      refine ⟨m, hm1, ?_⟩
      dsimp [seqA] at hm'eq ⊢
      have := natSeq_phi_pos hm1
      have hL := lucas_odd_eq_fib n
      have : m' = m + Feven := by omega
      omega
    · rintro ⟨m, hm1, rfl⟩
      have hlt := hm_lt_Feven m (Or.inl le_rfl)
      refine ⟨m + Feven, by omega, ?_⟩
      dsimp [seqA]
      rw [natSeq_phi_add_fib_even hm1 hlt, lucas_odd_eq_fib n]
      have := natSeq_phi_pos hm1; omega
  have hB_iff : (∃ m' ≥ 1, Nat.lucas (2 * n + 1) + u = seqB m') ↔ (∃ m ≥ 1, u = seqB m) := by
    constructor
    · rintro ⟨m', hm'1, hm'eq⟩
      obtain ⟨hgt, hlt⟩ := hm'_bounds m' hm'1 (Or.inr (Or.inl hm'eq.symm))
      set m := m' - Feven
      have hm1 : 1 ≤ m := by omega
      have hsh := natSeq_phi_add_fib_even hm1 hlt
      rw [show m + Feven = m' by omega] at hsh
      refine ⟨m, hm1, ?_⟩
      dsimp [seqB] at hm'eq ⊢
      have hL := lucas_odd_eq_fib n
      have : m' = m + Feven := by omega
      omega
    · rintro ⟨m, hm1, rfl⟩
      have hlt := hm_lt_Feven m (Or.inr (Or.inl le_rfl))
      refine ⟨m + Feven, by omega, ?_⟩
      dsimp [seqB]
      rw [natSeq_phi_add_fib_even hm1 hlt, lucas_odd_eq_fib n]; omega
  have hC_iff : (∃ m' : ℕ, Nat.lucas (2 * n + 1) + u = seqC m') ↔ (∃ m : ℕ, u = seqC m) := by
    constructor
    · rintro ⟨m', hm'eq⟩
      have hm'1 : 1 ≤ m' := by
        rcases eq_or_ne m' 0 with rfl | hne
        · have : seqC 0 = 1 := by dsimp [seqC]; rw [Beatty.natSeq_zero]
          omega
        · omega
      obtain ⟨hgt, hlt⟩ := hm'_bounds m' hm'1 (Or.inr (Or.inr hm'eq.symm))
      set m := m' - Feven
      have hm1 : 1 ≤ m := by omega
      have hsh := natSeq_phi_add_fib_even hm1 hlt
      rw [show m + Feven = m' by omega] at hsh
      refine ⟨m, ?_⟩
      dsimp [seqC] at hm'eq ⊢
      have hL := lucas_odd_eq_fib n
      have : m' = m + Feven := by omega
      omega
    · rintro ⟨m, rfl⟩
      have hm1 : 1 ≤ m := by
        rcases eq_or_ne m 0 with rfl | hne
        · have : seqC 0 = 1 := by dsimp [seqC]; rw [Beatty.natSeq_zero]
          omega
        · omega
      have hlt := hm_lt_Feven m (Or.inr (Or.inr le_rfl))
      refine ⟨m + Feven, ?_⟩
      dsimp [seqC]
      rw [natSeq_phi_add_fib_even hm1 hlt, lucas_odd_eq_fib n]; omega
  exact beattyCoding_congr hA_iff hB_iff hC_iff

private lemma dekkingCoding_eq_beattyCoding {N : ℕ} (hN : 1 ≤ N) :
    dekkingCoding N = beattyCoding N := by
  induction N using Nat.strongRecOn with
  | ind N ih =>
    by_cases hN6 : N ≤ 6
    · have hs := (⟨PaperLib.Nat.bergmanRep_zero, PaperLib.Nat.bergmanRep_one,
        PaperLib.Nat.bergmanRep_two, PaperLib.Nat.bergmanRep_three, PaperLib.Nat.bergmanRep_four,
        PaperLib.Nat.bergmanRep_five, PaperLib.Nat.bergmanRep_six⟩ :
        PaperLib.Nat.bergmanRep 0 = ∅ ∧ PaperLib.Nat.bergmanRep 1 = {0} ∧
          PaperLib.Nat.bergmanRep 2 = {1, -2} ∧ PaperLib.Nat.bergmanRep 3 = {2, -2} ∧
          PaperLib.Nat.bergmanRep 4 = {2, 0, -2} ∧ PaperLib.Nat.bergmanRep 5 = {3, -1, -4} ∧
          PaperLib.Nat.bergmanRep 6 = {3, 1, -4})
      have hnv := Beatty.natSeq_fraenkelAlpha_one_values
      rw [Beatty.fraenkelAlpha_one] at hnv
      interval_cases N
      · have hT : dekkingCoding 1 = .C := by simp [dekkingCoding_def, hs.2.1]
        have hB : beattyCoding 1 = .C :=
          (beattyCoding_eq_iff le_rfl).2.2.1.mpr ⟨0, by dsimp [seqC]; rw [hnv.1]⟩
        rw [hT, hB]
      · have hT : dekkingCoding 2 = .A := by simp [dekkingCoding_def, hs.2.2.1]
        have hB : beattyCoding 2 = .A :=
          (beattyCoding_eq_iff (by decide)).1.mpr ⟨1, le_rfl, by dsimp [seqA]; rw [hnv.2.1]⟩
        rw [hT, hB]
      · have hT : dekkingCoding 3 = .B := by simp [dekkingCoding_def, hs.2.2.2.1]
        have hB : beattyCoding 3 = .B :=
          (beattyCoding_eq_iff (by decide)).2.1.mpr ⟨1, le_rfl, by dsimp [seqB]; rw [hnv.2.1]⟩
        rw [hT, hB]
      · have hT : dekkingCoding 4 = .C := by simp [dekkingCoding_def, hs.2.2.2.2.1]
        have hB : beattyCoding 4 = .C :=
          (beattyCoding_eq_iff (by decide)).2.2.1.mpr ⟨1, by dsimp [seqC]; rw [hnv.2.1]⟩
        rw [hT, hB]
      · have hT : dekkingCoding 5 = .D := by simp [dekkingCoding_def, hs.2.2.2.2.2.1]
        have hB : beattyCoding 5 = .D :=
          (beattyCoding_eq_iff (by decide)).2.2.2.mpr ⟨1, le_rfl, by dsimp [seqD]; rw [hnv.2.1]⟩
        rw [hT, hB]
      · have hT : dekkingCoding 6 = .A := by simp [dekkingCoding_def, hs.2.2.2.2.2.2]
        have hB : beattyCoding 6 = .A :=
          (beattyCoding_eq_iff (by decide)).1.mpr ⟨2, by decide, by dsimp [seqA]; rw [hnv.2.2.1]⟩
        rw [hT, hB]
    · rcases bergmanLambda_partition_two_le N (by omega) with ⟨n, hn1, hmem⟩ | ⟨n, hmem⟩
      · rw [bergmanLambda_even hn1, Set.mem_Icc] at hmem
        have hstep := (Nat.lucas_add_two (2 * n - 1)).symm
        rw [show 2 * n - 1 + 1 = 2 * n by omega, show 2 * n - 1 + 2 = 2 * n + 1 by omega] at hstep
        by_cases hEq : N = Nat.lucas (2 * n)
        · rw [hEq, dekkingCoding_lucasEven hn1, beattyCoding_lucasEven hn1]
        · let k := N - Nat.lucas (2 * n)
          have hNeq : N = Nat.lucas (2 * n) + k := by omega
          rw [hNeq, dekkingCoding_lucasEven_add hn1 (by omega) (by omega),
            beattyCoding_lucasEven_shift hn1 (by omega) (Or.inl (by omega))]
          exact ih k (by have := Nat.lucas_pos (2 * n); omega) (by omega)
      · have hn2 : 2 ≤ n := by
          by_contra hlt
          have hn1 : n ≤ 1 := by omega
          interval_cases n
          · rw [bergmanLambda_odd, Set.mem_Icc, Nat.lucas_one, Nat.lucas_two] at hmem; omega
          · rw [bergmanLambda_odd, Set.mem_Icc, lucas_three, lucas_four] at hmem; omega
        rw [bergmanLambda_odd, Set.mem_Icc] at hmem
        have hsub0 : Nat.lucas (2 * n - 3) + Nat.lucas (2 * n - 2) = Nat.lucas (2 * n - 1) := by
          have h := (Nat.lucas_add_two (2 * n - 3)).symm
          rwa [show 2 * n - 3 + 1 = 2 * n - 2 by omega,
            show 2 * n - 3 + 2 = 2 * n - 1 by omega] at h
        have hsub1 : Nat.lucas (2 * n - 2) + Nat.lucas (2 * n - 1) = Nat.lucas (2 * n) := by
          have h := (Nat.lucas_add_two (2 * n - 2)).symm
          rwa [show 2 * n - 2 + 1 = 2 * n - 1 by omega,
            show 2 * n - 2 + 2 = 2 * n by omega] at h
        have hsub2 : Nat.lucas (2 * n - 1) + Nat.lucas (2 * n) = Nat.lucas (2 * n + 1) := by
          have h := (Nat.lucas_add_two (2 * n - 1)).symm
          rwa [show 2 * n - 1 + 1 = 2 * n by omega,
            show 2 * n - 1 + 2 = 2 * n + 1 by omega] at h
        have hsub3 : Nat.lucas (2 * n) + Nat.lucas (2 * n + 1) = Nat.lucas (2 * n + 2) :=
          (Nat.lucas_add_two (2 * n)).symm
        let k := N - Nat.lucas (2 * n + 1)
        by_cases hkI : k < Nat.lucas (2 * n - 2)
        · have hNeq : N = Nat.lucas (2 * n + 1) + k := by omega
          have hsh : Nat.lucas (2 * n + 1) + k =
              Nat.lucas (2 * n) + (Nat.lucas (2 * n - 1) + k) := by omega
          rw [hNeq, dekkingCoding_I hn2 (by omega) hkI, hsh,
            beattyCoding_lucasEven_shift (by omega) (by omega) (Or.inr ⟨hn2, by omega⟩)]
          exact ih (Nat.lucas (2 * n - 1) + k) (by omega) (by omega)
        · by_cases hkJ : k ≤ Nat.lucas (2 * n - 1)
          · let k' := k - Nat.lucas (2 * n - 2)
            have hNeq : N = Nat.lucas (2 * n + 1) + Nat.lucas (2 * n - 2) + k' := by omega
            have h2_le : 2 ≤ Nat.lucas (2 * n - 2) + k' := by
              have := lucas_mono_of_one_le (by omega) (show 2 ≤ 2 * n - 2 by omega)
              rw [Nat.lucas_two] at this; omega
            rw [hNeq, dekkingCoding_J hn2 (by omega),
              show Nat.lucas (2 * n + 1) + Nat.lucas (2 * n - 2) + k' =
                Nat.lucas (2 * n + 1) + (Nat.lucas (2 * n - 2) + k') by omega,
              beattyCoding_lucasOdd_shift hn2 h2_le (by omega)]
            exact ih (Nat.lucas (2 * n - 2) + k') (by omega) (by omega)
          · let k' := k - Nat.lucas (2 * n - 1)
            have hNeq : N = Nat.lucas (2 * n + 1) + Nat.lucas (2 * n - 1) + k' := by omega
            have h2_le : 2 ≤ Nat.lucas (2 * n - 1) + k' := by
              have := Nat.one_le_lucas (2 * n - 1); omega
            rw [hNeq, dekkingCoding_K hn2 (by omega) (by omega),
              show Nat.lucas (2 * n + 1) + Nat.lucas (2 * n - 1) + k' =
                Nat.lucas (2 * n + 1) + (Nat.lucas (2 * n - 1) + k') by omega,
              beattyCoding_lucasOdd_shift hn2 h2_le (by omega)]
            exact ih (Nat.lucas (2 * n - 1) + k') (by omega) (by omega)

/-! ### Public Beatty characterizations and A–B transition -/

/-- **Generalized Beatty characterization of type $\mathrm{A}$** (Dekking 2020, Theorem 5.1):
for $N \in \mathbb{N}$, $T(N) = \mathrm{A}$ if and only if $N = \lfloor n \varphi \rfloor + 2n - 1$
for some $n \ge 1$. -/
theorem dekkingCoding_eq_A_iff_beatty {N : ℕ} :
    dekkingCoding N = .A ↔ ∃ n ≥ 1, (N : ℤ) = PaperLib.Beatty.genSeq 1 2 (-1) φ n := by
  rcases eq_or_ne N 0 with rfl | hN0
  · simp only [dekkingCoding_eq_A_iff, PaperLib.Nat.bergmanRep_zero, Finset.notMem_empty,
      false_iff]
    rintro ⟨n, hn1, h⟩
    rw [PaperLib.Beatty.genSeq_eq_natSeq Real.goldenRatio_pos.le] at h
    have := natSeq_phi_pos hn1; omega
  · have hN1 : 1 ≤ N := Nat.pos_of_ne_zero hN0
    rw [dekkingCoding_eq_beattyCoding hN1, (beattyCoding_eq_iff hN1).1]
    refine exists_congr fun n ↦ and_congr_right fun hn1 ↦ ?_
    rw [PaperLib.Beatty.genSeq_eq_natSeq Real.goldenRatio_pos.le]
    dsimp [seqA]
    have := natSeq_phi_pos hn1; omega

/-- **Generalized Beatty characterization of type $\mathrm{B}$** (Dekking 2020, Theorem 5.1):
for $N \ge 1$, $T(N) = \mathrm{B}$ if and only if $N = \lfloor (\varphi + 2) n \rfloor =
\lfloor n \varphi \rfloor + 2n$ for some $n \ge 1$. -/
theorem dekkingCoding_eq_B_iff_beatty {N : ℕ} (hN : 1 ≤ N) :
    dekkingCoding N = .B ↔ ∃ n ≥ 1, (N : ℤ) = PaperLib.Beatty.genSeq 1 2 0 φ n := by
  rw [dekkingCoding_eq_beattyCoding hN, (beattyCoding_eq_iff hN).2.1]
  refine exists_congr fun n ↦ and_congr_right fun _ ↦ ?_
  rw [PaperLib.Beatty.genSeq_eq_natSeq Real.goldenRatio_pos.le]
  dsimp [seqB]; omega

/-- Equivalence between `PaperLib.Beatty.genSeq 1 2 0 φ n` and $\lfloor (\varphi + 2) n \rfloor$. -/
theorem genSeq_B_eq_floor_phi_add_two (n : ℕ) :
    PaperLib.Beatty.genSeq 1 2 0 φ n = ⌊(φ + 2) * (n : ℝ)⌋ := by
  rw [PaperLib.Beatty.genSeq_def, one_mul, add_zero,
    show (φ + 2) * (n : ℝ) = (n : ℝ) * φ + (2 * (n : ℤ) : ℤ) by push_cast; ring,
    Int.floor_add_intCast]

/-- **Generalized Beatty characterization of type $\mathrm{C}$** (Dekking 2020, Theorem 5.1):
for $N \in \mathbb{N}$, $T(N) = \mathrm{C}$ if and only if $N = \lfloor n \varphi \rfloor + 2n + 1$
for some $n \in \mathbb{N}$. -/
theorem dekkingCoding_eq_C_iff_beatty {N : ℕ} :
    dekkingCoding N = .C ↔ ∃ n : ℕ, (N : ℤ) = PaperLib.Beatty.genSeq 1 2 1 φ n := by
  rcases eq_or_ne N 0 with rfl | hN0
  · simp only [dekkingCoding_eq_C_iff, PaperLib.Nat.bergmanRep_zero, Finset.notMem_empty,
      false_iff]
    rintro ⟨n, h⟩
    rw [PaperLib.Beatty.genSeq_eq_natSeq Real.goldenRatio_pos.le] at h
    omega
  · have hN1 : 1 ≤ N := Nat.pos_of_ne_zero hN0
    rw [dekkingCoding_eq_beattyCoding hN1, (beattyCoding_eq_iff hN1).2.2.1]
    refine exists_congr fun n ↦ ?_
    rw [PaperLib.Beatty.genSeq_eq_natSeq Real.goldenRatio_pos.le]
    dsimp [seqC]; omega

/-- **Generalized Beatty characterization of type $\mathrm{D}$** (Dekking 2020, Remark 5.1):
for $N \in \mathbb{N}$, $T(N) = \mathrm{D}$ if and only if
$N = 3 \lfloor n \varphi \rfloor + n + 1$ for some $n \ge 1$. -/
theorem dekkingCoding_eq_D_iff_beatty {N : ℕ} :
    dekkingCoding N = .D ↔ ∃ n ≥ 1, (N : ℤ) = PaperLib.Beatty.genSeq 3 1 1 φ n := by
  rcases eq_or_ne N 0 with rfl | hN0
  · simp only [dekkingCoding_eq_D_iff, PaperLib.Nat.bergmanRep_zero, Finset.notMem_empty,
      false_iff]
    rintro ⟨n, hn1, h⟩
    rw [PaperLib.Beatty.genSeq_eq_natSeq Real.goldenRatio_pos.le] at h
    omega
  · have hN1 : 1 ≤ N := Nat.pos_of_ne_zero hN0
    rw [dekkingCoding_eq_beattyCoding hN1, (beattyCoding_eq_iff hN1).2.2.2]
    refine exists_congr fun n ↦ and_congr_right fun _ ↦ ?_
    rw [PaperLib.Beatty.genSeq_eq_natSeq Real.goldenRatio_pos.le]
    dsimp [seqD]; omega

/-- **Generalized Beatty characterization of $d_0(N) = 1$** ($0 \in \beta(N)$):
$0 \in \beta(N) \iff \exists n \in \mathbb{N},\; N = \lfloor n \varphi \rfloor + 2n + 1$. -/
theorem zero_mem_bergmanRep_iff_beatty {N : ℕ} :
    0 ∈ PaperLib.Nat.bergmanRep N ↔ ∃ n : ℕ, (N : ℤ) = PaperLib.Beatty.genSeq 1 2 1 φ n := by
  rw [← dekkingCoding_eq_C_iff, dekkingCoding_eq_C_iff_beatty]

/-- **Generalized Beatty characterization of $d_{-1}(N) = 1$** ($-1 \in \beta(N)$):
$-1 \in \beta(N) \iff \exists n \ge 1,\; N = 3 \lfloor n \varphi \rfloor + n + 1$. -/
theorem neg_one_mem_bergmanRep_iff_beatty {N : ℕ} :
    -1 ∈ PaperLib.Nat.bergmanRep N ↔ ∃ n ≥ 1, (N : ℤ) = PaperLib.Beatty.genSeq 3 1 1 φ n := by
  rw [← dekkingCoding_eq_D_iff, dekkingCoding_eq_D_iff_beatty]

/-- **Successor transition $\mathrm{A} \leftrightarrow \mathrm{B}$** (Dekking 2020, Theorem 5.2):
for every $N \ge 1$, $T(N) = \mathrm{A}$ if and only if $T(N + 1) = \mathrm{B}$. -/
theorem dekkingCoding_eq_A_iff_succ_eq_B {N : ℕ} (hN : 1 ≤ N) :
    dekkingCoding N = .A ↔ dekkingCoding (N + 1) = .B := by
  rw [dekkingCoding_eq_A_iff_beatty, dekkingCoding_eq_B_iff_beatty (by omega)]
  refine exists_congr fun n ↦ and_congr_right fun _ ↦ ?_
  rw [PaperLib.Beatty.genSeq_def, PaperLib.Beatty.genSeq_def]
  push_cast
  constructor <;> intro h <;> linarith

end PaperLib.BasePhi
