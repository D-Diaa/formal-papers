module

public import PaperLib.NumberTheory.DiophantineApproximation.GoldenRatioExpansion.QuadraticRing
public import PaperLib.NumberTheory.DiophantineApproximation.GoldenRatioExpansion.Renyi

import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Set.Finite.Basic

/-!
# Frougny–Solomyak and Bergman Finiteness Theorem

This module proves the Frougny–Solomyak characterization of nonnegative elements of `ℤ[φ]` and
Bergman's finiteness theorem for base-`φ` expansions of natural numbers:

1. For every `x ≥ 0`, the canonical Rényi exponent support `PaperLib.Real.renyiGoldenSupport x` is
   finite if and only if `x ∈ PaperLib.Real.goldenIntSubring` (`ℤ[φ]`).
2. For every natural number `n ∈ ℕ`, the finite non-adjacent exponent set
   `S(n) = PaperLib.Real.natGoldenFinset n` satisfies `∑ i ∈ S(n), φ ^ i = ∑ i ∈ S(n), ψ ^ i = n`.
3. Every positive integer `n ≥ 1` admits a unique canonical interval base-`φ` representation
   `n = ∑_{a ≤ i ≤ b} e_i φ^i` with `a ≤ b`, `e_a = e_b = 1`, and no adjacent `1`s.
4. Benchmark evaluation for `n = 5`: `5 = φ ^ 3 + φ ^ (-1) + φ ^ (-4)` with
   `PaperLib.Real.natGoldenFinset 5 = {-4, -1, 3}`, `PaperLib.Real.goldenMinExp 5 = -4`, and
   `PaperLib.Real.goldenMaxExp 5 = 3`.

## Main declarations

* `PaperLib.Real.finite_renyiGoldenSupport_iff_mem_goldenIntSubring`: Frougny–Solomyak finiteness
  criterion `(renyiGoldenSupport x).Finite ↔ x ∈ goldenIntSubring` for `0 ≤ x`.
* `PaperLib.Real.renyiGoldenFinset`, `PaperLib.Real.coe_renyiGoldenFinset`,
  `PaperLib.Real.mem_renyiGoldenFinset_iff`, `PaperLib.Real.isNonAdjacent_renyiGoldenFinset`,
  `PaperLib.Real.sum_renyiGoldenFinset`, `PaperLib.Real.renyiGoldenFinset_eq_iff`: bundled finite
  exponent support `Finset ℤ` for `0 ≤ x ∈ ℤ[φ]`.
* `PaperLib.Real.finite_renyiGoldenSupport_natCast`, `PaperLib.Real.natGoldenFinset`,
  `PaperLib.Real.coe_natGoldenFinset`, `PaperLib.Real.mem_natGoldenFinset_iff`,
  `PaperLib.Real.natGoldenFinset_zero`, `PaperLib.Real.natGoldenFinset_nonempty`,
  `PaperLib.Real.isNonAdjacent_natGoldenFinset`, `PaperLib.Real.sum_natGoldenFinset`,
  `PaperLib.Real.sum_goldenConj_natGoldenFinset`, `PaperLib.Real.natGoldenFinset_eq_iff`:
  Bergman's finiteness theorem and Galois-conjugate sum invariance on `ℕ`.
* `PaperLib.Real.goldenMinExp`, `PaperLib.Real.goldenMaxExp`, `PaperLib.Real.goldenMinExp_def`,
  `PaperLib.Real.goldenMaxExp_def`, `PaperLib.Real.goldenMinExp_le_goldenMaxExp`,
  `PaperLib.Real.goldenMinExp_mem_natGoldenFinset`,
  `PaperLib.Real.goldenMaxExp_mem_natGoldenFinset`, `PaperLib.Real.goldenMinExp_le_of_mem`,
  `PaperLib.Real.le_goldenMaxExp_of_mem`, `PaperLib.Real.renyiGoldenDigits_goldenMinExp`,
  `PaperLib.Real.renyiGoldenDigits_goldenMaxExp`,
  `PaperLib.Real.renyiGoldenDigits_eq_zero_of_lt_goldenMinExp`,
  `PaperLib.Real.renyiGoldenDigits_eq_zero_of_goldenMaxExp_lt`,
  `PaperLib.Real.sum_Icc_goldenMinExp_goldenMaxExp`,
  `PaperLib.Real.existsUnique_canonical_interval_golden_rep`: canonical interval endpoints and
  uniqueness of finite interval representations for `n ≥ 1`.
* `PaperLib.Real.natGoldenFinset_five`, `PaperLib.Real.renyiGoldenSupport_five`,
  `PaperLib.Real.goldenMinExp_five`, `PaperLib.Real.goldenMaxExp_five`: benchmark evaluation
  `5 = φ ^ 3 + φ ^ (-1) + φ ^ (-4)`.

## References

* J.-P. Allouche and J. Shallit, *Automatic Sequences: Theory, Applications, Generalizations*,
  Cambridge University Press, 2003. DOI: `10.1017/cbo9780511546563`.
* M. Baake and U. Grimm, *Aperiodic Order*, Encyclopedia of Mathematics and its Applications 149,
  Cambridge University Press, 2013. DOI: `10.1017/cbo9781139025256`.
* G. Bergman, *A Number System with an Irrational Base*, Mathematics Magazine (1957).
  DOI: `10.1080/19300980.1957.12467541`.
* C. Frougny and B. Solomyak, *Finite beta-expansions*,
  Ergodic Theory and Dynamical Systems (1992). DOI: `10.1017/s0143385700007057`.
* A. Rényi, *Representations for real numbers and their ergodic properties*,
  Acta Mathematica Academiae Scientiarum Hungaricae (1957). DOI: `10.1007/bf02020331`.
-/

public section

noncomputable section

namespace PaperLib.Real

open _root_.Real

/-! ### Private helpers for Frougny–Solomyak finiteness -/

private theorem fin2_eq_zero_or_one (d : Fin 2) : d = 0 ∨ d = 1 := by
  match d with
  | 0 => exact Or.inl rfl
  | 1 => exact Or.inr rfl

private theorem int_csSup_mem {S : Set ℤ} (hne : S.Nonempty) (hbdd : BddAbove S) :
    sSup S ∈ S := by
  obtain ⟨k, hk_mem, hk_gt⟩ := exists_lt_of_lt_csSup hne (sub_one_lt (sSup S))
  have hkj : k = sSup S := by
    have := le_csSup hbdd hk_mem
    omega
  rwa [← hkj]

private theorem infinite_inter_Iio_of_infinite_bddAbove {E : Set ℤ} (hinf : E.Infinite)
    (hbdd : BddAbove E) (A : ℤ) : (E ∩ Set.Iio A).Infinite := by
  obtain ⟨B, hB⟩ := hbdd
  have hfin_ge : (E ∩ Set.Ici A).Finite := by
    refine (Set.finite_Icc A B).subset ?_
    rintro i ⟨hiE, hiA⟩
    exact ⟨hiA, hB hiE⟩
  intro hfin_lt
  refine hinf ((hfin_ge.union hfin_lt).subset ?_)
  intro i hi
  rcases lt_or_ge i A with hlt | hge
  · exact Or.inr ⟨hi, hlt⟩
  · exact Or.inl ⟨hi, hge⟩

private def decEnumOfBddAbove (E : Set ℤ) : ℕ → ℤ
  | 0 => sSup E
  | k + 1 => sSup (E ∩ Set.Iio (decEnumOfBddAbove E k))

private theorem decEnumOfBddAbove_mem {E : Set ℤ} (hinf : E.Infinite) (hbdd : BddAbove E) :
    ∀ k : ℕ, decEnumOfBddAbove E k ∈ E
  | 0 => int_csSup_mem hinf.nonempty hbdd
  | k + 1 => by
    have hinf' := infinite_inter_Iio_of_infinite_bddAbove hinf hbdd (decEnumOfBddAbove E k)
    have hbdd' : BddAbove (E ∩ Set.Iio (decEnumOfBddAbove E k)) := hbdd.mono Set.inter_subset_left
    exact (int_csSup_mem hinf'.nonempty hbdd').1

private theorem decEnumOfBddAbove_succ_lt {E : Set ℤ} (hinf : E.Infinite) (hbdd : BddAbove E)
    (k : ℕ) : decEnumOfBddAbove E (k + 1) < decEnumOfBddAbove E k := by
  have hinf' := infinite_inter_Iio_of_infinite_bddAbove hinf hbdd (decEnumOfBddAbove E k)
  have hbdd' : BddAbove (E ∩ Set.Iio (decEnumOfBddAbove E k)) := hbdd.mono Set.inter_subset_left
  exact (int_csSup_mem hinf'.nonempty hbdd').2

private theorem decEnumOfBddAbove_strictAnti {E : Set ℤ} (hinf : E.Infinite)
    (hbdd : BddAbove E) : StrictAnti (decEnumOfBddAbove E) :=
  strictAnti_nat_of_succ_lt (decEnumOfBddAbove_succ_lt hinf hbdd)

private theorem decEnumOfBddAbove_surj_aux {E : Set ℤ} (hinf : E.Infinite) (hbdd : BddAbove E) :
    ∀ (n k : ℕ) {z : ℤ}, z ∈ E → z ≤ decEnumOfBddAbove E k →
      (decEnumOfBddAbove E k - z).toNat ≤ n → ∃ k' : ℕ, decEnumOfBddAbove E k' = z
  | 0, k, z, _, hle, hn => by
    have h0 : decEnumOfBddAbove E k - z ≤ 0 := by omega
    exact ⟨k, by omega⟩
  | n + 1, k, z, hzE, hle, hn => by
    rcases eq_or_lt_of_le hle with rfl | hlt
    · exact ⟨k, rfl⟩
    · have hbdd' : BddAbove (E ∩ Set.Iio (decEnumOfBddAbove E k)) :=
        hbdd.mono Set.inter_subset_left
      have hle' : z ≤ decEnumOfBddAbove E (k + 1) := le_csSup hbdd' ⟨hzE, hlt⟩
      have hsucc_lt : decEnumOfBddAbove E (k + 1) < decEnumOfBddAbove E k :=
        decEnumOfBddAbove_succ_lt hinf hbdd k
      exact decEnumOfBddAbove_surj_aux hinf hbdd n (k + 1) hzE hle' (by omega)

private theorem decEnumOfBddAbove_surj {E : Set ℤ} (hinf : E.Infinite) (hbdd : BddAbove E)
    {z : ℤ} (hzE : z ∈ E) : ∃ k : ℕ, decEnumOfBddAbove E k = z := by
  have hle0 : z ≤ decEnumOfBddAbove E 0 := le_csSup hbdd hzE
  exact decEnumOfBddAbove_surj_aux hinf hbdd (decEnumOfBddAbove E 0 - z).toNat 0 hzE hle0
    (le_refl _)

private theorem tsum_Iio_eq_sub_sum_Icc {e : ℤ → Fin 2} (he : IsAdmissibleGoldenDigits e)
    {B m : ℤ} (hB : ∀ i : ℤ, B < i → e i = 0) :
    (∑' i : ℤ, if i < m then (e i : ℝ) * goldenRatio ^ i else 0) =
      goldenDigitsEval e - ∑ i ∈ Finset.Icc m B, (e i : ℝ) * goldenRatio ^ i := by
  let f : ℤ → ℝ := fun i ↦ (e i : ℝ) * goldenRatio ^ i
  have hf : Summable f := he.summable
  have hlt : Summable (fun i : ℤ ↦ if i < m then f i else 0) :=
    (hf.indicator {i : ℤ | i < m}).congr fun i ↦ by simp [Set.indicator]
  have hge : Summable (fun i : ℤ ↦ if m ≤ i then f i else 0) :=
    (hf.indicator {i : ℤ | m ≤ i}).congr fun i ↦ by simp [Set.indicator]
  have hsplit : goldenDigitsEval e =
      (∑' i : ℤ, if i < m then f i else 0) + (∑' i : ℤ, if m ≤ i then f i else 0) := by
    rw [goldenDigitsEval_def, ← hlt.tsum_add hge]
    refine tsum_congr fun i ↦ ?_
    rcases lt_or_ge i m with h1 | h2
    · simp [f, h1, not_le.mpr h1]
    · simp [f, h2, not_lt.mpr h2]
  have hfin : (∑' i : ℤ, if m ≤ i then f i else 0) = ∑ i ∈ Finset.Icc m B, f i := by
    have heq : (fun i : ℤ ↦ if m ≤ i then f i else 0) =
        (Finset.Icc m B : Set ℤ).indicator f := by
      ext i
      simp only [Finset.mem_coe, Finset.mem_Icc, Set.indicator]
      by_cases h1 : m ≤ i
      · by_cases h2 : i ≤ B
        · simp [h1, h2]
        · have hiB : B < i := not_le.mp h2
          simp [h1, h2, f, hB i hiB]
      · simp [h1]
    rw [heq, ← tsum_subtype (Finset.Icc m B : Set ℤ) f]
    exact Finset.tsum_subtype' (Finset.Icc m B) f
  linarith

private theorem isAdmissibleGoldenDigits_negShift {e : ℤ → Fin 2}
    (he : IsAdmissibleGoldenDigits e) (m : ℤ) :
    IsAdmissibleGoldenDigits (fun j : ℤ ↦ if j < 0 then e (m + j) else 0) := by
  obtain ⟨_, hnadj, htail⟩ := (isAdmissibleGoldenDigits_def e).mp he
  rw [isAdmissibleGoldenDigits_def]
  refine ⟨⟨-1, fun j hj ↦ ite_eq_right fun hlt ↦ by omega⟩, ?_, ?_⟩
  · intro j hj
    have hj0 : j < 0 := by
      by_contra hnot
      simp [hnot] at hj
    simp only [hj0, ↓reduceIte] at hj
    have hj1 : j - 1 < 0 := by omega
    simp only [hj1, ↓reduceIte]
    simpa [show m + j - 1 = m + (j - 1) by ring] using hnadj (m + j) hj
  · rintro ⟨j₀, hj₀⟩
    have hj0 : j₀ < 0 := by
      have h0 := (hj₀ 0).1
      by_contra hnot
      simp [hnot] at h0
    refine htail ⟨m + j₀, fun i ↦ ⟨?_, ?_⟩⟩
    · have hi1 : j₀ - 2 * (i : ℤ) < 0 := by omega
      have h1 := (hj₀ i).1
      simp only [hi1, ↓reduceIte] at h1
      simpa [show m + j₀ - 2 * (i : ℤ) = m + (j₀ - 2 * (i : ℤ)) by ring] using h1
    · have hi2 : j₀ - 2 * (i : ℤ) - 1 < 0 := by omega
      have h2 := (hj₀ i).2
      simp only [hi2, ↓reduceIte] at h2
      simpa [show m + j₀ - 2 * (i : ℤ) - 1 = m + (j₀ - 2 * (i : ℤ) - 1) by ring] using h2

private theorem goldenDigitsEval_negShift {e : ℤ → Fin 2} (m : ℤ) :
    goldenDigitsEval (fun j : ℤ ↦ if j < 0 then e (m + j) else 0) =
      goldenRatio ^ (-m) * (∑' i : ℤ, if i < m then (e i : ℝ) * goldenRatio ^ i else 0) := by
  rw [goldenDigitsEval_def, ← tsum_mul_left]
  let σ : ℤ ≃ ℤ := Equiv.addLeft (-m)
  rw [← σ.tsum_eq]
  refine tsum_congr fun i ↦ ?_
  dsimp only [σ, Equiv.coe_addLeft]
  by_cases hi : i < m
  · have hmi : -m + i < 0 := by omega
    simp only [hi, hmi, ↓reduceIte, add_neg_cancel_left]
    rw [zpow_add₀ goldenRatio_ne_zero]
    ring
  · have hmi : ¬ -m + i < 0 := by omega
    simp [hi, hmi]

private theorem sum_Ico_even_nonadj_le {e : ℤ → Fin 2}
    (hnadj : ∀ i : ℤ, e i = 1 → e (i - 1) = 0) (m : ℤ) :
    ∀ q : ℕ,
      (∑ i ∈ Finset.Ico (m - 2 * (q : ℤ)) m, (e i : ℝ) * goldenRatio ^ (-i)) ≤
        goldenRatio ^ (-m + 1) * (goldenRatio ^ (2 * (q : ℤ)) - 1)
  | 0 => by simp
  | q + 1 => by
    let a : ℤ := m - 2 * (q : ℤ)
    have hle1 : m - 2 * ((q + 1 : ℕ) : ℤ) ≤ a := by dsimp [a]; omega
    have hle2 : a ≤ m := by dsimp [a]; omega
    rw [← Finset.Ico_union_Ico_eq_Ico hle1 hle2,
      Finset.sum_union (Finset.Ico_disjoint_Ico_consecutive _ _ _)]
    have hico2 : Finset.Ico (m - 2 * ((q + 1 : ℕ) : ℤ)) a = {a - 2, a - 1} := by
      ext i
      simp only [Finset.mem_Ico, Finset.mem_insert, Finset.mem_singleton]
      dsimp [a]
      omega
    have hstep : (∑ i ∈ Finset.Ico (m - 2 * ((q + 1 : ℕ) : ℤ)) a,
        (e i : ℝ) * goldenRatio ^ (-i)) ≤ goldenRatio ^ (-a + 2) := by
      rw [hico2, Finset.sum_pair (by omega : a - 2 ≠ a - 1)]
      have hneg2 : -(a - 2) = -a + 2 := by ring
      have hneg1 : -(a - 1) = -a + 1 := by ring
      rw [hneg2, hneg1]
      rcases fin2_eq_zero_or_one (e (a - 1)) with h0 | h1
      · rw [h0]
        simp only [Fin.val_zero, Nat.cast_zero, zero_mul, add_zero]
        have he2 : (e (a - 2) : ℝ) ≤ 1 := by
          rcases fin2_eq_zero_or_one (e (a - 2)) with h2 | h2 <;> simp [h2]
        exact mul_le_of_le_one_left (goldenRatio_zpow_pos _).le he2
      · have h2 : e (a - 2) = 0 := by
          simpa [show a - 1 - 1 = a - 2 by ring] using hnadj (a - 1) h1
        rw [h2, h1]
        simp only [Fin.val_zero, Nat.cast_zero, zero_mul, Fin.val_one, Nat.cast_one, one_mul,
          zero_add]
        exact (goldenRatio_zpow_strictMono (by omega : -a + 1 < -a + 2)).le
    have hih := sum_Ico_even_nonadj_le hnadj m q
    have hadd2 := goldenRatio_zpow_add_two_eq (-m + 2 * (q : ℤ) + 1)
    rw [show -m + 2 * (q : ℤ) + 1 + 1 = -m + 2 * (q : ℤ) + 2 by ring] at hadd2
    have hexp1 : -a + 2 = -m + 2 * (q : ℤ) + 2 := by dsimp [a]; ring
    have hexp2 : -m + 1 + 2 * (q : ℤ) = -m + 2 * (q : ℤ) + 1 := by ring
    have hexp3 : -m + 2 * (q : ℤ) + 1 + 2 = -m + 1 + 2 * ((q + 1 : ℕ) : ℤ) := by
      push_cast; ring
    have hmul1 : goldenRatio ^ (-m + 1) * goldenRatio ^ (2 * (q : ℤ)) =
        goldenRatio ^ (-m + 2 * (q : ℤ) + 1) := by
      rw [← zpow_add₀ goldenRatio_ne_zero, hexp2]
    have hmul2 : goldenRatio ^ (-m + 1) * goldenRatio ^ (2 * ((q + 1 : ℕ) : ℤ)) =
        goldenRatio ^ (-m + 2 * (q : ℤ) + 1 + 2) := by
      rw [← zpow_add₀ goldenRatio_ne_zero, hexp3]
    rw [hexp1] at hstep
    dsimp only [a]
    linarith

/-! ### Part 1: Frougny–Solomyak characterization for `ℤ[φ]` -/

/-- **Frougny–Solomyak characterization for `ℤ[φ]`**: for every nonnegative real number `x ≥ 0`,
its canonical Rényi exponent support set `PaperLib.Real.renyiGoldenSupport x` is finite if and
only if `x ∈ PaperLib.Real.goldenIntSubring`. -/
theorem finite_renyiGoldenSupport_iff_mem_goldenIntSubring {x : ℝ} (hx : 0 ≤ x) :
    (renyiGoldenSupport x).Finite ↔ x ∈ goldenIntSubring := by
  refine ⟨fun hfin ↦ ?_, fun hx_ring ↦ ?_⟩
  · let S : Finset ℤ := hfin.toFinset
    have hS_coe : (S : Set ℤ) = renyiGoldenSupport x := hfin.coe_toFinset
    have hS_nadj : IsNonAdjacentIntSet (S : Set ℤ) := by
      rw [isNonAdjacentIntSet_def, hS_coe]
      exact fun i hi ↦ renyiGoldenSupport_nonadjacent hx hi
    have hS_sum : ∑ i ∈ S, goldenRatio ^ i = x :=
      (renyiGoldenSupport_eq_coe_finset_iff hx hS_nadj).mp hS_coe.symm
    rw [← hS_sum]
    exact sum_mem fun i _ ↦ goldenRatio_zpow_mem_goldenIntSubring i
  · by_contra hnotfin
    have hinf : (renyiGoldenSupport x).Infinite := hnotfin
    let e : ℤ → Fin 2 := renyiGoldenDigits x
    have hadm : IsAdmissibleGoldenDigits e := isAdmissibleGoldenDigits_renyiGoldenDigits hx
    obtain ⟨⟨B, hB⟩, hnadj, _⟩ := (isAdmissibleGoldenDigits_def e).mp hadm
    have heval : goldenDigitsEval e = x := goldenDigitsEval_renyiGoldenDigits hx
    have hbdd : BddAbove (renyiGoldenSupport x) := renyiGoldenSupport_bddAbove hx
    let m : ℕ → ℤ := decEnumOfBddAbove (renyiGoldenSupport x)
    have hm_mem : ∀ k : ℕ, m k ∈ renyiGoldenSupport x := decEnumOfBddAbove_mem hinf hbdd
    have hm_anti : StrictAnti m := decEnumOfBddAbove_strictAnti hinf hbdd
    have hm_surj : ∀ z ∈ renyiGoldenSupport x, ∃ k : ℕ, m k = z :=
      fun _ hz ↦ decEnumOfBddAbove_surj hinf hbdd hz
    have hm_le_B : ∀ k : ℕ, m k ≤ B := fun k ↦ by
      by_contra hgt
      have h0 := hB (m k) (not_le.mp hgt)
      have h1 : e (m k) = 1 := hm_mem k
      rw [h0] at h1
      cases h1
    let r : ℕ → ℝ := fun k ↦ ∑' i : ℤ, if i < m k then (e i : ℝ) * goldenRatio ^ i else 0
    let u : ℕ → ℝ := fun k ↦ goldenRatio ^ (-m k) * r k
    let zr : ℕ → goldenIntSubring := fun k ↦
      ⟨x, hx_ring⟩ - ∑ i ∈ Finset.Icc (m k) B,
        if e i = 1 then ⟨goldenRatio ^ i, goldenRatio_zpow_mem_goldenIntSubring i⟩ else 0
    let zu : ℕ → goldenIntSubring := fun k ↦
      ⟨goldenRatio ^ (-m k), goldenRatio_zpow_mem_goldenIntSubring (-m k)⟩ * zr k
    have hzr_coe : ∀ k : ℕ, (zr k : ℝ) = r k := fun k ↦ by
      have hr_eq := tsum_Iio_eq_sub_sum_Icc hadm (m := m k) hB
      dsimp only [zr, r]
      push_cast
      rw [hr_eq, heval]
      congr 1
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rcases fin2_eq_zero_or_one (e i) with h0 | h1
      · simp [h0]
      · simp [h1]
    have hzu_coe : ∀ k : ℕ, (zu k : ℝ) = u k := fun k ↦ by
      dsimp only [zu, u]
      rw [Subring.coe_mul, hzr_coe]
    have hr_pos : ∀ k : ℕ, 0 < r k := fun k ↦ by
      let f : ℤ → ℝ := fun i ↦ if i < m k then (e i : ℝ) * goldenRatio ^ i else 0
      have hf_sum : Summable f :=
        (hadm.summable.indicator {i : ℤ | i < m k}).congr fun i ↦ by simp [f, Set.indicator]
      have hlt_mk : m (k + 1) < m k := hm_anti (Nat.lt_succ_self k)
      have he_mk1 : e (m (k + 1)) = 1 := hm_mem (k + 1)
      have hterm : f (m (k + 1)) = goldenRatio ^ (m (k + 1)) := by
        simp [f, hlt_mk, he_mk1]
      have hle : f (m (k + 1)) ≤ ∑' i : ℤ, f i :=
        hf_sum.le_tsum (m (k + 1)) fun i _ ↦ by
          dsimp [f]
          split_ifs
          · exact mul_nonneg (Nat.cast_nonneg _) (goldenRatio_zpow_pos i).le
          · exact le_refl 0
      rw [hterm] at hle
      exact (goldenRatio_zpow_pos _).trans_le hle
    have hr_lt : ∀ k : ℕ, r k < goldenRatio ^ (m k - 1) := fun k ↦ by
      have he_mk : e (m k) = 1 := hm_mem k
      have he_pred : e (m k - 1) = 0 := hnadj (m k) he_mk
      have heq : r k = ∑' i : ℤ, if i < m k - 1 then (e i : ℝ) * goldenRatio ^ i else 0 := by
        dsimp only [r]
        refine tsum_congr fun i ↦ ?_
        rcases lt_trichotomy i (m k - 1) with h1 | rfl | h2
        · have h1' : i < m k := by omega
          simp [h1, h1']
        · have h1' : m k - 1 < m k := by omega
          simp [h1', he_pred]
        · have h1' : ¬ i < m k := by omega
          have h2' : ¬ i < m k - 1 := by omega
          simp [h1', h2']
      rw [heq]
      exact hadm.tsum_Iio_lt (m k - 1)
    have hu_bounds : ∀ k : ℕ, 0 < u k ∧ u k < 1 := fun k ↦ by
      refine ⟨mul_pos (goldenRatio_zpow_pos _) (hr_pos k), ?_⟩
      calc goldenRatio ^ (-m k) * r k
          < goldenRatio ^ (-m k) * goldenRatio ^ (m k - 1) :=
            mul_lt_mul_of_pos_left (hr_lt k) (goldenRatio_zpow_pos _)
        _ = goldenRatio ^ (-1 : ℤ) := by
            rw [← zpow_add₀ goldenRatio_ne_zero]
            congr 1
            ring
        _ < 1 := by simpa using goldenRatio_zpow_strictMono (show (-1 : ℤ) < 0 by decide)
    let C : ℝ := max 1 (goldenRatio ^ B * |goldenIntConj ⟨x, hx_ring⟩| +
      ∑' s : ℕ, (goldenRatio⁻¹) ^ s)
    have hgeom_sum : Summable (fun s : ℕ ↦ (goldenRatio⁻¹) ^ s) :=
      summable_geometric_of_lt_one (inv_nonneg.mpr goldenRatio_pos.le)
        (inv_lt_one_of_one_lt₀ one_lt_goldenRatio)
    have hzu_mem_box : ∀ k : ℕ,
        zu k ∈ {z : goldenIntSubring | |(z : ℝ)| ≤ C ∧ |goldenIntConj z| ≤ C} := fun k ↦ by
      refine ⟨?_, ?_⟩
      · rw [hzu_coe, abs_of_pos (hu_bounds k).1]
        exact (hu_bounds k).2.le.trans (le_max_left _ _)
      · have hconj : goldenIntConj (zu k) =
            goldenConj ^ (-m k) * goldenIntConj ⟨x, hx_ring⟩ -
              ∑ i ∈ Finset.Icc (m k) B, if e i = 1 then goldenConj ^ (i - m k) else 0 := by
          dsimp only [zu, zr]
          rw [map_mul, map_sub, map_sum, goldenIntConj_zpow, mul_sub, Finset.mul_sum]
          congr 1
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rcases fin2_eq_zero_or_one (e i) with h0 | h1
          · simp [h0]
          · simp only [h1, ↓reduceIte, goldenIntConj_zpow, ← zpow_add₀ goldenConj_ne_zero]
            congr 1
            ring
        have h1 : |goldenConj ^ (-m k) * goldenIntConj ⟨x, hx_ring⟩| ≤
            goldenRatio ^ B * |goldenIntConj ⟨x, hx_ring⟩| := by
          rw [abs_mul, abs_goldenConj_zpow, neg_neg]
          exact mul_le_mul_of_nonneg_right
            (goldenRatio_zpow_strictMono.monotone (hm_le_B k)) (abs_nonneg _)
        let N : ℕ := (B - m k + 1).toNat
        have hIcc_eq : Finset.Icc (m k) B =
            (Finset.range N).image (fun s : ℕ ↦ m k + (s : ℤ)) := by
          have hmkB := hm_le_B k
          ext i
          simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
          refine ⟨fun ⟨_, _⟩ ↦ ⟨(i - m k).toNat, by dsimp [N]; omega, by omega⟩, ?_⟩
          rintro ⟨s, hs, rfl⟩
          dsimp [N] at hs
          omega
        have h2 : |∑ i ∈ Finset.Icc (m k) B, if e i = 1 then goldenConj ^ (i - m k) else 0| ≤
            ∑' s : ℕ, (goldenRatio⁻¹) ^ s := by
          rw [hIcc_eq, Finset.sum_image (fun a _ b _ hab ↦ by omega)]
          calc |∑ s ∈ Finset.range N,
                  if e (m k + (s : ℤ)) = 1 then goldenConj ^ (m k + (s : ℤ) - m k) else 0|
              ≤ ∑ s ∈ Finset.range N,
                  |if e (m k + (s : ℤ)) = 1 then goldenConj ^ (m k + (s : ℤ) - m k) else 0| :=
                Finset.abs_sum_le_sum_abs _ _
            _ ≤ ∑ s ∈ Finset.range N, (goldenRatio⁻¹) ^ s := by
                refine Finset.sum_le_sum fun s _ ↦ ?_
                have hexp : m k + (s : ℤ) - m k = (s : ℤ) := by ring
                rw [hexp]
                split_ifs
                · rw [abs_goldenConj_zpow, zpow_neg, zpow_natCast, inv_pow]
                · simp only [abs_zero]
                  positivity
            _ ≤ ∑' s : ℕ, (goldenRatio⁻¹) ^ s :=
                hgeom_sum.sum_le_tsum (Finset.range N) fun s _ ↦ by positivity
        have htri : |goldenIntConj (zu k)| ≤
            |goldenConj ^ (-m k) * goldenIntConj ⟨x, hx_ring⟩| +
              |∑ i ∈ Finset.Icc (m k) B, if e i = 1 then goldenConj ^ (i - m k) else 0| := by
          rw [hconj]
          exact abs_sub _ _
        exact (htri.trans (add_le_add h1 h2)).trans (le_max_right _ _)
    have hbox_fin : {z : goldenIntSubring | |(z : ℝ)| ≤ C ∧ |goldenIntConj z| ≤ C}.Finite :=
      finite_goldenIntSubring_of_abs_le C
    let fbox : ℕ → {z : goldenIntSubring | |(z : ℝ)| ≤ C ∧ |goldenIntConj z| ≤ C} :=
      fun k ↦ ⟨zu k, hzu_mem_box k⟩
    have hfin_box : Finite {z : goldenIntSubring | |(z : ℝ)| ≤ C ∧ |goldenIntConj z| ≤ C} :=
      hbox_fin.to_subtype
    obtain ⟨k₁, k₂, hne, hfeq⟩ := @Finite.exists_ne_map_eq_of_infinite _ _ _ hfin_box fbox
    have hzueq : zu k₁ = zu k₂ := congrArg Subtype.val hfeq
    obtain ⟨k, l, hkl, hu_eq⟩ : ∃ k l : ℕ, k < l ∧ u k = u l := by
      rcases lt_trichotomy k₁ k₂ with hlt | rfl | hgt
      · exact ⟨k₁, k₂, hlt, by rw [← hzu_coe, ← hzu_coe, hzueq]⟩
      · exact absurd rfl hne
      · exact ⟨k₂, k₁, hgt, by rw [← hzu_coe, ← hzu_coe, hzueq]⟩
    let ashift : ℕ → ℤ → Fin 2 := fun n j ↦ if j < 0 then e (m n + j) else 0
    have hashift_eq : ashift k = ashift l := by
      refine (isAdmissibleGoldenDigits_negShift hadm (m k)).eq_of_goldenDigitsEval_eq
        (isAdmissibleGoldenDigits_negShift hadm (m l)) ?_
      rw [goldenDigitsEval_negShift (m k), goldenDigitsEval_negShift (m l)]
      exact hu_eq
    let d₀ : ℤ := m k - m l
    have hd₀_pos : 1 ≤ d₀ := by
      have := hm_anti hkl
      dsimp [d₀]
      omega
    have hml_sub_mem : m l - d₀ ∈ renyiGoldenSupport x := by
      have hneg : -d₀ < 0 := by omega
      have h1 := congrFun hashift_eq (-d₀)
      simp only [ashift, hneg, ↓reduceIte] at h1
      have hid1 : m k + -d₀ = m l := by dsimp [d₀]; ring
      have hid2 : m l + -d₀ = m l - d₀ := by ring
      rw [hid1, hid2] at h1
      rw [mem_renyiGoldenSupport_iff]
      change e (m l - d₀) = 1
      rw [← h1]
      exact hm_mem l
    obtain ⟨l', hml'⟩ := hm_surj (m l - d₀) hml_sub_mem
    have hashift_eq' : ashift l' = ashift k := by
      ext j
      by_cases hj : j < 0
      · have hj' : j - d₀ < 0 := by omega
        have h1 := congrFun hashift_eq (j - d₀)
        have h2 := congrFun hashift_eq j
        simp only [ashift, hj, hj', ↓reduceIte] at h1 h2 ⊢
        have hid1 : m l' + j = m l + (j - d₀) := by omega
        have hid2 : m k + (j - d₀) = m l + j := by dsimp [d₀]; ring
        rw [hid1, ← h1, hid2, ← h2]
      · simp [ashift, hj]
    have hu_eq' : u k = u l' := by
      dsimp only [ashift] at hashift_eq'
      change goldenRatio ^ (-m k) * r k = goldenRatio ^ (-m l') * r l'
      rw [← goldenDigitsEval_negShift (m k), ← goldenDigitsEval_negShift (m l'), hashift_eq']
    let q : ℕ := d₀.toNat
    have : 1 ≤ q := by dsimp [q]; omega
    let d : ℤ := 2 * (q : ℤ)
    have hd_eq : m k - m l' = d := by
      dsimp [d, q, d₀]
      omega
    have hml'_eq : m l' = m k - d := by omega
    have hrl'_eq : r l' = goldenRatio ^ (-d) * r k := by
      have hmul : goldenRatio ^ (m l') * u k = goldenRatio ^ (m l') * u l' :=
        congrArg (goldenRatio ^ (m l') * ·) hu_eq'
      dsimp only [u] at hmul
      calc r l'
          = (goldenRatio ^ (m l') * goldenRatio ^ (-m l')) * r l' := by
              rw [← zpow_add₀ goldenRatio_ne_zero, add_neg_cancel, zpow_zero, one_mul]
        _ = goldenRatio ^ (m l') * (goldenRatio ^ (-m l') * r l') := mul_assoc _ _ _
        _ = goldenRatio ^ (m l') * (goldenRatio ^ (-m k) * r k) := hmul.symm
        _ = (goldenRatio ^ (m l') * goldenRatio ^ (-m k)) * r k := (mul_assoc _ _ _).symm
        _ = goldenRatio ^ (-d) * r k := by
              rw [← zpow_add₀ goldenRatio_ne_zero, hml'_eq,
                show m k - d + -m k = -d by ring]
    have hdiff_real : (1 - goldenRatio ^ (-d)) * r k =
        ∑ i ∈ Finset.Ico (m k - d) (m k), (e i : ℝ) * goldenRatio ^ i := by
      have hrk := tsum_Iio_eq_sub_sum_Icc hadm (m := m k) hB
      have hrl' := tsum_Iio_eq_sub_sum_Icc hadm (m := m k - d) hB
      rw [← hml'_eq] at hrl'
      have hsub : r k - r l' =
          (∑ i ∈ Finset.Icc (m k - d) B, (e i : ℝ) * goldenRatio ^ i) -
            (∑ i ∈ Finset.Icc (m k) B, (e i : ℝ) * goldenRatio ^ i) := by
        dsimp only [r]
        rw [hrk, hrl', hml'_eq]
        ring
      have hunion : Finset.Icc (m k - d) B =
          Finset.Ico (m k - d) (m k) ∪ Finset.Icc (m k) B := by
        have hmkB := hm_le_B k
        ext i
        simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_Ico]
        omega
      have hdisj : Disjoint (Finset.Ico (m k - d) (m k)) (Finset.Icc (m k) B) := by
        rw [Finset.disjoint_left]
        intro i hi1 hi2
        simp only [Finset.mem_Ico, Finset.mem_Icc] at hi1 hi2
        omega
      rw [hunion, Finset.sum_union hdisj] at hsub
      linarith [hrl'_eq]
    let zdiff : goldenIntSubring :=
      (1 - ⟨goldenRatio ^ (-d), goldenRatio_zpow_mem_goldenIntSubring (-d)⟩) * zr k
    have hzdiff_eq : zdiff = ∑ i ∈ Finset.Ico (m k - d) (m k),
        if e i = 1 then ⟨goldenRatio ^ i, goldenRatio_zpow_mem_goldenIntSubring i⟩ else 0 := by
      ext
      dsimp only [zdiff]
      push_cast
      rw [hzr_coe, hdiff_real]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rcases fin2_eq_zero_or_one (e i) with h | h <;> simp [h]
    have hd_even : Even d := ⟨(q : ℤ), by dsimp [d]; ring⟩
    have hconj_eq : (1 - goldenRatio ^ d) * goldenIntConj (zr k) =
        ∑ i ∈ Finset.Ico (m k - d) (m k), if e i = 1 then goldenConj ^ i else 0 := by
      have hc := congrArg goldenIntConj hzdiff_eq
      dsimp only [zdiff] at hc
      rw [map_mul, map_sub, map_one, goldenIntConj_zpow, goldenConj_zpow_of_even hd_even.neg,
        neg_neg, map_sum] at hc
      rw [hc]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rcases fin2_eq_zero_or_one (e i) with h | h <;> simp [h]
    have hd_pos : (0 : ℤ) < d := by dsimp [d]; omega
    have hphi_d_gt : 1 < goldenRatio ^ d := by
      simpa using goldenRatio_zpow_strictMono hd_pos
    have hconj_bound : (goldenRatio ^ d - 1) * |goldenIntConj (zr k)| ≤
        goldenRatio ^ (-m k + 1) * (goldenRatio ^ d - 1) := by
      have habs := congrArg abs hconj_eq
      rw [abs_mul, abs_of_neg (sub_neg.mpr hphi_d_gt), neg_sub] at habs
      calc (goldenRatio ^ d - 1) * |goldenIntConj (zr k)|
          = |∑ i ∈ Finset.Ico (m k - d) (m k), if e i = 1 then goldenConj ^ i else 0| := habs
        _ ≤ ∑ i ∈ Finset.Ico (m k - d) (m k), |if e i = 1 then goldenConj ^ i else 0| :=
            Finset.abs_sum_le_sum_abs _ _
        _ = ∑ i ∈ Finset.Ico (m k - 2 * (q : ℤ)) (m k), (e i : ℝ) * goldenRatio ^ (-i) := by
            dsimp only [d]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rcases fin2_eq_zero_or_one (e i) with h0 | h1
            · simp [h0]
            · simp only [h1, ↓reduceIte, abs_goldenConj_zpow, Fin.val_one, Nat.cast_one, one_mul]
        _ ≤ goldenRatio ^ (-m k + 1) * (goldenRatio ^ (2 * (q : ℤ)) - 1) :=
            sum_Ico_even_nonadj_le hnadj (m k) q
    have hconj_le : |goldenIntConj (zr k)| ≤ goldenRatio ^ (-m k + 1) :=
      le_of_mul_le_mul_right (by linarith [hconj_bound]) (sub_pos.mpr hphi_d_gt)
    have hzr_ne : zr k ≠ 0 := fun hzero ↦ by
      have h0 : (zr k : ℝ) = 0 := congrArg Subtype.val hzero
      rw [hzr_coe] at h0; linarith [hr_pos k]
    have hnorm_ge : 1 ≤ |(zr k : ℝ) * goldenIntConj (zr k)| := one_le_abs_mul_goldenIntConj hzr_ne
    have hnorm_lt : |(zr k : ℝ) * goldenIntConj (zr k)| < 1 := by
      rw [abs_mul, hzr_coe, abs_of_pos (hr_pos k)]
      calc r k * |goldenIntConj (zr k)|
          ≤ r k * goldenRatio ^ (-m k + 1) := mul_le_mul_of_nonneg_left hconj_le (hr_pos k).le
        _ < goldenRatio ^ (m k - 1) * goldenRatio ^ (-m k + 1) :=
            mul_lt_mul_of_pos_right (hr_lt k) (goldenRatio_zpow_pos _)
        _ = 1 := by rw [← zpow_add₀ goldenRatio_ne_zero]; norm_num
    linarith

/-- The finite canonical Rényi exponent set `E(x) : Finset ℤ` of a nonnegative element
`x ∈ PaperLib.Real.goldenIntSubring`. -/
@[expose] noncomputable def renyiGoldenFinset {x : ℝ} (hx0 : 0 ≤ x) (hx : x ∈ goldenIntSubring) :
    Finset ℤ :=
  (finite_renyiGoldenSupport_iff_mem_goldenIntSubring hx0 |>.mpr hx).toFinset

@[simp]
theorem coe_renyiGoldenFinset {x : ℝ} (hx0 : 0 ≤ x) (hx : x ∈ goldenIntSubring) :
    (renyiGoldenFinset hx0 hx : Set ℤ) = renyiGoldenSupport x :=
  Set.Finite.coe_toFinset _

@[simp]
theorem mem_renyiGoldenFinset_iff {x : ℝ} (hx0 : 0 ≤ x) (hx : x ∈ goldenIntSubring) {i : ℤ} :
    i ∈ renyiGoldenFinset hx0 hx ↔ i ∈ renyiGoldenSupport x :=
  Set.Finite.mem_toFinset _

/-- For every `0 ≤ x ∈ ℤ[φ]`, `PaperLib.Real.renyiGoldenFinset hx0 hx` is a non-adjacent set of
integers. -/
theorem isNonAdjacent_renyiGoldenFinset {x : ℝ} (hx0 : 0 ≤ x) (hx : x ∈ goldenIntSubring) :
    IsNonAdjacentIntSet (renyiGoldenFinset hx0 hx : Set ℤ) := by
  rw [isNonAdjacentIntSet_def, coe_renyiGoldenFinset]
  exact fun i hi ↦ renyiGoldenSupport_nonadjacent hx0 hi

/-- For every `0 ≤ x ∈ ℤ[φ]`, summing `φ ^ i` over `i ∈ PaperLib.Real.renyiGoldenFinset hx0 hx`
equals `x`. -/
theorem sum_renyiGoldenFinset {x : ℝ} (hx0 : 0 ≤ x) (hx : x ∈ goldenIntSubring) :
    ∑ i ∈ renyiGoldenFinset hx0 hx, goldenRatio ^ i = x :=
  (renyiGoldenSupport_eq_coe_finset_iff hx0 (isNonAdjacent_renyiGoldenFinset hx0 hx)).mp
    (coe_renyiGoldenFinset hx0 hx).symm

/-- For `0 ≤ x ∈ ℤ[φ]` and a finite non-adjacent `S : Finset ℤ`,
`PaperLib.Real.renyiGoldenFinset hx0 hx = S` if and only if `∑ i ∈ S, φ ^ i = x`. -/
theorem renyiGoldenFinset_eq_iff {x : ℝ} (hx0 : 0 ≤ x) (hx : x ∈ goldenIntSubring)
    {S : Finset ℤ} (hnadj : IsNonAdjacentIntSet (S : Set ℤ)) :
    renyiGoldenFinset hx0 hx = S ↔ ∑ i ∈ S, goldenRatio ^ i = x := by
  rw [← Finset.coe_inj, coe_renyiGoldenFinset, renyiGoldenSupport_eq_coe_finset_iff hx0 hnadj]

/-! ### Part 2: Bergman's finiteness theorem and Galois conjugate invariance on `ℕ` -/

/-- **Bergman's finiteness theorem**: for every natural number `n : ℕ`, the canonical Rényi
exponent support set `PaperLib.Real.renyiGoldenSupport (n : ℝ)` is finite. -/
theorem finite_renyiGoldenSupport_natCast (n : ℕ) :
    (renyiGoldenSupport (n : ℝ)).Finite :=
  (finite_renyiGoldenSupport_iff_mem_goldenIntSubring (Nat.cast_nonneg n)).mpr
    (natCast_mem goldenIntSubring n)

/-- The canonical finite base-`φ` exponent set `S(n) : Finset ℤ` of a natural number `n : ℕ`. -/
@[expose] noncomputable def natGoldenFinset (n : ℕ) : Finset ℤ :=
  renyiGoldenFinset (Nat.cast_nonneg n) (intCast_mem goldenIntSubring (n : ℤ))

@[simp]
theorem coe_natGoldenFinset (n : ℕ) :
    (natGoldenFinset n : Set ℤ) = renyiGoldenSupport (n : ℝ) :=
  coe_renyiGoldenFinset _ _

@[simp]
theorem mem_natGoldenFinset_iff (n : ℕ) (i : ℤ) :
    i ∈ natGoldenFinset n ↔ i ∈ renyiGoldenSupport (n : ℝ) :=
  mem_renyiGoldenFinset_iff _ _

@[simp]
theorem natGoldenFinset_zero : natGoldenFinset 0 = ∅ :=
  Finset.coe_injective (by simp)

/-- For every positive integer `n ≥ 1`, `PaperLib.Real.natGoldenFinset n` is nonempty. -/
theorem natGoldenFinset_nonempty {n : ℕ} (hn : 1 ≤ n) : (natGoldenFinset n).Nonempty := by
  rw [Finset.nonempty_iff_ne_empty]
  intro hemp
  have hsum : ∑ i ∈ natGoldenFinset n, goldenRatio ^ i = (n : ℝ) :=
    sum_renyiGoldenFinset _ _
  rw [hemp, Finset.sum_empty] at hsum
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  linarith

/-- For every natural number `n : ℕ`, `PaperLib.Real.natGoldenFinset n` is non-adjacent. -/
theorem isNonAdjacent_natGoldenFinset (n : ℕ) :
    IsNonAdjacentIntSet (natGoldenFinset n : Set ℤ) :=
  isNonAdjacent_renyiGoldenFinset _ _

/-- For every natural number `n : ℕ`, `∑ i ∈ PaperLib.Real.natGoldenFinset n, φ ^ i = n`. -/
theorem sum_natGoldenFinset (n : ℕ) :
    ∑ i ∈ natGoldenFinset n, goldenRatio ^ i = (n : ℝ) :=
  sum_renyiGoldenFinset _ _

/-- **Bergman Galois-conjugate invariance on `ℕ`**: for every natural number `n : ℕ`,
`∑ i ∈ PaperLib.Real.natGoldenFinset n, ψ ^ i = n`. -/
theorem sum_goldenConj_natGoldenFinset (n : ℕ) :
    ∑ i ∈ natGoldenFinset n, goldenConj ^ i = (n : ℝ) := by
  have hz_eq :
      (∑ i ∈ natGoldenFinset n,
        (⟨goldenRatio ^ i, goldenRatio_zpow_mem_goldenIntSubring i⟩ : goldenIntSubring)) =
        (n : goldenIntSubring) := by
    ext
    push_cast
    exact sum_natGoldenFinset n
  have hconj := congrArg goldenIntConj hz_eq
  rw [map_sum, goldenIntConj_natCast] at hconj
  simpa only [goldenIntConj_zpow] using hconj

/-- For `n : ℕ` and a finite non-adjacent `S : Finset ℤ`, `PaperLib.Real.natGoldenFinset n = S` if
and only if `∑ i ∈ S, φ ^ i = n`. -/
theorem natGoldenFinset_eq_iff (n : ℕ) {S : Finset ℤ}
    (hnadj : IsNonAdjacentIntSet (S : Set ℤ)) :
    natGoldenFinset n = S ↔ ∑ i ∈ S, goldenRatio ^ i = (n : ℝ) :=
  renyiGoldenFinset_eq_iff _ _ hnadj

/-! ### Part 3: Canonical interval representation of positive integers -/

/-- The minimum exponent `a = min S(n)` in the canonical base-`φ` representation of a positive
integer `n ≥ 1` (defaulted to `0` at `n = 0`). -/
@[expose] noncomputable def goldenMinExp (n : ℕ) : ℤ :=
  if hn : 1 ≤ n then (natGoldenFinset n).min' (natGoldenFinset_nonempty hn) else 0

/-- The maximum exponent `b = max S(n)` in the canonical base-`φ` representation of a positive
integer `n ≥ 1` (defaulted to `0` at `n = 0`). -/
@[expose] noncomputable def goldenMaxExp (n : ℕ) : ℤ :=
  if hn : 1 ≤ n then (natGoldenFinset n).max' (natGoldenFinset_nonempty hn) else 0

/-- Unfolding lemma for `PaperLib.Real.goldenMinExp`. -/
theorem goldenMinExp_def (n : ℕ) :
    goldenMinExp n =
      if hn : 1 ≤ n then (natGoldenFinset n).min' (natGoldenFinset_nonempty hn) else 0 :=
  rfl

/-- Unfolding lemma for `PaperLib.Real.goldenMaxExp`. -/
theorem goldenMaxExp_def (n : ℕ) :
    goldenMaxExp n =
      if hn : 1 ≤ n then (natGoldenFinset n).max' (natGoldenFinset_nonempty hn) else 0 :=
  rfl

/-- For every `n ≥ 1`, `goldenMinExp n ≤ goldenMaxExp n`. -/
theorem goldenMinExp_le_goldenMaxExp {n : ℕ} (hn : 1 ≤ n) :
    goldenMinExp n ≤ goldenMaxExp n := by
  simp only [goldenMinExp, goldenMaxExp, hn, ↓reduceDIte]
  exact Finset.min'_le_max' _ _

/-- For every `n ≥ 1`, `goldenMinExp n` belongs to `PaperLib.Real.natGoldenFinset n`. -/
theorem goldenMinExp_mem_natGoldenFinset {n : ℕ} (hn : 1 ≤ n) :
    goldenMinExp n ∈ natGoldenFinset n := by
  simp only [goldenMinExp, hn, ↓reduceDIte]
  exact Finset.min'_mem _ _

/-- For every `n ≥ 1`, `goldenMaxExp n` belongs to `PaperLib.Real.natGoldenFinset n`. -/
theorem goldenMaxExp_mem_natGoldenFinset {n : ℕ} (hn : 1 ≤ n) :
    goldenMaxExp n ∈ natGoldenFinset n := by
  simp only [goldenMaxExp, hn, ↓reduceDIte]
  exact Finset.max'_mem _ _

/-- Every exponent `i ∈ PaperLib.Real.natGoldenFinset n` satisfies `goldenMinExp n ≤ i`. -/
theorem goldenMinExp_le_of_mem {n : ℕ} {i : ℤ} (hi : i ∈ natGoldenFinset n) :
    goldenMinExp n ≤ i := by
  have hn : 1 ≤ n := by
    rcases n with _ | n
    · simp at hi
    · omega
  simp only [goldenMinExp, hn, ↓reduceDIte]
  exact Finset.min'_le _ _ hi

/-- Every exponent `i ∈ PaperLib.Real.natGoldenFinset n` satisfies `i ≤ goldenMaxExp n`. -/
theorem le_goldenMaxExp_of_mem {n : ℕ} {i : ℤ} (hi : i ∈ natGoldenFinset n) :
    i ≤ goldenMaxExp n := by
  have hn : 1 ≤ n := by
    rcases n with _ | n
    · simp at hi
    · omega
  simp only [goldenMaxExp, hn, ↓reduceDIte]
  exact Finset.le_max' _ _ hi

/-- At `a = goldenMinExp n` (`n ≥ 1`), the canonical Rényi digit equals `1`. -/
theorem renyiGoldenDigits_goldenMinExp {n : ℕ} (hn : 1 ≤ n) :
    renyiGoldenDigits (n : ℝ) (goldenMinExp n) = 1 := by
  rw [← mem_renyiGoldenSupport_iff, ← mem_natGoldenFinset_iff]
  exact goldenMinExp_mem_natGoldenFinset hn

/-- At `b = goldenMaxExp n` (`n ≥ 1`), the canonical Rényi digit equals `1`. -/
theorem renyiGoldenDigits_goldenMaxExp {n : ℕ} (hn : 1 ≤ n) :
    renyiGoldenDigits (n : ℝ) (goldenMaxExp n) = 1 := by
  rw [← mem_renyiGoldenSupport_iff, ← mem_natGoldenFinset_iff]
  exact goldenMaxExp_mem_natGoldenFinset hn

/-- For every `i < goldenMinExp n`, the canonical Rényi digit of `n` vanishes. -/
theorem renyiGoldenDigits_eq_zero_of_lt_goldenMinExp {n : ℕ} {i : ℤ} (hi : i < goldenMinExp n) :
    renyiGoldenDigits (n : ℝ) i = 0 := by
  rcases fin2_eq_zero_or_one (renyiGoldenDigits (n : ℝ) i) with h0 | h1
  · exact h0
  · exfalso
    have hmem : i ∈ natGoldenFinset n := (mem_natGoldenFinset_iff n i).mpr h1
    exact not_le_of_gt hi (goldenMinExp_le_of_mem hmem)

/-- For every `i > goldenMaxExp n`, the canonical Rényi digit of `n` vanishes. -/
theorem renyiGoldenDigits_eq_zero_of_goldenMaxExp_lt {n : ℕ} {i : ℤ} (hi : goldenMaxExp n < i) :
    renyiGoldenDigits (n : ℝ) i = 0 := by
  rcases fin2_eq_zero_or_one (renyiGoldenDigits (n : ℝ) i) with h0 | h1
  · exact h0
  · exfalso
    have hmem : i ∈ natGoldenFinset n := (mem_natGoldenFinset_iff n i).mpr h1
    exact not_le_of_gt hi (le_goldenMaxExp_of_mem hmem)

/-- Summing `(renyiGoldenDigits (n : ℝ) i : ℝ) * φ ^ i` over `Finset.Icc (goldenMinExp n)
(goldenMaxExp n)` recovers `n` for every `n ≥ 1`. -/
theorem sum_Icc_goldenMinExp_goldenMaxExp {n : ℕ} (hn : 1 ≤ n) :
    (∑ i ∈ Finset.Icc (goldenMinExp n) (goldenMaxExp n),
      (renyiGoldenDigits (n : ℝ) i : ℝ) * goldenRatio ^ i) = (n : ℝ) := by
  have hsub : natGoldenFinset n ⊆ Finset.Icc (goldenMinExp n) (goldenMaxExp n) := by
    intro i hi
    simp only [goldenMinExp, goldenMaxExp, hn, ↓reduceDIte, Finset.mem_Icc]
    exact ⟨Finset.min'_le _ _ hi, Finset.le_max' _ _ hi⟩
  rw [← Finset.sum_subset hsub]
  · calc ∑ i ∈ natGoldenFinset n, (renyiGoldenDigits (n : ℝ) i : ℝ) * goldenRatio ^ i
        = ∑ i ∈ natGoldenFinset n, goldenRatio ^ i := by
          refine Finset.sum_congr rfl fun i hi ↦ ?_
          have h1 : renyiGoldenDigits (n : ℝ) i = 1 := (mem_natGoldenFinset_iff n i).mp hi
          simp [h1]
      _ = (n : ℝ) := sum_natGoldenFinset n
  · intro i _ hnot
    rcases fin2_eq_zero_or_one (renyiGoldenDigits (n : ℝ) i) with h0 | h1
    · simp [h0]
    · exact absurd ((mem_natGoldenFinset_iff n i).mpr h1) hnot

/-- **Canonical interval representation of positive integers**: for every `n ≥ 1`, there exist
unique integers `a ≤ b` and a unique zero-padded non-adjacent binary digit sequence `e : ℤ → Fin 2`
supported on `Finset.Icc a b` with `e a = 1`, `e b = 1`, `e i = 1 → e (i - 1) = 0` for
`a + 1 ≤ i ≤ b`, and `∑ i ∈ Finset.Icc a b, e i * φ ^ i = n`. -/
theorem existsUnique_canonical_interval_golden_rep {n : ℕ} (hn : 1 ≤ n) :
    ∃! p : ℤ × ℤ × (ℤ → Fin 2),
      p.1 ≤ p.2.1 ∧
      (∀ i : ℤ, i ∉ Finset.Icc p.1 p.2.1 → p.2.2 i = 0) ∧
      p.2.2 p.1 = 1 ∧
      p.2.2 p.2.1 = 1 ∧
      (∀ i : ℤ, p.1 + 1 ≤ i → i ≤ p.2.1 → p.2.2 i = 1 → p.2.2 (i - 1) = 0) ∧
      (∑ i ∈ Finset.Icc p.1 p.2.1, (p.2.2 i : ℝ) * goldenRatio ^ i) = (n : ℝ) := by
  refine ⟨(goldenMinExp n, goldenMaxExp n, renyiGoldenDigits (n : ℝ)), ?_, ?_⟩
  · refine ⟨goldenMinExp_le_goldenMaxExp hn, fun i hi ↦ ?_, renyiGoldenDigits_goldenMinExp hn,
      renyiGoldenDigits_goldenMaxExp hn, fun i _ _ hi1 ↦ ?_,
      sum_Icc_goldenMinExp_goldenMaxExp hn⟩
    · simp only [Finset.mem_Icc, not_and_or, not_le] at hi
      rcases hi with hlt | hgt
      · exact renyiGoldenDigits_eq_zero_of_lt_goldenMinExp hlt
      · exact renyiGoldenDigits_eq_zero_of_goldenMaxExp_lt hgt
    · obtain ⟨_, hnadj, _⟩ := (isAdmissibleGoldenDigits_def _).mp
        (isAdmissibleGoldenDigits_renyiGoldenDigits (Nat.cast_nonneg n))
      exact hnadj i hi1
  · rintro ⟨a, b, e⟩ ⟨hab, hout, ha, hb, hnadj, hsum⟩
    dsimp only at hab hout ha hb hnadj hsum
    let S : Finset ℤ := (Finset.Icc a b).filter (fun i ↦ e i = 1)
    have hS_nadj : IsNonAdjacentIntSet (S : Set ℤ) := by
      rw [isNonAdjacentIntSet_def]
      intro i hi hmem
      simp only [S, Finset.coe_filter, Finset.mem_Icc, Set.mem_ofPred_eq] at hi hmem
      have h0 := hnadj i (by omega) hi.1.2 hi.2
      rw [h0] at hmem
      cases hmem.2
    have hS_sum : ∑ i ∈ S, goldenRatio ^ i = (n : ℝ) := by
      rw [← hsum, Finset.sum_filter]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rcases fin2_eq_zero_or_one (e i) with h0 | h1
      · simp [h0]
      · simp [h1]
    have hS_eq : natGoldenFinset n = S := (natGoldenFinset_eq_iff n hS_nadj).mpr hS_sum
    have ha_mem : a ∈ S := Finset.mem_filter.mpr ⟨Finset.left_mem_Icc.mpr hab, ha⟩
    have hb_mem : b ∈ S := Finset.mem_filter.mpr ⟨Finset.right_mem_Icc.mpr hab, hb⟩
    have ha_eq : goldenMinExp n = a := by
      refine le_antisymm (goldenMinExp_le_of_mem (hS_eq ▸ ha_mem)) ?_
      have hmin_mem : goldenMinExp n ∈ S := hS_eq ▸ goldenMinExp_mem_natGoldenFinset hn
      exact (Finset.mem_Icc.mp (Finset.mem_filter.mp hmin_mem).1).1
    have hb_eq : goldenMaxExp n = b := by
      refine le_antisymm ?_ (le_goldenMaxExp_of_mem (hS_eq ▸ hb_mem))
      have hmax_mem : goldenMaxExp n ∈ S := hS_eq ▸ goldenMaxExp_mem_natGoldenFinset hn
      exact (Finset.mem_Icc.mp (Finset.mem_filter.mp hmax_mem).1).2
    have he_eq : renyiGoldenDigits (n : ℝ) = e := by
      funext i
      by_cases hi : i ∈ Finset.Icc a b
      · have hiff : i ∈ natGoldenFinset n ↔ e i = 1 := by
          rw [hS_eq]
          simp [S, hi]
        rw [mem_natGoldenFinset_iff, mem_renyiGoldenSupport_iff] at hiff
        rcases fin2_eq_zero_or_one (e i) with h0 | h1
        · rcases fin2_eq_zero_or_one (renyiGoldenDigits (n : ℝ) i) with hr0 | hr1
          · exact hr0.trans h0.symm
          · rw [hiff.mp hr1] at h0; cases h0
        · exact (hiff.mpr h1).trans h1.symm
      · have hr0 : renyiGoldenDigits (n : ℝ) i = 0 := by
          rw [← ha_eq, ← hb_eq, Finset.mem_Icc, not_and_or, not_le] at hi
          rcases hi with hlt | hgt
          · exact renyiGoldenDigits_eq_zero_of_lt_goldenMinExp hlt
          · exact renyiGoldenDigits_eq_zero_of_goldenMaxExp_lt (not_le.mp hgt)
        exact hr0.trans (hout i hi).symm
    exact Prod.ext ha_eq.symm (Prod.ext hb_eq.symm he_eq.symm)

/-! ### Part 4: Benchmark integer expansion of `5` -/

/-- Benchmark integer expansion: `PaperLib.Real.natGoldenFinset 5 = {-4, -1, 3}`, corresponding
to `5 = φ ^ 3 + φ ^ (-1) + φ ^ (-4)`. -/
theorem natGoldenFinset_five : natGoldenFinset 5 = {-4, -1, 3} := by
  let S : Finset ℤ := {-4, -1, 3}
  have hnadj : IsNonAdjacentIntSet (S : Set ℤ) := by
    rw [isNonAdjacentIntSet_def]
    intro i hi hmem
    simp only [S, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hi hmem
    omega
  have hsum : ∑ i ∈ S, goldenRatio ^ i = ((5 : ℕ) : ℝ) := by
    have hphi3 : goldenRatio ^ (3 : ℤ) = 1 + 2 * goldenRatio := by
      have h := goldenRatio_pow_eq_fib_add (show 1 ≤ 3 by decide)
      have hf : Nat.fib 2 = 1 ∧ Nat.fib 3 = 2 := by decide
      rw [← zpow_natCast] at h
      simp only [Nat.reduceSub, hf.1, hf.2, Nat.cast_one, Nat.cast_ofNat] at h
      exact h
    have hphi_neg1 : goldenRatio ^ (-1 : ℤ) = goldenRatio - 1 := by
      rw [zpow_neg_one, inv_goldenRatio_eq_sub_one]
    have hphi_neg4 : goldenRatio ^ (-4 : ℤ) = 5 - 3 * goldenRatio := by
      have h4 : goldenRatio ^ (4 : ℤ) = 2 + 3 * goldenRatio := by
        have h := goldenRatio_pow_eq_fib_add (show 1 ≤ 4 by decide)
        have hf : Nat.fib 3 = 2 ∧ Nat.fib 4 = 3 := by decide
        rw [← zpow_natCast] at h
        simp only [Nat.reduceSub, hf.1, hf.2, Nat.cast_ofNat] at h
        exact h
      have hluc := goldenRatio_zpow_add_neg_of_even (show Even (4 : ℤ) by decide)
      have hl4 : Nat.lucas 4 = 7 := by
        simp [Nat.lucas_add_two, Nat.lucas_zero, Nat.lucas_one]
      have habs4 : (4 : ℤ).natAbs = 4 := rfl
      rw [habs4, hl4] at hluc
      simp only [Nat.cast_ofNat] at hluc
      linarith
    simp only [S, Finset.sum_insert (by decide : (-4 : ℤ) ∉ ({-1, 3} : Finset ℤ)),
      Finset.sum_insert (by decide : (-1 : ℤ) ∉ ({3} : Finset ℤ)), Finset.sum_singleton]
    push_cast
    linarith
  exact (natGoldenFinset_eq_iff 5 hnadj).mpr hsum

/-- The canonical Rényi exponent support set of `5` is `{-4, -1, 3}`. -/
theorem renyiGoldenSupport_five : renyiGoldenSupport (5 : ℝ) = {-4, -1, 3} := by
  have h := coe_natGoldenFinset 5
  rw [natGoldenFinset_five] at h
  simpa using h.symm

/-- The minimum exponent in the canonical base-`φ` representation of `5` is `-4`. -/
theorem goldenMinExp_five : goldenMinExp 5 = -4 := by
  simp only [goldenMinExp, show 1 ≤ 5 by decide, ↓reduceDIte, natGoldenFinset_five]
  decide

/-- The maximum exponent in the canonical base-`φ` representation of `5` is `3`. -/
theorem goldenMaxExp_five : goldenMaxExp 5 = 3 := by
  simp only [goldenMaxExp, show 1 ≤ 5 by decide, ↓reduceDIte, natGoldenFinset_five]
  decide

end PaperLib.Real
