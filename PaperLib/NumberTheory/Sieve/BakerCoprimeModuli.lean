module

public import PaperLib.Meta.Megatheorem
public import PaperLib.NumberTheory.Analytic.PolyaVinogradov

import PaperLib.Dynamics.NilfactorGowers.SiegelWalfisz
import PaperLib.NumberTheory.ExplicitPrimeAbundancy.ClassicalPNT
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Baker's Theorem on Pairwise Coprime Moduli with Few Exceptional Progressions

This module formalizes the canonical `PaperLib` interfaces, standard Lean axioms polylogarithmic
base case
and level-of-distribution sharpness counterexample, and missing-pillar megatheorem for Roger C.
Baker's Bombieri–Vinogradov-type theorem for pairwise coprime moduli in a dyadic interval
(Baker 2020, *Acta Arith.* 195, 313–325, Theorem 1):

1. **Canonical carriers and `sSup`-guarded interfaces**:
   - `PaperLib.Chebyshev.supPsiModError q x`: the supremum
     $\sup_{2 \le y \le x} \max_{(a, q) = 1} \lvert \psi(y; q, a) - y / \varphi(q) \rvert$
     built directly on `Chebyshev.psiModError`, guarded at $q = 0$ and accompanied by explicit
     `BddAbove` verification (`PaperLib.Chebyshev.bddAbove_image_psiModError_Icc`) and order
     characterizations (`PaperLib.Chebyshev.supPsiModError_le_iff`).
   - `PaperLib.Chebyshev.IsPairwiseCoprimeDyadicModuliSet S Q`: finite sets
     $S \subset (Q, 2Q] \cap \mathbb{N}$ of pairwise coprime moduli.
   - `PaperLib.Chebyshev.psiLinearExceptionalSet S x A`: the exceptional subset of $q \in S$
     satisfying $\sup_{2 \le y \le x} E(y; q) > x / (\varphi(q)(\log x)^A)$.
2. **Base cases and hypothesis-sharpness counterexamples (under standard Lean axioms)** (unmarked,
   zero megatheorem
   axioms):
   - `PaperLib.Chebyshev.eq_empty_of_isPairwiseCoprimeDyadicModuliSet_of_nonpos`: nonpositive scales
     $Q \le 0$ force $S = \emptyset$.
   - `PaperLib.Chebyshev.exists_psiLinearExceptionalSet_eq_empty_of_le_log_rpow` and
     `PaperLib.Chebyshev.exists_card_psiLinearExceptionalSet_le_of_le_log_rpow`: unconditional
     standard Lean axioms
     Siegel–Walfisz base case proving that on polylogarithmic scales $Q \le (\log x)^B$ the
     exceptional set is eventually empty and satisfies Baker's $O_{A, B}((\log x)^{34 + A})$ bound
     for all $x \ge 2$.
   - `PaperLib.Chebyshev.not_exists_baker_bound_at_self`: unconditional counterexample (under
     standard Lean axioms) at scale
     $Q = x$ via prime moduli $p \in (x, 2x]$ (where $\psi(x; p, 1) = 0$ forces every $p \in S$ to
     be exceptional while $\# S \gg x / \log x$), proving that Baker's dyadic scale restriction
     $Q \le x^{9/40}$ cannot be relaxed to $Q \le x$.
3. **Canonical megatheorem pillar**: `PaperLib.Chebyshev.bakerPairwiseCoprimeModuli` (Baker 2020,
   Theorem 1).
4. **Standard megatheorem corollaries** (tagged `@[megatheorem_corollary]`, via
   `PaperLib.Chebyshev.bakerPairwiseCoprimeModuli`):
   `PaperLib.Chebyshev.exists_card_psiLinearExceptionalSet_le` and
   `PaperLib.Chebyshev.exists_mem_notMem_psiLinearExceptionalSet` (pigeonhole non-exceptional
   modulus extraction).

## Main declarations

- `PaperLib.Chebyshev.supPsiModError`, `PaperLib.Chebyshev.bddAbove_image_psiModError_Icc`,
  `PaperLib.Chebyshev.supPsiModError_le_iff`, `PaperLib.Chebyshev.psiModError_le_supPsiModError`,
  `PaperLib.Chebyshev.abs_psiMod_sub_le_supPsiModError`
- `PaperLib.Chebyshev.IsPairwiseCoprimeDyadicModuliSet`,
  `PaperLib.Chebyshev.psiLinearExceptionalSet`
- `PaperLib.Chebyshev.eq_empty_of_isPairwiseCoprimeDyadicModuliSet_of_nonpos`,
  `PaperLib.Chebyshev.exists_psiLinearExceptionalSet_eq_empty_of_le_log_rpow`,
  `PaperLib.Chebyshev.exists_card_psiLinearExceptionalSet_le_of_le_log_rpow`,
  `PaperLib.Chebyshev.not_exists_baker_bound_at_self`
- `PaperLib.Chebyshev.bakerPairwiseCoprimeModuli`
- `PaperLib.Chebyshev.exists_card_psiLinearExceptionalSet_le`,
  `PaperLib.Chebyshev.exists_mem_notMem_psiLinearExceptionalSet`
-/

public section

open Finset ArithmeticFunction Chebyshev

namespace PaperLib.Chebyshev

/-! ### 1. Supremum Progression Error, Dyadic Pairwise Coprime Moduli, and Exceptional Sets -/

section Definitions

/-- Supremum progression Chebyshev discrepancy
$\sup_{2 \le y \le x} \max_{u \in (\mathbb{Z}/q\mathbb{Z})^\times}
\lvert \psi(y; q, u) - y / \varphi(q) \rvert$, returning $0$ when $q = 0$ or $x < 2$. -/
@[expose] noncomputable def supPsiModError (q : ℕ) (x : ℝ) : ℝ :=
  if hq : q = 0 then 0
  else sSup ((fun y : ℝ ↦ @psiModError q ⟨hq⟩ y) '' Set.Icc 2 x)

/-- Definitional unfolding of `PaperLib.Chebyshev.supPsiModError`. -/
theorem supPsiModError_def (q : ℕ) (x : ℝ) :
    supPsiModError q x =
      if hq : q = 0 then 0
      else sSup ((fun y : ℝ ↦ @psiModError q ⟨hq⟩ y) '' Set.Icc 2 x) := rfl

/-- At $q = 0$, `PaperLib.Chebyshev.supPsiModError 0 x = 0`. -/
@[simp, grind =]
theorem supPsiModError_zero_left (x : ℝ) : supPsiModError 0 x = 0 := by
  simp [supPsiModError_def]

/-- For $q \ne 0$, `PaperLib.Chebyshev.supPsiModError q x` equals the `sSup` of
`Chebyshev.psiModError q` over $[2, x]$. -/
theorem supPsiModError_of_ne_zero (q : ℕ) [NeZero q] (x : ℝ) :
    supPsiModError q x = sSup ((fun y : ℝ ↦ psiModError q y) '' Set.Icc 2 x) := by
  simp [supPsiModError_def, NeZero.ne q]

/-- For $x < 2$, $[2, x] = \emptyset$ so `PaperLib.Chebyshev.supPsiModError q x = 0`. -/
@[simp, grind =]
theorem supPsiModError_of_lt_two (q : ℕ) {x : ℝ} (hx : x < 2) : supPsiModError q x = 0 := by
  rw [supPsiModError_def]
  split_ifs with hq
  · rfl
  · rw [Set.Icc_eq_empty (not_le.mpr hx), Set.image_empty, Real.sSup_empty]

private lemma psiMod_le_floor_mul_log (q : ℕ) (a : ZMod q) {y : ℝ} (hy : 1 ≤ y) :
    psiMod q a y ≤ y * Real.log y := by
  have hy0 : 0 ≤ y := by linarith
  have hterm : ∀ n ∈ (Ioc 0 ⌊y⌋₊).filter (fun n : ℕ ↦ ((n : ℕ) : ZMod q) = a),
      vonMangoldt n ≤ Real.log y := by
    intro n hn
    obtain ⟨hn_ioc, _⟩ := mem_filter.mp hn
    have hny : (n : ℝ) ≤ y := (Nat.cast_le.mpr (mem_Ioc.mp hn_ioc).2).trans (Nat.floor_le hy0)
    have hn_pos : 0 < (n : ℝ) := Nat.cast_pos.mpr (mem_Ioc.mp hn_ioc).1
    exact vonMangoldt_le_log.trans (Real.log_le_log hn_pos hny)
  have hsub : ((Ioc 0 ⌊y⌋₊).filter (fun n : ℕ ↦ ((n : ℕ) : ZMod q) = a)).card ≤ ⌊y⌋₊ :=
    (card_filter_le _ _).trans (by simp)
  calc psiMod q a y
      = ∑ n ∈ (Ioc 0 ⌊y⌋₊).filter (fun n : ℕ ↦ ((n : ℕ) : ZMod q) = a), vonMangoldt n :=
        psiMod_def q a y
    _ ≤ ∑ _n ∈ (Ioc 0 ⌊y⌋₊).filter (fun n : ℕ ↦ ((n : ℕ) : ZMod q) = a), Real.log y :=
        sum_le_sum hterm
    _ = (((Ioc 0 ⌊y⌋₊).filter (fun n : ℕ ↦ ((n : ℕ) : ZMod q) = a)).card : ℝ) * Real.log y := by
        rw [sum_const, nsmul_eq_mul]
    _ ≤ (⌊y⌋₊ : ℝ) * Real.log y :=
        mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hsub) (Real.log_nonneg hy)
    _ ≤ y * Real.log y :=
        mul_le_mul_of_nonneg_right (Nat.floor_le hy0) (Real.log_nonneg hy)

private lemma psiModError_le_mul_log_add_self (q : ℕ) [NeZero q] {y : ℝ} (hy : 1 ≤ y) :
    psiModError q y ≤ y * Real.log y + y := by
  rw [psiModError_def]
  refine Finset.sup'_le _ _ fun u _ ↦ ?_
  have hp_nn : 0 ≤ psiMod q (u : ZMod q) y := psiMod_nonneg q (u : ZMod q) y
  have hp_hi : psiMod q (u : ZMod q) y ≤ y * Real.log y :=
    psiMod_le_floor_mul_log q (u : ZMod q) hy
  have hq_tot : (1 : ℝ) ≤ q.totient := Nat.one_le_cast.mpr (Nat.totient_pos.mpr (NeZero.pos q))
  have hm_nn : 0 ≤ y / q.totient := div_nonneg (by linarith) (by positivity)
  have hm_hi : y / q.totient ≤ y := div_le_self (by linarith) hq_tot
  rw [abs_le]
  exact ⟨by linarith, by linarith⟩

/-- Explicit `BddAbove` guard for the image of `Chebyshev.psiModError q` on $[2, x]$. -/
theorem bddAbove_image_psiModError_Icc (q : ℕ) [NeZero q] (x : ℝ) :
    BddAbove ((fun y : ℝ ↦ psiModError q y) '' Set.Icc 2 x) := by
  rcases lt_or_ge x 2 with hx | hx
  · rw [Set.Icc_eq_empty (not_le.mpr hx), Set.image_empty]
    exact bddAbove_empty
  · refine ⟨x * Real.log x + x, ?_⟩
    rintro _ ⟨y, ⟨hy2, hyx⟩, rfl⟩
    have hy1 : 1 ≤ y := by linarith
    have hlog : Real.log y ≤ Real.log x := Real.log_le_log (by linarith) hyx
    have hmul : y * Real.log y ≤ x * Real.log x :=
      mul_le_mul hyx hlog (Real.log_nonneg hy1) (by linarith)
    exact (psiModError_le_mul_log_add_self q hy1).trans (by linarith)

/-- Pointwise dominance: for $q \ne 0$ and $y \in [2, x]$,
`psiModError q y ≤ supPsiModError q x`. -/
theorem psiModError_le_supPsiModError (q : ℕ) [NeZero q] {x y : ℝ} (hy : y ∈ Set.Icc 2 x) :
    psiModError q y ≤ supPsiModError q x := by
  rw [supPsiModError_of_ne_zero]
  exact le_csSup (bddAbove_image_psiModError_Icc q x) ⟨y, hy, rfl⟩

/-- Pointwise progression error bound: for $q \ne 0$, unit residue
$a \in (\mathbb{Z}/q\mathbb{Z})^\times$, and $y \in [2, x]$,
$\lvert \psi(y; q, a) - y / \varphi(q) \rvert \le \mathrm{supPsiModError}\ q\ x$. -/
theorem abs_psiMod_sub_le_supPsiModError {q : ℕ} [NeZero q] {a : ZMod q} (ha : IsUnit a)
    {x y : ℝ} (hy : y ∈ Set.Icc 2 x) :
    |psiMod q a y - y / q.totient| ≤ supPsiModError q x :=
  (abs_psiMod_sub_le_psiModError ha y).trans (psiModError_le_supPsiModError q hy)

/-- Nonnegativity of `PaperLib.Chebyshev.supPsiModError`. -/
theorem supPsiModError_nonneg (q : ℕ) (x : ℝ) : 0 ≤ supPsiModError q x := by
  by_cases hq : q = 0
  · simp [hq]
  · have : NeZero q := ⟨hq⟩
    rcases lt_or_ge x 2 with hx | hx
    · simp [supPsiModError_of_lt_two q hx]
    · exact (psiModError_nonneg q 2).trans
        (psiModError_le_supPsiModError q ⟨le_rfl, hx⟩)

/-- Order characterization of `PaperLib.Chebyshev.supPsiModError` for $q \ne 0$, $x \ge 2$, and
$B \ge 0$. -/
theorem supPsiModError_le_iff (q : ℕ) [NeZero q] {x B : ℝ} (hx : 2 ≤ x) :
    supPsiModError q x ≤ B ↔ ∀ y ∈ Set.Icc 2 x, psiModError q y ≤ B := by
  rw [supPsiModError_of_ne_zero]
  have hne : ((fun y : ℝ ↦ psiModError q y) '' Set.Icc 2 x).Nonempty :=
    ⟨psiModError q 2, 2, ⟨le_rfl, hx⟩, rfl⟩
  rw [csSup_le_iff (bddAbove_image_psiModError_Icc q x) hne]
  refine ⟨fun h y hy ↦ h (psiModError q y) ⟨y, hy, rfl⟩, ?_⟩
  rintro h z ⟨y, hy, hzy⟩
  exact hzy ▸ h y hy

/-- Predicate stating that a finite set $S \subset \mathbb{N}$ consists of pairwise coprime moduli
in the dyadic interval $(Q, 2Q]$. -/
@[expose] def IsPairwiseCoprimeDyadicModuliSet (S : Finset ℕ) (Q : ℝ) : Prop :=
  (∀ q ∈ S, Q < (q : ℝ) ∧ (q : ℝ) ≤ 2 * Q) ∧ Set.Pairwise (S : Set ℕ) Nat.Coprime

/-- Unfolding characterization of `PaperLib.Chebyshev.IsPairwiseCoprimeDyadicModuliSet`. -/
@[grind =]
theorem isPairwiseCoprimeDyadicModuliSet_iff {S : Finset ℕ} {Q : ℝ} :
    IsPairwiseCoprimeDyadicModuliSet S Q ↔
      (∀ q ∈ S, Q < (q : ℝ) ∧ (q : ℝ) ≤ 2 * Q) ∧ Set.Pairwise (S : Set ℕ) Nat.Coprime := Iff.rfl

/-- Baker's exceptional modulus set within $S$: the moduli $q \in S$ satisfying
$\sup_{2 \le y \le x} E(y; q) > x / (\varphi(q)(\log x)^A)$. -/
@[expose] noncomputable def psiLinearExceptionalSet (S : Finset ℕ) (x A : ℝ) : Finset ℕ :=
  S.filter fun q : ℕ ↦ x / ((q.totient : ℝ) * (Real.log x) ^ A) < supPsiModError q x

/-- Membership characterization for `PaperLib.Chebyshev.psiLinearExceptionalSet`. -/
@[simp, grind =]
theorem mem_psiLinearExceptionalSet_iff {S : Finset ℕ} {x A : ℝ} {q : ℕ} :
    q ∈ psiLinearExceptionalSet S x A ↔
      q ∈ S ∧ x / ((q.totient : ℝ) * (Real.log x) ^ A) < supPsiModError q x :=
  Finset.mem_filter

/-- The exceptional modulus set of `∅` is empty. -/
@[simp, grind =]
theorem psiLinearExceptionalSet_empty (x A : ℝ) : psiLinearExceptionalSet ∅ x A = ∅ := by
  simp [psiLinearExceptionalSet]

end Definitions

/-! ### 2. Polylogarithmic Base Case and Level-of-Distribution Counterexample (under standard Lean
  axioms) -/

section StandardLeanAxiomsBaseAndSharpness

/-- Nonpositive dyadic scales $Q \le 0$ admit only the empty modulus set $S = \emptyset$. -/
theorem eq_empty_of_isPairwiseCoprimeDyadicModuliSet_of_nonpos {S : Finset ℕ} {Q : ℝ}
    (hQ : Q ≤ 0) (hS : IsPairwiseCoprimeDyadicModuliSet S Q) : S = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro q hq
  obtain ⟨hq_lo, hq_hi⟩ := hS.1 q hq
  linarith [Nat.cast_nonneg (α := ℝ) q]

private lemma exists_rpow_log_div_rpow_le (P α ε : ℝ) (hα : 0 < α) (hε : 0 < ε) :
    ∃ X ≥ (9 : ℝ), ∀ x ≥ X, (Real.log x) ^ P ≤ ε * x ^ α := by
  set m : ℕ := ⌈max 1 P⌉₊
  have hm_pos : 0 < (m : ℝ) := Nat.cast_pos.mpr (Nat.ceil_pos.mpr (lt_of_lt_of_le zero_lt_one
    (le_max_left 1 P)))
  have hPm : P ≤ m := (le_max_right 1 P).trans (Nat.le_ceil _)
  set β : ℝ := α / (2 * m)
  have hβ_pos : 0 < β := div_pos hα (by positivity)
  set K : ℝ := (1 / β) ^ m / ε
  have hK_pos : 0 < K := by positivity
  refine ⟨max 9 (K ^ (2 / α)), le_max_left _ _, fun x hx ↦ ?_⟩
  have hx9 : 9 ≤ x := (le_max_left _ _).trans hx
  have hx_pos : 0 < x := by linarith
  have hlog_ge1 : 1 ≤ Real.log x := by
    have he : Real.exp 1 ≤ x := by linarith [Real.exp_one_lt_d9]
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) he
  have hlog_P : (Real.log x) ^ P ≤ (Real.log x) ^ (m : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hlog_ge1 hPm
  have hlog_β : Real.log x ≤ (1 / β) * x ^ β := by
    have h := Real.log_le_rpow_div hx_pos.le hβ_pos
    linarith [show x ^ β / β = (1 / β) * x ^ β by ring]
  have hpow_m : (Real.log x) ^ m ≤ (1 / β) ^ m * x ^ (α / 2) := by
    calc (Real.log x) ^ m
        ≤ ((1 / β) * x ^ β) ^ m := pow_le_pow_left₀ (by linarith) hlog_β m
      _ = (1 / β) ^ m * (x ^ β) ^ m := mul_pow _ _ _
      _ = (1 / β) ^ m * x ^ (α / 2) := by
          rw [← Real.rpow_natCast (x ^ β) m, ← Real.rpow_mul hx_pos.le]
          dsimp only [β]
          have hm_ne : (m : ℝ) ≠ 0 := hm_pos.ne'
          congr 2
          field_simp [hm_ne]
  have hx_K : K ≤ x ^ (α / 2) := by
    have hx_lo : K ^ (2 / α) ≤ x := (le_max_right _ _).trans hx
    have h := Real.rpow_le_rpow (by positivity) hx_lo (by positivity : 0 ≤ α / 2)
    rwa [← Real.rpow_mul hK_pos.le,
      show (2 / α) * (α / 2) = 1 from by field_simp [hα.ne'], Real.rpow_one] at h
  have hhalf_bd : (1 / β) ^ m ≤ ε * x ^ (α / 2) := by
    have := mul_le_mul_of_nonneg_left hx_K hε.le
    dsimp only [K] at this
    rwa [mul_div_cancel₀ _ hε.ne'] at this
  calc (Real.log x) ^ P
      ≤ (Real.log x) ^ m := by rwa [Real.rpow_natCast] at hlog_P
    _ ≤ (1 / β) ^ m * x ^ (α / 2) := hpow_m
    _ ≤ (ε * x ^ (α / 2)) * x ^ (α / 2) :=
        mul_le_mul_of_nonneg_right hhalf_bd (by positivity)
    _ = ε * (x ^ (α / 2) * x ^ (α / 2)) := by ring
    _ = ε * x ^ α := by rw [← Real.rpow_add hx_pos]; ring_nf

/-- **Polylogarithmic Siegel–Walfisz base case for Baker's exceptional set** (standard Lean axioms
  only): for every
$A > 0$ and $B > 0$, there exists $X_0 \ge 3$ such that for all $x \ge X_0$, all
$Q \le (\log x)^B$, and all pairwise coprime dyadic modulus sets $S \subset (Q, 2Q]$, the
exceptional set `PaperLib.Chebyshev.psiLinearExceptionalSet S x A` is empty. -/
theorem exists_psiLinearExceptionalSet_eq_empty_of_le_log_rpow (A B : ℝ) (hA : 0 < A)
    (hB : 0 < B) :
    ∃ X₀ ≥ (3 : ℝ), ∀ x ≥ X₀, ∀ Q : ℝ, Q ≤ (Real.log x) ^ B →
      ∀ S : Finset ℕ, IsPairwiseCoprimeDyadicModuliSet S Q →
        psiLinearExceptionalSet S x A = ∅ := by
  set M : ℝ := 2 * (A + B + 2)
  have hM_pos : 0 < M := by positivity
  obtain ⟨C_sw, hC_sw, hSW⟩ :=
    MeasureTheory.PolynomialSiegelWalfisz.exists_siegel_walfisz_psiMod M hM_pos
  obtain ⟨X₁, hX₁_9, hsmall⟩ :=
    exists_rpow_log_div_rpow_le (A + B + 1) (1 / 2) (1 / 8) (by norm_num) (by norm_num)
  set L₀ : ℝ := max (2 * (2 : ℝ) ^ M) (4 * C_sw * (2 : ℝ) ^ M)
  set X₀ : ℝ := max X₁ (Real.exp (max 4 L₀))
  refine ⟨X₀, le_trans (by norm_num : (3 : ℝ) ≤ 9) (hX₁_9.trans (le_max_left _ _)),
    fun x hx Q hQ S hS ↦ ?_⟩
  rw [Finset.eq_empty_iff_forall_notMem]
  intro q hq_mem
  rw [mem_psiLinearExceptionalSet_iff] at hq_mem
  obtain ⟨hqS, hq_gt⟩ := hq_mem
  rcases le_or_gt Q 0 with hQ_np | hQ_pos
  · rw [eq_empty_of_isPairwiseCoprimeDyadicModuliSet_of_nonpos hQ_np hS] at hqS
    exact Finset.notMem_empty q hqS
  obtain ⟨hq_lo, hq_hi⟩ := hS.1 q hqS
  have hq_pos_real : 0 < (q : ℝ) := hQ_pos.trans hq_lo
  have hq_ne : q ≠ 0 := Nat.cast_ne_zero.mp hq_pos_real.ne'
  have : NeZero q := ⟨hq_ne⟩
  have hx9 : 9 ≤ x := hX₁_9.trans ((le_max_left _ _).trans hx)
  have hx2 : 2 ≤ x := by linarith
  have hx_pos : 0 < x := by linarith
  have hlogx_ge : max 4 L₀ ≤ Real.log x := by
    have hexp_le : Real.exp (max 4 L₀) ≤ x := (le_max_right _ _).trans hx
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos _) hexp_le
  have hlogx_ge4 : 4 ≤ Real.log x := (le_max_left 4 L₀).trans hlogx_ge
  have hlogx_L₀ : L₀ ≤ Real.log x := (le_max_right 4 L₀).trans hlogx_ge
  have hlogx_pos : 0 < Real.log x := by linarith
  have hq_logB : (q : ℝ) ≤ 2 * (Real.log x) ^ B := hq_hi.trans (by linarith)
  have htot_pos : 0 < (q.totient : ℝ) :=
    Nat.cast_pos.mpr (Nat.totient_pos.mpr (Nat.pos_of_ne_zero hq_ne))
  have htot_le : (q.totient : ℝ) ≤ 2 * (Real.log x) ^ B :=
    (Nat.cast_le.mpr (Nat.totient_le q)).trans hq_logB
  have hrhs_lo : x / (4 * (Real.log x) ^ (A + B)) ≤
      (1 / 2) * (x / ((q.totient : ℝ) * (Real.log x) ^ A)) := by
    have hden : (q.totient : ℝ) * (Real.log x) ^ A ≤ 2 * (Real.log x) ^ (A + B) := by
      calc (q.totient : ℝ) * (Real.log x) ^ A
          ≤ (2 * (Real.log x) ^ B) * (Real.log x) ^ A :=
            mul_le_mul_of_nonneg_right htot_le (by positivity)
        _ = 2 * ((Real.log x) ^ B * (Real.log x) ^ A) := by ring
        _ = 2 * (Real.log x) ^ (A + B) := by rw [← Real.rpow_add hlogx_pos]; ring_nf
    calc x / (4 * (Real.log x) ^ (A + B))
        = (1 / 2) * (x / (2 * (Real.log x) ^ (A + B))) := by ring
      _ ≤ (1 / 2) * (x / ((q.totient : ℝ) * (Real.log x) ^ A)) :=
          mul_le_mul_of_nonneg_left
            (div_le_div_of_nonneg_left hx_pos.le (by positivity) hden) (by norm_num)
  have hsup_le : supPsiModError q x ≤ (1 / 2) * (x / ((q.totient : ℝ) * (Real.log x) ^ A)) := by
    rw [supPsiModError_le_iff q hx2]
    intro y ⟨hy2, hyx⟩
    rcases lt_or_ge y (Real.sqrt x) with hy_lt | hy_ge
    · have hy1 : 1 ≤ y := by linarith
      have herr1 : psiModError q y ≤ 2 * x ^ (1 / 2 : ℝ) * Real.log x := by
        have h1 := psiModError_le_mul_log_add_self q hy1
        have hy_rt : y ≤ x ^ (1 / 2 : ℝ) := by rw [← Real.sqrt_eq_rpow]; exact hy_lt.le
        have hlogy : Real.log y ≤ Real.log x := Real.log_le_log (by linarith) hyx
        have hmul1 : y * Real.log y ≤ x ^ (1 / 2 : ℝ) * Real.log x :=
          mul_le_mul hy_rt hlogy (Real.log_nonneg hy1) (by positivity)
        have hmul2 : y ≤ x ^ (1 / 2 : ℝ) * Real.log x :=
          hy_rt.trans (le_mul_of_one_le_right (by positivity) (by linarith))
        linarith
      have hsmall_x := hsmall x ((le_max_left _ _).trans hx)
      have herr2 : 2 * x ^ (1 / 2 : ℝ) * Real.log x ≤ x / (4 * (Real.log x) ^ (A + B)) := by
        rw [le_div_iff₀ (by positivity)]
        calc (2 * x ^ (1 / 2 : ℝ) * Real.log x) * (4 * (Real.log x) ^ (A + B))
            = 8 * x ^ (1 / 2 : ℝ) * ((Real.log x) ^ (A + B) * (Real.log x) ^ (1 : ℝ)) := by
              rw [Real.rpow_one]; ring
          _ = 8 * x ^ (1 / 2 : ℝ) * (Real.log x) ^ (A + B + 1) := by
              rw [← Real.rpow_add hlogx_pos]
          _ ≤ 8 * x ^ (1 / 2 : ℝ) * ((1 / 8) * x ^ (1 / 2 : ℝ)) :=
              mul_le_mul_of_nonneg_left hsmall_x (by positivity)
          _ = x ^ (1 / 2 : ℝ) * x ^ (1 / 2 : ℝ) := by ring
          _ = x := by rw [← Real.rpow_add hx_pos]; norm_num
      exact (herr1.trans herr2).trans hrhs_lo
    · have hsqrt_ge3 : 3 ≤ Real.sqrt x := by
        rw [show (3 : ℝ) = Real.sqrt 9 by
          rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
        exact Real.sqrt_le_sqrt hx9
      have hy3 : 3 ≤ y := hsqrt_ge3.trans hy_ge
      have hlogy_ge : (1 / 2) * Real.log x ≤ Real.log y := by
        have h := Real.log_le_log (by positivity) hy_ge
        rw [Real.log_sqrt hx_pos.le] at h
        linarith
      have hlogy_pos : 0 < Real.log y := by linarith
      have hpow_logy : (Real.log x) ^ M / (2 : ℝ) ^ M ≤ (Real.log y) ^ M := by
        have h := Real.rpow_le_rpow (by positivity) hlogy_ge hM_pos.le
        rwa [Real.mul_rpow (by norm_num) hlogx_pos.le, one_div,
          Real.inv_rpow zero_le_two, inv_mul_eq_div] at h
      have hq_le_logyM : (q : ℝ) ≤ (Real.log y) ^ M := by
        have hMB : 1 ≤ M - B := by dsimp only [M]; linarith
        have hlogMB : 2 * (2 : ℝ) ^ M ≤ (Real.log x) ^ (M - B) := by
          have h1 : 2 * (2 : ℝ) ^ M ≤ Real.log x := (le_max_left _ _).trans hlogx_L₀
          exact h1.trans (by simpa using
            Real.rpow_le_rpow_of_exponent_le (by linarith : (1 : ℝ) ≤ Real.log x) hMB)
        have hstep : 2 * (Real.log x) ^ B ≤ (Real.log x) ^ M / (2 : ℝ) ^ M := by
          rw [le_div_iff₀ (by positivity)]
          calc 2 * (Real.log x) ^ B * (2 : ℝ) ^ M
              = (Real.log x) ^ B * (2 * (2 : ℝ) ^ M) := by ring
            _ ≤ (Real.log x) ^ B * (Real.log x) ^ (M - B) :=
                mul_le_mul_of_nonneg_left hlogMB (by positivity)
            _ = (Real.log x) ^ M := by rw [← Real.rpow_add hlogx_pos]; ring_nf
        exact (hq_logB.trans hstep).trans hpow_logy
      have herr_sw : psiModError q y ≤ C_sw * y / (Real.log y) ^ M := by
        rw [psiModError_def]
        exact Finset.sup'_le _ _ fun u _ ↦ hSW y hy3 q hq_le_logyM (u : ZMod q) u.isUnit
      have herr_x : C_sw * y / (Real.log y) ^ M ≤ x / (4 * (Real.log x) ^ (A + B)) := by
        have h1 : C_sw * y / (Real.log y) ^ M ≤
            (C_sw * (2 : ℝ) ^ M) * x / (Real.log x) ^ M := by
          calc C_sw * y / (Real.log y) ^ M
              ≤ C_sw * x / ((Real.log x) ^ M / (2 : ℝ) ^ M) :=
                div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hyx hC_sw.le)
                  (by positivity) hpow_logy
            _ = (C_sw * (2 : ℝ) ^ M) * x / (Real.log x) ^ M := by
                rw [div_div_eq_mul_div]; ring
        have hM_AB : 1 ≤ M - (A + B) := by dsimp only [M]; linarith
        have h4C : 4 * (C_sw * (2 : ℝ) ^ M) ≤ (Real.log x) ^ (M - (A + B)) := by
          have hlo : 4 * C_sw * (2 : ℝ) ^ M ≤ Real.log x := (le_max_right _ _).trans hlogx_L₀
          exact (by linarith : 4 * (C_sw * (2 : ℝ) ^ M) ≤ Real.log x).trans
            (by simpa using Real.rpow_le_rpow_of_exponent_le (by linarith) hM_AB)
        have h2 : (C_sw * (2 : ℝ) ^ M) * x / (Real.log x) ^ M ≤
            x / (4 * (Real.log x) ^ (A + B)) := by
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          calc (C_sw * (2 : ℝ) ^ M) * x * (4 * (Real.log x) ^ (A + B))
              = x * ((Real.log x) ^ (A + B) * (4 * (C_sw * (2 : ℝ) ^ M))) := by ring
            _ ≤ x * ((Real.log x) ^ (A + B) * (Real.log x) ^ (M - (A + B))) :=
                mul_le_mul_of_nonneg_left
                  (mul_le_mul_of_nonneg_left h4C (by positivity)) hx_pos.le
            _ = x * (Real.log x) ^ M := by rw [← Real.rpow_add hlogx_pos]; ring_nf
        exact h1.trans h2
      exact (herr_sw.trans herr_x).trans hrhs_lo
  have hpos_rhs : 0 < x / ((q.totient : ℝ) * (Real.log x) ^ A) := by positivity
  linarith

/-- Unconditional standard Lean axioms Baker-type cardinality bound on polylogarithmic scales
$Q \le (\log x)^B$ for all $x \ge 2$. -/
theorem exists_card_psiLinearExceptionalSet_le_of_le_log_rpow (A B : ℝ) (hA : 0 < A)
    (hB : 0 < B) :
    ∃ C > (0 : ℝ), ∀ x ≥ (2 : ℝ), ∀ Q : ℝ, Q ≤ (Real.log x) ^ B →
      ∀ S : Finset ℕ, IsPairwiseCoprimeDyadicModuliSet S Q →
        ((psiLinearExceptionalSet S x A).card : ℝ) ≤ C * (Real.log x) ^ (34 + A) := by
  obtain ⟨X₀, hX₀_ge, hempty⟩ := exists_psiLinearExceptionalSet_eq_empty_of_le_log_rpow A B hA hB
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlogX₀ : 0 < Real.log X₀ := Real.log_pos (by linarith)
  set N_max : ℕ := ⌊2 * (Real.log X₀) ^ B⌋₊ + 1
  have hN_pos : 0 < (N_max : ℝ) := by positivity
  set C : ℝ := (N_max : ℝ) / (Real.log 2) ^ (34 + A)
  have hC_pos : 0 < C := by positivity
  refine ⟨C, hC_pos, fun x hx Q hQ S hS ↦ ?_⟩
  have hlogx_pos : 0 < Real.log x := Real.log_pos (by linarith)
  rcases le_or_gt X₀ x with hx_hi | hx_lo
  · rw [hempty x hx_hi Q hQ S hS, Finset.card_empty, Nat.cast_zero]
    positivity
  · rcases le_or_gt Q 0 with hQ_np | hQ_pos
    · rw [eq_empty_of_isPairwiseCoprimeDyadicModuliSet_of_nonpos hQ_np hS,
        psiLinearExceptionalSet_empty, Finset.card_empty, Nat.cast_zero]
      positivity
    · have hsub_Icc : S ⊆ Finset.Icc 1 N_max := by
        intro q hq
        obtain ⟨hq_lo, hq_hi⟩ := hS.1 q hq
        have hq1 : 1 ≤ q := by
          have : (0 : ℝ) < q := hQ_pos.trans hq_lo
          exact Nat.pos_of_ne_zero (Nat.cast_ne_zero.mp this.ne')
        have hlog_le : Real.log x ≤ Real.log X₀ := Real.log_le_log (by linarith) hx_lo.le
        have hQ_X₀ : Q ≤ (Real.log X₀) ^ B :=
          hQ.trans (Real.rpow_le_rpow (Real.log_nonneg (by linarith)) hlog_le hB.le)
        have hq_le_real : (q : ℝ) ≤ 2 * (Real.log X₀) ^ B := hq_hi.trans (by linarith)
        have hq_le_nat : q ≤ N_max :=
          ((Nat.le_floor_iff (by positivity)).mpr hq_le_real).trans (Nat.le_succ _)
        exact Finset.mem_Icc.mpr ⟨hq1, hq_le_nat⟩
      have hcard_le : (psiLinearExceptionalSet S x A).card ≤ N_max := by
        calc (psiLinearExceptionalSet S x A).card
            ≤ S.card := Finset.card_filter_le _ _
          _ ≤ (Finset.Icc 1 N_max).card := Finset.card_le_card hsub_Icc
          _ = N_max := by simp
      have hlog_pow : (Real.log 2) ^ (34 + A) ≤ (Real.log x) ^ (34 + A) :=
        Real.rpow_le_rpow hlog2.le (Real.log_le_log zero_lt_two hx) (by linarith)
      calc ((psiLinearExceptionalSet S x A).card : ℝ)
          ≤ (N_max : ℝ) := Nat.cast_le.mpr hcard_le
        _ = C * (Real.log 2) ^ (34 + A) := by
            dsimp only [C]; rw [div_mul_cancel₀ _ (by positivity)]
        _ ≤ C * (Real.log x) ^ (34 + A) :=
            mul_le_mul_of_nonneg_left hlog_pow hC_pos.le

/-- **Level-of-distribution sharpness counterexample** (standard Lean axioms only): at dyadic scale
  $Q = x$, Baker's
polylogarithmic exceptional-set bound $O_A((\log x)^{34 + A})$ is false for every $A > 0$,
witnessed by the pairwise coprime set of prime moduli $p \in (x, 2x]$, for which $\psi(x; p, 1) = 0$
makes every $p \in S$ exceptional while $\# S \gg x / \log x$. -/
theorem not_exists_baker_bound_at_self (A : ℝ) (hA : 0 < A) :
    ¬ ∃ C > (0 : ℝ), ∀ x ≥ (2 : ℝ), ∀ S : Finset ℕ,
      IsPairwiseCoprimeDyadicModuliSet S x →
        ((psiLinearExceptionalSet S x A).card : ℝ) ≤ C * (Real.log x) ^ (34 + A) := by
  rintro ⟨C, hC_pos, hBaker⟩
  obtain ⟨c_t, C_t, hc_t, hC_t, htheta⟩ := Chebyshev.exists_abs_theta_sub_self_le_exp_sqrt_log
  set s₀ : ℝ := max 0 (Real.log (6 * C_t) / c_t)
  obtain ⟨X₁, hX₁_9, hpoly⟩ :=
    exists_rpow_log_div_rpow_le (35 + A) 1 (1 / (8 * C)) zero_lt_one (by positivity)
  set x : ℝ := max X₁ (Real.exp (s₀ ^ 2))
  have hx9 : 9 ≤ x := hX₁_9.trans (le_max_left _ _)
  have hx2 : 2 ≤ x := by linarith
  have hx_pos : 0 < x := by linarith
  have hexp_small : ∀ t ≥ x, C_t * Real.exp (-c_t * Real.sqrt (Real.log t)) ≤ 1 / 6 := by
    intro t ht
    have hlog : s₀ ^ 2 ≤ Real.log t := by
      have h := Real.log_le_log (Real.exp_pos (s₀ ^ 2)) ((le_max_right _ _).trans ht)
      rwa [Real.log_exp] at h
    have hs : Real.log (6 * C_t) / c_t ≤ Real.sqrt (Real.log t) := by
      calc Real.log (6 * C_t) / c_t ≤ s₀ := le_max_right _ _
        _ = Real.sqrt (s₀ ^ 2) := (Real.sqrt_sq (le_max_left _ _)).symm
        _ ≤ Real.sqrt (Real.log t) := Real.sqrt_le_sqrt hlog
    have hmul : Real.log (6 * C_t) ≤ c_t * Real.sqrt (Real.log t) := by
      linarith [(div_le_iff₀ hc_t).mp hs]
    have hexp : Real.exp (-c_t * Real.sqrt (Real.log t)) ≤ 1 / (6 * C_t) := by
      calc Real.exp (-c_t * Real.sqrt (Real.log t))
          ≤ Real.exp (-Real.log (6 * C_t)) := Real.exp_le_exp.mpr (by linarith)
        _ = 1 / (6 * C_t) := by rw [Real.exp_neg, Real.exp_log (by positivity), one_div]
    calc C_t * Real.exp (-c_t * Real.sqrt (Real.log t))
        ≤ C_t * (1 / (6 * C_t)) := mul_le_mul_of_nonneg_left hexp hC_t.le
      _ = 1 / 6 := by field_simp [hC_t.ne']
  set S : Finset ℕ := (Finset.Ioc ⌊x⌋₊ ⌊2 * x⌋₊).filter Nat.Prime
  have hS_dyadic : IsPairwiseCoprimeDyadicModuliSet S x := by
    refine ⟨fun p hp ↦ ?_, fun p hp q hq hpq ↦ ?_⟩
    · obtain ⟨hp_ioc, _⟩ := Finset.mem_filter.mp hp
      obtain ⟨hp_gt, hp_le⟩ := Finset.mem_Ioc.mp hp_ioc
      refine ⟨?_, (Nat.cast_le.mpr hp_le).trans (Nat.floor_le (by linarith))⟩
      by_contra hle
      push Not at hle
      exact absurd ((Nat.le_floor_iff hx_pos.le).mpr hle) (not_le.mpr hp_gt)
    · have hp_pr : p.Prime := (Finset.mem_filter.mp hp).2
      have hq_pr : q.Prime := (Finset.mem_filter.mp hq).2
      exact (Nat.coprime_primes hp_pr hq_pr).mpr hpq
  have hS_all_exc : psiLinearExceptionalSet S x A = S := by
    ext p
    simp only [mem_psiLinearExceptionalSet_iff, and_iff_left_iff_imp]
    intro hp
    obtain ⟨hp_lo, _⟩ := hS_dyadic.1 p hp
    have hp_prime : p.Prime := (Finset.mem_filter.mp hp).2
    have : NeZero p := ⟨hp_prime.ne_zero⟩
    have hpsi0 : psiMod p (1 : ZMod p) x = 0 := by
      rw [psiMod_def]
      refine Finset.sum_eq_zero fun n hn ↦ ?_
      obtain ⟨hn_ioc, hn_mod⟩ := Finset.mem_filter.mp hn
      obtain ⟨hn_pos, hn_le⟩ := Finset.mem_Ioc.mp hn_ioc
      have hnx : (n : ℝ) ≤ x := (Nat.cast_le.mpr hn_le).trans (Nat.floor_le hx_pos.le)
      have hnp : n < p := Nat.cast_lt.mp (hnx.trans_lt hp_lo)
      have h1p : 1 < p := hp_prime.one_lt
      have hn1 : n = 1 := by
        rw [← Nat.cast_one] at hn_mod
        have hz : n ≡ 1 [MOD p] := (ZMod.natCast_eq_natCast_iff n 1 p).mp hn_mod
        rw [Nat.ModEq, Nat.mod_eq_of_lt hnp, Nat.mod_eq_of_lt h1p] at hz
        exact hz
      simp [hn1]
    have herr_ge : x / p.totient ≤ supPsiModError p x := by
      have h1 := abs_psiMod_sub_le_supPsiModError (q := p) isUnit_one (x := x) (y := x)
        ⟨hx2, le_rfl⟩
      have htot_nn : 0 ≤ x / p.totient := div_nonneg hx_pos.le (Nat.cast_nonneg _)
      rwa [hpsi0, zero_sub, abs_neg, abs_of_nonneg htot_nn] at h1
    have hlogx_gt1 : 1 < Real.log x := by
      have he : Real.exp 1 < x := by linarith [Real.exp_one_lt_d9]
      simpa [Real.log_exp] using Real.log_lt_log (Real.exp_pos 1) he
    have hpow_gt1 : 1 < (Real.log x) ^ A := Real.one_lt_rpow hlogx_gt1 hA
    have htot_pos : 0 < (p.totient : ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr hp_prime.pos)
    have hdiv_lt : x / ((p.totient : ℝ) * (Real.log x) ^ A) < x / p.totient := by
      rw [div_lt_div_iff₀ (by positivity) htot_pos]
      nlinarith [mul_lt_mul_of_pos_left hpow_gt1 (mul_pos hx_pos htot_pos)]
    exact hdiv_lt.trans_le herr_ge
  have htheta_diff : x / 2 ≤ Chebyshev.theta (2 * x) - Chebyshev.theta x := by
    have ht1 : |Chebyshev.theta x - x| ≤ x / 6 := by
      calc |Chebyshev.theta x - x|
          ≤ C_t * x * Real.exp (-c_t * Real.sqrt (Real.log x)) := htheta x hx2
        _ = x * (C_t * Real.exp (-c_t * Real.sqrt (Real.log x))) := by ring
        _ ≤ x * (1 / 6) := mul_le_mul_of_nonneg_left (hexp_small x le_rfl) hx_pos.le
        _ = x / 6 := by ring
    have ht2 : |Chebyshev.theta (2 * x) - 2 * x| ≤ (2 * x) / 6 := by
      calc |Chebyshev.theta (2 * x) - 2 * x|
          ≤ C_t * (2 * x) * Real.exp (-c_t * Real.sqrt (Real.log (2 * x))) :=
            htheta (2 * x) (by linarith)
        _ = (2 * x) * (C_t * Real.exp (-c_t * Real.sqrt (Real.log (2 * x)))) := by ring
        _ ≤ (2 * x) * (1 / 6) :=
            mul_le_mul_of_nonneg_left (hexp_small (2 * x) (by linarith)) (by linarith)
        _ = (2 * x) / 6 := by ring
    linarith [(abs_le.mp ht1).2, (abs_le.mp ht2).1]
  have hsum_theta : Chebyshev.theta (2 * x) - Chebyshev.theta x = ∑ p ∈ S, Real.log p := by
    have hfl_le : ⌊x⌋₊ ≤ ⌊2 * x⌋₊ := Nat.floor_mono (by linarith)
    have hunion : (Finset.Ioc 0 ⌊2 * x⌋₊).filter Nat.Prime =
        (Finset.Ioc 0 ⌊x⌋₊).filter Nat.Prime ∪ S := by
      ext p
      simp only [S, Finset.mem_union, Finset.mem_filter, Finset.mem_Ioc]
      constructor
      · rintro ⟨⟨hp0, hp2x⟩, hpp⟩
        rcases le_or_gt p ⌊x⌋₊ with hpx | hpx
        · exact Or.inl ⟨⟨hp0, hpx⟩, hpp⟩
        · exact Or.inr ⟨⟨hpx, hp2x⟩, hpp⟩
      · rintro (⟨⟨hp0, hpx⟩, hpp⟩ | ⟨⟨hpx, hp2x⟩, hpp⟩)
        · exact ⟨⟨hp0, hpx.trans hfl_le⟩, hpp⟩
        · exact ⟨⟨Nat.lt_of_le_of_lt (Nat.zero_le _) hpx, hp2x⟩, hpp⟩
    have hdisj : Disjoint ((Finset.Ioc 0 ⌊x⌋₊).filter Nat.Prime) S := by
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      have h1 := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp1).1).2
      have h2 := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp2).1).1
      omega
    rw [Chebyshev.theta, Chebyshev.theta, hunion, Finset.sum_union hdisj, add_sub_cancel_left]
  have hlog2x_le : Real.log (2 * x) ≤ 2 * Real.log x := by
    rw [Real.log_mul two_ne_zero hx_pos.ne']
    have h2x : Real.log 2 ≤ Real.log x := Real.log_le_log zero_lt_two (by linarith)
    linarith
  have hcard_lo : x / (4 * Real.log x) ≤ (S.card : ℝ) := by
    have hsum_le : ∑ p ∈ S, Real.log p ≤ (S.card : ℝ) * (2 * Real.log x) := by
      calc ∑ p ∈ S, Real.log p
          ≤ ∑ _p ∈ S, Real.log (2 * x) := by
            refine Finset.sum_le_sum fun p hp ↦ ?_
            have hp_pos : 0 < (p : ℝ) := Nat.cast_pos.mpr (Finset.mem_filter.mp hp).2.pos
            exact Real.log_le_log hp_pos (hS_dyadic.1 p hp).2
        _ = (S.card : ℝ) * Real.log (2 * x) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (S.card : ℝ) * (2 * Real.log x) :=
            mul_le_mul_of_nonneg_left hlog2x_le (Nat.cast_nonneg _)
    have hlogx_pos : 0 < Real.log x := Real.log_pos (by linarith)
    rw [div_le_iff₀ (by positivity)]
    linarith
  have hcard_hi : (S.card : ℝ) ≤ C * (Real.log x) ^ (34 + A) := by
    have h := hBaker x hx2 S hS_dyadic
    rwa [hS_all_exc] at h
  have hpoly_x := hpoly x (le_max_left _ _)
  rw [Real.rpow_one] at hpoly_x
  have hlogx_pos : 0 < Real.log x := Real.log_pos (by linarith)
  have hcontra : C * (Real.log x) ^ (34 + A) < x / (4 * Real.log x) := by
    rw [lt_div_iff₀ (by positivity)]
    have hprod : C * (Real.log x) ^ (34 + A) * (4 * Real.log x) =
        4 * C * (Real.log x) ^ (35 + A) := by
      calc C * (Real.log x) ^ (34 + A) * (4 * Real.log x)
          = 4 * C * ((Real.log x) ^ (34 + A) * (Real.log x) ^ (1 : ℝ)) := by
            rw [Real.rpow_one]; ring
        _ = 4 * C * (Real.log x) ^ (35 + A) := by rw [← Real.rpow_add hlogx_pos]; ring_nf
    rw [hprod]
    have hmul : 4 * C * (Real.log x) ^ (35 + A) ≤ 4 * C * ((1 / (8 * C)) * x) :=
      mul_le_mul_of_nonneg_left hpoly_x (by positivity)
    have hhalf : 4 * C * ((1 / (8 * C)) * x) = x / 2 := by field_simp [hC_pos.ne']; ring
    linarith
  linarith

end StandardLeanAxiomsBaseAndSharpness

/-! ### 3. Canonical Megatheorem Pillar (Baker 2020) -/

section BakerMegatheorem

/-- **Baker's Bombieri–Vinogradov theorem for pairwise coprime moduli** (Roger C. Baker,
*A theorem of Bombieri–Vinogradov type with few exceptional moduli*, Acta Arith. 195 (2020),
no. 3, 313–325, Theorem 1): for every $A > 0$, there exists $C > 0$ such that for all $x \ge 2$,
all $Q \le x^{9/40}$, and every finite set $S$ of pairwise coprime moduli in $(Q, 2Q]$, the number
of $q \in S$ satisfying
$\sup_{2 \le y \le x} \max_{(a, q) = 1} \lvert \psi(y; q, a) - y / \varphi(q) \rvert >
x / (\varphi(q)(\log x)^A)$ is at most $C (\log x)^{34 + A}$. -/
megatheorem bakerPairwiseCoprimeModuli (A : ℝ) (hA : 0 < A) :
    ∃ C > (0 : ℝ), ∀ x ≥ (2 : ℝ), ∀ Q : ℝ, Q ≤ x ^ (9 / 40 : ℝ) →
      ∀ S : Finset ℕ, IsPairwiseCoprimeDyadicModuliSet S Q →
        ((psiLinearExceptionalSet S x A).card : ℝ) ≤ C * (Real.log x) ^ (34 + A)

end BakerMegatheorem

/-! ### 4. Standard Megatheorem Corollaries -/

section BakerCorollaries

/-- Baker bound for arbitrary real $A \in \mathbb{R}$ (modulo `bakerPairwiseCoprimeModuli`): for
$x \ge 3$ and $Q \le x^{9/40}$, the exceptional set in any pairwise coprime dyadic family
$S \subset (Q, 2Q]$ has cardinality $O_A((\log x)^{34 + \max(A, 1)})$. -/
@[megatheorem_corollary]
theorem exists_card_psiLinearExceptionalSet_le (A : ℝ) :
    ∃ C > (0 : ℝ), ∀ x ≥ (3 : ℝ), ∀ Q : ℝ, Q ≤ x ^ (9 / 40 : ℝ) →
      ∀ S : Finset ℕ, IsPairwiseCoprimeDyadicModuliSet S Q →
        ((psiLinearExceptionalSet S x A).card : ℝ) ≤ C * (Real.log x) ^ (34 + max A 1) := by
  set A' : ℝ := max A 1
  have hA'_pos : 0 < A' := lt_of_lt_of_le zero_lt_one (le_max_right A 1)
  obtain ⟨C, hC_pos, hBaker⟩ := bakerPairwiseCoprimeModuli A' hA'_pos
  refine ⟨C, hC_pos, fun x hx Q hQ S hS ↦ ?_⟩
  have hlog1 : 1 ≤ Real.log x := by
    have he : Real.exp 1 ≤ x := by linarith [Real.exp_one_lt_d9]
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) he
  have hsub : psiLinearExceptionalSet S x A ⊆ psiLinearExceptionalSet S x A' := by
    intro q hq
    rw [mem_psiLinearExceptionalSet_iff] at hq ⊢
    refine ⟨hq.1, lt_of_le_of_lt ?_ hq.2⟩
    rcases eq_or_ne q 0 with rfl | hq0
    · simp
    · have htot_pos : 0 < (q.totient : ℝ) :=
        Nat.cast_pos.mpr (Nat.totient_pos.mpr (Nat.pos_of_ne_zero hq0))
      exact div_le_div_of_nonneg_left (by linarith) (by positivity)
        (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_exponent_le hlog1 (le_max_left A 1)) htot_pos.le)
  exact (Nat.cast_le.mpr (Finset.card_le_card hsub)).trans
    (hBaker x (by linarith) Q hQ S hS)

/-- Pigeonhole non-exceptional modulus extraction: whenever $S \subset (Q, 2Q]$ is a pairwise
coprime dyadic modulus set ($Q \le x^{9/40}$, $x \ge 2$) whose cardinality strictly exceeds
Baker's exceptional bound, $S$ contains at least one modulus $q$ satisfying
$\sup_{2 \le y \le x} E(y; q) \le x / (\varphi(q)(\log x)^A)$. -/
@[megatheorem_corollary]
theorem exists_mem_notMem_psiLinearExceptionalSet {A : ℝ} (hA : 0 < A) :
    ∃ C > (0 : ℝ), ∀ x ≥ (2 : ℝ), ∀ Q : ℝ, Q ≤ x ^ (9 / 40 : ℝ) →
      ∀ S : Finset ℕ, IsPairwiseCoprimeDyadicModuliSet S Q →
        C * (Real.log x) ^ (34 + A) < (S.card : ℝ) →
          ∃ q ∈ S, supPsiModError q x ≤ x / ((q.totient : ℝ) * (Real.log x) ^ A) := by
  obtain ⟨C, hC_pos, hBaker⟩ := bakerPairwiseCoprimeModuli A hA
  refine ⟨C, hC_pos, fun x hx Q hQ S hS hcard ↦ ?_⟩
  have hexc_lt : (psiLinearExceptionalSet S x A).card < S.card :=
    Nat.cast_lt.mp ((hBaker x hx Q hQ S hS).trans_lt hcard)
  have hsub : psiLinearExceptionalSet S x A ⊂ S :=
    Finset.ssubset_iff_subset_ne.mpr
      ⟨Finset.filter_subset _ _, fun heq ↦ hexc_lt.ne (congrArg Finset.card heq)⟩
  obtain ⟨q, hqS, hq_not⟩ := Finset.exists_of_ssubset hsub
  rw [mem_psiLinearExceptionalSet_iff, not_and, not_lt] at hq_not
  exact ⟨q, hqS, hq_not hqS⟩

end BakerCorollaries

end PaperLib.Chebyshev
