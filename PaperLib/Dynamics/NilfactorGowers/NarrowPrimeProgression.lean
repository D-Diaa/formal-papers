module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import PaperLib.Dynamics.Ergodic.ShortWindowMajorant
import PaperLib.Dynamics.NilfactorGowers.DenseSzemeredi
import PaperLib.Dynamics.NilfactorGowers.GreenTao
import PaperLib.Dynamics.NilfactorGowers.RelativeCounting
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.NumberTheory.Bertrand
import Mathlib.NumberTheory.Primorial
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Quantitative Narrow-Step Prime Arithmetic Progressions

This module proves the quantitative narrow-step Green–Tao theorem of Tao–Ziegler (2015) and
Shao (2017) from standard Lean axioms, develops its finite-progression API, establishes standard
corollaries (including the $\delta = 1/10$ form and greedy extraction of pairwise disjoint narrow
prime progressions), and records explicit base cases ($L = 1, 2$) and hypothesis-sharpness
counterexamples.

## Main declarations

* `Nat.IsNarrowArithProg`, `Nat.isNarrowArithProg_def`, `Nat.isNarrowArithProg_iff`,
  `Nat.IsNarrowArithProg.pos_step`, `Nat.IsNarrowArithProg.step_lt`,
  `Nat.IsNarrowArithProg.mem`, `Nat.IsNarrowArithProg.mono_K`, `Nat.IsNarrowArithProg.mono_A`,
  `Nat.arithProgFinset`, `Nat.arithProgFinset_def`, `Nat.mem_arithProgFinset_iff`,
  `Nat.card_arithProgFinset`, `Nat.IsNarrowArithProg.arithProgFinset_subset`.
* `Nat.tao_ziegler_shao_narrow_prime_ap`.
* `Nat.tao_ziegler_shao_narrow_prime_ap_tenth`,
  `Nat.exists_disjoint_narrow_prime_ap_finset`.
* `Nat.tao_ziegler_shao_narrow_prime_ap_one`, `Nat.tao_ziegler_shao_narrow_prime_ap_two`,
  `Nat.not_tao_ziegler_shao_narrow_prime_ap_without_density`,
  `Nat.not_narrow_prime_ap_without_large_d₀`.
-/

public section

namespace Nat

open scoped BigOperators

/-! ### Section 1: Narrow Arithmetic Progression API -/

section NarrowArithProgAPI

/-- A finite set $A \subseteq \mathbb{N}$ contains a *narrow $L$-term arithmetic progression*
with initial term $a$, common difference $s$, and step bound $K \in \mathbb{R}$ if $0 < s < K$
and $a + j s \in A$ for every $0 \le j < L$. -/
def IsNarrowArithProg (A : Finset ℕ) (L : ℕ) (K : ℝ) (a s : ℕ) : Prop :=
  0 < s ∧ (s : ℝ) < K ∧ ∀ j : ℕ, j < L → a + j * s ∈ A

/-- Definitional unfolding of `Nat.IsNarrowArithProg`. -/
theorem isNarrowArithProg_def (A : Finset ℕ) (L : ℕ) (K : ℝ) (a s : ℕ) :
    IsNarrowArithProg A L K a s =
      (0 < s ∧ (s : ℝ) < K ∧ ∀ j : ℕ, j < L → a + j * s ∈ A) := by
  rfl

@[simp, grind =]
theorem isNarrowArithProg_iff (A : Finset ℕ) (L : ℕ) (K : ℝ) (a s : ℕ) :
    IsNarrowArithProg A L K a s ↔
      0 < s ∧ (s : ℝ) < K ∧ ∀ j : ℕ, j < L → a + j * s ∈ A := by
  rfl

/-- A narrow arithmetic progression has positive common difference. -/
theorem IsNarrowArithProg.pos_step {A : Finset ℕ} {L : ℕ} {K : ℝ} {a s : ℕ}
    (h : IsNarrowArithProg A L K a s) : 0 < s := by
  exact h.1

/-- The common difference of a narrow arithmetic progression is strictly less than the step
bound $K$. -/
theorem IsNarrowArithProg.step_lt {A : Finset ℕ} {L : ℕ} {K : ℝ} {a s : ℕ}
    (h : IsNarrowArithProg A L K a s) : (s : ℝ) < K := by
  exact h.2.1

/-- Every index $j < L$ produces an element $a + j s \in A$. -/
theorem IsNarrowArithProg.mem {A : Finset ℕ} {L : ℕ} {K : ℝ} {a s : ℕ}
    (h : IsNarrowArithProg A L K a s) {j : ℕ} (hj : j < L) : a + j * s ∈ A := by
  exact h.2.2 j hj

/-- Monotonicity of `Nat.IsNarrowArithProg` in the step bound $K$. -/
theorem IsNarrowArithProg.mono_K {A : Finset ℕ} {L : ℕ} {K₁ K₂ : ℝ} {a s : ℕ}
    (h : IsNarrowArithProg A L K₁ a s) (hK : K₁ ≤ K₂) :
    IsNarrowArithProg A L K₂ a s := by
  exact ⟨h.1, h.2.1.trans_le hK, h.2.2⟩

/-- Monotonicity of `Nat.IsNarrowArithProg` in the ambient finite set $A$. -/
theorem IsNarrowArithProg.mono_A {A B : Finset ℕ} {L : ℕ} {K : ℝ} {a s : ℕ}
    (h : IsNarrowArithProg A L K a s) (hAB : A ⊆ B) :
    IsNarrowArithProg B L K a s := by
  exact ⟨h.1, h.2.1, fun j hj ↦ hAB (h.2.2 j hj)⟩

/-- The finite set $\{a + j s \mid 0 \le j < L\}$ of terms of an $L$-term arithmetic progression
with initial term $a$ and common difference $s$. -/
def arithProgFinset (a s L : ℕ) : Finset ℕ :=
  (Finset.range L).image fun j ↦ a + j * s

/-- Definitional unfolding of `Nat.arithProgFinset`. -/
theorem arithProgFinset_def (a s L : ℕ) :
    arithProgFinset a s L = (Finset.range L).image fun j ↦ a + j * s := by
  rfl

@[simp, grind =]
theorem mem_arithProgFinset_iff {a s L x : ℕ} :
    x ∈ arithProgFinset a s L ↔ ∃ j < L, a + j * s = x := by
  simp [arithProgFinset_def]

/-- When the common difference $s$ is positive, `arithProgFinset a s L` has cardinality $L$. -/
theorem card_arithProgFinset {a s L : ℕ} (hs : 0 < s) :
    (arithProgFinset a s L).card = L := by
  rw [arithProgFinset_def, Finset.card_image_of_injective _ (fun j₁ j₂ h ↦ ?_),
    Finset.card_range]
  exact Nat.eq_of_mul_eq_mul_right hs (Nat.add_left_cancel h)

/-- The term set `arithProgFinset a s L` of a narrow arithmetic progression in $A$ is a subset
of $A$. -/
theorem IsNarrowArithProg.arithProgFinset_subset {A : Finset ℕ} {L : ℕ} {K : ℝ} {a s : ℕ}
    (h : IsNarrowArithProg A L K a s) : arithProgFinset a s L ⊆ A := by
  intro x hx
  rw [mem_arithProgFinset_iff] at hx
  rcases hx with ⟨j, hj, rfl⟩
  exact h.mem hj

end NarrowArithProgAPI

/-! ### Section 2: Base Cases (`L = 1, 2`) and Short-Window Pigeonhole Helpers -/

section BaseCasesAndHelpers

private lemma one_lt_log_of_three_le {d : ℕ} (hd : 3 ≤ d) : 1 < Real.log (d : ℝ) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  rw [Real.lt_log_iff_exp_lt hd_pos]
  have hd3 : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  linarith [Real.exp_one_lt_d9]

private lemma log_le_two_mul_sqrt {d : ℕ} (hd : 1 ≤ d) :
    Real.log (d : ℝ) ≤ 2 * Real.sqrt (d : ℝ) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  have hs_pos : 0 < Real.sqrt (d : ℝ) := Real.sqrt_pos.mpr hd_pos
  have hsq : Real.sqrt (d : ℝ) * Real.sqrt (d : ℝ) = (d : ℝ) :=
    Real.mul_self_sqrt hd_pos.le
  have hlog : Real.log (d : ℝ) = 2 * Real.log (Real.sqrt (d : ℝ)) := by
    conv_lhs => rw [← hsq]
    rw [Real.log_mul hs_pos.ne' hs_pos.ne']
    ring
  have hle : Real.log (Real.sqrt (d : ℝ)) ≤ Real.sqrt (d : ℝ) := by
    linarith [Real.log_le_sub_one_of_pos hs_pos]
  linarith

private lemma sum_sub_fin :
    ∀ {n : ℕ} (f : Fin (n + 1) → ℝ),
      ∑ i : Fin n, (f i.succ - f i.castSucc) = f (Fin.last n) - f 0
  | 0, f => by simp
  | n + 1, f => by
    rw [Fin.sum_univ_castSucc]
    have ih := sum_sub_fin (fun j : Fin (n + 1) ↦ f j.castSucc)
    simp only [Fin.castSucc_zero, Fin.castSucc_succ] at ih ⊢
    rw [ih]
    have hlast : (Fin.last n).succ = Fin.last (n + 1) := by
      ext
      simp
    rw [hlast]
    ring

/-- Explicit base case $L = 1$ of `tao_ziegler_shao_narrow_prime_ap`: for every $\delta > 0$,
taking $C = 2$ and $d_0 = 3$ yields a $1$-term progression of step $s = 1 < 2 (\log d)^2$ in every
nonempty prime subset $A \subseteq \{1, \dots, d\}$ with $|A| > \delta d / \log d$. -/
theorem tao_ziegler_shao_narrow_prime_ap_one (δ : ℝ) (hδ : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∃ d₀ : ℕ, 2 ≤ d₀ ∧
      ∀ d : ℕ, d₀ ≤ d → ∀ A : Finset ℕ,
        (∀ p ∈ A, p ∈ Finset.Icc 1 d ∧ Nat.Prime p) →
        δ * (d : ℝ) / Real.log (d : ℝ) < (A.card : ℝ) →
        ∃ a s : ℕ, IsNarrowArithProg A 1 (C * (Real.log (d : ℝ)) ^ C) a s := by
  refine ⟨2, by norm_num, 3, by norm_num, fun d hd A _ hcard ↦ ?_⟩
  have hlog1 : 1 < Real.log (d : ℝ) := one_lt_log_of_three_le hd
  have hlog_pos : 0 < Real.log (d : ℝ) := zero_lt_one.trans hlog1
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  have hcard_pos : (0 : ℝ) < (A.card : ℝ) := lt_trans (by positivity) hcard
  have hA_ne : A.Nonempty := Finset.card_pos.mp (Nat.cast_pos.mp hcard_pos)
  obtain ⟨a, ha⟩ := hA_ne
  refine ⟨a, 1, zero_lt_one, ?_, fun j hj ↦ ?_⟩
  · have hpow : (1 : ℝ) ≤ (Real.log (d : ℝ)) ^ (2 : ℝ) :=
      Real.one_le_rpow hlog1.le (by norm_num)
    calc ((1 : ℕ) : ℝ) < 2 * 1 := by norm_num
      _ ≤ 2 * (Real.log (d : ℝ)) ^ (2 : ℝ) := mul_le_mul_of_nonneg_left hpow (by norm_num)
  · obtain rfl := Nat.lt_one_iff.mp hj
    simpa using ha

/-- Explicit base case $L = 2$ of `tao_ziegler_shao_narrow_prime_ap`: by the pigeonhole principle
on consecutive gaps of a subset $A \subseteq \{1, \dots, d\}$ with $|A| > \delta d / \log d$, there
exist two elements of $A$ at positive distance strictly less than $C (\log d)^C$ for
$C = \max(2, 2 / \delta + 1)$ and all sufficiently large $d$. -/
theorem tao_ziegler_shao_narrow_prime_ap_two (δ : ℝ) (hδ : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∃ d₀ : ℕ, 2 ≤ d₀ ∧
      ∀ d : ℕ, d₀ ≤ d → ∀ A : Finset ℕ,
        (∀ p ∈ A, p ∈ Finset.Icc 1 d ∧ Nat.Prime p) →
        δ * (d : ℝ) / Real.log (d : ℝ) < (A.card : ℝ) →
        ∃ a s : ℕ, IsNarrowArithProg A 2 (C * (Real.log (d : ℝ)) ^ C) a s := by
  let C : ℝ := max 2 (2 / δ + 1)
  have hC2 : (2 : ℝ) ≤ C := le_max_left _ _
  have hC1 : (1 : ℝ) ≤ C := le_trans (by norm_num) hC2
  have hC_pos : 0 < C := lt_of_lt_of_le (by norm_num) hC2
  have hC_gt : 2 / δ < C := lt_of_lt_of_le (by linarith) (le_max_right _ _)
  let d₀ : ℕ := max 3 (Nat.ceil ((4 / δ) ^ 2))
  refine ⟨C, hC_pos, d₀, le_trans (by norm_num) (le_max_left _ _), fun d hd A hA hcard ↦ ?_⟩
  have hd3 : 3 ≤ d := le_trans (le_max_left _ _) hd
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlog1 : 1 < Real.log (d : ℝ) := one_lt_log_of_three_le hd3
  have hlog_pos : 0 < Real.log (d : ℝ) := zero_lt_one.trans hlog1
  have hsqrt_ge : 4 / δ ≤ Real.sqrt (d : ℝ) := by
    have hceil : (4 / δ) ^ 2 ≤ (d : ℝ) := by
      have h1 : Nat.ceil ((4 / δ) ^ 2) ≤ d := le_trans (le_max_right _ _) hd
      exact (Nat.le_ceil _).trans (by exact_mod_cast h1)
    have h4 : 0 ≤ 4 / δ := by positivity
    rw [← Real.sqrt_sq h4]
    exact Real.sqrt_le_sqrt hceil
  have hdens_ge_two : (2 : ℝ) ≤ δ * (d : ℝ) / Real.log (d : ℝ) := by
    have hlog_le : Real.log (d : ℝ) ≤ 2 * Real.sqrt (d : ℝ) := log_le_two_mul_sqrt (by omega)
    have hs_pos : 0 < Real.sqrt (d : ℝ) := Real.sqrt_pos.mpr hd_pos
    have hstep1 :
        δ * (d : ℝ) / (2 * Real.sqrt (d : ℝ)) ≤ δ * (d : ℝ) / Real.log (d : ℝ) :=
      div_le_div_of_nonneg_left (by positivity) hlog_pos hlog_le
    have hstep2 : δ * (d : ℝ) / (2 * Real.sqrt (d : ℝ)) = δ * Real.sqrt (d : ℝ) / 2 := by
      have hsq : Real.sqrt (d : ℝ) * Real.sqrt (d : ℝ) = (d : ℝ) :=
        Real.mul_self_sqrt hd_pos.le
      field_simp
      nlinarith
    have hstep3 : (2 : ℝ) ≤ δ * Real.sqrt (d : ℝ) / 2 := by
      have hmul := mul_le_mul_of_nonneg_left hsqrt_ge hδ.le
      have hcancel : δ * (4 / δ) = 4 := by field_simp
      linarith
    linarith
  have hcard_gt_two : (2 : ℝ) < (A.card : ℝ) := lt_of_le_of_lt hdens_ge_two hcard
  have hcard_ge_two : 2 ≤ A.card := by
    have hlt : 2 < A.card := Nat.cast_lt.mp hcard_gt_two
    omega
  set m : ℕ := A.card - 1
  have hm_succ : m + 1 = A.card := by omega
  have hm_real : (m : ℝ) = (A.card : ℝ) - 1 := by
    have : (m : ℝ) + 1 = (A.card : ℝ) := by exact_mod_cast hm_succ
    linarith
  have hm_gt : δ / 2 * (d : ℝ) / Real.log (d : ℝ) < (m : ℝ) := by
    have h1 : (1 : ℝ) ≤ δ / 2 * (d : ℝ) / Real.log (d : ℝ) := by
      have :
          δ / 2 * (d : ℝ) / Real.log (d : ℝ) = (δ * (d : ℝ) / Real.log (d : ℝ)) / 2 := by
        ring
      linarith
    have h2 :
        δ * (d : ℝ) / Real.log (d : ℝ) = 2 * (δ / 2 * (d : ℝ) / Real.log (d : ℝ)) := by
      ring
    linarith
  have hK_ge : 2 / δ * Real.log (d : ℝ) ≤ C * (Real.log (d : ℝ)) ^ C := by
    have hpow : Real.log (d : ℝ) ≤ (Real.log (d : ℝ)) ^ C := by
      simpa using Real.rpow_le_rpow_of_exponent_le hlog1.le hC1
    calc 2 / δ * Real.log (d : ℝ)
        ≤ C * Real.log (d : ℝ) := mul_le_mul_of_nonneg_right hC_gt.le hlog_pos.le
      _ ≤ C * (Real.log (d : ℝ)) ^ C := mul_le_mul_of_nonneg_left hpow hC_pos.le
  have hprod_gt : (d : ℝ) < (m : ℝ) * (C * (Real.log (d : ℝ)) ^ C) := by
    have hleft_pos : 0 < δ / 2 * (d : ℝ) / Real.log (d : ℝ) := by positivity
    have hright_pos : 0 < 2 / δ * Real.log (d : ℝ) := by positivity
    have hmul1 :
        (δ / 2 * (d : ℝ) / Real.log (d : ℝ)) * (2 / δ * Real.log (d : ℝ)) = (d : ℝ) := by
      field_simp
    calc (d : ℝ)
        = (δ / 2 * (d : ℝ) / Real.log (d : ℝ)) * (2 / δ * Real.log (d : ℝ)) := hmul1.symm
      _ < (m : ℝ) * (2 / δ * Real.log (d : ℝ)) := mul_lt_mul_of_pos_right hm_gt hright_pos
      _ ≤ (m : ℝ) * (C * (Real.log (d : ℝ)) ^ C) :=
          mul_le_mul_of_nonneg_left hK_ge (Nat.cast_nonneg m)
  let e : Fin (m + 1) ↪o ℕ := A.orderEmbOfFin hm_succ.symm
  have he_mem (k : Fin (m + 1)) : e k ∈ A := Finset.orderEmbOfFin_mem A hm_succ.symm k
  by_contra hno
  have hgap_ge : ∀ i : Fin m,
      C * (Real.log (d : ℝ)) ^ C ≤ (e i.succ : ℝ) - (e i.castSucc : ℝ) := by
    intro i
    have hlt_e : e i.castSucc < e i.succ := e.strictMono Fin.castSucc_lt_succ
    by_contra hlt_gap
    push Not at hlt_gap
    apply hno
    refine ⟨e i.castSucc, e i.succ - e i.castSucc, Nat.sub_pos_of_lt hlt_e, ?_, fun j hj ↦ ?_⟩
    · rwa [Nat.cast_sub hlt_e.le]
    · interval_cases j
      · simpa using he_mem i.castSucc
      · rw [one_mul, Nat.add_sub_of_le hlt_e.le]
        exact he_mem i.succ
  have hsum_ge : (m : ℝ) * (C * (Real.log (d : ℝ)) ^ C) ≤
      ∑ i : Fin m, ((e i.succ : ℝ) - (e i.castSucc : ℝ)) := by
    calc (m : ℝ) * (C * (Real.log (d : ℝ)) ^ C)
        = ∑ _i : Fin m, (C * (Real.log (d : ℝ)) ^ C) := by simp
      _ ≤ ∑ i : Fin m, ((e i.succ : ℝ) - (e i.castSucc : ℝ)) :=
          Finset.sum_le_sum fun i _ ↦ hgap_ge i
  have htele : ∑ i : Fin m, ((e i.succ : ℝ) - (e i.castSucc : ℝ)) =
      (e (Fin.last m) : ℝ) - (e 0 : ℝ) :=
    sum_sub_fin (fun k ↦ (e k : ℝ))
  have hlast_le : (e (Fin.last m) : ℝ) ≤ (d : ℝ) := by
    have hmem := (hA _ (he_mem (Fin.last m))).1
    exact_mod_cast (Finset.mem_Icc.mp hmem).2
  have hzero_ge : (1 : ℝ) ≤ (e 0 : ℝ) := by
    have hmem := (hA _ (he_mem 0)).1
    exact_mod_cast (Finset.mem_Icc.mp hmem).1
  linarith

private lemma coprime_residues_card_npp {W : ℕ} (hW : 2 ≤ W) :
    ((Finset.Ico 1 W).filter (fun b ↦ Nat.Coprime b W)).card = W.totient := by
  have hEq : (Finset.Ico 1 W).filter (fun b ↦ Nat.Coprime b W) =
      (Finset.range W).filter W.Coprime := by
    ext b
    simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_range]
    constructor
    · rintro ⟨⟨_, hbW⟩, hcop⟩
      exact ⟨hbW, hcop.symm⟩
    · rintro ⟨hbW, hcop⟩
      have hb0 : b ≠ 0 := by
        rintro rfl
        rw [Nat.coprime_zero_right] at hcop
        omega
      exact ⟨⟨Nat.pos_of_ne_zero hb0, hbW⟩, hcop.symm⟩
  rw [hEq, Nat.totient_eq_card_coprime]

private lemma log_pow_le_rpow_half {d E_N : ℕ} (hd1 : 1 ≤ d) (hEN : 1 ≤ E_N) :
    (Real.log (d : ℝ)) ^ E_N ≤ (2 * (E_N : ℝ)) ^ E_N * (d : ℝ) ^ (1 / 2 : ℝ) := by
  have hEN_pos : (0 : ℝ) < (E_N : ℝ) := Nat.cast_pos.mpr hEN
  have hε : (0 : ℝ) < 1 / (2 * (E_N : ℝ)) := by positivity
  have hlog : Real.log (d : ℝ) ≤ (2 * (E_N : ℝ)) * (d : ℝ) ^ (1 / (2 * (E_N : ℝ))) := by
    have h := Real.log_le_rpow_div (Nat.cast_nonneg d) hε
    rwa [div_div_eq_mul_div, div_one, mul_comm] at h
  have hlog_nn : 0 ≤ Real.log (d : ℝ) := Real.log_nonneg (Nat.one_le_cast.mpr hd1)
  have hrpow : (((d : ℝ) ^ (1 / (2 * (E_N : ℝ)))) ^ E_N) = (d : ℝ) ^ (1 / 2 : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg d)]
    congr 1
    field_simp [hEN_pos.ne']
  calc (Real.log (d : ℝ)) ^ E_N
      ≤ ((2 * (E_N : ℝ)) * (d : ℝ) ^ (1 / (2 * (E_N : ℝ)))) ^ E_N :=
        pow_le_pow_left₀ hlog_nn hlog E_N
    _ = (2 * (E_N : ℝ)) ^ E_N * (((d : ℝ) ^ (1 / (2 * (E_N : ℝ)))) ^ E_N) := mul_pow _ _ E_N
    _ = (2 * (E_N : ℝ)) ^ E_N * (d : ℝ) ^ (1 / 2 : ℝ) := by rw [hrpow]

private noncomputable def windowPrimeFn (A : Finset ℕ) (m W N R M_win b₀ y₀ : ℕ)
    (x : ZMod N) : ℝ :=
  if W * (y₀ + x.val) + b₀ ∈ A ∧ x.val < M_win then
    (Dynamics.gyNormConst m)⁻¹ * (((W.totient : ℝ) / (W : ℝ)) * Real.log (R : ℝ))
  else 0

private lemma windowPrimeFn_le_gyMajorant {A : Finset ℕ} {d m W N R M_win b₀ lo H y₀ : ℕ}
    [NeZero N] (hA : ∀ p ∈ A, p ∈ Finset.Icc 1 d ∧ Nat.Prime p)
    (hm1 : 1 ≤ m) (hW2 : 2 ≤ W) (hR2 : 2 ≤ R) (hb₀1 : 1 ≤ b₀)
    (hlo : lo = R + 1) (hy₀ : y₀ ∈ Finset.Ico lo (lo + H)) (x : ZMod N) :
    0 ≤ windowPrimeFn A m W N R M_win b₀ y₀ x ∧
      windowPrimeFn A m W N R M_win b₀ y₀ x ≤
        Dynamics.gyMajorant m W N R (W * y₀ + b₀) x := by
  dsimp only [windowPrimeFn]
  split_ifs with hcond
  · have hc_pos : 0 < Dynamics.gyNormConst m := Dynamics.gyNormConst_pos hm1
    have htot_nn : 0 ≤ (W.totient : ℝ) / (W : ℝ) := by positivity
    have hlog_nn : 0 ≤ Real.log (R : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ R))
    refine ⟨by positivity, ?_⟩
    have hp : (W * x.val + (W * y₀ + b₀)).Prime := by
      have heq : W * x.val + (W * y₀ + b₀) = W * (y₀ + x.val) + b₀ := by ring
      rw [heq]
      exact (hA _ hcond.1).2
    have hRx : R < W * x.val + (W * y₀ + b₀) := by
      have hy_ge : R + 1 ≤ y₀ := hlo ▸ (Finset.mem_Ico.mp hy₀).1
      nlinarith
    rw [Dynamics.gyMajorant_def, ZMod.sieveMajorant_eq_of_prime hp hR2 hRx
      (fun t ht ↦ Dynamics.gyCutoff_eq_zero_of_ge_one hm1 ht.le),
      Dynamics.gyCutoff_zero, one_pow, mul_one]
  · exact ⟨le_rfl, Dynamics.gyMajorant_nonneg hm1 (by omega) hR2 _ x⟩

private lemma window_prime_card_ge {A : Finset ℕ} {α δ : ℝ} {d W lo H M_win N : ℕ}
    (hA : ∀ p ∈ A, p ∈ Finset.Icc 1 d ∧ Nat.Prime p)
    (hcard : δ * (d : ℝ) / Real.log (d : ℝ) < (A.card : ℝ))
    (hα_le : α ≤ δ) (hd3 : 3 ≤ d) (hW1 : 1 ≤ W) (hMN : M_win ≤ N)
    (hloH : lo + H = d / W)
    (hcut : ((W * (lo + N + 2) : ℕ) : ℝ) * Real.log (d : ℝ) ≤ (α / 2) * (d : ℝ)) :
    (α / 2) * (d : ℝ) / Real.log (d : ℝ) ≤
      ((A.filter fun p ↦ W * (lo + M_win) ≤ p ∧ p < W * (lo + H)).card : ℝ) := by
  let A_int := A.filter fun p ↦ W * (lo + M_win) ≤ p ∧ p < W * (lo + H)
  let Low := Finset.Ico 1 (W * (lo + M_win))
  let High := Finset.Icc (W * (lo + H)) d
  have hsub : A ⊆ A_int ∪ (Low ∪ High) := by
    intro p hp
    obtain ⟨hpI, _⟩ := hA p hp
    obtain ⟨hp1, hpd⟩ := Finset.mem_Icc.mp hpI
    by_cases h1 : W * (lo + M_win) ≤ p
    · by_cases h2 : p < W * (lo + H)
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hp, h1, h2⟩)
      · exact Finset.mem_union_right _
          (Finset.mem_union_right _ (Finset.mem_Icc.mpr ⟨not_lt.mp h2, hpd⟩))
    · exact Finset.mem_union_right _
        (Finset.mem_union_left _ (Finset.mem_Ico.mpr ⟨hp1, not_le.mp h1⟩))
  have hLow_card : Low.card ≤ W * (lo + N) := by
    have h1 : Low.card = W * (lo + M_win) - 1 := by simp [Low]
    have h2 : W * (lo + M_win) ≤ W * (lo + N) := Nat.mul_le_mul_left W (by omega)
    omega
  have hHigh_card : High.card ≤ 2 * W := by
    have hdiv_le : W * (d / W) ≤ d := Nat.mul_div_le d W
    have hdiv_gt : d < W * (d / W) + W := by
      have hd_eq := Nat.div_add_mod d W
      have hmod_lt : d % W < W := Nat.mod_lt d hW1
      omega
    dsimp only [High]
    rw [Nat.card_Icc, hloH]
    omega
  have hcard_le : A.card ≤ A_int.card + W * (lo + N + 2) := by
    calc A.card ≤ (A_int ∪ (Low ∪ High)).card := Finset.card_le_card hsub
      _ ≤ A_int.card + (Low ∪ High).card := Finset.card_union_le _ _
      _ ≤ A_int.card + (Low.card + High.card) :=
          Nat.add_le_add_left (Finset.card_union_le _ _) _
      _ ≤ A_int.card + (W * (lo + N) + 2 * W) :=
          Nat.add_le_add_left (Nat.add_le_add hLow_card hHigh_card) _
      _ = A_int.card + W * (lo + N + 2) := by ring
  have hlog_pos : 0 < Real.log (d : ℝ) := zero_lt_one.trans (one_lt_log_of_three_le hd3)
  have hcut_div : ((W * (lo + N + 2) : ℕ) : ℝ) ≤ (α / 2) * (d : ℝ) / Real.log (d : ℝ) :=
    (le_div_iff₀ hlog_pos).mpr hcut
  have hα_lt : α * (d : ℝ) / Real.log (d : ℝ) < (A.card : ℝ) :=
    lt_of_le_of_lt (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right hα_le (Nat.cast_nonneg d)) hlog_pos.le) hcard
  have hcard_real : (A.card : ℝ) ≤ (A_int.card : ℝ) + ((W * (lo + N + 2) : ℕ) : ℝ) := by
    exact_mod_cast hcard_le
  have hsplit : α * (d : ℝ) / Real.log (d : ℝ) =
      (α / 2) * (d : ℝ) / Real.log (d : ℝ) + (α / 2) * (d : ℝ) / Real.log (d : ℝ) := by ring
  linarith

private lemma exists_coprime_residue_window_avg_ge {A : Finset ℕ} {α : ℝ}
    {d m W N R M_win lo H : ℕ} [NeZero N]
    (hA : ∀ p ∈ A, p ∈ Finset.Icc 1 d ∧ Nat.Prime p)
    (hα : 0 < α) (hm1 : 1 ≤ m) (hW2 : 2 ≤ W) (hR2 : 2 ≤ R) (hH1 : 1 ≤ H) (hlo1 : 1 ≤ lo)
    (hM1 : 1 ≤ M_win) (hMN : M_win ≤ N) (hWH_le_d : W * H ≤ d) (hd3 : 3 ≤ d)
    (hA_int : (α / 2) * (d : ℝ) / Real.log (d : ℝ) ≤
      ((A.filter fun p ↦ W * (lo + M_win) ≤ p ∧ p < W * (lo + H)).card : ℝ)) :
    ∃ b₀ : ℕ, 1 ≤ b₀ ∧ b₀ < W ∧ Nat.Coprime b₀ W ∧
      (α / 2) * ((M_win : ℝ) / (N : ℝ)) * (Dynamics.gyNormConst m)⁻¹ *
          (Real.log (R : ℝ) / Real.log (d : ℝ)) ≤
        (H : ℝ)⁻¹ * ∑ y₀ ∈ Finset.Ico lo (lo + H),
          Dynamics.zmodAvgGF (windowPrimeFn A m W N R M_win b₀ y₀) := by
  let A_int := A.filter fun p ↦ W * (lo + M_win) ≤ p ∧ p < W * (lo + H)
  let B_cop := (Finset.Ico 1 W).filter (fun b ↦ Nat.Coprime b W)
  let Win := Finset.Ico lo (lo + H)
  let Tgt := B_cop ×ˢ (Win ×ˢ (Finset.univ : Finset (ZMod N)))
  let Φ : ℕ × ℕ → ℕ × (ℕ × ZMod N) := fun pu ↦ (pu.1 % W, (pu.1 / W - pu.2, (pu.2 : ZMod N)))
  have hW_pos : 0 < W := by omega
  have hN_pos : 0 < N := NeZero.pos N
  have hc_pos : 0 < Dynamics.gyNormConst m := Dynamics.gyNormConst_pos hm1
  have hlogR_pos : 0 < Real.log (R : ℝ) := Real.log_pos (Nat.one_lt_cast.mpr (by omega))
  have hlogd_pos : 0 < Real.log (d : ℝ) := zero_lt_one.trans (one_lt_log_of_three_le hd3)
  have hΦ_maps : ∀ pu ∈ A_int ×ˢ Finset.range M_win, Φ pu ∈ Tgt := by
    intro pu hpu
    obtain ⟨hpA, huR⟩ := Finset.mem_product.mp hpu
    obtain ⟨hp_mem, hp_lo, hp_hi⟩ := Finset.mem_filter.mp hpA
    have hp_prime : Nat.Prime pu.1 := (hA _ hp_mem).2
    have hu_lt : pu.2 < M_win := Finset.mem_range.mp huR
    have hp_gt_W : W < pu.1 := by
      have hmul2 : W * 2 ≤ W * (lo + M_win) := Nat.mul_le_mul_left W (by omega)
      omega
    have hcop_pW : Nat.Coprime pu.1 W := hp_prime.coprime_iff_not_dvd.mpr fun hdvd ↦
      not_le_of_gt hp_gt_W (Nat.le_of_dvd hW_pos hdvd)
    have hcop_mod : Nat.Coprime (pu.1 % W) W := by
      rw [Nat.Coprime, ← Nat.gcd_rec W pu.1]
      exact hcop_pW.symm
    have hmod_pos : 1 ≤ pu.1 % W := by
      by_contra h0
      have hrem : pu.1 % W = 0 := by omega
      rw [hrem, Nat.coprime_zero_left] at hcop_mod
      omega
    have hq_lo : lo + M_win ≤ pu.1 / W :=
      (Nat.le_div_iff_mul_le hW_pos).mpr (by rw [mul_comm]; exact hp_lo)
    have hq_hi : pu.1 / W < lo + H :=
      (Nat.div_lt_iff_lt_mul hW_pos).mpr (by rw [mul_comm]; exact hp_hi)
    have hq_sub_lo : lo ≤ pu.1 / W - pu.2 := by omega
    have hq_sub_hi : pu.1 / W - pu.2 < lo + H := by omega
    exact Finset.mem_product.mpr ⟨Finset.mem_filter.mpr
      ⟨Finset.mem_Ico.mpr ⟨hmod_pos, Nat.mod_lt _ hW_pos⟩, hcop_mod⟩,
      Finset.mem_product.mpr ⟨Finset.mem_Ico.mpr ⟨hq_sub_lo, hq_sub_hi⟩, Finset.mem_univ _⟩⟩
  have hΦ_inj : Set.InjOn Φ ↑(A_int ×ˢ Finset.range M_win) := by
    intro pu₁ h₁ pu₂ h₂ heq
    obtain ⟨hp₁, hu₁⟩ := Finset.mem_product.mp h₁
    obtain ⟨hp₂, hu₂⟩ := Finset.mem_product.mp h₂
    have hu₁_lt : pu₁.2 < N := lt_of_lt_of_le (Finset.mem_range.mp hu₁) hMN
    have hu₂_lt : pu₂.2 < N := lt_of_lt_of_le (Finset.mem_range.mp hu₂) hMN
    have hmod : pu₁.1 % W = pu₂.1 % W := congrArg Prod.fst heq
    have hy₀_eq : pu₁.1 / W - pu₁.2 = pu₂.1 / W - pu₂.2 :=
      congrArg Prod.fst (congrArg Prod.snd heq)
    have hz_eq : (pu₁.2 : ZMod N) = (pu₂.2 : ZMod N) :=
      congrArg Prod.snd (congrArg Prod.snd heq)
    have hu_eq : pu₁.2 = pu₂.2 := by
      have hv := congrArg ZMod.val hz_eq
      rwa [ZMod.val_natCast_of_lt hu₁_lt, ZMod.val_natCast_of_lt hu₂_lt] at hv
    have hq₁_ge : pu₁.2 ≤ pu₁.1 / W := by
      have hlo₁ := (Finset.mem_filter.mp hp₁).2.1
      have hdiv₁ : lo + M_win ≤ pu₁.1 / W :=
        (Nat.le_div_iff_mul_le hW_pos).mpr (by rw [mul_comm]; exact hlo₁)
      have := Finset.mem_range.mp hu₁
      omega
    have hq₂_ge : pu₂.2 ≤ pu₂.1 / W := by
      have hlo₂ := (Finset.mem_filter.mp hp₂).2.1
      have hdiv₂ : lo + M_win ≤ pu₂.1 / W :=
        (Nat.le_div_iff_mul_le hW_pos).mpr (by rw [mul_comm]; exact hlo₂)
      have := Finset.mem_range.mp hu₂
      omega
    have hdiv_eq : pu₁.1 / W = pu₂.1 / W := by omega
    have hp_eq : pu₁.1 = pu₂.1 := by
      rw [← Nat.div_add_mod pu₁.1 W, ← Nat.div_add_mod pu₂.1 W, hdiv_eq, hmod]
    exact Prod.ext hp_eq hu_eq
  set v_unit : ℝ := (Dynamics.gyNormConst m)⁻¹ * (((W.totient : ℝ) / (W : ℝ)) * Real.log (R : ℝ))
  have hΦ_val : ∀ pu ∈ A_int ×ˢ Finset.range M_win,
      windowPrimeFn A m W N R M_win (Φ pu).1 (Φ pu).2.1 (Φ pu).2.2 = v_unit := by
    intro pu hpu
    obtain ⟨hpA, huR⟩ := Finset.mem_product.mp hpu
    obtain ⟨hp_mem, hp_lo, _⟩ := Finset.mem_filter.mp hpA
    have hu_ltM : pu.2 < M_win := Finset.mem_range.mp huR
    have hu_ltN : pu.2 < N := lt_of_lt_of_le hu_ltM hMN
    have hq_lo : lo + M_win ≤ pu.1 / W :=
      (Nat.le_div_iff_mul_le hW_pos).mpr (by rw [mul_comm]; exact hp_lo)
    have hval : ((pu.2 : ZMod N)).val = pu.2 := ZMod.val_natCast_of_lt hu_ltN
    have hsum_q : pu.1 / W - pu.2 + pu.2 = pu.1 / W := by omega
    have hrecon : W * (pu.1 / W - pu.2 + ((pu.2 : ZMod N)).val) + pu.1 % W = pu.1 := by
      rw [hval, hsum_q, Nat.div_add_mod]
    dsimp only [windowPrimeFn, Φ]
    rw [hrecon, hval]
    simp [hp_mem, hu_ltM, v_unit]
  have hfn_nn : ∀ q ∈ Tgt,
      0 ≤ windowPrimeFn A m W N R M_win q.1 q.2.1 q.2.2 := fun q _ ↦ by
    dsimp only [windowPrimeFn]; split_ifs
    · positivity
    · exact le_rfl
  have hsum_triple : (A_int.card : ℝ) * (M_win : ℝ) * v_unit ≤
      ∑ b₀ ∈ B_cop, ∑ y₀ ∈ Win, ∑ x : ZMod N, windowPrimeFn A m W N R M_win b₀ y₀ x := by
    have himg_sub : (A_int ×ˢ Finset.range M_win).image Φ ⊆ Tgt := by
      intro q hq; obtain ⟨pu, hpu, rfl⟩ := Finset.mem_image.mp hq; exact hΦ_maps pu hpu
    calc (A_int.card : ℝ) * (M_win : ℝ) * v_unit
        = ∑ pu ∈ A_int ×ˢ Finset.range M_win, v_unit := by
          rw [Finset.sum_const, Finset.card_product, Finset.card_range, nsmul_eq_mul,
            Nat.cast_mul]
      _ = ∑ pu ∈ A_int ×ˢ Finset.range M_win,
            windowPrimeFn A m W N R M_win (Φ pu).1 (Φ pu).2.1 (Φ pu).2.2 :=
          Finset.sum_congr rfl fun pu hpu ↦ (hΦ_val pu hpu).symm
      _ = ∑ q ∈ (A_int ×ˢ Finset.range M_win).image Φ,
            windowPrimeFn A m W N R M_win q.1 q.2.1 q.2.2 :=
          (Finset.sum_image (f := fun q : ℕ × (ℕ × ZMod N) ↦
            windowPrimeFn A m W N R M_win q.1 q.2.1 q.2.2)
            fun a ha b hb h ↦ hΦ_inj ha hb h).symm
      _ ≤ ∑ q ∈ Tgt, windowPrimeFn A m W N R M_win q.1 q.2.1 q.2.2 :=
          Finset.sum_le_sum_of_subset_of_nonneg himg_sub fun q hq _ ↦ hfn_nn q hq
      _ = ∑ b₀ ∈ B_cop, ∑ y₀ ∈ Win, ∑ x : ZMod N, windowPrimeFn A m W N R M_win b₀ y₀ x := by
          rw [Finset.sum_product]
          refine Finset.sum_congr rfl fun b₀ _ ↦ ?_
          rw [Finset.sum_product]
  have hB_card : B_cop.card = W.totient := coprime_residues_card_npp hW2
  have htot_pos : 0 < W.totient := Nat.totient_pos.mpr hW_pos
  have hB_ne : B_cop.Nonempty := Finset.card_pos.mp (hB_card.symm ▸ htot_pos)
  set target_avg : ℝ := (α / 2) * ((M_win : ℝ) / (N : ℝ)) * (Dynamics.gyNormConst m)⁻¹ *
    (Real.log (R : ℝ) / Real.log (d : ℝ))
  have hB_sum_ge : (B_cop.card : ℝ) * target_avg ≤
      ∑ b₀ ∈ B_cop, ((H : ℝ)⁻¹ * ∑ y₀ ∈ Win,
        Dynamics.zmodAvgGF (windowPrimeFn A m W N R M_win b₀ y₀)) := by
    have hWH_pos : (0 : ℝ) < (W : ℝ) * (H : ℝ) := by positivity
    have hN_real_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN_pos
    have hH_real_pos : (0 : ℝ) < (H : ℝ) := Nat.cast_pos.mpr hH1
    have hWH_real_le : (W : ℝ) * (H : ℝ) ≤ (d : ℝ) := by exact_mod_cast hWH_le_d
    have hAd : (α / 2) * ((W : ℝ) * (H : ℝ)) / Real.log (d : ℝ) ≤ (A_int.card : ℝ) := by
      calc (α / 2) * ((W : ℝ) * (H : ℝ)) / Real.log (d : ℝ)
          ≤ (α / 2) * (d : ℝ) / Real.log (d : ℝ) :=
            div_le_div_of_nonneg_right
              (mul_le_mul_of_nonneg_left hWH_real_le (by positivity)) hlogd_pos.le
        _ ≤ (A_int.card : ℝ) := hA_int
    have hrhs_eq : ∑ b₀ ∈ B_cop, ((H : ℝ)⁻¹ * ∑ y₀ ∈ Win,
          Dynamics.zmodAvgGF (windowPrimeFn A m W N R M_win b₀ y₀)) =
        ((H : ℝ) * (N : ℝ))⁻¹ *
          ∑ b₀ ∈ B_cop, ∑ y₀ ∈ Win, ∑ x : ZMod N, windowPrimeFn A m W N R M_win b₀ y₀ x := by
      simp_rw [Dynamics.zmodAvgGF_def, div_eq_mul_inv _ (N : ℝ), ← Finset.sum_mul]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun b₀ _ ↦ ?_
      ring
    rw [hrhs_eq, hB_card]
    calc (W.totient : ℝ) * target_avg
        = ((H : ℝ) * (N : ℝ))⁻¹ *
            (((α / 2) * ((W : ℝ) * (H : ℝ)) / Real.log (d : ℝ)) * (M_win : ℝ) * v_unit) := by
          dsimp only [target_avg, v_unit]
          field_simp [hH_real_pos.ne', hN_real_pos.ne', (Nat.cast_ne_zero.mpr hW_pos.ne'),
            hlogd_pos.ne', hc_pos.ne']
      _ ≤ ((H : ℝ) * (N : ℝ))⁻¹ * ((A_int.card : ℝ) * (M_win : ℝ) * v_unit) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right hAd (Nat.cast_nonneg M_win))
              (by dsimp [v_unit]; positivity))
            (by positivity)
      _ ≤ ((H : ℝ) * (N : ℝ))⁻¹ *
            ∑ b₀ ∈ B_cop, ∑ y₀ ∈ Win, ∑ x : ZMod N, windowPrimeFn A m W N R M_win b₀ y₀ x :=
          mul_le_mul_of_nonneg_left hsum_triple (by positivity)
  by_contra hno
  push Not at hno
  have hall_lt : ∀ b₀ ∈ B_cop,
      (H : ℝ)⁻¹ * (∑ y₀ ∈ Win, Dynamics.zmodAvgGF (windowPrimeFn A m W N R M_win b₀ y₀)) <
        target_avg := fun b₀ hb₀ ↦ by
    obtain ⟨hbI, hcop⟩ := Finset.mem_filter.mp hb₀
    obtain ⟨hb1, hbW⟩ := Finset.mem_Ico.mp hbI
    exact hno b₀ hb1 hbW hcop
  have hsum_lt := Finset.sum_lt_sum_of_nonempty hB_ne hall_lt
  rw [Finset.sum_const, nsmul_eq_mul] at hsum_lt
  linarith

private lemma windowPrimeFn_diag_lt {A : Finset ℕ} {c_sz : ℝ}
    {k d m W N R M_win b₀ y₀ : ℕ} [NeZero N]
    (hm1 : 1 ≤ m) (hW1 : 1 ≤ W) (hR2 : 2 ≤ R) (hRd : R ≤ d) (hd3 : 3 ≤ d)
    (hc_sz : 0 < c_sz)
    (hN_large : (2 / c_sz) * ((Dynamics.gyNormConst m)⁻¹ * Real.log (d : ℝ)) ^ k < (N : ℝ)) :
    (∑ a : ZMod N, (windowPrimeFn A m W N R M_win b₀ y₀ a) ^ k) / ((N : ℝ) ^ 2) <
      c_sz / 2 := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (NeZero.pos N)
  have hlogd_pos : 0 < Real.log (d : ℝ) := zero_lt_one.trans (one_lt_log_of_three_le hd3)
  have hc_pos : 0 < Dynamics.gyNormConst m := Dynamics.gyNormConst_pos hm1
  set B : ℝ := (Dynamics.gyNormConst m)⁻¹ * Real.log (d : ℝ)
  have hB_pos : 0 < B := by dsimp only [B]; positivity
  have htot_le1 : (W.totient : ℝ) / (W : ℝ) ≤ 1 :=
    (div_le_one (Nat.cast_pos.mpr hW1)).mpr (by exact_mod_cast Nat.totient_le W)
  have hlogR_le : Real.log (R : ℝ) ≤ Real.log (d : ℝ) :=
    Real.log_le_log (Nat.cast_pos.mpr (by omega)) (Nat.cast_le.mpr hRd)
  have hlogR_nn : 0 ≤ Real.log (R : ℝ) :=
    Real.log_nonneg (Nat.one_le_cast.mpr (by omega))
  have hpt : ∀ a : ZMod N,
      0 ≤ windowPrimeFn A m W N R M_win b₀ y₀ a ∧
        windowPrimeFn A m W N R M_win b₀ y₀ a ≤ B := fun a ↦ by
    dsimp only [windowPrimeFn]
    split_ifs
    · refine ⟨by positivity, ?_⟩
      calc (Dynamics.gyNormConst m)⁻¹ * (((W.totient : ℝ) / (W : ℝ)) * Real.log (R : ℝ))
          ≤ (Dynamics.gyNormConst m)⁻¹ * (1 * Real.log (d : ℝ)) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul htot_le1 hlogR_le hlogR_nn zero_le_one) (by positivity)
        _ = B := by dsimp only [B]; ring
    · exact ⟨le_rfl, hB_pos.le⟩
  have hsum_le : ∑ a : ZMod N, (windowPrimeFn A m W N R M_win b₀ y₀ a) ^ k ≤
      (N : ℝ) * B ^ k := by
    calc ∑ a : ZMod N, (windowPrimeFn A m W N R M_win b₀ y₀ a) ^ k
        ≤ ∑ _a : ZMod N, B ^ k :=
          Finset.sum_le_sum fun a _ ↦ pow_le_pow_left₀ (hpt a).1 (hpt a).2 k
      _ = (N : ℝ) * B ^ k := by simp [Finset.sum_const, ZMod.card]
  calc (∑ a : ZMod N, (windowPrimeFn A m W N R M_win b₀ y₀ a) ^ k) / ((N : ℝ) ^ 2)
      ≤ ((N : ℝ) * B ^ k) / ((N : ℝ) ^ 2) :=
        div_le_div_of_nonneg_right hsum_le (by positivity)
    _ = B ^ k / (N : ℝ) := by field_simp [hN_pos.ne']
    _ < c_sz / 2 := by
        rw [div_lt_iff₀ hN_pos]
        have hmul := mul_lt_mul_of_pos_left hN_large (half_pos hc_sz)
        have hEq : (c_sz / 2) * ((2 / c_sz) * B ^ k) = B ^ k := by field_simp [hc_sz.ne']
        linarith

end BaseCasesAndHelpers

/-! ### Section 3: Quantitative Narrow-Step Prime Arithmetic Progression Theorem -/

section NarrowPrimeProgressionTheorem

/-- **Tao–Ziegler–Shao quantitative narrow-step Green–Tao theorem**: for every length
$L \in \mathbb{N}$ and density parameter $\delta > 0$, there exist $C > 0$ and $d_0 \ge 2$ such
that for every integer $d \ge d_0$ and every finite set $A$ of primes in $\{1, \dots, d\}$
satisfying $|A| > \delta d / \log d$, $A$ contains an $L$-term arithmetic progression with
positive common difference strictly less than $C (\log d)^C$ (Tao and Ziegler,
*Analytic Number Theory*, Springer, 2015, pp. 357–379; Shao,
*Int. Math. Res. Not. IMRN* (2017), no. 2, 391–428). -/
theorem tao_ziegler_shao_narrow_prime_ap (L : ℕ) (δ : ℝ) (hδ : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∃ d₀ : ℕ, 2 ≤ d₀ ∧
      ∀ d : ℕ, d₀ ≤ d → ∀ A : Finset ℕ,
        (∀ p ∈ A, p ∈ Finset.Icc 1 d ∧ Nat.Prime p) →
        δ * (d : ℝ) / Real.log (d : ℝ) < (A.card : ℝ) →
        ∃ a s : ℕ, IsNarrowArithProg A L (C * (Real.log (d : ℝ)) ^ C) a s := by
  rcases L with _ | _ | _ | L₀
  · -- Case `L = 0`: vacuous progression of step `1 < 2 * (log d)^2`.
    refine ⟨2, by norm_num, 3, by norm_num, fun d hd A _ _ ↦ ⟨0, 1, zero_lt_one, ?_, ?_⟩⟩
    · have hlog1 : 1 < Real.log (d : ℝ) := one_lt_log_of_three_le hd
      have hpow : (1 : ℝ) ≤ (Real.log (d : ℝ)) ^ (2 : ℝ) :=
        Real.one_le_rpow hlog1.le (by norm_num)
      push_cast
      linarith
    · intro j hj; omega
  · exact tao_ziegler_shao_narrow_prime_ap_one δ hδ
  · exact tao_ziegler_shao_narrow_prime_ap_two δ hδ
  · -- Case `k := L₀ + 3 ≥ 3`: short-window W-trick Goldston–Yıldırım transference.
    set k : ℕ := L₀ + 3
    have hk : 3 ≤ k := by omega
    set α : ℝ := min δ (1 / 2)
    have hα_pos : 0 < α := lt_min hδ (by norm_num)
    have hα_le_δ : α ≤ δ := min_le_left _ _
    obtain ⟨T, hT_eq⟩ : ∃ T : ℕ, T = k * 2 ^ (k - 1) := ⟨_, rfl⟩
    have hT1 : 1 ≤ T := by rw [hT_eq]; exact Nat.mul_pos (by omega) (Nat.pow_pos (by omega))
    obtain ⟨m, hm_eq⟩ : ∃ m : ℕ, m = 16 * (2 * T) + 4 := ⟨_, rfl⟩
    have hm1 : 1 ≤ m := by omega
    obtain ⟨E_win, hEwin_eq⟩ : ∃ E_win : ℕ, E_win = 2 * T + 4 ^ (2 * T) + 1 := ⟨_, rfl⟩
    have hEwin1 : 1 ≤ E_win := by
      have : 0 < 4 ^ (2 * T) := Nat.pow_pos (by omega)
      omega
    obtain ⟨E, hE_eq⟩ : ∃ E : ℕ, E = 2 * (4 * (2 * T) + 1) := ⟨_, rfl⟩
    have hE2 : 2 ≤ E := by omega
    have hE_pos : 0 < E := by omega
    set κ : ℝ := 1 / (E : ℝ)
    have hκ_pos : 0 < κ := by dsimp only [κ]; positivity
    set γ_norm : ℝ := Dynamics.gyNormConst m
    have hγ_pos : 0 < γ_norm := Dynamics.gyNormConst_pos hm1
    obtain ⟨δ_trans, hδt_eq⟩ : ∃ δ_trans : ℝ,
      δ_trans = α * κ / (16 * (k : ℝ) * γ_norm) := ⟨_, rfl⟩
    have hδ_trans_pos : 0 < δ_trans := by rw [hδt_eq]; positivity
    -- Dense Szemerédi + relative transference + short-window Goldston–Yıldırım extraction.
    obtain ⟨c_sz, N₀_sz, hc_sz, hdense⟩ :=
      Dynamics.dense_zmodAPCount_pos k hk (half_pos hδ_trans_pos)
    obtain ⟨η, hη, htrans⟩ :=
      Dynamics.exists_nat_arithProg_of_genLinearForms k hk hδ_trans_pos hc_sz N₀_sz hdense
    obtain ⟨w₀, hw₀⟩ :=
      Dynamics.exists_good_shortWindow_gyMajorant (2 * k) T k hT1 (by omega) hη hδ_trans_pos
    rw [← hm_eq, ← hEwin_eq] at hw₀
    let w : ℕ := max w₀ 2
    let W : ℕ := primorial w
    have hW_pos : 0 < W := primorial_pos w
    have hW2 : 2 ≤ W := by
      have h2dvd : 2 ∣ W := (Nat.prime_two.dvd_primorial_iff).mpr (le_max_right w₀ 2)
      exact Nat.le_of_dvd hW_pos h2dvd
    have hW_dvd : ∀ p, p.Prime → p ≤ w → p ∣ W := fun p hp hpw ↦
      (hp.dvd_primorial_iff).mpr hpw
    obtain ⟨R₀, hR₀⟩ := hw₀ w (le_max_left w₀ 2) (by omega) hW_dvd
    -- Fix exponents and constants `C`, `d₀` depending only on `(L, δ)`.
    obtain ⟨E_N, hEN_eq⟩ : ∃ E_N : ℕ, E_N = max E_win k := ⟨_, rfl⟩
    have hEN1 : 1 ≤ E_N := le_trans (by omega) (hEN_eq ▸ le_max_right E_win k)
    obtain ⟨C_poly, hCp_eq⟩ : ∃ C_poly : ℝ,
      C_poly = max 1 ((2 / c_sz) * γ_norm⁻¹ ^ k + 1) := ⟨_, rfl⟩
    have hCp_ge1 : 1 ≤ C_poly := by rw [hCp_eq]; exact le_max_left _ _
    have hCp_pos : 0 < C_poly := lt_of_lt_of_le zero_lt_one hCp_ge1
    have hCp_gt : (2 / c_sz) * γ_norm⁻¹ ^ k < C_poly := by
      rw [hCp_eq]; exact lt_of_lt_of_le (by linarith) (le_max_right _ _)
    obtain ⟨N_fixed, hNf_eq⟩ : ∃ N_fixed : ℕ,
      N_fixed = max N₀_sz (max (2 * k ^ 2 + 1) ((k - 1).factorial + 1)) := ⟨_, rfl⟩
    have hNf_pos : 1 ≤ N_fixed := by
      have hfac_pos : 0 < (k - 1).factorial := Nat.factorial_pos _
      have hfac_le : (k - 1).factorial + 1 ≤ N_fixed := by
        rw [hNf_eq]; exact le_trans (le_max_right _ _) (le_max_right _ _)
      omega
    obtain ⟨K_Nb, hKNb_eq⟩ : ∃ K_Nb : ℝ,
      K_Nb = (N_fixed : ℝ) + C_poly * (2 * (E_N : ℝ)) ^ E_N + 1 := ⟨_, rfl⟩
    have hKNb_pos : 0 < K_Nb := by rw [hKNb_eq]; positivity
    obtain ⟨C, hC_eq⟩ : ∃ C : ℝ,
      C = max (E_N : ℝ) (2 * (W : ℝ) * ((N_fixed : ℝ) + C_poly + 1) + 1) := ⟨_, rfl⟩
    have hC_pos : 0 < C := by
      rw [hC_eq]
      exact lt_of_lt_of_le (Nat.cast_pos.mpr hEN1) (le_max_left _ _)
    let d_R : ℕ := (max 3 (R₀ + 1)) ^ (2 * E)
    let d_H : ℕ := Nat.ceil (((W : ℝ) * (2 * K_Nb + 5)) ^ 2) + 3
    let d_cut : ℕ := Nat.ceil ((4 * (W : ℝ) * (2 * K_Nb + 5) / (α / 2)) ^ 4) + 3
    let d₀ : ℕ := max d_R (max d_H d_cut)
    have hd₀2 : 2 ≤ d₀ := by
      have : 3 ≤ d_H := by dsimp only [d_H]; omega
      exact le_trans (by omega) (le_trans (le_max_left _ _) (le_max_right _ _))
    refine ⟨C, hC_pos, d₀, hd₀2, fun d hd A hA hcard ↦ ?_⟩
    have hd_R : d_R ≤ d := le_trans (le_max_left _ _) hd
    have hd_H : d_H ≤ d := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hd
    have hd_cut : d_cut ≤ d := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hd
    have hd3 : 3 ≤ d := by dsimp only [d_H] at hd_H; omega
    have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
    have hlogd_gt1 : 1 < Real.log (d : ℝ) := one_lt_log_of_three_le hd3
    have hlogd_pos : 0 < Real.log (d : ℝ) := zero_lt_one.trans hlogd_gt1
    -- Construct `R := ⌊d ^ κ⌋` and prove `R₀ ≤ R`, `2 ≤ R ≤ d`, and `R^(8T+1) ≤ d^(1/2)`.
    let R : ℕ := Nat.floor ((d : ℝ) ^ κ)
    have hd_κ2_ge : (max 3 (R₀ + 1) : ℝ) ≤ (d : ℝ) ^ (κ / 2) := by
      have hpow : ((max 3 (R₀ + 1) : ℝ) ^ (2 * E)) ≤ (d : ℝ) := by exact_mod_cast hd_R
      have h1 := Real.rpow_le_rpow (by positivity) hpow (half_pos hκ_pos).le
      have h2 : (((max 3 (R₀ + 1) : ℝ) ^ (2 * E)) ^ (κ / 2)) = (max 3 (R₀ + 1) : ℝ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
        have hE0 : (E : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hE_pos.ne'
        dsimp only [κ]; push_cast; field_simp [hE0]; rw [Real.rpow_one]
      linarith only [h1, h2]
    have hd_κ2_ge3 : (3 : ℝ) ≤ (d : ℝ) ^ (κ / 2) :=
      le_trans (by exact_mod_cast le_max_left 3 (R₀ + 1)) hd_κ2_ge
    have hR_ge_κ2 : (d : ℝ) ^ (κ / 2) ≤ (R : ℝ) := by
      have hsq : (d : ℝ) ^ κ = (d : ℝ) ^ (κ / 2) * (d : ℝ) ^ (κ / 2) := by
        rw [← Real.rpow_add hd_pos]; ring_nf
      have hlt_fl : (d : ℝ) ^ κ - 1 < (R : ℝ) := by
        have h := Nat.lt_floor_add_one ((d : ℝ) ^ κ)
        dsimp only [R]; linarith
      nlinarith only [hsq, hd_κ2_ge3, hlt_fl]
    have hR2 : 2 ≤ R := by
      have : (3 : ℝ) ≤ (R : ℝ) := hd_κ2_ge3.trans hR_ge_κ2
      have h3R : 3 ≤ R := by exact_mod_cast this
      omega
    have hR₀_le : R₀ ≤ R := by
      have h1 : ((R₀ + 1 : ℕ) : ℝ) ≤ (R : ℝ) :=
        (le_trans (by exact_mod_cast le_max_right 3 (R₀ + 1)) hd_κ2_ge).trans hR_ge_κ2
      have h2 : R₀ + 1 ≤ R := by exact_mod_cast h1
      omega
    have hR_le_rpow : (R : ℝ) ≤ (d : ℝ) ^ κ := Nat.floor_le (by positivity)
    have hRd : R ≤ d := by
      have hκ_le1 : κ ≤ 1 := by
        dsimp only [κ]
        exact (div_le_one (by positivity)).mpr (Nat.one_le_cast.mpr (by omega))
      have h1 : (R : ℝ) ≤ (d : ℝ) :=
        hR_le_rpow.trans ((Real.rpow_le_rpow_of_exponent_le
          (Nat.one_le_cast.mpr (by omega)) hκ_le1).trans_eq (Real.rpow_one _))
      exact_mod_cast h1
    have hlogR_ge : (κ / 2) * Real.log (d : ℝ) ≤ Real.log (R : ℝ) := by
      have h1 := Real.log_le_log (Real.rpow_pos_of_pos hd_pos _) hR_ge_κ2
      rwa [Real.log_rpow hd_pos] at h1
    have hR_pow_half : ((R ^ (4 * (2 * T) + 1) : ℕ) : ℝ) ≤ (d : ℝ) ^ (1 / 2 : ℝ) := by
      rw [Nat.cast_pow]
      calc (R : ℝ) ^ (4 * (2 * T) + 1)
          ≤ ((d : ℝ) ^ κ) ^ (4 * (2 * T) + 1) := pow_le_pow_left₀ (Nat.cast_nonneg R) hR_le_rpow _
        _ = (d : ℝ) ^ (1 / 2 : ℝ) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul hd_pos.le]
            congr 1
            dsimp only [κ]
            rw [hE_eq]
            push_cast
            have hnz : (4 * (2 * (T : ℝ)) + 1) ≠ 0 := by positivity
            field_simp [hnz]
    have hR_le_half : (R : ℝ) ≤ (d : ℝ) ^ (1 / 2 : ℝ) := by
      have h1 : R ≤ R ^ (4 * (2 * T) + 1) := Nat.le_self_pow (by omega) R
      exact (Nat.cast_le.mpr h1).trans hR_pow_half
    -- Construct prime cyclic window length `N` via Bertrand's postulate.
    let N_base : ℕ := max N_fixed (Nat.ceil (C_poly * (Real.log (d : ℝ)) ^ E_N))
    have hNb_pos : N_base ≠ 0 := by
      have : N_fixed ≤ N_base := le_max_left _ _
      omega
    obtain ⟨N, hpN, hNb_lt_N, hN_le_2Nb⟩ := Nat.exists_prime_lt_and_le_two_mul N_base hNb_pos
    have : NeZero N := ⟨hpN.ne_zero⟩
    have hNf_lt_N : N_fixed < N := lt_of_le_of_lt (le_max_left _ _) hNb_lt_N
    have hN₀_le : N₀_sz ≤ N := le_trans (by rw [hNf_eq]; exact le_max_left _ _) hNf_lt_N.le
    have h2k2_lt_N : 2 * k ^ 2 < N := by
      have : 2 * k ^ 2 + 1 ≤ N_fixed := by
        rw [hNf_eq]; exact le_trans (le_max_left _ _) (le_max_right _ _)
      omega
    have hfac_lt_N : (k - 1).factorial < N := by
      have : (k - 1).factorial + 1 ≤ N_fixed := by
        rw [hNf_eq]; exact le_trans (le_max_right _ _) (le_max_right _ _)
      omega
    have hN_cop_fac : Nat.Coprime N (k - 1).factorial :=
      hpN.coprime_iff_not_dvd.mpr fun hdvd ↦
        not_le_of_gt hfac_lt_N (Nat.le_of_dvd (Nat.factorial_pos _) hdvd)
    have hCp_log_lt_N : C_poly * (Real.log (d : ℝ)) ^ E_N < (N : ℝ) := by
      have h1 : C_poly * (Real.log (d : ℝ)) ^ E_N ≤
          (Nat.ceil (C_poly * (Real.log (d : ℝ)) ^ E_N) : ℝ) := Nat.le_ceil _
      have h2 : (Nat.ceil (C_poly * (Real.log (d : ℝ)) ^ E_N) : ℝ) < (N : ℝ) := by
        exact_mod_cast lt_of_le_of_lt (le_max_right _ _) hNb_lt_N
      exact lt_of_le_of_lt h1 h2
    have hNR_win : (Real.log (R : ℝ)) ^ E_win ≤ (N : ℝ) := by
      have hlogR_le : Real.log (R : ℝ) ≤ Real.log (d : ℝ) :=
        Real.log_le_log (Nat.cast_pos.mpr (by omega)) (Nat.cast_le.mpr hRd)
      have hlogR_nn : 0 ≤ Real.log (R : ℝ) :=
        Real.log_nonneg (Nat.one_le_cast.mpr (by omega))
      have hEwin_le : E_win ≤ E_N := by rw [hEN_eq]; exact le_max_left _ _
      calc (Real.log (R : ℝ)) ^ E_win
          ≤ (Real.log (d : ℝ)) ^ E_win := pow_le_pow_left₀ hlogR_nn hlogR_le E_win
        _ ≤ 1 * (Real.log (d : ℝ)) ^ E_N := by
            rw [one_mul]; exact pow_le_pow_right₀ hlogd_gt1.le hEwin_le
        _ ≤ C_poly * (Real.log (d : ℝ)) ^ E_N :=
            mul_le_mul_of_nonneg_right hCp_ge1 (by positivity)
        _ ≤ (N : ℝ) := hCp_log_lt_N.le
    have hdiag_N : (2 / c_sz) * (γ_norm⁻¹ * Real.log (d : ℝ)) ^ k < (N : ℝ) := by
      have hk_le_EN : k ≤ E_N := by rw [hEN_eq]; exact le_max_right _ _
      rw [mul_pow, ← mul_assoc]
      calc (2 / c_sz) * γ_norm⁻¹ ^ k * (Real.log (d : ℝ)) ^ k
          ≤ (2 / c_sz) * γ_norm⁻¹ ^ k * (Real.log (d : ℝ)) ^ E_N :=
            mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hlogd_gt1.le hk_le_EN) (by positivity)
        _ < C_poly * (Real.log (d : ℝ)) ^ E_N :=
            mul_lt_mul_of_pos_right hCp_gt (pow_pos hlogd_pos E_N)
        _ < (N : ℝ) := hCp_log_lt_N
    -- Bound `N` by `2 * K_Nb * d^(1/2)` and define `lo := R + 1`, `H := d / W - lo`, `M_win`.
    have hd_half_ge1 : (1 : ℝ) ≤ (d : ℝ) ^ (1 / 2 : ℝ) :=
      Real.one_le_rpow (Nat.one_le_cast.mpr (by omega)) (by norm_num)
    have hNb_half : (N_base : ℝ) ≤ K_Nb * (d : ℝ) ^ (1 / 2 : ℝ) := by
      have hlog_half := log_pow_le_rpow_half (by omega : 1 ≤ d) hEN1
      rw [Nat.cast_max]
      refine max_le ?_ ?_
      · calc (N_fixed : ℝ) ≤ (N_fixed : ℝ) * (d : ℝ) ^ (1 / 2 : ℝ) :=
              le_mul_of_one_le_right (Nat.cast_nonneg _) hd_half_ge1
          _ ≤ K_Nb * (d : ℝ) ^ (1 / 2 : ℝ) := by
              refine mul_le_mul_of_nonneg_right ?_ (by positivity)
              rw [hKNb_eq]
              have : 0 ≤ C_poly * (2 * (E_N : ℝ)) ^ E_N + 1 := by positivity
              linarith
      · have hceil_lt : (Nat.ceil (C_poly * (Real.log (d : ℝ)) ^ E_N) : ℝ) ≤
            C_poly * (Real.log (d : ℝ)) ^ E_N + 1 :=
          (Nat.ceil_lt_add_one (by positivity)).le
        have hCp_mul : C_poly * (Real.log (d : ℝ)) ^ E_N ≤
            C_poly * ((2 * (E_N : ℝ)) ^ E_N * (d : ℝ) ^ (1 / 2 : ℝ)) :=
          mul_le_mul_of_nonneg_left hlog_half hCp_pos.le
        have hNf_nn : (0 : ℝ) ≤ (N_fixed : ℝ) := Nat.cast_nonneg _
        rw [hKNb_eq]
        nlinarith only [hceil_lt, hCp_mul, hNf_nn, hd_half_ge1]
    have hN_half : (N : ℝ) ≤ 2 * K_Nb * (d : ℝ) ^ (1 / 2 : ℝ) := by
      have h1 : (N : ℝ) ≤ 2 * (N_base : ℝ) := by exact_mod_cast hN_le_2Nb
      calc (N : ℝ) ≤ 2 * (N_base : ℝ) := h1
        _ ≤ 2 * (K_Nb * (d : ℝ) ^ (1 / 2 : ℝ)) := mul_le_mul_of_nonneg_left hNb_half zero_le_two
        _ = 2 * K_Nb * (d : ℝ) ^ (1 / 2 : ℝ) := by ring
    let lo : ℕ := R + 1
    let H : ℕ := d / W - lo
    let M_win : ℕ := N / k
    have hkM_le_N : k * M_win ≤ N := Nat.mul_div_le N k
    have hM_le_N : M_win ≤ N := le_trans (Nat.le_mul_of_pos_left M_win (by omega)) hkM_le_N
    have hk_le_N : k ≤ N := by
      have hk1 : k ≤ k * k := Nat.le_mul_self k
      have hk2 : k * k = k ^ 2 := (sq k).symm
      omega
    have hM1 : 1 ≤ M_win := Nat.div_pos hk_le_N (by omega)
    have hN_le_2kM : N ≤ 2 * k * M_win := by
      have hdiv := Nat.div_add_mod N k
      have hmod : N % k < k := Nat.mod_lt N (by omega)
      dsimp only [M_win]
      nlinarith
    have hW_sum_half :
        ((W * (lo + max N (R ^ (4 * (2 * T) + 1)) + 2) : ℕ) : ℝ) ≤
          (W : ℝ) * (2 * K_Nb + 5) * (d : ℝ) ^ (1 / 2 : ℝ) := by
      have hmax_le : max (N : ℝ) ((R : ℝ) ^ (4 * (2 * T) + 1)) ≤
          (2 * K_Nb + 1) * (d : ℝ) ^ (1 / 2 : ℝ) := by
        refine max_le ?_ ?_
        · nlinarith only [hN_half, hd_half_ge1]
        · have hRp : (R : ℝ) ^ (4 * (2 * T) + 1) ≤ (d : ℝ) ^ (1 / 2 : ℝ) := by
            simpa only [Nat.cast_pow] using hR_pow_half
          nlinarith only [hRp, hKNb_pos, hd_half_ge1]
      have hlo_le : (lo : ℝ) ≤ 2 * (d : ℝ) ^ (1 / 2 : ℝ) := by
        dsimp only [lo]; push_cast; linarith only [hR_le_half, hd_half_ge1]
      push_cast
      have hW_nn : (0 : ℝ) ≤ (W : ℝ) := Nat.cast_nonneg W
      nlinarith only [hmax_le, hlo_le, hd_half_ge1, hW_nn]
    have hW_sum_le_d : W * (lo + max N (R ^ (4 * (2 * T) + 1)) + 2) ≤ d := by
      have hsq_d : ((W : ℝ) * (2 * K_Nb + 5)) ^ 2 ≤ (d : ℝ) := by
        have h1 : Nat.ceil (((W : ℝ) * (2 * K_Nb + 5)) ^ 2) ≤ d := by
          dsimp only [d_H] at hd_H; omega
        exact (Nat.le_ceil _).trans (by exact_mod_cast h1)
      have hrt : (W : ℝ) * (2 * K_Nb + 5) ≤ (d : ℝ) ^ (1 / 2 : ℝ) := by
        have hpow := Real.rpow_le_rpow (by positivity) hsq_d (by norm_num : (0 : ℝ) ≤ 1 / 2)
        have hlhs : (((W : ℝ) * (2 * K_Nb + 5)) ^ 2) ^ (1 / 2 : ℝ) =
            (W : ℝ) * (2 * K_Nb + 5) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
            show ((2 : ℕ) : ℝ) * (1 / 2 : ℝ) = 1 by norm_num, Real.rpow_one]
        linarith only [hpow, hlhs]
      have hd_split : (d : ℝ) ^ (1 / 2 : ℝ) * (d : ℝ) ^ (1 / 2 : ℝ) = (d : ℝ) := by
        rw [← Real.rpow_add hd_pos, show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num, Real.rpow_one]
      have hreal : ((W * (lo + max N (R ^ (4 * (2 * T) + 1)) + 2) : ℕ) : ℝ) ≤ (d : ℝ) := by
        calc ((W * (lo + max N (R ^ (4 * (2 * T) + 1)) + 2) : ℕ) : ℝ)
            ≤ ((W : ℝ) * (2 * K_Nb + 5)) * (d : ℝ) ^ (1 / 2 : ℝ) := hW_sum_half
          _ ≤ (d : ℝ) ^ (1 / 2 : ℝ) * (d : ℝ) ^ (1 / 2 : ℝ) :=
              mul_le_mul_of_nonneg_right hrt (by positivity)
          _ = (d : ℝ) := hd_split
      exact_mod_cast hreal
    have hdiv_ge : lo + max N (R ^ (4 * (2 * T) + 1)) + 2 ≤ d / W :=
      (Nat.le_div_iff_mul_le hW_pos).mpr (by rw [mul_comm]; exact hW_sum_le_d)
    have hloH : lo + H = d / W := by
      have : lo ≤ d / W := le_trans (by omega) hdiv_ge
      dsimp only [H]; omega
    have hNH : N ≤ H := by
      have : lo + N ≤ d / W := le_trans (by have := le_max_left N (R ^ (4 * (2 * T) + 1)); omega)
        hdiv_ge
      dsimp only [H]; omega
    have hRH : R ^ (4 * (2 * T) + 1) ≤ H := by
      have : lo + R ^ (4 * (2 * T) + 1) ≤ d / W :=
        le_trans (by have := le_max_right N (R ^ (4 * (2 * T) + 1)); omega) hdiv_ge
      dsimp only [H]; omega
    have hH1 : 1 ≤ H := le_trans (by omega : 1 ≤ N) hNH
    have hWH_le_d : W * H ≤ d :=
      le_trans (Nat.mul_le_mul_left W (by omega : H ≤ lo + H))
        (by rw [hloH]; exact Nat.mul_div_le d W)
    -- Bound boundary prime loss and extract a coprime residue `b₀` + good window origin `y₀`.
    have hcut_prod : ((W * (lo + N + 2) : ℕ) : ℝ) * Real.log (d : ℝ) ≤ (α / 2) * (d : ℝ) := by
      have h1 : W * (lo + N + 2) ≤ W * (lo + max N (R ^ (4 * (2 * T) + 1)) + 2) :=
        Nat.mul_le_mul_left W (by have := le_max_left N (R ^ (4 * (2 * T) + 1)); omega)
      have h2 : ((W * (lo + N + 2) : ℕ) : ℝ) ≤
          (W : ℝ) * (2 * K_Nb + 5) * (d : ℝ) ^ (1 / 2 : ℝ) :=
        (Nat.cast_le.mpr h1).trans hW_sum_half
      have hlog_d4 : Real.log (d : ℝ) ≤ 4 * (d : ℝ) ^ (1 / 4 : ℝ) := by
        have h := Real.log_le_rpow_div (Nat.cast_nonneg d) (by norm_num : (0 : ℝ) < 1 / 4)
        linarith
      let K_c : ℝ := 4 * (W : ℝ) * (2 * K_Nb + 5) / (α / 2)
      have hKc_pos : 0 < K_c := by dsimp only [K_c]; positivity
      have hKc_le : K_c ≤ (d : ℝ) ^ (1 / 4 : ℝ) := by
        have h4 : K_c ^ 4 ≤ (d : ℝ) := by
          have hc : Nat.ceil (K_c ^ 4) ≤ d := by dsimp only [d_cut, K_c] at hd_cut ⊢; omega
          exact (Nat.le_ceil _).trans (by exact_mod_cast hc)
        have hp := Real.rpow_le_rpow (by positivity) h4 (by norm_num : (0 : ℝ) ≤ 1 / 4)
        have hl : (K_c ^ 4) ^ (1 / 4 : ℝ) = K_c := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hKc_pos.le,
            show ((4 : ℕ) : ℝ) * (1 / 4 : ℝ) = 1 by norm_num, Real.rpow_one]
        linarith only [hp, hl]
      have hd_split4 :
          (d : ℝ) ^ (1 / 2 : ℝ) * (d : ℝ) ^ (1 / 4 : ℝ) * (d : ℝ) ^ (1 / 4 : ℝ) = (d : ℝ) := by
        rw [← Real.rpow_add hd_pos, ← Real.rpow_add hd_pos,
          show (1 / 2 : ℝ) + 1 / 4 + 1 / 4 = 1 by norm_num, Real.rpow_one]
      have hKc_eq : 4 * (W : ℝ) * (2 * K_Nb + 5) = K_c * (α / 2) := by
        dsimp only [K_c]; field_simp [hα_pos.ne']
      calc ((W * (lo + N + 2) : ℕ) : ℝ) * Real.log (d : ℝ)
          ≤ ((W : ℝ) * (2 * K_Nb + 5) * (d : ℝ) ^ (1 / 2 : ℝ)) * (4 * (d : ℝ) ^ (1 / 4 : ℝ)) :=
            mul_le_mul h2 hlog_d4 hlogd_pos.le (by positivity)
        _ = (4 * (W : ℝ) * (2 * K_Nb + 5)) *
              ((d : ℝ) ^ (1 / 2 : ℝ) * (d : ℝ) ^ (1 / 4 : ℝ)) := by ring
        _ = (α / 2) * ((d : ℝ) ^ (1 / 2 : ℝ) * (d : ℝ) ^ (1 / 4 : ℝ) * K_c) := by
            rw [hKc_eq]; ring
        _ ≤ (α / 2) *
              ((d : ℝ) ^ (1 / 2 : ℝ) * (d : ℝ) ^ (1 / 4 : ℝ) * (d : ℝ) ^ (1 / 4 : ℝ)) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hKc_le (by positivity)) (by positivity)
        _ = (α / 2) * (d : ℝ) := by rw [hd_split4]
    have hA_int := window_prime_card_ge hA hcard hα_le_δ hd3 (by omega) hM_le_N hloH hcut_prod
    have hlo1 : 1 ≤ lo := by dsimp only [lo]; omega
    obtain ⟨b₀, hb₀1, hb₀W, hb₀_cop, hb₀_avg⟩ :=
      exists_coprime_residue_window_avg_ge hA hα_pos hm1 hW2 hR2 hH1 hlo1 hM1 hM_le_N
        hWH_le_d hd3 hA_int
    have havg_2δ : 2 * δ_trans ≤
        (H : ℝ)⁻¹ * ∑ y₀ ∈ Finset.Ico lo (lo + H),
          Dynamics.zmodAvgGF (windowPrimeFn A m W N R M_win b₀ y₀) := by
      have hMN_ge : 1 / (2 * (k : ℝ)) ≤ (M_win : ℝ) / (N : ℝ) := by
        rw [div_le_div_iff₀ (by positivity) (Nat.cast_pos.mpr hpN.pos)]
        have hcast : (N : ℝ) ≤ 2 * (k : ℝ) * (M_win : ℝ) := by exact_mod_cast hN_le_2kM
        linarith
      have hlog_ratio : κ / 2 ≤ Real.log (R : ℝ) / Real.log (d : ℝ) :=
        (le_div_iff₀ hlogd_pos).mpr hlogR_ge
      calc 2 * δ_trans
          = (α / 2) * (1 / (2 * (k : ℝ))) * γ_norm⁻¹ * (κ / 2) := by
            rw [hδt_eq]; field_simp [(show (k : ℝ) ≠ 0 by positivity), hγ_pos.ne']; ring
        _ ≤ (α / 2) * ((M_win : ℝ) / (N : ℝ)) * γ_norm⁻¹ *
              (Real.log (R : ℝ) / Real.log (d : ℝ)) := by
            refine mul_le_mul
              (mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hMN_ge (by positivity)) (by positivity))
              hlog_ratio (by positivity) (by positivity)
        _ ≤ _ := hb₀_avg
    obtain ⟨y₀, hy₀, hν_glf, hf_avg⟩ :=
      hR₀ hpN hR₀_le h2k2_lt_N hNR_win hNH hRH hb₀1 hb₀_cop lo
        (fun y₁ ↦ windowPrimeFn A m W N R M_win b₀ y₁)
        (fun y₁ hy₁ x ↦ windowPrimeFn_le_gyMajorant hA hm1 hW2 hR2 hb₀1 rfl hy₁ x)
        havg_2δ
    -- Apply fixed-complexity relative Szemerédi counting on `ZMod N` and lift back to `A`.
    have hf_supp : ∀ x : ZMod N, 0 < windowPrimeFn A m W N R M_win b₀ y₀ x → x.val < M_win := by
      intro x hx
      dsimp only [windowPrimeFn] at hx
      split_ifs at hx with hcond
      · exact hcond.2
      · exact absurd hx (lt_irrefl 0)
    have hdiag := windowPrimeFn_diag_lt (A := A) (W := W) (M_win := M_win) (b₀ := b₀) (y₀ := y₀)
      hm1 hW_pos hR2 hRd hd3 hc_sz hdiag_N
    obtain ⟨a₀, s₀, hs₀_pos, hap⟩ := htrans hN₀_le hN_cop_fac hkM_le_N
      (fun z ↦ Dynamics.gyMajorant_nonneg hm1 hW_pos hR2 _ z)
      (by rwa [hT_eq] at hν_glf)
      (fun x ↦ windowPrimeFn_le_gyMajorant hA hm1 hW2 hR2 hb₀1 rfl hy₀ x)
      hf_supp hf_avg hdiag
    refine ⟨W * (y₀ + a₀) + b₀, W * s₀, Nat.mul_pos hW_pos hs₀_pos, ?_, fun j hj ↦ ?_⟩
    · -- Step size bound `W * s₀ < C * (log d) ^ C`.
      have hs₀_lt_M : s₀ < M_win := by
        have h1 := (hap 1 (by omega)).1
        omega
      have hs₀_lt_N : s₀ < N := lt_of_lt_of_le hs₀_lt_M hM_le_N
      have hpow_ge1 : (1 : ℝ) ≤ (Real.log (d : ℝ)) ^ E_N := one_le_pow₀ hlogd_gt1.le
      have hNb_poly : (N_base : ℝ) ≤
          ((N_fixed : ℝ) + C_poly + 1) * (Real.log (d : ℝ)) ^ E_N := by
        rw [Nat.cast_max]
        refine max_le ?_ ?_
        · calc (N_fixed : ℝ) ≤ (N_fixed : ℝ) * (Real.log (d : ℝ)) ^ E_N :=
                le_mul_of_one_le_right (Nat.cast_nonneg _) hpow_ge1
            _ ≤ ((N_fixed : ℝ) + C_poly + 1) * (Real.log (d : ℝ)) ^ E_N :=
                mul_le_mul_of_nonneg_right (by linarith [hCp_ge1]) (by positivity)
        · have hceil_lt : (Nat.ceil (C_poly * (Real.log (d : ℝ)) ^ E_N) : ℝ) ≤
              C_poly * (Real.log (d : ℝ)) ^ E_N + 1 :=
            (Nat.ceil_lt_add_one (by positivity)).le
          have hNf_nn : (0 : ℝ) ≤ (N_fixed : ℝ) := Nat.cast_nonneg _
          nlinarith only [hceil_lt, hpow_ge1, hNf_nn]
      have hWN_poly : (W : ℝ) * (N : ℝ) ≤
          (2 * (W : ℝ) * ((N_fixed : ℝ) + C_poly + 1)) * (Real.log (d : ℝ)) ^ E_N := by
        have h1 : (N : ℝ) ≤ 2 * (N_base : ℝ) := by exact_mod_cast hN_le_2Nb
        calc (W : ℝ) * (N : ℝ)
            ≤ (W : ℝ) * (2 * (N_base : ℝ)) := mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg W)
          _ ≤ (W : ℝ) * (2 * (((N_fixed : ℝ) + C_poly + 1) * (Real.log (d : ℝ)) ^ E_N)) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hNb_poly zero_le_two)
                (Nat.cast_nonneg W)
          _ = (2 * (W : ℝ) * ((N_fixed : ℝ) + C_poly + 1)) * (Real.log (d : ℝ)) ^ E_N := by ring
      have hC_gt_coeff : 2 * (W : ℝ) * ((N_fixed : ℝ) + C_poly + 1) < C := by
        rw [hC_eq]
        exact lt_of_lt_of_le (by linarith) (le_max_right _ _)
      have hC_ge_EN : (E_N : ℝ) ≤ C := by rw [hC_eq]; exact le_max_left _ _
      have hrpow_le : (Real.log (d : ℝ)) ^ E_N ≤ (Real.log (d : ℝ)) ^ C := by
        rw [← Real.rpow_natCast]
        exact Real.rpow_le_rpow_of_exponent_le hlogd_gt1.le hC_ge_EN
      calc ((W * s₀ : ℕ) : ℝ)
          = (W : ℝ) * (s₀ : ℝ) := Nat.cast_mul W s₀
        _ < (W : ℝ) * (N : ℝ) :=
            mul_lt_mul_of_pos_left (Nat.cast_lt.mpr hs₀_lt_N) (Nat.cast_pos.mpr hW_pos)
        _ ≤ (2 * (W : ℝ) * ((N_fixed : ℝ) + C_poly + 1)) * (Real.log (d : ℝ)) ^ E_N := hWN_poly
        _ < C * (Real.log (d : ℝ)) ^ E_N :=
            mul_lt_mul_of_pos_right hC_gt_coeff (pow_pos hlogd_pos E_N)
        _ ≤ C * (Real.log (d : ℝ)) ^ C := mul_le_mul_of_nonneg_left hrpow_le hC_pos.le
    · -- Membership `a + j * s ∈ A` for every `j < k`.
      obtain ⟨hltM, hpos⟩ := hap j hj
      have hltN : a₀ + j * s₀ < N := lt_of_lt_of_le hltM hM_le_N
      have hx_val : (((a₀ + j * s₀ : ℕ) : ZMod N)).val = a₀ + j * s₀ :=
        ZMod.val_natCast_of_lt hltN
      dsimp only [windowPrimeFn] at hpos
      split_ifs at hpos with hcond
      · have hrecon : W * (y₀ + a₀) + b₀ + j * (W * s₀) =
            W * (y₀ + (((a₀ + j * s₀ : ℕ) : ZMod N)).val) + b₀ := by
          rw [hx_val]; ring
        rw [hrecon]
        exact hcond.1
      · exact absurd hpos (lt_irrefl 0)

end NarrowPrimeProgressionTheorem

/-! ### Section 4: Corollaries and Hypothesis-Sharpness Counterexamples -/

section CorollariesAndSharpness

/-- Quantitative narrow-step Green–Tao theorem at density $\delta = 1 / 10$: for every
$L \in \mathbb{N}$, there exist $C > 0$ and $d_0 \ge 2$ such that every set $A$ of primes in
$\{1, \dots, d\}$ ($d \ge d_0$) with $|A| > d / (10 \log d)$ contains an $L$-term arithmetic
progression of positive common difference strictly less than $C (\log d)^C$. -/
theorem tao_ziegler_shao_narrow_prime_ap_tenth (L : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∃ d₀ : ℕ, 2 ≤ d₀ ∧
      ∀ d : ℕ, d₀ ≤ d → ∀ A : Finset ℕ,
        (∀ p ∈ A, p ∈ Finset.Icc 1 d ∧ Nat.Prime p) →
        (d : ℝ) / (10 * Real.log (d : ℝ)) < (A.card : ℝ) →
        ∃ a s : ℕ, IsNarrowArithProg A L (C * (Real.log (d : ℝ)) ^ C) a s := by
  obtain ⟨C, hC, d₀, hd₀, hgt⟩ := tao_ziegler_shao_narrow_prime_ap L (1 / 10) (by norm_num)
  refine ⟨C, hC, d₀, hd₀, fun d hd A hA hcard ↦ hgt d hd A hA ?_⟩
  have heq :
      (1 / 10 : ℝ) * (d : ℝ) / Real.log (d : ℝ) = (d : ℝ) / (10 * Real.log (d : ℝ)) := by
    ring
  rwa [heq]

/-- Greedy extraction of pairwise disjoint narrow prime arithmetic progressions: for every
$L \in \mathbb{N}$ and $\delta > 0$, there exist $C > 0$ and $d_0 \ge 2$ such that for any
$d \ge d_0$, $m \in \mathbb{N}$, and set $I$ of primes in $\{1, \dots, d\}$ satisfying
$|I| > \delta d / \log d + m L$, there exist $m$ pairwise disjoint $L$-term arithmetic
progressions in $I$, each with positive common difference strictly less than
$C (\log d)^C$. -/
theorem exists_disjoint_narrow_prime_ap_finset (L : ℕ) (δ : ℝ) (hδ : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∃ d₀ : ℕ, 2 ≤ d₀ ∧
      ∀ d : ℕ, d₀ ≤ d → ∀ (m : ℕ) (I : Finset ℕ),
        (∀ p ∈ I, p ∈ Finset.Icc 1 d ∧ Nat.Prime p) →
        δ * (d : ℝ) / Real.log (d : ℝ) + (m : ℝ) * (L : ℝ) < (I.card : ℝ) →
        ∃ P : Fin m → ℕ × ℕ,
          (∀ i : Fin m, IsNarrowArithProg I L (C * (Real.log (d : ℝ)) ^ C) (P i).1 (P i).2) ∧
          Pairwise fun i j ↦
            Disjoint (arithProgFinset (P i).1 (P i).2 L) (arithProgFinset (P j).1 (P j).2 L) := by
  obtain ⟨C, hC, d₀, hd₀, hgt⟩ := tao_ziegler_shao_narrow_prime_ap L δ hδ
  refine ⟨C, hC, d₀, hd₀, fun d hd m ↦ ?_⟩
  induction m with
  | zero =>
    intro I _ _
    exact ⟨Fin.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0⟩
  | succ m ih =>
    intro I hI hcard
    have hcard₀ : δ * (d : ℝ) / Real.log (d : ℝ) < (I.card : ℝ) := by
      have hnn : (0 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) * (L : ℝ) := by positivity
      linarith
    obtain ⟨a, s, hap⟩ := hgt d hd I hI hcard₀
    let S : Finset ℕ := arithProgFinset a s L
    have hSI : S ⊆ I := hap.arithProgFinset_subset
    have hScard : S.card = L := card_arithProgFinset hap.pos_step
    have hI'sub : ∀ p ∈ I \ S, p ∈ Finset.Icc 1 d ∧ Nat.Prime p :=
      fun p hp ↦ hI p (Finset.mem_sdiff.mp hp).1
    have hI'card_nat : (I \ S).card + L = I.card := by
      rw [← hScard, Finset.card_sdiff_add_card_eq_card hSI]
    have hI'card :
        δ * (d : ℝ) / Real.log (d : ℝ) + (m : ℝ) * (L : ℝ) < ((I \ S).card : ℝ) := by
      have hcast : ((I \ S).card : ℝ) + (L : ℝ) = (I.card : ℝ) := by
        exact_mod_cast hI'card_nat
      push_cast at hcard
      linarith
    obtain ⟨P', hP'ap, hP'disj⟩ := ih (I \ S) hI'sub hI'card
    refine ⟨Fin.cons (a, s) P', fun i ↦ ?_, fun i j hij ↦ ?_⟩
    · refine Fin.cases ?_ (fun k ↦ ?_) i
      · simpa using hap
      · simpa using (hP'ap k).mono_A Finset.sdiff_subset
    · revert hij
      refine Fin.cases (Fin.cases (fun h ↦ (h rfl).elim) (fun l _ ↦ ?_) j)
        (fun k ↦ Fin.cases (fun _ ↦ ?_) (fun l h ↦ ?_) j) i
      · simpa [S] using
          Disjoint.mono_right (hP'ap l).arithProgFinset_subset Finset.disjoint_sdiff
      · simpa [S] using
          Disjoint.mono_left (hP'ap k).arithProgFinset_subset Finset.sdiff_disjoint
      · simpa using hP'disj (fun hkl ↦ h (congrArg Fin.succ hkl))

/-- Sharpness of the logarithmic density hypothesis in `tao_ziegler_shao_narrow_prime_ap`: using
the lacunary prime sequence `Nat.sparsePrime`, for every length $L \ge 3$, constant $C \in
\mathbb{R}$, threshold $d_0 \in \mathbb{N}$, and cardinality lower bound $M \in \mathbb{N}$,
there exist $d \ge d_0$ and a prime subset $A \subseteq \{1, \dots, d\}$ of size at least $M$
containing no $L$-term arithmetic progression of any positive step (and in particular no narrow
progression). -/
theorem not_tao_ziegler_shao_narrow_prime_ap_without_density
    {L : ℕ} (hL : 3 ≤ L) (C : ℝ) (d₀ M : ℕ) :
    ∃ d : ℕ, d₀ ≤ d ∧ ∃ A : Finset ℕ,
      M ≤ A.card ∧
      (∀ p ∈ A, p ∈ Finset.Icc 1 d ∧ Nat.Prime p) ∧
      ¬ ∃ a s : ℕ, IsNarrowArithProg A L (C * (Real.log (d : ℝ)) ^ C) a s := by
  let A : Finset ℕ := (Finset.range M).image sparsePrime
  let d : ℕ := max d₀ (sparsePrime M)
  refine ⟨d, le_max_left _ _, A, ?_, ?_, ?_⟩
  · rw [Finset.card_image_of_injective _ strictMono_sparsePrime.injective, Finset.card_range]
  · intro p hp
    rcases Finset.mem_image.mp hp with ⟨j, hj, rfl⟩
    have hjM : j < M := Finset.mem_range.mp hj
    have hp_prime : Nat.Prime (sparsePrime j) := prime_sparsePrime j
    refine ⟨Finset.mem_Icc.mpr ⟨by have := hp_prime.two_le; omega, ?_⟩, hp_prime⟩
    exact (strictMono_sparsePrime.monotone hjM.le).trans (le_max_right _ _)
  · rintro ⟨a, s, hs, _, hap⟩
    refine not_exists_arithProg_range_sparsePrime hL ⟨a, s, hs, fun i hi ↦ ?_⟩
    rcases Finset.mem_image.mp (hap i hi) with ⟨j, _, hj⟩
    exact ⟨j, hj⟩

/-- Sharpness of the large-threshold hypothesis $d \ge d_0$ in
`tao_ziegler_shao_narrow_prime_ap`: at $d = 6$, the prime subset $A = \{2, 3, 5\} \subseteq
\{1, \dots, 6\}$ satisfies $|A| = 3 > \frac{1}{10} \cdot 6 / \log 6$, yet contains no $3$-term
arithmetic progression of any positive step (for any step bound $C (\log 6)^C$). -/
theorem not_narrow_prime_ap_without_large_d₀ (C : ℝ) :
    (∀ p ∈ ({2, 3, 5} : Finset ℕ), p ∈ Finset.Icc 1 6 ∧ Nat.Prime p) ∧
    (1 / 10 : ℝ) * (6 : ℝ) / Real.log (6 : ℝ) < (({2, 3, 5} : Finset ℕ).card : ℝ) ∧
    ¬ ∃ a s : ℕ, IsNarrowArithProg {2, 3, 5} 3 (C * (Real.log (6 : ℝ)) ^ C) a s := by
  refine ⟨?_, ?_, ?_⟩
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl <;> exact ⟨by decide, by norm_num⟩
  · have hlog1 : 1 < Real.log (6 : ℝ) := one_lt_log_of_three_le (by norm_num)
    have hlog_pos : 0 < Real.log (6 : ℝ) := zero_lt_one.trans hlog1
    have hcard : (({2, 3, 5} : Finset ℕ).card : ℝ) = 3 := by norm_num
    rw [hcard, div_lt_iff₀ hlog_pos]
    linarith
  · rintro ⟨a, s, hs, _, hap⟩
    have h0 := hap 0 (by norm_num)
    have h1 := hap 1 (by norm_num)
    have h2 := hap 2 (by norm_num)
    simp only [Finset.mem_insert, Finset.mem_singleton] at h0 h1 h2
    omega

end CorollariesAndSharpness

end Nat
