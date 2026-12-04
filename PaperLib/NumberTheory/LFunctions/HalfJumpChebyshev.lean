module

public import PaperLib.NumberTheory.LFunctions.DirichletPerron

/-!
# Half-Jump Normalized Chebyshev Function

This module defines the untwisted half-jump normalized Chebyshev function `Chebyshev.psiZero`,
$\psi_0(x) = \psi(x) - \frac{1}{2}\Lambda(x)$ (with $\Lambda(x) = 0$ away from positive integers),
together with its vanishing, monotonicity, symmetric jump-limit formula
$\psi_0(x) = \lim_{\delta \to 0^+} \frac{1}{2}(\psi(x + \delta) + \psi(x - \delta))$,
specialization of `DirichletCharacter.psiZero` at level $1$, and concrete evaluations at $x = 2$,
$5/2$, and $6$.

## Main declarations

- `Chebyshev.psiZero`, `Chebyshev.psiZero_def`, `Chebyshev.psiZero_of_lt_two`,
  `Chebyshev.psiZero_eq_psi_of_ne_floor`, `Chebyshev.psiZero_natCast`,
  `Chebyshev.psiZero_eq_psi_of_not_isPrimePow`, `Chebyshev.psiZero_nonneg`,
  `Chebyshev.psiZero_le_psi`, `Chebyshev.abs_psi_sub_psiZero_le`:
  definition and pointwise bounds for $\psi_0(x)$.
- `Chebyshev.psiZero_eq_half_sum_psi_jump_of_lt_distOtherPrimePow`,
  `Chebyshev.psiZero_eq_half_sum_psi_jump`, `Chebyshev.tendsto_half_sum_psi_jump`:
  symmetric jump identity and right-hand limit formula.
- `Chebyshev.coe_psiZero_eq_dirichlet_one`, `DirichletCharacter.psiZero_modOne`,
  `Chebyshev.psiZero_eq_re_dirichlet_one`, `Chebyshev.psiZero_two`,
  `Chebyshev.psiZero_two_ne_psi`, `Chebyshev.psiZero_five_halves`,
  `Chebyshev.psiZero_six_eq_psi`:
  level-$1$ Dirichlet twist identity and concrete evaluation benchmarks.
-/

public section

open Complex Real Filter Set Finset
open scoped Topology ArithmeticFunction

namespace Chebyshev

/-- The half-jump normalized Chebyshev function $\psi_0(x)$, equal to
$\psi(x) - \frac{1}{2}\Lambda(x)$ when $x$ is a positive integer and $\psi(x)$ otherwise. -/
@[expose]
noncomputable def psiZero (x : ℝ) : ℝ :=
  if (⌊x⌋₊ : ℝ) = x ∧ 1 ≤ ⌊x⌋₊ then
    Chebyshev.psi x - (1 / 2) * Λ ⌊x⌋₊
  else Chebyshev.psi x

/-- Definitional expansion of `Chebyshev.psiZero`. -/
theorem psiZero_def (x : ℝ) :
    psiZero x =
      if (⌊x⌋₊ : ℝ) = x ∧ 1 ≤ ⌊x⌋₊ then
        Chebyshev.psi x - (1 / 2) * Λ ⌊x⌋₊
      else Chebyshev.psi x :=
  rfl

/-- For `x < 2`, the half-jump Chebyshev function `Chebyshev.psiZero x` vanishes. -/
@[simp, grind =]
theorem psiZero_of_lt_two {x : ℝ} (hx : x < 2) : psiZero x = 0 := by
  rw [psiZero_def, Chebyshev.psi_eq_zero_of_lt_two hx]
  split_ifs with h
  · have hlt : (⌊x⌋₊ : ℝ) < 2 := h.1.symm ▸ hx
    have hlt' : ⌊x⌋₊ < 2 := by exact_mod_cast hlt
    have h1 : ⌊x⌋₊ = 1 := by omega
    rw [h1, ArithmeticFunction.vonMangoldt_apply_one]
    ring
  · rfl

/-- Away from integers, `Chebyshev.psiZero x` agrees with `Chebyshev.psi x`. -/
theorem psiZero_eq_psi_of_ne_floor {x : ℝ} (hx : (⌊x⌋₊ : ℝ) ≠ x) :
    psiZero x = Chebyshev.psi x := by
  rw [psiZero_def, ite_eq_right_iff.mpr fun h ↦ absurd h.1 hx]

/-- At any natural number `n : ℕ`, `Chebyshev.psiZero n = Chebyshev.psi n - (1 / 2) * Λ n`. -/
theorem psiZero_natCast (n : ℕ) :
    psiZero (n : ℝ) = Chebyshev.psi (n : ℝ) - (1 / 2) * Λ n := by
  rw [psiZero_def, Nat.floor_natCast]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [ArithmeticFunction.map_zero]
  · have hcond : (n : ℝ) = (n : ℝ) ∧ 1 ≤ n := ⟨rfl, hn⟩
    simp [hcond]

/-- Whenever `⌊x⌋₊` is not a prime power, `Chebyshev.psiZero x` equals `Chebyshev.psi x`. -/
theorem psiZero_eq_psi_of_not_isPrimePow {x : ℝ} (hx : ¬ IsPrimePow ⌊x⌋₊) :
    psiZero x = Chebyshev.psi x := by
  rw [psiZero_def]
  split_ifs
  · rw [ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr hx]
    ring
  · rfl

/-- The half-jump Chebyshev function `Chebyshev.psiZero x` is always nonnegative. -/
theorem psiZero_nonneg (x : ℝ) : 0 ≤ psiZero x := by
  rw [psiZero_def]
  split_ifs with h
  · have hmem : ⌊x⌋₊ ∈ Finset.Icc 0 ⌊x⌋₊ := Finset.mem_Icc.mpr ⟨Nat.zero_le _, le_rfl⟩
    have hsingle : Λ ⌊x⌋₊ ≤ Chebyshev.psi x := by
      rw [Chebyshev.psi_eq_sum_Icc]
      exact Finset.single_le_sum (f := fun n : ℕ ↦ Λ n)
        (fun _ _ ↦ ArithmeticFunction.vonMangoldt_nonneg) hmem
    linarith [ArithmeticFunction.vonMangoldt_nonneg (n := ⌊x⌋₊)]
  · exact Chebyshev.psi_nonneg x

/-- `Chebyshev.psiZero x` is bounded above by `Chebyshev.psi x`. -/
theorem psiZero_le_psi (x : ℝ) : psiZero x ≤ Chebyshev.psi x := by
  rw [psiZero_def]
  split_ifs
  · linarith [ArithmeticFunction.vonMangoldt_nonneg (n := ⌊x⌋₊)]
  · exact le_rfl

/-- For `1 ≤ x`, `Chebyshev.psi x` and `Chebyshev.psiZero x` differ by at most `Real.log x / 2`.
-/
theorem abs_psi_sub_psiZero_le {x : ℝ} (hx : 1 ≤ x) :
    |Chebyshev.psi x - psiZero x| ≤ Real.log x / 2 := by
  rw [psiZero_def]
  split_ifs with h
  · rw [sub_sub_cancel, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2),
      abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
    have hΛ : Λ ⌊x⌋₊ ≤ Real.log x :=
      ArithmeticFunction.vonMangoldt_le_log.trans_eq (congrArg Real.log h.1)
    linarith
  · rw [sub_self, abs_zero]
    exact div_nonneg (Real.log_nonneg hx) zero_le_two

private lemma psi_sub_psi_eq_sum_Ioc {u v : ℝ} (huv : u ≤ v) :
    Chebyshev.psi v - Chebyshev.psi u = ∑ n ∈ Finset.Ioc ⌊u⌋₊ ⌊v⌋₊, Λ n := by
  rw [Chebyshev.psi_eq_sum_Icc, Chebyshev.psi_eq_sum_Icc]
  have hle : ⌊u⌋₊ ≤ ⌊v⌋₊ := Nat.floor_mono huv
  have hsub : Finset.Icc 0 ⌊u⌋₊ ⊆ Finset.Icc 0 ⌊v⌋₊ := Finset.Icc_subset_Icc_right hle
  have hsdiff : Finset.Icc 0 ⌊v⌋₊ \ Finset.Icc 0 ⌊u⌋₊ = Finset.Ioc ⌊u⌋₊ ⌊v⌋₊ := by
    ext n
    simp only [Finset.mem_sdiff, Finset.mem_Icc, Finset.mem_Ioc]
    omega
  rw [← Finset.sum_sdiff hsub, hsdiff, add_sub_cancel_right]

/-- For every `δ` satisfying `0 < δ < Real.distOtherPrimePow x`, `Chebyshev.psiZero x` equals the
symmetric average `(Chebyshev.psi (x + δ) + Chebyshev.psi (x - δ)) / 2`. -/
theorem psiZero_eq_half_sum_psi_jump_of_lt_distOtherPrimePow {x δ : ℝ}
    (hδ0 : 0 < δ) (hδ : δ < Real.distOtherPrimePow x) :
    (Chebyshev.psi (x + δ) + Chebyshev.psi (x - δ)) / 2 = psiZero x := by
  have hplus : Chebyshev.psi (x + δ) = Chebyshev.psi x := by
    have hdiff : Chebyshev.psi (x + δ) - Chebyshev.psi x =
        ∑ n ∈ Finset.Ioc ⌊x⌋₊ ⌊x + δ⌋₊, Λ n := psi_sub_psi_eq_sum_Ioc (by linarith)
    have hzero : ∑ n ∈ Finset.Ioc ⌊x⌋₊ ⌊x + δ⌋₊, Λ n = 0 := by
      refine Finset.sum_eq_zero fun n hn ↦ ?_
      rw [Finset.mem_Ioc] at hn
      have hn_pos : 0 < n := by omega
      have hn_le : (n : ℝ) ≤ x + δ := (Nat.le_floor_iff' hn_pos.ne').mp hn.2
      have hfloor_lt : x < (⌊x⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one x
      have hn_ge1 : (⌊x⌋₊ : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hn.1
      have hlt : x < (n : ℝ) := by linarith
      have hne : (n : ℝ) ≠ x := hlt.ne'
      have hnotpp : ¬ IsPrimePow n := by
        intro hpp
        have hle := Real.distOtherPrimePow_le_abs_sub hpp hne
        rw [abs_of_neg (sub_neg.mpr hlt)] at hle
        linarith
      exact ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr hnotpp
    linarith
  have hsub : Chebyshev.psi x - Chebyshev.psi (x - δ) =
      if (⌊x⌋₊ : ℝ) = x ∧ 1 ≤ ⌊x⌋₊ then Λ ⌊x⌋₊ else 0 := by
    have hdiff : Chebyshev.psi x - Chebyshev.psi (x - δ) =
        ∑ n ∈ Finset.Ioc ⌊x - δ⌋₊ ⌊x⌋₊, Λ n := psi_sub_psi_eq_sum_Ioc (by linarith)
    rw [hdiff]
    have hoff : ∀ n ∈ Finset.Ioc ⌊x - δ⌋₊ ⌊x⌋₊, (n : ℝ) ≠ x → Λ n = 0 := by
      intro n hn hne
      rw [Finset.mem_Ioc] at hn
      have hn_pos : 0 < n := by omega
      have hn_le : (n : ℝ) ≤ x := (Nat.le_floor_iff' hn_pos.ne').mp hn.2
      have hfloor_lt : x - δ < (⌊x - δ⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one (x - δ)
      have hn_ge1 : (⌊x - δ⌋₊ : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hn.1
      have hlt : x - δ < (n : ℝ) := by linarith
      have hnotpp : ¬ IsPrimePow n := by
        intro hpp
        have hle := Real.distOtherPrimePow_le_abs_sub hpp hne
        rw [abs_of_nonneg (sub_nonneg.mpr hn_le)] at hle
        linarith
      exact ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr hnotpp
    split_ifs with h
    · have hlt_fl : ⌊x - δ⌋₊ < ⌊x⌋₊ := by
        have hlt_x : x - δ < (⌊x⌋₊ : ℝ) := by linarith [h.1]
        exact Nat.floor_lt' (by omega) |>.mpr hlt_x
      have hmem : ⌊x⌋₊ ∈ Finset.Ioc ⌊x - δ⌋₊ ⌊x⌋₊ := Finset.mem_Ioc.mpr ⟨hlt_fl, le_rfl⟩
      refine Finset.sum_eq_single ⌊x⌋₊ (fun n hn hne ↦ hoff n hn ?_) (fun hnot ↦ absurd hmem hnot)
      intro heq
      apply hne
      exact_mod_cast heq.trans h.1.symm
    · refine Finset.sum_eq_zero fun n hn ↦ hoff n hn ?_
      intro heq
      apply h
      have hn_pos : 0 < n := by rw [Finset.mem_Ioc] at hn; omega
      have hfl : ⌊x⌋₊ = n := by rw [← heq, Nat.floor_natCast]
      exact ⟨by rw [hfl, heq], by omega⟩
  rw [psiZero_def, hplus]
  split_ifs at hsub with h
  · rw [ite_eq_left_iff.mpr fun hnot ↦ absurd h hnot]
    linarith
  · rw [ite_eq_right_iff.mpr fun hyes ↦ absurd hyes h]
    linarith

/-- Half-jump representation: for every `x : ℝ`, there exists `δ₀ > 0` such that
`(Chebyshev.psi (x + δ) + Chebyshev.psi (x - δ)) / 2 = Chebyshev.psiZero x` for all
`0 < δ < δ₀`. -/
theorem psiZero_eq_half_sum_psi_jump (x : ℝ) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ : ℝ, 0 < δ → δ < δ₀ →
      (Chebyshev.psi (x + δ) + Chebyshev.psi (x - δ)) / 2 = psiZero x :=
  ⟨Real.distOtherPrimePow x, Real.distOtherPrimePow_pos x,
    fun _ hδ0 hδ ↦ psiZero_eq_half_sum_psi_jump_of_lt_distOtherPrimePow hδ0 hδ⟩

/-- Right-hand limit of the symmetric average `(ψ(x + δ) + ψ(x - δ)) / 2` as `δ → 0⁺` equals
`Chebyshev.psiZero x`. -/
theorem tendsto_half_sum_psi_jump (x : ℝ) :
    Tendsto (fun δ : ℝ ↦ (Chebyshev.psi (x + δ) + Chebyshev.psi (x - δ)) / 2)
      (𝓝[>] 0) (𝓝 (psiZero x)) := by
  obtain ⟨δ₀, hδ₀, hjump⟩ := psiZero_eq_half_sum_psi_jump x
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT hδ₀] with δ hδ
  exact (hjump δ hδ.1 hδ.2).symm

/-- Embedding `Chebyshev.psiZero x` into `ℂ` agrees with `DirichletCharacter.psiZero` at the
trivial level-`1` character. -/
theorem coe_psiZero_eq_dirichlet_one (x : ℝ) :
    (psiZero x : ℂ) = DirichletCharacter.psiZero x (1 : DirichletCharacter ℂ 1) := by
  rw [psiZero_def, DirichletCharacter.psiZero_def]
  split_ifs with h
  · push_cast
    rw [Chebyshev.psiTwist_modOne, MulChar.one_apply (isUnit_of_subsingleton _), mul_one]
  · rw [Chebyshev.psiTwist_modOne]

/-- Real part of `DirichletCharacter.psiZero` at level `1` equals `Chebyshev.psiZero x`. -/
theorem psiZero_eq_re_dirichlet_one (x : ℝ) :
    psiZero x = (DirichletCharacter.psiZero x (1 : DirichletCharacter ℂ 1)).re := by
  rw [← coe_psiZero_eq_dirichlet_one, Complex.ofReal_re]

private lemma psi_two : Chebyshev.psi 2 = Real.log 2 := by
  rw [Chebyshev.psi_eq_sum_Icc, show (⌊(2 : ℝ)⌋₊ : ℕ) = 2 by norm_num,
    show Finset.Icc 0 2 = {0, 1, 2} by decide]
  simp [ArithmeticFunction.map_zero, ArithmeticFunction.vonMangoldt_apply_one,
    ArithmeticFunction.vonMangoldt_apply_prime Nat.prime_two]

/-- At `x = 2`, `Chebyshev.psiZero 2 = Real.log 2 / 2`. -/
theorem psiZero_two : psiZero 2 = Real.log 2 / 2 := by
  have h2 := psiZero_natCast 2
  norm_num at h2
  rw [h2, psi_two, ArithmeticFunction.vonMangoldt_apply_prime Nat.prime_two]
  push_cast
  ring

/-- Non-degeneracy witness: `Chebyshev.psiZero 2 ≠ Chebyshev.psi 2`. -/
theorem psiZero_two_ne_psi : psiZero 2 ≠ Chebyshev.psi 2 := by
  have hlog : 0 < Real.log 2 := Real.log_pos one_lt_two
  rw [psiZero_two, psi_two]
  linarith

/-- Non-integer benchmark: `Chebyshev.psiZero (5 / 2) = Real.log 2`. -/
theorem psiZero_five_halves : psiZero (5 / 2) = Real.log 2 := by
  have hfl : ⌊(5 / 2 : ℝ)⌋₊ = 2 := by
    rw [Nat.floor_eq_iff (by norm_num)]
    norm_num
  have hne : (⌊(5 / 2 : ℝ)⌋₊ : ℝ) ≠ 5 / 2 := by rw [hfl]; norm_num
  rw [psiZero_eq_psi_of_ne_floor hne, Chebyshev.psi_eq_psi_coe_floor, hfl, Nat.cast_ofNat,
    psi_two]

/-- Composite-integer benchmark: at `x = 6`, `Chebyshev.psiZero 6 = Chebyshev.psi 6`. -/
theorem psiZero_six_eq_psi : psiZero 6 = Chebyshev.psi 6 := by
  refine psiZero_eq_psi_of_not_isPrimePow ?_
  rw [show ⌊(6 : ℝ)⌋₊ = 6 by norm_num]
  decide

end Chebyshev

namespace DirichletCharacter

/-- At level `1`, `DirichletCharacter.psiZero` reduces to `Chebyshev.psiZero`. -/
@[simp, grind =]
theorem psiZero_modOne (x : ℝ) :
    psiZero x (1 : DirichletCharacter ℂ 1) = (Chebyshev.psiZero x : ℂ) :=
  (Chebyshev.coe_psiZero_eq_dirichlet_one x).symm

end DirichletCharacter

end
