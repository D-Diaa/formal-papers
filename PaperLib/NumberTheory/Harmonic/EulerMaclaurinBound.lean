module

public import PaperLib.NumberTheory.Harmonic.EulerConstant

import PaperLib.NumberTheory.Harmonic.LogarithmicBound

/-!
# Euler–Maclaurin Logarithmic Bounds for Harmonic Numbers

This module establishes the strict first-order Euler–Maclaurin logarithmic bounds for the
classical harmonic numbers $H_n = \sum_{k=1}^n \frac{1}{k}$ (`harmonic`) and the classical
Euler–Mascheroni discrepancy sequence $E_1(n) = H_n - \log n$ (`Real.genEulerSeq 1`) for every
integer $n \ge 1$:
$$\log n + \gamma < H_n < \log n + \gamma + \frac{1}{2 n},$$
where $\gamma$ (`Real.eulerMascheroniConstant`) is the Euler–Mascheroni constant.

## Main declarations

- `Real.strictAntiOn_genEulerSeq_one`: strict antitonicity of the classical discrepancy sequence
  $E_1(n) = H_n - \log n$ on $\{n \in \mathbb{N} \mid n \ge 1\}$.
- `Real.eulerMascheroniConstant_lt_genEulerSeq_one`: strict lower bound $\gamma < E_1(n)$ for all
  $n \ge 1$.
- `Real.log_add_eulerMascheroniConstant_lt_harmonic`: strict logarithmic lower bound
  $\log n + \gamma < H_n$ for all $n \ge 1$.
- `Real.genEulerSeq_one_sub_eulerMascheroniConstant_lt_half_inv`: strict Euler–Maclaurin upper
  tail bound $E_1(n) - \gamma < \frac{1}{2 n}$ for all $n \ge 1$.
- `Real.harmonic_lt_log_add_eulerMascheroniConstant_add_half_inv`: strict Euler–Maclaurin upper
  bound $H_n < \log n + \gamma + \frac{1}{2 n}$ for all $n \ge 1$.
-/

public section

namespace Real

open Filter Set
open scoped Topology

/-! ### Strict Antitonicity and Lower Bound for $H_n$ -/

private lemma genEulerSeq_one_succ_lt {n : ℕ} (hn : 1 ≤ n) :
    genEulerSeq 1 (n + 1) < genEulerSeq 1 n := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hstep := one_div_add_one_lt_log_add_one_sub_log hn_pos
  have h1 := genEulerSeq_one_left hn
  have h2 := genEulerSeq_one_left (Nat.succ_pos n)
  rw [harmonic_succ] at h2
  push_cast at h2
  rw [one_div] at hstep
  linarith

/-- The classical Euler–Mascheroni discrepancy sequence $E_1(n) = H_n - \log n$
(`Real.genEulerSeq 1`) is strictly antitone on $\{n \in \mathbb{N} \mid n \ge 1\}$. -/
theorem strictAntiOn_genEulerSeq_one : StrictAntiOn (genEulerSeq 1) (Ici 1) := by
  have hsucc : StrictAnti (fun k : ℕ ↦ genEulerSeq 1 (k + 1)) :=
    strictAnti_nat_of_succ_lt fun k ↦ genEulerSeq_one_succ_lt (Nat.succ_pos k)
  intro m hm n hn hmn
  obtain ⟨m', rfl⟩ := Nat.exists_eq_add_of_le' hm
  obtain ⟨n', rfl⟩ := Nat.exists_eq_add_of_le' hn
  exact hsucc (Nat.add_lt_add_iff_right.mp hmn)

/-- For every natural number $n \ge 1$, the Euler–Mascheroni constant $\gamma$ is strictly less
than the classical discrepancy $E_1(n) = H_n - \log n$. -/
theorem eulerMascheroniConstant_lt_genEulerSeq_one {n : ℕ} (hn : 1 ≤ n) :
    eulerMascheroniConstant < genEulerSeq 1 n := by
  calc
    eulerMascheroniConstant = genEulerConstant 1 := genEulerConstant_one.symm
    _ ≤ genEulerSeq 1 (n + 1) := genEulerConstant_le_genEulerSeq zero_lt_one (Nat.succ_pos n)
    _ < genEulerSeq 1 n := genEulerSeq_one_succ_lt hn

/-- For every natural number $n \ge 1$, the $n$-th harmonic number strictly exceeds
$\log n + \gamma$, where $\gamma$ is the Euler–Mascheroni constant. -/
theorem log_add_eulerMascheroniConstant_lt_harmonic {n : ℕ} (hn : 1 ≤ n) :
    Real.log (n : ℝ) + Real.eulerMascheroniConstant < (harmonic n : ℝ) := by
  have hlt := eulerMascheroniConstant_lt_genEulerSeq_one hn
  rw [genEulerSeq_one_left hn] at hlt
  linarith

/-! ### Trapezoidal Logarithmic Step and Strict Upper Bound for $H_n$ -/

private lemma log_succ_sub_log_lt_half_inv_add {k : ℕ} (hk : 1 ≤ k) :
    Real.log ((k + 1 : ℕ) : ℝ) - Real.log (k : ℝ) <
      1 / (2 * (k : ℝ)) + 1 / (2 * ((k + 1 : ℕ) : ℝ)) := by
  let x : ℝ := (k : ℝ)
  have hx1 : 1 ≤ x := Nat.one_le_cast.mpr hk
  have hx_pos : 0 < x := by positivity
  have hx1_pos : 0 < x + 1 := by positivity
  have h2x1_pos : 0 < 2 * x + 1 := by positivity
  let u : ℝ := 1 / (2 * x + 1)
  have hu₀ : 0 < u := by positivity
  have hu₁ : u < 1 := by
    dsimp only [u]
    rw [div_lt_one h2x1_pos]
    linarith
  have hlog_lt := log_one_add_div_one_sub_lt hu₀ hu₁
  have harg : (1 + u) / (1 - u) = (x + 1) / x := by
    have h1mu : 1 - u = 2 * x / (2 * x + 1) := by
      dsimp only [u]
      field_simp [h2x1_pos.ne']
      ring
    rw [h1mu]
    dsimp only [u]
    field_simp [h2x1_pos.ne', hx_pos.ne']
    ring
  have hrat : 2 * u + 2 * u ^ 3 / (3 * (1 - u ^ 2)) < 1 / (2 * x) + 1 / (2 * (x + 1)) := by
    have h1mu2 : 1 - u ^ 2 = 4 * x * (x + 1) / (2 * x + 1) ^ 2 := by
      dsimp only [u]
      field_simp [h2x1_pos.ne']
      ring
    rw [h1mu2]
    dsimp only [u]
    have hdiff :
        (1 / (2 * x) + 1 / (2 * (x + 1))) -
          (2 * (1 / (2 * x + 1)) +
            2 * (1 / (2 * x + 1)) ^ 3 / (3 * (4 * x * (x + 1) / (2 * x + 1) ^ 2))) =
          1 / (3 * x * (x + 1) * (2 * x + 1)) := by
      field_simp [hx_pos.ne', hx1_pos.ne', h2x1_pos.ne']
      ring
    have hpos : 0 < 1 / (3 * x * (x + 1) * (2 * x + 1)) := by positivity
    linarith
  have hlog_eq : Real.log ((k + 1 : ℕ) : ℝ) - Real.log (k : ℝ) = Real.log ((x + 1) / x) := by
    dsimp only [x]
    push_cast
    rw [Real.log_div hx1_pos.ne' hx_pos.ne']
  rw [hlog_eq, ← harg]
  push_cast
  exact hlog_lt.trans hrat

private lemma genEulerSeq_one_sub_succ_lt_half_inv_sub {k : ℕ} (hk : 1 ≤ k) :
    genEulerSeq 1 k - genEulerSeq 1 (k + 1) <
      1 / (2 * (k : ℝ)) - 1 / (2 * ((k + 1 : ℕ) : ℝ)) := by
  have hk1_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have hlog := log_succ_sub_log_lt_half_inv_add hk
  have h1 := genEulerSeq_one_left hk
  have h2 := genEulerSeq_one_left (Nat.succ_pos k)
  rw [harmonic_succ] at h2
  push_cast at h2 hlog ⊢
  rw [← one_div] at h2
  have halg :
      1 / (2 * ((k : ℝ) + 1)) - 1 / ((k : ℝ) + 1) = -(1 / (2 * ((k : ℝ) + 1))) := by
    field_simp [hk1_pos.ne']
    ring
  linarith

private lemma genEulerSeq_one_sub_eulerMascheroniConstant_le_half_inv {n : ℕ} (hn : 1 ≤ n) :
    genEulerSeq 1 n - eulerMascheroniConstant ≤ 1 / (2 * (n : ℝ)) := by
  have hfinite : ∀ m : ℕ,
      genEulerSeq 1 n - genEulerSeq 1 (n + m + 1) < 1 / (2 * (n : ℝ)) := fun m ↦ by
    have hnm : n ≤ n + m := Nat.le_add_right n m
    let f : ℕ → ℝ := genEulerSeq 1
    let g : ℕ → ℝ := fun k ↦ 1 / (2 * (k : ℝ))
    have hlt : ∑ k ∈ Finset.Icc n (n + m), (f k - f (k + 1)) <
        ∑ k ∈ Finset.Icc n (n + m), (g k - g (k + 1)) :=
      Finset.sum_lt_sum_of_nonempty (Finset.nonempty_Icc.mpr hnm) fun k hk ↦
        genEulerSeq_one_sub_succ_lt_half_inv_sub (hn.trans (Finset.mem_Icc.mp hk).1)
    rw [Finset.sum_Icc_sub' hnm f, Finset.sum_Icc_sub' hnm g] at hlt
    have hg_pos : 0 < g (n + m + 1) := by
      dsimp only [g]
      positivity
    dsimp only [f, g] at hlt hg_pos
    linarith
  have hshift :
      Tendsto (fun m : ℕ ↦ genEulerSeq 1 (n + m + 1)) atTop (𝓝 eulerMascheroniConstant) := by
    have ht := (tendsto_add_atTop_iff_nat (n + 1)).mpr (tendsto_genEulerSeq zero_lt_one)
    rw [genEulerConstant_one] at ht
    exact ht.congr fun m ↦ by congr 1; omega
  exact le_of_tendsto (tendsto_const_nhds.sub hshift)
    (Filter.Eventually.of_forall fun m ↦ (hfinite m).le)

/-- For every natural number $n \ge 1$, the classical Euler–Mascheroni discrepancy satisfies the
strict Euler–Maclaurin upper tail bound $E_1(n) - \gamma < \frac{1}{2 n}$. -/
theorem genEulerSeq_one_sub_eulerMascheroniConstant_lt_half_inv {n : ℕ} (hn : 1 ≤ n) :
    genEulerSeq 1 n - eulerMascheroniConstant < 1 / (2 * (n : ℝ)) := by
  have hstep := genEulerSeq_one_sub_succ_lt_half_inv_sub hn
  have htail := genEulerSeq_one_sub_eulerMascheroniConstant_le_half_inv (Nat.succ_pos n)
  linarith

/-- For every natural number $n \ge 1$, the $n$-th harmonic number is strictly bounded above by
$\log n + \gamma + \frac{1}{2 n}$, where $\gamma$ is the Euler–Mascheroni constant. -/
theorem harmonic_lt_log_add_eulerMascheroniConstant_add_half_inv {n : ℕ} (hn : 1 ≤ n) :
    (harmonic n : ℝ) < Real.log (n : ℝ) + Real.eulerMascheroniConstant + 1 / (2 * (n : ℝ)) := by
  have hlt := genEulerSeq_one_sub_eulerMascheroniConstant_lt_half_inv hn
  rw [genEulerSeq_one_left hn] at hlt
  linarith

end Real
