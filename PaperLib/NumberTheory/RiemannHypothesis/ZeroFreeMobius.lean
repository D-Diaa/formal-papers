module

public import PaperLib.NumberTheory.ArithmeticFunction.Mertens.Basic
public import PaperLib.NumberTheory.RiemannHypothesis.DirichletQuasi
public import PaperLib.NumberTheory.RiemannHypothesis.Quasi
public import Mathlib.NumberTheory.DirichletCharacter.Basic
public import Mathlib.Order.Interval.Finset.Nat

import PaperLib.NumberTheory.LSeries.FinitePerron
import PaperLib.NumberTheory.RiemannHypothesis.ZeroFreeGrowth
import PaperLib.NumberTheory.RiemannHypothesis.ZetaCriticalRatio

/-!
# Power-Saving Summatory Möbius Bounds on Zero-Free Half-Planes

This module derives power-saving upper bounds for the Mertens function
$M(x) = \sum_{1 \le n \le x} \mu(n)$ and its Dirichlet-character twists
$M(x, \chi) = \sum_{1 \le n \le x} \mu(n)\chi(n)$ from zero-free half-plane hypotheses
(`QuasiRiemannHypothesis θ` and `DirichletCharacter.QuasiRiemannHypothesis χ θ` for $\chi \neq 1$),
specializing at $\theta = 1/2$ to the classical Riemann Hypothesis and the Generalized Riemann
Hypothesis for Dirichlet $L$-functions.

All results are proved unconditionally under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `QuasiRiemannHypothesis.exists_abs_mertens_le`:
  under `QuasiRiemannHypothesis θ` ($1/2 \le \theta < 1$), for every $\varepsilon > 0$,
  $|M(x)| \le C x^{\theta + \varepsilon}$ for all $x \ge 1$.
- `RiemannHypothesis.exists_abs_mertens_le`:
  under `RiemannHypothesis`, $|M(x)| \le C x^{1/2 + \varepsilon}$ for every $\varepsilon > 0$
  and all $x \ge 1$.
- `DirichletCharacter.QuasiRiemannHypothesis.exists_norm_moebius_mul_sum_le`:
  for a nonprincipal Dirichlet character $\chi \neq 1$ modulo $N \ge 1$ satisfying
  `χ.QuasiRiemannHypothesis θ` ($1/2 \le \theta < 1$),
  $\left\|\sum_{1 \le n \le x} \mu(n)\chi(n)\right\| \le C x^{\theta + \varepsilon}$ for every
  $\varepsilon > 0$ and all $x \ge 1$.
- `DirichletCharacter.RiemannHypothesis.exists_norm_moebius_mul_sum_le`:
  under `χ.RiemannHypothesis` ($\chi \neq 1$),
  $\left\|\sum_{1 \le n \le x} \mu(n)\chi(n)\right\| \le C x^{1/2 + \varepsilon}$ for every
  $\varepsilon > 0$ and all $x \ge 1$.
-/

public section

open Complex Filter Real Set Topology

private lemma exists_real_sum_bound_of_halfInt
    {f : ℕ → ℂ} {M α γ : ℝ} (hM_pos : 0 < M) (hα : 0 ≤ α) (hαγ : α ≤ γ)
    (hbound : ∀ N : ℕ, ‖∑ n ∈ Finset.Icc 1 N, f n‖ ≤ M * ((N : ℝ) + 1 / 2) ^ α) :
    ∃ C > 0, ∀ x : ℝ, 1 ≤ x → ‖∑ n ∈ Finset.Icc 1 ⌊x⌋₊, f n‖ ≤ C * x ^ γ := by
  refine ⟨M * (2 : ℝ) ^ α, by positivity, fun x hx ↦ ?_⟩
  have hx_nonneg : 0 ≤ x := by linarith
  have hfloor_le : (⌊x⌋₊ : ℝ) ≤ x := Nat.floor_le hx_nonneg
  have hbase_pos : 0 < (⌊x⌋₊ : ℝ) + 1 / 2 := by positivity
  have hbase_le : (⌊x⌋₊ : ℝ) + 1 / 2 ≤ 2 * x := by linarith
  calc ‖∑ n ∈ Finset.Icc 1 ⌊x⌋₊, f n‖
      ≤ M * ((⌊x⌋₊ : ℝ) + 1 / 2) ^ α := hbound ⌊x⌋₊
    _ ≤ M * (2 * x) ^ α := by
        gcongr
    _ = M * ((2 : ℝ) ^ α * x ^ α) := by
        rw [Real.mul_rpow (by norm_num) hx_nonneg]
    _ = (M * (2 : ℝ) ^ α) * x ^ α := by ring
    _ ≤ (M * (2 : ℝ) ^ α) * x ^ γ := by
        gcongr

private lemma norm_moebius_le_rpow_eighth (n : ℕ) (hn : 1 ≤ n) :
    ‖(ArithmeticFunction.moebius n : ℂ)‖ ≤ 1 * (n : ℝ) ^ (1 / 8 : ℝ) := by
  have hmoeb : ‖(ArithmeticFunction.moebius n : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_intCast]
    exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := n)
  have hrpow : (1 : ℝ) ≤ (n : ℝ) ^ (1 / 8 : ℝ) :=
    Real.one_le_rpow (Nat.one_le_cast.mpr hn) (by norm_num)
  linarith

namespace QuasiRiemannHypothesis

/-- Under `QuasiRiemannHypothesis θ` ($1/2 \le \theta < 1$), the Mertens function satisfies
$|M(x)| \le C x^{\theta + \varepsilon}$ for every $\varepsilon > 0$ and all $x \ge 1$. -/
theorem exists_abs_mertens_le
    {θ ε : ℝ} (hθ_lo : 1 / 2 ≤ θ) (hθ_hi : θ < 1)
    (hQRH : QuasiRiemannHypothesis θ) (hε : 0 < ε) :
    ∃ C > 0, ∀ x : ℝ, 1 ≤ x → |PaperLib.ArithmeticFunction.mertens x| ≤ C * x ^ (θ + ε) := by
  let δ : ℝ := min (ε / 4) ((1 - θ) / 2)
  have hδ_pos : 0 < δ := lt_min (by linarith) (by linarith)
  have hδ_le1 : δ ≤ ε / 4 := min_le_left _ _
  have hδ_le2 : δ ≤ (1 - θ) / 2 := min_le_right _ _
  let b : ℝ := θ + δ
  have hb0 : 0 < b := by dsimp only [b]; linarith
  have hb1 : b < 5 / 4 := by dsimp only [b]; linarith
  have hθb : θ < b := by dsimp only [b]; linarith
  have hbε_le : b + ε / 2 ≤ θ + ε := by dsimp only [b]; linarith
  obtain ⟨M, hM_pos, hM⟩ := PaperLib.LSeries.exists_perron_subpower_halfInt
    (κ := 9 / 8) (b := b) (c := 5 / 4) (C := 1)
    (f := fun n ↦ (ArithmeticFunction.moebius n : ℂ))
    (D := RiemannHypothesis.invZeta) (U := {s : ℂ | θ < s.re}) (S := ∅)
    (by norm_num) hb0 hb1 (by norm_num)
    (fun n hn ↦ by
      rw [show (9 / 8 : ℝ) - 1 = 1 / 8 by norm_num]; exact norm_moebius_le_rpow_eighth n hn)
    (isOpen_lt continuous_const Complex.continuous_re)
    (fun s hs ↦ lt_of_lt_of_le hθb hs.1)
    (by simp)
    (by simpa using hQRH.differentiableOn_invZeta (by linarith))
    (by simp)
    (fun t ↦ RiemannHypothesis.invZeta_eq_LSeries_moebius (by simp; norm_num))
    (fun ν hν ↦ by
      obtain ⟨C_ν, hC_ν, hbd⟩ := hQRH.exists_norm_invZeta_le_of_lt_re hθ_lo hθ_hi hθb hν
      refine ⟨C_ν, hC_ν.le, 1, le_rfl, fun σ t hσ _ _ ↦ ?_⟩
      simpa using hbd ((σ : ℂ) + (t : ℂ) * Complex.I) (by simpa using hσ))
    (half_pos hε)
  have hM_clean : ∀ N : ℕ,
      ‖∑ n ∈ Finset.Icc 1 N, (ArithmeticFunction.moebius n : ℂ)‖ ≤
        M * ((N : ℝ) + 1 / 2) ^ (b + ε / 2) := by
    intro N
    simpa using hM N
  obtain ⟨C, hC_pos, hC⟩ := exists_real_sum_bound_of_halfInt hM_pos (by linarith) hbε_le hM_clean
  refine ⟨C, hC_pos, fun x hx ↦ ?_⟩
  have hcast : ‖∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (ArithmeticFunction.moebius n : ℂ)‖ =
      |PaperLib.ArithmeticFunction.mertens x| := by
    have heq : (∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (ArithmeticFunction.moebius n : ℂ)) =
        ((PaperLib.ArithmeticFunction.mertens x : ℝ) : ℂ) := by
      rw [PaperLib.ArithmeticFunction.mertens_def]
      push_cast
      rfl
    rw [heq, Complex.norm_real, Real.norm_eq_abs]
  rw [← hcast]
  exact hC x hx

end QuasiRiemannHypothesis

/-- Under `RiemannHypothesis`, the Mertens function satisfies
$|M(x)| \le C x^{1/2 + \varepsilon}$ for every $\varepsilon > 0$ and all $x \ge 1$. -/
theorem RiemannHypothesis.exists_abs_mertens_le
    (hRH : RiemannHypothesis) {ε : ℝ} (hε : 0 < ε) :
    ∃ C > 0, ∀ x : ℝ, 1 ≤ x → |PaperLib.ArithmeticFunction.mertens x| ≤ C * x ^ (1 / 2 + ε) :=
  (hRH.quasiRiemannHypothesis le_rfl).exists_abs_mertens_le le_rfl (by norm_num) hε

namespace DirichletCharacter

/-- Under `χ.QuasiRiemannHypothesis θ` ($\chi \neq 1$, $1/2 \le \theta < 1$), the twisted summatory
Möbius function satisfies $\left\|\sum_{1 \le n \le x} \mu(n)\chi(n)\right\| \le C x^{\theta +
\varepsilon}$
for every $\varepsilon > 0$ and all $x \ge 1$. -/
theorem QuasiRiemannHypothesis.exists_norm_moebius_mul_sum_le
    {N : ℕ} [NeZero N] {χ : DirichletCharacter ℂ N} (hχ : χ ≠ 1)
    {θ ε : ℝ} (hθ_lo : 1 / 2 ≤ θ) (hθ_hi : θ < 1)
    (hQRH : χ.QuasiRiemannHypothesis θ) (hε : 0 < ε) :
    ∃ C > 0, ∀ x : ℝ, 1 ≤ x →
      ‖∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (ArithmeticFunction.moebius n : ℂ) * χ n‖ ≤ C * x ^ (θ + ε) := by
  let δ : ℝ := min (ε / 4) ((1 - θ) / 2)
  have hδ_pos : 0 < δ := lt_min (by linarith) (by linarith)
  have hδ_le1 : δ ≤ ε / 4 := min_le_left _ _
  have hδ_le2 : δ ≤ (1 - θ) / 2 := min_le_right _ _
  let b : ℝ := θ + δ
  have hb0 : 0 < b := by dsimp only [b]; linarith
  have hb1 : b < 5 / 4 := by dsimp only [b]; linarith
  have hθb : θ < b := by dsimp only [b]; linarith
  have hbε_le : b + ε / 2 ≤ θ + ε := by dsimp only [b]; linarith
  obtain ⟨M, hM_pos, hM⟩ := PaperLib.LSeries.exists_perron_subpower_halfInt
    (κ := 9 / 8) (b := b) (c := 5 / 4) (C := 1)
    (f := fun n ↦ (ArithmeticFunction.moebius n : ℂ) * χ n)
    (D := fun w ↦ (χ.LFunction w)⁻¹) (U := {s : ℂ | θ < s.re}) (S := ∅)
    (by norm_num) hb0 hb1 (by norm_num)
    (fun n hn ↦ by
      rw [show (9 / 8 : ℝ) - 1 = 1 / 8 by norm_num]
      calc ‖(ArithmeticFunction.moebius n : ℂ) * χ n‖
          = ‖(ArithmeticFunction.moebius n : ℂ)‖ * ‖χ n‖ := norm_mul _ _
        _ ≤ (1 * (n : ℝ) ^ (1 / 8 : ℝ)) * 1 :=
            mul_le_mul (norm_moebius_le_rpow_eighth n hn) (χ.norm_le_one n)
              (norm_nonneg _) (by positivity)
        _ = 1 * (n : ℝ) ^ (1 / 8 : ℝ) := mul_one _)
    (isOpen_lt continuous_const Complex.continuous_re)
    (fun s hs ↦ lt_of_lt_of_le hθb hs.1)
    (by simp)
    (by simpa using hQRH.differentiableOn_inv_LFunction hχ)
    (by simp)
    (fun t ↦ (DirichletCharacter.LSeries_moebius_mul_eq_inv_LFunction χ (by simp; norm_num)).symm)
    (fun ν hν ↦ by
      obtain ⟨C_ν, hC_ν, hbd⟩ := hQRH.exists_norm_inv_LFunction_le hχ hθ_lo hθ_hi hθb hν
      refine ⟨C_ν, hC_ν.le, 1, le_rfl, fun σ t hσ _ _ ↦ ?_⟩
      simpa using hbd ((σ : ℂ) + (t : ℂ) * Complex.I) (by simpa using hσ))
    (half_pos hε)
  have hM_clean : ∀ N : ℕ,
      ‖∑ n ∈ Finset.Icc 1 N, (ArithmeticFunction.moebius n : ℂ) * χ n‖ ≤
        M * ((N : ℝ) + 1 / 2) ^ (b + ε / 2) := by
    intro N
    simpa using hM N
  exact exists_real_sum_bound_of_halfInt hM_pos (by linarith) hbε_le hM_clean

/-- Under `χ.RiemannHypothesis` ($\chi \neq 1$), the twisted summatory Möbius function satisfies
$\left\|\sum_{1 \le n \le x} \mu(n)\chi(n)\right\| \le C x^{1/2 + \varepsilon}$ for every
$\varepsilon > 0$ and all $x \ge 1$. -/
theorem RiemannHypothesis.exists_norm_moebius_mul_sum_le
    {N : ℕ} [NeZero N] {χ : DirichletCharacter ℂ N} (hχ : χ ≠ 1)
    (hRH : χ.RiemannHypothesis) {ε : ℝ} (hε : 0 < ε) :
    ∃ C > 0, ∀ x : ℝ, 1 ≤ x →
      ‖∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (ArithmeticFunction.moebius n : ℂ) * χ n‖ ≤ C * x ^ (1 / 2 + ε) :=
  ((DirichletCharacter.quasiRiemannHypothesis_half_iff_riemannHypothesis χ).mpr
    hRH).exists_norm_moebius_mul_sum_le hχ le_rfl (by norm_num) hε

end DirichletCharacter
