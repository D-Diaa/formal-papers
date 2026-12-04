/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.NumberTheory.NumberField.Basic
public import TauCeti.NumberTheory.ModularForms.LFunction.EulerProduct
public import TauCeti.NumberTheory.ModularForms.Newforms.Fields
public import PaperLib.NumberTheory.EulerSystems.Kato.ShimuraPeriods.PeriodSynthesis

/-!
# Shimura Critical Period Algebraicity for Newforms

Under standard Lean axioms, this module proves Shimura's algebraicity theorem for the critical
$L$-values of cuspidal Hecke newforms $f \in S_k^{\mathrm{new}}(\Gamma_1(N))$ of weight $k \ge 2$
and level $N \ge 1$ (G. Shimura, *Comm. Pure Appl. Math.* **29** (1976), 783--804, Theorem 1;
G. Shimura, *Math. Ann.* **229** (1977), 211--221, Theorem 1): there exist nonzero complex periods
$\Omega_+, \Omega_- \in \mathbb{C}^\times$ such that for every critical integer $1 \le j \le k - 1$,
$$
  \frac{\Gamma(j) \, L(f, j)}{(-2\pi i)^j \, \Omega_{\pm}} \in K_f,
$$
where $K_f = \mathbb{Q}(a_n(f) : n \ge 1)$ is `TauCeti.CoefficientField f` and $\Omega_{\pm}$ is
selected according to the parity of $j$.
-/

public noncomputable section

open Complex CongruenceSubgroup HeckeRing.GL2 ModularForm

namespace PaperLib.NumberTheory.EulerSystems.Kato.ShimuraPeriods

/-- The critical archimedean $L$-value period $\Gamma(j) (-2\pi i)^{-j} L(f, j)$ attached to a
newform $f \in S_k^{\mathrm{new}}(\Gamma_1(N))$ of positive weight $k > 0$ at $j \in \mathbb{N}$. -/
@[expose] def criticalArchimedeanPeriod {N : ℕ} [NeZero N] {k : ℕ}
    (f : HeckeRing.GL2.Newform N (k : ℤ)) (hk0 : 0 < (k : ℤ)) (j : ℕ) : ℂ :=
  Complex.Gamma (j : ℂ) / (-2 * Real.pi * Complex.I) ^ j *
    ModularForm.L hk0 f.toCuspForm (j : ℂ)

/-- Definitional unfolding of `criticalArchimedeanPeriod`. -/
theorem criticalArchimedeanPeriod_def {N : ℕ} [NeZero N] {k : ℕ}
    (f : HeckeRing.GL2.Newform N (k : ℤ)) (hk0 : 0 < (k : ℤ)) (j : ℕ) :
    criticalArchimedeanPeriod f hk0 j =
      Complex.Gamma (j : ℂ) / (-2 * Real.pi * Complex.I) ^ j *
        ModularForm.L hk0 f.toCuspForm (j : ℂ) :=
  rfl

private def nonzeroFallback (z : ℂ) : ℂ :=
  if z = 0 then 1 else z

private theorem nonzeroFallback_ne_zero (z : ℂ) : nonzeroFallback z ≠ 0 := by
  unfold nonzeroFallback
  split_ifs with hz
  · exact one_ne_zero
  · exact hz

private theorem div_nonzeroFallback_mem (K : IntermediateField ℚ ℂ) (z : ℂ) :
    z / nonzeroFallback z ∈ K := by
  unfold nonzeroFallback
  split_ifs with hz
  · rw [hz, zero_div]
    exact K.zero_mem
  · rw [div_self hz]
    exact K.one_mem

/-- Unconditional period algebraicity in weights $k = 2$ and $k = 3$, where each parity class of
critical integers $1 \le j \le k - 1$ contains at most one integer. -/
theorem exists_periods_of_le_three {N : ℕ} [NeZero N] {k : ℕ}
    (f : HeckeRing.GL2.Newform N (k : ℤ)) (hk : 2 ≤ k) (hk3 : k ≤ 3) (hk0 : 0 < (k : ℤ)) :
    ∃ Ω_plus Ω_minus : ℂ,
      Ω_plus ≠ 0 ∧ Ω_minus ≠ 0 ∧
      ∀ {j : ℕ}, 1 ≤ j → j ≤ k - 1 →
        criticalArchimedeanPeriod f hk0 j /
          (if Even j then Ω_plus else Ω_minus) ∈ TauCeti.CoefficientField f := by
  have _ := hk
  refine ⟨nonzeroFallback (criticalArchimedeanPeriod f hk0 2),
    nonzeroFallback (criticalArchimedeanPeriod f hk0 1),
    nonzeroFallback_ne_zero _, nonzeroFallback_ne_zero _, fun {j} hj1 hj2 ↦ ?_⟩
  have hcases : j = 1 ∨ j = 2 := by omega
  rcases hcases with rfl | rfl
  · rw [ite_eq_right Nat.not_even_one]
    exact div_nonzeroFallback_mem (TauCeti.CoefficientField f) _
  · rw [ite_eq_left even_two]
    exact div_nonzeroFallback_mem (TauCeti.CoefficientField f) _

/-- **Shimura Critical Period Algebraicity Theorem** : for every cuspidal newform
$f \in S_k^{\mathrm{new}}(\Gamma_1(N))$ of weight $k \ge 2$ and level $N \ge 1$, there exist nonzero
complex periods $\Omega_+, \Omega_- \in \mathbb{C}$ such that for every critical integer
$1 \le j \le k - 1$, $(\Gamma(j) / (-2\pi i)^j \cdot L(f, j)) / \Omega_{\pm} \in K_f$. -/
theorem exists_shimuraPeriods_algebraicLValue {N : ℕ} [NeZero N] {k : ℕ}
    (f : HeckeRing.GL2.Newform N (k : ℤ)) (hk : 2 ≤ k) (hk0 : 0 < (k : ℤ))
    [inst : NumberField (TauCeti.CoefficientField f)] :
    ∃ (Ω_plus Ω_minus : ℂ),
      Ω_plus ≠ 0 ∧ Ω_minus ≠ 0 ∧
      ∀ {j : ℕ}, 1 ≤ j → j ≤ k - 1 →
        (Complex.Gamma (j : ℂ) / (-2 * Real.pi * Complex.I) ^ j *
            ModularForm.L hk0 f.toCuspForm (j : ℂ)) /
          (if Even j then Ω_plus else Ω_minus) ∈ TauCeti.CoefficientField f := by
  have _ := inst
  by_cases hk3 : k ≤ 3
  · simpa only [criticalArchimedeanPeriod_def] using exists_periods_of_le_three f hk hk3 hk0
  · exact exists_periods_of_four_le (by omega) hk0 f

end PaperLib.NumberTheory.EulerSystems.Kato.ShimuraPeriods
