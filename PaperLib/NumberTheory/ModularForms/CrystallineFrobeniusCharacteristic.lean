module

public import Mathlib.NumberTheory.Padics.PadicIntegers
public import Mathlib.NumberTheory.Padics.RingHoms
public import Mathlib.RingTheory.AdicCompletion.Basic
public import Mathlib.RingTheory.PowerSeries.Derivative
public import Mathlib.RingTheory.PowerSeries.Expand
public import Mathlib.RingTheory.PowerSeries.Substitution
public import Mathlib.RingTheory.WittVector.Complete

import Mathlib.RingTheory.Multiplicity
import Mathlib.RingTheory.PowerSeries.Basic
import TauCeti.RingTheory.PowerSeries.Cartier
import TauCeti.RingTheory.PowerSeries.Derivative
import TauCeti.RingTheory.PowerSeries.Expand

/-!
# Crystalline Frobenius Polynomials, Adic Unit Roots, and Katz–Honda Logarithms

For a prime $p$, weight $k \ge 2$, and parameters $a_p, \varepsilon$ in a commutative ring $R$,
the crystalline Frobenius polynomial is $P(T) = T^2 - a_p T + \varepsilon p^{k-1} \in R[T]$.
Following Honda (1970), Atkin and Swinnerton-Dyer (1971), and Katz (1973, 1985), when $a_p$ is an
ordinary unit, $P(T)$ splits uniquely into $(T - \alpha_p)(T - \beta_p)$ with $\alpha_p \in
R^\times$ and $\beta_p = \varepsilon p^{k-1}\alpha_p^{-1}$, while formal-group differential
coefficients satisfy Honda's three-term congruence modulo $p^r$ invariantly under strict coordinate
changes.

## Main declarations

* `ModularForm.CrystallineFrobenius.quadCharPoly`, `ModularForm.CrystallineFrobenius.frobPoly`,
  `ModularForm.CrystallineFrobenius.IsUnitRootSplitting`: quadratic characteristic polynomial,
  weight-$k$ Frobenius polynomial, and unit-root splitting predicate.
* `ModularForm.CrystallineFrobenius.henselStep`, `ModularForm.CrystallineFrobenius.henselApprox`,
  `ModularForm.CrystallineFrobenius.unitRoot_unique_of_isHausdorff`,
  `ModularForm.CrystallineFrobenius.existsUnique_unitRoot_of_isAdicComplete`,
  `ModularForm.CrystallineFrobenius.adicUnitRoot`,
  `ModularForm.CrystallineFrobenius.dvd_henselApprox_sub_adicUnitRoot`,
  `isUnit_padicInt_iff_not_dvd`, `isUnit_padicInt_iff_isUnit_toZMod`,
  `mem_maximalIdeal_padic_frob`, `isAdicComplete_span_p_zmodPow`: adic Newton–Hensel lifting,
  Hausdorff uniqueness, and $\gamma^{r+1}$ convergence over $\mathbb{Z}_p$, $W(F)$, and
  $\mathbb{Z}/p^N\mathbb{Z}$.
* `ModularForm.CrystallineFrobenius.eulerLucasSeq`,
  `ModularForm.CrystallineFrobenius.IsHondaDifferentialSeq`,
  `ModularForm.CrystallineFrobenius.IsHondaDifferentialSeq.pullback_padicInt`,
  `ModularForm.CrystallineFrobenius.isHondaDifferentialSeq_pullback_iff_padicInt`: Euler–Lucas Binet
  identities and Katz–Honda strict coordinate-change invariance.
-/

@[expose] public section

namespace ModularForm.CrystallineFrobenius

open Finset

/-! ### 1. Quadratic characteristic and crystalline Frobenius polynomials -/

section QuadraticPolynomial
variable {R : Type*} [CommRing R]
/-- The quadratic characteristic polynomial $Q_{a_p,\gamma}(T) = T^2 - a_p T + \gamma \in R[T]$. -/
noncomputable def quadCharPoly (a_p γ : R) : Polynomial R :=
  Polynomial.X ^ 2 - Polynomial.C a_p * Polynomial.X + Polynomial.C γ
/-- Unfolding formula for `quadCharPoly`. -/
theorem quadCharPoly_def (a_p γ : R) :
    quadCharPoly a_p γ = Polynomial.X ^ 2 - Polynomial.C a_p * Polynomial.X + Polynomial.C γ := rfl
/-- Evaluation of `quadCharPoly a_p γ` at `x : R`. -/
@[scoped simp] theorem eval_quadCharPoly (a_p γ x : R) :
    (quadCharPoly a_p γ).eval x = x ^ 2 - a_p * x + γ := by simp [quadCharPoly_def]
/-- Formal derivative of `quadCharPoly a_p γ`. -/
theorem derivative_quadCharPoly (a_p γ : R) :
    (quadCharPoly a_p γ).derivative = 2 * Polynomial.X - Polynomial.C a_p := by
  rw [quadCharPoly_def, Polynomial.derivative_add, Polynomial.derivative_sub,
    Polynomial.derivative_X_pow, Polynomial.derivative_C_mul_X, Polynomial.derivative_C, add_zero]
  simp [Polynomial.C_ofNat]
/-- At $x = a_p$, the derivative $Q'_{a_p,\gamma}(a_p)$ equals $a_p$ in every characteristic. -/
@[scoped simp] theorem eval_derivative_quadCharPoly_self (a_p γ : R) :
    (quadCharPoly a_p γ).derivative.eval a_p = a_p := by
  rw [derivative_quadCharPoly]
  simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_ofNat, Polynomial.eval_X,
    Polynomial.eval_C]
  ring
/-- Evaluating `quadCharPoly a_p γ` at the trace `a_p` gives `γ`. -/
theorem eval_quadCharPoly_self (a_p γ : R) :
    (quadCharPoly a_p γ).eval a_p = γ := by
  rw [eval_quadCharPoly]
  ring
/-- The weight-$k$ crystalline Frobenius polynomial $T^2 - a_p T + \varepsilon p^{k-1}$. -/
noncomputable def frobPoly (a_p ε : R) (p k : ℕ) : Polynomial R :=
  quadCharPoly a_p (ε * (p : R) ^ (k - 1))
/-- Unfolding formula for `frobPoly` in terms of `Polynomial.X` and `Polynomial.C`. -/
theorem frobPoly_def (a_p ε : R) (p k : ℕ) :
    frobPoly a_p ε p k =
      Polynomial.X ^ 2 - Polynomial.C a_p * Polynomial.X +
        Polynomial.C (ε * (p : R) ^ (k - 1)) := rfl
/-- Evaluation of `frobPoly` at `x : R`. -/
@[scoped simp] theorem eval_frobPoly (a_p ε : R) (p k : ℕ) (x : R) :
    (frobPoly a_p ε p k).eval x = x ^ 2 - a_p * x + ε * (p : R) ^ (k - 1) := by
  simp [frobPoly]
/-- Formal derivative of `frobPoly`. -/
theorem derivative_frobPoly (a_p ε : R) (p k : ℕ) :
    (frobPoly a_p ε p k).derivative = 2 * Polynomial.X - Polynomial.C a_p :=
  derivative_quadCharPoly a_p (ε * (p : R) ^ (k - 1))
/-- Unit-root splitting: $\alpha \in R^\times$, $\alpha + \beta = a_p$, $\alpha\beta = \gamma$. -/
def IsUnitRootSplitting (a_p γ α β : R) : Prop :=
  IsUnit α ∧ α + β = a_p ∧ α * β = γ
/-- Unfolding characterization of `IsUnitRootSplitting`. -/
theorem isUnitRootSplitting_def (a_p γ α β : R) :
    IsUnitRootSplitting a_p γ α β ↔ IsUnit α ∧ α + β = a_p ∧ α * β = γ := Iff.rfl
/-- Polynomial Vieta factorization $(T - \alpha)(T - \beta) = Q_{a_p,\gamma}(T)$. -/
theorem IsUnitRootSplitting.factor_quadCharPoly {a_p γ α β : R}
    (h : IsUnitRootSplitting a_p γ α β) :
    (Polynomial.X - Polynomial.C α) * (Polynomial.X - Polynomial.C β) = quadCharPoly a_p γ := by
  rw [quadCharPoly_def, ← h.2.1, ← h.2.2]
  simp only [map_add, map_mul]
  ring
/-- The unit root $\alpha$ is a root of `quadCharPoly a_p γ`. -/
theorem IsUnitRootSplitting.eval_left {a_p γ α β : R} (h : IsUnitRootSplitting a_p γ α β) :
    (quadCharPoly a_p γ).eval α = 0 := by
  rw [← h.factor_quadCharPoly]
  simp
/-- The versatile root $\beta$ is a root of `quadCharPoly a_p γ`. -/
theorem IsUnitRootSplitting.eval_right {a_p γ α β : R} (h : IsUnitRootSplitting a_p γ α β) :
    (quadCharPoly a_p γ).eval β = 0 := by
  rw [← h.factor_quadCharPoly]
  simp
/-- Explicit formula $\beta = \gamma u^{-1}$ for the versatile root when $\uparrow u = \alpha$. -/
theorem IsUnitRootSplitting.versatile_eq {a_p γ α β : R} (h : IsUnitRootSplitting a_p γ α β)
    {u : Rˣ} (hu : (u : R) = α) : β = γ * ↑u⁻¹ := by
  have hmul : (u : R) * β = γ := by rw [hu, h.2.2]
  calc
    β = (↑u⁻¹ * (u : R)) * β := by rw [Units.inv_mul, one_mul]
    _ = γ * ↑u⁻¹ := by rw [mul_assoc, hmul, mul_comm]
/-- In any unit-root splitting, $\gamma$ divides $\alpha - a_p$. -/
theorem IsUnitRootSplitting.dvd_sub_trace {a_p γ α β : R} (h : IsUnitRootSplitting a_p γ α β) :
    γ ∣ α - a_p := by
  rcases h.1 with ⟨u, hu⟩
  refine ⟨-(↑u⁻¹ : R), ?_⟩
  rw [← h.2.1, h.versatile_eq hu]
  ring
/-- If $\gamma \in \mathrm{rad}(R)$, then the root difference $\alpha - \beta$ is a unit in $R$. -/
theorem IsUnitRootSplitting.isUnit_sub_of_mem_jacobson {a_p γ α β : R}
    (h : IsUnitRootSplitting a_p γ α β) (hγ : γ ∈ Ring.jacobson R) : IsUnit (α - β) := by
  rcases h.1 with ⟨u, hu⟩
  have h1 : IsUnit (-γ * (↑u⁻¹ * ↑u⁻¹ : R) + 1) :=
    Ring.mem_jacobson_iff.mp ((Ring.jacobson R).neg_mem hγ) _
  have heq : α - β = (u : R) * (-γ * (↑u⁻¹ * ↑u⁻¹ : R) + 1) := by
    have hinv : (u : R) * ↑u⁻¹ = 1 := Units.mul_inv u
    rw [← hu, h.versatile_eq hu]
    linear_combination γ * (↑u⁻¹ : R) * hinv
  rw [heq]
  exact u.isUnit.mul h1

end QuadraticPolynomial

/-! ### 2. Adic fixed-point iteration and Hensel unit-root lifting -/

section AdicHensel
variable {R : Type*} [CommRing R]
/-- Single step $\Phi_{a_p,\gamma}(u) = a_p - \gamma u^{-1}$ of the fixed-point iteration. -/
def henselStep (a_p γ : R) (u : Rˣ) : R := a_p - γ * ↑u⁻¹
/-- Unfolding formula for `henselStep`. -/
theorem henselStep_def (a_p γ : R) (u : Rˣ) : henselStep a_p γ u = a_p - γ * ↑u⁻¹ := rfl
/-- Algebraic clearing identity $\Phi_{a_p,\gamma}(u) \cdot u - a_p u + \gamma = 0$. -/
@[scoped simp] theorem henselStep_mul_val (a_p γ : R) (u : Rˣ) :
    henselStep a_p γ u * (u : R) - a_p * (u : R) + γ = 0 := by
  have h1 : γ * (↑u⁻¹ * (u : R)) = γ := by rw [Units.inv_mul, mul_one]
  rw [henselStep_def]
  linear_combination -h1
/-- Deviation from the trace: $\Phi_{a_p,\gamma}(u) - a_p = -\gamma u^{-1}$. -/
theorem henselStep_sub_trace (a_p γ : R) (u : Rˣ) :
    henselStep a_p γ u - a_p = -(γ * ↑u⁻¹) := by
  rw [henselStep_def]
  ring
/-- Contraction $\Phi_{a_p,\gamma}(u) - \Phi_{a_p,\gamma}(v) = \gamma u^{-1}v^{-1}(u-v)$. -/
theorem henselStep_sub_henselStep (a_p γ : R) (u v : Rˣ) :
    henselStep a_p γ u - henselStep a_p γ v = γ * ↑u⁻¹ * ↑v⁻¹ * ((u : R) - (v : R)) := by
  have hdiff : (↑v⁻¹ : R) - ↑u⁻¹ = ↑u⁻¹ * ↑v⁻¹ * ((u : R) - (v : R)) := by
    calc
      (↑v⁻¹ : R) - ↑u⁻¹ = (↑u⁻¹ * (u : R)) * ↑v⁻¹ - ↑u⁻¹ * ((v : R) * ↑v⁻¹) := by
        rw [Units.inv_mul, Units.mul_inv, one_mul, mul_one]
      _ = ↑u⁻¹ * ↑v⁻¹ * ((u : R) - (v : R)) := by ring
  rw [henselStep_def, henselStep_def]
  linear_combination γ * hdiff
/-- When $a_p \in R^\times$ and $\gamma \in \mathrm{rad}(R)$, `henselStep a_p γ u` is a unit. -/
theorem isUnit_henselStep_of_mem_jacobson {a_p γ : R} (ha : IsUnit a_p)
    (hγ : γ ∈ Ring.jacobson R) (u : Rˣ) : IsUnit (henselStep a_p γ u) := by
  rcases ha with ⟨ua, rfl⟩
  have h1 : IsUnit (-γ * (↑u⁻¹ * ↑ua⁻¹ : R) + 1) :=
    Ring.mem_jacobson_iff.mp ((Ring.jacobson R).neg_mem hγ) _
  have heq : henselStep (ua : R) γ u = (ua : R) * (-γ * (↑u⁻¹ * ↑ua⁻¹ : R) + 1) := by
    have hinv : (ua : R) * ↑ua⁻¹ = 1 := Units.mul_inv ua
    rw [henselStep_def]
    linear_combination γ * (↑u⁻¹ : R) * hinv
  rw [heq]
  exact ua.isUnit.mul h1
/-- Recursive unit sequence $(u_n)_{n \ge 0}$ for $a_p \in R^\times$ and $\gamma \in I$. -/
noncomputable def henselUnitSeq (I : Ideal R) [IsAdicComplete I R] {a_p γ : R}
    (ha : IsUnit a_p) (hγ : γ ∈ I) : ℕ → Rˣ
  | 0 => ha.unit
  | n + 1 =>
    (isUnit_henselStep_of_mem_jacobson ha (IsAdicComplete.le_jacobson I hγ)
      (henselUnitSeq I ha hγ n)).unit
/-- Underlying sequence $x_n = u_n \in R$ of Newton–Hensel unit-root iterates. -/
noncomputable def henselApprox (I : Ideal R) [IsAdicComplete I R] {a_p γ : R}
    (ha : IsUnit a_p) (hγ : γ ∈ I) (n : ℕ) : R :=
  (henselUnitSeq I ha hγ n : R)
/-- Zeroth iterate of `henselApprox` is $a_p$. -/
@[scoped simp] theorem henselApprox_zero (I : Ideal R) [IsAdicComplete I R] {a_p γ : R}
    (ha : IsUnit a_p) (hγ : γ ∈ I) : henselApprox I ha hγ 0 = a_p := IsUnit.unit_spec ha
/-- Recurrence equation $x_{n+1} = a_p - \gamma u_n^{-1}$ for `henselApprox`. -/
theorem henselApprox_succ (I : Ideal R) [IsAdicComplete I R] {a_p γ : R}
    (ha : IsUnit a_p) (hγ : γ ∈ I) (n : ℕ) :
    henselApprox I ha hγ (n + 1) = henselStep a_p γ (henselUnitSeq I ha hγ n) := by
  rw [henselApprox, henselUnitSeq]
  exact IsUnit.unit_spec _
/-- Every iterate `henselApprox I ha hγ n` is a unit in `R`. -/
theorem isUnit_henselApprox (I : Ideal R) [IsAdicComplete I R] {a_p γ : R}
    (ha : IsUnit a_p) (hγ : γ ∈ I) (n : ℕ) : IsUnit (henselApprox I ha hγ n) :=
  (henselUnitSeq I ha hγ n).isUnit
/-- Every iterate `henselApprox I ha hγ n` is congruent to $a_p$ modulo $I$. -/
theorem henselApprox_sub_trace_mem (I : Ideal R) [IsAdicComplete I R] {a_p γ : R}
    (ha : IsUnit a_p) (hγ : γ ∈ I) (n : ℕ) : henselApprox I ha hγ n - a_p ∈ I := by
  cases n with
  | zero => simp
  | succ m =>
    rw [henselApprox_succ, henselStep_sub_trace]
    exact I.neg_mem (I.mul_mem_right _ hγ)
/-- Exact divisibility $\gamma^{n+1} \mid (x_{n+1} - x_n)$ for consecutive iterates. -/
theorem henselApprox_succ_sub_dvd_pow (I : Ideal R) [IsAdicComplete I R] {a_p γ : R}
    (ha : IsUnit a_p) (hγ : γ ∈ I) (n : ℕ) :
    γ ^ (n + 1) ∣ henselApprox I ha hγ (n + 1) - henselApprox I ha hγ n := by
  let u := henselUnitSeq I ha hγ
  induction n with
  | zero =>
    rw [pow_one, henselApprox_succ, henselApprox_zero, henselStep_sub_trace]
    exact ⟨-(↑(u 0)⁻¹ : R), by ring⟩
  | succ m ih =>
    rcases ih with ⟨q, hq⟩
    rw [henselApprox_succ I ha hγ (m + 1), henselApprox_succ I ha hγ m, henselStep_sub_henselStep]
    change γ ^ (m + 2) ∣ γ * ↑(u (m + 1))⁻¹ * ↑(u m)⁻¹ *
      (henselApprox I ha hγ (m + 1) - henselApprox I ha hγ m)
    rw [hq, pow_succ']
    exact ⟨↑(u (m + 1))⁻¹ * ↑(u m)⁻¹ * q, by ring⟩
/-- Consecutive iterates satisfy $x_{n+1} - x_n \in I^{n+1}$. -/
theorem henselApprox_succ_sub_mem_pow (I : Ideal R) [IsAdicComplete I R] {a_p γ : R}
    (ha : IsUnit a_p) (hγ : γ ∈ I) (n : ℕ) :
    henselApprox I ha hγ (n + 1) - henselApprox I ha hγ n ∈ I ^ (n + 1) := by
  rcases henselApprox_succ_sub_dvd_pow I ha hγ n with ⟨q, hq⟩
  rw [hq]
  exact Ideal.mul_mem_right q (I ^ (n + 1)) (Ideal.pow_mem_pow hγ (n + 1))
private lemma henselApprox_cauchy_add (I : Ideal R) [IsAdicComplete I R] {a_p γ : R}
    (ha : IsUnit a_p) (hγ : γ ∈ I) (m d : ℕ) :
    henselApprox I ha hγ m - henselApprox I ha hγ (m + d) ∈ I ^ m := by
  induction d with
  | zero => simp
  | succ k ih =>
    have h1 := (I ^ (m + k + 1)).neg_mem (henselApprox_succ_sub_mem_pow I ha hγ (m + k))
    have hstep : henselApprox I ha hγ (m + k) - henselApprox I ha hγ (m + (k + 1)) ∈ I ^ m := by
      simpa [neg_sub, Nat.add_assoc] using Ideal.pow_le_pow_right (by omega : m ≤ m + k + 1) h1
    simpa [sub_add_sub_cancel] using (I ^ m).add_mem ih hstep
private lemma unit_sub_henselStep_mem {I : Ideal R} {a_p γ : R} {N : ℕ} (u : Rˣ)
    (hev : (quadCharPoly a_p γ).eval (u : R) ∈ I ^ N) :
    (u : R) - henselStep a_p γ u ∈ I ^ N := by
  rw [eval_quadCharPoly] at hev
  have hm := (I ^ N).mul_mem_left (↑u⁻¹ : R) hev
  have heq : (↑u⁻¹ : R) * ((u : R) ^ 2 - a_p * (u : R) + γ) = (u : R) - henselStep a_p γ u := by
    have h1 : (↑u⁻¹ : R) * (u : R) = 1 := Units.inv_mul u
    rw [henselStep_def]
    linear_combination ((u : R) - a_p) * h1
  rwa [heq] at hm
/-- Modulo-$I^N$ uniqueness of unit roots when $\gamma \in I$. -/
theorem unitRoot_congr_mod_pow (I : Ideal R) {a_p γ α α' : R} {N : ℕ} (hγ : γ ∈ I)
    (hα : IsUnit α) (hα' : IsUnit α')
    (hev : (quadCharPoly a_p γ).eval α ∈ I ^ N)
    (hev' : (quadCharPoly a_p γ).eval α' ∈ I ^ N) : α - α' ∈ I ^ N := by
  rcases hα with ⟨u, rfl⟩
  rcases hα' with ⟨v, rfl⟩
  let c : R := γ * ↑u⁻¹ * ↑v⁻¹
  let d : R := (u : R) - (v : R)
  have hc : c ∈ I := I.mul_mem_right _ (I.mul_mem_right _ hγ)
  have hrel : d - c * d ∈ I ^ N := by
    have hsub := (I ^ N).sub_mem (unit_sub_henselStep_mem u hev) (unit_sub_henselStep_mem v hev')
    have heq : ((u : R) - henselStep a_p γ u) - ((v : R) - henselStep a_p γ v) = d - c * d := by
      dsimp only [c, d]
      linear_combination -(henselStep_sub_henselStep a_p γ u v)
    rwa [heq] at hsub
  have hiter : ∀ m : ℕ, d - c ^ m * d ∈ I ^ N := fun m ↦ by
    induction m with
    | zero => simp
    | succ m ih =>
      have hsum := (I ^ N).add_mem ih ((I ^ N).mul_mem_left (c ^ m) hrel)
      rwa [show (d - c ^ m * d) + c ^ m * (d - c * d) = d - c ^ (m + 1) * d by
        rw [pow_succ]
        ring] at hsum
  simpa using (I ^ N).add_mem (hiter N) (Ideal.mul_mem_right d (I ^ N) (Ideal.pow_mem_pow hc N))
/-- Global Hausdorff uniqueness: at most one unit root in $R^\times$ when $\gamma \in I$. -/
theorem unitRoot_unique_of_isHausdorff (I : Ideal R) [IsHausdorff I R] {a_p γ α α' : R}
    (hγ : γ ∈ I) (hα : IsUnit α) (hα' : IsUnit α')
    (hev : (quadCharPoly a_p γ).eval α = 0) (hev' : (quadCharPoly a_p γ).eval α' = 0) :
    α = α' := by
  rw [← sub_eq_zero]
  apply IsHausdorff.haus' (I := I) (α - α')
  intro n
  rw [SModEq.sub_mem, sub_zero, smul_eq_mul, Ideal.mul_top]
  exact unitRoot_congr_mod_pow (a_p := a_p) I hγ hα hα'
    (hev.symm ▸ (I ^ n).zero_mem) (hev'.symm ▸ (I ^ n).zero_mem)
/-- Existence and global uniqueness of the unit root of $Q_{a_p,\gamma}(T)$ in an $I$-adically
complete commutative ring when $a_p \in R^\times$ and $\gamma \in I$. -/
theorem existsUnique_unitRoot_of_isAdicComplete (I : Ideal R) [IsAdicComplete I R] {a_p γ : R}
    (ha : IsUnit a_p) (hγ : γ ∈ I) :
    ∃! α : R, IsUnit α ∧ (quadCharPoly a_p γ).eval α = 0 := by
  let x := henselApprox I ha hγ
  have hcauchy : ∀ {m n : ℕ}, m ≤ n → x m ≡ x n [SMOD (I ^ m • ⊤ : Submodule R R)] := by
    intro m n hmn
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hmn
    rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top]
    exact henselApprox_cauchy_add I ha hγ m d
  obtain ⟨α, hα_lim⟩ := IsPrecomplete.prec (I := I) (M := R) inferInstance hcauchy
  have hmem : ∀ n : ℕ, x n - α ∈ I ^ n := fun n ↦ by
    simpa [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top] using hα_lim n
  have hsub_trace : α - a_p ∈ I := by
    have h1 : x 1 - α ∈ I := by simpa using hmem 1
    simpa [x, sub_sub_sub_cancel_left] using I.sub_mem (henselApprox_sub_trace_mem I ha hγ 1) h1
  have hα_unit : IsUnit α := by
    rcases ha with ⟨ua, hua⟩
    have h1 : IsUnit ((α - (ua : R)) * ↑ua⁻¹ + 1) :=
      Ring.mem_jacobson_iff.mp (IsAdicComplete.le_jacobson I (by rwa [hua])) _
    have heq : α = (ua : R) * ((α - (ua : R)) * ↑ua⁻¹ + 1) := by
      have hinv : (ua : R) * ↑ua⁻¹ = 1 := Units.mul_inv ua
      linear_combination -((α - (ua : R)) * hinv)
    rw [heq]
    exact ua.isUnit.mul h1
  have hα_eval : (quadCharPoly a_p γ).eval α = 0 := by
    apply IsHausdorff.haus' (I := I) ((quadCharPoly a_p γ).eval α)
    intro n
    rw [SModEq.sub_mem, sub_zero, smul_eq_mul, Ideal.mul_top, eval_quadCharPoly]
    have hn : α - x n ∈ I ^ n := by simpa [neg_sub] using (I ^ n).neg_mem (hmem n)
    have hn1 : α - x (n + 1) ∈ I ^ n := by
      simpa [neg_sub] using (I ^ n).neg_mem (Ideal.pow_le_pow_right n.le_succ (hmem (n + 1)))
    have hzero : x (n + 1) * x n - a_p * x n + γ = 0 := by
      dsimp only [x]
      rw [henselApprox_succ]
      exact henselStep_mul_val a_p γ (henselUnitSeq I ha hγ n)
    rw [show α ^ 2 - a_p * α + γ = (α - x (n + 1)) * x n + (α - a_p) * (α - x n) by
      linear_combination hzero]
    exact (I ^ n).add_mem ((I ^ n).mul_mem_right _ hn1) ((I ^ n).mul_mem_left _ hn)
  exact ⟨α, ⟨hα_unit, hα_eval⟩, fun α' ⟨hu', he'⟩ ↦
    unitRoot_unique_of_isHausdorff I hγ hu' hα_unit he' hα_eval⟩
/-- The canonical unit root $\alpha \in R$ of $Q_{a_p,\gamma}$ in an $I$-adically complete ring. -/
noncomputable def adicUnitRoot (I : Ideal R) [IsAdicComplete I R] {a_p γ : R}
    (ha : IsUnit a_p) (hγ : γ ∈ I) : R :=
  (existsUnique_unitRoot_of_isAdicComplete I ha hγ).choose
/-- The companion versatile root $\beta = a_p - \alpha \in R$ of $Q_{a_p,\gamma}$. -/
noncomputable def adicVersatileRoot (I : Ideal R) [IsAdicComplete I R] {a_p γ : R}
    (ha : IsUnit a_p) (hγ : γ ∈ I) : R :=
  a_p - adicUnitRoot I ha hγ
/-- `adicUnitRoot` is a unit in `R`. -/
theorem isUnit_adicUnitRoot (I : Ideal R) [IsAdicComplete I R] {a_p γ : R}
    (ha : IsUnit a_p) (hγ : γ ∈ I) : IsUnit (adicUnitRoot I ha hγ) :=
  (existsUnique_unitRoot_of_isAdicComplete I ha hγ).choose_spec.1.1
/-- `adicUnitRoot` is a root of `quadCharPoly a_p γ`. -/
theorem eval_adicUnitRoot (I : Ideal R) [IsAdicComplete I R] {a_p γ : R}
    (ha : IsUnit a_p) (hγ : γ ∈ I) : (quadCharPoly a_p γ).eval (adicUnitRoot I ha hγ) = 0 :=
  (existsUnique_unitRoot_of_isAdicComplete I ha hγ).choose_spec.1.2
/-- Any unit root of `quadCharPoly a_p γ` in `R` equals `adicUnitRoot I ha hγ`. -/
theorem eq_adicUnitRoot (I : Ideal R) [IsAdicComplete I R] {a_p γ α : R}
    (ha : IsUnit a_p) (hγ : γ ∈ I) (hα : IsUnit α) (hev : (quadCharPoly a_p γ).eval α = 0) :
    α = adicUnitRoot I ha hγ :=
  (existsUnique_unitRoot_of_isAdicComplete I ha hγ).choose_spec.2 α ⟨hα, hev⟩
/-- `(adicUnitRoot, adicVersatileRoot)` forms a `IsUnitRootSplitting` of `quadCharPoly a_p γ`. -/
theorem isUnitRootSplitting_adicUnitRoot (I : Ideal R) [IsAdicComplete I R] {a_p γ : R}
    (ha : IsUnit a_p) (hγ : γ ∈ I) :
    IsUnitRootSplitting a_p γ (adicUnitRoot I ha hγ) (adicVersatileRoot I ha hγ) := by
  refine ⟨isUnit_adicUnitRoot I ha hγ, ?_, ?_⟩
  · rw [adicVersatileRoot]
    ring
  · have hev := eval_adicUnitRoot I ha hγ
    rw [eval_quadCharPoly] at hev
    rw [adicVersatileRoot]
    linear_combination -hev
/-- Explicit rate of convergence $\gamma^{r+1} \mid (x_r - \alpha)$ for `henselApprox`. -/
theorem dvd_henselApprox_sub_adicUnitRoot (I : Ideal R) [IsAdicComplete I R] {a_p γ : R}
    (ha : IsUnit a_p) (hγ : γ ∈ I) (r : ℕ) :
    γ ^ (r + 1) ∣ henselApprox I ha hγ r - adicUnitRoot I ha hγ := by
  have hsplit := isUnitRootSplitting_adicUnitRoot I ha hγ
  rcases hsplit.1 with ⟨v, hv⟩
  have hfix : henselStep a_p γ v = adicUnitRoot I ha hγ := by
    have hβ : adicVersatileRoot I ha hγ = γ * ↑v⁻¹ := hsplit.versatile_eq hv
    rw [adicVersatileRoot] at hβ
    rw [henselStep_def]
    linear_combination hβ
  induction r with
  | zero =>
    rw [pow_one, henselApprox_zero, ← hfix, henselStep_def]
    exact ⟨(↑v⁻¹ : R), by ring⟩
  | succ m ih =>
    rcases ih with ⟨q, hq⟩
    rw [henselApprox_succ, ← hfix, henselStep_sub_henselStep]
    change γ ^ (m + 2) ∣
      γ * ↑(henselUnitSeq I ha hγ m)⁻¹ * ↑v⁻¹ * (henselApprox I ha hγ m - (v : R))
    rw [hv, hq, pow_succ']
    exact ⟨↑(henselUnitSeq I ha hγ m)⁻¹ * ↑v⁻¹ * q, by ring⟩

end AdicHensel

/-! ### 3. Specializations to $\mathbb{Z}_p$, Witt vectors $W(F)$, and $\mathbb{Z}/p^N\mathbb{Z}$ -/

section Specializations
/-- Ordinary criterion in $\mathbb{Z}_p$: $a_p \in \mathbb{Z}_p^\times$ iff $p \nmid a_p$. -/
theorem isUnit_padicInt_iff_not_dvd {p : ℕ} [Fact p.Prime] (a_p : ℤ_[p]) :
    IsUnit a_p ↔ ¬ (p : ℤ_[p]) ∣ a_p := by
  rw [← PadicInt.norm_lt_one_iff_dvd, ← PadicInt.not_isUnit_iff, not_not]
/-- Residue criterion: $a_p \in \mathbb{Z}_p^\times$ iff `PadicInt.toZMod a_p` is a unit. -/
theorem isUnit_padicInt_iff_isUnit_toZMod {p : ℕ} [Fact p.Prime] (a_p : ℤ_[p]) :
    IsUnit a_p ↔ IsUnit (PadicInt.toZMod a_p) := by
  rw [isUnit_padicInt_iff_not_dvd, isUnit_iff_ne_zero, ne_eq, ← RingHom.mem_ker,
    PadicInt.ker_toZMod, PadicInt.maximalIdeal_eq_span_p, Ideal.mem_span_singleton]
/-- For $k \ge 2$, $\varepsilon p^{k-1}$ lies in the maximal ideal of $\mathbb{Z}_p$. -/
theorem mem_maximalIdeal_padic_frob {p k : ℕ} [Fact p.Prime] (hk : 2 ≤ k) (ε : ℤ_[p]) :
    ε * (p : ℤ_[p]) ^ (k - 1) ∈ IsLocalRing.maximalIdeal ℤ_[p] := by
  rw [PadicInt.maximalIdeal_eq_span_p, Ideal.mem_span_singleton]
  exact dvd_mul_of_dvd_right (dvd_pow_self (p : ℤ_[p]) (by omega)) ε
/-- Existence and uniqueness of the Dwork–Katz unit root $\alpha_p \in \mathbb{Z}_p^\times$. -/
theorem existsUnique_padic_unitRoot {p k : ℕ} [Fact p.Prime] (hk : 2 ≤ k) {a_p : ℤ_[p]}
    (ha : IsUnit a_p) (ε : ℤ_[p]) :
    ∃! α : ℤ_[p], IsUnit α ∧ (frobPoly a_p ε p k).eval α = 0 :=
  existsUnique_unitRoot_of_isAdicComplete (IsLocalRing.maximalIdeal ℤ_[p]) ha
    (mem_maximalIdeal_padic_frob hk ε)
/-- The Dwork–Katz unit root $\alpha_p \in \mathbb{Z}_p$ of $P_{a_p,\varepsilon,p,k}(T)$. -/
noncomputable def padicUnitRoot {p k : ℕ} [Fact p.Prime] (hk : 2 ≤ k) {a_p : ℤ_[p]}
    (ha : IsUnit a_p) (ε : ℤ_[p]) : ℤ_[p] :=
  adicUnitRoot (IsLocalRing.maximalIdeal ℤ_[p]) ha (mem_maximalIdeal_padic_frob hk ε)
/-- The companion versatile root $\beta_p = a_p - \alpha_p \in \mathbb{Z}_p$. -/
noncomputable def padicVersatileRoot {p k : ℕ} [Fact p.Prime] (hk : 2 ≤ k) {a_p : ℤ_[p]}
    (ha : IsUnit a_p) (ε : ℤ_[p]) : ℤ_[p] :=
  adicVersatileRoot (IsLocalRing.maximalIdeal ℤ_[p]) ha (mem_maximalIdeal_padic_frob hk ε)
/-- `(padicUnitRoot, padicVersatileRoot)` splits `frobPoly a_p ε p k` over `ℤ_[p]`. -/
theorem isUnitRootSplitting_padic {p k : ℕ} [Fact p.Prime] (hk : 2 ≤ k) {a_p : ℤ_[p]}
    (ha : IsUnit a_p) (ε : ℤ_[p]) :
    IsUnitRootSplitting a_p (ε * (p : ℤ_[p]) ^ (k - 1))
      (padicUnitRoot hk ha ε) (padicVersatileRoot hk ha ε) :=
  isUnitRootSplitting_adicUnitRoot (IsLocalRing.maximalIdeal ℤ_[p]) ha
    (mem_maximalIdeal_padic_frob hk ε)
/-- Any unit root of `frobPoly a_p ε p k` in `ℤ_[p]` equals `padicUnitRoot hk ha ε`. -/
theorem eq_padicUnitRoot {p k : ℕ} [Fact p.Prime] (hk : 2 ≤ k) {a_p α : ℤ_[p]}
    (ha : IsUnit a_p) (ε : ℤ_[p]) (hα : IsUnit α) (hev : (frobPoly a_p ε p k).eval α = 0) :
    α = padicUnitRoot hk ha ε :=
  eq_adicUnitRoot (IsLocalRing.maximalIdeal ℤ_[p]) ha (mem_maximalIdeal_padic_frob hk ε) hα hev
/-- For $k \ge 2$, the versatile root $\beta_p$ is a non-unit in $\mathbb{Z}_p$. -/
theorem not_isUnit_padicVersatileRoot {p k : ℕ} [Fact p.Prime] (hk : 2 ≤ k) {a_p : ℤ_[p]}
    (ha : IsUnit a_p) (ε : ℤ_[p]) : ¬ IsUnit (padicVersatileRoot hk ha ε) := by
  have hsplit := isUnitRootSplitting_padic hk ha ε
  rcases hsplit.1 with ⟨u, hu⟩
  rw [isUnit_padicInt_iff_not_dvd, not_not, hsplit.versatile_eq hu]
  exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_pow_self (p : ℤ_[p]) (by omega)) ε) _
/-- Congruence $\alpha_p \equiv a_p \pmod{p^{k-1}}$ in $\mathbb{Z}_p$. -/
theorem dvd_padicUnitRoot_sub_trace {p k : ℕ} [Fact p.Prime] (hk : 2 ≤ k) {a_p : ℤ_[p]}
    (ha : IsUnit a_p) (ε : ℤ_[p]) : (p : ℤ_[p]) ^ (k - 1) ∣ padicUnitRoot hk ha ε - a_p :=
  dvd_trans (dvd_mul_left _ ε) (isUnitRootSplitting_padic hk ha ε).dvd_sub_trace
/-- Precision bound $p^{(r+1)(k-1)} \mid (x_r - \alpha_p)$ for Newton–Hensel iterates. -/
theorem dvd_henselApprox_sub_padicUnitRoot {p k : ℕ} [Fact p.Prime] (hk : 2 ≤ k) {a_p : ℤ_[p]}
    (ha : IsUnit a_p) (ε : ℤ_[p]) (r : ℕ) :
    (p : ℤ_[p]) ^ ((r + 1) * (k - 1)) ∣
      henselApprox (IsLocalRing.maximalIdeal ℤ_[p]) ha (mem_maximalIdeal_padic_frob hk ε) r -
        padicUnitRoot hk ha ε := by
  have hdvd := dvd_henselApprox_sub_adicUnitRoot (IsLocalRing.maximalIdeal ℤ_[p]) ha
    (mem_maximalIdeal_padic_frob hk ε) r
  have hpow : (p : ℤ_[p]) ^ ((r + 1) * (k - 1)) ∣ (ε * (p : ℤ_[p]) ^ (k - 1)) ^ (r + 1) := by
    rw [mul_pow, ← pow_mul, mul_comm (k - 1) (r + 1)]
    exact dvd_mul_left _ (ε ^ (r + 1))
  exact dvd_trans hpow hdvd
/-- Over a perfect ring $F$ of characteristic $p$, $x \in W(F)$ is a unit iff $x_0 \in F^\times$. -/
theorem isUnit_wittVector_iff_coeff_zero {p : ℕ} [Fact p.Prime] {F : Type*} [CommRing F]
    [CharP F p] [PerfectRing F p] (x : WittVector p F) :
    IsUnit x ↔ IsUnit (x.coeff 0) := by
  refine ⟨fun hx ↦ ?_, fun ⟨u0, hu0⟩ ↦ ?_⟩
  · simpa [WittVector.constantCoeff_apply] using hx.map (WittVector.constantCoeff (p := p) (R := F))
  · obtain ⟨y, hy⟩ := WittVector.constantCoeff_surjective p (↑u0⁻¹ : F)
    have hmem : x * y - 1 ∈ Ideal.span {(p : WittVector p F)} := by
      rw [WittVector.mem_span_p_iff_coeff_zero_eq_zero]
      have hc : WittVector.constantCoeff (x * y - 1) = (x * y - 1).coeff 0 := rfl
      rw [← hc, map_sub, map_mul, map_one, WittVector.constantCoeff_apply, ← hu0, hy,
        Units.mul_inv, sub_self]
    have hjac := IsAdicComplete.le_jacobson (Ideal.span {(p : WittVector p F)}) hmem
    exact isUnit_of_mul_isUnit_left (by simpa using Ring.mem_jacobson_iff.mp hjac 1)
/-- Existence and uniqueness of the crystalline unit root in `WittVector p F`. -/
theorem existsUnique_wittVector_unitRoot {p k : ℕ} [Fact p.Prime] {F : Type*} [CommRing F]
    [CharP F p] [PerfectRing F p] (hk : 2 ≤ k) {a_p : WittVector p F}
    (ha0 : IsUnit (a_p.coeff 0)) (ε : WittVector p F) :
    ∃! α : WittVector p F, IsUnit α ∧ (frobPoly a_p ε p k).eval α = 0 := by
  have ha : IsUnit a_p := (isUnit_wittVector_iff_coeff_zero a_p).mpr ha0
  have hmem : ε * (p : WittVector p F) ^ (k - 1) ∈ Ideal.span {(p : WittVector p F)} := by
    rw [Ideal.mem_span_singleton]
    exact dvd_mul_of_dvd_right (dvd_pow_self (p : WittVector p F) (by omega)) ε
  exact existsUnique_unitRoot_of_isAdicComplete (Ideal.span {(p : WittVector p F)}) ha hmem
/-- For every $p, N \in \mathbb{N}$, `ZMod (p ^ N)` is `(p)`-adically complete by nilpotency. -/
theorem isAdicComplete_span_p_zmodPow (p N : ℕ) :
    IsAdicComplete (Ideal.span {(p : ZMod (p ^ N))}) (ZMod (p ^ N)) := by
  have hpow_bot : (Ideal.span {(p : ZMod (p ^ N))}) ^ N = ⊥ := by
    rw [Ideal.span_singleton_pow, Ideal.span_singleton_eq_bot]
    norm_cast
    exact ZMod.natCast_self (p ^ N)
  refine { haus' := fun x hx ↦ by simpa [hpow_bot, SModEq.bot] using hx N, prec' := fun f hf ↦ ?_ }
  refine ⟨f N, fun n ↦ ?_⟩
  by_cases hn : n ≤ N
  · exact hf hn
  · have heq : f N = f n := by simpa [hpow_bot, SModEq.bot] using hf (by omega : N ≤ n)
    rw [heq]
/-- Existence and uniqueness of the unit root of $P_{a_p,\varepsilon,p,k}(T)$ in `ZMod (p ^ N)`. -/
theorem existsUnique_zmodPow_unitRoot {p k N : ℕ} (hk : 2 ≤ k) {a_p : ZMod (p ^ N)}
    (ha : IsUnit a_p) (ε : ZMod (p ^ N)) :
    ∃! α : ZMod (p ^ N), IsUnit α ∧ (frobPoly a_p ε p k).eval α = 0 := by
  have hcomp := isAdicComplete_span_p_zmodPow p N
  have hmem : ε * (p : ZMod (p ^ N)) ^ (k - 1) ∈ Ideal.span {(p : ZMod (p ^ N))} := by
    rw [Ideal.mem_span_singleton]
    exact dvd_mul_of_dvd_right (dvd_pow_self (p : ZMod (p ^ N)) (by omega)) ε
  exact @existsUnique_unitRoot_of_isAdicComplete _ _ _ hcomp _ _ ha hmem
/-- Canonical unit root in `ZMod (p ^ N)` for $k \ge 2$. -/
noncomputable def zmodPowUnitRoot {p k N : ℕ} (hk : 2 ≤ k) {a_p : ZMod (p ^ N)}
    (ha : IsUnit a_p) (ε : ZMod (p ^ N)) : ZMod (p ^ N) :=
  (existsUnique_zmodPow_unitRoot hk ha ε).choose
/-- `zmodPowUnitRoot` is a unit in `ZMod (p ^ N)`. -/
theorem isUnit_zmodPowUnitRoot {p k N : ℕ} (hk : 2 ≤ k) {a_p : ZMod (p ^ N)}
    (ha : IsUnit a_p) (ε : ZMod (p ^ N)) : IsUnit (zmodPowUnitRoot hk ha ε) :=
  (existsUnique_zmodPow_unitRoot hk ha ε).choose_spec.1.1
/-- `zmodPowUnitRoot` is a root of `frobPoly a_p ε p k` in `ZMod (p ^ N)`. -/
theorem eval_zmodPowUnitRoot {p k N : ℕ} (hk : 2 ≤ k) {a_p : ZMod (p ^ N)}
    (ha : IsUnit a_p) (ε : ZMod (p ^ N)) :
    (frobPoly a_p ε p k).eval (zmodPowUnitRoot hk ha ε) = 0 :=
  (existsUnique_zmodPow_unitRoot hk ha ε).choose_spec.1.2
/-- Any unit root of `frobPoly a_p ε p k` in `ZMod (p ^ N)` equals `zmodPowUnitRoot hk ha ε`. -/
theorem eq_zmodPowUnitRoot {p k N : ℕ} (hk : 2 ≤ k) {a_p α : ZMod (p ^ N)}
    (ha : IsUnit a_p) (ε : ZMod (p ^ N)) (hα : IsUnit α)
    (hev : (frobPoly a_p ε p k).eval α = 0) :
    α = zmodPowUnitRoot hk ha ε :=
  (existsUnique_zmodPow_unitRoot hk ha ε).choose_spec.2 α ⟨hα, hev⟩
/-- Tower compatibility of `zmodPowUnitRoot` along `ZMod.castHom` for $M \le N$. -/
theorem zmodPowUnitRoot_castHom {p k M N : ℕ} (hk : 2 ≤ k) (hMN : M ≤ N) {a_p : ZMod (p ^ N)}
    (ha : IsUnit a_p) (ε : ZMod (p ^ N)) :
    ZMod.castHom (pow_dvd_pow p hMN) (ZMod (p ^ M)) (zmodPowUnitRoot hk ha ε) =
      zmodPowUnitRoot hk (ha.map (ZMod.castHom (pow_dvd_pow p hMN) (ZMod (p ^ M))))
        (ZMod.castHom (pow_dvd_pow p hMN) (ZMod (p ^ M)) ε) := by
  let φ : ZMod (p ^ N) →+* ZMod (p ^ M) := ZMod.castHom (pow_dvd_pow p hMN) (ZMod (p ^ M))
  have hspecN := (existsUnique_zmodPow_unitRoot hk ha ε).choose_spec.1
  refine (existsUnique_zmodPow_unitRoot hk (ha.map φ) (φ ε)).choose_spec.2 _ ⟨hspecN.1.map φ, ?_⟩
  have hev := congrArg φ hspecN.2
  rw [eval_frobPoly, map_zero, map_add, map_sub, map_pow, map_mul, map_mul, map_pow,
    map_natCast] at hev
  rwa [eval_frobPoly]

end Specializations

/-! ### 4. Euler–Lucas power-sum sequences and Binet formulas -/

section EulerLucas
variable {R : Type*} [CommRing R]
/-- Euler–Lucas recurrence sequence $u_0 = 1$, $u_1 = a_p$, $u_{r+2} = a_p u_{r+1} - \gamma u_r$. -/
def eulerLucasSeq (a_p γ : R) : ℕ → R
  | 0 => 1
  | 1 => a_p
  | r + 2 => a_p * eulerLucasSeq a_p γ (r + 1) - γ * eulerLucasSeq a_p γ r
/-- Initial value $u_0 = 1$ of `eulerLucasSeq`. -/
@[scoped simp] theorem eulerLucasSeq_zero (a_p γ : R) : eulerLucasSeq a_p γ 0 = 1 := rfl
/-- First value $u_1 = a_p$ of `eulerLucasSeq`. -/
@[scoped simp] theorem eulerLucasSeq_one (a_p γ : R) : eulerLucasSeq a_p γ 1 = a_p := rfl
/-- Second-order recurrence $u_{r+2} = a_p u_{r+1} - \gamma u_r$ for `eulerLucasSeq`. -/
@[scoped simp] theorem eulerLucasSeq_add_two (a_p γ : R) (r : ℕ) :
    eulerLucasSeq a_p γ (r + 2) =
      a_p * eulerLucasSeq a_p γ (r + 1) - γ * eulerLucasSeq a_p γ r := rfl
/-- Formal power-series Euler-factor reciprocal identity
$(1 - a_p X + \gamma X^2) \sum_{r \ge 0} u_r X^r = 1$. -/
theorem eulerLucasGeneratingSeries_mul (a_p γ : R) :
    (1 - PowerSeries.C a_p * PowerSeries.X + PowerSeries.C γ * PowerSeries.X ^ 2) *
      PowerSeries.mk (eulerLucasSeq a_p γ) = 1 := by
  let U := PowerSeries.mk (eulerLucasSeq a_p γ)
  refine PowerSeries.ext fun n ↦ ?_
  have h1 : ∀ m, PowerSeries.coeff m (PowerSeries.C a_p * PowerSeries.X * U) =
      a_p * PowerSeries.coeff m (PowerSeries.X * U) := fun m ↦ by
    rw [mul_assoc, PowerSeries.coeff_C_mul]
  have h2 : ∀ m, PowerSeries.coeff m (PowerSeries.C γ * PowerSeries.X ^ 2 * U) =
      γ * PowerSeries.coeff m (PowerSeries.X * (PowerSeries.X * U)) := fun m ↦ by
    rw [sq, mul_assoc, mul_assoc, PowerSeries.coeff_C_mul]
  rw [add_mul, sub_mul, one_mul, map_add, map_sub, h1, h2]
  rcases n with _ | _ | r
  · simp [U, PowerSeries.coeff_zero_eq_constantCoeff]
  · simp [U, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_zero_eq_constantCoeff]
  · simp only [U, PowerSeries.coeff_mk, PowerSeries.coeff_succ_X_mul, eulerLucasSeq_add_two,
      PowerSeries.coeff_one, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
    ring
/-- Two-term telescoping identity $u_{r+1} - \alpha u_r = \beta^{r+1}$. -/
theorem eulerLucasSeq_succ_sub_mul {a_p γ α β : R} (hsum : α + β = a_p) (hmul : α * β = γ)
    (r : ℕ) : eulerLucasSeq a_p γ (r + 1) - α * eulerLucasSeq a_p γ r = β ^ (r + 1) := by
  induction r with
  | zero =>
    rw [eulerLucasSeq_one, eulerLucasSeq_zero, pow_one, ← hsum]
    ring
  | succ m ih =>
    rw [show eulerLucasSeq a_p γ (m + 2) - α * eulerLucasSeq a_p γ (m + 1) =
      β * (eulerLucasSeq a_p γ (m + 1) - α * eulerLucasSeq a_p γ m) by
      rw [eulerLucasSeq_add_two, ← hsum, ← hmul]
      ring, ih, ← pow_succ']
/-- Symmetric homogeneous polynomial expansion $u_r = \sum_{i=0}^r \alpha^i \beta^{r-i}$. -/
theorem eulerLucasSeq_eq_sum_pow {a_p γ α β : R} (hsum : α + β = a_p) (hmul : α * β = γ)
    (r : ℕ) : eulerLucasSeq a_p γ r = ∑ i ∈ Finset.range (r + 1), α ^ i * β ^ (r - i) := by
  induction r with
  | zero => simp
  | succ m ih =>
    have heq : eulerLucasSeq a_p γ (m + 1) = α * eulerLucasSeq a_p γ m + β ^ (m + 1) := by
      linear_combination eulerLucasSeq_succ_sub_mul hsum hmul m
    rw [heq, ih, Finset.mul_sum, Finset.sum_range_succ' (fun i : ℕ ↦ α ^ i * β ^ (m + 1 - i)),
      pow_zero, one_mul, Nat.sub_zero]
    refine congrArg (· + β ^ (m + 1)) (Finset.sum_congr rfl fun i hi ↦ ?_)
    have hlt : i < m + 1 := Finset.mem_range.mp hi
    rw [show m + 1 - (i + 1) = m - i by omega, pow_succ', mul_assoc]
/-- Polynomial Binet identity $(\alpha - \beta) u_r = \alpha^{r+1} - \beta^{r+1}$. -/
theorem sub_mul_eulerLucasSeq {a_p γ α β : R} (hsum : α + β = a_p) (hmul : α * β = γ) (r : ℕ) :
    (α - β) * eulerLucasSeq a_p γ r = α ^ (r + 1) - β ^ (r + 1) := by
  induction r with
  | zero => simp
  | succ m ih =>
    have heq : eulerLucasSeq a_p γ (m + 1) = α * eulerLucasSeq a_p γ m + β ^ (m + 1) := by
      linear_combination eulerLucasSeq_succ_sub_mul hsum hmul m
    rw [heq, pow_succ', pow_succ']
    linear_combination α * ih
/-- Binet formula $u_r = (\alpha^{r+1} - \beta^{r+1}) w^{-1}$ when $\uparrow w = \alpha - \beta$. -/
theorem eulerLucasSeq_eq_binet_of_isUnit {a_p γ α β : R} (hsum : α + β = a_p) (hmul : α * β = γ)
    {w : Rˣ} (hw : (w : R) = α - β) (r : ℕ) :
    eulerLucasSeq a_p γ r = (α ^ (r + 1) - β ^ (r + 1)) * ↑w⁻¹ := by
  have hbin := sub_mul_eulerLucasSeq hsum hmul r
  rw [← hw] at hbin
  calc
    eulerLucasSeq a_p γ r = (↑w⁻¹ * (w : R)) * eulerLucasSeq a_p γ r := by
      rw [Units.inv_mul, one_mul]
    _ = (α ^ (r + 1) - β ^ (r + 1)) * ↑w⁻¹ := by rw [mul_assoc, hbin, mul_comm]
/-- Two-term congruence $p^{(r+1)(k-1)} \mid (u_{r+1} - \alpha u_r)$ for a unit-root splitting. -/
theorem dvd_eulerLucasSeq_succ_sub_mul {a_p ε α β : R} {p k : ℕ}
    (h : IsUnitRootSplitting a_p (ε * (p : R) ^ (k - 1)) α β) (r : ℕ) :
    (p : R) ^ ((r + 1) * (k - 1)) ∣
      eulerLucasSeq a_p (ε * (p : R) ^ (k - 1)) (r + 1) -
        α * eulerLucasSeq a_p (ε * (p : R) ^ (k - 1)) r := by
  rw [eulerLucasSeq_succ_sub_mul h.2.1 h.2.2, mul_comm (r + 1) (k - 1), pow_mul]
  rcases h.1 with ⟨u, hu⟩
  exact pow_dvd_pow_of_dvd (h.versatile_eq hu ▸ dvd_mul_of_dvd_left (dvd_mul_left _ ε) _) (r + 1)
/-- Congruence $u_r \equiv \alpha^r \pmod{p^{k-1}}$ for a unit-root splitting. -/
theorem dvd_eulerLucasSeq_sub_pow {a_p ε α β : R} {p k : ℕ}
    (h : IsUnitRootSplitting a_p (ε * (p : R) ^ (k - 1)) α β) (r : ℕ) :
    (p : R) ^ (k - 1) ∣ eulerLucasSeq a_p (ε * (p : R) ^ (k - 1)) r - α ^ r := by
  rw [eulerLucasSeq_eq_sum_pow h.2.1 h.2.2, Finset.sum_range_succ, Nat.sub_self, pow_zero,
    mul_one, add_sub_cancel_right]
  rcases h.1 with ⟨u, hu⟩
  have hp_dvd : (p : R) ^ (k - 1) ∣ β :=
    h.versatile_eq hu ▸ dvd_mul_of_dvd_left (dvd_mul_left _ ε) _
  refine Finset.dvd_sum fun i hi ↦ ?_
  have hlt : i < r := Finset.mem_range.mp hi
  have hβ_pow : β ∣ β ^ (r - i) := by
    simpa only [pow_one] using pow_dvd_pow β (by omega : 1 ≤ r - i)
  exact dvd_mul_of_dvd_right (dvd_trans hp_dvd hβ_pow) (α ^ i)

end EulerLucas

/-! ### 5. Katz–Honda formal-group differentials and strict coordinate-change invariance -/

section HondaDifferentials
open PowerSeries
private lemma exists_not_dvd_mul_pow {p n : ℕ} (hp : p.Prime) (hn : 1 ≤ n) :
    ∃ u t : ℕ, 1 ≤ u ∧ ¬ p ∣ u ∧ n = u * p ^ t := by
  refine Nat.strong_induction_on n (fun m ih hm ↦ ?_) hn
  by_cases hpm : p ∣ m
  · rcases hpm with ⟨q, rfl⟩
    have hq1 : 1 ≤ q := by
      by_contra h0
      simp [show q = 0 by omega] at hm
    obtain ⟨u, t, hu, hnu, rfl⟩ := ih q (lt_mul_of_one_lt_left hq1 hp.one_lt) hq1
    refine ⟨u, t + 1, hu, hnu, ?_⟩
    rw [pow_succ']
    ring
  · exact ⟨m, 0, hm, hpm, by simp⟩
private lemma bij_filter_dvd_Icc {M : Type*} [AddCommMonoid M] {p N : ℕ} (hp : 0 < p)
    (g : ℕ → M) :
    (∑ d ∈ Finset.Icc 1 (p * N) with p ∣ d, g d) = ∑ e ∈ Finset.Icc 1 N, g (p * e) := by
  symm
  refine Finset.sum_bij (fun e _ ↦ p * e) ?_ (fun _ _ _ _ h ↦ Nat.eq_of_mul_eq_mul_left hp h) ?_
    (fun _ _ ↦ rfl)
  · intro e he
    rw [Finset.mem_Icc] at he
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_Icc.mpr ⟨Nat.mul_pos hp he.1, Nat.mul_le_mul_left p he.2⟩, dvd_mul_right p e⟩
  · intro d hd
    rw [Finset.mem_filter, Finset.mem_Icc] at hd
    rcases hd.2 with ⟨e, rfl⟩
    refine ⟨e, Finset.mem_Icc.mpr ⟨?_, Nat.le_of_mul_le_mul_left hd.1.2 hp⟩, rfl⟩
    by_contra hlt
    rw [show e = 0 by omega, mul_zero] at hd
    exact absurd hd.1.1 (by omega)
variable {R : Type*} [CommRing R]
/-- Differential formal power series $\omega_b(X) = \sum_{n \ge 0} b(n + 1) X^n$. -/
def diffSeries (b : ℕ → R) : PowerSeries R := PowerSeries.mk fun n ↦ b (n + 1)
/-- The $n$-th coefficient of `diffSeries b` is `b (n + 1)`. -/
@[scoped simp] theorem coeff_diffSeries (b : ℕ → R) (n : ℕ) :
    PowerSeries.coeff n (diffSeries b) = b (n + 1) := PowerSeries.coeff_mk n _
/-- Formal logarithm series $\ell_b(X) = \sum_{n \ge 1} \frac{b(n)}{n} X^n \in \mathbb{Q}[[X]]$. -/
def formalLogSeriesRat (b : ℕ → ℚ) : PowerSeries ℚ :=
  PowerSeries.mk fun n ↦ if n = 0 then 0 else b n / (n : ℚ)
/-- Coefficient formula for `formalLogSeriesRat`. -/
@[scoped simp] theorem coeff_formalLogSeriesRat (b : ℕ → ℚ) (n : ℕ) :
    PowerSeries.coeff n (formalLogSeriesRat b) = if n = 0 then 0 else b n / (n : ℚ) :=
  PowerSeries.coeff_mk n _
/-- `formalLogSeriesRat` has zero constant term. -/
@[scoped simp] theorem constantCoeff_formalLogSeriesRat (b : ℕ → ℚ) :
    PowerSeries.constantCoeff (formalLogSeriesRat b) = 0 := by
  simp [← PowerSeries.coeff_zero_eq_constantCoeff_apply]
/-- Formal derivative of `formalLogSeriesRat b` recovers `diffSeries b`. -/
@[scoped simp] theorem derivative_formalLogSeriesRat (b : ℕ → ℚ) :
    d⁄dX (formalLogSeriesRat b) = diffSeries b := by
  refine PowerSeries.ext fun n ↦ ?_
  rw [PowerSeries.coeff_derivative, coeff_formalLogSeriesRat, coeff_diffSeries]
  simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.cast_add, Nat.cast_one]
  exact div_mul_cancel₀ (b (n + 1)) (by positivity)
/-- Shifted lower-index coefficient `b(m p^{r-2})` (or `b(m / p)` at $r = 1$ when $p \mid m$). -/
def heckePrev (b : ℕ → R) (p m r : ℕ) : R :=
  if 2 ≤ r then b (m * p ^ (r - 2)) else if p ∣ m then b (m / p) else 0
/-- Unfolding formula for `heckePrev`. -/
theorem heckePrev_def (b : ℕ → R) (p m r : ℕ) :
    heckePrev b p m r = if 2 ≤ r then b (m * p ^ (r - 2)) else if p ∣ m then b (m / p) else 0 := rfl
/-- Evaluation of `heckePrev` when $r \ge 2$. -/
@[scoped simp] theorem heckePrev_of_two_le (b : ℕ → R) (p m : ℕ) {r : ℕ} (hr : 2 ≤ r) :
    heckePrev b p m r = b (m * p ^ (r - 2)) := by simp [heckePrev_def, hr]
/-- Evaluation of `heckePrev` at $r = 1$ when $p \mid m$. -/
@[scoped simp] theorem heckePrev_one_of_dvd (b : ℕ → R) {p m : ℕ} (hm : p ∣ m) :
    heckePrev b p m 1 = b (m / p) := by simp [heckePrev_def, hm]
/-- Evaluation of `heckePrev` at $r = 1$ when $p \nmid m$. -/
@[scoped simp] theorem heckePrev_one_of_not_dvd (b : ℕ → R) {p m : ℕ} (hm : ¬ p ∣ m) :
    heckePrev b p m 1 = 0 := by simp [heckePrev_def, hm]
/-- The Honda three-term expression $b(m p^r) - a_p b(m p^{r-1}) + \gamma\,\mathrm{heckePrev}$. -/
def hondaThreeTerm (b : ℕ → R) (a_p γ : R) (p m r : ℕ) : R :=
  b (m * p ^ r) - a_p * b (m * p ^ (r - 1)) + γ * heckePrev b p m r
/-- Unfolding formula for `hondaThreeTerm`. -/
theorem hondaThreeTerm_def (b : ℕ → R) (a_p γ : R) (p m r : ℕ) :
    hondaThreeTerm b a_p γ p m r =
      b (m * p ^ r) - a_p * b (m * p ^ (r - 1)) + γ * heckePrev b p m r := rfl
/-- Index-shift invariance of `hondaThreeTerm` under $m \mapsto m p^t$ for $p > 0$ and $r \ge 1$. -/
theorem hondaThreeTerm_mul_pow (b : ℕ → R) (a_p γ : R) {p : ℕ} (hp : 0 < p) (m t : ℕ) {r : ℕ}
    (hr : 1 ≤ r) :
    hondaThreeTerm b a_p γ p (m * p ^ t) r = hondaThreeTerm b a_p γ p m (t + r) := by
  rw [hondaThreeTerm_def, hondaThreeTerm_def]
  have h1 : m * p ^ t * p ^ r = m * p ^ (t + r) := by rw [mul_assoc, ← pow_add]
  have h2 : m * p ^ t * p ^ (r - 1) = m * p ^ (t + r - 1) := by
    rw [mul_assoc, ← pow_add, show t + (r - 1) = t + r - 1 by omega]
  have h3 : heckePrev b p (m * p ^ t) r = heckePrev b p m (t + r) := by
    by_cases hr2 : 2 ≤ r
    · rw [heckePrev_of_two_le b p (m * p ^ t) hr2,
        heckePrev_of_two_le b p m (by omega : 2 ≤ t + r), mul_assoc, ← pow_add,
        show t + (r - 2) = t + r - 2 by omega]
    · have hr1 : r = 1 := by omega
      subst hr1
      rcases eq_or_ne t 0 with rfl | ht
      · simp
      · rw [heckePrev_one_of_dvd b (dvd_mul_of_dvd_right (dvd_pow_self p ht) m),
          heckePrev_of_two_le b p m (by omega : 2 ≤ t + 1)]
        obtain ⟨s, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero ht
        rw [pow_succ, ← mul_assoc, Nat.mul_div_cancel _ hp, show s + 1 + 1 - 2 = s by omega]
  rw [h1, h2, h3]
/-- Katz–Honda congruence predicate on normalized formal-group differential coefficients. -/
def IsHondaDifferentialSeq (p : ℕ) (a_p γ : R) (b : ℕ → R) : Prop :=
  b 1 = 1 ∧ ∀ m, 1 ≤ m → ∀ r, 1 ≤ r → (p : R) ^ r ∣ hondaThreeTerm b a_p γ p m r
/-- Unfolding characterization of `IsHondaDifferentialSeq`. -/
theorem isHondaDifferentialSeq_def (p : ℕ) (a_p γ : R) (b : ℕ → R) :
    IsHondaDifferentialSeq p a_p γ b ↔
      b 1 = 1 ∧ ∀ m, 1 ≤ m → ∀ r, 1 ≤ r → (p : R) ^ r ∣ hondaThreeTerm b a_p γ p m r := Iff.rfl
/-- For prime $p$, `IsHondaDifferentialSeq` holds iff it holds for $m \ge 1$ with $p \nmid m$. -/
theorem isHondaDifferentialSeq_iff_not_dvd {p : ℕ} (hp : p.Prime) (a_p γ : R) (b : ℕ → R) :
    IsHondaDifferentialSeq p a_p γ b ↔
      b 1 = 1 ∧
        ∀ m, 1 ≤ m → ¬ p ∣ m → ∀ r, 1 ≤ r → (p : R) ^ r ∣ hondaThreeTerm b a_p γ p m r := by
  refine ⟨fun ⟨hb1, h⟩ ↦ ⟨hb1, fun m hm _ r hr ↦ h m hm r hr⟩, fun ⟨hb1, h⟩ ↦ ⟨hb1, ?_⟩⟩
  intro m hm r hr
  obtain ⟨m0, t, hm0_pos, hnot_dvd, rfl⟩ := exists_not_dvd_mul_pow hp hm
  rw [hondaThreeTerm_mul_pow b a_p γ hp.pos m0 t hr]
  exact dvd_trans (pow_dvd_pow (p : R) (Nat.le_add_left r t))
    (h m0 hm0_pos hnot_dvd (t + r) (by omega))
/-- Pullback $(v^* f)(X) = f(v(X)) v'(X)$ of a differential power series $f$ along $v$. -/
noncomputable def pullbackDiffSeries (v f : PowerSeries R) : PowerSeries R :=
  PowerSeries.subst v f * d⁄dX v
/-- Unfolding formula for `pullbackDiffSeries`. -/
theorem pullbackDiffSeries_def (v f : PowerSeries R) :
    pullbackDiffSeries v f = PowerSeries.subst v f * d⁄dX v := rfl
/-- Pulling back along $v(X) = X$ acts as the identity on differential series. -/
@[scoped simp] theorem pullbackDiffSeries_X (f : PowerSeries R) :
    pullbackDiffSeries (PowerSeries.X : PowerSeries R) f = f := by
  rw [pullbackDiffSeries_def, PowerSeries.X_subst, PowerSeries.derivative_X, mul_one]
/-- Chain rule $(v_1 \circ v_2)^* f = v_2^* (v_1^* f)$ for differential pullbacks. -/
theorem pullbackDiffSeries_subst {v₁ v₂ : PowerSeries R} (hv₁ : PowerSeries.HasSubst v₁)
    (hv₂ : PowerSeries.HasSubst v₂) (f : PowerSeries R) :
    pullbackDiffSeries (PowerSeries.subst v₂ v₁) f =
      pullbackDiffSeries v₂ (pullbackDiffSeries v₁ f) := by
  rw [pullbackDiffSeries_def, pullbackDiffSeries_def, pullbackDiffSeries_def,
    ← PowerSeries.subst_comp_subst_apply hv₁ hv₂ f, PowerSeries.subst_mul hv₂,
    PowerSeries.derivative_subst hv₂]
  ring
/-- Pulled-back differential coefficient sequence $\tilde{b}(N) = \mathrm{coeff}_{N-1}(v^* f)$. -/
noncomputable def pullbackDiffCoeff (v : PowerSeries R) (b : ℕ → R) (n : ℕ) : R :=
  if n = 0 then 0 else PowerSeries.coeff (n - 1) (pullbackDiffSeries v (diffSeries b))
/-- Value of `pullbackDiffCoeff` at $0$. -/
@[scoped simp] theorem pullbackDiffCoeff_zero (v : PowerSeries R) (b : ℕ → R) :
    pullbackDiffCoeff v b 0 = 0 := by simp [pullbackDiffCoeff]
/-- Value of `pullbackDiffCoeff` at $N \ge 1$. -/
theorem pullbackDiffCoeff_pos (v : PowerSeries R) (b : ℕ → R) {N : ℕ} (hN : 1 ≤ N) :
    pullbackDiffCoeff v b N = PowerSeries.coeff (N - 1) (pullbackDiffSeries v (diffSeries b)) := by
  simp [pullbackDiffCoeff, show N ≠ 0 by omega]
private lemma diffSeries_pullbackDiffCoeff (v : PowerSeries R) (b : ℕ → R) :
    diffSeries (pullbackDiffCoeff v b) = pullbackDiffSeries v (diffSeries b) := by
  refine PowerSeries.ext fun n ↦ ?_
  rw [coeff_diffSeries, pullbackDiffCoeff_pos v b (by omega : 1 ≤ n + 1), Nat.add_sub_cancel]
/-- Pulling back along $X$ preserves every coefficient $b(N)$ for $N \ge 1$. -/
theorem pullbackDiffCoeff_X (b : ℕ → R) {N : ℕ} (hN : 1 ≤ N) :
    pullbackDiffCoeff (PowerSeries.X : PowerSeries R) b N = b N := by
  rw [pullbackDiffCoeff_pos _ b hN, pullbackDiffSeries_X, coeff_diffSeries, Nat.sub_add_cancel hN]
/-- Functoriality of `pullbackDiffCoeff` under composition $v_1 \circ v_2$. -/
theorem pullbackDiffCoeff_subst {v₁ v₂ : PowerSeries R} (hv₁ : PowerSeries.HasSubst v₁)
    (hv₂ : PowerSeries.HasSubst v₂) (b : ℕ → R) :
    pullbackDiffCoeff (PowerSeries.subst v₂ v₁) b =
      pullbackDiffCoeff v₂ (pullbackDiffCoeff v₁ b) := by
  ext n
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · have hpos : 1 ≤ n := by omega
    rw [pullbackDiffCoeff_pos _ _ hpos, pullbackDiffCoeff_pos _ _ hpos,
      diffSeries_pullbackDiffCoeff, pullbackDiffSeries_subst hv₁ hv₂]
/-- Under a strict coordinate change, $\tilde{b}(1) = b(1)$. -/
theorem pullbackDiffCoeff_one_of_strict {v : PowerSeries R}
    (hv0 : PowerSeries.constantCoeff v = 0) (hv1 : PowerSeries.coeff 1 v = 1) (b : ℕ → R) :
    pullbackDiffCoeff v b 1 = b 1 := by
  rw [pullbackDiffCoeff_pos v b le_rfl, Nat.sub_self, pullbackDiffSeries_def,
    PowerSeries.coeff_zero_eq_constantCoeff, map_mul, PowerSeries.constantCoeff_eq,
    PowerSeries.constantCoeff_subst_of_constantCoeff_zero hv0, Algebra.algebraMap_self,
    RingHom.id_apply, ← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_diffSeries, zero_add,
    ← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_derivative, zero_add, hv1]
  simp
/-- Coordinate transition matrix $C_v(d, N) = \mathrm{coeff}_{N-1}(v^{d-1} v')$. -/
noncomputable def coordTransCoeff (v : PowerSeries R) (d N : ℕ) : R :=
  PowerSeries.coeff (N - 1) (v ^ (d - 1) * d⁄dX v)
/-- Unfolding formula for `coordTransCoeff`. -/
theorem coordTransCoeff_def (v : PowerSeries R) (d N : ℕ) :
    coordTransCoeff v d N = PowerSeries.coeff (N - 1) (v ^ (d - 1) * d⁄dX v) := rfl
private lemma coeff_pow_eq_zero_of_lt_of_constantCoeff_zero {v : PowerSeries R}
    (hv0 : PowerSeries.constantCoeff v = 0) {k m : ℕ} (hm : m < k) :
    PowerSeries.coeff m (v ^ k) = 0 := by
  obtain ⟨g, rfl⟩ := PowerSeries.X_dvd_iff.mpr hv0
  rw [mul_pow, PowerSeries.coeff_X_pow_mul']
  simp [show ¬ k ≤ m by omega]
/-- Finite triangular expansion $\tilde{b}(N) = \sum_{d=1}^N b(d)\,C_v(d, N)$ for $v(0) = 0$. -/
theorem pullbackDiffCoeff_eq_sum {v : PowerSeries R} (hv0 : PowerSeries.constantCoeff v = 0)
    (b : ℕ → R) {N : ℕ} (hN : 1 ≤ N) :
    pullbackDiffCoeff v b N = ∑ d ∈ Finset.Icc 1 N, b d * coordTransCoeff v d N := by
  have hv : PowerSeries.HasSubst v := PowerSeries.HasSubst.of_constantCoeff_zero' hv0
  rw [pullbackDiffCoeff_pos v b hN, pullbackDiffSeries_def, PowerSeries.coeff_mul]
  have hterm : ∀ ij ∈ Finset.antidiagonal (N - 1),
      PowerSeries.coeff ij.1 (PowerSeries.subst v (diffSeries b)) *
        PowerSeries.coeff ij.2 (d⁄dX v) =
      ∑ k ∈ Finset.range N,
        b (k + 1) * (PowerSeries.coeff ij.1 (v ^ k) * PowerSeries.coeff ij.2 (d⁄dX v)) := by
    intro ij hij
    have hij_le : ij.1 < N := by
      have heq := Finset.mem_antidiagonal.mp hij
      omega
    rw [PowerSeries.coeff_subst' hv, finsum_eq_sum_of_support_subset _ (s := Finset.range N)]
    · rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun k _ ↦ by rw [coeff_diffSeries, smul_eq_mul, mul_assoc]
    · intro k hk
      rw [Function.mem_support] at hk
      rw [Finset.mem_coe, Finset.mem_range]
      by_contra hge
      rw [coeff_pow_eq_zero_of_lt_of_constantCoeff_zero hv0 (by omega : ij.1 < k),
        smul_zero] at hk
      exact hk rfl
  rw [Finset.sum_congr rfl hterm, Finset.sum_comm]
  have hstep : ∑ k ∈ Finset.range N, ∑ ij ∈ Finset.antidiagonal (N - 1),
      b (k + 1) * (PowerSeries.coeff ij.1 (v ^ k) * PowerSeries.coeff ij.2 (d⁄dX v)) =
      ∑ k ∈ Finset.range N, b (k + 1) * coordTransCoeff v (k + 1) N :=
    Finset.sum_congr rfl fun k _ ↦ by
      rw [← Finset.mul_sum, coordTransCoeff_def, Nat.add_sub_cancel, PowerSeries.coeff_mul]
  rw [hstep]
  refine Finset.sum_bij (fun k _ ↦ k + 1) ?_ (fun _ _ _ _ h ↦ by omega) ?_ (fun _ _ ↦ rfl)
  · intro k hk
    rw [Finset.mem_range] at hk
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  · intro d hd
    rw [Finset.mem_Icc] at hd
    exact ⟨d - 1, Finset.mem_range.mpr (by omega), by omega⟩
/-- Universal power-derivative identity $d \cdot C_v(d, N) = N \cdot \mathrm{coeff}_N(v^d)$. -/
theorem natCast_mul_coordTransCoeff (v : PowerSeries R) {d N : ℕ} (hd : 1 ≤ d) (hN : 1 ≤ N) :
    (d : R) * coordTransCoeff v d N = (N : R) * PowerSeries.coeff N (v ^ d) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero (by omega : d ≠ 0)
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero (by omega : N ≠ 0)
  rw [coordTransCoeff_def, Nat.add_sub_cancel, Nat.add_sub_cancel]
  have hderiv := PowerSeries.coeff_derivative (v ^ (k + 1)) m
  have hmul_c : ((k + 1 : ℕ) : PowerSeries R) * v ^ k * d⁄dX v =
      PowerSeries.C ((k + 1 : ℕ) : R) * (v ^ k * d⁄dX v) := by rw [map_natCast, mul_assoc]
  rw [PowerSeries.derivative_pow, Nat.add_sub_cancel, hmul_c, PowerSeries.coeff_C_mul] at hderiv
  calc
    ((k + 1 : ℕ) : R) * PowerSeries.coeff m (v ^ k * d⁄dX v)
      = PowerSeries.coeff (m + 1) (v ^ (k + 1)) * ((m + 1 : ℕ) : R) := by
        simpa [Nat.cast_add, Nat.cast_one] using hderiv
    _ = ((m + 1 : ℕ) : R) * PowerSeries.coeff (m + 1) (v ^ (k + 1)) := mul_comm _ _
private lemma natCast_pow_succ_dvd_pow_sub_pow {S : Type*} [CommRing S] (p : ℕ) {k : ℕ}
    (hk : 1 ≤ k) {A B : S} (h : (p : S) ^ k ∣ A - B) :
    (p : S) ^ (k + 1) ∣ A ^ p - B ^ p := by
  rcases h with ⟨H, hH⟩
  rw [show A = (p : S) ^ k * H + B by linear_combination hH, add_pow, Finset.sum_range_succ']
  simp only [pow_zero, one_mul, Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, mul_one,
    add_sub_cancel_right]
  refine Finset.dvd_sum fun i _ ↦ ?_
  by_cases hi0 : i = 0
  · subst hi0
    simp only [zero_add, pow_one, Nat.choose_one_right]
    refine ⟨H * B ^ (p - 1), ?_⟩
    rw [pow_succ]
    ring
  · have hi1 : 1 ≤ i := Nat.pos_of_ne_zero hi0
    have hdvd_pow : (p : S) ^ (k + 1) ∣ ((p : S) ^ k * H) ^ (i + 1) := by
      rw [mul_pow, ← pow_mul]
      exact dvd_mul_of_dvd_left (pow_dvd_pow (p : S) (by nlinarith : k + 1 ≤ k * (i + 1))) _
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hdvd_pow _) _
/-- Iterated Frobenius congruence $p^{s+1} \mid (v^{p^{s+1}} - v(X^p)^{p^s})$ in $\mathbb{Z}_p$. -/
theorem pow_dvd_pow_sub_expand_pow_padicInt {p : ℕ} [hp : Fact p.Prime]
    (v : PowerSeries ℤ_[p]) (s : ℕ) :
    (p : PowerSeries ℤ_[p]) ^ (s + 1) ∣
      v ^ p ^ (s + 1) - (PowerSeries.expand p hp.out.ne_zero v) ^ p ^ s := by
  let vp := PowerSeries.expand p hp.out.ne_zero v
  induction s with
  | zero =>
    rw [pow_one, pow_zero, pow_one, pow_one]
    have hcoeff : ∀ n : ℕ, (p : ℤ_[p]) ∣ PowerSeries.coeff n (v ^ p - vp) := fun n ↦ by
      rw [← Ideal.mem_span_singleton, ← PadicInt.maximalIdeal_eq_span_p, ← PadicInt.ker_toZMod,
        RingHom.mem_ker]
      let vm := PowerSeries.map PadicInt.toZMod v
      have hexp_c : PadicInt.toZMod (PowerSeries.coeff n vp) =
          PowerSeries.coeff n (PowerSeries.expand p hp.out.ne_zero vm) := by
        dsimp only [vp]
        by_cases hpn : p ∣ n
        · rcases hpn with ⟨q, rfl⟩
          rw [PowerSeries.coeff_expand_mul, PowerSeries.coeff_expand_mul, PowerSeries.coeff_map]
        · rw [PowerSeries.coeff_expand_of_not_dvd p hp.out.ne_zero v hpn, map_zero,
            PowerSeries.coeff_expand_of_not_dvd p hp.out.ne_zero vm hpn]
      have hmap : PadicInt.toZMod (PowerSeries.coeff n (v ^ p - vp)) =
          PowerSeries.coeff n (vm ^ p - PowerSeries.expand p hp.out.ne_zero vm) := by
        rw [map_sub, map_sub, map_sub, ← PowerSeries.coeff_map, map_pow, hexp_c]
      have hexp : PowerSeries.expand p hp.out.ne_zero vm = vm ^ p := by
        simpa [ZMod.card p] using FiniteField.PowerSeries.expand_card vm
      rw [hmap, hexp, sub_self, map_zero]
    refine ⟨PowerSeries.mk fun n ↦ (hcoeff n).choose, PowerSeries.ext fun n ↦ ?_⟩
    rw [← map_natCast (PowerSeries.C (R := ℤ_[p])), PowerSeries.coeff_C_mul, PowerSeries.coeff_mk]
    exact (hcoeff n).choose_spec
  | succ t ih =>
    simpa [← pow_mul, ← pow_succ] using natCast_pow_succ_dvd_pow_sub_pow p (Nat.succ_pos t) ih
/-- Vanishing modulo $p^r$ of $C_v(d, m p^r)$ over $\mathbb{Z}_p$ when $p \nmid d$. -/
theorem pow_dvd_coordTransCoeff_of_not_dvd_padicInt {p : ℕ} [hp : Fact p.Prime]
    (v : PowerSeries ℤ_[p]) {d m : ℕ} (r : ℕ) (hd : 1 ≤ d) (hnd : ¬ p ∣ d) (hm : 1 ≤ m) :
    (p : ℤ_[p]) ^ r ∣ coordTransCoeff v d (m * p ^ r) := by
  have hid := natCast_mul_coordTransCoeff v hd (Nat.mul_pos hm (pow_pos hp.out.pos r))
  have hu : IsUnit (d : ℤ_[p]) := by
    rwa [isUnit_padicInt_iff_isUnit_toZMod, map_natCast, isUnit_iff_ne_zero, ne_eq,
      ZMod.natCast_eq_zero_iff]
  rw [← hu.dvd_mul_left, hid]
  push_cast
  exact ⟨(m : ℤ_[p]) * PowerSeries.coeff (m * p ^ r) (v ^ d), by ring⟩
/-- Frobenius transition congruence $C_v(p e, m p^r) \equiv C_v(e, m p^{r-1}) \pmod{p^r}$. -/
theorem pow_dvd_coordTransCoeff_mul_prime_sub_padicInt {p : ℕ} [hp : Fact p.Prime]
    (v : PowerSeries ℤ_[p]) {e m r : ℕ} (he : 1 ≤ e) (hm : 1 ≤ m) (hr : 1 ≤ r) :
    (p : ℤ_[p]) ^ r ∣
      coordTransCoeff v (p * e) (m * p ^ r) - coordTransCoeff v e (m * p ^ (r - 1)) := by
  obtain ⟨u, s, hu_pos, hnot_u, he_eq⟩ := exists_not_dvd_mul_pow hp.out he
  have hu_unit : IsUnit (u : ℤ_[p]) := by
    rwa [isUnit_padicInt_iff_isUnit_toZMod, map_natCast, isUnit_iff_ne_zero, ne_eq,
      ZMod.natCast_eq_zero_iff]
  rcases dvd_trans (pow_dvd_pow_sub_expand_pow_padicInt v s) (sub_dvd_pow_sub_pow _ _ u)
    with ⟨Q, hQ⟩
  have hpe_eq : p * e = p ^ (s + 1) * u := by
    rw [he_eq, pow_succ']
    ring
  have hcoeff_diff : (p : ℤ_[p]) ^ (s + 1) ∣
      PowerSeries.coeff (m * p ^ r) (v ^ (p * e)) -
        PowerSeries.coeff (m * p ^ (r - 1)) (v ^ e) := by
    let vp := PowerSeries.expand p hp.out.ne_zero v
    have h1 : PowerSeries.coeff (m * p ^ r) (v ^ (p * e)) =
        PowerSeries.coeff (m * p ^ r) ((v ^ p ^ (s + 1)) ^ u) := by rw [hpe_eq, pow_mul]
    have h2 : PowerSeries.coeff (m * p ^ (r - 1)) (v ^ e) =
        PowerSeries.coeff (m * p ^ r) ((vp ^ p ^ s) ^ u) := by
      have hexp : (vp ^ p ^ s) ^ u = PowerSeries.expand p hp.out.ne_zero (v ^ e) := by
        rw [← pow_mul, mul_comm (p ^ s) u, ← he_eq, map_pow]
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero (by omega : r ≠ 0)
      rw [Nat.add_sub_cancel, hexp, show m * p ^ (k + 1) = p * (m * p ^ k) by
        rw [pow_succ]
        ring, PowerSeries.coeff_expand_mul]
    rw [h1, h2, ← map_sub, hQ, ← map_natCast (PowerSeries.C (R := ℤ_[p])), ← map_pow,
      PowerSeries.coeff_C_mul]
    exact ⟨PowerSeries.coeff (m * p ^ r) Q, rfl⟩
  have hid1 := natCast_mul_coordTransCoeff v (Nat.mul_pos hp.out.pos he)
    (Nat.mul_pos hm (pow_pos hp.out.pos r))
  have hid2 := natCast_mul_coordTransCoeff v he (Nat.mul_pos hm (pow_pos hp.out.pos (r - 1)))
  have hp_ne : (p : ℤ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
  have hid1_div : (e : ℤ_[p]) * coordTransCoeff v (p * e) (m * p ^ r) =
      ((m * p ^ (r - 1) : ℕ) : ℤ_[p]) * PowerSeries.coeff (m * p ^ r) (v ^ (p * e)) := by
    apply mul_left_cancel₀ hp_ne
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero (by omega : r ≠ 0)
    rw [Nat.add_sub_cancel] at hid2 ⊢
    calc
      (p : ℤ_[p]) * ((e : ℤ_[p]) * coordTransCoeff v (p * e) (m * p ^ (k + 1)))
        = ((p * e : ℕ) : ℤ_[p]) * coordTransCoeff v (p * e) (m * p ^ (k + 1)) := by
          push_cast
          ring
      _ = (p : ℤ_[p]) *
          (((m * p ^ k : ℕ) : ℤ_[p]) * PowerSeries.coeff (m * p ^ (k + 1)) (v ^ (p * e))) := by
        rw [hid1, pow_succ]
        push_cast
        ring
  rcases hcoeff_diff with ⟨w, hw⟩
  have cancel_ps : (u : ℤ_[p]) *
      (coordTransCoeff v (p * e) (m * p ^ r) - coordTransCoeff v e (m * p ^ (r - 1))) =
      (p : ℤ_[p]) ^ r * ((m : ℤ_[p]) * w) := by
    apply mul_left_cancel₀ (pow_ne_zero s hp_ne)
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero (by omega : r ≠ 0)
    rw [Nat.add_sub_cancel] at hid1_div hid2 hw ⊢
    have he_cast : (p : ℤ_[p]) ^ s * (u : ℤ_[p]) = (e : ℤ_[p]) := by
      rw [he_eq]
      push_cast
      ring
    calc
      (p : ℤ_[p]) ^ s * ((u : ℤ_[p]) *
          (coordTransCoeff v (p * e) (m * p ^ (k + 1)) - coordTransCoeff v e (m * p ^ k)))
        = ((m * p ^ k : ℕ) : ℤ_[p]) * ((p : ℤ_[p]) ^ (s + 1) * w) := by
          rw [← mul_assoc, he_cast, mul_sub, hid1_div, hid2, ← mul_sub, hw]
      _ = (p : ℤ_[p]) ^ s * ((p : ℤ_[p]) ^ (k + 1) * ((m : ℤ_[p]) * w)) := by
          push_cast
          ring
  rw [← hu_unit.dvd_mul_left, cancel_ps]
  exact dvd_mul_right _ _
/-- Valuation bound $p^{r-s} \mid C_v(u p^s, m p^r)$ over $\mathbb{Z}_p$ when $p \nmid u$. -/
theorem pow_dvd_coordTransCoeff_prime_pow_padicInt {p : ℕ} [hp : Fact p.Prime]
    (v : PowerSeries ℤ_[p]) {u m s r : ℕ} (hu : 1 ≤ u) (hnu : ¬ p ∣ u) (hm : 1 ≤ m)
    (hsr : s ≤ r) :
    (p : ℤ_[p]) ^ (r - s) ∣ coordTransCoeff v (u * p ^ s) (m * p ^ r) := by
  induction s generalizing r with
  | zero =>
    rw [pow_zero, mul_one, Nat.sub_zero]
    exact pow_dvd_coordTransCoeff_of_not_dvd_padicInt v r hu hnu hm
  | succ t ih =>
    have hstep := pow_dvd_coordTransCoeff_mul_prime_sub_padicInt v
      (e := u * p ^ t) (Nat.mul_pos hu (pow_pos hp.out.pos t)) hm (by omega : 1 ≤ r)
    rw [show p * (u * p ^ t) = u * p ^ (t + 1) by
      rw [pow_succ']
      ring] at hstep
    have hih := ih (r := r - 1) (by omega)
    rw [show r - 1 - t = r - (t + 1) by omega] at hih
    have hstep' := dvd_trans (pow_dvd_pow (p : ℤ_[p]) (by omega : r - (t + 1) ≤ r)) hstep
    simpa [sub_add_cancel] using dvd_add hstep' hih
/-- **Honda–Katz Pullback Preservation Theorem**: pulling back along any strict formal coordinate
change $v(X) = X + \sum_{j \ge 2} c_j X^j$ over $\mathbb{Z}_p$ preserves Honda sequences. -/
theorem IsHondaDifferentialSeq.pullback_padicInt {p : ℕ} [hp : Fact p.Prime] {a_p γ : ℤ_[p]}
    (hγ : (p : ℤ_[p]) ∣ γ) {b : ℕ → ℤ_[p]} (hb : IsHondaDifferentialSeq p a_p γ b)
    {v : PowerSeries ℤ_[p]} (hv0 : PowerSeries.constantCoeff v = 0)
    (hv1 : PowerSeries.coeff 1 v = 1) :
    IsHondaDifferentialSeq p a_p γ (pullbackDiffCoeff v b) := by
  let pb := pullbackDiffCoeff v b
  let C := coordTransCoeff v
  rw [isHondaDifferentialSeq_iff_not_dvd hp.out]
  refine ⟨by rw [pullbackDiffCoeff_one_of_strict hv0 hv1, hb.1], fun m hm hnm r hr ↦ ?_⟩
  let N0 := m * p ^ r
  let N1 := m * p ^ (r - 1)
  have hmpr : N0 = p * N1 := by
    dsimp only [N0, N1]
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero (by omega : r ≠ 0)
    rw [Nat.add_sub_cancel, pow_succ]
    ring
  have hcomb : (p : ℤ_[p]) ^ r ∣ (pb N0 - a_p * pb N1) -
      ∑ e ∈ Finset.Icc 1 N1, (b (p * e) - a_p * b e) * C e N1 := by
    classical
    dsimp only [pb, C]
    rw [pullbackDiffCoeff_eq_sum hv0 b (Nat.mul_pos hm (pow_pos hp.out.pos r)),
      pullbackDiffCoeff_eq_sum hv0 b (Nat.mul_pos hm (pow_pos hp.out.pos (r - 1)))]
    change (p : ℤ_[p]) ^ r ∣ (∑ d ∈ Finset.Icc 1 N0, b d * C d N0 -
      a_p * ∑ e ∈ Finset.Icc 1 N1, b e * C e N1) -
      ∑ e ∈ Finset.Icc 1 N1, (b (p * e) - a_p * b e) * C e N1
    have hpart := (Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 N0) (fun d ↦ p ∣ d)
      (fun d ↦ b d * C d N0)).symm
    have hnd_dvd : (p : ℤ_[p]) ^ r ∣ ∑ d ∈ Finset.Icc 1 N0 with ¬ p ∣ d, b d * C d N0 :=
      Finset.dvd_sum fun d hd ↦ by
        rw [Finset.mem_filter, Finset.mem_Icc] at hd
        exact dvd_mul_of_dvd_right
          (pow_dvd_coordTransCoeff_of_not_dvd_padicInt v r hd.1.1 hd.2 hm) _
    have hbij : (∑ d ∈ Finset.Icc 1 N0 with p ∣ d, b d * C d N0) =
        ∑ e ∈ Finset.Icc 1 N1, b (p * e) * C (p * e) N0 := by
      have hb0 := bij_filter_dvd_Icc (N := N1) hp.out.pos (fun d ↦ b d * C d N0)
      rwa [← hmpr] at hb0
    have htrans : (p : ℤ_[p]) ^ r ∣ ∑ e ∈ Finset.Icc 1 N1, b (p * e) * (C (p * e) N0 - C e N1) :=
      Finset.dvd_sum fun e he ↦ by
        rw [Finset.mem_Icc] at he
        exact dvd_mul_of_dvd_right
          (pow_dvd_coordTransCoeff_mul_prime_sub_padicInt v he.1 hm hr) (b (p * e))
    have hsum_id : ∑ e ∈ Finset.Icc 1 N1, b (p * e) * C (p * e) N0 -
        a_p * ∑ e ∈ Finset.Icc 1 N1, b e * C e N1 -
        ∑ e ∈ Finset.Icc 1 N1, (b (p * e) - a_p * b e) * C e N1 =
        ∑ e ∈ Finset.Icc 1 N1, b (p * e) * (C (p * e) N0 - C e N1) := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [show (∑ d ∈ Finset.Icc 1 N0, b d * C d N0 - a_p * ∑ e ∈ Finset.Icc 1 N1, b e * C e N1) -
      ∑ e ∈ Finset.Icc 1 N1, (b (p * e) - a_p * b e) * C e N1 =
      (∑ e ∈ Finset.Icc 1 N1, b (p * e) * (C (p * e) N0 - C e N1)) +
      ∑ d ∈ Finset.Icc 1 N0 with ¬ p ∣ d, b d * C d N0 by
      rw [hpart, hbij]
      linear_combination hsum_id]
    exact dvd_add htrans hnd_dvd
  by_cases hr2 : 2 ≤ r
  · classical
    let E := Finset.Icc 1 N1
    let N2 := m * p ^ (r - 2)
    have hmpr1 : N1 = p * N2 := by
      dsimp only [N1, N2]
      rw [show r - 1 = (r - 2) + 1 by omega, pow_succ]
      ring
    have hcop_part : (p : ℤ_[p]) ^ r ∣ ∑ e ∈ E with ¬ p ∣ e, (b (p * e) - a_p * b e) * C e N1 :=
      Finset.dvd_sum fun e he ↦ by
        rw [Finset.mem_filter, Finset.mem_Icc] at he
        have hb1 : (p : ℤ_[p]) ^ 1 ∣ b (p * e) - a_p * b e := by
          simpa [hondaThreeTerm_def, heckePrev_one_of_not_dvd b he.2, mul_comm] using
            hb.2 e he.1.1 1 le_rfl
        have hprod := mul_dvd_mul hb1
          (pow_dvd_coordTransCoeff_of_not_dvd_padicInt v (r - 1) he.1.1 he.2 hm)
        rwa [← pow_add, show 1 + (r - 1) = r by omega] at hprod
    have hdiv_bij : (∑ e ∈ E with p ∣ e, (b (p * e) - a_p * b e) * C e N1) =
        ∑ f ∈ Finset.Icc 1 N2, (b (p * (p * f)) - a_p * b (p * f)) * C (p * f) N1 := by
      have hb0 := bij_filter_dvd_Icc (N := N2) hp.out.pos
        (fun e ↦ (b (p * e) - a_p * b e) * C e N1)
      dsimp only [E]
      rwa [← hmpr1] at hb0
    have hhonda_part : (p : ℤ_[p]) ^ r ∣
        ∑ f ∈ Finset.Icc 1 N2, hondaThreeTerm b a_p γ p f 2 * C (p * f) N1 :=
      Finset.dvd_sum fun f hf ↦ by
        rw [Finset.mem_Icc] at hf
        obtain ⟨u, t, hu_pos, hnu, hf_eq⟩ := exists_not_dvd_mul_pow hp.out hf.1
        have hh : (p : ℤ_[p]) ^ (t + 2) ∣ hondaThreeTerm b a_p γ p f 2 := by
          rw [hf_eq, hondaThreeTerm_mul_pow b a_p γ hp.out.pos u t (by omega : 1 ≤ 2)]
          exact hb.2 u hu_pos (t + 2) (by omega)
        by_cases htr : r - 1 ≤ t + 1
        · exact dvd_mul_of_dvd_left
            (dvd_trans (pow_dvd_pow (p : ℤ_[p]) (by omega : r ≤ t + 2)) hh) _
        · have hc := pow_dvd_coordTransCoeff_prime_pow_padicInt v hu_pos hnu hm
            (by omega : t + 1 ≤ r - 1)
          have hprod := mul_dvd_mul hh hc
          dsimp only [C, N1]
          rw [show p * f = u * p ^ (t + 1) by
            rw [hf_eq, pow_succ']
            ring]
          rwa [← pow_add, show t + 2 + (r - 1 - (t + 1)) = r by omega] at hprod
    have hgamma_shift : (p : ℤ_[p]) ^ r ∣
        ∑ f ∈ Finset.Icc 1 N2, γ * b f * C (p * f) N1 - γ * pb N2 := by
      dsimp only [pb, C, N1, N2]
      rw [pullbackDiffCoeff_eq_sum hv0 b (Nat.mul_pos hm (pow_pos hp.out.pos (r - 2))),
        Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.dvd_sum fun f hf ↦ ?_
      rw [Finset.mem_Icc] at hf
      have hc := pow_dvd_coordTransCoeff_mul_prime_sub_padicInt v hf.1 hm (by omega : 1 ≤ r - 1)
      rw [show r - 1 - 1 = r - 2 by omega] at hc
      have hm1 := mul_dvd_mul hγ hc
      have hprod : (p : ℤ_[p]) ^ r ∣ γ * (coordTransCoeff v (p * f) (m * p ^ (r - 1)) -
          coordTransCoeff v f (m * p ^ (r - 2))) := by
        rwa [← pow_succ', show r - 1 + 1 = r by omega] at hm1
      rw [show γ * b f * coordTransCoeff v (p * f) (m * p ^ (r - 1)) -
          γ * (b f * coordTransCoeff v f (m * p ^ (r - 2))) =
          b f * (γ * (coordTransCoeff v (p * f) (m * p ^ (r - 1)) -
            coordTransCoeff v f (m * p ^ (r - 2)))) by ring]
      exact dvd_mul_of_dvd_right hprod (b f)
    have hdiv_decomp : (∑ e ∈ E with p ∣ e, (b (p * e) - a_p * b e) * C e N1) =
        ∑ f ∈ Finset.Icc 1 N2, hondaThreeTerm b a_p γ p f 2 * C (p * f) N1 -
        ∑ f ∈ Finset.Icc 1 N2, γ * b f * C (p * f) N1 := by
      rw [hdiv_bij, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun f _ ↦ ?_
      rw [hondaThreeTerm_def, heckePrev_of_two_le b p f le_rfl, Nat.sub_self, pow_zero, mul_one,
        show f * p ^ 2 = p * (p * f) by ring, show f * p ^ (2 - 1) = p * f by simp [mul_comm]]
      ring
    have hE_part := (Finset.sum_filter_add_sum_filter_not E (fun e ↦ p ∣ e)
      (fun e ↦ (b (p * e) - a_p * b e) * C e N1)).symm
    rw [hondaThreeTerm_def, heckePrev_of_two_le _ p m hr2]
    change (p : ℤ_[p]) ^ r ∣ pb N0 - a_p * pb N1 + γ * pb N2
    have htot := dvd_add hcomb (dvd_add hcop_part (dvd_sub hhonda_part hgamma_shift))
    rwa [show ((pb N0 - a_p * pb N1) - ∑ e ∈ E, (b (p * e) - a_p * b e) * C e N1) +
      ((∑ e ∈ E with ¬ p ∣ e, (b (p * e) - a_p * b e) * C e N1) +
        ((∑ f ∈ Finset.Icc 1 N2, hondaThreeTerm b a_p γ p f 2 * C (p * f) N1) -
          (∑ f ∈ Finset.Icc 1 N2, γ * b f * C (p * f) N1 - γ * pb N2))) =
      pb N0 - a_p * pb N1 + γ * pb N2 by
      rw [hE_part, hdiv_decomp]
      ring] at htot
  · have hr1 : r = 1 := by omega
    subst hr1
    rw [hondaThreeTerm_def, heckePrev_one_of_not_dvd _ hnm, mul_zero, add_zero]
    have hsum_dvd : (p : ℤ_[p]) ^ 1 ∣ ∑ e ∈ Finset.Icc 1 N1, (b (p * e) - a_p * b e) * C e N1 := by
      rw [pow_one]
      refine Finset.dvd_sum fun e he ↦ ?_
      rw [Finset.mem_Icc] at he
      have hdvd_b : (p : ℤ_[p]) ∣ b (p * e) - a_p * b e := by
        by_cases hpe : p ∣ e
        · rcases hpe with ⟨f, rfl⟩
          have hf_pos : 1 ≤ f := by
            by_contra hlt
            rw [show f = 0 by omega, mul_zero] at he
            exact absurd he.1 (by omega)
          have hh2 := hb.2 f hf_pos 2 (by omega)
          rw [hondaThreeTerm_def, heckePrev_of_two_le b p f le_rfl, Nat.sub_self, pow_zero,
            mul_one] at hh2
          have hp2_dvd := dvd_trans (dvd_pow_self (p : ℤ_[p]) (by omega : 2 ≠ 0)) hh2
          have hsub_dvd := dvd_sub hp2_dvd (dvd_mul_of_dvd_left hγ (b f))
          rwa [show f * p ^ 2 = p * (p * f) by ring,
            show f * p ^ (2 - 1) = p * f by simp [mul_comm], add_sub_cancel_right] at hsub_dvd
        · simpa [hondaThreeTerm_def, heckePrev_one_of_not_dvd b hpe, mul_comm] using
            hb.2 e he.1 1 le_rfl
      exact dvd_mul_of_dvd_left hdvd_b _
    simpa [pb, N0, N1, sub_add_cancel] using dvd_add hcomb hsum_dvd
/-- **Honda–Katz Strict Coordinate Invariance Theorem**: over $\mathbb{Z}_p$, when $p \mid \gamma$
and $v(0) = 0, \mathrm{coeff}_1(v) = 1$, $\mathrm{pullbackDiffCoeff}\,v\,b$ is Honda iff $b$ is. -/
theorem isHondaDifferentialSeq_pullback_iff_padicInt {p : ℕ} [hp : Fact p.Prime] {a_p γ : ℤ_[p]}
    (hγ : (p : ℤ_[p]) ∣ γ) {v : PowerSeries ℤ_[p]} (hv0 : PowerSeries.constantCoeff v = 0)
    (hv1 : PowerSeries.coeff 1 v = 1) (b : ℕ → ℤ_[p]) :
    IsHondaDifferentialSeq p a_p γ (pullbackDiffCoeff v b) ↔
      IsHondaDifferentialSeq p a_p γ b := by
  refine ⟨fun hpb ↦ ?_, fun hb ↦ hb.pullback_padicInt hγ hv0 hv1⟩
  have hv_unit : IsUnit (PowerSeries.coeff 1 v) := hv1 ▸ isUnit_one
  let w := v.substInvOfIsUnit hv_unit
  have hw0 : PowerSeries.constantCoeff w = 0 := v.constantCoeff_substInvOfIsUnit hv_unit
  have hw1 : PowerSeries.coeff 1 w = 1 := by
    rw [v.coeff_one_substInvOfIsUnit hv_unit]
    have hu1 : hv_unit.unit = 1 := Units.ext (by rw [IsUnit.unit_spec, hv1, Units.val_one])
    simp [hu1]
  have hback := hpb.pullback_padicInt hγ hw0 hw1
  rw [← pullbackDiffCoeff_subst (PowerSeries.HasSubst.of_constantCoeff_zero' hv0)
      (PowerSeries.HasSubst.of_constantCoeff_zero' hw0) b,
    v.subst_substInvOfIsUnit_right hv0 hv_unit,
    isHondaDifferentialSeq_iff_not_dvd hp.out] at hback
  rw [isHondaDifferentialSeq_iff_not_dvd hp.out]
  refine ⟨by simpa [pullbackDiffCoeff_X b le_rfl] using hback.1, fun m hm hnm r hr ↦ ?_⟩
  have hhr := hback.2 m hm hnm r hr
  have heq : hondaThreeTerm (pullbackDiffCoeff PowerSeries.X b) a_p γ p m r =
      hondaThreeTerm b a_p γ p m r := by
    rw [hondaThreeTerm_def, hondaThreeTerm_def,
      pullbackDiffCoeff_X b (Nat.mul_pos hm (pow_pos hp.out.pos r)),
      pullbackDiffCoeff_X b (Nat.mul_pos hm (pow_pos hp.out.pos (r - 1)))]
    congr 2
    by_cases hr2 : 2 ≤ r
    · rw [heckePrev_of_two_le _ p m hr2, heckePrev_of_two_le _ p m hr2,
        pullbackDiffCoeff_X b (Nat.mul_pos hm (pow_pos hp.out.pos (r - 2)))]
    · obtain rfl : r = 1 := by omega
      rw [heckePrev_one_of_not_dvd _ hnm, heckePrev_one_of_not_dvd _ hnm]
  rwa [heq] at hhr

end HondaDifferentials

/-! ### 6. Classical ground examples and supersingular sharpness counterexamples -/

section ExamplesAndSharpness
/-- Eisenstein unit-root splitting $(1, p^{k-1})$ of $T^2 - (1 + p^{k-1})T + p^{k-1}$. -/
theorem isUnitRootSplitting_eisenstein {R : Type*} [CommRing R] (p k : ℕ) :
    IsUnitRootSplitting (1 + (p : R) ^ (k - 1)) ((p : R) ^ (k - 1)) 1 ((p : R) ^ (k - 1)) :=
  ⟨isUnit_one, rfl, one_mul _⟩
/-- Ordinary CM splitting with trace $a_p = -2$ for every odd prime $p$ and $k \ge 2$. -/
theorem exists_isUnitRootSplitting_trace_neg_two {p k : ℕ} [hp : Fact p.Prime] (hp2 : p ≠ 2)
    (hk : 2 ≤ k) (ε : ℤ_[p]) :
    ∃ α β : ℤ_[p], IsUnitRootSplitting (-2 : ℤ_[p]) (ε * (p : ℤ_[p]) ^ (k - 1)) α β := by
  have ha : IsUnit (-2 : ℤ_[p]) := by
    rw [isUnit_padicInt_iff_not_dvd, show (-2 : ℤ_[p]) = ((-2 : ℤ) : ℤ_[p]) by norm_num,
      ← pow_one (p : ℤ_[p]), PadicInt.pow_p_dvd_int_iff, pow_one, dvd_neg]
    intro hdvd
    exact hp2 ((Nat.dvd_prime Nat.prime_two).mp (Int.ofNat_dvd.mp hdvd)
      |>.resolve_left hp.out.ne_one)
  exact ⟨padicUnitRoot hk ha ε, padicVersatileRoot hk ha ε, isUnitRootSplitting_padic hk ha ε⟩
/-- Ordinary CM splitting with trace $a_p = 4$ for every odd prime $p$ and $k \ge 2$. -/
theorem exists_isUnitRootSplitting_trace_four {p k : ℕ} [hp : Fact p.Prime] (hp2 : p ≠ 2)
    (hk : 2 ≤ k) (ε : ℤ_[p]) :
    ∃ α β : ℤ_[p], IsUnitRootSplitting (4 : ℤ_[p]) (ε * (p : ℤ_[p]) ^ (k - 1)) α β := by
  have ha : IsUnit (4 : ℤ_[p]) := by
    rw [isUnit_padicInt_iff_not_dvd, show (4 : ℤ_[p]) = (((2 : ℕ) ^ 2 : ℤ) : ℤ_[p]) by norm_num,
      ← pow_one (p : ℤ_[p]), PadicInt.pow_p_dvd_int_iff, pow_one]
    intro hdvd
    have hp_two : p ∣ 2 := hp.out.dvd_of_dvd_pow (Int.ofNat_dvd.mp hdvd)
    exact hp2 ((Nat.dvd_prime Nat.prime_two).mp hp_two |>.resolve_left hp.out.ne_one)
  exact ⟨padicUnitRoot hk ha ε, padicVersatileRoot hk ha ε, isUnitRootSplitting_padic hk ha ε⟩
/-- Normalized differential sequence $b(n) = 1$ ($n \ge 1$) of the multiplicative group. -/
def multGroupLogCoeff {R : Type*} [CommRing R] (n : ℕ) : R := if n = 0 then 0 else 1
/-- Over any commutative ring $R$ and $p \ge 1$, `multGroupLogCoeff` is a Honda sequence. -/
theorem isHondaDifferentialSeq_multGroupLogCoeff {R : Type*} [CommRing R] {p : ℕ} (hp : 1 ≤ p) :
    IsHondaDifferentialSeq p (1 + (p : R)) (p : R) (multGroupLogCoeff (R := R)) := by
  refine ⟨by simp [multGroupLogCoeff], fun m hm r hr ↦ ?_⟩
  have h1 : m * p ^ r ≠ 0 := Nat.ne_of_gt (Nat.mul_pos hm (pow_pos hp r))
  have h2 : m * p ^ (r - 1) ≠ 0 := Nat.ne_of_gt (Nat.mul_pos hm (pow_pos hp (r - 1)))
  rw [hondaThreeTerm_def]
  simp only [multGroupLogCoeff, h1, h2, ↓reduceIte]
  by_cases hr2 : 2 ≤ r
  · have h3 : m * p ^ (r - 2) ≠ 0 := Nat.ne_of_gt (Nat.mul_pos hm (pow_pos hp (r - 2)))
    rw [heckePrev_of_two_le _ p m hr2]
    simp only [multGroupLogCoeff, h3, ↓reduceIte]
    rw [show (1 : R) - (1 + (p : R)) * 1 + (p : R) * 1 = 0 by ring]
    exact dvd_zero _
  · obtain rfl : r = 1 := by omega
    by_cases hpm : p ∣ m
    · rcases hpm with ⟨q, hq⟩
      have hq0 : m / p ≠ 0 := by
        rw [hq, Nat.mul_div_cancel_left q hp]
        intro hz
        rw [hz, mul_zero] at hq
        omega
      rw [heckePrev_one_of_dvd _ ⟨q, hq⟩]
      simp only [multGroupLogCoeff, hq0, ↓reduceIte]
      rw [show (1 : R) - (1 + (p : R)) * 1 + (p : R) * 1 = 0 by ring]
      exact dvd_zero _
    · rw [heckePrev_one_of_not_dvd _ hpm, mul_zero, add_zero, pow_one]
      exact ⟨-1, by ring⟩
/-- Quadratic coordinate pullback $\mathrm{pullbackDiffCoeff}(X + X^2, b)$ over $\mathbb{Z}_p$. -/
noncomputable def quadCoordMultGroupCoeff (p : ℕ) [Fact p.Prime] : ℕ → ℤ_[p] :=
  pullbackDiffCoeff (PowerSeries.X + PowerSeries.X ^ 2) multGroupLogCoeff
/-- Explicit second coefficient $\tilde{b}(2) = 3$ for `quadCoordMultGroupCoeff`. -/
theorem quadCoordMultGroupCoeff_two (p : ℕ) [Fact p.Prime] :
    quadCoordMultGroupCoeff p 2 = 3 := by
  let v : PowerSeries ℤ_[p] := PowerSeries.X + PowerSeries.X ^ 2
  have hv0 : PowerSeries.constantCoeff v = 0 := by simp [v]
  rw [quadCoordMultGroupCoeff, pullbackDiffCoeff_eq_sum hv0 _ (by decide : 1 ≤ 2),
    show Finset.Icc 1 2 = ({1, 2} : Finset ℕ) by decide, Finset.sum_pair (by decide)]
  have hc1 : coordTransCoeff v 1 2 = 2 := by
    rw [coordTransCoeff_def, Nat.sub_self, pow_zero, one_mul]
    simp [v, PowerSeries.coeff_X]
  have hc2 : coordTransCoeff v 2 2 = 1 := by
    apply mul_left_cancel₀ (show ((2 : ℕ) : ℤ_[p]) ≠ 0 by norm_num)
    rw [natCast_mul_coordTransCoeff v (by decide : 1 ≤ 2) (by decide : 1 ≤ 2),
      show v ^ 2 = PowerSeries.X ^ 2 + 2 * PowerSeries.X ^ 3 + PowerSeries.X ^ 4 by
        dsimp only [v]
        ring]
    simp [PowerSeries.coeff_X_pow]
  rw [hc1, hc2]
  simp only [multGroupLogCoeff, Nat.one_ne_zero, OfNat.ofNat_ne_zero, ↓reduceIte]
  norm_num
/-- `quadCoordMultGroupCoeff p` is a non-constant `IsHondaDifferentialSeq` over `ℤ_[p]`. -/
theorem isHondaDifferentialSeq_quadCoordMultGroupCoeff (p : ℕ) [hp : Fact p.Prime] :
    IsHondaDifferentialSeq p (1 + (p : ℤ_[p])) (p : ℤ_[p]) (quadCoordMultGroupCoeff p) :=
  (isHondaDifferentialSeq_multGroupLogCoeff (R := ℤ_[p]) hp.out.pos).pullback_padicInt dvd_rfl
    (by simp) (by simp [PowerSeries.coeff_X])
/-- Prime-power Euler–Lucas sequence $b(n) = u_{v_p(n)}$ ($n \ge 1$, $b(0) = 0$). -/
noncomputable def eulerLucasPrimeSeq {R : Type*} [CommRing R] (p : ℕ) (a_p γ : R) (n : ℕ) : R :=
  if n = 0 then 0 else eulerLucasSeq a_p γ (multiplicity p n)
/-- For prime $p$, `eulerLucasPrimeSeq p a_p γ` annihilates `hondaThreeTerm` identically. -/
theorem hondaThreeTerm_eulerLucasPrimeSeq_eq_zero {R : Type*} [CommRing R] {p : ℕ} (hp : p.Prime)
    (a_p γ : R) {m r : ℕ} (hm : 1 ≤ m) (hr : 1 ≤ r) :
    hondaThreeTerm (eulerLucasPrimeSeq p a_p γ) a_p γ p m r = 0 := by
  obtain ⟨u, t, hu_pos, hnu, rfl⟩ := exists_not_dvd_mul_pow hp hm
  have hu0 : u ≠ 0 := by omega
  have hval : ∀ k : ℕ, multiplicity p (u * p ^ k) = k := fun k ↦
    multiplicity_eq_of_dvd_of_not_dvd (dvd_mul_left (p ^ k) u) fun ⟨q, hq⟩ ↦
      hnu ⟨q, Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos k) (by
        calc
          p ^ k * u = u * p ^ k := mul_comm _ _
          _ = p ^ (k + 1) * q := hq
          _ = p ^ k * (p * q) := by
            rw [pow_succ]
            ring)⟩
  rw [hondaThreeTerm_mul_pow _ a_p γ hp.pos u t hr, hondaThreeTerm_def]
  have hn1 : u * p ^ (t + r) ≠ 0 := mul_ne_zero hu0 (pow_ne_zero _ hp.ne_zero)
  have hn2 : u * p ^ (t + r - 1) ≠ 0 := mul_ne_zero hu0 (pow_ne_zero _ hp.ne_zero)
  by_cases htr2 : 2 ≤ t + r
  · have hn3 : u * p ^ (t + r - 2) ≠ 0 := mul_ne_zero hu0 (pow_ne_zero _ hp.ne_zero)
    rw [heckePrev_of_two_le _ p u htr2]
    simp only [eulerLucasPrimeSeq, hn1, hn2, hn3, ↓reduceIte, hval]
    obtain ⟨s, _⟩ := Nat.exists_eq_add_of_le htr2
    rw [show t + r - 2 = s by omega, show t + r - 1 = s + 1 by omega,
      show t + r = s + 2 by omega, eulerLucasSeq_add_two]
    ring
  · have ht0 : t = 0 := by omega
    have hr1 : r = 1 := by omega
    subst ht0 hr1
    rw [zero_add, Nat.sub_self, heckePrev_one_of_not_dvd _ hnu, mul_zero, add_zero]
    simp only [eulerLucasPrimeSeq, hn1, hn2, ↓reduceIte, hval, eulerLucasSeq_one,
      eulerLucasSeq_zero, mul_one, sub_self]
/-- For prime $p$, `eulerLucasPrimeSeq p a_p γ` satisfies `IsHondaDifferentialSeq p a_p γ`. -/
theorem isHondaDifferentialSeq_eulerLucasPrimeSeq {R : Type*} [CommRing R] {p : ℕ} (hp : p.Prime)
    (a_p γ : R) : IsHondaDifferentialSeq p a_p γ (eulerLucasPrimeSeq p a_p γ) := by
  refine ⟨by simp [eulerLucasPrimeSeq, multiplicity_one_right], fun m hm r hr ↦ ?_⟩
  rw [hondaThreeTerm_eulerLucasPrimeSeq_eq_zero hp a_p γ hm hr]
  exact dvd_zero _
/-- **Necessity of ordinarity**: no unit root in $\mathbb{Z}_p^\times$ when $p \mid a_p$. -/
theorem not_exists_unitRoot_of_dvd_trace {p k : ℕ} [Fact p.Prime] (hk : 2 ≤ k) {a_p : ℤ_[p]}
    (h_nonord : (p : ℤ_[p]) ∣ a_p) (ε : ℤ_[p]) :
    ¬ ∃ α : ℤ_[p], IsUnit α ∧ (frobPoly a_p ε p k).eval α = 0 := by
  rintro ⟨α, hα_unit, hev⟩
  rw [eval_frobPoly] at hev
  have hsq : α ^ 2 = a_p * α - ε * (p : ℤ_[p]) ^ (k - 1) := by linear_combination hev
  have hdvd_sq : (p : ℤ_[p]) ∣ α ^ 2 := by
    rw [hsq]
    exact dvd_sub (dvd_mul_of_dvd_left h_nonord α)
      (dvd_mul_of_dvd_right (dvd_pow_self (p : ℤ_[p]) (by omega)) ε)
  exact (isUnit_padicInt_iff_not_dvd α).mp hα_unit (PadicInt.prime_p.dvd_of_dvd_pow hdvd_sq)
/-- **Supersingular counterexample**: when $a_p = 0$ and $k \ge 2$, $T^2 + \varepsilon p^{k-1}$
admits no unit root in $\mathbb{Z}_p^\times$. -/
theorem not_exists_unitRoot_supersingular {p k : ℕ} [Fact p.Prime] (hk : 2 ≤ k) (ε : ℤ_[p]) :
    ¬ ∃ α : ℤ_[p], IsUnit α ∧ (frobPoly 0 ε p k).eval α = 0 :=
  not_exists_unitRoot_of_dvd_trace hk (dvd_zero _) ε
/-- **Sharpness of the Honda exponent $p^r$**: at $(m, r) = (1, 1)$, the Honda expression for
`multGroupLogCoeff` over $\mathbb{Z}$ equals $-p$ and is not divisible by $p^2$. -/
theorem not_sq_dvd_hondaThreeTerm_multGroupLogCoeff {p : ℕ} (hp : p.Prime) :
    ¬ (p : ℤ) ^ 2 ∣ hondaThreeTerm (multGroupLogCoeff (R := ℤ)) (1 + (p : ℤ)) (p : ℤ) p 1 1 := by
  rw [hondaThreeTerm_def, pow_one, pow_zero, one_mul, one_mul,
    heckePrev_one_of_not_dvd _ hp.not_dvd_one, mul_zero, add_zero]
  simp only [multGroupLogCoeff, hp.ne_zero, Nat.one_ne_zero, ↓reduceIte]
  rw [show (1 : ℤ) - (1 + (p : ℤ)) * 1 = -(p : ℤ) by ring]
  rintro ⟨q, hq⟩
  have h1 : (p : ℤ) * q = -1 :=
    mul_left_cancel₀ (Nat.cast_ne_zero.mpr hp.ne_zero) (by linear_combination -hq)
  exact hp.not_dvd_one (Int.ofNat_dvd.mp ⟨-q, by linear_combination h1⟩)

end ExamplesAndSharpness

end ModularForm.CrystallineFrobenius
