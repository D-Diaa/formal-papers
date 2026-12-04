module

public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Dyadic Transfer Resolvent Operator on $[0, 1]$

This module develops the dyadic transfer (Ruelle--Perron--Frobenius) resolvent operator on
$[0, 1]$ associated with the doubling map $t \mapsto 2t \bmod 1$. For $\rho \in L^1([0, 1])$,
$$\tau_n(\rho)(t) := \frac{1}{2 \cdot 4^n} \sum_{k = 0}^{2^n - 1}
  \rho\!\left(\frac{t + k}{2^n}\right), \qquad
  \psi_n(\rho)(t) := \sum_{i = 0}^n \tau_i(\rho)(t), \qquad
  \psi(\rho)(t) := \sum_{n = 0}^\infty \tau_n(\rho)(t).$$
The partial sums satisfy the two-branch recurrence
$\psi_{n + 1}(\rho)(t) = \frac{1}{2}\rho(t) + \frac{1}{4}\bigl(\psi_n(\rho)(t / 2)
  + \psi_n(\rho)((t + 1) / 2)\bigr)$,
converge to $\psi(\rho)$ in $L^1([0, 1])$ and almost everywhere on $[0, 1]$, and solve the dyadic
transfer functional equation
$\rho(t) = 2\psi(\rho)(t) - \frac{1}{2}\bigl(\psi(\rho)(t / 2) + \psi(\rho)((t + 1) / 2)\bigr)$
almost everywhere (everywhere on $[0, 1]$ when $\rho$ is bounded), with total mass
$\int_{[0, 1]} \psi(\rho) = \int_{[0, 1]} \rho$, first-moment half-interval identities,
$1$-periodic test-function duality, and sharpness counterexamples via `dyadicSpikeDensity`.

## Main declarations

- `MeasureTheory.dyadicResolventTerm`, `MeasureTheory.dyadicResolventPartialSum`,
  `MeasureTheory.dyadicResolventWeight`, `MeasureTheory.dyadicResolventPartialSum_eq_sum_term`,
  `MeasureTheory.dyadicResolventWeight_const_one`: definitions, `@[simp, grind =]` API, closed-form
  expansion, nonnegativity, and monotonicity.
- `MeasureTheory.integrableOn_comp_div_two_Icc`,
  `MeasureTheory.integrableOn_comp_add_one_div_two_Icc`,
  `MeasureTheory.setIntegral_Icc_comp_div_two`,
  `MeasureTheory.setIntegral_Icc_comp_add_one_div_two`: half-interval affine shift lemmas.
- `MeasureTheory.integrableOn_dyadicResolventTerm`,
  `MeasureTheory.setIntegral_dyadicResolventTerm_Icc`,
  `MeasureTheory.setIntegral_abs_dyadicResolventTerm_Icc_le`,
  `MeasureTheory.integrableOn_dyadicResolventPartialSum`,
  `MeasureTheory.setIntegral_dyadicResolventPartialSum_Icc`,
  `MeasureTheory.setIntegral_abs_dyadicResolventPartialSum_sub_le`,
  `MeasureTheory.setIntegral_abs_dyadicResolventPartialSum_sub_eq_of_nonneg`,
  `MeasureTheory.ae_summable_dyadicResolventTerm`,
  `MeasureTheory.integrableOn_dyadicResolventWeight`, `MeasureTheory.dyadicResolventWeight_nonneg`,
  `MeasureTheory.tendsto_setIntegral_abs_dyadicResolventPartialSum_sub`: $L^1([0, 1])$ theory.
- `MeasureTheory.dyadicResolventWeight_functional_eq_of_summable`,
  `MeasureTheory.dyadicResolventWeight_functional_eq_ae`,
  `MeasureTheory.dyadicResolventWeight_functional_eq_of_bounded`,
  `MeasureTheory.setIntegral_dyadicResolventWeight_Icc`,
  `MeasureTheory.setIntegral_dyadicResolventWeight_Icc_half_one`,
  `MeasureTheory.setIntegral_dyadicResolventWeight_Icc_zero_half`,
  `MeasureTheory.integrableOn_mul_dyadicResolventWeight`,
  `MeasureTheory.hasSum_setIntegral_periodic_comp_two_pow_mul`: functional equation, half-interval
  moment identities, and $1$-periodic test-function duality.
- `MeasureTheory.dyadicSpikeDensity`,
  `MeasureTheory.exists_integrable_not_summable_dyadicResolventTerm`,
  `MeasureTheory.exists_integrable_no_nonneg_pointwise_dyadicResolvent_solution`: sharpness
  counterexamples for unbounded unit-mass densities in $L^1([0, 1])$.
-/

open Filter Set
open scoped Topology

namespace MeasureTheory

/-! ### Definitions and basic algebraic API -/

section Definitions

private lemma sum_range_two_mul (f : ℕ → ℝ) (m : ℕ) :
    ∑ k ∈ Finset.range (2 * m), f k = ∑ k ∈ Finset.range m, (f (2 * k) + f (2 * k + 1)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hmul : 2 * (m + 1) = (2 * m + 1) + 1 := by omega
    rw [hmul, Finset.sum_range_succ, Finset.sum_range_succ, ih, Finset.sum_range_succ]; ring

/-- The $n$-th term $\frac{1}{2 \cdot 4^n} \sum_{k = 0}^{2^n - 1} \rho\bigl(\frac{t + k}{2^n}\bigr)$
of the dyadic transfer resolvent series on $[0, 1]$. -/
@[expose] public noncomputable def dyadicResolventTerm (ρ : ℝ → ℝ) (n : ℕ) (t : ℝ) : ℝ :=
  (1 / (2 * (4 : ℝ) ^ n)) * ∑ k ∈ Finset.range (2 ^ n), ρ ((t + (k : ℝ)) / (2 : ℝ) ^ n)

/-- Definitional unfolding lemma for `dyadicResolventTerm`. -/
public theorem dyadicResolventTerm_def (ρ : ℝ → ℝ) (n : ℕ) (t : ℝ) :
    dyadicResolventTerm ρ n t =
      (1 / (2 * (4 : ℝ) ^ n)) * ∑ k ∈ Finset.range (2 ^ n), ρ ((t + (k : ℝ)) / (2 : ℝ) ^ n) := rfl

@[simp, grind =]
public theorem dyadicResolventTerm_zero (ρ : ℝ → ℝ) (t : ℝ) :
    dyadicResolventTerm ρ 0 t = ρ t / 2 := by
  simp only [dyadicResolventTerm, pow_zero, mul_one, Finset.range_one, Finset.sum_singleton,
    Nat.cast_zero, add_zero, div_one]; ring

/-- One-step dyadic transfer recurrence for `dyadicResolventTerm`:
$\tau_{n + 1}(\rho)(t) = \frac{1}{4}\bigl(\tau_n(\rho)(t / 2) + \tau_n(\rho)((t + 1) / 2)\bigr)$. -/
public theorem dyadicResolventTerm_succ (ρ : ℝ → ℝ) (n : ℕ) (t : ℝ) :
    dyadicResolventTerm ρ (n + 1) t =
      (dyadicResolventTerm ρ n (t / 2) + dyadicResolventTerm ρ n ((t + 1) / 2)) / 4 := by
  simp only [dyadicResolventTerm]
  have hsum : ∑ k ∈ Finset.range (2 ^ (n + 1)), ρ ((t + (k : ℝ)) / (2 : ℝ) ^ (n + 1)) =
      ∑ k ∈ Finset.range (2 ^ n),
        (ρ ((t / 2 + (k : ℝ)) / (2 : ℝ) ^ n) + ρ (((t + 1) / 2 + (k : ℝ)) / (2 : ℝ) ^ n)) := by
    rw [pow_succ', sum_range_two_mul]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    congr 1 <;> (congr 1; push_cast; rw [pow_succ']; ring)
  rw [hsum, Finset.sum_add_distrib, pow_succ]; ring

@[simp, grind =]
public theorem dyadicResolventTerm_const_one (n : ℕ) (t : ℝ) :
    dyadicResolventTerm (fun _ ↦ 1) n t = 1 / (2 : ℝ) ^ (n + 1) := by
  simp only [dyadicResolventTerm, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one,
    Nat.cast_pow, Nat.cast_ofNat]
  have h4 : (4 : ℝ) ^ n = (2 : ℝ) ^ n * (2 : ℝ) ^ n := by rw [← mul_pow]; norm_num
  have h2 : (2 : ℝ) ^ n ≠ 0 := by positivity
  rw [h4, pow_succ']; field_simp

private lemma dyadic_point_mem_Icc {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) {n k : ℕ}
    (hk : k ∈ Finset.range (2 ^ n)) : (t + (k : ℝ)) / (2 : ℝ) ^ n ∈ Icc (0 : ℝ) 1 := by
  have hk_le : (k : ℝ) + 1 ≤ (2 : ℝ) ^ n := by exact_mod_cast Finset.mem_range.mp hk
  have hpos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  exact ⟨div_nonneg (by linarith [ht.1, Nat.cast_nonneg (α := ℝ) k]) hpos.le,
    (div_le_one hpos).mpr (by linarith [ht.2])⟩

/-- Nonnegativity of `dyadicResolventTerm` on $[0, 1]$ when $\rho \ge 0$ on $[0, 1]$. -/
public theorem dyadicResolventTerm_nonneg {ρ : ℝ → ℝ} (hρ : ∀ s ∈ Icc (0 : ℝ) 1, 0 ≤ ρ s)
    (n : ℕ) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : 0 ≤ dyadicResolventTerm ρ n t := by
  rw [dyadicResolventTerm_def]
  exact mul_nonneg (by positivity)
    (Finset.sum_nonneg fun k hk ↦ hρ _ (dyadic_point_mem_Icc ht hk))

/-- Pointwise triangle inequality $|\tau_n(\rho)(t)| \le \tau_n(|\rho|)(t)$. -/
public theorem abs_dyadicResolventTerm_le (ρ : ℝ → ℝ) (n : ℕ) (t : ℝ) :
    |dyadicResolventTerm ρ n t| ≤ dyadicResolventTerm (fun s ↦ |ρ s|) n t := by
  rw [dyadicResolventTerm_def, dyadicResolventTerm_def, abs_mul,
    abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / (2 * (4 : ℝ) ^ n))]
  exact mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)

/-- Pointwise geometric decay $|\tau_n(\rho)(t)| \le M / 2^{n + 1}$ on $[0, 1]$ when
$|\rho| \le M$ on $[0, 1]$. -/
public theorem abs_dyadicResolventTerm_le_of_bounded {ρ : ℝ → ℝ} {M : ℝ}
    (hM : ∀ s ∈ Icc (0 : ℝ) 1, |ρ s| ≤ M) (n : ℕ) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    |dyadicResolventTerm ρ n t| ≤ M / (2 : ℝ) ^ (n + 1) := by
  refine (abs_dyadicResolventTerm_le ρ n t).trans ?_
  have hsum : ∑ k ∈ Finset.range (2 ^ n), |ρ ((t + (k : ℝ)) / (2 : ℝ) ^ n)| ≤
      ∑ _k ∈ Finset.range (2 ^ n), M :=
    Finset.sum_le_sum fun k hk ↦ hM _ (dyadic_point_mem_Icc ht hk)
  have hle : dyadicResolventTerm (fun s ↦ |ρ s|) n t ≤ M * dyadicResolventTerm (fun _ ↦ 1) n t := by
    rw [dyadicResolventTerm_def, dyadicResolventTerm_def]
    calc (1 / (2 * (4 : ℝ) ^ n)) * ∑ k ∈ Finset.range (2 ^ n), |ρ ((t + (k : ℝ)) / (2 : ℝ) ^ n)|
        ≤ (1 / (2 * (4 : ℝ) ^ n)) * ∑ _k ∈ Finset.range (2 ^ n), M :=
          mul_le_mul_of_nonneg_left hsum (by positivity)
      _ = M * ((1 / (2 * (4 : ℝ) ^ n)) * ∑ _k ∈ Finset.range (2 ^ n), (1 : ℝ)) := by
          simp [Finset.sum_const]; ring
  rwa [dyadicResolventTerm_const_one, mul_one_div] at hle

/-- The $n$-th partial sum $\psi_n(\rho)$ of the dyadic transfer resolvent, defined recursively by
$\psi_0(\rho)(t) = \rho(t) / 2$ and
$\psi_{n + 1}(\rho)(t) = \rho(t) / 2 + \bigl(\psi_n(\rho)(t / 2) +
  \psi_n(\rho)((t + 1) / 2)\bigr) / 4$. -/
@[expose] public noncomputable def dyadicResolventPartialSum (ρ : ℝ → ℝ) : ℕ → ℝ → ℝ
  | 0 => fun t ↦ ρ t / 2
  | n + 1 => fun t ↦
      ρ t / 2 +
        (dyadicResolventPartialSum ρ n (t / 2) + dyadicResolventPartialSum ρ n ((t + 1) / 2)) / 4

@[simp, grind =]
public theorem dyadicResolventPartialSum_zero (ρ : ℝ → ℝ) (t : ℝ) :
    dyadicResolventPartialSum ρ 0 t = ρ t / 2 := rfl

@[simp, grind =]
public theorem dyadicResolventPartialSum_succ (ρ : ℝ → ℝ) (n : ℕ) (t : ℝ) :
    dyadicResolventPartialSum ρ (n + 1) t =
      ρ t / 2 +
        (dyadicResolventPartialSum ρ n (t / 2) + dyadicResolventPartialSum ρ n ((t + 1) / 2)) / 4 :=
  rfl

/-- Closed-form finite-sum expansion of the recurrence partial sum:
$\psi_n(\rho)(t) = \sum_{i = 0}^n \tau_i(\rho)(t)$. -/
public theorem dyadicResolventPartialSum_eq_sum_term (ρ : ℝ → ℝ) (n : ℕ) (t : ℝ) :
    dyadicResolventPartialSum ρ n t = ∑ i ∈ Finset.range (n + 1), dyadicResolventTerm ρ i t := by
  induction n generalizing t with
  | zero => simp
  | succ n ih =>
    rw [dyadicResolventPartialSum_succ, ih (t / 2), ih ((t + 1) / 2),
      ← Finset.sum_add_distrib, Finset.sum_div, ← dyadicResolventTerm_zero ρ t]
    have hshift : ∑ i ∈ Finset.range (n + 1),
          (dyadicResolventTerm ρ i (t / 2) + dyadicResolventTerm ρ i ((t + 1) / 2)) / 4 =
        ∑ i ∈ Finset.range (n + 1), dyadicResolventTerm ρ (i + 1) t :=
      Finset.sum_congr rfl fun i _ ↦ (dyadicResolventTerm_succ ρ i t).symm
    rw [hshift, add_comm, ← Finset.sum_range_succ' (f := fun i ↦ dyadicResolventTerm ρ i t)]

/-- Additive step identity $\psi_{n + 1}(\rho)(t) = \psi_n(\rho)(t) + \tau_{n + 1}(\rho)(t)$. -/
theorem dyadicResolventPartialSum_succ_eq_add_term (ρ : ℝ → ℝ) (n : ℕ) (t : ℝ) :
    dyadicResolventPartialSum ρ (n + 1) t =
      dyadicResolventPartialSum ρ n t + dyadicResolventTerm ρ (n + 1) t := by
  rw [dyadicResolventPartialSum_eq_sum_term, dyadicResolventPartialSum_eq_sum_term,
    Finset.sum_range_succ]

/-- Nonnegativity of `dyadicResolventPartialSum` on $[0, 1]$ when $\rho \ge 0$ on $[0, 1]$. -/
theorem dyadicResolventPartialSum_nonneg {ρ : ℝ → ℝ} (hρ : ∀ s ∈ Icc (0 : ℝ) 1, 0 ≤ ρ s)
    (n : ℕ) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : 0 ≤ dyadicResolventPartialSum ρ n t := by
  rw [dyadicResolventPartialSum_eq_sum_term]
  exact Finset.sum_nonneg fun i _ ↦ dyadicResolventTerm_nonneg hρ i ht

/-- One-step monotonicity $\psi_n(\rho)(t) \le \psi_{n + 1}(\rho)(t)$ on $[0, 1]$ when
$\rho \ge 0$ on $[0, 1]$. -/
theorem dyadicResolventPartialSum_le_succ {ρ : ℝ → ℝ} (hρ : ∀ s ∈ Icc (0 : ℝ) 1, 0 ≤ ρ s)
    (n : ℕ) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    dyadicResolventPartialSum ρ n t ≤ dyadicResolventPartialSum ρ (n + 1) t := by
  rw [dyadicResolventPartialSum_succ_eq_add_term]
  linarith [dyadicResolventTerm_nonneg hρ (n + 1) ht]

/-- Monotonicity $\psi_n(\rho)(t) \le \psi_m(\rho)(t)$ for $n \le m$ on $[0, 1]$ when
$\rho \ge 0$ on $[0, 1]$. -/
theorem dyadicResolventPartialSum_mono {ρ : ℝ → ℝ} (hρ : ∀ s ∈ Icc (0 : ℝ) 1, 0 ≤ ρ s)
    {n m : ℕ} (hnm : n ≤ m) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    dyadicResolventPartialSum ρ n t ≤ dyadicResolventPartialSum ρ m t := by
  induction hnm with
  | refl => exact le_rfl
  | step _ ih => exact ih.trans (dyadicResolventPartialSum_le_succ hρ _ ht)

/-- The dyadic transfer resolvent weight
$\psi(\rho)(t) := \sum_{n = 0}^\infty \tau_n(\rho)(t)$. -/
noncomputable def dyadicResolventWeight (ρ : ℝ → ℝ) (t : ℝ) : ℝ :=
  ∑' n : ℕ, dyadicResolventTerm ρ n t

/-- Definitional unfolding lemma for `dyadicResolventWeight`. -/
theorem dyadicResolventWeight_def (ρ : ℝ → ℝ) (t : ℝ) :
    dyadicResolventWeight ρ t = ∑' n : ℕ, dyadicResolventTerm ρ n t := rfl

@[simp, grind =]
theorem dyadicResolventWeight_const_one (t : ℝ) : dyadicResolventWeight (fun _ ↦ 1) t = 1 := by
  rw [dyadicResolventWeight_def]
  have hterm : (fun n : ℕ ↦ dyadicResolventTerm (fun _ ↦ 1) n t) =
      fun n : ℕ ↦ (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ n := by
    ext n; rw [dyadicResolventTerm_const_one, pow_succ', one_div_pow]; ring
  rw [hterm, tsum_mul_left, tsum_geometric_two]; norm_num

/-- Nonnegativity of `dyadicResolventWeight` on $[0, 1]$ when $\rho \ge 0$ on $[0, 1]$. -/
theorem dyadicResolventWeight_nonneg {ρ : ℝ → ℝ} (hρ : ∀ s ∈ Icc (0 : ℝ) 1, 0 ≤ ρ s)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : 0 ≤ dyadicResolventWeight ρ t :=
  tsum_nonneg fun n ↦ dyadicResolventTerm_nonneg hρ n ht

/-- Pointwise summability of the dyadic resolvent series on $[0, 1]$ for bounded $\rho$. -/
theorem summable_dyadicResolventTerm_of_bounded {ρ : ℝ → ℝ} {M : ℝ}
    (hM : ∀ s ∈ Icc (0 : ℝ) 1, |ρ s| ≤ M) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    Summable (fun n : ℕ ↦ dyadicResolventTerm ρ n t) := by
  refine Summable.of_norm_bounded (g := fun n : ℕ ↦ (M / 2) * (1 / 2 : ℝ) ^ n)
    (summable_geometric_two.mul_left _) fun n ↦ ?_
  rw [Real.norm_eq_abs]
  refine (abs_dyadicResolventTerm_le_of_bounded hM n ht).trans_eq ?_
  rw [pow_succ', one_div_pow]; ring

end Definitions

/-! ### Half-interval affine change-of-variables helpers -/

section HalfIntervalShifts

/-- Left half-interval scaling $t \mapsto g(t / 2)$ preserves Lebesgue integrability on $[0, 1]$. -/
theorem integrableOn_comp_div_two_Icc {g : ℝ → ℝ} (hg : IntegrableOn g (Icc 0 1) volume) :
    IntegrableOn (fun t ↦ g (t / 2)) (Icc 0 1) volume := by
  have hg' : IntervalIntegrable g volume (0 : ℝ) (1 / 2) :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le (by norm_num)).mpr
      (hg.mono_set (Icc_subset_Icc_right (by norm_num)))
  have hcomp : IntervalIntegrable (fun t ↦ g ((1 / 2 : ℝ) * t)) volume (0 : ℝ) 1 := by
    simpa [mul_zero, mul_one] using hg'.comp_mul_left (c := (1 / 2 : ℝ))
  have heq : (fun t : ℝ ↦ g (t / 2)) = fun t : ℝ ↦ g ((1 / 2 : ℝ) * t) := by ext t; ring_nf
  exact heq ▸ (intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one).mp hcomp

/-- Right half-interval affine shift $t \mapsto g((t + 1) / 2)$ preserves Lebesgue integrability
on $[0, 1]$. -/
theorem integrableOn_comp_add_one_div_two_Icc {g : ℝ → ℝ} (hg : IntegrableOn g (Icc 0 1) volume) :
    IntegrableOn (fun t ↦ g ((t + 1) / 2)) (Icc 0 1) volume := by
  have hg' : IntervalIntegrable g volume (1 / 2 : ℝ) 1 :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le (by norm_num)).mpr
      (hg.mono_set (Icc_subset_Icc_left (by norm_num)))
  have hshift : IntervalIntegrable (fun u ↦ g (u + 1 / 2)) volume (0 : ℝ) (1 / 2) := by
    have h := hg'.comp_add_right (1 / 2 : ℝ)
    have h0 : (1 / 2 : ℝ) - 1 / 2 = 0 := by norm_num
    have h1 : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
    rwa [h0, h1] at h
  have hcomp : IntervalIntegrable (fun t ↦ g ((1 / 2 : ℝ) * t + 1 / 2)) volume (0 : ℝ) 1 := by
    simpa [mul_zero, mul_one] using hshift.comp_mul_left (c := (1 / 2 : ℝ))
  have heq : (fun t : ℝ ↦ g ((t + 1) / 2)) = fun t : ℝ ↦ g ((1 / 2 : ℝ) * t + 1 / 2) := by
    ext t; ring_nf
  exact heq ▸ (intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one).mp hcomp

/-- Left half-interval change of variables
$\int_{[0, 1]} g(t / 2)\,dt = 2 \int_{[0, 1/2]} g(s)\,ds$. -/
theorem setIntegral_Icc_comp_div_two (g : ℝ → ℝ) :
    ∫ t in Icc (0 : ℝ) 1, g (t / 2) = 2 * ∫ s in Icc (0 : ℝ) (1 / 2), g s := by
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_comp_div g two_ne_zero, smul_eq_mul, zero_div,
    intervalIntegral.integral_of_le (by norm_num), ← integral_Icc_eq_integral_Ioc]

/-- Right half-interval change of variables
$\int_{[0, 1]} g((t + 1) / 2)\,dt = 2 \int_{[1/2, 1]} g(s)\,ds$. -/
theorem setIntegral_Icc_comp_add_one_div_two (g : ℝ → ℝ) :
    ∫ t in Icc (0 : ℝ) 1, g ((t + 1) / 2) = 2 * ∫ s in Icc (1 / 2 : ℝ) 1, g s := by
  have heq : (fun t : ℝ ↦ g ((t + 1) / 2)) = fun t : ℝ ↦ g (t / 2 + 1 / 2) := by ext t; ring_nf
  rw [heq, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_comp_div_add g two_ne_zero (1 / 2 : ℝ), smul_eq_mul]
  have h0 : (0 : ℝ) / 2 + 1 / 2 = 1 / 2 := by norm_num
  have h1 : (1 : ℝ) / 2 + 1 / 2 = 1 := by norm_num
  rw [h0, h1, intervalIntegral.integral_of_le (by norm_num), ← integral_Icc_eq_integral_Ioc]

private lemma setIntegral_Icc_split_half {g : ℝ → ℝ} (hg : IntegrableOn g (Icc 0 1) volume) :
    (∫ s in Icc (0 : ℝ) (1 / 2), g s) + (∫ s in Icc (1 / 2 : ℝ) 1, g s) =
      ∫ s in Icc (0 : ℝ) 1, g s := by
  rw [integral_Icc_eq_integral_Ioc, integral_Icc_eq_integral_Ioc, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by norm_num),
    ← intervalIntegral.integral_of_le (by norm_num), ← intervalIntegral.integral_of_le zero_le_one]
  exact intervalIntegral.integral_add_adjacent_intervals
    ((intervalIntegrable_iff_integrableOn_Icc_of_le (by norm_num)).mpr
      (hg.mono_set (Icc_subset_Icc_right (by norm_num))))
    ((intervalIntegrable_iff_integrableOn_Icc_of_le (by norm_num)).mpr
      (hg.mono_set (Icc_subset_Icc_left (by norm_num))))

private lemma ae_comp_half_shift_of_ae_Icc {P : ℝ → Prop}
    (hP : ∀ᵐ s ∂volume.restrict (Icc (0 : ℝ) 1), P s) {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1) :
    ∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) 1), P ((t + c) / 2) := by
  rw [ae_restrict_iff' measurableSet_Icc] at hP ⊢
  have hzero : volume {s : ℝ | s ∈ Icc (0 : ℝ) 1 ∧ ¬ P s} = 0 := by
    simpa only [ae_iff, not_imp] using hP
  have hsub : {t : ℝ | t ∈ Icc (0 : ℝ) 1 ∧ ¬ P ((t + c) / 2)} ⊆
      (fun t : ℝ ↦ t + c) ⁻¹'
        ((fun u : ℝ ↦ (1 / 2 : ℝ) * u) ⁻¹' {s : ℝ | s ∈ Icc (0 : ℝ) 1 ∧ ¬ P s}) :=
    fun t ⟨ht, hnt⟩ ↦
      ⟨⟨by linarith [ht.1], by linarith [ht.2]⟩, by simpa [div_eq_inv_mul] using hnt⟩
  have hpre : volume ((fun t : ℝ ↦ t + c) ⁻¹'
      ((fun u : ℝ ↦ (1 / 2 : ℝ) * u) ⁻¹' {s : ℝ | s ∈ Icc (0 : ℝ) 1 ∧ ¬ P s})) = 0 := by
    rw [measure_preimage_add_right,
      Real.volume_preimage_mul_left (by norm_num : (1 / 2 : ℝ) ≠ 0), hzero, mul_zero]
  simpa only [ae_iff, not_imp] using measure_mono_null hsub hpre

private lemma integrableOn_abs_Icc {g : ℝ → ℝ} (hg : IntegrableOn g (Icc 0 1) volume) :
    IntegrableOn (fun t ↦ |g t|) (Icc 0 1) volume := by
  simpa only [IntegrableOn, Real.norm_eq_abs] using hg.norm

private lemma integrableOn_mul_of_bdd_Icc {H g : ℝ → ℝ} {M : ℝ}
    (hH_meas : AEStronglyMeasurable H (volume.restrict (Icc (0 : ℝ) 1)))
    (hM : ∀ t ∈ Icc (0 : ℝ) 1, |H t| ≤ M) (hg : IntegrableOn g (Icc 0 1) volume) :
    IntegrableOn (fun t ↦ H t * g t) (Icc 0 1) volume := by
  refine hg.bdd_mul (c := M) hH_meas ?_
  rw [ae_restrict_iff' measurableSet_Icc]
  exact ae_of_all _ fun t ht ↦ by simpa [Real.norm_eq_abs] using hM t ht

end HalfIntervalShifts

/-! ### $L^1([0, 1])$ integrability, Cauchy bounds, and convergence -/

section L1Convergence

/-- Each term $\tau_n(\rho)$ is Lebesgue integrable on $[0, 1]$ whenever
$\rho \in L^1([0, 1])$. -/
theorem integrableOn_dyadicResolventTerm {ρ : ℝ → ℝ} (hρ : IntegrableOn ρ (Icc 0 1) volume)
    (n : ℕ) : IntegrableOn (dyadicResolventTerm ρ n) (Icc 0 1) volume := by
  induction n with
  | zero => exact (funext (dyadicResolventTerm_zero ρ)) ▸ hρ.div_const 2
  | succ n ih =>
    exact (funext (dyadicResolventTerm_succ ρ n)) ▸
      ((integrableOn_comp_div_two_Icc ih).add
        (integrableOn_comp_add_one_div_two_Icc ih)).div_const 4

/-- Exact integral of the $n$-th dyadic resolvent term:
$\int_{[0, 1]} \tau_n(\rho) = 2^{-(n + 1)} \int_{[0, 1]} \rho$. -/
theorem setIntegral_dyadicResolventTerm_Icc {ρ : ℝ → ℝ} (hρ : IntegrableOn ρ (Icc 0 1) volume)
    (n : ℕ) :
    (∫ t in Icc (0 : ℝ) 1, dyadicResolventTerm ρ n t) =
      (1 / (2 : ℝ) ^ (n + 1)) * ∫ t in Icc (0 : ℝ) 1, ρ t := by
  induction n with
  | zero => simp only [dyadicResolventTerm_zero, integral_div]; ring
  | succ n ih =>
    have h_int := integrableOn_dyadicResolventTerm hρ n
    calc ∫ t in Icc (0 : ℝ) 1, dyadicResolventTerm ρ (n + 1) t
        = ∫ t in Icc (0 : ℝ) 1,
            (dyadicResolventTerm ρ n (t / 2) + dyadicResolventTerm ρ n ((t + 1) / 2)) / 4 := by
          simp_rw [dyadicResolventTerm_succ]
      _ = ((∫ t in Icc (0 : ℝ) 1, dyadicResolventTerm ρ n (t / 2)) +
            ∫ t in Icc (0 : ℝ) 1, dyadicResolventTerm ρ n ((t + 1) / 2)) / 4 := by
          rw [integral_div, integral_add (integrableOn_comp_div_two_Icc h_int)
            (integrableOn_comp_add_one_div_two_Icc h_int)]
      _ = (1 / 2 : ℝ) * ∫ s in Icc (0 : ℝ) 1, dyadicResolventTerm ρ n s := by
          rw [setIntegral_Icc_comp_div_two, setIntegral_Icc_comp_add_one_div_two, ← mul_add,
            setIntegral_Icc_split_half h_int]; ring
      _ = (1 / (2 : ℝ) ^ (n + 1 + 1)) * ∫ t in Icc (0 : ℝ) 1, ρ t := by rw [ih, pow_succ]; ring

/-- $L^1([0, 1])$ norm decay for the $n$-th dyadic resolvent term:
$\int_{[0, 1]} |\tau_n(\rho)| \le 2^{-(n + 1)} \int_{[0, 1]} |\rho|$. -/
theorem setIntegral_abs_dyadicResolventTerm_Icc_le {ρ : ℝ → ℝ}
    (hρ : IntegrableOn ρ (Icc 0 1) volume) (n : ℕ) :
    (∫ t in Icc (0 : ℝ) 1, |dyadicResolventTerm ρ n t|) ≤
      (1 / (2 : ℝ) ^ (n + 1)) * ∫ t in Icc (0 : ℝ) 1, |ρ t| := by
  have hρ_abs := integrableOn_abs_Icc hρ
  calc ∫ t in Icc (0 : ℝ) 1, |dyadicResolventTerm ρ n t|
      ≤ ∫ t in Icc (0 : ℝ) 1, dyadicResolventTerm (fun s ↦ |ρ s|) n t :=
        integral_mono (integrableOn_abs_Icc (integrableOn_dyadicResolventTerm hρ n))
          (integrableOn_dyadicResolventTerm hρ_abs n) fun t ↦ abs_dyadicResolventTerm_le ρ n t
    _ = (1 / (2 : ℝ) ^ (n + 1)) * ∫ t in Icc (0 : ℝ) 1, |ρ t| :=
        setIntegral_dyadicResolventTerm_Icc hρ_abs n

/-- Each partial sum $\psi_n(\rho)$ is Lebesgue integrable on $[0, 1]$ whenever
$\rho \in L^1([0, 1])$. -/
theorem integrableOn_dyadicResolventPartialSum {ρ : ℝ → ℝ}
    (hρ : IntegrableOn ρ (Icc 0 1) volume) (n : ℕ) :
    IntegrableOn (dyadicResolventPartialSum ρ n) (Icc 0 1) volume :=
  (funext (dyadicResolventPartialSum_eq_sum_term ρ n)) ▸
    integrable_finsetSum _ fun i _ ↦ integrableOn_dyadicResolventTerm hρ i

/-- Exact integral of the $n$-th dyadic resolvent partial sum:
$\int_{[0, 1]} \psi_n(\rho) = (1 - 2^{-(n + 1)}) \int_{[0, 1]} \rho$. -/
theorem setIntegral_dyadicResolventPartialSum_Icc {ρ : ℝ → ℝ}
    (hρ : IntegrableOn ρ (Icc 0 1) volume) (n : ℕ) :
    (∫ t in Icc (0 : ℝ) 1, dyadicResolventPartialSum ρ n t) =
      (1 - 1 / (2 : ℝ) ^ (n + 1)) * ∫ t in Icc (0 : ℝ) 1, ρ t := by
  induction n with
  | zero => simp only [dyadicResolventPartialSum_zero, integral_div]; ring
  | succ n ih =>
    calc ∫ t in Icc (0 : ℝ) 1, dyadicResolventPartialSum ρ (n + 1) t
        = ∫ t in Icc (0 : ℝ) 1,
            (dyadicResolventPartialSum ρ n t + dyadicResolventTerm ρ (n + 1) t) := by
          simp_rw [dyadicResolventPartialSum_succ_eq_add_term]
      _ = (∫ t in Icc (0 : ℝ) 1, dyadicResolventPartialSum ρ n t) +
            ∫ t in Icc (0 : ℝ) 1, dyadicResolventTerm ρ (n + 1) t :=
          integral_add (integrableOn_dyadicResolventPartialSum hρ n)
            (integrableOn_dyadicResolventTerm hρ (n + 1))
      _ = (1 - 1 / (2 : ℝ) ^ (n + 1 + 1)) * ∫ t in Icc (0 : ℝ) 1, ρ t := by
          rw [ih, setIntegral_dyadicResolventTerm_Icc hρ (n + 1), pow_succ]; ring

/-- Exact $L^1([0, 1])$ distance between partial sums for nonnegative $\rho \in L^1([0, 1])$:
$\int_{[0, 1]} |\psi_m(\rho) - \psi_n(\rho)| =
  (2^{-(n + 1)} - 2^{-(m + 1)}) \int_{[0, 1]} \rho$ for $n \le m$. -/
theorem setIntegral_abs_dyadicResolventPartialSum_sub_eq_of_nonneg {ρ : ℝ → ℝ}
    (hρ : IntegrableOn ρ (Icc 0 1) volume) (hρ_nn : ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ ρ t)
    {n m : ℕ} (hnm : n ≤ m) :
    (∫ t in Icc (0 : ℝ) 1, |dyadicResolventPartialSum ρ m t - dyadicResolventPartialSum ρ n t|) =
      (1 / (2 : ℝ) ^ (n + 1) - 1 / (2 : ℝ) ^ (m + 1)) * ∫ t in Icc (0 : ℝ) 1, ρ t := by
  have hcongr : (∫ t in Icc (0 : ℝ) 1,
        |dyadicResolventPartialSum ρ m t - dyadicResolventPartialSum ρ n t|) =
      ∫ t in Icc (0 : ℝ) 1,
        (dyadicResolventPartialSum ρ m t - dyadicResolventPartialSum ρ n t) :=
    setIntegral_congr_fun measurableSet_Icc fun t ht ↦
      abs_of_nonneg (sub_nonneg.mpr (dyadicResolventPartialSum_mono hρ_nn hnm ht))
  rw [hcongr, integral_sub (integrableOn_dyadicResolventPartialSum hρ m)
      (integrableOn_dyadicResolventPartialSum hρ n),
    setIntegral_dyadicResolventPartialSum_Icc hρ m,
    setIntegral_dyadicResolventPartialSum_Icc hρ n]; ring

/-- $L^1([0, 1])$ Cauchy bound for the partial sums of any $\rho \in L^1([0, 1])$:
$\int_{[0, 1]} |\psi_m(\rho) - \psi_n(\rho)| \le 2^{-n} \int_{[0, 1]} |\rho|$ for $n \le m$. -/
theorem setIntegral_abs_dyadicResolventPartialSum_sub_le {ρ : ℝ → ℝ}
    (hρ : IntegrableOn ρ (Icc 0 1) volume) {n m : ℕ} (hnm : n ≤ m) :
    (∫ t in Icc (0 : ℝ) 1, |dyadicResolventPartialSum ρ m t - dyadicResolventPartialSum ρ n t|) ≤
      (1 / (2 : ℝ) ^ n) * ∫ t in Icc (0 : ℝ) 1, |ρ t| := by
  have hρ_abs := integrableOn_abs_Icc hρ
  have hdiff : ∀ t : ℝ, |dyadicResolventPartialSum ρ m t - dyadicResolventPartialSum ρ n t| ≤
      |dyadicResolventPartialSum (fun s ↦ |ρ s|) m t -
        dyadicResolventPartialSum (fun s ↦ |ρ s|) n t| := fun t ↦ by
    refine le_trans ?_ (le_abs_self _)
    simp_rw [dyadicResolventPartialSum_eq_sum_term,
      ← Finset.sum_Ico_eq_sub _ (Nat.add_le_add_right hnm 1)]
    exact (Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum fun i _ ↦ abs_dyadicResolventTerm_le ρ i t)
  calc ∫ t in Icc (0 : ℝ) 1, |dyadicResolventPartialSum ρ m t - dyadicResolventPartialSum ρ n t|
      ≤ ∫ t in Icc (0 : ℝ) 1, |dyadicResolventPartialSum (fun s ↦ |ρ s|) m t -
          dyadicResolventPartialSum (fun s ↦ |ρ s|) n t| :=
        integral_mono
          (integrableOn_abs_Icc ((integrableOn_dyadicResolventPartialSum hρ m).sub
            (integrableOn_dyadicResolventPartialSum hρ n)))
          (integrableOn_abs_Icc ((integrableOn_dyadicResolventPartialSum hρ_abs m).sub
            (integrableOn_dyadicResolventPartialSum hρ_abs n))) hdiff
    _ = (1 / (2 : ℝ) ^ (n + 1) - 1 / (2 : ℝ) ^ (m + 1)) * ∫ t in Icc (0 : ℝ) 1, |ρ t| :=
        setIntegral_abs_dyadicResolventPartialSum_sub_eq_of_nonneg hρ_abs
          (fun _ _ ↦ abs_nonneg _) hnm
    _ ≤ (1 / (2 : ℝ) ^ n) * ∫ t in Icc (0 : ℝ) 1, |ρ t| := by
        refine mul_le_mul_of_nonneg_right ?_ (integral_nonneg fun _ ↦ abs_nonneg _)
        have hpos : (0 : ℝ) ≤ 1 / (2 : ℝ) ^ (m + 1) := by positivity
        have hstep : 1 / (2 : ℝ) ^ (n + 1) ≤ 1 / (2 : ℝ) ^ n := by
          rw [one_div_le_one_div (by positivity) (by positivity)]
          exact pow_le_pow_right₀ (by norm_num) (Nat.le_succ n)
        linarith

private lemma lintegral_tsum_enorm_dyadicResolventTerm_lt_top {ρ : ℝ → ℝ}
    (hρ : IntegrableOn ρ (Icc 0 1) volume) :
    (∫⁻ t in Icc (0 : ℝ) 1, ∑' n : ℕ, ‖dyadicResolventTerm ρ n t‖ₑ) < ⊤ := by
  rw [lintegral_tsum fun n ↦ (integrableOn_dyadicResolventTerm hρ n).aestronglyMeasurable.eNorm]
  have hterm : ∀ n : ℕ, (∫⁻ t in Icc (0 : ℝ) 1, ‖dyadicResolventTerm ρ n t‖ₑ) ≤
      ENNReal.ofReal ((1 / (2 : ℝ) ^ (n + 1)) * ∫ t in Icc (0 : ℝ) 1, |ρ t|) := fun n ↦ by
    have heq : (∫⁻ t in Icc (0 : ℝ) 1, ‖dyadicResolventTerm ρ n t‖ₑ) =
        ENNReal.ofReal (∫ t in Icc (0 : ℝ) 1, |dyadicResolventTerm ρ n t|) := by
      rw [ofReal_integral_eq_lintegral_ofReal
        (integrableOn_abs_Icc (integrableOn_dyadicResolventTerm hρ n))
        (ae_of_all _ fun _ ↦ abs_nonneg _)]
      congr 1; ext t; rw [Real.eNorm_eq_ofReal_abs]
    rw [heq]
    exact ENNReal.ofReal_le_ofReal (setIntegral_abs_dyadicResolventTerm_Icc_le hρ n)
  have hsum_real :
      Summable (fun n : ℕ ↦ (1 / (2 : ℝ) ^ (n + 1)) * ∫ t in Icc (0 : ℝ) 1, |ρ t|) := by
    have heq : (fun n : ℕ ↦ (1 / (2 : ℝ) ^ (n + 1)) * ∫ t in Icc (0 : ℝ) 1, |ρ t|) =
        fun n : ℕ ↦ ((1 / 2 : ℝ) * ∫ t in Icc (0 : ℝ) 1, |ρ t|) * (1 / 2 : ℝ) ^ n := by
      ext n; rw [pow_succ', one_div_pow]; ring
    rw [heq]; exact summable_geometric_two.mul_left _
  have hbound : (∑' n : ℕ, ∫⁻ t in Icc (0 : ℝ) 1, ‖dyadicResolventTerm ρ n t‖ₑ) ≤
      ENNReal.ofReal (∑' n : ℕ, (1 / (2 : ℝ) ^ (n + 1)) * ∫ t in Icc (0 : ℝ) 1, |ρ t|) := by
    rw [ENNReal.ofReal_tsum_of_nonneg
      (fun n ↦ mul_nonneg (by positivity) (integral_nonneg fun _ ↦ abs_nonneg _)) hsum_real]
    exact tsum_le_tsum hterm
  exact lt_of_le_of_lt hbound ENNReal.ofReal_lt_top

private lemma ae_tsum_enorm_dyadicResolventTerm_lt_top {ρ : ℝ → ℝ}
    (hρ : IntegrableOn ρ (Icc 0 1) volume) :
    ∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) 1), (∑' n : ℕ, ‖dyadicResolventTerm ρ n t‖ₑ) < ⊤ :=
  ae_lt_top'
    (AEMeasurable.tsum fun n ↦ (integrableOn_dyadicResolventTerm hρ n).aestronglyMeasurable.eNorm)
    (lintegral_tsum_enorm_dyadicResolventTerm_lt_top hρ).ne

/-- Almost-everywhere absolute summability of the dyadic resolvent series on $[0, 1]$ for every
$\rho \in L^1([0, 1])$. -/
theorem ae_summable_dyadicResolventTerm {ρ : ℝ → ℝ} (hρ : IntegrableOn ρ (Icc 0 1) volume) :
    ∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) 1), Summable (fun n : ℕ ↦ dyadicResolventTerm ρ n t) := by
  filter_upwards [ae_tsum_enorm_dyadicResolventTerm_lt_top hρ] with t ht
  exact Summable.of_norm (NNReal.summable_coe.mpr (ENNReal.tsum_coe_ne_top_iff_summable.mp ht.ne))

private lemma ae_tendsto_dyadicResolventPartialSum {ρ : ℝ → ℝ}
    (hρ : IntegrableOn ρ (Icc 0 1) volume) :
    ∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) 1),
      Tendsto (fun n : ℕ ↦ dyadicResolventPartialSum ρ n t) atTop
        (𝓝 (dyadicResolventWeight ρ t)) := by
  filter_upwards [ae_summable_dyadicResolventTerm hρ] with t ht
  have heq : (fun n : ℕ ↦ dyadicResolventPartialSum ρ n t) =
      fun n : ℕ ↦ ∑ i ∈ Finset.range (n + 1), dyadicResolventTerm ρ i t :=
    funext fun n ↦ dyadicResolventPartialSum_eq_sum_term ρ n t
  rw [heq, dyadicResolventWeight_def]
  exact ht.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)

/-- The dyadic resolvent weight $\psi(\rho)$ is Lebesgue integrable on $[0, 1]$ whenever
$\rho \in L^1([0, 1])$. -/
theorem integrableOn_dyadicResolventWeight {ρ : ℝ → ℝ} (hρ : IntegrableOn ρ (Icc 0 1) volume) :
    IntegrableOn (dyadicResolventWeight ρ) (Icc 0 1) volume := by
  refine ⟨aestronglyMeasurable_of_tendsto_ae atTop
    (fun n ↦ (integrableOn_dyadicResolventPartialSum hρ n).aestronglyMeasurable)
    (ae_tendsto_dyadicResolventPartialSum hρ), ?_⟩
  refine lt_of_le_of_lt (lintegral_mono_ae ?_) (lintegral_tsum_enorm_dyadicResolventTerm_lt_top hρ)
  filter_upwards [ae_tsum_enorm_dyadicResolventTerm_lt_top hρ] with t ht
  have hnorm : Summable (fun n : ℕ ↦ ‖dyadicResolventTerm ρ n t‖) :=
    NNReal.summable_coe.mpr (ENNReal.tsum_coe_ne_top_iff_summable.mp ht.ne)
  calc ‖dyadicResolventWeight ρ t‖ₑ
      = ENNReal.ofReal ‖dyadicResolventWeight ρ t‖ := by rw [ofReal_norm]
    _ ≤ ENNReal.ofReal (∑' n : ℕ, ‖dyadicResolventTerm ρ n t‖) :=
        ENNReal.ofReal_le_ofReal (norm_tsum_le_tsum_norm hnorm)
    _ = ∑' n : ℕ, ‖dyadicResolventTerm ρ n t‖ₑ := by
        rw [ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ norm_nonneg _) hnorm]; simp_rw [ofReal_norm]

/-- $L^1([0, 1])$ convergence $\int_{[0, 1]} |\psi_n(\rho) - \psi(\rho)| \to 0$ as $n \to \infty$
for every $\rho \in L^1([0, 1])$. -/
theorem tendsto_setIntegral_abs_dyadicResolventPartialSum_sub {ρ : ℝ → ℝ}
    (hρ : IntegrableOn ρ (Icc 0 1) volume) :
    Tendsto (fun n : ℕ ↦ ∫ t in Icc (0 : ℝ) 1,
      |dyadicResolventPartialSum ρ n t - dyadicResolventWeight ρ t|) atTop (𝓝 0) := by
  let M : ℝ → ℝ := fun t ↦ 2 * (∑' n : ℕ, ‖dyadicResolventTerm ρ n t‖ₑ).toReal
  have hM_int : IntegrableOn M (Icc 0 1) volume :=
    (integrable_toReal_of_lintegral_ne_top
      (AEMeasurable.tsum fun n ↦
        (integrableOn_dyadicResolventTerm hρ n).aestronglyMeasurable.eNorm)
      (lintegral_tsum_enorm_dyadicResolventTerm_lt_top hρ).ne).const_mul 2
  have hlim : Tendsto (fun n : ℕ ↦ ∫ t in Icc (0 : ℝ) 1,
      |dyadicResolventPartialSum ρ n t - dyadicResolventWeight ρ t|) atTop
      (𝓝 (∫ _ in Icc (0 : ℝ) 1, (0 : ℝ))) := by
    refine tendsto_integral_of_dominated_convergence M
      (fun n ↦ (integrableOn_abs_Icc ((integrableOn_dyadicResolventPartialSum hρ n).sub
        (integrableOn_dyadicResolventWeight hρ))).aestronglyMeasurable) hM_int (fun n ↦ ?_) ?_
    · filter_upwards [ae_tsum_enorm_dyadicResolventTerm_lt_top hρ] with t ht
      have hnorm : Summable (fun k : ℕ ↦ ‖dyadicResolventTerm ρ k t‖) :=
        NNReal.summable_coe.mpr (ENNReal.tsum_coe_ne_top_iff_summable.mp ht.ne)
      have htoReal : (∑' k : ℕ, ‖dyadicResolventTerm ρ k t‖ₑ).toReal =
          ∑' k : ℕ, ‖dyadicResolventTerm ρ k t‖ := by
        rw [show (∑' k : ℕ, ‖dyadicResolventTerm ρ k t‖ₑ) =
            ENNReal.ofReal (∑' k : ℕ, ‖dyadicResolventTerm ρ k t‖) by
              rw [ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ norm_nonneg _) hnorm]
              simp_rw [ofReal_norm],
          ENNReal.toReal_ofReal (tsum_nonneg fun _ ↦ norm_nonneg _)]
      have hpart : |dyadicResolventPartialSum ρ n t| ≤ ∑' k : ℕ, ‖dyadicResolventTerm ρ k t‖ := by
        rw [dyadicResolventPartialSum_eq_sum_term]
        exact (Finset.abs_sum_le_sum_abs _ _).trans <| by
          simp_rw [← Real.norm_eq_abs]
          exact hnorm.sum_le_tsum (Finset.range (n + 1)) (fun _ _ ↦ norm_nonneg _)
      have hwt : |dyadicResolventWeight ρ t| ≤ ∑' k : ℕ, ‖dyadicResolventTerm ρ k t‖ := by
        rw [← Real.norm_eq_abs, dyadicResolventWeight_def]; exact norm_tsum_le_tsum_norm hnorm
      rw [Real.norm_eq_abs, abs_abs]
      linarith [abs_sub (dyadicResolventPartialSum ρ n t) (dyadicResolventWeight ρ t),
        show M t = 2 * ∑' k : ℕ, ‖dyadicResolventTerm ρ k t‖ by simp only [M, htoReal]]
    · filter_upwards [ae_tendsto_dyadicResolventPartialSum hρ] with t hpt
      simpa only [sub_self, abs_zero] using
        (hpt.sub (tendsto_const_nhds (x := dyadicResolventWeight ρ t))).abs
  simpa using hlim

end L1Convergence

/-! ### Functional equation and moment identities -/

section FunctionalEquationAndMoments

/-- Pointwise dyadic transfer functional equation at $t$ under summability of the resolvent
series at $t$, $t / 2$, and $(t + 1) / 2$:
$\rho(t) = 2\psi(\rho)(t) - \frac{\psi(\rho)(t / 2) + \psi(\rho)((t + 1) / 2)}{2}$. -/
theorem dyadicResolventWeight_functional_eq_of_summable {ρ : ℝ → ℝ} {t : ℝ}
    (ht : Summable (fun n : ℕ ↦ dyadicResolventTerm ρ n t))
    (ht0 : Summable (fun n : ℕ ↦ dyadicResolventTerm ρ n (t / 2)))
    (ht1 : Summable (fun n : ℕ ↦ dyadicResolventTerm ρ n ((t + 1) / 2))) :
    ρ t = 2 * dyadicResolventWeight ρ t -
      (dyadicResolventWeight ρ (t / 2) + dyadicResolventWeight ρ ((t + 1) / 2)) / 2 := by
  have hsplit : dyadicResolventWeight ρ t =
      ρ t / 2 + (dyadicResolventWeight ρ (t / 2) + dyadicResolventWeight ρ ((t + 1) / 2)) / 4 := by
    rw [dyadicResolventWeight_def, ht.tsum_eq_zero_add, dyadicResolventTerm_zero]
    simp_rw [dyadicResolventTerm_succ]
    rw [tsum_div_const, ht0.tsum_add ht1, dyadicResolventWeight_def, dyadicResolventWeight_def]
  linarith

/-- Almost-everywhere dyadic transfer functional equation on $[0, 1]$ for any
$\rho \in L^1([0, 1])$. -/
theorem dyadicResolventWeight_functional_eq_ae {ρ : ℝ → ℝ} (hρ : IntegrableOn ρ (Icc 0 1) volume) :
    ∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) 1),
      ρ t = 2 * dyadicResolventWeight ρ t -
        (dyadicResolventWeight ρ (t / 2) + dyadicResolventWeight ρ ((t + 1) / 2)) / 2 := by
  have hsum := ae_summable_dyadicResolventTerm hρ
  have h0 : ∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) 1),
      Summable (fun n : ℕ ↦ dyadicResolventTerm ρ n (t / 2)) := by
    simpa only [add_zero] using ae_comp_half_shift_of_ae_Icc hsum le_rfl zero_le_one
  filter_upwards [hsum, h0, ae_comp_half_shift_of_ae_Icc hsum zero_le_one le_rfl] with t ht ht0 ht1
  exact dyadicResolventWeight_functional_eq_of_summable ht ht0 ht1

/-- Everywhere-pointwise dyadic transfer functional equation on $[0, 1]$ for bounded $\rho$. -/
theorem dyadicResolventWeight_functional_eq_of_bounded {ρ : ℝ → ℝ}
    (hρ : ∃ M : ℝ, ∀ s ∈ Icc (0 : ℝ) 1, |ρ s| ≤ M) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    ρ t = 2 * dyadicResolventWeight ρ t -
      (dyadicResolventWeight ρ (t / 2) + dyadicResolventWeight ρ ((t + 1) / 2)) / 2 := by
  obtain ⟨M, hM⟩ := hρ
  exact dyadicResolventWeight_functional_eq_of_summable
    (summable_dyadicResolventTerm_of_bounded hM ht)
    (summable_dyadicResolventTerm_of_bounded hM ⟨by linarith [ht.1], by linarith [ht.2]⟩)
    (summable_dyadicResolventTerm_of_bounded hM ⟨by linarith [ht.1], by linarith [ht.2]⟩)

/-- Total-mass conservation $\int_{[0, 1]} \psi(\rho) = \int_{[0, 1]} \rho$ for every
$\rho \in L^1([0, 1])$. -/
theorem setIntegral_dyadicResolventWeight_Icc {ρ : ℝ → ℝ} (hρ : IntegrableOn ρ (Icc 0 1) volume) :
    (∫ t in Icc (0 : ℝ) 1, dyadicResolventWeight ρ t) = ∫ t in Icc (0 : ℝ) 1, ρ t := by
  set ψ := dyadicResolventWeight ρ
  have hψ := integrableOn_dyadicResolventWeight hρ
  have hψ0 := integrableOn_comp_div_two_Icc hψ
  have hψ1 := integrableOn_comp_add_one_div_two_Icc hψ
  have hsum : IntegrableOn (fun t ↦ (ψ (t / 2) + ψ ((t + 1) / 2)) / 2) (Icc 0 1) volume :=
    (hψ0.add hψ1).div_const 2
  have hfeq : (∫ t in Icc (0 : ℝ) 1, ρ t) = 2 * (∫ t in Icc (0 : ℝ) 1, ψ t) -
      ((∫ t in Icc (0 : ℝ) 1, ψ (t / 2)) + ∫ t in Icc (0 : ℝ) 1, ψ ((t + 1) / 2)) / 2 := by
    rw [integral_congr_ae (dyadicResolventWeight_functional_eq_ae hρ),
      integral_sub (hψ.const_mul 2) hsum, integral_const_mul, integral_div, integral_add hψ0 hψ1]
  rw [setIntegral_Icc_comp_div_two, setIntegral_Icc_comp_add_one_div_two] at hfeq
  linarith [setIntegral_Icc_split_half hψ]

private lemma integrableOn_id_mul_Icc {g : ℝ → ℝ} (hg : IntegrableOn g (Icc 0 1) volume) :
    IntegrableOn (fun t : ℝ ↦ t * g t) (Icc 0 1) volume :=
  integrableOn_mul_of_bdd_Icc (M := 1) continuous_id.aestronglyMeasurable
    (fun t ht ↦ by rw [abs_of_nonneg ht.1]; exact ht.2) hg

/-- Upper-half first-moment identity
$\int_{[1/2, 1]} \psi(\rho) = \int_{[0, 1]} t \rho(t)\,dt$ for every $\rho \in L^1([0, 1])$. -/
theorem setIntegral_dyadicResolventWeight_Icc_half_one {ρ : ℝ → ℝ}
    (hρ : IntegrableOn ρ (Icc 0 1) volume) :
    (∫ t in Icc (1 / 2 : ℝ) 1, dyadicResolventWeight ρ t) = ∫ t in Icc (0 : ℝ) 1, t * ρ t := by
  set ψ := dyadicResolventWeight ρ
  have hψ := integrableOn_dyadicResolventWeight hρ
  have hψ_id := integrableOn_id_mul_Icc hψ
  have hψ0 := integrableOn_comp_div_two_Icc hψ_id
  have hψ1 := integrableOn_comp_add_one_div_two_Icc hψ_id
  have hsum : IntegrableOn
      (fun t : ℝ ↦ (t / 2) * ψ (t / 2) + ((t + 1) / 2) * ψ ((t + 1) / 2)) (Icc 0 1) volume :=
    hψ0.add hψ1
  have hmain : IntegrableOn
      (fun t : ℝ ↦ 2 * (t * ψ t) - ((t / 2) * ψ (t / 2) + ((t + 1) / 2) * ψ ((t + 1) / 2)))
      (Icc 0 1) volume := (hψ_id.const_mul 2).sub hsum
  have hae : (fun t : ℝ ↦ t * ρ t) =ᵐ[volume.restrict (Icc (0 : ℝ) 1)] fun t : ℝ ↦
      (2 * (t * ψ t) - ((t / 2) * ψ (t / 2) + ((t + 1) / 2) * ψ ((t + 1) / 2))) +
        (1 / 2 : ℝ) * ψ ((t + 1) / 2) := by
    filter_upwards [dyadicResolventWeight_functional_eq_ae hρ] with t ht; rw [ht]; ring
  have hint : (∫ t in Icc (0 : ℝ) 1, t * ρ t) =
      (2 * (∫ t in Icc (0 : ℝ) 1, t * ψ t) -
        ((∫ t in Icc (0 : ℝ) 1, (t / 2) * ψ (t / 2)) +
          ∫ t in Icc (0 : ℝ) 1, ((t + 1) / 2) * ψ ((t + 1) / 2))) +
        (1 / 2 : ℝ) * ∫ t in Icc (0 : ℝ) 1, ψ ((t + 1) / 2) := by
    rw [integral_congr_ae hae,
      integral_add hmain ((integrableOn_comp_add_one_div_two_Icc hψ).const_mul (1 / 2)),
      integral_sub (hψ_id.const_mul 2) hsum, integral_add hψ0 hψ1,
      integral_const_mul, integral_const_mul]
  rw [setIntegral_Icc_comp_div_two (fun s ↦ s * ψ s),
    setIntegral_Icc_comp_add_one_div_two (fun s ↦ s * ψ s),
    setIntegral_Icc_comp_add_one_div_two ψ] at hint
  linarith [setIntegral_Icc_split_half hψ_id]

/-- Lower-half first-moment identity
$\int_{[0, 1/2]} \psi(\rho) = \int_{[0, 1]} (1 - t)\rho(t)\,dt$ for every
$\rho \in L^1([0, 1])$. -/
theorem setIntegral_dyadicResolventWeight_Icc_zero_half {ρ : ℝ → ℝ}
    (hρ : IntegrableOn ρ (Icc 0 1) volume) :
    (∫ t in Icc (0 : ℝ) (1 / 2), dyadicResolventWeight ρ t) =
      ∫ t in Icc (0 : ℝ) 1, (1 - t) * ρ t := by
  have hsub : (∫ t in Icc (0 : ℝ) 1, (1 - t) * ρ t) =
      (∫ t in Icc (0 : ℝ) 1, ρ t) - ∫ t in Icc (0 : ℝ) 1, t * ρ t := by
    have heq : (fun t : ℝ ↦ (1 - t) * ρ t) = fun t : ℝ ↦ ρ t - t * ρ t := by ext t; ring
    rw [heq, integral_sub hρ (integrableOn_id_mul_Icc hρ)]
  linarith [setIntegral_Icc_split_half (integrableOn_dyadicResolventWeight hρ),
    setIntegral_dyadicResolventWeight_Icc hρ, setIntegral_dyadicResolventWeight_Icc_half_one hρ]

end FunctionalEquationAndMoments

/-! ### Periodic test-function duality -/

section PeriodicDuality

/-- Multiplying the dyadic resolvent weight by any bounded measurable test function $H$ on $[0, 1]$
yields an integrable function on $[0, 1]$. -/
theorem integrableOn_mul_dyadicResolventWeight {H ρ : ℝ → ℝ}
    (hH_meas : AEStronglyMeasurable H (volume.restrict (Icc (0 : ℝ) 1)))
    (hH_bdd : ∃ M : ℝ, ∀ t ∈ Icc (0 : ℝ) 1, |H t| ≤ M)
    (hρ : IntegrableOn ρ (Icc 0 1) volume) :
    IntegrableOn (fun t ↦ H t * dyadicResolventWeight ρ t) (Icc 0 1) volume := by
  obtain ⟨M, hM⟩ := hH_bdd
  exact integrableOn_mul_of_bdd_Icc hH_meas hM (integrableOn_dyadicResolventWeight hρ)

private lemma periodic_add_int {H : ℝ → ℝ} (hper : ∀ t : ℝ, H (t + 1) = H t)
    (x : ℝ) (k : ℤ) : H (x + (k : ℝ)) = H x := by
  induction k using Int.induction_on with
  | zero => simp
  | succ k ih =>
    have heq : x + (((k : ℤ) + 1 : ℤ) : ℝ) = (x + ((k : ℤ) : ℝ)) + 1 := by push_cast; ring
    rw [heq, hper, ih]
  | pred k ih =>
    have hsub : ∀ u : ℝ, H (u - 1) = H u := fun u ↦ by simpa using (hper (u - 1)).symm
    have heq : x + (((-(k : ℤ) - 1 : ℤ)) : ℝ) = (x + ((-(k : ℤ) : ℤ) : ℝ)) - 1 := by
      push_cast; ring
    rw [heq, hsub, ih]

private lemma setIntegral_periodic_mul_dyadicResolventTerm {H ρ : ℝ → ℝ}
    (hper : ∀ t : ℝ, H (t + 1) = H t) (hH_meas : Measurable H)
    {M : ℝ} (hM : ∀ t ∈ Icc (0 : ℝ) 1, |H t| ≤ M)
    (hρ : IntegrableOn ρ (Icc 0 1) volume) (n : ℕ) :
    (∫ t in Icc (0 : ℝ) 1, H t * dyadicResolventTerm ρ n t) =
      (1 / (2 * (2 : ℝ) ^ n)) * ∫ s in Icc (0 : ℝ) 1, H ((2 : ℝ) ^ n * s) * ρ s := by
  have hbdd_all : ∀ x : ℝ, |H x| ≤ M := fun x ↦ by
    have hfr : H x = H (Int.fract x) := by
      conv_lhs => rw [← Int.fract_add_floor x]
      exact periodic_add_int hper (Int.fract x) ⌊x⌋
    rw [hfr]; exact hM _ ⟨Int.fract_nonneg x, (Int.fract_lt_one x).le⟩
  induction n generalizing H with
  | zero =>
    simp only [dyadicResolventTerm_zero, pow_zero, one_mul, mul_one]
    have heq : (fun t : ℝ ↦ H t * (ρ t / 2)) = fun t : ℝ ↦ (1 / 2 : ℝ) * (H t * ρ t) := by
      ext t; ring
    rw [heq, integral_const_mul]
  | succ n ih =>
    have hH2_per : ∀ t : ℝ, H (2 * (t + 1)) = H (2 * t) := fun t ↦ by
      have heq : 2 * (t + 1) = (2 * t + 1) + 1 := by ring
      rw [heq, hper, hper]
    have hH2_meas : Measurable (fun t : ℝ ↦ H (2 * t)) := hH_meas.comp (measurable_const_mul 2)
    have hprod : IntegrableOn (fun s : ℝ ↦ H (2 * s) * dyadicResolventTerm ρ n s)
        (Icc 0 1) volume :=
      integrableOn_mul_of_bdd_Icc hH2_meas.aestronglyMeasurable (fun t _ ↦ hbdd_all (2 * t))
        (integrableOn_dyadicResolventTerm hρ n)
    have heq1 : (fun t : ℝ ↦ H t * dyadicResolventTerm ρ n (t / 2)) =
        fun t : ℝ ↦ H (2 * (t / 2)) * dyadicResolventTerm ρ n (t / 2) := by ext t; congr 2; ring
    have heq2 : (fun t : ℝ ↦ H t * dyadicResolventTerm ρ n ((t + 1) / 2)) =
        fun t : ℝ ↦ H (2 * ((t + 1) / 2)) * dyadicResolventTerm ρ n ((t + 1) / 2) := by
      ext t; have harg : 2 * ((t + 1) / 2) = t + 1 := by ring
      rw [harg, hper]
    calc ∫ t in Icc (0 : ℝ) 1, H t * dyadicResolventTerm ρ (n + 1) t
        = ∫ t in Icc (0 : ℝ) 1, (H t * dyadicResolventTerm ρ n (t / 2) +
            H t * dyadicResolventTerm ρ n ((t + 1) / 2)) / 4 :=
          integral_congr_ae (ae_of_all _ fun t ↦ by dsimp only; rw [dyadicResolventTerm_succ]; ring)
      _ = ((∫ t in Icc (0 : ℝ) 1, H t * dyadicResolventTerm ρ n (t / 2)) +
            ∫ t in Icc (0 : ℝ) 1, H t * dyadicResolventTerm ρ n ((t + 1) / 2)) / 4 := by
          rw [integral_div, integral_add (heq1 ▸ integrableOn_comp_div_two_Icc hprod)
            (heq2 ▸ integrableOn_comp_add_one_div_two_Icc hprod)]
      _ = (1 / 2 : ℝ) * ∫ s in Icc (0 : ℝ) 1, H (2 * s) * dyadicResolventTerm ρ n s := by
          rw [heq1, heq2,
            setIntegral_Icc_comp_div_two (fun s ↦ H (2 * s) * dyadicResolventTerm ρ n s),
            setIntegral_Icc_comp_add_one_div_two (fun s ↦ H (2 * s) * dyadicResolventTerm ρ n s),
            ← mul_add, setIntegral_Icc_split_half hprod]
          ring
      _ = (1 / (2 * (2 : ℝ) ^ (n + 1))) *
            ∫ s in Icc (0 : ℝ) 1, H ((2 : ℝ) ^ (n + 1) * s) * ρ s := by
          rw [ih hH2_per hH2_meas (fun t _ ↦ hbdd_all (2 * t)) (fun x ↦ hbdd_all (2 * x))]
          have harg : (fun s : ℝ ↦ H (2 * ((2 : ℝ) ^ n * s)) * ρ s) =
              fun s : ℝ ↦ H ((2 : ℝ) ^ (n + 1) * s) * ρ s := by ext s; rw [pow_succ']; ring_nf
          rw [harg, pow_succ']; ring

/-- **Periodic test-function duality**: for any $1$-periodic, bounded, measurable test function
$H : \mathbb{R} \to \mathbb{R}$ and $\rho \in L^1([0, 1])$,
$$\sum_{n = 0}^\infty \frac{1}{2^n} \int_{[0, 1]} H(2^n s)\rho(s)\,ds
  = 2 \int_{[0, 1]} H(t)\psi(\rho)(t)\,dt.$$ -/
theorem hasSum_setIntegral_periodic_comp_two_pow_mul {H ρ : ℝ → ℝ}
    (hper : ∀ t : ℝ, H (t + 1) = H t) (hH_meas : Measurable H)
    (hH_bdd : ∃ M : ℝ, ∀ t ∈ Icc (0 : ℝ) 1, |H t| ≤ M)
    (hρ : IntegrableOn ρ (Icc 0 1) volume) :
    HasSum
      (fun n : ℕ ↦ (1 / (2 : ℝ) ^ n) * ∫ s in Icc (0 : ℝ) 1, H ((2 : ℝ) ^ n * s) * ρ s)
      (2 * ∫ t in Icc (0 : ℝ) 1, H t * dyadicResolventWeight ρ t) := by
  obtain ⟨M, hM⟩ := hH_bdd
  have hM_nn : 0 ≤ M := (abs_nonneg (H 0)).trans (hM 0 (left_mem_Icc.mpr zero_le_one))
  have hF_int : ∀ n : ℕ, IntegrableOn (fun t ↦ H t * dyadicResolventTerm ρ n t) (Icc 0 1) volume :=
    fun n ↦ integrableOn_mul_of_bdd_Icc hH_meas.aestronglyMeasurable hM
      (integrableOn_dyadicResolventTerm hρ n)
  have hF_sum : Summable (fun n : ℕ ↦ ∫ t in Icc (0 : ℝ) 1, ‖H t * dyadicResolventTerm ρ n t‖) := by
    refine Summable.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
      (summable_geometric_two.mul_left ((M / 2) * ∫ s in Icc (0 : ℝ) 1, |ρ s|))
    simp only [Real.norm_eq_abs]
    calc ∫ t in Icc (0 : ℝ) 1, |H t * dyadicResolventTerm ρ n t|
        ≤ ∫ t in Icc (0 : ℝ) 1, M * |dyadicResolventTerm ρ n t| :=
          setIntegral_mono_on (integrableOn_abs_Icc (hF_int n))
            ((integrableOn_abs_Icc (integrableOn_dyadicResolventTerm hρ n)).const_mul M)
            measurableSet_Icc fun t ht ↦ by
              rw [abs_mul]; exact mul_le_mul_of_nonneg_right (hM t ht) (abs_nonneg _)
      _ = M * ∫ t in Icc (0 : ℝ) 1, |dyadicResolventTerm ρ n t| := integral_const_mul _ _
      _ ≤ M * ((1 / (2 : ℝ) ^ (n + 1)) * ∫ s in Icc (0 : ℝ) 1, |ρ s|) :=
          mul_le_mul_of_nonneg_left (setIntegral_abs_dyadicResolventTerm_Icc_le hρ n) hM_nn
      _ = ((M / 2) * ∫ s in Icc (0 : ℝ) 1, |ρ s|) * (1 / 2 : ℝ) ^ n := by
          rw [pow_succ', one_div_pow]; ring
  have hhas := (hasSum_integral_of_summable_integral_norm hF_int hF_sum).mul_left 2
  have htsum : (fun t ↦ ∑' n : ℕ, H t * dyadicResolventTerm ρ n t) =
      fun t ↦ H t * dyadicResolventWeight ρ t := by
    ext t; rw [tsum_mul_left, dyadicResolventWeight_def]
  have hterm : (fun n : ℕ ↦ 2 * ∫ t in Icc (0 : ℝ) 1, H t * dyadicResolventTerm ρ n t) =
      fun n : ℕ ↦ (1 / (2 : ℝ) ^ n) * ∫ s in Icc (0 : ℝ) 1, H ((2 : ℝ) ^ n * s) * ρ s := by
    ext n; rw [setIntegral_periodic_mul_dyadicResolventTerm hper hH_meas hM hρ n]; ring
  rwa [htsum, hterm] at hhas

end PeriodicDuality

/-! ### Sharpness counterexamples for unbounded densities in $L^1([0, 1])$ -/

section SharpnessCounterexamples

/-- Unbounded nonnegative density on $[0, 1]$ equal to $4^m$ at $t = 2^{-m}$ ($m \ge 1$) and $1$
elsewhere. It agrees with $1$ almost everywhere, so it belongs to $L^1([0, 1])$ with integral $1$,
yet causes the dyadic resolvent series to diverge at $t = 0$. -/
noncomputable def dyadicSpikeDensity (t : ℝ) : ℝ := by
  classical exact if ∃ m : ℕ, 1 ≤ m ∧ t = 1 / (2 : ℝ) ^ m then t⁻¹ ^ 2 else 1

/-- Definitional unfolding lemma for `dyadicSpikeDensity`. -/
theorem dyadicSpikeDensity_def (t : ℝ) :
    dyadicSpikeDensity t =
      (by classical exact if ∃ m : ℕ, 1 ≤ m ∧ t = 1 / (2 : ℝ) ^ m then t⁻¹ ^ 2 else 1) :=
  rfl

/-- Evaluation of `dyadicSpikeDensity` at the dyadic spike points $t = 2^{-m}$ for $m \ge 1$. -/
theorem dyadicSpikeDensity_inv_two_pow {m : ℕ} (hm : 1 ≤ m) :
    dyadicSpikeDensity (1 / (2 : ℝ) ^ m) = (4 : ℝ) ^ m := by
  classical
  rw [dyadicSpikeDensity_def, ite_eq_left_iff.mpr (fun hno ↦ absurd ⟨m, hm, rfl⟩ hno),
    one_div, inv_inv, ← pow_mul, mul_comm, pow_mul]
  norm_num

/-- Nonnegativity of `dyadicSpikeDensity` everywhere on $\mathbb{R}$. -/
theorem dyadicSpikeDensity_nonneg (t : ℝ) : 0 ≤ dyadicSpikeDensity t := by
  classical rw [dyadicSpikeDensity_def]; split_ifs <;> positivity

/-- `dyadicSpikeDensity` equals $1$ almost everywhere with respect to Lebesgue measure. -/
theorem dyadicSpikeDensity_ae_eq_one : dyadicSpikeDensity =ᵐ[volume] fun _ : ℝ ↦ (1 : ℝ) := by
  have hcnt : {s : ℝ | dyadicSpikeDensity s ≠ 1}.Countable := by
    refine (countable_range (fun m : ℕ ↦ 1 / (2 : ℝ) ^ m)).mono fun s hs ↦ ?_
    classical
    rw [Set.mem_ofPred_eq, dyadicSpikeDensity_def] at hs
    by_contra hnot
    have hex : ∃ m : ℕ, 1 ≤ m ∧ s = 1 / (2 : ℝ) ^ m := by
      by_contra hno; exact hs (ite_eq_right_iff.mpr fun h ↦ absurd h hno)
    obtain ⟨m, _, rfl⟩ := hex
    exact hnot ⟨m, rfl⟩
  exact eventuallyEq_iff_exists_mem.mpr
    ⟨{s : ℝ | dyadicSpikeDensity s ≠ 1}ᶜ,
      mem_ae_iff.mpr (by simpa using hcnt.measure_zero volume), fun s hs ↦ by simpa using hs⟩

/-- `dyadicSpikeDensity` is Lebesgue integrable on $[0, 1]$. -/
theorem integrableOn_dyadicSpikeDensity : IntegrableOn dyadicSpikeDensity (Icc 0 1) volume :=
  (integrableOn_const (hs := measure_Icc_lt_top.ne)).congr
    (ae_restrict_of_ae dyadicSpikeDensity_ae_eq_one.symm)

/-- `dyadicSpikeDensity` has unit integral over $[0, 1]$. -/
theorem setIntegral_dyadicSpikeDensity_Icc : (∫ t in Icc (0 : ℝ) 1, dyadicSpikeDensity t) = 1 := by
  rw [integral_congr_ae (ae_restrict_of_ae dyadicSpikeDensity_ae_eq_one),
    setIntegral_const, smul_eq_mul, mul_one, Real.volume_real_Icc_of_le zero_le_one, sub_zero]

private lemma half_le_dyadicResolventTerm_dyadicSpikeDensity_zero {n : ℕ} (hn : 1 ≤ n) :
    (1 / 2 : ℝ) ≤ dyadicResolventTerm dyadicSpikeDensity n 0 := by
  rw [dyadicResolventTerm_def]
  have hsum_ge : dyadicSpikeDensity ((0 + ((1 : ℕ) : ℝ)) / (2 : ℝ) ^ n) ≤
      ∑ k ∈ Finset.range (2 ^ n), dyadicSpikeDensity ((0 + (k : ℝ)) / (2 : ℝ) ^ n) :=
    Finset.single_le_sum (f := fun k : ℕ ↦ dyadicSpikeDensity ((0 + (k : ℝ)) / (2 : ℝ) ^ n))
      (fun k _ ↦ dyadicSpikeDensity_nonneg _)
      (Finset.mem_range.mpr (Nat.one_lt_pow (by omega) (by norm_num)))
  have hval : dyadicSpikeDensity ((0 + ((1 : ℕ) : ℝ)) / (2 : ℝ) ^ n) = (4 : ℝ) ^ n := by
    have harg : (0 + ((1 : ℕ) : ℝ)) / (2 : ℝ) ^ n = 1 / (2 : ℝ) ^ n := by norm_num
    rw [harg, dyadicSpikeDensity_inv_two_pow hn]
  rw [hval] at hsum_ge
  calc (1 / 2 : ℝ) = (1 / (2 * (4 : ℝ) ^ n)) * (4 : ℝ) ^ n := by field_simp
    _ ≤ (1 / (2 * (4 : ℝ) ^ n)) *
          ∑ k ∈ Finset.range (2 ^ n), dyadicSpikeDensity ((0 + (k : ℝ)) / (2 : ℝ) ^ n) :=
        mul_le_mul_of_nonneg_left hsum_ge (by positivity)

/-- Pointwise divergence counterexample: there exists a nonnegative unit-mass density
$\rho \in L^1([0, 1])$ for which the dyadic resolvent series diverges at $t = 0$. -/
theorem exists_integrable_not_summable_dyadicResolventTerm :
    ∃ ρ : ℝ → ℝ, IntegrableOn ρ (Icc 0 1) volume ∧ (∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ ρ t) ∧
      (∫ t in Icc (0 : ℝ) 1, ρ t) = 1 ∧ ¬ Summable (fun n ↦ dyadicResolventTerm ρ n 0) := by
  refine ⟨dyadicSpikeDensity, integrableOn_dyadicSpikeDensity,
    fun t _ ↦ dyadicSpikeDensity_nonneg t, setIntegral_dyadicSpikeDensity_Icc, fun hsum ↦ ?_⟩
  obtain ⟨N, hN⟩ := eventually_atTop.mp
    (hsum.tendsto_atTop_zero.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)))
  linarith [hN (max N 1) (le_max_left N 1),
    half_le_dyadicResolventTerm_dyadicSpikeDensity_zero (le_max_right N 1)]

/-- Non-existence of a nonnegative everywhere-pointwise real-valued solution to the dyadic
transfer functional equation on $[0, 1]$ for general unbounded unit-mass densities
$\rho \in L^1([0, 1])$. -/
theorem exists_integrable_no_nonneg_pointwise_dyadicResolvent_solution :
    ∃ ρ : ℝ → ℝ, IntegrableOn ρ (Icc 0 1) volume ∧ (∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ ρ t) ∧
      (∫ t in Icc (0 : ℝ) 1, ρ t) = 1 ∧
      ¬ ∃ ψ : ℝ → ℝ, (∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ ψ t) ∧
        ∀ t ∈ Icc (0 : ℝ) 1, ρ t = 2 * ψ t - (ψ (t / 2) + ψ ((t + 1) / 2)) / 2 := by
  refine ⟨dyadicSpikeDensity, integrableOn_dyadicSpikeDensity,
    fun t _ ↦ dyadicSpikeDensity_nonneg t, setIntegral_dyadicSpikeDensity_Icc, ?_⟩
  rintro ⟨ψ, hψ_nn, hfeq⟩
  have hdom : ∀ n : ℕ, ∀ t ∈ Icc (0 : ℝ) 1,
      dyadicResolventPartialSum dyadicSpikeDensity n t ≤ ψ t := fun n ↦ by
    induction n with
    | zero =>
      intro t ht
      rw [dyadicResolventPartialSum_zero]
      linarith [hfeq t ht, hψ_nn (t / 2) ⟨by linarith [ht.1], by linarith [ht.2]⟩,
        hψ_nn ((t + 1) / 2) ⟨by linarith [ht.1], by linarith [ht.2]⟩]
    | succ n ih =>
      intro t ht
      rw [dyadicResolventPartialSum_succ]
      linarith [hfeq t ht, ih (t / 2) ⟨by linarith [ht.1], by linarith [ht.2]⟩,
        ih ((t + 1) / 2) ⟨by linarith [ht.1], by linarith [ht.2]⟩]
  have hgrow : ∀ n : ℕ, (n : ℝ) / 2 ≤ dyadicResolventPartialSum dyadicSpikeDensity n 0 := fun n ↦ by
    induction n with
    | zero =>
      simpa using dyadicResolventPartialSum_nonneg
        (fun t _ ↦ dyadicSpikeDensity_nonneg t) 0 (left_mem_Icc.mpr zero_le_one)
    | succ n ih =>
      rw [dyadicResolventPartialSum_succ_eq_add_term, Nat.cast_succ]
      linarith [half_le_dyadicResolventTerm_dyadicSpikeDensity_zero
        (Nat.succ_le_succ (Nat.zero_le n))]
  obtain ⟨N, hN⟩ := exists_nat_gt (2 * ψ 0)
  linarith [(hgrow N).trans (hdom N 0 (left_mem_Icc.mpr zero_le_one))]

end SharpnessCounterexamples

end MeasureTheory
