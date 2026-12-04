module

public import Mathlib.NumberTheory.EulerProduct.DirichletLSeries
import Mathlib.NumberTheory.LSeries.Dirichlet
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Arno Euler Product for Algebraic Numbers of Bounded Height

This module develops the elementary analytic theory of the relative Euler product arising in the
asymptotic count of algebraic numbers of fixed degree `d ≥ 2` and bounded naive height, following
Arno's factorization of the local Euler factors.

## Main definitions

- `Height.arnoEulerFactor`: the relative local factor
  `1 - (p ^ (d - 1) - 1) / (p ^ (d + 2) - p)` at a prime `p` for degree `d`.
- `Height.arnoFullEulerFactor`: the full local factor
  `1 - p ^ (-3) - p ^ (-(d + 1)) + p ^ (-(d + 2))`.
- `Height.arnoPartialEulerProd`: the finite partial product over primes below `M`.
- `Height.arnoRelEulerProd`: the infinite relative Euler product defined as the infimum of the
  monotone partial products.

## Main results

- `Height.arnoFullEulerFactor_eq_mul`: factorization of the full local Euler factor into
  `(1 - p ^ (-(d + 1)))` times the relative local factor.
- `Height.abs_arnoEulerFactor_sub_one_sub_inv_cube_le`: quantitative comparison between the
  relative local factor and the local factor `1 - p ^ (-3)` of `ζ(3)⁻¹`.
- `Height.tendsto_arnoPartialEulerProd` and `Height.arnoPartialEulerProd_sub_rel_le`:
  convergence of the partial products with an explicit `1 / M` tail bound.
- `Height.abs_arnoPartialEulerProd_sub_zeta_partial_le`: uniform `2 ^ (-(d - 1))` comparison
  between partial Euler products.
- `Height.tendsto_primPartialEulerProd`: convergence of the finite reciprocal Euler product
  of `ζ(k)` to `(Re ζ(k))⁻¹` for every integer `k ≥ 2`.
- `Height.tendsto_arnoRelEulerProd_atTop` and `Height.tendsto_arnoRelEulerProd_complex_atTop`:
  convergence of the relative Euler product to `ζ(3)⁻¹` as `d → ∞`.

All proofs use only the standard Lean axioms.
-/

namespace Height

public section

/-- The relative local Euler factor at a prime `p` for degree `d`,
given by `1 - (p ^ (d - 1) - 1) / (p ^ (d + 2) - p)`. -/
noncomputable def arnoEulerFactor (d p : ℕ) : ℝ :=
  1 - ((p : ℝ) ^ (d - 1) - 1) / ((p : ℝ) ^ (d + 2) - (p : ℝ))

/-- Unfolding lemma for `arnoEulerFactor`. -/
theorem arnoEulerFactor_def (d p : ℕ) :
    arnoEulerFactor d p = 1 - ((p : ℝ) ^ (d - 1) - 1) / ((p : ℝ) ^ (d + 2) - (p : ℝ)) := by
  rfl

/-- The full local Euler factor at a prime `p` for degree `d`,
given by `1 - p ^ (-3) - p ^ (-(d + 1)) + p ^ (-(d + 2))`. -/
noncomputable def arnoFullEulerFactor (d p : ℕ) : ℝ :=
  1 - ((p : ℝ) ^ 3)⁻¹ - ((p : ℝ) ^ (d + 1))⁻¹ + ((p : ℝ) ^ (d + 2))⁻¹

/-- Unfolding lemma for `arnoFullEulerFactor`. -/
theorem arnoFullEulerFactor_def (d p : ℕ) :
    arnoFullEulerFactor d p =
      1 - ((p : ℝ) ^ 3)⁻¹ - ((p : ℝ) ^ (d + 1))⁻¹ + ((p : ℝ) ^ (d + 2))⁻¹ := by
  rfl

/-- The finite partial Euler product of `arnoEulerFactor d p` over primes `p < M`. -/
noncomputable def arnoPartialEulerProd (d M : ℕ) : ℝ :=
  ∏ p ∈ Nat.primesBelow M, arnoEulerFactor d p

/-- Unfolding lemma for `arnoPartialEulerProd`. -/
theorem arnoPartialEulerProd_def (d M : ℕ) :
    arnoPartialEulerProd d M = ∏ p ∈ Nat.primesBelow M, arnoEulerFactor d p := by
  rfl

/-- The empty partial Euler product below `0` equals `1`. -/
@[simp]
theorem arnoPartialEulerProd_zero (d : ℕ) : arnoPartialEulerProd d 0 = 1 := by
  rw [arnoPartialEulerProd_def]
  have hemp : Nat.primesBelow 0 = ∅ := by decide
  rw [hemp, Finset.prod_empty]

/-- The empty partial Euler product below `1` equals `1`. -/
@[simp]
theorem arnoPartialEulerProd_one (d : ℕ) : arnoPartialEulerProd d 1 = 1 := by
  rw [arnoPartialEulerProd_def]
  have hemp : Nat.primesBelow 1 = ∅ := by decide
  rw [hemp, Finset.prod_empty]

/-- The empty partial Euler product below `2` equals `1`. -/
@[simp]
theorem arnoPartialEulerProd_two (d : ℕ) : arnoPartialEulerProd d 2 = 1 := by
  rw [arnoPartialEulerProd_def]
  have hemp : Nat.primesBelow 2 = ∅ := by decide
  rw [hemp, Finset.prod_empty]

/-- The infinite relative Euler product for degree `d`, defined as the infimum over `M` of the
antitone partial Euler products `arnoPartialEulerProd d M`. -/
noncomputable def arnoRelEulerProd (d : ℕ) : ℝ :=
  ⨅ M : ℕ, arnoPartialEulerProd d M

/-- Unfolding lemma for `arnoRelEulerProd`. -/
theorem arnoRelEulerProd_def (d : ℕ) :
    arnoRelEulerProd d = ⨅ M : ℕ, arnoPartialEulerProd d M := by
  rfl

/-! ### Local factor identities and bounds -/

private lemma two_le_cast_of_prime {p : ℕ} (hp : p.Prime) : (2 : ℝ) ≤ (p : ℝ) := by
  exact_mod_cast hp.two_le

private lemma denom_pos {d p : ℕ} (hd : 2 ≤ d) (hp : p.Prime) :
    0 < (p : ℝ) ^ (d + 2) - (p : ℝ) := by
  have hp2 : (2 : ℝ) ≤ (p : ℝ) := two_le_cast_of_prime hp
  have hp1 : (1 : ℝ) < (p : ℝ) := by linarith
  have hpow : (p : ℝ) ^ 1 < (p : ℝ) ^ (d + 2) :=
    pow_lt_pow_right₀ hp1 (by omega)
  simp only [pow_one] at hpow
  linarith

private lemma arnoEulerFactor_sub_inv_cube_eq {d p : ℕ} (hd : 2 ≤ d) (hp : p.Prime) :
    arnoEulerFactor d p - (1 - ((p : ℝ) ^ 3)⁻¹) =
      ((p : ℝ) ^ 3 - (p : ℝ)) / ((p : ℝ) ^ 3 * ((p : ℝ) ^ (d + 2) - (p : ℝ))) := by
  rw [arnoEulerFactor_def]
  have hp0 : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have hden : (p : ℝ) ^ (d + 2) - (p : ℝ) ≠ 0 := (denom_pos hd hp).ne'
  have hpow : (p : ℝ) ^ (d + 2) = (p : ℝ) ^ (d - 1) * (p : ℝ) ^ 3 := by
    rw [← pow_add]
    congr 1
    omega
  field_simp [hp0, hden]
  rw [hpow]
  ring

private lemma one_sub_inv_cube_le_arnoEulerFactor {d p : ℕ} (hd : 2 ≤ d) (hp : p.Prime) :
    1 - ((p : ℝ) ^ 3)⁻¹ ≤ arnoEulerFactor d p := by
  have hdiff := arnoEulerFactor_sub_inv_cube_eq hd hp
  have hp2 : (2 : ℝ) ≤ (p : ℝ) := two_le_cast_of_prime hp
  have hden : 0 < (p : ℝ) ^ 3 * ((p : ℝ) ^ (d + 2) - (p : ℝ)) :=
    mul_pos (by positivity) (denom_pos hd hp)
  have hnum : 0 ≤ (p : ℝ) ^ 3 - (p : ℝ) := by
    nlinarith [sq_nonneg ((p : ℝ) - 1)]
  have hnn : 0 ≤ arnoEulerFactor d p - (1 - ((p : ℝ) ^ 3)⁻¹) := by
    rw [hdiff]
    exact div_nonneg hnum hden.le
  linarith

/-- Factorization of `arnoFullEulerFactor d p` as `(1 - p ^ (-(d + 1))) * arnoEulerFactor d p`. -/
theorem arnoFullEulerFactor_eq_mul {d p : ℕ} (hd : 2 ≤ d) (hp : p.Prime) :
    arnoFullEulerFactor d p = (1 - ((p : ℝ) ^ (d + 1))⁻¹) * arnoEulerFactor d p := by
  rw [arnoFullEulerFactor_def, arnoEulerFactor_def]
  have hp0 : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have hden : (p : ℝ) ^ (d + 2) - (p : ℝ) ≠ 0 := (denom_pos hd hp).ne'
  have hpow1 : (p : ℝ) ^ (d + 1) = (p : ℝ) ^ (d - 1) * (p : ℝ) ^ 2 := by
    rw [← pow_add]
    congr 1
    omega
  have hpow2 : (p : ℝ) ^ (d + 2) = (p : ℝ) ^ (d - 1) * (p : ℝ) ^ 3 := by
    rw [← pow_add]
    congr 1
    omega
  field_simp [hp0, hden]
  rw [hpow1, hpow2]
  ring

/-- Each relative Euler factor is strictly positive for `d ≥ 2` and prime `p`. -/
theorem arnoEulerFactor_pos {d p : ℕ} (hd : 2 ≤ d) (hp : p.Prime) :
    0 < arnoEulerFactor d p := by
  have hp2 : (2 : ℝ) ≤ (p : ℝ) := two_le_cast_of_prime hp
  have h1 : 1 - ((p : ℝ) ^ 3)⁻¹ ≤ arnoEulerFactor d p :=
    one_sub_inv_cube_le_arnoEulerFactor hd hp
  have hp3 : (8 : ℝ) ≤ (p : ℝ) ^ 3 := by
    have : (2 : ℝ) ^ 3 ≤ (p : ℝ) ^ 3 := pow_le_pow_left₀ (by norm_num) hp2 3
    linarith
  have hinv : ((p : ℝ) ^ 3)⁻¹ ≤ (8 : ℝ)⁻¹ := inv_anti₀ (by norm_num) hp3
  linarith

/-- Each relative Euler factor is nonnegative for `d ≥ 2` and prime `p`. -/
theorem arnoEulerFactor_nonneg {d p : ℕ} (hd : 2 ≤ d) (hp : p.Prime) :
    0 ≤ arnoEulerFactor d p :=
  (arnoEulerFactor_pos hd hp).le

/-- Each relative Euler factor is at most `1` for `d ≥ 2` and prime `p`. -/
theorem arnoEulerFactor_le_one {d p : ℕ} (hd : 2 ≤ d) (hp : p.Prime) :
    arnoEulerFactor d p ≤ 1 := by
  rw [arnoEulerFactor_def]
  have hp2 : (2 : ℝ) ≤ (p : ℝ) := two_le_cast_of_prime hp
  have hnum : 0 ≤ (p : ℝ) ^ (d - 1) - 1 := by
    have h1 : (1 : ℝ) ≤ (p : ℝ) ^ (d - 1) := one_le_pow₀ (by linarith)
    linarith
  have hdiv : 0 ≤ ((p : ℝ) ^ (d - 1) - 1) / ((p : ℝ) ^ (d + 2) - (p : ℝ)) :=
    div_nonneg hnum (denom_pos hd hp).le
  linarith

/-- Quantitative comparison between the relative local Euler factor `arnoEulerFactor d p` and
the local reciprocal zeta factor `1 - p ^ (-3)`. -/
theorem abs_arnoEulerFactor_sub_one_sub_inv_cube_le {d p : ℕ} (hd : 2 ≤ d) (hp : p.Prime) :
    |arnoEulerFactor d p - (1 - ((p : ℝ) ^ 3)⁻¹)| ≤
      2 / ((2 : ℝ) ^ (d - 1) * (p : ℝ) ^ 3) := by
  have hp2 : (2 : ℝ) ≤ (p : ℝ) := two_le_cast_of_prime hp
  have hp0 : (0 : ℝ) < (p : ℝ) := by linarith
  have hden : 0 < (p : ℝ) ^ (d + 2) - (p : ℝ) := denom_pos hd hp
  have hdiff := arnoEulerFactor_sub_inv_cube_eq hd hp
  have hge : 0 ≤ arnoEulerFactor d p - (1 - ((p : ℝ) ^ 3)⁻¹) := by
    linarith [one_sub_inv_cube_le_arnoEulerFactor hd hp]
  rw [abs_of_nonneg hge, hdiff]
  have h2pow : (2 : ℝ) ^ (d - 1) ≤ (p : ℝ) ^ (d - 1) :=
    pow_le_pow_left₀ (by norm_num) hp2 (d - 1)
  have hp_d1 : (2 : ℝ) ≤ (p : ℝ) ^ (d + 1) := by
    have h8 : (2 : ℝ) ^ 3 ≤ (p : ℝ) ^ 3 := pow_le_pow_left₀ (by norm_num) hp2 3
    have h3 : (p : ℝ) ^ 3 ≤ (p : ℝ) ^ (d + 1) :=
      pow_le_pow_right₀ (by linarith) (by omega)
    linarith
  have hhalf : (p : ℝ) ^ (d + 2) ≤ 2 * ((p : ℝ) ^ (d + 2) - (p : ℝ)) := by
    have hmul : 2 * (p : ℝ) ≤ (p : ℝ) ^ (d + 2) := by
      have : (p : ℝ) ^ (d + 2) = (p : ℝ) ^ (d + 1) * (p : ℝ) := by rw [← pow_succ]
      nlinarith
    linarith
  have hpow : (p : ℝ) ^ (d + 2) = (p : ℝ) ^ (d - 1) * (p : ℝ) ^ 3 := by
    rw [← pow_add]
    congr 1
    omega
  have hcross :
      ((p : ℝ) ^ 3 - (p : ℝ)) * ((2 : ℝ) ^ (d - 1) * (p : ℝ) ^ 3) ≤
        2 * ((p : ℝ) ^ 3 * ((p : ℝ) ^ (d + 2) - (p : ℝ))) := by
    have h1 : (2 : ℝ) ^ (d - 1) * ((p : ℝ) ^ 3 - (p : ℝ)) ≤ (2 : ℝ) ^ (d - 1) * (p : ℝ) ^ 3 := by
      nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) (d - 1)]
    have h2 : (2 : ℝ) ^ (d - 1) * (p : ℝ) ^ 3 ≤ (p : ℝ) ^ (d + 2) := by
      rw [hpow]
      exact mul_le_mul_of_nonneg_right h2pow (by positivity)
    have h3 : (2 : ℝ) ^ (d - 1) * ((p : ℝ) ^ 3 - (p : ℝ)) ≤
        2 * ((p : ℝ) ^ (d + 2) - (p : ℝ)) := le_trans (le_trans h1 h2) hhalf
    have hp3_nn : (0 : ℝ) ≤ (p : ℝ) ^ 3 := by positivity
    nlinarith
  rw [div_le_div_iff₀ (mul_pos (by positivity) hden) (by positivity)]
  exact hcross

/-! ### Elementary telescoping prime sum bounds -/

/-- For every integer `n ≥ 2`, `n ^ (-3)` is bounded above by the telescoping term
`(1 / 2) * ((n - 1)⁻¹ - n⁻¹)`. -/
theorem inv_cube_le_half_sub_inv {n : ℕ} (hn : 2 ≤ n) :
    ((n : ℝ) ^ 3)⁻¹ ≤ 1 / 2 * (((n - 1 : ℕ) : ℝ)⁻¹ - (n : ℝ)⁻¹) := by
  have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hcast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
  rw [hcast]
  have hn0 : (0 : ℝ) < (n : ℝ) := by linarith
  have hn1 : (0 : ℝ) < (n : ℝ) - 1 := by linarith
  have hsub : ((n : ℝ) - 1)⁻¹ - (n : ℝ)⁻¹ = 1 / ((n : ℝ) * ((n : ℝ) - 1)) := by
    field_simp [hn0.ne', hn1.ne']
    ring
  rw [hsub]
  have hrhs : 1 / 2 * (1 / ((n : ℝ) * ((n : ℝ) - 1))) = (2 * (n : ℝ) * ((n : ℝ) - 1))⁻¹ := by
    field_simp [hn0.ne', hn1.ne']
  rw [hrhs]
  apply inv_anti₀ (by positivity)
  nlinarith [sq_nonneg ((n : ℝ) - 1)]

private lemma sum_Ico_inv_sub (a b : ℕ) (hab : a ≤ b) :
    ∑ n ∈ Finset.Ico a b, (((n - 1 : ℕ) : ℝ)⁻¹ - (n : ℝ)⁻¹) =
      ((a - 1 : ℕ) : ℝ)⁻¹ - ((b - 1 : ℕ) : ℝ)⁻¹ := by
  induction b, hab using Nat.le_induction with
  | base => simp
  | succ k hak ih =>
    rw [Finset.sum_Ico_succ_top hak, ih, Nat.add_sub_cancel]
    ring

/-! ### Monotonicity, lower bounds, and convergence of partial products -/

private lemma one_sub_sum_le_prod {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hf0 : ∀ i ∈ s, 0 ≤ f i) (hf1 : ∀ i ∈ s, f i ≤ 1) :
    1 - ∑ i ∈ s, (1 - f i) ≤ ∏ i ∈ s, f i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha]
    have hfa0 : 0 ≤ f a := hf0 a (Finset.mem_insert_self a s)
    have hfa1 : f a ≤ 1 := hf1 a (Finset.mem_insert_self a s)
    have hih : 1 - ∑ i ∈ s, (1 - f i) ≤ ∏ i ∈ s, f i :=
      ih (fun i hi ↦ hf0 i (Finset.mem_insert_of_mem hi))
         (fun i hi ↦ hf1 i (Finset.mem_insert_of_mem hi))
    have hsum_nn : 0 ≤ ∑ i ∈ s, (1 - f i) :=
      Finset.sum_nonneg fun i hi ↦ sub_nonneg.mpr (hf1 i (Finset.mem_insert_of_mem hi))
    nlinarith

private lemma abs_prod_sub_prod_le {ι : Type*} (s : Finset ι) (f g : ι → ℝ)
    (hf : ∀ i ∈ s, |f i| ≤ 1) (hg : ∀ i ∈ s, |g i| ≤ 1) :
    |∏ i ∈ s, f i - ∏ i ∈ s, g i| ≤ ∑ i ∈ s, |f i - g i| := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha, Finset.sum_insert ha]
    have hfa : |f a| ≤ 1 := hf a (Finset.mem_insert_self a s)
    have hga : |g a| ≤ 1 := hg a (Finset.mem_insert_self a s)
    have hih : |∏ i ∈ s, f i - ∏ i ∈ s, g i| ≤ ∑ i ∈ s, |f i - g i| :=
      ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
         (fun i hi ↦ hg i (Finset.mem_insert_of_mem hi))
    have hpf : |∏ i ∈ s, f i| ≤ 1 := by
      rw [Finset.abs_prod]
      exact Finset.prod_le_one₀ (fun i _ ↦ abs_nonneg _)
        (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
    have hsplit : f a * ∏ i ∈ s, f i - g a * ∏ i ∈ s, g i =
        (f a - g a) * ∏ i ∈ s, f i + g a * (∏ i ∈ s, f i - ∏ i ∈ s, g i) := by ring
    rw [hsplit]
    calc
      |(f a - g a) * ∏ i ∈ s, f i + g a * (∏ i ∈ s, f i - ∏ i ∈ s, g i)|
          ≤ |(f a - g a) * ∏ i ∈ s, f i| + |g a * (∏ i ∈ s, f i - ∏ i ∈ s, g i)| :=
        abs_add_le _ _
      _ = |f a - g a| * |∏ i ∈ s, f i| + |g a| * |∏ i ∈ s, f i - ∏ i ∈ s, g i| := by
        rw [abs_mul, abs_mul]
      _ ≤ |f a - g a| * 1 + 1 * ∑ i ∈ s, |f i - g i| := by
        gcongr
      _ = |f a - g a| + ∑ i ∈ s, |f i - g i| := by ring

/-- The sum of `p ^ (-3)` over all primes `p < M` is at most `1 / 2`. -/
theorem sum_primesBelow_inv_cube_le (M : ℕ) :
    ∑ p ∈ Nat.primesBelow M, ((p : ℝ) ^ 3)⁻¹ ≤ 1 / 2 := by
  by_cases hM : M ≤ 2
  · have hemp : Nat.primesBelow M = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro p hp
      rw [Nat.mem_primesBelow] at hp
      have := hp.2.two_le
      omega
    rw [hemp, Finset.sum_empty]
    norm_num
  · have hM2 : 2 ≤ M := by omega
    have hsub : Nat.primesBelow M ⊆ Finset.Ico 2 M := by
      intro p hp
      rw [Nat.mem_primesBelow] at hp
      rw [Finset.mem_Ico]
      exact ⟨hp.2.two_le, hp.1⟩
    calc
      ∑ p ∈ Nat.primesBelow M, ((p : ℝ) ^ 3)⁻¹
          ≤ ∑ n ∈ Finset.Ico 2 M, ((n : ℝ) ^ 3)⁻¹ :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity
      _ ≤ ∑ n ∈ Finset.Ico 2 M, 1 / 2 * (((n - 1 : ℕ) : ℝ)⁻¹ - (n : ℝ)⁻¹) :=
        Finset.sum_le_sum fun n hn ↦ inv_cube_le_half_sub_inv (Finset.mem_Ico.mp hn).1
      _ = 1 / 2 * ∑ n ∈ Finset.Ico 2 M, (((n - 1 : ℕ) : ℝ)⁻¹ - (n : ℝ)⁻¹) := by
        rw [Finset.mul_sum]
      _ = 1 / 2 * (((2 - 1 : ℕ) : ℝ)⁻¹ - ((M - 1 : ℕ) : ℝ)⁻¹) := by
        rw [sum_Ico_inv_sub 2 M hM2]
      _ ≤ 1 / 2 := by
        have hnn : (0 : ℝ) ≤ ((M - 1 : ℕ) : ℝ)⁻¹ := by positivity
        simp only [Nat.reduceSub, Nat.cast_one, inv_one]
        linarith

/-- The sum of `p ^ (-3)` over primes in `[M, N)` is at most `1 / M` for `M ≥ 1`. -/
theorem sum_primesBelow_sdiff_inv_cube_le {M N : ℕ} (hM : 1 ≤ M) :
    ∑ p ∈ Nat.primesBelow N \ Nat.primesBelow M, ((p : ℝ) ^ 3)⁻¹ ≤ 1 / (M : ℝ) := by
  by_cases hM1 : M = 1
  · subst hM1
    calc
      ∑ p ∈ Nat.primesBelow N \ Nat.primesBelow 1, ((p : ℝ) ^ 3)⁻¹
          ≤ ∑ p ∈ Nat.primesBelow N, ((p : ℝ) ^ 3)⁻¹ :=
        Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset fun _ _ _ ↦ by positivity
      _ ≤ 1 / 2 := sum_primesBelow_inv_cube_le N
      _ ≤ 1 / ((1 : ℕ) : ℝ) := by norm_num
  · have hM2 : 2 ≤ M := by omega
    by_cases hMN : N ≤ M
    · have hemp : Nat.primesBelow N \ Nat.primesBelow M = ∅ := by
        rw [Finset.sdiff_eq_empty_iff_subset]
        exact Nat.primesBelow_mono hMN
      rw [hemp, Finset.sum_empty]
      positivity
    · have hMN' : M ≤ N := by omega
      have hsub : Nat.primesBelow N \ Nat.primesBelow M ⊆ Finset.Ico M N := by
        intro p hp
        rw [Finset.mem_sdiff, Nat.mem_primesBelow, Nat.mem_primesBelow] at hp
        rw [Finset.mem_Ico]
        refine ⟨?_, hp.1.1⟩
        by_contra hlt
        exact hp.2 ⟨Nat.lt_of_not_ge hlt, hp.1.2⟩
      calc
        ∑ p ∈ Nat.primesBelow N \ Nat.primesBelow M, ((p : ℝ) ^ 3)⁻¹
            ≤ ∑ n ∈ Finset.Ico M N, ((n : ℝ) ^ 3)⁻¹ :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity
        _ ≤ ∑ n ∈ Finset.Ico M N, 1 / 2 * (((n - 1 : ℕ) : ℝ)⁻¹ - (n : ℝ)⁻¹) :=
          Finset.sum_le_sum fun n hn ↦
            inv_cube_le_half_sub_inv (le_trans hM2 (Finset.mem_Ico.mp hn).1)
        _ = 1 / 2 * ∑ n ∈ Finset.Ico M N, (((n - 1 : ℕ) : ℝ)⁻¹ - (n : ℝ)⁻¹) := by
          rw [Finset.mul_sum]
        _ = 1 / 2 * (((M - 1 : ℕ) : ℝ)⁻¹ - ((N - 1 : ℕ) : ℝ)⁻¹) := by
          rw [sum_Ico_inv_sub M N hMN']
        _ ≤ 1 / 2 * ((M - 1 : ℕ) : ℝ)⁻¹ := by
          have hnn : (0 : ℝ) ≤ ((N - 1 : ℕ) : ℝ)⁻¹ := by positivity
          linarith
        _ ≤ 1 / (M : ℝ) := by
          have hcast : ((M - 1 : ℕ) : ℝ) = (M : ℝ) - 1 := by
            rw [Nat.cast_sub hM, Nat.cast_one]
          rw [hcast, one_div, one_div, ← mul_inv]
          have hM2r : (2 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM2
          apply inv_anti₀ (by linarith)
          linarith

/-- For fixed `d ≥ 2`, the partial Euler product `arnoPartialEulerProd d` is antitone in `M`. -/
theorem arnoPartialEulerProd_antitone {d : ℕ} (hd : 2 ≤ d) :
    Antitone (arnoPartialEulerProd d) := by
  intro M N hMN
  rw [arnoPartialEulerProd_def, arnoPartialEulerProd_def]
  have hsub : Nat.primesBelow M ⊆ Nat.primesBelow N := Nat.primesBelow_mono hMN
  rw [← Finset.prod_sdiff hsub]
  have hle1 : ∏ p ∈ Nat.primesBelow N \ Nat.primesBelow M, arnoEulerFactor d p ≤ 1 :=
    Finset.prod_le_one₀
      (fun p hp ↦ arnoEulerFactor_nonneg hd (Nat.prime_of_mem_primesBelow (Finset.sdiff_subset hp)))
      (fun p hp ↦ arnoEulerFactor_le_one hd (Nat.prime_of_mem_primesBelow (Finset.sdiff_subset hp)))
  have hnn : 0 ≤ ∏ p ∈ Nat.primesBelow M, arnoEulerFactor d p :=
    Finset.prod_nonneg fun p hp ↦ arnoEulerFactor_nonneg hd (Nat.prime_of_mem_primesBelow hp)
  nlinarith

/-- Every partial Euler product is bounded below by `1 / 2` for `d ≥ 2`. -/
theorem half_le_arnoPartialEulerProd {d : ℕ} (hd : 2 ≤ d) (M : ℕ) :
    1 / 2 ≤ arnoPartialEulerProd d M := by
  rw [arnoPartialEulerProd_def]
  have h1 : 1 - ∑ p ∈ Nat.primesBelow M, (1 - arnoEulerFactor d p) ≤
      ∏ p ∈ Nat.primesBelow M, arnoEulerFactor d p :=
    one_sub_sum_le_prod (Nat.primesBelow M) (arnoEulerFactor d)
      (fun p hp ↦ arnoEulerFactor_nonneg hd (Nat.prime_of_mem_primesBelow hp))
      (fun p hp ↦ arnoEulerFactor_le_one hd (Nat.prime_of_mem_primesBelow hp))
  have h2 : ∑ p ∈ Nat.primesBelow M, (1 - arnoEulerFactor d p) ≤
      ∑ p ∈ Nat.primesBelow M, ((p : ℝ) ^ 3)⁻¹ :=
    Finset.sum_le_sum fun p hp ↦ by
      linarith [one_sub_inv_cube_le_arnoEulerFactor hd (Nat.prime_of_mem_primesBelow hp)]
  have h3 : ∑ p ∈ Nat.primesBelow M, ((p : ℝ) ^ 3)⁻¹ ≤ 1 / 2 :=
    sum_primesBelow_inv_cube_le M
  linarith

/-- Quantitative tail bound for the difference of two partial Euler products. -/
theorem arnoPartialEulerProd_sub_le {d M N : ℕ} (hd : 2 ≤ d) (hM : 1 ≤ M) (hMN : M ≤ N) :
    arnoPartialEulerProd d M - arnoPartialEulerProd d N ≤ 1 / (M : ℝ) := by
  rw [arnoPartialEulerProd_def, arnoPartialEulerProd_def]
  have hsub : Nat.primesBelow M ⊆ Nat.primesBelow N := Nat.primesBelow_mono hMN
  rw [← Finset.prod_sdiff hsub]
  set P := ∏ p ∈ Nat.primesBelow M, arnoEulerFactor d p
  set Q := ∏ p ∈ Nat.primesBelow N \ Nat.primesBelow M, arnoEulerFactor d p
  have hP_le : P ≤ 1 :=
    Finset.prod_le_one₀
      (fun p hp ↦ arnoEulerFactor_nonneg hd (Nat.prime_of_mem_primesBelow hp))
      (fun p hp ↦ arnoEulerFactor_le_one hd (Nat.prime_of_mem_primesBelow hp))
  have hQ_le : Q ≤ 1 :=
    Finset.prod_le_one₀
      (fun p hp ↦ arnoEulerFactor_nonneg hd (Nat.prime_of_mem_primesBelow (Finset.sdiff_subset hp)))
      (fun p hp ↦ arnoEulerFactor_le_one hd (Nat.prime_of_mem_primesBelow (Finset.sdiff_subset hp)))
  have hQ_ge : 1 - ∑ p ∈ Nat.primesBelow N \ Nat.primesBelow M, (1 - arnoEulerFactor d p) ≤ Q :=
    one_sub_sum_le_prod (Nat.primesBelow N \ Nat.primesBelow M) (arnoEulerFactor d)
      (fun p hp ↦ arnoEulerFactor_nonneg hd (Nat.prime_of_mem_primesBelow (Finset.sdiff_subset hp)))
      (fun p hp ↦ arnoEulerFactor_le_one hd (Nat.prime_of_mem_primesBelow (Finset.sdiff_subset hp)))
  have hsum_le : ∑ p ∈ Nat.primesBelow N \ Nat.primesBelow M, (1 - arnoEulerFactor d p) ≤
      1 / (M : ℝ) := by
    calc
      ∑ p ∈ Nat.primesBelow N \ Nat.primesBelow M, (1 - arnoEulerFactor d p)
          ≤ ∑ p ∈ Nat.primesBelow N \ Nat.primesBelow M, ((p : ℝ) ^ 3)⁻¹ :=
        Finset.sum_le_sum fun p hp ↦ by
          linarith [one_sub_inv_cube_le_arnoEulerFactor hd
            (Nat.prime_of_mem_primesBelow (Finset.sdiff_subset hp))]
      _ ≤ 1 / (M : ℝ) := sum_primesBelow_sdiff_inv_cube_le hM
  have h1Q : 0 ≤ 1 - Q := sub_nonneg.mpr hQ_le
  have h1Q_le : 1 - Q ≤ 1 / (M : ℝ) := by linarith
  calc
    P - Q * P = P * (1 - Q) := by ring
    _ ≤ 1 * (1 - Q) := mul_le_mul_of_nonneg_right hP_le h1Q
    _ ≤ 1 / (M : ℝ) := by linarith

/-- The partial Euler products converge to `arnoRelEulerProd d` as `M → ∞`. -/
theorem tendsto_arnoPartialEulerProd {d : ℕ} (hd : 2 ≤ d) :
    Filter.Tendsto (arnoPartialEulerProd d) Filter.atTop (nhds (arnoRelEulerProd d)) := by
  rw [arnoRelEulerProd_def]
  have hbdd : BddBelow (Set.range (arnoPartialEulerProd d)) := by
    refine ⟨1 / 2, ?_⟩
    rintro _ ⟨M, rfl⟩
    exact half_le_arnoPartialEulerProd hd M
  exact tendsto_atTop_ciInf (arnoPartialEulerProd_antitone hd) hbdd

/-- The infinite relative Euler product is bounded below by `1 / 2` for `d ≥ 2`. -/
theorem half_le_arnoRelEulerProd {d : ℕ} (hd : 2 ≤ d) :
    1 / 2 ≤ arnoRelEulerProd d := by
  rw [arnoRelEulerProd_def]
  exact le_ciInf (half_le_arnoPartialEulerProd hd)

/-- The infinite relative Euler product is strictly positive for `d ≥ 2`. -/
theorem arnoRelEulerProd_pos {d : ℕ} (hd : 2 ≤ d) :
    0 < arnoRelEulerProd d := by
  linarith [half_le_arnoRelEulerProd hd]

/-- Quantitative tail bound between the `M`-th partial product and the infinite relative
Euler product for `d ≥ 2` and `M ≥ 1`. -/
theorem arnoPartialEulerProd_sub_rel_le {d M : ℕ} (hd : 2 ≤ d) (hM : 1 ≤ M) :
    arnoPartialEulerProd d M - arnoRelEulerProd d ≤ 1 / (M : ℝ) := by
  have hle : arnoPartialEulerProd d M - 1 / (M : ℝ) ≤ arnoRelEulerProd d := by
    refine ge_of_tendsto (tendsto_arnoPartialEulerProd hd) ?_
    filter_upwards [Filter.eventually_ge_atTop M] with N hMN
    linarith [arnoPartialEulerProd_sub_le hd hM hMN]
  linarith

/-! ### Comparison with the Riemann zeta Euler product -/

/-- Uniform comparison between `arnoPartialEulerProd d M` and the partial reciprocal Euler
product of `ζ(3)`. -/
theorem abs_arnoPartialEulerProd_sub_zeta_partial_le {d M : ℕ} (hd : 2 ≤ d) :
    |arnoPartialEulerProd d M - ∏ p ∈ Nat.primesBelow M, (1 - ((p : ℝ) ^ 3)⁻¹)| ≤
      1 / (2 : ℝ) ^ (d - 1) := by
  rw [arnoPartialEulerProd_def]
  have h1 :
      |∏ p ∈ Nat.primesBelow M, arnoEulerFactor d p -
          ∏ p ∈ Nat.primesBelow M, (1 - ((p : ℝ) ^ 3)⁻¹)| ≤
        ∑ p ∈ Nat.primesBelow M, |arnoEulerFactor d p - (1 - ((p : ℝ) ^ 3)⁻¹)| := by
    refine abs_prod_sub_prod_le (Nat.primesBelow M) (arnoEulerFactor d)
      (fun p ↦ 1 - ((p : ℝ) ^ 3)⁻¹) ?_ ?_
    · intro p hp
      have hpr := Nat.prime_of_mem_primesBelow hp
      rw [abs_of_nonneg (arnoEulerFactor_nonneg hd hpr)]
      exact arnoEulerFactor_le_one hd hpr
    · intro p hp
      have hpr := Nat.prime_of_mem_primesBelow hp
      have hp2 : (2 : ℝ) ≤ (p : ℝ) := two_le_cast_of_prime hpr
      have hinv_le : ((p : ℝ) ^ 3)⁻¹ ≤ 1 := by
        have : (1 : ℝ) ≤ (p : ℝ) ^ 3 := one_le_pow₀ (by linarith)
        exact inv_le_one_of_one_le₀ this
      rw [abs_of_nonneg (by linarith)]
      have hinv_nn : (0 : ℝ) ≤ ((p : ℝ) ^ 3)⁻¹ := by positivity
      linarith
  have h2 :
      ∑ p ∈ Nat.primesBelow M, |arnoEulerFactor d p - (1 - ((p : ℝ) ^ 3)⁻¹)| ≤
        ∑ p ∈ Nat.primesBelow M, 2 / ((2 : ℝ) ^ (d - 1) * (p : ℝ) ^ 3) :=
    Finset.sum_le_sum fun p hp ↦
      abs_arnoEulerFactor_sub_one_sub_inv_cube_le hd (Nat.prime_of_mem_primesBelow hp)
  have h3 :
      ∑ p ∈ Nat.primesBelow M, 2 / ((2 : ℝ) ^ (d - 1) * (p : ℝ) ^ 3) =
        2 / (2 : ℝ) ^ (d - 1) * ∑ p ∈ Nat.primesBelow M, ((p : ℝ) ^ 3)⁻¹ := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    ring
  have h4 :
      2 / (2 : ℝ) ^ (d - 1) * ∑ p ∈ Nat.primesBelow M, ((p : ℝ) ^ 3)⁻¹ ≤
        2 / (2 : ℝ) ^ (d - 1) * (1 / 2) :=
    mul_le_mul_of_nonneg_left (sum_primesBelow_inv_cube_le M) (by positivity)
  have h5 : 2 / (2 : ℝ) ^ (d - 1) * (1 / 2) = 1 / (2 : ℝ) ^ (d - 1) := by ring
  linarith

/-- For every integer `k ≥ 2`, the finite reciprocal Euler product of `ζ(k)` converges to
`(Re ζ(k))⁻¹`. -/
theorem tendsto_primPartialEulerProd {k : ℕ} (hk : 2 ≤ k) :
    Filter.Tendsto
      (fun M : ℕ ↦ ∏ p ∈ Nat.primesBelow M, (1 - ((p : ℝ) ^ k)⁻¹))
      Filter.atTop (nhds ((riemannZeta (k : ℂ)).re)⁻¹) := by
  have hk_gt : (1 : ℝ) < (k : ℝ) := by
    have : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    linarith
  have hre_gt : (1 : ℝ) < (k : ℂ).re := by simpa using hk_gt
  have heuler := riemannZeta_eulerProduct hre_gt
  have hzeta_re_pos : 0 < (riemannZeta (k : ℂ)).re := by
    simpa using riemannZeta_re_pos_of_one_lt hk_gt
  have hzeta_im : (riemannZeta (k : ℂ)).im = 0 := by
    simpa using riemannZeta_im_eq_zero_of_one_lt hk_gt
  have hzeta_ne : riemannZeta (k : ℂ) ≠ 0 := by
    intro h
    rw [h, Complex.zero_re] at hzeta_re_pos
    exact lt_irrefl 0 hzeta_re_pos
  have hinv : Filter.Tendsto
      (fun M : ℕ ↦ (∏ p ∈ Nat.primesBelow M, (1 - (p : ℂ) ^ (-(k : ℂ)))⁻¹)⁻¹)
      Filter.atTop (nhds (riemannZeta (k : ℂ))⁻¹) :=
    heuler.inv₀ hzeta_ne
  have hre_lim : ((riemannZeta (k : ℂ))⁻¹).re = ((riemannZeta (k : ℂ)).re)⁻¹ := by
    have hEq : riemannZeta (k : ℂ) = ((riemannZeta (k : ℂ)).re : ℂ) := by
      apply Complex.ext
      · simp
      · simp [hzeta_im]
    conv_lhs => rw [hEq, ← Complex.ofReal_inv, Complex.ofReal_re]
  have hreal : Filter.Tendsto
      (fun M : ℕ ↦ ((∏ p ∈ Nat.primesBelow M, (1 - (p : ℂ) ^ (-(k : ℂ)))⁻¹)⁻¹).re)
      Filter.atTop (nhds ((riemannZeta (k : ℂ)).re)⁻¹) := by
    rw [← hre_lim]
    exact Complex.continuous_re.continuousAt.tendsto.comp hinv
  refine hreal.congr fun M ↦ ?_
  have hprod :
      (∏ p ∈ Nat.primesBelow M, (1 - (p : ℂ) ^ (-(k : ℂ)))⁻¹)⁻¹ =
        ((∏ p ∈ Nat.primesBelow M, (1 - ((p : ℝ) ^ k)⁻¹) : ℝ) : ℂ) := by
    rw [← Finset.prod_inv_distrib]
    push_cast
    refine Finset.prod_congr rfl fun p _ ↦ ?_
    rw [inv_inv, Complex.cpow_neg, Complex.cpow_natCast]
  rw [hprod, Complex.ofReal_re]

/-- As the degree `d → ∞`, the relative Euler product `arnoRelEulerProd d` converges to
`(Re ζ(3))⁻¹`. -/
theorem tendsto_arnoRelEulerProd_atTop :
    Filter.Tendsto arnoRelEulerProd Filter.atTop (nhds ((riemannZeta (3 : ℂ)).re)⁻¹) := by
  have hbound : ∀ d : ℕ, 2 ≤ d →
      |arnoRelEulerProd d - ((riemannZeta (3 : ℂ)).re)⁻¹| ≤ 1 / (2 : ℝ) ^ (d - 1) := by
    intro d hd
    have hlim : Filter.Tendsto
        (fun M : ℕ ↦ |arnoPartialEulerProd d M - ∏ p ∈ Nat.primesBelow M, (1 - ((p : ℝ) ^ 3)⁻¹)|)
        Filter.atTop (nhds |arnoRelEulerProd d - ((riemannZeta (3 : ℂ)).re)⁻¹|) :=
      ((tendsto_arnoPartialEulerProd hd).sub
        (tendsto_primPartialEulerProd (k := 3) (by norm_num))).abs
    exact le_of_tendsto hlim
      (Filter.Eventually.of_forall fun M ↦ abs_arnoPartialEulerProd_sub_zeta_partial_le hd)
  have hzero : Filter.Tendsto (fun d : ℕ ↦ 1 / (2 : ℝ) ^ (d - 1)) Filter.atTop (nhds 0) := by
    have hhalf : Filter.Tendsto (fun n : ℕ ↦ (1 / 2 : ℝ) ^ n) Filter.atTop (nhds 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    have hcomp := hhalf.comp (Filter.tendsto_sub_atTop_nat 1)
    refine hcomp.congr fun d ↦ ?_
    simp [one_div, inv_pow]
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero_norm' ?_ hzero
  filter_upwards [Filter.eventually_ge_atTop 2] with d hd
  simpa [Real.norm_eq_abs] using hbound d hd

/-- Complex-valued version of `tendsto_arnoRelEulerProd_atTop`: the relative Euler product
converges to `ζ(3)⁻¹` in `ℂ` as `d → ∞`. -/
theorem tendsto_arnoRelEulerProd_complex_atTop :
    Filter.Tendsto (fun d : ℕ ↦ (arnoRelEulerProd d : ℂ)) Filter.atTop
      (nhds (riemannZeta (3 : ℂ))⁻¹) := by
  have h3_gt : (1 : ℝ) < (3 : ℝ) := by norm_num
  have him : (riemannZeta (3 : ℂ)).im = 0 := by
    simpa using riemannZeta_im_eq_zero_of_one_lt h3_gt
  have hEq : ((((riemannZeta (3 : ℂ)).re)⁻¹ : ℝ) : ℂ) = (riemannZeta (3 : ℂ))⁻¹ := by
    rw [Complex.ofReal_inv]
    congr 1
    apply Complex.ext
    · simp
    · simp [him]
  rw [← hEq]
  exact Complex.continuous_ofReal.continuousAt.tendsto.comp tendsto_arnoRelEulerProd_atTop

end

end Height
