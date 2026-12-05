module

public import PaperLib.NumberTheory.AutomorphicForm.GL3Newform
public import PaperLib.NumberTheory.LSeries.Ramanujan

import Mathlib.NumberTheory.LSeries.Injectivity
import Mathlib.NumberTheory.LSeries.Linearity
import Mathlib.RingTheory.PowerSeries.Expand
import Mathlib.RingTheory.PowerSeries.NoZeroDivisors

/-!
# $\mathrm{GL}_3$ Hecke Splitting, Finite Euler Factors, and Eisenstein Rankin–Selberg Identities

General arithmetic and Dirichlet-series theory of $\mathrm{GL}_3$ Hecke splitting coefficients,
finite Euler-factor modifications, local cubic Euler recurrences, and the exact
$\mathrm{GL}_3 \times \mathrm{GL}_2$ Eisenstein Rankin–Selberg convolution and Ramanujan residue
identities:
* **$\mathrm{GL}_3$ Hecke splitting and finite Euler factors**: Möbius-twisted splitting
  `AutomorphicForm.gl3HeckeSplitting`, finite Euler factor `AutomorphicForm.gl3FiniteEulerFactor`,
  divisor-sum identity `AutomorphicForm.sum_divisors_moebius_mul_div_cpow_eq_gl3FiniteEulerFactor`,
  and index-dilation $L$-series factorization `AutomorphicForm.LSeries_gl3HeckeSplitting`;
* **Local cubic Euler recurrence and prime Euler factors**: degree-$3$ polynomial
  `AutomorphicForm.gl3EulerPoly`, recurrence predicate `AutomorphicForm.HasGL3CubicRecurrence`,
  unitary Satake bridge `AutomorphicForm.hasGL3CubicRecurrence_gl3HeckeCoeffFromSatake`,
  non-vacuity witnesses, and prime-coprime restriction
  `AutomorphicForm.LSeries_coprime_prime_eq_gl3EulerPoly_mul`;
* **$\mathrm{GL}_3 \times \mathrm{GL}_2$ Eisenstein Rankin–Selberg and Ramanujan residue**:
  local polynomial identity `AutomorphicForm.gl3_gl2_eisenstein_local_poly_identity`, prime-power
  and global divisor convolutions `AutomorphicForm.gl3_gl2_eisenstein_prime_pow_conv` and
  `AutomorphicForm.gl3_gl2_eisenstein_conv`, Rankin–Selberg $L$-series product
  `AutomorphicForm.LSeries_gl3_gl2_eisenstein_rankinSelberg`, and the triple-Dirichlet Ramanujan
  residue identity `AutomorphicForm.gl3_ramanujan_residue_identity`.

## Main declarations

- `AutomorphicForm.gl3HeckeSplitting`, `AutomorphicForm.gl3FiniteEulerFactor`,
  `AutomorphicForm.sum_divisors_moebius_mul_div_cpow_eq_gl3FiniteEulerFactor`,
  `AutomorphicForm.LSeriesSummable_gl3HeckeSplitting`, `AutomorphicForm.LSeries_gl3HeckeSplitting`
- `AutomorphicForm.gl3EulerPoly`, `AutomorphicForm.HasGL3CubicRecurrence`,
  `AutomorphicForm.hasGL3CubicRecurrence_gl3HeckeCoeffFromSatake`,
  `AutomorphicForm.exists_hasGL3CubicRecurrence`,
  `AutomorphicForm.exists_not_hasGL3CubicRecurrence`,
  `AutomorphicForm.LSeries_coprime_prime_eq_gl3EulerPoly_mul`
- `AutomorphicForm.gl3_gl2_eisenstein_local_poly_identity`,
  `AutomorphicForm.gl3_gl2_eisenstein_prime_pow_conv`, `AutomorphicForm.gl3_gl2_eisenstein_conv`,
  `AutomorphicForm.LSeries_gl3_gl2_eisenstein_rankinSelberg`,
  `AutomorphicForm.gl3_ramanujan_residue_identity`
-/

@[expose] public section

open Complex Filter Finset
open scoped LSeries.notation Topology

namespace AutomorphicForm

/-! ### 1. $\mathrm{GL}_3$ Hecke Splitting Coefficient and Finite Euler Factor -/

section HeckeSplittingAndEulerFactor

open scoped ArithmeticFunction.Moebius

/-- Möbius-inverted $\mathrm{GL}_3$ Hecke splitting coefficient
$\sum_{r \mid \gcd(a, n)} \mu(r)\,\overline{f(a / r)}\,f(n / r)$ associated to an arithmetic
sequence $f : \mathbb{N} \to \mathbb{C}$. -/
noncomputable def gl3HeckeSplitting (f : ℕ → ℂ) (a n : ℕ) : ℂ :=
  ∑ r ∈ (Nat.gcd a n).divisors, (ArithmeticFunction.moebius r : ℂ) * star (f (a / r)) * f (n / r)

/-- Definitional unfolding of `AutomorphicForm.gl3HeckeSplitting`. -/
lemma gl3HeckeSplitting_def (f : ℕ → ℂ) (a n : ℕ) :
    gl3HeckeSplitting f a n = ∑ r ∈ (Nat.gcd a n).divisors,
      (ArithmeticFunction.moebius r : ℂ) * star (f (a / r)) * f (n / r) := rfl

@[simp, grind =]
theorem gl3HeckeSplitting_zero_left {f : ℕ → ℂ} (hf : f 0 = 0) (n : ℕ) :
    gl3HeckeSplitting f 0 n = 0 := by simp [gl3HeckeSplitting_def, hf]

@[simp, grind =]
theorem gl3HeckeSplitting_zero_right {f : ℕ → ℂ} (hf : f 0 = 0) (a : ℕ) :
    gl3HeckeSplitting f a 0 = 0 := by simp [gl3HeckeSplitting_def, hf]

@[simp, grind =]
theorem gl3HeckeSplitting_one_left {f : ℕ → ℂ} (hf : f 1 = 1) (n : ℕ) :
    gl3HeckeSplitting f 1 n = f n := by simp [gl3HeckeSplitting_def, hf]

@[simp, grind =]
theorem gl3HeckeSplitting_one_right {f : ℕ → ℂ} (hf : f 1 = 1) (a : ℕ) :
    gl3HeckeSplitting f a 1 = star (f a) := by simp [gl3HeckeSplitting_def, hf]

private lemma gcd_pow_pow (p k l : ℕ) : Nat.gcd (p ^ k) (p ^ l) = p ^ min k l := by
  rcases le_total k l with h | h
  · rw [min_eq_left h]; exact Nat.gcd_eq_left (Nat.pow_dvd_pow p h)
  · rw [min_eq_right h]; exact Nat.gcd_eq_right (Nat.pow_dvd_pow p h)

/-- Prime-power evaluation of `AutomorphicForm.gl3HeckeSplitting`: only $r = 1$ and (when
$k, l \ge 1$) $r = p$ survive Möbius cancellation. -/
@[simp]
theorem gl3HeckeSplitting_prime_pow (f : ℕ → ℂ) {p : ℕ} (hp : p.Prime) (k l : ℕ) :
    gl3HeckeSplitting f (p ^ k) (p ^ l) =
      if k = 0 ∨ l = 0 then star (f (p ^ k)) * f (p ^ l)
      else star (f (p ^ k)) * f (p ^ l) - star (f (p ^ (k - 1))) * f (p ^ (l - 1)) := by
  rw [gl3HeckeSplitting_def, gcd_pow_pow, Nat.sum_divisors_prime_pow hp]
  by_cases hkl : k = 0 ∨ l = 0
  · have hmin : min k l = 0 := by rcases hkl with rfl | rfl <;> simp
    simp [hkl, hmin]
  · push Not at hkl; obtain ⟨hk0, hl0⟩ := hkl
    obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le (le_min (Nat.pos_of_ne_zero hk0)
      (Nat.pos_of_ne_zero hl0))
    rw [ite_eq_right (by omega), hm, show 1 + m + 1 = m + 2 by omega,
      Finset.sum_range_succ' (n := m + 1), Finset.sum_range_succ' (n := m)]
    have hrest : ∑ j ∈ Finset.range m, (μ (p ^ (j + 2)) : ℂ) *
        star (f (p ^ k / p ^ (j + 2))) * f (p ^ l / p ^ (j + 2)) = 0 :=
      Finset.sum_eq_zero fun j _ ↦ by
        rw [ArithmeticFunction.moebius_apply_prime_pow hp (by omega), ite_eq_right (by omega)]; simp
    have hpdiv : ∀ {e : ℕ}, e ≠ 0 → p ^ e / p ^ 1 = p ^ (e - 1) := fun {e} he ↦ by
      conv_lhs => rw [← Nat.sub_add_cancel (Nat.pos_of_ne_zero he), pow_succ, pow_one,
        Nat.mul_div_cancel _ hp.pos]
    rw [hrest, zero_add, pow_zero, Nat.div_one, Nat.div_one, ArithmeticFunction.moebius_apply_one,
      hpdiv hk0, hpdiv hl0, pow_one, ArithmeticFunction.moebius_apply_prime hp]
    push_cast; ring

private lemma gcd_mul_mul_of_coprime {a₁ n₁ a₂ n₂ : ℕ}
    (hcop : Nat.Coprime (a₁ * n₁) (a₂ * n₂)) :
    Nat.gcd (a₁ * a₂) (n₁ * n₂) = Nat.gcd a₁ n₁ * Nat.gcd a₂ n₂ := by
  have ha₁a₂ : Nat.Coprime a₁ a₂ := hcop.of_dvd (dvd_mul_right a₁ n₁) (dvd_mul_right a₂ n₂)
  have ha₁n₂ : Nat.Coprime a₁ n₂ := hcop.of_dvd (dvd_mul_right a₁ n₁) (dvd_mul_left n₂ a₂)
  have ha₂n₁ : Nat.Coprime a₂ n₁ := (hcop.of_dvd (dvd_mul_left n₁ a₁) (dvd_mul_right a₂ n₂)).symm
  refine Nat.dvd_antisymm ?_ (Nat.dvd_gcd
    (mul_dvd_mul (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_left _ _))
    (mul_dvd_mul (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_right _ _)))
  set d := Nat.gcd (a₁ * a₂) (n₁ * n₂)
  have hd_eq : Nat.gcd d a₁ * Nat.gcd d a₂ = d :=
    (Nat.gcd_mul_gcd_eq_iff_dvd_mul_of_coprime ha₁a₂).mpr (Nat.gcd_dvd_left _ _)
  rw [← hd_eq]
  exact mul_dvd_mul
    (Nat.dvd_gcd (Nat.gcd_dvd_right d a₁)
      ((ha₁n₂.of_dvd_left (Nat.gcd_dvd_right d a₁)).dvd_of_dvd_mul_right
        ((Nat.gcd_dvd_left d a₁).trans (Nat.gcd_dvd_right _ _))))
    (Nat.dvd_gcd (Nat.gcd_dvd_right d a₂)
      ((ha₂n₁.of_dvd_left (Nat.gcd_dvd_right d a₂)).dvd_of_dvd_mul_left
        ((Nat.gcd_dvd_left d a₂).trans (Nat.gcd_dvd_right _ _))))

private lemma sum_divisors_mul_of_coprime {M₁ M₂ : ℕ} (hcop : Nat.Coprime M₁ M₂) (φ : ℕ → ℂ) :
    ∑ r ∈ (M₁ * M₂).divisors, φ r = ∑ r₁ ∈ M₁.divisors, ∑ r₂ ∈ M₂.divisors, φ (r₁ * r₂) := by
  rw [← Finset.sum_product']
  refine (Finset.sum_bij (fun p _ ↦ p.1 * p.2) (fun p hp ↦ ?_) (fun p₁ hp₁ p₂ hp₂ heq ↦ ?_)
    (fun r hr ↦ ?_) (fun _ _ ↦ rfl)).symm
  · obtain ⟨hr₁, hr₂⟩ := Finset.mem_product.mp hp
    exact Nat.mem_divisors.mpr
      ⟨mul_dvd_mul (Nat.dvd_of_mem_divisors hr₁) (Nat.dvd_of_mem_divisors hr₂),
        mul_ne_zero (Nat.mem_divisors.mp hr₁).2 (Nat.mem_divisors.mp hr₂).2⟩
  · obtain ⟨hp₁₁, hp₁₂⟩ := Finset.mem_product.mp hp₁
    obtain ⟨hp₂₁, hp₂₂⟩ := Finset.mem_product.mp hp₂
    have hgcd : ∀ {x y : ℕ}, x ∈ M₁.divisors → y ∈ M₂.divisors → Nat.gcd (x * y) M₁ = x :=
      fun hx hy ↦ by rw [mul_comm, Nat.gcd_mul_of_coprime_of_dvd
        (hcop.symm.of_dvd_left (Nat.dvd_of_mem_divisors hy)) (Nat.dvd_of_mem_divisors hx)]
    have hr1 : p₁.1 = p₂.1 := by rw [← hgcd hp₁₁ hp₁₂, heq, hgcd hp₂₁ hp₂₂]
    exact Prod.ext hr1 (mul_left_cancel₀ (Nat.pos_of_mem_divisors hp₁₁).ne' (hr1 ▸ heq))
  · obtain ⟨hdvd, hne⟩ := Nat.mem_divisors.mp hr
    exact ⟨(Nat.gcd r M₁, Nat.gcd r M₂), Finset.mem_product.mpr
      ⟨Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right _ _, left_ne_zero_of_mul hne⟩,
        Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right _ _, right_ne_zero_of_mul hne⟩⟩,
      (Nat.gcd_mul_gcd_eq_iff_dvd_mul_of_coprime hcop).mpr hdvd⟩

/-- Multiplicativity of `AutomorphicForm.gl3HeckeSplitting` across coprime index pairs
$\gcd(a_1 n_1, a_2 n_2) = 1$ for any coprime-multiplicative $f : \mathbb{N} \to \mathbb{C}$. -/
theorem gl3HeckeSplitting_mul_of_coprime {f : ℕ → ℂ}
    (hmul : ∀ {m n : ℕ}, Nat.Coprime m n → f (m * n) = f m * f n)
    {a₁ n₁ a₂ n₂ : ℕ} (hcop : Nat.Coprime (a₁ * n₁) (a₂ * n₂)) :
    gl3HeckeSplitting f (a₁ * a₂) (n₁ * n₂) =
      gl3HeckeSplitting f a₁ n₁ * gl3HeckeSplitting f a₂ n₂ := by
  have hf1_or : f 1 = 0 ∨ f 1 = 1 :=
    (mul_eq_zero.mp (by linear_combination -(hmul (Nat.coprime_one_right 1)) :
      f 1 * (f 1 - 1) = 0)).imp id sub_eq_zero.mp
  rcases hf1_or with hf10 | hf1
  · have hzero : ∀ k : ℕ, f k = 0 := fun k ↦ by
      simpa [hf10] using hmul (Nat.coprime_one_right k)
    simp [gl3HeckeSplitting_def, hzero]
  by_cases hz1 : a₁ * n₁ = 0
  · obtain ⟨rfl, rfl⟩ := mul_eq_one.mp (by simpa [hz1] using hcop : a₂ * n₂ = 1); simp [hf1]
  by_cases hz2 : a₂ * n₂ = 0
  · obtain ⟨rfl, rfl⟩ := mul_eq_one.mp (by simpa [hz2] using hcop : a₁ * n₁ = 1); simp [hf1]
  have ha₁a₂ : Nat.Coprime a₁ a₂ := hcop.of_dvd (dvd_mul_right a₁ n₁) (dvd_mul_right a₂ n₂)
  have hn₁n₂ : Nat.Coprime n₁ n₂ := hcop.of_dvd (dvd_mul_left n₁ a₁) (dvd_mul_left n₂ a₂)
  have hgcop : Nat.Coprime (Nat.gcd a₁ n₁) (Nat.gcd a₂ n₂) :=
    hcop.of_dvd ((Nat.gcd_dvd_left a₁ n₁).trans (dvd_mul_right a₁ n₁))
      ((Nat.gcd_dvd_left a₂ n₂).trans (dvd_mul_right a₂ n₂))
  rw [gl3HeckeSplitting_def, gl3HeckeSplitting_def, gl3HeckeSplitting_def,
    gcd_mul_mul_of_coprime hcop, sum_divisors_mul_of_coprime hgcop, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun r₁ hr₁ ↦ Finset.sum_congr rfl fun r₂ hr₂ ↦ ?_
  have hd₁a : r₁ ∣ a₁ := (Nat.dvd_of_mem_divisors hr₁).trans (Nat.gcd_dvd_left _ _)
  have hd₁n : r₁ ∣ n₁ := (Nat.dvd_of_mem_divisors hr₁).trans (Nat.gcd_dvd_right _ _)
  have hd₂a : r₂ ∣ a₂ := (Nat.dvd_of_mem_divisors hr₂).trans (Nat.gcd_dvd_left _ _)
  have hd₂n : r₂ ∣ n₂ := (Nat.dvd_of_mem_divisors hr₂).trans (Nat.gcd_dvd_right _ _)
  rw [ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime
      (hgcop.of_dvd (Nat.dvd_of_mem_divisors hr₁) (Nat.dvd_of_mem_divisors hr₂)),
    ← Nat.div_mul_div_comm hd₁a hd₂a, ← Nat.div_mul_div_comm hd₁n hd₂n,
    hmul (ha₁a₂.of_dvd (Nat.div_dvd_of_dvd hd₁a) (Nat.div_dvd_of_dvd hd₂a)),
    hmul (hn₁n₂.of_dvd (Nat.div_dvd_of_dvd hd₁n) (Nat.div_dvd_of_dvd hd₂n)), star_mul']
  push_cast; ring

/-- Finite $\mathrm{GL}_3$ Euler factor
$\prod_{p \mid a} \bigl(f(p^{v_p(a)}) - f(p^{v_p(a) - 1}) / p^w\bigr)$ attached to a sequence
$f : \mathbb{N} \to \mathbb{C}$, modulus $a \in \mathbb{N}$, and exponent $w \in \mathbb{C}$. -/
noncomputable def gl3FiniteEulerFactor (f : ℕ → ℂ) (a : ℕ) (w : ℂ) : ℂ :=
  ∏ p ∈ a.primeFactors,
    (f (p ^ (a.factorization p)) - f (p ^ (a.factorization p - 1)) / (p : ℂ) ^ w)

/-- Definitional unfolding of `AutomorphicForm.gl3FiniteEulerFactor`. -/
lemma gl3FiniteEulerFactor_def (f : ℕ → ℂ) (a : ℕ) (w : ℂ) :
    gl3FiniteEulerFactor f a w = ∏ p ∈ a.primeFactors,
      (f (p ^ (a.factorization p)) - f (p ^ (a.factorization p - 1)) / (p : ℂ) ^ w) := rfl

@[simp, grind =]
theorem gl3FiniteEulerFactor_zero (f : ℕ → ℂ) (w : ℂ) :
    gl3FiniteEulerFactor f 0 w = 1 := by simp [gl3FiniteEulerFactor_def]

@[simp, grind =]
theorem gl3FiniteEulerFactor_one (f : ℕ → ℂ) (w : ℂ) :
    gl3FiniteEulerFactor f 1 w = 1 := by simp [gl3FiniteEulerFactor_def]

@[simp, grind =]
theorem gl3FiniteEulerFactor_prime (f : ℕ → ℂ) {p : ℕ} (hp : p.Prime) (w : ℂ) :
    gl3FiniteEulerFactor f p w = f p - f 1 / (p : ℂ) ^ w := by
  rw [gl3FiniteEulerFactor_def, hp.primeFactors, Finset.prod_singleton, hp.factorization_self,
    pow_one, tsub_self, pow_zero]

@[simp, grind =]
theorem gl3FiniteEulerFactor_prime_pow (f : ℕ → ℂ) {p k : ℕ} (hp : p.Prime) (hk : 1 ≤ k) (w : ℂ) :
    gl3FiniteEulerFactor f (p ^ k) w = f (p ^ k) - f (p ^ (k - 1)) / (p : ℂ) ^ w := by
  rw [gl3FiniteEulerFactor_def, Nat.primeFactors_pow p (by omega), hp.primeFactors,
    Finset.prod_singleton, hp.factorization_pow, Finsupp.single_eq_same]

/-- Multiplicativity of `AutomorphicForm.gl3FiniteEulerFactor` on coprime moduli. -/
theorem gl3FiniteEulerFactor_mul_of_coprime (f : ℕ → ℂ) {a b : ℕ} (hab : Nat.Coprime a b)
    (w : ℂ) :
    gl3FiniteEulerFactor f (a * b) w =
      gl3FiniteEulerFactor f a w * gl3FiniteEulerFactor f b w := by
  rcases eq_or_ne a 0 with rfl | ha0
  · obtain rfl : b = 1 := by simpa using hab
    simp
  rcases eq_or_ne b 0 with rfl | hb0
  · obtain rfl : a = 1 := by simpa using hab
    simp
  have hfz : ∀ {x y p : ℕ}, y ≠ 0 → Disjoint x.primeFactors y.primeFactors →
      p ∈ x.primeFactors → y.factorization p = 0 := fun hy hdisj hp ↦
    Nat.factorization_eq_zero_of_not_dvd fun hdv ↦ Finset.disjoint_left.mp hdisj hp
      (Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hp, hdv, hy⟩)
  rw [gl3FiniteEulerFactor_def, gl3FiniteEulerFactor_def, gl3FiniteEulerFactor_def,
    hab.primeFactors_mul, Finset.prod_union hab.disjoint_primeFactors]
  congr 1
  · refine Finset.prod_congr rfl fun p hp ↦ ?_
    rw [Nat.factorization_mul ha0 hb0, Finsupp.add_apply, hfz hb0 hab.disjoint_primeFactors hp,
      add_zero]
  · refine Finset.prod_congr rfl fun p hp ↦ ?_
    rw [Nat.factorization_mul ha0 hb0, Finsupp.add_apply,
      hfz ha0 hab.disjoint_primeFactors.symm hp, zero_add]

/-- Divisor-sum Möbius factorization into `AutomorphicForm.gl3FiniteEulerFactor`: for any
multiplicative sequence $f : \mathbb{N} \to \mathbb{C}$ with $f(1) = 1$, integer $a \ge 1$, and
$w \in \mathbb{C}$,
$\sum_{r \mid a} \mu(r)\,f(a / r) / r^w = \mathrm{gl3FiniteEulerFactor}\,f\,a\,w$. -/
theorem sum_divisors_moebius_mul_div_cpow_eq_gl3FiniteEulerFactor {f : ℕ → ℂ}
    (hf1 : f 1 = 1) (hmul : ∀ {m n : ℕ}, Nat.Coprime m n → f (m * n) = f m * f n)
    {a : ℕ} (ha : 1 ≤ a) (w : ℂ) :
    (∑ r ∈ a.divisors, (ArithmeticFunction.moebius r : ℂ) * f (a / r) / (r : ℂ) ^ w) =
      gl3FiniteEulerFactor f a w := by
  induction a using Nat.recOnPosPrimePosCoprime with
  | zero => omega
  | one => simp [hf1]
  | prime_pow p k hp hk =>
    rw [gl3FiniteEulerFactor_prime_pow f hp hk w, Nat.sum_divisors_prime_pow hp]
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
    rw [show Nat.succ 0 + m = 1 + m from rfl, show 1 + m + 1 = m + 2 by omega,
      Finset.sum_range_succ' (n := m + 1), Finset.sum_range_succ' (n := m)]
    have hrest : ∑ j ∈ Finset.range m,
        (μ (p ^ (j + 2)) : ℂ) * f (p ^ (1 + m) / p ^ (j + 2)) / ((p ^ (j + 2) : ℕ) : ℂ) ^ w = 0 :=
      Finset.sum_eq_zero fun j _ ↦ by
        rw [ArithmeticFunction.moebius_apply_prime_pow hp (by omega), ite_eq_right (by omega)]; simp
    rw [hrest, zero_add, pow_zero, Nat.div_one, ArithmeticFunction.moebius_apply_one,
      Nat.cast_one, Complex.one_cpow, div_one, pow_one, ArithmeticFunction.moebius_apply_prime hp,
      show p ^ (1 + m) / p = p ^ m by rw [add_comm 1 m, pow_succ, Nat.mul_div_cancel _ hp.pos],
      add_tsub_cancel_left]
    push_cast; ring
  | coprime x y hx hy hxy ihx ihy =>
    rw [gl3FiniteEulerFactor_mul_of_coprime f hxy w, ← ihx (by omega), ← ihy (by omega),
      sum_divisors_mul_of_coprime hxy, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun r₁ hr₁ ↦ Finset.sum_congr rfl fun r₂ hr₂ ↦ ?_
    have hd₁ := Nat.dvd_of_mem_divisors hr₁
    have hd₂ := Nat.dvd_of_mem_divisors hr₂
    rw [ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime (hxy.of_dvd hd₁ hd₂),
      ← Nat.div_mul_div_comm hd₁ hd₂,
      hmul (hxy.of_dvd (Nat.div_dvd_of_dvd hd₁) (Nat.div_dvd_of_dvd hd₂)),
      Int.cast_mul, Nat.cast_mul, Complex.natCast_mul_natCast_cpow]
    ring

/-- Away from $n = 0$, `AutomorphicForm.gl3HeckeSplitting f a n` ($a \ge 1$) decomposes as a finite
divisor sum of `LSeries.dilate r f n`. -/
theorem gl3HeckeSplitting_eq_sum_dilate (f : ℕ → ℂ) {a : ℕ} (ha : 1 ≤ a) {n : ℕ} (hn : n ≠ 0) :
    gl3HeckeSplitting f a n = ∑ r ∈ a.divisors,
      ((ArithmeticFunction.moebius r : ℂ) * star (f (a / r))) * LSeries.dilate r f n := by
  have ha0 : a ≠ 0 := by omega
  rw [gl3HeckeSplitting_def, ← Finset.sum_subset (Nat.divisors_subset_of_dvd ha0
    (Nat.gcd_dvd_left a n))]
  · exact Finset.sum_congr rfl fun r hr ↦ by
      rw [LSeries.dilate_of_dvd hn (Nat.dvd_gcd_iff.mp (Nat.dvd_of_mem_divisors hr)).2]
  · intro r hra hrnot
    rw [LSeries.dilate_of_not_dvd (fun hrn ↦ hrnot <| Nat.mem_divisors.mpr
      ⟨Nat.dvd_gcd (Nat.dvd_of_mem_divisors hra) hrn, Nat.gcd_ne_zero_left ha0⟩), mul_zero]

/-- Summability of `LSeries (gl3HeckeSplitting f a)` at $w$ whenever $a \ge 1$ and `LSeries f` is
summable at $w$. -/
theorem LSeriesSummable_gl3HeckeSplitting {f : ℕ → ℂ} {a : ℕ} (ha : 1 ≤ a) {w : ℂ}
    (hf : LSeriesSummable f w) : LSeriesSummable (gl3HeckeSplitting f a) w := by
  have hlin : LSeriesSummable
      (∑ r ∈ a.divisors, ((μ r : ℂ) * star (f (a / r))) • LSeries.dilate r f) w :=
    LSeriesSummable.sum fun r hr ↦ (hf.dilate (Nat.pos_of_mem_divisors hr).ne').smul _
  refine (LSeriesSummable_congr w fun {n} hn ↦ ?_).mpr hlin
  rw [gl3HeckeSplitting_eq_sum_dilate f ha hn, Finset.sum_apply]
  exact Finset.sum_congr rfl fun _ _ ↦ rfl

/-- Divisor-sum $L$-series identity for `AutomorphicForm.gl3HeckeSplitting`: for $a \ge 1$ and
`LSeriesSummable f w`, $L(\mathrm{gl3HeckeSplitting}\,f\,a, w) =
L(f, w) \sum_{r \mid a} \mu(r)\,\overline{f(a / r)} / r^w$. -/
theorem LSeries_gl3HeckeSplitting_eq_mul_sum {f : ℕ → ℂ} {a : ℕ} (ha : 1 ≤ a) {w : ℂ}
    (hf : LSeriesSummable f w) :
    LSeries (gl3HeckeSplitting f a) w = LSeries f w *
      ∑ r ∈ a.divisors, (ArithmeticFunction.moebius r : ℂ) * star (f (a / r)) / (r : ℂ) ^ w := by
  rw [LSeries_congr (g := ∑ r ∈ a.divisors, ((μ r : ℂ) * star (f (a / r))) • LSeries.dilate r f)
      (fun {n} hn ↦ by rw [gl3HeckeSplitting_eq_sum_dilate f ha hn, Finset.sum_apply]; rfl) w,
    LSeries_sum fun r hr ↦ (hf.dilate (Nat.pos_of_mem_divisors hr).ne').smul _, Finset.mul_sum]
  refine Finset.sum_congr rfl fun r hr ↦ ?_
  rw [LSeries_smul, LSeries_dilate (Nat.pos_of_mem_divisors hr).ne', Complex.cpow_neg,
    div_eq_mul_inv]; ring

/-- Finite Euler-factor $L$-series identity for `AutomorphicForm.gl3HeckeSplitting`: for any
multiplicative sequence $f : \mathbb{N} \to \mathbb{C}$ with $f(1) = 1$, modulus $a \ge 1$, and
$w \in \mathbb{C}$ with `LSeriesSummable f w`,
$L(\mathrm{gl3HeckeSplitting}\,f\,a, w) =
L(f, w)\,\mathrm{gl3FiniteEulerFactor}\,(\overline{f})\,a\,w$. -/
theorem LSeries_gl3HeckeSplitting {f : ℕ → ℂ}
    (hf1 : f 1 = 1) (hmul : ∀ {m n : ℕ}, Nat.Coprime m n → f (m * n) = f m * f n)
    {a : ℕ} (ha : 1 ≤ a) {w : ℂ} (hf : LSeriesSummable f w) :
    LSeries (gl3HeckeSplitting f a) w =
      LSeries f w * gl3FiniteEulerFactor (fun n ↦ star (f n)) a w := by
  rw [LSeries_gl3HeckeSplitting_eq_mul_sum ha hf,
    sum_divisors_moebius_mul_div_cpow_eq_gl3FiniteEulerFactor (f := fun n ↦ star (f n))
      (by simp [hf1]) (fun hmn ↦ by rw [hmul hmn, star_mul']) ha w]

end HeckeSplittingAndEulerFactor

/-! ### 2. $\mathrm{GL}_3$ Local Cubic Euler Recurrence and Satake Realization -/

section CubicRecurrence

/-- Unramified unimodular $\mathrm{GL}_3$ inverse Euler polynomial $1 - a t + b t^2 - t^3 \in R$
over a ring $R$. -/
def gl3EulerPoly {R : Type*} [Ring R] (a b t : R) : R := 1 - a * t + b * t ^ 2 - t ^ 3

/-- Definitional unfolding of `AutomorphicForm.gl3EulerPoly`. -/
lemma gl3EulerPoly_def {R : Type*} [Ring R] (a b t : R) :
    gl3EulerPoly a b t = 1 - a * t + b * t ^ 2 - t ^ 3 := rfl

@[simp, grind =]
theorem gl3EulerPoly_zero_right {R : Type*} [Ring R] (a b : R) :
    gl3EulerPoly a b 0 = 1 := by simp [gl3EulerPoly_def]

/-- On the unimodular locus $\alpha\beta\gamma = 1$, $(1 - \alpha t)(1 - \beta t)(1 - \gamma t)$
equals `gl3EulerPoly` evaluated at $s_{(1, 0, 0)}$ and $s_{(1, 1, 0)}$. -/
theorem prod_one_sub_eq_gl3EulerPoly {R : Type*} [CommRing R] {α β γ : R}
    (h : α * β * γ = 1) (t : R) :
    (1 - α * t) * (1 - β * t) * (1 - γ * t) =
      gl3EulerPoly (cubicSchurEval 0 1 α β γ) (cubicSchurEval 1 0 α β γ) t := by
  rw [prod_one_sub_eq_cubicSchurEval, h, one_mul, gl3EulerPoly_def]

/-- Predicate asserting that $f : \mathbb{N} \to \mathbb{C}$ is a zero-normalized multiplicative
arithmetic sequence satisfying the unramified self-contragredient $\mathrm{GL}_3$ cubic Hecke
recurrence $f(p^2) = f(p)^2 - \overline{f(p)}$ and
$f(p^{k+3}) = f(p) f(p^{k+2}) - \overline{f(p)} f(p^{k+1}) + f(p^k)$ at every prime $p$. -/
def HasGL3CubicRecurrence (f : ℕ → ℂ) : Prop :=
  f 0 = 0 ∧ f 1 = 1 ∧ (∀ {m n : ℕ}, Nat.Coprime m n → f (m * n) = f m * f n) ∧
    ∀ {p : ℕ}, p.Prime → f (p ^ 2) = f p ^ 2 - star (f p) ∧
      ∀ k : ℕ, f (p ^ (k + 3)) = f p * f (p ^ (k + 2)) - star (f p) * f (p ^ (k + 1)) + f (p ^ k)

/-- Definitional unfolding of `AutomorphicForm.HasGL3CubicRecurrence`. -/
lemma hasGL3CubicRecurrence_def (f : ℕ → ℂ) :
    HasGL3CubicRecurrence f = (f 0 = 0 ∧ f 1 = 1 ∧
      (∀ {m n : ℕ}, Nat.Coprime m n → f (m * n) = f m * f n) ∧
      ∀ {p : ℕ}, p.Prime → f (p ^ 2) = f p ^ 2 - star (f p) ∧
        ∀ k : ℕ, f (p ^ (k + 3)) =
          f p * f (p ^ (k + 2)) - star (f p) * f (p ^ (k + 1)) + f (p ^ k)) := rfl

@[simp, grind =]
lemma hasGL3CubicRecurrence_iff (f : ℕ → ℂ) :
    HasGL3CubicRecurrence f ↔ f 0 = 0 ∧ f 1 = 1 ∧
      (∀ {m n : ℕ}, Nat.Coprime m n → f (m * n) = f m * f n) ∧
      ∀ {p : ℕ}, p.Prime → f (p ^ 2) = f p ^ 2 - star (f p) ∧
        ∀ k : ℕ, f (p ^ (k + 3)) =
          f p * f (p ^ (k + 2)) - star (f p) * f (p ^ (k + 1)) + f (p ^ k) := Iff.rfl

namespace HasGL3CubicRecurrence

variable {f : ℕ → ℂ} (hf : HasGL3CubicRecurrence f)
include hf

theorem map_zero : f 0 = 0 := hf.1

theorem map_one : f 1 = 1 := hf.2.1

theorem mul_of_coprime {m n : ℕ} (h : Nat.Coprime m n) : f (m * n) = f m * f n := hf.2.2.1 h

theorem prime_sq {p : ℕ} (hp : p.Prime) : f (p ^ 2) = f p ^ 2 - star (f p) := (hf.2.2.2 hp).1

theorem prime_pow_add_three {p : ℕ} (hp : p.Prime) (k : ℕ) :
    f (p ^ (k + 3)) = f p * f (p ^ (k + 2)) - star (f p) * f (p ^ (k + 1)) + f (p ^ k) :=
  (hf.2.2.2 hp).2 k

/-- Pointwise complex conjugation preserves `AutomorphicForm.HasGL3CubicRecurrence`. -/
theorem star_comp : HasGL3CubicRecurrence (fun n ↦ star (f n)) := by
  refine ⟨by simp [hf.map_zero], by simp [hf.map_one],
    fun hmn ↦ by dsimp only; rw [hf.mul_of_coprime hmn, star_mul'], fun hp ↦ ⟨?_, fun k ↦ ?_⟩⟩
  · simpa only [star_sub, star_pow, star_star] using congrArg star (hf.prime_sq hp)
  · simpa only [star_add, star_sub, star_mul', star_star] using
      congrArg star (hf.prime_pow_add_three hp k)

end HasGL3CubicRecurrence

private lemma cubicSchurEval_zero_add_three {R : Type*} [CommRing R] (k : ℕ) (α β γ : R) :
    cubicSchurEval 0 (k + 3) α β γ =
      cubicSchurEval 0 1 α β γ * cubicSchurEval 0 (k + 2) α β γ -
        cubicSchurEval 1 0 α β γ * cubicSchurEval 0 (k + 1) α β γ +
        α * β * γ * cubicSchurEval 0 k α β γ := by
  let xℤ : MvPolynomial (Fin 3) ℤ := MvPolynomial.X 0
  let yℤ : MvPolynomial (Fin 3) ℤ := MvPolynomial.X 1
  let zℤ : MvPolynomial (Fin 3) ℤ := MvPolynomial.X 2
  have hne : vandermonde3 xℤ yℤ zℤ ≠ 0 := fun h ↦ by
    have h0 := congrArg (MvPolynomial.eval ![(2 : ℤ), 1, 0]) h
    simp [vandermonde3_def, xℤ, yℤ, zℤ] at h0
  have hℤ : cubicSchurEval 0 (k + 3) xℤ yℤ zℤ =
      cubicSchurEval 0 1 xℤ yℤ zℤ * cubicSchurEval 0 (k + 2) xℤ yℤ zℤ -
        cubicSchurEval 1 0 xℤ yℤ zℤ * cubicSchurEval 0 (k + 1) xℤ yℤ zℤ +
        xℤ * yℤ * zℤ * cubicSchurEval 0 k xℤ yℤ zℤ := by
    refine mul_right_cancel₀ hne ?_
    rw [add_mul, sub_mul, mul_assoc (cubicSchurEval 0 1 _ _ _),
      mul_assoc (cubicSchurEval 1 0 _ _ _), mul_assoc (xℤ * yℤ * zℤ),
      cubicSchurEval_mul_vandermonde3, cubicSchurEval_mul_vandermonde3,
      cubicSchurEval_mul_vandermonde3, cubicSchurEval_mul_vandermonde3]
    simp only [zero_add, cubicSchurEval_zero_one, cubicSchurEval_one_zero, alternant3_expand,
      pow_zero, pow_one, mul_one]; ring
  simpa only [map_cubicSchurEval, map_add, map_sub, map_mul, MvPolynomial.eval₂Hom_X',
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons, xℤ, yℤ, zℤ] using
      congrArg (MvPolynomial.eval₂Hom (Int.castRingHom R) ![α, β, γ]) hℤ

/-- Any Satake family `satake : ℕ → Fin 3 → ℂ` that is unimodular ($\alpha_p\beta_p\gamma_p = 1$)
and unitary ($\{\alpha_p^{-1}, \beta_p^{-1}, \gamma_p^{-1}\} =
\{\overline{\alpha_p}, \overline{\beta_p}, \overline{\gamma_p}\}$) at every prime $p$ produces a
sequence `gl3HeckeCoeffFromSatake satake 1` satisfying `AutomorphicForm.HasGL3CubicRecurrence`. -/
theorem hasGL3CubicRecurrence_gl3HeckeCoeffFromSatake (satake : ℕ → Fin 3 → ℂ)
    (hprod : ∀ p : ℕ, p.Prime → satake p 0 * satake p 1 * satake p 2 = 1)
    (hunit : ∀ p : ℕ, p.Prime →
      ({(satake p 0)⁻¹, (satake p 1)⁻¹, (satake p 2)⁻¹} : Set ℂ) =
        {star (satake p 0), star (satake p 1), star (satake p 2)}) :
    HasGL3CubicRecurrence (gl3HeckeCoeffFromSatake satake 1) := by
  refine ⟨gl3HeckeCoeffFromSatake_zero_right satake 1, gl3HeckeCoeffFromSatake_one_one satake,
    fun {m n} hmn ↦ ?_, fun {p} hp ↦ ?_⟩
  · simpa only [one_mul] using
      gl3HeckeCoeffFromSatake_mul_of_coprime satake (m₁ := 1) (n₁ := m) (m₂ := 1) (n₂ := n)
        (by simpa using hmn)
  · have hpow : ∀ l : ℕ, gl3HeckeCoeffFromSatake satake 1 (p ^ l) =
        cubicSchurEval 0 l (satake p 0) (satake p 1) (satake p 2) := fun l ↦ by
      simpa only [pow_zero] using gl3HeckeCoeffFromSatake_prime_pow satake hp 0 l
    have hp1 : gl3HeckeCoeffFromSatake satake 1 p =
        cubicSchurEval 0 1 (satake p 0) (satake p 1) (satake p 2) := by
      simpa only [pow_one] using hpow 1
    have hdual : cubicSchurEval 1 0 (satake p 0) (satake p 1) (satake p 2) =
        star (cubicSchurEval 0 1 (satake p 0) (satake p 1) (satake p 2)) :=
      cubicSchurEval_star_of_set_eq_complex 0 1 (hprod p hp) (hunit p hp)
    exact ⟨by rw [hpow 2, hp1, ← hdual, cubicSchurEval_zero_two, cubicSchurEval_zero_one,
        cubicSchurEval_one_zero]; ring,
      fun k ↦ by rw [hpow (k + 3), hpow (k + 2), hpow (k + 1), hpow k,
        cubicSchurEval_zero_add_three, hprod p hp, one_mul, hdual, hp1]⟩

/-- Every level-$1$ spherical cuspidal $\mathrm{GL}_3$ newform $\pi$ satisfies
`AutomorphicForm.HasGL3CubicRecurrence` for its standard Hecke sequence `π.heckeCoeff 1`. -/
theorem GL3CuspNewform.hasGL3CubicRecurrence_heckeCoeff_one (π : GL3CuspNewform 1) :
    HasGL3CubicRecurrence (π.heckeCoeff 1) := by
  rw [show π.heckeCoeff 1 = gl3HeckeCoeffFromSatake π.satake 1 from funext (π.heckeCoeff_def 1)]
  refine hasGL3CubicRecurrence_gl3HeckeCoeffFromSatake π.satake
    (fun p hp ↦ π.unramified_prod p hp hp.not_dvd_one) (fun p hp ↦ Set.ext fun z ↦ ?_)
  simpa using congrArg (z ∈ ·) (π.unramified_unitary p hp hp.not_dvd_one)

/-- Positive non-vacuity witness: the ternary divisor sequence $d_3(n)$ (arising from the trivial
Satake parameter `fun _ _ ↦ 1`) satisfies `AutomorphicForm.HasGL3CubicRecurrence`. -/
theorem exists_hasGL3CubicRecurrence : ∃ f : ℕ → ℂ, HasGL3CubicRecurrence f :=
  ⟨gl3HeckeCoeffFromSatake (fun _ _ ↦ 1) 1,
    hasGL3CubicRecurrence_gl3HeckeCoeffFromSatake (fun _ _ ↦ 1) (fun _ _ ↦ by norm_num)
      (fun _ _ ↦ by simp)⟩

/-- Negative non-tautology witness: the zero-normalized constant-$1$ multiplicative sequence
($n \mapsto \mathbf{1}_{n \ge 1}$) does not satisfy `AutomorphicForm.HasGL3CubicRecurrence`. -/
theorem exists_not_hasGL3CubicRecurrence : ∃ f : ℕ → ℂ, ¬ HasGL3CubicRecurrence f :=
  ⟨fun n ↦ if n = 0 then 0 else 1, fun hf ↦ by have h := hf.prime_sq Nat.prime_two; norm_num at h⟩

private lemma coprime_prime_apply_eq_dilate {f : ℕ → ℂ} (hf : HasGL3CubicRecurrence f)
    {p : ℕ} (hp : p.Prime) {n : ℕ} (hn : n ≠ 0) :
    (if Nat.Coprime n p then f n else 0) =
      f n - f p * LSeries.dilate p f n +
        star (f p) * LSeries.dilate (p ^ 2) f n - LSeries.dilate (p ^ 3) f n := by
  set v := n.factorization p; set m := n / p ^ v
  have hdecomp : n = p ^ v * m := (Nat.mul_div_cancel' (Nat.ordProj_dvd n p)).symm
  have hcop_pm : Nat.Coprime p m := Nat.coprime_ordCompl hp hn
  have hfm : ∀ j : ℕ, f (p ^ j * m) = f (p ^ j) * f m :=
    fun j ↦ hf.mul_of_coprime (hcop_pm.pow_left j)
  have hdvd_iff : ∀ j : ℕ, p ^ j ∣ n ↔ j ≤ v := fun j ↦ by
    rw [hdecomp]
    exact ⟨fun h ↦ (Nat.pow_dvd_pow_iff_le_right hp.one_lt).mp
        (((hcop_pm.pow_left j).dvd_mul_right).mp h),
      fun hj ↦ (Nat.pow_dvd_pow p hj).trans (dvd_mul_right _ _)⟩
  have hdil : ∀ j : ℕ, LSeries.dilate (p ^ j) f n =
      if j ≤ v then f (p ^ (v - j)) * f m else 0 := fun j ↦ by
    by_cases hj : j ≤ v
    · rw [ite_eq_left hj, LSeries.dilate_of_dvd hn ((hdvd_iff j).mpr hj),
        Nat.div_eq_of_eq_mul_left (pow_pos hp.pos j) (by
          rw [hdecomp, mul_right_comm (p ^ (v - j)) m (p ^ j), ← pow_add, Nat.sub_add_cancel hj]),
        hfm]
    · rw [ite_eq_right hj, LSeries.dilate_of_not_dvd (mt (hdvd_iff j).mp hj)]
  have hcop_np : Nat.Coprime n p ↔ v = 0 := by
    rw [Nat.coprime_comm, hp.coprime_iff_not_dvd, ← pow_one p, hdvd_iff 1]; omega
  rw [show LSeries.dilate p f n = if 1 ≤ v then f (p ^ (v - 1)) * f m else 0 by
    simpa only [pow_one] using hdil 1, hdil 2, hdil 3]
  conv_rhs => rw [hdecomp, hfm v]
  match v with
  | 0 => rw [ite_eq_left (hcop_np.mpr rfl), hdecomp, hfm 0]; simp
  | 1 => simp [show ¬ Nat.Coprime n p from fun hc ↦ by have := hcop_np.mp hc; omega, hf.map_one]
  | 2 =>
    rw [ite_eq_right (fun hc ↦ by have := hcop_np.mp hc; omega), ite_eq_left (by omega : 1 ≤ 2),
      ite_eq_left (le_rfl : 2 ≤ 2), ite_eq_right (by omega : ¬ 3 ≤ 2), show 2 - 1 = 1 from rfl,
      pow_one, tsub_self, pow_zero, hf.map_one, hf.prime_sq hp]; ring
  | k + 3 =>
    rw [ite_eq_right (fun hc ↦ by have := hcop_np.mp hc; omega), ite_eq_left (by omega : 1 ≤ k + 3),
      ite_eq_left (by omega : 2 ≤ k + 3), ite_eq_left (by omega : 3 ≤ k + 3),
      show k + 3 - 1 = k + 2 by omega, show k + 3 - 2 = k + 1 by omega,
      Nat.add_sub_cancel, hf.prime_pow_add_three hp k]; ring

/-- Removing a prime $p$ from a sequence satisfying `AutomorphicForm.HasGL3CubicRecurrence`
preserves $L$-series summability. -/
theorem LSeriesSummable_coprime_prime {f : ℕ → ℂ} (hf : HasGL3CubicRecurrence f)
    {p : ℕ} (hp : p.Prime) {s : ℂ} (hsum : LSeriesSummable f s) :
    LSeriesSummable (fun n ↦ if Nat.Coprime n p then f n else 0) s :=
  (LSeriesSummable_congr s fun {n} hn ↦ by
    simpa [Pi.sub_apply, Pi.add_apply, Pi.smul_apply] using coprime_prime_apply_eq_dilate hf hp hn
  ).mpr (((hsum.sub ((hsum.dilate hp.ne_zero).smul (f p))).add
    ((hsum.dilate (pow_ne_zero 2 hp.ne_zero)).smul (star (f p)))).sub
    (hsum.dilate (pow_ne_zero 3 hp.ne_zero)))

/-- Prime Euler-factor removal identity: for `HasGL3CubicRecurrence f`, prime $p$, and
$s \in \mathbb{C}$ with `LSeriesSummable f s`, restricting $f$ to indices coprime to $p$ multiplies
$L(f, s)$ by `gl3EulerPoly (f p) (star (f p)) ((p : ℂ) ^ (-s))`. -/
theorem LSeries_coprime_prime_eq_gl3EulerPoly_mul {f : ℕ → ℂ} (hf : HasGL3CubicRecurrence f)
    {p : ℕ} (hp : p.Prime) {s : ℂ} (hsum : LSeriesSummable f s) :
    LSeries (fun n ↦ if Nat.Coprime n p then f n else 0) s =
      gl3EulerPoly (f p) (star (f p)) ((p : ℂ) ^ (-s)) * LSeries f s := by
  have hd1 := (hsum.dilate hp.ne_zero).smul (f p)
  have hd2 := (hsum.dilate (pow_ne_zero 2 hp.ne_zero)).smul (star (f p))
  have hd3 := hsum.dilate (pow_ne_zero 3 hp.ne_zero)
  rw [LSeries_congr (g := f - f p • LSeries.dilate p f +
      star (f p) • LSeries.dilate (p ^ 2) f - LSeries.dilate (p ^ 3) f)
      (fun {n} hn ↦ by simpa [Pi.sub_apply, Pi.add_apply, Pi.smul_apply] using
        coprime_prime_apply_eq_dilate hf hp hn) s,
    LSeries_sub ((hsum.sub hd1).add hd2) hd3, LSeries_add (hsum.sub hd1) hd2,
    LSeries_sub hsum hd1, LSeries_smul, LSeries_smul,
    show LSeries.dilate (p ^ 3) f = LSeries.dilate p (LSeries.dilate (p ^ 2) f) by
      rw [LSeries.dilate_dilate, pow_succ],
    show LSeries.dilate (p ^ 2) f = LSeries.dilate p (LSeries.dilate p f) by
      rw [LSeries.dilate_dilate, sq]]
  simp only [LSeries_dilate hp.ne_zero, gl3EulerPoly_def]; ring

end CubicRecurrence

/-! ### 3. Exact $\mathrm{GL}_3 \times \mathrm{GL}_2$ Eisenstein Rankin–Selberg Identity -/

section EisensteinRankinSelberg

/-- Local polynomial identity underlying the $\mathrm{GL}_3 \times \mathrm{GL}_2$ Eisenstein
Rankin–Selberg Euler product over any commutative ring $R$ whenever $u v = 1$. -/
theorem gl3_gl2_eisenstein_local_poly_identity {R : Type*} [CommRing R]
    (a b u v X : R) (huv : u * v = 1) :
    u * (1 - u * X ^ 3) * (1 - a * (v * X) + b * (v * X) ^ 2 - (v * X) ^ 3) -
      v * (1 - v * X ^ 3) * (1 - a * (u * X) + b * (u * X) ^ 2 - (u * X) ^ 3) =
    (u - v) * (1 - b * X ^ 2 + a * X ^ 4 - X ^ 6) := by
  linear_combination (-b * (u - v) * X ^ 2 + (u ^ 2 - v ^ 2) * X ^ 3 + a * (u - v) * X ^ 4 -
    (u - v) * (u * v + 1) * X ^ 6) * huv

open PowerSeries

private lemma gl3EulerPoly_powerSeries_mul_eq_one {f : ℕ → ℂ} (hf : HasGL3CubicRecurrence f)
    {p : ℕ} (hp : p.Prime) (z : ℂ) :
    ((1 : PowerSeries ℂ) - C (f p * z) * X + C (star (f p) * z ^ 2) * X ^ 2 - C (z ^ 3) * X ^ 3) *
      mk (fun m ↦ f (p ^ m) * z ^ m) = 1 := by
  set F : PowerSeries ℂ := mk fun m ↦ f (p ^ m) * z ^ m
  ext n
  rw [show ((1 : PowerSeries ℂ) - C (f p * z) * X + C (star (f p) * z ^ 2) * X ^ 2 -
      C (z ^ 3) * X ^ 3) * F =
    F - C (f p * z) * (X * F) + C (star (f p) * z ^ 2) * (X ^ 2 * F) - C (z ^ 3) * (X ^ 3 * F)
    by ring]
  match n with
  | 0 => simp [F, hf.map_one]
  | 1 =>
    simp only [map_sub, map_add, coeff_C_mul, coeff_succ_X_mul, coeff_X_pow_mul',
      Nat.not_le_of_gt (by decide : 1 < 2), Nat.not_le_of_gt (by decide : 1 < 3), ↓reduceIte,
      mul_zero, add_zero, sub_zero, F, coeff_mk, pow_one, pow_zero, hf.map_one, coeff_one,
      one_ne_zero]; ring
  | 2 =>
    simp only [map_sub, map_add, coeff_C_mul, coeff_succ_X_mul, coeff_X_pow_mul', le_rfl,
      (by decide : ¬ 3 ≤ 2), ↓reduceIte, tsub_self, mul_zero, sub_zero, F, coeff_mk, pow_one,
      pow_zero, hf.map_one, hf.prime_sq hp, coeff_one, OfNat.ofNat_ne_zero]; ring
  | k + 3 =>
    have h1 : k + 3 = (k + 1) + 2 := by omega
    rw [map_sub, map_add, map_sub, coeff_C_mul, coeff_C_mul, coeff_C_mul, coeff_succ_X_mul,
      coeff_X_pow_mul F 3 k, h1, coeff_X_pow_mul F 2 (k + 1), ← h1]
    simp only [F, coeff_mk, coeff_one, Nat.add_eq_zero_iff, OfNat.ofNat_ne_zero, and_false,
      ↓reduceIte, hf.prime_pow_add_three hp k]; ring

private lemma coeff_expand_two_mul_mk (c g : ℕ → ℂ) (N : ℕ) :
    coeff N (expand 2 two_ne_zero (mk c) * mk g) =
      ∑ k ∈ Finset.range (N / 2 + 1), c k * g (N - 2 * k) := by
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  let S := (Finset.range (N / 2 + 1)).image (fun k ↦ 2 * k)
  have hsub : S ⊆ Finset.range (N + 1) := fun i hi ↦ by
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hi
    exact Finset.mem_range.mpr (by have := Finset.mem_range.mp hk; omega)
  rw [← Finset.sum_subset hsub (fun i hi hiS ↦ by
    rw [coeff_expand_of_not_dvd 2 two_ne_zero _ (fun ⟨k, hk⟩ ↦ hiS <| Finset.mem_image.mpr
      ⟨k, Finset.mem_range.mpr (by have := Finset.mem_range.mp hi; omega), hk.symm⟩), zero_mul]),
    Finset.sum_image (mul_right_injective₀ two_ne_zero).injOn]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [coeff_expand_mul, coeff_mk, coeff_mk]

private lemma coeff_gl3HeckeSplitting_gen (f : ℕ → ℂ) {p : ℕ} (hp : p.Prime) (u v : ℂ) (N : ℕ) :
    coeff N (expand 2 two_ne_zero (mk fun k ↦ star (f (p ^ k))) *
      (mk (fun m ↦ f (p ^ m) * completeSatakePoly m u v) -
        X ^ 3 * mk (fun m ↦ f (p ^ m) * completeSatakePoly (m + 1) u v))) =
      ∑ k ∈ Finset.range (N / 2 + 1),
        gl3HeckeSplitting f (p ^ k) (p ^ (N - 2 * k)) * completeSatakePoly (N - 2 * k) u v := by
  set G₂ := expand 2 two_ne_zero (mk fun k ↦ star (f (p ^ k)))
  set A₀ := mk fun m ↦ f (p ^ m) * completeSatakePoly m u v
  set A₁ := mk fun m ↦ f (p ^ m) * completeSatakePoly (m + 1) u v
  rw [show G₂ * (A₀ - X ^ 3 * A₁) = G₂ * A₀ - X ^ 3 * (G₂ * A₁) by ring, map_sub,
    coeff_expand_two_mul_mk, coeff_X_pow_mul']
  by_cases hN : 3 ≤ N
  · rw [ite_eq_left hN, coeff_expand_two_mul_mk]
    have hext : (∑ j ∈ Finset.range ((N - 3) / 2 + 1),
        star (f (p ^ j)) * (f (p ^ (N - 3 - 2 * j)) * completeSatakePoly (N - 3 - 2 * j + 1) u v)) =
        ∑ j ∈ Finset.range (N / 2),
          if N - 2 * (j + 1) = 0 then 0
          else star (f (p ^ j)) *
            (f (p ^ (N - 2 * (j + 1) - 1)) * completeSatakePoly (N - 2 * (j + 1)) u v) := by
      rw [← Finset.sum_subset (Finset.range_mono (by omega : (N - 3) / 2 + 1 ≤ N / 2))]
      · refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hjlt := Finset.mem_range.mp hj
        rw [ite_eq_right (by omega : ¬ N - 2 * (j + 1) = 0),
          show N - 3 - 2 * j + 1 = N - 2 * (j + 1) by omega,
          show N - 3 - 2 * j = N - 2 * (j + 1) - 1 by omega]
      · intro j hj hjnot
        have hjlt := Finset.mem_range.mp hj
        have hjge : (N - 3) / 2 + 1 ≤ j := not_lt.mp (mt Finset.mem_range.mpr hjnot)
        exact ite_eq_left (by omega)
    rw [Finset.sum_range_succ' (n := N / 2), Finset.sum_range_succ' (n := N / 2) (f := fun k ↦
      gl3HeckeSplitting f (p ^ k) (p ^ (N - 2 * k)) * completeSatakePoly (N - 2 * k) u v), hext]
    simp only [Nat.mul_zero, Nat.sub_zero, gl3HeckeSplitting_prime_pow f hp 0 N, true_or,
      ↓reduceIte]
    rw [add_sub_right_comm, ← Finset.sum_sub_distrib]
    congr 1
    · refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [gl3HeckeSplitting_prime_pow f hp (j + 1) (N - 2 * (j + 1))]
      by_cases hz : N - 2 * (j + 1) = 0
      · simp [hz]
      · rw [ite_eq_right hz, ite_eq_right (by omega : ¬ (j + 1 = 0 ∨ N - 2 * (j + 1) = 0)),
          Nat.add_sub_cancel]; ring
    · ring
  · rw [ite_eq_right hN, sub_zero]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hklt := Finset.mem_range.mp hk
    rw [gl3HeckeSplitting_prime_pow f hp k (N - 2 * k),
      ite_eq_left (by omega : k = 0 ∨ N - 2 * k = 0), mul_assoc]

private lemma gl3_gl2_eisenstein_prime_pow_conv_of_ne {f : ℕ → ℂ} (hf : HasGL3CubicRecurrence f)
    {p : ℕ} (hp : p.Prime) {u v : ℂ} (huv : u * v = 1) (hne : u ≠ v) :
    expand 2 two_ne_zero (mk fun k ↦ star (f (p ^ k))) *
      (mk (fun m ↦ f (p ^ m) * completeSatakePoly m u v) -
        X ^ 3 * mk (fun m ↦ f (p ^ m) * completeSatakePoly (m + 1) u v)) =
    mk (fun m ↦ f (p ^ m) * u ^ m) * mk (fun m ↦ f (p ^ m) * v ^ m) := by
  set F_u : PowerSeries ℂ := mk fun m ↦ f (p ^ m) * u ^ m
  set F_v : PowerSeries ℂ := mk fun m ↦ f (p ^ m) * v ^ m
  set P_u : PowerSeries ℂ :=
    1 - C (f p * u) * X + C (star (f p) * u ^ 2) * X ^ 2 - C (u ^ 3) * X ^ 3
  set P_v : PowerSeries ℂ :=
    1 - C (f p * v) * X + C (star (f p) * v ^ 2) * X ^ 2 - C (v ^ 3) * X ^ 3
  set Q₂ : PowerSeries ℂ := 1 - C (star (f p)) * X ^ 2 + C (f p) * X ^ 4 - X ^ 6
  set G₂ : PowerSeries ℂ := expand 2 two_ne_zero (mk fun k ↦ star (f (p ^ k)))
  set A₀ : PowerSeries ℂ := mk fun m ↦ f (p ^ m) * completeSatakePoly m u v
  set A₁ : PowerSeries ℂ := mk fun m ↦ f (p ^ m) * completeSatakePoly (m + 1) u v
  have hPuFu : P_u * F_u = 1 := gl3EulerPoly_powerSeries_mul_eq_one hf hp u
  have hPvFv : P_v * F_v = 1 := gl3EulerPoly_powerSeries_mul_eq_one hf hp v
  have hQ₂G₂ : Q₂ * G₂ = 1 := by
    simpa only [star_star, mul_one, one_pow, one_mul, map_mul, map_sub, map_add, map_one, map_pow,
      expand_C, expand_X, ← pow_mul, Q₂, G₂] using
      congrArg (expand 2 two_ne_zero) (gl3EulerPoly_powerSeries_mul_eq_one hf.star_comp hp 1)
  have hA₀ : C (u - v) * A₀ = C u * F_u - C v * F_v := by
    ext m; rw [coeff_C_mul, map_sub, coeff_C_mul, coeff_C_mul]; simp only [A₀, F_u, F_v, coeff_mk]
    rw [show (u - v) * (f (p ^ m) * completeSatakePoly m u v) =
      f (p ^ m) * ((u - v) * completeSatakePoly m u v) by ring, sub_mul_completeSatakePoly,
      pow_succ', pow_succ']; ring
  have hA₁ : C (u - v) * A₁ = C (u ^ 2) * F_u - C (v ^ 2) * F_v := by
    ext m; rw [coeff_C_mul, map_sub, coeff_C_mul, coeff_C_mul]; simp only [A₁, F_u, F_v, coeff_mk]
    rw [show (u - v) * (f (p ^ m) * completeSatakePoly (m + 1) u v) =
      f (p ^ m) * ((u - v) * completeSatakePoly (m + 1) u v) by ring, sub_mul_completeSatakePoly,
      pow_add u m 2, pow_add v m 2]; ring
  have hcomb : C (u - v) * (A₀ - X ^ 3 * A₁) =
      C u * (1 - C u * X ^ 3) * F_u - C v * (1 - C v * X ^ 3) * F_v := by
    rw [mul_sub, mul_left_comm (C (u - v)) (X ^ 3) A₁, hA₀, hA₁]; simp only [map_pow]; ring
  have hpoly : C u * (1 - C u * X ^ 3) * P_v - C v * (1 - C v * X ^ 3) * P_u = C (u - v) * Q₂ := by
    have hloc := gl3_gl2_eisenstein_local_poly_identity (C (f p)) (C (star (f p))) (C u) (C v) X
      (by rw [← map_mul, huv, map_one])
    rw [show 1 - C (f p) * (C v * X) + C (star (f p)) * (C v * X) ^ 2 - (C v * X) ^ 3 = P_v by
          simp only [P_v, map_mul, map_pow]; ring,
        show 1 - C (f p) * (C u * X) + C (star (f p)) * (C u * X) ^ 2 - (C u * X) ^ 3 = P_u by
          simp only [P_u, map_mul, map_pow]; ring, ← map_sub] at hloc
    exact hloc
  have hfac_ne : C (u - v) * P_u * P_v * Q₂ ≠ 0 := fun h0 ↦ by
    have hc := congrArg constantCoeff h0
    simp only [map_mul, map_zero, constantCoeff_C, P_u, P_v, Q₂, map_sub, map_add, map_one,
      map_pow, constantCoeff_X, mul_zero, zero_pow (by decide : 2 ≠ 0),
      zero_pow (by decide : 3 ≠ 0), zero_pow (by decide : 4 ≠ 0), zero_pow (by decide : 6 ≠ 0),
      sub_zero, add_zero, mul_one] at hc
    exact sub_ne_zero.mpr hne hc
  refine mul_left_cancel₀ hfac_ne ?_
  calc C (u - v) * P_u * P_v * Q₂ * (G₂ * (A₀ - X ^ 3 * A₁))
    _ = P_u * P_v * (Q₂ * G₂) * (C (u - v) * (A₀ - X ^ 3 * A₁)) := by ring
    _ = P_u * P_v * 1 * (C u * (1 - C u * X ^ 3) * F_u - C v * (1 - C v * X ^ 3) * F_v) := by
        rw [hQ₂G₂, hcomb]
    _ = C u * (1 - C u * X ^ 3) * P_v * (P_u * F_u) -
          C v * (1 - C v * X ^ 3) * P_u * (P_v * F_v) := by ring
    _ = C (u - v) * Q₂ := by rw [hPuFu, hPvFv, mul_one, mul_one, hpoly]
    _ = C (u - v) * Q₂ * (P_u * F_u) * (P_v * F_v) := by rw [hPuFu, hPvFv, mul_one, mul_one]
    _ = C (u - v) * P_u * P_v * Q₂ * (F_u * F_v) := by ring

/-- Prime-power $\mathrm{GL}_3 \times \mathrm{GL}_2$ Eisenstein convolution identity: for
`HasGL3CubicRecurrence f`, prime $p$, $N \in \mathbb{N}$, and $u, v \in \mathbb{C}$ with $u v = 1$,
$\sum_{k = 0}^{\lfloor N / 2 \rfloor} \mathrm{gl3HeckeSplitting}\,f\,(p^k)\,(p^{N - 2k})
\sum_{j = 0}^{N - 2k} u^j v^{N - 2k - j} =
\sum_{l = 0}^N f(p^l)\,f(p^{N - l})\,u^l v^{N - l}$. -/
theorem gl3_gl2_eisenstein_prime_pow_conv {f : ℕ → ℂ} (hf : HasGL3CubicRecurrence f)
    {p : ℕ} (hp : p.Prime) (N : ℕ) {u v : ℂ} (huv : u * v = 1) :
    (∑ k ∈ Finset.range (N / 2 + 1), gl3HeckeSplitting f (p ^ k) (p ^ (N - 2 * k)) *
        ∑ j ∈ Finset.range (N - 2 * k + 1), u ^ j * v ^ (N - 2 * k - j)) =
    ∑ l ∈ Finset.range (N + 1), f (p ^ l) * f (p ^ (N - l)) * u ^ l * v ^ (N - l) := by
  have h_of_ne : ∀ {u' v' : ℂ}, u' * v' = 1 → u' ≠ v' →
      (∑ k ∈ Finset.range (N / 2 + 1), gl3HeckeSplitting f (p ^ k) (p ^ (N - 2 * k)) *
          ∑ j ∈ Finset.range (N - 2 * k + 1), u' ^ j * v' ^ (N - 2 * k - j)) =
      ∑ l ∈ Finset.range (N + 1), f (p ^ l) * f (p ^ (N - l)) * u' ^ l * v' ^ (N - l) := by
    intro u' v' huv' hne'
    have hps := congrArg (coeff N) (gl3_gl2_eisenstein_prime_pow_conv_of_ne hf hp huv' hne')
    rw [coeff_gl3HeckeSplitting_gen f hp u' v' N, coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at hps
    simp only [completeSatakePoly_def, coeff_mk] at hps
    exact hps.trans (Finset.sum_congr rfl fun l _ ↦ by ring)
  by_cases hne : u ≠ v
  · exact h_of_ne huv hne
  · push Not at hne; subst hne
    have hu0 : u ≠ 0 := left_ne_zero_of_mul_eq_one huv
    let g₁ : ℝ → ℂ := fun r ↦ ∑ k ∈ Finset.range (N / 2 + 1),
      gl3HeckeSplitting f (p ^ k) (p ^ (N - 2 * k)) *
        ∑ j ∈ Finset.range (N - 2 * k + 1), ((r : ℂ) * u) ^ j * ((r : ℂ)⁻¹ * u) ^ (N - 2 * k - j)
    let g₂ : ℝ → ℂ := fun r ↦ ∑ l ∈ Finset.range (N + 1),
      f (p ^ l) * f (p ^ (N - l)) * ((r : ℂ) * u) ^ l * ((r : ℂ)⁻¹ * u) ^ (N - l)
    have hc1 : ContinuousAt g₁ 1 := by unfold g₁; fun_prop (disch := norm_num)
    have hc2 : ContinuousAt g₂ 1 := by unfold g₂; fun_prop (disch := norm_num)
    have hev : g₁ =ᶠ[𝓝[>] (1 : ℝ)] g₂ := by
      filter_upwards [self_mem_nhdsWithin] with r (hr : (1 : ℝ) < r)
      have hr0 : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith)
      refine h_of_ne (by rw [show ((r : ℂ) * u) * ((r : ℂ)⁻¹ * u) =
        ((r : ℂ) * (r : ℂ)⁻¹) * (u * u) by ring, mul_inv_cancel₀ hr0, huv, mul_one]) fun heq ↦ ?_
      have hsq : (r : ℂ) * (r : ℂ) = 1 := by
        rw [← mul_inv_cancel₀ hr0]; exact congrArg ((r : ℂ) * ·) (mul_right_cancel₀ hu0 heq)
      have hre : r * r = 1 := by exact_mod_cast hsq
      nlinarith
    simpa only [g₁, g₂, Complex.ofReal_one, inv_one, one_mul] using
      tendsto_nhds_unique (hc1.tendsto.mono_left nhdsWithin_le_nhds)
        ((hc2.tendsto.mono_left nhdsWithin_le_nhds).congr' hev.symm)

private lemma natCast_pow_cpow (p m : ℕ) (z : ℂ) : ((p ^ m : ℕ) : ℂ) ^ z = ((p : ℂ) ^ z) ^ m := by
  induction m with
  | zero => simp
  | succ m ih => rw [pow_succ, Nat.cast_mul, Complex.natCast_mul_natCast_cpow, ih, pow_succ]

/-- Global $\mathrm{GL}_3 \times \mathrm{GL}_2$ Eisenstein divisor convolution identity: for
`HasGL3CubicRecurrence f`, integer $M \ge 1$, and shift $\mu \in \mathbb{C}$,
$\sum_{a^2 \mid M} \mathrm{gl3HeckeSplitting}\,f\,a\,(M / a^2)\,(M / a^2)^\mu\,
\sigma_{-2\mu}(M / a^2) = \sum_{d \mid M} f(d)\,f(M / d)\,d^\mu (M / d)^{-\mu}$. -/
theorem gl3_gl2_eisenstein_conv {f : ℕ → ℂ} (hf : HasGL3CubicRecurrence f)
    {M : ℕ} (hM : 1 ≤ M) (μ : ℂ) :
    (∑ a ∈ M.divisors.filter (fun a ↦ a ^ 2 ∣ M),
      gl3HeckeSplitting f a (M / a ^ 2) * ((M / a ^ 2 : ℕ) : ℂ) ^ μ *
        ArithmeticFunction.complexSigma (-2 * μ) (M / a ^ 2)) =
    ∑ d ∈ M.divisors, f d * f (M / d) * (d : ℂ) ^ μ * ((M / d : ℕ) : ℂ) ^ (-μ) := by
  induction M using Nat.recOnPosPrimePosCoprime with
  | zero => omega
  | one =>
    rw [show (1 : ℕ).divisors.filter (fun a ↦ a ^ 2 ∣ 1) = {1} by decide]
    simp [hf.map_one]
  | prime_pow p N hp hN =>
    set u := (p : ℂ) ^ μ; set v := (p : ℂ) ^ (-μ)
    have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
    have huv : u * v = 1 := by rw [← Complex.cpow_add μ (-μ) hp0, add_neg_cancel, Complex.cpow_zero]
    have hv2 : (p : ℂ) ^ (-2 * μ) = v ^ 2 := by
      rw [show -2 * μ = -μ + -μ by ring, Complex.cpow_add (-μ) (-μ) hp0, sq]
    have hfilt : (p ^ N).divisors.filter (fun a ↦ a ^ 2 ∣ p ^ N) =
        (Finset.range (N / 2 + 1)).map ⟨fun k ↦ p ^ k, Nat.pow_right_injective hp.two_le⟩ := by
      ext a; rw [Finset.mem_filter, Nat.divisors_prime_pow hp, Finset.mem_map, Finset.mem_map]
      refine ⟨?_, ?_⟩
      · rintro ⟨⟨k, _, rfl⟩, hdvd⟩
        dsimp only [Function.Embedding.coeFn_mk] at hdvd ⊢
        have h2k : 2 * k ≤ N := (Nat.pow_dvd_pow_iff_le_right hp.one_lt).mp
          (by rw [← pow_mul, mul_comm] at hdvd; exact hdvd)
        exact ⟨k, Finset.mem_range.mpr (by omega), rfl⟩
      · rintro ⟨k, hk, rfl⟩
        have hklt := Finset.mem_range.mp hk
        refine ⟨⟨k, Finset.mem_range.mpr (by omega), rfl⟩, ?_⟩
        dsimp only [Function.Embedding.coeFn_mk]; rw [← pow_mul]; exact Nat.pow_dvd_pow p (by omega)
    rw [hfilt, Finset.sum_map, Nat.sum_divisors_prime_pow hp]
    refine (Finset.sum_congr rfl fun k hk ↦ ?_).trans
      ((gl3_gl2_eisenstein_prime_pow_conv hf hp N huv).trans (Finset.sum_congr rfl fun l hl ↦ ?_))
    · dsimp only [Function.Embedding.coeFn_mk]
      have h2k : 2 * k ≤ N := by have := Finset.mem_range.mp hk; omega
      have hquot : p ^ N / (p ^ k) ^ 2 = p ^ (N - 2 * k) := by
        rw [← pow_mul, mul_comm k 2]
        exact Nat.div_eq_of_eq_mul_left (pow_pos hp.pos (2 * k))
          (by rw [← pow_add, Nat.sub_add_cancel h2k])
      rw [hquot, ArithmeticFunction.complexSigma_apply, Nat.sum_divisors_prime_pow hp,
        natCast_pow_cpow p (N - 2 * k) μ, mul_assoc]
      congr 1
      rw [Finset.mul_sum, ← completeSatakePoly_def, completeSatakePoly_comm, completeSatakePoly_def]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hjle : j ≤ N - 2 * k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      rw [natCast_pow_cpow p j (-2 * μ), hv2, ← pow_mul, mul_comm 2 j, pow_mul,
        ← Nat.sub_add_cancel hjle, pow_add u (N - 2 * k - j) j, Nat.add_sub_cancel,
        show u ^ (N - 2 * k - j) * u ^ j * (v ^ j) ^ 2 =
          u ^ (N - 2 * k - j) * (u * v) ^ j * v ^ j by ring, huv, one_pow, mul_one, mul_comm]
    · have hlle : l ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
      rw [Nat.div_eq_of_eq_mul_left (pow_pos hp.pos l) (by rw [← pow_add, Nat.sub_add_cancel hlle]),
        natCast_pow_cpow p l μ, natCast_pow_cpow p (N - l) (-μ)]
  | coprime M₁ M₂ hM₁ hM₂ hcop ih₁ ih₂ =>
    have hrhs : (∑ d ∈ (M₁ * M₂).divisors,
          f d * f (M₁ * M₂ / d) * (d : ℂ) ^ μ * ((M₁ * M₂ / d : ℕ) : ℂ) ^ (-μ)) =
        (∑ d₁ ∈ M₁.divisors, f d₁ * f (M₁ / d₁) * (d₁ : ℂ) ^ μ * ((M₁ / d₁ : ℕ) : ℂ) ^ (-μ)) *
          ∑ d₂ ∈ M₂.divisors, f d₂ * f (M₂ / d₂) * (d₂ : ℂ) ^ μ * ((M₂ / d₂ : ℕ) : ℂ) ^ (-μ) := by
      rw [sum_divisors_mul_of_coprime hcop, Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun d₁ hd₁ ↦ Finset.sum_congr rfl fun d₂ hd₂ ↦ ?_
      have hv₁ := Nat.dvd_of_mem_divisors hd₁; have hv₂ := Nat.dvd_of_mem_divisors hd₂
      rw [hf.mul_of_coprime (hcop.of_dvd hv₁ hv₂), ← Nat.div_mul_div_comm hv₁ hv₂,
        hf.mul_of_coprime (hcop.of_dvd (Nat.div_dvd_of_dvd hv₁) (Nat.div_dvd_of_dvd hv₂)),
        Nat.cast_mul, Complex.natCast_mul_natCast_cpow, Nat.cast_mul,
        Complex.natCast_mul_natCast_cpow]; ring
    rw [hrhs, ← ih₁ (by omega), ← ih₂ (by omega)]
    simp only [Finset.sum_filter]
    rw [sum_divisors_mul_of_coprime hcop, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun a₁ ha₁ ↦ Finset.sum_congr rfl fun a₂ ha₂ ↦ ?_
    have hd₁ := Nat.dvd_of_mem_divisors ha₁; have hd₂ := Nat.dvd_of_mem_divisors ha₂
    have hsq_iff : (a₁ * a₂) ^ 2 ∣ M₁ * M₂ ↔ a₁ ^ 2 ∣ M₁ ∧ a₂ ^ 2 ∣ M₂ := by
      rw [mul_pow]
      exact ⟨fun h ↦ ⟨((hcop.of_dvd_left hd₁).pow_left 2).dvd_of_dvd_mul_right
        ((dvd_mul_right _ _).trans h), ((hcop.symm.of_dvd_left hd₂).pow_left 2).dvd_of_dvd_mul_left
        ((dvd_mul_left _ _).trans h)⟩, fun ⟨h₁, h₂⟩ ↦ mul_dvd_mul h₁ h₂⟩
    by_cases hsq : a₁ ^ 2 ∣ M₁ ∧ a₂ ^ 2 ∣ M₂
    · obtain ⟨hsq₁, hsq₂⟩ := hsq
      have hqcop := hcop.of_dvd (Nat.div_dvd_of_dvd hsq₁) (Nat.div_dvd_of_dvd hsq₂)
      have hscop : Nat.Coprime (a₁ * (M₁ / a₁ ^ 2)) (a₂ * (M₂ / a₂ ^ 2)) :=
        Nat.coprime_mul_iff_left.mpr
          ⟨Nat.coprime_mul_iff_right.mpr ⟨hcop.of_dvd hd₁ hd₂,
            hcop.of_dvd hd₁ (Nat.div_dvd_of_dvd hsq₂)⟩,
          Nat.coprime_mul_iff_right.mpr ⟨hcop.of_dvd (Nat.div_dvd_of_dvd hsq₁) hd₂, hqcop⟩⟩
      rw [ite_eq_left (hsq_iff.mpr ⟨hsq₁, hsq₂⟩), ite_eq_left hsq₁, ite_eq_left hsq₂, mul_pow,
        ← Nat.div_mul_div_comm hsq₁ hsq₂, gl3HeckeSplitting_mul_of_coprime hf.mul_of_coprime hscop,
        Nat.cast_mul, Complex.natCast_mul_natCast_cpow,
        (ArithmeticFunction.isMultiplicative_complexSigma (-2 * μ)).map_mul_of_coprime hqcop]; ring
    · rw [ite_eq_right (mt hsq_iff.mp hsq)]
      by_cases hsq₁ : a₁ ^ 2 ∣ M₁
      · rw [ite_eq_right (fun h₂ ↦ hsq ⟨hsq₁, h₂⟩), mul_zero]
      · rw [ite_eq_right hsq₁, zero_mul]

private lemma eisenstein_conv_eq {f : ℕ → ℂ} (hf : HasGL3CubicRecurrence f) (μ : ℂ)
    {M : ℕ} (hM0 : M ≠ 0) :
    (∑ a ∈ M.divisors.filter (fun a ↦ a ^ 2 ∣ M),
      gl3HeckeSplitting f a (M / a ^ 2) * ((M / a ^ 2 : ℕ) : ℂ) ^ μ *
        ArithmeticFunction.complexSigma (-2 * μ) (M / a ^ 2)) =
    ((fun d ↦ f d * (d : ℂ) ^ (- -μ)) ⍟ (fun d ↦ f d * (d : ℂ) ^ (-μ))) M := by
  rw [gl3_gl2_eisenstein_conv hf (Nat.one_le_iff_ne_zero.mpr hM0) μ,
    congrFun (LSeries.convolution_def _ _) M,
    Nat.sum_divisorsAntidiagonal
      (f := fun x y ↦ (f x * (x : ℂ) ^ (- -μ)) * (f y * (y : ℂ) ^ (-μ)))]
  exact Finset.sum_congr rfl fun d _ ↦ by rw [neg_neg]; ring

/-- Summability of the $\mathrm{GL}_3 \times \mathrm{GL}_2$ Eisenstein Rankin–Selberg $L$-series at
$w / 2$ whenever `LSeries f` is summable at $w / 2 - \mu$ and $w / 2 + \mu$. -/
theorem LSeriesSummable_gl3_gl2_eisenstein_rankinSelberg {f : ℕ → ℂ}
    (hf : HasGL3CubicRecurrence f) {w μ : ℂ}
    (h₁ : LSeriesSummable f (w / 2 - μ)) (h₂ : LSeriesSummable f (w / 2 + μ)) :
    LSeriesSummable
      (fun M ↦ ∑ a ∈ M.divisors.filter (fun a ↦ a ^ 2 ∣ M),
        gl3HeckeSplitting f a (M / a ^ 2) * ((M / a ^ 2 : ℕ) : ℂ) ^ μ *
          ArithmeticFunction.complexSigma (-2 * μ) (M / a ^ 2)) (w / 2) :=
  (LSeriesSummable_congr (w / 2) (eisenstein_conv_eq hf μ)).mpr
    ((by rwa [TauCeti.LSeries.LSeriesSummable_mul_natCast_cpow_neg_iff_dilate, ← sub_eq_add_neg] :
        LSeriesSummable (fun d ↦ f d * (d : ℂ) ^ (- -μ)) (w / 2)).convolution
      (by rwa [TauCeti.LSeries.LSeriesSummable_mul_natCast_cpow_neg_iff_dilate]))

/-- Exact $\mathrm{GL}_3 \times \mathrm{GL}_2$ Eisenstein Rankin–Selberg $L$-series product
identity: for `HasGL3CubicRecurrence f` and $w, \mu \in \mathbb{C}$ with
`LSeriesSummable f (w / 2 - μ)` and `LSeriesSummable f (w / 2 + μ)`, the Rankin–Selberg Dirichlet
series evaluates to $L(f, w / 2 - \mu)\,L(f, w / 2 + \mu)$. -/
theorem LSeries_gl3_gl2_eisenstein_rankinSelberg {f : ℕ → ℂ}
    (hf : HasGL3CubicRecurrence f) {w μ : ℂ}
    (h₁ : LSeriesSummable f (w / 2 - μ)) (h₂ : LSeriesSummable f (w / 2 + μ)) :
    LSeries
      (fun M ↦ ∑ a ∈ M.divisors.filter (fun a ↦ a ^ 2 ∣ M),
        gl3HeckeSplitting f a (M / a ^ 2) * ((M / a ^ 2 : ℕ) : ℂ) ^ μ *
          ArithmeticFunction.complexSigma (-2 * μ) (M / a ^ 2)) (w / 2) =
    LSeries f (w / 2 - μ) * LSeries f (w / 2 + μ) := by
  have hs₁ : LSeriesSummable (fun d ↦ f d * (d : ℂ) ^ (- -μ)) (w / 2) := by
    rwa [TauCeti.LSeries.LSeriesSummable_mul_natCast_cpow_neg_iff_dilate, ← sub_eq_add_neg]
  have hs₂ : LSeriesSummable (fun d ↦ f d * (d : ℂ) ^ (-μ)) (w / 2) := by
    rwa [TauCeti.LSeries.LSeriesSummable_mul_natCast_cpow_neg_iff_dilate]
  rw [LSeries_congr (eisenstein_conv_eq hf μ) (w / 2), LSeries_convolution' hs₁ hs₂,
    TauCeti.LSeries.LSeries_mul_natCast_cpow_neg, TauCeti.LSeries.LSeries_mul_natCast_cpow_neg,
    ← sub_eq_add_neg]

end EisensteinRankinSelberg

/-! ### 4. Triple-Dirichlet Ramanujan Residue Identity -/

section RamanujanResidue

open scoped ArithmeticFunction.Moebius

private lemma card_divisors_le_of_dvd {m n : ℕ} (hn : 1 ≤ n) (hmn : m ∣ n) :
    (m.divisors.card : ℝ) ≤ n := by
  have hc := Finset.card_le_card (s := m.divisors) (t := Finset.Icc 1 n) fun r hr ↦
    Finset.mem_Icc.mpr ⟨Nat.pos_of_mem_divisors hr,
      Nat.le_of_dvd hn ((Nat.dvd_of_mem_divisors hr).trans hmn)⟩
  rw [Nat.card_Icc, Nat.add_sub_cancel] at hc; exact_mod_cast hc

private lemma LSeriesSummable_of_rpow_bound {g : ℕ → ℂ} {M α : ℝ} {w : ℂ} (hw : 1 + α < w.re)
    (hg : ∀ n : ℕ, 1 ≤ n → ‖g n‖ ≤ M * (n : ℝ) ^ α) : LSeriesSummable g w :=
  LSeriesSummable_of_le_const_mul_rpow hw
    ⟨M, fun n hn ↦ by simpa using hg n (Nat.one_le_iff_ne_zero.mpr hn)⟩

private lemma summable_prod_of_rpow_dom {F : ℕ × ℕ → ℂ} {M α β x y : ℝ} (hM : 0 ≤ M)
    (hx : 1 + α < x) (hy : 1 + β < y) (h0 : ∀ p : ℕ × ℕ, p.1 = 0 ∨ p.2 = 0 → F p = 0)
    (hbnd : ∀ {m n : ℕ}, 1 ≤ m → 1 ≤ n →
      ‖F (m, n)‖ * ((m : ℝ) ^ x * (n : ℝ) ^ y) ≤ M * (m : ℝ) ^ α * (n : ℝ) ^ β) : Summable F := by
  have hdom₁ : Summable (fun m : ℕ ↦ M * (m : ℝ) ^ (α - x)) :=
    (Real.summable_nat_rpow.mpr (by linarith)).mul_left M
  have hdom₂ : Summable (fun n : ℕ ↦ (n : ℝ) ^ (β - y)) := Real.summable_nat_rpow.mpr (by linarith)
  refine (Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun ⟨m, n⟩ ↦ ?_)
    (hdom₁.mul_of_nonneg hdom₂ (fun m ↦ by positivity)
      (fun n ↦ Real.rpow_nonneg (Nat.cast_nonneg n) _))).of_norm
  by_cases hz : m = 0 ∨ n = 0
  · rw [h0 (m, n) hz, norm_zero]; positivity
  · push Not at hz; obtain ⟨hm0, hn0⟩ := hz
    have hm : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr hm0
    have hn : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn0
    have hpos : 0 < (m : ℝ) ^ x * (n : ℝ) ^ y :=
      mul_pos (Real.rpow_pos_of_pos (Nat.cast_pos.mpr hm) _)
        (Real.rpow_pos_of_pos (Nat.cast_pos.mpr hn) _)
    refine le_of_mul_le_mul_right ((hbnd hm hn).trans_eq ?_) hpos
    rw [show M * (m : ℝ) ^ (α - x) * (n : ℝ) ^ (β - y) * ((m : ℝ) ^ x * (n : ℝ) ^ y) =
      M * ((m : ℝ) ^ (α - x) * (m : ℝ) ^ x) * ((n : ℝ) ^ (β - y) * (n : ℝ) ^ y) by ring,
      ← Real.rpow_add (Nat.cast_pos.mpr hm), sub_add_cancel,
      ← Real.rpow_add (Nat.cast_pos.mpr hn), sub_add_cancel]

private lemma norm_gl3HeckeSplitting_le {f : ℕ → ℂ} {C θ : ℝ} (hC : 0 ≤ C) (hθ : 0 ≤ θ)
    (hbnd : ∀ n : ℕ, 1 ≤ n → ‖f n‖ ≤ C * (n : ℝ) ^ θ) {b a₁ : ℕ} (hb : 1 ≤ b) (ha₁ : 1 ≤ a₁) :
    ‖gl3HeckeSplitting f b a₁‖ ≤ C ^ 2 * (b : ℝ) ^ (1 + θ) * (a₁ : ℝ) ^ θ := by
  rw [gl3HeckeSplitting_def]
  have hterm : ∀ r ∈ (Nat.gcd b a₁).divisors,
      ‖(μ r : ℂ) * star (f (b / r)) * f (a₁ / r)‖ ≤ C * (b : ℝ) ^ θ * (C * (a₁ : ℝ) ^ θ) := by
    intro r hr
    have hr_pos : 0 < r := Nat.pos_of_mem_divisors hr
    have hrb : r ∣ b := (Nat.dvd_of_mem_divisors hr).trans (Nat.gcd_dvd_left b a₁)
    have hra₁ : r ∣ a₁ := (Nat.dvd_of_mem_divisors hr).trans (Nat.gcd_dvd_right b a₁)
    have hμ : ‖(μ r : ℂ)‖ ≤ 1 := by
      rw [Complex.norm_intCast]; exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := r)
    have hfb : ‖f (b / r)‖ ≤ C * (b : ℝ) ^ θ :=
      (hbnd _ (Nat.div_pos (Nat.le_of_dvd hb hrb) hr_pos)).trans <| mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast Nat.div_le_self b r) hθ) hC
    have hfa₁ : ‖f (a₁ / r)‖ ≤ C * (a₁ : ℝ) ^ θ :=
      (hbnd _ (Nat.div_pos (Nat.le_of_dvd ha₁ hra₁) hr_pos)).trans <| mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast Nat.div_le_self a₁ r) hθ) hC
    rw [norm_mul, norm_mul, norm_star]
    exact (mul_le_mul (mul_le_mul hμ hfb (norm_nonneg _) zero_le_one) hfa₁ (norm_nonneg _)
      (by positivity)).trans_eq (by ring)
  have hb_add : (b : ℝ) ^ (1 + θ) = (b : ℝ) * (b : ℝ) ^ θ := by
    rw [Real.rpow_add (Nat.cast_pos.mpr hb), Real.rpow_one]
  calc ‖∑ r ∈ (Nat.gcd b a₁).divisors, (μ r : ℂ) * star (f (b / r)) * f (a₁ / r)‖
    _ ≤ ∑ _ ∈ (Nat.gcd b a₁).divisors, C * (b : ℝ) ^ θ * (C * (a₁ : ℝ) ^ θ) :=
        (norm_sum_le _ _).trans (Finset.sum_le_sum hterm)
    _ ≤ (b : ℝ) * (C * (b : ℝ) ^ θ * (C * (a₁ : ℝ) ^ θ)) := by
        rw [Finset.sum_const, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (card_divisors_le_of_dvd hb (Nat.gcd_dvd_left b a₁))
          (by positivity)
    _ = C ^ 2 * (b : ℝ) ^ (1 + θ) * (a₁ : ℝ) ^ θ := by rw [hb_add]; ring

private lemma norm_intRamanujanSum_le {d : ℕ} (hd : 1 ≤ d) (a₁ : ℕ) :
    ‖(ZMod.intRamanujanSum d a₁ : ℂ)‖ ≤ (d : ℝ) ^ 2 := by
  rw [ZMod.intRamanujanSum_def, Int.cast_sum]
  have hgd : Int.gcd (a₁ : ℤ) (d : ℤ) ∣ d := Int.natCast_dvd_natCast.mp (Int.gcd_dvd_right _ _)
  calc ‖∑ k ∈ (Int.gcd (a₁ : ℤ) (d : ℤ)).divisors, (((k : ℤ) * μ (d / k) : ℤ) : ℂ)‖
    _ ≤ ∑ _ ∈ (Int.gcd (a₁ : ℤ) (d : ℤ)).divisors, (d : ℝ) :=
        (norm_sum_le _ _).trans <| Finset.sum_le_sum fun k hk ↦ by
          have hkd : k ≤ d := Nat.le_of_dvd hd ((Nat.dvd_of_mem_divisors hk).trans hgd)
          have hμ : ‖(μ (d / k) : ℂ)‖ ≤ 1 := by
            rw [Complex.norm_intCast]
            exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := d / k)
          rw [Int.cast_mul, Int.cast_natCast, norm_mul, Complex.norm_natCast]
          exact (mul_le_mul (by exact_mod_cast hkd) hμ (norm_nonneg _)
            (Nat.cast_nonneg d)).trans_eq (mul_one _)
    _ ≤ (d : ℝ) * (d : ℝ) := by
        rw [Finset.sum_const, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (card_divisors_le_of_dvd hd hgd) (Nat.cast_nonneg d)
    _ = (d : ℝ) ^ 2 := (sq _).symm

private lemma gl3_ramanujan_rhs_LSeries {f : ℕ → ℂ} (hf : HasGL3CubicRecurrence f)
    {s : ℂ} {C θ : ℝ} (hbnd : ∀ n : ℕ, 1 ≤ n → ‖f n‖ ≤ C * (n : ℝ) ^ θ)
    {x : ℝ} (hx₁ : 4 * s.re - 2 < x) (hx₂ : 2 * s.re + θ < x) :
    LSeriesSummable
        (fun a ↦ (a : ℂ) ^ (2 * s - 1) * LSeries f (2 * s - 1) *
          gl3FiniteEulerFactor f a (2 * (1 - s))) x ∧
      LSeries
        (fun a ↦ (a : ℂ) ^ (2 * s - 1) * LSeries f (2 * s - 1) *
          gl3FiniteEulerFactor f a (2 * (1 - s))) x =
      LSeries f (2 * s - 1) * LSeries f ((x : ℂ) + 1 - 2 * s) /
        riemannZeta ((x : ℂ) + 3 - 4 * s) := by
  let g₁ : ℕ → ℂ := fun r ↦ (μ r : ℂ) * (r : ℂ) ^ (-(3 - 4 * s))
  let g₂ : ℕ → ℂ := fun m ↦ f m * (m : ℂ) ^ (-(1 - 2 * s))
  have hre₁ : 1 < ((x : ℂ) + (3 - 4 * s)).re := by simp; linarith
  have hg₁ : LSeriesSummable g₁ x := by
    rw [TauCeti.LSeries.LSeriesSummable_mul_natCast_cpow_neg_iff_dilate]
    exact ArithmeticFunction.LSeriesSummable_moebius_iff.mpr hre₁
  have hg₂ : LSeriesSummable g₂ x := by
    rw [TauCeti.LSeries.LSeriesSummable_mul_natCast_cpow_neg_iff_dilate]
    exact LSeriesSummable_of_rpow_bound (by simp; linarith) hbnd
  have hpt : ∀ {a : ℕ}, a ≠ 0 →
      (a : ℂ) ^ (2 * s - 1) * LSeries f (2 * s - 1) * gl3FiniteEulerFactor f a (2 * (1 - s)) =
        (LSeries f (2 * s - 1) • (g₁ ⍟ g₂)) a := fun {a} ha0 ↦ by
    rw [Pi.smul_apply, smul_eq_mul, congrFun (LSeries.convolution_def g₁ g₂) a,
      Nat.sum_divisorsAntidiagonal (f := fun r m ↦ g₁ r * g₂ m),
      ← sum_divisors_moebius_mul_div_cpow_eq_gl3FiniteEulerFactor hf.map_one hf.mul_of_coprime
        (Nat.one_le_iff_ne_zero.mpr ha0),
      show (a : ℂ) ^ (2 * s - 1) * LSeries f (2 * s - 1) *
          (∑ r ∈ a.divisors, (μ r : ℂ) * f (a / r) / (r : ℂ) ^ (2 * (1 - s))) =
        LSeries f (2 * s - 1) * ((a : ℂ) ^ (2 * s - 1) *
          ∑ r ∈ a.divisors, (μ r : ℂ) * f (a / r) / (r : ℂ) ^ (2 * (1 - s))) by ring]
    refine congrArg (LSeries f (2 * s - 1) * ·) ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun r hr ↦ ?_
    have hr0 : (r : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_of_mem_divisors hr).ne'
    have hmul : r * (a / r) = a := Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hr)
    conv_lhs => rw [← hmul]
    rw [Nat.cast_mul, Complex.natCast_mul_natCast_cpow, hmul,
      show (r : ℂ) ^ (2 * s - 1) * ((a / r : ℕ) : ℂ) ^ (2 * s - 1) *
          ((μ r : ℂ) * f (a / r) / (r : ℂ) ^ (2 * (1 - s))) =
        (μ r : ℂ) * ((r : ℂ) ^ (2 * s - 1) / (r : ℂ) ^ (2 * (1 - s))) *
          (f (a / r) * ((a / r : ℕ) : ℂ) ^ (2 * s - 1)) by ring,
      ← Complex.cpow_sub _ _ hr0, show 2 * s - 1 - 2 * (1 - s) = -(3 - 4 * s) by ring,
      show (2 * s - 1 : ℂ) = -(1 - 2 * s) by ring]
  refine ⟨(LSeriesSummable_congr x hpt).mpr ((hg₁.convolution hg₂).smul _), ?_⟩
  have hre' : 1 < ((x : ℂ) + 3 - 4 * s).re := by simpa [add_sub_assoc] using hre₁
  have hmoeb : LSeries ↗μ ((x : ℂ) + (3 - 4 * s)) = (riemannZeta ((x : ℂ) + 3 - 4 * s))⁻¹ := by
    rw [← add_sub_assoc]
    exact eq_inv_of_mul_eq_one_right
      (LSeries_one_eq_riemannZeta hre' ▸ LSeries_one_mul_Lseries_moebius hre')
  rw [LSeries_congr hpt x, LSeries_smul, LSeries_convolution' hg₁ hg₂,
    TauCeti.LSeries.LSeries_mul_natCast_cpow_neg, TauCeti.LSeries.LSeries_mul_natCast_cpow_neg,
    hmoeb, ← add_sub_assoc]; ring

private lemma tsum_gl3HeckeSplitting_mul_complexSigma {f : ℕ → ℂ} (hf : HasGL3CubicRecurrence f)
    {s : ℂ} {C θ : ℝ} (hC : 0 ≤ C) (hθ : 0 ≤ θ)
    (hbnd : ∀ n : ℕ, 1 ≤ n → ‖f n‖ ≤ C * (n : ℝ) ^ θ) (hs : 1 + θ < (2 * s - 1).re)
    {x : ℝ} (hx_b : 2 + θ < x) (hx_z : 4 * s.re ≤ x) (hx_f : 2 * s.re + θ < x) :
    (∑' a₁ : ℕ, ∑' b : ℕ, if b = 0 ∨ a₁ = 0 then (0 : ℂ)
      else gl3HeckeSplitting f b a₁ * ArithmeticFunction.complexSigma (4 * s - 2 - (x : ℂ)) a₁ /
        ((b : ℂ) ^ (x : ℂ) * (a₁ : ℂ) ^ (2 * s - 1))) =
      LSeries f (2 * s - 1) * LSeries f ((x : ℂ) + 1 - 2 * s) := by
  let Ψ : ℕ × ℕ → ℂ := fun p ↦ if p.1 = 0 ∨ p.2 = 0 then 0
    else gl3HeckeSplitting f p.1 p.2 * ArithmeticFunction.complexSigma (4 * s - 2 - (x : ℂ)) p.2 /
      ((p.1 : ℂ) ^ (x : ℂ) * (p.2 : ℂ) ^ (2 * s - 1))
  have hp2_sum : Summable (fun k : ℕ ↦ (k : ℝ) ^ (-2 : ℝ)) :=
    Real.summable_nat_rpow.mpr (by norm_num)
  set Z : ℝ := ∑' k : ℕ, (k : ℝ) ^ (-2 : ℝ)
  have hZ_nonneg : 0 ≤ Z := tsum_nonneg fun k ↦ Real.rpow_nonneg (Nat.cast_nonneg k) _
  have hsig_le : ∀ {a₁ : ℕ}, 1 ≤ a₁ →
      ‖ArithmeticFunction.complexSigma (4 * s - 2 - (x : ℂ)) a₁‖ ≤ Z := fun {a₁} _ ↦ by
    rw [ArithmeticFunction.complexSigma_apply]
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun k hk ↦ ?_).trans
      (hp2_sum.sum_le_tsum a₁.divisors fun k _ ↦ Real.rpow_nonneg (Nat.cast_nonneg k) _))
    have hk_pos : 0 < k := Nat.pos_of_mem_divisors hk
    rw [Complex.norm_natCast_cpow_of_pos hk_pos]
    exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hk_pos) (by simp; linarith)
  have hΨ : Summable Ψ :=
    summable_prod_of_rpow_dom (M := C ^ 2 * Z) (α := 1 + θ) (β := θ) (x := x) (y := (2 * s - 1).re)
      (by positivity) (by linarith) hs (fun p hz ↦ by simp [Ψ, hz]) fun {b a₁} hb ha₁ ↦ by
        dsimp only [Ψ]
        rw [ite_eq_right (by omega : ¬ (b = 0 ∨ a₁ = 0)), norm_div, norm_mul, norm_mul,
          Complex.norm_natCast_cpow_of_pos (by omega : 0 < b),
          Complex.norm_natCast_cpow_of_pos (by omega : 0 < a₁), Complex.ofReal_re,
          div_mul_cancel₀ _ (by positivity)]
        refine le_trans (mul_le_mul (norm_gl3HeckeSplitting_le hC hθ hbnd hb ha₁) (hsig_le ha₁)
          (norm_nonneg _) (by positivity)) (le_of_eq ?_)
        ring
  rw [((show Summable (Function.uncurry fun b a₁ ↦ Ψ (b, a₁)) from hΨ).tsum_comm).trans
      hΨ.tsum_prod.symm, ← (hΨ.hasSum.tsum_fiberwise (fun p : ℕ × ℕ ↦ p.1 ^ 2 * p.2)).tsum_eq]
  set ν : ℂ := (x : ℂ) / 2 + 1 - 2 * s
  have hν_sig : -2 * ν = 4 * s - 2 - (x : ℂ) := by dsimp [ν]; ring
  have hf₁ : LSeriesSummable f ((x : ℂ) / 2 - ν) := by
    rw [show (x : ℂ) / 2 - ν = 2 * s - 1 by dsimp [ν]; ring]
    exact LSeriesSummable_of_rpow_bound hs hbnd
  have hf₂ : LSeriesSummable f ((x : ℂ) / 2 + ν) := by
    rw [show (x : ℂ) / 2 + ν = (x : ℂ) + 1 - 2 * s by dsimp [ν]; ring]
    exact LSeriesSummable_of_rpow_bound (by simp; linarith) hbnd
  have hfib : ∀ M : ℕ, (∑' p : (fun p : ℕ × ℕ ↦ p.1 ^ 2 * p.2) ⁻¹' {M}, Ψ p) =
      LSeries.term (fun M ↦ ∑ b ∈ M.divisors.filter (fun b ↦ b ^ 2 ∣ M),
        gl3HeckeSplitting f b (M / b ^ 2) * ((M / b ^ 2 : ℕ) : ℂ) ^ ν *
          ArithmeticFunction.complexSigma (-2 * ν) (M / b ^ 2)) ((x : ℂ) / 2) M := fun M ↦ by
    rcases eq_or_ne M 0 with rfl | hM0
    · rw [LSeries.term_zero]
      have h0 : (fun p : (fun p : ℕ × ℕ ↦ p.1 ^ 2 * p.2) ⁻¹' {0} ↦ Ψ p) = 0 := by
        ext ⟨⟨b, a₁⟩, hp⟩
        have hz : b = 0 ∨ a₁ = 0 := by simpa [sq] using mul_eq_zero.mp (Set.mem_preimage.mp hp)
        simp [Ψ, hz]
      exact h0 ▸ tsum_zero
    · let S : Finset (ℕ × ℕ) :=
        (M.divisors.filter (fun b ↦ b ^ 2 ∣ M)).image (fun b ↦ (b, M / b ^ 2))
      have hset : (fun p : ℕ × ℕ ↦ p.1 ^ 2 * p.2) ⁻¹' {M} = (S : Set (ℕ × ℕ)) := by
        ext ⟨b, a₁⟩
        rw [Set.mem_preimage, Set.mem_singleton_iff, Finset.mem_coe, Finset.mem_image]
        refine ⟨fun h ↦ ?_, fun ⟨b', hb', heq⟩ ↦ ?_⟩
        · have hb0 : b ≠ 0 := fun hb ↦ hM0 (by simpa [hb] using h.symm)
          have hsq : b ^ 2 ∣ M := ⟨a₁, h.symm⟩
          exact ⟨b, Finset.mem_filter.mpr
            ⟨Nat.mem_divisors.mpr ⟨(dvd_pow_self b two_ne_zero).trans hsq, hM0⟩, hsq⟩,
            Prod.ext rfl (Nat.div_eq_of_eq_mul_right (pow_pos (Nat.pos_of_ne_zero hb0) 2) h.symm)⟩
        · obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
          exact Nat.mul_div_cancel' (Finset.mem_filter.mp hb').2
      rw [_root_.tsum_subtype, hset, ← _root_.tsum_subtype, Finset.tsum_subtype' S Ψ,
        Finset.sum_image (fun _ _ _ _ h ↦ (Prod.mk.inj h).1), LSeries.term_of_ne_zero hM0,
        Finset.sum_div]
      refine Finset.sum_congr rfl fun b hb ↦ ?_
      obtain ⟨hb_div, hsq⟩ := Finset.mem_filter.mp hb
      have hb0 : b ≠ 0 := (Nat.pos_of_mem_divisors hb_div).ne'
      have ha₁0 : M / b ^ 2 ≠ 0 := fun h0 ↦
        hM0 (by have hm := Nat.mul_div_cancel' hsq; rw [h0, mul_zero] at hm; exact hm.symm)
      dsimp only [Ψ]
      rw [ite_eq_right (by tauto), ← hν_sig]
      have hM_cpow : (M : ℂ) ^ ((x : ℂ) / 2) =
          (b : ℂ) ^ (x : ℂ) * ((M / b ^ 2 : ℕ) : ℂ) ^ ((x : ℂ) / 2) := by
        conv_lhs => rw [← Nat.mul_div_cancel' hsq]
        rw [Nat.cast_mul, Complex.natCast_mul_natCast_cpow, natCast_pow_cpow b 2, sq,
          ← Complex.cpow_add _ _ (Nat.cast_ne_zero.mpr hb0), add_halves]
      have ha₁_inv : (((M / b ^ 2 : ℕ) : ℂ) ^ (2 * s - 1))⁻¹ =
          ((M / b ^ 2 : ℕ) : ℂ) ^ ν / ((M / b ^ 2 : ℕ) : ℂ) ^ ((x : ℂ) / 2) := by
        rw [← Complex.cpow_sub _ _ (Nat.cast_ne_zero.mpr ha₁0),
          show ν - (x : ℂ) / 2 = -(2 * s - 1) by dsimp [ν]; ring, Complex.cpow_neg]
      rw [hM_cpow, show gl3HeckeSplitting f b (M / b ^ 2) *
          ArithmeticFunction.complexSigma (-2 * ν) (M / b ^ 2) /
          ((b : ℂ) ^ (x : ℂ) * ((M / b ^ 2 : ℕ) : ℂ) ^ (2 * s - 1)) =
        gl3HeckeSplitting f b (M / b ^ 2) * ArithmeticFunction.complexSigma (-2 * ν) (M / b ^ 2) *
          (((M / b ^ 2 : ℕ) : ℂ) ^ (2 * s - 1))⁻¹ / (b : ℂ) ^ (x : ℂ) by ring, ha₁_inv]
      ring
  simp_rw [hfib]
  have hrs := LSeries_gl3_gl2_eisenstein_rankinSelberg hf hf₁ hf₂
  rwa [show (x : ℂ) / 2 - ν = 2 * s - 1 by dsimp [ν]; ring,
    show (x : ℂ) / 2 + ν = (x : ℂ) + 1 - 2 * s by dsimp [ν]; ring] at hrs

private lemma gl3_ramanujan_lhs_LSeries {f : ℕ → ℂ} (hf : HasGL3CubicRecurrence f)
    {s : ℂ} {C θ : ℝ} (hC : 0 ≤ C) (hθ : 0 ≤ θ)
    (hbnd : ∀ n : ℕ, 1 ≤ n → ‖f n‖ ≤ C * (n : ℝ) ^ θ) (hs : 1 + θ < (2 * s - 1).re)
    {x : ℝ} (hx_dom : 3 + θ + max 0 (4 * s.re - 1) < x)
    (hx_z : 4 * s.re ≤ x) (hx_f : 2 * s.re + θ < x) :
    LSeriesSummable
        (fun a ↦ ∑ d ∈ a.divisors, (d : ℂ) ^ (4 * s - 3) *
          LSeries (fun a₁ ↦ gl3HeckeSplitting f (a / d) a₁ *
            (ZMod.intRamanujanSum d a₁ : ℂ)) (2 * s - 1)) x ∧
      LSeries
        (fun a ↦ ∑ d ∈ a.divisors, (d : ℂ) ^ (4 * s - 3) *
          LSeries (fun a₁ ↦ gl3HeckeSplitting f (a / d) a₁ *
            (ZMod.intRamanujanSum d a₁ : ℂ)) (2 * s - 1)) x =
      LSeries f (2 * s - 1) * LSeries f ((x : ℂ) + 1 - 2 * s) /
        riemannZeta ((x : ℂ) + 3 - 4 * s) := by
  set K : ℝ := max 0 (4 * s.re - 1)
  have hK0 : 0 ≤ K := le_max_left _ _; have hKs : 4 * s.re - 1 ≤ K := le_max_right _ _
  let g_d (a₁ : ℕ) : ℕ → ℂ := fun d ↦ (ZMod.intRamanujanSum d a₁ : ℂ) * (d : ℂ) ^ (-(3 - 4 * s))
  let g_b (a₁ : ℕ) : ℕ → ℂ := fun b ↦ gl3HeckeSplitting f b a₁
  let Φ : ℕ → ℕ → ℂ := fun a a₁ ↦
    if a₁ = 0 then 0 else LSeries.term (g_d a₁ ⍟ g_b a₁) x a / (a₁ : ℂ) ^ (2 * s - 1)
  have hconv_le : ∀ {a a₁ : ℕ}, 1 ≤ a → 1 ≤ a₁ →
      ‖(g_d a₁ ⍟ g_b a₁) a‖ ≤ C ^ 2 * (a : ℝ) ^ (2 + θ + K) * (a₁ : ℝ) ^ θ := fun {a a₁} ha ha₁ ↦ by
    rw [congrFun (LSeries.convolution_def (g_d a₁) (g_b a₁)) a,
      Nat.sum_divisorsAntidiagonal (f := fun (d b : ℕ) ↦ (g_d a₁ d * g_b a₁ b : ℂ))]
    have ha_add : (a : ℝ) ^ (2 + θ + K) = (a : ℝ) * (a : ℝ) ^ K * (a : ℝ) ^ (1 + θ) := by
      have hap : 0 < (a : ℝ) := Nat.cast_pos.mpr ha
      rw [show 2 + θ + K = (1 + K) + (1 + θ) by ring, Real.rpow_add hap, Real.rpow_add hap,
        Real.rpow_one]
    calc ‖∑ d ∈ a.divisors, g_d a₁ d * g_b a₁ (a / d)‖
      _ ≤ ∑ _ ∈ a.divisors, (a : ℝ) ^ K * (C ^ 2 * (a : ℝ) ^ (1 + θ) * (a₁ : ℝ) ^ θ) :=
          (norm_sum_le _ _).trans <| Finset.sum_le_sum fun d hd ↦ by
            have hd_pos : 0 < d := Nat.pos_of_mem_divisors hd
            have hda : d ∣ a := Nat.dvd_of_mem_divisors hd
            have hgd : ‖g_d a₁ d‖ ≤ (a : ℝ) ^ K := by
              dsimp only [g_d]
              rw [norm_mul, Complex.norm_natCast_cpow_of_pos hd_pos,
                show (-(3 - 4 * s)).re = 4 * s.re - 3 by simp]
              calc ‖(ZMod.intRamanujanSum d a₁ : ℂ)‖ * (d : ℝ) ^ (4 * s.re - 3)
                _ ≤ (d : ℝ) ^ (2 : ℝ) * (d : ℝ) ^ (4 * s.re - 3) := by
                    rw [Real.rpow_two]
                    exact mul_le_mul_of_nonneg_right (norm_intRamanujanSum_le hd_pos a₁)
                      (Real.rpow_nonneg (Nat.cast_nonneg d) _)
                _ = (d : ℝ) ^ (4 * s.re - 1) := by
                    rw [← Real.rpow_add (Nat.cast_pos.mpr hd_pos)]; congr 1; ring
                _ ≤ (a : ℝ) ^ K :=
                    (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hd_pos) hKs).trans
                      (Real.rpow_le_rpow (Nat.cast_nonneg d)
                        (by exact_mod_cast Nat.le_of_dvd ha hda) hK0)
            have hgb : ‖g_b a₁ (a / d)‖ ≤ C ^ 2 * (a : ℝ) ^ (1 + θ) * (a₁ : ℝ) ^ θ :=
              (norm_gl3HeckeSplitting_le hC hθ hbnd (Nat.div_pos (Nat.le_of_dvd ha hda) hd_pos)
                ha₁).trans <| mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
                  (Real.rpow_le_rpow (Nat.cast_nonneg _)
                    (by exact_mod_cast Nat.div_le_self a d) (by linarith)) (sq_nonneg C))
                  (Real.rpow_nonneg (Nat.cast_nonneg a₁) _)
            rw [norm_mul]
            exact mul_le_mul hgd hgb (norm_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg a) _)
      _ ≤ (a : ℝ) * ((a : ℝ) ^ K * (C ^ 2 * (a : ℝ) ^ (1 + θ) * (a₁ : ℝ) ^ θ)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_right (card_divisors_le_of_dvd ha dvd_rfl) (by positivity)
      _ = C ^ 2 * (a : ℝ) ^ (2 + θ + K) * (a₁ : ℝ) ^ θ := by rw [ha_add]; ring
  have hΦ : Summable (Function.uncurry Φ) :=
    summable_prod_of_rpow_dom (M := C ^ 2) (α := 2 + θ + K) (β := θ) (x := x) (y := (2 * s - 1).re)
      (sq_nonneg C) (by linarith) hs
      (fun ⟨a, a₁⟩ hz ↦ by rcases hz with rfl | rfl <;> simp [Φ]) fun {a a₁} ha ha₁ ↦ by
        dsimp only [Function.uncurry_apply_pair, Φ]
        rw [ite_eq_right (by omega : ¬ a₁ = 0), LSeries.term_of_ne_zero (by omega : a ≠ 0),
          div_div, norm_div, norm_mul, Complex.norm_natCast_cpow_of_pos (by omega : 0 < a),
          Complex.norm_natCast_cpow_of_pos (by omega : 0 < a₁), Complex.ofReal_re,
          div_mul_cancel₀ _ (by positivity)]
        exact hconv_le ha ha₁
  let A : ℕ → ℂ := fun a ↦ ∑ d ∈ a.divisors, (d : ℂ) ^ (4 * s - 3) *
    LSeries (fun a₁ ↦ gl3HeckeSplitting f (a / d) a₁ * (ZMod.intRamanujanSum d a₁ : ℂ)) (2 * s - 1)
  have hrow : ∀ a : ℕ, (∑' a₁ : ℕ, Φ a a₁) = LSeries.term A x a := fun a ↦ by
    rcases eq_or_ne a 0 with rfl | ha0
    · simp [Φ]
    have ha : 1 ≤ a := Nat.one_le_iff_ne_zero.mpr ha0
    have hinner : ∀ d ∈ a.divisors, LSeriesSummable
        (fun a₁ ↦ gl3HeckeSplitting f (a / d) a₁ *
          (ZMod.intRamanujanSum d a₁ : ℂ)) (2 * s - 1) := fun d hd ↦ by
      have hd_pos : 0 < d := Nat.pos_of_mem_divisors hd
      refine LSeriesSummable_of_rpow_bound
        (M := C ^ 2 * ((a / d : ℕ) : ℝ) ^ (1 + θ) * (d : ℝ) ^ 2) hs fun a₁ ha₁ ↦ ?_
      rw [norm_mul]
      exact (mul_le_mul (norm_gl3HeckeSplitting_le hC hθ hbnd
        (Nat.div_pos (Nat.le_of_dvd ha (Nat.dvd_of_mem_divisors hd)) hd_pos) ha₁)
        (norm_intRamanujanSum_le hd_pos a₁) (norm_nonneg _) (by positivity)).trans_eq (by ring)
    have hΦ_eq : ∀ a₁ : ℕ, Φ a a₁ =
        (∑ d ∈ a.divisors, (d : ℂ) ^ (4 * s - 3) *
          LSeries.term (fun a₁ ↦ gl3HeckeSplitting f (a / d) a₁ *
            (ZMod.intRamanujanSum d a₁ : ℂ)) (2 * s - 1) a₁) / (a : ℂ) ^ (x : ℂ) := fun a₁ ↦ by
      rcases eq_or_ne a₁ 0 with rfl | ha₁0
      · simp [Φ]
      simp only [Φ, ha₁0, ↓reduceIte, LSeries.term_of_ne_zero ha0, LSeries.term_of_ne_zero ha₁0,
        congrFun (LSeries.convolution_def (g_d a₁) (g_b a₁)) a,
        Nat.sum_divisorsAntidiagonal (f := fun (d b : ℕ) ↦ (g_d a₁ d * g_b a₁ b : ℂ))]
      rw [div_right_comm, Finset.sum_div]
      exact congrArg (· / (a : ℂ) ^ (x : ℂ)) (Finset.sum_congr rfl fun d _ ↦ by
        dsimp only [g_d, g_b]; rw [show -(3 - 4 * s) = 4 * s - 3 by ring]; ring)
    simp_rw [hΦ_eq]
    rw [tsum_div_const,
      Summable.tsum_finsetSum fun d hd ↦ (hinner d hd).mul_left ((d : ℂ) ^ (4 * s - 3)),
      LSeries.term_of_ne_zero ha0]
    exact congrArg (· / (a : ℂ) ^ (x : ℂ)) (Finset.sum_congr rfl fun d _ ↦ tsum_mul_left)
  refine ⟨Summable.congr hΦ.prod hrow, ?_⟩
  rw [LSeries, ← tsum_congr hrow, ← hΦ.tsum_comm]
  have hcol : ∀ a₁ : ℕ, (∑' a : ℕ, Φ a a₁) = (riemannZeta ((x : ℂ) + 3 - 4 * s))⁻¹ *
      ∑' b : ℕ, if b = 0 ∨ a₁ = 0 then (0 : ℂ)
        else gl3HeckeSplitting f b a₁ * ArithmeticFunction.complexSigma (4 * s - 2 - (x : ℂ)) a₁ /
          ((b : ℂ) ^ (x : ℂ) * (a₁ : ℂ) ^ (2 * s - 1)) := fun a₁ ↦ by
    rcases eq_or_ne a₁ 0 with rfl | ha₁0
    · simp [Φ]
    have ha₁ : 1 ≤ a₁ := Nat.one_le_iff_ne_zero.mpr ha₁0
    have hre_z : 1 < ((x : ℂ) + (3 - 4 * s)).re := by simp; linarith
    have hgd_sum : LSeriesSummable (g_d a₁) x := by
      rw [TauCeti.LSeries.LSeriesSummable_mul_natCast_cpow_neg_iff_dilate]
      exact ZMod.LSeriesSummable_intRamanujanSum_left (Nat.cast_ne_zero.mpr ha₁0) hre_z
    have hgb_sum : LSeriesSummable (g_b a₁) x :=
      LSeriesSummable_of_rpow_bound (M := C ^ 2 * (a₁ : ℝ) ^ θ) (α := 1 + θ)
        (by simp; linarith [hK0]) fun b hb ↦
          (norm_gl3HeckeSplitting_le hC hθ hbnd hb ha₁).trans_eq (by ring)
    have hΦ_a₁ : ∀ a : ℕ, Φ a a₁ = LSeries.term (g_d a₁ ⍟ g_b a₁) x a / (a₁ : ℂ) ^ (2 * s - 1) :=
      fun _ ↦ ite_eq_right ha₁0
    simp_rw [hΦ_a₁]; rw [tsum_div_const]
    change LSeries (g_d a₁ ⍟ g_b a₁) x / (a₁ : ℂ) ^ (2 * s - 1) = _
    rw [LSeries_convolution' hgd_sum hgb_sum,
      show LSeries (g_d a₁) x =
        LSeries (fun d ↦ (ZMod.intRamanujanSum d a₁ : ℂ)) ((x : ℂ) + (3 - 4 * s)) from
          TauCeti.LSeries.LSeries_mul_natCast_cpow_neg _ _ _,
      ZMod.LSeries_intRamanujanSum_natCast_left ha₁ hre_z,
      show 1 - ((x : ℂ) + (3 - 4 * s)) = 4 * s - 2 - (x : ℂ) by ring,
      show (x : ℂ) + (3 - 4 * s) = (x : ℂ) + 3 - 4 * s by ring]
    have hgb_tsum : LSeries (g_b a₁) x *
          ArithmeticFunction.complexSigma (4 * s - 2 - (x : ℂ)) a₁ / (a₁ : ℂ) ^ (2 * s - 1) =
        ∑' b : ℕ, if b = 0 ∨ a₁ = 0 then (0 : ℂ)
          else gl3HeckeSplitting f b a₁ *
            ArithmeticFunction.complexSigma (4 * s - 2 - (x : ℂ)) a₁ /
              ((b : ℂ) ^ (x : ℂ) * (a₁ : ℂ) ^ (2 * s - 1)) := by
      rw [LSeries, ← tsum_mul_right, ← tsum_div_const]
      refine tsum_congr fun b ↦ ?_
      rcases eq_or_ne b 0 with rfl | hb0
      · simp
      · simp only [hb0, ha₁0, or_self, ↓reduceIte, LSeries.term_of_ne_zero hb0, g_b]; ring
    rw [← hgb_tsum]; ring
  simp_rw [hcol]
  rw [tsum_mul_left,
    tsum_gl3HeckeSplitting_mul_complexSigma hf hC hθ hbnd hs (by linarith [hK0]) hx_z hx_f,
    div_eq_inv_mul]

/-- Triple-Dirichlet Ramanujan residue identity (the arithmetic core of the $\mathrm{GL}_3$
shifted-convolution main-term agreement): for `HasGL3CubicRecurrence f`, polynomial growth
$\lVert f(n) \rVert \le C n^\theta$ ($n \ge 1$) with $1 + \max(0, \theta) < \mathrm{Re}(2s - 1)$,
and any integer $a \ge 1$,
$\sum_{d \mid a} d^{4s - 3} L\bigl(a_1 \mapsto \mathrm{gl3HeckeSplitting}\,f\,(a / d)\,a_1
\cdot c_d(a_1), 2s - 1\bigr) = a^{2s - 1}\,L(f, 2s - 1)\,
\mathrm{gl3FiniteEulerFactor}\,f\,a\,(2(1 - s))$. -/
theorem gl3_ramanujan_residue_identity {f : ℕ → ℂ} (hf : HasGL3CubicRecurrence f) {s : ℂ}
    (hs : ∃ C θ : ℝ, 0 ≤ C ∧ (∀ n : ℕ, 1 ≤ n → ‖f n‖ ≤ C * (n : ℝ) ^ θ) ∧
      1 + max 0 θ < (2 * s - 1).re)
    {a : ℕ} (ha : 1 ≤ a) :
    (∑ d ∈ a.divisors, (d : ℂ) ^ (4 * s - 3) *
      LSeries (fun a₁ ↦ gl3HeckeSplitting f (a / d) a₁ *
        (ZMod.intRamanujanSum d a₁ : ℂ)) (2 * s - 1)) =
    (a : ℂ) ^ (2 * s - 1) * LSeries f (2 * s - 1) * gl3FiniteEulerFactor f a (2 * (1 - s)) := by
  obtain ⟨C, θ, hC, hbnd₀, hs_re⟩ := hs
  set θ0 : ℝ := max 0 θ
  have hθ0 : 0 ≤ θ0 := le_max_left 0 θ
  have hbnd : ∀ n : ℕ, 1 ≤ n → ‖f n‖ ≤ C * (n : ℝ) ^ θ0 := fun n hn ↦
    (hbnd₀ n hn).trans <| mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn) (le_max_right 0 θ)) hC
  let A : ℕ → ℂ := fun m ↦ ∑ d ∈ m.divisors, (d : ℂ) ^ (4 * s - 3) *
    LSeries (fun a₁ ↦ gl3HeckeSplitting f (m / d) a₁ * (ZMod.intRamanujanSum d a₁ : ℂ)) (2 * s - 1)
  let B : ℕ → ℂ := fun m ↦
    (m : ℂ) ^ (2 * s - 1) * LSeries f (2 * s - 1) * gl3FiniteEulerFactor f m (2 * (1 - s))
  set X₀ : ℝ := max (3 + θ0 + max 0 (4 * s.re - 1)) (max (4 * s.re) (2 * s.re + θ0)) + 1
  have hX_dom : ∀ {x : ℝ}, X₀ ≤ x → 3 + θ0 + max 0 (4 * s.re - 1) < x := fun hx ↦
    lt_of_le_of_lt (le_max_left _ _) (by linarith)
  have hX_z : ∀ {x : ℝ}, X₀ ≤ x → 4 * s.re ≤ x := fun hx ↦
    ((le_max_left _ _).trans (le_max_right _ _)).trans (by linarith)
  have hX_f : ∀ {x : ℝ}, X₀ ≤ x → 2 * s.re + θ0 < x := fun hx ↦
    lt_of_le_of_lt ((le_max_right _ _).trans (le_max_right _ _)) (by linarith)
  have hA₀ : LSeriesSummable A X₀ :=
    (gl3_ramanujan_lhs_LSeries hf hC hθ0 hbnd hs_re (hX_dom le_rfl) (hX_z le_rfl) (hX_f le_rfl)).1
  have hB₀ : LSeriesSummable B X₀ :=
    (gl3_ramanujan_rhs_LSeries hf hbnd (by have := hX_z le_rfl; linarith) (hX_f le_rfl)).1
  have hev : (fun x : ℝ ↦ LSeries A x) =ᶠ[atTop] fun x : ℝ ↦ LSeries B x := by
    filter_upwards [Filter.eventually_ge_atTop X₀] with x hx
    exact ((gl3_ramanujan_lhs_LSeries hf hC hθ0 hbnd hs_re
      (hX_dom hx) (hX_z hx) (hX_f hx)).2).trans
      ((gl3_ramanujan_rhs_LSeries hf hbnd (by have := hX_z hx; linarith) (hX_f hx)).2).symm
  exact LSeries.eq_of_LSeries_eventually_eq (hA₀.abscissaOfAbsConv_le.trans_lt (by simp))
    (hB₀.abscissaOfAbsConv_le.trans_lt (by simp)) hev (by omega)

end RamanujanResidue

end AutomorphicForm
