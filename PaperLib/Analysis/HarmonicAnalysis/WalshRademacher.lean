module

public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.MeasureTheory.Function.AEEqOfIntegral
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Rademacher and Walsh Systems in $L^2(0, 1)$

The *Rademacher functions* (Hans Rademacher, *Einige Sätze über Reihen von allgemeinen
Orthogonalfunktionen*, Math. Ann. **87** (1922), 112–138) on $(0, 1)$ are defined by
$$r_i(t) = (-1)^{\lfloor 2^i t \rfloor} \qquad (i \in \mathbb{N}),$$
so $r_0 \equiv 1$ on $(0, 1)$ and $r_i$ alternates sign on the $2^i$ dyadic subintervals of length
$2^{-i}$. Taking finite products over the binary digits of $n = \sum_{i=0}^\ell \alpha_i 2^i$
($\alpha_i \in \{0, 1\}$) yields the *Walsh system* (J. L. Walsh, *A closed set of normal
orthogonal functions*, Amer. J. Math. **45** (1923), 5–24; Haïm Brezis, *Functional Analysis,
Sobolev Spaces and Partial Differential Equations*, Springer, 2011, Chapter 5):
$$w_n(t) = \prod_{i=0}^{\lfloor \log_2 n \rfloor} r_{i+1}(t)^{\alpha_i}.$$

This module develops the dyadic harmonic analysis of the Rademacher and Walsh systems in
$L^2(0, 1)$ equipped with Lebesgue measure restricted to $(0, 1)$:
1. **Discrete Walsh–Hadamard orthogonality** (`MeasureTheory.walshSign`,
   `MeasureTheory.sum_walshSign_mul`, `MeasureTheory.sum_walshSign_mul_left`): on each dyadic
   interval $I_{m,k} = [k 2^{-m}, (k+1) 2^{-m})$, the first $2^m$ Walsh functions are constant and
   form the rows of the symmetric $2^m \times 2^m$ Walsh–Hadamard matrix.
2. **Orthonormality of Walsh and Rademacher systems** (`MeasureTheory.inner_walshL2`,
   `MeasureTheory.orthonormal_walshL2`, `MeasureTheory.orthonormal_rademacherL2`): integrating the
   piecewise-constant products over the $2^m$ dyadic intervals proves that `(walshL2 n)` is
   orthonormal in $L^2(0, 1)$ and contains `rademacherL2` via `rademacherL2 0 = walshL2 0` and
   `rademacherL2 (k + 1) = walshL2 (2 ^ k)`.
3. **Incompleteness of the Rademacher system**
   (`MeasureTheory.walshL2_three_mem_orthogonal_rademacherL2`,
   `MeasureTheory.not_exists_hilbertBasis_rademacherL2`): the nonzero function
   $w_3 = r_1 r_2 \in L^2(0, 1)$ is orthogonal to every $r_i$, so the Rademacher sequence does not
   form a Hilbert basis of $L^2(0, 1)$.
4. **Completeness of the Walsh Hilbert basis**
   (`MeasureTheory.orthogonal_span_range_walshL2_eq_bot`, `MeasureTheory.walshHilbertBasis`):
   discrete Walsh inversion expresses every dyadic indicator $\mathbf{1}_{I_{m,k}}$ as a linear
   combination of $w_0, \dots, w_{2^m - 1}$; monotone convergence extends orthogonality to all rays
   $(-\infty, a)$, and the $\pi$-$\lambda$ theorem forces any vector orthogonal to all Walsh
   functions to vanish almost everywhere.

## Main declarations

* `MeasureTheory.unitIntervalVolume`: Lebesgue measure restricted to `Set.Ioo (0 : ℝ) 1`.
* `MeasureTheory.rademacherFun`, `MeasureTheory.walshFun`: pointwise Rademacher and Walsh
  functions on `ℝ`.
* `MeasureTheory.rademacherL2`, `MeasureTheory.walshL2`: the Rademacher and Walsh sequences in
  `Lp ℝ 2 unitIntervalVolume`.
* `MeasureTheory.radToWalshIdx`, `MeasureTheory.rademacherL2_eq_walshL2_comp`: canonical embedding
  of Rademacher indices into Walsh indices ($0 \mapsto 0$, $k + 1 \mapsto 2^k$).
* `MeasureTheory.inner_walshL2`, `MeasureTheory.orthonormal_walshL2`,
  `MeasureTheory.orthonormal_rademacherL2`: orthonormality in $L^2(0, 1)$.
* `MeasureTheory.walshL2_three_mem_orthogonal_rademacherL2`,
  `MeasureTheory.not_exists_hilbertBasis_rademacherL2`: explicit orthogonal witness $w_3 = r_1 r_2$
  proving incompleteness of the Rademacher system.
* `MeasureTheory.orthogonal_span_range_walshL2_eq_bot`, `MeasureTheory.walshHilbertBasis`,
  `MeasureTheory.rademacher_incomplete_extends_to_walsh_hilbertBasis`: completeness of the Walsh
  Hilbert basis and the combined Rademacher–Walsh theorem.
-/

public section

open Filter Set Topology
open scoped InnerProductSpace

namespace MeasureTheory

section Definitions

/-- Lebesgue measure restricted to the open unit interval `(0, 1)`. -/
noncomputable def unitIntervalVolume : Measure ℝ :=
  volume.restrict (Set.Ioo (0 : ℝ) 1)

/-- Unfolding lemma for `unitIntervalVolume`. -/
theorem unitIntervalVolume_def :
    unitIntervalVolume = volume.restrict (Set.Ioo (0 : ℝ) 1) := by
  rw [unitIntervalVolume]

/-- `unitIntervalVolume` is a probability measure on `ℝ`. -/
instance isProbabilityMeasure_unitIntervalVolume : IsProbabilityMeasure unitIntervalVolume := by
  constructor
  rw [unitIntervalVolume_def, Measure.restrict_apply_univ, Real.volume_Ioo]
  norm_num

/-- `unitIntervalVolume` is a finite measure on `ℝ`. -/
theorem isFiniteMeasure_unitIntervalVolume : IsFiniteMeasure unitIntervalVolume :=
  inferInstance

/-- The `i`-th Rademacher function `r_i(t) = (-1)^⌊2^i t⌋`. -/
noncomputable def rademacherFun (i : ℕ) (t : ℝ) : ℝ :=
  (-1 : ℝ) ^ ⌊(2 : ℝ) ^ i * t⌋

/-- Unfolding lemma for `rademacherFun`. -/
theorem rademacherFun_def (i : ℕ) (t : ℝ) :
    rademacherFun i t = (-1 : ℝ) ^ ⌊(2 : ℝ) ^ i * t⌋ := by
  rw [rademacherFun]

/-- The `n`-th Walsh function `w_n(t) = ∏_{i=0}^{⌊log₂ n⌋} r_{i+1}(t)^{(n / 2^i) % 2}`. -/
noncomputable def walshFun (n : ℕ) (t : ℝ) : ℝ :=
  ∏ i ∈ Finset.range (Nat.log 2 n + 1), rademacherFun (i + 1) t ^ ((n / 2 ^ i) % 2)

/-- Unfolding lemma for `walshFun`. -/
theorem walshFun_def (n : ℕ) (t : ℝ) :
    walshFun n t =
      ∏ i ∈ Finset.range (Nat.log 2 n + 1), rademacherFun (i + 1) t ^ ((n / 2 ^ i) % 2) := by
  rw [walshFun]

/-- The `0`-th Walsh function is identically `1`. -/
@[simp, grind =]
theorem walshFun_zero (t : ℝ) : walshFun 0 t = 1 := by
  simp [walshFun_def]

/-- Every Rademacher function has pointwise absolute value `1`. -/
@[simp, grind =]
theorem abs_rademacherFun (i : ℕ) (t : ℝ) : |rademacherFun i t| = 1 := by
  simp [rademacherFun_def]

/-- Every Rademacher function squares to `1`. -/
@[simp, grind =]
theorem rademacherFun_sq (i : ℕ) (t : ℝ) : rademacherFun i t ^ 2 = 1 := by
  rw [← sq_abs, abs_rademacherFun, one_pow]

/-- Every Walsh function has pointwise absolute value `1`. -/
@[simp, grind =]
theorem abs_walshFun (n : ℕ) (t : ℝ) : |walshFun n t| = 1 := by
  rw [walshFun_def, Finset.abs_prod]
  refine Finset.prod_eq_one fun i _ ↦ ?_
  rw [abs_pow, abs_rademacherFun, one_pow]

/-- Every Walsh function squares to `1`. -/
@[simp, grind =]
theorem walshFun_sq (n : ℕ) (t : ℝ) : walshFun n t ^ 2 = 1 := by
  rw [← sq_abs, abs_walshFun, one_pow]

/-- On `(0, 1)`, the `0`-th Rademacher function is identically `1`. -/
theorem rademacherFun_zero_of_mem_Ioo {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    rademacherFun 0 t = 1 := by
  have hfl : ⌊t⌋ = 0 := Int.floor_eq_iff.mpr ⟨by simpa using ht.1.le, by simpa using ht.2⟩
  simp [rademacherFun_def, hfl]

/-- Every Rademacher function is measurable. -/
theorem measurable_rademacherFun (i : ℕ) : Measurable (rademacherFun i) := by
  have hfl : Measurable (Int.floor : ℝ → ℤ) := by
    refine measurable_to_countable' fun k ↦ ?_
    have hpre : (Int.floor : ℝ → ℤ) ⁻¹' {k} = Set.Ico (k : ℝ) ((k : ℝ) + 1) := by
      ext x
      simp
    rw [hpre]
    exact measurableSet_Ico
  unfold rademacherFun
  exact (measurable_of_countable fun k : ℤ ↦ (-1 : ℝ) ^ k).comp
    (hfl.comp (measurable_const.mul measurable_id))

/-- Every Rademacher function belongs to `L²(0, 1)`. -/
theorem memLp_rademacherFun (i : ℕ) : MemLp (rademacherFun i) 2 unitIntervalVolume := by
  refine MemLp.of_bound (measurable_rademacherFun i).aestronglyMeasurable 1 ?_
  filter_upwards with t
  rw [Real.norm_eq_abs, abs_rademacherFun]

/-- Every Walsh function is measurable. -/
theorem measurable_walshFun (n : ℕ) : Measurable (walshFun n) := by
  unfold walshFun
  refine Finset.measurable_prod _ fun i _ ↦ ?_
  exact (measurable_rademacherFun (i + 1)).pow_const _

/-- Every Walsh function belongs to `L²(0, 1)`. -/
theorem memLp_walshFun (n : ℕ) : MemLp (walshFun n) 2 unitIntervalVolume := by
  refine MemLp.of_bound (measurable_walshFun n).aestronglyMeasurable 1 ?_
  filter_upwards with t
  rw [Real.norm_eq_abs, abs_walshFun]

/-- The Rademacher sequence `(r_i)_{i ≥ 0}` in `L²(0, 1)`. -/
noncomputable def rademacherL2 (i : ℕ) : Lp ℝ 2 unitIntervalVolume :=
  (memLp_rademacherFun i).toLp (rademacherFun i)

/-- Unfolding lemma for `rademacherL2`. -/
theorem rademacherL2_def (i : ℕ) :
    rademacherL2 i = (memLp_rademacherFun i).toLp (rademacherFun i) := by
  rw [rademacherL2]

/-- The Walsh sequence `(w_n)_{n ≥ 0}` in `L²(0, 1)`. -/
noncomputable def walshL2 (n : ℕ) : Lp ℝ 2 unitIntervalVolume :=
  (memLp_walshFun n).toLp (walshFun n)

/-- Unfolding lemma for `walshL2`. -/
theorem walshL2_def (n : ℕ) :
    walshL2 n = (memLp_walshFun n).toLp (walshFun n) := by
  rw [walshL2]

/-- Almost-everywhere evaluation of `rademacherL2`. -/
theorem coeFn_rademacherL2 (i : ℕ) :
    (⇑(rademacherL2 i) : ℝ → ℝ) =ᵐ[unitIntervalVolume] rademacherFun i :=
  (memLp_rademacherFun i).coeFn_toLp

/-- Almost-everywhere evaluation of `walshL2`. -/
theorem coeFn_walshL2 (n : ℕ) :
    (⇑(walshL2 n) : ℝ → ℝ) =ᵐ[unitIntervalVolume] walshFun n :=
  (memLp_walshFun n).coeFn_toLp

/-- The dyadic interval `[k / 2^m, (k + 1) / 2^m)`. -/
noncomputable def dyadicIco (m k : ℕ) : Set ℝ :=
  Set.Ico ((k : ℝ) / 2 ^ m) ((k + 1 : ℝ) / 2 ^ m)

/-- Unfolding lemma for `dyadicIco`. -/
theorem dyadicIco_def (m k : ℕ) :
    dyadicIco m k = Set.Ico ((k : ℝ) / 2 ^ m) ((k + 1 : ℝ) / 2 ^ m) := by
  rw [dyadicIco]

/-- Discrete Walsh–Hadamard matrix entry `W_m(k, n) ∈ {-1, 1}` giving the constant value of
`walshFun n` on `dyadicIco m k` when `n < 2^m`. -/
def walshSign (m k n : ℕ) : ℝ :=
  ∏ i ∈ Finset.range m, ((-1 : ℝ) ^ (k / 2 ^ (m - 1 - i))) ^ ((n / 2 ^ i) % 2)

/-- Unfolding lemma for `walshSign`. -/
theorem walshSign_def (m k n : ℕ) :
    walshSign m k n =
      ∏ i ∈ Finset.range m, ((-1 : ℝ) ^ (k / 2 ^ (m - 1 - i))) ^ ((n / 2 ^ i) % 2) := by
  rw [walshSign]

/-- Canonical index embedding of the Rademacher sequence into the Walsh sequence:
`0 ↦ 0` and `k + 1 ↦ 2 ^ k`. -/
def radToWalshIdx : ℕ → ℕ
  | 0 => 0
  | k + 1 => 2 ^ k

/-- `radToWalshIdx 0 = 0`. -/
@[simp, grind =]
theorem radToWalshIdx_zero : radToWalshIdx 0 = 0 := by
  rw [radToWalshIdx]

/-- `radToWalshIdx (k + 1) = 2 ^ k`. -/
@[simp, grind =]
theorem radToWalshIdx_succ (k : ℕ) : radToWalshIdx (k + 1) = 2 ^ k := by
  rw [radToWalshIdx]

end Definitions

section DiscreteOrthogonality

private theorem sum_binary_digits (m a : ℕ) :
    ∑ i ∈ Finset.range m, ((a / 2 ^ i) % 2) * 2 ^ i = a % 2 ^ m := by
  induction m with
  | zero => simp [Nat.mod_one]
  | succ m ih =>
    rw [Finset.sum_range_succ, ih, pow_succ]
    have h1 := Nat.div_add_mod (a % (2 ^ m * 2)) (2 ^ m)
    have h2 : a % (2 ^ m * 2) / 2 ^ m = a / 2 ^ m % 2 := Nat.mod_mul_right_div_self a (2 ^ m) 2
    have h3 : a % (2 ^ m * 2) % 2 ^ m = a % 2 ^ m := Nat.mod_mul_right_mod a (2 ^ m) 2
    rw [h2, h3, mul_comm] at h1
    omega

private theorem eq_of_binary_digits_eq {m a b : ℕ} (ha : a < 2 ^ m) (hb : b < 2 ^ m)
    (h : ∀ i ∈ Finset.range m, (a / 2 ^ i) % 2 = (b / 2 ^ i) % 2) : a = b := by
  rw [← Nat.mod_eq_of_lt ha, ← sum_binary_digits, ← Nat.mod_eq_of_lt hb, ← sum_binary_digits]
  exact Finset.sum_congr rfl fun i hi ↦ by rw [h i hi]

private theorem sum_prod_binary (m : ℕ) (x : ℕ → ℝ) :
    ∑ n ∈ Finset.range (2 ^ m), ∏ i ∈ Finset.range m, x i ^ ((n / 2 ^ i) % 2) =
      ∏ i ∈ Finset.range m, (1 + x i) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, Nat.mul_two, Finset.sum_range_add, Finset.prod_range_succ, ← ih, mul_add,
      mul_one, Finset.sum_mul]
    congr 1
    · refine Finset.sum_congr rfl fun n hn ↦ ?_
      rw [Finset.mem_range] at hn
      rw [Finset.prod_range_succ, Nat.div_eq_of_lt hn]
      simp
    · refine Finset.sum_congr rfl fun n hn ↦ ?_
      rw [Finset.mem_range] at hn
      rw [Finset.prod_range_succ]
      have hm : (2 ^ m + n) / 2 ^ m = 1 := by
        rw [Nat.add_div_left _ (Nat.two_pow_pos m), Nat.div_eq_of_lt hn]
      rw [hm]
      simp only [Nat.one_mod, pow_one]
      congr 1
      refine Finset.prod_congr rfl fun i hi ↦ ?_
      rw [Finset.mem_range] at hi
      have hdiv : ((2 ^ m + n) / 2 ^ i) % 2 = (n / 2 ^ i) % 2 := by
        have hpow : 2 ^ m = 2 ^ i * (2 ^ (m - 1 - i) * 2) := by
          rw [← mul_assoc, ← pow_add, ← pow_succ]
          congr 1
          omega
        rw [hpow, Nat.mul_add_div (Nat.two_pow_pos i)]
        omega
      rw [hdiv]

private theorem neg_one_pow_mod_two (a : ℕ) : (-1 : ℝ) ^ (a % 2) = (-1 : ℝ) ^ a := by
  rw [← Nat.div_add_mod a 2, pow_add, pow_mul]
  simp

/-- Symmetry of the discrete Walsh–Hadamard matrix: `walshSign m k n = walshSign m n k`. -/
theorem walshSign_comm (m k n : ℕ) : walshSign m k n = walshSign m n k := by
  rw [walshSign_def, walshSign_def, ← Finset.prod_range_reflect]
  refine Finset.prod_congr rfl fun i hi ↦ ?_
  rw [Finset.mem_range] at hi
  have hsub : m - 1 - (m - 1 - i) = i := by omega
  rw [hsub, ← neg_one_pow_mod_two (k / 2 ^ i), ← neg_one_pow_mod_two (n / 2 ^ (m - 1 - i)),
    ← pow_mul, ← pow_mul, mul_comm]

/-- Row orthogonality of the discrete Walsh–Hadamard matrix of order `2 ^ m`. -/
theorem sum_walshSign_mul (m k k' : ℕ) (hk : k < 2 ^ m) (hk' : k' < 2 ^ m) :
    ∑ n ∈ Finset.range (2 ^ m), walshSign m k n * walshSign m k' n =
      if k = k' then (2 : ℝ) ^ m else 0 := by
  have hmul : ∀ n, walshSign m k n * walshSign m k' n =
      ∏ i ∈ Finset.range m,
        ((-1 : ℝ) ^ (k / 2 ^ (m - 1 - i)) * (-1 : ℝ) ^ (k' / 2 ^ (m - 1 - i))) ^
          ((n / 2 ^ i) % 2) := by
    intro n
    rw [walshSign_def, walshSign_def, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [mul_pow]
  simp_rw [hmul, sum_prod_binary]
  split_ifs with hkk'
  · subst hkk'
    have htwo : ∀ i ∈ Finset.range m,
        (1 : ℝ) + (-1 : ℝ) ^ (k / 2 ^ (m - 1 - i)) * (-1 : ℝ) ^ (k / 2 ^ (m - 1 - i)) = 2 := by
      intro i _
      rw [← pow_add, ← two_mul, pow_mul]
      norm_num
    rw [Finset.prod_congr rfl htwo, Finset.prod_const, Finset.card_range]
  · contrapose! hkk'
    refine eq_of_binary_digits_eq hk hk' fun j hj ↦ ?_
    rw [Finset.mem_range] at hj
    have hi : m - 1 - j ∈ Finset.range m := Finset.mem_range.mpr (by omega)
    have hne : (1 : ℝ) + (-1 : ℝ) ^ (k / 2 ^ (m - 1 - (m - 1 - j))) *
        (-1 : ℝ) ^ (k' / 2 ^ (m - 1 - (m - 1 - j))) ≠ 0 :=
      fun h0 ↦ hkk' (Finset.prod_eq_zero hi h0)
    have hsub : m - 1 - (m - 1 - j) = j := by omega
    rw [hsub, ← neg_one_pow_mod_two (k / 2 ^ j), ← neg_one_pow_mod_two (k' / 2 ^ j)] at hne
    have hmod1 : (k / 2 ^ j) % 2 < 2 := Nat.mod_lt _ (by omega)
    have hmod2 : (k' / 2 ^ j) % 2 < 2 := Nat.mod_lt _ (by omega)
    interval_cases (k / 2 ^ j) % 2 <;> interval_cases (k' / 2 ^ j) % 2 <;>
      first | rfl | norm_num at hne

/-- Column orthogonality of the discrete Walsh–Hadamard matrix of order `2 ^ m`. -/
theorem sum_walshSign_mul_left (m n n' : ℕ) (hn : n < 2 ^ m) (hn' : n' < 2 ^ m) :
    ∑ k ∈ Finset.range (2 ^ m), walshSign m k n * walshSign m k n' =
      if n = n' then (2 : ℝ) ^ m else 0 := by
  simp_rw [walshSign_comm m _ n, walshSign_comm m _ n']
  exact sum_walshSign_mul m n n' hn hn'

end DiscreteOrthogonality

section DyadicProperties

/-- Membership characterization of `dyadicIco m k`: `t ∈ dyadicIco m k ↔ ⌊2^m * t⌋ = k`. -/
theorem mem_dyadicIco_iff (m k : ℕ) (t : ℝ) :
    t ∈ dyadicIco m k ↔ ⌊(2 : ℝ) ^ m * t⌋ = (k : ℤ) := by
  have hpos : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
  rw [dyadicIco_def, Set.mem_Ico, div_le_iff₀ hpos, lt_div_iff₀ hpos, Int.floor_eq_iff]
  push_cast
  rw [mul_comm t]

/-- On `dyadicIco m k`, each Rademacher function `r_{i+1}` with `i < m` takes the constant value
`(-1) ^ (k / 2 ^ (m - 1 - i))`. -/
theorem rademacherFun_on_dyadicIco {m k i : ℕ} {t : ℝ} (ht : t ∈ dyadicIco m k) (hi : i < m) :
    rademacherFun (i + 1) t = (-1 : ℝ) ^ (k / 2 ^ (m - 1 - i)) := by
  rw [mem_dyadicIco_iff, Int.floor_eq_iff] at ht
  push_cast at ht
  rw [rademacherFun_def]
  let q : ℕ := k / 2 ^ (m - 1 - i)
  have h1 : q * 2 ^ (m - 1 - i) ≤ k := Nat.div_mul_le_self k _
  have h2 : k + 1 ≤ (q + 1) * 2 ^ (m - 1 - i) := by
    have hlt := Nat.lt_mul_div_succ k (Nat.two_pow_pos (m - 1 - i))
    rw [mul_comm] at hlt
    exact hlt
  have hpow : (2 : ℝ) ^ m * t = ((2 : ℝ) ^ (i + 1) * t) * (2 : ℝ) ^ (m - 1 - i) := by
    rw [mul_right_comm, ← pow_add]
    congr 2
    omega
  have hpos : (0 : ℝ) < (2 : ℝ) ^ (m - 1 - i) := by positivity
  have hfloor : ⌊(2 : ℝ) ^ (i + 1) * t⌋ = (q : ℤ) := by
    rw [Int.floor_eq_iff]
    push_cast
    have h1' : (q : ℝ) * (2 : ℝ) ^ (m - 1 - i) ≤ (k : ℝ) := by exact_mod_cast h1
    have h2' : (k : ℝ) + 1 ≤ ((q : ℝ) + 1) * (2 : ℝ) ^ (m - 1 - i) := by exact_mod_cast h2
    constructor
    · exact le_of_mul_le_mul_right (by linarith [ht.1]) hpos
    · exact lt_of_mul_lt_mul_right (by linarith [ht.2]) hpos.le
  rw [hfloor, zpow_natCast]

/-- For `n < 2 ^ m`, the product defining `walshFun n` may be taken over `Finset.range m`. -/
theorem walshFun_eq_prod_range {m n : ℕ} (hn : n < 2 ^ m) (t : ℝ) :
    walshFun n t = ∏ i ∈ Finset.range m, rademacherFun (i + 1) t ^ ((n / 2 ^ i) % 2) := by
  rw [walshFun_def]
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · have hn0 : n = 0 := by omega
    subst hn0
    simp
  · have hlog : Nat.log 2 n + 1 ≤ m := by
      rcases Nat.eq_zero_or_pos n with rfl | hn0
      · simp only [Nat.log_zero_right, zero_add]; omega
      · have hlt := (Nat.log_lt_iff_lt_pow (by omega) (by omega)).mpr hn
        omega
    refine Finset.prod_subset (Finset.range_mono hlog) fun i _ hni ↦ ?_
    rw [Finset.mem_range, not_lt] at hni
    have hlt : n < 2 ^ i :=
      lt_of_lt_of_le (Nat.lt_pow_succ_log_self (by omega) n) (Nat.pow_le_pow_right (by omega) hni)
    rw [Nat.div_eq_of_lt hlt]
    simp

/-- On `dyadicIco m k`, every Walsh function `walshFun n` with `n < 2 ^ m` is constant and equal
to `walshSign m k n`. -/
theorem walshFun_on_dyadicIco {m k n : ℕ} {t : ℝ} (ht : t ∈ dyadicIco m k) (hn : n < 2 ^ m) :
    walshFun n t = walshSign m k n := by
  rw [walshFun_eq_prod_range hn, walshSign_def]
  refine Finset.prod_congr rfl fun i hi ↦ ?_
  rw [Finset.mem_range] at hi
  rw [rademacherFun_on_dyadicIco ht hi]

/-- **Discrete Walsh inversion on `[0, 1)`**: for `k < 2 ^ m` and `t ∈ [0, 1)`,
`∑ n < 2^m, walshSign m k n * walshFun n t = 2^m * 1_{dyadicIco m k}(t)`. -/
theorem sum_walshSign_mul_walshFun {m k : ℕ} (hk : k < 2 ^ m) {t : ℝ}
    (ht : t ∈ Set.Ico (0 : ℝ) 1) :
    ∑ n ∈ Finset.range (2 ^ m), walshSign m k n * walshFun n t =
      (dyadicIco m k).indicator (fun _ ↦ (2 : ℝ) ^ m) t := by
  classical
  have hpos : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
  have ht0 : 0 ≤ (2 : ℝ) ^ m * t := mul_nonneg hpos.le ht.1
  have ht1 : (2 : ℝ) ^ m * t < ((2 ^ m : ℕ) : ℝ) := by
    push_cast
    linarith [mul_lt_of_lt_one_right hpos ht.2]
  have hf0 : 0 ≤ ⌊(2 : ℝ) ^ m * t⌋ := Int.floor_nonneg.mpr ht0
  have hf1 : ⌊(2 : ℝ) ^ m * t⌋ < (2 ^ m : ℕ) := (Int.floor_lt).mpr ht1
  let k' : ℕ := (⌊(2 : ℝ) ^ m * t⌋).toNat
  have hk'_eq : (k' : ℤ) = ⌊(2 : ℝ) ^ m * t⌋ := Int.toNat_of_nonneg hf0
  have hk' : k' < 2 ^ m := (Int.toNat_lt hf0).mpr hf1
  have hmem' : t ∈ dyadicIco m k' := (mem_dyadicIco_iff m k' t).mpr hk'_eq.symm
  have hiff : t ∈ dyadicIco m k ↔ k = k' := by
    rw [mem_dyadicIco_iff, ← hk'_eq, Nat.cast_inj, eq_comm]
  have hsum : ∑ n ∈ Finset.range (2 ^ m), walshSign m k n * walshFun n t =
      ∑ n ∈ Finset.range (2 ^ m), walshSign m k n * walshSign m k' n := by
    refine Finset.sum_congr rfl fun n hn ↦ ?_
    rw [Finset.mem_range] at hn
    rw [walshFun_on_dyadicIco hmem' hn]
  rw [hsum, sum_walshSign_mul m k k' hk hk']
  by_cases hmem : t ∈ dyadicIco m k
  · have heq : k = k' := hiff.mp hmem
    simp [heq, hmem']
  · have hne : k ≠ k' := fun h ↦ hmem (hiff.mpr h)
    simp [hmem, hne]

private theorem integral_step_Ico_aux (m : ℕ) (g : ℝ → ℝ) (A : ℕ → ℝ)
    (hg : ∀ k < 2 ^ m, ∀ t ∈ dyadicIco m k, g t = A k) (K : ℕ) (hK : K ≤ 2 ^ m) :
    IntegrableOn g (Set.Ico (0 : ℝ) ((K : ℝ) / 2 ^ m)) volume ∧
    ∫ t in Set.Ico (0 : ℝ) ((K : ℝ) / 2 ^ m), g t =
      ∑ k ∈ Finset.range K, A k / (2 : ℝ) ^ m := by
  induction K with
  | zero => simp
  | succ K ih =>
    obtain ⟨hint, hsum⟩ := ih (by omega)
    push_cast
    have hle1 : (0 : ℝ) ≤ (K : ℝ) / 2 ^ m := by positivity
    have hle2 : (K : ℝ) / 2 ^ m ≤ (K + 1 : ℝ) / 2 ^ m := by gcongr; linarith
    have hunion : Set.Ico (0 : ℝ) ((K + 1 : ℝ) / 2 ^ m) =
        Set.Ico (0 : ℝ) ((K : ℝ) / 2 ^ m) ∪ dyadicIco m K := by
      rw [dyadicIco_def]
      exact (Set.Ico_union_Ico_eq_Ico hle1 hle2).symm
    have hdisj : Disjoint (Set.Ico (0 : ℝ) ((K : ℝ) / 2 ^ m)) (dyadicIco m K) :=
      Set.Ico_disjoint_Ico_same
    have hK_lt : K < 2 ^ m := by omega
    have hmeas : MeasurableSet (dyadicIco m K) := measurableSet_Ico
    have hintK : IntegrableOn g (dyadicIco m K) volume :=
      (integrableOn_const (hs := measure_Ico_lt_top.ne)).congr_fun
        (fun t ht ↦ (hg K hK_lt t ht).symm) hmeas
    have hint_all : IntegrableOn g (Set.Ico (0 : ℝ) ((K + 1 : ℝ) / 2 ^ m)) volume := by
      rw [hunion]
      exact hint.union hintK
    refine ⟨hint_all, ?_⟩
    rw [hunion, setIntegral_union hdisj hmeas hint hintK, hsum, Finset.sum_range_succ]
    congr 1
    rw [setIntegral_congr_fun hmeas (hg K hK_lt), setIntegral_const, smul_eq_mul, dyadicIco_def,
      Real.volume_real_Ico_of_le hle2]
    ring

/-- Integral of a dyadic step function over `(0, 1)`. -/
theorem integral_dyadicStep_unitIntervalVolume (m : ℕ) (g : ℝ → ℝ) (A : ℕ → ℝ)
    (hg : ∀ k < 2 ^ m, ∀ t ∈ dyadicIco m k, g t = A k) :
    ∫ t, g t ∂unitIntervalVolume = (∑ k ∈ Finset.range (2 ^ m), A k) / (2 : ℝ) ^ m := by
  have h1 := (integral_step_Ico_aux m g A hg (2 ^ m) le_rfl).2
  have hdiv : ((2 ^ m : ℕ) : ℝ) / (2 : ℝ) ^ m = 1 := by
    push_cast
    exact div_self (by positivity)
  rw [hdiv] at h1
  rw [unitIntervalVolume_def, setIntegral_congr_set Ioo_ae_eq_Ico, h1, Finset.sum_div]

end DyadicProperties

section OrthonormalityAndIncompleteness

/-- **Orthonormality relation for the Walsh system** in `L²(0, 1)`:
`⟪walshL2 n₁, walshL2 n₂⟫_ℝ = if n₁ = n₂ then 1 else 0`. -/
theorem inner_walshL2 (n₁ n₂ : ℕ) :
    ⟪walshL2 n₁, walshL2 n₂⟫_ℝ = if n₁ = n₂ then 1 else 0 := by
  rw [L2.inner_def]
  have hcongr : (fun t ↦ ⟪walshL2 n₁ t, walshL2 n₂ t⟫_ℝ) =ᵐ[unitIntervalVolume]
      (fun t ↦ walshFun n₁ t * walshFun n₂ t) := by
    filter_upwards [coeFn_walshL2 n₁, coeFn_walshL2 n₂] with t h1 h2
    simp only [h1, h2, RCLike.inner_apply, conj_trivial, mul_comm]
  rw [integral_congr_ae hcongr]
  let m : ℕ := max n₁ n₂ + 1
  have hn₁ : n₁ < 2 ^ m :=
    lt_of_le_of_lt (le_trans (le_max_left _ _) (Nat.le_succ _)) Nat.lt_two_pow_self
  have hn₂ : n₂ < 2 ^ m :=
    lt_of_le_of_lt (le_trans (le_max_right _ _) (Nat.le_succ _)) Nat.lt_two_pow_self
  rw [integral_dyadicStep_unitIntervalVolume m (fun t ↦ walshFun n₁ t * walshFun n₂ t)
    (fun k ↦ walshSign m k n₁ * walshSign m k n₂)]
  · rw [sum_walshSign_mul_left m n₁ n₂ hn₁ hn₂]
    split_ifs
    · exact div_self (by positivity)
    · exact zero_div _
  · intro k _ t ht
    rw [walshFun_on_dyadicIco ht hn₁, walshFun_on_dyadicIco ht hn₂]

/-- The Walsh sequence is orthonormal in `L²(0, 1)`. -/
theorem orthonormal_walshL2 : Orthonormal ℝ walshL2 :=
  orthonormal_iff_ite.mpr inner_walshL2

/-- `radToWalshIdx` is injective. -/
theorem radToWalshIdx_injective : Function.Injective radToWalshIdx := by
  intro i j hij
  cases i with
  | zero =>
    cases j with
    | zero => rfl
    | succ k =>
      simp only [radToWalshIdx_zero, radToWalshIdx_succ] at hij
      linarith [Nat.two_pow_pos k]
  | succ k₁ =>
    cases j with
    | zero =>
      simp only [radToWalshIdx_zero, radToWalshIdx_succ] at hij
      linarith [Nat.two_pow_pos k₁]
    | succ k₂ =>
      simp only [radToWalshIdx_succ] at hij
      exact congrArg Nat.succ (Nat.pow_right_injective (by omega) hij)

/-- The `2 ^ k`-th Walsh function equals the `(k + 1)`-st Rademacher function everywhere. -/
@[simp, grind =]
theorem walshFun_two_pow (k : ℕ) (t : ℝ) : walshFun (2 ^ k) t = rademacherFun (k + 1) t := by
  have hlt : 2 ^ k < 2 ^ (k + 1) := Nat.pow_lt_pow_right (by omega) (by omega)
  rw [walshFun_eq_prod_range hlt, Finset.prod_range_succ, Nat.div_self (Nat.two_pow_pos k)]
  simp only [Nat.one_mod, pow_one]
  have hprod : ∏ i ∈ Finset.range k, rademacherFun (i + 1) t ^ (2 ^ k / 2 ^ i % 2) = 1 := by
    refine Finset.prod_eq_one fun i hi ↦ ?_
    rw [Finset.mem_range] at hi
    have hpow : 2 ^ k = 2 ^ i * (2 ^ (k - 1 - i) * 2) := by
      rw [← mul_assoc, ← pow_add, ← pow_succ]
      congr 1
      omega
    rw [hpow, Nat.mul_div_right _ (Nat.two_pow_pos i), Nat.mul_mod_left, pow_zero]
  rw [hprod, one_mul]

/-- The third Walsh function satisfies `walshFun 3 t = rademacherFun 1 t * rademacherFun 2 t`
everywhere. -/
@[simp, grind =]
theorem walshFun_three (t : ℝ) : walshFun 3 t = rademacherFun 1 t * rademacherFun 2 t := by
  have hlt : (3 : ℕ) < 2 ^ 2 := by norm_num
  rw [walshFun_eq_prod_range hlt, Finset.prod_range_succ, Finset.prod_range_one]
  norm_num

/-- The Rademacher sequence in `L²(0, 1)` is a subsequence of the Walsh sequence via
`radToWalshIdx`. -/
theorem rademacherL2_eq_walshL2_comp : rademacherL2 = walshL2 ∘ radToWalshIdx := by
  ext i : 1
  rw [rademacherL2_def, Function.comp_apply, walshL2_def]
  cases i with
  | zero =>
    rw [radToWalshIdx_zero]
    refine MemLp.toLp_congr _ _ ?_
    rw [unitIntervalVolume_def]
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    rw [rademacherFun_zero_of_mem_Ioo ht, walshFun_zero]
  | succ k =>
    rw [radToWalshIdx_succ]
    refine MemLp.toLp_congr _ _ ?_
    filter_upwards with t
    exact (walshFun_two_pow k t).symm

/-- The Rademacher sequence is orthonormal in `L²(0, 1)`. -/
theorem orthonormal_rademacherL2 : Orthonormal ℝ rademacherL2 := by
  rw [rademacherL2_eq_walshL2_comp]
  exact orthonormal_walshL2.comp _ radToWalshIdx_injective

/-- The range of the Rademacher system is contained in the range of the Walsh system. -/
theorem range_rademacherL2_subset_range_walshL2 :
    Set.range rademacherL2 ⊆ Set.range walshL2 := by
  rw [rademacherL2_eq_walshL2_comp]
  exact Set.range_comp_subset_range _ _

private theorem radToWalshIdx_ne_three (i : ℕ) : radToWalshIdx i ≠ 3 := by
  rcases i with _ | _ | _ | k
  · decide
  · decide
  · decide
  · rw [radToWalshIdx_succ]
    have h4 : 2 ^ 2 ≤ 2 ^ (k + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    omega

/-- Every Walsh function `walshL2 n` has unit norm and is therefore nonzero in `L²(0, 1)`. -/
theorem walshL2_ne_zero (n : ℕ) : walshL2 n ≠ 0 := by
  intro h0
  have h1 : ⟪walshL2 n, walshL2 n⟫_ℝ = 1 := by
    rw [inner_walshL2]
    simp
  rw [h0, inner_zero_left] at h1
  norm_num at h1

/-- Every Rademacher function `rademacherL2 i` is nonzero in `L²(0, 1)`. -/
theorem rademacherL2_ne_zero (i : ℕ) : rademacherL2 i ≠ 0 := by
  rw [rademacherL2_eq_walshL2_comp]
  exact walshL2_ne_zero _

/-- The Walsh function `walshL2 3` (equal to `r₁ · r₂`) is orthogonal to every Rademacher
function. -/
theorem inner_rademacherL2_walshL2_three (i : ℕ) :
    ⟪rademacherL2 i, walshL2 3⟫_ℝ = 0 := by
  rw [rademacherL2_eq_walshL2_comp, Function.comp_apply, inner_walshL2]
  simp [radToWalshIdx_ne_three i]

/-- `walshL2 3` is a nonzero element of the orthogonal complement of the Rademacher span. -/
theorem walshL2_three_mem_orthogonal_rademacherL2 :
    walshL2 3 ∈ (Submodule.span ℝ (Set.range rademacherL2)).orthogonal := by
  rw [Submodule.mem_orthogonal]
  intro u hu
  refine Submodule.span_induction ?_ (by simp)
    (fun x y _ _ hx hy ↦ by rw [inner_add_left, hx, hy, add_zero])
    (fun a x _ hx ↦ by rw [inner_smul_left, hx, mul_zero]) hu
  rintro _ ⟨i, rfl⟩
  exact inner_rademacherL2_walshL2_three i

/-- `walshL2 3` does not lie in the range of `rademacherL2`. -/
theorem walshL2_three_notMem_range_rademacherL2 :
    walshL2 3 ∉ Set.range rademacherL2 := by
  rintro ⟨i, hi⟩
  have h0 : ⟪rademacherL2 i, walshL2 3⟫_ℝ = 0 := inner_rademacherL2_walshL2_three i
  rw [hi, inner_walshL2] at h0
  norm_num at h0

/-- **Incompleteness of the Rademacher system**: `rademacherL2` does not form a Hilbert basis of
`L²(0, 1)`. -/
theorem not_exists_hilbertBasis_rademacherL2 :
    ¬ ∃ b : HilbertBasis ℕ ℝ (Lp ℝ 2 unitIntervalVolume), ⇑b = rademacherL2 := by
  rintro ⟨b, hb⟩
  have horth : ∀ i, ⟪b i, walshL2 3⟫_ℝ = 0 := by
    intro i
    rw [congrFun hb i]
    exact inner_rademacherL2_walshL2_three i
  have hrepr : b.repr (walshL2 3) = 0 := by
    ext i
    simp [b.repr_apply_apply, horth i]
  have hzero : walshL2 3 = 0 := b.repr.injective (by rw [hrepr, map_zero])
  exact walshL2_ne_zero 3 hzero

end OrthonormalityAndIncompleteness

section WalshCompleteness

private theorem ae_mem_Ioo_unitIntervalVolume :
    ∀ᵐ t ∂unitIntervalVolume, t ∈ Set.Ioo (0 : ℝ) 1 := by
  rw [unitIntervalVolume_def]
  exact ae_restrict_mem measurableSet_Ioo

private theorem restrict_unitIntervalVolume_eq_of_inter {s t : Set ℝ}
    (hs : MeasurableSet s) (ht : MeasurableSet t)
    (h : s ∩ Set.Ioo (0 : ℝ) 1 = t ∩ Set.Ioo (0 : ℝ) 1) :
    unitIntervalVolume.restrict s = unitIntervalVolume.restrict t := by
  rw [unitIntervalVolume_def, Measure.restrict_restrict hs, Measure.restrict_restrict ht, h]

private theorem restrict_unitIntervalVolume_eq_zero_of_inter {s : Set ℝ}
    (hs : MeasurableSet s) (h : s ∩ Set.Ioo (0 : ℝ) 1 = ∅) :
    unitIntervalVolume.restrict s = 0 := by
  rw [unitIntervalVolume_def, Measure.restrict_restrict hs, h, Measure.restrict_empty]

private theorem integral_walshFun_mul_eq_zero {f : Lp ℝ 2 unitIntervalVolume}
    (hf : f ∈ (Submodule.span ℝ (Set.range walshL2)).orthogonal) (n : ℕ) :
    ∫ t, walshFun n t * f t ∂unitIntervalVolume = 0 := by
  have hmem : walshL2 n ∈ Submodule.span ℝ (Set.range walshL2) :=
    Submodule.subset_span ⟨n, rfl⟩
  have hinner : ⟪walshL2 n, f⟫_ℝ = 0 := hf (walshL2 n) hmem
  rw [L2.inner_def] at hinner
  rw [← hinner]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_walshL2 n] with t ht
  simp only [ht, RCLike.inner_apply, conj_trivial, mul_comm]

private theorem integrable_walshFun_mul (f : Lp ℝ 2 unitIntervalVolume) (n : ℕ) :
    Integrable (fun t ↦ walshFun n t * f t) unitIntervalVolume := by
  have hint := L2.integrable_inner (𝕜 := ℝ) (walshL2 n) f
  refine hint.congr ?_
  filter_upwards [coeFn_walshL2 n] with t ht
  simp only [ht, RCLike.inner_apply, conj_trivial, mul_comm]

private theorem setIntegral_dyadicIco_eq_zero {f : Lp ℝ 2 unitIntervalVolume}
    (hf : f ∈ (Submodule.span ℝ (Set.range walshL2)).orthogonal)
    (m k : ℕ) (hk : k < 2 ^ m) :
    ∫ t in dyadicIco m k, f t ∂unitIntervalVolume = 0 := by
  classical
  have hmeas : MeasurableSet (dyadicIco m k) := measurableSet_Ico
  rw [← integral_indicator hmeas]
  have hae : (dyadicIco m k).indicator (fun t ↦ f t) =ᵐ[unitIntervalVolume]
      fun t ↦ (∑ n ∈ Finset.range (2 ^ m), walshSign m k n * (walshFun n t * f t)) /
        (2 : ℝ) ^ m := by
    filter_upwards [ae_mem_Ioo_unitIntervalVolume] with t ht
    have ht' : t ∈ Set.Ico (0 : ℝ) 1 := Set.Ioo_subset_Ico_self ht
    simp_rw [← mul_assoc, ← Finset.sum_mul, sum_walshSign_mul_walshFun hk ht']
    by_cases hmem : t ∈ dyadicIco m k
    · have hne : ((2 : ℝ) ^ m) ≠ 0 := pow_ne_zero m two_ne_zero
      rw [Set.indicator_of_mem hmem, Set.indicator_of_mem hmem, mul_div_cancel_left₀ (f t) hne]
    · simp [Set.indicator_of_notMem hmem]
  rw [integral_congr_ae hae, integral_div, integral_finsetSum]
  · simp_rw [integral_const_mul, integral_walshFun_mul_eq_zero hf, mul_zero,
      Finset.sum_const_zero, zero_div]
  · intro n _
    exact (integrable_walshFun_mul f n).const_mul _

private theorem setIntegral_Ico_dyadic_eq_zero {f : Lp ℝ 2 unitIntervalVolume}
    (hf : f ∈ (Submodule.span ℝ (Set.range walshL2)).orthogonal)
    (m K : ℕ) (hK : K ≤ 2 ^ m) :
    ∫ t in Set.Ico (0 : ℝ) ((K : ℝ) / 2 ^ m), f t ∂unitIntervalVolume = 0 := by
  have hint_f : Integrable f unitIntervalVolume := (Lp.memLp f).integrable one_le_two
  induction K with
  | zero => simp
  | succ K ih =>
    push_cast
    have hle1 : (0 : ℝ) ≤ (K : ℝ) / 2 ^ m := by positivity
    have hle2 : (K : ℝ) / 2 ^ m ≤ (K + 1 : ℝ) / 2 ^ m := by gcongr; linarith
    have hunion : Set.Ico (0 : ℝ) ((K + 1 : ℝ) / 2 ^ m) =
        Set.Ico (0 : ℝ) ((K : ℝ) / 2 ^ m) ∪ dyadicIco m K := by
      rw [dyadicIco_def]
      exact (Set.Ico_union_Ico_eq_Ico hle1 hle2).symm
    have hdisj : Disjoint (Set.Ico (0 : ℝ) ((K : ℝ) / 2 ^ m)) (dyadicIco m K) :=
      Set.Ico_disjoint_Ico_same
    rw [hunion, setIntegral_union hdisj measurableSet_Ico hint_f.integrableOn hint_f.integrableOn,
      ih (by omega), setIntegral_dyadicIco_eq_zero hf m K (by omega), add_zero]

private theorem setIntegral_Iio_dyadic_eq_zero {f : Lp ℝ 2 unitIntervalVolume}
    (hf : f ∈ (Submodule.span ℝ (Set.range walshL2)).orthogonal)
    (m K : ℕ) (hK : K ≤ 2 ^ m) :
    ∫ t in Set.Iio ((K : ℝ) / 2 ^ m), f t ∂unitIntervalVolume = 0 := by
  rw [← setIntegral_Ico_dyadic_eq_zero hf m K hK]
  have heq : Set.Iio ((K : ℝ) / 2 ^ m) ∩ Set.Ioo (0 : ℝ) 1 =
      Set.Ico (0 : ℝ) ((K : ℝ) / 2 ^ m) ∩ Set.Ioo (0 : ℝ) 1 := by
    ext x
    simp only [Set.mem_inter_iff, Set.mem_Iio, Set.mem_Ioo, Set.mem_Ico]
    constructor
    · rintro ⟨hxK, hx0, hx1⟩
      exact ⟨⟨hx0.le, hxK⟩, hx0, hx1⟩
    · rintro ⟨⟨_, hxK⟩, hx0, hx1⟩
      exact ⟨hxK, hx0, hx1⟩
  rw [restrict_unitIntervalVolume_eq_of_inter measurableSet_Iio measurableSet_Ico heq]

private theorem setIntegral_Iio_eq_zero {f : Lp ℝ 2 unitIntervalVolume}
    (hf : f ∈ (Submodule.span ℝ (Set.range walshL2)).orthogonal) (a : ℝ) :
    ∫ t in Set.Iio a, f t ∂unitIntervalVolume = 0 := by
  rcases le_or_gt a 0 with ha0 | ha0
  · have heq : Set.Iio a ∩ Set.Ioo (0 : ℝ) 1 = ∅ := by
      ext x
      simp only [Set.mem_inter_iff, Set.mem_Iio, Set.mem_Ioo, Set.mem_empty_iff_false, iff_false]
      rintro ⟨hxa, hx0, _⟩
      linarith
    rw [restrict_unitIntervalVolume_eq_zero_of_inter measurableSet_Iio heq, integral_zero_measure]
  · rcases le_or_gt 1 a with ha1 | ha1
    · have h1 : ∫ t in Set.Iio ((1 : ℝ) / 2 ^ 0), f t ∂unitIntervalVolume = 0 := by
        simpa using setIntegral_Iio_dyadic_eq_zero hf 0 1 le_rfl
      rw [← h1]
      have heq : Set.Iio a ∩ Set.Ioo (0 : ℝ) 1 =
          Set.Iio ((1 : ℝ) / 2 ^ 0) ∩ Set.Ioo (0 : ℝ) 1 := by
        ext x
        simp only [Set.mem_inter_iff, Set.mem_Iio, Set.mem_Ioo, pow_zero, div_one]
        constructor
        · rintro ⟨_, hx0, hx1⟩
          exact ⟨hx1, hx0, hx1⟩
        · rintro ⟨_, hx0, hx1⟩
          exact ⟨by linarith, hx0, hx1⟩
      rw [restrict_unitIntervalVolume_eq_of_inter measurableSet_Iio measurableSet_Iio heq]
    · let K : ℕ → ℕ := fun m ↦ (⌊(2 : ℝ) ^ m * a⌋).toNat
      let a_seq : ℕ → ℝ := fun m ↦ (K m : ℝ) / 2 ^ m
      have hK_eq : ∀ m, (K m : ℝ) = (⌊(2 : ℝ) ^ m * a⌋ : ℝ) := by
        intro m
        have hf0 : 0 ≤ ⌊(2 : ℝ) ^ m * a⌋ := Int.floor_nonneg.mpr (by positivity)
        dsimp only [K]
        exact_mod_cast Int.toNat_of_nonneg hf0
      have hK_le : ∀ m, K m ≤ 2 ^ m := by
        intro m
        have hf0 : 0 ≤ ⌊(2 : ℝ) ^ m * a⌋ := Int.floor_nonneg.mpr (by positivity)
        have hpos : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
        have hf1 : ⌊(2 : ℝ) ^ m * a⌋ < (2 ^ m : ℕ) := by
          rw [Int.floor_lt]
          push_cast
          linarith [mul_lt_of_lt_one_right hpos ha1]
        exact le_of_lt ((Int.toNat_lt hf0).mpr hf1)
      have hzero : ∀ m, ∫ t in Set.Iio (a_seq m), f t ∂unitIntervalVolume = 0 :=
        fun m ↦ setIntegral_Iio_dyadic_eq_zero hf m (K m) (hK_le m)
      have hmono_a : Monotone a_seq := by
        refine monotone_nat_of_le_succ fun m ↦ ?_
        have hfl1 : (K m : ℝ) ≤ (2 : ℝ) ^ m * a := by
          rw [hK_eq m]
          exact Int.floor_le _
        have h2Km : ((2 * K m : ℕ) : ℝ) ≤ (2 : ℝ) ^ (m + 1) * a := by
          push_cast
          rw [pow_succ']
          linarith
        have hle_int : ((2 * K m : ℕ) : ℤ) ≤ ⌊(2 : ℝ) ^ (m + 1) * a⌋ :=
          Int.le_floor.mpr (by exact_mod_cast h2Km)
        have hle_real : 2 * (K m : ℝ) ≤ (K (m + 1) : ℝ) := by
          rw [hK_eq (m + 1)]
          exact_mod_cast hle_int
        have hpos : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
        dsimp only [a_seq]
        rw [pow_succ, div_le_div_iff₀ hpos (mul_pos hpos zero_lt_two)]
        nlinarith
      have hmono_set : Monotone (fun m ↦ Set.Iio (a_seq m)) :=
        fun _ _ hmn ↦ Set.Iio_subset_Iio (hmono_a hmn)
      have hiUnion : (⋃ m, Set.Iio (a_seq m)) = Set.Iio a := by
        ext t
        simp only [Set.mem_iUnion, Set.mem_Iio]
        constructor
        · rintro ⟨m, htm⟩
          have hpos : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
          have hle : a_seq m ≤ a := by
            dsimp only [a_seq]
            rw [div_le_iff₀ hpos, hK_eq m, mul_comm]
            exact Int.floor_le _
          linarith
        · intro hta
          obtain ⟨m, hm⟩ := exists_nat_gt (1 / (a - t))
          refine ⟨m, ?_⟩
          have hpos : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
          have hm2 : (m : ℝ) < (2 : ℝ) ^ m := by exact_mod_cast Nat.lt_two_pow_self
          have h1 : 1 / (a - t) < (2 : ℝ) ^ m := lt_trans hm hm2
          have h2 : 1 < (2 : ℝ) ^ m * (a - t) := (div_lt_iff₀ (sub_pos.mpr hta)).mp h1
          have h3 : (2 : ℝ) ^ m * a - 1 < (K m : ℝ) := by
            rw [hK_eq m]
            exact Int.sub_one_lt_floor _
          dsimp only [a_seq]
          rw [lt_div_iff₀ hpos]
          linarith
      have hint_f : Integrable f unitIntervalVolume := (Lp.memLp f).integrable one_le_two
      have hlim := tendsto_setIntegral_of_monotone (fun _ ↦ measurableSet_Iio)
        hmono_set hint_f.integrableOn
      rw [hiUnion] at hlim
      simp_rw [hzero, tendsto_const_nhds_iff] at hlim
      exact hlim.symm

/-- **Completeness of the Walsh system**: the orthogonal complement of the span of `walshL2` in
`L²(0, 1)` is trivial. -/
theorem orthogonal_span_range_walshL2_eq_bot :
    (Submodule.span ℝ (Set.range walshL2)).orthogonal = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro f hf
  have hint_f : Integrable f unitIntervalVolume := (Lp.memLp f).integrable one_le_two
  have h_all : ∀ s : Set ℝ, MeasurableSet s → ∫ t in s, f t ∂unitIntervalVolume = 0 := by
    have h_univ : ∫ t, f t ∂unitIntervalVolume = 0 := by
      have h1 := setIntegral_Iio_eq_zero hf 1
      have heq : unitIntervalVolume.restrict (Set.Iio 1) = unitIntervalVolume := by
        rw [unitIntervalVolume_def, Measure.restrict_restrict measurableSet_Iio]
        congr 1
        ext x
        simp only [Set.mem_inter_iff, Set.mem_Iio, Set.mem_Ioo, and_iff_right_iff_imp]
        exact fun hx ↦ hx.2
      rwa [heq] at h1
    intro s hs
    induction s, hs using MeasurableSpace.induction_on_inter
      (borel_eq_generateFrom_Iio ℝ) isPiSystem_Iio with
    | empty => simp
    | basic s hs =>
      rcases hs with ⟨a, rfl⟩
      exact setIntegral_Iio_eq_zero hf a
    | compl t ht iht =>
      have hadd := integral_add_compl ht hint_f
      linarith
    | iUnion g hg_disj hg_meas ihg =>
      rw [integral_iUnion hg_meas hg_disj hint_f.integrableOn]
      simp [ihg]
  have hae : (f : ℝ → ℝ) =ᵐ[unitIntervalVolume] 0 :=
    hint_f.ae_eq_zero_of_forall_setIntegral_eq_zero (fun s hs _ ↦ h_all s hs)
  rw [Lp.ext_iff]
  exact hae.trans (Lp.coeFn_zero ℝ 2 unitIntervalVolume).symm

/-- **The Walsh Hilbert basis** of `L²(0, 1)`. -/
noncomputable def walshHilbertBasis : HilbertBasis ℕ ℝ (Lp ℝ 2 unitIntervalVolume) :=
  HilbertBasis.mkOfOrthogonalEqBot orthonormal_walshL2 orthogonal_span_range_walshL2_eq_bot

/-- Coercion of `walshHilbertBasis` recovers `walshL2`. -/
@[simp, grind =]
theorem coe_walshHilbertBasis : ⇑walshHilbertBasis = walshL2 :=
  HilbertBasis.coe_mkOfOrthogonalEqBot orthonormal_walshL2 orthogonal_span_range_walshL2_eq_bot

/-- Existence of a Hilbert basis of `L²(0, 1)` equal to the Walsh system. -/
theorem exists_hilbertBasis_walshL2 :
    ∃ b : HilbertBasis ℕ ℝ (Lp ℝ 2 unitIntervalVolume), ⇑b = walshL2 :=
  ⟨walshHilbertBasis, coe_walshHilbertBasis⟩

/-- **Rademacher–Walsh Theorem in $L^2(0, 1)$**:
the Rademacher system `(rademacherL2 i)_{i ≥ 0}` is an orthonormal sequence in `L²(0, 1)` that is
not a Hilbert basis, while the Walsh system `(walshL2 n)_{n ≥ 0}` extends it to a Hilbert basis of
`L²(0, 1)`. -/
theorem rademacher_incomplete_extends_to_walsh_hilbertBasis :
    Orthonormal ℝ rademacherL2 ∧
    ¬ (∃ b : HilbertBasis ℕ ℝ (Lp ℝ 2 unitIntervalVolume), ⇑b = rademacherL2) ∧
    (∃ b : HilbertBasis ℕ ℝ (Lp ℝ 2 unitIntervalVolume), ⇑b = walshL2) ∧
    Set.range rademacherL2 ⊆ Set.range walshL2 :=
  ⟨orthonormal_rademacherL2,
   not_exists_hilbertBasis_rademacherL2,
   exists_hilbertBasis_walshL2,
   range_rademacherL2_subset_range_walshL2⟩

end WalshCompleteness

end MeasureTheory
