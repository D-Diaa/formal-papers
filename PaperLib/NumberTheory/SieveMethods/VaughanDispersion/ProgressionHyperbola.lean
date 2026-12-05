module

public import Mathlib.Data.Nat.Totient
public import Mathlib.Data.ZMod.Basic
public import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Arithmetic-Progression Hyperbola Method and Unconditional Type I Equidistribution

This module develops the elementary arithmetic-progression hyperbola method in `ZMod q` and proves
unconditional residue-class equidistribution estimates (requiring zero Dirichlet $L$-function input)
for both unweighted Type I bilinear sums and Vaughan's logarithmic Type I progression sums,
following R. C. Vaughan (1977, *C. R. Acad. Sci. Paris* 285, A981–A983) and H. Davenport (2000,
*Multiplicative Number Theory*, 3rd ed., GTM 74, Springer, Ch. 24 and Ch. 28):

1. **Progression sums, hyperbolic convolution unfolding, and coprime modular inversion**:
   `progressionSum`, `coprimeAvg`, residue-class partition over `ZMod q` and `(ZMod q)ˣ`,
   `progressionSum_mul_eq`, coprime modular reduction `mul_natCast_eq_iff_coprime_and_eq_inv_mul`,
   vanishing of non-coprime divisor fibers `filter_mul_eq_empty_of_not_coprime` and
   `sum_filter_mul_eq_zero_of_not_coprime`, and the reduced hyperbola formula
   `progressionSum_mul_eq_of_isUnit`.
2. **Exact congruence lattice counting and unweighted Type I equidistribution**:
   the closed-form interval congruence count `card_filter_Icc_zmod_eq`, the uniform $\le 1$
   lattice-point discrepancy `abs_card_filter_Icc_zmod_sub_div_le`, `typeIUnweightedProg`, and
   unconditional Type I equidistribution against $(x / q) \sum_{(m, q) = 1} \alpha_m / m$, across
   residue classes, and against `coprimeAvg`.
3. **Logarithmic progression counting and Vaughan's logarithmic Type I sum**:
   `logProgressionSum`, consecutive-block telescoping comparison `abs_logProgressionSum_sub_le` and
   `abs_logProgressionSum_sub_avg_le`, `typeILogProg`, and unconditional equidistribution of
   `typeILogProg` and `progressionSum ⇑(f * ArithmeticFunction.log)`.
4. **Small-parameter evaluations, non-vacuity witnesses, and sharpness counterexamples**:
   exact evaluations on $\mu$ and $\Lambda$ at $(q = 3, N = 6)$ and $(q = 4, N = 8)$, failure of
   coprime modular inversion at non-unit residue class $a = 2 \pmod{4}$, and the cutoff barrier
   $M = \lfloor x \rfloor_+$ explaining why Type I cutoffs require $M = o(x / \varphi(q))$.

## Main declarations

- `progressionSum`, `coprimeAvg`, `progressionSum_mul_eq`, `progressionSum_mul_eq_of_isUnit`
- `card_filter_Icc_zmod_eq`, `abs_card_filter_Icc_zmod_sub_div_le`
- `typeIUnweightedProg`, `abs_typeIUnweightedProg_sub_main_le`,
  `abs_typeIUnweightedProg_sub_coprimeAvg_le`
- `logProgressionSum`, `abs_logProgressionSum_sub_avg_le`
- `typeILogProg`, `abs_typeILogProg_sub_main_le`, `abs_typeILogProg_sub_le`
- `progressionSum_mul_ne_coprime_sum_mod_four`, `sum_Icc_abs_moebius_ge`
-/

@[expose] public section

namespace NumberTheory.SieveMethods.VaughanDispersion.ProgressionHyperbola

/-! ### 1. Progression Sums, Convolution Unfolding, and Coprime Modular Reduction -/

/-- Summatory function of `f : ℕ → ℝ` restricted to the arithmetic progression
`n ≡ a (mod q)` over `1 ≤ n ≤ N`. -/
noncomputable def progressionSum (f : ℕ → ℝ) (N q : ℕ) (a : ZMod q) : ℝ :=
  ∑ n ∈ (Finset.Icc 1 N).filter (fun n : ℕ ↦ (n : ZMod q) = a), f n

/-- Definitional unfolding of `progressionSum`. -/
lemma progressionSum_def (f : ℕ → ℝ) (N q : ℕ) (a : ZMod q) :
    progressionSum f N q a =
      ∑ n ∈ (Finset.Icc 1 N).filter (fun n : ℕ ↦ (n : ZMod q) = a), f n := rfl

/-- `progressionSum` of the zero function vanishes. -/
@[simp]
lemma progressionSum_zero_func (N q : ℕ) (a : ZMod q) :
    progressionSum (0 : ℕ → ℝ) N q a = 0 := by simp [progressionSum_def]

/-- `progressionSum` up to upper bound `N = 0` vanishes. -/
@[simp]
lemma progressionSum_zero_bound (f : ℕ → ℝ) (q : ℕ) (a : ZMod q) :
    progressionSum f 0 q a = 0 := by simp [progressionSum_def]

/-- Average of a residue-class function `F : ZMod q → ℝ` over the multiplicative group
`(ZMod q)ˣ` of reduced residue classes modulo `q`. -/
noncomputable def coprimeAvg (q : ℕ) [NeZero q] (F : ZMod q → ℝ) : ℝ :=
  (q.totient : ℝ)⁻¹ * ∑ u : (ZMod q)ˣ, F (u : ZMod q)

/-- Definitional unfolding of `coprimeAvg`. -/
lemma coprimeAvg_def (q : ℕ) [NeZero q] (F : ZMod q → ℝ) :
    coprimeAvg q F = (q.totient : ℝ)⁻¹ * ∑ u : (ZMod q)ˣ, F (u : ZMod q) := rfl

/-- `coprimeAvg` vanishes on the identically zero class function. -/
@[simp]
lemma coprimeAvg_zero (q : ℕ) [NeZero q] :
    coprimeAvg q (0 : ZMod q → ℝ) = 0 := by simp [coprimeAvg_def]

/-- `coprimeAvg` reproduces any constant residue-class value when `q ≠ 0`. -/
@[simp]
lemma coprimeAvg_const (q : ℕ) [NeZero q] (c : ℝ) :
    coprimeAvg q (fun _ ↦ c) = c := by
  have hne : (q.totient : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.totient_pos.mpr (NeZero.pos q)).ne'
  rw [coprimeAvg_def, Finset.sum_const, Finset.card_univ, ZMod.card_units_eq_totient, nsmul_eq_mul,
    ← mul_assoc, inv_mul_cancel₀ hne, one_mul]

/-- Discrepancy of `F a` from `coprimeAvg q F` is bounded by the maximum discrepancy of `F a`
against `F u` over reduced classes `u : (ZMod q)ˣ`. -/
lemma abs_sub_coprimeAvg_le (q : ℕ) [NeZero q] (F : ZMod q → ℝ) (a : ZMod q) {B : ℝ}
    (hB : ∀ u : (ZMod q)ˣ, |F a - F (u : ZMod q)| ≤ B) :
    |F a - coprimeAvg q F| ≤ B := by
  have hpos : 0 < (q.totient : ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr (NeZero.pos q))
  have hrewrite : F a - coprimeAvg q F =
      (q.totient : ℝ)⁻¹ * ∑ u : (ZMod q)ˣ, (F a - F (u : ZMod q)) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, ZMod.card_units_eq_totient,
      nsmul_eq_mul, mul_sub, ← mul_assoc, inv_mul_cancel₀ hpos.ne', one_mul, coprimeAvg_def]
  rw [hrewrite, abs_mul, abs_of_pos (inv_pos.mpr hpos)]
  calc
    (q.totient : ℝ)⁻¹ * |∑ u : (ZMod q)ˣ, (F a - F (u : ZMod q))|
      ≤ (q.totient : ℝ)⁻¹ * ∑ u : (ZMod q)ˣ, |F a - F (u : ZMod q)| :=
      mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (inv_nonneg.mpr hpos.le)
    _ ≤ (q.totient : ℝ)⁻¹ * ∑ _u : (ZMod q)ˣ, B :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun u _ ↦ hB u) (inv_nonneg.mpr hpos.le)
    _ = B := by
      rw [Finset.sum_const, Finset.card_univ, ZMod.card_units_eq_totient, nsmul_eq_mul,
        ← mul_assoc, inv_mul_cancel₀ hpos.ne', one_mul]

/-- Linearity of `progressionSum` under pointwise addition. -/
lemma progressionSum_add (f g : ℕ → ℝ) (N q : ℕ) (a : ZMod q) :
    progressionSum (fun n ↦ f n + g n) N q a =
      progressionSum f N q a + progressionSum g N q a := Finset.sum_add_distrib

/-- Linearity of `progressionSum` under pointwise subtraction. -/
lemma progressionSum_sub (f g : ℕ → ℝ) (N q : ℕ) (a : ZMod q) :
    progressionSum (fun n ↦ f n - g n) N q a =
      progressionSum f N q a - progressionSum g N q a := Finset.sum_sub_distrib f g

/-- Scalar homogeneity of `progressionSum`. -/
lemma progressionSum_const_mul (c : ℝ) (f : ℕ → ℝ) (N q : ℕ) (a : ZMod q) :
    progressionSum (fun n ↦ c * f n) N q a = c * progressionSum f N q a :=
  (Finset.mul_sum _ _ _).symm

/-- Negation rule for `progressionSum`. -/
lemma progressionSum_neg (f : ℕ → ℝ) (N q : ℕ) (a : ZMod q) :
    progressionSum (fun n ↦ -f n) N q a = -progressionSum f N q a := Finset.sum_neg_distrib f

/-- Pointwise congruence invariance of `progressionSum` along `n ≡ a (mod q)`. -/
lemma progressionSum_congr {f g : ℕ → ℝ} {N q : ℕ} {a : ZMod q}
    (hfg : ∀ n ∈ Finset.Icc 1 N, (n : ZMod q) = a → f n = g n) :
    progressionSum f N q a = progressionSum g N q a :=
  Finset.sum_congr rfl fun n hn ↦
    hfg n (Finset.mem_filter.mp hn).1 (Finset.mem_filter.mp hn).2

/-- Residue-representative congruence invariance: if `r₁ ≡ r₂ [MOD q]`, then `progressionSum`
at `(r₁ : ZMod q)` and `(r₂ : ZMod q)` coincide. -/
lemma progressionSum_natCast_of_modEq (f : ℕ → ℝ) (N q : ℕ) {r₁ r₂ : ℕ}
    (hmod : r₁ ≡ r₂ [MOD q]) :
    progressionSum f N q (r₁ : ZMod q) = progressionSum f N q (r₂ : ZMod q) := by
  rw [(ZMod.natCast_eq_natCast_iff r₁ r₂ q).mpr hmod]

/-- Canonical remainder invariance for `progressionSum`. -/
lemma progressionSum_natCast_mod (f : ℕ → ℝ) (N q r : ℕ) :
    progressionSum f N q ((r % q : ℕ) : ZMod q) = progressionSum f N q (r : ZMod q) := by
  rw [ZMod.natCast_mod]

/-- Monotonicity of `progressionSum` under pointwise dominance along `n ≡ a (mod q)`. -/
lemma progressionSum_mono {f g : ℕ → ℝ} {N q : ℕ} {a : ZMod q}
    (hfg : ∀ n ∈ Finset.Icc 1 N, (n : ZMod q) = a → f n ≤ g n) :
    progressionSum f N q a ≤ progressionSum g N q a :=
  Finset.sum_le_sum fun n hn ↦ hfg n (Finset.mem_filter.mp hn).1 (Finset.mem_filter.mp hn).2

/-- Nonnegativity of `progressionSum` for nonnegative summands along `n ≡ a (mod q)`. -/
lemma progressionSum_nonneg {f : ℕ → ℝ} {N q : ℕ} {a : ZMod q}
    (hf : ∀ n ∈ Finset.Icc 1 N, (n : ZMod q) = a → 0 ≤ f n) :
    0 ≤ progressionSum f N q a :=
  Finset.sum_nonneg fun n hn ↦ hf n (Finset.mem_filter.mp hn).1 (Finset.mem_filter.mp hn).2

/-- Triangle inequality for `progressionSum`. -/
lemma abs_progressionSum_le (f : ℕ → ℝ) (N q : ℕ) (a : ZMod q) :
    |progressionSum f N q a| ≤ progressionSum (fun n ↦ |f n|) N q a :=
  Finset.abs_sum_le_sum_abs _ _

/-- Partition of `∑_{1 ≤ n ≤ N} f n` across all residue classes `a : ZMod q` for `q ≠ 0`. -/
theorem sum_progressionSum_eq_sum_Icc (f : ℕ → ℝ) (N q : ℕ) [NeZero q] :
    ∑ a : ZMod q, progressionSum f N q a = ∑ n ∈ Finset.Icc 1 N, f n :=
  Finset.sum_fiberwise_of_maps_to (fun _ _ ↦ Finset.mem_univ _) f

/-- Summing `progressionSum f N q (u : ZMod q)` over all units `u : (ZMod q)ˣ` recovers the
coprime-restricted sum `∑_{1 ≤ n ≤ N, gcd(n, q) = 1} f n`. -/
theorem sum_units_progressionSum_eq_sum_coprime (f : ℕ → ℝ) (N q : ℕ) [NeZero q] :
    ∑ u : (ZMod q)ˣ, progressionSum f N q (u : ZMod q) =
      ∑ n ∈ (Finset.Icc 1 N).filter (·.Coprime q), f n := by
  simp_rw [progressionSum_def]
  rw [← Finset.sum_biUnion]
  · refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext n
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter]
    refine ⟨fun ⟨u, hn, hu⟩ ↦ ⟨hn, ?_⟩, fun ⟨hn, hcop⟩ ↦ ⟨ZMod.unitOfCoprime n hcop, hn, rfl⟩⟩
    rw [← ZMod.isUnit_iff_coprime, hu]
    exact u.isUnit
  · intro u₁ _ u₂ _ hne
    simp only [Function.onFun, Finset.disjoint_left, Finset.mem_filter]
    intro n h₁ h₂
    exact hne (Units.ext (h₁.2.symm.trans h₂.2))

/-- Identity expressing `coprimeAvg` of `progressionSum f N q` as `(φ q)⁻¹` times the sum of `f`
over integers `1 ≤ n ≤ N` coprime to `q`. -/
theorem coprimeAvg_progressionSum_eq (f : ℕ → ℝ) (N q : ℕ) [NeZero q] :
    coprimeAvg q (progressionSum f N q) =
      (q.totient : ℝ)⁻¹ * ∑ n ∈ (Finset.Icc 1 N).filter (·.Coprime q), f n := by
  rw [coprimeAvg_def, sum_units_progressionSum_eq_sum_coprime]

/-- **Progression Dirichlet Convolution Unfolding**: for any arithmetic functions
`f g : ArithmeticFunction ℝ`, modulus `q`, bound `N`, and residue class `a : ZMod q`,
`progressionSum ⇑(f * g) N q a` unfolds along the hyperbola `m * k = n ≤ N` into an outer sum over
`1 ≤ m ≤ N` and a congruence-filtered inner sum over `1 ≤ k ≤ N / m`. -/
theorem progressionSum_mul_eq (f g : ArithmeticFunction ℝ) (N q : ℕ) (a : ZMod q) :
    progressionSum ⇑(f * g) N q a =
      ∑ m ∈ Finset.Icc 1 N,
        f m * ∑ k ∈ (Finset.Icc 1 (N / m)).filter
          (fun k : ℕ ↦ ((m * k : ℕ) : ZMod q) = a), g k := by
  rw [progressionSum_def]
  have hlhs :
      ∑ n ∈ (Finset.Icc 1 N).filter (fun n : ℕ ↦ (n : ZMod q) = a), (f * g) n =
        ∑ p ∈ ((Finset.Icc 1 N).filter (fun n : ℕ ↦ (n : ZMod q) = a)).sigma
          (fun n ↦ n.divisorsAntidiagonal), f p.2.1 * g p.2.2 := by
    rw [Finset.sum_sigma]
    exact Finset.sum_congr rfl fun n _ ↦ ArithmeticFunction.mul_apply
  have hrhs :
      (∑ m ∈ Finset.Icc 1 N,
        f m * ∑ k ∈ (Finset.Icc 1 (N / m)).filter
          (fun k : ℕ ↦ ((m * k : ℕ) : ZMod q) = a), g k) =
        ∑ p ∈ (Finset.Icc 1 N).sigma
          (fun m ↦ (Finset.Icc 1 (N / m)).filter (fun k : ℕ ↦ ((m * k : ℕ) : ZMod q) = a)),
          f p.1 * g p.2 := by
    rw [Finset.sum_sigma]
    exact Finset.sum_congr rfl fun m _ ↦ Finset.mul_sum _ _ _
  rw [hlhs, hrhs]
  refine Finset.sum_bij (fun p _ ↦ ⟨p.2.1, p.2.2⟩) ?_ ?_ ?_ ?_
  · rintro ⟨n, m, k⟩ hp
    simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_Icc,
      Nat.mem_divisorsAntidiagonal] at hp ⊢
    rcases hp with ⟨⟨⟨hn1, hnN⟩, hna⟩, hmk, _⟩
    have hm0 : 0 < m := Nat.pos_of_ne_zero fun hm ↦ by
      rw [hm, zero_mul] at hmk
      omega
    have hk0 : 0 < k := Nat.pos_of_ne_zero fun hk ↦ by
      rw [hk, mul_zero] at hmk
      omega
    have hmN : m ≤ N := (Nat.le_mul_of_pos_right m hk0).trans (hmk.trans_le hnN)
    have hk_div : k ≤ N / m := by
      rw [Nat.le_div_iff_mul_le hm0, mul_comm, hmk]
      exact hnN
    rw [hmk]
    exact ⟨⟨hm0, hmN⟩, ⟨hk0, hk_div⟩, hna⟩
  · rintro ⟨n₁, m₁, k₁⟩ hp₁ ⟨n₂, m₂, k₂⟩ hp₂ heq
    simp only [Sigma.mk.inj_iff] at heq
    rcases heq with ⟨rfl, heq₂⟩
    cases heq₂
    simp only [Finset.mem_sigma, Nat.mem_divisorsAntidiagonal] at hp₁ hp₂
    have hn : n₁ = n₂ := hp₁.2.1.symm.trans hp₂.2.1
    subst hn
    rfl
  · rintro ⟨m, k⟩ hp
    simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_Icc] at hp
    rcases hp with ⟨⟨hm1, _⟩, ⟨hk1, hk_div⟩, hmk_mod⟩
    have hmk_pos : 1 ≤ m * k := Nat.mul_pos hm1 hk1
    have hmk_le : m * k ≤ N := by
      rw [mul_comm]
      exact (Nat.le_div_iff_mul_le hm1).mp hk_div
    refine ⟨⟨m * k, (m, k)⟩, ?_, rfl⟩
    simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_Icc, Nat.mem_divisorsAntidiagonal]
    exact ⟨⟨⟨hmk_pos, hmk_le⟩, hmk_mod⟩, trivial, Nat.pos_iff_ne_zero.mp hmk_pos⟩
  · rintro ⟨n, m, k⟩ _
    rfl

/-- **Coprime Modular Inversion**: if `a : ZMod q` is a unit and `m * k ≡ a (mod q)`, then `m` is
coprime to `q` and `(k : ZMod q) = (m : ZMod q)⁻¹ * a`. -/
theorem coprime_and_eq_inv_mul_of_mul_eq {m k q : ℕ} {a : ZMod q}
    (ha : IsUnit a) (hmk : ((m * k : ℕ) : ZMod q) = a) :
    m.Coprime q ∧ (k : ZMod q) = (m : ZMod q)⁻¹ * a := by
  rw [Nat.cast_mul] at hmk
  have hm_unit : IsUnit (m : ZMod q) := isUnit_of_mul_isUnit_left (hmk.symm ▸ ha)
  refine ⟨(ZMod.isUnit_iff_coprime m q).mp hm_unit, ?_⟩
  rw [← hmk, ← mul_assoc, ZMod.inv_mul_of_unit (m : ZMod q) hm_unit, one_mul]

/-- Exact equivalence for modular division by `m` when `m.Coprime q`. -/
theorem mul_natCast_eq_iff_eq_inv_mul_of_coprime {m k q : ℕ} (hm : m.Coprime q) (a : ZMod q) :
    ((m * k : ℕ) : ZMod q) = a ↔ (k : ZMod q) = (m : ZMod q)⁻¹ * a := by
  have hm_unit : IsUnit (m : ZMod q) := (ZMod.isUnit_iff_coprime m q).mpr hm
  rw [Nat.cast_mul]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rw [← h, ← mul_assoc, ZMod.inv_mul_of_unit (m : ZMod q) hm_unit, one_mul]
  · rw [h, ← mul_assoc, ZMod.coe_mul_inv_eq_one m hm, one_mul]

/-- Full modular hyperbola equivalence at a unit residue class `a : ZMod q`:
`m * k ≡ a (mod q)` holds if and only if `gcd(m, q) = 1` and `k ≡ m⁻¹ * a (mod q)`. -/
theorem mul_natCast_eq_iff_coprime_and_eq_inv_mul {m k q : ℕ} {a : ZMod q} (ha : IsUnit a) :
    ((m * k : ℕ) : ZMod q) = a ↔ m.Coprime q ∧ (k : ZMod q) = (m : ZMod q)⁻¹ * a :=
  ⟨coprime_and_eq_inv_mul_of_mul_eq ha,
    fun ⟨hm, hk⟩ ↦ (mul_natCast_eq_iff_eq_inv_mul_of_coprime hm a).mpr hk⟩

/-- When `IsUnit a` and `¬ m.Coprime q`, the divisor fiber `{k ∈ S | m * k ≡ a (mod q)}` is
empty. -/
theorem filter_mul_eq_empty_of_not_coprime (S : Finset ℕ) {m q : ℕ} {a : ZMod q}
    (ha : IsUnit a) (hm : ¬ m.Coprime q) :
    S.filter (fun k : ℕ ↦ ((m * k : ℕ) : ZMod q) = a) = ∅ :=
  Finset.filter_eq_empty_iff.mpr fun _ _ hmk ↦ hm (coprime_and_eq_inv_mul_of_mul_eq ha hmk).1

/-- When `IsUnit a` and `¬ m.Coprime q`, the inner divisor sum over `m * k ≡ a (mod q)` vanishes
identically. -/
theorem sum_filter_mul_eq_zero_of_not_coprime (g : ℕ → ℝ) (K : ℕ) {m q : ℕ} {a : ZMod q}
    (ha : IsUnit a) (hm : ¬ m.Coprime q) :
    ∑ k ∈ (Finset.Icc 1 K).filter (fun k : ℕ ↦ ((m * k : ℕ) : ZMod q) = a), g k = 0 := by
  rw [filter_mul_eq_empty_of_not_coprime _ ha hm, Finset.sum_empty]

/-- **Coprime-Reduced Progression Hyperbola Identity**: when `a : ZMod q` is a unit, all
non-coprime outer indices `m` vanish and each coprime fiber reduces to the single residue class
`(m : ZMod q)⁻¹ * a`. -/
theorem progressionSum_mul_eq_of_isUnit (f g : ArithmeticFunction ℝ) (N q : ℕ) {a : ZMod q}
    (ha : IsUnit a) :
    progressionSum ⇑(f * g) N q a =
      ∑ m ∈ (Finset.Icc 1 N).filter (·.Coprime q),
        f m * progressionSum g (N / m) q ((m : ZMod q)⁻¹ * a) := by
  rw [progressionSum_mul_eq,
    ← Finset.sum_subset (Finset.filter_subset (·.Coprime q) (Finset.Icc 1 N))]
  · refine Finset.sum_congr rfl fun m hm ↦ ?_
    congr 1
    rw [progressionSum_def]
    refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext k
    simp only [Finset.mem_filter]
    exact and_congr_right fun _ ↦
      mul_natCast_eq_iff_eq_inv_mul_of_coprime (Finset.mem_filter.mp hm).2 a
  · intro m hm hnot
    have hncop : ¬ m.Coprime q := fun hc ↦ hnot (Finset.mem_filter.mpr ⟨hm, hc⟩)
    rw [sum_filter_mul_eq_zero_of_not_coprime g (N / m) ha hncop, mul_zero]

/-- Truncated-support form of `progressionSum_mul_eq_of_isUnit`: if `f m = 0` for all `m > M`,
the outer sum may be replaced by `(Finset.Icc 1 M).filter (·.Coprime q)` for arbitrary `M, N`. -/
theorem progressionSum_mul_eq_sum_le_of_support {f g : ArithmeticFunction ℝ} {N M q : ℕ}
    {a : ZMod q} (ha : IsUnit a) (hf : ∀ m : ℕ, M < m → f m = 0) :
    progressionSum ⇑(f * g) N q a =
      ∑ m ∈ (Finset.Icc 1 M).filter (·.Coprime q),
        f m * progressionSum g (N / m) q ((m : ZMod q)⁻¹ * a) := by
  rw [progressionSum_mul_eq_of_isUnit f g N q ha]
  rcases le_total N M with hNM | hMN
  · refine Finset.sum_subset
      (Finset.filter_subset_filter _ (Finset.Icc_subset_Icc_right hNM)) fun m hm hnot ↦ ?_
    rw [Finset.mem_filter, Finset.mem_Icc] at hm hnot
    have hNm : N < m := lt_of_not_ge fun hle ↦ hnot ⟨⟨hm.1.1, hle⟩, hm.2⟩
    rw [Nat.div_eq_of_lt hNm, progressionSum_zero_bound, mul_zero]
  · refine (Finset.sum_subset
      (Finset.filter_subset_filter _ (Finset.Icc_subset_Icc_right hMN)) fun m hm hnot ↦ ?_).symm
    rw [Finset.mem_filter, Finset.mem_Icc] at hm hnot
    rw [hf m (lt_of_not_ge fun hle ↦ hnot ⟨⟨hm.1.1, hle⟩, hm.2⟩), zero_mul]

/-! ### 2. Exact Congruence Lattice Counting and Unweighted Type I Equidistribution -/

private lemma nat_floor_div_eq_floor_div {x : ℝ} (hx : 0 ≤ x) (m : ℕ) :
    ⌊x⌋₊ / m = ⌊x / (m : ℝ)⌋₊ := by
  rcases eq_or_ne m 0 with rfl | hm0
  · simp
  have hm_pos : 0 < m := Nat.pos_of_ne_zero hm0
  have hm_rpos : (0 : ℝ) < m := Nat.cast_pos.mpr hm_pos
  apply le_antisymm
  · rw [Nat.le_floor_iff (div_nonneg hx hm_rpos.le), le_div_iff₀ hm_rpos, ← Nat.cast_mul]
    exact (Nat.le_floor_iff hx).mp (Nat.div_mul_le_self ⌊x⌋₊ m)
  · rw [Nat.le_div_iff_mul_le hm_pos, Nat.le_floor_iff hx, Nat.cast_mul, ← le_div_iff₀ hm_rpos]
    exact Nat.floor_le (div_nonneg hx hm_rpos.le)

private lemma abs_sum_mul_sub_le {S : Finset ℕ} (w A B : ℕ → ℝ) {C : ℝ}
    (hC : ∀ m ∈ S, |A m - B m| ≤ C) :
    |∑ m ∈ S, w m * A m - ∑ m ∈ S, w m * B m| ≤ C * ∑ m ∈ S, |w m| := by
  rw [← Finset.sum_sub_distrib, Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun m hm ↦ ?_)
  rw [← mul_sub, abs_mul, mul_comm C |w m|]
  exact mul_le_mul_of_nonneg_left (hC m hm) (abs_nonneg (w m))

private def posRep (q : ℕ) (c : ZMod q) : ℕ := (c - 1).val + 1

private lemma posRep_ge_one (q : ℕ) (c : ZMod q) : 1 ≤ posRep q c :=
  Nat.succ_le_succ (Nat.zero_le _)

private lemma posRep_le (q : ℕ) [NeZero q] (c : ZMod q) : posRep q c ≤ q :=
  Nat.succ_le_of_lt (ZMod.val_lt (c - 1))

private lemma natCast_posRep (q : ℕ) [NeZero q] (c : ZMod q) :
    ((posRep q c : ℕ) : ZMod q) = c := by
  rw [posRep, Nat.cast_add, Nat.cast_one, ZMod.natCast_zmod_val, sub_add_cancel]

private lemma zmod_eq_iff_mod_eq_posRep {q k : ℕ} [NeZero q] (hk : 1 ≤ k) (c : ZMod q) :
    (k : ZMod q) = c ↔ (k - 1) % q + 1 = posRep q c := by
  have hk_eq : k = (k - 1) / q * q + ((k - 1) % q + 1) := by
    have hdiv : (k - 1) / q * q + (k - 1) % q = k - 1 := by rw [mul_comm, Nat.div_add_mod]
    omega
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hsub : ((k - 1 : ℕ) : ZMod q) = c - 1 := by rw [Nat.cast_sub hk, Nat.cast_one, h]
    have hval : ((k - 1 : ℕ) : ZMod q).val = (c - 1).val := congrArg ZMod.val hsub
    rw [ZMod.val_natCast] at hval
    rw [posRep, hval]
  · rw [hk_eq, h, Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, mul_zero, zero_add,
      natCast_posRep]

private lemma filter_Icc_zmod_eq_image (N q : ℕ) [NeZero q] (c : ZMod q) :
    (Finset.Icc 1 N).filter (fun k : ℕ ↦ (k : ZMod q) = c) =
      (Finset.range (N / q + if posRep q c ≤ N % q then 1 else 0)).image
        (fun j : ℕ ↦ j * q + posRep q c) := by
  have hq : 0 < q := NeZero.pos q
  have hr1 : 1 ≤ posRep q c := posRep_ge_one q c
  have hrq : posRep q c ≤ q := posRep_le q c
  have hN_eq : N / q * q + N % q = N := by rw [mul_comm, Nat.div_add_mod]
  ext k
  simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
  refine ⟨fun ⟨⟨hk1, hkN⟩, hkc⟩ ↦ ?_, fun ⟨j, hj, hjk⟩ ↦ ?_⟩
  · have hrem : (k - 1) % q + 1 = posRep q c := (zmod_eq_iff_mod_eq_posRep hk1 c).mp hkc
    have hk_div : (k - 1) / q * q + (k - 1) % q = k - 1 := by rw [mul_comm, Nat.div_add_mod]
    refine ⟨(k - 1) / q, ?_, by omega⟩
    split_ifs with hcmp
    · by_contra hge
      have hjb : N / q + 1 ≤ (k - 1) / q := Nat.not_lt.mp hge
      have hmul : N / q * q + q ≤ (k - 1) / q * q := by
        rw [← Nat.succ_mul]
        exact Nat.mul_le_mul_right q hjb
      have hlt_rem : N % q < q := Nat.mod_lt N hq
      omega
    · by_contra hge
      have hmul : N / q * q ≤ (k - 1) / q * q := Nat.mul_le_mul_right q (Nat.not_lt.mp hge)
      omega
  · subst hjk
    have hk1 : 1 ≤ j * q + posRep q c := by omega
    have hkN : j * q + posRep q c ≤ N := by
      split_ifs at hj with hcmp
      · rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hjlt | rfl
        · have hmul : j * q + q ≤ N / q * q := by
            rw [← Nat.succ_mul]
            exact Nat.mul_le_mul_right q hjlt
          omega
        · omega
      · rw [add_zero] at hj
        have hmul : j * q + q ≤ N / q * q := by
          rw [← Nat.succ_mul]
          exact Nat.mul_le_mul_right q hj
        omega
    refine ⟨⟨hk1, hkN⟩, ?_⟩
    rw [Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, mul_zero, zero_add, natCast_posRep]

/-- **Exact Interval Congruence Count**: for any `N : ℕ`, modulus `q` (`[NeZero q]`), and class
`c : ZMod q`, the count of `1 ≤ k ≤ N` with `(k : ZMod q) = c` equals `N / q` plus `1` if and only
if `(c - 1).val + 1 ≤ N % q`. -/
theorem card_filter_Icc_zmod_eq (N q : ℕ) [NeZero q] (c : ZMod q) :
    ((Finset.Icc 1 N).filter (fun k : ℕ ↦ (k : ZMod q) = c)).card =
      N / q + if (c - 1).val + 1 ≤ N % q then 1 else 0 := by
  have hinj : Function.Injective (fun j : ℕ ↦ j * q + posRep q c) := fun _ _ h ↦
    Nat.eq_of_mul_eq_mul_right (NeZero.pos q) (Nat.add_right_cancel h)
  rw [filter_Icc_zmod_eq_image, Finset.card_image_of_injective _ hinj, Finset.card_range, posRep]

/-- **Uniform Interval Congruence Lattice Bound**: for `1 ≤ q`, `0 ≤ Y`, and any residue class
`c : ZMod q`, the number of integers `1 ≤ k ≤ ⌊Y⌋₊` congruent to `c (mod q)` differs from `Y / q`
by at most `1`. -/
theorem abs_card_filter_Icc_zmod_sub_div_le (Y : ℝ) (q : ℕ) (c : ZMod q)
    (hq : 1 ≤ q) (hY : 0 ≤ Y) :
    |(((Finset.Icc 1 ⌊Y⌋₊).filter (fun k : ℕ ↦ (k : ZMod q) = c)).card : ℝ) - Y / (q : ℝ)| ≤ 1 := by
  have hnz : NeZero q := ⟨Nat.ne_of_gt hq⟩
  have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr hq
  rw [card_filter_Icc_zmod_eq]
  set B : ℕ := ⌊Y⌋₊ / q
  set δ : ℕ := if (c - 1).val + 1 ≤ ⌊Y⌋₊ % q then 1 else 0
  have hδ_le : δ ≤ 1 := by
    dsimp only [δ]
    split_ifs
    · exact le_rfl
    · exact Nat.zero_le 1
  have hcard_lo : (B : ℝ) ≤ ((B + δ : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_right B δ
  have hcard_hi : ((B + δ : ℕ) : ℝ) ≤ (B : ℝ) + 1 := by
    exact_mod_cast Nat.add_le_add_left hδ_le B
  have hBq_le : (B : ℝ) * (q : ℝ) ≤ Y :=
    ((Nat.cast_mul B q).symm.trans_le (Nat.cast_le.mpr (Nat.div_mul_le_self ⌊Y⌋₊ q))).trans
      (Nat.floor_le hY)
  have hdiv_lo : (B : ℝ) ≤ Y / (q : ℝ) := (le_div_iff₀ hq_pos).mpr hBq_le
  have hN_lt : ⌊Y⌋₊ + 1 ≤ (B + 1) * q := by
    have hdiv : q * B + ⌊Y⌋₊ % q = ⌊Y⌋₊ := Nat.div_add_mod ⌊Y⌋₊ q
    have hmod : ⌊Y⌋₊ % q < q := Nat.mod_lt ⌊Y⌋₊ hq
    have hmul : (B + 1) * q = q * B + q := by ring
    omega
  have hY_lt : Y ≤ ((B : ℝ) + 1) * (q : ℝ) := by
    calc
      Y ≤ (⌊Y⌋₊ : ℝ) + 1 := (Nat.lt_floor_add_one Y).le
      _ = ((⌊Y⌋₊ + 1 : ℕ) : ℝ) := (Nat.cast_add_one ⌊Y⌋₊).symm
      _ ≤ (((B + 1) * q : ℕ) : ℝ) := by exact_mod_cast hN_lt
      _ = ((B : ℝ) + 1) * (q : ℝ) := by
        push_cast
        ring
  have hdiv_hi : Y / (q : ℝ) ≤ (B : ℝ) + 1 := (div_le_iff₀ hq_pos).mpr hY_lt
  rw [abs_le]
  exact ⟨by linarith, by linarith⟩

private lemma ite_zero_one_le_one (p : Prop) [Decidable p] :
    ((if p then 1 else 0 : ℕ) : ℝ) ≤ 1 := by
  split_ifs
  · norm_num
  · norm_num

/-- Pairwise residue-class count comparison: for `1 ≤ q` and any two residue classes
`c₁, c₂ : ZMod q`, the progression counts up to `N` differ by at most `1`. -/
theorem abs_card_filter_Icc_zmod_sub_card_le (N q : ℕ) (c₁ c₂ : ZMod q) (hq : 1 ≤ q) :
    |(((Finset.Icc 1 N).filter (fun k : ℕ ↦ (k : ZMod q) = c₁)).card : ℝ) -
      (((Finset.Icc 1 N).filter (fun k : ℕ ↦ (k : ZMod q) = c₂)).card : ℝ)| ≤ 1 := by
  have hnz : NeZero q := ⟨Nat.ne_of_gt hq⟩
  rw [card_filter_Icc_zmod_eq, card_filter_Icc_zmod_eq, Nat.cast_add, Nat.cast_add, abs_le]
  have h₁ := ite_zero_one_le_one ((c₁ - 1).val + 1 ≤ N % q)
  have h₂ := ite_zero_one_le_one ((c₂ - 1).val + 1 ≤ N % q)
  have h₁_nn : (0 : ℝ) ≤ (if (c₁ - 1).val + 1 ≤ N % q then 1 else 0 : ℕ) := Nat.cast_nonneg _
  have h₂_nn : (0 : ℝ) ≤ (if (c₂ - 1).val + 1 ≤ N % q then 1 else 0 : ℕ) := Nat.cast_nonneg _
  exact ⟨by linarith, by linarith⟩

/-- **Unweighted Type I Progression Sum**:
`∑_{1 ≤ m ≤ M, gcd(m, q) = 1} α(m) * #{1 ≤ k ≤ ⌊x / m⌋₊ : k ≡ m⁻¹ a (mod q)}` (Davenport Ch. 28). -/
noncomputable def typeIUnweightedProg (α : ℕ → ℝ) (x : ℝ) (M q : ℕ) (a : ZMod q) : ℝ :=
  ∑ m ∈ (Finset.Icc 1 M).filter (·.Coprime q),
    α m * (((Finset.Icc 1 ⌊x / (m : ℝ)⌋₊).filter
      (fun k : ℕ ↦ (k : ZMod q) = (m : ZMod q)⁻¹ * a)).card : ℝ)

/-- Definitional unfolding of `typeIUnweightedProg`. -/
lemma typeIUnweightedProg_def (α : ℕ → ℝ) (x : ℝ) (M q : ℕ) (a : ZMod q) :
    typeIUnweightedProg α x M q a =
      ∑ m ∈ (Finset.Icc 1 M).filter (·.Coprime q),
        α m * (((Finset.Icc 1 ⌊x / (m : ℝ)⌋₊).filter
          (fun k : ℕ ↦ (k : ZMod q) = (m : ZMod q)⁻¹ * a)).card : ℝ) := rfl

/-- `typeIUnweightedProg` vanishes for the zero coefficient sequence. -/
@[simp]
lemma typeIUnweightedProg_zero_weight (x : ℝ) (M q : ℕ) (a : ZMod q) :
    typeIUnweightedProg (0 : ℕ → ℝ) x M q a = 0 := by simp [typeIUnweightedProg_def]

/-- `typeIUnweightedProg` vanishes when the cutoff `M` is `0`. -/
@[simp]
lemma typeIUnweightedProg_zero_cutoff (α : ℕ → ℝ) (x : ℝ) (q : ℕ) (a : ZMod q) :
    typeIUnweightedProg α x 0 q a = 0 := by simp [typeIUnweightedProg_def]

private lemma progressionSum_zeta_eq_card {x : ℝ} (hx : 0 ≤ x) (m q : ℕ) (c : ZMod q) :
    progressionSum ⇑(ArithmeticFunction.zeta : ArithmeticFunction ℝ) (⌊x⌋₊ / m) q c =
      (((Finset.Icc 1 ⌊x / (m : ℝ)⌋₊).filter (fun k : ℕ ↦ (k : ZMod q) = c)).card : ℝ) := by
  rw [nat_floor_div_eq_floor_div hx m, progressionSum_def, Finset.card_eq_sum_ones, Nat.cast_sum,
    Nat.cast_one]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hk0 : k ≠ 0 := Nat.ne_of_gt (Finset.mem_Icc.mp (Finset.mem_filter.mp hk).1).1
  rw [ArithmeticFunction.natCoe_apply, ArithmeticFunction.zeta_apply_ne hk0, Nat.cast_one]

/-- Full-range bridge between Dirichlet convolution `f * ζ` in a unit residue class and
`typeIUnweightedProg` at `M = ⌊x⌋₊`. -/
theorem progressionSum_mul_zeta_eq_typeIUnweightedProg_floor (f : ArithmeticFunction ℝ) {x : ℝ}
    {q : ℕ} {a : ZMod q} (hx : 0 ≤ x) (ha : IsUnit a) :
    progressionSum ⇑(f * (ArithmeticFunction.zeta : ArithmeticFunction ℝ)) ⌊x⌋₊ q a =
      typeIUnweightedProg f x ⌊x⌋₊ q a := by
  rw [progressionSum_mul_eq_of_isUnit f _ ⌊x⌋₊ q ha, typeIUnweightedProg_def]
  exact Finset.sum_congr rfl fun m _ ↦ congrArg (f m * ·) (progressionSum_zeta_eq_card hx m q _)

/-- Truncated-support bridge between Dirichlet convolution `f * ζ` in a unit residue class and
`typeIUnweightedProg` whenever `f` is supported on `[1, M]`. -/
theorem progressionSum_mul_zeta_eq_typeIUnweightedProg {f : ArithmeticFunction ℝ} {x : ℝ}
    {M q : ℕ} {a : ZMod q} (hx : 0 ≤ x) (ha : IsUnit a) (hf : ∀ m : ℕ, M < m → f m = 0) :
    progressionSum ⇑(f * (ArithmeticFunction.zeta : ArithmeticFunction ℝ)) ⌊x⌋₊ q a =
      typeIUnweightedProg f x M q a := by
  rw [progressionSum_mul_eq_sum_le_of_support ha hf, typeIUnweightedProg_def]
  exact Finset.sum_congr rfl fun m _ ↦ congrArg (f m * ·) (progressionSum_zeta_eq_card hx m q _)

/-- **Unconditional Unweighted Type I Progression Equidistribution**: for `1 ≤ q`, `0 ≤ x`, and
any residue class `a : ZMod q`, `typeIUnweightedProg α x M q a` approximates
`(x / q) * ∑_{1 ≤ m ≤ M, gcd(m, q) = 1} α(m) / m` within `∑_{1 ≤ m ≤ M, gcd(m, q) = 1} |α(m)|`,
with zero $L$-function input. -/
theorem abs_typeIUnweightedProg_sub_main_le (α : ℕ → ℝ) (x : ℝ) (M q : ℕ) (a : ZMod q)
    (hq : 1 ≤ q) (hx : 0 ≤ x) :
    |typeIUnweightedProg α x M q a -
      (x / (q : ℝ)) * ∑ m ∈ (Finset.Icc 1 M).filter (·.Coprime q), α m / (m : ℝ)| ≤
      ∑ m ∈ (Finset.Icc 1 M).filter (·.Coprime q), |α m| := by
  have hmain :
      (x / (q : ℝ)) * ∑ m ∈ (Finset.Icc 1 M).filter (·.Coprime q), α m / (m : ℝ) =
        ∑ m ∈ (Finset.Icc 1 M).filter (·.Coprime q), α m * ((x / (m : ℝ)) / (q : ℝ)) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun m _ ↦ by ring
  rw [typeIUnweightedProg_def, hmain, ← one_mul (∑ m ∈ _, |α m|)]
  exact abs_sum_mul_sub_le α _ _ fun m _ ↦
    abs_card_filter_Icc_zmod_sub_div_le (x / (m : ℝ)) q ((m : ZMod q)⁻¹ * a) hq
      (div_nonneg hx (Nat.cast_nonneg m))

/-- Sharp pairwise residue-class independence of `typeIUnweightedProg`: for `1 ≤ q` and any
`a₁, a₂ : ZMod q`, their difference is bounded by `∑_{m ≤ M, (m, q) = 1} |α(m)|`. -/
theorem abs_typeIUnweightedProg_sub_le (α : ℕ → ℝ) (x : ℝ) (M q : ℕ) (a₁ a₂ : ZMod q)
    (hq : 1 ≤ q) :
    |typeIUnweightedProg α x M q a₁ - typeIUnweightedProg α x M q a₂| ≤
      ∑ m ∈ (Finset.Icc 1 M).filter (·.Coprime q), |α m| := by
  rw [typeIUnweightedProg_def, typeIUnweightedProg_def, ← one_mul (∑ m ∈ _, |α m|)]
  exact abs_sum_mul_sub_le α _ _ fun m _ ↦
    abs_card_filter_Icc_zmod_sub_card_le ⌊x / (m : ℝ)⌋₊ q
      ((m : ZMod q)⁻¹ * a₁) ((m : ZMod q)⁻¹ * a₂) hq

/-- Residue-class comparison up to `2 * ∑_{m ≤ M, (m, q) = 1} |α(m)|` via the main term. -/
theorem abs_typeIUnweightedProg_sub_le_two_mul (α : ℕ → ℝ) (x : ℝ) (M q : ℕ) (a₁ a₂ : ZMod q)
    (hq : 1 ≤ q) :
    |typeIUnweightedProg α x M q a₁ - typeIUnweightedProg α x M q a₂| ≤
      2 * ∑ m ∈ (Finset.Icc 1 M).filter (·.Coprime q), |α m| := by
  have hsum_nn : 0 ≤ ∑ m ∈ (Finset.Icc 1 M).filter (·.Coprime q), |α m| :=
    Finset.sum_nonneg fun m _ ↦ abs_nonneg (α m)
  linarith [abs_typeIUnweightedProg_sub_le α x M q a₁ a₂ hq]

/-- Discrepancy of `typeIUnweightedProg α x M q a` from its `(ZMod q)ˣ`-average `coprimeAvg` is
bounded by `∑_{m ≤ M, (m, q) = 1} |α(m)|`. -/
theorem abs_typeIUnweightedProg_sub_coprimeAvg_le (α : ℕ → ℝ) (x : ℝ) (M q : ℕ) [NeZero q]
    (a : ZMod q) :
    |typeIUnweightedProg α x M q a - coprimeAvg q (typeIUnweightedProg α x M q)| ≤
      ∑ m ∈ (Finset.Icc 1 M).filter (·.Coprime q), |α m| :=
  abs_sub_coprimeAvg_le q (typeIUnweightedProg α x M q) a fun u ↦
    abs_typeIUnweightedProg_sub_le α x M q a (u : ZMod q) (NeZero.pos q)

/-- Convolution form of unconditional Type I equidistribution for `f * ζ` in a coprime residue
class `IsUnit a`. -/
theorem abs_progressionSum_mul_zeta_sub_main_le {f : ArithmeticFunction ℝ} {x : ℝ} {M q : ℕ}
    {a : ZMod q} (hq : 1 ≤ q) (hx : 0 ≤ x) (ha : IsUnit a) (hf : ∀ m : ℕ, M < m → f m = 0) :
    |progressionSum ⇑(f * (ArithmeticFunction.zeta : ArithmeticFunction ℝ)) ⌊x⌋₊ q a -
      (x / (q : ℝ)) * ∑ m ∈ (Finset.Icc 1 M).filter (·.Coprime q), f m / (m : ℝ)| ≤
      ∑ m ∈ (Finset.Icc 1 M).filter (·.Coprime q), |f m| := by
  rw [progressionSum_mul_zeta_eq_typeIUnweightedProg hx ha hf]
  exact abs_typeIUnweightedProg_sub_main_le f x M q a hq hx

/-! ### 3. Logarithmic Progression Sums and Vaughan's Logarithmic Type I Bound -/

/-- Logarithmic progression sum `∑_{1 ≤ k ≤ ⌊Y⌋₊, k ≡ c (mod q)} log k`. -/
noncomputable def logProgressionSum (Y : ℝ) (q : ℕ) (c : ZMod q) : ℝ :=
  ∑ k ∈ (Finset.Icc 1 ⌊Y⌋₊).filter (fun k : ℕ ↦ (k : ZMod q) = c), Real.log (k : ℝ)

/-- Definitional unfolding of `logProgressionSum`. -/
lemma logProgressionSum_def (Y : ℝ) (q : ℕ) (c : ZMod q) :
    logProgressionSum Y q c =
      ∑ k ∈ (Finset.Icc 1 ⌊Y⌋₊).filter (fun k : ℕ ↦ (k : ZMod q) = c), Real.log (k : ℝ) := rfl

/-- `logProgressionSum` expresses `progressionSum` of `k ↦ Real.log k` up to `⌊Y⌋₊`. -/
lemma logProgressionSum_eq_progressionSum (Y : ℝ) (q : ℕ) (c : ZMod q) :
    logProgressionSum Y q c = progressionSum (fun k : ℕ ↦ Real.log (k : ℝ)) ⌊Y⌋₊ q c := rfl

/-- When `Y < 1`, `logProgressionSum Y q c = 0` (since `⌊Y⌋₊ = 0` for `Y < 1`). -/
@[simp]
lemma logProgressionSum_of_lt_one {Y : ℝ} (hY : Y < 1) (q : ℕ) (c : ZMod q) :
    logProgressionSum Y q c = 0 := by
  rw [logProgressionSum_def, Nat.floor_eq_zero.mpr hY]
  simp

/-- `logProgressionSum` is everywhere nonnegative. -/
lemma logProgressionSum_nonneg (Y : ℝ) (q : ℕ) (c : ZMod q) :
    0 ≤ logProgressionSum Y q c :=
  Finset.sum_nonneg fun _ hk ↦
    Real.log_nonneg (Nat.one_le_cast.mpr (Finset.mem_Icc.mp (Finset.mem_filter.mp hk).1).1)

private lemma logProgressionSum_eq_range_sum (Y : ℝ) (q : ℕ) [NeZero q] (c : ZMod q) :
    logProgressionSum Y q c =
      (∑ j ∈ Finset.range (⌊Y⌋₊ / q), Real.log ((j * q + posRep q c : ℕ) : ℝ)) +
        if posRep q c ≤ ⌊Y⌋₊ % q then Real.log ((⌊Y⌋₊ / q * q + posRep q c : ℕ) : ℝ) else 0 := by
  have hinj : Function.Injective (fun j : ℕ ↦ j * q + posRep q c) := fun _ _ h ↦
    Nat.eq_of_mul_eq_mul_right (NeZero.pos q) (Nat.add_right_cancel h)
  rw [logProgressionSum_def, filter_Icc_zmod_eq_image, Finset.sum_image fun _ _ _ _ h ↦ hinj h]
  split_ifs
  · rw [Finset.sum_range_succ]
  · rw [add_zero, add_zero]

private lemma sum_range_log_block_sub_le (B q r₁ r₂ : ℕ)
    (hr₁_hi : r₁ ≤ q) (hr₂_lo : 1 ≤ r₂) :
    ∑ j ∈ Finset.range B, (Real.log ((j * q + r₁ : ℕ) : ℝ) - Real.log ((j * q + r₂ : ℕ) : ℝ)) ≤
      if B = 0 then 0 else Real.log ((B * q : ℕ) : ℝ) := by
  rcases eq_or_ne q 0 with rfl | hq0
  · simp only [Nat.le_zero] at hr₁_hi
    subst hr₁_hi
    simp only [mul_zero, zero_add, Nat.cast_zero, Real.log_zero, zero_sub]
    split_ifs with hB0
    · subst hB0
      simp
    · rw [Finset.sum_neg_distrib, neg_nonpos]
      exact Finset.sum_nonneg fun _ _ ↦ Real.log_nonneg (Nat.one_le_cast.mpr hr₂_lo)
  have hq1 : 1 ≤ q := Nat.pos_of_ne_zero hq0
  have hr₁_lo_or : r₁ = 0 ∨ 1 ≤ r₁ := Nat.eq_zero_or_pos r₁
  induction B with
  | zero => simp
  | succ b ih =>
    rw [ite_eq_right (Nat.succ_ne_zero b), Finset.sum_range_succ]
    rcases eq_or_ne b 0 with rfl | hb0
    · simp only [Finset.range_zero, Finset.sum_empty, zero_add, zero_mul, one_mul]
      have h2_nn : 0 ≤ Real.log (r₂ : ℝ) := Real.log_nonneg (Nat.one_le_cast.mpr hr₂_lo)
      have h1_le : Real.log (r₁ : ℝ) ≤ Real.log (q : ℝ) := by
        rcases hr₁_lo_or with rfl | hr₁_pos
        · simp only [Nat.cast_zero, Real.log_zero]
          exact Real.log_nonneg (Nat.one_le_cast.mpr hq1)
        · exact Real.log_le_log (Nat.cast_pos.mpr hr₁_pos) (Nat.cast_le.mpr hr₁_hi)
      linarith
    · rw [ite_eq_right hb0] at ih
      have hb_pos : 0 < b * q := Nat.mul_pos (Nat.pos_of_ne_zero hb0) hq1
      have hlo : Real.log ((b * q : ℕ) : ℝ) ≤ Real.log ((b * q + r₂ : ℕ) : ℝ) :=
        Real.log_le_log (Nat.cast_pos.mpr hb_pos) (Nat.cast_le.mpr (Nat.le_add_right _ _))
      have hhi : Real.log ((b * q + r₁ : ℕ) : ℝ) ≤ Real.log (((b + 1) * q : ℕ) : ℝ) := by
        have hpos : 0 < b * q + r₁ := Nat.add_pos_left hb_pos r₁
        have hle : b * q + r₁ ≤ (b + 1) * q :=
          (Nat.add_le_add_left hr₁_hi (b * q)).trans_eq (Nat.succ_mul b q).symm
        exact Real.log_le_log (Nat.cast_pos.mpr hpos) (Nat.cast_le.mpr hle)
      linarith

private lemma logProgressionSum_sub_le_two_mul_log_max (Y : ℝ) (q : ℕ) (c₁ c₂ : ZMod q)
    (hq : 1 ≤ q) (hY : 0 ≤ Y) :
    logProgressionSum Y q c₁ - logProgressionSum Y q c₂ ≤ 2 * Real.log (max Y 1) := by
  have hnz : NeZero q := ⟨Nat.ne_of_gt hq⟩
  have hlog_max_nn : 0 ≤ Real.log (max Y 1) := Real.log_nonneg (le_max_right Y 1)
  rw [logProgressionSum_eq_range_sum Y q c₁, logProgressionSum_eq_range_sum Y q c₂]
  set B : ℕ := ⌊Y⌋₊ / q
  have hfull :
      (∑ j ∈ Finset.range B, Real.log ((j * q + posRep q c₁ : ℕ) : ℝ)) -
        (∑ j ∈ Finset.range B, Real.log ((j * q + posRep q c₂ : ℕ) : ℝ)) ≤
        Real.log (max Y 1) := by
    rw [← Finset.sum_sub_distrib]
    refine (sum_range_log_block_sub_le B q (posRep q c₁) (posRep q c₂)
      (posRep_le q c₁) (posRep_ge_one q c₂)).trans ?_
    split_ifs with hB0
    · exact hlog_max_nn
    · have hBq_pos : 0 < B * q := Nat.mul_pos (Nat.pos_of_ne_zero hB0) hq
      have hBq_le : ((B * q : ℕ) : ℝ) ≤ max Y 1 :=
        ((Nat.cast_le.mpr (Nat.div_mul_le_self ⌊Y⌋₊ q)).trans (Nat.floor_le hY)).trans
          (le_max_left Y 1)
      exact Real.log_le_log (Nat.cast_pos.mpr hBq_pos) hBq_le
  have htail₁ :
      (if posRep q c₁ ≤ ⌊Y⌋₊ % q then Real.log ((B * q + posRep q c₁ : ℕ) : ℝ) else 0) ≤
        Real.log (max Y 1) := by
    split_ifs with hcmp₁
    · have hpos₁ : 0 < B * q + posRep q c₁ :=
        Nat.add_pos_right (B * q) (posRep_ge_one q c₁)
      have hle_N : B * q + posRep q c₁ ≤ ⌊Y⌋₊ := by
        have hdiv : B * q + ⌊Y⌋₊ % q = ⌊Y⌋₊ := by
          rw [mul_comm, Nat.div_add_mod ⌊Y⌋₊ q]
        omega
      have hle_max : ((B * q + posRep q c₁ : ℕ) : ℝ) ≤ max Y 1 :=
        ((Nat.cast_le.mpr hle_N).trans (Nat.floor_le hY)).trans (le_max_left Y 1)
      exact Real.log_le_log (Nat.cast_pos.mpr hpos₁) hle_max
    · exact hlog_max_nn
  have htail₂ :
      0 ≤ if posRep q c₂ ≤ ⌊Y⌋₊ % q then Real.log ((B * q + posRep q c₂ : ℕ) : ℝ) else 0 := by
    split_ifs
    · exact Real.log_nonneg
        (Nat.one_le_cast.mpr ((posRep_ge_one q c₂).trans (Nat.le_add_left _ _)))
    · exact le_rfl
  linarith

/-- Sharp consecutive-block comparison for `logProgressionSum` across any two residue classes:
`|logProgressionSum Y q c₁ - logProgressionSum Y q c₂| ≤ 2 * Real.log (max Y 1)`. -/
theorem abs_logProgressionSum_sub_le_two_mul_log_max (Y : ℝ) (q : ℕ) (c₁ c₂ : ZMod q)
    (hq : 1 ≤ q) (hY : 0 ≤ Y) :
    |logProgressionSum Y q c₁ - logProgressionSum Y q c₂| ≤ 2 * Real.log (max Y 1) :=
  abs_sub_le_iff.mpr ⟨logProgressionSum_sub_le_two_mul_log_max Y q c₁ c₂ hq hY,
    logProgressionSum_sub_le_two_mul_log_max Y q c₂ c₁ hq hY⟩

/-- **Logarithmic Residue-Class Comparison**: for `1 ≤ q`, `0 ≤ Y`, and any residue classes
`c₁, c₂ : ZMod q`,
`|logProgressionSum Y q c₁ - logProgressionSum Y q c₂| ≤ Real.log (max Y 1) + Real.log (Y + q)`. -/
theorem abs_logProgressionSum_sub_le_log_max_add_log (Y : ℝ) (q : ℕ) (c₁ c₂ : ZMod q)
    (hq : 1 ≤ q) (hY : 0 ≤ Y) :
    |logProgressionSum Y q c₁ - logProgressionSum Y q c₂| ≤
      Real.log (max Y 1) + Real.log (Y + (q : ℝ)) := by
  have hq_r : (1 : ℝ) ≤ q := Nat.one_le_cast.mpr hq
  have hlog_le : Real.log (max Y 1) ≤ Real.log (Y + (q : ℝ)) :=
    Real.log_le_log (zero_lt_one.trans_le (le_max_right Y 1)) (max_le (by linarith) (by linarith))
  linarith [abs_logProgressionSum_sub_le_two_mul_log_max Y q c₁ c₂ hq hY]

/-- Uniform `2 * Real.log (Y + q + 2)` bound for the difference of `logProgressionSum` across any
two residue classes `c₁, c₂ : ZMod q`. -/
theorem abs_logProgressionSum_sub_le (Y : ℝ) (q : ℕ) (c₁ c₂ : ZMod q)
    (hq : 1 ≤ q) (hY : 0 ≤ Y) :
    |logProgressionSum Y q c₁ - logProgressionSum Y q c₂| ≤ 2 * Real.log (Y + (q : ℝ) + 2) := by
  have hq_r : (1 : ℝ) ≤ q := Nat.one_le_cast.mpr hq
  have hlog_max : Real.log (max Y 1) ≤ Real.log (Y + (q : ℝ) + 2) :=
    Real.log_le_log (zero_lt_one.trans_le (le_max_right Y 1)) (max_le (by linarith) (by linarith))
  have hlog_Yq : Real.log (Y + (q : ℝ)) ≤ Real.log (Y + (q : ℝ) + 2) :=
    Real.log_le_log (by linarith) (by linarith)
  linarith [abs_logProgressionSum_sub_le_log_max_add_log Y q c₁ c₂ hq hY]

/-- Partition of `∑_{1 ≤ k ≤ ⌊Y⌋₊} log k` across all residue classes `c : ZMod q`. -/
theorem sum_logProgressionSum_eq (Y : ℝ) (q : ℕ) [NeZero q] :
    ∑ c : ZMod q, logProgressionSum Y q c = ∑ k ∈ Finset.Icc 1 ⌊Y⌋₊, Real.log (k : ℝ) :=
  sum_progressionSum_eq_sum_Icc (fun k : ℕ ↦ Real.log (k : ℝ)) ⌊Y⌋₊ q

/-- **Exact Logarithmic Progression-vs-Total Comparison**: for `q ≠ 0`, `0 ≤ Y`, and any residue
class `c : ZMod q`, `logProgressionSum Y q c` approximates `(1 / q) * ∑_{1 ≤ k ≤ ⌊Y⌋₊} log k`
within `2 * Real.log (Y + q + 2)`. -/
theorem abs_logProgressionSum_sub_avg_le (Y : ℝ) (q : ℕ) [NeZero q] (c : ZMod q) (hY : 0 ≤ Y) :
    |logProgressionSum Y q c - (1 / (q : ℝ)) * ∑ k ∈ Finset.Icc 1 ⌊Y⌋₊, Real.log (k : ℝ)| ≤
      2 * Real.log (Y + (q : ℝ) + 2) := by
  have hq1 : 1 ≤ q := NeZero.pos q
  have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr hq1
  rw [← sum_logProgressionSum_eq Y q]
  have hrewrite :
      logProgressionSum Y q c - (1 / (q : ℝ)) * ∑ c' : ZMod q, logProgressionSum Y q c' =
        (1 / (q : ℝ)) * ∑ c' : ZMod q, (logProgressionSum Y q c - logProgressionSum Y q c') := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul,
      mul_sub, ← mul_assoc, one_div, inv_mul_cancel₀ hq_pos.ne', one_mul]
  rw [hrewrite, abs_mul, abs_of_pos (one_div_pos.mpr hq_pos)]
  calc
    1 / (q : ℝ) * |∑ c' : ZMod q, (logProgressionSum Y q c - logProgressionSum Y q c')|
      ≤ 1 / (q : ℝ) * ∑ c' : ZMod q, |logProgressionSum Y q c - logProgressionSum Y q c'| :=
      mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (one_div_nonneg.mpr hq_pos.le)
    _ ≤ 1 / (q : ℝ) * ∑ _c' : ZMod q, (2 * Real.log (Y + (q : ℝ) + 2)) :=
      mul_le_mul_of_nonneg_left
        (Finset.sum_le_sum fun c' _ ↦ abs_logProgressionSum_sub_le Y q c c' hq1 hY)
        (one_div_nonneg.mpr hq_pos.le)
    _ = 2 * Real.log (Y + (q : ℝ) + 2) := by
      rw [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul, ← mul_assoc, one_div,
        inv_mul_cancel₀ hq_pos.ne', one_mul]

/-- **Vaughan's Logarithmic Type I Progression Sum**:
`∑_{1 ≤ m ≤ V, gcd(m, q) = 1} β(m) * logProgressionSum (x / m) q (m⁻¹ * a)`. -/
noncomputable def typeILogProg (β : ℕ → ℝ) (x : ℝ) (V q : ℕ) (a : ZMod q) : ℝ :=
  ∑ m ∈ (Finset.Icc 1 V).filter (·.Coprime q),
    β m * logProgressionSum (x / (m : ℝ)) q ((m : ZMod q)⁻¹ * a)

/-- Definitional unfolding of `typeILogProg`. -/
lemma typeILogProg_def (β : ℕ → ℝ) (x : ℝ) (V q : ℕ) (a : ZMod q) :
    typeILogProg β x V q a =
      ∑ m ∈ (Finset.Icc 1 V).filter (·.Coprime q),
        β m * logProgressionSum (x / (m : ℝ)) q ((m : ZMod q)⁻¹ * a) := rfl

/-- `typeILogProg` vanishes for the zero weight sequence. -/
@[simp]
lemma typeILogProg_zero_weight (x : ℝ) (V q : ℕ) (a : ZMod q) :
    typeILogProg (0 : ℕ → ℝ) x V q a = 0 := by simp [typeILogProg_def]

/-- `typeILogProg` vanishes when the cutoff `V` is `0`. -/
@[simp]
lemma typeILogProg_zero_cutoff (β : ℕ → ℝ) (x : ℝ) (q : ℕ) (a : ZMod q) :
    typeILogProg β x 0 q a = 0 := by simp [typeILogProg_def]

/-- Bridge between Dirichlet convolution `f * ArithmeticFunction.log` in a unit residue class and
`typeILogProg` whenever `f` is supported on `[1, V]`. -/
theorem progressionSum_mul_log_eq_typeILogProg {f : ArithmeticFunction ℝ} {x : ℝ} {V q : ℕ}
    {a : ZMod q} (hx : 0 ≤ x) (ha : IsUnit a) (hf : ∀ m : ℕ, V < m → f m = 0) :
    progressionSum ⇑(f * ArithmeticFunction.log) ⌊x⌋₊ q a = typeILogProg f x V q a := by
  rw [progressionSum_mul_eq_sum_le_of_support ha hf, typeILogProg_def]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [nat_floor_div_eq_floor_div hx m, logProgressionSum_def, progressionSum_def]
  rfl

/-- Exact Möbius–logarithm identity in a coprime progression: at full cutoff `V = ⌊x⌋₊`,
`progressionSum ArithmeticFunction.vonMangoldt ⌊x⌋₊ q a` coincides with
`typeILogProg (fun m ↦ (ArithmeticFunction.moebius m : ℝ)) x ⌊x⌋₊ q a`. -/
theorem progressionSum_vonMangoldt_eq_typeILogProg {x : ℝ} {q : ℕ} {a : ZMod q}
    (hx : 0 ≤ x) (ha : IsUnit a) :
    progressionSum ArithmeticFunction.vonMangoldt ⌊x⌋₊ q a =
      typeILogProg (fun m ↦ (ArithmeticFunction.moebius m : ℝ)) x ⌊x⌋₊ q a := by
  rw [← ArithmeticFunction.moebius_mul_log_eq_vonMangoldt,
    progressionSum_mul_eq_of_isUnit _ _ ⌊x⌋₊ q ha, typeILogProg_def]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [ArithmeticFunction.intCoe_apply, nat_floor_div_eq_floor_div hx m, logProgressionSum_def,
    progressionSum_def]
  rfl

private lemma two_mul_log_div_add_le {x : ℝ} {m q : ℕ} (hx : 0 ≤ x) (hm : 1 ≤ m) (hq : 1 ≤ q) :
    2 * Real.log (x / (m : ℝ) + (q : ℝ) + 2) ≤ 2 * Real.log (x + (q : ℝ) + 2) := by
  have hq_r : (1 : ℝ) ≤ q := Nat.one_le_cast.mpr hq
  have hm_r : (1 : ℝ) ≤ m := Nat.one_le_cast.mpr hm
  have hxm_nn : 0 ≤ x / (m : ℝ) := div_nonneg hx (zero_le_one.trans hm_r)
  have hxm_le : x / (m : ℝ) ≤ x := div_le_self hx hm_r
  exact mul_le_mul_of_nonneg_left (Real.log_le_log (by linarith) (by linarith)) zero_le_two

/-- **Unconditional Logarithmic Type I Progression Bound (Main-Term Form)**: for `q ≠ 0`, `0 ≤ x`,
and any `a : ZMod q`, `typeILogProg β x V q a` approximates
`(1 / q) * ∑_{1 ≤ m ≤ V, gcd(m, q) = 1} β(m) * ∑_{1 ≤ k ≤ ⌊x / m⌋₊} log k` within
`2 * Real.log (x + q + 2) * ∑_{1 ≤ m ≤ V, gcd(m, q) = 1} |β(m)|`. -/
theorem abs_typeILogProg_sub_main_le (β : ℕ → ℝ) (x : ℝ) (V q : ℕ) [NeZero q] (a : ZMod q)
    (hx : 0 ≤ x) :
    |typeILogProg β x V q a -
      (1 / (q : ℝ)) * ∑ m ∈ (Finset.Icc 1 V).filter (·.Coprime q),
        β m * ∑ k ∈ Finset.Icc 1 ⌊x / (m : ℝ)⌋₊, Real.log (k : ℝ)| ≤
      2 * Real.log (x + (q : ℝ) + 2) * ∑ m ∈ (Finset.Icc 1 V).filter (·.Coprime q), |β m| := by
  have hmain :
      (1 / (q : ℝ)) * ∑ m ∈ (Finset.Icc 1 V).filter (·.Coprime q),
        β m * ∑ k ∈ Finset.Icc 1 ⌊x / (m : ℝ)⌋₊, Real.log (k : ℝ) =
        ∑ m ∈ (Finset.Icc 1 V).filter (·.Coprime q),
          β m * ((1 / (q : ℝ)) * ∑ k ∈ Finset.Icc 1 ⌊x / (m : ℝ)⌋₊, Real.log (k : ℝ)) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun m _ ↦ by ring
  rw [typeILogProg_def, hmain]
  refine abs_sum_mul_sub_le β _ _ fun m hm ↦ ?_
  rw [Finset.mem_filter, Finset.mem_Icc] at hm
  exact (abs_logProgressionSum_sub_avg_le (x / (m : ℝ)) q ((m : ZMod q)⁻¹ * a)
    (div_nonneg hx (Nat.cast_nonneg m))).trans (two_mul_log_div_add_le hx hm.1.1 (NeZero.pos q))

/-- **Unconditional Logarithmic Type I Pairwise Class Bound**: for `1 ≤ q`, `0 ≤ x`, and any
residue classes `a₁, a₂ : ZMod q`, `|typeILogProg β x V q a₁ - typeILogProg β x V q a₂|` is
bounded by `2 * Real.log (x + q + 2) * ∑_{1 ≤ m ≤ V, gcd(m, q) = 1} |β(m)|`. -/
theorem abs_typeILogProg_sub_le (β : ℕ → ℝ) (x : ℝ) (V q : ℕ) (a₁ a₂ : ZMod q)
    (hq : 1 ≤ q) (hx : 0 ≤ x) :
    |typeILogProg β x V q a₁ - typeILogProg β x V q a₂| ≤
      2 * Real.log (x + (q : ℝ) + 2) * ∑ m ∈ (Finset.Icc 1 V).filter (·.Coprime q), |β m| := by
  rw [typeILogProg_def, typeILogProg_def]
  refine abs_sum_mul_sub_le β _ _ fun m hm ↦ ?_
  rw [Finset.mem_filter, Finset.mem_Icc] at hm
  exact (abs_logProgressionSum_sub_le (x / (m : ℝ)) q
    ((m : ZMod q)⁻¹ * a₁) ((m : ZMod q)⁻¹ * a₂) hq
    (div_nonneg hx (Nat.cast_nonneg m))).trans (two_mul_log_div_add_le hx hm.1.1 hq)

/-- Discrepancy of `typeILogProg β x V q a` from its `(ZMod q)ˣ`-average `coprimeAvg` is bounded
by `2 * Real.log (x + q + 2) * ∑_{1 ≤ m ≤ V, gcd(m, q) = 1} |β(m)|`. -/
theorem abs_typeILogProg_sub_coprimeAvg_le (β : ℕ → ℝ) (x : ℝ) (V q : ℕ) [NeZero q] (a : ZMod q)
    (hx : 0 ≤ x) :
    |typeILogProg β x V q a - coprimeAvg q (typeILogProg β x V q)| ≤
      2 * Real.log (x + (q : ℝ) + 2) * ∑ m ∈ (Finset.Icc 1 V).filter (·.Coprime q), |β m| :=
  abs_sub_coprimeAvg_le q (typeILogProg β x V q) a fun u ↦
    abs_typeILogProg_sub_le β x V q a (u : ZMod q) (NeZero.pos q) hx

/-- Convolution form of the logarithmic Type I equidistribution bound for `f * log` in a unit
residue class `IsUnit a`. -/
theorem abs_progressionSum_mul_log_sub_main_le (f : ArithmeticFunction ℝ) (x : ℝ) (V q : ℕ)
    [NeZero q] {a : ZMod q} (hx : 0 ≤ x) (ha : IsUnit a) (hf : ∀ m : ℕ, V < m → f m = 0) :
    |progressionSum ⇑(f * ArithmeticFunction.log) ⌊x⌋₊ q a -
      (1 / (q : ℝ)) * ∑ m ∈ (Finset.Icc 1 V).filter (·.Coprime q),
        f m * ∑ k ∈ Finset.Icc 1 ⌊x / (m : ℝ)⌋₊, Real.log (k : ℝ)| ≤
      2 * Real.log (x + (q : ℝ) + 2) * ∑ m ∈ (Finset.Icc 1 V).filter (·.Coprime q), |f m| := by
  rw [progressionSum_mul_log_eq_typeILogProg hx ha hf]
  exact abs_typeILogProg_sub_main_le f x V q a hx

/-- Pairwise coprime-class comparison for `progressionSum ⇑(f * ArithmeticFunction.log) ⌊x⌋₊ q`
between any two unit classes `IsUnit a₁` and `IsUnit a₂`. -/
theorem abs_progressionSum_mul_log_sub_le {f : ArithmeticFunction ℝ} {x : ℝ} {V q : ℕ}
    {a₁ a₂ : ZMod q} (hq : 1 ≤ q) (hx : 0 ≤ x) (ha₁ : IsUnit a₁) (ha₂ : IsUnit a₂)
    (hf : ∀ m : ℕ, V < m → f m = 0) :
    |progressionSum ⇑(f * ArithmeticFunction.log) ⌊x⌋₊ q a₁ -
      progressionSum ⇑(f * ArithmeticFunction.log) ⌊x⌋₊ q a₂| ≤
      2 * Real.log (x + (q : ℝ) + 2) * ∑ m ∈ (Finset.Icc 1 V).filter (·.Coprime q), |f m| := by
  rw [progressionSum_mul_log_eq_typeILogProg hx ha₁ hf,
    progressionSum_mul_log_eq_typeILogProg hx ha₂ hf]
  exact abs_typeILogProg_sub_le f x V q a₁ a₂ hq hx

/-! ### 4. Small-Parameter Sanity Checks, Non-Vacuity Witnesses, and Sharpness Counterexamples -/

private lemma filter_six_three_one :
    (Finset.Icc 1 6).filter (fun n : ℕ ↦ (n : ZMod 3) = 1) = {1, 4} := by decide

private lemma filter_six_three_two :
    (Finset.Icc 1 6).filter (fun n : ℕ ↦ (n : ZMod 3) = 2) = {2, 5} := by decide

private lemma filter_six_three_zero :
    (Finset.Icc 1 6).filter (fun n : ℕ ↦ (n : ZMod 3) = 0) = {3, 6} := by decide

private lemma filter_eight_four_one :
    (Finset.Icc 1 8).filter (fun n : ℕ ↦ (n : ZMod 4) = 1) = {1, 5} := by decide

private lemma filter_eight_four_three :
    (Finset.Icc 1 8).filter (fun n : ℕ ↦ (n : ZMod 4) = 3) = {3, 7} := by decide

private lemma moebius_four : ArithmeticFunction.moebius 4 = 0 :=
  ArithmeticFunction.moebius_eq_zero_of_not_squarefree (by decide : ¬ Squarefree (4 : ℕ))

private lemma vonMangoldt_four : ArithmeticFunction.vonMangoldt 4 = Real.log 2 := by
  rw [(by norm_num : (4 : ℕ) = 2 ^ 2),
    ArithmeticFunction.vonMangoldt_apply_pow (by decide : (2 : ℕ) ≠ 0),
    ArithmeticFunction.vonMangoldt_apply_prime Nat.prime_two, Nat.cast_two]

private lemma prime_three : Nat.Prime 3 := by decide

private lemma prime_five : Nat.Prime 5 := by decide

private lemma prime_seven : Nat.Prime 7 := by decide

/-- Exact evaluation `∑_{1 ≤ n ≤ 6, n ≡ 1 (mod 3)} μ(n) = μ(1) + μ(4) = 1`. -/
theorem progressionSum_moebius_six_three_one :
    progressionSum (fun n ↦ (ArithmeticFunction.moebius n : ℝ)) 6 3 1 = 1 := by
  rw [progressionSum_def, filter_six_three_one, Finset.sum_pair (by decide : (1 : ℕ) ≠ 4),
    ArithmeticFunction.moebius_apply_one, moebius_four]
  norm_num

/-- Exact evaluation `∑_{1 ≤ n ≤ 6, n ≡ 2 (mod 3)} μ(n) = μ(2) + μ(5) = -2`. -/
theorem progressionSum_moebius_six_three_two :
    progressionSum (fun n ↦ (ArithmeticFunction.moebius n : ℝ)) 6 3 2 = -2 := by
  rw [progressionSum_def, filter_six_three_two, Finset.sum_pair (by decide : (2 : ℕ) ≠ 5),
    ArithmeticFunction.moebius_apply_prime Nat.prime_two,
    ArithmeticFunction.moebius_apply_prime prime_five]
  norm_num

/-- Exact evaluation `∑_{1 ≤ n ≤ 6, n ≡ 1 (mod 3)} Λ(n) = Λ(1) + Λ(4) = log 2`. -/
theorem progressionSum_vonMangoldt_six_three_one :
    progressionSum ArithmeticFunction.vonMangoldt 6 3 1 = Real.log 2 := by
  rw [progressionSum_def, filter_six_three_one, Finset.sum_pair (by decide : (1 : ℕ) ≠ 4),
    ArithmeticFunction.vonMangoldt_apply_one, vonMangoldt_four, zero_add]

/-- Exact evaluation `∑_{1 ≤ n ≤ 6, n ≡ 2 (mod 3)} Λ(n) = Λ(2) + Λ(5) = log 2 + log 5`. -/
theorem progressionSum_vonMangoldt_six_three_two :
    progressionSum ArithmeticFunction.vonMangoldt 6 3 2 = Real.log 2 + Real.log 5 := by
  rw [progressionSum_def, filter_six_three_two, Finset.sum_pair (by decide : (2 : ℕ) ≠ 5),
    ArithmeticFunction.vonMangoldt_apply_prime Nat.prime_two,
    ArithmeticFunction.vonMangoldt_apply_prime prime_five, Nat.cast_two]
  norm_num

/-- Exact evaluation of `logProgressionSum 6 3` across all three residue classes modulo `3`:
`log 4`, `log 10`, and `log 18` for `c = 1, 2, 0` respectively. -/
theorem logProgressionSum_six_three_classes :
    logProgressionSum 6 3 1 = Real.log 4 ∧
      logProgressionSum 6 3 2 = Real.log 10 ∧
      logProgressionSum 6 3 0 = Real.log 18 := by
  have hfl : ⌊(6 : ℝ)⌋₊ = 6 := by norm_num
  refine ⟨?_, ?_, ?_⟩
  · rw [logProgressionSum_def, hfl, filter_six_three_one, Finset.sum_pair (by decide : (1 : ℕ) ≠ 4)]
    norm_num
  · rw [logProgressionSum_def, hfl, filter_six_three_two, Finset.sum_pair (by decide : (2 : ℕ) ≠ 5),
      Nat.cast_two, ← Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) (by norm_num : ((5 : ℕ) : ℝ) ≠ 0)]
    norm_num
  · rw [logProgressionSum_def, hfl, filter_six_three_zero,
      Finset.sum_pair (by decide : (3 : ℕ) ≠ 6),
      ← Real.log_mul (by norm_num : ((3 : ℕ) : ℝ) ≠ 0) (by norm_num : ((6 : ℕ) : ℝ) ≠ 0)]
    norm_num

/-- Exact evaluation `∑_{1 ≤ n ≤ 8, n ≡ 1 (mod 4)} μ(n) = μ(1) + μ(5) = 0`. -/
theorem progressionSum_moebius_eight_four_one :
    progressionSum (fun n ↦ (ArithmeticFunction.moebius n : ℝ)) 8 4 1 = 0 := by
  rw [progressionSum_def, filter_eight_four_one, Finset.sum_pair (by decide : (1 : ℕ) ≠ 5),
    ArithmeticFunction.moebius_apply_one, ArithmeticFunction.moebius_apply_prime prime_five]
  norm_num

/-- Exact evaluation `∑_{1 ≤ n ≤ 8, n ≡ 3 (mod 4)} μ(n) = μ(3) + μ(7) = -2`. -/
theorem progressionSum_moebius_eight_four_three :
    progressionSum (fun n ↦ (ArithmeticFunction.moebius n : ℝ)) 8 4 3 = -2 := by
  rw [progressionSum_def, filter_eight_four_three, Finset.sum_pair (by decide : (3 : ℕ) ≠ 7),
    ArithmeticFunction.moebius_apply_prime prime_three,
    ArithmeticFunction.moebius_apply_prime prime_seven]
  norm_num

/-- Exact evaluation `∑_{1 ≤ n ≤ 8, n ≡ 1 (mod 4)} Λ(n) = Λ(1) + Λ(5) = log 5`. -/
theorem progressionSum_vonMangoldt_eight_four_one :
    progressionSum ArithmeticFunction.vonMangoldt 8 4 1 = Real.log 5 := by
  rw [progressionSum_def, filter_eight_four_one, Finset.sum_pair (by decide : (1 : ℕ) ≠ 5),
    ArithmeticFunction.vonMangoldt_apply_one, ArithmeticFunction.vonMangoldt_apply_prime prime_five,
    zero_add]
  norm_num

/-- Exact evaluation `∑_{1 ≤ n ≤ 8, n ≡ 3 (mod 4)} Λ(n) = Λ(3) + Λ(7) = log 3 + log 7`. -/
theorem progressionSum_vonMangoldt_eight_four_three :
    progressionSum ArithmeticFunction.vonMangoldt 8 4 3 = Real.log 3 + Real.log 7 := by
  rw [progressionSum_def, filter_eight_four_three, Finset.sum_pair (by decide : (3 : ℕ) ≠ 7),
    ArithmeticFunction.vonMangoldt_apply_prime prime_three,
    ArithmeticFunction.vonMangoldt_apply_prime prime_seven]
  norm_num

/-- **Sharpness Counterexample 1a**: `2 : ZMod 4` is not a unit in `ZMod 4`. -/
theorem not_isUnit_two_zmod_four : ¬ IsUnit (2 : ZMod 4) := by
  change ¬ IsUnit ((2 : ℕ) : ZMod 4)
  rw [ZMod.isUnit_iff_coprime]
  decide

/-- **Sharpness Counterexample 1b**: every odd natural number `k` satisfies
`2 * k ≡ 2 (mod 4)`, even though `¬ Nat.Coprime 2 4`. -/
theorem two_mul_natCast_zmod_four_of_odd {k : ℕ} (hk : Odd k) :
    ((2 * k : ℕ) : ZMod 4) = 2 := by
  rcases hk with ⟨t, rfl⟩
  have hmul : 2 * (2 * t + 1) = 4 * t + 2 := by ring
  rw [hmul, Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul, zero_add, Nat.cast_two]

/-- **Sharpness Counterexample 1c**: at `q = 4, a = 2` and non-coprime outer index `m = 2`, the
inner divisor fiber `{1 ≤ k ≤ 8 / 2 | 2 * k ≡ 2 (mod 4)} = {1, 3}` has nonzero sum `2`, refuting
`sum_filter_mul_eq_zero_of_not_coprime` when `IsUnit a` is omitted. -/
theorem noncoprime_inner_sum_mod_four_ne_zero :
    ¬ Nat.Coprime 2 4 ∧
      ∑ _k ∈ (Finset.Icc 1 (8 / 2)).filter (fun k : ℕ ↦ ((2 * k : ℕ) : ZMod 4) = 2),
        (1 : ℝ) = 2 := by
  have hfilt :
      (Finset.Icc 1 (8 / 2)).filter (fun k : ℕ ↦ ((2 * k : ℕ) : ZMod 4) = 2) = {1, 3} := by
    decide
  refine ⟨by decide, ?_⟩
  rw [hfilt, Finset.sum_pair (by decide : (1 : ℕ) ≠ 3)]
  norm_num

/-- **Sharpness Counterexample 1d**: at `q = 4, N = 8, a = 2` with `f = μ` and `g = ζ`, the true
progression convolution sum vanishes (`(μ * ζ)(n) = δ_{n, 1}`), whereas restricting the outer
hyperbola index to `m` coprime to `4` gives `1 ≠ 0`, refuting `progressionSum_mul_eq_of_isUnit`
when `¬ IsUnit a`. -/
theorem progressionSum_mul_ne_coprime_sum_mod_four :
    progressionSum
        ⇑((ArithmeticFunction.moebius : ArithmeticFunction ℝ) *
          (ArithmeticFunction.zeta : ArithmeticFunction ℝ)) 8 4 2 = 0 ∧
      (∑ m ∈ (Finset.Icc 1 8).filter (·.Coprime 4),
        (ArithmeticFunction.moebius : ArithmeticFunction ℝ) m *
          ∑ k ∈ (Finset.Icc 1 (8 / m)).filter (fun k : ℕ ↦ ((m * k : ℕ) : ZMod 4) = 2),
            (ArithmeticFunction.zeta : ArithmeticFunction ℝ) k) = 1 := by
  have hmul_eq_one :
      (ArithmeticFunction.moebius : ArithmeticFunction ℝ) *
        (ArithmeticFunction.zeta : ArithmeticFunction ℝ) = 1 := by
    rw [mul_comm, ArithmeticFunction.coe_zeta_mul_coe_moebius]
  have hlhs : progressionSum ⇑(1 : ArithmeticFunction ℝ) 8 4 2 = 0 := by
    rw [progressionSum_def]
    refine Finset.sum_eq_zero fun n hn ↦ ?_
    rw [Finset.mem_filter] at hn
    exact ArithmeticFunction.one_apply_ne fun h1 ↦ (by decide : ((1 : ℕ) : ZMod 4) ≠ 2) (h1 ▸ hn.2)
  have hcop_set : (Finset.Icc 1 8).filter (·.Coprime 4) = {1, 3, 5, 7} := by decide
  have hf1 : (Finset.Icc 1 (8 / 1)).filter (fun k : ℕ ↦ ((1 * k : ℕ) : ZMod 4) = 2) = {2, 6} := by
    decide
  have hf3 : (Finset.Icc 1 (8 / 3)).filter (fun k : ℕ ↦ ((3 * k : ℕ) : ZMod 4) = 2) = {2} := by
    decide
  have hf5 : (Finset.Icc 1 (8 / 5)).filter (fun k : ℕ ↦ ((5 * k : ℕ) : ZMod 4) = 2) = ∅ := by
    decide
  have hf7 : (Finset.Icc 1 (8 / 7)).filter (fun k : ℕ ↦ ((7 * k : ℕ) : ZMod 4) = 2) = ∅ := by
    decide
  refine ⟨by rw [hmul_eq_one, hlhs], ?_⟩
  rw [hcop_set]
  simp only [Finset.mem_insert, Finset.mem_singleton, Nat.reduceEqDiff, or_self, not_false_eq_true,
    Finset.sum_insert, Finset.sum_singleton]
  rw [hf1, hf3, hf5, hf7, Finset.sum_pair (by decide : (2 : ℕ) ≠ 6), Finset.sum_singleton,
    Finset.sum_empty]
  have hp3 : Nat.Prime 3 := by decide
  simp only [ArithmeticFunction.intCoe_apply, ArithmeticFunction.natCoe_apply,
    ArithmeticFunction.moebius_apply_one, ArithmeticFunction.moebius_apply_prime hp3,
    ArithmeticFunction.zeta_apply_ne (by decide : (2 : ℕ) ≠ 0),
    ArithmeticFunction.zeta_apply_ne (by decide : (6 : ℕ) ≠ 0)]
  norm_num

/-- **Sharpness Counterexample 2a (Full-Cutoff Möbius Progression Identity)**: at `M = N ≥ 1`,
`typeIUnweightedProg μ N N q a` for `IsUnit a` equals `1` if `a = 1` and `0` otherwise, exhibiting
a persistent difference `1` between `a = 1` and any class `a ≠ 1` (`q ≥ 3`) for arbitrarily large
`N`. -/
theorem typeIUnweightedProg_moebius_full_cutoff {N q : ℕ} {a : ZMod q}
    (hN : 1 ≤ N) (ha : IsUnit a) :
    typeIUnweightedProg (fun m ↦ (ArithmeticFunction.moebius m : ℝ)) (N : ℝ) N q a =
      if a = 1 then 1 else 0 := by
  have hfl : ⌊(N : ℝ)⌋₊ = N := Nat.floor_natCast N
  have hconv := progressionSum_mul_zeta_eq_typeIUnweightedProg_floor
    (ArithmeticFunction.moebius : ArithmeticFunction ℝ) (Nat.cast_nonneg N) ha
  rw [hfl] at hconv
  have hfun : (⇑(ArithmeticFunction.moebius : ArithmeticFunction ℝ)) =
      fun m ↦ (ArithmeticFunction.moebius m : ℝ) :=
    funext fun _ ↦ ArithmeticFunction.intCoe_apply
  have hmul_eq_one :
      (ArithmeticFunction.moebius : ArithmeticFunction ℝ) *
        (ArithmeticFunction.zeta : ArithmeticFunction ℝ) = 1 := by
    rw [mul_comm, ArithmeticFunction.coe_zeta_mul_coe_moebius]
  rw [← hfun, ← hconv, hmul_eq_one, progressionSum_def]
  split_ifs with ha1
  · subst ha1
    have hmem : 1 ∈ (Finset.Icc 1 N).filter (fun n : ℕ ↦ (n : ZMod q) = 1) :=
      Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl, hN⟩, Nat.cast_one⟩
    rw [← Finset.add_sum_erase _ _ hmem, ArithmeticFunction.one_one]
    have hrest :
        ∑ n ∈ ((Finset.Icc 1 N).filter (fun n : ℕ ↦ (n : ZMod q) = 1)).erase 1,
          (1 : ArithmeticFunction ℝ) n = 0 :=
      Finset.sum_eq_zero fun n hn ↦ ArithmeticFunction.one_apply_ne (Finset.mem_erase.mp hn).1
    rw [hrest, add_zero]
  · refine Finset.sum_eq_zero fun n hn ↦ ?_
    rw [Finset.mem_filter] at hn
    exact ArithmeticFunction.one_apply_ne fun h1 ↦ ha1 (by rw [← hn.2, h1, Nat.cast_one])

private lemma abs_moebius_eq_ite_squarefree (m : ℕ) :
    |(ArithmeticFunction.moebius m : ℝ)| = if Squarefree m then 1 else 0 := by
  by_cases hm : Squarefree m
  · rw [ite_eq_left hm, ArithmeticFunction.moebius_apply_of_squarefree hm]
    push_cast
    rw [abs_pow, abs_neg, abs_one, one_pow]
  · rw [ite_eq_right hm, ArithmeticFunction.moebius_eq_zero_of_not_squarefree hm, Int.cast_zero,
      abs_zero]

private lemma card_filter_dvd_Icc_le (N k : ℕ) (hk : 1 ≤ k) :
    ((Finset.Icc 1 N).filter (k ∣ ·)).card ≤ N / k := by
  have hinj : Function.Injective (fun j : ℕ ↦ k * j) := mul_right_injective₀ (Nat.ne_of_gt hk)
  have hsub :
      (Finset.Icc 1 N).filter (k ∣ ·) ⊆ (Finset.Icc 1 (N / k)).image (fun j : ℕ ↦ k * j) := by
    intro m hm
    rw [Finset.mem_filter, Finset.mem_Icc] at hm
    rcases hm with ⟨⟨hm1, hmN⟩, j, rfl⟩
    have hj1 : 1 ≤ j := Nat.pos_of_ne_zero fun hj0 ↦ by simp [hj0] at hm1
    have hj_le : j ≤ N / k := by
      rw [Nat.le_div_iff_mul_le hk, mul_comm]
      exact hmN
    exact Finset.mem_image.mpr ⟨j, Finset.mem_Icc.mpr ⟨hj1, hj_le⟩, rfl⟩
  calc
    ((Finset.Icc 1 N).filter (k ∣ ·)).card
      ≤ ((Finset.Icc 1 (N / k)).image (fun j : ℕ ↦ k * j)).card := Finset.card_le_card hsub
    _ = (Finset.Icc 1 (N / k)).card := Finset.card_image_of_injective _ hinj
    _ = N / k := by rw [Nat.card_Icc, Nat.add_sub_cancel]

private lemma sum_Icc_inv_sq_from_four_le (N : ℕ) :
    ∑ d ∈ Finset.Icc 4 N, (1 : ℝ) / (d : ℝ) ^ 2 ≤ 1 / 3 := by
  rcases lt_or_ge N 4 with hN4 | hN4
  · rw [Finset.Icc_eq_empty (by omega)]
    norm_num
  have htele : ∀ K : ℕ, 3 ≤ K →
      ∑ d ∈ Finset.Icc 4 K, (1 / ((d : ℝ) - 1) - 1 / (d : ℝ)) = 1 / 3 - 1 / (K : ℝ) := by
    intro K hK
    induction K with
    | zero => omega
    | succ k ih =>
      rcases eq_or_lt_of_le hK with h3 | hk4
      · obtain rfl : k = 2 := by omega
        rw [Finset.Icc_eq_empty (by decide)]
        norm_num
      · rw [Finset.sum_Icc_succ_top (by omega : 4 ≤ k + 1), ih (Nat.le_of_lt_succ hk4)]
        push_cast
        ring
  have hterm : ∀ d ∈ Finset.Icc 4 N, (1 : ℝ) / (d : ℝ) ^ 2 ≤ 1 / ((d : ℝ) - 1) - 1 / (d : ℝ) := by
    intro d hd
    have hd4 : (4 : ℝ) ≤ d := by exact_mod_cast (Finset.mem_Icc.mp hd).1
    have hd1_pos : (0 : ℝ) < (d : ℝ) - 1 := by linarith
    have hd_pos : (0 : ℝ) < d := by linarith
    rw [div_sub_div 1 1 hd1_pos.ne' hd_pos.ne', one_mul, mul_one, sub_sub_cancel,
      div_le_div_iff₀ (sq_pos_of_pos hd_pos) (mul_pos hd1_pos hd_pos)]
    nlinarith
  have hsum := (Finset.sum_le_sum hterm).trans_eq (htele N (by omega))
  have hN_nn : (0 : ℝ) ≤ 1 / (N : ℝ) := by positivity
  linarith

private lemma sum_Icc_inv_sq_from_two_le (N : ℕ) :
    ∑ d ∈ Finset.Icc 2 N, (1 : ℝ) / (d : ℝ) ^ 2 ≤ 25 / 36 := by
  rcases lt_or_ge N 2 with hN2 | hN2
  · rw [Finset.Icc_eq_empty (by omega)]
    norm_num
  rcases eq_or_lt_of_le hN2 with rfl | hN3
  · rw [Finset.Icc_self, Finset.sum_singleton]
    norm_num
  rcases eq_or_lt_of_le (Nat.succ_le_of_lt hN3) with rfl | hN4
  · rw [(by decide : Finset.Icc 2 3 = {2, 3}), Finset.sum_pair (by decide : (2 : ℕ) ≠ 3)]
    norm_num
  have hsplit : Finset.Icc 2 N = insert 2 (insert 3 (Finset.Icc 4 N)) := by
    ext d
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  have h2_not : (2 : ℕ) ∉ insert 3 (Finset.Icc 4 N) := by simp [Finset.mem_Icc]
  have h3_not : (3 : ℕ) ∉ Finset.Icc 4 N := by simp [Finset.mem_Icc]
  rw [hsplit, Finset.sum_insert h2_not, Finset.sum_insert h3_not]
  have htail := sum_Icc_inv_sq_from_four_le N
  norm_num at htail ⊢
  linarith

/-- **Sharpness Counterexample 2b (Linear Growth of the Möbius Type I Error Term)**: for every
`N : ℕ`, `(11 / 36) * N ≤ ∑_{1 ≤ m ≤ N} |μ(m)|`, showing that at full cutoff `M = N` the Type I
error bound is linear in `N`. -/
theorem sum_Icc_abs_moebius_ge (N : ℕ) :
    (11 / 36 : ℝ) * (N : ℝ) ≤
      ∑ m ∈ Finset.Icc 1 N, |(ArithmeticFunction.moebius m : ℝ)| := by
  simp_rw [abs_moebius_eq_ite_squarefree]
  rw [Finset.sum_boole]
  have hunion : Finset.Icc 1 N ⊆
      (Finset.Icc 1 N).filter Squarefree ∪ (Finset.Icc 1 N).filter (fun m ↦ ¬ Squarefree m) := by
    intro m hm
    by_cases hsq : Squarefree m
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hm, hsq⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hm, hsq⟩)
  have hpart : N ≤ ((Finset.Icc 1 N).filter Squarefree).card +
      ((Finset.Icc 1 N).filter (fun m ↦ ¬ Squarefree m)).card := by
    have hc := (Finset.card_le_card hunion).trans (Finset.card_union_le _ _)
    rwa [Nat.card_Icc, Nat.add_sub_cancel] at hc
  have hsub_nsq :
      (Finset.Icc 1 N).filter (fun m ↦ ¬ Squarefree m) ⊆
        (Finset.Icc 2 N).biUnion (fun d ↦ (Finset.Icc 1 N).filter (d ^ 2 ∣ ·)) := by
    intro m hm
    rcases Finset.mem_filter.mp hm with ⟨hmI, hnsq⟩
    rcases Finset.mem_Icc.mp hmI with ⟨hm1, hmN⟩
    rw [Squarefree, not_forall] at hnsq
    rcases hnsq with ⟨d, hd⟩
    rw [not_imp] at hd
    have hd0 : d ≠ 0 := fun h0 ↦ by
      rw [h0, zero_mul, zero_dvd_iff] at hd
      omega
    have hd1 : d ≠ 1 := fun h1 ↦ hd.2 (h1 ▸ isUnit_one)
    have hd_le_m : d ≤ m := (Nat.le_mul_of_pos_left d (by omega)).trans (Nat.le_of_dvd hm1 hd.1)
    exact Finset.mem_biUnion.mpr ⟨d, Finset.mem_Icc.mpr ⟨by omega, hd_le_m.trans hmN⟩,
      Finset.mem_filter.mpr ⟨hmI, sq d ▸ hd.1⟩⟩
  have hnsq_nat :
      ((Finset.Icc 1 N).filter (fun m ↦ ¬ Squarefree m)).card ≤
        ∑ d ∈ Finset.Icc 2 N, N / d ^ 2 :=
    (Finset.card_le_card hsub_nsq).trans (Finset.card_biUnion_le.trans
      (Finset.sum_le_sum fun d hd ↦
        card_filter_dvd_Icc_le N (d ^ 2)
          (Nat.pow_pos (Nat.zero_lt_of_lt (Finset.mem_Icc.mp hd).1))))
  have hnsq_real :
      (((Finset.Icc 1 N).filter (fun m ↦ ¬ Squarefree m)).card : ℝ) ≤ (25 / 36 : ℝ) * (N : ℝ) := by
    calc
      (((Finset.Icc 1 N).filter (fun m ↦ ¬ Squarefree m)).card : ℝ)
        ≤ ∑ d ∈ Finset.Icc 2 N, (N : ℝ) * ((1 : ℝ) / (d : ℝ) ^ 2) := by
        refine (Nat.cast_le.mpr hnsq_nat).trans ?_
        rw [Nat.cast_sum]
        refine Finset.sum_le_sum fun d _ ↦ ?_
        rw [mul_one_div, ← Nat.cast_pow]
        exact Nat.cast_div_le
      _ = (N : ℝ) * ∑ d ∈ Finset.Icc 2 N, (1 : ℝ) / (d : ℝ) ^ 2 := (Finset.mul_sum _ _ _).symm
      _ ≤ (25 / 36 : ℝ) * (N : ℝ) := by
        linarith [mul_le_mul_of_nonneg_left (sum_Icc_inv_sq_from_two_le N) (Nat.cast_nonneg N)]
  have hpart_real : (N : ℝ) ≤
      (((Finset.Icc 1 N).filter Squarefree).card : ℝ) +
        (((Finset.Icc 1 N).filter (fun m ↦ ¬ Squarefree m)).card : ℝ) := by
    exact_mod_cast hpart
  linarith

/-- **Sharpness Counterexample 2c (Cutoff Barrier for `M = ⌊x⌋₊` with `α = μ`)**: for every
`x ≥ 1` at modulus `q = 1`, the unweighted Type I error bound at `M = ⌊x⌋₊` is at least
`(11 / 72) * (x / φ(1))`, demonstrating that `M = ⌊x⌋₊` fails to be `o(x / φ(q))`. -/
theorem cutoff_barrier_moebius_mod_one {x : ℝ} (hx : 1 ≤ x) :
    (11 / 72 : ℝ) * (x / (Nat.totient 1 : ℝ)) ≤
      ∑ m ∈ (Finset.Icc 1 ⌊x⌋₊).filter (·.Coprime 1), |(ArithmeticFunction.moebius m : ℝ)| := by
  have hfilt : (Finset.Icc 1 ⌊x⌋₊).filter (·.Coprime 1) = Finset.Icc 1 ⌊x⌋₊ :=
    Finset.filter_eq_self.mpr fun m _ ↦ Nat.coprime_one_right m
  rw [hfilt, Nat.totient_one, Nat.cast_one, div_one]
  have hfl1 : 1 ≤ ⌊x⌋₊ := Nat.le_floor (by simpa only [Nat.cast_one] using hx)
  have hfl_r : (1 : ℝ) ≤ ⌊x⌋₊ := Nat.one_le_cast.mpr hfl1
  have hx_le : x ≤ 2 * (⌊x⌋₊ : ℝ) := by
    have hlt := (Nat.lt_floor_add_one x).le
    linarith
  linarith [sum_Icc_abs_moebius_ge ⌊x⌋₊]

/-- **Sharpness Counterexample 2d (Exact `M = x` Barrier for Unit-Modulus Weights)**: for any
sequence `α : ℕ → ℝ` with `|α m| = 1` on `1 ≤ m ≤ N`, the Type I error bound at `M = N` (`q = 1`)
equals `N = N / φ(1)` identically. -/
theorem typeI_unit_weight_error_eq_x {α : ℕ → ℝ} (N : ℕ)
    (hα : ∀ m : ℕ, 1 ≤ m → m ≤ N → |α m| = 1) :
    ∑ m ∈ (Finset.Icc 1 N).filter (·.Coprime 1), |α m| = (N : ℝ) / (Nat.totient 1 : ℝ) := by
  have hfilt : (Finset.Icc 1 N).filter (·.Coprime 1) = Finset.Icc 1 N :=
    Finset.filter_eq_self.mpr fun m _ ↦ Nat.coprime_one_right m
  rw [hfilt, Nat.totient_one, Nat.cast_one, div_one]
  calc
    ∑ m ∈ Finset.Icc 1 N, |α m| = ∑ _m ∈ Finset.Icc 1 N, (1 : ℝ) :=
      Finset.sum_congr rfl fun m hm ↦ hα m (Finset.mem_Icc.mp hm).1 (Finset.mem_Icc.mp hm).2
    _ = (N : ℝ) := by
      rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul, mul_one]

end NumberTheory.SieveMethods.VaughanDispersion.ProgressionHyperbola
