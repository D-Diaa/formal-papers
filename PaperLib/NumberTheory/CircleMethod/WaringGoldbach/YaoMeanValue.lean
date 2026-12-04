module

public import PaperLib.NumberTheory.CircleMethod.WaringGoldbach.Defs

import Mathlib.Algebra.Group.Pi.Units
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Sum
import Mathlib.Data.Finset.NatDivisors
import Mathlib.Data.ZMod.QuotientRing
import Mathlib.GroupTheory.SpecificGroups.Cyclic.Subgroup
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.NumberTheory.Chebyshev
import Mathlib.RingTheory.ZMod.UnitsCyclic

/-!
# Yao's Major-Arc $L^2$ Mean-Value Estimate for Short-Interval Prime Powers

This module formalizes Yao's major-arc $L^2$ mean-value theorem for short-interval
prime-power exponential sums, proving:

- **Twisted Vaughan-weight mean bound (`PaperLib.CircleMethod.sum_vaughanWeight_sq_mul_le`)**: for
  every degree $k \ge 1$, the multiplicative sum
  $\sum_{1 \le q \le M} w_k(q)^2 (2k)^{\omega(q)}$ is bounded by $C (\log(M + 2))^{c_0}$ for all
  $M \ge 1$, obtained via coprime multiplicativity, a finite Euler product over
  `Nat.primesLE M`, exponential majorization, and an explicit Mertens reciprocal-prime bound.
- **Short-interval modular prime-pair count
  (`PaperLib.CircleMethod.card_prime_pairs_pow_modEq_le`)**: for $k \ge 1$, $q \ge 1$, and
  $2 \le x$, $q \le y \le x$, the number of prime pairs
  $(p_1, p_2) \in ((\lfloor x \rfloor_+, \lfloor x + y \rfloor_+] \cap \mathbb{P})^2$ satisfying
  $p_1^k \equiv p_2^k \pmod q$ is at most $4 (2k)^{\omega(q)} y^2 / q$, proved via the Chinese
  remainder theorem on $(\mathbb{Z}/q\mathbb{Z})^\times$ and cyclicity of
  $(\mathbb{Z}/p^e\mathbb{Z})^\times$ (for odd $p$) and
  $(\mathbb{Z}/2^e\mathbb{Z})^\times / \langle -1 \rangle$ (for $p = 2$).
- **Discrete reduced-residue $L^2$ estimate
  (`PaperLib.CircleMethod.sum_coprime_norm_primeShortExpSum_sq_le`)**:
  combining discrete Fourier orthogonality modulo $q$ with the prime-pair count bounds
  $\sum_{\gcd(a, q) = 1} |S_k(x, y; a/q + \beta + \gamma)|^2$ by
  $4 y^2 (\log(2x))^2 (2k)^{\omega(q)}$ uniformly in $\beta, \gamma \in \mathbb{R}$.
- **Yao's major-arc $L^2$ mean-value theorem
  (`PaperLib.CircleMethod.yao_majorArc_l2_meanValue_log`,
  `PaperLib.CircleMethod.yao_majorArc_l2_meanValue`,
  `PaperLib.CircleMethod.yao_majorArc_l2_meanValue_setIntegral_Icc`)**: integrating the $L^2$
  major-arc kernel $(1 + D |\alpha - a/q|)^{-1}$ over $[a/q - 1, a/q + 1]$ in both exact
  $\log(1 + D)$ and logarithmic-power $(\log x)^{c_0}$ forms.

## Main declarations

- `PaperLib.CircleMethod.sum_vaughanWeight_sq_mul_le`: upper bound
  $\sum_{1 \le q \le M} w_k(q)^2 (2k)^{\omega(q)} \le C (\log(M + 2))^{c_0}$.
- `PaperLib.CircleMethod.card_prime_pairs_pow_modEq_le`: prime-pair congruence count
  $\#\{(p_1, p_2) \in P^2 : p_1^k \equiv p_2^k \pmod q\} \le 4 (2k)^{\omega(q)} y^2 / q$.
- `PaperLib.CircleMethod.sum_coprime_norm_primeShortExpSum_sq_le`: reduced-residue $L^2$
  exponential sum bound $\sum_{1 \le a \le q,\, \gcd(a, q) = 1}
  |S_k(x, y; a/q + \beta + \gamma)|^2 \le 4 y^2 (\log(2x))^2 (2k)^{\omega(q)}$.
- `PaperLib.CircleMethod.yao_majorArc_l2_meanValue_log`,
  `PaperLib.CircleMethod.yao_majorArc_l2_meanValue`,
  `PaperLib.CircleMethod.yao_majorArc_l2_meanValue_setIntegral_Icc`: Yao's major-arc $L^2$
  mean-value bounds for interval and set integrals.
-/

public section

namespace PaperLib.CircleMethod

open _root_.CircleMethod

/-! ### Twisted Vaughan-weight sum bound -/

section VaughanWeightSum

private noncomputable def vaughanSqTwisted (k q : ℕ) : ℝ :=
  (vaughanWeight k q) ^ 2 * (2 * (k : ℝ)) ^ q.primeFactors.card

private lemma vaughanSqTwisted_nonneg (k q : ℕ) : 0 ≤ vaughanSqTwisted k q := by
  dsimp only [vaughanSqTwisted]
  positivity

private lemma vaughanSqTwisted_one {k : ℕ} (hk : 1 ≤ k) : vaughanSqTwisted k 1 = 1 := by
  simp [vaughanSqTwisted, vaughanWeight_one hk]

private lemma vaughanSqTwisted_mul_of_coprime {k a b : ℕ} (hab : Nat.Coprime a b) :
    vaughanSqTwisted k (a * b) = vaughanSqTwisted k a * vaughanSqTwisted k b := by
  by_cases ha : a = 0
  · subst ha; simp [vaughanSqTwisted]
  by_cases hb : b = 0
  · subst hb; simp [vaughanSqTwisted]
  dsimp only [vaughanSqTwisted]
  rw [vaughanWeight_mul_of_coprime hab, mul_pow, Nat.primeFactors_mul ha hb,
    Finset.card_union_of_disjoint hab.disjoint_primeFactors, pow_add]
  ring

private lemma sum_divisors_prod_pow_eq_prod_Iic {f : ℕ → ℝ} (hf₁ : f 1 = 1)
    (hmul : ∀ {m n : ℕ}, Nat.Coprime m n → f (m * n) = f m * f n)
    (F : Finset ℕ) (hF : ∀ p ∈ F, p.Prime) (B : ℕ → ℕ) :
    ∑ s ∈ (∏ p ∈ F, p ^ B p).divisors, f s = ∏ p ∈ F, ∑ k ∈ Finset.Iic (B p), f (p ^ k) := by
  classical
  induction F using Finset.induction with
  | empty => simp [hf₁]
  | insert p F' hpF' ih =>
    have hp : p.Prime := hF p (Finset.mem_insert_self p F')
    have hF' : ∀ q ∈ F', q.Prime := fun q hq ↦ hF q (Finset.mem_insert_of_mem hq)
    rw [Finset.prod_insert hpF', Finset.prod_insert hpF']
    have hcop : (p ^ B p).Coprime (∏ q ∈ F', q ^ B q) := Nat.Coprime.pow_left (B p)
      (Nat.Coprime.prod_right fun q hq ↦ Nat.Coprime.pow_right (B q)
        ((Nat.coprime_primes hp (hF' q hq)).mpr fun h ↦ hpF' (h ▸ hq)))
    have hsum_div : ∑ s ∈ (p ^ B p * ∏ q ∈ F', q ^ B q).divisors, f s =
        ∑ x ∈ (p ^ B p).divisors ×ˢ (∏ q ∈ F', q ^ B q).divisors, f (x.1 * x.2) := by
      rw [hcop.divisors_mul, Finset.sum_map, ← Finset.sum_attach
        ((p ^ B p).divisors ×ˢ (∏ q ∈ F', q ^ B q).divisors) (fun x ↦ f (x.1 * x.2))]
      exact Finset.sum_congr rfl fun _ _ ↦ rfl
    rw [hsum_div]
    have hterm : ∀ x ∈ (p ^ B p).divisors ×ˢ (∏ q ∈ F', q ^ B q).divisors,
        f (x.1 * x.2) = f x.1 * f x.2 := fun ⟨_, _⟩ hx ↦
      hmul ((hcop.coprime_dvd_left (Nat.dvd_of_mem_divisors (Finset.mem_product.mp hx).1))
        |>.coprime_dvd_right (Nat.dvd_of_mem_divisors (Finset.mem_product.mp hx).2))
    rw [Finset.sum_congr rfl hterm, Finset.sum_product' _ _ (fun a b ↦ f a * f b),
      ← Finset.sum_mul_sum, ih hF']
    congr 1
    rw [Nat.sum_divisors_prime_pow hp]
    exact Finset.sum_congr (by ext k; simp) fun _ _ ↦ rfl

private lemma dvd_prod_primesLE_log {M q : ℕ} (hq1 : 1 ≤ q) (hqM : q ≤ M) :
    q ∣ ∏ p ∈ Nat.primesLE M, p ^ Nat.log p M := by
  have hq0 : q ≠ 0 := by omega
  have hprod_eq : q = ∏ p ∈ q.primeFactors, p ^ q.factorization p := by
    conv_lhs => rw [← Nat.prod_factorization_pow_eq_self hq0]
    rw [Finsupp.prod, Nat.support_factorization]
  have hsub : q.primeFactors ⊆ Nat.primesLE M := by
    intro p hp
    exact Nat.mem_primesLE.mpr
      ⟨(Nat.le_of_dvd hq1 (Nat.dvd_of_mem_primeFactors hp)).trans hqM,
        Nat.prime_of_mem_primeFactors hp⟩
  have hdvd_each : ∀ p ∈ q.primeFactors, p ^ q.factorization p ∣ p ^ Nat.log p M := by
    intro p hp
    refine Nat.pow_dvd_pow p (Nat.le_log_of_pow_le (Nat.prime_of_mem_primeFactors hp).one_lt ?_)
    exact (Nat.le_of_dvd hq1 (Nat.ordProj_dvd q p)).trans hqM
  conv_lhs => rw [hprod_eq]
  exact (Finset.prod_dvd_prod_of_dvd _ _ hdvd_each).trans
    (Finset.prod_dvd_prod_of_subset _ _ _ hsub)

private lemma rpow_neg_sub_half_sq {p : ℝ} (hp : 0 < p) (u : ℕ) :
    (p ^ (-(u : ℝ) - 1 / 2)) ^ 2 = p⁻¹ * ((p ^ 2)⁻¹) ^ u := by
  have hneg2 : p ^ (-2 : ℝ) = (p ^ 2)⁻¹ := by
    rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hp.le, Real.rpow_natCast]
  rw [← Real.rpow_natCast (p ^ (-(u : ℝ) - 1 / 2)) 2, ← Real.rpow_mul hp.le,
    show (-(u : ℝ) - 1 / 2) * (2 : ℕ) = (-1 : ℝ) + (-2 : ℝ) * (u : ℝ) by push_cast; ring,
    Real.rpow_add hp, Real.rpow_neg_one, Real.rpow_mul hp.le, Real.rpow_natCast, hneg2]

private lemma rpow_neg_sub_one_sq {p : ℝ} (hp : 0 < p) (u : ℕ) :
    (p ^ (-(u : ℝ) - 1)) ^ 2 = (p ^ 2)⁻¹ * ((p ^ 2)⁻¹) ^ u := by
  have hneg2 : p ^ (-2 : ℝ) = (p ^ 2)⁻¹ := by
    rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hp.le, Real.rpow_natCast]
  rw [← Real.rpow_natCast (p ^ (-(u : ℝ) - 1)) 2, ← Real.rpow_mul hp.le,
    show (-(u : ℝ) - 1) * (2 : ℕ) = (-2 : ℝ) + (-2 : ℝ) * (u : ℝ) by push_cast; ring,
    Real.rpow_add hp, Real.rpow_mul hp.le, Real.rpow_natCast, hneg2]

private lemma sum_range_inv_prime_sq_le {p : ℕ} (hp : p.Prime) (n : ℕ) :
    ∑ u ∈ Finset.range n, (((p : ℝ) ^ 2)⁻¹) ^ u ≤ 2 := by
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hr_nonneg : 0 ≤ ((p : ℝ) ^ 2)⁻¹ := by positivity
  have hr_le : ((p : ℝ) ^ 2)⁻¹ ≤ 1 / 4 := by
    rw [one_div]
    exact inv_anti₀ (by norm_num) (by nlinarith)
  have hr_lt : ((p : ℝ) ^ 2)⁻¹ < 1 := by linarith
  have hgeom : ∑ u ∈ Finset.range n, (((p : ℝ) ^ 2)⁻¹) ^ u ≤ (1 - ((p : ℝ) ^ 2)⁻¹)⁻¹ := by
    rw [geom_sum_eq hr_lt.ne, ← neg_div_neg_eq, neg_sub, neg_sub, div_eq_mul_inv]
    refine mul_le_of_le_one_left (by positivity) ?_
    linarith [pow_nonneg hr_nonneg n]
  refine hgeom.trans ?_
  calc (1 - ((p : ℝ) ^ 2)⁻¹)⁻¹
      ≤ (1 - (1 / 4 : ℝ))⁻¹ := inv_anti₀ (by norm_num) (by linarith)
    _ ≤ 2 := by norm_num

private lemma sum_Icc_vaughanWeight_prime_pow_sq_le {k p E : ℕ} (hk : 1 ≤ k) (hp : p.Prime) :
    ∑ e ∈ Finset.Icc 1 E, (vaughanWeight k (p ^ e)) ^ 2 ≤
      (2 * (k : ℝ) ^ 2 + k) / p := by
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp.pos
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  let g : ℕ × ℕ → ℕ := fun ur ↦ k * ur.1 + (ur.2 + 1)
  have hsub : Finset.Icc 1 E ⊆ (Finset.range (E + 1) ×ˢ Finset.range k).image g := by
    intro e he
    rw [Finset.mem_Icc] at he
    rw [Finset.mem_image]
    refine ⟨((e - 1) / k, (e - 1) % k), Finset.mem_product.mpr ⟨Finset.mem_range.mpr ?_,
      Finset.mem_range.mpr (Nat.mod_lt (e - 1) hk)⟩, ?_⟩
    · exact Nat.lt_succ_of_le ((Nat.div_le_self (e - 1) k).trans (by omega))
    · dsimp only [g]
      have hdiv := Nat.div_add_mod (e - 1) k
      omega
  have hinj : Set.InjOn g ((Finset.range (E + 1) ×ˢ Finset.range k : Finset (ℕ × ℕ)) :
      Set (ℕ × ℕ)) := by
    rintro ⟨u₁, r₁⟩ h₁ ⟨u₂, r₂⟩ h₂ heq
    rw [Finset.mem_coe, Finset.mem_product, Finset.mem_range, Finset.mem_range] at h₁ h₂
    dsimp only [g] at heq
    have h1 : k * u₁ + r₁ = k * u₂ + r₂ := by omega
    have hu : u₁ = u₂ := by
      have := congrArg (· / k) h1
      rwa [Nat.mul_add_div hk, Nat.div_eq_of_lt h₁.2, add_zero,
        Nat.mul_add_div hk, Nat.div_eq_of_lt h₂.2, add_zero] at this
    subst hu
    have hr : r₁ = r₂ := by omega
    subst hr
    rfl
  have hle_sum : ∑ e ∈ Finset.Icc 1 E, (vaughanWeight k (p ^ e)) ^ 2 ≤
      ∑ u ∈ Finset.range (E + 1), ∑ r ∈ Finset.range k,
        (vaughanWeight k (p ^ (k * u + (r + 1)))) ^ 2 := by
    calc ∑ e ∈ Finset.Icc 1 E, (vaughanWeight k (p ^ e)) ^ 2
        ≤ ∑ e ∈ (Finset.range (E + 1) ×ˢ Finset.range k).image g,
            (vaughanWeight k (p ^ e)) ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ sq_nonneg _
      _ = ∑ ur ∈ Finset.range (E + 1) ×ˢ Finset.range k,
            (vaughanWeight k (p ^ g ur)) ^ 2 := Finset.sum_image hinj
      _ = ∑ u ∈ Finset.range (E + 1), ∑ r ∈ Finset.range k,
            (vaughanWeight k (p ^ (k * u + (r + 1)))) ^ 2 := by
          dsimp only [g]
          rw [Finset.sum_product]
  have hsplit : Finset.range k = insert 0 (Finset.Ico 1 k) := by
    ext r
    simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]
    omega
  have hr0_sum : ∑ u ∈ Finset.range (E + 1), (vaughanWeight k (p ^ (k * u + 1))) ^ 2 ≤
      2 * (k : ℝ) ^ 2 / p := by
    have hrew : ∑ u ∈ Finset.range (E + 1), (vaughanWeight k (p ^ (k * u + 1))) ^ 2 =
        ((k : ℝ) ^ 2 / p) * ∑ u ∈ Finset.range (E + 1), (((p : ℝ) ^ 2)⁻¹) ^ u := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      rw [vaughanWeight_prime_pow_one hp hk u, mul_pow, rpow_neg_sub_half_sq hp_pos u,
        div_eq_mul_inv]
      ring
    rw [hrew]
    calc ((k : ℝ) ^ 2 / p) * ∑ u ∈ Finset.range (E + 1), (((p : ℝ) ^ 2)⁻¹) ^ u
        ≤ ((k : ℝ) ^ 2 / p) * 2 :=
          mul_le_mul_of_nonneg_left (sum_range_inv_prime_sq_le hp (E + 1)) (by positivity)
      _ = 2 * (k : ℝ) ^ 2 / p := by ring
  have hrother_sum : ∑ u ∈ Finset.range (E + 1), ∑ r ∈ Finset.Ico 1 k,
        (vaughanWeight k (p ^ (k * u + (r + 1)))) ^ 2 ≤ (k : ℝ) / p := by
    have hrew : ∑ u ∈ Finset.range (E + 1), ∑ r ∈ Finset.Ico 1 k,
          (vaughanWeight k (p ^ (k * u + (r + 1)))) ^ 2 =
        ((k - 1 : ℕ) : ℝ) * ((p : ℝ) ^ 2)⁻¹ *
          ∑ u ∈ Finset.range (E + 1), (((p : ℝ) ^ 2)⁻¹) ^ u := by
      have hinner : ∀ u ∈ Finset.range (E + 1),
          ∑ r ∈ Finset.Ico 1 k, (vaughanWeight k (p ^ (k * u + (r + 1)))) ^ 2 =
            ((k - 1 : ℕ) : ℝ) * (((p : ℝ) ^ 2)⁻¹ * (((p : ℝ) ^ 2)⁻¹) ^ u) := by
        intro u _
        have hterm : ∀ r ∈ Finset.Ico 1 k,
            (vaughanWeight k (p ^ (k * u + (r + 1)))) ^ 2 =
              ((p : ℝ) ^ 2)⁻¹ * (((p : ℝ) ^ 2)⁻¹) ^ u := by
          intro r hr
          rw [Finset.mem_Ico] at hr
          rw [vaughanWeight_prime_pow_gt_one hp (by omega) (by omega) u,
            rpow_neg_sub_one_sq hp_pos u]
        rw [Finset.sum_congr rfl hterm, Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
      rw [Finset.sum_congr rfl hinner, Finset.mul_sum]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      ring
    rw [hrew]
    have hgeom := mul_le_mul_of_nonneg_left (sum_range_inv_prime_sq_le hp (E + 1))
      (by positivity : 0 ≤ ((k - 1 : ℕ) : ℝ) * ((p : ℝ) ^ 2)⁻¹)
    refine hgeom.trans ?_
    have hk1 : ((k - 1 : ℕ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast Nat.sub_le k 1
    have hpsq : 2 * (p : ℝ) ≤ (p : ℝ) ^ 2 := by nlinarith
    have hinv_le : 2 * ((p : ℝ) ^ 2)⁻¹ ≤ (p : ℝ)⁻¹ := by
      rw [← one_div, ← one_div, mul_one_div, div_le_div_iff₀ (by positivity) hp_pos]
      linarith
    calc ((k - 1 : ℕ) : ℝ) * ((p : ℝ) ^ 2)⁻¹ * 2
        = ((k - 1 : ℕ) : ℝ) * (2 * ((p : ℝ) ^ 2)⁻¹) := by ring
      _ ≤ (k : ℝ) * (p : ℝ)⁻¹ := mul_le_mul hk1 hinv_le (by positivity) (by positivity)
      _ = (k : ℝ) / p := (div_eq_mul_inv _ _).symm
  have hsum_split : ∑ u ∈ Finset.range (E + 1), ∑ r ∈ Finset.range k,
        (vaughanWeight k (p ^ (k * u + (r + 1)))) ^ 2 =
      (∑ u ∈ Finset.range (E + 1), (vaughanWeight k (p ^ (k * u + 1))) ^ 2) +
        ∑ u ∈ Finset.range (E + 1), ∑ r ∈ Finset.Ico 1 k,
          (vaughanWeight k (p ^ (k * u + (r + 1)))) ^ 2 := by
    have h0_not : (0 : ℕ) ∉ Finset.Ico 1 k := by simp
    simp_rw [hsplit, Finset.sum_insert h0_not, Finset.sum_add_distrib]
  calc ∑ e ∈ Finset.Icc 1 E, (vaughanWeight k (p ^ e)) ^ 2
      ≤ ∑ u ∈ Finset.range (E + 1), ∑ r ∈ Finset.range k,
          (vaughanWeight k (p ^ (k * u + (r + 1)))) ^ 2 := hle_sum
    _ = (∑ u ∈ Finset.range (E + 1), (vaughanWeight k (p ^ (k * u + 1))) ^ 2) +
          ∑ u ∈ Finset.range (E + 1), ∑ r ∈ Finset.Ico 1 k,
            (vaughanWeight k (p ^ (k * u + (r + 1)))) ^ 2 := hsum_split
    _ ≤ 2 * (k : ℝ) ^ 2 / p + (k : ℝ) / p := add_le_add hr0_sum hrother_sum
    _ = (2 * (k : ℝ) ^ 2 + k) / p := by ring

private lemma sum_Iic_vaughanSqTwisted_le_exp {k p E : ℕ} (hk : 1 ≤ k) (hp : p.Prime) :
    ∑ e ∈ Finset.Iic E, vaughanSqTwisted k (p ^ e) ≤
      Real.exp ((4 * (k : ℝ) ^ 3 + 2 * (k : ℝ) ^ 2) / p) := by
  have hIic : Finset.Iic E = insert 0 (Finset.Icc 1 E) := by
    ext e; simp only [Finset.mem_Iic, Finset.mem_insert, Finset.mem_Icc]; omega
  have h0_not : (0 : ℕ) ∉ Finset.Icc 1 E := by simp
  have hsplit : ∑ e ∈ Finset.Iic E, vaughanSqTwisted k (p ^ e) =
      1 + (∑ e ∈ Finset.Icc 1 E, (vaughanWeight k (p ^ e)) ^ 2) * (2 * (k : ℝ)) := by
    rw [hIic, Finset.sum_insert h0_not, pow_zero, vaughanSqTwisted_one hk, Finset.sum_mul]
    congr 1
    refine Finset.sum_congr rfl fun e he ↦ ?_
    have he0 : e ≠ 0 := by rw [Finset.mem_Icc] at he; omega
    simp only [vaughanSqTwisted, Nat.primeFactors_prime_pow he0 hp, Finset.card_singleton, pow_one]
  rw [hsplit]
  have hbd : (∑ e ∈ Finset.Icc 1 E, (vaughanWeight k (p ^ e)) ^ 2) * (2 * (k : ℝ)) ≤
      (4 * (k : ℝ) ^ 3 + 2 * (k : ℝ) ^ 2) / p := by
    calc (∑ e ∈ Finset.Icc 1 E, (vaughanWeight k (p ^ e)) ^ 2) * (2 * (k : ℝ))
        ≤ ((2 * (k : ℝ) ^ 2 + k) / p) * (2 * (k : ℝ)) :=
          mul_le_mul_of_nonneg_right (sum_Icc_vaughanWeight_prime_pow_sq_le hk hp) (by positivity)
      _ = (4 * (k : ℝ) ^ 3 + 2 * (k : ℝ) ^ 2) / p := by ring
  calc 1 + (∑ e ∈ Finset.Icc 1 E, (vaughanWeight k (p ^ e)) ^ 2) * (2 * (k : ℝ))
      ≤ (4 * (k : ℝ) ^ 3 + 2 * (k : ℝ) ^ 2) / p + 1 := by linarith
    _ ≤ Real.exp ((4 * (k : ℝ) ^ 3 + 2 * (k : ℝ) ^ 2) / p) := Real.add_one_le_exp _

private lemma sum_primesLE_log_div_le {N : ℕ} (hN : 1 ≤ N) :
    ∑ p ∈ Nat.primesLE N, Real.log (p : ℝ) / p ≤ Real.log (N : ℝ) + Real.log 4 + 4 := by
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hN0 : 0 < (N : ℝ) := by linarith
  have hcheb : (∑ n ∈ Finset.Ioc 0 N, Real.log (n : ℝ)) =
      ∑ d ∈ Finset.Ioc 0 N, ArithmeticFunction.vonMangoldt d * ((N / d : ℕ) : ℝ) := by
    have h := ArithmeticFunction.sum_Ioc_mul_zeta_eq_sum ArithmeticFunction.vonMangoldt N
    rwa [ArithmeticFunction.vonMangoldt_mul_zeta] at h
  have hupper_N : (N : ℝ) * (∑ d ∈ Finset.Ioc 0 N, ArithmeticFunction.vonMangoldt d / (d : ℝ)) ≤
      (∑ n ∈ Finset.Ioc 0 N, Real.log (n : ℝ)) + Chebyshev.psi (N : ℝ) := by
    have hpsi : Chebyshev.psi (N : ℝ) =
        ∑ d ∈ Finset.Ioc 0 N, ArithmeticFunction.vonMangoldt d := by
      rw [Chebyshev.psi, Nat.floor_natCast]
    rw [hcheb, hpsi, ← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_le_sum fun d hd ↦ ?_
    have hd_nat : 0 < d := (Finset.mem_Ioc.mp hd).1
    have hd0 : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd_nat
    have hdiv : (N : ℝ) / (d : ℝ) ≤ ((N / d : ℕ) : ℝ) + 1 := by
      rw [div_le_iff₀ hd0]
      have hle : (N : ℝ) ≤ (d : ℝ) * (((N / d : ℕ) : ℝ) + 1) := by
        exact_mod_cast (Nat.lt_mul_div_succ N hd_nat).le
      linarith
    calc (N : ℝ) * (ArithmeticFunction.vonMangoldt d / (d : ℝ))
        = ArithmeticFunction.vonMangoldt d * ((N : ℝ) / (d : ℝ)) := by ring
      _ ≤ ArithmeticFunction.vonMangoldt d * (((N / d : ℕ) : ℝ) + 1) :=
          mul_le_mul_of_nonneg_left hdiv ArithmeticFunction.vonMangoldt_nonneg
      _ = ArithmeticFunction.vonMangoldt d * ((N / d : ℕ) : ℝ) +
            ArithmeticFunction.vonMangoldt d := by ring
  have hvon_hi : (∑ d ∈ Finset.Ioc 0 N, ArithmeticFunction.vonMangoldt d / (d : ℝ)) ≤
      Real.log (N : ℝ) + Real.log 4 + 4 := by
    have hsum_up : (∑ n ∈ Finset.Ioc 0 N, Real.log (n : ℝ)) ≤ (N : ℝ) * Real.log (N : ℝ) := by
      simpa using Real.sum_log_le' hN1
    rw [← mul_le_mul_iff_right₀ hN0]
    nlinarith [hsum_up, Chebyshev.psi_le_const_mul_self hN0.le, hupper_N]
  have hsub : Nat.primesLE N ⊆ Finset.Ioc 0 N := fun p hp ↦ by
    rw [Nat.mem_primesLE] at hp
    exact Finset.mem_Ioc.mpr ⟨hp.2.pos, hp.1⟩
  calc ∑ p ∈ Nat.primesLE N, Real.log (p : ℝ) / p
      = ∑ p ∈ Nat.primesLE N, ArithmeticFunction.vonMangoldt p / (p : ℝ) := by
        refine Finset.sum_congr rfl fun p hp ↦ ?_
        rw [ArithmeticFunction.vonMangoldt_apply_prime (Nat.prime_of_mem_primesLE hp)]
    _ ≤ ∑ d ∈ Finset.Ioc 0 N, ArithmeticFunction.vonMangoldt d / (d : ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦
          div_nonneg ArithmeticFunction.vonMangoldt_nonneg (Nat.cast_nonneg _)
    _ ≤ Real.log (N : ℝ) + Real.log 4 + 4 := hvon_hi

private lemma sum_primesLE_inv_le_log_log {x : ℝ} (hx : 2 ≤ x) :
    ∑ p ∈ Nat.primesLE ⌊x⌋₊, (1 : ℝ) / p ≤
      Real.log (Real.log x) + (1 + 2 * (Real.log 4 + 4) / Real.log 2 - Real.log (Real.log 2)) := by
  let c : ℕ → ℝ := fun n ↦ if n.Prime then Real.log (n : ℝ) / n else 0
  let S : ℝ → ℝ := fun t ↦ ∑ k ∈ Finset.Icc 0 ⌊t⌋₊, c k
  let f : ℝ → ℝ := fun t ↦ (Real.log t)⁻¹
  let C₂ : ℝ := Real.log 4 + 4
  have hc_sum (t : ℝ) : ∑ k ∈ Finset.Icc 0 ⌊t⌋₊, c k = S t := rfl
  have hS_eq (t : ℝ) : S t = ∑ p ∈ Nat.primesLE ⌊t⌋₊, Real.log (p : ℝ) / p := by
    simp only [S, c, Nat.primesLE_eq_filter_Icc_zero, Finset.sum_filter]
  have hS_le {t : ℝ} (ht : 2 ≤ t) : S t ≤ Real.log t + C₂ := by
    have hft : 1 ≤ ⌊t⌋₊ := Nat.one_le_floor_iff t |>.mpr (by linarith)
    have hft_pos : (0 : ℝ) < ⌊t⌋₊ := Nat.cast_pos.mpr hft
    have hlog_le : Real.log (⌊t⌋₊ : ℝ) ≤ Real.log t :=
      Real.log_le_log hft_pos (Nat.floor_le (by linarith))
    rw [hS_eq]
    linarith [sum_primesLE_log_div_le hft]
  have hf_deriv : ∀ t ∈ Set.Icc 2 x, HasDerivAt f (-t⁻¹ / Real.log t ^ 2) t := fun t ht ↦ by
    have ht_pos : 0 < t := by linarith [ht.1]
    have hlog_pos : 0 < Real.log t := Real.log_pos (by linarith [ht.1])
    have hinv := (Real.hasDerivAt_log ht_pos.ne').inv hlog_pos.ne'
    refine hinv.congr_deriv ?_
    ring
  have hcont_inv_sq : ContinuousOn (fun t : ℝ ↦ t⁻¹ / Real.log t ^ 2) (Set.Icc 2 x) := by
    refine ContinuousOn.div (continuousOn_inv₀.mono fun t ht ↦ (by linarith [ht.1] : t ≠ 0))
      ((Real.continuousOn_log.mono fun t ht ↦ (by linarith [ht.1] : t ≠ 0)).pow 2)
      fun t ht ↦ pow_ne_zero 2 (Real.log_pos (one_lt_two.trans_le ht.1)).ne'
  have hf_int : MeasureTheory.IntegrableOn (deriv f) (Set.Icc 2 x) :=
    hcont_inv_sq.neg.integrableOn_Icc.congr_fun
      (fun t ht ↦ by rw [Pi.neg_apply, (hf_deriv t ht).deriv]; ring) measurableSet_Icc
  have habel := sum_mul_eq_sub_integral_mul₁ c (ite_eq_right Nat.not_prime_zero)
    (ite_eq_right Nat.not_prime_one) x (fun t ht ↦ (hf_deriv t ht).differentiableAt) hf_int
  have hlhs : ∑ k ∈ Finset.Icc 0 ⌊x⌋₊, f k * c k = ∑ p ∈ Nat.primesLE ⌊x⌋₊, (1 : ℝ) / p := by
    rw [Nat.primesLE_eq_filter_Icc_zero, Finset.sum_filter]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [c, f]; split_ifs with hk
    · have : Real.log (k : ℝ) ≠ 0 := (Real.log_pos (by exact_mod_cast hk.one_lt)).ne'
      field_simp
    · ring
  have hint_deriv : -∫ t in Set.Ioc 2 x, deriv f t * S t =
      ∫ t in Set.Ioc 2 x, S t * (t⁻¹ / Real.log t ^ 2) := by
    rw [← MeasureTheory.integral_neg]
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioc fun t ht ↦ ?_
    rw [(hf_deriv t (Set.Ioc_subset_Icc_self ht)).deriv]
    ring
  have hS_int : MeasureTheory.IntegrableOn (fun t ↦ S t * (t⁻¹ / Real.log t ^ 2)) (Set.Ioc 2 x) :=
    ((integrableOn_mul_sum_Icc c zero_le_two hcont_inv_sq.integrableOn_Icc).mono_set
      Set.Ioc_subset_Icc_self).congr_fun (fun t _ ↦ by dsimp [S]; ring) measurableSet_Ioc
  have hmaj_cont : ContinuousOn (fun t : ℝ ↦ (Real.log t + C₂) * (t⁻¹ / Real.log t ^ 2))
      (Set.Icc 2 x) :=
    ((Real.continuousOn_log.mono fun t ht ↦ (by linarith [ht.1] : t ≠ 0)).add
      continuousOn_const).mul hcont_inv_sq
  have hmaj_int : MeasureTheory.IntegrableOn
      (fun t : ℝ ↦ (Real.log t + C₂) * (t⁻¹ / Real.log t ^ 2)) (Set.Ioc 2 x) :=
    hmaj_cont.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  have hint_mono : ∫ t in Set.Ioc 2 x, S t * (t⁻¹ / Real.log t ^ 2) ≤
      ∫ t in Set.Ioc 2 x, (Real.log t + C₂) * (t⁻¹ / Real.log t ^ 2) := by
    refine MeasureTheory.setIntegral_mono_on hS_int hmaj_int measurableSet_Ioc fun t ht ↦ ?_
    have hpos : 0 ≤ t⁻¹ / Real.log t ^ 2 :=
      div_nonneg (inv_nonneg.mpr (by linarith [ht.1])) (sq_nonneg _)
    exact mul_le_mul_of_nonneg_right (hS_le ht.1.le) hpos
  have hint_eval : ∫ t in Set.Ioc 2 x, (Real.log t + C₂) * (t⁻¹ / Real.log t ^ 2) =
      (Real.log (Real.log x) - C₂ * (Real.log x)⁻¹) -
        (Real.log (Real.log 2) - C₂ * (Real.log 2)⁻¹) := by
    rw [← intervalIntegral.integral_of_le hx]
    have hderiv_F : ∀ t ∈ Set.uIcc 2 x,
        HasDerivAt (fun u : ℝ ↦ Real.log (Real.log u) - C₂ * (Real.log u)⁻¹)
          ((Real.log t + C₂) * (t⁻¹ / Real.log t ^ 2)) t := by
      intro t ht
      rw [Set.uIcc_of_le hx] at ht
      have ht_pos : 0 < t := by linarith [ht.1]
      have hlog_pos : 0 < Real.log t := Real.log_pos (by linarith [ht.1])
      have hd1 := (Real.hasDerivAt_log hlog_pos.ne').comp t (Real.hasDerivAt_log ht_pos.ne')
      have hd2 := ((Real.hasDerivAt_log ht_pos.ne').inv hlog_pos.ne').const_mul C₂
      refine (hd1.sub hd2).congr_deriv ?_
      have ht_ne : t ≠ 0 := ht_pos.ne'
      have hlog_ne : Real.log t ≠ 0 := hlog_pos.ne'
      field_simp
      ring
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv_F
      (hmaj_cont.intervalIntegrable_of_Icc hx)
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlogx_pos : 0 < Real.log x := Real.log_pos (by linarith)
  have hlog2_le : Real.log 2 ≤ Real.log x := Real.log_le_log two_pos hx
  have hC₂_nn : 0 ≤ C₂ := by dsimp only [C₂]; positivity
  have hfx_le : f x * S x ≤ 1 + C₂ / Real.log 2 := by
    have hSx_le : S x ≤ Real.log x + C₂ := hS_le hx
    calc f x * S x = S x / Real.log x := inv_mul_eq_div _ _
      _ ≤ (Real.log x + C₂) / Real.log x := div_le_div_of_nonneg_right hSx_le hlogx_pos.le
      _ = 1 + C₂ / Real.log x := by rw [add_div, div_self hlogx_pos.ne']
      _ ≤ 1 + C₂ / Real.log 2 := by gcongr
  rw [hlhs, hc_sum, sub_eq_add_neg, hint_deriv] at habel
  have hcomb : ∑ p ∈ Nat.primesLE ⌊x⌋₊, (1 : ℝ) / p ≤
      1 + C₂ / Real.log 2 +
        ((Real.log (Real.log x) - C₂ * (Real.log x)⁻¹) -
          (Real.log (Real.log 2) - C₂ * (Real.log 2)⁻¹)) := by
    linarith [habel, hint_mono, hint_eval, hfx_le]
  have hC₂_div : C₂ * (Real.log 2)⁻¹ = C₂ / Real.log 2 := (div_eq_mul_inv _ _).symm
  have hC₂x_nn : 0 ≤ C₂ * (Real.log x)⁻¹ := by positivity
  dsimp only [C₂] at hcomb hC₂_div hC₂x_nn
  rw [mul_div_assoc]
  linarith [hcomb, hC₂_div, hC₂x_nn]

/-- For every degree $k \ge 1$, there exist $C > 0$ and $c_0 > 0$ such that for all $M \ge 1$,
$\sum_{q = 1}^{M} w_k(q)^2 (2k)^{\omega(q)} \le C (\log(M + 2))^{c_0}$. -/
theorem sum_vaughanWeight_sq_mul_le {k : ℕ} (hk : 1 ≤ k) :
    ∃ C > (0 : ℝ), ∃ c₀ > (0 : ℝ), ∀ M : ℕ, 1 ≤ M →
      ∑ q ∈ Finset.Icc 1 M, (vaughanWeight k q) ^ 2 * ((2 * k : ℝ) ^ q.primeFactors.card) ≤
        C * (Real.log ((M : ℝ) + 2)) ^ c₀ := by
  let c₀ : ℝ := 4 * (k : ℝ) ^ 3 + 2 * (k : ℝ) ^ 2
  have hc₀_pos : 0 < c₀ := by
    have hk0 : (0 : ℝ) < k := Nat.cast_pos.mpr hk
    dsimp only [c₀]
    positivity
  let B₁ : ℝ := 1 + 2 * (Real.log 4 + 4) / Real.log 2 - Real.log (Real.log 2)
  refine ⟨Real.exp (c₀ * B₁), Real.exp_pos _, c₀, hc₀_pos, fun M hM ↦ ?_⟩
  let N : ℕ := ∏ p ∈ Nat.primesLE M, p ^ Nat.log p M
  have hN_ne : N ≠ 0 := Finset.prod_ne_zero_iff.mpr fun p hp ↦
    pow_ne_zero _ (Nat.prime_of_mem_primesLE hp).ne_zero
  have hsub_div : Finset.Icc 1 M ⊆ N.divisors := fun q hq ↦ by
    rw [Finset.mem_Icc] at hq
    exact Nat.mem_divisors.mpr ⟨dvd_prod_primesLE_log hq.1 hq.2, hN_ne⟩
  have hle_div : ∑ q ∈ Finset.Icc 1 M, vaughanSqTwisted k q ≤
      ∑ q ∈ N.divisors, vaughanSqTwisted k q :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub_div fun _ _ _ ↦ vaughanSqTwisted_nonneg k _
  have heuler := sum_divisors_prod_pow_eq_prod_Iic
    (f := vaughanSqTwisted k) (vaughanSqTwisted_one hk)
    (fun {m n} hmn ↦ vaughanSqTwisted_mul_of_coprime hmn)
    (Nat.primesLE M) (fun _ hp ↦ Nat.prime_of_mem_primesLE hp) (fun p ↦ Nat.log p M)
  have hprod_le : ∏ p ∈ Nat.primesLE M, ∑ e ∈ Finset.Iic (Nat.log p M), vaughanSqTwisted k (p ^ e) ≤
      ∏ p ∈ Nat.primesLE M, Real.exp (c₀ / p) :=
    Finset.prod_le_prod₀ (fun p _ ↦ Finset.sum_nonneg fun _ _ ↦ vaughanSqTwisted_nonneg k _)
      fun p hp ↦ sum_Iic_vaughanSqTwisted_le_exp hk (Nat.prime_of_mem_primesLE hp)
  have hexp_prod : ∏ p ∈ Nat.primesLE M, Real.exp (c₀ / p) =
      Real.exp (c₀ * ∑ p ∈ Nat.primesLE M, 1 / (p : ℝ)) := by
    rw [← Real.exp_sum, Finset.mul_sum]
    refine congrArg Real.exp (Finset.sum_congr rfl fun p _ ↦ ?_)
    ring
  have hM2_two : (2 : ℝ) ≤ (M : ℝ) + 2 := by
    have : (1 : ℝ) ≤ M := by exact_mod_cast hM
    linarith
  have hlogM2_pos : 0 < Real.log ((M : ℝ) + 2) := Real.log_pos (by linarith)
  have hsum_recip_le : ∑ p ∈ Nat.primesLE M, 1 / (p : ℝ) ≤
      Real.log (Real.log ((M : ℝ) + 2)) + B₁ := by
    have hmono : ∑ p ∈ Nat.primesLE M, 1 / (p : ℝ) ≤
        ∑ p ∈ Nat.primesLE ⌊(M : ℝ) + 2⌋₊, 1 / (p : ℝ) := by
      refine Finset.sum_le_sum_of_subset_of_nonneg (Nat.primesLE_mono ?_)
        (fun _ _ _ ↦ by positivity)
      exact Nat.le_floor (by exact_mod_cast (by omega : M ≤ M + 2))
    exact hmono.trans (sum_primesLE_inv_le_log_log hM2_two)
  have harg_le : c₀ * ∑ p ∈ Nat.primesLE M, 1 / (p : ℝ) ≤
      c₀ * B₁ + c₀ * Real.log (Real.log ((M : ℝ) + 2)) := by
    have hmul := mul_le_mul_of_nonneg_left hsum_recip_le hc₀_pos.le
    linarith
  have hrhs_eq : Real.exp (c₀ * B₁ + c₀ * Real.log (Real.log ((M : ℝ) + 2))) =
      Real.exp (c₀ * B₁) * (Real.log ((M : ℝ) + 2)) ^ c₀ := by
    rw [Real.exp_add, mul_comm c₀ (Real.log _), ← Real.rpow_def_of_pos hlogM2_pos]
  calc ∑ q ∈ Finset.Icc 1 M, (vaughanWeight k q) ^ 2 * ((2 * k : ℝ) ^ q.primeFactors.card)
      = ∑ q ∈ Finset.Icc 1 M, vaughanSqTwisted k q := by
        refine Finset.sum_congr rfl fun q _ ↦ ?_
        dsimp only [vaughanSqTwisted]
    _ ≤ ∑ q ∈ N.divisors, vaughanSqTwisted k q := hle_div
    _ = ∏ p ∈ Nat.primesLE M, ∑ e ∈ Finset.Iic (Nat.log p M), vaughanSqTwisted k (p ^ e) :=
        heuler
    _ ≤ ∏ p ∈ Nat.primesLE M, Real.exp (c₀ / p) := hprod_le
    _ = Real.exp (c₀ * ∑ p ∈ Nat.primesLE M, 1 / (p : ℝ)) := hexp_prod
    _ ≤ Real.exp (c₀ * B₁ + c₀ * Real.log (Real.log ((M : ℝ) + 2))) :=
        Real.exp_le_exp.mpr harg_le
    _ = Real.exp (c₀ * B₁) * (Real.log ((M : ℝ) + 2)) ^ c₀ := hrhs_eq

end VaughanWeightSum

/-! ### Short-interval prime-pair congruence count -/

section PrimePairModEq

private lemma card_filter_pow_eq_one_zmod_prime_pow_le {p e k : ℕ} [NeZero (p ^ e)]
    (hp : p.Prime) (hk : 1 ≤ k) :
    (Finset.univ.filter fun w : (ZMod (p ^ e))ˣ ↦ w ^ k = 1).card ≤ 2 * k := by
  classical
  by_cases hp2 : p = 2
  · subst hp2
    let H : Subgroup (ZMod (2 ^ e))ˣ := Subgroup.zpowers (-1)
    let Q := (ZMod (2 ^ e))ˣ ⧸ H
    have hcyc : IsCyclic Q := ZMod.isCyclic_units_two_pow_quotient_neg_one e
    let S : Finset (ZMod (2 ^ e))ˣ := Finset.univ.filter fun w ↦ w ^ k = 1
    let SQ : Finset Q := Finset.univ.filter fun q ↦ q ^ k = 1
    have hmaps : ∀ w ∈ S, (QuotientGroup.mk w : Q) ∈ SQ := fun w hw ↦ by
      rw [Finset.mem_filter] at hw ⊢
      refine ⟨Finset.mem_univ _, ?_⟩
      rw [← QuotientGroup.mk_pow, hw.2, QuotientGroup.mk_one]
    have hfib := Finset.card_eq_sum_card_fiberwise (f := (QuotientGroup.mk : _ → Q)) hmaps
    have hfiber_le : ∀ q ∈ SQ, (S.filter fun w ↦ (QuotientGroup.mk w : Q) = q).card ≤ 2 := by
      intro q _
      set Fq := S.filter fun w ↦ (QuotientGroup.mk w : Q) = q
      rcases Fq.eq_empty_or_nonempty with h_empty | ⟨w₀, hw₀⟩
      · simp [h_empty]
      · have hw₀_q : (QuotientGroup.mk w₀ : Q) = q := (Finset.mem_filter.mp hw₀).2
        have hsub : Fq ⊆ ({w₀, -w₀} : Finset (ZMod (2 ^ e))ˣ) := by
          intro w hw
          have hw_q : (QuotientGroup.mk w : Q) = QuotientGroup.mk w₀ :=
            (Finset.mem_filter.mp hw).2.trans hw₀_q.symm
          have hmemH : w₀⁻¹ * w ∈ H := QuotientGroup.eq.mp hw_q.symm
          rw [Subgroup.mem_zpowers_iff] at hmemH
          rcases hmemH with ⟨m, hm⟩
          have hneg1 : (-1 : (ZMod (2 ^ e))ˣ) ^ m = 1 ∨ (-1 : (ZMod (2 ^ e))ˣ) ^ m = -1 := by
            rw [neg_one_zpow_eq_ite]
            split_ifs <;> simp
          rw [Finset.mem_insert, Finset.mem_singleton]
          rcases hneg1 with h1 | h1
          · left
            have : w₀⁻¹ * w = 1 := hm.symm.trans h1
            exact inv_mul_eq_one.mp this |>.symm
          · right
            have : w₀⁻¹ * w = -1 := hm.symm.trans h1
            have hw_eq : w = w₀ * (-1) := eq_mul_of_inv_mul_eq this
            simpa [mul_neg_one] using hw_eq
        exact (Finset.card_le_card hsub).trans Finset.card_le_two
    have hSQ_le : SQ.card ≤ k := IsCyclic.card_pow_eq_one_le hk
    calc S.card
        = ∑ q ∈ SQ, (S.filter fun w ↦ (QuotientGroup.mk w : Q) = q).card := hfib
      _ ≤ ∑ _q ∈ SQ, 2 := Finset.sum_le_sum hfiber_le
      _ = SQ.card * 2 := by simp
      _ ≤ k * 2 := Nat.mul_le_mul_right 2 hSQ_le
      _ = 2 * k := mul_comm k 2
  · have hcyc : IsCyclic (ZMod (p ^ e))ˣ := ZMod.isCyclic_units_of_prime_pow p hp hp2 e
    exact (IsCyclic.card_pow_eq_one_le hk).trans (by omega)

private lemma card_filter_pow_eq_one_zmod_le {q k : ℕ} [NeZero q] (hq : 1 ≤ q) (hk : 1 ≤ k) :
    (Finset.univ.filter fun w : (ZMod q)ˣ ↦ w ^ k = 1).card ≤ (2 * k) ^ q.primeFactors.card := by
  classical
  have hq0 : q ≠ 0 := by omega
  have hne_pf : ∀ p : q.primeFactors, NeZero ((p : ℕ) ^ q.factorization p) := fun p ↦
    ⟨pow_ne_zero _ (Nat.prime_of_mem_primeFactors p.2).ne_zero⟩
  let e : (ZMod q)ˣ ≃* Π p : q.primeFactors, (ZMod ((p : ℕ) ^ q.factorization p))ˣ :=
    (Units.mapEquiv (ZMod.equivPi q hq0).toMulEquiv).trans MulEquiv.piUnits
  let S : Finset (ZMod q)ˣ := Finset.univ.filter fun w ↦ w ^ k = 1
  let T : Finset (Π p : q.primeFactors, (ZMod ((p : ℕ) ^ q.factorization p))ˣ) :=
    Fintype.piFinset fun p ↦ Finset.univ.filter fun u ↦ u ^ k = 1
  have hbij : S.card = T.card := by
    refine Finset.card_bij (fun w _ ↦ e w) ?_ ?_ ?_
    · intro w hw
      rw [Finset.mem_filter] at hw
      rw [Fintype.mem_piFinset]
      intro p
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      have hpow := congrArg (fun x ↦ x p) (map_pow e w k)
      rw [hw.2, map_one] at hpow
      exact hpow.symm
    · intro w₁ _ w₂ _ heq
      exact e.injective heq
    · intro f hf
      rw [Fintype.mem_piFinset] at hf
      refine ⟨e.symm f, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, e.apply_symm_apply f⟩
      apply e.injective
      rw [map_pow, e.apply_symm_apply, map_one]
      exact funext fun p ↦ (Finset.mem_filter.mp (hf p)).2
  rw [hbij, Fintype.card_piFinset]
  calc ∏ p : q.primeFactors,
        (Finset.univ.filter fun u : (ZMod ((p : ℕ) ^ q.factorization p))ˣ ↦ u ^ k = 1).card
      ≤ ∏ _p : q.primeFactors, (2 * k) := Finset.prod_le_prod fun p _ ↦
        card_filter_pow_eq_one_zmod_prime_pow_le (Nat.prime_of_mem_primeFactors p.2) hk
    _ = (2 * k) ^ Fintype.card q.primeFactors := by simp
    _ = (2 * k) ^ q.primeFactors.card := by rw [Fintype.card_coe]

private lemma card_filter_pow_eq_const_zmod_le {q k : ℕ} [NeZero q] (hq : 1 ≤ q) (hk : 1 ≤ k)
    (u₁ : (ZMod q)ˣ) :
    (Finset.univ.filter fun u₂ : (ZMod q)ˣ ↦ u₂ ^ k = u₁ ^ k).card ≤
      (2 * k) ^ q.primeFactors.card := by
  classical
  have hbij : (Finset.univ.filter fun u₂ : (ZMod q)ˣ ↦ u₂ ^ k = u₁ ^ k).card =
      (Finset.univ.filter fun w : (ZMod q)ˣ ↦ w ^ k = 1).card := by
    refine Finset.card_bij (fun u₂ _ ↦ u₂ * u₁⁻¹) ?_ ?_ ?_
    · intro u₂ hu₂
      rw [Finset.mem_filter] at hu₂ ⊢
      refine ⟨Finset.mem_univ _, ?_⟩
      rw [mul_pow, hu₂.2, inv_pow, mul_inv_cancel]
    · intro u₂ _ v₂ _ heq
      exact mul_right_cancel heq
    · intro w hw
      rw [Finset.mem_filter] at hw
      refine ⟨w * u₁, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, by simp⟩
      rw [mul_pow, hw.2, one_mul]
  rw [hbij]
  exact card_filter_pow_eq_one_zmod_le hq hk

private lemma card_filter_Ioc_mod_eq_le (A B q r : ℕ) (hq : 1 ≤ q) :
    ((Finset.Ioc A B).filter fun m ↦ m % q = r % q).card ≤
      if A < B then (B - A - 1) / q + 1 else 0 := by
  split_ifs with hAB
  · have hmaps : Set.MapsTo (fun m ↦ (m - (A + 1)) / q)
        (((Finset.Ioc A B).filter fun m ↦ m % q = r % q) : Set ℕ)
        ((Finset.range ((B - A - 1) / q + 1)) : Set ℕ) := by
      intro m hm
      rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_Ioc] at hm
      rw [Finset.mem_coe, Finset.mem_range]
      exact Nat.lt_succ_of_le (Nat.div_le_div_right (by omega))
    have hinj : Set.InjOn (fun m ↦ (m - (A + 1)) / q)
        (((Finset.Ioc A B).filter fun m ↦ m % q = r % q) : Set ℕ) := by
      intro m₁ hm₁ m₂ hm₂ heq
      rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_Ioc] at hm₁ hm₂
      dsimp only at heq
      have hdiv₁ := Nat.div_add_mod (m₁ - (A + 1)) q
      have hdiv₂ := Nat.div_add_mod (m₂ - (A + 1)) q
      have hs₁ : (m₁ - (A + 1)) % q < q := Nat.mod_lt _ hq
      have hs₂ : (m₂ - (A + 1)) % q < q := Nat.mod_lt _ hq
      have hdvd : (q : ℤ) ∣ (m₁ : ℤ) - (m₂ : ℤ) := by
        rw [← Int.modEq_iff_dvd]
        exact Int.natCast_modEq_iff.mpr (hm₂.2.trans hm₁.2.symm)
      have h1n : m₁ = A + 1 + q * ((m₁ - (A + 1)) / q) + (m₁ - (A + 1)) % q := by omega
      have h2n : m₂ = A + 1 + q * ((m₂ - (A + 1)) / q) + (m₂ - (A + 1)) % q := by omega
      have hsub_z : (m₁ : ℤ) - (m₂ : ℤ) =
          (((m₁ - (A + 1)) % q : ℕ) : ℤ) - (((m₂ - (A + 1)) % q : ℕ) : ℤ) := by
        have h1z : (m₁ : ℤ) = (A : ℤ) + 1 + (q : ℤ) * (((m₁ - (A + 1)) / q : ℕ) : ℤ) +
            (((m₁ - (A + 1)) % q : ℕ) : ℤ) := by exact_mod_cast h1n
        have h2z : (m₂ : ℤ) = (A : ℤ) + 1 + (q : ℤ) * (((m₂ - (A + 1)) / q : ℕ) : ℤ) +
            (((m₂ - (A + 1)) % q : ℕ) : ℤ) := by exact_mod_cast h2n
        rw [h1z, h2z, heq]
        ring
      rw [hsub_z] at hdvd
      rcases hdvd with ⟨c, hc⟩
      have hc0 : c = 0 := by
        by_contra hne
        have h1 : (q : ℤ) ≤ |(q : ℤ) * c| := by
          rw [abs_mul, abs_of_nonneg (Int.natCast_nonneg q)]
          nlinarith [Int.one_le_abs hne]
        have h2 : |(((m₁ - (A + 1)) % q : ℕ) : ℤ) - (((m₂ - (A + 1)) % q : ℕ) : ℤ)| < q := by
          rw [abs_lt]
          omega
        linarith [congrArg abs hc]
      rw [hc0, mul_zero] at hc
      omega
    calc ((Finset.Ioc A B).filter fun m ↦ m % q = r % q).card
        ≤ (Finset.range ((B - A - 1) / q + 1)).card :=
          Finset.card_le_card_of_injOn _ hmaps hinj
      _ = (B - A - 1) / q + 1 := Finset.card_range _
  · have h_empty : Finset.Ioc A B = ∅ := Finset.Ioc_eq_empty hAB
    simp [h_empty]

private lemma card_filter_Ioc_mod_eq_real_le {q r : ℕ} (hq : 1 ≤ q) {x y : ℝ}
    (hx : 0 ≤ x) (hqy : (q : ℝ) ≤ y) :
    (((Finset.Ioc ⌊x⌋₊ ⌊x + y⌋₊).filter fun m ↦ m % q = r % q).card : ℝ) ≤ 2 * y / q := by
  have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr hq
  have hnat := card_filter_Ioc_mod_eq_le ⌊x⌋₊ ⌊x + y⌋₊ q r hq
  split_ifs at hnat with hlt
  · have hcast : (((Finset.Ioc ⌊x⌋₊ ⌊x + y⌋₊).filter fun m ↦ m % q = r % q).card : ℝ) ≤
        (((⌊x + y⌋₊ - ⌊x⌋₊ - 1) / q + 1 : ℕ) : ℝ) := by exact_mod_cast hnat
    have hdiv_le : (((⌊x + y⌋₊ - ⌊x⌋₊ - 1) / q : ℕ) : ℝ) ≤
        ((⌊x + y⌋₊ - ⌊x⌋₊ - 1 : ℕ) : ℝ) / q := Nat.cast_div_le
    have hsub_lt : ((⌊x + y⌋₊ - ⌊x⌋₊ - 1 : ℕ) : ℝ) < y := by
      have h1 : ((⌊x + y⌋₊ - ⌊x⌋₊ - 1 : ℕ) : ℝ) = (⌊x + y⌋₊ : ℝ) - (⌊x⌋₊ : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega), Nat.cast_sub hlt.le, Nat.cast_one]
      have h2 : (⌊x + y⌋₊ : ℝ) ≤ x + y := Nat.floor_le (by linarith)
      have h3 : x < (⌊x⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one x
      linarith
    have h1_le : 1 ≤ y / q := (one_le_div hq_pos).mpr hqy
    calc (((Finset.Ioc ⌊x⌋₊ ⌊x + y⌋₊).filter fun m ↦ m % q = r % q).card : ℝ)
        ≤ (((⌊x + y⌋₊ - ⌊x⌋₊ - 1) / q : ℕ) : ℝ) + 1 := by push_cast at hcast; exact hcast
      _ ≤ ((⌊x + y⌋₊ - ⌊x⌋₊ - 1 : ℕ) : ℝ) / q + 1 := by linarith
      _ ≤ y / q + 1 := by gcongr
      _ ≤ y / q + y / q := by linarith
      _ = 2 * y / q := by ring
  · simp only [Nat.le_zero] at hnat
    rw [hnat, Nat.cast_zero]
    have hy0 : 0 ≤ y := (Nat.cast_nonneg q).trans hqy
    positivity

private lemma card_primes_Ioc_real_le {x y : ℝ} (hx : 0 ≤ x) (hy : 1 ≤ y) :
    (((Finset.Ioc ⌊x⌋₊ ⌊x + y⌋₊).filter Nat.Prime).card : ℝ) ≤ 2 * y := by
  have hle1 : ((Finset.Ioc ⌊x⌋₊ ⌊x + y⌋₊).filter Nat.Prime).card ≤ ⌊x + y⌋₊ - ⌊x⌋₊ :=
    (Finset.card_filter_le _ _).trans (by rw [Nat.card_Ioc])
  by_cases hlt : ⌊x⌋₊ < ⌊x + y⌋₊
  · have hcast : (((Finset.Ioc ⌊x⌋₊ ⌊x + y⌋₊).filter Nat.Prime).card : ℝ) ≤
        (⌊x + y⌋₊ : ℝ) - (⌊x⌋₊ : ℝ) := by
      rw [← Nat.cast_sub hlt.le]
      exact_mod_cast hle1
    have h2 : (⌊x + y⌋₊ : ℝ) ≤ x + y := Nat.floor_le (by linarith)
    have h3 : x < (⌊x⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one x
    linarith
  · have hzero : ⌊x + y⌋₊ - ⌊x⌋₊ = 0 := by omega
    rw [hzero, Nat.le_zero] at hle1
    rw [hle1, Nat.cast_zero]
    linarith

/-- For $k \ge 1$, $q \ge 1$, and $2 \le x$ with $q \le y \le x$, the number of prime pairs
$(p_1, p_2)$ in $(\lfloor x \rfloor_+, \lfloor x + y \rfloor_+]$ satisfying
$p_1^k \equiv p_2^k \pmod q$ is at most $4 (2k)^{\omega(q)} y^2 / q$. -/
theorem card_prime_pairs_pow_modEq_le {k q : ℕ} (hk : 1 ≤ k) (hq : 1 ≤ q)
    {x y : ℝ} (hx : 2 ≤ x) (hqy : (q : ℝ) ≤ y) (hyx : y ≤ x) :
    (((((Finset.Ioc ⌊x⌋₊ ⌊x + y⌋₊).filter Nat.Prime) ×ˢ
          ((Finset.Ioc ⌊x⌋₊ ⌊x + y⌋₊).filter Nat.Prime)).filter
        fun ab ↦ ab.1 ^ k ≡ ab.2 ^ k [MOD q]).card : ℝ) ≤
      4 * (2 * (k : ℝ)) ^ q.primeFactors.card * y ^ 2 / (q : ℝ) := by
  classical
  have hx0 : 0 ≤ x := by linarith
  have hy1 : 1 ≤ y := (by exact_mod_cast hq : (1 : ℝ) ≤ q).trans hqy
  have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr hq
  have : NeZero q := ⟨by omega⟩
  let P : Finset ℕ := (Finset.Ioc ⌊x⌋₊ ⌊x + y⌋₊).filter Nat.Prime
  have hcop_P : ∀ p ∈ P, Nat.Coprime p q := by
    intro p hp
    rw [Finset.mem_filter, Finset.mem_Ioc] at hp
    have hxp : x < (p : ℝ) := (Nat.floor_lt hx0).mp hp.1.1
    have hqp : q < p := by exact_mod_cast (by linarith : (q : ℝ) < p)
    exact hp.2.coprime_iff_not_dvd.mpr fun hdvd ↦
      by have := Nat.le_of_dvd hq hdvd; omega
  have hcard_split : ((P ×ˢ P).filter fun ab ↦ ab.1 ^ k ≡ ab.2 ^ k [MOD q]).card =
      ∑ p₁ ∈ P, (P.filter fun p₂ ↦ p₁ ^ k ≡ p₂ ^ k [MOD q]).card := by
    rw [Finset.card_filter, Finset.sum_product]
    refine Finset.sum_congr rfl fun p₁ _ ↦ ?_
    rw [Finset.card_filter]
  have hfiber_le : ∀ p₁ ∈ P,
      ((P.filter fun p₂ ↦ p₁ ^ k ≡ p₂ ^ k [MOD q]).card : ℝ) ≤
        (2 * (k : ℝ)) ^ q.primeFactors.card * (2 * y / q) := by
    intro p₁ hp₁
    let u₁ : (ZMod q)ˣ := ZMod.unitOfCoprime p₁ (hcop_P p₁ hp₁)
    let U₁ : Finset (ZMod q)ˣ := Finset.univ.filter fun u₂ ↦ u₂ ^ k = u₁ ^ k
    have hsub : P.filter (fun p₂ ↦ p₁ ^ k ≡ p₂ ^ k [MOD q]) ⊆
        U₁.biUnion fun u₂ ↦ (Finset.Ioc ⌊x⌋₊ ⌊x + y⌋₊).filter
          (fun m ↦ m % q = u₂.val.val % q) := by
      intro p₂ hp₂
      rw [Finset.mem_filter] at hp₂
      let u₂ : (ZMod q)ˣ := ZMod.unitOfCoprime p₂ (hcop_P p₂ hp₂.1)
      have hu₂_pow : u₂ ^ k = u₁ ^ k := by
        ext
        simp only [Units.val_pow_eq_pow_val, u₂, u₁, ZMod.coe_unitOfCoprime]
        rw [← Nat.cast_pow, ← Nat.cast_pow, ZMod.natCast_eq_natCast_iff]
        exact hp₂.2.symm
      have hmod : p₂ % q = u₂.val.val % q := by
        have hcast : (p₂ : ZMod q) = ((u₂.val.val : ℕ) : ZMod q) := by
          simp [u₂]
        exact (ZMod.natCast_eq_natCast_iff p₂ u₂.val.val q).mp hcast
      exact Finset.mem_biUnion.mpr ⟨u₂, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu₂_pow⟩,
        Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hp₂.1).1, hmod⟩⟩
    have hnat_le := (Finset.card_le_card hsub).trans Finset.card_biUnion_le
    calc ((P.filter fun p₂ ↦ p₁ ^ k ≡ p₂ ^ k [MOD q]).card : ℝ)
        ≤ ∑ u₂ ∈ U₁, (((Finset.Ioc ⌊x⌋₊ ⌊x + y⌋₊).filter
            fun m ↦ m % q = u₂.val.val % q).card : ℝ) := by exact_mod_cast hnat_le
      _ ≤ ∑ _u₂ ∈ U₁, (2 * y / q) :=
          Finset.sum_le_sum fun u₂ _ ↦ card_filter_Ioc_mod_eq_real_le hq hx0 hqy
      _ = (U₁.card : ℝ) * (2 * y / q) := by simp
      _ ≤ (2 * (k : ℝ)) ^ q.primeFactors.card * (2 * y / q) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          exact_mod_cast card_filter_pow_eq_const_zmod_le hq hk u₁
  have hP_le : (P.card : ℝ) ≤ 2 * y := card_primes_Ioc_real_le hx0 hy1
  calc (((P ×ˢ P).filter fun ab ↦ ab.1 ^ k ≡ ab.2 ^ k [MOD q]).card : ℝ)
      = ∑ p₁ ∈ P, ((P.filter fun p₂ ↦ p₁ ^ k ≡ p₂ ^ k [MOD q]).card : ℝ) := by
        rw [hcard_split]; push_cast; rfl
    _ ≤ ∑ _p₁ ∈ P, (2 * (k : ℝ)) ^ q.primeFactors.card * (2 * y / q) :=
        Finset.sum_le_sum hfiber_le
    _ = (P.card : ℝ) * ((2 * (k : ℝ)) ^ q.primeFactors.card * (2 * y / q)) := by simp
    _ ≤ (2 * y) * ((2 * (k : ℝ)) ^ q.primeFactors.card * (2 * y / q)) :=
        mul_le_mul_of_nonneg_right hP_le (by positivity)
    _ = 4 * (2 * (k : ℝ)) ^ q.primeFactors.card * y ^ 2 / (q : ℝ) := by ring

end PrimePairModEq

/-! ### Discrete Fourier orthogonality and reduced-residue $L^2$ estimate -/

section ReducedResidueL2

private lemma sum_Icc_stdExp_div_eq {q : ℕ} (hq : 1 ≤ q) (m n : ℕ) :
    ∑ a ∈ Finset.Icc 1 q, stdExp ((a : ℝ) * ((m : ℝ) - (n : ℝ)) / q) =
      if m ≡ n [MOD q] then (q : ℂ) else 0 := by
  have hne0 : q ≠ 0 := by omega
  have : NeZero q := ⟨hne0⟩
  have hterm : ∀ a ∈ Finset.Icc 1 q,
      stdExp ((a : ℝ) * ((m : ℝ) - (n : ℝ)) / q) =
        ZMod.stdAddChar ((a : ZMod q) * ((m : ZMod q) - (n : ZMod q))) := fun a _ ↦ by
    rw [show (a : ℝ) * ((m : ℝ) - (n : ℝ)) / q =
        (((a : ℤ) * ((m : ℤ) - (n : ℤ)) : ℤ) : ℝ) / q by push_cast; ring,
      stdExp_div_eq_stdAddChar]
    push_cast
    rfl
  rw [Finset.sum_congr rfl hterm]
  have hbij : ∑ a ∈ Finset.Icc 1 q, ZMod.stdAddChar ((a : ZMod q) * ((m : ZMod q) - (n : ZMod q))) =
      ∑ x : ZMod q, ZMod.stdAddChar (x * ((m : ZMod q) - (n : ZMod q))) := by
    refine Finset.sum_bij (fun a _ ↦ (a : ZMod q)) (fun _ _ ↦ Finset.mem_univ _) ?_ ?_ ?_
    · intro a₁ ha₁ a₂ ha₂ heq
      rw [Finset.mem_Icc] at ha₁ ha₂
      have hmod : a₁ % q = a₂ % q := (ZMod.natCast_eq_natCast_iff a₁ a₂ q).mp heq
      rcases eq_or_lt_of_le ha₁.2 with rfl | hlt₁
      · rw [Nat.mod_self] at hmod
        rcases eq_or_lt_of_le ha₂.2 with rfl | hlt₂
        · rfl
        · rw [Nat.mod_eq_of_lt hlt₂] at hmod; omega
      · rw [Nat.mod_eq_of_lt hlt₁] at hmod
        rcases eq_or_lt_of_le ha₂.2 with rfl | hlt₂
        · rw [Nat.mod_self] at hmod; omega
        · rw [Nat.mod_eq_of_lt hlt₂] at hmod; exact hmod
    · intro x _
      by_cases hx0 : x = 0
      · subst hx0
        exact ⟨q, Finset.mem_Icc.mpr ⟨hq, le_rfl⟩, by simp⟩
      · have hval_lt : x.val < q := ZMod.val_lt x
        have hval_ne0 : x.val ≠ 0 := fun h ↦ hx0 (by rw [← ZMod.natCast_zmod_val x, h]; simp)
        exact ⟨x.val, Finset.mem_Icc.mpr ⟨by omega, hval_lt.le⟩, ZMod.natCast_zmod_val x⟩
    · intro _ _; rfl
  rw [hbij, AddChar.sum_mulShift ((m : ZMod q) - (n : ZMod q)) (ZMod.isPrimitive_stdAddChar q),
    ZMod.card]
  by_cases hmod : m ≡ n [MOD q]
  · have hz : (m : ZMod q) - (n : ZMod q) = 0 :=
      sub_eq_zero.mpr ((ZMod.natCast_eq_natCast_iff m n q).mpr hmod)
    simp [hmod, hz]
  · have hnz : (m : ZMod q) - (n : ZMod q) ≠ 0 :=
      fun hz ↦ hmod ((ZMod.natCast_eq_natCast_iff m n q).mp (sub_eq_zero.mp hz))
    simp [hmod, hnz]

/-- For $k \ge 1$, $q \ge 1$, $2 \le x$, $q \le y \le x$, and any $\beta, \gamma \in \mathbb{R}$,
$\sum_{1 \le a \le q,\, \gcd(a, q) = 1} \left|\sum_{x < p \le x + y}
  (\log p)\, e\bigl((a/q + \beta + \gamma) p^k\bigr)\right|^2 \le
  4 y^2 (\log(2x))^2 (2k)^{\omega(q)}$. -/
theorem sum_coprime_norm_primeShortExpSum_sq_le {k q : ℕ} (hk : 1 ≤ k) (hq : 1 ≤ q)
    {x y : ℝ} (hx : 2 ≤ x) (hqy : (q : ℝ) ≤ y) (hyx : y ≤ x) (β γ : ℝ) :
    ∑ a ∈ (Finset.Icc 1 q).filter (Nat.Coprime · q),
        ‖∑ p ∈ (Finset.Ioc ⌊x⌋₊ ⌊x + y⌋₊).filter Nat.Prime,
          (Real.log (p : ℝ) : ℂ) * stdExp (((a : ℝ) / q + β + γ) * (p : ℝ) ^ k)‖ ^ 2 ≤
      4 * y ^ 2 * (Real.log (2 * x)) ^ 2 * (2 * (k : ℝ)) ^ q.primeFactors.card := by
  have hx0 : 0 ≤ x := by linarith
  have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr hq
  let P : Finset ℕ := (Finset.Ioc ⌊x⌋₊ ⌊x + y⌋₊).filter Nat.Prime
  let S : ℝ → ℂ := fun α ↦ ∑ p ∈ P, (Real.log (p : ℝ) : ℂ) * stdExp (α * (p : ℝ) ^ k)
  have hle_all : ∑ a ∈ (Finset.Icc 1 q).filter (Nat.Coprime · q), ‖S ((a : ℝ) / q + β + γ)‖ ^ 2 ≤
      ∑ a ∈ Finset.Icc 1 q, ‖S ((a : ℝ) / q + β + γ)‖ ^ 2 :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ ↦ sq_nonneg _
  have hsq_expand : ∀ α : ℝ, ((‖S α‖ ^ 2 : ℝ) : ℂ) =
      ∑ p₁ ∈ P, ∑ p₂ ∈ P, ((Real.log (p₁ : ℝ) * Real.log (p₂ : ℝ) : ℝ) : ℂ) *
        stdExp (α * ((p₁ : ℝ) ^ k - (p₂ : ℝ) ^ k)) := fun α ↦ by
    have hnorm : ((‖S α‖ ^ 2 : ℝ) : ℂ) = S α * star (S α) := by
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    rw [hnorm]
    dsimp only [S]
    rw [star_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun p₁ _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun p₂ _ ↦ ?_
    rw [star_mul', Complex.star_def, Complex.conj_ofReal, ← Complex.star_def, star_stdExp]
    have hexp : stdExp (α * (p₁ : ℝ) ^ k) * stdExp (-(α * (p₂ : ℝ) ^ k)) =
        stdExp (α * ((p₁ : ℝ) ^ k - (p₂ : ℝ) ^ k)) := by
      rw [← stdExp_add]
      congr 1
      ring
    rw [← hexp]
    push_cast
    ring
  have hsum_cast : ((∑ a ∈ Finset.Icc 1 q, ‖S ((a : ℝ) / q + β + γ)‖ ^ 2 : ℝ) : ℂ) =
      ∑ x_pair ∈ (P ×ˢ P).filter (fun ab ↦ ab.1 ^ k ≡ ab.2 ^ k [MOD q]),
        ((Real.log (x_pair.1 : ℝ) * Real.log (x_pair.2 : ℝ) : ℝ) : ℂ) *
          stdExp ((β + γ) * ((x_pair.1 : ℝ) ^ k - (x_pair.2 : ℝ) ^ k)) * (q : ℂ) := by
    rw [Complex.ofReal_sum]
    simp_rw [hsq_expand]
    rw [Finset.sum_comm]
    have hswap₂ : ∀ p₁ ∈ P, ∑ a ∈ Finset.Icc 1 q, ∑ p₂ ∈ P,
          ((Real.log (p₁ : ℝ) * Real.log (p₂ : ℝ) : ℝ) : ℂ) *
            stdExp (((a : ℝ) / q + β + γ) * ((p₁ : ℝ) ^ k - (p₂ : ℝ) ^ k)) =
        ∑ p₂ ∈ P, ∑ a ∈ Finset.Icc 1 q,
          ((Real.log (p₁ : ℝ) * Real.log (p₂ : ℝ) : ℝ) : ℂ) *
            stdExp (((a : ℝ) / q + β + γ) * ((p₁ : ℝ) ^ k - (p₂ : ℝ) ^ k)) := fun _ _ ↦
      Finset.sum_comm
    rw [Finset.sum_congr rfl hswap₂]
    have hinner : ∀ p₁ ∈ P, ∀ p₂ ∈ P,
        (∑ a ∈ Finset.Icc 1 q,
          ((Real.log (p₁ : ℝ) * Real.log (p₂ : ℝ) : ℝ) : ℂ) *
            stdExp (((a : ℝ) / q + β + γ) * ((p₁ : ℝ) ^ k - (p₂ : ℝ) ^ k))) =
        if p₁ ^ k ≡ p₂ ^ k [MOD q] then
          ((Real.log (p₁ : ℝ) * Real.log (p₂ : ℝ) : ℝ) : ℂ) *
            stdExp ((β + γ) * ((p₁ : ℝ) ^ k - (p₂ : ℝ) ^ k)) * (q : ℂ)
        else 0 := fun p₁ _ p₂ _ ↦ by
      have hfac : ∀ a ∈ Finset.Icc 1 q,
          ((Real.log (p₁ : ℝ) * Real.log (p₂ : ℝ) : ℝ) : ℂ) *
            stdExp (((a : ℝ) / q + β + γ) * ((p₁ : ℝ) ^ k - (p₂ : ℝ) ^ k)) =
          ((Real.log (p₁ : ℝ) * Real.log (p₂ : ℝ) : ℝ) : ℂ) *
            stdExp ((β + γ) * ((p₁ : ℝ) ^ k - (p₂ : ℝ) ^ k)) *
            stdExp ((a : ℝ) * (((p₁ ^ k : ℕ) : ℝ) - ((p₂ ^ k : ℕ) : ℝ)) / q) := fun a _ ↦ by
        rw [mul_assoc, ← stdExp_add]
        congr 2
        push_cast
        ring
      rw [Finset.sum_congr rfl hfac, ← Finset.mul_sum, sum_Icc_stdExp_div_eq hq (p₁ ^ k) (p₂ ^ k)]
      split_ifs <;> simp
    have hcongr : ∑ p₁ ∈ P, ∑ p₂ ∈ P, ∑ a ∈ Finset.Icc 1 q,
          ((Real.log (p₁ : ℝ) * Real.log (p₂ : ℝ) : ℝ) : ℂ) *
            stdExp (((a : ℝ) / q + β + γ) * ((p₁ : ℝ) ^ k - (p₂ : ℝ) ^ k)) =
        ∑ p₁ ∈ P, ∑ p₂ ∈ P,
          if p₁ ^ k ≡ p₂ ^ k [MOD q] then
            ((Real.log (p₁ : ℝ) * Real.log (p₂ : ℝ) : ℝ) : ℂ) *
              stdExp ((β + γ) * ((p₁ : ℝ) ^ k - (p₂ : ℝ) ^ k)) * (q : ℂ)
          else 0 :=
      Finset.sum_congr rfl fun p₁ hp₁ ↦ Finset.sum_congr rfl fun p₂ hp₂ ↦ hinner p₁ hp₁ p₂ hp₂
    rw [hcongr, ← Finset.sum_product', ← Finset.sum_filter]
  have hsum_nonneg : 0 ≤ ∑ a ∈ Finset.Icc 1 q, ‖S ((a : ℝ) / q + β + γ)‖ ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hterm_norm : ∀ ab ∈ (P ×ˢ P).filter (fun ab ↦ ab.1 ^ k ≡ ab.2 ^ k [MOD q]),
      ‖((Real.log (ab.1 : ℝ) * Real.log (ab.2 : ℝ) : ℝ) : ℂ) *
        stdExp ((β + γ) * ((ab.1 : ℝ) ^ k - (ab.2 : ℝ) ^ k)) * (q : ℂ)‖ ≤
      (Real.log (2 * x)) ^ 2 * (q : ℝ) := by
    rintro ⟨p₁, p₂⟩ hab
    rw [Finset.mem_filter, Finset.mem_product] at hab
    have hp₁_mem := (Finset.mem_filter.mp hab.1.1)
    have hp₂_mem := (Finset.mem_filter.mp hab.1.2)
    have hp₁_le : (p₁ : ℝ) ≤ 2 * x := by
      have h1 : (p₁ : ℝ) ≤ x + y :=
        (Nat.cast_le.mpr (Finset.mem_Ioc.mp hp₁_mem.1).2).trans (Nat.floor_le (by linarith))
      linarith
    have hp₂_le : (p₂ : ℝ) ≤ 2 * x := by
      have h2 : (p₂ : ℝ) ≤ x + y :=
        (Nat.cast_le.mpr (Finset.mem_Ioc.mp hp₂_mem.1).2).trans (Nat.floor_le (by linarith))
      linarith
    have hp₁_pos : 0 < (p₁ : ℝ) := Nat.cast_pos.mpr hp₁_mem.2.pos
    have hp₂_pos : 0 < (p₂ : ℝ) := Nat.cast_pos.mpr hp₂_mem.2.pos
    have hlog₁_nn : 0 ≤ Real.log (p₁ : ℝ) := Real.log_natCast_nonneg p₁
    have hlog₂_nn : 0 ≤ Real.log (p₂ : ℝ) := Real.log_natCast_nonneg p₂
    have hlog₁_le : Real.log (p₁ : ℝ) ≤ Real.log (2 * x) := Real.log_le_log hp₁_pos hp₁_le
    have hlog₂_le : Real.log (p₂ : ℝ) ≤ Real.log (2 * x) := Real.log_le_log hp₂_pos hp₂_le
    rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_natCast, norm_stdExp, mul_one,
      Real.norm_of_nonneg (mul_nonneg hlog₁_nn hlog₂_nn)]
    have hlog2x_nn : 0 ≤ Real.log (2 * x) := Real.log_nonneg (by linarith)
    refine mul_le_mul_of_nonneg_right ?_ hq_pos.le
    rw [sq]
    exact mul_le_mul hlog₁_le hlog₂_le hlog₂_nn hlog2x_nn
  have hnorm_bound : ∑ a ∈ Finset.Icc 1 q, ‖S ((a : ℝ) / q + β + γ)‖ ^ 2 ≤
      (((P ×ˢ P).filter (fun ab ↦ ab.1 ^ k ≡ ab.2 ^ k [MOD q])).card : ℝ) *
        ((Real.log (2 * x)) ^ 2 * (q : ℝ)) := by
    calc ∑ a ∈ Finset.Icc 1 q, ‖S ((a : ℝ) / q + β + γ)‖ ^ 2
        = ‖((∑ a ∈ Finset.Icc 1 q, ‖S ((a : ℝ) / q + β + γ)‖ ^ 2 : ℝ) : ℂ)‖ := by
          rw [Complex.norm_real, Real.norm_of_nonneg hsum_nonneg]
      _ = ‖∑ x_pair ∈ (P ×ˢ P).filter (fun ab ↦ ab.1 ^ k ≡ ab.2 ^ k [MOD q]),
            ((Real.log (x_pair.1 : ℝ) * Real.log (x_pair.2 : ℝ) : ℝ) : ℂ) *
              stdExp ((β + γ) * ((x_pair.1 : ℝ) ^ k - (x_pair.2 : ℝ) ^ k)) * (q : ℂ)‖ := by
          rw [hsum_cast]
      _ ≤ ∑ x_pair ∈ (P ×ˢ P).filter (fun ab ↦ ab.1 ^ k ≡ ab.2 ^ k [MOD q]),
            ‖((Real.log (x_pair.1 : ℝ) * Real.log (x_pair.2 : ℝ) : ℝ) : ℂ) *
              stdExp ((β + γ) * ((x_pair.1 : ℝ) ^ k - (x_pair.2 : ℝ) ^ k)) * (q : ℂ)‖ :=
          norm_sum_le _ _
      _ ≤ ∑ _x_pair ∈ (P ×ˢ P).filter (fun ab ↦ ab.1 ^ k ≡ ab.2 ^ k [MOD q]),
            (Real.log (2 * x)) ^ 2 * (q : ℝ) := Finset.sum_le_sum hterm_norm
      _ = (((P ×ˢ P).filter (fun ab ↦ ab.1 ^ k ≡ ab.2 ^ k [MOD q])).card : ℝ) *
            ((Real.log (2 * x)) ^ 2 * (q : ℝ)) := by simp
  have hcard := card_prime_pairs_pow_modEq_le hk hq hx hqy hyx
  refine hle_all.trans (hnorm_bound.trans ?_)
  calc (((P ×ˢ P).filter (fun ab ↦ ab.1 ^ k ≡ ab.2 ^ k [MOD q])).card : ℝ) *
        ((Real.log (2 * x)) ^ 2 * (q : ℝ))
      ≤ (4 * (2 * (k : ℝ)) ^ q.primeFactors.card * y ^ 2 / (q : ℝ)) *
          ((Real.log (2 * x)) ^ 2 * (q : ℝ)) :=
        mul_le_mul_of_nonneg_right hcard (by positivity)
    _ = 4 * y ^ 2 * (Real.log (2 * x)) ^ 2 * (2 * (k : ℝ)) ^ q.primeFactors.card := by
        field_simp [hq_pos.ne']

end ReducedResidueL2

/-! ### Yao's major-arc $L^2$ mean-value theorem -/

section YaoMeanValue

private lemma integral_neg_one_one_one_add_mul_abs_inv {D : ℝ} (hD : 0 < D) :
    ∫ β in (-1 : ℝ)..1, (1 + D * |β|)⁻¹ = 2 * D⁻¹ * Real.log (1 + D) := by
  have hcont : Continuous fun β : ℝ ↦ (1 + D * |β|)⁻¹ := by
    refine Continuous.inv₀ (by fun_prop) fun β ↦ ?_
    have : 0 ≤ D * |β| := mul_nonneg hD.le (abs_nonneg β)
    linarith
  have h01 : ∫ β in (0 : ℝ)..1, (1 + D * |β|)⁻¹ = D⁻¹ * Real.log (1 + D) := by
    have hcongr : ∫ β in (0 : ℝ)..1, (1 + D * |β|)⁻¹ = ∫ β in (0 : ℝ)..1, (1 + D * β)⁻¹ := by
      refine intervalIntegral.integral_congr fun β hβ ↦ ?_
      rw [Set.uIcc_of_le zero_le_one] at hβ
      rw [abs_of_nonneg hβ.1]
    have hderiv : ∀ β ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun t : ℝ ↦ D⁻¹ * Real.log (1 + D * t)) ((1 + D * β)⁻¹) β := by
      intro β hβ
      rw [Set.uIcc_of_le zero_le_one] at hβ
      have hpos : 0 < 1 + D * β := by nlinarith [hβ.1]
      have hlin : HasDerivAt (fun t : ℝ ↦ 1 + D * t) (0 + D * 1) β :=
        (hasDerivAt_const β 1).add ((hasDerivAt_id β).const_mul D)
      have hcomp := ((Real.hasDerivAt_log hpos.ne').comp β hlin).const_mul D⁻¹
      have hderiv_eq : D⁻¹ * ((1 + D * β)⁻¹ * (0 + D * 1)) = (1 + D * β)⁻¹ := by
        field_simp [hD.ne']
        rw [zero_add]
      exact hderiv_eq ▸ hcomp
    have hint : IntervalIntegrable (fun β : ℝ ↦ (1 + D * β)⁻¹) MeasureTheory.volume 0 1 := by
      refine (ContinuousOn.inv₀ (by fun_prop) fun β hβ ↦ ?_).intervalIntegrable_of_Icc
        zero_le_one
      have : 0 < 1 + D * β := by nlinarith [hβ.1]
      exact this.ne'
    rw [hcongr, intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    simp [mul_one, mul_zero, Real.log_one]
  have hm10 : ∫ β in (-1 : ℝ)..0, (1 + D * |β|)⁻¹ = D⁻¹ * Real.log (1 + D) := by
    have hneg := intervalIntegral.integral_comp_neg (a := (0 : ℝ)) (b := 1)
      (fun β : ℝ ↦ (1 + D * |β|)⁻¹)
    simp only [neg_zero, abs_neg] at hneg
    rw [← hneg, h01]
  rw [← intervalIntegral.integral_add_adjacent_intervals (hcont.intervalIntegrable (-1) 0)
    (hcont.intervalIntegrable 0 1), hm10, h01]
  ring

/-- Exact logarithmic form of Yao's major-arc $L^2$ mean-value bound: for every degree $k \ge 1$,
there exist constants $C > 0$ and $c_0 > 0$ such that for all $x \ge 2$, $M \ge 1$ with
$M \le y \le x$, $D > 0$, and $\gamma \in \mathbb{R}$,
$\sum_{q = 1}^{M} \sum_{\substack{1 \le a \le q \\ \gcd(a, q) = 1}}
  \int_{a/q - 1}^{a/q + 1} \frac{w_k(q)^2 |S_k(x, y; \alpha + \gamma)|^2}{1 + D|\alpha - a/q|}
  \,\mathrm{d}\alpha \le C y^2 D^{-1} \log(1 + D) (\log(2x))^2 (\log(M + 2))^{c_0}$. -/
theorem yao_majorArc_l2_meanValue_log {k : ℕ} (hk : 1 ≤ k) :
    ∃ C > (0 : ℝ), ∃ c₀ > (0 : ℝ), ∀ (x y D γ : ℝ) (M : ℕ),
      2 ≤ x → 1 ≤ M → (M : ℝ) ≤ y → y ≤ x → 0 < D →
        ∑ q ∈ Finset.Icc 1 M, ∑ a ∈ (Finset.Icc 1 q).filter (Nat.Coprime · q),
          ∫ α in ((a : ℝ) / q - 1)..((a : ℝ) / q + 1),
            (vaughanWeight k q) ^ 2 *
              ‖∑ p ∈ (Finset.Ioc ⌊x⌋₊ ⌊x + y⌋₊).filter Nat.Prime,
                (Real.log (p : ℝ) : ℂ) * stdExp ((α + γ) * (p : ℝ) ^ k)‖ ^ 2 /
            (1 + D * |α - (a : ℝ) / q|) ≤
          C * y ^ 2 * D⁻¹ * Real.log (1 + D) * (Real.log (2 * x)) ^ 2 *
            (Real.log ((M : ℝ) + 2)) ^ c₀ := by
  obtain ⟨C₁, hC₁_pos, c₀, hc₀_pos, hW⟩ := sum_vaughanWeight_sq_mul_le hk
  refine ⟨8 * C₁, by positivity, c₀, hc₀_pos, fun x y D γ M hx hM hMy hyx hD ↦ ?_⟩
  let P : Finset ℕ := (Finset.Ioc ⌊x⌋₊ ⌊x + y⌋₊).filter Nat.Prime
  let S : ℝ → ℂ := fun α ↦ ∑ p ∈ P, (Real.log (p : ℝ) : ℂ) * stdExp (α * (p : ℝ) ^ k)
  have hS_cont : Continuous S := by
    dsimp only [S]
    fun_prop
  have hq_bound : ∀ q ∈ Finset.Icc 1 M,
      ∑ a ∈ (Finset.Icc 1 q).filter (Nat.Coprime · q),
        ∫ α in ((a : ℝ) / q - 1)..((a : ℝ) / q + 1),
          (vaughanWeight k q) ^ 2 * ‖S (α + γ)‖ ^ 2 / (1 + D * |α - (a : ℝ) / q|) ≤
      ((vaughanWeight k q) ^ 2 * (2 * (k : ℝ)) ^ q.primeFactors.card) *
        (8 * y ^ 2 * D⁻¹ * Real.log (1 + D) * (Real.log (2 * x)) ^ 2) := by
    intro q hq
    rw [Finset.mem_Icc] at hq
    have hqy : (q : ℝ) ≤ y := (Nat.cast_le.mpr hq.2).trans hMy
    let Sq : Finset ℕ := (Finset.Icc 1 q).filter (Nat.Coprime · q)
    let f : ℕ → ℝ → ℝ := fun a β ↦
      (vaughanWeight k q) ^ 2 * ‖S ((a : ℝ) / q + β + γ)‖ ^ 2 / (1 + D * |β|)
    have hshift : ∀ a ∈ Sq,
        ∫ α in ((a : ℝ) / q - 1)..((a : ℝ) / q + 1),
          (vaughanWeight k q) ^ 2 * ‖S (α + γ)‖ ^ 2 / (1 + D * |α - (a : ℝ) / q|) =
        ∫ β in (-1 : ℝ)..1, f a β := fun a _ ↦ by
      have hcomp := intervalIntegral.integral_comp_add_left (a := (-1 : ℝ)) (b := 1)
        (fun α ↦ (vaughanWeight k q) ^ 2 * ‖S (α + γ)‖ ^ 2 / (1 + D * |α - (a : ℝ) / q|))
        ((a : ℝ) / q)
      rw [show (a : ℝ) / q + -1 = (a : ℝ) / q - 1 by ring] at hcomp
      rw [← hcomp]
      refine intervalIntegral.integral_congr fun β _ ↦ ?_
      simp only [f, add_assoc, add_sub_cancel_left]
    have hf_cont : ∀ a : ℕ, Continuous (f a) := fun a ↦ by
      refine Continuous.div ?_ (by fun_prop) fun β ↦ ?_
      · exact continuous_const.mul ((hS_cont.comp (by fun_prop)).norm.pow 2)
      · have : 0 ≤ D * |β| := mul_nonneg hD.le (abs_nonneg β)
        linarith
    have hswap : ∑ a ∈ Sq, ∫ β in (-1 : ℝ)..1, f a β =
        ∫ β in (-1 : ℝ)..1, ∑ a ∈ Sq, f a β :=
      (intervalIntegral.integral_finsetSum fun a _ ↦ (hf_cont a).intervalIntegrable (-1) 1).symm
    let K_q : ℝ := (vaughanWeight k q) ^ 2 * (2 * (k : ℝ)) ^ q.primeFactors.card *
      (4 * y ^ 2 * (Real.log (2 * x)) ^ 2)
    have hpoint : ∀ β : ℝ, ∑ a ∈ Sq, f a β ≤ K_q * (1 + D * |β|)⁻¹ := fun β ↦ by
      have hfac : ∑ a ∈ Sq, f a β =
          ((vaughanWeight k q) ^ 2 * (1 + D * |β|)⁻¹) *
            ∑ a ∈ Sq, ‖S ((a : ℝ) / q + β + γ)‖ ^ 2 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        dsimp only [f]
        ring
      rw [hfac]
      have hL2 := sum_coprime_norm_primeShortExpSum_sq_le hk hq.1 hx hqy hyx β γ
      calc ((vaughanWeight k q) ^ 2 * (1 + D * |β|)⁻¹) *
            ∑ a ∈ Sq, ‖S ((a : ℝ) / q + β + γ)‖ ^ 2
          ≤ ((vaughanWeight k q) ^ 2 * (1 + D * |β|)⁻¹) *
              (4 * y ^ 2 * (Real.log (2 * x)) ^ 2 * (2 * (k : ℝ)) ^ q.primeFactors.card) :=
            mul_le_mul_of_nonneg_left hL2 (by positivity)
        _ = K_q * (1 + D * |β|)⁻¹ := by dsimp only [K_q]; ring
    have hsum_int : IntervalIntegrable (fun β : ℝ ↦ ∑ a ∈ Sq, f a β) MeasureTheory.volume (-1) 1 :=
      (by fun_prop : Continuous fun β : ℝ ↦ ∑ a ∈ Sq, f a β).intervalIntegrable (-1) 1
    have hker_cont : Continuous fun β : ℝ ↦ K_q * (1 + D * |β|)⁻¹ := by
      refine continuous_const.mul (Continuous.inv₀ (by fun_prop) fun β ↦ ?_)
      have : 0 ≤ D * |β| := mul_nonneg hD.le (abs_nonneg β)
      linarith
    have hint_le := intervalIntegral.integral_mono (by norm_num : (-1 : ℝ) ≤ 1)
      hsum_int (hker_cont.intervalIntegrable (-1) 1) hpoint
    rw [intervalIntegral.integral_const_mul, integral_neg_one_one_one_add_mul_abs_inv hD]
      at hint_le
    calc ∑ a ∈ Sq, ∫ α in ((a : ℝ) / q - 1)..((a : ℝ) / q + 1),
          (vaughanWeight k q) ^ 2 * ‖S (α + γ)‖ ^ 2 / (1 + D * |α - (a : ℝ) / q|)
        = ∑ a ∈ Sq, ∫ β in (-1 : ℝ)..1, f a β := Finset.sum_congr rfl hshift
      _ = ∫ β in (-1 : ℝ)..1, ∑ a ∈ Sq, f a β := hswap
      _ ≤ K_q * (2 * D⁻¹ * Real.log (1 + D)) := hint_le
      _ = ((vaughanWeight k q) ^ 2 * (2 * (k : ℝ)) ^ q.primeFactors.card) *
            (8 * y ^ 2 * D⁻¹ * Real.log (1 + D) * (Real.log (2 * x)) ^ 2) := by
          dsimp only [K_q]; ring
  have hlogD_nn : 0 ≤ Real.log (1 + D) := Real.log_nonneg (by linarith)
  calc ∑ q ∈ Finset.Icc 1 M, ∑ a ∈ (Finset.Icc 1 q).filter (Nat.Coprime · q),
        ∫ α in ((a : ℝ) / q - 1)..((a : ℝ) / q + 1),
          (vaughanWeight k q) ^ 2 * ‖S (α + γ)‖ ^ 2 / (1 + D * |α - (a : ℝ) / q|)
      ≤ ∑ q ∈ Finset.Icc 1 M,
          ((vaughanWeight k q) ^ 2 * (2 * (k : ℝ)) ^ q.primeFactors.card) *
            (8 * y ^ 2 * D⁻¹ * Real.log (1 + D) * (Real.log (2 * x)) ^ 2) :=
        Finset.sum_le_sum hq_bound
    _ = (∑ q ∈ Finset.Icc 1 M, (vaughanWeight k q) ^ 2 * ((2 * k : ℝ) ^ q.primeFactors.card)) *
          (8 * y ^ 2 * D⁻¹ * Real.log (1 + D) * (Real.log (2 * x)) ^ 2) := by
        rw [← Finset.sum_mul]
    _ ≤ (C₁ * (Real.log ((M : ℝ) + 2)) ^ c₀) *
          (8 * y ^ 2 * D⁻¹ * Real.log (1 + D) * (Real.log (2 * x)) ^ 2) :=
        mul_le_mul_of_nonneg_right (hW M hM) (by positivity)
    _ = (8 * C₁) * y ^ 2 * D⁻¹ * Real.log (1 + D) * (Real.log (2 * x)) ^ 2 *
          (Real.log ((M : ℝ) + 2)) ^ c₀ := by ring

/-- **Yao's major-arc $L^2$ mean-value theorem**: for every degree $k \ge 1$, there exist
constants $C > 0$ and $c_0 > 0$ such that for all $x \ge 2$, $M \ge 1$ with $M \le y \le x$,
$1 \le D \le x^{k + 1}$, and $\gamma \in \mathbb{R}$,
$\sum_{q = 1}^{M} \sum_{\substack{1 \le a \le q \\ \gcd(a, q) = 1}}
  \int_{a/q - 1}^{a/q + 1} \frac{w_k(q)^2 |S_k(x, y; \alpha + \gamma)|^2}{1 + D|\alpha - a/q|}
  \,\mathrm{d}\alpha \le C y^2 D^{-1} (\log x)^{c_0}$. -/
theorem yao_majorArc_l2_meanValue {k : ℕ} (hk : 1 ≤ k) :
    ∃ C > (0 : ℝ), ∃ c₀ > (0 : ℝ), ∀ (x y D γ : ℝ) (M : ℕ),
      2 ≤ x → 1 ≤ M → (M : ℝ) ≤ y → y ≤ x → 1 ≤ D → D ≤ x ^ (k + 1) →
        ∑ q ∈ Finset.Icc 1 M, ∑ a ∈ (Finset.Icc 1 q).filter (Nat.Coprime · q),
          ∫ α in ((a : ℝ) / q - 1)..((a : ℝ) / q + 1),
            (vaughanWeight k q) ^ 2 *
              ‖∑ p ∈ (Finset.Ioc ⌊x⌋₊ ⌊x + y⌋₊).filter Nat.Prime,
                (Real.log (p : ℝ) : ℂ) * stdExp ((α + γ) * (p : ℝ) ^ k)‖ ^ 2 /
            (1 + D * |α - (a : ℝ) / q|) ≤
          C * y ^ 2 * D⁻¹ * (Real.log x) ^ c₀ := by
  obtain ⟨C₁, hC₁_pos, c₁, hc₁_pos, hlog⟩ := yao_majorArc_l2_meanValue_log hk
  refine ⟨C₁ * ((k : ℝ) + 2) * 4 * (2 : ℝ) ^ c₁, by positivity, c₁ + 3, by linarith,
    fun x y D γ M hx hM hMy hyx hD1 hDx ↦ ?_⟩
  have hD_pos : 0 < D := by linarith
  have hlogx_pos : 0 < Real.log x := Real.log_pos (by linarith)
  have hlogD_le : Real.log (1 + D) ≤ ((k : ℝ) + 2) * Real.log x := by
    have h1D_le : 1 + D ≤ x ^ (k + 2) := by
      calc 1 + D ≤ D + D := by linarith
        _ = 2 * D := by ring
        _ ≤ x * x ^ (k + 1) := mul_le_mul hx hDx hD_pos.le (by linarith)
        _ = x ^ (k + 2) := (pow_succ' x (k + 1)).symm
    calc Real.log (1 + D)
        ≤ Real.log (x ^ (k + 2)) := Real.log_le_log (by linarith) h1D_le
      _ = ((k + 2 : ℕ) : ℝ) * Real.log x := Real.log_pow x (k + 2)
      _ = ((k : ℝ) + 2) * Real.log x := by push_cast; ring
  have hlog2x_le : Real.log (2 * x) ≤ 2 * Real.log x := by
    have h2x_le : 2 * x ≤ x ^ 2 := by nlinarith
    calc Real.log (2 * x)
        ≤ Real.log (x ^ 2) := Real.log_le_log (by linarith) h2x_le
      _ = ((2 : ℕ) : ℝ) * Real.log x := Real.log_pow x 2
      _ = 2 * Real.log x := by norm_num
  have hlog2x_sq : (Real.log (2 * x)) ^ 2 ≤ 4 * (Real.log x) ^ 2 := by
    have hnn : 0 ≤ Real.log (2 * x) := Real.log_nonneg (by linarith)
    calc (Real.log (2 * x)) ^ 2
        ≤ (2 * Real.log x) ^ 2 := pow_le_pow_left₀ hnn hlog2x_le 2
      _ = 4 * (Real.log x) ^ 2 := by ring
  have hlogM2_pos : 0 < Real.log ((M : ℝ) + 2) :=
    Real.log_pos (by exact_mod_cast (by omega : 1 < M + 2))
  have hlogM2_le : Real.log ((M : ℝ) + 2) ≤ 2 * Real.log x := by
    have hM2_le : (M : ℝ) + 2 ≤ 2 * x := by linarith
    exact (Real.log_le_log (by positivity) hM2_le).trans hlog2x_le
  have hlogM2_pow : (Real.log ((M : ℝ) + 2)) ^ c₁ ≤ (2 : ℝ) ^ c₁ * (Real.log x) ^ c₁ := by
    calc (Real.log ((M : ℝ) + 2)) ^ c₁
        ≤ (2 * Real.log x) ^ c₁ := Real.rpow_le_rpow hlogM2_pos.le hlogM2_le hc₁_pos.le
      _ = (2 : ℝ) ^ c₁ * (Real.log x) ^ c₁ := Real.mul_rpow zero_le_two hlogx_pos.le
  have hpow_comb : Real.log x * (Real.log x) ^ 2 * (Real.log x) ^ c₁ =
      (Real.log x) ^ (c₁ + 3) := by
    calc Real.log x * (Real.log x) ^ 2 * (Real.log x) ^ c₁
        = (Real.log x) ^ (3 : ℕ) * (Real.log x) ^ c₁ := by ring
      _ = (Real.log x) ^ (3 : ℝ) * (Real.log x) ^ c₁ := by rw [← Real.rpow_natCast]; norm_num
      _ = (Real.log x) ^ (3 + c₁) := (Real.rpow_add hlogx_pos 3 c₁).symm
      _ = (Real.log x) ^ (c₁ + 3) := by rw [add_comm]
  have hbase := hlog x y D γ M hx hM hMy hyx hD_pos
  have hlog_prod : Real.log (1 + D) * (Real.log (2 * x)) ^ 2 * (Real.log ((M : ℝ) + 2)) ^ c₁ ≤
      (((k : ℝ) + 2) * 4 * (2 : ℝ) ^ c₁) * (Real.log x) ^ (c₁ + 3) := by
    have h12 : Real.log (1 + D) * (Real.log (2 * x)) ^ 2 ≤
        ((k : ℝ) + 2) * Real.log x * (4 * (Real.log x) ^ 2) :=
      mul_le_mul hlogD_le hlog2x_sq (by positivity) (by positivity)
    have h123 : Real.log (1 + D) * (Real.log (2 * x)) ^ 2 * (Real.log ((M : ℝ) + 2)) ^ c₁ ≤
        (((k : ℝ) + 2) * Real.log x * (4 * (Real.log x) ^ 2)) *
          ((2 : ℝ) ^ c₁ * (Real.log x) ^ c₁) :=
      mul_le_mul h12 hlogM2_pow (by positivity) (by positivity)
    refine h123.trans_eq ?_
    calc (((k : ℝ) + 2) * Real.log x * (4 * (Real.log x) ^ 2)) *
          ((2 : ℝ) ^ c₁ * (Real.log x) ^ c₁)
        = (((k : ℝ) + 2) * 4 * (2 : ℝ) ^ c₁) *
            (Real.log x * (Real.log x) ^ 2 * (Real.log x) ^ c₁) := by ring
      _ = (((k : ℝ) + 2) * 4 * (2 : ℝ) ^ c₁) * (Real.log x) ^ (c₁ + 3) := by rw [hpow_comb]
  calc ∑ q ∈ Finset.Icc 1 M, ∑ a ∈ (Finset.Icc 1 q).filter (Nat.Coprime · q),
        ∫ α in ((a : ℝ) / q - 1)..((a : ℝ) / q + 1),
          (vaughanWeight k q) ^ 2 *
            ‖∑ p ∈ (Finset.Ioc ⌊x⌋₊ ⌊x + y⌋₊).filter Nat.Prime,
              (Real.log (p : ℝ) : ℂ) * stdExp ((α + γ) * (p : ℝ) ^ k)‖ ^ 2 /
          (1 + D * |α - (a : ℝ) / q|)
      ≤ (C₁ * y ^ 2 * D⁻¹) *
          (Real.log (1 + D) * (Real.log (2 * x)) ^ 2 * (Real.log ((M : ℝ) + 2)) ^ c₁) := by
        linarith [hbase]
    _ ≤ (C₁ * y ^ 2 * D⁻¹) * ((((k : ℝ) + 2) * 4 * (2 : ℝ) ^ c₁) * (Real.log x) ^ (c₁ + 3)) :=
        mul_le_mul_of_nonneg_left hlog_prod (by positivity)
    _ = (C₁ * ((k : ℝ) + 2) * 4 * (2 : ℝ) ^ c₁) * y ^ 2 * D⁻¹ * (Real.log x) ^ (c₁ + 3) := by
        ring

/-- Set-integral (`Set.Icc`) formulation of `PaperLib.CircleMethod.yao_majorArc_l2_meanValue`. -/
theorem yao_majorArc_l2_meanValue_setIntegral_Icc {k : ℕ} (hk : 1 ≤ k) :
    ∃ C > (0 : ℝ), ∃ c₀ > (0 : ℝ), ∀ (x y D γ : ℝ) (M : ℕ),
      2 ≤ x → 1 ≤ M → (M : ℝ) ≤ y → y ≤ x → 1 ≤ D → D ≤ x ^ (k + 1) →
        ∑ q ∈ Finset.Icc 1 M, ∑ a ∈ (Finset.Icc 1 q).filter (Nat.Coprime · q),
          ∫ α in Set.Icc ((a : ℝ) / q - 1) ((a : ℝ) / q + 1),
            (vaughanWeight k q) ^ 2 *
              ‖∑ p ∈ (Finset.Ioc ⌊x⌋₊ ⌊x + y⌋₊).filter Nat.Prime,
                (Real.log (p : ℝ) : ℂ) * stdExp ((α + γ) * (p : ℝ) ^ k)‖ ^ 2 /
            (1 + D * |α - (a : ℝ) / q|) ≤
          C * y ^ 2 * D⁻¹ * (Real.log x) ^ c₀ := by
  obtain ⟨C, hC_pos, c₀, hc₀_pos, hmain⟩ := yao_majorArc_l2_meanValue hk
  refine ⟨C, hC_pos, c₀, hc₀_pos, fun x y D γ M hx hM hMy hyx hD1 hDx ↦ ?_⟩
  have hrew : ∑ q ∈ Finset.Icc 1 M, ∑ a ∈ (Finset.Icc 1 q).filter (Nat.Coprime · q),
        ∫ α in Set.Icc ((a : ℝ) / q - 1) ((a : ℝ) / q + 1),
          (vaughanWeight k q) ^ 2 *
            ‖∑ p ∈ (Finset.Ioc ⌊x⌋₊ ⌊x + y⌋₊).filter Nat.Prime,
              (Real.log (p : ℝ) : ℂ) * stdExp ((α + γ) * (p : ℝ) ^ k)‖ ^ 2 /
          (1 + D * |α - (a : ℝ) / q|) =
      ∑ q ∈ Finset.Icc 1 M, ∑ a ∈ (Finset.Icc 1 q).filter (Nat.Coprime · q),
        ∫ α in ((a : ℝ) / q - 1)..((a : ℝ) / q + 1),
          (vaughanWeight k q) ^ 2 *
            ‖∑ p ∈ (Finset.Ioc ⌊x⌋₊ ⌊x + y⌋₊).filter Nat.Prime,
              (Real.log (p : ℝ) : ℂ) * stdExp ((α + γ) * (p : ℝ) ^ k)‖ ^ 2 /
          (1 + D * |α - (a : ℝ) / q|) := by
    refine Finset.sum_congr rfl fun q _ ↦ Finset.sum_congr rfl fun a _ ↦ ?_
    rw [MeasureTheory.integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (by linarith : (a : ℝ) / q - 1 ≤ (a : ℝ) / q + 1)]
  rw [hrew]
  exact hmain x y D γ M hx hM hMy hyx hD1 hDx

/-- Non-vacuity witness at $(k, M, x, y, D, \gamma) = (2, 1, 4, 4, 1, 0)$ confirming that the
hypotheses of `PaperLib.CircleMethod.yao_majorArc_l2_meanValue` are jointly inhabited and the
major-arc mean-value integral is strictly positive. -/
private theorem yao_majorArc_l2_meanValue_pos_witness :
    0 < ∑ q ∈ Finset.Icc 1 1, ∑ a ∈ (Finset.Icc 1 q).filter (Nat.Coprime · q),
      ∫ α in ((a : ℝ) / q - 1)..((a : ℝ) / q + 1),
        (vaughanWeight 2 q) ^ 2 *
          ‖∑ p ∈ (Finset.Ioc ⌊(4 : ℝ)⌋₊ ⌊(4 : ℝ) + 4⌋₊).filter Nat.Prime,
            (Real.log (p : ℝ) : ℂ) * stdExp ((α + 0) * (p : ℝ) ^ 2)‖ ^ 2 /
        (1 + (1 : ℝ) * |α - (a : ℝ) / q|) := by
  have hIcc1 : (Finset.Icc 1 1 : Finset ℕ) = {1} := by decide
  have hfilt1 : (Finset.Icc 1 1).filter (Nat.Coprime · 1) = {1} := by decide
  rw [hIcc1, Finset.sum_singleton, hfilt1, Finset.sum_singleton, vaughanWeight_one (by decide)]
  norm_num only
  simp only [add_zero, one_mul]
  let P : Finset ℕ := (Finset.Ioc ⌊(4 : ℝ)⌋₊ ⌊(8 : ℝ)⌋₊).filter Nat.Prime
  let g : ℝ → ℝ := fun α ↦
    ‖∑ p ∈ P, (Real.log (p : ℝ) : ℂ) * stdExp (α * (p : ℝ) ^ 2)‖ ^ 2 / (1 + |α - 1|)
  change 0 < ∫ α in (0 : ℝ)..2, g α
  have hg_cont : Continuous g := by
    dsimp only [g]
    refine Continuous.div ((Continuous.norm ?_).pow 2) (by fun_prop) fun α ↦ by positivity
    fun_prop
  have hg_pos1 : 0 < g 1 := by
    dsimp only [g]
    have hsum1 : ∑ p ∈ P, (Real.log (p : ℝ) : ℂ) * stdExp ((1 : ℝ) * (p : ℝ) ^ 2) =
        ((∑ p ∈ P, Real.log (p : ℝ) : ℝ) : ℂ) := by
      rw [Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [one_mul, ← Nat.cast_pow, stdExp_natCast, mul_one]
    have h5_mem : 5 ∈ P := by
      rw [Finset.mem_filter, Finset.mem_Ioc]
      refine ⟨⟨?_, ?_⟩, by decide⟩
      · exact Nat.floor_lt (by norm_num) |>.mpr (by norm_num)
      · exact Nat.le_floor (by norm_num)
    have hsum_pos : 0 < ∑ p ∈ P, Real.log (p : ℝ) := by
      have h5_le := Finset.single_le_sum (f := fun p : ℕ ↦ Real.log (p : ℝ))
        (fun p _ ↦ Real.log_natCast_nonneg p) h5_mem
      have hlog5 : 0 < Real.log (5 : ℝ) := Real.log_pos (by norm_num)
      exact lt_of_lt_of_le hlog5 h5_le
    rw [hsum1, Complex.norm_real, Real.norm_of_nonneg hsum_pos.le]
    have hsq : 0 < (∑ p ∈ P, Real.log (p : ℝ)) ^ 2 := sq_pos_of_pos hsum_pos
    have hden : 0 < (1 : ℝ) + |1 - 1| := by positivity
    simpa only [one_mul] using div_pos hsq hden
  refine intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
    (by norm_num : (0 : ℝ) < 2) continuousOn_const hg_cont.continuousOn
    (fun α _ ↦ by dsimp only [g]; positivity) ⟨1, ⟨by norm_num, by norm_num⟩, ?_⟩ |>.trans_eq' ?_
  · exact hg_pos1
  · simp

end YaoMeanValue

end PaperLib.CircleMethod
