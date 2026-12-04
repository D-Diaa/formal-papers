module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Nat.Choose.Central
public import Mathlib.NumberTheory.FactorisationProperties

import Mathlib.Combinatorics.SetFamily.LYM
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Tactic.Positivity

/-!
# Two-Stage Fair-Coin Coupling and Sperner Antichain Concentration

Elementary concentration inequalities for independent Bernoulli($1/q$) prime-subset measures on
finite subsets $Q \subseteq \mathbb{N}$ and their bridge to narrow intervals of the abundancy index
$I(n) = \sigma_1(n) / n$:
* inductive central binomial inequality $(2k + 1) \binom{2k}{k}^2 \le 16^k$ and the uniform middle
  binomial bound $\binom{m}{\lfloor m / 2 \rfloor} / 2^m \le 1 / \sqrt{m}$ for $m \ge 1$;
* independent Bernoulli($1/q$) subset weights `PaperLib.Nat.primePowSetProb` ($\mu_Q$) and
  Stage-1 Bernoulli($2/q$) weights `PaperLib.Nat.stageOneProb` ($\nu_Q$), with normalization,
  nonnegativity, exact first and second central moments of $|S|$ under $\nu_Q$, and Chebyshev
  small-cardinality tail bound $\nu_Q(|S| \le \mu / 2) \le 4 / \mu$;
* exact two-stage fair-coin coupling $\mu_Q(A) = \sum_{A \subseteq S \subseteq Q} \nu_Q(S) 2^{-|S|}$
  and the resulting Sperner concentration inequality bounding $\sum_{A \in \mathcal{F}} \mu_Q(A)$
  by $4 / \mu + (\mu / 2)^{-1/2}$ for every antichain $\mathcal{F} \subseteq \mathcal{P}(Q)$;
* multiplicative ratio identity for $I\bigl(m \prod_{q \in B} q\bigr)$ across nested prime subsets
  $A \subseteq B$, the inclusion-antichain criterion for narrow abundancy intervals $[c_1, c_2]$
  with $c_2 / c_1 < 1 + 1 / y_1$, and concrete evaluation on $Q = \{3, 5\}$.

## Main declarations

- Central binomial bounds: `PaperLib.Nat.mul_centralBinom_sq_le_sixteen_pow`,
  `PaperLib.Nat.choose_middle_div_two_pow_le`.
- Bernoulli subset weights and moments: `PaperLib.Nat.primePowSetProb`,
  `PaperLib.Nat.primePowSetProb_def`, `PaperLib.Nat.primePowSetProb_empty_right`,
  `PaperLib.Nat.primePowSetProb_self`, `PaperLib.Nat.primePowSetProb_nonneg`,
  `PaperLib.Nat.sum_primePowSetProb_eq_one`, `PaperLib.Nat.stageOneProb`,
  `PaperLib.Nat.stageOneProb_def`, `PaperLib.Nat.stageOneProb_empty_right`,
  `PaperLib.Nat.stageOneProb_self`, `PaperLib.Nat.stageOneProb_nonneg`,
  `PaperLib.Nat.sum_stageOneProb_eq_one`, `PaperLib.Nat.sum_stageOneProb_mul_card`,
  `PaperLib.Nat.sum_stageOneProb_mul_sq_sub_mean_le`,
  `PaperLib.Nat.sum_stageOneProb_filter_card_le`.
- Two-stage coupling and Sperner concentration:
  `PaperLib.Nat.primePowSetProb_eq_sum_stageOneProb`,
  `PaperLib.Nat.sum_primePowSetProb_antichain_le`.
- Abundancy-interval antichain bridge and explicit evaluation:
  `PaperLib.Nat.abundancyIndex_mul_prod_prime_eq`,
  `PaperLib.Nat.isAntichain_abundancyIndex_Icc`,
  `PaperLib.Nat.primePowSetProb_three_five_singleton_three`.

## References

- E. Sperner, *Ein Satz über Untermengen einer endlichen Menge*, Math. Z. 27 (1928), 544–548,
  `doi:10.1007/bf01171114`.
- P. Erdős, *On a lemma of Littlewood and Offord*, Bull. Amer. Math. Soc. 51 (1945), 898–902,
  `doi:10.1090/s0002-9904-1945-08454-7`.
- P. Erdős, *On the density of the abundant numbers*, J. London Math. Soc. 9 (1934), 278–282,
  `doi:10.1112/jlms/s1-9.4.278`.
- R. R. Hall and G. Tenenbaum, *Divisors*, Cambridge Tracts in Mathematics 90, Cambridge University
  Press, 1988, `doi:10.1017/cbo9780511566004`.
- G. Tenenbaum, *Introduction to Analytic and Probabilistic Number Theory*, 3rd ed., Graduate
  Studies in Mathematics 163, American Mathematical Society, 2015, `doi:10.1090/gsm/163`.
-/

public section

namespace PaperLib.Nat

open Finset

/-! ### Central binomial upper bounds -/

section CentralBinomial

/-- Elementary inductive upper bound $(2k + 1) \binom{2k}{k}^2 \le 16^k$ on the central binomial
coefficient for every $k \in \mathbb{N}$. -/
theorem mul_centralBinom_sq_le_sixteen_pow (k : ℕ) :
    (2 * k + 1) * (Nat.centralBinom k) ^ 2 ≤ 16 ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hmul :
        (k + 1) ^ 2 * ((2 * (k + 1) + 1) * (Nat.centralBinom (k + 1)) ^ 2) ≤
          (k + 1) ^ 2 * 16 ^ (k + 1) :=
      calc (k + 1) ^ 2 * ((2 * (k + 1) + 1) * (Nat.centralBinom (k + 1)) ^ 2)
          = (2 * k + 3) * ((k + 1) * Nat.centralBinom (k + 1)) ^ 2 := by ring
        _ = 4 * (2 * k + 3) * (2 * k + 1) * ((2 * k + 1) * (Nat.centralBinom k) ^ 2) := by
            rw [Nat.succ_mul_centralBinom_succ]; ring
        _ ≤ 4 * (2 * k + 3) * (2 * k + 1) * 16 ^ k := Nat.mul_le_mul_left _ ih
        _ ≤ 16 * (k + 1) ^ 2 * 16 ^ k := Nat.mul_le_mul_right _ (by nlinarith)
        _ = (k + 1) ^ 2 * 16 ^ (k + 1) := by rw [pow_succ]; ring
    exact Nat.le_of_mul_le_mul_left hmul (by positivity)

private lemma mul_choose_middle_sq_le_four_pow (m : ℕ) :
    (m + 1) * (m.choose (m / 2)) ^ 2 ≤ 4 ^ m := by
  rcases Nat.even_or_odd' m with ⟨k, rfl | rfl⟩
  · rw [Nat.mul_div_cancel_left k zero_lt_two, ← Nat.centralBinom_eq_two_mul_choose,
      show 4 ^ (2 * k) = 16 ^ k by rw [pow_mul]; rfl]
    exact mul_centralBinom_sq_le_sixteen_pow k
  · rw [show (2 * k + 1) / 2 = k by omega]
    have habs : (k + 1) * (2 * k + 1).choose k = (2 * k + 1) * Nat.centralBinom k := by
      have h := Nat.add_one_mul_choose_eq (2 * k) k
      have hsymm : (2 * k + 1).choose (k + 1) = (2 * k + 1).choose k := by
        rw [show k + 1 = (2 * k + 1) - k by omega, Nat.choose_symm (by omega)]
      rw [hsymm, ← Nat.centralBinom_eq_two_mul_choose] at h
      linarith
    have hmul :
        (k + 1) ^ 2 * ((2 * k + 1 + 1) * ((2 * k + 1).choose k) ^ 2) ≤
          (k + 1) ^ 2 * 4 ^ (2 * k + 1) :=
      calc (k + 1) ^ 2 * ((2 * k + 1 + 1) * ((2 * k + 1).choose k) ^ 2)
          = (2 * k + 2) * ((k + 1) * (2 * k + 1).choose k) ^ 2 := by ring
        _ = (2 * k + 2) * (2 * k + 1) * ((2 * k + 1) * (Nat.centralBinom k) ^ 2) := by
            rw [habs]; ring
        _ ≤ (2 * k + 2) * (2 * k + 1) * 16 ^ k :=
            Nat.mul_le_mul_left _ (mul_centralBinom_sq_le_sixteen_pow k)
        _ ≤ 4 * (k + 1) ^ 2 * 16 ^ k := Nat.mul_le_mul_right _ (by nlinarith)
        _ = (k + 1) ^ 2 * 4 ^ (2 * k + 1) := by
            rw [pow_succ 4 (2 * k), show (4 : ℕ) ^ (2 * k) = 16 ^ k by rw [pow_mul]; rfl]
            ring
    exact Nat.le_of_mul_le_mul_left hmul (by positivity)

/-- For every positive integer $m \ge 1$, the normalized middle binomial coefficient satisfies
$\binom{m}{\lfloor m / 2 \rfloor} / 2^m \le 1 / \sqrt{m}$. -/
theorem choose_middle_div_two_pow_le (m : ℕ) (hm : 1 ≤ m) :
    ((m.choose (m / 2) : ℝ) / (2 : ℝ) ^ m) ≤ 1 / Real.sqrt (m : ℝ) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hnat : m * (m.choose (m / 2)) ^ 2 ≤ 4 ^ m :=
    (Nat.mul_le_mul_right _ (Nat.le_succ m)).trans (mul_choose_middle_sq_le_four_pow m)
  have hreal : (m : ℝ) * (m.choose (m / 2) : ℝ) ^ 2 ≤ (4 : ℝ) ^ m := by exact_mod_cast hnat
  have h4 : (4 : ℝ) ^ m = ((2 : ℝ) ^ m) ^ 2 := by
    rw [← pow_mul, mul_comm, pow_mul]; norm_num
  have hsq : ((m.choose (m / 2) : ℝ) / (2 : ℝ) ^ m) ^ 2 ≤ (1 / Real.sqrt (m : ℝ)) ^ 2 := by
    rw [div_pow, div_pow, one_pow, Real.sq_sqrt hm_pos.le,
      div_le_div_iff₀ (by positivity) hm_pos]
    linarith [hreal, h4]
  exact (abs_le_of_sq_le_sq' hsq (by positivity)).2

end CentralBinomial

/-! ### Two-stage Bernoulli product measures and Sperner concentration -/

section SpernerConcentration

/-- Independent Bernoulli($1/q$) subset probability weight
$\mu_Q(A) = \bigl(\prod_{q \in A} 1 / q\bigr)\bigl(\prod_{q \in Q \setminus A} (1 - 1 / q)\bigr)$
associated to finite sets $Q, A \subseteq \mathbb{N}$. -/
noncomputable def primePowSetProb (Q A : Finset ℕ) : ℝ :=
  (∏ q ∈ A, (1 : ℝ) / (q : ℝ)) * (∏ q ∈ Q \ A, (1 - (1 : ℝ) / (q : ℝ)))

/-- Explicit product formula for `PaperLib.Nat.primePowSetProb`. -/
theorem primePowSetProb_def (Q A : Finset ℕ) :
    primePowSetProb Q A =
      (∏ q ∈ A, (1 : ℝ) / (q : ℝ)) * (∏ q ∈ Q \ A, (1 - (1 : ℝ) / (q : ℝ))) := by
  rfl

/-- Evaluating `PaperLib.Nat.primePowSetProb` at the empty subset gives
$\prod_{q \in Q} (1 - 1 / q)$. -/
@[simp, grind =]
theorem primePowSetProb_empty_right (Q : Finset ℕ) :
    primePowSetProb Q ∅ = ∏ q ∈ Q, (1 - (1 : ℝ) / (q : ℝ)) := by
  simp [primePowSetProb_def]

/-- Evaluating `PaperLib.Nat.primePowSetProb` at $A = Q$ gives $\prod_{q \in Q} (1 / q)$. -/
@[simp, grind =]
theorem primePowSetProb_self (Q : Finset ℕ) :
    primePowSetProb Q Q = ∏ q ∈ Q, (1 : ℝ) / (q : ℝ) := by
  simp [primePowSetProb_def]

/-- Whenever every $q \in Q$ satisfies $1 \le q$, `PaperLib.Nat.primePowSetProb Q A` is
nonnegative. -/
theorem primePowSetProb_nonneg {Q A : Finset ℕ} (hQ : ∀ q ∈ Q, 1 ≤ q) :
    0 ≤ primePowSetProb Q A := by
  rw [primePowSetProb_def]
  refine mul_nonneg (Finset.prod_nonneg fun q _ ↦ by positivity)
    (Finset.prod_nonneg fun q hq ↦ ?_)
  have hq1 : (1 : ℝ) ≤ (q : ℝ) := Nat.one_le_cast.mpr (hQ q (Finset.mem_sdiff.mp hq).1)
  exact sub_nonneg.mpr (div_le_one_of_le₀ hq1 (by positivity))

/-- The Bernoulli($1/q$) weights `PaperLib.Nat.primePowSetProb Q A` sum to $1$ over
$A \in \mathcal{P}(Q)$. -/
@[simp]
theorem sum_primePowSetProb_eq_one (Q : Finset ℕ) :
    ∑ A ∈ Q.powerset, primePowSetProb Q A = 1 := by
  simp_rw [primePowSetProb_def, ← Finset.prod_add, add_sub_cancel, Finset.prod_const_one]

/-- Stage-1 independent Bernoulli($2/q$) subset probability weight
$\nu_Q(S) = \bigl(\prod_{q \in S} 2 / q\bigr)\bigl(\prod_{q \in Q \setminus S} (1 - 2 / q)\bigr)$
for the two-stage fair-coin coupling on $Q \subseteq \mathbb{N}$. -/
noncomputable def stageOneProb (Q S : Finset ℕ) : ℝ :=
  (∏ q ∈ S, (2 : ℝ) / (q : ℝ)) * (∏ q ∈ Q \ S, (1 - (2 : ℝ) / (q : ℝ)))

/-- Explicit product formula for `PaperLib.Nat.stageOneProb`. -/
theorem stageOneProb_def (Q S : Finset ℕ) :
    stageOneProb Q S =
      (∏ q ∈ S, (2 : ℝ) / (q : ℝ)) * (∏ q ∈ Q \ S, (1 - (2 : ℝ) / (q : ℝ))) := by
  rfl

/-- Evaluating `PaperLib.Nat.stageOneProb` at the empty subset gives
$\prod_{q \in Q} (1 - 2 / q)$. -/
@[simp, grind =]
theorem stageOneProb_empty_right (Q : Finset ℕ) :
    stageOneProb Q ∅ = ∏ q ∈ Q, (1 - (2 : ℝ) / (q : ℝ)) := by
  simp [stageOneProb_def]

/-- Evaluating `PaperLib.Nat.stageOneProb` at $S = Q$ gives $\prod_{q \in Q} (2 / q)$. -/
@[simp, grind =]
theorem stageOneProb_self (Q : Finset ℕ) :
    stageOneProb Q Q = ∏ q ∈ Q, (2 : ℝ) / (q : ℝ) := by
  simp [stageOneProb_def]

/-- Whenever every $q \in Q$ satisfies $2 \le q$, `PaperLib.Nat.stageOneProb Q S` is nonnegative. -/
theorem stageOneProb_nonneg {Q S : Finset ℕ} (hQ : ∀ q ∈ Q, 2 ≤ q) :
    0 ≤ stageOneProb Q S := by
  rw [stageOneProb_def]
  refine mul_nonneg (Finset.prod_nonneg fun q _ ↦ by positivity)
    (Finset.prod_nonneg fun q hq ↦ ?_)
  have hq2 : (2 : ℝ) ≤ (q : ℝ) := Nat.ofNat_le_cast.mpr (hQ q (Finset.mem_sdiff.mp hq).1)
  exact sub_nonneg.mpr (div_le_one_of_le₀ hq2 (by positivity))

/-- The Stage-1 weights `PaperLib.Nat.stageOneProb Q S` sum to $1$ over
$S \in \mathcal{P}(Q)$. -/
@[simp]
theorem sum_stageOneProb_eq_one (Q : Finset ℕ) :
    ∑ S ∈ Q.powerset, stageOneProb Q S = 1 := by
  simp_rw [stageOneProb_def, ← Finset.prod_add, add_sub_cancel, Finset.prod_const_one]

private lemma stageOneProb_insert_of_notMem {a : ℕ} {R T : Finset ℕ} (ha : a ∉ R) (hT : T ⊆ R) :
    stageOneProb (insert a R) T = (1 - (2 : ℝ) / (a : ℝ)) * stageOneProb R T := by
  have haT : a ∉ T := fun h ↦ ha (hT h)
  have hsdiff : insert a R \ T = insert a (R \ T) := by
    ext x
    grind
  have ha_sdiff : a ∉ R \ T := fun h ↦ ha (mem_sdiff.mp h).1
  rw [stageOneProb_def, stageOneProb_def, hsdiff, prod_insert ha_sdiff]
  ring

private lemma stageOneProb_insert_insert {a : ℕ} {R T : Finset ℕ} (ha : a ∉ R) (hT : T ⊆ R) :
    stageOneProb (insert a R) (insert a T) = ((2 : ℝ) / (a : ℝ)) * stageOneProb R T := by
  have haT : a ∉ T := fun h ↦ ha (hT h)
  have hsdiff : insert a R \ insert a T = R \ T := by
    ext x
    grind
  rw [stageOneProb_def, stageOneProb_def, prod_insert haT, hsdiff]
  ring

private lemma sum_powerset_insert_stageOneProb {a : ℕ} {R : Finset ℕ} (ha : a ∉ R)
    (F : Finset ℕ → ℝ) :
    ∑ S ∈ (insert a R).powerset, stageOneProb (insert a R) S * F S =
      ∑ T ∈ R.powerset, stageOneProb R T *
        ((1 - (2 : ℝ) / (a : ℝ)) * F T + ((2 : ℝ) / (a : ℝ)) * F (insert a T)) := by
  rw [powerset_insert, sum_union (disjoint_left.mpr fun S hS1 hS2 ↦ by
    obtain ⟨T, _, rfl⟩ := mem_image.mp hS2
    exact ha (mem_powerset.mp hS1 (mem_insert_self a T)))]
  have himg :
      ∑ S ∈ R.powerset.image (insert a), stageOneProb (insert a R) S * F S =
        ∑ T ∈ R.powerset, stageOneProb (insert a R) (insert a T) * F (insert a T) :=
    sum_image fun T₁ hT₁ T₂ hT₂ heq ↦ by
      have ha₁ : a ∉ T₁ := fun h ↦ ha (mem_powerset.mp hT₁ h)
      have ha₂ : a ∉ T₂ := fun h ↦ ha (mem_powerset.mp hT₂ h)
      simpa [erase_insert ha₁, erase_insert ha₂] using congrArg (Finset.erase · a) heq
  rw [himg, ← sum_add_distrib]
  refine sum_congr rfl fun T hT ↦ ?_
  have hTR : T ⊆ R := mem_powerset.mp hT
  rw [stageOneProb_insert_of_notMem ha hTR, stageOneProb_insert_insert ha hTR]
  ring

/-- Exact first moment of subset cardinality under `PaperLib.Nat.stageOneProb`:
$\sum_{S \subseteq Q} \nu_Q(S) |S| = \sum_{q \in Q} 2 / q$. -/
theorem sum_stageOneProb_mul_card (Q : Finset ℕ) :
    ∑ S ∈ Q.powerset, stageOneProb Q S * (S.card : ℝ) = ∑ q ∈ Q, (2 : ℝ) / (q : ℝ) := by
  induction Q using Finset.cons_induction with
  | empty => simp
  | cons a R ha ih =>
    rw [cons_eq_insert, sum_powerset_insert_stageOneProb ha, sum_insert ha]
    have hcongr :
        ∑ T ∈ R.powerset, stageOneProb R T *
          ((1 - (2 : ℝ) / (a : ℝ)) * (T.card : ℝ) +
            ((2 : ℝ) / (a : ℝ)) * ((insert a T).card : ℝ)) =
        ∑ T ∈ R.powerset, (stageOneProb R T * (T.card : ℝ) +
          ((2 : ℝ) / (a : ℝ)) * stageOneProb R T) := by
      refine sum_congr rfl fun T hT ↦ ?_
      have haT : a ∉ T := fun h ↦ ha (mem_powerset.mp hT h)
      rw [card_insert_of_notMem haT, Nat.cast_add, Nat.cast_one]
      ring
    rw [hcongr, sum_add_distrib, ih, ← mul_sum, sum_stageOneProb_eq_one, mul_one, add_comm]

private lemma sum_stageOneProb_mul_sq_sub_mean_eq (Q : Finset ℕ) :
    ∑ S ∈ Q.powerset, stageOneProb Q S * ((S.card : ℝ) - ∑ q ∈ Q, (2 : ℝ) / (q : ℝ)) ^ 2 =
      ∑ q ∈ Q, ((2 : ℝ) / (q : ℝ)) * (1 - (2 : ℝ) / (q : ℝ)) := by
  induction Q using Finset.cons_induction with
  | empty => simp
  | cons a R ha ih =>
    rw [cons_eq_insert, sum_powerset_insert_stageOneProb ha, sum_insert ha, sum_insert ha]
    set p : ℝ := (2 : ℝ) / (a : ℝ)
    set μR : ℝ := ∑ q ∈ R, (2 : ℝ) / (q : ℝ)
    have hcongr :
        ∑ T ∈ R.powerset, stageOneProb R T *
          ((1 - p) * ((T.card : ℝ) - (p + μR)) ^ 2 +
            p * (((insert a T).card : ℝ) - (p + μR)) ^ 2) =
        ∑ T ∈ R.powerset, (stageOneProb R T * ((T.card : ℝ) - μR) ^ 2 +
          p * (1 - p) * stageOneProb R T) := by
      refine sum_congr rfl fun T hT ↦ ?_
      have haT : a ∉ T := fun h ↦ ha (mem_powerset.mp hT h)
      rw [card_insert_of_notMem haT, Nat.cast_add, Nat.cast_one]
      ring
    rw [hcongr, sum_add_distrib, ih, ← mul_sum, sum_stageOneProb_eq_one, mul_one, add_comm]

/-- Second central moment bound under `PaperLib.Nat.stageOneProb`: for $Q$ with
$\forall q \in Q,\ 2 \le q$, $\sum_{S \subseteq Q} \nu_Q(S) (|S| - \mu)^2 \le \mu$ where
$\mu = \sum_{q \in Q} 2 / q$. -/
theorem sum_stageOneProb_mul_sq_sub_mean_le (Q : Finset ℕ) (hQ : ∀ q ∈ Q, 2 ≤ q) :
    ∑ S ∈ Q.powerset, stageOneProb Q S * ((S.card : ℝ) - ∑ q ∈ Q, (2 : ℝ) / (q : ℝ)) ^ 2 ≤
      ∑ q ∈ Q, (2 : ℝ) / (q : ℝ) := by
  rw [sum_stageOneProb_mul_sq_sub_mean_eq]
  refine sum_le_sum fun q hq ↦ ?_
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (by have := hQ q hq; omega)
  exact mul_le_of_le_one_right (by positivity) (sub_le_self 1 (by positivity))

/-- Chebyshev upper bound on the lower-tail event $|S| \le \mu / 2$ under
`PaperLib.Nat.stageOneProb`: for $\mu = \sum_{q \in Q} 2 / q > 0$ and $\forall q \in Q,\ 2 \le q$,
$\sum_{S \subseteq Q,\ |S| \le \mu / 2} \nu_Q(S) \le 4 / \mu$. -/
theorem sum_stageOneProb_filter_card_le (Q : Finset ℕ) (hQ : ∀ q ∈ Q, 2 ≤ q) {μ : ℝ}
    (hμ_eq : μ = ∑ q ∈ Q, (2 : ℝ) / (q : ℝ)) (hμ : 0 < μ) :
    ∑ S ∈ Q.powerset.filter (fun S ↦ (S.card : ℝ) ≤ μ / 2), stageOneProb Q S ≤ 4 / μ := by
  set ℰ := Q.powerset.filter (fun S ↦ (S.card : ℝ) ≤ μ / 2)
  have hmul : (μ / 2) ^ 2 * ∑ S ∈ ℰ, stageOneProb Q S ≤ μ := by
    calc (μ / 2) ^ 2 * ∑ S ∈ ℰ, stageOneProb Q S
        = ∑ S ∈ ℰ, stageOneProb Q S * (μ / 2) ^ 2 := by
          rw [mul_sum]; exact sum_congr rfl fun _ _ ↦ mul_comm _ _
      _ ≤ ∑ S ∈ ℰ, stageOneProb Q S * ((S.card : ℝ) - μ) ^ 2 := by
          refine sum_le_sum fun S hS ↦ mul_le_mul_of_nonneg_left ?_ (stageOneProb_nonneg hQ)
          have hScard : (S.card : ℝ) ≤ μ / 2 := (mem_filter.mp hS).2
          nlinarith
      _ ≤ ∑ S ∈ Q.powerset, stageOneProb Q S * ((S.card : ℝ) - μ) ^ 2 :=
          sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ ↦
            mul_nonneg (stageOneProb_nonneg hQ) (sq_nonneg _)
      _ ≤ μ := by
          rw [hμ_eq]
          exact sum_stageOneProb_mul_sq_sub_mean_le Q hQ
  have hdiv : ∑ S ∈ ℰ, stageOneProb Q S ≤ μ / (μ / 2) ^ 2 :=
    (le_div_iff₀' (by positivity)).mpr hmul
  refine hdiv.trans_eq ?_
  have hμ0 : μ ≠ 0 := hμ.ne'
  field_simp
  ring

private lemma prod_two_div_mul_inv_two_pow (T : Finset ℕ) :
    (∏ q ∈ T, (2 : ℝ) / (q : ℝ)) * ((2 : ℝ)⁻¹) ^ T.card = ∏ q ∈ T, (1 : ℝ) / (q : ℝ) := by
  rw [← prod_const, ← prod_mul_distrib]
  refine prod_congr rfl fun q _ ↦ ?_
  ring

/-- Exact two-stage fair-coin coupling identity: for every $A \in \mathcal{P}(Q)$,
$\mu_Q(A) = \sum_{S \subseteq Q,\ A \subseteq S} \nu_Q(S) 2^{-|S|}$. -/
theorem primePowSetProb_eq_sum_stageOneProb (Q : Finset ℕ) {A : Finset ℕ}
    (hA : A ∈ Q.powerset) :
    primePowSetProb Q A =
      ∑ S ∈ Q.powerset.filter (A ⊆ ·), stageOneProb Q S * ((2 : ℝ)⁻¹) ^ S.card := by
  have hAQ : A ⊆ Q := mem_powerset.mp hA
  have hbij :
      ∑ S ∈ Q.powerset.filter (A ⊆ ·), stageOneProb Q S * ((2 : ℝ)⁻¹) ^ S.card =
        ∑ T ∈ (Q \ A).powerset,
          (∏ q ∈ A, (1 : ℝ) / (q : ℝ)) *
            ((∏ q ∈ T, (1 : ℝ) / (q : ℝ)) *
              (∏ q ∈ (Q \ A) \ T, (1 - (2 : ℝ) / (q : ℝ)))) := by
    refine sum_nbij' (fun S ↦ S \ A) (fun T ↦ A ∪ T) ?_ ?_ ?_ ?_ ?_
    · intro S hS
      obtain ⟨hSQ, _⟩ := mem_filter.mp hS
      exact mem_powerset.mpr (sdiff_subset_sdiff (mem_powerset.mp hSQ) Subset.rfl)
    · intro T hT
      have hT_sub : T ⊆ Q \ A := mem_powerset.mp hT
      exact mem_filter.mpr
        ⟨mem_powerset.mpr (union_subset hAQ (hT_sub.trans sdiff_subset)), subset_union_left⟩
    · intro S hS
      exact union_sdiff_of_subset (mem_filter.mp hS).2
    · intro T hT
      have hdisj : Disjoint A T := disjoint_sdiff_self_right.mono_right (mem_powerset.mp hT)
      exact union_sdiff_cancel_left hdisj
    · intro S hS
      obtain ⟨_, hAS⟩ := mem_filter.mp hS
      have hdisj : Disjoint A (S \ A) := disjoint_sdiff_self_right
      have hU : A ∪ (S \ A) = S := union_sdiff_of_subset hAS
      have hsdiff : Q \ S = (Q \ A) \ (S \ A) := by
        ext x
        simp only [mem_sdiff]
        tauto
      have hprodS :
          ∏ q ∈ S, (2 : ℝ) / (q : ℝ) =
            (∏ q ∈ A, (2 : ℝ) / (q : ℝ)) * ∏ q ∈ S \ A, (2 : ℝ) / (q : ℝ) := by
        rw [← prod_union hdisj, hU]
      have hcardS : S.card = A.card + (S \ A).card := by
        rw [← card_union_of_disjoint hdisj, hU]
      rw [stageOneProb_def, hprodS, hcardS, pow_add, hsdiff]
      calc ((∏ q ∈ A, (2 : ℝ) / (q : ℝ)) * ∏ q ∈ S \ A, (2 : ℝ) / (q : ℝ)) *
              (∏ q ∈ (Q \ A) \ (S \ A), (1 - (2 : ℝ) / (q : ℝ))) *
              (((2 : ℝ)⁻¹) ^ A.card * ((2 : ℝ)⁻¹) ^ (S \ A).card)
          = ((∏ q ∈ A, (2 : ℝ) / (q : ℝ)) * ((2 : ℝ)⁻¹) ^ A.card) *
              (((∏ q ∈ S \ A, (2 : ℝ) / (q : ℝ)) * ((2 : ℝ)⁻¹) ^ (S \ A).card) *
                (∏ q ∈ (Q \ A) \ (S \ A), (1 - (2 : ℝ) / (q : ℝ)))) := by ring
        _ = (∏ q ∈ A, (1 : ℝ) / (q : ℝ)) *
              ((∏ q ∈ S \ A, (1 : ℝ) / (q : ℝ)) *
                (∏ q ∈ (Q \ A) \ (S \ A), (1 - (2 : ℝ) / (q : ℝ)))) := by
              rw [prod_two_div_mul_inv_two_pow A, prod_two_div_mul_inv_two_pow (S \ A)]
  rw [hbij, ← mul_sum, ← prod_add, primePowSetProb_def]
  congr 1
  refine prod_congr rfl fun q _ ↦ ?_
  ring

private lemma card_filter_subset_le_choose_middle {ℱ : Finset (Finset ℕ)}
    (hℱ_anti : IsAntichain (· ⊆ ·) (ℱ : Set (Finset ℕ))) (S : Finset ℕ) :
    (ℱ.filter (· ⊆ S)).card ≤ S.card.choose (S.card / 2) := by
  let 𝒢 : Finset (Finset {x // x ∈ S}) := (ℱ.filter (· ⊆ S)).image (Finset.subtype (· ∈ S))
  have hinj : Set.InjOn (Finset.subtype (· ∈ S)) (ℱ.filter (· ⊆ S) : Set (Finset ℕ)) := by
    intro A hA B hB hAB
    have hAS : A ⊆ S := (mem_filter.mp hA).2
    have hBS : B ⊆ S := (mem_filter.mp hB).2
    calc A = (A.subtype (· ∈ S)).map (Function.Embedding.subtype _) :=
          (subtype_map_of_mem fun _ hx ↦ hAS hx).symm
      _ = (B.subtype (· ∈ S)).map (Function.Embedding.subtype _) := by rw [hAB]
      _ = B := subtype_map_of_mem fun _ hx ↦ hBS hx
  have hcard : 𝒢.card = (ℱ.filter (· ⊆ S)).card := Finset.card_image_of_injOn hinj
  have h𝒢_anti : IsAntichain (· ⊆ ·) (𝒢 : Set (Finset {x // x ∈ S})) := by
    intro U hU V hV hUV hsub
    obtain ⟨A, hA, rfl⟩ := mem_image.mp hU
    obtain ⟨B, hB, rfl⟩ := mem_image.mp hV
    obtain ⟨hAℱ, hAS⟩ := mem_filter.mp hA
    obtain ⟨hBℱ, _⟩ := mem_filter.mp hB
    have hAB_ne : A ≠ B := fun h ↦ hUV (by rw [h])
    have hAB_sub : A ⊆ B := fun x hx ↦ by
      have huA : (⟨x, hAS hx⟩ : {y // y ∈ S}) ∈ A.subtype (· ∈ S) := mem_subtype.mpr hx
      exact mem_subtype.mp (hsub huA)
    exact hℱ_anti hAℱ hBℱ hAB_ne hAB_sub
  simpa [hcard, Fintype.card_coe] using h𝒢_anti.sperner

/-- Two-stage Sperner concentration inequality: for any finite set $Q \subseteq \mathbb{N}$ with
$\forall q \in Q,\ 2 \le q$, positive Stage-1 mean $\mu = \sum_{q \in Q} 2 / q > 0$, and inclusion
antichain $\mathcal{F} \subseteq \mathcal{P}(Q)$,
$\sum_{A \in \mathcal{F}} \mu_Q(A) \le 4 / \mu + 1 / \sqrt{\mu / 2}$. -/
theorem sum_primePowSetProb_antichain_le (Q : Finset ℕ) (hQ : ∀ q ∈ Q, 2 ≤ q)
    {ℱ : Finset (Finset ℕ)} (hℱ_sub : ℱ ⊆ Q.powerset)
    (hℱ_anti : IsAntichain (· ⊆ ·) (ℱ : Set (Finset ℕ)))
    (hμ : 0 < ∑ q ∈ Q, (2 : ℝ) / (q : ℝ)) :
    ∑ A ∈ ℱ, primePowSetProb Q A ≤
      4 / (∑ q ∈ Q, (2 : ℝ) / (q : ℝ)) +
        1 / Real.sqrt ((∑ q ∈ Q, (2 : ℝ) / (q : ℝ)) / 2) := by
  set μ : ℝ := ∑ q ∈ Q, (2 : ℝ) / (q : ℝ)
  have hswap :
      ∑ A ∈ ℱ, primePowSetProb Q A =
        ∑ S ∈ Q.powerset,
          stageOneProb Q S * (((ℱ.filter (· ⊆ S)).card : ℝ) / (2 : ℝ) ^ S.card) := by
    calc ∑ A ∈ ℱ, primePowSetProb Q A
        = ∑ A ∈ ℱ, ∑ S ∈ Q.powerset.filter (A ⊆ ·),
            stageOneProb Q S * ((2 : ℝ)⁻¹) ^ S.card :=
          sum_congr rfl fun A hA ↦ primePowSetProb_eq_sum_stageOneProb Q (hℱ_sub hA)
      _ = ∑ A ∈ ℱ, ∑ S ∈ Q.powerset,
            if A ⊆ S then stageOneProb Q S * ((2 : ℝ)⁻¹) ^ S.card else 0 := by
          refine sum_congr rfl fun A _ ↦ ?_
          rw [sum_filter]
      _ = ∑ S ∈ Q.powerset, ∑ A ∈ ℱ,
            if A ⊆ S then stageOneProb Q S * ((2 : ℝ)⁻¹) ^ S.card else 0 := sum_comm
      _ = ∑ S ∈ Q.powerset,
            stageOneProb Q S * (((ℱ.filter (· ⊆ S)).card : ℝ) / (2 : ℝ) ^ S.card) := by
          refine sum_congr rfl fun S _ ↦ ?_
          rw [← sum_filter, sum_const, nsmul_eq_mul, inv_pow, div_eq_mul_inv]
          ring
  have hsperner :
      ∑ S ∈ Q.powerset,
          stageOneProb Q S * (((ℱ.filter (· ⊆ S)).card : ℝ) / (2 : ℝ) ^ S.card) ≤
        ∑ S ∈ Q.powerset,
          stageOneProb Q S * ((S.card.choose (S.card / 2) : ℝ) / (2 : ℝ) ^ S.card) := by
    refine sum_le_sum fun S _ ↦ mul_le_mul_of_nonneg_left ?_ (stageOneProb_nonneg hQ)
    exact div_le_div_of_nonneg_right
      (Nat.cast_le.mpr (card_filter_subset_le_choose_middle hℱ_anti S)) (by positivity)
  rw [hswap]
  refine hsperner.trans ?_
  rw [← sum_filter_add_sum_filter_not Q.powerset (fun S ↦ (S.card : ℝ) ≤ μ / 2)]
  refine _root_.add_le_add ?_ ?_
  · calc ∑ S ∈ Q.powerset.filter (fun S ↦ (S.card : ℝ) ≤ μ / 2),
            stageOneProb Q S * ((S.card.choose (S.card / 2) : ℝ) / (2 : ℝ) ^ S.card)
        ≤ ∑ S ∈ Q.powerset.filter (fun S ↦ (S.card : ℝ) ≤ μ / 2), stageOneProb Q S := by
          refine sum_le_sum fun S _ ↦ mul_le_of_le_one_right (stageOneProb_nonneg hQ) ?_
          rw [div_le_one (by positivity)]
          exact_mod_cast Nat.choose_le_two_pow S.card (S.card / 2)
      _ ≤ 4 / μ := sum_stageOneProb_filter_card_le Q hQ rfl hμ
  · calc ∑ S ∈ Q.powerset.filter (fun S ↦ ¬ (S.card : ℝ) ≤ μ / 2),
            stageOneProb Q S * ((S.card.choose (S.card / 2) : ℝ) / (2 : ℝ) ^ S.card)
        ≤ ∑ S ∈ Q.powerset.filter (fun S ↦ ¬ (S.card : ℝ) ≤ μ / 2),
            stageOneProb Q S * (1 / Real.sqrt (μ / 2)) := by
          refine sum_le_sum fun S hS ↦ mul_le_mul_of_nonneg_left ?_ (stageOneProb_nonneg hQ)
          have hgt : μ / 2 < (S.card : ℝ) := lt_of_not_ge (mem_filter.mp hS).2
          have hScard_pos : 1 ≤ S.card := by
            have h0 : (0 : ℝ) < (S.card : ℝ) := by linarith
            exact Nat.pos_of_ne_zero (Nat.cast_ne_zero.mp h0.ne')
          exact (choose_middle_div_two_pow_le S.card hScard_pos).trans
            (one_div_le_one_div_of_le (Real.sqrt_pos.mpr (by positivity))
              (Real.sqrt_le_sqrt hgt.le))
      _ = (∑ S ∈ Q.powerset.filter (fun S ↦ ¬ (S.card : ℝ) ≤ μ / 2), stageOneProb Q S) *
            (1 / Real.sqrt (μ / 2)) := (sum_mul _ _ _).symm
      _ ≤ (∑ S ∈ Q.powerset, stageOneProb Q S) * (1 / Real.sqrt (μ / 2)) :=
          mul_le_mul_of_nonneg_right
            (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ ↦ stageOneProb_nonneg hQ)
            (by positivity)
      _ = 1 / Real.sqrt (μ / 2) := by rw [sum_stageOneProb_eq_one, one_mul]

end SpernerConcentration

/-! ### Abundancy-interval antichain bridge and concrete examples -/

section AbundancyAntichain

private lemma abundancyIndex_pos_of_pos {n : ℕ} (hn : 0 < n) : 0 < n.abundancyIndex := by
  rw [Nat.abundancyIndex]
  have hσ : 0 < ∑ d ∈ n.divisors, d :=
    Finset.sum_pos (fun _ hd ↦ Nat.pos_of_mem_divisors hd) ⟨1, Nat.one_mem_divisors.mpr hn.ne'⟩
  exact div_pos (Nat.cast_pos.mpr hσ) (Nat.cast_pos.mpr hn)

private lemma coprime_abundancyIndex_mul {m n : ℕ} (h : m.Coprime n) :
    (m * n).abundancyIndex = m.abundancyIndex * n.abundancyIndex := by
  simp only [Nat.abundancyIndex, ← ArithmeticFunction.sigma_one_apply,
    ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime h, Nat.cast_mul]
  ring

private lemma prime_abundancyIndex_eq {q : ℕ} (hq : q.Prime) :
    q.abundancyIndex = ((q : ℚ) + 1) / (q : ℚ) := by
  rw [Nat.abundancyIndex, hq.divisors, sum_pair hq.ne_one.symm]
  push_cast
  ring

private lemma abundancyIndex_prod_prime_eq {S : Finset ℕ} (hS : ∀ q ∈ S, q.Prime) :
    (∏ q ∈ S, q).abundancyIndex = ∏ q ∈ S, (((q : ℚ) + 1) / (q : ℚ)) := by
  induction S using Finset.cons_induction with
  | empty => simp [Nat.abundancyIndex]
  | cons p T hpT ih =>
    have hp : p.Prime := hS p (mem_cons_self p T)
    have hT : ∀ q ∈ T, q.Prime := fun q hq ↦ hS q (mem_cons_of_mem hq)
    have hcop : p.Coprime (∏ q ∈ T, q) := Nat.Coprime.prod_right fun q hq ↦
      (Nat.coprime_primes hp (hT q hq)).mpr (fun h ↦ hpT (h ▸ hq))
    rw [prod_cons, prod_cons, coprime_abundancyIndex_mul hcop, prime_abundancyIndex_eq hp, ih hT]

/-- Multiplicative ratio identity for `Nat.abundancyIndex` across nested squarefree prime subsets
$A \subseteq B$ coprime to $m$:
$I\bigl(m \prod_{q \in B} q\bigr) = I\bigl(m \prod_{q \in A} q\bigr) \prod_{q \in B \setminus A}
\frac{q + 1}{q}$. -/
theorem abundancyIndex_mul_prod_prime_eq {m : ℕ} {A B : Finset ℕ} (hAB : A ⊆ B)
    (hB_pr : ∀ q ∈ B, q.Prime) (hB_cop : ∀ q ∈ B, q.Coprime m) :
    (m * ∏ q ∈ B, q).abundancyIndex =
      (m * ∏ q ∈ A, q).abundancyIndex * ∏ q ∈ B \ A, (((q : ℚ) + 1) / (q : ℚ)) := by
  have hdisj : Disjoint A (B \ A) := disjoint_sdiff
  have hU : A ∪ (B \ A) = B := union_sdiff_of_subset hAB
  have hmul : m * ∏ q ∈ B, q = (m * ∏ q ∈ A, q) * ∏ q ∈ B \ A, q := by
    rw [mul_assoc, ← prod_union hdisj, hU]
  have hcop : (m * ∏ q ∈ A, q).Coprime (∏ q ∈ B \ A, q) := by
    refine Nat.Coprime.prod_right fun r hr ↦ ?_
    obtain ⟨hrB, hrA⟩ := mem_sdiff.mp hr
    refine Nat.Coprime.mul_left (hB_cop r hrB).symm (Nat.Coprime.prod_left fun q hqA ↦ ?_)
    have hq_pr : q.Prime := hB_pr q (hAB hqA)
    have hr_pr : r.Prime := hB_pr r hrB
    have hne : q ≠ r := fun h ↦ hrA (h ▸ hqA)
    exact (Nat.coprime_primes hq_pr hr_pr).mpr hne
  rw [hmul, coprime_abundancyIndex_mul hcop,
    abundancyIndex_prod_prime_eq fun q hq ↦ hB_pr q (mem_sdiff.mp hq).1]

private lemma one_le_prod_real {T : Finset ℕ} {f : ℕ → ℝ} (hf : ∀ r ∈ T, 1 ≤ f r) :
    1 ≤ ∏ r ∈ T, f r := by
  induction T using Finset.cons_induction with
  | empty => simp
  | cons a s _ ih =>
    rw [prod_cons]
    exact one_le_mul_of_one_le_of_one_le (hf a (mem_cons_self a s))
      (ih fun r hr ↦ hf r (mem_cons_of_mem hr))

/-- Abundancy-interval antichain criterion: for $m \ne 0$, a finite set $Q$ of primes coprime to
$m$ bounded above by $y_1 > 0$, and real thresholds $0 < c_1, c_2$ with $c_2 / c_1 < 1 + 1 / y_1$,
the family of subsets $A \subseteq Q$ with $c_1 \le I\bigl(m \prod_{q \in A} q\bigr) \le c_2$ is
an antichain under set inclusion. -/
theorem isAntichain_abundancyIndex_Icc {m : ℕ} (hm : m ≠ 0) {Q : Finset ℕ}
    (hQ : ∀ q ∈ Q, q.Prime ∧ q.Coprime m) {y₁ c₁ c₂ : ℝ} (hy₁ : 0 < y₁)
    (hQy : ∀ q ∈ Q, (q : ℝ) ≤ y₁) (hc₁ : 0 < c₁) (hc₂ : c₂ / c₁ < 1 + 1 / y₁) :
    IsAntichain (· ⊆ ·)
      ({A ∈ Q.powerset | c₁ ≤ ((m * ∏ q ∈ A, q).abundancyIndex : ℝ) ∧
        ((m * ∏ q ∈ A, q).abundancyIndex : ℝ) ≤ c₂} : Set (Finset ℕ)) := by
  intro A hA B hB hAB_ne hAB
  obtain ⟨hAQ_mem, hA_low, _⟩ := hA
  obtain ⟨hBQ_mem, _, hB_high⟩ := hB
  have hAQ : A ⊆ Q := mem_powerset.mp hAQ_mem
  have hBQ : B ⊆ Q := mem_powerset.mp hBQ_mem
  obtain ⟨q, hqB, hqA⟩ := exists_of_ssubset (ssubset_of_subset_of_ne hAB hAB_ne)
  have hqBA : q ∈ B \ A := mem_sdiff.mpr ⟨hqB, hqA⟩
  have hqQ : q ∈ Q := hBQ hqB
  have hq_pr : q.Prime := (hQ q hqQ).1
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq_pr.pos
  have hmA_pos : 0 < m * ∏ r ∈ A, r :=
    Nat.mul_pos (Nat.pos_of_ne_zero hm) (prod_pos fun r hr ↦ (hQ r (hAQ hr)).1.pos)
  have hIA_pos : 0 < ((m * ∏ r ∈ A, r).abundancyIndex : ℝ) :=
    Rat.cast_pos.mpr (abundancyIndex_pos_of_pos hmA_pos)
  have hIB_eq :
      ((m * ∏ r ∈ B, r).abundancyIndex : ℝ) =
        ((m * ∏ r ∈ A, r).abundancyIndex : ℝ) *
          ∏ r ∈ B \ A, (1 + 1 / (r : ℝ)) := by
    have hrat := abundancyIndex_mul_prod_prime_eq hAB
      (fun r hr ↦ (hQ r (hBQ hr)).1) (fun r hr ↦ (hQ r (hBQ hr)).2)
    have hcast := congrArg (fun x : ℚ ↦ (x : ℝ)) hrat
    push_cast at hcast
    rw [hcast]
    congr 1
    refine prod_congr rfl fun r hr ↦ ?_
    have hr_pos : (0 : ℝ) < (r : ℝ) :=
      Nat.cast_pos.mpr (hQ r (hBQ (mem_sdiff.mp hr).1)).1.pos
    have hr0 : (r : ℝ) ≠ 0 := hr_pos.ne'
    field_simp
  have hprod_ge : 1 + 1 / (q : ℝ) ≤ ∏ r ∈ B \ A, (1 + 1 / (r : ℝ)) := by
    rw [← mul_prod_erase (B \ A) (fun r ↦ 1 + 1 / (r : ℝ)) hqBA]
    refine le_mul_of_one_le_right (by positivity) (one_le_prod_real fun r _ ↦ ?_)
    have hnonneg : (0 : ℝ) ≤ 1 / (r : ℝ) := by positivity
    linarith
  have hq_ge : 1 + 1 / y₁ ≤ 1 + 1 / (q : ℝ) := by
    linarith [one_div_le_one_div_of_le hq_pos (hQy q hqQ)]
  have hc₂_lt : c₂ < c₁ * (1 + 1 / y₁) := by linarith [(div_lt_iff₀ hc₁).mp hc₂]
  have hfactor_pos : 0 < 1 + 1 / y₁ := by positivity
  have hlt : c₂ < c₂ :=
    calc c₂ < c₁ * (1 + 1 / y₁) := hc₂_lt
      _ ≤ ((m * ∏ r ∈ A, r).abundancyIndex : ℝ) * (1 + 1 / y₁) :=
          mul_le_mul_of_nonneg_right hA_low hfactor_pos.le
      _ ≤ ((m * ∏ r ∈ A, r).abundancyIndex : ℝ) * (1 + 1 / (q : ℝ)) :=
          mul_le_mul_of_nonneg_left hq_ge hIA_pos.le
      _ ≤ ((m * ∏ r ∈ A, r).abundancyIndex : ℝ) * ∏ r ∈ B \ A, (1 + 1 / (r : ℝ)) :=
          mul_le_mul_of_nonneg_left hprod_ge hIA_pos.le
      _ = ((m * ∏ r ∈ B, r).abundancyIndex : ℝ) := hIB_eq.symm
      _ ≤ c₂ := hB_high
  exact lt_irrefl c₂ hlt

/-- Explicit evaluation of `PaperLib.Nat.primePowSetProb` at $Q = \{3, 5\}$ and $A = \{3\}$:
$\mu_{\{3, 5\}}(\{3\}) = (1 / 3)(1 - 1 / 5) = 4 / 15$. -/
theorem primePowSetProb_three_five_singleton_three :
    primePowSetProb {3, 5} {3} = 4 / 15 := by
  have hsdiff : ({3, 5} : Finset ℕ) \ {3} = {5} := by decide
  rw [primePowSetProb_def, hsdiff, prod_singleton, prod_singleton]
  norm_num

-- Non-vacuity check on `Q = {3, 5}` for the middle-layer antichain `{{3}, {5}}`.
example :
    (∑ A ∈ ({{3}, {5}} : Finset (Finset ℕ)), primePowSetProb {3, 5} A = 2 / 5) ∧
      ∑ A ∈ ({{3}, {5}} : Finset (Finset ℕ)), primePowSetProb {3, 5} A ≤
        4 / (∑ q ∈ ({3, 5} : Finset ℕ), (2 : ℝ) / (q : ℝ)) +
          1 / Real.sqrt ((∑ q ∈ ({3, 5} : Finset ℕ), (2 : ℝ) / (q : ℝ)) / 2) := by
  have h5 : primePowSetProb {3, 5} {5} = 2 / 15 := by
    have hsdiff : ({3, 5} : Finset ℕ) \ {5} = {3} := by decide
    rw [primePowSetProb_def, hsdiff, prod_singleton, prod_singleton]
    norm_num
  have hne : ({3} : Finset ℕ) ≠ {5} := by decide
  refine ⟨?_, ?_⟩
  · rw [sum_pair hne, primePowSetProb_three_five_singleton_three, h5]
    norm_num
  · refine sum_primePowSetProb_antichain_le {3, 5} (by decide) (by decide) ?_ ?_
    · intro A hA B hB hAB hsub
      simp only [coe_insert, coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff] at hA hB
      rcases hA with rfl | rfl <;> rcases hB with rfl | rfl
      · exact hAB rfl
      · exact absurd (hsub (mem_singleton_self 3)) (by decide)
      · exact absurd (hsub (mem_singleton_self 5)) (by decide)
      · exact hAB rfl
    · rw [sum_pair (by decide : (3 : ℕ) ≠ 5)]
      norm_num

-- Non-vacuity check for `isAntichain_abundancyIndex_Icc` at `m = 2`, `Q = {3, 5}`, `y₁ = 5`,
-- `c₁ = 9 / 5`, and `c₂ = 2`.
example :
    ({A ∈ ({3, 5} : Finset ℕ).powerset |
        (9 / 5 : ℝ) ≤ ((2 * ∏ q ∈ A, q).abundancyIndex : ℝ) ∧
          ((2 * ∏ q ∈ A, q).abundancyIndex : ℝ) ≤ 2} : Set (Finset ℕ)) =
      ({{3}, {5}} : Set (Finset ℕ)) ∧
    IsAntichain (· ⊆ ·)
      ({A ∈ ({3, 5} : Finset ℕ).powerset |
        (9 / 5 : ℝ) ≤ ((2 * ∏ q ∈ A, q).abundancyIndex : ℝ) ∧
          ((2 * ∏ q ∈ A, q).abundancyIndex : ℝ) ≤ 2} : Set (Finset ℕ)) := by
  have hQ : ∀ q ∈ ({3, 5} : Finset ℕ), q.Prime ∧ q.Coprime 2 := by decide
  have hQy : ∀ q ∈ ({3, 5} : Finset ℕ), (q : ℝ) ≤ 5 := by
    intro q hq
    simp only [mem_insert, mem_singleton] at hq
    rcases hq with rfl | rfl <;> norm_num
  have hanti := isAntichain_abundancyIndex_Icc (m := 2) (by decide) hQ
    (y₁ := (5 : ℝ)) (c₁ := (9 : ℝ) / 5) (c₂ := (2 : ℝ)) (by norm_num) hQy
    (by norm_num) (by norm_num)
  refine ⟨?_, hanti⟩
  have h2 : (2 : ℕ).abundancyIndex = 3 / 2 := by
    rw [prime_abundancyIndex_eq Nat.prime_two]
    norm_num
  have h6 : (6 : ℕ).abundancyIndex = 2 := by
    have hmul := abundancyIndex_mul_prod_prime_eq (m := 2) (A := ∅) (B := {3})
      (empty_subset _) (by decide) (by decide)
    have hsdiff : ({3} : Finset ℕ) \ ∅ = {3} := by decide
    rw [prod_singleton, prod_empty, mul_one, hsdiff, prod_singleton, h2] at hmul
    norm_num at hmul
    exact hmul
  have h10 : (10 : ℕ).abundancyIndex = 9 / 5 := by
    have hmul := abundancyIndex_mul_prod_prime_eq (m := 2) (A := ∅) (B := {5})
      (empty_subset _) (by decide) (by decide)
    have hsdiff : ({5} : Finset ℕ) \ ∅ = {5} := by decide
    rw [prod_singleton, prod_empty, mul_one, hsdiff, prod_singleton, h2] at hmul
    norm_num at hmul
    exact hmul
  have h30 : (30 : ℕ).abundancyIndex = 12 / 5 := by
    have hmul := abundancyIndex_mul_prod_prime_eq (m := 2) (A := {3}) (B := {3, 5})
      (by decide) (by decide) (by decide)
    have hsdiff : ({3, 5} : Finset ℕ) \ {3} = {5} := by decide
    rw [prod_pair (by decide : (3 : ℕ) ≠ 5), prod_singleton, hsdiff, prod_singleton] at hmul
    rw [show (2 * (3 * 5) : ℕ) = 30 by rfl, show (2 * 3 : ℕ) = 6 by rfl, h6] at hmul
    norm_num at hmul
    exact hmul
  have hpow : ({3, 5} : Finset ℕ).powerset = {∅, {3}, {5}, {3, 5}} := by decide
  ext A
  simp only [Set.mem_ofPred_eq, hpow, mem_insert, mem_singleton, Set.mem_insert_iff,
    Set.mem_singleton_iff]
  constructor
  · rintro ⟨rfl | rfl | rfl | rfl, hlow, hhigh⟩
    · rw [prod_empty, mul_one, h2] at hlow
      norm_num at hlow
    · exact Or.inl rfl
    · exact Or.inr rfl
    · rw [prod_pair (by decide : (3 : ℕ) ≠ 5), show (2 * (3 * 5) : ℕ) = 30 by rfl, h30] at hhigh
      norm_num at hhigh
  · rintro (rfl | rfl)
    · refine ⟨Or.inr (Or.inl rfl), ?_, ?_⟩ <;>
        (rw [prod_singleton, show (2 * 3 : ℕ) = 6 by rfl, h6]; norm_num)
    · refine ⟨Or.inr (Or.inr (Or.inl rfl)), ?_, ?_⟩ <;>
        (rw [prod_singleton, show (2 * 5 : ℕ) = 10 by rfl, h10]; norm_num)

end AbundancyAntichain

end PaperLib.Nat
