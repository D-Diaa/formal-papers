module

public import PaperLib.NumberTheory.Pretentious.Basic
public import Mathlib.NumberTheory.DirichletCharacter.Basic

import PaperLib.NumberTheory.Analytic.PolyaVinogradov
import PaperLib.NumberTheory.Pretentious.Convergence
import PaperLib.NumberTheory.Sieve.ProgressionReciprocal
import Mathlib.NumberTheory.DirichletCharacter.Orthogonality
import TauCeti.NumberTheory.DirichletCharacter.PartialSum

/-!
# Pretentious Character Distance Sums and Maximal Incomplete Character Sums

Layer 3 pretentious character-sum and distance infrastructure:
* Elementary square-root lower bounds for Euler's totient function (`Nat.le_two_mul_totient_sq`,
  `Nat.sqrt_le_sqrt_two_mul_totient`, `Nat.exists_sqrt_le_mul_totient`).
* Maximal incomplete character sum `DirichletCharacter.maxCharSum`, Pólya–Vinogradov bound,
  conjugation identity `DirichletCharacter.inv_apply_eq_conj`, and primitive witnesses
  (`DirichletCharacter.exists_isPrimitive_mod_three_maxCharSum_eq_one`).
* Pretentious distance sum-of-squares inequalities (`Pretentious.distanceOn_prod_le_sum`,
  `Pretentious.one_div_card_mul_distanceSqOn_prod_le_sum`,
  `Pretentious.one_div_card_mul_distanceSq_one_prod_le_sum`,
  `Pretentious.one_div_card_mul_distanceSq_dirichletTwist_prod_le_sum`).
* Unconditional Siegel–Walfisz pretentious distance lower bounds
  (`Pretentious.exists_mul_log_log_le_distanceSq_dirichletTwist`,
  `Pretentious.exists_nat_mul_log_log_le_distanceSq_dirichletTwist`).

## Main declarations

* `Nat.le_two_mul_totient_sq`, `Nat.sqrt_le_sqrt_two_mul_totient`,
  `Nat.exists_sqrt_le_mul_totient`.
* `DirichletCharacter.maxCharSum`, `DirichletCharacter.inv_apply_eq_conj`,
  `DirichletCharacter.maxCharSum_inv`,
  `DirichletCharacter.IsPrimitive.maxCharSum_le_polyaVinogradov`,
  `DirichletCharacter.exists_isPrimitive_mod_three_maxCharSum_eq_one`.
* `Pretentious.distanceOn_prod_le_sum`, `Pretentious.one_div_card_mul_distanceSqOn_prod_le_sum`,
  `Pretentious.one_div_card_mul_distanceSq_one_prod_le_sum`,
  `Pretentious.one_div_card_mul_distanceSq_dirichletTwist_prod_le_sum`.
* `Pretentious.exists_mul_log_log_le_distanceSq_dirichletTwist`,
  `Pretentious.exists_nat_mul_log_log_le_distanceSq_dirichletTwist`.
-/

@[expose] public section

open scoped BigOperators

/-! ### Section 1: Elementary totient bounds -/

namespace Nat

private lemma odd_le_totient_sq : ∀ u : ℕ, 1 ≤ u → Odd u → u ≤ u.totient ^ 2 := by
  intro u; induction u using Nat.strong_induction_on with | ind u ih =>
  intro hu1 hodd; rcases eq_or_lt_of_le hu1 with rfl | hu2; · simp
  let p := u.minFac; have hp := Nat.minFac_prime (by omega : u ≠ 1)
  have hp_dvd := Nat.minFac_dvd u
  have hp3 : 3 ≤ p := by
    have := hp.two_le
    have : p ≠ 2 := fun h2 ↦ by
      rcases hodd with ⟨k, hk⟩; have : 2 ∣ u := h2 ▸ hp_dvd; omega
    omega
  let k := u.factorization p
  have hk1 : 1 ≤ k := hp.factorization_pos_of_dvd (by omega) hp_dvd
  let v := u / p ^ k; have hmul : p ^ k * v = u := Nat.ordProj_mul_ordCompl_eq_self u p
  have hcop : (p ^ k).Coprime v := (Nat.coprime_ordCompl hp (by omega)).pow_left k
  have hv_pos : 1 ≤ v := Nat.pos_of_ne_zero fun hv0 ↦ by rw [hv0, mul_zero] at hmul; omega
  have hpk_le : p ^ k ≤ (p ^ k).totient ^ 2 := by
    rw [Nat.totient_prime_pow hp hk1, mul_pow, ← pow_mul, show p ^ k = p ^ (k - 1) * p by
      rw [← pow_succ, Nat.sub_add_cancel hk1]]
    exact Nat.mul_le_mul (Nat.pow_le_pow_right hp.pos (by omega))
      (by zify [hp.one_le]; nlinarith)
  rcases eq_or_lt_of_le hv_pos with hv1 | hv2
  · rw [← hmul, ← hv1, mul_one]; exact hpk_le
  · rw [← hmul, Nat.totient_mul hcop, mul_pow]
    exact Nat.mul_le_mul hpk_le (ih v (by
      rw [← hmul]; exact lt_mul_of_one_lt_left (by omega) (one_lt_pow₀ (by omega) (by omega)))
      (by omega) (Nat.odd_mul.mp (hmul.symm ▸ hodd)).2)

/-- Every positive integer $m \ge 1$ satisfies $m \le 2 \varphi(m)^2$. -/
theorem le_two_mul_totient_sq {m : ℕ} (hm : 1 ≤ m) : m ≤ 2 * m.totient ^ 2 := by
  obtain ⟨a, u, hu_odd, rfl⟩ := Nat.exists_eq_two_pow_mul_odd (by omega : m ≠ 0)
  have h2_le : 2 ^ a ≤ 2 * (2 ^ a).totient ^ 2 := by
    rcases Nat.eq_zero_or_pos a with rfl | ha; · simp
    rw [Nat.totient_prime_pow Nat.prime_two ha, show 2 - 1 = 1 by rfl, mul_one, ← pow_mul,
      ← pow_succ']
    exact Nat.pow_le_pow_right (by decide) (by omega)
  rw [Nat.totient_mul (hu_odd.coprime_two_right.symm.pow_left a), mul_pow, ← mul_assoc]
  exact Nat.mul_le_mul h2_le (odd_le_totient_sq u hu_odd.pos hu_odd)

/-- Every positive integer $m \ge 1$ satisfies $\sqrt{m} \le \sqrt{2}\,\varphi(m)$. -/
theorem sqrt_le_sqrt_two_mul_totient {m : ℕ} (hm : 1 ≤ m) :
    Real.sqrt m ≤ Real.sqrt 2 * (m.totient : ℝ) :=
  (Real.sqrt_le_sqrt (show (m : ℝ) ≤ 2 * (m.totient : ℝ) ^ 2 by
    exact_mod_cast le_two_mul_totient_sq hm)).trans_eq
    (by rw [Real.sqrt_mul zero_le_two, Real.sqrt_sq (Nat.cast_nonneg _)])

/-- There exists an absolute constant $D \ge 1$ such that $\sqrt{m} \le D \varphi(m)$ for all
$m \ge 1$. -/
theorem exists_sqrt_le_mul_totient :
    ∃ D : ℝ, 1 ≤ D ∧ ∀ m : ℕ, 1 ≤ m → Real.sqrt m ≤ D * (m.totient : ℝ) :=
  ⟨Real.sqrt 2, by simp, fun _ hm ↦ sqrt_le_sqrt_two_mul_totient hm⟩

end Nat

/-! ### Section 2: Maximal character sum -/

namespace DirichletCharacter

/-- The maximal incomplete character sum
$M(\chi) = \max_{1 \le t \le q} \bigl\|\sum_{n=1}^t \chi(n)\bigr\|$ for a complex Dirichlet
character $\chi$ modulo $q$, equal to $0$ at level $q = 0$. -/
noncomputable def maxCharSum {q : ℕ} (χ : DirichletCharacter ℂ q) : ℝ :=
  if hq : 1 ≤ q then
    (Finset.Icc 1 q).sup' (Finset.nonempty_Icc.mpr hq)
      (fun t : ℕ ↦ ‖∑ n ∈ Finset.Icc 1 t, χ n‖)
  else 0

/-- Definitional expansion of `DirichletCharacter.maxCharSum`. -/
theorem maxCharSum_def {q : ℕ} (χ : DirichletCharacter ℂ q) :
    χ.maxCharSum = if hq : 1 ≤ q then
      (Finset.Icc 1 q).sup' (Finset.nonempty_Icc.mpr hq)
        (fun t : ℕ ↦ ‖∑ n ∈ Finset.Icc 1 t, χ n‖)
    else 0 := rfl

@[simp]
theorem maxCharSum_zero_level (χ : DirichletCharacter ℂ 0) : χ.maxCharSum = 0 := by
  simp [maxCharSum_def]

theorem maxCharSum_eq_sup' {q : ℕ} (hq : 1 ≤ q) (χ : DirichletCharacter ℂ q) :
    χ.maxCharSum = (Finset.Icc 1 q).sup' (Finset.nonempty_Icc.mpr hq)
      (fun t : ℕ ↦ ‖∑ n ∈ Finset.Icc 1 t, χ n‖) := by simp [maxCharSum_def, hq]

/-- Every partial sum $\bigl\|\sum_{n=1}^t \chi(n)\bigr\|$ with $1 \le t \le q$ is bounded by
`χ.maxCharSum`. -/
theorem norm_sum_Icc_le_maxCharSum {q t : ℕ} (χ : DirichletCharacter ℂ q)
    (ht1 : 1 ≤ t) (htq : t ≤ q) : ‖∑ n ∈ Finset.Icc 1 t, χ n‖ ≤ χ.maxCharSum := by
  rw [maxCharSum_eq_sup' (ht1.trans htq)]
  exact Finset.le_sup' (fun s : ℕ ↦ ‖∑ n ∈ Finset.Icc 1 s, χ n‖) (Finset.mem_Icc.mpr ⟨ht1, htq⟩)

/-- `DirichletCharacter.maxCharSum` is always nonnegative. -/
theorem maxCharSum_nonneg {q : ℕ} (χ : DirichletCharacter ℂ q) : 0 ≤ χ.maxCharSum := by
  rcases Nat.eq_zero_or_pos q with rfl | hq; · simp
  exact (norm_nonneg _).trans (χ.norm_sum_Icc_le_maxCharSum le_rfl hq)

/-- For $q \ge 1$, the maximum in `χ.maxCharSum` is attained at some $t \in [1, q]$. -/
theorem exists_mem_Icc_norm_sum_eq_maxCharSum {q : ℕ} (hq : 1 ≤ q) (χ : DirichletCharacter ℂ q) :
    ∃ t ∈ Finset.Icc 1 q, ‖∑ n ∈ Finset.Icc 1 t, χ n‖ = χ.maxCharSum := by
  rw [maxCharSum_eq_sup' hq]
  obtain ⟨t, ht, hmax⟩ := Finset.exists_mem_eq_sup' (Finset.nonempty_Icc.mpr hq)
    (fun s : ℕ ↦ ‖∑ n ∈ Finset.Icc 1 s, χ n‖)
  exact ⟨t, ht, hmax.symm⟩

/-- Trivial upper bound $M(\chi) \le q$ for every complex Dirichlet character modulo $q$. -/
theorem maxCharSum_le_level {q : ℕ} (χ : DirichletCharacter ℂ q) : χ.maxCharSum ≤ (q : ℝ) := by
  rcases Nat.eq_zero_or_pos q with rfl | hq; · simp
  have : NeZero q := ⟨hq.ne'⟩; rw [maxCharSum_eq_sup' hq, Finset.sup'_le_iff]; intro t ht
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum (g := fun _ ↦ (1 : ℝ))
    fun (n : ℕ) _ ↦ χ.norm_le_one n).trans ?_)
  rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul, mul_one]
  exact_mod_cast (Finset.mem_Icc.mp ht).2

/-- The inverse of a complex Dirichlet character agrees pointwise with complex conjugation. -/
theorem inv_apply_eq_conj {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (a : ZMod q) :
    χ⁻¹ a = starRingEnd ℂ (χ a) := by
  rw [MulChar.inv_apply_eq_inv']
  by_cases ha : IsUnit a
  · have hnorm : ‖χ a‖ = 1 := by simpa only [IsUnit.unit_spec] using χ.unit_norm_eq_one ha.unit
    exact (eq_inv_of_mul_eq_one_right <| by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hnorm, one_pow, Complex.ofReal_one]).symm
  · rw [MulChar.map_nonunit χ ha, map_zero, inv_zero]

/-- Complex conjugation / inversion preserves `DirichletCharacter.maxCharSum`. -/
@[simp]
theorem maxCharSum_inv {q : ℕ} (χ : DirichletCharacter ℂ q) : χ⁻¹.maxCharSum = χ.maxCharSum := by
  rcases Nat.eq_zero_or_pos q with rfl | hq; · simp
  have : NeZero q := ⟨hq.ne'⟩; rw [maxCharSum_eq_sup' hq, maxCharSum_eq_sup' hq]
  refine Finset.sup'_congr (Finset.nonempty_Icc.mpr hq) rfl fun t _ ↦ ?_
  simp_rw [inv_apply_eq_conj χ, ← map_sum, Complex.norm_conj]

@[simp]
theorem maxCharSum_one_mod_one : (1 : DirichletCharacter ℂ 1).maxCharSum = 1 := by
  rw [maxCharSum_eq_sup' le_rfl]; simp

/-- Pólya–Vinogradov bound for `DirichletCharacter.maxCharSum`: for every $q \ge 2$ and every
primitive complex Dirichlet character $\chi$ modulo $q$, $M(\chi) \le \sqrt{q}\,(1 + \log q)$. -/
theorem IsPrimitive.maxCharSum_le_polyaVinogradov {q : ℕ} (hq : 2 ≤ q)
    {χ : DirichletCharacter ℂ q} (hχ : χ.IsPrimitive) :
    χ.maxCharSum ≤ Real.sqrt q * (1 + Real.log q) := by
  rw [maxCharSum_eq_sup' (by omega)]; refine Finset.sup'_le _ _ fun t _ ↦ ?_
  have himg : (Finset.Icc 1 t).image (Nat.cast : ℕ → ℤ) = Finset.Ioc (0 : ℤ) (t : ℤ) := by
    ext m; simp only [Finset.mem_image, Finset.mem_Icc, Finset.mem_Ioc]
    exact ⟨fun ⟨_, _, _⟩ ↦ ⟨by omega, by omega⟩,
      fun ⟨_, _⟩ ↦ ⟨m.toNat, ⟨by omega, by omega⟩, by omega⟩⟩
  rw [show ∑ n ∈ Finset.Icc 1 t, χ n = ∑ m ∈ Finset.Ioc (0 : ℤ) (t : ℤ), χ m by
    rw [← himg, Finset.sum_image (fun _ _ _ _ h ↦ Nat.cast_injective (R := ℤ) h)]; simp]
  exact hχ.norm_sum_Ioc_le_polyaVinogradov hq 0 t

/-- Concrete non-vacuity witness: the primitive Dirichlet character modulo $3$ is odd and has
maximal character sum equal to $1$. -/
theorem exists_isPrimitive_mod_three_maxCharSum_eq_one :
    ∃ χ : DirichletCharacter ℂ 3, χ.IsPrimitive ∧ χ (-1) = -1 ∧ χ.maxCharSum = 1 := by
  obtain ⟨χ, hχ⟩ := exists_isPrimitive_mod_three
  have hne1 : χ ≠ 1 := fun h1 ↦ by rw [isPrimitive_def, h1, conductor_one] at hχ; omega
  have hz0 : χ (0 : ZMod 3) = 0 := MulChar.map_zero χ
  have hχ2 : χ (2 : ZMod 3) = -1 := by
    have hall : ∑ a : ZMod 3, χ a = 0 := MulChar.sum_eq_zero_of_ne_one hne1
    rw [show (Finset.univ : Finset (ZMod 3)) = {0, 1, 2} by decide, Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_singleton, hz0, map_one, zero_add] at hall
    exact eq_neg_of_add_eq_zero_right hall
  refine ⟨χ, hχ, by simpa [show (-1 : ZMod 3) = 2 by decide] using hχ2, le_antisymm ?_ ?_⟩
  · rw [maxCharSum_eq_sup' (by decide), Finset.sup'_le_iff]; intro t ht
    rcases Finset.mem_Icc.mp ht with ⟨_, _⟩; interval_cases t
    · simp
    · rw [show Finset.Icc 1 2 = {1, 2} by decide, Finset.sum_pair (by decide)]; simp [hχ2]
    · rw [show Finset.Icc 1 3 = {1, 2, 3} by decide, Finset.sum_insert (by decide),
        Finset.sum_insert (by decide), Finset.sum_singleton]
      simp [show (3 : ZMod 3) = 0 by decide, hz0, hχ2]
  · simpa using χ.norm_sum_Icc_le_maxCharSum le_rfl (by decide : 1 ≤ 3)

end DirichletCharacter

/-! ### Section 3: Pretentious distance sum-of-squares inequalities -/

namespace Pretentious

/-- Finite-product subadditivity of `Pretentious.distanceOn` over an arbitrary index `Finset`. -/
theorem distanceOn_prod_le_sum {ι : Type*} (s : Finset ι) {f h : ι → ℕ → ℂ} {y x : ℝ}
    (hf : ∀ j ∈ s, ∀ p ∈ primesInRange y x, ‖f j p‖ ≤ 1)
    (hh : ∀ j ∈ s, ∀ p ∈ primesInRange y x, ‖h j p‖ ≤ 1) :
    distanceOn (fun n ↦ ∏ j ∈ s, f j n) (fun n ↦ ∏ j ∈ s, h j n) y x ≤
      ∑ j ∈ s, distanceOn (f j) (h j) y x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa using (distanceOn_self_of_norm_eq_one (y := y) (x := x) fun _ _ ↦ norm_one).le
  | @insert a s ha ih =>
    simp only [Finset.prod_insert ha, Finset.sum_insert ha]
    have hfs : ∀ p ∈ primesInRange y x, ‖∏ j ∈ s, f j p‖ ≤ 1 := fun p hp ↦
      (norm_prod _ _).trans_le (Finset.prod_le_one₀ (fun _ _ ↦ norm_nonneg _)
        fun j hj ↦ hf j (Finset.mem_insert_of_mem hj) p hp)
    have hhs : ∀ p ∈ primesInRange y x, ‖∏ j ∈ s, h j p‖ ≤ 1 := fun p hp ↦
      (norm_prod _ _).trans_le (Finset.prod_le_one₀ (fun _ _ ↦ norm_nonneg _)
        fun j hj ↦ hh j (Finset.mem_insert_of_mem hj) p hp)
    linarith [distanceOn_mul_le (hf a (Finset.mem_insert_self a s)) hfs
        (hh a (Finset.mem_insert_self a s)) hhs,
      ih (fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))
        (fun j hj ↦ hh j (Finset.mem_insert_of_mem hj))]

/-- Cauchy–Schwarz sum-of-squares lower bound for `Pretentious.distanceSqOn` over a finite
pointwise product of `1`-bounded functions:
$\frac{1}{|s|} \mathbb{D}^2\bigl(\prod_{j \in s} f_j, \prod_{j \in s} h_j; y, x\bigr)
\le \sum_{j \in s} \mathbb{D}^2(f_j, h_j; y, x)$. -/
theorem one_div_card_mul_distanceSqOn_prod_le_sum {ι : Type*} (s : Finset ι)
    {f h : ι → ℕ → ℂ} {y x : ℝ}
    (hf : ∀ j ∈ s, ∀ p ∈ primesInRange y x, ‖f j p‖ ≤ 1)
    (hh : ∀ j ∈ s, ∀ p ∈ primesInRange y x, ‖h j p‖ ≤ 1) :
    (1 / (s.card : ℝ)) * distanceSqOn (fun n ↦ ∏ j ∈ s, f j n) (fun n ↦ ∏ j ∈ s, h j n) y x ≤
      ∑ j ∈ s, distanceSqOn (f j) (h j) y x := by
  rcases s.eq_empty_or_nonempty with rfl | hne; · simp
  have hcard_pos : (0 : ℝ) < s.card := Nat.cast_pos.mpr hne.card_pos
  have hfp : ∀ p ∈ primesInRange y x, ‖∏ j ∈ s, f j p‖ ≤ 1 := fun p hp ↦
    (norm_prod _ _).trans_le (Finset.prod_le_one₀ (fun _ _ ↦ norm_nonneg _)
      fun j hj ↦ hf j hj p hp)
  have hhp : ∀ p ∈ primesInRange y x, ‖∏ j ∈ s, h j p‖ ≤ 1 := fun p hp ↦
    (norm_prod _ _).trans_le (Finset.prod_le_one₀ (fun _ _ ↦ norm_nonneg _)
      fun j hj ↦ hh j hj p hp)
  rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ hcard_pos, ← sq_distanceOn hfp hhp]
  calc (distanceOn (fun n ↦ ∏ j ∈ s, f j n) (fun n ↦ ∏ j ∈ s, h j n) y x) ^ 2
      ≤ (∑ j ∈ s, 1 * distanceOn (f j) (h j) y x) ^ 2 := by
        simpa using pow_le_pow_left₀ (distanceOn_nonneg _ _ y x) (distanceOn_prod_le_sum s hf hh) 2
    _ ≤ (∑ _j ∈ s, (1 : ℝ) ^ 2) * ∑ j ∈ s, (distanceOn (f j) (h j) y x) ^ 2 :=
        Finset.sum_mul_sq_le_sq_mul_sq s (fun _ ↦ 1) (fun j ↦ distanceOn (f j) (h j) y x)
    _ = (∑ j ∈ s, distanceSqOn (f j) (h j) y x) * (s.card : ℝ) := by
        rw [Finset.sum_const, nsmul_eq_mul, one_pow, mul_one, mul_comm]
        exact congrArg (· * (s.card : ℝ))
          (Finset.sum_congr rfl fun j hj ↦ sq_distanceOn (hf j hj) (hh j hj))

/-- Specialization of `Pretentious.one_div_card_mul_distanceSqOn_prod_le_sum` to `distanceSq` when
$\prod_{j \in s} f_j(p) = 1$ on all primes $p \le x$. -/
theorem one_div_card_mul_distanceSq_one_prod_le_sum {ι : Type*} (s : Finset ι)
    {f h : ι → ℕ → ℂ} {x : ℝ}
    (hf : ∀ j ∈ s, ∀ p ∈ primesInRange 0 x, ‖f j p‖ ≤ 1)
    (hh : ∀ j ∈ s, ∀ p ∈ primesInRange 0 x, ‖h j p‖ ≤ 1)
    (hprod : ∀ p ∈ primesInRange 0 x, (∏ j ∈ s, f j p) = 1) :
    (1 / (s.card : ℝ)) * distanceSq (fun _ ↦ 1) (fun n ↦ ∏ j ∈ s, h j n) x ≤
      ∑ j ∈ s, distanceSq (f j) (h j) x := by
  rw [show distanceSq (fun _ ↦ 1) (fun n ↦ ∏ j ∈ s, h j n) x =
      distanceSqOn (fun n ↦ ∏ j ∈ s, f j n) (fun n ↦ ∏ j ∈ s, h j n) 0 x by
    rw [distanceSq_def, distanceSqOn_def, distanceSqOn_def]
    exact Finset.sum_congr rfl fun p hp ↦ by rw [hprod p hp]]
  exact one_div_card_mul_distanceSqOn_prod_le_sum s hf hh

private lemma mulChar_finset_prod_apply {ι R S : Type*} [CommMonoid R] [CommMonoidWithZero S]
    (t : Finset ι) (F : ι → MulChar R S) {a : R} (ha : IsUnit a) :
    (∏ i ∈ t, F i) a = ∏ i ∈ t, F i a := by
  classical
  induction t using Finset.induction_on with
  | empty => simp [MulChar.one_apply ha]
  | @insert x t hx ih => simp [Finset.prod_insert hx, ih]

private lemma not_unique_prime_dvd_of_prod_changeLevel_eq_one {ι : Type*}
    {s : Finset ι} {q : ι → ℕ} [∀ j, NeZero (q j)] {Q : ℕ} [NeZero Q]
    (hq : ∀ j ∈ s, q j ∣ Q) {χ : (j : ι) → DirichletCharacter ℂ (q j)}
    (hprim : ∀ j ∈ s, (χ j).IsPrimitive)
    (hprod : (∏ j ∈ s.attach, DirichletCharacter.changeLevel (hq j.1 j.2) (χ j.1)) = 1)
    {p : ℕ} (hp : p.Prime) {j₀ : ι} (hj₀ : j₀ ∈ s) (hp_j₀ : p ∣ q j₀)
    (hp_only : ∀ j ∈ s, j ≠ j₀ → ¬ (p ∣ q j)) : False := by
  classical
  let D : ℕ := ∏ j ∈ s.erase j₀, q j
  have hD_pos : 0 < D := Finset.prod_pos fun j _ ↦ NeZero.pos (q j)
  have : NeZero D := ⟨hD_pos.ne'⟩; let L : ℕ := (q j₀ * D) * Q
  have : NeZero (q j₀ * D) := ⟨(Nat.mul_pos (NeZero.pos (q j₀)) hD_pos).ne'⟩
  have : NeZero L := ⟨(Nat.mul_pos (Nat.mul_pos (NeZero.pos (q j₀)) hD_pos) (NeZero.pos Q)).ne'⟩
  let ψ : DirichletCharacter ℂ D := (∏ j ∈ (s.erase j₀).attach,
    DirichletCharacter.changeLevel (Finset.dvd_prod_of_mem q j.2) (χ j.1))⁻¹
  have hdL := Nat.dvd_mul_right (q j₀ * D) Q; have hQL := Nat.dvd_mul_left Q (q j₀ * D)
  have heq_L : DirichletCharacter.changeLevel hdL
      ((χ j₀).changeLevel (Nat.dvd_mul_right (q j₀) D)) =
      DirichletCharacter.changeLevel hdL (ψ.changeLevel (Nat.dvd_mul_left D (q j₀))) := by
    rw [← DirichletCharacter.changeLevel_trans _ (Nat.dvd_mul_right (q j₀) D) hdL,
      map_inv, map_inv, map_prod, map_prod]
    let emb : {j // j ∈ s.erase j₀} → {j // j ∈ s} :=
      fun x ↦ ⟨x.1, Finset.mem_of_mem_erase x.2⟩
    have himg : (s.erase j₀).attach.image emb = s.attach.erase ⟨j₀, hj₀⟩ := by
      ext y; simp only [Finset.mem_image, Finset.mem_attach, true_and, Finset.mem_erase, emb]
      refine ⟨fun ⟨x, hx⟩ ↦ ⟨by subst hx; exact Subtype.coe_ne_coe.mp (Finset.ne_of_mem_erase x.2),
        trivial⟩, fun ⟨hne, _⟩ ↦ ⟨⟨y.1, Finset.mem_erase.mpr
          ⟨Subtype.coe_ne_coe.mpr hne, y.2⟩⟩, Subtype.ext rfl⟩⟩
    have hprod_eq : (∏ x ∈ (s.erase j₀).attach, DirichletCharacter.changeLevel hdL
          ((DirichletCharacter.changeLevel (Nat.dvd_mul_left D (q j₀)))
            ((DirichletCharacter.changeLevel (Finset.dvd_prod_of_mem q x.2)) (χ x.1)))) =
        ∏ y ∈ s.attach.erase ⟨j₀, hj₀⟩,
          DirichletCharacter.changeLevel (dvd_trans (hq y.1 y.2) hQL) (χ y.1) := by
      rw [← himg, Finset.prod_image (fun _ _ _ _ h ↦ Subtype.ext (Subtype.mk.inj h))]
      exact Finset.prod_congr rfl fun x _ ↦ by simp only [← DirichletCharacter.changeLevel_trans]
    rw [hprod_eq]
    have hall : DirichletCharacter.changeLevel hQL
        (∏ j ∈ s.attach, DirichletCharacter.changeLevel (hq j.1 j.2) (χ j.1)) = 1 := by
      rw [hprod, map_one]
    rw [map_prod, ← Finset.mul_prod_erase s.attach _ (Finset.mem_attach s ⟨j₀, hj₀⟩)] at hall
    simp_rw [← DirichletCharacter.changeLevel_trans] at hall; exact eq_inv_of_mul_eq_one_left hall
  have hcond_le : (χ j₀).conductor ≤ (q j₀).gcd D := Nat.sInf_le
    ((DirichletCharacter.mem_conductorSet_iff (χ j₀)).mpr (DirichletCharacter.factorsThrough_gcd
      (χ j₀) ψ (DirichletCharacter.changeLevel_injective hdL heq_L)))
  rw [(DirichletCharacter.isPrimitive_def _).mp (hprim j₀ hj₀)] at hcond_le
  have hgcd_eq := le_antisymm (Nat.le_of_dvd (NeZero.pos (q j₀)) (Nat.gcd_dvd_left _ _)) hcond_le
  obtain ⟨j, hj, hp_qj⟩ :=
    (hp.prime.dvd_finsetProd_iff q).mp (hp_j₀.trans (hgcd_eq ▸ Nat.gcd_dvd_right (q j₀) D))
  exact hp_only j (Finset.mem_of_mem_erase hj) (Finset.ne_of_mem_erase hj) hp_qj

private lemma one_sub_re_dirichletTwist_pointwise_le {ι : Type*}
    (s : Finset ι) {q m : ι → ℕ} [∀ j, NeZero (q j)] [∀ j, NeZero (m j)]
    {Q M : ℕ} [NeZero Q] [NeZero M] (hq : ∀ j ∈ s, q j ∣ Q) (hm : ∀ j ∈ s, m j ∣ M)
    (hQ_pf : ∀ p : ℕ, p.Prime → p ∣ Q → ∃ j ∈ s, p ∣ q j)
    (hM_pf : ∀ p : ℕ, p.Prime → p ∣ M → ∃ j ∈ s, p ∣ m j)
    {χ : (j : ι) → DirichletCharacter ℂ (q j)} (hprim : ∀ j ∈ s, (χ j).IsPrimitive)
    (hprod : (∏ j ∈ s.attach, DirichletCharacter.changeLevel (hq j.1 j.2) (χ j.1)) = 1)
    (ξ : (j : ι) → DirichletCharacter ℂ (m j)) {p : ℕ} (hp : p.Prime) :
    (1 / (s.card : ℝ)) * (1 - (1 * starRingEnd ℂ (dirichletTwist
        (∏ j ∈ s.attach, DirichletCharacter.changeLevel (hm j.1 j.2) (ξ j.1)) 0 p)).re) ≤
      ∑ j ∈ s,
        (1 - (dirichletTwist (χ j) 0 p * starRingEnd ℂ (dirichletTwist (ξ j) 0 p)).re) := by
  classical
  rcases s.eq_empty_or_nonempty with rfl | hne; · simp
  have hcard_ge1 : (1 : ℝ) ≤ s.card := Nat.one_le_cast.mpr hne.card_pos
  let term : ι → ℝ := fun j ↦
    1 - (dirichletTwist (χ j) 0 p * starRingEnd ℂ (dirichletTwist (ξ j) 0 p)).re
  have hterm_nn : ∀ j ∈ s, 0 ≤ term j := fun j _ ↦ by
    have h1 : ‖dirichletTwist (χ j) 0 p * starRingEnd ℂ (dirichletTwist (ξ j) 0 p)‖ ≤ 1 := by
      rw [norm_mul, Complex.norm_conj]
      simpa using mul_le_mul (norm_dirichletTwist_le_one (χ j) 0 p)
        (norm_dirichletTwist_le_one (ξ j) 0 p) (norm_nonneg _) zero_le_one
    dsimp [term]; linarith [(Complex.re_le_norm _).trans h1]
  have hnon {K : ℕ} [NeZero K] (hd : p ∣ K) : ¬ IsUnit (p : ZMod K) := by
    rw [ZMod.isUnit_iff_coprime, hp.coprime_iff_not_dvd]; exact not_not.mpr hd
  let Ξ : DirichletCharacter ℂ M :=
    ∏ j ∈ s.attach, DirichletCharacter.changeLevel (hm j.1 j.2) (ξ j.1)
  by_cases hpM : p ∣ M
  · obtain ⟨j₀, hj₀, hp_mj₀⟩ := hM_pf p hp hpM
    have hlhs :
        (1 / (s.card : ℝ)) * (1 - (1 * starRingEnd ℂ (dirichletTwist Ξ 0 p)).re) ≤ 1 := by
      rw [dirichletTwist_apply_of_ne_zero Ξ 0 hp.ne_zero, MulChar.map_nonunit Ξ (hnon hpM),
        zero_mul, map_zero, mul_zero, Complex.zero_re, sub_zero, mul_one]
      exact div_le_self zero_le_one hcard_ge1
    have hrhs_j₀ : term j₀ = 1 := by
      dsimp [term]; rw [dirichletTwist_apply_of_ne_zero (ξ j₀) 0 hp.ne_zero,
        MulChar.map_nonunit (ξ j₀) (hnon hp_mj₀), zero_mul, map_zero, mul_zero, Complex.zero_re,
        sub_zero]
    exact hlhs.trans (hrhs_j₀.symm.trans_le (Finset.single_le_sum (f := term) hterm_nn hj₀))
  · by_cases hpQ : p ∣ Q
    · obtain ⟨j₁, hj₁, hp_qj₁⟩ := hQ_pf p hp hpQ
      have hex2 : ∃ j₂ ∈ s, j₂ ≠ j₁ ∧ p ∣ q j₂ := by
        by_contra hno; push Not at hno
        exact not_unique_prime_dvd_of_prod_changeLevel_eq_one hq hprim hprod hp hj₁ hp_qj₁ hno
      obtain ⟨j₂, hj₂, hj₂_ne, _⟩ := hex2
      have hcard_ge2 : (2 : ℝ) ≤ s.card := by
        have hc := Finset.card_le_card (s := ({j₁, j₂} : Finset ι)) (t := s) fun x hx ↦ by
          rcases Finset.mem_insert.mp hx with rfl | hx2 <;> [exact hj₁;
            exact Finset.mem_singleton.mp hx2 ▸ hj₂]
        rw [Finset.card_pair hj₂_ne.symm] at hc; exact_mod_cast hc
      have hre_abs : |(1 * starRingEnd ℂ (dirichletTwist Ξ 0 p)).re| ≤ 1 :=
        (Complex.abs_re_le_norm _).trans
          (by rw [one_mul, Complex.norm_conj]; exact norm_dirichletTwist_le_one Ξ 0 p)
      have hlhs2 :
          (1 / (s.card : ℝ)) * (1 - (1 * starRingEnd ℂ (dirichletTwist Ξ 0 p)).re) ≤ 1 :=
        (mul_le_mul (d := 2) (one_div_le_one_div_of_le zero_lt_two hcard_ge2)
          (by linarith [(abs_le.mp hre_abs).1]) (by linarith [(abs_le.mp hre_abs).2])
          (by positivity)).trans_eq (by norm_num)
      have hj₁_eq : term j₁ = 1 := by
        dsimp [term]; rw [dirichletTwist_apply_of_ne_zero (χ j₁) 0 hp.ne_zero,
          MulChar.map_nonunit (χ j₁) (hnon hp_qj₁), zero_mul, zero_mul, Complex.zero_re, sub_zero]
      exact hlhs2.trans (hj₁_eq.symm.trans_le (Finset.single_le_sum (f := term) hterm_nn hj₁))
    · have hcopQ := Nat.isCoprime_iff_coprime.mpr (hp.coprime_iff_not_dvd.mpr hpQ)
      have hcopM := Nat.isCoprime_iff_coprime.mpr (hp.coprime_iff_not_dvd.mpr hpM)
      have huQ := (ZMod.isUnit_iff_coprime p Q).mpr (hp.coprime_iff_not_dvd.mpr hpQ)
      have huM := (ZMod.isUnit_iff_coprime p M).mpr (hp.coprime_iff_not_dvd.mpr hpM)
      have hχ_prod : (∏ j ∈ s, dirichletTwist (χ j) 0 p) = 1 := by
        rw [← Finset.prod_attach s (fun j ↦ dirichletTwist (χ j) 0 p)]
        trans ∏ j ∈ s.attach, (DirichletCharacter.changeLevel (hq j.1 j.2) (χ j.1)) (p : ZMod Q)
        · refine Finset.prod_congr rfl fun j _ ↦ ?_
          rw [dirichletTwist_apply_of_ne_zero (χ j.1) 0 hp.ne_zero, Complex.ofReal_zero, mul_zero,
            Complex.cpow_zero, mul_one]
          simpa using
            (DirichletCharacter.changeLevel_eq_cast_of_dvd' (χ j.1) (hq j.1 j.2) hcopQ).symm
        · rw [← mulChar_finset_prod_apply _ _ huQ, hprod, MulChar.one_apply huQ]
      have hξ_prod : dirichletTwist Ξ 0 p = ∏ j ∈ s, dirichletTwist (ξ j) 0 p := by
        rw [dirichletTwist_apply_of_ne_zero Ξ 0 hp.ne_zero, Complex.ofReal_zero, mul_zero,
          Complex.cpow_zero, mul_one, ← Finset.prod_attach s (fun j ↦ dirichletTwist (ξ j) 0 p),
          mulChar_finset_prod_apply _ _ huM]
        refine Finset.prod_congr rfl fun j _ ↦ ?_
        rw [dirichletTwist_apply_of_ne_zero (ξ j.1) 0 hp.ne_zero, Complex.ofReal_zero, mul_zero,
          Complex.cpow_zero, mul_one]
        simpa using DirichletCharacter.changeLevel_eq_cast_of_dvd' (ξ j.1) (hm j.1 j.2) hcopM
      have hrange_p : primesInRange ((p : ℝ) - 1) (p : ℝ) = {p} := by
        ext r; rw [mem_primesInRange, Finset.mem_singleton]
        refine ⟨fun ⟨_, h1, h2⟩ ↦ ?_, fun hr ↦ by subst hr; exact ⟨hp, by linarith, le_rfl⟩⟩
        have hp1 := hp.one_le
        have hlt : p - 1 < r := by
          exact_mod_cast (by rwa [Nat.cast_sub hp1, Nat.cast_one] : ((p - 1 : ℕ) : ℝ) < r)
        have hle : r ≤ p := by exact_mod_cast h2
        omega
      have hsing := one_div_card_mul_distanceSqOn_prod_le_sum s
        (f := fun j ↦ dirichletTwist (χ j) 0) (h := fun j ↦ dirichletTwist (ξ j) 0)
        (y := (p : ℝ) - 1) (x := (p : ℝ))
        (fun j _ r _ ↦ norm_dirichletTwist_le_one (χ j) 0 r)
        (fun j _ r _ ↦ norm_dirichletTwist_le_one (ξ j) 0 r)
      simp only [distanceSqOn_def, hrange_p, Finset.sum_singleton] at hsing
      rw [hχ_prod, ← hξ_prod] at hsing
      have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp.pos
      have hmul := mul_le_mul_of_nonneg_right hsing hp_pos.le
      rw [Finset.sum_mul, mul_assoc, div_mul_cancel₀ _ hp_pos.ne'] at hmul
      simpa only [div_mul_cancel₀ _ hp_pos.ne'] using hmul

/-- Exact pretentious distance sum-of-squares inequality for a tuple of primitive Dirichlet
characters $\chi_j \pmod{q_j}$ whose common lift to $Q$ has trivial product, paired against
arbitrary characters $\xi_j \pmod{m_j}$ lifted to $M$ (with zero level-change error term). -/
theorem one_div_card_mul_distanceSq_dirichletTwist_prod_le_sum {ι : Type*}
    (s : Finset ι) {q m : ι → ℕ} [∀ j, NeZero (q j)] [∀ j, NeZero (m j)]
    {Q M : ℕ} [NeZero Q] [NeZero M] (hq : ∀ j ∈ s, q j ∣ Q) (hm : ∀ j ∈ s, m j ∣ M)
    (hQ_pf : ∀ p : ℕ, p.Prime → p ∣ Q → ∃ j ∈ s, p ∣ q j)
    (hM_pf : ∀ p : ℕ, p.Prime → p ∣ M → ∃ j ∈ s, p ∣ m j)
    {χ : (j : ι) → DirichletCharacter ℂ (q j)} (hprim : ∀ j ∈ s, (χ j).IsPrimitive)
    (hprod : (∏ j ∈ s.attach, DirichletCharacter.changeLevel (hq j.1 j.2) (χ j.1)) = 1)
    (ξ : (j : ι) → DirichletCharacter ℂ (m j)) (x : ℝ) :
    (1 / (s.card : ℝ)) * distanceSq (fun _ ↦ 1) (dirichletTwist
        (∏ j ∈ s.attach, DirichletCharacter.changeLevel (hm j.1 j.2) (ξ j.1)) 0) x ≤
      ∑ j ∈ s, distanceSq (dirichletTwist (χ j) 0) (dirichletTwist (ξ j) 0) x := by
  simp only [distanceSq_def, distanceSqOn_def]; rw [Finset.mul_sum, Finset.sum_comm]
  refine Finset.sum_le_sum fun p hp ↦ ?_
  have h1 := one_sub_re_dirichletTwist_pointwise_le s hq hm hQ_pf hM_pf hprim hprod ξ
    (mem_primesInRange.mp hp).1
  have hdiv := div_le_div_of_nonneg_right h1 (Nat.cast_nonneg p)
  rwa [mul_div_assoc, Finset.sum_div] at hdiv

/-! ### Section 4: Siegel–Walfisz pretentious distance lower bound -/

private lemma distanceSqOn_dirichletTwist_eq_sum_units {M : ℕ} [NeZero M] {y x : ℝ}
    (hMy : (M : ℝ) ≤ y) (ξ : DirichletCharacter ℂ M) :
    distanceSqOn (fun _ ↦ 1) (dirichletTwist ξ 0) y x =
      ∑ u : (ZMod M)ˣ, (1 - (ξ (u : ZMod M)).re) *
        ∑ p ∈ (Nat.primesMod M ((u : ZMod M).val : ℤ) x).filter (fun p : ℕ ↦ y < (p : ℝ)),
          (1 / (p : ℝ)) := by
  have hp_unit : ∀ p ∈ primesInRange y x, IsUnit (p : ZMod M) := fun p hp ↦ by
    rcases mem_primesInRange.mp hp with ⟨hprime, hpy, _⟩
    exact (ZMod.isUnit_iff_coprime p M).mpr (hprime.coprime_iff_not_dvd.mpr fun hdvd ↦
      (Nat.le_of_dvd (NeZero.pos M) hdvd).not_gt (by exact_mod_cast hMy.trans_lt hpy))
  rw [distanceSqOn_def, ← Finset.sum_fiberwise_of_maps_to
    (g := fun p : ℕ ↦ if h : IsUnit (p : ZMod M) then h.unit else 1) (fun _ _ ↦ Finset.mem_univ _)]
  refine Finset.sum_congr rfl fun u _ ↦ ?_; rw [Finset.mul_sum]
  have hset : (primesInRange y x).filter
      (fun p : ℕ ↦ (if h : IsUnit (p : ZMod M) then h.unit else 1) = u) =
      (Nat.primesMod M ((u : ZMod M).val : ℤ) x).filter (fun p : ℕ ↦ y < (p : ℝ)) := by
    ext p; rw [Finset.mem_filter, Finset.mem_filter, mem_primesInRange, Nat.mem_primesMod_iff]
    refine ⟨fun ⟨⟨hp, hpy, hpx⟩, hu_eq⟩ ↦ ?_, fun ⟨⟨hp, hpx, hmod⟩, hpy⟩ ↦ ?_⟩
    · simp only [hp_unit p (mem_primesInRange.mpr ⟨hp, hpy, hpx⟩), ↓reduceDIte] at hu_eq
      have hcast : (p : ZMod M) = (u : ZMod M) := by
        simpa [IsUnit.unit_spec] using congrArg (Units.val : (ZMod M)ˣ → ZMod M) hu_eq
      exact ⟨⟨hp, hpx, (ZMod.intCast_eq_intCast_iff (p : ℤ) ((u : ZMod M).val : ℤ) M).mp
        (by simpa [ZMod.natCast_zmod_val] using hcast)⟩, hpy⟩
    · refine ⟨⟨hp, hpy, hpx⟩, ?_⟩
      simp only [hp_unit p (mem_primesInRange.mpr ⟨hp, hpy, hpx⟩), ↓reduceDIte]; apply Units.ext
      simpa [IsUnit.unit_spec, ZMod.natCast_zmod_val] using
        (ZMod.intCast_eq_intCast_iff (p : ℤ) ((u : ZMod M).val : ℤ) M).mpr hmod
  rw [hset]; refine Finset.sum_congr rfl fun p hp ↦ ?_
  rcases Nat.mem_primesMod_iff.mp (Finset.mem_filter.mp hp).1 with ⟨hprime, _, hmod⟩
  have hcast : (p : ZMod M) = (u : ZMod M) := by
    simpa [ZMod.natCast_zmod_val] using
      (ZMod.intCast_eq_intCast_iff (p : ℤ) ((u : ZMod M).val : ℤ) M).mpr hmod
  rw [one_mul, dirichletTwist_apply_of_ne_zero ξ 0 hprime.ne_zero, Complex.ofReal_zero,
    mul_zero, Complex.cpow_zero, mul_one, hcast, Complex.conj_re, mul_one_div]

/-- Unconditional Siegel–Walfisz pretentious distance lower bound: for every $A > 0$ and
$\varepsilon > 0$, there exists $X_0 \ge 3$ such that for every $x \ge X_0$, every modulus
$1 \le M \le (\log x)^A$, and every nonprincipal Dirichlet character $\xi$ modulo $M$,
$(1 - \varepsilon)\log\log x \le \mathbb{D}^2(1, \xi; x)$. -/
theorem exists_mul_log_log_le_distanceSq_dirichletTwist {A ε : ℝ} (hA : 0 < A) (hε : 0 < ε) :
    ∃ X₀ : ℝ, 3 ≤ X₀ ∧ ∀ {x : ℝ}, X₀ ≤ x → ∀ {M : ℕ} [NeZero M], (M : ℝ) ≤ (Real.log x) ^ A →
      ∀ (ξ : DirichletCharacter ℂ M), ξ ≠ 1 →
        (1 - ε) * Real.log (Real.log x) ≤ distanceSq (fun _ ↦ 1) (dirichletTwist ξ 0) x := by
  let δ : ℝ := min (ε / 2) (1 / 2); have hδ_pos : 0 < δ := lt_min (half_pos hε) (by norm_num)
  obtain ⟨C, hC_pos, hSW⟩ :=
    Nat.exists_abs_sum_inv_primesMod_filter_gt_sub_le (A / δ) 1 (div_pos hA hδ_pos)
  let k : ℕ := ⌈A / δ⌉₊
  let L₁ : ℝ :=
    max 3 (max ((2 * C / ε + 3) ^ (1 / δ)) ((((k + 1).factorial : ℝ) + 1) ^ (1 / δ)))
  let X₀ : ℝ := max (Real.exp (Real.exp 1)) (Real.exp L₁)
  refine ⟨X₀, ((by linarith [Real.add_one_le_exp (2 : ℝ)] : (3 : ℝ) ≤ Real.exp 2).trans
    (Real.exp_le_exp.mpr (by linarith [Real.add_one_le_exp (1 : ℝ)]))).trans (le_max_left _ _),
    fun {x} hx {M} _ hM_le ξ hξ_ne ↦ ?_⟩
  have hx_pos : 0 < x := (Real.exp_pos _).trans_le ((le_max_left _ _).trans hx)
  have hlogx_ge_e := (Real.log_exp (Real.exp 1)).symm.trans_le
    (Real.log_le_log (Real.exp_pos _) ((le_max_left _ _).trans hx))
  have hlogx_ge_L1 := (Real.log_exp L₁).symm.trans_le
    (Real.log_le_log (Real.exp_pos _) ((le_max_right _ _).trans hx))
  have hlogx_gt1 : 1 < Real.log x :=
    lt_of_lt_of_le (by linarith [Real.add_one_le_exp (1 : ℝ)]) hlogx_ge_e
  have hlogx_pos : 0 < Real.log x := zero_lt_one.trans hlogx_gt1
  have hllx_ge1 := (Real.log_exp 1).symm.trans_le (Real.log_le_log (Real.exp_pos 1) hlogx_ge_e)
  set u₀ : ℝ := (Real.log x) ^ δ; have hu₀_pos : 0 < u₀ := Real.rpow_pos_of_pos hlogx_pos δ
  have hu₀_ge_err : 2 * C / ε + 3 ≤ u₀ :=
    (show 2 * C / ε + 3 = ((2 * C / ε + 3) ^ (1 / δ)) ^ δ by
      rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hδ_pos.ne', Real.rpow_one]).trans_le
      (Real.rpow_le_rpow (by positivity)
        (((le_max_left _ _).trans (le_max_right _ _)).trans hlogx_ge_L1) hδ_pos.le)
  have hu₀_ge_fac : ((k + 1).factorial : ℝ) + 1 ≤ u₀ :=
    (show ((k + 1).factorial : ℝ) + 1 = ((((k + 1).factorial : ℝ) + 1) ^ (1 / δ)) ^ δ by
      rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hδ_pos.ne', Real.rpow_one]).trans_le
      (Real.rpow_le_rpow (by positivity)
        (((le_max_right _ _).trans (le_max_right _ _)).trans hlogx_ge_L1) hδ_pos.le)
  set y : ℝ := Real.exp u₀
  have hy3 : 3 ≤ y := by
    linarith [Real.add_one_le_exp u₀, show (0 : ℝ) < 2 * C / ε by positivity]
  have hyx : y ≤ x := (Real.exp_le_exp.mpr <| by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hlogx_gt1.le
      ((min_le_right _ _).trans (by norm_num : (1 / 2 : ℝ) ≤ 1))).trans_eq (Real.exp_log hx_pos)
  have hM_le_y_rpow : (M : ℝ) ≤ (Real.log y) ^ (A / δ) := by
    rw [Real.log_exp]
    exact hM_le.trans_eq (by rw [← Real.rpow_mul hlogx_pos.le, mul_div_cancel₀ _ hδ_pos.ne'])
  have hM_le_y : (M : ℝ) ≤ y := by
    have hpow_le : (Real.log x) ^ A ≤ u₀ ^ k :=
      (show (Real.log x) ^ A = u₀ ^ (A / δ) by
        rw [← Real.rpow_mul hlogx_pos.le, mul_div_cancel₀ _ hδ_pos.ne']).trans_le
        ((Real.rpow_le_rpow_of_exponent_le (by linarith) (Nat.le_ceil _)).trans_eq
          (Real.rpow_natCast u₀ k))
    have hfac2 : (0 : ℝ) < (k + 1).factorial := Nat.cast_pos.mpr (k + 1).factorial_pos
    have hmul2 := (div_le_iff₀ hfac2).mp (Real.pow_div_factorial_le_exp u₀ hu₀_pos.le (k + 1))
    have hu_pow : ((k + 1).factorial : ℝ) * u₀ ^ k ≤ u₀ ^ (k + 1) := by
      rw [pow_succ']; exact mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg hu₀_pos.le k)
    exact hM_le.trans (hpow_le.trans (le_of_mul_le_mul_left (by linarith) hfac2))
  refine le_trans ?_ (distanceSqOn_mono (y₁ := y) (y₂ := 0) (by positivity) le_rfl
    (fun _ _ ↦ by simp) (fun p _ ↦ norm_dirichletTwist_le_one ξ 0 p))
  rw [distanceSqOn_dirichletTwist_eq_sum_units hM_le_y ξ]
  have htot_pos : (0 : ℝ) < M.totient := Nat.cast_pos.mpr (Nat.totient_pos.mpr (NeZero.pos M))
  have hll_diff : Real.log (Real.log x) - Real.log (Real.log y) =
      (1 - δ) * Real.log (Real.log x) := by rw [Real.log_exp, Real.log_rpow hlogx_pos]; ring
  have hunit_lb : ∀ u : (ZMod M)ˣ,
      ((1 - δ) * Real.log (Real.log x) - C / u₀) / (M.totient : ℝ) ≤
      ∑ p ∈ (Nat.primesMod M ((u : ZMod M).val : ℤ) x).filter (fun p : ℕ ↦ y < (p : ℝ)),
        (1 / (p : ℝ)) := fun u ↦ by
    have hcop_u := Nat.isCoprime_iff_coprime.mpr ((ZMod.isUnit_iff_coprime (u : ZMod M).val M).mp
      (by rw [ZMod.natCast_zmod_val]; exact u.isUnit))
    have hbd := (abs_le.mp
      (hSW M (NeZero.pos M) ((u : ZMod M).val : ℤ) hcop_u y x hy3 hyx hM_le_y_rpow)).1
    rw [hll_diff, Real.log_exp, Real.rpow_one] at hbd
    linarith [show ((1 - δ) * Real.log (Real.log x)) / (M.totient : ℝ) -
        C / ((M.totient : ℝ) * u₀) =
      ((1 - δ) * Real.log (Real.log x) - C / u₀) / (M.totient : ℝ) by
      field_simp [htot_pos.ne', hu₀_pos.ne']]
  have hw_sum : ∑ u : (ZMod M)ˣ, (1 - (ξ (u : ZMod M)).re) = (M.totient : ℝ) := by
    have hsum_zero : ∑ u : (ZMod M)ˣ, ξ (u : ZMod M) = 0 := by
      classical
      rw [← Finset.sum_image (g := (Units.val : (ZMod M)ˣ → ZMod M)) fun _ _ _ _ h ↦ Units.ext h,
        Finset.sum_subset (Finset.subset_univ _) fun a _ hnot ↦ MulChar.map_nonunit ξ fun hu ↦
          hnot (Finset.mem_image.mpr ⟨hu.unit, Finset.mem_univ _, hu.unit_spec⟩)]
      exact MulChar.sum_eq_zero_of_ne_one hξ_ne
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, ZMod.card_units_eq_totient,
      nsmul_eq_mul, mul_one, ← Complex.re_sum, hsum_zero, Complex.zero_re, sub_zero]
  calc (1 - ε) * Real.log (Real.log x)
      ≤ (1 - δ) * Real.log (Real.log x) - C / u₀ := by
        have hCu : C / u₀ ≤ ε / 2 := (div_le_iff₀ hu₀_pos).mpr
          (by linarith [(div_le_iff₀ hε).mp (by linarith : 2 * C / ε ≤ u₀)])
        nlinarith [min_le_left (ε / 2) (1 / 2), hllx_ge1]
    _ = ∑ u : (ZMod M)ˣ, (1 - (ξ (u : ZMod M)).re) *
          (((1 - δ) * Real.log (Real.log x) - C / u₀) / (M.totient : ℝ)) := by
        rw [← Finset.sum_mul, hw_sum, mul_div_cancel₀ _ htot_pos.ne']
    _ ≤ _ := Finset.sum_le_sum fun u _ ↦ mul_le_mul_of_nonneg_left (hunit_lb u)
        (by linarith [(Complex.re_le_norm (ξ (u : ZMod M))).trans (ξ.norm_le_one (u : ZMod M))])

/-- Natural-modulus specialization of `Pretentious.exists_mul_log_log_le_distanceSq_dirichletTwist`
at integer scale $q \ge Q_0$. -/
theorem exists_nat_mul_log_log_le_distanceSq_dirichletTwist {A ε : ℝ} (hA : 0 < A) (hε : 0 < ε) :
    ∃ Q₀ : ℕ, 3 ≤ Q₀ ∧ ∀ {q : ℕ}, Q₀ ≤ q → ∀ {M : ℕ} [NeZero M], (M : ℝ) ≤ (Real.log q) ^ A →
      ∀ (ξ : DirichletCharacter ℂ M), ξ ≠ 1 →
        (1 - ε) * Real.log (Real.log q) ≤
          distanceSq (fun _ ↦ 1) (dirichletTwist ξ 0) (q : ℝ) := by
  obtain ⟨X₀, _, hmain⟩ := exists_mul_log_log_le_distanceSq_dirichletTwist hA hε
  exact ⟨max 3 ⌈X₀⌉₊, le_max_left 3 _, fun {q} hq {M} _ hM ξ hξ ↦
    hmain ((Nat.le_ceil X₀).trans (Nat.cast_le.mpr ((le_max_right 3 _).trans hq))) hM ξ hξ⟩

end Pretentious
