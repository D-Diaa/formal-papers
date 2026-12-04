module

public import PaperLib.NumberTheory.LehmerSequence.RankOfAppearance
public import PaperLib.NumberTheory.LehmerSequence.Scaling
public import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt

import PaperLib.NumberTheory.LehmerSequence.CyclotomicValuation

/-!
# Rank-Fiber von Mangoldt Sums and Least-Common-Multiple Identities

This module introduces the rank-fiber von Mangoldt sum
$\Sigma_{\Lambda}(c_1, c_2; r) = \sum_{m \mid |\widetilde{u}_r|,\, \varrho(m) = r} \Lambda(m)$
associated to an integer Lehmer sequence $(\widetilde{u}_k)_{k \ge 0}$ with rank of appearance
$\varrho$, establishes its initial evaluations at $r = 0, 1, 2$, nonnegativity, and positive
Fibonacci witness at $r = 3$, and proves for every Lehmer pair $(\zeta, \eta, c_1, c_2)$:

1. **Bounded rank-fiber summation**: for $r \ge 1$ and $B \ge |\widetilde{u}_r|$,
   $\Sigma_{\Lambda}(c_1, c_2; r) = \sum_{1 \le m \le B,\, \gcd(m, |c_2|) = 1,\, \varrho(m) = r}
   \Lambda(m) = \sum_{1 \le m \le B,\, \varrho(m) = r} \Lambda(m)$.
2. **Weighted cumulative rank-fiber identity**: for $n \ge 0$, $g : \mathbb{N} \to \mathbb{R}$, and
   $B \ge \max_{1 \le r \le n} |\widetilde{u}_r|$,
   $\sum_{r = 1}^n g(r)\, \Sigma_{\Lambda}(c_1, c_2; r) =
   \sum_{1 \le m \le B,\, 1 \le \varrho(m) \le n} g(\varrho(m))\, \Lambda(m)$.
3. **Logarithmic least-common-multiple identity**: for $A \subseteq \{1, \dots, n\}$ and
   $B \ge \max_{1 \le r \le n} |\widetilde{u}_r|$,
   $\log \mathrm{lcm}(\widetilde{u}_a : a \in A) =
   \sum_{1 \le m \le B,\, 1 \le \varrho(m) \le n} \Lambda(m)\,
   \mathbf{1}_{\exists a \in A,\, \varrho(m) \mid a}$.
4. **Prime-power rank-fiber decomposition**: for $r \ge 13$, grouping prime-power divisors
   $p^k \mid |\widetilde{u}_r|$ of rank $r$ by their base prime $p$ yields
   $\bigl|\Sigma_{\Lambda}(c_1, c_2; r) -
   \sum_{p \mid |\widetilde{u}_r|,\, p \text{ prime},\, \varrho(p) = r}
   \kappa(p) \log p\bigr| \le \log r$.

## Main declarations

* `lehmerRankVonMangoldtSum`: rank-fiber von Mangoldt sum $\Sigma_{\Lambda}(c_1, c_2; r)$.
* `lehmerRankVonMangoldtSum_zero`, `lehmerRankVonMangoldtSum_one`,
  `lehmerRankVonMangoldtSum_two`, `lehmerRankVonMangoldtSum_nonneg`,
  `lehmerRankVonMangoldtSum_fib_three`, `lehmerRankVonMangoldtSum_fib_three_pos`: boundary
  evaluations, nonnegativity, and positive Fibonacci witness $\Sigma_{\Lambda}(1, -1; 3) = \log 2$.
* `IsLehmerPair.lehmerRankVonMangoldtSum_eq_sum_Icc`,
  `IsLehmerPair.lehmerRankVonMangoldtSum_eq_sum_Icc_of_rank_eq`: bounded interval reformulations of
  $\Sigma_{\Lambda}(c_1, c_2; r)$ for $r \ge 1$ and $B \ge |\widetilde{u}_r|$.
* `IsLehmerPair.sum_Icc_mul_lehmerRankVonMangoldtSum`: weighted cumulative fiberwise summation
  identity over $1 \le r \le n$.
* `IsLehmerPair.log_intFinsetLcm_lehmerSeqInt_eq_sum_Icc`: exact indicator-weighted von Mangoldt
  expansion of $\log \mathrm{lcm}(\widetilde{u}_a : a \in A)$ for $A \subseteq \{1, \dots, n\}$.
* `IsLehmerPair.abs_lehmerRankVonMangoldtSum_sub_sum_primeFactors_le`: prime-power rank-fiber
  remainder bound
  $\bigl|\Sigma_{\Lambda}(c_1, c_2; r) -
  \sum_{p \mid |\widetilde{u}_r|,\, p \text{ prime},\, \varrho(p) = r}
  \kappa(p) \log p\bigr| \le \log r$ for $r \ge 13$.
-/

@[expose] public section

section LehmerRankVonMangoldtSum

/-- The rank-fiber von Mangoldt sum
$\Sigma_{\Lambda}(c_1, c_2; r) = \sum_{m \mid |\widetilde{u}_r|,\, \varrho(m) = r} \Lambda(m)$
associated to integer Lehmer parameters $(c_1, c_2)$ and index $r \in \mathbb{N}$ (evaluating to
$0$ whenever $\widetilde{u}_r = 0$). -/
noncomputable def lehmerRankVonMangoldtSum (c₁ c₂ : ℤ) (r : ℕ) : ℝ :=
  ∑ m ∈ (lehmerSeqInt c₁ c₂ r).natAbs.divisors.filter (fun m ↦ lehmerRank c₁ c₂ m = r),
    ArithmeticFunction.vonMangoldt m

/-- Definitional unfolding of `lehmerRankVonMangoldtSum`. -/
lemma lehmerRankVonMangoldtSum_def (c₁ c₂ : ℤ) (r : ℕ) :
    lehmerRankVonMangoldtSum c₁ c₂ r =
      ∑ m ∈ (lehmerSeqInt c₁ c₂ r).natAbs.divisors.filter (fun m ↦ lehmerRank c₁ c₂ m = r),
        ArithmeticFunction.vonMangoldt m :=
  rfl

/-- Whenever $\widetilde{u}_r = 0$, the divisor set of $|\widetilde{u}_r|$ is empty and
$\Sigma_{\Lambda}(c_1, c_2; r) = 0$. -/
theorem lehmerRankVonMangoldtSum_eq_zero_of_lehmerSeqInt_eq_zero {c₁ c₂ : ℤ} {r : ℕ}
    (hr : lehmerSeqInt c₁ c₂ r = 0) :
    lehmerRankVonMangoldtSum c₁ c₂ r = 0 := by
  simp [lehmerRankVonMangoldtSum_def, hr]

/-- At $r = 0$, $\widetilde{u}_0 = 0$ has empty divisor set, so
$\Sigma_{\Lambda}(c_1, c_2; 0) = 0$. -/
@[simp, grind =]
theorem lehmerRankVonMangoldtSum_zero (c₁ c₂ : ℤ) :
    lehmerRankVonMangoldtSum c₁ c₂ 0 = 0 := by
  simp [lehmerRankVonMangoldtSum_def]

/-- At $r = 1$, $\widetilde{u}_1 = 1$ has sole divisor $1$ with $\Lambda(1) = 0$, so
$\Sigma_{\Lambda}(c_1, c_2; 1) = 0$. -/
@[simp, grind =]
theorem lehmerRankVonMangoldtSum_one (c₁ c₂ : ℤ) :
    lehmerRankVonMangoldtSum c₁ c₂ 1 = 0 := by
  simp [lehmerRankVonMangoldtSum_def, Finset.sum_filter]

/-- At $r = 2$, $\widetilde{u}_2 = 1$ has sole divisor $1$ with $\Lambda(1) = 0$, so
$\Sigma_{\Lambda}(c_1, c_2; 2) = 0$. -/
@[simp, grind =]
theorem lehmerRankVonMangoldtSum_two (c₁ c₂ : ℤ) :
    lehmerRankVonMangoldtSum c₁ c₂ 2 = 0 := by
  simp [lehmerRankVonMangoldtSum_def, Finset.sum_filter]

/-- Nonnegativity $\Sigma_{\Lambda}(c_1, c_2; r) \ge 0$ for all $c_1, c_2 \in \mathbb{Z}$ and
$r \in \mathbb{N}$. -/
theorem lehmerRankVonMangoldtSum_nonneg (c₁ c₂ : ℤ) (r : ℕ) :
    0 ≤ lehmerRankVonMangoldtSum c₁ c₂ r :=
  Finset.sum_nonneg fun _ _ ↦ ArithmeticFunction.vonMangoldt_nonneg

/-- Concrete evaluation on the Fibonacci Lehmer parameters $(c_1, c_2) = (1, -1)$ at $r = 3$:
$\widetilde{u}_3 = 2$ has unique prime-power divisor $2$ of rank $3$, so
$\Sigma_{\Lambda}(1, -1; 3) = \log 2$. -/
theorem lehmerRankVonMangoldtSum_fib_three :
    lehmerRankVonMangoldtSum 1 (-1) 3 = Real.log 2 := by
  have hr2 : lehmerRank 1 (-1) 2 = 3 :=
    le_antisymm
      (lehmerRank_le_of_dvd (by decide) (by decide) (by decide)
        (by rw [lehmerSeqInt_three]; decide))
      (three_le_lehmerRank_of_prime 1 Nat.prime_two (by decide))
  have hdiv : (lehmerSeqInt 1 (-1) 3).natAbs.divisors = {1, 2} := by
    rw [lehmerSeqInt_three]
    decide
  rw [lehmerRankVonMangoldtSum_def, Finset.sum_filter, hdiv, Finset.sum_pair (by decide)]
  simp [hr2, ArithmeticFunction.vonMangoldt_apply_prime Nat.prime_two]

/-- Strict positivity witness $\Sigma_{\Lambda}(1, -1; 3) > 0$ on the Fibonacci Lehmer parameters
$(c_1, c_2) = (1, -1)$ at $r = 3$, contrasting with $\Sigma_{\Lambda}(1, -1; 1) = 0$. -/
theorem lehmerRankVonMangoldtSum_fib_three_pos :
    0 < lehmerRankVonMangoldtSum 1 (-1) 3 := by
  rw [lehmerRankVonMangoldtSum_fib_three]
  exact Real.log_pos one_lt_two

end LehmerRankVonMangoldtSum

section LehmerRankFiberIdentities

private lemma isPrimePow_dvd_lcm_iff {m x y : ℕ} (hm : IsPrimePow m)
    (hx : x ≠ 0) (hy : y ≠ 0) :
    m ∣ Nat.lcm x y ↔ m ∣ x ∨ m ∣ y := by
  obtain ⟨p, k, hp, _, rfl⟩ := (isPrimePow_nat_iff m).mp hm
  have hlcm : Nat.lcm x y ≠ 0 := Nat.lcm_ne_zero hx hy
  rw [hp.pow_dvd_iff_le_factorization hlcm, Nat.factorization_lcm hx hy,
    Finsupp.sup_apply, le_sup_iff, ← hp.pow_dvd_iff_le_factorization hx,
    ← hp.pow_dvd_iff_le_factorization hy]

private lemma isPrimePow_dvd_intFinsetLcm_iff {ι : Type*} {A : Finset ι} {f : ι → ℤ}
    {m : ℕ} (hm : IsPrimePow m) (hf : ∀ a ∈ A, f a ≠ 0) :
    m ∣ intFinsetLcm A f ↔ ∃ a ∈ A, m ∣ (f a).natAbs := by
  classical
  induction A using Finset.induction_on with
  | empty =>
    rw [intFinsetLcm_empty]
    exact ⟨fun hdvd ↦ absurd (Nat.le_of_dvd zero_lt_one hdvd) (not_le.mpr hm.one_lt),
      fun ⟨_, ha, _⟩ ↦ absurd ha (Finset.notMem_empty _)⟩
  | insert b s _ ih =>
    have hfb : (f b).natAbs ≠ 0 := Int.natAbs_ne_zero.mpr (hf b (Finset.mem_insert_self b s))
    have hfs : ∀ a ∈ s, f a ≠ 0 := fun a ha ↦ hf a (Finset.mem_insert_of_mem ha)
    have hls : intFinsetLcm s f ≠ 0 := Nat.one_le_iff_ne_zero.mp (intFinsetLcm_pos hfs)
    rw [intFinsetLcm_insert, isPrimePow_dvd_lcm_iff hm hfb hls, ih hfs, Finset.exists_mem_insert]

namespace IsLehmerPair

variable {ζ η : ℂ} {c₁ c₂ : ℤ}

variable (ζ η) in
private lemma filter_divisors_lehmerRank_eq_filter_Icc [IsLehmerPair ζ η c₁ c₂]
    {r B : ℕ} (hr : 1 ≤ r) (hB : (lehmerSeqInt c₁ c₂ r).natAbs ≤ B) :
    (lehmerSeqInt c₁ c₂ r).natAbs.divisors.filter (fun m ↦ lehmerRank c₁ c₂ m = r) =
      (Finset.Icc 1 B).filter (fun m ↦ lehmerRank c₁ c₂ m = r) := by
  have hu_ne : lehmerSeqInt c₁ c₂ r ≠ 0 := lehmerSeqInt_ne_zero ζ η hr
  ext m
  simp only [Finset.mem_filter, Nat.mem_divisors, Finset.mem_Icc]
  refine ⟨fun ⟨⟨hdvd, _⟩, hrm⟩ ↦ ?_, fun ⟨⟨hm1, _⟩, hrm⟩ ↦ ?_⟩
  · obtain ⟨hm1, _⟩ := pos_and_coprime_of_lehmerRank_pos (hrm ▸ hr)
    exact ⟨⟨hm1, (Nat.le_of_dvd (Int.natAbs_pos.mpr hu_ne) hdvd).trans hB⟩, hrm⟩
  · obtain ⟨_, hcop⟩ := pos_and_coprime_of_lehmerRank_pos (hrm ▸ hr)
    have hdvd_int : (m : ℤ) ∣ lehmerSeqInt c₁ c₂ r := hrm ▸ dvd_lehmerSeqInt_lehmerRank c₁ hm1 hcop
    exact ⟨⟨Int.natCast_dvd_natCast.mp (Int.dvd_natAbs.mpr hdvd_int),
      Int.natAbs_ne_zero.mpr hu_ne⟩, hrm⟩

variable (ζ η) in
/-- Bounded interval representation of the rank-fiber von Mangoldt sum for a Lehmer pair
$(\zeta, \eta, c_1, c_2)$: for every $r \ge 1$ and $B \ge |\widetilde{u}_r|$,
$\Sigma_{\Lambda}(c_1, c_2; r) = \sum_{1 \le m \le B,\, \varrho(m) = r} \Lambda(m)$. -/
theorem lehmerRankVonMangoldtSum_eq_sum_Icc_of_rank_eq [IsLehmerPair ζ η c₁ c₂]
    {r B : ℕ} (hr : 1 ≤ r) (hB : (lehmerSeqInt c₁ c₂ r).natAbs ≤ B) :
    lehmerRankVonMangoldtSum c₁ c₂ r =
      ∑ m ∈ (Finset.Icc 1 B).filter (fun m ↦ lehmerRank c₁ c₂ m = r),
        ArithmeticFunction.vonMangoldt m := by
  rw [lehmerRankVonMangoldtSum_def, filter_divisors_lehmerRank_eq_filter_Icc ζ η hr hB]

variable (ζ η) in
/-- Coprime bounded interval representation of the rank-fiber von Mangoldt sum for a Lehmer pair
$(\zeta, \eta, c_1, c_2)$: for every $r \ge 1$ and $B \ge |\widetilde{u}_r|$,
$\Sigma_{\Lambda}(c_1, c_2; r) =
\sum_{1 \le m \le B,\, \gcd(m, |c_2|) = 1,\, \varrho(m) = r} \Lambda(m)$. -/
theorem lehmerRankVonMangoldtSum_eq_sum_Icc [IsLehmerPair ζ η c₁ c₂]
    {r B : ℕ} (hr : 1 ≤ r) (hB : (lehmerSeqInt c₁ c₂ r).natAbs ≤ B) :
    lehmerRankVonMangoldtSum c₁ c₂ r =
      ∑ m ∈ (Finset.Icc 1 B).filter
        (fun m ↦ Nat.Coprime m c₂.natAbs ∧ lehmerRank c₁ c₂ m = r),
        ArithmeticFunction.vonMangoldt m := by
  rw [lehmerRankVonMangoldtSum_eq_sum_Icc_of_rank_eq ζ η hr hB]
  refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext m
  simp only [Finset.mem_filter]
  exact ⟨fun ⟨hmB, hrm⟩ ↦ ⟨hmB, (pos_and_coprime_of_lehmerRank_pos (hrm ▸ hr)).2, hrm⟩,
    fun ⟨hmB, _, hrm⟩ ↦ ⟨hmB, hrm⟩⟩

variable (ζ η) in
/-- Weighted cumulative rank-fiber identity for a Lehmer pair $(\zeta, \eta, c_1, c_2)$: for every
$n \in \mathbb{N}$, weight $g : \mathbb{N} \to \mathbb{R}$, and bound $B \in \mathbb{N}$ satisfying
$|\widetilde{u}_r| \le B$ for all $1 \le r \le n$,
$\sum_{r = 1}^n g(r)\, \Sigma_{\Lambda}(c_1, c_2; r) =
\sum_{1 \le m \le B,\, 1 \le \varrho(m) \le n} g(\varrho(m))\, \Lambda(m)$. -/
theorem sum_Icc_mul_lehmerRankVonMangoldtSum [IsLehmerPair ζ η c₁ c₂]
    (n : ℕ) (g : ℕ → ℝ) {B : ℕ}
    (hB : ∀ r ∈ Finset.Icc 1 n, (lehmerSeqInt c₁ c₂ r).natAbs ≤ B) :
    ∑ r ∈ Finset.Icc 1 n, g r * lehmerRankVonMangoldtSum c₁ c₂ r =
      ∑ m ∈ (Finset.Icc 1 B).filter
        (fun m ↦ 1 ≤ lehmerRank c₁ c₂ m ∧ lehmerRank c₁ c₂ m ≤ n),
        g (lehmerRank c₁ c₂ m) * ArithmeticFunction.vonMangoldt m := by
  rw [← Finset.sum_fiberwise_of_maps_to (g := lehmerRank c₁ c₂) (t := Finset.Icc 1 n)
    (fun m hm ↦ Finset.mem_Icc.mpr (Finset.mem_filter.mp hm).2)]
  refine Finset.sum_congr rfl fun r hr ↦ ?_
  obtain ⟨hr1, hrn⟩ := Finset.mem_Icc.mp hr
  rw [lehmerRankVonMangoldtSum_eq_sum_Icc_of_rank_eq ζ η hr1 (hB r hr), Finset.mul_sum]
  refine Finset.sum_bij (fun m _ ↦ m) (fun m hm ↦ ?_) (fun _ _ _ _ h ↦ h)
    (fun m hm ↦ ⟨m, ?_, rfl⟩) (fun m hm ↦ ?_)
  · obtain ⟨hmB, hrm⟩ := Finset.mem_filter.mp hm
    exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hmB, hrm.symm ▸ hr1, hrm.symm ▸ hrn⟩, hrm⟩
  · obtain ⟨hmS, hrm⟩ := Finset.mem_filter.mp hm
    exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hmS).1, hrm⟩
  · rw [(Finset.mem_filter.mp hm).2]

variable (ζ η) in
/-- Logarithmic least-common-multiple identity for a Lehmer pair $(\zeta, \eta, c_1, c_2)$: for
every $n \in \mathbb{N}$, finite subset $A \subseteq \{1, \dots, n\}$, and bound
$B \in \mathbb{N}$ satisfying $|\widetilde{u}_r| \le B$ for all $1 \le r \le n$,
$\log \mathrm{lcm}(\widetilde{u}_a : a \in A) =
\sum_{1 \le m \le B,\, 1 \le \varrho(m) \le n} \Lambda(m)\,
\mathbf{1}_{\exists a \in A,\, \varrho(m) \mid a}$. -/
theorem log_intFinsetLcm_lehmerSeqInt_eq_sum_Icc [IsLehmerPair ζ η c₁ c₂]
    {n : ℕ} {A : Finset ℕ} (hA : A ⊆ Finset.Icc 1 n) {B : ℕ}
    (hB : ∀ r ∈ Finset.Icc 1 n, (lehmerSeqInt c₁ c₂ r).natAbs ≤ B) :
    Real.log (intFinsetLcm A (lehmerSeqInt c₁ c₂) : ℝ) =
      ∑ m ∈ (Finset.Icc 1 B).filter
        (fun m ↦ 1 ≤ lehmerRank c₁ c₂ m ∧ lehmerRank c₁ c₂ m ≤ n),
        if ∃ a ∈ A, lehmerRank c₁ c₂ m ∣ a then ArithmeticFunction.vonMangoldt m else 0 := by
  set L := intFinsetLcm A (lehmerSeqInt c₁ c₂)
  have hL_ne : L ≠ 0 := Nat.one_le_iff_ne_zero.mp (intFinsetLcm_lehmerSeqInt_pos ζ η hA)
  have hf_ne : ∀ a ∈ A, lehmerSeqInt c₁ c₂ a ≠ 0 :=
    fun a ha ↦ lehmerSeqInt_ne_zero ζ η (Finset.mem_Icc.mp (hA ha)).1
  rw [← ArithmeticFunction.vonMangoldt_sum, ← Finset.sum_filter,
    ← Finset.sum_filter_of_ne (p := IsPrimePow)
      (fun _ _ hne ↦ ArithmeticFunction.vonMangoldt_ne_zero_iff.mp hne),
    ← Finset.sum_filter_of_ne (s := ((Finset.Icc 1 B).filter _).filter _) (p := IsPrimePow)
      (fun _ _ hne ↦ ArithmeticFunction.vonMangoldt_ne_zero_iff.mp hne)]
  refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext m
  simp only [Finset.mem_filter, Nat.mem_divisors, Finset.mem_Icc]
  refine ⟨fun ⟨⟨hmL, _⟩, hm_pp⟩ ↦ ?_, fun ⟨⟨⟨⟨hm1, _⟩, ⟨hr1, _⟩⟩, ⟨a, ha, hr_dvd_a⟩⟩, hm_pp⟩ ↦ ?_⟩
  · obtain ⟨a, ha, hm_dvd_ua⟩ := (isPrimePow_dvd_intFinsetLcm_iff hm_pp hf_ne).mp hmL
    obtain ⟨ha1, han⟩ := Finset.mem_Icc.mp (hA ha)
    have hm1 : 1 ≤ m := hm_pp.one_lt.le
    have hm_dvd_int : (m : ℤ) ∣ lehmerSeqInt c₁ c₂ a :=
      Int.dvd_natAbs.mp (Int.natCast_dvd_natCast.mpr hm_dvd_ua)
    obtain ⟨hcop, hr_dvd_a⟩ := (dvd_lehmerSeqInt_iff ζ η hm1 ha1).mp hm_dvd_int
    have hr1 : 1 ≤ lehmerRank c₁ c₂ m := lehmerRank_pos c₁ hm1 hcop
    have hrn : lehmerRank c₁ c₂ m ≤ n := (Nat.le_of_dvd ha1 hr_dvd_a).trans han
    have hr_mem : lehmerRank c₁ c₂ m ∈ Finset.Icc 1 n := Finset.mem_Icc.mpr ⟨hr1, hrn⟩
    have hm_dvd_ur : m ∣ (lehmerSeqInt c₁ c₂ (lehmerRank c₁ c₂ m)).natAbs :=
      Int.natCast_dvd_natCast.mp (Int.dvd_natAbs.mpr (dvd_lehmerSeqInt_lehmerRank c₁ hm1 hcop))
    have hur_pos : 0 < (lehmerSeqInt c₁ c₂ (lehmerRank c₁ c₂ m)).natAbs :=
      Int.natAbs_pos.mpr (lehmerSeqInt_ne_zero ζ η hr1)
    have hmB : m ≤ B := (Nat.le_of_dvd hur_pos hm_dvd_ur).trans (hB _ hr_mem)
    exact ⟨⟨⟨⟨hm1, hmB⟩, ⟨hr1, hrn⟩⟩, ⟨a, ha, hr_dvd_a⟩⟩, hm_pp⟩
  · obtain ⟨ha1, _⟩ := Finset.mem_Icc.mp (hA ha)
    obtain ⟨_, hcop⟩ := pos_and_coprime_of_lehmerRank_pos hr1
    have hm_dvd_int : (m : ℤ) ∣ lehmerSeqInt c₁ c₂ a :=
      (dvd_lehmerSeqInt_iff ζ η hm1 ha1).mpr ⟨hcop, hr_dvd_a⟩
    have hm_dvd_ua : m ∣ (lehmerSeqInt c₁ c₂ a).natAbs :=
      Int.natCast_dvd_natCast.mp (Int.dvd_natAbs.mpr hm_dvd_int)
    exact ⟨⟨hm_dvd_ua.trans (natAbs_dvd_intFinsetLcm ha), hL_ne⟩, hm_pp⟩

-- Non-vacuity witness: for the Fibonacci Lehmer pair `((1 + √5) / 2, (1 - √5) / 2, 1, -1)` at
-- `r = 3` and `B = 2`, `lehmerRankVonMangoldtSum 1 (-1) 3` equals the coprime rank-fiber sum over
-- `Finset.Icc 1 2`.
example :
    lehmerRankVonMangoldtSum 1 (-1) 3 =
      ∑ m ∈ (Finset.Icc 1 2).filter
        (fun m ↦ Nat.Coprime m ((-1 : ℤ).natAbs) ∧ lehmerRank 1 (-1) m = 3),
        ArithmeticFunction.vonMangoldt m :=
  lehmerRankVonMangoldtSum_eq_sum_Icc fibLehmerZeta fibLehmerEta (by decide)
    (by rw [lehmerSeqInt_three]; decide)

-- Non-vacuity witness: for the Fibonacci Lehmer pair `((1 + √5) / 2, (1 - √5) / 2, 1, -1)` at
-- `n = 3` and `B = 2`, the weighted cumulative rank-fiber identity holds for every `g : ℕ → ℝ`.
example (g : ℕ → ℝ) :
    ∑ r ∈ Finset.Icc 1 3, g r * lehmerRankVonMangoldtSum 1 (-1) r =
      ∑ m ∈ (Finset.Icc 1 2).filter
        (fun m ↦ 1 ≤ lehmerRank 1 (-1) m ∧ lehmerRank 1 (-1) m ≤ 3),
        g (lehmerRank 1 (-1) m) * ArithmeticFunction.vonMangoldt m :=
  sum_Icc_mul_lehmerRankVonMangoldtSum fibLehmerZeta fibLehmerEta 3 g fun r hr ↦ by
    rcases Finset.mem_Icc.mp hr with ⟨hr1, hr3⟩
    interval_cases r <;> simp [lehmerSeqInt_three]

-- Non-vacuity witness: for the Fibonacci Lehmer pair `((1 + √5) / 2, (1 - √5) / 2, 1, -1)` with
-- `n = 3`, `A = {2, 3}`, and `B = 2`, `log (intFinsetLcm {2, 3} (lehmerSeqInt 1 (-1)))` equals the
-- indicator-weighted von Mangoldt sum over `Finset.Icc 1 2`.
example :
    Real.log (intFinsetLcm ({2, 3} : Finset ℕ) (lehmerSeqInt 1 (-1)) : ℝ) =
      ∑ m ∈ (Finset.Icc 1 2).filter
        (fun m ↦ 1 ≤ lehmerRank 1 (-1) m ∧ lehmerRank 1 (-1) m ≤ 3),
        if ∃ a ∈ ({2, 3} : Finset ℕ), lehmerRank 1 (-1) m ∣ a then
          ArithmeticFunction.vonMangoldt m
        else 0 :=
  log_intFinsetLcm_lehmerSeqInt_eq_sum_Icc fibLehmerZeta fibLehmerEta (n := 3) (by decide)
    fun r hr ↦ by
      rcases Finset.mem_Icc.mp hr with ⟨hr1, hr3⟩
      interval_cases r <;> simp [lehmerSeqInt_three]

end IsLehmerPair

end LehmerRankFiberIdentities

section LehmerRankFiberPrimePowDecomp

private lemma lehmerRankVonMangoldtSum_eq_sum_primeFactors {c₁ c₂ : ℤ} {r : ℕ}
    (hu : lehmerSeqInt c₁ c₂ r ≠ 0) :
    lehmerRankVonMangoldtSum c₁ c₂ r =
      ∑ p ∈ (lehmerSeqInt c₁ c₂ r).natAbs.primeFactors,
        (((Finset.Icc 1 (padicValInt p (lehmerSeqInt c₁ c₂ r))).filter
            (fun k ↦ lehmerRank c₁ c₂ (p ^ k) = r)).card : ℝ) *
          Real.log (p : ℝ) := by
  set U := (lehmerSeqInt c₁ c₂ r).natAbs
  have hU_ne : U ≠ 0 := Int.natAbs_ne_zero.mpr hu
  rw [lehmerRankVonMangoldtSum_def,
    ← Finset.sum_filter_of_ne (p := IsPrimePow)
      (fun _ _ hne ↦ ArithmeticFunction.vonMangoldt_ne_zero_iff.mp hne),
    ← Finset.sum_fiberwise_of_maps_to (g := Nat.minFac) (t := U.primeFactors) (fun m hm ↦ by
      obtain ⟨hm0, hm_pp⟩ := Finset.mem_filter.mp hm
      obtain ⟨hm_div, _⟩ := Finset.mem_filter.mp hm0
      exact Nat.mem_primeFactors.mpr
        ⟨Nat.minFac_prime hm_pp.ne_one,
          (Nat.minFac_dvd m).trans (Nat.dvd_of_mem_divisors hm_div), hU_ne⟩)]
  refine Finset.sum_congr rfl fun p hp_mem ↦ ?_
  have hp : p.Prime := Nat.prime_of_mem_primeFactors hp_mem
  have : Fact p.Prime := ⟨hp⟩
  rw [← nsmul_eq_mul, ← Finset.sum_const]
  symm
  refine Finset.sum_bij (fun k _ ↦ p ^ k) (fun k hk ↦ ?_) (fun k₁ _ k₂ _ heq ↦ ?_)
    (fun m hm ↦ ?_) (fun k hk ↦ ?_)
  · obtain ⟨hk_icc, hk_rank⟩ := Finset.mem_filter.mp hk
    obtain ⟨hk1, hk_le⟩ := Finset.mem_Icc.mp hk_icc
    have hk_ne : k ≠ 0 := by omega
    have hpow_dvd_int : ((p ^ k : ℕ) : ℤ) ∣ lehmerSeqInt c₁ c₂ r := by
      rw [Nat.cast_pow]
      exact (padicValInt_dvd_iff k _).mpr (Or.inr hk_le)
    have hpow_dvd_U : p ^ k ∣ U :=
      Int.natCast_dvd_natCast.mp (Int.dvd_natAbs.mpr hpow_dvd_int)
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_filter.mpr
        ⟨Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hpow_dvd_U, hU_ne⟩, hk_rank⟩,
          hp.prime.isPrimePow.pow hk_ne⟩,
        hp.pow_minFac hk_ne⟩
  · exact Nat.pow_right_injective hp.two_le heq
  · obtain ⟨hm1, hmin⟩ := Finset.mem_filter.mp hm
    obtain ⟨hm0, hm_pp⟩ := Finset.mem_filter.mp hm1
    obtain ⟨hm_div, hm_rank⟩ := Finset.mem_filter.mp hm0
    have hpow_eq : p ^ m.factorization p = m := by
      rw [← hmin]
      exact hm_pp.minFac_pow_factorization_eq
    have hk1 : 1 ≤ m.factorization p := by
      rcases Nat.eq_zero_or_pos (m.factorization p) with h0 | hpos
      · rw [h0, pow_zero] at hpow_eq
        exact absurd hpow_eq.symm hm_pp.ne_one
      · exact hpos
    have hpow_dvd_int : (p : ℤ) ^ m.factorization p ∣ lehmerSeqInt c₁ c₂ r := by
      have hdvd_U : p ^ m.factorization p ∣ U := by
        rw [hpow_eq]
        exact Nat.dvd_of_mem_divisors hm_div
      rw [← Nat.cast_pow]
      exact Int.dvd_natAbs.mp (Int.natCast_dvd_natCast.mpr hdvd_U)
    have hk_le : m.factorization p ≤ padicValInt p (lehmerSeqInt c₁ c₂ r) :=
      ((padicValInt_dvd_iff _ _).mp hpow_dvd_int).resolve_left hu
    exact ⟨m.factorization p,
      Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hk1, hk_le⟩, hpow_eq.symm ▸ hm_rank⟩,
      hpow_eq⟩
  · obtain ⟨hk_icc, _⟩ := Finset.mem_filter.mp hk
    have hk_ne : k ≠ 0 := by have := (Finset.mem_Icc.mp hk_icc).1; omega
    rw [ArithmeticFunction.vonMangoldt_apply_pow hk_ne,
      ArithmeticFunction.vonMangoldt_apply_prime hp]

private lemma lt_and_dvd_of_pow_sub_mul_eq {p k κ d r : ℕ}
    (hdr : d ≠ r) (heq : p ^ (k - κ) * d = r) :
    κ < k ∧ p ∣ r := by
  have hsub : k - κ ≠ 0 := by
    intro h0
    rw [h0, pow_zero, one_mul] at heq
    exact hdr heq
  exact ⟨by omega, heq ▸ dvd_mul_of_dvd_left (dvd_pow_self p hsub) d⟩

private lemma eq_of_pow_sub_mul_eq {p k₁ k₂ κ d r : ℕ} (hp : p.Prime)
    (hd : 1 ≤ d) (hdr : d ≠ r) (h₁ : p ^ (k₁ - κ) * d = r) (h₂ : p ^ (k₂ - κ) * d = r) :
    k₁ = k₂ := by
  have hk₁ : κ < k₁ := (lt_and_dvd_of_pow_sub_mul_eq hdr h₁).1
  have hk₂ : κ < k₂ := (lt_and_dvd_of_pow_sub_mul_eq hdr h₂).1
  have hpow : p ^ (k₁ - κ) = p ^ (k₂ - κ) := Nat.mul_right_cancel hd (h₁.trans h₂.symm)
  have hsub : k₁ - κ = k₂ - κ := Nat.pow_right_injective hp.two_le hpow
  omega

private lemma sum_primeFactors_log_le_log {r : ℕ} (hr : 1 ≤ r) :
    ∑ p ∈ r.primeFactors, Real.log (p : ℝ) ≤ Real.log (r : ℝ) := by
  have hprod_pos : 0 < (∏ p ∈ r.primeFactors, p : ℕ) :=
    Finset.prod_pos fun p hp ↦ (Nat.prime_of_mem_primeFactors hp).pos
  have hprod_le : (∏ p ∈ r.primeFactors, p : ℕ) ≤ r :=
    Nat.le_of_dvd hr (Nat.prod_primeFactors_dvd r)
  rw [← Real.log_prod fun p hp ↦ Nat.cast_ne_zero.mpr (Nat.prime_of_mem_primeFactors hp).ne_zero,
    ← Nat.cast_prod]
  exact Real.log_le_log (Nat.cast_pos.mpr hprod_pos) (Nat.cast_le.mpr hprod_le)

namespace IsLehmerPair

variable {ζ η : ℂ} {c₁ c₂ : ℤ}

variable (ζ η) in
private lemma card_filter_lehmerRank_pow_eq_lehmerEntryVal [IsLehmerPair ζ η c₁ c₂]
    {p r : ℕ} (hr : 5 ≤ r) (hp : p.Prime) (hpc2 : Nat.Coprime p c₂.natAbs)
    (hpr : lehmerRank c₁ c₂ p = r) :
    ((Finset.Icc 1 (padicValInt p (lehmerSeqInt c₁ c₂ r))).filter
        (fun k ↦ lehmerRank c₁ c₂ (p ^ k) = r)).card =
      lehmerEntryVal c₁ c₂ p := by
  have hp_odd : p ≠ 2 := by
    rintro rfl
    have hle := lehmerRank_two_le_four (c₁ := c₁) ζ η hpc2
    omega
  have hval : padicValInt p (lehmerSeqInt c₁ c₂ r) = lehmerEntryVal c₁ c₂ p := by
    rw [lehmerEntryVal_def, hpr]
  rw [hval, Finset.filter_eq_self.mpr fun k hk ↦ ?_, Nat.card_Icc]
  · omega
  · obtain ⟨hk1, hkle⟩ := Finset.mem_Icc.mp hk
    rw [lehmerRank_prime_pow ζ η hp hp_odd hpc2 hk1, Nat.sub_eq_zero_of_le hkle,
      pow_zero, one_mul, hpr]

variable (ζ η) in
private lemma exists_pow_sub_mul_eq_of_lehmerRank_ne [IsLehmerPair ζ η c₁ c₂]
    {p r : ℕ} (hr : 9 ≤ r) (hp : p.Prime) (hpc2 : Nat.Coprime p c₂.natAbs)
    (hpr : lehmerRank c₁ c₂ p ≠ r) :
    ∃ d κ : ℕ, 1 ≤ d ∧ d ≠ r ∧
      ∀ k : ℕ, 1 ≤ k → lehmerRank c₁ c₂ (p ^ k) = r → p ^ (k - κ) * d = r := by
  rcases eq_or_ne p 2 with rfl | hp_odd
  · have hr2_le : lehmerRank c₁ c₂ 2 ≤ 4 := lehmerRank_two_le_four (c₁ := c₁) ζ η hpc2
    have hr4_le : lehmerRank c₁ c₂ 4 ≤ 8 := lehmerRank_four_le_eight (c₁ := c₁) ζ η hpc2
    refine ⟨lehmerRank c₁ c₂ 4, padicValInt 2 (lehmerSeqInt c₁ c₂ (lehmerRank c₁ c₂ 4)),
      lehmerRank_pos c₁ (by decide) (hpc2.pow_left 2), by omega, fun k hk1 hkeq ↦ ?_⟩
    have hk2 : 2 ≤ k := by
      by_contra! hlt
      have hk_eq1 : k = 1 := by omega
      rw [hk_eq1, pow_one] at hkeq
      omega
    rw [← lehmerRank_two_pow ζ η hpc2 hk2, hkeq]
  · refine ⟨lehmerRank c₁ c₂ p, lehmerEntryVal c₁ c₂ p,
      lehmerRank_pos c₁ hp.one_lt.le hpc2, hpr, fun k hk1 hkeq ↦ ?_⟩
    rw [← lehmerRank_prime_pow ζ η hp hp_odd hpc2 hk1, hkeq]

variable (ζ η) in
/-- Prime-power rank-fiber decomposition bound for a Lehmer pair $(\zeta, \eta, c_1, c_2)$: for
every integer $r \ge 13$, the rank-fiber von Mangoldt sum $\Sigma_{\Lambda}(c_1, c_2; r)$ differs
from the primitive prime-factor sum
$\sum_{p \mid |\widetilde{u}_r|,\, p \text{ prime},\, \varrho(p) = r} \kappa(p) \log p$ by at
most $\log r$ in absolute value. -/
theorem abs_lehmerRankVonMangoldtSum_sub_sum_primeFactors_le [IsLehmerPair ζ η c₁ c₂]
    {r : ℕ} (hr : 13 ≤ r) :
    |lehmerRankVonMangoldtSum c₁ c₂ r -
        ∑ p ∈ (lehmerSeqInt c₁ c₂ r).natAbs.primeFactors.filter
            (fun p ↦ lehmerRank c₁ c₂ p = r),
          (lehmerEntryVal c₁ c₂ p : ℝ) * Real.log (p : ℝ)| ≤
      Real.log (r : ℝ) := by
  have hr1 : 1 ≤ r := by omega
  have hu_ne : lehmerSeqInt c₁ c₂ r ≠ 0 := lehmerSeqInt_ne_zero ζ η hr1
  set U := (lehmerSeqInt c₁ c₂ r).natAbs
  let K : ℕ → Finset ℕ := fun p ↦
    (Finset.Icc 1 (padicValInt p (lehmerSeqInt c₁ c₂ r))).filter
      (fun k ↦ lehmerRank c₁ c₂ (p ^ k) = r)
  have hdecomp : lehmerRankVonMangoldtSum c₁ c₂ r -
      ∑ p ∈ U.primeFactors.filter (fun p ↦ lehmerRank c₁ c₂ p = r),
        (lehmerEntryVal c₁ c₂ p : ℝ) * Real.log (p : ℝ) =
      ∑ p ∈ U.primeFactors.filter (fun p ↦ ¬ lehmerRank c₁ c₂ p = r),
        ((K p).card : ℝ) * Real.log (p : ℝ) := by
    rw [lehmerRankVonMangoldtSum_eq_sum_primeFactors hu_ne,
      ← Finset.sum_filter_add_sum_filter_not U.primeFactors (fun p ↦ lehmerRank c₁ c₂ p = r)]
    have heq_main : ∑ p ∈ U.primeFactors.filter (fun p ↦ lehmerRank c₁ c₂ p = r),
        ((K p).card : ℝ) * Real.log (p : ℝ) =
        ∑ p ∈ U.primeFactors.filter (fun p ↦ lehmerRank c₁ c₂ p = r),
          (lehmerEntryVal c₁ c₂ p : ℝ) * Real.log (p : ℝ) := by
      refine Finset.sum_congr rfl fun p hp_mem ↦ ?_
      obtain ⟨hp_pf, hpr⟩ := Finset.mem_filter.mp hp_mem
      have hp : p.Prime := Nat.prime_of_mem_primeFactors hp_pf
      have hpc2 : Nat.Coprime p c₂.natAbs :=
        (coprime_lehmerSeqInt_c2 ζ η hr1).coprime_dvd_left (Nat.dvd_of_mem_primeFactors hp_pf)
      rw [card_filter_lehmerRank_pow_eq_lehmerEntryVal ζ η (by omega) hp hpc2 hpr]
    rw [heq_main, add_sub_cancel_left]
  rw [hdecomp, abs_of_nonneg (Finset.sum_nonneg fun p hp_mem ↦ mul_nonneg (Nat.cast_nonneg _)
    (Real.log_nonneg (Nat.one_le_cast.mpr
      (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp_mem).1).pos)))]
  have hcard_and_mem : ∀ p ∈ U.primeFactors.filter (fun p ↦ ¬ lehmerRank c₁ c₂ p = r),
      (K p).card ≤ 1 ∧ ((K p).Nonempty → p ∈ r.primeFactors) := by
    intro p hp_mem
    obtain ⟨hp_pf, hpr⟩ := Finset.mem_filter.mp hp_mem
    have hp : p.Prime := Nat.prime_of_mem_primeFactors hp_pf
    have hpc2 : Nat.Coprime p c₂.natAbs :=
      (coprime_lehmerSeqInt_c2 ζ η hr1).coprime_dvd_left (Nat.dvd_of_mem_primeFactors hp_pf)
    obtain ⟨d, κ, hd_pos, hdr, hform⟩ :=
      exists_pow_sub_mul_eq_of_lehmerRank_ne ζ η (by omega) hp hpc2 hpr
    refine ⟨Finset.card_le_one.mpr fun k₁ hk₁ k₂ hk₂ ↦ ?_, fun ⟨k, hk⟩ ↦ ?_⟩
    · obtain ⟨hk₁_icc, hk₁_eq⟩ := Finset.mem_filter.mp hk₁
      obtain ⟨hk₂_icc, hk₂_eq⟩ := Finset.mem_filter.mp hk₂
      exact eq_of_pow_sub_mul_eq hp hd_pos hdr
        (hform k₁ (Finset.mem_Icc.mp hk₁_icc).1 hk₁_eq)
        (hform k₂ (Finset.mem_Icc.mp hk₂_icc).1 hk₂_eq)
    · obtain ⟨hk_icc, hk_eq⟩ := Finset.mem_filter.mp hk
      have hp_dvd_r : p ∣ r :=
        (lt_and_dvd_of_pow_sub_mul_eq hdr (hform k (Finset.mem_Icc.mp hk_icc).1 hk_eq)).2
      exact Nat.mem_primeFactors.mpr ⟨hp, hp_dvd_r, by omega⟩
  rw [← Finset.sum_filter_of_ne (p := fun p ↦ p ∈ r.primeFactors) (fun p hp_mem hne ↦ by
    have hcard_ne : (K p).card ≠ 0 := Nat.cast_ne_zero.mp (left_ne_zero_of_mul hne)
    exact (hcard_and_mem p hp_mem).2 (Finset.card_pos.mp (Nat.pos_of_ne_zero hcard_ne)))]
  refine (Finset.sum_le_sum fun p hp_mem ↦ ?_).trans
    ((Finset.sum_le_sum_of_subset_of_nonneg (fun p hp_mem ↦ (Finset.mem_filter.mp hp_mem).2)
      fun p hp_r _ ↦ Real.log_nonneg (Nat.one_le_cast.mpr
        (Nat.prime_of_mem_primeFactors hp_r).pos)).trans
      (sum_primeFactors_log_le_log hr1))
  obtain ⟨hp_F, hp_r⟩ := Finset.mem_filter.mp hp_mem
  have hlog_nn : 0 ≤ Real.log (p : ℝ) :=
    Real.log_nonneg (Nat.one_le_cast.mpr (Nat.prime_of_mem_primeFactors hp_r).pos)
  have hcard_le : ((K p).card : ℝ) ≤ 1 := by
    exact_mod_cast (hcard_and_mem p hp_F).1
  simpa only [one_mul] using mul_le_mul_of_nonneg_right hcard_le hlog_nn

-- Non-vacuity witness: for the Fibonacci Lehmer pair `((1 + √5) / 2, (1 - √5) / 2, 1, -1)` at
-- `r = 13`, `abs_lehmerRankVonMangoldtSum_sub_sum_primeFactors_le` bounds the prime-power
-- rank-fiber remainder by `Real.log 13`.
example :
    |lehmerRankVonMangoldtSum 1 (-1) 13 -
        ∑ p ∈ (lehmerSeqInt 1 (-1) 13).natAbs.primeFactors.filter
            (fun p ↦ lehmerRank 1 (-1) p = 13),
          (lehmerEntryVal 1 (-1) p : ℝ) * Real.log (p : ℝ)| ≤
      Real.log 13 := by
  simpa only [Nat.cast_ofNat] using
    abs_lehmerRankVonMangoldtSum_sub_sum_primeFactors_le fibLehmerZeta fibLehmerEta (r := 13)
      (by decide)

end IsLehmerPair

end LehmerRankFiberPrimePowDecomp
