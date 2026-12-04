module

public import PaperLib.NumberTheory.Sieve.LinearFormSieve
public import Mathlib.Analysis.SpecialFunctions.Log.Base

import Mathlib.Data.Nat.Prime.Int

/-!
# Admissible Integer Linear Tuples, Heath-Brown's Exponent, and Almost-Prime Tuple Counts

This module develops the foundational definitions, local congruence characterizations, explicit
positive and negative benchmarks, and counting monotonicity laws for simultaneous almost-prime
values of integer linear forms $L_i(n) = a_i n + b_i$:
* **Heath-Brown's logarithmic almost-prime exponent** (`Nat.heathBrownAlmostPrimeBound`):
  $G_k = \lfloor \log_2 \lfloor (3k^2 + 4k + 4) / 2 \rfloor \rfloor$, together with exact
  evaluations for $0 \le k \le 5$, monotonicity, binary-power bounds, and the real base-$2$
  floor-logarithm identity (`Nat.floor_logb_two_eq_heathBrownAlmostPrimeBound`);
* **Admissible integer linear tuples** (`Int.IsAdmissibleLinearTuple`): positive leading
  coefficients $a_i > 0$ and absence of fixed prime divisors for $\prod_i (a_i n + b_i)$,
  equivalence with `Int.linearFormSolutionCount k a b p < p` at every prime $p$, individual
  coprimality $\gcd(a_i, b_i) = 1$, the single-form characterization, and explicit positive and
  negative witnesses (`(n, \dots, n)` and `(6n + 17, 6n + 7)` versus `(2n, 2n + 1)` and
  `(n, n + 1)`);
* **Almost-prime tuple sets and counting functions** (`Int.almostPrimeTupleFinset`,
  `Int.almostPrimeTupleCount`): finite sets and counts of integers $1 \le n \le \lfloor x \rfloor_+$
  satisfying $L_i(n) > 0$ and $\Omega(|L_i(n)|) \le r$ for all $i$, vanishing below $1$,
  monotonicity in $r$ and $x$, comparison with `Int.linearFormsPrimeCount`, upper bound by
  $\lfloor x \rfloor_+$, and unbounded witness extraction when the count exceeds $N$.

## Main declarations

- `Nat.heathBrownAlmostPrimeBound`, `Nat.heathBrownAlmostPrimeBound_mono`,
  `Nat.one_le_heathBrownAlmostPrimeBound`, `Nat.two_le_heathBrownAlmostPrimeBound`,
  `Nat.floor_logb_two_eq_heathBrownAlmostPrimeBound`
- `Int.IsAdmissibleLinearTuple`, `Int.isAdmissibleLinearTuple_iff_linearFormSolutionCount_lt`,
  `Int.IsAdmissibleLinearTuple.gcd_eq_one`, `Int.isAdmissibleLinearTuple_one_iff`,
  `Int.isAdmissibleLinearTuple_six_seventeen_six_seven`, `Int.exists_isAdmissibleLinearTuple`,
  `Int.not_isAdmissibleLinearTuple_two_zero_one`, `Int.not_isAdmissibleLinearTuple_one_zero_one`,
  `Int.exists_not_isAdmissibleLinearTuple`
- `Int.almostPrimeTupleFinset`, `Int.almostPrimeTupleCount`, `Int.almostPrimeTupleCount_of_lt_one`,
  `Int.almostPrimeTupleCount_mono_right`, `Int.almostPrimeTupleCount_mono`,
  `Int.almostPrimeTupleCount_le_floor`, `Int.linearFormsPrimeCount_le_almostPrimeTupleCount`,
  `Int.exists_gt_of_lt_almostPrimeTupleCount`
-/

@[expose] public section

namespace Nat

/-- Heath-Brown's logarithmic almost-prime exponent
$G_k = \lfloor \log_2 \lfloor (3 k^2 + 4 k + 4) / 2 \rfloor \rfloor$ for $k$-tuples of admissible
linear forms. -/
def heathBrownAlmostPrimeBound (k : ℕ) : ℕ :=
  Nat.log 2 ((3 * k ^ 2 + 4 * k + 4) / 2)

/-- Definitional unfolding of `Nat.heathBrownAlmostPrimeBound`. -/
lemma heathBrownAlmostPrimeBound_def (k : ℕ) :
    heathBrownAlmostPrimeBound k = Nat.log 2 ((3 * k ^ 2 + 4 * k + 4) / 2) :=
  rfl

/-- At $k = 0$, `Nat.heathBrownAlmostPrimeBound` equals $1$. -/
@[simp, grind =]
lemma heathBrownAlmostPrimeBound_zero : heathBrownAlmostPrimeBound 0 = 1 := by
  rw [heathBrownAlmostPrimeBound_def]
  decide

/-- At $k = 1$, `Nat.heathBrownAlmostPrimeBound` equals $2$. -/
@[simp, grind =]
lemma heathBrownAlmostPrimeBound_one : heathBrownAlmostPrimeBound 1 = 2 := by
  rw [heathBrownAlmostPrimeBound_def]
  decide

/-- At $k = 2$, `Nat.heathBrownAlmostPrimeBound` equals $3$. -/
@[simp, grind =]
lemma heathBrownAlmostPrimeBound_two : heathBrownAlmostPrimeBound 2 = 3 := by
  rw [heathBrownAlmostPrimeBound_def]
  decide

/-- At $k = 3$, `Nat.heathBrownAlmostPrimeBound` equals $4$. -/
@[simp, grind =]
lemma heathBrownAlmostPrimeBound_three : heathBrownAlmostPrimeBound 3 = 4 := by
  rw [heathBrownAlmostPrimeBound_def]
  decide

/-- At $k = 4$, `Nat.heathBrownAlmostPrimeBound` equals $5$. -/
@[simp, grind =]
lemma heathBrownAlmostPrimeBound_four : heathBrownAlmostPrimeBound 4 = 5 := by
  rw [heathBrownAlmostPrimeBound_def]
  decide

/-- At $k = 5$, `Nat.heathBrownAlmostPrimeBound` equals $5$. -/
@[simp, grind =]
lemma heathBrownAlmostPrimeBound_five : heathBrownAlmostPrimeBound 5 = 5 := by
  rw [heathBrownAlmostPrimeBound_def]
  decide

/-- `Nat.heathBrownAlmostPrimeBound` is monotone nondecreasing on $\mathbb{N}$. -/
theorem heathBrownAlmostPrimeBound_mono : Monotone heathBrownAlmostPrimeBound := by
  intro k₁ k₂ hk
  rw [heathBrownAlmostPrimeBound_def, heathBrownAlmostPrimeBound_def]
  apply Nat.log_mono_right
  apply Nat.div_le_div_right
  gcongr

/-- For every $k \in \mathbb{N}$, $1 \le G_k$. -/
theorem one_le_heathBrownAlmostPrimeBound (k : ℕ) : 1 ≤ heathBrownAlmostPrimeBound k :=
  heathBrownAlmostPrimeBound_zero ▸ heathBrownAlmostPrimeBound_mono (Nat.zero_le k)

/-- For every $k \in \mathbb{N}$, $0 < G_k$. -/
theorem heathBrownAlmostPrimeBound_pos (k : ℕ) : 0 < heathBrownAlmostPrimeBound k :=
  one_le_heathBrownAlmostPrimeBound k

/-- For every $k \ge 1$, $2 \le G_k$. -/
theorem two_le_heathBrownAlmostPrimeBound {k : ℕ} (hk : 1 ≤ k) :
    2 ≤ heathBrownAlmostPrimeBound k :=
  heathBrownAlmostPrimeBound_one ▸ heathBrownAlmostPrimeBound_mono hk

/-- Lower binary-power bound $2^{G_k} \le \lfloor (3 k^2 + 4 k + 4) / 2 \rfloor$. -/
theorem pow_heathBrownAlmostPrimeBound_le (k : ℕ) :
    2 ^ heathBrownAlmostPrimeBound k ≤ (3 * k ^ 2 + 4 * k + 4) / 2 := by
  rw [heathBrownAlmostPrimeBound_def]
  exact Nat.pow_log_le_self 2 (by omega)

/-- Strict upper binary-power bound $\lfloor (3 k^2 + 4 k + 4) / 2 \rfloor < 2^{G_k + 1}$. -/
theorem lt_pow_heathBrownAlmostPrimeBound_succ (k : ℕ) :
    (3 * k ^ 2 + 4 * k + 4) / 2 < 2 ^ (heathBrownAlmostPrimeBound k + 1) := by
  rw [heathBrownAlmostPrimeBound_def]
  exact Nat.lt_pow_succ_log_self (by decide) _

/-- Agreement of the integer floor of the real base-$2$ logarithm with
`Nat.heathBrownAlmostPrimeBound`. -/
theorem floor_logb_two_eq_heathBrownAlmostPrimeBound (k : ℕ) :
    ⌊Real.logb 2 (((3 * k ^ 2 + 4 * k + 4) / 2 : ℕ) : ℝ)⌋ =
      (heathBrownAlmostPrimeBound k : ℤ) := by
  rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.floor_logb_natCast (Nat.cast_nonneg _),
    Int.log_natCast, heathBrownAlmostPrimeBound_def]

/-- Agreement of the natural-number floor of the real base-$2$ logarithm with
`Nat.heathBrownAlmostPrimeBound`. -/
theorem natFloor_logb_two_eq_heathBrownAlmostPrimeBound (k : ℕ) :
    ⌊Real.logb 2 (((3 * k ^ 2 + 4 * k + 4) / 2 : ℕ) : ℝ)⌋₊ =
      heathBrownAlmostPrimeBound k := by
  rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.natFloor_logb_natCast,
    heathBrownAlmostPrimeBound_def]

end Nat

namespace Int

/-- A $k$-tuple of integer linear forms $L_i(n) = a_i n + b_i$ is *admissible* if every leading
coefficient $a_i$ is strictly positive and for every prime $p \in \mathbb{N}$ there exists an
integer $n \in \mathbb{Z}$ such that $p \nmid (a_i n + b_i)$ for all $i \in \mathrm{Fin}\,k$. -/
def IsAdmissibleLinearTuple (k : ℕ) (a b : Fin k → ℤ) : Prop :=
  (∀ i : Fin k, 0 < a i) ∧ ∀ p : ℕ, p.Prime → ∃ n : ℤ, ∀ i : Fin k, ¬ (p : ℤ) ∣ (a i * n + b i)

/-- Definitional unfolding of `Int.IsAdmissibleLinearTuple`. -/
lemma isAdmissibleLinearTuple_def (k : ℕ) (a b : Fin k → ℤ) :
    IsAdmissibleLinearTuple k a b =
      ((∀ i : Fin k, 0 < a i) ∧
        ∀ p : ℕ, p.Prime → ∃ n : ℤ, ∀ i : Fin k, ¬ (p : ℤ) ∣ (a i * n + b i)) :=
  rfl

/-- Unfolding characterization of `Int.IsAdmissibleLinearTuple`. -/
@[simp, grind =]
theorem isAdmissibleLinearTuple_iff {k : ℕ} {a b : Fin k → ℤ} :
    IsAdmissibleLinearTuple k a b ↔
      (∀ i : Fin k, 0 < a i) ∧
        ∀ p : ℕ, p.Prime → ∃ n : ℤ, ∀ i : Fin k, ¬ (p : ℤ) ∣ (a i * n + b i) :=
  Iff.rfl

/-- Every leading coefficient of an admissible linear tuple is strictly positive. -/
theorem IsAdmissibleLinearTuple.pos {k : ℕ} {a b : Fin k → ℤ} (h : IsAdmissibleLinearTuple k a b)
    (i : Fin k) : 0 < a i :=
  h.1 i

/-- Every leading coefficient of an admissible linear tuple is nonzero. -/
theorem IsAdmissibleLinearTuple.ne_zero {k : ℕ} {a b : Fin k → ℤ}
    (h : IsAdmissibleLinearTuple k a b) (i : Fin k) : a i ≠ 0 :=
  (h.pos i).ne'

/-- For every prime $p$, an admissible linear tuple admits an integer argument avoiding $p$ in all
coordinates. -/
theorem IsAdmissibleLinearTuple.exists_forall_not_dvd {k : ℕ} {a b : Fin k → ℤ}
    (h : IsAdmissibleLinearTuple k a b) {p : ℕ} (hp : p.Prime) :
    ∃ n : ℤ, ∀ i : Fin k, ¬ (p : ℤ) ∣ (a i * n + b i) :=
  h.2 p hp

private lemma exists_lt_forall_not_dvd_of_exists {k p : ℕ} {a b : Fin k → ℤ} (hp : p.Prime)
    (hex : ∃ n : ℤ, ∀ i : Fin k, ¬ (p : ℤ) ∣ (a i * n + b i)) :
    ∃ m < p, ∀ i : Fin k, ¬ (p : ℤ) ∣ (a i * (m : ℤ) + b i) := by
  obtain ⟨n, hn⟩ := hex
  have hp_pos : (0 : ℤ) < p := by exact_mod_cast hp.pos
  have hmod_nonneg : 0 ≤ n % (p : ℤ) := Int.emod_nonneg n hp_pos.ne'
  have hmod_lt : n % (p : ℤ) < p := Int.emod_lt_of_pos n hp_pos
  refine ⟨(n % (p : ℤ)).toNat, (Int.toNat_lt hmod_nonneg).mpr hmod_lt, fun i hdvd ↦ hn i ?_⟩
  rw [Int.toNat_of_nonneg hmod_nonneg, Int.emod_def] at hdvd
  have hmul : (p : ℤ) ∣ (p : ℤ) * (a i * (n / (p : ℤ))) := dvd_mul_right _ _
  have hsum := dvd_add hdvd hmul
  rwa [show a i * (n - (p : ℤ) * (n / (p : ℤ))) + b i + (p : ℤ) * (a i * (n / (p : ℤ))) =
    a i * n + b i by ring] at hsum

/-- For every prime $p$, an admissible linear tuple admits a natural-number residue $n < p$ avoiding
$p$ in all coordinates. -/
theorem IsAdmissibleLinearTuple.exists_lt_forall_not_dvd {k : ℕ} {a b : Fin k → ℤ}
    (h : IsAdmissibleLinearTuple k a b) {p : ℕ} (hp : p.Prime) :
    ∃ n < p, ∀ i : Fin k, ¬ (p : ℤ) ∣ (a i * (n : ℤ) + b i) :=
  exists_lt_forall_not_dvd_of_exists hp (h.exists_forall_not_dvd hp)

/-- Characterization of `Int.IsAdmissibleLinearTuple` in terms of the local congruence solution
count `Int.linearFormSolutionCount k a b p < p` for every prime $p$. -/
theorem isAdmissibleLinearTuple_iff_linearFormSolutionCount_lt {k : ℕ} {a b : Fin k → ℤ} :
    IsAdmissibleLinearTuple k a b ↔
      (∀ i : Fin k, 0 < a i) ∧ ∀ p : ℕ, p.Prime → linearFormSolutionCount k a b p < p := by
  rw [isAdmissibleLinearTuple_iff]
  refine and_congr_right fun _ ↦ forall₂_congr fun p hp ↦ ?_
  have hp_int : _root_.Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  rw [linearFormSolutionCount_def]
  constructor
  · intro hex
    obtain ⟨m, hm_lt, hm⟩ := exists_lt_forall_not_dvd_of_exists hp hex
    calc ((Finset.range p).filter fun n : ℕ ↦ (∏ i : Fin k, (a i * ↑n + b i)) % ↑p = 0).card
        < (Finset.range p).card := Finset.card_lt_card <|
          (Finset.ssubset_iff_of_subset (Finset.filter_subset _ _)).mpr
            ⟨m, Finset.mem_range.mpr hm_lt, fun hmem ↦ by
              rw [Finset.mem_filter, ← Int.dvd_iff_emod_eq_zero,
                Prime.dvd_finsetProd_iff hp_int] at hmem
              obtain ⟨i, _, hi⟩ := hmem.2
              exact hm i hi⟩
      _ = p := Finset.card_range p
  · intro hlt
    have hnot_sub : ¬ Finset.range p ⊆
        (Finset.range p).filter fun n : ℕ ↦ (∏ i : Fin k, (a i * ↑n + b i)) % ↑p = 0 := by
      intro hsub
      exact absurd ((Finset.card_range p).symm.trans_le (Finset.card_le_card hsub))
        (not_le_of_gt hlt)
    obtain ⟨m, hm_range, hm_not⟩ := Finset.not_subset.mp hnot_sub
    rw [Finset.mem_filter, ← Int.dvd_iff_emod_eq_zero] at hm_not
    exact ⟨m, fun i hdvd ↦ hm_not ⟨hm_range,
      dvd_trans hdvd (Finset.dvd_prod_of_mem _ (Finset.mem_univ i))⟩⟩

/-- For every prime $p$, the local congruence solution count modulo $p$ of an admissible linear
tuple is strictly less than $p$. -/
theorem IsAdmissibleLinearTuple.linearFormSolutionCount_lt {k : ℕ} {a b : Fin k → ℤ}
    (h : IsAdmissibleLinearTuple k a b) {p : ℕ} (hp : p.Prime) :
    linearFormSolutionCount k a b p < p :=
  (isAdmissibleLinearTuple_iff_linearFormSolutionCount_lt.mp h).2 p hp

/-- Each individual linear form in an admissible linear tuple has coprime coefficients
$\gcd(a_i, b_i) = 1$. -/
theorem IsAdmissibleLinearTuple.gcd_eq_one {k : ℕ} {a b : Fin k → ℤ}
    (h : IsAdmissibleLinearTuple k a b) (i : Fin k) : Int.gcd (a i) (b i) = 1 := by
  by_contra hne
  let p : ℕ := (Int.gcd (a i) (b i)).minFac
  have hp : p.Prime := Nat.minFac_prime hne
  obtain ⟨n, hn⟩ := h.exists_forall_not_dvd hp
  have hdvd_gcd : (p : ℤ) ∣ (Int.gcd (a i) (b i) : ℤ) :=
    Int.natCast_dvd_natCast.mpr (Nat.minFac_dvd _)
  exact hn i (dvd_add (dvd_mul_of_dvd_left (hdvd_gcd.trans (Int.gcd_dvd_left _ _)))
    (hdvd_gcd.trans (Int.gcd_dvd_right _ _)))

/-- Each individual linear form in an admissible linear tuple has `IsCoprime (a i) (b i)`. -/
theorem IsAdmissibleLinearTuple.isCoprime {k : ℕ} {a b : Fin k → ℤ}
    (h : IsAdmissibleLinearTuple k a b) (i : Fin k) : IsCoprime (a i) (b i) :=
  ⟨Int.gcdA (a i) (b i), Int.gcdB (a i) (b i), by
    have h1 : ((Int.gcd (a i) (b i) : ℕ) : ℤ) = 1 := by exact_mod_cast h.gcd_eq_one i
    linear_combination (Int.gcd_eq_gcd_ab (a i) (b i)).symm.trans h1⟩

/-- A single integer linear form $a_0 n + b_0$ is admissible if and only if $a_0 > 0$ and
$\gcd(a_0, b_0) = 1$. -/
theorem isAdmissibleLinearTuple_one_iff {a b : Fin 1 → ℤ} :
    IsAdmissibleLinearTuple 1 a b ↔ 0 < a 0 ∧ Int.gcd (a 0) (b 0) = 1 := by
  refine ⟨fun h ↦ ⟨h.pos 0, h.gcd_eq_one 0⟩, fun ⟨ha, hgcd⟩ ↦ ?_⟩
  refine ⟨Fin.forall_fin_one.mpr ha, fun p hp ↦ ?_⟩
  by_cases hpb : (p : ℤ) ∣ b 0
  · refine ⟨1, Fin.forall_fin_one.mpr fun hdvd ↦ ?_⟩
    have hpa : (p : ℤ) ∣ a 0 := by simpa using dvd_sub hdvd hpb
    have hp1 : p ∣ 1 := by
      rw [← hgcd, ← Int.natCast_dvd_natCast]
      exact Int.dvd_coe_gcd hpa hpb
    exact hp.not_dvd_one hp1
  · exact ⟨0, Fin.forall_fin_one.mpr (by simpa using hpb)⟩

/-- Pulling back an admissible linear tuple along any index map $f : \mathrm{Fin}\,k_1 \to
\mathrm{Fin}\,k_2$ preserves admissibility. -/
theorem IsAdmissibleLinearTuple.comp {k₁ k₂ : ℕ} {a b : Fin k₂ → ℤ}
    (h : IsAdmissibleLinearTuple k₂ a b) (f : Fin k₁ → Fin k₂) :
    IsAdmissibleLinearTuple k₁ (a ∘ f) (b ∘ f) :=
  ⟨fun i ↦ h.pos (f i), fun _ hp ↦
    let ⟨n, hn⟩ := h.exists_forall_not_dvd hp
    ⟨n, fun i ↦ hn (f i)⟩⟩

/-- The empty tuple ($k = 0$) of integer linear forms is vacuously admissible. -/
lemma isAdmissibleLinearTuple_zero (a b : Fin 0 → ℤ) : IsAdmissibleLinearTuple 0 a b :=
  ⟨fun i ↦ i.elim0, fun _ _ ↦ ⟨0, fun i ↦ i.elim0⟩⟩

/-- For every $k \in \mathbb{N}$, the identity linear tuple $L_i(n) = n$ ($a_i = 1, b_i = 0$) is
admissible. -/
theorem isAdmissibleLinearTuple_one_zero (k : ℕ) :
    IsAdmissibleLinearTuple k (fun _ ↦ 1) (fun _ ↦ 0) :=
  ⟨fun _ ↦ zero_lt_one, fun _ hp ↦ ⟨1, fun _ hdvd ↦
    hp.not_dvd_one (Int.natCast_dvd_natCast.mp (by simpa using hdvd))⟩⟩

/-- Positive non-degenerate benchmark: the shifted pair $(6 n + 17, 6 n + 7)$ is an admissible
integer linear $2$-tuple. -/
theorem isAdmissibleLinearTuple_six_seventeen_six_seven :
    IsAdmissibleLinearTuple 2 ![6, 6] ![17, 7] := by
  refine ⟨by decide, fun p hp ↦ ?_⟩
  by_cases hp0 : p = 17 ∨ p = 7
  · refine ⟨1, Fin.forall_fin_two.mpr ⟨?_, ?_⟩⟩
    · intro hdvd
      have h23 : p ∣ 23 := Int.natCast_dvd_natCast.mp (by simpa using hdvd)
      rcases (Nat.dvd_prime (by decide : Nat.Prime 23)).mp h23 with rfl | rfl
      · exact hp.ne_one rfl
      · omega
    · intro hdvd
      have h13 : p ∣ 13 := Int.natCast_dvd_natCast.mp (by simpa using hdvd)
      rcases (Nat.dvd_prime (by decide : Nat.Prime 13)).mp h13 with rfl | rfl
      · exact hp.ne_one rfl
      · omega
  · push Not at hp0
    refine ⟨0, Fin.forall_fin_two.mpr ⟨?_, ?_⟩⟩
    · intro hdvd
      have h17 : p ∣ 17 := Int.natCast_dvd_natCast.mp (by simpa using hdvd)
      rcases (Nat.dvd_prime (by decide : Nat.Prime 17)).mp h17 with rfl | rfl
      · exact hp.ne_one rfl
      · exact hp0.1 rfl
    · intro hdvd
      have h7 : p ∣ 7 := Int.natCast_dvd_natCast.mp (by simpa using hdvd)
      rcases (Nat.dvd_prime (by decide : Nat.Prime 7)).mp h7 with rfl | rfl
      · exact hp.ne_one rfl
      · exact hp0.2 rfl

/-- For every tuple length $k \in \mathbb{N}$, there exists an admissible integer linear
$k$-tuple. -/
theorem exists_isAdmissibleLinearTuple (k : ℕ) :
    ∃ a b : Fin k → ℤ, IsAdmissibleLinearTuple k a b :=
  ⟨fun _ ↦ 1, fun _ ↦ 0, isAdmissibleLinearTuple_one_zero k⟩

/-- Negative benchmark: the pair $(2 n, 2 n + 1)$ fails admissibility due to the fixed prime divisor
$2$ of its first coordinate. -/
theorem not_isAdmissibleLinearTuple_two_zero_one :
    ¬ IsAdmissibleLinearTuple 2 ![2, 2] ![0, 1] := by
  intro h
  obtain ⟨n, hn⟩ := h.exists_forall_not_dvd Nat.prime_two
  exact hn 0 (by simp)

/-- Negative benchmark with coprime individual coordinates: the consecutive-integer pair
$(n, n + 1)$ fails admissibility at $p = 2$. -/
theorem not_isAdmissibleLinearTuple_one_zero_one :
    ¬ IsAdmissibleLinearTuple 2 ![1, 1] ![0, 1] := by
  intro h
  obtain ⟨n, hn⟩ := h.exists_forall_not_dvd Nat.prime_two
  rcases Int.even_or_odd n with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · exact hn 0 ⟨m, by simp [two_mul]⟩
  · exact hn 1 ⟨m + 1, by simp; ring⟩

/-- For every $k \ge 1$, the constant even tuple $L_i(n) = 2 n$ fails admissibility at $p = 2$. -/
theorem not_isAdmissibleLinearTuple_const_two_zero {k : ℕ} (hk : 1 ≤ k) :
    ¬ IsAdmissibleLinearTuple k (fun _ ↦ 2) (fun _ ↦ 0) := by
  intro h
  obtain ⟨n, hn⟩ := h.exists_forall_not_dvd Nat.prime_two
  exact hn ⟨0, hk⟩ (by simp)

/-- For every $k \ge 1$, there exists a non-admissible $k$-tuple of integer linear forms. -/
theorem exists_not_isAdmissibleLinearTuple {k : ℕ} (hk : 1 ≤ k) :
    ∃ a b : Fin k → ℤ, ¬ IsAdmissibleLinearTuple k a b :=
  ⟨fun _ ↦ 2, fun _ ↦ 0, not_isAdmissibleLinearTuple_const_two_zero hk⟩

/-- Finite set $\mathcal{S}_r(L_1, \dots, L_k; x)$ of positive integers
$1 \le n \le \lfloor x \rfloor_+$ at which every linear form $L_i(n) = a_i n + b_i$ is strictly
positive and has at most $r$ prime factors counted with multiplicity. -/
noncomputable def almostPrimeTupleFinset (k : ℕ) (a b : Fin k → ℤ) (r : ℕ) (x : ℝ) : Finset ℕ := by
  classical exact (Finset.Icc 1 ⌊x⌋₊).filter fun n : ℕ ↦
    ∀ i : Fin k, 0 < a i * (n : ℤ) + b i ∧
      ArithmeticFunction.cardFactors (a i * (n : ℤ) + b i).natAbs ≤ r

/-- Definitional unfolding of `Int.almostPrimeTupleFinset`. -/
lemma almostPrimeTupleFinset_def (k : ℕ) (a b : Fin k → ℤ) (r : ℕ) (x : ℝ) :
    almostPrimeTupleFinset k a b r x = (by
      classical exact (Finset.Icc 1 ⌊x⌋₊).filter fun n : ℕ ↦
        ∀ i : Fin k, 0 < a i * (n : ℤ) + b i ∧
          ArithmeticFunction.cardFactors (a i * (n : ℤ) + b i).natAbs ≤ r) :=
  rfl

/-- Membership characterization for `Int.almostPrimeTupleFinset`. -/
@[simp, grind =]
theorem mem_almostPrimeTupleFinset_iff {k : ℕ} {a b : Fin k → ℤ} {r : ℕ} {x : ℝ} {n : ℕ} :
    n ∈ almostPrimeTupleFinset k a b r x ↔
      (1 ≤ n ∧ n ≤ ⌊x⌋₊) ∧ ∀ i : Fin k, 0 < a i * (n : ℤ) + b i ∧
        ArithmeticFunction.cardFactors (a i * (n : ℤ) + b i).natAbs ≤ r := by
  rw [almostPrimeTupleFinset_def]
  classical simp

/-- Below $x = 1$, `Int.almostPrimeTupleFinset` is empty. -/
theorem almostPrimeTupleFinset_of_lt_one {k : ℕ} {a b : Fin k → ℤ} {r : ℕ} {x : ℝ} (hx : x < 1) :
    almostPrimeTupleFinset k a b r x = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro n hn
  rw [mem_almostPrimeTupleFinset_iff] at hn
  have hfloor : ⌊x⌋₊ = 0 := by
    by_cases hx0 : 0 ≤ x
    · exact Nat.lt_one_iff.mp ((Nat.floor_lt hx0).mpr (by exact_mod_cast hx))
    · exact Nat.floor_of_nonpos (not_le.mp hx0).le
  omega

/-- Every element of `Int.almostPrimeTupleFinset` lies in `Finset.Icc 1 ⌊x⌋₊`. -/
theorem almostPrimeTupleFinset_subset_Icc (k : ℕ) (a b : Fin k → ℤ) (r : ℕ) (x : ℝ) :
    almostPrimeTupleFinset k a b r x ⊆ Finset.Icc 1 ⌊x⌋₊ := by
  intro n hn
  exact Finset.mem_Icc.mpr (mem_almostPrimeTupleFinset_iff.mp hn).1

/-- `Int.almostPrimeTupleFinset` is monotone nondecreasing in the prime-factor multiplicity bound
$r$. -/
theorem almostPrimeTupleFinset_mono_right {k : ℕ} {a b : Fin k → ℤ} {x : ℝ} :
    Monotone (almostPrimeTupleFinset k a b · x) := by
  intro r₁ r₂ hr n hn
  rw [mem_almostPrimeTupleFinset_iff] at hn ⊢
  exact ⟨hn.1, fun i ↦ ⟨(hn.2 i).1, (hn.2 i).2.trans hr⟩⟩

/-- `Int.almostPrimeTupleFinset` is monotone nondecreasing in the real cutoff $x$. -/
theorem almostPrimeTupleFinset_mono {k : ℕ} {a b : Fin k → ℤ} {r : ℕ} :
    Monotone (almostPrimeTupleFinset k a b r) := by
  intro x₁ x₂ hx n hn
  rw [mem_almostPrimeTupleFinset_iff] at hn ⊢
  exact ⟨⟨hn.1.1, hn.1.2.trans (Nat.floor_mono hx)⟩, hn.2⟩

/-- Whenever $r \ge 1$, every integer counted in `Int.linearFormsPrimeFinset` belongs to
`Int.almostPrimeTupleFinset`. -/
theorem linearFormsPrimeFinset_subset_almostPrimeTupleFinset {k : ℕ} {a b : Fin k → ℤ} {r : ℕ}
    (hr : 1 ≤ r) (x : ℝ) :
    linearFormsPrimeFinset k a b x ⊆ almostPrimeTupleFinset k a b r x := by
  intro n hn
  rw [mem_linearFormsPrimeFinset_iff] at hn
  rw [mem_almostPrimeTupleFinset_iff]
  refine ⟨hn.1, fun i ↦ ?_⟩
  obtain ⟨q, hq, hval⟩ := hn.2 i
  rw [hval]
  exact ⟨by exact_mod_cast hq.pos, by simpa [hq] using hr⟩

/-- Counting function $\mathcal{A}_r(L_1, \dots, L_k; x)$ of positive integers
$1 \le n \le \lfloor x \rfloor_+$ at which every linear form $L_i(n) = a_i n + b_i$ is strictly
positive and satisfies $\Omega(|L_i(n)|) \le r$. -/
noncomputable def almostPrimeTupleCount (k : ℕ) (a b : Fin k → ℤ) (r : ℕ) (x : ℝ) : ℕ :=
  (almostPrimeTupleFinset k a b r x).card

/-- Definitional unfolding of `Int.almostPrimeTupleCount`. -/
lemma almostPrimeTupleCount_def (k : ℕ) (a b : Fin k → ℤ) (r : ℕ) (x : ℝ) :
    almostPrimeTupleCount k a b r x = (almostPrimeTupleFinset k a b r x).card :=
  rfl

/-- Below $x = 1$, `Int.almostPrimeTupleCount` vanishes. -/
@[simp, grind =]
theorem almostPrimeTupleCount_of_lt_one {k : ℕ} {a b : Fin k → ℤ} {r : ℕ} {x : ℝ} (hx : x < 1) :
    almostPrimeTupleCount k a b r x = 0 := by
  rw [almostPrimeTupleCount_def, almostPrimeTupleFinset_of_lt_one hx, Finset.card_empty]

/-- `Int.almostPrimeTupleCount` is monotone nondecreasing in the prime-factor multiplicity bound
$r$. -/
theorem almostPrimeTupleCount_mono_right {k : ℕ} {a b : Fin k → ℤ} {x : ℝ} :
    Monotone (almostPrimeTupleCount k a b · x) :=
  fun _ _ hr ↦ Finset.card_le_card (almostPrimeTupleFinset_mono_right hr)

/-- `Int.almostPrimeTupleCount` is monotone nondecreasing in the real cutoff $x$. -/
theorem almostPrimeTupleCount_mono {k : ℕ} {a b : Fin k → ℤ} {r : ℕ} :
    Monotone (almostPrimeTupleCount k a b r) :=
  fun _ _ hx ↦ Finset.card_le_card (almostPrimeTupleFinset_mono hx)

/-- Joint monotonicity of `Int.almostPrimeTupleCount` in both $r$ and $x$. -/
@[gcongr]
theorem almostPrimeTupleCount_le_almostPrimeTupleCount {k : ℕ} {a b : Fin k → ℤ} {r₁ r₂ : ℕ}
    {x₁ x₂ : ℝ} (hr : r₁ ≤ r₂) (hx : x₁ ≤ x₂) :
    almostPrimeTupleCount k a b r₁ x₁ ≤ almostPrimeTupleCount k a b r₂ x₂ :=
  (almostPrimeTupleCount_mono_right hr).trans (almostPrimeTupleCount_mono hx)

/-- `Int.almostPrimeTupleCount` is bounded above by $\lfloor x \rfloor_+$ for all
$x \in \mathbb{R}$. -/
theorem almostPrimeTupleCount_le_floor (k : ℕ) (a b : Fin k → ℤ) (r : ℕ) (x : ℝ) :
    almostPrimeTupleCount k a b r x ≤ ⌊x⌋₊ := by
  rw [almostPrimeTupleCount_def]
  exact (Finset.card_le_card (almostPrimeTupleFinset_subset_Icc k a b r x)).trans (by simp)

/-- Whenever $r \ge 1$, the simultaneous prime count `Int.linearFormsPrimeCount` is bounded above by
`Int.almostPrimeTupleCount`. -/
theorem linearFormsPrimeCount_le_almostPrimeTupleCount {k : ℕ} {a b : Fin k → ℤ} {r : ℕ}
    (hr : 1 ≤ r) (x : ℝ) :
    linearFormsPrimeCount k a b x ≤ almostPrimeTupleCount k a b r x := by
  rw [linearFormsPrimeCount_def, almostPrimeTupleCount_def]
  exact Finset.card_le_card (linearFormsPrimeFinset_subset_almostPrimeTupleFinset hr x)

/-- Pigeonhole witness extraction: whenever $\mathcal{A}_r(L_1, \dots, L_k; x) > N$, there exists
$n \in (\,N, \lfloor x \rfloor_+\,]$ satisfying $L_i(n) > 0$ and $\Omega(|L_i(n)|) \le r$ for all
$i$. -/
theorem exists_gt_of_lt_almostPrimeTupleCount {k : ℕ} {a b : Fin k → ℤ} {r N : ℕ} {x : ℝ}
    (hN : N < almostPrimeTupleCount k a b r x) :
    ∃ n : ℕ, N < n ∧ n ≤ ⌊x⌋₊ ∧ ∀ i : Fin k, 0 < a i * (n : ℤ) + b i ∧
      ArithmeticFunction.cardFactors (a i * (n : ℤ) + b i).natAbs ≤ r := by
  rw [almostPrimeTupleCount_def] at hN
  have hnot_sub : ¬ almostPrimeTupleFinset k a b r x ⊆ Finset.Icc 1 N := by
    intro hsub
    have hle := (Finset.card_le_card hsub).trans (by simp : (Finset.Icc 1 N).card ≤ N)
    omega
  obtain ⟨n, hn, hnN⟩ := Finset.not_subset.mp hnot_sub
  rw [mem_almostPrimeTupleFinset_iff] at hn
  rw [Finset.mem_Icc] at hnN
  exact ⟨n, by omega, hn.1.2, hn.2⟩

end Int
