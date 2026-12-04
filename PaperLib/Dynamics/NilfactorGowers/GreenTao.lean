module

public import PaperLib.Dynamics.LinearDynamics.UpperDensity.Basic
public import PaperLib.Dynamics.LinearDynamics.UpperDensity.Extraction
public import Mathlib.Combinatorics.Additive.AP.Three.Defs
public import Mathlib.NumberTheory.PrimeCounting

import PaperLib.Dynamics.NilfactorGowers.PrimeProgression
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum.Prime

/-!
# Green–Tao Theorem, Relative Prime Density, and Sharpness Witnesses

This module develops the relative upper density of subsets of `ℕ` within the prime numbers,
proves the canonical Green–Tao relative Szemerédi theorem and its corollaries in Lean with standard
axioms, and
supplies concrete prime arithmetic progression witnesses and hypothesis-sharpness counterexamples:

1. **Relative upper density in the primes (under standard Lean axioms)**:
   `Nat.primeUpperRelativeDensity` defined via `Filter.limsup` of
   `Dynamics.prefixCardIcc (A ∩ {p | Nat.Prime p}) N / Nat.primeCounting N`, with explicit
   boundedness/coboundedness guards on conditionally complete `ℝ`, unit-interval bounds,
   monotonicity, vanishing on sets with finitely many primes, finite-perturbation invariance, and
   density `1` for tail sets of primes `{p | Nat.Prime p ∧ M ≤ p}`.
2. **Green–Tao relative Szemerédi theorem and corollaries (under standard Lean axioms)**:
   `Nat.green_tao_relative_szemeredi`, together with `Nat.green_tao_theorem`,
   `Nat.exists_prime_arithProg_ge_of_pos`, `Nat.exists_prime_arithProg_ge`,
   `Nat.infinite_prime_arithProg_starts`, and `Nat.exists_prime_arithProg_dvd_step` (using the
   modular obstruction lemma `Nat.prime_dvd_step_of_prime_arithProg`).
3. **Base cases (under standard Lean axioms) and hypothesis-sharpness counterexamples**:
   general `k = 1, 2` base cases (`Nat.green_tao_relative_szemeredi_one`,
   `Nat.green_tao_relative_szemeredi_two`), concrete prime progression witnesses of lengths
   `3, 4, 5, 6` (`Nat.exists_prime_arithProg_three` through `Nat.exists_prime_arithProg_six`),
   nonexistence of infinite prime arithmetic progressions (`Nat.not_forall_prime_arithProg`), and
   the lacunary prime sequence `Nat.sparsePrime` giving an infinite set of primes with relative
   upper density `0` that is `ThreeAPFree`
   (`Nat.exists_infinite_prime_subset_zero_relDensity_no_three_ap`).

## Main declarations

* `Nat.primeUpperRelativeDensity`, `Nat.primeUpperRelativeDensity_def`,
  `Nat.prefixCardIcc_inter_prime_le_primeCounting`, `Nat.primeRatio_nonneg`,
  `Nat.primeRatio_le_one`, `Nat.isBoundedUnder_primeRatio`, `Nat.isCoboundedUnder_primeRatio`,
  `Nat.primeUpperRelativeDensity_nonneg`, `Nat.primeUpperRelativeDensity_le_one`,
  `Nat.primeUpperRelativeDensity_empty`, `Nat.primeUpperRelativeDensity_primes`,
  `Nat.primeUpperRelativeDensity_mono`, `Nat.primeUpperRelativeDensity_eq_zero_of_finite`,
  `Nat.primeUpperRelativeDensity_diff_finite`,
  `Nat.infinite_inter_primes_of_primeUpperRelativeDensity_pos`,
  `Nat.primeUpperRelativeDensity_primes_ge`.
* `Nat.prime_dvd_step_of_prime_arithProg`.
* `Nat.green_tao_relative_szemeredi`, `Nat.green_tao_theorem`,
  `Nat.exists_prime_arithProg_ge_of_pos`, `Nat.exists_prime_arithProg_ge`,
  `Nat.infinite_prime_arithProg_starts`, `Nat.exists_prime_arithProg_dvd_step`.
* `Nat.green_tao_relative_szemeredi_one`, `Nat.green_tao_relative_szemeredi_two`,
  `Nat.exists_prime_arithProg_three`, `Nat.exists_prime_arithProg_four`,
  `Nat.exists_prime_arithProg_five`, `Nat.exists_prime_arithProg_six`,
  `Nat.not_forall_prime_arithProg`, `Nat.sparsePrime`, `Nat.prime_sparsePrime`,
  `Nat.two_mul_sparsePrime_lt_succ`, `Nat.strictMono_sparsePrime`,
  `Nat.infinite_range_sparsePrime`, `Nat.threeAPFree_range_sparsePrime`,
  `Nat.not_exists_arithProg_range_sparsePrime`,
  `Nat.primeUpperRelativeDensity_range_sparsePrime`,
  `Nat.exists_infinite_prime_subset_zero_relDensity_no_three_ap`.
-/

public section

namespace Nat

/-! ### Section 1: Relative Upper Density in the Primes -/

section PrimeRelativeDensity

/-- The relative upper density of $A \subseteq \mathbb{N}$ in the prime numbers:
$\overline{d}_{\mathbb{P}}(A) = \limsup_{N \to \infty} |A \cap \mathbb{P} \cap \{1, \dots, N\}|
/ \pi(N)$. -/
noncomputable def primeUpperRelativeDensity (A : Set ℕ) : ℝ :=
  Filter.limsup
    (fun N : ℕ ↦
      (Dynamics.prefixCardIcc (A ∩ {p | Nat.Prime p}) N : ℝ) / (Nat.primeCounting N : ℝ))
    Filter.atTop

/-- Unfolding equation expressing `primeUpperRelativeDensity A` as the `Filter.limsup` of
`(Dynamics.prefixCardIcc (A ∩ {p | Nat.Prime p}) N : ℝ) / (Nat.primeCounting N : ℝ)` along
`Filter.atTop`. -/
theorem primeUpperRelativeDensity_def (A : Set ℕ) :
    primeUpperRelativeDensity A =
      Filter.limsup
        (fun N : ℕ ↦
          (Dynamics.prefixCardIcc (A ∩ {p | Nat.Prime p}) N : ℝ) / (Nat.primeCounting N : ℝ))
        Filter.atTop := by
  rfl

private lemma prefixCardIcc_primes_eq_primeCounting (N : ℕ) :
    Dynamics.prefixCardIcc {p : ℕ | Nat.Prime p} N = Nat.primeCounting N := by
  classical
  rw [Dynamics.prefixCardIcc_eq_card_filter, ← Nat.primesLE_card_eq_primeCounting,
    Nat.primesLE_eq_filter_Icc_one]
  exact congrArg Finset.card (by ext p; simp)

/-- The number of primes in $A \cap \{1, \dots, N\}$ never exceeds the prime counting function
$\pi(N)$. -/
theorem prefixCardIcc_inter_prime_le_primeCounting (A : Set ℕ) (N : ℕ) :
    Dynamics.prefixCardIcc (A ∩ {p | Nat.Prime p}) N ≤ Nat.primeCounting N := by
  calc Dynamics.prefixCardIcc (A ∩ {p | Nat.Prime p}) N
      ≤ Dynamics.prefixCardIcc {p : ℕ | Nat.Prime p} N :=
        Dynamics.prefixCardIcc_mono Set.inter_subset_right N
    _ = Nat.primeCounting N := prefixCardIcc_primes_eq_primeCounting N

/-- Every relative prime prefix ratio $|A \cap \mathbb{P} \cap \{1, \dots, N\}| / \pi(N)$ is
nonnegative (including at $N \le 1$, where $\pi(N) = 0$ and $0 / 0 = 0$). -/
theorem primeRatio_nonneg (A : Set ℕ) (N : ℕ) :
    0 ≤ (Dynamics.prefixCardIcc (A ∩ {p | Nat.Prime p}) N : ℝ) /
      (Nat.primeCounting N : ℝ) := by
  positivity

/-- Every relative prime prefix ratio $|A \cap \mathbb{P} \cap \{1, \dots, N\}| / \pi(N)$ is at
most $1$ (including at $N \le 1$, where $\pi(N) = 0$ and $0 / 0 = 0 \le 1$). -/
theorem primeRatio_le_one (A : Set ℕ) (N : ℕ) :
    (Dynamics.prefixCardIcc (A ∩ {p | Nat.Prime p}) N : ℝ) /
      (Nat.primeCounting N : ℝ) ≤ 1 := by
  rcases eq_or_ne (Nat.primeCounting N) 0 with h0 | hne
  · simp [h0]
  · have hpos : (0 : ℝ) < (Nat.primeCounting N : ℝ) :=
      Nat.cast_pos.mpr (Nat.pos_of_ne_zero hne)
    rw [div_le_one hpos]
    exact Nat.cast_le.mpr (prefixCardIcc_inter_prime_le_primeCounting A N)

/-- Explicit upper-boundedness guard for `Filter.limsup` of the relative prime prefix ratio on
conditionally complete `ℝ`. -/
theorem isBoundedUnder_primeRatio (A : Set ℕ) :
    Filter.IsBoundedUnder (· ≤ ·) Filter.atTop
      (fun N : ℕ ↦
        (Dynamics.prefixCardIcc (A ∩ {p | Nat.Prime p}) N : ℝ) / (Nat.primeCounting N : ℝ)) :=
  Filter.isBoundedUnder_of ⟨1, primeRatio_le_one A⟩

/-- Explicit coboundedness guard for `Filter.limsup` of the relative prime prefix ratio on
conditionally complete `ℝ`. -/
theorem isCoboundedUnder_primeRatio (A : Set ℕ) :
    Filter.IsCoboundedUnder (· ≤ ·) Filter.atTop
      (fun N : ℕ ↦
        (Dynamics.prefixCardIcc (A ∩ {p | Nat.Prime p}) N : ℝ) / (Nat.primeCounting N : ℝ)) :=
  Filter.isCoboundedUnder_le_of_le Filter.atTop (primeRatio_nonneg A)

/-- Relative upper density in the primes is nonnegative for every $A \subseteq \mathbb{N}$. -/
theorem primeUpperRelativeDensity_nonneg (A : Set ℕ) : 0 ≤ primeUpperRelativeDensity A :=
  Filter.le_limsup_of_frequently_le (Filter.Frequently.of_forall (primeRatio_nonneg A))
    (isBoundedUnder_primeRatio A)

/-- Relative upper density in the primes is at most $1$ for every $A \subseteq \mathbb{N}$. -/
theorem primeUpperRelativeDensity_le_one (A : Set ℕ) : primeUpperRelativeDensity A ≤ 1 :=
  Filter.limsup_le_of_le (isCoboundedUnder_primeRatio A)
    (Filter.Eventually.of_forall (primeRatio_le_one A))

/-- The empty set has relative upper density $0$ in the primes. -/
@[simp]
theorem primeUpperRelativeDensity_empty : primeUpperRelativeDensity ∅ = 0 := by
  simp [primeUpperRelativeDensity_def]

/-- The full set of prime numbers has relative upper density $1$ in the primes. -/
@[simp]
theorem primeUpperRelativeDensity_primes :
    primeUpperRelativeDensity {p : ℕ | Nat.Prime p} = 1 := by
  rw [primeUpperRelativeDensity_def]
  have hev : ∀ᶠ N : ℕ in Filter.atTop,
      (Dynamics.prefixCardIcc ({p : ℕ | Nat.Prime p} ∩ {p | Nat.Prime p}) N : ℝ) /
        (Nat.primeCounting N : ℝ) = 1 := by
    refine (Filter.eventually_ge_atTop 2).mono fun N hN ↦ ?_
    rw [Set.inter_self, prefixCardIcc_primes_eq_primeCounting]
    have hne : Nat.primeCounting N ≠ 0 := by
      rw [ne_eq, Nat.primeCounting_eq_zero_iff]
      omega
    have hpos : (0 : ℝ) < (Nat.primeCounting N : ℝ) :=
      Nat.cast_pos.mpr (Nat.pos_of_ne_zero hne)
    exact div_self hpos.ne'
  rw [Filter.limsup_congr hev, Filter.limsup_const]

/-- Monotonicity of relative upper density in the primes under set inclusion. -/
theorem primeUpperRelativeDensity_mono {A B : Set ℕ} (h : A ⊆ B) :
    primeUpperRelativeDensity A ≤ primeUpperRelativeDensity B := by
  refine Filter.limsup_le_limsup (Filter.Eventually.of_forall fun N ↦ ?_)
    (isCoboundedUnder_primeRatio A) (isBoundedUnder_primeRatio B)
  exact div_le_div_of_nonneg_right
    (Nat.cast_le.mpr (Dynamics.prefixCardIcc_mono (Set.inter_subset_inter_left _ h) N))
    (Nat.cast_nonneg _)

/-- Any subset $A \subseteq \mathbb{N}$ containing only finitely many primes has relative upper
density $0$ in the primes. -/
theorem primeUpperRelativeDensity_eq_zero_of_finite {A : Set ℕ}
    (hA : (A ∩ {p | Nat.Prime p}).Finite) :
    primeUpperRelativeDensity A = 0 := by
  have hlim : Filter.Tendsto
      (fun N : ℕ ↦
        (Dynamics.prefixCardIcc (A ∩ {p | Nat.Prime p}) N : ℝ) / (Nat.primeCounting N : ℝ))
      Filter.atTop (nhds 0) := by
    refine squeeze_zero (primeRatio_nonneg A) (fun N ↦ ?_)
      ((tendsto_const_div_atTop_nhds_zero_nat ((A ∩ {p | Nat.Prime p}).ncard : ℝ)).comp
        Nat.tendsto_primeCounting)
    have hle : Dynamics.prefixCardIcc (A ∩ {p | Nat.Prime p}) N ≤
        (A ∩ {p | Nat.Prime p}).ncard := by
      classical
      rw [Dynamics.prefixCardIcc_eq_card_filter]
      have hsub : (Finset.Icc 1 N).filter (· ∈ A ∩ {p | Nat.Prime p}) ⊆ hA.toFinset := by
        intro k hk
        exact hA.mem_toFinset.mpr (Finset.mem_filter.mp hk).2
      exact (Finset.card_le_card hsub).trans_eq (Set.ncard_eq_toFinset_card _ hA).symm
    exact div_le_div_of_nonneg_right (Nat.cast_le.mpr hle) (Nat.cast_nonneg _)
  exact hlim.limsup_eq

private lemma limsup_le_of_eventually_sub_le {u v err : ℕ → ℝ}
    (hu_cobdd : Filter.IsCoboundedUnder (· ≤ ·) Filter.atTop u)
    (hv_bdd : Filter.IsBoundedUnder (· ≤ ·) Filter.atTop v)
    (herr : Filter.Tendsto err Filter.atTop (nhds 0))
    (hle : ∀ᶠ n : ℕ in Filter.atTop, u n - err n ≤ v n) :
    Filter.limsup u Filter.atTop ≤ Filter.limsup v Filter.atTop := by
  by_contra! hlt
  let ε : ℝ := (Filter.limsup u Filter.atTop - Filter.limsup v Filter.atTop) / 3
  have hε : 0 < ε := by dsimp only [ε]; linarith
  have hv_ev : ∀ᶠ n : ℕ in Filter.atTop, v n < Filter.limsup v Filter.atTop + ε :=
    Filter.eventually_lt_of_limsup_lt (by linarith) hv_bdd
  have herr_ev : ∀ᶠ n : ℕ in Filter.atTop, err n < ε :=
    herr.eventually (gt_mem_nhds hε)
  have hu_ev : ∀ᶠ n : ℕ in Filter.atTop, u n ≤ Filter.limsup v Filter.atTop + 2 * ε := by
    filter_upwards [hle, hv_ev, herr_ev] with n h1 h2 h3
    linarith
  have hsup_le : Filter.limsup u Filter.atTop ≤ Filter.limsup v Filter.atTop + 2 * ε :=
    Filter.limsup_le_of_le hu_cobdd hu_ev
  dsimp only [ε] at hsup_le
  linarith

/-- Removing a finite set $F \subseteq \mathbb{N}$ leaves relative upper density in the primes
unchanged. -/
theorem primeUpperRelativeDensity_diff_finite (A : Set ℕ) {F : Set ℕ} (hF : F.Finite) :
    primeUpperRelativeDensity (A \ F) = primeUpperRelativeDensity A := by
  refine le_antisymm (primeUpperRelativeDensity_mono Set.sdiff_subset) ?_
  rw [primeUpperRelativeDensity_def, primeUpperRelativeDensity_def]
  refine limsup_le_of_eventually_sub_le (isCoboundedUnder_primeRatio A)
    (isBoundedUnder_primeRatio (A \ F))
    ((tendsto_const_div_atTop_nhds_zero_nat (F.ncard : ℝ)).comp Nat.tendsto_primeCounting) ?_
  refine (Filter.eventually_ge_atTop 2).mono fun N hN ↦ ?_
  have hne : Nat.primeCounting N ≠ 0 := by
    rw [ne_eq, Nat.primeCounting_eq_zero_iff]
    omega
  have hpos : (0 : ℝ) < (Nat.primeCounting N : ℝ) :=
    Nat.cast_pos.mpr (Nat.pos_of_ne_zero hne)
  have hcard : Dynamics.prefixCardIcc (A ∩ {p | Nat.Prime p}) N ≤
      Dynamics.prefixCardIcc ((A \ F) ∩ {p | Nat.Prime p}) N + F.ncard := by
    classical
    rw [Dynamics.prefixCardIcc_eq_card_filter, Dynamics.prefixCardIcc_eq_card_filter]
    have hsub : (Finset.Icc 1 N).filter (· ∈ A ∩ {p | Nat.Prime p}) ⊆
        (Finset.Icc 1 N).filter (· ∈ (A \ F) ∩ {p | Nat.Prime p}) ∪ hF.toFinset := by
      intro k hk
      rw [Finset.mem_filter] at hk
      by_cases hkF : k ∈ F
      · exact Finset.mem_union_right _ (hF.mem_toFinset.mpr hkF)
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hk.1, ⟨hk.2.1, hkF⟩, hk.2.2⟩)
    calc ((Finset.Icc 1 N).filter (· ∈ A ∩ {p | Nat.Prime p})).card
        ≤ ((Finset.Icc 1 N).filter (· ∈ (A \ F) ∩ {p | Nat.Prime p}) ∪ hF.toFinset).card :=
          Finset.card_le_card hsub
      _ ≤ ((Finset.Icc 1 N).filter (· ∈ (A \ F) ∩ {p | Nat.Prime p})).card +
            hF.toFinset.card :=
          Finset.card_union_le _ _
      _ = ((Finset.Icc 1 N).filter (· ∈ (A \ F) ∩ {p | Nat.Prime p})).card + F.ncard := by
          rw [Set.ncard_eq_toFinset_card _ hF]
  dsimp only [Function.comp_def]
  rw [← sub_div, div_le_div_iff_of_pos_right hpos]
  have hreal : (Dynamics.prefixCardIcc (A ∩ {p | Nat.Prime p}) N : ℝ) ≤
      (Dynamics.prefixCardIcc ((A \ F) ∩ {p | Nat.Prime p}) N : ℝ) + (F.ncard : ℝ) := by
    exact_mod_cast hcard
  linarith

/-- Every subset $A \subseteq \mathbb{N}$ of positive relative upper density in the primes contains
infinitely many prime numbers. -/
theorem infinite_inter_primes_of_primeUpperRelativeDensity_pos {A : Set ℕ}
    (hA : 0 < primeUpperRelativeDensity A) :
    (A ∩ {p | Nat.Prime p}).Infinite :=
  fun hfin ↦ hA.ne' (primeUpperRelativeDensity_eq_zero_of_finite hfin)

/-- For every lower threshold $M \in \mathbb{N}$, the tail set $\{p \in \mathbb{P} : M \le p\}$
has relative upper density $1$ in the primes. -/
theorem primeUpperRelativeDensity_primes_ge (M : ℕ) :
    primeUpperRelativeDensity {p : ℕ | Nat.Prime p ∧ M ≤ p} = 1 := by
  have heq : {p : ℕ | Nat.Prime p ∧ M ≤ p} = {p : ℕ | Nat.Prime p} \ Set.Iio M := by
    ext p
    simp [not_lt]
  rw [heq, primeUpperRelativeDensity_diff_finite _ (Set.finite_Iio M),
    primeUpperRelativeDensity_primes]

/-- Modular obstruction for prime arithmetic progressions: if $a + i d$ is prime for every
$0 \le i < k$, and $p$ is a prime satisfying $p \le k$ and $p < a$, then $p \mid d$. -/
theorem prime_dvd_step_of_prime_arithProg {a d k p : ℕ}
    (hap : ∀ i < k, Nat.Prime (a + i * d)) (hp : Nat.Prime p) (hpk : p ≤ k) (hpa : p < a) :
    p ∣ d := by
  by_contra hndvd
  have hcop : Nat.Coprime p d := hp.coprime_iff_not_dvd.mpr hndvd
  let f : Fin p → Fin p := fun i ↦ ⟨(a + i.val * d) % p, Nat.mod_lt _ hp.pos⟩
  have hf : Function.Injective f := by
    intro i j hij
    have hmod : a + i.val * d ≡ a + j.val * d [MOD p] := by
      simpa [f, Nat.ModEq] using congrArg Fin.val hij
    have hmul : i.val * d ≡ j.val * d [MOD p] := Nat.ModEq.add_left_cancel' a hmod
    have hij_mod : i.val ≡ j.val [MOD p] := Nat.ModEq.cancel_right_of_coprime hcop hmul
    apply Fin.ext
    rw [Nat.ModEq, Nat.mod_eq_of_lt i.isLt, Nat.mod_eq_of_lt j.isLt] at hij_mod
    exact hij_mod
  obtain ⟨i, hi⟩ := Finite.injective_iff_surjective.mp hf ⟨0, hp.pos⟩
  have hdvd : p ∣ a + i.val * d := Nat.dvd_of_mod_eq_zero (by simpa [f] using congrArg Fin.val hi)
  have hprime : Nat.Prime (a + i.val * d) := hap i.val (lt_of_lt_of_le i.isLt hpk)
  have heq : p = a + i.val * d := (Nat.prime_dvd_prime_iff_eq hp hprime).mp hdvd
  omega

end PrimeRelativeDensity

/-! ### Section 2: Green–Tao Relative Szemerédi Theorem and Corollaries -/

section GreenTaoTheorem

/-- **Green–Tao relative Szemerédi theorem in the primes**: every subset $A \subseteq \mathbb{N}$
of positive relative upper density in the primes contains arithmetic progressions of every finite
length $k \in \mathbb{N}$ with positive common difference (Green and Tao, *Ann. of Math.* (2)
**167** (2008), 481–547). -/
theorem green_tao_relative_szemeredi
    {A : Set ℕ} (hA : 0 < primeUpperRelativeDensity A) (k : ℕ) :
    ∃ a d : ℕ, 0 < d ∧ ∀ i < k, a + i * d ∈ A ∧ Nat.Prime (a + i * d) := by
  rcases lt_or_ge k 3 with hk3 | hk3
  · interval_cases k
    · exact ⟨0, 1, zero_lt_one, fun i hi ↦ (Nat.not_lt_zero i hi).elim⟩
    · have hinf := infinite_inter_primes_of_primeUpperRelativeDensity_pos hA
      obtain ⟨a, haA, haP⟩ := hinf.nonempty
      exact ⟨a, 1, zero_lt_one, fun i hi ↦ by
        obtain rfl := Nat.lt_one_iff.mp hi
        simpa using And.intro haA haP⟩
    · have hinf := infinite_inter_primes_of_primeUpperRelativeDensity_pos hA
      obtain ⟨a, haA, haP⟩ := hinf.nonempty
      obtain ⟨b, ⟨hbA, hbP⟩, hab⟩ := hinf.exists_gt a
      refine ⟨a, b - a, Nat.sub_pos_of_lt hab, fun i hi ↦ ?_⟩
      interval_cases i
      · simpa using And.intro haA haP
      · rw [show a + 1 * (b - a) = b by omega]
        exact ⟨hbA, hbP⟩
  · let α : ℝ := primeUpperRelativeDensity A / 2
    have hα : 0 < α := half_pos hA
    have hlt : α < Filter.limsup
        (fun N : ℕ ↦
          (Dynamics.prefixCardIcc (A ∩ {p | Nat.Prime p}) N : ℝ) /
            (Nat.primeCounting N : ℝ))
        Filter.atTop := by
      rw [← primeUpperRelativeDensity_def]
      exact half_lt_self hA
    have hfreq := Filter.frequently_lt_of_lt_limsup (isCoboundedUnder_primeRatio A) hlt
    rw [Filter.frequently_atTop] at hfreq
    refine Dynamics.exists_prime_arithProg_of_frequently_dense hα (fun X₀ ↦ ?_) hk3
    obtain ⟨X, hX_ge, hX_lt⟩ := hfreq (max X₀ 2)
    have hne : Nat.primeCounting X ≠ 0 := by
      rw [ne_eq, Nat.primeCounting_eq_zero_iff]
      omega
    have hpos : (0 : ℝ) < (Nat.primeCounting X : ℝ) :=
      Nat.cast_pos.mpr (Nat.pos_of_ne_zero hne)
    exact ⟨X, le_trans (le_max_left X₀ 2) hX_ge, ((lt_div_iff₀ hpos).mp hX_lt).le⟩

/-- **Green–Tao theorem**: the prime numbers contain arithmetic progressions of every finite
length $k \in \mathbb{N}$ with positive common difference. -/
theorem green_tao_theorem (k : ℕ) :
    ∃ a d : ℕ, 0 < d ∧ ∀ i < k, Nat.Prime (a + i * d) := by
  have hpos : 0 < primeUpperRelativeDensity {p : ℕ | Nat.Prime p} := by
    rw [primeUpperRelativeDensity_primes]
    exact zero_lt_one
  obtain ⟨a, d, hd, hap⟩ := green_tao_relative_szemeredi hpos k
  exact ⟨a, d, hd, fun i hi ↦ (hap i hi).2⟩

/-- Every subset $A \subseteq \mathbb{N}$ of positive relative upper density in the primes contains
$k$-term prime arithmetic progressions starting at or above any prescribed threshold $M \in
\mathbb{N}$. -/
theorem exists_prime_arithProg_ge_of_pos {A : Set ℕ} (hA : 0 < primeUpperRelativeDensity A)
    (k M : ℕ) :
    ∃ a d : ℕ, M ≤ a ∧ 0 < d ∧ ∀ i < k, a + i * d ∈ A ∧ Nat.Prime (a + i * d) := by
  have hpos : 0 < primeUpperRelativeDensity (A \ Set.Iio M) := by
    rwa [primeUpperRelativeDensity_diff_finite A (Set.finite_Iio M)]
  obtain ⟨a, d, hd, hap⟩ := green_tao_relative_szemeredi hpos (k + 1)
  have ha0 : a ∈ A \ Set.Iio M := by
    simpa using (hap 0 (Nat.zero_lt_succ k)).1
  have hMa : M ≤ a := not_lt.mp ha0.2
  refine ⟨a, d, hMa, hd, fun i hi ↦ ?_⟩
  have hmem := hap i (Nat.lt_succ_of_lt hi)
  exact ⟨hmem.1.1, hmem.2⟩

/-- For every length $k \in \mathbb{N}$ and threshold $M \in \mathbb{N}$, there exists a $k$-term
arithmetic progression of primes with initial term $a \ge M$ and positive common difference. -/
theorem exists_prime_arithProg_ge (k M : ℕ) :
    ∃ a d : ℕ, M ≤ a ∧ 0 < d ∧ ∀ i < k, Nat.Prime (a + i * d) := by
  have hpos : 0 < primeUpperRelativeDensity {p : ℕ | Nat.Prime p} := by
    rw [primeUpperRelativeDensity_primes]
    exact zero_lt_one
  obtain ⟨a, d, hMa, hd, hap⟩ := exists_prime_arithProg_ge_of_pos hpos k M
  exact ⟨a, d, hMa, hd, fun i hi ↦ (hap i hi).2⟩

/-- For every finite length $k \in \mathbb{N}$, infinitely many initial terms $a \in \mathbb{N}$
begin a $k$-term arithmetic progression of primes with positive common difference. -/
theorem infinite_prime_arithProg_starts (k : ℕ) :
    {a : ℕ | ∃ d : ℕ, 0 < d ∧ ∀ i < k, Nat.Prime (a + i * d)}.Infinite := by
  refine Set.infinite_of_forall_exists_gt fun M ↦ ?_
  obtain ⟨a, d, hMa, hd, hap⟩ := exists_prime_arithProg_ge k (M + 1)
  exact ⟨a, ⟨d, hd, hap⟩, by omega⟩

/-- For every $k \in \mathbb{N}$, there exists a $k$-term arithmetic progression of primes whose
positive common difference $d$ is divisible by every prime $p \le k$. -/
theorem exists_prime_arithProg_dvd_step (k : ℕ) :
    ∃ a d : ℕ, 0 < d ∧ (∀ p : ℕ, Nat.Prime p → p ≤ k → p ∣ d) ∧
      ∀ i < k, Nat.Prime (a + i * d) := by
  obtain ⟨a, d, hka, hd, hap⟩ := exists_prime_arithProg_ge k (k + 1)
  refine ⟨a, d, hd, fun p hp hpk ↦ ?_, hap⟩
  exact prime_dvd_step_of_prime_arithProg hap hp hpk (by omega)

end GreenTaoTheorem

/-! ### Section 3: Base Cases (under standard Lean axioms) and Hypothesis-Sharpness Counterexamples
-/

section BaseCasesAndSharpness

/-- Base case (under standard Lean axioms) $k = 1$ of the Green–Tao relative Szemerédi theorem:
  every
subset
$A \subseteq \mathbb{N}$ of positive relative upper density in the primes contains a $1$-term
prime arithmetic progression with positive step. -/
theorem green_tao_relative_szemeredi_one {A : Set ℕ} (hA : 0 < primeUpperRelativeDensity A) :
    ∃ a d : ℕ, 0 < d ∧ ∀ i < 1, a + i * d ∈ A ∧ Nat.Prime (a + i * d) := by
  obtain ⟨a, haA, haP⟩ := (infinite_inter_primes_of_primeUpperRelativeDensity_pos hA).nonempty
  refine ⟨a, 1, zero_lt_one, fun i hi ↦ ?_⟩
  have hi0 : i = 0 := Nat.lt_one_iff.mp hi
  simpa [hi0] using And.intro haA haP

/-- Base case (under standard Lean axioms) $k = 2$ of the Green–Tao relative Szemerédi theorem:
  every
subset
$A \subseteq \mathbb{N}$ of positive relative upper density in the primes contains a $2$-term
prime arithmetic progression with positive step. -/
theorem green_tao_relative_szemeredi_two {A : Set ℕ} (hA : 0 < primeUpperRelativeDensity A) :
    ∃ a d : ℕ, 0 < d ∧ ∀ i < 2, a + i * d ∈ A ∧ Nat.Prime (a + i * d) := by
  have hinf := infinite_inter_primes_of_primeUpperRelativeDensity_pos hA
  obtain ⟨a, haA, haP⟩ := hinf.nonempty
  obtain ⟨b, ⟨hbA, hbP⟩, hab⟩ := hinf.exists_gt a
  refine ⟨a, b - a, Nat.sub_pos_of_lt hab, fun i hi ↦ ?_⟩
  interval_cases i
  · simpa using And.intro haA haP
  · have hsum : a + 1 * (b - a) = b := by omega
    rw [hsum]
    exact ⟨hbA, hbP⟩

/-- Under standard Lean axioms, witness of a $3$-term prime arithmetic progression ($3, 5, 7$). -/
theorem exists_prime_arithProg_three :
    ∃ a d : ℕ, 0 < d ∧ ∀ i < 3, Nat.Prime (a + i * d) := by
  refine ⟨3, 2, by norm_num, fun i hi ↦ ?_⟩
  interval_cases i <;> norm_num

/-- Under standard Lean axioms, witness of a $4$-term prime arithmetic progression ($5, 11, 17,
23$). -/
theorem exists_prime_arithProg_four :
    ∃ a d : ℕ, 0 < d ∧ ∀ i < 4, Nat.Prime (a + i * d) := by
  refine ⟨5, 6, by norm_num, fun i hi ↦ ?_⟩
  interval_cases i <;> norm_num

/-- Under standard Lean axioms, witness of a $5$-term prime arithmetic progression ($5, 11, 17,
23, 29$). -/
theorem exists_prime_arithProg_five :
    ∃ a d : ℕ, 0 < d ∧ ∀ i < 5, Nat.Prime (a + i * d) := by
  refine ⟨5, 6, by norm_num, fun i hi ↦ ?_⟩
  interval_cases i <;> norm_num

/-- Under standard Lean axioms, witness of a $6$-term prime arithmetic progression ($7, 37, 67,
97, 127, 157$). -/
theorem exists_prime_arithProg_six :
    ∃ a d : ℕ, 0 < d ∧ ∀ i < 6, Nat.Prime (a + i * d) := by
  refine ⟨7, 30, by norm_num, fun i hi ↦ ?_⟩
  interval_cases i <;> norm_num

/-- Sharpness of finite progression length: no nonconstant infinite arithmetic progression
$(a + i d)_{i \in \mathbb{N}}$ with $d > 0$ consists entirely of prime numbers. -/
theorem not_forall_prime_arithProg (a d : ℕ) (hd : 0 < d) :
    ¬ ∀ i : ℕ, Nat.Prime (a + i * d) := by
  intro hap
  have ha : Nat.Prime a := by simpa using hap 0
  have hcomp : Nat.Prime (a * (1 + d)) := by
    have heq : a + a * d = a * (1 + d) := by ring
    rw [← heq]
    exact hap a
  exact Nat.not_prime_mul ha.ne_one (by omega) hcomp

/-- A rapidly growing lacunary sequence of primes: $q_0 = 2$ and
$q_{n+1} = \max(\text{least prime} \ge 2 q_n + 1,\; p_{(n+1)^2})$, simultaneously exceeding
$2 q_n$ (preventing $3$-term arithmetic progressions) and the $(n+1)^2$-th prime (forcing relative
upper density $0$ in the primes). -/
noncomputable def sparsePrime : ℕ → ℕ
  | 0 => 2
  | n + 1 =>
    max (Nat.find (Nat.exists_infinite_primes (2 * sparsePrime n + 1)))
      (Nat.nth Nat.Prime ((n + 1) ^ 2))

/-- Base value `sparsePrime 0 = 2`. -/
@[simp, grind =]
theorem sparsePrime_zero : sparsePrime 0 = 2 := by
  rfl

/-- Recursion equation for `sparsePrime (n + 1)`. -/
theorem sparsePrime_succ (n : ℕ) :
    sparsePrime (n + 1) =
      max (Nat.find (Nat.exists_infinite_primes (2 * sparsePrime n + 1)))
        (Nat.nth Nat.Prime ((n + 1) ^ 2)) := by
  rfl

/-- Every value `sparsePrime n` is a prime number. -/
theorem prime_sparsePrime (n : ℕ) : Nat.Prime (sparsePrime n) := by
  cases n with
  | zero => exact Nat.prime_two
  | succ n =>
    rw [sparsePrime_succ]
    rcases max_choice
      (Nat.find (Nat.exists_infinite_primes (2 * sparsePrime n + 1)))
      (Nat.nth Nat.Prime ((n + 1) ^ 2)) with h | h
    · rw [h]
      exact (Nat.find_spec (Nat.exists_infinite_primes (2 * sparsePrime n + 1))).2
    · rw [h]
      exact Nat.prime_nth_prime ((n + 1) ^ 2)

/-- Lacunary doubling bound: $2 \cdot \mathrm{sparsePrime}(n) < \mathrm{sparsePrime}(n + 1)$ for
every $n \in \mathbb{N}$. -/
theorem two_mul_sparsePrime_lt_succ (n : ℕ) : 2 * sparsePrime n < sparsePrime (n + 1) := by
  rw [sparsePrime_succ]
  have hge : 2 * sparsePrime n + 1 ≤
      Nat.find (Nat.exists_infinite_primes (2 * sparsePrime n + 1)) :=
    (Nat.find_spec (Nat.exists_infinite_primes (2 * sparsePrime n + 1))).1
  exact lt_of_lt_of_le (Nat.lt_succ_self _) (hge.trans (le_max_left _ _))

/-- The lacunary prime sequence `sparsePrime` is strictly increasing. -/
theorem strictMono_sparsePrime : StrictMono sparsePrime := by
  refine strictMono_nat_of_lt_succ fun n ↦ ?_
  have h2 := two_mul_sparsePrime_lt_succ n
  omega

/-- The range of `sparsePrime` is an infinite subset of $\mathbb{N}$. -/
theorem infinite_range_sparsePrime : (Set.range sparsePrime).Infinite :=
  Set.infinite_range_of_injective strictMono_sparsePrime.injective

/-- The lacunary prime set `Set.range sparsePrime` contains no nontrivial $3$-term arithmetic
progression. -/
theorem threeAPFree_range_sparsePrime : ThreeAPFree (Set.range sparsePrime) := by
  rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ _ ⟨k, rfl⟩ h
  have hij : i ≤ j := by
    by_contra hlt
    have hsucc : j + 1 ≤ i := not_le.mp hlt
    have h1 : 2 * sparsePrime j < sparsePrime (j + 1) := two_mul_sparsePrime_lt_succ j
    have h2 : sparsePrime (j + 1) ≤ sparsePrime i := strictMono_sparsePrime.monotone hsucc
    omega
  have hkj : k ≤ j := by
    by_contra hlt
    have hsucc : j + 1 ≤ k := not_le.mp hlt
    have h1 : 2 * sparsePrime j < sparsePrime (j + 1) := two_mul_sparsePrime_lt_succ j
    have h2 : sparsePrime (j + 1) ≤ sparsePrime k := strictMono_sparsePrime.monotone hsucc
    omega
  have hi : sparsePrime i ≤ sparsePrime j := strictMono_sparsePrime.monotone hij
  have hk : sparsePrime k ≤ sparsePrime j := strictMono_sparsePrime.monotone hkj
  omega

/-- For every length $k \ge 3$, `Set.range sparsePrime` contains no $k$-term arithmetic progression
with positive common difference. -/
theorem not_exists_arithProg_range_sparsePrime {k : ℕ} (hk : 3 ≤ k) :
    ¬ ∃ a d : ℕ, 0 < d ∧ ∀ i < k, a + i * d ∈ Set.range sparsePrime := by
  rintro ⟨a, d, hd, hap⟩
  have h0 : a ∈ Set.range sparsePrime := by simpa using hap 0 (by omega)
  have h1 : a + d ∈ Set.range sparsePrime := by simpa using hap 1 (by omega)
  have h2 : a + 2 * d ∈ Set.range sparsePrime := hap 2 (by omega)
  have heq : a = a + d := threeAPFree_range_sparsePrime h0 h1 h2 (by omega)
  omega

private lemma nth_prime_sq_le_sparsePrime (n : ℕ) :
    Nat.nth Nat.Prime (n ^ 2) ≤ sparsePrime n := by
  cases n with
  | zero =>
    simp [Nat.nth_prime_zero_eq_two]
  | succ n =>
    rw [sparsePrime_succ]
    exact le_max_right _ _

private lemma prefixCardIcc_range_sparsePrime_le (N : ℕ) :
    Dynamics.prefixCardIcc (Set.range sparsePrime ∩ {p | Nat.Prime p}) N ≤
      Nat.sqrt (Nat.primeCounting N) + 1 := by
  classical
  rw [Dynamics.prefixCardIcc_eq_card_filter]
  let m : ℕ := Nat.sqrt (Nat.primeCounting N) + 1
  have hsub :
      (Finset.Icc 1 N).filter (· ∈ Set.range sparsePrime ∩ {p | Nat.Prime p}) ⊆
        (Finset.range m).image sparsePrime := by
    intro x hx
    rw [Finset.mem_filter, Finset.mem_Icc] at hx
    rcases hx.2.1 with ⟨j, rfl⟩
    refine Finset.mem_image.mpr ⟨j, Finset.mem_range.mpr ?_, rfl⟩
    have hj_sq : j ^ 2 ≤ Nat.primeCounting N := by
      calc j ^ 2 = Nat.primeCounting' (Nat.nth Nat.Prime (j ^ 2)) :=
            (Nat.primeCounting'_nth_eq (j ^ 2)).symm
        _ ≤ Nat.primeCounting' (Nat.nth Nat.Prime (j ^ 2) + 1) :=
            Nat.monotone_primeCounting' (Nat.le_succ _)
        _ = Nat.primeCounting (Nat.nth Nat.Prime (j ^ 2)) := rfl
        _ ≤ Nat.primeCounting (sparsePrime j) :=
            Nat.monotone_primeCounting (nth_prime_sq_le_sparsePrime j)
        _ ≤ Nat.primeCounting N := Nat.monotone_primeCounting hx.1.2
    have hle : j ≤ Nat.sqrt (Nat.primeCounting N) :=
      Nat.le_sqrt.mpr (by simpa [sq] using hj_sq)
    omega
  calc ((Finset.Icc 1 N).filter (· ∈ Set.range sparsePrime ∩ {p | Nat.Prime p})).card
      ≤ ((Finset.range m).image sparsePrime).card := Finset.card_le_card hsub
    _ ≤ (Finset.range m).card := Finset.card_image_le
    _ = m := Finset.card_range m

/-- The lacunary prime set `Set.range sparsePrime` has relative upper density $0$ in the primes. -/
theorem primeUpperRelativeDensity_range_sparsePrime :
    primeUpperRelativeDensity (Set.range sparsePrime) = 0 := by
  have hsqrt_atTop :
      Filter.Tendsto (fun N : ℕ ↦ Nat.sqrt (Nat.primeCounting N))
        Filter.atTop Filter.atTop := by
    refine Filter.tendsto_atTop.mpr fun B ↦ ?_
    refine (Filter.tendsto_atTop.mp Nat.tendsto_primeCounting (B * B)).mono fun N hN ↦ ?_
    exact Nat.le_sqrt.mpr hN
  have hlim : Filter.Tendsto
      (fun N : ℕ ↦
        (Dynamics.prefixCardIcc (Set.range sparsePrime ∩ {p | Nat.Prime p}) N : ℝ) /
          (Nat.primeCounting N : ℝ))
      Filter.atTop (nhds 0) := by
    refine squeeze_zero (primeRatio_nonneg (Set.range sparsePrime)) (fun N ↦ ?_)
      ((tendsto_const_div_atTop_nhds_zero_nat (2 : ℝ)).comp hsqrt_atTop)
    dsimp only [Function.comp_def]
    rcases eq_or_ne (Nat.primeCounting N) 0 with h0 | hne
    · simp [h0]
    · set s : ℕ := Nat.sqrt (Nat.primeCounting N)
      have hs_pos : 1 ≤ s := Nat.le_sqrt.mpr (by omega)
      have hs_real_pos : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr (by omega)
      have hs_sq : (s : ℝ) * (s : ℝ) ≤ (Nat.primeCounting N : ℝ) := by
        exact_mod_cast Nat.sqrt_le (Nat.primeCounting N)
      have hcard :
          (Dynamics.prefixCardIcc (Set.range sparsePrime ∩ {p | Nat.Prime p}) N : ℝ) ≤
            (s : ℝ) + 1 := by
        exact_mod_cast prefixCardIcc_range_sparsePrime_le N
      have hs_one : (s : ℝ) + 1 ≤ 2 * (s : ℝ) := by
        have h1 : (1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs_pos
        linarith
      calc (Dynamics.prefixCardIcc (Set.range sparsePrime ∩ {p | Nat.Prime p}) N : ℝ) /
              (Nat.primeCounting N : ℝ)
          ≤ ((s : ℝ) + 1) / (Nat.primeCounting N : ℝ) :=
            div_le_div_of_nonneg_right hcard (Nat.cast_nonneg _)
        _ ≤ (2 * (s : ℝ)) / (Nat.primeCounting N : ℝ) :=
            div_le_div_of_nonneg_right hs_one (Nat.cast_nonneg _)
        _ ≤ (2 * (s : ℝ)) / ((s : ℝ) * (s : ℝ)) :=
            div_le_div_of_nonneg_left (by positivity) (by positivity) hs_sq
        _ = 2 / (s : ℝ) := by field_simp
  exact hlim.limsup_eq

/-- Sharpness of the positive relative upper density hypothesis in `green_tao_relative_szemeredi`:
there exists an infinite subset of the primes with relative upper density $0$ that is `ThreeAPFree`
and hence contains no arithmetic progression of length $k \ge 3$ with positive common
difference. -/
theorem exists_infinite_prime_subset_zero_relDensity_no_three_ap :
    ∃ A : Set ℕ, A.Infinite ∧ (∀ p ∈ A, Nat.Prime p) ∧
      primeUpperRelativeDensity A = 0 ∧ ThreeAPFree A ∧
      ∀ k : ℕ, 3 ≤ k → ¬ ∃ a d : ℕ, 0 < d ∧ ∀ i < k, a + i * d ∈ A :=
  ⟨Set.range sparsePrime, infinite_range_sparsePrime,
    fun _ ⟨n, hn⟩ ↦ hn ▸ prime_sparsePrime n,
    primeUpperRelativeDensity_range_sparsePrime, threeAPFree_range_sparsePrime,
    fun _ hk ↦ not_exists_arithProg_range_sparsePrime hk⟩

end BaseCasesAndSharpness

end Nat
