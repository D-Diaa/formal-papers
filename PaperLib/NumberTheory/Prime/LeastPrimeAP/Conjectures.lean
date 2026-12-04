module

public import PaperLib.NumberTheory.Prime.LeastPrimeAP.Defs
public import PaperLib.Probability.Exchangeability.AsymptoticDensity
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Nat.Totient

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Classical Conjectures on Least Primes in Arithmetic Progressions

This module formalizes the canonical open conjectures on Linnik's extremal least prime function
`PaperLib.Nat.maxLeastPrimeAP` ($P(n) = \max_{\gcd(a, n) = 1} p(n, a)$), together with
unconditional implications, asymptotic-density equivalences, small-modulus base cases, and
threshold sharpness witnesses proved under standard Lean axioms.

## Main definitions

- `PaperLib.Nat.KanoldLeastPrimeConjecture`: Kanold's quadratic bound $P(n) < n^2$ for all
  $n \ge 2$.
- `PaperLib.Nat.HeathBrownLeastPrimeConjecture`: Heath-Brown's logarithmic-squared bound
  $P(n) \le C n (\log n)^2$ for all $n \ge 2$.
- `PaperLib.Nat.WagstaffLeastPrimeBigOConjecture`: the uniform Wagstaff big-$O$ bound
  $P(n) \le C \varphi(n) \log n \log \varphi(n)$ for all $n \ge 3$.
- `PaperLib.Nat.WagstaffLeastPrimeConjecture`: Wagstaff's heuristic asymptotic
  $P(n) / (\varphi(n) \log n \log \varphi(n)) \to 1$ along a subset $S \subseteq \mathbb{N}$ of
  asymptotic natural density $1$.

## Main results

- `PaperLib.Nat.kanoldLeastPrimeConjecture_def`, `PaperLib.Nat.kanoldLeastPrimeConjecture_iff`,
  `PaperLib.Nat.heathBrownLeastPrimeConjecture_def`,
  `PaperLib.Nat.heathBrownLeastPrimeConjecture_iff`,
  `PaperLib.Nat.wagstaffLeastPrimeBigOConjecture_def`,
  `PaperLib.Nat.wagstaffLeastPrimeBigOConjecture_iff`,
  `PaperLib.Nat.wagstaffLeastPrimeConjecture_def`, `PaperLib.Nat.wagstaffLeastPrimeConjecture_iff`:
  definitional and unfolding characterizations of the four conjecture predicates.
- `PaperLib.Nat.wagstaffLeastPrimeConjecture_iff_forall_delta_hasAsymptoticDensity`: equivalence
  between `PaperLib.Nat.WagstaffLeastPrimeConjecture` and density-$1$ concentration within $\delta$
  of $1$ for every $\delta > 0$.
- `PaperLib.Nat.WagstaffLeastPrimeBigOConjecture.heathBrownLeastPrimeConjecture`,
  `PaperLib.Nat.HeathBrownLeastPrimeConjecture.forall_eventually_lt_rpow`: conditional implications
  from the uniform Wagstaff bound to Heath-Brown's conjecture, and from Heath-Brown's conjecture
  to $P(n) < n^A$ eventually for every $A > 1$.
- `PaperLib.Nat.KanoldLeastPrimeConjecture.base_cases`,
  `PaperLib.Nat.not_maxLeastPrimeAP_one_lt_one_sq`, `PaperLib.Nat.not_heathBrown_bound_at_one`,
  `PaperLib.Nat.not_wagstaff_bound_at_two`: unconditional concrete verifications of Kanold's
  inequality for $2 \le n \le 6$ and sharpness witnesses showing the modulus lower bounds $n \ge 2$
  and $n \ge 3$ are tight.

## References

- H.-J. Kanold, *Über Primzahlen in arithmetischen Folgen. II*, Math. Ann. **156** (1964),
  393–395, DOI: `10.1007/bf02028246`.
- D. R. Heath-Brown, *Almost-primes in arithmetic progressions and short intervals*, Math. Proc.
  Cambridge Philos. Soc. **83** (1978), 357–375, DOI: `10.1017/s0305004100054657`.
- S. S. Wagstaff, Jr., *Greatest of the least primes in arithmetic progressions having a given
  modulus*, Math. Comp. **33** (1979), no. 147, 1073–1080, DOI: `10.1090/s0025-5718-1979-0528061-7`.
- D. R. Heath-Brown, *Zero-free regions for Dirichlet $L$-functions, and the least prime in an
  arithmetic progression*, Proc. London Math. Soc. (3) **64** (1992), 265–338,
  DOI: `10.1112/plms/s3-64.2.265`.
-/

public section

open Filter ProbabilityTheory
open scoped Topology

namespace PaperLib.Nat

/-! ### Open Conjecture Predicates -/

/-- **Kanold's conjecture on least primes in arithmetic progressions**: for every modulus
$n \ge 2$, the maximum least prime satisfies $P(n) < n^2$.

See Hans-Joachim Kanold (1964), *Über Primzahlen in arithmetischen Folgen. II*,
Math. Ann. **156**, 393–395, DOI: `10.1007/bf02028246`. -/
def KanoldLeastPrimeConjecture : Prop :=
  ∀ n : ℕ, 2 ≤ n → (maxLeastPrimeAP n : ℝ) < (n : ℝ) ^ (2 : ℝ)

/-- Definitional equality for `PaperLib.Nat.KanoldLeastPrimeConjecture`. -/
lemma kanoldLeastPrimeConjecture_def :
    KanoldLeastPrimeConjecture =
      (∀ n : ℕ, 2 ≤ n → (maxLeastPrimeAP n : ℝ) < (n : ℝ) ^ (2 : ℝ)) := by
  rfl

/-- Unfolding characterization of `PaperLib.Nat.KanoldLeastPrimeConjecture`. -/
theorem kanoldLeastPrimeConjecture_iff :
    KanoldLeastPrimeConjecture ↔
      ∀ n : ℕ, 2 ≤ n → (maxLeastPrimeAP n : ℝ) < (n : ℝ) ^ (2 : ℝ) := by
  exact Iff.rfl

/-- **Heath-Brown's conjecture on Linnik's constant**: there exists a constant $C > 0$ such that
for every modulus $n \ge 2$, $P(n) \le C \, n (\log n)^2$.

See D. R. Heath-Brown (1978), *Almost-primes in arithmetic progressions and short intervals*,
Math. Proc. Cambridge Philos. Soc. **83**, 357–375, and D. R. Heath-Brown (1992),
*Zero-free regions for Dirichlet $L$-functions, and the least prime in an arithmetic progression*,
Proc. London Math. Soc. (3) **64**, 265–338. -/
def HeathBrownLeastPrimeConjecture : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 2 ≤ n →
    (maxLeastPrimeAP n : ℝ) ≤ C * (n : ℝ) * (Real.log n) ^ 2

/-- Definitional equality for `PaperLib.Nat.HeathBrownLeastPrimeConjecture`. -/
lemma heathBrownLeastPrimeConjecture_def :
    HeathBrownLeastPrimeConjecture =
      (∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 2 ≤ n →
        (maxLeastPrimeAP n : ℝ) ≤ C * (n : ℝ) * (Real.log n) ^ 2) := by
  rfl

/-- Unfolding characterization of `PaperLib.Nat.HeathBrownLeastPrimeConjecture`. -/
theorem heathBrownLeastPrimeConjecture_iff :
    HeathBrownLeastPrimeConjecture ↔
      ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 2 ≤ n →
        (maxLeastPrimeAP n : ℝ) ≤ C * (n : ℝ) * (Real.log n) ^ 2 := by
  exact Iff.rfl

/-- **Wagstaff's uniform big-$O$ conjecture on least primes in arithmetic progressions**: there
exists $C > 0$ such that for all moduli $n \ge 3$,
$P(n) \le C \, \varphi(n) \log n \log \varphi(n)$.

See Samuel S. Wagstaff, Jr. (1979), *Greatest of the least primes in arithmetic progressions having
a given modulus*, Math. Comp. **33**(147), 1073–1080. -/
def WagstaffLeastPrimeBigOConjecture : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 3 ≤ n →
    (maxLeastPrimeAP n : ℝ) ≤ C * (n.totient : ℝ) * Real.log n * Real.log n.totient

/-- Definitional equality for `PaperLib.Nat.WagstaffLeastPrimeBigOConjecture`. -/
lemma wagstaffLeastPrimeBigOConjecture_def :
    WagstaffLeastPrimeBigOConjecture =
      (∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 3 ≤ n →
        (maxLeastPrimeAP n : ℝ) ≤ C * (n.totient : ℝ) * Real.log n * Real.log n.totient) := by
  rfl

/-- Unfolding characterization of `PaperLib.Nat.WagstaffLeastPrimeBigOConjecture`. -/
theorem wagstaffLeastPrimeBigOConjecture_iff :
    WagstaffLeastPrimeBigOConjecture ↔
      ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 3 ≤ n →
        (maxLeastPrimeAP n : ℝ) ≤ C * (n.totient : ℝ) * Real.log n * Real.log n.totient := by
  exact Iff.rfl

/-- **Wagstaff's asymptotic conjecture on least primes in arithmetic progressions**: there exists
a subset $S \subseteq \mathbb{N}$ of asymptotic natural density $1$ along which
$P(n) / (\varphi(n) \log n \log \varphi(n)) \to 1$ as $n \to \infty$.

See Samuel S. Wagstaff, Jr. (1979), *Greatest of the least primes in arithmetic progressions having
a given modulus*, Math. Comp. **33**(147), 1073–1080. -/
def WagstaffLeastPrimeConjecture : Prop :=
  ∃ S : Set ℕ, HasAsymptoticDensity S 1 ∧
    Filter.Tendsto
      (fun n : ℕ ↦
        (maxLeastPrimeAP n : ℝ) / ((n.totient : ℝ) * Real.log n * Real.log n.totient))
      (Filter.atTop ⊓ Filter.principal S) (𝓝 1)

/-- Definitional equality for `PaperLib.Nat.WagstaffLeastPrimeConjecture`. -/
lemma wagstaffLeastPrimeConjecture_def :
    WagstaffLeastPrimeConjecture =
      (∃ S : Set ℕ, HasAsymptoticDensity S 1 ∧
        Filter.Tendsto
          (fun n : ℕ ↦
            (maxLeastPrimeAP n : ℝ) / ((n.totient : ℝ) * Real.log n * Real.log n.totient))
          (Filter.atTop ⊓ Filter.principal S) (𝓝 1)) := by
  rfl

/-- Unfolding characterization of `PaperLib.Nat.WagstaffLeastPrimeConjecture`. -/
theorem wagstaffLeastPrimeConjecture_iff :
    WagstaffLeastPrimeConjecture ↔
      ∃ S : Set ℕ, HasAsymptoticDensity S 1 ∧
        Filter.Tendsto
          (fun n : ℕ ↦
            (maxLeastPrimeAP n : ℝ) / ((n.totient : ℝ) * Real.log n * Real.log n.totient))
          (Filter.atTop ⊓ Filter.principal S) (𝓝 1) := by
  exact Iff.rfl

/-! ### Density Equivalences and Conditional Implications -/

private lemma natInitialCount_union_le (A C : Set ℕ) (m : ℕ) :
    natInitialCount (A ∪ C) m ≤ natInitialCount A m + natInitialCount C m := by
  simp only [natInitialCount_def, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun k _ ↦ ?_
  by_cases hkA : k ∈ A <;> by_cases hkC : k ∈ C <;> simp [hkA, hkC]

private lemma natInitialDensity_union_le (A C : Set ℕ) (m : ℕ) :
    natInitialDensity (A ∪ C) m ≤ natInitialDensity A m + natInitialDensity C m := by
  simp only [natInitialDensity_def, ← add_div]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg m)
  exact_mod_cast natInitialCount_union_le A C m

private lemma natInitialDensity_biUnion_le {ι : Type*} (s : Finset ι) (B : ι → Set ℕ) (m : ℕ) :
    natInitialDensity (⋃ i ∈ s, B i) m ≤ ∑ i ∈ s, natInitialDensity (B i) m := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s has ih =>
    rw [Finset.set_biUnion_insert, Finset.sum_insert has]
    refine (natInitialDensity_union_le _ _ m).trans ?_
    gcongr

private lemma hasAsymptoticDensity_biUnion_zero {ι : Type*} (s : Finset ι) {B : ι → Set ℕ}
    (h : ∀ i ∈ s, HasAsymptoticDensity (B i) 0) :
    HasAsymptoticDensity (⋃ i ∈ s, B i) 0 := by
  refine squeeze_zero (natInitialDensity_nonneg _) (natInitialDensity_biUnion_le s B) ?_
  simpa using tendsto_finsetSum s h

private lemma natInitialCount_le_of_subset_range {A B : Set ℕ} {m : ℕ}
    (h : ∀ n < m, n ∈ A → n ∈ B) : natInitialCount A m ≤ natInitialCount B m := by
  classical
  simp only [natInitialCount_def]
  refine Finset.sum_le_sum fun n hn ↦ ?_
  by_cases hnA : n ∈ A
  · rw [Set.indicator_of_mem hnA, Set.indicator_of_mem (h n (Finset.mem_range.mp hn) hnA)]
  · rw [Set.indicator_of_notMem hnA]
    exact Nat.zero_le _

private lemma hasAsymptoticDensity_one_of_subset_eventually {S G : Set ℕ} (N : ℕ)
    (hS : HasAsymptoticDensity S 1) (hsub : S ∩ Set.Ici N ⊆ G) :
    HasAsymptoticDensity G 1 := by
  let T : Set ℕ := S ∩ Set.Ici N
  let F : Set ℕ := S ∩ Set.Iio N
  have hSF : HasAsymptoticDensity F 0 :=
    ((Set.finite_Iio N).inter_of_right S).hasAsymptoticDensity_zero
  have hpart : S = T ∪ F := by
    ext n
    simp only [T, F, Set.mem_union, Set.mem_inter_iff, Set.mem_Ici, Set.mem_Iio]
    rcases lt_or_ge n N with h | h
    · simp [h, h.not_ge]
    · simp [h, not_lt.mpr h]
  have hdisj : Disjoint T F :=
    Set.disjoint_left.mpr fun _ hT hF ↦ not_le_of_gt (Set.mem_Iio.mp hF.2) (Set.mem_Ici.mp hT.2)
  have hT_eq : natInitialDensity T = fun m ↦ natInitialDensity S m - natInitialDensity F m := by
    ext m
    have hadd : natInitialDensity S m = natInitialDensity T m + natInitialDensity F m := by
      rw [hpart, natInitialDensity_union_disjoint hdisj]
    linarith
  have hT_dens : HasAsymptoticDensity T 1 := by
    rw [hasAsymptoticDensity_iff, hT_eq]
    simpa using hS.sub hSF
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hT_dens tendsto_const_nhds
    (Eventually.of_forall (natInitialDensity_mono_set hsub))
    (Eventually.of_forall (natInitialDensity_le_one G))

/-- `PaperLib.Nat.WagstaffLeastPrimeConjecture` holds if and only if for every $\delta > 0$, the set
of moduli $n \ge 3$ where $P(n) / (\varphi(n) \log n \log \varphi(n))$ lies within $\delta$ of $1$
has asymptotic natural density $1$. -/
theorem wagstaffLeastPrimeConjecture_iff_forall_delta_hasAsymptoticDensity :
    WagstaffLeastPrimeConjecture ↔
      ∀ δ : ℝ, 0 < δ →
        HasAsymptoticDensity
          {n : ℕ | 3 ≤ n ∧
            |(maxLeastPrimeAP n : ℝ) /
                ((n.totient : ℝ) * Real.log n * Real.log n.totient) - 1| ≤ δ}
          1 := by
  classical
  let f : ℕ → ℝ := fun n ↦
    (maxLeastPrimeAP n : ℝ) / ((n.totient : ℝ) * Real.log n * Real.log n.totient)
  let G : ℝ → Set ℕ := fun δ ↦ {n : ℕ | 3 ≤ n ∧ |f n - 1| ≤ δ}
  change (∃ S : Set ℕ, HasAsymptoticDensity S 1 ∧
      Tendsto f (atTop ⊓ Filter.principal S) (𝓝 1)) ↔
    ∀ δ : ℝ, 0 < δ → HasAsymptoticDensity (G δ) 1
  constructor
  · rintro ⟨S, hS_dens, hS_lim⟩ δ hδ
    have hmem : Set.Icc (1 - δ) (1 + δ) ∈ 𝓝 (1 : ℝ) :=
      Icc_mem_nhds (sub_lt_self 1 hδ) (lt_add_of_pos_right 1 hδ)
    have hev : ∀ᶠ n : ℕ in atTop ⊓ Filter.principal S, |f n - 1| ≤ δ := by
      refine (hS_lim.eventually hmem).mono fun n hn ↦ ?_
      exact abs_sub_le_iff.mpr ⟨by linarith [hn.2], by linarith [hn.1]⟩
    rw [eventually_inf_principal, eventually_atTop] at hev
    obtain ⟨N₀, hN₀⟩ := hev
    refine hasAsymptoticDensity_one_of_subset_eventually (max N₀ 3) hS_dens ?_
    intro n hn
    have hle : N₀ ≤ n := (le_max_left N₀ 3).trans hn.2
    have h3 : 3 ≤ n := (le_max_right N₀ 3).trans hn.2
    exact ⟨h3, hN₀ n hle hn.1⟩
  · intro hG
    let δ : ℕ → ℝ := fun k ↦ 1 / ((k : ℝ) + 1)
    let B : ℕ → Set ℕ := fun k ↦ (G (δ k))ᶜ
    have hB : ∀ k : ℕ, HasAsymptoticDensity (B k) 0 := fun k ↦ by
      have hδk : 0 < δ k := by positivity
      simpa [B] using (hG (δ k) hδk).compl
    let U : ℕ → Set ℕ := fun k ↦ ⋃ j ∈ Finset.range (k + 1), B j
    have hU : ∀ k : ℕ, HasAsymptoticDensity (U k) 0 := fun k ↦
      hasAsymptoticDensity_biUnion_zero (Finset.range (k + 1)) fun j _ ↦ hB j
    have hM_exists : ∀ k : ℕ, ∃ M : ℕ, ∀ m ≥ M, natInitialDensity (U k) m ≤ δ k := by
      intro k
      have hδk : 0 < δ k := by positivity
      obtain ⟨M, hM⟩ := eventually_atTop.mp ((hU k).eventually (Iio_mem_nhds hδk))
      exact ⟨M, fun m hm ↦ (hM m hm).le⟩
    let M : ℕ → ℕ := fun k ↦ Classical.choose (hM_exists k)
    have hM_spec : ∀ k m : ℕ, M k ≤ m → natInitialDensity (U k) m ≤ δ k :=
      fun k ↦ Classical.choose_spec (hM_exists k)
    let N : ℕ → ℕ := Nat.rec 0 (fun k nk ↦ max (nk + 1) (M (k + 1)))
    have hN_zero : N 0 = 0 := rfl
    have hN_succ : ∀ k : ℕ, N k < N (k + 1) := fun k ↦
      Nat.lt_of_lt_of_le (Nat.lt_succ_self (N k)) (le_max_left _ _)
    have hN_strict : StrictMono N := strictMono_nat_of_lt_succ hN_succ
    have hU_bound : ∀ k m : ℕ, N k ≤ m → natInitialDensity (U k) m ≤ δ k := by
      intro k m hm
      cases k with
      | zero =>
        have h1 : natInitialDensity (U 0) m ≤ 1 := natInitialDensity_le_one (U 0) m
        simpa [δ] using h1
      | succ k =>
        exact hM_spec (k + 1) m ((le_max_right (N k + 1) (M (k + 1))).trans hm)
    let S : Set ℕ := {n : ℕ | ∀ k : ℕ, N k ≤ n → n ∈ G (δ k)}
    refine ⟨S, ?_, ?_⟩
    · have hSc : HasAsymptoticDensity Sᶜ 0 := by
        rw [hasAsymptoticDensity_iff, Metric.tendsto_nhds]
        intro ε hε
        obtain ⟨K, hK⟩ := exists_nat_one_div_lt hε
        rw [eventually_atTop]
        refine ⟨N K, fun m hm ↦ ?_⟩
        have hex : ∃ j : ℕ, m < N (j + 1) :=
          ⟨m, Nat.lt_of_lt_of_le (Nat.lt_succ_self m) (hN_strict.id_le (m + 1))⟩
        let k : ℕ := Nat.find hex
        have hk_gt : m < N (k + 1) := Nat.find_spec hex
        have hk_le : N k ≤ m := by
          rcases Nat.eq_zero_or_pos k with hk0 | hkpos
          · rw [hk0, hN_zero]; exact Nat.zero_le m
          · have hlt : k - 1 < k := Nat.sub_lt hkpos Nat.one_pos
            have hnot := Nat.find_min hex hlt
            rw [Nat.sub_add_cancel hkpos] at hnot
            exact not_lt.mp hnot
        have hKk : K ≤ k := by
          by_contra! hk_lt
          have hle : N (k + 1) ≤ N K := hN_strict.monotone hk_lt
          omega
        have hcount : natInitialCount Sᶜ m ≤ natInitialCount (U k) m := by
          refine natInitialCount_le_of_subset_range fun n hnm hnS ↦ ?_
          have hn_not : ¬ (∀ j : ℕ, N j ≤ n → n ∈ G (δ j)) := hnS
          push Not at hn_not
          obtain ⟨j, hjn, hnG⟩ := hn_not
          have hj_lt : j < k + 1 := hN_strict.lt_iff_lt.mp (by omega)
          exact Set.mem_iUnion₂.mpr ⟨j, Finset.mem_range.mpr hj_lt, hnG⟩
        have hdens : natInitialDensity Sᶜ m ≤ natInitialDensity (U k) m := by
          simp only [natInitialDensity_def]
          exact div_le_div_of_nonneg_right (Nat.cast_le.mpr hcount) (Nat.cast_nonneg m)
        have hδ_mono : δ k ≤ δ K := by
          refine one_div_le_one_div_of_le (by positivity) ?_
          exact_mod_cast Nat.add_le_add_right hKk 1
        have hlt_ε : natInitialDensity Sᶜ m < ε :=
          (hdens.trans (hU_bound k m hk_le)).trans_lt (hδ_mono.trans_lt hK)
        rw [Real.dist_eq, sub_zero, abs_of_nonneg (natInitialDensity_nonneg Sᶜ m)]
        exact hlt_ε
      simpa only [compl_compl, sub_zero] using hSc.compl
    · rw [Metric.tendsto_nhds]
      intro ε hε
      obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
      rw [eventually_inf_principal, eventually_atTop]
      refine ⟨N k, fun n hn hnS ↦ ?_⟩
      rw [Real.dist_eq]
      exact (hnS k hn).2.trans_lt hk

/-- Wagstaff's uniform big-$O$ conjecture implies Heath-Brown's conjecture
$P(n) \le C' n (\log n)^2$ for all $n \ge 2$. -/
theorem WagstaffLeastPrimeBigOConjecture.heathBrownLeastPrimeConjecture
    (h : WagstaffLeastPrimeBigOConjecture) :
    HeathBrownLeastPrimeConjecture := by
  obtain ⟨C, hC, hW⟩ := h
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hden_pos : 0 < 2 * (Real.log 2) ^ 2 := mul_pos two_pos (sq_pos_of_pos hlog2_pos)
  let C' : ℝ := max C (3 / (2 * (Real.log 2) ^ 2))
  refine ⟨C', lt_of_lt_of_le hC (le_max_left _ _), fun n hn ↦ ?_⟩
  rcases eq_or_lt_of_le hn with rfl | hn3
  · rw [maxLeastPrimeAP_two]
    have hC' : 3 / (2 * (Real.log 2) ^ 2) ≤ C' := le_max_right _ _
    have hmul := (div_le_iff₀ hden_pos).mp hC'
    norm_num at hmul ⊢
    linarith
  · have h3 : 3 ≤ n := hn3
    have hphi_pos : (0 : ℝ) < (n.totient : ℝ) := by
      exact_mod_cast Nat.totient_pos.mpr (by omega)
    have hphi_one : (1 : ℝ) ≤ (n.totient : ℝ) := by
      exact_mod_cast Nat.totient_pos.mpr (by omega)
    have hphi_le : (n.totient : ℝ) ≤ (n : ℝ) := by
      exact_mod_cast Nat.totient_le n
    have hlog_n_nonneg : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
    have hlog_phi_nonneg : 0 ≤ Real.log n.totient := Real.log_nonneg hphi_one
    have hlog_phi_le : Real.log n.totient ≤ Real.log n := Real.log_le_log hphi_pos hphi_le
    have h1 : C * (n.totient : ℝ) * Real.log n * Real.log n.totient ≤
        C * (n : ℝ) * (Real.log n) ^ 2 := by
      calc
        C * (n.totient : ℝ) * Real.log n * Real.log n.totient
            ≤ C * (n : ℝ) * Real.log n * Real.log n.totient :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hphi_le hC.le) hlog_n_nonneg)
                hlog_phi_nonneg
        _ ≤ C * (n : ℝ) * Real.log n * Real.log n :=
              mul_le_mul_of_nonneg_left hlog_phi_le
                (mul_nonneg (mul_nonneg hC.le (Nat.cast_nonneg n)) hlog_n_nonneg)
        _ = C * (n : ℝ) * (Real.log n) ^ 2 := by ring
    have h2 : C * (n : ℝ) * (Real.log n) ^ 2 ≤ C' * (n : ℝ) * (Real.log n) ^ 2 := by
      have hCC' : C ≤ C' := le_max_left _ _
      gcongr
    exact (hW n h3).trans (h1.trans h2)

/-- Heath-Brown's conjecture implies that for every exponent $A > 1$, $P(n) < n^A$ holds for all
sufficiently large moduli $n$. -/
theorem HeathBrownLeastPrimeConjecture.forall_eventually_lt_rpow
    (h : HeathBrownLeastPrimeConjecture) :
    ∀ A > (1 : ℝ), ∀ᶠ n : ℕ in Filter.atTop, (maxLeastPrimeAP n : ℝ) < (n : ℝ) ^ A := by
  intro A hA
  obtain ⟨C, hC, hHB⟩ := h
  have hs : 0 < A - 1 := sub_pos.mpr hA
  have ho : (fun x : ℝ ↦ Real.log x ^ (2 : ℝ)) =o[atTop] fun x : ℝ ↦ x ^ (A - 1) :=
    isLittleO_log_rpow_rpow_atTop (2 : ℝ) hs
  have hbound :
      ∀ᶠ x : ℝ in atTop, ‖Real.log x ^ (2 : ℝ)‖ ≤ (1 / (2 * C)) * ‖x ^ (A - 1)‖ :=
    ho.bound (by positivity : 0 < 1 / (2 * C))
  have hbound_nat :
      ∀ᶠ n : ℕ in atTop, ‖Real.log (n : ℝ) ^ (2 : ℝ)‖ ≤
        (1 / (2 * C)) * ‖(n : ℝ) ^ (A - 1)‖ :=
    tendsto_natCast_atTop_atTop.eventually hbound
  filter_upwards [hbound_nat, eventually_ge_atTop 2] with n hn_bd hn2
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hlog_nonneg : 0 ≤ Real.log (n : ℝ) :=
    Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
  have hrpow_nonneg : 0 ≤ (n : ℝ) ^ (A - 1) := Real.rpow_nonneg hn_pos.le _
  rw [Real.norm_of_nonneg (Real.rpow_nonneg hlog_nonneg _), Real.norm_of_nonneg hrpow_nonneg,
    Real.rpow_two] at hn_bd
  have hmul : C * (n : ℝ) * (Real.log n) ^ 2 ≤
      C * (n : ℝ) * ((1 / (2 * C)) * (n : ℝ) ^ (A - 1)) := by
    gcongr
  have hhalf : C * (n : ℝ) * ((1 / (2 * C)) * (n : ℝ) ^ (A - 1)) =
      (1 / 2) * ((n : ℝ) * (n : ℝ) ^ (A - 1)) := by
    field_simp
  have hprod_pos : 0 < (n : ℝ) * (n : ℝ) ^ (A - 1) :=
    mul_pos hn_pos (Real.rpow_pos_of_pos hn_pos _)
  have hsplit : (n : ℝ) * (n : ℝ) ^ (A - 1) = (n : ℝ) ^ A := by
    calc
      (n : ℝ) * (n : ℝ) ^ (A - 1) = (n : ℝ) ^ (1 : ℝ) * (n : ℝ) ^ (A - 1) := by
        rw [Real.rpow_one]
      _ = (n : ℝ) ^ (1 + (A - 1)) := (Real.rpow_add hn_pos _ _).symm
      _ = (n : ℝ) ^ A := by ring_nf
  calc
    (maxLeastPrimeAP n : ℝ) ≤ C * (n : ℝ) * (Real.log n) ^ 2 := hHB n hn2
    _ ≤ (1 / 2) * ((n : ℝ) * (n : ℝ) ^ (A - 1)) := hmul.trans_eq hhalf
    _ < (n : ℝ) * (n : ℝ) ^ (A - 1) := by linarith
    _ = (n : ℝ) ^ A := hsplit

/-! ### Unconditional Base Cases and Sharpness Witnesses -/

/-- Concrete base cases for Kanold's conjecture: $P(n) < n^2$ holds unconditionally for all
moduli $2 \le n \le 6$. -/
@[grind <=]
theorem KanoldLeastPrimeConjecture.base_cases {n : ℕ} (hn2 : 2 ≤ n) (hn6 : n ≤ 6) :
    (maxLeastPrimeAP n : ℝ) < (n : ℝ) ^ (2 : ℝ) := by
  have h2 : n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 := by omega
  rcases h2 with rfl | rfl | rfl | rfl | rfl
  · rw [maxLeastPrimeAP_two]; norm_num
  · rw [maxLeastPrimeAP_three]; norm_num
  · rw [maxLeastPrimeAP_four]; norm_num
  · rw [maxLeastPrimeAP_five]; norm_num
  · rw [maxLeastPrimeAP_six]; norm_num

/-- Sharpness witness for `PaperLib.Nat.KanoldLeastPrimeConjecture`: at $n = 1$,
$P(1) = 2 > 1^2$. -/
theorem not_maxLeastPrimeAP_one_lt_one_sq :
    ¬ ((maxLeastPrimeAP 1 : ℝ) < (1 : ℝ) ^ (2 : ℝ)) := by
  rw [maxLeastPrimeAP_one]
  norm_num

/-- Sharpness witness for `PaperLib.Nat.HeathBrownLeastPrimeConjecture`: at $n = 1$, $\log 1 = 0$
while $P(1) = 2 > 0$, so $n \ge 2$ cannot be relaxed to $n \ge 1$. -/
theorem not_heathBrown_bound_at_one (C : ℝ) :
    ¬ ((maxLeastPrimeAP 1 : ℝ) ≤ C * (1 : ℝ) * (Real.log 1) ^ 2) := by
  simp [maxLeastPrimeAP_one]

/-- Sharpness witness for `PaperLib.Nat.WagstaffLeastPrimeBigOConjecture`: at $n = 2$,
$\varphi(2) = 1$ makes $\log \varphi(2) = 0$ while $P(2) = 3 > 0$, so $n \ge 3$ cannot be relaxed
to $n \ge 2$. -/
theorem not_wagstaff_bound_at_two (C : ℝ) :
    ¬ ((maxLeastPrimeAP 2 : ℝ) ≤
      C * ((2 : ℕ).totient : ℝ) * Real.log 2 * Real.log (2 : ℕ).totient) := by
  simp [maxLeastPrimeAP_two]

end PaperLib.Nat

end
