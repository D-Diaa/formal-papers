module

public import PaperLib.Dynamics.LinearDynamics.UpperDensity.Basic
public import PaperLib.Probability.Exchangeability.AsymptoticDensity
public import Mathlib.Data.Nat.Totient
public import Mathlib.RingTheory.PowerSeries.Expand
public import Mathlib.RingTheory.PowerSeries.PiTopology

import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Lacunary Formal Power Series and Shifted Formal Lambert Series

This module bridges zero-based asymptotic natural density (`ProbabilityTheory.HasAsymptoticDensity`)
with one-based interval prefix counts (`Dynamics.prefixCardIcc`), develops the theory of lacunary
formal power series (`PaperLib.PowerSeries.IsLacunary`), and constructs formal geometric inverses
`PaperLib.PowerSeries.invOneSubXPow`, shifted formal Lambert terms
`PaperLib.PowerSeries.lambertTerm`, shifted formal Lambert series
`PaperLib.PowerSeries.shiftedLambertSeries`, and classical formal Lambert series
`PaperLib.PowerSeries.lambertSeries` together with their coefficientwise convergence in
`PowerSeries.WithPiTopology` and Euler's totient Lambert identity.

## Main definitions

* `PaperLib.PowerSeries.IsLacunary`: a formal power series whose zero-coefficient index set has
  asymptotic natural density `1`.
* `PaperLib.PowerSeries.posSqSeries`: the lacunary indicator series $\sum_{x=1}^\infty X^{x^2}$.
* `PaperLib.PowerSeries.invOneSubXPow`: the formal geometric inverse $\sum_{k=0}^\infty X^{m k}$ of
  $1 - X^m$ (and `0` at $m = 0$).
* `PaperLib.PowerSeries.lambertTerm`: the individual shifted formal Lambert term
  $a X^s (1 - X^m)^{-1}$.
* `PaperLib.PowerSeries.shiftedLambertSeries`: the shifted formal Lambert series
  $\sum_{m=1}^\infty a_m X^{s(m)} / (1 - X^m)$.
* `PaperLib.PowerSeries.lambertSeries`: the classical formal Lambert series
  $\sum_{m=1}^\infty a_m X^m / (1 - X^m)$.

## Main results

* `PaperLib.ProbabilityTheory.natInitialCount_eq_prefixCard`,
  `PaperLib.ProbabilityTheory.hasAsymptoticDensity_iff_tendsto_prefixCardIcc`,
  `PaperLib.ProbabilityTheory.HasAsymptoticDensity.mono_zero`,
  `PaperLib.ProbabilityTheory.HasAsymptoticDensity.union_zero`,
  `PaperLib.ProbabilityTheory.hasAsymptoticDensity_posSq`,
  `PaperLib.ProbabilityTheory.hasAsymptoticDensity_posDoubleSq`: bridges between zero-based and
  positive-interval counting conventions, density-zero closure, and density-zero square and
  double-square sets.
* `PaperLib.PowerSeries.isLacunary_iff_hasAsymptoticDensity_ne_zero`,
  `PaperLib.PowerSeries.infinite_support_posSqSeries`,
  `PaperLib.PowerSeries.isLacunary_posSqSeries`, `PaperLib.PowerSeries.not_isLacunary_mk_one`:
  algebraic permanence and separation witnesses for lacunary formal power series.
* `PaperLib.PowerSeries.invOneSubXPow_eq_expand_mk_one`,
  `PaperLib.PowerSeries.mul_one_sub_X_pow_invOneSubXPow`,
  `PaperLib.PowerSeries.one_sub_X_pow_mul_invOneSubXPow`: two-sided formal inverse identities for
  $1 - X^m$ and bridge to `PowerSeries.expand`.
* `PaperLib.PowerSeries.coeff_sum_lambertTerm_eq_coeff_shiftedLambertSeries`,
  `PaperLib.PowerSeries.hasSum_shiftedLambertSeries`,
  `PaperLib.PowerSeries.tsum_shiftedLambertSeries`: partial-sum coefficient stabilization and
  coefficientwise product-topology convergence of shifted formal Lambert series.
* `PaperLib.PowerSeries.coeff_lambertSeries`, `PaperLib.PowerSeries.hasSum_lambertSeries`,
  `PaperLib.PowerSeries.tsum_lambertSeries`, `PaperLib.PowerSeries.coeff_lambertSeries_totient`,
  `PaperLib.PowerSeries.lambertSeries_totient_eq`: divisor-sum coefficients of classical formal
  Lambert series and Euler's totient Lambert series identity.

## References

* G. H. Hardy and E. M. Wright, *An Introduction to the Theory of Numbers*, Oxford University Press,
  2008.
* T. M. Apostol, *Introduction to Analytic Number Theory*, Springer, 1976.
* G. Tenenbaum, *Introduction to Analytic and Probabilistic Number Theory*, American Mathematical
  Society, 2015.
* G. E. Andrews, *The Theory of Partitions*, Cambridge University Press, 1984.
* K. Knopp, *Theory and Application of Infinite Series*, Blackie & Son, 1972.
* S. H. Chan, *Generalized Lambert series identities*, Proc. London Math. Soc. 91 (2005), 598–622.
-/

public section

namespace PaperLib

/-! ### Part 1: Positive-interval asymptotic density bridges -/

namespace ProbabilityTheory

open Filter _root_.ProbabilityTheory

/-- The zero-based initial count `ProbabilityTheory.natInitialCount B n` coincides with
`Dynamics.prefixCard B n` for every $B \subseteq \mathbb{N}$ and $n \in \mathbb{N}$. -/
theorem natInitialCount_eq_prefixCard (B : Set ℕ) (n : ℕ) :
    natInitialCount B n = Dynamics.prefixCard B n := by
  classical
  rw [natInitialCount_eq_card_filter, Dynamics.prefixCard_eq_card_filter]

/-- A subset $B \subseteq \mathbb{N}$ has asymptotic natural density $d$ if and only if the
positive-interval empirical ratios $\lvert B \cap \{1, \dots, N\} \rvert / N$ converge to $d$ as
$N \to \infty$. -/
theorem hasAsymptoticDensity_iff_tendsto_prefixCardIcc {B : Set ℕ} {d : ℝ} :
    HasAsymptoticDensity B d ↔
      Filter.Tendsto (fun N : ℕ ↦ (Dynamics.prefixCardIcc B N : ℝ) / (N : ℝ))
        Filter.atTop (nhds d) := by
  rw [hasAsymptoticDensity_iff]
  let diff : ℕ → ℝ :=
    fun N ↦ ((Dynamics.prefixCard B N : ℝ) - (Dynamics.prefixCardIcc B N : ℝ)) / (N : ℝ)
  have hdiff_abs : Tendsto (fun N : ℕ ↦ |diff N|) atTop (nhds 0) := by
    refine squeeze_zero (fun _ ↦ abs_nonneg _) (fun N ↦ ?_) tendsto_one_div_atTop_nhds_zero_nat
    dsimp only [diff]
    have hN0 : |(N : ℝ)| = (N : ℝ) := abs_of_nonneg (Nat.cast_nonneg N)
    rw [abs_div, hN0]
    exact div_le_div_of_nonneg_right
      (Dynamics.abs_prefixCard_sub_prefixCardIcc_le_one B N) (Nat.cast_nonneg N)
  have hdiff : Tendsto diff atTop (nhds 0) := by
    rw [Metric.tendsto_nhds] at hdiff_abs ⊢
    intro ε hε
    filter_upwards [hdiff_abs ε hε] with N hN
    simpa [Real.dist_eq] using hN
  constructor
  · intro hB
    have hsub : Tendsto (fun N : ℕ ↦ natInitialDensity B N - diff N) atTop (nhds d) := by
      simpa only [sub_zero] using hB.sub hdiff
    refine hsub.congr fun N ↦ ?_
    dsimp only [diff]
    rw [natInitialDensity_def, natInitialCount_eq_prefixCard]
    ring
  · intro hIcc
    have hadd : Tendsto
        (fun N : ℕ ↦ (Dynamics.prefixCardIcc B N : ℝ) / (N : ℝ) + diff N) atTop (nhds d) := by
      simpa only [add_zero] using hIcc.add hdiff
    refine hadd.congr fun N ↦ ?_
    dsimp only [diff]
    rw [natInitialDensity_def, natInitialCount_eq_prefixCard]
    ring

/-- Monotonicity of asymptotic natural density zero: any subset $A \subseteq B$ of a density-zero
set $B \subseteq \mathbb{N}$ also has asymptotic natural density $0$. -/
theorem HasAsymptoticDensity.mono_zero {A B : Set ℕ} (hsub : A ⊆ B)
    (hB : HasAsymptoticDensity B 0) : HasAsymptoticDensity A 0 := by
  rw [hasAsymptoticDensity_iff] at hB ⊢
  exact squeeze_zero (natInitialDensity_nonneg A) (natInitialDensity_mono_set hsub) hB

private lemma tendsto_natSqrt_div_atTop_nhds_zero :
    Tendsto (fun N : ℕ ↦ (Nat.sqrt N : ℝ) / (N : ℝ)) atTop (nhds 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨k, hk⟩ := exists_nat_gt (1 / ε)
  have hεk : 1 < ε * (k : ℝ) := by
    have := (div_lt_iff₀ hε).mp hk
    linarith
  filter_upwards [eventually_ge_atTop (k ^ 2 + 1)] with N hN
  have hN_gt : (k : ℝ) ^ 2 < (N : ℝ) := by exact_mod_cast (show k ^ 2 < N by omega)
  have hN_pos : (0 : ℝ) < (N : ℝ) := lt_of_le_of_lt (sq_nonneg (k : ℝ)) hN_gt
  have hsq : (Nat.sqrt N : ℝ) ^ 2 ≤ (N : ℝ) := by exact_mod_cast Nat.sqrt_le' N
  have hamgm : 2 * (k : ℝ) * (Nat.sqrt N : ℝ) ≤ (k : ℝ) ^ 2 + (Nat.sqrt N : ℝ) ^ 2 := by
    nlinarith [sq_nonneg ((k : ℝ) - (Nat.sqrt N : ℝ))]
  have hlt : (Nat.sqrt N : ℝ) < ε * (N : ℝ) := by nlinarith
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)]
  exact (div_lt_iff₀ hN_pos).mpr hlt

private lemma natInitialCount_le_sqrt_of_sq_le {g : ℕ → ℕ}
    (hg : ∀ x : ℕ, 1 ≤ x → x ^ 2 ≤ g x) (n : ℕ) :
    natInitialCount {m : ℕ | ∃ x : ℕ, 1 ≤ x ∧ m = g x} n ≤ Nat.sqrt n := by
  classical
  rw [natInitialCount_eq_card_filter]
  have hsub : (Finset.range n).filter (· ∈ {m : ℕ | ∃ x : ℕ, 1 ≤ x ∧ m = g x}) ⊆
      (Finset.Icc 1 (Nat.sqrt n)).image g := by
    intro m hm
    rcases Finset.mem_filter.mp hm with ⟨hm_lt, x, hx1, rfl⟩
    have hx_sq : x ^ 2 ≤ n := le_trans (hg x hx1) (Finset.mem_range.mp hm_lt).le
    exact Finset.mem_image.mpr ⟨x, Finset.mem_Icc.mpr ⟨hx1, Nat.le_sqrt'.mpr hx_sq⟩, rfl⟩
  calc ((Finset.range n).filter (· ∈ {m : ℕ | ∃ x : ℕ, 1 ≤ x ∧ m = g x})).card
      ≤ ((Finset.Icc 1 (Nat.sqrt n)).image g).card := Finset.card_le_card hsub
    _ ≤ (Finset.Icc 1 (Nat.sqrt n)).card := Finset.card_image_le
    _ = Nat.sqrt n := by rw [Nat.card_Icc]; omega

private lemma hasAsymptoticDensity_zero_of_sq_le {g : ℕ → ℕ} (hg : ∀ x : ℕ, 1 ≤ x → x ^ 2 ≤ g x) :
    HasAsymptoticDensity {n : ℕ | ∃ x : ℕ, 1 ≤ x ∧ n = g x} 0 := by
  rw [hasAsymptoticDensity_iff]
  refine squeeze_zero (natInitialDensity_nonneg _) (fun N ↦ ?_)
    tendsto_natSqrt_div_atTop_nhds_zero
  rw [natInitialDensity_def]
  exact div_le_div_of_nonneg_right
    (Nat.cast_le.mpr (natInitialCount_le_sqrt_of_sq_le hg N)) (Nat.cast_nonneg N)

/-- For every $n \in \mathbb{N}$, at most $\lfloor \sqrt{n} \rfloor$ positive squares lie in
$[0, n)$. -/
theorem natInitialCount_posSq_le_sqrt (n : ℕ) :
    natInitialCount {m : ℕ | ∃ x : ℕ, 1 ≤ x ∧ m = x ^ 2} n ≤ Nat.sqrt n :=
  natInitialCount_le_sqrt_of_sq_le (fun _ _ ↦ le_rfl) n

/-- For every $n \in \mathbb{N}$, at most $\lfloor \sqrt{n} \rfloor$ positive doubled squares lie
in $[0, n)$. -/
theorem natInitialCount_posDoubleSq_le_sqrt (n : ℕ) :
    natInitialCount {m : ℕ | ∃ x : ℕ, 1 ≤ x ∧ m = 2 * x ^ 2} n ≤ Nat.sqrt n :=
  natInitialCount_le_sqrt_of_sq_le (fun x _ ↦ by omega) n

/-- The set of positive squares $\{x^2 \mid x \ge 1\} \subseteq \mathbb{N}$ has asymptotic natural
density $0$. -/
theorem hasAsymptoticDensity_posSq :
    HasAsymptoticDensity {n : ℕ | ∃ x : ℕ, 1 ≤ x ∧ n = x ^ 2} 0 :=
  hasAsymptoticDensity_zero_of_sq_le fun _ _ ↦ le_rfl

/-- The set of positive doubled squares $\{2 x^2 \mid x \ge 1\} \subseteq \mathbb{N}$ has
asymptotic natural density $0$. -/
theorem hasAsymptoticDensity_posDoubleSq :
    HasAsymptoticDensity {n : ℕ | ∃ x : ℕ, 1 ≤ x ∧ n = 2 * x ^ 2} 0 :=
  hasAsymptoticDensity_zero_of_sq_le fun x _ ↦ by omega

/-- Union of two subsets of $\mathbb{N}$ of asymptotic natural density $0$ has asymptotic natural
density $0$. -/
theorem HasAsymptoticDensity.union_zero {A B : Set ℕ}
    (hA : HasAsymptoticDensity A 0) (hB : HasAsymptoticDensity B 0) :
    HasAsymptoticDensity (A ∪ B) 0 := by
  have hdisj : Disjoint A (B \ A) := disjoint_sdiff_self_right
  have hu := hA.union_disjoint hdisj (HasAsymptoticDensity.mono_zero Set.sdiff_subset hB)
  rwa [Set.union_sdiff_self, add_zero] at hu

end ProbabilityTheory

/-! ### Part 2: Lacunary formal power series -/

namespace PowerSeries

open _root_.PowerSeries
open scoped _root_.PowerSeries

section LacunarySemiring

variable {R S : Type*} [Semiring R] [Semiring S]

/-- A formal power series $f \in R\llbracket X \rrbracket$ is *lacunary* if the set of indices at
which its coefficients vanish has asymptotic natural density $1$. -/
def IsLacunary (f : R⟦X⟧) : Prop :=
  _root_.ProbabilityTheory.HasAsymptoticDensity {n : ℕ | coeff n f = 0} 1

lemma isLacunary_def (f : R⟦X⟧) :
    IsLacunary f = _root_.ProbabilityTheory.HasAsymptoticDensity {n : ℕ | coeff n f = 0} 1 := by
  rw [IsLacunary]

@[simp, grind =]
theorem isLacunary_iff (f : R⟦X⟧) :
    IsLacunary f ↔ _root_.ProbabilityTheory.HasAsymptoticDensity {n : ℕ | coeff n f = 0} 1 :=
  Iff.rfl

/-- A formal power series $f \in R\llbracket X \rrbracket$ is lacunary if and only if its
coefficient support $\{n \in \mathbb{N} \mid [X^n] f \ne 0\}$ has asymptotic natural density $0$. -/
theorem isLacunary_iff_hasAsymptoticDensity_ne_zero (f : R⟦X⟧) :
    IsLacunary f ↔
      _root_.ProbabilityTheory.HasAsymptoticDensity {n : ℕ | coeff n f ≠ 0} 0 := by
  rw [isLacunary_iff]
  constructor
  · intro hf
    have hc := hf.compl
    have hset : ({n : ℕ | coeff n f = 0} : Set ℕ)ᶜ =
        {n : ℕ | coeff n f ≠ 0} := by ext n; simp
    rwa [hset, sub_self] at hc
  · intro hf
    have hc := hf.compl
    have hset : ({n : ℕ | coeff n f ≠ 0} : Set ℕ)ᶜ =
        {n : ℕ | coeff n f = 0} := by ext n; simp
    rwa [hset, sub_zero] at hc

/-- The zero formal power series is lacunary over any semiring. -/
theorem isLacunary_zero : IsLacunary (0 : R⟦X⟧) := by
  rw [isLacunary_iff]
  have hset : {n : ℕ | coeff n (0 : R⟦X⟧) = 0} = Set.univ := by ext n; simp
  rw [hset]
  exact _root_.ProbabilityTheory.hasAsymptoticDensity_univ

/-- Every constant formal power series `PowerSeries.C a` is lacunary. -/
theorem isLacunary_C (a : R) : IsLacunary (C a) := by
  rw [isLacunary_iff_hasAsymptoticDensity_ne_zero]
  refine ((Set.finite_singleton 0).subset fun n hn ↦ ?_).hasAsymptoticDensity_zero
  by_contra hne
  exact hn (coeff_C_of_ne_zero hne)

/-- Every polynomial coerced to a formal power series is lacunary. -/
theorem isLacunary_coe_polynomial (p : Polynomial R) : IsLacunary (p : R⟦X⟧) := by
  rw [isLacunary_iff_hasAsymptoticDensity_ne_zero]
  refine ((Set.finite_Iic p.natDegree).subset fun n hn ↦ ?_).hasAsymptoticDensity_zero
  rw [Set.mem_Iic]
  by_contra! hgt
  exact hn (by rw [Polynomial.coeff_coe, Polynomial.coeff_eq_zero_of_natDegree_lt hgt])

/-- Lacunary formal power series are closed under addition. -/
theorem IsLacunary.add {f g : R⟦X⟧} (hf : IsLacunary f) (hg : IsLacunary g) :
    IsLacunary (f + g) := by
  rw [isLacunary_iff_hasAsymptoticDensity_ne_zero] at hf hg ⊢
  refine ProbabilityTheory.HasAsymptoticDensity.mono_zero (fun n hn ↦ ?_)
    (ProbabilityTheory.HasAsymptoticDensity.union_zero hf hg)
  by_contra hnot
  rw [Set.mem_union, not_or] at hnot
  have h1 : coeff n f = 0 := not_ne_iff.mp hnot.1
  have h2 : coeff n g = 0 := not_ne_iff.mp hnot.2
  exact hn (by rw [map_add, h1, h2, add_zero])

/-- Lacunary formal power series are closed under left scalar multiplication. -/
theorem IsLacunary.smul (c : R) {f : R⟦X⟧} (hf : IsLacunary f) : IsLacunary (c • f) := by
  rw [isLacunary_iff_hasAsymptoticDensity_ne_zero] at hf ⊢
  refine ProbabilityTheory.HasAsymptoticDensity.mono_zero (fun n hn ↦ ?_) hf
  intro hzero
  exact hn (by rw [coeff_smul, hzero, smul_zero])

/-- Lacunary formal power series are closed under left multiplication by constants `C c`. -/
theorem IsLacunary.C_mul (c : R) {f : R⟦X⟧} (hf : IsLacunary f) :
    IsLacunary (C c * f) := by
  rw [isLacunary_iff_hasAsymptoticDensity_ne_zero] at hf ⊢
  refine ProbabilityTheory.HasAsymptoticDensity.mono_zero (fun n hn ↦ ?_) hf
  intro hzero
  exact hn (by rw [coeff_C_mul, hzero, mul_zero])

/-- Lacunary formal power series are closed under right multiplication by constants `C c`. -/
theorem IsLacunary.mul_C (c : R) {f : R⟦X⟧} (hf : IsLacunary f) :
    IsLacunary (f * C c) := by
  rw [isLacunary_iff_hasAsymptoticDensity_ne_zero] at hf ⊢
  refine ProbabilityTheory.HasAsymptoticDensity.mono_zero (fun n hn ↦ ?_) hf
  intro hzero
  exact hn (by rw [coeff_mul_C, hzero, zero_mul])

/-- Lacunary formal power series are preserved under semiring homomorphisms on coefficients. -/
theorem IsLacunary.map (g : R →+* S) {f : R⟦X⟧} (hf : IsLacunary f) :
    IsLacunary (f.map g) := by
  rw [isLacunary_iff_hasAsymptoticDensity_ne_zero] at hf ⊢
  refine ProbabilityTheory.HasAsymptoticDensity.mono_zero (fun n hn ↦ ?_) hf
  intro hzero
  exact hn (by rw [coeff_map, hzero, map_zero])

end LacunarySemiring

section LacunaryRing

variable {R : Type*} [Ring R]

/-- Lacunary formal power series over a ring are closed under negation. -/
theorem IsLacunary.neg {f : R⟦X⟧} (hf : IsLacunary f) : IsLacunary (-f) := by
  rw [isLacunary_iff] at hf ⊢
  have hset : {n : ℕ | coeff n (-f) = 0} = {n : ℕ | coeff n f = 0} := by
    ext n; simp
  rwa [hset]

/-- Lacunary formal power series over a ring are closed under subtraction. -/
theorem IsLacunary.sub {f g : R⟦X⟧} (hf : IsLacunary f) (hg : IsLacunary g) :
    IsLacunary (f - g) :=
  sub_eq_add_neg f g ▸ hf.add hg.neg

end LacunaryRing

section LacunaryWitnesses

/-- The formal power series $\sum_{x=1}^\infty X^{x^2}$ supported on positive squares. -/
noncomputable def posSqSeries (R : Type*) [Semiring R] : R⟦X⟧ :=
  mk fun n ↦ if 1 ≤ n ∧ Nat.sqrt n ^ 2 = n then 1 else 0

lemma posSqSeries_def (R : Type*) [Semiring R] :
    posSqSeries R = mk fun n ↦ if 1 ≤ n ∧ Nat.sqrt n ^ 2 = n then 1 else 0 := by
  rw [posSqSeries]

@[simp, grind =]
theorem coeff_posSqSeries {R : Type*} [Semiring R] (n : ℕ) :
    coeff n (posSqSeries R) = if 1 ≤ n ∧ Nat.sqrt n ^ 2 = n then 1 else 0 :=
  coeff_mk n _

/-- The positive-square series `PaperLib.PowerSeries.posSqSeries R` is lacunary over any semiring
`R`. -/
theorem isLacunary_posSqSeries (R : Type*) [Semiring R] : IsLacunary (posSqSeries R) := by
  rw [isLacunary_iff_hasAsymptoticDensity_ne_zero]
  refine ProbabilityTheory.HasAsymptoticDensity.mono_zero (fun n hn ↦ ?_)
    ProbabilityTheory.hasAsymptoticDensity_posSq
  rw [Set.mem_ofPred_eq, coeff_posSqSeries] at hn
  have hsq : 1 ≤ n ∧ Nat.sqrt n ^ 2 = n := by
    by_contra hnot
    simp only [hnot, ↓reduceIte, ne_eq, not_true_eq_false] at hn
  refine ⟨Nat.sqrt n, ?_, hsq.2.symm⟩
  rcases eq_or_ne (Nat.sqrt n) 0 with h0 | h0
  · rw [h0] at hsq; omega
  · omega

/-- Every semiring admits a lacunary formal power series. -/
theorem exists_isLacunary {R : Type*} [Semiring R] : ∃ f : R⟦X⟧, IsLacunary f :=
  ⟨posSqSeries R, isLacunary_posSqSeries R⟩

/-- Over a nontrivial semiring `R`, `PaperLib.PowerSeries.posSqSeries R` has infinitely many
nonzero coefficients. -/
theorem infinite_support_posSqSeries (R : Type*) [Semiring R] [Nontrivial R] :
    {n : ℕ | coeff n (posSqSeries R) ≠ 0}.Infinite := by
  refine Set.infinite_of_injective_forall_mem (f := fun k : ℕ ↦ (k + 1) ^ 2) (fun a b hab ↦ ?_)
    fun k ↦ ?_
  · nlinarith
  · have hcond : 1 ≤ (k + 1) ^ 2 ∧ Nat.sqrt ((k + 1) ^ 2) ^ 2 = (k + 1) ^ 2 := by
      refine ⟨by rw [sq]; nlinarith, ?_⟩
      rw [Nat.sqrt_eq']
    rw [Set.mem_ofPred_eq, coeff_posSqSeries]
    simp [hcond]

/-- Over a nontrivial semiring `R`, there exists a lacunary formal power series with infinite
coefficient support. -/
theorem exists_infinite_support_isLacunary {R : Type*} [Semiring R] [Nontrivial R] :
    ∃ f : R⟦X⟧, IsLacunary f ∧ {n : ℕ | coeff n f ≠ 0}.Infinite :=
  ⟨posSqSeries R, isLacunary_posSqSeries R, infinite_support_posSqSeries R⟩

/-- Over a nontrivial semiring `R`, the geometric series $\sum_{n=0}^\infty X^n$ is not lacunary. -/
theorem not_isLacunary_mk_one {R : Type*} [Semiring R] [Nontrivial R] :
    ¬ IsLacunary (mk (1 : ℕ → R)) := by
  rw [isLacunary_iff]
  have hset : {n : ℕ | coeff n (mk (1 : ℕ → R)) = 0} = ∅ := by
    ext n; simp
  rw [hset]
  intro h
  have h01 : (1 : ℝ) = 0 := h.unique _root_.ProbabilityTheory.hasAsymptoticDensity_empty
  norm_num at h01

/-- Every nontrivial semiring admits a non-lacunary formal power series. -/
theorem exists_not_isLacunary {R : Type*} [Semiring R] [Nontrivial R] :
    ∃ f : R⟦X⟧, ¬ IsLacunary f :=
  ⟨mk 1, not_isLacunary_mk_one⟩

end LacunaryWitnesses

/-! ### Part 3: Formal geometric inverses and shifted/classical Lambert series -/

section InvOneSubXPow

/-- For $m \in \mathbb{N}$ and a semiring $R$, `PaperLib.PowerSeries.invOneSubXPow R m` is the
formal geometric series $\sum_{k=0}^\infty X^{m k}$ when $m \ne 0$, and $0$ when $m = 0$. -/
noncomputable def invOneSubXPow (R : Type*) [Semiring R] (m : ℕ) : R⟦X⟧ :=
  mk fun n ↦ if m ≠ 0 ∧ m ∣ n then 1 else 0

lemma invOneSubXPow_def (R : Type*) [Semiring R] (m : ℕ) :
    invOneSubXPow R m = mk fun n ↦ if m ≠ 0 ∧ m ∣ n then 1 else 0 := by
  rw [invOneSubXPow]

@[simp, grind =]
theorem coeff_invOneSubXPow {R : Type*} [Semiring R] (m n : ℕ) :
    coeff n (invOneSubXPow R m) = if m ≠ 0 ∧ m ∣ n then 1 else 0 :=
  coeff_mk n _

@[simp, grind =]
theorem invOneSubXPow_zero {R : Type*} [Semiring R] : invOneSubXPow R 0 = 0 := by
  ext n; simp

/-- The constant coefficient of `PaperLib.PowerSeries.invOneSubXPow R m` equals $0$ at $m = 0$ and
$1$ for $m \ne 0$. -/
theorem constantCoeff_invOneSubXPow {R : Type*} [Semiring R] (m : ℕ) :
    constantCoeff (invOneSubXPow R m) = if m = 0 then 0 else 1 := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_invOneSubXPow]
  by_cases hm : m = 0 <;> simp [hm]

/-- Over a commutative ring $R$ and for $m \ne 0$, `PaperLib.PowerSeries.invOneSubXPow R m` agrees
with the expanded geometric series `PowerSeries.expand m hm (PowerSeries.mk 1)`. -/
theorem invOneSubXPow_eq_expand_mk_one {R : Type*} [CommRing R] {m : ℕ} (hm : m ≠ 0) :
    invOneSubXPow R m = expand m hm (mk 1) := by
  ext n
  rw [coeff_invOneSubXPow, coeff_expand]
  by_cases hdvd : m ∣ n <;> simp [hm, hdvd]

/-- Over any ring $R$ and for $m \ne 0$, `PaperLib.PowerSeries.invOneSubXPow R m` is a
right-multiplicative inverse to $1 - X^m$ in the sense that `invOneSubXPow R m * (1 - X ^ m) = 1`.
-/
theorem mul_one_sub_X_pow_invOneSubXPow {R : Type*} [Ring R] {m : ℕ} (hm : m ≠ 0) :
    invOneSubXPow R m * (1 - X ^ m) = 1 := by
  rw [mul_sub, mul_one]
  ext n
  rw [map_sub, coeff_mul_X_pow', coeff_invOneSubXPow, coeff_one]
  rcases eq_or_ne n 0 with rfl | hn
  · simp [hm]
  · simp only [hn, ↓reduceIte]
    by_cases hmn : m ≤ n
    · have hdvd_iff : m ∣ n - m ↔ m ∣ n := by
        conv_rhs => rw [← Nat.sub_add_cancel hmn]
        exact Nat.dvd_add_self_right.symm
      simp [hmn, hm, hdvd_iff]
    · have hndvd : ¬ m ∣ n :=
        Nat.not_dvd_of_pos_of_lt (Nat.pos_of_ne_zero hn) (not_le.mp hmn)
      simp [hmn, hndvd]

/-- Over any ring $R$ and for $m \ne 0$, $(1 - X^m) \cdot \mathrm{invOneSubXPow}(R, m) = 1$. -/
theorem one_sub_X_pow_mul_invOneSubXPow {R : Type*} [Ring R] {m : ℕ} (hm : m ≠ 0) :
    (1 - X ^ m) * invOneSubXPow R m = 1 := by
  have hcomm : (1 - X ^ m) * invOneSubXPow R m =
      invOneSubXPow R m * (1 - X ^ m) := by
    rw [sub_mul, mul_sub, one_mul, mul_one, X_pow_mul]
  rw [hcomm, mul_one_sub_X_pow_invOneSubXPow hm]

/-- Mapping coefficients along a semiring homomorphism preserves
`PaperLib.PowerSeries.invOneSubXPow`. -/
theorem map_invOneSubXPow {R S : Type*} [Semiring R] [Semiring S] (g : R →+* S) (m : ℕ) :
    (invOneSubXPow R m).map g = invOneSubXPow S m := by
  ext n
  simp [coeff_invOneSubXPow, apply_ite g]

end InvOneSubXPow

section LambertTerm

/-- The individual shifted formal Lambert term $a X^s / (1 - X^m) = C(a) X^s (1 - X^m)^{-1}$
(vanishing when $m = 0$). -/
noncomputable def lambertTerm {R : Type*} [Semiring R] (a : R) (s m : ℕ) : R⟦X⟧ :=
  C a * X ^ s * invOneSubXPow R m

lemma lambertTerm_def {R : Type*} [Semiring R] (a : R) (s m : ℕ) :
    lambertTerm a s m = C a * X ^ s * invOneSubXPow R m := by
  rw [lambertTerm]

@[simp, grind =]
theorem coeff_lambertTerm {R : Type*} [Semiring R] (a : R) (s m n : ℕ) :
    coeff n (lambertTerm a s m) =
      if m ≠ 0 ∧ s ≤ n ∧ m ∣ (n - s) then a else 0 := by
  rw [lambertTerm_def, mul_assoc, coeff_C_mul, coeff_X_pow_mul', coeff_invOneSubXPow]
  by_cases hs : s ≤ n <;> by_cases hm : m ≠ 0 <;> by_cases hdvd : m ∣ (n - s) <;>
    simp [hs, hm, hdvd]

@[simp, grind =]
theorem lambertTerm_zero_left {R : Type*} [Semiring R] (s m : ℕ) :
    lambertTerm (0 : R) s m = 0 := by
  simp [lambertTerm_def]

@[simp, grind =]
theorem lambertTerm_zero_right {R : Type*} [Semiring R] (a : R) (s : ℕ) :
    lambertTerm a s 0 = 0 := by
  simp [lambertTerm_def]

/-- Clearing the denominator $1 - X^m$ ($m \ne 0$) of `PaperLib.PowerSeries.lambertTerm a s m`
recovers the monomial $C(a) X^s$. -/
theorem mul_one_sub_X_pow_lambertTerm {R : Type*} [Ring R] (a : R) (s : ℕ) {m : ℕ} (hm : m ≠ 0) :
    lambertTerm a s m * (1 - X ^ m) = C a * X ^ s := by
  rw [lambertTerm_def, mul_assoc, mul_one_sub_X_pow_invOneSubXPow hm, mul_one]

/-- Mapping coefficients along a semiring homomorphism commutes with
`PaperLib.PowerSeries.lambertTerm`. -/
theorem map_lambertTerm {R S : Type*} [Semiring R] [Semiring S] (g : R →+* S) (a : R) (s m : ℕ) :
    (lambertTerm a s m).map g = lambertTerm (g a) s m := by
  simp [lambertTerm_def, map_invOneSubXPow]

end LambertTerm

section ShiftedLambertSeries

/-- The shifted formal Lambert series $\sum_{m=1}^\infty a_m X^{s(m)} / (1 - X^m)$, defined
coefficientwise at degree $n$ by summing $a_m$ over $1 \le m \le n$ with $s(m) \le n$ and
$m \mid (n - s(m))$. -/
noncomputable def shiftedLambertSeries {R : Type*} [Semiring R] (a : ℕ → R) (s : ℕ → ℕ) : R⟦X⟧ :=
  mk fun n ↦
    ∑ m ∈ (Finset.Icc 1 n).filter (fun m ↦ s m ≤ n ∧ m ∣ (n - s m)), a m

lemma shiftedLambertSeries_def {R : Type*} [Semiring R] (a : ℕ → R) (s : ℕ → ℕ) :
    shiftedLambertSeries a s =
      mk fun n ↦
        ∑ m ∈ (Finset.Icc 1 n).filter (fun m ↦ s m ≤ n ∧ m ∣ (n - s m)), a m := by
  rw [shiftedLambertSeries]

@[simp, grind =]
theorem coeff_shiftedLambertSeries {R : Type*} [Semiring R] (a : ℕ → R) (s : ℕ → ℕ) (n : ℕ) :
    coeff n (shiftedLambertSeries a s) =
      ∑ m ∈ (Finset.Icc 1 n).filter (fun m ↦ s m ≤ n ∧ m ∣ (n - s m)), a m :=
  coeff_mk n _

@[simp, grind =]
theorem constantCoeff_shiftedLambertSeries {R : Type*} [Semiring R] (a : ℕ → R) (s : ℕ → ℕ) :
    constantCoeff (shiftedLambertSeries a s) = 0 := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_shiftedLambertSeries]
  simp

/-- Mapping coefficients along a semiring homomorphism commutes with
`PaperLib.PowerSeries.shiftedLambertSeries`. -/
theorem map_shiftedLambertSeries {R S : Type*} [Semiring R] [Semiring S] (g : R →+* S)
    (a : ℕ → R) (s : ℕ → ℕ) :
    (shiftedLambertSeries a s).map g = shiftedLambertSeries (g ∘ a) s := by
  ext n
  simp [coeff_shiftedLambertSeries]

/-- Partial-sum coefficient stabilization: when $m \le s(m)$ for all $m \ge 1$, the $n$-th
coefficient of the finite partial sum $\sum_{m=1}^M a_m X^{s(m)} / (1 - X^m)$ already equals the
$n$-th coefficient of `shiftedLambertSeries a s` as soon as $n \le M$. -/
theorem coeff_sum_lambertTerm_eq_coeff_shiftedLambertSeries {R : Type*} [Semiring R]
    {a : ℕ → R} {s : ℕ → ℕ} (hs : ∀ m, 1 ≤ m → m ≤ s m) {n M : ℕ} (hM : n ≤ M) :
    coeff n (∑ m ∈ Finset.Icc 1 M, lambertTerm (a m) (s m) m) =
      coeff n (shiftedLambertSeries a s) := by
  rw [map_sum, coeff_shiftedLambertSeries]
  have hcongr : ∑ m ∈ Finset.Icc 1 M, coeff n (lambertTerm (a m) (s m) m) =
      ∑ m ∈ Finset.Icc 1 M, if s m ≤ n ∧ m ∣ (n - s m) then a m else 0 := by
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    have hm0 : m ≠ 0 := by have := (Finset.mem_Icc.mp hm).1; omega
    rw [coeff_lambertTerm]
    simp [hm0]
  rw [hcongr, ← Finset.sum_filter]
  congr 1
  ext m
  simp only [Finset.mem_filter, Finset.mem_Icc]
  refine ⟨fun ⟨⟨hm1, _⟩, hsn, hdvd⟩ ↦ ⟨⟨hm1, le_trans (hs m hm1) hsn⟩, hsn, hdvd⟩,
    fun ⟨⟨hm1, hmn⟩, hsn, hdvd⟩ ↦ ⟨⟨hm1, le_trans hmn hM⟩, hsn, hdvd⟩⟩

section WithPiTopology

open scoped _root_.PowerSeries.WithPiTopology

/-- In the coefficientwise product topology (`PowerSeries.WithPiTopology`), when $m \le s(m)$ for
all $m \ge 1$, the family $m \mapsto a_{m+1} X^{s(m+1)} / (1 - X^{m+1})$ has infinite sum
`PaperLib.PowerSeries.shiftedLambertSeries a s` over any topological semiring $R$. -/
theorem hasSum_shiftedLambertSeries {R : Type*} [Semiring R] [TopologicalSpace R]
    {a : ℕ → R} {s : ℕ → ℕ} (hs : ∀ m, 1 ≤ m → m ≤ s m) :
    HasSum (fun m : ℕ ↦ lambertTerm (a (m + 1)) (s (m + 1)) (m + 1))
      (shiftedLambertSeries a s) := by
  rw [WithPiTopology.hasSum_iff_hasSum_coeff R]
  intro n
  have hvanish : ∀ m ∉ Finset.range n,
      coeff n (lambertTerm (a (m + 1)) (s (m + 1)) (m + 1)) = 0 := by
    intro m hm
    rw [Finset.mem_range, not_lt] at hm
    have hgt : n < s (m + 1) := lt_of_lt_of_le (by omega) (hs (m + 1) (by omega))
    rw [coeff_lambertTerm]
    split_ifs with h
    · exact absurd h.2.1 (not_le_of_gt hgt)
    · rfl
  have hfin : ∑ m ∈ Finset.range n,
      coeff n (lambertTerm (a (m + 1)) (s (m + 1)) (m + 1)) =
        coeff n (shiftedLambertSeries a s) := by
    rw [← coeff_sum_lambertTerm_eq_coeff_shiftedLambertSeries hs le_rfl, map_sum]
    refine Finset.sum_nbij' (· + 1) (· - 1) ?_ ?_ ?_ ?_ ?_
    · intro m hm
      rw [Finset.mem_range] at hm
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    · intro k hk
      rw [Finset.mem_Icc] at hk
      exact Finset.mem_range.mpr (by omega)
    · intro m _; omega
    · intro k hk
      rw [Finset.mem_Icc] at hk; omega
    · intro m _; rfl
  exact hfin ▸ hasSum_sum_of_ne_finset_zero hvanish

/-- Over a Hausdorff topological semiring $R$, the topological sum
$\sum_{m=0}^\infty a_{m+1} X^{s(m+1)} / (1 - X^{m+1})$ in `PowerSeries.WithPiTopology` equals
`PaperLib.PowerSeries.shiftedLambertSeries a s` whenever $m \le s(m)$ for all $m \ge 1$. -/
theorem tsum_shiftedLambertSeries {R : Type*} [Semiring R] [TopologicalSpace R] [T2Space R]
    {a : ℕ → R} {s : ℕ → ℕ} (hs : ∀ m, 1 ≤ m → m ≤ s m) :
    (∑' m : ℕ, lambertTerm (a (m + 1)) (s (m + 1)) (m + 1)) = shiftedLambertSeries a s :=
  (hasSum_shiftedLambertSeries hs).tsum_eq

end WithPiTopology

end ShiftedLambertSeries

section ClassicalLambertSeries

/-- The classical formal Lambert series $\sum_{m=1}^\infty a_m X^m / (1 - X^m)$, realized as
`PaperLib.PowerSeries.shiftedLambertSeries a id`. -/
noncomputable def lambertSeries {R : Type*} [Semiring R] (a : ℕ → R) : R⟦X⟧ :=
  shiftedLambertSeries a id

lemma lambertSeries_def {R : Type*} [Semiring R] (a : ℕ → R) :
    lambertSeries a = shiftedLambertSeries a id := by
  rw [lambertSeries]

@[simp, grind =]
theorem constantCoeff_lambertSeries {R : Type*} [Semiring R] (a : ℕ → R) :
    constantCoeff (lambertSeries a) = 0 :=
  constantCoeff_shiftedLambertSeries a id

/-- For $n \ge 1$, the $n$-th coefficient of the classical formal Lambert series
`PaperLib.PowerSeries.lambertSeries a` is the divisor sum $\sum_{d \mid n} a_d$. -/
theorem coeff_lambertSeries_of_pos {R : Type*} [Semiring R] (a : ℕ → R) {n : ℕ} (hn : 1 ≤ n) :
    coeff n (lambertSeries a) = ∑ d ∈ n.divisors, a d := by
  have hn0 : n ≠ 0 := by omega
  rw [lambertSeries_def, coeff_shiftedLambertSeries]
  congr 1
  ext d
  simp only [Finset.mem_filter, Finset.mem_Icc, id_eq, Nat.mem_divisors]
  constructor
  · rintro ⟨⟨_, hdn⟩, _, hdvd⟩
    refine ⟨?_, hn0⟩
    rw [← Nat.sub_add_cancel hdn]
    exact dvd_add hdvd dvd_rfl
  · rintro ⟨hdvd, _⟩
    have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hdvd (Nat.pos_of_ne_zero hn0)
    have hdn : d ≤ n := Nat.le_of_dvd (Nat.pos_of_ne_zero hn0) hdvd
    have hdvd_sub : d ∣ n - d := by
      rw [← Nat.dvd_add_self_right, Nat.sub_add_cancel hdn]
      exact hdvd
    exact ⟨⟨hd_pos, hdn⟩, hdn, hdvd_sub⟩

/-- For every $n \in \mathbb{N}$ (including $n = 0$, where `Nat.divisors 0 = ∅`), the $n$-th
coefficient of `PaperLib.PowerSeries.lambertSeries a` equals $\sum_{d \mid n} a_d$. -/
@[simp, grind =]
theorem coeff_lambertSeries {R : Type*} [Semiring R] (a : ℕ → R) (n : ℕ) :
    coeff n (lambertSeries a) = ∑ d ∈ n.divisors, a d := by
  rcases eq_or_ne n 0 with rfl | hn
  · rw [coeff_zero_eq_constantCoeff_apply, constantCoeff_lambertSeries,
      Nat.divisors_zero, Finset.sum_empty]
  · exact coeff_lambertSeries_of_pos a (Nat.one_le_iff_ne_zero.mpr hn)

section WithPiTopology

open scoped _root_.PowerSeries.WithPiTopology

/-- In `PowerSeries.WithPiTopology`, the classical Lambert terms
$m \mapsto a_{m+1} X^{m+1} / (1 - X^{m+1})$ have sum `PaperLib.PowerSeries.lambertSeries a` over any
topological semiring $R$. -/
theorem hasSum_lambertSeries {R : Type*} [Semiring R] [TopologicalSpace R] (a : ℕ → R) :
    HasSum (fun m : ℕ ↦ lambertTerm (a (m + 1)) (m + 1) (m + 1)) (lambertSeries a) :=
  hasSum_shiftedLambertSeries (a := a) (s := id) fun _ _ ↦ le_rfl

/-- Over a Hausdorff topological semiring $R$, the topological sum
$\sum_{m=0}^\infty a_{m+1} X^{m+1} / (1 - X^{m+1})$ in `PowerSeries.WithPiTopology` equals
`PaperLib.PowerSeries.lambertSeries a`. -/
theorem tsum_lambertSeries {R : Type*} [Semiring R] [TopologicalSpace R] [T2Space R] (a : ℕ → R) :
    (∑' m : ℕ, lambertTerm (a (m + 1)) (m + 1) (m + 1)) = lambertSeries a :=
  (hasSum_lambertSeries a).tsum_eq

end WithPiTopology

/-- Euler's totient Lambert coefficient identity: for every semiring $R$ and $n \in \mathbb{N}$,
the $n$-th coefficient of $\sum_{m=1}^\infty \varphi(m) X^m / (1 - X^m)$ equals $n$. -/
theorem coeff_lambertSeries_totient (R : Type*) [Semiring R] (n : ℕ) :
    coeff n (lambertSeries fun m ↦ (Nat.totient m : R)) = (n : R) := by
  rw [coeff_lambertSeries, ← Nat.cast_sum]
  exact congrArg Nat.cast (Nat.sum_totient n)

/-- Euler's totient Lambert series identity over any semiring $R$:
$\sum_{m=1}^\infty \varphi(m) X^m / (1 - X^m) = X (\sum_{n=0}^\infty X^n)^2$. -/
theorem lambertSeries_totient_eq (R : Type*) [Semiring R] :
    lambertSeries (fun m ↦ (Nat.totient m : R)) = X * (mk 1) ^ 2 := by
  ext (_ | n)
  · rw [coeff_lambertSeries_totient, coeff_zero_X_mul, Nat.cast_zero]
  · rw [coeff_lambertSeries_totient, coeff_succ_X_mul, sq, coeff_mul]
    simp [Finset.Nat.card_antidiagonal]

end ClassicalLambertSeries

end PowerSeries

end PaperLib
