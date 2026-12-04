module

public import PaperLib.Meta.Megatheorem
public import PaperLib.Probability.StatisticalMechanics.SubcriticalIsingCoding.Defs
public import PaperLib.Probability.StatisticalMechanics.SubcriticalIsingCoding.BaseCases
public import PaperLib.Probability.StatisticalMechanics.SubcriticalIsingCoding.PeriodicIsing
public import Mathlib.Probability.ProbabilityMassFunction.Basic

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Tactic.NormNum

/-!
# Published Pillars: Subcritical Ising Finitary Coding and Planar Sign-Change Geodesics

This module derives the site and bond subcritical Ising finitary-coding theorems on $\mathbb{Z}^d$
and its line graph $L(\mathbb{Z}^d)$ as `@[megatheorem_corollary]` consequences of the general
periodic-graph Ising megatheorem
`PaperLib.ProbabilityTheory.subcritical_periodic_ising_finitary_coding` together with unconditional
infinite-volume Ising DLR existence (`PaperLib.ProbabilityTheory.exists_isIsingDLRMeasure`), states
the planar Higuchi–Zhang sign-change geodesic megatheorem, derives downstream corollaries, and
establishes unconditional (standard-Lean-axioms) DLR existence-uniqueness, one-dimensional base
cases, and planar sharpness witnesses:

1. **Subcritical site Ising finiteness, zero-field phase coexistence, and finitary coding**
   (`@[megatheorem_corollary]`):
   `PaperLib.ProbabilityTheory.subcritical_site_ising_finitary_coding` (derived from
   `subcritical_periodic_ising_finitary_coding` on `intLatticePeriodicAction d` and
   `exists_isIsingDLRMeasure`).
2. **Subcritical bond Ising finiteness and finitary coding on $L(\mathbb{Z}^d)$**
   (`@[megatheorem_corollary]`):
   `PaperLib.ProbabilityTheory.subcritical_bond_ising_finitary_coding` (derived from
   `subcritical_periodic_ising_finitary_coding` on `intLatticeLineGraphPeriodicAction d`,
   `intBondDist_le_two_mul_lineGraph_dist`, and `exists_isIsingDLRMeasure`).
3. **Planar critical external field positivity and sign-change geodesic tails** (`megatheorem`):
   `PaperLib.ProbabilityTheory.higuchi_zhang_planar_sign_change_geodesic` (Higuchi 1993a, 1993b;
   Higuchi & Zhang 2000).
4. **Corollaries (`@[megatheorem_corollary]`, in `PaperLib.ProbabilityTheory`)**:
   - Subcritical site/bond critical finiteness, finitary coding, translation invariance, and
     asymptotic decorrelation along coordinate axes:
     `isingDLRBetaC_site_lt_top`, `isingDLRBetaC_bond_lt_top`,
     `exists_site_finitary_coding_of_isIsingDLRMeasure_lt_betaC`,
     `isLatticeSiteTransInvariant_of_isIsingDLRMeasure_lt_betaC`,
     `tendsto_cov_bool_axis_zero_of_isIsingDLRMeasure_lt_betaC`,
     `exists_bond_finitary_coding_of_isIsingDLRMeasure_lt_betaC`.
   - Unconditional negative-$\beta$ zero-field phase multiplicity refuting omission of $0 \le \beta$
     in subcritical DLR uniqueness: `exists_neg_beta_lt_betaC_zero_field_nonunique`.
   - Planar non-percolation and exponential linear-length sign-change geodesic tails for
     $|h| < h_c(2, \beta)$ and $h = 0$: `zero_lt_isingPlusCriticalField_two`,
     `intPlusPercolationProb_zero_field_eq_zero_two`, `satisfiesIntBondGeodesicTail_zero_field_two`,
     `satisfiesIntBondGeodesicTail_of_abs_lt_isingPlusCriticalField_two`,
     `exists_pos_field_intPlusPercolationProb_eq_zero_and_geodesicTail_two`.
5. **Unconditional theorems, base cases, and sharpness witnesses (standard Lean axioms)**:
   - Site and bond DLR measure existence and subcritical uniqueness:
     `exists_isIsingDLRMeasure_site_of_lt_betaC`,
     `existsUnique_isIsingDLRMeasure_site_of_lt_betaC`,
     `exists_isIsingDLRMeasure_bond_of_lt_betaC`,
     `existsUnique_isIsingDLRMeasure_bond_of_lt_betaC`.
   - General $|h| < h_c(2, \beta)$ non-percolation, one-dimensional non-percolation
     $h_c(1, \beta) = \top > 0$, and universal linear-length sign-change geodesics on $\mathbb{Z}$:
     `intPlusPercolationProb_eq_zero_of_abs_lt_isingPlusCriticalField_two`,
     `isingPlusCriticalField_one_eq_top`, `zero_lt_isingPlusCriticalField_one`,
     `satisfiesIntBondGeodesicTail_one`.
   - Planar phase-coexistence mixture, checkerboard nontrivial geodesic witness, and escalating
     U-shaped detour sharpness witness:
     `satisfiesIntBondGeodesicTail_isingPhaseCoexistenceMixture`,
     `exists_nonconstant_dirac_satisfiesIntBondGeodesicTail_two`,
     `exists_measure_not_exists_satisfiesIntBondGeodesicTail_two`.

## Main results

- Megatheorem: `PaperLib.ProbabilityTheory.higuchi_zhang_planar_sign_change_geodesic`.
- Corollaries (`@[megatheorem_corollary]`):
  `PaperLib.ProbabilityTheory.subcritical_site_ising_finitary_coding`,
  `PaperLib.ProbabilityTheory.subcritical_bond_ising_finitary_coding`,
  `PaperLib.ProbabilityTheory.isingDLRBetaC_site_lt_top`,
  `PaperLib.ProbabilityTheory.isingDLRBetaC_bond_lt_top`,
  `PaperLib.ProbabilityTheory.exists_site_finitary_coding_of_isIsingDLRMeasure_lt_betaC`,
  `PaperLib.ProbabilityTheory.isLatticeSiteTransInvariant_of_isIsingDLRMeasure_lt_betaC`,
  `PaperLib.ProbabilityTheory.tendsto_cov_bool_axis_zero_of_isIsingDLRMeasure_lt_betaC`,
  `PaperLib.ProbabilityTheory.exists_bond_finitary_coding_of_isIsingDLRMeasure_lt_betaC`,
  `PaperLib.ProbabilityTheory.exists_neg_beta_lt_betaC_zero_field_nonunique`,
  `PaperLib.ProbabilityTheory.zero_lt_isingPlusCriticalField_two`,
  `PaperLib.ProbabilityTheory.intPlusPercolationProb_zero_field_eq_zero_two`,
  `PaperLib.ProbabilityTheory.satisfiesIntBondGeodesicTail_zero_field_two`,
  `PaperLib.ProbabilityTheory.satisfiesIntBondGeodesicTail_of_abs_lt_isingPlusCriticalField_two`,
  `PaperLib.ProbabilityTheory.exists_pos_field_intPlusPercolationProb_eq_zero_and_geodesicTail_two`.
- Unconditional theorems and witnesses (standard Lean axioms):
  `PaperLib.ProbabilityTheory.exists_isIsingDLRMeasure_site_of_lt_betaC`,
  `PaperLib.ProbabilityTheory.existsUnique_isIsingDLRMeasure_site_of_lt_betaC`,
  `PaperLib.ProbabilityTheory.exists_isIsingDLRMeasure_bond_of_lt_betaC`,
  `PaperLib.ProbabilityTheory.existsUnique_isIsingDLRMeasure_bond_of_lt_betaC`,
  `PaperLib.ProbabilityTheory.intPlusPercolationProb_eq_zero_of_abs_lt_isingPlusCriticalField_two`,
  `PaperLib.ProbabilityTheory.isingPlusCriticalField_one_eq_top`,
  `PaperLib.ProbabilityTheory.zero_lt_isingPlusCriticalField_one`,
  `PaperLib.ProbabilityTheory.satisfiesIntBondGeodesicTail_one`,
  `PaperLib.ProbabilityTheory.satisfiesIntBondGeodesicTail_isingPhaseCoexistenceMixture`,
  `PaperLib.ProbabilityTheory.exists_nonconstant_dirac_satisfiesIntBondGeodesicTail_two`,
  `PaperLib.ProbabilityTheory.exists_measure_not_exists_satisfiesIntBondGeodesicTail_two`.

## References

- R. Peierls (1936), "On Ising's model of ferromagnetism",
  *Proc. Cambridge Philos. Soc.* **32**, no. 3, 477–481 (DOI: `10.1017/S0305004100019174`).
- J. L. Lebowitz and A. Martin-Löf (1972), "On the uniqueness of the equilibrium state for Ising
  spin systems", *Comm. Math. Phys.* **25**, no. 4, 276–282 (DOI: `10.1007/BF01877686`).
- Y. Higuchi (1993), "Coexistence of infinite $(\ast)$-clusters II. Ising percolation in two
  dimensions", *Probab. Theory Related Fields* **97**, no. 1–2, 1–33
  (DOI: `10.1007/BF01199310`).
- Y. Higuchi (1993), "A sharp transition for the two-dimensional Ising percolation",
  *Probab. Theory Related Fields* **97**, no. 4, 489–514 (DOI: `10.1007/BF01192961`).
- F. Martinelli and E. Olivieri (1994), "Approach to equilibrium of Glauber dynamics in the one
  phase region. I. The attractive case", *Comm. Math. Phys.* **161**, no. 3, 447–486
  (DOI: `10.1007/BF02101929`).
- J. van den Berg and J. E. Steif (1999), "On the existence and nonexistence of finitary codings
  for a class of random fields", *Ann. Probab.* **27**, no. 3, 1501–1522
  (DOI: `10.1214/aop/1022677456`).
- Y. Higuchi and Y. Zhang (2000), "On the speed of convergence for two-dimensional first passage
  Ising percolation", *Ann. Probab.* **28**, no. 1, 353–378 (DOI: `10.1214/aop/1019160122`).
- H. Duminil-Copin and V. Tassion (2016), "A new proof of the sharpness of the phase transition
  for Bernoulli percolation and the Ising model", *Comm. Math. Phys.* **343**, no. 2, 725–745
  (DOI: `10.1007/s00220-015-2480-z`).
- H. Duminil-Copin, A. Raoufi, and V. Tassion (2019), "Sharp phase transition for the
  random-cluster and Potts models via decision trees", *Ann. of Math.* (2) **189**, no. 1,
  75–99 (DOI: `10.4007/annals.2019.189.1.2`).
- Y. Spinka (2020), "Finitary codings for spatial mixing Markov random fields",
  *Ann. Probab.* **48**, no. 3, 1557–1591 (DOI: `10.1214/19-AOP1405`).
- J. Ding, J. Song, and R. Sun (2023), "A new correlation inequality for Ising models with
  external fields", *Probab. Theory Related Fields* **186**, no. 1–2, 477–492
  (DOI: `10.1007/s00440-022-01132-1`).
-/

public section

open Combinatorics.Grid Filter MeasureTheory ProbabilityTheory
open scoped ENNReal Topology PaperLib.ProbabilityTheory

namespace PaperLib.ProbabilityTheory

/-! ### Section 1: Site and Bond Subcritical Ising Coding and Planar Geodesic Pillar -/

section Megatheorems

/-- **Site Ising Critical Finiteness, Zero-Field Phase Coexistence, and Subcritical Finitary
Coding**: for every integer dimension $d \ge 2$:
1. $\beta_c(\mathbb{G}_d) < +\infty$, and for every supercritical $\beta \in \mathbb{R}$ with
   $(\beta : \mathrm{EReal}) > \beta_c(\mathbb{G}_d)$, there exist two distinct zero-field
   infinite-volume Ising DLR measures $\mu_1 \ne \mu_2$ in
   $\mathcal{G}_{\mathrm{DLR}}(\mathbb{G}_d, \beta, 0)$;
2. for every subcritical $\beta \in \mathbb{R}$ with $0 \le \beta < \beta_c(\mathbb{G}_d)$ and
   every external field $h \in \mathbb{R}$, $\mathcal{G}_{\mathrm{DLR}}(\mathbb{G}_d, \beta, h)$ is
   nonempty, and every $\mu \in \mathcal{G}_{\mathrm{DLR}}(\mathbb{G}_d, \beta, h)$ admits a
   site-translation-invariant finitary factor-of-i.i.d. coding on $\mathbb{N} \to \mathrm{Fin}\,n$
   ($n \ge 1$) with stretched-exponential lookback tails and linear cone disjointness.

Derived from `subcritical_periodic_ising_finitary_coding` on `intLatticePeriodicAction d` and
unconditional DLR existence `exists_isIsingDLRMeasure`. -/
@[megatheorem_corollary]
theorem subcritical_site_ising_finitary_coding {d : ℕ} (hd : 2 ≤ d) :
    isingDLRBetaC (SimpleGraph.intLatticeGraph d) < ⊤ ∧
    (∀ β : ℝ, isingDLRBetaC (SimpleGraph.intLatticeGraph d) < (β : EReal) →
      ∃ μ₁ μ₂ : Measure ((Fin d → ℤ) → Bool),
        IsIsingDLRMeasure (SimpleGraph.intLatticeGraph d) β 0 μ₁ ∧
        IsIsingDLRMeasure (SimpleGraph.intLatticeGraph d) β 0 μ₂ ∧
        μ₁ ≠ μ₂) ∧
    (∀ (β : ℝ), 0 ≤ β → (β : EReal) < isingDLRBetaC (SimpleGraph.intLatticeGraph d) →
      ∀ h : ℝ,
        (∃ μ : Measure ((Fin d → ℤ) → Bool),
          IsIsingDLRMeasure (SimpleGraph.intLatticeGraph d) β h μ) ∧
        ∀ μ : Measure ((Fin d → ℤ) → Bool),
          IsIsingDLRMeasure (SimpleGraph.intLatticeGraph d) β h μ →
          ∃ (n : ℕ) (_hn : 1 ≤ n) (p : PMF (Fin n))
            (decode : (Fin d → ℤ) → (ℕ → Fin n) → Bool)
            (seq : (Fin d → ℤ) → ℕ → ℕ)
            (c₀ ε₀ ε₁ α : ℝ),
            (∀ v : Fin d → ℤ, Measurable (decode v)) ∧
            SatisfiesStretchedExpLookback (Measure.infinitePi fun _ : ℕ ↦ p.toMeasure)
              (fun i x ↦ x i) decode seq c₀ ε₀ ε₁ ∧
            SatisfiesSiteConeDisjoint seq α ∧
            IsLatticeSiteTransInvariant (Measure.infinitePi fun _ : ℕ ↦ p.toMeasure) decode ∧
            Measure.map (fun (x : ℕ → Fin n) (v : Fin d → ℤ) ↦ decode v x)
              (Measure.infinitePi fun _ : ℕ ↦ p.toMeasure) = μ) := by
  have hper := subcritical_periodic_ising_finitary_coding hd
    (SimpleGraph.connected_intLatticeGraph d) (intLatticePeriodicAction d)
  refine ⟨hper.1, hper.2.1, fun β hβ₀ hβ h ↦
    ⟨exists_isIsingDLRMeasure (SimpleGraph.intLatticeGraph d) β h, fun μ hμ ↦ ?_⟩⟩
  obtain ⟨n, hn, p, decode, seq, c₀, ε₀, ε₁, α, hmeas, hlook, hcone, htrans, hpush⟩ :=
    hper.2.2 β hβ₀ hβ h μ hμ
  refine ⟨n, hn, p, decode, seq, c₀, ε₀, ε₁, α, hmeas, hlook, ?_, ?_, hpush⟩
  · rw [satisfiesSiteConeDisjoint_def]
    rw [satisfiesGraphConeDisjoint_def] at hcone
    refine ⟨hcone.1, fun u v k hk ↦ hcone.2 u v k ?_⟩
    rwa [SimpleGraph.intLatticeGraph_dist_eq_intL1Dist]
  · rw [isLatticeSiteTransInvariant_def]
    rw [isActionTransInvariant_def] at htrans
    intro z
    simpa only [intLatticePeriodicAction_act] using htrans z

/-- **Subcritical Bond Ising Critical Finiteness and Finitary Factor-of-i.i.d. Coding on
$L(\mathbb{Z}^d)$**: for every integer dimension $d \ge 2$:
1. $\beta_c(L(\mathbb{G}_d)) < +\infty$;
2. for every subcritical $\beta \in \mathbb{R}$ with $0 \le \beta < \beta_c(L(\mathbb{G}_d))$ and
   every external field $h \in \mathbb{R}$, $\mathcal{G}_{\mathrm{DLR}}(L(\mathbb{G}_d), \beta, h)$
   is nonempty, and every $\mu \in \mathcal{G}_{\mathrm{DLR}}(L(\mathbb{G}_d), \beta, h)$ admits a
   bond-translation-invariant finitary factor-of-i.i.d. coding on $\mathbb{N} \to \mathrm{Fin}\,n$
   ($n \ge 1$) with stretched-exponential lookback tails and bond linear cone disjointness.

Derived from `subcritical_periodic_ising_finitary_coding` on `intLatticeLineGraphPeriodicAction d`,
`intBondDist_le_two_mul_lineGraph_dist`, and unconditional DLR existence
`exists_isIsingDLRMeasure`. -/
@[megatheorem_corollary]
theorem subcritical_bond_ising_finitary_coding {d : ℕ} (hd : 2 ≤ d) :
    isingDLRBetaC (SimpleGraph.intLatticeGraph d).lineGraph < ⊤ ∧
    ∀ (β : ℝ), 0 ≤ β →
      (β : EReal) < isingDLRBetaC (SimpleGraph.intLatticeGraph d).lineGraph →
      ∀ h : ℝ,
        (∃ μ : Measure ((SimpleGraph.intLatticeGraph d).edgeSet → Bool),
          IsIsingDLRMeasure (SimpleGraph.intLatticeGraph d).lineGraph β h μ) ∧
        ∀ μ : Measure ((SimpleGraph.intLatticeGraph d).edgeSet → Bool),
          IsIsingDLRMeasure (SimpleGraph.intLatticeGraph d).lineGraph β h μ →
          ∃ (n : ℕ) (_hn : 1 ≤ n) (p : PMF (Fin n))
            (decode : Sym2 (Fin d → ℤ) → (ℕ → Fin n) → Bool)
            (seq : Sym2 (Fin d → ℤ) → ℕ → ℕ)
            (c₀ ε₀ ε₁ α : ℝ),
            (∀ e : Sym2 (Fin d → ℤ), Measurable (decode e)) ∧
            SatisfiesStretchedExpLookback (Measure.infinitePi fun _ : ℕ ↦ p.toMeasure)
              (fun i x ↦ x i) decode seq c₀ ε₀ ε₁ ∧
            SatisfiesBondConeDisjoint seq α ∧
            IsLatticeBondTransInvariant (Measure.infinitePi fun _ : ℕ ↦ p.toMeasure) decode ∧
            Measure.map (fun (x : ℕ → Fin n) (e : (SimpleGraph.intLatticeGraph d).edgeSet) ↦
                decode e.1 x)
              (Measure.infinitePi fun _ : ℕ ↦ p.toMeasure) = μ := by
  classical
  have hd1 : 1 ≤ d := by omega
  have hper := subcritical_periodic_ising_finitary_coding hd
    (connected_intLatticeGraph_lineGraph hd1) (intLatticeLineGraphPeriodicAction d)
  refine ⟨hper.1, fun β hβ₀ hβ h ↦
    ⟨exists_isIsingDLRMeasure (SimpleGraph.intLatticeGraph d).lineGraph β h, fun μ hμ ↦ ?_⟩⟩
  obtain ⟨n, hn, p, decode₀, seq₀, c₀, ε₀, ε₁, α, hmeas₀, hlook₀, hcone₀, htrans₀, hpush₀⟩ :=
    hper.2.2 β hβ₀ hβ h μ hμ
  let ν : Measure (ℕ → Fin n) := Measure.infinitePi fun _ : ℕ ↦ p.toMeasure
  let decode : Sym2 (Fin d → ℤ) → (ℕ → Fin n) → Bool := fun e x ↦
    if he : e ∈ (SimpleGraph.intLatticeGraph d).edgeSet then decode₀ ⟨e, he⟩ x else false
  let seq : Sym2 (Fin d → ℤ) → ℕ → ℕ := fun e k ↦
    if he : e ∈ (SimpleGraph.intLatticeGraph d).edgeSet then seq₀ ⟨e, he⟩ k else 0
  have hmeas : ∀ e : Sym2 (Fin d → ℤ), Measurable (decode e) := fun e ↦ by
    by_cases he : e ∈ (SimpleGraph.intLatticeGraph d).edgeSet
    · simpa only [decode, dite_true, he] using hmeas₀ ⟨e, he⟩
    · simpa only [decode, dite_false, he] using measurable_const
  refine ⟨n, hn, p, decode, seq, c₀, ε₀, ε₁, α / 2, hmeas, ?_, ?_, ?_, ?_⟩
  · rw [satisfiesStretchedExpLookback_def] at hlook₀ ⊢
    refine ⟨hlook₀.1, hlook₀.2.1, hlook₀.2.2.1, fun e k hk ↦ ?_⟩
    by_cases he : e ∈ (SimpleGraph.intLatticeGraph d).edgeSet
    · have hpref : exploredPrefix seq e k = exploredPrefix seq₀ ⟨e, he⟩ k := by
        ext m
        simp only [mem_exploredPrefix, seq, he, dite_true]
      have hset : {x : ℕ → Fin n | ¬ DeterminesOnFinset (exploredPrefix seq e k) (decode e) x} =
          {x : ℕ → Fin n |
            ¬ DeterminesOnFinset (exploredPrefix seq₀ ⟨e, he⟩ k) (decode₀ ⟨e, he⟩) x} := by
        ext x
        simp only [Set.mem_ofPred_eq, hpref, determinesOnFinset_iff, decode, he, dite_true]
      rw [hset]
      exact hlook₀.2.2.2 ⟨e, he⟩ k hk
    · have hempty : {x : ℕ → Fin n |
          ¬ DeterminesOnFinset (exploredPrefix seq e k) (decode e) x} = ∅ := by
        refine Set.eq_empty_iff_forall_notMem.mpr fun x hx ↦ hx ?_
        rw [determinesOnFinset_iff]
        intro x' _
        simp only [decode, he, dite_false]
      rw [hempty, measureReal_empty]
      have hc₀ := hlook₀.1
      positivity
  · rw [satisfiesBondConeDisjoint_def]
    rw [satisfiesGraphConeDisjoint_def] at hcone₀
    refine ⟨half_pos hcone₀.1, fun e₁ he₁ e₂ he₂ k hk ↦ ?_⟩
    have hpref1 : exploredPrefix seq e₁ k = exploredPrefix seq₀ ⟨e₁, he₁⟩ k := by
      ext m; simp only [mem_exploredPrefix, seq, he₁, dite_true]
    have hpref2 : exploredPrefix seq e₂ k = exploredPrefix seq₀ ⟨e₂, he₂⟩ k := by
      ext m; simp only [mem_exploredPrefix, seq, he₂, dite_true]
    rw [hpref1, hpref2]
    refine hcone₀.2 ⟨e₁, he₁⟩ ⟨e₂, he₂⟩ k ?_
    have hdist_nat := intBondDist_le_two_mul_lineGraph_dist hd1 ⟨e₁, he₁⟩ ⟨e₂, he₂⟩
    have hdist : (intBondDist e₁ e₂ : ℝ) ≤
        2 * ((SimpleGraph.intLatticeGraph d).lineGraph.dist ⟨e₁, he₁⟩ ⟨e₂, he₂⟩ : ℝ) := by
      exact_mod_cast hdist_nat
    have hα : 0 < α := hcone₀.1
    nlinarith
  · rw [isLatticeBondTransInvariant_def]
    rw [isActionTransInvariant_def] at htrans₀
    intro z
    let extMap : ((SimpleGraph.intLatticeGraph d).edgeSet → Bool) → (Sym2 (Fin d → ℤ) → Bool) :=
      fun ω e ↦ if he : e ∈ (SimpleGraph.intLatticeGraph d).edgeSet then ω ⟨e, he⟩ else false
    have hext_meas : Measurable extMap :=
      Measurable.of_eval fun e ↦ by
        by_cases he : e ∈ (SimpleGraph.intLatticeGraph d).edgeSet
        · simpa only [extMap, he, dite_true] using measurable_pi_apply (⟨e, he⟩ :
            (SimpleGraph.intLatticeGraph d).edgeSet)
        · simpa only [extMap, he, dite_false] using measurable_const
    have hact_meas : Measurable (fun (x : ℕ → Fin n) (e : (SimpleGraph.intLatticeGraph d).edgeSet) ↦
        decode₀ ((intLatticeLineGraphPeriodicAction d).act z e) x) :=
      Measurable.of_eval fun e ↦ hmeas₀ _
    have hid_meas : Measurable (fun (x : ℕ → Fin n) (e : (SimpleGraph.intLatticeGraph d).edgeSet) ↦
        decode₀ e x) :=
      Measurable.of_eval hmeas₀
    have hcomp1 : (fun (x : ℕ → Fin n) (e : Sym2 (Fin d → ℤ)) ↦ decode (Sym2.map (· + z) e) x) =
        extMap ∘ fun (x : ℕ → Fin n) (e : (SimpleGraph.intLatticeGraph d).edgeSet) ↦
          decode₀ ((intLatticeLineGraphPeriodicAction d).act z e) x := by
      ext x e
      simp only [Function.comp_apply, extMap, decode]
      by_cases he : e ∈ (SimpleGraph.intLatticeGraph d).edgeSet
      · have hze : Sym2.map (· + z) e ∈ (SimpleGraph.intLatticeGraph d).edgeSet := by
          rw [← intLatticeLineGraphPeriodicAction_act_val d z ⟨e, he⟩]
          exact ((intLatticeLineGraphPeriodicAction d).act z ⟨e, he⟩).2
        simp only [he, hze, dite_true]
        congr 1
        apply Subtype.ext
        exact (intLatticeLineGraphPeriodicAction_act_val d z ⟨e, he⟩).symm
      · have hze : Sym2.map (· + z) e ∉ (SimpleGraph.intLatticeGraph d).edgeSet := by
          intro hmem
          have hback :=
            ((intLatticeLineGraphPeriodicAction d).act (-z) ⟨Sym2.map (· + z) e, hmem⟩).2
          rw [intLatticeLineGraphPeriodicAction_act_val, Sym2.map_map] at hback
          have hid : ((· + (-z)) ∘ (· + z)) = id := funext fun u ↦ by simp
          rw [hid, Sym2.map_id] at hback
          exact he hback
        simp only [he, hze, dite_false]
    have hcomp2 : (fun (x : ℕ → Fin n) (e : Sym2 (Fin d → ℤ)) ↦ decode e x) =
        extMap ∘ fun (x : ℕ → Fin n) (e : (SimpleGraph.intLatticeGraph d).edgeSet) ↦
          decode₀ e x := by
      ext x e
      simp only [Function.comp_apply, extMap, decode]
    change Measure.map (fun (x : ℕ → Fin n) (e : Sym2 (Fin d → ℤ)) ↦
        decode (Sym2.map (· + z) e) x) ν =
      Measure.map (fun (x : ℕ → Fin n) (e : Sym2 (Fin d → ℤ)) ↦ decode e x) ν
    rw [hcomp1, hcomp2, ← Measure.map_map hext_meas hact_meas, ← Measure.map_map hext_meas hid_meas,
      htrans₀ z]
  · have heq : (fun (x : ℕ → Fin n) (e : (SimpleGraph.intLatticeGraph d).edgeSet) ↦ decode e.1 x) =
        fun (x : ℕ → Fin n) (e : (SimpleGraph.intLatticeGraph d).edgeSet) ↦ decode₀ e x := by
      ext x e
      simp only [decode, e.2, dite_true]
    rw [heq]
    exact hpush₀

/-- **Higuchi Critical Field Positivity and Higuchi–Zhang Planar Sign-Change Geodesics**:
on $\mathbb{Z}^2$, for every subcritical inverse temperature $0 \le \beta < \beta_c(\mathbb{G}_2)$,
the $+$-cluster critical external field satisfies $0 < h_c(2, \beta)$, and for every external field
$h \in \mathbb{R}$ with $|h| < h_c(2, \beta)$ and every
$\mu \in \mathcal{G}_{\mathrm{DLR}}(\mathbb{G}_2, \beta, h)$, the sign-change edge weight
`isingSignChangeEdgeWeight` satisfies the exponential linear-length bond geodesic tail bound under
$\mu$.

References: Y. Higuchi, *Probab. Theory Related Fields* **97** (1993), no. 1–2, 1–33
(DOI: `10.1007/BF01199310`, Theorem 1) & **97** (1993), no. 4, 489–514
(DOI: `10.1007/BF01192961`); Y. Higuchi and Y. Zhang, *Ann. Probab.* **28** (2000), no. 1,
353–378 (DOI: `10.1214/aop/1019160122`). -/
megatheorem higuchi_zhang_planar_sign_change_geodesic {β : ℝ} (hβ₀ : 0 ≤ β)
    (hβ : (β : EReal) < isingDLRBetaC (SimpleGraph.intLatticeGraph 2)) :
    (0 : EReal) < isingPlusCriticalField 2 β ∧
    ∀ (h : ℝ), ((|h| : ℝ) : EReal) < isingPlusCriticalField 2 β →
      ∀ μ : Measure ((Fin 2 → ℤ) → Bool),
        IsIsingDLRMeasure (SimpleGraph.intLatticeGraph 2) β h μ →
        ∃ c₁ c₂ c₃ : ℝ,
          SatisfiesIntBondGeodesicTail μ (fun e ω ↦ isingSignChangeEdgeWeight ω e) c₁ c₂ c₃

end Megatheorems

/-! ### Section 2: Ergonomic Interfaces and `@[megatheorem_corollary]` Consequences -/

section Corollaries

/-- Finiteness $\beta_c(\mathbb{G}_d) < \top$ for every $d \ge 2$. -/
@[megatheorem_corollary]
theorem isingDLRBetaC_site_lt_top {d : ℕ} (hd : 2 ≤ d) :
    isingDLRBetaC (SimpleGraph.intLatticeGraph d) < ⊤ :=
  (subcritical_site_ising_finitary_coding hd).1

/-- Finiteness $\beta_c(L(\mathbb{G}_d)) < \top$ for every $d \ge 2$. -/
@[megatheorem_corollary]
theorem isingDLRBetaC_bond_lt_top {d : ℕ} (hd : 2 ≤ d) :
    isingDLRBetaC (SimpleGraph.intLatticeGraph d).lineGraph < ⊤ :=
  (subcritical_bond_ising_finitary_coding hd).1

/-- Existence of a site Ising DLR measure on $\mathbb{G}_d$ ($d \ge 2$) for all
$0 \le \beta < \beta_c(\mathbb{G}_d)$ and $h \in \mathbb{R}$ (standard Lean axioms). -/
theorem exists_isIsingDLRMeasure_site_of_lt_betaC {d : ℕ} (hd : 2 ≤ d) {β : ℝ} (hβ₀ : 0 ≤ β)
    (hβ : (β : EReal) < isingDLRBetaC (SimpleGraph.intLatticeGraph d)) (h : ℝ) :
    ∃ μ : Measure ((Fin d → ℤ) → Bool),
      IsIsingDLRMeasure (SimpleGraph.intLatticeGraph d) β h μ := by
  have _ : 2 ≤ d ∧ 0 ≤ β ∧ (β : EReal) < isingDLRBetaC (SimpleGraph.intLatticeGraph d) :=
    ⟨hd, hβ₀, hβ⟩
  exact exists_isIsingDLRMeasure (SimpleGraph.intLatticeGraph d) β h

/-- **Subcritical site Ising DLR existence and uniqueness**: for every $d \ge 2$,
$0 \le \beta < \beta_c(\mathbb{G}_d)$, and $h \in \mathbb{R}$, there exists a unique
infinite-volume Ising DLR measure on $\mathbb{G}_d$ (standard Lean axioms). -/
theorem existsUnique_isIsingDLRMeasure_site_of_lt_betaC {d : ℕ} (hd : 2 ≤ d) {β : ℝ}
    (hβ₀ : 0 ≤ β) (hβ : (β : EReal) < isingDLRBetaC (SimpleGraph.intLatticeGraph d)) (h : ℝ) :
    ∃! μ : Measure ((Fin d → ℤ) → Bool),
      IsIsingDLRMeasure (SimpleGraph.intLatticeGraph d) β h μ := by
  obtain ⟨μ, hμ⟩ := exists_isIsingDLRMeasure_site_of_lt_betaC hd hβ₀ hβ h
  exact ⟨μ, hμ, fun ν hν ↦ isIsingDLRMeasure_unique_of_lt_isingDLRBetaC hβ₀ hβ hν hμ⟩

/-- Ergonomic projection of the subcritical site Ising finitary coding representation for any
$\mu \in \mathcal{G}_{\mathrm{DLR}}(\mathbb{G}_d, \beta, h)$ ($d \ge 2$,
$0 \le \beta < \beta_c(\mathbb{G}_d)$). -/
@[megatheorem_corollary]
theorem exists_site_finitary_coding_of_isIsingDLRMeasure_lt_betaC {d : ℕ} (hd : 2 ≤ d) {β h : ℝ}
    (hβ₀ : 0 ≤ β) (hβ : (β : EReal) < isingDLRBetaC (SimpleGraph.intLatticeGraph d))
    {μ : Measure ((Fin d → ℤ) → Bool)}
    (hμ : IsIsingDLRMeasure (SimpleGraph.intLatticeGraph d) β h μ) :
    ∃ (n : ℕ) (_hn : 1 ≤ n) (p : PMF (Fin n))
      (decode : (Fin d → ℤ) → (ℕ → Fin n) → Bool)
      (seq : (Fin d → ℤ) → ℕ → ℕ)
      (c₀ ε₀ ε₁ α : ℝ),
      (∀ v : Fin d → ℤ, Measurable (decode v)) ∧
      SatisfiesStretchedExpLookback (Measure.infinitePi fun _ : ℕ ↦ p.toMeasure)
        (fun i x ↦ x i) decode seq c₀ ε₀ ε₁ ∧
      SatisfiesSiteConeDisjoint seq α ∧
      IsLatticeSiteTransInvariant (Measure.infinitePi fun _ : ℕ ↦ p.toMeasure) decode ∧
      Measure.map (fun (x : ℕ → Fin n) (v : Fin d → ℤ) ↦ decode v x)
        (Measure.infinitePi fun _ : ℕ ↦ p.toMeasure) = μ :=
  ((subcritical_site_ising_finitary_coding hd).2.2 β hβ₀ hβ h).2 μ hμ

/-- **Subcritical site translation invariance**: every subcritical site Ising DLR measure on
$\mathbb{G}_d$ ($d \ge 2$, $0 \le \beta < \beta_c(\mathbb{G}_d)$) is invariant under lattice
translations. -/
@[megatheorem_corollary]
theorem isLatticeSiteTransInvariant_of_isIsingDLRMeasure_lt_betaC {d : ℕ} (hd : 2 ≤ d) {β h : ℝ}
    (hβ₀ : 0 ≤ β) (hβ : (β : EReal) < isingDLRBetaC (SimpleGraph.intLatticeGraph d))
    {μ : Measure ((Fin d → ℤ) → Bool)}
    (hμ : IsIsingDLRMeasure (SimpleGraph.intLatticeGraph d) β h μ) :
    IsLatticeSiteTransInvariant μ (fun v ω ↦ ω v) := by
  obtain ⟨n, _, p, decode, _, _, _, _, _, hdec_meas, _, _, htrans, hpush⟩ :=
    exists_site_finitary_coding_of_isIsingDLRMeasure_lt_betaC hd hβ₀ hβ hμ
  rw [isLatticeSiteTransInvariant_def]
  intro z
  let Φ : (ℕ → Fin n) → ((Fin d → ℤ) → Bool) := fun x v ↦ decode v x
  have hΦ_meas : Measurable Φ := Measurable.of_eval hdec_meas
  have hshift_meas : Measurable (fun (ω : (Fin d → ℤ) → Bool) (v : Fin d → ℤ) ↦ ω (v + z)) :=
    Measurable.of_eval fun v ↦ measurable_pi_apply (v + z)
  have hid : (fun (ω : (Fin d → ℤ) → Bool) (v : Fin d → ℤ) ↦ ω v) = id := rfl
  rw [← hpush, hid, Measure.map_id, Measure.map_map hshift_meas hΦ_meas]
  rw [isLatticeSiteTransInvariant_def] at htrans
  exact htrans z

/-- **Subcritical site asymptotic decorrelation**: for every $d \ge 2$,
$0 \le \beta < \beta_c(\mathbb{G}_d)$, $h \in \mathbb{R}$, and
$\mu \in \mathcal{G}_{\mathrm{DLR}}(\mathbb{G}_d, \beta, h)$, spin covariances along the first
coordinate axis vanish as $n \to \infty$. -/
@[megatheorem_corollary]
theorem tendsto_cov_bool_axis_zero_of_isIsingDLRMeasure_lt_betaC {d : ℕ} (hd : 2 ≤ d) {β h : ℝ}
    (hβ₀ : 0 ≤ β) (hβ : (β : EReal) < isingDLRBetaC (SimpleGraph.intLatticeGraph d))
    {μ : Measure ((Fin d → ℤ) → Bool)}
    (hμ : IsIsingDLRMeasure (SimpleGraph.intLatticeGraph d) β h μ) :
    Tendsto (fun m : ℕ ↦
      μ.real {ω : (Fin d → ℤ) → Bool | ω 0 = true ∧
          ω (intAxisPoint d ⟨0, by omega⟩ (m : ℤ)) = true} -
        μ.real {ω : (Fin d → ℤ) → Bool | ω 0 = true} *
          μ.real {ω : (Fin d → ℤ) → Bool | ω (intAxisPoint d ⟨0, by omega⟩ (m : ℤ)) = true})
      atTop (𝓝 0) := by
  obtain ⟨n, _, p, decode, seq, c₀, ε₀, ε₁, α, hdec_meas, hlook, hcone, _, hpush⟩ :=
    exists_site_finitary_coding_of_isIsingDLRMeasure_lt_betaC hd hβ₀ hβ hμ
  let ν : Measure (ℕ → Fin n) := Measure.infinitePi fun _ : ℕ ↦ p.toMeasure
  let Φ : (ℕ → Fin n) → ((Fin d → ℤ) → Bool) := fun x v ↦ decode v x
  have hΦ_meas : Measurable Φ := Measurable.of_eval hdec_meas
  have hindep : iIndepFun (fun (i : ℕ) (x : ℕ → Fin n) ↦ x i) ν :=
    iIndepFun_infinitePi (P := fun _ : ℕ ↦ p.toMeasure) (X := fun _ a ↦ a) fun _ ↦ measurable_id
  have htend := tendsto_cov_bool_axis_zero_of_finitary_coding (d := d) (by omega) hindep
    (fun i ↦ measurable_pi_apply i) hlook hcone
  have hsing : ∀ v : Fin d → ℤ,
      μ.real {ω : (Fin d → ℤ) → Bool | ω v = true} =
        ν.real {x : ℕ → Fin n | decode v x = true} := fun v ↦ by
    have hms : MeasurableSet {ω : (Fin d → ℤ) → Bool | ω v = true} :=
      show MeasurableSet ((fun ω : (Fin d → ℤ) → Bool ↦ ω v) ⁻¹' {true}) from
        (measurable_pi_apply v) (measurableSet_singleton true)
    rw [← hpush, measureReal_def, Measure.map_apply hΦ_meas hms, ← measureReal_def]
    rfl
  have hpair : ∀ v : Fin d → ℤ,
      μ.real {ω : (Fin d → ℤ) → Bool | ω 0 = true ∧ ω v = true} =
        ν.real {x : ℕ → Fin n | decode 0 x = true ∧ decode v x = true} := fun v ↦ by
    have hms0 : MeasurableSet {ω : (Fin d → ℤ) → Bool | ω 0 = true} :=
      show MeasurableSet ((fun ω : (Fin d → ℤ) → Bool ↦ ω 0) ⁻¹' {true}) from
        (measurable_pi_apply (0 : Fin d → ℤ)) (measurableSet_singleton true)
    have hmsv : MeasurableSet {ω : (Fin d → ℤ) → Bool | ω v = true} :=
      show MeasurableSet ((fun ω : (Fin d → ℤ) → Bool ↦ ω v) ⁻¹' {true}) from
        (measurable_pi_apply v) (measurableSet_singleton true)
    have hms : MeasurableSet {ω : (Fin d → ℤ) → Bool | ω 0 = true ∧ ω v = true} :=
      hms0.inter hmsv
    rw [← hpush, measureReal_def, Measure.map_apply hΦ_meas hms, ← measureReal_def]
    rfl
  convert htend using 1
  ext m
  rw [hpair, hsing, hsing]

/-- Existence of a bond Ising DLR measure on $L(\mathbb{G}_d)$ ($d \ge 2$) for all
$0 \le \beta < \beta_c(L(\mathbb{G}_d))$ and $h \in \mathbb{R}$ (standard Lean axioms). -/
theorem exists_isIsingDLRMeasure_bond_of_lt_betaC {d : ℕ} (hd : 2 ≤ d) {β : ℝ} (hβ₀ : 0 ≤ β)
    (hβ : (β : EReal) < isingDLRBetaC (SimpleGraph.intLatticeGraph d).lineGraph) (h : ℝ) :
    ∃ μ : Measure ((SimpleGraph.intLatticeGraph d).edgeSet → Bool),
      IsIsingDLRMeasure (SimpleGraph.intLatticeGraph d).lineGraph β h μ := by
  have _ : 2 ≤ d ∧ 0 ≤ β ∧
      (β : EReal) < isingDLRBetaC (SimpleGraph.intLatticeGraph d).lineGraph :=
    ⟨hd, hβ₀, hβ⟩
  exact exists_isIsingDLRMeasure (SimpleGraph.intLatticeGraph d).lineGraph β h

/-- **Subcritical bond Ising DLR existence and uniqueness**: for every $d \ge 2$,
$0 \le \beta < \beta_c(L(\mathbb{G}_d))$, and $h \in \mathbb{R}$, there exists a unique
infinite-volume Ising DLR measure on $L(\mathbb{G}_d)$. -/
theorem existsUnique_isIsingDLRMeasure_bond_of_lt_betaC {d : ℕ} (hd : 2 ≤ d) {β : ℝ}
    (hβ₀ : 0 ≤ β) (hβ : (β : EReal) < isingDLRBetaC (SimpleGraph.intLatticeGraph d).lineGraph)
    (h : ℝ) :
    ∃! μ : Measure ((SimpleGraph.intLatticeGraph d).edgeSet → Bool),
      IsIsingDLRMeasure (SimpleGraph.intLatticeGraph d).lineGraph β h μ := by
  obtain ⟨μ, hμ⟩ := exists_isIsingDLRMeasure_bond_of_lt_betaC hd hβ₀ hβ h
  exact ⟨μ, hμ, fun ν hν ↦ isIsingDLRMeasure_unique_of_lt_isingDLRBetaC hβ₀ hβ hν hμ⟩

/-- Ergonomic projection of the subcritical bond Ising finitary coding representation on
$L(\mathbb{G}_d)$ ($d \ge 2$, $0 \le \beta < \beta_c(L(\mathbb{G}_d))$). -/
@[megatheorem_corollary]
theorem exists_bond_finitary_coding_of_isIsingDLRMeasure_lt_betaC {d : ℕ} (hd : 2 ≤ d) {β h : ℝ}
    (hβ₀ : 0 ≤ β) (hβ : (β : EReal) < isingDLRBetaC (SimpleGraph.intLatticeGraph d).lineGraph)
    {μ : Measure ((SimpleGraph.intLatticeGraph d).edgeSet → Bool)}
    (hμ : IsIsingDLRMeasure (SimpleGraph.intLatticeGraph d).lineGraph β h μ) :
    ∃ (n : ℕ) (_hn : 1 ≤ n) (p : PMF (Fin n))
      (decode : Sym2 (Fin d → ℤ) → (ℕ → Fin n) → Bool)
      (seq : Sym2 (Fin d → ℤ) → ℕ → ℕ)
      (c₀ ε₀ ε₁ α : ℝ),
      (∀ e : Sym2 (Fin d → ℤ), Measurable (decode e)) ∧
      SatisfiesStretchedExpLookback (Measure.infinitePi fun _ : ℕ ↦ p.toMeasure)
        (fun i x ↦ x i) decode seq c₀ ε₀ ε₁ ∧
      SatisfiesBondConeDisjoint seq α ∧
      IsLatticeBondTransInvariant (Measure.infinitePi fun _ : ℕ ↦ p.toMeasure) decode ∧
      Measure.map (fun (x : ℕ → Fin n) (e : (SimpleGraph.intLatticeGraph d).edgeSet) ↦
          decode e.1 x)
        (Measure.infinitePi fun _ : ℕ ↦ p.toMeasure) = μ :=
  ((subcritical_bond_ising_finitary_coding hd).2 β hβ₀ hβ h).2 μ hμ

/-- **Unconditional Antiferromagnetic Phase Multiplicity Below $\beta_c(\mathbb{G}_d)$**: for
every $d \ge 2$, there exists a negative inverse temperature $\beta < 0$ satisfying
$(\beta : \mathrm{EReal}) < \beta_c(\mathbb{G}_d)$ together with two distinct zero-field Ising DLR
measures $\mu_1 \ne \mu_2$ in $\mathcal{G}_{\mathrm{DLR}}(\mathbb{G}_d, \beta, 0)$, certifying
unconditionally that the hypothesis $0 \le \beta$ cannot be dropped from subcritical Ising DLR
uniqueness. -/
@[megatheorem_corollary]
theorem exists_neg_beta_lt_betaC_zero_field_nonunique {d : ℕ} (hd : 2 ≤ d) :
    ∃ (β : ℝ) (μ₁ μ₂ : Measure ((Fin d → ℤ) → Bool)),
      β < 0 ∧
      (β : EReal) < isingDLRBetaC (SimpleGraph.intLatticeGraph d) ∧
      IsIsingDLRMeasure (SimpleGraph.intLatticeGraph d) β 0 μ₁ ∧
      IsIsingDLRMeasure (SimpleGraph.intLatticeGraph d) β 0 μ₂ ∧
      μ₁ ≠ μ₂ := by
  have hlt_top := (subcritical_site_ising_finitary_coding hd).1
  have hzero_le := zero_le_isingDLRBetaC (SimpleGraph.intLatticeGraph d)
  have hne_bot : isingDLRBetaC (SimpleGraph.intLatticeGraph d) ≠ ⊥ := by
    intro hbot
    rw [hbot] at hzero_le
    exact not_lt_of_ge hzero_le (EReal.bot_lt_coe 0)
  lift isingDLRBetaC (SimpleGraph.intLatticeGraph d) to ℝ using ⟨hlt_top.ne, hne_bot⟩ with bc hbc
  have hbc_nonneg : 0 ≤ bc := EReal.coe_le_coe_iff.mp hzero_le
  let βpos : ℝ := bc + 1
  have hβpos : bc < βpos := by dsimp [βpos]; linarith
  have hβpos_gt : isingDLRBetaC (SimpleGraph.intLatticeGraph d) < (βpos : EReal) := by
    rw [← hbc]
    exact EReal.coe_lt_coe_iff.mpr hβpos
  obtain ⟨μ₁, μ₂, hμ₁, hμ₂, hne⟩ :=
    (subcritical_site_ising_finitary_coding hd).2.1 βpos hβpos_gt
  have hflip_meas := measurable_bipartiteSpinFlip d
  have hcomp_id : (bipartiteSpinFlip (d := d) ∘ bipartiteSpinFlip (d := d)) = id :=
    funext (bipartiteSpinFlip_involutive d)
  refine ⟨-βpos, Measure.map bipartiteSpinFlip μ₁, Measure.map bipartiteSpinFlip μ₂,
    by dsimp [βpos]; linarith, EReal.coe_lt_coe_iff.mpr (by dsimp [βpos]; linarith), ?_, ?_, ?_⟩
  · exact isIsingDLRMeasure_map_bipartiteSpinFlip_iff (d := d) (β := -βpos) (μ := μ₁) |>.mpr
      (by simpa only [neg_neg] using hμ₁)
  · exact isIsingDLRMeasure_map_bipartiteSpinFlip_iff (d := d) (β := -βpos) (μ := μ₂) |>.mpr
      (by simpa only [neg_neg] using hμ₂)
  · intro heq
    apply hne
    calc μ₁ = Measure.map (bipartiteSpinFlip (d := d) ∘ bipartiteSpinFlip (d := d)) μ₁ := by
            rw [hcomp_id, Measure.map_id]
      _ = Measure.map bipartiteSpinFlip (Measure.map bipartiteSpinFlip μ₁) :=
            (Measure.map_map hflip_meas hflip_meas).symm
      _ = Measure.map bipartiteSpinFlip (Measure.map bipartiteSpinFlip μ₂) := by rw [heq]
      _ = Measure.map (bipartiteSpinFlip (d := d) ∘ bipartiteSpinFlip (d := d)) μ₂ :=
            Measure.map_map hflip_meas hflip_meas
      _ = μ₂ := by rw [hcomp_id, Measure.map_id]

/-- Strict positivity $0 < h_c(2, \beta)$ on $\mathbb{Z}^2$ for every
$0 \le \beta < \beta_c(\mathbb{G}_2)$. -/
@[megatheorem_corollary]
theorem zero_lt_isingPlusCriticalField_two {β : ℝ} (hβ₀ : 0 ≤ β)
    (hβ : (β : EReal) < isingDLRBetaC (SimpleGraph.intLatticeGraph 2)) :
    (0 : EReal) < isingPlusCriticalField 2 β :=
  (higuchi_zhang_planar_sign_change_geodesic hβ₀ hβ).1

/-- **Zero-field subcritical $+$-cluster non-percolation on $\mathbb{Z}^2$**: for every
$0 \le \beta < \beta_c(\mathbb{G}_2)$, every zero-field Ising DLR measure
$\mu \in \mathcal{G}_{\mathrm{DLR}}(\mathbb{G}_2, \beta, 0)$ satisfies $\theta^+(\mu) = 0$. -/
@[megatheorem_corollary]
theorem intPlusPercolationProb_zero_field_eq_zero_two {β : ℝ} (hβ₀ : 0 ≤ β)
    (hβ : (β : EReal) < isingDLRBetaC (SimpleGraph.intLatticeGraph 2))
    {μ : Measure ((Fin 2 → ℤ) → Bool)}
    (hμ : IsIsingDLRMeasure (SimpleGraph.intLatticeGraph 2) β 0 μ) :
    intPlusPercolationProb μ = 0 :=
  intPlusPercolationProb_eq_zero_of_lt_isingPlusCriticalField
    (zero_lt_isingPlusCriticalField_two hβ₀ hβ) hμ

/-- **Zero-field subcritical planar sign-change geodesic tail bound**: for every
$0 \le \beta < \beta_c(\mathbb{G}_2)$, every zero-field Ising DLR measure
$\mu \in \mathcal{G}_{\mathrm{DLR}}(\mathbb{G}_2, \beta, 0)$ satisfies the exponential
linear-length sign-change geodesic tail bound. -/
@[megatheorem_corollary]
theorem satisfiesIntBondGeodesicTail_zero_field_two {β : ℝ} (hβ₀ : 0 ≤ β)
    (hβ : (β : EReal) < isingDLRBetaC (SimpleGraph.intLatticeGraph 2))
    {μ : Measure ((Fin 2 → ℤ) → Bool)}
    (hμ : IsIsingDLRMeasure (SimpleGraph.intLatticeGraph 2) β 0 μ) :
    ∃ c₁ c₂ c₃ : ℝ,
      SatisfiesIntBondGeodesicTail μ (fun e ω ↦ isingSignChangeEdgeWeight ω e) c₁ c₂ c₃ := by
  have h0 : ((|(0 : ℝ)| : ℝ) : EReal) < isingPlusCriticalField 2 β := by
    simpa using zero_lt_isingPlusCriticalField_two hβ₀ hβ
  exact (higuchi_zhang_planar_sign_change_geodesic hβ₀ hβ).2 0 h0 μ hμ

/-- **Subcritical planar sign-change geodesic tail bound for $|h| < h_c(2, \beta)$**: for every
$0 \le \beta < \beta_c(\mathbb{G}_2)$ and $|h| < h_c(2, \beta)$, every Ising DLR measure
$\mu \in \mathcal{G}_{\mathrm{DLR}}(\mathbb{G}_2, \beta, h)$ satisfies the exponential
linear-length sign-change geodesic tail bound. -/
@[megatheorem_corollary]
theorem satisfiesIntBondGeodesicTail_of_abs_lt_isingPlusCriticalField_two {β h : ℝ}
    (hβ₀ : 0 ≤ β) (hβ : (β : EReal) < isingDLRBetaC (SimpleGraph.intLatticeGraph 2))
    (hh : ((|h| : ℝ) : EReal) < isingPlusCriticalField 2 β)
    {μ : Measure ((Fin 2 → ℤ) → Bool)}
    (hμ : IsIsingDLRMeasure (SimpleGraph.intLatticeGraph 2) β h μ) :
    ∃ c₁ c₂ c₃ : ℝ,
      SatisfiesIntBondGeodesicTail μ (fun e ω ↦ isingSignChangeEdgeWeight ω e) c₁ c₂ c₃ :=
  (higuchi_zhang_planar_sign_change_geodesic hβ₀ hβ).2 h hh μ hμ

/-- **Positive external-field regime on $\mathbb{Z}^2$**: for every
$0 \le \beta < \beta_c(\mathbb{G}_2)$, there exists $h_0 > 0$ such that for all $h \in \mathbb{R}$
with $|h| \le h_0$ and every $\mu \in \mathcal{G}_{\mathrm{DLR}}(\mathbb{G}_2, \beta, h)$, one has
$\theta^+(\mu) = 0$ and the exponential linear-length sign-change geodesic tail bound holds. -/
@[megatheorem_corollary]
theorem exists_pos_field_intPlusPercolationProb_eq_zero_and_geodesicTail_two
    {β : ℝ} (hβ₀ : 0 ≤ β)
    (hβ : (β : EReal) < isingDLRBetaC (SimpleGraph.intLatticeGraph 2)) :
    ∃ h₀ : ℝ, 0 < h₀ ∧ ∀ (h : ℝ), |h| ≤ h₀ →
      ∀ μ : Measure ((Fin 2 → ℤ) → Bool),
        IsIsingDLRMeasure (SimpleGraph.intLatticeGraph 2) β h μ →
        intPlusPercolationProb μ = 0 ∧
          ∃ c₁ c₂ c₃ : ℝ,
            SatisfiesIntBondGeodesicTail μ (fun e ω ↦ isingSignChangeEdgeWeight ω e) c₁ c₂ c₃ := by
  have hpos : (0 : EReal) < isingPlusCriticalField 2 β :=
    zero_lt_isingPlusCriticalField_two hβ₀ hβ
  have hex : ∃ h₀ : ℝ, 0 < h₀ ∧ (h₀ : EReal) < isingPlusCriticalField 2 β := by
    cases hval : isingPlusCriticalField 2 β with
    | bot =>
      rw [hval] at hpos
      exact absurd hpos (not_lt_of_ge bot_le)
    | top =>
      exact ⟨1, zero_lt_one, EReal.coe_lt_top 1⟩
    | coe r =>
      rw [hval] at hpos
      have hr : 0 < r := EReal.coe_lt_coe_iff.mp hpos
      exact ⟨r / 2, half_pos hr, EReal.coe_lt_coe_iff.mpr (half_lt_self hr)⟩
  obtain ⟨h₀, hh₀_pos, hh₀_lt⟩ := hex
  refine ⟨h₀, hh₀_pos, fun h hh μ hμ ↦ ?_⟩
  have habs_lt : ((|h| : ℝ) : EReal) < isingPlusCriticalField 2 β :=
    (EReal.coe_le_coe_iff.mpr hh).trans_lt hh₀_lt
  have h_lt : (h : EReal) < isingPlusCriticalField 2 β :=
    (EReal.coe_le_coe_iff.mpr (le_abs_self h)).trans_lt habs_lt
  exact ⟨intPlusPercolationProb_eq_zero_of_lt_isingPlusCriticalField h_lt hμ,
    satisfiesIntBondGeodesicTail_of_abs_lt_isingPlusCriticalField_two hβ₀ hβ habs_lt hμ⟩

end Corollaries

/-! ### Section 3: Unconditional Base Cases and Sharpness Witnesses -/

section UnconditionalWitnesses

/-- **Planar $+$-cluster non-percolation for $|h| < h_c(2, \beta)$ (standard Lean axioms)**: for
every $\beta, h \in \mathbb{R}$ with $|h| < h_c(2, \beta)$, every Ising DLR measure
$\mu \in \mathcal{G}_{\mathrm{DLR}}(\mathbb{G}_2, \beta, h)$ satisfies $\theta^+(\mu) = 0$. -/
theorem intPlusPercolationProb_eq_zero_of_abs_lt_isingPlusCriticalField_two {β h : ℝ}
    (hh : ((|h| : ℝ) : EReal) < isingPlusCriticalField 2 β)
    {μ : Measure ((Fin 2 → ℤ) → Bool)}
    (hμ : IsIsingDLRMeasure (SimpleGraph.intLatticeGraph 2) β h μ) :
    intPlusPercolationProb μ = 0 := by
  have hle : (h : EReal) ≤ ((|h| : ℝ) : EReal) :=
    EReal.coe_le_coe_iff.mpr (le_abs_self h)
  exact intPlusPercolationProb_eq_zero_of_lt_isingPlusCriticalField (hle.trans_lt hh) hμ

private lemma mem_support_of_walk_one_le {u v : Fin 1 → ℤ}
    (q : (SimpleGraph.intLatticeGraph 1).Walk u v) {k : ℤ} (hu : u 0 ≤ k) (hv : k ≤ v 0) :
    (fun _ : Fin 1 ↦ k) ∈ q.support := by
  induction q with
  | @nil u =>
    have heq : u = fun _ ↦ k := by
      ext i; fin_cases i; exact le_antisymm hu hv
    exact heq ▸ SimpleGraph.Walk.start_mem_support _
  | @cons a b c hadj q' ih =>
    by_cases hkb : b 0 ≤ k
    · exact List.mem_cons_of_mem a (ih hkb hv)
    · have hstep : |a 0 - b 0| = 1 := by
        simpa [SimpleGraph.intLatticeGraph_adj, Fin.sum_univ_one] using hadj
      have ha_eq : a 0 = k := by
        rcases abs_cases (a 0 - b 0) with ⟨_, _⟩ | ⟨_, _⟩ <;> omega
      have heq : a = fun _ ↦ k := by
        ext i; fin_cases i; exact ha_eq
      exact heq ▸ List.mem_cons_self

private lemma mem_edges_of_walk_one_le {u v : Fin 1 → ℤ}
    (q : (SimpleGraph.intLatticeGraph 1).Walk u v) {k : ℤ} (hu : u 0 ≤ k) (hv : k + 1 ≤ v 0) :
    s(fun _ : Fin 1 ↦ k, fun _ : Fin 1 ↦ k + 1) ∈ q.edges := by
  induction q with
  | nil => omega
  | @cons a b c hadj q' ih =>
    by_cases hkb : b 0 ≤ k
    · exact List.mem_cons_of_mem _ (ih hkb hv)
    · have hstep : |a 0 - b 0| = 1 := by
        simpa [SimpleGraph.intLatticeGraph_adj, Fin.sum_univ_one] using hadj
      have ha_eq : a 0 = k := by
        rcases abs_cases (a 0 - b 0) with ⟨_, _⟩ | ⟨_, _⟩ <;> omega
      have hb_eq : b 0 = k + 1 := by
        rcases abs_cases (a 0 - b 0) with ⟨_, _⟩ | ⟨_, _⟩ <;> omega
      have ha : a = fun _ ↦ k := by ext i; fin_cases i; exact ha_eq
      have hb : b = fun _ ↦ k + 1 := by ext i; fin_cases i; exact hb_eq
      rw [SimpleGraph.Walk.edges_cons, List.mem_cons]
      left
      rw [ha, hb]

private lemma intPlusPercolationProb_one_eq_zero (β h' : ℝ)
    (μ : Measure ((Fin 1 → ℤ) → Bool))
    (hμ : IsIsingDLRMeasure (SimpleGraph.intLatticeGraph 1) β h' μ) :
    intPlusPercolationProb μ = 0 := by
  rw [isIsingDLRMeasure_def] at hμ
  have : IsProbabilityMeasure μ := hμ.1
  let p : ℝ := 1 / (1 + Real.exp (-2 * |β| * (|h'| + 2)))
  have hp₀ : 0 ≤ p := by positivity
  have hp_lt : p < 1 := by
    dsimp only [p]
    rw [div_lt_one (by positivity)]
    linarith [Real.exp_pos (-2 * |β| * (|h'| + 2))]
  have hker_le : ∀ (v : Fin 1 → ℤ) (ω : (Fin 1 → ℤ) → Bool),
      isingGraphCondProb (SimpleGraph.intLatticeGraph 1) β h' v ω true ≤ p := fun v ω ↦ by
    have hS_abs := abs_isingGraphNeighborSum_le (SimpleGraph.intLatticeGraph 1) v ω
    rw [SimpleGraph.intLatticeGraph_degree] at hS_abs
    have hS_le : |isingGraphNeighborSum (SimpleGraph.intLatticeGraph 1) v ω| ≤ 2 := by
      simpa using hS_abs
    have hlin_le : 2 * β * (h' + isingGraphNeighborSum (SimpleGraph.intLatticeGraph 1) v ω) ≤
        2 * |β| * (|h'| + 2) := by
      have h1 : |h' + isingGraphNeighborSum (SimpleGraph.intLatticeGraph 1) v ω| ≤ |h'| + 2 :=
        (abs_add_le _ _).trans (add_le_add le_rfl hS_le)
      calc 2 * β * (h' + isingGraphNeighborSum (SimpleGraph.intLatticeGraph 1) v ω)
          ≤ |2 * β * (h' + isingGraphNeighborSum (SimpleGraph.intLatticeGraph 1) v ω)| :=
            le_abs_self _
        _ = 2 * |β| * |h' + isingGraphNeighborSum (SimpleGraph.intLatticeGraph 1) v ω| := by
            rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
        _ ≤ 2 * |β| * (|h'| + 2) := mul_le_mul_of_nonneg_left h1 (by positivity)
    have hexp_ge : Real.exp (-2 * |β| * (|h'| + 2)) ≤
        Real.exp (-(2 * β * (h' + isingGraphNeighborSum (SimpleGraph.intLatticeGraph 1) v ω))) :=
      Real.exp_le_exp.mpr (by linarith)
    have hrew : isingGraphCondProb (SimpleGraph.intLatticeGraph 1) β h' v ω true =
        1 / (1 + Real.exp
          (-(2 * β * (h' + isingGraphNeighborSum (SimpleGraph.intLatticeGraph 1) v ω)))) := by
      rw [isingGraphCondProb_true]
      have he : Real.exp
          (-(2 * β * (h' + isingGraphNeighborSum (SimpleGraph.intLatticeGraph 1) v ω))) =
          Real.exp (-(β * (h' + isingGraphNeighborSum (SimpleGraph.intLatticeGraph 1) v ω))) /
            Real.exp (β * (h' + isingGraphNeighborSum (SimpleGraph.intLatticeGraph 1) v ω)) := by
        rw [← Real.exp_sub]; congr 1; ring
      rw [he]
      have hp_exp : Real.exp
          (β * (h' + isingGraphNeighborSum (SimpleGraph.intLatticeGraph 1) v ω)) ≠ 0 :=
        (Real.exp_pos _).ne'
      field_simp
    rw [hrew]
    dsimp only [p]
    exact one_div_le_one_div_of_le (by positivity) (by linarith)
  have hdom : ∀ (v : Fin 1 → ℤ) (A : Set ((Fin 1 → ℤ) → Bool)),
      MeasurableSet[spinComplementMeasurableSpace (fun u (ω : (Fin 1 → ℤ) → Bool) ↦ ω u) v] A →
      μ.real (A ∩ {ω : (Fin 1 → ℤ) → Bool | ω v = true}) ≤ p * μ.real A := fun v A hA ↦ by
    rw [hμ.2 v true A hA]
    have hmeas_A : MeasurableSet A :=
      (spinComplementMeasurableSpace_le (fun u ↦ measurable_pi_apply u) v) A hA
    have hint : IntegrableOn
        (fun ω ↦ isingGraphCondProb (SimpleGraph.intLatticeGraph 1) β h' v ω true) A μ :=
      (Integrable.of_bound
        (measurable_isingGraphCondProb _ β h' v true).aestronglyMeasurable 1
        (ae_of_all _ fun ω ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (isingGraphCondProb_nonneg _ β h' v ω true)]
          exact isingGraphCondProb_le_one _ β h' v ω true)).integrableOn
    calc ∫ ω in A, isingGraphCondProb (SimpleGraph.intLatticeGraph 1) β h' v ω true ∂μ
        ≤ ∫ _ω in A, p ∂μ :=
          setIntegral_mono_on hint (integrableOn_const (measure_ne_top μ A)) hmeas_A
            fun ω _ ↦ hker_le v ω
      _ = p * μ.real A := by rw [setIntegral_const, smul_eq_mul, mul_comm]
  have hbound : ∀ n : ℕ, intPlusPercolationProb μ ≤ 2 * p ^ (n + 1) := fun n ↦ by
    let Upos : Finset (Fin 1 → ℤ) := (Finset.Icc (0 : ℤ) (n : ℤ)).image (fun k _ ↦ k)
    let Uneg : Finset (Fin 1 → ℤ) := (Finset.Icc (-(n : ℤ)) 0).image (fun k _ ↦ k)
    have hinj : Function.Injective (fun (k : ℤ) (_ : Fin 1) ↦ k) :=
      fun k₁ k₂ h ↦ congr_fun h 0
    have hcard_pos : Upos.card = n + 1 := by
      rw [Finset.card_image_of_injective _ hinj, Int.card_Icc]
      omega
    have hcard_neg : Uneg.card = n + 1 := by
      rw [Finset.card_image_of_injective _ hinj, Int.card_Icc]
      omega
    have hsub : {σ : (Fin 1 → ℤ) → Bool | InInfiniteIntPlusCluster 1 σ 0} ⊆
        {σ : (Fin 1 → ℤ) → Bool | ∀ u ∈ Upos, σ u = true} ∪
          {σ : (Fin 1 → ℤ) → Bool | ∀ u ∈ Uneg, σ u = true} := by
      intro σ hσ
      obtain ⟨w, hdist, hw_mem⟩ :=
        (inInfiniteIntPlusCluster_iff_forall_exists_intL1Dist_ge.mp hσ) n
      obtain ⟨q, hq_plus⟩ := mem_intPlusCluster_iff.mp hw_mem
      have hdist_w : (w 0).natAbs = intL1Dist (0 : Fin 1 → ℤ) w := by
        rw [intL1Dist_zero_left, intL1Norm_def, Fin.sum_univ_one]
      have hcases : (n : ℤ) ≤ w 0 ∨ w 0 ≤ -(n : ℤ) := by omega
      rcases hcases with hpos | hneg
      · left
        intro u hu
        rcases Finset.mem_image.mp hu with ⟨k, hk, rfl⟩
        rw [Finset.mem_Icc] at hk
        exact hq_plus _ (mem_support_of_walk_one_le q hk.1 (hk.2.trans hpos))
      · right
        intro u hu
        rcases Finset.mem_image.mp hu with ⟨k, hk, rfl⟩
        rw [Finset.mem_Icc] at hk
        have hmem := mem_support_of_walk_one_le q.reverse (hneg.trans hk.1) hk.2
        rw [SimpleGraph.Walk.support_reverse, List.mem_reverse] at hmem
        exact hq_plus _ hmem
    have h1 : μ.real {σ : (Fin 1 → ℤ) → Bool | ∀ u ∈ Upos, σ u = true} ≤ p ^ (n + 1) := by
      simpa only [hcard_pos] using measureReal_all_true_le_pow hp₀ hdom Upos
    have h2 : μ.real {σ : (Fin 1 → ℤ) → Bool | ∀ u ∈ Uneg, σ u = true} ≤ p ^ (n + 1) := by
      simpa only [hcard_neg] using measureReal_all_true_le_pow hp₀ hdom Uneg
    rw [intPlusPercolationProb_def]
    calc μ.real {σ : (Fin 1 → ℤ) → Bool | InInfiniteIntPlusCluster 1 σ 0}
        ≤ μ.real ({σ : (Fin 1 → ℤ) → Bool | ∀ u ∈ Upos, σ u = true} ∪
            {σ : (Fin 1 → ℤ) → Bool | ∀ u ∈ Uneg, σ u = true}) :=
          measureReal_mono hsub (measure_ne_top μ _)
      _ ≤ μ.real {σ : (Fin 1 → ℤ) → Bool | ∀ u ∈ Upos, σ u = true} +
            μ.real {σ : (Fin 1 → ℤ) → Bool | ∀ u ∈ Uneg, σ u = true} :=
          measureReal_union_le _ _
      _ ≤ 2 * p ^ (n + 1) := by linarith
  have htend : Tendsto (fun n : ℕ ↦ 2 * p ^ (n + 1)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, mul_zero] using
      ((tendsto_pow_atTop_nhds_zero_of_lt_one hp₀ hp_lt).comp
        (tendsto_add_atTop_nat 1)).const_mul 2
  exact le_antisymm (ge_of_tendsto' htend hbound) (intPlusPercolationProb_nonneg μ)

/-- **One-dimensional critical field $h_c(1, \beta) = \top$ (standard Lean axioms)**: on
$\mathbb{Z}$, every Ising DLR measure at any $\beta, h' \in \mathbb{R}$ satisfies
$\theta^+(\mu) = 0$. -/
theorem isingPlusCriticalField_one_eq_top (β : ℝ) : isingPlusCriticalField 1 β = ⊤ := by
  rw [isingPlusCriticalField_def]
  refine eq_top_iff.mpr (le_sSup fun h' _ μ hμ ↦ ?_)
  exact intPlusPercolationProb_one_eq_zero β h' μ hμ

/-- **Strict positivity of the one-dimensional critical field (standard Lean axioms)**:
$0 < h_c(1, \beta)$ for every $\beta \in \mathbb{R}$. -/
theorem zero_lt_isingPlusCriticalField_one (β : ℝ) :
    (0 : EReal) < isingPlusCriticalField 1 β := by
  rw [isingPlusCriticalField_one_eq_top]
  exact EReal.coe_lt_top 0

private def oneDMonotoneWalk (a : ℤ) :
    (n : ℕ) → (SimpleGraph.intLatticeGraph 1).Walk (fun _ : Fin 1 ↦ a)
      (fun _ : Fin 1 ↦ a + (n : ℤ))
  | 0 => SimpleGraph.Walk.nil.copy rfl (by ext; simp)
  | n + 1 =>
    have hadj : (SimpleGraph.intLatticeGraph 1).Adj
        (fun _ : Fin 1 ↦ a) (fun _ : Fin 1 ↦ a + 1) := by
      rw [SimpleGraph.intLatticeGraph_adj, Fin.sum_univ_one]
      norm_num
    (SimpleGraph.Walk.cons hadj (oneDMonotoneWalk (a + 1) n)).copy rfl
      (by ext; simp; ring)

private lemma oneDMonotoneWalk_length (a : ℤ) (n : ℕ) :
    (oneDMonotoneWalk a n).length = n := by
  induction n generalizing a with
  | zero => simp [oneDMonotoneWalk]
  | succ n ih => simp [oneDMonotoneWalk, ih]

private lemma mem_edges_oneDMonotoneWalk {a : ℤ} {n : ℕ}
    {e : Sym2 (Fin 1 → ℤ)} (he : e ∈ (oneDMonotoneWalk a n).edges) :
    ∃ k : ℤ, a ≤ k ∧ k + 1 ≤ a + (n : ℤ) ∧
      e = s(fun _ : Fin 1 ↦ k, fun _ : Fin 1 ↦ k + 1) := by
  induction n generalizing a with
  | zero => simp [oneDMonotoneWalk] at he
  | succ n ih =>
    simp only [oneDMonotoneWalk, SimpleGraph.Walk.edges_copy,
      SimpleGraph.Walk.edges_cons, List.mem_cons] at he
    rcases he with rfl | he'
    · exact ⟨a, le_rfl, by omega, rfl⟩
    · obtain ⟨k, hk1, hk2, rfl⟩ := ih he'
      exact ⟨k, by omega, by omega, rfl⟩

private lemma nodup_edges_oneDMonotoneWalk (a : ℤ) (n : ℕ) :
    (oneDMonotoneWalk a n).edges.Nodup := by
  induction n generalizing a with
  | zero => simp [oneDMonotoneWalk]
  | succ n ih =>
    simp only [oneDMonotoneWalk, SimpleGraph.Walk.edges_copy,
      SimpleGraph.Walk.edges_cons, List.nodup_cons]
    refine ⟨fun hmem ↦ ?_, ih (a + 1)⟩
    obtain ⟨k, hk1, _, heq⟩ := mem_edges_oneDMonotoneWalk hmem
    have h_in : (fun _ : Fin 1 ↦ a) ∈ s(fun _ : Fin 1 ↦ k, fun _ : Fin 1 ↦ k + 1) := by
      rw [← heq]; exact Sym2.mem_mk_left _ _
    simp only [Sym2.mem_iff] at h_in
    rcases h_in with h | h
    · have := congr_fun h 0; omega
    · have := congr_fun h 0; omega

private lemma list_sum_map_le_of_nodup_subset {α : Type*} (t : α → ℝ) :
    ∀ {l₁ l₂ : List α}, l₁.Nodup → (∀ x ∈ l₁, x ∈ l₂) → (∀ x ∈ l₂, 0 ≤ t x) →
      (l₁.map t).sum ≤ (l₂.map t).sum
  | [], l₂, _, _, ht => by
    simp only [List.map_nil, List.sum_nil]
    exact List.sum_nonneg fun r hr ↦ by
      rcases List.mem_map.mp hr with ⟨x, hx, rfl⟩
      exact ht x hx
  | x :: xs, l₂, hnodup, hsub, ht => by
    classical
    rw [List.nodup_cons] at hnodup
    have hx_l₂ : x ∈ l₂ := hsub x List.mem_cons_self
    have hperm : l₂.Perm (x :: l₂.erase x) := List.perm_cons_erase hx_l₂
    have hsum_eq : (l₂.map t).sum = t x + ((l₂.erase x).map t).sum := by
      have := (hperm.map t).sum_eq
      simpa only [List.map_cons, List.sum_cons] using this
    have hsub' : ∀ y ∈ xs, y ∈ l₂.erase x := fun y hy ↦ by
      have hne : y ≠ x := fun heq ↦ hnodup.1 (heq ▸ hy)
      exact (List.mem_erase_of_ne hne).mpr (hsub y (List.mem_cons_of_mem x hy))
    have ht' : ∀ y ∈ l₂.erase x, 0 ≤ t y := fun y hy ↦ ht y (List.mem_of_mem_erase hy)
    have hih := list_sum_map_le_of_nodup_subset t hnodup.2 hsub' ht'
    simp only [List.map_cons, List.sum_cons, hsum_eq]
    linarith

private lemma exists_oneD_geodesic_walk (u v : Fin 1 → ℤ) :
    ∃ p : (SimpleGraph.intLatticeGraph 1).Walk u v,
      p.length = intL1Dist u v ∧ p.edges.Nodup ∧
        ∀ q : (SimpleGraph.intLatticeGraph 1).Walk u v, ∀ e ∈ p.edges, e ∈ q.edges := by
  have hle_case : ∀ a b : Fin 1 → ℤ, a 0 ≤ b 0 →
      ∃ p : (SimpleGraph.intLatticeGraph 1).Walk a b,
        p.length = intL1Dist a b ∧ p.edges.Nodup ∧
          ∀ q : (SimpleGraph.intLatticeGraph 1).Walk a b, ∀ e ∈ p.edges, e ∈ q.edges :=
    fun a b hab ↦ by
      let n : ℕ := (b 0 - a 0).toNat
      have ha : (fun _ : Fin 1 ↦ a 0) = a := by ext i; fin_cases i; rfl
      have hb : (fun _ : Fin 1 ↦ a 0 + (n : ℤ)) = b := by
        ext i; fin_cases i; dsimp [n]; omega
      let p := (oneDMonotoneWalk (a 0) n).copy ha hb
      refine ⟨p, ?_, ?_, fun q e he ↦ ?_⟩
      · rw [SimpleGraph.Walk.length_copy, oneDMonotoneWalk_length, intL1Dist_def, intL1Norm_def,
          Fin.sum_univ_one]
        dsimp [n]; omega
      · rw [SimpleGraph.Walk.edges_copy]
        exact nodup_edges_oneDMonotoneWalk (a 0) n
      · rw [SimpleGraph.Walk.edges_copy] at he
        obtain ⟨k, hk1, hk2, rfl⟩ := mem_edges_oneDMonotoneWalk he
        exact mem_edges_of_walk_one_le q hk1 (by dsimp [n] at hk2; omega)
  rcases le_total (u 0) (v 0) with huv | hvu
  · exact hle_case u v huv
  · obtain ⟨p, hlen, hnodup, hsub⟩ := hle_case v u hvu
    refine ⟨p.reverse, ?_, ?_, fun q e he ↦ ?_⟩
    · rw [SimpleGraph.Walk.length_reverse, hlen, intL1Dist_comm]
    · rw [SimpleGraph.Walk.edges_reverse, List.nodup_reverse]
      exact hnodup
    · rw [SimpleGraph.Walk.edges_reverse, List.mem_reverse] at he
      have hmem := hsub q.reverse e he
      rwa [SimpleGraph.Walk.edges_reverse, List.mem_reverse] at hmem

/-- **One-dimensional universal geodesic tail bound (standard Lean axioms)**: for every Borel
measure $\mu$ on $\Omega_{\mathbb{Z}}$, the sign-change edge weight satisfies the exponential
linear-length geodesic tail bound with $(c_1, c_2, c_3) = (1, 1, 1)$. -/
theorem satisfiesIntBondGeodesicTail_one
    (μ : Measure ((Fin 1 → ℤ) → Bool)) :
    SatisfiesIntBondGeodesicTail μ (fun e ω ↦ isingSignChangeEdgeWeight ω e) 1 1 1 := by
  rw [satisfiesIntBondGeodesicTail_def]
  refine ⟨zero_lt_one, zero_lt_one, zero_lt_one, fun u v ↦ ?_⟩
  obtain ⟨p, hlen, hnodup, hsub⟩ := exists_oneD_geodesic_walk u v
  have hempty : {ω : (Fin 1 → ℤ) → Bool | ¬ ∃ p : (SimpleGraph.intLatticeGraph 1).Walk u v,
      IsIntBondGeodesic (fun e ↦ isingSignChangeEdgeWeight ω e) p ∧
        (p.length : ℝ) ≤ 1 * (intL1Dist u v : ℝ)} = ∅ := by
    refine Set.eq_empty_iff_forall_notMem.mpr fun ω hω ↦ hω ⟨p, ?_, ?_⟩
    · rw [isIntBondGeodesic_def]
      intro q
      rw [intWalkBondPassageTime_def, intWalkBondPassageTime_def]
      exact list_sum_map_le_of_nodup_subset (isingSignChangeEdgeWeight ω) hnodup (hsub q)
        fun e _ ↦ isingSignChangeEdgeWeight_nonneg ω e
    · rw [hlen, one_mul]
  rw [hempty, measureReal_empty]
  positivity

private lemma exists_geodesic_constConfig (d : ℕ) (b : Bool) (u v : Fin d → ℤ) :
    ∃ p : (SimpleGraph.intLatticeGraph d).Walk u v,
      IsIntBondGeodesic (isingSignChangeEdgeWeight (fun _ ↦ b)) p ∧
        (p.length : ℝ) ≤ 1 * (intL1Dist u v : ℝ) := by
  obtain ⟨p, hp⟩ := SimpleGraph.exists_walk_length_eq_intL1Dist u v
  refine ⟨p, ?_, by rw [hp, one_mul]⟩
  rw [isIntBondGeodesic_def]
  intro q
  have hp0 : intWalkBondPassageTime (isingSignChangeEdgeWeight (fun _ ↦ b)) p = 0 := by
    rw [intWalkBondPassageTime_def]
    have hmap : ∀ e ∈ p.edges, isingSignChangeEdgeWeight (fun _ : Fin d → ℤ ↦ b) e = 0 := by
      intro e _
      induction e using Sym2.ind with
      | _ x y => simp [isingSignChangeWeight_def]
    rw [List.map_congr_left hmap, List.map_const', List.sum_replicate, smul_zero]
  have hq_nonneg :
      0 ≤ intWalkBondPassageTime (isingSignChangeEdgeWeight (fun _ ↦ b)) q := by
    rw [intWalkBondPassageTime_def]
    refine List.sum_nonneg fun r hr ↦ ?_
    rcases List.mem_map.mp hr with ⟨e, _, rfl⟩
    exact isingSignChangeEdgeWeight_nonneg _ e
  linarith

/-- **Phase-coexistence mixture geodesic witness (standard Lean axioms)**: for every dimension
$d \in \mathbb{N}$, the symmetric mixture `isingPhaseCoexistenceMixture d` satisfies the
exponential linear-length sign-change geodesic tail bound with constants $(1, 1, 1)$. -/
theorem satisfiesIntBondGeodesicTail_isingPhaseCoexistenceMixture (d : ℕ) :
    SatisfiesIntBondGeodesicTail (isingPhaseCoexistenceMixture d)
      (fun e ω ↦ isingSignChangeEdgeWeight ω e) 1 1 1 := by
  rw [satisfiesIntBondGeodesicTail_def]
  refine ⟨zero_lt_one, zero_lt_one, zero_lt_one, fun u v ↦ ?_⟩
  let B : Set ((Fin d → ℤ) → Bool) := {ω : (Fin d → ℤ) → Bool |
    ¬ ∃ p : (SimpleGraph.intLatticeGraph d).Walk u v,
        IsIntBondGeodesic (fun e ↦ isingSignChangeEdgeWeight ω e) p ∧
          (p.length : ℝ) ≤ 1 * (intL1Dist u v : ℝ)}
  have hnot_true : (fun _ : Fin d → ℤ ↦ true) ∉ B :=
    fun h ↦ h (exists_geodesic_constConfig d true u v)
  have hnot_false : (fun _ : Fin d → ℤ ↦ false) ∉ B :=
    fun h ↦ h (exists_geodesic_constConfig d false u v)
  have hzero : (isingPhaseCoexistenceMixture d).real B = 0 := by
    rw [measureReal_def, isingPhaseCoexistenceMixture_def, add_apply,
      smul_apply, smul_apply, Measure.dirac_apply, Measure.dirac_apply,
      Set.indicator_of_notMem hnot_true, Set.indicator_of_notMem hnot_false]
    simp
  rw [hzero]
  positivity

private def planarCheckerboardConfig (u : Fin 2 → ℤ) : Bool :=
  decide ((u 0 + u 1) % 2 = 0)

private lemma isingSignChangeEdgeWeight_checkerboard {x y : Fin 2 → ℤ}
    (hadj : (SimpleGraph.intLatticeGraph 2).Adj x y) :
    isingSignChangeEdgeWeight planarCheckerboardConfig s(x, y) = 1 := by
  rw [SimpleGraph.intLatticeGraph_adj, Fin.sum_univ_two] at hadj
  have hne : ((x 0 + x 1) % 2 = 0) ↔ ((y 0 + y 1) % 2 ≠ 0) := by
    rcases abs_cases (x 0 - y 0) with ⟨_, _⟩ | ⟨_, _⟩ <;>
      rcases abs_cases (x 1 - y 1) with ⟨_, _⟩ | ⟨_, _⟩ <;> omega
  have hbne : planarCheckerboardConfig x ≠ planarCheckerboardConfig y := by
    by_cases hx : (x 0 + x 1) % 2 = 0
    · simp [planarCheckerboardConfig, hx, hne.mp hx]
    · have hy : (y 0 + y 1) % 2 = 0 := by
        by_contra hyn
        exact hx (hne.mpr hyn)
      simp [planarCheckerboardConfig, hx, hy]
  simp [isingSignChangeWeight_def, hbne]

private lemma walk_passageTime_checkerboard {u v : Fin 2 → ℤ}
    (q : (SimpleGraph.intLatticeGraph 2).Walk u v) :
    intWalkBondPassageTime (isingSignChangeEdgeWeight planarCheckerboardConfig) q =
      (q.length : ℝ) := by
  induction q with
  | nil => simp [intWalkBondPassageTime_def]
  | @cons a b c hadj q' ih =>
    rw [intWalkBondPassageTime_def, SimpleGraph.Walk.edges_cons, List.map_cons, List.sum_cons,
      ← intWalkBondPassageTime_def, ih, isingSignChangeEdgeWeight_checkerboard hadj,
      SimpleGraph.Walk.length_cons]
    push_cast
    ring

/-- **Nonconstant planar checkerboard geodesic witness (standard Lean axioms)**: there exists a
spin configuration $\sigma \in \Omega_{\mathbb{Z}^2}$ with a strictly positive sign-change edge
such that $\delta_\sigma$ satisfies the exponential linear-length sign-change geodesic tail bound
with constants $(1, 1, 1)$. -/
theorem exists_nonconstant_dirac_satisfiesIntBondGeodesicTail_two :
    ∃ σ : (Fin 2 → ℤ) → Bool,
      (∃ e ∈ (SimpleGraph.intLatticeGraph 2).edgeSet, isingSignChangeEdgeWeight σ e = 1) ∧
      SatisfiesIntBondGeodesicTail (Measure.dirac σ)
        (fun e ω ↦ isingSignChangeEdgeWeight ω e) 1 1 1 := by
  refine ⟨planarCheckerboardConfig, ?_, ?_⟩
  · have hadj : (SimpleGraph.intLatticeGraph 2).Adj 0 (intAxisPoint 2 0 1) := by
      rw [SimpleGraph.intLatticeGraph_adj, Fin.sum_univ_two]
      simp
    exact ⟨s(0, intAxisPoint 2 0 1), hadj, isingSignChangeEdgeWeight_checkerboard hadj⟩
  · rw [satisfiesIntBondGeodesicTail_def]
    refine ⟨zero_lt_one, zero_lt_one, zero_lt_one, fun u v ↦ ?_⟩
    have hex : ∃ p : (SimpleGraph.intLatticeGraph 2).Walk u v,
        IsIntBondGeodesic (isingSignChangeEdgeWeight planarCheckerboardConfig) p ∧
          (p.length : ℝ) ≤ 1 * (intL1Dist u v : ℝ) := by
      obtain ⟨p, hp⟩ := SimpleGraph.exists_walk_length_eq_intL1Dist u v
      refine ⟨p, ?_, by rw [hp, one_mul]⟩
      rw [isIntBondGeodesic_def]
      intro q
      rw [walk_passageTime_checkerboard p, walk_passageTime_checkerboard q, hp]
      exact_mod_cast SimpleGraph.intL1Dist_le_walk_length q
    have hnot : planarCheckerboardConfig ∉ {ω : (Fin 2 → ℤ) → Bool |
        ¬ ∃ p : (SimpleGraph.intLatticeGraph 2).Walk u v,
          IsIntBondGeodesic (fun e ↦ isingSignChangeEdgeWeight ω e) p ∧
            (p.length : ℝ) ≤ 1 * (intL1Dist u v : ℝ)} := fun h ↦ h hex
    rw [measureReal_def, Measure.dirac_apply, Set.indicator_of_notMem hnot, ENNReal.toReal_zero]
    positivity

private def planarEscalatingDetourConfig (u : Fin 2 → ℤ) : Bool :=
  decide (∃ n ∈ Finset.Icc 1 (u 0).natAbs,
    (u 0 = 4 * (n : ℤ) ^ 2 ∧ 0 ≤ u 1 ∧ u 1 ≤ (n : ℤ) ^ 2) ∨
    (u 1 = (n : ℤ) ^ 2 ∧ 4 * (n : ℤ) ^ 2 ≤ u 0 ∧ u 0 ≤ 4 * (n : ℤ) ^ 2 + 2 * (n : ℤ)) ∨
    (u 0 = 4 * (n : ℤ) ^ 2 + 2 * (n : ℤ) ∧ 0 ≤ u 1 ∧ u 1 ≤ (n : ℤ) ^ 2))

private lemma planarEscalatingDetourConfig_eq_true_of_mem {n : ℕ} (hn : 1 ≤ n)
    {u : Fin 2 → ℤ}
    (hu : (u 0 = 4 * (n : ℤ) ^ 2 ∧ 0 ≤ u 1 ∧ u 1 ≤ (n : ℤ) ^ 2) ∨
      (u 1 = (n : ℤ) ^ 2 ∧ 4 * (n : ℤ) ^ 2 ≤ u 0 ∧ u 0 ≤ 4 * (n : ℤ) ^ 2 + 2 * (n : ℤ)) ∨
      (u 0 = 4 * (n : ℤ) ^ 2 + 2 * (n : ℤ) ∧ 0 ≤ u 1 ∧ u 1 ≤ (n : ℤ) ^ 2)) :
    planarEscalatingDetourConfig u = true := by
  simp only [planarEscalatingDetourConfig, decide_eq_true_eq, Finset.mem_Icc]
  have h4 : 4 * (n : ℤ) ^ 2 ≤ u 0 := by rcases hu with h | h | h <;> nlinarith
  have hn_le : n ≤ (u 0).natAbs := by
    have hn_le_sq : (n : ℤ) ≤ 4 * (n : ℤ) ^ 2 := by nlinarith
    omega
  exact ⟨n, ⟨hn, hn_le⟩, hu⟩

private lemma planarEscalatingDetourConfig_mid_eq {n : ℕ} (hn : 1 ≤ n) {u : Fin 2 → ℤ}
    (hcfg : planarEscalatingDetourConfig u = true)
    (hu0 : u 0 = 4 * (n : ℤ) ^ 2 + (n : ℤ)) :
    u 1 = (n : ℤ) ^ 2 := by
  simp only [planarEscalatingDetourConfig, decide_eq_true_eq, Finset.mem_Icc] at hcfg
  rcases hcfg with ⟨m, hm, hclause⟩
  have hm_bounds : 4 * (m : ℤ) ^ 2 ≤ u 0 ∧ u 0 ≤ 4 * (m : ℤ) ^ 2 + 2 * (m : ℤ) := by
    rcases hclause with h | h | h <;> omega
  have hm_eq : m = n := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have : (m : ℤ) + 1 ≤ (n : ℤ) := by exact_mod_cast hlt
      nlinarith
    · have : (n : ℤ) + 1 ≤ (m : ℤ) := by exact_mod_cast hgt
      nlinarith
  subst hm_eq
  rcases hclause with ⟨h0, _⟩ | ⟨h1, _⟩ | ⟨h0, _⟩
  · omega
  · exact h1
  · omega

private lemma planarEscalatingDetourConfig_walk_contains_mid {n : ℕ} (hn : 1 ≤ n)
    {a c : Fin 2 → ℤ} (q : (SimpleGraph.intLatticeGraph 2).Walk a c)
    (ha : a 0 ≤ 4 * (n : ℤ) ^ 2 + (n : ℤ))
    (hc : 4 * (n : ℤ) ^ 2 + (n : ℤ) ≤ c 0)
    (hq : ∀ x ∈ q.support, planarEscalatingDetourConfig x = true) :
    (![4 * (n : ℤ) ^ 2 + (n : ℤ), (n : ℤ) ^ 2] : Fin 2 → ℤ) ∈ q.support := by
  induction q with
  | @nil a =>
    have ha0 : a 0 = 4 * (n : ℤ) ^ 2 + (n : ℤ) := le_antisymm ha hc
    have ha1 : a 1 = (n : ℤ) ^ 2 :=
      planarEscalatingDetourConfig_mid_eq hn (hq a (SimpleGraph.Walk.start_mem_support _)) ha0
    have heq : a = (![4 * (n : ℤ) ^ 2 + (n : ℤ), (n : ℤ) ^ 2] : Fin 2 → ℤ) := by
      ext i; fin_cases i <;> simp [ha0, ha1]
    exact heq ▸ SimpleGraph.Walk.start_mem_support _
  | @cons a b c hadj q' ih =>
    have ha_det : planarEscalatingDetourConfig a = true := hq a List.mem_cons_self
    have hq' : ∀ x ∈ q'.support, planarEscalatingDetourConfig x = true :=
      fun x hx ↦ hq x (List.mem_cons_of_mem a hx)
    rcases (by omega : a 0 = 4 * (n : ℤ) ^ 2 + (n : ℤ) ∨ a 0 ≤ 4 * (n : ℤ) ^ 2 + (n : ℤ) - 1) with
      ha_eq | ha_lt
    · have ha1 : a 1 = (n : ℤ) ^ 2 := planarEscalatingDetourConfig_mid_eq hn ha_det ha_eq
      have heq : a = (![4 * (n : ℤ) ^ 2 + (n : ℤ), (n : ℤ) ^ 2] : Fin 2 → ℤ) := by
        ext i; fin_cases i <;> simp [ha_eq, ha1]
      exact heq ▸ List.mem_cons_self
    · have hstep_le : |a 0 - b 0| ≤ 1 := by
        rw [SimpleGraph.intLatticeGraph_adj, Fin.sum_univ_two] at hadj
        have h1nonneg : 0 ≤ |a 1 - b 1| := abs_nonneg _
        linarith
      have hb0 : b 0 ≤ 4 * (n : ℤ) ^ 2 + (n : ℤ) := by
        have habs := abs_le.mp hstep_le
        omega
      exact List.mem_cons_of_mem a (ih hb0 hc hq')

private def planarHorizWalk (x₀ y : ℤ) :
    (k : ℕ) → (SimpleGraph.intLatticeGraph 2).Walk ![x₀, y] ![x₀ + (k : ℤ), y]
  | 0 => SimpleGraph.Walk.nil.copy rfl (by ext i; fin_cases i <;> simp)
  | k + 1 =>
    have hadj : (SimpleGraph.intLatticeGraph 2).Adj ![x₀, y] ![x₀ + 1, y] := by
      rw [SimpleGraph.intLatticeGraph_adj, Fin.sum_univ_two]
      norm_num
    (SimpleGraph.Walk.cons hadj (planarHorizWalk (x₀ + 1) y k)).copy rfl
      (by
        ext i
        fin_cases i
        · simp; ring
        · simp)

private def planarVertWalk (x y₀ : ℤ) :
    (k : ℕ) → (SimpleGraph.intLatticeGraph 2).Walk ![x, y₀] ![x, y₀ + (k : ℤ)]
  | 0 => SimpleGraph.Walk.nil.copy rfl (by ext i; fin_cases i <;> simp)
  | k + 1 =>
    have hadj : (SimpleGraph.intLatticeGraph 2).Adj ![x, y₀] ![x, y₀ + 1] := by
      rw [SimpleGraph.intLatticeGraph_adj, Fin.sum_univ_two]
      norm_num
    (SimpleGraph.Walk.cons hadj (planarVertWalk x (y₀ + 1) k)).copy rfl
      (by
        ext i
        fin_cases i
        · simp
        · simp; ring)

private lemma mem_support_planarHorizWalk {x₀ y : ℤ} {k : ℕ} {u : Fin 2 → ℤ}
    (hu : u ∈ (planarHorizWalk x₀ y k).support) :
    u 1 = y ∧ x₀ ≤ u 0 ∧ u 0 ≤ x₀ + (k : ℤ) := by
  induction k generalizing x₀ with
  | zero =>
    simp only [planarHorizWalk, SimpleGraph.Walk.support_copy, SimpleGraph.Walk.support_nil,
      List.mem_singleton] at hu
    subst hu
    simp
  | succ k ih =>
    simp only [planarHorizWalk, SimpleGraph.Walk.support_copy, SimpleGraph.Walk.support_cons,
      List.mem_cons] at hu
    rcases hu with rfl | hu'
    · refine ⟨rfl, le_rfl, ?_⟩; dsimp; omega
    · obtain ⟨h1, h2, h3⟩ := ih hu'
      exact ⟨h1, by omega, by omega⟩

private lemma mem_support_planarVertWalk {x y₀ : ℤ} {k : ℕ} {u : Fin 2 → ℤ}
    (hu : u ∈ (planarVertWalk x y₀ k).support) :
    u 0 = x ∧ y₀ ≤ u 1 ∧ u 1 ≤ y₀ + (k : ℤ) := by
  induction k generalizing y₀ with
  | zero =>
    simp only [planarVertWalk, SimpleGraph.Walk.support_copy, SimpleGraph.Walk.support_nil,
      List.mem_singleton] at hu
    subst hu
    simp
  | succ k ih =>
    simp only [planarVertWalk, SimpleGraph.Walk.support_copy, SimpleGraph.Walk.support_cons,
      List.mem_cons] at hu
    rcases hu with rfl | hu'
    · refine ⟨rfl, le_rfl, ?_⟩; dsimp; omega
    · obtain ⟨h0, h2, h3⟩ := ih hu'
      exact ⟨h0, by omega, by omega⟩

private lemma walk_passageTime_eq_zero_of_all_true (cfg : (Fin 2 → ℤ) → Bool)
    {u v : Fin 2 → ℤ} (p : (SimpleGraph.intLatticeGraph 2).Walk u v)
    (hp : ∀ x ∈ p.support, cfg x = true) :
    intWalkBondPassageTime (isingSignChangeEdgeWeight cfg) p = 0 := by
  rw [intWalkBondPassageTime_def]
  have hmap : ∀ e ∈ p.edges, isingSignChangeEdgeWeight cfg e = 0 := fun e he ↦ by
    induction e using Sym2.ind with
    | _ a b =>
      simp [isingSignChangeWeight_def,
        hp a (SimpleGraph.Walk.fst_mem_support_of_mem_edges _ he),
        hp b (SimpleGraph.Walk.snd_mem_support_of_mem_edges _ he)]
  rw [List.map_congr_left hmap, List.map_const', List.sum_replicate, smul_zero]

private lemma all_true_of_walk_passageTime_eq_zero (cfg : (Fin 2 → ℤ) → Bool)
    {u v : Fin 2 → ℤ} (q : (SimpleGraph.intLatticeGraph 2).Walk u v)
    (hu : cfg u = true)
    (hq : intWalkBondPassageTime (isingSignChangeEdgeWeight cfg) q = 0) :
    ∀ x ∈ q.support, cfg x = true := by
  have hlist : ∀ l : List ℝ, (∀ x ∈ l, 0 ≤ x) → l.sum = 0 → ∀ x ∈ l, x = 0 := by
    intro l hl hsum x hx
    induction l with
    | nil => cases hx
    | cons a t ih =>
      have ha : 0 ≤ a := hl a List.mem_cons_self
      have ht : 0 ≤ t.sum := List.sum_nonneg fun y hy ↦ hl y (List.mem_cons_of_mem a hy)
      simp only [List.sum_cons] at hsum
      rcases List.mem_cons.mp hx with rfl | hxt
      · linarith
      · exact ih (fun y hy ↦ hl y (List.mem_cons_of_mem a hy)) (by linarith) hxt
  have hq_edges : ∀ e ∈ q.edges, isingSignChangeEdgeWeight cfg e = 0 := fun e he ↦ by
    rw [intWalkBondPassageTime_def] at hq
    exact hlist _ (fun r hr ↦ by
      rcases List.mem_map.mp hr with ⟨e', _, rfl⟩
      exact isingSignChangeEdgeWeight_nonneg _ e') hq _ (List.mem_map.mpr ⟨e, he, rfl⟩)
  have hwalk : ∀ (a c : Fin 2 → ℤ) (r : (SimpleGraph.intLatticeGraph 2).Walk a c),
      cfg a = true → (∀ e ∈ r.edges, isingSignChangeEdgeWeight cfg e = 0) →
      ∀ x ∈ r.support, cfg x = true := fun a c r ↦ by
    induction r with
    | nil =>
      intro ha _ x hx
      simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hx
      exact hx ▸ ha
    | @cons a b c _ r' ih =>
      intro ha hr_edges x hx
      have hqb : cfg b = true := by
        have he0 := hr_edges s(a, b) List.mem_cons_self
        simp only [isingSignChangeEdgeWeight_mk, isingSignChangeWeight_def, ha] at he0
        cases hb : cfg b
        · rw [hb] at he0; norm_num at he0
        · rfl
      simp only [SimpleGraph.Walk.support_cons, List.mem_cons] at hx
      rcases hx with rfl | hx'
      · exact ha
      · exact ih hqb (fun e he ↦ hr_edges e (List.mem_cons_of_mem _ he)) x hx'
  exact hwalk u v q hu hq_edges

/-- **Failure of geodesic tail without subcriticality (standard Lean axioms)**: there exists a
Borel probability measure $\mu$ on $\Omega_{\mathbb{Z}^2}$ (specifically the Dirac mass at an
escalating U-shaped channel configuration) for which no constants $c_1, c_2, c_3 > 0$ satisfy the
exponential linear-length sign-change geodesic tail bound. -/
theorem exists_measure_not_exists_satisfiesIntBondGeodesicTail_two :
    ∃ (μ : Measure ((Fin 2 → ℤ) → Bool)), IsProbabilityMeasure μ ∧
      ¬ ∃ c₁ c₂ c₃ : ℝ,
        SatisfiesIntBondGeodesicTail μ (fun e ω ↦ isingSignChangeEdgeWeight ω e) c₁ c₂ c₃ := by
  refine ⟨Measure.dirac planarEscalatingDetourConfig, inferInstance, ?_⟩
  rintro ⟨c₁, c₂, c₃, htail⟩
  rw [satisfiesIntBondGeodesicTail_def] at htail
  rcases htail with ⟨hc₁, _hc₂, hc₃, hbound⟩
  have htend_exp : Tendsto (fun n : ℕ ↦ c₂ * Real.exp (-c₃ * (2 * (n : ℝ)))) atTop (𝓝 0) := by
    have hneg : Tendsto (fun n : ℕ ↦ -c₃ * (2 * (n : ℝ))) atTop atBot := by
      have hpos : Tendsto (fun n : ℕ ↦ c₃ * (2 * (n : ℝ))) atTop atTop :=
        (tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num : (0 : ℝ) < 2)).const_mul_atTop
          hc₃
      simpa only [Function.comp_def, neg_mul] using Filter.tendsto_neg_atTop_atBot.comp hpos
    simpa only [Function.comp_def, mul_zero] using (Real.tendsto_exp_atBot.comp hneg).const_mul c₂
  have hev_lt : ∀ᶠ n : ℕ in atTop, c₂ * Real.exp (-c₃ * (2 * (n : ℝ))) < 1 :=
    htend_exp.eventually (Iio_mem_nhds zero_lt_one)
  have hev_c1 : ∀ᶠ n : ℕ in atTop, c₁ < (n : ℝ) :=
    tendsto_natCast_atTop_atTop.eventually_gt_atTop c₁
  have hev_ge1 : ∀ᶠ n : ℕ in atTop, 1 ≤ n := eventually_ge_atTop 1
  obtain ⟨n, hn1, hnc₁, hn_exp⟩ := (hev_ge1.and (hev_c1.and hev_lt)).exists
  let u₀ : Fin 2 → ℤ := ![4 * (n : ℤ) ^ 2, 0]
  let u₁ : Fin 2 → ℤ := ![4 * (n : ℤ) ^ 2, (n : ℤ) ^ 2]
  let u₂ : Fin 2 → ℤ := ![4 * (n : ℤ) ^ 2 + 2 * (n : ℤ), (n : ℤ) ^ 2]
  let u₃ : Fin 2 → ℤ := ![4 * (n : ℤ) ^ 2 + 2 * (n : ℤ), 0]
  let uₘ : Fin 2 → ℤ := ![4 * (n : ℤ) ^ 2 + (n : ℤ), (n : ℤ) ^ 2]
  have hdist : intL1Dist u₀ u₃ = 2 * n := by
    rw [intL1Dist_def, intL1Norm_def, Fin.sum_univ_two]
    dsimp [u₀, u₃]
    have h0 : 4 * (n : ℤ) ^ 2 - (4 * (n : ℤ) ^ 2 + 2 * (n : ℤ)) = -(((2 * n : ℕ) : ℤ)) := by
      push_cast; ring
    rw [h0, Int.natAbs_neg, Int.natAbs_natCast]
  let p₁ : (SimpleGraph.intLatticeGraph 2).Walk u₀ u₁ :=
    (planarVertWalk (4 * (n : ℤ) ^ 2) 0 (n ^ 2)).copy rfl
      (by ext i; fin_cases i <;> simp [u₁])
  let p₂ : (SimpleGraph.intLatticeGraph 2).Walk u₁ u₂ :=
    (planarHorizWalk (4 * (n : ℤ) ^ 2) ((n : ℤ) ^ 2) (2 * n)).copy rfl
      (by ext i; fin_cases i <;> simp [u₂])
  let p₃ : (SimpleGraph.intLatticeGraph 2).Walk u₂ u₃ :=
    ((planarVertWalk (4 * (n : ℤ) ^ 2 + 2 * (n : ℤ)) 0 (n ^ 2)).reverse).copy
      (by ext i; fin_cases i <;> simp [u₂]) rfl
  let pdet : (SimpleGraph.intLatticeGraph 2).Walk u₀ u₃ := p₁.append (p₂.append p₃)
  have hdet_true : ∀ x ∈ pdet.support, planarEscalatingDetourConfig x = true := by
    intro x hx
    rw [SimpleGraph.Walk.mem_support_append_iff, SimpleGraph.Walk.mem_support_append_iff] at hx
    rcases hx with hx1 | hx2 | hx3
    · rw [SimpleGraph.Walk.support_copy] at hx1
      obtain ⟨h0, h1a, h1b⟩ := mem_support_planarVertWalk hx1
      exact planarEscalatingDetourConfig_eq_true_of_mem hn1 (Or.inl ⟨h0, h1a,
        by push_cast at h1b; omega⟩)
    · rw [SimpleGraph.Walk.support_copy] at hx2
      obtain ⟨h1, h0a, h0b⟩ := mem_support_planarHorizWalk hx2
      exact planarEscalatingDetourConfig_eq_true_of_mem hn1
        (Or.inr (Or.inl ⟨h1, h0a, by push_cast at h0b; linarith⟩))
    · rw [SimpleGraph.Walk.support_copy, SimpleGraph.Walk.support_reverse, List.mem_reverse] at hx3
      obtain ⟨h0, h1a, h1b⟩ := mem_support_planarVertWalk hx3
      exact planarEscalatingDetourConfig_eq_true_of_mem hn1
        (Or.inr (Or.inr ⟨h0, h1a, by push_cast at h1b; omega⟩))
  have hpdet_zero :
      intWalkBondPassageTime (isingSignChangeEdgeWeight planarEscalatingDetourConfig) pdet = 0 :=
    walk_passageTime_eq_zero_of_all_true planarEscalatingDetourConfig pdet hdet_true
  have hno_short : ¬ ∃ p : (SimpleGraph.intLatticeGraph 2).Walk u₀ u₃,
      IsIntBondGeodesic (isingSignChangeEdgeWeight planarEscalatingDetourConfig) p ∧
        (p.length : ℝ) ≤ c₁ * (intL1Dist u₀ u₃ : ℝ) := by
    rintro ⟨p, hp_geo, hp_len⟩
    rw [isIntBondGeodesic_def] at hp_geo
    have hp_nonneg :
        0 ≤ intWalkBondPassageTime (isingSignChangeEdgeWeight planarEscalatingDetourConfig) p := by
      rw [intWalkBondPassageTime_def]
      refine List.sum_nonneg fun r hr ↦ ?_
      rcases List.mem_map.mp hr with ⟨e, _, rfl⟩
      exact isingSignChangeEdgeWeight_nonneg _ e
    have hp_val :
        intWalkBondPassageTime (isingSignChangeEdgeWeight planarEscalatingDetourConfig) p = 0 :=
      le_antisymm ((hp_geo pdet).trans_eq hpdet_zero) hp_nonneg
    have hu₀_true : planarEscalatingDetourConfig u₀ = true :=
      hdet_true u₀ (SimpleGraph.Walk.start_mem_support pdet)
    have hp_true : ∀ x ∈ p.support, planarEscalatingDetourConfig x = true :=
      all_true_of_walk_passageTime_eq_zero planarEscalatingDetourConfig p hu₀_true hp_val
    have hmid_mem : uₘ ∈ p.support :=
      planarEscalatingDetourConfig_walk_contains_mid hn1 p (by dsimp [u₀]; omega)
        (by dsimp [u₃]; omega) hp_true
    obtain ⟨q₁, q₂, hq⟩ := SimpleGraph.Walk.mem_support_iff_exists_append.mp hmid_mem
    have hlen_p : p.length = q₁.length + q₂.length := by
      simpa [SimpleGraph.Walk.length_append] using congrArg SimpleGraph.Walk.length hq
    have hq₁ : n + n ^ 2 ≤ q₁.length := by
      have h1 : intL1Dist u₀ uₘ ≤ q₁.length := by
        rw [← SimpleGraph.intLatticeGraph_dist_eq_intL1Dist]
        exact SimpleGraph.dist_le q₁
      have hd1 : intL1Dist u₀ uₘ = n + n ^ 2 := by
        rw [intL1Dist_def, intL1Norm_def, Fin.sum_univ_two]
        dsimp [u₀, uₘ]
        have h0 : 4 * (n : ℤ) ^ 2 - (4 * (n : ℤ) ^ 2 + (n : ℤ)) = -((n : ℕ) : ℤ) := by ring
        have h1' : (0 : ℤ) - (n : ℤ) ^ 2 = -(((n ^ 2 : ℕ) : ℤ)) := by push_cast; ring
        rw [h0, h1', Int.natAbs_neg, Int.natAbs_neg, Int.natAbs_natCast, Int.natAbs_natCast]
      omega
    have hq₂ : n + n ^ 2 ≤ q₂.length := by
      have h2 : intL1Dist uₘ u₃ ≤ q₂.length := by
        rw [← SimpleGraph.intLatticeGraph_dist_eq_intL1Dist]
        exact SimpleGraph.dist_le q₂
      have hd2 : intL1Dist uₘ u₃ = n + n ^ 2 := by
        rw [intL1Dist_def, intL1Norm_def, Fin.sum_univ_two]
        dsimp [uₘ, u₃]
        have h0 : 4 * (n : ℤ) ^ 2 + (n : ℤ) - (4 * (n : ℤ) ^ 2 + 2 * (n : ℤ)) =
            -((n : ℕ) : ℤ) := by ring
        have h1' : (n : ℤ) ^ 2 - 0 = ((n ^ 2 : ℕ) : ℤ) := by push_cast; ring
        rw [h0, h1', Int.natAbs_neg, Int.natAbs_natCast, Int.natAbs_natCast]
      omega
    have hp_ge : (2 * (n : ℝ) + 2 * (n : ℝ) ^ 2) ≤ (p.length : ℝ) := by
      exact_mod_cast (show 2 * n + 2 * n ^ 2 ≤ p.length by omega)
    rw [hdist] at hp_len
    have hmul_lt : c₁ * (2 * (n : ℝ)) < 2 * (n : ℝ) ^ 2 := by
      have h2n : (0 : ℝ) < 2 * (n : ℝ) := by positivity
      calc c₁ * (2 * (n : ℝ)) < (n : ℝ) * (2 * (n : ℝ)) := mul_lt_mul_of_pos_right hnc₁ h2n
        _ = 2 * (n : ℝ) ^ 2 := by ring
    push_cast at hp_len
    linarith
  have hmem_bad : planarEscalatingDetourConfig ∈ {ω : (Fin 2 → ℤ) → Bool |
      ¬ ∃ p : (SimpleGraph.intLatticeGraph 2).Walk u₀ u₃,
        IsIntBondGeodesic (fun e ↦ isingSignChangeEdgeWeight ω e) p ∧
          (p.length : ℝ) ≤ c₁ * (intL1Dist u₀ u₃ : ℝ)} := hno_short
  have hbad := hbound u₀ u₃
  rw [measureReal_def, Measure.dirac_apply, Set.indicator_of_mem hmem_bad, Pi.one_apply,
    ENNReal.toReal_one, hdist] at hbad
  push_cast at hbad
  linarith

end UnconditionalWitnesses

end PaperLib.ProbabilityTheory
