module

public import PaperLib.Dynamics.Attractor.Defs

import PaperLib.Dynamics.Attractor.Basic
import PaperLib.Meta.Megatheorem
import Mathlib.Order.Minimal
import Mathlib.Topology.Connected.Basic
import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Topology.Order.Real

/-!
# Hyperbolic Density and Period-Doubling Cascades of the Logistic Family

This module states the canonical literature pillar governing hyperbolicity density and
period-doubling cascades of the logistic family $L_r(x) = r x (1 - x)$ (`0 ≤ r ≤ 4`) on $[0, 1]$,
together with `@[megatheorem_corollary]` consequences characterizing the non-trivial
Hausdorff-continuous attractor intervals of `Dynamics.logisticMap` on $[0, 4]$ and establishing the
existence of non-degenerate saddle-node bifurcations between distinct cascades and between infinite
attractors, plus unconditional base-case and sharpness theorems under standard Lean axioms.

## Main results

- `Dynamics.Icc_zero_three_subset_connectedComponentIn_zero`,
  `Dynamics.isLogisticCascade_connectedComponentIn_zero`,
  `Dynamics.exists_mem_logisticHyperbolicParamSet_Ioo_of_subset_zero_three`,
  `Dynamics.exists_continuous_isDiscreteAttractorOn_logisticMap_Icc_zero_three`: unconditional
  standard-Lean-axiom base cases on $[0, 3]$ showing that $[0, 3]$ lies in the primary cascade,
  every open subinterval of $[0, 3]$ contains a hyperbolic periodic parameter, and
  `r ↦ {Dynamics.logisticSubthreeFixedPt r}` gives a Hausdorff-continuous attractor family on
  $[0, 3]$.
- `Dynamics.not_mem_closure_logisticHyperbolicParamSet_of_gt_four`,
  `Dynamics.not_Icc_subset_closure_logisticHyperbolicParamSet_of_gt_four`,
  `Dynamics.not_exists_finite_isDiscreteAttractorOn_tentMapFamily`: unconditional sharpness results
  under standard Lean axioms for the upper parameter bound $r \le 4$ and smooth quadratic
  regularity.
- `Dynamics.graczykSwiatek_lyubich_logisticCascade_structure` (`megatheorem`): global hyperbolicity
  density in $[0, 4]$ and structural classification of every `Dynamics.IsLogisticCascade` as
  $[0, r_{\mathrm{feig}})$ ($k = 1$) or $(r_{\mathrm{sn}}, r_{\mathrm{feig}})$ ($k \ge 3$) born at
  a non-degenerate saddle-node bifurcation.
- `Dynamics.dense_logisticHyperbolicParamSet_Icc`,
  `Dynamics.exists_mem_logisticHyperbolicParamSet_Ioo`,
  `Dynamics.dense_logisticPeriodicParamSet_Icc`, `Dynamics.IsLogisticCascade.nontrivial`,
  `Dynamics.exists_continuous_isDiscreteAttractorOn_logisticMap_iff_subset_cascade`,
  `Dynamics.maximal_continuous_isDiscreteAttractorOn_logisticMap_iff_isLogisticCascade`,
  `Dynamics.exists_saddleNode_between_cascades`, `Dynamics.exists_saddleNode_of_infinite_attractor`
  (`@[megatheorem_corollary]`): density, continuity-interval characterizations, and saddle-node
  bifurcation existence corollaries.

## References

- J. Graczyk and G. Świątek, *Generic hyperbolicity in the logistic family*, Ann. of Math. (2)
  **146** (1997), no. 1, 1–52, DOI `10.2307/2951831`.
- M. Lyubich, *Dynamics of quadratic polynomials, I–II*, Acta Math. **178** (1997), no. 2,
  185–297, DOI `10.1007/bf02392694`.
- A. Douady and J. H. Hubbard, *Étude dynamique des polynômes complexes*, Publications
  Mathématiques d'Orsay, 1984–1985.
- J. Milnor and W. P. Thurston, *On iterated maps of the interval*, in *Dynamical Systems*
  (College Park, MD, 1986–87), Lecture Notes in Math. **1342**, Springer, 1988, pp. 465–563,
  DOI `10.1007/bfb0082847`.
- W. de Melo and S. van Strien, *One-Dimensional Dynamics*, Ergebnisse der Mathematik und ihrer
  Grenzgebiete (3) **25**, Springer-Verlag, Berlin, 1993, Chapters II–III and VI,
  DOI `10.1007/978-3-642-78043-1`, ISBN `978-3-642-78043-1`.

## Tags

logistic map, period-doubling cascade, hyperbolicity density, saddle-node bifurcation, attractor
-/

public section

namespace Dynamics

open Set Filter Topology

/-! ### 1. Unconditional base cases and sharpness under standard Lean axioms -/

section BaseAndSharpness

/-- Unconditional base case (under standard Lean axioms): `connectedComponentIn
logisticPeriodicParamSet 0` is a logistic period-doubling cascade (`Dynamics.IsLogisticCascade`). -/
theorem isLogisticCascade_connectedComponentIn_zero :
    IsLogisticCascade (connectedComponentIn logisticPeriodicParamSet 0) :=
  ⟨0, Icc_zero_three_subset_logisticPeriodicParamSet ⟨le_rfl, by norm_num⟩, rfl⟩

/-- Unconditional base case (under standard Lean axioms): the fixed-point interval $[0, 3]$ is
contained in the primary period-doubling cascade `connectedComponentIn logisticPeriodicParamSet 0`.
-/
theorem Icc_zero_three_subset_connectedComponentIn_zero :
    Set.Icc (0 : ℝ) 3 ⊆ connectedComponentIn logisticPeriodicParamSet 0 :=
  isPreconnected_Icc.subset_connectedComponentIn ⟨le_rfl, by norm_num⟩
    Icc_zero_three_subset_logisticPeriodicParamSet

/-- Unconditional base case (under standard Lean axioms): every nonempty open subinterval
$(a, b) \subseteq [0, 3]$ contains a hyperbolic periodic parameter of `Dynamics.logisticMap`. -/
theorem exists_mem_logisticHyperbolicParamSet_Ioo_of_subset_zero_three {a b : ℝ}
    (ha : 0 ≤ a) (hb : b ≤ 3) (hab : a < b) :
    ∃ r ∈ Set.Ioo a b, r ∈ logisticHyperbolicParamSet := by
  have hm_Icc : (a + b) / 2 ∈ Set.Icc (0 : ℝ) 3 := ⟨by linarith, by linarith⟩
  have hm_Ioo : (a + b) / 2 ∈ Set.Ioo a b := ⟨by linarith, by linarith⟩
  exact mem_closure_iff.mp (Icc_zero_three_subset_closure_logisticHyperbolicParamSet hm_Icc)
    (Set.Ioo a b) isOpen_Ioo hm_Ioo

/-- Unconditional base case (under standard Lean axioms): $[0, 3]$ admits a Hausdorff-continuous
family of `Dynamics.IsDiscreteAttractorOn (Set.Icc 0 1)` attractors for `Dynamics.logisticMap`,
given explicitly by `r ↦ {Dynamics.logisticSubthreeFixedPt r}`. -/
theorem exists_continuous_isDiscreteAttractorOn_logisticMap_Icc_zero_three :
    ∃ A : ℝ → Set ℝ,
      (∀ r ∈ Set.Icc (0 : ℝ) 3, IsDiscreteAttractorOn (Set.Icc 0 1) (logisticMap r) (A r)) ∧
      ∀ r₀ ∈ Set.Icc (0 : ℝ) 3, ∀ ε > 0, ∃ δ > 0, ∀ r ∈ Set.Icc (0 : ℝ) 3, |r - r₀| < δ →
        Metric.hausdorffDist (A r) (A r₀) < ε :=
  ⟨fun r ↦ {logisticSubthreeFixedPt r},
    fun _ hr ↦ (isLogisticStablePeriodicAttractor_subthree hr.1 hr.2).2,
    continuousOn_hausdorffDist_logisticSubthreeFixedPt⟩

/-- Hypothesis sharpness (under standard Lean axioms): no parameter $r > 4$ belongs to the closure
of `Dynamics.logisticHyperbolicParamSet`. -/
theorem not_mem_closure_logisticHyperbolicParamSet_of_gt_four {r : ℝ} (hr : 4 < r) :
    r ∉ closure logisticHyperbolicParamSet := by
  intro hr_cl
  have hsub : closure logisticHyperbolicParamSet ⊆ Set.Icc (0 : ℝ) 4 :=
    closure_minimal (fun _ hx ↦ hx.1) isClosed_Icc
  exact hr.not_ge (hsub hr_cl).2

/-- Hypothesis sharpness (under standard Lean axioms): the parameter bound `b ≤ 4` in
`Dynamics.dense_logisticHyperbolicParamSet_Icc` is sharp; no interval $[0, b]$ with $b > 4$ lies
in `closure Dynamics.logisticHyperbolicParamSet`. -/
theorem not_Icc_subset_closure_logisticHyperbolicParamSet_of_gt_four {b : ℝ} (hb : 4 < b) :
    ¬ Set.Icc (0 : ℝ) b ⊆ closure logisticHyperbolicParamSet := fun hsub ↦
  not_mem_closure_logisticHyperbolicParamSet_of_gt_four hb
    (hsub ⟨(by linarith : (0 : ℝ) ≤ b), le_rfl⟩)

/-- Hypothesis sharpness (under standard Lean axioms): smooth quadratic regularity cannot be dropped
in favor of piecewise-linear unimodality, as `Dynamics.tentMapFamily s` ($s > 1$) admits no finite
`Dynamics.IsDiscreteAttractorOn (Set.Icc 0 1)` attractor at all. -/
theorem not_exists_finite_isDiscreteAttractorOn_tentMapFamily {s : ℝ} (hs : 1 < s) :
    ¬ ∃ A : Set ℝ, A.Finite ∧ IsDiscreteAttractorOn (Set.Icc 0 1) (tentMapFamily s) A := by
  rintro ⟨A, hfin, hA⟩
  exact not_isDiscreteAttractorOn_tentMapFamily_of_finite hs hfin hA

end BaseAndSharpness

/-! ### 2. Literature pillar and continuity-interval corollaries -/

/-- **Hyperbolic Density and Period-Doubling Cascade Structure of the Logistic Family**:
- J. Graczyk and G. Świątek, *Generic hyperbolicity in the logistic family*, *Ann. of Math. (2)*
  **146** (1997), no. 1, 1–52, DOI `10.2307/2951831`;
- M. Lyubich, *Dynamics of quadratic polynomials, I–II*, *Acta Math.* **178** (1997), no. 2,
  185–297, DOI `10.1007/bf02392694`;
- A. Douady and J. H. Hubbard, *Étude dynamique des polynômes complexes*, Publ. Math. Orsay,
  1984–1985;
- J. Milnor and W. P. Thurston, *On iterated maps of the interval*, *Lecture Notes in Math.*
  **1342** (1988), 465–563, DOI `10.1007/bfb0082847`;
- W. de Melo and S. van Strien, *One-Dimensional Dynamics*, Springer-Verlag, 1993,
  Chapters II–III and VI, DOI `10.1007/978-3-642-78043-1`.

1. Hyperbolic periodic parameters `Dynamics.logisticHyperbolicParamSet` are dense in $[0, 4]$.
2. Every period-doubling cascade `Dynamics.IsLogisticCascade C` (connected component of
   `Dynamics.logisticPeriodicParamSet`) has a base period $k \ge 1$ and Feigenbaum accumulation
   endpoint $r_{\mathrm{feig}} \in (3, 4)$ at which `Dynamics.logisticMap r_feig` admits no
   `Dynamics.IsDiscreteAttractorOn (Set.Icc 0 1)` attractor; either $k = 1$ and
   $C = [0, r_{\mathrm{feig}})$, or $k \ge 3$ and $C = (r_{\mathrm{sn}}, r_{\mathrm{feig}})$ for a
   left endpoint $r_{\mathrm{sn}} \in (3, r_{\mathrm{feig}})$ undergoing a non-degenerate
   period-$k$ saddle-node bifurcation `Dynamics.HasNondegSaddleNode` at $p_0 \in (0, 1)$ whose
   semi-stable orbit $W_k$ is not an attractor at $r_{\mathrm{sn}}$ while every attractor family
   on $C$ converges in Hausdorff distance to $W_k$ as $r \to r_{\mathrm{sn}}^+$; and inside $C$
   there is a unique `Dynamics.IsDiscreteAttractorOn (Set.Icc 0 1)` family $O(r)$, which is a
   Hausdorff-continuous `Dynamics.IsLogisticStablePeriodicAttractor` of minimal period
   $k \cdot 2^m$. -/
megatheorem graczykSwiatek_lyubich_logisticCascade_structure :
    Set.Icc (0 : ℝ) 4 ⊆ closure logisticHyperbolicParamSet ∧
    ∀ C : Set ℝ, IsLogisticCascade C →
      ∃ (k : ℕ) (r_feig : ℝ),
        1 ≤ k ∧ 3 < r_feig ∧ r_feig < 4 ∧
        (∀ B : Set ℝ, ¬ IsDiscreteAttractorOn (Set.Icc 0 1) (logisticMap r_feig) B) ∧
        ((k = 1 ∧ C = Set.Ico 0 r_feig) ∨
          (3 ≤ k ∧ ∃ r_sn p₀ : ℝ,
            3 < r_sn ∧ r_sn < r_feig ∧ C = Set.Ioo r_sn r_feig ∧
            p₀ ∈ Set.Ioo (0 : ℝ) 1 ∧
            HasNondegSaddleNode logisticMap k r_sn p₀ ∧
            ¬ IsDiscreteAttractorOn (Set.Icc 0 1) (logisticMap r_sn)
              ((fun j : Fin k ↦ (logisticMap r_sn)^[j.1] p₀) '' Set.univ) ∧
            ∀ A : ℝ → Set ℝ,
              (∀ r ∈ C, IsDiscreteAttractorOn (Set.Icc 0 1) (logisticMap r) (A r)) →
              Tendsto (fun r ↦ Metric.hausdorffDist (A r)
                ((fun j : Fin k ↦ (logisticMap r_sn)^[j.1] p₀) '' Set.univ))
                (𝓝[>] r_sn) (𝓝 0))) ∧
        ∃ O : ℝ → Set ℝ,
          (∀ r ∈ C, IsLogisticStablePeriodicAttractor r (O r) ∧
            (∃ m : ℕ, ∃ p ∈ O r, Function.minimalPeriod (logisticMap r) p = k * 2 ^ m) ∧
            ∀ B : Set ℝ, IsDiscreteAttractorOn (Set.Icc 0 1) (logisticMap r) B → B = O r) ∧
          ∀ r₀ ∈ C, ∀ ε > 0, ∃ δ > 0, ∀ r ∈ C, |r - r₀| < δ →
            Metric.hausdorffDist (O r) (O r₀) < ε

/-- Hyperbolic periodic parameters of the logistic family are dense in $[0, 4]$. -/
@[megatheorem_corollary]
theorem dense_logisticHyperbolicParamSet_Icc :
    Set.Icc (0 : ℝ) 4 ⊆ closure logisticHyperbolicParamSet :=
  graczykSwiatek_lyubich_logisticCascade_structure.1

/-- Every nonempty open subinterval $(a, b) \subseteq [0, 4]$ contains a hyperbolic periodic
parameter of `Dynamics.logisticMap`. -/
@[megatheorem_corollary]
theorem exists_mem_logisticHyperbolicParamSet_Ioo {a b : ℝ}
    (ha : 0 ≤ a) (hb : b ≤ 4) (hab : a < b) :
    ∃ r ∈ Set.Ioo a b, r ∈ logisticHyperbolicParamSet := by
  have hm_Icc : (a + b) / 2 ∈ Set.Icc (0 : ℝ) 4 := ⟨by linarith, by linarith⟩
  have hm_Ioo : (a + b) / 2 ∈ Set.Ioo a b := ⟨by linarith, by linarith⟩
  obtain ⟨r, hr_Ioo, hr_hyp⟩ :=
    mem_closure_iff.mp (dense_logisticHyperbolicParamSet_Icc hm_Icc) (Set.Ioo a b) isOpen_Ioo hm_Ioo
  exact ⟨r, hr_Ioo, hr_hyp⟩

/-- Stable periodic parameters of the logistic family are dense in $[0, 4]$. -/
@[megatheorem_corollary]
theorem dense_logisticPeriodicParamSet_Icc :
    Set.Icc (0 : ℝ) 4 ⊆ closure logisticPeriodicParamSet :=
  dense_logisticHyperbolicParamSet_Icc.trans
    (closure_mono logisticHyperbolicParamSet_subset_logisticPeriodicParamSet)

/-- Every period-doubling cascade `Dynamics.IsLogisticCascade` is a non-trivial interval. -/
@[megatheorem_corollary]
theorem IsLogisticCascade.nontrivial {C : Set ℝ} (hC : IsLogisticCascade C) : C.Nontrivial := by
  obtain ⟨_, r_feig, -, hr3, -, -, hshape, -⟩ :=
    graczykSwiatek_lyubich_logisticCascade_structure.2 C hC
  rcases hshape with ⟨-, rfl⟩ | ⟨-, r_sn, -, -, hrsn_lt, rfl, -⟩
  · exact ⟨0, ⟨le_rfl, by linarith⟩, 1, ⟨zero_le_one, by linarith⟩, zero_ne_one⟩
  · refine ⟨(2 * r_sn + r_feig) / 3, ⟨by linarith, by linarith⟩,
      (r_sn + 2 * r_feig) / 3, ⟨by linarith, by linarith⟩, by linarith⟩

/-- **Subinterval characterization of Hausdorff-continuous attractors of the logistic family**:
a non-trivial interval $I \subseteq [0, 4]$ admits a Hausdorff-continuous
`Dynamics.IsDiscreteAttractorOn (Set.Icc 0 1)` family for `Dynamics.logisticMap` if and only if $I$
is contained in a single period-doubling cascade `Dynamics.IsLogisticCascade C`. -/
@[megatheorem_corollary]
theorem exists_continuous_isDiscreteAttractorOn_logisticMap_iff_subset_cascade
    {I : Set ℝ} (hI_sub : I ⊆ Set.Icc (0 : ℝ) 4) (hI_ord : I.OrdConnected)
    (hI_nt : I.Nontrivial) :
    (∃ A : ℝ → Set ℝ,
      (∀ r ∈ I, IsDiscreteAttractorOn (Set.Icc 0 1) (logisticMap r) (A r)) ∧
      ∀ r₀ ∈ I, ∀ ε > 0, ∃ δ > 0, ∀ r ∈ I, |r - r₀| < δ →
        Metric.hausdorffDist (A r) (A r₀) < ε) ↔
    ∃ C : Set ℝ, IsLogisticCascade C ∧ I ⊆ C := by
  constructor
  · rintro ⟨A, hA_attr, hA_cont⟩
    obtain ⟨u, huI, v, hvI, huv_ne⟩ := hI_nt
    have hab : min u v < max u v := min_lt_max.mpr huv_ne
    have haI : min u v ∈ I := by rcases min_choice u v with h | h <;> rwa [h]
    have hbI : max u v ∈ I := by rcases max_choice u v with h | h <;> rwa [h]
    obtain ⟨r₁, hr₁_Ioo, hr₁_hyp⟩ := exists_mem_logisticHyperbolicParamSet_Ioo
      (hI_sub haI).1 (hI_sub hbI).2 hab
    have hr₁_per : r₁ ∈ logisticPeriodicParamSet :=
      logisticHyperbolicParamSet_subset_logisticPeriodicParamSet hr₁_hyp
    have hr₁_I : r₁ ∈ I := hI_ord.out haI hbI ⟨hr₁_Ioo.1.le, hr₁_Ioo.2.le⟩
    let C₁ : Set ℝ := connectedComponentIn logisticPeriodicParamSet r₁
    have hC₁ : IsLogisticCascade C₁ := ⟨r₁, hr₁_per, rfl⟩
    have hr₁_C₁ : r₁ ∈ C₁ := mem_connectedComponentIn hr₁_per
    refine ⟨C₁, hC₁, fun y hyI ↦ ?_⟩
    by_contra hy_notC₁
    obtain ⟨k₁, r_feig₁, hk₁, _, _, hno_feig₁, hshape₁, O, hO_attr, -⟩ :=
      graczykSwiatek_lyubich_logisticCascade_structure.2 C₁ hC₁
    have hr₁_lt_feig₁ : r₁ < r_feig₁ := by
      rcases hshape₁ with ⟨-, hC_eq⟩ | ⟨-, r_sn₁, -, _, _, hC_eq, -⟩
      · rw [hC_eq] at hr₁_C₁; exact hr₁_C₁.2
      · rw [hC_eq] at hr₁_C₁; exact hr₁_C₁.2
    rcases lt_trichotomy r₁ y with hry | rfl | hyr
    · have hfeig_le : r_feig₁ ≤ y := by
        by_contra hlt
        push Not at hlt
        apply hy_notC₁
        rcases hshape₁ with ⟨-, hC_eq⟩ | ⟨-, r_sn₁, -, _, _, hC_eq, -⟩
        · rw [hC_eq]; exact ⟨(hI_sub hyI).1, hlt⟩
        · rw [hC_eq]
          have hrsn_lt : r_sn₁ < r₁ := by rw [hC_eq] at hr₁_C₁; exact hr₁_C₁.1
          exact ⟨hrsn_lt.trans hry, hlt⟩
      have hfeig_I : r_feig₁ ∈ I := hI_ord.out hr₁_I hyI ⟨hr₁_lt_feig₁.le, hfeig_le⟩
      exact hno_feig₁ (A r_feig₁) (hA_attr r_feig₁ hfeig_I)
    · exact hy_notC₁ hr₁_C₁
    · rcases hshape₁ with ⟨-, hC_eq⟩ |
        ⟨hk₁_ge3, r_sn₁, p₀, _, hrsn_lt_feig₁, hC_eq, _, _, hno_Wk, hlim_Wk⟩
      · apply hy_notC₁
        rw [hC_eq]
        exact ⟨(hI_sub hyI).1, hyr.trans hr₁_lt_feig₁⟩
      · have hrsn_lt_r₁ : r_sn₁ < r₁ := by rw [hC_eq] at hr₁_C₁; exact hr₁_C₁.1
        have hy_le_rsn : y ≤ r_sn₁ := by
          by_contra hgt
          push Not at hgt
          apply hy_notC₁
          rw [hC_eq]
          exact ⟨hgt, hyr.trans hr₁_lt_feig₁⟩
        rcases hy_le_rsn.lt_or_eq with hy_lt_rsn | rfl
        · obtain ⟨r₂, hr₂_Ioo, hr₂_hyp⟩ := exists_mem_logisticHyperbolicParamSet_Ioo
            (hI_sub hyI).1 (hrsn_lt_r₁.trans_le (hI_sub hr₁_I).2).le hy_lt_rsn
          have hr₂_per : r₂ ∈ logisticPeriodicParamSet :=
            logisticHyperbolicParamSet_subset_logisticPeriodicParamSet hr₂_hyp
          let C₂ : Set ℝ := connectedComponentIn logisticPeriodicParamSet r₂
          have hC₂ : IsLogisticCascade C₂ := ⟨r₂, hr₂_per, rfl⟩
          have hr₂_C₂ : r₂ ∈ C₂ := mem_connectedComponentIn hr₂_per
          obtain ⟨_, r_feig₂, -, _, _, hno_feig₂, hshape₂, -⟩ :=
            graczykSwiatek_lyubich_logisticCascade_structure.2 C₂ hC₂
          have hr₂_lt_feig₂ : r₂ < r_feig₂ := by
            rcases hshape₂ with ⟨-, hC₂_eq⟩ | ⟨-, r_sn₂, -, _, _, hC₂_eq, -⟩
            · rw [hC₂_eq] at hr₂_C₂; exact hr₂_C₂.2
            · rw [hC₂_eq] at hr₂_C₂; exact hr₂_C₂.2
          have hfeig₂_le_rsn₁ : r_feig₂ ≤ r_sn₁ := by
            by_contra hgt
            push Not at hgt
            let z := (r_sn₁ + min r_feig₁ r_feig₂) / 2
            have hz_gt : r_sn₁ < z := by
              dsimp [z]; linarith [lt_min hrsn_lt_feig₁ hgt]
            have hz_C₁ : z ∈ C₁ := by
              rw [hC_eq]
              exact ⟨hz_gt, by dsimp [z]; linarith [min_le_left r_feig₁ r_feig₂]⟩
            have hz_C₂ : z ∈ C₂ := by
              rcases hshape₂ with ⟨-, hC₂_eq⟩ | ⟨-, r_sn₂, -, _, _, hC₂_eq, -⟩
              · rw [hC₂_eq]
                exact ⟨by linarith [(hI_sub hyI).1, hr₂_Ioo.1, hr₂_Ioo.2],
                  by dsimp [z]; linarith [min_le_right r_feig₁ r_feig₂]⟩
              · have hrsn₂_lt : r_sn₂ < r₂ := by rw [hC₂_eq] at hr₂_C₂; exact hr₂_C₂.1
                rw [hC₂_eq]
                exact ⟨(hrsn₂_lt.trans hr₂_Ioo.2).trans hz_gt,
                  by dsimp [z]; linarith [min_le_right r_feig₁ r_feig₂]⟩
            have hEq : C₂ = C₁ := hC₂.eq_of_not_disjoint hC₁ ⟨z, hz_C₂, hz_C₁⟩
            have hr₂_C₁ : r₂ ∈ C₁ := hEq ▸ hr₂_C₂
            rw [hC_eq] at hr₂_C₁
            linarith [hr₂_C₁.1, hr₂_Ioo.2]
          have hfeig₂_I : r_feig₂ ∈ I := hI_ord.out hyI hr₁_I
            ⟨(hr₂_Ioo.1.trans hr₂_lt_feig₂).le, hfeig₂_le_rsn₁.trans hrsn_lt_r₁.le⟩
          exact hno_feig₂ (A r_feig₂) (hA_attr r_feig₂ hfeig₂_I)
        · -- Critical left-endpoint case `y = r_sn₁ ∈ I`: continuity at `r_sn₁` vs right limit `W_k`
          let Wk : Set ℝ := (fun j : Fin k₁ ↦ (logisticMap y)^[j.1] p₀) '' Set.univ
          have hWk_ne : Wk.Nonempty := ⟨p₀, ⟨⟨0, by omega⟩, trivial, rfl⟩⟩
          have hWk_compact : IsCompact Wk := (Set.finite_univ.image _).isCompact
          have htend_Wk := hlim_Wk O (fun r hrC ↦ (hO_attr r hrC).1.2)
          have hd_zero : Metric.hausdorffDist (A y) Wk = 0 := by
            refine le_antisymm ?_ Metric.hausdorffDist_nonneg
            refine le_of_forall_pos_le_add fun ε hε ↦ ?_
            rw [zero_add]
            obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := hA_cont y hyI (ε / 2) (half_pos hε)
            obtain ⟨δ₂, hδ₂_pos, hδ₂⟩ :=
              (Metric.tendsto_nhdsWithin_nhds.mp htend_Wk) (ε / 2) (half_pos hε)
            let η := min (min δ₁ δ₂) (r₁ - y) / 2
            have hη_pos : 0 < η := by
              dsimp [η]; positivity [sub_pos.mpr hrsn_lt_r₁]
            let r := y + η
            have hr_gt_y : y < r := by dsimp [r]; linarith
            have hr_le_r₁ : r ≤ r₁ := by
              dsimp [r, η]; linarith [min_le_right (min δ₁ δ₂) (r₁ - y)]
            have hr_I : r ∈ I := hI_ord.out hyI hr₁_I ⟨hr_gt_y.le, hr_le_r₁⟩
            have hr_C₁ : r ∈ C₁ := by
              rw [hC_eq]; exact ⟨hr_gt_y, hr_le_r₁.trans_lt hr₁_lt_feig₁⟩
            have hr_AO : A r = O r := (hO_attr r hr_C₁).2.2 (A r) (hA_attr r hr_I)
            have hd1 : Metric.hausdorffDist (A y) (A r) < ε / 2 := by
              rw [Metric.hausdorffDist_comm]
              refine hδ₁ r hr_I ?_
              have : r - y < δ₁ := by
                dsimp [r, η]
                linarith [min_le_left (min δ₁ δ₂) (r₁ - y), min_le_left δ₁ δ₂]
              rw [abs_of_pos (sub_pos.mpr hr_gt_y)]
              exact this
            have hd2 : Metric.hausdorffDist (A r) Wk < ε / 2 := by
              have hlt := hδ₂ hr_gt_y (by
                rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hr_gt_y)]
                dsimp [r, η]
                linarith [min_le_left (min δ₁ δ₂) (r₁ - y), min_le_right δ₁ δ₂])
              rw [Real.dist_eq, sub_zero, abs_of_nonneg Metric.hausdorffDist_nonneg, ← hr_AO] at hlt
              exact hlt
            have hfin1 : Metric.hausdorffEDist (A y) (A r) ≠ ⊤ :=
              Metric.hausdorffEDist_ne_top_of_nonempty_of_bounded
                (hA_attr y hyI).nonempty (hA_attr r hr_I).nonempty
                (hA_attr y hyI).isCompact.isBounded (hA_attr r hr_I).isCompact.isBounded
            exact (Metric.hausdorffDist_triangle hfin1).trans (by linarith)
          have hfin_yW : Metric.hausdorffEDist (A y) Wk ≠ ⊤ :=
            Metric.hausdorffEDist_ne_top_of_nonempty_of_bounded
              (hA_attr y hyI).nonempty hWk_ne
              (hA_attr y hyI).isCompact.isBounded hWk_compact.isBounded
          have hAy_eq : A y = Wk :=
            ((hA_attr y hyI).isClosed.hausdorffDist_zero_iff_eq hWk_compact.isClosed hfin_yW).mp
              hd_zero
          have hWk_attr : IsDiscreteAttractorOn (Set.Icc 0 1) (logisticMap y) Wk :=
            hAy_eq ▸ hA_attr y hyI
          exact hno_Wk hWk_attr
  · rintro ⟨C, hC, hIC⟩
    obtain ⟨_, _, -, -, -, -, -, O, hO_attr, hO_cont⟩ :=
      graczykSwiatek_lyubich_logisticCascade_structure.2 C hC
    exact ⟨O, fun r hrI ↦ (hO_attr r (hIC hrI)).1.2,
      fun r₀ hr₀I ε hε ↦
        let ⟨δ, hδ_pos, hδ⟩ := hO_cont r₀ (hIC hr₀I) ε hε
        ⟨δ, hδ_pos, fun r hrI hdist ↦ hδ r (hIC hrI) hdist⟩⟩

/-- **Maximal-interval characterization of Hausdorff-continuous attractors of the logistic family**:
the maximal non-trivial subintervals $I \subseteq [0, 4]$ on which `Dynamics.logisticMap` admits a
Hausdorff-continuous `Dynamics.IsDiscreteAttractorOn (Set.Icc 0 1)` family are **precisely** the
period-doubling cascades `Dynamics.IsLogisticCascade I`. -/
@[megatheorem_corollary]
theorem maximal_continuous_isDiscreteAttractorOn_logisticMap_iff_isLogisticCascade
    {I : Set ℝ} :
    Maximal (fun J : Set ℝ ↦ J ⊆ Set.Icc (0 : ℝ) 4 ∧ J.OrdConnected ∧ J.Nontrivial ∧
      ∃ A : ℝ → Set ℝ,
        (∀ r ∈ J, IsDiscreteAttractorOn (Set.Icc 0 1) (logisticMap r) (A r)) ∧
        ∀ r₀ ∈ J, ∀ ε > 0, ∃ δ > 0, ∀ r ∈ J, |r - r₀| < δ →
          Metric.hausdorffDist (A r) (A r₀) < ε) I ↔
    IsLogisticCascade I := by
  have hC_prop : ∀ C : Set ℝ, IsLogisticCascade C →
      C ⊆ Set.Icc (0 : ℝ) 4 ∧ C.OrdConnected ∧ C.Nontrivial ∧
      ∃ A : ℝ → Set ℝ,
        (∀ r ∈ C, IsDiscreteAttractorOn (Set.Icc 0 1) (logisticMap r) (A r)) ∧
        ∀ r₀ ∈ C, ∀ ε > 0, ∃ δ > 0, ∀ r ∈ C, |r - r₀| < δ →
          Metric.hausdorffDist (A r) (A r₀) < ε := by
    intro C hC
    have hsub : C ⊆ Set.Icc (0 : ℝ) 4 := by
      obtain ⟨r, _, rfl⟩ := hC
      exact (connectedComponentIn_subset _ _).trans fun x hx ↦ hx.1
    exact ⟨hsub, hC.ordConnected, hC.nontrivial,
      (exists_continuous_isDiscreteAttractorOn_logisticMap_iff_subset_cascade
        hsub hC.ordConnected hC.nontrivial).mpr ⟨C, hC, Subset.rfl⟩⟩
  constructor
  · intro hmax
    obtain ⟨hsub, hord, hnt, hex⟩ := hmax.1
    obtain ⟨C, hC, hIC⟩ :=
      (exists_continuous_isDiscreteAttractorOn_logisticMap_iff_subset_cascade hsub hord hnt).mp hex
    have hCI : C ⊆ I := hmax.2 (hC_prop C hC) hIC
    exact Subset.antisymm hIC hCI ▸ hC
  · intro hI
    refine ⟨hC_prop I hI, fun J ⟨hsub, hord, hnt, hex⟩ hIJ ↦ ?_⟩
    obtain ⟨C, hC, hJC⟩ :=
      (exists_continuous_isDiscreteAttractorOn_logisticMap_iff_subset_cascade hsub hord hnt).mp hex
    obtain ⟨x, hxI⟩ := hI.nontrivial.nonempty
    have hEq : I = C := hI.eq_of_not_disjoint hC ⟨x, hxI, hJC (hIJ hxI)⟩
    exact hEq ▸ hJC

/-- Between any two parameters $r_1 < r_2$ belonging to two distinct period-doubling cascades, there
exists a parameter $r_{\mathrm{sn}} \in (r_1, r_2)$ undergoing a non-degenerate saddle-node
bifurcation of `Dynamics.logisticMap` of period $k \ge 3$. -/
@[megatheorem_corollary]
theorem exists_saddleNode_between_cascades {C₁ C₂ : Set ℝ} {r₁ r₂ : ℝ}
    (hC₁ : IsLogisticCascade C₁) (hC₂ : IsLogisticCascade C₂) (hne : C₁ ≠ C₂)
    (hr₁ : r₁ ∈ C₁) (hr₂ : r₂ ∈ C₂) (hlt : r₁ < r₂) :
    ∃ (k : ℕ) (r_sn p₀ : ℝ),
      3 ≤ k ∧ r_sn ∈ Set.Ioo r₁ r₂ ∧ p₀ ∈ Set.Ioo (0 : ℝ) 1 ∧
      HasNondegSaddleNode logisticMap k r_sn p₀ := by
  have hr₁_nonneg : 0 ≤ r₁ := by
    obtain ⟨r₁', _, hC₁_def⟩ := id hC₁
    have hr₁_per : r₁ ∈ logisticPeriodicParamSet :=
      connectedComponentIn_subset logisticPeriodicParamSet r₁' (hC₁_def ▸ hr₁)
    exact hr₁_per.1.1
  obtain ⟨_, r_feig₁, -, _, _, _, hshape₁, -⟩ :=
    graczykSwiatek_lyubich_logisticCascade_structure.2 C₁ hC₁
  have hr₁_lt_feig₁ : r₁ < r_feig₁ := by
    rcases hshape₁ with ⟨-, h1⟩ | ⟨-, _, -, _, _, h1, -⟩ <;>
      { rw [h1] at hr₁; exact hr₁.2 }
  obtain ⟨k₂, r_feig₂, -, _, _, _, hshape₂, -⟩ :=
    graczykSwiatek_lyubich_logisticCascade_structure.2 C₂ hC₂
  rcases hshape₂ with ⟨-, hC₂_eq⟩ |
      ⟨hk₂, r_sn₂, p₀, _, hrsn₂_lt_feig₂, hC₂_eq, hp₀, hsn₂, -⟩
  · exfalso
    rw [hC₂_eq] at hr₂
    have hr₁_C₂ : r₁ ∈ C₂ := by rw [hC₂_eq]; exact ⟨hr₁_nonneg, hlt.trans hr₂.2⟩
    exact hne (hC₁.eq_of_not_disjoint hC₂ ⟨r₁, hr₁, hr₁_C₂⟩)
  · have hrsn₂_lt_r₂ : r_sn₂ < r₂ := by rw [hC₂_eq] at hr₂; exact hr₂.1
    have hfeig₁_le_rsn₂ : r_feig₁ ≤ r_sn₂ := by
      by_contra hgt
      push Not at hgt
      have hlt_minmax : max r₁ r_sn₂ < min r_feig₁ r_feig₂ :=
        max_lt (lt_min hr₁_lt_feig₁ (hlt.trans (by rw [hC₂_eq] at hr₂; exact hr₂.2)))
          (lt_min hgt hrsn₂_lt_feig₂)
      let z := (max r₁ r_sn₂ + min r_feig₁ r_feig₂) / 2
      have hz_gt : max r₁ r_sn₂ < z := by dsimp [z]; linarith
      have hz_lt : z < min r_feig₁ r_feig₂ := by dsimp [z]; linarith
      have hz_C₁ : z ∈ C₁ := by
        rcases hshape₁ with ⟨-, h1⟩ | ⟨-, r_sn₁, -, _, _, h1, -⟩
        · rw [h1]
          exact ⟨by linarith [hr₁_nonneg, le_max_left r₁ r_sn₂],
            hz_lt.trans_le (min_le_left r_feig₁ r_feig₂)⟩
        · have hrsn₁_lt : r_sn₁ < r₁ := by rw [h1] at hr₁; exact hr₁.1
          rw [h1]
          exact ⟨(hrsn₁_lt.trans_le (le_max_left r₁ r_sn₂)).trans hz_gt,
            hz_lt.trans_le (min_le_left r_feig₁ r_feig₂)⟩
      have hz_C₂ : z ∈ C₂ := by
        rw [hC₂_eq]
        exact ⟨(le_max_right r₁ r_sn₂).trans_lt hz_gt,
          hz_lt.trans_le (min_le_right r_feig₁ r_feig₂)⟩
      exact hne (hC₁.eq_of_not_disjoint hC₂ ⟨z, hz_C₁, hz_C₂⟩)
    exact ⟨k₂, r_sn₂, p₀, hk₂, ⟨hr₁_lt_feig₁.trans_le hfeig₁_le_rsn₂, hrsn₂_lt_r₂⟩, hp₀, hsn₂⟩

/-- **Saddle-node obstruction below any infinite attractor of the logistic family**:
for any $0 \le r_1 < r_2 \le 4$ such that `Dynamics.logisticMap r₂` possesses an infinite
`Dynamics.IsDiscreteAttractorOn (Set.Icc 0 1)` attractor $A_2$ (in particular, between any two
parameters $r_1 < r_2$ in $[0, 4]$ with infinite or chaotic attractors), there exists
$r_{\mathrm{sn}} \in (r_1, r_2)$ undergoing a non-degenerate saddle-node bifurcation of period
$k \ge 3$. -/
@[megatheorem_corollary]
theorem exists_saddleNode_of_infinite_attractor {r₁ r₂ : ℝ} {A₂ : Set ℝ}
    (hr₁ : 0 ≤ r₁) (hr₂ : r₂ ≤ 4) (hlt : r₁ < r₂)
    (hA₂ : IsDiscreteAttractorOn (Set.Icc 0 1) (logisticMap r₂) A₂) (hinf₂ : A₂.Infinite) :
    ∃ (k : ℕ) (r_sn p₀ : ℝ),
      3 ≤ k ∧ r_sn ∈ Set.Ioo r₁ r₂ ∧ p₀ ∈ Set.Ioo (0 : ℝ) 1 ∧
      HasNondegSaddleNode logisticMap k r_sn p₀ := by
  have hr₂_nonneg : 0 ≤ r₂ := hr₁.trans hlt.le
  have hnot_mem_cascade : ∀ C : Set ℝ, IsLogisticCascade C → r₂ ∉ C := by
    intro C hC hrC
    obtain ⟨_, _, -, -, -, -, -, O, hO_attr, -⟩ :=
      graczykSwiatek_lyubich_logisticCascade_structure.2 C hC
    have hEq : A₂ = O r₂ := (hO_attr r₂ hrC).2.2 A₂ hA₂
    exact hinf₂ (hEq ▸ (hO_attr r₂ hrC).1.1)
  obtain ⟨s₁, hs₁_Ioo, hs₁_hyp⟩ := exists_mem_logisticHyperbolicParamSet_Ioo hr₁ hr₂ hlt
  have hs₁_per : s₁ ∈ logisticPeriodicParamSet :=
    logisticHyperbolicParamSet_subset_logisticPeriodicParamSet hs₁_hyp
  let C₁ : Set ℝ := connectedComponentIn logisticPeriodicParamSet s₁
  have hC₁ : IsLogisticCascade C₁ := ⟨s₁, hs₁_per, rfl⟩
  have hs₁_C₁ : s₁ ∈ C₁ := mem_connectedComponentIn hs₁_per
  obtain ⟨_, r_feig₁, -, hfeig₁_gt3, _, hno_feig₁, hshape₁, -⟩ :=
    graczykSwiatek_lyubich_logisticCascade_structure.2 C₁ hC₁
  have hs₁_lt_feig₁ : s₁ < r_feig₁ := by
    rcases hshape₁ with ⟨-, h1⟩ | ⟨-, _, -, _, _, h1, -⟩ <;>
      { rw [h1] at hs₁_C₁; exact hs₁_C₁.2 }
  have hfeig₁_lt_r₂ : r_feig₁ < r₂ := by
    have hle : r_feig₁ ≤ r₂ := by
      by_contra hgt
      push Not at hgt
      apply hnot_mem_cascade C₁ hC₁
      rcases hshape₁ with ⟨-, h1⟩ | ⟨-, r_sn₁, -, _, _, h1, -⟩
      · rw [h1]; exact ⟨hr₂_nonneg, hgt⟩
      · have hrsn₁_lt : r_sn₁ < s₁ := by rw [h1] at hs₁_C₁; exact hs₁_C₁.1
        rw [h1]; exact ⟨hrsn₁_lt.trans hs₁_Ioo.2, hgt⟩
    exact lt_of_le_of_ne hle fun hEq ↦ hno_feig₁ A₂ (hEq ▸ hA₂)
  obtain ⟨s₂, hs₂_Ioo, hs₂_hyp⟩ := exists_mem_logisticHyperbolicParamSet_Ioo
    (by linarith) hr₂ hfeig₁_lt_r₂
  have hs₂_per : s₂ ∈ logisticPeriodicParamSet :=
    logisticHyperbolicParamSet_subset_logisticPeriodicParamSet hs₂_hyp
  let C₂ : Set ℝ := connectedComponentIn logisticPeriodicParamSet s₂
  have hC₂ : IsLogisticCascade C₂ := ⟨s₂, hs₂_per, rfl⟩
  have hs₂_C₂ : s₂ ∈ C₂ := mem_connectedComponentIn hs₂_per
  have hne : C₁ ≠ C₂ := fun hEq ↦ by
    have hs₂_C₁ : s₂ ∈ C₁ := hEq ▸ hs₂_C₂
    rcases hshape₁ with ⟨-, h1⟩ | ⟨-, _, -, _, _, h1, -⟩ <;>
      { rw [h1] at hs₂_C₁; linarith [hs₂_C₁.2, hs₂_Ioo.1] }
  obtain ⟨k, r_sn, p₀, hk, hrsn_Ioo, hp₀, hsn⟩ :=
    exists_saddleNode_between_cascades hC₁ hC₂ hne hs₁_C₁ hs₂_C₂
      (hs₁_lt_feig₁.trans hs₂_Ioo.1)
  exact ⟨k, r_sn, p₀, hk, ⟨hs₁_Ioo.1.trans hrsn_Ioo.1, hrsn_Ioo.2.trans hs₂_Ioo.2⟩, hp₀, hsn⟩

end Dynamics
