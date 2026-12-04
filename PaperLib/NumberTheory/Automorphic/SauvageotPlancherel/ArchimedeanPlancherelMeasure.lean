module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Finset.Prod
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.MeasureTheory.Measure.Dirac.Def
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Regular
public import Mathlib.MeasureTheory.Measure.Typeclasses.NullSingletonClass
public import Mathlib.MeasureTheory.Measure.WithDensity
public import PaperLib.NumberTheory.Automorphic.SauvageotPlancherel.LeviStratumPlancherel
public import PaperLib.NumberTheory.Automorphic.SauvageotPlancherel.PlancherelDensity

import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Dirac.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Explicit Archimedean Plancherel Measure for Real Unitary Groups `U(p, q)`

This module formalizes Harish-Chandra's explicit archimedean Plancherel measure on the tempered
dual of real unitary groups `U(p, q)` (Harish-Chandra, *Harmonic analysis on real reductive
groups. III. The Maass-Selberg relations and the Plancherel formula*, Ann. of Math. 104 (1976),
117-201, MR0439994; F. Sauvageot, *Principe de densite pour les groupes reductifs*, Compositio
Math. 108 (1997), 151-184), built directly atop `PlancherelDensity` and `LeviStratumPlancherel`.
All results are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

1. **Root system of `U(p, q)` and Harish-Chandra formal degree (`hcRootProduct`,
   `hcAbsRootProduct`, `hcWeylVector`, `hcWeylDenominator`, `hcNormalizedFormalDegree`)**:
   explicit type-`A_{p+q-1}` positive root product `∏_{i < j} |λ_i - λ_j|`, closed superfactorial
   evaluation `ϖ(ρ) = ∏_{k < n} k! > 0`, regularity equivalence (`0 < |ϖ(λ)| ↔ Injective λ`),
   full Weyl-group (`S_{p+q}`) invariance, central-character shift invariance, homogeneous degree-
   `C(p+q, 2)` scaling, compact `U(n)` normalization at `ρ`, and compact/noncompact root partition.
2. **Continuous Harish-Chandra Plancherel density factors (`hcTanhFactor`, `hcTanhFactorNNReal`,
   `hcComplexRootFactor`)**: real rank-1 hyperbolic-tangent Plancherel factor `ν tanh(π ν)`
   (continuity, evenness, nonnegativity, positivity off `0`, tempered linear growth bound
   `ν tanh(π ν) ≤ |ν|`, asymptotic lower bound for `|ν| ≥ 1`) and complex-root polynomial factor
   `ν^2 + (m/2)^2`.
3. **Unitary Plancherel measure (`UnitaryPlancherelMeasure`, aliased as
   `UnitaryPlancherelMeasureDatum`)**: pure-data carrier combining discrete-series atoms weighted
   by Harish-Chandra formal degrees `d(π) = c_G |ϖ(λ(π))| / ϖ(ρ)` with a continuous Levi-stratum
   Plancherel measure `μ_cont = μ_base.withDensity ρ_cont`, together with
   `harishChandra_discreteSeries_plancherel_atom`, null-singleton inheritance, integral and
   measure decompositions, continuity-set characterization, discrete-series `L`-packet total mass
   `C(p+q, p) d(π_λ)`, and Sauvageot window equidistribution.
4. **Ground realizations and drop-one sharpness**: closed numerical realizations for `U(1, 1)`
   and `U(2, 1)`, paired with drop-one counterexamples for parameter regularity, continuous-
   stratum nullity, and Weyl-orbit conjugacy.

## Main definitions

* `PaperLib.NumberTheory.Automorphic.SauvageotPlancherel.hcPositiveRootPairs`
* `PaperLib.NumberTheory.Automorphic.SauvageotPlancherel.hcRootProduct`
* `PaperLib.NumberTheory.Automorphic.SauvageotPlancherel.hcAbsRootProduct`
* `PaperLib.NumberTheory.Automorphic.SauvageotPlancherel.IsRegularHCParam`
* `PaperLib.NumberTheory.Automorphic.SauvageotPlancherel.hcWeylVector`
* `PaperLib.NumberTheory.Automorphic.SauvageotPlancherel.hcWeylDenominator`
* `PaperLib.NumberTheory.Automorphic.SauvageotPlancherel.hcNormalizedFormalDegree`
* `PaperLib.NumberTheory.Automorphic.SauvageotPlancherel.hcTanhFactor`
* `PaperLib.NumberTheory.Automorphic.SauvageotPlancherel.hcTanhFactorNNReal`
* `PaperLib.NumberTheory.Automorphic.SauvageotPlancherel.hcComplexRootFactor`
* `PaperLib.NumberTheory.Automorphic.SauvageotPlancherel.UnitaryPlancherelMeasure`
* `PaperLib.NumberTheory.Automorphic.SauvageotPlancherel.UnitaryPlancherelMeasureDatum`
* `PaperLib.NumberTheory.Automorphic.SauvageotPlancherel.IsRegularDiscreteDatum`
* `PaperLib.NumberTheory.Automorphic.SauvageotPlancherel.IsDisjointContinuousOnDiscrete`
* `PaperLib.NumberTheory.Automorphic.SauvageotPlancherel.IsDiscreteLPacket`

## Main results

* `SauvageotPlancherel.hcAbsRootProduct_pos_iff`, `hcAbsRootProduct_comp_perm`,
  `hcWeylDenominator_eq_prod_factorial`, `harishChandra_discreteSeries_plancherel_atom`,
  `harishChandra_plancherel_integral_decomp`, `harishChandra_discreteSeries_lPacket_total_mass`,
  `harishChandra_plancherel_sauvageot_window_limit`,
  `exists_u11_archimedeanPlancherel_realization`, `exists_u21_formalDegree_realization`.

## References

* Harish-Chandra, *Harmonic analysis on real reductive groups. III. The Maass-Selberg relations
  and the Plancherel formula*, Annals of Mathematics (2) 104 (1976), no. 1, 117-201, MR0439994.
* D. L. DeGeorge and N. R. Wallach, *Limit formulas for multiplicities in `L^2(Γ \ G)`*, Annals of
  Mathematics (2) 107 (1978), no. 1, 133-150, MR0492077.
* F. Sauvageot, *Principe de densite pour les groupes reductifs*, Compositio Mathematica 108
  (1997), no. 2, 151-184, MR1468833.

## Tags

Harish-Chandra Plancherel measure, real unitary group, discrete series, formal degree,
Weyl denominator, tempered dual, Sauvageot equidistribution
-/

public section

namespace PaperLib.NumberTheory.Automorphic.SauvageotPlancherel

open Filter MeasureTheory Topology
open scoped BigOperators ENNReal NNReal

/-! ### 1. Positive Root System of `U(p, q)` and Harish-Chandra Formal Degree -/

section HarishChandraFormalDegree

/-- The finite set of positive root index pairs `{(i, j) : Fin n × Fin n | i < j}` for the
type-`A_{n-1}` root system of `U(p, q)` with `n = p + q`. -/
@[expose]
def hcPositiveRootPairs (n : ℕ) : Finset (Fin n × Fin n) :=
  Finset.univ.filter fun pair ↦ pair.1 < pair.2

/-- Membership characterization for `hcPositiveRootPairs n`. -/
theorem mem_hcPositiveRootPairs {n : ℕ} {i j : Fin n} :
    (i, j) ∈ hcPositiveRootPairs n ↔ i < j := by
  simp only [hcPositiveRootPairs, Finset.mem_filter, Finset.mem_univ, true_and]

private def castPairEmb (n : ℕ) : Fin n × Fin n ↪ Fin (n + 1) × Fin (n + 1) :=
  ⟨fun pair ↦ (pair.1.castSucc, pair.2.castSucc), fun a b hab ↦ by
    rcases a with ⟨a1, a2⟩
    rcases b with ⟨b1, b2⟩
    simp only [Prod.mk.injEq] at hab
    exact Prod.ext (Fin.castSucc_injective n hab.1) (Fin.castSucc_injective n hab.2)⟩

private def topPairEmb (n : ℕ) : Fin n ↪ Fin (n + 1) × Fin (n + 1) :=
  ⟨fun i ↦ (i.castSucc, Fin.last n), fun i j hij ↦ by
    simp only [Prod.mk.injEq] at hij
    exact Fin.castSucc_injective n hij.1⟩

private lemma hcPositiveRootPairs_succ_partition (n : ℕ) :
    hcPositiveRootPairs (n + 1) =
      (hcPositiveRootPairs n).map (castPairEmb n) ∪ Finset.univ.map (topPairEmb n) ∧
    Disjoint ((hcPositiveRootPairs n).map (castPairEmb n))
      (Finset.univ.map (topPairEmb n)) := by
  constructor
  · ext ⟨i, j⟩
    simp only [mem_hcPositiveRootPairs, Finset.mem_union, Finset.mem_map, Finset.mem_univ,
      true_and]
    constructor
    · intro hij
      by_cases hj : j = Fin.last n
      · right
        have hi : i.val < n := by
          have hlt : i.val < j.val := hij
          rw [hj, Fin.val_last] at hlt
          exact hlt
        refine ⟨⟨i.val, hi⟩, ?_⟩
        exact Prod.ext (Fin.ext rfl) hj.symm
      · left
        have hj' : j.val < n := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp j.isLt) fun h ↦
          hj (Fin.ext h)
        have hi' : i.val < n := Nat.lt_trans hij hj'
        refine ⟨(⟨i.val, hi'⟩, ⟨j.val, hj'⟩), mem_hcPositiveRootPairs.mpr hij, ?_⟩
        exact Prod.ext (Fin.ext rfl) (Fin.ext rfl)
    · rintro (⟨⟨a, b⟩, hab, hEq⟩ | ⟨a, hEq⟩)
      · have h1 : a.castSucc = i := congrArg Prod.fst hEq
        have h2 : b.castSucc = j := congrArg Prod.snd hEq
        rw [← h1, ← h2]
        exact Fin.castSucc_lt_castSucc_iff.mpr (mem_hcPositiveRootPairs.mp hab)
      · have h1 : a.castSucc = i := congrArg Prod.fst hEq
        have h2 : Fin.last n = j := congrArg Prod.snd hEq
        rw [← h1, ← h2]
        exact a.isLt
  · rw [Finset.disjoint_left]
    intro x hx1 hx2
    rcases Finset.mem_map.mp hx1 with ⟨⟨a, b⟩, _, rfl⟩
    rcases Finset.mem_map.mp hx2 with ⟨c, _, hc⟩
    have h2 : Fin.last n = b.castSucc := congrArg Prod.snd hc
    exact Fin.castSucc_ne_last b h2.symm

/-- Exact count of positive roots of type `A_{n-1}`: `|Φ⁺| = C(n, 2)`. -/
theorem card_hcPositiveRootPairs (n : ℕ) :
    (hcPositiveRootPairs n).card = Nat.choose n 2 := by
  induction n with
  | zero =>
    simp only [hcPositiveRootPairs, Finset.univ_eq_empty, Finset.filter_empty,
      Finset.card_empty, Nat.choose_zero_succ]
  | succ k ih =>
    rcases hcPositiveRootPairs_succ_partition k with ⟨hpart, hdisj⟩
    rw [hpart, Finset.card_union_of_disjoint hdisj, Finset.card_map, Finset.card_map,
      Finset.card_univ, Fintype.card_fin, ih, Nat.choose_succ_succ, Nat.choose_one_right, add_comm]

/-- Signed Harish-Chandra root product `ϖ(λ) = ∏_{i < j} (λ_i - λ_j)` on `Fin n → ℝ`. -/
@[expose]
def hcRootProduct {n : ℕ} (lam : Fin n → ℝ) : ℝ :=
  ∏ pair ∈ hcPositiveRootPairs n, (lam pair.1 - lam pair.2)

/-- Unsigned Harish-Chandra root product `|ϖ(λ)| = |∏_{i < j} (λ_i - λ_j)|`. -/
@[expose]
def hcAbsRootProduct {n : ℕ} (lam : Fin n → ℝ) : ℝ :=
  |hcRootProduct lam|

/-- Expansion of `hcAbsRootProduct lam` as the product of absolute root evaluations
`∏_{i < j} |λ_i - λ_j|`. -/
theorem hcAbsRootProduct_eq_prod_abs {n : ℕ} (lam : Fin n → ℝ) :
    hcAbsRootProduct lam = ∏ pair ∈ hcPositiveRootPairs n, |lam pair.1 - lam pair.2| := by
  unfold hcAbsRootProduct hcRootProduct
  exact Finset.abs_prod (hcPositiveRootPairs n) (fun pair ↦ lam pair.1 - lam pair.2)

/-- Nonnegativity of the Harish-Chandra absolute root product `|ϖ(λ)|`. -/
theorem hcAbsRootProduct_nonneg {n : ℕ} (lam : Fin n → ℝ) :
    0 ≤ hcAbsRootProduct lam :=
  abs_nonneg (hcRootProduct lam)

/-- Regularity predicate for a Harish-Chandra parameter `λ : Fin n → ℝ`: no root `e_i - e_j`
(`i ≠ j`) vanishes on `λ`, i.e., `λ` is injective. -/
@[expose]
def IsRegularHCParam {n : ℕ} (lam : Fin n → ℝ) : Prop :=
  Function.Injective lam

/-- Characterization of `IsRegularHCParam lam` by `Function.Injective lam`. -/
theorem isRegularHCParam_iff {n : ℕ} {lam : Fin n → ℝ} :
    IsRegularHCParam lam ↔ Function.Injective lam :=
  Iff.rfl

/-- Strict positivity equivalence: `0 < |ϖ(λ)|` if and only if `λ` is a regular Harish-Chandra
parameter. -/
theorem hcAbsRootProduct_pos_iff {n : ℕ} {lam : Fin n → ℝ} :
    0 < hcAbsRootProduct lam ↔ IsRegularHCParam lam := by
  rw [hcAbsRootProduct_eq_prod_abs, isRegularHCParam_iff]
  constructor
  · intro hpos i j hij
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hmem : (i, j) ∈ hcPositiveRootPairs n := mem_hcPositiveRootPairs.mpr hlt
      have hzero : ∏ pair ∈ hcPositiveRootPairs n, |lam pair.1 - lam pair.2| = 0 :=
        Finset.prod_eq_zero hmem (by simp only [hij, sub_self, abs_zero])
      linarith
    · have hmem : (j, i) ∈ hcPositiveRootPairs n := mem_hcPositiveRootPairs.mpr hgt
      have hzero : ∏ pair ∈ hcPositiveRootPairs n, |lam pair.1 - lam pair.2| = 0 :=
        Finset.prod_eq_zero hmem (by simp only [hij, sub_self, abs_zero])
      linarith
  · intro hinj
    refine Finset.prod_pos fun pair hpair ↦ ?_
    rw [abs_pos, sub_ne_zero]
    intro heq
    have hlt : pair.1 < pair.2 := (mem_hcPositiveRootPairs.mp hpair)
    exact hlt.ne (hinj heq)

/-- Vanishing equivalence: `|ϖ(λ)| = 0` if and only if `λ` is singular (`¬ IsRegularHCParam λ`). -/
theorem hcAbsRootProduct_eq_zero_iff {n : ℕ} {lam : Fin n → ℝ} :
    hcAbsRootProduct lam = 0 ↔ ¬ IsRegularHCParam lam := by
  rw [← hcAbsRootProduct_pos_iff]
  constructor
  · intro h0 hpos
    linarith
  · intro hnotpos
    exact le_antisymm (not_lt.mp hnotpos) (hcAbsRootProduct_nonneg lam)

/-- Central-character twist invariance: adding a constant `c` to every coordinate leaves
`|ϖ(λ)|` unchanged. -/
theorem hcAbsRootProduct_add_const {n : ℕ} (lam : Fin n → ℝ) (c : ℝ) :
    hcAbsRootProduct (fun i ↦ lam i + c) = hcAbsRootProduct lam := by
  simp only [hcAbsRootProduct_eq_prod_abs, add_sub_add_right_eq_sub]

/-- Homogeneous scaling of degree `|Φ⁺| = C(n, 2)`: `|ϖ(t · λ)| = |t|^{C(n, 2)} |ϖ(λ)|`. -/
theorem hcAbsRootProduct_smul {n : ℕ} (t : ℝ) (lam : Fin n → ℝ) :
    hcAbsRootProduct (fun i ↦ t * lam i) = |t| ^ Nat.choose n 2 * hcAbsRootProduct lam := by
  rw [hcAbsRootProduct_eq_prod_abs, hcAbsRootProduct_eq_prod_abs, ← card_hcPositiveRootPairs n]
  have hterm : ∀ pair ∈ hcPositiveRootPairs n,
      |t * lam pair.1 - t * lam pair.2| = |t| * |lam pair.1 - lam pair.2| := fun pair _ ↦ by
    rw [← mul_sub, abs_mul]
  rw [Finset.prod_congr rfl hterm, Finset.prod_mul_distrib, Finset.prod_const]

private lemma hcAbsRootProduct_sq_eq_offDiag {n : ℕ} (lam : Fin n → ℝ) :
    (hcAbsRootProduct lam) ^ 2 =
      ∏ pair ∈ (Finset.univ : Finset (Fin n)).offDiag, |lam pair.1 - lam pair.2| := by
  let lower : Finset (Fin n × Fin n) := Finset.univ.filter fun pair ↦ pair.2 < pair.1
  have hpart : (Finset.univ : Finset (Fin n)).offDiag = hcPositiveRootPairs n ∪ lower := by
    ext ⟨i, j⟩
    simp only [Finset.mem_offDiag, Finset.mem_univ, true_and, Finset.mem_union,
      mem_hcPositiveRootPairs, lower, Finset.mem_filter]
    exact ne_iff_lt_or_gt
  have hdisj : Disjoint (hcPositiveRootPairs n) lower := by
    rw [Finset.disjoint_left]
    intro ⟨i, j⟩ h1 h2
    simp only [mem_hcPositiveRootPairs, lower, Finset.mem_filter, Finset.mem_univ,
      true_and] at h1 h2
    exact lt_asymm h1 h2
  have hlower : ∏ pair ∈ lower, |lam pair.1 - lam pair.2| = hcAbsRootProduct lam := by
    rw [hcAbsRootProduct_eq_prod_abs]
    refine Finset.prod_bij (fun pair _ ↦ (pair.2, pair.1)) ?_ ?_ ?_ ?_
    · intro ⟨i, j⟩ hij
      simp only [lower, Finset.mem_filter, Finset.mem_univ, true_and] at hij
      exact mem_hcPositiveRootPairs.mpr hij
    · intro ⟨a1, a2⟩ _ ⟨b1, b2⟩ _ h
      simp only [Prod.mk.injEq] at h
      exact Prod.ext h.2 h.1
    · intro ⟨i, j⟩ hij
      refine ⟨(j, i), ?_, rfl⟩
      simp only [lower, Finset.mem_filter, Finset.mem_univ, true_and]
      exact mem_hcPositiveRootPairs.mp hij
    · intro ⟨i, j⟩ _
      exact abs_sub_comm (lam i) (lam j)
  rw [hpart, Finset.prod_union hdisj, hlower, ← hcAbsRootProduct_eq_prod_abs, sq]

/-- **Full Weyl-Group (`S_n`) Invariance of the Harish-Chandra Root Product**: for every
permutation `σ : Equiv.Perm (Fin n)`, `|ϖ(λ ∘ σ)| = |ϖ(λ)|`. In particular, all discrete-series
chambers in the same `L`-packet of `U(p, q)` share identical formal degrees. -/
theorem hcAbsRootProduct_comp_perm {n : ℕ} (lam : Fin n → ℝ) (σ : Equiv.Perm (Fin n)) :
    hcAbsRootProduct (lam ∘ σ) = hcAbsRootProduct lam := by
  have hsq : (hcAbsRootProduct (lam ∘ σ)) ^ 2 = (hcAbsRootProduct lam) ^ 2 := by
    rw [hcAbsRootProduct_sq_eq_offDiag, hcAbsRootProduct_sq_eq_offDiag]
    refine Finset.prod_bij (fun pair _ ↦ (σ pair.1, σ pair.2)) ?_ ?_ ?_ ?_
    · intro ⟨i, j⟩ hij
      simp only [Finset.mem_offDiag, Finset.mem_univ, true_and] at hij ⊢
      exact fun h ↦ hij (σ.injective h)
    · intro ⟨a1, a2⟩ _ ⟨b1, b2⟩ _ h
      simp only [Prod.mk.injEq] at h
      exact Prod.ext (σ.injective h.1) (σ.injective h.2)
    · intro ⟨i, j⟩ hij
      refine ⟨(σ.symm i, σ.symm j), ?_, by simp only [Equiv.apply_symm_apply]⟩
      simp only [Finset.mem_offDiag, Finset.mem_univ, true_and] at hij ⊢
      exact fun h ↦ hij (σ.symm.injective h)
    · intro ⟨i, j⟩ _
      rfl
  have h1 : 0 ≤ hcAbsRootProduct (lam ∘ σ) := hcAbsRootProduct_nonneg (lam ∘ σ)
  have h2 : 0 ≤ hcAbsRootProduct lam := hcAbsRootProduct_nonneg lam
  nlinarith

/-- The Weyl half-sum vector `ρ_i = (n - 1) / 2 - i` of the type-`A_{n-1}` root system. -/
@[expose]
noncomputable def hcWeylVector (n : ℕ) : Fin n → ℝ :=
  fun i ↦ ((n : ℝ) - 1) / 2 - (i : ℝ)

/-- Exact root evaluation on the Weyl half-sum: `ρ_i - ρ_j = j - i`. -/
theorem hcWeylVector_sub (n : ℕ) (i j : Fin n) :
    hcWeylVector n i - hcWeylVector n j = (j : ℝ) - (i : ℝ) := by
  unfold hcWeylVector
  ring

/-- The Weyl half-sum vector `ρ` is always a regular Harish-Chandra parameter. -/
theorem isRegularHCParam_hcWeylVector (n : ℕ) :
    IsRegularHCParam (hcWeylVector n) := by
  intro i j hij
  have hsub : (j : ℝ) - (i : ℝ) = 0 := by
    rw [← hcWeylVector_sub, hij, sub_self]
  have hval : (i.val : ℝ) = (j.val : ℝ) := by linarith
  exact Fin.ext (Nat.cast_injective hval)

/-- The Weyl denominator constant `ϖ(ρ) = ∏_{i < j} (j - i)` for type `A_{n-1}`. -/
@[expose]
noncomputable def hcWeylDenominator (n : ℕ) : ℝ :=
  hcAbsRootProduct (hcWeylVector n)

/-- Strict positivity of the Weyl denominator constant `ϖ(ρ) > 0`. -/
theorem hcWeylDenominator_pos (n : ℕ) :
    0 < hcWeylDenominator n :=
  hcAbsRootProduct_pos_iff.mpr (isRegularHCParam_hcWeylVector n)

private lemma prod_sub_fin_eq_factorial (n : ℕ) :
    ∏ i : Fin n, ((n : ℝ) - (i.val : ℝ)) = (Nat.factorial n : ℝ) := by
  induction n with
  | zero =>
    simp only [Finset.univ_eq_empty, Finset.prod_empty, Nat.factorial_zero, Nat.cast_one]
  | succ k ih =>
    rw [Fin.prod_univ_succ]
    have hshift : ∀ i : Fin k, ((k + 1 : ℕ) : ℝ) - ((i.succ.val : ℕ) : ℝ) =
        (k : ℝ) - (i.val : ℝ) := fun i ↦ by
      simp only [Fin.val_succ, Nat.cast_add, Nat.cast_one]
      ring
    simp only [Fin.val_zero, Nat.cast_zero, sub_zero]
    rw [Finset.prod_congr rfl (fun i _ ↦ hshift i), ih, Nat.factorial_succ, Nat.cast_mul]

/-- **Barnes Superfactorial Identity for the Weyl Denominator**:
`ϖ(ρ) = ∏_{0 ≤ i < j < n} (j - i) = ∏_{k=0}^{n-1} k!`. -/
theorem hcWeylDenominator_eq_prod_factorial (n : ℕ) :
    hcWeylDenominator n = ∏ k ∈ Finset.range n, (Nat.factorial k : ℝ) := by
  induction n with
  | zero =>
    simp only [hcWeylDenominator, hcAbsRootProduct_eq_prod_abs, hcPositiveRootPairs,
      Finset.univ_eq_empty, Finset.filter_empty, Finset.prod_empty, Finset.range_zero]
  | succ k ih =>
    rw [Finset.prod_range_succ, ← ih]
    rw [hcWeylDenominator, hcAbsRootProduct_eq_prod_abs, hcWeylDenominator,
      hcAbsRootProduct_eq_prod_abs]
    rcases hcPositiveRootPairs_succ_partition k with ⟨hpart, hdisj⟩
    rw [hpart, Finset.prod_union hdisj, Finset.prod_map, Finset.prod_map]
    congr 1
    · refine Finset.prod_congr rfl fun ⟨a, b⟩ _ ↦ ?_
      change |hcWeylVector (k + 1) a.castSucc - hcWeylVector (k + 1) b.castSucc| =
        |hcWeylVector k a - hcWeylVector k b|
      rw [hcWeylVector_sub, hcWeylVector_sub, Fin.val_castSucc, Fin.val_castSucc]
    · rw [← prod_sub_fin_eq_factorial k]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      change |hcWeylVector (k + 1) i.castSucc - hcWeylVector (k + 1) (Fin.last k)| =
        (k : ℝ) - (i.val : ℝ)
      rw [hcWeylVector_sub, Fin.val_last, Fin.val_castSucc]
      exact abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr (le_of_lt i.isLt)))

/-- Normalized Harish-Chandra formal degree `|ϖ(λ)| / ϖ(ρ)` (taking values in `ℝ≥0`).
For compact `U(n) = U(n, 0)` and dominant weight `μ`, setting `λ = μ + ρ` recovers the Weyl
dimension formula. -/
@[expose]
noncomputable def hcNormalizedFormalDegree {n : ℕ} (lam : Fin n → ℝ) : ℝ≥0 :=
  Real.toNNReal (hcAbsRootProduct lam / hcWeylDenominator n)

/-- Real coercion of `hcNormalizedFormalDegree lam`. -/
theorem coe_hcNormalizedFormalDegree {n : ℕ} (lam : Fin n → ℝ) :
    (hcNormalizedFormalDegree lam : ℝ) = hcAbsRootProduct lam / hcWeylDenominator n :=
  Real.coe_toNNReal _ (div_nonneg (hcAbsRootProduct_nonneg lam) (hcWeylDenominator_pos n).le)

/-- Strict positivity equivalence for `hcNormalizedFormalDegree`. -/
theorem hcNormalizedFormalDegree_pos_iff {n : ℕ} {lam : Fin n → ℝ} :
    0 < hcNormalizedFormalDegree lam ↔ IsRegularHCParam lam := by
  rw [← NNReal.coe_pos, coe_hcNormalizedFormalDegree,
    div_pos_iff_of_pos_right (hcWeylDenominator_pos n), hcAbsRootProduct_pos_iff]

/-- Weyl-group (`S_n`) invariance of `hcNormalizedFormalDegree`. -/
theorem hcNormalizedFormalDegree_comp_perm {n : ℕ} (lam : Fin n → ℝ)
    (σ : Equiv.Perm (Fin n)) :
    hcNormalizedFormalDegree (lam ∘ σ) = hcNormalizedFormalDegree lam := by
  ext
  rw [coe_hcNormalizedFormalDegree, coe_hcNormalizedFormalDegree, hcAbsRootProduct_comp_perm]

/-- Central-character shift invariance of `hcNormalizedFormalDegree`. -/
theorem hcNormalizedFormalDegree_add_const {n : ℕ} (lam : Fin n → ℝ) (c : ℝ) :
    hcNormalizedFormalDegree (fun i ↦ lam i + c) = hcNormalizedFormalDegree lam := by
  ext
  rw [coe_hcNormalizedFormalDegree, coe_hcNormalizedFormalDegree, hcAbsRootProduct_add_const]

/-- Polynomial scaling homogeneity of `hcNormalizedFormalDegree` of degree `C(n, 2)`. -/
theorem hcNormalizedFormalDegree_smul {n : ℕ} (t : ℝ) (lam : Fin n → ℝ) :
    (hcNormalizedFormalDegree (fun i ↦ t * lam i) : ℝ) =
      |t| ^ Nat.choose n 2 * (hcNormalizedFormalDegree lam : ℝ) := by
  rw [coe_hcNormalizedFormalDegree, coe_hcNormalizedFormalDegree, hcAbsRootProduct_smul,
    mul_div_assoc]

/-- Normalization at the Weyl half-sum `ρ`: `hcNormalizedFormalDegree (hcWeylVector n) = 1`. -/
@[simp]
theorem hcNormalizedFormalDegree_weylVector (n : ℕ) :
    hcNormalizedFormalDegree (hcWeylVector n) = 1 := by
  ext
  rw [coe_hcNormalizedFormalDegree, NNReal.coe_one]
  exact div_self (hcWeylDenominator_pos n).ne'

end HarishChandraFormalDegree

/-! ### 2. Explicit Continuous Harish-Chandra Plancherel Density Factors -/

section ContinuousPlancherelFactors

/-- The rank-1 even (spherical) Harish-Chandra continuous Plancherel density factor
`ν ↦ ν * tanh(π ν)` arising on real rank-1 root spaces of `U(p, q)`. -/
@[expose]
noncomputable def hcTanhFactor (ν : ℝ) : ℝ :=
  ν * Real.tanh (Real.pi * ν)

/-- Evenness of the Harish-Chandra hyperbolic-tangent Plancherel factor. -/
theorem hcTanhFactor_neg (ν : ℝ) : hcTanhFactor (-ν) = hcTanhFactor ν := by
  unfold hcTanhFactor
  rw [mul_neg, Real.tanh_eq_sinh_div_cosh, Real.sinh_neg, Real.cosh_neg, neg_div, mul_neg,
    neg_mul, neg_neg, ← Real.tanh_eq_sinh_div_cosh]

/-- Vanishing of `hcTanhFactor` at the origin `ν = 0`. -/
@[simp]
theorem hcTanhFactor_zero : hcTanhFactor 0 = 0 := by
  simp only [hcTanhFactor, zero_mul]

private lemma tanh_pos_of_pos {x : ℝ} (hx : 0 < x) : 0 < Real.tanh x := by
  rw [Real.tanh_eq_sinh_div_cosh]
  exact div_pos (Real.sinh_pos_iff.mpr hx) (Real.cosh_pos x)

private lemma tanh_le_one (x : ℝ) : Real.tanh x ≤ 1 := by
  rw [Real.tanh_eq_sinh_div_cosh, div_le_one (Real.cosh_pos x)]
  have hsq : Real.cosh x ^ 2 - Real.sinh x ^ 2 = 1 := Real.cosh_sq_sub_sinh_sq x
  have hcosh : 0 < Real.cosh x := Real.cosh_pos x
  nlinarith

private lemma tanh_mono {x y : ℝ} (hxy : x ≤ y) : Real.tanh x ≤ Real.tanh y := by
  rw [Real.tanh_eq_sinh_div_cosh, Real.tanh_eq_sinh_div_cosh,
    div_le_div_iff₀ (Real.cosh_pos x) (Real.cosh_pos y)]
  have hsub : Real.sinh y * Real.cosh x - Real.sinh x * Real.cosh y = Real.sinh (y - x) := by
    rw [Real.sinh_sub]
    ring
  have hnn : 0 ≤ Real.sinh (y - x) := Real.sinh_nonneg_iff.mpr (sub_nonneg.mpr hxy)
  linarith

/-- Nonnegativity of `hcTanhFactor ν` for all `ν ∈ ℝ`. -/
theorem hcTanhFactor_nonneg (ν : ℝ) : 0 ≤ hcTanhFactor ν := by
  rcases le_total 0 ν with hν | hν
  · rcases eq_or_lt_of_le hν with rfl | hpos
    · simp only [hcTanhFactor_zero, le_refl]
    · exact (mul_pos hpos (tanh_pos_of_pos (mul_pos Real.pi_pos hpos))).le
  · rw [← hcTanhFactor_neg]
    have hpos : 0 ≤ -ν := neg_nonneg.mpr hν
    rcases eq_or_lt_of_le hpos with h0 | hgt
    · rw [← h0, hcTanhFactor_zero]
    · exact (mul_pos hgt (tanh_pos_of_pos (mul_pos Real.pi_pos hgt))).le

/-- Strict positivity equivalence: `0 < ν tanh(π ν)` if and only if `ν ≠ 0`. -/
theorem hcTanhFactor_pos_iff {ν : ℝ} : 0 < hcTanhFactor ν ↔ ν ≠ 0 := by
  constructor
  · intro hpos h0
    rw [h0, hcTanhFactor_zero] at hpos
    exact lt_irrefl 0 hpos
  · intro hne
    rcases lt_or_gt_of_ne hne with hneg | hpos
    · rw [← hcTanhFactor_neg]
      have hgt : 0 < -ν := neg_pos.mpr hneg
      exact mul_pos hgt (tanh_pos_of_pos (mul_pos Real.pi_pos hgt))
    · exact mul_pos hpos (tanh_pos_of_pos (mul_pos Real.pi_pos hpos))

/-- Global continuity of the Harish-Chandra hyperbolic-tangent Plancherel factor. -/
theorem continuous_hcTanhFactor : Continuous hcTanhFactor := by
  have htanh : Continuous (fun ν : ℝ ↦ Real.tanh (Real.pi * ν)) := by
    have hEq : (fun ν : ℝ ↦ Real.tanh (Real.pi * ν)) =
        fun ν : ℝ ↦ Real.sinh (Real.pi * ν) / Real.cosh (Real.pi * ν) := by
      ext ν
      exact Real.tanh_eq_sinh_div_cosh (Real.pi * ν)
    rw [hEq]
    exact (Real.continuous_sinh.comp (continuous_const.mul continuous_id)).div
      (Real.continuous_cosh.comp (continuous_const.mul continuous_id))
      (fun ν ↦ (Real.cosh_pos _).ne')
  exact continuous_id.mul htanh

/-- Tempered linear upper bound `ν tanh(π ν) ≤ |ν|` for all `ν ∈ ℝ`. -/
theorem hcTanhFactor_le_abs (ν : ℝ) : hcTanhFactor ν ≤ |ν| := by
  rcases le_total 0 ν with hν | hν
  · rw [abs_of_nonneg hν]
    unfold hcTanhFactor
    calc
      ν * Real.tanh (Real.pi * ν) ≤ ν * 1 := mul_le_mul_of_nonneg_left (tanh_le_one _) hν
      _ = ν := mul_one ν
  · rw [← hcTanhFactor_neg, abs_of_nonpos hν]
    have hnn : 0 ≤ -ν := neg_nonneg.mpr hν
    unfold hcTanhFactor
    calc
      -ν * Real.tanh (Real.pi * -ν) ≤ -ν * 1 := mul_le_mul_of_nonneg_left (tanh_le_one _) hnn
      _ = -ν := mul_one (-ν)

/-- Asymptotic linear lower bound: for `1 ≤ |ν|`, `|ν| tanh(π) ≤ ν tanh(π ν)`. -/
theorem hcTanhFactor_ge_of_one_le_abs {ν : ℝ} (hν : 1 ≤ |ν|) :
    |ν| * Real.tanh Real.pi ≤ hcTanhFactor ν := by
  rcases le_total 0 ν with hnn | hnp
  · rw [abs_of_nonneg hnn] at hν ⊢
    unfold hcTanhFactor
    have hpi : Real.pi ≤ Real.pi * ν := by
      calc
        Real.pi = Real.pi * 1 := (mul_one Real.pi).symm
        _ ≤ Real.pi * ν := mul_le_mul_of_nonneg_left hν Real.pi_pos.le
    exact mul_le_mul_of_nonneg_left (tanh_mono hpi) hnn
  · rw [abs_of_nonpos hnp] at hν ⊢
    rw [← hcTanhFactor_neg]
    have hnn' : 0 ≤ -ν := neg_nonneg.mpr hnp
    unfold hcTanhFactor
    have hpi : Real.pi ≤ Real.pi * -ν := by
      calc
        Real.pi = Real.pi * 1 := (mul_one Real.pi).symm
        _ ≤ Real.pi * -ν := mul_le_mul_of_nonneg_left hν Real.pi_pos.le
    exact mul_le_mul_of_nonneg_left (tanh_mono hpi) hnn'

/-- Nonnegative-real coercion of the Harish-Chandra hyperbolic-tangent Plancherel factor. -/
@[expose]
noncomputable def hcTanhFactorNNReal (ν : ℝ) : ℝ≥0 :=
  Real.toNNReal (hcTanhFactor ν)

/-- Coercion identity `(hcTanhFactorNNReal ν : ℝ) = hcTanhFactor ν`. -/
@[simp]
theorem coe_hcTanhFactorNNReal (ν : ℝ) : (hcTanhFactorNNReal ν : ℝ) = hcTanhFactor ν :=
  Real.coe_toNNReal _ (hcTanhFactor_nonneg ν)

/-- Continuity of `hcTanhFactorNNReal : ℝ → ℝ≥0`. -/
theorem continuous_hcTanhFactorNNReal : Continuous hcTanhFactorNNReal :=
  continuous_real_toNNReal.comp continuous_hcTanhFactor

/-- The complex-root Harish-Chandra Plancherel factor `ν ↦ ν^2 + (m / 2)^2` arising on
`GL_2(ℂ)` Levi blocks of `U(p, q)`. -/
@[expose]
noncomputable def hcComplexRootFactor (m : ℤ) (ν : ℝ) : ℝ :=
  ν ^ 2 + ((m : ℝ) / 2) ^ 2

/-- Nonnegativity of `hcComplexRootFactor m ν`. -/
theorem hcComplexRootFactor_nonneg (m : ℤ) (ν : ℝ) : 0 ≤ hcComplexRootFactor m ν := by
  unfold hcComplexRootFactor
  positivity

/-- Evenness of `hcComplexRootFactor m ν` in the continuous parameter `ν`. -/
theorem hcComplexRootFactor_neg (m : ℤ) (ν : ℝ) :
    hcComplexRootFactor m (-ν) = hcComplexRootFactor m ν := by
  unfold hcComplexRootFactor
  ring

/-- Global continuity of `hcComplexRootFactor m`. -/
theorem continuous_hcComplexRootFactor (m : ℤ) : Continuous (hcComplexRootFactor m) := by
  unfold hcComplexRootFactor
  fun_prop

end ContinuousPlancherelFactors

/-! ### 3. Unitary Plancherel Measure Datum and Discrete-Plus-Continuous Decomposition -/

section UnitaryPlancherelMeasure

/-- **Harish-Chandra Archimedean Plancherel Measure for `U(p, q)`**: pure-data carrier
encoding the real unitary signature `(p, q)`, Haar normalization constant `haarNorm`, a finite
discrete-series packet `discreteSupport ⊆ Θ`, Harish-Chandra parameters
`hcParam : Θ → (Fin (p + q) → ℝ)`, a continuous-stratum base measure `contBaseMeasure`, and
continuous Harish-Chandra Plancherel density `contDensity : Θ → ℝ≥0`. -/
structure UnitaryPlancherelMeasure (Θ : Type*) [MeasurableSpace Θ] where
  /-- Positive signature index `p` of `U(p, q)`. -/
  p : ℕ
  /-- Negative signature index `q` of `U(p, q)`. -/
  q : ℕ
  /-- Haar-measure normalization constant `c_G ≥ 0`. -/
  haarNorm : ℝ≥0
  /-- Finite packet of discrete-series points `F ⊆ Θ`. -/
  discreteSupport : Finset Θ
  /-- Harish-Chandra parameter `λ(π) : Fin (p + q) → ℝ` attached to each `π : Θ`. -/
  hcParam : Θ → (Fin (p + q) → ℝ)
  /-- Base reference measure on the continuous Levi strata of `Θ`. -/
  contBaseMeasure : Measure Θ
  /-- Continuous Harish-Chandra Plancherel density `ρ_cont : Θ → ℝ≥0`. -/
  contDensity : Θ → ℝ≥0

/-- Transparent interface abbreviation `UnitaryPlancherelMeasureDatum` for
`UnitaryPlancherelMeasure`. -/
abbrev UnitaryPlancherelMeasureDatum := UnitaryPlancherelMeasure

namespace UnitaryPlancherelMeasure

variable {Θ : Type*} [MeasurableSpace Θ]

/-- Complex rank `n = p + q` of `U(p, q)` (equal to the rank of the compact Cartan subgroup). -/
@[expose]
def rank (D : UnitaryPlancherelMeasureDatum Θ) : ℕ :=
  D.p + D.q

/-- Real rank `min p q` of `U(p, q)`. -/
@[expose]
def realRank (D : UnitaryPlancherelMeasureDatum Θ) : ℕ :=
  min D.p D.q

/-- Real dimension `2 p q` of the Hermitian symmetric space `U(p, q) / (U(p) × U(q))`. -/
@[expose]
def symmetricSpaceDim (D : UnitaryPlancherelMeasureDatum Θ) : ℕ :=
  2 * D.p * D.q

/-- Cardinality `|W_G / W_K| = C(p + q, p)` of a regular discrete-series `L`-packet of `U(p, q)`. -/
@[expose]
def lPacketSize (D : UnitaryPlancherelMeasureDatum Θ) : ℕ :=
  Nat.choose (D.p + D.q) D.p

/-- Defining equation for `D.lPacketSize`. -/
@[simp]
theorem lPacketSize_eq (D : UnitaryPlancherelMeasureDatum Θ) :
    D.lPacketSize = Nat.choose (D.p + D.q) D.p :=
  rfl

/-- Number of positive compact roots `C(p, 2) + C(q, 2)` of `K = U(p) × U(q)`. -/
@[expose]
def numPositiveCompactRoots (D : UnitaryPlancherelMeasureDatum Θ) : ℕ :=
  Nat.choose D.p 2 + Nat.choose D.q 2

/-- Number of positive noncompact roots `p * q` of `U(p, q)`. -/
@[expose]
def numPositiveNoncompactRoots (D : UnitaryPlancherelMeasureDatum Θ) : ℕ :=
  D.p * D.q

/-- Exact root-system partition `|Φ_c⁺| + |Φ_nc⁺| = |Φ⁺| = C(p + q, 2)`. -/
theorem positiveRoot_partition (D : UnitaryPlancherelMeasureDatum Θ) :
    D.numPositiveCompactRoots + D.numPositiveNoncompactRoots = Nat.choose D.rank 2 := by
  unfold numPositiveCompactRoots numPositiveNoncompactRoots rank
  have h2 : ∀ m : ℕ, 2 * Nat.choose m 2 = m * (m - 1) := fun m ↦ by
    cases m with
    | zero => simp only [Nat.choose_zero_succ, mul_zero, zero_mul]
    | succ k =>
      rw [Nat.choose_two_right, Nat.add_sub_cancel]
      exact Nat.mul_div_cancel' (Nat.even_mul_pred_self (k + 1)).two_dvd
  have hlin : 2 * (Nat.choose D.p 2 + Nat.choose D.q 2 + D.p * D.q) =
      2 * Nat.choose (D.p + D.q) 2 := by
    rw [mul_add, mul_add, h2 D.p, h2 D.q, h2 (D.p + D.q)]
    cases hp : D.p with
    | zero =>
      simp only [zero_mul, zero_add, mul_zero, add_zero]
    | succ a =>
      cases hq : D.q with
      | zero =>
        simp only [mul_zero, add_zero, zero_mul]
      | succ b =>
        simp only [Nat.add_sub_cancel]
        have hsub : a + 1 + (b + 1) - 1 = a + b + 1 := by omega
        rw [hsub]
        ring
  omega

/-- Harish-Chandra discrete-series formal degree `d(π) = c_G · |ϖ(λ(π))| / ϖ(ρ)`. -/
@[expose]
noncomputable def formalDegree (D : UnitaryPlancherelMeasureDatum Θ) (π : Θ) : ℝ≥0 :=
  D.haarNorm * hcNormalizedFormalDegree (D.hcParam π)

/-- Explicit real-valued formula for `D.formalDegree π`. -/
theorem formalDegree_coe (D : UnitaryPlancherelMeasureDatum Θ) (π : Θ) :
    (D.formalDegree π : ℝ) =
      (D.haarNorm : ℝ) * (hcAbsRootProduct (D.hcParam π) / hcWeylDenominator (D.p + D.q)) := by
  unfold formalDegree
  rw [NNReal.coe_mul, coe_hcNormalizedFormalDegree]

/-- Strict positivity equivalence for `D.formalDegree π`. -/
theorem formalDegree_pos_iff (D : UnitaryPlancherelMeasureDatum Θ) (π : Θ) :
    0 < D.formalDegree π ↔ 0 < D.haarNorm ∧ IsRegularHCParam (D.hcParam π) := by
  unfold formalDegree
  rw [pos_iff_ne_zero, mul_ne_zero_iff, ← pos_iff_ne_zero, ← pos_iff_ne_zero,
    hcNormalizedFormalDegree_pos_iff]

/-- Pure discrete-series Plancherel measure `μ_disc = ∑_{π ∈ F} d(π) δ_π`. -/
@[expose]
noncomputable def discreteMeasure (D : UnitaryPlancherelMeasureDatum Θ) : Measure Θ :=
  discretePacketMeasure D.discreteSupport (fun _ ↦ 1) D.formalDegree

/-- Defining equation for `D.discreteMeasure`. -/
theorem discreteMeasure_eq_packet (D : UnitaryPlancherelMeasureDatum Θ) :
    D.discreteMeasure = discretePacketMeasure D.discreteSupport (fun _ ↦ 1) D.formalDegree :=
  rfl

/-- Continuous Levi-stratum Plancherel measure `μ_cont = μ_base.withDensity ρ_cont`. -/
@[expose]
noncomputable def continuousMeasure (D : UnitaryPlancherelMeasureDatum Θ) : Measure Θ :=
  D.contBaseMeasure.withDensity (fun θ ↦ (D.contDensity θ : ℝ≥0∞))

/-- Vanishing of `D.continuousMeasure` when the continuous reference measure vanishes. -/
theorem continuousMeasure_eq_zero_of_base_zero (D : UnitaryPlancherelMeasureDatum Θ)
    (h0 : D.contBaseMeasure = 0) : D.continuousMeasure = 0 := by
  unfold continuousMeasure
  rw [h0, withDensity_zero_left]

/-- Full Harish-Chandra Plancherel measure `μ_Pl = μ_disc + μ_cont`. -/
@[expose]
noncomputable def plancherelMeasure (D : UnitaryPlancherelMeasureDatum Θ) : Measure Θ :=
  D.discreteMeasure + D.continuousMeasure

/-- Additive decomposition `D.plancherelMeasure = D.discreteMeasure + D.continuousMeasure`. -/
theorem plancherelMeasure_eq_add (D : UnitaryPlancherelMeasureDatum Θ) :
    D.plancherelMeasure = D.discreteMeasure + D.continuousMeasure :=
  rfl

/-- Null-singleton inheritance: if the continuous reference measure `contBaseMeasure` assigns zero
mass to every singleton, then `D.continuousMeasure` also satisfies `NullSingletonClass`. -/
theorem nullSingletonClass_continuousMeasure (D : UnitaryPlancherelMeasureDatum Θ)
    [NullSingletonClass D.contBaseMeasure] : NullSingletonClass D.continuousMeasure :=
  ⟨fun θ ↦ withDensity_absolutelyContinuous D.contBaseMeasure _ (measure_singleton θ)⟩

/-- Continuous-measure vanishing on any singleton when `contBaseMeasure` has null singletons. -/
theorem continuousMeasure_singleton_eq_zero (D : UnitaryPlancherelMeasureDatum Θ)
    [NullSingletonClass D.contBaseMeasure] (π : Θ) :
    D.continuousMeasure {π} = 0 := by
  have : NullSingletonClass D.continuousMeasure := D.nullSingletonClass_continuousMeasure
  exact measure_singleton π

end UnitaryPlancherelMeasure

/-- Regularity predicate on a `UnitaryPlancherelMeasureDatum`: strictly positive Haar
normalization `0 < D.haarNorm` and regular Harish-Chandra parameters at every discrete-series
point `π ∈ D.discreteSupport`. -/
@[expose]
def IsRegularDiscreteDatum {Θ : Type*} [MeasurableSpace Θ]
    (D : UnitaryPlancherelMeasureDatum Θ) : Prop :=
  0 < D.haarNorm ∧ ∀ π ∈ D.discreteSupport, IsRegularHCParam (D.hcParam π)

/-- Continuous/discrete decoupling predicate: `D.continuousMeasure {π} = 0` at every discrete-series
point `π ∈ D.discreteSupport`. -/
@[expose]
def IsDisjointContinuousOnDiscrete {Θ : Type*} [MeasurableSpace Θ]
    (D : UnitaryPlancherelMeasureDatum Θ) : Prop :=
  ∀ π ∈ D.discreteSupport, D.continuousMeasure {π} = 0

/-- Discrete-series `L`-packet predicate on `U(p, q)`: a finite packet `P ⊆ D.discreteSupport` of
cardinality `|W_G / W_K| = C(p + q, p)` attached to a regular Harish-Chandra parameter `lam` whose
members all lie in the `S_{p+q}`-Weyl orbit of `lam` and represent pairwise distinct
`W_K = S_p × S_q`-orbits (preserving the `{0, ..., p - 1}` signature block). -/
@[expose]
def IsDiscreteLPacket {Θ : Type*} [MeasurableSpace Θ]
    (D : UnitaryPlancherelMeasureDatum Θ) (P : Finset Θ) (lam : Fin (D.p + D.q) → ℝ) : Prop :=
  IsRegularHCParam lam ∧ P ⊆ D.discreteSupport ∧ P.card = D.lPacketSize ∧
    (∀ π ∈ P, ∃ σ : Equiv.Perm (Fin (D.p + D.q)), D.hcParam π = lam ∘ σ) ∧
    (∀ π₁ ∈ P, ∀ π₂ ∈ P, π₁ ≠ π₂ →
      ∀ τ : Equiv.Perm (Fin (D.p + D.q)),
        (∀ i : Fin (D.p + D.q), (τ i).val < D.p ↔ i.val < D.p) →
        D.hcParam π₁ ≠ D.hcParam π₂ ∘ τ)

/-- **Harish-Chandra Discrete-Series Plancherel Atom Formula** (Harish-Chandra 1976, Ann. of
Math. 104, MR0439994): at any discrete-series point `π ∈ D.discreteSupport` where the continuous
Plancherel stratum puts zero mass (`D.continuousMeasure {π} = 0`), the full Plancherel mass of
`{π}` equals the Harish-Chandra formal degree `d(π) = c_G · |ϖ(λ(π))| / ϖ(ρ)`, and is strictly
positive whenever `0 < D.haarNorm` and `λ(π)` is regular. -/
theorem harishChandra_discreteSeries_plancherel_atom {Θ : Type*} [MeasurableSpace Θ]
    [MeasurableSingletonClass Θ] (D : UnitaryPlancherelMeasureDatum Θ) {π : Θ}
    (hπ : π ∈ D.discreteSupport) (hcont : D.continuousMeasure {π} = 0) :
    D.plancherelMeasure.real {π} = (D.formalDegree π : ℝ) ∧
      (D.formalDegree π : ℝ) =
        (D.haarNorm : ℝ) * (hcAbsRootProduct (D.hcParam π) / hcWeylDenominator (D.p + D.q)) ∧
      (0 < D.haarNorm → IsRegularHCParam (D.hcParam π) → 0 < D.plancherelMeasure.real {π}) := by
  have hreal : D.plancherelMeasure.real {π} = (D.formalDegree π : ℝ) := by
    have hmeas : MeasurableSet ({π} : Set Θ) := measurableSet_singleton π
    have hdisc : D.discreteMeasure {π} = (D.formalDegree π : ℝ≥0∞) := by
      unfold UnitaryPlancherelMeasure.discreteMeasure
      rw [discretePacketMeasure_apply D.discreteSupport (fun _ ↦ 1) D.formalDegree hmeas]
      rw [Finset.sum_eq_single π]
      · simp only [Set.indicator_of_mem (Set.mem_singleton π), Nat.cast_one, one_mul]
      · intro b _ hb
        exact Set.indicator_of_notMem (by simpa only [Set.mem_singleton_iff] using hb) _
      · intro hnot
        exact False.elim (hnot hπ)
    rw [Measure.real, UnitaryPlancherelMeasure.plancherelMeasure, add_apply, hdisc,
      hcont, add_zero, ENNReal.coe_toReal]
  refine ⟨hreal, D.formalDegree_coe π, fun hhaar hreg ↦ ?_⟩
  rw [hreal, NNReal.coe_pos]
  exact (D.formalDegree_pos_iff π).mpr ⟨hhaar, hreg⟩

/-- Null-singleton specialization of `harishChandra_discreteSeries_plancherel_atom` when
`[NullSingletonClass D.contBaseMeasure]`. -/
theorem harishChandra_discreteSeries_plancherel_atom_of_nullSingleton {Θ : Type*}
    [MeasurableSpace Θ] [MeasurableSingletonClass Θ] (D : UnitaryPlancherelMeasureDatum Θ)
    [NullSingletonClass D.contBaseMeasure] {π : Θ} (hπ : π ∈ D.discreteSupport) :
    D.plancherelMeasure.real {π} = (D.formalDegree π : ℝ) :=
  (harishChandra_discreteSeries_plancherel_atom D hπ
    (D.continuousMeasure_singleton_eq_zero π)).1

/-- Non-discrete vanishing: if `π ∉ D.discreteSupport` and `D.continuousMeasure {π} = 0`, then
`{π}` carries zero Plancherel mass. -/
theorem harishChandra_nonDiscrete_plancherel_singleton_zero {Θ : Type*} [MeasurableSpace Θ]
    [MeasurableSingletonClass Θ] (D : UnitaryPlancherelMeasureDatum Θ) {π : Θ}
    (hπ : π ∉ D.discreteSupport) (hcont : D.continuousMeasure {π} = 0) :
    D.plancherelMeasure.real {π} = 0 := by
  have hmeas : MeasurableSet ({π} : Set Θ) := measurableSet_singleton π
  have hdisc : D.discreteMeasure {π} = 0 := by
    unfold UnitaryPlancherelMeasure.discreteMeasure
    rw [discretePacketMeasure_apply D.discreteSupport (fun _ ↦ 1) D.formalDegree hmeas]
    refine Finset.sum_eq_zero fun b hb ↦ ?_
    have hne : b ≠ π := fun h ↦ hπ (h ▸ hb)
    exact Set.indicator_of_notMem (by simpa only [Set.mem_singleton_iff] using hne) _
  rw [Measure.real, UnitaryPlancherelMeasure.plancherelMeasure, add_apply, hdisc,
    hcont, add_zero, ENNReal.toReal_zero]

/-- **Harish-Chandra Plancherel Integral Decomposition**: for measurable continuous density
`D.contDensity` and any `w : Θ → ℝ` with `θ ↦ (D.contDensity θ : ℝ) * w θ` integrable against
`D.contBaseMeasure`, the Plancherel integral splits explicitly into discrete formal-degree atoms
plus the density-weighted continuous Levi integral. -/
theorem harishChandra_plancherel_integral_decomp {Θ : Type*} [MeasurableSpace Θ]
    [MeasurableSingletonClass Θ] (D : UnitaryPlancherelMeasureDatum Θ)
    (hρ : Measurable D.contDensity) {w : Θ → ℝ}
    (hw : Integrable (fun θ ↦ (D.contDensity θ : ℝ) * w θ) D.contBaseMeasure) :
    (∫ θ, w θ ∂D.plancherelMeasure) =
      (∑ π ∈ D.discreteSupport, (D.formalDegree π : ℝ) * w π) +
        ∫ θ, (D.contDensity θ : ℝ) * w θ ∂D.contBaseMeasure := by
  have hint_disc : Integrable w D.discreteMeasure :=
    integrable_discretePacketMeasure D.discreteSupport (fun _ ↦ 1) D.formalDegree w
  have hint_cont : Integrable w D.continuousMeasure := by
    unfold UnitaryPlancherelMeasure.continuousMeasure
    rw [integrable_withDensity_iff_integrable_coe_smul hρ]
    simpa only [smul_eq_mul] using hw
  rw [UnitaryPlancherelMeasure.plancherelMeasure, integral_add_measure hint_disc hint_cont]
  congr 1
  · unfold UnitaryPlancherelMeasure.discreteMeasure
    rw [integral_discretePacketMeasure]
    refine Finset.sum_congr rfl fun π _ ↦ ?_
    simp only [Nat.cast_one, one_mul]
  · unfold UnitaryPlancherelMeasure.continuousMeasure
    rw [integral_withDensity_eq_integral_smul hρ]
    refine integral_congr_ae (Filter.Eventually.of_forall fun θ ↦ ?_)
    rfl

/-- **Harish-Chandra Plancherel Set-Integral Decomposition** on any measurable window `Ω ⊆ Θ`. -/
theorem harishChandra_plancherel_setIntegral_decomp {Θ : Type*} [MeasurableSpace Θ]
    [MeasurableSingletonClass Θ] (D : UnitaryPlancherelMeasureDatum Θ)
    (hρ : Measurable D.contDensity) {Ω : Set Θ} (hΩ : MeasurableSet Ω) [DecidablePred (· ∈ Ω)]
    {w : Θ → ℝ}
    (hw : IntegrableOn (fun θ ↦ (D.contDensity θ : ℝ) * w θ) Ω D.contBaseMeasure) :
    (∫ θ in Ω, w θ ∂D.plancherelMeasure) =
      (∑ π ∈ D.discreteSupport with π ∈ Ω, (D.formalDegree π : ℝ) * w π) +
        ∫ θ in Ω, (D.contDensity θ : ℝ) * w θ ∂D.contBaseMeasure := by
  have hint_disc : IntegrableOn w Ω D.discreteMeasure :=
    (integrable_discretePacketMeasure D.discreteSupport (fun _ ↦ 1) D.formalDegree w).integrableOn
  have hint_cont : IntegrableOn w Ω D.continuousMeasure := by
    rw [IntegrableOn, UnitaryPlancherelMeasure.continuousMeasure, restrict_withDensity hΩ,
      integrable_withDensity_iff_integrable_coe_smul hρ]
    exact hw
  rw [UnitaryPlancherelMeasure.plancherelMeasure, Measure.restrict_add,
    integral_add_measure hint_disc hint_cont]
  congr 1
  · unfold UnitaryPlancherelMeasure.discreteMeasure
    rw [setIntegral_discretePacketMeasure D.discreteSupport (fun _ ↦ 1) D.formalDegree hΩ w]
    refine Finset.sum_congr rfl fun π _ ↦ ?_
    simp only [Nat.cast_one, one_mul]
  · unfold UnitaryPlancherelMeasure.continuousMeasure
    rw [setIntegral_withDensity_eq_setIntegral_smul hρ w hΩ]
    refine setIntegral_congr_fun hΩ fun θ _ ↦ ?_
    rfl

/-- **Harish-Chandra Plancherel Real-Measure Decomposition** on a measurable window `Ω ⊆ Θ`:
`μ_Pl.real Ω = ∑_{π ∈ F ∩ Ω} d(π) + ∫_Ω ρ_cont dμ_base`. -/
theorem harishChandra_plancherel_measureReal_decomp {Θ : Type*} [MeasurableSpace Θ]
    [MeasurableSingletonClass Θ] (D : UnitaryPlancherelMeasureDatum Θ)
    (hρ : Measurable D.contDensity) {Ω : Set Θ} (hΩ : MeasurableSet Ω) [DecidablePred (· ∈ Ω)]
    (hρ_int : IntegrableOn (fun θ ↦ (D.contDensity θ : ℝ)) Ω D.contBaseMeasure) :
    D.plancherelMeasure.real Ω =
      (∑ π ∈ D.discreteSupport with π ∈ Ω, (D.formalDegree π : ℝ)) +
        ∫ θ in Ω, (D.contDensity θ : ℝ) ∂D.contBaseMeasure := by
  have h1 : IntegrableOn (fun θ ↦ (D.contDensity θ : ℝ) * (1 : ℝ)) Ω D.contBaseMeasure := by
    simpa only [mul_one] using hρ_int
  have hint := harishChandra_plancherel_setIntegral_decomp D hρ hΩ h1
  simp only [mul_one, integral_const, smul_eq_mul] at hint
  rw [Measure.real, Measure.restrict_apply MeasurableSet.univ, Set.univ_inter] at hint
  exact hint

/-- **Continuity-Set Characterization for Regular Harish-Chandra Plancherel Measures**: for a
regular discrete datum `D`, `Ω` is a `D.plancherelMeasure`-continuity set iff no discrete-series
point lies on `frontier Ω` and `Ω` is a `D.continuousMeasure`-continuity set. -/
theorem harishChandra_plancherel_continuitySet_iff {Θ : Type*} [TopologicalSpace Θ]
    [MeasurableSpace Θ] [OpensMeasurableSpace Θ] (D : UnitaryPlancherelMeasureDatum Θ)
    (hreg : IsRegularDiscreteDatum D) {Ω : Set Θ} :
    IsContinuitySet D.plancherelMeasure Ω ↔
      (∀ π ∈ D.discreteSupport, π ∉ frontier Ω) ∧ IsContinuitySet D.continuousMeasure Ω := by
  rw [UnitaryPlancherelMeasure.plancherelMeasure, isContinuitySet_add_iff]
  have hpos : ∀ π ∈ D.discreteSupport, (1 : ℕ) ≠ 0 ∧ D.formalDegree π ≠ 0 := fun π hπ ↦
    ⟨one_ne_zero, ((D.formalDegree_pos_iff π).mpr ⟨hreg.1, hreg.2 π hπ⟩).ne'⟩
  rw [UnitaryPlancherelMeasure.discreteMeasure,
    isContinuitySet_discretePacketMeasure_iff D.discreteSupport hpos]

/-- **Total Plancherel Mass of a Discrete-Series `L`-Packet of `U(p, q)`**: if `P` is a
discrete-series `L`-packet of size `|W_G / W_K| = C(p + q, p)` whose Harish-Chandra parameters
form a Weyl orbit of `lam`, and `D.continuousMeasure ↑P = 0`, then
`μ_Pl.real P = C(p + q, p) · (c_G · |ϖ(lam)| / ϖ(ρ))`. -/
theorem harishChandra_discreteSeries_lPacket_total_mass {Θ : Type*} [MeasurableSpace Θ]
    [MeasurableSingletonClass Θ] (D : UnitaryPlancherelMeasureDatum Θ)
    {P : Finset Θ} {lam : Fin (D.p + D.q) → ℝ}
    (hP : IsDiscreteLPacket D P lam) (hcont : D.continuousMeasure (P : Set Θ) = 0) :
    D.plancherelMeasure.real (P : Set Θ) =
      (Nat.choose (D.p + D.q) D.p : ℝ) *
        ((D.haarNorm : ℝ) * (hcAbsRootProduct lam / hcWeylDenominator (D.p + D.q))) := by
  classical
  have hmeas : MeasurableSet (P : Set Θ) := P.measurableSet
  rw [Measure.real, UnitaryPlancherelMeasure.plancherelMeasure, add_apply, hcont, add_zero]
  change D.discreteMeasure.real (P : Set Θ) = _
  unfold UnitaryPlancherelMeasure.discreteMeasure
  rw [discretePacketMeasure_real_apply D.discreteSupport (fun _ ↦ 1) D.formalDegree hmeas]
  have hsub : D.discreteSupport.filter (fun π ↦ π ∈ P) = P := by
    ext π; simp only [Finset.mem_filter, and_iff_right_iff_imp]; exact fun hπP ↦ hP.2.1 hπP
  have hsum : ∑ π ∈ D.discreteSupport,
      (P : Set Θ).indicator (fun π ↦ ((1 : ℕ) : ℝ) * (D.formalDegree π : ℝ)) π =
      ∑ π ∈ P, (D.formalDegree π : ℝ) := by
    conv_rhs => rw [← hsub]
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun π _ ↦ ?_
    by_cases hmem : π ∈ P
    · simp only [Set.indicator_of_mem (show π ∈ (P : Set Θ) from hmem), Nat.cast_one, one_mul,
        hmem, ite_true]
    · simp only [Set.indicator_of_notMem (show π ∉ (P : Set Θ) from hmem), hmem, ite_false]
  rw [hsum]
  have hconst : ∀ π ∈ P, (D.formalDegree π : ℝ) =
      (D.haarNorm : ℝ) * (hcAbsRootProduct lam / hcWeylDenominator (D.p + D.q)) := fun π hπP ↦ by
    rcases hP.2.2.2.1 π hπP with ⟨σ, hσ⟩
    rw [D.formalDegree_coe π, hσ, hcAbsRootProduct_comp_perm]
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul, hP.2.2.1]
  rfl

/-- **Sauvageot Equidistribution Bridge for Archimedean Harish-Chandra Plancherel Measures**:
if `ν n` converges to `D.plancherelMeasure` on an `L¹`-sandwich-dense admissible test space `𝒜`
and `D.continuousMeasure` is Radon, then on every relatively compact measurable continuity window
`Ω` avoiding `D.discreteSupport` on its boundary, `∫_Ω w d(ν n)` converges to the explicit
Harish-Chandra discrete-plus-continuous limit. -/
theorem harishChandra_plancherel_sauvageot_window_limit {𝒜 Θ : Type*}
    [AddCommGroup 𝒜] [Module ℝ 𝒜] [TopologicalSpace Θ] [T2Space Θ] [LocallyCompactSpace Θ]
    [MeasurableSpace Θ] [BorelSpace Θ] {transform : 𝒜 →ₗ[ℝ] (Θ → ℝ)}
    (D : UnitaryPlancherelMeasureDatum Θ)
    [IsFiniteMeasureOnCompacts D.continuousMeasure]
    [D.continuousMeasure.OuterRegular]
    [D.continuousMeasure.InnerRegularCompactLTTop]
    (hdense : IsSandwichDense transform D.plancherelMeasure)
    {Ω : Set Θ} (hΩ_meas : MeasurableSet Ω) (hΩ_compact : IsCompact (closure Ω))
    (hdisj_disc : ∀ π ∈ D.discreteSupport, π ∉ frontier Ω)
    (hcont_Ω : IsContinuitySet D.continuousMeasure Ω)
    [DecidablePred (· ∈ Ω)] {w : Θ → ℝ} (hw : Continuous w) {ν : ℕ → Measure Θ}
    (hint : ∀ f : 𝒜, Integrable (transform f) D.plancherelMeasure →
      ∀ᶠ n in atTop, Integrable (transform f) (ν n))
    (htrace : ∀ f : 𝒜, Integrable (transform f) D.plancherelMeasure →
      Tendsto (fun n ↦ ∫ θ, transform f θ ∂(ν n)) atTop
        (𝓝 (∫ θ, transform f θ ∂D.plancherelMeasure))) :
    Tendsto (fun n ↦ ∫ θ in Ω, w θ ∂(ν n)) atTop
      (𝓝 ((∑ π ∈ D.discreteSupport with π ∈ Ω, (D.formalDegree π : ℝ) * w π) +
        ∫ θ in Ω, w θ ∂D.continuousMeasure)) := by
  have hmain := sauvageot_mixed_plancherel_window_isolation
    (F := D.discreteSupport) (mult := fun _ ↦ 1) (formalDeg := D.formalDegree)
    (μ_cont := D.continuousMeasure) hdense hΩ_meas hΩ_compact hdisj_disc hcont_Ω hw hint htrace
  have hsimp :
      (∑ π ∈ D.discreteSupport with π ∈ Ω, ((1 : ℕ) : ℝ) * (D.formalDegree π : ℝ) * w π) =
        ∑ π ∈ D.discreteSupport with π ∈ Ω, (D.formalDegree π : ℝ) * w π := by
    refine Finset.sum_congr rfl fun π _ ↦ ?_
    simp only [Nat.cast_one, one_mul]
  rwa [hsimp] at hmain

end UnitaryPlancherelMeasure

/-! ### 4. Concrete Ground Witnesses and Drop-One Sharpness Counterexamples -/

section GroundWitnessesAndSharpness

private lemma hcAbsRootProduct_fin2 (a b : ℝ) :
    hcAbsRootProduct ![a, b] = |a - b| := by
  rw [hcAbsRootProduct_eq_prod_abs]
  have hset : hcPositiveRootPairs 2 = {(0, 1)} := by
    ext ⟨i, j⟩
    simp only [mem_hcPositiveRootPairs, Finset.mem_singleton, Prod.mk.injEq]
    fin_cases i <;> fin_cases j <;> decide
  rw [hset, Finset.prod_singleton]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]

private lemma hcAbsRootProduct_fin3 (a b c : ℝ) :
    hcAbsRootProduct ![a, b, c] = |a - b| * |a - c| * |b - c| := by
  rw [hcAbsRootProduct_eq_prod_abs]
  have hset : hcPositiveRootPairs 3 = {(0, 1), (0, 2), (1, 2)} := by
    ext ⟨i, j⟩
    simp only [mem_hcPositiveRootPairs, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
    fin_cases i <;> fin_cases j <;> decide
  rw [hset]
  rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

/-- **Concrete `U(1, 1)` Archimedean Plancherel Ground Witness (0-Binder)**: on `U(1, 1)`
(`p = 1, q = 1`, `rank = 2`, `|W_G / W_K| = 2`), the holomorphic/antiholomorphic discrete-series
`L`-packet `{-1, 1}` with Weyl-conjugate Harish-Chandra parameters `!(3/2, -1/2)` and
`!(-1/2, 3/2)` paired with the continuous `ν tanh(π ν)` Lebesgue stratum satisfies:
- `hcWeylDenominator 2 = 1`, formal degree `d(±1) = 2`,
- exact Plancherel atom evaluation `μ_Pl.real {1} = 2` and `μ_Pl.real {-1} = 2`,
- total discrete-series `L`-packet mass `μ_Pl.real {-1, 1} = 4`,
- continuous density `hcTanhFactor 1 > 0` and `hcTanhFactor 1 ≤ 1`. -/
theorem exists_u11_archimedeanPlancherel_realization :
    ∃ D : UnitaryPlancherelMeasureDatum ℝ,
      D.p = 1 ∧ D.q = 1 ∧ D.lPacketSize = 2 ∧
      hcWeylDenominator 2 = 1 ∧
      IsRegularDiscreteDatum D ∧
      IsDiscreteLPacket D ({-1, 1} : Finset ℝ) (D.hcParam 1) ∧
      D.plancherelMeasure.real ({(1 : ℝ)} : Set ℝ) = 2 ∧
      D.plancherelMeasure.real ({(-1 : ℝ)} : Set ℝ) = 2 ∧
      D.plancherelMeasure.real (({-1, 1} : Finset ℝ) : Set ℝ) = 4 ∧
      0 < hcTanhFactor 1 ∧ hcTanhFactor 1 ≤ 1 := by
  let lamPlus : Fin 2 → ℝ := ![(3 / 2 : ℝ), -(1 / 2 : ℝ)]
  let lamMinus : Fin 2 → ℝ := ![-(1 / 2 : ℝ), (3 / 2 : ℝ)]
  let D : UnitaryPlancherelMeasureDatum ℝ := {
    p := 1
    q := 1
    haarNorm := 1
    discreteSupport := {-1, 1}
    hcParam := fun θ ↦ if θ = 1 then lamPlus else lamMinus
    contBaseMeasure := volume
    contDensity := hcTanhFactorNNReal
  }
  have hden : hcWeylDenominator 2 = 1 := by
    rw [hcWeylDenominator_eq_prod_factorial]
    norm_num [Finset.prod_range_succ]
  have hplus : hcAbsRootProduct lamPlus = 2 := by
    dsimp only [lamPlus]
    rw [hcAbsRootProduct_fin2]
    norm_num
  have hminus : hcAbsRootProduct lamMinus = 2 := by
    dsimp only [lamMinus]
    rw [hcAbsRootProduct_fin2]
    norm_num
  have hregPlus : IsRegularHCParam lamPlus := hcAbsRootProduct_pos_iff.mp (by linarith)
  have hregMinus : IsRegularHCParam lamMinus := hcAbsRootProduct_pos_iff.mp (by linarith)
  have hregD : IsRegularDiscreteDatum D := by
    refine ⟨zero_lt_one, fun π hπ ↦ ?_⟩
    simp only [D] at hπ ⊢
    by_cases h1 : π = 1
    · simp only [h1, ite_true]
      exact hregPlus
    · simp only [h1, ite_false]
      exact hregMinus
  have hlPacket : IsDiscreteLPacket D ({-1, 1} : Finset ℝ) (D.hcParam 1) := by
    refine ⟨by simpa [D] using hregPlus, Finset.Subset.refl _,
      by norm_num [D, UnitaryPlancherelMeasure.lPacketSize], fun π hπ ↦ ?_,
      fun π₁ h₁ π₂ h₂ hne τ hτ heq ↦ ?_⟩
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hπ
      rcases hπ with rfl | rfl
      · refine ⟨Equiv.swap 0 1, ?_⟩
        have hne1 : (-1 : ℝ) ≠ 1 := by norm_num
        ext i; fin_cases i <;> simp [D, hne1, lamPlus, lamMinus]
      · exact ⟨Equiv.refl _, rfl⟩
    · have hτ0 : τ 0 = 0 := Fin.ext (Nat.lt_one_iff.mp ((hτ 0).mpr (by decide)))
      have h0 := congr_fun heq 0
      simp only [Function.comp_apply, hτ0] at h0
      simp only [Finset.mem_insert, Finset.mem_singleton] at h₁ h₂
      rcases h₁ with rfl | rfl <;> rcases h₂ with rfl | rfl
      · exact hne rfl
      · norm_num [D, lamPlus, lamMinus] at h0
      · norm_num [D, lamPlus, lamMinus] at h0
      · exact hne rfl
  have hfd1 : (D.formalDegree 1 : ℝ) = 2 := by
    rw [D.formalDegree_coe 1]
    simp only [D, ite_true, NNReal.coe_one, one_mul, hplus, hden, div_one]
  have hfdm1 : (D.formalDegree (-1) : ℝ) = 2 := by
    rw [D.formalDegree_coe (-1)]
    have hne : (-1 : ℝ) ≠ 1 := by norm_num
    simp only [D, hne, ite_false, NNReal.coe_one, one_mul, hminus, hden, div_one]
  have hnoBase : NullSingletonClass D.contBaseMeasure := by dsimp only [D]; infer_instance
  have hatom1 : D.plancherelMeasure.real ({(1 : ℝ)} : Set ℝ) = 2 := by
    rw [harishChandra_discreteSeries_plancherel_atom_of_nullSingleton D (by simp [D]), hfd1]
  have hatomm1 : D.plancherelMeasure.real ({(-1 : ℝ)} : Set ℝ) = 2 := by
    rw [harishChandra_discreteSeries_plancherel_atom_of_nullSingleton D (by simp [D]), hfdm1]
  have hcontP : D.continuousMeasure (({-1, 1} : Finset ℝ) : Set ℝ) = 0 := by
    have : NullSingletonClass D.continuousMeasure := D.nullSingletonClass_continuousMeasure
    exact Set.Finite.measure_zero (Finset.finite_toSet _) D.continuousMeasure
  have hmass : D.plancherelMeasure.real (({-1, 1} : Finset ℝ) : Set ℝ) = 4 := by
    rw [harishChandra_discreteSeries_lPacket_total_mass D hlPacket hcontP]
    simp only [D, ite_true, NNReal.coe_one, one_mul, hplus, hden, div_one]
    norm_num
  refine ⟨D, rfl, rfl, by norm_num [D, UnitaryPlancherelMeasure.lPacketSize], hden, hregD,
    hlPacket, hatom1, hatomm1, hmass, hcTanhFactor_pos_iff.mpr one_ne_zero, ?_⟩
  simpa only [abs_one] using hcTanhFactor_le_abs 1

/-- **Concrete `U(2, 1)` Formal-Degree and `L`-Packet Ground Witness (0-Binder)**: on `U(2, 1)`
(`p = 2, q = 1`, `rank = 3`, `|W_G / W_K| = 3`, `|Φ_c⁺| = 1`, `|Φ_nc⁺| = 2`), `ϖ(ρ) = 2`,
the regular parameter `λ = (3, 1, -1)` has normalized formal degree `8` across all three
Weyl-conjugate chambers giving total `L`-packet mass `24`, and the compact `U(3)` standard
representation weight `(1, 0, 0) + ρ = (2, 0, -1)` has Weyl dimension `3`. -/
theorem exists_u21_formalDegree_realization :
    ∃ D : UnitaryPlancherelMeasureDatum (Fin 3),
      D.p = 2 ∧ D.q = 1 ∧ D.lPacketSize = 3 ∧
      D.numPositiveCompactRoots = 1 ∧ D.numPositiveNoncompactRoots = 2 ∧
      hcWeylDenominator 3 = 2 ∧
      (hcNormalizedFormalDegree ![(3 : ℝ), 1, -1] : ℝ) = 8 ∧
      (hcNormalizedFormalDegree ![(2 : ℝ), 0, -1] : ℝ) = 3 ∧
      IsDiscreteLPacket D Finset.univ (D.hcParam 0) ∧
      D.plancherelMeasure.real (Set.univ : Set (Fin 3)) = 24 := by
  let lam0 : Fin 3 → ℝ := ![(3 : ℝ), 1, -1]
  let σ1 : Equiv.Perm (Fin 3) := Equiv.swap 0 2
  let σ2 : Equiv.Perm (Fin 3) := Equiv.swap 1 2
  let D : UnitaryPlancherelMeasureDatum (Fin 3) := {
    p := 2, q := 1, haarNorm := 1, discreteSupport := Finset.univ
    hcParam := fun k ↦ match k with | ⟨0, _⟩ => lam0 | ⟨1, _⟩ => lam0 ∘ σ1 | ⟨2, _⟩ => lam0 ∘ σ2
    contBaseMeasure := 0, contDensity := fun _ ↦ 0
  }
  have hden3 : hcWeylDenominator 3 = 2 := by
    rw [hcWeylDenominator_eq_prod_factorial]; norm_num [Finset.prod_range_succ]
  have hlam0 : hcAbsRootProduct lam0 = 16 := by
    dsimp only [lam0]; rw [hcAbsRootProduct_fin3]; norm_num
  have hdeg8 : (hcNormalizedFormalDegree lam0 : ℝ) = 8 := by
    rw [coe_hcNormalizedFormalDegree, hlam0, hden3]; norm_num
  have hdeg3 : (hcNormalizedFormalDegree ![(2 : ℝ), 0, -1] : ℝ) = 3 := by
    rw [coe_hcNormalizedFormalDegree, hcAbsRootProduct_fin3, hden3]; norm_num
  have hreg0 : IsRegularHCParam (D.hcParam 0) :=
    hcAbsRootProduct_pos_iff.mp (by change 0 < hcAbsRootProduct lam0; linarith)
  have hlPacket : IsDiscreteLPacket D Finset.univ (D.hcParam 0) := by
    refine ⟨hreg0, Finset.Subset.refl _, by norm_num [D, UnitaryPlancherelMeasure.lPacketSize],
      fun k _ ↦ ?_, fun k₁ _ k₂ _ hne τ hτ heq ↦ ?_⟩
    · fin_cases k
      · exact ⟨Equiv.refl _, rfl⟩
      · exact ⟨σ1, rfl⟩
      · exact ⟨σ2, rfl⟩
    · have hτ2 : τ 2 = 2 := by
        have hge : ¬ (τ 2).val < 2 := mt (hτ 2).mp (by decide)
        have hlt : (τ 2).val < 3 := (τ 2).isLt
        exact Fin.ext (by change (τ 2).val = 2; omega)
      have h2 := congr_fun heq 2
      simp only [Function.comp_apply, hτ2] at h2
      fin_cases k₁ <;> fin_cases k₂
      all_goals first | exact hne rfl | norm_num [D, lam0, σ1, σ2] at h2
  have hcont0 : D.continuousMeasure (Set.univ : Set (Fin 3)) = 0 := by
    simp only [UnitaryPlancherelMeasure.continuousMeasure, D, withDensity_zero_left,
      FunLike.coe_zero, Pi.zero_apply]
  have hmass : D.plancherelMeasure.real (Set.univ : Set (Fin 3)) = 24 := by
    have hEq : ((Finset.univ : Finset (Fin 3)) : Set (Fin 3)) = Set.univ := Finset.coe_univ
    rw [← hEq, harishChandra_discreteSeries_lPacket_total_mass D hlPacket (by rwa [hEq])]
    change (Nat.choose (2 + 1) 2 : ℝ) * ((1 : ℝ) * (hcAbsRootProduct lam0 / hcWeylDenominator 3)) =
      24
    rw [hlam0, hden3]
    norm_num
  exact ⟨D, rfl, rfl, by norm_num [D, UnitaryPlancherelMeasure.lPacketSize],
    by norm_num [D, UnitaryPlancherelMeasure.numPositiveCompactRoots],
    by norm_num [D, UnitaryPlancherelMeasure.numPositiveNoncompactRoots],
    hden3, hdeg8, hdeg3, hlPacket, hmass⟩

/-- **Drop-One Sharpness (Regularity Necessary for Positive Formal Degree)**: on `U(1, 1)` with
`0 < D.haarNorm` and `0 ∈ D.discreteSupport`, dropping `IsRegularHCParam (D.hcParam 0)` via the
singular wall parameter `λ = (1, 1)` causes `D.formalDegree 0 = 0` and
`D.plancherelMeasure.real {0} = 0`. -/
theorem not_formalDegree_pos_of_singular_hcParam :
    ∃ D : UnitaryPlancherelMeasureDatum ℝ,
      0 < D.haarNorm ∧ (0 : ℝ) ∈ D.discreteSupport ∧ D.continuousMeasure {(0 : ℝ)} = 0 ∧
      ¬ IsRegularHCParam (D.hcParam 0) ∧
      D.formalDegree 0 = 0 ∧ D.plancherelMeasure.real ({(0 : ℝ)} : Set ℝ) = 0 := by
  let D : UnitaryPlancherelMeasureDatum ℝ := {
    p := 1
    q := 1
    haarNorm := 1
    discreteSupport := {0}
    hcParam := fun _ ↦ ![(1 : ℝ), 1]
    contBaseMeasure := volume
    contDensity := hcTanhFactorNNReal
  }
  have hsing : ¬ IsRegularHCParam (D.hcParam 0) := fun hinj ↦ by
    have h01 : (0 : Fin 2) = 1 := hinj (by simp [D])
    exact absurd h01 (by decide)
  have hnoBase : NullSingletonClass D.contBaseMeasure := by dsimp only [D]; infer_instance
  have hcont : D.continuousMeasure {(0 : ℝ)} = 0 := D.continuousMeasure_singleton_eq_zero 0
  have hfd0 : D.formalDegree 0 = 0 := by
    ext
    rw [D.formalDegree_coe 0, NNReal.coe_zero]
    have habs0 : hcAbsRootProduct (D.hcParam 0) = 0 := hcAbsRootProduct_eq_zero_iff.mpr hsing
    rw [habs0, zero_div, mul_zero]
  have hatom : D.plancherelMeasure.real ({(0 : ℝ)} : Set ℝ) = 0 := by
    rw [(harishChandra_discreteSeries_plancherel_atom D (by simp [D]) hcont).1, hfd0,
      NNReal.coe_zero]
  exact ⟨D, zero_lt_one, by simp [D], hcont, hsing, hfd0, hatom⟩

/-- **Drop-One Sharpness (Continuous-Stratum Nullity Necessary for Atom Formula)**: on `U(1, 1)`
with a regular parameter (`formalDegree 0 = 2`), replacing the atomless continuous reference
measure by `Measure.dirac 0` (violating `D.continuousMeasure {0} = 0`) shifts the singleton mass
to `3 ≠ 2 = D.formalDegree 0`. -/
theorem not_plancherel_atom_eq_formalDegree_without_cont_null :
    ∃ D : UnitaryPlancherelMeasureDatum ℝ,
      IsRegularDiscreteDatum D ∧ (0 : ℝ) ∈ D.discreteSupport ∧
      D.continuousMeasure {(0 : ℝ)} ≠ 0 ∧
      (D.formalDegree 0 : ℝ) = 2 ∧
      D.plancherelMeasure.real ({(0 : ℝ)} : Set ℝ) = 3 ∧
      D.plancherelMeasure.real ({(0 : ℝ)} : Set ℝ) ≠ (D.formalDegree 0 : ℝ) := by
  let lam : Fin 2 → ℝ := ![(3 / 2 : ℝ), -(1 / 2 : ℝ)]
  let D : UnitaryPlancherelMeasureDatum ℝ := {
    p := 1
    q := 1
    haarNorm := 1
    discreteSupport := {0}
    hcParam := fun _ ↦ lam
    contBaseMeasure := Measure.dirac 0
    contDensity := fun _ ↦ 1
  }
  have hden : hcWeylDenominator 2 = 1 := by
    rw [hcWeylDenominator_eq_prod_factorial]
    norm_num [Finset.prod_range_succ]
  have habs : hcAbsRootProduct lam = 2 := by
    dsimp only [lam]
    rw [hcAbsRootProduct_fin2]
    norm_num
  have hreg : IsRegularDiscreteDatum D :=
    ⟨zero_lt_one, fun _ _ ↦ hcAbsRootProduct_pos_iff.mp (by linarith)⟩
  have hfd : (D.formalDegree 0 : ℝ) = 2 := by
    rw [D.formalDegree_coe 0]
    simp only [D, NNReal.coe_one, one_mul, habs, hden, div_one]
  have hcont1 : D.continuousMeasure {(0 : ℝ)} = 1 := by
    unfold UnitaryPlancherelMeasure.continuousMeasure
    rw [withDensity_apply _ (measurableSet_singleton 0)]
    simp only [D, ENNReal.coe_one, lintegral_const, MeasurableSet.univ, Measure.restrict_apply,
      Set.univ_inter, one_mul]
    rw [Measure.dirac_apply' (0 : ℝ) (measurableSet_singleton 0),
      Set.indicator_of_mem (Set.mem_singleton (0 : ℝ)), Pi.one_apply]
  have hdisc2 : D.discreteMeasure {(0 : ℝ)} = (D.formalDegree 0 : ℝ≥0∞) := by
    unfold UnitaryPlancherelMeasure.discreteMeasure
    rw [discretePacketMeasure_apply D.discreteSupport (fun _ ↦ 1) D.formalDegree
      (measurableSet_singleton 0)]
    simp only [D, Finset.sum_singleton, Set.indicator_of_mem (Set.mem_singleton (0 : ℝ)),
      Nat.cast_one, one_mul]
  have hreal3 : D.plancherelMeasure.real ({(0 : ℝ)} : Set ℝ) = 3 := by
    rw [Measure.real, UnitaryPlancherelMeasure.plancherelMeasure, add_apply,
      hdisc2, hcont1, ENNReal.toReal_add ENNReal.coe_ne_top ENNReal.one_ne_top,
      ENNReal.coe_toReal, ENNReal.toReal_one, hfd]
    norm_num
  exact ⟨D, hreg, by simp [D], by rw [hcont1]; exact one_ne_zero, hfd, hreal3, by linarith⟩

/-- **Drop-One Sharpness (Weyl-Orbit Conjugacy Necessary for `L`-Packet Mass Formula)**: on
`U(1, 1)` (`lPacketSize = 2`), pairing two non-Weyl-conjugate regular parameters `!(3/2, -1/2)`
(formal degree `2`) and `!(5/2, -1/2)` (formal degree `3`) yields total mass `5 ≠ 2 * 2 = 4`. -/
theorem not_lPacket_mass_eq_choose_mul_without_weyl_conjugacy :
    ∃ D : UnitaryPlancherelMeasureDatum (Fin 2),
      D.p = 1 ∧ D.q = 1 ∧ IsRegularDiscreteDatum D ∧
      D.discreteSupport.card = D.lPacketSize ∧
      D.continuousMeasure (D.discreteSupport : Set (Fin 2)) = 0 ∧
      ¬ IsDiscreteLPacket D D.discreteSupport (D.hcParam 0) ∧
      D.plancherelMeasure.real (D.discreteSupport : Set (Fin 2)) = 5 ∧
      D.plancherelMeasure.real (D.discreteSupport : Set (Fin 2)) ≠
        (D.lPacketSize : ℝ) * (D.formalDegree 0 : ℝ) := by
  let lam0 : Fin 2 → ℝ := ![(3 / 2 : ℝ), -(1 / 2 : ℝ)]
  let lam1 : Fin 2 → ℝ := ![(5 / 2 : ℝ), -(1 / 2 : ℝ)]
  let D : UnitaryPlancherelMeasureDatum (Fin 2) := {
    p := 1
    q := 1
    haarNorm := 1
    discreteSupport := Finset.univ
    hcParam := fun k ↦ if k = 0 then lam0 else lam1
    contBaseMeasure := 0
    contDensity := fun _ ↦ 0
  }
  have hden : hcWeylDenominator 2 = 1 := by
    rw [hcWeylDenominator_eq_prod_factorial]
    norm_num [Finset.prod_range_succ]
  have habs0 : hcAbsRootProduct lam0 = 2 := by
    dsimp only [lam0]; rw [hcAbsRootProduct_fin2]; norm_num
  have habs1 : hcAbsRootProduct lam1 = 3 := by
    dsimp only [lam1]; rw [hcAbsRootProduct_fin2]; norm_num
  have hreg : IsRegularDiscreteDatum D := by
    refine ⟨zero_lt_one, fun k _ ↦ ?_⟩
    fin_cases k
    · exact hcAbsRootProduct_pos_iff.mp
        (by simpa [D] using (show 0 < hcAbsRootProduct lam0 by linarith))
    · exact hcAbsRootProduct_pos_iff.mp
        (by simpa [D] using (show 0 < hcAbsRootProduct lam1 by linarith))
  have hnot : ¬ IsDiscreteLPacket D D.discreteSupport (D.hcParam 0) := by
    intro hP
    rcases hP.2.2.2.1 1 (Finset.mem_univ 1) with ⟨σ, hσ⟩
    have hEq : hcAbsRootProduct lam1 = hcAbsRootProduct lam0 := by
      have h0 : D.hcParam 0 = lam0 := by simp [D]
      have h1 : D.hcParam 1 = lam1 := by simp [D]
      rw [← h1, ← h0, hσ, hcAbsRootProduct_comp_perm]
    linarith
  have hfd0 : (D.formalDegree 0 : ℝ) = 2 := by
    rw [D.formalDegree_coe 0]
    simp only [D, ite_true, NNReal.coe_one, one_mul, habs0, hden, div_one]
  have hfd1 : (D.formalDegree 1 : ℝ) = 3 := by
    rw [D.formalDegree_coe 1]
    have h10 : (1 : Fin 2) ≠ 0 := by decide
    simp only [D, h10, ite_false, NNReal.coe_one, one_mul, habs1, hden, div_one]
  have hcont : D.continuousMeasure (D.discreteSupport : Set (Fin 2)) = 0 := by
    simp only [UnitaryPlancherelMeasure.continuousMeasure, D, withDensity_zero_left,
      FunLike.coe_zero, Pi.zero_apply]
  have hmass : D.plancherelMeasure.real (D.discreteSupport : Set (Fin 2)) = 5 := by
    rw [Measure.real, UnitaryPlancherelMeasure.plancherelMeasure, add_apply, hcont, add_zero]
    change D.discreteMeasure.real (D.discreteSupport : Set (Fin 2)) = 5
    unfold UnitaryPlancherelMeasure.discreteMeasure
    rw [discretePacketMeasure_real_apply D.discreteSupport (fun _ ↦ 1) D.formalDegree
      D.discreteSupport.measurableSet]
    simp only [D, Finset.coe_univ, Set.indicator_univ, Nat.cast_one, one_mul, Fin.sum_univ_two]
    change (D.formalDegree 0 : ℝ) + (D.formalDegree 1 : ℝ) = 5
    linarith
  refine ⟨D, rfl, rfl, hreg, by norm_num [D, UnitaryPlancherelMeasure.lPacketSize],
    hcont, hnot, hmass, ?_⟩
  rw [hmass, hfd0]
  norm_num [D, UnitaryPlancherelMeasure.lPacketSize]

end GroundWitnessesAndSharpness

end PaperLib.NumberTheory.Automorphic.SauvageotPlancherel
