/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import TauCeti.Geometry.RealAlgebraic.Semialgebraic.Basic

import Mathlib.Analysis.Calculus.Deriv.Mul
import TauCeti.Geometry.RealAlgebraic.Semialgebraic.Components

/-!
# Cartesian Grid Bounds and Local Additive Coordinate Representations

This module develops under standard Lean axioms the basic equivalences, regularity hierarchy,
inverse-chart derivative properties, coordinate-permutation invariance, mutual exclusivity,
unconditional base cases, and hypothesis-sharpness counterexamples for the higher-dimensional
Elekes–Szabó dichotomy in $\mathbb{R}^s$ (`Fin s → ℝ`):

1. **Canonical predicates, regularity hierarchy, and equivalences**
   (`PaperLib.Geometry.RealAlgebraic.HasFiniteToOneCoordProj`,
   `PaperLib.Geometry.RealAlgebraic.HasCartesianGridBound`,
   `PaperLib.Geometry.RealAlgebraic.HasAdditiveCoordRep`,
   `PaperLib.Geometry.RealAlgebraic.HasContDiffAdditiveCoordRep`,
   `PaperLib.Geometry.RealAlgebraic.HasSmoothAdditiveCoordRep`,
   `PaperLib.Geometry.RealAlgebraic.HasAnalyticAdditiveCoordRep`):
   finite-to-one $(s - 1)$-coordinate projections, parameterized Cartesian grid intersection bounds
   $|F| \le c n^\alpha$ (including equivalence with the exact-cardinality $|S_i| = n$ formulation
   via finite-set padding in $\mathbb{R}$, monotonicity in $c$ and $\alpha$, subset/union stability,
   and permutation invariance), local additive coordinate representations
   $\sum_{i=1}^s \pi_i(x_i) = 0 \iff x \in Q$ across bare open-neighborhood bijections, $C^r$
   regularity (`r : WithTop ℕ∞`), $C^\infty$ smooth charts (`r = ((⊤ : ℕ∞) : WithTop ℕ∞)`), and
   real-analytic (`AnalyticOnNhd ℝ`) charts, together with general 1D inverse-chart derivative
   nonvanishing (`deriv_mul_deriv_eq_one_of_leftInvOn_nhds`, `deriv_ne_zero_of_leftInvOn_nhds`).
2. **Mutual exclusivity in dimension $s \ge 2$**
   (`PaperLib.Geometry.RealAlgebraic.not_and_hasCartesianGridBound_hasAdditiveCoordRep`):
   for every exponent $\alpha < s - 1$, any local additive coordinate representation (even without
   continuity or differentiability) produces $m^{s - 1}$ points of $Q$ inside a Cartesian grid
   $\prod_{i=1}^s S_i$ of side cardinality $|S_i| \le s m$, refuting any grid bound
   $|F| \le c n^\alpha$ as $m \to \infty$.
3. **Unconditional base cases** (`PaperLib.Geometry.RealAlgebraic.sumZeroHyperplane`,
   `PaperLib.Geometry.RealAlgebraic.xor_sumZeroHyperplane`,
   `PaperLib.Geometry.RealAlgebraic.xor_of_finite`):
   for $s \ge 2$, the sum-zero hyperplane $H_s = \{x \in \mathbb{R}^s \mid \sum_i x_i = 0\}$
   satisfies the exclusive dichotomy for all $\alpha < s - 1$ via its global real-analytic additive
   coordinate representation, whereas every finite subset $Q \subseteq \mathbb{R}^s$ satisfies the
   exclusive dichotomy for all $\alpha \ge 0$ via its Cartesian grid bound.
4. **Hypothesis-sharpness counterexamples**
   (`PaperLib.Geometry.RealAlgebraic.univ_elekes_szabo_sharpness`,
   `PaperLib.Geometry.RealAlgebraic.intSumZeroLattice`,
   `PaperLib.Geometry.RealAlgebraic.intSumZeroLattice_elekes_szabo_sharpness`):
   for $s \ge 2$, the full space $\mathbb{R}^s$ is semialgebraic, fails
   `HasFiniteToOneCoordProj`, and fails both branches of the dichotomy for every $\alpha < s$;
   symmetrically, the integer sum-zero lattice
   $\Lambda_s = \{x \in \mathbb{Z}^s \mid \sum_i x_i = 0\} \subseteq \mathbb{R}^s$ satisfies
   `HasFiniteToOneCoordProj`, fails `IsSemialgebraic`, and fails both branches of the dichotomy for
   every $\alpha < s - 1$.

## Main definitions

- `PaperLib.Geometry.RealAlgebraic.HasFiniteToOneCoordProj`
- `PaperLib.Geometry.RealAlgebraic.HasCartesianGridBound`
- `PaperLib.Geometry.RealAlgebraic.HasAdditiveCoordRep`
- `PaperLib.Geometry.RealAlgebraic.HasContDiffAdditiveCoordRep`
- `PaperLib.Geometry.RealAlgebraic.HasSmoothAdditiveCoordRep`
- `PaperLib.Geometry.RealAlgebraic.HasAnalyticAdditiveCoordRep`
- `PaperLib.Geometry.RealAlgebraic.sumZeroHyperplane`
- `PaperLib.Geometry.RealAlgebraic.intSumZeroLattice`

## Main results

- `PaperLib.Geometry.RealAlgebraic.HasFiniteToOneCoordProj.mono`,
  `PaperLib.Geometry.RealAlgebraic.hasCartesianGridBound_iff_card_eq`,
  `PaperLib.Geometry.RealAlgebraic.HasCartesianGridBound.mono`,
  `PaperLib.Geometry.RealAlgebraic.HasCartesianGridBound.mono_exp`,
  `PaperLib.Geometry.RealAlgebraic.HasCartesianGridBound.subset`,
  `PaperLib.Geometry.RealAlgebraic.HasCartesianGridBound.union`,
  `PaperLib.Geometry.RealAlgebraic.exists_hasCartesianGridBound_iUnion`,
  `PaperLib.Geometry.RealAlgebraic.one_le_of_hasCartesianGridBound_of_nonempty`
- `PaperLib.Geometry.RealAlgebraic.HasAdditiveCoordRep.nonempty`,
  `PaperLib.Geometry.RealAlgebraic.HasContDiffAdditiveCoordRep.hasAdditiveCoordRep`,
  `PaperLib.Geometry.RealAlgebraic.HasContDiffAdditiveCoordRep.of_le`,
  `PaperLib.Geometry.RealAlgebraic.HasSmoothAdditiveCoordRep.hasContDiffAdditiveCoordRep`,
  `PaperLib.Geometry.RealAlgebraic.HasSmoothAdditiveCoordRep.hasAdditiveCoordRep`,
  `PaperLib.Geometry.RealAlgebraic.HasAnalyticAdditiveCoordRep.hasContDiffAdditiveCoordRep`,
  `PaperLib.Geometry.RealAlgebraic.HasAnalyticAdditiveCoordRep.hasSmoothAdditiveCoordRep`,
  `PaperLib.Geometry.RealAlgebraic.HasAnalyticAdditiveCoordRep.hasAdditiveCoordRep`
- `PaperLib.Geometry.RealAlgebraic.deriv_mul_deriv_eq_one_of_leftInvOn_nhds`,
  `PaperLib.Geometry.RealAlgebraic.deriv_ne_zero_of_leftInvOn_nhds`,
  `PaperLib.Geometry.RealAlgebraic.exists_charts_deriv_ne_zero_of_hasContDiffAdditiveCoordRep`
- `PaperLib.Geometry.RealAlgebraic.hasFiniteToOneCoordProj_preimage_comp_equiv`,
  `PaperLib.Geometry.RealAlgebraic.hasCartesianGridBound_preimage_comp_equiv`,
  `PaperLib.Geometry.RealAlgebraic.hasAdditiveCoordRep_preimage_comp_equiv`,
  `PaperLib.Geometry.RealAlgebraic.hasContDiffAdditiveCoordRep_preimage_comp_equiv`,
  `PaperLib.Geometry.RealAlgebraic.hasSmoothAdditiveCoordRep_preimage_comp_equiv`,
  `PaperLib.Geometry.RealAlgebraic.hasAnalyticAdditiveCoordRep_preimage_comp_equiv`
- `PaperLib.Geometry.RealAlgebraic.not_and_hasCartesianGridBound_hasAdditiveCoordRep`,
  `PaperLib.Geometry.RealAlgebraic.not_and_hasCartesianGridBound_hasContDiffAdditiveCoordRep`,
  `PaperLib.Geometry.RealAlgebraic.not_and_hasCartesianGridBound_hasSmoothAdditiveCoordRep`,
  `PaperLib.Geometry.RealAlgebraic.not_and_hasCartesianGridBound_hasAnalyticAdditiveCoordRep`
- `PaperLib.Geometry.RealAlgebraic.xor_sumZeroHyperplane`,
  `PaperLib.Geometry.RealAlgebraic.xor_of_finite`,
  `PaperLib.Geometry.RealAlgebraic.univ_elekes_szabo_sharpness`,
  `PaperLib.Geometry.RealAlgebraic.intSumZeroLattice_elekes_szabo_sharpness`

## References

* J. Bochnak, M. Coste, and M.-F. Roy, *Real Algebraic Geometry*, Ergebnisse der Mathematik und
  ihrer Grenzgebiete (3), Vol. 36, Springer, 1998, ISBN 978-3-540-64663-1,
  doi:10.1007/978-3-662-03718-8.
* G. Elekes and E. Szabó, *How to find groups? (And how to use them in Erdős geometry?)*,
  Combinatorica **32**(5) (2012), 537–571, doi:10.1007/s00493-012-2505-6.
* O. E. Raz, M. Sharir, and F. de Zeeuw, *Polynomials vanishing on Cartesian products: The
  Elekes–Szabó theorem revisited*, Duke Math. J. **165**(18) (2016), 3517–3566,
  doi:10.1215/00127094-3674103.
* O. E. Raz, M. Sharir, and F. de Zeeuw, *The Elekes–Szabó Theorem in Four Dimensions*,
  Israel J. Math. **227**(2) (2018), 663–690, doi:10.1007/s11856-018-1728-7.
-/

public section

open MvPolynomial Set Topology
open TauCeti (IsSemialgebraic isSemialgebraic_eval_eq_zero isSemialgebraic_univ)

namespace PaperLib.Geometry.RealAlgebraic

/-! ### 1. Canonical Predicates, Regularity Hierarchy, and Basic Equivalences -/

section DefinitionsAndEquivalences

/-- Predicate asserting that every $(s - 1)$-coordinate projection of $Q \subseteq \mathbb{R}^s$ is
finite-to-one: fixing all coordinates except $k \in \mathrm{Fin}\,s$ leaves a finite fiber in
$Q$. -/
@[expose]
def HasFiniteToOneCoordProj (s : ℕ) (Q : Set (Fin s → ℝ)) : Prop :=
  ∀ (k : Fin s) (y : Fin s → ℝ), {x ∈ Q | ∀ i : Fin s, i ≠ k → x i = y i}.Finite

/-- Subset monotonicity of `PaperLib.Geometry.RealAlgebraic.HasFiniteToOneCoordProj`. -/
theorem HasFiniteToOneCoordProj.mono {s : ℕ} {Q₁ Q₂ : Set (Fin s → ℝ)}
    (h : Q₁ ⊆ Q₂) (hQ₂ : HasFiniteToOneCoordProj s Q₂) :
    HasFiniteToOneCoordProj s Q₁ :=
  fun k y ↦ (hQ₂ k y).subset fun _ hx ↦ ⟨h hx.1, hx.2⟩

/-- Combinatorial Cartesian grid intersection bound with exponent $\alpha$ and constant $c$: for
every $n \in \mathbb{N}$ and every family of finite subsets $S_i \subseteq \mathbb{R}$ with
$|S_i| \le n$, every finite subset $F \subseteq Q \cap \prod_{i=1}^s S_i$ has cardinality at most
$c n^\alpha$. -/
@[expose]
def HasCartesianGridBound (s : ℕ) (Q : Set (Fin s → ℝ)) (α c : ℝ) : Prop :=
  ∀ (n : ℕ) (S : Fin s → Finset ℝ) (F : Finset (Fin s → ℝ)),
    (∀ i : Fin s, (S i).card ≤ n) →
    F ⊆ Fintype.piFinset S →
    (↑F : Set (Fin s → ℝ)) ⊆ Q →
    (F.card : ℝ) ≤ c * (n : ℝ) ^ α

/-- Equivalence of `PaperLib.Geometry.RealAlgebraic.HasCartesianGridBound` with the
exact-cardinality formulation $|S_i| = n$ for all $i \in \mathrm{Fin}\,s$, obtained by padding each
finite set $S_i \subseteq \mathbb{R}$ of cardinality $\le n$ to a finite superset of cardinality
$n$ in the infinite type $\mathbb{R}$. -/
theorem hasCartesianGridBound_iff_card_eq {s : ℕ} {Q : Set (Fin s → ℝ)} {α c : ℝ} :
    HasCartesianGridBound s Q α c ↔
      ∀ (n : ℕ) (S : Fin s → Finset ℝ) (F : Finset (Fin s → ℝ)),
        (∀ i : Fin s, (S i).card = n) →
        F ⊆ Fintype.piFinset S →
        (↑F : Set (Fin s → ℝ)) ⊆ Q →
        (F.card : ℝ) ≤ c * (n : ℝ) ^ α := by
  refine ⟨fun h n S F hS hF hFQ ↦ h n S F (fun i ↦ (hS i).le) hF hFQ, fun h n S F hS hF hFQ ↦ ?_⟩
  have hpad : ∀ i : Fin s, ∃ T : Finset ℝ, S i ⊆ T ∧ T.card = n :=
    fun i ↦ Infinite.exists_superset_card_eq (S i) n (hS i)
  choose T hST hTcard using hpad
  have hFT : F ⊆ Fintype.piFinset T := fun x hx ↦
    Fintype.mem_piFinset.mpr fun i ↦ hST i (Fintype.mem_piFinset.mp (hF hx) i)
  exact h n T F hTcard hFT hFQ

/-- Monotonicity of `PaperLib.Geometry.RealAlgebraic.HasCartesianGridBound` in the constant $c$.
-/
theorem HasCartesianGridBound.mono {s : ℕ} {Q : Set (Fin s → ℝ)} {α c₁ c₂ : ℝ}
    (hc : c₁ ≤ c₂) (h : HasCartesianGridBound s Q α c₁) :
    HasCartesianGridBound s Q α c₂ :=
  fun n S F hS hF hFQ ↦ (h n S F hS hF hFQ).trans (by gcongr)

/-- Monotonicity of `PaperLib.Geometry.RealAlgebraic.HasCartesianGridBound` in the exponent $\alpha$
when $s \ge 1$ and $0 \le c$. -/
theorem HasCartesianGridBound.mono_exp {s : ℕ} (hs : 1 ≤ s) {Q : Set (Fin s → ℝ)}
    {α₁ α₂ c : ℝ} (hc : 0 ≤ c) (hα : α₁ ≤ α₂) (h : HasCartesianGridBound s Q α₁ c) :
    HasCartesianGridBound s Q α₂ c := by
  intro n S F hS hF hFQ
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hF_empty : F = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro x hx
      have h0 : (S ⟨0, hs⟩).card = 0 := Nat.eq_zero_of_le_zero (hS ⟨0, hs⟩)
      exact Finset.notMem_empty _
        (Finset.card_eq_zero.mp h0 ▸ Fintype.mem_piFinset.mp (hF hx) ⟨0, hs⟩)
    rw [hF_empty, Finset.card_empty, Nat.cast_zero]
    positivity
  · have h1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hrpow : (n : ℝ) ^ α₁ ≤ (n : ℝ) ^ α₂ := Real.rpow_le_rpow_of_exponent_le h1 hα
    exact (h n S F hS hF hFQ).trans (mul_le_mul_of_nonneg_left hrpow hc)

/-- Subset monotonicity of `PaperLib.Geometry.RealAlgebraic.HasCartesianGridBound`. -/
theorem HasCartesianGridBound.subset {s : ℕ} {Q₁ Q₂ : Set (Fin s → ℝ)} {α c : ℝ}
    (h : Q₁ ⊆ Q₂) (hQ₂ : HasCartesianGridBound s Q₂ α c) :
    HasCartesianGridBound s Q₁ α c :=
  fun n S F hS hF hFQ ↦ hQ₂ n S F hS hF (hFQ.trans h)

/-- Binary union closure of `PaperLib.Geometry.RealAlgebraic.HasCartesianGridBound`. -/
theorem HasCartesianGridBound.union {s : ℕ} {Q₁ Q₂ : Set (Fin s → ℝ)} {α c₁ c₂ : ℝ}
    (h₁ : HasCartesianGridBound s Q₁ α c₁) (h₂ : HasCartesianGridBound s Q₂ α c₂) :
    HasCartesianGridBound s (Q₁ ∪ Q₂) α (c₁ + c₂) := by
  classical
  intro n S F hS hF hFQ
  let F₁ : Finset (Fin s → ℝ) := F.filter (· ∈ Q₁)
  let F₂ : Finset (Fin s → ℝ) := F.filter (· ∈ Q₂)
  have hsub : F ⊆ F₁ ∪ F₂ := by
    intro x hx
    rcases hFQ hx with hx₁ | hx₂
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hx, hx₁⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hx, hx₂⟩)
  have hcard : (F.card : ℝ) ≤ (F₁.card : ℝ) + (F₂.card : ℝ) := by
    exact_mod_cast (Finset.card_le_card hsub).trans (Finset.card_union_le F₁ F₂)
  have hle₁ := h₁ n S F₁ hS ((Finset.filter_subset _ _).trans hF)
    fun x hx ↦ (Finset.mem_filter.mp (Finset.mem_coe.mp hx)).2
  have hle₂ := h₂ n S F₂ hS ((Finset.filter_subset _ _).trans hF)
    fun x hx ↦ (Finset.mem_filter.mp (Finset.mem_coe.mp hx)).2
  linarith

/-- Finite indexed union closure of `∃ c > 0, HasCartesianGridBound s (Q i) α c`. -/
theorem exists_hasCartesianGridBound_iUnion {s k : ℕ} {Q : Fin k → Set (Fin s → ℝ)} {α : ℝ}
    (h : ∀ i : Fin k, ∃ c : ℝ, 0 < c ∧ HasCartesianGridBound s (Q i) α c) :
    ∃ c : ℝ, 0 < c ∧ HasCartesianGridBound s (⋃ i : Fin k, Q i) α c := by
  induction k with
  | zero =>
    refine ⟨1, zero_lt_one, fun n S F hS hF hFQ ↦ ?_⟩
    have hFempty : F = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro x hx
      have hmem := hFQ hx
      simp at hmem
    subst hFempty
    simp only [Finset.card_empty, Nat.cast_zero]
    positivity
  | succ k ih =>
    obtain ⟨c₀, hc₀, hQ₀⟩ := ih fun i ↦ h i.castSucc
    obtain ⟨cl, hcl, hQl⟩ := h (Fin.last k)
    refine ⟨c₀ + cl, add_pos hc₀ hcl, ?_⟩
    have heq : (⋃ i : Fin (k + 1), Q i) = (⋃ i : Fin k, Q i.castSucc) ∪ Q (Fin.last k) := by
      ext x
      simp only [mem_iUnion, mem_union]
      refine ⟨fun ⟨i, hi⟩ ↦ Fin.lastCases Or.inr (fun j hj ↦ Or.inl ⟨j, hj⟩) i hi, ?_⟩
      rintro (⟨i, hi⟩ | hl)
      · exact ⟨i.castSucc, hi⟩
      · exact ⟨Fin.last k, hl⟩
    rw [heq]
    exact hQ₀.union hQl

/-- Any nonempty set $Q \subseteq \mathbb{R}^s$ satisfying `HasCartesianGridBound s Q α c` must
have $1 \le c$. -/
theorem one_le_of_hasCartesianGridBound_of_nonempty {s : ℕ} {Q : Set (Fin s → ℝ)}
    (hQ : Q.Nonempty) {α c : ℝ} (hc : HasCartesianGridBound s Q α c) :
    1 ≤ c := by
  classical
  obtain ⟨x, hx⟩ := hQ
  have hle := hc 1 (fun i ↦ {x i}) {x} (fun _ ↦ by simp)
    (fun y hy ↦ by
      rw [Finset.mem_singleton.mp hy, Fintype.mem_piFinset]
      intro i
      simp)
    (fun y hy ↦ by
      rw [Finset.mem_coe, Finset.mem_singleton] at hy
      rwa [hy])
  simpa using hle

/-- Local additive coordinate representation for $Q \subseteq \mathbb{R}^s$ (without regularity
assumptions): there exist open sets $U_i \subseteq \mathbb{R}$, an open neighborhood
$V \subseteq \mathbb{R}$ of $0$, and bijections $\pi_i : U_i \to V$ with two-sided inverses
$\psi_i : V \to U_i$ such that $\sum_{i=1}^s \pi_i(x_i) = 0 \iff x \in Q$ on
$\prod_{i=1}^s U_i$. -/
@[expose]
def HasAdditiveCoordRep (s : ℕ) (Q : Set (Fin s → ℝ)) : Prop :=
  ∃ (U : Fin s → Set ℝ) (V : Set ℝ),
    (∀ i : Fin s, IsOpen (U i)) ∧ IsOpen V ∧ (0 : ℝ) ∈ V ∧
    ∃ (π ψ : Fin s → ℝ → ℝ),
      (∀ i : Fin s, Set.BijOn (π i) (U i) V) ∧
      (∀ i : Fin s, Set.InvOn (ψ i) (π i) (U i) V) ∧
      ∀ x : Fin s → ℝ, (∀ i : Fin s, x i ∈ U i) →
        (∑ i : Fin s, π i (x i) = 0 ↔ x ∈ Q)

/-- Local $C^r$ additive coordinate representation for $Q \subseteq \mathbb{R}^s$ with regularity
$r : \mathrm{WithTop}\,\mathbb{N}^\infty$: there exist open sets $U_i \subseteq \mathbb{R}$, an
open neighborhood $V \subseteq \mathbb{R}$ of $0$, and $C^r$ bijections $\pi_i : U_i \to V$ with
$C^r$ two-sided inverses $\psi_i : V \to U_i$ such that $\sum_{i=1}^s \pi_i(x_i) = 0 \iff x \in Q$
on $\prod_{i=1}^s U_i$. -/
@[expose]
def HasContDiffAdditiveCoordRep (s : ℕ) (r : WithTop ℕ∞) (Q : Set (Fin s → ℝ)) : Prop :=
  ∃ (U : Fin s → Set ℝ) (V : Set ℝ),
    (∀ i : Fin s, IsOpen (U i)) ∧ IsOpen V ∧ (0 : ℝ) ∈ V ∧
    ∃ (π ψ : Fin s → ℝ → ℝ),
      (∀ i : Fin s, ContDiffOn ℝ r (π i) (U i)) ∧
      (∀ i : Fin s, ContDiffOn ℝ r (ψ i) V) ∧
      (∀ i : Fin s, Set.BijOn (π i) (U i) V) ∧
      (∀ i : Fin s, Set.InvOn (ψ i) (π i) (U i) V) ∧
      ∀ x : Fin s → ℝ, (∀ i : Fin s, x i ∈ U i) →
        (∑ i : Fin s, π i (x i) = 0 ↔ x ∈ Q)

/-- Local smooth ($C^\infty$, `ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)`) additive coordinate
representation for $Q \subseteq \mathbb{R}^s$. -/
@[expose]
def HasSmoothAdditiveCoordRep (s : ℕ) (Q : Set (Fin s → ℝ)) : Prop :=
  HasContDiffAdditiveCoordRep s ((⊤ : ℕ∞) : WithTop ℕ∞) Q

/-- Local real-analytic additive coordinate representation for $Q \subseteq \mathbb{R}^s$: there
exist open sets $U_i \subseteq \mathbb{R}$, an open neighborhood $V \subseteq \mathbb{R}$ of $0$,
and real-analytic bijections $\pi_i : U_i \to V$ with real-analytic two-sided inverses
$\psi_i : V \to U_i$ such that $\sum_{i=1}^s \pi_i(x_i) = 0 \iff x \in Q$ on $\prod_{i=1}^s U_i$. -/
@[expose]
def HasAnalyticAdditiveCoordRep (s : ℕ) (Q : Set (Fin s → ℝ)) : Prop :=
  ∃ (U : Fin s → Set ℝ) (V : Set ℝ),
    (∀ i : Fin s, IsOpen (U i)) ∧ IsOpen V ∧ (0 : ℝ) ∈ V ∧
    ∃ (π ψ : Fin s → ℝ → ℝ),
      (∀ i : Fin s, AnalyticOnNhd ℝ (π i) (U i)) ∧
      (∀ i : Fin s, AnalyticOnNhd ℝ (ψ i) V) ∧
      (∀ i : Fin s, Set.BijOn (π i) (U i) V) ∧
      (∀ i : Fin s, Set.InvOn (ψ i) (π i) (U i) V) ∧
      ∀ x : Fin s → ℝ, (∀ i : Fin s, x i ∈ U i) →
        (∑ i : Fin s, π i (x i) = 0 ↔ x ∈ Q)

private lemma mapsTo_of_bijOn_invOn {U V : Set ℝ} {π ψ : ℝ → ℝ}
    (hbij : Set.BijOn π U V) (hinv : Set.InvOn ψ π U V) :
    Set.MapsTo ψ V U := by
  intro v hv
  obtain ⟨u, hu, rfl⟩ := hbij.surjOn hv
  rwa [hinv.1 hu]

/-- Any set $Q \subseteq \mathbb{R}^s$ admitting a local additive coordinate representation is
nonempty (witnessed by $x_i = \psi_i(0)$). -/
theorem HasAdditiveCoordRep.nonempty {s : ℕ} {Q : Set (Fin s → ℝ)}
    (h : HasAdditiveCoordRep s Q) : Q.Nonempty := by
  rcases h with ⟨U, V, -, -, h0, π, ψ, hbij, hinv, hiff⟩
  refine ⟨fun i ↦ ψ i 0, (hiff _ fun i ↦ mapsTo_of_bijOn_invOn (hbij i) (hinv i) h0).mp ?_⟩
  simp only [(hinv _).2 h0, Finset.sum_const_zero]

/-- Forgetting $C^r$ regularity from `HasContDiffAdditiveCoordRep` yields `HasAdditiveCoordRep`. -/
theorem HasContDiffAdditiveCoordRep.hasAdditiveCoordRep {s : ℕ} {r : WithTop ℕ∞}
    {Q : Set (Fin s → ℝ)} (h : HasContDiffAdditiveCoordRep s r Q) :
    HasAdditiveCoordRep s Q := by
  rcases h with ⟨U, V, hU, hV, h0, π, ψ, -, -, hbij, hinv, hiff⟩
  exact ⟨U, V, hU, hV, h0, π, ψ, hbij, hinv, hiff⟩

/-- Downward monotonicity of `HasContDiffAdditiveCoordRep` in the regularity order
`r : WithTop ℕ∞`. -/
theorem HasContDiffAdditiveCoordRep.of_le {s : ℕ} {r₁ r₂ : WithTop ℕ∞}
    {Q : Set (Fin s → ℝ)} (hr : r₁ ≤ r₂) (h : HasContDiffAdditiveCoordRep s r₂ Q) :
    HasContDiffAdditiveCoordRep s r₁ Q := by
  rcases h with ⟨U, V, hU, hV, h0, π, ψ, hπ, hψ, hbij, hinv, hiff⟩
  exact ⟨U, V, hU, hV, h0, π, ψ,
    fun i ↦ (hπ i).of_le hr, fun i ↦ (hψ i).of_le hr, hbij, hinv, hiff⟩

/-- Every $C^\infty$ smooth additive coordinate representation is $C^r$ for every `r : ℕ∞`
(finite order `n : ℕ` or `∞`). -/
theorem HasSmoothAdditiveCoordRep.hasContDiffAdditiveCoordRep {s : ℕ} (r : ℕ∞)
    {Q : Set (Fin s → ℝ)} (h : HasSmoothAdditiveCoordRep s Q) :
    HasContDiffAdditiveCoordRep s r Q :=
  HasContDiffAdditiveCoordRep.of_le (WithTop.coe_le_coe.mpr le_top) h

/-- Every smooth additive coordinate representation yields a bare local additive coordinate
representation. -/
theorem HasSmoothAdditiveCoordRep.hasAdditiveCoordRep {s : ℕ} {Q : Set (Fin s → ℝ)}
    (h : HasSmoothAdditiveCoordRep s Q) :
    HasAdditiveCoordRep s Q :=
  HasContDiffAdditiveCoordRep.hasAdditiveCoordRep h

/-- Every local real-analytic additive coordinate representation of $Q \subseteq \mathbb{R}^s$
induces a local $C^r$ additive coordinate representation for every regularity $r$. -/
theorem HasAnalyticAdditiveCoordRep.hasContDiffAdditiveCoordRep {s : ℕ} (r : WithTop ℕ∞)
    {Q : Set (Fin s → ℝ)} (h : HasAnalyticAdditiveCoordRep s Q) :
    HasContDiffAdditiveCoordRep s r Q := by
  rcases h with ⟨U, V, hU, hV, h0, π, ψ, hπ, hψ, hbij, hinv, hiff⟩
  exact ⟨U, V, hU, hV, h0, π, ψ,
    fun i ↦ (hπ i).contDiffOn (hU i).uniqueDiffOn,
    fun i ↦ (hψ i).contDiffOn hV.uniqueDiffOn,
    hbij, hinv, hiff⟩

/-- Every local real-analytic additive coordinate representation of $Q \subseteq \mathbb{R}^s$
induces a smooth ($C^\infty$) additive coordinate representation. -/
theorem HasAnalyticAdditiveCoordRep.hasSmoothAdditiveCoordRep {s : ℕ} {Q : Set (Fin s → ℝ)}
    (h : HasAnalyticAdditiveCoordRep s Q) :
    HasSmoothAdditiveCoordRep s Q :=
  h.hasContDiffAdditiveCoordRep ((⊤ : ℕ∞) : WithTop ℕ∞)

/-- Every local real-analytic additive coordinate representation of $Q \subseteq \mathbb{R}^s$
forgets regularity to a bare local additive coordinate representation. -/
theorem HasAnalyticAdditiveCoordRep.hasAdditiveCoordRep {s : ℕ} {Q : Set (Fin s → ℝ)}
    (h : HasAnalyticAdditiveCoordRep s Q) :
    HasAdditiveCoordRep s Q :=
  h.hasSmoothAdditiveCoordRep.hasAdditiveCoordRep

/-- General 1D inverse-chart derivative identity: if $\pi \circ \psi = \mathrm{id}$ on a
neighborhood $V \in \mathcal{N}(v)$ with $\psi$ differentiable at $v$ and $\pi$ differentiable at
$\psi(v)$, then $\pi'(\psi(v)) \psi'(v) = 1$. -/
theorem deriv_mul_deriv_eq_one_of_leftInvOn_nhds {V : Set ℝ} {v : ℝ} (hv : V ∈ 𝓝 v)
    {π ψ : ℝ → ℝ} (hinv : Set.LeftInvOn π ψ V)
    (hψ : DifferentiableAt ℝ ψ v) (hπ : DifferentiableAt ℝ π (ψ v)) :
    deriv π (ψ v) * deriv ψ v = 1 := by
  have hcomp : HasDerivAt (π ∘ ψ) (deriv π (ψ v) * deriv ψ v) v :=
    hπ.hasDerivAt.comp v hψ.hasDerivAt
  have hev : (π ∘ ψ) =ᶠ[nhds v] id := by
    filter_upwards [hv] with t ht
    exact hinv ht
  have hid : HasDerivAt (π ∘ ψ) 1 v := (hasDerivAt_id v).congr_of_eventuallyEq hev
  exact hcomp.unique hid

/-- General 1D inverse-chart derivative nonvanishing: if $\pi \circ \psi = \mathrm{id}$ on a
neighborhood $V \in \mathcal{N}(v)$ with $\psi$ differentiable at $v$ and $\pi$ differentiable at
$\psi(v)$, then $\psi'(v) \ne 0$. -/
theorem deriv_ne_zero_of_leftInvOn_nhds {V : Set ℝ} {v : ℝ} (hv : V ∈ 𝓝 v)
    {π ψ : ℝ → ℝ} (hinv : Set.LeftInvOn π ψ V)
    (hψ : DifferentiableAt ℝ ψ v) (hπ : DifferentiableAt ℝ π (ψ v)) :
    deriv ψ v ≠ 0 := by
  intro hzero
  have heq := deriv_mul_deriv_eq_one_of_leftInvOn_nhds hv hinv hψ hπ
  rw [hzero, mul_zero] at heq
  exact zero_ne_one heq

/-- Any local $C^r$ additive coordinate representation with $r \ne 0$ admits coordinate charts
whose inverse-chart derivatives are nonzero at every $v \in V$. -/
theorem exists_charts_deriv_ne_zero_of_hasContDiffAdditiveCoordRep {s : ℕ}
    {r : WithTop ℕ∞} (hr : r ≠ 0) {Q : Set (Fin s → ℝ)}
    (h : HasContDiffAdditiveCoordRep s r Q) :
    ∃ (U : Fin s → Set ℝ) (V : Set ℝ),
      (∀ i : Fin s, IsOpen (U i)) ∧ IsOpen V ∧ (0 : ℝ) ∈ V ∧
      ∃ (π ψ : Fin s → ℝ → ℝ),
        (∀ i : Fin s, ContDiffOn ℝ r (π i) (U i)) ∧
        (∀ i : Fin s, ContDiffOn ℝ r (ψ i) V) ∧
        (∀ i : Fin s, Set.BijOn (π i) (U i) V) ∧
        (∀ i : Fin s, Set.InvOn (ψ i) (π i) (U i) V) ∧
        (∀ i : Fin s, ∀ v ∈ V, deriv (π i) (ψ i v) * deriv (ψ i) v = 1 ∧ deriv (ψ i) v ≠ 0) ∧
        ∀ x : Fin s → ℝ, (∀ i : Fin s, x i ∈ U i) →
          (∑ i : Fin s, π i (x i) = 0 ↔ x ∈ Q) := by
  rcases h with ⟨U, V, hU, hV, h0, π, ψ, hπ, hψ, hbij, hinv, hiff⟩
  refine ⟨U, V, hU, hV, h0, π, ψ, hπ, hψ, hbij, hinv, fun i v hv ↦ ?_, hiff⟩
  have hmaps := mapsTo_of_bijOn_invOn (hbij i) (hinv i)
  have hdψ : DifferentiableAt ℝ (ψ i) v :=
    ((hψ i).differentiableOn hr).differentiableAt (hV.mem_nhds hv)
  have hdπ : DifferentiableAt ℝ (π i) (ψ i v) :=
    ((hπ i).differentiableOn hr).differentiableAt ((hU i).mem_nhds (hmaps hv))
  exact ⟨deriv_mul_deriv_eq_one_of_leftInvOn_nhds (hV.mem_nhds hv) (hinv i).2 hdψ hdπ,
    deriv_ne_zero_of_leftInvOn_nhds (hV.mem_nhds hv) (hinv i).2 hdψ hdπ⟩

private lemma hasFiniteToOneCoordProj_preimage_comp_equiv_mp {s : ℕ} (e : Equiv.Perm (Fin s))
    {Q : Set (Fin s → ℝ)} (h : HasFiniteToOneCoordProj s Q) :
    HasFiniteToOneCoordProj s ((fun x ↦ x ∘ e) ⁻¹' Q) := by
  intro k y
  refine ((h (e.symm k) (y ∘ e)).image (fun x ↦ x ∘ e.symm)).subset ?_
  rintro x ⟨hxQ, hxy⟩
  refine ⟨x ∘ e, ⟨hxQ, fun i hi ↦ ?_⟩, ?_⟩
  · have hne : e i ≠ k := fun h' ↦ hi (by rw [← h', e.symm_apply_apply])
    simpa [Function.comp_apply] using hxy (e i) hne
  · ext i
    simp

/-- Coordinate-permutation invariance of `HasFiniteToOneCoordProj`. -/
theorem hasFiniteToOneCoordProj_preimage_comp_equiv {s : ℕ} (e : Equiv.Perm (Fin s))
    {Q : Set (Fin s → ℝ)} :
    HasFiniteToOneCoordProj s ((fun x ↦ x ∘ e) ⁻¹' Q) ↔ HasFiniteToOneCoordProj s Q := by
  refine ⟨fun h ↦ ?_, hasFiniteToOneCoordProj_preimage_comp_equiv_mp e⟩
  have h' := hasFiniteToOneCoordProj_preimage_comp_equiv_mp e.symm h
  have heq : (fun x : Fin s → ℝ ↦ x ∘ e.symm) ⁻¹' ((fun x ↦ x ∘ e) ⁻¹' Q) = Q := by
    ext x
    simp [mem_preimage, Function.comp_assoc]
  rwa [heq] at h'

private lemma hasCartesianGridBound_preimage_comp_equiv_mp {s : ℕ} (e : Equiv.Perm (Fin s))
    {Q : Set (Fin s → ℝ)} {α c : ℝ} (h : HasCartesianGridBound s Q α c) :
    HasCartesianGridBound s ((fun x ↦ x ∘ e) ⁻¹' Q) α c := by
  classical
  let f : (Fin s → ℝ) ≃ (Fin s → ℝ) := Equiv.piCongrLeft' (fun _ ↦ ℝ) e.symm
  have hf_apply (x : Fin s → ℝ) : f x = x ∘ e := by
    ext i; simp [f]
  intro n S F hS hF hFQ
  let S' : Fin s → Finset ℝ := fun i ↦ S (e i)
  let F' : Finset (Fin s → ℝ) := F.map f.toEmbedding
  have hS' : ∀ i, (S' i).card ≤ n := fun i ↦ hS (e i)
  have hF' : F' ⊆ Fintype.piFinset S' := by
    intro x hx
    obtain ⟨y, hy, rfl⟩ := Finset.mem_map.mp hx
    rw [Fintype.mem_piFinset]
    intro i
    simpa [S', hf_apply] using Fintype.mem_piFinset.mp (hF hy) (e i)
  have hF'Q : (↑F' : Set (Fin s → ℝ)) ⊆ Q := by
    intro x hx
    obtain ⟨y, hy, rfl⟩ := Finset.mem_map.mp (Finset.mem_coe.mp hx)
    simpa [hf_apply] using hFQ hy
  simpa [F'] using h n S' F' hS' hF' hF'Q

/-- Coordinate-permutation invariance of `HasCartesianGridBound`. -/
theorem hasCartesianGridBound_preimage_comp_equiv {s : ℕ} (e : Equiv.Perm (Fin s))
    {Q : Set (Fin s → ℝ)} {α c : ℝ} :
    HasCartesianGridBound s ((fun x ↦ x ∘ e) ⁻¹' Q) α c ↔ HasCartesianGridBound s Q α c := by
  refine ⟨fun h ↦ ?_, hasCartesianGridBound_preimage_comp_equiv_mp e⟩
  have h' := hasCartesianGridBound_preimage_comp_equiv_mp e.symm h
  have heq : (fun x : Fin s → ℝ ↦ x ∘ e.symm) ⁻¹' ((fun x ↦ x ∘ e) ⁻¹' Q) = Q := by
    ext x
    simp [mem_preimage, Function.comp_assoc]
  rwa [heq] at h'

private lemma preimage_comp_equiv_mem_iff_sum {s : ℕ} (e : Equiv.Perm (Fin s))
    {Q : Set (Fin s → ℝ)} {U : Fin s → Set ℝ} {π : Fin s → ℝ → ℝ}
    (hiff : ∀ x : Fin s → ℝ, (∀ i, x i ∈ U i) → (∑ i, π i (x i) = 0 ↔ x ∈ Q))
    {x : Fin s → ℝ} (hx : ∀ i, x i ∈ U (e.symm i)) :
    ∑ i : Fin s, π (e.symm i) (x i) = 0 ↔ x ∈ (fun x ↦ x ∘ e) ⁻¹' Q := by
  have hsum : ∑ i : Fin s, π (e.symm i) (x i) = ∑ j : Fin s, π j ((x ∘ e) j) := by
    refine (Equiv.sum_comp e fun i ↦ π (e.symm i) (x i)).symm.trans ?_
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp
  have hx' : ∀ j : Fin s, (x ∘ e) j ∈ U j := fun j ↦ by
    simpa using hx (e j)
  rw [hsum]
  exact hiff (x ∘ e) hx'

private lemma hasAdditiveCoordRep_preimage_comp_equiv_mp {s : ℕ} (e : Equiv.Perm (Fin s))
    {Q : Set (Fin s → ℝ)} (h : HasAdditiveCoordRep s Q) :
    HasAdditiveCoordRep s ((fun x ↦ x ∘ e) ⁻¹' Q) := by
  rcases h with ⟨U, V, hU, hV, h0, π, ψ, hbij, hinv, hiff⟩
  exact ⟨fun i ↦ U (e.symm i), V, fun i ↦ hU (e.symm i), hV, h0,
    fun i ↦ π (e.symm i), fun i ↦ ψ (e.symm i),
    fun i ↦ hbij (e.symm i), fun i ↦ hinv (e.symm i),
    fun _ hx ↦ preimage_comp_equiv_mem_iff_sum e hiff hx⟩

/-- Coordinate-permutation invariance of `HasAdditiveCoordRep`. -/
theorem hasAdditiveCoordRep_preimage_comp_equiv {s : ℕ} (e : Equiv.Perm (Fin s))
    {Q : Set (Fin s → ℝ)} :
    HasAdditiveCoordRep s ((fun x ↦ x ∘ e) ⁻¹' Q) ↔
      HasAdditiveCoordRep s Q := by
  refine ⟨fun h ↦ ?_, hasAdditiveCoordRep_preimage_comp_equiv_mp e⟩
  have h' := hasAdditiveCoordRep_preimage_comp_equiv_mp e.symm h
  have heq : (fun x : Fin s → ℝ ↦ x ∘ e.symm) ⁻¹' ((fun x ↦ x ∘ e) ⁻¹' Q) = Q := by
    ext x
    simp [mem_preimage, Function.comp_assoc]
  rwa [heq] at h'

private lemma hasContDiffAdditiveCoordRep_preimage_comp_equiv_mp {s : ℕ} (e : Equiv.Perm (Fin s))
    {r : WithTop ℕ∞} {Q : Set (Fin s → ℝ)} (h : HasContDiffAdditiveCoordRep s r Q) :
    HasContDiffAdditiveCoordRep s r ((fun x ↦ x ∘ e) ⁻¹' Q) := by
  rcases h with ⟨U, V, hU, hV, h0, π, ψ, hπ, hψ, hbij, hinv, hiff⟩
  exact ⟨fun i ↦ U (e.symm i), V, fun i ↦ hU (e.symm i), hV, h0,
    fun i ↦ π (e.symm i), fun i ↦ ψ (e.symm i),
    fun i ↦ hπ (e.symm i), fun i ↦ hψ (e.symm i),
    fun i ↦ hbij (e.symm i), fun i ↦ hinv (e.symm i),
    fun _ hx ↦ preimage_comp_equiv_mem_iff_sum e hiff hx⟩

/-- Coordinate-permutation invariance of `HasContDiffAdditiveCoordRep`. -/
theorem hasContDiffAdditiveCoordRep_preimage_comp_equiv {s : ℕ} (e : Equiv.Perm (Fin s))
    {r : WithTop ℕ∞} {Q : Set (Fin s → ℝ)} :
    HasContDiffAdditiveCoordRep s r ((fun x ↦ x ∘ e) ⁻¹' Q) ↔
      HasContDiffAdditiveCoordRep s r Q := by
  refine ⟨fun h ↦ ?_, hasContDiffAdditiveCoordRep_preimage_comp_equiv_mp e⟩
  have h' := hasContDiffAdditiveCoordRep_preimage_comp_equiv_mp e.symm h
  have heq : (fun x : Fin s → ℝ ↦ x ∘ e.symm) ⁻¹' ((fun x ↦ x ∘ e) ⁻¹' Q) = Q := by
    ext x
    simp [mem_preimage, Function.comp_assoc]
  rwa [heq] at h'

/-- Coordinate-permutation invariance of `HasSmoothAdditiveCoordRep`. -/
theorem hasSmoothAdditiveCoordRep_preimage_comp_equiv {s : ℕ} (e : Equiv.Perm (Fin s))
    {Q : Set (Fin s → ℝ)} :
    HasSmoothAdditiveCoordRep s ((fun x ↦ x ∘ e) ⁻¹' Q) ↔
      HasSmoothAdditiveCoordRep s Q :=
  hasContDiffAdditiveCoordRep_preimage_comp_equiv e

private lemma hasAnalyticAdditiveCoordRep_preimage_comp_equiv_mp {s : ℕ} (e : Equiv.Perm (Fin s))
    {Q : Set (Fin s → ℝ)} (h : HasAnalyticAdditiveCoordRep s Q) :
    HasAnalyticAdditiveCoordRep s ((fun x ↦ x ∘ e) ⁻¹' Q) := by
  rcases h with ⟨U, V, hU, hV, h0, π, ψ, hπ, hψ, hbij, hinv, hiff⟩
  exact ⟨fun i ↦ U (e.symm i), V, fun i ↦ hU (e.symm i), hV, h0,
    fun i ↦ π (e.symm i), fun i ↦ ψ (e.symm i),
    fun i ↦ hπ (e.symm i), fun i ↦ hψ (e.symm i),
    fun i ↦ hbij (e.symm i), fun i ↦ hinv (e.symm i),
    fun _ hx ↦ preimage_comp_equiv_mem_iff_sum e hiff hx⟩

/-- Coordinate-permutation invariance of `HasAnalyticAdditiveCoordRep`. -/
theorem hasAnalyticAdditiveCoordRep_preimage_comp_equiv {s : ℕ} (e : Equiv.Perm (Fin s))
    {Q : Set (Fin s → ℝ)} :
    HasAnalyticAdditiveCoordRep s ((fun x ↦ x ∘ e) ⁻¹' Q) ↔
      HasAnalyticAdditiveCoordRep s Q := by
  refine ⟨fun h ↦ ?_, hasAnalyticAdditiveCoordRep_preimage_comp_equiv_mp e⟩
  have h' := hasAnalyticAdditiveCoordRep_preimage_comp_equiv_mp e.symm h
  have heq : (fun x : Fin s → ℝ ↦ x ∘ e.symm) ⁻¹' ((fun x ↦ x ∘ e) ⁻¹' Q) = Q := by
    ext x
    simp [mem_preimage, Function.comp_assoc]
  rwa [heq] at h'

end DefinitionsAndEquivalences

/-! ### 2. Mutual Exclusivity of Cartesian Grid Bounds and Additive Coordinate Representations -/

section MutualExclusivity

/-- Asymptotic arithmetic contradiction: for any $\alpha < \beta$ and $C > 0$, it is impossible
that $m^\beta \le C m^\alpha$ holds for every integer $m \ge 1$. -/
private lemma not_forall_nat_rpow_le_mul_rpow {α β C : ℝ} (hαβ : α < β) (hC : 0 < C)
    (h : ∀ m : ℕ, 1 ≤ m → (m : ℝ) ^ β ≤ C * (m : ℝ) ^ α) :
    False := by
  have hδ : 0 < β - α := sub_pos.mpr hαβ
  let m : ℕ := ⌈(C + 1) ^ (β - α)⁻¹⌉₊ + 1
  have hm1 : 1 ≤ m := Nat.succ_pos _
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  have hle := h m hm1
  have hsplit : (m : ℝ) ^ β = (m : ℝ) ^ (β - α) * (m : ℝ) ^ α := by
    rw [← Real.rpow_add hm_pos, sub_add_cancel]
  rw [hsplit] at hle
  have hm_δ_le : (m : ℝ) ^ (β - α) ≤ C := le_of_mul_le_mul_right hle (Real.rpow_pos_of_pos hm_pos α)
  have hpow_lt : (C + 1) ^ (β - α)⁻¹ < (m : ℝ) := by
    have hceil : (C + 1) ^ (β - α)⁻¹ ≤ (⌈(C + 1) ^ (β - α)⁻¹⌉₊ : ℝ) := Nat.le_ceil _
    push_cast [m]
    linarith
  have hC1_pos : 0 < C + 1 := by linarith
  have hlt : C + 1 < (m : ℝ) ^ (β - α) := by
    have h1 := Real.rpow_lt_rpow (by positivity) hpow_lt hδ
    have h2 : ((C + 1) ^ (β - α)⁻¹) ^ (β - α) = C + 1 := by
      rw [← Real.rpow_mul hC1_pos.le, inv_mul_cancel₀ hδ.ne', Real.rpow_one]
    rwa [h2] at h1
  linarith

/-- **Mutual exclusivity of grid bounds and local additive coordinates ($s \ge 2$, any
$\alpha < s - 1$).** No subset $Q \subseteq \mathbb{R}^s$ can simultaneously satisfy
`HasCartesianGridBound s Q α c` and admit a local additive coordinate representation (even without
continuity or differentiability of the charts). -/
theorem not_and_hasCartesianGridBound_hasAdditiveCoordRep {s : ℕ} (hs : 2 ≤ s)
    {Q : Set (Fin s → ℝ)} {α c : ℝ} (hα : α < (s : ℝ) - 1) :
    ¬ (HasCartesianGridBound s Q α c ∧ HasAdditiveCoordRep s Q) := by
  classical
  rintro ⟨hgrid, hrep⟩
  have hc_pos : 0 < c :=
    lt_of_lt_of_le zero_lt_one (one_le_of_hasCartesianGridBound_of_nonempty hrep.nonempty hgrid)
  rcases hrep with ⟨U, V, _, hV, h0, π, ψ, hbij, hinv, hiff⟩
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp hV 0 h0
  have hmaps : ∀ i : Fin s, Set.MapsTo (ψ i) V (U i) :=
    fun i ↦ mapsTo_of_bijOn_invOn (hbij i) (hinv i)
  have hs_pos : (0 : ℝ) < (s : ℝ) := by positivity
  refine not_forall_nat_rpow_le_mul_rpow hα (mul_pos hc_pos (Real.rpow_pos_of_pos hs_pos α))
    fun m hm1 ↦ ?_
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  let δ : ℝ := r / (2 * (s : ℝ) * (m : ℝ))
  have hδ_pos : 0 < δ := div_pos hr_pos (by positivity)
  let p : ℕ := s - 1
  have hp : p + 1 = s := by omega
  let e : Fin (p + 1) ≃ Fin s := finCongr hp
  let g : (Fin p → Fin m) → Fin s → ℝ := fun k i ↦
    if h : (e.symm i).val < p then
      ψ i ((k ⟨(e.symm i).val, h⟩ : ℕ) * δ)
    else
      ψ i (-(∑ j : Fin p, (k j : ℝ)) * δ)
  have hball_pos (t : ℕ) (ht : t < m) : (t : ℝ) * δ ∈ Metric.ball (0 : ℝ) r := by
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    have htm : (t : ℝ) < (m : ℝ) := by exact_mod_cast ht
    have h1 : (t : ℝ) * δ < (m : ℝ) * δ := mul_lt_mul_of_pos_right htm hδ_pos
    have h2 : (m : ℝ) * δ = r / (2 * (s : ℝ)) := by
      dsimp only [δ]
      field_simp
    have h2s : (1 : ℝ) < 2 * (s : ℝ) := by
      have hs2 : (2 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs
      linarith
    exact h1.trans (h2.trans_lt (div_lt_self hr_pos h2s))
  have hball_neg (t : ℕ) (ht : t < s * m) : -(t : ℝ) * δ ∈ Metric.ball (0 : ℝ) r := by
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, neg_mul, abs_neg,
      abs_of_nonneg (by positivity)]
    have htsm : (t : ℝ) < (s : ℝ) * (m : ℝ) := by exact_mod_cast ht
    have h1 : (t : ℝ) * δ < ((s : ℝ) * (m : ℝ)) * δ := mul_lt_mul_of_pos_right htsm hδ_pos
    have h2 : ((s : ℝ) * (m : ℝ)) * δ = r / 2 := by
      dsimp only [δ]
      field_simp
    exact h1.trans (h2.trans_lt (half_lt_self hr_pos))
  have hsum_lt (k : Fin p → Fin m) : ∑ j : Fin p, (k j).val < s * m := by
    calc ∑ j : Fin p, (k j).val
        ≤ ∑ _j : Fin p, (m - 1) := Finset.sum_le_sum fun j _ ↦ Nat.le_sub_one_of_lt (k j).isLt
      _ = p * (m - 1) := by simp
      _ ≤ p * m := Nat.mul_le_mul_left p (Nat.sub_le m 1)
      _ < s * m := Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
  let S : Fin s → Finset ℝ := fun i ↦
    if (e.symm i).val < p then
      (Finset.range m).image fun t : ℕ ↦ ψ i ((t : ℝ) * δ)
    else
      (Finset.range (s * m)).image fun t : ℕ ↦ ψ i (-(t : ℝ) * δ)
  have hS_card (i : Fin s) : (S i).card ≤ s * m := by
    dsimp only [S]
    split_ifs
    · exact Finset.card_image_le.trans ((Finset.card_range m).le.trans
        (Nat.le_mul_of_pos_left m (by omega)))
    · exact Finset.card_image_le.trans (Finset.card_range (s * m)).le
  have hg_inj : Function.Injective g := by
    intro k₁ k₂ hgk
    funext j
    have hi : (e.symm (e j.castSucc)).val < p := by simp [j.isLt]
    have heq : g k₁ (e j.castSucc) = g k₂ (e j.castSucc) := congr_fun hgk (e j.castSucc)
    have hψeq : ψ (e j.castSucc) (((k₁ j : ℕ) : ℝ) * δ) =
        ψ (e j.castSucc) (((k₂ j : ℕ) : ℝ) * δ) := by
      simpa [g, hi] using heq
    have hv₁ : ((k₁ j : ℕ) : ℝ) * δ ∈ V := hr_sub (hball_pos (k₁ j).val (k₁ j).isLt)
    have hv₂ : ((k₂ j : ℕ) : ℝ) * δ ∈ V := hr_sub (hball_pos (k₂ j).val (k₂ j).isLt)
    have hmul_eq : ((k₁ j : ℕ) : ℝ) * δ = ((k₂ j : ℕ) : ℝ) * δ := by
      calc ((k₁ j : ℕ) : ℝ) * δ
          = π (e j.castSucc) (ψ (e j.castSucc) (((k₁ j : ℕ) : ℝ) * δ)) :=
            ((hinv (e j.castSucc)).2 hv₁).symm
        _ = π (e j.castSucc) (ψ (e j.castSucc) (((k₂ j : ℕ) : ℝ) * δ)) :=
            congr_arg (π (e j.castSucc)) hψeq
        _ = ((k₂ j : ℕ) : ℝ) * δ := (hinv (e j.castSucc)).2 hv₂
    exact Fin.ext (Nat.cast_injective (mul_right_cancel₀ hδ_pos.ne' hmul_eq))
  let F : Finset (Fin s → ℝ) := Finset.univ.image g
  have hF_card : F.card = m ^ (s - 1) := by
    rw [Finset.card_image_of_injective _ hg_inj, Finset.card_univ, Fintype.card_pi]
    simp [p]
  have hF_grid : F ⊆ Fintype.piFinset S := by
    intro x hx
    obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hx
    rw [Fintype.mem_piFinset]
    intro i
    dsimp only [g, S]
    split_ifs with hi
    · exact Finset.mem_image.mpr ⟨(k ⟨(e.symm i).val, hi⟩).val,
        Finset.mem_range.mpr (k ⟨(e.symm i).val, hi⟩).isLt, rfl⟩
    · refine Finset.mem_image.mpr ⟨∑ j : Fin p, (k j).val, Finset.mem_range.mpr (hsum_lt k), ?_⟩
      push_cast
      rfl
  have hFQ : (↑F : Set (Fin s → ℝ)) ⊆ Q := by
    intro x hx
    obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hx)
    have hgU (i : Fin s) : g k i ∈ U i := by
      dsimp only [g]
      split_ifs with hi
      · exact hmaps i (hr_sub (hball_pos _ (k ⟨(e.symm i).val, hi⟩).isLt))
      · have hv : -((∑ j : Fin p, (k j).val : ℕ) : ℝ) * δ ∈ V :=
          hr_sub (hball_neg _ (hsum_lt k))
        push_cast at hv
        exact hmaps i hv
    refine (hiff (g k) hgU).mp ?_
    have hsum_equiv : ∑ i : Fin s, π i (g k i) = ∑ idx : Fin (p + 1), π (e idx) (g k (e idx)) :=
      (Equiv.sum_comp e fun i ↦ π i (g k i)).symm
    rw [hsum_equiv, Fin.sum_univ_castSucc]
    have hinit (j : Fin p) : π (e j.castSucc) (g k (e j.castSucc)) = (k j : ℝ) * δ := by
      have hj : (e.symm (e j.castSucc)).val < p := by simp [j.isLt]
      have hv : ((k j : ℕ) : ℝ) * δ ∈ V := hr_sub (hball_pos (k j).val (k j).isLt)
      simpa [g, hj] using (hinv (e j.castSucc)).2 hv
    have hlast : π (e (Fin.last p)) (g k (e (Fin.last p))) = -(∑ j : Fin p, (k j : ℝ)) * δ := by
      have hj : ¬ (e.symm (e (Fin.last p))).val < p := by simp
      have hv : -((∑ j : Fin p, (k j).val : ℕ) : ℝ) * δ ∈ V :=
        hr_sub (hball_neg _ (hsum_lt k))
      push_cast at hv
      simpa [g, hj] using (hinv (e (Fin.last p))).2 hv
    simp_rw [hinit, hlast]
    rw [← Finset.sum_mul]
    ring
  have hle := hgrid (s * m) S F hS_card hF_grid hFQ
  rw [hF_card, Nat.cast_pow, ← Real.rpow_natCast] at hle
  have hexp : ((s - 1 : ℕ) : ℝ) = (s : ℝ) - 1 := by rw [Nat.cast_sub (by omega), Nat.cast_one]
  rw [hexp, Nat.cast_mul, Real.mul_rpow hs_pos.le hm_pos.le, ← mul_assoc] at hle
  exact hle

/-- **Mutual exclusivity of grid bounds and $C^r$ additive coordinates ($s \ge 2$,
$\alpha < s - 1$).** -/
theorem not_and_hasCartesianGridBound_hasContDiffAdditiveCoordRep {s : ℕ} (hs : 2 ≤ s)
    {r : WithTop ℕ∞} {Q : Set (Fin s → ℝ)} {α c : ℝ} (hα : α < (s : ℝ) - 1) :
    ¬ (HasCartesianGridBound s Q α c ∧ HasContDiffAdditiveCoordRep s r Q) :=
  fun ⟨hgrid, hcd⟩ ↦
    not_and_hasCartesianGridBound_hasAdditiveCoordRep hs hα ⟨hgrid, hcd.hasAdditiveCoordRep⟩

/-- **Mutual exclusivity of grid bounds and smooth additive coordinates ($s \ge 2$,
$\alpha < s - 1$).** -/
theorem not_and_hasCartesianGridBound_hasSmoothAdditiveCoordRep {s : ℕ} (hs : 2 ≤ s)
    {Q : Set (Fin s → ℝ)} {α c : ℝ} (hα : α < (s : ℝ) - 1) :
    ¬ (HasCartesianGridBound s Q α c ∧ HasSmoothAdditiveCoordRep s Q) :=
  fun ⟨hgrid, hsmooth⟩ ↦
    not_and_hasCartesianGridBound_hasAdditiveCoordRep hs hα ⟨hgrid, hsmooth.hasAdditiveCoordRep⟩

/-- **Mutual exclusivity of grid bounds and real-analytic additive coordinates ($s \ge 2$,
$\alpha < s - 1$).** -/
theorem not_and_hasCartesianGridBound_hasAnalyticAdditiveCoordRep {s : ℕ} (hs : 2 ≤ s)
    {Q : Set (Fin s → ℝ)} {α c : ℝ} (hα : α < (s : ℝ) - 1) :
    ¬ (HasCartesianGridBound s Q α c ∧ HasAnalyticAdditiveCoordRep s Q) :=
  fun ⟨hgrid, han⟩ ↦
    not_and_hasCartesianGridBound_hasAdditiveCoordRep hs hα ⟨hgrid, han.hasAdditiveCoordRep⟩

end MutualExclusivity

/-! ### 3. Unconditional Base Cases: Sum-Zero Hyperplane and Finite Subsets -/

section BaseCases

/-- The sum-zero hyperplane $H_s := \{x \in \mathbb{R}^s \mid \sum_{i=1}^s x_i = 0\}$. -/
@[expose]
def sumZeroHyperplane (s : ℕ) : Set (Fin s → ℝ) :=
  {x : Fin s → ℝ | ∑ i : Fin s, x i = 0}

@[simp, grind =]
theorem mem_sumZeroHyperplane_iff {s : ℕ} {x : Fin s → ℝ} :
    x ∈ sumZeroHyperplane s ↔ ∑ i : Fin s, x i = 0 :=
  Iff.rfl

/-- The sum-zero hyperplane $H_s \subseteq \mathbb{R}^s$ is semialgebraic. -/
theorem isSemialgebraic_sumZeroHyperplane (s : ℕ) :
    IsSemialgebraic (sumZeroHyperplane s) := by
  convert isSemialgebraic_eval_eq_zero (∑ i : Fin s, (X i : MvPolynomial (Fin s) ℝ)) using 1
  ext x
  simp

/-- Every $(s - 1)$-coordinate projection of `sumZeroHyperplane s` is injective, hence
finite-to-one. -/
theorem hasFiniteToOneCoordProj_sumZeroHyperplane (s : ℕ) :
    HasFiniteToOneCoordProj s (sumZeroHyperplane s) := by
  intro k y
  refine Set.Subsingleton.finite fun x₁ hx₁ x₂ hx₂ ↦ ?_
  have hsum : x₁ k - x₂ k = 0 := by
    have h1 : ∑ i : Fin s, (x₁ i - x₂ i) = 0 := by
      rw [Finset.sum_sub_distrib, hx₁.1, hx₂.1, sub_self]
    rw [← h1, Finset.sum_eq_single k]
    · intro i _ hik
      rw [hx₁.2 i hik, hx₂.2 i hik, sub_self]
    · intro hk
      exact absurd (Finset.mem_univ k) hk
  ext i
  by_cases hik : i = k
  · rw [hik]
    exact sub_eq_zero.mp hsum
  · exact (hx₁.2 i hik).trans (hx₂.2 i hik).symm

/-- The sum-zero hyperplane $H_s \subseteq \mathbb{R}^s$ admits a global real-analytic additive
coordinate representation via identity charts. -/
theorem hasAnalyticAdditiveCoordRep_sumZeroHyperplane (s : ℕ) :
    HasAnalyticAdditiveCoordRep s (sumZeroHyperplane s) :=
  ⟨fun _ ↦ Set.univ, Set.univ, fun _ ↦ isOpen_univ, isOpen_univ, Set.mem_univ 0,
    fun _ ↦ id, fun _ ↦ id, fun _ ↦ analyticOnNhd_id, fun _ ↦ analyticOnNhd_id,
    fun _ ↦ Set.bijOn_id Set.univ, fun _ ↦ ⟨fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩,
    fun _ _ ↦ Iff.rfl⟩

/-- The sum-zero hyperplane $H_s \subseteq \mathbb{R}^s$ admits a global smooth additive coordinate
representation. -/
theorem hasSmoothAdditiveCoordRep_sumZeroHyperplane (s : ℕ) :
    HasSmoothAdditiveCoordRep s (sumZeroHyperplane s) :=
  (hasAnalyticAdditiveCoordRep_sumZeroHyperplane s).hasSmoothAdditiveCoordRep

/-- The sum-zero hyperplane $H_s \subseteq \mathbb{R}^s$ admits a global $C^r$ additive coordinate
representation for every regularity $r$. -/
theorem hasContDiffAdditiveCoordRep_sumZeroHyperplane (s : ℕ) (r : WithTop ℕ∞) :
    HasContDiffAdditiveCoordRep s r (sumZeroHyperplane s) :=
  (hasAnalyticAdditiveCoordRep_sumZeroHyperplane s).hasContDiffAdditiveCoordRep r

/-- The sum-zero hyperplane $H_s \subseteq \mathbb{R}^s$ admits a global local additive coordinate
representation. -/
theorem hasAdditiveCoordRep_sumZeroHyperplane (s : ℕ) :
    HasAdditiveCoordRep s (sumZeroHyperplane s) :=
  (hasAnalyticAdditiveCoordRep_sumZeroHyperplane s).hasAdditiveCoordRep

/-- For $s \ge 2$ and $\alpha < s - 1$, the sum-zero hyperplane $H_s$ satisfies no Cartesian grid
bound `HasCartesianGridBound s (sumZeroHyperplane s) α c`. -/
theorem not_exists_hasCartesianGridBound_sumZeroHyperplane {s : ℕ} (hs : 2 ≤ s) {α : ℝ}
    (hα : α < (s : ℝ) - 1) :
    ¬ ∃ c : ℝ, HasCartesianGridBound s (sumZeroHyperplane s) α c :=
  fun ⟨_, hc⟩ ↦ not_and_hasCartesianGridBound_hasAnalyticAdditiveCoordRep hs hα
    ⟨hc, hasAnalyticAdditiveCoordRep_sumZeroHyperplane s⟩

/-- **Unconditional base case (sum-zero hyperplane, $s \ge 2$, $\alpha < s - 1$).** The hyperplane
`sumZeroHyperplane s` satisfies the Elekes–Szabó exclusive dichotomy unconditionally under standard
Lean axioms via its real-analytic additive coordinate representation. -/
theorem xor_sumZeroHyperplane {s : ℕ} (hs : 2 ≤ s) {α : ℝ} (hα : α < (s : ℝ) - 1) :
    Xor (∃ c : ℝ, 0 < c ∧ HasCartesianGridBound s (sumZeroHyperplane s) α c)
      (HasAnalyticAdditiveCoordRep s (sumZeroHyperplane s)) :=
  Or.inr ⟨hasAnalyticAdditiveCoordRep_sumZeroHyperplane s,
    fun ⟨c, _, hc⟩ ↦ not_exists_hasCartesianGridBound_sumZeroHyperplane hs hα ⟨c, hc⟩⟩

/-- Every finite subset $Q \subseteq \mathbb{R}^s$ has finite-to-one $(s - 1)$-coordinate
projections. -/
theorem hasFiniteToOneCoordProj_of_finite {s : ℕ} {Q : Set (Fin s → ℝ)} (hQ : Q.Finite) :
    HasFiniteToOneCoordProj s Q :=
  fun _ _ ↦ hQ.subset fun _ hx ↦ hx.1

/-- For $s \ge 1$ and $\alpha \ge 0$, every finite subset $Q \subseteq \mathbb{R}^s$ satisfies
`HasCartesianGridBound` with exponent $\alpha$ and constant equal to its cardinality. -/
theorem hasCartesianGridBound_of_finite {s : ℕ} (hs : 1 ≤ s) {Q : Set (Fin s → ℝ)}
    (hQ : Q.Finite) {α : ℝ} (hα : 0 ≤ α) :
    HasCartesianGridBound s Q α (hQ.toFinset.card : ℝ) := by
  intro n S F hS hF_grid hFQ
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hF_empty : F = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro x hx
      have h0 : (S ⟨0, hs⟩).card = 0 := Nat.eq_zero_of_le_zero (hS ⟨0, hs⟩)
      exact Finset.notMem_empty _
        (Finset.card_eq_zero.mp h0 ▸ Fintype.mem_piFinset.mp (hF_grid hx) ⟨0, hs⟩)
    rw [hF_empty, Finset.card_empty, Nat.cast_zero]
    positivity
  · have hsub : F ⊆ hQ.toFinset := fun x hx ↦ hQ.mem_toFinset.mpr (hFQ hx)
    have hcard : (F.card : ℝ) ≤ (hQ.toFinset.card : ℝ) := by
      exact_mod_cast Finset.card_le_card hsub
    have h1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hrpow : (1 : ℝ) ≤ (n : ℝ) ^ α := Real.one_le_rpow h1 hα
    calc (F.card : ℝ) ≤ (hQ.toFinset.card : ℝ) * 1 := by linarith
      _ ≤ (hQ.toFinset.card : ℝ) * (n : ℝ) ^ α := by gcongr

/-- For $s \ge 1$ and $\alpha \ge 0$, every finite subset $Q \subseteq \mathbb{R}^s$ satisfies
`HasCartesianGridBound s Q α c` for some strictly positive constant $c > 0$. -/
theorem exists_hasCartesianGridBound_of_finite {s : ℕ} (hs : 1 ≤ s) {Q : Set (Fin s → ℝ)}
    (hQ : Q.Finite) {α : ℝ} (hα : 0 ≤ α) :
    ∃ c : ℝ, 0 < c ∧ HasCartesianGridBound s Q α c :=
  ⟨max (hQ.toFinset.card : ℝ) 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _),
    (hasCartesianGridBound_of_finite hs hQ hα).mono (le_max_left _ _)⟩

/-- For $s \ge 2$, no finite subset $Q \subseteq \mathbb{R}^s$ admits a local additive coordinate
representation. -/
theorem not_hasAdditiveCoordRep_of_finite {s : ℕ} (hs : 2 ≤ s) {Q : Set (Fin s → ℝ)}
    (hQ : Q.Finite) :
    ¬ HasAdditiveCoordRep s Q := by
  intro hrep
  have hα : (0 : ℝ) < (s : ℝ) - 1 := by
    have hs2 : (2 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs
    linarith
  exact not_and_hasCartesianGridBound_hasAdditiveCoordRep hs hα
    ⟨hasCartesianGridBound_of_finite (by omega) hQ (le_refl 0), hrep⟩

/-- For $s \ge 2$, no finite subset $Q \subseteq \mathbb{R}^s$ admits a local $C^r$ additive
coordinate representation. -/
theorem not_hasContDiffAdditiveCoordRep_of_finite {s : ℕ} (hs : 2 ≤ s) {r : WithTop ℕ∞}
    {Q : Set (Fin s → ℝ)} (hQ : Q.Finite) :
    ¬ HasContDiffAdditiveCoordRep s r Q :=
  fun hcd ↦ not_hasAdditiveCoordRep_of_finite hs hQ hcd.hasAdditiveCoordRep

/-- For $s \ge 2$, no finite subset $Q \subseteq \mathbb{R}^s$ admits a smooth additive coordinate
representation. -/
theorem not_hasSmoothAdditiveCoordRep_of_finite {s : ℕ} (hs : 2 ≤ s) {Q : Set (Fin s → ℝ)}
    (hQ : Q.Finite) :
    ¬ HasSmoothAdditiveCoordRep s Q :=
  fun hsmooth ↦ not_hasAdditiveCoordRep_of_finite hs hQ hsmooth.hasAdditiveCoordRep

/-- For $s \ge 2$, no finite subset $Q \subseteq \mathbb{R}^s$ admits a local real-analytic
additive coordinate representation. -/
theorem not_hasAnalyticAdditiveCoordRep_of_finite {s : ℕ} (hs : 2 ≤ s) {Q : Set (Fin s → ℝ)}
    (hQ : Q.Finite) :
    ¬ HasAnalyticAdditiveCoordRep s Q :=
  fun han ↦ not_hasAdditiveCoordRep_of_finite hs hQ han.hasAdditiveCoordRep

/-- **Unconditional base case (finite sets, $s \ge 2$, $\alpha \ge 0$).** Every finite subset
$Q \subseteq \mathbb{R}^s$ is semialgebraic, has finite-to-one $(s - 1)$-coordinate projections,
and satisfies the Elekes–Szabó exclusive dichotomy unconditionally under standard Lean axioms via
its Cartesian grid bound. -/
theorem xor_of_finite {s : ℕ} (hs : 2 ≤ s) {Q : Set (Fin s → ℝ)} (hQ : Q.Finite) {α : ℝ}
    (hα : 0 ≤ α) :
    IsSemialgebraic Q ∧ HasFiniteToOneCoordProj s Q ∧
      Xor (∃ c : ℝ, 0 < c ∧ HasCartesianGridBound s Q α c)
        (HasAnalyticAdditiveCoordRep s Q) :=
  ⟨hQ.isSemialgebraic, hasFiniteToOneCoordProj_of_finite hQ,
    Or.inl ⟨exists_hasCartesianGridBound_of_finite (by omega) hQ hα,
      not_hasAnalyticAdditiveCoordRep_of_finite hs hQ⟩⟩

end BaseCases

/-! ### 4. Hypothesis-Sharpness Counterexamples -/

section SharpnessWitnesses

/-- For $s \ge 1$, the full space $\mathbb{R}^s$ fails `HasFiniteToOneCoordProj`. -/
theorem not_hasFiniteToOneCoordProj_univ {s : ℕ} (hs : 0 < s) :
    ¬ HasFiniteToOneCoordProj s Set.univ := by
  intro hfin
  let k : Fin s := ⟨0, hs⟩
  have hinf : Set.Infinite {x : Fin s → ℝ | x ∈ Set.univ ∧ ∀ i : Fin s, i ≠ k → x i = 0} := by
    refine Set.infinite_of_injective_forall_mem
      (f := fun t : ℝ ↦ Function.update (0 : Fin s → ℝ) k t)
      (fun t₁ t₂ h ↦ by simpa using congr_fun h k) fun t ↦ ⟨trivial, fun i hi ↦ ?_⟩
    simp [Function.update_of_ne hi]
  exact hinf (hfin k 0)

/-- For every $s \in \mathbb{N}$ and $\alpha < s$, the full space $\mathbb{R}^s$ satisfies no
Cartesian grid bound `HasCartesianGridBound s Set.univ α c`. -/
theorem not_exists_hasCartesianGridBound_univ (s : ℕ) {α : ℝ} (hα : α < (s : ℝ)) :
    ¬ ∃ c : ℝ, HasCartesianGridBound s Set.univ α c := by
  rintro ⟨c, hc⟩
  have hc_pos : 0 < c :=
    lt_of_lt_of_le zero_lt_one
      (one_le_of_hasCartesianGridBound_of_nonempty ⟨0, Set.mem_univ _⟩ hc)
  refine not_forall_nat_rpow_le_mul_rpow hα hc_pos fun n hn1 ↦ ?_
  let S : Fin s → Finset ℝ := fun _ ↦ (Finset.range n).image (Nat.cast : ℕ → ℝ)
  have hS_card : ∀ i : Fin s, (S i).card = n := fun _ ↦ by
    rw [Finset.card_image_of_injective _ Nat.cast_injective, Finset.card_range]
  have hle := hc n S (Fintype.piFinset S) (fun i ↦ (hS_card i).le) Finset.Subset.rfl
    (fun _ _ ↦ trivial)
  rw [Fintype.card_piFinset] at hle
  have hprod : (∏ i : Fin s, (S i).card) = n ^ s := by simp [hS_card]
  rw [hprod, Nat.cast_pow, ← Real.rpow_natCast] at hle
  exact hle

/-- For $s \ge 1$, the full space $\mathbb{R}^s$ admits no local additive coordinate representation.
-/
theorem not_hasAdditiveCoordRep_univ {s : ℕ} (hs : 0 < s) :
    ¬ HasAdditiveCoordRep s Set.univ := by
  rintro ⟨U, V, _, hV, h0, π, ψ, hbij, hinv, hiff⟩
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp hV 0 h0
  let t : ℝ := r / 2
  have ht_V : t ∈ V := hr_sub (by
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_of_pos (half_pos hr_pos)]
    exact half_lt_self hr_pos)
  let k : Fin s := ⟨0, hs⟩
  let x : Fin s → ℝ := fun i ↦ if i = k then ψ i t else ψ i 0
  have hmaps : ∀ i : Fin s, Set.MapsTo (ψ i) V (U i) :=
    fun i ↦ mapsTo_of_bijOn_invOn (hbij i) (hinv i)
  have hx_U : ∀ i : Fin s, x i ∈ U i := fun i ↦ by
    by_cases hi : i = k
    · simp only [x, hi, ↓reduceIte]
      exact hmaps k ht_V
    · simp only [x, hi, ↓reduceIte]
      exact hmaps i h0
  have hsum : ∑ i : Fin s, π i (x i) = t := by
    rw [Finset.sum_eq_single k]
    · simp only [x, ↓reduceIte]
      exact (hinv k).2 ht_V
    · intro i _ hik
      simp only [x, hik, ↓reduceIte]
      exact (hinv i).2 h0
    · intro hk
      exact absurd (Finset.mem_univ k) hk
  have ht0 : t = 0 := hsum ▸ (hiff x hx_U).mpr trivial
  exact (half_pos hr_pos).ne' ht0

/-- For $s \ge 1$, the full space $\mathbb{R}^s$ admits no local $C^r$ additive coordinate
representation. -/
theorem not_hasContDiffAdditiveCoordRep_univ {s : ℕ} (hs : 0 < s) (r : WithTop ℕ∞) :
    ¬ HasContDiffAdditiveCoordRep s r Set.univ :=
  fun hcd ↦ not_hasAdditiveCoordRep_univ hs hcd.hasAdditiveCoordRep

/-- For $s \ge 1$, the full space $\mathbb{R}^s$ admits no smooth additive coordinate
representation. -/
theorem not_hasSmoothAdditiveCoordRep_univ {s : ℕ} (hs : 0 < s) :
    ¬ HasSmoothAdditiveCoordRep s Set.univ :=
  fun hsmooth ↦ not_hasAdditiveCoordRep_univ hs hsmooth.hasAdditiveCoordRep

/-- For $s \ge 1$, the full space $\mathbb{R}^s$ admits no local real-analytic additive coordinate
representation. -/
theorem not_hasAnalyticAdditiveCoordRep_univ {s : ℕ} (hs : 0 < s) :
    ¬ HasAnalyticAdditiveCoordRep s Set.univ :=
  fun han ↦ not_hasAdditiveCoordRep_univ hs han.hasAdditiveCoordRep

/-- **Sharpness of `HasFiniteToOneCoordProj` ($s \ge 2$, $\alpha < s$).** The ambient space
$Q = \mathbb{R}^s$ is semialgebraic, fails `HasFiniteToOneCoordProj s Set.univ`, and fails both
branches of the Elekes–Szabó dichotomy. -/
theorem univ_elekes_szabo_sharpness {s : ℕ} (hs : 2 ≤ s) {α : ℝ} (hα : α < (s : ℝ)) :
    IsSemialgebraic (Set.univ : Set (Fin s → ℝ)) ∧
      ¬ HasFiniteToOneCoordProj s Set.univ ∧
      ¬ (∃ c : ℝ, HasCartesianGridBound s Set.univ α c) ∧
      ¬ HasAdditiveCoordRep s Set.univ ∧
      ¬ HasSmoothAdditiveCoordRep s Set.univ ∧
      ¬ HasAnalyticAdditiveCoordRep s Set.univ ∧
      ¬ Xor (∃ c : ℝ, 0 < c ∧ HasCartesianGridBound s Set.univ α c)
        (HasAnalyticAdditiveCoordRep s Set.univ) := by
  have hs0 : 0 < s := by omega
  refine ⟨isSemialgebraic_univ, not_hasFiniteToOneCoordProj_univ hs0,
    not_exists_hasCartesianGridBound_univ s hα,
    not_hasAdditiveCoordRep_univ hs0,
    not_hasSmoothAdditiveCoordRep_univ hs0,
    not_hasAnalyticAdditiveCoordRep_univ hs0, ?_⟩
  rintro (⟨⟨c, _, hc⟩, _⟩ | ⟨han, _⟩)
  · exact not_exists_hasCartesianGridBound_univ s hα ⟨c, hc⟩
  · exact not_hasAnalyticAdditiveCoordRep_univ hs0 han

/-- The integer sum-zero lattice
$\Lambda_s := \{x \in \mathbb{R}^s \mid (\forall i,\; x_i \in \mathbb{Z}) \wedge
\sum_i x_i = 0\}$. -/
@[expose]
def intSumZeroLattice (s : ℕ) : Set (Fin s → ℝ) :=
  {x : Fin s → ℝ | (∀ i : Fin s, ∃ z : ℤ, x i = (z : ℝ)) ∧ ∑ i : Fin s, x i = 0}

/-- Membership characterization for `PaperLib.Geometry.RealAlgebraic.intSumZeroLattice`. -/
theorem mem_intSumZeroLattice_iff {s : ℕ} {x : Fin s → ℝ} :
    x ∈ intSumZeroLattice s ↔
      (∀ i : Fin s, ∃ z : ℤ, x i = (z : ℝ)) ∧ ∑ i : Fin s, x i = 0 :=
  Iff.rfl

/-- Every $(s - 1)$-coordinate projection of `intSumZeroLattice s` is finite-to-one. -/
theorem hasFiniteToOneCoordProj_intSumZeroLattice (s : ℕ) :
    HasFiniteToOneCoordProj s (intSumZeroLattice s) :=
  (hasFiniteToOneCoordProj_sumZeroHyperplane s).mono fun _ hx ↦ hx.2

/-- Helper evaluating a sum over `Fin s` when all terms outside two distinct indices vanish. -/
private lemma sum_eq_add_of_eq_zero_off_pair {s : ℕ} {i₀ i₁ : Fin s} (hi₀₁ : i₀ ≠ i₁)
    (f : Fin s → ℝ) (hzero : ∀ i : Fin s, i ≠ i₀ → i ≠ i₁ → f i = 0) :
    ∑ i : Fin s, f i = f i₀ + f i₁ := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀),
    ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hi₀₁.symm, Finset.mem_univ i₁⟩)]
  have hrest : ∑ i ∈ (Finset.univ.erase i₀).erase i₁, f i = 0 :=
    Finset.sum_eq_zero fun i hi ↦
      hzero i (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1 (Finset.mem_erase.mp hi).1
  rw [hrest, add_zero]

/-- Direct proof that `{y : Fin 1 → ℝ | ∃ z : ℤ, y 0 = (z : ℝ)}` is not semialgebraic, using
`TauCeti.IsSemialgebraic.finite_image_connectedComponentIn` and total disconnectedness of `ℤ` in
`ℝ`. -/
private lemma not_isSemialgebraic_setOf_exists_int_fin_one :
    ¬ IsSemialgebraic {y : Fin 1 → ℝ | ∃ z : ℤ, y 0 = (z : ℝ)} := by
  intro hsa
  let e : (Fin 1 → ℝ) ≃ₜ ℝ := Homeomorph.funUnique (Fin 1) ℝ
  let S : Set (Fin 1 → ℝ) := {y : Fin 1 → ℝ | ∃ z : ℤ, y 0 = (z : ℝ)}
  let Z : Set ℝ := Set.range ((↑) : ℤ → ℝ)
  have heS : e '' S = Z := by
    ext r
    simp only [S, Z, e, Homeomorph.funUnique_apply, Fin.default_eq_zero, mem_image, mem_ofPred_eq,
      mem_range]
    exact ⟨fun ⟨y, ⟨k, hk⟩, hyr⟩ ↦ ⟨k, hk.symm.trans hyr⟩,
      fun ⟨k, hk⟩ ↦ ⟨fun _ ↦ r, ⟨k, hk.symm⟩, rfl⟩⟩
  have hfin : (_root_.connectedComponentIn S '' S).Finite := hsa.finite_image_connectedComponentIn
  have hZfin : (_root_.connectedComponentIn Z '' Z).Finite := by
    refine (hfin.image fun C ↦ e '' C).subset ?_
    rintro _ ⟨r, hrZ, rfl⟩
    obtain ⟨y, hyS, rfl⟩ : r ∈ e '' S := heS.symm ▸ hrZ
    refine ⟨_root_.connectedComponentIn S y, ⟨y, hyS, rfl⟩, ?_⟩
    simpa only [heS] using e.image_connectedComponentIn hyS
  have hcomp_eq (k : ℤ) : _root_.connectedComponentIn Z (k : ℝ) = {(k : ℝ)} := by
    apply Set.Subset.antisymm
    · intro r hr
      have hsub := Int.isClosedEmbedding_coe_real.isEmbedding.isTotallyDisconnected_range.2
        inferInstance (_root_.connectedComponentIn Z (k : ℝ))
        (_root_.connectedComponentIn_subset Z (k : ℝ)) isPreconnected_connectedComponentIn
      exact Set.mem_singleton_iff.mpr
        (hsub hr (mem_connectedComponentIn ⟨k, rfl⟩))
    · exact Set.singleton_subset_iff.mpr (mem_connectedComponentIn ⟨k, rfl⟩)
  have hinj : Function.Injective fun k : ℤ ↦ _root_.connectedComponentIn Z (k : ℝ) := by
    intro k₁ k₂ heq
    dsimp only at heq
    rw [hcomp_eq k₁, hcomp_eq k₂, Set.singleton_eq_singleton_iff] at heq
    exact Int.cast_injective heq
  have hinf : (_root_.connectedComponentIn Z '' Z).Infinite :=
    Set.infinite_of_injective_forall_mem hinj fun k ↦ ⟨(k : ℝ), ⟨k, rfl⟩, rfl⟩
  exact hinf hZfin

/-- For $s \ge 2$, the integer sum-zero lattice `intSumZeroLattice s` is not semialgebraic in
$\mathbb{R}^s$. -/
theorem not_isSemialgebraic_intSumZeroLattice {s : ℕ} (hs : 2 ≤ s) :
    ¬ IsSemialgebraic (intSumZeroLattice s) := by
  intro hQ
  let i₀ : Fin s := ⟨0, by omega⟩
  let i₁ : Fin s := ⟨1, by omega⟩
  have hi₀₁ : i₀ ≠ i₁ := fun h ↦ by simpa [i₀, i₁] using congr_arg Fin.val h
  let P : Fin s → MvPolynomial (Fin 1) ℝ := fun i ↦
    if i = i₀ then X 0 else if i = i₁ then -X 0 else 0
  have hpre : ((fun (y : Fin 1 → ℝ) (i : Fin s) ↦ eval y (P i)) ⁻¹' intSumZeroLattice s) =
      {y : Fin 1 → ℝ | ∃ z : ℤ, y 0 = (z : ℝ)} := by
    ext y
    simp only [mem_preimage, mem_intSumZeroLattice_iff, mem_ofPred_eq]
    refine ⟨fun h ↦ by simpa [P] using h.1 i₀, fun ⟨z, hz⟩ ↦ ⟨fun i ↦ ?_, ?_⟩⟩
    · by_cases h0 : i = i₀
      · exact ⟨z, by simp [P, h0, hz]⟩
      · by_cases h1 : i = i₁
        · exact ⟨-z, by simp [P, h1, hi₀₁.symm, hz]⟩
        · exact ⟨0, by simp [P, h0, h1]⟩
    · rw [sum_eq_add_of_eq_zero_off_pair hi₀₁ _ fun i h0 h1 ↦ by simp [P, h0, h1]]
      simp [P, hi₀₁.symm]
  have hsa : IsSemialgebraic {y : Fin 1 → ℝ | ∃ z : ℤ, y 0 = (z : ℝ)} := by
    rw [← hpre]
    exact hQ.preimage_eval P
  exact not_isSemialgebraic_setOf_exists_int_fin_one hsa

/-- For $s \ge 2$ and $\alpha < s - 1$, the integer sum-zero lattice `intSumZeroLattice s`
satisfies no Cartesian grid bound `HasCartesianGridBound s (intSumZeroLattice s) α c`. -/
theorem not_exists_hasCartesianGridBound_intSumZeroLattice {s : ℕ} (hs : 2 ≤ s) {α : ℝ}
    (hα : α < (s : ℝ) - 1) :
    ¬ ∃ c : ℝ, HasCartesianGridBound s (intSumZeroLattice s) α c := by
  classical
  rintro ⟨c, hgrid⟩
  have h0_mem : (0 : Fin s → ℝ) ∈ intSumZeroLattice s :=
    ⟨fun _ ↦ ⟨0, by simp⟩, by simp⟩
  have hc_pos : 0 < c :=
    lt_of_lt_of_le zero_lt_one (one_le_of_hasCartesianGridBound_of_nonempty ⟨0, h0_mem⟩ hgrid)
  have hs_pos : (0 : ℝ) < (s : ℝ) := by positivity
  refine not_forall_nat_rpow_le_mul_rpow hα (mul_pos hc_pos (Real.rpow_pos_of_pos hs_pos α))
    fun m hm1 ↦ ?_
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  let p : ℕ := s - 1
  have hp : p + 1 = s := by omega
  let e : Fin (p + 1) ≃ Fin s := finCongr hp
  let g : (Fin p → Fin m) → Fin s → ℝ := fun k i ↦
    if h : (e.symm i).val < p then
      (k ⟨(e.symm i).val, h⟩ : ℕ)
    else
      -(∑ j : Fin p, (k j : ℝ))
  have hsum_lt (k : Fin p → Fin m) : ∑ j : Fin p, (k j).val < s * m := by
    calc ∑ j : Fin p, (k j).val
        ≤ ∑ _j : Fin p, (m - 1) := Finset.sum_le_sum fun j _ ↦ Nat.le_sub_one_of_lt (k j).isLt
      _ = p * (m - 1) := by simp
      _ ≤ p * m := Nat.mul_le_mul_left p (Nat.sub_le m 1)
      _ < s * m := Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
  let S : Fin s → Finset ℝ := fun i ↦
    if (e.symm i).val < p then
      (Finset.range m).image (Nat.cast : ℕ → ℝ)
    else
      (Finset.range (s * m)).image fun t : ℕ ↦ -(t : ℝ)
  have hS_card (i : Fin s) : (S i).card ≤ s * m := by
    dsimp only [S]
    split_ifs
    · exact Finset.card_image_le.trans ((Finset.card_range m).le.trans
        (Nat.le_mul_of_pos_left m (by omega)))
    · exact Finset.card_image_le.trans (Finset.card_range (s * m)).le
  have hg_inj : Function.Injective g := by
    intro k₁ k₂ hgk
    funext j
    have hi : (e.symm (e j.castSucc)).val < p := by simp [j.isLt]
    have heq : g k₁ (e j.castSucc) = g k₂ (e j.castSucc) := congr_fun hgk (e j.castSucc)
    have hcast : ((k₁ j : ℕ) : ℝ) = ((k₂ j : ℕ) : ℝ) := by simpa [g, hi] using heq
    exact Fin.ext (Nat.cast_injective hcast)
  let F : Finset (Fin s → ℝ) := Finset.univ.image g
  have hF_card : F.card = m ^ (s - 1) := by
    rw [Finset.card_image_of_injective _ hg_inj, Finset.card_univ, Fintype.card_pi]
    simp [p]
  have hF_grid : F ⊆ Fintype.piFinset S := by
    intro x hx
    obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hx
    rw [Fintype.mem_piFinset]
    intro i
    dsimp only [g, S]
    split_ifs with hi
    · exact Finset.mem_image.mpr ⟨(k ⟨(e.symm i).val, hi⟩).val,
        Finset.mem_range.mpr (k ⟨(e.symm i).val, hi⟩).isLt, rfl⟩
    · refine Finset.mem_image.mpr ⟨∑ j : Fin p, (k j).val, Finset.mem_range.mpr (hsum_lt k), ?_⟩
      push_cast
      rfl
  have hFQ : (↑F : Set (Fin s → ℝ)) ⊆ intSumZeroLattice s := by
    intro x hx
    obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hx)
    rw [mem_intSumZeroLattice_iff]
    refine ⟨fun i ↦ ?_, ?_⟩
    · dsimp only [g]
      split_ifs with hi
      · exact ⟨(k ⟨(e.symm i).val, hi⟩ : ℕ), by simp⟩
      · refine ⟨-∑ j : Fin p, ((k j : ℕ) : ℤ), ?_⟩
        push_cast
        rfl
    · have hsum_equiv : ∑ i : Fin s, g k i = ∑ idx : Fin (p + 1), g k (e idx) :=
        (Equiv.sum_comp e fun i ↦ g k i).symm
      rw [hsum_equiv, Fin.sum_univ_castSucc]
      have hinit (j : Fin p) : g k (e j.castSucc) = (k j : ℝ) := by simp [g]
      have hlast : g k (e (Fin.last p)) = -(∑ j : Fin p, (k j : ℝ)) := by simp [g]
      simp_rw [hinit, hlast]
      ring
  have hle := hgrid (s * m) S F hS_card hF_grid hFQ
  rw [hF_card, Nat.cast_pow, ← Real.rpow_natCast] at hle
  have hexp : ((s - 1 : ℕ) : ℝ) = (s : ℝ) - 1 := by rw [Nat.cast_sub (by omega), Nat.cast_one]
  rw [hexp, Nat.cast_mul, Real.mul_rpow hs_pos.le hm_pos.le, ← mul_assoc] at hle
  exact hle

/-- For $s \ge 2$, the integer sum-zero lattice `intSumZeroLattice s` admits no local additive
coordinate representation: any inverse coordinate chart $\psi_0$ would inject an open ball around
$0$ (of continuum cardinality) into the countable subset $\mathbb{Z} \subseteq \mathbb{R}$. -/
theorem not_hasAdditiveCoordRep_intSumZeroLattice {s : ℕ} (hs : 2 ≤ s) :
    ¬ HasAdditiveCoordRep s (intSumZeroLattice s) := by
  rintro ⟨U, V, _, hV, h0, π, ψ, hbij, hinv, hiff⟩
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp hV 0 h0
  let i₀ : Fin s := ⟨0, by omega⟩
  let i₁ : Fin s := ⟨1, by omega⟩
  have hi₀₁ : i₀ ≠ i₁ := fun h ↦ by simpa [i₀, i₁] using congr_arg Fin.val h
  have hmaps : ∀ i : Fin s, Set.MapsTo (ψ i) V (U i) :=
    fun i ↦ mapsTo_of_bijOn_invOn (hbij i) (hinv i)
  have hmem_Z : ∀ t ∈ Metric.ball (0 : ℝ) r, ψ i₀ t ∈ Set.range ((↑) : ℤ → ℝ) := by
    intro t ht
    have htV : t ∈ V := hr_sub ht
    have hntV : -t ∈ V := hr_sub (by simpa [Metric.mem_ball] using ht)
    let x : Fin s → ℝ := fun i ↦
      if i = i₀ then ψ i₀ t else if i = i₁ then ψ i₁ (-t) else ψ i 0
    have hxU : ∀ i : Fin s, x i ∈ U i := fun i ↦ by
      by_cases h0' : i = i₀
      · simpa [x, h0'] using hmaps i₀ htV
      · by_cases h1' : i = i₁
        · simpa [x, h1', hi₀₁.symm] using hmaps i₁ hntV
        · simpa [x, h0', h1'] using hmaps i h0
    have hsum : ∑ i : Fin s, π i (x i) = 0 := by
      rw [sum_eq_add_of_eq_zero_off_pair hi₀₁ _ fun i h0' h1' ↦ by
        simpa [x, h0', h1'] using (hinv i).2 h0]
      simp only [x, ↓reduceIte, hi₀₁.symm]
      rw [(hinv i₀).2 htV, (hinv i₁).2 hntV, add_neg_cancel]
    obtain ⟨z, hz⟩ := ((hiff x hxU).mp hsum).1 i₀
    exact ⟨z, by simpa [x] using hz.symm⟩
  have hinj : Set.InjOn (ψ i₀) (Metric.ball (0 : ℝ) r) := by
    intro t₁ ht₁ t₂ ht₂ hψeq
    calc t₁ = π i₀ (ψ i₀ t₁) := ((hinv i₀).2 (hr_sub ht₁)).symm
      _ = π i₀ (ψ i₀ t₂) := congr_arg (π i₀) hψeq
      _ = t₂ := (hinv i₀).2 (hr_sub ht₂)
  have hsub_img : ψ i₀ '' Metric.ball (0 : ℝ) r ⊆ Set.range ((↑) : ℤ → ℝ) :=
    Set.image_subset_iff.mpr hmem_Z
  have hcnt_img : (ψ i₀ '' Metric.ball (0 : ℝ) r).Countable :=
    (Set.countable_range _).mono hsub_img
  have _ : Countable ↑(ψ i₀ '' Metric.ball (0 : ℝ) r) := Set.countable_coe_iff.mpr hcnt_img
  have hcnt : (Metric.ball (0 : ℝ) r).Countable :=
    Set.countable_coe_iff.mp (Countable.of_equiv _ (Equiv.Set.imageOfInjOn (ψ i₀) _ hinj).symm)
  rw [Real.ball_eq_Ioo, ← Cardinal.le_aleph0_iff_set_countable,
    Cardinal.mk_Ioo_real (by linarith)] at hcnt
  exact not_le_of_gt Cardinal.aleph0_lt_continuum hcnt

/-- For $s \ge 2$, the integer sum-zero lattice `intSumZeroLattice s` admits no local $C^r$ additive
coordinate representation. -/
theorem not_hasContDiffAdditiveCoordRep_intSumZeroLattice {s : ℕ} (hs : 2 ≤ s)
    (r : WithTop ℕ∞) :
    ¬ HasContDiffAdditiveCoordRep s r (intSumZeroLattice s) :=
  fun hcd ↦ not_hasAdditiveCoordRep_intSumZeroLattice hs hcd.hasAdditiveCoordRep

/-- For $s \ge 2$, the integer sum-zero lattice `intSumZeroLattice s` admits no smooth additive
coordinate representation. -/
theorem not_hasSmoothAdditiveCoordRep_intSumZeroLattice {s : ℕ} (hs : 2 ≤ s) :
    ¬ HasSmoothAdditiveCoordRep s (intSumZeroLattice s) :=
  fun hsmooth ↦ not_hasAdditiveCoordRep_intSumZeroLattice hs hsmooth.hasAdditiveCoordRep

/-- For $s \ge 2$, the integer sum-zero lattice `intSumZeroLattice s` admits no local real-analytic
additive coordinate representation. -/
theorem not_hasAnalyticAdditiveCoordRep_intSumZeroLattice {s : ℕ} (hs : 2 ≤ s) :
    ¬ HasAnalyticAdditiveCoordRep s (intSumZeroLattice s) :=
  fun han ↦ not_hasAdditiveCoordRep_intSumZeroLattice hs han.hasAdditiveCoordRep

/-- **Sharpness of `IsSemialgebraic` ($s \ge 2$, $\alpha < s - 1$).** The integer sum-zero lattice
`intSumZeroLattice s` satisfies `HasFiniteToOneCoordProj s`, fails `IsSemialgebraic`, and fails
both branches of the Elekes–Szabó dichotomy. -/
theorem intSumZeroLattice_elekes_szabo_sharpness {s : ℕ} (hs : 2 ≤ s) {α : ℝ}
    (hα : α < (s : ℝ) - 1) :
    HasFiniteToOneCoordProj s (intSumZeroLattice s) ∧
      ¬ IsSemialgebraic (intSumZeroLattice s) ∧
      ¬ (∃ c : ℝ, HasCartesianGridBound s (intSumZeroLattice s) α c) ∧
      ¬ HasAdditiveCoordRep s (intSumZeroLattice s) ∧
      ¬ HasSmoothAdditiveCoordRep s (intSumZeroLattice s) ∧
      ¬ HasAnalyticAdditiveCoordRep s (intSumZeroLattice s) ∧
      ¬ Xor (∃ c : ℝ, 0 < c ∧ HasCartesianGridBound s (intSumZeroLattice s) α c)
        (HasAnalyticAdditiveCoordRep s (intSumZeroLattice s)) := by
  refine ⟨hasFiniteToOneCoordProj_intSumZeroLattice s,
    not_isSemialgebraic_intSumZeroLattice hs,
    not_exists_hasCartesianGridBound_intSumZeroLattice hs hα,
    not_hasAdditiveCoordRep_intSumZeroLattice hs,
    not_hasSmoothAdditiveCoordRep_intSumZeroLattice hs,
    not_hasAnalyticAdditiveCoordRep_intSumZeroLattice hs, ?_⟩
  rintro (⟨⟨c, _, hc⟩, _⟩ | ⟨han, _⟩)
  · exact not_exists_hasCartesianGridBound_intSumZeroLattice hs hα ⟨c, hc⟩
  · exact not_hasAnalyticAdditiveCoordRep_intSumZeroLattice hs han

end SharpnessWitnesses

end PaperLib.Geometry.RealAlgebraic
