/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Topology.CWComplex.Classical.Finite
public import PaperLib.Meta.Megatheorem
public import TauCeti.AlgebraicTopology.Cellular.Chains
public import TauCeti.AlgebraicTopology.Cellular.EulerCharacteristic.FiniteCWType
public import TauCeti.AlgebraicTopology.Singular.BettiNumber
public import TauCeti.Geometry.Manifold.Morse.PseudoGradient.Gradient
public import TauCeti.Geometry.Manifold.Morse.Sphere.Basic
public import TauCeti.Geometry.Manifold.Morse.Stable.Transversality

import TauCeti.AlgebraicTopology.Cellular.Comparison
import TauCeti.AlgebraicTopology.Cellular.EulerCharacteristic.MorseInequalities
import TauCeti.Geometry.Manifold.Morse.Sphere.PseudoGradient

/-!
# Qin's Morse–Smale CW Complex Decomposition Theorem and Topological Corollaries

For a smooth Morse function `f : M → ℝ` on a compact Hausdorff smooth (`C^∞`) boundaryless manifold
`M` modelled on a finite-dimensional real normed space `E` and a smooth adapted pseudo-gradient
vector field `X` satisfying the Morse–Smale transversality condition, this module states Lizhen
Qin's peer-reviewed theorem (*On moduli spaces and CW structures arising from Morse theory on
Hilbert manifolds*, J. Topol. Anal. **2**(4) (2010), 469–526, DOI: 10.1142/S1793525310000409,
Theorem 4.8; see also *An application of topological equivalence to Morse theory*, J. Fixed Point
Theory Appl. **23** (2021), no. 1, Paper No. 10, DOI: 10.1007/s11784-020-00843-z) asserting that
the unstable manifolds `hX.flow.unstableSet p` (`p ∈ Crit(f)`) form the open-cell decomposition of
a finite CW complex structure `Topology.CWComplex (Set.univ : Set M)` on `M` with cell dimensions
`TauCeti.manifoldMorseIndex 𝓘(ℝ, E) f p`.

From Qin's theorem we derive `@[megatheorem_corollary]` consequences specializing to Riemannian
negative gradients admitting locally Euclidean Morse charts, proving `TauCeti.FiniteCWType M` and
`TauCeti.CWType M`, comparing cellular homology of the unstable-manifold CW decomposition with
singular homology of `M`, and establishing the Morse inequalities for `TauCeti.bettiNumber`. We also
prove unconditional `0`-dimensional base cases, a concrete `S^2` Morse–Smale witness, and
compactness/nondegeneracy sharpness counterexamples under standard Lean axioms.

## Main declarations

* `PaperLib.MorseTheory.exists_finite_cwComplex_unstableSet`: Qin's peer-reviewed Morse–Smale CW
  decomposition theorem (`megatheorem`).
* `PaperLib.MorseTheory.exists_finite_cwComplex_unstableSet_neg_mgradient`: specialization to
  `-mgradient 𝓘(ℝ, E) f` under locally Euclidean Morse charts (`@[megatheorem_corollary]`).
* `PaperLib.MorseTheory.finiteCWType_of_isMorseSmale` and
  `PaperLib.MorseTheory.cwType_of_isMorseSmale`: `TauCeti.FiniteCWType M` and `TauCeti.CWType M`
  (`@[megatheorem_corollary]`).
* `PaperLib.MorseTheory.exists_cwComplex_unstableSet_cellularSingularHomologyIso`: isomorphism
  between cellular homology of the unstable-manifold CW structure and singular homology of `M`
  (`@[megatheorem_corollary]`).
* `PaperLib.MorseTheory.bettiNumber_le_criticalCount_of_isMorseSmale`,
  `PaperLib.MorseTheory.strongMorseInequality_of_isMorseSmale`,
  `PaperLib.MorseTheory.alternatingSum_bettiNumber_eq_criticalCount_of_isMorseSmale`, and
  `PaperLib.MorseTheory.eulerChar_eq_sum_range_criticalCount_of_isMorseSmale`: weak and strong
  Morse inequalities and the Morse–Euler alternating-sum identity for `TauCeti.bettiNumber` and
  `TauCeti.eulerChar` (`@[megatheorem_corollary]`).
* `PaperLib.MorseTheory.exists_finite_cwComplex_unstableSet_of_finrank_eq_zero`: unconditional
  `0`-dimensional base case proved under standard Lean axioms.
* `PaperLib.MorseTheory.exists_isMorseSmale_sphere_two`: constructive `S^2` Morse–Smale witness
  proved under standard Lean axioms.
* `PaperLib.MorseTheory.not_exists_finite_cwComplex_unstableSet_id_real` and
  `PaperLib.MorseTheory.not_finite_criticalPoints_const_circle`: compactness and nondegeneracy
  sharpness counterexamples proved under standard Lean axioms.

## References

* L. Qin, *On moduli spaces and CW structures arising from Morse theory on Hilbert manifolds*,
  J. Topol. Anal. **2**(4) (2010), 469–526, DOI: 10.1142/S1793525310000409, Theorem 4.8.
* L. Qin, *An application of topological equivalence to Morse theory*, J. Fixed Point Theory Appl.
  **23** (2021), no. 1, Paper No. 10, 38 pp., DOI: 10.1007/s11784-020-00843-z, Theorems 1.1
  and 3.5.
-/

public noncomputable section

open AlgebraicTopology Bundle CategoryTheory Filter Limits Metric Set Topology TauCeti
open TauCeti.Manifold
open scoped ContDiff Manifold

universe w v u

namespace PaperLib.MorseTheory

/-- **Qin's Morse–Smale CW Complex Decomposition Theorem** (L. Qin, *On moduli spaces and CW
structures arising from Morse theory on Hilbert manifolds*, J. Topol. Anal. **2**(4) (2010),
469–526, DOI: 10.1142/S1793525310000409, Theorem 4.8): let `M` be a compact Hausdorff smooth
(`C^∞`) boundaryless manifold modelled on a finite-dimensional real normed space `E`, let
`f : M → ℝ` be a smooth Morse function, and let `X` be a smooth adapted pseudo-gradient vector
field satisfying the Morse–Smale transversality condition. Then `M` admits a finite CW complex
structure `Topology.CWComplex (Set.univ : Set M)` whose `n`-cells correspond bijectively to the
critical points `p ∈ TauCeti.criticalPoints 𝓘(ℝ, E) f` of Morse index `n`, with open cells given
precisely by the unstable manifolds `hX.flow.unstableSet p`. -/
megatheorem exists_finite_cwComplex_unstableSet
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {M : Type u} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
    [CompactSpace M] [T2Space M]
    {f : M → ℝ} (hf : TauCeti.IsMorse 𝓘(ℝ, E) f)
    {X : (x : M) → TangentSpace 𝓘(ℝ, E) x} (hX : TauCeti.IsAdaptedPseudoGradient f X)
    (hms : hX.IsMorseSmale) :
    ∃ (cw : Topology.CWComplex (Set.univ : Set M)),
      @Topology.RelCWComplex.Finite M _ (Set.univ : Set M) ∅
        (@Topology.CWComplex.instRelCWComplex M _ (Set.univ : Set M) cw) ∧
      ∃ (e : ∀ n : ℕ, @Topology.CWComplex.cell M _ (Set.univ : Set M) cw n ≃
          {p : M // p ∈ TauCeti.criticalPoints 𝓘(ℝ, E) f ∧
            TauCeti.manifoldMorseIndex 𝓘(ℝ, E) f p = n}),
        ∀ (n : ℕ) (j : @Topology.CWComplex.cell M _ (Set.univ : Set M) cw n),
          @Topology.CWComplex.map M _ (Set.univ : Set M) cw n j '' Metric.ball 0 1 =
              hX.flow.unstableSet (e n j).1 ∧
            (@Topology.CWComplex.map M _ (Set.univ : Set M) cw n j '' Metric.ball 0 1) ∩
                f ⁻¹' Set.Iic (f (e n j).1) =
              @Topology.CWComplex.map M _ (Set.univ : Set M) cw n j '' Metric.ball 0 1

/-- Specialization of Qin's CW complex decomposition theorem to the Riemannian negative gradient
`-mgradient 𝓘(ℝ, E) f` when `M` carries a smooth Riemannian metric admitting Euclidean Morse
charts around every critical point and satisfying Morse–Smale transversality. -/
@[megatheorem_corollary]
theorem exists_finite_cwComplex_unstableSet_neg_mgradient
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {M : Type u} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
    [CompactSpace M] [T2Space M]
    [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
    [IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
    {f : M → ℝ} (hf : TauCeti.IsMorse 𝓘(ℝ, E) f)
    (hchart : ∀ x, mfderiv 𝓘(ℝ, E) 𝓘(ℝ) f x = 0 → ∃ φ : TauCeti.MorseChart E f x, φ.IsEuclidean)
    (hms : (TauCeti.isAdaptedPseudoGradient_neg_mgradient hf.contMDiff hchart).IsMorseSmale) :
    ∃ (cw : Topology.CWComplex (Set.univ : Set M)),
      @Topology.RelCWComplex.Finite M _ (Set.univ : Set M) ∅
        (@Topology.CWComplex.instRelCWComplex M _ (Set.univ : Set M) cw) ∧
      ∃ (e : ∀ n : ℕ, @Topology.CWComplex.cell M _ (Set.univ : Set M) cw n ≃
          {p : M // p ∈ TauCeti.criticalPoints 𝓘(ℝ, E) f ∧
            TauCeti.manifoldMorseIndex 𝓘(ℝ, E) f p = n}),
        ∀ (n : ℕ) (j : @Topology.CWComplex.cell M _ (Set.univ : Set M) cw n),
          @Topology.CWComplex.map M _ (Set.univ : Set M) cw n j '' Metric.ball 0 1 =
              (TauCeti.isAdaptedPseudoGradient_neg_mgradient hf.contMDiff hchart).flow.unstableSet
                (e n j).1 ∧
            (@Topology.CWComplex.map M _ (Set.univ : Set M) cw n j '' Metric.ball 0 1) ∩
                f ⁻¹' Set.Iic (f (e n j).1) =
              @Topology.CWComplex.map M _ (Set.univ : Set M) cw n j '' Metric.ball 0 1 :=
  exists_finite_cwComplex_unstableSet hf
    (TauCeti.isAdaptedPseudoGradient_neg_mgradient hf.contMDiff hchart) hms

/-- Under the hypotheses of Qin's theorem, `M` has finite CW homotopy type (`TauCeti.FiniteCWType`).
-/
@[megatheorem_corollary]
theorem finiteCWType_of_isMorseSmale
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {M : Type u} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
    [CompactSpace M] [T2Space M]
    {f : M → ℝ} (hf : TauCeti.IsMorse 𝓘(ℝ, E) f)
    {X : (x : M) → TangentSpace 𝓘(ℝ, E) x} (hX : TauCeti.IsAdaptedPseudoGradient f X)
    (hms : hX.IsMorseSmale) :
    TauCeti.FiniteCWType M := by
  obtain ⟨cw, hfin, _⟩ := exists_finite_cwComplex_unstableSet hf hX hms
  let _ : Topology.CWComplex (Set.univ : Set M) := cw
  let _ : Topology.RelCWComplex.Finite (Set.univ : Set M) := hfin
  have hUniv : TauCeti.FiniteCWType ↥(Set.univ : Set M) :=
    TauCeti.FiniteCWType.of_cwComplex (Set.univ : Set M)
  obtain ⟨Y, hTopY, hT2Y, C, hCW, hFinC, ⟨e⟩⟩ := hUniv.exists_homotopyEquiv
  exact ⟨⟨Y, hTopY, hT2Y, C, hCW, hFinC, ⟨(Homeomorph.Set.univ M).symm.toHomotopyEquiv.trans e⟩⟩⟩

/-- Under the hypotheses of Qin's theorem, `M` has CW homotopy type (`TauCeti.CWType`). -/
@[megatheorem_corollary]
theorem cwType_of_isMorseSmale
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {M : Type u} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
    [CompactSpace M] [T2Space M]
    {f : M → ℝ} (hf : TauCeti.IsMorse 𝓘(ℝ, E) f)
    {X : (x : M) → TangentSpace 𝓘(ℝ, E) x} (hX : TauCeti.IsAdaptedPseudoGradient f X)
    (hms : hX.IsMorseSmale) :
    TauCeti.CWType M :=
  (finiteCWType_of_isMorseSmale hf hX hms).toCWType

/-- Under the hypotheses of Qin's theorem, there exists a finite CW complex structure on `M`
whose open cells are the unstable manifolds `hX.flow.unstableSet p` and whose cellular homology
with coefficients in `R : A` is isomorphic in every degree `n` to the singular homology of `M`. -/
@[megatheorem_corollary]
theorem exists_cwComplex_unstableSet_cellularSingularHomologyIso
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {M : Type u} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
    [CompactSpace M] [T2Space M]
    {f : M → ℝ} (hf : TauCeti.IsMorse 𝓘(ℝ, E) f)
    {X : (x : M) → TangentSpace 𝓘(ℝ, E) x} (hX : TauCeti.IsAdaptedPseudoGradient f X)
    (hms : hX.IsMorseSmale)
    {A : Type w} [Category.{v} A] [HasCoproducts.{u} A] [Abelian A]
    [∀ (J : Type u), HasExactColimitsOfShape (Discrete J) A]
    (R : A) (n : ℕ) :
    ∃ (cw : Topology.CWComplex (Set.univ : Set M)),
      @Topology.RelCWComplex.Finite M _ (Set.univ : Set M) ∅
        (@Topology.CWComplex.instRelCWComplex M _ (Set.univ : Set M) cw) ∧
      (∃ (e : ∀ m : ℕ, @Topology.CWComplex.cell M _ (Set.univ : Set M) cw m ≃
          {p : M // p ∈ TauCeti.criticalPoints 𝓘(ℝ, E) f ∧
            TauCeti.manifoldMorseIndex 𝓘(ℝ, E) f p = m}),
        ∀ (m : ℕ) (j : @Topology.CWComplex.cell M _ (Set.univ : Set M) cw m),
          @Topology.CWComplex.map M _ (Set.univ : Set M) cw m j '' Metric.ball 0 1 =
              hX.flow.unstableSet (e m j).1 ∧
            (@Topology.CWComplex.map M _ (Set.univ : Set M) cw m j '' Metric.ball 0 1) ∩
                f ⁻¹' Set.Iic (f (e m j).1) =
              @Topology.CWComplex.map M _ (Set.univ : Set M) cw m j '' Metric.ball 0 1) ∧
      Nonempty
        (HomologicalComplex.homology (TauCeti.cellularChainComplex (Set.univ : Set M) R) n ≅
          ((singularHomologyFunctor A n).obj R).obj (TopCat.of M)) := by
  obtain ⟨cw, hfin, e, hopen⟩ := exists_finite_cwComplex_unstableSet hf hX hms
  let _ : Topology.CWComplex (Set.univ : Set M) := cw
  let _ : Topology.RelCWComplex.Finite (Set.univ : Set M) := hfin
  have hiso : CategoryTheory.IsIso
      (TopPair.singularHomologyMap
        (TauCeti.skeletonBasePairToComplex (Set.univ : Set M) (n + 1)) R n) :=
    TauCeti.isIso_singularHomologyMap_skeletonBasePairToComplex_succ_of_finiteDimensional
      (Set.univ : Set M) R n
  let _ := hiso
  exact ⟨cw, hfin, ⟨e, hopen⟩, ⟨TauCeti.cellularSingularHomologyIsoUniv R n⟩⟩

/-- Weak Morse inequalities derived from Qin's unstable-manifold CW decomposition: over any
division ring `k`, the `j`-th singular Betti number of `M` is at most the number of critical
points of `f` of Morse index `j`. -/
@[megatheorem_corollary]
theorem bettiNumber_le_criticalCount_of_isMorseSmale
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {M : Type u} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
    [CompactSpace M] [T2Space M]
    {f : M → ℝ} (hf : TauCeti.IsMorse 𝓘(ℝ, E) f)
    {X : (x : M) → TangentSpace 𝓘(ℝ, E) x} (hX : TauCeti.IsAdaptedPseudoGradient f X)
    (hms : hX.IsMorseSmale)
    (k : Type u) [DivisionRing k] (j : ℕ) :
    TauCeti.bettiNumber k M j ≤
      Nat.card {p : M // p ∈ TauCeti.criticalPoints 𝓘(ℝ, E) f ∧
        TauCeti.manifoldMorseIndex 𝓘(ℝ, E) f p = j} := by
  obtain ⟨cw, hfin, e, _⟩ := exists_finite_cwComplex_unstableSet hf hX hms
  let _ : Topology.CWComplex (Set.univ : Set M) := cw
  let _ : Topology.RelCWComplex.Finite (Set.univ : Set M) := hfin
  let N : ℕ := Module.finrank ℝ E
  have hfin_cell : ∀ i ≤ N, Finite (Topology.RelCWComplex.cell (Set.univ : Set M) i) :=
    fun i _ ↦ hfin.finite_cell i
  have hempty_cell :
      ∀ i : ℕ, N < i → IsEmpty (Topology.RelCWComplex.cell (Set.univ : Set M) i) := by
    intro i hi
    refine ⟨fun c ↦ ?_⟩
    have hle : TauCeti.manifoldMorseIndex 𝓘(ℝ, E) f (e i c).1 ≤ N :=
      TauCeti.manifoldMorseIndex_le_finrank
    have heq : TauCeti.manifoldMorseIndex 𝓘(ℝ, E) f (e i c).1 = i := (e i c).2.2
    omega
  have hcard :=
    TauCeti.natCard_cell_eq_bettiNumber_add_coeff_of_cwComplex (k := k) (Set.univ : Set M)
      hfin_cell hempty_cell j
  have hbetti : TauCeti.bettiNumber k ↥(Set.univ : Set M) j = TauCeti.bettiNumber k M j :=
    (Homeomorph.Set.univ M).toHomotopyEquiv.bettiNumber_eq k j
  have hcard_eq :
      Nat.card (Topology.RelCWComplex.cell (Set.univ : Set M) j) =
        Nat.card {p : M // p ∈ TauCeti.criticalPoints 𝓘(ℝ, E) f ∧
          TauCeti.manifoldMorseIndex 𝓘(ℝ, E) f p = j} :=
    Nat.card_congr (e j)
  rw [hbetti, hcard_eq] at hcard
  omega

private theorem alternatingSum_coeff_one_add_X_mul (P : Polynomial ℕ) (m : ℕ) :
    ∑ i ∈ Finset.range (m + 1),
        (-1 : ℤ) ^ (m - i) * (((1 + Polynomial.X) * P).coeff i : ℤ) =
      (P.coeff m : ℤ) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, Nat.sub_self, pow_zero, one_mul]
    have hcoeff : ∀ i ∈ Finset.range (m + 1),
        (-1 : ℤ) ^ (m + 1 - i) = -((-1 : ℤ) ^ (m - i)) := by
      intro i hi
      rw [Finset.mem_range] at hi
      have hsub : m + 1 - i = m - i + 1 := by omega
      rw [hsub, pow_succ, mul_neg_one]
    have hsum :
        ∑ i ∈ Finset.range (m + 1),
            (-1 : ℤ) ^ (m + 1 - i) * (((1 + Polynomial.X) * P).coeff i : ℤ) =
          -(P.coeff m : ℤ) := by
      rw [Finset.sum_congr rfl (fun i hi ↦ by rw [hcoeff i hi, neg_mul])]
      rw [Finset.sum_neg_distrib, ih]
    rw [hsum]
    have hlast : ((1 + Polynomial.X) * P).coeff (m + 1) = P.coeff (m + 1) + P.coeff m := by
      rw [add_mul, one_mul, Polynomial.coeff_add, Polynomial.coeff_X_mul]
    omega

/-- Strong Morse inequalities derived from Qin's unstable-manifold CW decomposition: over any
division ring `k` and any degree bound `m : ℕ`, the alternating partial sum of singular Betti
numbers is at most the alternating partial sum of critical-point counts. -/
@[megatheorem_corollary]
theorem strongMorseInequality_of_isMorseSmale
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {M : Type u} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
    [CompactSpace M] [T2Space M]
    {f : M → ℝ} (hf : TauCeti.IsMorse 𝓘(ℝ, E) f)
    {X : (x : M) → TangentSpace 𝓘(ℝ, E) x} (hX : TauCeti.IsAdaptedPseudoGradient f X)
    (hms : hX.IsMorseSmale)
    (k : Type u) [DivisionRing k] (m : ℕ) :
    ∑ i ∈ Finset.range (m + 1), (-1 : ℤ) ^ (m - i) * (TauCeti.bettiNumber k M i : ℤ) ≤
      ∑ i ∈ Finset.range (m + 1),
        (-1 : ℤ) ^ (m - i) *
          (Nat.card {p : M // p ∈ TauCeti.criticalPoints 𝓘(ℝ, E) f ∧
            TauCeti.manifoldMorseIndex 𝓘(ℝ, E) f p = i} : ℤ) := by
  obtain ⟨cw, hfin, e, _⟩ := exists_finite_cwComplex_unstableSet hf hX hms
  let _ : Topology.CWComplex (Set.univ : Set M) := cw
  let _ : Topology.RelCWComplex.Finite (Set.univ : Set M) := hfin
  let N : ℕ := Module.finrank ℝ E
  have hfin_cell : ∀ i ≤ N, Finite (Topology.RelCWComplex.cell (Set.univ : Set M) i) :=
    fun i _ ↦ hfin.finite_cell i
  have hempty_cell :
      ∀ i : ℕ, N < i → IsEmpty (Topology.RelCWComplex.cell (Set.univ : Set M) i) := by
    intro i hi
    refine ⟨fun c ↦ ?_⟩
    have hle : TauCeti.manifoldMorseIndex 𝓘(ℝ, E) f (e i c).1 ≤ N :=
      TauCeti.manifoldMorseIndex_le_finrank
    have heq : TauCeti.manifoldMorseIndex 𝓘(ℝ, E) f (e i c).1 = i := (e i c).2.2
    omega
  let P : Polynomial ℕ :=
    ∑ i ∈ Finset.range N,
      (Polynomial.monomial i)
        (Module.finrank k
          ↥(ModuleCat.Hom.hom
            ((TauCeti.cellularChainComplex (Set.univ : Set M) (ModuleCat.of k k)).d
              (i + 1) i)).range)
  have hterm : ∀ i : ℕ,
      (Nat.card {p : M // p ∈ TauCeti.criticalPoints 𝓘(ℝ, E) f ∧
          TauCeti.manifoldMorseIndex 𝓘(ℝ, E) f p = i} : ℤ) =
        (TauCeti.bettiNumber k M i : ℤ) + (((1 + Polynomial.X) * P).coeff i : ℤ) := by
    intro i
    have hcard :=
      TauCeti.natCard_cell_eq_bettiNumber_add_coeff_of_cwComplex (k := k) (Set.univ : Set M)
        hfin_cell hempty_cell i
    have hbetti : TauCeti.bettiNumber k ↥(Set.univ : Set M) i = TauCeti.bettiNumber k M i :=
      (Homeomorph.Set.univ M).toHomotopyEquiv.bettiNumber_eq k i
    have hcard_eq :
        Nat.card (Topology.RelCWComplex.cell (Set.univ : Set M) i) =
          Nat.card {p : M // p ∈ TauCeti.criticalPoints 𝓘(ℝ, E) f ∧
            TauCeti.manifoldMorseIndex 𝓘(ℝ, E) f p = i} :=
      Nat.card_congr (e i)
    rw [hbetti, hcard_eq] at hcard
    exact_mod_cast hcard
  have hsplit :
      ∑ i ∈ Finset.range (m + 1),
          (-1 : ℤ) ^ (m - i) *
            (Nat.card {p : M // p ∈ TauCeti.criticalPoints 𝓘(ℝ, E) f ∧
              TauCeti.manifoldMorseIndex 𝓘(ℝ, E) f p = i} : ℤ) =
        ∑ i ∈ Finset.range (m + 1), (-1 : ℤ) ^ (m - i) * (TauCeti.bettiNumber k M i : ℤ) +
          ∑ i ∈ Finset.range (m + 1),
            (-1 : ℤ) ^ (m - i) * (((1 + Polynomial.X) * P).coeff i : ℤ) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hterm i, mul_add]
  rw [hsplit, alternatingSum_coeff_one_add_X_mul P m]
  have hnonneg : (0 : ℤ) ≤ (P.coeff m : ℤ) := Int.natCast_nonneg _
  linarith

/-- Morse–Euler alternating-sum identity derived from Qin's unstable-manifold CW decomposition:
over any division ring `k`, the alternating sum of the singular Betti numbers of `M` equals the
alternating sum of the critical-point counts of `f` by Morse index. -/
@[megatheorem_corollary]
theorem alternatingSum_bettiNumber_eq_criticalCount_of_isMorseSmale
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {M : Type u} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
    [CompactSpace M] [T2Space M]
    {f : M → ℝ} (hf : TauCeti.IsMorse 𝓘(ℝ, E) f)
    {X : (x : M) → TangentSpace 𝓘(ℝ, E) x} (hX : TauCeti.IsAdaptedPseudoGradient f X)
    (hms : hX.IsMorseSmale)
    (k : Type u) [DivisionRing k] :
    ∑ i ∈ Finset.range (Module.finrank ℝ E + 1),
        (-1 : ℤ) ^ i * (TauCeti.bettiNumber k M i : ℤ) =
      ∑ i ∈ Finset.range (Module.finrank ℝ E + 1),
        (-1 : ℤ) ^ i *
          (Nat.card {p : M // p ∈ TauCeti.criticalPoints 𝓘(ℝ, E) f ∧
            TauCeti.manifoldMorseIndex 𝓘(ℝ, E) f p = i} : ℤ) := by
  let N : ℕ := Module.finrank ℝ E
  have hleN := strongMorseInequality_of_isMorseSmale hf hX hms k N
  have hleN1 := strongMorseInequality_of_isMorseSmale hf hX hms k (N + 1)
  have hzero_crit :
      Nat.card {p : M // p ∈ TauCeti.criticalPoints 𝓘(ℝ, E) f ∧
        TauCeti.manifoldMorseIndex 𝓘(ℝ, E) f p = N + 1} = 0 := by
    have : IsEmpty {p : M // p ∈ TauCeti.criticalPoints 𝓘(ℝ, E) f ∧
        TauCeti.manifoldMorseIndex 𝓘(ℝ, E) f p = N + 1} := by
      refine ⟨fun p ↦ ?_⟩
      have hle : TauCeti.manifoldMorseIndex 𝓘(ℝ, E) f p.1 ≤ N :=
        TauCeti.manifoldMorseIndex_le_finrank
      have heq : TauCeti.manifoldMorseIndex 𝓘(ℝ, E) f p.1 = N + 1 := p.2.2
      omega
    exact Nat.card_of_isEmpty
  have hzero_betti : TauCeti.bettiNumber k M (N + 1) = 0 := by
    have hle := bettiNumber_le_criticalCount_of_isMorseSmale hf hX hms k (N + 1)
    omega
  have hflip : ∀ {a : ℕ → ℤ} {m : ℕ},
      ∑ i ∈ Finset.range (m + 1), (-1 : ℤ) ^ (m - i) * a i =
        (-1 : ℤ) ^ m * ∑ i ∈ Finset.range (m + 1), (-1 : ℤ) ^ i * a i := by
    intro a m
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [Finset.mem_range] at hi
    rw [← mul_assoc]
    congr 1
    have hpow : (-1 : ℤ) ^ m * (-1 : ℤ) ^ i = (-1 : ℤ) ^ (m - i) := by
      have hm : m = (m - i) + i := by omega
      conv_lhs => rw [hm, pow_add]
      have hi2 : (-1 : ℤ) ^ i * (-1 : ℤ) ^ i = 1 := by
        rw [← mul_pow]
        simp
      rw [mul_assoc, hi2, mul_one]
    exact hpow.symm
  rw [Finset.sum_range_succ (n := N + 1), hzero_betti, Nat.cast_zero, mul_zero, add_zero] at hleN1
  rw [Finset.sum_range_succ (n := N + 1), hzero_crit, Nat.cast_zero, mul_zero, add_zero] at hleN1
  have hneg : ∀ {a : ℕ → ℤ},
      ∑ i ∈ Finset.range (N + 1), (-1 : ℤ) ^ (N + 1 - i) * a i =
        -(∑ i ∈ Finset.range (N + 1), (-1 : ℤ) ^ (N - i) * a i) := by
    intro a
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [Finset.mem_range] at hi
    have hsub : N + 1 - i = N - i + 1 := by omega
    rw [hsub, pow_succ, mul_neg_one, neg_mul]
  rw [hneg, hneg] at hleN1
  have heq_flip :
      ∑ i ∈ Finset.range (N + 1), (-1 : ℤ) ^ (N - i) * (TauCeti.bettiNumber k M i : ℤ) =
        ∑ i ∈ Finset.range (N + 1), (-1 : ℤ) ^ (N - i) *
          (Nat.card {p : M // p ∈ TauCeti.criticalPoints 𝓘(ℝ, E) f ∧
            TauCeti.manifoldMorseIndex 𝓘(ℝ, E) f p = i} : ℤ) := by
    linarith
  rw [hflip, hflip] at heq_flip
  have hunit : (-1 : ℤ) ^ N * (-1 : ℤ) ^ N = 1 := by
    rw [← mul_pow]
    simp
  have hmul := congrArg ((-1 : ℤ) ^ N * ·) heq_flip
  simpa only [← mul_assoc, hunit, one_mul] using hmul

/-- Euler characteristic formula derived from Qin's unstable-manifold CW decomposition:
`TauCeti.eulerChar M` equals the alternating sum of the critical-point counts of `f`. -/
@[megatheorem_corollary]
theorem eulerChar_eq_sum_range_criticalCount_of_isMorseSmale
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {M : Type u} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
    [CompactSpace M] [T2Space M]
    {f : M → ℝ} (hf : TauCeti.IsMorse 𝓘(ℝ, E) f)
    {X : (x : M) → TangentSpace 𝓘(ℝ, E) x} (hX : TauCeti.IsAdaptedPseudoGradient f X)
    (hms : hX.IsMorseSmale)
    [TauCeti.FiniteCWType M] :
    TauCeti.eulerChar M =
      ∑ i ∈ Finset.range (Module.finrank ℝ E + 1),
        (-1 : ℤ) ^ i *
          (Nat.card {p : M // p ∈ TauCeti.criticalPoints 𝓘(ℝ, E) f ∧
            TauCeti.manifoldMorseIndex 𝓘(ℝ, E) f p = i} : ℤ) := by
  obtain ⟨cw, hfin, e, _⟩ := exists_finite_cwComplex_unstableSet hf hX hms
  let _ : Topology.CWComplex (Set.univ : Set M) := cw
  let _ : Topology.RelCWComplex.Finite (Set.univ : Set M) := hfin
  have heul_eq : TauCeti.eulerChar M = TauCeti.eulerChar ↥(Set.univ : Set M) :=
    (Homeomorph.Set.univ M).symm.toHomotopyEquiv.eulerChar_eq
  have heul_cw : TauCeti.eulerChar ↥(Set.univ : Set M) =
      TauCeti.cwEulerChar (Set.univ : Set M) :=
    TauCeti.eulerChar_cwComplex (Set.univ : Set M)
  have hempty : ∀ i : ℕ, Module.finrank ℝ E + 1 ≤ i →
      IsEmpty (Topology.RelCWComplex.cell (Set.univ : Set M) i) := by
    intro i hi
    refine ⟨fun c ↦ ?_⟩
    have hle : TauCeti.manifoldMorseIndex 𝓘(ℝ, E) f (e i c).1 ≤ Module.finrank ℝ E :=
      TauCeti.manifoldMorseIndex_le_finrank
    have heq : TauCeti.manifoldMorseIndex 𝓘(ℝ, E) f (e i c).1 = i := (e i c).2.2
    omega
  have hsum := TauCeti.cwEulerChar_eq_sum_range (Set.univ : Set M) hempty
  rw [heul_eq, heul_cw, hsum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hcard_eq :
      Nat.card (Topology.RelCWComplex.cell (Set.univ : Set M) i) =
        Nat.card {p : M // p ∈ TauCeti.criticalPoints 𝓘(ℝ, E) f ∧
          TauCeti.manifoldMorseIndex 𝓘(ℝ, E) f p = i} :=
    Nat.card_congr (e i)
  rw [hcard_eq]

section UnconditionalBaseAndWitnesses

/-- On any manifold modelled on a zero-dimensional real vector space (`Subsingleton E`), the
topology of `M` is discrete. -/
private theorem discreteTopology_of_subsingleton_model {E : Type*} [TopologicalSpace E]
    [Subsingleton E] {M : Type u} [TopologicalSpace M] [ChartedSpace E M] :
    DiscreteTopology M := by
  rw [discreteTopology_iff_isOpen_singleton]
  intro x
  have hsub : ({x} : Set M) = (chartAt E x).source := by
    ext y
    simp only [Set.mem_singleton_iff]
    refine ⟨fun hy ↦ hy ▸ mem_chart_source E x, fun hy ↦ ?_⟩
    exact (chartAt E x).injOn hy (mem_chart_source E x) (Subsingleton.elim _ _)
  rw [hsub]
  exact (chartAt E x).open_source

/-- **Zero-dimensional base case** proved unconditionally under standard Lean axioms: when
`Module.finrank ℝ E = 0`, any compact Hausdorff smooth manifold `M` modelled on `E` (including
`M = ∅` and all finite discrete manifolds) admits an explicit finite `0`-dimensional CW complex
structure whose `0`-cells are the singleton unstable manifolds `{p}` at all points `p : M`. -/
theorem exists_finite_cwComplex_unstableSet_of_finrank_eq_zero
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (hdim : Module.finrank ℝ E = 0)
    {M : Type u} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
    [CompactSpace M] [T2Space M]
    {f : M → ℝ} {X : (x : M) → TangentSpace 𝓘(ℝ, E) x}
    (hX : TauCeti.IsAdaptedPseudoGradient f X) :
    ∃ (cw : Topology.CWComplex (Set.univ : Set M)),
      @Topology.RelCWComplex.Finite M _ (Set.univ : Set M) ∅
        (@Topology.CWComplex.instRelCWComplex M _ (Set.univ : Set M) cw) ∧
      ∃ (e : ∀ n : ℕ, @Topology.CWComplex.cell M _ (Set.univ : Set M) cw n ≃
          {p : M // p ∈ TauCeti.criticalPoints 𝓘(ℝ, E) f ∧
            TauCeti.manifoldMorseIndex 𝓘(ℝ, E) f p = n}),
        ∀ (n : ℕ) (j : @Topology.CWComplex.cell M _ (Set.univ : Set M) cw n),
          @Topology.CWComplex.map M _ (Set.univ : Set M) cw n j '' Metric.ball 0 1 =
              hX.flow.unstableSet (e n j).1 ∧
            (@Topology.CWComplex.map M _ (Set.univ : Set M) cw n j '' Metric.ball 0 1) ∩
                f ⁻¹' Set.Iic (f (e n j).1) =
              @Topology.CWComplex.map M _ (Set.univ : Set M) cw n j '' Metric.ball 0 1 := by
  have hsubE : Subsingleton E := (Module.finrank_zero_iff (R := ℝ) (M := E)).mp hdim
  let _ : Subsingleton E := hsubE
  have hdiscM : DiscreteTopology M := discreteTopology_of_subsingleton_model (E := E)
  let _ : DiscreteTopology M := hdiscM
  have hfinM : Finite M := finite_of_compact_of_discrete
  let _ : Finite M := hfinM
  let zeroCell (p : M) : PartialEquiv (Fin 0 → ℝ) M :=
    { toFun := fun _ ↦ p
      invFun := fun _ ↦ 0
      source := Set.univ
      target := {p}
      map_source' := fun _ _ ↦ rfl
      map_target' := fun _ _ ↦ trivial
      left_inv' := fun _ _ ↦ Subsingleton.elim _ _
      right_inv' := fun _ hy ↦ hy.symm }
  let cellTy : ℕ → Type u
    | 0 => M
    | _ + 1 => PEmpty
  let mapFn : (n : ℕ) → cellTy n → PartialEquiv (Fin n → ℝ) M
    | 0, p => zeroCell p
    | _ + 1, j => PEmpty.elim j
  have hball_zero : Metric.ball (0 : Fin 0 → ℝ) 1 = Set.univ := by
    ext x
    rw [Subsingleton.elim x 0]
    simp
  have hsphere_zero : Metric.sphere (0 : Fin 0 → ℝ) 1 = ∅ := by
    ext x
    rw [Subsingleton.elim x 0, Metric.mem_sphere, dist_self]
    norm_num
  let cw : Topology.CWComplex (Set.univ : Set M) :=
    Topology.CWComplex.mk cellTy mapFn
      (fun n j ↦ by
        cases n with
        | zero => exact hball_zero.symm
        | succ m => exact PEmpty.elim j)
      (fun n j ↦ by
        cases n with
        | zero => exact continuous_const.continuousOn
        | succ m => exact PEmpty.elim j)
      (fun n j ↦ by
        cases n with
        | zero => exact continuous_const.continuousOn
        | succ m => exact PEmpty.elim j)
      (by
        rintro ⟨n₁, j₁⟩ _ ⟨n₂, j₂⟩ _ hne
        cases n₁ with
        | succ m => exact PEmpty.elim j₁
        | zero =>
          cases n₂ with
          | succ m => exact PEmpty.elim j₂
          | zero =>
            have hj : j₁ ≠ j₂ := fun h ↦ hne (by subst h; rfl)
            simp only [mapFn, zeroCell, hball_zero, Set.image_univ, Set.range_const,
              Function.onFun, Set.disjoint_singleton]
            exact hj)
      (fun n j ↦ by
        cases n with
        | zero =>
          refine ⟨fun _ ↦ ∅, ?_⟩
          rw [hsphere_zero]
          exact Set.mapsTo_empty _ _
        | succ m => exact PEmpty.elim j)
      (fun A _ _ ↦ isClosed_discrete A)
      (by
        ext x
        simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
        refine ⟨0, x, 0, by simp [Metric.mem_closedBall], rfl⟩)
  let _ : Topology.CWComplex (Set.univ : Set M) := cw
  have hfin : Topology.RelCWComplex.Finite (Set.univ : Set M) :=
    { eventually_isEmpty_cell := by
        rw [Filter.eventually_atTop]
        refine ⟨1, fun n hn ↦ ?_⟩
        cases n with
        | zero => omega
        | succ m => exact ⟨fun j ↦ PEmpty.elim j⟩
      finite_cell := fun n ↦ by
        cases n with
        | zero => exact hfinM
        | succ m => exact inferInstanceAs (Finite PEmpty) }
  have hcrit : ∀ p : M, p ∈ TauCeti.criticalPoints 𝓘(ℝ, E) f := fun p ↦ by
    rw [TauCeti.criticalPoints_eq_univ_of_subsingleton]
    trivial
  have hind : ∀ p : M, TauCeti.manifoldMorseIndex 𝓘(ℝ, E) f p = 0 := fun p ↦ by
    have hle : TauCeti.manifoldMorseIndex 𝓘(ℝ, E) f p ≤ Module.finrank ℝ E :=
      TauCeti.manifoldMorseIndex_le_finrank
    omega
  have hunst : ∀ p : M, hX.flow.unstableSet p = {p} := fun p ↦ by
    ext y
    have hconst : ∀ t : ℝ, hX.flow t y = y := fun t ↦ by
      have hc : Continuous (fun s : ℝ ↦ hX.flow s y) := by fun_prop
      have h0 := isPreconnected_univ.constant hc.continuousOn (Set.mem_univ t) (Set.mem_univ 0)
      simpa [Flow.map_zero] using h0
    simp only [Flow.mem_unstableSet, Set.mem_singleton_iff]
    refine ⟨fun hlim ↦ ?_, fun hy ↦ ?_⟩
    · have hlim' : Tendsto (fun _ : ℝ ↦ y) atBot (𝓝 p) := by
        simpa [hconst] using hlim
      exact tendsto_const_nhds_iff.mp hlim'
    · subst hy
      simp [hconst]
  let e : ∀ n : ℕ, Topology.RelCWComplex.cell (Set.univ : Set M) n ≃
      {p : M // p ∈ TauCeti.criticalPoints 𝓘(ℝ, E) f ∧
        TauCeti.manifoldMorseIndex 𝓘(ℝ, E) f p = n} := fun n ↦
    match n with
    | 0 =>
      { toFun := fun p ↦ ⟨p, hcrit p, hind p⟩
        invFun := fun p ↦ p.1
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    | m + 1 =>
      { toFun := fun j ↦ PEmpty.elim j
        invFun := fun p ↦ by
          exfalso
          have := hind p.1
          have := p.2.2
          omega
        left_inv := fun j ↦ PEmpty.elim j
        right_inv := fun p ↦ by
          exfalso
          have := hind p.1
          have := p.2.2
          omega }
  refine ⟨cw, hfin, e, fun n j ↦ ?_⟩
  cases n with
  | zero =>
    have h1 : (@Topology.CWComplex.map M _ (Set.univ : Set M) cw 0 j '' Metric.ball 0 1) = {j} := by
      change (mapFn 0 j '' Metric.ball 0 1) = {j}
      simp [mapFn, zeroCell]
    have hej : (e 0 j).1 = j := rfl
    refine ⟨?_, ?_⟩
    · rw [h1, hej, hunst j]
    · rw [h1, hej]
      simp
  | succ m => exact PEmpty.elim j

/-- **Constructive `S^2` Morse–Smale non-vacuity witness** proved under standard Lean axioms: on
the unit 2-sphere `Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1` with height function
`TauCeti.sphereHeight v`, there exists an adapted pseudo-gradient vector field `X` satisfying both
`TauCeti.IsMorse` and `IsMorseSmale`, confirming that all hypotheses of Qin's theorem hold
simultaneously on a curved compact 2-manifold. -/
theorem exists_isMorseSmale_sphere_two :
    ∃ (v : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
      (X : (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) →
        TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) x)
      (hX : TauCeti.IsAdaptedPseudoGradient (TauCeti.sphereHeight v) X),
      TauCeti.IsMorse 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (TauCeti.sphereHeight v) ∧
        hX.IsMorseSmale := by
  let _ : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) := ⟨by simp⟩
  let v : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
    ⟨EuclideanSpace.single 0 1, by simp⟩
  have hf : TauCeti.IsMorse 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (TauCeti.sphereHeight v) :=
    TauCeti.isMorse_sphereHeight v
  obtain ⟨X, hX⟩ := hf.exists_isAdaptedPseudoGradient
  refine ⟨v, X, hX, hf, TauCeti.IsAdaptedPseudoGradient.IsMorseSmale.of_forall ?_⟩
  intro a b y ha hb hy
  have hca : a ∈ TauCeti.criticalPoints 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (TauCeti.sphereHeight v) :=
    TauCeti.mem_criticalPoints_iff_mfderiv_eq_zero.mpr ha
  have hcb : b ∈ TauCeti.criticalPoints 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (TauCeti.sphereHeight v) :=
    TauCeti.mem_criticalPoints_iff_mfderiv_eq_zero.mpr hb
  rw [TauCeti.criticalPoints_sphereHeight] at hca hcb
  have open_span_top :
      ∀ {s : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)} {z : _},
        IsOpen s → z ∈ s →
        Submodule.span ℝ (TauCeti.mtangentConeAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) s z) = ⊤ := by
    intro s z hs hzs
    rw [TauCeti.mtangentConeAt_def]
    have hnhds : s ∈ 𝓝 z := hs.mem_nhds hzs
    have hcont : ContinuousAt
        (extChartAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) z).symm
        (extChartAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) z z) :=
      continuousAt_extChartAt_symm (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))) z
    have hpre : ((extChartAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) z).symm ⁻¹' s ∩
        Set.range 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))) ∈
        𝓝 (extChartAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) z z) := by
      simpa [modelWithCornersSelf_coe, Set.range_id] using
        hcont.preimage_mem_nhds (by simpa using hnhds)
    have htc : tangentConeAt ℝ ((extChartAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) z).symm ⁻¹' s ∩
        Set.range 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)))
        (extChartAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) z z) = Set.univ :=
      tangentConeAt_of_mem_nhds hpre
    rw [htc]
    exact Submodule.span_univ
  rcases hca with rfl | rfl <;> rcases hcb with rfl | rfl
  · rw [hX.unstableSet_sphereHeight_self] at hy ⊢
    rw [open_span_top isClosed_singleton.isOpen_compl hy.1]
    simp
  · rw [hX.unstableSet_sphereHeight_self, hX.stableSet_sphereHeight_neg] at hy ⊢
    rw [open_span_top isClosed_singleton.isOpen_compl hy.1]
    simp
  · rw [hX.unstableSet_sphereHeight_neg, hX.stableSet_sphereHeight_self] at hy
    rcases hy with ⟨h1, h2⟩
    simp only [Set.mem_singleton_iff] at h1 h2
    have hv : v = -v := h2.symm.trans h1
    have h0 : (v : EuclideanSpace ℝ (Fin 3)) 0 = (-v : EuclideanSpace ℝ (Fin 3)) 0 :=
      congrArg (fun z : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦
        (z : EuclideanSpace ℝ (Fin 3)) 0) hv
    simp [v] at h0
    linarith
  · rw [hX.stableSet_sphereHeight_neg] at hy ⊢
    rw [open_span_top isClosed_singleton.isOpen_compl hy.2]
    simp

/-- **Sharpness counterexample 1 (compactness cannot be omitted)**: on non-compact `ℝ`, the
identity function `id : ℝ → ℝ` is smooth Morse with empty critical set, so no CW complex
structure on `Set.univ : Set ℝ` can have cells indexed by `criticalPoints 𝓘(ℝ, ℝ) id`. Proved
under standard Lean axioms. -/
theorem not_exists_finite_cwComplex_unstableSet_id_real :
    ¬ ∃ (cw : Topology.CWComplex (Set.univ : Set ℝ)),
      let _ := cw
      Nonempty (∀ n : ℕ, Topology.RelCWComplex.cell (Set.univ : Set ℝ) n ≃
        {p : ℝ // p ∈ TauCeti.criticalPoints 𝓘(ℝ, ℝ) (id : ℝ → ℝ) ∧
          TauCeti.manifoldMorseIndex 𝓘(ℝ, ℝ) (id : ℝ → ℝ) p = n}) := by
  rintro ⟨cw, ⟨e⟩⟩
  let _ : Topology.CWComplex (Set.univ : Set ℝ) := cw
  have hcrit : TauCeti.criticalPoints 𝓘(ℝ, ℝ) (id : ℝ → ℝ) = ∅ := by
    ext x
    rw [TauCeti.mem_criticalPoints_iff_fderiv_eq_zero, Set.mem_empty_iff_false, iff_false]
    intro hx
    have hx' : fderiv ℝ (fun y : ℝ ↦ y) x = 0 := hx
    rw [fderiv_fun_id] at hx'
    have h10 : (1 : ℝ) = 0 := by simpa using ContinuousLinearMap.ext_iff.mp hx' 1
    exact one_ne_zero h10
  have h0 : (0 : ℝ) ∈ (Set.univ : Set ℝ) := trivial
  have hunion := Topology.CWComplex.union' (C := (Set.univ : Set ℝ))
  rw [← hunion] at h0
  simp only [Set.mem_iUnion] at h0
  rcases h0 with ⟨n, j, -, -⟩
  exact hcrit.subset (e n j).2.1

/-- **Sharpness counterexample 2 (Morse nondegeneracy cannot be omitted)**: on the compact circle
`S^1`, the constant zero function has critical locus equal to all of `S^1`, which is infinite, so
the critical points cannot index the cells of a finite CW complex. Proved under standard Lean
axioms. -/
theorem not_finite_criticalPoints_const_circle :
    ¬ (TauCeti.criticalPoints 𝓘(ℝ, EuclideanSpace ℝ (Fin 1))
        (fun _ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ↦ (0 : ℝ))).Finite := by
  have huniv :
      TauCeti.criticalPoints 𝓘(ℝ, EuclideanSpace ℝ (Fin 1))
        (fun _ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ↦ (0 : ℝ)) = Set.univ := by
    ext x
    rw [TauCeti.mem_criticalPoints_iff_mfderiv_eq_zero, mfderiv_const]
    simp
  rw [huniv]
  intro hfin
  have hfinS : Finite (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
    Set.finite_univ_iff.mp hfin
  let _ : Finite (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) := hfinS
  have hinfS : Infinite (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) := by
    refine Infinite.of_injective (fun n : ℕ ↦
      (⟨WithLp.toLp 2 ![1 / ((n : ℝ) + 2), Real.sqrt (1 - (1 / ((n : ℝ) + 2)) ^ 2)], by
        rw [Metric.mem_sphere, dist_zero_right, EuclideanSpace.norm_eq]
        have hle : (1 / ((n : ℝ) + 2)) ^ 2 ≤ 1 := by
          rw [sq_le_one_iff_abs_le_one, abs_of_pos (by positivity), div_le_one (by positivity)]
          linarith
        simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
          Real.norm_eq_abs, sq_abs]
        rw [Real.sq_sqrt (sub_nonneg.mpr hle)]
        ring_nf
        norm_num⟩ :
        Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1)) fun n m hnm ↦ ?_
    have h0 : (1 / ((n : ℝ) + 2)) = (1 / ((m : ℝ) + 2)) := by
      simpa using congrArg (fun z : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ↦
        (z : EuclideanSpace ℝ (Fin 2)) 0) hnm
    have h1 : (n : ℝ) + 2 = (m : ℝ) + 2 := by
      field_simp at h0
      linarith
    exact Nat.cast_injective (add_right_cancel h1)
  let _ : Infinite (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) := hinfS
  exact not_finite (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1)

end UnconditionalBaseAndWitnesses

end PaperLib.MorseTheory
