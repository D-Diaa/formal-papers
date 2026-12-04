/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Topology.FixedPoint.Kakutani
public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Analysis.LocallyConvex.Basic
public import Mathlib.Topology.Compactness.Paracompact
public import Mathlib.Topology.Metrizable.Basic
public import Mathlib.Topology.Semicontinuity.Hemicontinuity

import PaperLib.Topology.FixedPoint.FanGlicksberg
import Mathlib.Topology.PartitionOfUnity
import TauCeti.Topology.Compactness.Paracompact

/-!
# Michael's Compact-Metrizable Selection, Wu's Fixed-Point Theorem, and Reich's Conjecture

This module develops lower-hemicontinuous convex-hull selection and fixed-point infrastructure in
locally convex real topological vector spaces, proved unconditionally under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`):

1. **Paracompactness and normality of convex hulls of compact sets**: for every compact subset
   $D \subseteq E$ of a real topological vector space $E$, $\mathrm{conv}(D)$ is $\sigma$-compact,
   and its subspace is therefore Lindelöf, paracompact, and normal.
2. **Lower hemicontinuity permanence**: `LowerHemicontinuous` and `LowerHemicontinuousOn` are
   preserved under pointwise topological closure and pointwise real convex hull.
3. **Michael's continuous selection theorem into compact metrizable subsets**: any lower
   hemicontinuous correspondence from a paracompact Hausdorff space $Z$ (or a paracompact Hausdorff
   subset $K \subseteq Z$) with nonempty closed convex values contained in a compact metrizable
   subset $D_0 \subseteq E$ of a locally convex real topological vector space $E$ admits a
   continuous selection.
4. **Xian Wu's collective fixed-point theorem (1997)**: on an arbitrary product
   $X = \prod_{i \in I} X_i$ of convex subsets of Hausdorff locally convex real topological vector
   spaces with nonempty compact metrizable subsets $D_i \subseteq X_i$, lower hemicontinuous
   correspondences $S_i$ and correspondences $T_i$ with
   $\overline{\mathrm{conv}}(S_i(x)) \subseteq T_i(x) \subseteq D_i$ admit a collective fixed point
   $\bar{x} \in \prod_{i \in I} D_i$ satisfying $\bar{x}_i \in T_i(\bar{x})$ for all $i \in I$.
5. **Reich's 1976 lower semicontinuous fixed-point conjecture**: states
   `ReichLSCFixedPointConjecture` as a `Prop`, proves the metrizable case unconditionally via
   Michael selection and Tychonoff's theorem, and provides a non-compact positive Wu witness on
   $\mathbb{R}$ together with a sharpness counterexample on $\{-1, 1\} \subseteq \mathbb{R}$.

## Main definitions

- `ReichLSCFixedPointConjecture`: Reich's 1976 lower semicontinuous fixed-point conjecture for
  nonempty compact convex subsets of Hausdorff locally convex real topological vector spaces.
- `wuPositiveWitnessS`, `wuPositiveWitnessT`: non-compact two-point correspondence on $\mathbb{R}$
  and its closed convex hull.
- `wuSharpnessWitnessS`: lower hemicontinuous correspondence in $\{-1, 1\}$ without a fixed point,
  showing necessity of the closed-convex-hull hypothesis.

## Main results

- `isSigmaCompact_convexHull_of_isCompact`, `paracompactSpace_subtype_convexHull_of_isCompact`,
  `normalSpace_subtype_convexHull_of_isCompact`: $\sigma$-compactness, paracompactness, and
  normality of convex hulls of compact sets in real topological vector spaces.
- `LowerHemicontinuousOn.closure`, `LowerHemicontinuous.closure`,
  `LowerHemicontinuousOn.convexHull`, `LowerHemicontinuous.convexHull`: stability of lower
  hemicontinuity under closure and convex hull.
- `exists_continuous_approx_selection_of_paracompactSpace`,
  `exists_continuous_selection_of_lowerHemicontinuous_isCompact_metrizable`,
  `exists_continuousOn_selection_of_lowerHemicontinuousOn_isCompact_metrizable`: Michael's
  approximate and exact continuous selection theorems into compact metrizable convex-hull targets.
- `exists_isFixedPt_of_continuousOn_mapsTo_isCompact`,
  `metrizableSpace_component_of_metrizableSpace_pi`,
  `exists_forall_mem_of_lowerHemicontinuousOn_isCompact_metrizable`: compact-range Tychonoff
  fixed-point lemma, product-to-factor metrizability transfer, and Wu's collective fixed-point
  theorem.
- `reichLSCFixedPointConjecture_def`, `reichLSCFixedPointConjecture_iff`,
  `exists_isKakutaniFixedPtOn_of_lowerHemicontinuousOn_isCompact_metrizable`,
  `exists_wuPositiveWitness_fixedPt`, `not_exists_wuSharpnessWitness_fixedPt`: Reich's 1976
  conjecture characterization, unconditional metrizable theorem, and non-compact positive and
  sharpness witnesses.

## References

- E. Michael, *Continuous Selections. I*, Ann. of Math. **63** (1956), 361–382,
  `doi:10.2307/1969615`.
- S. Reich, *The fixed point property for non-expansive mappings*, Amer. Math. Monthly **83**
  (1976), 266–268, `doi:10.1080/00029890.1976.11994096`.
- S. Park, *Some remarks on fixed points of lower semicontinuous multifunctions*, J. Math. Anal.
  Appl. **175** (1993), 431–439, `doi:10.1006/jmaa.1993.1126`.
- X. Wu, *A new fixed point theorem and its applications*, Proc. Amer. Math. Soc. **125** (1997),
  1779–1783, `doi:10.1090/s0002-9939-97-03903-8`.
- A. Granas and J. Dugundji, *Fixed Point Theory*, Springer Monographs in Mathematics, Springer,
  2003, ISBN 978-1-4419-1805-5, `doi:10.1007/978-0-387-21593-8`.
- D. Azé and J.-N. Corvellec, *A contribution to Reich's conjecture*, Vietnam J. Math. **47**
  (2019), 533–545, `doi:10.1007/s10013-019-00334-w`.
- N. Bourbaki, *Topological Vector Spaces, Chapters 1–5*, Springer-Verlag, Berlin, 1987,
  ISBN 3-540-13627-4, `doi:10.1007/978-3-642-61715-7`, MR910295.
- R. Engelking, *General Topology*, 2nd ed., Heldermann Verlag, Berlin, 1989, ISBN 3-88538-006-4,
  MR1039321, Zbl 0684.54001.

## Tags

Michael selection, lower hemicontinuous, paracompact, Xian Wu fixed point, Reich conjecture
-/

public section

section ConvexHullParacompactness

open Filter Topology

/-- Let $E$ be a real topological vector space with continuous addition and scalar multiplication,
and let $D \subseteq E$ be a compact subset. Then $\mathrm{conv}(D)$ is $\sigma$-compact in
$E$. -/
theorem isSigmaCompact_convexHull_of_isCompact {E : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] [ContinuousAdd E] [ContinuousSMul ℝ E] {D : Set E}
    (hD : IsCompact D) :
    IsSigmaCompact (convexHull ℝ D) := by
  rcases D.eq_empty_or_nonempty with rfl | _
  · simp [isSigmaCompact_empty]
  · have : CompactSpace D := isCompact_iff_compactSpace.mp hD
    let φ (n : ℕ) : kkmSimplex (Fin (n + 1)) × (Fin (n + 1) → D) → E :=
      fun p ↦ ∑ k : Fin (n + 1), p.1.1 k • (p.2 k : E)
    have hφ_cont (n : ℕ) : Continuous (φ n) := by
      refine continuous_finsetSum _ fun k _ ↦ ?_
      exact ((continuous_apply k).comp (continuous_subtype_val.comp continuous_fst)).smul
        (continuous_subtype_val.comp ((continuous_apply k).comp continuous_snd))
    have h_cpt (n : ℕ) : IsCompact (Set.range (φ n)) := by
      have : CompactSpace (kkmSimplex (Fin (n + 1))) :=
        isCompact_iff_compactSpace.mp (isCompact_kkmSimplex (Fin (n + 1)))
      exact isCompact_range (hφ_cont n)
    have h_eq : ⋃ n : ℕ, Set.range (φ n) = convexHull ℝ D := by
      apply Set.Subset.antisymm
      · refine Set.iUnion_subset fun n ↦ Set.range_subset_iff.mpr fun p ↦ ?_
        have hp := mem_kkmSimplex_iff.mp p.1.2
        exact (convex_convexHull ℝ D).sum_mem (fun k _ ↦ hp.1 k) hp.2
          fun k _ ↦ subset_convexHull ℝ D (p.2 k).2
      · intro x hx
        rw [mem_convexHull_iff_exists_fintype] at hx
        obtain ⟨ι, _, w, z, hw_nn, hw_sum, hzD, rfl⟩ := hx
        have hι_ne : Nonempty ι := by
          by_contra hempty
          have := not_nonempty_iff.mp hempty
          simp at hw_sum
        have hcard_pos : 0 < Fintype.card ι := Fintype.card_pos
        let n : ℕ := Fintype.card ι - 1
        have hcard_eq : Fintype.card ι = n + 1 := (Nat.succ_pred_eq_of_pos hcard_pos).symm
        let e : ι ≃ Fin (n + 1) := Fintype.equivFinOfCardEq hcard_eq
        let w' : Fin (n + 1) → ℝ := fun k ↦ w (e.symm k)
        have hw'_mem : w' ∈ kkmSimplex (Fin (n + 1)) := by
          rw [mem_kkmSimplex_iff]
          refine ⟨fun k ↦ hw_nn (e.symm k), ?_⟩
          rw [← hw_sum]
          exact Equiv.sum_comp e.symm w
        let z' : Fin (n + 1) → D := fun k ↦ ⟨z (e.symm k), hzD (e.symm k)⟩
        refine Set.mem_iUnion.mpr ⟨n, ⟨⟨w', hw'_mem⟩, z'⟩, ?_⟩
        simpa [φ, w', z'] using Equiv.sum_comp e.symm (fun i ↦ w i • z i)
    rw [← h_eq]
    exact isSigmaCompact_iUnion_of_isCompact (fun n ↦ Set.range (φ n)) h_cpt

/-- Let $E$ be a real topological vector space and $D \subseteq E$ be a compact subset. Then the
subspace $\mathrm{conv}(D)$ is paracompact. -/
theorem paracompactSpace_subtype_convexHull_of_isCompact {E : Type*} [AddCommGroup E]
    [Module ℝ E] [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul ℝ E]
    {D : Set E} (hD : IsCompact D) :
    ParacompactSpace (convexHull ℝ D) := by
  have : SigmaCompactSpace (convexHull ℝ D) :=
    isSigmaCompact_iff_sigmaCompactSpace.mp (isSigmaCompact_convexHull_of_isCompact hD)
  exact TauCeti.paracompactSpace_of_regularSpace_lindelofSpace

/-- Let $E$ be a real topological vector space and $D \subseteq E$ be a compact subset. Then the
subspace $\mathrm{conv}(D)$ is normal. -/
theorem normalSpace_subtype_convexHull_of_isCompact {E : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] {D : Set E}
    (hD : IsCompact D) :
    NormalSpace (convexHull ℝ D) := by
  have : ParacompactSpace (convexHull ℝ D) :=
    paracompactSpace_subtype_convexHull_of_isCompact hD
  exact NormalSpace.of_paracompactSpace_r1Space

end ConvexHullParacompactness

section LowerHemicontinuityStability

open Filter Topology

/-- If $S : Z \to \mathcal{P}(Y)$ is lower hemicontinuous on $K \subseteq Z$, then its pointwise
closure $z \mapsto \overline{S(z)}$ is also lower hemicontinuous on $K$. -/
theorem LowerHemicontinuousOn.closure {Z Y : Type*} [TopologicalSpace Z] [TopologicalSpace Y]
    {K : Set Z} {S : Z → Set Y} (hS : LowerHemicontinuousOn S K) :
    LowerHemicontinuousOn (fun z ↦ closure (S z)) K := by
  rw [lowerHemicontinuousOn_iff] at hS ⊢
  intro z hz
  rw [lowerHemicontinuousWithinAt_iff]
  intro U hU ⟨y, hy_clos, hyU⟩
  obtain ⟨y₀, hy₀U, hy₀S⟩ := mem_closure_iff.mp hy_clos U hU hyU
  have hS_ev := lowerHemicontinuousWithinAt_iff.mp (hS z hz) U hU ⟨y₀, hy₀S, hy₀U⟩
  exact hS_ev.mono fun z' ⟨w, hwS, hwU⟩ ↦ ⟨w, subset_closure hwS, hwU⟩

/-- If $S : Z \to \mathcal{P}(Y)$ is lower hemicontinuous, then its pointwise closure
$z \mapsto \overline{S(z)}$ is also lower hemicontinuous. -/
theorem LowerHemicontinuous.closure {Z Y : Type*} [TopologicalSpace Z] [TopologicalSpace Y]
    {S : Z → Set Y} (hS : LowerHemicontinuous S) :
    LowerHemicontinuous (fun z ↦ closure (S z)) := by
  rw [← lowerHemicontinuousOn_univ_iff] at hS ⊢
  exact hS.closure

/-- If $S : Z \to \mathcal{P}(E)$ is lower hemicontinuous on $K \subseteq Z$ with values in a
topological real module $E$, then its pointwise real convex hull $z \mapsto \mathrm{conv}(S(z))$
is also lower hemicontinuous on $K$. -/
theorem LowerHemicontinuousOn.convexHull {Z E : Type*} [TopologicalSpace Z] [AddCommGroup E]
    [Module ℝ E] [TopologicalSpace E] [ContinuousAdd E] [ContinuousSMul ℝ E]
    {K : Set Z} {S : Z → Set E} (hS : LowerHemicontinuousOn S K) :
    LowerHemicontinuousOn (fun z ↦ convexHull ℝ (S z)) K := by
  classical
  rw [lowerHemicontinuousOn_iff] at hS ⊢
  intro z hz
  rw [lowerHemicontinuousWithinAt_iff]
  intro U hU ⟨y, hy_conv, hyU⟩
  rw [mem_convexHull_iff_exists_fintype] at hy_conv
  obtain ⟨ι, _, w, v, hw_nn, hw_sum, hvS, rfl⟩ := hy_conv
  let L : (ι → E) → E := fun u ↦ ∑ i, w i • u i
  have hL_cont : Continuous L :=
    continuous_finsetSum _ fun i _ ↦ continuous_const.smul (continuous_apply i)
  have hL_open : IsOpen (L ⁻¹' U) := hU.preimage hL_cont
  rcases isOpen_pi_iff.mp hL_open v hyU with ⟨I, V, hV, hV_sub⟩
  let V' : ι → Set E := fun i ↦ if i ∈ I then V i else Set.univ
  have hV'_open (i : ι) : IsOpen (V' i) := by
    by_cases hi : i ∈ I
    · simpa [V', hi] using (hV i hi).1
    · simp [V', hi]
  have hvV' (i : ι) : v i ∈ V' i := by
    by_cases hi : i ∈ I
    · simpa [V', hi] using (hV i hi).2
    · simp [V', hi]
  have hS_each : ∀ i : ι, ∀ᶠ z' in 𝓝[K] z, (S z' ∩ V' i).Nonempty := fun i ↦
    lowerHemicontinuousWithinAt_iff.mp (hS z hz) (V' i) (hV'_open i)
      ⟨v i, hvS i, hvV' i⟩
  refine (Filter.eventually_all.mpr hS_each).mono fun z' hz' ↦ ?_
  choose u huS huV' using hz'
  refine ⟨L u, ?_, hV_sub fun i hi ↦ ?_⟩
  · exact (convex_convexHull ℝ (S z')).sum_mem (fun i _ ↦ hw_nn i) hw_sum
      fun i _ ↦ subset_convexHull ℝ (S z') (huS i)
  · have hmem : u i ∈ V' i := huV' i
    have hiI : i ∈ I := hi
    simpa [V', hiI] using hmem

/-- If $S : Z \to \mathcal{P}(E)$ is lower hemicontinuous with values in a topological real module
$E$, then its pointwise real convex hull $z \mapsto \mathrm{conv}(S(z))$ is also lower
hemicontinuous. -/
theorem LowerHemicontinuous.convexHull {Z E : Type*} [TopologicalSpace Z] [AddCommGroup E]
    [Module ℝ E] [TopologicalSpace E] [ContinuousAdd E] [ContinuousSMul ℝ E]
    {S : Z → Set E} (hS : LowerHemicontinuous S) :
    LowerHemicontinuous (fun z ↦ convexHull ℝ (S z)) := by
  rw [← lowerHemicontinuousOn_univ_iff] at hS ⊢
  exact hS.convexHull

end LowerHemicontinuityStability

section MichaelSelection

open Filter Topology
open scoped Pointwise

/-- Approximate continuous selection theorem on paracompact Hausdorff spaces: if $Z$ is
paracompact Hausdorff, $E$ is a real topological vector space, $\Psi : Z \to \mathcal{P}(E)$ is
lower hemicontinuous with nonempty convex values, and $V \subseteq E$ is an open convex
neighborhood of $0$, then there exists a continuous map $f : Z \to E$ such that for every
$z \in Z$, $\Psi(z) \cap (f(z) + V) \ne \emptyset$ (equivalently, $\exists w \in \Psi(z)$ with
$w - f(z) \in V$). -/
theorem exists_continuous_approx_selection_of_paracompactSpace {Z E : Type*} [TopologicalSpace Z]
    [T2Space Z] [ParacompactSpace Z] [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] {Ψ : Z → Set E}
    (hΨ_lhc : LowerHemicontinuous Ψ) (hΨ_ne : ∀ z, (Ψ z).Nonempty)
    (hΨ_conv : ∀ z, Convex ℝ (Ψ z)) {V : Set E} (hV_open : IsOpen V) (hV_conv : Convex ℝ V)
    (h0V : (0 : E) ∈ V) :
    ∃ f : Z → E, Continuous f ∧ ∀ z, ∃ w ∈ Ψ z, w - f z ∈ V := by
  let O : E → Set Z := fun y ↦ {z : Z | (Ψ z ∩ {w : E | w - y ∈ V}).Nonempty}
  have hO_open : ∀ y : E, IsOpen (O y) := fun y ↦
    lowerHemicontinuous_iff_isOpen_inter_nonempty.mp hΨ_lhc _
      (hV_open.preimage (continuous_id.sub continuous_const))
  have hO_cov : Set.univ ⊆ ⋃ y : E, O y := by
    intro z _
    obtain ⟨w, hw⟩ := hΨ_ne z
    exact Set.mem_iUnion.mpr ⟨w, w, hw, by simpa using h0V⟩
  have : NormalSpace Z := NormalSpace.of_paracompactSpace_r1Space
  obtain ⟨ρ, hρ_sub⟩ := PartitionOfUnity.exists_isSubordinate isClosed_univ O hO_open hO_cov
  let f : Z → E := fun z ↦ ∑ᶠ y : E, ρ y z • y
  have hf_cont : Continuous f := ρ.continuous_finsum_smul fun _ _ _ ↦ continuousAt_const
  refine ⟨f, hf_cont, fun z ↦ ?_⟩
  let I : Finset E := ρ.finsupport z
  have hI_mem : ∀ y ∈ I, ∃ w ∈ Ψ z, w - y ∈ V := by
    intro y hy
    have hsupp : z ∈ Function.support (ρ y) := (ρ.mem_finsupport z).mp hy
    exact hρ_sub y (subset_tsupport _ hsupp)
  choose w hwΨ hwV using fun y : I ↦ hI_mem y.1 y.2
  let wBar : E := ∑ y ∈ I.attach, ρ y.1 z • w y
  have hwBar_Ψ : wBar ∈ Ψ z := by
    refine (hΨ_conv z).sum_mem (fun y _ ↦ ρ.nonneg y.1 z) ?_ fun y _ ↦ hwΨ y
    rw [Finset.sum_attach I fun y ↦ ρ y z]
    exact ρ.sum_finsupport (Set.mem_univ z)
  have hf_eq : f z = ∑ y ∈ I.attach, ρ y.1 z • y.1 := by
    change (∑ᶠ y : E, ρ y z • y) = _
    rw [← ρ.sum_finsupport_smul_eq_finsum (fun y _ ↦ y)]
    exact (Finset.sum_attach I fun y ↦ ρ y z • y).symm
  have hdiff : wBar - f z = ∑ y ∈ I.attach, ρ y.1 z • (w y - y.1) := by
    rw [hf_eq, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [smul_sub]
  refine ⟨wBar, hwBar_Ψ, ?_⟩
  rw [hdiff]
  refine hV_conv.sum_mem (fun y _ ↦ ρ.nonneg y.1 z) ?_ fun y _ ↦ hwV y
  rw [Finset.sum_attach I fun y ↦ ρ y z]
  exact ρ.sum_finsupport (Set.mem_univ z)

private lemma exists_convex_open_symm_closure_dist_lt {E : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul ℝ E]
    [LocallyConvexSpace ℝ E] {D₀ : Set E} (hD₀_cpt : IsCompact D₀)
    [TopologicalSpace.MetrizableSpace D₀] {ε : ℝ} (hε : 0 < ε) :
    let _ : MetricSpace D₀ := TopologicalSpace.metrizableSpaceMetric D₀
    ∃ U : Set E, IsOpen U ∧ (0 : E) ∈ U ∧ Convex ℝ U ∧ (∀ u ∈ U, -u ∈ U) ∧
      ∀ u v : D₀, (u : E) - (v : E) ∈ closure U → dist u v < ε := by
  let _ : MetricSpace D₀ := TopologicalSpace.metrizableSpaceMetric D₀
  let W : Set (D₀ × D₀) := {p : D₀ × D₀ | dist p.1 p.2 < ε}
  have hW_open : IsOpen W := by
    convert isOpen_lt continuous_dist continuous_const
  have hO : ∀ u : D₀, ∃ O : Set E, IsOpen O ∧ (u : E) ∈ O ∧
      ∀ v₁ v₂ : D₀, (v₁ : E) ∈ O → (v₂ : E) ∈ O → dist v₁ v₂ < ε := by
    intro u
    have huu : (u, u) ∈ W := by simp [W, hε]
    rcases isOpen_prod_iff.mp hW_open u u huu with ⟨A, B, hA, hB, huA, huB, hAB⟩
    have hAB_open : IsOpen (A ∩ B) := hA.inter hB
    rcases isOpen_induced_iff.mp hAB_open with ⟨O, hO_open, hO_eq⟩
    have huO : (u : E) ∈ O := by
      have hu_mem : u ∈ A ∩ B := ⟨huA, huB⟩
      rwa [← hO_eq] at hu_mem
    refine ⟨O, hO_open, huO, fun v₁ v₂ hv₁ hv₂ ↦ ?_⟩
    have hv₁' : v₁ ∈ A ∩ B := by rw [← hO_eq]; exact hv₁
    have hv₂' : v₂ ∈ A ∩ B := by rw [← hO_eq]; exact hv₂
    exact hAB (Set.mk_mem_prod hv₁'.1 hv₂'.2)
  choose O hO_open huO hO_dist using hO
  have hV_each : ∀ u : D₀, ∃ V : Set E, IsOpen V ∧ (0 : E) ∈ V ∧
      ∀ a b : E, a ∈ V → b ∈ V → (u : E) + a + b ∈ O u := by
    intro u
    have hcont : Continuous (fun p : E × E ↦ (u : E) + p.1 + p.2) :=
      (continuous_const.add continuous_fst).add continuous_snd
    have hmem : (fun p : E × E ↦ (u : E) + p.1 + p.2) ⁻¹' O u ∈ 𝓝 ((0 : E), (0 : E)) :=
      ((hO_open u).preimage hcont).mem_nhds (by simpa using huO u)
    rcases mem_nhds_prod_iff.mp hmem with ⟨V₁, hV₁, V₂, hV₂, hprod⟩
    rcases mem_nhds_iff.mp (Filter.inter_mem hV₁ hV₂) with ⟨V, hV_sub, hV_open, h0V⟩
    exact ⟨V, hV_open, h0V, fun a b ha hb ↦ hprod (Set.mk_mem_prod (hV_sub ha).1 (hV_sub hb).2)⟩
  choose V hV_open h0V hV_add using hV_each
  have hcover : ∀ x ∈ D₀, {y : E | ∃ u : D₀, (u : E) = x ∧ y - (u : E) ∈ V u} ∈ 𝓝 x := by
    intro x hx
    let u : D₀ := ⟨x, hx⟩
    refine Filter.mem_of_superset
      (((hV_open u).preimage (continuous_id.sub continuous_const)).mem_nhds
        (show x - (u : E) ∈ V u by simpa [u] using h0V u)) fun y hy ↦ ⟨u, rfl, hy⟩
  obtain ⟨t, _, ht_cov⟩ := hD₀_cpt.elim_nhds_subcover _ hcover
  let V₀ : Set E := ⋂ x ∈ t, ⋂ (hx : x ∈ D₀), V ⟨x, hx⟩
  have hV₀_nhds : V₀ ∈ 𝓝 (0 : E) := by
    refine (Filter.biInter_finset_mem t).mpr fun x _ ↦ ?_
    by_cases hx : x ∈ D₀
    · simp only [Set.iInter_true, hx]
      exact (hV_open ⟨x, hx⟩).mem_nhds (h0V ⟨x, hx⟩)
    · simp [hx]
  obtain ⟨U, hU_open, h0U, hU_conv, hU_symm, hU_clos⟩ :=
    exists_convex_open_symm_closure_subset hV₀_nhds
  refine ⟨U, hU_open, h0U, hU_conv, hU_symm, fun u v huv ↦ ?_⟩
  rcases Set.mem_iUnion₂.mp (ht_cov v.2) with ⟨x, hxt, w, rfl, hvw⟩
  have hU_Vw : closure U ⊆ V w := by
    refine hU_clos.trans ?_
    exact (Set.biInter_subset_of_mem hxt).trans (Set.iInter_subset _ w.2)
  have huv_Vw : (u : E) - (v : E) ∈ V w := hU_Vw huv
  have hu_Ow : (u : E) ∈ O w := by
    have heq : (u : E) = (w : E) + ((v : E) - (w : E)) + ((u : E) - (v : E)) := by abel
    rw [heq]
    exact hV_add w _ _ hvw huv_Vw
  have hv_Ow : (v : E) ∈ O w := by
    have heq : (v : E) = (w : E) + ((v : E) - (w : E)) + 0 := by abel
    rw [heq]
    exact hV_add w _ _ hvw (h0V w)
  exact hO_dist w u v hu_Ow hv_Ow

private lemma exists_seq_convex_open_symm_nhds_zero {E : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul ℝ E]
    [LocallyConvexSpace ℝ E] {D₀ : Set E} (hD₀_cpt : IsCompact D₀)
    [TopologicalSpace.MetrizableSpace D₀] :
    let _ : MetricSpace D₀ := TopologicalSpace.metrizableSpaceMetric D₀
    ∃ U : ℕ → Set E,
      (∀ n, IsOpen (U n)) ∧
      (∀ n, (0 : E) ∈ U n) ∧
      (∀ n, Convex ℝ (U n)) ∧
      (∀ n, ∀ u ∈ U n, -u ∈ U n) ∧
      (∀ n, closure (U (n + 1)) + closure (U (n + 1)) + closure (U (n + 1)) ⊆ U n) ∧
      (∀ n, ∀ u v : D₀, (u : E) - (v : E) ∈ closure (U n) → dist u v < 1 / ((n : ℝ) + 1)) := by
  let _ : MetricSpace D₀ := TopologicalSpace.metrizableSpaceMetric D₀
  let P (n : ℕ) (S : Set E) : Prop :=
    IsOpen S ∧ (0 : E) ∈ S ∧ Convex ℝ S ∧ (∀ u ∈ S, -u ∈ S) ∧
      ∀ u v : D₀, (u : E) - (v : E) ∈ closure S → dist u v < 1 / ((n : ℝ) + 1)
  have h0 : ∃ S : Set E, P 0 S := by
    obtain ⟨U, hU1, hU2, hU3, hU4, hU5⟩ :=
      exists_convex_open_symm_closure_dist_lt hD₀_cpt (ε := 1) one_pos
    exact ⟨U, hU1, hU2, hU3, hU4, fun u v huv ↦ by simpa using hU5 u v huv⟩
  have hstep : ∀ n S, P n S →
      ∃ S' : Set E, P (n + 1) S' ∧ closure S' + closure S' + closure S' ⊆ S := by
    intro n S hS
    have hε : (0 : ℝ) < 1 / (((n + 1 : ℕ) : ℝ) + 1) := by positivity
    obtain ⟨V₁, hV₁_open, h0V₁, _, _, hV₁_dist⟩ :=
      exists_convex_open_symm_closure_dist_lt hD₀_cpt hε
    have hcont3 : Continuous (fun p : E × E × E ↦ p.1 + p.2.1 + p.2.2) :=
      (continuous_fst.add (continuous_fst.comp continuous_snd)).add
        (continuous_snd.comp continuous_snd)
    have hmem3 : (fun p : E × E × E ↦ p.1 + p.2.1 + p.2.2) ⁻¹' S ∈
        𝓝 ((0 : E), ((0 : E), (0 : E))) :=
      (hS.1.preimage hcont3).mem_nhds (by simpa using hS.2.1)
    rcases mem_nhds_prod_iff.mp hmem3 with ⟨A, hA, BC, hBC, hprodA⟩
    rcases mem_nhds_prod_iff.mp hBC with ⟨B, hB, C, hC, hprodBC⟩
    let V₂ : Set E := A ∩ (B ∩ C)
    have hV_nhds : V₁ ∩ V₂ ∈ 𝓝 (0 : E) :=
      Filter.inter_mem (hV₁_open.mem_nhds h0V₁)
        (Filter.inter_mem hA (Filter.inter_mem hB hC))
    obtain ⟨S', hS'_open, h0S', hS'_conv, hS'_symm, hS'_clos⟩ :=
      exists_convex_open_symm_closure_subset hV_nhds
    refine ⟨S', ⟨hS'_open, h0S', hS'_conv, hS'_symm, fun u v huv ↦ ?_⟩, ?_⟩
    · exact hV₁_dist u v (subset_closure (hS'_clos huv).1)
    · rintro _ ⟨_, ⟨a, ha, b, hb, rfl⟩, c, hc, rfl⟩
      have ha' : a ∈ A := (hS'_clos ha).2.1
      have hb' : b ∈ B := (hS'_clos hb).2.2.1
      have hc' : c ∈ C := (hS'_clos hc).2.2.2
      exact hprodA (Set.mk_mem_prod ha' (hprodBC (Set.mk_mem_prod hb' hc')))
  choose F hFP hFsub using hstep
  let seq : ∀ n : ℕ, {S : Set E // P n S} := fun n ↦ by
    induction n with
    | zero => exact ⟨h0.choose, h0.choose_spec⟩
    | succ n ih => exact ⟨F n ih.1 ih.2, hFP n ih.1 ih.2⟩
  refine ⟨fun n ↦ (seq n).1, fun n ↦ (seq n).2.1, fun n ↦ (seq n).2.2.1,
    fun n ↦ (seq n).2.2.2.1, fun n ↦ (seq n).2.2.2.2.1, fun n ↦ ?_,
    fun n ↦ (seq n).2.2.2.2.2⟩
  exact hFsub n (seq n).1 (seq n).2

private lemma exists_next_approx_selection {Z E : Type*} [TopologicalSpace Z] [T2Space Z]
    [ParacompactSpace Z] [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] {Φ : Z → Set E}
    (hΦ_lhc : LowerHemicontinuous Φ) (hΦ_conv : ∀ z, Convex ℝ (Φ z))
    {U V : Set E} (hU_open : IsOpen U) (hU_conv : Convex ℝ U)
    (hV_open : IsOpen V) (hV_conv : Convex ℝ V) (h0V : (0 : E) ∈ V)
    {f : Z → E} (hf_cont : Continuous f) (hf_app : ∀ z, ∃ w ∈ Φ z, w - f z ∈ U) :
    ∃ f' : Z → E, Continuous f' ∧ ∀ z, ∃ w ∈ Φ z, w - f z ∈ U ∧ w - f' z ∈ V := by
  let Ψ : Z → Set E := fun z ↦ Φ z ∩ {w : E | w - f z ∈ U}
  have hgraph_open : HasOpenCGraph (fun z ↦ {w : E | w - f z ∈ U}) := by
    change IsOpen {p : Z × E | p.2 - f p.1 ∈ U}
    exact hU_open.preimage (continuous_snd.sub (hf_cont.comp continuous_fst))
  have hΨ_lhc : LowerHemicontinuous Ψ := hΦ_lhc.inter_hasOpenCGraph hgraph_open
  have hΨ_conv : ∀ z, Convex ℝ (Ψ z) := by
    intro z
    refine (hΦ_conv z).inter fun w₁ hw₁ w₂ hw₂ a b ha hb hab ↦ ?_
    have heq : (a • w₁ + b • w₂) - f z = a • (w₁ - f z) + b • (w₂ - f z) := by
      calc
        (a • w₁ + b • w₂) - f z = (a • w₁ + b • w₂) - (a + b) • f z := by rw [hab, one_smul]
        _ = a • (w₁ - f z) + b • (w₂ - f z) := by rw [add_smul, smul_sub, smul_sub]; abel
    rw [Set.mem_ofPred_eq, heq]
    exact hU_conv hw₁ hw₂ ha hb hab
  obtain ⟨f', hf'_cont, hf'_app⟩ := exists_continuous_approx_selection_of_paracompactSpace
    hΨ_lhc hf_app hΨ_conv hV_open hV_conv h0V
  refine ⟨f', hf'_cont, fun z ↦ ?_⟩
  obtain ⟨w, ⟨hwΦ, hwf⟩, hwf'⟩ := hf'_app z
  exact ⟨w, hwΦ, hwf, hwf'⟩

/-- **Michael's continuous selection theorem** into compact metrizable subsets of locally convex
spaces: let $Z$ be a paracompact Hausdorff space, $E$ be a locally convex real topological vector
space, $D_0 \subseteq E$ be compact and metrizable, and $\Phi : Z \to \mathcal{P}(E)$ be a lower
hemicontinuous correspondence with nonempty, closed, and convex values contained in $D_0$. Then
$\Phi$ admits a continuous selection $g : Z \to E$. -/
theorem exists_continuous_selection_of_lowerHemicontinuous_isCompact_metrizable {Z E : Type*}
    [TopologicalSpace Z] [T2Space Z] [ParacompactSpace Z] [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul ℝ E]
    [LocallyConvexSpace ℝ E] {D₀ : Set E} (hD₀_cpt : IsCompact D₀)
    [TopologicalSpace.MetrizableSpace D₀] {Φ : Z → Set E}
    (hΦ_lhc : LowerHemicontinuous Φ) (hΦ_ne : ∀ z, (Φ z).Nonempty)
    (hΦ_closed : ∀ z, IsClosed (Φ z)) (hΦ_conv : ∀ z, Convex ℝ (Φ z))
    (hΦ_sub : ∀ z, Φ z ⊆ D₀) :
    ∃ g : Z → E, Continuous g ∧ ∀ z, g z ∈ Φ z := by
  let _ : MetricSpace D₀ := TopologicalSpace.metrizableSpaceMetric D₀
  have : CompactSpace D₀ := isCompact_iff_compactSpace.mp hD₀_cpt
  -- Step 1: Build symmetric convex open zero-neighborhoods controlling the metric on `D₀`.
  obtain ⟨U, hU_open, h0U, hU_conv, hU_symm, hU_sum, hU_dist⟩ :=
    exists_seq_convex_open_symm_nhds_zero (E := E) hD₀_cpt
  have hU_succ_sub (n : ℕ) : U (n + 1) ⊆ U n := fun u hu ↦ by
    have h0c : (0 : E) ∈ closure (U (n + 1)) := subset_closure (h0U (n + 1))
    have hsum : u + 0 + 0 ∈ closure (U (n + 1)) + closure (U (n + 1)) + closure (U (n + 1)) :=
      Set.add_mem_add (Set.add_mem_add (subset_closure hu) h0c) h0c
    simpa using hU_sum n hsum
  -- Step 2: Construct an inductively coupled sequence of continuous approximate selections `f n`.
  have h0_step := exists_continuous_approx_selection_of_paracompactSpace
    hΦ_lhc hΦ_ne hΦ_conv (hU_open 2) (hU_conv 2) (h0U 2)
  have hsucc_step (n : ℕ) (f : Z → E)
      (hf : Continuous f ∧ ∀ z, ∃ w ∈ Φ z, w - f z ∈ U (n + 2)) :=
    exists_next_approx_selection hΦ_lhc hΦ_conv (hU_open (n + 2)) (hU_conv (n + 2))
      (hU_open (n + 3)) (hU_conv (n + 3)) (h0U (n + 3)) hf.1 hf.2
  let Approx (n : ℕ) := {f : Z → E // Continuous f ∧ ∀ z, ∃ w ∈ Φ z, w - f z ∈ U (n + 2)}
  let nextApprox : ∀ n : ℕ, Approx n → Approx (n + 1) := fun n f ↦
    let hex := hsucc_step n f.1 f.2
    ⟨hex.choose, hex.choose_spec.1, fun z ↦
      let ⟨w, hwΦ, _, hwf'⟩ := hex.choose_spec.2 z
      ⟨w, hwΦ, hwf'⟩⟩
  let fSeq : ∀ n : ℕ, Approx n := Nat.rec
    ⟨h0_step.choose, h0_step.choose_spec⟩
    nextApprox
  let f (n : ℕ) : Z → E := (fSeq n).1
  have hf_cont (n : ℕ) : Continuous (f n) := (fSeq n).2.1
  have h_pair (n : ℕ) (z : Z) :
      ∃ w ∈ Φ z, w - f n z ∈ U (n + 2) ∧ w - f (n + 1) z ∈ U (n + 3) :=
    (hsucc_step n (fSeq n).1 (fSeq n).2).choose_spec.2 z
  -- Step 3: Extract witnessing fibers `zSeq n z ∈ Φ z ⊆ D₀` and pass to their Cauchy limit `g₀`.
  have hz_exists : ∀ (n : ℕ) (z : Z), ∃ y : D₀, (y : E) ∈ Φ z ∧ (y : E) - f n z ∈ U (n + 2) ∧
      (∀ m, n = m + 1 → (y : E) - f m z ∈ U (m + 2)) := by
    intro n z
    cases n with
    | zero =>
      obtain ⟨w, hwΦ, hwf⟩ := (fSeq 0).2.2 z
      exact ⟨⟨w, hΦ_sub z hwΦ⟩, hwΦ, hwf, fun _ hm ↦ by cases hm⟩
    | succ m =>
      obtain ⟨w, hwΦ, hwfm, hwfms⟩ := h_pair m z
      refine ⟨⟨w, hΦ_sub z hwΦ⟩, hwΦ, hwfms, fun k hk ↦ ?_⟩
      cases hk
      exact hwfm
  choose zSeq hz_mem hz_fn hz_prev using hz_exists
  have hz_step (n : ℕ) (z : Z) : (zSeq (n + 1) z : E) - (zSeq n z : E) ∈ U (n + 1) := by
    have h1 : (zSeq (n + 1) z : E) - f n z ∈ U (n + 2) := hz_prev (n + 1) z n rfl
    have h2 : f n z - (zSeq n z : E) ∈ U (n + 2) := by
      simpa [neg_sub] using hU_symm (n + 2) _ (hz_fn n z)
    have heq : (zSeq (n + 1) z : E) - (zSeq n z : E) =
        ((zSeq (n + 1) z : E) - f n z) + (f n z - (zSeq n z : E)) + 0 := by abel
    rw [heq]
    exact hU_sum (n + 1) (Set.add_mem_add (Set.add_mem_add (subset_closure h1) (subset_closure h2))
      (subset_closure (h0U (n + 2))))
  have hz_diff : ∀ (d k : ℕ) (z : Z), (zSeq (k + d) z : E) - (zSeq k z : E) ∈ U k := by
    intro d
    induction d with
    | zero => intro k z; simpa using h0U k
    | succ d ih =>
      intro k z
      cases d with
      | zero => exact hU_succ_sub k (hz_step k z)
      | succ d =>
        have h1 : (zSeq (k + 1 + (d + 1)) z : E) - (zSeq (k + 1) z : E) ∈ U (k + 1) :=
          ih (k + 1) z
        have h2 : (zSeq (k + 1) z : E) - (zSeq k z : E) ∈ U (k + 1) := hz_step k z
        have heq : (zSeq (k + (d + 1 + 1)) z : E) - (zSeq k z : E) =
            ((zSeq (k + 1 + (d + 1)) z : E) - (zSeq (k + 1) z : E)) +
              ((zSeq (k + 1) z : E) - (zSeq k z : E)) + 0 := by
          abel_nf
        rw [heq]
        exact hU_sum k (Set.add_mem_add (Set.add_mem_add (subset_closure h1) (subset_closure h2))
          (subset_closure (h0U (k + 1))))
  have hz_dist_le (N m : ℕ) (hNm : N ≤ m) (z : Z) :
      dist (zSeq m z) (zSeq N z) < 1 / ((N : ℝ) + 1) := by
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hNm
    exact hU_dist N _ _ (subset_closure (hz_diff d N z))
  have hz_cauchy (z : Z) : CauchySeq (fun n ↦ zSeq n z) := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt (half_pos hε)
    refine ⟨N, fun m hm n hn ↦ ?_⟩
    have hm' : dist (zSeq m z) (zSeq N z) < 1 / ((N : ℝ) + 1) := hz_dist_le N m hm z
    have hn' : dist (zSeq n z) (zSeq N z) < 1 / ((N : ℝ) + 1) := hz_dist_le N n hn z
    calc
      dist (zSeq m z) (zSeq n z) ≤ dist (zSeq m z) (zSeq N z) + dist (zSeq n z) (zSeq N z) :=
        dist_triangle_right _ _ _
      _ < 1 / ((N : ℝ) + 1) + 1 / ((N : ℝ) + 1) := add_lt_add hm' hn'
      _ < ε / 2 + ε / 2 := add_lt_add hN hN
      _ = ε := add_halves ε
  have hg₀_ex : ∀ z, ∃ y : D₀, Tendsto (fun n ↦ zSeq n z) atTop (𝓝 y) := by
    intro z
    have : CompleteSpace D₀ := @complete_of_compact D₀ _ this
    exact cauchySeq_tendsto_of_complete (hz_cauchy z)
  choose g₀ hg₀_tendsto using hg₀_ex
  -- Step 4: Verify continuity of `g₀` via uniform approximation and membership in closed `Φ z`.
  have hg₀_dist_le (N : ℕ) (z : Z) : dist (g₀ z) (zSeq N z) ≤ 1 / ((N : ℝ) + 1) := by
    have hcont : Continuous (fun y : D₀ ↦ dist y (zSeq N z)) :=
      @Continuous.dist D₀ D₀ _ _ _ _ (@continuous_id D₀ _) continuous_const
    have htend : Tendsto (fun m ↦ dist (zSeq m z) (zSeq N z)) atTop
        (𝓝 (dist (g₀ z) (zSeq N z))) :=
      hcont.continuousAt.tendsto.comp (hg₀_tendsto z)
    refine le_of_tendsto htend (Filter.eventually_atTop.mpr ⟨N, fun m hm ↦ ?_⟩)
    exact (hz_dist_le N m hm z).le
  have hg₀_cont : Continuous g₀ := by
    have hg₀_met : @Continuous Z D₀ _ (PseudoMetricSpace.toUniformSpace.toTopologicalSpace) g₀ := by
      rw [continuous_iff_continuousAt]
      intro z₀
      rw [Metric.continuousAt_iff']
      intro ε hε
      obtain ⟨N, hN⟩ := exists_nat_one_div_lt (show (0 : ℝ) < ε / 3 by positivity)
      have hfN_nhds : {z : Z | f N z - f N z₀ ∈ U (N + 2)} ∈ 𝓝 z₀ := by
        have hopen : IsOpen {z : Z | f N z - f N z₀ ∈ U (N + 2)} :=
          (hU_open (N + 2)).preimage ((hf_cont N).sub continuous_const)
        exact hopen.mem_nhds (by simpa using h0U (N + 2))
      refine Filter.Eventually.mono hfN_nhds fun z hz ↦ ?_
      have hdiff_z : (zSeq N z : E) - f N z ∈ U (N + 2) := hz_fn N z
      have hdiff_z₀ : f N z₀ - (zSeq N z₀ : E) ∈ U (N + 2) := by
        simpa [neg_sub] using hU_symm (N + 2) _ (hz_fn N z₀)
      have hdiff_zz₀ : (zSeq N z : E) - (zSeq N z₀ : E) ∈ U (N + 1) := by
        have heq : (zSeq N z : E) - (zSeq N z₀ : E) =
            ((zSeq N z : E) - f N z) + (f N z - f N z₀) + (f N z₀ - (zSeq N z₀ : E)) := by abel
        rw [heq]
        exact hU_sum (N + 1) (Set.add_mem_add (Set.add_mem_add (subset_closure hdiff_z)
          (subset_closure hz)) (subset_closure hdiff_z₀))
      have hzN_lt : dist (zSeq N z) (zSeq N z₀) < 1 / ((N : ℝ) + 1) := by
        have hlt := hU_dist (N + 1) (zSeq N z) (zSeq N z₀) (subset_closure hdiff_zz₀)
        have hle : (1 : ℝ) / (((N + 1 : ℕ) : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) := by
          gcongr
          simp
        exact hlt.trans_le hle
      calc
        dist (g₀ z) (g₀ z₀) ≤ dist (g₀ z) (zSeq N z) + dist (zSeq N z) (g₀ z₀) :=
          dist_triangle _ _ _
        _ ≤ dist (g₀ z) (zSeq N z) + (dist (zSeq N z) (zSeq N z₀) + dist (zSeq N z₀) (g₀ z₀)) :=
          add_le_add_right (dist_triangle _ _ _) _
        _ = dist (g₀ z) (zSeq N z) + dist (zSeq N z) (zSeq N z₀) + dist (g₀ z₀) (zSeq N z₀) := by
          rw [dist_comm (zSeq N z₀) (g₀ z₀)]; ring
        _ < 1 / ((N : ℝ) + 1) + 1 / ((N : ℝ) + 1) + 1 / ((N : ℝ) + 1) := by
          linarith [hg₀_dist_le N z, hg₀_dist_le N z₀, hzN_lt]
        _ < ε / 3 + ε / 3 + ε / 3 := by linarith
        _ = ε := by ring
    exact hg₀_met
  refine ⟨fun z ↦ (g₀ z : E), continuous_subtype_val.comp hg₀_cont, fun z ↦ ?_⟩
  have htend : Tendsto (fun n ↦ (zSeq n z : E)) atTop (𝓝 (g₀ z : E)) :=
    continuous_subtype_val.continuousAt.tendsto.comp (hg₀_tendsto z)
  exact (hΦ_closed z).mem_of_tendsto htend (Eventually.of_forall fun n ↦ hz_mem n z)

/-- Subset version of **Michael's continuous selection theorem**: if $K \subseteq Z$ is paracompact
Hausdorff in the subspace topology, $E$ is a locally convex real topological vector space,
$D_0 \subseteq E$ is compact and metrizable, and $\Phi : Z \to \mathcal{P}(E)$ is lower
hemicontinuous on $K$ with nonempty, closed, and convex values contained in $D_0$ on $K$, then
there exists $g : Z \to E$ continuous on $K$ such that $g(z) \in \Phi(z)$ for all $z \in K$. -/
theorem exists_continuousOn_selection_of_lowerHemicontinuousOn_isCompact_metrizable
    {Z E : Type*} [TopologicalSpace Z] {K : Set Z} [T2Space K] [ParacompactSpace K]
    [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] [IsTopologicalAddGroup E]
    [ContinuousSMul ℝ E] [LocallyConvexSpace ℝ E] {D₀ : Set E}
    (hD₀_cpt : IsCompact D₀) [TopologicalSpace.MetrizableSpace D₀] {Φ : Z → Set E}
    (hΦ_lhc : LowerHemicontinuousOn Φ K) (hΦ_ne : ∀ z ∈ K, (Φ z).Nonempty)
    (hΦ_closed : ∀ z ∈ K, IsClosed (Φ z)) (hΦ_conv : ∀ z ∈ K, Convex ℝ (Φ z))
    (hΦ_sub : ∀ z ∈ K, Φ z ⊆ D₀) :
    ∃ g : Z → E, ContinuousOn g K ∧ ∀ z ∈ K, g z ∈ Φ z := by
  classical
  have hΦ_res_lhc : LowerHemicontinuous (K.domRestrict Φ) :=
    lowerHemicontinuous_restrict_iff.mpr hΦ_lhc
  obtain ⟨g₀, hg₀_cont, hg₀_mem⟩ :=
    exists_continuous_selection_of_lowerHemicontinuous_isCompact_metrizable
      hD₀_cpt hΦ_res_lhc (fun z ↦ hΦ_ne z.1 z.2) (fun z ↦ hΦ_closed z.1 z.2)
      (fun z ↦ hΦ_conv z.1 z.2) (fun z ↦ hΦ_sub z.1 z.2)
  let g : Z → E := fun z ↦ if hz : z ∈ K then g₀ ⟨z, hz⟩ else 0
  have hdom : K.domRestrict g = g₀ := by
    ext z
    simp [g, z.2]
  refine ⟨g, continuousOn_iff_continuous_domRestrict.mpr (hdom ▸ hg₀_cont), fun z hz ↦ ?_⟩
  simpa [g, hz] using hg₀_mem ⟨z, hz⟩

end MichaelSelection

section WuFixedPoint

open Filter Topology
open scoped Pointwise

/-- Single-valued compact-range fixed-point theorem in Hausdorff locally convex spaces: let $F$ be
a Hausdorff locally convex real topological vector space, $Y \subseteq F$ be nonempty and convex,
and $D_{\mathrm{set}} \subseteq Y$ be compact. If $g : F \to F$ is continuous on $Y$ and maps
$Y$ into $D_{\mathrm{set}}$, then $g$ has a fixed point $\bar{x} \in D_{\mathrm{set}}$. -/
theorem exists_isFixedPt_of_continuousOn_mapsTo_isCompact {F : Type*} [AddCommGroup F]
    [Module ℝ F] [TopologicalSpace F] [IsTopologicalAddGroup F] [ContinuousSMul ℝ F]
    [LocallyConvexSpace ℝ F] [T2Space F] {Y D_set : Set F} {g : F → F} (hne : Y.Nonempty)
    (hY_conv : Convex ℝ Y) (hD_cpt : IsCompact D_set) (hDY : D_set ⊆ Y)
    (hg_cont : ContinuousOn g Y) (hg_maps : Set.MapsTo g Y D_set) :
    ∃ xBar ∈ D_set, Function.IsFixedPt g xBar := by
  classical
  have hD_ne : D_set.Nonempty := by
    obtain ⟨y₀, hy₀⟩ := hne
    exact ⟨g y₀, hg_maps hy₀⟩
  -- Step 1: Obtain `U`-approximate fixed points using Fan–Glicksberg on polytopes `P ⊆ Y`.
  have happrox : ∀ U ∈ 𝓝 (0 : F), ∃ x ∈ Y, ∃ y ∈ D_set, g x = y ∧ x - y ∈ U := by
    intro U hU
    obtain ⟨W, hW_open, h0W, hW_conv, hW_symm, hW_clos⟩ :=
      exists_convex_open_symm_closure_subset hU
    have hcov_nhds : ∀ c ∈ D_set, {y : F | y - c ∈ W} ∈ 𝓝 c := fun c _ ↦
      (hW_open.preimage (continuous_id.sub continuous_const)).mem_nhds (by simpa using h0W)
    obtain ⟨t, htD, ht_cov⟩ := hD_cpt.elim_nhds_subcover _ hcov_nhds
    have ht_ne : t.Nonempty := by
      obtain ⟨d₀, hd₀⟩ := hD_ne
      rcases Set.mem_iUnion₂.mp (ht_cov hd₀) with ⟨c, hct, -⟩
      exact ⟨c, hct⟩
    let P : Set F := convexHull ℝ (t : Set F)
    have hP_ne : P.Nonempty := ht_ne.to_set.mono (subset_convexHull ℝ (t : Set F))
    have hP_cpt : IsCompact P := t.finite_toSet.isCompact_convexHull ℝ
    have hP_conv : Convex ℝ P := convex_convexHull ℝ (t : Set F)
    have hPY : P ⊆ Y := convexHull_min (fun c hc ↦ hDY (htD c hc)) hY_conv
    let Ψ : F → Set F := fun x ↦ ({g x} + closure W) ∩ P
    have hΨ_closed : HasClosedGraphOn P Ψ := by
      have heq : correspondenceSubspaceGraph P Ψ =
          {p : P × P | (p.2 : F) - g (p.1 : F) ∈ closure W} := by
        ext ⟨x, y⟩
        rw [mem_correspondenceSubspaceGraph_iff, Set.mem_ofPred_eq]
        constructor
        · rintro ⟨⟨_, rfl, w, hw, hsum⟩, _⟩
          have hsum' : g (x : F) + w = (y : F) := hsum
          have hsub : (y : F) - g (x : F) = w := by rw [← hsum']; abel
          change (y : F) - g (x : F) ∈ closure W
          rwa [hsub]
        · intro hmem
          refine ⟨⟨g (x : F), rfl, (y : F) - g (x : F), hmem, ?_⟩, y.2⟩
          change g (x : F) + ((y : F) - g (x : F)) = (y : F)
          abel
      rw [hasClosedGraphOn_iff, heq]
      have hg_P : Continuous (fun x : P ↦ g (x : F)) :=
        continuousOn_iff_continuous_domRestrict.mp (hg_cont.mono hPY)
      have hdiff_cont : Continuous (fun p : P × P ↦ (p.2 : F) - g (p.1 : F)) :=
        (continuous_subtype_val.comp continuous_snd).sub (hg_P.comp continuous_fst)
      exact isClosed_closure.preimage hdiff_cont
    have hΨ_ne : ∀ x ∈ P, (Ψ x).Nonempty := by
      intro x hxP
      have hgxD : g x ∈ D_set := hg_maps (hPY hxP)
      rcases Set.mem_iUnion₂.mp (ht_cov hgxD) with ⟨c, hct, hcW⟩
      have hcP : c ∈ P := subset_convexHull ℝ (t : Set F) hct
      have hdiff : c - g x ∈ closure W := by
        have hneg : -(g x - c) ∈ W := hW_symm _ hcW
        rw [neg_sub] at hneg
        exact subset_closure hneg
      exact ⟨c, ⟨g x, rfl, c - g x, hdiff, by change g x + (c - g x) = c; abel⟩, hcP⟩
    have hΨ_conv : ∀ x ∈ P, Convex ℝ (Ψ x) := fun x _ ↦
      ((convex_singleton (g x)).add hW_conv.closure).inter hP_conv
    have hΨ_sub : ∀ x ∈ P, Ψ x ⊆ P := fun _ _ ↦ Set.inter_subset_right
    obtain ⟨xW, hxW⟩ := exists_isKakutaniFixedPtOn_of_locallyConvexSpace hP_ne hP_cpt hP_conv
      hΨ_closed hΨ_ne hΨ_conv hΨ_sub
    rcases hxW.mem_apply with ⟨⟨_, rfl, w, hw_clos, hsum⟩, hxWP⟩
    have hdiff_U : xW - g xW ∈ U := by
      have hsum' : g xW + w = xW := hsum
      have hsub : xW - g xW = w := by
        calc
          xW - g xW = (g xW + w) - g xW := by rw [hsum']
          _ = w := add_sub_cancel_left (g xW) w
      rw [hsub]
      exact hW_clos hw_clos
    exact ⟨xW, hPY hxWP, g xW, hg_maps (hPY hxWP), rfl, hdiff_U⟩
  -- Step 2: Intersect closures of approximate fixed-point images in the compact Hausdorff set `D`.
  have : CompactSpace D_set := isCompact_iff_compactSpace.mp hD_cpt
  let idx := {U : Set F // U ∈ 𝓝 (0 : F)}
  let S : idx → Set D_set := fun U ↦
    Subtype.val ⁻¹' closure {y ∈ D_set | ∃ x ∈ Y, g x = y ∧ x - y ∈ U.1}
  have hS_closed : ∀ U : idx, IsClosed (S U) := fun _ ↦
    isClosed_closure.preimage continuous_subtype_val
  have hS_fip : ∀ s : Finset idx, (⋂ U ∈ s, S U).Nonempty := by
    intro s
    have hInter : (⋂ U ∈ s, U.1) ∈ 𝓝 (0 : F) :=
      (Filter.biInter_finset_mem s).mpr fun U _ ↦ U.2
    obtain ⟨x, hxY, y, hyD, rfl, hdiff⟩ := happrox _ hInter
    refine ⟨⟨g x, hyD⟩, Set.mem_iInter₂.mpr fun U hUs ↦ ?_⟩
    exact subset_closure ⟨hyD, x, hxY, rfl, Set.mem_iInter₂.mp hdiff U hUs⟩
  obtain ⟨⟨xBar, hxBarD⟩, hxBar_mem⟩ := CompactSpace.iInter_nonempty hS_closed hS_fip
  refine ⟨xBar, hxBarD, ?_⟩
  change g xBar = xBar
  by_contra hne_gx
  obtain ⟨O₁, O₂, hO₁_open, hO₂_open, hgxO₁, hxO₂, hdisj⟩ := t2_separation hne_gx
  have hpre_nhds : Y ∩ g ⁻¹' O₁ ∈ 𝓝[Y] xBar :=
    Filter.inter_mem self_mem_nhdsWithin
      ((hg_cont xBar (hDY hxBarD)).tendsto (hO₁_open.mem_nhds hgxO₁))
  rcases mem_nhdsWithin_iff_exists_mem_nhds_inter.mp hpre_nhds with ⟨V, hV_nhds, hVY⟩
  have hadd_mem : (fun p : F × F ↦ p.1 + p.2) ⁻¹' V ∈ 𝓝 (xBar, (0 : F)) :=
    (continuous_fst.add continuous_snd).continuousAt.preimage_mem_nhds (by simpa using hV_nhds)
  rcases mem_nhds_prod_iff.mp hadd_mem with ⟨N_y, hNy, U, hU, hprod⟩
  have hclos : xBar ∈ closure {y ∈ D_set | ∃ x ∈ Y, g x = y ∧ x - y ∈ U} :=
    Set.mem_iInter.mp hxBar_mem ⟨U, hU⟩
  have hN_nhds : N_y ∩ O₂ ∈ 𝓝 xBar := Filter.inter_mem hNy (hO₂_open.mem_nhds hxO₂)
  rcases mem_closure_iff_nhds.mp hclos (N_y ∩ O₂) hN_nhds with
    ⟨y, ⟨hyN, hyO₂⟩, _, x, hxY, rfl, hxyU⟩
  have hxV : x ∈ V := by
    have heq : x = g x + (x - g x) := by abel
    rw [heq]
    exact hprod (Set.mk_mem_prod hyN hxyU)
  have hgxO₁' : g x ∈ O₁ := (hVY ⟨hxV, hxY⟩).2
  exact Set.disjoint_left.mp hdisj hgxO₁' hyO₂

/-- If a product $\prod_{i \in I} D_i$ of nonempty subsets $D_i \subseteq E_i$ is metrizable in the
product subspace topology, then each factor $D_i$ is metrizable. -/
theorem metrizableSpace_component_of_metrizableSpace_pi {I : Type*} {E : I → Type*}
    [∀ i, TopologicalSpace (E i)] {D : ∀ i, Set (E i)} (hD_ne : ∀ i, (D i).Nonempty)
    [TopologicalSpace.MetrizableSpace (Set.pi Set.univ D)] :
    ∀ i, TopologicalSpace.MetrizableSpace (D i) := by
  intro i₀
  classical
  choose d hd using hD_ne
  let ι : D i₀ → Set.pi Set.univ D := fun x ↦
    ⟨Function.update d i₀ x.1, fun i _ ↦ by
      by_cases hi : i = i₀
      · subst hi; simp
      · simp [Function.update_of_ne hi, hd i]⟩
  let p : Set.pi Set.univ D → D i₀ := fun f ↦ ⟨f.1 i₀, f.2 i₀ trivial⟩
  have hleft : Function.LeftInverse p ι := fun x ↦ by
    ext
    simp [p, ι]
  have hι_cont : Continuous ι := by
    refine Continuous.subtype_mk (continuous_pi fun i ↦ ?_) _
    by_cases hi : i = i₀
    · subst hi; simpa [ι] using continuous_subtype_val
    · simp only [Function.update_of_ne hi]
      exact continuous_const
  have hp_cont : Continuous p :=
    ((continuous_apply i₀).comp continuous_subtype_val).subtype_mk _
  exact (hleft.isEmbedding hp_cont hι_cont).metrizableSpace

/-- **Xian Wu's collective fixed-point theorem (1997)**: let $I$ be an arbitrary index type and for
each $i \in I$, let $E_i$ be a Hausdorff locally convex real topological vector space,
$X_i \subseteq E_i$ be convex, and $D_i \subseteq X_i$ be nonempty, compact, and metrizable.
Suppose $S, T : (\prod_{i \in I} E_i) \to \forall i, \mathcal{P}(E_i)$ satisfy, for every
$i \in I$ and $x \in \prod_{j \in I} X_j$, $(S_i(x)).\mathrm{Nonempty}$,
$\overline{\mathrm{conv}}(S_i(x)) \subseteq T_i(x) \subseteq D_i$, and lower hemicontinuity
of $x \mapsto S_i(x)$ on $\prod_{j \in I} X_j$. Then there exists
$\bar{x} \in \prod_{i \in I} D_i$ such that $\bar{x}_i \in T_i(\bar{x})$ for all $i \in I$.
(In particular, $(X_i).\mathrm{Nonempty}$ and $S_i(x) \subseteq D_i$ hold automatically from
$(D_i).\mathrm{Nonempty}$, $D_i \subseteq X_i$, and
$S_i(x) \subseteq \overline{\mathrm{conv}}(S_i(x)) \subseteq T_i(x) \subseteq D_i$.) -/
theorem exists_forall_mem_of_lowerHemicontinuousOn_isCompact_metrizable {I : Type*}
    {E : I → Type*} [∀ i, AddCommGroup (E i)] [∀ i, Module ℝ (E i)]
    [∀ i, TopologicalSpace (E i)] [∀ i, IsTopologicalAddGroup (E i)]
    [∀ i, ContinuousSMul ℝ (E i)] [∀ i, LocallyConvexSpace ℝ (E i)] [∀ i, T2Space (E i)]
    {X D : ∀ i, Set (E i)} (hX_conv : ∀ i, Convex ℝ (X i)) (hD_ne : ∀ i, (D i).Nonempty)
    (hD_cpt : ∀ i, IsCompact (D i)) (hDX : ∀ i, D i ⊆ X i)
    [∀ i, TopologicalSpace.MetrizableSpace (D i)]
    {S T : (∀ i, E i) → ∀ i, Set (E i)}
    (hS_ne : ∀ i, ∀ x ∈ Set.pi Set.univ X, (S x i).Nonempty)
    (hST : ∀ i, ∀ x ∈ Set.pi Set.univ X, closure (convexHull ℝ (S x i)) ⊆ T x i)
    (hTD : ∀ i, ∀ x ∈ Set.pi Set.univ X, T x i ⊆ D i)
    (hS_lhc : ∀ i, LowerHemicontinuousOn (fun x ↦ S x i) (Set.pi Set.univ X)) :
    ∃ xBar ∈ Set.pi Set.univ D, ∀ i, xBar i ∈ T xBar i := by
  classical
  let D_prod : Set (∀ i, E i) := Set.pi Set.univ D
  let X_prod : Set (∀ i, E i) := Set.pi Set.univ X
  let Y : Set (∀ i, E i) := convexHull ℝ D_prod
  have hD_prod_ne : D_prod.Nonempty := by
    choose d hd using hD_ne
    exact ⟨d, fun i _ ↦ hd i⟩
  have hD_prod_cpt : IsCompact D_prod := isCompact_univ_pi hD_cpt
  have hDX_prod : D_prod ⊆ X_prod := fun _ hx i hi ↦ hDX i (hx i hi)
  have hX_prod_conv : Convex ℝ X_prod := convex_pi fun i _ ↦ hX_conv i
  have hYX : Y ⊆ X_prod := convexHull_min hDX_prod hX_prod_conv
  have hY_ne : Y.Nonempty := hD_prod_ne.mono (subset_convexHull ℝ D_prod)
  have hY_conv : Convex ℝ Y := convex_convexHull ℝ D_prod
  have : ParacompactSpace Y := paracompactSpace_subtype_convexHull_of_isCompact hD_prod_cpt
  have hsel : ∀ i : I, ∃ gᵢ : (∀ j, E j) → E i,
      ContinuousOn gᵢ Y ∧ ∀ x ∈ Y, gᵢ x ∈ closure (convexHull ℝ (S x i)) := by
    intro i
    let Φᵢ : (∀ j, E j) → Set (E i) := fun x ↦ closure (convexHull ℝ (S x i))
    have hΦᵢ_lhc : LowerHemicontinuousOn Φᵢ Y :=
      ((hS_lhc i).mono hYX).convexHull.closure
    have hΦᵢ_ne : ∀ x ∈ Y, (Φᵢ x).Nonempty := fun x hx ↦
      ((hS_ne i x (hYX hx)).mono (subset_convexHull ℝ (S x i))).mono subset_closure
    have hΦᵢ_closed : ∀ x ∈ Y, IsClosed (Φᵢ x) := fun _ _ ↦ isClosed_closure
    have hΦᵢ_conv : ∀ x ∈ Y, Convex ℝ (Φᵢ x) := fun x _ ↦
      (convex_convexHull ℝ (S x i)).closure
    have hΦᵢ_sub : ∀ x ∈ Y, Φᵢ x ⊆ D i := fun x hx ↦
      (hST i x (hYX hx)).trans (hTD i x (hYX hx))
    exact exists_continuousOn_selection_of_lowerHemicontinuousOn_isCompact_metrizable
      (hD_cpt i) hΦᵢ_lhc hΦᵢ_ne hΦᵢ_closed hΦᵢ_conv hΦᵢ_sub
  choose g hg_cont hg_mem using hsel
  let G : (∀ j, E j) → (∀ j, E j) := fun x j ↦ g j x
  have hG_cont : ContinuousOn G Y := continuousOn_pi.mpr hg_cont
  have hG_maps : Set.MapsTo G Y D_prod := fun x hx i _ ↦
    hTD i x (hYX hx) (hST i x (hYX hx) (hg_mem i x hx))
  obtain ⟨xBar, hxBarD, hxBar_fix⟩ := exists_isFixedPt_of_continuousOn_mapsTo_isCompact
    hY_ne hY_conv hD_prod_cpt (subset_convexHull ℝ D_prod) hG_cont hG_maps
  refine ⟨xBar, hxBarD, fun i ↦ ?_⟩
  have hxBarY : xBar ∈ Y := subset_convexHull ℝ D_prod hxBarD
  have hgi : g i xBar = xBar i := congrFun hxBar_fix i
  rw [← hgi]
  exact hST i xBar (hYX hxBarY) (hg_mem i xBar hxBarY)

end WuFixedPoint

section ReichConjectureAndWitnesses

open Filter Topology

universe u

/-- **Reich's 1976 lower semicontinuous fixed-point conjecture** (S. Reich, *Amer. Math. Monthly*
**83** (1976), 266–268; S. Park, *Numer. Funct. Anal. Optim.* **25** (1999), 567–583): for every
Hausdorff locally convex real topological vector space $E$, nonempty compact convex subset
$K \subseteq E$, and lower hemicontinuous correspondence $\Phi : E \to \mathcal{P}(E)$ on $K$
taking nonempty closed convex values contained in $K$, there exists $x^* \in K$ with
$x^* \in \Phi(x^*)$. (The metrizable case is proved unconditionally in
`exists_isKakutaniFixedPtOn_of_lowerHemicontinuousOn_isCompact_metrizable`.) -/
@[expose]
def ReichLSCFixedPointConjecture : Prop :=
  ∀ (E : Type u) [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] [IsTopologicalAddGroup E]
    [ContinuousSMul ℝ E] [LocallyConvexSpace ℝ E] [T2Space E] (K : Set E) (Φ : E → Set E),
    K.Nonempty → IsCompact K → Convex ℝ K → LowerHemicontinuousOn Φ K →
      (∀ x ∈ K, IsClosed (Φ x)) → (∀ x ∈ K, (Φ x).Nonempty) →
      (∀ x ∈ K, Convex ℝ (Φ x)) → (∀ x ∈ K, Φ x ⊆ K) →
      ∃ xStar : E, IsKakutaniFixedPtOn K Φ xStar

/-- Definitional unfolding of `ReichLSCFixedPointConjecture`. -/
theorem reichLSCFixedPointConjecture_def :
    ReichLSCFixedPointConjecture.{u} =
      (∀ (E : Type u) [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
        [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [LocallyConvexSpace ℝ E] [T2Space E]
        (K : Set E) (Φ : E → Set E),
        K.Nonempty → IsCompact K → Convex ℝ K → LowerHemicontinuousOn Φ K →
          (∀ x ∈ K, IsClosed (Φ x)) → (∀ x ∈ K, (Φ x).Nonempty) →
          (∀ x ∈ K, Convex ℝ (Φ x)) → (∀ x ∈ K, Φ x ⊆ K) →
          ∃ xStar : E, IsKakutaniFixedPtOn K Φ xStar) :=
  rfl

/-- Characterization of `ReichLSCFixedPointConjecture` via universal quantification over Hausdorff
locally convex real topological vector spaces, nonempty compact convex subsets, and lower
hemicontinuous closed-convex-valued self-correspondences. -/
theorem reichLSCFixedPointConjecture_iff :
    ReichLSCFixedPointConjecture.{u} ↔
      ∀ (E : Type u) [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] [IsTopologicalAddGroup E]
        [ContinuousSMul ℝ E] [LocallyConvexSpace ℝ E] [T2Space E] (K : Set E) (Φ : E → Set E),
        K.Nonempty → IsCompact K → Convex ℝ K → LowerHemicontinuousOn Φ K →
          (∀ x ∈ K, IsClosed (Φ x)) → (∀ x ∈ K, (Φ x).Nonempty) →
          (∀ x ∈ K, Convex ℝ (Φ x)) → (∀ x ∈ K, Φ x ⊆ K) →
          ∃ xStar : E, IsKakutaniFixedPtOn K Φ xStar :=
  Iff.rfl

/-- Unconditional metrizable case of Reich's lower semicontinuous fixed-point problem: on a
nonempty, compact, convex, metrizable subset $K$ of a Hausdorff locally convex real topological
vector space $E$, every correspondence $\Phi : E \to \mathcal{P}(E)$ that is lower
hemicontinuous on $K$ with nonempty closed convex values contained in $K$ admits a Kakutani fixed
point $x^* \in K$. -/
theorem exists_isKakutaniFixedPtOn_of_lowerHemicontinuousOn_isCompact_metrizable {E : Type*}
    [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] [IsTopologicalAddGroup E]
    [ContinuousSMul ℝ E] [LocallyConvexSpace ℝ E] [T2Space E] {K : Set E} {Φ : E → Set E}
    (hne : K.Nonempty) (hK_cpt : IsCompact K) (hK_conv : Convex ℝ K)
    [TopologicalSpace.MetrizableSpace K] (hΦ_lhc : LowerHemicontinuousOn Φ K)
    (hΦ_closed : ∀ x ∈ K, IsClosed (Φ x)) (hΦ_ne : ∀ x ∈ K, (Φ x).Nonempty)
    (hΦ_conv : ∀ x ∈ K, Convex ℝ (Φ x)) (hΦ_sub : ∀ x ∈ K, Φ x ⊆ K) :
    ∃ xStar : E, IsKakutaniFixedPtOn K Φ xStar := by
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK_cpt
  obtain ⟨g, hg_cont, hg_mem⟩ :=
    exists_continuousOn_selection_of_lowerHemicontinuousOn_isCompact_metrizable
      hK_cpt hΦ_lhc hΦ_ne hΦ_closed hΦ_conv hΦ_sub
  have hg_maps : Set.MapsTo g K K := fun x hx ↦ hΦ_sub x hx (hg_mem x hx)
  obtain ⟨xStar, hxStarK, hfix⟩ :=
    exists_isFixedPt_of_locallyConvexSpace hne hK_cpt hK_conv hg_cont hg_maps
  refine ⟨xStar, isKakutaniFixedPtOn_iff.mpr ⟨hxStarK, ?_⟩⟩
  have hmem := hg_mem xStar hxStarK
  rwa [hfix.eq] at hmem

/-- Positive non-compact witness correspondence $S_+$ on $\mathbb{R}$ mapping $x$ to the two-point
set $\{1 / 4,\, 1 / 2 + 1 / (4 + x(())^2)\} \subseteq [0, 1]$. -/
@[expose]
noncomputable def wuPositiveWitnessS (x : Unit → ℝ) (_ : Unit) : Set ℝ :=
  {1 / 4, 1 / 2 + 1 / (4 + x () ^ 2)}

/-- Convex-hull target correspondence $T_+$ on $\mathbb{R}$ mapping $x$ to
$[1 / 4,\, 1 / 2 + 1 / (4 + x(())^2)] \subseteq [0, 1]$. -/
@[expose]
noncomputable def wuPositiveWitnessT (x : Unit → ℝ) (_ : Unit) : Set ℝ :=
  Set.Icc (1 / 4) (1 / 2 + 1 / (4 + x () ^ 2))

/-- Positive witness of Wu's collective fixed-point theorem on the non-compact domain
$X_0 = \mathbb{R}$ with compact metrizable $D_0 = [0, 1]$: `wuPositiveWitnessS` is lower
hemicontinuous with non-convex two-point values, `wuPositiveWitnessT` equals its closed convex
hull, and there exists $\bar{x}() \in [0, 1]$ with $\bar{x}() \in T_+(\bar{x})$. -/
theorem exists_wuPositiveWitness_fixedPt :
    ¬ IsCompact (Set.univ : Set ℝ) ∧
      (∀ x : Unit → ℝ, ¬ Convex ℝ (wuPositiveWitnessS x ())) ∧
      ∃ xBar ∈ Set.pi Set.univ (fun _ : Unit ↦ Set.Icc (0 : ℝ) 1),
        xBar () ∈ wuPositiveWitnessT xBar () := by
  let X : Unit → Set ℝ := fun _ ↦ Set.univ
  let D : Unit → Set ℝ := fun _ ↦ Set.Icc (0 : ℝ) 1
  have hS_ne : ∀ i : Unit, ∀ x ∈ Set.pi Set.univ X, (wuPositiveWitnessS x i).Nonempty :=
    fun _ x _ ↦ ⟨1 / 4, Set.mem_insert _ _⟩
  have hST : ∀ i : Unit, ∀ x ∈ Set.pi Set.univ X,
      closure (convexHull ℝ (wuPositiveWitnessS x i)) ⊆ wuPositiveWitnessT x i := by
    intro i x _
    cases i
    have hle : (1 / 4 : ℝ) ≤ 1 / 2 + 1 / (4 + x () ^ 2) := by
      have hpos : 0 < 1 / (4 + x () ^ 2) := by positivity
      linarith
    have hconv : convexHull ℝ (wuPositiveWitnessS x ()) = wuPositiveWitnessT x () := by
      rw [wuPositiveWitnessS, convexHull_pair, segment_eq_Icc hle]
      rfl
    rw [hconv, wuPositiveWitnessT, isClosed_Icc.closure_eq]
  have hTD : ∀ i : Unit, ∀ x ∈ Set.pi Set.univ X, wuPositiveWitnessT x i ⊆ D i := by
    intro _ x _ y hy
    have h1 : 0 < 4 + x () ^ 2 := by positivity
    have h2 : 1 / (4 + x () ^ 2) ≤ 1 / 4 := by
      rw [div_le_div_iff₀ h1 (by norm_num)]
      nlinarith [sq_nonneg (x ())]
    exact ⟨by linarith [hy.1], by linarith [hy.2, h2]⟩
  have hS_lhc : ∀ i : Unit,
      LowerHemicontinuousOn (fun x ↦ wuPositiveWitnessS x i) (Set.pi Set.univ X) := by
    intro _
    refine (LowerHemicontinuous.lowerHemicontinuousOn ?_ _)
    rw [lowerHemicontinuous_iff]
    intro x
    rw [lowerHemicontinuousAt_iff]
    intro U hU ⟨y, hyS, hyU⟩
    rcases hyS with rfl | hy2
    · exact Filter.Eventually.of_forall fun x' ↦ ⟨1 / 4, Or.inl rfl, hyU⟩
    · rw [Set.mem_singleton_iff] at hy2
      subst hy2
      have hcont : Continuous (fun z : Unit → ℝ ↦ 1 / 2 + 1 / (4 + z () ^ 2)) := by
        refine continuous_const.add (continuous_const.div ?_ fun z ↦ by positivity)
        exact continuous_const.add ((continuous_apply ()).pow 2)
      have hmem : (fun z : Unit → ℝ ↦ 1 / 2 + 1 / (4 + z () ^ 2)) ⁻¹' U ∈ 𝓝 x :=
        (hU.preimage hcont).mem_nhds hyU
      exact Filter.Eventually.mono hmem fun z hz ↦ ⟨1 / 2 + 1 / (4 + z () ^ 2), Or.inr rfl, hz⟩
  refine ⟨noncompact_univ ℝ, fun x hconv ↦ ?_, ?_⟩
  · have h0 : (1 / 4 : ℝ) ∈ wuPositiveWitnessS x () := Or.inl rfl
    have h1 : 1 / 2 + 1 / (4 + x () ^ 2) ∈ wuPositiveWitnessS x () := Or.inr rfl
    have hmem : (1 / 2 : ℝ) • (1 / 4 : ℝ) + (1 / 2 : ℝ) • (1 / 2 + 1 / (4 + x () ^ 2)) ∈
        wuPositiveWitnessS x () :=
      hconv h0 h1 (by norm_num) (by norm_num) (by norm_num)
    have hpos : 0 < 1 / (4 + x () ^ 2) := by positivity
    simp only [smul_eq_mul, wuPositiveWitnessS, Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
    rcases hmem with heq | heq
    · linarith
    · linarith
  · obtain ⟨xBar, hxBarD, hxBarT⟩ := exists_forall_mem_of_lowerHemicontinuousOn_isCompact_metrizable
      (I := Unit) (E := fun _ ↦ ℝ) (X := X) (D := D)
      (fun _ ↦ convex_univ) (fun _ ↦ ⟨0, by simp [D]⟩) (fun _ ↦ isCompact_Icc)
      (fun _ _ _ ↦ trivial) hS_ne hST hTD hS_lhc
    exact ⟨xBar, hxBarD, hxBarT ()⟩

/-- Sharpness correspondence $S_{\mathrm{sharp}}$ on $\mathbb{R}$ with values in
$D_0 = \{-1, 1\}$: $1 \in S_{\mathrm{sharp}}(x)$ iff $x() < 1 / 2$, and
$-1 \in S_{\mathrm{sharp}}(x)$ iff $-1 / 2 < x()$. -/
@[expose]
def wuSharpnessWitnessS (x : Unit → ℝ) (_ : Unit) : Set ℝ :=
  {y : ℝ | (y = 1 ∧ x () < 1 / 2) ∨ (y = -1 ∧ -1 / 2 < x ())}

/-- Hypothesis-sharpness counterexample showing that the closed-convex-hull inclusion
$\overline{\mathrm{conv}}(S_i(x)) \subseteq T_i(x)$ in Wu's fixed-point theorem cannot be
weakened to $S_i(x) \subseteq T_i(x)$: `wuSharpnessWitnessS` is globally lower hemicontinuous
with nonempty values in $D_0 = \{-1, 1\} \subseteq \mathbb{R}$, yet admits no
$\bar{x} \in \prod_{i} D_0$ with $\bar{x}() \in S_{\mathrm{sharp}}(\bar{x})$. -/
theorem not_exists_wuSharpnessWitness_fixedPt :
    LowerHemicontinuous (fun x : Unit → ℝ ↦ wuSharpnessWitnessS x ()) ∧
      (∀ x : Unit → ℝ, (wuSharpnessWitnessS x ()).Nonempty) ∧
      (∀ x : Unit → ℝ, wuSharpnessWitnessS x () ⊆ ({-1, 1} : Set ℝ)) ∧
      ¬ ∃ xBar ∈ Set.pi Set.univ (fun _ : Unit ↦ ({-1, 1} : Set ℝ)),
        xBar () ∈ wuSharpnessWitnessS xBar () := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine HasOpenLowerSections.lowerHemicontinuous ?_
    rw [hasOpenLowerSections_iff_isOpen]
    intro y
    by_cases hy1 : y = 1
    · subst hy1
      have heq : {x : Unit → ℝ | (1 : ℝ) ∈ wuSharpnessWitnessS x ()} =
          {x : Unit → ℝ | x () < 1 / 2} := by
        ext x
        simp [wuSharpnessWitnessS]
        norm_num
      rw [heq]
      exact isOpen_lt (continuous_apply ()) continuous_const
    · by_cases hym1 : y = -1
      · subst hym1
        have heq : {x : Unit → ℝ | (-1 : ℝ) ∈ wuSharpnessWitnessS x ()} =
            {x : Unit → ℝ | -1 / 2 < x ()} := by
          ext x
          simp [wuSharpnessWitnessS]
          norm_num
        rw [heq]
        exact isOpen_lt continuous_const (continuous_apply ())
      · have heq : {x : Unit → ℝ | y ∈ wuSharpnessWitnessS x ()} = ∅ := by
          ext x
          simp [wuSharpnessWitnessS, hy1, hym1]
        rw [heq]
        exact isOpen_empty
  · intro x
    by_cases hx : x () < 1 / 2
    · exact ⟨1, Or.inl ⟨rfl, hx⟩⟩
    · refine ⟨-1, Or.inr ⟨rfl, by linarith⟩⟩
  · intro x y hy
    rcases hy with ⟨rfl, _⟩ | ⟨rfl, _⟩
    · exact Or.inr rfl
    · exact Or.inl rfl
  · rintro ⟨xBar, hxBarD, hxBarS⟩
    have hxBar_mem : xBar () = -1 ∨ xBar () = 1 := hxBarD () trivial
    rcases hxBar_mem with h | h <;> rcases hxBarS with ⟨heq, hlt⟩ | ⟨heq, hgt⟩ <;> linarith

end ReichConjectureAndWitnesses
