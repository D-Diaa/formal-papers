/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.AlgebraicTopology.PersistentHomology.BarcodeDecomposition.Basic
public import PaperLib.AlgebraicTopology.PersistentHomology.BottleneckDistance
public import PaperLib.AlgebraicTopology.PersistentHomology.BottleneckMatching.Basic
public import PaperLib.AlgebraicTopology.PersistentHomology.BottleneckMatching.Distance
public import PaperLib.AlgebraicTopology.PersistentHomology.DiagramWasserstein
public import PaperLib.AlgebraicTopology.PersistentHomology.ExtendedDiagramDist
public import PaperLib.AlgebraicTopology.PersistentHomology.InterleavingPoset
public import PaperLib.AlgebraicTopology.PersistentHomology.PersistenceBarcode
public import Mathlib.Topology.ContinuousMap.Bounded.Normed

import PaperLib.AlgebraicTopology.PersistentHomology.BarcodeUniqueness
import TauCeti.Data.Fintype.Fiber

/-!
# Persistence Barcode Isometry, Bottleneck--Wasserstein Hierarchy, and Sublevel Interleaving

This module unifies finite interval-module barcodes (`PersistenceInterval`, `IntervalDecomp`) with
extended persistence diagrams (`ExtendedPersistenceDiagram`, `CategoryTheory.barcodeBottleneckDist`)
and—for bounded intervals—multiset planar persistence diagrams (`PlanarDiagramSpace`), establishes
the persistence diagram metric hierarchy $d_\infty \le W_q \le W_p$ together with the
Cohen-Steiner--Edelsbrunner--Harer--Mileyko total-persistence interpolation inequality and a
sharpness counterexample against naive cross-Wasserstein interpolation, and constructs $L^\infty$
sublevel-filtration interleavings on bounded continuous functions. All results are proved
unconditionally under standard Lean axioms.

## Main definitions

* `diagramTotalPersistence`: degree-$q$ total persistence $\mathrm{Pers}_q(D)$.
* `intervalRightEndpoint`, `intervalDiagramPoint`, `barcodeDiagramFamily`,
  `barcodeToPlanarDiagram`, `intervalDecompFiniteToPlanarDiagram`: embeddings of bounded persistence
  intervals, bounded finite barcodes, and finite-persistence bars of interval decompositions into
  planar diagrams and `PlanarDiagramSpace`.
* `intervalExtendedPoint`, `barcodeExtendedFamily`, `barcodeToExtendedDiagram`,
  `intervalDecompToExtendedDiagram`: faithful embeddings of arbitrary persistence intervals, finite
  barcodes, and interval decompositions into `ℝ × WithTop ℝ` and `ExtendedPersistenceDiagram`
  preserving essential rays `[a, ∞)`.
* `sublevelFiltrationLinftyInterleaving`: canonical $\|f - g\|_\infty$-interleaving data for both
  type-valued sublevel-set functors and subset-poset sublevel diagrams.

## Main results

* `diagramTotalPersistence_nonneg`, `bottleneck_le_diagramWasserstein`,
  `lInfBottleneckDist_le_wassersteinDist`, `diagramWasserstein_mono_exponent`,
  `wassersteinDist_mono_exponent`: metric hierarchy $d_\infty \le W_q \le W_p$ for $0 < p \le q$ on
  finite families and `PlanarDiagramSpace`.
* `diagramWassersteinCost_interpolation_le`, `diagramWasserstein_interpolation_le`,
  `diagramWasserstein_rpow_interpolation_le`: total-persistence interpolation
  $W_p(D_1, D_2)^p \le d_\infty(D_1, D_2)^{p - q} (\mathrm{Pers}_q(D_1) + \mathrm{Pers}_q(D_2))$.
* `isBirthDeathPair_intervalDiagramPoint`, `intervalDiagramPoint_eq_sInf_sSup_of_bddAbove`,
  `intervalDecompFiniteToPlanarDiagram_congr_iso`, `intervalDecompToExtendedDiagram_congr_iso`,
  `barcodeBottleneckDist_eq_extendedBottleneckDist`, `barcode_to_persistenceDiagram_isometry`,
  `barcodeBottleneckDist_ici_ici`, `barcodeBottleneckDist_ici_empty`: upper half-plane validity,
  bounded inf/sup identification, Krull--Schmidt invariance, exact extended and bounded barcode
  isometries against intrinsic `CategoryTheory.barcodeBottleneckDist`, and non-collapse of
  essential rays.
* `realInterleavingDist_sublevelPoset_eq_norm`, `sublevelFiltration_linfty_interleaving`:
  $\|f - g\|_\infty$-interleaving and exact interleaving distance for sublevel filtrations.
* `naive_cross_wasserstein_counterexample`: eight-point sharpness counterexample showing that
  $\mathrm{Pers}_q$ cannot be replaced by $W_q(D_1, D_2)^q$ in the interpolation bound.

## References

* D. Cohen-Steiner, H. Edelsbrunner, J. Harer, and Y. Mileyko, *Lipschitz Functions Have
  $L_p$-Stable Persistence*, Foundations of Computational Mathematics **10** (2010), no. 2,
  127–139, `doi:10.1007/s10208-010-9060-6`.
* F. Chazal, V. de Silva, M. Glisse, and S. Y. Oudot, *The Structure and Stability of Persistence
  Modules*, SpringerBriefs in Mathematics, Springer, 2016, `doi:10.1007/978-3-319-42545-0`,
  `arXiv:1207.3674`.
* P. Skraba and K. Turner, *Wasserstein Stability for Persistence Diagrams*, preprint (2020),
  `arXiv:2006.16824`, `doi:10.48550/arxiv.2006.16824`.

## Tags

persistent homology, persistence diagram, barcode, bottleneck distance, Wasserstein distance,
total persistence, interleaving distance
-/

public section

noncomputable section

open AlgebraicTopology CategoryTheory
open scoped NNReal ENNReal BoundedContinuousFunction

namespace PaperLib.AlgebraicTopology.PersistentHomology.StabilityInterop

/-! ### 1. Persistence Diagram Metric Hierarchy and Total-Persistence Interpolation -/

section DiagramMetricHierarchy

variable {ι ι₁ ι₂ : Type*}

/-- Degree-$q$ total persistence $\mathrm{Pers}_q(D) = \sum_i \mathrm{dist}(D(i),
\pi_\Delta(D(i)))^q$ of a finite planar diagram $D : \iota \to \mathbb{R} \times \mathbb{R}$. -/
@[expose]
def diagramTotalPersistence (q : ℝ) [Fintype ι] (D : ι → ℝ × ℝ) : ℝ :=
  ∑ i : ι, dist (D i) (diagonalProj (D i)) ^ q

/-- Definitional unfolding of `diagramTotalPersistence`. -/
lemma diagramTotalPersistence_def (q : ℝ) [Fintype ι] (D : ι → ℝ × ℝ) :
    diagramTotalPersistence q D = ∑ i : ι, dist (D i) (diagonalProj (D i)) ^ q := rfl

/-- Nonnegativity of `diagramTotalPersistence`. -/
theorem diagramTotalPersistence_nonneg (q : ℝ) [Fintype ι] (D : ι → ℝ × ℝ) :
    0 ≤ diagramTotalPersistence q D :=
  Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg dist_nonneg q

private def matchingTerm (D₁ : ι₁ → ℝ × ℝ) (D₂ : ι₂ → ℝ × ℝ) (m : ι₁ ≃. ι₂) : ι₁ ⊕ ι₂ → ℝ
  | Sum.inl i => diagramBottleneckLeftCost D₁ D₂ m i
  | Sum.inr j =>
      match m.symm j with
      | none => dist (D₂ j) (diagonalProj (D₂ j))
      | some _ => 0

private lemma matchingTerm_nonneg (D₁ : ι₁ → ℝ × ℝ) (D₂ : ι₂ → ℝ × ℝ) (m : ι₁ ≃. ι₂) :
    ∀ s : ι₁ ⊕ ι₂, 0 ≤ matchingTerm D₁ D₂ m s
  | Sum.inl i => diagramBottleneckLeftCost_nonneg D₁ D₂ m i
  | Sum.inr j => by
      dsimp [matchingTerm]
      cases m.symm j with
      | none => exact dist_nonneg
      | some _ => exact le_rfl

private lemma matchingTerm_le_bottleneckCost [Fintype ι₁] [Fintype ι₂]
    (D₁ : ι₁ → ℝ × ℝ) (D₂ : ι₂ → ℝ × ℝ) (m : ι₁ ≃. ι₂) :
    ∀ s : ι₁ ⊕ ι₂, matchingTerm D₁ D₂ m s ≤ diagramBottleneckCost D₁ D₂ m
  | Sum.inl i => diagramBottleneckLeftCost_le_diagramBottleneckCost D₁ D₂ m i
  | Sum.inr j => by
      dsimp [matchingTerm]
      rcases hj : m.symm j with _ | _
      · rw [← diagramBottleneckRightCost_of_symm_eq_none D₁ D₂ m hj]
        exact diagramBottleneckRightCost_le_diagramBottleneckCost D₁ D₂ m j
      · exact diagramBottleneckCost_nonneg D₁ D₂ m

private lemma sum_matchingTerm_rpow {p : ℝ} (hp : 0 < p) [Fintype ι₁] [Fintype ι₂]
    (D₁ : ι₁ → ℝ × ℝ) (D₂ : ι₂ → ℝ × ℝ) (m : ι₁ ≃. ι₂) :
    (∑ s : ι₁ ⊕ ι₂, matchingTerm D₁ D₂ m s ^ p) = diagramWassersteinPowSum p D₁ D₂ m := by
  rw [Fintype.sum_sum_type, diagramWassersteinPowSum_def]
  refine congrArg (_ + ·) (Finset.sum_congr rfl fun j _ ↦ ?_)
  dsimp [matchingTerm]
  cases m.symm j with
  | none => rfl
  | some _ => exact Real.zero_rpow hp.ne'

private lemma rpow_le_rpow_sub_mul {x M q p : ℝ} (hx : 0 ≤ x) (hxM : x ≤ M)
    (hq : 0 < q) (hqp : q ≤ p) : x ^ p ≤ M ^ (p - q) * x ^ q := by
  have hp : 0 < p := hq.trans_le hqp
  rcases eq_or_lt_of_le hx with rfl | hx_pos
  · rw [Real.zero_rpow hp.ne', Real.zero_rpow hq.ne', mul_zero]
  · calc
      x ^ p = x ^ ((p - q) + q) := by congr 1; ring
      _ = x ^ (p - q) * x ^ q := Real.rpow_add hx_pos (p - q) q
      _ ≤ M ^ (p - q) * x ^ q :=
          mul_le_mul_of_nonneg_right
            (Real.rpow_le_rpow hx_pos.le hxM (sub_nonneg.mpr hqp))
            (Real.rpow_nonneg hx_pos.le q)

private lemma lp_sum_rpow_anti {α : Type*} [Fintype α] {p q : ℝ} (hp : 0 < p) (hpq : p ≤ q)
    (f : α → ℝ) (hf : ∀ a, 0 ≤ f a) :
    (∑ a : α, f a ^ q) ^ q⁻¹ ≤ (∑ a : α, f a ^ p) ^ p⁻¹ := by
  have hq : 0 < q := hp.trans_le hpq
  set S : ℝ := ∑ a : α, f a ^ p
  have hS : 0 ≤ S := Finset.sum_nonneg fun a _ ↦ Real.rpow_nonneg (hf a) p
  have hsum_le : (∑ a : α, f a ^ q) ≤ S ^ (q / p) := by
    calc
      (∑ a : α, f a ^ q)
        ≤ ∑ a : α, S ^ (q / p - 1) * f a ^ p := Finset.sum_le_sum fun a _ ↦ by
            have h := rpow_le_rpow_sub_mul (Real.rpow_nonneg (hf a) p)
              (Finset.single_le_sum (fun b _ ↦ Real.rpow_nonneg (hf b) p) (Finset.mem_univ a))
              zero_lt_one ((one_le_div hp).mpr hpq)
            rwa [← Real.rpow_mul (hf a), mul_div_cancel₀ q hp.ne', Real.rpow_one] at h
      _ = S ^ (q / p - 1) * S := (Finset.mul_sum _ _ _).symm
      _ = S ^ (q / p) := by
            rcases eq_or_lt_of_le hS with h0 | hpos
            · rw [← h0, mul_zero, Real.zero_rpow (div_pos hq hp).ne']
            · nth_rw 2 [← Real.rpow_one S]
              rw [← Real.rpow_add hpos, sub_add_cancel]
  exact (Real.rpow_le_rpow (Finset.sum_nonneg fun a _ ↦ Real.rpow_nonneg (hf a) q) hsum_le
    (inv_nonneg.mpr hq.le)).trans_eq
      (by rw [← Real.rpow_mul hS, show (q / p) * q⁻¹ = p⁻¹ by field_simp])

/-- **Bottleneck--Wasserstein comparison**: for $p > 0$, $d_\infty(D_1, D_2) \le W_p(D_1, D_2)$. -/
theorem bottleneck_le_diagramWasserstein {p : ℝ} (hp : 0 < p) [Fintype ι₁] [Fintype ι₂]
    (D₁ : ι₁ → ℝ × ℝ) (D₂ : ι₂ → ℝ × ℝ) :
    diagramBottleneckDist D₁ D₂ ≤ diagramWassersteinDist p D₁ D₂ := by
  obtain ⟨m, hm⟩ := exists_pequiv_diagramWassersteinCost_eq p D₁ D₂
  exact hm ▸ (diagramBottleneckDist_le_diagramBottleneckCost D₁ D₂ m).trans
    (diagramBottleneckCost_le_diagramWassersteinCost hp D₁ D₂ m)

/-- Quotient form of `bottleneck_le_diagramWasserstein` on `PlanarDiagramSpace`. -/
theorem lInfBottleneckDist_le_wassersteinDist {p : ℝ} (hp : 0 < p) (X Y : PlanarDiagramSpace) :
    PlanarDiagramSpace.lInfBottleneckDist X Y ≤ PlanarDiagramSpace.wassersteinDist p X Y := by
  induction X using Quotient.ind
  induction Y using Quotient.ind
  rw [PlanarDiagramSpace.wassersteinDist_def, dite_eq_left hp]
  exact bottleneck_le_diagramWasserstein hp _ _

/-- **Exponent monotonicity**: for $0 < p \le q$, $W_q(D_1, D_2) \le W_p(D_1, D_2)$. -/
theorem diagramWasserstein_mono_exponent {p q : ℝ} (hp : 0 < p) (hpq : p ≤ q)
    [Fintype ι₁] [Fintype ι₂] (D₁ : ι₁ → ℝ × ℝ) (D₂ : ι₂ → ℝ × ℝ) :
    diagramWassersteinDist q D₁ D₂ ≤ diagramWassersteinDist p D₁ D₂ := by
  have hq : 0 < q := hp.trans_le hpq
  obtain ⟨m, hm⟩ := exists_pequiv_diagramWassersteinCost_eq p D₁ D₂
  rw [← hm]
  refine (diagramWassersteinDist_le_diagramWassersteinCost q D₁ D₂ m).trans ?_
  rw [diagramWassersteinCost_def, diagramWassersteinCost_def,
    ← sum_matchingTerm_rpow hq D₁ D₂ m, ← sum_matchingTerm_rpow hp D₁ D₂ m]
  exact lp_sum_rpow_anti hp hpq (matchingTerm D₁ D₂ m) (matchingTerm_nonneg D₁ D₂ m)

/-- Quotient form of `diagramWasserstein_mono_exponent` on `PlanarDiagramSpace`. -/
theorem wassersteinDist_mono_exponent {p q : ℝ} (hp : 0 < p) (hpq : p ≤ q)
    (X Y : PlanarDiagramSpace) :
    PlanarDiagramSpace.wassersteinDist q X Y ≤ PlanarDiagramSpace.wassersteinDist p X Y := by
  have hq : 0 < q := hp.trans_le hpq
  induction X using Quotient.ind
  induction Y using Quotient.ind
  rw [PlanarDiagramSpace.wassersteinDist_def, dite_eq_left hq,
    PlanarDiagramSpace.wassersteinDist_def, dite_eq_left hp]
  exact diagramWasserstein_mono_exponent hp hpq _ _

/-- **Matching-level $L^\infty$--$L^q$ interpolation** for $0 < q \le p$. -/
theorem diagramWassersteinCost_interpolation_le {q p : ℝ} (hq : 0 < q) (hqp : q ≤ p)
    [Fintype ι₁] [Fintype ι₂] (D₁ : ι₁ → ℝ × ℝ) (D₂ : ι₂ → ℝ × ℝ) (m : ι₁ ≃. ι₂) :
    diagramWassersteinPowSum p D₁ D₂ m ≤
      diagramBottleneckCost D₁ D₂ m ^ (p - q) * diagramWassersteinPowSum q D₁ D₂ m := by
  rw [← sum_matchingTerm_rpow (hq.trans_le hqp) D₁ D₂ m,
    ← sum_matchingTerm_rpow hq D₁ D₂ m, Finset.mul_sum]
  exact Finset.sum_le_sum fun s _ ↦ rpow_le_rpow_sub_mul
    (matchingTerm_nonneg D₁ D₂ m s) (matchingTerm_le_bottleneckCost D₁ D₂ m s) hq hqp

private lemma sum_match_add_symm_match_eq [Fintype ι₁] [Fintype ι₂]
    (m : ι₁ ≃. ι₂) (g : ι₂ → ℝ) :
    (∑ i : ι₁, match m i with | none => (0 : ℝ) | some j => g j) +
      (∑ j : ι₂, match m.symm j with | none => g j | some _ => 0) =
      ∑ j : ι₂, g j := by
  classical
  have hrew : (∑ i : ι₁, match m i with | none => (0 : ℝ) | some j => g j) =
      ∑ j : ι₂, match m.symm j with | none => 0 | some _ => g j := by
    calc
      (∑ i : ι₁, match m i with | none => (0 : ℝ) | some j => g j)
        = ∑ i : ι₁, ∑ j : ι₂, if m i = some j then g j else 0 :=
          Finset.sum_congr rfl fun i _ ↦ by
            rcases m i with _ | j
            · simp
            · rw [Finset.sum_eq_single j] <;> simp +contextual [eq_comm]
      _ = ∑ j : ι₂, ∑ i : ι₁, if m.symm j = some i then g j else 0 := by
          rw [Finset.sum_comm]
          simp_rw [m.eq_some_iff]
      _ = ∑ j : ι₂, match m.symm j with | none => 0 | some _ => g j :=
          Finset.sum_congr rfl fun j _ ↦ by
            rcases m.symm j with _ | i
            · simp
            · rw [Finset.sum_eq_single i] <;> simp +contextual [eq_comm]
  rw [hrew, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ ↦ by cases m.symm j <;> simp

private def pruneMatching (m : ι₁ ≃. ι₂) (keep : ι₁ → ι₂ → Prop)
    [∀ i j, Decidable (keep i j)] : ι₁ ≃. ι₂ where
  toFun i := (m i).bind fun j ↦ if keep i j then some j else none
  invFun j := (m.symm j).bind fun i ↦ if keep i j then some i else none
  inv i j := by
    constructor <;> intro h
    · rcases hms : m.symm j with _ | i' <;> rw [hms] at h
      · cases h
      · rw [Option.bind_some] at h
        split_ifs at h with hk
        injection h with heq
        subst heq
        rw [(m.eq_some_iff).mp hms, Option.bind_some, ite_eq_left hk]
    · rcases hmi : m i with _ | j' <;> rw [hmi] at h
      · cases h
      · rw [Option.bind_some] at h
        split_ifs at h with hk
        injection h with heq
        subst heq
        rw [(m.eq_some_iff).mpr hmi, Option.bind_some, ite_eq_left hk]

/-- **Cohen-Steiner--Edelsbrunner--Harer--Mileyko total-persistence interpolation**: for all
$0 < q \le p$, $W_p(D_1, D_2)^p \le d_\infty(D_1, D_2)^{p - q}
(\mathrm{Pers}_q(D_1) + \mathrm{Pers}_q(D_2))$. -/
theorem diagramWasserstein_interpolation_le {q p : ℝ} (hq : 0 < q) (hqp : q ≤ p)
    [Fintype ι₁] [Fintype ι₂] (D₁ : ι₁ → ℝ × ℝ) (D₂ : ι₂ → ℝ × ℝ) :
    diagramWassersteinDist p D₁ D₂ ^ p ≤ diagramBottleneckDist D₁ D₂ ^ (p - q) *
      (diagramTotalPersistence q D₁ + diagramTotalPersistence q D₂) := by
  classical
  have hp : 0 < p := hq.trans_le hqp
  obtain ⟨m, hm⟩ := exists_pequiv_diagramBottleneckCost_eq D₁ D₂
  set δ : ℝ := diagramBottleneckDist D₁ D₂
  have hδ : 0 ≤ δ := diagramBottleneckDist_nonneg D₁ D₂
  let d₁ : ι₁ → ℝ := fun i ↦ dist (D₁ i) (diagonalProj (D₁ i))
  let d₂ : ι₂ → ℝ := fun j ↦ dist (D₂ j) (diagonalProj (D₂ j))
  -- Step 1: Prune `m` to keep only pairs with `δ < max (d₁ i) (d₂ j)`.
  let keep : ι₁ → ι₂ → Prop := fun i j ↦ δ < max (d₁ i) (d₂ j)
  let m' : ι₁ ≃. ι₂ := pruneMatching m keep
  have hW_pow : diagramWassersteinDist p D₁ D₂ ^ p ≤ diagramWassersteinPowSum p D₁ D₂ m' := by
    refine (Real.rpow_le_rpow (diagramWassersteinDist_nonneg p D₁ D₂)
      (diagramWassersteinDist_le_diagramWassersteinCost p D₁ D₂ m') hp.le).trans_eq ?_
    rw [diagramWassersteinCost_def]
    exact Real.rpow_inv_rpow (diagramWassersteinPowSum_nonneg p D₁ D₂ m') hp.ne'
  refine hW_pow.trans ?_
  -- Step 2: Bound each left and unmatched right term of `m'` by `δ ^ (p - q)` times `q`-th powers.
  have hL : ∀ i : ι₁, diagramBottleneckLeftCost D₁ D₂ m' i ^ p ≤
      δ ^ (p - q) * (d₁ i ^ q + match m' i with | none => 0 | some j => d₂ j ^ q) := fun i ↦ by
    rcases hm'i : m' i with _ | j
    · rw [diagramBottleneckLeftCost_of_eq_none D₁ D₂ m' hm'i, add_zero]
      refine rpow_le_rpow_sub_mul dist_nonneg ?_ hq hqp
      rcases hmi : m i with _ | j
      · have hc := (diagramBottleneckLeftCost_le_diagramBottleneckCost D₁ D₂ m i).trans_eq hm
        rwa [diagramBottleneckLeftCost_of_eq_none D₁ D₂ m hmi] at hc
      · refine (le_max_left (d₁ i) (d₂ j)).trans (not_lt.mp fun hk ↦ ?_)
        have hs : m' i = some j := by
          change (m i).bind _ = some j
          rw [hmi, Option.bind_some, ite_eq_left hk]
        rw [hm'i] at hs
        cases hs
    · rw [diagramBottleneckLeftCost_of_eq_some D₁ D₂ m' hm'i]
      have hmi_hk : m i = some j ∧ keep i j := by
        rcases hmi : m i with _ | j' <;> change (m i).bind _ = some j at hm'i <;> rw [hmi] at hm'i
        · cases hm'i
        · rw [Option.bind_some] at hm'i
          split_ifs at hm'i with hk
          injection hm'i with heq
          subst heq
          exact ⟨rfl, hk⟩
      have hdist_le : dist (D₁ i) (D₂ j) ≤ δ := by
        have hc := (diagramBottleneckLeftCost_le_diagramBottleneckCost D₁ D₂ m i).trans_eq hm
        rwa [diagramBottleneckLeftCost_of_eq_some D₁ D₂ m hmi_hk.1] at hc
      have hstep₂ : dist (D₁ i) (D₂ j) ^ q ≤ d₁ i ^ q + d₂ j ^ q := by
        have hle_max : dist (D₁ i) (D₂ j) ≤ max (d₁ i) (d₂ j) := hdist_le.trans hmi_hk.2.le
        rcases max_cases (d₁ i) (d₂ j) with ⟨hm_eq, _⟩ | ⟨hm_eq, _⟩ <;> rw [hm_eq] at hle_max
        · exact (Real.rpow_le_rpow dist_nonneg hle_max hq.le).trans
            (le_add_of_nonneg_right (Real.rpow_nonneg dist_nonneg q))
        · exact (Real.rpow_le_rpow dist_nonneg hle_max hq.le).trans
            (le_add_of_nonneg_left (Real.rpow_nonneg dist_nonneg q))
      exact (rpow_le_rpow_sub_mul dist_nonneg hdist_le hq hqp).trans
        (mul_le_mul_of_nonneg_left hstep₂ (Real.rpow_nonneg hδ (p - q)))
  have hR : ∀ j : ι₂, (match m'.symm j with | none => d₂ j ^ p | some _ => 0) ≤
      δ ^ (p - q) * (match m'.symm j with | none => d₂ j ^ q | some _ => 0) := fun j ↦ by
    rcases hmj : m'.symm j with _ | i
    · refine rpow_le_rpow_sub_mul dist_nonneg ?_ hq hqp
      rcases hms : m.symm j with _ | i
      · have hc := (diagramBottleneckRightCost_le_diagramBottleneckCost D₁ D₂ m j).trans_eq hm
        rwa [diagramBottleneckRightCost_of_symm_eq_none D₁ D₂ m hms] at hc
      · refine (le_max_right (d₁ i) (d₂ j)).trans (not_lt.mp fun hk ↦ ?_)
        have hs : m'.symm j = some i := by
          change (m.symm j).bind _ = some i
          rw [hms, Option.bind_some, ite_eq_left hk]
        rw [hmj] at hs
        cases hs
    · simp
  -- Step 3: Sum the termwise bounds and recombine matched and unmatched `ι₂` indices.
  rw [diagramWassersteinPowSum_def]
  refine (add_le_add (Finset.sum_le_sum fun i _ ↦ hL i)
    (Finset.sum_le_sum fun j _ ↦ hR j)).trans_eq ?_
  rw [← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_add_distrib, ← mul_add, add_assoc,
    sum_match_add_symm_match_eq m' (fun j ↦ d₂ j ^ q),
    diagramTotalPersistence_def, diagramTotalPersistence_def]

/-- Rooted ($1/p$-power) form of total-persistence interpolation for $0 < q \le p$. -/
theorem diagramWasserstein_rpow_interpolation_le {q p : ℝ} (hq : 0 < q) (hqp : q ≤ p)
    [Fintype ι₁] [Fintype ι₂] (D₁ : ι₁ → ℝ × ℝ) (D₂ : ι₂ → ℝ × ℝ) :
    diagramWassersteinDist p D₁ D₂ ≤ diagramBottleneckDist D₁ D₂ ^ (1 - q / p) *
      (diagramTotalPersistence q D₁ + diagramTotalPersistence q D₂) ^ p⁻¹ := by
  have hp : 0 < p := hq.trans_le hqp
  have hδ : 0 ≤ diagramBottleneckDist D₁ D₂ := diagramBottleneckDist_nonneg D₁ D₂
  have hpers : 0 ≤ diagramTotalPersistence q D₁ + diagramTotalPersistence q D₂ :=
    add_nonneg (diagramTotalPersistence_nonneg q D₁) (diagramTotalPersistence_nonneg q D₂)
  calc
    diagramWassersteinDist p D₁ D₂
      = (diagramWassersteinDist p D₁ D₂ ^ p) ^ p⁻¹ :=
        (Real.rpow_rpow_inv (diagramWassersteinDist_nonneg p D₁ D₂) hp.ne').symm
    _ ≤ (diagramBottleneckDist D₁ D₂ ^ (p - q) *
          (diagramTotalPersistence q D₁ + diagramTotalPersistence q D₂)) ^ p⁻¹ :=
        Real.rpow_le_rpow (Real.rpow_nonneg (diagramWassersteinDist_nonneg p D₁ D₂) p)
          (diagramWasserstein_interpolation_le hq hqp D₁ D₂) (inv_nonneg.mpr hp.le)
    _ = diagramBottleneckDist D₁ D₂ ^ (1 - q / p) *
          (diagramTotalPersistence q D₁ + diagramTotalPersistence q D₂) ^ p⁻¹ := by
        rw [Real.mul_rpow (Real.rpow_nonneg hδ (p - q)) hpers, ← Real.rpow_mul hδ,
          show (p - q) * p⁻¹ = 1 - q / p by field_simp]

end DiagramMetricHierarchy

/-! ### 2. Unifying Interval-Module Barcodes with Extended and Planar Diagrams -/

section BarcodeDiagramIsometry

variable {ι ι₁ ι₂ : Type*}

/-- A `PersistenceInterval` is bounded above if and only if `I.right ≠ .top`. -/
theorem bddAbove_persistenceInterval_toSet_iff_right_ne_top (I : PersistenceInterval) :
    BddAbove I.toSet ↔ I.right ≠ .top := by
  rcases I with ⟨a, r, hv⟩
  cases r with
  | lt b =>
      refine ⟨fun _ ↦ by simp, fun _ ↦ ?_⟩
      change BddAbove (Set.Ico a b)
      exact bddAbove_Ico
  | le b =>
      refine ⟨fun _ ↦ by simp, fun _ ↦ ?_⟩
      change BddAbove (Set.Icc a b)
      exact bddAbove_Icc
  | top =>
      refine ⟨fun hBdd ↦ ?_, fun h ↦ absurd rfl h⟩
      obtain ⟨M, hM⟩ := hBdd
      have hmem : max a (M + 1) ∈ (PersistenceInterval.ici a).toSet := by
        rw [PersistenceInterval.toSet_ici]
        exact le_max_left a (M + 1)
      linarith [hM hmem, le_max_right a (M + 1)]

/-- A `PersistenceInterval` is bounded above if and only if `I.death ≠ ⊤`. -/
theorem bddAbove_persistenceInterval_toSet_iff_death_ne_top (I : PersistenceInterval) :
    BddAbove I.toSet ↔ I.death ≠ ⊤ := by
  rw [bddAbove_persistenceInterval_toSet_iff_right_ne_top]
  rcases I with ⟨a, r, hv⟩
  cases r with
  | lt b =>
      change RightBound.lt b ≠ .top ↔ (PersistenceInterval.ico a b hv).death ≠ ⊤
      rw [PersistenceInterval.death_ico a b hv]; simp
  | le b =>
      change RightBound.le b ≠ .top ↔ (PersistenceInterval.closed a b hv).death ≠ ⊤
      rw [PersistenceInterval.death_closed a b hv]; simp
  | top =>
      change RightBound.top ≠ .top ↔ (PersistenceInterval.ici a).death ≠ ⊤
      simp

/-- Every persistence interval satisfies `(I.birth : WithTop ℝ) ≤ I.death`. -/
theorem coe_birth_le_death (I : PersistenceInterval) : (I.birth : WithTop ℝ) ≤ I.death := by
  rcases I with ⟨a, r, hv⟩
  cases r with
  | lt b => exact WithTop.coe_le_coe.mpr hv.le
  | le b => exact WithTop.coe_le_coe.mpr hv
  | top => exact le_top

/-- Finite right endpoint of a bounded `PersistenceInterval`. -/
@[expose]
def intervalRightEndpoint (I : PersistenceInterval) (hBdd : BddAbove I.toSet) : ℝ :=
  match hr : I.right with
  | .lt b => b
  | .le b => b
  | .top => absurd hr ((bddAbove_persistenceInterval_toSet_iff_right_ne_top I).mp hBdd)

/-- Birth-death planar point `(I.birth, intervalRightEndpoint I hBdd)` of a bounded
`PersistenceInterval`. -/
@[expose]
def intervalDiagramPoint (I : PersistenceInterval) (hBdd : BddAbove I.toSet) : ℝ × ℝ :=
  (I.birth, intervalRightEndpoint I hBdd)

@[simp]
lemma intervalDiagramPoint_ico (a b : ℝ) (hab : a < b) :
    intervalDiagramPoint (PersistenceInterval.ico a b hab)
      (by rw [PersistenceInterval.toSet_ico]; exact bddAbove_Ico) = (a, b) := rfl

@[simp]
lemma intervalDiagramPoint_closed (a b : ℝ) (hab : a ≤ b) :
    intervalDiagramPoint (PersistenceInterval.closed a b hab)
      (by rw [PersistenceInterval.toSet_closed]; exact bddAbove_Icc) = (a, b) := rfl

/-- Every bounded persistence interval maps into the upper half-plane
`{p : ℝ × ℝ | p.1 ≤ p.2}`. -/
theorem isBirthDeathPair_intervalDiagramPoint (I : PersistenceInterval)
    (hBdd : BddAbove I.toSet) : IsBirthDeathPair (intervalDiagramPoint I hBdd) := by
  rw [isBirthDeathPair_iff]
  unfold intervalDiagramPoint intervalRightEndpoint
  rcases I with ⟨a, r, hv⟩
  cases r with
  | lt b => exact hv.le
  | le b => exact hv
  | top => exact absurd rfl ((bddAbove_persistenceInterval_toSet_iff_right_ne_top _).mp hBdd)

/-- For bounded `I : PersistenceInterval`,
`intervalDiagramPoint I hBdd = (sInf I.toSet, sSup I.toSet)`. -/
theorem intervalDiagramPoint_eq_sInf_sSup_of_bddAbove (I : PersistenceInterval)
    (hBdd : BddAbove I.toSet) :
    intervalDiagramPoint I hBdd = (sInf I.toSet, sSup I.toSet) := by
  unfold intervalDiagramPoint intervalRightEndpoint
  rcases I with ⟨a, r, hv⟩
  cases r with
  | lt b =>
      have hab : a < b := hv
      change (a, b) = (sInf (Set.Ico a b), sSup (Set.Ico a b))
      rw [csInf_Ico hab, csSup_Ico hab]
  | le b =>
      have hab : a ≤ b := hv
      change (a, b) = (sInf (Set.Icc a b), sSup (Set.Icc a b))
      rw [csInf_Icc hab, csSup_Icc hab]
  | top =>
      exact absurd rfl ((bddAbove_persistenceInterval_toSet_iff_right_ne_top _).mp hBdd)

private lemma coe_intervalRightEndpoint_eq_death (I : PersistenceInterval)
    (hBdd : BddAbove I.toSet) : (intervalRightEndpoint I hBdd : WithTop ℝ) = I.death := by
  unfold intervalRightEndpoint
  rcases I with ⟨a, r, hv⟩
  cases r with
  | lt b => rfl
  | le b => rfl
  | top => exact absurd rfl ((bddAbove_persistenceInterval_toSet_iff_right_ne_top _).mp hBdd)

/-- Faithful extended birth-death pair `(I.birth, I.death) ∈ ℝ × WithTop ℝ` of
`I : PersistenceInterval`, preserving unbounded rays `[a, ∞)` as `(a, ⊤)`. -/
@[expose]
def intervalExtendedPoint (I : PersistenceInterval) : ℝ × WithTop ℝ :=
  (I.birth, I.death)

@[simp]
lemma intervalExtendedPoint_ico (a b : ℝ) (hab : a < b) :
    intervalExtendedPoint (PersistenceInterval.ico a b hab) = (a, (b : WithTop ℝ)) := rfl

@[simp]
lemma intervalExtendedPoint_closed (a b : ℝ) (hab : a ≤ b) :
    intervalExtendedPoint (PersistenceInterval.closed a b hab) = (a, (b : WithTop ℝ)) := rfl

@[simp]
lemma intervalExtendedPoint_ici (a : ℝ) :
    intervalExtendedPoint (PersistenceInterval.ici a) = (a, ⊤) := rfl

/-- Indexed planar diagram family induced by a bounded barcode `B : ι → PersistenceInterval`. -/
@[expose]
def barcodeDiagramFamily (B : ι → PersistenceInterval) (hB : ∀ i, BddAbove (B i).toSet) :
    ι → ℝ × ℝ :=
  fun i ↦ intervalDiagramPoint (B i) (hB i)

/-- Quotient persistence diagram in `PlanarDiagramSpace` of a bounded finite barcode `B`. -/
@[expose]
def barcodeToPlanarDiagram [Fintype ι] (B : ι → PersistenceInterval)
    (hB : ∀ i, BddAbove (B i).toSet) : PlanarDiagramSpace :=
  PlanarDiagramSpace.ofFamily (barcodeDiagramFamily B hB)

/-- Quotient persistence diagram in `PlanarDiagramSpace` extracting only the finite-persistence
(bounded) bars from an `IntervalDecomp` of `V : ℝ ⥤ ModuleCat K`. -/
@[expose]
def intervalDecompFiniteToPlanarDiagram {K : Type*} [Field K] {V : ℝ ⥤ ModuleCat K}
    (d : IntervalDecomp V) : PlanarDiagramSpace := by
  classical
  exact barcodeToPlanarDiagram
    (fun I : {I : d.barcode // BddAbove I.1.toSet} ↦ I.1.1)
    (fun I ↦ I.2)

/-- Krull--Schmidt invariance of `intervalDecompFiniteToPlanarDiagram` under module isomorphism. -/
theorem intervalDecompFiniteToPlanarDiagram_congr_iso {K : Type*} [Field K]
    {V₁ V₂ : ℝ ⥤ ModuleCat K} (d₁ : IntervalDecomp V₁) (d₂ : IntervalDecomp V₂) (e : V₁ ≅ V₂) :
    intervalDecompFiniteToPlanarDiagram d₁ = intervalDecompFiniteToPlanarDiagram d₂ := by
  classical
  have hbar : d₁.barcode = d₂.barcode := IntervalDecomp.barcode_eq_of_iso d₁ d₂ e
  unfold intervalDecompFiniteToPlanarDiagram barcodeToPlanarDiagram
  rw [PlanarDiagramSpace.ofFamily_eq_ofFamily_iff]
  let eqv : {I : d₁.barcode // BddAbove I.1.toSet} ≃ {I : d₂.barcode // BddAbove I.1.toSet} :=
    { toFun := fun I ↦ ⟨⟨I.1.1, by rw [← hbar]; exact I.1.2⟩, I.2⟩
      invFun := fun I ↦ ⟨⟨I.1.1, by rw [hbar]; exact I.1.2⟩, I.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  have hcomp :
      (barcodeDiagramFamily (fun I : {I : d₂.barcode // BddAbove I.1.toSet} ↦ I.1.1)
        (fun I ↦ I.2)) ∘ eqv =
      barcodeDiagramFamily (fun I : {I : d₁.barcode // BddAbove I.1.toSet} ↦ I.1.1)
        (fun I ↦ I.2) := funext fun _ ↦ rfl
  rw [← hcomp, planarBottleneckDist_comp_equiv_left, planarBottleneckDist_self]

/-- Faithful extended family `ι → ℝ × WithTop ℝ` of a barcode `B : ι → PersistenceInterval`,
preserving both finite bars and unbounded rays `(a, ⊤)`. -/
@[expose]
def barcodeExtendedFamily (B : ι → PersistenceInterval) : ι → ℝ × WithTop ℝ :=
  fun i ↦ intervalExtendedPoint (B i)

private def extDiagramOfFamily [Fintype ι] (F : ι → ℝ × WithTop ℝ) :
    ExtendedPersistenceDiagram := by
  classical
  exact
    { points := (Finset.univ.val.map F).filter fun p ↦ (p.1 : WithTop ℝ) < p.2
      lt_of_mem := fun _ hp ↦ (Multiset.mem_filter.mp hp).2 }

/-- Extended persistence diagram of a finite barcode `B : ι → PersistenceInterval`, retaining
all strictly off-diagonal finite bars and all essential rays `(a, ⊤)`. -/
@[expose]
def barcodeToExtendedDiagram [Fintype ι] (B : ι → PersistenceInterval) :
    ExtendedPersistenceDiagram := by
  classical
  exact
    { points := (Finset.univ.val.map (barcodeExtendedFamily B)).filter
        fun p ↦ (p.1 : WithTop ℝ) < p.2
      lt_of_mem := fun _ hp ↦ (Multiset.mem_filter.mp hp).2 }

private lemma barcodeToExtendedDiagram_eq_extDiagramOfFamily [Fintype ι]
    (B : ι → PersistenceInterval) :
    barcodeToExtendedDiagram B = extDiagramOfFamily (barcodeExtendedFamily B) := rfl

/-- Extended persistence diagram extracted from an `IntervalDecomp` of `V : ℝ ⥤ ModuleCat K`,
retaining both finite-persistence bars and essential rays. -/
@[expose]
def intervalDecompToExtendedDiagram {K : Type*} [Field K] {V : ℝ ⥤ ModuleCat K}
    (d : IntervalDecomp V) : ExtendedPersistenceDiagram :=
  barcodeToExtendedDiagram (fun I : d.barcode ↦ I.1)

private lemma count_map_univ_eq_card {α β : Type*} [Fintype α] [DecidableEq β]
    (f : α → β) (y : β) :
    Multiset.count y (Finset.univ.val.map f) = Fintype.card {x : α // f x = y} := by
  classical
  rw [Multiset.count_map]
  change (Finset.univ.filter fun x ↦ y = f x).card = Fintype.card {x : α // f x = y}
  simp [Fintype.card_subtype, eq_comm]

/-- Krull--Schmidt invariance of `intervalDecompToExtendedDiagram` under module isomorphism. -/
theorem intervalDecompToExtendedDiagram_congr_iso {K : Type*} [Field K]
    {V₁ V₂ : ℝ ⥤ ModuleCat K} (d₁ : IntervalDecomp V₁) (d₂ : IntervalDecomp V₂) (e : V₁ ≅ V₂) :
    intervalDecompToExtendedDiagram d₁ = intervalDecompToExtendedDiagram d₂ := by
  classical
  have hbar : d₁.barcode = d₂.barcode := IntervalDecomp.barcode_eq_of_iso d₁ d₂ e
  let eqv : d₁.barcode ≃ d₂.barcode := Equiv.subtypeEquivRight fun I ↦ by rw [hbar]
  unfold intervalDecompToExtendedDiagram barcodeToExtendedDiagram
  ext p
  simp only [Multiset.count_filter]
  split_ifs with hp
  · rw [count_map_univ_eq_card, count_map_univ_eq_card]
    exact Fintype.card_congr
      { toFun := fun ⟨I, hI⟩ ↦ ⟨eqv I, hI⟩
        invFun := fun ⟨I, hI⟩ ↦ ⟨eqv.symm I, hI⟩
        left_inv := fun ⟨_, _⟩ ↦ rfl
        right_inv := fun ⟨_, _⟩ ↦ rfl }
  · rfl

private lemma count_essentialBirths_eq_count_top (m : Multiset (ℝ × WithTop ℝ)) (b : ℝ) :
    Multiset.count b (m.filterMap fun p ↦ p.2.recTopCoe (some p.1) fun _ ↦ none) =
      Multiset.count (b, (⊤ : WithTop ℝ)) m := by
  classical
  induction m using Multiset.induction_on with
  | empty => simp
  | cons p m ih =>
      rcases p with ⟨a, d⟩; cases d with
      | top =>
          rw [Multiset.filterMap_cons_some (f := fun p : ℝ × WithTop ℝ ↦
            p.2.recTopCoe (some p.1) fun _ ↦ none) (a, ⊤) m rfl,
            Multiset.count_cons, Multiset.count_cons, ih]
          by_cases hab : a = b
          · subst hab; simp
          · simp
      | coe c =>
          rw [Multiset.filterMap_cons_none _ _ rfl, Multiset.count_cons, ih]
          simp

private lemma count_finitePoints_eq_count_coe (m : Multiset (ℝ × WithTop ℝ)) (q : ℝ × ℝ) :
    Multiset.count q (m.filterMap fun p ↦ p.2.recTopCoe none fun d ↦ some (p.1, d)) =
      Multiset.count (q.1, (q.2 : WithTop ℝ)) m := by
  classical
  induction m using Multiset.induction_on with
  | empty => simp
  | cons p m ih =>
      rcases p with ⟨a, d⟩; cases d with
      | top =>
          rw [Multiset.filterMap_cons_none _ _ rfl, Multiset.count_cons, ih]
          simp
      | coe c =>
          rw [Multiset.filterMap_cons_some (f := fun p : ℝ × WithTop ℝ ↦
            p.2.recTopCoe none fun d ↦ some (p.1, d)) (a, (c : WithTop ℝ)) m rfl,
            Multiset.count_cons, Multiset.count_cons, ih]
          by_cases heq : (a, c) = q
          · rcases Prod.ext_iff.mp heq with ⟨rfl, rfl⟩; simp
          · have hne : (a, (c : WithTop ℝ)) ≠ (q.1, (q.2 : WithTop ℝ)) := fun h ↦
              heq (Prod.ext (Prod.ext_iff.mp h).1 (WithTop.coe_injective (Prod.ext_iff.mp h).2))
            rw [ite_eq_right (Ne.symm heq), ite_eq_right (Ne.symm hne)]

private lemma exists_ess_equiv [Fintype ι] (F : ι → ℝ × WithTop ℝ) :
    ∃ e : {i : ι // (F i).2 = ⊤} ≃ Fin (extDiagramOfFamily F).essentialCard,
      ∀ i, (extDiagramOfFamily F).toEssentialFamily (e i) = (F i.1).1 := by
  classical
  let D := extDiagramOfFamily F
  let Ess := {i : ι // (F i).2 = ⊤}
  have hcount (b : ℝ) :
      Multiset.count b (Finset.univ.val.map fun i : Ess ↦ (F i.1).1) =
        Multiset.count b D.essentialBirths := by
    rw [ExtendedPersistenceDiagram.essentialBirths_def, count_essentialBirths_eq_count_top]
    change Multiset.count b (Finset.univ.val.map fun i : Ess ↦ (F i.1).1) =
      Multiset.count (b, (⊤ : WithTop ℝ))
        ((Finset.univ.val.map F).filter fun p ↦ (p.1 : WithTop ℝ) < p.2)
    rw [Multiset.count_filter, ite_eq_left (WithTop.coe_lt_top b),
      count_map_univ_eq_card, count_map_univ_eq_card]
    exact Fintype.card_congr
      { toFun := fun ⟨⟨i, hi⟩, hb⟩ ↦ ⟨i, Prod.ext hb hi⟩
        invFun := fun ⟨i, h⟩ ↦ ⟨⟨i, (Prod.ext_iff.mp h).2⟩, (Prod.ext_iff.mp h).1⟩
        left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
        right_inv := fun ⟨_, _⟩ ↦ rfl }
  obtain ⟨e, he⟩ := Function.exists_equiv_of_occCount_eq (u := fun i : Ess ↦ (F i.1).1)
    (v := D.toEssentialFamily) fun b ↦ by
      rw [Function.occCount_eq_count_map_univ, Function.occCount_eq_count_map_univ,
        D.multiset_map_toEssentialFamily, hcount]
  exact ⟨e, fun i ↦ congrFun he i⟩

private lemma exists_fin_equiv [Fintype ι] (F : ι → ℝ × WithTop ℝ) :
    ∃ e : {i : ι // ((F i).1 : WithTop ℝ) < (F i).2 ∧ (F i).2 ≠ ⊤} ≃
        Fin (extDiagramOfFamily F).toPersistenceDiagram.card,
      ∀ i, (extDiagramOfFamily F).toPersistenceDiagram.toFamily (e i) =
        ((F i.1).1, (F i.1).2.untop i.2.2) := by
  classical
  let D := extDiagramOfFamily F
  let FinIdx := {i : ι // ((F i).1 : WithTop ℝ) < (F i).2 ∧ (F i).2 ≠ ⊤}
  let finPt : FinIdx → ℝ × ℝ := fun i ↦ ((F i.1).1, (F i.1).2.untop i.2.2)
  have hmap : Finset.univ.val.map finPt = D.toPersistenceDiagram.points := by
    ext q
    rw [ExtendedPersistenceDiagram.toPersistenceDiagram_points,
      ExtendedPersistenceDiagram.finitePoints_def, count_finitePoints_eq_count_coe]
    change Multiset.count q (Finset.univ.val.map finPt) =
      Multiset.count (q.1, (q.2 : WithTop ℝ))
        ((Finset.univ.val.map F).filter fun p ↦ (p.1 : WithTop ℝ) < p.2)
    rw [Multiset.count_filter]
    by_cases hq : q.1 < q.2
    · rw [ite_eq_left (WithTop.coe_lt_coe.mpr hq),
        count_map_univ_eq_card, count_map_univ_eq_card]
      exact Fintype.card_congr
        { toFun := fun ⟨⟨i, _⟩, h⟩ ↦ ⟨i, Prod.ext (Prod.ext_iff.mp h).1 <| by
            simpa [finPt] using congrArg (fun x : ℝ ↦ (x : WithTop ℝ)) (Prod.ext_iff.mp h).2⟩
          invFun := fun ⟨i, h⟩ ↦ ⟨⟨i, by
            rw [(Prod.ext_iff.mp h).1, (Prod.ext_iff.mp h).2]
            exact ⟨WithTop.coe_lt_coe.mpr hq, WithTop.coe_ne_top⟩⟩,
            Prod.ext (Prod.ext_iff.mp h).1 <| WithTop.coe_injective <| by
              rw [WithTop.coe_untop]; exact (Prod.ext_iff.mp h).2⟩
          left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
          right_inv := fun ⟨_, _⟩ ↦ rfl }
    · rw [ite_eq_right (by simpa using hq), Multiset.count_eq_zero]
      intro hmem
      rcases Multiset.mem_map.mp hmem with ⟨i, _, hi⟩
      have hlt : (finPt i).1 < (finPt i).2 := by
        rw [← WithTop.coe_lt_coe]; simpa [finPt] using i.2.1
      exact hq (hi ▸ hlt)
  obtain ⟨e, he⟩ := PaperLib.AlgebraicTopology.PersistenceDiagram.exists_equiv_toFamily_comp hmap
  exact ⟨e, fun i ↦ congrFun he i⟩

private lemma half_sub_le_max_abs (b d a : ℝ) : (d - b) / 2 ≤ max |b - a| |d - a| := by
  linarith [le_abs_self (d - a), neg_abs_le (b - a),
    le_max_left |b - a| |d - a|, le_max_right |b - a| |d - a|]

private lemma barDiagDist_le_of_barDist_not_fin {p q : ℝ × WithTop ℝ}
    (hp_ne : p.2 ≠ ⊤) (hq : (q.1 : WithTop ℝ) ≤ q.2)
    (hnot : ¬ (((q.1 : WithTop ℝ) < q.2) ∧ q.2 ≠ ⊤))
    {r : ℝ} (hr : 0 ≤ r) (hdist : CategoryTheory.barDist p q ≤ ENNReal.ofReal r) :
    (p.2.untop hp_ne - p.1) / 2 ≤ r := by
  have hq_ne : q.2 ≠ ⊤ := fun hqtop ↦ hp_ne <|
    (CategoryTheory.barDist_lt_top_iff.mp (hdist.trans_lt ENNReal.ofReal_lt_top)).mpr hqtop
  have hp' : p = (p.1, (p.2.untop hp_ne : WithTop ℝ)) := by ext <;> simp
  have hq' : q = (q.1, (q.1 : WithTop ℝ)) :=
    Prod.ext rfl (le_antisymm (not_lt.mp fun hlt ↦ hnot ⟨hlt, hq_ne⟩) hq)
  rw [hp', hq', CategoryTheory.barDist_coe_coe, ENNReal.ofReal_le_ofReal_iff hr] at hdist
  exact (half_sub_le_max_abs _ _ _).trans hdist

private theorem barcodeMatching_iff_extendedBottleneckDist_le [Fintype ι₁] [Fintype ι₂]
    (F₁ : ι₁ → ℝ × WithTop ℝ) (hF₁ : ∀ i, ((F₁ i).1 : WithTop ℝ) ≤ (F₁ i).2)
    (F₂ : ι₂ → ℝ × WithTop ℝ) (hF₂ : ∀ j, ((F₂ j).1 : WithTop ℝ) ≤ (F₂ j).2)
    {r : ℝ} (hr : 0 ≤ r) :
    CategoryTheory.BarcodeMatching F₁ F₂ r ↔
      extendedBottleneckDist (extDiagramOfFamily F₁) (extDiagramOfFamily F₂) ≤
        ENNReal.ofReal r := by
  classical
  let D₁ := extDiagramOfFamily F₁
  let D₂ := extDiagramOfFamily F₂
  obtain ⟨e₁Ess, he₁Ess⟩ := exists_ess_equiv F₁
  obtain ⟨e₂Ess, he₂Ess⟩ := exists_ess_equiv F₂
  obtain ⟨e₁Fin, he₁Fin⟩ := exists_fin_equiv F₁
  obtain ⟨e₂Fin, he₂Fin⟩ := exists_fin_equiv F₂
  rw [extendedBottleneckDist_le_ofReal_iff hr]
  constructor
  · rintro ⟨_, μ, hpair, hleft, hright⟩
    have hEssL : ∀ i : {i : ι₁ // (F₁ i).2 = ⊤},
        ∃ j : {j : ι₂ // (F₂ j).2 = ⊤}, μ i.1 = some j.1 := fun ⟨i, hi⟩ ↦ by
      rcases hμ : μ i with _ | j
      · have htop := hleft i hμ
        rw [CategoryTheory.barDiagDist_def, hi] at htop
        exact absurd htop (not_le_of_gt ENNReal.ofReal_lt_top)
      · have hlt : CategoryTheory.barDist (F₁ i) (F₂ j) < ⊤ :=
          (hpair i j hμ).trans_lt ENNReal.ofReal_lt_top
        exact ⟨⟨j, (CategoryTheory.barDist_lt_top_iff.mp hlt).mp hi⟩, rfl⟩
    have hEssR : ∀ j : {j : ι₂ // (F₂ j).2 = ⊤},
        ∃ i : {i : ι₁ // (F₁ i).2 = ⊤}, μ.symm j.1 = some i.1 := fun ⟨j, hj⟩ ↦ by
      rcases hμ : μ.symm j with _ | i
      · have htop := hright j hμ
        rw [CategoryTheory.barDiagDist_def, hj] at htop
        exact absurd htop (not_le_of_gt ENNReal.ofReal_lt_top)
      · have hlt : CategoryTheory.barDist (F₁ i) (F₂ j) < ⊤ :=
          (hpair i j ((μ.eq_some_iff).mp hμ)).trans_lt ENNReal.ofReal_lt_top
        exact ⟨⟨i, (CategoryTheory.barDist_lt_top_iff.mp hlt).mpr hj⟩, rfl⟩
    let eqvEss : {i : ι₁ // (F₁ i).2 = ⊤} ≃ {j : ι₂ // (F₂ j).2 = ⊤} :=
      { toFun := fun i ↦ (hEssL i).choose
        invFun := fun j ↦ (hEssR j).choose
        left_inv := fun i ↦ Subtype.ext <| Option.some.inj <|
          (hEssR (hEssL i).choose).choose_spec.symm.trans
            ((μ.eq_some_iff).mpr (hEssL i).choose_spec)
        right_inv := fun j ↦ Subtype.ext <| Option.some.inj <|
          (hEssL (hEssR j).choose).choose_spec.symm.trans
            ((μ.eq_some_iff).mp (hEssR j).choose_spec) }
    let eqvFinCard : Fin D₁.essentialCard ≃ Fin D₂.essentialCard :=
      e₁Ess.symm.trans (eqvEss.trans e₂Ess)
    have hcard : D₁.essentialCard = D₂.essentialCard := by simpa using Fintype.card_congr eqvFinCard
    let σ : Equiv.Perm (Fin D₁.essentialCard) :=
      eqvFinCard.trans (finCongr hcard.symm)
    refine ⟨hcard, ?_, σ, fun k ↦ ?_⟩
    · let mFin : {i : ι₁ // ((F₁ i).1 : WithTop ℝ) < (F₁ i).2 ∧ (F₁ i).2 ≠ ⊤} ≃.
          {j : ι₂ // ((F₂ j).1 : WithTop ℝ) < (F₂ j).2 ∧ (F₂ j).2 ≠ ⊤} :=
        { toFun := fun i ↦ match μ i.1 with
            | none => none
            | some j => if hj : ((F₂ j).1 : WithTop ℝ) < (F₂ j).2 ∧ (F₂ j).2 ≠ ⊤ then
                some ⟨j, hj⟩ else none
          invFun := fun j ↦ match μ.symm j.1 with
            | none => none
            | some i => if hi : ((F₁ i).1 : WithTop ℝ) < (F₁ i).2 ∧ (F₁ i).2 ≠ ⊤ then
                some ⟨i, hi⟩ else none
          inv := fun i j ↦ by
            constructor <;> intro h
            · rcases hms : μ.symm j.1 with _ | i' <;> rw [hms] at h
              · cases h
              · dsimp only at h; split_ifs at h with hi'
                injection h with heq; subst heq
                rw [(μ.eq_some_iff).mp hms]; exact dite_eq_left j.2
            · rcases hmi : μ i.1 with _ | j' <;> rw [hmi] at h
              · cases h
              · dsimp only at h; split_ifs at h with hj'
                injection h with heq; subst heq
                rw [(μ.eq_some_iff).mpr hmi]; exact dite_eq_left i.2 }
      let m : Fin D₁.toPersistenceDiagram.card ≃. Fin D₂.toPersistenceDiagram.card :=
        { toFun := fun k ↦ (mFin (e₁Fin.symm k)).map e₂Fin
          invFun := fun l ↦ (mFin.symm (e₂Fin.symm l)).map e₁Fin
          inv := fun k l ↦ by
            simp only [Option.map_eq_some_iff, mFin.eq_some_iff]
            constructor
            · rintro ⟨a, ha, rfl⟩; exact ⟨e₂Fin.symm l, by simpa using ha, by simp⟩
            · rintro ⟨b, hb, rfl⟩; exact ⟨e₁Fin.symm k, by simpa using hb, by simp⟩ }
      rw [PaperLib.AlgebraicTopology.bottleneckDist_le_iff]
      refine ⟨m, (PaperLib.AlgebraicTopology.bottleneckMatchingCost_le_iff _ _ _ _).mpr
        ⟨hr, ?_, ?_, ?_⟩⟩
      · intro k l hkl
        rcases Option.map_eq_some_iff.mp hkl with ⟨j, hj, rfl⟩
        have hμ : μ (e₁Fin.symm k).1 = some j.1 := by
          change (match μ (e₁Fin.symm k).1 with | none => none | some j' => _) = some j at hj
          rcases hmi : μ (e₁Fin.symm k).1 with _ | j' <;> rw [hmi] at hj
          · cases hj
          · dsimp only at hj; split_ifs at hj with hj'
            injection hj with heq; exact congrArg (fun x ↦ some x.1) heq
        have hle := hpair (e₁Fin.symm k).1 j.1 hμ
        rw [← Equiv.apply_symm_apply e₁Fin k, he₁Fin (e₁Fin.symm k), he₂Fin j]
        have hF1 : F₁ (e₁Fin.symm k).1 = ((F₁ (e₁Fin.symm k).1).1,
            ((F₁ (e₁Fin.symm k).1).2.untop (e₁Fin.symm k).2.2 : WithTop ℝ)) := by ext <;> simp
        have hF2 : F₂ j.1 = ((F₂ j.1).1, ((F₂ j.1).2.untop j.2.2 : WithTop ℝ)) := by ext <;> simp
        rw [hF1, hF2, CategoryTheory.barDist_coe_coe, ENNReal.ofReal_le_ofReal_iff hr] at hle
        simpa [Prod.dist_eq, Real.dist_eq] using hle
      · intro k hk
        have hmFin : mFin (e₁Fin.symm k) = none := by
          cases h : mFin (e₁Fin.symm k) with
          | none => rfl
          | some j => simp [m, h] at hk
        rw [← Equiv.apply_symm_apply e₁Fin k, he₁Fin (e₁Fin.symm k)]
        set i := e₁Fin.symm k
        rw [dist_diagonalProj, abs_of_nonneg (sub_nonneg.mpr <| by
          rw [← WithTop.coe_le_coe, WithTop.coe_untop]; exact hF₁ i.1)]
        rcases hmi : μ i.1 with _ | j
        · have hle := hleft i.1 hmi
          have hF1 : F₁ i.1 = ((F₁ i.1).1, ((F₁ i.1).2.untop i.2.2 : WithTop ℝ)) := by ext <;> simp
          rwa [hF1, CategoryTheory.barDiagDist_coe, ENNReal.ofReal_le_ofReal_iff hr] at hle
        · refine barDiagDist_le_of_barDist_not_fin i.2.2 (hF₂ j) (fun hj ↦ ?_) hr
            (hpair i.1 j hmi)
          have : mFin i = some ⟨j, hj⟩ := by
            change (match μ i.1 with | none => none | some j' => _) = _
            rw [hmi]; exact dite_eq_left hj
          rw [hmFin] at this; cases this
      · intro l hl
        have hmFin : mFin.symm (e₂Fin.symm l) = none := by
          cases h : mFin.symm (e₂Fin.symm l) with
          | none => rfl
          | some i =>
              have hsome : m.symm l = some (e₁Fin i) := by
                change Option.map (⇑e₁Fin) (mFin.symm (e₂Fin.symm l)) = _; rw [h]; rfl
              rw [hl] at hsome; cases hsome
        rw [← Equiv.apply_symm_apply e₂Fin l, he₂Fin (e₂Fin.symm l)]
        set j := e₂Fin.symm l
        rw [dist_diagonalProj, abs_of_nonneg (sub_nonneg.mpr <| by
          rw [← WithTop.coe_le_coe, WithTop.coe_untop]; exact hF₂ j.1)]
        rcases hmj : μ.symm j.1 with _ | i
        · have hle := hright j.1 hmj
          have hF2 : F₂ j.1 = ((F₂ j.1).1, ((F₂ j.1).2.untop j.2.2 : WithTop ℝ)) := by ext <;> simp
          rwa [hF2, CategoryTheory.barDiagDist_coe, ENNReal.ofReal_le_ofReal_iff hr] at hle
        · refine barDiagDist_le_of_barDist_not_fin j.2.2 (hF₁ i) (fun hi ↦ ?_) hr
            (CategoryTheory.barDist_comm (F₁ i) (F₂ j.1) ▸ hpair i j.1 ((μ.eq_some_iff).mp hmj))
          have : mFin.symm j = some ⟨i, hi⟩ := by
            change (match μ.symm j.1 with | none => none | some i' => _) = _
            rw [hmj]; exact dite_eq_left hi
          rw [hmFin] at this; cases this
    · have hk1 : D₁.toEssentialFamily k = (F₁ (e₁Ess.symm k).1).1 := by
        rw [← he₁Ess (e₁Ess.symm k), Equiv.apply_symm_apply]
      rw [show finCongr hcard (σ k) = eqvFinCard k by simp [σ], hk1]
      simp only [eqvFinCard, Equiv.trans_apply]
      rw [he₂Ess (eqvEss (e₁Ess.symm k))]
      have hle := hpair (e₁Ess.symm k).1 (eqvEss (e₁Ess.symm k)).1
        (hEssL (e₁Ess.symm k)).choose_spec
      have hF1 : F₁ (e₁Ess.symm k).1 = ((F₁ (e₁Ess.symm k).1).1, ⊤) :=
        Prod.ext rfl (e₁Ess.symm k).2
      have hF2 : F₂ (eqvEss (e₁Ess.symm k)).1 = ((F₂ (eqvEss (e₁Ess.symm k)).1).1, ⊤) :=
        Prod.ext rfl (eqvEss (e₁Ess.symm k)).2
      rw [hF1, hF2, CategoryTheory.barDist_top_top, ENNReal.ofReal_le_ofReal_iff hr] at hle
      simpa [Real.norm_eq_abs] using hle
  · rintro ⟨hcard, hbot, σ, hσ⟩
    rw [PaperLib.AlgebraicTopology.bottleneckDist_le_iff] at hbot
    rcases hbot with ⟨m, hm⟩
    rw [PaperLib.AlgebraicTopology.bottleneckMatchingCost_le_iff] at hm
    rcases hm with ⟨_, hm_pair, hm_left, hm_right⟩
    let eqvEss : {i : ι₁ // (F₁ i).2 = ⊤} ≃ {j : ι₂ // (F₂ j).2 = ⊤} :=
      e₁Ess.trans ((σ.trans (finCongr hcard)).trans e₂Ess.symm)
    let mFin : {i : ι₁ // ((F₁ i).1 : WithTop ℝ) < (F₁ i).2 ∧ (F₁ i).2 ≠ ⊤} ≃.
        {j : ι₂ // ((F₂ j).1 : WithTop ℝ) < (F₂ j).2 ∧ (F₂ j).2 ≠ ⊤} :=
      { toFun := fun i ↦ (m (e₁Fin i)).map e₂Fin.symm
        invFun := fun j ↦ (m.symm (e₂Fin j)).map e₁Fin.symm
        inv := fun i j ↦ by
          simp only [Option.map_eq_some_iff, m.eq_some_iff]
          constructor
          · rintro ⟨a, ha, rfl⟩; exact ⟨e₂Fin j, by simpa using ha, by simp⟩
          · rintro ⟨b, hb, rfl⟩; exact ⟨e₁Fin i, by simpa using hb, by simp⟩ }
    let μ : ι₁ ≃. ι₂ :=
      { toFun := fun i ↦
          if hi : (F₁ i).2 = ⊤ then some (eqvEss ⟨i, hi⟩).1
          else if hfin : ((F₁ i).1 : WithTop ℝ) < (F₁ i).2 then
            (mFin ⟨i, hfin, hi⟩).map Subtype.val
          else none
        invFun := fun j ↦
          if hj : (F₂ j).2 = ⊤ then some (eqvEss.symm ⟨j, hj⟩).1
          else if hfin : ((F₂ j).1 : WithTop ℝ) < (F₂ j).2 then
            (mFin.symm ⟨j, hfin, hj⟩).map Subtype.val
          else none
        inv := fun i j ↦ by
          constructor <;> intro h
          · by_cases hj : (F₂ j).2 = ⊤
            · rw [dite_eq_left hj, Option.some.injEq] at h
              subst h
              have hi : (F₁ (eqvEss.symm ⟨j, hj⟩).1).2 = ⊤ := (eqvEss.symm ⟨j, hj⟩).2
              rw [dite_eq_left hi]; simp
            · rw [dite_eq_right hj] at h
              by_cases hjf : ((F₂ j).1 : WithTop ℝ) < (F₂ j).2
              · rw [dite_eq_left hjf] at h
                rcases Option.map_eq_some_iff.mp h with ⟨i', hi', rfl⟩
                rw [dite_eq_right i'.2.2, dite_eq_left i'.2.1]
                simp [mFin.eq_some_iff.mp hi']
              · rw [dite_eq_right hjf] at h; cases h
          · by_cases hi : (F₁ i).2 = ⊤
            · rw [dite_eq_left hi, Option.some.injEq] at h
              subst h
              have hj : (F₂ (eqvEss ⟨i, hi⟩).1).2 = ⊤ := (eqvEss ⟨i, hi⟩).2
              rw [dite_eq_left hj]; simp
            · rw [dite_eq_right hi] at h
              by_cases hif : ((F₁ i).1 : WithTop ℝ) < (F₁ i).2
              · rw [dite_eq_left hif] at h
                rcases Option.map_eq_some_iff.mp h with ⟨j', hj', rfl⟩
                rw [dite_eq_right j'.2.2, dite_eq_left j'.2.1]
                simp [mFin.eq_some_iff.mpr hj']
              · rw [dite_eq_right hif] at h; cases h }
    refine ⟨hr, μ, ?_, ?_, ?_⟩
    · intro i j hij
      by_cases hi : (F₁ i).2 = ⊤
      · have hij' : j = (eqvEss ⟨i, hi⟩).1 := by
          change (if hi' : (F₁ i).2 = ⊤ then some (eqvEss ⟨i, hi'⟩).1 else _) = some j at hij
          rw [dite_eq_left hi] at hij
          exact (Option.some.inj hij).symm
        subst hij'
        have hj : (F₂ (eqvEss ⟨i, hi⟩).1).2 = ⊤ := (eqvEss ⟨i, hi⟩).2
        have hF1 : F₁ i = ((F₁ i).1, ⊤) := Prod.ext rfl hi
        have hF2 : F₂ (eqvEss ⟨i, hi⟩).1 = ((F₂ (eqvEss ⟨i, hi⟩).1).1, ⊤) := Prod.ext rfl hj
        rw [hF1, hF2, CategoryTheory.barDist_top_top, ENNReal.ofReal_le_ofReal_iff hr]
        have hk := hσ (e₁Ess ⟨i, hi⟩)
        rw [he₁Ess ⟨i, hi⟩] at hk
        have h2 := he₂Ess (e₂Ess.symm (finCongr hcard (σ (e₁Ess ⟨i, hi⟩))))
        rw [Equiv.apply_symm_apply] at h2
        change _ = (F₂ (eqvEss ⟨i, hi⟩).1).1 at h2
        rw [← h2]
        simpa [Real.norm_eq_abs] using hk
      · by_cases hif : ((F₁ i).1 : WithTop ℝ) < (F₁ i).2
        · have hij' : (mFin ⟨i, hif, hi⟩).map Subtype.val = some j := by
            change (if hi' : _ then _ else if hif' : _ then _ else _) = some j at hij
            rwa [dite_eq_right hi, dite_eq_left hif] at hij
          rcases Option.map_eq_some_iff.mp hij' with ⟨j', hj', rfl⟩
          have hmkl : m (e₁Fin ⟨i, hif, hi⟩) = some (e₂Fin j') := by
            rcases Option.map_eq_some_iff.mp hj' with ⟨l, hl, hl_eq⟩
            have : e₂Fin j' = l := (e₂Fin.symm_apply_eq.mp hl_eq).symm
            rwa [this]
          have hdist := hm_pair _ _ hmkl
          rw [he₁Fin ⟨i, hif, hi⟩, he₂Fin j'] at hdist
          have hF1 : F₁ i = ((F₁ i).1, ((F₁ i).2.untop hi : WithTop ℝ)) := by ext <;> simp
          have hF2 : F₂ j'.1 = ((F₂ j'.1).1, ((F₂ j'.1).2.untop j'.2.2 : WithTop ℝ)) := by
            ext <;> simp
          rw [hF1, hF2, CategoryTheory.barDist_coe_coe, ENNReal.ofReal_le_ofReal_iff hr]
          simpa [Prod.dist_eq, Real.dist_eq] using hdist
        · exfalso
          change (if hi' : _ then _ else if hif' : _ then _ else none) = some j at hij
          rw [dite_eq_right hi, dite_eq_right hif] at hij
          cases hij
    · intro i hi_none
      by_cases hi : (F₁ i).2 = ⊤
      · exfalso; change (if hi' : _ then _ else _) = none at hi_none
        rw [dite_eq_left hi] at hi_none; cases hi_none
      · by_cases hif : ((F₁ i).1 : WithTop ℝ) < (F₁ i).2
        · have hm_none : m (e₁Fin ⟨i, hif, hi⟩) = none := by
            change (if hi' : _ then _ else if hif' : _ then _ else _) = none at hi_none
            rw [dite_eq_right hi, dite_eq_left hif, Option.map_eq_none_iff] at hi_none
            cases h : m (e₁Fin ⟨i, hif, hi⟩) with
            | none => rfl
            | some l =>
                have : mFin ⟨i, hif, hi⟩ = some (e₂Fin.symm l) := by simp [mFin, h]
                rw [hi_none] at this
                cases this
          have hdist := hm_left _ hm_none
          rw [he₁Fin ⟨i, hif, hi⟩, dist_diagonalProj, abs_of_nonneg (sub_nonneg.mpr <| by
            rw [← WithTop.coe_le_coe, WithTop.coe_untop]; exact hF₁ i)] at hdist
          dsimp only at hdist
          have hF1 : F₁ i = ((F₁ i).1, ((F₁ i).2.untop hi : WithTop ℝ)) := by ext <;> simp
          rw [hF1, CategoryTheory.barDiagDist_coe, ENNReal.ofReal_le_ofReal_iff hr]
          exact hdist
        · have hF1 : F₁ i = ((F₁ i).1, ((F₁ i).1 : WithTop ℝ)) :=
            Prod.ext rfl (le_antisymm (not_lt.mp hif) (hF₁ i))
          rw [hF1, CategoryTheory.barDiagDist_coe]; simp
    · intro j hj_none
      by_cases hj : (F₂ j).2 = ⊤
      · exfalso; change (if hj' : _ then _ else _) = none at hj_none
        rw [dite_eq_left hj] at hj_none; cases hj_none
      · by_cases hjf : ((F₂ j).1 : WithTop ℝ) < (F₂ j).2
        · have hm_none : m.symm (e₂Fin ⟨j, hjf, hj⟩) = none := by
            change (if hj' : _ then _ else if hjf' : _ then _ else _) = none at hj_none
            rw [dite_eq_right hj, dite_eq_left hjf, Option.map_eq_none_iff] at hj_none
            cases h : m.symm (e₂Fin ⟨j, hjf, hj⟩) with
            | none => rfl
            | some k =>
                have : mFin.symm ⟨j, hjf, hj⟩ = some (e₁Fin.symm k) := by
                  change Option.map (⇑e₁Fin.symm) (m.symm (e₂Fin ⟨j, hjf, hj⟩)) = _
                  rw [h]; rfl
                rw [hj_none] at this
                cases this
          have hdist := hm_right _ hm_none
          rw [he₂Fin ⟨j, hjf, hj⟩, dist_diagonalProj, abs_of_nonneg (sub_nonneg.mpr <| by
            rw [← WithTop.coe_le_coe, WithTop.coe_untop]; exact hF₂ j)] at hdist
          dsimp only at hdist
          have hF2 : F₂ j = ((F₂ j).1, ((F₂ j).2.untop hj : WithTop ℝ)) := by ext <;> simp
          rw [hF2, CategoryTheory.barDiagDist_coe, ENNReal.ofReal_le_ofReal_iff hr]
          exact hdist
        · have hF2 : F₂ j = ((F₂ j).1, ((F₂ j).1 : WithTop ℝ)) :=
            Prod.ext rfl (le_antisymm (not_lt.mp hjf) (hF₂ j))
          rw [hF2, CategoryTheory.barDiagDist_coe]; simp

/-- **Extended barcode-to-diagram bottleneck isometry**: for arbitrary finite barcodes
`B₁ : ι₁ → PersistenceInterval` and `B₂ : ι₂ → PersistenceInterval` (including unbounded rays
`[a, ∞)`), the intrinsic `BarcodeMatching` bottleneck distance on `ℝ × WithTop ℝ` equals
`extendedBottleneckDist` on `barcodeToExtendedDiagram`. -/
theorem barcodeBottleneckDist_eq_extendedBottleneckDist [Fintype ι₁] [Fintype ι₂]
    (B₁ : ι₁ → PersistenceInterval) (B₂ : ι₂ → PersistenceInterval) :
    CategoryTheory.barcodeBottleneckDist
        (barcodeExtendedFamily B₁) (barcodeExtendedFamily B₂) =
      extendedBottleneckDist (barcodeToExtendedDiagram B₁) (barcodeToExtendedDiagram B₂) := by
  have hiff (r : ℝ) (hr : 0 ≤ r) :
      CategoryTheory.BarcodeMatching
          (barcodeExtendedFamily B₁) (barcodeExtendedFamily B₂) r ↔
        extendedBottleneckDist (barcodeToExtendedDiagram B₁) (barcodeToExtendedDiagram B₂) ≤
          ENNReal.ofReal r := by
    rw [barcodeToExtendedDiagram_eq_extDiagramOfFamily,
      barcodeToExtendedDiagram_eq_extDiagramOfFamily]
    exact barcodeMatching_iff_extendedBottleneckDist_le
      (barcodeExtendedFamily B₁) (fun i ↦ coe_birth_le_death (B₁ i))
      (barcodeExtendedFamily B₂) (fun j ↦ coe_birth_le_death (B₂ j)) hr
  apply le_antisymm
  · rcases eq_or_ne
        (extendedBottleneckDist (barcodeToExtendedDiagram B₁) (barcodeToExtendedDiagram B₂))
        ⊤ with htop | hne
    · rw [htop]; exact le_top
    · have hne' :
          extendedBottleneckDist (barcodeToExtendedDiagram B₁) (barcodeToExtendedDiagram B₂) ≠
            (⊤ : ℝ≥0∞) := hne
      obtain ⟨δ, hδ⟩ := WithTop.ne_top_iff_exists.mp hne'
      have hle : extendedBottleneckDist
          (barcodeToExtendedDiagram B₁) (barcodeToExtendedDiagram B₂) ≤
          ENNReal.ofReal (δ : ℝ) :=
        le_of_eq (hδ.symm.trans ENNReal.ofReal_coe_nnreal.symm)
      exact (CategoryTheory.barcodeBottleneckDist_le_of_matching
        ((hiff (δ : ℝ) δ.coe_nonneg).mpr hle)).trans_eq
          (ENNReal.ofReal_coe_nnreal.trans hδ)
  · rw [CategoryTheory.barcodeBottleneckDist_def, le_sInf_iff]
    rintro _ ⟨δ, hδ, rfl⟩
    exact ((hiff (δ : ℝ) δ.coe_nonneg).mp hδ).trans_eq ENNReal.ofReal_coe_nnreal

/-- Identity of indiscernibles for `CategoryTheory.barcodeBottleneckDist` on finite barcodes:
distance vanishes if and only if the induced extended persistence diagrams coincide. -/
theorem barcodeBottleneckDist_eq_zero_iff [Fintype ι₁] [Fintype ι₂]
    (B₁ : ι₁ → PersistenceInterval) (B₂ : ι₂ → PersistenceInterval) :
    CategoryTheory.barcodeBottleneckDist
        (barcodeExtendedFamily B₁) (barcodeExtendedFamily B₂) = 0 ↔
      barcodeToExtendedDiagram B₁ = barcodeToExtendedDiagram B₂ := by
  rw [barcodeBottleneckDist_eq_extendedBottleneckDist, extendedBottleneckDist_eq_zero_iff]

/-- Essential rays `[a, ∞)` and `[b, ∞)` are never collapsed: their bottleneck distance equals
`ENNReal.ofReal |a - b|`. -/
theorem barcodeBottleneckDist_ici_ici (a b : ℝ) :
    CategoryTheory.barcodeBottleneckDist
        (barcodeExtendedFamily fun _ : Fin 1 ↦ PersistenceInterval.ici a)
        (barcodeExtendedFamily fun _ : Fin 1 ↦ PersistenceInterval.ici b) =
      ENNReal.ofReal |a - b| := by
  let F₁ := barcodeExtendedFamily fun _ : Fin 1 ↦ PersistenceInterval.ici a
  let F₂ := barcodeExtendedFamily fun _ : Fin 1 ↦ PersistenceInterval.ici b
  have hM : CategoryTheory.BarcodeMatching F₁ F₂ |a - b| := by
    refine ⟨abs_nonneg _, PEquiv.refl (Fin 1), ?_, ?_, ?_⟩
    · intro i j hij
      obtain rfl : i = j := Option.some.inj hij
      simp [F₁, F₂, barcodeExtendedFamily]
    · intro i hi; simp at hi
    · intro j hj; simp [PEquiv.symm_refl] at hj
  apply le_antisymm (CategoryTheory.barcodeBottleneckDist_le_of_matching hM)
  rw [CategoryTheory.barcodeBottleneckDist_def, le_sInf_iff]
  rintro _ ⟨δ, ⟨_, μ, hpair, hleft, _⟩, rfl⟩
  rcases hμ : μ 0 with _ | j
  · have htop := hleft 0 hμ
    simp [F₁, barcodeExtendedFamily] at htop
  · have hj : j = 0 := Subsingleton.elim j 0
    subst hj
    have hle := hpair 0 0 hμ
    simp only [F₁, F₂, barcodeExtendedFamily, intervalExtendedPoint_ici,
      CategoryTheory.barDist_top_top] at hle
    exact hle.trans_eq ENNReal.ofReal_coe_nnreal

/-- An essential ray `[a, ∞)` cannot be matched to the diagonal: its bottleneck distance to the
empty barcode is `⊤`. -/
theorem barcodeBottleneckDist_ici_empty (a : ℝ) :
    CategoryTheory.barcodeBottleneckDist
        (barcodeExtendedFamily fun _ : Fin 1 ↦ PersistenceInterval.ici a)
        (barcodeExtendedFamily (Fin.elim0 : Fin 0 → PersistenceInterval)) = ⊤ := by
  rw [CategoryTheory.barcodeBottleneckDist_eq_top_iff]
  rintro δ ⟨_, μ, hpair, hleft, _⟩
  have hμ : μ 0 = none := by
    cases h : μ 0 with
    | none => rfl
    | some j => exact Fin.elim0 j
  have htop := hleft 0 hμ
  simp [barcodeExtendedFamily] at htop

private lemma barcodeToExtendedDiagram_eq_ofPersistenceDiagram [Fintype ι]
    (B : ι → PersistenceInterval) (hB : ∀ i, BddAbove (B i).toSet) :
    barcodeToExtendedDiagram B =
      ExtendedPersistenceDiagram.ofPersistenceDiagram
        (barcodeToExtendedDiagram B).toPersistenceDiagram := by
  have hE : (barcodeToExtendedDiagram B).essentialCard = 0 := by
    rw [ExtendedPersistenceDiagram.essentialCard_eq_zero_iff, Multiset.eq_zero_iff_forall_notMem]
    intro b hb
    rw [ExtendedPersistenceDiagram.mem_essentialBirths] at hb
    unfold barcodeToExtendedDiagram at hb
    have hmem : (b, (⊤ : WithTop ℝ)) ∈ Finset.univ.val.map (barcodeExtendedFamily B) :=
      (Multiset.mem_filter.mp hb).1
    rcases Multiset.mem_map.mp hmem with ⟨i, _, hi⟩
    have htop : (B i).death = ⊤ := (Prod.ext_iff.mp hi).2
    exact (bddAbove_persistenceInterval_toSet_iff_death_ne_top (B i)).mp (hB i) htop
  rw [ExtendedPersistenceDiagram.ext_iff_toPersistenceDiagram_and_essentialBirths]
  refine ⟨by simp, ?_⟩
  simpa [ExtendedPersistenceDiagram.essentialCard_eq_zero_iff] using hE

private lemma toPlanarDiagramSpace_barcodeToExtendedDiagram [Fintype ι]
    (B : ι → PersistenceInterval) (hB : ∀ i, BddAbove (B i).toSet) :
    (barcodeToExtendedDiagram B).toPersistenceDiagram.toPlanarDiagramSpace =
      barcodeToPlanarDiagram B hB := by
  classical
  let D := (barcodeToExtendedDiagram B).toPersistenceDiagram
  have hoff : offDiagMultiset D.toFamily = offDiagMultiset (barcodeDiagramFamily B hB) := by
    ext q
    rw [offDiagMultiset_def, offDiagMultiset_def, Multiset.count_filter, Multiset.count_filter]
    split_ifs with hq
    · have hD : D.points = (barcodeToExtendedDiagram B).finitePoints :=
        ExtendedPersistenceDiagram.toPersistenceDiagram_points _
      rw [D.multiset_map_toFamily, hD, ExtendedPersistenceDiagram.finitePoints_def,
        count_finitePoints_eq_count_coe]
      change Multiset.count (q.1, (q.2 : WithTop ℝ))
          ((Finset.univ.val.map (barcodeExtendedFamily B)).filter
            fun p ↦ (p.1 : WithTop ℝ) < p.2) =
        Multiset.count q (Finset.univ.val.map (barcodeDiagramFamily B hB))
      rcases lt_trichotomy q.1 q.2 with hlt | heq | hgt
      · rw [Multiset.count_filter, ite_eq_left (WithTop.coe_lt_coe.mpr hlt),
          count_map_univ_eq_card, count_map_univ_eq_card]
        refine Fintype.card_congr <| Equiv.subtypeEquivRight fun i ↦ ?_
        have hdeath : (intervalRightEndpoint (B i) (hB i) : WithTop ℝ) = (B i).death :=
          coe_intervalRightEndpoint_eq_death (B i) (hB i)
        constructor <;> intro heq
        · ext
          · exact (Prod.ext_iff.mp heq).1
          · apply WithTop.coe_injective
            change (intervalRightEndpoint (B i) (hB i) : WithTop ℝ) = (q.2 : WithTop ℝ)
            rw [hdeath]
            exact (Prod.ext_iff.mp heq).2
        · ext
          · exact (Prod.ext_iff.mp heq).1
          · change (B i).death = (q.2 : WithTop ℝ)
            rw [← hdeath]
            exact congrArg (fun x : ℝ ↦ (x : WithTop ℝ)) (Prod.ext_iff.mp heq).2
      · exact absurd heq hq
      · rw [Multiset.count_filter, ite_eq_right (by simpa using hgt.le)]
        symm
        rw [Multiset.count_eq_zero]
        intro hm
        rcases Multiset.mem_map.mp hm with ⟨i, _, hi⟩
        have hle := isBirthDeathPair_intervalDiagramPoint (B i) (hB i)
        rw [isBirthDeathPair_iff] at hle
        change (barcodeDiagramFamily B hB i).1 ≤ (barcodeDiagramFamily B hB i).2 at hle
        rw [hi] at hle
        exact not_lt_of_ge hle hgt
    · rfl
  rw [PaperLib.AlgebraicTopology.PersistenceDiagram.toPlanarDiagramSpace_def,
    barcodeToPlanarDiagram, PlanarDiagramSpace.ofFamily_eq_ofFamily_iff,
    planarBottleneckDist_eq_zero_iff_offDiagMultiset_eq]
  exact hoff

/-- **Bounded barcode-to-persistence-diagram isometry**: for bounded finite barcodes `B₁` and `B₂`,
the quotient $L^\infty$ bottleneck distance in `PlanarDiagramSpace` coincides (via `ENNReal.ofReal`)
with the intrinsic `CategoryTheory.barcodeBottleneckDist`, and `barcodeToPlanarDiagram` identifies
barcodes with identical off-diagonal multisets. -/
theorem barcode_to_persistenceDiagram_isometry [Fintype ι₁] [Fintype ι₂]
    (B₁ : ι₁ → PersistenceInterval) (B₂ : ι₂ → PersistenceInterval)
    (hB₁ : ∀ i, BddAbove (B₁ i).toSet) (hB₂ : ∀ j, BddAbove (B₂ j).toSet) :
    ENNReal.ofReal (PlanarDiagramSpace.lInfBottleneckDist
        (barcodeToPlanarDiagram B₁ hB₁) (barcodeToPlanarDiagram B₂ hB₂)) =
      CategoryTheory.barcodeBottleneckDist
        (barcodeExtendedFamily B₁) (barcodeExtendedFamily B₂) ∧
    (barcodeToPlanarDiagram B₁ hB₁ = barcodeToPlanarDiagram B₂ hB₂ ↔
      offDiagMultiset (barcodeDiagramFamily B₁ hB₁) =
        offDiagMultiset (barcodeDiagramFamily B₂ hB₂)) := by
  constructor
  · rw [barcodeBottleneckDist_eq_extendedBottleneckDist,
      barcodeToExtendedDiagram_eq_ofPersistenceDiagram B₁ hB₁,
      barcodeToExtendedDiagram_eq_ofPersistenceDiagram B₂ hB₂,
      extendedBottleneckDist_ofPersistenceDiagram]
    congr 1
    let D₁ := (barcodeToExtendedDiagram B₁).toPersistenceDiagram
    let D₂ := (barcodeToExtendedDiagram B₂).toPersistenceDiagram
    have hbot_eq : PaperLib.AlgebraicTopology.bottleneckDist D₁ D₂ =
        PlanarDiagramSpace.lInfBottleneckDist D₁.toPlanarDiagramSpace D₂.toPlanarDiagramSpace := by
      rw [PaperLib.AlgebraicTopology.PersistenceDiagram.toPlanarDiagramSpace_def,
        PaperLib.AlgebraicTopology.PersistenceDiagram.toPlanarDiagramSpace_def,
        PlanarDiagramSpace.lInfBottleneckDist_ofFamily]
      apply le_antisymm
      · rw [← PaperLib.AlgebraicTopology.isDiagBottleneckMatched_iff_bottleneckDist_le,
          ← diagramBottleneckDist_le_iff_isDiagBottleneckMatched]
      · rw [diagramBottleneckDist_le_iff_isDiagBottleneckMatched,
          PaperLib.AlgebraicTopology.isDiagBottleneckMatched_iff_bottleneckDist_le]
    rw [← toPlanarDiagramSpace_barcodeToExtendedDiagram B₁ hB₁,
      ← toPlanarDiagramSpace_barcodeToExtendedDiagram B₂ hB₂, ← hbot_eq]
  · unfold barcodeToPlanarDiagram
    exact (PlanarDiagramSpace.ofFamily_eq_ofFamily_iff _ _).trans
      (planarBottleneckDist_eq_zero_iff_offDiagMultiset_eq _ _)

end BarcodeDiagramIsometry

/-! ### 3. $L^\infty$ Sublevel Filtration Interleaving -/

section SublevelInterleaving

open PaperLib.CategoryTheory

/-- Canonical $\|f - g\|_\infty$ sublevel-filtration interleaving data on bounded continuous
functions for both type-valued sublevel-set functors and subset-poset diagrams. -/
def sublevelFiltrationLinftyInterleaving {X : Type*} [TopologicalSpace X] (f g : X →ᵇ ℝ) :
    Interleaving (Preorder.sublevelSetFunctor f) (Preorder.sublevelSetFunctor g)
      (norm_nonneg (f - g)) ×
    Interleaving (sublevelPosetDiagram f) (sublevelPosetDiagram g) (norm_nonneg (f - g)) := by
  have hbound : ∀ x : X, |f x - g x| ≤ ‖f - g‖ := fun x ↦ by
    simpa [Real.norm_eq_abs] using BoundedContinuousFunction.norm_coe_le_norm (f - g) x
  refine ⟨interleavingSublevelSetFunctorOfAbsSubLe (norm_nonneg (f - g)) hbound,
    { φ := fun r ↦ homOfLE fun x hx ↦ by
        change g x ≤ r + ‖f - g‖
        linarith [show f x ≤ r from hx, (abs_sub_le_iff.mp (hbound x)).2]
      ψ := fun r ↦ homOfLE fun x hx ↦ by
        change f x ≤ r + ‖f - g‖
        linarith [show g x ≤ r from hx, (abs_sub_le_iff.mp (hbound x)).1]
      naturality_φ := fun _ ↦ Subsingleton.elim _ _
      naturality_ψ := fun _ ↦ Subsingleton.elim _ _
      φ_ψ := fun _ ↦ Subsingleton.elim _ _
      ψ_φ := fun _ ↦ Subsingleton.elim _ _ }⟩

/-- For any topological space $X$, `realInterleavingDist` on sublevel posets equals
$\|f - g\|_\infty$. -/
theorem realInterleavingDist_sublevelPoset_eq_norm {X : Type*} [TopologicalSpace X]
    (f g : X →ᵇ ℝ) :
    realInterleavingDist (sublevelPosetDiagram f) (sublevelPosetDiagram g) =
      ENNReal.ofReal ‖f - g‖ := by
  apply le_antisymm
  · let δ : ℝ≥0 := ⟨‖f - g‖, norm_nonneg (f - g)⟩
    rw [realInterleavingDist_def, ENNReal.ofReal_eq_coe_nnreal (norm_nonneg (f - g))]
    exact interleavingDist_le_of_interleaving (σ := Preorder.realShiftRay)
      (hσ := Preorder.monotone_realShiftRay) (δ := δ)
      (sublevelFiltrationLinftyInterleaving f g).2
  · rw [realInterleavingDist_def, interleavingDist_def, le_sInf_iff]
    rintro _ ⟨δ, hδ_mem, rfl⟩
    have hall := (nonempty_interleaving_sublevelPosetDiagram_iff f g δ.coe_nonneg).mp hδ_mem
    have hnorm : ‖f - g‖ ≤ (δ : ℝ) := (BoundedContinuousFunction.norm_le δ.coe_nonneg).mpr
      fun x ↦ by simpa [Real.norm_eq_abs] using hall x
    exact (ENNReal.ofReal_le_ofReal hnorm).trans_eq ENNReal.ofReal_coe_nnreal

/-- **$L^\infty$ sublevel-filtration interleaving theorem**: for any bounded continuous functions
$f, g : X \to_b \mathbb{R}$, both sublevel-set functors and subset-poset diagrams admit
$\|f - g\|_\infty$-interleavings and `realInterleavingDist` equals `ENNReal.ofReal ‖f - g‖`. -/
theorem sublevelFiltration_linfty_interleaving {X : Type*} [TopologicalSpace X] (f g : X →ᵇ ℝ) :
    Nonempty (Interleaving (Preorder.sublevelSetFunctor f) (Preorder.sublevelSetFunctor g)
      (norm_nonneg (f - g))) ∧
    Nonempty (Interleaving (sublevelPosetDiagram f) (sublevelPosetDiagram g)
      (norm_nonneg (f - g))) ∧
    realInterleavingDist (sublevelPosetDiagram f) (sublevelPosetDiagram g) =
      ENNReal.ofReal ‖f - g‖ :=
  ⟨⟨(sublevelFiltrationLinftyInterleaving f g).1⟩,
    ⟨(sublevelFiltrationLinftyInterleaving f g).2⟩,
    realInterleavingDist_sublevelPoset_eq_norm f g⟩

end SublevelInterleaving

/-! ### 4. Strict Metric Hierarchy and Cross-Wasserstein Sharpness Witnesses -/

section Witnesses

/-- Positive witness exhibiting strict separation $d_\infty < W_2 < W_1$ and interpolation. -/
private theorem strict_hierarchy_and_stability_witness :
    let D₁ : Fin 2 → ℝ × ℝ := ![(0, 2), (0, 2)]
    let D₂ : Fin 0 → ℝ × ℝ := Fin.elim0
    diagramBottleneckDist D₁ D₂ = 1 ∧
      diagramWassersteinDist 2 D₁ D₂ < diagramWassersteinDist 1 D₁ D₂ ∧
      diagramBottleneckDist D₁ D₂ < diagramWassersteinDist 2 D₁ D₂ ∧
      diagramWassersteinDist 2 D₁ D₂ ^ (2 : ℝ) ≤
        diagramBottleneckDist D₁ D₂ ^ (1 : ℝ) *
          (diagramTotalPersistence 1 D₁ + diagramTotalPersistence 1 D₂) := by
  intro D₁ D₂
  have hm0 (m : Fin 2 ≃. Fin 0) (i : Fin 2) : m i = none := by
    cases h : m i with
    | none => rfl
    | some j => exact j.elim0
  have hd1 (i : Fin 2) : dist (D₁ i) (diagonalProj (D₁ i)) = 1 := by
    fin_cases i <;>
      (change dist (0, 2) (diagonalProj (0, 2)) = 1; rw [dist_diagonalProj]; norm_num)
  have hsum (p : ℝ) (m : Fin 2 ≃. Fin 0) : diagramWassersteinPowSum p D₁ D₂ m = 2 := by
    rw [diagramWassersteinPowSum_def, Fin.sum_univ_two, Fin.sum_univ_zero, add_zero,
      diagramBottleneckLeftCost_of_eq_none _ _ _ (hm0 m 0),
      diagramBottleneckLeftCost_of_eq_none _ _ _ (hm0 m 1), hd1 0, hd1 1, Real.one_rpow]
    norm_num
  have hw (p : ℝ) : diagramWassersteinDist p D₁ D₂ = (2 : ℝ) ^ p⁻¹ := by
    obtain ⟨m, hm⟩ := exists_pequiv_diagramWassersteinCost_eq p D₁ D₂
    rw [← hm, diagramWassersteinCost_def, hsum p m]
  have hbot : diagramBottleneckDist D₁ D₂ = 1 := by
    obtain ⟨m, hm⟩ := exists_pequiv_diagramBottleneckCost_eq D₁ D₂
    rw [← hm]
    refine le_antisymm (diagramBottleneckCost_le_of_bounds zero_le_one
      (fun _ j _ ↦ j.elim0) (fun i _ ↦ (hd1 i).le) (fun j _ ↦ j.elim0)) ?_
    have hle := diagramBottleneckLeftCost_le_diagramBottleneckCost D₁ D₂ m 0
    rwa [diagramBottleneckLeftCost_of_eq_none _ _ _ (hm0 m 0), hd1 0] at hle
  have hw2 : diagramWassersteinDist 2 D₁ D₂ = Real.sqrt 2 := by
    rw [hw 2, Real.sqrt_eq_rpow, one_div]
  have hw1 : diagramWassersteinDist 1 D₁ D₂ = 2 := by
    rw [hw 1, inv_one, Real.rpow_one]
  have hlt1 : Real.sqrt 2 < 2 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  have hgt1 : 1 < Real.sqrt 2 := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  refine ⟨hbot, by linarith, by linarith, ?_⟩
  simpa [show (2 : ℝ) - 1 = 1 by norm_num] using
    diagramWasserstein_interpolation_le (q := 1) (p := 2) zero_lt_one one_le_two D₁ D₂

/-- Sharpness counterexample on `Fin 8`: replacing total persistence by $W_1(D_1, D_2)$ in
`diagramWasserstein_interpolation_le` fails ($d_\infty \le 1$, $W_1 \le 6$, $W_2^2 \ge 8$). -/
theorem naive_cross_wasserstein_counterexample :
    let D₁ : Fin 8 → ℝ × ℝ := fun k ↦ ((k : ℝ), (k : ℝ) + 6)
    let D₂ : Fin 8 → ℝ × ℝ := fun k ↦ ((k : ℝ) + 1, (k : ℝ) + 7)
    diagramBottleneckDist D₁ D₂ ≤ 1 ∧ diagramWassersteinDist 1 D₁ D₂ ≤ 6 ∧
      diagramBottleneckDist D₁ D₂ * diagramWassersteinDist 1 D₁ D₂ <
        diagramWassersteinDist 2 D₁ D₂ ^ (2 : ℝ) := by
  intro D₁ D₂
  -- Step 1: Upper-bound `d_∞(D₁, D₂) ≤ 1` using the identity bijection.
  have hbot : diagramBottleneckDist D₁ D₂ ≤ 1 :=
    (diagramBottleneckDist_le_diagramBottleneckCost D₁ D₂ (PEquiv.refl (Fin 8))).trans
      (diagramBottleneckCost_le_of_bounds zero_le_one
        (fun i j hij ↦ by
          simp only [PEquiv.refl_apply, Option.some.injEq] at hij
          subst hij
          rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
          dsimp [D₁, D₂]
          rw [show |(i : ℝ) - ((i : ℝ) + 1)| = 1 by ring_nf; norm_num,
              show |((i : ℝ) + 6) - ((i : ℝ) + 7)| = 1 by ring_nf; norm_num]
          norm_num)
        (fun _ hi ↦ by simp at hi) (fun _ hj ↦ by simp [PEquiv.symm_refl] at hj))
  -- Step 2: Upper-bound `W_1(D₁, D₂) ≤ 6` by shifting `i ↦ i - 1` and projecting endpoints.
  let invOv : Fin 8 → Option (Fin 8) := fun j ↦ if h : j.1 + 1 < 8 then some ⟨j.1 + 1, h⟩ else none
  let mOverlap : Fin 8 ≃. Fin 8 :=
    { toFun := fun i ↦ if h : 0 < i.1 then some ⟨i.1 - 1, by omega⟩ else none
      invFun := invOv
      inv := fun i j ↦ by
        dsimp only [invOv]
        constructor <;> intro h
        · split_ifs at h with hj
          injection h with heq
          subst heq
          simp
        · rcases i with ⟨_ | k, hk⟩
          · simp at h
          · simp only [Nat.succ_pos', ↓reduceDIte, Option.some.injEq] at h
            subst h
            rw [dite_eq_left (by dsimp; omega)]
            rfl }
  have hw1 : diagramWassersteinDist 1 D₁ D₂ ≤ 6 := by
    refine (diagramWassersteinDist_le_diagramWassersteinCost 1 D₁ D₂ mOverlap).trans ?_
    rw [diagramWassersteinCost_def, inv_one, Real.rpow_one,
      ← sum_matchingTerm_rpow zero_lt_one D₁ D₂ mOverlap, Fintype.sum_sum_type]
    have hL : (∑ i : Fin 8, matchingTerm D₁ D₂ mOverlap (.inl i) ^ (1 : ℝ)) = 3 := by
      have hterm (i : Fin 8) : matchingTerm D₁ D₂ mOverlap (.inl i) ^ (1 : ℝ) =
          if i = 0 then 3 else 0 := by
        rw [Real.rpow_one]
        dsimp [matchingTerm]
        by_cases hi0 : i = 0
        · subst hi0
          rw [diagramBottleneckLeftCost_of_eq_none _ _ _ rfl, dist_diagonalProj]
          dsimp [D₁]
          norm_num
        · have hpos : 0 < i.1 := Nat.pos_of_ne_zero fun h ↦ hi0 (Fin.ext h)
          rw [diagramBottleneckLeftCost_of_eq_some _ _ _ (dite_eq_left hpos), ite_eq_right hi0]
          have hc : ((i.1 - 1 : ℕ) : ℝ) + 1 = (i.1 : ℝ) := mod_cast Nat.sub_add_cancel hpos
          rw [show D₁ i = D₂ ⟨i.1 - 1, by omega⟩ by ext <;> dsimp [D₁, D₂] <;> linarith, dist_self]
      simp_rw [hterm]
      simp
    have hR : (∑ j : Fin 8, matchingTerm D₁ D₂ mOverlap (.inr j) ^ (1 : ℝ)) = 3 := by
      have hterm (j : Fin 8) : matchingTerm D₁ D₂ mOverlap (.inr j) ^ (1 : ℝ) =
          if j = (7 : Fin 8) then 3 else 0 := by
        rw [Real.rpow_one]
        dsimp [matchingTerm]
        rw [show mOverlap.symm j = invOv j from rfl]
        by_cases hj7 : j = (7 : Fin 8)
        · subst hj7
          rw [show invOv (7 : Fin 8) = none from dite_eq_right (by decide),
            ite_eq_left rfl, dist_diagonalProj]
          dsimp [D₂]
          norm_num
        · have hlt : j.1 + 1 < 8 := by
            have : j.1 ≠ 7 := fun h ↦ hj7 (Fin.ext h)
            omega
          rw [show invOv j = some ⟨j.1 + 1, hlt⟩ from dite_eq_left hlt, ite_eq_right hj7]
      simp_rw [hterm]
      simp
    linarith [hL, hR]
  -- Step 3: Lower-bound `W_2(D₁, D₂)^2 ≥ 8` by total-bijection variance vs unmatched diagonal cost.
  have hw2_sq : 8 ≤ diagramWassersteinDist 2 D₁ D₂ ^ (2 : ℝ) := by
    obtain ⟨m, hm⟩ := exists_pequiv_diagramWassersteinCost_eq 2 D₁ D₂
    rw [← hm, diagramWassersteinCost_def,
      Real.rpow_inv_rpow (diagramWassersteinPowSum_nonneg 2 D₁ D₂ m) two_ne_zero,
      ← sum_matchingTerm_rpow zero_lt_two D₁ D₂ m, Fintype.sum_sum_type]
    have hR_nn := Finset.sum_nonneg fun j (_ : j ∈ Finset.univ) ↦
      Real.rpow_nonneg (matchingTerm_nonneg D₁ D₂ m (.inr j)) 2
    by_cases htot : ∀ i : Fin 8, (m i).isSome
    · let f : Fin 8 → Fin 8 := fun i ↦ (m i).get (htot i)
      have hf_some (i : Fin 8) : m i = some (f i) := (Option.some_get (htot i)).symm
      have hf_inj : Function.Injective f := fun i₁ i₂ h ↦ Option.some.inj
        (((m.eq_some_iff).mpr (hf_some i₁)).symm.trans (h ▸ (m.eq_some_iff).mpr (hf_some i₂)))
      let σ : Equiv.Perm (Fin 8) := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf_inj)
      have hsum_diff : (∑ i : Fin 8, ((D₂ (σ i)).1 - (D₁ i).1)) = 8 := by
        rw [Finset.sum_sub_distrib, Equiv.sum_comp σ (fun j ↦ (D₂ j).1)]
        dsimp [D₁, D₂]
        rw [Finset.sum_add_distrib]
        simp
      have hsq_ge : 0 ≤ ∑ i : Fin 8, ((D₂ (σ i)).1 - (D₁ i).1 - 1) ^ 2 :=
        Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
      have hexp : (∑ i : Fin 8, ((D₂ (σ i)).1 - (D₁ i).1 - 1) ^ 2) =
          (∑ i : Fin 8, ((D₂ (σ i)).1 - (D₁ i).1) ^ 2) - 8 := by
        have hlin (i : Fin 8) : ((D₂ (σ i)).1 - (D₁ i).1 - 1) ^ 2 =
            ((D₂ (σ i)).1 - (D₁ i).1) ^ 2 - 2 * ((D₂ (σ i)).1 - (D₁ i).1) + 1 := by ring
        simp_rw [hlin, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hsum_diff]
        simp
        ring
      have hsum_sq : 8 ≤ ∑ i : Fin 8, matchingTerm D₁ D₂ m (.inl i) ^ (2 : ℝ) :=
        (by linarith : (8 : ℝ) ≤ ∑ i, ((D₂ (σ i)).1 - (D₁ i).1) ^ 2).trans
          (Finset.sum_le_sum fun i _ ↦ by
            dsimp [matchingTerm]
            rw [diagramBottleneckLeftCost_of_eq_some _ _ _ (hf_some i),
              Real.rpow_two, ← sq_abs ((D₂ (σ i)).1 - (D₁ i).1)]
            refine pow_le_pow_left₀ (abs_nonneg _) ?_ 2
            change |(D₂ (f i)).1 - (D₁ i).1| ≤ dist (D₁ i) (D₂ (f i))
            rw [abs_sub_comm, Prod.dist_eq, Real.dist_eq]
            exact le_max_left _ _)
      linarith
    · push Not at htot
      obtain ⟨i₀, hi₀_not⟩ := htot
      have hi₀ : m i₀ = none := Option.not_isSome_iff_eq_none.mp hi₀_not
      have hterm : matchingTerm D₁ D₂ m (.inl i₀) ^ (2 : ℝ) = 9 := by
        dsimp [matchingTerm]
        rw [diagramBottleneckLeftCost_of_eq_none _ _ _ hi₀, dist_diagonalProj, Real.rpow_two]
        dsimp [D₁]
        norm_num
      have hL_ge := Finset.single_le_sum
        (f := fun i : Fin 8 ↦ matchingTerm D₁ D₂ m (.inl i) ^ (2 : ℝ))
        (fun i _ ↦ Real.rpow_nonneg (matchingTerm_nonneg D₁ D₂ m (.inl i)) 2) (Finset.mem_univ i₀)
      linarith
  have hmul : diagramBottleneckDist D₁ D₂ * diagramWassersteinDist 1 D₁ D₂ ≤ 1 * 6 :=
    mul_le_mul hbot hw1 (diagramWassersteinDist_nonneg 1 D₁ D₂) zero_le_one
  exact ⟨hbot, hw1, by linarith⟩

end Witnesses

end PaperLib.AlgebraicTopology.PersistentHomology.StabilityInterop
