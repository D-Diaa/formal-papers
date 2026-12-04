/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.MeasureTheory.Geometric.PackingMeasure
public import Mathlib.Analysis.Normed.Lp.PiLp

import PaperLib.MeasureTheory.Geometric.WeightedContent
import PaperLib.Topology.MetricSpace.ProductBoxDimension

/-!
# Product Hausdorff, Packing, and Upper Box-Counting Dimension Bounds

This module establishes the fundamental product inequalities for Hausdorff dimension, packing
dimension, and upper box-counting dimension on arbitrary metric and pseudometric spaces, together
with their finite-product extensions to $\ell^\infty$ products and Euclidean $\ell^2$ spaces
`PiLp 2`, proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

Building on Howroyd's weighted Hausdorff content product inequality
$\mathcal{H}^s_w(E)\,\mathcal{H}^u_w(F) \le \mathcal{H}^{s+u}_w(E \times F)$, we prove Howroyd's
lower bound $\dim_{\mathrm{H}}(E) + \dim_{\mathrm{H}}(F) \le \dim_{\mathrm{H}}(E \times F)$ for
nonempty subsets of metric spaces. Passing from finite packing pre-measure to upper box-counting
dimension and decomposing along countable covers, we prove Tricot's subadditivity upper bound
$\dim_{\mathrm{P}}(E \times F) \le \dim_{\mathrm{P}}(E) + \dim_{\mathrm{P}}(F)$ on arbitrary
pseudometric spaces, combine it with Tricot's dimension hierarchy on products, extend all three
product inequalities by induction and bi-Lipschitz equivalence to finite products
$\prod_{k=0}^{m-1} E_k$ and their `PiLp 2` embeddings, and evaluate all three dimensions on the
unit square $[0, 1]^2$ and unit $m$-cube $[0, 1]^m$.

## Main results

- `MeasureTheory.le_dimH_prod`: Howroyd's Hausdorff dimension product lower bound
  $\dim_{\mathrm{H}}(E) + \dim_{\mathrm{H}}(F) \le \dim_{\mathrm{H}}(E \times F)$ for nonempty
  subsets $E \subseteq X$ and $F \subseteq Y$.
- `Metric.packingDim_prod_le`: Tricot's packing dimension product upper bound
  $\dim_{\mathrm{P}}(E \times F) \le \dim_{\mathrm{P}}(E) + \dim_{\mathrm{P}}(F)$ on
  pseudometric spaces.
- `MeasureTheory.dimH_prod_le_packingDim_prod`, `MeasureTheory.dimH_prod_le_upperBoxDim_prod`:
  comparison inequalities $\dim_{\mathrm{H}}(E \times F) \le \dim_{\mathrm{P}}(E \times F) \le
  \overline{\dim}_{\mathrm{B}}(E \times F)$.
- `MeasureTheory.sum_dimH_le_dimH_pi`, `MeasureTheory.sum_dimH_le_dimH_piLp`,
  `Metric.packingDim_pi_le_sum`, `Metric.packingDim_piLp_le_sum`,
  `Metric.upperBoxDim_pi_le_sum`, `Metric.upperBoxDim_piLp_le_sum`: finite-product inequalities
  over `Fin m` in both the $\ell^\infty$ product metric and the Euclidean $\ell^2$ metric
  `PiLp 2`.
- `MeasureTheory.dimH_and_packingDim_and_upperBoxDim_Icc_prod`,
  `MeasureTheory.dimH_and_packingDim_and_upperBoxDim_piLp_Icc`: exact evaluations on $[0, 1]^2$
  and $[0, 1]^m \subseteq \mathrm{PiLp}\;2\;(\mathrm{Fin}\;m \to \mathbb{R})$.

## References

- J. D. Howroyd, *On Dimension and on the Existence of Sets of Finite Positive Hausdorff Measure*,
  Proc. London Math. Soc. (3) 70 (1995), no. 3, 581–604, `doi:10.1112/plms/s3-70.3.581`.
- J. D. Howroyd, *On Hausdorff and packing dimension of product spaces*, Math. Proc. Cambridge
  Philos. Soc. 119 (1996), no. 4, 715–727, `doi:10.1017/s0305004100074545`.
- C. Tricot, *Two definitions of fractional dimension*, Math. Proc. Cambridge Philos. Soc. 91
  (1982), no. 1, 57–74, `doi:10.1017/s0305004100059119`.
- K. J. Falconer, *Fractal Geometry: Mathematical Foundations and Applications*, 2nd ed., Wiley,
  2003, `doi:10.1002/0470013850`.
- P. Mattila, *Geometry of Sets and Measures in Euclidean Spaces*, Cambridge Stud. Adv. Math.,
  vol. 44, Cambridge University Press, 1995, `doi:10.1017/CBO9780511623813`,
  `ISBN 0-521-46576-1`.
- C. J. Bishop and Y. Peres, *Fractals in Probability and Analysis*, Cambridge Stud. Adv. Math.,
  vol. 162, Cambridge University Press, 2016, `doi:10.1017/9781316460238`.

## Tags

Hausdorff dimension, packing dimension, box-counting dimension, product space, Howroyd, Tricot
-/

public section

open Filter Function Metric Set
open scoped ENNReal NNReal Topology

/-! ### Howroyd's Hausdorff Dimension Product Lower Bound -/

namespace MeasureTheory

section HausdorffProductLowerBound

private lemma weightedHausdorffContent_zero_ne_zero_of_nonempty
    {X : Type*} [MetricSpace X] {E : Set X} (hE : E.Nonempty) :
    weightedHausdorffContent 0 E ≠ 0 := by
  obtain ⟨z₀, hz₀⟩ := hE
  have h1 : (1 : ℝ≥0∞) ≤ weightedHausdorffContent 0 E := by
    rw [weightedHausdorffContent_def, iSup_pos ⟨z₀, hz₀⟩]
    refine le_iInf fun w ↦ le_iInf fun x ↦ le_iInf fun r ↦ le_iInf fun _ ↦ le_iInf fun hcov ↦ ?_
    calc (1 : ℝ≥0∞)
        ≤ ∑' i : ℕ, (closedBall (x i) (r i)).indicator (fun _ ↦ w i) z₀ := hcov z₀ hz₀
      _ ≤ ∑' i : ℕ, w i := tsum_le_tsum fun i ↦ Set.indicator_le_self _ _ z₀
      _ = ∑' i : ℕ, w i * ENNReal.ofReal (r i ^ (0 : ℝ)) := by simp
  exact ne_of_gt (zero_lt_one.trans_le h1)

private lemma weightedHausdorffContent_ne_zero_of_nonempty_of_lt_or_zero
    {X : Type*} [MetricSpace X] {E : Set X} (hE : E.Nonempty) {s : ℝ≥0}
    (hs : s = 0 ∨ (s : ℝ≥0∞) < dimH E) :
    weightedHausdorffContent (s : ℝ) E ≠ 0 := by
  rcases hs with rfl | hlt
  · exact weightedHausdorffContent_zero_ne_zero_of_nonempty hE
  · exact weightedHausdorffContent_ne_zero_of_lt_dimH hlt

private lemma le_dimH_prod_of_nnreal {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    {E : Set X} {F : Set Y} (hE : E.Nonempty) (hF : F.Nonempty) {s t : ℝ≥0}
    (hs : s = 0 ∨ (s : ℝ≥0∞) < dimH E) (ht : t = 0 ∨ (t : ℝ≥0∞) < dimH F) :
    (s : ℝ≥0∞) + (t : ℝ≥0∞) ≤ dimH (E ×ˢ F) := by
  borelize (X × Y)
  have hwE := weightedHausdorffContent_ne_zero_of_nonempty_of_lt_or_zero hE hs
  have hwF := weightedHausdorffContent_ne_zero_of_nonempty_of_lt_or_zero hF ht
  have hprod_ne : weightedHausdorffContent ((s + t : ℝ≥0) : ℝ) (E ×ˢ F) ≠ 0 := by
    intro hzero
    have hmul0 : weightedHausdorffContent (s : ℝ) E * weightedHausdorffContent (t : ℝ) F = 0 := by
      rw [NNReal.coe_add] at hzero
      exact le_antisymm ((weightedHausdorffContent_prod_le (s : ℝ) (t : ℝ) E F).trans_eq hzero)
        zero_le
    rcases mul_eq_zero.mp hmul0 with hE0 | hF0
    · exact hwE hE0
    · exact hwF hF0
  have hH_ne : μH[((s + t : ℝ≥0) : ℝ)] (E ×ˢ F) ≠ 0 := fun hH0 ↦
    hprod_ne (le_antisymm
      ((weightedHausdorffContent_le_hausdorffMeasure (s + t).coe_nonneg (E ×ˢ F)).trans_eq hH0)
      zero_le)
  simpa only [ENNReal.coe_add] using le_dimH_of_hausdorffMeasure_ne_zero hH_ne

private lemma eq_iSup_lt (a : ℝ≥0∞) :
    a = ⨆ s : {s : ℝ≥0 // (s : ℝ≥0∞) < a}, (s.1 : ℝ≥0∞) := by
  refine le_antisymm (le_of_forall_lt_imp_le_of_dense fun b hb ↦ ?_) (iSup_le fun s ↦ s.2.le)
  obtain ⟨s, hbs, hsa⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hb
  exact hbs.le.trans
    (le_iSup (fun u : {u : ℝ≥0 // (u : ℝ≥0∞) < a} ↦ (u.1 : ℝ≥0∞)) ⟨s, hsa⟩)

/-- **Howroyd's Product Inequality**: for any nonempty subsets $E \subseteq X$ and $F \subseteq Y$
of metric spaces,
$\dim_{\mathrm{H}}(E) + \dim_{\mathrm{H}}(F) \le \dim_{\mathrm{H}}(E \times F)$. -/
theorem le_dimH_prod {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    (E : Set X) (F : Set Y) (hE : E.Nonempty) (hF : F.Nonempty) :
    dimH E + dimH F ≤ dimH (E ×ˢ F) := by
  rcases eq_or_lt_of_le (zero_le : (0 : ℝ≥0∞) ≤ dimH E) with hE0 | hEpos
  · rw [← hE0, zero_add]
    rcases eq_or_ne (dimH F) 0 with hF0 | _
    · rw [hF0]; exact zero_le
    · rw [eq_iSup_lt (dimH F)]
      refine iSup_le fun t ↦ ?_
      simpa using le_dimH_prod_of_nnreal hE hF (Or.inl rfl) (Or.inr t.2)
  · rcases eq_or_lt_of_le (zero_le : (0 : ℝ≥0∞) ≤ dimH F) with hF0 | hFpos
    · rw [← hF0, add_zero, eq_iSup_lt (dimH E)]
      refine iSup_le fun s ↦ ?_
      simpa using le_dimH_prod_of_nnreal hE hF (Or.inr s.2) (Or.inl rfl)
    · have : Nonempty {s : ℝ≥0 // (s : ℝ≥0∞) < dimH E} := ⟨⟨0, by simpa using hEpos⟩⟩
      have : Nonempty {t : ℝ≥0 // (t : ℝ≥0∞) < dimH F} := ⟨⟨0, by simpa using hFpos⟩⟩
      rw [eq_iSup_lt (dimH E), eq_iSup_lt (dimH F), ENNReal.iSup_add]
      refine iSup_le fun s ↦ ?_
      rw [ENNReal.add_iSup]
      refine iSup_le fun t ↦ ?_
      exact le_dimH_prod_of_nnreal hE hF (Or.inr s.2) (Or.inr t.2)

end HausdorffProductLowerBound

end MeasureTheory

/-! ### Tricot's Packing Dimension Product Upper Bound -/

namespace Metric

section PackingProductUpperBound

private lemma coveringNumber_mul_rpow_le_of_packingPreMeasureAux_lt_top
    {X : Type*} [PseudoMetricSpace X] {s : ℝ≥0} {δ₀ : ℝ}
    {M : ℝ≥0∞} (hM_top : M ≠ ⊤) {A : Set X}
    (haux : MeasureTheory.packingPreMeasureAux (s : ℝ) δ₀ A ≤ M)
    {ε : ℝ≥0} (hε0 : 0 < ε) (hε_le : (ε : ℝ) ≤ 2 * δ₀) :
    (coveringNumber ε A : ℝ≥0∞) * ENNReal.ofReal (ε : ℝ) ^ (s : ℝ) ≤ M := by
  classical
  have hε_pos : (0 : ℝ) < ε := NNReal.coe_pos.mpr hε0
  have hc_pos : 0 < ENNReal.ofReal (ε : ℝ) ^ (s : ℝ) :=
    ENNReal.rpow_pos (ENNReal.ofReal_pos.mpr hε_pos) ENNReal.ofReal_ne_top
  have hfin_bound : ∀ F : Finset X, (F : Set X) ⊆ A →
      IsSeparated (ε : ℝ≥0∞) (F : Set X) →
      (F.card : ℝ≥0∞) * ENNReal.ofReal (ε : ℝ) ^ (s : ℝ) ≤ M := by
    intro F hFA hF_sep
    let e : Fin F.card ≃ F := (Finset.equivFin F).symm
    let x : Fin F.card → X := fun i ↦ (e i).1
    have hp : IsClosedBallPacking δ₀ A x (fun _ ↦ (ε : ℝ) / 2) := by
      refine ⟨fun i ↦ hFA (e i).2, fun _ ↦ ⟨half_pos hε_pos, by linarith⟩,
        fun i j hij ↦ disjoint_left.mpr fun z hzi hzj ↦ ?_⟩
      rw [mem_closedBall] at hzi hzj
      have hx_ne : x i ≠ x j := (Subtype.val_injective.comp e.injective).ne hij
      have hsep_ij : (ε : ℝ≥0∞) < edist (x i) (x j) := hF_sep (e i).2 (e j).2 hx_ne
      rw [edist_dist, ← ENNReal.ofReal_coe_nnreal] at hsep_ij
      have hε_lt := (ENNReal.ofReal_lt_ofReal_iff'.mp hsep_ij).1
      have htri := dist_triangle (x i) z (x j)
      rw [dist_comm (x i) z] at htri
      linarith
    have hsum : (F.card : ℝ≥0∞) * ENNReal.ofReal (ε : ℝ) ^ (s : ℝ) =
        ∑ _ : Fin F.card, ENNReal.ofReal (2 * ((ε : ℝ) / 2)) ^ (s : ℝ) := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        mul_div_cancel₀ (ε : ℝ) two_ne_zero]
    exact (hsum ▸ MeasureTheory.le_packingPreMeasureAux_of_isClosedBallPacking hp).trans haux
  have hpack_ne_top : packingNumber ε A ≠ ⊤ := by
    by_contra htop
    obtain ⟨N, hN⟩ := ENNReal.exists_nat_mul_gt hc_pos.ne' hM_top
    have hlt_pack : (N : ℕ∞) < packingNumber ε A := htop ▸ ENat.natCast_lt_top N
    simp only [packingNumber, lt_iSup_iff, exists_prop] at hlt_pack
    rcases hlt_pack with ⟨D, hDA, hD_sep, hD_card⟩
    have hex_sub : ∃ F : Finset X, (F : Set X) ⊆ D ∧ F.card = N := by
      by_cases hD_fin : D.Finite
      · rw [← hD_fin.coe_toFinset, Set.encard_coe_eq_coe_finsetCard] at hD_card
        obtain ⟨F, hFD, hF_card⟩ :=
          Finset.exists_subset_card_eq (Nat.le_of_lt (Nat.cast_lt.mp hD_card))
        exact ⟨F, (Finset.coe_subset.mpr hFD).trans hD_fin.coe_toFinset.subset, hF_card⟩
      · exact Set.Infinite.exists_subset_card_eq hD_fin N
    obtain ⟨F, hFD, hF_card⟩ := hex_sub
    have hle := hfin_bound F (hFD.trans hDA) (hD_sep.mono hFD)
    rw [hF_card] at hle
    exact hN.not_ge hle
  let S := maximalSeparatedSet ε A
  have hS_fin : S.Finite :=
    Set.encard_ne_top_iff.mp (encard_maximalSeparatedSet hpack_ne_top ▸ hpack_ne_top)
  have hS_cov : IsCover ε A S := isCover_maximalSeparatedSet hpack_ne_top
  calc (coveringNumber ε A : ℝ≥0∞) * ENNReal.ofReal (ε : ℝ) ^ (s : ℝ)
      ≤ (S.encard : ℝ≥0∞) * ENNReal.ofReal (ε : ℝ) ^ (s : ℝ) := by
        gcongr
        exact hS_cov.coveringNumber_le_encard maximalSeparatedSet_subset
    _ = (hS_fin.toFinset.card : ℝ≥0∞) * ENNReal.ofReal (ε : ℝ) ^ (s : ℝ) := by
        rw [hS_fin.encard_eq_coe_toFinset_card, ENat.toENNReal_coe]
    _ ≤ M := hfin_bound hS_fin.toFinset
        (by simpa [hS_fin.coe_toFinset] using maximalSeparatedSet_subset)
        (by simpa [hS_fin.coe_toFinset] using isSeparated_maximalSeparatedSet)

private lemma upperBoxDim_le_of_packingPreMeasure_ne_top
    {X : Type*} [PseudoMetricSpace X] {s : ℝ≥0} {A : Set X}
    (h : MeasureTheory.packingPreMeasure (s : ℝ) A ≠ ⊤) :
    upperBoxDim A ≤ s := by
  obtain ⟨δ₀, _, haux_lt⟩ :=
    MeasureTheory.packingPreMeasure_lt_iff.mp (lt_top_iff_ne_top.mpr h)
  set M : ℝ≥0∞ := MeasureTheory.packingPreMeasureAux (s : ℝ) δ₀ A
  have hM_top : M ≠ ⊤ := haux_lt.ne
  let ε₀ : ℝ≥0 := min 1 (2 * δ₀).toNNReal
  have h2δ₀_pos : 0 < 2 * δ₀ := by linarith
  have hε₀_pos : 0 < ε₀ := lt_min zero_lt_one (Real.toNNReal_pos.mpr h2δ₀_pos)
  have hε₀_le : (ε₀ : ℝ) ≤ 2 * δ₀ := by
    have h1 : (ε₀ : ℝ) ≤ ((2 * δ₀).toNNReal : ℝ) := NNReal.coe_le_coe.mpr (min_le_right _ _)
    rwa [Real.coe_toNNReal _ h2δ₀_pos.le] at h1
  have hcov₀ : (coveringNumber ε₀ A : ℝ≥0∞) * ENNReal.ofReal (ε₀ : ℝ) ^ (s : ℝ) ≤ M :=
    coveringNumber_mul_rpow_le_of_packingPreMeasureAux_lt_top hM_top le_rfl hε₀_pos hε₀_le
  have hc₀_pos : 0 < ENNReal.ofReal (ε₀ : ℝ) ^ (s : ℝ) :=
    ENNReal.rpow_pos (ENNReal.ofReal_pos.mpr (NNReal.coe_pos.mpr hε₀_pos)) ENNReal.ofReal_ne_top
  have hcov₀_top : (coveringNumber ε₀ A : ℝ≥0∞) ≠ ⊤ := by
    intro htop
    rw [htop, ENNReal.top_mul hc₀_pos.ne'] at hcov₀
    exact hM_top (top_le_iff.mp hcov₀)
  have hbdd : Bornology.IsBounded A := by
    have hcov_ne : coveringNumber ε₀ A ≠ ⊤ := by
      simpa using hcov₀_top
    obtain ⟨D, _, hDf, hD_cov, _⟩ := exists_set_encard_eq_coveringNumber hcov_ne
    have : Finite D := hDf
    have hbddU : Bornology.IsBounded (⋃ y : D, closedBall y.1 (ε₀ : ℝ)) :=
      Bornology.isBounded_iUnion.mpr fun _ ↦ Metric.isBounded_closedBall
    refine hbddU.subset fun x hx ↦ ?_
    rcases mem_iUnion₂.mp (hD_cov.subset_iUnion_closedBall hx) with ⟨y, hyD, hxy⟩
    exact mem_iUnion.mpr ⟨⟨y, hyD⟩, hxy⟩
  let C : ℝ≥0 := max M.toNNReal (coveringNumber ε₀ A).toNat
  refine upperBoxDim_le_of_hasBoxScaling (C := C)
    (hasBoxScaling_iff.mpr ⟨hbdd, fun ε hε0 hε1 ↦ ?_⟩)
  have hε_pos : (0 : ℝ) < ε := NNReal.coe_pos.mpr hε0
  by_cases hε_small : (ε : ℝ) ≤ 2 * δ₀
  · have hcov := coveringNumber_mul_rpow_le_of_packingPreMeasureAux_lt_top
      hM_top le_rfl hε0 hε_small
    have hc_pos : 0 < ENNReal.ofReal (ε : ℝ) ^ (s : ℝ) :=
      ENNReal.rpow_pos (ENNReal.ofReal_pos.mpr hε_pos) ENNReal.ofReal_ne_top
    have hc_top : ENNReal.ofReal (ε : ℝ) ^ (s : ℝ) ≠ ⊤ :=
      ENNReal.rpow_ne_top_of_nonneg s.coe_nonneg ENNReal.ofReal_ne_top
    have hdiv : (coveringNumber ε A : ℝ≥0∞) ≤ M / ENNReal.ofReal (ε : ℝ) ^ (s : ℝ) :=
      (ENNReal.le_div_iff_mul_le (Or.inl hc_pos.ne') (Or.inl hc_top)).mpr hcov
    have hinv_eq : M / ENNReal.ofReal (ε : ℝ) ^ (s : ℝ) =
        M * ((ε⁻¹ : ℝ≥0∞) ^ (s : ℝ)) := by
      rw [ENNReal.div_eq_inv_mul, mul_comm, ENNReal.ofReal_coe_nnreal,
        ← ENNReal.inv_rpow]
    have hM_le : M ≤ (C : ℝ≥0∞) := by
      rw [← ENNReal.coe_toNNReal hM_top]
      exact ENNReal.coe_le_coe.mpr (le_max_left _ _)
    rw [ENNReal.coe_mul, ENNReal.coe_rpow_of_nonneg _ s.coe_nonneg, ENNReal.coe_inv hε0.ne']
    refine hdiv.trans (hinv_eq ▸ ?_)
    gcongr
  · push Not at hε_small
    have hε₀_le_ε : ε₀ ≤ ε := by
      refine (min_le_right _ _).trans ?_
      rw [Real.toNNReal_le_iff_le_coe]
      exact hε_small.le
    have hcov₀_nat : coveringNumber ε₀ A ≠ ⊤ := by
      simpa using hcov₀_top
    have hcov_le : (coveringNumber ε A : ℝ≥0∞) ≤ (C : ℝ≥0∞) := by
      calc (coveringNumber ε A : ℝ≥0∞)
          ≤ (coveringNumber ε₀ A : ℝ≥0∞) := ENat.toENNReal_mono (coveringNumber_anti hε₀_le_ε)
        _ = ((coveringNumber ε₀ A).toNat : ℝ≥0∞) := by
            conv_lhs => rw [← ENat.natCast_toNat hcov₀_nat, ENat.toENNReal_coe]
        _ ≤ (C : ℝ≥0∞) := by
            have hle : (((coveringNumber ε₀ A).toNat : ℝ≥0) : ℝ≥0∞) ≤ (C : ℝ≥0∞) :=
              ENNReal.coe_le_coe.mpr (le_max_right _ _)
            simpa using hle
    have hone_le : (1 : ℝ≥0∞) ≤ (ε⁻¹ : ℝ≥0∞) ^ (s : ℝ) := by
      have h1 : (1 : ℝ≥0) ≤ ε⁻¹ := (one_le_inv₀ hε0).mpr hε1
      have h2 : (1 : ℝ≥0∞) ≤ (ε⁻¹ : ℝ≥0∞) := by
        rw [← ENNReal.coe_one, ← ENNReal.coe_inv hε0.ne']
        exact ENNReal.coe_le_coe.mpr h1
      rcases eq_or_lt_of_le s.coe_nonneg with hs0 | hs_pos
      · simp [← hs0]
      · exact ENNReal.one_le_rpow h2 hs_pos
    rw [ENNReal.coe_mul, ENNReal.coe_rpow_of_nonneg _ s.coe_nonneg, ENNReal.coe_inv hε0.ne']
    calc (coveringNumber ε A : ℝ≥0∞)
        ≤ (C : ℝ≥0∞) * 1 := by rw [mul_one]; exact hcov_le
      _ ≤ (C : ℝ≥0∞) * ((ε⁻¹ : ℝ≥0∞) ^ (s : ℝ)) := by gcongr

/-- **Tricot's Packing Dimension Product Upper Bound**: on any pseudometric spaces $X$ and $Y$,
$\dim_{\mathrm{P}}(E \times F) \le \dim_{\mathrm{P}}(E) + \dim_{\mathrm{P}}(F)$. -/
theorem packingDim_prod_le {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    (E : Set X) (F : Set Y) :
    packingDim (E ×ˢ F) ≤ packingDim E + packingDim F := by
  rw [packingDim_def E, packingDim_def F, ENNReal.iInf_add]
  refine le_iInf fun s ↦ by
    rw [ENNReal.iInf_add]
    refine le_iInf fun hs ↦ by
      rw [ENNReal.add_iInf]
      refine le_iInf fun t ↦ by
        rw [ENNReal.add_iInf]
        refine le_iInf fun ht ↦ ?_
        obtain ⟨A, hEA, hA_sum⟩ :
            ∃ A : ℕ → Set X, E ⊆ ⋃ m, A m ∧
              (∑' m, MeasureTheory.packingPreMeasure (s : ℝ) (A m)) < 1 := by
          simpa only [MeasureTheory.packingOuterMeasure_apply, iInf_lt_iff, exists_prop] using
            (show MeasureTheory.packingOuterMeasure (s : ℝ) E < 1 by simp [hs])
        obtain ⟨B, hFB, hB_sum⟩ :
            ∃ B : ℕ → Set Y, F ⊆ ⋃ n, B n ∧
              (∑' n, MeasureTheory.packingPreMeasure (t : ℝ) (B n)) < 1 := by
          simpa only [MeasureTheory.packingOuterMeasure_apply, iInf_lt_iff, exists_prop] using
            (show MeasureTheory.packingOuterMeasure (t : ℝ) F < 1 by simp [ht])
        have hA_box : ∀ m : ℕ, upperBoxDim (A m) ≤ s := fun m ↦
          upperBoxDim_le_of_packingPreMeasure_ne_top
            (((le_tsum (fun k ↦ MeasureTheory.packingPreMeasure (s : ℝ) (A k)) m).trans_lt
              hA_sum).trans ENNReal.one_lt_top).ne
        have hB_box : ∀ n : ℕ, upperBoxDim (B n) ≤ t := fun n ↦
          upperBoxDim_le_of_packingPreMeasure_ne_top
            (((le_tsum (fun k ↦ MeasureTheory.packingPreMeasure (t : ℝ) (B k)) n).trans_lt
              hB_sum).trans ENNReal.one_lt_top).ne
        have hEF_cov : E ×ˢ F ⊆ ⋃ p : ℕ × ℕ, A p.1 ×ˢ B p.2 := by
          rintro ⟨x, y⟩ ⟨hxE, hyF⟩
          rcases mem_iUnion.mp (hEA hxE) with ⟨m, hxm⟩
          rcases mem_iUnion.mp (hFB hyF) with ⟨n, hyn⟩
          exact mem_iUnion.mpr ⟨(m, n), ⟨hxm, hyn⟩⟩
        refine (packingDim_mono hEF_cov).trans ?_
        rw [packingDim_iUnion]
        refine iSup_le fun p ↦ ?_
        calc packingDim (A p.1 ×ˢ B p.2)
            ≤ upperBoxDim (A p.1 ×ˢ B p.2) := packingDim_le_upperBoxDim _
          _ ≤ upperBoxDim (A p.1) + upperBoxDim (B p.2) := upperBoxDim_prod_le _ _
          _ ≤ (s : ℝ≥0∞) + (t : ℝ≥0∞) := add_le_add (hA_box p.1) (hB_box p.2)

end PackingProductUpperBound

end Metric

/-! ### Combined Product Dimension Inequalities -/

namespace MeasureTheory

section CombinedProductHierarchy

variable {X Y : Type*} [MetricSpace X] [MetricSpace Y]

/-- Combined Hausdorff-to-packing dimension inequality on Cartesian products:
$\dim_{\mathrm{H}}(E \times F) \le \dim_{\mathrm{P}}(E \times F)$. -/
theorem dimH_prod_le_packingDim_prod (E : Set X) (F : Set Y) :
    dimH (E ×ˢ F) ≤ Metric.packingDim (E ×ˢ F) :=
  Metric.dimH_le_packingDim (E ×ˢ F)

/-- Combined Hausdorff-to-upper-box dimension inequality on Cartesian products:
$\dim_{\mathrm{H}}(E \times F) \le \overline{\dim}_{\mathrm{B}}(E \times F)$. -/
theorem dimH_prod_le_upperBoxDim_prod (E : Set X) (F : Set Y) :
    dimH (E ×ˢ F) ≤ Metric.upperBoxDim (E ×ˢ F) :=
  Metric.dimH_le_upperBoxDim (E ×ˢ F)

end CombinedProductHierarchy

end MeasureTheory

/-! ### Finite Products and `PiLp 2` Generalizations -/

section FiniteProducts

private def piFinSuccEquiv {m : ℕ} (X : Fin (m + 1) → Type*) :
    (∀ k : Fin (m + 1), X k) ≃ X 0 × (∀ k : Fin m, X k.succ) where
  toFun x := (x 0, fun k ↦ x k.succ)
  invFun p := Fin.cons p.1 p.2
  left_inv x := by
    ext k
    refine Fin.cases ?_ ?_ k <;> simp
  right_inv p := by
    rcases p with ⟨x₀, x'⟩
    ext <;> simp

private lemma piFinSuccEquiv_image_pi {m : ℕ} {X : Fin (m + 1) → Type*}
    (E : ∀ k : Fin (m + 1), Set (X k)) :
    piFinSuccEquiv X '' Set.univ.pi E = E 0 ×ˢ Set.univ.pi (fun k : Fin m ↦ E k.succ) := by
  ext ⟨x₀, x'⟩
  simp only [mem_image, Set.mem_pi, mem_univ, forall_true_left, mem_prod]
  constructor
  · rintro ⟨x, hx, hEq⟩
    have h0 : x 0 = x₀ := congrArg Prod.fst hEq
    have hs : (fun k : Fin m ↦ x k.succ) = x' := congrArg Prod.snd hEq
    exact ⟨h0 ▸ hx 0, fun k ↦ (congrFun hs k) ▸ hx k.succ⟩
  · rintro ⟨hx₀, hx'⟩
    refine ⟨Fin.cons x₀ x', fun k ↦ ?_, rfl⟩
    refine Fin.cases ?_ ?_ k
    · simpa using hx₀
    · intro j; simpa using hx' j

private lemma isometry_piFinSuccEquiv {m : ℕ} (X : Fin (m + 1) → Type*)
    [∀ k, PseudoMetricSpace (X k)] :
    Isometry (piFinSuccEquiv X) := by
  refine isometry_iff_dist_eq.mpr fun x y ↦ ?_
  rw [Prod.dist_eq, dist_pi_def, dist_pi_def]
  have huniv : (Finset.univ : Finset (Fin (m + 1))) =
      insert 0 (Finset.univ.image Fin.succ) := by
    ext k
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_image, true_and, true_iff]
    refine Fin.cases ?_ ?_ k
    · exact Or.inl rfl
    · intro j; exact Or.inr ⟨j, rfl⟩
  rw [huniv, Finset.sup_insert, Finset.sup_image, Function.comp_def]
  simp only [piFinSuccEquiv, Equiv.coe_fn_mk, NNReal.coe_max]
  rfl

private lemma biLipschitzWith_equiv_symm_piLp {m : ℕ} (X : Fin m → Type*)
    [∀ k, PseudoMetricSpace (X k)] :
    BiLipschitzWith 1 ((Fintype.card (Fin m) : ℝ≥0) ^ (1 / (2 : ℝ≥0∞)).toReal)
      (WithLp.equiv 2 (∀ k, X k)).symm := by
  rw [biLipschitzWith_iff, WithLp.equiv_symm_apply]
  exact ⟨PiLp.antilipschitzWith_toLp 2 X, PiLp.lipschitzWith_toLp 2 X⟩

namespace MeasureTheory

/-- Finite-product lower bound for Hausdorff dimension in the $\ell^\infty$ product metric:
$\sum_{k=0}^{m-1} \dim_{\mathrm{H}}(E_k) \le \dim_{\mathrm{H}}\bigl(\prod_{k=0}^{m-1} E_k\bigr)$
whenever every factor $E_k$ is nonempty. -/
theorem sum_dimH_le_dimH_pi {m : ℕ} {X : Fin m → Type*} [∀ k, MetricSpace (X k)]
    (E : ∀ k, Set (X k)) (hE : ∀ k, (E k).Nonempty) :
    ∑ k : Fin m, dimH (E k) ≤ dimH (Set.univ.pi E) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Fin.sum_univ_succ, ← (isometry_piFinSuccEquiv X).dimH_image (Set.univ.pi E),
      piFinSuccEquiv_image_pi]
    have htail : (Set.univ.pi (fun k : Fin m ↦ E k.succ)).Nonempty :=
      Set.univ_pi_nonempty_iff.mpr fun k ↦ hE k.succ
    calc dimH (E 0) + ∑ k : Fin m, dimH (E k.succ)
        ≤ dimH (E 0) + dimH (Set.univ.pi (fun k : Fin m ↦ E k.succ)) := by
          gcongr
          exact ih (fun k ↦ E k.succ) (fun k ↦ hE k.succ)
      _ ≤ dimH (E 0 ×ˢ Set.univ.pi (fun k : Fin m ↦ E k.succ)) :=
          le_dimH_prod (E 0) _ (hE 0) htail

/-- Finite-product lower bound for Hausdorff dimension in the Euclidean $\ell^2$ product metric
`PiLp 2`: $\sum_{k=0}^{m-1} \dim_{\mathrm{H}}(E_k) \le
\dim_{\mathrm{H}}\bigl(\mathrm{toLp}_2\bigl(\prod_{k=0}^{m-1} E_k\bigr)\bigr)$ whenever every
factor $E_k$ is nonempty. -/
theorem sum_dimH_le_dimH_piLp {m : ℕ} {X : Fin m → Type*} [∀ k, MetricSpace (X k)]
    (E : ∀ k, Set (X k)) (hE : ∀ k, (E k).Nonempty) :
    ∑ k : Fin m, dimH (E k) ≤ dimH ((WithLp.equiv 2 (∀ k, X k)).symm '' Set.univ.pi E) := by
  have hbi := biLipschitzWith_equiv_symm_piLp X
  have heq : dimH ((WithLp.equiv 2 (∀ k, X k)).symm '' Set.univ.pi E) = dimH (Set.univ.pi E) :=
    le_antisymm (hbi.lipschitzWith.dimH_image_le _) (hbi.antilipschitzWith.le_dimH_image _)
  rw [heq]
  exact sum_dimH_le_dimH_pi E hE

end MeasureTheory

namespace Metric

/-- Finite-product subadditivity for packing dimension in the $\ell^\infty$ product metric:
$\dim_{\mathrm{P}}\bigl(\prod_{k=0}^{m-1} E_k\bigr) \le \sum_{k=0}^{m-1} \dim_{\mathrm{P}}(E_k)$. -/
theorem packingDim_pi_le_sum {m : ℕ} {X : Fin m → Type*} [∀ k, PseudoMetricSpace (X k)]
    (E : ∀ k, Set (X k)) :
    packingDim (Set.univ.pi E) ≤ ∑ k : Fin m, packingDim (E k) := by
  induction m with
  | zero =>
    rw [Finset.univ_eq_empty, Finset.sum_empty,
      (Set.subsingleton_of_subsingleton (s := Set.univ.pi E)).packingDim_eq_zero]
  | succ m ih =>
    rw [Fin.sum_univ_succ, ← (isometry_piFinSuccEquiv X).packingDim_image (Set.univ.pi E),
      piFinSuccEquiv_image_pi]
    calc packingDim (E 0 ×ˢ Set.univ.pi (fun k : Fin m ↦ E k.succ))
        ≤ packingDim (E 0) + packingDim (Set.univ.pi (fun k : Fin m ↦ E k.succ)) :=
          packingDim_prod_le (E 0) _
      _ ≤ packingDim (E 0) + ∑ k : Fin m, packingDim (E k.succ) := by
          gcongr
          exact ih (fun k ↦ E k.succ)

/-- Finite-product subadditivity for packing dimension in the Euclidean $\ell^2$ product metric
`PiLp 2`: $\dim_{\mathrm{P}}\bigl(\mathrm{toLp}_2\bigl(\prod_{k=0}^{m-1} E_k\bigr)\bigr) \le
\sum_{k=0}^{m-1} \dim_{\mathrm{P}}(E_k)$. -/
theorem packingDim_piLp_le_sum {m : ℕ} {X : Fin m → Type*} [∀ k, PseudoMetricSpace (X k)]
    (E : ∀ k, Set (X k)) :
    packingDim ((WithLp.equiv 2 (∀ k, X k)).symm '' Set.univ.pi E) ≤
      ∑ k : Fin m, packingDim (E k) := by
  rw [(biLipschitzWith_equiv_symm_piLp X).packingDim_image]
  exact packingDim_pi_le_sum E

/-- Finite-product subadditivity for upper box-counting dimension in the $\ell^\infty$ product
metric: $\overline{\dim}_{\mathrm{B}}\bigl(\prod_{k=0}^{m-1} E_k\bigr) \le
\sum_{k=0}^{m-1} \overline{\dim}_{\mathrm{B}}(E_k)$. -/
theorem upperBoxDim_pi_le_sum {m : ℕ} {X : Fin m → Type*} [∀ k, PseudoMetricSpace (X k)]
    (E : ∀ k, Set (X k)) :
    upperBoxDim (Set.univ.pi E) ≤ ∑ k : Fin m, upperBoxDim (E k) := by
  induction m with
  | zero =>
    rw [Finset.univ_eq_empty, Finset.sum_empty,
      (Set.toFinite (Set.univ.pi E)).upperBoxDim_eq_zero]
  | succ m ih =>
    have hiso : upperBoxDim (piFinSuccEquiv X '' Set.univ.pi E) = upperBoxDim (Set.univ.pi E) :=
      (isometry_piFinSuccEquiv X).biLipschitzOnWith.upperBoxDim_image
    rw [Fin.sum_univ_succ, ← hiso, piFinSuccEquiv_image_pi]
    calc upperBoxDim (E 0 ×ˢ Set.univ.pi (fun k : Fin m ↦ E k.succ))
        ≤ upperBoxDim (E 0) + upperBoxDim (Set.univ.pi (fun k : Fin m ↦ E k.succ)) :=
          upperBoxDim_prod_le (E 0) _
      _ ≤ upperBoxDim (E 0) + ∑ k : Fin m, upperBoxDim (E k.succ) := by
          gcongr
          exact ih (fun k ↦ E k.succ)

/-- Finite-product subadditivity for upper box-counting dimension in the Euclidean $\ell^2$
product metric `PiLp 2`:
$\overline{\dim}_{\mathrm{B}}\bigl(\mathrm{toLp}_2\bigl(\prod_{k=0}^{m-1} E_k\bigr)\bigr) \le
\sum_{k=0}^{m-1} \overline{\dim}_{\mathrm{B}}(E_k)$. -/
theorem upperBoxDim_piLp_le_sum {m : ℕ} {X : Fin m → Type*} [∀ k, PseudoMetricSpace (X k)]
    (E : ∀ k, Set (X k)) :
    upperBoxDim ((WithLp.equiv 2 (∀ k, X k)).symm '' Set.univ.pi E) ≤
      ∑ k : Fin m, upperBoxDim (E k) := by
  rw [(biLipschitzWith_equiv_symm_piLp X).biLipschitzOnWith.upperBoxDim_image]
  exact upperBoxDim_pi_le_sum E

end Metric

end FiniteProducts

/-! ### Non-trivial Concrete Witnesses on $[0, 1]^2$ and $[0, 1]^m$ -/

namespace MeasureTheory

section ConcreteWitnesses

private lemma dimH_Icc_zero_one : dimH (Icc (0 : ℝ) 1) = 1 := by
  have hne : (interior (Icc (0 : ℝ) 1)).Nonempty := by
    rw [interior_Icc]
    exact nonempty_Ioo.mpr zero_lt_one
  rw [Real.dimH_of_nonempty_interior hne, Module.finrank_self, Nat.cast_one]

/-- Exact evaluation on the unit square $[0, 1]^2 \subseteq \mathbb{R} \times \mathbb{R}$:
$\dim_{\mathrm{H}}([0, 1]^2) = \dim_{\mathrm{P}}([0, 1]^2) =
\overline{\dim}_{\mathrm{B}}([0, 1]^2) = 2$. -/
theorem dimH_and_packingDim_and_upperBoxDim_Icc_prod :
    dimH (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) = 2 ∧
      Metric.packingDim (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) = 2 ∧
      Metric.upperBoxDim (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) = 2 := by
  have hI : (Icc (0 : ℝ) 1).Nonempty := ⟨0, left_mem_Icc.mpr zero_le_one⟩
  have hlow : (2 : ℝ≥0∞) ≤ dimH (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) := by
    calc (2 : ℝ≥0∞) = 1 + 1 := by norm_num
      _ = dimH (Icc (0 : ℝ) 1) + dimH (Icc (0 : ℝ) 1) := by rw [dimH_Icc_zero_one]
      _ ≤ dimH (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) := le_dimH_prod _ _ hI hI
  have hhigh : Metric.upperBoxDim (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) ≤ 2 := by
    calc Metric.upperBoxDim (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1)
        ≤ Metric.upperBoxDim (Icc (0 : ℝ) 1) + Metric.upperBoxDim (Icc (0 : ℝ) 1) :=
          Metric.upperBoxDim_prod_le _ _
      _ = 1 + 1 := by rw [Metric.upperBoxDim_Icc_zero_one]
      _ = 2 := by norm_num
  have h1 := dimH_prod_le_packingDim_prod (Icc (0 : ℝ) 1) (Icc (0 : ℝ) 1)
  have h2 := Metric.packingDim_le_upperBoxDim (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1)
  refine ⟨le_antisymm (h1.trans (h2.trans hhigh)) hlow,
    le_antisymm (h2.trans hhigh) (hlow.trans h1),
    le_antisymm hhigh (hlow.trans (h1.trans h2))⟩

/-- Exact evaluation on the Euclidean unit $m$-cube
$[0, 1]^m \subseteq \mathrm{PiLp}\;2\;(\mathrm{Fin}\;m \to \mathbb{R})$:
$\dim_{\mathrm{H}}([0, 1]^m) = \dim_{\mathrm{P}}([0, 1]^m) =
\overline{\dim}_{\mathrm{B}}([0, 1]^m) = m$. -/
theorem dimH_and_packingDim_and_upperBoxDim_piLp_Icc (m : ℕ) :
    dimH ((WithLp.equiv 2 (Fin m → ℝ)).symm ''
        Set.univ.pi (fun _ : Fin m ↦ Icc (0 : ℝ) 1)) = m ∧
      Metric.packingDim ((WithLp.equiv 2 (Fin m → ℝ)).symm ''
        Set.univ.pi (fun _ : Fin m ↦ Icc (0 : ℝ) 1)) = m ∧
      Metric.upperBoxDim ((WithLp.equiv 2 (Fin m → ℝ)).symm ''
        Set.univ.pi (fun _ : Fin m ↦ Icc (0 : ℝ) 1)) = m := by
  let Q : Set (PiLp 2 (fun _ : Fin m ↦ ℝ)) :=
    (WithLp.equiv 2 (Fin m → ℝ)).symm '' Set.univ.pi (fun _ : Fin m ↦ Icc (0 : ℝ) 1)
  have hI : (Icc (0 : ℝ) 1).Nonempty := ⟨0, left_mem_Icc.mpr zero_le_one⟩
  have hlow : (m : ℝ≥0∞) ≤ dimH Q := by
    calc (m : ℝ≥0∞)
        = ∑ _ : Fin m, (1 : ℝ≥0∞) := by simp
      _ = ∑ _ : Fin m, dimH (Icc (0 : ℝ) 1) := by simp [dimH_Icc_zero_one]
      _ ≤ dimH Q := sum_dimH_le_dimH_piLp (fun _ : Fin m ↦ Icc (0 : ℝ) 1) (fun _ ↦ hI)
  have hhigh : Metric.upperBoxDim Q ≤ m := by
    calc Metric.upperBoxDim Q
        ≤ ∑ _ : Fin m, Metric.upperBoxDim (Icc (0 : ℝ) 1) :=
          Metric.upperBoxDim_piLp_le_sum (fun _ : Fin m ↦ Icc (0 : ℝ) 1)
      _ = ∑ _ : Fin m, (1 : ℝ≥0∞) := by simp [Metric.upperBoxDim_Icc_zero_one]
      _ = m := by simp
  have h1 := Metric.dimH_le_packingDim Q
  have h2 := Metric.packingDim_le_upperBoxDim Q
  refine ⟨le_antisymm (h1.trans (h2.trans hhigh)) hlow,
    le_antisymm (h2.trans hhigh) (hlow.trans h1),
    le_antisymm hhigh (hlow.trans (h1.trans h2))⟩

end ConcreteWitnesses

end MeasureTheory

end
