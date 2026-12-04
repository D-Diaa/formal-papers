module

public import PaperLib.MeasureTheory.Measure.FinitelyAdditiveMeasure.Basic

import Mathlib.Algebra.Module.Submodule.Lattice
import Mathlib.Analysis.Normed.Group.Completeness
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Measure.Sum
import Mathlib.Order.Disjointed
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Alexandroff–Yosida–Hewitt Decomposition and Disjointness

Develops the band structure of countably additive and purely finitely additive bounded contents
(`PaperLib.MeasureTheory.BoundedAddContent X`), the Alexandroff–Yosida–Hewitt decomposition
`ba(X, Σ) = ca(X, Σ) ⊕ pfa(X, Σ)`, and the characterization of lattice disjointness via
$\varepsilon$-separation and mutual singularity.

## Main declarations

- **Band and disjointness properties**:
  `PaperLib.MeasureTheory.BoundedAddContent.IsCountablyAdditive.totalVar`,
  `PaperLib.MeasureTheory.BoundedAddContent.isClosed_caSubmodule`,
  `PaperLib.MeasureTheory.BoundedAddContent.inf_eq_zero_of_ca_of_pfa`,
  `PaperLib.MeasureTheory.BoundedAddContent.totalVar_add_eq_of_ca_of_pfa`,
  `PaperLib.MeasureTheory.BoundedAddContent.norm_add_eq_of_ca_of_pfa`.
- **Purely finitely additive submodule**:
  `PaperLib.MeasureTheory.BoundedAddContent.IsPurelyFinitelyAdditive.add`,
  `PaperLib.MeasureTheory.BoundedAddContent.IsPurelyFinitelyAdditive.smul`,
  `PaperLib.MeasureTheory.BoundedAddContent.IsPurelyFinitelyAdditive.neg`,
  `PaperLib.MeasureTheory.BoundedAddContent.IsPurelyFinitelyAdditive.sub`,
  `PaperLib.MeasureTheory.BoundedAddContent.pfaSubmodule`,
  `PaperLib.MeasureTheory.BoundedAddContent.mem_pfaSubmodule_iff`,
  `PaperLib.MeasureTheory.BoundedAddContent.isClosed_pfaSubmodule`,
  `PaperLib.MeasureTheory.BoundedAddContent.isCompl_caSubmodule_pfaSubmodule`.
- **Alexandroff–Yosida–Hewitt decomposition**:
  `PaperLib.MeasureTheory.BoundedAddContent.caPart`,
  `PaperLib.MeasureTheory.BoundedAddContent.pfaPart`,
  `PaperLib.MeasureTheory.BoundedAddContent.caPart_add_pfaPart`,
  `PaperLib.MeasureTheory.BoundedAddContent.isCountablyAdditive_caPart`,
  `PaperLib.MeasureTheory.BoundedAddContent.isPurelyFinitelyAdditive_pfaPart`,
  `PaperLib.MeasureTheory.BoundedAddContent.caPart_nonneg`,
  `PaperLib.MeasureTheory.BoundedAddContent.pfaPart_nonneg`,
  `PaperLib.MeasureTheory.BoundedAddContent.caPart_le_of_nonneg`,
  `PaperLib.MeasureTheory.BoundedAddContent.pfaPart_le_of_nonneg`,
  `PaperLib.MeasureTheory.BoundedAddContent.existsUnique_ca_add_pfa`,
  `PaperLib.MeasureTheory.BoundedAddContent.caPart_add`,
  `PaperLib.MeasureTheory.BoundedAddContent.pfaPart_add`,
  `PaperLib.MeasureTheory.BoundedAddContent.caPart_smul`,
  `PaperLib.MeasureTheory.BoundedAddContent.pfaPart_smul`,
  `PaperLib.MeasureTheory.BoundedAddContent.caPart_neg`,
  `PaperLib.MeasureTheory.BoundedAddContent.pfaPart_neg`,
  `PaperLib.MeasureTheory.BoundedAddContent.caPart_sub`,
  `PaperLib.MeasureTheory.BoundedAddContent.pfaPart_sub`,
  `PaperLib.MeasureTheory.BoundedAddContent.caPart_eq_self_of_ca`,
  `PaperLib.MeasureTheory.BoundedAddContent.pfaPart_eq_zero_of_ca`,
  `PaperLib.MeasureTheory.BoundedAddContent.pfaPart_eq_self_of_pfa`,
  `PaperLib.MeasureTheory.BoundedAddContent.caPart_eq_zero_of_pfa`,
  `PaperLib.MeasureTheory.BoundedAddContent.norm_eq_norm_caPart_add_norm_pfaPart`.
- **Disjointness and mutual singularity**:
  `PaperLib.MeasureTheory.BoundedAddContent.IsMutuallySingular`,
  `PaperLib.MeasureTheory.BoundedAddContent.isMutuallySingular_def`,
  `PaperLib.MeasureTheory.BoundedAddContent.isMutuallySingular_iff`,
  `PaperLib.MeasureTheory.BoundedAddContent.IsMutuallySingular.symm`,
  `PaperLib.MeasureTheory.BoundedAddContent.inf_eq_zero_of_isMutuallySingular`,
  `PaperLib.MeasureTheory.BoundedAddContent.exists_measurableSet_le_of_inf_eq_zero`,
  `PaperLib.MeasureTheory.BoundedAddContent.inf_eq_zero_iff_isMutuallySingular_of_ca`,
  `PaperLib.MeasureTheory.BoundedAddContent.exists_inf_eq_zero_not_isMutuallySingular_nat`.

## References

- K. Yosida and E. Hewitt, *Finitely additive measures*, Trans. Amer. Math. Soc. **72** (1952),
  46–66, `doi:10.1090/s0002-9947-1952-0045194-x`.
- K. P. S. Bhaskara Rao and M. Bhaskara Rao, *Theory of Charges*, Academic Press, 1983,
  `doi:10.1016/s0079-8169(09)x6004-6`.
- C. D. Aliprantis and K. C. Border, *Infinite Dimensional Analysis*, Springer, 2006,
  `doi:10.1007/3-540-29587-9`.
-/

public section

noncomputable section

open Filter Set Topology MeasureTheory
open scoped ENNReal NNReal Function

namespace PaperLib.MeasureTheory

namespace BoundedAddContent

section LatticeBand

variable {X : Type*} [MeasurableSpace X]

private lemma posPart_eq_sup_zero (μ : BoundedAddContent X) : μ.posPart = μ ⊔ 0 :=
  le_antisymm (posPart_le_of_le le_sup_right le_sup_left)
    (sup_le (le_posPart μ) (posPart_nonneg μ))

private lemma sub_inf_eq_posPart_sub (μ ν : BoundedAddContent X) :
    μ - (μ ⊓ ν) = (μ - ν).posPart := by
  refine le_antisymm ?_
    (posPart_le_of_le (sub_nonneg.mpr inf_le_left) (sub_le_sub_left inf_le_right μ))
  have h1 : μ - (μ - ν).posPart ≤ μ := sub_le_self μ (posPart_nonneg (μ - ν))
  have h2 : μ - (μ - ν).posPart ≤ ν := fun s hs ↦ by
    have hsub := le_posPart (μ - ν) s hs; rw [sub_apply] at hsub ⊢; linarith
  intro s hs
  have hsub := le_inf h1 h2 s hs; rw [sub_apply] at hsub ⊢; linarith

private lemma inf_add_le_of_nonneg {α β γ : BoundedAddContent X}
    (hα : 0 ≤ α) (hβ : 0 ≤ β) (hγ : 0 ≤ γ) :
    α ⊓ (β + γ) ≤ α ⊓ β + α ⊓ γ := by
  let u : BoundedAddContent X := α ⊓ (β + γ)
  have hu0 : 0 ≤ u := le_inf hα (add_nonneg hβ hγ)
  have hle_γ : u - (u ⊓ β) ≤ γ := by
    rw [sub_inf_eq_posPart_sub u β]
    exact posPart_le_of_le hγ (sub_le_iff_le_add'.mpr inf_le_right)
  have hle_α : u - (u ⊓ β) ≤ α := (sub_le_self u (le_inf hu0 hβ)).trans inf_le_left
  calc u
    _ = (u ⊓ β) + (u - (u ⊓ β)) := by abel
    _ ≤ α ⊓ β + α ⊓ γ := add_le_add (inf_le_inf_right β inf_le_left) (le_inf hle_α hle_γ)

private lemma posPart_sub_eq_of_inf_eq_zero {u v : BoundedAddContent X} (huv : u ⊓ v = 0) :
    (u - v).posPart = u ∧ (u - v).negPart = v := by
  have hpos : (u - v).posPart = u := by rw [← sub_inf_eq_posPart_sub u v, huv, sub_zero]
  have hneg : (u - v).negPart = v := by
    rw [negPart_def, neg_sub, ← sub_inf_eq_posPart_sub v u, inf_comm, huv, sub_zero]
  exact ⟨hpos, hneg⟩

private lemma le_totalVar (μ : BoundedAddContent X) : μ ≤ μ.totalVar := by
  rw [totalVar_def]; exact (le_posPart μ).trans (le_add_of_nonneg_right μ.negPart_nonneg)

private lemma neg_le_totalVar (μ : BoundedAddContent X) : -μ ≤ μ.totalVar := by
  rw [totalVar_def]; exact (neg_le_negPart μ).trans (le_add_of_nonneg_left μ.posPart_nonneg)

private lemma abs_sup_le_totalVar_add (μ ν : BoundedAddContent X) :
    (μ ⊔ ν).totalVar ≤ μ.totalVar + ν.totalVar := by
  rw [← abs_eq_totalVar]
  refine sup_le (sup_le ((le_totalVar μ).trans (le_add_of_nonneg_right ν.totalVar_nonneg))
    ((le_totalVar ν).trans (le_add_of_nonneg_left μ.totalVar_nonneg))) ?_
  exact (neg_le_neg (le_sup_left : μ ≤ μ ⊔ ν)).trans
    ((neg_le_totalVar μ).trans (le_add_of_nonneg_right ν.totalVar_nonneg))

private lemma abs_inf_le_totalVar_add (μ ν : BoundedAddContent X) :
    (μ ⊓ ν).totalVar ≤ μ.totalVar + ν.totalVar := by
  rw [inf_eq_neg_sup_neg, totalVar_neg]
  simpa only [totalVar_neg] using abs_sup_le_totalVar_add (-μ) (-ν)

/-! ### 1. Band Structure of `ca(X, Σ)` and Disjointness from `pfa(X, Σ)` -/

theorem isCountablyAdditive_zero : (0 : BoundedAddContent X).IsCountablyAdditive :=
  mem_caSubmodule_iff.mp (caSubmodule X).zero_mem

theorem IsCountablyAdditive.add {μ ν : BoundedAddContent X}
    (hμ : μ.IsCountablyAdditive) (hν : ν.IsCountablyAdditive) :
    (μ + ν).IsCountablyAdditive :=
  mem_caSubmodule_iff.mp
    ((caSubmodule X).add_mem (mem_caSubmodule_iff.mpr hμ) (mem_caSubmodule_iff.mpr hν))

theorem IsCountablyAdditive.smul (c : ℝ) {μ : BoundedAddContent X}
    (hμ : μ.IsCountablyAdditive) :
    (c • μ).IsCountablyAdditive :=
  mem_caSubmodule_iff.mp ((caSubmodule X).smul_mem c (mem_caSubmodule_iff.mpr hμ))

theorem IsCountablyAdditive.sub {μ ν : BoundedAddContent X}
    (hμ : μ.IsCountablyAdditive) (hν : ν.IsCountablyAdditive) :
    (μ - ν).IsCountablyAdditive :=
  mem_caSubmodule_iff.mp
    ((caSubmodule X).sub_mem (mem_caSubmodule_iff.mpr hμ) (mem_caSubmodule_iff.mpr hν))

/-- If `μ` is countably additive, then its total variation `μ.totalVar` is countably additive. -/
theorem IsCountablyAdditive.totalVar {μ : BoundedAddContent X} (hμ : μ.IsCountablyAdditive) :
    μ.totalVar.IsCountablyAdditive := by
  rw [totalVar_def]; exact hμ.posPart.add hμ.negPart

/-- Domination in total variation preserves countable additivity: if `μ.totalVar ≤ lam.totalVar`
and `lam` is countably additive, then `μ` is countably additive. -/
theorem isCountablyAdditive_of_totalVar_le {μ lam : BoundedAddContent X}
    (hle : μ.totalVar ≤ lam.totalVar) (hlam : lam.IsCountablyAdditive) :
    μ.IsCountablyAdditive := by
  have hpos_le : μ.posPart ≤ lam.totalVar :=
    (by rw [totalVar_def]; exact le_add_of_nonneg_right μ.negPart_nonneg :
      μ.posPart ≤ μ.totalVar).trans hle
  have hneg_le : μ.negPart ≤ lam.totalVar :=
    (by rw [totalVar_def]; exact le_add_of_nonneg_left μ.posPart_nonneg :
      μ.negPart ≤ μ.totalVar).trans hle
  rw [← posPart_sub_negPart μ]
  exact (isCountablyAdditive_of_le_of_nonneg μ.posPart_nonneg hpos_le hlam.totalVar).sub
    (isCountablyAdditive_of_le_of_nonneg μ.negPart_nonneg hneg_le hlam.totalVar)

theorem IsCountablyAdditive.sup {μ ν : BoundedAddContent X}
    (hμ : μ.IsCountablyAdditive) (hν : ν.IsCountablyAdditive) :
    (μ ⊔ ν).IsCountablyAdditive := by
  have hle := (abs_sup_le_totalVar_add μ ν).trans_eq
    (totalVar_eq_self_of_nonneg (add_nonneg μ.totalVar_nonneg ν.totalVar_nonneg)).symm
  exact isCountablyAdditive_of_totalVar_le hle (hμ.totalVar.add hν.totalVar)

theorem IsCountablyAdditive.inf {μ ν : BoundedAddContent X}
    (hμ : μ.IsCountablyAdditive) (hν : ν.IsCountablyAdditive) :
    (μ ⊓ ν).IsCountablyAdditive := by
  have hle := (abs_inf_le_totalVar_add μ ν).trans_eq
    (totalVar_eq_self_of_nonneg (add_nonneg μ.totalVar_nonneg ν.totalVar_nonneg)).symm
  exact isCountablyAdditive_of_totalVar_le hle (hμ.totalVar.add hν.totalVar)

private lemma isCountablyAdditive_limit_of_nonneg {u : ℕ → BoundedAddContent X}
    (hu0 : ∀ n, 0 ≤ u n) (huca : ∀ n, (u n).IsCountablyAdditive) {μ : BoundedAddContent X}
    (hlim : Tendsto u atTop (𝓝 μ)) :
    μ.IsCountablyAdditive := by
  have hμ0 : 0 ≤ μ := isClosed_nonneg.mem_of_tendsto hlim (Eventually.of_forall hu0)
  rw [isCountablyAdditive_iff_tendsto_empty hμ0]
  intro s hs hant hinter
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hnorm : Tendsto (fun n ↦ ‖μ - u n‖) atTop (𝓝 0) := by
    simpa only [norm_sub_rev] using tendsto_iff_norm_sub_tendsto_zero.mp hlim
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hnorm) (ε / 2) (half_pos hε)
  obtain ⟨K, hK⟩ := (Metric.tendsto_atTop.mp
    ((isCountablyAdditive_iff_tendsto_empty (hu0 N)).mp (huca N) s hs hant hinter))
    (ε / 2) (half_pos hε)
  refine ⟨K, fun k hk ↦ ?_⟩
  have h1 : ‖μ - u N‖ < ε / 2 := by
    simpa [Real.dist_eq, abs_of_nonneg (norm_nonneg _)] using hN N le_rfl
  have h2 : |u N (s k)| < ε / 2 := by simpa [Real.dist_eq] using hK k hk
  have htri : |μ (s k)| ≤ ‖μ - u N‖ + |u N (s k)| := by
    calc |μ (s k)|
      _ = |(μ - u N) (s k) + u N (s k)| := by rw [sub_apply, sub_add_cancel]
      _ ≤ |(μ - u N) (s k)| + |u N (s k)| := abs_add_le _ _
      _ ≤ ‖μ - u N‖ + |u N (s k)| := add_le_add (abs_apply_le_norm (μ - u N) (s k)) le_rfl
  rw [Real.dist_eq, sub_zero]; linarith

/-- The subspace `ca(X, Σ)` is closed in the total-variation norm topology. -/
theorem isClosed_isCountablyAdditive :
    IsClosed {μ : BoundedAddContent X | μ.IsCountablyAdditive} := by
  refine isSeqClosed_iff_isClosed.mp fun u μ hu hlim ↦ ?_
  have hpos_lim : Tendsto (fun n ↦ (u n).posPart) atTop (𝓝 μ.posPart) := by
    simp_rw [posPart_eq_sup_zero]
    exact (lipschitzWith_sup_right (0 : BoundedAddContent X)).continuous.continuousAt.tendsto.comp
      hlim
  have hneg_lim : Tendsto (fun n ↦ (u n).negPart) atTop (𝓝 μ.negPart) := by
    simp_rw [negPart_def, posPart_eq_sup_zero]
    exact ((lipschitzWith_sup_right (0 : BoundedAddContent X)).continuous.comp
      continuous_neg).continuousAt.tendsto.comp hlim
  rw [← posPart_sub_negPart μ]
  exact (isCountablyAdditive_limit_of_nonneg (fun n ↦ (u n).posPart_nonneg)
    (fun n ↦ (hu n).posPart) hpos_lim).sub
    (isCountablyAdditive_limit_of_nonneg (fun n ↦ (u n).negPart_nonneg)
      (fun n ↦ (hu n).negPart) hneg_lim)

/-- Countable subadditivity for nonnegative countably additive bounded contents. -/
theorem apply_iUnion_le_tsum_of_ca {μ : BoundedAddContent X} (hμ : 0 ≤ μ)
    (hca : μ.IsCountablyAdditive) {f : ℕ → Set X} (hf : ∀ n, MeasurableSet (f n))
    (hsumm : Summable fun n ↦ μ (f n)) :
    μ (⋃ n, f n) ≤ ∑' n, μ (f n) := by
  have hdisj_sum :=
    (isCountablyAdditive_def μ).mp hca (disjointed f) (MeasurableSet.disjointed hf)
      (disjoint_disjointed f)
  rw [iUnion_disjointed] at hdisj_sum
  rw [← hdisj_sum.tsum_eq]
  exact Summable.tsum_le_tsum
    (fun n ↦ mono_of_nonneg hμ (MeasurableSet.disjointed hf n) (hf n) (disjointed_subset f n))
    hdisj_sum.summable hsumm

/-- A nonnegative countably additive measure and a nonnegative purely finitely additive charge are
lattice-disjoint: `lam ⊓ pi = 0`. -/
theorem inf_eq_zero_of_ca_of_pfa {lam pi : BoundedAddContent X}
    (hlam0 : 0 ≤ lam) (hlam : lam.IsCountablyAdditive)
    (hpi0 : 0 ≤ pi) (hpi : pi.IsPurelyFinitelyAdditive) :
    lam ⊓ pi = 0 :=
  (isPurelyFinitelyAdditive_iff_of_nonneg hpi0).mp hpi (lam ⊓ pi) (le_inf hlam0 hpi0) inf_le_right
    (isCountablyAdditive_of_le_of_nonneg (le_inf hlam0 hpi0) inf_le_left hlam)

/-- A nonnegative bounded additive content `pi` is purely finitely additive if and only if
`lam ⊓ pi = 0` for every nonnegative countably additive `lam`. -/
theorem isPurelyFinitelyAdditive_iff_forall_inf_eq_zero_of_nonneg {pi : BoundedAddContent X}
    (hpi : 0 ≤ pi) :
    pi.IsPurelyFinitelyAdditive ↔
      ∀ lam : BoundedAddContent X, 0 ≤ lam → lam.IsCountablyAdditive → lam ⊓ pi = 0 := by
  refine ⟨fun hpfa lam hlam0 hlam ↦ inf_eq_zero_of_ca_of_pfa hlam0 hlam hpi hpfa, fun h ↦ ?_⟩
  rw [isPurelyFinitelyAdditive_iff_of_nonneg hpi]
  intro lam hlam0 hle hlam
  rw [← inf_eq_left.mpr hle]
  exact h lam hlam0 hlam

/-- Total variations of a countably additive measure and a purely finitely additive charge are
lattice-disjoint. -/
theorem totalVar_inf_totalVar_eq_zero_of_ca_of_pfa {lam pi : BoundedAddContent X}
    (hlam : lam.IsCountablyAdditive) (hpi : pi.IsPurelyFinitelyAdditive) :
    lam.totalVar ⊓ pi.totalVar = 0 :=
  inf_eq_zero_of_ca_of_pfa lam.totalVar_nonneg hlam.totalVar pi.totalVar_nonneg
    ((isPurelyFinitelyAdditive_iff_totalVar pi).mp hpi)

private lemma posPart_add_eq_of_ca_of_pfa {lam pi : BoundedAddContent X}
    (hlam : lam.IsCountablyAdditive) (hpi : pi.IsPurelyFinitelyAdditive) :
    (lam + pi).posPart = lam.posPart + pi.posPart ∧
      (lam + pi).negPart = lam.negPart + pi.negPart := by
  have htv0 := totalVar_inf_totalVar_eq_zero_of_ca_of_pfa hlam hpi
  have hpos_le : lam.posPart ≤ lam.totalVar := by
    rw [totalVar_def]; exact le_add_of_nonneg_right lam.negPart_nonneg
  have hneg_le : lam.negPart ≤ lam.totalVar := by
    rw [totalVar_def]; exact le_add_of_nonneg_left lam.posPart_nonneg
  have hpipos_le : pi.posPart ≤ pi.totalVar := by
    rw [totalVar_def]; exact le_add_of_nonneg_right pi.negPart_nonneg
  have hpineg_le : pi.negPart ≤ pi.totalVar := by
    rw [totalVar_def]; exact le_add_of_nonneg_left pi.posPart_nonneg
  have hc1 : lam.posPart ⊓ pi.negPart = 0 := le_antisymm
    ((inf_le_inf hpos_le hpineg_le).trans_eq htv0) (le_inf lam.posPart_nonneg pi.negPart_nonneg)
  have hc2 : pi.posPart ⊓ lam.negPart = 0 := by
    rw [inf_comm]
    exact le_antisymm ((inf_le_inf hneg_le hpipos_le).trans_eq htv0)
      (le_inf lam.negPart_nonneg pi.posPart_nonneg)
  have hs1 : (lam.posPart + pi.posPart) ⊓ lam.negPart ≤
      lam.posPart ⊓ lam.negPart + pi.posPart ⊓ lam.negPart := by
    rw [inf_comm _ lam.negPart, inf_comm lam.posPart, inf_comm pi.posPart]
    exact inf_add_le_of_nonneg lam.negPart_nonneg lam.posPart_nonneg pi.posPart_nonneg
  have hs2 : (lam.posPart + pi.posPart) ⊓ pi.negPart ≤
      lam.posPart ⊓ pi.negPart + pi.posPart ⊓ pi.negPart := by
    rw [inf_comm _ pi.negPart, inf_comm lam.posPart, inf_comm pi.posPart]
    exact inf_add_le_of_nonneg pi.negPart_nonneg lam.posPart_nonneg pi.posPart_nonneg
  have hdisj : (lam.posPart + pi.posPart) ⊓ (lam.negPart + pi.negPart) = 0 := by
    refine le_antisymm ?_ (le_inf (add_nonneg lam.posPart_nonneg pi.posPart_nonneg)
      (add_nonneg lam.negPart_nonneg pi.negPart_nonneg))
    calc (lam.posPart + pi.posPart) ⊓ (lam.negPart + pi.negPart)
      _ ≤ (lam.posPart + pi.posPart) ⊓ lam.negPart + (lam.posPart + pi.posPart) ⊓ pi.negPart :=
          inf_add_le_of_nonneg (add_nonneg lam.posPart_nonneg pi.posPart_nonneg)
            lam.negPart_nonneg pi.negPart_nonneg
      _ ≤ (lam.posPart ⊓ lam.negPart + pi.posPart ⊓ lam.negPart) +
          (lam.posPart ⊓ pi.negPart + pi.posPart ⊓ pi.negPart) := add_le_add hs1 hs2
      _ = 0 := by rw [posPart_inf_negPart, posPart_inf_negPart, hc1, hc2]; simp
  have hsplit : lam + pi = (lam.posPart + pi.posPart) - (lam.negPart + pi.negPart) := by
    conv_lhs => rw [← posPart_sub_negPart lam, ← posPart_sub_negPart pi]
    abel
  rw [hsplit]
  exact posPart_sub_eq_of_inf_eq_zero hdisj

/-- Total variation splits additively across a countably additive and a purely finitely additive
component: `(lam + pi).totalVar = lam.totalVar + pi.totalVar`. -/
theorem totalVar_add_eq_of_ca_of_pfa {lam pi : BoundedAddContent X}
    (hlam : lam.IsCountablyAdditive) (hpi : pi.IsPurelyFinitelyAdditive) :
    (lam + pi).totalVar = lam.totalVar + pi.totalVar := by
  obtain ⟨hpos, hneg⟩ := posPart_add_eq_of_ca_of_pfa hlam hpi
  rw [totalVar_def, hpos, hneg, totalVar_def, totalVar_def]; abel

/-- The total-variation norm splits additively across `ca(X, Σ)` and `pfa(X, Σ)`:
`‖lam + pi‖ = ‖lam‖ + ‖pi‖`. -/
theorem norm_add_eq_of_ca_of_pfa {lam pi : BoundedAddContent X}
    (hlam : lam.IsCountablyAdditive) (hpi : pi.IsPurelyFinitelyAdditive) :
    ‖lam + pi‖ = ‖lam‖ + ‖pi‖ := by
  rw [norm_def, totalVar_add_eq_of_ca_of_pfa hlam hpi, add_apply, norm_def, norm_def]

end LatticeBand

section CaSubmoduleClosure

/-- `caSubmodule X` is a norm-closed submodule of `BoundedAddContent X`. -/
theorem isClosed_caSubmodule (X : Type*) [MeasurableSpace X] :
    IsClosed (caSubmodule X : Set (BoundedAddContent X)) := by
  have hset : (caSubmodule X : Set (BoundedAddContent X)) =
      {μ : BoundedAddContent X | μ.IsCountablyAdditive} := by
    ext μ; exact mem_caSubmodule_iff
  rw [hset]
  exact isClosed_isCountablyAdditive

end CaSubmoduleClosure

/-! ### 2. Linearity, Sublattice, and Norm-Closure of `pfa(X, Σ)` -/

section PfaSubmodule

variable {X : Type*} [MeasurableSpace X]

theorem isPurelyFinitelyAdditive_zero : (0 : BoundedAddContent X).IsPurelyFinitelyAdditive := by
  rw [isPurelyFinitelyAdditive_iff_of_nonneg le_rfl]
  exact fun _ h0 hle _ ↦ le_antisymm hle h0

/-- A bounded additive content is purely finitely additive if and only if both `μ.posPart` and
`μ.negPart` are purely finitely additive. -/
theorem isPurelyFinitelyAdditive_iff_posPart_negPart {pi : BoundedAddContent X} :
    pi.IsPurelyFinitelyAdditive ↔
      pi.posPart.IsPurelyFinitelyAdditive ∧ pi.negPart.IsPurelyFinitelyAdditive := by
  rw [isPurelyFinitelyAdditive_def, isPurelyFinitelyAdditive_iff_of_nonneg pi.posPart_nonneg,
    isPurelyFinitelyAdditive_iff_of_nonneg pi.negPart_nonneg]

theorem IsPurelyFinitelyAdditive.posPart {pi : BoundedAddContent X}
    (hpi : pi.IsPurelyFinitelyAdditive) :
    pi.posPart.IsPurelyFinitelyAdditive :=
  (isPurelyFinitelyAdditive_iff_posPart_negPart.mp hpi).1

theorem IsPurelyFinitelyAdditive.negPart {pi : BoundedAddContent X}
    (hpi : pi.IsPurelyFinitelyAdditive) :
    pi.negPart.IsPurelyFinitelyAdditive :=
  (isPurelyFinitelyAdditive_iff_posPart_negPart.mp hpi).2

theorem IsPurelyFinitelyAdditive.totalVar {pi : BoundedAddContent X}
    (hpi : pi.IsPurelyFinitelyAdditive) :
    pi.totalVar.IsPurelyFinitelyAdditive :=
  (isPurelyFinitelyAdditive_iff_totalVar pi).mp hpi

private lemma isPurelyFinitelyAdditive_smul_of_nonneg {c : ℝ} (hc : 0 ≤ c)
    {pi : BoundedAddContent X} (hpi0 : 0 ≤ pi) (hpi : pi.IsPurelyFinitelyAdditive) :
    (c • pi).IsPurelyFinitelyAdditive := by
  rcases eq_or_lt_of_le hc with rfl | hc_pos
  · simpa using isPurelyFinitelyAdditive_zero
  · rw [isPurelyFinitelyAdditive_iff_of_nonneg (smul_nonneg hc hpi0)]
    intro lam hlam0 hle hlam_ca
    have hzero : c⁻¹ • lam = 0 :=
      (isPurelyFinitelyAdditive_iff_of_nonneg hpi0).mp hpi (c⁻¹ • lam)
        (smul_nonneg (inv_pos.mpr hc_pos).le hlam0)
        ((smul_le_smul_of_nonneg_left hle (inv_pos.mpr hc_pos).le).trans_eq
          (by rw [smul_smul, inv_mul_cancel₀ hc_pos.ne', one_smul]))
        (hlam_ca.smul c⁻¹)
    calc lam = c • (c⁻¹ • lam) := by rw [smul_smul, mul_inv_cancel₀ hc_pos.ne', one_smul]
      _ = 0 := by rw [hzero, smul_zero]

private lemma isPurelyFinitelyAdditive_add_of_nonneg {pi₁ pi₂ : BoundedAddContent X}
    (h10 : 0 ≤ pi₁) (h1 : pi₁.IsPurelyFinitelyAdditive)
    (h20 : 0 ≤ pi₂) (h2 : pi₂.IsPurelyFinitelyAdditive) :
    (pi₁ + pi₂).IsPurelyFinitelyAdditive := by
  rw [isPurelyFinitelyAdditive_iff_of_nonneg (add_nonneg h10 h20)]
  intro lam hlam0 hle hlam_ca
  have hlam_eq : lam = (lam - pi₁).posPart := by
    rw [← sub_inf_eq_posPart_sub lam pi₁, inf_eq_zero_of_ca_of_pfa hlam0 hlam_ca h10 h1, sub_zero]
  have hlam_le2 : lam ≤ pi₂ := by
    rw [hlam_eq]; exact posPart_le_of_le h20 (sub_le_iff_le_add'.mpr hle)
  exact (isPurelyFinitelyAdditive_iff_of_nonneg h20).mp h2 lam hlam0 hlam_le2 hlam_ca

/-- Domination in total variation preserves pure finite additivity: if `μ.totalVar ≤ pi.totalVar`
and `pi` is purely finitely additive, then `μ` is purely finitely additive. -/
theorem IsPurelyFinitelyAdditive.of_totalVar_le {μ pi : BoundedAddContent X}
    (hle : μ.totalVar ≤ pi.totalVar) (hpi : pi.IsPurelyFinitelyAdditive) :
    μ.IsPurelyFinitelyAdditive :=
  (isPurelyFinitelyAdditive_iff_totalVar μ).mpr
    (isPurelyFinitelyAdditive_of_le_of_nonneg μ.totalVar_nonneg hle hpi.totalVar)

theorem IsPurelyFinitelyAdditive.neg {pi : BoundedAddContent X}
    (hpi : pi.IsPurelyFinitelyAdditive) :
    (-pi).IsPurelyFinitelyAdditive :=
  (isPurelyFinitelyAdditive_iff_totalVar (-pi)).mpr (by simpa [totalVar_neg] using hpi.totalVar)

theorem IsPurelyFinitelyAdditive.add {pi₁ pi₂ : BoundedAddContent X}
    (h1 : pi₁.IsPurelyFinitelyAdditive) (h2 : pi₂.IsPurelyFinitelyAdditive) :
    (pi₁ + pi₂).IsPurelyFinitelyAdditive := by
  rw [isPurelyFinitelyAdditive_iff_totalVar]
  exact isPurelyFinitelyAdditive_of_le_of_nonneg (pi₁ + pi₂).totalVar_nonneg
    (totalVar_add_le pi₁ pi₂)
    (isPurelyFinitelyAdditive_add_of_nonneg pi₁.totalVar_nonneg h1.totalVar
      pi₂.totalVar_nonneg h2.totalVar)

theorem IsPurelyFinitelyAdditive.smul (c : ℝ) {pi : BoundedAddContent X}
    (hpi : pi.IsPurelyFinitelyAdditive) :
    (c • pi).IsPurelyFinitelyAdditive := by
  rw [isPurelyFinitelyAdditive_iff_totalVar, totalVar_smul]
  exact isPurelyFinitelyAdditive_smul_of_nonneg (abs_nonneg c) pi.totalVar_nonneg hpi.totalVar

theorem IsPurelyFinitelyAdditive.sub {pi₁ pi₂ : BoundedAddContent X}
    (h1 : pi₁.IsPurelyFinitelyAdditive) (h2 : pi₂.IsPurelyFinitelyAdditive) :
    (pi₁ - pi₂).IsPurelyFinitelyAdditive := by
  rw [sub_eq_add_neg]; exact h1.add h2.neg

theorem IsPurelyFinitelyAdditive.sup {pi₁ pi₂ : BoundedAddContent X}
    (h1 : pi₁.IsPurelyFinitelyAdditive) (h2 : pi₂.IsPurelyFinitelyAdditive) :
    (pi₁ ⊔ pi₂).IsPurelyFinitelyAdditive :=
  (isPurelyFinitelyAdditive_iff_totalVar _).mpr
    (isPurelyFinitelyAdditive_of_le_of_nonneg (pi₁ ⊔ pi₂).totalVar_nonneg
      (abs_sup_le_totalVar_add pi₁ pi₂) (h1.totalVar.add h2.totalVar))

theorem IsPurelyFinitelyAdditive.inf {pi₁ pi₂ : BoundedAddContent X}
    (h1 : pi₁.IsPurelyFinitelyAdditive) (h2 : pi₂.IsPurelyFinitelyAdditive) :
    (pi₁ ⊓ pi₂).IsPurelyFinitelyAdditive :=
  (isPurelyFinitelyAdditive_iff_totalVar _).mpr
    (isPurelyFinitelyAdditive_of_le_of_nonneg (pi₁ ⊓ pi₂).totalVar_nonneg
      (abs_inf_le_totalVar_add pi₁ pi₂) (h1.totalVar.add h2.totalVar))

/-- The subspace `pfa(X, Σ)` of purely finitely additive bounded contents is norm-closed. -/
theorem isClosed_isPurelyFinitelyAdditive :
    IsClosed {μ : BoundedAddContent X | μ.IsPurelyFinitelyAdditive} := by
  refine isSeqClosed_iff_isClosed.mp fun u μ hu hlim ↦ ?_
  change μ.IsPurelyFinitelyAdditive
  rw [isPurelyFinitelyAdditive_iff_totalVar,
    isPurelyFinitelyAdditive_iff_of_nonneg μ.totalVar_nonneg]
  intro lam hlam0 hle hlam_ca
  have hle_sum (n : ℕ) : μ.totalVar ≤ (u n).totalVar + (μ - u n).totalVar := by
    have hsplit : μ = u n + (μ - u n) := by abel
    conv_lhs => rw [hsplit]
    exact totalVar_add_le (u n) (μ - u n)
  have hlam_le_err (n : ℕ) : lam ≤ (μ - u n).totalVar := by
    have hdisj := inf_eq_zero_of_ca_of_pfa hlam0 hlam_ca (u n).totalVar_nonneg (hu n).totalVar
    have hlam_eq : lam = (lam - (u n).totalVar).posPart := by
      rw [← sub_inf_eq_posPart_sub lam (u n).totalVar, hdisj, sub_zero]
    rw [hlam_eq]
    exact posPart_le_of_le (μ - u n).totalVar_nonneg
      (sub_le_iff_le_add'.mpr (hle.trans (hle_sum n)))
  have hnorm_lim : Tendsto (fun n ↦ ‖μ - u n‖) atTop (𝓝 0) := by
    simpa only [norm_sub_rev] using tendsto_iff_norm_sub_tendsto_zero.mp hlim
  exact (eq_zero_iff_univ_eq_zero_of_nonneg hlam0).mpr
    (le_antisymm (le_of_tendsto_of_tendsto' tendsto_const_nhds hnorm_lim
      (fun n ↦ by rw [norm_def]; exact hlam_le_err n Set.univ MeasurableSet.univ))
      (hlam0 Set.univ MeasurableSet.univ))

end PfaSubmodule

section PfaSubmoduleDef

/-- The `ℝ`-submodule `pfa(X, Σ)` of purely finitely additive bounded contents. -/
def pfaSubmodule (X : Type*) [MeasurableSpace X] : Submodule ℝ (BoundedAddContent X) where
  carrier := {μ | μ.IsPurelyFinitelyAdditive}
  zero_mem' := isPurelyFinitelyAdditive_zero
  add_mem' h1 h2 := h1.add h2
  smul_mem' c _ h := h.smul c

@[simp, grind =]
theorem mem_pfaSubmodule_iff {X : Type*} [MeasurableSpace X] {μ : BoundedAddContent X} :
    μ ∈ pfaSubmodule X ↔ μ.IsPurelyFinitelyAdditive := Iff.rfl

/-- `pfaSubmodule X` is a norm-closed submodule of `BoundedAddContent X`. -/
theorem isClosed_pfaSubmodule (X : Type*) [MeasurableSpace X] :
    IsClosed (pfaSubmodule X : Set (BoundedAddContent X)) :=
  isClosed_isPurelyFinitelyAdditive

end PfaSubmoduleDef

/-! ### 3. Alexandroff–Yosida–Hewitt Decomposition -/

section YosidaHewitt

variable {X : Type*} [MeasurableSpace X]

private lemma exists_seq_caPartNonneg (μ : BoundedAddContent X) (hμ : 0 ≤ μ) :
    ∃ seq : ℕ → BoundedAddContent X,
      (∀ n, 0 ≤ seq n ∧ seq n ≤ μ ∧ (seq n).IsCountablyAdditive) ∧
      Monotone seq ∧
      Tendsto (fun n ↦ (seq n) Set.univ) atTop
        (𝓝 (sSup ((fun lam : BoundedAddContent X ↦ lam Set.univ) ''
          {lam | 0 ≤ lam ∧ lam ≤ μ ∧ lam.IsCountablyAdditive}))) := by
  let C : Set (BoundedAddContent X) := {lam | 0 ≤ lam ∧ lam ≤ μ ∧ lam.IsCountablyAdditive}
  let S : Set ℝ := (fun lam : BoundedAddContent X ↦ lam Set.univ) '' C
  have hSne : S.Nonempty := ⟨0, 0, ⟨le_rfl, hμ, isCountablyAdditive_zero⟩, rfl⟩
  have hSbdd : BddAbove S :=
    ⟨μ Set.univ, by rintro _ ⟨lam, hlam, rfl⟩; exact hlam.2.1 Set.univ MeasurableSet.univ⟩
  have hex (n : ℕ) : ∃ lam ∈ C, sSup S - 1 / ((n : ℝ) + 1) < lam Set.univ := by
    have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) :=
      one_div_pos.mpr (add_pos_of_nonneg_of_pos (Nat.cast_nonneg n) zero_lt_one)
    obtain ⟨_, ⟨lam, hlam, rfl⟩, hr⟩ := exists_lt_of_lt_csSup hSne (sub_lt_self (sSup S) hpos)
    exact ⟨lam, hlam, hr⟩
  let a : ℕ → BoundedAddContent X := fun n ↦ (hex n).choose
  let seq : ℕ → BoundedAddContent X := Nat.rec (a 0) (fun n prev ↦ prev ⊔ a (n + 1))
  have hseqC : ∀ n, seq n ∈ C := fun n ↦ by
    induction n with
    | zero => exact (hex 0).choose_spec.1
    | succ n ih => exact ⟨le_sup_of_le_left ih.1, sup_le ih.2.1 (hex (n + 1)).choose_spec.1.2.1,
        ih.2.2.sup (hex (n + 1)).choose_spec.1.2.2⟩
  have ha_le_seq : ∀ n, a n ≤ seq n := fun n ↦ by cases n <;> [exact le_rfl; exact le_sup_right]
  refine ⟨seq, hseqC, monotone_nat_of_le_succ fun _ ↦ le_sup_left, ?_⟩
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le
    (by simpa using tendsto_const_nhds.sub (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)))
    tendsto_const_nhds
    (fun n ↦ (hex n).choose_spec.2.le.trans (ha_le_seq n Set.univ MeasurableSet.univ))
    (fun n ↦ le_csSup hSbdd ⟨seq n, hseqC n, rfl⟩)

/-- For any nonnegative bounded additive content `μ`, there exists a largest countably additive
measure `L` with `0 ≤ L ≤ μ`, whose total mass `L Set.univ` equals the supremum of `lam Set.univ`
over all countably additive `0 ≤ lam ≤ μ`. -/
theorem exists_caPart_of_nonneg (μ : BoundedAddContent X) (hμ : 0 ≤ μ) :
    ∃ L : BoundedAddContent X,
      (0 ≤ L ∧ L ≤ μ ∧ L.IsCountablyAdditive) ∧
      L Set.univ = sSup ((fun lam : BoundedAddContent X ↦ lam Set.univ) ''
        {lam | 0 ≤ lam ∧ lam ≤ μ ∧ lam.IsCountablyAdditive}) ∧
      ∀ lam : BoundedAddContent X, 0 ≤ lam → lam ≤ μ → lam.IsCountablyAdditive → lam ≤ L := by
  let C : Set (BoundedAddContent X) := {lam | 0 ≤ lam ∧ lam ≤ μ ∧ lam.IsCountablyAdditive}
  let S : Set ℝ := (fun lam : BoundedAddContent X ↦ lam Set.univ) '' C
  have hSbdd : BddAbove S :=
    ⟨μ Set.univ, by rintro _ ⟨lam, hlam, rfl⟩; exact hlam.2.1 Set.univ MeasurableSet.univ⟩
  obtain ⟨seq, hseqC, hseq_mono, hlim_univ⟩ := exists_seq_caPartNonneg μ hμ
  have h_cauchy : CauchySeq seq := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := (Metric.cauchySeq_iff.mp hlim_univ.cauchySeq) ε hε
    refine ⟨N, fun m hm n hn ↦ ?_⟩
    rcases le_total n m with hnm | hmn
    · rw [dist_eq_norm, norm_eq_univ_of_nonneg (sub_nonneg.mpr (hseq_mono hnm)), sub_apply]
      simpa only [Real.dist_eq,
        abs_of_nonneg (sub_nonneg.mpr (hseq_mono hnm Set.univ MeasurableSet.univ))] using
        hN m hm n hn
    · rw [dist_comm, dist_eq_norm, norm_eq_univ_of_nonneg (sub_nonneg.mpr (hseq_mono hmn)),
        sub_apply]
      simpa only [Real.dist_eq,
        abs_of_nonneg (sub_nonneg.mpr (hseq_mono hmn Set.univ MeasurableSet.univ))] using
        hN n hn m hm
  obtain ⟨L, hL_lim⟩ := cauchySeq_tendsto_of_complete h_cauchy
  have hL0 : 0 ≤ L :=
    isClosed_nonneg.mem_of_tendsto hL_lim (Eventually.of_forall fun n ↦ (hseqC n).1)
  have hL_le : L ≤ μ := le_of_tendsto hL_lim (Eventually.of_forall fun n ↦ (hseqC n).2.1)
  have hL_ca : L.IsCountablyAdditive :=
    isClosed_isCountablyAdditive.mem_of_tendsto hL_lim (Eventually.of_forall fun n ↦ (hseqC n).2.2)
  have heval_cont : Continuous fun ν : BoundedAddContent X ↦ ν Set.univ := by
    refine Metric.continuous_iff.mpr fun ν ε hε ↦ ⟨ε, hε, fun η hη ↦ ?_⟩
    rw [Real.dist_eq, ← sub_apply]
    exact (abs_apply_le_norm (η - ν) Set.univ).trans_lt (by simpa [dist_eq_norm] using hη)
  have hL_univ : L Set.univ = sSup S :=
    tendsto_nhds_unique (heval_cont.continuousAt.tendsto.comp hL_lim) hlim_univ
  refine ⟨L, ⟨hL0, hL_le, hL_ca⟩, hL_univ, fun lam hlam0 hlam_le hlam_ca ↦ ?_⟩
  have hsup_univ : (lam ⊔ L) Set.univ ≤ L Set.univ := by
    rw [hL_univ]
    exact le_csSup hSbdd ⟨lam ⊔ L, ⟨le_sup_of_le_left hlam0, sup_le hlam_le hL_le,
      hlam_ca.sup hL_ca⟩, rfl⟩
  have hdiff0 : 0 ≤ (lam ⊔ L) - L := sub_nonneg.mpr le_sup_right
  have hdiff_univ : ((lam ⊔ L) - L) Set.univ = 0 := by
    rw [sub_apply]
    exact le_antisymm (sub_nonpos.mpr hsup_univ) (hdiff0 Set.univ MeasurableSet.univ)
  exact le_sup_left.trans_eq (sub_eq_zero.mp ((eq_zero_iff_univ_eq_zero_of_nonneg hdiff0).mpr
    hdiff_univ))

/-- The countably additive part `μ_c` of `μ` in the Alexandroff–Yosida–Hewitt decomposition
`μ = μ_c + μ_p`. For `0 ≤ μ`, `caPart μ` is the norm-limit of an increasing sequence in
`{ lam | 0 ≤ lam ∧ lam ≤ μ ∧ lam.IsCountablyAdditive }` whose total masses approach the supremum;
for general `μ`, `caPart μ = caPart μ⁺ - caPart μ⁻`. -/
def caPart (μ : BoundedAddContent X) : BoundedAddContent X :=
  (exists_caPart_of_nonneg μ.posPart μ.posPart_nonneg).choose -
    (exists_caPart_of_nonneg μ.negPart μ.negPart_nonneg).choose

/-- The purely finitely additive part `μ_p := μ - μ.caPart` of `μ` in the
Alexandroff–Yosida–Hewitt decomposition. -/
def pfaPart (μ : BoundedAddContent X) : BoundedAddContent X :=
  μ - μ.caPart

theorem pfaPart_def (μ : BoundedAddContent X) : μ.pfaPart = μ - μ.caPart := by rw [pfaPart]

/-- Reconstruction identity `μ.caPart + μ.pfaPart = μ`. -/
theorem caPart_add_pfaPart (μ : BoundedAddContent X) : μ.caPart + μ.pfaPart = μ := by
  rw [pfaPart_def, add_sub_cancel]

private lemma choose_caPart_zero :
    (exists_caPart_of_nonneg (0 : BoundedAddContent X) le_rfl).choose = 0 :=
  le_antisymm
    (exists_caPart_of_nonneg (0 : BoundedAddContent X) le_rfl).choose_spec.1.2.1
    (exists_caPart_of_nonneg (0 : BoundedAddContent X) le_rfl).choose_spec.1.1

private lemma choose_caPart_congr {μ ν : BoundedAddContent X} (h : μ = ν)
    (hμ : 0 ≤ μ) (hν : 0 ≤ ν) :
    (exists_caPart_of_nonneg μ hμ).choose = (exists_caPart_of_nonneg ν hν).choose := by
  subst h; rfl

private lemma caPart_eq_choose_of_nonneg {μ : BoundedAddContent X} (hμ : 0 ≤ μ) :
    μ.caPart = (exists_caPart_of_nonneg μ hμ).choose := by
  rw [caPart, choose_caPart_congr (posPart_eq_self_of_nonneg hμ) μ.posPart_nonneg hμ,
    choose_caPart_congr (negPart_eq_zero_of_nonneg hμ) μ.negPart_nonneg le_rfl,
    choose_caPart_zero, sub_zero]

/-- The countably additive part `μ.caPart` is countably additive. -/
theorem isCountablyAdditive_caPart (μ : BoundedAddContent X) :
    μ.caPart.IsCountablyAdditive :=
  ((exists_caPart_of_nonneg μ.posPart μ.posPart_nonneg).choose_spec.1.2.2).sub
    ((exists_caPart_of_nonneg μ.negPart μ.negPart_nonneg).choose_spec.1.2.2)

theorem caPart_nonneg {μ : BoundedAddContent X} (hμ : 0 ≤ μ) : 0 ≤ μ.caPart := by
  rw [caPart_eq_choose_of_nonneg hμ]; exact (exists_caPart_of_nonneg μ hμ).choose_spec.1.1

theorem caPart_le_of_nonneg {μ : BoundedAddContent X} (hμ : 0 ≤ μ) : μ.caPart ≤ μ := by
  rw [caPart_eq_choose_of_nonneg hμ]; exact (exists_caPart_of_nonneg μ hμ).choose_spec.1.2.1

theorem pfaPart_nonneg {μ : BoundedAddContent X} (hμ : 0 ≤ μ) : 0 ≤ μ.pfaPart :=
  sub_nonneg.mpr (caPart_le_of_nonneg hμ)

theorem pfaPart_le_of_nonneg {μ : BoundedAddContent X} (hμ : 0 ≤ μ) : μ.pfaPart ≤ μ :=
  sub_le_self μ (caPart_nonneg hμ)

/-- Maximality of `μ.caPart` for nonnegative `μ`: any nonnegative countably additive measure
`lam ≤ μ` satisfies `lam ≤ μ.caPart`. -/
theorem le_caPart_of_le_of_ca {lam μ : BoundedAddContent X} (hμ : 0 ≤ μ)
    (hlam0 : 0 ≤ lam) (hle : lam ≤ μ) (hca : lam.IsCountablyAdditive) :
    lam ≤ μ.caPart := by
  rw [caPart_eq_choose_of_nonneg hμ]
  exact (exists_caPart_of_nonneg μ hμ).choose_spec.2.2 lam hlam0 hle hca

private lemma isPurelyFinitelyAdditive_pfaPart_of_nonneg {μ : BoundedAddContent X} (hμ : 0 ≤ μ) :
    μ.pfaPart.IsPurelyFinitelyAdditive := by
  rw [isPurelyFinitelyAdditive_iff_of_nonneg (pfaPart_nonneg hμ)]
  intro rho hrho0 hrho_le hrho_ca
  have hle_ca := le_caPart_of_le_of_ca hμ (add_nonneg (caPart_nonneg hμ) hrho0)
    ((add_le_add_right hrho_le μ.caPart).trans_eq (caPart_add_pfaPart μ))
    ((isCountablyAdditive_caPart μ).add hrho_ca)
  exact le_antisymm (by simpa using sub_le_sub_right hle_ca μ.caPart) hrho0

/-- The purely finitely additive part `μ.pfaPart` is purely finitely additive. -/
theorem isPurelyFinitelyAdditive_pfaPart (μ : BoundedAddContent X) :
    μ.pfaPart.IsPurelyFinitelyAdditive := by
  have hca : μ.caPart = μ.posPart.caPart - μ.negPart.caPart := by
    rw [caPart_eq_choose_of_nonneg μ.posPart_nonneg, caPart_eq_choose_of_nonneg μ.negPart_nonneg]
    rfl
  have hpfa_eq : μ.pfaPart = μ.posPart.pfaPart - μ.negPart.pfaPart := by
    calc μ.pfaPart
      _ = μ - μ.caPart := rfl
      _ = (μ.posPart - μ.negPart) - (μ.posPart.caPart - μ.negPart.caPart) := by
          nth_rw 1 [← posPart_sub_negPart μ]; rw [hca]
      _ = (μ.posPart - μ.posPart.caPart) - (μ.negPart - μ.negPart.caPart) := by abel
      _ = μ.posPart.pfaPart - μ.negPart.pfaPart := rfl
  rw [hpfa_eq]
  exact (isPurelyFinitelyAdditive_pfaPart_of_nonneg μ.posPart_nonneg).sub
    (isPurelyFinitelyAdditive_pfaPart_of_nonneg μ.negPart_nonneg)

/-- Characterization of the unique Alexandroff–Yosida–Hewitt decomposition: any splitting
`lam + pi = μ` with `lam` countably additive and `pi` purely finitely additive satisfies
`lam = μ.caPart` and `pi = μ.pfaPart`. -/
theorem eq_caPart_and_pfaPart_of_add {μ lam pi : BoundedAddContent X}
    (hlam : lam.IsCountablyAdditive) (hpi : pi.IsPurelyFinitelyAdditive) (hsum : lam + pi = μ) :
    lam = μ.caPart ∧ pi = μ.pfaPart := by
  have hdiff : lam - μ.caPart = μ.pfaPart - pi := by
    calc lam - μ.caPart
      _ = (lam + pi) - μ.caPart - pi := by abel
      _ = (μ.caPart + μ.pfaPart) - μ.caPart - pi := by rw [hsum, caPart_add_pfaPart μ]
      _ = μ.pfaPart - pi := by abel
  have hzero : lam - μ.caPart = 0 :=
    eq_zero_of_isCountablyAdditive_of_isPurelyFinitelyAdditive
      (hlam.sub (isCountablyAdditive_caPart μ))
      (by rw [hdiff]; exact (isPurelyFinitelyAdditive_pfaPart μ).sub hpi)
  refine ⟨sub_eq_zero.mp hzero, ?_⟩
  rw [hzero] at hdiff
  exact (sub_eq_zero.mp hdiff.symm).symm

/-- **Alexandroff–Yosida–Hewitt decomposition**: every bounded finitely additive signed measure `μ`
admits a unique decomposition `μ = p.1 + p.2` with `p.1` countably additive and `p.2` purely
finitely additive. -/
theorem existsUnique_ca_add_pfa (μ : BoundedAddContent X) :
    ∃! p : BoundedAddContent X × BoundedAddContent X,
      p.1.IsCountablyAdditive ∧ p.2.IsPurelyFinitelyAdditive ∧ p.1 + p.2 = μ := by
  refine ⟨(μ.caPart, μ.pfaPart),
    ⟨isCountablyAdditive_caPart μ, isPurelyFinitelyAdditive_pfaPart μ, caPart_add_pfaPart μ⟩, ?_⟩
  rintro ⟨lam, pi⟩ ⟨hlam, hpi, hsum⟩
  obtain ⟨rfl, rfl⟩ := eq_caPart_and_pfaPart_of_add hlam hpi hsum
  rfl

@[simp]
theorem caPart_zero : (0 : BoundedAddContent X).caPart = 0 := by
  rw [caPart_eq_choose_of_nonneg le_rfl, choose_caPart_zero]

@[simp]
theorem pfaPart_zero : (0 : BoundedAddContent X).pfaPart = 0 := by
  rw [pfaPart_def, caPart_zero, sub_zero]

private lemma caPart_add_eq (μ ν : BoundedAddContent X) :
    μ.caPart + ν.caPart = (μ + ν).caPart ∧ μ.pfaPart + ν.pfaPart = (μ + ν).pfaPart :=
  eq_caPart_and_pfaPart_of_add
    ((isCountablyAdditive_caPart μ).add (isCountablyAdditive_caPart ν))
    ((isPurelyFinitelyAdditive_pfaPart μ).add (isPurelyFinitelyAdditive_pfaPart ν))
    (by calc (μ.caPart + ν.caPart) + (μ.pfaPart + ν.pfaPart)
      _ = (μ.caPart + μ.pfaPart) + (ν.caPart + ν.pfaPart) := by abel
      _ = μ + ν := by rw [caPart_add_pfaPart, caPart_add_pfaPart])

theorem caPart_add (μ ν : BoundedAddContent X) : (μ + ν).caPart = μ.caPart + ν.caPart :=
  (caPart_add_eq μ ν).1.symm

theorem pfaPart_add (μ ν : BoundedAddContent X) : (μ + ν).pfaPart = μ.pfaPart + ν.pfaPart :=
  (caPart_add_eq μ ν).2.symm

private lemma caPart_smul_eq (c : ℝ) (μ : BoundedAddContent X) :
    c • μ.caPart = (c • μ).caPart ∧ c • μ.pfaPart = (c • μ).pfaPart :=
  eq_caPart_and_pfaPart_of_add
    ((isCountablyAdditive_caPart μ).smul c)
    ((isPurelyFinitelyAdditive_pfaPart μ).smul c)
    (by rw [← smul_add, caPart_add_pfaPart])

theorem caPart_smul (c : ℝ) (μ : BoundedAddContent X) : (c • μ).caPart = c • μ.caPart :=
  (caPart_smul_eq c μ).1.symm

theorem pfaPart_smul (c : ℝ) (μ : BoundedAddContent X) : (c • μ).pfaPart = c • μ.pfaPart :=
  (caPart_smul_eq c μ).2.symm

theorem caPart_neg (μ : BoundedAddContent X) : (-μ).caPart = -μ.caPart := by
  simpa using caPart_smul (-1) μ

theorem pfaPart_neg (μ : BoundedAddContent X) : (-μ).pfaPart = -μ.pfaPart := by
  simpa using pfaPart_smul (-1) μ

theorem caPart_sub (μ ν : BoundedAddContent X) : (μ - ν).caPart = μ.caPart - ν.caPart := by
  rw [sub_eq_add_neg, caPart_add, caPart_neg, ← sub_eq_add_neg]

theorem pfaPart_sub (μ ν : BoundedAddContent X) : (μ - ν).pfaPart = μ.pfaPart - ν.pfaPart := by
  rw [sub_eq_add_neg, pfaPart_add, pfaPart_neg, ← sub_eq_add_neg]

theorem caPart_eq_self_of_ca {μ : BoundedAddContent X} (hμ : μ.IsCountablyAdditive) :
    μ.caPart = μ :=
  (eq_caPart_and_pfaPart_of_add hμ isPurelyFinitelyAdditive_zero (add_zero μ)).1.symm

theorem pfaPart_eq_zero_of_ca {μ : BoundedAddContent X} (hμ : μ.IsCountablyAdditive) :
    μ.pfaPart = 0 :=
  (eq_caPart_and_pfaPart_of_add hμ isPurelyFinitelyAdditive_zero (add_zero μ)).2.symm

theorem pfaPart_eq_self_of_pfa {μ : BoundedAddContent X} (hμ : μ.IsPurelyFinitelyAdditive) :
    μ.pfaPart = μ :=
  (eq_caPart_and_pfaPart_of_add isCountablyAdditive_zero hμ (zero_add μ)).2.symm

theorem caPart_eq_zero_of_pfa {μ : BoundedAddContent X} (hμ : μ.IsPurelyFinitelyAdditive) :
    μ.caPart = 0 :=
  (eq_caPart_and_pfaPart_of_add isCountablyAdditive_zero hμ (zero_add μ)).1.symm

theorem caPart_mono {μ ν : BoundedAddContent X} (h : μ ≤ ν) : μ.caPart ≤ ν.caPart := by
  rw [← sub_nonneg, ← caPart_sub]; exact caPart_nonneg (sub_nonneg.mpr h)

theorem pfaPart_mono {μ ν : BoundedAddContent X} (h : μ ≤ ν) : μ.pfaPart ≤ ν.pfaPart := by
  rw [← sub_nonneg, ← pfaPart_sub]; exact pfaPart_nonneg (sub_nonneg.mpr h)

theorem caPart_posPart (μ : BoundedAddContent X) : μ.posPart.caPart = μ.caPart.posPart := by
  have hpos := (posPart_add_eq_of_ca_of_pfa (isCountablyAdditive_caPart μ)
    (isPurelyFinitelyAdditive_pfaPart μ)).1
  rw [caPart_add_pfaPart] at hpos
  exact (eq_caPart_and_pfaPart_of_add (isCountablyAdditive_caPart μ).posPart
    (isPurelyFinitelyAdditive_pfaPart μ).posPart hpos.symm).1.symm

theorem caPart_sup (μ ν : BoundedAddContent X) : (μ ⊔ ν).caPart = μ.caPart ⊔ ν.caPart := by
  have hsup_eq (α β : BoundedAddContent X) : α ⊔ β = α + (β - α).posPart := by
    calc α ⊔ β = β ⊔ α := sup_comm _ _
      _ = (β + α) - (β ⊓ α) := by rw [← inf_add_sup β α]; abel
      _ = α + (β - (β ⊓ α)) := by abel
      _ = α + (β - α).posPart := by rw [sub_inf_eq_posPart_sub]
  rw [hsup_eq μ ν, caPart_add, caPart_posPart, caPart_sub, ← hsup_eq μ.caPart ν.caPart]

theorem caPart_inf (μ ν : BoundedAddContent X) : (μ ⊓ ν).caPart = μ.caPart ⊓ ν.caPart := by
  rw [inf_eq_neg_sup_neg, caPart_neg, caPart_sup, caPart_neg, caPart_neg, ← inf_eq_neg_sup_neg]

theorem totalVar_eq_totalVar_caPart_add_totalVar_pfaPart (μ : BoundedAddContent X) :
    μ.totalVar = μ.caPart.totalVar + μ.pfaPart.totalVar := by
  calc μ.totalVar = (μ.caPart + μ.pfaPart).totalVar := by rw [caPart_add_pfaPart]
    _ = μ.caPart.totalVar + μ.pfaPart.totalVar :=
        totalVar_add_eq_of_ca_of_pfa (isCountablyAdditive_caPart μ)
          (isPurelyFinitelyAdditive_pfaPart μ)

/-- Norm splitting in the Alexandroff–Yosida–Hewitt decomposition:
`‖μ‖ = ‖μ.caPart‖ + ‖μ.pfaPart‖`. -/
theorem norm_eq_norm_caPart_add_norm_pfaPart (μ : BoundedAddContent X) :
    ‖μ‖ = ‖μ.caPart‖ + ‖μ.pfaPart‖ := by
  calc ‖μ‖ = ‖μ.caPart + μ.pfaPart‖ := by rw [caPart_add_pfaPart]
    _ = ‖μ.caPart‖ + ‖μ.pfaPart‖ :=
        norm_add_eq_of_ca_of_pfa (isCountablyAdditive_caPart μ)
          (isPurelyFinitelyAdditive_pfaPart μ)

theorem norm_caPart_le (μ : BoundedAddContent X) : ‖μ.caPart‖ ≤ ‖μ‖ := by
  calc ‖μ.caPart‖ ≤ ‖μ.caPart‖ + ‖μ.pfaPart‖ := le_add_of_nonneg_right (norm_nonneg μ.pfaPart)
    _ = ‖μ‖ := (norm_eq_norm_caPart_add_norm_pfaPart μ).symm

theorem norm_pfaPart_le (μ : BoundedAddContent X) : ‖μ.pfaPart‖ ≤ ‖μ‖ := by
  calc ‖μ.pfaPart‖ ≤ ‖μ.caPart‖ + ‖μ.pfaPart‖ := le_add_of_nonneg_left (norm_nonneg μ.caPart)
    _ = ‖μ‖ := (norm_eq_norm_caPart_add_norm_pfaPart μ).symm

end YosidaHewitt

section ComplSubmodules

/-- `ba(X, Σ) = ca(X, Σ) ⊕ pfa(X, Σ)` as complementary submodules. -/
theorem isCompl_caSubmodule_pfaSubmodule (X : Type*) [MeasurableSpace X] :
    IsCompl (caSubmodule X) (pfaSubmodule X) := by
  refine ⟨?_, ?_⟩
  · rw [Submodule.disjoint_def]
    exact fun _ hca hpfa ↦ eq_zero_of_isCountablyAdditive_of_isPurelyFinitelyAdditive
      (mem_caSubmodule_iff.mp hca) (mem_pfaSubmodule_iff.mp hpfa)
  · rw [codisjoint_iff, eq_top_iff]
    exact fun μ _ ↦ Submodule.mem_sup.mpr ⟨μ.caPart,
      mem_caSubmodule_iff.mpr (isCountablyAdditive_caPart μ),
      μ.pfaPart, mem_pfaSubmodule_iff.mpr (isPurelyFinitelyAdditive_pfaPart μ),
      caPart_add_pfaPart μ⟩

end ComplSubmodules

/-! ### 4. Disjointness, $\varepsilon$-Separation, and Mutual Singularity -/

section Singularity

variable {X : Type*} [MeasurableSpace X]

/-- Two bounded additive contents `μ` and `ν` are mutually singular if there exist disjoint
measurable sets `D₁` and `D₂` carrying their full total masses `μ D₁ = μ Set.univ` and
`ν D₂ = ν Set.univ`. -/
def IsMutuallySingular (μ ν : BoundedAddContent X) : Prop :=
  ∃ D₁ D₂ : Set X, MeasurableSet D₁ ∧ MeasurableSet D₂ ∧ Disjoint D₁ D₂ ∧
    μ D₁ = μ Set.univ ∧ ν D₂ = ν Set.univ

theorem isMutuallySingular_def (μ ν : BoundedAddContent X) :
    IsMutuallySingular μ ν ↔
      ∃ D₁ D₂ : Set X, MeasurableSet D₁ ∧ MeasurableSet D₂ ∧ Disjoint D₁ D₂ ∧
        μ D₁ = μ Set.univ ∧ ν D₂ = ν Set.univ := Iff.rfl

@[grind =]
theorem isMutuallySingular_iff (μ ν : BoundedAddContent X) :
    IsMutuallySingular μ ν ↔
      ∃ D₁ D₂ : Set X, MeasurableSet D₁ ∧ MeasurableSet D₂ ∧ Disjoint D₁ D₂ ∧
        μ D₁ = μ Set.univ ∧ ν D₂ = ν Set.univ := Iff.rfl

theorem IsMutuallySingular.symm {μ ν : BoundedAddContent X} (h : IsMutuallySingular μ ν) :
    IsMutuallySingular ν μ := by
  obtain ⟨D₁, D₂, hD₁, hD₂, hdisj, h1, h2⟩ := h
  exact ⟨D₂, D₁, hD₂, hD₁, hdisj.symm, h2, h1⟩

private lemma isMutuallySingular_iff_of_nonneg_right {μ ν : BoundedAddContent X} (hν : 0 ≤ ν) :
    IsMutuallySingular μ ν ↔ ∃ E : Set X, MeasurableSet E ∧ μ Eᶜ = 0 ∧ ν E = 0 := by
  constructor
  · rintro ⟨D₁, D₂, hD₁, hD₂, hdisj, h1, h2⟩
    refine ⟨D₁, hD₁, by rw [μ.apply_compl hD₁, h1, sub_self], ?_⟩
    have hle : ν D₁ ≤ ν D₂ᶜ := mono_of_nonneg hν hD₁ hD₂.compl hdisj.subset_compl_right
    rw [ν.apply_compl hD₂, h2, sub_self] at hle
    exact le_antisymm hle (hν D₁ hD₁)
  · rintro ⟨E, hE, hμE, hνE⟩
    refine ⟨E, Eᶜ, hE, hE.compl, disjoint_compl_right, ?_, ?_⟩
    · have hc := μ.apply_compl hE; rw [hμE] at hc; linarith
    · rw [ν.apply_compl hE, hνE, sub_zero]

private lemma inf_univ_le_add_compl {μ ν : BoundedAddContent X} (hμ : 0 ≤ μ) (hν : 0 ≤ ν)
    {E : Set X} (hE : MeasurableSet E) :
    (μ ⊓ ν) Set.univ ≤ μ E + ν Eᶜ := by
  rw [inf_apply_of_nonneg hμ hν MeasurableSet.univ]
  have hS_bdd : BddBelow
      {r : ℝ | ∃ C, MeasurableSet C ∧ C ⊆ Set.univ ∧ r = μ C + ν (Set.univ \ C)} :=
    ⟨0, by rintro r ⟨C, hC, _, rfl⟩
           exact add_nonneg (hμ C hC) (hν (Set.univ \ C) (MeasurableSet.univ.diff hC))⟩
  have hle := csInf_le hS_bdd ⟨E, hE, subset_univ E, rfl⟩
  rwa [← compl_eq_univ_sdiff] at hle

/-- Mutually singular nonnegative bounded additive contents are lattice-disjoint. -/
theorem inf_eq_zero_of_isMutuallySingular {μ ν : BoundedAddContent X}
    (hμ : 0 ≤ μ) (hν : 0 ≤ ν) (hsing : IsMutuallySingular μ ν) :
    μ ⊓ ν = 0 := by
  obtain ⟨E, hE, hμE, hνE⟩ := (isMutuallySingular_iff_of_nonneg_right hν).mp hsing
  rw [inf_eq_zero_iff_of_nonneg hμ hν]
  refine le_antisymm ?_ (le_inf hμ hν Set.univ MeasurableSet.univ)
  have hle := inf_univ_le_add_compl hμ hν hE.compl
  rwa [compl_compl, hμE, hνE, add_zero] at hle

/-- Lattice-disjoint nonnegative bounded additive contents admit measurable $\varepsilon$-separating
sets for any positive tolerances `α, β > 0`. -/
theorem exists_measurableSet_le_of_inf_eq_zero {μ ν : BoundedAddContent X}
    (hμ : 0 ≤ μ) (hν : 0 ≤ ν) (hdisj : μ ⊓ ν = 0) {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    ∃ E : Set X, MeasurableSet E ∧ μ E ≤ α ∧ ν Eᶜ ≤ β := by
  let S : Set ℝ := {r : ℝ | ∃ C, MeasurableSet C ∧ C ⊆ Set.univ ∧ r = μ C + ν (Set.univ \ C)}
  have hS_ne : S.Nonempty := ⟨ν Set.univ, ∅, MeasurableSet.empty, empty_subset _, by simp⟩
  have hS_bdd : BddBelow S :=
    ⟨0, by rintro r ⟨C, hC, _, rfl⟩
           exact add_nonneg (hμ C hC) (hν (Set.univ \ C) (MeasurableSet.univ.diff hC))⟩
  have hinf0 : (μ ⊓ ν) Set.univ = 0 := by simp [hdisj]
  rw [inf_apply_of_nonneg hμ hν MeasurableSet.univ] at hinf0
  obtain ⟨_, ⟨E, hE, _, rfl⟩, hr⟩ := (csInf_lt_iff hS_bdd hS_ne).mp (hinf0 ▸ lt_min hα hβ)
  rw [← compl_eq_univ_sdiff] at hr
  have hE0 : 0 ≤ μ E := hμ E hE
  have hEc0 : 0 ≤ ν Eᶜ := hν Eᶜ hE.compl
  exact ⟨E, hE, by linarith [min_le_left α β], by linarith [min_le_right α β]⟩

/-- Characterization of lattice disjointness by $\varepsilon$-separation: for nonnegative
`μ, ν`, `μ ⊓ ν = 0` iff for every `ε > 0` there is a measurable `E` with `μ E < ε` and
`ν Eᶜ < ε`. -/
theorem inf_eq_zero_iff_epsilon_separated_of_nonneg {μ ν : BoundedAddContent X}
    (hμ : 0 ≤ μ) (hν : 0 ≤ ν) :
    μ ⊓ ν = 0 ↔ ∀ ε : ℝ, 0 < ε → ∃ E : Set X, MeasurableSet E ∧ μ E < ε ∧ ν Eᶜ < ε := by
  constructor
  · intro hdisj ε hε
    obtain ⟨E, hE, h1, h2⟩ :=
      exists_measurableSet_le_of_inf_eq_zero hμ hν hdisj (half_pos hε) (half_pos hε)
    exact ⟨E, hE, h1.trans_lt (half_lt_self hε), h2.trans_lt (half_lt_self hε)⟩
  · intro hsep
    rw [inf_eq_zero_iff_of_nonneg hμ hν]
    refine le_antisymm ?_ (le_inf hμ hν Set.univ MeasurableSet.univ)
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    obtain ⟨E, hE, h1, h2⟩ := hsep (ε / 2) (half_pos hε)
    linarith [inf_univ_le_add_compl hμ hν hE]

/-- If `lam` is nonnegative countably additive and `pi` is nonnegative purely finitely additive,
then for every `ε > 0` there is a measurable `E` with `lam Eᶜ < ε` and `pi E = 0`. -/
theorem exists_measurableSet_compl_lt_and_eq_zero_of_ca_of_pfa {lam pi : BoundedAddContent X}
    (hlam0 : 0 ≤ lam) (hlam : lam.IsCountablyAdditive)
    (hpi0 : 0 ≤ pi) (hpi : pi.IsPurelyFinitelyAdditive) {ε : ℝ} (hε : 0 < ε) :
    ∃ E : Set X, MeasurableSet E ∧ lam Eᶜ < ε ∧ pi E = 0 := by
  have hdisj : lam ⊓ pi = 0 := inf_eq_zero_of_ca_of_pfa hlam0 hlam hpi0 hpi
  have hC (k : ℕ) : ∃ C : Set X, MeasurableSet C ∧
      lam Cᶜ ≤ ε * (1 / 2 : ℝ) ^ (k + 2) ∧ pi C ≤ ε * (1 / 2 : ℝ) ^ (k + 2) := by
    have hδ : 0 < ε * (1 / 2 : ℝ) ^ (k + 2) := by positivity
    obtain ⟨A, hA, hA_pi, hA_lam⟩ :=
      exists_measurableSet_le_of_inf_eq_zero hpi0 hlam0 (inf_comm lam pi ▸ hdisj) hδ hδ
    exact ⟨A, hA, hA_lam, hA_pi⟩
  let C : ℕ → Set X := fun k ↦ (hC k).choose
  have hC_meas (k : ℕ) : MeasurableSet (C k) := (hC k).choose_spec.1
  have hC_lam (k : ℕ) : lam (C k)ᶜ ≤ ε * (1 / 2 : ℝ) ^ (k + 2) := (hC k).choose_spec.2.1
  have hC_pi (k : ℕ) : pi (C k) ≤ ε * (1 / 2 : ℝ) ^ (k + 2) := (hC k).choose_spec.2.2
  have hfactor : (fun k : ℕ ↦ ε * (1 / 2 : ℝ) ^ (k + 2)) =
      fun k : ℕ ↦ (ε * (1 / 4 : ℝ)) * (1 / 2 : ℝ) ^ k := by ext k; ring
  have hgeo_summ : Summable fun k : ℕ ↦ ε * (1 / 2 : ℝ) ^ (k + 2) := by
    rw [hfactor]; exact summable_geometric_two.mul_left _
  refine ⟨⋂ k : ℕ, C k, MeasurableSet.iInter hC_meas, ?_, ?_⟩
  · rw [compl_iInter]
    have hsumm : Summable fun k : ℕ ↦ lam (C k)ᶜ :=
      Summable.of_nonneg_of_le (fun k ↦ hlam0 (C k)ᶜ (hC_meas k).compl) hC_lam hgeo_summ
    have hsub := apply_iUnion_le_tsum_of_ca hlam0 hlam (fun k ↦ (hC_meas k).compl) hsumm
    have hsum_le := hsumm.tsum_le_tsum hC_lam hgeo_summ
    have hgeo : (∑' k : ℕ, ε * (1 / 2 : ℝ) ^ (k + 2)) = ε / 2 := by
      rw [hfactor, tsum_mul_left, tsum_geometric_two]; ring
    linarith
  · refine le_antisymm ?_ (hpi0 _ (MeasurableSet.iInter hC_meas))
    have hlim : Tendsto (fun k : ℕ ↦ (ε * (1 / 4 : ℝ)) * (1 / 2 : ℝ) ^ k) atTop (𝓝 0) := by
      simpa only [mul_zero] using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num)
        (by norm_num : (1 / 2 : ℝ) < 1)).const_mul (ε * (1 / 4 : ℝ))
    refine le_of_tendsto_of_tendsto' tendsto_const_nhds hlim fun k ↦ ?_
    calc pi (⋂ j : ℕ, C j)
      _ ≤ pi (C k) :=
          mono_of_nonneg hpi0 (MeasurableSet.iInter hC_meas) (hC_meas k) (iInter_subset _ k)
      _ ≤ ε * (1 / 2 : ℝ) ^ (k + 2) := hC_pi k
      _ = (ε * (1 / 4 : ℝ)) * (1 / 2 : ℝ) ^ k := by ring

private lemma borel_cantelli_tail_eq_univ {ρ : BoundedAddContent X} (hρ : 0 ≤ ρ)
    (hρ_ca : ρ.IsCountablyAdditive) {A : ℕ → Set X} (hA_meas : ∀ n, MeasurableSet (A n))
    (hA_le : ∀ n, ρ (A n) ≤ (1 / 2 : ℝ) ^ (n + 1)) :
    ρ (⋃ N : ℕ, ⋂ n ≥ N, (A n)ᶜ) = ρ Set.univ := by
  let D : Set X := ⋃ N : ℕ, ⋂ n ≥ N, (A n)ᶜ
  have hD_meas : MeasurableSet D := MeasurableSet.iUnion fun N ↦
    MeasurableSet.iInter fun n ↦ MeasurableSet.iInter fun _ ↦ (hA_meas n).compl
  have hDc_le (N : ℕ) : ρ Dᶜ ≤ (1 / 2 : ℝ) ^ N := by
    have hsub : Dᶜ ⊆ ⋃ k : ℕ, A (k + N) := by
      intro x hx
      have hx' : ∀ M : ℕ, ∃ n ≥ M, x ∈ A n := by
        simpa [D, mem_compl_iff, mem_iUnion, mem_iInter] using hx
      obtain ⟨n, hn, hxn⟩ := hx' N
      rw [mem_iUnion]; exact ⟨n - N, by simpa [Nat.sub_add_cancel hn] using hxn⟩
    have hfactor : (fun k : ℕ ↦ (1 / 2 : ℝ) ^ (k + N + 1)) =
        fun k : ℕ ↦ (1 / 2 : ℝ) ^ (N + 1) * (1 / 2 : ℝ) ^ k := by ext k; ring
    have hgeo_summ : Summable fun k : ℕ ↦ (1 / 2 : ℝ) ^ (k + N + 1) := by
      rw [hfactor]; exact summable_geometric_two.mul_left _
    have hsumm : Summable fun k : ℕ ↦ ρ (A (k + N)) :=
      Summable.of_nonneg_of_le (fun k ↦ hρ _ (hA_meas (k + N))) (fun k ↦ hA_le (k + N)) hgeo_summ
    have h1 := mono_of_nonneg hρ hD_meas.compl (MeasurableSet.iUnion fun k ↦ hA_meas (k + N)) hsub
    have h2 := apply_iUnion_le_tsum_of_ca hρ hρ_ca (fun k ↦ hA_meas (k + N)) hsumm
    have h3 := hsumm.tsum_le_tsum (fun k ↦ hA_le (k + N)) hgeo_summ
    have h4 : (∑' k : ℕ, (1 / 2 : ℝ) ^ (k + N + 1)) = (1 / 2 : ℝ) ^ N := by
      rw [hfactor, tsum_mul_left, tsum_geometric_two]; ring
    linarith
  have hDc0 : ρ Dᶜ = 0 := le_antisymm (le_of_tendsto_of_tendsto' tendsto_const_nhds
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num : (1 / 2 : ℝ) < 1)) hDc_le)
    (hρ Dᶜ hD_meas.compl)
  have hc := ρ.apply_compl hD_meas; rw [hDc0] at hc; linarith

/-- For nonnegative countably additive measures `μ, ν`, lattice disjointness `μ ⊓ ν = 0` is
equivalent to mutual singularity `IsMutuallySingular μ ν`. -/
theorem inf_eq_zero_iff_isMutuallySingular_of_ca {μ ν : BoundedAddContent X}
    (hμ : 0 ≤ μ) (hν : 0 ≤ ν)
    (hμ_ca : μ.IsCountablyAdditive) (hν_ca : ν.IsCountablyAdditive) :
    μ ⊓ ν = 0 ↔ IsMutuallySingular μ ν := by
  refine ⟨fun hdisj ↦ ?_, inf_eq_zero_of_isMutuallySingular hμ hν⟩
  have hex (n : ℕ) : ∃ E : Set X, MeasurableSet E ∧
      μ E ≤ (1 / 2 : ℝ) ^ (n + 1) ∧ ν Eᶜ ≤ (1 / 2 : ℝ) ^ (n + 1) :=
    exists_measurableSet_le_of_inf_eq_zero hμ hν hdisj (by positivity) (by positivity)
  let E : ℕ → Set X := fun n ↦ (hex n).choose
  have hE_meas (n : ℕ) : MeasurableSet (E n) := (hex n).choose_spec.1
  let D₁ : Set X := ⋃ N : ℕ, ⋂ n ≥ N, (E n)ᶜ
  let D₂ : Set X := ⋃ N : ℕ, ⋂ n ≥ N, E n
  have hD₁ : MeasurableSet D₁ := MeasurableSet.iUnion fun N ↦
    MeasurableSet.iInter fun n ↦ MeasurableSet.iInter fun _ ↦ (hE_meas n).compl
  have hD₂ : MeasurableSet D₂ := MeasurableSet.iUnion fun N ↦
    MeasurableSet.iInter fun n ↦ MeasurableSet.iInter fun _ ↦ hE_meas n
  have hD_disj : Disjoint D₁ D₂ := by
    rw [Set.disjoint_left]
    intro x hx1 hx2
    rw [mem_iUnion] at hx1 hx2
    obtain ⟨N₁, hN₁⟩ := hx1
    obtain ⟨N₂, hN₂⟩ := hx2
    exact (mem_iInter.mp ((mem_iInter.mp hN₁) (max N₁ N₂))) (le_max_left N₁ N₂)
      ((mem_iInter.mp ((mem_iInter.mp hN₂) (max N₁ N₂))) (le_max_right N₁ N₂))
  have hμD₁ : μ D₁ = μ Set.univ :=
    borel_cantelli_tail_eq_univ hμ hμ_ca hE_meas (fun n ↦ (hex n).choose_spec.2.1)
  have hνD₂ : ν D₂ = ν Set.univ := by
    have hD₂_eq : D₂ = ⋃ N : ℕ, ⋂ n ≥ N, ((E n)ᶜ)ᶜ := by simp [D₂]
    rw [hD₂_eq]
    exact borel_cantelli_tail_eq_univ hν hν_ca (fun n ↦ (hE_meas n).compl)
      (fun n ↦ (hex n).choose_spec.2.2)
  exact ⟨D₁, D₂, hD₁, hD₂, hD_disj, hμD₁, hνD₂⟩

end Singularity

section Counterexample

private def dyadicMeasure : Measure ℕ :=
  Measure.sum fun n : ℕ ↦ (2⁻¹ : ℝ≥0∞) ^ (n + 1) • Measure.dirac n

private instance instIsProbabilityMeasureDyadicMeasure : IsProbabilityMeasure dyadicMeasure := by
  refine ⟨?_⟩
  rw [dyadicMeasure, Measure.sum_apply _ MeasurableSet.univ]
  simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
    Measure.dirac_apply_of_mem (Set.mem_univ _), mul_one]
  rw [ENNReal.tsum_geometric_add_one, ENNReal.one_sub_inv_two, inv_inv]
  exact ENNReal.inv_mul_cancel (by norm_num) (by simp)

/-- On `ℕ`, there exist a countably additive probability measure `μ₁` and a purely finitely
additive probability measure `μ₂` that are lattice-disjoint (`μ₁ ⊓ μ₂ = 0`) yet not mutually
singular. -/
theorem exists_inf_eq_zero_not_isMutuallySingular_nat :
    ∃ μ₁ μ₂ : BoundedAddContent ℕ,
      μ₁ ∈ caProbSimplex ℕ ∧ μ₂ ∈ pfaProbSimplex ℕ ∧
      μ₁ ⊓ μ₂ = 0 ∧ ¬ IsMutuallySingular μ₁ μ₂ := by
  let μ₁ : BoundedAddContent ℕ := ofMeasure dyadicMeasure
  let μ₂ : BoundedAddContent ℕ := ultrafilterCharge (Filter.hyperfilter ℕ)
  have hμ₁_nonneg : 0 ≤ μ₁ := ofMeasure_nonneg dyadicMeasure
  have hμ₁_univ : μ₁ Set.univ = 1 := by
    rw [ofMeasure_apply dyadicMeasure MeasurableSet.univ, measureReal_def, measure_univ,
      ENNReal.toReal_one]
  have hμ₁_ca : μ₁.IsCountablyAdditive := isCountablyAdditive_ofMeasure dyadicMeasure
  have hμ₁ : μ₁ ∈ caProbSimplex ℕ :=
    mem_caProbSimplex_iff.mpr ⟨hμ₁_nonneg, hμ₁_univ, hμ₁_ca⟩
  have hμ₂ : μ₂ ∈ pfaProbSimplex ℕ := ultrafilterCharge_hyperfilter_mem_pfaProbSimplex
  have hμ₂' := mem_pfaProbSimplex_iff.mp hμ₂
  refine ⟨μ₁, μ₂, hμ₁, hμ₂, inf_eq_zero_of_ca_of_pfa hμ₁_nonneg hμ₁_ca hμ₂'.1 hμ₂'.2.2,
    fun hsing ↦ ?_⟩
  obtain ⟨D₁, D₂, hD₁, _, hD_disj, h1, h2⟩ := hsing
  have hDc : μ₁ D₁ᶜ = 0 := by rw [μ₁.apply_compl hD₁, h1, sub_self]
  have hD₁_univ : D₁ = Set.univ := by
    rw [Set.eq_univ_iff_forall]
    intro n
    by_contra hn
    have hsing_le : μ₁ {n} ≤ μ₁ D₁ᶜ :=
      mono_of_nonneg hμ₁_nonneg (measurableSet_singleton n) hD₁.compl
        (Set.singleton_subset_iff.mpr hn)
    have hsing_zero : μ₁ {n} = 0 :=
      le_antisymm (hsing_le.trans_eq hDc) (hμ₁_nonneg _ (measurableSet_singleton n))
    have hle_meas : (2⁻¹ : ℝ≥0∞) ^ (n + 1) ≤ dyadicMeasure {n} := by
      have hterm := Measure.le_iff.mp (Measure.le_sum
        (fun k : ℕ ↦ (2⁻¹ : ℝ≥0∞) ^ (k + 1) • Measure.dirac k) n) {n} (measurableSet_singleton n)
      rwa [_root_.smul_apply, smul_eq_mul, Measure.dirac_apply_of_mem (Set.mem_singleton n),
        mul_one] at hterm
    have hreal_le : ((2⁻¹ : ℝ≥0∞) ^ (n + 1)).toReal ≤ μ₁ {n} := by
      rw [ofMeasure_apply dyadicMeasure (measurableSet_singleton n), measureReal_def]
      exact ENNReal.toReal_mono (measure_ne_top dyadicMeasure {n}) hle_meas
    rw [hsing_zero, ENNReal.toReal_pow, ENNReal.toReal_inv, ENNReal.toReal_ofNat] at hreal_le
    linarith [show (0 : ℝ) < (2⁻¹ : ℝ) ^ (n + 1) by positivity]
  have hD₂_empty : D₂ = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun n hn ↦
    Set.disjoint_left.mp hD_disj (hD₁_univ ▸ Set.mem_univ n) hn
  have h2_zero : μ₂ D₂ = 0 := by rw [hD₂_empty, μ₂.empty]
  rw [h2, hμ₂'.2.1] at h2_zero
  norm_num at h2_zero

end Counterexample

end BoundedAddContent

end PaperLib.MeasureTheory
