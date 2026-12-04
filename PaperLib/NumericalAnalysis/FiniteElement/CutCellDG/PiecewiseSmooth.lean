module

public import PaperLib.NumericalAnalysis.FiniteElement.CutCellDG.PiecewiseSobolev
public import Mathlib.Analysis.Calculus.ContDiff.Defs

import PaperLib.NumericalAnalysis.FiniteElement.PolynomialInverse
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Normed.Lp.PiLp
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Sobolev.Wkp.Classical
import TauCeti.Analysis.Sobolev.Wkp.LineDeriv
import TauCeti.MeasureTheory.Function.LocallyIntegrable

/-!
# Piecewise-Smooth Functions and First-Order Sobolev Sufficiency

Defines the piecewise-smoothness predicate `IsPiecewiseSmooth` on cut-cell meshes
`(G : CartesianGrid d, Ω)` and proves the sufficiency direction of Braess's Sobolev regularity
criterion: for every `k ≥ 1`, a piecewise-smooth function on `(G, Ω)` that agrees almost everywhere
on `Ω` with a function of class `C^{k-1}(Ω)` represents an element of `W^{k,2}(Ω)`.

## Main definitions

* `PaperLib.NumericalAnalysis.CutCellDG.IsPiecewiseSmooth`: piecewise-smoothness predicate on
  active cut cells of `(G, Ω)`.

## Main results

* `PaperLib.NumericalAnalysis.CutCellDG.isPiecewiseSmooth_def`,
  `PaperLib.NumericalAnalysis.CutCellDG.isPiecewiseSmooth_iff`,
  `PaperLib.NumericalAnalysis.CutCellDG.IsPiecewiseSmooth.congr_ae`,
  `PaperLib.NumericalAnalysis.CutCellDG.isPiecewiseSmooth_of_mem_dgSubmodule`.
* `PaperLib.NumericalAnalysis.CutCellDG.exists_wkp_of_isPiecewiseSmooth_of_contDiffOn`: sufficiency
  (`C^{k-1}(Ω)` and piecewise smooth implies `W^{k,2}(Ω)`).

## References

* S. C. Brenner and L. R. Scott, *The Mathematical Theory of Finite Element Methods*,
  Springer, 2002. DOI: `10.1007/978-1-4757-3658-8`.
* V. Maz'ya, *Sobolev Spaces*, Springer, 2011. DOI: `10.1007/978-3-642-15564-2`.
-/

public section

noncomputable section

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal ContDiff Distributions Gradient InnerProductSpace Interval Topology

namespace PaperLib.NumericalAnalysis.CutCellDG

section Braess

variable {d : ℕ}

/-- A function `f : EuclideanSpace ℝ (Fin d) → ℝ` is piecewise smooth on `(G, Ω)` if on each
active cut cell `G.cutCell Ω idx`, it agrees almost everywhere with a smooth (`C^∞`) function on an
open neighborhood of `closure (G.cutCell Ω idx)`. -/
@[expose]
def IsPiecewiseSmooth (G : CartesianGrid d) (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (f : EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  ∀ idx ∈ G.activeCells Ω, ∃ U : Set (EuclideanSpace ℝ (Fin d)), IsOpen U ∧
    closure (G.cutCell Ω idx : Set (EuclideanSpace ℝ (Fin d))) ⊆ U ∧
    ∃ g : EuclideanSpace ℝ (Fin d) → ℝ, ContDiffOn ℝ ∞ g U ∧
      f =ᵐ[volume.restrict (G.cutCell Ω idx : Set (EuclideanSpace ℝ (Fin d)))] g

/-- Definitional unfolding of `IsPiecewiseSmooth`. -/
theorem isPiecewiseSmooth_def (G : CartesianGrid d) (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (f : EuclideanSpace ℝ (Fin d) → ℝ) :
    IsPiecewiseSmooth G Ω f ↔
      ∀ idx ∈ G.activeCells Ω, ∃ U : Set (EuclideanSpace ℝ (Fin d)), IsOpen U ∧
        closure (G.cutCell Ω idx : Set (EuclideanSpace ℝ (Fin d))) ⊆ U ∧
        ∃ g : EuclideanSpace ℝ (Fin d) → ℝ, ContDiffOn ℝ ∞ g U ∧
          f =ᵐ[volume.restrict (G.cutCell Ω idx : Set (EuclideanSpace ℝ (Fin d)))] g :=
  Iff.rfl

/-- Characterization of `IsPiecewiseSmooth` in terms of local smooth cell extensions. -/
@[grind =]
theorem isPiecewiseSmooth_iff {G : CartesianGrid d} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} :
    IsPiecewiseSmooth G Ω f ↔
      ∀ idx ∈ G.activeCells Ω, ∃ U : Set (EuclideanSpace ℝ (Fin d)), IsOpen U ∧
        closure (G.cutCell Ω idx : Set (EuclideanSpace ℝ (Fin d))) ⊆ U ∧
        ∃ g : EuclideanSpace ℝ (Fin d) → ℝ, ContDiffOn ℝ ∞ g U ∧
          f =ᵐ[volume.restrict (G.cutCell Ω idx : Set (EuclideanSpace ℝ (Fin d)))] g :=
  Iff.rfl

/-- Almost-everywhere equality on `Ω` preserves `IsPiecewiseSmooth`. -/
theorem IsPiecewiseSmooth.congr_ae {G : CartesianGrid d} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    {f₁ f₂ : EuclideanSpace ℝ (Fin d) → ℝ} (hf₁ : IsPiecewiseSmooth G Ω f₁)
    (hae : f₁ =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))] f₂) :
    IsPiecewiseSmooth G Ω f₂ := by
  intro idx hidx
  obtain ⟨U, hU, hcl, g, hg, hfae⟩ := hf₁ idx hidx
  refine ⟨U, hU, hcl, g, hg, ?_⟩
  have hres := ae_restrict_of_ae_restrict_of_subset
    (SetLike.coe_subset_coe.mpr (G.cutCell_le_domain Ω idx)) hae
  filter_upwards [hres, hfae] with x hx1 hx2
  exact hx1.symm.trans hx2

/-- Every function in the DG polynomial space `dgSubmodule G Ω r` is piecewise smooth on
`(G, Ω)`. -/
theorem isPiecewiseSmooth_of_mem_dgSubmodule {G : CartesianGrid d}
    {Ω : Opens (EuclideanSpace ℝ (Fin d))} {r : ℕ}
    (u : dgSubmodule G Ω r) :
    IsPiecewiseSmooth G Ω (u.1 : EuclideanSpace ℝ (Fin d) → ℝ) := by
  intro idx hidx
  let p := cellPoly G Ω r idx hidx u
  have hcd : ContDiff ℝ ⊤ p.1 :=
    (FiniteElement.analyticOnNhd_of_mem_polyFunSubmodule p.2).contDiff
  exact ⟨Set.univ, isOpen_univ, subset_univ _, p.1, (hcd.of_le le_top).contDiffOn,
    cellPoly_ae_eq G Ω r idx hidx u⟩

private lemma eqOn_of_ae_eq_cutCell {G : CartesianGrid d} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    {g g_idx : EuclideanSpace ℝ (Fin d) → ℝ} {idx : G.Index}
    (hg : ContinuousOn g (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {U : Set (EuclideanSpace ℝ (Fin d))}
    (hcl : closure (G.cutCell Ω idx : Set (EuclideanSpace ℝ (Fin d))) ⊆ U)
    (hg_idx : ContDiffOn ℝ ∞ g_idx U)
    (hae : g =ᵐ[volume.restrict (G.cutCell Ω idx : Set (EuclideanSpace ℝ (Fin d)))] g_idx) :
    Set.EqOn g g_idx (G.cutCell Ω idx : Set (EuclideanSpace ℝ (Fin d))) := by
  have hsub : (G.cutCell Ω idx : Set (EuclideanSpace ℝ (Fin d))) ⊆ U :=
    subset_closure.trans hcl
  exact Measure.eqOn_open_of_ae_eq hae (G.cutCell Ω idx).isOpen
    (hg.mono (SetLike.coe_subset_coe.mpr (G.cutCell_le_domain Ω idx)))
    (hg_idx.continuousOn.mono hsub)

private lemma memLp_finset_sum_cutCell {E F ι : Type*} [NormedAddCommGroup F]
    [MeasurableSpace E] {μ : Measure E} {p : ℝ≥0∞} (s : Finset ι) (f : ι → E → F)
    (hf : ∀ i ∈ s, MemLp (f i) p μ) : MemLp (fun x ↦ ∑ i ∈ s, f i x) p μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hsum : (fun x ↦ ∑ i ∈ insert a s, f i x) = fun x ↦ f a x + ∑ i ∈ s, f i x := by
      ext x
      exact Finset.sum_insert ha
    rw [hsum]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma memLp_of_eqOn_activeCells {G : CartesianGrid d}
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩsub : (Ω : Set (EuclideanSpace ℝ (Fin d))) ⊆
      (G.domain : Set (EuclideanSpace ℝ (Fin d))))
    {h : EuclideanSpace ℝ (Fin d) → ℝ}
    (hpiece : ∀ idx ∈ G.activeCells Ω, ∃ g : EuclideanSpace ℝ (Fin d) → ℝ,
      ContinuousOn g (closure (G.cutCell Ω idx : Set (EuclideanSpace ℝ (Fin d)))) ∧
        h =ᵐ[volume.restrict (G.cutCell Ω idx : Set (EuclideanSpace ℝ (Fin d)))] g) :
    MemLp h 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) := by
  classical
  choose g hgcont hgae using hpiece
  let H : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦
    ∑ idx ∈ (G.activeCells Ω).attach,
      (G.cutCell Ω idx.1 : Set (EuclideanSpace ℝ (Fin d))).indicator (g idx.1 idx.2) x
  have hH_mem : MemLp H 2 volume := by
    refine memLp_finset_sum_cutCell _ _ fun idx _ ↦ ?_
    rw [memLp_indicator_iff_restrict
      (G.cutCell Ω idx.1).isOpen.measurableSet.nullMeasurableSet]
    exact (hgcont idx.1 idx.2).memLp_restrict_of_subset_isCompact
      (G.isBounded_cutCell Ω idx.1).isCompact_closure
      (G.cutCell Ω idx.1).isOpen.measurableSet subset_closure 2
  have hH_res : MemLp H 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
    hH_mem.mono_measure Measure.restrict_le_self
  have hdisj : ∀ idx₁ ∈ G.activeCells Ω, ∀ idx₂ ∈ G.activeCells Ω,
      idx₁ ≠ idx₂ → ∀ x ∈ (G.cutCell Ω idx₁ : Set (EuclideanSpace ℝ (Fin d))),
        x ∉ (G.cutCell Ω idx₂ : Set (EuclideanSpace ℝ (Fin d))) := by
    intro idx₁ _ idx₂ _ hne x hx₁ hx₂
    exact (Set.disjoint_left.mp (G.pairwise_disjoint_cutCell Ω hne)) hx₁ hx₂
  have hae_H : H =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))] h := by
    have hae_union :
        ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))),
          x ∈ ⋃ idx ∈ G.activeCells Ω, (G.cutCell Ω idx : Set (EuclideanSpace ℝ (Fin d))) := by
      have hnull := G.volume_diff_biUnion_cutCell_eq_zero Ω hΩsub
      have hnull' : volume {x : EuclideanSpace ℝ (Fin d) |
          ¬ (x ∈ (Ω : Set (EuclideanSpace ℝ (Fin d))) →
            x ∈ ⋃ idx ∈ G.activeCells Ω, (G.cutCell Ω idx : Set (EuclideanSpace ℝ (Fin d))))} =
          0 := by
        convert hnull using 2
        ext x
        simp
      rw [ae_restrict_iff' Ω.isOpen.measurableSet]
      exact ae_iff.mpr hnull'
    have hae_cell : ∀ idx : {idx : G.Index // idx ∈ G.activeCells Ω},
        ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))),
          x ∈ (G.cutCell Ω idx.1 : Set (EuclideanSpace ℝ (Fin d))) →
            g idx.1 idx.2 x = h x := fun idx ↦ by
      rw [ae_restrict_iff' Ω.isOpen.measurableSet]
      have hres := (ae_restrict_iff' (G.cutCell Ω idx.1).isOpen.measurableSet).mp
        (hgae idx.1 idx.2).symm
      filter_upwards [hres] with x hx _ hxcell
      exact hx hxcell
    filter_upwards [hae_union, ae_all_iff.mpr hae_cell] with x hux hcells
    rw [mem_iUnion₂] at hux
    obtain ⟨idx, hidx, hxcell⟩ := hux
    have hsum : H x = g idx hidx x := by
      dsimp only [H]
      rw [Finset.sum_eq_single ⟨idx, hidx⟩]
      · exact Set.indicator_of_mem hxcell _
      · intro idx' _ hne'
        have hne : idx ≠ idx'.1 := fun heq ↦ hne' (Subtype.ext heq.symm)
        exact Set.indicator_of_notMem (hdisj idx hidx idx'.1 idx'.2 hne x hxcell) _
      · intro habs
        exact absurd (Finset.mem_attach _ ⟨idx, hidx⟩) habs
    rw [hsum]
    exact hcells ⟨idx, hidx⟩ hxcell
  exact hH_res.ae_eq hae_H

private lemma zero_outside_domain_of_tsupport_subset {G : CartesianGrid d}
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩsub : (Ω : Set (EuclideanSpace ℝ (Fin d))) ⊆
      (G.domain : Set (EuclideanSpace ℝ (Fin d))))
    (φ : 𝓓(Ω, ℝ)) {x : EuclideanSpace ℝ (Fin d)} (hx : x ∉ G.domain) :
    (φ : EuclideanSpace ℝ (Fin d) → ℝ) x = 0 :=
  image_eq_zero_of_notMem_tsupport fun hmem ↦ hx (hΩsub (φ.tsupport_subset hmem))

private lemma lineDeriv_zero_outside_domain_of_tsupport_subset {G : CartesianGrid d}
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩsub : (Ω : Set (EuclideanSpace ℝ (Fin d))) ⊆
      (G.domain : Set (EuclideanSpace ℝ (Fin d))))
    (φ : 𝓓(Ω, ℝ)) (v x : EuclideanSpace ℝ (Fin d)) (hx : x ∉ G.domain) :
    lineDeriv ℝ (φ : EuclideanSpace ℝ (Fin d) → ℝ) x v = 0 := by
  have hnot : x ∉ tsupport (φ : EuclideanSpace ℝ (Fin d) → ℝ) :=
    fun hmem ↦ hx (hΩsub (φ.tsupport_subset hmem))
  have hzero : (φ : EuclideanSpace ℝ (Fin d) → ℝ) =ᶠ[𝓝 x] 0 :=
    notMem_tsupport_iff_eventuallyEq.mp hnot
  have hf0 : fderiv ℝ (φ : EuclideanSpace ℝ (Fin d) → ℝ) x = 0 := by
    rw [hzero.fderiv_eq, fderiv_zero]
    rfl
  rw [((φ.contDiff.differentiable (by simp)) x).lineDeriv_eq_fderiv, hf0, zero_apply]

private lemma fin_coords_telescoping_sum (N : ℕ) (c : Fin (N + 1) → ℝ)
    (F : ℝ → ℝ) (I : Fin N → ℝ)
    (hI : ∀ m : Fin N, I m = F (c m.succ) - F (c m.castSucc)) :
    ∑ m : Fin N, I m = F (c (Fin.last N)) - F (c 0) := by
  have heq : ∀ m : ℕ, (hm : m ≤ N) →
      ∑ k ∈ Finset.range m,
        (if hk : k < N then F (c ⟨k + 1, Nat.succ_lt_succ hk⟩) - F (c ⟨k, Nat.lt_succ_of_lt hk⟩)
          else 0) =
      F (c ⟨m, Nat.lt_succ_of_le hm⟩) - F (c 0) := by
    intro m
    induction m with
    | zero =>
      intro _
      simp
    | succ m ih =>
      intro hm
      rw [Finset.sum_range_succ, ih (Nat.le_of_succ_le hm)]
      have hm_lt : m < N := hm
      rw [dite_eq_left_of_eq_true (eq_true hm_lt)]
      have hsucc : (⟨m + 1, Nat.succ_lt_succ hm⟩ : Fin (N + 1)) =
          ⟨m + 1, Nat.lt_succ_of_le hm⟩ := rfl
      have hcast : (⟨m, Nat.lt_succ_of_lt hm_lt⟩ : Fin (N + 1)) =
          ⟨m, Nat.lt_succ_of_le (Nat.le_of_succ_le hm)⟩ := rfl
      rw [hsucc, hcast]
      ring
  have hsum : ∑ m : Fin N, I m =
      ∑ k ∈ Finset.range N,
        (if hk : k < N then F (c ⟨k + 1, Nat.succ_lt_succ hk⟩) - F (c ⟨k, Nat.lt_succ_of_lt hk⟩)
          else 0) := by
    rw [← Fin.sum_univ_eq_sum_range (fun k ↦
      if hk : k < N then F (c ⟨k + 1, Nat.succ_lt_succ hk⟩) - F (c ⟨k, Nat.lt_succ_of_lt hk⟩)
        else 0)]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [dite_eq_left_of_eq_true (eq_true m.isLt), hI m]
    rfl
  rw [hsum, heq N le_rfl]
  rfl

private lemma integral_split_eq_sum_cellIntervals {N : ℕ}
    {c : Fin (N + 1) → ℝ} (hc : StrictMono c) {f : ℝ → ℝ}
    (hf_supp : ∀ t : ℝ, t ∉ Ioo (c 0) (c (Fin.last N)) → f t = 0)
    (hf_int : Integrable f) :
    ∫ t : ℝ, f t = ∑ m : Fin N, ∫ t in (c m.castSucc)..(c m.succ), f t := by
  have hsum : ∑ m : Fin N, ∫ t in (c m.castSucc)..(c m.succ), f t =
      ∫ t in (c 0)..(c (Fin.last N)), f t := by
    have hstep : ∀ k : ℕ, (hk : k ≤ N) →
        ∑ j ∈ Finset.range k,
          (if hj : j < N then ∫ t in (c ⟨j, Nat.lt_succ_of_lt hj⟩)..
            (c ⟨j + 1, Nat.succ_lt_succ hj⟩), f t else 0) =
        ∫ t in (c 0)..(c ⟨k, Nat.lt_succ_of_le hk⟩), f t := by
      intro k
      induction k with
      | zero =>
        intro _
        simp
      | succ k ih =>
        intro hk
        have hk_lt : k < N := hk
        rw [Finset.sum_range_succ, ih (Nat.le_of_succ_le hk),
          dite_eq_left_of_eq_true (eq_true hk_lt)]
        exact intervalIntegral.integral_add_adjacent_intervals
          hf_int.intervalIntegrable hf_int.intervalIntegrable
    have hleft : ∑ m : Fin N, ∫ t in (c m.castSucc)..(c m.succ), f t =
        ∑ j ∈ Finset.range N,
          (if hj : j < N then ∫ t in (c ⟨j, Nat.lt_succ_of_lt hj⟩)..
            (c ⟨j + 1, Nat.succ_lt_succ hj⟩), f t else 0) := by
      rw [← Fin.sum_univ_eq_sum_range]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [dite_eq_left_of_eq_true (eq_true m.isLt)]
      rfl
    rw [hleft, hstep N le_rfl]
    rfl
  rw [hsum, intervalIntegral.integral_of_le (hc.monotone (Fin.zero_le _))]
  refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun t ht ↦ hf_supp t fun ht' ↦ ?_).symm
  exact ht ⟨ht'.1, ht'.2.le⟩

private lemma memLp_piecewiseGrad {G : CartesianGrid d} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩsub : (Ω : Set (EuclideanSpace ℝ (Fin d))) ⊆
      (G.domain : Set (EuclideanSpace ℝ (Fin d))))
    (U_cell : (idx : G.Index) → idx ∈ G.activeCells Ω → Set (EuclideanSpace ℝ (Fin d)))
    (g_cell : (idx : G.Index) → idx ∈ G.activeCells Ω → EuclideanSpace ℝ (Fin d) → ℝ)
    (hU_open : ∀ idx hidx, IsOpen (U_cell idx hidx))
    (hcl_sub : ∀ idx hidx,
      closure (G.cutCell Ω idx : Set (EuclideanSpace ℝ (Fin d))) ⊆ U_cell idx hidx)
    (hg_cell_cd : ∀ idx hidx, ContDiffOn ℝ ∞ (g_cell idx hidx) (U_cell idx hidx))
    (Ggrad : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (hGgrad_eq : ∀ idx (hidx : idx ∈ G.activeCells Ω) {x : EuclideanSpace ℝ (Fin d)},
      x ∈ G.cutCell Ω idx → Ggrad x = ∇ (g_cell idx hidx) x) :
    MemLp Ggrad 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) := by
  let b := EuclideanSpace.basisFun (Fin d) ℝ
  have hcomp : ∀ k : Fin d,
      MemLp (fun x ↦ ⟪b k, Ggrad x⟫_ℝ) 2
        (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) := by
    intro k
    refine memLp_of_eqOn_activeCells hΩsub fun idx hidx ↦
      ⟨fun x ↦ ⟪b k, ∇ (g_cell idx hidx) x⟫_ℝ, ?_, ?_⟩
    · have hcd1 : ContDiffOn ℝ 1 (g_cell idx hidx) (U_cell idx hidx) :=
        (hg_cell_cd idx hidx).of_le (by simp)
      have hcont_fd : ContinuousOn (fderiv ℝ (g_cell idx hidx)) (U_cell idx hidx) :=
        hcd1.continuousOn_fderiv_of_isOpen (hU_open idx hidx) le_rfl
      have hcont_grad : ContinuousOn (∇ (g_cell idx hidx)) (U_cell idx hidx) := by
        have hcomp' : (∇ (g_cell idx hidx)) =
            (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm ∘
              fderiv ℝ (g_cell idx hidx) := rfl
        rw [hcomp']
        exact (InnerProductSpace.toDual ℝ _).symm.continuous.comp_continuousOn hcont_fd
      exact (continuousOn_const.inner hcont_grad).mono (hcl_sub idx hidx)
    · rw [EventuallyEq, ae_restrict_iff' (G.cutCell Ω idx).isOpen.measurableSet]
      exact Eventually.of_forall fun x hx ↦ by rw [hGgrad_eq idx hidx hx]
  have hG_sum : ∀ x : EuclideanSpace ℝ (Fin d),
      Ggrad x = ∑ k : Fin d, ⟪b k, Ggrad x⟫_ℝ • b k := fun x ↦ (b.sum_repr' (Ggrad x)).symm
  have hmem_k : ∀ k : Fin d,
      MemLp (fun x ↦ ⟪b k, Ggrad x⟫_ℝ • b k) 2
        (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) := fun k ↦
    (ContinuousLinearMap.toSpanSingleton ℝ (b k)).comp_memLp' (hcomp k)
  have hmem_sum :
      MemLp (fun x ↦ ∑ k : Fin d, ⟪b k, Ggrad x⟫_ℝ • b k) 2
        (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
    memLp_finset_sum_cutCell Finset.univ (fun k x ↦ ⟪b k, Ggrad x⟫_ℝ • b k) fun k _ ↦ hmem_k k
  exact hmem_sum.ae_eq (Eventually.of_forall fun x ↦ (hG_sum x).symm)

private lemma exists_wkp_one_of_isPiecewiseSmooth_of_continuousOn {G : CartesianGrid d}
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩsub : (Ω : Set (EuclideanSpace ℝ (Fin d))) ⊆
      (G.domain : Set (EuclideanSpace ℝ (Fin d))))
    {f g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : IsPiecewiseSmooth G Ω f) (hfg : f =ᵐ[volume.restrict (Ω : Set _)] g)
    (hg_cont : ContinuousOn g (Ω : Set (EuclideanSpace ℝ (Fin d)))) :
    ∃ w : TauCeti.Wkp volume Ω 2 1,
      (TauCeti.Wkp.value 1 w : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[volume.restrict (Ω : Set _)] f := by
  classical
  have hpiece_data : ∀ idx ∈ G.activeCells Ω,
      ∃ (U : Set (EuclideanSpace ℝ (Fin d))) (g_idx : EuclideanSpace ℝ (Fin d) → ℝ),
        IsOpen U ∧ closure (G.cutCell Ω idx : Set (EuclideanSpace ℝ (Fin d))) ⊆ U ∧
        ContDiffOn ℝ ∞ g_idx U ∧
        f =ᵐ[volume.restrict (G.cutCell Ω idx : Set (EuclideanSpace ℝ (Fin d)))] g_idx := by
    intro idx hidx
    obtain ⟨U, hU, hcl, g_idx, hg_idx, hae⟩ := hf idx hidx
    exact ⟨U, g_idx, hU, hcl, hg_idx, hae⟩
  choose U_cell g_cell hU_open hcl_sub hg_cell_cd hfae_cell using hpiece_data
  have hge_cell : ∀ idx (hidx : idx ∈ G.activeCells Ω),
      Set.EqOn g (g_cell idx hidx) (G.cutCell Ω idx : Set (EuclideanSpace ℝ (Fin d))) := by
    intro idx hidx
    have hae_g : g =ᵐ[volume.restrict (G.cutCell Ω idx : Set _)] g_cell idx hidx := by
      filter_upwards [ae_restrict_of_ae_restrict_of_subset
        (SetLike.coe_subset_coe.mpr (G.cutCell_le_domain Ω idx)) hfg,
        hfae_cell idx hidx] with x hx1 hx2
      exact hx1.symm.trans hx2
    exact eqOn_of_ae_eq_cutCell hg_cont (hcl_sub idx hidx) (hg_cell_cd idx hidx) hae_g
  have hGgrad_ex : ∃ Ggrad : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d),
      MemLp Ggrad 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) ∧
      ∀ idx (hidx : idx ∈ G.activeCells Ω) {x : EuclideanSpace ℝ (Fin d)},
        x ∈ G.cutCell Ω idx → Ggrad x = ∇ (g_cell idx hidx) x := by
    let Ggrad : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) := fun x ↦
      ∑ idx ∈ (G.activeCells Ω).attach,
        if x ∈ G.cutCell Ω idx.1 then ∇ (g_cell idx.1 idx.2) x else 0
    have hGgrad_eq : ∀ idx (hidx : idx ∈ G.activeCells Ω) {x : EuclideanSpace ℝ (Fin d)},
        x ∈ G.cutCell Ω idx → Ggrad x = ∇ (g_cell idx hidx) x := by
      intro idx hidx x hx
      dsimp only [Ggrad]
      rw [Finset.sum_eq_single ⟨idx, hidx⟩]
      · split_ifs with h
        · rfl
        · exact absurd hx h
      · intro idx' _ hne'
        have hne : idx ≠ idx'.1 := fun heq ↦ hne' (Subtype.ext heq.symm)
        split_ifs with h
        · exact absurd h (Set.disjoint_left.mp (G.pairwise_disjoint_cutCell Ω hne) hx)
        · rfl
      · intro habs
        exact absurd (Finset.mem_attach _ ⟨idx, hidx⟩) habs
    exact ⟨Ggrad, memLp_piecewiseGrad hΩsub U_cell g_cell hU_open hcl_sub hg_cell_cd Ggrad
      hGgrad_eq, hGgrad_eq⟩
  obtain ⟨Ggrad, hG_memLp, hGgrad_eq⟩ := hGgrad_ex
  have hg_memLp : MemLp g 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) := by
    refine memLp_of_eqOn_activeCells hΩsub fun idx hidx ↦ ⟨g_cell idx hidx, ?_, ?_⟩
    · exact (hg_cell_cd idx hidx).continuousOn.mono (hcl_sub idx hidx)
    · rw [EventuallyEq, ae_restrict_iff' (G.cutCell Ω idx).isOpen.measurableSet]
      exact Eventually.of_forall fun x hx ↦ hge_cell idx hidx hx
  have hg_loc : LocallyIntegrableOn g (Ω : Set (EuclideanSpace ℝ (Fin d))) volume :=
    hg_cont.locallyIntegrableOn Ω.isOpen.measurableSet
  have hweak : TauCeti.HasWeakFDerivOn volume Ω g (fun x ↦ innerSL ℝ (Ggrad x)) := by
    let b := EuclideanSpace.basisFun (Fin d) ℝ
    refine b.toBasis.hasWeakFDerivOn_of_forall hg_loc fun i ↦ ?_
    have hi_memLp : MemLp (fun x ↦ innerSL ℝ (Ggrad x) (b i)) 2
        (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) := by
      have hcomp : (fun x ↦ innerSL ℝ (Ggrad x) (b i)) =
          fun x ↦ (innerSL ℝ (b i)) (Ggrad x) := by
        ext x
        simp only [innerSL_apply_apply, real_inner_comm]
      rw [hcomp]
      exact (innerSL ℝ (b i)).comp_memLp' hG_memLp
    have hi_loc : LocallyIntegrableOn (fun x ↦ innerSL ℝ (Ggrad x) (b i))
        (Ω : Set (EuclideanSpace ℝ (Fin d))) volume :=
      (MeasureTheory.Lp.locallyIntegrableOn (hi_memLp.toLp _) (by norm_num)).congr
        hi_memLp.coeFn_toLp
    refine TauCeti.hasWeakLineDerivOn_iff_testFunction.mpr
      ⟨inferInstance, hg_loc, hi_loc, fun φ ↦ ?_⟩
    cases d with
    | zero => exact Fin.elim0 i
    | succ n =>
      let I_fn : EuclideanSpace ℝ (Fin (n + 1)) → ℝ := fun x ↦
        lineDeriv ℝ (φ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) x (b i) * g x +
          (φ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) x * innerSL ℝ (Ggrad x) (b i)
      have hInt1 : Integrable (fun x ↦
          lineDeriv ℝ (φ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) x (b i) * g x) := by
        simpa only [smul_eq_mul] using
          TauCeti.integrable_lineDeriv_smul_of_locallyIntegrableOn hg_loc φ (b i)
      have hInt2 : Integrable (fun x ↦
          (φ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) x * innerSL ℝ (Ggrad x) (b i)) := by
        simpa only [smul_eq_mul] using TestFunction.integrable_smul φ hi_loc
      have hInt : Integrable I_fn := hInt1.add hInt2
      have hzero : ∫ x, I_fn x = 0 := by
        let eSplit :=
          (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) i).symm
        let Ψ : ℝ → (Fin n → ℝ) → EuclideanSpace ℝ (Fin (n + 1)) := fun t y ↦
          WithLp.toLp 2 (Fin.insertNth i t y)
        have hΨ_eq : ∀ p : ℝ × (Fin n → ℝ),
            Ψ p.1 p.2 = MeasurableEquiv.toLp 2 (Fin (n + 1) → ℝ) (eSplit p) := fun _ ↦ rfl
        have hInt_p : Integrable (fun p : ℝ × (Fin n → ℝ) ↦ I_fn (Ψ p.1 p.2)) := by
          simp_rw [hΨ_eq]
          have h1 : Integrable (fun w : Fin (n + 1) → ℝ ↦
              I_fn (MeasurableEquiv.toLp 2 (Fin (n + 1) → ℝ) w)) :=
            ((PiLp.volume_preserving_toLp (Fin (n + 1))).integrable_comp_emb
              (MeasurableEquiv.toLp 2 (Fin (n + 1) → ℝ)).measurableEmbedding).mpr hInt
          exact ((volume_preserving_piFinSuccAbove
            (fun _ : Fin (n + 1) ↦ ℝ) i).symm.integrable_comp_emb
            eSplit.measurableEmbedding).mpr h1
        have hInt_p' : Integrable (fun p : ℝ × (Fin n → ℝ) ↦ I_fn (Ψ p.1 p.2))
            (volume.prod volume) := by
          rwa [← Measure.volume_eq_prod]
        have hInt_eq : ∫ x, I_fn x =
            ∫ y : Fin n → ℝ, ∫ t : ℝ, I_fn (Ψ t y) := by
          rw [← (PiLp.volume_preserving_toLp (Fin (n + 1))).integral_comp
            (MeasurableEquiv.toLp 2 (Fin (n + 1) → ℝ)).measurableEmbedding]
          have hcomp : ∫ w : Fin (n + 1) → ℝ, I_fn (WithLp.toLp 2 w) =
              ∫ p : ℝ × (Fin n → ℝ), I_fn (Ψ p.1 p.2) := by
            simp_rw [hΨ_eq]
            exact ((volume_preserving_piFinSuccAbove
              (fun _ : Fin (n + 1) ↦ ℝ) i).symm.integral_comp'
              (fun w ↦ I_fn (MeasurableEquiv.toLp 2 (Fin (n + 1) → ℝ) w))).symm
          change ∫ w : Fin (n + 1) → ℝ, I_fn (WithLp.toLp 2 w) = _
          rw [hcomp, Measure.volume_eq_prod]
          exact MeasureTheory.integral_prod_symm _ hInt_p'
        have hae_int : ∀ᵐ y : Fin n → ℝ ∂volume, Integrable (fun t : ℝ ↦ I_fn (Ψ t y)) :=
          MeasureTheory.Integrable.prod_left_ae hInt_p'
        have hnull_y : ∀ (k : Fin n) (j : Fin (G.sizes (i.succAbove k) + 1)),
            ∀ᵐ y : Fin n → ℝ ∂volume, y k ≠ G.coords (i.succAbove k) j := by
          intro k j
          have hmeas0 : (volume : Measure (Fin n → ℝ))
              {y | y k = G.coords (i.succAbove k) j} = 0 := by
            have hpre : {y : Fin n → ℝ | y k = G.coords (i.succAbove k) j} =
                Set.univ.pi fun m ↦ if m = k then {G.coords (i.succAbove k) j} else Set.univ := by
              ext y
              rw [Set.mem_ofPred_eq, Set.mem_pi]
              constructor
              · intro hy m _
                split_ifs with hmk
                · subst hmk; exact hy
                · exact Set.mem_univ _
              · intro hy
                have hk := hy k (Set.mem_univ k)
                simpa using hk
            rw [hpre]
            change (Measure.pi fun _ : Fin n ↦ (volume : Measure ℝ)) _ = 0
            rw [Measure.pi_pi]
            exact Finset.prod_eq_zero (Finset.mem_univ k) (by simp)
          exact ae_iff.mpr (by simpa using hmeas0)
        have hae_slice : ∀ᵐ y : Fin n → ℝ ∂volume, ∫ t : ℝ, I_fn (Ψ t y) = 0 := by
          filter_upwards [hae_int, ae_all_iff.mpr fun k ↦ ae_all_iff.mpr (hnull_y k)] with
            y hy_int hy_skel
          by_cases hy_dom : ∀ k : Fin n,
              G.coords (i.succAbove k) 0 < y k ∧
                y k < G.coords (i.succAbove k) (Fin.last (G.sizes (i.succAbove k)))
          · have hj_y : ∀ k : Fin n, ∃ j : Fin (G.sizes (i.succAbove k)),
                G.coords (i.succAbove k) j.castSucc < y k ∧
                  y k < G.coords (i.succAbove k) j.succ := by
              intro k
              have hmem_Icc : ∃ j : Fin (G.sizes (i.succAbove k)),
                  G.coords (i.succAbove k) j.castSucc ≤ y k ∧
                    y k ≤ G.coords (i.succAbove k) j.succ := by
                have hk_pos := G.sizes_pos (i.succAbove k)
                have hk_mono := G.coords_mono (i.succAbove k)
                have hzero_le := (hy_dom k).1.le
                have hle_last := (hy_dom k).2.le
                have hfin : ∀ m : ℕ, (hm : m ≤ G.sizes (i.succAbove k)) →
                    y k ≤ G.coords (i.succAbove k) ⟨m, Nat.lt_succ_of_le hm⟩ →
                    ∃ j : Fin (G.sizes (i.succAbove k)),
                      G.coords (i.succAbove k) j.castSucc ≤ y k ∧
                        y k ≤ G.coords (i.succAbove k) j.succ := by
                  intro m
                  induction m with
                  | zero =>
                    intro _ hm0
                    refine ⟨⟨0, hk_pos⟩, hzero_le, hm0.trans (hk_mono (Fin.zero_le _))⟩
                  | succ m ih =>
                    intro hm hmm
                    by_cases hle' : y k ≤
                        G.coords (i.succAbove k) ⟨m, Nat.lt_succ_of_le (Nat.le_of_succ_le hm)⟩
                    · exact ih (Nat.le_of_succ_le hm) hle'
                    · exact ⟨⟨m, hm⟩, le_of_not_ge hle', hmm⟩
                exact hfin (G.sizes (i.succAbove k)) le_rfl (by simpa [Fin.last] using hle_last)
              obtain ⟨j, hj1, hj2⟩ := hmem_Icc
              refine ⟨j, lt_of_le_of_ne hj1 (hy_skel k j.castSucc).symm,
                lt_of_le_of_ne hj2 (hy_skel k j.succ)⟩
            choose j_y hj_y_spec using hj_y
            let F : ℝ → ℝ := fun t ↦ (φ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) (Ψ t y) * g (Ψ t y)
            have hΨ_cont : Continuous (fun t ↦ Ψ t y) := by
              have hcomp_toLp : (fun t ↦ Ψ t y) =
                  (WithLp.linearEquiv 2 ℝ (Fin (n + 1) → ℝ)).symm ∘
                    (fun t ↦ Fin.insertNth i t y) := rfl
              rw [hcomp_toLp]
              refine (WithLp.linearEquiv 2 ℝ
                (Fin (n + 1) → ℝ)).symm.continuous_of_finiteDimensional.comp ?_
              rw [continuous_pi_iff]
              intro s
              by_cases hsi : s = i
              · subst hsi
                simp only [Fin.insertNth_apply_same]
                exact continuous_id
              · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hsi
                simpa only [Fin.insertNth_apply_succAbove] using continuous_const
            have hΨ_deriv : ∀ t : ℝ, HasDerivAt (fun s ↦ Ψ s y) (b i) t := by
              intro t
              let L : ℝ →L[ℝ] EuclideanSpace ℝ (Fin (n + 1)) :=
                ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ) (b i)
              have hadd : (fun s : ℝ ↦ Ψ s y) = fun s ↦ Ψ 0 y + L s := by
                ext s j
                by_cases hji : j = i
                · subst hji
                  simp [Ψ, L, b, EuclideanSpace.basisFun_apply]
                · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hji
                  have hne : i.succAbove k ≠ i := Fin.succAbove_ne i k
                  simp [Ψ, L, b, EuclideanSpace.basisFun_apply, hne]
              rw [hadd]
              have hd := (hasDerivAt_const t (Ψ 0 y)).add L.hasFDerivAt.hasDerivAt
              convert hd using 1
              simp [L]
            have hF_cont : Continuous F := by
              rw [continuous_iff_continuousAt]
              intro t
              by_cases hts : Ψ t y ∈ tsupport (φ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ)
              · have hmemΩ : (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))) ∈ 𝓝 (Ψ t y) :=
                  Ω.isOpen.mem_nhds (φ.tsupport_subset hts)
                have hcomp_g : ContinuousAt (fun s ↦ g (Ψ s y)) t :=
                  ContinuousAt.comp (g := g) (f := fun s ↦ Ψ s y)
                    (hg_cont.continuousAt hmemΩ) hΨ_cont.continuousAt
                exact (ContinuousAt.comp (g := (φ : _ → ℝ)) (f := fun s ↦ Ψ s y)
                  φ.continuous.continuousAt hΨ_cont.continuousAt).mul hcomp_g
              · have hev0 : F =ᶠ[𝓝 t] 0 := by
                  have hφ0 : (φ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) =ᶠ[𝓝 (Ψ t y)] 0 :=
                    notMem_tsupport_iff_eventuallyEq.mp hts
                  filter_upwards [hΨ_cont.continuousAt.preimage_mem_nhds hφ0] with s hs
                  have hs' : (φ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) (Ψ s y) = 0 := hs
                  simp [F, hs']
                exact continuousAt_const.congr_of_eventuallyEq hev0
            have hF_cell : ∀ (m : Fin (G.sizes i)) {t : ℝ},
                t ∈ Ioo (G.coords i m.castSucc) (G.coords i m.succ) →
                HasDerivAt F (I_fn (Ψ t y)) t := by
              intro m t ht
              by_cases hts : Ψ t y ∈ tsupport (φ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ)
              · have hmemΩ : Ψ t y ∈ Ω := φ.tsupport_subset hts
                let idx_m : G.Index := Fin.insertNth i m j_y
                have hmem_cell : Ψ t y ∈ G.cell idx_m := by
                  rw [CartesianGrid.mem_cell_iff]
                  intro s
                  by_cases hsi : s = i
                  · subst hsi
                    simpa [idx_m, Ψ] using ht
                  · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hsi
                    simpa [idx_m, Ψ] using hj_y_spec k
                have hmem_cut : Ψ t y ∈ G.cutCell Ω idx_m := ⟨hmem_cell, hmemΩ⟩
                have hidx_act : idx_m ∈ G.activeCells Ω :=
                  G.mem_activeCells_iff.mpr ⟨Ψ t y, hmem_cut⟩
                have hev_eq : F =ᶠ[𝓝 t]
                    fun s ↦ (φ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) (Ψ s y) *
                      g_cell idx_m hidx_act (Ψ s y) := by
                  have hnhds : (G.cutCell Ω idx_m : Set (EuclideanSpace ℝ (Fin (n + 1)))) ∈
                      𝓝 (Ψ t y) := (G.cutCell Ω idx_m).isOpen.mem_nhds hmem_cut
                  filter_upwards [hΨ_cont.continuousAt.preimage_mem_nhds hnhds] with s hs
                  simp only [F, hge_cell idx_m hidx_act hs]
                have hφ_deriv : HasDerivAt (fun s ↦ (φ : _ → ℝ) (Ψ s y))
                    (lineDeriv ℝ (φ : _ → ℝ) (Ψ t y) (b i)) t := by
                  have h1 := ((φ.contDiff.differentiable (by simp))
                    (Ψ t y)).hasFDerivAt.comp_hasDerivAt t (hΨ_deriv t)
                  rw [((φ.contDiff.differentiable (by simp)) (Ψ t y)).lineDeriv_eq_fderiv]
                  exact h1
                have hg_diff : DifferentiableAt ℝ (g_cell idx_m hidx_act) (Ψ t y) :=
                  ((hg_cell_cd idx_m hidx_act).differentiableOn (by simp)).differentiableAt
                    ((hU_open idx_m hidx_act).mem_nhds
                      (hcl_sub idx_m hidx_act (subset_closure hmem_cut)))
                have hg_deriv : HasDerivAt (fun s ↦ g_cell idx_m hidx_act (Ψ s y))
                    (innerSL ℝ (Ggrad (Ψ t y)) (b i)) t := by
                  have h1 := hg_diff.hasFDerivAt.comp_hasDerivAt t (hΨ_deriv t)
                  rw [hGgrad_eq idx_m hidx_act hmem_cut]
                  have hfd_eq : fderiv ℝ (g_cell idx_m hidx_act) (Ψ t y) (b i) =
                      innerSL ℝ (∇ (g_cell idx_m hidx_act) (Ψ t y)) (b i) := by
                    rw [hg_diff.hasGradientAt.hasFDerivAt.fderiv,
                      InnerProductSpace.toDual_apply_apply, innerSL_apply_apply, real_inner_comm]
                  rwa [hfd_eq] at h1
                have hmul := hφ_deriv.mul hg_deriv
                have hderiv_val : lineDeriv ℝ (φ : _ → ℝ) (Ψ t y) (b i) *
                      g_cell idx_m hidx_act (Ψ t y) +
                    (φ : _ → ℝ) (Ψ t y) * innerSL ℝ (Ggrad (Ψ t y)) (b i) = I_fn (Ψ t y) := by
                  dsimp only [I_fn]
                  rw [hge_cell idx_m hidx_act hmem_cut]
                rw [hderiv_val] at hmul
                exact hmul.congr_of_eventuallyEq hev_eq
              · have hev0 : F =ᶠ[𝓝 t] 0 := by
                  have hφ0 : (φ : _ → ℝ) =ᶠ[𝓝 (Ψ t y)] 0 :=
                    notMem_tsupport_iff_eventuallyEq.mp hts
                  filter_upwards [hΨ_cont.continuousAt.preimage_mem_nhds hφ0] with s hs
                  have hs' : (φ : _ → ℝ) (Ψ s y) = 0 := hs
                  simp [F, hs']
                have hI0 : I_fn (Ψ t y) = 0 := by
                  have hφ0 : (φ : _ → ℝ) (Ψ t y) = 0 := image_eq_zero_of_notMem_tsupport hts
                  have hφ'0 : lineDeriv ℝ (φ : _ → ℝ) (Ψ t y) (b i) = 0 := by
                    have hzero : (φ : _ → ℝ) =ᶠ[𝓝 (Ψ t y)] 0 :=
                      notMem_tsupport_iff_eventuallyEq.mp hts
                    have hf0 : fderiv ℝ (φ : _ → ℝ) (Ψ t y) = 0 := by
                      rw [hzero.fderiv_eq, fderiv_zero]; rfl
                    rw [((φ.contDiff.differentiable (by simp)) (Ψ t y)).lineDeriv_eq_fderiv, hf0,
                      zero_apply]
                  simp [I_fn, hφ0, hφ'0]
                rw [hI0]
                exact (hasDerivAt_const t 0).congr_of_eventuallyEq hev0
            have hcell_int : ∀ m : Fin (G.sizes i),
                ∫ t in (G.coords i m.castSucc)..(G.coords i m.succ), I_fn (Ψ t y) =
                  F (G.coords i m.succ) - F (G.coords i m.castSucc) := by
              intro m
              have hle : G.coords i m.castSucc ≤ G.coords i m.succ :=
                (G.coords_castSucc_lt_succ i m).le
              have hint_m : IntervalIntegrable (deriv F) volume
                  (G.coords i m.castSucc) (G.coords i m.succ) := by
                refine hy_int.intervalIntegrable.congr_ae ?_
                rw [EventuallyEq, ae_restrict_iff' (by simp [uIoc_of_le hle])]
                have hdiff_pt : ∀ᵐ t : ℝ, t ≠ G.coords i m.succ := by
                  rw [ae_iff]
                  simp
                filter_upwards [hdiff_pt] with t ht hmem
                rw [uIoc_of_le hle] at hmem
                exact (hF_cell m ⟨hmem.1, lt_of_le_of_ne hmem.2 ht⟩).deriv.symm
              have hftc := intervalIntegral.integral_deriv_eq_sub_uIoo
                hF_cont.continuousOn
                (fun t ht ↦ by
                  rw [uIoo_of_le hle] at ht
                  exact (hF_cell m ht).differentiableAt)
                hint_m
              have hcongr : ∫ t in (G.coords i m.castSucc)..(G.coords i m.succ), I_fn (Ψ t y) =
                  ∫ t in (G.coords i m.castSucc)..(G.coords i m.succ), deriv F t := by
                refine intervalIntegral.integral_congr_ae ?_
                have hdiff_pt : ∀ᵐ t : ℝ, t ≠ G.coords i m.succ := by
                  rw [ae_iff]
                  simp
                filter_upwards [hdiff_pt] with t ht hmem
                rw [uIoc_of_le hle] at hmem
                exact (hF_cell m ⟨hmem.1, lt_of_le_of_ne hmem.2 ht⟩).deriv.symm
              exact hcongr.trans hftc
            have hF_bdry : F (G.coords i (Fin.last (G.sizes i))) = 0 ∧ F (G.coords i 0) = 0 := by
              constructor
              · have hnot : Ψ (G.coords i (Fin.last (G.sizes i))) y ∉ G.domain := by
                  rw [CartesianGrid.mem_domain_iff]
                  intro hdom
                  have hlt : G.coords i (Fin.last (G.sizes i)) <
                      G.coords i (Fin.last (G.sizes i)) := by
                    simpa [Ψ] using (hdom i).2
                  exact hlt.false
                simp [F, zero_outside_domain_of_tsupport_subset hΩsub φ hnot]
              · have hnot : Ψ (G.coords i 0) y ∉ G.domain := by
                  rw [CartesianGrid.mem_domain_iff]
                  intro hdom
                  have hlt : G.coords i 0 < G.coords i 0 := by
                    simpa [Ψ] using (hdom i).1
                  exact hlt.false
                simp [F, zero_outside_domain_of_tsupport_subset hΩsub φ hnot]
            have hsupp : ∀ t : ℝ,
                t ∉ Ioo (G.coords i 0) (G.coords i (Fin.last (G.sizes i))) →
                  I_fn (Ψ t y) = 0 := by
              intro t ht
              have hnot : Ψ t y ∉ G.domain := by
                rw [CartesianGrid.mem_domain_iff]
                intro hdom
                exact ht (by simpa [Ψ] using hdom i)
              simp [I_fn, zero_outside_domain_of_tsupport_subset hΩsub φ hnot,
                lineDeriv_zero_outside_domain_of_tsupport_subset hΩsub φ (b i) (Ψ t y) hnot]
            rw [integral_split_eq_sum_cellIntervals (G.strictMono i) hsupp hy_int,
              fin_coords_telescoping_sum (G.sizes i) (G.coords i) F _ hcell_int,
              hF_bdry.1, hF_bdry.2, sub_self]
          · have hnot_all : ∀ t : ℝ, I_fn (Ψ t y) = 0 := by
              intro t
              have hnot : Ψ t y ∉ G.domain := by
                rw [CartesianGrid.mem_domain_iff]
                intro hdom
                exact hy_dom fun k ↦ by simpa [Ψ] using hdom (i.succAbove k)
              simp [I_fn, zero_outside_domain_of_tsupport_subset hΩsub φ hnot,
                lineDeriv_zero_outside_domain_of_tsupport_subset hΩsub φ (b i) (Ψ t y) hnot]
            simp [hnot_all]
        rw [hInt_eq, integral_congr_ae hae_slice, integral_zero]
      have hadd := integral_add hInt1 hInt2
      have hzero' : (∫ x, lineDeriv ℝ (φ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) x (b i) * g x) +
          (∫ x, (φ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) x * innerSL ℝ (Ggrad x) (b i)) = 0 :=
        hadd.symm.trans hzero
      simpa only [smul_eq_mul, OrthonormalBasis.coe_toBasis] using
        eq_neg_of_add_eq_zero_left hzero'
  have hGgrad_ae : Ggrad =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))]
      (hG_memLp.toLp Ggrad : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :=
    hG_memLp.coeFn_toLp.symm
  let u : TauCeti.W1p volume Ω 2 :=
    TauCeti.W1p.mk (hg_memLp.toLp g) (hG_memLp.toLp Ggrad)
      ((hweak.congr_ae hg_memLp.coeFn_toLp.symm).congr_ae_deriv
        (by filter_upwards [hGgrad_ae] with x hx; rw [hx]))
  let w : TauCeti.Wkp volume Ω 2 1 := u
  refine ⟨w, ?_⟩
  rw [TauCeti.Wkp.value_one, TauCeti.W1p.value_mk]
  exact EventuallyEq.trans hg_memLp.coeFn_toLp hfg.symm

/-- **Braess's piecewise-smooth Sobolev regularity criterion (sufficiency)**: if `k ≥ 1`,
`Ω ⊆ G.domain`, `f` is piecewise smooth on `(G, Ω)`, and `f` agrees almost everywhere on `Ω` with
a function `g ∈ C^{k-1}(Ω)`, then `f` represents an element of `W^{k,2}(Ω)`. -/
theorem exists_wkp_of_isPiecewiseSmooth_of_contDiffOn {G : CartesianGrid d}
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩsub : (Ω : Set (EuclideanSpace ℝ (Fin d))) ⊆
      (G.domain : Set (EuclideanSpace ℝ (Fin d))))
    {k : ℕ} (hk : 1 ≤ k) {f g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : IsPiecewiseSmooth G Ω f) (hfg : f =ᵐ[volume.restrict (Ω : Set _)] g)
    (hg_cd : ContDiffOn ℝ ((k - 1 : ℕ) : WithTop ℕ∞) g (Ω : Set (EuclideanSpace ℝ (Fin d)))) :
    ∃ w : TauCeti.Wkp volume Ω 2 k,
      (TauCeti.Wkp.value k w : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[volume.restrict (Ω : Set _)] f := by
  induction k, hk using Nat.le_induction generalizing f g with
  | base =>
    rw [Nat.sub_self, Nat.cast_zero, contDiffOn_zero] at hg_cd
    exact exists_wkp_one_of_isPiecewiseSmooth_of_continuousOn hΩsub hf hfg hg_cd
  | succ m hm ih =>
    have hm1 : 1 ≤ m := hm
    have hg_cd1 : ContDiffOn ℝ 1 g (Ω : Set (EuclideanSpace ℝ (Fin d))) :=
      hg_cd.of_le (by exact_mod_cast hm1)
    have hpiece_deriv : ∀ (v : EuclideanSpace ℝ (Fin d)),
        IsPiecewiseSmooth G Ω (fun x ↦ fderiv ℝ g x v) := by
      intro v idx hidx
      obtain ⟨U, hU, hcl, g_idx, hg_idx, hae_idx⟩ := hf idx hidx
      have hge := eqOn_of_ae_eq_cutCell hg_cd1.continuousOn hcl hg_idx (by
        filter_upwards [ae_restrict_of_ae_restrict_of_subset
          (SetLike.coe_subset_coe.mpr (G.cutCell_le_domain Ω idx)) hfg,
          hae_idx] with x hx1 hx2
        exact hx1.symm.trans hx2)
      refine ⟨U, hU, hcl, fun x ↦ fderiv ℝ g_idx x v, ?_, ?_⟩
      · exact (hg_idx.fderiv_of_isOpen hU (by simp)).clm_apply contDiffOn_const
      · rw [EventuallyEq, ae_restrict_iff' (G.cutCell Ω idx).isOpen.measurableSet]
        refine Eventually.of_forall fun x hx ↦ ?_
        have hev : g =ᶠ[𝓝 x] g_idx :=
          Filter.eventuallyEq_of_mem ((G.cutCell Ω idx).isOpen.mem_nhds hx) hge
        rw [hev.fderiv_eq]
    have hd_all : ∀ v : EuclideanSpace ℝ (Fin d), ∃ dw : TauCeti.Wkp volume Ω 2 m,
        (TauCeti.Wkp.value m dw : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[volume.restrict (Ω : Set _)]
          fun x ↦ fderiv ℝ g x v := by
      intro v
      refine ih (hpiece_deriv v) EventuallyEq.rfl ?_
      have hcd_m : ContDiffOn ℝ ((m : ℕ) : WithTop ℕ∞) g (Ω : Set (EuclideanSpace ℝ (Fin d))) := by
        simpa using hg_cd
      have hfd := hcd_m.fderiv_of_isOpen Ω.isOpen (by
        have hle : ((m - 1 : ℕ) : WithTop ℕ∞) + 1 ≤ (m : WithTop ℕ∞) := by
          norm_cast
          omega
        exact hle)
      exact hfd.clm_apply contDiffOn_const
    choose dw hdw using hd_all
    have hg_memLp : MemLp g 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) := by
      refine memLp_of_eqOn_activeCells hΩsub fun idx hidx ↦ ?_
      obtain ⟨_, _, hcl, g_idx, hg_idx, hae_idx⟩ := hf idx hidx
      have hge := eqOn_of_ae_eq_cutCell hg_cd1.continuousOn hcl hg_idx (by
        filter_upwards [ae_restrict_of_ae_restrict_of_subset
          (SetLike.coe_subset_coe.mpr (G.cutCell_le_domain Ω idx)) hfg,
          hae_idx] with x hx1 hx2
        exact hx1.symm.trans hx2)
      refine ⟨g_idx, hg_idx.continuousOn.mono hcl, ?_⟩
      rw [EventuallyEq, ae_restrict_iff' (G.cutCell Ω idx).isOpen.measurableSet]
      exact Eventually.of_forall fun x hx ↦ hge hx
    have hweak : ∀ v : EuclideanSpace ℝ (Fin d),
        TauCeti.HasWeakLineDerivOn volume Ω g (TauCeti.Wkp.value m (dw v)) v := by
      intro v
      have hloc_g : LocallyIntegrableOn g (Ω : Set (EuclideanSpace ℝ (Fin d))) volume :=
        hg_cd1.continuousOn.locallyIntegrableOn Ω.isOpen.measurableSet
      have hloc_dv : LocallyIntegrableOn (TauCeti.Wkp.value m (dw v))
          (Ω : Set (EuclideanSpace ℝ (Fin d))) volume :=
        MeasureTheory.Lp.locallyIntegrableOn (TauCeti.Wkp.value m (dw v)) (by norm_num)
      have hloc_fd : LocallyIntegrableOn (fun x ↦ fderiv ℝ g x v)
          (Ω : Set (EuclideanSpace ℝ (Fin d))) volume :=
        hloc_dv.congr (hdw v)
      have hline := TauCeti.hasWeakLineDerivOn_of_hasLineDerivAt hloc_g hloc_fd fun x hx ↦
        ((hg_cd1.differentiableOn one_ne_zero).differentiableAt
          (Ω.isOpen.mem_nhds hx)).hasFDerivAt.hasLineDerivAt v
      exact hline.congr_ae_deriv (hdw v).symm
    obtain ⟨w, hw⟩ :=
      TauCeti.Wkp.exists_value_ae_eq_of_forall_hasWeakLineDerivOn m hg_memLp dw hweak
    exact ⟨w, EventuallyEq.trans hw hfg.symm⟩


end Braess

end PaperLib.NumericalAnalysis.CutCellDG

end
