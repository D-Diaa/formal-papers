/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.QuadraticForm.Basic

import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import TauCeti.Analysis.Calculus.SecondDerivative
import TauCeti.Analysis.PDE.MaximumPrinciple.HopfLemma
import TauCeti.Analysis.PDE.MaximumPrinciple.NonDivergence.Basic

/-!
# Subspace Elliptic Maximum Principles

Weak and strong maximum principles for degenerate second-order non-divergence elliptic operators
that are uniformly elliptic along an affine subspace `w + V` of `ℝⁿ` (`EuclideanSpace ℝ ι`) and
annihilate directions in the orthogonal complement `Vᗮ`, together with open-domain specializations
on `ℝⁿ` and non-vacuity and disconnected sharpness witnesses.

## Main declarations

* `PDE.affinePreimage`: preimage of `W` under the affine translation `v ↦ w + v` on `V`,
  together with isometric closed-embedding and relative-frontier correspondence lemmas.
* `PDE.exists_isMaxOn_frontier_open`, `PDE.exists_le_frontier_open`,
  `PDE.le_of_sum_mul_fderiv_fderiv_le_frontier_open`,
  `PDE.sSup_closure_eq_sSup_frontier_open`: slit-domain-safe weak maximum principle on
  bounded open subsets of `ℝⁿ`.
* `PDE.eqOn_const_within_of_isMaxOn_open`, `PDE.eqOn_const_of_isMaxOn_open`:
  strong maximum principle on preconnected open subsets of `ℝⁿ`.
* `PDE.exists_isMaxOn_frontier_subspace`, `PDE.exists_le_frontier_subspace`,
  `PDE.le_of_sum_mul_fderiv_fderiv_le_frontier_subspace`,
  `PDE.sSup_closure_eq_sSup_frontier_subspace`: weak maximum principle on bounded relatively
  open subsets `W` of an affine subspace `w + V` (`V ≠ ⊥`).
* `PDE.eqOn_const_within_of_isMaxOn_subspace`,
  `PDE.eqOn_const_of_isMaxOn_subspace`: strong maximum principle on preconnected relatively
  open subsets `W` of an affine subspace `w + V`.
* `PDE.subspace_maximum_principle_line_segment_witness`,
  `PDE.strong_maximum_principle_disconnected_counterexample`,
  `PDE.weak_maximum_principle_bot_subspace_counterexample`: non-vacuity witness on a
  diagonal line segment in `ℝ²` with rank-one diffusion matrix, disconnectedness sharpness on
  `(-2, -1) ∪ (1, 2) ⊆ ℝ¹`, and zero-dimensional subspace sharpness.
-/

public section

noncomputable section

namespace PDE

open Filter TauCeti TauCeti.PDE Matrix Metric Set RealInnerProductSpace Topology
open scoped InnerProductSpace

/-! ### 1. Affine-subspace preimages and relative topology -/

section AffinePreimage

/-- Preimage of a set `W ⊆ E` under the affine translation `v ↦ w + (v : E)` from a submodule
`V : Submodule ℝ E` into the affine subspace `w + V`. -/
@[expose]
def affinePreimage {E : Type*} [AddCommGroup E] [Module ℝ E]
    (w : E) (V : Submodule ℝ E) (W : Set E) : Set V :=
  (fun v : V ↦ w + (v : E)) ⁻¹' W

/-- Unfolding identity for `PDE.affinePreimage`. -/
theorem affinePreimage_def {E : Type*} [AddCommGroup E] [Module ℝ E]
    (w : E) (V : Submodule ℝ E) (W : Set E) :
    affinePreimage w V W = (fun v : V ↦ w + (v : E)) ⁻¹' W :=
  rfl

/-- Membership characterization for `PDE.affinePreimage`. -/
@[simp, grind =]
theorem mem_affinePreimage {E : Type*} [AddCommGroup E] [Module ℝ E]
    (w : E) (V : Submodule ℝ E) (W : Set E) (v : V) :
    v ∈ affinePreimage w V W ↔ w + (v : E) ∈ W :=
  Iff.rfl

/-- The affine preimage of the empty set is empty. -/
@[simp]
theorem affinePreimage_empty {E : Type*} [AddCommGroup E] [Module ℝ E]
    (w : E) (V : Submodule ℝ E) :
    affinePreimage w V ∅ = ∅ :=
  rfl

/-- The affine preimage of the whole space is `univ`. -/
@[simp]
theorem affinePreimage_univ {E : Type*} [AddCommGroup E] [Module ℝ E]
    (w : E) (V : Submodule ℝ E) :
    affinePreimage w V univ = univ :=
  rfl

/-- Monotonicity of `PDE.affinePreimage`. -/
theorem affinePreimage_mono {E : Type*} [AddCommGroup E] [Module ℝ E]
    {w : E} {V : Submodule ℝ E} {W₁ W₂ : Set E} (hW : W₁ ⊆ W₂) :
    affinePreimage w V W₁ ⊆ affinePreimage w V W₂ :=
  preimage_mono hW

/-- The affine translation `v ↦ w + (v : E)` from a submodule `V` into `E` is an isometry. -/
theorem isometry_add_submoduleVal {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (w : E) (V : Submodule ℝ E) :
    Isometry (fun v : V ↦ w + (v : E)) :=
  (isometry_add_left w).comp fun _ _ ↦ rfl

/-- The range of `v ↦ w + (v : E)` is the affine translate `{x | x - w ∈ V}`. -/
theorem range_add_submoduleVal {E : Type*} [AddCommGroup E] [Module ℝ E]
    (w : E) (V : Submodule ℝ E) :
    range (fun v : V ↦ w + (v : E)) = {x : E | x - w ∈ V} := by
  ext x
  constructor
  · rintro ⟨v, rfl⟩
    simp [SetLike.coe_mem]
  · intro hx
    exact ⟨⟨x - w, hx⟩, by simp⟩

/-- When `E` is finite-dimensional over `ℝ`, the affine translation `v ↦ w + (v : E)` is a closed
embedding. -/
theorem isClosedEmbedding_add_submoduleVal {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (w : E) (V : Submodule ℝ E) :
    Topology.IsClosedEmbedding (fun v : V ↦ w + (v : E)) :=
  (isometry_add_submoduleVal w V).isClosedEmbedding

/-- When `W ⊆ {x | x - w ∈ V}`, the affine translation carries `affinePreimage w V W` onto `W`. -/
theorem image_affinePreimage_eq_of_subset {E : Type*} [AddCommGroup E] [Module ℝ E]
    {w : E} {V : Submodule ℝ E} {W : Set E} (hWV : W ⊆ {x : E | x - w ∈ V}) :
    (fun v : V ↦ w + (v : E)) '' affinePreimage w V W = W := by
  rw [affinePreimage, image_preimage_eq_iff, range_add_submoduleVal]
  exact hWV

/-- When `W ⊆ {x | x - w ∈ V}` in a finite-dimensional real normed space, the image of
`closure (affinePreimage w V W)` under `v ↦ w + (v : E)` equals `closure W`. -/
theorem image_closure_affinePreimage_eq_of_subset {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {w : E} {V : Submodule ℝ E} {W : Set E}
    (hWV : W ⊆ {x : E | x - w ∈ V}) :
    (fun v : V ↦ w + (v : E)) '' closure (affinePreimage w V W) = closure W := by
  rw [← (isClosedEmbedding_add_submoduleVal w V).closure_image_eq,
    image_affinePreimage_eq_of_subset hWV]

/-- When `W ⊆ {x | x - w ∈ V}` and `affinePreimage w V W` is open in `V`, the affine translation
carries `frontier (affinePreimage w V W)` onto `closure W \ W`. -/
theorem image_frontier_affinePreimage_eq_of_isOpen {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {w : E} {V : Submodule ℝ E} {W : Set E}
    (hWV : W ⊆ {x : E | x - w ∈ V}) (hU : IsOpen (affinePreimage w V W)) :
    (fun v : V ↦ w + (v : E)) '' frontier (affinePreimage w V W) = closure W \ W := by
  rw [hU.frontier_eq, Set.image_sdiff (isClosedEmbedding_add_submoduleVal w V).injective,
    image_closure_affinePreimage_eq_of_subset hWV, image_affinePreimage_eq_of_subset hWV]

/-- Nonemptiness equivalence for `PDE.affinePreimage`. -/
theorem affinePreimage_nonempty_iff {E : Type*} [AddCommGroup E] [Module ℝ E]
    {w : E} {V : Submodule ℝ E} {W : Set E} (hWV : W ⊆ {x : E | x - w ∈ V}) :
    (affinePreimage w V W).Nonempty ↔ W.Nonempty := by
  constructor
  · rintro ⟨v, hv⟩
    exact ⟨w + (v : E), hv⟩
  · rintro ⟨x, hx⟩
    exact ⟨⟨x - w, hWV hx⟩, by simpa⟩

/-- Boundedness equivalence for `PDE.affinePreimage`. -/
theorem isBounded_affinePreimage_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {w : E} {V : Submodule ℝ E} {W : Set E} (hWV : W ⊆ {x : E | x - w ∈ V}) :
    Bornology.IsBounded (affinePreimage w V W) ↔ Bornology.IsBounded W := by
  have hIso := isometry_add_submoduleVal w V
  have himg := image_affinePreimage_eq_of_subset hWV
  constructor
  · intro hU
    rw [← himg]
    exact hIso.lipschitzWith.isBounded_image hU
  · intro hW
    rw [← himg, Metric.isBounded_iff] at hW
    rw [Metric.isBounded_iff]
    rcases hW with ⟨C, hC⟩
    refine ⟨C, fun x hx y hy ↦ ?_⟩
    simpa only [hIso.dist_eq] using hC (mem_image_of_mem _ hx) (mem_image_of_mem _ hy)

/-- Preconnectedness equivalence for `PDE.affinePreimage`. -/
theorem isPreconnected_affinePreimage_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {w : E} {V : Submodule ℝ E} {W : Set E}
    (hWV : W ⊆ {x : E | x - w ∈ V}) :
    IsPreconnected (affinePreimage w V W) ↔ IsPreconnected W := by
  have hEm := isClosedEmbedding_add_submoduleVal w V
  conv_rhs => rw [← image_affinePreimage_eq_of_subset hWV]
  exact (hEm.isInducing.isPreconnected_image (s := affinePreimage w V W)).symm

/-- For the top submodule `⊤`, open sets in `E` have open affine preimages. -/
theorem isOpen_affinePreimage_top {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {w : E} {W : Set E} (hW : IsOpen W) :
    IsOpen (affinePreimage w (⊤ : Submodule ℝ E) W) :=
  hW.preimage (isometry_add_submoduleVal w (⊤ : Submodule ℝ E)).continuous

/-- For a bounded set `W ⊆ {x | x - w ∈ V}` with open `affinePreimage w V W`, the relative
frontier `closure W \ W` is compact. -/
theorem isCompact_frontier_of_isBounded_of_isOpen_affinePreimage {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {w : E} {V : Submodule ℝ E} {W : Set E} (hWb : Bornology.IsBounded W)
    (hWV : W ⊆ {x : E | x - w ∈ V}) (hU : IsOpen (affinePreimage w V W)) :
    IsCompact (closure W \ W) := by
  have hUb : Bornology.IsBounded (affinePreimage w V W) :=
    (isBounded_affinePreimage_iff hWV).mpr hWb
  have hK : IsCompact (closure (affinePreimage w V W) \ affinePreimage w V W) :=
    hUb.isCompact_closure.diff hU
  rw [← image_frontier_affinePreimage_eq_of_isOpen hWV hU, hU.frontier_eq]
  exact hK.image (isometry_add_submoduleVal w V).continuous

end AffinePreimage

/-! ### 2. Open-domain weak and strong maximum principles on `ℝⁿ` -/

section OpenMaximumPrinciple

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Weak maximum principle on bounded open domains (attainment on the frontier).** Let
`U ⊆ ℝⁿ` (`n ≥ 1`) be bounded, open, and nonempty. If `u` is continuous on `closure U`, `C²` on
`U`, and `0 ≤ ∑ᵢⱼ Aᵢⱼ(x) ∂ᵢ∂ⱼu(x)` on `U` where `A` is uniformly elliptic along `U`, then `u`
attains its maximum over `closure U` at some point of `closure U \ U`.

Regularity and ellipticity are required only on `U` itself, avoiding `interior (closure U)`
hypotheses on slit domains. -/
theorem exists_isMaxOn_frontier_open [Nonempty ι]
    {U : Set (EuclideanSpace ℝ ι)} (hU : IsOpen U) (hUbdd : Bornology.IsBounded U)
    (hUne : U.Nonempty) {A : EuclideanSpace ℝ ι → Matrix ι ι ℝ}
    (hA_ell : ∃ ρ > 0, ∀ x ∈ U, ∀ ξ : EuclideanSpace ℝ ι,
      ρ * ‖ξ‖ ^ 2 ≤ (A x).toQuadraticForm' ξ)
    {u : EuclideanSpace ℝ ι → ℝ} (hu_cont : ContinuousOn u (closure U))
    (hu_cd : ∀ x ∈ U, ContDiffAt ℝ 2 u x)
    (hu_sub : ∀ x ∈ U, 0 ≤ ∑ i, ∑ j, A x i j * fderiv ℝ (fderiv ℝ u) x
      (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) :
    ∃ y ∈ closure U \ U, IsMaxOn u (closure U) y := by
  obtain ⟨ρ, hρ, hA⟩ := hA_ell
  obtain ⟨v₀, hv₀⟩ := exists_ne (0 : EuclideanSpace ℝ ι)
  set e₀ : EuclideanSpace ℝ ι := ‖v₀‖⁻¹ • v₀
  have he₀ : ‖e₀‖ = 1 := norm_smul_inv_norm hv₀
  set φ : EuclideanSpace ℝ ι → ℝ := fun y ↦ Real.exp ((0 / ρ + 1) * ⟪e₀, y⟫)
  have hφ_cd : ContDiff ℝ 2 φ := (contDiff_exp_inner _ e₀).of_le (by norm_cast)
  have hK : IsCompact (closure U) := hUbdd.isCompact_closure
  have hK_ne : (closure U).Nonempty := hUne.mono subset_closure
  -- Any maximizer of `u + ε • φ` on `closure U` (`ε > 0`) avoids the open set `U`.
  have hmax_mem_frontier : ∀ ε : ℝ, 0 < ε →
      ∃ z ∈ closure U \ U, IsMaxOn (u + ε • φ) (closure U) z := by
    intro ε hε
    obtain ⟨z, hzK, hzmax⟩ := hK.exists_isMaxOn hK_ne
      (hu_cont.add (hφ_cd.continuous.continuousOn.const_smul ε))
    refine ⟨z, ⟨hzK, fun hzU ↦ ?_⟩, hzmax⟩
    have hLφ : 0 < ∑ i, ∑ j, A z i j * fderiv ℝ (fderiv ℝ φ) z
        (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) + fderiv ℝ φ z 0 := by
      have h0 := mul_exp_le_sum_mul_fderiv_fderiv_add_fderiv_exp_inner hρ (hA z hzU) he₀
        (β := 0) (b := 0) norm_zero.le z
      have hpos : 0 < (0 / ρ + 1) * ρ * Real.exp ((0 / ρ + 1) * ⟪e₀, z⟫) := by
        positivity [Real.exp_pos ((0 / ρ + 1) * ⟪e₀, z⟫)]
      exact hpos.trans_le h0
    refine not_isLocalMax_of_sum_mul_fderiv_fderiv_add_fderiv_pos (v := 0)
      (fun ξ ↦ (mul_nonneg hρ.le (sq_nonneg _)).trans (hA z hzU ξ))
      ((hu_cd z hzU).add (hφ_cd.contDiffAt.const_smul ε)) ?_
      (hzmax.isLocalMax (Filter.mem_of_superset (hU.mem_nhds hzU) subset_closure))
    have hadd_eq : (fun x ↦ u x + ε • φ x) = u + ε • φ := rfl
    rw [hadd_eq, sum_mul_fderiv_fderiv_add_fderiv_add_smul (hu_cd z hzU) hφ_cd.contDiffAt]
    simp only [ContinuousLinearMap.map_zero, add_zero] at hLφ ⊢
    nlinarith [hu_sub z hzU]
  -- Taking `ε = 1` shows `closure U \ U` is nonempty, hence `u` maximizes on `closure U \ U`.
  obtain ⟨z₁, hz₁_fr, _⟩ := hmax_mem_frontier 1 one_pos
  have hFr_comp : IsCompact (closure U \ U) := hK.diff hU
  obtain ⟨yStar, hyStar_fr, hyStar_max⟩ :=
    hFr_comp.exists_isMaxOn ⟨z₁, hz₁_fr⟩ (hu_cont.mono sdiff_subset)
  refine ⟨yStar, hyStar_fr, fun x hx ↦ ?_⟩
  refine (hK.bddAbove_image hφ_cd.continuous.continuousOn).le_of_forall_pos_exists_add_mul_le
    fun ε hε ↦ ?_
  obtain ⟨z, hz_fr, hzmax⟩ := hmax_mem_frontier ε hε
  refine ⟨z, hz_fr.1, ?_, hyStar_max hz_fr⟩
  simpa only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] using isMaxOn_iff.mp hzmax x hx

/-- **Weak maximum principle on bounded open domains (pointwise frontier dominance).** For any
`x ∈ closure U`, there exists `y ∈ closure U \ U` with `u x ≤ u y`. -/
theorem exists_le_frontier_open [Nonempty ι]
    {U : Set (EuclideanSpace ℝ ι)} (hU : IsOpen U) (hUbdd : Bornology.IsBounded U)
    {A : EuclideanSpace ℝ ι → Matrix ι ι ℝ}
    (hA_ell : ∃ ρ > 0, ∀ x ∈ U, ∀ ξ : EuclideanSpace ℝ ι,
      ρ * ‖ξ‖ ^ 2 ≤ (A x).toQuadraticForm' ξ)
    {u : EuclideanSpace ℝ ι → ℝ} (hu_cont : ContinuousOn u (closure U))
    (hu_cd : ∀ x ∈ U, ContDiffAt ℝ 2 u x)
    (hu_sub : ∀ x ∈ U, 0 ≤ ∑ i, ∑ j, A x i j * fderiv ℝ (fderiv ℝ u) x
      (EuclideanSpace.single i 1) (EuclideanSpace.single j 1))
    {x : EuclideanSpace ℝ ι} (hx : x ∈ closure U) :
    ∃ y ∈ closure U \ U, u x ≤ u y := by
  have hUne : U.Nonempty := closure_nonempty_iff.mp ⟨x, hx⟩
  obtain ⟨y, hy_fr, hy_max⟩ :=
    exists_isMaxOn_frontier_open hU hUbdd hUne hA_ell hu_cont hu_cd hu_sub
  exact ⟨y, hy_fr, hy_max hx⟩

/-- **Weak maximum principle on bounded open domains (`sSup` bound).** Under the hypotheses of
`exists_isMaxOn_frontier_open`, `u x ≤ sSup (u '' (closure U \ U))` for every `x ∈ closure U`. -/
theorem le_of_sum_mul_fderiv_fderiv_le_frontier_open [Nonempty ι]
    {U : Set (EuclideanSpace ℝ ι)} (hU : IsOpen U) (hUbdd : Bornology.IsBounded U)
    {A : EuclideanSpace ℝ ι → Matrix ι ι ℝ}
    (hA_ell : ∃ ρ > 0, ∀ x ∈ U, ∀ ξ : EuclideanSpace ℝ ι,
      ρ * ‖ξ‖ ^ 2 ≤ (A x).toQuadraticForm' ξ)
    {u : EuclideanSpace ℝ ι → ℝ} (hu_cont : ContinuousOn u (closure U))
    (hu_cd : ∀ x ∈ U, ContDiffAt ℝ 2 u x)
    (hu_sub : ∀ x ∈ U, 0 ≤ ∑ i, ∑ j, A x i j * fderiv ℝ (fderiv ℝ u) x
      (EuclideanSpace.single i 1) (EuclideanSpace.single j 1))
    {x : EuclideanSpace ℝ ι} (hx : x ∈ closure U) :
    u x ≤ sSup (u '' (closure U \ U)) := by
  obtain ⟨y, hy_fr, hxy⟩ := exists_le_frontier_open hU hUbdd hA_ell hu_cont hu_cd hu_sub hx
  have hFr_comp : IsCompact (closure U \ U) := hUbdd.isCompact_closure.diff hU
  have hbdd_img : BddAbove (u '' (closure U \ U)) :=
    (hFr_comp.image_of_continuousOn (hu_cont.mono sdiff_subset)).bddAbove
  exact hxy.trans (le_csSup hbdd_img ⟨y, hy_fr, rfl⟩)

/-- **Weak maximum principle on bounded open domains (supremum equality).** The supremum of `u`
over `closure U` equals its supremum over `closure U \ U`. -/
theorem sSup_closure_eq_sSup_frontier_open [Nonempty ι]
    {U : Set (EuclideanSpace ℝ ι)} (hU : IsOpen U) (hUbdd : Bornology.IsBounded U)
    {A : EuclideanSpace ℝ ι → Matrix ι ι ℝ}
    (hA_ell : ∃ ρ > 0, ∀ x ∈ U, ∀ ξ : EuclideanSpace ℝ ι,
      ρ * ‖ξ‖ ^ 2 ≤ (A x).toQuadraticForm' ξ)
    {u : EuclideanSpace ℝ ι → ℝ} (hu_cont : ContinuousOn u (closure U))
    (hu_cd : ∀ x ∈ U, ContDiffAt ℝ 2 u x)
    (hu_sub : ∀ x ∈ U, 0 ≤ ∑ i, ∑ j, A x i j * fderiv ℝ (fderiv ℝ u) x
      (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) :
    sSup (u '' closure U) = sSup (u '' (closure U \ U)) := by
  rcases U.eq_empty_or_nonempty with rfl | hUne
  · simp
  obtain ⟨y, hy_fr, hy_max⟩ :=
    exists_isMaxOn_frontier_open hU hUbdd hUne hA_ell hu_cont hu_cd hu_sub
  have hK_bdd : BddAbove (u '' closure U) :=
    (hUbdd.isCompact_closure.image_of_continuousOn hu_cont).bddAbove
  refine le_antisymm ?_ (csSup_le_csSup hK_bdd ⟨u y, ⟨y, hy_fr, rfl⟩⟩
    (image_mono sdiff_subset))
  refine csSup_le ⟨u y, ⟨y, hy_fr.1, rfl⟩⟩ ?_
  rintro _ ⟨x, hx, rfl⟩
  exact le_of_sum_mul_fderiv_fderiv_le_frontier_open hU hUbdd hA_ell hu_cont hu_cd hu_sub hx

/-- **Strong maximum principle on preconnected open domains (interior constancy).** If `U ⊆ ℝⁿ` is
open and preconnected, `A` is uniformly elliptic on `U` with locally bounded trace, and `u` is `C²`
on `U` with `0 ≤ ∑ᵢⱼ Aᵢⱼ ∂ᵢ∂ⱼu` attaining its maximum over `U` at `p ∈ U`, then `u` is constant
on `U`. -/
theorem eqOn_const_within_of_isMaxOn_open
    {U : Set (EuclideanSpace ℝ ι)} {p : EuclideanSpace ℝ ι}
    (hU : IsOpen U) (hUconn : IsPreconnected U) (hp : p ∈ U)
    {A : EuclideanSpace ℝ ι → Matrix ι ι ℝ}
    (hA_ell : ∃ ρ > 0, ∀ x ∈ U, ∀ ξ : EuclideanSpace ℝ ι,
      ρ * ‖ξ‖ ^ 2 ≤ (A x).toQuadraticForm' ξ)
    (hA_tr : ∀ x ∈ U, (𝓝[U] x).IsBoundedUnder (· ≤ ·) fun z ↦ (A z).trace)
    {u : EuclideanSpace ℝ ι → ℝ} (hu_cd : ∀ x ∈ U, ContDiffAt ℝ 2 u x)
    (hu_sub : ∀ x ∈ U, 0 ≤ ∑ i, ∑ j, A x i j * fderiv ℝ (fderiv ℝ u) x
      (EuclideanSpace.single i 1) (EuclideanSpace.single j 1))
    (hmax : IsMaxOn u U p) :
    EqOn u (Function.const _ (u p)) U := by
  obtain ⟨ρ, hρ, hA⟩ := hA_ell
  refine eqOn_const_of_sum_mul_fderiv_fderiv_add_fderiv_nonneg_of_isMaxOn (b := 0) hU hp hUconn
    hu_cd (fun x hx ↦ ⟨ρ, hρ, eventually_of_mem (hU.mem_nhds hx) hA⟩)
    (fun x hx ↦ by
      have htr := hA_tr x hx
      rwa [hU.nhdsWithin_eq hx] at htr)
    (fun _ _ ↦ by simpa using isBoundedUnder_const)
    (fun x hx ↦ by simpa using hu_sub x hx) hmax

/-- **Strong maximum principle on preconnected open domains (closure constancy).** Under the
hypotheses of `eqOn_const_within_of_isMaxOn_open` together with `ContinuousOn u (closure U)`, `u`
is constant on `closure U`. -/
theorem eqOn_const_of_isMaxOn_open
    {U : Set (EuclideanSpace ℝ ι)} {p : EuclideanSpace ℝ ι}
    (hU : IsOpen U) (hUconn : IsPreconnected U) (hp : p ∈ U)
    {A : EuclideanSpace ℝ ι → Matrix ι ι ℝ}
    (hA_ell : ∃ ρ > 0, ∀ x ∈ U, ∀ ξ : EuclideanSpace ℝ ι,
      ρ * ‖ξ‖ ^ 2 ≤ (A x).toQuadraticForm' ξ)
    (hA_tr : ∀ x ∈ U, (𝓝[U] x).IsBoundedUnder (· ≤ ·) fun z ↦ (A z).trace)
    {u : EuclideanSpace ℝ ι → ℝ} (hu_cont : ContinuousOn u (closure U))
    (hu_cd : ∀ x ∈ U, ContDiffAt ℝ 2 u x)
    (hu_sub : ∀ x ∈ U, 0 ≤ ∑ i, ∑ j, A x i j * fderiv ℝ (fderiv ℝ u) x
      (EuclideanSpace.single i 1) (EuclideanSpace.single j 1))
    (hmax : IsMaxOn u U p) :
    EqOn u (Function.const _ (u p)) (closure U) :=
  (eqOn_const_within_of_isMaxOn_open hU hUconn hp hA_ell hA_tr hu_cd hu_sub hmax).of_subset_closure
    hu_cont continuousOn_const subset_closure subset_rfl

end OpenMaximumPrinciple

/-! ### 3. Orthonormal subspace pullback calculus -/

section SubspacePullback

variable {ι : Type*} [Fintype ι]

private def subspaceAffineMap (w : EuclideanSpace ℝ ι)
    {V : Submodule ℝ (EuclideanSpace ℝ ι)} {k : ℕ}
    (e : EuclideanSpace ℝ (Fin k) ≃ₗᵢ[ℝ] V) (y : EuclideanSpace ℝ (Fin k)) :
    EuclideanSpace ℝ ι :=
  w + (e y : EuclideanSpace ℝ ι)

private lemma isometry_subspaceAffineMap (w : EuclideanSpace ℝ ι)
    {V : Submodule ℝ (EuclideanSpace ℝ ι)} {k : ℕ}
    (e : EuclideanSpace ℝ (Fin k) ≃ₗᵢ[ℝ] V) :
    Isometry (subspaceAffineMap w e) :=
  Isometry.of_dist_eq fun x y ↦ by
    simp only [subspaceAffineMap, dist_eq_norm, add_sub_add_left_eq_sub, ← Submodule.coe_sub,
      ← map_sub]
    exact e.norm_map (x - y)

private lemma isClosedEmbedding_subspaceAffineMap (w : EuclideanSpace ℝ ι)
    {V : Submodule ℝ (EuclideanSpace ℝ ι)} {k : ℕ}
    (e : EuclideanSpace ℝ (Fin k) ≃ₗᵢ[ℝ] V) :
    Topology.IsClosedEmbedding (subspaceAffineMap w e) :=
  (isometry_subspaceAffineMap w e).isClosedEmbedding

private def subspaceLinearMap {V : Submodule ℝ (EuclideanSpace ℝ ι)} {k : ℕ}
    (e : EuclideanSpace ℝ (Fin k) ≃ₗᵢ[ℝ] V) :
    EuclideanSpace ℝ (Fin k) →L[ℝ] EuclideanSpace ℝ ι :=
  V.subtypeL.comp e.toContinuousLinearEquiv.toContinuousLinearMap

private lemma contDiff_subspaceAffineMap (w : EuclideanSpace ℝ ι)
    {V : Submodule ℝ (EuclideanSpace ℝ ι)} {k : ℕ}
    (e : EuclideanSpace ℝ (Fin k) ≃ₗᵢ[ℝ] V) :
    ContDiff ℝ 2 (subspaceAffineMap w e) := by
  have heq : subspaceAffineMap w e = fun y ↦ w + subspaceLinearMap e y := rfl
  rw [heq]
  exact contDiff_const.add (subspaceLinearMap e).contDiff

private lemma fderiv_subspaceAffineMap (w : EuclideanSpace ℝ ι)
    {V : Submodule ℝ (EuclideanSpace ℝ ι)} {k : ℕ}
    (e : EuclideanSpace ℝ (Fin k) ≃ₗᵢ[ℝ] V) (y : EuclideanSpace ℝ (Fin k)) :
    fderiv ℝ (subspaceAffineMap w e) y = subspaceLinearMap e := by
  have h1 : HasFDerivAt (fun z ↦ w + subspaceLinearMap e z) (subspaceLinearMap e) y :=
    (subspaceLinearMap e).hasFDerivAt.const_add w
  exact h1.fderiv

private lemma fderiv_fderiv_subspaceAffineMap (w : EuclideanSpace ℝ ι)
    {V : Submodule ℝ (EuclideanSpace ℝ ι)} {k : ℕ}
    (e : EuclideanSpace ℝ (Fin k) ≃ₗᵢ[ℝ] V) (y : EuclideanSpace ℝ (Fin k)) :
    fderiv ℝ (fderiv ℝ (subspaceAffineMap w e)) y = 0 := by
  rw [funext (fderiv_subspaceAffineMap w e)]
  exact fderiv_const_apply (subspaceLinearMap e)

private lemma fderiv_fderiv_comp_subspaceAffineMap {w : EuclideanSpace ℝ ι}
    {V : Submodule ℝ (EuclideanSpace ℝ ι)} {k : ℕ}
    (e : EuclideanSpace ℝ (Fin k) ≃ₗᵢ[ℝ] V) {h : EuclideanSpace ℝ ι → ℝ}
    {y : EuclideanSpace ℝ (Fin k)} (hh : ContDiffAt ℝ 2 h (subspaceAffineMap w e y))
    (u v : EuclideanSpace ℝ (Fin k)) :
    fderiv ℝ (fderiv ℝ (h ∘ subspaceAffineMap w e)) y u v =
      fderiv ℝ (fderiv ℝ h) (subspaceAffineMap w e y) (e u : EuclideanSpace ℝ ι)
        (e v : EuclideanSpace ℝ ι) := by
  rw [TauCeti.fderiv_fderiv_comp_apply hh (contDiff_subspaceAffineMap w e).contDiffAt,
    fderiv_subspaceAffineMap, fderiv_fderiv_subspaceAffineMap, zero_apply,
    zero_apply, ContinuousLinearMap.map_zero, add_zero]
  rfl

private lemma starProjection_eq_sum_stdOrthonormalBasis
    (V : Submodule ℝ (EuclideanSpace ℝ ι)) (z : EuclideanSpace ℝ ι) :
    V.starProjection z =
      ∑ m : Fin (Module.finrank ℝ V),
        ⟪((stdOrthonormalBasis ℝ V) m : EuclideanSpace ℝ ι), z⟫_ℝ •
          ((stdOrthonormalBasis ℝ V) m : EuclideanSpace ℝ ι) := by
  rw [Submodule.starProjection_apply,
    (stdOrthonormalBasis ℝ V).orthogonalProjectionOnto_apply_eq_sum]
  simp

variable [DecidableEq ι]

private def pullbackMatrix {V : Submodule ℝ (EuclideanSpace ℝ ι)} {k : ℕ}
    (e : EuclideanSpace ℝ (Fin k) ≃ₗᵢ[ℝ] V) (A : Matrix ι ι ℝ) :
    Matrix (Fin k) (Fin k) ℝ :=
  Matrix.of fun m n ↦ ⟪(e (EuclideanSpace.single m 1) : EuclideanSpace ℝ ι),
    Matrix.toEuclideanLin A (e (EuclideanSpace.single n 1) : EuclideanSpace ℝ ι)⟫_ℝ

private lemma toQuadraticForm'_eq_inner_toEuclideanLin {κ : Type*} [Fintype κ] [DecidableEq κ]
    (A : Matrix κ κ ℝ) (v : EuclideanSpace ℝ κ) :
    A.toQuadraticForm' v = ⟪v, Matrix.toEuclideanLin A v⟫_ℝ := by
  rw [Matrix.toQuadraticForm'_apply, EuclideanSpace.inner_eq_star_dotProduct]
  simp [dotProduct, Matrix.toLpLin_apply, Matrix.mulVec, mul_comm]

private lemma inner_single_toEuclideanLin_single {κ : Type*} [Fintype κ] [DecidableEq κ]
    (A : Matrix κ κ ℝ) (i j : κ) :
    ⟪EuclideanSpace.single i 1, Matrix.toEuclideanLin A (EuclideanSpace.single j 1)⟫_ℝ =
      A i j := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, Matrix.toLpLin_apply]
  simp [dotProduct, Matrix.mulVec, Pi.single_apply]

private lemma pullbackMatrix_toQuadraticForm' {V : Submodule ℝ (EuclideanSpace ℝ ι)} {k : ℕ}
    (e : EuclideanSpace ℝ (Fin k) ≃ₗᵢ[ℝ] V) (A : Matrix ι ι ℝ)
    (ξ : EuclideanSpace ℝ (Fin k)) :
    (pullbackMatrix e A).toQuadraticForm' ξ = A.toQuadraticForm' (e ξ : EuclideanSpace ℝ ι) := by
  rw [toQuadraticForm'_eq_inner_toEuclideanLin, toQuadraticForm'_eq_inner_toEuclideanLin]
  have hξ : ξ = ∑ m : Fin k, ξ m • EuclideanSpace.single m (1 : ℝ) := by
    conv_lhs => rw [← (EuclideanSpace.basisFun (Fin k) ℝ).sum_repr ξ]
    simp [EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply]
  have heξ : (e ξ : EuclideanSpace ℝ ι) =
      ∑ m : Fin k, ξ m • (e (EuclideanSpace.single m 1) : EuclideanSpace ℝ ι) := by
    conv_lhs => rw [hξ, map_sum]
    simp only [Submodule.coe_sum, map_smul, Submodule.coe_smul]
  have hLHS : ⟪ξ, Matrix.toEuclideanLin (pullbackMatrix e A) ξ⟫_ℝ =
      ∑ m : Fin k, ∑ n : Fin k, ξ m * (ξ n * pullbackMatrix e A m n) := by
    conv_lhs => rw [hξ]
    rw [sum_inner, map_sum]
    simp_rw [inner_sum]
    simp only [map_smul, real_inner_smul_left, real_inner_smul_right,
      inner_single_toEuclideanLin_single]
    refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun n _ ↦ ?_
    ring
  have hRHS : ⟪(e ξ : EuclideanSpace ℝ ι),
      Matrix.toEuclideanLin A (e ξ : EuclideanSpace ℝ ι)⟫_ℝ =
      ∑ m : Fin k, ∑ n : Fin k, ξ m * (ξ n * pullbackMatrix e A m n) := by
    conv_lhs => rw [heξ]
    rw [sum_inner, map_sum]
    simp_rw [inner_sum]
    simp only [map_smul, real_inner_smul_left, real_inner_smul_right, pullbackMatrix,
      Matrix.of_apply]
    refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun n _ ↦ ?_
    ring
  exact hLHS.trans hRHS.symm

private lemma matrix_entry_eq_sum_pullbackMatrix
    {V : Submodule ℝ (EuclideanSpace ℝ ι)} (A : Matrix ι ι ℝ)
    (hA_orth : ∀ u v : EuclideanSpace ℝ ι, u ∈ Vᗮ ∨ v ∈ Vᗮ →
      ⟪u, Matrix.toEuclideanLin A v⟫_ℝ = 0) (i j : ι) :
    A i j = ∑ m : Fin (Module.finrank ℝ V), ∑ n : Fin (Module.finrank ℝ V),
      ((stdOrthonormalBasis ℝ V) m : EuclideanSpace ℝ ι) i *
        ((stdOrthonormalBasis ℝ V) n : EuclideanSpace ℝ ι) j *
        pullbackMatrix (stdOrthonormalBasis ℝ V).repr.symm A m n := by
  set b := stdOrthonormalBasis ℝ V
  set e := b.repr.symm
  have hb_eq : ∀ m, e (EuclideanSpace.single m 1) = b m := fun m ↦ by
    dsimp only [e]
    rw [LinearIsometryEquiv.symm_apply_eq, OrthonormalBasis.repr_self]
  let e_i : EuclideanSpace ℝ ι := EuclideanSpace.single i 1
  let e_j : EuclideanSpace ℝ ι := EuclideanSpace.single j 1
  have hi_split : e_i = V.starProjection e_i + (e_i - V.starProjection e_i) :=
    (add_sub_cancel _ _).symm
  have hj_split : e_j = V.starProjection e_j + (e_j - V.starProjection e_j) :=
    (add_sub_cancel _ _).symm
  have h01 : ⟪V.starProjection e_i,
      Matrix.toEuclideanLin A (e_j - V.starProjection e_j)⟫_ℝ = 0 :=
    hA_orth _ _ (Or.inr (V.sub_starProjection_mem_orthogonal e_j))
  have h10 : ⟪e_i - V.starProjection e_i,
      Matrix.toEuclideanLin A (V.starProjection e_j)⟫_ℝ = 0 :=
    hA_orth _ _ (Or.inl (V.sub_starProjection_mem_orthogonal e_i))
  have h11 : ⟪e_i - V.starProjection e_i,
      Matrix.toEuclideanLin A (e_j - V.starProjection e_j)⟫_ℝ = 0 :=
    hA_orth _ _ (Or.inl (V.sub_starProjection_mem_orthogonal e_i))
  have hAij : A i j = ⟪V.starProjection e_i, Matrix.toEuclideanLin A (V.starProjection e_j)⟫_ℝ := by
    rw [← inner_single_toEuclideanLin_single A i j]
    change ⟪e_i, Matrix.toEuclideanLin A e_j⟫_ℝ = _
    conv_lhs => rw [hi_split, hj_split]
    rw [inner_add_left, map_add, inner_add_right, inner_add_right, h01, h10, h11, add_zero,
      add_zero, add_zero]
  rw [hAij, starProjection_eq_sum_stdOrthonormalBasis, starProjection_eq_sum_stdOrthonormalBasis,
    sum_inner, map_sum]
  simp_rw [inner_sum]
  dsimp only [e_i, e_j]
  change (∑ m, ∑ n, ⟪⟪(b m : EuclideanSpace ℝ ι), EuclideanSpace.single i 1⟫_ℝ •
      (b m : EuclideanSpace ℝ ι),
      Matrix.toEuclideanLin A (⟪(b n : EuclideanSpace ℝ ι), EuclideanSpace.single j 1⟫_ℝ •
        (b n : EuclideanSpace ℝ ι))⟫_ℝ) = _
  simp only [map_smul, real_inner_smul_left, real_inner_smul_right, pullbackMatrix, Matrix.of_apply,
    hb_eq, EuclideanSpace.inner_single_right, conj_trivial, one_mul]
  refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun n _ ↦ ?_
  ring

private lemma sum_mul_fderiv_fderiv_eq_pullback {w : EuclideanSpace ℝ ι}
    {V : Submodule ℝ (EuclideanSpace ℝ ι)} {A : Matrix ι ι ℝ}
    (hA_orth : ∀ u v : EuclideanSpace ℝ ι, u ∈ Vᗮ ∨ v ∈ Vᗮ →
      ⟪u, Matrix.toEuclideanLin A v⟫_ℝ = 0)
    {h : EuclideanSpace ℝ ι → ℝ} {y : EuclideanSpace ℝ (Fin (Module.finrank ℝ V))}
    (hh : ContDiffAt ℝ 2 h (subspaceAffineMap w (stdOrthonormalBasis ℝ V).repr.symm y)) :
    ∑ i, ∑ j, A i j * fderiv ℝ (fderiv ℝ h)
        (subspaceAffineMap w (stdOrthonormalBasis ℝ V).repr.symm y)
        (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) =
      ∑ m, ∑ n, pullbackMatrix (stdOrthonormalBasis ℝ V).repr.symm A m n *
        fderiv ℝ (fderiv ℝ (h ∘ subspaceAffineMap w (stdOrthonormalBasis ℝ V).repr.symm)) y
          (EuclideanSpace.single m 1) (EuclideanSpace.single n 1) := by
  set b := stdOrthonormalBasis ℝ V
  set e := b.repr.symm
  have hb_eq : ∀ m, e (EuclideanSpace.single m 1) = b m := fun m ↦ by
    dsimp only [e]
    rw [LinearIsometryEquiv.symm_apply_eq, OrthonormalBasis.repr_self]
  let H := fderiv ℝ (fderiv ℝ h) (subspaceAffineMap w e y)
  have hH_expand : ∀ m n : Fin (Module.finrank ℝ V),
      H (b m : EuclideanSpace ℝ ι) (b n : EuclideanSpace ℝ ι) =
        ∑ i, ∑ j, (b m : EuclideanSpace ℝ ι) i * (b n : EuclideanSpace ℝ ι) j *
          H (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) := fun m n ↦ by
    have hbm : (b m : EuclideanSpace ℝ ι) =
        ∑ i, (b m : EuclideanSpace ℝ ι) i • EuclideanSpace.single i (1 : ℝ) := by
      conv_lhs => rw [← (EuclideanSpace.basisFun ι ℝ).sum_repr (b m : EuclideanSpace ℝ ι)]
      simp [EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply]
    have hbn : (b n : EuclideanSpace ℝ ι) =
        ∑ j, (b n : EuclideanSpace ℝ ι) j • EuclideanSpace.single j (1 : ℝ) := by
      conv_lhs => rw [← (EuclideanSpace.basisFun ι ℝ).sum_repr (b n : EuclideanSpace ℝ ι)]
      simp [EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply]
    conv_lhs => rw [hbm, hbn]
    simp only [map_sum, map_smul, FunLike.coe_sum, FunLike.coe_smul,
      Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  have hRHS : ∑ m, ∑ n, pullbackMatrix e A m n *
      fderiv ℝ (fderiv ℝ (h ∘ subspaceAffineMap w e)) y
        (EuclideanSpace.single m 1) (EuclideanSpace.single n 1) =
      ∑ m, ∑ n, pullbackMatrix e A m n *
        H (b m : EuclideanSpace ℝ ι) (b n : EuclideanSpace ℝ ι) := by
    refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun n _ ↦ ?_
    rw [fderiv_fderiv_comp_subspaceAffineMap e hh, hb_eq m, hb_eq n]
  rw [hRHS]
  simp_rw [matrix_entry_eq_sum_pullbackMatrix A hA_orth, hH_expand, Finset.sum_mul, Finset.mul_sum]
  calc
    ∑ i, ∑ j, ∑ m, ∑ n, ((b m : EuclideanSpace ℝ ι) i * (b n : EuclideanSpace ℝ ι) j *
        pullbackMatrix e A m n) * H (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)
      = ∑ i, ∑ m, ∑ j, ∑ n, ((b m : EuclideanSpace ℝ ι) i * (b n : EuclideanSpace ℝ ι) j *
          pullbackMatrix e A m n) * H (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) :=
        Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    _ = ∑ m, ∑ i, ∑ j, ∑ n, ((b m : EuclideanSpace ℝ ι) i * (b n : EuclideanSpace ℝ ι) j *
          pullbackMatrix e A m n) * H (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) :=
        Finset.sum_comm
    _ = ∑ m, ∑ i, ∑ n, ∑ j, ((b m : EuclideanSpace ℝ ι) i * (b n : EuclideanSpace ℝ ι) j *
          pullbackMatrix e A m n) * H (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) :=
        Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    _ = ∑ m, ∑ n, ∑ i, ∑ j, ((b m : EuclideanSpace ℝ ι) i * (b n : EuclideanSpace ℝ ι) j *
          pullbackMatrix e A m n) * H (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) :=
        Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    _ = ∑ m, ∑ n, ∑ i, ∑ j, pullbackMatrix e A m n *
          ((b m : EuclideanSpace ℝ ι) i * (b n : EuclideanSpace ℝ ι) j *
            H (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) := by
        refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun n _ ↦
          Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
        ring

private lemma trace_eq_pullbackMatrix_trace {V : Submodule ℝ (EuclideanSpace ℝ ι)}
    (A : Matrix ι ι ℝ) (hA_orth : ∀ u v : EuclideanSpace ℝ ι, u ∈ Vᗮ ∨ v ∈ Vᗮ →
      ⟪u, Matrix.toEuclideanLin A v⟫_ℝ = 0) :
    A.trace = (pullbackMatrix (stdOrthonormalBasis ℝ V).repr.symm A).trace := by
  have htr : A.trace = ∑ i : ι, A i i := rfl
  rw [htr]
  simp_rw [matrix_entry_eq_sum_pullbackMatrix A hA_orth]
  rw [Finset.sum_comm]
  set b := stdOrthonormalBasis ℝ V
  set e := b.repr.symm
  have hswap : ∀ m : Fin (Module.finrank ℝ V),
      (∑ x : ι, ∑ n : Fin (Module.finrank ℝ V),
        (b m : EuclideanSpace ℝ ι) x * (b n : EuclideanSpace ℝ ι) x * pullbackMatrix e A m n) =
      ∑ n : Fin (Module.finrank ℝ V),
        (∑ x : ι, (b m : EuclideanSpace ℝ ι) x * (b n : EuclideanSpace ℝ ι) x) *
          pullbackMatrix e A m n := fun m ↦ by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [Finset.sum_mul]
  simp_rw [hswap]
  have hinner : ∀ m n : Fin (Module.finrank ℝ V),
      (∑ x : ι, (b m : EuclideanSpace ℝ ι) x * (b n : EuclideanSpace ℝ ι) x) =
        if m = n then (1 : ℝ) else 0 := fun m n ↦ by
    have hdot : ∑ x : ι, (b m : EuclideanSpace ℝ ι) x * (b n : EuclideanSpace ℝ ι) x =
        ⟪b m, b n⟫_ℝ := by
      change ∑ x : ι, (b m : EuclideanSpace ℝ ι) x * (b n : EuclideanSpace ℝ ι) x =
        ⟪(b m : EuclideanSpace ℝ ι), (b n : EuclideanSpace ℝ ι)⟫_ℝ
      rw [EuclideanSpace.inner_eq_star_dotProduct]
      simp [dotProduct, mul_comm]
    rw [hdot]
    rcases eq_or_ne m n with rfl | hmn
    · simp
    · simp [hmn]
  simp only [hinner, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  rfl

end SubspacePullback

/-! ### 4. Subspace weak and strong maximum principles -/

section SubspaceMaximumPrinciple

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Subspace weak maximum principle (attainment on the relative frontier).** Let
`V : Submodule ℝ (EuclideanSpace ℝ ι)` be nontrivial (`V ≠ ⊥`), `w : EuclideanSpace ℝ ι`, and
`W ⊆ {x | x - w ∈ V}` be nonempty and bounded with `affinePreimage w V W` open in `V`. Suppose
`A : EuclideanSpace ℝ ι → Matrix ι ι ℝ` is uniformly elliptic along `V` on `W` and annihilates
`Vᗮ` (`u ∈ Vᗮ ∨ v ∈ Vᗮ → ⟪u, Matrix.toEuclideanLin (A x) v⟫_ℝ = 0`), and `h` is continuous on
`closure W`, `C²` at each point of `W`, and satisfies `0 ≤ ∑ᵢⱼ Aᵢⱼ(x) ∂ᵢ∂ⱼh(x)` on `W`. Then `h`
attains its maximum over `closure W` at some point of `closure W \ W`. -/
theorem exists_isMaxOn_frontier_subspace
    {V : Submodule ℝ (EuclideanSpace ℝ ι)} {w : EuclideanSpace ℝ ι}
    {W : Set (EuclideanSpace ℝ ι)} (hV : V ≠ ⊥) (hWne : W.Nonempty)
    (hWb : Bornology.IsBounded W) (hWV : W ⊆ {x | x - w ∈ V})
    (hU : IsOpen (affinePreimage w V W))
    {A : EuclideanSpace ℝ ι → Matrix ι ι ℝ}
    (hA_ell : ∃ ρ > 0, ∀ x ∈ W, ∀ v ∈ V, ρ * ‖v‖ ^ 2 ≤ (A x).toQuadraticForm' v)
    (hA_orth : ∀ x ∈ W, ∀ u v : EuclideanSpace ℝ ι,
      u ∈ Vᗮ ∨ v ∈ Vᗮ → ⟪u, Matrix.toEuclideanLin (A x) v⟫_ℝ = 0)
    {h : EuclideanSpace ℝ ι → ℝ} (hh_cont : ContinuousOn h (closure W))
    (hh_cd : ∀ x ∈ W, ContDiffAt ℝ 2 h x)
    (h_sub : ∀ x ∈ W, 0 ≤ ∑ i, ∑ j, A x i j * fderiv ℝ (fderiv ℝ h) x
      (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) :
    ∃ y ∈ closure W \ W, IsMaxOn h (closure W) y := by
  have hVNontriv : Nontrivial V := Submodule.nontrivial_iff_ne_bot.mpr hV
  have hfin_pos : 0 < Module.finrank ℝ V := Module.finrank_pos_iff.mpr hVNontriv
  have : Nonempty (Fin (Module.finrank ℝ V)) := Fin.pos_iff_nonempty.mp hfin_pos
  set e := (stdOrthonormalBasis ℝ V).repr.symm
  set Φ := subspaceAffineMap w e
  set U' : Set (EuclideanSpace ℝ (Fin (Module.finrank ℝ V))) := e ⁻¹' affinePreimage w V W
  have hΦ_im : Φ '' U' = W := by
    have heq : Φ '' U' = (fun v : V ↦ w + (v : EuclideanSpace ℝ ι)) '' (e '' U') := by
      ext x; simp [Φ, subspaceAffineMap]
    rw [heq, Set.image_preimage_eq _ e.surjective, image_affinePreimage_eq_of_subset hWV]
  have hΦ_cl : Φ '' closure U' = closure W := by
    rw [← (isClosedEmbedding_subspaceAffineMap w e).closure_image_eq, hΦ_im]
  have hΦ_fr : Φ '' (closure U' \ U') = closure W \ W := by
    rw [Set.image_sdiff (isClosedEmbedding_subspaceAffineMap w e).injective, hΦ_cl, hΦ_im]
  have hU'_open : IsOpen U' := hU.preimage e.continuous
  have hU'_bdd : Bornology.IsBounded U' := by
    have h1 : Bornology.IsBounded (Φ '' U') := hΦ_im ▸ hWb
    rw [Metric.isBounded_iff] at h1 ⊢
    rcases h1 with ⟨C, hC⟩
    refine ⟨C, fun x hx y hy ↦ ?_⟩
    rw [← (isometry_subspaceAffineMap w e).dist_eq]
    exact hC (mem_image_of_mem Φ hx) (mem_image_of_mem Φ hy)
  have hU'_ne : U'.Nonempty := by
    rw [← image_nonempty (f := Φ), hΦ_im]
    exact hWne
  have hΦ_mem : ∀ y ∈ U', Φ y ∈ W := fun y hy ↦ by
    rw [← hΦ_im]
    exact mem_image_of_mem Φ hy
  obtain ⟨ρ, hρ, hA⟩ := hA_ell
  have ha_ell : ∃ ρ' > 0, ∀ y ∈ U', ∀ ξ : EuclideanSpace ℝ (Fin (Module.finrank ℝ V)),
      ρ' * ‖ξ‖ ^ 2 ≤ (pullbackMatrix e (A (Φ y))).toQuadraticForm' ξ := by
    refine ⟨ρ, hρ, fun y hy ξ ↦ ?_⟩
    rw [pullbackMatrix_toQuadraticForm']
    have hnorm : ‖(e ξ : EuclideanSpace ℝ ι)‖ = ‖ξ‖ := e.norm_map ξ
    rw [← hnorm]
    exact hA (Φ y) (hΦ_mem y hy) (e ξ : EuclideanSpace ℝ ι) (e ξ).2
  have hg_cont : ContinuousOn (h ∘ Φ) (closure U') :=
    hh_cont.comp (isometry_subspaceAffineMap w e).continuous.continuousOn fun y hy ↦ by
      rw [← hΦ_cl]; exact mem_image_of_mem Φ hy
  have hg_cd : ∀ y ∈ U', ContDiffAt ℝ 2 (h ∘ Φ) y := fun y hy ↦
    (hh_cd (Φ y) (hΦ_mem y hy)).comp y (contDiff_subspaceAffineMap w e).contDiffAt
  have hg_sub : ∀ y ∈ U', 0 ≤ ∑ m, ∑ n, pullbackMatrix e (A (Φ y)) m n *
      fderiv ℝ (fderiv ℝ (h ∘ Φ)) y (EuclideanSpace.single m 1) (EuclideanSpace.single n 1) := by
    intro y hy
    have hxy := hΦ_mem y hy
    rw [← sum_mul_fderiv_fderiv_eq_pullback (hA_orth (Φ y) hxy) (hh_cd (Φ y) hxy)]
    exact h_sub (Φ y) hxy
  obtain ⟨y₀, hy₀_fr, hy₀_max⟩ :=
    exists_isMaxOn_frontier_open hU'_open hU'_bdd hU'_ne ha_ell hg_cont hg_cd hg_sub
  refine ⟨Φ y₀, ?_, ?_⟩
  · rw [← hΦ_fr]; exact mem_image_of_mem Φ hy₀_fr
  · intro x hx
    rw [← hΦ_cl] at hx
    rcases hx with ⟨y, hy, rfl⟩
    exact hy₀_max hy

/-- **Subspace weak maximum principle (pointwise frontier dominance).** For every `x ∈ closure W`,
there exists `y ∈ closure W \ W` such that `h x ≤ h y`. -/
theorem exists_le_frontier_subspace
    {V : Submodule ℝ (EuclideanSpace ℝ ι)} {w : EuclideanSpace ℝ ι}
    {W : Set (EuclideanSpace ℝ ι)} (hV : V ≠ ⊥)
    (hWb : Bornology.IsBounded W) (hWV : W ⊆ {x | x - w ∈ V})
    (hU : IsOpen (affinePreimage w V W))
    {A : EuclideanSpace ℝ ι → Matrix ι ι ℝ}
    (hA_ell : ∃ ρ > 0, ∀ x ∈ W, ∀ v ∈ V, ρ * ‖v‖ ^ 2 ≤ (A x).toQuadraticForm' v)
    (hA_orth : ∀ x ∈ W, ∀ u v : EuclideanSpace ℝ ι,
      u ∈ Vᗮ ∨ v ∈ Vᗮ → ⟪u, Matrix.toEuclideanLin (A x) v⟫_ℝ = 0)
    {h : EuclideanSpace ℝ ι → ℝ} (hh_cont : ContinuousOn h (closure W))
    (hh_cd : ∀ x ∈ W, ContDiffAt ℝ 2 h x)
    (h_sub : ∀ x ∈ W, 0 ≤ ∑ i, ∑ j, A x i j * fderiv ℝ (fderiv ℝ h) x
      (EuclideanSpace.single i 1) (EuclideanSpace.single j 1))
    {x : EuclideanSpace ℝ ι} (hx : x ∈ closure W) :
    ∃ y ∈ closure W \ W, h x ≤ h y := by
  have hWne : W.Nonempty := closure_nonempty_iff.mp ⟨x, hx⟩
  obtain ⟨y, hy_fr, hy_max⟩ :=
    exists_isMaxOn_frontier_subspace hV hWne hWb hWV hU hA_ell hA_orth hh_cont hh_cd h_sub
  exact ⟨y, hy_fr, hy_max hx⟩

/-- **Subspace weak maximum principle (`sSup` bound).** Under the hypotheses of
`exists_isMaxOn_frontier_subspace`, `h x ≤ sSup (h '' (closure W \ W))` for every
`x ∈ closure W`. -/
theorem le_of_sum_mul_fderiv_fderiv_le_frontier_subspace
    {V : Submodule ℝ (EuclideanSpace ℝ ι)} {w : EuclideanSpace ℝ ι}
    {W : Set (EuclideanSpace ℝ ι)} (hV : V ≠ ⊥)
    (hWb : Bornology.IsBounded W) (hWV : W ⊆ {x | x - w ∈ V})
    (hU : IsOpen (affinePreimage w V W))
    {A : EuclideanSpace ℝ ι → Matrix ι ι ℝ}
    (hA_ell : ∃ ρ > 0, ∀ x ∈ W, ∀ v ∈ V, ρ * ‖v‖ ^ 2 ≤ (A x).toQuadraticForm' v)
    (hA_orth : ∀ x ∈ W, ∀ u v : EuclideanSpace ℝ ι,
      u ∈ Vᗮ ∨ v ∈ Vᗮ → ⟪u, Matrix.toEuclideanLin (A x) v⟫_ℝ = 0)
    {h : EuclideanSpace ℝ ι → ℝ} (hh_cont : ContinuousOn h (closure W))
    (hh_cd : ∀ x ∈ W, ContDiffAt ℝ 2 h x)
    (h_sub : ∀ x ∈ W, 0 ≤ ∑ i, ∑ j, A x i j * fderiv ℝ (fderiv ℝ h) x
      (EuclideanSpace.single i 1) (EuclideanSpace.single j 1))
    {x : EuclideanSpace ℝ ι} (hx : x ∈ closure W) :
    h x ≤ sSup (h '' (closure W \ W)) := by
  obtain ⟨y, hy_fr, hxy⟩ :=
    exists_le_frontier_subspace hV hWb hWV hU hA_ell hA_orth hh_cont hh_cd h_sub hx
  have hFr_comp : IsCompact (closure W \ W) :=
    isCompact_frontier_of_isBounded_of_isOpen_affinePreimage hWb hWV hU
  have hbdd_img : BddAbove (h '' (closure W \ W)) :=
    (hFr_comp.image_of_continuousOn (hh_cont.mono sdiff_subset)).bddAbove
  exact hxy.trans (le_csSup hbdd_img ⟨y, hy_fr, rfl⟩)

/-- **Subspace weak maximum principle (supremum equality).** The supremum of `h` over `closure W`
equals its supremum over `closure W \ W`. -/
theorem sSup_closure_eq_sSup_frontier_subspace
    {V : Submodule ℝ (EuclideanSpace ℝ ι)} {w : EuclideanSpace ℝ ι}
    {W : Set (EuclideanSpace ℝ ι)} (hV : V ≠ ⊥)
    (hWb : Bornology.IsBounded W) (hWV : W ⊆ {x | x - w ∈ V})
    (hU : IsOpen (affinePreimage w V W))
    {A : EuclideanSpace ℝ ι → Matrix ι ι ℝ}
    (hA_ell : ∃ ρ > 0, ∀ x ∈ W, ∀ v ∈ V, ρ * ‖v‖ ^ 2 ≤ (A x).toQuadraticForm' v)
    (hA_orth : ∀ x ∈ W, ∀ u v : EuclideanSpace ℝ ι,
      u ∈ Vᗮ ∨ v ∈ Vᗮ → ⟪u, Matrix.toEuclideanLin (A x) v⟫_ℝ = 0)
    {h : EuclideanSpace ℝ ι → ℝ} (hh_cont : ContinuousOn h (closure W))
    (hh_cd : ∀ x ∈ W, ContDiffAt ℝ 2 h x)
    (h_sub : ∀ x ∈ W, 0 ≤ ∑ i, ∑ j, A x i j * fderiv ℝ (fderiv ℝ h) x
      (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) :
    sSup (h '' closure W) = sSup (h '' (closure W \ W)) := by
  rcases W.eq_empty_or_nonempty with rfl | hWne
  · simp
  obtain ⟨y, hy_fr, _⟩ :=
    exists_isMaxOn_frontier_subspace hV hWne hWb hWV hU hA_ell hA_orth hh_cont hh_cd h_sub
  have hK_bdd : BddAbove (h '' closure W) :=
    (hWb.isCompact_closure.image_of_continuousOn hh_cont).bddAbove
  refine le_antisymm ?_ (csSup_le_csSup hK_bdd ⟨h y, ⟨y, hy_fr, rfl⟩⟩ (image_mono sdiff_subset))
  refine csSup_le ⟨h y, ⟨y, hy_fr.1, rfl⟩⟩ ?_
  rintro _ ⟨x, hx, rfl⟩
  exact le_of_sum_mul_fderiv_fderiv_le_frontier_subspace
    hV hWb hWV hU hA_ell hA_orth hh_cont hh_cd h_sub hx

/-- **Subspace strong maximum principle (relative interior constancy).** Let
`V : Submodule ℝ (EuclideanSpace ℝ ι)`, `w : EuclideanSpace ℝ ι`, and `W ⊆ {x | x - w ∈ V}` be
preconnected with `affinePreimage w V W` open in `V`. Suppose `A` is uniformly elliptic along `V`
on `W`, has locally bounded trace along `W`, and annihilates `Vᗮ`. If `h` is `C²` on `W`,
satisfies `0 ≤ ∑ᵢⱼ Aᵢⱼ(x) ∂ᵢ∂ⱼh(x)` on `W`, and attains its maximum over `W` at a point `p ∈ W`,
then `h` is constant on `W`. -/
theorem eqOn_const_within_of_isMaxOn_subspace
    {V : Submodule ℝ (EuclideanSpace ℝ ι)} {w : EuclideanSpace ℝ ι}
    {W : Set (EuclideanSpace ℝ ι)} (hWV : W ⊆ {x | x - w ∈ V})
    (hU : IsOpen (affinePreimage w V W)) (hWconn : IsPreconnected W)
    {p : EuclideanSpace ℝ ι} (hp : p ∈ W)
    {A : EuclideanSpace ℝ ι → Matrix ι ι ℝ}
    (hA_ell : ∃ ρ > 0, ∀ x ∈ W, ∀ v ∈ V, ρ * ‖v‖ ^ 2 ≤ (A x).toQuadraticForm' v)
    (hA_tr : ∀ x ∈ W, (𝓝[W] x).IsBoundedUnder (· ≤ ·) fun z ↦ (A z).trace)
    (hA_orth : ∀ x ∈ W, ∀ u v : EuclideanSpace ℝ ι,
      u ∈ Vᗮ ∨ v ∈ Vᗮ → ⟪u, Matrix.toEuclideanLin (A x) v⟫_ℝ = 0)
    {h : EuclideanSpace ℝ ι → ℝ} (hh_cd : ∀ x ∈ W, ContDiffAt ℝ 2 h x)
    (h_sub : ∀ x ∈ W, 0 ≤ ∑ i, ∑ j, A x i j * fderiv ℝ (fderiv ℝ h) x
      (EuclideanSpace.single i 1) (EuclideanSpace.single j 1))
    (hmax : IsMaxOn h W p) :
    EqOn h (Function.const _ (h p)) W := by
  set e := (stdOrthonormalBasis ℝ V).repr.symm
  set Φ := subspaceAffineMap w e
  set U' : Set (EuclideanSpace ℝ (Fin (Module.finrank ℝ V))) := e ⁻¹' affinePreimage w V W
  have hΦ_im : Φ '' U' = W := by
    have heq : Φ '' U' = (fun v : V ↦ w + (v : EuclideanSpace ℝ ι)) '' (e '' U') := by
      ext x; simp [Φ, subspaceAffineMap]
    rw [heq, Set.image_preimage_eq _ e.surjective, image_affinePreimage_eq_of_subset hWV]
  have hU'_open : IsOpen U' := hU.preimage e.continuous
  have hU'_conn : IsPreconnected U' :=
    (isClosedEmbedding_subspaceAffineMap w e).isInducing.isPreconnected_image.mp
      (hΦ_im ▸ hWconn)
  set p' : EuclideanSpace ℝ (Fin (Module.finrank ℝ V)) := e.symm ⟨p - w, hWV hp⟩
  have hΦp' : Φ p' = p := by simp [Φ, p', subspaceAffineMap]
  have hp' : p' ∈ U' := by
    change w + (e p' : EuclideanSpace ℝ ι) ∈ W
    rw [show w + (e p' : EuclideanSpace ℝ ι) = Φ p' from rfl, hΦp']
    exact hp
  have hΦ_mem : ∀ y ∈ U', Φ y ∈ W := fun y hy ↦ by
    rw [← hΦ_im]; exact mem_image_of_mem Φ hy
  obtain ⟨ρ, hρ, hA⟩ := hA_ell
  have ha_ell : ∀ y ∈ U', ∃ lam > 0, ∀ᶠ z in 𝓝 y,
      ∀ ξ : EuclideanSpace ℝ (Fin (Module.finrank ℝ V)),
        lam * ‖ξ‖ ^ 2 ≤ (pullbackMatrix e (A (Φ z))).toQuadraticForm' ξ := by
    refine fun y hy ↦ ⟨ρ, hρ, eventually_of_mem (hU'_open.mem_nhds hy) fun z hz ξ ↦ ?_⟩
    rw [pullbackMatrix_toQuadraticForm']
    have hnorm : ‖(e ξ : EuclideanSpace ℝ ι)‖ = ‖ξ‖ := e.norm_map ξ
    rw [← hnorm]
    exact hA (Φ z) (hΦ_mem z hz) (e ξ : EuclideanSpace ℝ ι) (e ξ).2
  have ha_tr : ∀ y ∈ U', (𝓝 y).IsBoundedUnder (· ≤ ·)
      fun z ↦ (pullbackMatrix e (A (Φ z))).trace := by
    intro y hy
    obtain ⟨Λ, hΛ⟩ := hA_tr (Φ y) (hΦ_mem y hy)
    have htend : Tendsto Φ (𝓝 y) (𝓝[W] (Φ y)) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within Φ
        (isometry_subspaceAffineMap w e).continuous.continuousAt
        (eventually_of_mem (hU'_open.mem_nhds hy) hΦ_mem)
    refine ⟨Λ, eventually_map.mpr ?_⟩
    filter_upwards [htend.eventually (eventually_map.mp hΛ),
      eventually_of_mem (hU'_open.mem_nhds hy) hΦ_mem] with z hzΛ hzW
    rw [← trace_eq_pullbackMatrix_trace (A (Φ z)) (hA_orth (Φ z) hzW)]
    exact hzΛ
  have hg_cd : ∀ y ∈ U', ContDiffAt ℝ 2 (h ∘ Φ) y := fun y hy ↦
    (hh_cd (Φ y) (hΦ_mem y hy)).comp y (contDiff_subspaceAffineMap w e).contDiffAt
  have hg_sub : ∀ y ∈ U', 0 ≤ ∑ m, ∑ n, pullbackMatrix e (A (Φ y)) m n *
      fderiv ℝ (fderiv ℝ (h ∘ Φ)) y (EuclideanSpace.single m 1) (EuclideanSpace.single n 1) +
      fderiv ℝ (h ∘ Φ) y 0 := by
    intro y hy
    have hxy := hΦ_mem y hy
    simp only [ContinuousLinearMap.map_zero, add_zero]
    rw [← sum_mul_fderiv_fderiv_eq_pullback (hA_orth (Φ y) hxy) (hh_cd (Φ y) hxy)]
    exact h_sub (Φ y) hxy
  have hg_max : IsMaxOn (h ∘ Φ) U' p' := fun y hy ↦ by
    change h (Φ y) ≤ h (Φ p')
    rw [hΦp']
    exact hmax (hΦ_mem y hy)
  have hconst := eqOn_const_of_sum_mul_fderiv_fderiv_add_fderiv_nonneg_of_isMaxOn
    (b := 0) hU'_open hp' hU'_conn hg_cd ha_ell ha_tr
    (fun _ _ ↦ by simpa using isBoundedUnder_const) hg_sub hg_max
  intro x hx
  rw [← hΦ_im] at hx
  rcases hx with ⟨y, hy, rfl⟩
  have := hconst hy
  simpa only [Function.comp_apply, Function.const_apply, hΦp'] using this

/-- **Subspace strong maximum principle (closure constancy).** Under the hypotheses of
`eqOn_const_within_of_isMaxOn_subspace` together with `ContinuousOn h (closure W)`, `h` is
constant on `closure W`. -/
theorem eqOn_const_of_isMaxOn_subspace
    {V : Submodule ℝ (EuclideanSpace ℝ ι)} {w : EuclideanSpace ℝ ι}
    {W : Set (EuclideanSpace ℝ ι)} (hWV : W ⊆ {x | x - w ∈ V})
    (hU : IsOpen (affinePreimage w V W)) (hWconn : IsPreconnected W)
    {p : EuclideanSpace ℝ ι} (hp : p ∈ W)
    {A : EuclideanSpace ℝ ι → Matrix ι ι ℝ}
    (hA_ell : ∃ ρ > 0, ∀ x ∈ W, ∀ v ∈ V, ρ * ‖v‖ ^ 2 ≤ (A x).toQuadraticForm' v)
    (hA_tr : ∀ x ∈ W, (𝓝[W] x).IsBoundedUnder (· ≤ ·) fun z ↦ (A z).trace)
    (hA_orth : ∀ x ∈ W, ∀ u v : EuclideanSpace ℝ ι,
      u ∈ Vᗮ ∨ v ∈ Vᗮ → ⟪u, Matrix.toEuclideanLin (A x) v⟫_ℝ = 0)
    {h : EuclideanSpace ℝ ι → ℝ} (hh_cont : ContinuousOn h (closure W))
    (hh_cd : ∀ x ∈ W, ContDiffAt ℝ 2 h x)
    (h_sub : ∀ x ∈ W, 0 ≤ ∑ i, ∑ j, A x i j * fderiv ℝ (fderiv ℝ h) x
      (EuclideanSpace.single i 1) (EuclideanSpace.single j 1))
    (hmax : IsMaxOn h W p) :
    EqOn h (Function.const _ (h p)) (closure W) :=
  (eqOn_const_within_of_isMaxOn_subspace hWV hU hWconn hp hA_ell hA_tr hA_orth hh_cd h_sub
    hmax).of_subset_closure hh_cont continuousOn_const subset_closure subset_rfl

end SubspaceMaximumPrinciple

/-! ### 5. Non-vacuity and sharpness witnesses -/

section Witnesses

private lemma rankOne_toQuadraticForm' {ι : Type*} [Fintype ι] [DecidableEq ι]
    (v₀ ξ : EuclideanSpace ℝ ι) :
    (Matrix.of fun i j : ι ↦ v₀ i * v₀ j).toQuadraticForm' ξ = ⟪v₀, ξ⟫_ℝ ^ 2 := by
  rw [Matrix.toQuadraticForm'_apply, EuclideanSpace.inner_eq_star_dotProduct]
  simp only [dotProduct, Matrix.mulVec, Matrix.of_apply, star_trivial, Finset.mul_sum]
  rw [sq, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring

private lemma inner_toEuclideanLin_rankOne {ι : Type*} [Fintype ι] [DecidableEq ι]
    (v₀ u v : EuclideanSpace ℝ ι) :
    ⟪u, Matrix.toEuclideanLin (Matrix.of fun i j : ι ↦ v₀ i * v₀ j) v⟫_ℝ =
      ⟪u, v₀⟫_ℝ * ⟪v₀, v⟫_ℝ := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct,
    EuclideanSpace.inner_eq_star_dotProduct, Matrix.toLpLin_apply]
  simp only [dotProduct, Matrix.mulVec, Matrix.of_apply, star_trivial, Finset.sum_mul,
    Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- **Line-segment subspace witness in `ℝ²`.** On `V = span {(1, -1)} ⊆ ℝ²` with the degenerate
rank-one diffusion matrix `A = (e₀ - e₁)(e₀ - e₁)ᵀ` and open segment
`W = {t (1, -1) | t ∈ (-1, 1)}`:
* `V ≠ ⊥`, `W` is nonempty, bounded, preconnected, and relatively open in `V`, and `A` is
  uniformly elliptic along `V` (with constant `ρ = 2`), has bounded trace `2`, and annihilates `Vᗮ`;
* the strictly subharmonic function `h₁(x) = (x₀ - x₁)²` attains its closure supremum `4` on the
  relative frontier `closure W \ W = {(-1, 1), (1, -1)}`;
* the non-constant ambient function `h₂(x) = -(x₀ + x₁)²` solves `∑ᵢⱼ Aᵢⱼ ∂ᵢ∂ⱼh₂ = 0`, attains
  its maximum `0` at `0 ∈ W`, and is forced to vanish identically on `closure W`. -/
theorem subspace_maximum_principle_line_segment_witness :
    let v₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1 - EuclideanSpace.single 1 1
    let V : Submodule ℝ (EuclideanSpace ℝ (Fin 2)) := Submodule.span ℝ {v₀}
    let W : Set (EuclideanSpace ℝ (Fin 2)) := (fun t : ℝ ↦ t • v₀) '' Ioo (-1 : ℝ) 1
    let A : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ :=
      fun _ ↦ Matrix.of fun i j ↦ v₀ i * v₀ j
    let h₁ : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ (x 0 - x 1) ^ 2
    let h₂ : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ -(x 0 + x 1) ^ 2
    (V ≠ ⊥ ∧ W.Nonempty ∧ Bornology.IsBounded W ∧ W ⊆ {x | x - 0 ∈ V} ∧
      IsOpen (affinePreimage 0 V W) ∧ IsPreconnected W ∧
      (∃ ρ > 0, ∀ x ∈ W, ∀ v ∈ V, ρ * ‖v‖ ^ 2 ≤ (A x).toQuadraticForm' v) ∧
      (∀ x ∈ W, ∀ u v : EuclideanSpace ℝ (Fin 2),
        u ∈ Vᗮ ∨ v ∈ Vᗮ → ⟪u, Matrix.toEuclideanLin (A x) v⟫_ℝ = 0)) ∧
    (∀ x ∈ closure W, h₁ x ≤ sSup (h₁ '' (closure W \ W))) ∧
    sSup (h₁ '' closure W) = 4 ∧
    EqOn h₂ (Function.const _ (h₂ 0)) (closure W) := by
  intro v₀ V W A h₁ h₂
  have hv₀0 : v₀ 0 = 1 := by simp [v₀]
  have hv₀1 : v₀ 1 = -1 := by simp [v₀]
  have hv₀_ne : v₀ ≠ 0 := fun h ↦ by
    have := congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) h
    simp [hv₀0] at this
  have hv₀_inner : ⟪v₀, v₀⟫_ℝ = 2 := by
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp [dotProduct, Fin.sum_univ_two, hv₀0, hv₀1]
    norm_num
  have hv₀_sq : ‖v₀‖ ^ 2 = 2 := by
    rw [← real_inner_self_eq_norm_sq, hv₀_inner]
  have hV : V ≠ ⊥ := by
    rw [ne_eq, Submodule.span_singleton_eq_bot]
    exact hv₀_ne
  have hWne : W.Nonempty := ⟨0, 0, ⟨by norm_num, by norm_num⟩, zero_smul ℝ v₀⟩
  have hWb : Bornology.IsBounded W := by
    refine isBounded_iff_forall_norm_le.mpr ⟨2, ?_⟩
    rintro _ ⟨t, ht, rfl⟩
    rw [norm_smul, Real.norm_eq_abs]
    have hnorm2 : ‖v₀‖ ≤ 2 := by nlinarith [hv₀_sq, norm_nonneg v₀]
    have ht1 : |t| ≤ 1 := abs_le.mpr ⟨ht.1.le, ht.2.le⟩
    nlinarith [abs_nonneg t, norm_nonneg v₀]
  have hWV : W ⊆ {x | x - 0 ∈ V} := by
    rintro _ ⟨t, _, rfl⟩
    change t • v₀ - 0 ∈ V
    rw [sub_zero]
    exact Submodule.smul_mem V t (Submodule.subset_span (mem_singleton v₀))
  have hU_eq : affinePreimage 0 V W =
      {v : V | ⟪v₀, (v : EuclideanSpace ℝ (Fin 2))⟫_ℝ / 2 ∈ Ioo (-1 : ℝ) 1} := by
    ext v
    simp only [mem_affinePreimage, zero_add, mem_ofPred_eq]
    constructor
    · rintro ⟨t, ht, htv⟩
      have h1 : ⟪v₀, (v : EuclideanSpace ℝ (Fin 2))⟫_ℝ = 2 * t := by
        rw [← htv, real_inner_smul_right, hv₀_inner]
        ring
      rwa [h1, mul_div_cancel_left₀ t (by norm_num)]
    · intro hv
      obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp v.2
      have h1 : ⟪v₀, (v : EuclideanSpace ℝ (Fin 2))⟫_ℝ = 2 * c := by
        rw [← hc, real_inner_smul_right, hv₀_inner]
        ring
      rw [h1, mul_div_cancel_left₀ c (by norm_num)] at hv
      exact ⟨c, hv, hc⟩
  have hU : IsOpen (affinePreimage 0 V W) := by
    rw [hU_eq]
    refine isOpen_Ioo.preimage ?_
    exact ((innerSL ℝ v₀).continuous.comp continuous_subtype_val).div_const 2
  have hWconn : IsPreconnected W :=
    isPreconnected_Ioo.image _ ((continuous_id.smul continuous_const).continuousOn)
  have hA_ell : ∃ ρ > 0, ∀ x ∈ W, ∀ v ∈ V, ρ * ‖v‖ ^ 2 ≤ (A x).toQuadraticForm' v := by
    refine ⟨2, by norm_num, fun _ _ v hv ↦ ?_⟩
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hv
    rw [← hc, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, hv₀_sq]
    have hqf := rankOne_toQuadraticForm' v₀ (c • v₀)
    have hAeq : (A 0).toQuadraticForm' (c • v₀) = ⟪v₀, c • v₀⟫_ℝ ^ 2 := hqf
    change 2 * (c ^ 2 * 2) ≤ (A 0).toQuadraticForm' (c • v₀)
    rw [hAeq, real_inner_smul_right, hv₀_inner]
    linarith [sq_nonneg c]
  have hA_orth : ∀ x ∈ W, ∀ u v : EuclideanSpace ℝ (Fin 2),
      u ∈ Vᗮ ∨ v ∈ Vᗮ → ⟪u, Matrix.toEuclideanLin (A x) v⟫_ℝ = 0 := by
    intro _ _ u v huv
    change ⟪u, Matrix.toEuclideanLin (Matrix.of fun i j : Fin 2 ↦ v₀ i * v₀ j) v⟫_ℝ = 0
    rw [inner_toEuclideanLin_rankOne]
    have hdV : v₀ ∈ V := Submodule.subset_span (mem_singleton v₀)
    rcases huv with hu | hv
    · rw [real_inner_comm, hu v₀ hdV, zero_mul]
    · rw [hv v₀ hdV, mul_zero]
  -- Compute `h₁` derivatives: `h₁(x) = (x₀ - x₁)²` is `C²` with `∑ᵢⱼ Aᵢⱼ ∂ᵢ∂ⱼh₁ = 8 ≥ 0`.
  let dDiff : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
    EuclideanSpace.proj (0 : Fin 2) - EuclideanSpace.proj (1 : Fin 2)
  have hh₁_eq : h₁ = fun x ↦ (dDiff x) ^ 2 := by
    ext x; simp [h₁, dDiff]
  have hh₁_cd : ContDiff ℝ 2 h₁ := by
    rw [hh₁_eq]; exact dDiff.contDiff.pow 2
  have hh₁_fd : ∀ x, fderiv ℝ h₁ x = (2 * dDiff x) • dDiff := fun x ↦ by
    have h1 : HasFDerivAt (fun y ↦ dDiff y ^ 2) ((2 * dDiff x) • dDiff) x := by
      convert (dDiff.hasFDerivAt (x := x)).pow 2 using 1
      ext y
      simp only [smul_apply, smul_eq_mul]
      ring
    exact (hh₁_eq ▸ h1).fderiv
  have hh₁_fderiv2 : ∀ x u v, fderiv ℝ (fderiv ℝ h₁) x u v = 2 * dDiff u * dDiff v := by
    intro x u v
    have h1 : HasFDerivAt (fun y ↦ (2 * dDiff y) • dDiff)
        ((2 • dDiff).smulRight dDiff) x := by
      convert ((dDiff.hasFDerivAt (x := x)).const_mul 2).smul_const dDiff using 1
      ext y z
      simp only [ContinuousLinearMap.smulRight_apply, smul_apply, smul_eq_mul]
      norm_num
    rw [funext hh₁_fd, h1.fderiv]
    simp only [ContinuousLinearMap.smulRight_apply, smul_apply, smul_eq_mul]
    ring
  have hh₁_sub : ∀ x ∈ W, 0 ≤ ∑ i, ∑ j, A x i j * fderiv ℝ (fderiv ℝ h₁) x
      (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) := by
    intro x _
    simp only [hh₁_fderiv2, Fin.sum_univ_two, A, Matrix.of_apply, hv₀0, hv₀1, dDiff,
      sub_apply, PiLp.proj_apply, PiLp.single_apply]
    norm_num
  -- Compute `h₂` derivatives: `h₂(x) = -(x₀ + x₁)²` is `C²` with `∑ᵢⱼ Aᵢⱼ ∂ᵢ∂ⱼh₂ = 0`.
  let dSum : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
    EuclideanSpace.proj (0 : Fin 2) + EuclideanSpace.proj (1 : Fin 2)
  have hh₂_eq : h₂ = fun x ↦ -(dSum x ^ 2) := by
    ext x; simp [h₂, dSum]
  have hh₂_cd : ContDiff ℝ 2 h₂ := by
    rw [hh₂_eq]; exact (dSum.contDiff.pow 2).neg
  have hh₂_fd : ∀ x, fderiv ℝ h₂ x = (-(2 * dSum x)) • dSum := fun x ↦ by
    have h1 : HasFDerivAt (fun y ↦ -(dSum y ^ 2)) (-(2 * dSum x) • dSum) x := by
      convert ((dSum.hasFDerivAt (x := x)).pow 2).neg using 1
      ext y
      simp only [neg_apply, smul_apply, smul_eq_mul]
      ring
    exact (hh₂_eq ▸ h1).fderiv
  have hh₂_fderiv2 : ∀ x u v, fderiv ℝ (fderiv ℝ h₂) x u v = -2 * dSum u * dSum v := by
    intro x u v
    have h1 : HasFDerivAt (fun y ↦ (-(2 * dSum y)) • dSum)
        (((-2 : ℝ) • dSum).smulRight dSum) x := by
      convert (((dSum.hasFDerivAt (x := x)).const_mul 2).neg).smul_const dSum using 1
      ext y z
      simp only [ContinuousLinearMap.smulRight_apply, neg_apply, smul_apply, smul_eq_mul]
      norm_num
    rw [funext hh₂_fd, h1.fderiv]
    simp only [ContinuousLinearMap.smulRight_apply, smul_apply, smul_eq_mul]
  have hh₂_sub : ∀ x ∈ W, 0 ≤ ∑ i, ∑ j, A x i j * fderiv ℝ (fderiv ℝ h₂) x
      (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) := by
    intro x _
    simp only [hh₂_fderiv2, Fin.sum_univ_two, A, Matrix.of_apply, hv₀0, hv₀1, dSum,
      add_apply, PiLp.proj_apply, PiLp.single_apply]
    norm_num
  refine ⟨⟨hV, hWne, hWb, hWV, hU, hWconn, hA_ell, hA_orth⟩, ?_, ?_, ?_⟩
  · exact fun x hx ↦ le_of_sum_mul_fderiv_fderiv_le_frontier_subspace hV hWb hWV hU hA_ell hA_orth
      hh₁_cd.continuous.continuousOn (fun _ _ ↦ hh₁_cd.contDiffAt) hh₁_sub hx
  · have hsup_ub : sSup (h₁ '' closure W) ≤ 4 := by
      have h1 : ∀ y ∈ closure W, h₁ y ≤ 4 := by
        have hsub : W ⊆ {y : EuclideanSpace ℝ (Fin 2) | h₁ y ≤ 4} := by
          rintro _ ⟨t, ht, rfl⟩
          have ht1 : t ^ 2 ≤ 1 := by nlinarith [ht.1, ht.2]
          have hval : h₁ (t • v₀) = 4 * t ^ 2 := by
            simp only [h₁, PiLp.smul_apply, smul_eq_mul, hv₀0, hv₀1]
            ring
          dsimp only [mem_ofPred_eq]
          rw [hval]
          linarith
        have hclosed : IsClosed {y : EuclideanSpace ℝ (Fin 2) | h₁ y ≤ 4} :=
          isClosed_Iic.preimage hh₁_cd.continuous
        exact fun y hy ↦ closure_minimal hsub hclosed hy
      have h0cl : (0 : EuclideanSpace ℝ (Fin 2)) ∈ closure W :=
        subset_closure ⟨0, ⟨by norm_num, by norm_num⟩, zero_smul ℝ v₀⟩
      refine csSup_le ⟨h₁ 0, ⟨0, h0cl, rfl⟩⟩ ?_
      rintro _ ⟨y, hy, rfl⟩
      exact h1 y hy
    have hsup_lb : 4 ≤ sSup (h₁ '' closure W) := by
      have hmem : v₀ ∈ closure W := by
        have htend : Tendsto (fun t : ℝ ↦ t • v₀) (𝓝[<] 1) (𝓝 ((1 : ℝ) • v₀)) :=
          (continuous_id.smul continuous_const).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
        rw [one_smul] at htend
        refine mem_closure_of_tendsto htend ?_
        filter_upwards [Ioo_mem_nhdsLT (by norm_num : (-1 : ℝ) < 1)] with t ht
        exact ⟨t, ht, rfl⟩
      have hval : h₁ v₀ = 4 := by
        simp only [h₁, hv₀0, hv₀1]
        norm_num
      have hbdd : BddAbove (h₁ '' closure W) :=
        (hWb.isCompact_closure.image_of_continuousOn hh₁_cd.continuous.continuousOn).bddAbove
      exact hval ▸ le_csSup hbdd ⟨v₀, hmem, rfl⟩
    exact le_antisymm hsup_ub hsup_lb
  · have hp : (0 : EuclideanSpace ℝ (Fin 2)) ∈ W :=
      ⟨0, ⟨by norm_num, by norm_num⟩, zero_smul ℝ v₀⟩
    have hmax : IsMaxOn h₂ W 0 := by
      intro x _
      simp only [h₂, PiLp.zero_apply, add_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
        zero_pow, neg_zero]
      exact neg_nonpos.mpr (sq_nonneg _)
    have hA_tr : ∀ x ∈ W, (𝓝[W] x).IsBoundedUnder (· ≤ ·) fun z ↦ (A z).trace :=
      fun _ _ ↦ ⟨2, eventually_nhdsWithin_of_forall fun _ _ ↦ by
        simp only [A, Matrix.trace, Matrix.diag_apply, Matrix.of_apply, Fin.sum_univ_two,
          hv₀0, hv₀1]
        norm_num⟩
    exact eqOn_const_of_isMaxOn_subspace hWV hU hWconn hp hA_ell hA_tr hA_orth
      hh₂_cd.continuous.continuousOn (fun _ _ ↦ hh₂_cd.contDiffAt) hh₂_sub hmax

/-- **Disconnectedness sharpness counterexample.** On `W = (-2, -1) ∪ (1, 2)` in `ℝ¹` with
`A = 1`, the locally constant function `h(x) = 0` on `(-2, -1)` and `h(x) = 1` on `(1, 2)`
satisfies every hypothesis of the strong maximum principle except `IsPreconnected W`, attains its
global maximum `1` at `p = 3/2 ∈ W`, and is non-constant on `W` (and on `closure W`). -/
theorem strong_maximum_principle_disconnected_counterexample :
    let V : Submodule ℝ (EuclideanSpace ℝ (Fin 1)) := ⊤
    let W : Set (EuclideanSpace ℝ (Fin 1)) :=
      {x | x 0 ∈ Ioo (-2 : ℝ) (-1) ∪ Ioo 1 2}
    let A : EuclideanSpace ℝ (Fin 1) → Matrix (Fin 1) (Fin 1) ℝ := fun _ ↦ 1
    let h : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦ if x 0 < 0 then 0 else 1
    let p : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 (3 / 2 : ℝ)
    (W ⊆ {x | x - 0 ∈ V} ∧ IsOpen (affinePreimage 0 V W) ∧ p ∈ W ∧
      (∃ ρ > 0, ∀ x ∈ W, ∀ v ∈ V, ρ * ‖v‖ ^ 2 ≤ (A x).toQuadraticForm' v) ∧
      (∀ x ∈ W, (𝓝[W] x).IsBoundedUnder (· ≤ ·) fun z ↦ (A z).trace) ∧
      (∀ x ∈ W, ∀ u v : EuclideanSpace ℝ (Fin 1),
        u ∈ Vᗮ ∨ v ∈ Vᗮ → ⟪u, Matrix.toEuclideanLin (A x) v⟫_ℝ = 0) ∧
      ContinuousOn h (closure W) ∧ (∀ x ∈ W, ContDiffAt ℝ 2 h x) ∧
      (∀ x ∈ W, 0 ≤ ∑ i, ∑ j, A x i j * fderiv ℝ (fderiv ℝ h) x
        (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) ∧
      IsMaxOn h W p) ∧
    ¬ EqOn h (Function.const _ (h p)) W := by
  intro V W A h p
  have hW_open : IsOpen W :=
    (isOpen_Ioo.union isOpen_Ioo).preimage (EuclideanSpace.proj (0 : Fin 1)).continuous
  have hU : IsOpen (affinePreimage 0 V W) := isOpen_affinePreimage_top hW_open
  have hp : p ∈ W := by
    change p 0 ∈ Ioo (-2 : ℝ) (-1) ∪ Ioo 1 2
    refine Or.inr ⟨?_, ?_⟩ <;> simp [p] <;> norm_num
  have hneg_nhds : ∀ x : EuclideanSpace ℝ (Fin 1), x 0 < 0 →
      (fun y : EuclideanSpace ℝ (Fin 1) ↦ h y) =ᶠ[𝓝 x] fun _ ↦ (0 : ℝ) := by
    intro x hx
    have hopen : IsOpen {y : EuclideanSpace ℝ (Fin 1) | y 0 < 0} :=
      isOpen_Iio.preimage (EuclideanSpace.proj (0 : Fin 1)).continuous
    filter_upwards [hopen.mem_nhds hx] with y hy
    simp [h, hy]
  have hpos_nhds : ∀ x : EuclideanSpace ℝ (Fin 1), 0 < x 0 →
      (fun y : EuclideanSpace ℝ (Fin 1) ↦ h y) =ᶠ[𝓝 x] fun _ ↦ (1 : ℝ) := by
    intro x hx
    have hopen : IsOpen {y : EuclideanSpace ℝ (Fin 1) | 0 < y 0} :=
      isOpen_Ioi.preimage (EuclideanSpace.proj (0 : Fin 1)).continuous
    filter_upwards [hopen.mem_nhds hx] with y hy
    simp [h, not_lt.mpr hy.le]
  have hcl_nonzero : ∀ x ∈ closure W, x 0 < 0 ∨ 0 < x 0 := by
    have hsub : W ⊆ {y : EuclideanSpace ℝ (Fin 1) | y 0 ∈ Icc (-2 : ℝ) (-1) ∪ Icc 1 2} := by
      intro y hy
      rcases hy with hy1 | hy2
      · exact Or.inl ⟨hy1.1.le, hy1.2.le⟩
      · exact Or.inr ⟨hy2.1.le, hy2.2.le⟩
    have hclosed : IsClosed
        {y : EuclideanSpace ℝ (Fin 1) | y 0 ∈ Icc (-2 : ℝ) (-1) ∪ Icc 1 2} :=
      (isClosed_Icc.union isClosed_Icc).preimage (EuclideanSpace.proj (0 : Fin 1)).continuous
    intro x hx
    rcases closure_minimal hsub hclosed hx with hx1 | hx2
    · exact Or.inl (lt_of_le_of_lt hx1.2 (by norm_num))
    · exact Or.inr (lt_of_lt_of_le (by norm_num) hx2.1)
  have hcd_all : ∀ x, x 0 < 0 ∨ 0 < x 0 → ContDiffAt ℝ 2 h x := by
    intro x hx
    rcases hx with hxn | hxp
    · exact contDiffAt_const.congr_of_eventuallyEq (hneg_nhds x hxn)
    · exact contDiffAt_const.congr_of_eventuallyEq (hpos_nhds x hxp)
  refine ⟨⟨fun _ _ ↦ trivial, hU, hp, ⟨1, one_pos, fun _ _ v _ ↦ by simp [A]⟩,
    fun _ _ ↦ ⟨1, eventually_nhdsWithin_of_forall fun _ _ ↦ by simp [A]⟩, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · intro _ _ u v huv
    have hbot : Vᗮ = ⊥ := by simp [V]
    rw [hbot] at huv
    rcases huv with hu | hv
    · rw [(Submodule.mem_bot (R := ℝ)).mp hu, inner_zero_left]
    · rw [(Submodule.mem_bot (R := ℝ)).mp hv, map_zero, inner_zero_right]
  · exact fun x hx ↦ (hcd_all x (hcl_nonzero x hx)).continuousAt.continuousWithinAt
  · exact fun x hx ↦ hcd_all x (hcl_nonzero x (subset_closure hx))
  · intro x hx
    rcases hcl_nonzero x (subset_closure hx) with hxn | hxp
    · have hf : fderiv ℝ h =ᶠ[𝓝 x] 0 :=
        ((hneg_nhds x hxn).fderiv (𝕜 := ℝ)).trans
          (EventuallyEq.of_eq (funext fun _ ↦ fderiv_const_apply (0 : ℝ)))
      have hf2 : fderiv ℝ (fderiv ℝ h) x = 0 := by
        rw [hf.fderiv_eq]; exact fderiv_const_apply 0
      simp [hf2]
    · have hf : fderiv ℝ h =ᶠ[𝓝 x] 0 :=
        ((hpos_nhds x hxp).fderiv (𝕜 := ℝ)).trans
          (EventuallyEq.of_eq (funext fun _ ↦ fderiv_const_apply (1 : ℝ)))
      have hf2 : fderiv ℝ (fderiv ℝ h) x = 0 := by
        rw [hf.fderiv_eq]; exact fderiv_const_apply 0
      simp [hf2]
  · intro x _
    have hp0 : ¬ p 0 < 0 := by simp [p]; norm_num
    simp only [h, hp0, ite_false]
    change (if x 0 < 0 then (0 : ℝ) else 1) ≤ 1
    split_ifs <;> norm_num
  · intro heq
    let q : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 (-3 / 2 : ℝ)
    have hq : q ∈ W := by
      change q 0 ∈ Ioo (-2 : ℝ) (-1) ∪ Ioo 1 2
      refine Or.inl ⟨?_, ?_⟩ <;> simp [q] <;> norm_num
    have hval := heq hq
    have hq0 : q 0 < 0 := by simp [q]; norm_num
    have hp0 : ¬ p 0 < 0 := by simp [p]; norm_num
    simp only [Function.const_apply, h, hq0, hp0, ite_true, ite_false] at hval
    norm_num at hval

/-- **Zero-dimensional subspace sharpness counterexample.** When `V = ⊥`, `W = {0}` is nonempty,
bounded, and relatively open in `V`, with `closure W \ W = ∅`, so `h(0) = 1 > 0 = sSup (h '' ∅)`
violates the frontier supremum bound. -/
theorem weak_maximum_principle_bot_subspace_counterexample :
    let V : Submodule ℝ (EuclideanSpace ℝ (Fin 1)) := ⊥
    let W : Set (EuclideanSpace ℝ (Fin 1)) := {0}
    let A : EuclideanSpace ℝ (Fin 1) → Matrix (Fin 1) (Fin 1) ℝ := fun _ ↦ 0
    let h : EuclideanSpace ℝ (Fin 1) → ℝ := fun _ ↦ 1
    (W.Nonempty ∧ Bornology.IsBounded W ∧ W ⊆ {x | x - 0 ∈ V} ∧
      IsOpen (affinePreimage 0 V W) ∧
      (∃ ρ > 0, ∀ x ∈ W, ∀ v ∈ V, ρ * ‖v‖ ^ 2 ≤ (A x).toQuadraticForm' v) ∧
      (∀ x ∈ W, ∀ u v : EuclideanSpace ℝ (Fin 1),
        u ∈ Vᗮ ∨ v ∈ Vᗮ → ⟪u, Matrix.toEuclideanLin (A x) v⟫_ℝ = 0) ∧
      ContinuousOn h (closure W) ∧ (∀ x ∈ W, ContDiffAt ℝ 2 h x) ∧
      (∀ x ∈ W, 0 ≤ ∑ i, ∑ j, A x i j * fderiv ℝ (fderiv ℝ h) x
        (EuclideanSpace.single i 1) (EuclideanSpace.single j 1))) ∧
    ¬ (∀ x ∈ closure W, h x ≤ sSup (h '' (closure W \ W))) := by
  intro V W A h
  refine ⟨⟨singleton_nonempty 0, Bornology.isBounded_singleton, ?_, ?_, ⟨1, one_pos, ?_⟩, ?_,
    continuousOn_const, fun _ _ ↦ contDiffAt_const, fun _ _ ↦ by simp [A]⟩, ?_⟩
  · intro x hx; simp only [W, mem_singleton_iff] at hx; simp [hx]
  · convert isOpen_univ
    ext v
    have hv0 : v = 0 := Subtype.ext ((Submodule.mem_bot (R := ℝ)).mp v.2)
    simp [W, hv0]
  · intro _ _ v hv
    rw [(Submodule.mem_bot (R := ℝ)).mp hv]
    simp [A]
  · intro _ _ _ _ _; simp [A]
  · intro hle
    have h0 := hle 0 (subset_closure (mem_singleton 0))
    simp only [W, closure_singleton, Set.sdiff_self, image_empty, Real.sSup_empty, h] at h0
    norm_num at h0

end Witnesses

end PDE
