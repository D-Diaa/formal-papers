module

public import PaperLib.LinearAlgebra.PiTensorProduct.KruskalUniqueness
public import PaperLib.LinearAlgebra.PiTensorProduct.SmoothLocus

import PaperLib.LinearAlgebra.PiTensorProduct.CayleyPencil
import PaperLib.LinearAlgebra.PiTensorProduct.CollinearLocus
import PaperLib.LinearAlgebra.PiTensorProduct.MatrixSecant
import PaperLib.LinearAlgebra.PiTensorProduct.SegreSubmanifold
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Higher-Order Smooth Cayley Charts and Unified Rank-Two Secant Geometry

This module completes the differential-geometric and Hausdorff-dimension theory of rank-at-most-two
coordinate tensor secant loci `PiTensorProduct.coordSigmaLocus ℝ κ 2` across all tensor orders
$|\iota| \ge 2$:

1. **Smooth Cayley decoupling charts in order $|\iota| > 2$**: for any three-slot independent
   nonzero factor tuples $h_0, g_0 \in \mathcal{H}_*(\mathbb{R}^\kappa)$, combining the smooth
   Cayley hyperdeterminant summand-recovery maps from
   `PaperLib.LinearAlgebra.PiTensorProduct.CayleyPencil` with the punctured Segre submanifold
   charts from `PaperLib.LinearAlgebra.PiTensorProduct.SegreSubmanifold` constructs a $C^\infty$
   chart of dimension `PiTensorProduct.rankTwoDim κ` centered at $P(h_0) + P(g_0)$
   (`PiTensorProduct.isSmoothPointOfDim_add_coordSegreMap_of_threeSlotIndependent`).
2. **Higher-order smooth and singular locus inclusions and nonemptiness**: whenever
   $|\iota| \ge 2$, the non-collinear complement
   $\Sigma_2(\kappa) \setminus \Sigma_2^{\le 2}(\kappa)$ is contained in the `rankTwoDim κ`-
   dimensional smooth locus
   (`PiTensorProduct.coordSigmaLocus_two_diff_collinear_subset_smoothLocusOfDim`), so the singular
   locus is contained in `PiTensorProduct.coordCollinearDecompLocus ℝ κ`
   (`PiTensorProduct.singularLocusOfDim_coordSigmaLocus_two_subset_collinear`). Every standard
   rank-two tensor `PiTensorProduct.stdRankTwo ℝ κ a b` with slotwise distinct indices
   $a_i \neq b_i$ lies in the smooth locus
   (`PiTensorProduct.stdRankTwoTensor_mem_smoothLocusOfDim`), yielding nonemptiness whenever
   $|\iota| \ge 2$ and $|\kappa_i| \ge 2$
   (`PiTensorProduct.nonempty_smoothLocusOfDim_coordSigmaLocus_two`).
3. **Unified secant geometry for all $|\iota| \ge 2$ and $|\kappa_i| \ge 2$**: uniting the matrix
   case $|\iota| = 2$ from `PaperLib.LinearAlgebra.PiTensorProduct.MatrixSecant` with the
   higher-order Cayley charts and collinear dimension bounds from
   `PaperLib.LinearAlgebra.PiTensorProduct.CollinearLocus`, both the coordinate smooth locus and
   its `PiTensorProduct.euclideanCoordEquiv` image are nonempty locally closed `rankTwoDim κ`-
   dimensional $C^\infty$ embedded submanifolds, both $\Sigma_2(\kappa)$ and its smooth locus have
   exact Hausdorff dimension `rankTwoDim κ`, and the singular locus has strictly smaller Hausdorff
   dimension, together with explicit uniform-factor specializations for
   $\kappa_i = \mathrm{Fin}\,S$.

## Main declarations

* `PiTensorProduct.isSmoothPointOfDim_add_coordSegreMap_of_threeSlotIndependent`: smooth Cayley
  decoupling chart at $P(h_0) + P(g_0)$ for three-slot independent nonzero factor tuples.
* `PiTensorProduct.coordSigmaLocus_two_diff_collinear_subset_smoothLocusOfDim`,
  `PiTensorProduct.singularLocusOfDim_coordSigmaLocus_two_subset_collinear`: smooth and singular
  locus inclusions relative to `PiTensorProduct.coordCollinearDecompLocus ℝ κ`.
* `PiTensorProduct.stdRankTwoTensor_mem_smoothLocusOfDim`,
  `PiTensorProduct.nonempty_smoothLocusOfDim_coordSigmaLocus_two`,
  `PiTensorProduct.nonempty_smoothLocusOfDim_euclideanSigmaLocus_two`: smoothness of standard
  rank-two basis tensors and nonemptiness of coordinate and Euclidean smooth loci.
* `PiTensorProduct.isSmoothSubmanifold_smoothLocusOfDim_coordSigmaLocus_two`,
  `PiTensorProduct.isSmoothSubmanifold_smoothLocusOfDim_euclideanSigmaLocus_two`,
  `PiTensorProduct.isLocallyClosed_smoothLocusOfDim_coordSigmaLocus_two`,
  `PiTensorProduct.isLocallyClosed_smoothLocusOfDim_euclideanSigmaLocus_two`: smooth embedded
  submanifold structure and local closedness of the coordinate and Euclidean smooth loci.
* `PiTensorProduct.dimH_smoothLocusOfDim_coordSigmaLocus_two_eq`,
  `PiTensorProduct.dimH_smoothLocusOfDim_euclideanSigmaLocus_two_eq`,
  `PiTensorProduct.dimH_coordSigmaLocus_two_eq`,
  `PiTensorProduct.dimH_euclideanSigmaLocus_two_eq`,
  `PiTensorProduct.dimH_singularLocusOfDim_coordSigmaLocus_two_lt`,
  `PiTensorProduct.dimH_singularLocusOfDim_euclideanSigmaLocus_two_lt`: unified Hausdorff dimension
  equalities and strict singular-locus codimension bounds for all $|\iota| \ge 2$ and
  $|\kappa_i| \ge 2$.
* `PiTensorProduct.dimH_coordSigmaLocus_two_const_two`,
  `PiTensorProduct.dimH_euclideanSigmaLocus_two_const_two`,
  `PiTensorProduct.dimH_coordSigmaLocus_two_const_of_two_lt`,
  `PiTensorProduct.dimH_euclideanSigmaLocus_two_const_of_two_lt`: uniform-factor Hausdorff
  dimension formulas $4(S - 1)$ ($K = 2$) and $2K(S - 1) + 2$ ($K > 2$).
-/

open Set
open scoped ContDiff ENNReal Topology

namespace PiTensorProduct

/-! ### Private helpers for Cayley chart construction -/

section CayleyChartHelpers

private lemma exists_dual_ne_zero_pair {α : Type*} {h g : α → ℝ} {a b : α}
    (ha : h a ≠ 0) (hb : g b ≠ 0) :
    ∃ φ : (α → ℝ) →ₗ[ℝ] ℝ, φ h ≠ 0 ∧ φ g ≠ 0 := by
  by_cases hga : g a = 0
  · by_cases hhb : h b = 0
    · refine ⟨LinearMap.proj (R := ℝ) (φ := fun _ : α ↦ ℝ) a +
          LinearMap.proj (R := ℝ) (φ := fun _ : α ↦ ℝ) b, ?_, ?_⟩
      · simpa [hhb] using ha
      · simpa [hga] using hb
    · exact ⟨LinearMap.proj b, hhb, hb⟩
  · exact ⟨LinearMap.proj a, ha, hga⟩

private lemma cayleyBranchBilin_zero_left {ι : Type*} [Fintype ι] [DecidableEq ι]
    {κ : ι → Type*} [∀ i, Fintype (κ i)] [∀ i, DecidableEq (κ i)]
    {i₀ i₁ i₂ : ι} (fn : ∀ i, (κ i → ℝ) →ₗ[ℝ] ℝ)
    (α₀ β₀ : (κ i₀ → ℝ) →ₗ[ℝ] ℝ) (α₁ β₁ : (κ i₁ → ℝ) →ₗ[ℝ] ℝ) (α₂ β₂ : (κ i₂ → ℝ) →ₗ[ℝ] ℝ)
    (Y : (∀ i, κ i) → ℝ) :
    cayleyBranchBilin fn α₀ β₀ α₁ β₁ α₂ β₂ 0 Y = 0 := by
  rw [cayleyBranchBilin_def]
  simp

private lemma cayleyBranchBilin_zero_right {ι : Type*} [Fintype ι] [DecidableEq ι]
    {κ : ι → Type*} [∀ i, Fintype (κ i)] [∀ i, DecidableEq (κ i)]
    {i₀ i₁ i₂ : ι} (fn : ∀ i, (κ i → ℝ) →ₗ[ℝ] ℝ)
    (α₀ β₀ : (κ i₀ → ℝ) →ₗ[ℝ] ℝ) (α₁ β₁ : (κ i₁ → ℝ) →ₗ[ℝ] ℝ) (α₂ β₂ : (κ i₂ → ℝ) →ₗ[ℝ] ℝ)
    (X : (∀ i, κ i) → ℝ) :
    cayleyBranchBilin fn α₀ β₀ α₁ β₁ α₂ β₂ X 0 = 0 := by
  rw [cayleyBranchBilin_def]
  simp

private lemma cayley_recover_mem_coordSegreCone
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {κ : ι → Type*} [∀ i, Fintype (κ i)] [∀ i, DecidableEq (κ i)]
    {i₀ i₁ i₂ : ι} (h01 : i₀ ≠ i₁) (h02 : i₀ ≠ i₂) (h12 : i₁ ≠ i₂)
    (fn : ∀ i, (κ i → ℝ) →ₗ[ℝ] ℝ)
    (α₀ β₀ : (κ i₀ → ℝ) →ₗ[ℝ] ℝ) (α₁ β₁ : (κ i₁ → ℝ) →ₗ[ℝ] ℝ) (α₂ β₂ : (κ i₂ → ℝ) →ₗ[ℝ] ℝ)
    {a b : ∀ i, κ i} {sgn₀ : ℝ} (hsgn : sgn₀ = 1 ∨ sgn₀ = -1)
    {T : (∀ i, κ i) → ℝ}
    (hT2 : T ∈ coordSigmaLocus ℝ κ 2)
    (hTval : T ∈ cayleyValidSet fn α₀ β₀ α₁ β₁ α₂ β₂ a b sgn₀) :
    cayleyRecLeft fn α₀ β₀ α₁ β₁ α₂ β₂ a b sgn₀ T ∈ coordSegreCone ℝ κ ∧
      cayleyRecRight fn α₀ β₀ α₁ β₁ α₂ β₂ a b sgn₀ T ∈ coordSegreCone ℝ κ := by
  rcases mem_coordSigmaLocus_two_iff.mp hT2 with ⟨x, y, rfl⟩
  rcases (mem_cayleyValidSet_iff fn α₀ β₀ α₁ β₁ α₂ β₂).mp hTval with ⟨hdisc, hqBS, hnumX1, hZX⟩
  have hbr_ne : sgn₀ * cayleyBranchBilin fn α₀ β₀ α₁ β₁ α₂ β₂
      (coordSegreMap ℝ κ x) (coordSegreMap ℝ κ y) ≠ 0 := by
    rw [cayleyDisc_add_coordSegreMap fn α₀ β₀ α₁ β₁ α₂ β₂ h01 h02 h12] at hdisc
    have hBne : cayleyBranchBilin fn α₀ β₀ α₁ β₁ α₂ β₂
        (coordSegreMap ℝ κ x) (coordSegreMap ℝ κ y) ≠ 0 := fun h0 ↦ by
      rw [h0, sq, mul_zero] at hdisc
      exact lt_irrefl 0 hdisc
    have hsgn_ne : sgn₀ ≠ 0 := by rcases hsgn with rfl | rfl <;> norm_num
    exact mul_ne_zero hsgn_ne hBne
  rcases lt_or_gt_of_ne hbr_ne with hneg | hpos
  · have hpos_swap : 0 < sgn₀ * cayleyBranchBilin fn α₀ β₀ α₁ β₁ α₂ β₂
        (coordSegreMap ℝ κ y) (coordSegreMap ℝ κ x) := by
      rw [cayleyBranchBilin_swap, mul_neg]
      linarith
    have hcomm : coordSegreMap ℝ κ x + coordSegreMap ℝ κ y =
        coordSegreMap ℝ κ y + coordSegreMap ℝ κ x := add_comm _ _
    rw [hcomm] at hqBS hnumX1 hZX ⊢
    obtain ⟨hL, hR⟩ := cayleyRecover_coordSegreMap fn α₀ β₀ α₁ β₁ α₂ β₂ h01 h02 h12 hsgn y x
      hpos_swap hqBS hnumX1 hZX
    exact ⟨⟨y, hL.symm⟩, ⟨x, hR.symm⟩⟩
  · obtain ⟨hL, hR⟩ := cayleyRecover_coordSegreMap fn α₀ β₀ α₁ β₁ α₂ β₂ h01 h02 h12 hsgn x y
      hpos hqBS hnumX1 hZX
    exact ⟨⟨x, hL.symm⟩, ⟨y, hR.symm⟩⟩

private lemma isSmoothPointOfDim_of_cayley_data
    {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {κ : ι → Type*} [∀ i, Fintype (κ i)] [∀ i, DecidableEq (κ i)]
    {i₀ i₁ i₂ : ι} (h01 : i₀ ≠ i₁) (h02 : i₀ ≠ i₂) (h12 : i₁ ≠ i₂)
    (fn : ∀ i, (κ i → ℝ) →ₗ[ℝ] ℝ)
    (α₀ β₀ : (κ i₀ → ℝ) →ₗ[ℝ] ℝ) (α₁ β₁ : (κ i₁ → ℝ) →ₗ[ℝ] ℝ) (α₂ β₂ : (κ i₂ → ℝ) →ₗ[ℝ] ℝ)
    {a b : ∀ i, κ i} {sgn₀ : ℝ} (hsgn : sgn₀ = 1 ∨ sgn₀ = -1)
    {h₀ g₀ : ∀ i, κ i → ℝ}
    (hh₀ : h₀ ∈ NonzeroFactors (fun i ↦ κ i → ℝ))
    (hg₀ : g₀ ∈ NonzeroFactors (fun i ↦ κ i → ℝ))
    (hd_eq : rankTwoDim κ = 2 * segreDim κ)
    (hT₀_val : coordSegreMap ℝ κ h₀ + coordSegreMap ℝ κ g₀ ∈
      cayleyValidSet fn α₀ β₀ α₁ β₁ α₂ β₂ a b sgn₀)
    (hrecL0 : cayleyRecLeft fn α₀ β₀ α₁ β₁ α₂ β₂ a b sgn₀
      (coordSegreMap ℝ κ h₀ + coordSegreMap ℝ κ g₀) = coordSegreMap ℝ κ h₀)
    (hrecR0 : cayleyRecRight fn α₀ β₀ α₁ β₁ α₂ β₂ a b sgn₀
      (coordSegreMap ℝ κ h₀ + coordSegreMap ℝ κ g₀) = coordSegreMap ℝ κ g₀)
    (hB0_pos : 0 < sgn₀ * cayleyBranchBilin fn α₀ β₀ α₁ β₁ α₂ β₂
      (coordSegreMap ℝ κ h₀) (coordSegreMap ℝ κ g₀)) :
    IsSmoothPointOfDim (rankTwoDim κ) (coordSigmaLocus ℝ κ 2)
      (coordSegreMap ℝ κ h₀ + coordSegreMap ℝ κ g₀) := by
  let X₀ := coordSegreMap ℝ κ h₀
  let Y₀ := coordSegreMap ℝ κ g₀
  let T₀ := X₀ + Y₀
  let Vval := cayleyValidSet fn α₀ β₀ α₁ β₁ α₂ β₂ a b sgn₀
  let recL := cayleyRecLeft fn α₀ β₀ α₁ β₁ α₂ β₂ a b sgn₀
  let recR := cayleyRecRight fn α₀ β₀ α₁ β₁ α₂ β₂ a b sgn₀
  let B := cayleyBranchBilin fn α₀ β₀ α₁ β₁ α₂ β₂
  have hX₀_punc : X₀ ∈ coordPuncturedSegre ℝ κ := ⟨h₀, hh₀, rfl⟩
  have hY₀_punc : Y₀ ∈ coordPuncturedSegre ℝ κ := ⟨g₀, hg₀, rfl⟩
  rcases isSmoothSubmanifold_coordPuncturedSegre κ X₀ hX₀_punc with
    ⟨_, Ua, Va, φa, ψa, hUa, h0Ua, hVa, hX₀Va, hφa, hψa, hφa0, hψaX₀, hima, hlefta, hrighta⟩
  rcases isSmoothSubmanifold_coordPuncturedSegre κ Y₀ hY₀_punc with
    ⟨_, Ub, Vb, φb, ψb, hUb, h0Ub, hVb, hY₀Vb, hφb, hψb, hφb0, hψbY₀, himb, hleftb, hrightb⟩
  have hfin : Module.finrank ℝ (EuclideanSpace ℝ (Fin (rankTwoDim κ))) =
      Module.finrank ℝ
        (EuclideanSpace ℝ (Fin (segreDim κ)) × EuclideanSpace ℝ (Fin (segreDim κ))) := by
    rw [Module.finrank_prod, finrank_euclideanSpace_fin, finrank_euclideanSpace_fin, hd_eq]
    omega
  let eP : EuclideanSpace ℝ (Fin (rankTwoDim κ)) ≃L[ℝ]
      EuclideanSpace ℝ (Fin (segreDim κ)) × EuclideanSpace ℝ (Fin (segreDim κ)) :=
    ContinuousLinearEquiv.ofFinrankEq hfin
  let V : Set ((∀ i, κ i) → ℝ) :=
    {T ∈ Vval | recL T ∈ Va ∧ recR T ∈ Vb ∧ 0 < sgn₀ * B (recL T) (recR T)}
  let φ : EuclideanSpace ℝ (Fin (rankTwoDim κ)) → ((∀ i, κ i) → ℝ) :=
    fun u ↦ φa (eP u).1 + φb (eP u).2
  let ψ : ((∀ i, κ i) → ℝ) → EuclideanSpace ℝ (Fin (rankTwoDim κ)) :=
    fun T ↦ eP.symm (ψa (recL T), ψb (recR T))
  let U₀ : Set (EuclideanSpace ℝ (Fin (rankTwoDim κ))) :=
    (fun u ↦ (eP u).1) ⁻¹' Ua ∩ (fun u ↦ (eP u).2) ⁻¹' Ub
  let U : Set (EuclideanSpace ℝ (Fin (rankTwoDim κ))) :=
    {u ∈ U₀ | φ u ∈ V ∧ 0 < sgn₀ * B (φa (eP u).1) (φb (eP u).2)}
  have hVval_open : IsOpen Vval := isOpen_cayleyValidSet fn α₀ β₀ α₁ β₁ α₂ β₂ a b sgn₀
  have hrecL_s : ContDiffOn ℝ ∞ recL Vval := contDiffOn_cayleyRecLeft fn α₀ β₀ α₁ β₁ α₂ β₂ a b sgn₀
  have hrecR_s : ContDiffOn ℝ ∞ recR Vval := contDiffOn_cayleyRecRight fn α₀ β₀ α₁ β₁ α₂ β₂ a b sgn₀
  have hV_open : IsOpen V := by
    have h1 : IsOpen (Vval ∩ recL ⁻¹' Va) :=
      hrecL_s.continuousOn.isOpen_inter_preimage hVval_open hVa
    have h2 : IsOpen (Vval ∩ recR ⁻¹' Vb) :=
      hrecR_s.continuousOn.isOpen_inter_preimage hVval_open hVb
    have hB_c : ContinuousOn (fun T ↦ sgn₀ * B (recL T) (recR T)) Vval :=
      continuousOn_const.mul
        (continuousOn_cayleyBranchBilin_comp fn α₀ β₀ α₁ β₁ α₂ β₂
          hrecL_s.continuousOn hrecR_s.continuousOn)
    have h3 : IsOpen (Vval ∩ (fun T ↦ sgn₀ * B (recL T) (recR T)) ⁻¹' Ioi 0) :=
      hB_c.isOpen_inter_preimage hVval_open isOpen_Ioi
    have hVeq : V = (Vval ∩ recL ⁻¹' Va) ∩ (Vval ∩ recR ⁻¹' Vb) ∩
        (Vval ∩ (fun T ↦ sgn₀ * B (recL T) (recR T)) ⁻¹' Ioi 0) := by
      ext T
      simp only [V, mem_inter_iff, mem_preimage, mem_Ioi, mem_ofPred_eq]
      tauto
    rw [hVeq]
    exact (h1.inter h2).inter h3
  have hrecL0' : recL T₀ = X₀ := hrecL0
  have hrecR0' : recR T₀ = Y₀ := hrecR0
  have hB0_pos' : 0 < sgn₀ * B X₀ Y₀ := hB0_pos
  have hT₀_V : T₀ ∈ V :=
    ⟨hT₀_val, hrecL0'.symm ▸ hX₀Va, hrecR0'.symm ▸ hY₀Vb, hrecL0'.symm ▸ hrecR0'.symm ▸ hB0_pos'⟩
  have hU₀_open : IsOpen U₀ :=
    (hUa.preimage (continuous_fst.comp eP.continuous)).inter
      (hUb.preimage (continuous_snd.comp eP.continuous))
  have hφa_u : ContDiffOn ℝ ∞ (fun u ↦ φa (eP u).1) U₀ :=
    hφa.comp (contDiff_fst.comp eP.contDiff).contDiffOn fun _ hu ↦ hu.1
  have hφb_u : ContDiffOn ℝ ∞ (fun u ↦ φb (eP u).2) U₀ :=
    hφb.comp (contDiff_snd.comp eP.contDiff).contDiffOn fun _ hu ↦ hu.2
  have hφ_U₀ : ContDiffOn ℝ ∞ φ U₀ := hφa_u.add hφb_u
  have hU_open : IsOpen U := by
    have h1 : IsOpen (U₀ ∩ φ ⁻¹' V) := hφ_U₀.continuousOn.isOpen_inter_preimage hU₀_open hV_open
    have hB_u : ContinuousOn (fun u ↦ sgn₀ * B (φa (eP u).1) (φb (eP u).2)) U₀ :=
      continuousOn_const.mul
        (continuousOn_cayleyBranchBilin_comp fn α₀ β₀ α₁ β₁ α₂ β₂
          hφa_u.continuousOn hφb_u.continuousOn)
    have h2 : IsOpen (U₀ ∩ (fun u ↦ sgn₀ * B (φa (eP u).1) (φb (eP u).2)) ⁻¹' Ioi 0) :=
      hB_u.isOpen_inter_preimage hU₀_open isOpen_Ioi
    have hUeq : U = (U₀ ∩ φ ⁻¹' V) ∩
        (U₀ ∩ (fun u ↦ sgn₀ * B (φa (eP u).1) (φb (eP u).2)) ⁻¹' Ioi 0) := by
      ext u
      simp only [U, mem_inter_iff, mem_preimage, mem_Ioi, mem_ofPred_eq]
      tauto
    rw [hUeq]
    exact h1.inter h2
  have hφ0 : φ 0 = T₀ := by
    dsimp only [φ, T₀]
    rw [eP.map_zero]
    exact congrArg₂ (· + ·) hφa0 hφb0
  have h0U : (0 : EuclideanSpace ℝ (Fin (rankTwoDim κ))) ∈ U := by
    refine ⟨⟨by simpa using h0Ua, by simpa using h0Ub⟩, hφ0.symm ▸ hT₀_V, ?_⟩
    rw [eP.map_zero]
    simpa [hφa0, hφb0] using hB0_pos'
  have hψ_V : ContDiffOn ℝ ∞ ψ V := by
    have hL : ContDiffOn ℝ ∞ (fun T ↦ ψa (recL T)) V :=
      hψa.comp (hrecL_s.mono fun _ hT ↦ hT.1) fun _ hT ↦ hT.2.1
    have hR : ContDiffOn ℝ ∞ (fun T ↦ ψb (recR T)) V :=
      hψb.comp (hrecR_s.mono fun _ hT ↦ hT.1) fun _ hT ↦ hT.2.2.1
    exact eP.symm.contDiff.comp_contDiffOn (hL.prodMk hR)
  have hψT₀ : ψ T₀ = 0 := by
    dsimp only [ψ]
    rw [hrecL0', hrecR0', hψaX₀, hψbY₀]
    exact eP.symm.map_zero
  have hleft : ∀ u ∈ U, ψ (φ u) = u := by
    rintro u ⟨⟨hu1, hu2⟩, hφuV, hBu⟩
    have hmem_a : φa (eP u).1 ∈ coordPuncturedSegre ℝ κ ∩ Va := hima ▸ mem_image_of_mem φa hu1
    have hmem_b : φb (eP u).2 ∈ coordPuncturedSegre ℝ κ ∩ Vb := himb ▸ mem_image_of_mem φb hu2
    rcases mem_coordPuncturedSegre_iff.mp hmem_a.1 with ⟨x, _, hx⟩
    rcases mem_coordPuncturedSegre_iff.mp hmem_b.1 with ⟨y, _, hy⟩
    have hφu_eq : φ u = coordSegreMap ℝ κ x + coordSegreMap ℝ κ y := by
      dsimp only [φ]; rw [hx, hy]
    have hval := hφuV.1
    rw [hφu_eq, mem_cayleyValidSet_iff] at hval
    have hbr_xy : 0 < sgn₀ * B (coordSegreMap ℝ κ x) (coordSegreMap ℝ κ y) := by
      rwa [hx, hy]
    obtain ⟨hrecL_u, hrecR_u⟩ := cayleyRecover_coordSegreMap fn α₀ β₀ α₁ β₁ α₂ β₂
      h01 h02 h12 hsgn x y hbr_xy hval.2.1 hval.2.2.1 hval.2.2.2
    have hrecL_u' : recL (φ u) = φa (eP u).1 := by
      dsimp only [recL]; rw [hφu_eq, hrecL_u, hx]
    have hrecR_u' : recR (φ u) = φb (eP u).2 := by
      dsimp only [recR]; rw [hφu_eq, hrecR_u, hy]
    dsimp only [ψ]
    rw [hrecL_u', hrecR_u', hlefta _ hu1, hleftb _ hu2, Prod.mk.eta, eP.symm_apply_apply]
  have hrec_punc : ∀ T ∈ coordSigmaLocus ℝ κ 2 ∩ V,
      recL T ∈ coordPuncturedSegre ℝ κ ∩ Va ∧ recR T ∈ coordPuncturedSegre ℝ κ ∩ Vb := by
    rintro T ⟨hT2, hTV⟩
    obtain ⟨hLcone, hRcone⟩ := cayley_recover_mem_coordSegreCone h01 h02 h12 fn α₀ β₀ α₁ β₁ α₂ β₂
      hsgn hT2 hTV.1
    have hLne : recL T ≠ 0 := fun h0 ↦ by
      have hBpos := hTV.2.2.2
      dsimp only [B] at hBpos
      rw [h0, cayleyBranchBilin_zero_left, mul_zero] at hBpos
      exact lt_irrefl 0 hBpos
    have hRne : recR T ≠ 0 := fun h0 ↦ by
      have hBpos := hTV.2.2.2
      dsimp only [B] at hBpos
      rw [h0, cayleyBranchBilin_zero_right, mul_zero] at hBpos
      exact lt_irrefl 0 hBpos
    rw [coordPuncturedSegre_eq_diff_zero]
    exact ⟨⟨⟨hLcone, hLne⟩, hTV.2.1⟩, ⟨⟨hRcone, hRne⟩, hTV.2.2.1⟩⟩
  have hright : ∀ T ∈ coordSigmaLocus ℝ κ 2 ∩ V, φ (ψ T) = T := by
    intro T hT
    obtain ⟨hL_punc, hR_punc⟩ := hrec_punc T hT
    dsimp only [φ, ψ]
    rw [eP.apply_symm_apply, hrighta _ hL_punc, hrightb _ hR_punc]
    exact cayleyRecLeft_add_cayleyRecRight fn α₀ β₀ α₁ β₁ α₂ β₂ a b sgn₀ T
  have him : φ '' U = coordSigmaLocus ℝ κ 2 ∩ V := by
    ext T
    constructor
    · rintro ⟨u, ⟨⟨hu1, hu2⟩, hφuV, _⟩, rfl⟩
      have hmem_a : φa (eP u).1 ∈ coordPuncturedSegre ℝ κ ∩ Va := hima ▸ mem_image_of_mem φa hu1
      have hmem_b : φb (eP u).2 ∈ coordPuncturedSegre ℝ κ ∩ Vb := himb ▸ mem_image_of_mem φb hu2
      rcases mem_coordPuncturedSegre_iff.mp hmem_a.1 with ⟨x, _, hx⟩
      rcases mem_coordPuncturedSegre_iff.mp hmem_b.1 with ⟨y, _, hy⟩
      exact ⟨mem_coordSigmaLocus_two_iff.mpr ⟨x, y, by dsimp only [φ]; rw [hx, hy]⟩, hφuV⟩
    · intro hT
      obtain ⟨hL_punc, hR_punc⟩ := hrec_punc T hT
      rcases hima.symm ▸ hL_punc with ⟨ua, hua, hφua⟩
      rcases himb.symm ▸ hR_punc with ⟨ub, hub, hφub⟩
      refine ⟨ψ T, ?_, hright T hT⟩
      refine ⟨⟨?_, ?_⟩, (hright T hT).symm ▸ hT.2, ?_⟩
      · simp only [mem_preimage, ψ, eP.apply_symm_apply]
        rwa [← hφua, hlefta ua hua]
      · simp only [mem_preimage, ψ, eP.apply_symm_apply]
        rwa [← hφub, hleftb ub hub]
      · dsimp only [ψ]
        rw [eP.apply_symm_apply, hrighta _ hL_punc, hrightb _ hR_punc]
        exact hT.2.2.2.2
  rw [isSmoothPointOfDim_iff]
  exact ⟨mem_coordSigmaLocus_two_iff.mpr ⟨h₀, g₀, rfl⟩, U, V, φ, ψ,
    hU_open, h0U, hV_open, hT₀_V, hφ_U₀.mono fun _ hu ↦ hu.1, hψ_V,
    hφ0, hψT₀, him, hleft, hright⟩

end CayleyChartHelpers

/-! ### Smooth Cayley decoupling charts and higher-order locus inclusions -/

section CayleySmoothChartAndLocusInclusions

/-- Smooth Cayley decoupling chart in order $|\iota| > 2$: whenever `h₀, g₀` are nonzero factor
tuples that are three-slot independent over `ℝ`, the rank-two sum
`coordSegreMap ℝ κ h₀ + coordSegreMap ℝ κ g₀` is a smooth point of dimension `rankTwoDim κ` of
`coordSigmaLocus ℝ κ 2`. -/
public theorem isSmoothPointOfDim_add_coordSegreMap_of_threeSlotIndependent
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {κ : ι → Type*} [∀ i, Fintype (κ i)]
    {h₀ g₀ : ∀ i, κ i → ℝ}
    (hh₀ : h₀ ∈ NonzeroFactors (fun i ↦ κ i → ℝ))
    (hg₀ : g₀ ∈ NonzeroFactors (fun i ↦ κ i → ℝ))
    (h3 : IsThreeSlotIndependent ℝ h₀ g₀) :
    IsSmoothPointOfDim (rankTwoDim κ) (coordSigmaLocus ℝ κ 2)
      (coordSegreMap ℝ κ h₀ + coordSegreMap ℝ κ g₀) := by
  classical
  rcases h3 with ⟨i₀, i₁, i₂, h01, h02, h12, hnc0, hnc1, hnc2⟩
  have : Nonempty ι := ⟨i₀⟩
  have hcard_ge3 : 3 ≤ Fintype.card ι := by
    have h3s : ({i₀, i₁, i₂} : Finset ι).card = 3 := by
      rw [Finset.card_insert_of_notMem (by simp [h01, h02]),
        Finset.card_insert_of_notMem (by simp [h12]), Finset.card_singleton]
    exact h3s ▸ Finset.card_le_univ _
  have hd_eq : rankTwoDim κ = 2 * segreDim κ := rankTwoDim_of_card_ne_two (by omega)
  obtain ⟨α₀, β₀, hα₀h, hα₀g, hβ₀h, hβ₀g⟩ := exists_biorthogonal_dual_of_isNoncollinearAt hnc0
  obtain ⟨α₁, β₁, hα₁h, hα₁g, hβ₁h, hβ₁g⟩ := exists_biorthogonal_dual_of_isNoncollinearAt hnc1
  obtain ⟨α₂, β₂, hα₂h, hα₂g, hβ₂h, hβ₂g⟩ := exists_biorthogonal_dual_of_isNoncollinearAt hnc2
  choose a ha_nz using fun i ↦ Function.ne_iff.mp (mem_nonzeroFactors_iff.mp hh₀ i)
  choose b hb_nz using fun i ↦ Function.ne_iff.mp (mem_nonzeroFactors_iff.mp hg₀ i)
  choose fn hfn using fun i ↦ exists_dual_ne_zero_pair (ha_nz i) (hb_nz i)
  let Rset : Finset ι := ((Finset.univ.erase i₀).erase i₁).erase i₂
  let C₀ : ℝ := (∏ i ∈ Rset, fn i (h₀ i)) * (∏ i ∈ Rset, fn i (g₀ i))
  have hC₀_ne : C₀ ≠ 0 :=
    mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun i _ ↦ (hfn i).1)
      (Finset.prod_ne_zero_iff.mpr fun i _ ↦ (hfn i).2)
  let sgn₀ : ℝ := if 0 < C₀ then 1 else -1
  have hsgn : sgn₀ = 1 ∨ sgn₀ = -1 := by
    dsimp only [sgn₀]
    split_ifs <;> simp
  have hsgn_pos : 0 < sgn₀ * C₀ := by
    dsimp only [sgn₀]
    split_ifs with hpos
    · simpa using hpos
    · have hneg : C₀ < 0 := lt_of_le_of_ne (not_lt.mp hpos) hC₀_ne
      linarith
  have hbase := cayleyBasepoint_valid fn α₀ β₀ α₁ β₁ α₂ β₂ h01 h02 h12 hsgn
      ha_nz hb_nz (fun i ↦ (hfn i).1) (fun i ↦ (hfn i).2)
      hα₀h hα₀g hβ₀h hβ₀g hα₁h hα₁g hβ₁h hβ₁g hα₂h hα₂g hβ₂h hβ₂g hsgn_pos
  exact isSmoothPointOfDim_of_cayley_data h01 h02 h12 fn α₀ β₀ α₁ β₁ α₂ β₂ hsgn
    hh₀ hg₀ hd_eq hbase.1 hbase.2.1 hbase.2.2.1 hbase.2.2.2

/-- Whenever $|\iota| \ge 2$, the non-collinear complement
`coordSigmaLocus ℝ κ 2 \ coordCollinearDecompLocus ℝ κ` is contained in the `rankTwoDim κ`-
dimensional smooth locus of `coordSigmaLocus ℝ κ 2`. -/
public theorem coordSigmaLocus_two_diff_collinear_subset_smoothLocusOfDim
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {κ : ι → Type*} [∀ i, Fintype (κ i)]
    (hι : 2 ≤ Fintype.card ι) :
    coordSigmaLocus ℝ κ 2 \ coordCollinearDecompLocus ℝ κ ⊆
      smoothLocusOfDim (rankTwoDim κ) (coordSigmaLocus ℝ κ 2) := by
  intro T hT
  rcases exists_isThreeSlotIndependent_of_mem_diff_collinearDecompLocus hι hT with
    ⟨h₀, g₀, hh₀, hg₀, h3, rfl⟩
  exact isSmoothPointOfDim_add_coordSegreMap_of_threeSlotIndependent hh₀ hg₀ h3

/-- Whenever $|\iota| \ge 2$, the `rankTwoDim κ`-dimensional singular locus of
`coordSigmaLocus ℝ κ 2` is contained in `coordCollinearDecompLocus ℝ κ`. -/
public theorem singularLocusOfDim_coordSigmaLocus_two_subset_collinear
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {κ : ι → Type*} [∀ i, Fintype (κ i)]
    (hι : 2 ≤ Fintype.card ι) :
    singularLocusOfDim (rankTwoDim κ) (coordSigmaLocus ℝ κ 2) ⊆
      coordCollinearDecompLocus ℝ κ := by
  intro T hT
  rw [mem_singularLocusOfDim_iff] at hT
  by_contra hnot
  exact hT.2 (coordSigmaLocus_two_diff_collinear_subset_smoothLocusOfDim hι ⟨hT.1, hnot⟩)

/-- Whenever $|\iota| \ge 2$ and $a, b \in \prod_{i \in \iota} \kappa_i$ satisfy $a_i \neq b_i$ in
every slot, the standard rank-two basis tensor `PiTensorProduct.stdRankTwo ℝ κ a b` belongs to the
`rankTwoDim κ`-dimensional smooth locus of `coordSigmaLocus ℝ κ 2`. -/
public theorem stdRankTwoTensor_mem_smoothLocusOfDim
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {κ : ι → Type*} [∀ i, Fintype (κ i)] [∀ i, DecidableEq (κ i)]
    (hι : 2 ≤ Fintype.card ι) {a b : ∀ i, κ i} (hab : ∀ i, a i ≠ b i) :
    stdRankTwo ℝ κ a b ∈ smoothLocusOfDim (rankTwoDim κ) (coordSigmaLocus ℝ κ 2) := by
  rcases eq_or_lt_of_le hι with h2 | hgt
  · have h2' : Fintype.card ι = 2 := h2.symm
    refine diff_segreCone_subset_smoothLocus_of_card_eq_two h2'
      ⟨mem_coordSigmaLocus_two_iff.mpr ⟨_, _, (stdRankTwo_def ℝ κ a b).symm⟩, fun hcone ↦ ?_⟩
    rcases mem_coordSegreCone_iff.mp hcone with ⟨g, hg⟩
    let e : Fin 2 ≃ ι := (Fintype.equivFinOfCardEq h2').symm
    have hi₀₁ : e 0 ≠ e 1 := fun h ↦ by
      have := congrArg (Fin.val ∘ e.symm) h
      simp at this
    have hseg : ∀ h : ∀ i, κ i → ℝ, ∀ p : ∀ i, κ i,
        coordSegreMap ℝ κ h p = h (e 0) (p (e 0)) * h (e 1) (p (e 1)) := fun h p ↦ by
      rw [coordSegreMap_apply, ← e.prod_comp (fun i ↦ h i (p i)), Fin.prod_univ_two]
    have ha_eq := congrFun hg a
    have hb_eq := congrFun hg b
    have hm_eq := congrFun hg (Function.update a (e 0) (b (e 0)))
    rw [stdRankTwo_def] at ha_eq hb_eq hm_eq
    simp only [Pi.add_apply, hseg, Pi.single_eq_same,
      Pi.single_eq_of_ne (M := fun _ ↦ ℝ) (hab _),
      Pi.single_eq_of_ne (M := fun _ ↦ ℝ) (hab _).symm, Function.update_self,
      Function.update_of_ne hi₀₁.symm] at ha_eq hb_eq hm_eq
    rcases mul_eq_zero.mp (by linarith : g (e 0) (b (e 0)) * g (e 1) (a (e 1)) = 0) with hb0 | ha1
    · linarith [show g (e 0) (b (e 0)) * g (e 1) (b (e 1)) = 0 by rw [hb0, zero_mul]]
    · linarith [show g (e 0) (a (e 0)) * g (e 1) (a (e 1)) = 0 by rw [ha1, mul_zero]]
  · let h₀ : ∀ i, κ i → ℝ := fun i ↦ Pi.single (a i) 1
    let g₀ : ∀ i, κ i → ℝ := fun i ↦ Pi.single (b i) 1
    have hh₀ : h₀ ∈ NonzeroFactors (fun i ↦ κ i → ℝ) :=
      mem_nonzeroFactors_iff.mpr fun i hi ↦
        (one_ne_zero : (1 : ℝ) ≠ 0) (by simpa [h₀] using congrFun hi (a i))
    have hg₀ : g₀ ∈ NonzeroFactors (fun i ↦ κ i → ℝ) :=
      mem_nonzeroFactors_iff.mpr fun i gi ↦
        (one_ne_zero : (1 : ℝ) ≠ 0) (by simpa [g₀] using congrFun gi (b i))
    have hnc : ∀ i : ι, IsNoncollinearAt ℝ i h₀ g₀ := fun i c d hcd ↦ by
      have ha_c := congrFun hcd (a i)
      have hb_d := congrFun hcd (b i)
      simp only [h₀, g₀, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply,
        Pi.single_eq_same, Pi.single_eq_of_ne (M := fun _ ↦ ℝ) (hab i),
        Pi.single_eq_of_ne (M := fun _ ↦ ℝ) (hab i).symm, mul_one, mul_zero,
        add_zero, zero_add] at ha_c hb_d
      exact ⟨ha_c, hb_d⟩
    let e : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
    let i₀ := e ⟨0, by omega⟩
    let i₁ := e ⟨1, by omega⟩
    let i₂ := e ⟨2, by omega⟩
    have h01 : i₀ ≠ i₁ := fun h ↦ by have := congrArg (Fin.val ∘ e.symm) h; simp [i₀, i₁] at this
    have h02 : i₀ ≠ i₂ := fun h ↦ by have := congrArg (Fin.val ∘ e.symm) h; simp [i₀, i₂] at this
    have h12 : i₁ ≠ i₂ := fun h ↦ by have := congrArg (Fin.val ∘ e.symm) h; simp [i₁, i₂] at this
    have h3 : IsThreeSlotIndependent ℝ h₀ g₀ :=
      ⟨i₀, i₁, i₂, h01, h02, h12, hnc i₀, hnc i₁, hnc i₂⟩
    rw [stdRankTwo_def, mem_smoothLocusOfDim_iff]
    exact isSmoothPointOfDim_add_coordSegreMap_of_threeSlotIndependent hh₀ hg₀ h3

/-- Nonemptiness of the `rankTwoDim κ`-dimensional smooth locus of `coordSigmaLocus ℝ κ 2` whenever
$|\iota| \ge 2$ and $|\kappa_i| \ge 2$ for every $i \in \iota$. -/
public theorem nonempty_smoothLocusOfDim_coordSigmaLocus_two
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {κ : ι → Type*} [∀ i, Fintype (κ i)]
    (hι : 2 ≤ Fintype.card ι) (hκ : ∀ i, 2 ≤ Fintype.card (κ i)) :
    (smoothLocusOfDim (rankTwoDim κ) (coordSigmaLocus ℝ κ 2)).Nonempty := by
  classical
  choose a b hab using fun i ↦ Fintype.exists_pair_of_one_lt_card (hκ i)
  exact ⟨stdRankTwo ℝ κ a b, stdRankTwoTensor_mem_smoothLocusOfDim hι hab⟩

/-- Nonemptiness of the `rankTwoDim κ`-dimensional smooth locus of the Euclidean secant locus
`euclideanCoordEquiv κ '' coordSigmaLocus ℝ κ 2` whenever $|\iota| \ge 2$ and $|\kappa_i| \ge 2$
for every $i \in \iota$. -/
public theorem nonempty_smoothLocusOfDim_euclideanSigmaLocus_two
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {κ : ι → Type*} [∀ i, Fintype (κ i)]
    (hι : 2 ≤ Fintype.card ι) (hκ : ∀ i, 2 ≤ Fintype.card (κ i)) :
    (smoothLocusOfDim (rankTwoDim κ)
      (euclideanCoordEquiv κ '' coordSigmaLocus ℝ κ 2)).Nonempty := by
  rw [smoothLocusOfDim_image]
  exact (nonempty_smoothLocusOfDim_coordSigmaLocus_two hι hκ).image _

end CayleySmoothChartAndLocusInclusions

/-! ### Unified rank-two secant geometry for all $|\iota| \ge 2$ -/

section UnifiedRankTwoSecantGeometry

/-- The `rankTwoDim κ`-dimensional smooth locus of `coordSigmaLocus ℝ κ 2` is a smooth embedded
`rankTwoDim κ`-dimensional submanifold of `(∀ i, κ i) → ℝ`. -/
public theorem isSmoothSubmanifold_smoothLocusOfDim_coordSigmaLocus_two
    {ι : Type*} [Fintype ι] [DecidableEq ι] (κ : ι → Type*) [∀ i, Fintype (κ i)] :
    IsSmoothSubmanifold (rankTwoDim κ)
      (smoothLocusOfDim (rankTwoDim κ) (coordSigmaLocus ℝ κ 2)) :=
  isSmoothSubmanifold_smoothLocusOfDim (rankTwoDim κ) (coordSigmaLocus ℝ κ 2)

/-- The `rankTwoDim κ`-dimensional smooth locus of `euclideanCoordEquiv κ '' coordSigmaLocus ℝ κ 2`
is a smooth embedded `rankTwoDim κ`-dimensional submanifold of `EuclideanSpace ℝ (∀ i, κ i)`. -/
public theorem isSmoothSubmanifold_smoothLocusOfDim_euclideanSigmaLocus_two
    {ι : Type*} [Fintype ι] [DecidableEq ι] (κ : ι → Type*) [∀ i, Fintype (κ i)] :
    IsSmoothSubmanifold (rankTwoDim κ)
      (smoothLocusOfDim (rankTwoDim κ) (euclideanCoordEquiv κ '' coordSigmaLocus ℝ κ 2)) :=
  isSmoothSubmanifold_smoothLocusOfDim (rankTwoDim κ)
    (euclideanCoordEquiv κ '' coordSigmaLocus ℝ κ 2)

/-- The `rankTwoDim κ`-dimensional smooth locus of `coordSigmaLocus ℝ κ 2` is locally closed in
`(∀ i, κ i) → ℝ`. -/
public theorem isLocallyClosed_smoothLocusOfDim_coordSigmaLocus_two
    {ι : Type*} [Fintype ι] [DecidableEq ι] (κ : ι → Type*) [∀ i, Fintype (κ i)] :
    IsLocallyClosed (smoothLocusOfDim (rankTwoDim κ) (coordSigmaLocus ℝ κ 2)) :=
  isLocallyClosed_smoothLocusOfDim (rankTwoDim κ) (coordSigmaLocus ℝ κ 2)

/-- The `rankTwoDim κ`-dimensional smooth locus of `euclideanCoordEquiv κ '' coordSigmaLocus ℝ κ 2`
is locally closed in `EuclideanSpace ℝ (∀ i, κ i)`. -/
public theorem isLocallyClosed_smoothLocusOfDim_euclideanSigmaLocus_two
    {ι : Type*} [Fintype ι] [DecidableEq ι] (κ : ι → Type*) [∀ i, Fintype (κ i)] :
    IsLocallyClosed
      (smoothLocusOfDim (rankTwoDim κ) (euclideanCoordEquiv κ '' coordSigmaLocus ℝ κ 2)) :=
  isLocallyClosed_smoothLocusOfDim (rankTwoDim κ)
    (euclideanCoordEquiv κ '' coordSigmaLocus ℝ κ 2)

/-- For all $|\iota| \ge 2$ and $|\kappa_i| \ge 2$, the `rankTwoDim κ`-dimensional smooth locus of
`coordSigmaLocus ℝ κ 2` has exact Hausdorff dimension `rankTwoDim κ`. -/
public theorem dimH_smoothLocusOfDim_coordSigmaLocus_two_eq
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {κ : ι → Type*} [∀ i, Fintype (κ i)]
    (hι : 2 ≤ Fintype.card ι) (hκ : ∀ i, 2 ≤ Fintype.card (κ i)) :
    dimH (smoothLocusOfDim (rankTwoDim κ) (coordSigmaLocus ℝ κ 2)) = rankTwoDim κ :=
  dimH_smoothLocusOfDim_eq (nonempty_smoothLocusOfDim_coordSigmaLocus_two hι hκ)

/-- For all $|\iota| \ge 2$ and $|\kappa_i| \ge 2$, the `rankTwoDim κ`-dimensional smooth locus of
`euclideanCoordEquiv κ '' coordSigmaLocus ℝ κ 2` has exact Hausdorff dimension `rankTwoDim κ`. -/
public theorem dimH_smoothLocusOfDim_euclideanSigmaLocus_two_eq
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {κ : ι → Type*} [∀ i, Fintype (κ i)]
    (hι : 2 ≤ Fintype.card ι) (hκ : ∀ i, 2 ≤ Fintype.card (κ i)) :
    dimH (smoothLocusOfDim (rankTwoDim κ)
      (euclideanCoordEquiv κ '' coordSigmaLocus ℝ κ 2)) = rankTwoDim κ := by
  rw [smoothLocusOfDim_image, (euclideanCoordEquiv κ).dimH_image,
    dimH_smoothLocusOfDim_coordSigmaLocus_two_eq hι hκ]

/-- Unified Hausdorff dimension of `coordSigmaLocus ℝ κ 2`: for all $|\iota| \ge 2$ and
$|\kappa_i| \ge 2$, $\dim_{\mathrm{H}} \Sigma_2(\kappa) = d_2(\kappa)$. -/
public theorem dimH_coordSigmaLocus_two_eq
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {κ : ι → Type*} [∀ i, Fintype (κ i)]
    (hι : 2 ≤ Fintype.card ι) (hκ : ∀ i, 2 ≤ Fintype.card (κ i)) :
    dimH (coordSigmaLocus ℝ κ 2) = rankTwoDim κ := by
  rcases eq_or_lt_of_le hι with h2 | hgt
  · exact dimH_coordSigmaLocus_two_of_card_eq_two h2.symm hκ
  · have : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
    have hunion : coordSigmaLocus ℝ κ 2 =
        smoothLocusOfDim (rankTwoDim κ) (coordSigmaLocus ℝ κ 2) ∪
          coordCollinearDecompLocus ℝ κ := by
      ext T
      constructor
      · intro hT
        by_cases hcol : T ∈ coordCollinearDecompLocus ℝ κ
        · exact Or.inr hcol
        · exact Or.inl (coordSigmaLocus_two_diff_collinear_subset_smoothLocusOfDim hι ⟨hT, hcol⟩)
      · rintro (hsm | hcol)
        · exact smoothLocusOfDim_subset _ _ hsm
        · exact coordCollinearDecompLocus_subset_coordSigmaLocus_two hcol
    rw [hunion, dimH_union, dimH_smoothLocusOfDim_coordSigmaLocus_two_eq hι hκ, max_eq_left]
    exact (dimH_coordCollinearDecompLocus_lt_rankTwoDim hgt hκ).le

/-- Unified Hausdorff dimension of the Euclidean secant locus
`euclideanCoordEquiv κ '' coordSigmaLocus ℝ κ 2`: for all $|\iota| \ge 2$ and $|\kappa_i| \ge 2$,
its Hausdorff dimension equals `rankTwoDim κ`. -/
public theorem dimH_euclideanSigmaLocus_two_eq
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {κ : ι → Type*} [∀ i, Fintype (κ i)]
    (hι : 2 ≤ Fintype.card ι) (hκ : ∀ i, 2 ≤ Fintype.card (κ i)) :
    dimH (euclideanCoordEquiv κ '' coordSigmaLocus ℝ κ 2) = rankTwoDim κ := by
  rw [(euclideanCoordEquiv κ).dimH_image, dimH_coordSigmaLocus_two_eq hι hκ]

/-- Unified strict singular-locus Hausdorff dimension bound: for all $|\iota| \ge 2$ and
$|\kappa_i| \ge 2$, the `rankTwoDim κ`-dimensional singular locus of `coordSigmaLocus ℝ κ 2` has
Hausdorff dimension strictly smaller than `dimH (coordSigmaLocus ℝ κ 2)`. -/
public theorem dimH_singularLocusOfDim_coordSigmaLocus_two_lt
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {κ : ι → Type*} [∀ i, Fintype (κ i)]
    (hι : 2 ≤ Fintype.card ι) (hκ : ∀ i, 2 ≤ Fintype.card (κ i)) :
    dimH (singularLocusOfDim (rankTwoDim κ) (coordSigmaLocus ℝ κ 2)) <
      dimH (coordSigmaLocus ℝ κ 2) := by
  rcases eq_or_lt_of_le hι with h2 | hgt
  · exact dimH_singularLocusOfDim_lt_of_card_eq_two h2.symm hκ
  · rw [dimH_coordSigmaLocus_two_eq hι hκ]
    exact (dimH_mono (singularLocusOfDim_coordSigmaLocus_two_subset_collinear hι)).trans_lt
      (dimH_coordCollinearDecompLocus_lt_rankTwoDim hgt hκ)

/-- Unified strict singular-locus Hausdorff dimension bound in Euclidean space: for all
$|\iota| \ge 2$ and $|\kappa_i| \ge 2$, the `rankTwoDim κ`-dimensional singular locus of
`euclideanCoordEquiv κ '' coordSigmaLocus ℝ κ 2` has Hausdorff dimension strictly smaller than
`dimH (euclideanCoordEquiv κ '' coordSigmaLocus ℝ κ 2)`. -/
public theorem dimH_singularLocusOfDim_euclideanSigmaLocus_two_lt
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {κ : ι → Type*} [∀ i, Fintype (κ i)]
    (hι : 2 ≤ Fintype.card ι) (hκ : ∀ i, 2 ≤ Fintype.card (κ i)) :
    dimH (singularLocusOfDim (rankTwoDim κ)
      (euclideanCoordEquiv κ '' coordSigmaLocus ℝ κ 2)) <
      dimH (euclideanCoordEquiv κ '' coordSigmaLocus ℝ κ 2) := by
  rw [singularLocusOfDim_image, (euclideanCoordEquiv κ).dimH_image,
    (euclideanCoordEquiv κ).dimH_image]
  exact dimH_singularLocusOfDim_coordSigmaLocus_two_lt hι hκ

end UnifiedRankTwoSecantGeometry

/-! ### Uniform-factor specializations for `ι = Fin K` and `κ = fun _ ↦ Fin S` -/

section UniformFactorSpecializations

/-- Uniform-factor Hausdorff dimension for $S \times S$ matrices ($K = 2$, $S \ge 2$):
$\dim_{\mathrm{H}} \Sigma_2(\mathrm{Fin}\,2 \mapsto \mathrm{Fin}\,S) = 4(S - 1)$. -/
public theorem dimH_coordSigmaLocus_two_const_two {S : ℕ} (hS : 2 ≤ S) :
    dimH (coordSigmaLocus ℝ (fun _ : Fin 2 ↦ Fin S) 2) = (4 * (S - 1) : ℕ) := by
  rw [dimH_coordSigmaLocus_two_eq (by simp) (fun _ ↦ by simpa using hS), rankTwoDim_const_two]

/-- Uniform-factor Euclidean Hausdorff dimension for $S \times S$ matrices ($K = 2$, $S \ge 2$):
$\dim_{\mathrm{H}} (E_\kappa(\Sigma_2(\mathrm{Fin}\,2 \mapsto \mathrm{Fin}\,S))) = 4(S - 1)$. -/
public theorem dimH_euclideanSigmaLocus_two_const_two {S : ℕ} (hS : 2 ≤ S) :
    dimH (euclideanCoordEquiv (fun _ : Fin 2 ↦ Fin S) ''
      coordSigmaLocus ℝ (fun _ : Fin 2 ↦ Fin S) 2) = (4 * (S - 1) : ℕ) := by
  rw [dimH_euclideanSigmaLocus_two_eq (by simp) (fun _ ↦ by simpa using hS), rankTwoDim_const_two]

/-- Uniform-factor Hausdorff dimension for order-$K$ tensors of size $S$ ($K > 2$, $S \ge 2$):
$\dim_{\mathrm{H}} \Sigma_2(\mathrm{Fin}\,K \mapsto \mathrm{Fin}\,S) = 2K(S - 1) + 2$. -/
public theorem dimH_coordSigmaLocus_two_const_of_two_lt {K S : ℕ} (hK : 2 < K) (hS : 2 ≤ S) :
    dimH (coordSigmaLocus ℝ (fun _ : Fin K ↦ Fin S) 2) = (2 * K * (S - 1) + 2 : ℕ) := by
  rw [dimH_coordSigmaLocus_two_eq (by simpa using hK.le) (fun _ ↦ by simpa using hS),
    rankTwoDim_const_of_ne_two (Nat.ne_of_gt hK)]

/-- Uniform-factor Euclidean Hausdorff dimension for order-$K$ tensors of size $S$ ($K > 2$,
$S \ge 2$):
$\dim_{\mathrm{H}} (E_\kappa(\Sigma_2(\mathrm{Fin}\,K \mapsto \mathrm{Fin}\,S))) =
2K(S - 1) + 2$. -/
public theorem dimH_euclideanSigmaLocus_two_const_of_two_lt {K S : ℕ} (hK : 2 < K) (hS : 2 ≤ S) :
    dimH (euclideanCoordEquiv (fun _ : Fin K ↦ Fin S) ''
      coordSigmaLocus ℝ (fun _ : Fin K ↦ Fin S) 2) = (2 * K * (S - 1) + 2 : ℕ) := by
  rw [dimH_euclideanSigmaLocus_two_eq (by simpa using hK.le) (fun _ ↦ by simpa using hS),
    rankTwoDim_const_of_ne_two (Nat.ne_of_gt hK)]

end UniformFactorSpecializations

end PiTensorProduct
