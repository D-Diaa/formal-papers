/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.CStarAlgebra.MatrixCoeffPosDefGNS.PositiveDefiniteGNS
public import PaperLib.Analysis.LocallyCompactQuantumGroups.HilbertTensor.Basic
public import PaperLib.RepresentationTheory.Continuous.WeakContainment.Basic
public import TauCeti.RepresentationTheory.Continuous.Unitary.HilbertSum

import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Topology.Algebra.Group.Basic
import TauCeti.RepresentationTheory.Continuous.InvariantComplement

/-!
# Weak Containment Operations: Direct Sums, Tensor Products, and Cyclic Reduction

This module develops inner Hilbert tensor products of continuous representations, strong continuity
of Hilbert direct sums and tensor products, Zimmer--Fell weak containment `WeaklyContained`, its
equivalence with Gram-matrix weak containment `ContRepresentation.WeaklyContained`, and
simultaneous finite-block matrix-coefficient approximation on cyclic subspaces and arbitrary
Hilbert spaces.

All results are proved unconditionally under standard Lean axioms.

## Main definitions

* `PaperLib.RepresentationTheory.FellUnitaryDualTop.tensorRep`: inner Hilbert tensor product
  representation `π₁ ⊗ π₂` acting on `HilbertTensor ℂ H₁ H₂` (implemented via
  `ContRepresentation.hilbertTensor`).
* `PaperLib.RepresentationTheory.FellUnitaryDualTop.WeaklyContained`: Zimmer--Fell weak
  containment `π ≺ σ` via compact-uniform approximation of diagonal matrix coefficients by finite
  sums of diagonal matrix coefficients of `σ`.

## Main results

* `PaperLib.RepresentationTheory.FellUnitaryDualTop.tensorRep_eq_hilbertTensor`,
  `PaperLib.RepresentationTheory.FellUnitaryDualTop.isUnitary_tensorRep`,
  `PaperLib.RepresentationTheory.FellUnitaryDualTop.isStronglyContinuousRep_tensorRep`:
  identification with `ContRepresentation.hilbertTensor`, unitarity, and strong continuity of inner
  Hilbert tensor product representations.
* `PaperLib.RepresentationTheory.FellUnitaryDualTop.diagMatrixCoeff_hilbertSum_single`,
  `PaperLib.RepresentationTheory.FellUnitaryDualTop.exists_finset_hilbertSum_diag_sub_lt`,
  `PaperLib.RepresentationTheory.FellUnitaryDualTop.isStronglyContinuousRep_hilbertSum`: diagonal
  matrix coefficients, uniform finite truncation, and strong continuity of Hilbert direct sums.
* `PaperLib.RepresentationTheory.FellUnitaryDualTop.WeaklyContained.refl`,
  `PaperLib.RepresentationTheory.FellUnitaryDualTop.WeaklyContained.trans`,
  `PaperLib.RepresentationTheory.FellUnitaryDualTop.weaklyContained_of_isUnitarilyEquivRep`:
  preorder structure and unitary-equivalence invariance of `WeaklyContained`.
* `PaperLib.RepresentationTheory.FellUnitaryDualTop.weaklyContained_hilbertSum_of_mem`,
  `PaperLib.RepresentationTheory.FellUnitaryDualTop.weaklyContained_hilbertSum_left`,
  `PaperLib.RepresentationTheory.FellUnitaryDualTop.weaklyContained_hilbertSum_mono`: Hilbert
  direct-sum functoriality and monotonicity of `WeaklyContained`.
* `PaperLib.RepresentationTheory.FellUnitaryDualTop.WeaklyContained.of_contRepresentation`,
  `PaperLib.RepresentationTheory.FellUnitaryDualTop.WeaklyContained.toContRepresentation`, and
  `weaklyContained_iff_contRepresentation_weaklyContained` (in the same namespace):
  equivalence between diagonal `WeaklyContained` and Gram-matrix
  `ContRepresentation.WeaklyContained` for unitary representations.
* `PaperLib.RepresentationTheory.FellUnitaryDualTop.weaklyContained_cyclic_iff`,
  `PaperLib.RepresentationTheory.FellUnitaryDualTop.weaklyContained_tensorRep_left`,
  `PaperLib.RepresentationTheory.FellUnitaryDualTop.isUnitarilyEquivRep_tensorRep_comm`,
  `PaperLib.RepresentationTheory.FellUnitaryDualTop.weaklyContained_tensorRep`: cyclic-vector
  reduction, tensor-swap unitary equivalence, and tensor-product monotonicity of `WeaklyContained`.

## References

* B. Bekka, P. de la Harpe, and A. Valette, *Kazhdan's Property (T)*, New Mathematical
  Monographs 11, Cambridge University Press, 2008, Appendix F.
* R. J. Zimmer, *Ergodic Theory and Semisimple Groups*, Birkhäuser, 1984, Chapter 7.
* J. Dixmier, *C\*-Algebras*, North-Holland, 1977, Chapter 18.

## Tags

unitary representation, Hilbert tensor product, Hilbert direct sum, weak containment, Fell topology
-/

public section

open Filter Set Topology
open RepresentationTheory.FellUnitaryDualTop
open scoped ComplexOrder InnerProductSpace

namespace PaperLib.RepresentationTheory.FellUnitaryDualTop

section TensorAndSumReps

variable {G H₁ H₂ : Type*} [Group G]
  [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂]

/-- Inner Hilbert tensor product representation $\pi_1 \otimes \pi_2$ acting on
`HilbertTensor ℂ H₁ H₂`, implemented via `ContRepresentation.hilbertTensor`. -/
noncomputable def tensorRep (π₁ : ContRepresentation ℂ G H₁) (π₂ : ContRepresentation ℂ G H₂) :
    ContRepresentation ℂ G (HilbertTensor ℂ H₁ H₂) :=
  π₁.hilbertTensor π₂

/-- Identification of `tensorRep` with `ContRepresentation.hilbertTensor`. -/
theorem tensorRep_eq_hilbertTensor (π₁ : ContRepresentation ℂ G H₁)
    (π₂ : ContRepresentation ℂ G H₂) :
    tensorRep π₁ π₂ = π₁.hilbertTensor π₂ := by rfl

/-- Definitional unfolding of `tensorRep`. -/
lemma tensorRep_def (π₁ : ContRepresentation ℂ G H₁) (π₂ : ContRepresentation ℂ G H₂) :
    tensorRep π₁ π₂ =
      ContRepresentation.ofMonoidHom
        { toFun := fun g ↦ HilbertTensor.mapL (π₁ g) (π₂ g)
          map_one' := by simp [HilbertTensor.mapL_one_one]
          map_mul' := fun g h ↦ by simp [map_mul, HilbertTensor.mapL_mul] } :=
  ContRepresentation.hilbertTensor_def π₁ π₂

/-- Evaluation of `tensorRep π₁ π₂` at `g : G`. -/
@[simp, grind =]
theorem tensorRep_apply (π₁ : ContRepresentation ℂ G H₁) (π₂ : ContRepresentation ℂ G H₂)
    (g : G) :
    tensorRep π₁ π₂ g = HilbertTensor.mapL (π₁ g) (π₂ g) :=
  ContRepresentation.hilbertTensor_apply π₁ π₂ g

/-- Action of `tensorRep π₁ π₂` on a completed elementary tensor. -/
@[grind =]
theorem tensorRep_apply_tmul (π₁ : ContRepresentation ℂ G H₁) (π₂ : ContRepresentation ℂ G H₂)
    (g : G) (v : H₁) (w : H₂) :
    tensorRep π₁ π₂ g (HilbertTensor.tmul ℂ v w) = HilbertTensor.tmul ℂ (π₁ g v) (π₂ g w) :=
  ContRepresentation.hilbertTensor_tmul π₁ π₂ g v w

/-- The inner Hilbert tensor product of two unitary representations is unitary. -/
theorem isUnitary_tensorRep
    {π₁ : ContRepresentation ℂ G H₁} {π₂ : ContRepresentation ℂ G H₂}
    (hπ₁ : π₁.IsUnitary) (hπ₂ : π₂.IsUnitary) : (tensorRep π₁ π₂).IsUnitary :=
  hπ₁.hilbertTensor hπ₂

/-- Diagonal matrix coefficient of `tensorRep π₁ π₂` at an elementary tensor factors as the
product of factor diagonal matrix coefficients. -/
@[simp, grind =]
theorem diagMatrixCoeff_tensorRep_tmul (π₁ : ContRepresentation ℂ G H₁)
    (π₂ : ContRepresentation ℂ G H₂) (v : H₁) (w : H₂) (g : G) :
    diagMatrixCoeff (tensorRep π₁ π₂) (HilbertTensor.tmul ℂ v w) g =
      diagMatrixCoeff π₁ v g * diagMatrixCoeff π₂ w g := by
  simp only [diagMatrixCoeff_apply, tensorRep_eq_hilbertTensor,
    ContRepresentation.inner_hilbertTensor_tmul]

private lemma diagMatrixCoeff_sub_le {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] {π : ContRepresentation ℂ G H} (hπ : π.IsUnitary)
    (ξ ξ₀ : H) (g : G) :
    ‖diagMatrixCoeff π ξ g - diagMatrixCoeff π ξ₀ g‖ ≤ ‖ξ - ξ₀‖ * (‖ξ‖ + ‖ξ₀‖) := by
  have hsp : diagMatrixCoeff π ξ g - diagMatrixCoeff π ξ₀ g =
      ⟪π g (ξ - ξ₀), ξ⟫_ℂ + ⟪π g ξ₀, ξ - ξ₀⟫_ℂ := by
    simp only [diagMatrixCoeff_apply, map_sub, inner_sub_left, inner_sub_right]; ring
  rw [hsp]
  calc ‖⟪π g (ξ - ξ₀), ξ⟫_ℂ + ⟪π g ξ₀, ξ - ξ₀⟫_ℂ‖
      ≤ ‖π g (ξ - ξ₀)‖ * ‖ξ‖ + ‖π g ξ₀‖ * ‖ξ - ξ₀‖ :=
        (norm_add_le _ _).trans (add_le_add (norm_inner_le_norm _ _) (norm_inner_le_norm _ _))
    _ = ‖ξ - ξ₀‖ * (‖ξ‖ + ‖ξ₀‖) := by rw [hπ.norm_map, hπ.norm_map]; ring

/-- Equivalence between `IsStronglyContinuousRep` and `ContRepresentation.IsStronglyContinuous`. -/
theorem isStronglyContinuousRep_iff_contRepresentation_isStronglyContinuous
    [TopologicalSpace G] {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (π : ContRepresentation ℂ G H) :
    IsStronglyContinuousRep π ↔ π.IsStronglyContinuous := by
  rw [isStronglyContinuousRep_iff, ContRepresentation.isStronglyContinuous_iff]

/-- The inner Hilbert tensor product of two strongly continuous unitary representations is
strongly continuous. -/
theorem isStronglyContinuousRep_tensorRep [TopologicalSpace G]
    {π₁ : ContRepresentation ℂ G H₁} {π₂ : ContRepresentation ℂ G H₂}
    (hπ₁ : π₁.IsUnitary) (hπ₂ : π₂.IsUnitary)
    (hc₁ : IsStronglyContinuousRep π₁) (hc₂ : IsStronglyContinuousRep π₂) :
    IsStronglyContinuousRep (tensorRep π₁ π₂) :=
  (isStronglyContinuousRep_iff_contRepresentation_isStronglyContinuous _).mpr
    (ContRepresentation.IsStronglyContinuous.hilbertTensor hπ₁ hπ₂
      ((isStronglyContinuousRep_iff_contRepresentation_isStronglyContinuous _).mp hc₁)
      ((isStronglyContinuousRep_iff_contRepresentation_isStronglyContinuous _).mp hc₂))

private lemma exists_finset_lp_trunc_lt {ι : Type*} [DecidableEq ι] {H : ι → Type*}
    [∀ i, NormedAddCommGroup (H i)]
    (x : lp H 2) {δ : ℝ} (hδ : 0 < δ) :
    ∃ s : Finset ι, ‖x - ∑ i ∈ s, lp.single 2 i (x i)‖ < δ ∧
      ‖∑ i ∈ s, lp.single 2 i (x i)‖ ≤ ‖x‖ := by
  have h2pos : (0 : ℝ) < (2 : ENNReal).toReal := by norm_num
  have hsum : HasSum (fun i : ι ↦ ‖x i‖ ^ 2) (‖x‖ ^ 2) := by
    simpa [ENNReal.toReal_ofNat] using lp.hasSum_norm h2pos x
  obtain ⟨s, hs⟩ := Metric.tendsto_atTop.mp hsum (δ ^ 2) (by positivity)
  let x₀ : lp H 2 := ∑ i ∈ s, lp.single 2 i (x i)
  have hx₀_coord : ∀ i : ι, x₀ i = if i ∈ s then x i else 0 := fun i ↦ by
    simp only [x₀, lp.coeFn_sum, Finset.sum_apply, lp.single_apply]
    by_cases hi : i ∈ s
    · simp only [hi, ↓reduceIte]
      rw [Finset.sum_eq_single i]
      · exact Pi.single_eq_same i (x i)
      · intro c _ hci; exact Pi.single_eq_of_ne hci.symm (x c)
      · intro hni; exact (hni hi).elim
    · simp only [hi, ↓reduceIte]
      exact Finset.sum_eq_zero fun c hc ↦
        Pi.single_eq_of_ne (ne_of_mem_of_not_mem hc hi).symm (x c)
  have hdiff_sq : ‖x - x₀‖ ^ 2 < δ ^ 2 := by
    have hsub : HasSum (fun i : ι ↦ ‖(x - x₀) i‖ ^ 2) (‖x - x₀‖ ^ 2) := by
      simpa [ENNReal.toReal_ofNat] using lp.hasSum_norm h2pos (x - x₀)
    have hEq : ‖x - x₀‖ ^ 2 = ‖x‖ ^ 2 - ∑ i ∈ s, ‖x i‖ ^ 2 := by
      have hfin : HasSum (fun i : ι ↦ if i ∈ s then ‖x i‖ ^ 2 else 0) (∑ i ∈ s, ‖x i‖ ^ 2) := by
        refine tendsto_atTop_of_eventually_const (i₀ := s) fun t ht ↦ ?_
        rw [Finset.sum_ite_mem, Finset.inter_eq_right.mpr ht]
      have h2 := hsum.sub hfin
      have hfun : (fun i : ι ↦ ‖x i‖ ^ 2 - if i ∈ s then ‖x i‖ ^ 2 else 0) =
          fun i : ι ↦ ‖(x - x₀) i‖ ^ 2 := by
        ext i; change _ = ‖x i - x₀ i‖ ^ 2; rw [hx₀_coord i]; split_ifs <;> simp
      rw [hfun] at h2; exact hsub.unique h2
    have hlt := hs s Finset.Subset.rfl; rw [Real.dist_eq, abs_lt] at hlt; linarith
  have hle_sq : ‖x₀‖ ^ 2 ≤ ‖x‖ ^ 2 := by
    have h0 : HasSum (fun i : ι ↦ ‖x₀ i‖ ^ 2) (‖x₀‖ ^ 2) := by
      simpa [ENNReal.toReal_ofNat] using lp.hasSum_norm h2pos x₀
    exact le_of_tendsto_of_tendsto h0 hsum (Filter.Eventually.of_forall fun t ↦
      Finset.sum_le_sum fun i _ ↦ by rw [hx₀_coord i]; split_ifs <;> simp)
  exact ⟨s, by nlinarith [norm_nonneg (x - x₀)], by nlinarith [norm_nonneg x₀, norm_nonneg x]⟩

/-- Diagonal matrix coefficient of a Hilbert direct sum on a single coordinate vector. -/
@[simp, grind =]
theorem diagMatrixCoeff_hilbertSum_single {ι : Type*} [DecidableEq ι] {H : ι → Type*}
    [∀ i, NormedAddCommGroup (H i)] [∀ i, InnerProductSpace ℂ (H i)]
    (π : ∀ i, ContRepresentation ℂ G (H i)) (hπ : ∀ i, (π i).IsUnitary)
    (i : ι) (v : H i) (g : G) :
    diagMatrixCoeff (ContRepresentation.hilbertSum π hπ) (lp.single 2 i v) g =
      diagMatrixCoeff (π i) v g := by
  simp only [diagMatrixCoeff_apply, ContRepresentation.hilbertSum_apply_single]
  rw [lp.inner_eq_tsum, tsum_eq_single i]
  · simp [lp.single_apply]
  · intro j hj; simp [lp.single_apply, hj]

/-- Every diagonal matrix coefficient of a Hilbert direct sum is approximated uniformly on `G`
by a finite sum of summand diagonal matrix coefficients. -/
theorem exists_finset_hilbertSum_diag_sub_lt {ι : Type*} {H : ι → Type*}
    [∀ i, NormedAddCommGroup (H i)] [∀ i, InnerProductSpace ℂ (H i)]
    (π : ∀ i, ContRepresentation ℂ G (H i)) (hπ : ∀ i, (π i).IsUnitary)
    (ξ : lp H 2) {ε : ℝ} (hε : 0 < ε) :
    ∃ s : Finset ι, ∀ g : G,
      ‖diagMatrixCoeff (ContRepresentation.hilbertSum π hπ) ξ g -
        ∑ i ∈ s, diagMatrixCoeff (π i) (ξ i) g‖ < ε := by
  classical
  have hunit := ContRepresentation.isUnitary_hilbertSum (π := π) (hπ := hπ)
  obtain ⟨s, hdiff, hle⟩ :=
    exists_finset_lp_trunc_lt ξ (δ := ε / (2 * (2 * ‖ξ‖ + 1))) (by positivity)
  let ξ₀ : lp H 2 := ∑ i ∈ s, lp.single 2 i (ξ i)
  refine ⟨s, fun g ↦ ?_⟩
  have hdiag : diagMatrixCoeff (ContRepresentation.hilbertSum π hπ) ξ₀ g =
      ∑ i ∈ s, diagMatrixCoeff (π i) (ξ i) g := by
    simp only [diagMatrixCoeff_apply, ξ₀, map_sum, ContRepresentation.hilbertSum_apply_single,
      sum_inner, inner_sum]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [Finset.sum_eq_single i]
    · simpa only [diagMatrixCoeff_apply, ContRepresentation.hilbertSum_apply_single] using
        diagMatrixCoeff_hilbertSum_single π hπ i (ξ i) g
    · intro j _ hji
      rw [lp.inner_eq_tsum]
      convert tsum_zero (α := ℂ) (β := ι) using 1
      congr 1; funext k
      simp only [lp.single_apply]
      by_cases hki : k = i
      · subst hki; rw [Pi.single_eq_of_ne hji.symm, inner_zero_left]
      · rw [Pi.single_eq_of_ne hki, inner_zero_right]
    · intro hni; exact (hni hi).elim
  rw [← hdiag]
  calc ‖diagMatrixCoeff (ContRepresentation.hilbertSum π hπ) ξ g -
          diagMatrixCoeff (ContRepresentation.hilbertSum π hπ) ξ₀ g‖
      ≤ ‖ξ - ξ₀‖ * (‖ξ‖ + ‖ξ₀‖) := diagMatrixCoeff_sub_le hunit ξ ξ₀ g
    _ ≤ ‖ξ - ξ₀‖ * (2 * ‖ξ‖ + 1) := mul_le_mul_of_nonneg_left (by linarith) (norm_nonneg _)
    _ < (ε / (2 * (2 * ‖ξ‖ + 1))) * (2 * ‖ξ‖ + 1) :=
        mul_lt_mul_of_pos_right hdiff (by positivity)
    _ = ε / 2 := by field_simp
    _ < ε := by linarith

/-- The Hilbert direct sum of a family of strongly continuous unitary representations is strongly
continuous. -/
theorem isStronglyContinuousRep_hilbertSum [TopologicalSpace G]
    {ι : Type*} {H : ι → Type*} [∀ i, NormedAddCommGroup (H i)]
    [∀ i, InnerProductSpace ℂ (H i)]
    (π : ∀ i, ContRepresentation ℂ G (H i)) (hπ : ∀ i, (π i).IsUnitary)
    (hc : ∀ i, IsStronglyContinuousRep (π i)) :
    IsStronglyContinuousRep (ContRepresentation.hilbertSum π hπ) :=
  (isStronglyContinuousRep_iff_contRepresentation_isStronglyContinuous _).mpr
    (ContRepresentation.IsStronglyContinuous.hilbertSum hπ fun i ↦
      (isStronglyContinuousRep_iff_contRepresentation_isStronglyContinuous _).mp (hc i))

end TensorAndSumReps

/-! ### Zimmer-Fell weak containment -/

section WeakContainment

variable {G : Type*} [Group G]

private lemma finset_card_mul_div_two_add_one_le (N : ℕ) {ε : ℝ} (hε : 0 < ε) :
    (N : ℝ) * (ε / (2 * ((N : ℝ) + 1))) ≤ ε / 2 := by
  have hpos : (0 : ℝ) < 2 * ((N : ℝ) + 1) := by positivity
  rw [mul_div_assoc', div_le_div_iff₀ hpos (by norm_num : (0 : ℝ) < 2)]
  nlinarith

private lemma sum_sigma_equiv_diagMatrixCoeff {ι H : Type*} [Fintype ι]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (τ : ContRepresentation ℂ G H) (m : ι → ℕ) (ζ : ∀ i, Fin (m i) → H)
    (e : (Σ i : ι, Fin (m i)) ≃ Fin (Fintype.card (Σ i : ι, Fin (m i)))) (g : G) :
    (∑ k : Fin (Fintype.card (Σ i : ι, Fin (m i))),
      diagMatrixCoeff τ (ζ (e.symm k).1 (e.symm k).2) g) =
      ∑ i : ι, ∑ j : Fin (m i), diagMatrixCoeff τ (ζ i j) g := by
  rw [← Fintype.sum_sigma (fun p : Σ i : ι, Fin (m i) ↦ diagMatrixCoeff τ (ζ p.1 p.2) g)]
  exact (Fintype.sum_equiv e (fun p ↦ diagMatrixCoeff τ (ζ p.1 p.2) g)
    (fun k ↦ diagMatrixCoeff τ (ζ (e.symm k).1 (e.symm k).2) g)
    (fun p ↦ by rw [e.symm_apply_apply])).symm

private lemma inner_linearCombination_eq_sum_diagMatrixCoeff {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {π : ContRepresentation ℂ G H} (hπ : π.IsUnitary) (ξ : H) (g : G) (f₁ f₂ : G →₀ ℂ) :
    ⟪π g (Finsupp.linearCombination ℂ (fun h : G ↦ π h ξ) f₁),
      Finsupp.linearCombination ℂ (fun h : G ↦ π h ξ) f₂⟫_ℂ =
      ∑ p ∈ f₁.support, ∑ q ∈ f₂.support,
        starRingEnd ℂ (f₁ p) * f₂ q * diagMatrixCoeff π ξ (q⁻¹ * g * p) := by
  simp only [Finsupp.linearCombination_apply, Finsupp.sum, map_sum, map_smul,
    sum_inner, inner_sum, inner_smul_left, inner_smul_right]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
  have hinner : ⟪π g (π p ξ), π q ξ⟫_ℂ = diagMatrixCoeff π ξ (q⁻¹ * g * p) := by
    rw [hπ.inner_map_right]
    have hm1 : π g (π p ξ) = π (g * p) ξ := by rw [map_mul]; rfl
    have hm2 : π q⁻¹ (π (g * p) ξ) = π (q⁻¹ * g * p) ξ := by
      rw [mul_assoc, map_mul π q⁻¹ (g * p)]; rfl
    rw [hm1, hm2, diagMatrixCoeff_apply]
  rw [hinner]; ring

variable [TopologicalSpace G]

/-- Zimmer-Fell weak containment $\pi \prec \sigma$: every diagonal matrix coefficient of $\pi$
can be approximated uniformly on every compact subset $K \subseteq G$ by finite sums of diagonal
matrix coefficients of $\sigma$. -/
def WeaklyContained {H₁ H₂ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂]
    (π : ContRepresentation ℂ G H₁) (σ : ContRepresentation ℂ G H₂) : Prop :=
  ∀ (ξ : H₁) (K : Set G), IsCompact K → ∀ ε : ℝ, 0 < ε →
    ∃ (n : ℕ) (η : Fin n → H₂), ∀ g ∈ K,
      ‖diagMatrixCoeff π ξ g - ∑ i : Fin n, diagMatrixCoeff σ (η i) g‖ < ε

/-- Definitional unfolding of `WeaklyContained`. -/
lemma weaklyContained_def {H₁ H₂ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂]
    (π : ContRepresentation ℂ G H₁) (σ : ContRepresentation ℂ G H₂) :
    WeaklyContained π σ =
      ∀ (ξ : H₁) (K : Set G), IsCompact K → ∀ ε : ℝ, 0 < ε →
        ∃ (n : ℕ) (η : Fin n → H₂), ∀ g ∈ K,
          ‖diagMatrixCoeff π ξ g - ∑ i : Fin n, diagMatrixCoeff σ (η i) g‖ < ε := by rfl

/-- Characterization of `WeaklyContained`. -/
@[grind =]
theorem weaklyContained_iff {H₁ H₂ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂]
    (π : ContRepresentation ℂ G H₁) (σ : ContRepresentation ℂ G H₂) :
    WeaklyContained π σ ↔
      ∀ (ξ : H₁) (K : Set G), IsCompact K → ∀ ε : ℝ, 0 < ε →
        ∃ (n : ℕ) (η : Fin n → H₂), ∀ g ∈ K,
          ‖diagMatrixCoeff π ξ g - ∑ i : Fin n, diagMatrixCoeff σ (η i) g‖ < ε := by rfl

/-- Weak containment is reflexive. -/
theorem WeaklyContained.refl {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (π : ContRepresentation ℂ G H) : WeaklyContained π π := fun ξ _ _ _ hε ↦
  ⟨1, fun _ ↦ ξ, fun g _ ↦ by simpa using hε⟩

/-- Weak containment is transitive. -/
theorem WeaklyContained.trans {H₁ H₂ H₃ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂]
    [NormedAddCommGroup H₃] [InnerProductSpace ℂ H₃]
    {π : ContRepresentation ℂ G H₁} {σ : ContRepresentation ℂ G H₂}
    {τ : ContRepresentation ℂ G H₃}
    (h₁ : WeaklyContained π σ) (h₂ : WeaklyContained σ τ) : WeaklyContained π τ := by
  intro ξ K hK ε hε
  obtain ⟨n, η, hη⟩ := h₁ ξ K hK (ε / 2) (by positivity)
  choose m ζ hζ using fun i : Fin n ↦ h₂ (η i) K hK (ε / (2 * (n + 1))) (by positivity)
  let e : (Σ i : Fin n, Fin (m i)) ≃ Fin (Fintype.card (Σ i : Fin n, Fin (m i))) :=
    Fintype.equivFin _
  refine ⟨Fintype.card (Σ i : Fin n, Fin (m i)), fun k ↦ ζ (e.symm k).1 (e.symm k).2,
    fun g hg ↦ ?_⟩
  rw [sum_sigma_equiv_diagMatrixCoeff τ m ζ e g]
  calc ‖diagMatrixCoeff π ξ g - ∑ i : Fin n, ∑ j : Fin (m i), diagMatrixCoeff τ (ζ i j) g‖
      = ‖(diagMatrixCoeff π ξ g - ∑ i : Fin n, diagMatrixCoeff σ (η i) g) +
          ∑ i : Fin n,
            (diagMatrixCoeff σ (η i) g - ∑ j : Fin (m i), diagMatrixCoeff τ (ζ i j) g)‖ := by
        congr 1; simp [Finset.sum_sub_distrib]
    _ ≤ ‖diagMatrixCoeff π ξ g - ∑ i : Fin n, diagMatrixCoeff σ (η i) g‖ +
          ∑ i : Fin n,
            ‖diagMatrixCoeff σ (η i) g - ∑ j : Fin (m i), diagMatrixCoeff τ (ζ i j) g‖ :=
        (norm_add_le _ _).trans (add_le_add le_rfl (norm_sum_le _ _))
    _ < ε / 2 + ∑ _i : Fin n, (ε / (2 * (n + 1))) :=
        add_lt_add_of_lt_of_le (hη g hg) (Finset.sum_le_sum fun i _ ↦ (hζ i g hg).le)
    _ ≤ ε := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        linarith [finset_card_mul_div_two_add_one_le n hε]

/-- Unitarily equivalent representations are weakly contained in each other. -/
theorem weaklyContained_of_isUnitarilyEquivRep {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂]
    {π₁ : ContRepresentation ℂ G H₁} {π₂ : ContRepresentation ℂ G H₂}
    (h : IsUnitarilyEquivRep π₁ π₂) : WeaklyContained π₁ π₂ := by
  rcases (isUnitarilyEquivRep_iff π₁ π₂).mp h with ⟨U, hU⟩
  intro ξ _ _ _ hε
  refine ⟨1, fun _ ↦ U ξ, fun g _ ↦ ?_⟩
  have hEq : diagMatrixCoeff π₂ (U ξ) g = diagMatrixCoeff π₁ ξ g := by
    simp only [diagMatrixCoeff_apply, ← hU, U.inner_map_map]
  rw [Fin.sum_univ_one, hEq, sub_self, norm_zero]; exact hε

/-- Weak containment on the left is invariant under unitary equivalence. -/
theorem IsUnitarilyEquivRep.weaklyContained_left_iff {H₁ H₂ H₃ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂]
    [NormedAddCommGroup H₃] [InnerProductSpace ℂ H₃]
    {π₁ : ContRepresentation ℂ G H₁} {π₂ : ContRepresentation ℂ G H₂}
    {σ : ContRepresentation ℂ G H₃} (h : IsUnitarilyEquivRep π₁ π₂) :
    WeaklyContained π₁ σ ↔ WeaklyContained π₂ σ :=
  ⟨fun h1 ↦ (weaklyContained_of_isUnitarilyEquivRep h.symm).trans h1,
   fun h2 ↦ (weaklyContained_of_isUnitarilyEquivRep h).trans h2⟩

/-- Weak containment on the right is invariant under unitary equivalence. -/
theorem IsUnitarilyEquivRep.weaklyContained_right_iff {H₁ H₂ H₃ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂]
    [NormedAddCommGroup H₃] [InnerProductSpace ℂ H₃]
    {π : ContRepresentation ℂ G H₁} {σ₁ : ContRepresentation ℂ G H₂}
    {σ₂ : ContRepresentation ℂ G H₃} (h : IsUnitarilyEquivRep σ₁ σ₂) :
    WeaklyContained π σ₁ ↔ WeaklyContained π σ₂ :=
  ⟨fun h1 ↦ h1.trans (weaklyContained_of_isUnitarilyEquivRep h),
   fun h2 ↦ h2.trans (weaklyContained_of_isUnitarilyEquivRep h.symm)⟩

/-- Each summand representation is weakly contained in a Hilbert direct sum. -/
theorem weaklyContained_hilbertSum_of_mem {ι : Type*} {H : ι → Type*}
    [∀ i, NormedAddCommGroup (H i)] [∀ i, InnerProductSpace ℂ (H i)]
    (π : ∀ i, ContRepresentation ℂ G (H i)) (hπ : ∀ i, (π i).IsUnitary) (i : ι) :
    WeaklyContained (π i) (ContRepresentation.hilbertSum π hπ) := by
  classical
  intro ξ _ _ _ hε
  refine ⟨1, fun _ ↦ lp.single 2 i ξ, fun g _ ↦ ?_⟩
  rw [Fin.sum_univ_one, diagMatrixCoeff_hilbertSum_single, sub_self, norm_zero]; exact hε

/-- If every summand `π i` is weakly contained in `σ`, then `hilbertSum π hπ` is weakly contained
in `σ`. -/
theorem weaklyContained_hilbertSum_left {ι : Type*} {H : ι → Type*}
    [∀ i, NormedAddCommGroup (H i)] [∀ i, InnerProductSpace ℂ (H i)]
    {H₂ : Type*} [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂]
    (π : ∀ i, ContRepresentation ℂ G (H i)) (hπ : ∀ i, (π i).IsUnitary)
    (σ : ContRepresentation ℂ G H₂) (h : ∀ i, WeaklyContained (π i) σ) :
    WeaklyContained (ContRepresentation.hilbertSum π hπ) σ := by
  classical
  intro ξ K hK ε hε
  obtain ⟨s, hclose⟩ := exists_finset_hilbertSum_diag_sub_lt π hπ ξ (ε := ε / 2) (by positivity)
  choose m η hη using fun i : s ↦ h i.1 (ξ i.1) K hK (ε / (2 * (s.card + 1))) (by positivity)
  let e : (Σ i : s, Fin (m i)) ≃ Fin (Fintype.card (Σ i : s, Fin (m i))) := Fintype.equivFin _
  refine ⟨Fintype.card (Σ i : s, Fin (m i)), fun k ↦ η (e.symm k).1 (e.symm k).2, fun g hg ↦ ?_⟩
  rw [sum_sigma_equiv_diagMatrixCoeff σ m η e g]
  have hs_eq : (∑ i ∈ s, diagMatrixCoeff (π i) (ξ i) g) =
      ∑ i : s, diagMatrixCoeff (π i.1) (ξ i.1) g := (Finset.sum_coe_sort s _).symm
  calc ‖diagMatrixCoeff (ContRepresentation.hilbertSum π hπ) ξ g -
          ∑ i : s, ∑ j : Fin (m i), diagMatrixCoeff σ (η i j) g‖
      = ‖(diagMatrixCoeff (ContRepresentation.hilbertSum π hπ) ξ g -
            ∑ i ∈ s, diagMatrixCoeff (π i) (ξ i) g) +
          ∑ i : s, (diagMatrixCoeff (π i.1) (ξ i.1) g -
            ∑ j : Fin (m i), diagMatrixCoeff σ (η i j) g)‖ := by
        congr 1; rw [hs_eq]; simp [Finset.sum_sub_distrib]
    _ ≤ ‖diagMatrixCoeff (ContRepresentation.hilbertSum π hπ) ξ g -
            ∑ i ∈ s, diagMatrixCoeff (π i) (ξ i) g‖ +
          ∑ i : s, ‖diagMatrixCoeff (π i.1) (ξ i.1) g -
            ∑ j : Fin (m i), diagMatrixCoeff σ (η i j) g‖ :=
        (norm_add_le _ _).trans (add_le_add le_rfl (norm_sum_le _ _))
    _ < ε / 2 + ∑ _i : s, (ε / (2 * (s.card + 1))) :=
        add_lt_add_of_lt_of_le (hclose g) (Finset.sum_le_sum fun i _ ↦ (hη i g hg).le)
    _ ≤ ε := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]
        linarith [finset_card_mul_div_two_add_one_le s.card hε]

/-- Weak containment is monotone under Hilbert direct sums. -/
theorem weaklyContained_hilbertSum_mono {ι : Type*} {H₁ H₂ : ι → Type*}
    [∀ i, NormedAddCommGroup (H₁ i)] [∀ i, InnerProductSpace ℂ (H₁ i)]
    [∀ i, NormedAddCommGroup (H₂ i)] [∀ i, InnerProductSpace ℂ (H₂ i)]
    (π : ∀ i, ContRepresentation ℂ G (H₁ i)) (hπ : ∀ i, (π i).IsUnitary)
    (σ : ∀ i, ContRepresentation ℂ G (H₂ i)) (hσ : ∀ i, (σ i).IsUnitary)
    (h : ∀ i, WeaklyContained (π i) (σ i)) :
    WeaklyContained (ContRepresentation.hilbertSum π hπ) (ContRepresentation.hilbertSum σ hσ) :=
  weaklyContained_hilbertSum_left π hπ _ fun i ↦
    (h i).trans (weaklyContained_hilbertSum_of_mem σ hσ i)

/-- Simultaneous finite-matrix-block approximation on a cyclic subspace: if the cyclic vector's
diagonal matrix coefficient is approximated uniformly on compact sets by finite sums of diagonal
matrix coefficients of $\sigma$, then every finite tuple of vectors in the cyclic subspace admits
simultaneous polarized matrix-block approximation by finite sums from $\sigma$. -/
private lemma approx_matrix_block_of_cyclic [IsTopologicalGroup G]
    {H₁ H₂ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂]
    {π : ContRepresentation ℂ G H₁} {σ : ContRepresentation ℂ G H₂}
    (hπ : π.IsUnitary) (hσ : σ.IsUnitary) (ξ : H₁)
    (happrox : ∀ (K : Set G), IsCompact K → ∀ ε : ℝ, 0 < ε →
      ∃ (n : ℕ) (η : Fin n → H₂), ∀ g ∈ K,
        ‖diagMatrixCoeff π ξ g - ∑ i : Fin n, diagMatrixCoeff σ (η i) g‖ < ε)
    {m : ℕ} (a : Fin m → H₁)
    (ha : ∀ k, a k ∈ (Submodule.span ℂ (Set.range fun g : G ↦ π g ξ)).topologicalClosure)
    {K : Set G} (hK : IsCompact K) {ε : ℝ} (hε : 0 < ε) :
    ∃ (N : ℕ) (c : Fin N → Fin m → H₂), ∀ k l : Fin m, ∀ g ∈ K,
      ‖⟪π g (a k), a l⟫_ℂ - ∑ r : Fin N, ⟪σ g (c r k), c r l⟫_ℂ‖ < ε := by
  classical
  -- Step 1: approximate each `a k` in norm by a finite orbit combination `b k`.
  let M : ℝ := (∑ k : Fin m, ‖a k‖) + 1
  have hM_ge : ∀ k : Fin m, ‖a k‖ ≤ M := fun k ↦ by
    have := Finset.single_le_sum (f := fun j : Fin m ↦ ‖a j‖) (fun _ _ ↦ norm_nonneg _)
      (Finset.mem_univ k)
    linarith
  let δ : ℝ := min 1 (ε / (6 * (M + 1)))
  have hδ : 0 < δ := lt_min zero_lt_one (by positivity)
  have hδ_le1 : δ ≤ 1 := min_le_left _ _
  have hδ_le2 : δ ≤ ε / (6 * (M + 1)) := min_le_right _ _
  have hex : ∀ k : Fin m, ∃ f : G →₀ ℂ,
      ‖a k - Finsupp.linearCombination ℂ (fun h : G ↦ π h ξ) f‖ < δ := fun k ↦ by
    have hmem : a k ∈ closure (LinearMap.range
        (Finsupp.linearCombination ℂ (fun h : G ↦ π h ξ)) : Set H₁) := by
      rw [Finsupp.range_linearCombination ℂ]; exact ha k
    obtain ⟨v, ⟨f, rfl⟩, hv⟩ := Metric.mem_closure_iff.mp hmem δ hδ
    exact ⟨f, by simpa [dist_eq_norm] using hv⟩
  choose f hf using hex
  let b : Fin m → H₁ := fun k ↦ Finsupp.linearCombination ℂ (fun h : G ↦ π h ξ) (f k)
  have hb_norm : ∀ k : Fin m, ‖b k‖ ≤ M + 1 := fun k ↦ by
    have := norm_sub_norm_le (b k) (a k)
    rw [norm_sub_rev] at this
    linarith [hM_ge k, hf k, hδ_le1]
  -- Step 2: enlarge `K` to the compact set `K'` covering all support shifts `q⁻¹ * g * p`.
  let F : Finset G := Finset.univ.biUnion fun k : Fin m ↦ (f k).support
  let K' : Set G := ⋃ p ∈ F, ⋃ q ∈ F, (fun g : G ↦ q⁻¹ * g * p) '' K
  have hK' : IsCompact K' :=
    F.isCompact_biUnion fun p _ ↦ F.isCompact_biUnion fun q _ ↦
      hK.image ((continuous_const.mul continuous_id).mul continuous_const)
  let C : ℝ := (∑ k : Fin m, ∑ p ∈ (f k).support, ‖f k p‖) + 1
  have hC : 0 < C := by positivity
  have hC_ge : ∀ k : Fin m, ∑ p ∈ (f k).support, ‖f k p‖ ≤ C := fun k ↦ by
    have := Finset.single_le_sum (f := fun j : Fin m ↦ ∑ p ∈ (f j).support, ‖f j p‖)
      (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) (Finset.mem_univ k)
    linarith
  obtain ⟨N, η, hη⟩ := happrox K' hK' (ε / (2 * C ^ 2)) (by positivity)
  let c : Fin N → Fin m → H₂ := fun r k ↦
    Finsupp.linearCombination ℂ (fun h : G ↦ σ h (η r)) (f k)
  refine ⟨N, c, fun k l g hg ↦ ?_⟩
  -- Step 3: bound the norm-approximation error between `(a k)` and `(b k)`.
  have h1 : ‖⟪π g (a k), a l⟫_ℂ - ⟪π g (b k), b l⟫_ℂ‖ < ε / 2 := by
    have hsp : ⟪π g (a k), a l⟫_ℂ - ⟪π g (b k), b l⟫_ℂ =
        ⟪π g (a k - b k), a l⟫_ℂ + ⟪π g (b k), a l - b l⟫_ℂ := by
      simp only [map_sub, inner_sub_left, inner_sub_right]; ring
    rw [hsp]
    have hle : ‖⟪π g (a k - b k), a l⟫_ℂ + ⟪π g (b k), a l - b l⟫_ℂ‖ ≤
        ‖a k - b k‖ * ‖a l‖ + ‖b k‖ * ‖a l - b l‖ := by
      calc _ ≤ ‖π g (a k - b k)‖ * ‖a l‖ + ‖π g (b k)‖ * ‖a l - b l‖ :=
            (norm_add_le _ _).trans (add_le_add (norm_inner_le_norm _ _) (norm_inner_le_norm _ _))
        _ = _ := by rw [hπ.norm_map, hπ.norm_map]
    have h1a : ‖a k - b k‖ * ‖a l‖ < δ * M := by
      calc ‖a k - b k‖ * ‖a l‖ ≤ ‖a k - b k‖ * M := by gcongr; exact hM_ge l
        _ < δ * M := by gcongr; exact hf k
    have h1b : ‖b k‖ * ‖a l - b l‖ < (M + 1) * δ := by
      calc ‖b k‖ * ‖a l - b l‖ ≤ (M + 1) * ‖a l - b l‖ := by gcongr; exact hb_norm k
        _ < (M + 1) * δ := by gcongr; exact hf l
    have hterm : δ * M + (M + 1) * δ ≤ ε / 2 := by
      have hmul : δ * (6 * (M + 1)) ≤ ε := (le_div_iff₀ (by positivity)).mp hδ_le2
      nlinarith
    linarith
  -- Step 4: compare `(b k)` against `c` via the cyclic diagonal coefficient approximation on `K'`.
  have h2 : ‖⟪π g (b k), b l⟫_ℂ - ∑ r : Fin N, ⟪σ g (c r k), c r l⟫_ℂ‖ < ε / 2 := by
    have hbl : ⟪π g (b k), b l⟫_ℂ = ∑ p ∈ (f k).support, ∑ q ∈ (f l).support,
        starRingEnd ℂ (f k p) * f l q * diagMatrixCoeff π ξ (q⁻¹ * g * p) :=
      inner_linearCombination_eq_sum_diagMatrixCoeff hπ ξ g (f k) (f l)
    have hcl : (∑ r : Fin N, ⟪σ g (c r k), c r l⟫_ℂ) =
        ∑ p ∈ (f k).support, ∑ q ∈ (f l).support,
          starRingEnd ℂ (f k p) * f l q * ∑ r : Fin N, diagMatrixCoeff σ (η r) (q⁻¹ * g * p) := by
      have hterm : ∀ r : Fin N, ⟪σ g (c r k), c r l⟫_ℂ =
          ∑ p ∈ (f k).support, ∑ q ∈ (f l).support,
            starRingEnd ℂ (f k p) * f l q * diagMatrixCoeff σ (η r) (q⁻¹ * g * p) :=
        fun r ↦ inner_linearCombination_eq_sum_diagMatrixCoeff hσ (η r) g (f k) (f l)
      simp_rw [hterm]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun q _ ↦ ?_
      rw [Finset.mul_sum]
    rw [hbl, hcl, ← Finset.sum_sub_distrib]
    have hsub : ∀ p ∈ (f k).support,
        (∑ q ∈ (f l).support, starRingEnd ℂ (f k p) * f l q * diagMatrixCoeff π ξ (q⁻¹ * g * p)) -
        (∑ q ∈ (f l).support, starRingEnd ℂ (f k p) * f l q *
          ∑ r : Fin N, diagMatrixCoeff σ (η r) (q⁻¹ * g * p)) =
        ∑ q ∈ (f l).support, starRingEnd ℂ (f k p) * f l q *
          (diagMatrixCoeff π ξ (q⁻¹ * g * p) -
            ∑ r : Fin N, diagMatrixCoeff σ (η r) (q⁻¹ * g * p)) := fun p _ ↦ by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun q _ ↦ by ring
    calc ‖∑ p ∈ (f k).support, ((∑ q ∈ (f l).support, starRingEnd ℂ (f k p) * f l q *
              diagMatrixCoeff π ξ (q⁻¹ * g * p)) -
            (∑ q ∈ (f l).support, starRingEnd ℂ (f k p) * f l q *
              ∑ r : Fin N, diagMatrixCoeff σ (η r) (q⁻¹ * g * p)))‖
        ≤ ∑ p ∈ (f k).support, ∑ q ∈ (f l).support,
            ‖f k p‖ * ‖f l q‖ * ‖diagMatrixCoeff π ξ (q⁻¹ * g * p) -
              ∑ r : Fin N, diagMatrixCoeff σ (η r) (q⁻¹ * g * p)‖ := by
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun p hp ↦ ?_)
          rw [hsub p hp]
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun q _ ↦ ?_)
          simp only [norm_mul, Complex.norm_conj]; rfl
      _ ≤ ∑ p ∈ (f k).support, ∑ q ∈ (f l).support, ‖f k p‖ * ‖f l q‖ * (ε / (2 * C ^ 2)) := by
          refine Finset.sum_le_sum fun p hp ↦ Finset.sum_le_sum fun q hq ↦ ?_
          have hmem : q⁻¹ * g * p ∈ K' := by
            refine Set.mem_biUnion (Finset.mem_biUnion.mpr ⟨k, Finset.mem_univ _, hp⟩) ?_
            exact Set.mem_biUnion (Finset.mem_biUnion.mpr ⟨l, Finset.mem_univ _, hq⟩) ⟨g, hg, rfl⟩
          exact mul_le_mul_of_nonneg_left (hη (q⁻¹ * g * p) hmem).le (by positivity)
      _ = (∑ p ∈ (f k).support, ‖f k p‖) * (∑ q ∈ (f l).support, ‖f l q‖) *
            (ε / (2 * C ^ 2)) := by
          simp_rw [← Finset.sum_mul, ← Finset.mul_sum]; rw [← Finset.sum_mul]
      _ < C * C * (ε / (2 * C ^ 2)) := by
          have hk_lt : ∑ p ∈ (f k).support, ‖f k p‖ < C := by
            have := Finset.single_le_sum (f := fun j : Fin m ↦ ∑ p ∈ (f j).support, ‖f j p‖)
              (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) (Finset.mem_univ k)
            linarith
          have hl_le : ∑ q ∈ (f l).support, ‖f l q‖ ≤ C := hC_ge l
          have hmul_lt :
              (∑ p ∈ (f k).support, ‖f k p‖) * (∑ q ∈ (f l).support, ‖f l q‖) < C * C := by
            calc (∑ p ∈ (f k).support, ‖f k p‖) * (∑ q ∈ (f l).support, ‖f l q‖)
                ≤ (∑ p ∈ (f k).support, ‖f k p‖) * C :=
                  mul_le_mul_of_nonneg_left hl_le (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
              _ < C * C := mul_lt_mul_of_pos_right hk_lt hC
          exact mul_lt_mul_of_pos_right hmul_lt (by positivity)
      _ = ε / 2 := by field_simp [hC.ne']
  have htri := norm_add_le (⟪π g (a k), a l⟫_ℂ - ⟪π g (b k), b l⟫_ℂ)
    (⟪π g (b k), b l⟫_ℂ - ∑ r : Fin N, ⟪σ g (c r k), c r l⟫_ℂ)
  rw [sub_add_sub_cancel] at htri
  linarith

/-- Cyclic vector reduction: for a cyclic unitary representation $(\pi, \xi)$ of a topological
group $G$, weak containment $\pi \prec \sigma$ holds if and only if the single cyclic diagonal
matrix coefficient $\varphi_{\pi,\xi}$ is approximated uniformly on every compact subset
$K \subseteq G$ by finite sums of diagonal matrix coefficients of $\sigma$. -/
theorem weaklyContained_cyclic_iff [IsTopologicalGroup G]
    {H₁ H₂ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂]
    {π : ContRepresentation ℂ G H₁} {σ : ContRepresentation ℂ G H₂}
    (hπ : π.IsUnitary) (hσ : σ.IsUnitary) (ξ : H₁)
    (hcyc : (Submodule.span ℂ (Set.range fun g : G ↦ π g ξ)).topologicalClosure = ⊤) :
    WeaklyContained π σ ↔
      ∀ (K : Set G), IsCompact K → ∀ ε : ℝ, 0 < ε →
        ∃ (n : ℕ) (η : Fin n → H₂), ∀ g ∈ K,
          ‖diagMatrixCoeff π ξ g - ∑ i : Fin n, diagMatrixCoeff σ (η i) g‖ < ε := by
  refine ⟨fun h K hK ε hε ↦ h ξ K hK ε hε, fun happrox v K hK ε hε ↦ ?_⟩
  obtain ⟨N, c, hc⟩ := approx_matrix_block_of_cyclic hπ hσ ξ happrox (m := 1) (fun _ ↦ v)
    (fun _ ↦ by rw [hcyc]; trivial) hK hε
  exact ⟨N, fun r ↦ c r 0, fun g hg ↦ by simpa [diagMatrixCoeff_apply] using hc 0 0 g hg⟩

/-- Simultaneous finite-matrix-block approximation for an arbitrary unitary representation
$\pi \prec \sigma$ on a Hilbert space, proved by induction on the tuple length via orthogonal
decomposition into cyclic subspaces. -/
private lemma approx_matrix_block_of_weaklyContained [IsTopologicalGroup G]
    {H₁ H₂ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂]
    {π : ContRepresentation ℂ G H₁} {σ : ContRepresentation ℂ G H₂}
    (hπ : π.IsUnitary) (hσ : σ.IsUnitary) (h : WeaklyContained π σ) :
    ∀ (m : ℕ) (a : Fin m → H₁) (K : Set G), IsCompact K → ∀ ε : ℝ, 0 < ε →
      ∃ (N : ℕ) (c : Fin N → Fin m → H₂), ∀ k l : Fin m, ∀ g ∈ K,
        ‖⟪π g (a k), a l⟫_ℂ - ∑ r : Fin N, ⟪σ g (c r k), c r l⟫_ℂ‖ < ε := by
  intro m
  induction m with
  | zero => intro _ _ _ _ _; exact ⟨0, fun _ ↦ Fin.elim0, fun k ↦ Fin.elim0 k⟩
  | succ m ih =>
    intro a K hK ε hε
    -- Step 1: orthogonally decompose `a` along the cyclic subspace `W` generated by `a 0`.
    let W : Submodule ℂ H₁ :=
      (Submodule.span ℂ (Set.range fun g : G ↦ π g (a 0))).topologicalClosure
    have hW_closed : IsClosed (W : Set H₁) := Submodule.isClosed_topologicalClosure _
    have : CompleteSpace W := hW_closed.completeSpace_coe
    have : W.HasOrthogonalProjection := Submodule.HasOrthogonalProjection.ofCompleteSpace W
    have hW_inv : ∀ g : G, ∀ v ∈ W, π g v ∈ W := fun g v hv ↦ closure_minimal (fun x hx ↦
      Submodule.span_induction (by
        rintro _ ⟨h0, rfl⟩; exact Submodule.le_topologicalClosure _ (Submodule.subset_span
          ⟨g * h0, by change π (g * h0) (a 0) = π g (π h0 (a 0)); rw [map_mul]; rfl⟩))
        (by simp) (fun u v _ _ hu hv ↦ by
          change π g (u + v) ∈ W; rw [map_add]; exact W.add_mem hu hv)
        (fun c u _ hu ↦ by change π g (c • u) ∈ W; rw [map_smul]; exact W.smul_mem c hu) hx)
      (hW_closed.preimage (π g).continuous) hv
    let P : H₁ →L[ℂ] H₁ := W.starProjection
    let a' : Fin (m + 1) → H₁ := fun k ↦ P (a k)
    let a'' : Fin (m + 1) → H₁ := fun k ↦ a k - P (a k)
    have ha'_mem : ∀ k, a' k ∈ W := fun k ↦ Submodule.starProjection_apply_mem W (a k)
    have ha''_orth : ∀ k, a'' k ∈ Wᗮ :=
      fun k ↦ Submodule.sub_starProjection_mem_orthogonal (K := W) (a k)
    have hinner_split : ∀ (k l : Fin (m + 1)) (g : G),
        ⟪π g (a k), a l⟫_ℂ = ⟪π g (a' k), a' l⟫_ℂ + ⟪π g (a'' k), a'' l⟫_ℂ := fun k l g ↦ by
      have ha_eq : ∀ j, a j = a' j + a'' j := fun j ↦ by simp [a', a'']
      rw [ha_eq k, ha_eq l, map_add, inner_add_left, inner_add_right, inner_add_right]
      have h1 : ⟪π g (a' k), a'' l⟫_ℂ = 0 :=
        (Submodule.mem_orthogonal W (a'' l)).mp (ha''_orth l) (π g (a' k)) (hW_inv g _ (ha'_mem k))
      have h2 : ⟪π g (a'' k), a' l⟫_ℂ = 0 :=
        inner_eq_zero_symm.mp
          ((Submodule.mem_orthogonal W _).mp (hπ.apply_mem_orthogonal hW_inv g (ha''_orth k))
            (a' l) (ha'_mem l))
      rw [h1, h2]; ring
    have ha''_zero : a'' 0 = 0 := by
      have h0 : a 0 ∈ W := Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨1, by simp⟩)
      simp [a'', P, Submodule.starProjection_eq_self_iff.mpr h0]
    -- Step 2: approximate the `W`-part via cyclic reduction and the `Wᗮ`-part via the IH.
    obtain ⟨N₁, c₁, hc₁⟩ := approx_matrix_block_of_cyclic hπ hσ (a 0) (h (a 0)) a' ha'_mem
      hK (by positivity : 0 < ε / 2)
    obtain ⟨N₂, c₂, hc₂⟩ := ih (fun j : Fin m ↦ a'' j.succ) K hK (ε / 2) (by positivity)
    let c₂' : Fin N₂ → Fin (m + 1) → H₂ := fun r k ↦ Fin.cases 0 (fun j ↦ c₂ r j) k
    -- Step 3: concatenate the two `σ`-block approximations.
    refine ⟨N₁ + N₂, fun r k ↦ if hr : r.1 < N₁ then c₁ ⟨r.1, hr⟩ k else c₂' ⟨r.1 - N₁, by omega⟩ k,
      fun k l g hg ↦ ?_⟩
    have hsum_split : (∑ r : Fin (N₁ + N₂),
        ⟪σ g (if hr : r.1 < N₁ then c₁ ⟨r.1, hr⟩ k else c₂' ⟨r.1 - N₁, by omega⟩ k),
          if hr : r.1 < N₁ then c₁ ⟨r.1, hr⟩ l else c₂' ⟨r.1 - N₁, by omega⟩ l⟫_ℂ) =
        (∑ r : Fin N₁, ⟪σ g (c₁ r k), c₁ r l⟫_ℂ) + (∑ r : Fin N₂, ⟪σ g (c₂' r k), c₂' r l⟫_ℂ) := by
      rw [Fin.sum_univ_add]
      congr 1
      · refine Finset.sum_congr rfl fun r _ ↦ by simp [Fin.castAdd]
      · refine Finset.sum_congr rfl fun r _ ↦ ?_
        have hnot : ¬ (N₁ + r.1 < N₁) := by omega
        simp [Fin.natAdd, hnot]
    rw [hsum_split, hinner_split k l g]
    have hbound₂ : ‖⟪π g (a'' k), a'' l⟫_ℂ - ∑ r : Fin N₂, ⟪σ g (c₂' r k), c₂' r l⟫_ℂ‖ < ε / 2 := by
      refine Fin.cases ?_ (fun k' ↦ Fin.cases ?_ (fun l' ↦ ?_) l) k
      · simp [ha''_zero, c₂', hε]
      · simp [ha''_zero, c₂', hε]
      · simpa [c₂'] using hc₂ k' l' g hg
    have htri := norm_add_le
      (⟪π g (a' k), a' l⟫_ℂ - ∑ r : Fin N₁, ⟪σ g (c₁ r k), c₁ r l⟫_ℂ)
      (⟪π g (a'' k), a'' l⟫_ℂ - ∑ r : Fin N₂, ⟪σ g (c₂' r k), c₂' r l⟫_ℂ)
    have hEq : (⟪π g (a' k), a' l⟫_ℂ + ⟪π g (a'' k), a'' l⟫_ℂ) -
        ((∑ r : Fin N₁, ⟪σ g (c₁ r k), c₁ r l⟫_ℂ) +
          (∑ r : Fin N₂, ⟪σ g (c₂' r k), c₂' r l⟫_ℂ)) =
        (⟪π g (a' k), a' l⟫_ℂ - ∑ r : Fin N₁, ⟪σ g (c₁ r k), c₁ r l⟫_ℂ) +
        (⟪π g (a'' k), a'' l⟫_ℂ - ∑ r : Fin N₂, ⟪σ g (c₂' r k), c₂' r l⟫_ℂ) := by ring
    rw [hEq]
    linarith [hc₁ k l g hg]

/-- Every `ContRepresentation.WeaklyContained` relation implies diagonal `WeaklyContained`. -/
theorem WeaklyContained.of_contRepresentation {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂]
    {π : ContRepresentation ℂ G H₁} {σ : ContRepresentation ℂ G H₂}
    (h : π.WeaklyContained σ) : WeaklyContained π σ := by
  rw [ContRepresentation.weaklyContained_iff] at h
  rw [weaklyContained_iff]
  intro ξ K hK ε hε
  obtain ⟨m, v, hv⟩ := h 1 (fun _ ↦ ξ) K hK ε hε
  exact ⟨m, fun k ↦ v k 0, fun g hg ↦ by simpa [diagMatrixCoeff_apply] using hv 0 0 g hg⟩

/-- For unitary representations on topological groups with complete domain Hilbert space,
diagonal `WeaklyContained` implies matrix-block `ContRepresentation.WeaklyContained`. -/
theorem WeaklyContained.toContRepresentation [IsTopologicalGroup G]
    {H₁ H₂ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂]
    {π : ContRepresentation ℂ G H₁} {σ : ContRepresentation ℂ G H₂}
    (hπ : π.IsUnitary) (hσ : σ.IsUnitary) (h : WeaklyContained π σ) :
    π.WeaklyContained σ := by
  rw [ContRepresentation.weaklyContained_iff]
  intro n u K hK ε hε
  exact approx_matrix_block_of_weaklyContained hπ hσ h n u K hK ε hε

/-- Equivalence between diagonal weak containment `WeaklyContained` and Gram-matrix weak
containment `ContRepresentation.WeaklyContained` for unitary representations with complete
domain Hilbert space. -/
theorem weaklyContained_iff_contRepresentation_weaklyContained [IsTopologicalGroup G]
    {H₁ H₂ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂]
    {π : ContRepresentation ℂ G H₁} {σ : ContRepresentation ℂ G H₂}
    (hπ : π.IsUnitary) (hσ : σ.IsUnitary) :
    WeaklyContained π σ ↔ π.WeaklyContained σ :=
  ⟨fun h ↦ h.toContRepresentation hπ hσ, WeaklyContained.of_contRepresentation⟩

/-- Left monotonicity of weak containment under inner Hilbert tensor products of unitary
representations. -/
theorem weaklyContained_tensorRep_left [IsTopologicalGroup G]
    {H₁ H₂ H₃ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂]
    [NormedAddCommGroup H₃] [InnerProductSpace ℂ H₃]
    {π₁ : ContRepresentation ℂ G H₁} {σ₁ : ContRepresentation ℂ G H₂}
    {π₂ : ContRepresentation ℂ G H₃}
    (hπ₁ : π₁.IsUnitary) (hσ₁ : σ₁.IsUnitary) (hπ₂ : π₂.IsUnitary)
    (h : WeaklyContained π₁ σ₁) :
    WeaklyContained (tensorRep π₁ π₂) (tensorRep σ₁ π₂) :=
  WeaklyContained.of_contRepresentation
    ((h.toContRepresentation hπ₁ hσ₁).hilbertTensor hπ₁ hπ₂
      (ContRepresentation.WeaklyContained.refl π₂))

omit [TopologicalSpace G] in
/-- Symmetry of the inner Hilbert tensor product of continuous representations up to unitary
equivalence. -/
theorem isUnitarilyEquivRep_tensorRep_comm {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂]
    (π₁ : ContRepresentation ℂ G H₁) (π₂ : ContRepresentation ℂ G H₂) :
    IsUnitarilyEquivRep (tensorRep π₁ π₂) (tensorRep π₂ π₁) := by
  rw [isUnitarilyEquivRep_iff]
  refine ⟨HilbertTensor.commIsometry ℂ H₁ H₂, fun g x ↦ ?_⟩
  rw [tensorRep_apply, tensorRep_apply]
  exact DFunLike.congr_fun (HilbertTensor.commIsometry_comp_mapL (π₁ g) (π₂ g)) x

/-- Two-sided monotonicity of weak containment under inner Hilbert tensor products of unitary
representations. -/
theorem weaklyContained_tensorRep [IsTopologicalGroup G]
    {H₁ H₂ H₃ H₄ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂]
    [NormedAddCommGroup H₃] [InnerProductSpace ℂ H₃] [CompleteSpace H₃]
    [NormedAddCommGroup H₄] [InnerProductSpace ℂ H₄]
    {π₁ : ContRepresentation ℂ G H₁} {σ₁ : ContRepresentation ℂ G H₂}
    {π₂ : ContRepresentation ℂ G H₃} {σ₂ : ContRepresentation ℂ G H₄}
    (hπ₁ : π₁.IsUnitary) (hσ₁ : σ₁.IsUnitary) (hπ₂ : π₂.IsUnitary) (hσ₂ : σ₂.IsUnitary)
    (h₁ : WeaklyContained π₁ σ₁) (h₂ : WeaklyContained π₂ σ₂) :
    WeaklyContained (tensorRep π₁ π₂) (tensorRep σ₁ σ₂) :=
  WeaklyContained.of_contRepresentation
    ((h₁.toContRepresentation hπ₁ hσ₁).hilbertTensor hπ₁ hπ₂
      (h₂.toContRepresentation hπ₂ hσ₂))

end WeakContainment

end PaperLib.RepresentationTheory.FellUnitaryDualTop
