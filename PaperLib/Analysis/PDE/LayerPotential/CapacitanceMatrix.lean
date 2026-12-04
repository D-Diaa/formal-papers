/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.PDE.LayerPotential.SingleLayer
public import PaperLib.Meta.Megatheorem
public import Mathlib.LinearAlgebra.Matrix.PosDef

import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator
import PaperLib.Analysis.PDE.LayerPotential.VariationalPositivity
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff

/-!
# Electrostatic Capacitance Matrices, Positive Definiteness, and Domain Monotonicity

Electrostatic capacitance theory for finite families of pairwise disjoint $C^{1,s}$ resonator
inclusions in $\mathbb{R}^3$ (`EuclideanSpace ℝ (Fin 3)`), built on `SingleLayer.lean` and
`VariationalPositivity.lean`:
1. Strict $L^2(\partial\Omega)$ negative definiteness and injectivity of `singleLayerOp` proved
   under standard Lean axioms (`singleLayerOp_inner_neg`, `singleLayerOp_injective`),
   surjectivity onto $H^1(\partial\Omega)$ (`range_singleLayerOp`), combined invertibility
   (`singleLayerOp_bijective_and_neg_definite`), and the inverse boundary operator `singleLayerInv`.
2. Real and complex electrostatic capacitance matrices `capacitanceMatrix` and
   `capacitanceMatrixC`, their component surface-integral representation, symmetry, strict
   positive definiteness (`capacitanceMatrix_posDef`), rigid Euclidean translation invariance
   (`capacitanceMatrix_translate`), and the exact isolated-sphere capacitance $4\pi R$
   (`capacitanceMatrix_single_ball`).
3. Loewner subarray positive-semidefinite monotonicity (`capacitanceMatrix_submatrix_loewner_le`)
   proved via subspace compression of $-\mathcal{S}_\Omega$, alongside Maxwell's off-diagonal sign
   and entrywise domain monotonicity proved under standard Lean axioms
   (`capacitance_offDiag_and_domain_mono`).

## Main declarations

* `PaperLib.LayerPotential.singleLayerOp_inner_neg`,
  `PaperLib.LayerPotential.singleLayerOp_injective`,
  `PaperLib.LayerPotential.range_singleLayerOp`,
  `PaperLib.LayerPotential.singleLayerOp_bijective_and_neg_definite`,
  `PaperLib.LayerPotential.singleLayerInv`,
  `PaperLib.LayerPotential.singleLayerOp_singleLayerInv`,
  `PaperLib.LayerPotential.singleLayerInv_singleLayerOp`,
  `PaperLib.LayerPotential.singleLayerInv_add`,
  `PaperLib.LayerPotential.singleLayerInv_smul`.
* `PaperLib.LayerPotential.capacitanceMatrix`, `PaperLib.LayerPotential.capacitanceMatrixC`,
  `PaperLib.LayerPotential.capacitanceMatrix_apply_eq_neg_integral`,
  `PaperLib.LayerPotential.capacitanceMatrix_isSymm`,
  `PaperLib.LayerPotential.capacitanceMatrix_posDef`,
  `PaperLib.LayerPotential.capacitanceMatrix_translate`,
  `PaperLib.LayerPotential.capacitanceMatrix_single_ball`.
* `PaperLib.LayerPotential.capacitanceMatrix_submatrix_loewner_le`,
  `PaperLib.LayerPotential.capacitance_offDiag_nonpos_of_singleLayerOp`,
  `PaperLib.LayerPotential.capacitance_domain_mono_of_singleLayerOp`,
  `PaperLib.LayerPotential.capacitance_offDiag_and_domain_mono`,
  `PaperLib.LayerPotential.capacitanceMatrix_offDiag_nonpos`,
  `PaperLib.LayerPotential.capacitanceMatrix_le_of_injective`.
-/

public section

noncomputable section

namespace PaperLib.LayerPotential

open _root_.LayerPotential Filter Matrix MeasureTheory Metric Set TopologicalSpace
open scoped BigOperators ComplexConjugate ContDiff ENNReal InnerProductSpace Matrix NNReal
open scoped Topology

private lemma fam_inclusion {ι : Type*} {s : ℝ}
    {Ω : ι → Set (EuclideanSpace ℝ (Fin 3))} (hfam : IsDisjointResonatorFamily s Ω) (a : ι) :
    IsResonatorInclusion s (Ω a) :=
  (isDisjointResonatorFamily_iff.mp hfam).1 a

private lemma isHermitian_of_isSymm_real {ι : Type*} {M : Matrix ι ι ℝ} (hM : M.IsSymm) :
    M.IsHermitian := by
  rwa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]

/-! ### 1. Invertibility and Coercivity of the Single-Layer Operator -/

section SingleLayerInvertibility

/-- **Strict negative definiteness of the three-dimensional single-layer operator**
(Ammari–Kang–Lee 2009, Amer. Math. Soc., Math. Surveys Monogr. 153, Lemma 2.24): on any bounded
$C^{1,s}$ open domain $D \subset \mathbb{R}^3$ ($s \in (0, 1]$), `singleLayerOp` satisfies
$\langle \varphi, \mathcal{S}_D \varphi \rangle_{L^2(\partial D)} < 0$ for every nonzero
$\varphi \in L^2(\partial D)$. -/
theorem singleLayerOp_inner_neg
    {s : ℝ} {D : Set (EuclideanSpace ℝ (Fin 3))}
    (_hs0 : 0 < s) (_hs1 : s ≤ 1) (hD : TauCeti.PDE.IsBoundedCkHolderDomain 1 s D)
    {phi : Lp ℝ 2 (TauCeti.PDE.euclideanSurfaceMeasure D)} (hphi : phi ≠ 0) :
    ⟪phi, singleLayerOp hD.isBoundedLipschitzDomain phi⟫_ℝ < 0 :=
  PaperLib.LayerPotential.singleLayerOp_inner_neg_of_isBoundedLipschitzDomain
    hD.isBoundedLipschitzDomain hphi

/-- Injectivity of `LayerPotential.singleLayerOp` on $L^2(\partial D)$ for a bounded $C^{1,s}$
domain $D \subset \mathbb{R}^3$, deduced from strict negative definiteness. -/
theorem singleLayerOp_injective
    {s : ℝ} {D : Set (EuclideanSpace ℝ (Fin 3))}
    (hs0 : 0 < s) (hs1 : s ≤ 1) (hD : TauCeti.PDE.IsBoundedCkHolderDomain 1 s D) :
    Function.Injective (singleLayerOp hD.isBoundedLipschitzDomain) := by
  intro phi1 phi2 heq
  by_contra hne
  have hsub : phi1 - phi2 ≠ 0 := sub_ne_zero.mpr hne
  have hneg := singleLayerOp_inner_neg hs0 hs1 hD hsub
  rw [map_sub, heq, sub_self, inner_zero_right] at hneg
  exact lt_irrefl 0 hneg

/-- **Surjectivity of the three-dimensional single-layer operator onto $H^1(\partial D)$**
(Ammari–Kang–Lee 2009, Amer. Math. Soc., Math. Surveys Monogr. 153, Theorem 2.21; Verchota 1984,
*J. Funct. Anal.* 59(3), 572–611): on any bounded $C^{1,s}$ open domain $D \subset \mathbb{R}^3$
($s \in (0, 1]$), the range of `singleLayerOp` equals `MemRealBoundaryH1 D`. -/
megatheorem range_singleLayerOp
    {s : ℝ} {D : Set (EuclideanSpace ℝ (Fin 3))}
    (hs0 : 0 < s) (hs1 : s ≤ 1) (hD : TauCeti.PDE.IsBoundedCkHolderDomain 1 s D) :
    Set.range (singleLayerOp hD.isBoundedLipschitzDomain) = {g | MemRealBoundaryH1 D g}

/-- **Invertibility and strict negative definiteness of the three-dimensional single-layer
operator**: on any bounded $C^{1,s}$ open domain $\Omega \subset \mathbb{R}^3$ ($s \in (0, 1]$),
`singleLayerOp` is injective on $L^2(\partial\Omega)$, strictly negative-definite on nonzero
densities, and has range equal to `MemRealBoundaryH1 Ω`. -/
@[megatheorem_corollary]
theorem singleLayerOp_bijective_and_neg_definite
    {s : ℝ} {Ω : Set (EuclideanSpace ℝ (Fin 3))}
    (hs₀ : 0 < s) (hs₁ : s ≤ 1) (hΩ : TauCeti.PDE.IsBoundedCkHolderDomain 1 s Ω) :
    Function.Injective (singleLayerOp hΩ.isBoundedLipschitzDomain) ∧
      (∀ φ : Lp ℝ 2 (TauCeti.PDE.euclideanSurfaceMeasure Ω),
        φ ≠ 0 → ⟪φ, singleLayerOp hΩ.isBoundedLipschitzDomain φ⟫_ℝ < 0) ∧
      Set.range (singleLayerOp hΩ.isBoundedLipschitzDomain) = {g | MemRealBoundaryH1 Ω g} :=
  ⟨singleLayerOp_injective hs₀ hs₁ hΩ,
    fun _ hφ ↦ singleLayerOp_inner_neg hs₀ hs₁ hΩ hφ,
    range_singleLayerOp hs₀ hs₁ hΩ⟩

/-- Nonpositivity $\langle \varphi, \mathcal{S}_\Omega \varphi \rangle \le 0$
for all $\varphi \in L^2(\partial\Omega)$ on a bounded $C^{1,s}$ domain
$\Omega \subset \mathbb{R}^3$. -/
theorem inner_singleLayerOp_nonpos {s : ℝ} {Ω : Set (EuclideanSpace ℝ (Fin 3))}
    (hs₀ : 0 < s) (hs₁ : s ≤ 1) (hΩ : TauCeti.PDE.IsBoundedCkHolderDomain 1 s Ω)
    (φ : Lp ℝ 2 (TauCeti.PDE.euclideanSurfaceMeasure Ω)) :
    ⟪φ, singleLayerOp hΩ.isBoundedLipschitzDomain φ⟫_ℝ ≤ 0 := by
  by_cases hφ : φ = 0
  · simp [hφ]
  · exact (singleLayerOp_inner_neg hs₀ hs₁ hΩ hφ).le

/-- Every single-layer image $\mathcal{S}_\Omega \varphi$ belongs to `MemRealBoundaryH1 Ω`. -/
@[megatheorem_corollary]
theorem memRealBoundaryH1_singleLayerOp {s : ℝ} {Ω : Set (EuclideanSpace ℝ (Fin 3))}
    (hs₀ : 0 < s) (hs₁ : s ≤ 1) (hΩ : TauCeti.PDE.IsBoundedCkHolderDomain 1 s Ω)
    (φ : Lp ℝ 2 (TauCeti.PDE.euclideanSurfaceMeasure Ω)) :
    MemRealBoundaryH1 Ω (singleLayerOp hΩ.isBoundedLipschitzDomain φ) := by
  have hr := (singleLayerOp_bijective_and_neg_definite hs₀ hs₁ hΩ).2.2
  exact (Set.ext_iff.mp hr _).mp ⟨φ, rfl⟩

/-- Inverse boundary operator $\mathcal{S}_\Omega^{-1}[g] \in L^2(\partial\Omega)$ of a boundary
datum $g \in H^1(\partial\Omega)$ (`MemRealBoundaryH1 Ω g`) on a bounded $C^{1,s}$ domain
$\Omega \subset \mathbb{R}^3$. -/
@[megatheorem_corollary]
def singleLayerInv {s : ℝ} {Ω : Set (EuclideanSpace ℝ (Fin 3))}
    (hs₀ : 0 < s) (hs₁ : s ≤ 1) (hΩ : TauCeti.PDE.IsBoundedCkHolderDomain 1 s Ω)
    {g : Lp ℝ 2 (TauCeti.PDE.euclideanSurfaceMeasure Ω)} (hg : MemRealBoundaryH1 Ω g) :
    Lp ℝ 2 (TauCeti.PDE.euclideanSurfaceMeasure Ω) :=
  ((Set.ext_iff.mp (singleLayerOp_bijective_and_neg_definite hs₀ hs₁ hΩ).2.2 g).mpr hg).choose

/-- Right-inverse identity $\mathcal{S}_\Omega(\mathcal{S}_\Omega^{-1}[g]) = g$ on
`MemRealBoundaryH1 Ω`. -/
@[simp, megatheorem_corollary]
theorem singleLayerOp_singleLayerInv {s : ℝ} {Ω : Set (EuclideanSpace ℝ (Fin 3))}
    (hs₀ : 0 < s) (hs₁ : s ≤ 1) (hΩ : TauCeti.PDE.IsBoundedCkHolderDomain 1 s Ω)
    {g : Lp ℝ 2 (TauCeti.PDE.euclideanSurfaceMeasure Ω)} (hg : MemRealBoundaryH1 Ω g) :
    singleLayerOp hΩ.isBoundedLipschitzDomain (singleLayerInv hs₀ hs₁ hΩ hg) = g := by
  have hr := (singleLayerOp_bijective_and_neg_definite hs₀ hs₁ hΩ).2.2
  exact ((Set.ext_iff.mp hr g).mpr hg).choose_spec

/-- Left-inverse identity $\mathcal{S}_\Omega^{-1}[\mathcal{S}_\Omega \varphi] = \varphi$ on
$L^2(\partial\Omega)$. -/
@[simp, megatheorem_corollary]
theorem singleLayerInv_singleLayerOp {s : ℝ} {Ω : Set (EuclideanSpace ℝ (Fin 3))}
    (hs₀ : 0 < s) (hs₁ : s ≤ 1) (hΩ : TauCeti.PDE.IsBoundedCkHolderDomain 1 s Ω)
    (φ : Lp ℝ 2 (TauCeti.PDE.euclideanSurfaceMeasure Ω))
    (hφ : MemRealBoundaryH1 Ω (singleLayerOp hΩ.isBoundedLipschitzDomain φ)) :
    singleLayerInv hs₀ hs₁ hΩ hφ = φ :=
  (singleLayerOp_bijective_and_neg_definite hs₀ hs₁ hΩ).1
    (singleLayerOp_singleLayerInv hs₀ hs₁ hΩ hφ)

/-- Additivity of `LayerPotential.singleLayerInv` on `MemRealBoundaryH1 Ω`. -/
@[megatheorem_corollary]
theorem singleLayerInv_add {s : ℝ} {Ω : Set (EuclideanSpace ℝ (Fin 3))}
    (hs₀ : 0 < s) (hs₁ : s ≤ 1) (hΩ : TauCeti.PDE.IsBoundedCkHolderDomain 1 s Ω)
    {g₁ g₂ : Lp ℝ 2 (TauCeti.PDE.euclideanSurfaceMeasure Ω)}
    (hg₁ : MemRealBoundaryH1 Ω g₁) (hg₂ : MemRealBoundaryH1 Ω g₂)
    (hsum : MemRealBoundaryH1 Ω (g₁ + g₂)) :
    singleLayerInv hs₀ hs₁ hΩ hsum =
      singleLayerInv hs₀ hs₁ hΩ hg₁ + singleLayerInv hs₀ hs₁ hΩ hg₂ := by
  apply (singleLayerOp_bijective_and_neg_definite hs₀ hs₁ hΩ).1
  rw [singleLayerOp_singleLayerInv, map_add, singleLayerOp_singleLayerInv,
    singleLayerOp_singleLayerInv]

/-- Scalar homogeneity of `LayerPotential.singleLayerInv` on `MemRealBoundaryH1 Ω`. -/
@[megatheorem_corollary]
theorem singleLayerInv_smul {s : ℝ} {Ω : Set (EuclideanSpace ℝ (Fin 3))}
    (hs₀ : 0 < s) (hs₁ : s ≤ 1) (hΩ : TauCeti.PDE.IsBoundedCkHolderDomain 1 s Ω)
    (c : ℝ) {g : Lp ℝ 2 (TauCeti.PDE.euclideanSurfaceMeasure Ω)} (hg : MemRealBoundaryH1 Ω g)
    (hsmul : MemRealBoundaryH1 Ω (c • g)) :
    singleLayerInv hs₀ hs₁ hΩ hsmul = c • singleLayerInv hs₀ hs₁ hΩ hg := by
  apply (singleLayerOp_bijective_and_neg_definite hs₀ hs₁ hΩ).1
  rw [singleLayerOp_singleLayerInv, map_smul, singleLayerOp_singleLayerInv]

end SingleLayerInvertibility

/-! ### 2. Electrostatic Capacitance Matrix, Positive Definiteness, and Ball Formula -/

section CapacitanceProperties

/-- Real electrostatic capacitance matrix $C_\Omega \in \mathbb{R}^{\iota \times \iota}$ of a
finite disjoint $C^{1,s}$ resonator family $(\Omega_a)_{a \in \iota}$ in $\mathbb{R}^3$, with
$(C_\Omega)_{ab} = -\langle \mathcal{S}_\Omega^{-1}[\chi_{\partial\Omega_b}],
\chi_{\partial\Omega_a} \rangle_{L^2(\partial\Omega)}$. -/
@[megatheorem_corollary]
def capacitanceMatrix {ι : Type*} [Finite ι] {s : ℝ}
    {Ω : ι → Set (EuclideanSpace ℝ (Fin 3))} (hfam : IsDisjointResonatorFamily s Ω) :
    Matrix ι ι ℝ :=
  fun a b ↦ by
    have : Nonempty ι := ⟨b⟩
    exact -⟪singleLayerInv ((isDisjointResonatorFamily_iff.mp hfam).1 b).holder_pos
        ((isDisjointResonatorFamily_iff.mp hfam).1 b).holder_le_one
        hfam.isBoundedCkHolderDomain_iUnion (memRealBoundaryH1_componentIndicatorLp hfam b),
      componentIndicatorLp hfam a⟫_ℝ

/-- Complexified electrostatic capacitance matrix
$C_\Omega^{\mathbb{C}} \in \mathbb{C}^{\iota \times \iota}$. -/
@[megatheorem_corollary]
def capacitanceMatrixC {ι : Type*} [Finite ι] {s : ℝ}
    {Ω : ι → Set (EuclideanSpace ℝ (Fin 3))} (hfam : IsDisjointResonatorFamily s Ω) :
    Matrix ι ι ℂ :=
  (capacitanceMatrix hfam).map Complex.ofReal

/-- Component surface-integral formula
$(C_\Omega)_{ab} = -\int_{\partial\Omega_a}
\mathcal{S}_\Omega^{-1}[\chi_{\partial\Omega_b}]\,d\sigma_{\Omega_a}$. -/
@[megatheorem_corollary]
theorem capacitanceMatrix_apply_eq_neg_integral {ι : Type*} [Finite ι] {s : ℝ}
    {Ω : ι → Set (EuclideanSpace ℝ (Fin 3))} (hfam : IsDisjointResonatorFamily s Ω) (a b : ι)
    [Nonempty ι] :
    capacitanceMatrix hfam a b =
      -∫ x, singleLayerInv ((isDisjointResonatorFamily_iff.mp hfam).1 b).holder_pos
          ((isDisjointResonatorFamily_iff.mp hfam).1 b).holder_le_one
          hfam.isBoundedCkHolderDomain_iUnion (memRealBoundaryH1_componentIndicatorLp hfam b) x
        ∂TauCeti.PDE.euclideanSurfaceMeasure (Ω a) := by
  dsimp [capacitanceMatrix]
  rw [inner_componentIndicatorLp_right]

/-- Symmetry $(C_\Omega)^{\mathsf{T}} = C_\Omega$ of the electrostatic capacitance matrix. -/
@[megatheorem_corollary]
theorem capacitanceMatrix_isSymm {ι : Type*} [Finite ι] {s : ℝ}
    {Ω : ι → Set (EuclideanSpace ℝ (Fin 3))} (hfam : IsDisjointResonatorFamily s Ω) :
    (capacitanceMatrix hfam).IsSymm := by
  ext a b
  have : Nonempty ι := ⟨a⟩
  have hs₀ : 0 < s := (fam_inclusion hfam a).holder_pos
  have hs₁ : s ≤ 1 := (fam_inclusion hfam a).holder_le_one
  have hdom := hfam.isBoundedCkHolderDomain_iUnion
  let ψa := singleLayerInv hs₀ hs₁ hdom (memRealBoundaryH1_componentIndicatorLp hfam a)
  let ψb := singleLayerInv hs₀ hs₁ hdom (memRealBoundaryH1_componentIndicatorLp hfam b)
  change capacitanceMatrix hfam b a = capacitanceMatrix hfam a b
  dsimp [capacitanceMatrix]
  change -⟪ψa, componentIndicatorLp hfam b⟫_ℝ = -⟪ψb, componentIndicatorLp hfam a⟫_ℝ
  rw [← singleLayerOp_singleLayerInv hs₀ hs₁ hdom (memRealBoundaryH1_componentIndicatorLp hfam b),
    ← singleLayerOp_singleLayerInv hs₀ hs₁ hdom (memRealBoundaryH1_componentIndicatorLp hfam a),
    inner_singleLayerOp_eq, real_inner_comm]

/-- Strict positive definiteness of `LayerPotential.capacitanceMatrix`. -/
@[megatheorem_corollary]
theorem capacitanceMatrix_posDef {ι : Type*} [Finite ι] {s : ℝ}
    {Ω : ι → Set (EuclideanSpace ℝ (Fin 3))} (hfam : IsDisjointResonatorFamily s Ω) :
    (capacitanceMatrix hfam).PosDef := by
  classical
  have : Fintype ι := Fintype.ofFinite ι
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨isHermitian_of_isSymm_real (capacitanceMatrix_isSymm hfam), fun w hw ↦ ?_⟩
  obtain ⟨a₀, ha₀⟩ := Function.ne_iff.mp hw
  have : Nonempty ι := ⟨a₀⟩
  have hs₀ : 0 < s := (fam_inclusion hfam a₀).holder_pos
  have hs₁ : s ≤ 1 := (fam_inclusion hfam a₀).holder_le_one
  have hdom := hfam.isBoundedCkHolderDomain_iUnion
  let S := singleLayerOp hdom.isBoundedLipschitzDomain
  let ψ : ι → Lp ℝ 2 (TauCeti.PDE.euclideanSurfaceMeasure (⋃ c, Ω c)) := fun b ↦
    singleLayerInv hs₀ hs₁ hdom (memRealBoundaryH1_componentIndicatorLp hfam b)
  let Φ : Lp ℝ 2 (TauCeti.PDE.euclideanSurfaceMeasure (⋃ c, Ω c)) := ∑ b, w b • ψ b
  have hSΦ : S Φ = ∑ a, w a • componentIndicatorLp hfam a := by
    simp only [Φ, map_sum, map_smul, S, ψ, singleLayerOp_singleLayerInv]
  have hquad : star w ⬝ᵥ (capacitanceMatrix hfam *ᵥ w) = -⟪Φ, S Φ⟫_ℝ := by
    rw [hSΦ]
    simp only [Φ, sum_inner, inner_sum, real_inner_smul_left, real_inner_smul_right,
      dotProduct, mulVec, star_trivial, capacitanceMatrix, Finset.mul_sum,
      ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by
      dsimp [ψ]; ring
  have hΦ_ne : Φ ≠ 0 := by
    intro h0
    have hsum0 : ∑ b, w b • componentIndicatorLp hfam b = 0 := by rw [← hSΦ, h0, map_zero]
    have hin := congrArg (fun f ↦ ⟪f, componentIndicatorLp hfam a₀⟫_ℝ) hsum0
    simp only [sum_inner, real_inner_smul_left, inner_zero_left, inner_componentIndicatorLp,
      mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hin
    have hpos : 0 < (TauCeti.PDE.euclideanSurfaceMeasure (Ω a₀)).real univ :=
      ENNReal.toReal_pos (fam_inclusion hfam a₀).euclideanSurfaceMeasure_univ_pos.ne'
        (fam_inclusion hfam a₀).euclideanSurfaceMeasure_univ_lt_top.ne
    rcases mul_eq_zero.mp hin with hw0 | harea0
    · exact ha₀ hw0
    · linarith
  rw [hquad, neg_pos]
  exact (singleLayerOp_bijective_and_neg_definite hs₀ hs₁ hdom).2.1 Φ hΦ_ne

private lemma measurePreserving_addRight_euclideanSurfaceMeasure
    (D : Set (EuclideanSpace ℝ (Fin 3))) (v : EuclideanSpace ℝ (Fin 3)) :
    MeasurePreserving (fun x ↦ x + v)
      (TauCeti.PDE.euclideanSurfaceMeasure D)
      (TauCeti.PDE.euclideanSurfaceMeasure ((fun x ↦ x + v) '' D)) := by
  let Q : EuclideanSpace ℝ (Fin 3) ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin 3) :=
    AffineIsometryEquiv.constVAdd ℝ (EuclideanSpace ℝ (Fin 3)) v
  have hfn : (fun x : EuclideanSpace ℝ (Fin 3) ↦ x + v) = ⇑Q := by
    ext x; simp [Q, vadd_eq_add, add_comm]
  rw [hfn]
  refine ⟨Q.continuous.measurable, Measure.ext fun T hT ↦ ?_⟩
  rw [Measure.map_apply Q.continuous.measurable hT,
    TauCeti.PDE.euclideanSurfaceMeasure_apply D (hT.preimage Q.continuous.measurable),
    TauCeti.PDE.euclideanSurfaceMeasure_apply _ hT,
    ← Q.coe_toHomeomorph, ← Q.toHomeomorph.image_frontier, Q.coe_toHomeomorph]
  have himg : Q '' (Q ⁻¹' T ∩ frontier D) = T ∩ Q '' frontier D := by
    ext y; simp only [mem_image, mem_inter_iff, mem_preimage]
    exact ⟨fun ⟨x, ⟨hxT, hxF⟩, hxy⟩ ↦ ⟨hxy ▸ hxT, x, hxF, hxy⟩,
      fun ⟨hyT, x, hxF, hxy⟩ ↦ ⟨x, ⟨hxy.symm ▸ hyT, hxF⟩, hxy⟩⟩
  rw [← himg, Q.isometry.euclideanHausdorffMeasure_image]

/-- Rigid Euclidean translation invariance of `LayerPotential.capacitanceMatrix`. -/
@[megatheorem_corollary]
theorem capacitanceMatrix_translate {ι : Type*} [Finite ι] {s : ℝ}
    {Ω : ι → Set (EuclideanSpace ℝ (Fin 3))} (hfam : IsDisjointResonatorFamily s Ω)
    (v : EuclideanSpace ℝ (Fin 3)) :
    capacitanceMatrix (hfam.translate v) = capacitanceMatrix hfam := by
  ext a b
  have : Nonempty ι := ⟨b⟩
  have hs₀ : 0 < s := (fam_inclusion hfam b).holder_pos
  have hs₁ : s ≤ 1 := (fam_inclusion hfam b).holder_le_one
  let U := ⋃ c, Ω c
  let U' := ⋃ c, (fun x ↦ x + v) '' Ω c
  have hU' : U' = (fun x ↦ x + v) '' U := Set.image_iUnion.symm
  have hU_back : (fun y ↦ y + -v) '' U' = U := by rw [hU', image_image]; simp
  let σ := TauCeti.PDE.euclideanSurfaceMeasure U
  let σ' := TauCeti.PDE.euclideanSurfaceMeasure U'
  have hmp : MeasurePreserving (fun x ↦ x + v) σ σ' := by
    dsimp only [σ, σ']; rw [hU']; exact measurePreserving_addRight_euclideanSurfaceMeasure U v
  have hmp_inv : MeasurePreserving (fun y ↦ y + -v) σ' σ := by
    have hm := measurePreserving_addRight_euclideanSurfaceMeasure U' (-v)
    rwa [hU_back] at hm
  have hemb : MeasurableEmbedding (fun x : EuclideanSpace ℝ (Fin 3) ↦ x + v) :=
    (Homeomorph.addRight v).measurableEmbedding
  have hdom := hfam.isBoundedCkHolderDomain_iUnion
  have hdom' := (hfam.translate v).isBoundedCkHolderDomain_iUnion
  let ψ := singleLayerInv hs₀ hs₁ hdom (memRealBoundaryH1_componentIndicatorLp hfam b)
  have hψ'_mem : MemLp (fun y ↦ ψ (y + -v)) 2 σ' := (Lp.memLp ψ).comp_measurePreserving hmp_inv
  let ψ' : Lp ℝ 2 σ' := hψ'_mem.toLp (fun y ↦ ψ (y + -v))
  have hSψ_eq : ((singleLayerOp hdom.isBoundedLipschitzDomain ψ :
      Lp ℝ 2 σ) : EuclideanSpace ℝ (Fin 3) → ℝ) = componentIndicatorLp hfam b :=
    congrArg (fun f : Lp ℝ 2 σ ↦ (f : EuclideanSpace ℝ (Fin 3) → ℝ))
      (singleLayerOp_singleLayerInv hs₀ hs₁ hdom (memRealBoundaryH1_componentIndicatorLp hfam b))
  have hSψ_ae : (fun x ↦ singleLayerPotential3D U ψ x) =ᵐ[σ]
      (frontier (Ω b)).indicator (fun _ ↦ (1 : ℝ)) :=
    (coeFn_singleLayerOp hdom.isBoundedLipschitzDomain ψ).symm.trans
      ((Filter.EventuallyEq.of_eq hSψ_eq).trans (coeFn_componentIndicatorLp hfam b))
  have hpull_ae : (fun y ↦ singleLayerPotential3D U ψ (y + -v)) =ᵐ[σ']
      fun y ↦ (frontier (Ω b)).indicator (fun _ ↦ (1 : ℝ)) (y + -v) :=
    hmp_inv.quasiMeasurePreserving.ae_eq_comp hSψ_ae
  have hSψ' : singleLayerOp hdom'.isBoundedLipschitzDomain ψ' =
      componentIndicatorLp (hfam.translate v) b := by
    apply Lp.ext
    filter_upwards [coeFn_singleLayerOp hdom'.isBoundedLipschitzDomain ψ', hpull_ae,
      coeFn_componentIndicatorLp (hfam.translate v) b] with y hy1 hy2 hy3
    rw [hy1, hy3, singleLayerPotential3D_def]
    have hint_eq : ∫ z, laplaceGreen3D (y - z) * ψ' z ∂σ' =
        singleLayerPotential3D U ψ (y + -v) := by
      have hc : ∫ z, laplaceGreen3D (y - z) * ψ' z ∂σ' =
          ∫ z, laplaceGreen3D (y - z) * ψ (z + -v) ∂σ' :=
        integral_congr_ae (hψ'_mem.coeFn_toLp.mono fun z hz ↦ by dsimp only [ψ']; rw [hz])
      rw [hc, ← hmp.map_eq, hemb.integral_map, singleLayerPotential3D_def]
      refine integral_congr_ae (Eventually.of_forall fun w ↦ ?_)
      dsimp only
      rw [show y - (w + v) = y + -v - w by abel, add_neg_cancel_right]
    rw [hint_eq, hy2]
    have hfr : frontier ((fun x ↦ x + v) '' Ω b) = (fun x ↦ x + v) '' frontier (Ω b) :=
      ((Homeomorph.addRight v).image_frontier (Ω b)).symm
    have hmem_iff : y ∈ frontier ((fun x ↦ x + v) '' Ω b) ↔ y + -v ∈ frontier (Ω b) := by
      rw [hfr, mem_image]
      exact ⟨fun ⟨x, hx, hxy⟩ ↦ by subst hxy; simpa using hx,
        fun h ↦ ⟨y + -v, h, by abel⟩⟩
    by_cases hyf : y ∈ frontier ((fun x ↦ x + v) '' Ω b)
    · rw [indicator_of_mem hyf, indicator_of_mem (hmem_iff.mp hyf)]
    · rw [indicator_of_notMem hyf, indicator_of_notMem (mt hmem_iff.mpr hyf)]
  have hinv_eq : singleLayerInv hs₀ hs₁ hdom'
      (memRealBoundaryH1_componentIndicatorLp (hfam.translate v) b) = ψ' := by
    apply (singleLayerOp_bijective_and_neg_definite hs₀ hs₁ hdom').1
    rw [singleLayerOp_singleLayerInv, hSψ']
  rw [capacitanceMatrix_apply_eq_neg_integral, capacitanceMatrix_apply_eq_neg_integral]
  change -(∫ y, singleLayerInv hs₀ hs₁ hdom'
      (memRealBoundaryH1_componentIndicatorLp (hfam.translate v) b) y
      ∂TauCeti.PDE.euclideanSurfaceMeasure ((fun x ↦ x + v) '' Ω a)) =
    -(∫ x, ψ x ∂TauCeti.PDE.euclideanSurfaceMeasure (Ω a))
  rw [hinv_eq]
  congr 1
  have hrest_ae : (ψ' : EuclideanSpace ℝ (Fin 3) → ℝ) =ᵐ[
      TauCeti.PDE.euclideanSurfaceMeasure ((fun x ↦ x + v) '' Ω a)]
      fun y ↦ ψ (y + -v) := by
    rw [← (hfam.translate v).restrict_euclideanSurfaceMeasure_iUnion_eq a]
    exact ae_restrict_of_ae hψ'_mem.coeFn_toLp
  have hmp_a := measurePreserving_addRight_euclideanSurfaceMeasure (Ω a) v
  rw [integral_congr_ae hrest_ae, ← hmp_a.map_eq, hemb.integral_map]
  exact integral_congr_ae (Eventually.of_forall fun x ↦ by dsimp only; rw [add_neg_cancel_right])

/-- Exact electrostatic capacitance $4\pi R$ of an isolated ball $B(x_0, R) \subset \mathbb{R}^3$
($R > 0$). -/
@[megatheorem_corollary]
theorem capacitanceMatrix_single_ball {s R : ℝ} (hs₀ : 0 < s) (hs₁ : s ≤ 1) (hR : 0 < R)
    (x₀ : EuclideanSpace ℝ (Fin 3)) :
    capacitanceMatrix (isDisjointResonatorFamily_single_ball hs₀ hs₁ hR x₀) () () =
      4 * Real.pi * R := by
  let hfam := isDisjointResonatorFamily_single_ball hs₀ hs₁ hR x₀
  have hdom := hfam.isBoundedCkHolderDomain_iUnion
  have hU : (⋃ _ : Unit, ball x₀ R) = ball x₀ R := iUnion_const (ball x₀ R)
  let oneU : Lp ℝ 2 (TauCeti.PDE.euclideanSurfaceMeasure (⋃ _ : Unit, ball x₀ R)) :=
    componentIndicatorLp hfam ()
  have hone_ae : (oneU : EuclideanSpace ℝ (Fin 3) → ℝ) =ᵐ[
      TauCeti.PDE.euclideanSurfaceMeasure (⋃ _ : Unit, ball x₀ R)] fun _ ↦ (1 : ℝ) := by
    filter_upwards [coeFn_componentIndicatorLp hfam (),
      TauCeti.PDE.euclideanSurfaceMeasure_def (⋃ _ : Unit, ball x₀ R) ▸
        (ae_restrict_mem isClosed_frontier.measurableSet)] with y hy hyf
    rw [hy]; rw [hU] at hyf; simp [hyf]
  have hS_one : singleLayerOp hdom.isBoundedLipschitzDomain oneU = (-R) • oneU := by
    apply Lp.ext
    filter_upwards [coeFn_singleLayerOp hdom.isBoundedLipschitzDomain oneU,
      Lp.coeFn_smul (-R) oneU, hone_ae,
      TauCeti.PDE.euclideanSurfaceMeasure_def (⋃ _ : Unit, ball x₀ R) ▸
        (ae_restrict_mem isClosed_frontier.measurableSet)] with x hx hsm h1 hx_fr
    rw [hx, hsm, Pi.smul_apply, h1, smul_eq_mul, mul_one, singleLayerPotential3D_def]
    have hint : ∫ y, laplaceGreen3D (x - y) * oneU y
        ∂TauCeti.PDE.euclideanSurfaceMeasure (⋃ _ : Unit, ball x₀ R) =
        ∫ y, laplaceGreen3D (x - y) ∂TauCeti.PDE.euclideanSurfaceMeasure (ball x₀ R) := by
      have hc : ∫ y, laplaceGreen3D (x - y) * oneU y
          ∂TauCeti.PDE.euclideanSurfaceMeasure (⋃ _ : Unit, ball x₀ R) =
          ∫ y, laplaceGreen3D (x - y)
            ∂TauCeti.PDE.euclideanSurfaceMeasure (⋃ _ : Unit, ball x₀ R) :=
        integral_congr_ae (hone_ae.mono fun y hy ↦ by change _ * oneU y = _; rw [hy, mul_one])
      exact hc.trans (by rw [hU])
    rw [hint]
    rw [hU] at hx_fr
    exact integral_laplaceGreen3D_ball_eq_neg_radius x₀ hR hx_fr
  have hS_inv : singleLayerOp hdom.isBoundedLipschitzDomain ((-R⁻¹) • oneU) = oneU := by
    rw [map_smul, hS_one, smul_smul, neg_mul_neg, inv_mul_cancel₀ hR.ne', one_smul]
  have hinv : singleLayerInv hs₀ hs₁ hdom (memRealBoundaryH1_componentIndicatorLp hfam ()) =
      (-R⁻¹) • oneU := by
    apply (singleLayerOp_bijective_and_neg_definite hs₀ hs₁ hdom).1
    rw [singleLayerOp_singleLayerInv, hS_inv]
  dsimp [capacitanceMatrix]
  change -⟪singleLayerInv hs₀ hs₁ hdom (memRealBoundaryH1_componentIndicatorLp hfam ()),
    oneU⟫_ℝ = 4 * Real.pi * R
  rw [hinv, real_inner_smul_left]
  have hnorm : ⟪oneU, oneU⟫_ℝ = 4 * Real.pi * R ^ 2 := by
    have hi := inner_componentIndicatorLp hfam () ()
    simpa only [oneU, ↓reduceIte, euclideanSurfaceMeasure_ball_real_univ x₀ hR] using hi
  rw [hnorm]; field_simp [hR.ne']

end CapacitanceProperties

/-! ### 3. Loewner Subarray Monotonicity and Maxwell's Entrywise Monotonicity -/

section Monotonicity

/-- **Loewner subarray monotonicity of the capacitance matrix**: for any injective map
$f \colon \kappa \hookrightarrow \iota$ into a finite disjoint $C^{1,s}$ resonator family
$(\Omega_a)_{a \in \iota}$, the principal submatrix $(C_\Omega)_{f(\kappa) \times f(\kappa)}$
dominates $C_{\Omega \circ f}$ in the positive-semidefinite Loewner order. -/
@[megatheorem_corollary]
theorem capacitanceMatrix_submatrix_loewner_le {ι κ : Type*} [Finite ι] [Finite κ] {s : ℝ}
    {Ω : ι → Set (EuclideanSpace ℝ (Fin 3))} (hfam : IsDisjointResonatorFamily s Ω)
    {f : κ → ι} (hf : Function.Injective f) :
    ((capacitanceMatrix hfam).submatrix f f -
      capacitanceMatrix (hfam.comp_injective hf)).PosSemidef := by
  have : Fintype ι := Fintype.ofFinite ι
  have : Fintype κ := Fintype.ofFinite κ
  let hfam₁ := hfam.comp_injective hf
  have hsymm : ((capacitanceMatrix hfam).submatrix f f - capacitanceMatrix hfam₁).IsSymm :=
    ((capacitanceMatrix_isSymm hfam).submatrix f).sub (capacitanceMatrix_isSymm hfam₁)
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (isHermitian_of_isSymm_real hsymm)
    fun w ↦ ?_
  by_cases hκ : Nonempty κ
  · obtain ⟨p₀⟩ := hκ
    have : Nonempty κ := ⟨p₀⟩
    have : Nonempty ι := ⟨f p₀⟩
    have hs₀ : 0 < s := (fam_inclusion hfam₁ p₀).holder_pos
    have hs₁ : s ≤ 1 := (fam_inclusion hfam₁ p₀).holder_le_one
    let U₁ := ⋃ p, Ω (f p)
    let U₂ := ⋃ a, Ω a
    let σ₁ := TauCeti.PDE.euclideanSurfaceMeasure U₁
    let σ₂ := TauCeti.PDE.euclideanSurfaceMeasure U₂
    have hF_sub : frontier U₁ ⊆ frontier U₂ := by
      rw [hfam₁.frontier_iUnion_eq, hfam.frontier_iUnion_eq]
      exact iUnion_subset fun p ↦ subset_iUnion (fun a ↦ frontier (Ω a)) (f p)
    have hσ_rest : σ₂.restrict (frontier U₁) = σ₁ := by
      dsimp [σ₁, σ₂]
      rw [TauCeti.PDE.euclideanSurfaceMeasure_def, TauCeti.PDE.euclideanSurfaceMeasure_def,
        Measure.restrict_restrict isClosed_frontier.measurableSet,
        inter_eq_self_of_subset_left hF_sub]
    have hdom₁ := hfam₁.isBoundedCkHolderDomain_iUnion
    have hdom₂ := hfam.isBoundedCkHolderDomain_iUnion
    let S₁ := singleLayerOp hdom₁.isBoundedLipschitzDomain
    let S₂ := singleLayerOp hdom₂.isBoundedLipschitzDomain
    let ψ₁ : κ → Lp ℝ 2 σ₁ := fun p ↦
      singleLayerInv hs₀ hs₁ hdom₁ (memRealBoundaryH1_componentIndicatorLp hfam₁ p)
    let ψ₂ : κ → Lp ℝ 2 σ₂ := fun p ↦
      singleLayerInv hs₀ hs₁ hdom₂ (memRealBoundaryH1_componentIndicatorLp hfam (f p))
    let η₁ : Lp ℝ 2 σ₁ := ∑ p, w p • ψ₁ p
    let η₂ : Lp ℝ 2 σ₂ := ∑ p, w p • ψ₂ p
    let g₁ : Lp ℝ 2 σ₁ := ∑ p, w p • componentIndicatorLp hfam₁ p
    let g₂ : Lp ℝ 2 σ₂ := ∑ p, w p • componentIndicatorLp hfam (f p)
    have hS₁η₁ : S₁ η₁ = g₁ := by
      simp only [η₁, g₁, map_sum, map_smul, S₁, ψ₁, singleLayerOp_singleLayerInv]
    have hS₂η₂ : S₂ η₂ = g₂ := by
      simp only [η₂, g₂, map_sum, map_smul, S₂, ψ₂, singleLayerOp_singleLayerInv]
    have hE_mem : MemLp ((frontier U₁).indicator fun z ↦ η₁ z) 2 σ₂ := by
      rw [MeasureTheory.memLp_indicator_iff_restrict
        isClosed_frontier.measurableSet.nullMeasurableSet, hσ_rest]
      exact Lp.memLp η₁
    let Eη₁ : Lp ℝ 2 σ₂ := hE_mem.toLp ((frontier U₁).indicator fun z ↦ η₁ z)
    have hg_ind : ((frontier U₁).indicator fun x ↦ g₁ x) =ᵐ[σ₂] g₂ := by
      have hg₁_ae : (g₁ : EuclideanSpace ℝ (Fin 3) → ℝ) =ᵐ[σ₁]
          fun x ↦ ∑ p, w p * (frontier (Ω (f p))).indicator (fun _ ↦ (1 : ℝ)) x := by
        have hsum_fn : ∀ (s : Finset κ),
            ((∑ p ∈ s, w p • componentIndicatorLp hfam₁ p : Lp ℝ 2 σ₁) :
              EuclideanSpace ℝ (Fin 3) → ℝ) =ᵐ[σ₁]
              fun x ↦ ∑ p ∈ s, w p * (frontier (Ω (f p))).indicator (fun _ ↦ (1 : ℝ)) x := by
          classical
          intro s
          induction s using Finset.induction_on with
          | empty =>
            filter_upwards [Lp.coeFn_zero ℝ 2 σ₁] with x hx
            simpa [Finset.sum_empty] using hx
          | insert p s hp ih =>
            simp_rw [Finset.sum_insert hp]
            filter_upwards [Lp.coeFn_add (w p • componentIndicatorLp hfam₁ p)
              (∑ q ∈ s, w q • componentIndicatorLp hfam₁ q),
              Lp.coeFn_smul (w p) (componentIndicatorLp hfam₁ p),
              coeFn_componentIndicatorLp hfam₁ p, ih] with x h1 h2 h3 h4
            rw [h1, Pi.add_apply, h2, Pi.smul_apply, h3, h4, smul_eq_mul]
        exact hsum_fn Finset.univ
      have hg₂_ae : (g₂ : EuclideanSpace ℝ (Fin 3) → ℝ) =ᵐ[σ₂]
          fun x ↦ ∑ p, w p * (frontier (Ω (f p))).indicator (fun _ ↦ (1 : ℝ)) x := by
        have hsum_fn : ∀ (s : Finset κ),
            ((∑ p ∈ s, w p • componentIndicatorLp hfam (f p) : Lp ℝ 2 σ₂) :
              EuclideanSpace ℝ (Fin 3) → ℝ) =ᵐ[σ₂]
              fun x ↦ ∑ p ∈ s, w p * (frontier (Ω (f p))).indicator (fun _ ↦ (1 : ℝ)) x := by
          classical
          intro s
          induction s using Finset.induction_on with
          | empty =>
            filter_upwards [Lp.coeFn_zero ℝ 2 σ₂] with x hx
            simpa [Finset.sum_empty] using hx
          | insert p s hp ih =>
            simp_rw [Finset.sum_insert hp]
            filter_upwards [Lp.coeFn_add (w p • componentIndicatorLp hfam (f p))
              (∑ q ∈ s, w q • componentIndicatorLp hfam (f q)),
              Lp.coeFn_smul (w p) (componentIndicatorLp hfam (f p)),
              coeFn_componentIndicatorLp hfam (f p), ih] with x h1 h2 h3 h4
            rw [h1, Pi.add_apply, h2, Pi.smul_apply, h3, h4, smul_eq_mul]
        exact hsum_fn Finset.univ
      have hg₁_ind : ((frontier U₁).indicator fun x ↦ g₁ x) =ᵐ[σ₂]
          (frontier U₁).indicator
            (fun x ↦ ∑ p, w p * (frontier (Ω (f p))).indicator (fun _ ↦ (1 : ℝ)) x) := by
        rw [EventuallyEq, ae_iff]
        have hsub : {x | (frontier U₁).indicator (fun x ↦ g₁ x) x ≠
            (frontier U₁).indicator
              (fun x ↦ ∑ p, w p * (frontier (Ω (f p))).indicator (fun _ ↦ (1 : ℝ)) x) x} ⊆
            {x | g₁ x ≠ ∑ p, w p * (frontier (Ω (f p))).indicator (fun _ ↦ (1 : ℝ)) x} ∩
              frontier U₁ := fun x hne ↦ by
          by_cases hx : x ∈ frontier U₁
          · rw [Set.mem_ofPred_eq, indicator_of_mem hx, indicator_of_mem hx] at hne
            exact ⟨hne, hx⟩
          · simp [hx] at hne
        refine nonpos_iff_eq_zero.mp ((measure_mono hsub).trans_eq ?_)
        rw [← Measure.restrict_apply' isClosed_frontier.measurableSet, hσ_rest]
        exact ae_iff.mp hg₁_ae
      have hpt : ((frontier U₁).indicator
            fun x ↦ ∑ p, w p * (frontier (Ω (f p))).indicator (fun _ ↦ (1 : ℝ)) x) =ᵐ[σ₂]
          fun x ↦ ∑ p, w p * (frontier (Ω (f p))).indicator (fun _ ↦ (1 : ℝ)) x :=
        Eventually.of_forall fun x ↦ by
          by_cases hx : x ∈ frontier U₁
          · exact indicator_of_mem hx _
          · rw [indicator_of_notMem hx]; symm
            refine Finset.sum_eq_zero fun p _ ↦ ?_
            have hxp : x ∉ frontier (Ω (f p)) := fun h ↦
              hx (hfam₁.frontier_iUnion_eq ▸ mem_iUnion.mpr ⟨p, h⟩)
            rw [indicator_of_notMem hxp, mul_zero]
      exact hg₁_ind.trans (hpt.trans hg₂_ae.symm)
    have hinner_cross : ⟪Eη₁, S₂ η₂⟫_ℝ = ⟪η₁, g₁⟫_ℝ := by
      rw [hS₂η₂, L2.inner_def, L2.inner_def]
      have hae : (fun x ↦ ⟪Eη₁ x, g₂ x⟫_ℝ) =ᵐ[σ₂]
          (frontier U₁).indicator (fun x ↦ ⟪η₁ x, g₁ x⟫_ℝ) := by
        filter_upwards [hE_mem.coeFn_toLp, hg_ind] with x hx1 hx2
        rw [hx1, ← hx2]
        by_cases hx : x ∈ frontier U₁ <;> simp [hx]
      rw [integral_congr_ae hae, integral_indicator isClosed_frontier.measurableSet, hσ_rest]
    have hinner_comp : ⟪Eη₁, S₂ Eη₁⟫_ℝ = ⟪η₁, g₁⟫_ℝ := by
      rw [← hS₁η₁, L2.inner_def, L2.inner_def]
      have hae₂ : (fun x ↦ ⟪Eη₁ x, S₂ Eη₁ x⟫_ℝ) =ᵐ[σ₂]
          (frontier U₁).indicator (fun x ↦ η₁ x *
            ∫ y, laplaceGreen3D (x - y) * η₁ y ∂σ₁) := by
        filter_upwards [hE_mem.coeFn_toLp,
          coeFn_singleLayerOp hdom₂.isBoundedLipschitzDomain Eη₁] with x hx1 hx2
        show ⟪Eη₁ x, S₂ Eη₁ x⟫_ℝ =
          (frontier U₁).indicator (fun x ↦ η₁ x * ∫ y, laplaceGreen3D (x - y) * η₁ y ∂σ₁) x
        rw [RCLike.inner_apply, conj_trivial, hx1, hx2, singleLayerPotential3D_def]
        by_cases hx : x ∈ frontier U₁
        · rw [indicator_of_mem hx, indicator_of_mem hx]
          have hin : ∫ y, laplaceGreen3D (x - y) * Eη₁ y ∂σ₂ =
              ∫ y, laplaceGreen3D (x - y) * η₁ y ∂σ₁ := by
            have hc : ∫ y, laplaceGreen3D (x - y) * Eη₁ y ∂σ₂ =
                ∫ y, (frontier U₁).indicator (fun z ↦ laplaceGreen3D (x - z) * η₁ z) y ∂σ₂ := by
              refine integral_congr_ae (hE_mem.coeFn_toLp.mono fun y hy ↦ ?_)
              dsimp only [Eη₁]; rw [hy]
              by_cases hyf : y ∈ frontier U₁ <;> simp [hyf]
            rw [hc, integral_indicator isClosed_frontier.measurableSet, hσ_rest]
          rw [hin, mul_comm]
        · rw [indicator_of_notMem hx, indicator_of_notMem hx, mul_zero]
      have hae₁ : (fun x ↦ ⟪η₁ x, S₁ η₁ x⟫_ℝ) =ᵐ[σ₁]
          fun x ↦ η₁ x * ∫ y, laplaceGreen3D (x - y) * η₁ y ∂σ₁ := by
        filter_upwards [coeFn_singleLayerOp hdom₁.isBoundedLipschitzDomain η₁] with x hx
        rw [hx, singleLayerPotential3D_def, RCLike.inner_apply, conj_trivial, mul_comm]
      rw [integral_congr_ae hae₂, integral_indicator isClosed_frontier.measurableSet, hσ_rest,
        integral_congr_ae hae₁]
    have hq₁ : star w ⬝ᵥ (capacitanceMatrix hfam₁ *ᵥ w) = -⟪η₁, g₁⟫_ℝ := by
      simp only [η₁, g₁, sum_inner, inner_sum, real_inner_smul_left, real_inner_smul_right,
        dotProduct, mulVec, star_trivial, capacitanceMatrix, Finset.mul_sum,
        ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ by
        dsimp [ψ₁]; ring
    have hq₂ : star w ⬝ᵥ ((capacitanceMatrix hfam).submatrix f f *ᵥ w) = -⟪η₂, g₂⟫_ℝ := by
      simp only [η₂, g₂, sum_inner, inner_sum, real_inner_smul_left, real_inner_smul_right,
        dotProduct, mulVec, star_trivial, submatrix_apply, capacitanceMatrix, Finset.mul_sum,
        ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ by
        dsimp [ψ₂]; ring
    have hinner_sym : ⟪η₂, S₂ Eη₁⟫_ℝ = ⟪η₁, g₁⟫_ℝ := by
      dsimp only [S₂] at hinner_cross ⊢
      rw [inner_singleLayerOp_eq, real_inner_comm]
      exact hinner_cross
    have hdiff : star w ⬝ᵥ (((capacitanceMatrix hfam).submatrix f f -
          capacitanceMatrix hfam₁) *ᵥ w) =
        -⟪η₂ - Eη₁, S₂ (η₂ - Eη₁)⟫_ℝ := by
      rw [sub_mulVec, dotProduct_sub, hq₂, hq₁, map_sub, inner_sub_left, inner_sub_right,
        inner_sub_right, hinner_sym, hinner_cross, hinner_comp, hS₂η₂]
      ring
    rw [hdiff, neg_nonneg]
    exact inner_singleLayerOp_nonpos hs₀ hs₁ hdom₂ (η₂ - Eη₁)
  · have : IsEmpty κ := not_nonempty_iff.mp hκ
    simp

private lemma exists_cutoff_component {I : Type*} [Finite I] {s : ℝ}
    {D : I → Set (EuclideanSpace ℝ (Fin 3))} (hfam : IsDisjointResonatorFamily s D) (a : I) :
    ∃ η : EuclideanSpace ℝ (Fin 3) → ℝ,
      ContDiff ℝ 2 η ∧ HasCompactSupport η ∧ (∀ x, 0 ≤ η x) ∧
        Disjoint (tsupport (gradient η)) (frontier (⋃ c, D c)) ∧
        (∀ x ∈ frontier (D a), η x = 1) ∧
        (∀ c : I, c ≠ a → Disjoint (tsupport η) (frontier (D c))) := by
  classical
  let K : Set (EuclideanSpace ℝ (Fin 3)) := frontier (D a)
  let F_rest : Set (EuclideanSpace ℝ (Fin 3)) := ⋃ c : {c : I // c ≠ a}, frontier (D c.1)
  have hF_closed : IsClosed F_rest := isClosed_iUnion_of_finite fun _ ↦ isClosed_frontier
  let V : Set (EuclideanSpace ℝ (Fin 3)) := F_restᶜ
  have hV_open : IsOpen V := hF_closed.isOpen_compl
  have hK_comp : IsCompact K :=
    ((fam_inclusion hfam a).isBounded.isCompact_closure).of_isClosed_subset
      isClosed_frontier frontier_subset_closure
  have hKV : K ⊆ V := by
    intro x hxK hxF
    rw [mem_iUnion] at hxF
    obtain ⟨⟨c, hca⟩, hxc⟩ := hxF
    exact (hfam.pairwise_disjoint_frontier hca).le_bot ⟨hxc, hxK⟩
  obtain ⟨η, hη_cd, hη_rng, hη_one, hη_supp, hη_tsupp⟩ :=
    hK_comp.exists_contDiff_cutoff hV_open hKV
  have hη_disj_c : ∀ c : I, c ≠ a → Disjoint (tsupport η) (frontier (D c)) := fun c hca ↦
    Set.disjoint_left.mpr fun x hx_ts hx_c ↦ (hη_tsupp hx_ts) (mem_iUnion.mpr ⟨⟨c, hca⟩, hx_c⟩)
  have hts_grad_sub : tsupport (gradient η) ⊆ tsupport η := by
    refine closure_minimal (fun y hy ↦ ?_) (isClosed_tsupport η)
    by_contra hnot
    have hev : η =ᶠ[nhds y] fun _ ↦ (0 : ℝ) := by
      filter_upwards [(isClosed_tsupport η).isOpen_compl.mem_nhds hnot] with z hz
      exact image_eq_zero_of_notMem_tsupport hz
    have hgrad0 : gradient η y = 0 := by
      simp only [gradient, hev.fderiv_eq]
      rw [(hasFDerivAt_const (0 : ℝ) y).fderiv]
      simp
    exact hy hgrad0
  have hts_grad_compl : tsupport (gradient η) ⊆ (interior (η ⁻¹' {1}))ᶜ := by
    refine closure_minimal (fun y hy hmem ↦ ?_) isOpen_interior.isClosed_compl
    have hev : η =ᶠ[nhds y] fun _ ↦ (1 : ℝ) := by
      filter_upwards [isOpen_interior.mem_nhds hmem] with z hz
      exact mem_singleton_iff.mp (mem_preimage.mp (interior_subset hz))
    have hgrad0 : gradient η y = 0 := by
      simp only [gradient, hev.fderiv_eq]
      rw [(hasFDerivAt_const (1 : ℝ) y).fderiv]
      simp
    exact hy hgrad0
  have h_grad_disj : Disjoint (tsupport (gradient η)) (frontier (⋃ c, D c)) := by
    refine Set.disjoint_left.mpr fun x hx_g hx_fr ↦ ?_
    rw [hfam.frontier_iUnion_eq, mem_iUnion] at hx_fr
    obtain ⟨c, hxc⟩ := hx_fr
    by_cases hca : c = a
    · subst hca
      exact (hts_grad_compl hx_g) (hη_one hxc)
    · exact (hη_disj_c c hca).le_bot ⟨hts_grad_sub hx_g, hxc⟩
  refine ⟨η, hη_cd.of_le (by simp), hη_supp, fun x ↦ (hη_rng ⟨x, rfl⟩).1, h_grad_disj,
    fun x hx ↦ mem_singleton_iff.mp (mem_preimage.mp (interior_subset (hη_one hx))), hη_disj_c⟩

private lemma integral_cutoff_mul_eq_inner {I : Type*} [Finite I] {s : ℝ}
    {D : I → Set (EuclideanSpace ℝ (Fin 3))} (hfam : IsDisjointResonatorFamily s D) (a : I)
    {η : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hη_one : ∀ x ∈ frontier (D a), η x = 1)
    (hη_disj : ∀ c : I, c ≠ a → Disjoint (tsupport η) (frontier (D c)))
    (f : Lp ℝ 2 (TauCeti.PDE.euclideanSurfaceMeasure (⋃ c, D c))) :
    ∫ y, η y * f y ∂TauCeti.PDE.euclideanSurfaceMeasure (⋃ c, D c) =
      ⟪f, componentIndicatorLp hfam a⟫_ℝ := by
  rw [inner_componentIndicatorLp_right, ← hfam.restrict_euclideanSurfaceMeasure_iUnion_eq a,
    ← integral_indicator isClosed_frontier.measurableSet]
  refine integral_congr_ae ?_
  have hae_fr : ∀ᵐ y ∂TauCeti.PDE.euclideanSurfaceMeasure (⋃ c, D c),
      y ∈ frontier (⋃ c, D c) := by
    rw [TauCeti.PDE.euclideanSurfaceMeasure_def]
    exact ae_restrict_mem isClosed_frontier.measurableSet
  filter_upwards [hae_fr] with y hy
  rw [hfam.frontier_iUnion_eq, mem_iUnion] at hy
  obtain ⟨c, hc⟩ := hy
  by_cases hca : c = a
  · subst hca
    rw [indicator_of_mem hc, hη_one y hc, one_mul]
  · have hy_not_a : y ∉ frontier (D a) := fun ha ↦
      (hfam.pairwise_disjoint_frontier hca).le_bot ⟨hc, ha⟩
    have hy_not_ts : y ∉ tsupport η := fun hts ↦
      (hη_disj c hca).le_bot ⟨hts, hc⟩
    have hη0 : η y = 0 := image_eq_zero_of_notMem_tsupport hy_not_ts
    rw [indicator_of_notMem hy_not_a, hη0, zero_mul]

/-- **Maxwell off-diagonal nonpositivity for equilibrium single-layer densities** (Maxwell 1873,
*Treatise on Electricity and Magnetism*, vol. I, §§87–90; Pólya–Szegő 1951, *Isoperimetric
Inequalities in Mathematical Physics*, Princeton Univ. Press, Ch. II; Diaz–Herrera 2011,
*Journal of Electrostatics* 69(6), 587–595): for any finite disjoint $C^{1,s}$ resonator family
$(D_a)_{a \in I}$ in $\mathbb{R}^3$ and distinct indices $a \neq b$, if $\psi \in L^2(\partial D)$
solves $\mathcal{S}_D \psi = \chi_{\partial D_b}$, then
$-\langle \psi, \chi_{\partial D_a} \rangle_{L^2(\partial D)} \le 0$. -/
theorem capacitance_offDiag_nonpos_of_singleLayerOp
    {I : Type*} [Finite I] [Nonempty I] {s : ℝ}
    {D : I → Set (EuclideanSpace ℝ (Fin 3))} (hfam : IsDisjointResonatorFamily s D)
    {a b : I} (hab : a ≠ b)
    (psi : Lp ℝ 2 (TauCeti.PDE.euclideanSurfaceMeasure (⋃ c, D c)))
    (hpsi : singleLayerOp hfam.isBoundedCkHolderDomain_iUnion.isBoundedLipschitzDomain psi =
      componentIndicatorLp hfam b) :
    -⟪psi, componentIndicatorLp hfam a⟫_ℝ ≤ 0 := by
  let hdom := hfam.isBoundedCkHolderDomain_iUnion.isBoundedLipschitzDomain
  let σ := TauCeti.PDE.euclideanSurfaceMeasure (⋃ c, D c)
  obtain ⟨η, hη_cd, hη_supp, hη_nn, hη_grad, hη_one, hη_disj⟩ := exists_cutoff_component hfam a
  have hS_ae : (singleLayerOp hdom psi : EuclideanSpace ℝ (Fin 3) → ℝ) =ᵐ[σ]
      (frontier (D b)).indicator (fun _ ↦ (1 : ℝ)) := by
    have h1 : (singleLayerOp hdom psi : EuclideanSpace ℝ (Fin 3) → ℝ) =
        (componentIndicatorLp hfam b : EuclideanSpace ℝ (Fin 3) → ℝ) :=
      congrArg (fun g : Lp ℝ 2 σ ↦ (g : EuclideanSpace ℝ (Fin 3) → ℝ)) hpsi
    exact (EventuallyEq.of_eq h1).trans (coeFn_componentIndicatorLp hfam b)
  have hS_nn : 0 ≤ᵐ[σ] singleLayerOp hdom psi := by
    filter_upwards [hS_ae] with x hx
    change (0 : ℝ) ≤ singleLayerOp hdom psi x
    rw [hx]
    by_cases hx_b : x ∈ frontier (D b) <;> simp [hx_b]
  have hS_zero : ∀ᵐ x ∂σ, x ∈ tsupport η → singleLayerOp hdom psi x = 0 := by
    filter_upwards [hS_ae] with x hx hx_ts
    have hx_nb : x ∉ frontier (D b) := fun hx_b ↦ (hη_disj b hab.symm).le_bot ⟨hx_ts, hx_b⟩
    rw [hx, indicator_of_notMem hx_nb]
  have hineq := PaperLib.LayerPotential.integral_frontier_neg_le_zero_of_singleLayerOp_nonneg
    hdom psi hS_nn hη_cd hη_supp hη_nn hη_grad hS_zero
  rwa [integral_cutoff_mul_eq_inner hfam a hη_one hη_disj psi] at hineq

/-- **Maxwell entrywise domain monotonicity for equilibrium single-layer densities** (Maxwell 1873,
*Treatise on Electricity and Magnetism*, vol. I, §§87–90; Pólya–Szegő 1951, *Isoperimetric
Inequalities in Mathematical Physics*, Princeton Univ. Press, Ch. II; Diaz–Herrera 2011,
*Journal of Electrostatics* 69(6), 587–595): for any finite disjoint $C^{1,s}$ resonator family
$(D_a)_{a \in I}$ in $\mathbb{R}^3$ and any injection $f \colon K \hookrightarrow I$, adding
grounded conductors increases every entry $-\langle \psi_1, \chi_{\partial D_{f(p)}} \rangle \le
-\langle \psi_2, \chi_{\partial D_{f(p)}} \rangle$. -/
theorem capacitance_domain_mono_of_singleLayerOp
    {I K : Type*} [Finite I] [Finite K] [Nonempty I] [Nonempty K] {s : ℝ}
    {D : I → Set (EuclideanSpace ℝ (Fin 3))} (hfam : IsDisjointResonatorFamily s D)
    {f : K → I} (hf : Function.Injective f) (p q : K)
    (psi1 : Lp ℝ 2 (TauCeti.PDE.euclideanSurfaceMeasure (⋃ c, D (f c))))
    (psi2 : Lp ℝ 2 (TauCeti.PDE.euclideanSurfaceMeasure (⋃ c, D c)))
    (hpsi1 : singleLayerOp
      (hfam.comp_injective hf).isBoundedCkHolderDomain_iUnion.isBoundedLipschitzDomain psi1 =
      componentIndicatorLp (hfam.comp_injective hf) q)
    (hpsi2 : singleLayerOp hfam.isBoundedCkHolderDomain_iUnion.isBoundedLipschitzDomain psi2 =
      componentIndicatorLp hfam (f q)) :
    -⟪psi1, componentIndicatorLp (hfam.comp_injective hf) p⟫_ℝ ≤
      -⟪psi2, componentIndicatorLp hfam (f p)⟫_ℝ := by
  let hfam₁ := hfam.comp_injective hf
  let U₁ := ⋃ c, D (f c)
  let U₂ := ⋃ c, D c
  let σ₁ := TauCeti.PDE.euclideanSurfaceMeasure U₁
  let σ₂ := TauCeti.PDE.euclideanSurfaceMeasure U₂
  let hdom₁ := hfam₁.isBoundedCkHolderDomain_iUnion.isBoundedLipschitzDomain
  let hdom₂ := hfam.isBoundedCkHolderDomain_iUnion.isBoundedLipschitzDomain
  have hF_sub : frontier U₁ ⊆ frontier U₂ := by
    rw [hfam₁.frontier_iUnion_eq, hfam.frontier_iUnion_eq]
    exact iUnion_subset fun c ↦ subset_iUnion (fun a ↦ frontier (D a)) (f c)
  have hσ_rest : σ₂.restrict (frontier U₁) = σ₁ := by
    dsimp [σ₁, σ₂]
    rw [TauCeti.PDE.euclideanSurfaceMeasure_def, TauCeti.PDE.euclideanSurfaceMeasure_def,
      Measure.restrict_restrict isClosed_frontier.measurableSet,
      inter_eq_self_of_subset_left hF_sub]
  have hE_mem : MemLp ((frontier U₁).indicator fun z ↦ psi1 z) 2 σ₂ := by
    rw [MeasureTheory.memLp_indicator_iff_restrict
      isClosed_frontier.measurableSet.nullMeasurableSet, hσ_rest]
    exact Lp.memLp psi1
  let Epsi1 : Lp ℝ 2 σ₂ := hE_mem.toLp ((frontier U₁).indicator fun z ↦ psi1 z)
  have hU_ext (x : EuclideanSpace ℝ (Fin 3)) :
      singleLayerPotential3D U₂ Epsi1 x = singleLayerPotential3D U₁ psi1 x := by
    rw [singleLayerPotential3D_def, singleLayerPotential3D_def]
    have hc : ∫ y, laplaceGreen3D (x - y) * Epsi1 y ∂σ₂ =
        ∫ y, (frontier U₁).indicator (fun z ↦ laplaceGreen3D (x - z) * psi1 z) y ∂σ₂ := by
      refine integral_congr_ae (hE_mem.coeFn_toLp.mono fun y hy ↦ ?_)
      dsimp only [Epsi1]; rw [hy]
      by_cases hyf : y ∈ frontier U₁ <;> simp [hyf]
    rw [hc, integral_indicator isClosed_frontier.measurableSet, hσ_rest]
  have hS1_ae : (singleLayerOp hdom₁ psi1 : EuclideanSpace ℝ (Fin 3) → ℝ) =ᵐ[σ₁]
      (frontier (D (f q))).indicator (fun _ ↦ (1 : ℝ)) := by
    have h1 : (singleLayerOp hdom₁ psi1 : EuclideanSpace ℝ (Fin 3) → ℝ) =
        (componentIndicatorLp hfam₁ q : EuclideanSpace ℝ (Fin 3) → ℝ) :=
      congrArg (fun g : Lp ℝ 2 σ₁ ↦ (g : EuclideanSpace ℝ (Fin 3) → ℝ)) hpsi1
    exact (EventuallyEq.of_eq h1).trans (coeFn_componentIndicatorLp hfam₁ q)
  have hS1_nn : 0 ≤ᵐ[σ₁] singleLayerOp hdom₁ psi1 := by
    filter_upwards [hS1_ae] with x hx
    change (0 : ℝ) ≤ singleLayerOp hdom₁ psi1 x
    rw [hx]
    by_cases hx_q : x ∈ frontier (D (f q)) <;> simp [hx_q]
  have hU1_nn : ∀ x ∈ (frontier U₁)ᶜ, 0 ≤ singleLayerPotential3D U₁ psi1 x :=
    PaperLib.LayerPotential.singleLayerPotential3D_nonneg_of_singleLayerOp_nonneg
      hdom₁ psi1 hS1_nn
  have hS2_ae : (singleLayerOp hdom₂ psi2 : EuclideanSpace ℝ (Fin 3) → ℝ) =ᵐ[σ₂]
      (frontier (D (f q))).indicator (fun _ ↦ (1 : ℝ)) := by
    have h2 : (singleLayerOp hdom₂ psi2 : EuclideanSpace ℝ (Fin 3) → ℝ) =
        (componentIndicatorLp hfam (f q) : EuclideanSpace ℝ (Fin 3) → ℝ) :=
      congrArg (fun g : Lp ℝ 2 σ₂ ↦ (g : EuclideanSpace ℝ (Fin 3) → ℝ)) hpsi2
    exact (EventuallyEq.of_eq h2).trans (coeFn_componentIndicatorLp hfam (f q))
  have hae_on_F1 : ∀ᵐ x ∂σ₂, x ∈ frontier U₁ →
      singleLayerPotential3D U₁ psi1 x =
        (frontier (D (f q))).indicator (fun _ ↦ (1 : ℝ)) x := by
    rw [← ae_restrict_iff' isClosed_frontier.measurableSet, hσ_rest]
    exact (coeFn_singleLayerOp hdom₁ psi1).symm.trans hS1_ae
  let ψ : Lp ℝ 2 σ₂ := Epsi1 - psi2
  have hSψ_eq : (singleLayerOp hdom₂ ψ : EuclideanSpace ℝ (Fin 3) → ℝ) =ᵐ[σ₂]
      fun x ↦ singleLayerPotential3D U₁ psi1 x -
        (frontier (D (f q))).indicator (fun _ ↦ (1 : ℝ)) x := by
    have hsub_map : singleLayerOp hdom₂ ψ =
        singleLayerOp hdom₂ Epsi1 - singleLayerOp hdom₂ psi2 := map_sub _ _ _
    have hsub_ae : (singleLayerOp hdom₂ ψ : EuclideanSpace ℝ (Fin 3) → ℝ) =ᵐ[σ₂]
        fun x ↦ singleLayerOp hdom₂ Epsi1 x - singleLayerOp hdom₂ psi2 x := by
      rw [hsub_map]
      exact Lp.coeFn_sub _ _
    filter_upwards [hsub_ae, coeFn_singleLayerOp hdom₂ Epsi1, hS2_ae] with x hx1 hx2 hx3
    rw [hx1, hx2, hU_ext x, hx3]
  have hSψ_nn : 0 ≤ᵐ[σ₂] singleLayerOp hdom₂ ψ := by
    filter_upwards [hSψ_eq, hae_on_F1] with x hx hxF
    change (0 : ℝ) ≤ singleLayerOp hdom₂ ψ x
    rw [hx]
    by_cases hx1 : x ∈ frontier U₁
    · rw [hxF hx1, sub_self]
    · have hx_nq : x ∉ frontier (D (f q)) := fun hq ↦
        hx1 (hfam₁.frontier_iUnion_eq ▸ mem_iUnion.mpr ⟨q, hq⟩)
      rw [indicator_of_notMem hx_nq, sub_zero]
      exact hU1_nn x hx1
  obtain ⟨η, hη_cd, hη_supp, hη_nn, hη_grad, hη_one, hη_disj⟩ :=
    exists_cutoff_component hfam (f p)
  have hae_fr₂ : ∀ᵐ x ∂σ₂, x ∈ frontier U₂ := by
    dsimp only [σ₂]
    rw [TauCeti.PDE.euclideanSurfaceMeasure_def]
    exact ae_restrict_mem isClosed_frontier.measurableSet
  have hSψ_zero : ∀ᵐ x ∂σ₂, x ∈ tsupport η → singleLayerOp hdom₂ ψ x = 0 := by
    filter_upwards [hSψ_eq, hae_on_F1, hae_fr₂] with x hx hxF hx_fr hx_ts
    rw [hfam.frontier_iUnion_eq, mem_iUnion] at hx_fr
    obtain ⟨c, hc⟩ := hx_fr
    have hcfp : c = f p := by
      by_contra hne
      exact (hη_disj c hne).le_bot ⟨hx_ts, hc⟩
    subst hcfp
    have hx1 : x ∈ frontier U₁ := hfam₁.frontier_iUnion_eq ▸ mem_iUnion.mpr ⟨p, hc⟩
    rw [hx, hxF hx1, sub_self]
  have hineq := PaperLib.LayerPotential.integral_frontier_neg_le_zero_of_singleLayerOp_nonneg
    hdom₂ ψ hSψ_nn hη_cd hη_supp hη_nn hη_grad hSψ_zero
  rw [integral_cutoff_mul_eq_inner hfam (f p) hη_one hη_disj ψ] at hineq
  have hE_inner : ⟪Epsi1, componentIndicatorLp hfam (f p)⟫_ℝ =
      ⟪psi1, componentIndicatorLp hfam₁ p⟫_ℝ := by
    rw [inner_componentIndicatorLp_right, inner_componentIndicatorLp_right]
    refine integral_congr_ae ?_
    have hrest_fp : σ₂.restrict (frontier (D (f p))) =
        TauCeti.PDE.euclideanSurfaceMeasure (D (f p)) :=
      hfam.restrict_euclideanSurfaceMeasure_iUnion_eq (f p)
    have hE_fp : (Epsi1 : EuclideanSpace ℝ (Fin 3) → ℝ) =ᵐ[
        TauCeti.PDE.euclideanSurfaceMeasure (D (f p))]
        (frontier U₁).indicator fun z ↦ psi1 z := by
      rw [← hrest_fp]
      exact ae_restrict_of_ae hE_mem.coeFn_toLp
    have hae_fp : ∀ᵐ x ∂TauCeti.PDE.euclideanSurfaceMeasure (D (f p)),
        x ∈ frontier (D (f p)) := by
      rw [TauCeti.PDE.euclideanSurfaceMeasure_def]
      exact ae_restrict_mem isClosed_frontier.measurableSet
    filter_upwards [hE_fp, hae_fp] with x hx1 hx2
    have hxU1 : x ∈ frontier U₁ := hfam₁.frontier_iUnion_eq ▸ mem_iUnion.mpr ⟨p, hx2⟩
    rw [hx1, indicator_of_mem hxU1]
  have hsub_inner : ⟪ψ, componentIndicatorLp hfam (f p)⟫_ℝ =
      ⟪psi1, componentIndicatorLp hfam₁ p⟫_ℝ - ⟪psi2, componentIndicatorLp hfam (f p)⟫_ℝ := by
    dsimp only [ψ]
    rw [inner_sub_left, hE_inner]
  rw [hsub_inner] at hineq
  linarith

/-- Combined off-diagonal nonpositivity and entrywise domain monotonicity for equilibrium
single-layer densities. -/
theorem capacitance_offDiag_and_domain_mono
    {ι κ : Type*} [Finite ι] [Finite κ] {s : ℝ}
    {Ω : ι → Set (EuclideanSpace ℝ (Fin 3))} (hfam : IsDisjointResonatorFamily s Ω)
    {f : κ → ι} (hf : Function.Injective f) :
    (∀ a b : ι, a ≠ b →
      ∀ [Nonempty ι] (ψ : Lp ℝ 2 (TauCeti.PDE.euclideanSurfaceMeasure (⋃ c, Ω c))),
        singleLayerOp hfam.isBoundedCkHolderDomain_iUnion.isBoundedLipschitzDomain ψ =
            componentIndicatorLp hfam b →
          -⟪ψ, componentIndicatorLp hfam a⟫_ℝ ≤ 0) ∧
      (∀ (p q : κ) [Nonempty κ] [Nonempty ι]
          (ψ₁ : Lp ℝ 2 (TauCeti.PDE.euclideanSurfaceMeasure (⋃ c, Ω (f c))))
          (ψ₂ : Lp ℝ 2 (TauCeti.PDE.euclideanSurfaceMeasure (⋃ c, Ω c))),
        singleLayerOp
            (hfam.comp_injective hf).isBoundedCkHolderDomain_iUnion.isBoundedLipschitzDomain ψ₁ =
            componentIndicatorLp (hfam.comp_injective hf) q →
          singleLayerOp hfam.isBoundedCkHolderDomain_iUnion.isBoundedLipschitzDomain ψ₂ =
              componentIndicatorLp hfam (f q) →
            -⟪ψ₁, componentIndicatorLp (hfam.comp_injective hf) p⟫_ℝ ≤
              -⟪ψ₂, componentIndicatorLp hfam (f p)⟫_ℝ) :=
  ⟨fun _ _ hab _ ψ hψ ↦ capacitance_offDiag_nonpos_of_singleLayerOp hfam hab ψ hψ,
    fun p q _ _ ψ₁ ψ₂ hψ₁ hψ₂ ↦ capacitance_domain_mono_of_singleLayerOp hfam hf p q ψ₁ ψ₂ hψ₁ hψ₂⟩

/-- Off-diagonal entries of `LayerPotential.capacitanceMatrix` are nonpositive. -/
@[megatheorem_corollary]
theorem capacitanceMatrix_offDiag_nonpos {ι : Type*} [Finite ι] {s : ℝ}
    {Ω : ι → Set (EuclideanSpace ℝ (Fin 3))} (hfam : IsDisjointResonatorFamily s Ω)
    {a b : ι} (hab : a ≠ b) :
    capacitanceMatrix hfam a b ≤ 0 := by
  have : Nonempty ι := ⟨b⟩
  have hs₀ : 0 < s := (fam_inclusion hfam b).holder_pos
  have hs₁ : s ≤ 1 := (fam_inclusion hfam b).holder_le_one
  have hdom := hfam.isBoundedCkHolderDomain_iUnion
  let ψ := singleLayerInv hs₀ hs₁ hdom (memRealBoundaryH1_componentIndicatorLp hfam b)
  have hSψ : singleLayerOp hdom.isBoundedLipschitzDomain ψ = componentIndicatorLp hfam b :=
    singleLayerOp_singleLayerInv hs₀ hs₁ hdom _
  have hmono := (capacitance_offDiag_and_domain_mono hfam Function.injective_id).1 a b hab ψ hSψ
  simpa [capacitanceMatrix, ψ] using hmono

/-- Entrywise domain monotonicity of `LayerPotential.capacitanceMatrix` along any injection
$f \colon \kappa \hookrightarrow \iota$. -/
@[megatheorem_corollary]
theorem capacitanceMatrix_le_of_injective {ι κ : Type*} [Finite ι] [Finite κ] {s : ℝ}
    {Ω : ι → Set (EuclideanSpace ℝ (Fin 3))} (hfam : IsDisjointResonatorFamily s Ω)
    {f : κ → ι} (hf : Function.Injective f) (p q : κ) :
    capacitanceMatrix (hfam.comp_injective hf) p q ≤ capacitanceMatrix hfam (f p) (f q) := by
  have : Nonempty κ := ⟨q⟩
  have : Nonempty ι := ⟨f q⟩
  have hs₀ : 0 < s := (fam_inclusion hfam (f q)).holder_pos
  have hs₁ : s ≤ 1 := (fam_inclusion hfam (f q)).holder_le_one
  have hdom₁ := (hfam.comp_injective hf).isBoundedCkHolderDomain_iUnion
  have hdom₂ := hfam.isBoundedCkHolderDomain_iUnion
  let ψ₁ := singleLayerInv hs₀ hs₁ hdom₁
    (memRealBoundaryH1_componentIndicatorLp (hfam.comp_injective hf) q)
  let ψ₂ := singleLayerInv hs₀ hs₁ hdom₂ (memRealBoundaryH1_componentIndicatorLp hfam (f q))
  have hS₁ : singleLayerOp hdom₁.isBoundedLipschitzDomain ψ₁ =
      componentIndicatorLp (hfam.comp_injective hf) q :=
    singleLayerOp_singleLayerInv hs₀ hs₁ hdom₁ _
  have hS₂ : singleLayerOp hdom₂.isBoundedLipschitzDomain ψ₂ = componentIndicatorLp hfam (f q) :=
    singleLayerOp_singleLayerInv hs₀ hs₁ hdom₂ _
  have hmono := (capacitance_offDiag_and_domain_mono hfam hf).2 p q ψ₁ ψ₂ hS₁ hS₂
  simpa [capacitanceMatrix, ψ₁, ψ₂] using hmono

end Monotonicity

attribute [megatheorem_corollary] singleLayerInv.congr_simp capacitanceMatrix.congr_simp

end PaperLib.LayerPotential

end
