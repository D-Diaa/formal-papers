/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.LinearAlgebra.SymplecticGroup
public import TauCeti.AlgebraicTopology.UniversalCover.LensSpace.FundamentalGroup

import TauCeti.Data.ZMod.Units

/-!
# Heegaard Genus, Lens-Space Torsion Linking Forms, and Classification

This module develops the integral symplectic algebra of genus-`g` Heegaard splittings on Mathlib's
canonical symplectic group `Matrix.symplecticGroup (Fin g) ℤ`, stabilization and connected-sum
subadditivity, genus-one lens spaces `L(p, q)` together with their fundamental groups and
Seifert–Poincaré torsion linking forms, Whitehead's quadratic-residue homotopy classification, and
the Bonahon–Brody handlebody classification.

All results are proved under standard Lean axioms.

## Main definitions

* `PaperLib.LowDimTopology.ThreeManifold.HeegaardGluing`: genus-`g` Heegaard gluing matrices in
  `Matrix.symplecticGroup (Fin g) ℤ`, block accessors, `heegaardPresentationMap`, and
  `heegaardFirstHomology`.
* `PaperLib.LowDimTopology.ThreeManifold.IsHandlebodyMatrix`,
  `PaperLib.LowDimTopology.ThreeManifold.HandlebodyEquiv`: meridian-preserving lower
  block-triangular symplectic matrices and handlebody equivalence.
* `PaperLib.LowDimTopology.ThreeManifold.s3Gluing`,
  `PaperLib.LowDimTopology.ThreeManifold.heegaardConnectedSum`,
  `PaperLib.LowDimTopology.ThreeManifold.heegaardStabilize`: connected sums and stabilization of
  Heegaard gluing matrices.
* `PaperLib.LowDimTopology.ThreeManifold.lensSpaceGluing`,
  `PaperLib.LowDimTopology.ThreeManifold.lensSpaceLinkingForm`,
  `PaperLib.LowDimTopology.ThreeManifold.Genus1ExtendedEquiv`: genus-one lens space gluing
  matrices, the Seifert–Poincaré torsion linking form `ℤ/pℤ × ℤ/pℤ → ℚ/ℤ`, and extended genus-one
  handlebody equivalence.

## Main results

* `PaperLib.LowDimTopology.ThreeManifold.mem_symplecticGroup_g1_iff_det`: genus-one
  characterization `M ∈ Matrix.symplecticGroup (Fin 1) ℤ ↔ M.det = 1`.
* `PaperLib.LowDimTopology.ThreeManifold.firstHomology_finrank_le`,
  `PaperLib.LowDimTopology.ThreeManifold.firstHomology_fg`: rank and generator bounds for `H₁`.
* `PaperLib.LowDimTopology.ThreeManifold.heegaardStabilization_connectedSum_subadd`: stabilization
  invariance, connected-sum homology product, and presentation-genus subadditivity.
* `PaperLib.LowDimTopology.ThreeManifold.lensSpace_piOne_iso_firstHomology`: agreement between
  `π₁(TauCeti.LensSpace p ![1, q])` and `H₁` of `lensSpaceGluing`.
* `PaperLib.LowDimTopology.ThreeManifold.lensSpace_torsionLinkingForm_qOverP`: explicit formula,
  symmetry, bi-additivity, and nondegeneracy of `lensSpaceLinkingForm`.
* `PaperLib.LowDimTopology.ThreeManifold.lensSpace_homotopyClass_quadraticResidue`: Whitehead's
  quadratic-residue criterion for oriented and unoriented linking-form isometries.
* `PaperLib.LowDimTopology.ThreeManifold.genus1ExtendedEquiv_lensSpace_iff`: Bonahon–Brody
  classification `q₂ ≡ ±q₁^{±1} (mod p)` of genus-one lens-space gluing matrices.
* Concrete separations for `L(5, 1)` vs `L(5, 2)`, `L(7, 1)` vs `L(7, 2)`, and `L(7, 1)` vs
  `L(7, 3)`.

## References

* J. W. Alexander, *Note on Two Three-Dimensional Manifolds with the Same Group*,
  Trans. Amer. Math. Soc. **20** (1919), 339–342, doi:10.1090/s0002-9947-1919-1501131-0.
* K. Reidemeister, *Homotopieringe und Linsenräume*,
  Abh. Math. Sem. Univ. Hamburg **11** (1935), 102–109, doi:10.1007/bf02940717.
* J. H. C. Whitehead, *On Incidence Matrices, Nuclei and Homotopy Types*,
  Ann. of Math. **42** (1941), 1197–1239, doi:10.2307/1970465.
* E. J. Brody, *The Topological Classification of the Lens Spaces*,
  Ann. of Math. **71** (1960), 163–184, doi:10.2307/1969884.
* D. Rolfsen, *Knots and Links*, Mathematics Lecture Series **7**, Publish or Perish, 1976,
  ISBN 0-914098-16-0 (Chapter 9).
* F. Bonahon and J.-P. Otal, *Scindements de Heegaard des espaces lenticulaires*,
  Ann. Sci. Éc. Norm. Supér. **16** (1983), 451–466, doi:10.24033/asens.1455.
* N. Saveliev, *Lectures on the Topology of 3-Manifolds*, De Gruyter, 1999,
  doi:10.1515/9783110806359, ISBN 978-3-11-016272-1.
* J. Hempel, *3-Manifolds*, AMS Chelsea Publishing **349**, 2004,
  doi:10.1090/chel/349, ISBN 978-0-8218-3695-8.

## Tags

Heegaard splitting, symplectic group, lens space, torsion linking form, Whitehead classification,
Bonahon–Brody classification
-/

public section

namespace PaperLib.LowDimTopology.ThreeManifold

/-! ### 1. Symplectic Matrices and `HeegaardGluing` -/

private lemma reindex_finSumFinEquiv_det (M : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℤ) :
    M.det = M (Sum.inl 0) (Sum.inl 0) * M (Sum.inr 0) (Sum.inr 0) -
      M (Sum.inl 0) (Sum.inr 0) * M (Sum.inr 0) (Sum.inl 0) := by
  have hdet : M.det = (M.reindex finSumFinEquiv finSumFinEquiv).det :=
    (Matrix.det_reindex_self finSumFinEquiv M).symm
  rw [hdet, Matrix.det_fin_two]; rfl

/-- At genus `g = 1`, `M ∈ Matrix.symplecticGroup (Fin 1) ℤ` holds if and only if `det M = 1`. -/
theorem mem_symplecticGroup_g1_iff_det
    (M : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℤ) :
    M ∈ Matrix.symplecticGroup (Fin 1) ℤ ↔ M.det = 1 := by
  rw [SymplecticGroup.mem_iff', reindex_finSumFinEquiv_det]
  constructor
  · intro h
    have h12 := congrFun (congrFun h (Sum.inl 0)) (Sum.inr 0)
    simp [Matrix.mul_apply, Fintype.sum_sum_type, Matrix.J] at h12
    linarith
  · intro h
    ext i j
    rcases i with i | i <;> rcases j with j | j <;> rw [Fin.eq_zero i, Fin.eq_zero j] <;>
      simp [Matrix.mul_apply, Fintype.sum_sum_type, Matrix.J] <;> linarith

/-- Algebraic genus-`g` Heegaard gluing matrix: an element of `Matrix.symplecticGroup (Fin g) ℤ`. -/
abbrev HeegaardGluing (g : ℕ) : Type := Matrix.symplecticGroup (Fin g) ℤ

/-- Upper-left `g × g` block of a Heegaard gluing matrix. -/
@[expose] def heegaardBlockAA {g : ℕ} (D : HeegaardGluing g) : Matrix (Fin g) (Fin g) ℤ :=
  D.1.toBlocks₁₁

/-- Upper-right `g × g` block of a Heegaard gluing matrix (relators of `H₁(M; ℤ)`). -/
@[expose] def heegaardBlockAB {g : ℕ} (D : HeegaardGluing g) : Matrix (Fin g) (Fin g) ℤ :=
  D.1.toBlocks₁₂

/-- Lower-left `g × g` block of a Heegaard gluing matrix. -/
@[expose] def heegaardBlockBA {g : ℕ} (D : HeegaardGluing g) : Matrix (Fin g) (Fin g) ℤ :=
  D.1.toBlocks₂₁

/-- Lower-right `g × g` block of a Heegaard gluing matrix. -/
@[expose] def heegaardBlockBB {g : ℕ} (D : HeegaardGluing g) : Matrix (Fin g) (Fin g) ℤ :=
  D.1.toBlocks₂₂

/-- Definitional characterization of `heegaardBlockAA`. -/
theorem heegaardBlockAA_def {g : ℕ} (D : HeegaardGluing g) :
    heegaardBlockAA D = D.1.toBlocks₁₁ := rfl

/-- Definitional characterization of `heegaardBlockAB`. -/
theorem heegaardBlockAB_def {g : ℕ} (D : HeegaardGluing g) :
    heegaardBlockAB D = D.1.toBlocks₁₂ := rfl

/-- Definitional characterization of `heegaardBlockBA`. -/
theorem heegaardBlockBA_def {g : ℕ} (D : HeegaardGluing g) :
    heegaardBlockBA D = D.1.toBlocks₂₁ := rfl

/-- Definitional characterization of `heegaardBlockBB`. -/
theorem heegaardBlockBB_def {g : ℕ} (D : HeegaardGluing g) :
    heegaardBlockBB D = D.1.toBlocks₂₂ := rfl

/-- The `ℤ`-linear presentation map `ℤ^g → ℤ^g` determined by `heegaardBlockAB D`. -/
@[expose]
def heegaardPresentationMap {g : ℕ} (D : HeegaardGluing g) : (Fin g → ℤ) →ₗ[ℤ] (Fin g → ℤ) :=
  Matrix.toLin' (heegaardBlockAB D)

/-- Definitional characterization of `heegaardPresentationMap`. -/
theorem heegaardPresentationMap_def {g : ℕ} (D : HeegaardGluing g) :
    heegaardPresentationMap D = Matrix.toLin' (heegaardBlockAB D) := rfl

/-- The first integral homology `H₁(M; ℤ)` presented as `coker(heegaardPresentationMap D)`. -/
abbrev heegaardFirstHomology {g : ℕ} (D : HeegaardGluing g) : Type :=
  (Fin g → ℤ) ⧸ LinearMap.range (heegaardPresentationMap D)

/-- Definitional characterization of `heegaardFirstHomology`. -/
theorem heegaardFirstHomology_def {g : ℕ} (D : HeegaardGluing g) :
    heegaardFirstHomology D = ((Fin g → ℤ) ⧸ LinearMap.range (heegaardPresentationMap D)) := rfl

/-- The rank of `heegaardFirstHomology D` over `ℤ` is at most the Heegaard genus `g`. -/
theorem firstHomology_finrank_le {g : ℕ} (D : HeegaardGluing g) :
    Module.finrank ℤ (heegaardFirstHomology D) ≤ g := by
  simpa [Module.finrank_fin_fun] using
    Submodule.finrank_quotient_le (LinearMap.range (heegaardPresentationMap D))

/-- The first homology `heegaardFirstHomology D` is generated as an additive group by at most `g`
elements. -/
theorem firstHomology_fg {g : ℕ} (D : HeegaardGluing g) :
    ∃ s : Finset (heegaardFirstHomology D),
      s.card ≤ g ∧ AddSubgroup.closure (s : Set (heegaardFirstHomology D)) = ⊤ := by
  classical
  let mk : (Fin g → ℤ) →+ heegaardFirstHomology D :=
    (LinearMap.range (heegaardPresentationMap D)).mkQ.toAddMonoidHom
  let gen : Fin g → heegaardFirstHomology D := fun i ↦ mk (Pi.single i (1 : ℤ))
  refine ⟨Finset.univ.image gen, Finset.card_image_le.trans (by simp), ?_⟩
  refine (AddSubgroup.eq_top_iff' _).mpr fun y ↦ ?_
  obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective (LinearMap.range (heegaardPresentationMap D)) y
  have hx : x = ∑ i : Fin g, x i • Pi.single i (1 : ℤ) := by
    ext j; simp [Finset.sum_apply, Pi.single_apply]
  change mk x ∈ AddSubgroup.closure _
  rw [hx, map_sum]
  refine AddSubgroup.sum_mem _ fun i _ ↦ ?_
  rw [map_zsmul]
  exact AddSubgroup.zsmul_mem _
    (AddSubgroup.subset_closure (Finset.mem_image_of_mem gen (Finset.mem_univ i))) (x i)

/-- A handlebody meridian-preserving matrix: lower block-triangular and integral symplectic. -/
@[expose] def IsHandlebodyMatrix {g : ℕ} (M : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ) : Prop :=
  M.toBlocks₁₂ = 0 ∧ M ∈ Matrix.symplecticGroup (Fin g) ℤ

/-- Definitional characterization of `IsHandlebodyMatrix`. -/
theorem isHandlebodyMatrix_def {g : ℕ}
    (M : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ) :
    IsHandlebodyMatrix M ↔ M.toBlocks₁₂ = 0 ∧ M ∈ Matrix.symplecticGroup (Fin g) ℤ := Iff.rfl

/-- The identity matrix is a handlebody matrix. -/
@[simp]
theorem isHandlebodyMatrix_one (g : ℕ) :
    IsHandlebodyMatrix (1 : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ) :=
  ⟨by ext i j; simp [Matrix.toBlocks₁₂], one_mem _⟩

/-- The product of two handlebody matrices is a handlebody matrix. -/
theorem isHandlebodyMatrix_mul {g : ℕ}
    {M N : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ}
    (hM : IsHandlebodyMatrix M) (hN : IsHandlebodyMatrix N) :
    IsHandlebodyMatrix (M * N) := by
  refine ⟨?_, mul_mem hM.2 hN.2⟩
  rw [← Matrix.fromBlocks_toBlocks M, ← Matrix.fromBlocks_toBlocks N, hM.1, hN.1,
    Matrix.fromBlocks_multiply, Matrix.toBlocks_fromBlocks₁₂]
  simp

private lemma handlebody_blocks_inv {g : ℕ}
    {M : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ} (hM : IsHandlebodyMatrix M) :
    M.toBlocks₁₁.transpose * M.toBlocks₂₂ = 1 ∧
      M.toBlocks₂₂ * M.toBlocks₁₁.transpose = 1 ∧
      M.toBlocks₁₁ * M.toBlocks₂₂.transpose = 1 ∧
      M.toBlocks₂₂.transpose * M.toBlocks₁₁ = 1 := by
  have hs := SymplecticGroup.mem_iff'.mp hM.2
  rw [← Matrix.fromBlocks_toBlocks M, hM.1, Matrix.J,
    Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply,
    Matrix.fromBlocks_inj] at hs
  have h12T : M.toBlocks₂₂.transpose * M.toBlocks₁₁ = 1 := by simpa using hs.2.2.1
  have h12 : M.toBlocks₁₁.transpose * M.toBlocks₂₂ = 1 := by
    simpa [Matrix.transpose_mul] using congrArg Matrix.transpose h12T
  exact ⟨h12, mul_eq_one_comm.mp h12, mul_eq_one_comm.mp h12T, h12T⟩

/-- The symplectic inverse of a handlebody matrix is a handlebody matrix. -/
theorem isHandlebodyMatrix_inv {g : ℕ} {M : Matrix.symplecticGroup (Fin g) ℤ}
    (hM : IsHandlebodyMatrix M.1) :
    IsHandlebodyMatrix (M⁻¹ : Matrix.symplecticGroup (Fin g) ℤ).1 := by
  refine ⟨?_, (M⁻¹).2⟩
  rw [SymplecticGroup.coe_inv]
  rw [← Matrix.fromBlocks_toBlocks M.1, hM.1, Matrix.J, Matrix.fromBlocks_transpose,
    Matrix.fromBlocks_neg, Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply,
    Matrix.toBlocks_fromBlocks₁₂]
  simp

/-- The subgroup of meridian-preserving handlebody matrices in
`Matrix.symplecticGroup (Fin g) ℤ`. -/
@[expose] def handlebodySubgroup (g : ℕ) : Subgroup (Matrix.symplecticGroup (Fin g) ℤ) where
  carrier := {M | IsHandlebodyMatrix M.1}
  one_mem' := isHandlebodyMatrix_one g
  mul_mem' hM hN := isHandlebodyMatrix_mul hM hN
  inv_mem' hM := isHandlebodyMatrix_inv hM

/-- Membership in `handlebodySubgroup g` is characterized by `IsHandlebodyMatrix`. -/
@[simp]
theorem mem_handlebodySubgroup {g : ℕ} {M : Matrix.symplecticGroup (Fin g) ℤ} :
    M ∈ handlebodySubgroup g ↔ IsHandlebodyMatrix M.1 := Iff.rfl

/-- Under left and right multiplication by handlebody matrices, `blockAB` transforms by
`h₂.toBlocks₁₁ * A.toBlocks₁₂ * h₁.toBlocks₂₂`. -/
theorem handlebody_mul_toBlocks₁₂ {g : ℕ}
    {h₁ h₂ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ}
    (hh₁ : IsHandlebodyMatrix h₁) (hh₂ : IsHandlebodyMatrix h₂)
    (A : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ) :
    (h₂ * A * h₁).toBlocks₁₂ = h₂.toBlocks₁₁ * A.toBlocks₁₂ * h₁.toBlocks₂₂ := by
  rw [← Matrix.fromBlocks_toBlocks h₂, ← Matrix.fromBlocks_toBlocks A,
    ← Matrix.fromBlocks_toBlocks h₁, hh₁.1, hh₂.1,
    Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply, Matrix.toBlocks_fromBlocks₁₂]
  simp [Matrix.mul_assoc]

/-- Two genus-`g` Heegaard gluing matrices are handlebody-equivalent if they differ by left and
right meridian-preserving handlebody matrices. -/
@[expose] def HandlebodyEquiv {g : ℕ} (D₁ D₂ : HeegaardGluing g) : Prop :=
  ∃ h₁ h₂ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ,
    IsHandlebodyMatrix h₁ ∧ IsHandlebodyMatrix h₂ ∧ D₂.1 = h₂ * D₁.1 * h₁

/-- Reflexivity of `HandlebodyEquiv`. -/
@[simp]
theorem handlebodyEquiv_refl {g : ℕ} (D : HeegaardGluing g) : HandlebodyEquiv D D :=
  ⟨1, 1, isHandlebodyMatrix_one g, isHandlebodyMatrix_one g, by simp⟩

/-- Symmetry of `HandlebodyEquiv`. -/
theorem handlebodyEquiv_symm {g : ℕ} {D₁ D₂ : HeegaardGluing g}
    (h : HandlebodyEquiv D₁ D₂) : HandlebodyEquiv D₂ D₁ := by
  obtain ⟨h₁, h₂, hh₁, hh₂, hgl⟩ := h
  let s₁ : Matrix.symplecticGroup (Fin g) ℤ := ⟨h₁, hh₁.2⟩
  let s₂ : Matrix.symplecticGroup (Fin g) ℤ := ⟨h₂, hh₂.2⟩
  refine ⟨(s₁⁻¹ : Matrix.symplecticGroup (Fin g) ℤ).1,
    (s₂⁻¹ : Matrix.symplecticGroup (Fin g) ℤ).1,
    isHandlebodyMatrix_inv (M := s₁) hh₁, isHandlebodyMatrix_inv (M := s₂) hh₂, ?_⟩
  have hl : (s₂⁻¹ : Matrix.symplecticGroup (Fin g) ℤ).1 * h₂ = 1 :=
    congrArg Subtype.val (inv_mul_cancel s₂)
  have hr : h₁ * (s₁⁻¹ : Matrix.symplecticGroup (Fin g) ℤ).1 = 1 :=
    congrArg Subtype.val (mul_inv_cancel s₁)
  calc
    D₁.1 = ((s₂⁻¹ : Matrix.symplecticGroup (Fin g) ℤ).1 * h₂) * D₁.1 *
        (h₁ * (s₁⁻¹ : Matrix.symplecticGroup (Fin g) ℤ).1) := by
          rw [hl, hr, Matrix.one_mul, Matrix.mul_one]
    _ = (s₂⁻¹ : Matrix.symplecticGroup (Fin g) ℤ).1 * D₂.1 *
        (s₁⁻¹ : Matrix.symplecticGroup (Fin g) ℤ).1 := by
          rw [hgl]; simp only [Matrix.mul_assoc]

/-- Transitivity of `HandlebodyEquiv`. -/
theorem handlebodyEquiv_trans {g : ℕ} {D₁ D₂ D₃ : HeegaardGluing g}
    (h₁₂ : HandlebodyEquiv D₁ D₂) (h₂₃ : HandlebodyEquiv D₂ D₃) :
    HandlebodyEquiv D₁ D₃ := by
  obtain ⟨k₁, k₂, hk₁, hk₂, hgl₁₂⟩ := h₁₂
  obtain ⟨m₁, m₂, hm₁, hm₂, hgl₂₃⟩ := h₂₃
  refine ⟨k₁ * m₁, m₂ * k₂, isHandlebodyMatrix_mul hk₁ hm₁, isHandlebodyMatrix_mul hm₂ hk₂, ?_⟩
  rw [hgl₂₃, hgl₁₂]; simp only [Matrix.mul_assoc]

/-- `HandlebodyEquiv` is an equivalence relation on `HeegaardGluing g`. -/
theorem handlebodyEquiv_equivalence (g : ℕ) : Equivalence (@HandlebodyEquiv g) :=
  ⟨handlebodyEquiv_refl, handlebodyEquiv_symm, handlebodyEquiv_trans⟩

/-- Handlebody-equivalent Heegaard gluing matrices have isomorphic first homology groups. -/
theorem handlebodyEquiv_firstHomologyEquiv {g : ℕ} {D₁ D₂ : HeegaardGluing g}
    (h : HandlebodyEquiv D₁ D₂) :
    Nonempty (heegaardFirstHomology D₁ ≃+ heegaardFirstHomology D₂) := by
  obtain ⟨h₁, h₂, hh₁, hh₂, hgl⟩ := h
  obtain ⟨_, _, hV₂_r, hV₂_l⟩ := handlebody_blocks_inv hh₂
  obtain ⟨hU₁_l, hU₁_r, _, _⟩ := handlebody_blocks_inv hh₁
  let eV₂ : (Fin g → ℤ) ≃ₗ[ℤ] (Fin g → ℤ) := Matrix.toLin'OfInv hV₂_l hV₂_r
  let eU₁ : (Fin g → ℤ) ≃ₗ[ℤ] (Fin g → ℤ) := Matrix.toLin'OfInv hU₁_l hU₁_r
  have hAB : heegaardBlockAB D₂ = h₂.toBlocks₁₁ * heegaardBlockAB D₁ * h₁.toBlocks₂₂ := by
    rw [heegaardBlockAB_def, heegaardBlockAB_def, hgl]
    exact handlebody_mul_toBlocks₁₂ hh₁ hh₂ D₁.1
  have hmap :
      (LinearMap.range (heegaardPresentationMap D₁)).map
          (eV₂ : (Fin g → ℤ) →ₗ[ℤ] (Fin g → ℤ)) =
        LinearMap.range (heegaardPresentationMap D₂) := by
    have hcomp : heegaardPresentationMap D₂ =
        (eV₂ : (Fin g → ℤ) →ₗ[ℤ] (Fin g → ℤ)) ∘ₗ heegaardPresentationMap D₁ ∘ₗ
          (eU₁ : (Fin g → ℤ) →ₗ[ℤ] (Fin g → ℤ)) := by
      refine LinearMap.ext fun x ↦ ?_
      rw [heegaardPresentationMap_def, hAB, Matrix.toLin'_mul_apply,
        Matrix.toLin'_mul_apply]
      rfl
    rw [hcomp, LinearMap.range_comp, LinearMap.range_comp, LinearEquiv.range, Submodule.map_top]
  exact ⟨(Submodule.Quotient.equiv _ _ eV₂ hmap).toAddEquiv⟩

/-! ### 2. Stabilization, Connected Sum, and Presentation Genus Subadditivity -/

/-- The genus-one Heegaard gluing matrix for `S³`, with matrix `[[0, 1], [-1, 0]] = -J₁`. -/
def s3Gluing : HeegaardGluing 1 :=
  ⟨-Matrix.J (Fin 1) ℤ, SymplecticGroup.neg_mem (SymplecticGroup.J_mem (Fin 1) ℤ)⟩

/-- Block form of the three-sphere gluing matrix `s3Gluing`. -/
theorem s3Gluing_val_eq :
    s3Gluing.1 = Matrix.fromBlocks 0 1 (-1) 0 := by
  change -Matrix.J (Fin 1) ℤ = Matrix.fromBlocks 0 1 (-1) 0
  rw [Matrix.J, Matrix.fromBlocks_neg, neg_zero, neg_neg]

/-- The first homology of `s3Gluing` is trivial (`Subsingleton`). -/
theorem s3Gluing_firstHomology_subsingleton : Subsingleton (heegaardFirstHomology s3Gluing) := by
  refine Submodule.Quotient.subsingleton_iff.mpr ?_
  rw [heegaardPresentationMap_def, heegaardBlockAB_def, s3Gluing_val_eq,
    Matrix.toBlocks_fromBlocks₁₂, Matrix.toLin'_one, LinearMap.range_id]

private def sumSwapEquiv (g₁ g₂ : ℕ) :
    (Fin g₁ ⊕ Fin g₁) ⊕ (Fin g₂ ⊕ Fin g₂) ≃ Fin (g₁ + g₂) ⊕ Fin (g₁ + g₂) where
  toFun
    | Sum.inl (Sum.inl i) => Sum.inl (finSumFinEquiv (Sum.inl i))
    | Sum.inl (Sum.inr i) => Sum.inr (finSumFinEquiv (Sum.inl i))
    | Sum.inr (Sum.inl j) => Sum.inl (finSumFinEquiv (Sum.inr j))
    | Sum.inr (Sum.inr j) => Sum.inr (finSumFinEquiv (Sum.inr j))
  invFun
    | Sum.inl k => Sum.elim (fun i ↦ Sum.inl (Sum.inl i))
        (fun j ↦ Sum.inr (Sum.inl j)) (finSumFinEquiv.symm k)
    | Sum.inr k => Sum.elim (fun i ↦ Sum.inl (Sum.inr i))
        (fun j ↦ Sum.inr (Sum.inr j)) (finSumFinEquiv.symm k)
  left_inv x := by rcases x with (i | i) | (j | j) <;> simp
  right_inv x := by
    rcases x with k | k <;> obtain ⟨i | j, hk⟩ := finSumFinEquiv.surjective k <;>
      subst hk <;> simp

private lemma matrixJ_sumSwap (g₁ g₂ : ℕ) :
    (Matrix.fromBlocks (Matrix.J (Fin g₁) ℤ) 0 0 (Matrix.J (Fin g₂) ℤ)).reindex
      (sumSwapEquiv g₁ g₂) (sumSwapEquiv g₁ g₂) = Matrix.J (Fin (g₁ + g₂)) ℤ := by
  ext x y
  rcases x with k | k <;> rcases y with l | l <;>
    obtain ⟨a | a, ha⟩ := finSumFinEquiv.surjective k <;>
    obtain ⟨b | b, hb⟩ := finSumFinEquiv.surjective l <;>
    subst ha <;> subst hb <;>
    simp [sumSwapEquiv, Matrix.J, Matrix.one_apply, Fin.ext_iff] <;>
    omega

/-- Connected sum of genus-`g₁` and genus-`g₂` Heegaard gluing matrices via block direct sum. -/
def heegaardConnectedSum {g₁ g₂ : ℕ}
    (D₁ : HeegaardGluing g₁) (D₂ : HeegaardGluing g₂) :
    HeegaardGluing (g₁ + g₂) :=
  ⟨(Matrix.fromBlocks D₁.1 0 0 D₂.1).reindex (sumSwapEquiv g₁ g₂) (sumSwapEquiv g₁ g₂), by
    rw [SymplecticGroup.mem_iff']
    let e := sumSwapEquiv g₁ g₂
    have htr : ∀ M : Matrix ((Fin g₁ ⊕ Fin g₁) ⊕ (Fin g₂ ⊕ Fin g₂))
        ((Fin g₁ ⊕ Fin g₁) ⊕ (Fin g₂ ⊕ Fin g₂)) ℤ,
        (M.reindex e e).transpose = M.transpose.reindex e e := fun _ ↦ by ext i j; rfl
    have hmul : ∀ A B : Matrix ((Fin g₁ ⊕ Fin g₁) ⊕ (Fin g₂ ⊕ Fin g₂))
        ((Fin g₁ ⊕ Fin g₁) ⊕ (Fin g₂ ⊕ Fin g₂)) ℤ,
        A.reindex e e * B.reindex e e = (A * B).reindex e e := fun A B ↦ by
      ext i j
      simp only [Matrix.mul_apply, Matrix.reindex_apply, Matrix.submatrix_apply]
      exact Equiv.sum_comp e.symm (fun x ↦ A (e.symm i) x * B x (e.symm j))
    have hD₁ := SymplecticGroup.mem_iff'.mp D₁.2
    have hD₂ := SymplecticGroup.mem_iff'.mp D₂.2
    rw [← matrixJ_sumSwap g₁ g₂, htr, hmul, hmul]
    congr 1
    rw [Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
    simp only [Matrix.transpose_zero, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add]
    rw [hD₁, hD₂]⟩

/-- The `heegaardBlockAB` matrix of a connected sum is the block diagonal of the two
`heegaardBlockAB` blocks. -/
theorem connectedSum_blockAB {g₁ g₂ : ℕ}
    (D₁ : HeegaardGluing g₁) (D₂ : HeegaardGluing g₂) :
    heegaardBlockAB (heegaardConnectedSum D₁ D₂) =
      (Matrix.fromBlocks (heegaardBlockAB D₁) 0 0 (heegaardBlockAB D₂)).reindex
        finSumFinEquiv finSumFinEquiv := by
  ext i j
  obtain ⟨a | a, ha⟩ := finSumFinEquiv.surjective i <;>
    obtain ⟨b | b, hb⟩ := finSumFinEquiv.surjective j <;>
    subst ha <;> subst hb <;>
    simp [heegaardBlockAB, heegaardConnectedSum, Matrix.toBlocks₁₂, sumSwapEquiv]

/-- Stabilization `g ↦ g + 1` of a Heegaard gluing matrix by connected sum with `s3Gluing`. -/
@[expose] def heegaardStabilize {g : ℕ} (D : HeegaardGluing g) : HeegaardGluing (g + 1) :=
  heegaardConnectedSum D s3Gluing

/-- Definitional characterization of `heegaardStabilize`. -/
theorem heegaardStabilize_def {g : ℕ} (D : HeegaardGluing g) :
    heegaardStabilize D = heegaardConnectedSum D s3Gluing := rfl

private def sumProdLinearEquiv (g₁ g₂ : ℕ) :
    (Fin (g₁ + g₂) → ℤ) ≃ₗ[ℤ] (Fin g₁ → ℤ) × (Fin g₂ → ℤ) where
  toFun f := (fun i ↦ f (finSumFinEquiv (Sum.inl i)), fun j ↦ f (finSumFinEquiv (Sum.inr j)))
  invFun p k := Sum.elim p.1 p.2 (finSumFinEquiv.symm k)
  left_inv f := by
    ext k; obtain ⟨i | j, hk⟩ := finSumFinEquiv.surjective k <;> subst hk <;> simp
  right_inv p := by ext i <;> simp
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private def quotProdAddEquiv {M₁ M₂ : Type*} [AddCommGroup M₁] [AddCommGroup M₂]
    (H₁ : AddSubgroup M₁) (H₂ : AddSubgroup M₂) :
    ((M₁ × M₂) ⧸ (H₁.prod H₂)) ≃+ (M₁ ⧸ H₁) × (M₂ ⧸ H₂) := by
  let q₁ := QuotientAddGroup.mk' H₁
  let q₂ := QuotientAddGroup.mk' H₂
  let q₁₂ := QuotientAddGroup.mk' (H₁.prod H₂)
  let toF : ((M₁ × M₂) ⧸ (H₁.prod H₂)) →+ (M₁ ⧸ H₁) × (M₂ ⧸ H₂) :=
    QuotientAddGroup.lift (H₁.prod H₂)
      ((q₁.comp (AddMonoidHom.fst M₁ M₂)).prod (q₂.comp (AddMonoidHom.snd M₁ M₂)))
      (fun x hx ↦ Prod.ext ((QuotientAddGroup.eq_zero_iff x.1).mpr hx.1)
        ((QuotientAddGroup.eq_zero_iff x.2).mpr hx.2))
  let inlQ : (M₁ ⧸ H₁) →+ ((M₁ × M₂) ⧸ (H₁.prod H₂)) :=
    QuotientAddGroup.lift H₁ (q₁₂.comp (AddMonoidHom.inl M₁ M₂))
      (fun x hx ↦ (QuotientAddGroup.eq_zero_iff (x, 0)).mpr ⟨hx, H₂.zero_mem⟩)
  let inrQ : (M₂ ⧸ H₂) →+ ((M₁ × M₂) ⧸ (H₁.prod H₂)) :=
    QuotientAddGroup.lift H₂ (q₁₂.comp (AddMonoidHom.inr M₁ M₂))
      (fun y hy ↦ (QuotientAddGroup.eq_zero_iff (0, y)).mpr ⟨H₁.zero_mem, hy⟩)
  let invF : (M₁ ⧸ H₁) × (M₂ ⧸ H₂) →+ ((M₁ × M₂) ⧸ (H₁.prod H₂)) :=
    (inlQ.comp (AddMonoidHom.fst _ _)) + (inrQ.comp (AddMonoidHom.snd _ _))
  refine
    { toFun := toF
      invFun := invF
      map_add' := toF.map_add
      left_inv := fun q ↦ by
        obtain ⟨⟨a, b⟩, rfl⟩ := QuotientAddGroup.mk'_surjective (H₁.prod H₂) q
        change QuotientAddGroup.mk (a, (0 : M₂)) + QuotientAddGroup.mk ((0 : M₁), b) =
          QuotientAddGroup.mk (a, b)
        rw [← QuotientAddGroup.mk_add]
        simp
      right_inv := fun ⟨x, y⟩ ↦ by
        obtain ⟨a, rfl⟩ := QuotientAddGroup.mk'_surjective H₁ x
        obtain ⟨b, rfl⟩ := QuotientAddGroup.mk'_surjective H₂ y
        change toF (QuotientAddGroup.mk (a, (0 : M₂)) + QuotientAddGroup.mk ((0 : M₁), b)) =
          (QuotientAddGroup.mk a, QuotientAddGroup.mk b)
        rw [map_add]
        change (QuotientAddGroup.mk a, QuotientAddGroup.mk (0 : M₂)) +
            (QuotientAddGroup.mk (0 : M₁), QuotientAddGroup.mk b) =
          (QuotientAddGroup.mk a, QuotientAddGroup.mk b)
        simp }

/-- First homology of a connected sum is canonically isomorphic to `H₁(D₁) × H₁(D₂)`. -/
def connectedSumFirstHomologyEquiv {g₁ g₂ : ℕ}
    (D₁ : HeegaardGluing g₁) (D₂ : HeegaardGluing g₂) :
    heegaardFirstHomology (heegaardConnectedSum D₁ D₂) ≃+
      (heegaardFirstHomology D₁ × heegaardFirstHomology D₂) := by
  let e := sumProdLinearEquiv g₁ g₂
  have hconj :
      (e : (Fin (g₁ + g₂) → ℤ) →ₗ[ℤ] (Fin g₁ → ℤ) × (Fin g₂ → ℤ)) ∘ₗ
        heegaardPresentationMap (heegaardConnectedSum D₁ D₂) =
      ((heegaardPresentationMap D₁).prodMap (heegaardPresentationMap D₂)) ∘ₗ
        (e : (Fin (g₁ + g₂) → ℤ) →ₗ[ℤ] (Fin g₁ → ℤ) × (Fin g₂ → ℤ)) := by
    refine LinearMap.ext fun x ↦ Prod.ext (funext fun i ↦ ?_) (funext fun j ↦ ?_)
    · change ∑ k : Fin (g₁ + g₂),
          heegaardBlockAB (heegaardConnectedSum D₁ D₂) (finSumFinEquiv (Sum.inl i)) k * x k =
        ∑ k₁ : Fin g₁, heegaardBlockAB D₁ i k₁ * x (finSumFinEquiv (Sum.inl k₁))
      rw [connectedSum_blockAB, ← Equiv.sum_comp finSumFinEquiv]
      simp [Fintype.sum_sum_type, Matrix.fromBlocks]
    · change ∑ k : Fin (g₁ + g₂),
          heegaardBlockAB (heegaardConnectedSum D₁ D₂) (finSumFinEquiv (Sum.inr j)) k * x k =
        ∑ k₂ : Fin g₂, heegaardBlockAB D₂ j k₂ * x (finSumFinEquiv (Sum.inr k₂))
      rw [connectedSum_blockAB, ← Equiv.sum_comp finSumFinEquiv]
      simp [Fintype.sum_sum_type, Matrix.fromBlocks]
  have hmap :
      (LinearMap.range (heegaardPresentationMap (heegaardConnectedSum D₁ D₂))).map
        (e : (Fin (g₁ + g₂) → ℤ) →ₗ[ℤ] (Fin g₁ → ℤ) × (Fin g₂ → ℤ)) =
      (LinearMap.range (heegaardPresentationMap D₁)).prod
        (LinearMap.range (heegaardPresentationMap D₂)) := by
    rw [← LinearMap.range_comp, hconj, LinearMap.range_comp, LinearEquiv.range, Submodule.map_top,
      LinearMap.range_prodMap]
  exact (Submodule.Quotient.equiv _ _ e hmap).toAddEquiv.trans
    (quotProdAddEquiv (LinearMap.range (heegaardPresentationMap D₁)).toAddSubgroup
      (LinearMap.range (heegaardPresentationMap D₂)).toAddSubgroup)

/-- Stabilization preserves first integral homology `H₁(heegaardStabilize D) ≃+ H₁(D)`. -/
def stabilizeFirstHomologyEquiv {g : ℕ} (D : HeegaardGluing g) :
    heegaardFirstHomology (heegaardStabilize D) ≃+ heegaardFirstHomology D :=
  have := s3Gluing_firstHomology_subsingleton
  (connectedSumFirstHomologyEquiv D s3Gluing).trans
    { toFun := Prod.fst
      invFun := fun x ↦ (x, 0)
      left_inv := fun ⟨_, y⟩ ↦ Prod.ext rfl (Subsingleton.elim 0 y)
      right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl }

/-- Predicate asserting that an abelian group `A` is presented by some Heegaard gluing matrix. -/
@[expose] def IsHeegaardPresented (A : Type*) [AddCommGroup A] : Prop :=
  ∃ (g : ℕ) (D : HeegaardGluing g), Nonempty (heegaardFirstHomology D ≃+ A)

/-- Minimal Heegaard presentation genus of an abelian group `A`. -/
@[expose] noncomputable def minPresentationGenus (A : Type*) [AddCommGroup A] : ℕ :=
  sInf {g : ℕ | ∃ D : HeegaardGluing g, Nonempty (heegaardFirstHomology D ≃+ A)}

/-- Subadditivity of minimal Heegaard presentation genus under direct products. -/
theorem minPresentationGenus_prod_le {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    (hA : IsHeegaardPresented A) (hB : IsHeegaardPresented B) :
    minPresentationGenus (A × B) ≤ minPresentationGenus A + minPresentationGenus B := by
  have hA' : {g : ℕ | ∃ D : HeegaardGluing g, Nonempty (heegaardFirstHomology D ≃+ A)}.Nonempty :=
    hA
  have hB' : {g : ℕ | ∃ D : HeegaardGluing g, Nonempty (heegaardFirstHomology D ≃+ B)}.Nonempty :=
    hB
  obtain ⟨D₁, ⟨e₁⟩⟩ := Nat.sInf_mem hA'
  obtain ⟨D₂, ⟨e₂⟩⟩ := Nat.sInf_mem hB'
  exact Nat.sInf_le
    ⟨heegaardConnectedSum D₁ D₂,
      ⟨(connectedSumFirstHomologyEquiv D₁ D₂).trans (AddEquiv.prodCongr e₁ e₂)⟩⟩

/-- Packaged theorem combining stabilization homology invariance, genus rank bound, connected sum
homology direct product, and subadditivity of minimal presentation genus. -/
theorem heegaardStabilization_connectedSum_subadd :
    (∀ {g : ℕ} (D : HeegaardGluing g),
      Nonempty (heegaardFirstHomology (heegaardStabilize D) ≃+ heegaardFirstHomology D) ∧
        Module.finrank ℤ (heegaardFirstHomology D) ≤ g) ∧
    (∀ {g₁ g₂ : ℕ} (D₁ : HeegaardGluing g₁) (D₂ : HeegaardGluing g₂),
      Nonempty (heegaardFirstHomology (heegaardConnectedSum D₁ D₂) ≃+
        (heegaardFirstHomology D₁ × heegaardFirstHomology D₂))) ∧
    (∀ {A B : Type*} [AddCommGroup A] [AddCommGroup B],
      IsHeegaardPresented A → IsHeegaardPresented B →
        minPresentationGenus (A × B) ≤ minPresentationGenus A + minPresentationGenus B) :=
  ⟨fun D ↦ ⟨⟨stabilizeFirstHomologyEquiv D⟩, firstHomology_finrank_le D⟩,
    fun D₁ D₂ ↦ ⟨connectedSumFirstHomologyEquiv D₁ D₂⟩,
    fun hA hB ↦ minPresentationGenus_prod_le hA hB⟩

/-! ### 3. Genus-One Lens Spaces `L(p, q)`, Fundamental Group, and Torsion Linking Form -/

/-- Genus-one Heegaard gluing matrix for the lens space `L(p, q)` with `IsCoprime p q`,
having matrix `[[r, p], [s, q]]` where `r * q - p * s = 1`. -/
noncomputable def lensSpaceGluing (p q : ℤ) (hcop : IsCoprime p q) : HeegaardGluing 1 :=
  ⟨let a := hcop.choose
   let r := hcop.choose_spec.choose
   Matrix.fromBlocks (Matrix.of fun _ _ ↦ r) (Matrix.of fun _ _ ↦ p)
     (Matrix.of fun _ _ ↦ -a) (Matrix.of fun _ _ ↦ q), by
    rw [mem_symplecticGroup_g1_iff_det, reindex_finSumFinEquiv_det]
    have ha : hcop.choose * p + hcop.choose_spec.choose * q = 1 :=
      hcop.choose_spec.choose_spec
    simp only [Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
      Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.of_apply]
    linarith⟩

/-- The upper-right block of `lensSpaceGluing p q hcop` is the `1 × 1` matrix with entry `p`. -/
@[simp]
theorem lensSpaceGluing_blockAB (p q : ℤ) (hcop : IsCoprime p q) :
    heegaardBlockAB (lensSpaceGluing p q hcop) = Matrix.of fun _ _ ↦ p := by
  ext; simp [heegaardBlockAB, lensSpaceGluing]

/-- The lower-right block of `lensSpaceGluing p q hcop` is the `1 × 1` matrix with entry `q`. -/
@[simp]
theorem lensSpaceGluing_blockBB (p q : ℤ) (hcop : IsCoprime p q) :
    heegaardBlockBB (lensSpaceGluing p q hcop) = Matrix.of fun _ _ ↦ q := by
  ext; simp [heegaardBlockBB, lensSpaceGluing]

/-- The lens-space gluing matrix `lensSpaceGluing p q hcop` has determinant `1`. -/
theorem lensSpaceGluing_det (p q : ℤ) (hcop : IsCoprime p q) :
    (lensSpaceGluing p q hcop).1.det = 1 :=
  SymplecticGroup.det_eq_one (lensSpaceGluing p q hcop).2

/-- First homology of `lensSpaceGluing p q hcop` is canonically isomorphic to `ZMod p.natAbs`. -/
noncomputable def lensSpaceFirstHomologyEquiv (p q : ℤ) (hcop : IsCoprime p q) :
    heegaardFirstHomology (lensSpaceGluing p q hcop) ≃+ ZMod p.natAbs := by
  let φ : (Fin 1 → ℤ) →+ ZMod p.natAbs :=
    { toFun := fun f ↦ (f 0 : ZMod p.natAbs)
      map_zero' := by simp
      map_add' := fun _ _ ↦ by simp }
  have hsurj : Function.Surjective φ := fun z ↦ by
    obtain ⟨k, rfl⟩ := ZMod.intCast_surjective z
    exact ⟨fun _ ↦ k, rfl⟩
  have hpm : ∀ x : Fin 1 → ℤ,
      heegaardPresentationMap (lensSpaceGluing p q hcop) x 0 = p * x 0 := fun x ↦ by
    rw [heegaardPresentationMap_def, lensSpaceGluing_blockAB]
    simp [Matrix.toLin'_apply, Matrix.mulVec, dotProduct]
  have hker : (LinearMap.range (heegaardPresentationMap (lensSpaceGluing p q hcop))).toAddSubgroup =
      φ.ker := by
    ext f
    simp only [Submodule.mem_toAddSubgroup, LinearMap.mem_range, AddMonoidHom.mem_ker, φ,
      AddMonoidHom.coe_mk, ZeroHom.coe_mk, ZMod.intCast_zmod_eq_zero_iff_dvd, Int.natAbs_dvd]
    constructor
    · rintro ⟨x, rfl⟩; exact ⟨x 0, hpm x⟩
    · rintro ⟨k, hk⟩
      refine ⟨fun _ ↦ k, funext fun i ↦ ?_⟩
      rw [Fin.eq_zero i, hpm, ← hk]
  exact (QuotientAddGroup.quotientAddEquivOfEq hker).trans
    (QuotientAddGroup.quotientKerEquivOfSurjective φ hsurj)

/-- For natural `p : ℕ`, `heegaardFirstHomology (lensSpaceGluing p q hcop) ≃+ ZMod p`. -/
noncomputable def lensSpaceFirstHomologyEquivNat (p : ℕ) (q : ℤ)
    (hcop : IsCoprime (p : ℤ) q) :
    heegaardFirstHomology (lensSpaceGluing (p : ℤ) q hcop) ≃+ ZMod p :=
  (lensSpaceFirstHomologyEquiv (p : ℤ) q hcop).trans
    (AddEquiv.cast (by rw [Int.natAbs_natCast]))

/-- Compatibility between `π₁(TauCeti.LensSpace p ![1, qUnit])` and `H₁` of `lensSpaceGluing`. -/
theorem lensSpace_piOne_iso_firstHomology (p : ℕ) [NeZero p] (q : ℤ)
    (hcop : IsCoprime (p : ℤ) q)
    (x : TauCeti.LensSpace p ![1, ZMod.unitOfIsCoprime q hcop.symm]) :
    ∃ (φ : FundamentalGroup (TauCeti.LensSpace p ![1, ZMod.unitOfIsCoprime q hcop.symm]) x ≃*
        Multiplicative (ZMod p))
      (ψ : FundamentalGroup (TauCeti.LensSpace p ![1, ZMod.unitOfIsCoprime q hcop.symm]) x ≃*
        Multiplicative (heegaardFirstHomology (lensSpaceGluing (p : ℤ) q hcop))),
      ∀ γ, (AddEquiv.toMultiplicative (lensSpaceFirstHomologyEquivNat p q hcop))
        (ψ γ) = φ γ := by
  obtain ⟨y, hy⟩ := TauCeti.LensSpace.mk_surjective p ![1, ZMod.unitOfIsCoprime q hcop.symm] x
  let φ := TauCeti.LensSpace.fundamentalGroupMulEquiv p ![1, ZMod.unitOfIsCoprime q hcop.symm]
    le_rfl ⟨y, hy⟩
  let e : Multiplicative (heegaardFirstHomology (lensSpaceGluing (p : ℤ) q hcop)) ≃*
      Multiplicative (ZMod p) :=
    AddEquiv.toMultiplicative (lensSpaceFirstHomologyEquivNat p q hcop)
  exact ⟨φ, φ.trans e.symm, fun γ ↦ e.apply_symm_apply (φ γ)⟩

/-- The Seifert–Poincaré torsion linking form `lk(x, y) = (q * x * y / p) mod ℤ` on
`ZMod p`. -/
@[expose]
noncomputable def lensSpaceLinkingForm (p : ℕ) (q : ℤ) (x y : ZMod p) : AddCircle (1 : ℚ) :=
  (((q : ℚ) * (x.val : ℚ) * (y.val : ℚ) / (p : ℚ) : ℚ) : AddCircle (1 : ℚ))

/-- Definitional characterization of `lensSpaceLinkingForm`. -/
theorem lensSpaceLinkingForm_def (p : ℕ) (q : ℤ) (x y : ZMod p) :
    lensSpaceLinkingForm p q x y =
      (((q : ℚ) * (x.val : ℚ) * (y.val : ℚ) / (p : ℚ) : ℚ) : AddCircle (1 : ℚ)) := rfl

private lemma rat_div_eq_addCircle_iff (p : ℕ) (hp : p ≠ 0) (a b : ℤ) :
    (((a : ℚ) / (p : ℚ) : ℚ) : AddCircle (1 : ℚ)) =
      (((b : ℚ) / (p : ℚ) : ℚ) : AddCircle (1 : ℚ)) ↔
      (a : ZMod p) = (b : ZMod p) := by
  have hpq : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp
  rw [← sub_eq_zero, ← QuotientAddGroup.mk_sub, AddCircle.coe_eq_zero_iff]
  change (∃ n : ℤ, n • (1 : ℚ) = (a : ℚ) / (p : ℚ) - (b : ℚ) / (p : ℚ)) ↔ _
  have hdiff : (a : ℚ) / (p : ℚ) - (b : ℚ) / (p : ℚ) = ((a - b : ℤ) : ℚ) / (p : ℚ) := by
    push_cast; ring
  simp only [hdiff, zsmul_eq_mul, mul_one]
  constructor
  · rintro ⟨n, hn⟩
    have hq : ((n * (p : ℤ) : ℤ) : ℚ) = ((a - b : ℤ) : ℚ) := by
      push_cast; rw [hn, div_mul_cancel₀ _ hpq, Int.cast_sub]
    have hz : n * (p : ℤ) = a - b := Int.cast_injective hq
    exact (ZMod.intCast_eq_intCast_iff_dvd_sub a b p).mpr ⟨-n, by linarith⟩
  · intro hab
    obtain ⟨n, hn⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub a b p).mp hab
    refine ⟨-n, ?_⟩
    rw [eq_div_iff hpq]
    exact_mod_cast (by linarith : (-n : ℤ) * (p : ℤ) = a - b)

/-- Symmetry of the lens-space torsion linking form. -/
theorem lensSpaceLinkingForm_symm (p : ℕ) (q : ℤ) (x y : ZMod p) :
    lensSpaceLinkingForm p q x y = lensSpaceLinkingForm p q y x := by
  simp only [lensSpaceLinkingForm_def]; congr 2; ring

/-- Left additivity of the lens-space torsion linking form. -/
theorem lensSpaceLinkingForm_add_left (p : ℕ) (q : ℤ) (x₁ x₂ y : ZMod p) :
    lensSpaceLinkingForm p q (x₁ + x₂) y =
      lensSpaceLinkingForm p q x₁ y + lensSpaceLinkingForm p q x₂ y := by
  by_cases hp : p = 0
  · subst hp; simp [lensSpaceLinkingForm_def]
  · have : NeZero p := ⟨hp⟩
    simp only [lensSpaceLinkingForm_def]
    rw [← QuotientAddGroup.mk_add]
    have hL : ((q : ℚ) * ((x₁ + x₂).val : ℚ) * (y.val : ℚ) / (p : ℚ)) =
        ((q * ((x₁ + x₂).val : ℤ) * (y.val : ℤ) : ℤ) : ℚ) / (p : ℚ) := by push_cast; ring
    have hR : ((q : ℚ) * (x₁.val : ℚ) * (y.val : ℚ) / (p : ℚ) +
        (q : ℚ) * (x₂.val : ℚ) * (y.val : ℚ) / (p : ℚ)) =
        ((q * (x₁.val : ℤ) * (y.val : ℤ) + q * (x₂.val : ℤ) * (y.val : ℤ) : ℤ) : ℚ) /
          (p : ℚ) := by push_cast; ring
    change (((q : ℚ) * ((x₁ + x₂).val : ℚ) * (y.val : ℚ) / (p : ℚ) : ℚ) : AddCircle (1 : ℚ)) =
      (((q : ℚ) * (x₁.val : ℚ) * (y.val : ℚ) / (p : ℚ) +
        (q : ℚ) * (x₂.val : ℚ) * (y.val : ℚ) / (p : ℚ) : ℚ) : AddCircle (1 : ℚ))
    rw [hL, hR, rat_div_eq_addCircle_iff p hp]
    push_cast; simp only [ZMod.natCast_zmod_val]; ring

/-- Right additivity of the lens-space torsion linking form. -/
theorem lensSpaceLinkingForm_add_right (p : ℕ) (q : ℤ) (x y₁ y₂ : ZMod p) :
    lensSpaceLinkingForm p q x (y₁ + y₂) =
      lensSpaceLinkingForm p q x y₁ + lensSpaceLinkingForm p q x y₂ := by
  rw [lensSpaceLinkingForm_symm, lensSpaceLinkingForm_add_left,
    lensSpaceLinkingForm_symm p q y₁ x, lensSpaceLinkingForm_symm p q y₂ x]

/-- Nondegeneracy of the lens-space torsion linking form when `Nat.Coprime q.natAbs p` and
`p ≠ 0`. -/
theorem lensSpaceLinkingForm_nondegenerate (p : ℕ) (hp : p ≠ 0) (q : ℤ)
    (hq : Nat.Coprime q.natAbs p) (x : ZMod p)
    (hx : ∀ y : ZMod p, lensSpaceLinkingForm p q x y = 0) : x = 0 := by
  have : NeZero p := ⟨hp⟩
  have h1 := hx 1
  simp only [lensSpaceLinkingForm_def] at h1
  have h0 : (0 : AddCircle (1 : ℚ)) = (((0 : ℤ) : ℚ) / (p : ℚ) : AddCircle (1 : ℚ)) := by simp
  have hL : ((q : ℚ) * (x.val : ℚ) * ((1 : ZMod p).val : ℚ) / (p : ℚ)) =
      ((q * (x.val : ℤ) * ((1 : ZMod p).val : ℤ) : ℤ) : ℚ) / (p : ℚ) := by push_cast; ring
  rw [h0, hL, rat_div_eq_addCircle_iff p hp] at h1
  push_cast at h1
  simp only [ZMod.natCast_zmod_val, mul_one] at h1
  exact (Int.isUnit_intCast_iff_gcd_eq_one.mpr hq).mul_right_eq_zero.mp h1

/-- Packaged properties of the Seifert–Poincaré torsion linking form: explicit `ℚ/ℤ` formula,
symmetry, bi-additivity, and nondegeneracy. -/
theorem lensSpace_torsionLinkingForm_qOverP (p : ℕ) (q : ℤ) :
    (∀ x y : ZMod p, lensSpaceLinkingForm p q x y =
      (((q : ℚ) * (x.val : ℚ) * (y.val : ℚ) / (p : ℚ) : ℚ) : AddCircle (1 : ℚ))) ∧
    (∀ x y : ZMod p, lensSpaceLinkingForm p q x y = lensSpaceLinkingForm p q y x) ∧
    (∀ x₁ x₂ y : ZMod p, lensSpaceLinkingForm p q (x₁ + x₂) y =
      lensSpaceLinkingForm p q x₁ y + lensSpaceLinkingForm p q x₂ y) ∧
    (∀ x y₁ y₂ : ZMod p, lensSpaceLinkingForm p q x (y₁ + y₂) =
      lensSpaceLinkingForm p q x y₁ + lensSpaceLinkingForm p q x y₂) ∧
    (p ≠ 0 → Nat.Coprime q.natAbs p → ∀ x : ZMod p,
      (∀ y : ZMod p, lensSpaceLinkingForm p q x y = 0) → x = 0) :=
  ⟨lensSpaceLinkingForm_def p q, lensSpaceLinkingForm_symm p q,
    lensSpaceLinkingForm_add_left p q, lensSpaceLinkingForm_add_right p q,
    fun hp hq x hx ↦ lensSpaceLinkingForm_nondegenerate p hp q hq x hx⟩

/-! ### 4. Whitehead's Homotopy-Equivalence Classification via Quadratic Residues -/

private def zmodUnitMulEquiv (p : ℕ) (u : (ZMod p)ˣ) : ZMod p ≃+ ZMod p where
  toFun x := (u : ZMod p) * x
  invFun x := ((u⁻¹ : (ZMod p)ˣ) : ZMod p) * x
  left_inv x := by simp [← mul_assoc]
  right_inv x := by simp [← mul_assoc]
  map_add' x y := mul_add _ x y

private lemma addEquiv_zmod_eq_mul_unit {p : ℕ} (hp : 1 ≤ p) (e : ZMod p ≃+ ZMod p) :
    ∃ u : (ZMod p)ˣ, ∀ x : ZMod p, e x = (u : ZMod p) * x := by
  have : NeZero p := ⟨by omega⟩
  have hlin : ∀ (f : ZMod p →+ ZMod p) (x : ZMod p), f x = f 1 * x := fun f x ↦ by
    have hx : (x.val : ℕ) • (1 : ZMod p) = x := by
      rw [nsmul_eq_mul, mul_one, ZMod.natCast_zmod_val]
    conv_lhs => rw [← hx]
    rw [map_nsmul, nsmul_eq_mul, ZMod.natCast_zmod_val, mul_comm]
  have he : ∀ x : ZMod p, e x = e 1 * x := hlin e.toAddMonoidHom
  have he' : ∀ x : ZMod p, e.symm x = e.symm 1 * x := hlin e.symm.toAddMonoidHom
  have hinv : e 1 * e.symm 1 = 1 := by
    have h1 := e.apply_symm_apply 1
    rwa [he (e.symm 1), he' 1, mul_one] at h1
  have hunit : IsUnit (e 1) := ⟨⟨e 1, e.symm 1, hinv, mul_comm (e 1) (e.symm 1) ▸ hinv⟩, rfl⟩
  exact ⟨hunit.unit, fun x ↦ by simpa using he x⟩

private lemma linkingForm_zsmul_eq (p : ℕ) (q ε : ℤ) (x y : ZMod p) :
    ε • lensSpaceLinkingForm p q x y =
      (((ε * q * (x.val : ℤ) * (y.val : ℤ) : ℤ) : ℚ) / (p : ℚ) : AddCircle (1 : ℚ)) := by
  simp only [lensSpaceLinkingForm_def]
  change ε • (QuotientAddGroup.mk _ : AddCircle (1 : ℚ)) = _
  rw [← QuotientAddGroup.mk_zsmul]; congr 1; rw [zsmul_eq_mul]; push_cast; ring

private lemma linkingForm_isometry_iff_zmod {p : ℕ} (hp : 1 ≤ p) (q₁ q₂ ε : ℤ)
    (u : (ZMod p)ˣ) :
    (∀ x y : ZMod p, lensSpaceLinkingForm p q₂ ((u : ZMod p) * x) ((u : ZMod p) * y) =
      ε • lensSpaceLinkingForm p q₁ x y) ↔
      (q₂ : ZMod p) * (u : ZMod p) ^ 2 = (ε : ZMod p) * (q₁ : ZMod p) := by
  have hp0 : p ≠ 0 := by omega
  have : NeZero p := ⟨hp0⟩
  have hforall :
      (∀ x y : ZMod p,
        ((q₂ : ZMod p) * (u : ZMod p) ^ 2 * x * y = (ε : ZMod p) * (q₁ : ZMod p) * x * y)) ↔
        (q₂ : ZMod p) * (u : ZMod p) ^ 2 = (ε : ZMod p) * (q₁ : ZMod p) :=
    ⟨fun h ↦ by simpa using h 1 1, fun h x y ↦ by rw [h]⟩
  rw [← hforall]
  refine forall₂_congr fun x y ↦ ?_
  rw [lensSpaceLinkingForm_def, linkingForm_zsmul_eq]
  have hL : ((q₂ : ℚ) * (((u : ZMod p) * x).val : ℚ) * (((u : ZMod p) * y).val : ℚ) /
      (p : ℚ)) =
      ((q₂ * (((u : ZMod p) * x).val : ℤ) * (((u : ZMod p) * y).val : ℤ) : ℤ) : ℚ) /
        (p : ℚ) := by push_cast; ring
  change ((((q₂ : ℚ) * (((u : ZMod p) * x).val : ℚ) * (((u : ZMod p) * y).val : ℚ) /
      (p : ℚ) : ℚ) : AddCircle (1 : ℚ)) =
      (((ε * q₁ * (x.val : ℤ) * (y.val : ℤ) : ℤ) : ℚ) / (p : ℚ) : AddCircle (1 : ℚ))) ↔ _
  rw [hL, rat_div_eq_addCircle_iff p hp0]
  push_cast; simp only [ZMod.natCast_zmod_val]
  constructor
  · intro h; convert h using 1; ring
  · intro h; convert h using 1; ring

/-- Orientation-preserving linking-form isometry criterion for `L(p, q₁)` and `L(p, q₂)`. -/
theorem lensSpace_orientedLinkingIsometry_iff {p : ℕ} (hp : 1 ≤ p) (q₁ q₂ : ℤ) :
    (∃ e : ZMod p ≃+ ZMod p, ∀ x y : ZMod p,
      lensSpaceLinkingForm p q₂ (e x) (e y) = lensSpaceLinkingForm p q₁ x y) ↔
      ∃ u : (ZMod p)ˣ, (q₁ : ZMod p) = (u : ZMod p) ^ 2 * (q₂ : ZMod p) := by
  constructor
  · rintro ⟨e, he⟩
    obtain ⟨u, hu⟩ := addEquiv_zmod_eq_mul_unit hp e
    have hq := (linkingForm_isometry_iff_zmod hp q₁ q₂ 1 u).mp
      (fun x y ↦ by simpa [hu] using he x y)
    exact ⟨u, by simpa [mul_comm] using hq.symm⟩
  · rintro ⟨u, hu⟩
    refine ⟨zmodUnitMulEquiv p u, fun x y ↦ ?_⟩
    simpa [zmodUnitMulEquiv] using
      (linkingForm_isometry_iff_zmod hp q₁ q₂ 1 u).mpr (by simpa [mul_comm] using hu.symm) x y

/-- Unoriented linking-form isometry criterion (`±`-sign) for `L(p, q₁)` and `L(p, q₂)`. -/
theorem lensSpace_unorientedLinkingIsometry_iff {p : ℕ} (hp : 1 ≤ p) {q₁ q₂ : ℤ}
    (hq₁ : Nat.Coprime q₁.natAbs p) (hq₂ : Nat.Coprime q₂.natAbs p) :
    (∃ (e : ZMod p ≃+ ZMod p) (ε : ℤ), (ε = 1 ∨ ε = -1) ∧
      ∀ x y : ZMod p, lensSpaceLinkingForm p q₂ (e x) (e y) =
        ε • lensSpaceLinkingForm p q₁ x y) ↔
      ∃ u : (ZMod p)ˣ,
        ((q₁ * q₂ : ℤ) : ZMod p) = (u : ZMod p) ^ 2 ∨
          ((-(q₁ * q₂) : ℤ) : ZMod p) = (u : ZMod p) ^ 2 := by
  obtain ⟨v₁, hv₁⟩ := Int.isUnit_intCast_iff_gcd_eq_one.mpr hq₁
  obtain ⟨v₂, hv₂⟩ := Int.isUnit_intCast_iff_gcd_eq_one.mpr hq₂
  constructor
  · rintro ⟨e, ε, hε, he⟩
    obtain ⟨u, hu⟩ := addEquiv_zmod_eq_mul_unit hp e
    have hq := (linkingForm_isometry_iff_zmod hp q₁ q₂ ε u).mp
      (fun x y ↦ by simpa [hu] using he x y)
    refine ⟨u * v₂, ?_⟩
    rcases hε with rfl | rfl
    · left; push_cast; rw [← hv₂]
      calc (q₁ : ZMod p) * (v₂ : ZMod p)
          = (q₂ : ZMod p) * (u : ZMod p) ^ 2 * (v₂ : ZMod p) := by
            have := congrArg (fun x : ZMod p ↦ x * (v₂ : ZMod p)) hq.symm; simpa using this
        _ = ((u : ZMod p) * (v₂ : ZMod p)) ^ 2 := by rw [← hv₂]; ring
    · right; push_cast; rw [← hv₂]
      calc -((q₁ : ZMod p) * (v₂ : ZMod p))
          = (q₂ : ZMod p) * (u : ZMod p) ^ 2 * (v₂ : ZMod p) := by
            have := congrArg (fun x : ZMod p ↦ x * (v₂ : ZMod p)) hq.symm; simpa using this
        _ = ((u : ZMod p) * (v₂ : ZMod p)) ^ 2 := by rw [← hv₂]; ring
  · rintro ⟨w, hw⟩
    let u : (ZMod p)ˣ := v₁ * w⁻¹
    have hstep : ∀ (ε : ℤ), (ε : ZMod p) * (ε : ZMod p) = 1 →
        (ε : ZMod p) * ((q₁ : ZMod p) * (q₂ : ZMod p)) = (w : ZMod p) ^ 2 →
        (q₂ : ZMod p) * (u : ZMod p) ^ 2 = (ε : ZMod p) * (q₁ : ZMod p) := fun ε hε2 h1 ↦ by
      simp only [u, Units.val_mul]
      calc (q₂ : ZMod p) * ((v₁ : ZMod p) * ((w⁻¹ : (ZMod p)ˣ) : ZMod p)) ^ 2
          = ((ε : ZMod p) * (ε : ZMod p)) * (q₂ : ZMod p) * (q₁ : ZMod p) *
              (v₁ : ZMod p) * ((w⁻¹ : (ZMod p)ˣ) : ZMod p) ^ 2 := by rw [hε2, hv₁]; ring
        _ = (ε : ZMod p) * ((ε : ZMod p) * ((q₁ : ZMod p) * (q₂ : ZMod p))) *
              ((w⁻¹ : (ZMod p)ˣ) : ZMod p) ^ 2 * (v₁ : ZMod p) := by ring
        _ = (ε : ZMod p) * ((w : ZMod p) * ((w⁻¹ : (ZMod p)ˣ) : ZMod p)) ^ 2 *
              (v₁ : ZMod p) := by rw [h1]; ring
        _ = (ε : ZMod p) * (q₁ : ZMod p) := by rw [Units.mul_inv, one_pow, mul_one, hv₁]
    rcases hw with hpos | hneg
    · refine ⟨zmodUnitMulEquiv p u, 1, Or.inl rfl, fun x y ↦ ?_⟩
      simpa [zmodUnitMulEquiv] using (linkingForm_isometry_iff_zmod hp q₁ q₂ 1 u).mpr
        (hstep 1 (by simp) (by simpa using hpos)) x y
    · refine ⟨zmodUnitMulEquiv p u, -1, Or.inr rfl, fun x y ↦ ?_⟩
      simpa [zmodUnitMulEquiv] using (linkingForm_isometry_iff_zmod hp q₁ q₂ (-1) u).mpr
        (hstep (-1) (by simp) (by simpa using hneg)) x y

/-- Whitehead's homotopy-equivalence classification theorem for lens spaces `L(p, q₁)` and
`L(p, q₂)` via quadratic residues modulo `p`. -/
theorem lensSpace_homotopyClass_quadraticResidue {p : ℕ} (hp : 1 ≤ p) {q₁ q₂ : ℤ}
    (hq₁ : Nat.Coprime q₁.natAbs p) (hq₂ : Nat.Coprime q₂.natAbs p) :
    ((∃ e : ZMod p ≃+ ZMod p, ∀ x y : ZMod p,
        lensSpaceLinkingForm p q₂ (e x) (e y) = lensSpaceLinkingForm p q₁ x y) ↔
      ∃ u : (ZMod p)ˣ, (q₁ : ZMod p) = (u : ZMod p) ^ 2 * (q₂ : ZMod p)) ∧
    ((∃ (e : ZMod p ≃+ ZMod p) (ε : ℤ), (ε = 1 ∨ ε = -1) ∧
        ∀ x y : ZMod p, lensSpaceLinkingForm p q₂ (e x) (e y) =
          ε • lensSpaceLinkingForm p q₁ x y) ↔
      ∃ u : (ZMod p)ˣ,
        ((q₁ * q₂ : ℤ) : ZMod p) = (u : ZMod p) ^ 2 ∨
          ((-(q₁ * q₂) : ℤ) : ZMod p) = (u : ZMod p) ^ 2) :=
  ⟨lensSpace_orientedLinkingIsometry_iff hp q₁ q₂,
    lensSpace_unorientedLinkingIsometry_iff hp hq₁ hq₂⟩

/-! ### 5. Bonahon–Brody Genus-One Handlebody Classification -/

/-- The orientation-reversing diagonal matrix `diag(1, -1)` on `Fin 1 ⊕ Fin 1`. -/
@[expose] def orientRevMat : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℤ :=
  Matrix.fromBlocks 1 0 0 (-1)

/-- Elementary moves on genus-one gluing matrices: handlebody moves, handlebody swap
`M ↦ M⁻¹`, and orientation reversal `diag(1, -1)` on left or right. -/
inductive Genus1ExtendedStep :
    Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℤ →
    Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℤ → Prop
  | handlebody {h₁ h₂ : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℤ}
      (hh₁ : IsHandlebodyMatrix h₁) (hh₂ : IsHandlebodyMatrix h₂)
      (M : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℤ) :
      Genus1ExtendedStep M (h₂ * M * h₁)
  | swap (M : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℤ) (hdet : IsUnit M.det) :
      Genus1ExtendedStep M M⁻¹
  | orientLeft (M : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℤ) :
      Genus1ExtendedStep M (orientRevMat * M)
  | orientRight (M : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℤ) :
      Genus1ExtendedStep M (M * orientRevMat)

/-- Equivalence relation generated by genus-one handlebody moves, swap, and orientation
reversal. -/
@[expose] def Genus1ExtendedEquiv :
    Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℤ →
    Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℤ → Prop :=
  Relation.EqvGen Genus1ExtendedStep

private lemma zmod_quad_neg_iff {p : ℕ} {q x : ZMod p} :
    (-x = q ∨ -x = -q ∨ q * (-x) = 1 ∨ q * (-x) = -1) ↔
      (x = q ∨ x = -q ∨ q * x = 1 ∨ q * x = -1) := by
  constructor <;> rintro (h | h | h | h)
  · right; left; simpa using congrArg Neg.neg h
  · left; simpa using congrArg Neg.neg h
  · right; right; right; simpa using congrArg Neg.neg h
  · right; right; left; simpa using congrArg Neg.neg h
  · right; left; simp [h]
  · left; simp [h]
  · right; right; right; simp [h]
  · right; right; left; simp [h]

private lemma zmod_quad_inv_iff {p : ℕ} {q x y : ZMod p} (hxy : x * y = 1) :
    (y = q ∨ y = -q ∨ q * y = 1 ∨ q * y = -1) ↔
      (x = q ∨ x = -q ∨ q * x = 1 ∨ q * x = -1) := by
  have half : ∀ {a b : ZMod p}, a * b = 1 →
      (b = q ∨ b = -q ∨ q * b = 1 ∨ q * b = -1) →
      (a = q ∨ a = -q ∨ q * a = 1 ∨ q * a = -1) := by
    intro a b hab h
    rcases h with rfl | rfl | h | h
    · right; right; left; rw [mul_comm]; exact hab
    · right; right; right; rw [show q * a = -(a * (-q)) by ring, hab]
    · left; calc a = a * (q * b) := by rw [h, mul_one]
        _ = q * (a * b) := by ring
        _ = q := by rw [hab, mul_one]
    · right; left; calc a = a * (-(q * b)) := by rw [h, neg_neg, mul_one]
        _ = -q * (a * b) := by ring
        _ = -q := by rw [hab, mul_one]
  exact ⟨half hxy, half (mul_comm x y ▸ hxy)⟩

private lemma isHandlebodyMatrix_g1_shape
    {h : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℤ} (hh : IsHandlebodyMatrix h) :
    h (Sum.inl 0) (Sum.inr 0) = 0 ∧
      (h (Sum.inl 0) (Sum.inl 0) = 1 ∨ h (Sum.inl 0) (Sum.inl 0) = -1) ∧
      h (Sum.inr 0) (Sum.inr 0) = h (Sum.inl 0) (Sum.inl 0) := by
  have h12 : h (Sum.inl 0) (Sum.inr 0) = 0 := by
    simpa [Matrix.toBlocks₁₂] using congrFun (congrFun hh.1 0) 0
  have hdet : h.det = 1 := (mem_symplecticGroup_g1_iff_det h).mp hh.2
  rw [reindex_finSumFinEquiv_det, h12, zero_mul, sub_zero] at hdet
  rcases (Int.mul_eq_one_iff_eq_one_or_neg_one.mp hdet).imp And.left And.left with hpos | hneg
  · exact ⟨h12, Or.inl hpos, by rw [hpos, one_mul] at hdet; rw [hpos, hdet]⟩
  · exact ⟨h12, Or.inr hneg, by rw [hneg] at hdet; linarith⟩

private lemma g1_inv_entries
    {M : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℤ} (hdet : IsUnit M.det) :
    IsUnit (M⁻¹).det ∧
      (M⁻¹) (Sum.inl 0) (Sum.inr 0) = -(M.det * M (Sum.inl 0) (Sum.inr 0)) ∧
      (M⁻¹) (Sum.inr 0) (Sum.inr 0) = M.det * M (Sum.inl 0) (Sum.inl 0) := by
  have hd : M.det = 1 ∨ M.det = -1 := Int.isUnit_iff.mp hdet
  let N : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℤ :=
    Matrix.fromBlocks
      (Matrix.of fun _ _ ↦ M.det * M (Sum.inr 0) (Sum.inr 0))
      (Matrix.of fun _ _ ↦ -(M.det * M (Sum.inl 0) (Sum.inr 0)))
      (Matrix.of fun _ _ ↦ -(M.det * M (Sum.inr 0) (Sum.inl 0)))
      (Matrix.of fun _ _ ↦ M.det * M (Sum.inl 0) (Sum.inl 0))
  have hMN : M * N = 1 := by
    ext i j
    have hdetf := reindex_finSumFinEquiv_det M
    rcases i with i | i <;> rcases j with j | j <;> rw [Fin.eq_zero i, Fin.eq_zero j] <;>
      simp only [N, Matrix.mul_apply, Fintype.sum_sum_type, Finset.univ_unique,
        Fin.default_eq_zero, Finset.sum_singleton, Matrix.fromBlocks_apply₁₁,
        Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
        Matrix.of_apply, Matrix.one_apply] <;>
      rcases hd with h1 | h1 <;> simp [h1] <;> nlinarith
  have hinv : M⁻¹ = N := Matrix.inv_eq_right_inv hMN
  have hdetInv : IsUnit (M⁻¹).det :=
    Matrix.isUnit_det_of_left_inverse (hinv ▸ hMN)
  refine ⟨hdetInv, ?_, ?_⟩ <;> simp [hinv, N]

private lemma genus1ExtendedEquiv_invariant {p : ℕ} {q₁ : ℤ}
    {M₁ M₂ : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℤ}
    (heq : Genus1ExtendedEquiv M₁ M₂) :
    (IsUnit M₁.det ∧ (M₁ (Sum.inl 0) (Sum.inr 0)).natAbs = p ∧
      ((M₁ (Sum.inr 0) (Sum.inr 0) : ZMod p) = (q₁ : ZMod p) ∨
        (M₁ (Sum.inr 0) (Sum.inr 0) : ZMod p) = -(q₁ : ZMod p) ∨
        (q₁ : ZMod p) * (M₁ (Sum.inr 0) (Sum.inr 0) : ZMod p) = 1 ∨
        (q₁ : ZMod p) * (M₁ (Sum.inr 0) (Sum.inr 0) : ZMod p) = -1)) ↔
    (IsUnit M₂.det ∧ (M₂ (Sum.inl 0) (Sum.inr 0)).natAbs = p ∧
      ((M₂ (Sum.inr 0) (Sum.inr 0) : ZMod p) = (q₁ : ZMod p) ∨
        (M₂ (Sum.inr 0) (Sum.inr 0) : ZMod p) = -(q₁ : ZMod p) ∨
        (q₁ : ZMod p) * (M₂ (Sum.inr 0) (Sum.inr 0) : ZMod p) = 1 ∨
        (q₁ : ZMod p) * (M₂ (Sum.inr 0) (Sum.inr 0) : ZMod p) = -1)) := by
  have hdetO : orientRevMat.det = -1 := by rw [orientRevMat, reindex_finSumFinEquiv_det]; simp
  induction heq with
  | rel A B hstep =>
    cases hstep with
    | @handlebody h₁ h₂ hh₁ hh₂ A =>
      obtain ⟨h1_12, h1_11, h1_22⟩ := isHandlebodyMatrix_g1_shape hh₁
      obtain ⟨h2_12, h2_11, h2_22⟩ := isHandlebodyMatrix_g1_shape hh₂
      have hdet_eq : IsUnit (h₂ * A * h₁).det ↔ IsUnit A.det := by
        simp [Matrix.det_mul, (mem_symplecticGroup_g1_iff_det h₁).mp hh₁.2,
          (mem_symplecticGroup_g1_iff_det h₂).mp hh₂.2]
      have h12_eq : (h₂ * A * h₁) (Sum.inl 0) (Sum.inr 0) =
          h₂ (Sum.inl 0) (Sum.inl 0) * A (Sum.inl 0) (Sum.inr 0) *
            h₁ (Sum.inr 0) (Sum.inr 0) := by
        simp only [Matrix.mul_apply, Fintype.sum_sum_type, Finset.univ_unique,
          Fin.default_eq_zero, Finset.sum_singleton, h1_12, h2_12]; ring
      have h22_eq : (h₂ * A * h₁) (Sum.inr 0) (Sum.inr 0) =
          h₂ (Sum.inr 0) (Sum.inl 0) * A (Sum.inl 0) (Sum.inr 0) * h₁ (Sum.inr 0) (Sum.inr 0) +
            h₂ (Sum.inr 0) (Sum.inr 0) * A (Sum.inr 0) (Sum.inr 0) *
              h₁ (Sum.inr 0) (Sum.inr 0) := by
        simp only [Matrix.mul_apply, Fintype.sum_sum_type, Finset.univ_unique,
          Fin.default_eq_zero, Finset.sum_singleton, h1_12]; ring
      have habs : ((h₂ * A * h₁) (Sum.inl 0) (Sum.inr 0)).natAbs =
          (A (Sum.inl 0) (Sum.inr 0)).natAbs := by
        rw [h12_eq, Int.natAbs_mul, Int.natAbs_mul]
        rcases h2_11 with h2 | h2 <;> rcases h1_11 with h1 | h1 <;> simp [h1_22, h2, h1]
      have hsign : h₂ (Sum.inr 0) (Sum.inr 0) * h₁ (Sum.inr 0) (Sum.inr 0) = 1 ∨
          h₂ (Sum.inr 0) (Sum.inr 0) * h₁ (Sum.inr 0) (Sum.inr 0) = -1 := by
        rw [h1_22, h2_22]
        rcases h2_11 with h2 | h2 <;> rcases h1_11 with h1 | h1 <;> simp [h1, h2]
      have hzmod : (A (Sum.inl 0) (Sum.inr 0)).natAbs = p →
          (((h₂ * A * h₁) (Sum.inr 0) (Sum.inr 0) : ℤ) : ZMod p) =
            (h₂ (Sum.inr 0) (Sum.inr 0) * h₁ (Sum.inr 0) (Sum.inr 0) : ℤ) *
              (A (Sum.inr 0) (Sum.inr 0) : ZMod p) := fun hA ↦ by
        have hzero : (A (Sum.inl 0) (Sum.inr 0) : ZMod p) = 0 :=
          (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr
            (by rw [← hA]; exact Int.natAbs_dvd.mpr dvd_rfl)
        rw [h22_eq]; push_cast; rw [hzero]; ring
      rw [hdet_eq, habs]
      refine and_congr_right fun _ ↦ and_congr_right fun hAp ↦ ?_
      rw [hzmod hAp]
      rcases hsign with hs | hs
      · simp [hs]
      · simpa [hs] using (zmod_quad_neg_iff (p := p) (q := (q₁ : ZMod p))
          (x := (A (Sum.inr 0) (Sum.inr 0) : ZMod p))).symm
    | swap A hA =>
      obtain ⟨hinvDet, hinv12, hinv22⟩ := g1_inv_entries hA
      have hd : A.det = 1 ∨ A.det = -1 := Int.isUnit_iff.mp hA
      have habs : (A⁻¹ (Sum.inl 0) (Sum.inr 0)).natAbs = (A (Sum.inl 0) (Sum.inr 0)).natAbs := by
        rw [hinv12, Int.natAbs_neg, Int.natAbs_mul]; rcases hd with h | h <;> simp [h]
      have hprod : (A (Sum.inl 0) (Sum.inr 0)).natAbs = p →
          (A⁻¹ (Sum.inr 0) (Sum.inr 0) : ZMod p) * (A (Sum.inr 0) (Sum.inr 0) : ZMod p) = 1 :=
        fun hAp ↦ by
        have hzero : (A (Sum.inl 0) (Sum.inr 0) : ZMod p) = 0 :=
          (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr
            (by rw [← hAp]; exact Int.natAbs_dvd.mpr dvd_rfl)
        have hrel : (A (Sum.inl 0) (Sum.inl 0) : ZMod p) * (A (Sum.inr 0) (Sum.inr 0) : ZMod p) =
            (A.det : ZMod p) := by
          have hc := congrArg (Int.cast : ℤ → ZMod p) (reindex_finSumFinEquiv_det A)
          simp only [Int.cast_sub, Int.cast_mul, hzero, zero_mul, sub_zero] at hc
          exact hc.symm
        rw [hinv22, Int.cast_mul, mul_assoc, hrel, ← Int.cast_mul]
        rcases hd with h | h <;> simp [h]
      rw [habs]
      exact ⟨fun ⟨_, h2, h3⟩ ↦ ⟨hinvDet, h2, (zmod_quad_inv_iff (hprod h2)).mp h3⟩,
        fun ⟨_, h2, h3⟩ ↦ ⟨hA, h2, (zmod_quad_inv_iff (hprod h2)).mpr h3⟩⟩
    | orientLeft A =>
      have h12 : (orientRevMat * A) (Sum.inl 0) (Sum.inr 0) = A (Sum.inl 0) (Sum.inr 0) := by
        simp [orientRevMat, Matrix.mul_apply, Fintype.sum_sum_type]
      have h22 : (orientRevMat * A) (Sum.inr 0) (Sum.inr 0) = -A (Sum.inr 0) (Sum.inr 0) := by
        simp [orientRevMat, Matrix.mul_apply, Fintype.sum_sum_type]
      simp only [Matrix.det_mul, hdetO, isUnit_neg_one, IsUnit.mul_iff, true_and, h12, h22,
        Int.cast_neg]
      exact and_congr_right fun _ ↦ and_congr_right fun _ ↦ zmod_quad_neg_iff.symm
    | orientRight A =>
      have h12 : (A * orientRevMat) (Sum.inl 0) (Sum.inr 0) = -A (Sum.inl 0) (Sum.inr 0) := by
        simp [orientRevMat, Matrix.mul_apply, Fintype.sum_sum_type]
      have h22 : (A * orientRevMat) (Sum.inr 0) (Sum.inr 0) = -A (Sum.inr 0) (Sum.inr 0) := by
        simp [orientRevMat, Matrix.mul_apply, Fintype.sum_sum_type]
      simp only [Matrix.det_mul, hdetO, isUnit_neg_one, IsUnit.mul_iff, and_true, h12, h22,
        Int.natAbs_neg, Int.cast_neg]
      exact and_congr_right fun _ ↦ and_congr_right fun _ ↦ zmod_quad_neg_iff.symm
  | refl _ => exact Iff.rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2

private abbrev g1Mat (a b c d : ℤ) : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℤ :=
  Matrix.fromBlocks (Matrix.of fun _ _ ↦ a) (Matrix.of fun _ _ ↦ b)
    (Matrix.of fun _ _ ↦ c) (Matrix.of fun _ _ ↦ d)

private lemma handlebody_shear_left (k : ℤ) :
    IsHandlebodyMatrix
      (Matrix.fromBlocks (1 : Matrix (Fin 1) (Fin 1) ℤ) 0 (Matrix.of fun _ _ ↦ k) 1) := by
  refine ⟨by simp, ?_⟩
  rw [mem_symplecticGroup_g1_iff_det, reindex_finSumFinEquiv_det]; simp

private lemma handlebody_neg_id :
    IsHandlebodyMatrix (-1 : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℤ) :=
  ⟨by ext i j; simp [Matrix.toBlocks₁₂], SymplecticGroup.neg_mem (one_mem _)⟩

private lemma g1_fromBlocks_inv {a b c d : ℤ} (hdet : a * d - b * c = 1) :
    (g1Mat a b c d)⁻¹ = g1Mat d (-b) (-c) a := by
  refine Matrix.inv_eq_right_inv ?_
  ext i j
  rcases i with i | i <;> rcases j with j | j <;> rw [Fin.eq_zero i, Fin.eq_zero j] <;>
    simp [g1Mat, Matrix.mul_apply, Fintype.sum_sum_type] <;> linarith

private lemma genus1ExtendedEquiv_match_column {p : ℕ} {r₁ s₁ q₁ r₂ s₂ q₂ : ℤ}
    (hdet₁ : r₁ * q₁ - (p : ℤ) * s₁ = 1) (hdet₂ : r₂ * q₂ - (p : ℤ) * s₂ = 1)
    (hq : (q₂ : ZMod p) = (q₁ : ZMod p)) :
    Genus1ExtendedEquiv (g1Mat r₁ p s₁ q₁) (g1Mat r₂ p s₂ q₂) := by
  obtain ⟨k, hk⟩ : (p : ℤ) ∣ q₂ - q₁ :=
    (ZMod.intCast_eq_intCast_iff_dvd_sub q₁ q₂ p).mp hq.symm
  let m : ℤ := r₁ * s₂ - (s₁ + k * r₁) * r₂
  let L : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℤ :=
    Matrix.fromBlocks (1 : Matrix (Fin 1) (Fin 1) ℤ) 0 (Matrix.of fun _ _ ↦ k) 1
  let R : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℤ :=
    Matrix.fromBlocks (1 : Matrix (Fin 1) (Fin 1) ℤ) 0 (Matrix.of fun _ _ ↦ m) 1
  have hmul : L * g1Mat r₁ p s₁ q₁ * R = g1Mat r₂ p s₂ q₂ := by
    ext i j
    rcases i with i | i <;> rcases j with j | j <;> rw [Fin.eq_zero i, Fin.eq_zero j] <;>
      simp only [L, R, g1Mat, Matrix.mul_apply, Fintype.sum_sum_type, Finset.univ_unique,
        Fin.default_eq_zero, Finset.sum_singleton, Matrix.fromBlocks_apply₁₁,
        Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
        Matrix.of_apply, Matrix.one_apply_eq, Matrix.zero_apply]
    · have hid : (1 * r₁ + 0 * s₁) * 1 + (1 * (p : ℤ) + 0 * q₁) * m - r₂ =
          -r₁ * (r₂ * q₂ - (p : ℤ) * s₂ - 1) + r₂ * (r₁ * q₁ - (p : ℤ) * s₁ - 1) +
            r₁ * r₂ * (q₂ - q₁ - (p : ℤ) * k) := by dsimp [m]; ring
      rw [hdet₁, hdet₂, hk] at hid; linarith
    · ring
    · have hid : (k * r₁ + 1 * s₁) * 1 + (k * (p : ℤ) + 1 * q₁) * m - s₂ =
          s₂ * (r₁ * q₁ - (p : ℤ) * s₁ - 1) - (s₁ + k * r₁) * (r₂ * q₂ - (p : ℤ) * s₂ - 1) +
            r₂ * (s₁ + k * r₁) * (q₂ - q₁ - (p : ℤ) * k) := by dsimp [m]; ring
      rw [hdet₁, hdet₂, hk] at hid; linarith
    · linarith
  rw [← hmul]
  exact Relation.EqvGen.rel _ _
    (Genus1ExtendedStep.handlebody (handlebody_shear_left m) (handlebody_shear_left k) _)

/-- **Bonahon–Brody classification of genus-one lens-space gluing matrices**: two unimodular
lens-space gluing matrices `[[r₁, p], [s₁, q₁]]` and `[[r₂, p], [s₂, q₂]]` are equivalent under
genus-one handlebody moves, handlebody swap `M ↦ M⁻¹`, and orientation reversal `diag(1, -1)`
if and only if `q₂ ≡ ±q₁^{±1} (mod p)`. -/
theorem genus1ExtendedEquiv_lensSpace_iff {p : ℕ}
    {r₁ s₁ q₁ r₂ s₂ q₂ : ℤ}
    (hdet₁ : r₁ * q₁ - (p : ℤ) * s₁ = 1) (hdet₂ : r₂ * q₂ - (p : ℤ) * s₂ = 1) :
    Genus1ExtendedEquiv
      (Matrix.fromBlocks (Matrix.of fun _ _ : Fin 1 ↦ r₁) (Matrix.of fun _ _ : Fin 1 ↦ (p : ℤ))
        (Matrix.of fun _ _ : Fin 1 ↦ s₁) (Matrix.of fun _ _ : Fin 1 ↦ q₁))
      (Matrix.fromBlocks (Matrix.of fun _ _ : Fin 1 ↦ r₂) (Matrix.of fun _ _ : Fin 1 ↦ (p : ℤ))
        (Matrix.of fun _ _ : Fin 1 ↦ s₂) (Matrix.of fun _ _ : Fin 1 ↦ q₂)) ↔
      (q₂ : ZMod p) = (q₁ : ZMod p) ∨ (q₂ : ZMod p) = -(q₁ : ZMod p) ∨
        ((q₁ * q₂ : ℤ) : ZMod p) = 1 ∨ ((q₁ * q₂ : ℤ) : ZMod p) = -1 := by
  change Genus1ExtendedEquiv (g1Mat r₁ p s₁ q₁) (g1Mat r₂ p s₂ q₂) ↔ _
  have hM₁_det : (g1Mat r₁ p s₁ q₁).det = 1 := by
    rw [reindex_finSumFinEquiv_det]; simpa [g1Mat] using hdet₁
  have hr₁q₁ : (r₁ : ZMod p) * (q₁ : ZMod p) = 1 := by
    have := congrArg (Int.cast : ℤ → ZMod p) hdet₁
    push_cast at this; simpa [ZMod.natCast_self] using this
  have hconjO : ∀ M, Genus1ExtendedEquiv M (orientRevMat * M * orientRevMat) := fun M ↦
    Relation.EqvGen.trans _ _ _ (Relation.EqvGen.rel _ _ (Genus1ExtendedStep.orientLeft M))
      (Relation.EqvGen.rel _ _ (Genus1ExtendedStep.orientRight _))
  have hnegL : ∀ M, Genus1ExtendedEquiv M ((-1) * M * 1) := fun M ↦
    Relation.EqvGen.rel _ _
      (Genus1ExtendedStep.handlebody (isHandlebodyMatrix_one 1) handlebody_neg_id M)
  have hswap : Genus1ExtendedEquiv (g1Mat r₁ p s₁ q₁) (g1Mat r₁ p s₁ q₁)⁻¹ :=
    Relation.EqvGen.rel _ _ (Genus1ExtendedStep.swap _ (by rw [hM₁_det]; exact isUnit_one))
  constructor
  · intro heq
    have hinv := (genus1ExtendedEquiv_invariant (p := p) (q₁ := q₁) heq).mp
      ⟨by rw [hM₁_det]; exact isUnit_one, by simp [g1Mat], Or.inl (by simp [g1Mat])⟩
    simpa [g1Mat, Int.cast_mul] using hinv.2.2
  · rintro (hc | hc | hc | hc)
    · exact genus1ExtendedEquiv_match_column hdet₁ hdet₂ hc
    · have hmid : (-1) * (orientRevMat * g1Mat r₁ p s₁ q₁ * orientRevMat) * 1 =
          g1Mat (-r₁) p s₁ (-q₁) := by
        ext i j; rcases i with i | i <;> rcases j with j | j <;>
          rw [Fin.eq_zero i, Fin.eq_zero j] <;>
          simp [g1Mat, orientRevMat, Matrix.mul_apply, Fintype.sum_sum_type]
      refine Relation.EqvGen.trans _ _ _ (hconjO _) (Relation.EqvGen.trans _ _ _ (hnegL _) ?_)
      rw [hmid]; exact genus1ExtendedEquiv_match_column (by linarith) hdet₂ (by simpa using hc)
    · have hmid : orientRevMat * (g1Mat r₁ p s₁ q₁)⁻¹ * orientRevMat = g1Mat q₁ p s₁ r₁ := by
        rw [g1_fromBlocks_inv hdet₁]
        ext i j; rcases i with i | i <;> rcases j with j | j <;>
          rw [Fin.eq_zero i, Fin.eq_zero j] <;>
          simp [g1Mat, orientRevMat, Matrix.mul_apply, Fintype.sum_sum_type]
      have hq2 : (q₂ : ZMod p) = (r₁ : ZMod p) := by
        have hc' : (q₁ : ZMod p) * (q₂ : ZMod p) = 1 := by simpa using hc
        calc (q₂ : ZMod p) = ((r₁ : ZMod p) * (q₁ : ZMod p)) * (q₂ : ZMod p) := by
              rw [hr₁q₁, one_mul]
          _ = (r₁ : ZMod p) * ((q₁ : ZMod p) * (q₂ : ZMod p)) := by ring
          _ = (r₁ : ZMod p) := by rw [hc', mul_one]
      refine Relation.EqvGen.trans _ _ _ hswap (Relation.EqvGen.trans _ _ _ (hconjO _) ?_)
      rw [hmid]; exact genus1ExtendedEquiv_match_column (by linarith) hdet₂ hq2
    · have hmid : (-1) * (g1Mat r₁ p s₁ q₁)⁻¹ * 1 = g1Mat (-q₁) p s₁ (-r₁) := by
        rw [g1_fromBlocks_inv hdet₁]
        ext i j; rcases i with i | i <;> rcases j with j | j <;>
          rw [Fin.eq_zero i, Fin.eq_zero j] <;>
          simp [g1Mat, Matrix.mul_apply, Fintype.sum_sum_type]
      have hq2 : (q₂ : ZMod p) = ((-r₁ : ℤ) : ZMod p) := by
        have hc' : (q₁ : ZMod p) * (q₂ : ZMod p) = -1 := by simpa using hc
        push_cast
        calc (q₂ : ZMod p) = ((r₁ : ZMod p) * (q₁ : ZMod p)) * (q₂ : ZMod p) := by
              rw [hr₁q₁, one_mul]
          _ = (r₁ : ZMod p) * ((q₁ : ZMod p) * (q₂ : ZMod p)) := by ring
          _ = -(r₁ : ZMod p) := by rw [hc', mul_neg_one]
      refine Relation.EqvGen.trans _ _ _ hswap (Relation.EqvGen.trans _ _ _ (hnegL _) ?_)
      rw [hmid]; exact genus1ExtendedEquiv_match_column (by linarith) hdet₂ hq2

/-- Corollary of Bonahon–Brody classification for `lensSpaceGluing`. -/
theorem genus1ExtendedEquiv_lensSpaceGluing_iff {p : ℕ} {q₁ q₂ : ℤ}
    (hcop₁ : IsCoprime (p : ℤ) q₁) (hcop₂ : IsCoprime (p : ℤ) q₂) :
    Genus1ExtendedEquiv (lensSpaceGluing (p : ℤ) q₁ hcop₁).1
      (lensSpaceGluing (p : ℤ) q₂ hcop₂).1 ↔
      (q₂ : ZMod p) = (q₁ : ZMod p) ∨ (q₂ : ZMod p) = -(q₁ : ZMod p) ∨
        ((q₁ * q₂ : ℤ) : ZMod p) = 1 ∨ ((q₁ * q₂ : ℤ) : ZMod p) = -1 := by
  have h1 : hcop₁.choose_spec.choose * q₁ - (p : ℤ) * (-hcop₁.choose) = 1 := by
    have := hcop₁.choose_spec.choose_spec; linarith
  have h2 : hcop₂.choose_spec.choose * q₂ - (p : ℤ) * (-hcop₂.choose) = 1 := by
    have := hcop₂.choose_spec.choose_spec; linarith
  exact genus1ExtendedEquiv_lensSpace_iff h1 h2

/-! ### 6. Concrete Lens-Space Separation Witnesses -/

/-- `L(5, 1)` and `L(5, 2)` have no oriented or unoriented linking-form isometry (`±2` is a
quadratic non-residue modulo `5`), hence are not homotopy equivalent. -/
theorem lensSpace_L5_1_not_homotopyEquiv_L5_2 :
    ¬ ∃ (e : ZMod 5 ≃+ ZMod 5) (ε : ℤ), (ε = 1 ∨ ε = -1) ∧
      ∀ x y : ZMod 5, lensSpaceLinkingForm 5 2 (e x) (e y) =
        ε • lensSpaceLinkingForm 5 1 x y := by
  rw [lensSpace_unorientedLinkingIsometry_iff (by norm_num : 1 ≤ 5) (by decide) (by decide)]
  rintro ⟨u, hu⟩
  have hval : (u : ZMod 5) ^ 2 = (2 : ZMod 5) ∨ (u : ZMod 5) ^ 2 = (3 : ZMod 5) := by
    rcases hu with h | h
    · left; simpa using h.symm
    · right
      have h3 : ((-(1 * 2 : ℤ) : ℤ) : ZMod 5) = (3 : ZMod 5) := by decide
      rw [h3] at h; exact h.symm
  clear hu
  generalize (u : ZMod 5) = x at hval
  fin_cases x <;> revert hval <;> decide

/-- `L(7, 1)` and `L(7, 2)` admit an orientation-preserving linking-form isometry via
`e(x) = 2 * x` (`2 * 2^2 ≡ 1 (mod 7)`), witnessing homotopy equivalence. -/
theorem lensSpace_L7_1_homotopyEquiv_L7_2 :
    ∃ e : ZMod 7 ≃+ ZMod 7, ∀ x y : ZMod 7,
      lensSpaceLinkingForm 7 2 (e x) (e y) = lensSpaceLinkingForm 7 1 x y := by
  rw [lensSpace_orientedLinkingIsometry_iff (by norm_num : 1 ≤ 7)]
  exact ⟨⟨2, 4, by decide, by decide⟩, by decide⟩

/-- `L(7, 1)` and `L(7, 2)` are not equivalent under genus-one handlebody moves, swap, and
orientation reversal (`2 ≢ ±1^{±1} (mod 7)`), witnessing the Reidemeister–Whitehead separation
between homotopy equivalence and homeomorphism. -/
theorem lensSpace_L7_1_not_homeo_L7_2
    (hcop₁ : IsCoprime (7 : ℤ) 1) (hcop₂ : IsCoprime (7 : ℤ) 2) :
    ¬ Genus1ExtendedEquiv (lensSpaceGluing 7 1 hcop₁).1
      (lensSpaceGluing 7 2 hcop₂).1 := by
  change ¬ Genus1ExtendedEquiv (lensSpaceGluing ((7 : ℕ) : ℤ) 1 hcop₁).1
    (lensSpaceGluing ((7 : ℕ) : ℤ) 2 hcop₂).1
  rw [genus1ExtendedEquiv_lensSpaceGluing_iff hcop₁ hcop₂]
  decide

/-- `L(7, 1)` and `L(7, 3)` have no orientation-preserving linking-form isometry (`3` is a
quadratic non-residue modulo `7`), yet admit an orientation-reversing linking-form isometry
(`-3 ≡ 2^2 (mod 7)`, via `e(x) = 3 * x`). -/
theorem lensSpace_L7_1_not_orientedHomotopyEquiv_L7_3 :
    (¬ ∃ e : ZMod 7 ≃+ ZMod 7, ∀ x y : ZMod 7,
        lensSpaceLinkingForm 7 3 (e x) (e y) = lensSpaceLinkingForm 7 1 x y) ∧
    (∃ e : ZMod 7 ≃+ ZMod 7, ∀ x y : ZMod 7,
        lensSpaceLinkingForm 7 3 (e x) (e y) = (-1 : ℤ) • lensSpaceLinkingForm 7 1 x y) := by
  constructor
  · rw [lensSpace_orientedLinkingIsometry_iff (by norm_num : 1 ≤ 7)]
    rintro ⟨u, hu⟩
    have hval : (u : ZMod 7) ^ 2 * (3 : ZMod 7) = (1 : ZMod 7) := by simpa using hu.symm
    clear hu
    generalize (u : ZMod 7) = x at hval
    fin_cases x <;> revert hval <;> decide
  · let u : (ZMod 7)ˣ := ⟨3, 5, by decide, by decide⟩
    refine ⟨zmodUnitMulEquiv 7 u, fun x y ↦ ?_⟩
    simpa [zmodUnitMulEquiv] using
      (linkingForm_isometry_iff_zmod (by norm_num : 1 ≤ 7) 1 3 (-1) u).mpr (by decide) x y

end PaperLib.LowDimTopology.ThreeManifold
