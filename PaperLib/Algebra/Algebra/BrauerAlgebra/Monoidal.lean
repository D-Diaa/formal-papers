/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Algebra.TemperleyLieb.Basic
public import PaperLib.Combinatorics.Enumerative.Brauer.Tensor
public import TauCeti.Algebra.BrauerAlgebra.DiagramIdeal

import PaperLib.Algebra.TemperleyLieb.MatrixModel
import TauCeti.Combinatorics.Brauer.Relations
import TauCeti.Combinatorics.Brauer.TwoStrands

/-!
# Monoidal Structure, Planar Subalgebra, and Temperley–Lieb Homomorphism for Brauer Algebras

This module lifts horizontal tensor products (`PaperLib.BrauerDiagram.tensor`) and right-strand
addition (`PaperLib.BrauerDiagram.addStrand`) to `TauCeti.BrauerAlgebra R δ k`, constructs the
Catalan-rank planar Brauer subalgebra `PaperLib.BrauerAlgebra.planarSubalgebra R δ n` and canonical
homomorphism `PaperLib.BrauerAlgebra.temperleyLiebToBrauer R δ n`, and proves the free rank-`5`
basis of `TemperleyLieb R δ 3` together with the unconditional low-strand isomorphism
`TemperleyLieb R δ n ≃ₐ[R] planarSubalgebra R δ n` for `n ≤ 3`.

## Main declarations

* `PaperLib.BrauerAlgebra.castAlgEquiv`: boundary-transport `R`-algebra isomorphism
  `BrauerAlgebra R δ k ≃ₐ[R] BrauerAlgebra R δ k'` along `h : k = k'`.
* `PaperLib.BrauerAlgebra.inlAlgHom`, `PaperLib.BrauerAlgebra.inrAlgHom`,
  `PaperLib.BrauerAlgebra.commute_inlAlgHom_inrAlgHom`, `PaperLib.BrauerAlgebra.tensorAlgHom`,
  `PaperLib.BrauerAlgebra.strandIncl`: block inclusions, horizontal tensor-product algebra map, and
  tower strand-addition map.
* `PaperLib.BrauerAlgebra.tensorAlgHom_injective`, `PaperLib.BrauerAlgebra.inlAlgHom_injective`,
  `PaperLib.BrauerAlgebra.inrAlgHom_injective`, `PaperLib.BrauerAlgebra.strandIncl_injective`:
  unconditional injectivity over every commutative semiring `R`.
* `PaperLib.BrauerAlgebra.tensorAlgHom_assoc`, `PaperLib.BrauerAlgebra.tensorAlgHom_zero_right`,
  `PaperLib.BrauerAlgebra.tensorAlgHom_zero_left`,
  `PaperLib.BrauerAlgebra.range_tensorAlgHom_one_one_lt_top`,
  `PaperLib.BrauerAlgebra.strandIncl_mem_diagramIdeal_iff`,
  `PaperLib.BrauerAlgebra.tensorAlgHom_tmul_mem_diagramIdeal`: monoidal coherence, non-surjectivity
  on `1 + 1` strands, and diagram-ideal compatibility.
* `PaperLib.BrauerAlgebra.planarSubalgebra`, `PaperLib.BrauerAlgebra.planarBasis`,
  `PaperLib.BrauerAlgebra.finrank_planarSubalgebra`,
  `PaperLib.BrauerAlgebra.planarSubalgebra_lt_top`:
  planar Brauer subalgebra, free Catalan basis, monoidal/tower stability, and properness (`2 ≤ n`).
* `PaperLib.BrauerAlgebra.temperleyLiebToBrauer`, `PaperLib.BrauerAlgebra.temperleyLiebToPlanar`,
  `PaperLib.TemperleyLieb.threeStrandBasis`, `PaperLib.TemperleyLieb.finrank_threeStrand`,
  `PaperLib.BrauerAlgebra.temperleyLiebAlgEquivPlanarOfLeThree`,
  `PaperLib.BrauerAlgebra.temperleyLiebToBrauer_injective_of_le_three`: canonical Temperley–Lieb
  homomorphism, `3`-strand Catalan basis, and low-strand isomorphism/faithfulness (`n ≤ 3`).
-/

public section

open scoped TensorProduct

namespace PaperLib

namespace BrauerDiagram

section
open TauCeti TauCeti.BrauerDiagram

/-- Adjoining a vertical strand to `permToBrauer σ` yields the permutation diagram extending `σ`
along `Fin.castSuccEmb` and fixing `Fin.last k`. -/
@[simp, grind =]
theorem addStrand_permToBrauer {k : ℕ} (σ : Equiv.Perm (Fin k)) :
    addStrand (permToBrauer σ) = permToBrauer (σ.viaFintypeEmbedding Fin.castSuccEmb) := by
  refine Subtype.ext (Equiv.ext fun z ↦ ?_)
  have hnot : Fin.last k ∉ Set.range (Fin.castSuccEmb : Fin k ↪ Fin (k + 1)) :=
    fun ⟨a, ha⟩ ↦ Fin.castSucc_ne_last a ha
  rcases z with i | j
  · refine Fin.lastCases ?_ (fun i₀ ↦ ?_) i
    · rw [addStrand_val_inl_last, permToBrauer_val_inl,
        Equiv.Perm.viaFintypeEmbedding_apply_notMem_range σ _ hnot]
    · rw [addStrand_val_inl_castSucc, permToBrauer_val_inl, Sum.map_inr, permToBrauer_val_inl]
      exact congrArg Sum.inr
        (Equiv.Perm.viaFintypeEmbedding_apply_image σ Fin.castSuccEmb i₀).symm
  · refine Fin.lastCases ?_ (fun j₀ ↦ ?_) j
    · rw [addStrand_val_inr_last, permToBrauer_val_inr]
      exact congrArg Sum.inl ((Equiv.symm_apply_eq _).mpr
        (Equiv.Perm.viaFintypeEmbedding_apply_notMem_range σ _ hnot).symm).symm
    · rw [addStrand_val_inr_castSucc, permToBrauer_val_inr, Sum.map_inl, permToBrauer_val_inr]
      exact congrArg Sum.inl ((Equiv.symm_apply_eq _).mpr
        ((Equiv.Perm.viaFintypeEmbedding_apply_image σ Fin.castSuccEmb (σ.symm j₀)).trans
          (congrArg Fin.castSucc (σ.apply_symm_apply j₀))).symm).symm

end

end BrauerDiagram

namespace BrauerAlgebra

open TauCeti TauCeti.BrauerDiagram TauCeti.BrauerAlgebra PaperLib.BrauerDiagram

/-! ### 1. Boundary transport, horizontal tensor product, and strand-addition tower -/

section CastAndTensor

variable {R : Type*} [CommSemiring R] {δ : R}

variable (R δ) in
/-- `R`-algebra isomorphism `BrauerAlgebra R δ k ≃ₐ[R] BrauerAlgebra R δ k'` along `h : k = k'`,
sending `of D` to `of (D.cast h)`. -/
@[expose] noncomputable def castAlgEquiv {k k' : ℕ} (h : k = k') :
    BrauerAlgebra R δ k ≃ₐ[R] BrauerAlgebra R δ k' :=
  let φ : BrauerAlgebra R δ k →ₐ[R] BrauerAlgebra R δ k' :=
    lift (fun D ↦ of (PaperLib.BrauerDiagram.cast h D)) (by rw [cast_permToBrauer_one, one_def])
      (fun D₁ D₂ ↦ by rw [of_mul_of, cast_composeDiagram, middleLoopCount_cast])
  let ψ : BrauerAlgebra R δ k' →ₐ[R] BrauerAlgebra R δ k :=
    lift (fun D ↦ of (PaperLib.BrauerDiagram.cast h.symm D))
      (by rw [cast_permToBrauer_one, one_def])
      (fun D₁ D₂ ↦ by rw [of_mul_of, cast_composeDiagram, middleLoopCount_cast])
  AlgEquiv.ofAlgHom φ ψ (algHom_ext fun D ↦ by simp [φ, ψ]) (algHom_ext fun D ↦ by simp [φ, ψ])

/-- `castAlgEquiv R δ h` sends each diagram basis element `of D` to `of (D.cast h)`. -/
@[simp, grind =]
theorem castAlgEquiv_of {k k' : ℕ} (h : k = k') (D : BrauerDiagram k) :
    castAlgEquiv R δ h (of D) = of (PaperLib.BrauerDiagram.cast h D) :=
  lift_of _ _ _ D

/-- Coefficients of `castAlgEquiv R δ h x` in the diagram basis are transported along
`BrauerDiagram.cast h`. -/
@[simp, grind =]
theorem coeff_castAlgEquiv {k k' : ℕ} (h : k = k') (x : BrauerAlgebra R δ k) :
    (castAlgEquiv R δ h x).coeff = Finsupp.domCongr (PaperLib.BrauerDiagram.cast h) x.coeff := by
  have hlin : (coeffLinearEquiv R δ k').toLinearMap.comp (castAlgEquiv R δ h).toLinearMap =
      (Finsupp.domLCongr (PaperLib.BrauerDiagram.cast h)).toLinearMap.comp
        (coeffLinearEquiv R δ k).toLinearMap :=
    (basis R δ k).ext fun D ↦ by simp
  simpa only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, AlgEquiv.toLinearMap_apply,
    coeffLinearEquiv_apply, Finsupp.domLCongr_apply] using DFunLike.congr_fun hlin x

variable (R δ) in
/-- Boundary transport along a reflexive equality is the identity `R`-algebra equivalence. -/
@[simp]
theorem castAlgEquiv_refl {k : ℕ} (h : k = k) :
    castAlgEquiv R δ h = AlgEquiv.refl :=
  AlgEquiv.coe_toAlgHom_injective (algHom_ext fun D ↦ by simp)

variable (R δ) in
/-- Inverting `castAlgEquiv R δ h` yields `castAlgEquiv R δ h.symm`. -/
@[simp]
theorem castAlgEquiv_symm {k k' : ℕ} (h : k = k') :
    (castAlgEquiv R δ h).symm = castAlgEquiv R δ h.symm := rfl

variable (R δ) in
/-- Composing `castAlgEquiv` along `h : k = k'` and `h' : k' = k''` gives transport along
`h.trans h'`. -/
@[simp]
theorem castAlgEquiv_trans {k k' k'' : ℕ} (h : k = k') (h' : k' = k'') :
    (castAlgEquiv R δ h).trans (castAlgEquiv R δ h') = castAlgEquiv R δ (h.trans h') :=
  AlgEquiv.coe_toAlgHom_injective (algHom_ext fun D ↦ by simp)

variable (R δ) in
/-- Left block `R`-algebra inclusion `BrauerAlgebra R δ k₁ →ₐ[R] BrauerAlgebra R δ (k₁ + k₂)`
placing `k₂` vertical identity strands to the right of each diagram. -/
@[expose] noncomputable def inlAlgHom (k₁ k₂ : ℕ) :
    BrauerAlgebra R δ k₁ →ₐ[R] BrauerAlgebra R δ (k₁ + k₂) :=
  lift (fun D₁ ↦ of (PaperLib.BrauerDiagram.tensor D₁ (permToBrauer 1)))
    (by rw [permToBrauer_one_tensor_permToBrauer_one, one_def])
    (fun D₁ D₂ ↦ by rw [of_mul_of, composeDiagram_tensor, composeDiagram_permToBrauer_one_left,
      middleLoopCount_tensor, middleLoopCount_permToBrauer_left, add_zero])

variable (R δ) in
/-- Unfolding formula for `PaperLib.BrauerAlgebra.inlAlgHom`. -/
theorem inlAlgHom_def (k₁ k₂ : ℕ) :
    inlAlgHom R δ k₁ k₂ =
      lift (fun D₁ ↦ of (PaperLib.BrauerDiagram.tensor D₁ (permToBrauer 1)))
        (by rw [permToBrauer_one_tensor_permToBrauer_one, one_def])
        (fun D₁ D₂ ↦ by rw [of_mul_of, composeDiagram_tensor, composeDiagram_permToBrauer_one_left,
          middleLoopCount_tensor, middleLoopCount_permToBrauer_left, add_zero]) := rfl

/-- `inlAlgHom` sends each diagram basis element `of D₁` to `of (D₁.tensor (permToBrauer 1))`. -/
@[simp, grind =]
theorem inlAlgHom_of {k₁ : ℕ} (k₂ : ℕ) (D₁ : BrauerDiagram k₁) :
    inlAlgHom R δ k₁ k₂ (of D₁) = of (PaperLib.BrauerDiagram.tensor D₁ (permToBrauer 1)) :=
  lift_of _ _ _ D₁

variable (R δ) in
/-- Right block `R`-algebra inclusion `BrauerAlgebra R δ k₂ →ₐ[R] BrauerAlgebra R δ (k₁ + k₂)`
placing `k₁` vertical identity strands to the left of each diagram. -/
@[expose] noncomputable def inrAlgHom (k₁ k₂ : ℕ) :
    BrauerAlgebra R δ k₂ →ₐ[R] BrauerAlgebra R δ (k₁ + k₂) :=
  lift (fun D₂ ↦ of (PaperLib.BrauerDiagram.tensor (permToBrauer 1) D₂))
    (by rw [permToBrauer_one_tensor_permToBrauer_one, one_def])
    (fun D₁ D₂ ↦ by rw [of_mul_of, composeDiagram_tensor, composeDiagram_permToBrauer_one_left,
      middleLoopCount_tensor, middleLoopCount_permToBrauer_left, zero_add])

variable (R δ) in
/-- Unfolding formula for `PaperLib.BrauerAlgebra.inrAlgHom`. -/
theorem inrAlgHom_def (k₁ k₂ : ℕ) :
    inrAlgHom R δ k₁ k₂ =
      lift (fun D₂ ↦ of (PaperLib.BrauerDiagram.tensor (permToBrauer 1) D₂))
        (by rw [permToBrauer_one_tensor_permToBrauer_one, one_def])
        (fun D₁ D₂ ↦ by rw [of_mul_of, composeDiagram_tensor, composeDiagram_permToBrauer_one_left,
          middleLoopCount_tensor, middleLoopCount_permToBrauer_left, zero_add]) := rfl

/-- `inrAlgHom` sends each diagram basis element `of D₂` to `of ((permToBrauer 1).tensor D₂)`. -/
@[simp, grind =]
theorem inrAlgHom_of (k₁ : ℕ) {k₂ : ℕ} (D₂ : BrauerDiagram k₂) :
    inrAlgHom R δ k₁ k₂ (of D₂) = of (PaperLib.BrauerDiagram.tensor (permToBrauer 1) D₂) :=
  lift_of _ _ _ D₂

/-- Elements placed on the first `k₁` strands via `inlAlgHom` commute with elements placed on the
last `k₂` strands via `inrAlgHom`. -/
theorem commute_inlAlgHom_inrAlgHom {k₁ k₂ : ℕ}
    (x : BrauerAlgebra R δ k₁) (y : BrauerAlgebra R δ k₂) :
    Commute (inlAlgHom R δ k₁ k₂ x) (inrAlgHom R δ k₁ k₂ y) := by
  rw [commute_iff_eq]
  refine LinearMap.congr_fun₂
    (f := (LinearMap.mul R _).compl₁₂ (inlAlgHom R δ k₁ k₂).toLinearMap
      (inrAlgHom R δ k₁ k₂).toLinearMap)
    (g := (LinearMap.mul R _).flip.compl₁₂ (inlAlgHom R δ k₁ k₂).toLinearMap
      (inrAlgHom R δ k₁ k₂).toLinearMap)
    ((basis R δ k₁).ext fun D₁ ↦ (basis R δ k₂).ext fun D₂ ↦ ?_) x y
  simp only [LinearMap.compl₁₂_apply, LinearMap.mul_apply', LinearMap.flip_apply,
    AlgHom.toLinearMap_apply, basis_apply, inlAlgHom_of, inrAlgHom_of, of_mul_of,
    composeDiagram_tensor, composeDiagram_permToBrauer_one_left,
    composeDiagram_permToBrauer_one_right, middleLoopCount_tensor,
    middleLoopCount_permToBrauer_left, middleLoopCount_permToBrauer_right]

variable (R δ) in
/-- Horizontal tensor-product `R`-algebra homomorphism
`BrauerAlgebra R δ k₁ ⊗[R] BrauerAlgebra R δ k₂ →ₐ[R] BrauerAlgebra R δ (k₁ + k₂)` induced via
`Algebra.TensorProduct.lift` from `inlAlgHom` and `inrAlgHom`. -/
@[expose] noncomputable def tensorAlgHom (k₁ k₂ : ℕ) :
    BrauerAlgebra R δ k₁ ⊗[R] BrauerAlgebra R δ k₂ →ₐ[R] BrauerAlgebra R δ (k₁ + k₂) :=
  Algebra.TensorProduct.lift (inlAlgHom R δ k₁ k₂) (inrAlgHom R δ k₁ k₂)
    commute_inlAlgHom_inrAlgHom

variable (R δ) in
/-- Unfolding formula for `PaperLib.BrauerAlgebra.tensorAlgHom`. -/
theorem tensorAlgHom_def (k₁ k₂ : ℕ) :
    tensorAlgHom R δ k₁ k₂ =
      Algebra.TensorProduct.lift (inlAlgHom R δ k₁ k₂) (inrAlgHom R δ k₁ k₂)
        commute_inlAlgHom_inrAlgHom := rfl

/-- Evaluation of `tensorAlgHom` on a pure tensor `x ⊗ₜ y`. -/
@[grind =]
theorem tensorAlgHom_tmul {k₁ k₂ : ℕ}
    (x : BrauerAlgebra R δ k₁) (y : BrauerAlgebra R δ k₂) :
    tensorAlgHom R δ k₁ k₂ (x ⊗ₜ[R] y) = inlAlgHom R δ k₁ k₂ x * inrAlgHom R δ k₁ k₂ y := rfl

/-- On pure tensors of diagram basis elements, `tensorAlgHom` computes `of (D₁.tensor D₂)`. -/
@[simp, grind =]
theorem tensorAlgHom_of_tmul_of {k₁ k₂ : ℕ}
    (D₁ : BrauerDiagram k₁) (D₂ : BrauerDiagram k₂) :
    tensorAlgHom R δ k₁ k₂ (of D₁ ⊗ₜ[R] of D₂) = of (PaperLib.BrauerDiagram.tensor D₁ D₂) := by
  rw [tensorAlgHom_tmul, inlAlgHom_of, inrAlgHom_of, of_mul_of, composeDiagram_tensor,
    composeDiagram_permToBrauer_one_right, composeDiagram_permToBrauer_one_left,
    middleLoopCount_tensor, middleLoopCount_permToBrauer_right, middleLoopCount_permToBrauer_left,
    add_zero, pow_zero, one_smul]

/-- `tensorAlgHom` restricts on `x ⊗ₜ 1` to `inlAlgHom`. -/
@[simp, grind =]
theorem tensorAlgHom_tmul_one {k₁ : ℕ} (k₂ : ℕ) (x : BrauerAlgebra R δ k₁) :
    tensorAlgHom R δ k₁ k₂ (x ⊗ₜ[R] 1) = inlAlgHom R δ k₁ k₂ x := by
  rw [tensorAlgHom_tmul, map_one, mul_one]

/-- `tensorAlgHom` restricts on `1 ⊗ₜ y` to `inrAlgHom`. -/
@[simp, grind =]
theorem tensorAlgHom_one_tmul (k₁ : ℕ) {k₂ : ℕ} (y : BrauerAlgebra R δ k₂) :
    tensorAlgHom R δ k₁ k₂ (1 ⊗ₜ[R] y) = inrAlgHom R δ k₁ k₂ y := by
  rw [tensorAlgHom_tmul, map_one, one_mul]

variable (R δ) in
/-- Tower strand-addition `R`-algebra homomorphism
`BrauerAlgebra R δ k →ₐ[R] BrauerAlgebra R δ (k + 1)` adjoining a vertical strand on the right via
`BrauerDiagram.addStrand`. -/
@[expose] noncomputable def strandIncl (k : ℕ) :
    BrauerAlgebra R δ k →ₐ[R] BrauerAlgebra R δ (k + 1) :=
  lift (fun D ↦ of (PaperLib.BrauerDiagram.addStrand D))
    (by rw [addStrand_permToBrauer_one, one_def])
    (fun D₁ D₂ ↦ by rw [of_mul_of, composeDiagram_addStrand, middleLoopCount_addStrand])

variable (R δ) in
/-- Unfolding formula for `PaperLib.BrauerAlgebra.strandIncl`. -/
theorem strandIncl_def (k : ℕ) :
    strandIncl R δ k =
      lift (fun D ↦ of (PaperLib.BrauerDiagram.addStrand D))
        (by rw [addStrand_permToBrauer_one, one_def])
        (fun D₁ D₂ ↦ by rw [of_mul_of, composeDiagram_addStrand, middleLoopCount_addStrand]) := rfl

/-- `strandIncl R δ k` sends each diagram basis element `of D` to `of D.addStrand`. -/
@[simp, grind =]
theorem strandIncl_of {k : ℕ} (D : BrauerDiagram k) :
    strandIncl R δ k (of D) = of (PaperLib.BrauerDiagram.addStrand D) :=
  lift_of _ _ _ D

/-- `strandIncl R δ k` coincides with the `(k, 1)` left block inclusion `inlAlgHom R δ k 1`. -/
theorem strandIncl_eq_inlAlgHom {k : ℕ} (x : BrauerAlgebra R δ k) :
    strandIncl R δ k x = inlAlgHom R δ k 1 x :=
  DFunLike.congr_fun (algHom_ext fun D ↦ by simp [addStrand_def]) x

/-- `strandIncl` sends `of (permToBrauer σ)` to the permutation diagram extending `σ` along
`Fin.castSuccEmb`. -/
@[grind =]
theorem strandIncl_permToBrauer {k : ℕ} (σ : Equiv.Perm (Fin k)) :
    strandIncl R δ k (of (permToBrauer σ)) =
      of (permToBrauer (σ.viaFintypeEmbedding Fin.castSuccEmb)) := by
  rw [strandIncl_of, addStrand_permToBrauer]

/-- `strandIncl` sends `of (capCup a b)` to `of (capCup a.castSucc b.castSucc)`. -/
@[grind =]
theorem strandIncl_capCup {k : ℕ} (a b : Fin k) :
    strandIncl R δ k (of (capCup a b)) = of (capCup a.castSucc b.castSucc) := by
  rw [strandIncl_of, addStrand_capCup]

private theorem coeff_lift_mapDomain {k k' : ℕ} (φ : BrauerAlgebra R δ k →ₐ[R] BrauerAlgebra R δ k')
    (g : BrauerDiagram k → BrauerDiagram k') (hφ : ∀ D, φ (of D) = of (g D))
    (x : BrauerAlgebra R δ k) : (φ x).coeff = Finsupp.mapDomain g x.coeff := by
  have hlin : (coeffLinearEquiv R δ k').toLinearMap.comp φ.toLinearMap =
      (Finsupp.lmapDomain R R g).comp (coeffLinearEquiv R δ k).toLinearMap :=
    (basis R δ k).ext fun D ↦ by simp [hφ]
  simpa only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, AlgHom.toLinearMap_apply,
    coeffLinearEquiv_apply, Finsupp.lmapDomain_apply] using DFunLike.congr_fun hlin x

private theorem mem_support_mapDomain_iff_of_injective {α β : Type*} {g : α → β}
    (hg : Function.Injective g) (f : α →₀ R) (a : α) :
    g a ∈ (Finsupp.mapDomain g f).support ↔ a ∈ f.support := by
  rw [Finsupp.mem_support_iff, Finsupp.mapDomain_apply_of_injective hg f a, Finsupp.mem_support_iff]

/-! ### 2. Unconditional injectivity, monoidal coherence, non-surjectivity, and diagram ideals -/

/-- Over every commutative semiring `R`, the horizontal tensor-product algebra map `tensorAlgHom`
is injective (via an explicit `R`-linear retraction on the diagram basis). -/
theorem tensorAlgHom_injective {k₁ k₂ : ℕ} :
    Function.Injective (tensorAlgHom R δ k₁ k₂) := by
  let b := (basis R δ k₁).tensorProduct (basis R δ k₂)
  have hunc : Function.Injective
      (Function.uncurry (PaperLib.BrauerDiagram.tensor (k₁ := k₁) (k₂ := k₂))) :=
    fun ⟨_, _⟩ ⟨_, _⟩ h ↦ Prod.ext_iff.mpr (tensor_eq_tensor_iff.mp h)
  let ret : BrauerAlgebra R δ (k₁ + k₂) →ₗ[R]
      BrauerAlgebra R δ k₁ ⊗[R] BrauerAlgebra R δ k₂ :=
    b.repr.symm.toLinearMap.comp
      ((Finsupp.lcomapDomain (Function.uncurry PaperLib.BrauerDiagram.tensor) hunc).comp
        (coeffLinearEquiv R δ (k₁ + k₂)).toLinearMap)
  have hleft : ret.comp (tensorAlgHom R δ k₁ k₂).toLinearMap = LinearMap.id :=
    b.ext fun ⟨D₁, D₂⟩ ↦ by
      have hcomap : Finsupp.lcomapDomain (R := R)
          (Function.uncurry PaperLib.BrauerDiagram.tensor) hunc
          (Finsupp.single (PaperLib.BrauerDiagram.tensor D₁ D₂) (1 : R)) =
            Finsupp.single (D₁, D₂) 1 := by
        ext ⟨E₁, E₂⟩; simp [Finsupp.single_apply, tensor_eq_tensor_iff]
      simp only [ret, b, LinearMap.comp_apply, AlgHom.toLinearMap_apply,
        Module.Basis.tensorProduct_apply, basis_apply, tensorAlgHom_of_tmul_of,
        LinearEquiv.coe_toLinearMap, coeffLinearEquiv_apply, coeff_of, hcomap,
        Module.Basis.repr_symm_single, one_smul, LinearMap.id_apply]
  have hli : Function.LeftInverse ret (tensorAlgHom R δ k₁ k₂) := fun z ↦ DFunLike.congr_fun hleft z
  exact hli.injective

private theorem injective_of_lift_injective {k k' : ℕ}
    {φ : BrauerAlgebra R δ k →ₐ[R] BrauerAlgebra R δ k'}
    {g : BrauerDiagram k → BrauerDiagram k'} (hg : Function.Injective g)
    (hφ : ∀ D, φ (of D) = of (g D)) : Function.Injective φ := by
  let ret : BrauerAlgebra R δ k' →ₗ[R] BrauerAlgebra R δ k :=
    (coeffLinearEquiv R δ k).symm.toLinearMap.comp
      ((Finsupp.lcomapDomain g hg).comp (coeffLinearEquiv R δ k').toLinearMap)
  have hli : Function.LeftInverse ret φ := fun x ↦ ext <| by
    simp only [ret, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, coeffLinearEquiv_apply,
      coeffLinearEquiv_symm_apply, coeff_ofCoeff, Finsupp.lcomapDomain_apply,
      coeff_lift_mapDomain φ g hφ]
    exact Finsupp.comapDomain_mapDomain g hg x.coeff
  exact hli.injective

/-- Over every commutative semiring `R`, the left block inclusion `inlAlgHom R δ k₁ k₂` is
injective. -/
theorem inlAlgHom_injective {k₁ k₂ : ℕ} : Function.Injective (inlAlgHom R δ k₁ k₂) :=
  injective_of_lift_injective (fun _ _ h ↦ (tensor_eq_tensor_iff.mp h).1) (inlAlgHom_of k₂)

/-- Over every commutative semiring `R`, the right block inclusion `inrAlgHom R δ k₁ k₂` is
injective. -/
theorem inrAlgHom_injective {k₁ k₂ : ℕ} : Function.Injective (inrAlgHom R δ k₁ k₂) :=
  injective_of_lift_injective (fun _ _ h ↦ (tensor_eq_tensor_iff.mp h).2) (inrAlgHom_of k₁)

/-- Over every commutative semiring `R`, the tower strand-addition map `strandIncl R δ k` is
injective. -/
theorem strandIncl_injective {k : ℕ} : Function.Injective (strandIncl R δ k) :=
  injective_of_lift_injective (addStrand_injective k) strandIncl_of

/-- Associativity coherence of `tensorAlgHom` up to `castAlgEquiv R δ (Nat.add_assoc k₁ k₂ k₃)`. -/
theorem tensorAlgHom_assoc {k₁ k₂ k₃ : ℕ}
    (x : BrauerAlgebra R δ k₁) (y : BrauerAlgebra R δ k₂) (z : BrauerAlgebra R δ k₃) :
    castAlgEquiv R δ (Nat.add_assoc k₁ k₂ k₃)
        (tensorAlgHom R δ (k₁ + k₂) k₃ (tensorAlgHom R δ k₁ k₂ (x ⊗ₜ[R] y) ⊗ₜ[R] z)) =
      tensorAlgHom R δ k₁ (k₂ + k₃) (x ⊗ₜ[R] tensorAlgHom R δ k₂ k₃ (y ⊗ₜ[R] z)) := by
  let L : BrauerAlgebra R δ k₁ ⊗[R] (BrauerAlgebra R δ k₂ ⊗[R] BrauerAlgebra R δ k₃) →ₐ[R]
      BrauerAlgebra R δ (k₁ + (k₂ + k₃)) :=
    (castAlgEquiv R δ (Nat.add_assoc k₁ k₂ k₃)).toAlgHom.comp
      ((tensorAlgHom R δ (k₁ + k₂) k₃).comp
        ((Algebra.TensorProduct.map (tensorAlgHom R δ k₁ k₂) (AlgHom.id R _)).comp
          (Algebra.TensorProduct.assoc R R R
            (BrauerAlgebra R δ k₁) (BrauerAlgebra R δ k₂) (BrauerAlgebra R δ k₃)).symm.toAlgHom))
  let M : BrauerAlgebra R δ k₁ ⊗[R] (BrauerAlgebra R δ k₂ ⊗[R] BrauerAlgebra R δ k₃) →ₐ[R]
      BrauerAlgebra R δ (k₁ + (k₂ + k₃)) :=
    (tensorAlgHom R δ k₁ (k₂ + k₃)).comp
      (Algebra.TensorProduct.map (AlgHom.id R _) (tensorAlgHom R δ k₂ k₃))
  have hLM : L = M := by
    refine Algebra.TensorProduct.ext (algHom_ext fun D₁ ↦ ?_)
      (Algebra.TensorProduct.ext (algHom_ext fun D₂ ↦ ?_) (algHom_ext fun D₃ ↦ ?_))
    · change castAlgEquiv R δ (Nat.add_assoc k₁ k₂ k₃)
          (tensorAlgHom R δ (k₁ + k₂) k₃ (tensorAlgHom R δ k₁ k₂ (of D₁ ⊗ₜ[R] 1) ⊗ₜ[R] 1)) =
        tensorAlgHom R δ k₁ (k₂ + k₃) (of D₁ ⊗ₜ[R] tensorAlgHom R δ k₂ k₃ (1 ⊗ₜ[R] 1))
      rw [one_def, one_def, tensorAlgHom_of_tmul_of, tensorAlgHom_of_tmul_of,
        tensorAlgHom_of_tmul_of, tensorAlgHom_of_tmul_of, castAlgEquiv_of, tensor_assoc]
    · change castAlgEquiv R δ (Nat.add_assoc k₁ k₂ k₃)
          (tensorAlgHom R δ (k₁ + k₂) k₃ (tensorAlgHom R δ k₁ k₂ (1 ⊗ₜ[R] of D₂) ⊗ₜ[R] 1)) =
        tensorAlgHom R δ k₁ (k₂ + k₃) (1 ⊗ₜ[R] tensorAlgHom R δ k₂ k₃ (of D₂ ⊗ₜ[R] 1))
      rw [one_def, one_def, tensorAlgHom_of_tmul_of, tensorAlgHom_of_tmul_of,
        tensorAlgHom_of_tmul_of, tensorAlgHom_of_tmul_of, castAlgEquiv_of, tensor_assoc]
    · change castAlgEquiv R δ (Nat.add_assoc k₁ k₂ k₃)
          (tensorAlgHom R δ (k₁ + k₂) k₃ (tensorAlgHom R δ k₁ k₂ (1 ⊗ₜ[R] 1) ⊗ₜ[R] of D₃)) =
        tensorAlgHom R δ k₁ (k₂ + k₃) (1 ⊗ₜ[R] tensorAlgHom R δ k₂ k₃ (1 ⊗ₜ[R] of D₃))
      rw [one_def, one_def, tensorAlgHom_of_tmul_of, tensorAlgHom_of_tmul_of,
        tensorAlgHom_of_tmul_of, tensorAlgHom_of_tmul_of, castAlgEquiv_of,
        permToBrauer_one_tensor_permToBrauer_one,
        ← permToBrauer_one_tensor_permToBrauer_one k₁ k₂, tensor_assoc]
  exact DFunLike.congr_fun hLM (x ⊗ₜ[R] (y ⊗ₜ[R] z))

/-- Adjoining `0` identity strands on the right via `inlAlgHom R δ k 0` is the identity. -/
@[simp, grind =]
theorem inlAlgHom_zero_right {k : ℕ} (x : BrauerAlgebra R δ k) :
    inlAlgHom R δ k 0 x = x := by
  have h : inlAlgHom R δ k 0 = AlgHom.id R (BrauerAlgebra R δ k) :=
    algHom_ext fun D ↦ by rw [inlAlgHom_of, tensor_zero_right, AlgHom.id_apply]
  exact DFunLike.congr_fun h x

/-- Adjoining `0` identity strands on the left via `inrAlgHom R δ 0 k` and casting along
`Nat.zero_add k` is the identity. -/
@[simp, grind =]
theorem castAlgEquiv_inrAlgHom_zero_left {k : ℕ} (x : BrauerAlgebra R δ k) :
    castAlgEquiv R δ (Nat.zero_add k) (inrAlgHom R δ 0 k x) = x := by
  have h : (castAlgEquiv R δ (Nat.zero_add k)).toAlgHom.comp (inrAlgHom R δ 0 k) =
      AlgHom.id R (BrauerAlgebra R δ k) := algHom_ext fun D ↦ by simp
  exact DFunLike.congr_fun h x

/-- Right unit law for `tensorAlgHom`: tensoring on the right with `1 : BrauerAlgebra R δ 0` acts
as the identity on `BrauerAlgebra R δ k`. -/
@[grind =]
theorem tensorAlgHom_zero_right {k : ℕ} (x : BrauerAlgebra R δ k) :
    tensorAlgHom R δ k 0 (x ⊗ₜ[R] 1) = x := by
  rw [tensorAlgHom_tmul_one, inlAlgHom_zero_right]

/-- Left unit law for `tensorAlgHom`: tensoring on the left with `1 : BrauerAlgebra R δ 0` and
transporting along `Nat.zero_add k` acts as the identity on `BrauerAlgebra R δ k`. -/
@[grind =]
theorem tensorAlgHom_zero_left {k : ℕ} (x : BrauerAlgebra R δ k) :
    castAlgEquiv R δ (Nat.zero_add k) (tensorAlgHom R δ 0 k (1 ⊗ₜ[R] x)) = x := by
  rw [tensorAlgHom_one_tmul, castAlgEquiv_inrAlgHom_zero_left]

/-- Over any nontrivial commutative semiring `R`, `of (capCup 0 1)` does not lie in the range of
`tensorAlgHom R δ 1 1`. -/
theorem of_capCup_notMem_range_tensorAlgHom_one_one [Nontrivial R] :
    (of (capCup 0 1) : BrauerAlgebra R δ (1 + 1)) ∉ (tensorAlgHom R δ 1 1).range := by
  rintro ⟨z, hz⟩
  let b := (basis R δ 1).tensorProduct (basis R δ 1)
  let ev : BrauerAlgebra R δ (1 + 1) →ₗ[R] R :=
    (Finsupp.lapply (capCup 0 1)).comp (coeffLinearEquiv R δ (1 + 1)).toLinearMap
  have hne : permToBrauer (1 : Equiv.Perm (Fin (1 + 1))) ≠ capCup 0 1 :=
    permToBrauer_ne_capCup (by decide) 1
  have hzero : ev.comp (tensorAlgHom R δ 1 1).toLinearMap = 0 := b.ext fun ⟨D₁, D₂⟩ ↦ by
    simp only [b, ev, LinearMap.comp_apply, AlgHom.toLinearMap_apply,
      Module.Basis.tensorProduct_apply, basis_apply, tensorAlgHom_of_tmul_of,
      eq_permToBrauer_one_of_le_one D₁ le_rfl, eq_permToBrauer_one_of_le_one D₂ le_rfl,
      permToBrauer_one_tensor_permToBrauer_one, LinearEquiv.coe_toLinearMap,
      coeffLinearEquiv_apply, coeff_of, Finsupp.lapply_apply,
      Finsupp.single_eq_of_ne hne.symm, LinearMap.zero_apply]
  have h0 : (tensorAlgHom R δ 1 1 z).coeff (capCup 0 1) = 0 := by
    simpa only [ev, LinearMap.comp_apply, AlgHom.toLinearMap_apply, LinearEquiv.coe_toLinearMap,
      coeffLinearEquiv_apply, Finsupp.lapply_apply, LinearMap.zero_apply] using
      DFunLike.congr_fun hzero z
  have hz' : tensorAlgHom R δ 1 1 z = of (capCup 0 1) := hz
  have h1 : (of (capCup 0 1) : BrauerAlgebra R δ (1 + 1)).coeff (capCup 0 1) = 1 := by simp
  exact zero_ne_one (h0.symm.trans (by rw [hz', h1]))

/-- Non-surjectivity witness: over any nontrivial commutative semiring `R`, the horizontal tensor
product `tensorAlgHom R δ 1 1` has strictly proper image in `BrauerAlgebra R δ (1 + 1)`. -/
theorem range_tensorAlgHom_one_one_lt_top [Nontrivial R] :
    (tensorAlgHom R δ 1 1).range < ⊤ :=
  lt_top_iff_ne_top.mpr fun htop ↦
    of_capCup_notMem_range_tensorAlgHom_one_one (htop ▸ Algebra.mem_top)

end CastAndTensor

section DiagramIdealCompatibility

variable {R : Type*} [CommRing R] {δ : R}

/-- Over a commutative ring `R`, `strandIncl R δ k` preserves and reflects membership in every
diagram ideal `diagramIdeal _ _ _ j`. -/
@[simp, grind =]
theorem strandIncl_mem_diagramIdeal_iff {k j : ℕ} {x : BrauerAlgebra R δ k} :
    strandIncl R δ k x ∈ diagramIdeal R δ (k + 1) j ↔ x ∈ diagramIdeal R δ k j := by
  rw [mem_diagramIdeal_iff, mem_diagramIdeal_iff,
    coeff_lift_mapDomain (strandIncl R δ k) _ strandIncl_of]
  refine ⟨fun h D hD ↦ ?_, fun h E hE ↦ ?_⟩
  · have hle := h (PaperLib.BrauerDiagram.addStrand D)
      ((mem_support_mapDomain_iff_of_injective (addStrand_injective k) x.coeff D).mpr hD)
    rw [propagatingNumber_addStrand] at hle; omega
  · obtain ⟨D, hD, rfl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support hE)
    have hle := h D hD; rw [propagatingNumber_addStrand]; omega

/-- Diagram-ideal additivity under `tensorAlgHom`: if `x` has at least `j₁` caps and `y` has at
least `j₂` caps, then `tensorAlgHom R δ k₁ k₂ (x ⊗ₜ y)` lies in
`diagramIdeal R δ (k₁ + k₂) (j₁ + j₂)`. -/
theorem tensorAlgHom_tmul_mem_diagramIdeal {k₁ k₂ j₁ j₂ : ℕ}
    {x : BrauerAlgebra R δ k₁} {y : BrauerAlgebra R δ k₂}
    (hx : x ∈ diagramIdeal R δ k₁ j₁) (hy : y ∈ diagramIdeal R δ k₂ j₂) :
    tensorAlgHom R δ k₁ k₂ (x ⊗ₜ[R] y) ∈ diagramIdeal R δ (k₁ + k₂) (j₁ + j₂) := by
  rw [mem_diagramIdeal_iff_mem_span] at hx hy ⊢
  induction hx using Submodule.span_induction with
  | mem u hu =>
    obtain ⟨D₁, hD₁, rfl⟩ := hu
    induction hy using Submodule.span_induction with
    | mem v hv =>
      obtain ⟨D₂, hD₂, rfl⟩ := hv
      rw [tensorAlgHom_of_tmul_of]
      refine Submodule.subset_span ⟨PaperLib.BrauerDiagram.tensor D₁ D₂, ?_, rfl⟩
      simp only [Set.mem_ofPred_eq] at hD₁ hD₂ ⊢
      rw [propagatingNumber_tensor]; omega
    | zero => simp
    | add v₁ v₂ _ _ hv₁ hv₂ =>
      rw [TensorProduct.tmul_add, map_add]; exact Submodule.add_mem _ hv₁ hv₂
    | smul r v _ hv => rw [TensorProduct.tmul_smul, map_smul]; exact Submodule.smul_mem _ r hv
  | zero => simp
  | add u₁ u₂ _ _ hu₁ hu₂ => rw [TensorProduct.add_tmul, map_add]; exact Submodule.add_mem _ hu₁ hu₂
  | smul r u _ hu =>
    rw [TensorProduct.smul_tmul, TensorProduct.tmul_smul, map_smul]
    exact Submodule.smul_mem _ r hu

end DiagramIdealCompatibility

/-! ### 3. The planar Brauer subalgebra and canonical Temperley–Lieb homomorphism -/

section PlanarSubalgebra

variable {R : Type*} [CommSemiring R] {δ : R} {n : ℕ}

private theorem mulCoeff_mem_supported_planar {f g : BrauerDiagram n →₀ R}
    (hf : f ∈ Finsupp.supported R R {D : BrauerDiagram n | D.IsPlanar})
    (hg : g ∈ Finsupp.supported R R {D : BrauerDiagram n | D.IsPlanar}) :
    mulCoeff δ f g ∈ Finsupp.supported R R {D : BrauerDiagram n | D.IsPlanar} := by
  rw [Finsupp.supported_eq_span_single] at hf hg ⊢
  induction hf using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨D₁, hD₁, rfl⟩ := hf
    induction hg using Submodule.span_induction with
    | mem g hg =>
      obtain ⟨D₂, hD₂, rfl⟩ := hg
      rw [mulCoeff_single_single, one_mul, ← Finsupp.smul_single_one]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, hD₁.composeDiagram hD₂, rfl⟩)
    | zero => simp
    | add g₁ g₂ _ _ h₁ h₂ => simpa only [map_add] using Submodule.add_mem _ h₁ h₂
    | smul r g _ h => simpa only [map_smul] using Submodule.smul_mem _ r h
  | zero => simp
  | add f₁ f₂ _ _ h₁ h₂ => simpa only [map_add, LinearMap.add_apply] using Submodule.add_mem _ h₁ h₂
  | smul r f _ h => simpa only [map_smul, LinearMap.smul_apply] using Submodule.smul_mem _ r h

variable (R δ n) in
/-- The **planar Brauer subalgebra** `planarSubalgebra R δ n` of `BrauerAlgebra R δ n`, consisting
of all elements whose diagram-basis support contains only planar Brauer diagrams (`D.IsPlanar`). -/
noncomputable def planarSubalgebra : Subalgebra R (BrauerAlgebra R δ n) where
  carrier := {x | x.coeff ∈ Finsupp.supported R R {D : BrauerDiagram n | D.IsPlanar}}
  mul_mem' hx hy := by rw [Set.mem_ofPred_eq, coeff_mul]; exact mulCoeff_mem_supported_planar hx hy
  one_mem' := by
    rw [Set.mem_ofPred_eq, coeff_one]
    exact Finsupp.single_mem_supported R 1 (isPlanar_permToBrauer_iff.mpr rfl)
  add_mem' hx hy := by rw [Set.mem_ofPred_eq, coeff_add]; exact Submodule.add_mem _ hx hy
  zero_mem' := by rw [Set.mem_ofPred_eq, coeff_zero]; exact Submodule.zero_mem _
  algebraMap_mem' r := by
    rw [Algebra.algebraMap_eq_smul_one, Set.mem_ofPred_eq, coeff_smul, coeff_one]
    exact Submodule.smul_mem _ r
      (Finsupp.single_mem_supported R 1 (isPlanar_permToBrauer_iff.mpr rfl))

/-- An element of `BrauerAlgebra R δ n` lies in `planarSubalgebra R δ n` if and only if every
diagram in its support is planar. -/
@[grind =]
theorem mem_planarSubalgebra_iff {x : BrauerAlgebra R δ n} :
    x ∈ planarSubalgebra R δ n ↔ ∀ D ∈ x.coeff.support, D.IsPlanar := by
  change x.coeff ∈ Finsupp.supported R R {D : BrauerDiagram n | D.IsPlanar} ↔ _
  simp [Finsupp.mem_supported, Set.subset_def]

/-- Every planar Brauer diagram defines a basis element inside `planarSubalgebra R δ n`. -/
theorem of_mem_planarSubalgebra {D : BrauerDiagram n} (hD : D.IsPlanar) :
    (of D : BrauerAlgebra R δ n) ∈ planarSubalgebra R δ n :=
  mem_planarSubalgebra_iff.mpr fun _ hE ↦
    Finset.mem_singleton.mp (Finsupp.support_single_subset (by rwa [coeff_of] at hE)) ▸ hD

/-- Over a nontrivial commutative semiring, `of D` lies in `planarSubalgebra R δ n` if and only if
`D` is planar. -/
@[simp, grind =]
theorem of_mem_planarSubalgebra_iff [Nontrivial R] {D : BrauerDiagram n} :
    (of D : BrauerAlgebra R δ n) ∈ planarSubalgebra R δ n ↔ D.IsPlanar := by
  simp [mem_planarSubalgebra_iff]

variable (R δ n) in
/-- Canonical free `R`-module basis of `planarSubalgebra R δ n` indexed by the subtype
`{D : BrauerDiagram n // D.IsPlanar}` of planar Brauer diagrams. -/
noncomputable def planarBasis :
    Module.Basis {D : BrauerDiagram n // D.IsPlanar} R (planarSubalgebra R δ n) :=
  let e : planarSubalgebra R δ n ≃ₗ[R]
      Finsupp.supported R R {D : BrauerDiagram n | D.IsPlanar} :=
    { toFun := fun x ↦ ⟨x.1.coeff, fun D hD ↦ mem_planarSubalgebra_iff.mp x.2 D hD⟩
      invFun := fun f ↦ ⟨ofCoeff f.1, mem_planarSubalgebra_iff.mpr fun _ hD ↦ f.2 hD⟩
      map_add' := fun x y ↦ Subtype.ext (coeff_add x.1 y.1)
      map_smul' := fun r x ↦ Subtype.ext (coeff_smul r x.1)
      left_inv := fun x ↦ Subtype.ext (ofCoeff_coeff x.1)
      right_inv := fun _ ↦ rfl }
  Module.Basis.ofRepr (e.trans (Finsupp.supportedEquivFinsupp {D : BrauerDiagram n | D.IsPlanar}))

/-- Coercing `planarBasis R δ n D` to `BrauerAlgebra R δ n` yields `of D.1`. -/
@[simp, grind =]
theorem coe_planarBasis_apply (D : {D : BrauerDiagram n // D.IsPlanar}) :
    (planarBasis R δ n D : BrauerAlgebra R δ n) = of D.1 := by
  classical
  change (ofCoeff ((Finsupp.supportedEquivFinsupp
    {E : BrauerDiagram n | E.IsPlanar}).symm (Finsupp.single D 1)).1 : BrauerAlgebra R δ n) =
      of D.1
  rw [Finsupp.supportedEquivFinsupp_symm_single, ofCoeff_single, one_smul]

/-- Coordinates of `x : planarSubalgebra R δ n` in `planarBasis R δ n` read `x.1.coeff`. -/
@[simp, grind =]
theorem planarBasis_repr_apply (x : planarSubalgebra R δ n)
    (D : {D : BrauerDiagram n // D.IsPlanar}) :
    (planarBasis R δ n).repr x D = x.1.coeff D.1 := by
  rw [planarBasis]; rfl

/-- `planarSubalgebra R δ n` is a free `R`-module. -/
instance instModuleFreePlanarSubalgebra : Module.Free R (planarSubalgebra R δ n) :=
  .of_basis (planarBasis R δ n)

/-- `planarSubalgebra R δ n` is a finitely generated `R`-module. -/
instance instModuleFinitePlanarSubalgebra : Module.Finite R (planarSubalgebra R δ n) :=
  .of_basis (planarBasis R δ n)

variable (R δ n) in
/-- Over any commutative semiring `R` satisfying `StrongRankCondition`, the planar Brauer
subalgebra on `n` strands is free of rank `catalan n`. -/
@[simp]
theorem finrank_planarSubalgebra [StrongRankCondition R] :
    Module.finrank R (planarSubalgebra R δ n) = catalan n := by
  rw [Module.finrank_eq_card_basis (planarBasis R δ n), card_isPlanar]

/-- `inlAlgHom` preserves and reflects membership in `planarSubalgebra`. -/
@[simp, grind =]
theorem inlAlgHom_mem_planarSubalgebra_iff {k₁ k₂ : ℕ} {x : BrauerAlgebra R δ k₁} :
    inlAlgHom R δ k₁ k₂ x ∈ planarSubalgebra R δ (k₁ + k₂) ↔ x ∈ planarSubalgebra R δ k₁ := by
  let g : BrauerDiagram k₁ → BrauerDiagram (k₁ + k₂) :=
    fun D₁ ↦ PaperLib.BrauerDiagram.tensor D₁ (permToBrauer 1)
  have hinj : Function.Injective g := fun _ _ h ↦ (tensor_eq_tensor_iff.mp h).1
  rw [mem_planarSubalgebra_iff, mem_planarSubalgebra_iff,
    coeff_lift_mapDomain (inlAlgHom R δ k₁ k₂) g (inlAlgHom_of k₂)]
  refine ⟨fun h D₁ hD₁ ↦ (isPlanar_tensor_iff.mp (h _
    ((mem_support_mapDomain_iff_of_injective hinj x.coeff D₁).mpr hD₁))).1, fun h E hE ↦ ?_⟩
  obtain ⟨D₁, hD₁, rfl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support hE)
  exact isPlanar_tensor_iff.mpr ⟨h D₁ hD₁, isPlanar_permToBrauer_iff.mpr rfl⟩

/-- `inrAlgHom` preserves and reflects membership in `planarSubalgebra`. -/
@[simp, grind =]
theorem inrAlgHom_mem_planarSubalgebra_iff {k₁ k₂ : ℕ} {y : BrauerAlgebra R δ k₂} :
    inrAlgHom R δ k₁ k₂ y ∈ planarSubalgebra R δ (k₁ + k₂) ↔ y ∈ planarSubalgebra R δ k₂ := by
  let g : BrauerDiagram k₂ → BrauerDiagram (k₁ + k₂) :=
    fun D₂ ↦ PaperLib.BrauerDiagram.tensor (permToBrauer 1) D₂
  have hinj : Function.Injective g := fun _ _ h ↦ (tensor_eq_tensor_iff.mp h).2
  rw [mem_planarSubalgebra_iff, mem_planarSubalgebra_iff,
    coeff_lift_mapDomain (inrAlgHom R δ k₁ k₂) g (inrAlgHom_of k₁)]
  refine ⟨fun h D₂ hD₂ ↦ (isPlanar_tensor_iff.mp (h _
    ((mem_support_mapDomain_iff_of_injective hinj y.coeff D₂).mpr hD₂))).2, fun h E hE ↦ ?_⟩
  obtain ⟨D₂, hD₂, rfl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support hE)
  exact isPlanar_tensor_iff.mpr ⟨isPlanar_permToBrauer_iff.mpr rfl, h D₂ hD₂⟩

/-- `tensorAlgHom` maps pure tensors of planar elements into `planarSubalgebra`. -/
theorem tensorAlgHom_tmul_mem_planarSubalgebra {k₁ k₂ : ℕ}
    {x : BrauerAlgebra R δ k₁} {y : BrauerAlgebra R δ k₂}
    (hx : x ∈ planarSubalgebra R δ k₁) (hy : y ∈ planarSubalgebra R δ k₂) :
    tensorAlgHom R δ k₁ k₂ (x ⊗ₜ[R] y) ∈ planarSubalgebra R δ (k₁ + k₂) := by
  rw [tensorAlgHom_tmul]
  exact (planarSubalgebra R δ (k₁ + k₂)).mul_mem
    (inlAlgHom_mem_planarSubalgebra_iff.mpr hx) (inrAlgHom_mem_planarSubalgebra_iff.mpr hy)

/-- Every element in the tensor product of planar subalgebras maps under `tensorAlgHom` into
`planarSubalgebra R δ (k₁ + k₂)`. -/
theorem tensorAlgHom_mem_planarSubalgebra {k₁ k₂ : ℕ}
    (z : planarSubalgebra R δ k₁ ⊗[R] planarSubalgebra R δ k₂) :
    tensorAlgHom R δ k₁ k₂
      (Algebra.TensorProduct.map (planarSubalgebra R δ k₁).val
        (planarSubalgebra R δ k₂).val z) ∈ planarSubalgebra R δ (k₁ + k₂) := by
  refine TensorProduct.inductionOn z
    (fun x y ↦ tensorAlgHom_tmul_mem_planarSubalgebra x.2 y.2) (fun u v hu hv ↦ ?_)
  rw [map_add, map_add]; exact (planarSubalgebra R δ (k₁ + k₂)).add_mem hu hv

/-- `strandIncl` preserves and reflects membership in `planarSubalgebra`. -/
@[simp, grind =]
theorem strandIncl_mem_planarSubalgebra_iff {x : BrauerAlgebra R δ n} :
    strandIncl R δ n x ∈ planarSubalgebra R δ (n + 1) ↔ x ∈ planarSubalgebra R δ n := by
  rw [strandIncl_eq_inlAlgHom, inlAlgHom_mem_planarSubalgebra_iff]

/-- Over any nontrivial commutative semiring `R` and for `2 ≤ n`, the adjacent crossing
`of (permToBrauer (Equiv.swap ⟨0, _⟩ ⟨1, _⟩))` does not lie in `planarSubalgebra R δ n`. -/
theorem of_permToBrauer_swap_notMem_planarSubalgebra [Nontrivial R] (hn : 2 ≤ n) :
    (of (permToBrauer (Equiv.swap ⟨0, by omega⟩ ⟨1, by omega⟩)) : BrauerAlgebra R δ n) ∉
      planarSubalgebra R δ n := by
  rw [of_mem_planarSubalgebra_iff, isPlanar_permToBrauer_iff]
  intro hswap
  have h0 := congrArg (fun σ : Equiv.Perm (Fin n) ↦ (σ ⟨0, by omega⟩ : ℕ)) hswap
  rw [Equiv.swap_apply_left, Equiv.Perm.one_apply] at h0; dsimp only at h0; omega

/-- Properness witness: over any nontrivial commutative semiring `R`, `planarSubalgebra R δ n` is
a strictly proper subalgebra of `BrauerAlgebra R δ n` whenever `2 ≤ n`. -/
theorem planarSubalgebra_lt_top [Nontrivial R] (hn : 2 ≤ n) :
    planarSubalgebra R δ n < ⊤ :=
  lt_top_iff_ne_top.mpr fun htop ↦
    of_permToBrauer_swap_notMem_planarSubalgebra hn (htop ▸ Algebra.mem_top)

private theorem of_capCup_mul_mul_of_capCup_adj {a b c : Fin n} (hab : a ≠ b) (hcb : c ≠ b)
    (hca : c ≠ a) :
    (of (capCup a b) * of (capCup b c) * of (capCup a b) : BrauerAlgebra R δ n) =
      of (capCup a b) := by
  rw [mul_assoc,
    of_mul_of_of_middleLoopCount_eq_zero (middleLoopCount_capCup_capCup_left_of_ne hca.symm b),
    of_mul_of_of_middleLoopCount_eq_zero
      (middleLoopCount_capCup_composeDiagram_capCup_capCup hcb hca),
    composeDiagram_capCup_capCup_capCup hab]

variable (R δ n) in
/-- Canonical `R`-algebra homomorphism `TemperleyLieb R δ n →ₐ[R] BrauerAlgebra R δ n` sending each
Temperley–Lieb generator `TemperleyLieb.e δ i` (`i : Fin (n - 1)`) to the adjacent cap-cup diagram
`of (capCup ⟨i.1, _⟩ ⟨i.1 + 1, _⟩)`. -/
noncomputable def temperleyLiebToBrauer :
    TemperleyLieb R δ n →ₐ[R] BrauerAlgebra R δ n :=
  TemperleyLieb.lift
    (fun i : Fin (n - 1) ↦ of (capCup ⟨i.1, by omega⟩ ⟨i.1 + 1, by omega⟩))
    (fun _ ↦ of_capCup_mul_of_capCup (Fin.ne_of_val_ne (by dsimp only; omega)))
    (fun {i j} hadj ↦ by
      rcases hadj with hij | hji
      · have hja : (⟨(j : ℕ), by omega⟩ : Fin n) = ⟨(i : ℕ) + 1, by omega⟩ := Fin.ext hij.symm
        rw [hja]
        exact of_capCup_mul_mul_of_capCup_adj (Fin.ne_of_val_ne (by dsimp only; omega))
          (Fin.ne_of_val_ne (by dsimp only; omega)) (Fin.ne_of_val_ne (by dsimp only; omega))
      · have hia : (⟨(i : ℕ), by omega⟩ : Fin n) = ⟨(j : ℕ) + 1, by omega⟩ := Fin.ext hji.symm
        have hcomm₁ : capCup (⟨(j : ℕ) + 1, by omega⟩ : Fin n) ⟨(i : ℕ) + 1, by omega⟩ =
            capCup ⟨(i : ℕ) + 1, by omega⟩ ⟨(j : ℕ) + 1, by omega⟩ := capCup_comm _ _
        have hcomm₂ : capCup (⟨(j : ℕ), by omega⟩ : Fin n) ⟨(j : ℕ) + 1, by omega⟩ =
            capCup ⟨(j : ℕ) + 1, by omega⟩ ⟨(j : ℕ), by omega⟩ := capCup_comm _ _
        rw [hia, hcomm₁, hcomm₂]
        exact of_capCup_mul_mul_of_capCup_adj (Fin.ne_of_val_ne (by dsimp only; omega))
          (Fin.ne_of_val_ne (by dsimp only; omega)) (Fin.ne_of_val_ne (by dsimp only; omega)))
    (fun {i j} hdist ↦ by
      have hac : (⟨(i : ℕ), by omega⟩ : Fin n) ≠ ⟨(j : ℕ), by omega⟩ :=
        Fin.ne_of_val_ne (by dsimp only; omega)
      have had : (⟨(i : ℕ), by omega⟩ : Fin n) ≠ ⟨(j : ℕ) + 1, by omega⟩ :=
        Fin.ne_of_val_ne (by dsimp only; omega)
      have hbc : (⟨(i : ℕ) + 1, by omega⟩ : Fin n) ≠ ⟨(j : ℕ), by omega⟩ :=
        Fin.ne_of_val_ne (by dsimp only; omega)
      have hbd : (⟨(i : ℕ) + 1, by omega⟩ : Fin n) ≠ ⟨(j : ℕ) + 1, by omega⟩ :=
        Fin.ne_of_val_ne (by dsimp only; omega)
      rw [of_mul_of_of_middleLoopCount_eq_zero
          (middleLoopCount_capCup_capCup_of_disjoint hac had hbc hbd),
        of_mul_of_of_middleLoopCount_eq_zero
          (middleLoopCount_capCup_capCup_of_disjoint hac.symm hbc.symm had.symm hbd.symm),
        composeDiagram_capCup_capCup_comm hac had hbc hbd])

/-- `temperleyLiebToBrauer` maps `TemperleyLieb.e δ i` to the adjacent cap-cup generator
`of (capCup ⟨i.1, _⟩ ⟨i.1 + 1, _⟩)`. -/
@[simp, grind =]
theorem temperleyLiebToBrauer_e (i : Fin (n - 1)) :
    temperleyLiebToBrauer R δ n (TemperleyLieb.e δ i) =
      of (capCup ⟨i.1, by omega⟩ ⟨i.1 + 1, by omega⟩) :=
  TemperleyLieb.lift_e _ _ _ _ i

/-- Every element in the image of `temperleyLiebToBrauer` lies in `planarSubalgebra R δ n`. -/
theorem temperleyLiebToBrauer_mem_planarSubalgebra (x : TemperleyLieb R δ n) :
    temperleyLiebToBrauer R δ n x ∈ planarSubalgebra R δ n := by
  induction x using TemperleyLieb.induction with
  | e i =>
    rw [temperleyLiebToBrauer_e]
    exact of_mem_planarSubalgebra
      ((isPlanar_capCup_iff (Fin.ne_of_val_ne (by dsimp only; omega))).mpr (Or.inl rfl))
  | algebraMap r => rw [AlgHom.commutes]; exact (planarSubalgebra R δ n).algebraMap_mem r
  | add x y hx hy => rw [map_add]; exact (planarSubalgebra R δ n).add_mem hx hy
  | mul x y hx hy => rw [map_mul]; exact (planarSubalgebra R δ n).mul_mem hx hy

variable (R δ n) in
/-- Corestriction of `temperleyLiebToBrauer` to `planarSubalgebra R δ n`. -/
noncomputable def temperleyLiebToPlanar :
    TemperleyLieb R δ n →ₐ[R] planarSubalgebra R δ n :=
  (temperleyLiebToBrauer R δ n).codRestrict (planarSubalgebra R δ n)
    temperleyLiebToBrauer_mem_planarSubalgebra

/-- Coercing `temperleyLiebToPlanar R δ n x` to `BrauerAlgebra R δ n` yields
`temperleyLiebToBrauer R δ n x`. -/
@[simp, grind =]
theorem coe_temperleyLiebToPlanar (x : TemperleyLieb R δ n) :
    (temperleyLiebToPlanar R δ n x : BrauerAlgebra R δ n) = temperleyLiebToBrauer R δ n x := by
  rw [temperleyLiebToPlanar]; rfl

/-- Evaluation of `temperleyLiebToPlanar` on `TemperleyLieb.e δ i` after coercion to
`BrauerAlgebra R δ n`. -/
theorem temperleyLiebToPlanar_e (i : Fin (n - 1)) :
    (temperleyLiebToPlanar R δ n (TemperleyLieb.e δ i) : BrauerAlgebra R δ n) =
      of (capCup ⟨i.1, by omega⟩ ⟨i.1 + 1, by omega⟩) :=
  temperleyLiebToBrauer_e i

/-- `temperleyLiebToBrauer` intertwines `TemperleyLieb.strandIncl` with `BrauerAlgebra.strandIncl`.
-/
@[simp, grind =]
theorem temperleyLiebToBrauer_strandIncl (x : TemperleyLieb R δ (n + 1)) :
    temperleyLiebToBrauer R δ (n + 2) (TemperleyLieb.strandIncl x) =
      strandIncl R δ (n + 1) (temperleyLiebToBrauer R δ (n + 1) x) := by
  have h : (temperleyLiebToBrauer R δ (n + 2)).comp TemperleyLieb.strandIncl =
      (strandIncl R δ (n + 1)).comp (temperleyLiebToBrauer R δ (n + 1)) :=
    TemperleyLieb.hom_ext fun i ↦ by
      simp only [AlgHom.comp_apply, TemperleyLieb.strandIncl_e, temperleyLiebToBrauer_e,
        strandIncl_capCup]; rfl
  exact DFunLike.congr_fun h x

end PlanarSubalgebra

end BrauerAlgebra

/-! ### 4. Three-strand Temperley–Lieb basis and low-strand planar Brauer isomorphism -/

namespace BrauerDiagram

open TauCeti TauCeti.BrauerDiagram

private def threePlanarDiagram : Fin 5 → BrauerDiagram 3
  | ⟨0, _⟩ => permToBrauer 1
  | ⟨1, _⟩ => capCup 0 1
  | ⟨2, _⟩ => capCup 1 2
  | ⟨3, _⟩ => composeDiagram (capCup 0 1) (capCup 1 2)
  | ⟨4, _⟩ => composeDiagram (capCup 1 2) (capCup 0 1)

private theorem isPlanar_threePlanarDiagram (i : Fin 5) : (threePlanarDiagram i).IsPlanar := by
  have h01 : (capCup (0 : Fin 3) 1).IsPlanar := (isPlanar_capCup_iff (by decide)).mpr (Or.inl rfl)
  have h12 : (capCup (1 : Fin 3) 2).IsPlanar := (isPlanar_capCup_iff (by decide)).mpr (Or.inl rfl)
  fin_cases i
  exacts [isPlanar_permToBrauer_iff.mpr rfl, h01, h12, h01.composeDiagram h12,
    h12.composeDiagram h01]

private def threePlanarSignature (D : BrauerDiagram 3) :
    (Fin 3 ⊕ Fin 3) × (Fin 3 ⊕ Fin 3) :=
  (D.val (Sum.inl 0), D.val (Sum.inr 0))

private theorem threePlanarDiagram_injective : Function.Injective threePlanarDiagram := by
  have hτ0 : (Equiv.swap (0 : Fin 3) 1 * Equiv.swap 1 2).symm 0 = 2 := by decide
  have hr0 : (1 : Equiv.Perm (Fin 3)).symm 0 = 0 := rfl
  have hs0 : threePlanarSignature (threePlanarDiagram 0) = (Sum.inr 0, Sum.inl 0) := by
    simp [threePlanarSignature, threePlanarDiagram, Equiv.Perm.one_def]
  have hs1 : threePlanarSignature (threePlanarDiagram 1) = (Sum.inl 1, Sum.inr 1) :=
    Prod.ext (capCup_val_inl_left (by decide)) (capCup_val_inr_left (by decide))
  have hs2 : threePlanarSignature (threePlanarDiagram 2) = (Sum.inr 0, Sum.inl 0) :=
    Prod.ext (capCup_val_inl_of_ne (by decide) (by decide))
      (capCup_val_inr_of_ne (by decide) (by decide))
  have hs02 : threePlanarDiagram 0 ≠ threePlanarDiagram 2 := fun h ↦ by
    have hv := congrArg (fun D : BrauerDiagram 3 ↦ D.val (Sum.inl 1)) h
    rw [show (threePlanarDiagram 0).val (Sum.inl 1) = Sum.inr 1 by
      simp [threePlanarDiagram, Equiv.Perm.one_def],
      show (threePlanarDiagram 2).val (Sum.inl 1) = Sum.inl 2 from
      capCup_val_inl_left (by decide)] at hv
    exact absurd hv (by decide)
  have hs3 : threePlanarSignature (threePlanarDiagram 3) = (Sum.inr 2, Sum.inr 1) := by
    refine Prod.ext ?_ ?_
    · change (composeDiagram (capCup (0 : Fin 3) 1) (capCup 1 2)).val (Sum.inl 0) = Sum.inr 2
      rw [composeDiagram_capCup_capCup_eq_relabel_right (by decide), relabel_val_inl, hτ0,
        capCup_val_inl_of_ne (by decide) (by decide), Sum.map_inr, Equiv.Perm.one_apply]
    · change (composeDiagram (capCup (0 : Fin 3) 1) (capCup 1 2)).val (Sum.inr 0) = Sum.inr 1
      rw [composeDiagram_capCup_capCup_eq_relabel_right (by decide), relabel_val_inr, hr0,
        capCup_val_inr_left (by decide), Sum.map_inr, Equiv.Perm.one_apply]
  have hs4 : threePlanarSignature (threePlanarDiagram 4) = (Sum.inl 1, Sum.inl 2) := by
    refine Prod.ext ?_ ?_
    · change (composeDiagram (capCup (1 : Fin 3) 2) (capCup 0 1)).val (Sum.inl 0) = Sum.inl 1
      rw [composeDiagram_capCup_capCup_eq_relabel_left (by decide), relabel_val_inl, hr0,
        capCup_val_inl_left (by decide), Sum.map_inl, Equiv.Perm.one_apply]
    · change (composeDiagram (capCup (1 : Fin 3) 2) (capCup 0 1)).val (Sum.inr 0) = Sum.inl 2
      rw [composeDiagram_capCup_capCup_eq_relabel_left (by decide), relabel_val_inr, hτ0,
        capCup_val_inr_of_ne (by decide) (by decide), Sum.map_inl, Equiv.Perm.one_apply]
  let sigVec : Fin 5 → (Fin 3 ⊕ Fin 3) × (Fin 3 ⊕ Fin 3)
    | ⟨0, _⟩ => (Sum.inr 0, Sum.inl 0)
    | ⟨1, _⟩ => (Sum.inl 1, Sum.inr 1)
    | ⟨2, _⟩ => (Sum.inr 0, Sum.inl 0)
    | ⟨3, _⟩ => (Sum.inr 2, Sum.inr 1)
    | ⟨4, _⟩ => (Sum.inl 1, Sum.inl 2)
  have hsig_eq : ∀ k : Fin 5, threePlanarSignature (threePlanarDiagram k) = sigVec k := fun k ↦ by
    fin_cases k; exacts [hs0, hs1, hs2, hs3, hs4]
  intro i j hij
  have hsig : sigVec i = sigVec j := (hsig_eq i).symm.trans ((congrArg _ hij).trans (hsig_eq j))
  fin_cases i <;> fin_cases j <;> first
    | rfl | exact absurd hij hs02 | exact absurd hij.symm hs02 | exact absurd hsig (by decide)

private noncomputable def finFiveEquivPlanarThree : Fin 5 ≃ {D : BrauerDiagram 3 // D.IsPlanar} :=
  let f : Fin 5 → {D : BrauerDiagram 3 // D.IsPlanar} :=
    fun i ↦ ⟨threePlanarDiagram i, isPlanar_threePlanarDiagram i⟩
  have hf_inj : Function.Injective f :=
    fun _ _ h ↦ threePlanarDiagram_injective (congrArg Subtype.val h)
  have hcard : Fintype.card (Fin 5) = Fintype.card {D : BrauerDiagram 3 // D.IsPlanar} := by
    rw [Fintype.card_fin, card_isPlanar, catalan_three]
  Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hf_inj, hcard⟩)

private theorem coe_finFiveEquivPlanarThree_apply (i : Fin 5) :
    (finFiveEquivPlanarThree i : BrauerDiagram 3) = threePlanarDiagram i := rfl

end BrauerDiagram

namespace TemperleyLieb

open TauCeti TauCeti.BrauerDiagram TauCeti.BrauerAlgebra TauCeti.TemperleyLieb
open PaperLib.BrauerDiagram PaperLib.BrauerAlgebra

/-- Standard five Catalan monomials `(1, e δ 0, e δ 1, e δ 0 * e δ 1, e δ 1 * e δ 0)` in
`TemperleyLieb R δ 3`, indexed by `Fin 5`. -/
@[expose] def threeStrandMonomial (R : Type*) [CommSemiring R] (δ : R) :
    Fin 5 → TemperleyLieb R δ 3
  | ⟨0, _⟩ => 1
  | ⟨1, _⟩ => e δ 0
  | ⟨2, _⟩ => e δ 1
  | ⟨3, _⟩ => e δ 0 * e δ 1
  | ⟨4, _⟩ => e δ 1 * e δ 0

private theorem temperleyLiebToPlanar_threeStrandMonomial {R : Type*} [CommSemiring R]
    (δ : R) (i : Fin 5) :
    temperleyLiebToPlanar R δ 3 (threeStrandMonomial R δ i) =
      planarBasis R δ 3 (PaperLib.BrauerDiagram.finFiveEquivPlanarThree i) := by
  apply Subtype.ext
  rw [coe_temperleyLiebToPlanar, coe_planarBasis_apply,
    PaperLib.BrauerDiagram.coe_finFiveEquivPlanarThree_apply]
  fin_cases i
  · dsimp only [threeStrandMonomial, PaperLib.BrauerDiagram.threePlanarDiagram]
    rw [map_one, one_def]
  · exact temperleyLiebToBrauer_e (R := R) (δ := δ) (n := 3) 0
  · exact temperleyLiebToBrauer_e (R := R) (δ := δ) (n := 3) 1
  · dsimp only [threeStrandMonomial, PaperLib.BrauerDiagram.threePlanarDiagram]
    rw [map_mul, temperleyLiebToBrauer_e, temperleyLiebToBrauer_e]
    exact of_mul_of_of_middleLoopCount_eq_zero
      (middleLoopCount_capCup_capCup_right_of_ne (by decide) 1)
  · dsimp only [threeStrandMonomial, PaperLib.BrauerDiagram.threePlanarDiagram]
    rw [map_mul, temperleyLiebToBrauer_e, temperleyLiebToBrauer_e]
    exact of_mul_of_of_middleLoopCount_eq_zero
      (middleLoopCount_capCup_capCup_left_of_ne (by decide) 1)

private theorem range_threeStrandMonomial {R : Type*} [CommSemiring R] (δ : R) :
    Set.range (threeStrandMonomial R δ) = catalanMonomialsThree (R := R) δ := by
  ext x; rw [Set.mem_range, catalanMonomialsThree_def]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  refine ⟨fun ⟨i, hi⟩ ↦ by subst hi; fin_cases i <;> simp [threeStrandMonomial], ?_⟩
  rintro (rfl | rfl | rfl | rfl | rfl)
  exacts [⟨0, rfl⟩, ⟨1, rfl⟩, ⟨2, rfl⟩, ⟨3, rfl⟩, ⟨4, rfl⟩]

/-- Canonical free `R`-module basis `(1, e δ 0, e δ 1, e δ 0 * e δ 1, e δ 1 * e δ 0)` of the
three-strand Temperley–Lieb algebra `TemperleyLieb R δ 3` over any commutative semiring `R`. -/
noncomputable def threeStrandBasis (R : Type*) [CommSemiring R] (δ : R) :
    Module.Basis (Fin 5) R (TemperleyLieb R δ 3) :=
  Module.Basis.mk (v := threeStrandMonomial R δ)
    (by
      have hb := ((planarBasis R δ 3).reindex
        PaperLib.BrauerDiagram.finFiveEquivPlanarThree.symm).linearIndependent
      have hcomp :
          ((temperleyLiebToPlanar R δ 3).toLinearMap ∘ threeStrandMonomial R δ) =
            ⇑((planarBasis R δ 3).reindex
              PaperLib.BrauerDiagram.finFiveEquivPlanarThree.symm) := by
        ext i; simp [Function.comp_apply, temperleyLiebToPlanar_threeStrandMonomial]
      rw [← hcomp] at hb
      exact LinearIndependent.of_comp (temperleyLiebToPlanar R δ 3).toLinearMap hb)
    (by rw [range_threeStrandMonomial, span_catalanMonomialsThree])

/-- `threeStrandBasis R δ` evaluates to `threeStrandMonomial R δ`. -/
@[simp, grind =]
theorem threeStrandBasis_apply {R : Type*} [CommSemiring R] (δ : R) (i : Fin 5) :
    threeStrandBasis R δ i = threeStrandMonomial R δ i :=
  Module.Basis.mk_apply _ _ i

/-- `TemperleyLieb R δ 3` is a free `R`-module over every commutative semiring `R`. -/
scoped instance instModuleFreeThree {R : Type*} [CommSemiring R] (δ : R) :
    Module.Free R (TemperleyLieb R δ 3) :=
  Module.Free.of_basis (threeStrandBasis R δ)

/-- `TemperleyLieb R δ 3` is a finitely generated `R`-module over every commutative semiring `R`. -/
scoped instance instModuleFiniteThree {R : Type*} [CommSemiring R] (δ : R) :
    Module.Finite R (TemperleyLieb R δ 3) :=
  Module.Finite.of_basis (threeStrandBasis R δ)

/-- Over any commutative semiring `R` satisfying `StrongRankCondition`, `TemperleyLieb R δ 3` has
finite rank `5` (`= catalan 3`). -/
@[simp]
theorem finrank_threeStrand {R : Type*} [CommSemiring R] [StrongRankCondition R] (δ : R) :
    Module.finrank R (TemperleyLieb R δ 3) = 5 := by
  rw [Module.finrank_eq_card_basis (threeStrandBasis R δ), Fintype.card_fin]

end TemperleyLieb

namespace BrauerAlgebra

open TauCeti TauCeti.BrauerDiagram TauCeti.BrauerAlgebra PaperLib.BrauerDiagram

section LowStrandEquiv

variable {R : Type*} [CommSemiring R] {δ : R}

private theorem temperleyLiebToPlanar_bijective_of_le_one {n : ℕ} (hn : n ≤ 1) :
    Function.Bijective (temperleyLiebToPlanar R δ n) := by
  have heq_unit : ∀ z : BrauerAlgebra R δ n, z = z.coeff (permToBrauer 1) • 1 := fun z ↦
    ext <| Finsupp.ext fun D ↦ by
      rw [eq_permToBrauer_one_of_le_one D hn, coeff_smul, coeff_one, Finsupp.smul_single_one,
        Finsupp.single_eq_same]
  let evalOne : planarSubalgebra R δ n →ₐ[R] R :=
    { toFun := fun y ↦ y.1.coeff (permToBrauer 1)
      map_one' := by simp [coeff_one]
      map_mul' := fun y₁ y₂ ↦ by
        change (y₁.1 * y₂.1).coeff (permToBrauer 1) = _
        conv_lhs => rw [heq_unit y₁.1, heq_unit y₂.1]
        rw [smul_mul_smul_comm, one_mul, coeff_smul, coeff_one, Finsupp.smul_single_one,
          Finsupp.single_eq_same]
      map_zero' := by simp
      map_add' := fun y₁ y₂ ↦ by simp
      commutes' := fun r ↦ by
        change (algebraMap R (BrauerAlgebra R δ n) r).coeff (permToBrauer 1) = r
        rw [Algebra.algebraMap_eq_smul_one, coeff_smul, coeff_one, Finsupp.smul_single_one,
          Finsupp.single_eq_same] }
  let inv := (TemperleyLieb.algEquivOfLeOne δ hn).symm.toAlgHom.comp evalOne
  have hleft : inv.comp (temperleyLiebToPlanar R δ n) = AlgHom.id R _ :=
    TemperleyLieb.hom_ext fun i ↦ absurd i.isLt (by omega)
  refine Function.bijective_iff_has_inverse.mpr
    ⟨inv, fun x ↦ DFunLike.congr_fun hleft x, fun y ↦ Subtype.ext ?_⟩
  have hinv_y : inv y = algebraMap R (TemperleyLieb R δ n) (y.1.coeff (permToBrauer 1)) :=
    TemperleyLieb.algEquivOfLeOne_symm_apply δ hn (y.1.coeff (permToBrauer 1))
  rw [coe_temperleyLiebToPlanar, hinv_y, AlgHom.commutes, Algebra.algebraMap_eq_smul_one]
  exact (heq_unit y.1).symm

private theorem temperleyLiebToPlanar_bijective_two :
    Function.Bijective (temperleyLiebToPlanar R δ 2) := by
  let twoPlanar : Fin 2 → {D : BrauerDiagram 2 // D.IsPlanar}
    | ⟨0, _⟩ => ⟨permToBrauer 1, isPlanar_permToBrauer_iff.mpr rfl⟩
    | ⟨1, _⟩ => ⟨capCup 0 1, (isPlanar_capCup_iff (by decide)).mpr (Or.inl rfl)⟩
  have htwo_bij : Function.Bijective twoPlanar := by
    refine ⟨fun i j hij ↦ ?_, fun ⟨D, hD⟩ ↦ ?_⟩
    · fin_cases i <;> fin_cases j
      · rfl
      · exact absurd (congrArg Subtype.val hij) (permToBrauer_ne_capCup (by decide) 1)
      · exact absurd (congrArg Subtype.val hij).symm (permToBrauer_ne_capCup (by decide) 1)
      · rfl
    · rcases D.eq_permToBrauer_one_or_eq_permToBrauer_swap_or_eq_capCup with rfl | rfl | rfl
      · exact ⟨0, rfl⟩
      · exact absurd (congrArg (fun σ : Equiv.Perm (Fin 2) ↦ σ 0) (isPlanar_permToBrauer_iff.mp hD))
          (by decide)
      · exact ⟨1, rfl⟩
  let bTL := TemperleyLieb.twoStrandBasis R δ
  let bPl := (planarBasis R δ 2).reindex (Equiv.ofBijective twoPlanar htwo_bij).symm
  let linEq := bTL.equiv bPl (Equiv.refl _)
  have hlin : (temperleyLiebToPlanar R δ 2).toLinearMap = linEq.toLinearMap :=
    bTL.ext fun i ↦ Subtype.ext <| by
      rw [AlgHom.toLinearMap_apply, LinearEquiv.coe_toLinearMap, Module.Basis.equiv_apply,
        Equiv.refl_apply]
      fin_cases i <;> simp [bTL, bPl, twoPlanar, one_def]
  exact (funext fun x ↦ DFunLike.congr_fun hlin x : ⇑(temperleyLiebToPlanar R δ 2) = ⇑linEq) ▸
    linEq.bijective

private theorem temperleyLiebToPlanar_bijective_three :
    Function.Bijective (temperleyLiebToPlanar R δ 3) := by
  let bTL := PaperLib.TemperleyLieb.threeStrandBasis R δ
  let bPl := (planarBasis R δ 3).reindex finFiveEquivPlanarThree.symm
  let linEq := bTL.equiv bPl (Equiv.refl _)
  have hlin : (temperleyLiebToPlanar R δ 3).toLinearMap = linEq.toLinearMap :=
    bTL.ext fun i ↦ by
      change temperleyLiebToPlanar R δ 3 (bTL i) = bTL.equiv bPl (Equiv.refl _) (bTL i)
      rw [Module.Basis.equiv_apply, Equiv.refl_apply]
      simp [bTL, bPl, PaperLib.TemperleyLieb.temperleyLiebToPlanar_threeStrandMonomial]
  exact (funext fun x ↦ DFunLike.congr_fun hlin x : ⇑(temperleyLiebToPlanar R δ 3) = ⇑linEq) ▸
    linEq.bijective

/-- For every `n ≤ 3` and every commutative semiring `R`, `temperleyLiebToPlanar R δ n` is
bijective. -/
theorem temperleyLiebToPlanar_bijective_of_le_three {n : ℕ} (hn : n ≤ 3) :
    Function.Bijective (temperleyLiebToPlanar R δ n) := by
  by_cases h1 : n ≤ 1
  · exact temperleyLiebToPlanar_bijective_of_le_one h1
  · by_cases h2 : n = 2
    · subst h2; exact temperleyLiebToPlanar_bijective_two
    · obtain rfl : n = 3 := by omega
      exact temperleyLiebToPlanar_bijective_three

variable (R δ) in
/-- Low-strand isomorphism theorem: for every `n ≤ 3` and every commutative semiring `R`,
`temperleyLiebToPlanar R δ n` is an `R`-algebra isomorphism
`TemperleyLieb R δ n ≃ₐ[R] planarSubalgebra R δ n`. -/
noncomputable def temperleyLiebAlgEquivPlanarOfLeThree {n : ℕ} (hn : n ≤ 3) :
    TemperleyLieb R δ n ≃ₐ[R] planarSubalgebra R δ n :=
  AlgEquiv.ofBijective (temperleyLiebToPlanar R δ n)
    (temperleyLiebToPlanar_bijective_of_le_three hn)

/-- Forward evaluation of `temperleyLiebAlgEquivPlanarOfLeThree` agrees with
`temperleyLiebToPlanar R δ n`. -/
@[simp, grind =]
theorem temperleyLiebAlgEquivPlanarOfLeThree_apply {n : ℕ} (hn : n ≤ 3)
    (x : TemperleyLieb R δ n) :
    temperleyLiebAlgEquivPlanarOfLeThree R δ hn x = temperleyLiebToPlanar R δ n x := by
  rw [temperleyLiebAlgEquivPlanarOfLeThree]; rfl

/-- Coercing `temperleyLiebAlgEquivPlanarOfLeThree R δ hn x` to `BrauerAlgebra R δ n` yields
`temperleyLiebToBrauer R δ n x`. -/
@[grind =]
theorem coe_temperleyLiebAlgEquivPlanarOfLeThree_apply {n : ℕ} (hn : n ≤ 3)
    (x : TemperleyLieb R δ n) :
    (temperleyLiebAlgEquivPlanarOfLeThree R δ hn x : BrauerAlgebra R δ n) =
      temperleyLiebToBrauer R δ n x := by
  rw [temperleyLiebAlgEquivPlanarOfLeThree_apply, coe_temperleyLiebToPlanar]

/-- Low-strand faithfulness: for every `n ≤ 3` and every commutative semiring `R`, the canonical
homomorphism `temperleyLiebToBrauer R δ n : TemperleyLieb R δ n →ₐ[R] BrauerAlgebra R δ n` is
injective. -/
theorem temperleyLiebToBrauer_injective_of_le_three {n : ℕ} (hn : n ≤ 3) :
    Function.Injective (temperleyLiebToBrauer R δ n) :=
  fun _ _ hxy ↦ (temperleyLiebAlgEquivPlanarOfLeThree R δ hn).injective (Subtype.ext hxy)

end LowStrandEquiv

end BrauerAlgebra

end PaperLib
