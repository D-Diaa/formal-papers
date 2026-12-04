module

public import PaperLib.Algebra.Star.RosatiInvolution
public import PaperLib.AlgebraicGeometry.AbelianVariety.IsogenyCategory
public import PaperLib.AlgebraicGeometry.AbelianVariety.RMPolarizationRosatiCone.PolarizationModule
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.BilinearForm.Properties
public import Mathlib.RingTheory.DedekindDomain.Different
public import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.AbelianVariety

import PaperLib.AlgebraicGeometry.AbelianModuliSingularLocus.AbelianTangent
import PaperLib.AlgebraicGeometry.AbelianVariety.EtaleIsogeny
import PaperLib.AlgebraicGeometry.AbelianVariety.IsogenyDegree
import PaperLib.AlgebraicGeometry.AbelianVariety.Torsion
import PaperLib.RingTheory.Trace.Dual
import Mathlib.Algebra.Algebra.Operations
import Mathlib.Algebra.Algebra.Subalgebra.Basic
import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.Module.Equiv.Basic
import Mathlib.Algebra.Module.Submodule.Basic
import Mathlib.Algebra.Module.Submodule.Equiv
import Mathlib.Algebra.Module.Torsion.Free
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Basic.Complex.Basic
import Mathlib.Data.Finsupp.Defs
import Mathlib.Data.Int.Cast.Lemmas
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Rat.Cast.Defs
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.BilinearMap
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.QuadraticForm.Basic
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.LinearAlgebra.TensorProduct.Tower
import Mathlib.NumberTheory.NumberField.InfinitePlace.Basic
import Mathlib.NumberTheory.NumberField.InfinitePlace.Embeddings
import Mathlib.NumberTheory.NumberField.InfinitePlace.TotallyRealComplex
import Mathlib.RingTheory.Discriminant
import Mathlib.RingTheory.Finiteness.Basic
import Mathlib.RingTheory.Ideal.Norm.AbsNorm
import Mathlib.RingTheory.TensorProduct.Basic
import Mathlib.RingTheory.Trace.Basic
import Mathlib.RingTheory.Trace.Defs
import TauCeti.AlgebraicGeometry.AbelianVariety.Basic
import TauCeti.AlgebraicGeometry.AbelianVariety.End.Basic
import TauCeti.AlgebraicGeometry.AbelianVariety.Isogeny
import TauCeti.NumberTheory.NumberField.NarrowClassGroup.CoprimeRepresentative
import TauCeti.NumberTheory.NumberField.TotallyPositive
import TauCeti.RingTheory.Trace.Dual

/-!
# Albert–Weil Rosati Positivity, Codifferent Duality, and Prime-to-`p` Separability

Theory of Rosati-positive involutions, trace-codifferent duality, and prime-to-`p` separability
for real-multiplication abelian varieties under standard Lean axioms:
(1) `realTensorAlgEquivPi`, `rosatiInvolution_totallyRealFixed_posCone`, and `rosatiEndMap`;
(2) trace-codifferent duality (`fBalancedBilinFormEquiv`, `altBilinFormFinTwoEquiv`,
`rmPolarization_codifferentDualLattice_iso`); and
(3) `etale_of_isIsogeny_of_isUnit_degree`, `delignePappas_rapoportPolarization_duality`, and
positive/negative sharpness witnesses.
-/

public section

open CategoryTheory Module NumberField FractionalIdeal
open scoped NumberField nonZeroDivisors TensorProduct Matrix

namespace AlgebraicGeometry.RMRosatiSerreTate

universe u v

noncomputable section

/-! ### 1. Albert–Weil Fixed-Field Theorem, Rosati Positivity, and Abelian Polarizations -/

section AlbertWeilRosatiSection

private def ratAlgHomComplexEquiv (F : Type u) [Field F] [Algebra ℚ F] :
    (F →ₐ[ℚ] ℂ) ≃ (F →+* ℂ) where
  toFun := AlgHom.toRingHom
  invFun φ := { toRingHom := φ, commutes' := fun q ↦ by simp }
  left_inv _ := AlgHom.ext fun _ ↦ rfl
  right_inv _ := RingHom.ext fun _ ↦ rfl

private def realComplexEmbeddingEquiv (F : Type u) [Field F] [NumberField.IsTotallyReal F] :
    (F →+* ℝ) ≃ (F →+* ℂ) where
  toFun φ := Complex.ofRealHom.comp φ
  invFun ψ :=
    { toFun := fun x ↦ (ψ x).re, map_one' := by simp, map_zero' := by simp
      map_add' := fun _ _ ↦ by simp
      map_mul' := fun x y ↦ by
        have h := NumberField.ComplexEmbedding.isReal_iff.mp
          (NumberField.IsTotallyReal.complexEmbedding_isReal ψ)
        simp [Complex.mul_re, Complex.conj_eq_iff_im.mp (RingHom.congr_fun h x),
          Complex.conj_eq_iff_im.mp (RingHom.congr_fun h y)] }
  left_inv _ := RingHom.ext fun _ ↦ rfl
  right_inv ψ := RingHom.ext fun x ↦ Complex.ext rfl
    (Complex.conj_eq_iff_im.mp (RingHom.congr_fun (NumberField.ComplexEmbedding.isReal_iff.mp
      (NumberField.IsTotallyReal.complexEmbedding_isReal ψ)) x)).symm

private theorem trace_eq_sum_realEmbeddings {F : Type u} [Field F] [NumberField F]
    [NumberField.IsTotallyReal F] (z : F) : (Algebra.trace ℚ F z : ℝ) = ∑ φ : F →+* ℝ, φ z := by
  have hre := congrArg Complex.re (trace_eq_sum_embeddings (K := ℚ) (L := F) ℂ (x := z))
  change (Algebra.trace ℚ F z : ℝ) = (∑ σ : F →ₐ[ℚ] ℂ, σ z).re at hre
  rw [Complex.re_sum, ← Equiv.sum_comp (ratAlgHomComplexEquiv F).symm
    (fun σ : F →ₐ[ℚ] ℂ ↦ (σ z).re), ← Equiv.sum_comp (realComplexEmbeddingEquiv F)] at hre
  simpa [ratAlgHomComplexEquiv, realComplexEmbeddingEquiv] using hre

private def realTensorAlgHomPi (F : Type u) [Field F] [Algebra ℚ F] :
    (ℝ ⊗[ℚ] F) →ₐ[ℝ] ((F →+* ℝ) → ℝ) :=
  Algebra.TensorProduct.lift (Algebra.ofId ℝ ((F →+* ℝ) → ℝ))
    (AlgHom.pi fun φ : F →+* ℝ ↦ { toRingHom := φ, commutes' := fun q ↦ by simp })
    (fun _ _ ↦ Commute.all _ _)

/-- Canonical `ℝ`-algebra isomorphism `ℝ ⊗[ℚ] F ≃ₐ[ℝ] ((F →+* ℝ) → ℝ)` for totally real `F`. -/
def realTensorAlgEquivPi (F : Type u) [Field F] [NumberField F] [NumberField.IsTotallyReal F] :
    (ℝ ⊗[ℚ] F) ≃ₐ[ℝ] ((F →+* ℝ) → ℝ) := by
  refine AlgEquiv.ofBijective (realTensorAlgHomPi F) ?_; classical
  let b := Module.Basis.ofVectorSpace ℚ F; let eR := realComplexEmbeddingEquiv F
  let eIdx : (F →+* ℝ) ≃ Module.Basis.ofVectorSpaceIndex ℚ F := Fintype.equivOfCardEq <| by
    rw [Fintype.card_congr eR, NumberField.Embeddings.card F ℂ, ← Module.finrank_eq_card_basis b]
  let eAlg : (F →+* ℝ) ≃ (F →ₐ[ℚ] ℝ) :=
    { toFun := fun φ ↦ { toRingHom := φ, commutes' := fun q ↦ by simp }
      invFun := AlgHom.toRingHom, left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ AlgHom.ext fun _ ↦ rfl }
  have hcardNat : Nat.card (F →ₐ[ℚ] ℝ) = Module.finrank ℚ F := by
    rw [Nat.card_eq_fintype_card, Fintype.card_congr eAlg.symm, Fintype.card_congr eR,
      NumberField.Embeddings.card F ℂ]
  let M : Matrix _ _ ℝ := Algebra.embeddingsMatrixReindex ℚ ℝ b (eIdx.symm.trans eAlg)
  have hMdet : IsUnit Mᵀ.det := Matrix.det_transpose M ▸ (Matrix.isUnit_iff_isUnit_det M).mp
    ((Algebra.isUnit_embeddingsMatrixReindex_iff_span_eq_top hcardNat
      (eIdx.symm.trans eAlg)).mpr b.span_eq)
  let bR := b.baseChange ℝ; let ePi := LinearEquiv.funCongrLeft ℝ ℝ eIdx.symm
  have heq_lin : ePi.toLinearMap ∘ₗ (realTensorAlgHomPi F).toLinearMap =
      Matrix.toLin' Mᵀ ∘ₗ bR.equivFun.toLinearMap := by
    apply bR.ext; intro j; ext i
    have hL : (ePi.toLinearMap ∘ₗ (realTensorAlgHomPi F).toLinearMap) (bR j) i =
        (eIdx.symm i) (b j) := by
      simp [ePi, realTensorAlgHomPi, bR, Basis.baseChange_apply, Algebra.TensorProduct.lift_tmul]
    have hR : (Matrix.toLin' Mᵀ ∘ₗ bR.equivFun.toLinearMap) (bR j) i = (eIdx.symm i) (b j) := by
      change (Mᵀ *ᵥ bR.equivFun (bR j)) i = _
      simp [Matrix.mulVec, dotProduct, bR.equivFun_self, M, Algebra.embeddingsMatrixReindex,
        Algebra.embeddingsMatrix_apply, eAlg]
    exact hL.trans hR.symm
  have hbijM : Function.Bijective (Matrix.toLin' Mᵀ) :=
    ⟨fun _ _ h ↦ by
      have := congrArg (Matrix.toLin' Mᵀ⁻¹) h
      rwa [← LinearMap.comp_apply, ← LinearMap.comp_apply, ← Matrix.toLin'_mul,
        Matrix.nonsing_inv_mul Mᵀ hMdet, Matrix.toLin'_one, LinearMap.id_apply,
        LinearMap.id_apply] at this,
     fun y ↦ ⟨(Matrix.toLin' Mᵀ⁻¹) y, by
      rw [← LinearMap.comp_apply, ← Matrix.toLin'_mul, Matrix.mul_nonsing_inv Mᵀ hMdet,
        Matrix.toLin'_one, LinearMap.id_apply]⟩⟩
  have hcomp : Function.Bijective (ePi.toLinearMap ∘ₗ (realTensorAlgHomPi F).toLinearMap) :=
    heq_lin ▸ hbijM.comp bR.equivFun.bijective
  exact ⟨fun _ _ h ↦ hcomp.1 (congrArg ePi h),
    fun y ↦ let ⟨x, hx⟩ := hcomp.2 (ePi y); ⟨x, ePi.injective hx⟩⟩

/-- Evaluation formula for `realTensorAlgEquivPi` on pure tensors `r ⊗ₜ[ℚ] x`. -/
@[simp, grind =] theorem realTensorAlgEquivPi_tmul {F : Type u} [Field F] [NumberField F]
    [NumberField.IsTotallyReal F] (r : ℝ) (x : F) (φ : F →+* ℝ) :
    realTensorAlgEquivPi F (r ⊗ₜ[ℚ] x) φ = r * φ x := by
  change realTensorAlgHomPi F (r ⊗ₜ[ℚ] x) φ = r * φ x
  simp [realTensorAlgHomPi, Algebra.TensorProduct.lift_tmul]

private def realLiftTr {A : Type*} [CommRing A] [Algebra ℚ A] (trA : A →ₗ[ℚ] ℚ) :
    (ℝ ⊗[ℚ] A) →ₗ[ℝ] ℝ :=
  TensorProduct.AlgebraTensorModule.lift
    (LinearMap.mk₂' ℝ ℚ (fun r a ↦ r * (trA a : ℝ)) (fun _ _ _ ↦ add_mul _ _ _)
      (fun _ _ _ ↦ mul_assoc _ _ _) (fun _ _ _ ↦ by simp [map_add, mul_add])
      (fun q r a ↦ by rw [map_smul, smul_eq_mul, Rat.cast_mul, Rat.smul_def]; ring))

private theorem ratBilinForm_pos_extension {A : Type*} [CommRing A] [Algebra ℚ A]
    [Module.Finite ℚ A] (invA : A →ₗ[ℚ] A) (trA : A →ₗ[ℚ] ℚ)
    (hsym : ∀ a b : A, trA (invA a * b) = trA (invA b * a))
    (hpos : ∀ a : A, a ≠ 0 → 0 < trA (invA a * a)) :
    ∀ w : ℝ ⊗[ℚ] A, w ≠ 0 → 0 < realLiftTr trA ((invA.baseChange ℝ w) * w) := by
  let B : LinearMap.BilinForm ℚ A := LinearMap.mk₂ ℚ (fun a b ↦ trA (invA a * b))
    (fun _ _ _ ↦ by simp [map_add, add_mul]) (fun _ _ _ ↦ by simp)
    (fun _ _ _ ↦ by simp [map_add, mul_add]) (fun _ _ _ ↦ by simp)
  obtain ⟨v, hv⟩ := LinearMap.BilinForm.exists_orthogonal_basis (B := B) ⟨hsym⟩
  let BR : LinearMap.BilinForm ℝ (ℝ ⊗[ℚ] A) :=
    LinearMap.mk₂ ℝ (fun u w ↦ realLiftTr trA (invA.baseChange ℝ u * w))
      (fun _ _ _ ↦ by simp [map_add, add_mul]) (fun _ _ _ ↦ by simp [map_smul])
      (fun _ _ _ ↦ by simp [map_add, mul_add]) (fun _ _ _ ↦ by simp [map_smul])
  let vR := v.baseChange ℝ
  have hBR_o : ∀ i j, BR (vR i) (vR j) = if i = j then (B (v i) (v i) : ℝ) else 0 := fun i j ↦ by
    simp only [BR, LinearMap.mk₂_apply, vR, Basis.baseChange_apply, LinearMap.baseChange_tmul,
      Algebra.TensorProduct.tmul_mul_tmul, one_mul, realLiftTr,
      TensorProduct.AlgebraTensorModule.lift_tmul, LinearMap.mk₂'_apply]
    split_ifs with h
    · subst h; simp [B]
    · simp [show trA (invA (v i) * v j) = 0 from hv h]
  intro w hw
  have hsum : BR w w = ∑ i, (vR.repr w i) ^ 2 * (B (v i) (v i) : ℝ) := by
    conv_lhs => rw [← vR.sum_repr w]
    simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, smul_eq_mul,
      hBR_o, mul_ite, mul_zero, sq]
    refine Finset.sum_congr rfl fun i _ ↦ by
      rw [Finset.sum_ite_eq', ite_eq_left_iff.mpr fun h ↦ absurd (Finset.mem_univ i) h]; ring
  change 0 < BR w w; rw [hsum]
  obtain ⟨i₀, hi₀⟩ : ∃ i, vR.repr w i ≠ 0 := by
    by_contra h; push Not at h; exact hw (vR.repr.injective (Finsupp.ext h))
  have hBp : ∀ i, (0 : ℝ) < (B (v i) (v i) : ℝ) := fun i ↦ by
    exact_mod_cast hpos (v i) (v.ne_zero i)
  exact Finset.sum_pos' (fun i _ ↦ mul_nonneg (sq_nonneg _) (hBp i).le)
    ⟨i₀, Finset.mem_univ i₀, mul_pos (sq_pos_of_ne_zero hi₀) (hBp i₀)⟩

private theorem isRosatiPositive_fixed_of_commute {F : Type u} {E : Type v}
    [Field F] [NumberField F] [NumberField.IsTotallyReal F] [Ring E] [Algebra ℚ E]
    (inv : E →ₗ[ℚ] E) (tr : E →ₗ[ℚ] ℚ) (hR : PaperLib.LinearMap.IsRosatiPositive inv tr)
    (ι : F →ₐ[ℚ] E) (hcomm : ∀ a b : F, Commute (ι a) (inv (ι b))) :
    ∀ x : F, inv (ι x) = ι x := by
  classical
  let ι' : F →ₐ[ℚ] E :=
    { toFun := fun x ↦ inv (ι x), map_one' := by simp [hR.inv_one], map_zero' := by simp
      map_mul' := fun a b ↦ by rw [mul_comm a b, map_mul, hR.inv_mul]
      map_add' := fun _ _ ↦ by simp [map_add]
      commutes' := fun q ↦ by
        rw [AlgHom.commutes, Algebra.algebraMap_eq_smul_one, map_smul, hR.inv_one] }
  let Φ : (F ⊗[ℚ] F) →ₐ[ℚ] E := Algebra.TensorProduct.lift ι ι' hcomm
  let A : Subalgebra ℚ E := Φ.range
  have hA_comm : ∀ a b : A, a * b = b * a := fun a b ↦ Subtype.ext <| by
    obtain ⟨u, hu⟩ := a.2; obtain ⟨v, hv⟩ := b.2
    change a.1 * b.1 = b.1 * a.1; rw [← hu, ← hv, ← map_mul, ← map_mul, mul_comm]
  let _ : CommRing A := { toRing := inferInstance, mul_comm := hA_comm }
  have _ : Module.Finite ℚ A :=
    Module.Finite.of_surjective Φ.rangeRestrict.toLinearMap fun ⟨_, u, hu⟩ ↦ ⟨u, Subtype.ext hu⟩
  have hinv_Φ : ∀ z, inv (Φ z) = Φ (Algebra.TensorProduct.comm ℚ F F z) := fun z ↦
    TensorProduct.inductionOn z (fun a b ↦ by simp [Φ, ι', hR.inv_mul, hR.inv_inv, (hcomm b a).eq])
      (fun _ _ h₁ h₂ ↦ by simp [map_add, h₁, h₂])
  have hinv_mem : ∀ z ∈ A, inv z ∈ A := fun z ⟨u, hu⟩ ↦
    ⟨Algebra.TensorProduct.comm ℚ F F u,
      show Φ (Algebra.TensorProduct.comm ℚ F F u) = inv z from
        (hinv_Φ u).symm.trans (congrArg inv hu)⟩
  let invA : A →ₗ[ℚ] A :=
    { toFun := fun a ↦ ⟨inv a.1, hinv_mem a.1 a.2⟩
      map_add' := fun a b ↦ Subtype.ext (map_add inv a.1 b.1)
      map_smul' := fun q a ↦ Subtype.ext (map_smul inv q a.1) }
  let trA : A →ₗ[ℚ] ℚ := tr.comp A.toSubmodule.subtype
  have hBR_pd : ∀ w : ℝ ⊗[ℚ] A, realLiftTr trA ((invA.baseChange ℝ w) * w) = 0 → w = 0 :=
    fun w hw ↦ by_contra fun hne ↦ (ratBilinForm_pos_extension invA trA
      (fun a b ↦ by
        change tr (inv a.1 * b.1) = tr (inv b.1 * a.1)
        rw [← hR.tr_inv (inv a.1 * b.1), hR.inv_mul, hR.inv_inv])
      (fun a ha ↦ hR.pos (Subtype.coe_ne_coe.mpr ha)) w hne).ne' hw
  let invR := invA.baseChange ℝ
  have hinvR_mul : ∀ u w : ℝ ⊗[ℚ] A, invR (u * w) = invR u * invR w := fun u w ↦
    TensorProduct.inductionOn u (fun r a ↦ TensorProduct.inductionOn w (fun s b ↦ by
      simp only [invR, Algebra.TensorProduct.tmul_mul_tmul, LinearMap.baseChange_tmul]; congr 1
      exact Subtype.ext <| by
        change inv (a.1 * b.1) = inv a.1 * inv b.1; rw [hR.inv_mul]
        exact congrArg Subtype.val
          (hA_comm ⟨inv b.1, hinv_mem b.1 b.2⟩ ⟨inv a.1, hinv_mem a.1 a.2⟩))
      (fun _ _ h₁ h₂ ↦ by simp [mul_add, h₁, h₂])) (fun _ _ h₁ h₂ ↦ by simp [add_mul, h₁, h₂])
  let ιA : F →ₐ[ℚ] A := Φ.rangeRestrict.comp Algebra.TensorProduct.includeLeft
  let ιA' : F →ₐ[ℚ] A := Φ.rangeRestrict.comp Algebra.TensorProduct.includeRight
  let j₁ : (ℝ ⊗[ℚ] F) →ₐ[ℝ] (ℝ ⊗[ℚ] A) := Algebra.TensorProduct.lift
    (Algebra.ofId ℝ _) (Algebra.TensorProduct.includeRight.comp ιA) (fun _ _ ↦ Commute.all _ _)
  let j₂ : (ℝ ⊗[ℚ] F) →ₐ[ℝ] (ℝ ⊗[ℚ] A) := Algebra.TensorProduct.lift
    (Algebra.ofId ℝ _) (Algebra.TensorProduct.includeRight.comp ιA') (fun _ _ ↦ Commute.all _ _)
  have hj_inv : ∀ u, invR (j₁ u) = j₂ u ∧ invR (j₂ u) = j₁ u := fun u ↦
    TensorProduct.inductionOn u (fun r a ↦ by
      simp only [j₁, j₂, Algebra.TensorProduct.lift_tmul, AlgHom.coe_comp, Function.comp_apply,
        Algebra.TensorProduct.includeRight_apply, Algebra.ofId_apply,
        Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, map_smul, invR,
        LinearMap.baseChange_tmul]
      exact ⟨congrArg (r • (1 : ℝ) ⊗ₜ[ℚ] ·) (Subtype.ext <| by simp [invA, ιA, ιA', Φ, ι',
          hR.inv_one]),
        congrArg (r • (1 : ℝ) ⊗ₜ[ℚ] ·) (Subtype.ext <| by simp [invA, ιA, ιA', Φ, ι',
          hR.inv_inv, hR.inv_one])⟩)
      (fun _ _ h₁ h₂ ↦ ⟨by simp [map_add, h₁.1, h₂.1], by simp [map_add, h₁.2, h₂.2]⟩)
  let e : (F →+* ℝ) → ℝ ⊗[ℚ] F := fun φ ↦ (realTensorAlgEquivPi F).symm (Pi.single φ 1)
  have he_mul : ∀ φ₁ φ₂, φ₁ ≠ φ₂ → e φ₁ * e φ₂ = 0 := fun φ₁ φ₂ hne ↦
    (realTensorAlgEquivPi F).injective <| by
      ext ψ; simp only [map_mul, map_zero, Pi.mul_apply, Pi.zero_apply, e,
        AlgEquiv.apply_symm_apply]
      by_cases h1 : ψ = φ₁
      · subst h1; simp [Pi.single_eq_of_ne hne]
      · simp [Pi.single_eq_of_ne h1]
  have he_sum : ∑ φ : F →+* ℝ, e φ = 1 :=
    (realTensorAlgEquivPi F).injective <| by ext ψ; simp [map_sum, e]
  have he_eig : ∀ (x : F) (φ : F →+* ℝ), ((1 : ℝ) ⊗ₜ[ℚ] x) * e φ = φ x • e φ := fun x φ ↦
    (realTensorAlgEquivPi F).injective <| by
      ext ψ; simp only [map_mul, map_smul, Pi.mul_apply, Pi.smul_apply, smul_eq_mul,
        realTensorAlgEquivPi_tmul, one_mul, e, AlgEquiv.apply_symm_apply]
      by_cases h : ψ = φ
      · subst h; simp
      · simp [Pi.single_eq_of_ne h]
  have hej0 : ∀ φ₁ φ₂, φ₁ ≠ φ₂ → j₁ (e φ₁) * j₂ (e φ₂) = 0 := fun φ₁ φ₂ hne ↦ hBR_pd _ <| by
    have hz : invR (j₁ (e φ₁) * j₂ (e φ₂)) * (j₁ (e φ₁) * j₂ (e φ₂)) = 0 := by
      rw [hinvR_mul, (hj_inv _).1, (hj_inv _).2]
      calc (j₂ (e φ₁) * j₁ (e φ₂)) * (j₁ (e φ₁) * j₂ (e φ₂))
          = (j₁ (e φ₂) * j₁ (e φ₁)) * (j₂ (e φ₁) * j₂ (e φ₂)) := by ring
        _ = 0 := by rw [← map_mul, he_mul φ₂ φ₁ hne.symm, map_zero, zero_mul]
    rw [hz, map_zero]
  intro x
  have hj_eq : j₁ ((1 : ℝ) ⊗ₜ[ℚ] x) = j₂ ((1 : ℝ) ⊗ₜ[ℚ] x) := calc
    j₁ ((1 : ℝ) ⊗ₜ[ℚ] x) = (∑ φ₁, j₁ (((1 : ℝ) ⊗ₜ[ℚ] x) * e φ₁)) * (∑ φ₂, j₂ (e φ₂)) := by
      rw [← map_sum j₁, ← Finset.mul_sum, ← map_sum j₂, he_sum, mul_one, map_one, mul_one]
    _ = ∑ φ₁, ∑ φ₂, φ₁ x • (j₁ (e φ₁) * j₂ (e φ₂)) := by
      rw [Finset.sum_mul]; simp only [Finset.mul_sum, he_eig, map_smul, smul_mul_assoc]
    _ = ∑ φ, φ x • (j₁ (e φ) * j₂ (e φ)) := Finset.sum_congr rfl fun φ₁ _ ↦
      Finset.sum_eq_single φ₁ (fun φ₂ _ h ↦ by rw [hej0 φ₁ φ₂ h.symm, smul_zero])
        (fun h ↦ absurd (Finset.mem_univ φ₁) h)
    _ = ∑ φ₁, ∑ φ₂, φ₂ x • (j₁ (e φ₁) * j₂ (e φ₂)) := by
      symm; rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun φ₂ _ ↦
        Finset.sum_eq_single φ₂ (fun φ₁ _ h ↦ by rw [hej0 φ₁ φ₂ h, smul_zero])
          (fun h ↦ absurd (Finset.mem_univ φ₂) h)
    _ = (∑ φ₁, j₁ (e φ₁)) * (∑ φ₂, j₂ (((1 : ℝ) ⊗ₜ[ℚ] x) * e φ₂)) := by
      rw [Finset.sum_mul]; simp only [Finset.mul_sum, he_eig, map_smul, mul_smul_comm]
    _ = j₂ ((1 : ℝ) ⊗ₜ[ℚ] x) := by
      rw [← map_sum j₁, ← map_sum j₂, ← Finset.mul_sum, he_sum, map_one, one_mul, mul_one]
  let bA := Module.Basis.ofVectorSpace ℚ A; let bAR := bA.baseChange ℝ
  have hAeq : ιA x = ιA' x := bA.repr.injective <| Finsupp.ext fun i ↦ by
    have hc := congrArg (fun w ↦ bAR.repr w i)
      (by simpa [j₁, j₂, Algebra.TensorProduct.lift_tmul] using hj_eq :
        (1 : ℝ) ⊗ₜ[ℚ] ιA x = (1 : ℝ) ⊗ₜ[ℚ] ιA' x)
    simp only [bAR, Basis.baseChange_repr_tmul, Rat.smul_def, mul_one] at hc
    exact Rat.cast_injective hc
  simpa [ιA, ιA', Φ, ι', hR.inv_one] using (congrArg Subtype.val hAeq).symm

section FixedField
variable {F : Type u} {E : Type v} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  [Ring E] [Algebra ℚ E] (inv : E →ₗ[ℚ] E)

/-- **Albert–Weil fixed-field theorem (range-stabilized case)**: if `F` is totally real and
`ι : F →ₐ[ℚ] E` has `inv`-stabilized range for Rosati-positive `(inv, tr)`, then `inv` fixes `ι`.
-/
theorem rosatiInvolution_totallyRealFixed_of_range_stabilized
    (tr : E →ₗ[ℚ] ℚ) (hR : PaperLib.LinearMap.IsRosatiPositive inv tr) (ι : F →ₐ[ℚ] E)
    (hstab : ∀ x : F, inv (ι x) ∈ ι.range) : ∀ x : F, inv (ι x) = ι x :=
  isRosatiPositive_fixed_of_commute inv tr hR ι fun a b ↦ by
    obtain ⟨c, hc⟩ := hstab b; change ι c = inv (ι b) at hc
    change ι a * inv (ι b) = inv (ι b) * ι a; rw [← hc, ← map_mul, ← map_mul, mul_comm]

/-- **Albert–Weil fixed-field theorem (central case)**: if `F` is totally real and `ι : F →ₐ[ℚ] E`
is central for Rosati-positive `(inv, tr)`, then `inv` fixes `ι`. -/
theorem rosatiInvolution_totallyRealFixed_of_center
    (tr : E →ₗ[ℚ] ℚ) (hR : PaperLib.LinearMap.IsRosatiPositive inv tr) (ι : F →ₐ[ℚ] E)
    (hcent : ∀ x : F, ι x ∈ Subalgebra.center ℚ E) : ∀ x : F, inv (ι x) = ι x :=
  isRosatiPositive_fixed_of_commute inv tr hR ι fun a b ↦
    ((Subalgebra.mem_center_iff.mp (hcent a)) (inv (ι b))).symm
end FixedField

/-- Positivity of any Rosati-positive `ℚ`-linear functional `tr : F →ₗ[ℚ] ℚ` (with `inv = id`) on
totally positive elements of a totally real number field `F`. -/
theorem pos_of_isTotallyPositive_of_isRosatiPositive {F : Type u} [Field F] [NumberField F]
    [NumberField.IsTotallyReal F] (tr : F →ₗ[ℚ] ℚ)
    (hR : PaperLib.LinearMap.IsRosatiPositive LinearMap.id tr)
    {x : F} (hx : NumberField.IsTotallyPositive x) : 0 < tr x := by
  have hφpos : ∀ φ : F →+* ℝ, 0 < φ x := fun φ ↦ by
    let ψ := Complex.ofRealHom.comp φ
    have hψ : NumberField.ComplexEmbedding.IsReal ψ :=
      NumberField.ComplexEmbedding.isReal_iff.mpr (RingHom.ext fun z ↦ by simp [ψ])
    let w := NumberField.InfinitePlace.mk ψ
    have hw : w.IsReal := NumberField.InfinitePlace.isReal_iff.mpr
      (by rw [NumberField.InfinitePlace.embedding_mk_eq_of_isReal hψ]; exact hψ)
    have heq : (NumberField.InfinitePlace.embedding_of_isReal hw) x = φ x :=
      Complex.ofReal_injective <| by
        rw [NumberField.InfinitePlace.embedding_of_isReal_apply hw x,
          NumberField.InfinitePlace.embedding_mk_eq_of_isReal hψ]; rfl
    exact heq ▸ NumberField.isTotallyPositive_iff.mp hx w hw
  let w : ℝ ⊗[ℚ] F := (realTensorAlgEquivPi F).symm (fun φ ↦ Real.sqrt (φ x))
  have hw_ne : w ≠ 0 := fun hw0 ↦ by
    obtain ⟨w₀⟩ := (inferInstance : Nonempty (NumberField.InfinitePlace F))
    let φ₀ := NumberField.InfinitePlace.embedding_of_isReal (NumberField.IsTotallyReal.isReal w₀)
    exact (Real.sqrt_pos.mpr (hφpos φ₀)).ne'
      (congrFun (by simpa [w] using congrArg (realTensorAlgEquivPi F) hw0) φ₀)
  have hmul_w : (1 : ℝ) ⊗ₜ[ℚ] x = w * w := (realTensorAlgEquivPi F).injective <| by
    ext φ; rw [map_mul, realTensorAlgEquivPi_tmul, one_mul, AlgEquiv.apply_symm_apply]
    exact (Real.mul_self_sqrt (hφpos φ).le).symm
  have hgt := ratBilinForm_pos_extension LinearMap.id tr
    (fun _ _ ↦ by simp [mul_comm]) (fun _ ha ↦ hR.pos ha) w hw_ne
  rw [LinearMap.baseChange_id, LinearMap.id_apply, ← hmul_w, realLiftTr,
    TensorProduct.AlgebraTensorModule.lift_tmul] at hgt
  exact_mod_cast (by simpa using hgt : (0 : ℝ) < (tr x : ℝ))

/-- Characterization of totally positive elements in a totally real number field `F` via strict
positivity of `Algebra.trace ℚ F (y ^ 2 * x)` on nonzero elements `y : F`. -/
theorem isTotallyPositive_iff_forall_trace_sq_mul_pos {F : Type u} [Field F] [NumberField F]
    [NumberField.IsTotallyReal F] (x : F) :
    NumberField.IsTotallyPositive x ↔ ∀ y : F, y ≠ 0 → 0 < Algebra.trace ℚ F (y ^ 2 * x) := by
  have htrP : PaperLib.LinearMap.IsRosatiPositive LinearMap.id (Algebra.trace ℚ F) :=
    ⟨fun _ ↦ rfl, fun _ _ ↦ by simp [mul_comm], fun _ ↦ rfl, fun a ha ↦ by
      obtain ⟨w₀⟩ := (inferInstance : Nonempty (NumberField.InfinitePlace F))
      let φ₀ := NumberField.InfinitePlace.embedding_of_isReal (NumberField.IsTotallyReal.isReal w₀)
      have hre : (Algebra.trace ℚ F (a * a) : ℝ) = ∑ φ : F →+* ℝ, φ a ^ 2 := by
        rw [trace_eq_sum_realEmbeddings]
        exact Finset.sum_congr rfl fun φ _ ↦ by rw [map_mul, sq]
      exact Rat.cast_pos.mp <| by
        rw [LinearMap.id_apply, hre]; exact Finset.sum_pos' (fun _ _ ↦ sq_nonneg _)
          ⟨φ₀, Finset.mem_univ _, sq_pos_of_ne_zero ((map_ne_zero φ₀).mpr ha)⟩⟩
  refine ⟨fun hx y hy ↦ pos_of_isTotallyPositive_of_isRosatiPositive (Algebra.trace ℚ F) htrP
      ((NumberField.isTotallyPositive_sq hy).mul hx), fun htr ↦ ?_⟩
  rw [NumberField.isTotallyPositive_iff]; intro w hw
  let φ₀ : F →+* ℝ := NumberField.InfinitePlace.embedding_of_isReal hw
  have hne0 : φ₀ x ≠ 0 := fun hx0 ↦ by
    have hpos := htr 1 one_ne_zero; simp [φ₀.injective (hx0.trans (map_zero φ₀).symm)] at hpos
  by_contra hle; push Not at hle; have hneg : φ₀ x < 0 := lt_of_le_of_ne hle hne0
  classical
  let b := Module.Basis.ofVectorSpace ℚ F; let bR := b.baseChange ℝ
  let target : ℝ ⊗[ℚ] F := (realTensorAlgEquivPi F).symm (Pi.single φ₀ 1)
  let c := bR.repr target; let M : ℝ := ∑ φ : F →+* ℝ, |φ x| + 1
  have hM : 0 < M := add_pos_of_nonneg_of_pos (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) one_pos
  let N : ℝ := (Fintype.card (F →+* ℝ) : ℝ) * M + 1; have hN : 0 < N := by positivity
  let δ : ℝ := min (1 / 2) (Real.sqrt ((-φ₀ x) / (8 * N)))
  have hδ : 0 < δ := lt_min (by norm_num) (Real.sqrt_pos.mpr (div_pos (by linarith) (by linarith)))
  have hδ2 : δ ^ 2 ≤ (-φ₀ x) / (8 * N) := (pow_le_pow_left₀ hδ.le (min_le_right _ _) 2).trans_eq
    (Real.sq_sqrt (div_nonneg (by linarith) (by linarith)))
  let B : ℝ := ∑ i, ∑ φ : F →+* ℝ, |φ (b i)| + 1
  have hB : 0 < B := add_pos_of_nonneg_of_pos
    (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) one_pos
  let η : ℝ := δ / B; have hη : 0 < η := div_pos hδ hB
  have hq : ∀ i, ∃ q : ℚ, c i - η < (q : ℝ) ∧ (q : ℝ) < c i + η := fun i ↦
    exists_rat_btwn (by linarith)
  let y : F := ∑ i, (hq i).choose • b i
  let s₀ : (F →+* ℝ) → ℝ := Pi.single φ₀ 1
  have htgt : ∀ φ : F →+* ℝ, ∑ i, c i * φ (b i) = s₀ φ := fun φ ↦ by
    have h1 := congrFun (congrArg (realTensorAlgEquivPi F) (bR.sum_repr target)) φ
    rw [(realTensorAlgEquivPi F).apply_symm_apply, map_sum] at h1
    simpa [bR, Basis.baseChange_apply, Finset.sum_apply, realTensorAlgEquivPi_tmul, s₀] using h1
  have herr : ∀ φ : F →+* ℝ, |φ y - s₀ φ| < δ := fun φ ↦ by
    have hsub : φ y - s₀ φ = ∑ i, (((hq i).choose : ℝ) - c i) * φ (b i) := by
      rw [← htgt φ, map_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [Rat.smul_def, map_mul, map_ratCast]; ring
    rw [hsub]
    calc |∑ i, (((hq i).choose : ℝ) - c i) * φ (b i)|
        ≤ ∑ i, |(((hq i).choose : ℝ) - c i) * φ (b i)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i, η * |φ (b i)| := Finset.sum_le_sum fun i _ ↦ by
          rw [abs_mul]; exact mul_le_mul_of_nonneg_right
            (abs_lt.mpr ⟨by linarith [(hq i).choose_spec.1],
              by linarith [(hq i).choose_spec.2]⟩).le (abs_nonneg _)
      _ = η * ∑ i, |φ (b i)| := (Finset.mul_sum _ _ _).symm
      _ < η * B := mul_lt_mul_of_pos_left (by
          have := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ Finset.single_le_sum
            (f := fun ψ : F →+* ℝ ↦ |ψ (b i)|) (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ φ)
          linarith) hη
      _ = δ := div_mul_cancel₀ δ hB.ne'
  have hφ0_y : 1 / 2 < φ₀ y := by
    have h0 := abs_lt.mp (herr φ₀); simp only [s₀, Pi.single_eq_same] at h0
    linarith [min_le_left (1 / 2) (Real.sqrt ((-φ₀ x) / (8 * N)))]
  have htr_pos : (0 : ℝ) < ∑ φ : F →+* ℝ, φ y ^ 2 * φ x := by
    have htrR : (0 : ℝ) < (Algebra.trace ℚ F (y ^ 2 * x) : ℝ) := by
      exact_mod_cast htr y (fun h0 ↦ by rw [h0, map_zero] at hφ0_y; linarith)
    rw [trace_eq_sum_realEmbeddings] at htrR; simpa [map_mul, map_pow] using htrR
  have hsum_le : ∑ φ : F →+* ℝ, φ y ^ 2 * φ x ≤ (1 / 4 : ℝ) * φ₀ x + δ ^ 2 * N := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ φ₀)]
    have hmain : φ₀ y ^ 2 * φ₀ x ≤ (1 / 4 : ℝ) * φ₀ x :=
      mul_le_mul_of_nonpos_right (by nlinarith) hneg.le
    have hrest : ∑ φ ∈ Finset.univ.erase φ₀, φ y ^ 2 * φ x ≤ δ ^ 2 * N := calc
      _ ≤ ∑ φ ∈ Finset.univ.erase φ₀, δ ^ 2 * M := Finset.sum_le_sum fun φ hφ ↦ by
            have hlt := herr φ
            simp only [s₀, Pi.single_eq_of_ne (Finset.mem_erase.mp hφ).1, sub_zero] at hlt
            have hfx : φ x ≤ M := by
              have := Finset.single_le_sum (f := fun ψ : F →+* ℝ ↦ |ψ x|)
                (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ φ)
              linarith [le_abs_self (φ x)]
            exact (mul_le_mul_of_nonneg_left hfx (sq_nonneg _)).trans
              (mul_le_mul_of_nonneg_right (sq_abs (φ y) ▸ pow_le_pow_left₀ (abs_nonneg _)
                hlt.le 2) hM.le)
      _ ≤ ∑ _φ : F →+* ℝ, δ ^ 2 * M := Finset.sum_le_univ_sum_of_nonneg fun _ ↦ by positivity
      _ = (Fintype.card (F →+* ℝ) : ℝ) * (δ ^ 2 * M) := by simp
      _ ≤ δ ^ 2 * N := by nlinarith [sq_nonneg δ]
    linarith
  have h1 : δ ^ 2 * N ≤ (-φ₀ x) / 8 :=
    (mul_le_mul_of_nonneg_right hδ2 hN.le).trans_eq (by field_simp [hN.ne'])
  linarith

/-- **Albert–Weil Rosati fixed-field and positive-cone theorem**: for a totally real number field
`F`, a nontrivial `ℚ`-algebra `E` with Rosati-positive `(inv, tr)`, and `ι : F →ₐ[ℚ] E` whose image
is either `inv`-stabilized or central: (1) `inv (ι x) = ι x`; (2) `tr (ι x) > 0` for totally
positive `x`; (3) `IsTotallyPositive x ↔ ∀ y ≠ 0, 0 < Algebra.trace ℚ F (y ^ 2 * x)`. -/
theorem rosatiInvolution_totallyRealFixed_posCone {F : Type u} {E : Type v}
    [Field F] [NumberField F] [NumberField.IsTotallyReal F] [Ring E] [Nontrivial E] [Algebra ℚ E]
    (inv : E →ₗ[ℚ] E) (tr : E →ₗ[ℚ] ℚ) (hR : PaperLib.LinearMap.IsRosatiPositive inv tr)
    (ι : F →ₐ[ℚ] E)
    (hι : (∀ x : F, inv (ι x) ∈ ι.range) ∨ (∀ x : F, ι x ∈ Subalgebra.center ℚ E)) :
    (∀ x : F, inv (ι x) = ι x) ∧ (∀ x : F, NumberField.IsTotallyPositive x → 0 < tr (ι x)) ∧
      (∀ x : F, NumberField.IsTotallyPositive x ↔
        ∀ y : F, y ≠ 0 → 0 < Algebra.trace ℚ F (y ^ 2 * x)) := by
  have hfix : ∀ x : F, inv (ι x) = ι x := hι.elim
    (rosatiInvolution_totallyRealFixed_of_range_stabilized inv tr hR ι)
    (rosatiInvolution_totallyRealFixed_of_center inv tr hR ι)
  have hRF : PaperLib.LinearMap.IsRosatiPositive LinearMap.id (tr.comp ι.toLinearMap) :=
    ⟨fun _ ↦ rfl, fun _ _ ↦ by simp [mul_comm], fun _ ↦ rfl, fun a ha ↦ by
      have hpos := hR.pos ((map_ne_zero ι).mpr ha); rwa [hfix a, ← map_mul] at hpos⟩
  exact ⟨hfix, fun x hx ↦ pos_of_isTotallyPositive_of_isRosatiPositive _ hRF hx,
    isTotallyPositive_iff_forall_trace_sq_mul_pos⟩

section AbelianRosati
open TauCeti.AlgebraicGeometry.AbelianVariety
open PaperLib.AlgebraicGeometry.AbelianVariety
variable {K : Type u} [Field K] {A A_dual : TauCeti.AlgebraicGeometry.AbelianVariety K}

/-- The Rosati map on `RatEnd A` attached to an isogeny `lam : A ⟶ A_dual` and a contravariant
duality map `dualEnd : RatEnd A →ₗ[ℚ] RatEnd A_dual`, via conjugation by `lam`. -/
def rosatiEndMap (lam : A ⟶ A_dual) (hlam : IsIsogeny lam)
    (dualEnd : RatEnd A →ₗ[ℚ] RatEnd A_dual) : RatEnd A →ₗ[ℚ] RatEnd A :=
  (IsIsogeny.ratEndAlgEquiv hlam).symm.toLinearMap.comp dualEnd

/-- Evaluation formula for `rosatiEndMap`. -/
@[simp, grind =] theorem rosatiEndMap_apply (lam : A ⟶ A_dual) (hlam : IsIsogeny lam)
    (dualEnd : RatEnd A →ₗ[ℚ] RatEnd A_dual) (x : RatEnd A) :
    rosatiEndMap lam hlam dualEnd x = (IsIsogeny.ratEndAlgEquiv hlam).symm (dualEnd x) := by
  unfold rosatiEndMap; rfl

/-- Fixed-point equivalence for `rosatiEndMap`. -/
theorem rosatiEndMap_eq_self_iff (lam : A ⟶ A_dual) (hlam : IsIsogeny lam)
    (dualEnd : RatEnd A →ₗ[ℚ] RatEnd A_dual) (x : RatEnd A) :
    rosatiEndMap lam hlam dualEnd x = x ↔ dualEnd x = IsIsogeny.ratEndAlgEquiv hlam x := by
  rw [rosatiEndMap_apply, AlgEquiv.symm_apply_eq]

/-- View a `ℚ`-linear endomorphism of `RatEnd A` under its `ℚ`-algebra module structure. -/
def ratEndAlgEndLinearMap (f : RatEnd A →ₗ[ℚ] RatEnd A) :
    @LinearMap ℚ ℚ _ _ (RingHom.id ℚ) (RatEnd A) (RatEnd A)
      Ring.toSemiring.toAddCommMonoid Ring.toSemiring.toAddCommMonoid
      Algebra.toModule Algebra.toModule :=
  f

/-- Evaluation formula for `ratEndAlgEndLinearMap`. -/
@[simp, grind =] theorem ratEndAlgEndLinearMap_apply (f : RatEnd A →ₗ[ℚ] RatEnd A)
    (x : RatEnd A) : ratEndAlgEndLinearMap f x = f x := by
  unfold ratEndAlgEndLinearMap; rfl

/-- View a `ℚ`-linear functional on `RatEnd A` under its `ℚ`-algebra module structure. -/
def ratEndAlgTraceLinearMap (tr : RatEnd A →ₗ[ℚ] ℚ) :
    @LinearMap ℚ ℚ _ _ (RingHom.id ℚ) (RatEnd A) ℚ
      Ring.toSemiring.toAddCommMonoid _ Algebra.toModule _ :=
  tr

/-- Evaluation formula for `ratEndAlgTraceLinearMap`. -/
@[simp, grind =] theorem ratEndAlgTraceLinearMap_apply (tr : RatEnd A →ₗ[ℚ] ℚ) (x : RatEnd A) :
    ratEndAlgTraceLinearMap tr x = tr x := by
  unfold ratEndAlgTraceLinearMap; rfl

/-- RM compatibility on `AbelianVariety K`: if `(rosatiEndMap lam hlam dualEnd, tr)` is
Rosati-positive on a nontrivial `RatEnd A` and stabilizes or centralizes `ι : F →ₐ[ℚ] RatEnd A`
for totally real `F`, then `dualEnd (ι x) = IsIsogeny.ratEndAlgEquiv hlam (ι x)` and
`tr (ι x) > 0` for totally positive `x`. -/
theorem rosatiEndMap_rmCompat_of_isRosatiPositive {F : Type v} [Field F] [NumberField F]
    [NumberField.IsTotallyReal F] [Nontrivial (RatEnd A)]
    (lam : A ⟶ A_dual) (hlam : IsIsogeny lam) (dualEnd : RatEnd A →ₗ[ℚ] RatEnd A_dual)
    (tr : RatEnd A →ₗ[ℚ] ℚ)
    (hR : PaperLib.LinearMap.IsRosatiPositive
      (ratEndAlgEndLinearMap (rosatiEndMap lam hlam dualEnd)) (ratEndAlgTraceLinearMap tr))
    (ι : F →ₐ[ℚ] RatEnd A) (hι : (∀ x : F, rosatiEndMap lam hlam dualEnd (ι x) ∈ ι.range) ∨
      (∀ x : F, ι x ∈ Subalgebra.center ℚ (RatEnd A))) :
    (∀ x : F, dualEnd (ι x) = IsIsogeny.ratEndAlgEquiv hlam (ι x)) ∧
      (∀ x : F, NumberField.IsTotallyPositive x → 0 < tr (ι x)) := by
  obtain ⟨hfix, hpos, -⟩ :=
    rosatiInvolution_totallyRealFixed_posCone
      (ratEndAlgEndLinearMap (rosatiEndMap lam hlam dualEnd)) (ratEndAlgTraceLinearMap tr) hR ι hι
  exact ⟨fun x ↦ (rosatiEndMap_eq_self_iff lam hlam dualEnd (ι x)).mp (hfix x), hpos⟩

end AbelianRosati
end AlbertWeilRosatiSection

/-! ### 2. Trace-Codifferent Duality and Rank-2 Alternating Lattice Identification -/

section CodifferentDualitySection

/-- A `ℚ`-bilinear form `E` on an `F`-vector space `V` is **`F`-balanced** if
`E (a • x) y = E x (a • y)` for all `a : F` and `x y : V`. -/
def IsFBalanced (F : Type u) {V : Type v} [Field F] [AddCommGroup V] [Module ℚ V] [Module F V]
    (E : LinearMap.BilinForm ℚ V) : Prop := ∀ (a : F) (x y : V), E (a • x) y = E x (a • y)

/-- The `ℚ`-submodule of `F`-balanced `ℚ`-bilinear forms on `V`. -/
def fBalancedBilinFormSubmodule (F : Type u) (V : Type v) [Field F] [AddCommGroup V]
    [Module ℚ V] [Module F V] : Submodule ℚ (LinearMap.BilinForm ℚ V) where
  carrier := {E | IsFBalanced F E}
  zero_mem' _ _ _ := rfl
  add_mem' h₁ h₂ a x y := by simp [h₁ a x y, h₂ a x y]
  smul_mem' _ _ h a x y := by simp [h a x y]

section BalancedForms
variable {F : Type u} {V : Type v} [Field F] [AddCommGroup V] [Module ℚ V] [Module F V]

/-- Definitional formula for `IsFBalanced`. -/
theorem isFBalanced_def (E : LinearMap.BilinForm ℚ V) :
    IsFBalanced F E = ∀ (a : F) (x y : V), E (a • x) y = E x (a • y) := by unfold IsFBalanced; rfl

/-- Characterization of `IsFBalanced`. -/
@[simp, grind =] theorem isFBalanced_iff (E : LinearMap.BilinForm ℚ V) :
    IsFBalanced F E ↔ ∀ (a : F) (x y : V), E (a • x) y = E x (a • y) := by rw [isFBalanced_def]

/-- Membership criterion for `fBalancedBilinFormSubmodule`. -/
@[simp, grind =] theorem mem_fBalancedBilinFormSubmodule (E : LinearMap.BilinForm ℚ V) :
    E ∈ fBalancedBilinFormSubmodule F V ↔ IsFBalanced F E := by
  unfold fBalancedBilinFormSubmodule; rfl
end BalancedForms

/-- The `F`-submodule of alternating `F`-bilinear forms on `V`. -/
def altBilinFormSubmodule (F : Type u) (V : Type v) [Field F] [AddCommGroup V] [Module F V] :
    Submodule F (LinearMap.BilinForm F V) where
  carrier := {ψ | ψ.IsAlt}
  zero_mem' := LinearMap.BilinForm.isAlt_zero
  add_mem' h₁ h₂ := h₁.add h₂
  smul_mem' a _ h := h.smul a

section AltForms
variable {F : Type u} {V : Type v} [Field F] [AddCommGroup V] [Module F V]

/-- Membership criterion for `altBilinFormSubmodule`. -/
@[simp, grind =] theorem mem_altBilinFormSubmodule (ψ : LinearMap.BilinForm F V) :
    ψ ∈ altBilinFormSubmodule F V ↔ ψ.IsAlt := by unfold altBilinFormSubmodule; rfl

/-- In a `2`-dimensional `F`-vector space with basis `b : Basis (Fin 2) F V`, alternating
`F`-bilinear forms correspond canonically to `F` via `ψ ↦ ψ (b 0) (b 1)`. -/
def altBilinFormFinTwoEquiv (b : Module.Basis (Fin 2) F V) : altBilinFormSubmodule F V ≃ₗ[F] F :=
  let eval01 : altBilinFormSubmodule F V →ₗ[F] F :=
    { toFun := fun ψ ↦ ψ.1 (b 0) (b 1), map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  let mkDet : F →ₗ[F] LinearMap.BilinForm F V :=
    { toFun := fun c ↦ LinearMap.mk₂ F
        (fun x y ↦ c * (b.repr x 0 * b.repr y 1 - b.repr x 1 * b.repr y 0))
        (fun _ _ _ ↦ by simp only [map_add, Finsupp.coe_add, Pi.add_apply]; ring)
        (fun _ _ _ ↦ by simp only [map_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul]; ring)
        (fun _ _ _ ↦ by simp only [map_add, Finsupp.coe_add, Pi.add_apply]; ring)
        (fun _ _ _ ↦ by simp only [map_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul]; ring)
      map_add' := fun _ _ ↦ by ext x y; simp only [LinearMap.mk₂_apply, LinearMap.add_apply]; ring
      map_smul' := fun _ _ ↦ by
        ext x y; simp only [LinearMap.mk₂_apply, LinearMap.smul_apply, RingHom.id_apply,
          smul_eq_mul]; ring }
  LinearEquiv.ofLinearMap eval01
    (mkDet.codRestrict (altBilinFormSubmodule F V) fun c x ↦ by
      change c * (b.repr x 0 * b.repr x 1 - b.repr x 1 * b.repr x 0) = 0; ring)
    (LinearMap.ext fun c ↦ by
      change c * (b.repr (b 0) 0 * b.repr (b 1) 1 - b.repr (b 0) 1 * b.repr (b 1) 0) = c; simp)
    (LinearMap.ext fun ψ ↦ Subtype.ext <| by
      apply b.ext; intro i; apply b.ext; intro j; fin_cases i <;> fin_cases j <;>
        (change ψ.1 (b 0) (b 1) * (b.repr (b _) 0 * b.repr (b _) 1 -
          b.repr (b _) 1 * b.repr (b _) 0) = ψ.1 (b _) (b _)
         simp [ψ.2.self_eq_zero, ψ.2.neg_eq]))

/-- Evaluation formula for `altBilinFormFinTwoEquiv`. -/
@[simp, grind =] theorem altBilinFormFinTwoEquiv_apply (b : Module.Basis (Fin 2) F V)
    (ψ : altBilinFormSubmodule F V) : altBilinFormFinTwoEquiv b ψ = ψ.1 (b 0) (b 1) := by
  unfold altBilinFormFinTwoEquiv; rfl
end AltForms

/-- Exact codifferent identity: `FractionalIdeal.dual ℤ ℚ 1 = (differentIdeal ℤ (𝓞 F))⁻¹`. -/
theorem fractionalIdeal_dual_one_eq_differentIdeal_inv (F : Type u) [Field F] [NumberField F] :
    FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F) =
      ((differentIdeal ℤ (𝓞 F) : FractionalIdeal (𝓞 F)⁰ F))⁻¹ := by
  rw [coeIdeal_differentIdeal ℤ ℚ F (𝓞 F), inv_inv]

section IntFBalancedAlt
variable {F : Type u} [Field F]

/-- The `ℤ`-submodule of `ℤ`-integral `F`-balanced alternating `ℚ`-bilinear forms on `L ≤ V`. -/
def intFBalancedAltSubmodule {V : Type v} [AddCommGroup V] [Module ℚ V] [Module F V]
    [Module (𝓞 F) V] (L : Submodule (𝓞 F) V) : Submodule ℤ (LinearMap.BilinForm ℚ V) where
  carrier := {E | IsFBalanced F E ∧ E.IsAlt ∧ ∀ x ∈ L, ∀ y ∈ L, E x y ∈ (algebraMap ℤ ℚ).range}
  zero_mem' := ⟨fun _ _ _ ↦ rfl, LinearMap.BilinForm.isAlt_zero, fun _ _ _ _ ↦ ⟨0, map_zero _⟩⟩
  add_mem' h₁ h₂ := ⟨fun a x y ↦ by simp [h₁.1 a x y, h₂.1 a x y], h₁.2.1.add h₂.2.1,
    fun x hx y hy ↦ let ⟨m, hm⟩ := h₁.2.2 x hx y hy; let ⟨n, hn⟩ := h₂.2.2 x hx y hy
      ⟨m + n, by rw [map_add, hm, hn]; rfl⟩⟩
  smul_mem' k _ h := ⟨fun a x y ↦ by simp [h.1 a x y], h.2.1.smul k,
    fun x hx y hy ↦ let ⟨m, hm⟩ := h.2.2 x hx y hy
      ⟨k * m, by rw [map_mul, hm]; simp [zsmul_eq_mul]⟩⟩

/-- Membership criterion for `intFBalancedAltSubmodule`. -/
@[simp, grind =] theorem mem_intFBalancedAltSubmodule {V : Type v} [AddCommGroup V] [Module ℚ V]
    [Module F V] [Module (𝓞 F) V] (L : Submodule (𝓞 F) V) (E : LinearMap.BilinForm ℚ V) :
    E ∈ intFBalancedAltSubmodule (F := F) L ↔
      IsFBalanced F E ∧ E.IsAlt ∧ ∀ x ∈ L, ∀ y ∈ L, E x y ∈ (algebraMap ℤ ℚ).range := by
  unfold intFBalancedAltSubmodule; rfl
end IntFBalancedAlt

section NumberFieldCodiff
variable {F : Type u} [Field F] [NumberField F]

/-- Membership in `(differentIdeal ℤ (𝓞 F))⁻¹` iff `Algebra.trace ℚ F ((a : F) * z) ∈ ℤ` for all
`a : 𝓞 F`. -/
theorem mem_differentIdeal_inv_iff_forall_trace_int (z : F) :
    z ∈ ((differentIdeal ℤ (𝓞 F) : FractionalIdeal (𝓞 F)⁰ F)⁻¹ : FractionalIdeal (𝓞 F)⁰ F) ↔
      ∀ a : 𝓞 F, Algebra.trace ℚ F ((a : F) * z) ∈ (algebraMap ℤ ℚ).range := by
  rw [← fractionalIdeal_dual_one_eq_differentIdeal_inv F]
  change z ∈ (FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F) ↔ _
  rw [FractionalIdeal.coeToSubmodule_dual_one, Submodule.mem_traceDual]
  exact ⟨fun h a ↦ by
      simpa [Algebra.traceForm_apply, mul_comm] using h (a : F) (Submodule.mem_one.mpr ⟨a, rfl⟩),
    fun h _ hy ↦ by
      obtain ⟨a, rfl⟩ := Submodule.mem_one.mp hy
      simpa [Algebra.traceForm_apply, mul_comm] using h a⟩

section TraceBilin
variable {V : Type v} [AddCommGroup V] [Module ℚ V] [Module F V] [IsScalarTower ℚ F V]

/-- Composing an `F`-bilinear form with `Algebra.trace ℚ F`. -/
def traceCompBilinForm : LinearMap.BilinForm F V →ₗ[ℚ] LinearMap.BilinForm ℚ V where
  toFun ψ := LinearMap.mk₂ ℚ (fun x y ↦ Algebra.trace ℚ F (ψ x y))
    (fun _ _ _ ↦ by simp [map_add])
    (fun q x y ↦ by rw [← algebraMap_smul F q x, map_smul, LinearMap.smul_apply, smul_eq_mul,
      ← Algebra.smul_def, map_smul])
    (fun _ _ _ ↦ by simp [map_add])
    (fun q x y ↦ by rw [← algebraMap_smul F q y, map_smul, smul_eq_mul, ← Algebra.smul_def,
      map_smul])
  map_add' _ _ := by ext x y; simp [map_add]
  map_smul' q ψ := by
    ext x y; change Algebra.trace ℚ F (q • ψ x y) = q * Algebra.trace ℚ F (ψ x y)
    rw [map_smul, smul_eq_mul]

/-- Evaluation formula for `traceCompBilinForm`. -/
@[simp, grind =] theorem traceCompBilinForm_apply (ψ : LinearMap.BilinForm F V) (x y : V) :
    traceCompBilinForm (F := F) ψ x y = Algebra.trace ℚ F (ψ x y) := by
  unfold traceCompBilinForm; rfl

/-- Every form in the image of `traceCompBilinForm` is `F`-balanced. -/
theorem traceCompBilinForm_isFBalanced (ψ : LinearMap.BilinForm F V) :
    IsFBalanced F (traceCompBilinForm (F := F) ψ) := fun a x y ↦ by
  simp [traceCompBilinForm_apply, map_smul, smul_eq_mul]

/-- Canonical `ℚ`-linear equivalence between `F`-balanced `ℚ`-bilinear forms on `V` and
`F`-bilinear forms on `V`, inverse to composition with `Algebra.trace ℚ F`. -/
def fBalancedBilinFormEquiv : fBalancedBilinFormSubmodule F V ≃ₗ[ℚ] LinearMap.BilinForm F V :=
  let toF : fBalancedBilinFormSubmodule F V →ₗ[ℚ] LinearMap.BilinForm F V :=
    { toFun := fun E ↦
        { toFun := fun x ↦ (Module.Dual.traceCompEquiv ℚ F V).symm (E.1 x)
          map_add' := fun _ _ ↦ by simp [map_add]
          map_smul' := fun a x ↦ (Module.Dual.traceCompEquiv ℚ F V).injective <| by
            ext y
            rw [Module.Dual.traceCompEquiv_apply, Module.Dual.trace_traceCompEquiv_symm_apply,
              Module.Dual.traceCompEquiv_apply, RingHom.id_apply, LinearMap.smul_apply,
              smul_eq_mul, ← smul_eq_mul a, ← map_smul, Module.Dual.trace_traceCompEquiv_symm_apply]
            exact E.2 a x y }
      map_add' := fun _ _ ↦ by ext x y; simp [map_add]
      map_smul' := fun _ _ ↦ by ext x y; simp [map_smul] }
  LinearEquiv.ofLinearMap toF
    (traceCompBilinForm.codRestrict (fBalancedBilinFormSubmodule F V)
      traceCompBilinForm_isFBalanced)
    (LinearMap.ext fun ψ ↦ by
      ext x y; exact congrArg (fun f ↦ f y) ((Module.Dual.traceCompEquiv ℚ F V).symm_apply_eq.mpr
        (by ext z; simp) : (Module.Dual.traceCompEquiv ℚ F V).symm (traceCompBilinForm ψ x) = ψ x))
    (LinearMap.ext fun E ↦ Subtype.ext <| by
      ext x y; exact Module.Dual.trace_traceCompEquiv_symm_apply (K := ℚ) (L := F) (V := V)
        (E.1 x) y)

/-- Evaluation formula for `fBalancedBilinFormEquiv.symm`. -/
@[simp, grind =] theorem fBalancedBilinFormEquiv_symm_apply (ψ : LinearMap.BilinForm F V)
    (x y : V) : ((fBalancedBilinFormEquiv (F := F) (V := V)).symm ψ).1 x y =
      Algebra.trace ℚ F (ψ x y) := by unfold fBalancedBilinFormEquiv; rfl

/-- Trace recovery formula for `fBalancedBilinFormEquiv`. -/
@[simp, grind =] theorem trace_fBalancedBilinFormEquiv_apply (E : fBalancedBilinFormSubmodule F V)
    (x y : V) : Algebra.trace ℚ F (fBalancedBilinFormEquiv (F := F) E x y) = E.1 x y :=
  Module.Dual.trace_traceCompEquiv_symm_apply (K := ℚ) (L := F) (V := V) (E.1 x) y

/-- An `F`-bilinear form `ψ` is alternating iff `traceCompBilinForm ψ` is alternating. -/
theorem isAlt_traceCompBilinForm_iff (ψ : LinearMap.BilinForm F V) :
    (traceCompBilinForm (F := F) ψ).IsAlt ↔ ψ.IsAlt := by
  refine ⟨fun hAlt x ↦ ?_, fun hAlt x ↦ by simp [traceCompBilinForm_apply, hAlt x]⟩
  let f : Module.Dual F F := (ψ x x) • LinearMap.id
  have hf : f = 0 := (Module.Dual.traceCompEquiv ℚ F F).injective <| by
    ext b
    have hbal := traceCompBilinForm_isFBalanced ψ b x x; have hskew := hAlt.neg_eq (b • x) x
    have h0 : traceCompBilinForm (F := F) ψ (b • x) x = 0 := by linarith
    simpa [f, Module.Dual.traceCompEquiv_apply, traceCompBilinForm_apply, mul_comm] using h0
  simpa [f] using congrArg (fun g : Module.Dual F F ↦ g 1) hf

/-- **Integrality–codifferent equivalence**: `traceCompBilinForm ψ` is `ℤ`-valued on `L` iff `ψ`
takes values in `(differentIdeal ℤ (𝓞 F))⁻¹` on `L`. -/
theorem traceCompBilinForm_int_on_iff_codifferent [Module (𝓞 F) V] [IsScalarTower (𝓞 F) F V]
    (L : Submodule (𝓞 F) V) (ψ : LinearMap.BilinForm F V) :
    (∀ x ∈ L, ∀ y ∈ L, traceCompBilinForm (F := F) ψ x y ∈ (algebraMap ℤ ℚ).range) ↔
      ∀ x ∈ L, ∀ y ∈ L,
        ψ x y ∈ ((differentIdeal ℤ (𝓞 F) : FractionalIdeal (𝓞 F)⁰ F)⁻¹ :
          FractionalIdeal (𝓞 F)⁰ F) :=
  ⟨fun h x hx y hy ↦ (mem_differentIdeal_inv_iff_forall_trace_int _).mpr fun a ↦ by
    have h1 := h (a • x) (L.smul_mem a hx) y hy
    rwa [traceCompBilinForm_apply, ← algebraMap_smul F a x, map_smul, LinearMap.smul_apply,
      smul_eq_mul] at h1,
   fun h x hx y hy ↦ by
    have h1 := (mem_differentIdeal_inv_iff_forall_trace_int (ψ x y)).mp (h x hx y hy) 1
    simpa [traceCompBilinForm_apply] using h1⟩

/-- **Trace-codifferent duality and rank-`2` dual-lattice isomorphism**: for a number field `F`,
`b : Basis (Fin 2) F V`, and `L = span (𝓞 F) (range b)`, `dual ℤ ℚ 1 = (differentIdeal ℤ (𝓞 F))⁻¹`,
`traceCompBilinForm` identifies alternating `ℤ`-integral forms on `L` with codifferent-valued ones,
and `intFBalancedAltSubmodule L ≃ₗ[ℤ] (differentIdeal ℤ (𝓞 F))⁻¹`. -/
theorem rmPolarization_codifferentDualLattice_iso [Module (𝓞 F) V] [IsScalarTower (𝓞 F) F V]
    (b : Module.Basis (Fin 2) F V) :
    let L : Submodule (𝓞 F) V := Submodule.span (𝓞 F) (Set.range b)
    let codiff : Submodule (𝓞 F) F :=
      (((differentIdeal ℤ (𝓞 F) : FractionalIdeal (𝓞 F)⁰ F)⁻¹ : FractionalIdeal (𝓞 F)⁰ F) :
        Submodule (𝓞 F) F)
    FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F) =
      ((differentIdeal ℤ (𝓞 F) : FractionalIdeal (𝓞 F)⁰ F))⁻¹ ∧
    (∀ ψ : LinearMap.BilinForm F V,
      ((traceCompBilinForm (F := F) ψ).IsAlt ↔ ψ.IsAlt) ∧
      ((∀ x ∈ L, ∀ y ∈ L, traceCompBilinForm (F := F) ψ x y ∈ (algebraMap ℤ ℚ).range) ↔
        ∀ x ∈ L, ∀ y ∈ L, ψ x y ∈ codiff)) ∧
    Nonempty (intFBalancedAltSubmodule (F := F) L ≃ₗ[ℤ] codiff) := by
  intro L codiff
  refine ⟨fractionalIdeal_dual_one_eq_differentIdeal_inv F,
    fun ψ ↦ ⟨isAlt_traceCompBilinForm_iff ψ, traceCompBilinForm_int_on_iff_codifferent L ψ⟩, ?_⟩
  have hmem_iff : ∀ ψ : altBilinFormSubmodule F V,
      (∀ x ∈ L, ∀ y ∈ L, ψ.1 x y ∈ codiff) ↔ ψ.1 (b 0) (b 1) ∈ codiff := fun ψ ↦ by
    refine ⟨fun h ↦ h (b 0) (Submodule.subset_span ⟨0, rfl⟩) (b 1) (Submodule.subset_span ⟨1, rfl⟩),
      fun hc x hx y hy ↦ ?_⟩
    have hcoord : ∀ v ∈ L, ∀ i : Fin 2, b.repr v i ∈ (1 : Submodule (𝓞 F) F) := fun v hv i ↦ by
      refine Submodule.span_induction ?_ (by simp)
        (fun _ _ _ _ hu hv' ↦ by simp [map_add, Submodule.add_mem _ hu hv'])
        (fun r u _ hu ↦ by
          rw [show r • u = (r : F) • u from (algebraMap_smul F r u).symm, map_smul,
            Finsupp.coe_smul, Pi.smul_apply]
          exact (1 : Submodule (𝓞 F) F).smul_mem r hu) hv
      rintro _ ⟨j, rfl⟩; rw [b.repr_self]
      by_cases hij : j = i
      · subst hij; simp [Submodule.mem_one]
      · rw [Finsupp.single_eq_of_ne (Ne.symm hij)]; exact Submodule.mem_one.mpr ⟨0, map_zero _⟩
    obtain ⟨r0, hr0⟩ := Submodule.mem_one.mp (hcoord x hx 0)
    obtain ⟨r1, hr1⟩ := Submodule.mem_one.mp (hcoord x hx 1)
    obtain ⟨s0, hs0⟩ := Submodule.mem_one.mp (hcoord y hy 0)
    obtain ⟨s1, hs1⟩ := Submodule.mem_one.mp (hcoord y hy 1)
    have hdet : ψ.1 x y = (r0 * s1 - r1 * s0) • ψ.1 (b 0) (b 1) := by
      rw [← congrArg (fun p : altBilinFormSubmodule F V ↦ p.1 x y)
        ((altBilinFormFinTwoEquiv b).symm_apply_apply ψ)]
      change ψ.1 (b 0) (b 1) * (b.repr x 0 * b.repr y 1 - b.repr x 1 * b.repr y 0) = _
      rw [← hr0, ← hr1, ← hs0, ← hs1, Algebra.smul_def, map_sub, map_mul, map_mul]; ring
    exact hdet ▸ codiff.smul_mem _ hc
  have hAlt_of : ∀ E : intFBalancedAltSubmodule (F := F) L,
      (fBalancedBilinFormEquiv (F := F) ⟨E.1, E.2.1⟩).IsAlt := fun E ↦
    (isAlt_traceCompBilinForm_iff _).mp fun x ↦ by
      rw [traceCompBilinForm_apply, trace_fBalancedBilinFormEquiv_apply]; exact E.2.2.1 x
  let toCodiff : intFBalancedAltSubmodule (F := F) L →ₗ[ℤ] codiff :=
    { toFun := fun E ↦
        let ψ := fBalancedBilinFormEquiv (F := F) ⟨E.1, E.2.1⟩
        ⟨ψ (b 0) (b 1), (hmem_iff ⟨ψ, hAlt_of E⟩).mp <|
          (traceCompBilinForm_int_on_iff_codifferent L ψ).mp fun x hx y hy ↦ by
            rw [traceCompBilinForm_apply, trace_fBalancedBilinFormEquiv_apply]
            exact E.2.2.2 x hx y hy⟩
      map_add' := fun E₁ E₂ ↦ Subtype.ext <| by
        change (fBalancedBilinFormEquiv (F := F)
          ((⟨E₁.1, E₁.2.1⟩ : fBalancedBilinFormSubmodule F V) + ⟨E₂.1, E₂.2.1⟩)) (b 0) (b 1) = _
        rw [map_add]; rfl
      map_smul' := fun k E ↦ Subtype.ext <| by
        have hsm : (⟨(k • E).1, (k • E).2.1⟩ : fBalancedBilinFormSubmodule F V) =
            (k : ℚ) • ⟨E.1, E.2.1⟩ := Subtype.ext <| by
          ext x y; change (k : ℤ) • E.1 x y = (k : ℚ) * E.1 x y; simp [zsmul_eq_mul]
        change (fBalancedBilinFormEquiv (F := F) ⟨(k • E).1, (k • E).2.1⟩) (b 0) (b 1) =
          (k : ℤ) • (fBalancedBilinFormEquiv (F := F) ⟨E.1, E.2.1⟩) (b 0) (b 1)
        rw [hsm, map_smul]; simp [Algebra.smul_def] }
  refine ⟨LinearEquiv.ofBijective toCodiff ⟨fun E₁ E₂ h ↦ Subtype.ext ?_, fun c ↦ ?_⟩⟩
  · have hψ : fBalancedBilinFormEquiv (F := F) ⟨E₁.1, E₁.2.1⟩ =
        fBalancedBilinFormEquiv (F := F) ⟨E₂.1, E₂.2.1⟩ := congrArg Subtype.val <|
      (altBilinFormFinTwoEquiv b).injective
        (a₁ := ⟨fBalancedBilinFormEquiv (F := F) ⟨E₁.1, E₁.2.1⟩, hAlt_of E₁⟩)
        (a₂ := ⟨fBalancedBilinFormEquiv (F := F) ⟨E₂.1, E₂.2.1⟩, hAlt_of E₂⟩) <| by
          simpa [altBilinFormFinTwoEquiv_apply, toCodiff] using congrArg Subtype.val h
    ext x y; rw [← trace_fBalancedBilinFormEquiv_apply ⟨E₁.1, E₁.2.1⟩,
      ← trace_fBalancedBilinFormEquiv_apply ⟨E₂.1, E₂.2.1⟩, hψ]
  · let ψ := (altBilinFormFinTwoEquiv b).symm c.1
    refine ⟨⟨traceCompBilinForm (F := F) ψ.1, traceCompBilinForm_isFBalanced ψ.1,
      (isAlt_traceCompBilinForm_iff ψ.1).mpr ψ.2,
      (traceCompBilinForm_int_on_iff_codifferent L ψ.1).mpr <| (hmem_iff ψ).mpr <| by
        change altBilinFormFinTwoEquiv b ψ ∈ codiff
        rw [(altBilinFormFinTwoEquiv b).apply_symm_apply]; exact c.2⟩, Subtype.ext ?_⟩
    change (fBalancedBilinFormEquiv (F := F)
      ((fBalancedBilinFormEquiv (F := F)).symm ψ.1)) (b 0) (b 1) = c.1
    rw [LinearEquiv.apply_symm_apply]; exact (altBilinFormFinTwoEquiv b).apply_symm_apply c.1

end TraceBilin
end NumberFieldCodiff
end CodifferentDualitySection

/-! ### 3. Deligne–Pappas / Rapoport Polarization Duality and Prime-to-`p` Separability -/

section DelignePappasSeparabilitySection
open TauCeti.AlgebraicGeometry.AbelianVariety
open PaperLib.AlgebraicGeometry.AbelianVariety

/-- **Prime-to-`p` separability of abelian-variety isogenies**: an isogeny `lam : A ⟶ B` over `K`
whose degree is a unit in `K` has bijective tangent map, is étale, and has étale kernel. -/
theorem etale_of_isIsogeny_of_isUnit_degree {K : Type u} [Field K]
    {A B : TauCeti.AlgebraicGeometry.AbelianVariety K}
    (lam : A ⟶ B) (hlam : IsIsogeny lam) (hdeg : IsUnit (degree lam : K)) :
    Etale (Hom.toSchemeHom lam) ∧ Etale (Limits.kernel (Hom.toGrpHom lam)).X.hom ∧
      Function.Bijective (tangentMap lam) := by
  have hcomp :
      tangentMap (IsIsogeny.dual hlam) ∘ₗ tangentMap lam = ((degree lam : K) • LinearMap.id) := by
    rw [← tangentMap_comp, IsIsogeny.comp_dual, tangentMap_mulBy, Int.cast_natCast]
  have hinj : Function.Injective (tangentMap lam) := fun v₁ v₂ hv ↦ by
    have h1 := congrArg (fun f ↦ f v₁) hcomp; have h2 := congrArg (fun f ↦ f v₂) hcomp
    simp only [LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.id_apply] at h1 h2
    exact smul_right_injective _ hdeg.ne_zero (h1.symm.trans (congrArg _ hv |>.trans h2))
  have het : Etale (Hom.toSchemeHom lam) :=
    (etale_toSchemeHom_iff_tangentMap_injective_of_dim_eq lam (IsIsogeny.dim_eq hlam)).mpr hinj
  exact ⟨het, ker_def lam ▸ hlam.etale_toSchemeHom_iff_etale_ker.mp het,
    (tangentMap_injective_iff_bijective_of_dim_eq lam (IsIsogeny.dim_eq hlam)).mp hinj⟩

/-- **Deligne–Pappas / Rapoport polarization duality**: combines the narrow-class bijection,
coprime-to-`m` integral-ideal representation of any `M : RMPolarizationModule F`, and étaleness of
prime-to-`p` degree isogenies and their kernels over `K`. -/
theorem delignePappas_rapoportPolarization_duality {F : Type u} [Field F] [NumberField F]
    (M : RMPolarizationModule F) {m : ℤ} (hm : m ≠ 0)
    {K : Type v} [Field K] {A B : TauCeti.AlgebraicGeometry.AbelianVariety K}
    (lam : A ⟶ B) (hlam : IsIsogeny lam) (hdeg : IsUnit (degree lam : K)) :
    Function.Bijective (narrowClassGroupEquivRMPolarizationModuleClass F) ∧
    (∃ J : (Ideal (𝓞 F))⁰,
      Nonempty (RMPolarizationModule.Equiv M
        (RMPolarizationModule.ofFractionalIdeal (FractionalIdeal.mk0 F J))) ∧
      IsCoprime (Ideal.absNorm (J : Ideal (𝓞 F)) : ℤ) m) ∧
    (Etale (Hom.toSchemeHom lam) ∧ Etale (Limits.kernel (Hom.toGrpHom lam)).X.hom ∧
      Function.Bijective (tangentMap lam)) := by
  refine ⟨(narrowClassGroupEquivRMPolarizationModuleClass F).bijective, ?_,
    etale_of_isIsogeny_of_isUnit_degree lam hlam hdeg⟩
  let c := (narrowClassGroupEquivRMPolarizationModuleClass F).symm (RMPolarizationModuleClass.mk M)
  obtain ⟨J, hJeq, hcop⟩ := NumberField.NarrowClassGroup.exists_mk0_eq_and_isCoprime_absNorm c hm
  refine ⟨J, RMPolarizationModuleClass.mk_eq_mk_iff.mp ?_, hcop⟩
  have h1 := congrArg (narrowClassGroupEquivRMPolarizationModuleClass F) hJeq
  rw [Equiv.apply_symm_apply, ← NumberField.NarrowClassGroup.mk_mk0 J,
    narrowClassGroupEquivRMPolarizationModuleClass_mk,
    RMPolarizationModuleClass.ofFractionalIdeal_def] at h1
  exact h1.symm

/-- Concrete `0`-axiom positive and negative sharpness witnesses across `ℚ`,
`QuadraticAlgebra ℚ (-1) 0`, `ZMod 2`, and `WeierstrassCurve.toAbelianVariety`. -/
theorem exists_rmPolarization_etale_and_nonEtale_witnesses :
    (PaperLib.LinearMap.IsRosatiPositive (LinearMap.id : ℚ →ₗ[ℚ] ℚ) (LinearMap.id : ℚ →ₗ[ℚ] ℚ) ∧
      NumberField.IsTotallyPositive (1 : ℚ)) ∧
    (PaperLib.StarAlgebra.IsRosatiPositive
        (QuadraticAlgebra.trace : QuadraticAlgebra ℚ (-1) 0 →ₗ[ℚ] ℚ) ∧
      star (⟨0, 1⟩ : QuadraticAlgebra ℚ (-1) 0) ≠ ⟨0, 1⟩) ∧
    (∃ (W : WeierstrassCurve (ZMod 2)) (_ : W.IsElliptic),
      let E := W.toAbelianVariety
      IsIsogeny (mulBy E 3) ∧ Etale (Hom.toSchemeHom (mulBy E 3)) ∧
        Etale (Limits.kernel (Hom.toGrpHom (mulBy E 3))).X.hom ∧
        IsIsogeny (mulBy E 2) ∧ ¬ Etale (Hom.toSchemeHom (mulBy E 2))) := by
  refine ⟨⟨⟨fun _ ↦ rfl, fun _ _ ↦ by simp [mul_comm], fun _ ↦ rfl,
      fun _ hx ↦ mul_self_pos.mpr hx⟩, NumberField.isTotallyPositive_one⟩,
    ⟨PaperLib.StarAlgebra.isRosatiPositive_quadraticAlgebra_neg one_pos, fun h ↦ by
      have h1 := congrArg QuadraticAlgebra.im h
      rw [QuadraticAlgebra.im_star] at h1; norm_num at h1⟩, ?_⟩
  let W := f2SupersingularCurve
  have h3_iso := isIsogeny_mulBy_toAbelianVariety W (by norm_num : (3 : ℤ) ≠ 0)
  have h3_et := etale_mulBy_of_ne_zero W.toAbelianVariety (by decide : ((3 : ℤ) : ZMod 2) ≠ 0)
  exact ⟨W, inferInstance, h3_iso, h3_et,
    ker_def (mulBy W.toAbelianVariety 3) ▸ h3_iso.etale_toSchemeHom_iff_etale_ker.mp h3_et,
    isIsogeny_mulBy_toAbelianVariety W (by norm_num : (2 : ℤ) ≠ 0),
    (not_unramified_and_not_etale_mulBy_of_charP_dvd (A := W.toAbelianVariety) 2
      (by norm_num : (2 : ℤ) ∣ 2) (by rw [W.dim_toAbelianVariety]; decide)).2.2⟩

end DelignePappasSeparabilitySection

end

end AlgebraicGeometry.RMRosatiSerreTate
