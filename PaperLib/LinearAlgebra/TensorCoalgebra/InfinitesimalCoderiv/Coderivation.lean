module

public import PaperLib.Algebra.Bialgebra.Infinitesimal
public import PaperLib.Algebra.Coalgebra.Basic
public import PaperLib.Algebra.Coalgebra.Coderivation
public import TauCeti.LinearAlgebra.TensorCoalgebra.Coaugmented.Basic
public import TauCeti.LinearAlgebra.TensorCoalgebra.Primitives

import PaperLib.LinearAlgebra.TensorCoalgebra.InfinitesimalCoderiv.Infinitesimal

/-!
# Sweedler Concatenation Lift and Classification of `(f, g)`-Coderivations

This module constructs the universal Sweedler concatenation `(f, g)`-coderivation lift
`TauCeti.TensorWords.coderivAlongLift` along coalgebra homomorphisms
`f, g : C →ₗc[K] TauCeti.TensorWords K M`, proves unconditionally that it produces an
`(f, g)`-coderivation whose single-letter projection recovers the input linear map, establishes the
`K`-linear classification equivalence `TauCeti.TensorWords.coderivationAlongEquiv` over conilpotent
coaugmented `K`-coalgebras `C`, and exhibits a nonzero example over `ℤ`.

## Main declarations

- `TauCeti.TensorWords.coderivAlongLift`, `TauCeti.TensorWords.coderivAlongLift_def`,
  `TauCeti.TensorWords.toConv_coderivAlongLift`, `TauCeti.TensorWords.Repr.coderivAlongLift_apply`:
  Sweedler concatenation `(f, g)`-coderivation lift in the convolution ring and explicit Sweedler
  evaluation formula.
- `TauCeti.TensorWords.isCoderivationAlong_coderivAlongLift`,
  `TauCeti.TensorWords.counit_comp_coderivAlongLift`,
  `TauCeti.TensorWords.counit_coderivAlongLift_apply`,
  `TauCeti.TensorWords.letter_comp_reducedProjection_comp_coderivAlongLift`,
  `TauCeti.TensorWords.letter_reducedProjection_coderivAlongLift_apply`: unconditional
  `(f, g)`-coderivation property, counit vanishing, and single-letter projection section.
- `TauCeti.TensorWords.IsCoderivationAlong.eq_zero_of_letter_comp_reducedProjection_eq_zero`,
  `TauCeti.TensorWords.IsCoderivationAlong.eq_coderivAlongLift`,
  `TauCeti.TensorWords.coderivationAlongEquiv`,
  `TauCeti.TensorWords.coderivationAlongEquiv_def`,
  `TauCeti.TensorWords.coderivationAlongEquiv_apply`,
  `TauCeti.TensorWords.coderivationAlongEquiv_symm_apply`: rigidity and `K`-linear classification
  of `(f, g)`-coderivations over conilpotent coaugmented coalgebras.
- `TauCeti.TensorWords.exists_coderivAlongLift_ne_zero_int`: nonzero example on `C = ℤ`.
-/

public section

open scoped TensorProduct
open WithConv

namespace TauCeti

namespace TensorWords

section Helpers

variable {K M : Type*} [CommRing K] [AddCommGroup M] [Module K M]

private noncomputable def mulLeftRTensorHom :
    TensorWords K M →ₗ[K] (TensorWords K M ⊗[K] TensorWords K M →ₗ[K]
      TensorWords K M ⊗[K] TensorWords K M) where
  toFun w := (LinearMap.mulLeft K w).rTensor (TensorWords K M)
  map_add' w₁ w₂ := LinearMap.ext fun _ ↦ by
    have hm : LinearMap.mulLeft K (w₁ + w₂) = LinearMap.mulLeft K w₁ + LinearMap.mulLeft K w₂ :=
      LinearMap.ext fun z ↦ add_mul w₁ w₂ z
    rw [hm, LinearMap.rTensor_add, LinearMap.add_apply]
  map_smul' r w := LinearMap.ext fun _ ↦ by
    have hm : LinearMap.mulLeft K (r • w) = r • LinearMap.mulLeft K w :=
      LinearMap.ext fun z ↦ smul_mul_assoc r w z
    rw [hm, LinearMap.rTensor_smul, RingHom.id_apply, LinearMap.smul_apply]

private noncomputable def mulRightLTensorHom :
    TensorWords K M →ₗ[K] (TensorWords K M ⊗[K] TensorWords K M →ₗ[K]
      TensorWords K M ⊗[K] TensorWords K M) where
  toFun w := (LinearMap.mulRight K w).lTensor (TensorWords K M)
  map_add' w₁ w₂ := LinearMap.ext fun _ ↦ by
    have hm : LinearMap.mulRight K (w₁ + w₂) = LinearMap.mulRight K w₁ + LinearMap.mulRight K w₂ :=
      LinearMap.ext fun z ↦ mul_add z w₁ w₂
    rw [hm, LinearMap.lTensor_add, LinearMap.add_apply]
  map_smul' r w := LinearMap.ext fun _ ↦ by
    have hm : LinearMap.mulRight K (r • w) = r • LinearMap.mulRight K w :=
      LinearMap.ext fun z ↦ mul_smul_comm r z w
    rw [hm, LinearMap.lTensor_smul, RingHom.id_apply, LinearMap.smul_apply]

private lemma deconcatenation_mul_ofLetter_mul (a b : TensorWords K M) (m : M) :
    let ι := reducedInclusion K M (ReducedTensorWords.ofLetter K M m)
    deconcatenation K M (a * ι * b) =
      (LinearMap.mulLeft K (a * ι)).rTensor (TensorWords K M) (deconcatenation K M b) +
        (LinearMap.mulRight K (ι * b)).lTensor (TensorWords K M) (deconcatenation K M a) := by
  intro ι
  rw [deconcatenation_mul (a * ι) b, deconcatenation_mul a ι,
    deconcatenation_reducedInclusion_ofLetter m]
  simp only [map_sub, map_add, LinearMap.rTensor_tmul, LinearMap.lTensor_tmul,
    LinearMap.mulLeft_apply, LinearMap.mulRight_apply, mul_one, one_mul]
  have hcomm : (LinearMap.mulRight K b).lTensor (TensorWords K M) ∘ₗ
        (LinearMap.mulRight K ι).lTensor (TensorWords K M) =
      (LinearMap.mulRight K (ι * b)).lTensor (TensorWords K M) := by
    rw [← LinearMap.lTensor_comp]
    exact congrArg (LinearMap.lTensor (TensorWords K M))
      (LinearMap.ext fun z ↦ mul_assoc z ι b)
  have happ := LinearMap.congr_fun hcomm (deconcatenation K M a)
  simp only [LinearMap.comp_apply] at happ
  rw [happ]
  abel

end Helpers

/-! ### 1. Sweedler concatenation `(f, g)`-coderivation lift -/

section CoderivAlong

variable {K M C : Type*} [CommRing K] [AddCommGroup M] [Module K M]
  [AddCommGroup C] [Module K C] [Coalgebra K C]

/-- The Sweedler concatenation `(f, g)`-coderivation lift `Λ_{f, g} : (C →ₗ[K] M) →ₗ[K]
(C →ₗ[K] TensorWords K M)` along `K`-coalgebra homomorphisms `f, g : C →ₗc[K] TensorWords K M`,
defined in the convolution ring `WithConv (C →ₗ[K] TensorWords K M)` by
`θ ↦ f * (ι_M ∘ θ) * g`. -/
noncomputable def coderivAlongLift (f g : C →ₗc[K] TensorWords K M) :
    (C →ₗ[K] M) →ₗ[K] (C →ₗ[K] TensorWords K M) where
  toFun θ :=
    (toConv f.toLinearMap *
      toConv ((reducedInclusion K M ∘ₗ ReducedTensorWords.ofLetter K M) ∘ₗ θ) *
      toConv g.toLinearMap).ofConv
  map_add' θ₁ θ₂ := by rw [LinearMap.comp_add, toConv_add, mul_add, add_mul]; rfl
  map_smul' r θ := by rw [LinearMap.comp_smul, toConv_smul, mul_smul_comm, smul_mul_assoc]; rfl

/-- Definitional convolution formula for `TensorWords.coderivAlongLift`. -/
theorem coderivAlongLift_def (f g : C →ₗc[K] TensorWords K M) (θ : C →ₗ[K] M) :
    coderivAlongLift f g θ =
      (toConv f.toLinearMap *
        toConv ((reducedInclusion K M ∘ₗ ReducedTensorWords.ofLetter K M) ∘ₗ θ) *
        toConv g.toLinearMap).ofConv := (rfl)

/-- In `WithConv (C →ₗ[K] TensorWords K M)`, `coderivAlongLift f g θ` equals
`toConv f * toConv (ι_M ∘ θ) * toConv g`. -/
@[simp, grind =]
theorem toConv_coderivAlongLift (f g : C →ₗc[K] TensorWords K M) (θ : C →ₗ[K] M) :
    toConv (coderivAlongLift f g θ) =
      toConv f.toLinearMap *
        toConv ((reducedInclusion K M ∘ₗ ReducedTensorWords.ofLetter K M) ∘ₗ θ) *
        toConv g.toLinearMap := (rfl)

/-- Explicit Sweedler sum evaluation of `coderivAlongLift f g θ c` on iterated coproduct
representations `rep` of `c` and `repL i` of `rep.left i`. -/
theorem Repr.coderivAlongLift_apply {c : C} {ι : Type*} (rep : Coalgebra.Repr K c ι)
    {κ : ι → Type*} (repL : ∀ i, Coalgebra.Repr K (rep.left i) (κ i))
    (f g : C →ₗc[K] TensorWords K M) (θ : C →ₗ[K] M) :
    coderivAlongLift f g θ c =
      ∑ i ∈ rep.index, ∑ j ∈ (repL i).index,
        f ((repL i).left j) *
          reducedInclusion K M (ReducedTensorWords.ofLetter K M (θ ((repL i).right j))) *
          g (rep.right i) := by
  change (toConv f.toLinearMap *
      toConv ((reducedInclusion K M ∘ₗ ReducedTensorWords.ofLetter K M) ∘ₗ θ) *
      toConv g.toLinearMap) c = _
  rw [rep.convMul_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [(repL i).convMul_apply, Finset.sum_mul]
  rfl

/-- Unconditionally for any `K`-coalgebra `C`, any coalgebra homomorphisms
`f, g : C →ₗc[K] TensorWords K M`, and any `K`-linear map `θ : C →ₗ[K] M`,
`coderivAlongLift f g θ` is an `(f, g)`-coderivation. -/
theorem isCoderivationAlong_coderivAlongLift (f g : C →ₗc[K] TensorWords K M)
    (θ : C →ₗ[K] M) :
    Coalgebra.IsCoderivationAlong f g (coderivAlongLift f g θ) := by
  rw [Coalgebra.isCoderivationAlong_iff_comul_apply]
  intro c
  let W := TensorWords K M
  let rep := Coalgebra.Repr.arbitrary K c
  let a₁ := fun i ↦ Coalgebra.Repr.arbitrary K (rep.left i)
  let a₂ := fun i ↦ Coalgebra.Repr.arbitrary K (rep.right i)
  let h : C →ₗ[K] W := (reducedInclusion K M ∘ₗ ReducedTensorWords.ofLetter K M) ∘ₗ θ
  let fh : C →ₗ[K] W := (toConv f.toLinearMap * toConv h).ofConv
  let hg : C →ₗ[K] W := (toConv h * toConv g.toLinearMap).ofConv
  have hcoassoc := Coalgebra.sum_tmul_tmul_eq rep a₁ a₂
  have hLHS : Coalgebra.comul (R := K) (coderivAlongLift f g θ c) =
      (∑ i ∈ rep.index, ∑ j ∈ (a₁ i).index,
        mulLeftRTensorHom (f ((a₁ i).left j) * h ((a₁ i).right j))
          (deconcatenation K M (g (rep.right i)))) +
      (∑ i ∈ rep.index, ∑ j ∈ (a₁ i).index,
        mulRightLTensorHom (h ((a₁ i).right j) * g (rep.right i))
          (deconcatenation K M (f ((a₁ i).left j)))) := by
    rw [comul_eq_deconcatenation, Repr.coderivAlongLift_apply rep a₁ f g θ, map_sum,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ deconcatenation_mul_ofLetter_mul _ _ _
  have h1_step1 : ∑ i ∈ rep.index, ∑ j ∈ (a₁ i).index,
        mulLeftRTensorHom (f ((a₁ i).left j) * h ((a₁ i).right j))
          (deconcatenation K M (g (rep.right i))) =
      ∑ i ∈ rep.index, ∑ k ∈ (a₂ i).index,
        (fh (rep.left i) * g ((a₂ i).left k)) ⊗ₜ[K] g ((a₂ i).right k) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hfh : ∑ j ∈ (a₁ i).index, f ((a₁ i).left j) * h ((a₁ i).right j) = fh (rep.left i) :=
      ((a₁ i).convMul_apply (toConv f.toLinearMap) (toConv h)).symm
    have hg_c : deconcatenation K M (g (rep.right i)) =
        ∑ k ∈ (a₂ i).index, g ((a₂ i).left k) ⊗ₜ[K] g ((a₂ i).right k) := by
      rw [← comul_eq_deconcatenation, ← CoalgHomClass.map_comp_comul_apply g (rep.right i),
        ← (a₂ i).eq, map_sum]; rfl
    rw [← LinearMap.sum_apply, ← map_sum, hfh, hg_c, map_sum]; rfl
  let φ₁ : C ⊗[K] (C ⊗[K] C) →ₗ[K] W ⊗[K] W :=
    (LinearMap.mul' K W).rTensor W ∘ₗ (TensorProduct.assoc K W W W).symm.toLinearMap ∘ₗ
      TensorProduct.map fh (TensorProduct.map g.toLinearMap g.toLinearMap)
  have h1_coassoc : ∑ i ∈ rep.index, ∑ k ∈ (a₂ i).index,
        (fh (rep.left i) * g ((a₂ i).left k)) ⊗ₜ[K] g ((a₂ i).right k) =
      ∑ i ∈ rep.index, ∑ j ∈ (a₁ i).index,
        (fh ((a₁ i).left j) * g ((a₁ i).right j)) ⊗ₜ[K] g (rep.right i) := by
    have hc := congrArg φ₁ hcoassoc
    simp only [φ₁, map_sum, LinearMap.comp_apply, TensorProduct.map_tmul,
      CoalgHom.toLinearMap_eq_ofClass, CoalgHom.coe_linearMapOfClass,
      LinearEquiv.coe_toLinearMap, TensorProduct.assoc_symm_tmul,
      LinearMap.rTensor_tmul, LinearMap.mul'_apply] at hc
    exact hc.symm
  have h1_final : ∑ i ∈ rep.index, ∑ j ∈ (a₁ i).index,
        (fh ((a₁ i).left j) * g ((a₁ i).right j)) ⊗ₜ[K] g (rep.right i) =
      TensorProduct.map (coderivAlongLift f g θ) g.toLinearMap (Coalgebra.comul (R := K) c) := by
    rw [← rep.eq, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hd : coderivAlongLift f g θ (rep.left i) =
        ∑ j ∈ (a₁ i).index, fh ((a₁ i).left j) * g ((a₁ i).right j) :=
      (a₁ i).convMul_apply (toConv fh) (toConv g.toLinearMap)
    rw [TensorProduct.map_tmul, hd, TensorProduct.sum_tmul]; rfl
  let φ₂ : C ⊗[K] (C ⊗[K] C) →ₗ[K] W ⊗[K] W :=
    (LinearMap.mul' K W).lTensor W ∘ₗ (TensorProduct.assoc K W W W).toLinearMap ∘ₗ
      TensorProduct.map (deconcatenation K M ∘ₗ f.toLinearMap)
        (LinearMap.mul' K W ∘ₗ TensorProduct.map h g.toLinearMap)
  have hφ₂_tmul (x y z : C) :
      φ₂ (x ⊗ₜ[K] (y ⊗ₜ[K] z)) = mulRightLTensorHom (h y * g z) (deconcatenation K M (f x)) := by
    have heq : (LinearMap.mul' K W).lTensor W ∘ₗ (TensorProduct.assoc K W W W).toLinearMap ∘ₗ
          (TensorProduct.mk K (W ⊗[K] W) W).flip (h y * g z) =
        (LinearMap.mulRight K (h y * g z)).lTensor W :=
      TensorProduct.ext' fun _ _ ↦ rfl
    exact LinearMap.congr_fun heq (deconcatenation K M (f x))
  have h2_coassoc : ∑ i ∈ rep.index, ∑ j ∈ (a₁ i).index,
        mulRightLTensorHom (h ((a₁ i).right j) * g (rep.right i))
          (deconcatenation K M (f ((a₁ i).left j))) =
      ∑ i ∈ rep.index, ∑ k ∈ (a₂ i).index,
        mulRightLTensorHom (h ((a₂ i).left k) * g ((a₂ i).right k))
          (deconcatenation K M (f (rep.left i))) := by
    simpa only [map_sum, hφ₂_tmul] using congrArg φ₂ hcoassoc
  have h2_step2 : ∑ i ∈ rep.index, ∑ k ∈ (a₂ i).index,
        mulRightLTensorHom (h ((a₂ i).left k) * g ((a₂ i).right k))
          (deconcatenation K M (f (rep.left i))) =
      ∑ i ∈ rep.index, ∑ j ∈ (a₁ i).index,
        f ((a₁ i).left j) ⊗ₜ[K] (f ((a₁ i).right j) * hg (rep.right i)) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hhg : ∑ k ∈ (a₂ i).index, h ((a₂ i).left k) * g ((a₂ i).right k) = hg (rep.right i) :=
      ((a₂ i).convMul_apply (toConv h) (toConv g.toLinearMap)).symm
    have hf_c : deconcatenation K M (f (rep.left i)) =
        ∑ j ∈ (a₁ i).index, f ((a₁ i).left j) ⊗ₜ[K] f ((a₁ i).right j) := by
      rw [← comul_eq_deconcatenation, ← CoalgHomClass.map_comp_comul_apply f (rep.left i),
        ← (a₁ i).eq, map_sum]; rfl
    rw [← LinearMap.sum_apply, ← map_sum, hhg, hf_c, map_sum]; rfl
  let φ₃ : C ⊗[K] (C ⊗[K] C) →ₗ[K] W ⊗[K] W :=
    (LinearMap.mul' K W).lTensor W ∘ₗ
      TensorProduct.map f.toLinearMap (TensorProduct.map f.toLinearMap hg)
  have h2_coassoc2 : ∑ i ∈ rep.index, ∑ j ∈ (a₁ i).index,
        f ((a₁ i).left j) ⊗ₜ[K] (f ((a₁ i).right j) * hg (rep.right i)) =
      ∑ i ∈ rep.index, ∑ k ∈ (a₂ i).index,
        f (rep.left i) ⊗ₜ[K] (f ((a₂ i).left k) * hg ((a₂ i).right k)) := by
    have hc := congrArg φ₃ hcoassoc
    simp only [φ₃, map_sum, LinearMap.comp_apply, TensorProduct.map_tmul,
      CoalgHom.toLinearMap_eq_ofClass, CoalgHom.coe_linearMapOfClass,
      LinearMap.lTensor_tmul, LinearMap.mul'_apply] at hc
    exact hc
  have h2_final : ∑ i ∈ rep.index, ∑ k ∈ (a₂ i).index,
        f (rep.left i) ⊗ₜ[K] (f ((a₂ i).left k) * hg ((a₂ i).right k)) =
      TensorProduct.map f.toLinearMap (coderivAlongLift f g θ) (Coalgebra.comul (R := K) c) := by
    have hd_eq : coderivAlongLift f g θ = (toConv f.toLinearMap * toConv hg).ofConv :=
      congrArg WithConv.ofConv
        (mul_assoc (toConv f.toLinearMap) (toConv h) (toConv g.toLinearMap))
    rw [← rep.eq, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hd : coderivAlongLift f g θ (rep.right i) =
        ∑ k ∈ (a₂ i).index, f ((a₂ i).left k) * hg ((a₂ i).right k) := by
      rw [hd_eq]; exact (a₂ i).convMul_apply (toConv f.toLinearMap) (toConv hg)
    rw [TensorProduct.map_tmul, hd, TensorProduct.tmul_sum]; rfl
  rw [hLHS, h1_step1, h1_coassoc, h1_final, h2_coassoc, h2_step2, h2_coassoc2, h2_final, add_comm]

/-- For any `K`-coalgebra `C`, `counit K M ∘ₗ coderivAlongLift f g θ = 0`. -/
@[simp, grind =]
theorem counit_comp_coderivAlongLift (f g : C →ₗc[K] TensorWords K M) (θ : C →ₗ[K] M) :
    counit K M ∘ₗ coderivAlongLift f g θ = 0 :=
  (isCoderivationAlong_coderivAlongLift f g θ).counit_comp_eq_zero

/-- Pointwise counit vanishing: `counit K M (coderivAlongLift f g θ c) = 0` for every `c : C`. -/
@[simp, grind =]
theorem counit_coderivAlongLift_apply (f g : C →ₗc[K] TensorWords K M) (θ : C →ₗ[K] M)
    (c : C) : counit K M (coderivAlongLift f g θ c) = 0 :=
  (isCoderivationAlong_coderivAlongLift f g θ).counit_apply_eq_zero c

/-- Unconditionally for any `K`-coalgebra `C`, any coalgebra homomorphisms
`f, g : C →ₗc[K] TensorWords K M`, and any `K`-linear map `θ : C →ₗ[K] M`, projecting
`coderivAlongLift f g θ` onto single letters recovers `θ`. -/
@[simp, grind =]
theorem letter_comp_reducedProjection_comp_coderivAlongLift
    (f g : C →ₗc[K] TensorWords K M) (θ : C →ₗ[K] M) :
    (ReducedTensorWords.letter K M ∘ₗ reducedProjection K M) ∘ₗ
      coderivAlongLift f g θ = θ := by
  refine LinearMap.ext fun c ↦ ?_
  let rep := Coalgebra.Repr.arbitrary K c
  let a₁ := fun i ↦ Coalgebra.Repr.arbitrary K (rep.left i)
  have happ : ReducedTensorWords.letter K M (reducedProjection K M (coderivAlongLift f g θ c)) =
      ∑ i ∈ rep.index, ∑ j ∈ (a₁ i).index,
        ReducedTensorWords.letter K M (reducedProjection K M
          (f ((a₁ i).left j) *
            reducedInclusion K M (ReducedTensorWords.ofLetter K M (θ ((a₁ i).right j))) *
            g (rep.right i))) := by
    rw [Repr.coderivAlongLift_apply rep a₁ f g θ, map_sum, map_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [map_sum, map_sum]
  simp only [LinearMap.comp_apply]
  rw [happ]
  calc ∑ i ∈ rep.index, ∑ j ∈ (a₁ i).index,
        ReducedTensorWords.letter K M (reducedProjection K M
          (f ((a₁ i).left j) *
            reducedInclusion K M (ReducedTensorWords.ofLetter K M (θ ((a₁ i).right j))) *
            g (rep.right i)))
      = ∑ i ∈ rep.index, ∑ j ∈ (a₁ i).index,
          (Coalgebra.counit (R := K) ((a₁ i).left j) *
            Coalgebra.counit (R := K) (rep.right i)) • θ ((a₁ i).right j) :=
        Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
          have hf_c : counit K M (f ((a₁ i).left j)) =
              Coalgebra.counit (R := K) ((a₁ i).left j) :=
            CoalgHomClass.counit_comp_apply f ((a₁ i).left j)
          have hg_c : counit K M (g (rep.right i)) =
              Coalgebra.counit (R := K) (rep.right i) :=
            CoalgHomClass.counit_comp_apply g (rep.right i)
          rw [letter_reducedProjection_mul_ofLetter_mul, hf_c, hg_c]
    _ = ∑ i ∈ rep.index, Coalgebra.counit (R := K) (rep.right i) •
          θ (∑ j ∈ (a₁ i).index, Coalgebra.counit (R := K) ((a₁ i).left j) • (a₁ i).right j) :=
        Finset.sum_congr rfl fun i _ ↦ by
          rw [map_sum, Finset.smul_sum]
          exact Finset.sum_congr rfl fun j _ ↦ by rw [map_smul, smul_smul, mul_comm]
    _ = θ (∑ i ∈ rep.index, Coalgebra.counit (R := K) (rep.right i) • rep.left i) := by
        rw [map_sum]
        exact Finset.sum_congr rfl fun i _ ↦ by rw [Coalgebra.sum_counit_smul (a₁ i), map_smul]
    _ = θ c := by
        have hsc : ∑ i ∈ rep.index, Coalgebra.counit (R := K) (rep.right i) • rep.left i = c := by
          simpa only [map_sum, TensorProduct.rid_tmul, one_smul] using
            congrArg (TensorProduct.rid K C) (Coalgebra.sum_tmul_counit_eq rep)
        rw [hsc]

/-- Pointwise single-letter projection of `coderivAlongLift f g θ`: for every `c : C`,
`letter (reducedProjection (coderivAlongLift f g θ c)) = θ c`. -/
@[simp, grind =]
theorem letter_reducedProjection_coderivAlongLift_apply
    (f g : C →ₗc[K] TensorWords K M) (θ : C →ₗ[K] M) (c : C) :
    ReducedTensorWords.letter K M (reducedProjection K M (coderivAlongLift f g θ c)) = θ c :=
  LinearMap.congr_fun (letter_comp_reducedProjection_comp_coderivAlongLift f g θ) c

end CoderivAlong

/-! ### 2. Classification of `(f, g)`-coderivations over conilpotent coaugmented coalgebras -/

section ConilpotentCoderivAlong

variable {K M C : Type*} [CommRing K] [AddCommGroup M] [Module K M]
  [AddCommGroup C] [Module K C] [Coalgebra K C] [Coalgebra.Coaugmented K C]

/-- Over a conilpotent coaugmented `K`-coalgebra `C`, any `(f, g)`-coderivation
`d : C →ₗ[K] TensorWords K M` along coaugmentation-preserving coalgebra homomorphisms `f, g` whose
single-letter projection vanishes is identically zero. -/
theorem IsCoderivationAlong.eq_zero_of_letter_comp_reducedProjection_eq_zero
    (hconil : ∀ x ∈ LinearMap.ker (Coalgebra.counit (R := K) (A := C)),
      ∃ p, x ∈ InfinitesimalBialgebra.primFiltration (Coalgebra.reducedComul K C) p)
    {f g : C →ₗc[K] TensorWords K M}
    (hf : f (Coalgebra.coaugUnit K C) = 1) (hg : g (Coalgebra.coaugUnit K C) = 1)
    {d : C →ₗ[K] TensorWords K M} (hd : Coalgebra.IsCoderivationAlong f g d)
    (hπ : (ReducedTensorWords.letter K M ∘ₗ reducedProjection K M) ∘ₗ d = 0) :
    d = 0 := by
  have hd_inc (c : C) : d c = reducedInclusion K M (reducedProjection K M (d c)) := by
    have h := reducedInclusion_reducedProjection_add_algebraMap_counit K M (d c)
    rw [show counit K M (d c) = 0 from hd.counit_apply_eq_zero c, map_zero, add_zero] at h
    exact h.symm
  have hde : d (Coalgebra.coaugUnit K C) = 0 := by
    have hsp := hd.isSkewPrimitiveElem_of_isGroupLikeElem (Coalgebra.isGroupLikeElem_coaugUnit K C)
    rw [hf, hg] at hsp
    have h0 := LinearMap.congr_fun hπ (Coalgebra.coaugUnit K C)
    simp only [LinearMap.comp_apply, LinearMap.zero_apply] at h0
    rw [eq_reducedInclusion_ofLetter_of_isSkewPrimitiveElem hsp, h0, map_zero, map_zero]
  have hp_fil : ∀ (p : ℕ) (x : C),
      x ∈ InfinitesimalBialgebra.primFiltration (Coalgebra.reducedComul K C) p → d x = 0 := by
    intro p
    induction p with
    | zero =>
      intro x hx0
      rw [InfinitesimalBialgebra.primFiltration_zero, Submodule.mem_bot] at hx0
      rw [hx0, map_zero]
    | succ p ih =>
      intro x hxp
      rw [hd_inc x]
      suffices hp0 : reducedProjection K M (d x) = 0 by rw [hp0, map_zero]
      refine ReducedTensorWords.eq_of_deconcatenation_eq_of_letter_eq K M ?_ ?_
      · rw [map_zero]
        let P := TensorProduct.map (reducedProjection K M) (reducedProjection K M)
        have hP : ReducedTensorWords.deconcatenation K M (reducedProjection K M (d x)) =
            P (Coalgebra.comul (R := K) (d x)) := by
          rw [comul_eq_deconcatenation, ← LinearMap.comp_apply,
            ← map_reducedProjection_comp_deconcatenation, LinearMap.comp_apply]
        have hΔx : Coalgebra.comul (R := K) x =
            Coalgebra.coaugUnit K C ⊗ₜ[K] x + x ⊗ₜ[K] Coalgebra.coaugUnit K C +
              Coalgebra.reducedComul K C x := by rw [Coalgebra.reducedComul_apply]; abel
        obtain ⟨t, ht⟩ := (InfinitesimalBialgebra.mem_primFiltration_succ_iff _ p x).1 hxp
        have hvan1 : P (TensorProduct.map f.toLinearMap d (Coalgebra.reducedComul K C x)) = 0 := by
          rw [← ht]
          exact TensorProduct.inductionOn t
            (fun a b ↦ by
              simp [P, ih b.1 b.2, TensorProduct.tmul_zero])
            (fun _ _ hu hv ↦ by rw [map_add, map_add, map_add, hu, hv, add_zero])
        have hvan2 : P (TensorProduct.map d g.toLinearMap (Coalgebra.reducedComul K C x)) = 0 := by
          rw [← ht]
          exact TensorProduct.inductionOn t
            (fun a b ↦ by
              simp [P, ih a.1 a.2, TensorProduct.zero_tmul])
            (fun _ _ hu hv ↦ by rw [map_add, map_add, map_add, hu, hv, add_zero])
        have h1 : P (TensorProduct.map f.toLinearMap d (Coalgebra.comul (R := K) x)) = 0 := by
          rw [hΔx, map_add, map_add, map_add, map_add, hvan1]
          simp only [P, TensorProduct.map_tmul, CoalgHom.toLinearMap_eq_ofClass,
            CoalgHom.coe_linearMapOfClass, hf, hde, map_zero, reducedProjection_one,
            TensorProduct.zero_tmul, TensorProduct.tmul_zero, add_zero]
        have h2 : P (TensorProduct.map d g.toLinearMap (Coalgebra.comul (R := K) x)) = 0 := by
          rw [hΔx, map_add, map_add, map_add, map_add, hvan2]
          simp only [P, TensorProduct.map_tmul, CoalgHom.toLinearMap_eq_ofClass,
            CoalgHom.coe_linearMapOfClass, hg, hde, map_zero, reducedProjection_one,
            TensorProduct.zero_tmul, TensorProduct.tmul_zero, add_zero]
        rw [hP, hd.comul_apply x, map_add, h1, h2, add_zero]
      · rw [map_zero]; exact LinearMap.congr_fun hπ x
  refine LinearMap.ext fun c ↦ ?_
  have hsplit : c = Coalgebra.counit (R := K) c • Coalgebra.coaugUnit K C +
      Coalgebra.coaugProj K C c := by rw [Coalgebra.coaugProj_apply]; abel
  obtain ⟨p, hp⟩ := hconil (Coalgebra.coaugProj K C c)
    (LinearMap.mem_ker.2 (Coalgebra.counit_coaugProj_apply K C c))
  rw [hsplit, map_add, map_smul, hde, smul_zero, zero_add, hp_fil p _ hp, LinearMap.zero_apply]

/-- Over a conilpotent coaugmented `K`-coalgebra `C`, every `(f, g)`-coderivation
`d : C →ₗ[K] TensorWords K M` along coaugmentation-preserving coalgebra homomorphisms `f, g` equals
the Sweedler concatenation lift of its single-letter projection. -/
theorem IsCoderivationAlong.eq_coderivAlongLift
    (hconil : ∀ x ∈ LinearMap.ker (Coalgebra.counit (R := K) (A := C)),
      ∃ p, x ∈ InfinitesimalBialgebra.primFiltration (Coalgebra.reducedComul K C) p)
    {f g : C →ₗc[K] TensorWords K M}
    (hf : f (Coalgebra.coaugUnit K C) = 1) (hg : g (Coalgebra.coaugUnit K C) = 1)
    {d : C →ₗ[K] TensorWords K M} (hd : Coalgebra.IsCoderivationAlong f g d) :
    d = coderivAlongLift f g ((ReducedTensorWords.letter K M ∘ₗ reducedProjection K M) ∘ₗ d) := by
  refine sub_eq_zero.mp
    (IsCoderivationAlong.eq_zero_of_letter_comp_reducedProjection_eq_zero hconil hf hg
      (hd.sub (isCoderivationAlong_coderivAlongLift f g _)) ?_)
  rw [LinearMap.comp_sub, letter_comp_reducedProjection_comp_coderivAlongLift, sub_self]

/-- `K`-linear classification equivalence `Coder_K(C, TensorWords K M; f, g) ≃ₗ[K] (C →ₗ[K] M)`
for any conilpotent coaugmented `K`-coalgebra `C` and coaugmentation-preserving coalgebra
homomorphisms `f, g : C →ₗc[K] TensorWords K M`, sending `d` to `π_M ∘ d` with inverse
`coderivAlongLift f g`. -/
noncomputable def coderivationAlongEquiv
    (hconil : ∀ x ∈ LinearMap.ker (Coalgebra.counit (R := K) (A := C)),
      ∃ p, x ∈ InfinitesimalBialgebra.primFiltration (Coalgebra.reducedComul K C) p)
    {f g : C →ₗc[K] TensorWords K M}
    (hf : f (Coalgebra.coaugUnit K C) = 1) (hg : g (Coalgebra.coaugUnit K C) = 1) :
    Coalgebra.coderivationSubmodule f g ≃ₗ[K] (C →ₗ[K] M) where
  toFun d := (ReducedTensorWords.letter K M ∘ₗ reducedProjection K M) ∘ₗ d.val
  invFun θ := ⟨coderivAlongLift f g θ,
    Coalgebra.mem_coderivationSubmodule.2 (isCoderivationAlong_coderivAlongLift f g θ)⟩
  left_inv d := Subtype.ext (IsCoderivationAlong.eq_coderivAlongLift hconil hf hg
    (Coalgebra.mem_coderivationSubmodule.1 d.property)).symm
  right_inv θ := letter_comp_reducedProjection_comp_coderivAlongLift f g θ
  map_add' d₁ d₂ := LinearMap.ext fun _ ↦ by simp
  map_smul' r d := LinearMap.ext fun _ ↦ by simp

/-- Definitional forward map of `TensorWords.coderivationAlongEquiv`. -/
theorem coderivationAlongEquiv_def
    (hconil : ∀ x ∈ LinearMap.ker (Coalgebra.counit (R := K) (A := C)),
      ∃ p, x ∈ InfinitesimalBialgebra.primFiltration (Coalgebra.reducedComul K C) p)
    {f g : C →ₗc[K] TensorWords K M}
    (hf : f (Coalgebra.coaugUnit K C) = 1) (hg : g (Coalgebra.coaugUnit K C) = 1)
    (d : Coalgebra.coderivationSubmodule f g) :
    coderivationAlongEquiv hconil hf hg d =
      (ReducedTensorWords.letter K M ∘ₗ reducedProjection K M) ∘ₗ d.val := (rfl)

/-- Pointwise evaluation of the forward map of `TensorWords.coderivationAlongEquiv`:
`coderivationAlongEquiv hconil hf hg d c = letter (reducedProjection (d.val c))`. -/
@[simp, grind =]
theorem coderivationAlongEquiv_apply
    (hconil : ∀ x ∈ LinearMap.ker (Coalgebra.counit (R := K) (A := C)),
      ∃ p, x ∈ InfinitesimalBialgebra.primFiltration (Coalgebra.reducedComul K C) p)
    {f g : C →ₗc[K] TensorWords K M}
    (hf : f (Coalgebra.coaugUnit K C) = 1) (hg : g (Coalgebra.coaugUnit K C) = 1)
    (d : Coalgebra.coderivationSubmodule f g) (c : C) :
    coderivationAlongEquiv hconil hf hg d c =
      ReducedTensorWords.letter K M (reducedProjection K M (d.val c)) := (rfl)

/-- Underlying linear map of the inverse of `TensorWords.coderivationAlongEquiv`:
`((coderivationAlongEquiv hconil hf hg).symm θ).val = coderivAlongLift f g θ`. -/
@[simp, grind =]
theorem coderivationAlongEquiv_symm_apply
    (hconil : ∀ x ∈ LinearMap.ker (Coalgebra.counit (R := K) (A := C)),
      ∃ p, x ∈ InfinitesimalBialgebra.primFiltration (Coalgebra.reducedComul K C) p)
    {f g : C →ₗc[K] TensorWords K M}
    (hf : f (Coalgebra.coaugUnit K C) = 1) (hg : g (Coalgebra.coaugUnit K C) = 1)
    (θ : C →ₗ[K] M) :
    ((coderivationAlongEquiv hconil hf hg).symm θ).val = coderivAlongLift f g θ := (rfl)

end ConilpotentCoderivAlong

/-! ### 3. Nonzero example over `ℤ` -/

/-- Over `C = ℤ`, there exist coalgebra homomorphisms `f, g : ℤ →ₗc[ℤ] TensorWords ℤ ℤ` and a
`ℤ`-linear map `θ : ℤ →ₗ[ℤ] ℤ` whose Sweedler concatenation lift `coderivAlongLift f g θ` is a
nonzero `(f, g)`-coderivation. -/
theorem exists_coderivAlongLift_ne_zero_int :
    ∃ (f g : ℤ →ₗc[ℤ] TensorWords ℤ ℤ) (θ : ℤ →ₗ[ℤ] ℤ),
      coderivAlongLift f g θ ≠ 0 ∧
        Coalgebra.IsCoderivationAlong f g (coderivAlongLift f g θ) := by
  refine ⟨coaugmentation ℤ ℤ, coaugmentation ℤ ℤ, LinearMap.id, fun h0 ↦ ?_,
    isCoderivationAlong_coderivAlongLift _ _ _⟩
  have h1 := congrArg (fun d : ℤ →ₗ[ℤ] TensorWords ℤ ℤ ↦
    ReducedTensorWords.letter ℤ ℤ (reducedProjection ℤ ℤ (d 1))) h0
  rw [letter_reducedProjection_coderivAlongLift_apply, LinearMap.id_apply,
    LinearMap.zero_apply, map_zero, map_zero] at h1
  exact one_ne_zero h1

end TensorWords

end TauCeti

end
