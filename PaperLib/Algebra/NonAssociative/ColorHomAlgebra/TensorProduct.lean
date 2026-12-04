module

public import PaperLib.Algebra.NonAssociative.ColorHomAlgebra.Basic
public import Mathlib.LinearAlgebra.TensorProduct.Basic

import TauCeti.Algebra.DirectSum.Internal
import TauCeti.LinearAlgebra.TensorProduct.Decomposition

/-!
# Graded Tensor Products and Multilinear Extensions for Color Hom-Algebras

This module develops the total $\Gamma$-grading on tensor products of $\Gamma$-graded $R$-modules
and universal homogeneous extension operators for linear and bilinear maps out of tensor products:

1. **Total tensor grading and decomposition**:
   - `PaperLib.ColorHom.tensorGrading`: the degree-$k$ summand
     $\sum_{i+j=k} \mathcal{A}_i \otimes_R \mathcal{B}_j \subseteq A \otimes_R B$,
   - `PaperLib.ColorHom.tensorGrading_def`, `PaperLib.ColorHom.tmul_mem_tensorGrading`,
     `PaperLib.ColorHom.tensorGrading_induction`,
   - `PaperLib.ColorHom.instDecompositionTensorGrading`: internal direct-sum decomposition of
     $A \otimes_R B$ by `tensorGrading 𝒜 ℬ`,
   - `PaperLib.ColorHom.isEvenLinearMap_tensorProdMap`: functoriality of even linear maps under
     `TensorProduct.map`.
2. **Homogeneous linear and bilinear extensions**:
   - `PaperLib.ColorHom.tensorLinearExtend`, `PaperLib.ColorHom.tensorLinearExtend_tmul`,
     `PaperLib.ColorHom.tensorLinearExtend_ext`,
   - `PaperLib.ColorHom.tensorBilinearExtend`, `PaperLib.ColorHom.tensorBilinearExtend_tmul`,
     `PaperLib.ColorHom.tensorBilinearExtend_ext`,
     `PaperLib.ColorHom.isEvenBilinearMap_tensorBilinearExtend`.

## Main declarations

- `PaperLib.ColorHom.tensorGrading`, `PaperLib.ColorHom.tensorGrading_def`,
  `PaperLib.ColorHom.tmul_mem_tensorGrading`, `PaperLib.ColorHom.tensorGrading_induction`,
  `PaperLib.ColorHom.instDecompositionTensorGrading`.
- `PaperLib.ColorHom.isEvenLinearMap_tensorProdMap`.
- `PaperLib.ColorHom.tensorLinearExtend`, `PaperLib.ColorHom.tensorLinearExtend_tmul`,
  `PaperLib.ColorHom.tensorLinearExtend_of_mem`, `PaperLib.ColorHom.tensorLinearExtend_ext`.
- `PaperLib.ColorHom.tensorBilinearExtend`, `PaperLib.ColorHom.tensorBilinearExtend_tmul`,
  `PaperLib.ColorHom.tensorBilinearExtend_of_mem`, `PaperLib.ColorHom.tensorBilinearExtend_ext`,
  `PaperLib.ColorHom.isEvenBilinearMap_tensorBilinearExtend`.
-/

public section

open scoped DirectSum TensorProduct

namespace PaperLib.ColorHom

/-! ### 1. Total grading on tensor products and internal decomposition -/

section TensorGrading

variable {Γ R A B : Type*} [Add Γ] [CommSemiring R]
variable [AddCommMonoid A] [Module R A] [AddCommMonoid B] [Module R B]

/-- The total `Γ`-grading on `A ⊗[R] B`: degree `k` is the supremum of the images of
`𝒜 i × ℬ j` over all `i, j : Γ` with `i + j = k`. -/
@[expose] def tensorGrading (𝒜 : Γ → Submodule R A) (ℬ : Γ → Submodule R B) (k : Γ) :
    Submodule R (A ⊗[R] B) :=
  ⨆ (i : Γ) (j : Γ) (_ : i + j = k), Submodule.map₂ (TensorProduct.mk R A B) (𝒜 i) (ℬ j)

/-- Definitional unfolding of `tensorGrading`. -/
theorem tensorGrading_def (𝒜 : Γ → Submodule R A) (ℬ : Γ → Submodule R B) (k : Γ) :
    tensorGrading 𝒜 ℬ k =
      ⨆ (i : Γ) (j : Γ) (_ : i + j = k), Submodule.map₂ (TensorProduct.mk R A B) (𝒜 i) (ℬ j) :=
  rfl

/-- Pure tensors `a ⊗ₜ[R] b` of homogeneous elements belong to `tensorGrading 𝒜 ℬ (i + j)`. -/
theorem tmul_mem_tensorGrading {𝒜 : Γ → Submodule R A} {ℬ : Γ → Submodule R B}
    {i j : Γ} {a : A} {b : B} (ha : a ∈ 𝒜 i) (hb : b ∈ ℬ j) :
    a ⊗ₜ[R] b ∈ tensorGrading 𝒜 ℬ (i + j) :=
  Submodule.mem_iSup_of_mem i <| Submodule.mem_iSup_of_mem j <| Submodule.mem_iSup_of_mem rfl <|
    Submodule.apply_mem_map₂ (TensorProduct.mk R A B) ha hb

/-- Induction principle for elements of `tensorGrading 𝒜 ℬ k`: every property holding for `0`,
for pure tensors `a ⊗ₜ[R] b` with `a ∈ 𝒜 i`, `b ∈ ℬ j`, `i + j = k`, and closed under addition
holds for every element of `tensorGrading 𝒜 ℬ k`. -/
theorem tensorGrading_induction {𝒜 : Γ → Submodule R A} {ℬ : Γ → Submodule R B} {k : Γ}
    {motive : ∀ x : A ⊗[R] B, x ∈ tensorGrading 𝒜 ℬ k → Prop}
    (zero : motive 0 (Submodule.zero_mem _))
    (tmul : ∀ ⦃i j : Γ⦄ (hij : i + j = k) ⦃a : A⦄ ⦃b : B⦄
      (ha : a ∈ 𝒜 i) (hb : b ∈ ℬ j),
      motive (a ⊗ₜ[R] b) (hij ▸ tmul_mem_tensorGrading ha hb))
    (add : ∀ ⦃x y : A ⊗[R] B⦄ (hx : x ∈ tensorGrading 𝒜 ℬ k)
      (hy : y ∈ tensorGrading 𝒜 ℬ k),
      motive x hx → motive y hy → motive (x + y) (Submodule.add_mem _ hx hy))
    {x : A ⊗[R] B} (hx : x ∈ tensorGrading 𝒜 ℬ k) :
    motive x hx := by
  let P (u : A ⊗[R] B) : Prop := ∃ hu : u ∈ tensorGrading 𝒜 ℬ k, motive u hu
  have hzero : P 0 := ⟨Submodule.zero_mem _, zero⟩
  have hadd : ∀ u₁ u₂, P u₁ → P u₂ → P (u₁ + u₂) := fun _ _ ⟨hu₁, hm₁⟩ ⟨hu₂, hm₂⟩ ↦
    ⟨Submodule.add_mem _ hu₁ hu₂, add hu₁ hu₂ hm₁ hm₂⟩
  refine Exists.elim ?_ fun (hx : x ∈ tensorGrading 𝒜 ℬ k) (hm : motive x hx) ↦ hm
  refine Submodule.iSup_induction _ (motive := P) hx (fun i u hi ↦ ?_) hzero hadd
  refine Submodule.iSup_induction _ (motive := P) hi (fun j v hj ↦ ?_) hzero hadd
  refine Submodule.iSup_induction _ (motive := P) hj (fun hij w hw ↦ ?_) hzero hadd
  refine Submodule.iSup_induction _ (motive := P) hw ?_ hzero hadd
  rintro ⟨a, ha⟩ y ⟨b, hb, rfl⟩
  exact ⟨hij ▸ tmul_mem_tensorGrading ha hb, tmul hij ha hb⟩

end TensorGrading

section TensorGradingDecomp

variable {Γ R A B : Type*} [Add Γ] [DecidableEq Γ] [CommSemiring R]
variable [AddCommMonoid A] [Module R A] [AddCommMonoid B] [Module R B]

/-- Internal direct-sum decomposition of `A ⊗[R] B` by `tensorGrading 𝒜 ℬ`. -/
noncomputable instance instDecompositionTensorGrading
    (𝒜 : Γ → Submodule R A) [DirectSum.Decomposition 𝒜]
    (ℬ : Γ → Submodule R B) [DirectSum.Decomposition ℬ] :
    DirectSum.Decomposition (tensorGrading 𝒜 ℬ) :=
  have h : DirectSum.IsInternal (tensorGrading 𝒜 ℬ) := by
    have hFib := DirectSum.IsInternal.iSup_fiber
      (DirectSum.IsInternal.tensorProduct 𝒜 ℬ
        (DirectSum.Decomposition.isInternal 𝒜)
        (DirectSum.Decomposition.isInternal ℬ))
      (fun p : Γ × Γ ↦ p.1 + p.2)
    have hEq :
        (fun k ↦ ⨆ p : Γ × Γ, ⨆ _ : p.1 + p.2 = k,
          Submodule.map₂ (TensorProduct.mk R A B) (𝒜 p.1) (ℬ p.2)) =
        tensorGrading 𝒜 ℬ :=
      funext fun _ ↦ iSup_prod
    exact hEq ▸ hFib
  h.chooseDecomposition

end TensorGradingDecomp

section TensorProdMap

variable {Γ R A B : Type*} [Add Γ] [CommRing R]
variable [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]

/-- The tensor product of two even linear maps is an even linear map with respect to
`tensorGrading`. -/
theorem isEvenLinearMap_tensorProdMap
    {𝒜 : Γ → Submodule R A} {ℬ : Γ → Submodule R B}
    {f : Module.End R A} {g : Module.End R B}
    (hf : IsEvenLinearMap 𝒜 𝒜 f) (hg : IsEvenLinearMap ℬ ℬ g) :
    IsEvenLinearMap (tensorGrading 𝒜 ℬ) (tensorGrading 𝒜 ℬ) (TensorProduct.map f g) := by
  intro k x hx
  induction hx using tensorGrading_induction with
  | zero => simp
  | tmul hij ha hb =>
    rw [TensorProduct.map_tmul]
    exact hij ▸ tmul_mem_tensorGrading (hf ha) (hg hb)
  | add _ _ hx hy =>
    rw [map_add]
    exact Submodule.add_mem _ hx hy

end TensorProdMap

/-! ### 2. Homogeneous linear and bilinear extensions on tensor products -/

section TensorLinearExtend

variable {Γ R A B P : Type*} [DecidableEq Γ] [CommRing R]
variable [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
variable [AddCommGroup P] [Module R P]

/-- Unique `R`-linear extension of a family of homogeneous bilinear maps `𝒜 i →ₗ[R] ℬ j →ₗ[R] P`
to `(A ⊗[R] B) →ₗ[R] P`. -/
noncomputable def tensorLinearExtend
    (𝒜 : Γ → Submodule R A) [DirectSum.Decomposition 𝒜]
    (ℬ : Γ → Submodule R B) [DirectSum.Decomposition ℬ]
    (f : ∀ i j : Γ, 𝒜 i →ₗ[R] ℬ j →ₗ[R] P) : (A ⊗[R] B) →ₗ[R] P :=
  TensorProduct.lift (bilinearHomogeneousExtend 𝒜 ℬ f)

/-- Evaluation of `tensorLinearExtend` on a pure tensor of homogeneous subtype elements. -/
@[simp]
theorem tensorLinearExtend_tmul
    (𝒜 : Γ → Submodule R A) [DirectSum.Decomposition 𝒜]
    (ℬ : Γ → Submodule R B) [DirectSum.Decomposition ℬ]
    (f : ∀ i j : Γ, 𝒜 i →ₗ[R] ℬ j →ₗ[R] P)
    {i j : Γ} (a : 𝒜 i) (b : ℬ j) :
    tensorLinearExtend 𝒜 ℬ f ((a : A) ⊗ₜ[R] (b : B)) = f i j a b := by
  rw [tensorLinearExtend, TensorProduct.lift.tmul,
    bilinearHomogeneousExtend_of_mem 𝒜 ℬ f a.2 b.2]

/-- Evaluation of `tensorLinearExtend` on a pure tensor of elements with membership proofs. -/
theorem tensorLinearExtend_of_mem
    (𝒜 : Γ → Submodule R A) [DirectSum.Decomposition 𝒜]
    (ℬ : Γ → Submodule R B) [DirectSum.Decomposition ℬ]
    (f : ∀ i j : Γ, 𝒜 i →ₗ[R] ℬ j →ₗ[R] P)
    {i j : Γ} {a : A} {b : B} (ha : a ∈ 𝒜 i) (hb : b ∈ ℬ j) :
    tensorLinearExtend 𝒜 ℬ f (a ⊗ₜ[R] b) = f i j ⟨a, ha⟩ ⟨b, hb⟩ :=
  tensorLinearExtend_tmul 𝒜 ℬ f ⟨a, ha⟩ ⟨b, hb⟩

/-- Extensionality for linear maps out of `A ⊗[R] B`: agreement on all pure tensors of
homogeneous elements suffices. -/
theorem tensorLinearExtend_ext
    {𝒜 : Γ → Submodule R A} [DirectSum.Decomposition 𝒜]
    {ℬ : Γ → Submodule R B} [DirectSum.Decomposition ℬ]
    {f g : (A ⊗[R] B) →ₗ[R] P}
    (h : ∀ ⦃i j : Γ⦄ ⦃a : A⦄ ⦃b : B⦄, a ∈ 𝒜 i → b ∈ ℬ j →
      f (a ⊗ₜ[R] b) = g (a ⊗ₜ[R] b)) :
    f = g := by
  refine TensorProduct.ext (bilinearMap_ext_of_mem (ℳ := 𝒜) (𝒩 := ℬ) fun _ _ _ _ ha hb ↦ ?_)
  exact h ha hb

end TensorLinearExtend

section TensorBilinearExtend

variable {Γ R A B C D P : Type*} [DecidableEq Γ] [CommRing R]
variable [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
variable [AddCommGroup C] [Module R C] [AddCommGroup D] [Module R D]
variable [AddCommGroup P] [Module R P]

private noncomputable def tensorLinearExtendLM
    (𝒞 : Γ → Submodule R C) [DirectSum.Decomposition 𝒞]
    (𝒟 : Γ → Submodule R D) [DirectSum.Decomposition 𝒟] :
    (∀ j₁ j₂ : Γ, 𝒞 j₁ →ₗ[R] 𝒟 j₂ →ₗ[R] P) →ₗ[R] ((C ⊗[R] D) →ₗ[R] P) where
  toFun := tensorLinearExtend 𝒞 𝒟
  map_add' f₁ f₂ := tensorLinearExtend_ext (𝒜 := 𝒞) (ℬ := 𝒟) fun _ _ _ _ hc hd ↦ by
    simp only [LinearMap.add_apply, tensorLinearExtend_of_mem 𝒞 𝒟 _ hc hd, Pi.add_apply]
  map_smul' r f := tensorLinearExtend_ext (𝒜 := 𝒞) (ℬ := 𝒟) fun _ _ _ _ hc hd ↦ by
    simp only [RingHom.id_apply, LinearMap.smul_apply, tensorLinearExtend_of_mem 𝒞 𝒟 _ hc hd,
      Pi.smul_apply]

private def pi₂LM {M : Type*} [AddCommMonoid M] [Module R M]
    {N : Γ → Γ → Type*} [∀ j₁ j₂, AddCommMonoid (N j₁ j₂)]
    [∀ j₁ j₂, Module R (N j₁ j₂)] :
    (∀ j₁ j₂ : Γ, M →ₗ[R] N j₁ j₂) →ₗ[R] (M →ₗ[R] ∀ j₁ j₂ : Γ, N j₁ j₂) where
  toFun g := LinearMap.pi fun j₁ ↦ LinearMap.pi fun j₂ ↦ g j₁ j₂
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Unique `R`-bilinear extension of a family of multilinear maps on four homogeneous summands
`𝒜 i₁ →ₗ[R] ℬ i₂ →ₗ[R] 𝒞 j₁ →ₗ[R] 𝒟 j₂ →ₗ[R] P` to `(A ⊗[R] B) →ₗ[R] (C ⊗[R] D) →ₗ[R] P`. -/
noncomputable def tensorBilinearExtend
    (𝒜 : Γ → Submodule R A) [DirectSum.Decomposition 𝒜]
    (ℬ : Γ → Submodule R B) [DirectSum.Decomposition ℬ]
    (𝒞 : Γ → Submodule R C) [DirectSum.Decomposition 𝒞]
    (𝒟 : Γ → Submodule R D) [DirectSum.Decomposition 𝒟]
    (f : ∀ i₁ i₂ j₁ j₂ : Γ, 𝒜 i₁ →ₗ[R] ℬ i₂ →ₗ[R] 𝒞 j₁ →ₗ[R] 𝒟 j₂ →ₗ[R] P) :
    (A ⊗[R] B) →ₗ[R] (C ⊗[R] D) →ₗ[R] P :=
  tensorLinearExtend 𝒜 ℬ fun i₁ i₂ ↦
    ((LinearMap.llcomp R (ℬ i₂) _ _ (tensorLinearExtendLM 𝒞 𝒟)).comp
      (pi₂LM (M := ℬ i₂) (N := fun j₁ j₂ ↦ 𝒞 j₁ →ₗ[R] 𝒟 j₂ →ₗ[R] P))).comp
      (LinearMap.pi fun j₁ ↦ LinearMap.pi fun j₂ ↦ f i₁ i₂ j₁ j₂)

/-- Evaluation of `tensorBilinearExtend` on two pure tensors of homogeneous subtype elements. -/
@[simp]
theorem tensorBilinearExtend_tmul
    (𝒜 : Γ → Submodule R A) [DirectSum.Decomposition 𝒜]
    (ℬ : Γ → Submodule R B) [DirectSum.Decomposition ℬ]
    (𝒞 : Γ → Submodule R C) [DirectSum.Decomposition 𝒞]
    (𝒟 : Γ → Submodule R D) [DirectSum.Decomposition 𝒟]
    (f : ∀ i₁ i₂ j₁ j₂ : Γ, 𝒜 i₁ →ₗ[R] ℬ i₂ →ₗ[R] 𝒞 j₁ →ₗ[R] 𝒟 j₂ →ₗ[R] P)
    {i₁ i₂ j₁ j₂ : Γ} (a : 𝒜 i₁) (b : ℬ i₂) (c : 𝒞 j₁) (d : 𝒟 j₂) :
    tensorBilinearExtend 𝒜 ℬ 𝒞 𝒟 f ((a : A) ⊗ₜ[R] (b : B)) ((c : C) ⊗ₜ[R] (d : D)) =
      f i₁ i₂ j₁ j₂ a b c d := by
  rw [tensorBilinearExtend, tensorLinearExtend_tmul 𝒜 ℬ _ a b]
  exact tensorLinearExtend_tmul 𝒞 𝒟 _ c d

/-- Evaluation of `tensorBilinearExtend` on two pure tensors with membership proofs. -/
theorem tensorBilinearExtend_of_mem
    (𝒜 : Γ → Submodule R A) [DirectSum.Decomposition 𝒜]
    (ℬ : Γ → Submodule R B) [DirectSum.Decomposition ℬ]
    (𝒞 : Γ → Submodule R C) [DirectSum.Decomposition 𝒞]
    (𝒟 : Γ → Submodule R D) [DirectSum.Decomposition 𝒟]
    (f : ∀ i₁ i₂ j₁ j₂ : Γ, 𝒜 i₁ →ₗ[R] ℬ i₂ →ₗ[R] 𝒞 j₁ →ₗ[R] 𝒟 j₂ →ₗ[R] P)
    {i₁ i₂ j₁ j₂ : Γ} {a : A} {b : B} {c : C} {d : D}
    (ha : a ∈ 𝒜 i₁) (hb : b ∈ ℬ i₂) (hc : c ∈ 𝒞 j₁) (hd : d ∈ 𝒟 j₂) :
    tensorBilinearExtend 𝒜 ℬ 𝒞 𝒟 f (a ⊗ₜ[R] b) (c ⊗ₜ[R] d) =
      f i₁ i₂ j₁ j₂ ⟨a, ha⟩ ⟨b, hb⟩ ⟨c, hc⟩ ⟨d, hd⟩ :=
  tensorBilinearExtend_tmul 𝒜 ℬ 𝒞 𝒟 f ⟨a, ha⟩ ⟨b, hb⟩ ⟨c, hc⟩ ⟨d, hd⟩

/-- Extensionality for bilinear maps `(A ⊗[R] B) →ₗ[R] (C ⊗[R] D) →ₗ[R] P`: agreement on all
pairs of pure tensors of homogeneous elements suffices. -/
theorem tensorBilinearExtend_ext
    {𝒜 : Γ → Submodule R A} [DirectSum.Decomposition 𝒜]
    {ℬ : Γ → Submodule R B} [DirectSum.Decomposition ℬ]
    {𝒞 : Γ → Submodule R C} [DirectSum.Decomposition 𝒞]
    {𝒟 : Γ → Submodule R D} [DirectSum.Decomposition 𝒟]
    {f g : (A ⊗[R] B) →ₗ[R] (C ⊗[R] D) →ₗ[R] P}
    (h : ∀ ⦃i₁ i₂ j₁ j₂ : Γ⦄ ⦃a : A⦄ ⦃b : B⦄ ⦃c : C⦄ ⦃d : D⦄,
      a ∈ 𝒜 i₁ → b ∈ ℬ i₂ → c ∈ 𝒞 j₁ → d ∈ 𝒟 j₂ →
      f (a ⊗ₜ[R] b) (c ⊗ₜ[R] d) = g (a ⊗ₜ[R] b) (c ⊗ₜ[R] d)) :
    f = g :=
  tensorLinearExtend_ext (𝒜 := 𝒜) (ℬ := ℬ) fun _ _ _ _ ha hb ↦
    tensorLinearExtend_ext (𝒜 := 𝒞) (ℬ := 𝒟) fun _ _ _ _ hc hd ↦ h ha hb hc hd

/-- A homogeneous extension `tensorBilinearExtend` is even whenever its homogeneous pieces map
into `Pgr ((i₁ + i₂) + (j₁ + j₂))`. -/
theorem isEvenBilinearMap_tensorBilinearExtend [AddCommGroup Γ]
    {𝒜 : Γ → Submodule R A} [DirectSum.Decomposition 𝒜]
    {ℬ : Γ → Submodule R B} [DirectSum.Decomposition ℬ]
    {𝒞 : Γ → Submodule R C} [DirectSum.Decomposition 𝒞]
    {𝒟 : Γ → Submodule R D} [DirectSum.Decomposition 𝒟]
    {Pgr : Γ → Submodule R P}
    {f : ∀ i₁ i₂ j₁ j₂ : Γ, 𝒜 i₁ →ₗ[R] ℬ i₂ →ₗ[R] 𝒞 j₁ →ₗ[R] 𝒟 j₂ →ₗ[R] P}
    (hf : ∀ ⦃i₁ i₂ j₁ j₂ : Γ⦄ (a : 𝒜 i₁) (b : ℬ i₂) (c : 𝒞 j₁) (d : 𝒟 j₂),
      f i₁ i₂ j₁ j₂ a b c d ∈ Pgr ((i₁ + i₂) + (j₁ + j₂))) :
    IsEvenBilinearMap (tensorGrading 𝒜 ℬ) (tensorGrading 𝒞 𝒟) Pgr
      (tensorBilinearExtend 𝒜 ℬ 𝒞 𝒟 f) := by
  intro k l x y hx hy
  induction hx using tensorGrading_induction with
  | zero => simp
  | add _ _ hx₁ hx₂ =>
    simp only [map_add, LinearMap.add_apply]
    exact Submodule.add_mem _ hx₁ hx₂
  | tmul hij₁ ha hb =>
    induction hy using tensorGrading_induction with
    | zero => simp
    | add _ _ hy₁ hy₂ =>
      simp only [map_add]
      exact Submodule.add_mem _ hy₁ hy₂
    | tmul hij₂ hc hd =>
      rw [tensorBilinearExtend_of_mem 𝒜 ℬ 𝒞 𝒟 f ha hb hc hd, ← hij₁, ← hij₂]
      exact hf ⟨_, ha⟩ ⟨_, hb⟩ ⟨_, hc⟩ ⟨_, hd⟩

end TensorBilinearExtend

end PaperLib.ColorHom
