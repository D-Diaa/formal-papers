module

public import PaperLib.RepresentationTheory.Semilinear.Schur

/-!
# Closed Symmetric Monoidal Structure on Semilinear Representations

Over a commutative `k`-algebra `A`, both the `A`-linear homomorphism module `V₁ →ₗ[A] V₂` and the
tensor product `V₁ ⊗[A] V₂` carry canonical `(k, A)`-scalar-tower module structures. Building on
`PaperLib.RepresentationTheory.Semilinear.Schur`, this module endows `A`-semilinear
representations with a closed symmetric monoidal structure:

1. **Internal homomorphism representation** (`Representation.semilinearLinHom`): for a group `G`
   acting on `A` by `k`-algebra automorphisms, conjugation `(g • f) v = ρ₂ g (f (ρ₁ g⁻¹ v))`
   preserves `A`-linearity and defines an `A`-semilinear `k`-representation on `V₁ →ₗ[A] V₂` whose
   `G`-invariants coincide with `Representation.semilinearIntertwiningSubmodule k A ρ₁ ρ₂`.
2. **Semilinear dual and bidual reflexivity** (`Representation.semilinearDual`,
   `Representation.semilinearEvalEquiv`): specializing the target to
   `Representation.ofMulSemiringAction k G A` gives an `A`-semilinear dual representation on
   `Module.Dual A V` with equivariant evaluation and canonical bidual isomorphism on reflexive
   (in particular, finite free) `A`-modules.
3. **Twisted tensor products and symmetric monoidal coherence** (`TensorProduct.eq_map_of_tmul`,
   `Representation.semilinearTensor`, `Representation.semilinearTensorLid`,
   `Representation.semilinearTensorRid`, `Representation.semilinearTensorComm`,
   `Representation.semilinearTensorAssoc`): for any monoid `G`, diagonal twisted tensor products
   via `TensorProduct.map` form an `A`-semilinear representation satisfying left/right unitor,
   braiding, and associator `SemilinearEquiv` coherences.
4. **Tensor–Hom adjunction, contraction, and non-vacuity witnesses**
   (`Representation.semilinearTensorHomEquiv`,
   `Representation.semilinearIntertwiningTensorHomEquiv`,
   `Representation.isSemilinearIntertwining_contractLeft`): currying lifts to a `SemilinearEquiv`
   inducing a `k`-linear isomorphism on `A`-linear `G`-intertwiners, and `contractLeft A V`
   intertwines `V* ⊗[A] V →ₗ[A] A`.

## Main declarations

* `Representation.semilinearConjLinearMap`: conjugated `A`-linear map `v ↦ ρ₂ g (f (ρ₁ g⁻¹ v))`.
* `Representation.semilinearLinHom`: internal homomorphism `A`-semilinear representation on
  `V₁ →ₗ[A] V₂`, with composition equivariance (`Representation.semilinearLinHom_comp`) and
  fixed-point identifications (`Representation.monoidInvariants_semilinearLinHom_eq`,
  `Representation.invariants_semilinearLinHom_eq`).
* `Representation.semilinearDual`: semilinear dual representation on `Module.Dual A V`.
* `Representation.isSemilinearIntertwining_eval`, `Representation.semilinearEvalEquiv`,
  `Representation.semilinearEvalEquivOfFiniteFree`: bidual evaluation intertwiner and
  `SemilinearEquiv` on reflexive and finite free `A`-modules.
* `TensorProduct.eq_map_of_tmul`: uniqueness of the `σ`-semilinear tensor product
  `TensorProduct.map f₁ f₂` on elementary tensors.
* `Representation.semilinearTensor`, `Representation.semilinearTensorCongr`: diagonal
  `A`-semilinear representation on `V₁ ⊗[A] V₂` and its `SemilinearEquiv` congruence.
* `Representation.semilinearTensorLid`, `Representation.semilinearTensorRid`,
  `Representation.semilinearTensorComm`, `Representation.semilinearTensorAssoc`: symmetric monoidal
  coherence `SemilinearEquiv`s.
* `Representation.semilinearTensorHomEquiv`,
  `Representation.semilinearIntertwiningTensorHomEquiv`: semilinear tensor–hom adjunction at the
  level of internal homs and `k`-submodules of `A`-linear `G`-intertwiners.
* `Representation.semilinearTensorHomEquiv_symm_id_eq_contractLeft`,
  `Representation.isSemilinearIntertwining_contractLeft`: `G`-equivariant evaluation contraction
  `contractLeft A V : Module.Dual A V ⊗[A] V →ₗ[A] A`.
-/

public section

open scoped TensorProduct

namespace Representation

/-! ### 1. Internal homomorphism representation (`semilinearLinHom`) -/

section ConjLinearMap

variable (A : Type*) {k G V₁ V₂ : Type*}
  [Semiring k] [CommSemiring A] [Group G] [MulSemiringAction G A]
  [AddCommMonoid V₁] [Module k V₁] [Module A V₁]
  [AddCommMonoid V₂] [Module k V₂] [Module A V₂]

/-- Conjugation of an `A`-linear map `f : V₁ →ₗ[A] V₂` by `g : G` with respect to `A`-semilinear
group representations `ρ₁` and `ρ₂`, sending `v` to `ρ₂ g (f (ρ₁ g⁻¹ v))`. Because `ρ₁ g⁻¹` twists
scalars by `g⁻¹` and `ρ₂ g` twists scalars by `g`, the composite remains untwisted `A`-linear. -/
def semilinearConjLinearMap (ρ₁ : Representation k G V₁) (ρ₂ : Representation k G V₂)
    [IsSemilinear A ρ₁] [IsSemilinear A ρ₂] (g : G) (f : V₁ →ₗ[A] V₂) : V₁ →ₗ[A] V₂ where
  toFun v := ρ₂ g (f (ρ₁ g⁻¹ v))
  map_add' v w := by simp
  map_smul' a v := by
    rw [IsSemilinear.apply_smul g⁻¹ a v, f.map_smul, IsSemilinear.apply_smul g (g⁻¹ • a),
      smul_inv_smul, RingHom.id_apply]

/-- Definitional expansion of `Representation.semilinearConjLinearMap`. -/
theorem semilinearConjLinearMap_def (ρ₁ : Representation k G V₁) (ρ₂ : Representation k G V₂)
    [IsSemilinear A ρ₁] [IsSemilinear A ρ₂] (g : G) (f : V₁ →ₗ[A] V₂) :
    semilinearConjLinearMap A ρ₁ ρ₂ g f =
      { toFun := fun v ↦ ρ₂ g (f (ρ₁ g⁻¹ v))
        map_add' := fun v w ↦ by simp
        map_smul' := fun a v ↦ by
          rw [IsSemilinear.apply_smul g⁻¹ a v, f.map_smul, IsSemilinear.apply_smul g (g⁻¹ • a),
            smul_inv_smul, RingHom.id_apply] } :=
  (rfl)

/-- Pointwise formula for `Representation.semilinearConjLinearMap`. -/
@[simp, grind =]
theorem semilinearConjLinearMap_apply (ρ₁ : Representation k G V₁) (ρ₂ : Representation k G V₂)
    [IsSemilinear A ρ₁] [IsSemilinear A ρ₂] (g : G) (f : V₁ →ₗ[A] V₂) (v : V₁) :
    semilinearConjLinearMap A ρ₁ ρ₂ g f v = ρ₂ g (f (ρ₁ g⁻¹ v)) :=
  (rfl)

/-- Conjugation by `1 : G` acts trivially on `V₁ →ₗ[A] V₂`. -/
@[simp]
theorem semilinearConjLinearMap_one (ρ₁ : Representation k G V₁) (ρ₂ : Representation k G V₂)
    [IsSemilinear A ρ₁] [IsSemilinear A ρ₂] (f : V₁ →ₗ[A] V₂) :
    semilinearConjLinearMap A ρ₁ ρ₂ 1 f = f := by
  ext v
  simp

/-- Multiplicativity of `Representation.semilinearConjLinearMap` in the group element. -/
theorem semilinearConjLinearMap_mul (ρ₁ : Representation k G V₁) (ρ₂ : Representation k G V₂)
    [IsSemilinear A ρ₁] [IsSemilinear A ρ₂] (g h : G) (f : V₁ →ₗ[A] V₂) :
    semilinearConjLinearMap A ρ₁ ρ₂ (g * h) f =
      semilinearConjLinearMap A ρ₁ ρ₂ g (semilinearConjLinearMap A ρ₁ ρ₂ h f) := by
  ext v
  simp [mul_inv_rev]

/-- Conjugation fixes the zero `A`-linear map. -/
@[simp]
theorem semilinearConjLinearMap_zero (ρ₁ : Representation k G V₁) (ρ₂ : Representation k G V₂)
    [IsSemilinear A ρ₁] [IsSemilinear A ρ₂] (g : G) :
    semilinearConjLinearMap A ρ₁ ρ₂ g 0 = 0 := by
  ext v
  simp

/-- Additivity of `Representation.semilinearConjLinearMap` in the linear map argument. -/
theorem semilinearConjLinearMap_add (ρ₁ : Representation k G V₁) (ρ₂ : Representation k G V₂)
    [IsSemilinear A ρ₁] [IsSemilinear A ρ₂] (g : G) (f₁ f₂ : V₁ →ₗ[A] V₂) :
    semilinearConjLinearMap A ρ₁ ρ₂ g (f₁ + f₂) =
      semilinearConjLinearMap A ρ₁ ρ₂ g f₁ + semilinearConjLinearMap A ρ₁ ρ₂ g f₂ := by
  ext v
  simp

/-- `A`-semilinearity of `Representation.semilinearConjLinearMap` with respect to pointwise scalar
multiplication by `A`. -/
theorem semilinearConjLinearMap_smul_algebra (ρ₁ : Representation k G V₁)
    (ρ₂ : Representation k G V₂) [IsSemilinear A ρ₁] [IsSemilinear A ρ₂]
    (g : G) (a : A) (f : V₁ →ₗ[A] V₂) :
    semilinearConjLinearMap A ρ₁ ρ₂ g (a • f) =
      (g • a) • semilinearConjLinearMap A ρ₁ ρ₂ g f := by
  ext v
  simp [IsSemilinear.apply_smul]

end ConjLinearMap

section InternalHom

variable (A : Type*) {k G V₁ V₂ V₃ : Type*}
  [CommSemiring k] [CommSemiring A] [Algebra k A]
  [Group G] [MulSemiringAction G A]
  [AddCommMonoid V₁] [Module k V₁] [Module A V₁]
  [AddCommMonoid V₂] [Module k V₂] [Module A V₂] [IsScalarTower k A V₂]
  [AddCommMonoid V₃] [Module k V₃] [Module A V₃] [IsScalarTower k A V₃]

/-- The internal homomorphism `A`-semilinear representation of a group `G` on `V₁ →ₗ[A] V₂`,
acting by conjugation `(semilinearLinHom A ρ₁ ρ₂ g f) v = ρ₂ g (f (ρ₁ g⁻¹ v))`. -/
def semilinearLinHom (ρ₁ : Representation k G V₁) (ρ₂ : Representation k G V₂)
    [IsSemilinear A ρ₁] [IsSemilinear A ρ₂] : Representation k G (V₁ →ₗ[A] V₂) where
  toFun g :=
    { toFun := semilinearConjLinearMap A ρ₁ ρ₂ g
      map_add' := semilinearConjLinearMap_add A ρ₁ ρ₂ g
      map_smul' := fun c f ↦ by
        ext v
        simp }
  map_one' := by
    ext f v
    simp
  map_mul' g h := by
    ext f v
    simp [mul_inv_rev]

/-- Definitional expansion of `Representation.semilinearLinHom`. -/
theorem semilinearLinHom_def (ρ₁ : Representation k G V₁) (ρ₂ : Representation k G V₂)
    [IsSemilinear A ρ₁] [IsSemilinear A ρ₂] (g : G) (f : V₁ →ₗ[A] V₂) :
    semilinearLinHom A ρ₁ ρ₂ g f = semilinearConjLinearMap A ρ₁ ρ₂ g f :=
  (rfl)

/-- Pointwise evaluation of `Representation.semilinearLinHom`. -/
@[simp, grind =]
theorem semilinearLinHom_apply_apply (ρ₁ : Representation k G V₁) (ρ₂ : Representation k G V₂)
    [IsSemilinear A ρ₁] [IsSemilinear A ρ₂] (g : G) (f : V₁ →ₗ[A] V₂) (v : V₁) :
    semilinearLinHom A ρ₁ ρ₂ g f v = ρ₂ g (f (ρ₁ g⁻¹ v)) :=
  (rfl)

/-- The conjugation action on `V₁ →ₗ[A] V₂` is `A`-semilinear with respect to the pointwise
`A`-module structure `(a • f) v = a • f v`. -/
instance instIsSemilinearSemilinearLinHom (ρ₁ : Representation k G V₁)
    (ρ₂ : Representation k G V₂) [IsSemilinear A ρ₁] [IsSemilinear A ρ₂] :
    IsSemilinear A (semilinearLinHom A ρ₁ ρ₂) where
  apply_smul g a f := semilinearConjLinearMap_smul_algebra A ρ₁ ρ₂ g a f

/-- Evaluating `semilinearLinHom A ρ₁ ρ₂ g f` on `ρ₁ g v` cancels the inner inverse action,
yielding `ρ₂ g (f v)`. -/
theorem semilinearLinHom_apply_ρ_apply (ρ₁ : Representation k G V₁) (ρ₂ : Representation k G V₂)
    [IsSemilinear A ρ₁] [IsSemilinear A ρ₂] (g : G) (f : V₁ →ₗ[A] V₂) (v : V₁) :
    semilinearLinHom A ρ₁ ρ₂ g f (ρ₁ g v) = ρ₂ g (f v) := by
  simp

/-- Composition of `A`-linear maps is `G`-equivariant under `semilinearLinHom`:
`(g • f₂) ∘ₗ (g • f₁) = g • (f₂ ∘ₗ f₁)`. -/
theorem semilinearLinHom_comp (ρ₁ : Representation k G V₁) (ρ₂ : Representation k G V₂)
    (ρ₃ : Representation k G V₃) [IsSemilinear A ρ₁] [IsSemilinear A ρ₂] [IsSemilinear A ρ₃]
    (g : G) (f₂ : V₂ →ₗ[A] V₃) (f₁ : V₁ →ₗ[A] V₂) :
    (semilinearLinHom A ρ₂ ρ₃ g f₂).comp (semilinearLinHom A ρ₁ ρ₂ g f₁) =
      semilinearLinHom A ρ₁ ρ₃ g (f₂.comp f₁) := by
  ext v
  simp

/-- Pointwise fixed-point characterization of `A`-linear `G`-intertwiners over a commutative
semiring: `f` is fixed under conjugation by every `g : G` if and only if `f` intertwines `ρ₁` and
`ρ₂`. -/
theorem forall_semilinearLinHom_eq_iff (ρ₁ : Representation k G V₁) (ρ₂ : Representation k G V₂)
    [IsSemilinear A ρ₁] [IsSemilinear A ρ₂] (f : V₁ →ₗ[A] V₂) :
    (∀ g : G, semilinearLinHom A ρ₁ ρ₂ g f = f) ↔ IsSemilinearIntertwining ρ₁ ρ₂ f := by
  rw [isSemilinearIntertwining_iff]
  refine ⟨fun hf g v ↦ ?_, fun hf g ↦ ?_⟩
  · have hgv := DFunLike.congr_fun (hf g) (ρ₁ g v)
    simpa using hgv.symm
  · ext v
    rw [semilinearLinHom_apply_apply, ← hf g (ρ₁ g⁻¹ v), self_inv_apply]

/-- Functoriality of `semilinearLinHom` along bundled `SemilinearEquiv`s in both arguments. -/
def semilinearLinHomCongr {W₁ W₂ : Type*}
    [AddCommMonoid W₁] [Module k W₁] [Module A W₁]
    [AddCommMonoid W₂] [Module k W₂] [Module A W₂] [IsScalarTower k A W₂]
    {ρ₁ : Representation k G V₁} {σ₁ : Representation k G W₁}
    {ρ₂ : Representation k G V₂} {σ₂ : Representation k G W₂}
    [IsSemilinear A ρ₁] [IsSemilinear A σ₁] [IsSemilinear A ρ₂] [IsSemilinear A σ₂]
    (e₁ : SemilinearEquiv A ρ₁ σ₁) (e₂ : SemilinearEquiv A ρ₂ σ₂) :
    SemilinearEquiv A (semilinearLinHom A ρ₁ ρ₂) (semilinearLinHom A σ₁ σ₂) where
  toLinearEquiv := e₁.toLinearEquiv.arrowCongr e₂.toLinearEquiv
  isIntertwining' g f := by
    ext w
    simp only [LinearEquiv.arrowCongr_apply, SemilinearEquiv.coe_toLinearEquiv,
      semilinearLinHom_apply_apply]
    rw [← SemilinearEquiv.toLinearEquiv_symm, SemilinearEquiv.coe_toLinearEquiv,
      e₁.symm_map_apply, e₂.map_apply]

/-- Pointwise evaluation of `Representation.semilinearLinHomCongr`. -/
@[simp, grind =]
theorem semilinearLinHomCongr_apply {W₁ W₂ : Type*}
    [AddCommMonoid W₁] [Module k W₁] [Module A W₁]
    [AddCommMonoid W₂] [Module k W₂] [Module A W₂] [IsScalarTower k A W₂]
    {ρ₁ : Representation k G V₁} {σ₁ : Representation k G W₁}
    {ρ₂ : Representation k G V₂} {σ₂ : Representation k G W₂}
    [IsSemilinear A ρ₁] [IsSemilinear A σ₁] [IsSemilinear A ρ₂] [IsSemilinear A σ₂]
    (e₁ : SemilinearEquiv A ρ₁ σ₁) (e₂ : SemilinearEquiv A ρ₂ σ₂)
    (f : V₁ →ₗ[A] V₂) (w : W₁) :
    semilinearLinHomCongr A e₁ e₂ f w = e₂ (f (e₁.symm w)) := by
  change e₁.toLinearEquiv.arrowCongr e₂.toLinearEquiv f w = e₂ (f (e₁.symm w))
  simp [LinearEquiv.arrowCongr_apply, ← SemilinearEquiv.toLinearEquiv_symm]

/-- Pointwise evaluation of the inverse of `Representation.semilinearLinHomCongr`. -/
@[simp, grind =]
theorem semilinearLinHomCongr_symm_apply {W₁ W₂ : Type*}
    [AddCommMonoid W₁] [Module k W₁] [Module A W₁]
    [AddCommMonoid W₂] [Module k W₂] [Module A W₂] [IsScalarTower k A W₂]
    {ρ₁ : Representation k G V₁} {σ₁ : Representation k G W₁}
    {ρ₂ : Representation k G V₂} {σ₂ : Representation k G W₂}
    [IsSemilinear A ρ₁] [IsSemilinear A σ₁] [IsSemilinear A ρ₂] [IsSemilinear A σ₂]
    (e₁ : SemilinearEquiv A ρ₁ σ₁) (e₂ : SemilinearEquiv A ρ₂ σ₂)
    (f : W₁ →ₗ[A] W₂) (v : V₁) :
    (semilinearLinHomCongr A e₁ e₂).symm f v = e₂.symm (f (e₁ v)) := by
  rw [← SemilinearEquiv.coe_toLinearEquiv, SemilinearEquiv.toLinearEquiv_symm]
  change (e₁.toLinearEquiv.arrowCongr e₂.toLinearEquiv).symm f v = e₂.symm (f (e₁ v))
  simp [LinearEquiv.arrowCongr_symm_apply, ← SemilinearEquiv.toLinearEquiv_symm]

end InternalHom

section InternalHomMonoidInvariants

variable (k A : Type*) {G V₁ V₂ : Type*}
  [CommSemiring k] [CommSemiring A] [Algebra k A]
  [Group G] [MulSemiringAction G A]
  [AddCommMonoid V₁] [Module k V₁] [Module A V₁]
  [AddCommMonoid V₂] [Module k V₂] [Module A V₂] [IsScalarTower k A V₂]

/-- Over arbitrary commutative semirings `k` and `A`, the `G`-invariant `k`-submodule
`(semilinearLinHom A ρ₁ ρ₂).monoidInvariants` coincides with
`semilinearIntertwiningSubmodule k A ρ₁ ρ₂`. -/
theorem monoidInvariants_semilinearLinHom_eq (ρ₁ : Representation k G V₁)
    (ρ₂ : Representation k G V₂) [IsSemilinear A ρ₁] [IsSemilinear A ρ₂] :
    (semilinearLinHom A ρ₁ ρ₂).monoidInvariants =
      semilinearIntertwiningSubmodule k A ρ₁ ρ₂ := by
  ext f
  rw [mem_monoidInvariants, mem_semilinearIntertwiningSubmodule_iff,
    forall_semilinearLinHom_eq_iff A ρ₁ ρ₂ f]

variable {k} in
/-- Membership in `(semilinearLinHom A ρ₁ ρ₂).monoidInvariants` is equivalent to
`IsSemilinearIntertwining ρ₁ ρ₂ f`. -/
theorem mem_monoidInvariants_semilinearLinHom_iff (ρ₁ : Representation k G V₁)
    (ρ₂ : Representation k G V₂) [IsSemilinear A ρ₁] [IsSemilinear A ρ₂] (f : V₁ →ₗ[A] V₂) :
    f ∈ (semilinearLinHom A ρ₁ ρ₂).monoidInvariants ↔ IsSemilinearIntertwining ρ₁ ρ₂ f := by
  rw [monoidInvariants_semilinearLinHom_eq k A ρ₁ ρ₂, mem_semilinearIntertwiningSubmodule_iff]

end InternalHomMonoidInvariants

section InternalHomInvariants

variable (k A : Type*) {G V₁ V₂ : Type*}
  [CommRing k] [CommRing A] [Algebra k A]
  [Group G] [MulSemiringAction G A]
  [AddCommGroup V₁] [Module k V₁] [Module A V₁]
  [AddCommGroup V₂] [Module k V₂] [Module A V₂] [IsScalarTower k A V₂]

/-- The `G`-invariant `k`-submodule of the internal homomorphism representation
`semilinearLinHom A ρ₁ ρ₂` coincides with `semilinearIntertwiningSubmodule k A ρ₁ ρ₂`. -/
theorem invariants_semilinearLinHom_eq (ρ₁ : Representation k G V₁) (ρ₂ : Representation k G V₂)
    [IsSemilinear A ρ₁] [IsSemilinear A ρ₂] :
    (semilinearLinHom A ρ₁ ρ₂).invariants = semilinearIntertwiningSubmodule k A ρ₁ ρ₂ := by
  ext f
  rw [mem_invariants, mem_semilinearIntertwiningSubmodule_iff,
    forall_semilinearLinHom_eq_iff A ρ₁ ρ₂ f]

variable {k} in
/-- Membership in `(semilinearLinHom A ρ₁ ρ₂).invariants` is equivalent to
`IsSemilinearIntertwining ρ₁ ρ₂ f`. -/
theorem mem_invariants_semilinearLinHom_iff (ρ₁ : Representation k G V₁)
    (ρ₂ : Representation k G V₂) [IsSemilinear A ρ₁] [IsSemilinear A ρ₂] (f : V₁ →ₗ[A] V₂) :
    f ∈ (semilinearLinHom A ρ₁ ρ₂).invariants ↔ IsSemilinearIntertwining ρ₁ ρ₂ f := by
  rw [invariants_semilinearLinHom_eq k A ρ₁ ρ₂, mem_semilinearIntertwiningSubmodule_iff]

end InternalHomInvariants

/-! ### 2. Semilinear dual representation and bidual reflexivity -/

section Dual

variable (A : Type*) {k G V : Type*}
  [CommSemiring k] [CommSemiring A] [Algebra k A]
  [Group G] [MulSemiringAction G A] [SMulCommClass G k A]
  [AddCommMonoid V] [Module k V] [Module A V]

/-- The semilinear dual representation of `G` on `Module.Dual A V = (V →ₗ[A] A)`, obtained by
specializing the target of `semilinearLinHom` to `ofMulSemiringAction k G A`:
`(semilinearDual A ρ g φ) v = g • φ (ρ g⁻¹ v)`. -/
def semilinearDual (ρ : Representation k G V) [IsSemilinear A ρ] :
    Representation k G (Module.Dual A V) :=
  semilinearLinHom A ρ (ofMulSemiringAction k G A)

/-- Definitional expansion of `Representation.semilinearDual`. -/
theorem semilinearDual_def (ρ : Representation k G V) [IsSemilinear A ρ] :
    semilinearDual A ρ = semilinearLinHom A ρ (ofMulSemiringAction k G A) :=
  (rfl)

/-- Pointwise evaluation of `Representation.semilinearDual`. -/
@[simp, grind =]
theorem semilinearDual_apply_apply (ρ : Representation k G V) [IsSemilinear A ρ]
    (g : G) (φ : Module.Dual A V) (v : V) :
    semilinearDual A ρ g φ v = g • φ (ρ g⁻¹ v) := by
  rw [semilinearDual_def, semilinearLinHom_apply_apply, ofMulSemiringAction_apply]

/-- `semilinearDual A ρ` is `A`-semilinear on `Module.Dual A V`. -/
instance instIsSemilinearSemilinearDual (ρ : Representation k G V) [IsSemilinear A ρ] :
    IsSemilinear A (semilinearDual A ρ) := by
  rw [semilinearDual_def]
  infer_instance

/-- Equivariant evaluation identity `(g • φ) (ρ g v) = g • φ v`. -/
theorem semilinearDual_apply_ρ_apply (ρ : Representation k G V) [IsSemilinear A ρ]
    (g : G) (φ : Module.Dual A V) (v : V) :
    semilinearDual A ρ g φ (ρ g v) = g • φ v := by
  simp

/-- Adjoint evaluation identity `φ (ρ g v) = g • ((g⁻¹ • φ) v)`. -/
theorem apply_ρ_eq_smul_semilinearDual_inv (ρ : Representation k G V) [IsSemilinear A ρ]
    (g : G) (φ : Module.Dual A V) (v : V) :
    φ (ρ g v) = g • semilinearDual A ρ g⁻¹ φ v := by
  simp

/-- Contravariant functoriality of `semilinearDual`: any `A`-linear `G`-intertwiner `f : V →ₗ[A] V₂`
between `ρ₁` and `ρ₂` induces an `A`-linear `G`-intertwiner `f.dualMap` from `semilinearDual A ρ₂`
to `semilinearDual A ρ₁`. -/
theorem IsSemilinearIntertwining.dualMap {V₂ : Type*}
    [AddCommMonoid V₂] [Module k V₂] [Module A V₂]
    {ρ₁ : Representation k G V} {ρ₂ : Representation k G V₂}
    [IsSemilinear A ρ₁] [IsSemilinear A ρ₂] {f : V →ₗ[A] V₂}
    (hf : IsSemilinearIntertwining ρ₁ ρ₂ f) :
    IsSemilinearIntertwining (semilinearDual A ρ₂) (semilinearDual A ρ₁) f.dualMap := by
  rw [isSemilinearIntertwining_iff] at hf ⊢
  intro g φ
  ext v
  simp [hf g⁻¹ v]

/-- Canonical bidual evaluation `Module.Dual.eval A V : V →ₗ[A] Module.Dual A (Module.Dual A V)`
sending `v` to `φ ↦ φ v` is an `A`-linear `G`-intertwiner from `ρ` to the double semilinear dual
`semilinearDual A (semilinearDual A ρ)`. -/
theorem isSemilinearIntertwining_eval (ρ : Representation k G V) [IsSemilinear A ρ] :
    IsSemilinearIntertwining ρ (semilinearDual A (semilinearDual A ρ)) (Module.Dual.eval A V) := by
  rw [isSemilinearIntertwining_iff]
  intro g v
  ext φ
  rw [Module.Dual.eval_apply, semilinearDual_apply_apply, Module.Dual.eval_apply,
    apply_ρ_eq_smul_semilinearDual_inv A ρ g φ v]

/-- For any reflexive `A`-module `V`, `Module.evalEquiv A V` upgrades to a bundled `A`-linear
`G`-equivariant isomorphism `SemilinearEquiv A ρ (semilinearDual A (semilinearDual A ρ))`. -/
noncomputable def semilinearEvalEquiv (ρ : Representation k G V) [IsSemilinear A ρ]
    [Module.IsReflexive A V] :
    SemilinearEquiv A ρ (semilinearDual A (semilinearDual A ρ)) where
  toLinearEquiv := Module.evalEquiv A V
  isIntertwining' := (isSemilinearIntertwining_iff _ _ _).mp (isSemilinearIntertwining_eval A ρ)

/-- Underlying `A`-linear equivalence of `Representation.semilinearEvalEquiv`. -/
theorem semilinearEvalEquiv_def (ρ : Representation k G V) [IsSemilinear A ρ]
    [Module.IsReflexive A V] :
    (semilinearEvalEquiv A ρ).toLinearEquiv = Module.evalEquiv A V :=
  (rfl)

/-- Pointwise evaluation of `Representation.semilinearEvalEquiv`. -/
@[simp, grind =]
theorem semilinearEvalEquiv_apply (ρ : Representation k G V) [IsSemilinear A ρ]
    [Module.IsReflexive A V] (v : V) (φ : Module.Dual A V) :
    semilinearEvalEquiv A ρ v φ = φ v :=
  (rfl)

/-- Evaluating a linear functional `φ` on `(semilinearEvalEquiv A ρ).symm Ψ` yields `Ψ φ`. -/
@[simp, grind =]
theorem apply_semilinearEvalEquiv_symm_apply (ρ : Representation k G V) [IsSemilinear A ρ]
    [Module.IsReflexive A V] (φ : Module.Dual A V)
    (Ψ : Module.Dual A (Module.Dual A V)) :
    φ ((semilinearEvalEquiv A ρ).symm Ψ) = Ψ φ := by
  rw [← SemilinearEquiv.coe_toLinearEquiv, SemilinearEquiv.toLinearEquiv_symm,
    semilinearEvalEquiv_def]
  exact Module.apply_evalEquiv_symm_apply A V φ Ψ

/-- Bidual reflexivity for finite free `A`-modules: when `V` is finite and free over `A`, the
canonical evaluation map `V → Module.Dual A (Module.Dual A V)` is an `A`-semilinear equivalence. -/
noncomputable def semilinearEvalEquivOfFiniteFree (ρ : Representation k G V) [IsSemilinear A ρ]
    [Module.Free A V] [Module.Finite A V] :
    SemilinearEquiv A ρ (semilinearDual A (semilinearDual A ρ)) :=
  semilinearEvalEquiv A ρ

/-- Pointwise evaluation of `Representation.semilinearEvalEquivOfFiniteFree`. -/
@[simp, grind =]
theorem semilinearEvalEquivOfFiniteFree_apply (ρ : Representation k G V) [IsSemilinear A ρ]
    [Module.Free A V] [Module.Finite A V] (v : V) (φ : Module.Dual A V) :
    semilinearEvalEquivOfFiniteFree A ρ v φ = φ v :=
  (rfl)

end Dual

end Representation

/-! ### 3. Twisted tensor products of semilinear maps and symmetric monoidal coherence -/

namespace TensorProduct

section SemilinearMapUniqueness

variable {R R₂ V₁ V₂ W₁ W₂ : Type*} [CommSemiring R] [CommSemiring R₂] {σ : R →+* R₂}
  [AddCommMonoid V₁] [Module R V₁] [AddCommMonoid V₂] [Module R V₂]
  [AddCommMonoid W₁] [Module R₂ W₁] [AddCommMonoid W₂] [Module R₂ W₂]

/-- Uniqueness of the `σ`-semilinear tensor product `TensorProduct.map f₁ f₂`: any `σ`-semilinear
map `F` sending every elementary tensor `v₁ ⊗ₜ v₂` to `f₁ v₁ ⊗ₜ f₂ v₂` equals
`TensorProduct.map f₁ f₂`. -/
theorem eq_map_of_tmul {f₁ : V₁ →ₛₗ[σ] W₁} {f₂ : V₂ →ₛₗ[σ] W₂}
    {F : V₁ ⊗[R] V₂ →ₛₗ[σ] W₁ ⊗[R₂] W₂}
    (hF : ∀ (v₁ : V₁) (v₂ : V₂), F (v₁ ⊗ₜ[R] v₂) = f₁ v₁ ⊗ₜ[R₂] f₂ v₂) :
    F = TensorProduct.map f₁ f₂ :=
  TensorProduct.ext' hF

private lemma map_apply_eq_self {A : Type*} [CommSemiring A] {τ : A →+* A}
    {M₁ M₂ : Type*} [AddCommMonoid M₁] [Module A M₁] [AddCommMonoid M₂] [Module A M₂]
    {f₁ : M₁ →ₛₗ[τ] M₁} {f₂ : M₂ →ₛₗ[τ] M₂}
    (hf₁ : ∀ v₁ : M₁, f₁ v₁ = v₁) (hf₂ : ∀ v₂ : M₂, f₂ v₂ = v₂) (x : M₁ ⊗[A] M₂) :
    TensorProduct.map f₁ f₂ x = x := by
  induction x using TensorProduct.inductionOn with
  | tmul v₁ v₂ => simp [hf₁ v₁, hf₂ v₂]
  | add x y hx hy => simp [hx, hy]

end SemilinearMapUniqueness

end TensorProduct

namespace Representation

section SemilinearTensor

variable (A : Type*) {k G V₁ V₂ : Type*}
  [CommSemiring k] [CommSemiring A] [Algebra k A]
  [Monoid G] [MulSemiringAction G A] [SMulCommClass G k A]
  [AddCommMonoid V₁] [Module k V₁] [Module A V₁] [IsScalarTower k A V₁]
  [AddCommMonoid V₂] [Module k V₂] [Module A V₂]

private theorem smul_algebraMap_eq_self (g : G) (c : k) :
    g • algebraMap k A c = algebraMap k A c := by
  rw [Algebra.algebraMap_eq_smul_one, smul_comm, smul_one]

/-- Underlying `k`-linear endomorphism of `V₁ ⊗[A] V₂` induced by `g : G` via
`_root_.TensorProduct.map (ρ₁.semilinearMap A g) (ρ₂.semilinearMap A g)`. -/
private noncomputable def semilinearTensorLinearMap (ρ₁ : Representation k G V₁)
    (ρ₂ : Representation k G V₂) [IsSemilinear A ρ₁] [IsSemilinear A ρ₂] (g : G) :
    V₁ ⊗[A] V₂ →ₗ[k] V₁ ⊗[A] V₂ where
  toFun := _root_.TensorProduct.map (ρ₁.semilinearMap A g) (ρ₂.semilinearMap A g)
  map_add' := map_add (_root_.TensorProduct.map (ρ₁.semilinearMap A g) (ρ₂.semilinearMap A g))
  map_smul' c x := by
    rw [← IsScalarTower.algebraMap_smul A c x, LinearMap.map_smulₛₗ,
      MulSemiringAction.toRingHom_apply, smul_algebraMap_eq_self A g c,
      IsScalarTower.algebraMap_smul, RingHom.id_apply]

/-- Diagonal `A`-semilinear representation of a monoid `G` on `V₁ ⊗[A] V₂`, acting on elementary
tensors via `g • (v₁ ⊗ₜ v₂) = ρ₁ g v₁ ⊗ₜ ρ₂ g v₂`. -/
noncomputable def semilinearTensor (ρ₁ : Representation k G V₁) (ρ₂ : Representation k G V₂)
    [IsSemilinear A ρ₁] [IsSemilinear A ρ₂] : Representation k G (V₁ ⊗[A] V₂) where
  toFun := semilinearTensorLinearMap A ρ₁ ρ₂
  map_one' := by
    ext x
    exact TensorProduct.map_apply_eq_self (by simp) (by simp) x
  map_mul' g h := by
    ext x
    change _root_.TensorProduct.map (ρ₁.semilinearMap A (g * h))
        (ρ₂.semilinearMap A (g * h)) x =
      _root_.TensorProduct.map (ρ₁.semilinearMap A g) (ρ₂.semilinearMap A g)
        (_root_.TensorProduct.map (ρ₁.semilinearMap A h) (ρ₂.semilinearMap A h) x)
    rw [_root_.TensorProduct.map_map, ← semilinearMap_mul, ← semilinearMap_mul]

/-- Definitional expansion of `Representation.semilinearTensor`. -/
theorem semilinearTensor_def (ρ₁ : Representation k G V₁) (ρ₂ : Representation k G V₂)
    [IsSemilinear A ρ₁] [IsSemilinear A ρ₂] (g : G) (x : V₁ ⊗[A] V₂) :
    semilinearTensor A ρ₁ ρ₂ g x =
      _root_.TensorProduct.map (ρ₁.semilinearMap A g) (ρ₂.semilinearMap A g) x :=
  (rfl)

/-- Action of `Representation.semilinearTensor` on pure tensors `v₁ ⊗ₜ[A] v₂`. -/
@[simp, grind =]
theorem semilinearTensor_tmul (ρ₁ : Representation k G V₁) (ρ₂ : Representation k G V₂)
    [IsSemilinear A ρ₁] [IsSemilinear A ρ₂] (g : G) (v₁ : V₁) (v₂ : V₂) :
    semilinearTensor A ρ₁ ρ₂ g (v₁ ⊗ₜ[A] v₂) = ρ₁ g v₁ ⊗ₜ[A] ρ₂ g v₂ := by
  rw [semilinearTensor_def, _root_.TensorProduct.map_tmul, semilinearMap_apply,
    semilinearMap_apply]

/-- `semilinearTensor A ρ₁ ρ₂` is `A`-semilinear on `V₁ ⊗[A] V₂`. -/
instance instIsSemilinearSemilinearTensor (ρ₁ : Representation k G V₁)
    (ρ₂ : Representation k G V₂) [IsSemilinear A ρ₁] [IsSemilinear A ρ₂] :
    IsSemilinear A (semilinearTensor A ρ₁ ρ₂) where
  apply_smul g a x :=
    (_root_.TensorProduct.map (ρ₁.semilinearMap A g) (ρ₂.semilinearMap A g)).map_smulₛₗ a x

/-- Functoriality of `semilinearTensor`: the tensor product `_root_.TensorProduct.map f₁ f₂` of two
`A`-linear `G`-intertwiners is an `A`-linear `G`-intertwiner. -/
theorem IsSemilinearIntertwining.tensorMap {W₁ W₂ : Type*}
    [AddCommMonoid W₁] [Module k W₁] [Module A W₁] [IsScalarTower k A W₁]
    [AddCommMonoid W₂] [Module k W₂] [Module A W₂]
    {ρ₁ : Representation k G V₁} {σ₁ : Representation k G W₁}
    {ρ₂ : Representation k G V₂} {σ₂ : Representation k G W₂}
    [IsSemilinear A ρ₁] [IsSemilinear A σ₁] [IsSemilinear A ρ₂] [IsSemilinear A σ₂]
    {f₁ : V₁ →ₗ[A] W₁} {f₂ : V₂ →ₗ[A] W₂}
    (hf₁ : IsSemilinearIntertwining ρ₁ σ₁ f₁) (hf₂ : IsSemilinearIntertwining ρ₂ σ₂ f₂) :
    IsSemilinearIntertwining (semilinearTensor A ρ₁ ρ₂) (semilinearTensor A σ₁ σ₂)
      (_root_.TensorProduct.map f₁ f₂) := by
  rw [isSemilinearIntertwining_iff] at hf₁ hf₂ ⊢
  intro g x
  induction x using TensorProduct.inductionOn with
  | tmul v₁ v₂ => simp [hf₁ g v₁, hf₂ g v₂]
  | add x y hx hy => simp [hx, hy]

/-- Bundled `SemilinearEquiv` congruence for `semilinearTensor`. -/
noncomputable def semilinearTensorCongr {W₁ W₂ : Type*}
    [AddCommMonoid W₁] [Module k W₁] [Module A W₁] [IsScalarTower k A W₁]
    [AddCommMonoid W₂] [Module k W₂] [Module A W₂]
    {ρ₁ : Representation k G V₁} {σ₁ : Representation k G W₁}
    {ρ₂ : Representation k G V₂} {σ₂ : Representation k G W₂}
    [IsSemilinear A ρ₁] [IsSemilinear A σ₁] [IsSemilinear A ρ₂] [IsSemilinear A σ₂]
    (e₁ : SemilinearEquiv A ρ₁ σ₁) (e₂ : SemilinearEquiv A ρ₂ σ₂) :
    SemilinearEquiv A (semilinearTensor A ρ₁ ρ₂) (semilinearTensor A σ₁ σ₂) where
  toLinearEquiv := _root_.TensorProduct.congr e₁.toLinearEquiv e₂.toLinearEquiv
  isIntertwining' g x := by
    induction x using TensorProduct.inductionOn with
    | tmul v₁ v₂ => simp
    | add x y hx hy => simp [hx, hy]

/-- Underlying `A`-linear equivalence of `Representation.semilinearTensorCongr`. -/
theorem semilinearTensorCongr_def {W₁ W₂ : Type*}
    [AddCommMonoid W₁] [Module k W₁] [Module A W₁] [IsScalarTower k A W₁]
    [AddCommMonoid W₂] [Module k W₂] [Module A W₂]
    {ρ₁ : Representation k G V₁} {σ₁ : Representation k G W₁}
    {ρ₂ : Representation k G V₂} {σ₂ : Representation k G W₂}
    [IsSemilinear A ρ₁] [IsSemilinear A σ₁] [IsSemilinear A ρ₂] [IsSemilinear A σ₂]
    (e₁ : SemilinearEquiv A ρ₁ σ₁) (e₂ : SemilinearEquiv A ρ₂ σ₂) :
    (semilinearTensorCongr A e₁ e₂).toLinearEquiv =
      _root_.TensorProduct.congr e₁.toLinearEquiv e₂.toLinearEquiv :=
  (rfl)

/-- Action of `Representation.semilinearTensorCongr` on pure tensors `v₁ ⊗ₜ[A] v₂`. -/
@[simp, grind =]
theorem semilinearTensorCongr_tmul {W₁ W₂ : Type*}
    [AddCommMonoid W₁] [Module k W₁] [Module A W₁] [IsScalarTower k A W₁]
    [AddCommMonoid W₂] [Module k W₂] [Module A W₂]
    {ρ₁ : Representation k G V₁} {σ₁ : Representation k G W₁}
    {ρ₂ : Representation k G V₂} {σ₂ : Representation k G W₂}
    [IsSemilinear A ρ₁] [IsSemilinear A σ₁] [IsSemilinear A ρ₂] [IsSemilinear A σ₂]
    (e₁ : SemilinearEquiv A ρ₁ σ₁) (e₂ : SemilinearEquiv A ρ₂ σ₂) (v₁ : V₁) (v₂ : V₂) :
    semilinearTensorCongr A e₁ e₂ (v₁ ⊗ₜ[A] v₂) = e₁ v₁ ⊗ₜ[A] e₂ v₂ :=
  (rfl)

/-- Inversion formula for `Representation.semilinearTensorCongr`. -/
@[simp, grind =]
theorem semilinearTensorCongr_symm {W₁ W₂ : Type*}
    [AddCommMonoid W₁] [Module k W₁] [Module A W₁] [IsScalarTower k A W₁]
    [AddCommMonoid W₂] [Module k W₂] [Module A W₂]
    {ρ₁ : Representation k G V₁} {σ₁ : Representation k G W₁}
    {ρ₂ : Representation k G V₂} {σ₂ : Representation k G W₂}
    [IsSemilinear A ρ₁] [IsSemilinear A σ₁] [IsSemilinear A ρ₂] [IsSemilinear A σ₂]
    (e₁ : SemilinearEquiv A ρ₁ σ₁) (e₂ : SemilinearEquiv A ρ₂ σ₂) :
    (semilinearTensorCongr A e₁ e₂).symm = semilinearTensorCongr A e₁.symm e₂.symm := by
  ext z
  induction z using TensorProduct.inductionOn with
  | tmul w₁ w₂ =>
    rw [← SemilinearEquiv.coe_toLinearEquiv, SemilinearEquiv.toLinearEquiv_symm,
      semilinearTensorCongr_def, _root_.TensorProduct.congr_symm,
      _root_.TensorProduct.congr_tmul, semilinearTensorCongr_tmul,
      ← SemilinearEquiv.toLinearEquiv_symm, ← SemilinearEquiv.toLinearEquiv_symm,
      SemilinearEquiv.coe_toLinearEquiv, SemilinearEquiv.coe_toLinearEquiv]
  | add x y hx hy => simp [hx, hy]

end SemilinearTensor

section SemilinearTensorLid

variable (A : Type*) {k G V : Type*}
  [CommSemiring k] [CommSemiring A] [Algebra k A]
  [Monoid G] [MulSemiringAction G A] [SMulCommClass G k A]
  [AddCommMonoid V] [Module k V] [Module A V]

/-- Left unitor `A ⊗[A] V ≃ V` (`a ⊗ₜ v ↦ a • v`) as an `A`-semilinear equivalence
`SemilinearEquiv A (semilinearTensor A (ofMulSemiringAction k G A) ρ) ρ`. -/
noncomputable def semilinearTensorLid (ρ : Representation k G V) [IsSemilinear A ρ] :
    SemilinearEquiv A (semilinearTensor A (ofMulSemiringAction k G A) ρ) ρ where
  toLinearEquiv := _root_.TensorProduct.lid A V
  isIntertwining' g x := by
    induction x using TensorProduct.inductionOn with
    | tmul a v => simp [IsSemilinear.apply_smul]
    | add x y hx hy => simp [hx, hy]

/-- Underlying `A`-linear equivalence of `Representation.semilinearTensorLid`. -/
theorem semilinearTensorLid_def (ρ : Representation k G V) [IsSemilinear A ρ] :
    (semilinearTensorLid A ρ).toLinearEquiv = _root_.TensorProduct.lid A V :=
  (rfl)

/-- Action of `Representation.semilinearTensorLid` on pure tensors `a ⊗ₜ[A] v`. -/
@[simp, grind =]
theorem semilinearTensorLid_tmul (ρ : Representation k G V) [IsSemilinear A ρ] (a : A) (v : V) :
    semilinearTensorLid A ρ (a ⊗ₜ[A] v) = a • v :=
  (rfl)

/-- Inverse of `Representation.semilinearTensorLid` sends `v` to `1 ⊗ₜ[A] v`. -/
@[simp, grind =]
theorem semilinearTensorLid_symm_apply (ρ : Representation k G V) [IsSemilinear A ρ] (v : V) :
    (semilinearTensorLid A ρ).symm v = (1 : A) ⊗ₜ[A] v := by
  rw [← SemilinearEquiv.coe_toLinearEquiv, SemilinearEquiv.toLinearEquiv_symm,
    semilinearTensorLid_def, _root_.TensorProduct.lid_symm_apply]

end SemilinearTensorLid

section SemilinearTensorRid

variable (A : Type*) {k G V : Type*}
  [CommSemiring k] [CommSemiring A] [Algebra k A]
  [Monoid G] [MulSemiringAction G A] [SMulCommClass G k A]
  [AddCommMonoid V] [Module k V] [Module A V] [IsScalarTower k A V]

/-- Right unitor `V ⊗[A] A ≃ V` (`v ⊗ₜ a ↦ a • v`) as an `A`-semilinear equivalence
`SemilinearEquiv A (semilinearTensor A ρ (ofMulSemiringAction k G A)) ρ`. -/
noncomputable def semilinearTensorRid (ρ : Representation k G V) [IsSemilinear A ρ] :
    SemilinearEquiv A (semilinearTensor A ρ (ofMulSemiringAction k G A)) ρ where
  toLinearEquiv := _root_.TensorProduct.rid A V
  isIntertwining' g x := by
    induction x using TensorProduct.inductionOn with
    | tmul v a => simp [IsSemilinear.apply_smul]
    | add x y hx hy => simp [hx, hy]

/-- Underlying `A`-linear equivalence of `Representation.semilinearTensorRid`. -/
theorem semilinearTensorRid_def (ρ : Representation k G V) [IsSemilinear A ρ] :
    (semilinearTensorRid A ρ).toLinearEquiv = _root_.TensorProduct.rid A V :=
  (rfl)

/-- Action of `Representation.semilinearTensorRid` on pure tensors `v ⊗ₜ[A] a`. -/
@[simp, grind =]
theorem semilinearTensorRid_tmul (ρ : Representation k G V) [IsSemilinear A ρ] (v : V) (a : A) :
    semilinearTensorRid A ρ (v ⊗ₜ[A] a) = a • v :=
  (rfl)

/-- Inverse of `Representation.semilinearTensorRid` sends `v` to `v ⊗ₜ[A] 1`. -/
@[simp, grind =]
theorem semilinearTensorRid_symm_apply (ρ : Representation k G V) [IsSemilinear A ρ] (v : V) :
    (semilinearTensorRid A ρ).symm v = v ⊗ₜ[A] (1 : A) := by
  rw [← SemilinearEquiv.coe_toLinearEquiv, SemilinearEquiv.toLinearEquiv_symm,
    semilinearTensorRid_def, _root_.TensorProduct.rid_symm_apply]

end SemilinearTensorRid

section SemilinearTensorCoherence

variable (A : Type*) {k G V₁ V₂ V₃ : Type*}
  [CommSemiring k] [CommSemiring A] [Algebra k A]
  [Monoid G] [MulSemiringAction G A] [SMulCommClass G k A]
  [AddCommMonoid V₁] [Module k V₁] [Module A V₁] [IsScalarTower k A V₁]
  [AddCommMonoid V₂] [Module k V₂] [Module A V₂] [IsScalarTower k A V₂]
  [AddCommMonoid V₃] [Module k V₃] [Module A V₃]

/-- Symmetry braiding `V₁ ⊗[A] V₂ ≃ V₂ ⊗[A] V₁` (`v₁ ⊗ₜ v₂ ↦ v₂ ⊗ₜ v₁`) as an `A`-semilinear
equivalence `SemilinearEquiv A (semilinearTensor A ρ₁ ρ₂) (semilinearTensor A ρ₂ ρ₁)`. -/
noncomputable def semilinearTensorComm (ρ₁ : Representation k G V₁) (ρ₂ : Representation k G V₂)
    [IsSemilinear A ρ₁] [IsSemilinear A ρ₂] :
    SemilinearEquiv A (semilinearTensor A ρ₁ ρ₂) (semilinearTensor A ρ₂ ρ₁) where
  toLinearEquiv := _root_.TensorProduct.comm A V₁ V₂
  isIntertwining' g x := by
    induction x using TensorProduct.inductionOn with
    | tmul v₁ v₂ => simp
    | add x y hx hy => simp [hx, hy]

/-- Underlying `A`-linear equivalence of `Representation.semilinearTensorComm`. -/
theorem semilinearTensorComm_def (ρ₁ : Representation k G V₁) (ρ₂ : Representation k G V₂)
    [IsSemilinear A ρ₁] [IsSemilinear A ρ₂] :
    (semilinearTensorComm A ρ₁ ρ₂).toLinearEquiv = _root_.TensorProduct.comm A V₁ V₂ :=
  (rfl)

/-- Action of `Representation.semilinearTensorComm` on pure tensors `v₁ ⊗ₜ[A] v₂`. -/
@[simp, grind =]
theorem semilinearTensorComm_tmul (ρ₁ : Representation k G V₁) (ρ₂ : Representation k G V₂)
    [IsSemilinear A ρ₁] [IsSemilinear A ρ₂] (v₁ : V₁) (v₂ : V₂) :
    semilinearTensorComm A ρ₁ ρ₂ (v₁ ⊗ₜ[A] v₂) = v₂ ⊗ₜ[A] v₁ :=
  (rfl)

/-- Symmetry of `Representation.semilinearTensorComm` under inversion. -/
@[simp, grind =]
theorem semilinearTensorComm_symm (ρ₁ : Representation k G V₁) (ρ₂ : Representation k G V₂)
    [IsSemilinear A ρ₁] [IsSemilinear A ρ₂] :
    (semilinearTensorComm A ρ₁ ρ₂).symm = semilinearTensorComm A ρ₂ ρ₁ := by
  ext x
  induction x using TensorProduct.inductionOn with
  | tmul v₂ v₁ =>
    rw [← SemilinearEquiv.coe_toLinearEquiv, SemilinearEquiv.toLinearEquiv_symm,
      semilinearTensorComm_def, _root_.TensorProduct.comm_symm_tmul, semilinearTensorComm_tmul]
  | add x y hx hy => simp [hx, hy]

/-- Associator `(V₁ ⊗[A] V₂) ⊗[A] V₃ ≃ V₁ ⊗[A] (V₂ ⊗[A] V₃)` as an `A`-semilinear equivalence. -/
noncomputable def semilinearTensorAssoc (ρ₁ : Representation k G V₁)
    (ρ₂ : Representation k G V₂) (ρ₃ : Representation k G V₃)
    [IsSemilinear A ρ₁] [IsSemilinear A ρ₂] [IsSemilinear A ρ₃] :
    SemilinearEquiv A
      (semilinearTensor A (semilinearTensor A ρ₁ ρ₂) ρ₃)
      (semilinearTensor A ρ₁ (semilinearTensor A ρ₂ ρ₃)) where
  toLinearEquiv := _root_.TensorProduct.assoc A V₁ V₂ V₃
  isIntertwining' g x := by
    induction x using TensorProduct.inductionOn with
    | tmul z v₃ =>
      induction z using TensorProduct.inductionOn with
      | tmul v₁ v₂ => simp
      | add x y hx hy =>
        have hxy : ((x + y) ⊗ₜ[A] v₃ : (V₁ ⊗[A] V₂) ⊗[A] V₃) = x ⊗ₜ[A] v₃ + y ⊗ₜ[A] v₃ :=
          _root_.TensorProduct.add_tmul x y v₃
        rw [hxy, map_add, map_add, map_add, map_add, hx, hy]
    | add x y hx hy => simp [hx, hy]

/-- Underlying `A`-linear equivalence of `Representation.semilinearTensorAssoc`. -/
theorem semilinearTensorAssoc_def (ρ₁ : Representation k G V₁)
    (ρ₂ : Representation k G V₂) (ρ₃ : Representation k G V₃)
    [IsSemilinear A ρ₁] [IsSemilinear A ρ₂] [IsSemilinear A ρ₃] :
    (semilinearTensorAssoc A ρ₁ ρ₂ ρ₃).toLinearEquiv =
      _root_.TensorProduct.assoc A V₁ V₂ V₃ :=
  (rfl)

/-- Action of `Representation.semilinearTensorAssoc` on pure tensors. -/
@[simp, grind =]
theorem semilinearTensorAssoc_tmul (ρ₁ : Representation k G V₁)
    (ρ₂ : Representation k G V₂) (ρ₃ : Representation k G V₃)
    [IsSemilinear A ρ₁] [IsSemilinear A ρ₂] [IsSemilinear A ρ₃]
    (v₁ : V₁) (v₂ : V₂) (v₃ : V₃) :
    semilinearTensorAssoc A ρ₁ ρ₂ ρ₃ ((v₁ ⊗ₜ[A] v₂) ⊗ₜ[A] v₃) =
      v₁ ⊗ₜ[A] (v₂ ⊗ₜ[A] v₃) :=
  (rfl)

/-- Action of the inverse of `Representation.semilinearTensorAssoc` on pure tensors. -/
@[simp, grind =]
theorem semilinearTensorAssoc_symm_tmul (ρ₁ : Representation k G V₁)
    (ρ₂ : Representation k G V₂) (ρ₃ : Representation k G V₃)
    [IsSemilinear A ρ₁] [IsSemilinear A ρ₂] [IsSemilinear A ρ₃]
    (v₁ : V₁) (v₂ : V₂) (v₃ : V₃) :
    (semilinearTensorAssoc A ρ₁ ρ₂ ρ₃).symm (v₁ ⊗ₜ[A] (v₂ ⊗ₜ[A] v₃)) =
      (v₁ ⊗ₜ[A] v₂) ⊗ₜ[A] v₃ := by
  rw [← SemilinearEquiv.coe_toLinearEquiv, SemilinearEquiv.toLinearEquiv_symm,
    semilinearTensorAssoc_def, _root_.TensorProduct.assoc_symm_tmul]

end SemilinearTensorCoherence

/-! ### 4. Semilinear tensor–hom adjunction, dual contraction, and non-vacuity witnesses -/

section TensorHomAdjunction

variable (A : Type*) {k G V₁ V₂ V₃ : Type*}
  [CommSemiring k] [CommSemiring A] [Algebra k A]
  [Group G] [MulSemiringAction G A] [SMulCommClass G k A]
  [AddCommMonoid V₁] [Module k V₁] [Module A V₁] [IsScalarTower k A V₁]
  [AddCommMonoid V₂] [Module k V₂] [Module A V₂]
  [AddCommMonoid V₃] [Module k V₃] [Module A V₃] [IsScalarTower k A V₃]

/-- Semilinear tensor–hom adjunction at the internal-homomorphism level: currying
`(V₁ ⊗[A] V₂ →ₗ[A] V₃) ≃ₗ[A] (V₁ →ₗ[A] V₂ →ₗ[A] V₃)` is an `A`-linear `G`-equivariant
equivalence between `semilinearLinHom A (semilinearTensor A ρ₁ ρ₂) ρ₃` and
`semilinearLinHom A ρ₁ (semilinearLinHom A ρ₂ ρ₃)`. -/
noncomputable def semilinearTensorHomEquiv (ρ₁ : Representation k G V₁)
    (ρ₂ : Representation k G V₂) (ρ₃ : Representation k G V₃)
    [IsSemilinear A ρ₁] [IsSemilinear A ρ₂] [IsSemilinear A ρ₃] :
    SemilinearEquiv A
      (semilinearLinHom A (semilinearTensor A ρ₁ ρ₂) ρ₃)
      (semilinearLinHom A ρ₁ (semilinearLinHom A ρ₂ ρ₃)) where
  toLinearEquiv := (_root_.TensorProduct.lift.equiv (RingHom.id A) V₁ V₂ V₃).symm
  isIntertwining' g F := by
    ext v₁ v₂
    simp

/-- Underlying `A`-linear equivalence of `Representation.semilinearTensorHomEquiv`. -/
theorem semilinearTensorHomEquiv_def (ρ₁ : Representation k G V₁)
    (ρ₂ : Representation k G V₂) (ρ₃ : Representation k G V₃)
    [IsSemilinear A ρ₁] [IsSemilinear A ρ₂] [IsSemilinear A ρ₃] :
    (semilinearTensorHomEquiv A ρ₁ ρ₂ ρ₃).toLinearEquiv =
      (_root_.TensorProduct.lift.equiv (RingHom.id A) V₁ V₂ V₃).symm :=
  (rfl)

/-- Pointwise evaluation of `Representation.semilinearTensorHomEquiv`. -/
@[simp, grind =]
theorem semilinearTensorHomEquiv_apply (ρ₁ : Representation k G V₁)
    (ρ₂ : Representation k G V₂) (ρ₃ : Representation k G V₃)
    [IsSemilinear A ρ₁] [IsSemilinear A ρ₂] [IsSemilinear A ρ₃]
    (F : V₁ ⊗[A] V₂ →ₗ[A] V₃) (v₁ : V₁) (v₂ : V₂) :
    semilinearTensorHomEquiv A ρ₁ ρ₂ ρ₃ F v₁ v₂ = F (v₁ ⊗ₜ[A] v₂) :=
  (rfl)

/-- Action of the inverse of `Representation.semilinearTensorHomEquiv` on pure tensors. -/
@[simp, grind =]
theorem semilinearTensorHomEquiv_symm_tmul (ρ₁ : Representation k G V₁)
    (ρ₂ : Representation k G V₂) (ρ₃ : Representation k G V₃)
    [IsSemilinear A ρ₁] [IsSemilinear A ρ₂] [IsSemilinear A ρ₃]
    (Φ : V₁ →ₗ[A] V₂ →ₗ[A] V₃) (v₁ : V₁) (v₂ : V₂) :
    (semilinearTensorHomEquiv A ρ₁ ρ₂ ρ₃).symm Φ (v₁ ⊗ₜ[A] v₂) = Φ v₁ v₂ := by
  rw [← SemilinearEquiv.coe_toLinearEquiv, SemilinearEquiv.toLinearEquiv_symm,
    semilinearTensorHomEquiv_def]
  simp

/-- Semilinear tensor–hom adjunction on `A`-linear `G`-intertwiner predicates over commutative
semirings: `F : V₁ ⊗[A] V₂ →ₗ[A] V₃` intertwines `semilinearTensor A ρ₁ ρ₂` with `ρ₃` if and only
if its curried map intertwines `ρ₁` with `semilinearLinHom A ρ₂ ρ₃`. -/
theorem isSemilinearIntertwining_semilinearTensorHomEquiv_iff (ρ₁ : Representation k G V₁)
    (ρ₂ : Representation k G V₂) (ρ₃ : Representation k G V₃)
    [IsSemilinear A ρ₁] [IsSemilinear A ρ₂] [IsSemilinear A ρ₃]
    (F : V₁ ⊗[A] V₂ →ₗ[A] V₃) :
    IsSemilinearIntertwining ρ₁ (semilinearLinHom A ρ₂ ρ₃)
        (semilinearTensorHomEquiv A ρ₁ ρ₂ ρ₃ F) ↔
      IsSemilinearIntertwining (semilinearTensor A ρ₁ ρ₂) ρ₃ F := by
  rw [← forall_semilinearLinHom_eq_iff A ρ₁ (semilinearLinHom A ρ₂ ρ₃),
    ← forall_semilinearLinHom_eq_iff A (semilinearTensor A ρ₁ ρ₂) ρ₃]
  refine ⟨fun h g ↦ ?_, fun h g ↦ ?_⟩
  · apply (EquivLike.injective (semilinearTensorHomEquiv A ρ₁ ρ₂ ρ₃))
    rw [(semilinearTensorHomEquiv A ρ₁ ρ₂ ρ₃).map_apply]
    exact h g
  · rw [← (semilinearTensorHomEquiv A ρ₁ ρ₂ ρ₃).map_apply, h g]

end TensorHomAdjunction

section DualContractEquivariance

variable (A : Type*) {k G V : Type*}
  [CommSemiring k] [CommSemiring A] [Algebra k A]
  [Group G] [MulSemiringAction G A] [SMulCommClass G k A]
  [AddCommMonoid V] [Module k V] [Module A V]

/-- Under the tensor–hom adjunction, `contractLeft A V` uncurries the identity map on
`Module.Dual A V`. -/
theorem semilinearTensorHomEquiv_symm_id_eq_contractLeft (ρ : Representation k G V)
    [IsSemilinear A ρ] :
    (semilinearTensorHomEquiv A (semilinearDual A ρ) ρ (ofMulSemiringAction k G A)).symm
        LinearMap.id = contractLeft A V := by
  refine LinearMap.ext fun x ↦ ?_
  induction x using TensorProduct.inductionOn with
  | tmul φ v => simp
  | add x y hx hy => simp [hx, hy]

/-- Dual contraction `contractLeft A V : Module.Dual A V ⊗[A] V →ₗ[A] A` (`φ ⊗ₜ v ↦ φ v`) is an
`A`-linear `G`-intertwiner from `semilinearTensor A (semilinearDual A ρ) ρ` to
`ofMulSemiringAction k G A`. -/
theorem isSemilinearIntertwining_contractLeft (ρ : Representation k G V)
    [IsSemilinear A ρ] :
    IsSemilinearIntertwining
      (semilinearTensor A (semilinearDual A ρ) ρ)
      (ofMulSemiringAction k G A)
      (contractLeft A V) := by
  rw [isSemilinearIntertwining_iff]
  intro g x
  induction x using TensorProduct.inductionOn with
  | tmul φ v => simp
  | add x y hx hy => simp [hx, hy]

end DualContractEquivariance

section IntertwiningTensorHomEquiv

variable (k A : Type*) {G V₁ V₂ V₃ : Type*}
  [CommSemiring k] [CommSemiring A] [Algebra k A]
  [Group G] [MulSemiringAction G A] [SMulCommClass G k A]
  [AddCommMonoid V₁] [Module k V₁] [Module A V₁] [IsScalarTower k A V₁]
  [AddCommMonoid V₂] [Module k V₂] [Module A V₂]
  [AddCommMonoid V₃] [Module k V₃] [Module A V₃] [IsScalarTower k A V₃]

/-- Induced `k`-linear equivalence on `A`-linear `G`-intertwiner submodules:
`Hom_{A, G}(V₁ ⊗[A] V₂, V₃) ≃ₗ[k] Hom_{A, G}(V₁, Hom_A(V₂, V₃))`. -/
noncomputable def semilinearIntertwiningTensorHomEquiv (ρ₁ : Representation k G V₁)
    (ρ₂ : Representation k G V₂) (ρ₃ : Representation k G V₃)
    [IsSemilinear A ρ₁] [IsSemilinear A ρ₂] [IsSemilinear A ρ₃] :
    semilinearIntertwiningSubmodule k A (semilinearTensor A ρ₁ ρ₂) ρ₃ ≃ₗ[k]
      semilinearIntertwiningSubmodule k A ρ₁ (semilinearLinHom A ρ₂ ρ₃) where
  toFun F :=
    ⟨semilinearTensorHomEquiv A ρ₁ ρ₂ ρ₃ F.1,
      (mem_semilinearIntertwiningSubmodule_iff).mpr <|
        (isSemilinearIntertwining_semilinearTensorHomEquiv_iff A ρ₁ ρ₂ ρ₃ F.1).mpr
          ((mem_semilinearIntertwiningSubmodule_iff).mp F.2)⟩
  invFun Φ :=
    ⟨(semilinearTensorHomEquiv A ρ₁ ρ₂ ρ₃).symm Φ.1,
      (mem_semilinearIntertwiningSubmodule_iff).mpr <| by
        have hΦ : IsSemilinearIntertwining ρ₁ (semilinearLinHom A ρ₂ ρ₃) Φ.1 :=
          (mem_semilinearIntertwiningSubmodule_iff).mp Φ.2
        rw [← (semilinearTensorHomEquiv A ρ₁ ρ₂ ρ₃).apply_symm_apply Φ.1] at hΦ
        exact (isSemilinearIntertwining_semilinearTensorHomEquiv_iff A ρ₁ ρ₂ ρ₃ _).mp hΦ⟩
  left_inv F := Subtype.ext ((semilinearTensorHomEquiv A ρ₁ ρ₂ ρ₃).symm_apply_apply F.1)
  right_inv Φ := Subtype.ext ((semilinearTensorHomEquiv A ρ₁ ρ₂ ρ₃).apply_symm_apply Φ.1)
  map_add' F₁ F₂ := Subtype.ext (map_add (semilinearTensorHomEquiv A ρ₁ ρ₂ ρ₃) F₁.1 F₂.1)
  map_smul' c F := Subtype.ext <| by
    change semilinearTensorHomEquiv A ρ₁ ρ₂ ρ₃ (c • F.1) =
      c • semilinearTensorHomEquiv A ρ₁ ρ₂ ρ₃ F.1
    rw [← smul_one_smul A c F.1, map_smul, smul_one_smul]

variable {k} in
/-- Underlying `A`-linear map of `Representation.semilinearIntertwiningTensorHomEquiv`. -/
@[simp, grind =]
theorem coe_semilinearIntertwiningTensorHomEquiv_apply (ρ₁ : Representation k G V₁)
    (ρ₂ : Representation k G V₂) (ρ₃ : Representation k G V₃)
    [IsSemilinear A ρ₁] [IsSemilinear A ρ₂] [IsSemilinear A ρ₃]
    (F : semilinearIntertwiningSubmodule k A (semilinearTensor A ρ₁ ρ₂) ρ₃) :
    (semilinearIntertwiningTensorHomEquiv k A ρ₁ ρ₂ ρ₃ F : V₁ →ₗ[A] V₂ →ₗ[A] V₃) =
      semilinearTensorHomEquiv A ρ₁ ρ₂ ρ₃ F.1 :=
  (rfl)

variable {k} in
/-- Underlying `A`-linear map of the inverse of
`Representation.semilinearIntertwiningTensorHomEquiv`. -/
@[simp, grind =]
theorem coe_semilinearIntertwiningTensorHomEquiv_symm_apply (ρ₁ : Representation k G V₁)
    (ρ₂ : Representation k G V₂) (ρ₃ : Representation k G V₃)
    [IsSemilinear A ρ₁] [IsSemilinear A ρ₂] [IsSemilinear A ρ₃]
    (Φ : semilinearIntertwiningSubmodule k A ρ₁ (semilinearLinHom A ρ₂ ρ₃)) :
    ((semilinearIntertwiningTensorHomEquiv k A ρ₁ ρ₂ ρ₃).symm Φ : V₁ ⊗[A] V₂ →ₗ[A] V₃) =
      (semilinearTensorHomEquiv A ρ₁ ρ₂ ρ₃).symm Φ.1 :=
  (rfl)

end IntertwiningTensorHomEquiv

section ComplexMonoidalWitness

/-- Canonical `ℂ`-semilinear equivalence between `ofMulSemiringAction ℝ (ℂ ≃ₐ[ℝ] ℂ) ℂ` and its
semilinear dual `semilinearDual ℂ (ofMulSemiringAction ℝ (ℂ ≃ₐ[ℝ] ℂ) ℂ)`, sending `z : ℂ` to
left multiplication `w ↦ z * w`. -/
def complexSemilinearDualEquiv :
    SemilinearEquiv ℂ
      (ofMulSemiringAction ℝ (ℂ ≃ₐ[ℝ] ℂ) ℂ)
      (semilinearDual ℂ (ofMulSemiringAction ℝ (ℂ ≃ₐ[ℝ] ℂ) ℂ)) where
  toLinearEquiv :=
    LinearEquiv.ofLinearMap (LinearMap.mul ℂ ℂ)
      { toFun := fun φ ↦ φ 1
        map_add' := fun φ₁ φ₂ ↦ rfl
        map_smul' := fun a φ ↦ rfl }
      (LinearMap.ext fun φ ↦ LinearMap.ext fun w ↦ by
        simp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.coe_mk, AddHom.coe_mk,
          LinearMap.mul_apply', LinearMap.id_coe, id_eq]
        have hw : φ (w • (1 : ℂ)) = w • φ 1 := φ.map_smul w 1
        simpa [mul_comm] using hw.symm)
      (LinearMap.ext fun z ↦ by simp)
  isIntertwining' g z := LinearMap.ext fun w ↦ by
    simp only [LinearEquiv.coe_ofLinearMap, LinearMap.mul_apply', ofMulSemiringAction_apply,
      semilinearDual_apply_apply]
    have hmul : g • (z * (g⁻¹ • w)) = (g • z) * (g • (g⁻¹ • w)) :=
      MulSemiringAction.smul_mul g z (g⁻¹ • w)
    rw [hmul, smul_inv_smul]

/-- Pointwise evaluation of `Representation.complexSemilinearDualEquiv`. -/
@[simp, grind =]
theorem complexSemilinearDualEquiv_apply (z w : ℂ) :
    complexSemilinearDualEquiv z w = z * w :=
  (rfl)

/-- Pointwise evaluation of the inverse of `Representation.complexSemilinearDualEquiv`. -/
@[simp, grind =]
theorem complexSemilinearDualEquiv_symm_apply (φ : Module.Dual ℂ ℂ) :
    complexSemilinearDualEquiv.symm φ = φ 1 := by
  rw [← SemilinearEquiv.coe_toLinearEquiv, SemilinearEquiv.toLinearEquiv_symm]
  rfl

/-- Active `[Nontrivial]` non-vacuity witness on `ℂ` over `ℝ`: the semilinear dual
`semilinearDual ℂ (ofMulSemiringAction ℝ (ℂ ≃ₐ[ℝ] ℂ) ℂ)` is nontrivial, `ℂ`-semilinear,
`ℂ`-semilinearly equivalent to `ofMulSemiringAction ℝ (ℂ ≃ₐ[ℝ] ℂ) ℂ`, and genuinely not
`ℂ`-linear. -/
theorem exists_nontrivial_semilinearDual_complex :
    Nontrivial (Module.Dual ℂ ℂ) ∧
      IsSemilinear ℂ (semilinearDual ℂ (ofMulSemiringAction ℝ (ℂ ≃ₐ[ℝ] ℂ) ℂ)) ∧
      Nonempty (SemilinearEquiv ℂ
        (ofMulSemiringAction ℝ (ℂ ≃ₐ[ℝ] ℂ) ℂ)
        (semilinearDual ℂ (ofMulSemiringAction ℝ (ℂ ≃ₐ[ℝ] ℂ) ℂ))) ∧
      ¬ ∀ (g : ℂ ≃ₐ[ℝ] ℂ) (a : ℂ) (φ : Module.Dual ℂ ℂ),
          semilinearDual ℂ (ofMulSemiringAction ℝ (ℂ ≃ₐ[ℝ] ℂ) ℂ) g (a • φ) =
            a • semilinearDual ℂ (ofMulSemiringAction ℝ (ℂ ≃ₐ[ℝ] ℂ) ℂ) g φ := by
  refine ⟨complexSemilinearDualEquiv.toLinearEquiv.symm.toEquiv.nontrivial, inferInstance,
    ⟨complexSemilinearDualEquiv⟩, ?_⟩
  intro hlin
  have h1 := DFunLike.congr_fun (hlin Complex.conjAe Complex.I LinearMap.id) 1
  have h2 := congrArg Complex.im h1
  simp at h2
  linarith

end ComplexMonoidalWitness

end Representation
