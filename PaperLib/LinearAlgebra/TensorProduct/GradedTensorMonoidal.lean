module

public import TauCeti.RingTheory.GradedAlgebra.TensorProduct
public import TauCeti.RingTheory.GradedAlgebra.Trivial

/-!
# Symmetric Monoidal Structure on Koszul-Signed Graded Tensor Products

This module constructs the symmetric monoidal operations on Koszul-signed graded tensor products
(`TauCeti.gradedTensorGrading`) of internally `ℤ`-graded algebras over a commutative ring `R`,
including functoriality, Koszul symmetric braiding, left and right unitors against
`TauCeti.trivialGrading R R`, and Koszul-signed associators. All results are proved
unconditionally under standard Lean axioms.

## Main definitions

* `PaperLib.gradedTensorMap`: functorial action of `gradedTensorGrading` on pairs of graded
  `R`-algebra homomorphisms.
* `PaperLib.gradedTensorBraiding`: Koszul-signed symmetric braiding upgrading
  `GradedTensorProduct.comm`.
* `PaperLib.gradedOfId`, `PaperLib.gradedTensorLid`, `PaperLib.gradedTensorLidSymm`,
  `PaperLib.gradedTensorRid`, `PaperLib.gradedTensorRidSymm`: graded unit inclusion and inverse
  left/right graded unitors against `trivialGrading R R`.
* `PaperLib.gradedTensorAssoc`, `PaperLib.gradedTensorAssocSymm`: inverse Koszul-signed graded
  associators for triple graded tensor products.

## Main results

* `PaperLib.gradedTensorMap_def`, `PaperLib.gradedTensorMap_tmul`,
  `PaperLib.gradedTensorMap_id`, `PaperLib.gradedTensorMap_comp`: unfolding, pure-tensor
  evaluation, identity, and composition laws for `PaperLib.gradedTensorMap`.
* `PaperLib.gradedTensorBraiding_def`, `PaperLib.gradedTensorBraiding_coe_tmul_coe`,
  `PaperLib.gradedTensorBraiding_tmul_one`, `PaperLib.gradedTensorBraiding_one_tmul`,
  `PaperLib.gradedTensorBraiding_comp_self`, `PaperLib.gradedTensorBraiding_apply_apply`:
  characterization, pure-tensor Koszul sign rule, unit evaluations, and involution identities
  for `PaperLib.gradedTensorBraiding`.
* `PaperLib.gradedOfId_def`, `PaperLib.gradedOfId_apply`, `PaperLib.gradedTensorLid_def`,
  `PaperLib.gradedTensorLid_tmul`, `PaperLib.gradedTensorLidSymm_apply`,
  `PaperLib.gradedTensorLid_comp_symm`, `PaperLib.gradedTensorLidSymm_comp`,
  `PaperLib.gradedTensorRid_def`, `PaperLib.gradedTensorRid_tmul`,
  `PaperLib.gradedTensorRidSymm_apply`, `PaperLib.gradedTensorRid_comp_symm`,
  `PaperLib.gradedTensorRidSymm_comp`: unfolding, evaluation, and two-sided inverse laws for the
  left and right graded unitors.
* `PaperLib.gradedTensorAssoc_def`, `PaperLib.gradedTensorAssoc_tmul`,
  `PaperLib.gradedTensorAssocSymm_def`, `PaperLib.gradedTensorAssocSymm_tmul`,
  `PaperLib.gradedTensorAssocSymm_comp_gradedTensorAssoc`,
  `PaperLib.gradedTensorAssoc_comp_gradedTensorAssocSymm`,
  `PaperLib.gradedTensorAssocSymm_gradedTensorAssoc`,
  `PaperLib.gradedTensorAssoc_gradedTensorAssocSymm`: unfolding, pure-tensor evaluation, and
  two-sided inverse identities for the Koszul-signed graded associators.

## References

* N. Bourbaki, *Algebra. I. Chapters 1–3*, Springer-Verlag, Berlin, 1998, Chapter III,
  ISBN 3-540-64243-9.
* P. Etingof, S. Gelaki, D. Nikshych, and V. Ostrik, *Tensor Categories*, Mathematical Surveys
  and Monographs, vol. 205, American Mathematical Society, Providence, RI, 2015,
  doi:10.1090/surv/205, ISBN 978-1-4704-3441-0.

## Tags

graded algebra, tensor product, Koszul sign rule, symmetric monoidal category, braiding, associator
-/

public section

namespace PaperLib

open TauCeti
open scoped DirectSum TensorProduct

/-! ### Symmetric monoidal structure on Koszul-signed graded tensor products -/

section GradedTensorMonoidal

variable {R : Type*} [CommRing R]

section Map

variable {A₁ A₂ B₁ B₂ C₁ C₂ : Type*}
  [Ring A₁] [Ring A₂] [Ring B₁] [Ring B₂] [Ring C₁] [Ring C₂]
  [Algebra R A₁] [Algebra R A₂] [Algebra R B₁] [Algebra R B₂] [Algebra R C₁] [Algebra R C₂]
  {𝒜₁ : ℤ → Submodule R A₁} {𝒜₂ : ℤ → Submodule R A₂}
  {ℬ₁ : ℤ → Submodule R B₁} {ℬ₂ : ℤ → Submodule R B₂}
  {𝒞₁ : ℤ → Submodule R C₁} {𝒞₂ : ℤ → Submodule R C₂}
  [GradedAlgebra 𝒜₁] [GradedAlgebra 𝒜₂]
  [GradedAlgebra ℬ₁] [GradedAlgebra ℬ₂]
  [GradedAlgebra 𝒞₁] [GradedAlgebra 𝒞₂]

/-- Functorial action of `gradedTensorGrading` on a pair of graded `R`-algebra homomorphisms,
sending `a ᵍ⊗ₜ b` to `f a ᵍ⊗ₜ g b`. -/
noncomputable def gradedTensorMap (f : 𝒜₁ →ₐᵍ[R] 𝒜₂) (g : ℬ₁ →ₐᵍ[R] ℬ₂) :
    gradedTensorGrading 𝒜₁ ℬ₁ →ₐᵍ[R] gradedTensorGrading 𝒜₂ ℬ₂ :=
  gradedTensorLift 𝒜₁ ℬ₁ (gradedTensorGrading 𝒜₂ ℬ₂)
    ((gradedTensorIncludeLeft 𝒜₂ ℬ₂).comp f)
    ((gradedTensorIncludeRight 𝒜₂ ℬ₂).comp g)
    fun i j a b ↦ by
      have ha : f a ∈ 𝒜₂ i := f.map_mem a.2
      have hb : g b ∈ ℬ₂ j := g.map_mem b.2
      simp only [GradedAlgHom.comp_apply, gradedTensorIncludeLeft_apply,
        gradedTensorIncludeRight_apply]
      rw [gradedTensor_tmul_one_mul_one_tmul_comm ha hb, mul_comm j i]

/-- Explicit definition of `PaperLib.gradedTensorMap` via `gradedTensorLift`. -/
theorem gradedTensorMap_def (f : 𝒜₁ →ₐᵍ[R] 𝒜₂) (g : ℬ₁ →ₐᵍ[R] ℬ₂) :
    gradedTensorMap f g =
      gradedTensorLift 𝒜₁ ℬ₁ (gradedTensorGrading 𝒜₂ ℬ₂)
        ((gradedTensorIncludeLeft 𝒜₂ ℬ₂).comp f)
        ((gradedTensorIncludeRight 𝒜₂ ℬ₂).comp g)
        (fun i j a b ↦ by
          have ha : f a ∈ 𝒜₂ i := f.map_mem a.2
          have hb : g b ∈ ℬ₂ j := g.map_mem b.2
          simp only [GradedAlgHom.comp_apply, gradedTensorIncludeLeft_apply,
            gradedTensorIncludeRight_apply]
          rw [gradedTensor_tmul_one_mul_one_tmul_comm ha hb, mul_comm j i]) := (rfl)

/-- `gradedTensorMap f g` sends a pure graded tensor `a ᵍ⊗ₜ[R] b` to `f a ᵍ⊗ₜ[R] g b`. -/
@[simp, grind =]
theorem gradedTensorMap_tmul (f : 𝒜₁ →ₐᵍ[R] 𝒜₂) (g : ℬ₁ →ₐᵍ[R] ℬ₂) (a : A₁) (b : B₁) :
    gradedTensorMap f g (a ᵍ⊗ₜ[R] b) = f a ᵍ⊗ₜ[R] g b := by
  rw [gradedTensorMap_def, gradedTensorLift_tmul]
  simp only [GradedAlgHom.comp_apply, gradedTensorIncludeLeft_apply,
    gradedTensorIncludeRight_apply]
  exact GradedTensorProduct.tmul_one_mul_one_tmul 𝒜₂ ℬ₂ (f a) (g b)

/-- `gradedTensorMap` sends pairs of identity graded homomorphisms to the identity. -/
@[simp]
theorem gradedTensorMap_id (𝒜 : ℤ → Submodule R A₁) (ℬ : ℤ → Submodule R B₁)
    [GradedAlgebra 𝒜] [GradedAlgebra ℬ] :
    gradedTensorMap (GradedAlgHom.id R 𝒜) (GradedAlgHom.id R ℬ) =
      GradedAlgHom.id R (gradedTensorGrading 𝒜 ℬ) := by
  ext <;> simp

/-- `gradedTensorMap` preserves composition of graded `R`-algebra homomorphisms. -/
theorem gradedTensorMap_comp (f₂ : 𝒜₂ →ₐᵍ[R] 𝒞₁) (f₁ : 𝒜₁ →ₐᵍ[R] 𝒜₂)
    (g₂ : ℬ₂ →ₐᵍ[R] 𝒞₂) (g₁ : ℬ₁ →ₐᵍ[R] ℬ₂) :
    gradedTensorMap (f₂.comp f₁) (g₂.comp g₁) =
      (gradedTensorMap f₂ g₂).comp (gradedTensorMap f₁ g₁) := by
  ext <;> simp

end Map

section BraidingUnitorsAssoc

variable {A B C : Type*} [Ring A] [Ring B] [Ring C] [Algebra R A] [Algebra R B] [Algebra R C]
  (𝒜 : ℤ → Submodule R A) (ℬ : ℤ → Submodule R B) (𝒞 : ℤ → Submodule R C)
  [GradedAlgebra 𝒜] [GradedAlgebra ℬ] [GradedAlgebra 𝒞]

/-- The Koszul symmetric braiding `gradedTensorGrading 𝒜 ℬ →ₐᵍ[R] gradedTensorGrading ℬ 𝒜`
upgrading `GradedTensorProduct.comm 𝒜 ℬ` to a graded `R`-algebra homomorphism. -/
noncomputable def gradedTensorBraiding :
    gradedTensorGrading 𝒜 ℬ →ₐᵍ[R] gradedTensorGrading ℬ 𝒜 where
  toAlgHom := (GradedTensorProduct.comm 𝒜 ℬ).toAlgHom
  map_mem := fun {n x} hx ↦ by
    refine gradedTensorGrading_le 𝒜 ℬ
      (C := (gradedTensorGrading ℬ 𝒜 n).comap (GradedTensorProduct.comm 𝒜 ℬ).toLinearMap)
      (fun p a ha b hb ↦ ?_) hx
    rw [Submodule.mem_comap, AlgEquiv.toLinearMap_apply,
      GradedTensorProduct.comm_coe_tmul_coe 𝒜 ℬ ⟨a, ha⟩ ⟨b, hb⟩, Units.smul_def]
    refine zsmul_mem ?_ _
    simpa only [sub_add_cancel] using tmul_mem_gradedTensorGrading ℬ 𝒜 hb ha

/-- Explicit characterization of `PaperLib.gradedTensorBraiding` via
`GradedTensorProduct.comm`. -/
theorem gradedTensorBraiding_def :
    (gradedTensorBraiding 𝒜 ℬ).toAlgHom = (GradedTensorProduct.comm 𝒜 ℬ).toAlgHom := (rfl)

/-- On homogeneous pure tensors `a ∈ 𝒜 i` and `b ∈ ℬ j`, `gradedTensorBraiding 𝒜 ℬ` swaps the
factors with the Koszul sign `(-1 : ℤˣ) ^ (j * i)`. -/
@[simp, grind =]
theorem gradedTensorBraiding_coe_tmul_coe {i j : ℤ} (a : 𝒜 i) (b : ℬ j) :
    gradedTensorBraiding 𝒜 ℬ ((a : A) ᵍ⊗ₜ[R] (b : B)) =
      (-1 : ℤˣ) ^ (j * i) • ((b : B) ᵍ⊗ₜ[R] (a : A) : ℬ ᵍ⊗[R] 𝒜) :=
  GradedTensorProduct.comm_coe_tmul_coe 𝒜 ℬ a b

/-- `gradedTensorBraiding 𝒜 ℬ` sends `a ᵍ⊗ₜ[R] 1` to `1 ᵍ⊗ₜ[R] a` with trivial Koszul sign. -/
@[simp]
theorem gradedTensorBraiding_tmul_one (a : A) :
    gradedTensorBraiding 𝒜 ℬ (a ᵍ⊗ₜ[R] (1 : B)) = (1 : B) ᵍ⊗ₜ[R] a := by
  have h : ((gradedTensorBraiding 𝒜 ℬ).comp (gradedTensorIncludeLeft 𝒜 ℬ)).toAlgHom.toLinearMap =
      (gradedTensorIncludeRight ℬ 𝒜).toAlgHom.toLinearMap := by
    refine (InternalGrading.ofDecomposition 𝒜).linearMap_ext fun p x hx ↦ ?_
    rw [InternalGrading.ofDecomposition_piece] at hx
    simp only [AlgHom.toLinearMap_apply, GradedAlgHom.coe_toAlgHom, GradedAlgHom.comp_apply,
      gradedTensorIncludeLeft_apply, gradedTensorIncludeRight_apply]
    simpa using gradedTensorBraiding_coe_tmul_coe 𝒜 ℬ ⟨x, hx⟩ ⟨1, SetLike.one_mem_graded ℬ⟩
  simpa only [AlgHom.toLinearMap_apply, GradedAlgHom.coe_toAlgHom, GradedAlgHom.comp_apply,
    gradedTensorIncludeLeft_apply, gradedTensorIncludeRight_apply] using LinearMap.congr_fun h a

/-- `gradedTensorBraiding 𝒜 ℬ` sends `1 ᵍ⊗ₜ[R] b` to `b ᵍ⊗ₜ[R] 1` with trivial Koszul sign. -/
@[simp]
theorem gradedTensorBraiding_one_tmul (b : B) :
    gradedTensorBraiding 𝒜 ℬ ((1 : A) ᵍ⊗ₜ[R] b) = b ᵍ⊗ₜ[R] (1 : A) := by
  have h : ((gradedTensorBraiding 𝒜 ℬ).comp (gradedTensorIncludeRight 𝒜 ℬ)).toAlgHom.toLinearMap =
      (gradedTensorIncludeLeft ℬ 𝒜).toAlgHom.toLinearMap := by
    refine (InternalGrading.ofDecomposition ℬ).linearMap_ext fun q y hy ↦ ?_
    rw [InternalGrading.ofDecomposition_piece] at hy
    simp only [AlgHom.toLinearMap_apply, GradedAlgHom.coe_toAlgHom, GradedAlgHom.comp_apply,
      gradedTensorIncludeLeft_apply, gradedTensorIncludeRight_apply]
    simpa using gradedTensorBraiding_coe_tmul_coe 𝒜 ℬ ⟨1, SetLike.one_mem_graded 𝒜⟩ ⟨y, hy⟩
  simpa only [AlgHom.toLinearMap_apply, GradedAlgHom.coe_toAlgHom, GradedAlgHom.comp_apply,
    gradedTensorIncludeLeft_apply, gradedTensorIncludeRight_apply] using LinearMap.congr_fun h b

/-- The Koszul braiding is symmetric: composing `gradedTensorBraiding ℬ 𝒜` with
`gradedTensorBraiding 𝒜 ℬ` yields the identity. -/
@[simp]
theorem gradedTensorBraiding_comp_self :
    (gradedTensorBraiding ℬ 𝒜).comp (gradedTensorBraiding 𝒜 ℬ) =
      GradedAlgHom.id R (gradedTensorGrading 𝒜 ℬ) := by
  ext <;> simp

/-- Pointwise involution of `gradedTensorBraiding`. -/
@[simp]
theorem gradedTensorBraiding_apply_apply (x : 𝒜 ᵍ⊗[R] ℬ) :
    gradedTensorBraiding ℬ 𝒜 (gradedTensorBraiding 𝒜 ℬ x) = x :=
  GradedAlgHom.congr_fun (gradedTensorBraiding_comp_self 𝒜 ℬ) x

/-- The canonical algebra structure map `R → A` bundled as a graded `R`-algebra homomorphism out
of `trivialGrading R R`. -/
noncomputable def gradedOfId : trivialGrading R R →ₐᵍ[R] 𝒜 where
  toAlgHom := Algebra.ofId R A
  map_mem {p r} hr := by
    rcases (mem_trivialGrading_iff R R).mp hr with rfl | rfl
    · exact SetLike.algebraMap_mem_graded 𝒜 r
    · simp

/-- Explicit characterization of `PaperLib.gradedOfId` via `Algebra.ofId`. -/
theorem gradedOfId_def : (gradedOfId 𝒜).toAlgHom = Algebra.ofId R A := (rfl)

/-- Evaluating `gradedOfId 𝒜` on `r : R` yields `algebraMap R A r`. -/
@[simp, grind =]
theorem gradedOfId_apply (r : R) : gradedOfId 𝒜 r = algebraMap R A r := (rfl)

/-- Left graded unitor `R ᵍ⊗[R] A → A` sending `r ᵍ⊗ₜ a` to `r • a`. -/
noncomputable def gradedTensorLid :
    gradedTensorGrading (trivialGrading R R) 𝒜 →ₐᵍ[R] 𝒜 :=
  gradedTensorLift (trivialGrading R R) 𝒜 𝒜 (gradedOfId 𝒜) (GradedAlgHom.id R 𝒜)
    fun i j r a ↦ by
      rcases (mem_trivialGrading_iff R R).mp r.2 with rfl | hr0
      · simp only [mul_zero, uzpow_zero, one_smul]
        exact Algebra.commutes (r : R) (a : A)
      · change algebraMap R A (r : R) * (a : A) = (-1 : ℤˣ) ^ (j * i) • ((a : A) * algebraMap R A r)
        simp [hr0]

/-- Explicit definition of `PaperLib.gradedTensorLid` via `gradedTensorLift`. -/
theorem gradedTensorLid_def :
    gradedTensorLid 𝒜 =
      gradedTensorLift (trivialGrading R R) 𝒜 𝒜 (gradedOfId 𝒜) (GradedAlgHom.id R 𝒜)
        (fun i j r a ↦ by
          rcases (mem_trivialGrading_iff R R).mp r.2 with rfl | hr0
          · simp only [mul_zero, uzpow_zero, one_smul]
            exact Algebra.commutes (r : R) (a : A)
          · change algebraMap R A (r : R) * (a : A) =
              (-1 : ℤˣ) ^ (j * i) • ((a : A) * algebraMap R A r)
            simp [hr0]) := (rfl)

/-- `gradedTensorLid 𝒜` sends a pure tensor `r ᵍ⊗ₜ[R] a` to `r • a`. -/
@[simp, grind =]
theorem gradedTensorLid_tmul (r : R) (a : A) :
    gradedTensorLid 𝒜 (r ᵍ⊗ₜ[R] a) = r • a := by
  rw [gradedTensorLid_def, gradedTensorLift_tmul]
  exact (Algebra.smul_def r a).symm

/-- Inverse left graded unitor `A → R ᵍ⊗[R] A` sending `a` to `1 ᵍ⊗ₜ a`. -/
noncomputable def gradedTensorLidSymm :
    𝒜 →ₐᵍ[R] gradedTensorGrading (trivialGrading R R) 𝒜 :=
  gradedTensorIncludeRight (trivialGrading R R) 𝒜

/-- `gradedTensorLidSymm 𝒜` sends `a` to `(1 : R) ᵍ⊗ₜ[R] a`. -/
@[simp, grind =]
theorem gradedTensorLidSymm_apply (a : A) :
    gradedTensorLidSymm 𝒜 a = (1 : R) ᵍ⊗ₜ[R] a :=
  gradedTensorIncludeRight_apply (trivialGrading R R) 𝒜 a

/-- Composing `gradedTensorLid 𝒜` with `gradedTensorLidSymm 𝒜` gives the identity on `𝒜`. -/
@[simp]
theorem gradedTensorLid_comp_symm :
    (gradedTensorLid 𝒜).comp (gradedTensorLidSymm 𝒜) = GradedAlgHom.id R 𝒜 := by
  ext a
  simp

/-- Composing `gradedTensorLidSymm 𝒜` with `gradedTensorLid 𝒜` gives the identity on
`trivialGrading R R ᵍ⊗[R] 𝒜`. -/
@[simp]
theorem gradedTensorLidSymm_comp :
    (gradedTensorLidSymm 𝒜).comp (gradedTensorLid 𝒜) =
      GradedAlgHom.id R (gradedTensorGrading (trivialGrading R R) 𝒜) := by
  apply gradedTensorAlgHom_ext
  · apply GradedAlgHom.ext
    intro r
    simp only [GradedAlgHom.comp_apply, GradedAlgHom.id_apply, gradedTensorIncludeLeft_apply,
      gradedTensorLid_tmul, gradedTensorLidSymm_apply]
    rw [gradedTensor_tmul_smul, ← gradedTensor_smul_tmul, smul_eq_mul, mul_one]
  · apply GradedAlgHom.ext
    intro a
    simp

/-- Right graded unitor `A ᵍ⊗[R] R → A` sending `a ᵍ⊗ₜ r` to `r • a`. -/
noncomputable def gradedTensorRid :
    gradedTensorGrading 𝒜 (trivialGrading R R) →ₐᵍ[R] 𝒜 :=
  gradedTensorLift 𝒜 (trivialGrading R R) 𝒜 (GradedAlgHom.id R 𝒜) (gradedOfId 𝒜)
    fun i j a r ↦ by
      rcases (mem_trivialGrading_iff R R).mp r.2 with rfl | hr0
      · simp only [zero_mul, uzpow_zero, one_smul]
        exact (Algebra.commutes (r : R) (a : A)).symm
      · change (a : A) * algebraMap R A (r : R) = (-1 : ℤˣ) ^ (j * i) • (algebraMap R A r * (a : A))
        simp [hr0]

/-- Explicit definition of `PaperLib.gradedTensorRid` via `gradedTensorLift`. -/
theorem gradedTensorRid_def :
    gradedTensorRid 𝒜 =
      gradedTensorLift 𝒜 (trivialGrading R R) 𝒜 (GradedAlgHom.id R 𝒜) (gradedOfId 𝒜)
        (fun i j a r ↦ by
          rcases (mem_trivialGrading_iff R R).mp r.2 with rfl | hr0
          · simp only [zero_mul, uzpow_zero, one_smul]
            exact (Algebra.commutes (r : R) (a : A)).symm
          · change (a : A) * algebraMap R A (r : R) =
              (-1 : ℤˣ) ^ (j * i) • (algebraMap R A r * (a : A))
            simp [hr0]) := (rfl)

/-- `gradedTensorRid 𝒜` sends a pure tensor `a ᵍ⊗ₜ[R] r` to `r • a`. -/
@[simp, grind =]
theorem gradedTensorRid_tmul (a : A) (r : R) :
    gradedTensorRid 𝒜 (a ᵍ⊗ₜ[R] r) = r • a := by
  rw [gradedTensorRid_def, gradedTensorLift_tmul]
  change a * algebraMap R A r = r • a
  rw [← Algebra.commutes, Algebra.smul_def]

/-- Inverse right graded unitor `A → A ᵍ⊗[R] R` sending `a` to `a ᵍ⊗ₜ 1`. -/
noncomputable def gradedTensorRidSymm :
    𝒜 →ₐᵍ[R] gradedTensorGrading 𝒜 (trivialGrading R R) :=
  gradedTensorIncludeLeft 𝒜 (trivialGrading R R)

/-- `gradedTensorRidSymm 𝒜` sends `a` to `a ᵍ⊗ₜ[R] (1 : R)`. -/
@[simp, grind =]
theorem gradedTensorRidSymm_apply (a : A) :
    gradedTensorRidSymm 𝒜 a = a ᵍ⊗ₜ[R] (1 : R) :=
  gradedTensorIncludeLeft_apply 𝒜 (trivialGrading R R) a

/-- Composing `gradedTensorRid 𝒜` with `gradedTensorRidSymm 𝒜` gives the identity on `𝒜`. -/
@[simp]
theorem gradedTensorRid_comp_symm :
    (gradedTensorRid 𝒜).comp (gradedTensorRidSymm 𝒜) = GradedAlgHom.id R 𝒜 := by
  ext a
  simp

/-- Composing `gradedTensorRidSymm 𝒜` with `gradedTensorRid 𝒜` gives the identity on
`𝒜 ᵍ⊗[R] trivialGrading R R`. -/
@[simp]
theorem gradedTensorRidSymm_comp :
    (gradedTensorRidSymm 𝒜).comp (gradedTensorRid 𝒜) =
      GradedAlgHom.id R (gradedTensorGrading 𝒜 (trivialGrading R R)) := by
  apply gradedTensorAlgHom_ext
  · apply GradedAlgHom.ext
    intro a
    simp
  · apply GradedAlgHom.ext
    intro r
    simp only [GradedAlgHom.comp_apply, GradedAlgHom.id_apply, gradedTensorIncludeRight_apply,
      gradedTensorRid_tmul, gradedTensorRidSymm_apply]
    rw [gradedTensor_smul_tmul, ← gradedTensor_tmul_smul, smul_eq_mul, mul_one]

private noncomputable def gradedTensorAssocLeft :
    gradedTensorGrading 𝒜 ℬ →ₐᵍ[R] gradedTensorGrading 𝒜 (gradedTensorGrading ℬ 𝒞) :=
  gradedTensorLift 𝒜 ℬ (gradedTensorGrading 𝒜 (gradedTensorGrading ℬ 𝒞))
    (gradedTensorIncludeLeft 𝒜 (gradedTensorGrading ℬ 𝒞))
    ((gradedTensorIncludeRight 𝒜 (gradedTensorGrading ℬ 𝒞)).comp (gradedTensorIncludeLeft ℬ 𝒞))
    fun i j a b ↦ by
      have hb : b.1 ᵍ⊗ₜ[R] (1 : C) ∈ gradedTensorGrading ℬ 𝒞 j :=
        gradedTensorIncludeLeft_apply ℬ 𝒞 b.1 ▸ (gradedTensorIncludeLeft ℬ 𝒞).map_mem b.2
      simp only [GradedAlgHom.comp_apply, gradedTensorIncludeLeft_apply,
        gradedTensorIncludeRight_apply]
      rw [gradedTensor_tmul_one_mul_one_tmul_comm a.2 hb, mul_comm j i]

private theorem gradedTensorAssocLeft_tmul (a : A) (b : B) :
    gradedTensorAssocLeft 𝒜 ℬ 𝒞 (a ᵍ⊗ₜ[R] b) = a ᵍ⊗ₜ[R] (b ᵍ⊗ₜ[R] (1 : C)) := by
  rw [gradedTensorAssocLeft, gradedTensorLift_tmul]
  simp only [GradedAlgHom.comp_apply, gradedTensorIncludeLeft_apply,
    gradedTensorIncludeRight_apply]
  exact GradedTensorProduct.tmul_one_mul_one_tmul 𝒜 (gradedTensorGrading ℬ 𝒞) a (b ᵍ⊗ₜ[R] (1 : C))

/-- The graded associator `(𝒜 ᵍ⊗[R] ℬ) ᵍ⊗[R] 𝒞 →ₐᵍ[R] 𝒜 ᵍ⊗[R] (ℬ ᵍ⊗[R] 𝒞)` sending
`(a ᵍ⊗ₜ b) ᵍ⊗ₜ c` to `a ᵍ⊗ₜ (b ᵍ⊗ₜ c)`. -/
noncomputable def gradedTensorAssoc :
    gradedTensorGrading (gradedTensorGrading 𝒜 ℬ) 𝒞 →ₐᵍ[R]
      gradedTensorGrading 𝒜 (gradedTensorGrading ℬ 𝒞) :=
  gradedTensorLift (gradedTensorGrading 𝒜 ℬ) 𝒞
    (gradedTensorGrading 𝒜 (gradedTensorGrading ℬ 𝒞))
    (gradedTensorAssocLeft 𝒜 ℬ 𝒞)
    ((gradedTensorIncludeRight 𝒜 (gradedTensorGrading ℬ 𝒞)).comp (gradedTensorIncludeRight ℬ 𝒞))
    fun m k ab c ↦ by
      have key : ab.1 ∈ LinearMap.ker
          (((GradedTensorProduct.mulHom 𝒜 (gradedTensorGrading ℬ 𝒞)).flip
              ((1 : A) ᵍ⊗ₜ[R] ((1 : B) ᵍ⊗ₜ[R] (c : C))) -
            ((((-1 : ℤˣ) ^ (k * m) : ℤˣ) : ℤ) : R) •
              GradedTensorProduct.mulHom 𝒜 (gradedTensorGrading ℬ 𝒞)
                ((1 : A) ᵍ⊗ₜ[R] ((1 : B) ᵍ⊗ₜ[R] (c : C)))) ∘ₗ
            (gradedTensorAssocLeft 𝒜 ℬ 𝒞).toAlgHom.toLinearMap) := by
        refine gradedTensorGrading_le 𝒜 ℬ (fun i a ha b hb ↦ ?_) ab.2
        have hb1 : b ᵍ⊗ₜ[R] (1 : C) ∈ gradedTensorGrading ℬ 𝒞 (m - i) :=
          gradedTensorIncludeLeft_apply ℬ 𝒞 b ▸ (gradedTensorIncludeLeft ℬ 𝒞).map_mem hb
        have hc1 : (1 : B) ᵍ⊗ₜ[R] (c : C) ∈ gradedTensorGrading ℬ 𝒞 k :=
          gradedTensorIncludeRight_apply ℬ 𝒞 c.1 ▸ (gradedTensorIncludeRight ℬ 𝒞).map_mem c.2
        simp only [LinearMap.mem_ker, LinearMap.comp_apply, LinearMap.sub_apply,
          LinearMap.flip_apply, LinearMap.smul_apply, AlgHom.toLinearMap_apply,
          GradedAlgHom.coe_toAlgHom, gradedTensorAssocLeft_tmul,
          ← GradedTensorProduct.mul_def, sub_eq_zero, Int.cast_smul_eq_zsmul R, ← Units.smul_def]
        rw [GradedTensorProduct.tmul_coe_mul_one_tmul 𝒜 (gradedTensorGrading ℬ 𝒞) a ⟨_, hb1⟩,
          GradedTensorProduct.tmul_one_mul_one_tmul ℬ 𝒞 b (c : C),
          GradedTensorProduct.tmul_coe_mul_coe_tmul 𝒜 (gradedTensorGrading ℬ 𝒞) (1 : A)
            ⟨_, hc1⟩ ⟨a, ha⟩ (b ᵍ⊗ₜ[R] (1 : C)),
          one_mul, GradedTensorProduct.tmul_coe_mul_coe_tmul ℬ 𝒞 (1 : B) c ⟨b, hb⟩ (1 : C),
          one_mul, mul_one, Units.smul_def ((-1 : ℤˣ) ^ (k * (m - i))), ← Int.cast_smul_eq_zsmul R,
          gradedTensor_tmul_smul, Int.cast_smul_eq_zsmul R, ← Units.smul_def, smul_smul, smul_smul,
          ← Int.negOnePow_def, ← Int.negOnePow_def, ← Int.negOnePow_def,
          ← Int.negOnePow_add, ← Int.negOnePow_add]
        have hexp : (k * m + k * i + k * (m - i)).negOnePow = 1 :=
          Int.negOnePow_even _ ⟨k * m, by ring⟩
        rw [hexp, one_smul]
      simpa only [LinearMap.mem_ker, LinearMap.comp_apply, LinearMap.sub_apply,
        LinearMap.flip_apply, LinearMap.smul_apply, AlgHom.toLinearMap_apply,
        GradedAlgHom.coe_toAlgHom, GradedAlgHom.comp_apply, gradedTensorIncludeRight_apply,
        ← GradedTensorProduct.mul_def, sub_eq_zero, Int.cast_smul_eq_zsmul R,
        ← Units.smul_def] using key

/-- Explicit definition of `PaperLib.gradedTensorAssoc` via `gradedTensorLift`. -/
theorem gradedTensorAssoc_def :
    gradedTensorAssoc 𝒜 ℬ 𝒞 =
      gradedTensorLift (gradedTensorGrading 𝒜 ℬ) 𝒞
        (gradedTensorGrading 𝒜 (gradedTensorGrading ℬ 𝒞))
        (gradedTensorLift 𝒜 ℬ (gradedTensorGrading 𝒜 (gradedTensorGrading ℬ 𝒞))
          (gradedTensorIncludeLeft 𝒜 (gradedTensorGrading ℬ 𝒞))
          ((gradedTensorIncludeRight 𝒜 (gradedTensorGrading ℬ 𝒞)).comp
            (gradedTensorIncludeLeft ℬ 𝒞))
          (fun i j a b ↦ by
            have hb : b.1 ᵍ⊗ₜ[R] (1 : C) ∈ gradedTensorGrading ℬ 𝒞 j :=
              gradedTensorIncludeLeft_apply ℬ 𝒞 b.1 ▸ (gradedTensorIncludeLeft ℬ 𝒞).map_mem b.2
            simp only [GradedAlgHom.comp_apply, gradedTensorIncludeLeft_apply,
              gradedTensorIncludeRight_apply]
            rw [gradedTensor_tmul_one_mul_one_tmul_comm a.2 hb, mul_comm j i]))
        ((gradedTensorIncludeRight 𝒜 (gradedTensorGrading ℬ 𝒞)).comp
          (gradedTensorIncludeRight ℬ 𝒞))
        (fun m k ab c ↦ by
          let L := gradedTensorLift 𝒜 ℬ (gradedTensorGrading 𝒜 (gradedTensorGrading ℬ 𝒞))
            (gradedTensorIncludeLeft 𝒜 (gradedTensorGrading ℬ 𝒞))
            ((gradedTensorIncludeRight 𝒜 (gradedTensorGrading ℬ 𝒞)).comp
              (gradedTensorIncludeLeft ℬ 𝒞))
            (fun i j a b ↦ by
              have hb : b.1 ᵍ⊗ₜ[R] (1 : C) ∈ gradedTensorGrading ℬ 𝒞 j :=
                gradedTensorIncludeLeft_apply ℬ 𝒞 b.1 ▸ (gradedTensorIncludeLeft ℬ 𝒞).map_mem b.2
              simp only [GradedAlgHom.comp_apply, gradedTensorIncludeLeft_apply,
                gradedTensorIncludeRight_apply]
              rw [gradedTensor_tmul_one_mul_one_tmul_comm a.2 hb, mul_comm j i])
          have hL (a : A) (b : B) : L (a ᵍ⊗ₜ[R] b) = a ᵍ⊗ₜ[R] (b ᵍ⊗ₜ[R] (1 : C)) := by
            rw [gradedTensorLift_tmul]
            simp only [GradedAlgHom.comp_apply, gradedTensorIncludeLeft_apply,
              gradedTensorIncludeRight_apply]
            exact GradedTensorProduct.tmul_one_mul_one_tmul 𝒜 (gradedTensorGrading ℬ 𝒞) a
              (b ᵍ⊗ₜ[R] (1 : C))
          have key : ab.1 ∈ LinearMap.ker
              (((GradedTensorProduct.mulHom 𝒜 (gradedTensorGrading ℬ 𝒞)).flip
                  ((1 : A) ᵍ⊗ₜ[R] ((1 : B) ᵍ⊗ₜ[R] (c : C))) -
                ((((-1 : ℤˣ) ^ (k * m) : ℤˣ) : ℤ) : R) •
                  GradedTensorProduct.mulHom 𝒜 (gradedTensorGrading ℬ 𝒞)
                    ((1 : A) ᵍ⊗ₜ[R] ((1 : B) ᵍ⊗ₜ[R] (c : C)))) ∘ₗ
                L.toAlgHom.toLinearMap) := by
            refine gradedTensorGrading_le 𝒜 ℬ (fun i a ha b hb ↦ ?_) ab.2
            have hb1 : b ᵍ⊗ₜ[R] (1 : C) ∈ gradedTensorGrading ℬ 𝒞 (m - i) :=
              gradedTensorIncludeLeft_apply ℬ 𝒞 b ▸ (gradedTensorIncludeLeft ℬ 𝒞).map_mem hb
            have hc1 : (1 : B) ᵍ⊗ₜ[R] (c : C) ∈ gradedTensorGrading ℬ 𝒞 k :=
              gradedTensorIncludeRight_apply ℬ 𝒞 c.1 ▸
                (gradedTensorIncludeRight ℬ 𝒞).map_mem c.2
            simp only [LinearMap.mem_ker, LinearMap.comp_apply, LinearMap.sub_apply,
              LinearMap.flip_apply, LinearMap.smul_apply, AlgHom.toLinearMap_apply,
              GradedAlgHom.coe_toAlgHom, hL, ← GradedTensorProduct.mul_def, sub_eq_zero,
              Int.cast_smul_eq_zsmul R, ← Units.smul_def]
            rw [GradedTensorProduct.tmul_coe_mul_one_tmul 𝒜 (gradedTensorGrading ℬ 𝒞) a ⟨_, hb1⟩,
              GradedTensorProduct.tmul_one_mul_one_tmul ℬ 𝒞 b (c : C),
              GradedTensorProduct.tmul_coe_mul_coe_tmul 𝒜 (gradedTensorGrading ℬ 𝒞) (1 : A)
                ⟨_, hc1⟩ ⟨a, ha⟩ (b ᵍ⊗ₜ[R] (1 : C)),
              one_mul, GradedTensorProduct.tmul_coe_mul_coe_tmul ℬ 𝒞 (1 : B) c ⟨b, hb⟩ (1 : C),
              one_mul, mul_one, Units.smul_def ((-1 : ℤˣ) ^ (k * (m - i))),
              ← Int.cast_smul_eq_zsmul R, gradedTensor_tmul_smul, Int.cast_smul_eq_zsmul R,
              ← Units.smul_def, smul_smul, smul_smul, ← Int.negOnePow_def, ← Int.negOnePow_def,
              ← Int.negOnePow_def, ← Int.negOnePow_add, ← Int.negOnePow_add]
            have hexp : (k * m + k * i + k * (m - i)).negOnePow = 1 :=
              Int.negOnePow_even _ ⟨k * m, by ring⟩
            rw [hexp, one_smul]
          simpa only [LinearMap.mem_ker, LinearMap.comp_apply, LinearMap.sub_apply,
            LinearMap.flip_apply, LinearMap.smul_apply, AlgHom.toLinearMap_apply,
            GradedAlgHom.coe_toAlgHom, GradedAlgHom.comp_apply, gradedTensorIncludeRight_apply,
            ← GradedTensorProduct.mul_def, sub_eq_zero, Int.cast_smul_eq_zsmul R,
            ← Units.smul_def] using key) := (rfl)

/-- `gradedTensorAssoc 𝒜 ℬ 𝒞` sends `(a ᵍ⊗ₜ[R] b) ᵍ⊗ₜ[R] c` to `a ᵍ⊗ₜ[R] (b ᵍ⊗ₜ[R] c)`. -/
@[simp, grind =]
theorem gradedTensorAssoc_tmul (a : A) (b : B) (c : C) :
    gradedTensorAssoc 𝒜 ℬ 𝒞 ((a ᵍ⊗ₜ[R] b) ᵍ⊗ₜ[R] c) = a ᵍ⊗ₜ[R] (b ᵍ⊗ₜ[R] c) := by
  rw [gradedTensorAssoc, gradedTensorLift_tmul, gradedTensorAssocLeft_tmul]
  simp only [GradedAlgHom.comp_apply, gradedTensorIncludeRight_apply]
  rw [← GradedTensorProduct.tmul_one_mul_one_tmul 𝒜 (gradedTensorGrading ℬ 𝒞) a
      (b ᵍ⊗ₜ[R] (1 : C)),
    mul_assoc,
    ← GradedTensorProduct.includeRight_apply 𝒜 (gradedTensorGrading ℬ 𝒞) (b ᵍ⊗ₜ[R] (1 : C)),
    ← GradedTensorProduct.includeRight_apply 𝒜 (gradedTensorGrading ℬ 𝒞) ((1 : B) ᵍ⊗ₜ[R] c),
    ← map_mul, GradedTensorProduct.includeRight_apply,
    GradedTensorProduct.tmul_one_mul_one_tmul ℬ 𝒞 b c,
    GradedTensorProduct.tmul_one_mul_one_tmul]

private noncomputable def gradedTensorAssocSymmRight :
    gradedTensorGrading ℬ 𝒞 →ₐᵍ[R] gradedTensorGrading (gradedTensorGrading 𝒜 ℬ) 𝒞 :=
  gradedTensorLift ℬ 𝒞 (gradedTensorGrading (gradedTensorGrading 𝒜 ℬ) 𝒞)
    ((gradedTensorIncludeLeft (gradedTensorGrading 𝒜 ℬ) 𝒞).comp (gradedTensorIncludeRight 𝒜 ℬ))
    (gradedTensorIncludeRight (gradedTensorGrading 𝒜 ℬ) 𝒞)
    fun j k b c ↦ by
      have hb : ((1 : A) ᵍ⊗ₜ[R] b.1) ∈ gradedTensorGrading 𝒜 ℬ j :=
        gradedTensorIncludeRight_apply 𝒜 ℬ b.1 ▸ (gradedTensorIncludeRight 𝒜 ℬ).map_mem b.2
      simp only [GradedAlgHom.comp_apply, gradedTensorIncludeLeft_apply,
        gradedTensorIncludeRight_apply]
      rw [gradedTensor_tmul_one_mul_one_tmul_comm hb c.2, mul_comm k j]

private theorem gradedTensorAssocSymmRight_tmul (b : B) (c : C) :
    gradedTensorAssocSymmRight 𝒜 ℬ 𝒞 (b ᵍ⊗ₜ[R] c) = ((1 : A) ᵍ⊗ₜ[R] b) ᵍ⊗ₜ[R] c := by
  rw [gradedTensorAssocSymmRight, gradedTensorLift_tmul]
  simp only [GradedAlgHom.comp_apply, gradedTensorIncludeLeft_apply,
    gradedTensorIncludeRight_apply]
  exact GradedTensorProduct.tmul_one_mul_one_tmul (gradedTensorGrading 𝒜 ℬ) 𝒞
    ((1 : A) ᵍ⊗ₜ[R] b) c

/-- The inverse graded associator `𝒜 ᵍ⊗[R] (ℬ ᵍ⊗[R] 𝒞) →ₐᵍ[R] (𝒜 ᵍ⊗[R] ℬ) ᵍ⊗[R] 𝒞` sending
`a ᵍ⊗ₜ (b ᵍ⊗ₜ c)` to `(a ᵍ⊗ₜ b) ᵍ⊗ₜ c`. -/
noncomputable def gradedTensorAssocSymm :
    gradedTensorGrading 𝒜 (gradedTensorGrading ℬ 𝒞) →ₐᵍ[R]
      gradedTensorGrading (gradedTensorGrading 𝒜 ℬ) 𝒞 :=
  gradedTensorLift 𝒜 (gradedTensorGrading ℬ 𝒞)
    (gradedTensorGrading (gradedTensorGrading 𝒜 ℬ) 𝒞)
    ((gradedTensorIncludeLeft (gradedTensorGrading 𝒜 ℬ) 𝒞).comp (gradedTensorIncludeLeft 𝒜 ℬ))
    (gradedTensorAssocSymmRight 𝒜 ℬ 𝒞)
    fun i n a bc ↦ by
      have key : bc.1 ∈ LinearMap.ker
          ((GradedTensorProduct.mulHom (gradedTensorGrading 𝒜 ℬ) 𝒞
              (((a : A) ᵍ⊗ₜ[R] (1 : B)) ᵍ⊗ₜ[R] (1 : C)) -
            ((((-1 : ℤˣ) ^ (n * i) : ℤˣ) : ℤ) : R) •
              (GradedTensorProduct.mulHom (gradedTensorGrading 𝒜 ℬ) 𝒞).flip
                (((a : A) ᵍ⊗ₜ[R] (1 : B)) ᵍ⊗ₜ[R] (1 : C))) ∘ₗ
            (gradedTensorAssocSymmRight 𝒜 ℬ 𝒞).toAlgHom.toLinearMap) := by
        refine gradedTensorGrading_le ℬ 𝒞 (fun j b hb c hc ↦ ?_) bc.2
        have ha1 : (a : A) ᵍ⊗ₜ[R] (1 : B) ∈ gradedTensorGrading 𝒜 ℬ i :=
          gradedTensorIncludeLeft_apply 𝒜 ℬ a.1 ▸ (gradedTensorIncludeLeft 𝒜 ℬ).map_mem a.2
        have hb1 : (1 : A) ᵍ⊗ₜ[R] b ∈ gradedTensorGrading 𝒜 ℬ j :=
          gradedTensorIncludeRight_apply 𝒜 ℬ b ▸ (gradedTensorIncludeRight 𝒜 ℬ).map_mem hb
        simp only [LinearMap.mem_ker, LinearMap.comp_apply, LinearMap.sub_apply,
          LinearMap.flip_apply, LinearMap.smul_apply, AlgHom.toLinearMap_apply,
          GradedAlgHom.coe_toAlgHom, gradedTensorAssocSymmRight_tmul,
          ← GradedTensorProduct.mul_def, sub_eq_zero, Int.cast_smul_eq_zsmul R, ← Units.smul_def]
        rw [GradedTensorProduct.tmul_one_mul_coe_tmul (gradedTensorGrading 𝒜 ℬ) 𝒞
            ((a : A) ᵍ⊗ₜ[R] (1 : B)) ⟨_, hb1⟩ c,
          GradedTensorProduct.tmul_one_mul_one_tmul 𝒜 ℬ (a : A) b,
          GradedTensorProduct.tmul_coe_mul_coe_tmul (gradedTensorGrading 𝒜 ℬ) 𝒞
            ((1 : A) ᵍ⊗ₜ[R] b) ⟨c, hc⟩ ⟨_, ha1⟩ (1 : C),
          mul_one, GradedTensorProduct.tmul_coe_mul_coe_tmul 𝒜 ℬ (1 : A) ⟨b, hb⟩ a (1 : B),
          one_mul, mul_one, Units.smul_def ((-1 : ℤˣ) ^ (j * i)), ← Int.cast_smul_eq_zsmul R,
          gradedTensor_smul_tmul, Int.cast_smul_eq_zsmul R, ← Units.smul_def, smul_smul, smul_smul,
          ← Int.negOnePow_def, ← Int.negOnePow_def, ← Int.negOnePow_def,
          ← Int.negOnePow_add, ← Int.negOnePow_add]
        have hexp : (n * i + (n - j) * i + j * i).negOnePow = 1 :=
          Int.negOnePow_even _ ⟨n * i, by ring⟩
        rw [hexp, one_smul]
      simpa only [LinearMap.mem_ker, LinearMap.comp_apply, LinearMap.sub_apply,
        LinearMap.flip_apply, LinearMap.smul_apply, AlgHom.toLinearMap_apply,
        GradedAlgHom.coe_toAlgHom, GradedAlgHom.comp_apply, gradedTensorIncludeLeft_apply,
        ← GradedTensorProduct.mul_def, sub_eq_zero, Int.cast_smul_eq_zsmul R,
        ← Units.smul_def] using key

/-- Explicit definition of `PaperLib.gradedTensorAssocSymm` via `gradedTensorLift`. -/
theorem gradedTensorAssocSymm_def :
    gradedTensorAssocSymm 𝒜 ℬ 𝒞 =
      gradedTensorLift 𝒜 (gradedTensorGrading ℬ 𝒞)
        (gradedTensorGrading (gradedTensorGrading 𝒜 ℬ) 𝒞)
        ((gradedTensorIncludeLeft (gradedTensorGrading 𝒜 ℬ) 𝒞).comp
          (gradedTensorIncludeLeft 𝒜 ℬ))
        (gradedTensorLift ℬ 𝒞 (gradedTensorGrading (gradedTensorGrading 𝒜 ℬ) 𝒞)
          ((gradedTensorIncludeLeft (gradedTensorGrading 𝒜 ℬ) 𝒞).comp
            (gradedTensorIncludeRight 𝒜 ℬ))
          (gradedTensorIncludeRight (gradedTensorGrading 𝒜 ℬ) 𝒞)
          (fun j k b c ↦ by
            have hb : ((1 : A) ᵍ⊗ₜ[R] b.1) ∈ gradedTensorGrading 𝒜 ℬ j :=
              gradedTensorIncludeRight_apply 𝒜 ℬ b.1 ▸
                (gradedTensorIncludeRight 𝒜 ℬ).map_mem b.2
            simp only [GradedAlgHom.comp_apply, gradedTensorIncludeLeft_apply,
              gradedTensorIncludeRight_apply]
            rw [gradedTensor_tmul_one_mul_one_tmul_comm hb c.2, mul_comm k j]))
        (fun i n a bc ↦ by
          let R' := gradedTensorLift ℬ 𝒞 (gradedTensorGrading (gradedTensorGrading 𝒜 ℬ) 𝒞)
            ((gradedTensorIncludeLeft (gradedTensorGrading 𝒜 ℬ) 𝒞).comp
              (gradedTensorIncludeRight 𝒜 ℬ))
            (gradedTensorIncludeRight (gradedTensorGrading 𝒜 ℬ) 𝒞)
            (fun j k b c ↦ by
              have hb : ((1 : A) ᵍ⊗ₜ[R] b.1) ∈ gradedTensorGrading 𝒜 ℬ j :=
                gradedTensorIncludeRight_apply 𝒜 ℬ b.1 ▸
                  (gradedTensorIncludeRight 𝒜 ℬ).map_mem b.2
              simp only [GradedAlgHom.comp_apply, gradedTensorIncludeLeft_apply,
                gradedTensorIncludeRight_apply]
              rw [gradedTensor_tmul_one_mul_one_tmul_comm hb c.2, mul_comm k j])
          have hR' (b : B) (c : C) : R' (b ᵍ⊗ₜ[R] c) = ((1 : A) ᵍ⊗ₜ[R] b) ᵍ⊗ₜ[R] c := by
            rw [gradedTensorLift_tmul]
            simp only [GradedAlgHom.comp_apply, gradedTensorIncludeLeft_apply,
              gradedTensorIncludeRight_apply]
            exact GradedTensorProduct.tmul_one_mul_one_tmul (gradedTensorGrading 𝒜 ℬ) 𝒞
              ((1 : A) ᵍ⊗ₜ[R] b) c
          have key : bc.1 ∈ LinearMap.ker
              ((GradedTensorProduct.mulHom (gradedTensorGrading 𝒜 ℬ) 𝒞
                  (((a : A) ᵍ⊗ₜ[R] (1 : B)) ᵍ⊗ₜ[R] (1 : C)) -
                ((((-1 : ℤˣ) ^ (n * i) : ℤˣ) : ℤ) : R) •
                  (GradedTensorProduct.mulHom (gradedTensorGrading 𝒜 ℬ) 𝒞).flip
                    (((a : A) ᵍ⊗ₜ[R] (1 : B)) ᵍ⊗ₜ[R] (1 : C))) ∘ₗ
                R'.toAlgHom.toLinearMap) := by
            refine gradedTensorGrading_le ℬ 𝒞 (fun j b hb c hc ↦ ?_) bc.2
            have ha1 : (a : A) ᵍ⊗ₜ[R] (1 : B) ∈ gradedTensorGrading 𝒜 ℬ i :=
              gradedTensorIncludeLeft_apply 𝒜 ℬ a.1 ▸ (gradedTensorIncludeLeft 𝒜 ℬ).map_mem a.2
            have hb1 : (1 : A) ᵍ⊗ₜ[R] b ∈ gradedTensorGrading 𝒜 ℬ j :=
              gradedTensorIncludeRight_apply 𝒜 ℬ b ▸ (gradedTensorIncludeRight 𝒜 ℬ).map_mem hb
            simp only [LinearMap.mem_ker, LinearMap.comp_apply, LinearMap.sub_apply,
              LinearMap.flip_apply, LinearMap.smul_apply, AlgHom.toLinearMap_apply,
              GradedAlgHom.coe_toAlgHom, hR', ← GradedTensorProduct.mul_def, sub_eq_zero,
              Int.cast_smul_eq_zsmul R, ← Units.smul_def]
            rw [GradedTensorProduct.tmul_one_mul_coe_tmul (gradedTensorGrading 𝒜 ℬ) 𝒞
                ((a : A) ᵍ⊗ₜ[R] (1 : B)) ⟨_, hb1⟩ c,
              GradedTensorProduct.tmul_one_mul_one_tmul 𝒜 ℬ (a : A) b,
              GradedTensorProduct.tmul_coe_mul_coe_tmul (gradedTensorGrading 𝒜 ℬ) 𝒞
                ((1 : A) ᵍ⊗ₜ[R] b) ⟨c, hc⟩ ⟨_, ha1⟩ (1 : C),
              mul_one, GradedTensorProduct.tmul_coe_mul_coe_tmul 𝒜 ℬ (1 : A) ⟨b, hb⟩ a (1 : B),
              one_mul, mul_one, Units.smul_def ((-1 : ℤˣ) ^ (j * i)),
              ← Int.cast_smul_eq_zsmul R, gradedTensor_smul_tmul, Int.cast_smul_eq_zsmul R,
              ← Units.smul_def, smul_smul, smul_smul, ← Int.negOnePow_def, ← Int.negOnePow_def,
              ← Int.negOnePow_def, ← Int.negOnePow_add, ← Int.negOnePow_add]
            have hexp : (n * i + (n - j) * i + j * i).negOnePow = 1 :=
              Int.negOnePow_even _ ⟨n * i, by ring⟩
            rw [hexp, one_smul]
          simpa only [LinearMap.mem_ker, LinearMap.comp_apply, LinearMap.sub_apply,
            LinearMap.flip_apply, LinearMap.smul_apply, AlgHom.toLinearMap_apply,
            GradedAlgHom.coe_toAlgHom, GradedAlgHom.comp_apply, gradedTensorIncludeLeft_apply,
            ← GradedTensorProduct.mul_def, sub_eq_zero, Int.cast_smul_eq_zsmul R,
            ← Units.smul_def] using key) := (rfl)

/-- `gradedTensorAssocSymm 𝒜 ℬ 𝒞` sends `a ᵍ⊗ₜ[R] (b ᵍ⊗ₜ[R] c)` to `(a ᵍ⊗ₜ[R] b) ᵍ⊗ₜ[R] c`. -/
@[simp, grind =]
theorem gradedTensorAssocSymm_tmul (a : A) (b : B) (c : C) :
    gradedTensorAssocSymm 𝒜 ℬ 𝒞 (a ᵍ⊗ₜ[R] (b ᵍ⊗ₜ[R] c)) = (a ᵍ⊗ₜ[R] b) ᵍ⊗ₜ[R] c := by
  rw [gradedTensorAssocSymm, gradedTensorLift_tmul, gradedTensorAssocSymmRight_tmul]
  simp only [GradedAlgHom.comp_apply, gradedTensorIncludeLeft_apply]
  rw [← GradedTensorProduct.tmul_one_mul_one_tmul (gradedTensorGrading 𝒜 ℬ) 𝒞
      ((1 : A) ᵍ⊗ₜ[R] b) c,
    ← mul_assoc,
    ← GradedTensorProduct.includeLeft_apply (gradedTensorGrading 𝒜 ℬ) 𝒞 (a ᵍ⊗ₜ[R] (1 : B)),
    ← GradedTensorProduct.includeLeft_apply (gradedTensorGrading 𝒜 ℬ) 𝒞 ((1 : A) ᵍ⊗ₜ[R] b),
    ← map_mul, GradedTensorProduct.includeLeft_apply,
    GradedTensorProduct.tmul_one_mul_one_tmul 𝒜 ℬ a b,
    GradedTensorProduct.tmul_one_mul_one_tmul]

/-- Composing `gradedTensorAssocSymm 𝒜 ℬ 𝒞` with `gradedTensorAssoc 𝒜 ℬ 𝒞` gives the identity. -/
@[simp]
theorem gradedTensorAssocSymm_comp_gradedTensorAssoc :
    (gradedTensorAssocSymm 𝒜 ℬ 𝒞).comp (gradedTensorAssoc 𝒜 ℬ 𝒞) =
      GradedAlgHom.id R (gradedTensorGrading (gradedTensorGrading 𝒜 ℬ) 𝒞) := by
  apply gradedTensorAlgHom_ext
  · apply gradedTensorAlgHom_ext <;> (ext; simp)
  · apply GradedAlgHom.ext
    intro c
    simp only [GradedAlgHom.comp_apply, GradedAlgHom.id_apply, gradedTensorIncludeRight_apply]
    have h1 : (1 : 𝒜 ᵍ⊗[R] ℬ) = (1 : A) ᵍ⊗ₜ[R] (1 : B) := (rfl)
    rw [h1, gradedTensorAssoc_tmul, gradedTensorAssocSymm_tmul]

/-- Composing `gradedTensorAssoc 𝒜 ℬ 𝒞` with `gradedTensorAssocSymm 𝒜 ℬ 𝒞` gives the identity. -/
@[simp]
theorem gradedTensorAssoc_comp_gradedTensorAssocSymm :
    (gradedTensorAssoc 𝒜 ℬ 𝒞).comp (gradedTensorAssocSymm 𝒜 ℬ 𝒞) =
      GradedAlgHom.id R (gradedTensorGrading 𝒜 (gradedTensorGrading ℬ 𝒞)) := by
  apply gradedTensorAlgHom_ext
  · apply GradedAlgHom.ext
    intro a
    simp only [GradedAlgHom.comp_apply, GradedAlgHom.id_apply, gradedTensorIncludeLeft_apply]
    have h1 : (1 : ℬ ᵍ⊗[R] 𝒞) = (1 : B) ᵍ⊗ₜ[R] (1 : C) := (rfl)
    rw [h1, gradedTensorAssocSymm_tmul, gradedTensorAssoc_tmul]
  · apply gradedTensorAlgHom_ext <;> (ext; simp)

/-- Pointwise left inverse identity for `gradedTensorAssoc`. -/
@[simp]
theorem gradedTensorAssocSymm_gradedTensorAssoc (x : gradedTensorGrading 𝒜 ℬ ᵍ⊗[R] 𝒞) :
    gradedTensorAssocSymm 𝒜 ℬ 𝒞 (gradedTensorAssoc 𝒜 ℬ 𝒞 x) = x :=
  GradedAlgHom.congr_fun (gradedTensorAssocSymm_comp_gradedTensorAssoc 𝒜 ℬ 𝒞) x

/-- Pointwise right inverse identity for `gradedTensorAssoc`. -/
@[simp]
theorem gradedTensorAssoc_gradedTensorAssocSymm (x : 𝒜 ᵍ⊗[R] gradedTensorGrading ℬ 𝒞) :
    gradedTensorAssoc 𝒜 ℬ 𝒞 (gradedTensorAssocSymm 𝒜 ℬ 𝒞 x) = x :=
  GradedAlgHom.congr_fun (gradedTensorAssoc_comp_gradedTensorAssocSymm 𝒜 ℬ 𝒞) x

end BraidingUnitorsAssoc

end GradedTensorMonoidal

end PaperLib
