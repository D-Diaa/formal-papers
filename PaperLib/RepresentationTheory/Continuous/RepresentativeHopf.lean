module

public import Mathlib.RingTheory.HopfAlgebra.Basic
public import TauCeti.RepresentationTheory.Continuous.Representative

import Mathlib.Analysis.CStarAlgebra.Matrix

/-!
# Representative Coordinate Coalgebra, Bialgebra, and Commutative Hopf $*$-Algebra

This module equips `TauCeti.representativeStarSubalgebra` $\mathcal{R}_{\mathbb{k}}(G)$ with its
canonical point evaluation, counit, injective tensor evaluation, comultiplication, coalgebra,
bialgebra, dual-adjoint inversion symmetry, involutive antipode, and commutative Hopf $*$-algebra
structures over $\mathbb{k} \in \{\mathbb{R}, \mathbb{C}\}$.

1. **Evaluation, counit, and injective tensor evaluation** (`TauCeti`):
   Point evaluation `TauCeti.representativeEval`, counit `TauCeti.representativeCounit` at $1$,
   and the canonical tensor evaluation homomorphism
   `TauCeti.representativeTensorEval : 𝓡_𝕜(G) ⊗[𝕜] 𝓡_𝕜(G) →ₐ[𝕜] C(G × G, 𝕜)`, proved injective by
   slicing against dual vector-space coordinates.
2. **Comultiplication, coalgebra, and bialgebra**:
   For any monoid $G$ equipped with a topology, `TauCeti.representativeComul` is the
   unique `𝕜`-algebra homomorphism satisfying $(\mathrm{ev}_{G \times G} \circ \Delta_G)(f)(x, y) =
   f(xy)$, with explicit orthonormal-basis expansion on `ContRepresentation.matrixCoeff`, yielding
   canonical `Coalgebra` and `Bialgebra` instances on `TauCeti.representativeStarSubalgebra 𝕜 G`.
3. **Dual-adjoint contragredient, antipode, and commutative Hopf $*$-algebra**:
   On a group $G$ with continuous inversion, `TauCeti.dualAdjoint` (`\pi^\vee(g) = \pi(g^{-1})^*`)
   witnesses closure of `TauCeti.representativeSubmodule 𝕜 G` under $g \mapsto f(g^{-1})$, defining
   the involutive `⋆`-algebra antipode `TauCeti.representativeAntipode` and the canonical
   `HopfAlgebra 𝕜 (representativeStarSubalgebra 𝕜 G)` instance.
4. **Domain-authentic witnesses**:
   Positive non-constant representative coordinate witness `TauCeti.unitaryGroupFinTwoEntry01` on
   `Matrix.unitaryGroup (Fin 2) ℂ` and negative unbounded witness `TauCeti.intCastContinuousMap` on
   discrete `Multiplicative ℤ`.

## Main declarations

* `TauCeti.representativeEval`, `TauCeti.representativeCounit`,
  `TauCeti.representativeTensorEval`, `TauCeti.representativeTensorEval_injective`:
  point evaluation, counit, and injective tensor evaluation on `representativeStarSubalgebra 𝕜 G`.
* `TauCeti.representativeComul`, `TauCeti.existsUnique_representativeTensorEval_eq_mul`,
  `TauCeti.representativeComul_matrixCoeff`,
  `TauCeti.instCoalgebraRepresentativeStarSubalgebra`,
  `TauCeti.instBialgebraRepresentativeStarSubalgebra`: unique comultiplication, matrix-coefficient
  expansion, coalgebra, and bialgebra instances.
* `TauCeti.dualAdjoint`, `TauCeti.comp_inv_mem_representativeSubmodule`,
  `TauCeti.representativeAntipode`, `TauCeti.representativeAntipode_antipode`,
  `TauCeti.representativeAntipode_matrixCoeff_of_isUnitary`,
  `TauCeti.representativeComul_representativeAntipode`,
  `TauCeti.instHopfAlgebraRepresentativeStarSubalgebra`: dual-adjoint representation, inversion
  closure, involutive antipode, anti-coalgebra law, and commutative Hopf algebra instance.
* `TauCeti.unitaryGroupFinTwoEntry01`, `TauCeti.intCastContinuousMap`: positive and negative
  coordinate witnesses on `Matrix.unitaryGroup (Fin 2) ℂ` and discrete `Multiplicative ℤ`.
-/

public section

open scoped InnerProductSpace Matrix TensorProduct

namespace TauCeti

open _root_.ContRepresentation

section RepresentativeEvaluationAndTensor

variable {𝕜 G : Type*} [RCLike 𝕜] [Monoid G] [TopologicalSpace G]

/-- Point evaluation at `g : G` on `TauCeti.representativeStarSubalgebra 𝕜 G` as a unital
`⋆`-algebra homomorphism into `𝕜`. -/
noncomputable def representativeEval (g : G) :
    representativeStarSubalgebra 𝕜 G →⋆ₐ[𝕜] 𝕜 :=
  (ContinuousMap.evalStarAlgHom 𝕜 𝕜 g).comp (representativeStarSubalgebra 𝕜 G).subtype

/-- Definitional unfolding of `TauCeti.representativeEval`. -/
theorem representativeEval_def (g : G) :
    representativeEval (𝕜 := 𝕜) g =
      (ContinuousMap.evalStarAlgHom 𝕜 𝕜 g).comp (representativeStarSubalgebra 𝕜 G).subtype := (rfl)

/-- Pointwise evaluation formula for `TauCeti.representativeEval`. -/
@[simp, grind =] theorem representativeEval_apply (g : G) (f : representativeStarSubalgebra 𝕜 G) :
    representativeEval g f = (f : C(G, 𝕜)) g := (rfl)

variable (𝕜 G) in
/-- Counit `ε_G : 𝓡_𝕜(G) →⋆ₐ[𝕜] 𝕜` evaluating representative functions at `1 : G`. -/
noncomputable def representativeCounit :
    representativeStarSubalgebra 𝕜 G →⋆ₐ[𝕜] 𝕜 :=
  representativeEval 1

/-- Definitional unfolding of `TauCeti.representativeCounit`. -/
theorem representativeCounit_def :
    representativeCounit 𝕜 G = representativeEval 1 := (rfl)

/-- Pointwise evaluation formula for `TauCeti.representativeCounit` at `1 : G`. -/
@[simp, grind =] theorem representativeCounit_apply (f : representativeStarSubalgebra 𝕜 G) :
    representativeCounit 𝕜 G f = (f : C(G, 𝕜)) 1 := (rfl)

/-- On any bundled continuous matrix coefficient, `representativeCounit` evaluates to `⟪v, w⟫_𝕜`. -/
@[grind =] theorem representativeCounit_matrixCoeff {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace 𝕜 V] [FiniteDimensional 𝕜 V] (π : ContRepresentation 𝕜 G V)
    (hπ : Continuous π) (v w : V) :
    representativeCounit 𝕜 G
      ⟨matrixCoeff π hπ v w,
        (mem_representativeStarSubalgebra_iff).mpr
          (matrixCoeff_mem_representativeSubmodule π hπ v w)⟩ = ⟪v, w⟫_𝕜 := by
  simp

private noncomputable def representativeFstHom :
    representativeStarSubalgebra 𝕜 G →⋆ₐ[𝕜] C(G × G, 𝕜) :=
  (ContinuousMap.compStarAlgHom' 𝕜 𝕜 ⟨Prod.fst, continuous_fst⟩).comp
    (representativeStarSubalgebra 𝕜 G).subtype

private noncomputable def representativeSndHom :
    representativeStarSubalgebra 𝕜 G →⋆ₐ[𝕜] C(G × G, 𝕜) :=
  (ContinuousMap.compStarAlgHom' 𝕜 𝕜 ⟨Prod.snd, continuous_snd⟩).comp
    (representativeStarSubalgebra 𝕜 G).subtype

variable (𝕜 G) in
/-- Canonical `𝕜`-algebra tensor evaluation homomorphism `𝓡_𝕜(G) ⊗[𝕜] 𝓡_𝕜(G) →ₐ[𝕜] C(G × G, 𝕜)`
sending `f ⊗ₜ h` to `(x, y) ↦ f x * h y`. -/
noncomputable def representativeTensorEval :
    representativeStarSubalgebra 𝕜 G ⊗[𝕜] representativeStarSubalgebra 𝕜 G →ₐ[𝕜]
      C(G × G, 𝕜) :=
  Algebra.TensorProduct.lift representativeFstHom.toAlgHom representativeSndHom.toAlgHom
    fun _ _ ↦ Commute.all _ _

/-- Evaluation of `representativeTensorEval` on a pure tensor `f ⊗ₜ[𝕜] h`. -/
@[simp, grind =]
theorem representativeTensorEval_tmul (f h : representativeStarSubalgebra 𝕜 G) (x y : G) :
    representativeTensorEval 𝕜 G (f ⊗ₜ[𝕜] h) (x, y) =
      (f : C(G, 𝕜)) x * (h : C(G, 𝕜)) y := by
  simp [representativeTensorEval, representativeFstHom, representativeSndHom]

/-- `representativeTensorEval` commutes with the pointwise `star` involution. -/
theorem representativeTensorEval_star
    (z : representativeStarSubalgebra 𝕜 G ⊗[𝕜] representativeStarSubalgebra 𝕜 G) :
    representativeTensorEval 𝕜 G (star z) = star (representativeTensorEval 𝕜 G z) :=
  TensorProduct.inductionOn
    (motive := fun w ↦ representativeTensorEval 𝕜 G (star w) =
      star (representativeTensorEval 𝕜 G w)) z
    (fun _ _ ↦ by ext ⟨_, _⟩; simp) (fun _ _ hu hv ↦ by simp [hu, hv])

private noncomputable def representativeTensorEvalLeft (x : G) :
    representativeStarSubalgebra 𝕜 G ⊗[𝕜] representativeStarSubalgebra 𝕜 G →ₗ[𝕜]
      representativeStarSubalgebra 𝕜 G :=
  (TensorProduct.lid 𝕜 (representativeStarSubalgebra 𝕜 G)).toLinearMap ∘ₗ
    LinearMap.rTensor (representativeStarSubalgebra 𝕜 G) (representativeEval x).toLinearMap

private lemma coe_representativeTensorEvalLeft_apply
    (z : representativeStarSubalgebra 𝕜 G ⊗[𝕜] representativeStarSubalgebra 𝕜 G) (x y : G) :
    (representativeTensorEvalLeft x z : C(G, 𝕜)) y = representativeTensorEval 𝕜 G z (x, y) :=
  TensorProduct.inductionOn
    (motive := fun w ↦ (representativeTensorEvalLeft x w : C(G, 𝕜)) y =
      representativeTensorEval 𝕜 G w (x, y)) z
    (fun _ _ ↦ by simp [representativeTensorEvalLeft]) (fun _ _ hu hv ↦ by simp [hu, hv])

private noncomputable def representativeSliceRight
    (φ : representativeStarSubalgebra 𝕜 G →ₗ[𝕜] 𝕜) :
    representativeStarSubalgebra 𝕜 G ⊗[𝕜] representativeStarSubalgebra 𝕜 G →ₗ[𝕜]
      representativeStarSubalgebra 𝕜 G :=
  (TensorProduct.rid 𝕜 (representativeStarSubalgebra 𝕜 G)).toLinearMap ∘ₗ
    LinearMap.lTensor (representativeStarSubalgebra 𝕜 G) φ

private lemma coe_representativeSliceRight_apply
    (φ : representativeStarSubalgebra 𝕜 G →ₗ[𝕜] 𝕜)
    (z : representativeStarSubalgebra 𝕜 G ⊗[𝕜] representativeStarSubalgebra 𝕜 G) (x : G) :
    (representativeSliceRight φ z : C(G, 𝕜)) x = φ (representativeTensorEvalLeft x z) :=
  TensorProduct.inductionOn
    (motive := fun w ↦ (representativeSliceRight φ w : C(G, 𝕜)) x =
      φ (representativeTensorEvalLeft x w)) z
    (fun _ _ ↦ by simp [representativeSliceRight, representativeTensorEvalLeft, mul_comm])
    (fun _ _ hu hv ↦ by simp [hu, hv])

/-- The tensor evaluation homomorphism `TauCeti.representativeTensorEval` is injective. -/
theorem representativeTensorEval_injective :
    Function.Injective (representativeTensorEval 𝕜 G) := by
  intro z₁ z₂ hz
  have h_left : ∀ x : G, representativeTensorEvalLeft x z₁ = representativeTensorEvalLeft x z₂ :=
    fun x ↦ by ext y; rw [coe_representativeTensorEvalLeft_apply,
      coe_representativeTensorEvalLeft_apply, hz]
  have h_slice : ∀ φ : representativeStarSubalgebra 𝕜 G →ₗ[𝕜] 𝕜,
      representativeSliceRight φ z₁ = representativeSliceRight φ z₂ :=
    fun φ ↦ by ext x; rw [coe_representativeSliceRight_apply,
      coe_representativeSliceRight_apply, h_left x]
  let b := Module.Basis.ofVectorSpace 𝕜 (representativeStarSubalgebra 𝕜 G)
  apply (b.tensorProduct b).repr.injective
  ext ⟨i, j⟩
  have h_coord : ∀ w : representativeStarSubalgebra 𝕜 G ⊗[𝕜] representativeStarSubalgebra 𝕜 G,
      (b.tensorProduct b).repr w (i, j) = b.coord i (representativeSliceRight (b.coord j) w) :=
    fun w ↦ TensorProduct.inductionOn
      (motive := fun w ↦ (b.tensorProduct b).repr w (i, j) =
        b.coord i (representativeSliceRight (b.coord j) w)) w
      (fun _ _ ↦ by simp [representativeSliceRight, mul_comm])
      (fun _ _ hu hv ↦ by rw [LinearEquiv.map_add, Finsupp.add_apply, map_add, map_add, hu, hv])
  rw [h_coord z₁, h_coord z₂, h_slice]

end RepresentativeEvaluationAndTensor

section RepresentativeComulAndBialgebra

variable {𝕜 G : Type*} [RCLike 𝕜] [Monoid G] [TopologicalSpace G]

private lemma exists_representativeTensorEval_eq_mul (f : representativeStarSubalgebra 𝕜 G) :
    ∃ z : representativeStarSubalgebra 𝕜 G ⊗[𝕜] representativeStarSubalgebra 𝕜 G,
      ∀ x y : G, representativeTensorEval 𝕜 G z (x, y) = (f : C(G, 𝕜)) (x * y) := by
  have hf : (f : C(G, 𝕜)) ∈ representativeSubmodule 𝕜 G :=
    (mem_representativeStarSubalgebra_iff).mp f.2
  rw [representativeSubmodule_eq_span] at hf
  refine Submodule.span_induction (p := fun (g : C(G, 𝕜)) _ ↦
      ∃ z : representativeStarSubalgebra 𝕜 G ⊗[𝕜] representativeStarSubalgebra 𝕜 G,
        ∀ x y : G, representativeTensorEval 𝕜 G z (x, y) = g (x * y))
    ?_ ⟨0, fun _ _ ↦ by simp⟩ ?_ ?_ hf
  · intro g hg
    rw [Set.mem_ofPred_eq, isRepresentative_iff] at hg
    obtain ⟨n, π, hπ, v, w, rfl⟩ := hg
    let e := EuclideanSpace.basisFun (Fin n) 𝕜
    refine ⟨∑ i : Fin n,
      ⟨matrixCoeff π hπ (e i) w,
        (mem_representativeStarSubalgebra_iff).mpr
          (matrixCoeff_mem_representativeSubmodule π hπ (e i) w)⟩ ⊗ₜ[𝕜]
      ⟨matrixCoeff π hπ v (e i),
        (mem_representativeStarSubalgebra_iff).mpr
          (matrixCoeff_mem_representativeSubmodule π hπ v (e i))⟩, fun x y ↦ ?_⟩
    rw [map_sum, ContinuousMap.coe_sum, Finset.sum_apply,
      matrixCoeff_apply_mul_eq_sum π hπ e v w x y]
    exact Finset.sum_congr rfl fun i _ ↦ by simp
  · rintro g₁ g₂ _ _ ⟨z₁, hz₁⟩ ⟨z₂, hz₂⟩
    exact ⟨z₁ + z₂, fun x y ↦ by
      rw [map_add, ContinuousMap.add_apply, hz₁ x y, hz₂ x y, ContinuousMap.add_apply]⟩
  · rintro c g _ ⟨z, hz⟩
    exact ⟨c • z, fun x y ↦ by
      rw [AlgHom.map_smul_of_tower, ContinuousMap.smul_apply, hz x y, ContinuousMap.smul_apply]⟩

variable (𝕜 G) in
/-- Unique comultiplication `Δ_G : 𝓡_𝕜(G) →ₐ[𝕜] 𝓡_𝕜(G) ⊗[𝕜] 𝓡_𝕜(G)` characterized by
`representativeTensorEval 𝕜 G (representativeComul 𝕜 G f) (x, y) = f (x * y)`. -/
noncomputable def representativeComul :
    representativeStarSubalgebra 𝕜 G →ₐ[𝕜]
      representativeStarSubalgebra 𝕜 G ⊗[𝕜] representativeStarSubalgebra 𝕜 G where
  toFun f := (exists_representativeTensorEval_eq_mul f).choose
  map_one' := representativeTensorEval_injective <| by
    have h1 : representativeTensorEval 𝕜 G 1 = 1 := (representativeTensorEval 𝕜 G).map_one
    ext ⟨x, y⟩; rw [(exists_representativeTensorEval_eq_mul 1).choose_spec x y, h1]; rfl
  map_mul' f h := representativeTensorEval_injective <| by
    ext ⟨x, y⟩
    rw [map_mul, ContinuousMap.mul_apply,
      (exists_representativeTensorEval_eq_mul (f * h)).choose_spec x y,
      (exists_representativeTensorEval_eq_mul f).choose_spec x y,
      (exists_representativeTensorEval_eq_mul h).choose_spec x y]; rfl
  map_zero' := representativeTensorEval_injective <| by
    ext ⟨x, y⟩; rw [(exists_representativeTensorEval_eq_mul 0).choose_spec x y, map_zero]; rfl
  map_add' f h := representativeTensorEval_injective <| by
    ext ⟨x, y⟩
    rw [map_add, ContinuousMap.add_apply,
      (exists_representativeTensorEval_eq_mul (f + h)).choose_spec x y,
      (exists_representativeTensorEval_eq_mul f).choose_spec x y,
      (exists_representativeTensorEval_eq_mul h).choose_spec x y]; rfl
  commutes' c := representativeTensorEval_injective <| by
    have h1 : representativeTensorEval 𝕜 G 1 = 1 := (representativeTensorEval 𝕜 G).map_one
    ext ⟨x, y⟩
    rw [(exists_representativeTensorEval_eq_mul
      (algebraMap 𝕜 (representativeStarSubalgebra 𝕜 G) c)).choose_spec x y,
      Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one,
      AlgHom.map_smul_of_tower, h1]; rfl

/-- Defining property of `representativeComul`: tensor evaluation at `(x, y)` gives `f (x * y)`. -/
@[simp, grind =]
theorem representativeTensorEval_representativeComul (f : representativeStarSubalgebra 𝕜 G)
    (x y : G) :
    representativeTensorEval 𝕜 G (representativeComul 𝕜 G f) (x, y) =
      (f : C(G, 𝕜)) (x * y) :=
  (exists_representativeTensorEval_eq_mul f).choose_spec x y

/-- Existence and uniqueness of the comultiplication tensor for each representative function. -/
theorem existsUnique_representativeTensorEval_eq_mul (f : representativeStarSubalgebra 𝕜 G) :
    ∃! z : representativeStarSubalgebra 𝕜 G ⊗[𝕜] representativeStarSubalgebra 𝕜 G,
      ∀ x y : G, representativeTensorEval 𝕜 G z (x, y) = (f : C(G, 𝕜)) (x * y) := by
  refine ⟨representativeComul 𝕜 G f, representativeTensorEval_representativeComul f,
    fun z hz ↦ representativeTensorEval_injective ?_⟩
  ext ⟨x, y⟩; rw [hz x y, representativeTensorEval_representativeComul]

/-- Any tensor whose image under `representativeTensorEval` equals `(x, y) ↦ f (x * y)` equals
`representativeComul 𝕜 G f`. -/
theorem representativeComul_eq_of_tensorEval_eq {f : representativeStarSubalgebra 𝕜 G}
    {z : representativeStarSubalgebra 𝕜 G ⊗[𝕜] representativeStarSubalgebra 𝕜 G}
    (hz : ∀ x y : G, representativeTensorEval 𝕜 G z (x, y) = (f : C(G, 𝕜)) (x * y)) :
    representativeComul 𝕜 G f = z :=
  (existsUnique_representativeTensorEval_eq_mul f).unique
    (representativeTensorEval_representativeComul f) hz

/-- Uniqueness of `representativeComul` as a `𝕜`-algebra homomorphism. -/
theorem representativeComul_unique
    (Δ' : representativeStarSubalgebra 𝕜 G →ₐ[𝕜]
      representativeStarSubalgebra 𝕜 G ⊗[𝕜] representativeStarSubalgebra 𝕜 G)
    (hΔ' : ∀ (f : representativeStarSubalgebra 𝕜 G) (x y : G),
      representativeTensorEval 𝕜 G (Δ' f) (x, y) = (f : C(G, 𝕜)) (x * y)) :
    Δ' = representativeComul 𝕜 G := by
  ext f; exact (representativeComul_eq_of_tensorEval_eq (hΔ' f)).symm

/-- `representativeComul` commutes with the `star` involution. -/
@[simp, grind =] theorem representativeComul_star (f : representativeStarSubalgebra 𝕜 G) :
    representativeComul 𝕜 G (star f) = star (representativeComul 𝕜 G f) :=
  representativeComul_eq_of_tensorEval_eq fun x y ↦ by
    rw [representativeTensorEval_star, ContinuousMap.star_apply,
      representativeTensorEval_representativeComul]; rfl

/-- Explicit orthonormal-basis expansion of `representativeComul` on any matrix coefficient
`ContRepresentation.matrixCoeff π hπ v w`: `Δ_G(c^π_{v, w}) = ∑ i, c^π_{e_i, w} ⊗ₜ c^π_{v, e_i}`. -/
theorem representativeComul_matrixCoeff {V ι : Type*} [Fintype ι] [NormedAddCommGroup V]
    [InnerProductSpace 𝕜 V] [FiniteDimensional 𝕜 V] (π : ContRepresentation 𝕜 G V)
    (hπ : Continuous π) (e : OrthonormalBasis ι 𝕜 V) (v w : V) :
    representativeComul 𝕜 G ⟨matrixCoeff π hπ v w,
      (mem_representativeStarSubalgebra_iff).mpr
        (matrixCoeff_mem_representativeSubmodule π hπ v w)⟩ =
    ∑ i : ι,
      ⟨matrixCoeff π hπ (e i) w, (mem_representativeStarSubalgebra_iff).mpr
        (matrixCoeff_mem_representativeSubmodule π hπ (e i) w)⟩ ⊗ₜ[𝕜]
      ⟨matrixCoeff π hπ v (e i), (mem_representativeStarSubalgebra_iff).mpr
        (matrixCoeff_mem_representativeSubmodule π hπ v (e i))⟩ := by
  refine representativeComul_eq_of_tensorEval_eq fun x y ↦ ?_
  rw [map_sum, ContinuousMap.coe_sum, Finset.sum_apply,
    matrixCoeff_apply_mul_eq_sum π hπ e v w x y]
  exact Finset.sum_congr rfl fun i _ ↦ by simp

/-- Left counit identity `(ε_G ⊗ id) ∘ Δ_G = id` on `representativeStarSubalgebra 𝕜 G`. -/
theorem lid_rTensor_representativeCounit_comul (f : representativeStarSubalgebra 𝕜 G) :
    TensorProduct.lid 𝕜 (representativeStarSubalgebra 𝕜 G)
      (LinearMap.rTensor (representativeStarSubalgebra 𝕜 G)
        (representativeCounit 𝕜 G).toLinearMap (representativeComul 𝕜 G f)) = f := by
  change representativeTensorEvalLeft 1 (representativeComul 𝕜 G f) = f
  ext y
  rw [coe_representativeTensorEvalLeft_apply, representativeTensorEval_representativeComul,
    one_mul]

/-- Right counit identity `(id ⊗ ε_G) ∘ Δ_G = id` on `representativeStarSubalgebra 𝕜 G`. -/
theorem rid_lTensor_representativeCounit_comul (f : representativeStarSubalgebra 𝕜 G) :
    TensorProduct.rid 𝕜 (representativeStarSubalgebra 𝕜 G)
      (LinearMap.lTensor (representativeStarSubalgebra 𝕜 G)
        (representativeCounit 𝕜 G).toLinearMap (representativeComul 𝕜 G f)) = f := by
  change representativeSliceRight (representativeCounit 𝕜 G).toLinearMap
    (representativeComul 𝕜 G f) = f
  ext x
  rw [coe_representativeSliceRight_apply]
  change (representativeTensorEvalLeft x (representativeComul 𝕜 G f) : C(G, 𝕜)) 1 = _
  rw [coe_representativeTensorEvalLeft_apply, representativeTensorEval_representativeComul,
    mul_one]

/-- Coassociativity `(id ⊗ Δ_G) ∘ Δ_G = α ∘ (Δ_G ⊗ id) ∘ Δ_G` on
`representativeStarSubalgebra 𝕜 G`. -/
theorem lTensor_representativeComul_eq_assoc_rTensor (f : representativeStarSubalgebra 𝕜 G) :
    LinearMap.lTensor (representativeStarSubalgebra 𝕜 G)
      (representativeComul 𝕜 G).toLinearMap (representativeComul 𝕜 G f) =
    TensorProduct.assoc 𝕜 (representativeStarSubalgebra 𝕜 G)
      (representativeStarSubalgebra 𝕜 G) (representativeStarSubalgebra 𝕜 G)
      (LinearMap.rTensor (representativeStarSubalgebra 𝕜 G)
        (representativeComul 𝕜 G).toLinearMap (representativeComul 𝕜 G f)) := by
  let Δ := (representativeComul 𝕜 G).toLinearMap
  let L₁ := LinearMap.lTensor (representativeStarSubalgebra 𝕜 G) Δ ∘ₗ Δ
  let L₂ := (TensorProduct.assoc 𝕜 (representativeStarSubalgebra 𝕜 G)
    (representativeStarSubalgebra 𝕜 G) (representativeStarSubalgebra 𝕜 G)).toLinearMap ∘ₗ
    LinearMap.rTensor (representativeStarSubalgebra 𝕜 G) Δ ∘ₗ Δ
  change L₁ f = L₂ f
  have hle : representativeSubmodule 𝕜 G ≤
      (LinearMap.eqLocus L₁ L₂).map (representativeStarSubalgebra 𝕜 G).toSubmodule.subtype := by
    rw [representativeSubmodule_eq_span, Submodule.span_le]
    intro g hg
    rw [Set.mem_ofPred_eq, isRepresentative_iff] at hg
    obtain ⟨n, π, hπ, v, w, rfl⟩ := hg
    let e := EuclideanSpace.basisFun (Fin n) 𝕜
    let fg : representativeStarSubalgebra 𝕜 G := ⟨matrixCoeff π hπ v w,
      (mem_representativeStarSubalgebra_iff).mpr (matrixCoeff_mem_representativeSubmodule π hπ v w)⟩
    refine ⟨fg, ?_, rfl⟩
    change LinearMap.lTensor _ Δ (representativeComul 𝕜 G fg) =
      (TensorProduct.assoc 𝕜 (representativeStarSubalgebra 𝕜 G)
        (representativeStarSubalgebra 𝕜 G) (representativeStarSubalgebra 𝕜 G)).toLinearMap
        (LinearMap.rTensor _ Δ (representativeComul 𝕜 G fg))
    dsimp only [fg, Δ]
    simp only [representativeComul_matrixCoeff π hπ e, map_sum,
      LinearMap.lTensor_tmul, LinearMap.rTensor_tmul, AlgHom.toLinearMap_apply,
      LinearEquiv.coe_coe,
      _root_.TensorProduct.tmul_sum, _root_.TensorProduct.sum_tmul, TensorProduct.assoc_tmul]
    exact Finset.sum_comm
  obtain ⟨f', hf', heq⟩ := hle ((mem_representativeStarSubalgebra_iff).mp f.2)
  exact Subtype.ext heq ▸ hf'

/-- Canonical `𝕜`-coalgebra structure on `TauCeti.representativeStarSubalgebra 𝕜 G`. -/
noncomputable instance instCoalgebraRepresentativeStarSubalgebra :
    Coalgebra 𝕜 (representativeStarSubalgebra 𝕜 G) where
  comul := (representativeComul 𝕜 G).toLinearMap
  counit := (representativeCounit 𝕜 G).toLinearMap
  coassoc := LinearMap.ext fun f ↦ (lTensor_representativeComul_eq_assoc_rTensor f).symm
  rTensor_counit_comp_comul := LinearMap.ext fun f ↦
    (TensorProduct.lid 𝕜 (representativeStarSubalgebra 𝕜 G)).injective
      (by simpa using lid_rTensor_representativeCounit_comul f)
  lTensor_counit_comp_comul := LinearMap.ext fun f ↦
    (TensorProduct.rid 𝕜 (representativeStarSubalgebra 𝕜 G)).injective
      (by simpa using rid_lTensor_representativeCounit_comul f)

/-- The coalgebra comultiplication on `representativeStarSubalgebra 𝕜 G` is
`representativeComul`. -/
@[simp, grind =] theorem coalgebra_comul_eq_representativeComul :
    Coalgebra.comul (R := 𝕜) (A := representativeStarSubalgebra 𝕜 G) =
      (representativeComul 𝕜 G).toLinearMap := (rfl)

/-- Pointwise evaluation of `Coalgebra.comul` on `representativeStarSubalgebra 𝕜 G`. -/
@[grind =] theorem coalgebra_comul_apply_representativeStarSubalgebra
    (f : representativeStarSubalgebra 𝕜 G) :
    Coalgebra.comul (R := 𝕜) f = representativeComul 𝕜 G f := (rfl)

/-- The coalgebra counit on `representativeStarSubalgebra 𝕜 G` is `representativeCounit`. -/
@[simp, grind =] theorem coalgebra_counit_eq_representativeCounit :
    Coalgebra.counit (R := 𝕜) (A := representativeStarSubalgebra 𝕜 G) =
      (representativeCounit 𝕜 G).toLinearMap := (rfl)

/-- Pointwise evaluation of `Coalgebra.counit` on `representativeStarSubalgebra 𝕜 G`. -/
@[grind =] theorem coalgebra_counit_apply_representativeStarSubalgebra
    (f : representativeStarSubalgebra 𝕜 G) :
    Coalgebra.counit (R := 𝕜) f = representativeCounit 𝕜 G f := (rfl)

/-- Canonical `𝕜`-bialgebra structure on `TauCeti.representativeStarSubalgebra 𝕜 G`. -/
noncomputable instance instBialgebraRepresentativeStarSubalgebra :
    Bialgebra 𝕜 (representativeStarSubalgebra 𝕜 G) where
  counit_one := map_one (representativeCounit 𝕜 G)
  mul_compr₂_counit := LinearMap.ext₂ fun f h ↦ map_mul (representativeCounit 𝕜 G) f h
  comul_one := (representativeComul 𝕜 G).map_one
  mul_compr₂_comul := LinearMap.ext₂ fun f h ↦ (representativeComul 𝕜 G).map_mul f h

end RepresentativeComulAndBialgebra

section RepresentativeAntipodeAndHopfAlgebra

section DualAdjointAlgebraic

variable {𝕜 G V : Type*} [RCLike 𝕜] [Group G] [NormedAddCommGroup V] [InnerProductSpace 𝕜 V]
  [FiniteDimensional 𝕜 V]

/-- Dual-adjoint contragredient representation `π^\vee(g) := (π g⁻¹).adjoint` of a group `G` on a
finite-dimensional inner product space `V` over `𝕜`. -/
noncomputable def dualAdjoint (π : ContRepresentation 𝕜 G V) : ContRepresentation 𝕜 G V :=
  have : CompleteSpace V := FiniteDimensional.completeSpace 𝕜 V
  .ofMonoidHom
    { toFun g := ContinuousLinearMap.adjoint (π g⁻¹)
      map_one' := by
        rw [inv_one, map_one, ContinuousLinearMap.one_def, ContinuousLinearMap.adjoint_id]
      map_mul' g h := by
        rw [mul_inv_rev, map_mul]
        exact ContinuousLinearMap.adjoint_comp (π h⁻¹) (π g⁻¹) }

/-- Definitional unfolding of `TauCeti.dualAdjoint`. -/
theorem dualAdjoint_def (π : ContRepresentation 𝕜 G V) (g : G) :
    have : CompleteSpace V := FiniteDimensional.completeSpace 𝕜 V
    dualAdjoint π g = ContinuousLinearMap.adjoint (π g⁻¹) := (rfl)

/-- Adjoint inner-product identity `⟪v, dualAdjoint π g w⟫_𝕜 = ⟪π g⁻¹ v, w⟫_𝕜`. -/
@[simp, grind =] theorem inner_dualAdjoint_right (π : ContRepresentation 𝕜 G V) (g : G) (v w : V) :
    ⟪v, dualAdjoint π g w⟫_𝕜 = ⟪π g⁻¹ v, w⟫_𝕜 := by
  have : CompleteSpace V := FiniteDimensional.completeSpace 𝕜 V
  have hadj : dualAdjoint π g = ContinuousLinearMap.adjoint (π g⁻¹) := (rfl)
  rw [hadj, ContinuousLinearMap.adjoint_inner_right]

end DualAdjointAlgebraic

variable {𝕜 G : Type*} [RCLike 𝕜] [Group G] [TopologicalSpace G]

/-- Whenever `G` has continuous inversion and `π` is norm-continuous on a finite-dimensional
inner product space `V`, `dualAdjoint π` is norm-continuous. -/
theorem continuous_dualAdjoint [ContinuousInv G] {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace 𝕜 V] [FiniteDimensional 𝕜 V] {π : ContRepresentation 𝕜 G V}
    (hπ : Continuous π) : Continuous (dualAdjoint π) := by
  have : CompleteSpace V := FiniteDimensional.completeSpace 𝕜 V
  have heq : ⇑(dualAdjoint π) = fun g ↦ ContinuousLinearMap.adjoint (π g⁻¹) := (rfl)
  rw [heq]
  exact (ContinuousLinearMap.adjoint : (V →L[𝕜] V) ≃ₗᵢ⋆[𝕜] (V →L[𝕜] V)).continuous.comp
    (hπ.comp continuous_inv)

/-- Precomposing any representative function with group inversion yields a representative
function (via the conjugate of `dualAdjoint`). -/
theorem IsRepresentative.comp_inv [ContinuousInv G] {f : C(G, 𝕜)} (hf : IsRepresentative f) :
    IsRepresentative (f.comp ⟨Inv.inv, continuous_inv⟩) := by
  rw [isRepresentative_iff] at hf
  obtain ⟨n, π, hπ, v, w, rfl⟩ := hf
  have heq : (matrixCoeff π hπ v w).comp ⟨Inv.inv, continuous_inv⟩ =
      Star.star (matrixCoeff (dualAdjoint π) (continuous_dualAdjoint hπ) w v) := by
    ext g
    change matrixCoeff π hπ v w g⁻¹ =
      (starRingEnd 𝕜) (matrixCoeff (dualAdjoint π) (continuous_dualAdjoint hπ) w v g)
    rw [matrixCoeff_apply, matrixCoeff_apply, ← inner_dualAdjoint_right, inner_conj_symm]
  rw [heq]
  exact IsRepresentative.star
    (isRepresentative_matrixCoeff (dualAdjoint π) (continuous_dualAdjoint hπ) w v)

/-- Closure of `TauCeti.representativeSubmodule 𝕜 G` under group inversion `g ↦ f g⁻¹`. -/
theorem comp_inv_mem_representativeSubmodule [ContinuousInv G] {f : C(G, 𝕜)}
    (hf : f ∈ representativeSubmodule 𝕜 G) :
    f.comp ⟨Inv.inv, continuous_inv⟩ ∈ representativeSubmodule 𝕜 G := by
  rw [representativeSubmodule_eq_span] at hf
  refine Submodule.span_induction (p := fun (g : C(G, 𝕜)) _ ↦
      g.comp ⟨Inv.inv, continuous_inv⟩ ∈ representativeSubmodule 𝕜 G)
    (fun _ hg ↦ mem_representativeSubmodule_of_isRepresentative (IsRepresentative.comp_inv hg))
    (by simp)
    (fun g₁ g₂ _ _ hg₁ hg₂ ↦ by
      change g₁.comp ⟨Inv.inv, continuous_inv⟩ + g₂.comp ⟨Inv.inv, continuous_inv⟩ ∈ _
      exact add_mem hg₁ hg₂)
    (fun c g _ hg ↦ by
      change c • g.comp ⟨Inv.inv, continuous_inv⟩ ∈ _
      exact Submodule.smul_mem _ c hg) hf

variable (𝕜 G) in
/-- Involutive `⋆`-algebra antipode `S_G : 𝓡_𝕜(G) →⋆ₐ[𝕜] 𝓡_𝕜(G)` given by `S_G(f)(g) = f(g⁻¹)`. -/
noncomputable def representativeAntipode [ContinuousInv G] :
    representativeStarSubalgebra 𝕜 G →⋆ₐ[𝕜] representativeStarSubalgebra 𝕜 G where
  toFun f := ⟨(f : C(G, 𝕜)).comp ⟨Inv.inv, continuous_inv⟩,
    (mem_representativeStarSubalgebra_iff).mpr
      (comp_inv_mem_representativeSubmodule ((mem_representativeStarSubalgebra_iff).mp f.2))⟩
  map_one' := by ext; rfl
  map_mul' _ _ := by ext; rfl
  map_zero' := by ext; rfl
  map_add' _ _ := by ext; rfl
  commutes' _ := by ext; rfl
  map_star' _ := by ext; rfl

/-- Definitional unfolding of `TauCeti.representativeAntipode`. -/
theorem representativeAntipode_def [ContinuousInv G] (f : representativeStarSubalgebra 𝕜 G) :
    (representativeAntipode 𝕜 G f : C(G, 𝕜)) = (f : C(G, 𝕜)).comp ⟨Inv.inv, continuous_inv⟩ := (rfl)

/-- Pointwise evaluation of `representativeAntipode 𝕜 G f` at `g : G`. -/
@[simp, grind =] theorem coe_representativeAntipode_apply [ContinuousInv G]
    (f : representativeStarSubalgebra 𝕜 G) (g : G) :
    (representativeAntipode 𝕜 G f : C(G, 𝕜)) g = (f : C(G, 𝕜)) g⁻¹ := (rfl)

/-- `representativeAntipode` is an involution: `S_G (S_G f) = f`. -/
@[simp, grind =] theorem representativeAntipode_antipode [ContinuousInv G]
    (f : representativeStarSubalgebra 𝕜 G) :
    representativeAntipode 𝕜 G (representativeAntipode 𝕜 G f) = f := by
  ext g; simp

/-- On a unitary matrix coefficient `c^π_{v, w}`, `representativeAntipode` produces
`star c^π_{w, v}`. -/
@[simp, grind =]
theorem representativeAntipode_matrixCoeff_of_isUnitary [ContinuousInv G] {V : Type*}
    [NormedAddCommGroup V] [InnerProductSpace 𝕜 V] [FiniteDimensional 𝕜 V]
    (π : ContRepresentation 𝕜 G V) (hπ : Continuous π) (hunit : π.IsUnitary) (v w : V) :
    representativeAntipode 𝕜 G
      ⟨matrixCoeff π hπ v w,
        (mem_representativeStarSubalgebra_iff).mpr
          (matrixCoeff_mem_representativeSubmodule π hπ v w)⟩ =
    star ⟨matrixCoeff π hπ w v,
      (mem_representativeStarSubalgebra_iff).mpr
        (matrixCoeff_mem_representativeSubmodule π hπ w v)⟩ := by
  ext g
  simpa [RCLike.star_def] using matrixCoeff_apply_inv hπ hunit v w g

private lemma representativeTensorEval_map_apply
    (F₁ F₂ : representativeStarSubalgebra 𝕜 G →ₗ[𝕜] representativeStarSubalgebra 𝕜 G)
    (p₁ p₂ : G → G)
    (hF₁ : ∀ (f : representativeStarSubalgebra 𝕜 G) (x : G),
      (F₁ f : C(G, 𝕜)) x = (f : C(G, 𝕜)) (p₁ x))
    (hF₂ : ∀ (f : representativeStarSubalgebra 𝕜 G) (y : G),
      (F₂ f : C(G, 𝕜)) y = (f : C(G, 𝕜)) (p₂ y))
    (z : representativeStarSubalgebra 𝕜 G ⊗[𝕜] representativeStarSubalgebra 𝕜 G) (x y : G) :
    representativeTensorEval 𝕜 G (TensorProduct.map F₁ F₂ z) (x, y) =
      representativeTensorEval 𝕜 G z (p₁ x, p₂ y) :=
  TensorProduct.inductionOn
    (motive := fun w ↦ representativeTensorEval 𝕜 G (TensorProduct.map F₁ F₂ w) (x, y) =
      representativeTensorEval 𝕜 G w (p₁ x, p₂ y)) z
    (fun f h ↦ by simp [hF₁, hF₂]) (fun _ _ hu hv ↦ by simp [hu, hv])

/-- Anti-coalgebra identity for `representativeAntipode`: `Δ_G ∘ S_G = τ ∘ (S_G ⊗ S_G) ∘ Δ_G`. -/
theorem representativeComul_representativeAntipode [ContinuousInv G]
    (f : representativeStarSubalgebra 𝕜 G) :
    representativeComul 𝕜 G (representativeAntipode 𝕜 G f) =
      TensorProduct.comm 𝕜 (representativeStarSubalgebra 𝕜 G)
        (representativeStarSubalgebra 𝕜 G)
        (TensorProduct.map (representativeAntipode 𝕜 G).toLinearMap
          (representativeAntipode 𝕜 G).toLinearMap (representativeComul 𝕜 G f)) := by
  have hcomm : ∀ (z : representativeStarSubalgebra 𝕜 G ⊗[𝕜] representativeStarSubalgebra 𝕜 G)
      (x y : G),
      representativeTensorEval 𝕜 G
        (TensorProduct.comm 𝕜 (representativeStarSubalgebra 𝕜 G)
          (representativeStarSubalgebra 𝕜 G) z) (x, y) =
      representativeTensorEval 𝕜 G z (y, x) :=
    fun z x y ↦ TensorProduct.inductionOn
      (motive := fun w ↦ representativeTensorEval 𝕜 G (TensorProduct.comm 𝕜 _ _ w) (x, y) =
        representativeTensorEval 𝕜 G w (y, x)) z
      (fun _ _ ↦ by simp [mul_comm]) (fun _ _ hu hv ↦ by simp [hu, hv])
  apply representativeTensorEval_injective
  ext ⟨x, y⟩
  rw [representativeTensorEval_representativeComul, coe_representativeAntipode_apply,
    mul_inv_rev, hcomm, representativeTensorEval_map_apply _ _ Inv.inv Inv.inv
      (fun _ _ ↦ rfl) (fun _ _ ↦ rfl), representativeTensorEval_representativeComul]

private lemma coe_mul_representativeStarSubalgebra_eq_diag
    (z : representativeStarSubalgebra 𝕜 G ⊗[𝕜] representativeStarSubalgebra 𝕜 G) (g : G) :
    (LinearMap.mul' 𝕜 (representativeStarSubalgebra 𝕜 G) z : C(G, 𝕜)) g =
      representativeTensorEval 𝕜 G z (g, g) :=
  TensorProduct.inductionOn
    (motive := fun w ↦
      (LinearMap.mul' 𝕜 (representativeStarSubalgebra 𝕜 G) w : C(G, 𝕜)) g =
        representativeTensorEval 𝕜 G w (g, g)) z
    (fun _ _ ↦ by simp) (fun _ _ hu hv ↦ by simp [hu, hv])

/-- Left Hopf antipode cancellation identity: `μ((S_G ⊗ id)(Δ_G f)) = algebraMap 𝕜 _ (ε_G f)`. -/
theorem mul_representativeAntipode_rTensor_comul [ContinuousInv G]
    (f : representativeStarSubalgebra 𝕜 G) :
    LinearMap.mul' 𝕜 (representativeStarSubalgebra 𝕜 G)
      (LinearMap.rTensor (representativeStarSubalgebra 𝕜 G)
        (representativeAntipode 𝕜 G).toLinearMap (representativeComul 𝕜 G f)) =
    algebraMap 𝕜 (representativeStarSubalgebra 𝕜 G) (representativeCounit 𝕜 G f) := by
  ext g
  rw [coe_mul_representativeStarSubalgebra_eq_diag, LinearMap.rTensor,
    representativeTensorEval_map_apply _ _ Inv.inv id (fun _ _ ↦ rfl) (fun _ _ ↦ rfl), id,
    representativeTensorEval_representativeComul, inv_mul_cancel]
  simp [Algebra.algebraMap_eq_smul_one]

/-- Right Hopf antipode cancellation identity: `μ((id ⊗ S_G)(Δ_G f)) = algebraMap 𝕜 _ (ε_G f)`. -/
theorem mul_representativeAntipode_lTensor_comul [ContinuousInv G]
    (f : representativeStarSubalgebra 𝕜 G) :
    LinearMap.mul' 𝕜 (representativeStarSubalgebra 𝕜 G)
      (LinearMap.lTensor (representativeStarSubalgebra 𝕜 G)
        (representativeAntipode 𝕜 G).toLinearMap (representativeComul 𝕜 G f)) =
    algebraMap 𝕜 (representativeStarSubalgebra 𝕜 G) (representativeCounit 𝕜 G f) := by
  ext g
  rw [coe_mul_representativeStarSubalgebra_eq_diag, LinearMap.lTensor,
    representativeTensorEval_map_apply _ _ id Inv.inv (fun _ _ ↦ rfl) (fun _ _ ↦ rfl), id,
    representativeTensorEval_representativeComul, mul_inv_cancel]
  simp [Algebra.algebraMap_eq_smul_one]

/-- Canonical commutative `𝕜`-Hopf algebra structure on `TauCeti.representativeStarSubalgebra 𝕜 G`
for any group `G` with continuous inversion. -/
noncomputable instance instHopfAlgebraRepresentativeStarSubalgebra [ContinuousInv G] :
    HopfAlgebra 𝕜 (representativeStarSubalgebra 𝕜 G) where
  antipode := (representativeAntipode 𝕜 G).toLinearMap
  mul_antipode_rTensor_comul := LinearMap.ext mul_representativeAntipode_rTensor_comul
  mul_antipode_lTensor_comul := LinearMap.ext mul_representativeAntipode_lTensor_comul

/-- The Hopf algebra antipode on `representativeStarSubalgebra 𝕜 G` is `representativeAntipode`. -/
@[simp, grind =]
theorem hopfAlgebra_antipode_eq_representativeAntipode [ContinuousInv G] :
    HopfAlgebra.antipode 𝕜 (A := representativeStarSubalgebra 𝕜 G) =
      (representativeAntipode 𝕜 G).toLinearMap := (rfl)

/-- Pointwise evaluation of `HopfAlgebra.antipode` on `representativeStarSubalgebra 𝕜 G`. -/
@[grind =] theorem hopfAlgebra_antipode_apply_representativeStarSubalgebra
    [ContinuousInv G] (f : representativeStarSubalgebra 𝕜 G) :
    HopfAlgebra.antipode 𝕜 f = representativeAntipode 𝕜 G f := (rfl)

end RepresentativeAntipodeAndHopfAlgebra

section Witnesses

/-- The `(0, 1)`-entry coordinate function `U ↦ U_{0, 1}` on `Matrix.unitaryGroup (Fin 2) ℂ`. -/
def unitaryGroupFinTwoEntry01 : C(Matrix.unitaryGroup (Fin 2) ℂ, ℂ) where
  toFun U := (U : Matrix (Fin 2) (Fin 2) ℂ) 0 1
  continuous_toFun := (continuous_apply_apply 0 1).comp continuous_subtype_val

/-- Definitional unfolding of `TauCeti.unitaryGroupFinTwoEntry01`. -/
@[simp, grind =] theorem unitaryGroupFinTwoEntry01_apply (U : Matrix.unitaryGroup (Fin 2) ℂ) :
    unitaryGroupFinTwoEntry01 U = (U : Matrix (Fin 2) (Fin 2) ℂ) 0 1 := (rfl)

/-- Positive witness: `unitaryGroupFinTwoEntry01` belongs to the representative coordinate
`⋆`-subalgebra `representativeStarSubalgebra ℂ (Matrix.unitaryGroup (Fin 2) ℂ)`. -/
theorem unitaryGroupFinTwoEntry01_mem_representativeStarSubalgebra :
    unitaryGroupFinTwoEntry01 ∈
      representativeStarSubalgebra ℂ (Matrix.unitaryGroup (Fin 2) ℂ) := by
  let π : ContRepresentation ℂ (Matrix.unitaryGroup (Fin 2) ℂ) (EuclideanSpace ℂ (Fin 2)) :=
    .ofMonoidHom
      { toFun U := Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) (U : Matrix (Fin 2) (Fin 2) ℂ)
        map_one' := by simp [ContinuousLinearMap.one_def]
        map_mul' _ _ := by simp [ContinuousLinearMap.mul_def] }
  have hπ : Continuous π := by
    let e := (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ)).toAlgEquiv.toLinearEquiv
    have heq : ⇑π = fun U : Matrix.unitaryGroup (Fin 2) ℂ ↦
        e.toContinuousLinearEquiv (U : Matrix (Fin 2) (Fin 2) ℂ) := (rfl)
    rw [heq]
    exact e.toContinuousLinearEquiv.continuous.comp continuous_subtype_val
  have heq : unitaryGroupFinTwoEntry01 =
      star (matrixCoeff π hπ (EuclideanSpace.basisFun (Fin 2) ℂ 1)
        (EuclideanSpace.basisFun (Fin 2) ℂ 0)) := by
    ext U
    have happly : WithLp.ofLp (π U (EuclideanSpace.basisFun (Fin 2) ℂ 1)) =
        (U : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ WithLp.ofLp (EuclideanSpace.basisFun (Fin 2) ℂ 1) :=
      (rfl)
    rw [unitaryGroupFinTwoEntry01_apply, ContinuousMap.star_apply, matrixCoeff_apply,
      RCLike.star_def, inner_conj_symm, EuclideanSpace.inner_eq_star_dotProduct, happly]
    simp [EuclideanSpace.basisFun_apply, dotProduct, Matrix.mulVec, Pi.single_apply]
  rw [heq, mem_representativeStarSubalgebra_iff]
  exact star_mem_representativeSubmodule (matrixCoeff_mem_representativeSubmodule _ _ _ _)

/-- Non-constancy witness: `unitaryGroupFinTwoEntry01` is non-constant on
`Matrix.unitaryGroup (Fin 2) ℂ` (taking value `0` at `1` and `1` at the coordinate swap). -/
theorem unitaryGroupFinTwoEntry01_ne_const (c : ℂ) :
    unitaryGroupFinTwoEntry01 ≠ ContinuousMap.const (Matrix.unitaryGroup (Fin 2) ℂ) c := by
  intro h
  have h1 := DFunLike.congr_fun h 1
  have h01 : (1 : Matrix (Fin 2) (Fin 2) ℂ) 0 1 = 0 := Matrix.one_apply_ne (by decide)
  simp only [unitaryGroupFinTwoEntry01_apply, OneMemClass.coe_one, h01,
    ContinuousMap.const_apply] at h1
  let U : Matrix (Fin 2) (Fin 2) ℂ :=
    Matrix.submatrix (1 : Matrix (Fin 2) (Fin 2) ℂ) (Equiv.swap 0 1) id
  have hU : U ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [U, Matrix.mul_apply, Matrix.star_apply, Matrix.one_apply]
  have h2 := DFunLike.congr_fun h ⟨U, hU⟩
  have hU01 : U 0 1 = 1 := by simp [U, Matrix.one_apply]
  simp only [unitaryGroupFinTwoEntry01_apply, hU01, ContinuousMap.const_apply, ← h1] at h2
  exact one_ne_zero h2

/-- The unbounded continuous function `g ↦ ((Multiplicative.toAdd g : ℤ) : ℂ)` on the discrete
group `Multiplicative ℤ`. -/
def intCastContinuousMap : C(Multiplicative ℤ, ℂ) where
  toFun g := ((Multiplicative.toAdd g : ℤ) : ℂ)
  continuous_toFun := continuous_of_discreteTopology

/-- Definitional unfolding of `TauCeti.intCastContinuousMap`. -/
@[simp, grind =] theorem intCastContinuousMap_apply (g : Multiplicative ℤ) :
    intCastContinuousMap g = ((Multiplicative.toAdd g : ℤ) : ℂ) := (rfl)

/-- Negative witness: the unbounded continuous function `intCastContinuousMap` on discrete
`Multiplicative ℤ` is not a matrix coefficient of any unitary representation (in arbitrary
dimension). -/
theorem not_exists_isUnitary_matrixCoeff_eq_intCastContinuousMap
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] :
    ¬ ∃ (π : ContRepresentation ℂ (Multiplicative ℤ) V) (hπ : Continuous π),
        π.IsUnitary ∧ ∃ v w : V, intCastContinuousMap = matrixCoeff π hπ v w := by
  rintro ⟨π, hπ, hunit, v, w, heq⟩
  obtain ⟨m, hm⟩ := exists_nat_gt (‖v‖ * ‖w‖)
  let g : Multiplicative ℤ := Multiplicative.ofAdd (m : ℤ)
  have hval : ‖matrixCoeff π hπ v w g‖ = (m : ℝ) := by
    rw [← heq, intCastContinuousMap_apply]; simp [g]
  have hle := hunit.norm_inner_map_le g v w
  rw [← matrixCoeff_apply π hπ v w g, hval] at hle
  exact hm.not_ge hle

end Witnesses

end TauCeti

