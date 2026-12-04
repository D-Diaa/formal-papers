module

public import PaperLib.RepresentationTheory.Character.Determinant
public import Mathlib.Algebra.QuadraticAlgebra.Basic
public import Mathlib.FieldTheory.Galois.Basic
public import Mathlib.GroupTheory.IndexNormal
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.RingTheory.MvPolynomial.Symmetric.Defs
public import Mathlib.RingTheory.Polynomial.Basic
public import TauCeti.RepresentationTheory.BaseChange
public import TauCeti.RepresentationTheory.Pi.Basic

import Mathlib.FieldTheory.PrimitiveElement
import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.LinearAlgebra.TensorProduct.Pi
import TauCeti.FieldTheory.Galois.Minpoly
import TauCeti.LinearAlgebra.Dimension.DirectSum

/-!
# Galois Matrix Splittings, Index-Two Induction, and Conjugate-Eigenvalue Identities

Reusable Layer 3 infrastructure for componentwise matrix actions and Galois matrix eigenspace
splittings, index-`2` subgroup induction embeddings with top exterior power determinant
compatibility, and conjugate-eigenvalue elementary symmetric polynomial identities.

## Main declarations

* `Matrix.componentAction`, `Matrix.componentAction_def`, `Matrix.componentAction_apply`
* `Representation.piRep`, `Representation.piRep_def`, `Representation.piRep_apply`,
  `Representation.piRep_comp_componentAction`
* `Representation.galoisEigenspace`, `Representation.galoisEigenspace_def`,
  `Representation.mem_galoisEigenspace_iff`, `Representation.galoisEigenspaceRep`,
  `Representation.galoisMatrixSplittingEquiv`, `Representation.finrank_galoisEigenspace`
* `Representation.indexTwoConjChar`, `Representation.indexTwoIndRep`,
  `Representation.linearIndependent_of_index_two_conj_ne`,
  `Representation.indexTwoSpanSubrep`, `Representation.indexTwoSpanEquivIndRep`,
  `Representation.equivIndexTwoIndRepOfResEquivProd`,
  `Representation.indexTwoEmbedOfResEquivProd`,
  `Representation.indexTwoEmbedOfResEquivProd_injective`,
  `Representation.detChar_indexTwoIndRep_comp_subtype`
* `Representation.exteriorPowerTopProdEquivTprod`,
  `Representation.exteriorPowerTopCharTwistEquiv`,
  `Representation.exteriorPowerTopDualEquiv`
* `Fin.elemSymm`, `Fin.elemSymm_def`, `Fin.elemSymm_zero`, `Fin.elemSymm_self`,
  `Fin.elemSymm_eq_zero_of_lt`, `Fin.elemSymm_eq_multiset_esymm`,
  `Fin.elemSymm_mul_pow_eq_prod_mul_elemSymm`, `Fin.prod_mul_inv_pow_eq_elemSymm_div`,
  `Fin.coeff_prod_one_sub_C_mul_X`
* `Representation.galoisMatrixSplittingEquiv_rat_gaussian_witness`,
  `Fin.elemSymm_mul_pow_eq_prod_mul_elemSymm_witness`
-/

public section

open scoped TensorProduct Polynomial

/-! ### 1. Componentwise Matrix Action and Galois Eigenspace Splitting -/

namespace Matrix

section ComponentAction

variable (F : Type*) [CommRing F] (n : ℕ) (V : Type*) [AddCommGroup V] [Module F V]

/-- The componentwise `F`-algebra action of `Matrix (Fin n) (Fin n) F` on `Fin n → V`, sending a
matrix `A` to the endomorphism `v ↦ fun i ↦ ∑ j, A i j • v j`. -/
def componentAction : Matrix (Fin n) (Fin n) F →ₐ[F] Module.End F (Fin n → V) where
  toFun A :=
    { toFun := fun v i ↦ ∑ j : Fin n, A i j • v j
      map_add' := fun v w ↦ funext fun i ↦ by
        simp only [Pi.add_apply, smul_add, Finset.sum_add_distrib]
      map_smul' := fun r v ↦ funext fun i ↦ by
        simp only [Pi.smul_apply, smul_comm r, Finset.smul_sum, RingHom.id_apply] }
  map_one' := LinearMap.ext fun v ↦ funext fun i ↦ by simp [Matrix.one_apply]
  map_mul' A B := LinearMap.ext fun v ↦ funext fun i ↦ by
    simp only [LinearMap.coe_mk, AddHom.coe_mk, mul_apply_eq_comp, Matrix.mul_apply,
      Finset.sum_smul, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
  map_zero' := LinearMap.ext fun v ↦ funext fun i ↦ by simp
  map_add' A B := LinearMap.ext fun v ↦ funext fun i ↦ by
    simp only [LinearMap.coe_mk, AddHom.coe_mk, Matrix.add_apply, add_smul,
      Finset.sum_add_distrib, LinearMap.add_apply, Pi.add_apply]
  commutes' r := LinearMap.ext fun v ↦ funext fun i ↦ by
    simp [Algebra.algebraMap_eq_smul_one, Matrix.one_apply]

/-- Definitional expansion of `Matrix.componentAction`. -/
theorem componentAction_def (A : Matrix (Fin n) (Fin n) F) (v : Fin n → V) :
    componentAction F n V A v = fun i ↦ ∑ j : Fin n, A i j • v j := (rfl)

/-- Pointwise evaluation of `Matrix.componentAction` at a coordinate `i : Fin n`. -/
@[simp, grind =]
theorem componentAction_apply (A : Matrix (Fin n) (Fin n) F) (v : Fin n → V) (i : Fin n) :
    componentAction F n V A v i = ∑ j : Fin n, A i j • v j := (rfl)

end ComponentAction

end Matrix

namespace Representation

section PiRep

variable {F G V : Type*} [CommRing F] [Monoid G] [AddCommGroup V] [Module F V]

/-- The diagonal `n`-fold product representation of `G` on `Fin n → V` associated to
`ρ : Representation F G V`, acting coordinatewise by `(piRep n ρ g v) i = ρ g (v i)`. -/
noncomputable def piRep (n : ℕ) (ρ : Representation F G V) : Representation F G (Fin n → V) :=
  Representation.pi (fun _ : Fin n ↦ ρ)

/-- Definitional identification of `Representation.piRep` with `Representation.pi`. -/
theorem piRep_def (n : ℕ) (ρ : Representation F G V) :
    piRep n ρ = Representation.pi (fun _ : Fin n ↦ ρ) := (rfl)

/-- Coordinatewise evaluation of `Representation.piRep`. -/
@[simp, grind =]
theorem piRep_apply (n : ℕ) (ρ : Representation F G V) (g : G) (v : Fin n → V) (i : Fin n) :
    piRep n ρ g v i = ρ g (v i) :=
  Representation.pi_apply (fun _ : Fin n ↦ ρ) g v i

/-- The diagonal action `piRep n ρ g` commutes with every componentwise matrix operator
`Matrix.componentAction F n V A`. -/
theorem piRep_comp_componentAction (n : ℕ) (ρ : Representation F G V) (g : G)
    (A : Matrix (Fin n) (Fin n) F) :
    piRep n ρ g ∘ₗ Matrix.componentAction F n V A =
      Matrix.componentAction F n V A ∘ₗ piRep n ρ g := by
  refine LinearMap.ext fun v ↦ funext fun i ↦ ?_
  simp only [LinearMap.comp_apply, piRep_apply, Matrix.componentAction_apply, map_sum, map_smul]

end PiRep

section GaloisEigenspaceDefs

variable {F L G V : Type*} [Field F] [Field L] [Algebra F L] [Monoid G]
  [AddCommGroup V] [Module F V]

/-- For an `F`-algebra homomorphism `ι : L →ₐ[F] Matrix (Fin n) (Fin n) F` and an
automorphism `σ : L ≃ₐ[F] L`, the `σ`-eigenspace in `L ⊗[F] (Fin n → V)` is the `L`-submodule
of vectors on which every `a : L` (acting via `1 ⊗ componentAction (ι a)`) acts as `σ a`. -/
noncomputable def galoisEigenspace {n : ℕ} (ι : L →ₐ[F] Matrix (Fin n) (Fin n) F)
    (σ : L ≃ₐ[F] L) : Submodule L (L ⊗[F] (Fin n → V)) where
  carrier := {w | ∀ a : L, LinearMap.lTensor L (Matrix.componentAction F n V (ι a)) w = σ a • w}
  zero_mem' a := by simp
  add_mem' {x y} hx hy a := by rw [map_add, hx a, hy a, smul_add]
  smul_mem' c x hx a := by
    change LinearMap.lTensor L (Matrix.componentAction F n V (ι a)) (c • x) = σ a • (c • x)
    have hl : LinearMap.lTensor L (Matrix.componentAction F n V (ι a)) (c • x) =
        c • LinearMap.lTensor L (Matrix.componentAction F n V (ι a)) x := by
      simpa only [LinearMap.baseChange_eq_lTensor] using
        (LinearMap.baseChange L (Matrix.componentAction F n V (ι a))).map_smul c x
    rw [hl, hx a, smul_comm]

/-- Definitional carrier expansion of `Representation.galoisEigenspace`. -/
theorem galoisEigenspace_def {n : ℕ} (ι : L →ₐ[F] Matrix (Fin n) (Fin n) F) (σ : L ≃ₐ[F] L) :
    (galoisEigenspace (V := V) ι σ : Set (L ⊗[F] (Fin n → V))) =
      {w | ∀ a : L, LinearMap.lTensor L (Matrix.componentAction F n V (ι a)) w = σ a • w} := (rfl)

/-- Membership criterion for `Representation.galoisEigenspace`. -/
@[simp, grind =]
theorem mem_galoisEigenspace_iff {n : ℕ} (ι : L →ₐ[F] Matrix (Fin n) (Fin n) F)
    (σ : L ≃ₐ[F] L) {w : L ⊗[F] (Fin n → V)} :
    w ∈ galoisEigenspace (V := V) ι σ ↔
      ∀ a : L, LinearMap.lTensor L (Matrix.componentAction F n V (ι a)) w = σ a • w := Iff.rfl

/-- The `σ`-eigenspace `galoisEigenspace ι σ` is stable under `(piRep n ρ).baseChange L`. -/
theorem baseChange_piRep_mem_galoisEigenspace {n : ℕ} (ρ : Representation F G V)
    (ι : L →ₐ[F] Matrix (Fin n) (Fin n) F) (σ : L ≃ₐ[F] L) (g : G)
    {w : L ⊗[F] (Fin n → V)} (hw : w ∈ galoisEigenspace (V := V) ι σ) :
    (piRep n ρ).baseChange L g w ∈ galoisEigenspace (V := V) ι σ := by
  intro a
  have hcomm :
      (Matrix.componentAction F n V (ι a)).lTensor L ∘ₗ (piRep n ρ g).lTensor L =
        (piRep n ρ g).lTensor L ∘ₗ (Matrix.componentAction F n V (ι a)).lTensor L := by
    rw [← LinearMap.lTensor_comp, ← LinearMap.lTensor_comp,
      ← piRep_comp_componentAction n ρ g (ι a)]
  have h1 := LinearMap.congr_fun hcomm w
  simp only [LinearMap.comp_apply] at h1
  rw [baseChange_apply, LinearMap.baseChange_eq_lTensor, h1, hw a,
    ← LinearMap.baseChange_eq_lTensor, map_smul]

/-- The induced `L`-linear representation of `G` on `galoisEigenspace ι σ`. -/
noncomputable def galoisEigenspaceRep {n : ℕ} (ρ : Representation F G V)
    (ι : L →ₐ[F] Matrix (Fin n) (Fin n) F) (σ : L ≃ₐ[F] L) :
    Representation L G (galoisEigenspace (V := V) ι σ) where
  toFun g := ((piRep n ρ).baseChange L g).restrict
    (fun _ hw ↦ baseChange_piRep_mem_galoisEigenspace ρ ι σ g hw)
  map_one' := LinearMap.ext fun w ↦ Subtype.ext (by simp)
  map_mul' g h := LinearMap.ext fun w ↦ Subtype.ext <| by
    change (piRep n ρ).baseChange L (g * h) (w : L ⊗[F] (Fin n → V)) =
      (piRep n ρ).baseChange L g ((piRep n ρ).baseChange L h (w : L ⊗[F] (Fin n → V)))
    rw [map_mul, mul_apply_eq_comp]

/-- Coercing the action of `galoisEigenspaceRep ρ ι σ` to `L ⊗[F] (Fin n → V)` recovers
`(piRep n ρ).baseChange L`. -/
@[simp, grind =]
theorem coe_galoisEigenspaceRep_apply {n : ℕ} (ρ : Representation F G V)
    (ι : L →ₐ[F] Matrix (Fin n) (Fin n) F) (σ : L ≃ₐ[F] L) (g : G)
    (w : galoisEigenspace (V := V) ι σ) :
    ((galoisEigenspaceRep ρ ι σ g w : galoisEigenspace (V := V) ι σ) : L ⊗[F] (Fin n → V)) =
      (piRep n ρ).baseChange L g (w : L ⊗[F] (Fin n → V)) := (rfl)

/-- Helper: transport `Matrix.componentAction F n V A` along `TensorProduct.piRight` to the
coordinatewise action of `A.map (algebraMap F L)` on `Fin n → L ⊗[F] V`. -/
private theorem piRight_lTensor_componentAction {n : ℕ} (A : Matrix (Fin n) (Fin n) F)
    (w : L ⊗[F] (Fin n → V)) (i : Fin n) :
    TensorProduct.piRight F L L (fun _ : Fin n ↦ V)
        (LinearMap.lTensor L (Matrix.componentAction F n V A) w) i =
      ∑ j : Fin n, algebraMap F L (A i j) •
        TensorProduct.piRight F L L (fun _ : Fin n ↦ V) w j := by
  induction w using TensorProduct.inductionOn with
  | add x y hx hy =>
    simp only [map_add, Pi.add_apply, hx, hy, smul_add, Finset.sum_add_distrib]
  | tmul c v =>
    simp only [LinearMap.lTensor_tmul, TensorProduct.piRight_apply, TensorProduct.piRightHom_tmul,
      Matrix.componentAction_apply, TensorProduct.tmul_sum, TensorProduct.tmul_smul,
      IsScalarTower.algebraMap_smul]

end GaloisEigenspaceDefs

section LinearIndependentLift

variable {F L : Type*} [Field F] [Field L] [Algebra F L]

/-- Helper: `F`-linear independence of matrices in `M_n(F)` lifts to `L`-linear independence of
their images in `M_n(L)`. -/
private theorem linearIndependent_map_matrix {n : ℕ} {M : Fin n → Matrix (Fin n) (Fin n) F}
    (hM : LinearIndependent F M) :
    LinearIndependent L (fun i : Fin n ↦ (M i).map (algebraMap F L)) := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro c hc i
  let bL := Module.Basis.ofVectorSpace F L
  apply bL.repr.injective
  ext k
  simp only [map_zero, Finsupp.zero_apply]
  have hcoord : ∑ j : Fin n, (bL.repr (c j) k) • M j = 0 := by
    ext r s
    have hcrs : ∑ j : Fin n, (M j r s) • c j = 0 := by
      have h0 : (∑ j : Fin n, c j • (M j).map (algebraMap F L)) r s = 0 := by rw [hc]; rfl
      rw [Matrix.sum_apply] at h0
      refine (Finset.sum_congr rfl fun j _ ↦ ?_).trans h0
      simp only [Matrix.smul_apply, Matrix.map_apply, smul_eq_mul, Algebra.smul_def, mul_comm]
    have hrep := congrArg (Finsupp.lapply (R := F) k ∘ₗ bL.repr.toLinearMap) hcrs
    simp only [LinearMap.comp_apply, map_sum, map_zero, LinearEquiv.coe_toLinearMap,
      Finsupp.lapply_apply] at hrep
    rw [Finset.sum_congr rfl fun j _ ↦ by rw [map_smul, Finsupp.smul_apply, smul_eq_mul, mul_comm]]
      at hrep
    simpa [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul] using hrep
  exact Fintype.linearIndependent_iff.mp hM (fun j ↦ bL.repr (c j) k) hcoord i

end LinearIndependentLift

section PrimitivePowers

variable {F L : Type*} [Field F] [Field L] [Algebra F L] [FiniteDimensional F L]

/-- Helper: `L`-linear independence of `{1, A, ..., A^(n-1)}` when `A = (ι α).map (algebraMap F L)`
and `α` is a primitive element of `L / F` of degree `n`. -/
private theorem linearIndependent_pow_of_primitive {n : ℕ} (hn : Module.finrank F L = n)
    (ι : L →ₐ[F] Matrix (Fin n) (Fin n) F) {α : L}
    (hα : IntermediateField.adjoin F ({α} : Set L) = ⊤) :
    LinearIndependent L (fun i : Fin n ↦ ((ι α).map (algebraMap F L)) ^ (i : ℕ)) := by
  have : Nonempty (Fin n) := ⟨⟨0, hn ▸ Module.finrank_pos (R := F) (M := L)⟩⟩
  have : Nontrivial (Matrix (Fin n) (Fin n) F) := inferInstance
  let pb := IntermediateField.adjoin.powerBasis (IsIntegral.of_finite F α)
  have hdim : pb.dim = n := by
    change (minpoly F α).natDegree = n
    rw [← hn, ← IntermediateField.adjoin.finrank (IsIntegral.of_finite F α), hα,
      IntermediateField.finrank_top']
  have hli_sub : LinearIndependent F (fun i : Fin pb.dim ↦ (pb.gen : L) ^ (i : ℕ)) := by
    have h1 := pb.basis.linearIndependent.map'
      (IntermediateField.adjoin F ({α} : Set L)).val.toLinearMap
      (LinearMap.ker_eq_bot.mpr Subtype.val_injective)
    convert h1 using 1; funext i; simp
  have hgen : (pb.gen : L) = α := by
    rw [show pb.gen = IntermediateField.AdjoinSimple.gen F α from
      IntermediateField.adjoin.powerBasis_gen _, IntermediateField.AdjoinSimple.coe_gen]
  have hli_L : LinearIndependent F (fun i : Fin n ↦ α ^ (i : ℕ)) := by
    convert hli_sub.comp (finCongr hdim.symm) (finCongr hdim.symm).injective using 1
    funext i; simp [hgen]
  have h1 := linearIndependent_map_matrix (L := L)
    (hli_L.map' ι.toLinearMap (LinearMap.ker_eq_bot.mpr (RingHom.injective ι.toRingHom)))
  convert h1 using 1
  funext i
  let ιL : L →ₐ[F] Matrix (Fin n) (Fin n) L := (Algebra.ofId F L).mapMatrix.comp ι
  change ιL α ^ (i : ℕ) = ιL (α ^ (i : ℕ)); rw [map_pow]

/-- Helper: if `A *ᵥ v = μ • v`, then `(aeval A q) *ᵥ v = (aeval μ q) • v` for any `q : L[X]`. -/
private theorem aeval_mulVec_of_mulVec_eq {n : ℕ} {A : Matrix (Fin n) (Fin n) L}
    {v : Fin n → L} {μ : L} (hv : A.mulVec v = μ • v) (q : Polynomial L) :
    (Polynomial.aeval A q).mulVec v = (Polynomial.aeval μ q) • v := by
  have hpow : ∀ k : ℕ, (A ^ k).mulVec v = μ ^ k • v := fun k ↦ by
    induction k with
    | zero => simp [Matrix.one_mulVec]
    | succ k ih =>
      rw [pow_succ', pow_succ', ← Matrix.mulVec_mulVec, ih, Matrix.mulVec_smul, hv, smul_smul,
        mul_comm]
  induction q using Polynomial.induction_on' with
  | add p₁ p₂ hp₁ hp₂ => rw [map_add, map_add, Matrix.add_mulVec, hp₁, hp₂, add_smul]
  | monomial k c =>
    rw [Polynomial.aeval_monomial, Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one,
      smul_mul_assoc, one_mul, Matrix.smul_mulVec, hpow k, smul_smul, Algebra.algebraMap_self,
      RingHom.id_apply]

end PrimitivePowers

section GaloisSplitting

variable {F L G V : Type*} [Field F] [Field L] [Algebra F L] [FiniteDimensional F L]
  [IsGalois F L] [Monoid G] [AddCommGroup V] [Module F V]

/-- Helper: given `ι : L →ₐ[F] Matrix (Fin n) (Fin n) F` with `Module.finrank F L = n`, the
simultaneous `σ`-eigenspace in `Fin n → L` is `1`-dimensional and spanned by a nonzero `u`. -/
private theorem exists_galois_matrix_eigenvector {n : ℕ} (hn : Module.finrank F L = n)
    (ι : L →ₐ[F] Matrix (Fin n) (Fin n) F) (σ : L ≃ₐ[F] L) :
    ∃ u : Fin n → L, u ≠ 0 ∧
      (∀ a : L, ((ι a).map (algebraMap F L)).mulVec u = σ a • u) ∧
      (∀ w : Fin n → L, (∀ a : L, ((ι a).map (algebraMap F L)).mulVec w = σ a • w) →
        ∃ c : L, w = c • u) := by
  classical
  have : Nonempty (Fin n) := ⟨⟨0, hn ▸ Module.finrank_pos (R := F) (M := L)⟩⟩
  have : Nontrivial (Matrix (Fin n) (Fin n) F) := inferInstance
  obtain ⟨α, hα⟩ := Field.exists_primitive_element F L
  have hα_alg : Algebra.adjoin F ({α} : Set L) = ⊤ :=
    (IntermediateField.adjoin_eq_top_iff_of_isAlgebraic
      (fun y _ ↦ IsAlgebraic.of_finite F y)).1 hα
  let ιL : L →ₐ[F] Matrix (Fin n) (Fin n) L := (Algebra.ofId F L).mapMatrix.comp ι
  let A : Matrix (Fin n) (Fin n) L := ιL α
  let f : Module.End L (Fin n → L) := Matrix.toLin' A
  have hmap_minpoly : (minpoly F α).map (algebraMap F L) =
      ∏ τ : L ≃ₐ[F] L, (Polynomial.X - Polynomial.C (τ α)) :=
    TauCeti.minpoly_map_eq_prod_X_sub_C_of_adjoin_eq_top hα
  have hinj_aut : Function.Injective (fun τ : L ≃ₐ[F] L ↦ τ α) := fun τ₁ τ₂ h ↦
    AlgEquiv.coe_toAlgHom_injective <|
      AlgHom.ext_of_adjoin_eq_top hα_alg (Set.eqOn_singleton.2 h)
  have hminA : Polynomial.aeval A ((minpoly F α).map (algebraMap F L)) = 0 := by
    rw [Polynomial.aeval_map_algebraMap]
    change Polynomial.aeval (ιL α) (minpoly F α) = 0
    rw [Polynomial.aeval_algHom_apply ιL α (minpoly F α), minpoly.aeval F α, map_zero]
  have hpow_li_L : LinearIndependent L (fun i : Fin n ↦ A ^ (i : ℕ)) :=
    linearIndependent_pow_of_primitive hn ι hα
  have hcard : Fintype.card (L ≃ₐ[F] L) = n := by
    rw [Fintype.card_eq_nat_card, IsGalois.card_aut_eq_finrank, hn]
  have heig : ∀ τ : L ≃ₐ[F] L, ∃ v : Fin n → L, v ≠ 0 ∧ A.mulVec v = τ α • v := fun τ ↦ by
    by_contra hno; push Not at hno
    have hinj : Function.Injective (f - (τ α • (LinearMap.id : Module.End L (Fin n → L)))) := by
      rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
      intro v hv
      rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply,
        sub_eq_zero] at hv
      by_contra hv0; exact hno v hv0 hv
    let q : Polynomial L := ∏ τ' ∈ Finset.univ.erase τ, (Polynomial.X - Polynomial.C (τ' α))
    have hmul : (Polynomial.X - Polynomial.C (τ α)) * q = (minpoly F α).map (algebraMap F L) := by
      rw [hmap_minpoly]
      exact Finset.mul_prod_erase Finset.univ (fun τ' ↦ Polynomial.X - Polynomial.C (τ' α))
        (Finset.mem_univ τ)
    have hqA_zero : Polynomial.aeval A q = 0 := by
      have hprod0 : (A - τ α • (1 : Matrix (Fin n) (Fin n) L)) * Polynomial.aeval A q = 0 := by
        simpa only [map_mul, map_sub, Polynomial.aeval_X, Polynomial.aeval_C,
          Algebra.algebraMap_eq_smul_one, hminA] using congrArg (Polynomial.aeval A) hmul
      have hlin0 : (f - (τ α • (LinearMap.id : Module.End L (Fin n → L)))) ∘ₗ
          Matrix.toLin' (Polynomial.aeval A q) = 0 := by
        have hsub : f - (τ α • (LinearMap.id : Module.End L (Fin n → L))) =
            Matrix.toLin' (A - τ α • (1 : Matrix (Fin n) (Fin n) L)) := by
          ext v i; simp [f, Matrix.toLin'_apply]
        rw [hsub, ← Matrix.toLin'_mul, hprod0, map_zero]
      have hlinq : Matrix.toLin' (Polynomial.aeval A q) = 0 :=
        LinearMap.ext fun v ↦
          hinj (by simpa [LinearMap.comp_apply] using LinearMap.congr_fun hlin0 v)
      exact Matrix.toLin'.injective (hlinq.trans (map_zero Matrix.toLin').symm)
    have hq_monic : q.Monic :=
      Polynomial.monic_prod_of_monic _ _ fun _ _ ↦ Polynomial.monic_X_sub_C _
    have hq_lt : q.natDegree < n := by
      have hpos : 0 < n := hn ▸ Module.finrank_pos (R := F) (M := L)
      rw [Polynomial.natDegree_prod_of_monic _ _ (fun _ _ ↦ Polynomial.monic_X_sub_C _)]
      simp [Finset.card_erase_of_mem (Finset.mem_univ τ), hcard]; omega
    have hsum_q : ∑ i : Fin n, q.coeff (i : ℕ) • A ^ (i : ℕ) = 0 := by
      have hq_eq : q = ∑ i : Fin n, Polynomial.C (q.coeff (i : ℕ)) * Polynomial.X ^ (i : ℕ) := by
        conv_lhs => rw [Polynomial.as_sum_range' q n hq_lt, Finset.sum_range]
        exact Finset.sum_congr rfl fun i _ ↦ Polynomial.C_mul_X_pow_eq_monomial.symm
      have := congrArg (Polynomial.aeval A) hq_eq
      rw [hqA_zero, map_sum] at this
      simpa only [map_mul, Polynomial.aeval_C, map_pow, Polynomial.aeval_X,
        Algebra.smul_def] using this.symm
    exact one_ne_zero (hq_monic.leadingCoeff.symm.trans
      (Fintype.linearIndependent_iff.mp hpow_li_L (fun i : Fin n ↦ q.coeff i) hsum_q
        ⟨q.natDegree, hq_lt⟩))
  choose v hv_ne hv_eig using heig
  have hmem (τ : L ≃ₐ[F] L) : v τ ∈ Module.End.eigenspace f (τ α) :=
    Module.End.mem_eigenspace_iff.mpr (hv_eig τ)
  have hfin_ge (τ : L ≃ₐ[F] L) : 1 ≤ Module.finrank L (Module.End.eigenspace f (τ α)) :=
    Nat.pos_of_ne_zero fun h0 ↦
      hv_ne τ ((Submodule.mem_bot L).mp (Submodule.finrank_eq_zero.mp h0 ▸ hmem τ))
  have hindep : iSupIndep (fun τ : L ≃ₐ[F] L ↦ Module.End.eigenspace f (τ α)) :=
    f.eigenspaces_iSupIndep.comp hinj_aut
  have hsum_le : ∑ τ : L ≃ₐ[F] L, Module.finrank L (Module.End.eigenspace f (τ α)) ≤ n := by
    have h1 := Submodule.finrank_le (⨆ τ : L ≃ₐ[F] L, Module.End.eigenspace f (τ α))
    rwa [Module.finrank_fin_fun, TauCeti.finrank_iSup_eq_sum_finrank_of_iSupIndep hindep] at h1
  have hfin_eq_one : Module.finrank L (Module.End.eigenspace f (σ α)) = 1 := by
    have hsum_eq : ∑ _τ : L ≃ₐ[F] L, 1 =
        ∑ τ : L ≃ₐ[F] L, Module.finrank L (Module.End.eigenspace f (τ α)) := by
      have hge := Finset.sum_le_sum (s := Finset.univ) fun τ _ ↦ hfin_ge τ
      simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one, hcard] at hge ⊢; omega
    exact ((Finset.sum_eq_sum_iff_of_le (fun τ _ ↦ hfin_ge τ)).mp hsum_eq σ
      (Finset.mem_univ σ)).symm
  have hspan : Submodule.span L ({v σ} : Set (Fin n → L)) = Module.End.eigenspace f (σ α) :=
    Submodule.eq_of_le_of_finrank_eq ((Submodule.span_singleton_le_iff_mem _ _).mpr (hmem σ))
      (by rw [finrank_span_singleton (hv_ne σ), hfin_eq_one])
  refine ⟨v σ, hv_ne σ, fun a ↦ ?_, fun w hw ↦ ?_⟩
  · obtain ⟨p, rfl⟩ := Algebra.adjoin_singleton_eq_range_aeval F α ▸
      (show a ∈ Algebra.adjoin F ({α} : Set L) by rw [hα_alg]; trivial)
    change (ιL (Polynomial.aeval α p)).mulVec (v σ) = σ (Polynomial.aeval α p) • v σ
    rw [show ιL (Polynomial.aeval α p) = Polynomial.aeval A (p.map (algebraMap F L)) from by
        rw [Polynomial.aeval_map_algebraMap, Polynomial.aeval_algHom_apply],
      show σ (Polynomial.aeval α p) = Polynomial.aeval (σ α) (p.map (algebraMap F L)) from by
        rw [Polynomial.aeval_map_algebraMap, Polynomial.aeval_algHom_apply]]
    exact aeval_mulVec_of_mulVec_eq (hv_eig σ) (p.map (algebraMap F L))
  · obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp
      (hspan ▸ Module.End.mem_eigenspace_iff.mpr (hw α))
    exact ⟨c, rfl⟩

/-- **Galois Matrix Splitting Theorem.**
Let `L / F` be a finite Galois extension of degree `n = finrank F L`, `ι : L →ₐ[F] M_n(F)` a
unital `F`-algebra homomorphism, `ρ : Representation F G V` an `F`-linear representation of a
monoid `G`, and `σ : L ≃ₐ[F] L`. Then the base-changed representation `ρ.baseChange L` on
`L ⊗[F] V` is `L[G]`-equivariantly isomorphic to the `σ`-eigenspace representation
`galoisEigenspaceRep ρ ι σ` inside `L ⊗[F] (Fin n → V)`. -/
noncomputable def galoisMatrixSplittingEquiv {n : ℕ} (hn : Module.finrank F L = n)
    (ρ : Representation F G V) (ι : L →ₐ[F] Matrix (Fin n) (Fin n) F) (σ : L ≃ₐ[F] L) :
    (ρ.baseChange L).Equiv (galoisEigenspaceRep ρ ι σ) := by
  classical
  let hspec := exists_galois_matrix_eigenvector hn ι σ
  let u : Fin n → L := Classical.choose hspec
  have hu_eig : ∀ a : L, ((ι a).map (algebraMap F L)).mulVec u = σ a • u :=
    (Classical.choose_spec hspec).2.1
  have hu_uniq : ∀ w : Fin n → L,
      (∀ a : L, ((ι a).map (algebraMap F L)).mulVec w = σ a • w) → ∃ c : L, w = c • u :=
    (Classical.choose_spec hspec).2.2
  have hj₀_ex : ∃ j₀ : Fin n, u j₀ ≠ 0 := by
    by_contra hall; push Not at hall; exact (Classical.choose_spec hspec).1 (funext hall)
  let j₀ : Fin n := Classical.choose hj₀_ex
  have hj₀ : u j₀ ≠ 0 := Classical.choose_spec hj₀_ex
  let ePi : L ⊗[F] (Fin n → V) ≃ₗ[L] (Fin n → L ⊗[F] V) :=
    TensorProduct.piRight F L L (fun _ : Fin n ↦ V)
  let toAmbient : (L ⊗[F] V) →ₗ[L] (L ⊗[F] (Fin n → V)) :=
    ePi.symm.toLinearMap ∘ₗ LinearMap.pi (fun j : Fin n ↦ u j • LinearMap.id)
  have htoAmbient_ePi (x : L ⊗[F] V) (j : Fin n) : ePi (toAmbient x) j = u j • x := by
    simp [toAmbient]
  have htoAmbient_mem (x : L ⊗[F] V) : toAmbient x ∈ galoisEigenspace (V := V) ι σ := fun a ↦ by
    apply ePi.injective; ext i
    change ePi (LinearMap.lTensor L (Matrix.componentAction F n V (ι a)) (toAmbient x)) i =
      ePi (σ a • toAmbient x) i
    rw [piRight_lTensor_componentAction, map_smul, Pi.smul_apply]
    change ∑ j : Fin n, algebraMap F L ((ι a) i j) • ePi (toAmbient x) j =
      σ a • ePi (toAmbient x) i
    rw [Finset.sum_congr rfl fun j _ ↦ by rw [htoAmbient_ePi, smul_smul], ← Finset.sum_smul,
      htoAmbient_ePi, smul_smul]
    have hi := congrFun (hu_eig a) i
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Pi.smul_apply, smul_eq_mul] at hi
    rw [hi]
  let toFun := toAmbient.codRestrict (galoisEigenspace (V := V) ι σ) htoAmbient_mem
  have hbij : Function.Bijective toFun := by
    refine ⟨fun x y hxy ↦ ?_, fun ⟨w, hw⟩ ↦ ?_⟩
    · have hj := congrFun (congrArg ePi (congrArg Subtype.val hxy)) j₀
      rw [show ePi (toFun x : L ⊗[F] (Fin n → V)) j₀ = u j₀ • x from htoAmbient_ePi x j₀,
        show ePi (toFun y : L ⊗[F] (Fin n → V)) j₀ = u j₀ • y from htoAmbient_ePi y j₀] at hj
      exact smul_right_injective (L ⊗[F] V) hj₀ hj
    · let b := Module.Basis.ofVectorSpace L (L ⊗[F] V)
      have hcoord_eig : ∀ k, ∀ a : L,
          ((ι a).map (algebraMap F L)).mulVec (fun j ↦ b.repr (ePi w j) k) =
            σ a • (fun j ↦ b.repr (ePi w j) k) := fun k a ↦ by
        ext i
        have hwa := congrFun (congrArg ePi (hw a)) i
        change ePi (LinearMap.lTensor L (Matrix.componentAction F n V (ι a)) w) i =
          ePi (σ a • w) i at hwa
        rw [piRight_lTensor_componentAction, map_smul, Pi.smul_apply] at hwa
        have hrep := congrArg (Finsupp.lapply (R := L) k ∘ₗ b.repr.toLinearMap) hwa
        simp only [LinearMap.comp_apply, map_sum, map_smul, LinearEquiv.coe_toLinearMap,
          Finsupp.lapply_apply, smul_eq_mul] at hrep
        change ∑ j : Fin n, (algebraMap F L ((ι a) i j) • b.repr (ePi w j)) k =
          (σ a • b.repr (ePi w i)) k at hrep
        simpa [Matrix.mulVec, dotProduct, Matrix.map_apply, Pi.smul_apply, smul_eq_mul,
          Algebra.smul_def] using hrep
      choose c hc using fun k ↦ hu_uniq (fun j ↦ b.repr (ePi w j) k) (hcoord_eig k)
      refine ⟨(u j₀)⁻¹ • ePi w j₀, Subtype.ext (ePi.injective (funext fun j ↦ ?_))⟩
      rw [show (toFun ((u j₀)⁻¹ • ePi w j₀) : L ⊗[F] (Fin n → V)) =
          toAmbient ((u j₀)⁻¹ • ePi w j₀) from rfl, htoAmbient_ePi]
      apply b.repr.injective; ext k
      simp only [map_smul, Finsupp.smul_apply, smul_eq_mul]
      have h1 := congrFun (hc k) j; have h0 := congrFun (hc k) j₀
      simp only [Pi.smul_apply, smul_eq_mul] at h1 h0
      rw [h1, h0]; field_simp [hj₀]
  refine Representation.Equiv.mk (LinearEquiv.ofBijective toFun hbij) fun g ↦
    LinearMap.ext fun x ↦ Subtype.ext (ePi.injective (funext fun j ↦ ?_))
  have hePi_piRep (z : L ⊗[F] (Fin n → V)) (i : Fin n) :
      ePi ((piRep n ρ).baseChange L g z) i = ρ.baseChange L g (ePi z i) := by
    induction z using TensorProduct.inductionOn with
    | add z₁ z₂ hz₁ hz₂ => simp only [map_add, Pi.add_apply, hz₁, hz₂]
    | tmul a v =>
      simp [ePi, baseChange_apply, LinearMap.baseChange_tmul, TensorProduct.piRight_apply,
        TensorProduct.piRightHom_tmul]
  change ePi (toAmbient (ρ.baseChange L g x)) j = ePi ((piRep n ρ).baseChange L g (toAmbient x)) j
  rw [htoAmbient_ePi, hePi_piRep, htoAmbient_ePi, map_smul]

/-- The `L`-dimension of the `σ`-eigenspace `galoisEigenspace ι σ` equals `Module.finrank F V`. -/
theorem finrank_galoisEigenspace {n : ℕ} (hn : Module.finrank F L = n)
    (ι : L →ₐ[F] Matrix (Fin n) (Fin n) F) (σ : L ≃ₐ[F] L) :
    Module.finrank L (galoisEigenspace (V := V) ι σ) = Module.finrank F V := by
  have e := galoisMatrixSplittingEquiv hn (Representation.trivial F PUnit.{1} V) ι σ
  rw [← e.toLinearEquiv.finrank_eq, Module.finrank_baseChange]

end GaloisSplitting

/-! ### 2. Index-Two Subgroup Induction and Determinant Compatibility -/

section IndexTwoInduction

variable {E G V : Type*} [Field E] [Group G] [AddCommGroup V] [Module E V]

/-- Given a subgroup `H : Subgroup G` of index `2`, an element `c : G`, and a linear character
`χ : H →* Eˣ`, the conjugate linear character `h ↦ χ (c⁻¹ * h * c)` on `H` (well-defined since
`H` is normal in `G`). -/
def indexTwoConjChar (H : Subgroup G) (hH : H.index = 2) (c : G) (χ : H →* Eˣ) : H →* Eˣ where
  toFun h := χ ⟨c⁻¹ * (h : G) * c, (H.normal_of_index_eq_two hH).conj_mem' (h : G) h.2 c⟩
  map_one' := by
    have h1 : (⟨c⁻¹ * ((1 : H) : G) * c,
        (H.normal_of_index_eq_two hH).conj_mem' 1 H.one_mem c⟩ : H) = 1 :=
      Subtype.ext (by simp)
    rw [h1, map_one]
  map_mul' h₁ h₂ := by
    rw [← map_mul]
    exact congrArg χ (Subtype.ext (by simp only [Subgroup.coe_mul]; group))

/-- Evaluation of `indexTwoConjChar` at `h : H`. -/
@[simp, grind =]
theorem indexTwoConjChar_apply (H : Subgroup G) (hH : H.index = 2) (c : G) (χ : H →* Eˣ)
    (h : H) (hmem : c⁻¹ * (h : G) * c ∈ H) :
    indexTwoConjChar H hH c χ h = χ ⟨c⁻¹ * (h : G) * c, hmem⟩ := (rfl)

/-- Helper: in a subgroup `H` of index `2`, the product of any two elements outside `H` lies in
`H`. -/
private theorem mul_mem_of_notMem_of_index_eq_two {H : Subgroup G} (hH : H.index = 2)
    {a b : G} (ha : a ∉ H) (hb : b ∉ H) : a * b ∈ H := by
  obtain ⟨d, hd⟩ := Subgroup.index_eq_two_iff.mp hH
  have ha' : a * d ∈ H := ((hd a).resolve_right (fun h ↦ ha h.1)).1
  have hb' : b⁻¹ ∉ H := fun h ↦ hb (by simpa using H.inv_mem h)
  have hbd : b⁻¹ * d ∈ H := ((hd b⁻¹).resolve_right (fun h ↦ hb' h.1)).1
  simpa [mul_assoc] using H.mul_mem ha' (H.inv_mem hbd)

/-- Helper: equality of character values from underlying group element equality. -/
private theorem chi_mul_eq {H : Subgroup G} (χ : H →* Eˣ) {a b x : G}
    (ha : a ∈ H) (hb : b ∈ H) (hx : x ∈ H) (h : x = a * b) :
    (χ ⟨x, hx⟩ : E) = (χ ⟨a, ha⟩ : E) * (χ ⟨b, hb⟩ : E) := by
  rw [← Units.val_mul, ← map_mul]
  exact congrArg (fun z : H ↦ (χ z : E)) (Subtype.ext h)

/-- Explicit `2`-dimensional representation of `G` on `E × E` induced from a linear character
`χ : H →* Eˣ` of an index-`2` subgroup `H ≤ G` with chosen coset representative `c ∉ H`:
- for `h ∈ H`, `h` acts diagonally as `(x, y) ↦ (χ(h) x, χ(c⁻¹ h c) y)`;
- for `g ∉ H`, `g` swaps the two coordinates as `(x, y) ↦ (χ(g * c) y, χ(c⁻¹ * g) x)`. -/
noncomputable def indexTwoIndRep (H : Subgroup G) (hH : H.index = 2) (c : G) (hc : c ∉ H)
    (χ : H →* Eˣ) : Representation E G (E × E) := by
  classical
  have hN : H.Normal := H.normal_of_index_eq_two hH
  have hc_inv : c⁻¹ ∉ H := fun h ↦ hc (by simpa using H.inv_mem h)
  refine
    { toFun := fun g ↦
        if hg : g ∈ H then
          { toFun := fun p ↦ ((χ ⟨g, hg⟩ : E) * p.1,
              (indexTwoConjChar H hH c χ ⟨g, hg⟩ : E) * p.2)
            map_add' := fun p q ↦ by ext <;> simp [mul_add]
            map_smul' := fun r p ↦ by ext <;> simp <;> ring }
        else
          { toFun := fun p ↦
              ((χ ⟨g * c, mul_mem_of_notMem_of_index_eq_two hH hg hc⟩ : E) * p.2,
               (χ ⟨c⁻¹ * g, mul_mem_of_notMem_of_index_eq_two hH hc_inv hg⟩ : E) * p.1)
            map_add' := fun p q ↦ by ext <;> simp [mul_add]
            map_smul' := fun r p ↦ by ext <;> simp <;> ring }
      map_one' := LinearMap.ext fun p ↦ by
        simp only [dite_eq_left H.one_mem, LinearMap.coe_mk, AddHom.coe_mk, one_apply_eq_self]
        ext <;> simp [show (⟨1, H.one_mem⟩ : H) = 1 from rfl]
      map_mul' := fun g₁ g₂ ↦ LinearMap.ext fun p ↦ by
        by_cases h1 : g₁ ∈ H <;> by_cases h2 : g₂ ∈ H
        · have h12 : g₁ * g₂ ∈ H := H.mul_mem h1 h2
          simp only [mul_apply_eq_comp, dite_eq_left h1, dite_eq_left h2, dite_eq_left h12,
            LinearMap.coe_mk, AddHom.coe_mk]
          ext <;> simp only [← mul_assoc]
          · rw [chi_mul_eq χ h1 h2 h12 rfl]
          · rw [show (⟨g₁ * g₂, h12⟩ : H) = ⟨g₁, h1⟩ * ⟨g₂, h2⟩ from rfl, map_mul, Units.val_mul]
        · have h12 : g₁ * g₂ ∉ H := fun h ↦ h2 (by simpa using H.mul_mem (H.inv_mem h1) h)
          have hcg12 : c⁻¹ * g₁ * g₂ ∈ H := by
            simpa [mul_assoc] using mul_mem_of_notMem_of_index_eq_two hH hc_inv h12
          have hconj : c⁻¹ * g₁ * c ∈ H := hN.conj_mem' g₁ h1 c
          simp only [mul_apply_eq_comp, dite_eq_left h1, dite_eq_right h2, dite_eq_right h12,
            LinearMap.coe_mk, AddHom.coe_mk]
          ext <;> simp only [← mul_assoc]
          · rw [chi_mul_eq χ h1 (mul_mem_of_notMem_of_index_eq_two hH h2 hc)
              (mul_mem_of_notMem_of_index_eq_two hH h12 hc) (by group)]
          · rw [indexTwoConjChar_apply H hH c χ ⟨g₁, h1⟩ hconj,
              chi_mul_eq χ hconj (mul_mem_of_notMem_of_index_eq_two hH hc_inv h2) hcg12 (by group)]
        · have h12 : g₁ * g₂ ∉ H := fun h ↦ h1 (by simpa using H.mul_mem h (H.inv_mem h2))
          have hcg12 : c⁻¹ * g₁ * g₂ ∈ H := by
            simpa [mul_assoc] using mul_mem_of_notMem_of_index_eq_two hH hc_inv h12
          have hconj : c⁻¹ * g₂ * c ∈ H := hN.conj_mem' g₂ h2 c
          simp only [mul_apply_eq_comp, dite_eq_right h1, dite_eq_left h2, dite_eq_right h12,
            LinearMap.coe_mk, AddHom.coe_mk]
          ext <;> simp only [← mul_assoc]
          · rw [indexTwoConjChar_apply H hH c χ ⟨g₂, h2⟩ hconj,
              chi_mul_eq χ (mul_mem_of_notMem_of_index_eq_two hH h1 hc) hconj
                (mul_mem_of_notMem_of_index_eq_two hH h12 hc) (by group)]
          · rw [chi_mul_eq χ (mul_mem_of_notMem_of_index_eq_two hH hc_inv h1) h2 hcg12 (by group)]
        · have h12 : g₁ * g₂ ∈ H := mul_mem_of_notMem_of_index_eq_two hH h1 h2
          have hconj : c⁻¹ * (g₁ * g₂) * c ∈ H := hN.conj_mem' (g₁ * g₂) h12 c
          simp only [mul_apply_eq_comp, dite_eq_right h1, dite_eq_right h2, dite_eq_left h12,
            LinearMap.coe_mk, AddHom.coe_mk]
          ext <;> simp only [← mul_assoc]
          · rw [chi_mul_eq χ (mul_mem_of_notMem_of_index_eq_two hH h1 hc)
              (mul_mem_of_notMem_of_index_eq_two hH hc_inv h2) h12 (by group)]
          · rw [indexTwoConjChar_apply H hH c χ ⟨g₁ * g₂, h12⟩ hconj,
              chi_mul_eq χ (mul_mem_of_notMem_of_index_eq_two hH hc_inv h1)
                (mul_mem_of_notMem_of_index_eq_two hH h2 hc) hconj (by group)] }

/-- Evaluation of `indexTwoIndRep` on an element `h ∈ H`. -/
@[simp, grind =]
theorem indexTwoIndRep_apply_mem (H : Subgroup G) (hH : H.index = 2) (c : G) (hc : c ∉ H)
    (χ : H →* Eˣ) {g : G} (hg : g ∈ H) (p : E × E) :
    indexTwoIndRep H hH c hc χ g p =
      ((χ ⟨g, hg⟩ : E) * p.1, (indexTwoConjChar H hH c χ ⟨g, hg⟩ : E) * p.2) := by
  simp [indexTwoIndRep, dite_eq_left hg]

/-- Evaluation of `indexTwoIndRep` on an element `g ∉ H`. -/
theorem indexTwoIndRep_apply_notMem (H : Subgroup G) (hH : H.index = 2) (c : G) (hc : c ∉ H)
    (χ : H →* Eˣ) {g : G} (hg : g ∉ H) (hgc : g * c ∈ H) (hcg : c⁻¹ * g ∈ H) (p : E × E) :
    indexTwoIndRep H hH c hc χ g p =
      ((χ ⟨g * c, hgc⟩ : E) * p.2, (χ ⟨c⁻¹ * g, hcg⟩ : E) * p.1) := by
  simp [indexTwoIndRep, dite_eq_right hg]

/-- Evaluation of `indexTwoIndRep` at the chosen coset representative `c ∉ H`. -/
@[simp, grind =]
theorem indexTwoIndRep_apply_coset (H : Subgroup G) (hH : H.index = 2) (c : G) (hc : c ∉ H)
    (χ : H →* Eˣ) (hcc : c * c ∈ H) (p : E × E) :
    indexTwoIndRep H hH c hc χ c p = ((χ ⟨c * c, hcc⟩ : E) * p.2, p.1) := by
  rw [indexTwoIndRep_apply_notMem H hH c hc χ hc hcc (by simp [H.one_mem])]
  have h1 : (⟨c⁻¹ * c, by simp [H.one_mem]⟩ : H) = 1 := Subtype.ext (by simp)
  rw [h1, map_one, Units.val_one, one_mul]

/-- The restriction of `indexTwoIndRep` to `H` equals
`(ofLinearCharacter χ).prod (ofLinearCharacter (indexTwoConjChar H hH c χ))`. -/
theorem indexTwoIndRep_comp_subtype (H : Subgroup G) (hH : H.index = 2) (c : G) (hc : c ∉ H)
    (χ : H →* Eˣ) :
    (indexTwoIndRep H hH c hc χ).comp H.subtype =
      (ofLinearCharacter χ).prod (ofLinearCharacter (indexTwoConjChar H hH c χ)) := by
  refine MonoidHom.ext fun h ↦ LinearMap.ext fun p ↦ ?_
  ext <;> simp [ofLinearCharacter_apply]

/-- Helper: action of `g ∈ H` on `ρ c v₀` multiplies by `indexTwoConjChar H hH c χ ⟨g, hg⟩`. -/
private theorem indexTwo_apply_coset_mem {H : Subgroup G} (hH : H.index = 2)
    (ρ : Representation E G V) {v₀ : V} {χ : H →* Eˣ}
    (hχ : ∀ h : H, ρ h v₀ = (χ h : E) • v₀) (c : G) {g : G} (hg : g ∈ H) :
    ρ g (ρ c v₀) = (indexTwoConjChar H hH c χ ⟨g, hg⟩ : E) • ρ c v₀ := by
  have hconj : c⁻¹ * g * c ∈ H := (H.normal_of_index_eq_two hH).conj_mem' g hg c
  rw [← mul_apply_eq_comp, ← map_mul, show g * c = c * (c⁻¹ * g * c) by group,
    map_mul, mul_apply_eq_comp, hχ ⟨c⁻¹ * g * c, hconj⟩, map_smul,
    indexTwoConjChar_apply H hH c χ ⟨g, hg⟩ hconj]

/-- Helper: action of `g` on `v₀` when `c⁻¹ * g ∈ H` maps into `E ∙ ρ c v₀`. -/
private theorem indexTwo_apply_of_inv_mul_mem {H : Subgroup G}
    (ρ : Representation E G V) {v₀ : V} {χ : H →* Eˣ}
    (hχ : ∀ h : H, ρ h v₀ = (χ h : E) • v₀) (c g : G) (hcg : c⁻¹ * g ∈ H) :
    ρ g v₀ = (χ ⟨c⁻¹ * g, hcg⟩ : E) • ρ c v₀ := by
  conv_lhs => rw [show g = c * (c⁻¹ * g) by group]
  rw [map_mul, mul_apply_eq_comp, hχ ⟨c⁻¹ * g, hcg⟩, map_smul]

/-- If `v₀ ≠ 0` spans an `H`-eigenline with character `χ` and the conjugate character
`indexTwoConjChar H hH c χ` differs from `χ`, then `![v₀, ρ c v₀]` is linearly independent. -/
theorem linearIndependent_of_index_two_conj_ne (H : Subgroup G) (hH : H.index = 2)
    (ρ : Representation E G V) {v₀ : V} (hv₀ : v₀ ≠ 0) (χ : H →* Eˣ)
    (hχ : ∀ h : H, ρ h v₀ = (χ h : E) • v₀) {c : G}
    (hne : indexTwoConjChar H hH c χ ≠ χ) :
    LinearIndependent E ![v₀, ρ c v₀] := by
  rw [Fintype.linearIndependent_iff]
  intro f hf
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    at hf
  obtain ⟨h, hh⟩ : ∃ h : H, (indexTwoConjChar H hH c χ h : E) ≠ (χ h : E) := by
    by_contra hall; push Not at hall
    exact hne (MonoidHom.ext fun h ↦ Units.ext (hall h))
  have h1 := congrArg (ρ h) hf
  rw [map_add, map_smul, map_smul, map_zero, hχ h, indexTwo_apply_coset_mem hH ρ hχ c h.2] at h1
  have h2 := congrArg ((χ h : E) • ·) hf
  rw [smul_add, smul_smul, smul_smul, smul_zero] at h2
  have hdiff : ((indexTwoConjChar H hH c χ h : E) - (χ h : E)) • (f 1 • ρ c v₀) = 0 := by
    have hsub := congrArg₂ (· - ·) h1 h2
    simp only [sub_self, smul_smul, mul_comm (f 0), mul_comm (f 1)] at hsub
    rw [smul_smul, sub_mul, sub_smul]
    calc ((indexTwoConjChar H hH c χ h : E) * f 1) • ρ c v₀ - ((χ h : E) * f 1) • ρ c v₀
        = (((χ h : E) * f 0) • v₀ + ((indexTwoConjChar H hH c χ h : E) * f 1) • ρ c v₀) -
            (((χ h : E) * f 0) • v₀ + ((χ h : E) * f 1) • ρ c v₀) := by abel
      _ = 0 := hsub
  have hρc_ne : ρ c v₀ ≠ 0 := fun h0 ↦ hv₀ <| by
    simpa [← mul_apply_eq_comp, ← map_mul] using congrArg (ρ c⁻¹) h0
  have hf1 : f 1 = 0 :=
    (smul_eq_zero.mp ((smul_eq_zero.mp hdiff).resolve_left (sub_ne_zero.mpr hh))).resolve_right
      hρc_ne
  have hf0 : f 0 = 0 := (smul_eq_zero.mp (by simpa [hf1] using hf)).resolve_right hv₀
  intro i; fin_cases i <;> assumption

/-- The `G`-subrepresentation spanned by `v₀` and `ρ c v₀` when `H` has index `2`, `c ∉ H`,
and `v₀` is an `H`-eigenvector with character `χ`. -/
noncomputable def indexTwoSpanSubrep (H : Subgroup G) (hH : H.index = 2)
    (ρ : Representation E G V) (v₀ : V) (χ : H →* Eˣ)
    (hχ : ∀ h : H, ρ h v₀ = (χ h : E) • v₀) (c : G) (hc : c ∉ H) :
    Subrepresentation ρ where
  toSubmodule := (E ∙ v₀) ⊔ (E ∙ ρ c v₀)
  apply_mem_toSubmodule g v hv := by
    have hc_inv : c⁻¹ ∉ H := fun h ↦ hc (by simpa using H.inv_mem h)
    have hv₀_mem : v₀ ∈ (E ∙ v₀) ⊔ (E ∙ ρ c v₀) :=
      Submodule.mem_sup_left (Submodule.mem_span_singleton_self v₀)
    have hcv₀_mem : ρ c v₀ ∈ (E ∙ v₀) ⊔ (E ∙ ρ c v₀) :=
      Submodule.mem_sup_right (Submodule.mem_span_singleton_self _)
    have hmem_v₀ : ρ g v₀ ∈ (E ∙ v₀) ⊔ (E ∙ ρ c v₀) := by
      by_cases hg : g ∈ H
      · rw [show ρ g v₀ = (χ ⟨g, hg⟩ : E) • v₀ from hχ ⟨g, hg⟩]
        exact Submodule.smul_mem _ _ hv₀_mem
      · rw [indexTwo_apply_of_inv_mul_mem ρ hχ c g (mul_mem_of_notMem_of_index_eq_two hH hc_inv hg)]
        exact Submodule.smul_mem _ _ hcv₀_mem
    have hmem_cv₀ : ρ g (ρ c v₀) ∈ (E ∙ v₀) ⊔ (E ∙ ρ c v₀) := by
      by_cases hg : g ∈ H
      · rw [indexTwo_apply_coset_mem hH ρ hχ c hg]
        exact Submodule.smul_mem _ _ hcv₀_mem
      · have hgc : g * c ∈ H := mul_mem_of_notMem_of_index_eq_two hH hg hc
        rw [← mul_apply_eq_comp, ← map_mul,
          show ρ (g * c) v₀ = (χ ⟨g * c, hgc⟩ : E) • v₀ from hχ ⟨g * c, hgc⟩]
        exact Submodule.smul_mem _ _ hv₀_mem
    obtain ⟨x, hx, y, hy, rfl⟩ := Submodule.mem_sup.mp hv
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hx
    obtain ⟨b, rfl⟩ := Submodule.mem_span_singleton.mp hy
    rw [map_add, map_smul, map_smul]
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ hmem_v₀) (Submodule.smul_mem _ _ hmem_cv₀)

@[simp, grind =]
theorem toSubmodule_indexTwoSpanSubrep (H : Subgroup G) (hH : H.index = 2)
    (ρ : Representation E G V) (v₀ : V) (χ : H →* Eˣ)
    (hχ : ∀ h : H, ρ h v₀ = (χ h : E) • v₀) (c : G) (hc : c ∉ H) :
    (indexTwoSpanSubrep H hH ρ v₀ χ hχ c hc).toSubmodule = (E ∙ v₀) ⊔ (E ∙ ρ c v₀) := (rfl)

/-- **Index-Two Induction Subrepresentation Equivalence.**
When `v₀ ≠ 0` is an `H`-eigenvector with character `χ` and `χ^c ≠ χ`, the `2`-dimensional
`G`-subrepresentation `indexTwoSpanSubrep` is `G`-equivariantly isomorphic to
`indexTwoIndRep H hH c hc χ`. -/
noncomputable def indexTwoSpanEquivIndRep (H : Subgroup G) (hH : H.index = 2)
    (ρ : Representation E G V) {v₀ : V} (hv₀ : v₀ ≠ 0) (χ : H →* Eˣ)
    (hχ : ∀ h : H, ρ h v₀ = (χ h : E) • v₀) (c : G) (hc : c ∉ H)
    (hne : indexTwoConjChar H hH c χ ≠ χ) :
    (indexTwoIndRep H hH c hc χ).Equiv
      (indexTwoSpanSubrep H hH ρ v₀ χ hχ c hc).toRepresentation := by
  have hli := linearIndependent_of_index_two_conj_ne H hH ρ hv₀ χ hχ hne
  let toAmbient : (E × E) →ₗ[E] V :=
    { toFun := fun p ↦ p.1 • v₀ + p.2 • ρ c v₀
      map_add' := fun p q ↦ by simp [add_smul]; abel
      map_smul' := fun r p ↦ by simp [smul_add, smul_smul] }
  let f : (E × E) →ₗ[E] (indexTwoSpanSubrep H hH ρ v₀ χ hχ c hc).toSubmodule :=
    toAmbient.codRestrict _ fun p ↦ Submodule.add_mem _
      (Submodule.mem_sup_left (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self v₀)))
      (Submodule.mem_sup_right (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)))
  have hbij : Function.Bijective f := by
    refine ⟨fun p q hpq ↦ ?_, fun ⟨v, hv⟩ ↦ ?_⟩
    · have hval : p.1 • v₀ + p.2 • ρ c v₀ = q.1 • v₀ + q.2 • ρ c v₀ := congrArg Subtype.val hpq
      have h0 : (p.1 - q.1) • v₀ + (p.2 - q.2) • ρ c v₀ = 0 := by
        rw [sub_smul, sub_smul]
        calc p.1 • v₀ - q.1 • v₀ + (p.2 • ρ c v₀ - q.2 • ρ c v₀)
            = (p.1 • v₀ + p.2 • ρ c v₀) - (q.1 • v₀ + q.2 • ρ c v₀) := by abel
          _ = 0 := sub_eq_zero.mpr hval
      have hlin := Fintype.linearIndependent_iff.mp hli ![p.1 - q.1, p.2 - q.2]
        (by simpa [Fin.sum_univ_two] using h0)
      ext <;> [exact sub_eq_zero.mp (hlin 0); exact sub_eq_zero.mp (hlin 1)]
    · obtain ⟨x, hx, y, hy, rfl⟩ := Submodule.mem_sup.mp hv
      obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hx
      obtain ⟨b, rfl⟩ := Submodule.mem_span_singleton.mp hy
      exact ⟨(a, b), Subtype.ext rfl⟩
  refine Representation.Equiv.mk (LinearEquiv.ofBijective f hbij) fun g ↦ ?_
  have hc_inv : c⁻¹ ∉ H := fun h ↦ hc (by simpa using H.inv_mem h)
  refine LinearMap.ext fun p ↦ Subtype.ext ?_
  change (indexTwoIndRep H hH c hc χ g p).1 • v₀ + (indexTwoIndRep H hH c hc χ g p).2 • ρ c v₀ =
    ρ g (p.1 • v₀ + p.2 • ρ c v₀)
  rw [map_add, map_smul, map_smul]
  by_cases hg : g ∈ H
  · rw [indexTwoIndRep_apply_mem H hH c hc χ hg, hχ ⟨g, hg⟩,
      indexTwo_apply_coset_mem hH ρ hχ c hg, smul_smul, smul_smul, mul_comm (p.1), mul_comm (p.2)]
  · have hgc : g * c ∈ H := mul_mem_of_notMem_of_index_eq_two hH hg hc
    have hcg : c⁻¹ * g ∈ H := mul_mem_of_notMem_of_index_eq_two hH hc_inv hg
    rw [indexTwoIndRep_apply_notMem H hH c hc χ hg hgc hcg,
      indexTwo_apply_of_inv_mul_mem ρ hχ c g hcg, ← mul_apply_eq_comp, ← map_mul,
      show ρ (g * c) v₀ = (χ ⟨g * c, hgc⟩ : E) • v₀ from hχ ⟨g * c, hgc⟩,
      smul_smul, smul_smul, mul_comm (p.1), mul_comm (p.2), add_comm]

@[simp, grind =]
theorem coe_indexTwoSpanEquivIndRep_apply (H : Subgroup G) (hH : H.index = 2)
    (ρ : Representation E G V) {v₀ : V} (hv₀ : v₀ ≠ 0) (χ : H →* Eˣ)
    (hχ : ∀ h : H, ρ h v₀ = (χ h : E) • v₀) (c : G) (hc : c ∉ H)
    (hne : indexTwoConjChar H hH c χ ≠ χ) (p : E × E) :
    ((indexTwoSpanEquivIndRep H hH ρ hv₀ χ hχ c hc hne p :
      (indexTwoSpanSubrep H hH ρ v₀ χ hχ c hc).toSubmodule) : V) =
      p.1 • v₀ + p.2 • ρ c v₀ := (rfl)

/-- The `E`-dimension of `indexTwoSpanSubrep` is `2` when `v₀ ≠ 0` and `χ^c ≠ χ`. -/
theorem finrank_indexTwoSpanSubrep (H : Subgroup G) (hH : H.index = 2)
    (ρ : Representation E G V) {v₀ : V} (hv₀ : v₀ ≠ 0) (χ : H →* Eˣ)
    (hχ : ∀ h : H, ρ h v₀ = (χ h : E) • v₀) (c : G) (hc : c ∉ H)
    (hne : indexTwoConjChar H hH c χ ≠ χ) :
    Module.finrank E (indexTwoSpanSubrep H hH ρ v₀ χ hχ c hc).toSubmodule = 2 := by
  rw [← (indexTwoSpanEquivIndRep H hH ρ hv₀ χ hχ c hc hne).toLinearEquiv.finrank_eq,
    Module.finrank_prod, Module.finrank_self]

/-- **Universal Characterization of Index-Two Induced Representations.**
If `ρ'` is any representation of `G` on `W` whose restriction to an index-`2` subgroup `H`
splits as `χ ⊕ χ^c` with `χ^c ≠ χ`, then `ρ'` is `G`-equivariantly isomorphic to
`indexTwoIndRep H hH c hc χ`. -/
noncomputable def equivIndexTwoIndRepOfResEquivProd {W : Type*} [AddCommGroup W] [Module E W]
    (H : Subgroup G) (hH : H.index = 2) (c : G) (hc : c ∉ H) (χ : H →* Eˣ)
    (hne : indexTwoConjChar H hH c χ ≠ χ) (ρ' : Representation E G W)
    (eRes : Representation.Equiv (ρ'.comp H.subtype)
      ((ofLinearCharacter χ).prod (ofLinearCharacter (indexTwoConjChar H hH c χ)))) :
    ρ'.Equiv (indexTwoIndRep H hH c hc χ) := by
  let w₀ : W := eRes.symm (1, 0)
  have hw₀ : w₀ ≠ 0 := fun h0 ↦ one_ne_zero <| congrArg Prod.fst <|
    (eRes.apply_symm_apply (1, 0)).symm.trans ((congrArg eRes h0).trans (map_zero eRes))
  have hχw₀ (h : H) : ρ' h w₀ = (χ h : E) • w₀ := by
    apply eRes.toLinearEquiv.injective
    have hi := LinearMap.congr_fun (eRes.toIntertwiningMap.isIntertwining' h) w₀
    change eRes (ρ' h w₀) = eRes ((χ h : E) • w₀)
    rw [show eRes (ρ' h w₀) =
      ((ofLinearCharacter χ).prod (ofLinearCharacter (indexTwoConjChar H hH c χ))) h (eRes w₀)
      from hi, map_smul]
    ext <;> simp [w₀, ofLinearCharacter_apply]
  have hdimW : Module.finrank E W = 2 := by
    rw [eRes.toLinearEquiv.finrank_eq, Module.finrank_prod, Module.finrank_self]
  have : FiniteDimensional E W := Module.Finite.equiv eRes.toLinearEquiv.symm
  have htop : (indexTwoSpanSubrep H hH ρ' w₀ χ hχw₀ c hc).toSubmodule = ⊤ :=
    Submodule.eq_top_of_finrank_eq
      ((finrank_indexTwoSpanSubrep H hH ρ' hw₀ χ hχw₀ c hc hne).trans hdimW.symm)
  exact ((indexTwoSpanEquivIndRep H hH ρ' hw₀ χ hχw₀ c hc hne).trans
    (Representation.Equiv.mk ((LinearEquiv.ofEq _ _ htop).trans Submodule.topEquiv)
      fun _ ↦ LinearMap.ext fun _ ↦ rfl)).symm

/-- Any representation `ρ'` of `G` whose restriction to an index-`2` subgroup `H` splits as
`χ ⊕ χ^c` (with `χ^c ≠ χ`) embeds `G`-equivariantly into any representation `ρ` possessing a
nonzero `H`-eigenvector of character `χ`. -/
noncomputable def indexTwoEmbedOfResEquivProd {W : Type*} [AddCommGroup W] [Module E W]
    (H : Subgroup G) (hH : H.index = 2) (c : G) (hc : c ∉ H) (χ : H →* Eˣ)
    (hne : indexTwoConjChar H hH c χ ≠ χ) (ρ' : Representation E G W)
    (eRes : Representation.Equiv (ρ'.comp H.subtype)
      ((ofLinearCharacter χ).prod (ofLinearCharacter (indexTwoConjChar H hH c χ))))
    (ρ : Representation E G V) {v₀ : V} (hv₀ : v₀ ≠ 0)
    (hχ : ∀ h : H, ρ h v₀ = (χ h : E) • v₀) :
    IntertwiningMap ρ' ρ :=
  (indexTwoSpanSubrep H hH ρ v₀ χ hχ c hc).subtype.comp
    ((equivIndexTwoIndRepOfResEquivProd H hH c hc χ hne ρ' eRes).trans
      (indexTwoSpanEquivIndRep H hH ρ hv₀ χ hχ c hc hne)).toIntertwiningMap

/-- The embedding `indexTwoEmbedOfResEquivProd` is injective. -/
theorem indexTwoEmbedOfResEquivProd_injective {W : Type*} [AddCommGroup W] [Module E W]
    (H : Subgroup G) (hH : H.index = 2) (c : G) (hc : c ∉ H) (χ : H →* Eˣ)
    (hne : indexTwoConjChar H hH c χ ≠ χ) (ρ' : Representation E G W)
    (eRes : Representation.Equiv (ρ'.comp H.subtype)
      ((ofLinearCharacter χ).prod (ofLinearCharacter (indexTwoConjChar H hH c χ))))
    (ρ : Representation E G V) {v₀ : V} (hv₀ : v₀ ≠ 0)
    (hχ : ∀ h : H, ρ h v₀ = (χ h : E) • v₀) :
    Function.Injective (indexTwoEmbedOfResEquivProd H hH c hc χ hne ρ' eRes ρ hv₀ hχ) :=
  (Subrepresentation.subtype_injective _).comp
    ((equivIndexTwoIndRepOfResEquivProd H hH c hc χ hne ρ' eRes).trans
      (indexTwoSpanEquivIndRep H hH ρ hv₀ χ hχ c hc hne)).toLinearEquiv.injective

/-- On the index-`2` subgroup `H`, the determinant character of `indexTwoIndRep H hH c hc χ`
equals `χ * indexTwoConjChar H hH c χ`. -/
theorem detChar_indexTwoIndRep_comp_subtype (H : Subgroup G) (hH : H.index = 2) (c : G)
    (hc : c ∉ H) (χ : H →* Eˣ) :
    (indexTwoIndRep H hH c hc χ).detChar.comp H.subtype = χ * indexTwoConjChar H hH c χ := by
  rw [← detChar_comp, indexTwoIndRep_comp_subtype, detChar_prod, detChar_ofLinearCharacter,
    detChar_ofLinearCharacter]

end IndexTwoInduction

section ExteriorPowerDetCompatibility

variable {R G M N : Type*} [CommRing R] [Group G] [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N]

/-- **Direct-sum top exterior power determinant compatibility.**
Given `Fin m`- and `Fin n`-bases `bM` and `bN` of `M` and `N`, the top exterior power of the
direct sum `ρ.prod σ` is `R[G]`-equivariantly isomorphic to the tensor product of the top exterior
powers `(ρ.exteriorPower m).tprod (σ.exteriorPower n)`. -/
noncomputable def exteriorPowerTopProdEquivTprod {m n : ℕ}
    (ρ : Representation R G M) (σ : Representation R G N)
    (bM : Module.Basis (Fin m) R M) (bN : Module.Basis (Fin n) R N) :
    ((ρ.prod σ).exteriorPower (m + n)).Equiv ((ρ.exteriorPower m).tprod (σ.exteriorPower n)) := by
  have : Module.Free R M := Module.Free.of_basis bM
  have : Module.Finite R M := Module.Finite.of_basis bM
  have : Module.Free R N := Module.Free.of_basis bN
  have : Module.Finite R N := Module.Finite.of_basis bN
  have hdet : (ρ.prod σ).detRep = charTwist ρ.detChar σ.detRep := by
    rw [detRep_def, detChar_prod, detRep_def, ← charTwist_trivial, ← charTwist_trivial,
      charTwist_charTwist]
  let e1 := (ρ.prod σ).exteriorPowerTopEquivDetRep ((bM.prod bN).reindex finSumFinEquiv)
  let e2 : (ρ.prod σ).detRep.Equiv (ρ.detRep.tprod σ.detRep) :=
    (Representation.Equiv.mk (LinearEquiv.refl R R) fun g ↦ by rw [hdet]; rfl).trans
      (tprodEquivCharTwist ρ.detChar σ.detRep).symm
  let eM := (ρ.exteriorPowerTopEquivDetRep bM).symm
  let eN := (σ.exteriorPowerTopEquivDetRep bN).symm
  refine e1.trans (e2.trans (Representation.Equiv.mk
    (TensorProduct.congr eM.toLinearEquiv eN.toLinearEquiv) fun g ↦
      TensorProduct.ext' fun r s ↦ ?_))
  have h1 : eM.toLinearEquiv (ρ.detRep g r) = (ρ.exteriorPower m) g (eM.toLinearEquiv r) :=
    LinearMap.congr_fun (eM.toIntertwiningMap.isIntertwining' g) r
  have h2 : eN.toLinearEquiv (σ.detRep g s) = (σ.exteriorPower n) g (eN.toLinearEquiv s) :=
    LinearMap.congr_fun (eN.toIntertwiningMap.isIntertwining' g) s
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, TensorProduct.congr_tmul, tprod_apply,
    TensorProduct.map_tmul, h1, h2]

/-- **Character-twist top exterior power compatibility.**
Given a `Fin m`-basis `b` of `M` and a linear character `χ : G →* Rˣ`, the `m`-th exterior power
of `charTwist χ ρ` is `R[G]`-equivariantly isomorphic to `charTwist (χ ^ m) (ρ.exteriorPower m)`. -/
noncomputable def exteriorPowerTopCharTwistEquiv {m : ℕ}
    (χ : G →* Rˣ) (ρ : Representation R G M) (b : Module.Basis (Fin m) R M) :
    ((charTwist χ ρ).exteriorPower m).Equiv (charTwist (χ ^ m) (ρ.exteriorPower m)) := by
  have : Module.Free R M := Module.Free.of_basis b
  have : Module.Finite R M := Module.Finite.of_basis b
  have hdet : (charTwist χ ρ).detRep = charTwist (χ ^ m) ρ.detRep := by
    rcases subsingleton_or_nontrivial R with hR | hR
    · exact MonoidHom.ext fun _ ↦ LinearMap.ext fun _ ↦ Subsingleton.elim _ _
    · rw [detRep_def, detChar_charTwist, Module.finrank_eq_card_basis b, Fintype.card_fin,
        detRep_def, ← charTwist_trivial, ← charTwist_trivial, charTwist_charTwist]
  let eM := (ρ.exteriorPowerTopEquivDetRep b).symm
  refine ((charTwist χ ρ).exteriorPowerTopEquivDetRep b).trans
    ((Representation.Equiv.mk (LinearEquiv.refl R R) fun g ↦ by rw [hdet]; rfl).trans
      (Representation.Equiv.mk eM.toLinearEquiv fun g ↦ LinearMap.ext fun r ↦ ?_))
  have h := LinearMap.congr_fun (eM.toIntertwiningMap.isIntertwining' g) r
  simp only [LinearMap.comp_apply, charTwist_apply, LinearMap.smul_apply, map_smul]
  exact congrArg (((χ ^ m) g : R) • ·) h

/-- **Contragredient-dual top exterior power determinant compatibility.**
Given a `Fin m`-basis `b` of `M`, the `m`-th exterior power of `ρ.dual` is `R[G]`-equivariantly
isomorphic to `ofLinearCharacter (ρ.detChar)⁻¹`. -/
noncomputable def exteriorPowerTopDualEquiv {m : ℕ}
    (ρ : Representation R G M) (b : Module.Basis (Fin m) R M) :
    (ρ.dual.exteriorPower m).Equiv (ofLinearCharacter (ρ.detChar)⁻¹) := by
  have : Module.Free R M := Module.Free.of_basis b
  have : Module.Finite R M := Module.Finite.of_basis b
  have hdet : ρ.dual.detRep = ofLinearCharacter (ρ.detChar)⁻¹ := by rw [detRep_def, detChar_dual]
  exact (ρ.dual.exteriorPowerTopEquivDetRep b.dualBasis).trans
    (Representation.Equiv.mk (LinearEquiv.refl R R) fun g ↦ by rw [hdet]; rfl)

end ExteriorPowerDetCompatibility

end Representation

/-! ### 3. Conjugate-Eigenvalue Elementary Symmetric Determinant Identities -/

namespace Fin

section ElementarySymmetric

variable {R : Type*} [CommRing R]

/-- The `r`-th elementary symmetric sum of a `g`-tuple `α : Fin g → R`, defined via
`Finset.powersetCard r Finset.univ`. -/
def elemSymm (r : ℕ) {g : ℕ} (α : Fin g → R) : R :=
  ∑ s ∈ (Finset.univ : Finset (Fin g)).powersetCard r, ∏ j ∈ s, α j

/-- Definitional expansion of `Fin.elemSymm`. -/
theorem elemSymm_def (r : ℕ) {g : ℕ} (α : Fin g → R) :
    elemSymm r α = ∑ s ∈ (Finset.univ : Finset (Fin g)).powersetCard r, ∏ j ∈ s, α j := (rfl)

/-- The `0`-th elementary symmetric sum is `1`. -/
@[simp, grind =]
theorem elemSymm_zero {g : ℕ} (α : Fin g → R) : elemSymm 0 α = 1 := by
  simp [elemSymm_def]

/-- The `g`-th elementary symmetric sum of a `g`-tuple is the full product `∏ j, α j`. -/
@[simp, grind =]
theorem elemSymm_self {g : ℕ} (α : Fin g → R) : elemSymm g α = ∏ j : Fin g, α j := by
  rw [elemSymm_def]
  have h : (Finset.univ : Finset (Fin g)).powersetCard g = {Finset.univ} := by
    ext s
    simp only [Finset.mem_powersetCard, Finset.subset_univ, true_and, Finset.mem_singleton]
    exact ⟨fun hs ↦ Finset.eq_univ_of_card s (by simpa using hs), fun hs ↦ by simp [hs]⟩
  rw [h, Finset.sum_singleton]

/-- When `g < r`, the `r`-th elementary symmetric sum of a `g`-tuple vanishes. -/
theorem elemSymm_eq_zero_of_lt {r g : ℕ} (hr : g < r) (α : Fin g → R) : elemSymm r α = 0 := by
  rw [elemSymm_def, Finset.powersetCard_eq_empty.mpr (by simpa using hr), Finset.sum_empty]

/-- Connection between `Fin.elemSymm` and Mathlib's `Multiset.esymm`. -/
theorem elemSymm_eq_multiset_esymm (r : ℕ) {g : ℕ} (α : Fin g → R) :
    elemSymm r α = ((Finset.univ : Finset (Fin g)).val.map α).esymm r := by
  rw [elemSymm_def, Finset.esymm_map_val]

/-- **Conjugate-Eigenvalue Elementary Symmetric Identity.**
If `α, β : Fin g → R` satisfy `α j * β j = q` for every `j` and `r ≤ g`, then
`Fin.elemSymm r α * q ^ (g - r) = (∏ j, α j) * Fin.elemSymm (g - r) β`. -/
theorem elemSymm_mul_pow_eq_prod_mul_elemSymm {r g : ℕ} (hr : r ≤ g) {q : R}
    {α β : Fin g → R} (hαβ : ∀ j : Fin g, α j * β j = q) :
    elemSymm r α * q ^ (g - r) = (∏ j : Fin g, α j) * elemSymm (g - r) β := by
  rw [elemSymm_def, elemSymm_def, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_bij (fun s _ ↦ sᶜ) ?_ ?_ ?_ ?_
  · intro s hs
    rw [Finset.mem_powersetCard] at hs ⊢
    exact ⟨Finset.subset_univ _, by rw [Finset.card_compl, Fintype.card_fin, hs.2]⟩
  · intro s₁ _ s₂ _ h; exact compl_injective h
  · intro t ht
    rw [Finset.mem_powersetCard] at ht
    refine ⟨tᶜ, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ?_⟩, compl_compl t⟩
    rw [Finset.card_compl, Fintype.card_fin, ht.2]; omega
  · intro s hs
    rw [Finset.mem_powersetCard] at hs
    have hcard : sᶜ.card = g - r := by rw [Finset.card_compl, Fintype.card_fin, hs.2]
    have hq : q ^ (g - r) = ∏ j ∈ sᶜ, (α j * β j) := by
      rw [← hcard, ← Finset.prod_const]
      exact Finset.prod_congr rfl fun j _ ↦ (hαβ j).symm
    rw [hq, Finset.prod_mul_distrib, ← mul_assoc, Finset.prod_mul_prod_compl]

/-- **Quotient Form over a Field.**
If `α, β : Fin g → K` satisfy `α j * β j = q` with `q ≠ 0` and `Fin.elemSymm (g - r) β ≠ 0`
for `r ≤ g`, then `(∏ j, α j) * q⁻¹ ^ (g - r) = Fin.elemSymm r α / Fin.elemSymm (g - r) β`. -/
theorem prod_mul_inv_pow_eq_elemSymm_div {K : Type*} [Field K] {r g : ℕ} (hr : r ≤ g)
    {q : K} (hq : q ≠ 0) {α β : Fin g → K} (hαβ : ∀ j : Fin g, α j * β j = q)
    (hβ : elemSymm (g - r) β ≠ 0) :
    (∏ j : Fin g, α j) * q⁻¹ ^ (g - r) = elemSymm r α / elemSymm (g - r) β := by
  have h := elemSymm_mul_pow_eq_prod_mul_elemSymm hr hαβ
  have hqp : q ^ (g - r) ≠ 0 := pow_ne_zero _ hq
  rw [inv_pow, eq_div_iff hβ]
  calc (∏ j : Fin g, α j) * (q ^ (g - r))⁻¹ * elemSymm (g - r) β
      = ((∏ j : Fin g, α j) * elemSymm (g - r) β) * (q ^ (g - r))⁻¹ := by ring
    _ = (elemSymm r α * q ^ (g - r)) * (q ^ (g - r))⁻¹ := by rw [h]
    _ = elemSymm r α := mul_inv_cancel_right₀ hqp _

/-- The `r`-th coefficient of the reverse characteristic polynomial
`∏ j : Fin g, (1 - C (α j) * X)` is `(-1) ^ r * Fin.elemSymm r α`. -/
theorem coeff_prod_one_sub_C_mul_X {g : ℕ} (α : Fin g → R) (r : ℕ) :
    (∏ j : Fin g, (1 - Polynomial.C (α j) * Polynomial.X)).coeff r = (-1) ^ r * elemSymm r α := by
  suffices h : ∀ (s : Finset (Fin g)) (k : ℕ),
      (∏ j ∈ s, (1 - Polynomial.C (α j) * Polynomial.X)).coeff k =
        (-1) ^ k * ∑ t ∈ s.powersetCard k, ∏ j ∈ t, α j by
    simpa [elemSymm_def] using h Finset.univ r
  classical
  intro s
  induction s using Finset.induction_on with
  | empty =>
    intro k
    cases k with
    | zero => simp
    | succ k =>
      have hempty : (∅ : Finset (Fin g)).powersetCard (k + 1) = ∅ :=
        Finset.powersetCard_eq_empty.mpr (by simp)
      simp [Polynomial.coeff_one, hempty]
  | insert a s ha ih =>
    intro k
    rw [Finset.prod_insert ha, sub_mul, one_mul, Polynomial.coeff_sub,
      show Polynomial.C (α a) * Polynomial.X * ∏ j ∈ s, (1 - Polynomial.C (α j) * Polynomial.X) =
        Polynomial.C (α a) * (Polynomial.X * ∏ j ∈ s, (1 - Polynomial.C (α j) * Polynomial.X))
        by ring,
      Polynomial.coeff_C_mul]
    cases k with
    | zero =>
      rw [Polynomial.coeff_X_mul_zero, mul_zero, sub_zero, ih 0]; simp
    | succ k =>
      rw [Polynomial.coeff_X_mul, ih (k + 1), ih k, Finset.powersetCard_succ_insert ha,
        Finset.sum_union]
      · rw [Finset.sum_image (fun t₁ ht₁ t₂ ht₂ h ↦ by
            have h1 : a ∉ t₁ := fun hm ↦ ha ((Finset.mem_powersetCard.mp ht₁).1 hm)
            have h2 : a ∉ t₂ := fun hm ↦ ha ((Finset.mem_powersetCard.mp ht₂).1 hm)
            simpa [Finset.erase_insert h1, Finset.erase_insert h2] using
              congrArg (fun u ↦ u.erase a) h)]
        have hprod : ∑ t ∈ s.powersetCard k, ∏ j ∈ insert a t, α j =
            α a * ∑ t ∈ s.powersetCard k, ∏ j ∈ t, α j := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun t ht ↦ ?_
          rw [Finset.prod_insert (fun hm ↦ ha ((Finset.mem_powersetCard.mp ht).1 hm))]
        rw [hprod, mul_add, show (-1 : R) ^ (k + 1) = -((-1 : R) ^ k) by rw [pow_succ]; ring]
        ring
      · rw [Finset.disjoint_left]
        intro t ht1 ht2
        rw [Finset.mem_powersetCard] at ht1
        rw [Finset.mem_image] at ht2
        obtain ⟨u, _, rfl⟩ := ht2
        exact ha (ht1.1 (Finset.mem_insert_self a u))

end ElementarySymmetric

end Fin

/-! ### 4. Nontrivial Witnesses -/

namespace Representation

private theorem fact_not_isSquare_neg_one_rat : Fact (¬ IsSquare (-1 : ℚ)) :=
  ⟨fun ⟨r, hr⟩ ↦ by linarith [mul_self_nonneg r]⟩

/-- **Nontrivial witness for `galoisMatrixSplittingEquiv`:**
On `F = ℚ`, `L = QuadraticAlgebra ℚ (-1) 0` (the Gaussian rational field `ℚ[i]` of degree `2`),
with the regular matrix embedding `a + b i ↦ [[a, -b], [b, a]]` into `M_2(ℚ)` and `V = ℚ`,
`galoisMatrixSplittingEquiv` yields an explicit `L`-equivariant isomorphism between
`(trivial ℚ PUnit ℚ).baseChange L` and `galoisEigenspaceRep` of dimension `1`. -/
theorem galoisMatrixSplittingEquiv_rat_gaussian_witness :
    ∃ (_ : Fact (¬ IsSquare (-1 : ℚ))),
      let L := QuadraticAlgebra ℚ (-1) 0
      ∃ (ι : L →ₐ[ℚ] Matrix (Fin 2) (Fin 2) ℚ),
        Nonempty (((trivial ℚ PUnit.{1} ℚ).baseChange L).Equiv
          (galoisEigenspaceRep (trivial ℚ PUnit.{1} ℚ) ι (AlgEquiv.refl : L ≃ₐ[ℚ] L))) ∧
        Module.finrank L (galoisEigenspace (V := ℚ) ι (AlgEquiv.refl : L ≃ₐ[ℚ] L)) = 1 := by
  have hfact : Fact (¬ IsSquare (-1 : ℚ)) := fact_not_isSquare_neg_one_rat
  have hfin : Module.finrank ℚ (QuadraticAlgebra ℚ (-1) 0) = 2 :=
    QuadraticAlgebra.finrank_eq_two (-1 : ℚ) 0
  have : Algebra.IsQuadraticExtension ℚ (QuadraticAlgebra ℚ (-1) 0) := ⟨hfin⟩
  have : IsGalois ℚ (QuadraticAlgebra ℚ (-1) 0) :=
    Algebra.IsQuadraticExtension.isGalois ℚ (QuadraticAlgebra ℚ (-1) 0)
  let ι : QuadraticAlgebra ℚ (-1) 0 →ₐ[ℚ] Matrix (Fin 2) (Fin 2) ℚ :=
    { toFun := fun z ↦ Matrix.of fun i j ↦
        match i, j with
        | 0, 0 => z.re
        | 0, 1 => -z.im
        | 1, 0 => z.im
        | 1, 1 => z.re
      map_one' := by
        ext i j; fin_cases i <;> fin_cases j <;>
          simp [QuadraticAlgebra.re_one, QuadraticAlgebra.im_one]
      map_mul' := fun z w ↦ by
        ext i j; fin_cases i <;> fin_cases j <;>
          (simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
            QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul]; ring)
      map_zero' := by
        ext i j; fin_cases i <;> fin_cases j <;> simp
      map_add' := fun z w ↦ by
        ext i j; fin_cases i <;> fin_cases j <;>
          simp [QuadraticAlgebra.re_add, QuadraticAlgebra.im_add, add_comm]
      commutes' := fun r ↦ by
        ext i j; fin_cases i <;> fin_cases j <;>
          simp [Algebra.algebraMap_eq_smul_one] }
  refine ⟨hfact, ι, ⟨galoisMatrixSplittingEquiv hfin (trivial ℚ PUnit.{1} ℚ) ι AlgEquiv.refl⟩, ?_⟩
  rw [finrank_galoisEigenspace hfin ι AlgEquiv.refl, Module.finrank_self]

end Representation

namespace Fin

/-- **Nontrivial witness for `Fin.elemSymm_mul_pow_eq_prod_mul_elemSymm` (`g = 3, r = 2`):**
For `α = ![2, 3, 5]`, `β = ![15, 10, 6]`, and `q = 30` in `ℚ`, `α j * β j = 30` for all `j`,
`Fin.elemSymm 2 α = 31`, `Fin.elemSymm 1 β = 31`, and
`Fin.elemSymm 2 α * 30 ^ 1 = (∏ j, α j) * Fin.elemSymm 1 β = 930`. -/
theorem elemSymm_mul_pow_eq_prod_mul_elemSymm_witness :
    let α : Fin 3 → ℚ := ![2, 3, 5]
    let β : Fin 3 → ℚ := ![15, 10, 6]
    (∀ j : Fin 3, α j * β j = 30) ∧
      elemSymm 2 α * (30 : ℚ) ^ (3 - 2) = (∏ j : Fin 3, α j) * elemSymm (3 - 2) β ∧
      elemSymm 2 α * (30 : ℚ) ^ (3 - 2) = 930 := by
  refine ⟨fun j ↦ by fin_cases j <;> norm_num, ?_, ?_⟩
  · exact elemSymm_mul_pow_eq_prod_mul_elemSymm (by omega) (fun j ↦ by fin_cases j <;> norm_num)
  · simp only [elemSymm_def]
    decide +kernel

end Fin

end
