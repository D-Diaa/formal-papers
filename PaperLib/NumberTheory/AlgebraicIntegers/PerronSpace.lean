module

public import PaperLib.LinearAlgebra.Matrix.CompanionMatrix
public import PaperLib.NumberTheory.AlgebraicIntegers.PisotSalem
public import Mathlib.NumberTheory.NumberField.Basic
public import Mathlib.Topology.Algebra.Module.ModuleTopology

import Mathlib.RingTheory.Discriminant
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Perron Space, Companion Multiplication, Conjugate Evaluations, and Invariant Perron Cones

This module develops the linear-algebraic, Galois-conjugate, topological, and invariant-cone
foundations over `ℝ ⊗[ℚ] ℚ⟮β⟯` for algebraic and Perron numbers `β : ℝ`:

1. **Companion matrix action (`NumberField.tensorPowerBasisCoord_mul_gen`)**: defines
   `NumberField.PerronField β := ℚ⟮β⟯`, `NumberField.PerronSpace β := ℝ ⊗[ℚ] ℚ⟮β⟯`, the
   base-changed power basis `NumberField.tensorPowerBasis`, and identifies left multiplication by
   `1 ⊗ₜ[ℚ] ⟨β, _⟩` on `ℝ ⊗[ℚ] ℚ⟮β⟯` with
   `((Matrix.companion (minpoly ℚ β).natDegree (minpoly ℚ β)).map (algebraMap ℚ ℝ))`
   (whose characteristic polynomial is `minpoly ℚ β` by `Matrix.charpoly_companion`).
2. **Perron space & conjugate evaluations**: defines the dominant real evaluation
   `NumberField.PerronSpace.domEval`, conjugate evaluations `NumberField.PerronSpace.conjEval`, the
   product `NumberField.perronConjPi` (proved injective via `Algebra.discr`, with positive lower
   bound `NumberField.exists_pos_bound_perronConjPi`), `NumberField.embedQ`, `NumberField.embedO`,
   `NumberField.perronAlgInt`, density of `1 ⊗ₜ ℚ⟮β⟯`, and projective density of `𝓞 ℚ⟮β⟯` in
   `NumberField.PerronSpace β`.
3. **Invariant Perron cone & dominant eigenvector**: defines `NumberField.perronOpenConeSet β`,
   `NumberField.perronOpenCone β`, `NumberField.perronClosedConeSet β`,
   `NumberField.perronClosedCone β`, `NumberField.perronSlice β`, `NumberField.perronClosedSlice β`,
   and the explicit dominant eigenvector `NumberField.perronEigenvector hβ` via
   `(minpoly ℚ β) / (X - C β)`, proving openness of `NumberField.perronOpenConeSet β`, compactness
   of `NumberField.perronClosedSlice β`, and strict cone contraction
   `(1 ⊗ₜ ⟨β, _⟩) * v ∈ NumberField.perronOpenConeSet β` for all nonzero
   `v ∈ NumberField.perronClosedCone β`.

## Main declarations

* `NumberField.tensorPowerBasis`, `NumberField.tensorPowerBasisCoord`,
  `NumberField.tensorPowerBasisCoord_mul_gen`.
* `NumberField.PerronField`, `NumberField.PerronSpace`,
  `NumberField.PerronField.domComplexAlgHom`, `NumberField.PerronSpace.domEval`,
  `NumberField.PerronSpace.conjEval`, `NumberField.perronConjPi`,
  `NumberField.perronConjPi_injective`, `NumberField.exists_pos_bound_perronConjPi`,
  `NumberField.embedQ`, `NumberField.embedO`, `NumberField.perronAlgInt`,
  `NumberField.denseRange_embedQ`, `NumberField.exists_pos_nat_smul_mem_range_embedO`,
  `NumberField.exists_mem_inv_nat_smul_embedO_of_isOpen`.
* `NumberField.perronOpenConeSet`, `NumberField.perronOpenCone`,
  `NumberField.perronClosedConeSet`, `NumberField.perronClosedCone`,
  `NumberField.perronSlice`, `NumberField.perronClosedSlice`, `NumberField.perronEigenvector`,
  `NumberField.perronOpenConeSet_isOpen`, `NumberField.perronClosedSlice_isCompact`,
  `NumberField.mul_gen_mem_perronOpenConeSet_of_mem_perronClosedCone`.

`\label{sec:perron-space}`; Lind, *Ergodic Theory Dynam. Systems* 4 (1984, 283–300; Lind–Marcus,
*An Introduction to Symbolic Dynamics and Coding*, 2nd ed., Cambridge Univ. Press, 2021, §11.1):
- `\label{lem:perron-space-companion-mult}`: `NumberField.PerronField`,
  `NumberField.PerronSpace`, `NumberField.tensorPowerBasis`, `NumberField.tensorPowerBasisCoord`,
  `NumberField.tensorPowerBasisCoord_tmul`, `NumberField.tensorPowerBasisCoord_mul_gen`,
  `NumberField.tensorPowerBasisCoord_mul_gen_embedQ`.
- `\label{def:perron-space-open-cone}`: `NumberField.PerronField.domComplexAlgHom`,
  `NumberField.PerronField.domComplexAlgHom_def`, `NumberField.PerronField.domComplexAlgHom_apply`,
  `NumberField.PerronSpace.domEval`, `NumberField.PerronSpace.domEval_def`,
  `NumberField.PerronSpace.domEval_tmul`, `NumberField.PerronSpace.conjEval`,
  `NumberField.PerronSpace.conjEval_def`, `NumberField.PerronSpace.conjEval_tmul`,
  `NumberField.PerronSpace.conjEval_domComplexAlgHom`, `NumberField.perronConjPi`,
  `NumberField.perronConjPi_apply`, `NumberField.embedQ`, `NumberField.embedQ_apply`,
  `NumberField.domEval_embedQ`, `NumberField.conjEval_embedQ`, `NumberField.embedO`,
  `NumberField.embedO_apply`, `NumberField.domEval_embedO`, `NumberField.conjEval_embedO`,
  `NumberField.perronAlgInt`, `NumberField.coe_perronAlgInt`, `NumberField.coe_coe_perronAlgInt`,
  `NumberField.embedO_perronAlgInt`, `NumberField.PerronSpace.instTopologicalSpace`,
  `NumberField.PerronSpace.instIsModuleTopology`, `NumberField.PerronSpace.instContinuousAdd`,
  `NumberField.perronOpenConeSet`, `NumberField.mem_perronOpenConeSet_iff`,
  `NumberField.perronOpenCone`, `NumberField.mem_perronOpenCone_iff`,
  `NumberField.perronClosedConeSet`, `NumberField.mem_perronClosedConeSet_iff`,
  `NumberField.perronClosedCone`, `NumberField.mem_perronClosedCone_iff`,
  `NumberField.perronSlice`, `NumberField.perronClosedSlice`, `NumberField.mem_perronSlice_iff`,
  `NumberField.mem_perronClosedSlice_iff`, `NumberField.perronEigenvector`.
- `\label{prop:perron-space-open-cone}`: `Real.IsPerron.isAlgebraic`,
  `NumberField.numberField_perronField`, `NumberField.perronConjPi_injective`,
  `NumberField.embedQ_injective`, `NumberField.embedO_injective`,
  `NumberField.perronAlgInt_ne_zero`,
  `NumberField.continuous_domEval`, `NumberField.continuous_conjEval`,
  `NumberField.tensorPowerBasisContinuousEquiv`, `NumberField.exists_pos_bound_perronConjPi`,
  `NumberField.exists_pos_nat_smul_mem_range_embedO`, `NumberField.denseRange_embedQ`,
  `NumberField.exists_mem_inv_nat_smul_embedO_of_isOpen`,
  `NumberField.zero_notMem_perronOpenConeSet`, `NumberField.perronOpenConeSet_add_mem`,
  `NumberField.perronOpenConeSet_smul_mem`, `NumberField.perronOpenCone_le_perronClosedCone`,
  `NumberField.domEval_pos_of_mem_perronClosedCone`,
  `NumberField.one_tmul_one_mem_perronClosedSlice`, `NumberField.perronOpenConeSet_isOpen`,
  `NumberField.perronClosedSlice_isCompact`, `NumberField.domEval_perronEigenvector`,
  `NumberField.conjEval_perronEigenvector_ne`, `NumberField.perronEigenvector_mem_perronSlice`,
  `NumberField.perronEigenvector_mem_perronOpenConeSet`, `NumberField.mul_gen_perronEigenvector`,
  `NumberField.eq_perronEigenvector`, `NumberField.norm_algHom_gen_lt`,
  `NumberField.mul_gen_mem_perronOpenConeSet_of_mem_perronClosedCone`.

Working in invariant conjugate coordinates `(domEval, conjEval)` handles all degrees `d ≥ 1`
uniformly without assuming real eigenvectors or polyhedral cross-sections for `perronOpenCone`.
-/

@[expose] public section


open PaperLib
open scoped BigOperators TensorProduct Pointwise Topology NumberField
open Polynomial Module

namespace Real.IsPerron

/-- If `β : ℝ` is a Perron number, then `β` is algebraic over `ℚ`. -/
theorem isAlgebraic {β : ℝ} (hβ : β.IsPerron) : IsAlgebraic ℚ β :=
  hβ.isIntegral.tower_top.isAlgebraic

end Real.IsPerron

namespace NumberField

/-! ### Power-Basis Companion Multiplication -/

section PowerBasisMult

/-- The Perron field `ℚ⟮β⟯` associated to `β : ℝ`. -/
noncomputable abbrev PerronField (β : ℝ) : IntermediateField ℚ ℝ :=
  IntermediateField.adjoin ℚ ({β} : Set ℝ)

/-- The Perron real vector space `V_β := ℝ ⊗[ℚ] ℚ⟮β⟯`. -/
noncomputable abbrev PerronSpace (β : ℝ) : Type :=
  ℝ ⊗[ℚ] PerronField β

/-- The canonical `ℝ`-basis `1 ⊗ₜ pb.basis` of `PerronSpace β` when `β : ℝ` is algebraic over `ℚ`,
where `pb := IntermediateField.adjoin.powerBasis hβ.isIntegral`. -/
noncomputable def tensorPowerBasis {β : ℝ} (hβ : IsAlgebraic ℚ β) :
    Basis (Fin (minpoly ℚ β).natDegree) ℝ (PerronSpace β) :=
  ((IntermediateField.adjoin.powerBasis hβ.isIntegral).basis.baseChange ℝ).reindex
    (finCongr (IntermediateField.adjoin.powerBasis_dim hβ.isIntegral))

/-- Coordinate equivalence `PerronSpace β ≃ₗ[ℝ] (Fin (minpoly ℚ β).natDegree → ℝ)` with respect
to `tensorPowerBasis hβ`. -/
noncomputable def tensorPowerBasisCoord {β : ℝ} (hβ : IsAlgebraic ℚ β) :
    PerronSpace β ≃ₗ[ℝ] (Fin (minpoly ℚ β).natDegree → ℝ) :=
  (tensorPowerBasis hβ).equivFun

/-- Coordinate formula for `tensorPowerBasisCoord hβ` on elementary tensors `r ⊗ₜ x`. -/
@[simp]
theorem tensorPowerBasisCoord_tmul {β : ℝ} (hβ : IsAlgebraic ℚ β) (r : ℝ)
    (x : PerronField β) (i : Fin (minpoly ℚ β).natDegree) :
    tensorPowerBasisCoord hβ (r ⊗ₜ[ℚ] x) i =
      ((IntermediateField.adjoin.powerBasis hβ.isIntegral).basis.repr x
        ((finCongr (IntermediateField.adjoin.powerBasis_dim hβ.isIntegral)).symm i) : ℝ) * r := by
  rw [tensorPowerBasisCoord, Basis.equivFun_apply, tensorPowerBasis, Basis.repr_reindex_apply,
    Basis.baseChange_repr_tmul, Rat.smul_def, mul_comm]

/-- Multiplication by `1 ⊗ₜ[ℚ] IntermediateField.AdjoinSimple.gen ℚ β` on `PerronSpace β`
corresponds under `tensorPowerBasisCoord hβ` to
`((Matrix.companion (minpoly ℚ β).natDegree (minpoly ℚ β)).map (algebraMap ℚ ℝ)).mulVec`. -/
theorem tensorPowerBasisCoord_mul_gen {β : ℝ} (hβ : IsAlgebraic ℚ β) (v : PerronSpace β) :
    tensorPowerBasisCoord hβ ((1 ⊗ₜ[ℚ] IntermediateField.AdjoinSimple.gen ℚ β) * v) =
      ((Matrix.companion (minpoly ℚ β).natDegree (minpoly ℚ β)).map (algebraMap ℚ ℝ)).mulVec
        (tensorPowerBasisCoord hβ v) := by
  let pb := IntermediateField.adjoin.powerBasis hβ.isIntegral
  have hdim : pb.dim = (minpoly ℚ β).natDegree :=
    IntermediateField.adjoin.powerBasis_dim hβ.isIntegral
  let e : Fin pb.dim ≃ Fin (minpoly ℚ β).natDegree := finCongr hdim
  have h_entry : ∀ i j : Fin (minpoly ℚ β).natDegree,
      (tensorPowerBasis hβ).repr
        (((1 : ℝ) ⊗ₜ[ℚ] IntermediateField.AdjoinSimple.gen ℚ β) * tensorPowerBasis hβ j) i =
        ((Matrix.companion (minpoly ℚ β).natDegree (minpoly ℚ β)).map (algebraMap ℚ ℝ)) i j := by
    intro i j
    rw [tensorPowerBasis, Basis.repr_reindex_apply, Basis.reindex_apply, Basis.baseChange_apply,
      Algebra.TensorProduct.tmul_mul_tmul, one_mul, Basis.baseChange_repr_tmul, Rat.smul_def,
      mul_one, Matrix.map_apply, Matrix.companion_apply]
    have hpb :
        (pb.basis.repr (IntermediateField.AdjoinSimple.gen ℚ β * pb.basis (e.symm j)))
          (e.symm i) =
          Algebra.leftMulMatrix pb.basis pb.gen (e.symm i) (e.symm j) := by
      rw [Algebra.leftMulMatrix_eq_repr_mul, IntermediateField.adjoin.powerBasis_gen]
    rw [hpb, pb.leftMulMatrix, pb.minpolyGen_eq, IntermediateField.adjoin.powerBasis_gen,
      IntermediateField.minpoly_gen, Matrix.of_apply]
    have hi : ((e.symm i : Fin pb.dim) : ℕ) = (i : ℕ) := rfl
    have hj : ((e.symm j : Fin pb.dim) : ℕ) = (j : ℕ) := rfl
    rw [hi, hj, hdim]
    by_cases hlt : (j : ℕ) + 1 < (minpoly ℚ β).natDegree
    · by_cases hij : (i : ℕ) = (j : ℕ) + 1 <;> simp [hlt, hlt.ne, hij]
    · have heq : (j : ℕ) + 1 = (minpoly ℚ β).natDegree := Nat.le_antisymm j.isLt (Nat.not_lt.mp hlt)
      simp [heq]
  have hv : v = ∑ j, tensorPowerBasisCoord hβ v j • tensorPowerBasis hβ j :=
    ((tensorPowerBasis hβ).sum_repr v).symm
  ext i
  change (tensorPowerBasis hβ).repr
      (((1 : ℝ) ⊗ₜ[ℚ] IntermediateField.AdjoinSimple.gen ℚ β) * v) i = _
  nth_rw 1 [hv]
  rw [Finset.mul_sum, map_sum, Finsupp.finsetSum_apply, Matrix.mulVec, dotProduct]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Algebra.mul_smul_comm, map_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul,
    h_entry i j, mul_comm]

end PowerBasisMult

/-! ### Conjugate Evaluations, Embeddings, and Projective Density -/

section PerronSpace

namespace PerronField

/-- The canonical embedding `ℚ⟮β⟯ →ₐ[ℚ] ℂ` factoring through `ℝ ↪ ℂ`. -/
noncomputable def domComplexAlgHom (β : ℝ) : PerronField β →ₐ[ℚ] ℂ :=
  ((Algebra.ofId ℝ ℂ).restrictScalars ℚ).comp (IntermediateField.val (PerronField β))

/-- Definitional unfolding of `PerronField.domComplexAlgHom`. -/
lemma domComplexAlgHom_def (β : ℝ) :
    domComplexAlgHom β =
      ((Algebra.ofId ℝ ℂ).restrictScalars ℚ).comp (IntermediateField.val (PerronField β)) :=
  rfl

/-- Applying `PerronField.domComplexAlgHom β` coerces `x : ℚ⟮β⟯` via `ℝ` to `ℂ`. -/
@[simp, grind =]
theorem domComplexAlgHom_apply (β : ℝ) (x : PerronField β) :
    domComplexAlgHom β x = ((x : ℝ) : ℂ) :=
  rfl

end PerronField

namespace PerronSpace

/-- The dominant real algebra evaluation `(ℝ ⊗[ℚ] ℚ⟮β⟯) →ₐ[ℝ] ℝ`, `r ⊗ₜ x ↦ r * (x : ℝ)`. -/
noncomputable def domEval (β : ℝ) : PerronSpace β →ₐ[ℝ] ℝ :=
  Algebra.TensorProduct.productLeftAlgHom (AlgHom.id ℝ ℝ) (IntermediateField.val (PerronField β))

/-- Definitional unfolding of `PerronSpace.domEval`. -/
lemma domEval_def (β : ℝ) :
    domEval β =
      Algebra.TensorProduct.productLeftAlgHom (AlgHom.id ℝ ℝ)
        (IntermediateField.val (PerronField β)) :=
  rfl

/-- Evaluation of `PerronSpace.domEval β` on an elementary tensor `r ⊗ₜ x`. -/
@[simp, grind =]
theorem domEval_tmul (β : ℝ) (r : ℝ) (x : PerronField β) :
    domEval β (r ⊗ₜ[ℚ] x) = r * (x : ℝ) := by
  simp [domEval_def]

/-- Conjugate complex evaluation `(ℝ ⊗[ℚ] ℚ⟮β⟯) →ₐ[ℝ] ℂ` along `σ : ℚ⟮β⟯ →ₐ[ℚ] ℂ`,
mapping `r ⊗ₜ x ↦ (r : ℂ) * σ x`. -/
noncomputable def conjEval (β : ℝ) (σ : PerronField β →ₐ[ℚ] ℂ) : PerronSpace β →ₐ[ℝ] ℂ :=
  Algebra.TensorProduct.productLeftAlgHom (Algebra.ofId ℝ ℂ) σ

/-- Definitional unfolding of `PerronSpace.conjEval`. -/
lemma conjEval_def (β : ℝ) (σ : PerronField β →ₐ[ℚ] ℂ) :
    conjEval β σ = Algebra.TensorProduct.productLeftAlgHom (Algebra.ofId ℝ ℂ) σ :=
  rfl

/-- Evaluation of `PerronSpace.conjEval β σ` on an elementary tensor `r ⊗ₜ x`. -/
@[simp, grind =]
theorem conjEval_tmul (β : ℝ) (σ : PerronField β →ₐ[ℚ] ℂ) (r : ℝ) (x : PerronField β) :
    conjEval β σ (r ⊗ₜ[ℚ] x) = (r : ℂ) * σ x := by
  simp [conjEval_def]

/-- Along `PerronField.domComplexAlgHom β`, `conjEval` agrees with coercing `domEval` to `ℂ`. -/
@[simp]
theorem conjEval_domComplexAlgHom (β : ℝ) (v : PerronSpace β) :
    conjEval β (PerronField.domComplexAlgHom β) v = (domEval β v : ℂ) := by
  have hcomp :
      conjEval β (PerronField.domComplexAlgHom β) = (Algebra.ofId ℝ ℂ).comp (domEval β) := by
    refine Algebra.TensorProduct.ext (AlgHom.ext fun r ↦ ?_) (AlgHom.ext fun x ↦ ?_) <;> simp
  exact congrArg (fun f : PerronSpace β →ₐ[ℝ] ℂ ↦ f v) hcomp

end PerronSpace

/-- Product of all complex conjugate evaluations on `PerronSpace β`. -/
noncomputable def perronConjPi (β : ℝ) : PerronSpace β →ₐ[ℝ] ((PerronField β →ₐ[ℚ] ℂ) → ℂ) :=
  AlgHom.pi (fun σ ↦ PerronSpace.conjEval β σ)

/-- Coordinate evaluation of `perronConjPi β`. -/
@[simp, grind =]
theorem perronConjPi_apply (β : ℝ) (v : PerronSpace β) (σ : PerronField β →ₐ[ℚ] ℂ) :
    perronConjPi β v σ = PerronSpace.conjEval β σ v :=
  rfl

/-- If `β : ℝ` is algebraic over `ℚ`, then `PerronField β` is a `NumberField`. -/
theorem numberField_perronField {β : ℝ} (hβ : IsAlgebraic ℚ β) : NumberField (PerronField β) :=
  { to_finiteDimensional := IntermediateField.adjoin.finiteDimensional hβ.isIntegral }

/-- The total complex conjugate evaluation map `perronConjPi β` is injective whenever `β` is
algebraic over `ℚ`. -/
theorem perronConjPi_injective {β : ℝ} (hβ : IsAlgebraic ℚ β) :
    Function.Injective (perronConjPi β) := by
  classical
  have _ : NumberField (PerronField β) := numberField_perronField hβ
  let pb := IntermediateField.adjoin.powerBasis hβ.isIntegral
  have hcard : Fintype.card (Fin pb.dim) = Fintype.card (PerronField β →ₐ[ℚ] ℂ) := by
    rw [Fintype.card_fin, AlgHom.card, pb.finrank]
  let e : Fin pb.dim ≃ (PerronField β →ₐ[ℚ] ℂ) := Fintype.equivOfCardEq hcard
  let M : Matrix (Fin pb.dim) (Fin pb.dim) ℂ :=
    Algebra.embeddingsMatrixReindex ℚ ℂ pb.basis e
  have hdiscr : algebraMap ℚ ℂ (Algebra.discr ℚ pb.basis) = M.det ^ 2 :=
    Algebra.discr_eq_det_embeddingsMatrixReindex_pow_two ℚ ℂ pb.basis e
  have hdet : M.det ≠ 0 := by
    intro h0
    rw [h0, zero_pow two_ne_zero] at hdiscr
    exact (Algebra.discr_not_zero_of_basis ℚ pb.basis)
      ((algebraMap ℚ ℂ).injective (by rw [hdiscr, map_zero]))
  have hdetT : (Matrix.transpose M).det ≠ 0 := by simpa [Matrix.det_transpose] using hdet
  have hunitT : IsUnit (Matrix.transpose M) :=
    (Matrix.isUnit_iff_isUnit_det (Matrix.transpose M)).mpr (Ne.isUnit hdetT)
  have hinjT : Function.Injective (Matrix.transpose M).mulVec :=
    Matrix.mulVec_injective_iff_isUnit.mpr hunitT
  rw [injective_iff_map_eq_zero]
  intro v hv
  let B : Basis (Fin pb.dim) ℝ (PerronSpace β) := pb.basis.baseChange ℝ
  let c : Fin pb.dim → ℝ := B.repr v
  have hv_sum : v = ∑ i : Fin pb.dim, c i • (B i) := (B.sum_repr v).symm
  have hmul : (Matrix.transpose M).mulVec (fun i ↦ (c i : ℂ)) = 0 := by
    ext j
    have hj : PerronSpace.conjEval β (e j) v = 0 := congrFun hv (e j)
    rw [hv_sum, map_sum] at hj
    rw [Matrix.mulVec, dotProduct, Pi.zero_apply, ← hj]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_smul, Complex.real_smul]
    simp only [B, Basis.baseChange_apply, PerronSpace.conjEval_tmul, Complex.ofReal_one, one_mul,
      M, Matrix.transpose_apply, Algebra.embeddingsMatrixReindex, Matrix.reindex_apply,
      Equiv.refl_symm, Equiv.coe_refl, Equiv.symm_symm, Matrix.submatrix_apply, id_eq,
      Algebra.embeddingsMatrix_apply, mul_comm]
  have hzero : (fun i ↦ (c i : ℂ)) = 0 :=
    hinjT (hmul.trans (Matrix.mulVec_zero (Matrix.transpose M)).symm)
  have hc_zero : ∀ i, c i = 0 := fun i ↦ Complex.ofReal_injective (congrFun hzero i)
  rw [hv_sum]
  exact Finset.sum_eq_zero fun i _ ↦ by simp [hc_zero i]

/-- Canonical `ℚ`-algebra inclusion `x ↦ 1 ⊗ₜ x` from `PerronField β` into `PerronSpace β`. -/
noncomputable def embedQ (β : ℝ) : PerronField β →ₐ[ℚ] PerronSpace β :=
  Algebra.TensorProduct.includeRight

/-- Evaluation of `embedQ β` sends `x` to `1 ⊗ₜ[ℚ] x`. -/
@[simp, grind =]
theorem embedQ_apply (β : ℝ) (x : PerronField β) : embedQ β x = 1 ⊗ₜ[ℚ] x :=
  rfl

/-- Applying `domEval β` after `embedQ β` recovers the inclusion into `ℝ`. -/
theorem domEval_embedQ (β : ℝ) (x : PerronField β) : PerronSpace.domEval β (embedQ β x) = x := by
  simp

/-- Applying `conjEval β σ` after `embedQ β` gives `σ x`. -/
theorem conjEval_embedQ (β : ℝ) (σ : PerronField β →ₐ[ℚ] ℂ) (x : PerronField β) :
    PerronSpace.conjEval β σ (embedQ β x) = σ x := by
  simp

/-- `embedQ β` is injective. -/
theorem embedQ_injective (β : ℝ) : Function.Injective (embedQ β) := by
  intro x y hxy
  exact Subtype.ext (by simpa using congrArg (PerronSpace.domEval β) hxy)

/-- Multiplication by the generator `β` in `ℚ⟮β⟯` corresponds via `embedQ β` and
`tensorPowerBasisCoord hβ` to left multiplication by the rational companion matrix of
`minpoly ℚ β`. -/
theorem tensorPowerBasisCoord_mul_gen_embedQ {β : ℝ} (hβ : IsAlgebraic ℚ β)
    (q : PerronField β) :
    tensorPowerBasisCoord hβ (embedQ β (IntermediateField.AdjoinSimple.gen ℚ β * q)) =
      ((Matrix.companion (minpoly ℚ β).natDegree (minpoly ℚ β)).map (algebraMap ℚ ℝ)).mulVec
        (tensorPowerBasisCoord hβ (embedQ β q)) := by
  simpa [embedQ_apply, Algebra.TensorProduct.tmul_mul_tmul] using
    tensorPowerBasisCoord_mul_gen hβ (embedQ β q)

/-- Canonical ring homomorphism from `𝓞 (PerronField β)` into `PerronSpace β`, `u ↦ 1 ⊗ₜ u`. -/
noncomputable def embedO (β : ℝ) : 𝓞 (PerronField β) →+* PerronSpace β :=
  (embedQ β).toRingHom.comp (algebraMap (𝓞 (PerronField β)) (PerronField β))

/-- Evaluation of `embedO β` sends `u` to `1 ⊗ₜ[ℚ] (u : PerronField β)`. -/
@[simp, grind =]
theorem embedO_apply (β : ℝ) (u : 𝓞 (PerronField β)) :
    embedO β u = 1 ⊗ₜ[ℚ] (u : PerronField β) :=
  rfl

/-- Applying `domEval β` after `embedO β` recovers the real value `((u : PerronField β) : ℝ)`. -/
theorem domEval_embedO (β : ℝ) (u : 𝓞 (PerronField β)) :
    PerronSpace.domEval β (embedO β u) = ((u : PerronField β) : ℝ) := by
  simp

/-- Applying `conjEval β σ` after `embedO β` gives `σ (u : PerronField β)`. -/
theorem conjEval_embedO (β : ℝ) (σ : PerronField β →ₐ[ℚ] ℂ) (u : 𝓞 (PerronField β)) :
    PerronSpace.conjEval β σ (embedO β u) = σ (u : PerronField β) := by
  simp

/-- `embedO β` is injective. -/
theorem embedO_injective (β : ℝ) : Function.Injective (embedO β) :=
  (embedQ_injective β).comp NumberField.RingOfIntegers.coe_injective

/-- Lift of an algebraic integer `β : ℝ` to `𝓞 (PerronField β)`. -/
noncomputable def perronAlgInt {β : ℝ} (hβ : IsIntegral ℤ β) : 𝓞 (PerronField β) :=
  ⟨IntermediateField.AdjoinSimple.gen ℚ β, by
    obtain ⟨P, hPm, hP⟩ := hβ
    refine ⟨P, hPm, (IntermediateField.val (PerronField β)).injective ?_⟩
    simpa [Polynomial.aeval_algHom_apply] using hP⟩

/-- The underlying element of `PerronField β` of `perronAlgInt hβ` is
`IntermediateField.AdjoinSimple.gen ℚ β`. -/
@[simp, grind =]
theorem coe_perronAlgInt {β : ℝ} (hβ : IsIntegral ℤ β) :
    (perronAlgInt hβ : PerronField β) = IntermediateField.AdjoinSimple.gen ℚ β :=
  rfl

/-- The underlying real number of `perronAlgInt hβ` is `β`. -/
@[simp]
theorem coe_coe_perronAlgInt {β : ℝ} (hβ : IsIntegral ℤ β) :
    ((perronAlgInt hβ : PerronField β) : ℝ) = β :=
  rfl

/-- `embedO β` maps `perronAlgInt hβ` to `1 ⊗ₜ[ℚ] IntermediateField.AdjoinSimple.gen ℚ β`. -/
@[simp]
theorem embedO_perronAlgInt {β : ℝ} (hβ : IsIntegral ℤ β) :
    embedO β (perronAlgInt hβ) = 1 ⊗ₜ[ℚ] IntermediateField.AdjoinSimple.gen ℚ β :=
  rfl

/-- `perronAlgInt hβ` is nonzero whenever `β ≠ 0`. -/
theorem perronAlgInt_ne_zero {β : ℝ} (hβ : IsIntegral ℤ β) (hβ0 : β ≠ 0) :
    perronAlgInt hβ ≠ 0 := by
  intro h
  apply hβ0
  simpa using congrArg (fun x : 𝓞 (PerronField β) ↦ ((x : PerronField β) : ℝ)) h

section Topology

namespace PerronSpace

/-- Scoped module topology on `PerronSpace β`. -/
noncomputable scoped instance instTopologicalSpace (β : ℝ) : TopologicalSpace (PerronSpace β) :=
  moduleTopology ℝ (PerronSpace β)

/-- Scoped `IsModuleTopology ℝ (PerronSpace β)` instance. -/
scoped instance instIsModuleTopology (β : ℝ) : IsModuleTopology ℝ (PerronSpace β) :=
  ⟨rfl⟩

/-- Scoped `ContinuousAdd (PerronSpace β)` instance via `IsModuleTopology`. -/
scoped instance instContinuousAdd (β : ℝ) : ContinuousAdd (PerronSpace β) :=
  IsModuleTopology.toContinuousAdd ℝ (PerronSpace β)

end PerronSpace

/-- `PerronSpace.domEval β` is continuous under the module topology on `PerronSpace β`. -/
@[fun_prop]
theorem continuous_domEval (β : ℝ) [TopologicalSpace (PerronSpace β)]
    [IsModuleTopology ℝ (PerronSpace β)] :
    Continuous (PerronSpace.domEval β) :=
  IsModuleTopology.continuous_of_linearMap (PerronSpace.domEval β).toLinearMap

/-- `PerronSpace.conjEval β σ` is continuous under the module topology on `PerronSpace β`. -/
@[fun_prop]
theorem continuous_conjEval (β : ℝ) (σ : PerronField β →ₐ[ℚ] ℂ)
    [TopologicalSpace (PerronSpace β)] [IsModuleTopology ℝ (PerronSpace β)] :
    Continuous (PerronSpace.conjEval β σ) :=
  IsModuleTopology.continuous_of_linearMap (PerronSpace.conjEval β σ).toLinearMap

/-- `tensorPowerBasisCoord hβ` upgrades to a `ContinuousLinearEquiv` over `ℝ`. -/
noncomputable def tensorPowerBasisContinuousEquiv {β : ℝ} (hβ : IsAlgebraic ℚ β)
    [TopologicalSpace (PerronSpace β)] [IsModuleTopology ℝ (PerronSpace β)] :
    PerronSpace β ≃L[ℝ] (Fin (minpoly ℚ β).natDegree → ℝ) :=
  { tensorPowerBasisCoord hβ with
    continuous_toFun :=
      IsModuleTopology.continuous_of_linearMap (tensorPowerBasisCoord hβ).toLinearMap
    continuous_invFun := by
      have _ : ContinuousAdd (PerronSpace β) := IsModuleTopology.toContinuousAdd ℝ (PerronSpace β)
      exact IsModuleTopology.continuous_of_linearMap (tensorPowerBasisCoord hβ).symm.toLinearMap }

/-- Positive norm lower bound for `perronConjPi β` in `tensorPowerBasisContinuousEquiv hβ`
coordinates. -/
theorem exists_pos_bound_perronConjPi {β : ℝ} (hβ : IsAlgebraic ℚ β)
    [TopologicalSpace (PerronSpace β)] [IsModuleTopology ℝ (PerronSpace β)] :
    ∃ c : ℝ, 0 < c ∧ ∀ (v : PerronSpace β) (B : ℝ), 0 ≤ B →
      (∀ σ : PerronField β →ₐ[ℚ] ℂ, ‖PerronSpace.conjEval β σ v‖ ≤ B) →
      c * ‖tensorPowerBasisContinuousEquiv hβ v‖ ≤ B := by
  classical
  have _ : NumberField (PerronField β) := numberField_perronField hβ
  let e := tensorPowerBasisContinuousEquiv hβ
  have hd_pos : 0 < (minpoly ℚ β).natDegree := minpoly.natDegree_pos hβ.isIntegral
  have _ : Nonempty (Fin (minpoly ℚ β).natDegree) := ⟨⟨0, hd_pos⟩⟩
  let L : (Fin (minpoly ℚ β).natDegree → ℝ) →L[ℝ] ((PerronField β →ₐ[ℚ] ℂ) → ℂ) :=
    { toLinearMap := (perronConjPi β).toLinearMap.comp e.symm.toLinearMap
      cont := by
        rw [continuous_pi_iff]
        intro σ
        exact (continuous_conjEval β σ).comp e.symm.continuous }
  have hL_inj : Function.Injective L := (perronConjPi_injective hβ).comp e.symm.injective
  have hsphere_comp : IsCompact (Metric.sphere (0 : Fin (minpoly ℚ β).natDegree → ℝ) 1) :=
    isCompact_sphere 0 1
  have hsphere_ne : (Metric.sphere (0 : Fin (minpoly ℚ β).natDegree → ℝ) 1).Nonempty := by
    refine ⟨fun _ ↦ 1, ?_⟩
    rw [Metric.mem_sphere, dist_zero_right]
    refine le_antisymm ((pi_norm_le_iff_of_nonneg zero_le_one).mpr fun _ ↦ by simp) ?_
    simp
  obtain ⟨x₀, hx₀_mem, hx₀_min⟩ :=
    hsphere_comp.exists_isMinOn hsphere_ne (continuous_norm.comp L.continuous).continuousOn
  have hx₀_ne : x₀ ≠ 0 := by
    intro h0
    rw [h0, Metric.mem_sphere, dist_self] at hx₀_mem
    exact one_ne_zero hx₀_mem.symm
  have hc_pos : 0 < ‖L x₀‖ := norm_pos_iff.mpr fun h ↦ hx₀_ne (hL_inj (by simpa using h))
  refine ⟨‖L x₀‖, hc_pos, fun v B hB hB_bound ↦ ?_⟩
  have hbound : ‖L x₀‖ * ‖e v‖ ≤ ‖L (e v)‖ := by
    by_cases hx : e v = 0
    · simp [hx]
    · have hxnorm : 0 < ‖e v‖ := norm_pos_iff.mpr hx
      have hsph : (‖e v‖⁻¹ • e v) ∈ Metric.sphere (0 : Fin (minpoly ℚ β).natDegree → ℝ) 1 := by
        rw [Metric.mem_sphere, dist_zero_right, norm_smul, norm_inv, norm_norm,
          inv_mul_cancel₀ hxnorm.ne']
      have hmin := hx₀_min hsph
      change ‖L x₀‖ ≤ ‖L (‖e v‖⁻¹ • e v)‖ at hmin
      rw [map_smul, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hxnorm.le)] at hmin
      calc ‖L x₀‖ * ‖e v‖ ≤ (‖e v‖⁻¹ * ‖L (e v)‖) * ‖e v‖ :=
          mul_le_mul_of_nonneg_right hmin hxnorm.le
        _ = ‖L (e v)‖ := by rw [mul_right_comm, inv_mul_cancel₀ hxnorm.ne', one_mul]
  have hL_le : ‖L (e v)‖ ≤ B := by
    rw [pi_norm_le_iff_of_nonneg hB]
    intro σ
    change ‖PerronSpace.conjEval β σ (e.symm (e v))‖ ≤ B
    rw [e.symm_apply_apply]
    exact hB_bound σ
  exact hbound.trans hL_le

/-- Every element `x : PerronField β` has a positive natural multiple in `𝓞 (PerronField β)` when
`β` is algebraic over `ℚ`. -/
theorem exists_pos_nat_smul_mem_range_embedO {β : ℝ} (hβ : IsAlgebraic ℚ β) (x : PerronField β) :
    ∃ (m : ℕ) (u : 𝓞 (PerronField β)), 0 < m ∧ (m : ℝ) • embedQ β x = embedO β u := by
  classical
  have _ : NumberField (PerronField β) := numberField_perronField hβ
  let b := NumberField.integralBasis (PerronField β)
  let q := b.repr x
  let D : ℕ := ∏ i : Free.ChooseBasisIndex ℤ (𝓞 (PerronField β)), (q i).den
  have hDpos : 0 < D := Finset.prod_pos fun i _ ↦ (q i).den_pos
  have hmem : (D : ℚ) • x ∈ (algebraMap (𝓞 (PerronField β)) (PerronField β)).range := by
    rw [← NumberField.mem_span_integralBasis]
    have hx : x = ∑ i, q i • b i := (b.sum_repr x).symm
    rw [hx, Finset.smul_sum]
    refine Submodule.sum_mem _ fun i _ ↦ ?_
    obtain ⟨k, hk⟩ := Finset.dvd_prod_of_mem (fun j ↦ (q j).den) (Finset.mem_univ i)
    have hDq : (D : ℚ) * q i = ((q i).num * (k : ℤ) : ℤ) := by
      have hD_eq : (D : ℚ) = ((q i).den : ℚ) * (k : ℤ) := by exact_mod_cast hk
      rw [hD_eq]
      push_cast
      rw [mul_right_comm, mul_comm ((q i).den : ℚ) (q i), Rat.mul_den_eq_num]
    rw [smul_smul, hDq, Int.cast_smul_eq_zsmul]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self i))
  obtain ⟨u, hu⟩ := hmem
  refine ⟨D, u, hDpos, ?_⟩
  have hu' : (D : ℚ) • x = (u : PerronField β) := hu.symm
  rw [embedQ_apply, embedO_apply, ← hu', TensorProduct.smul_tmul',
    show (D : ℝ) • (1 : ℝ) = (D : ℚ) • (1 : ℝ) by simp [Rat.smul_def],
    TensorProduct.smul_tmul]

/-- `embedQ β` has dense range in `PerronSpace β` whenever `β` is algebraic over `ℚ`. -/
theorem denseRange_embedQ {β : ℝ} (hβ : IsAlgebraic ℚ β) [TopologicalSpace (PerronSpace β)]
    [IsModuleTopology ℝ (PerronSpace β)] :
    DenseRange (embedQ β) := by
  let e := tensorPowerBasisContinuousEquiv hβ
  let pb := IntermediateField.adjoin.powerBasis hβ.isIntegral
  let fc := finCongr (IntermediateField.adjoin.powerBasis_dim hβ.isIntegral)
  have hsub : Set.range (fun q : Fin (minpoly ℚ β).natDegree → ℚ ↦ fun i ↦ (q i : ℝ)) ⊆
      Set.range (e ∘ embedQ β) := by
    rintro _ ⟨q, rfl⟩
    refine ⟨∑ i, q i • pb.basis (fc.symm i), ?_⟩
    ext i
    simp only [Function.comp_apply, e, tensorPowerBasisContinuousEquiv,
      ContinuousLinearEquiv.coe_mk]
    have hq : embedQ β (∑ j, q j • pb.basis (fc.symm j)) =
        ∑ j, (q j : ℝ) • tensorPowerBasis hβ j := by
      rw [embedQ_apply, TensorProduct.tmul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← TensorProduct.smul_tmul,
        show (q j : ℚ) • (1 : ℝ) = (q j : ℝ) • (1 : ℝ) by simp [Rat.smul_def],
        ← TensorProduct.smul_tmul', tensorPowerBasis, Basis.reindex_apply, Basis.baseChange_apply]
    rw [hq, map_sum, Finset.sum_apply]
    simp [tensorPowerBasisCoord, Finsupp.single_apply]
  have hdense : DenseRange (e ∘ embedQ β) :=
    Dense.mono hsub (DenseRange.piMap (fun _ ↦ Rat.denseRange_cast))
  have hcomp : DenseRange (e.symm ∘ (e ∘ embedQ β)) :=
    e.symm.surjective.denseRange.comp hdense e.symm.continuous
  convert hcomp
  ext x
  simp

/-- Projective density of `𝓞 (PerronField β)` in `PerronSpace β`: every nonempty open set
contains `(m : ℝ)⁻¹ • embedO β u` for some nonzero `u : 𝓞 (PerronField β)` and `m > 0`. -/
theorem exists_mem_inv_nat_smul_embedO_of_isOpen {β : ℝ} (hβ : IsAlgebraic ℚ β)
    [TopologicalSpace (PerronSpace β)] [IsModuleTopology ℝ (PerronSpace β)]
    {U : Set (PerronSpace β)} (hU : IsOpen U) (hne : U.Nonempty) :
    ∃ (m : ℕ) (u : 𝓞 (PerronField β)),
      0 < m ∧ u ≠ 0 ∧ (m : ℝ)⁻¹ • embedO β u ∈ U := by
  have _ : T2Space (PerronSpace β) :=
    (tensorPowerBasisContinuousEquiv hβ).toHomeomorph.isEmbedding.t2Space
  have hU_ne : (U \ {0}).Nonempty := by
    obtain ⟨v, hv⟩ := hne
    by_cases hv0 : v = 0
    · subst hv0
      have hcont : Continuous (fun r : ℝ ↦ r • ((1 : ℝ) ⊗ₜ[ℚ] (1 : PerronField β))) :=
        (continuous_id : Continuous (fun r : ℝ ↦ r)).smul
          (continuous_const : Continuous (fun _ : ℝ ↦ ((1 : ℝ) ⊗ₜ[ℚ] (1 : PerronField β))))
      have hnhds := (hcont.continuousAt (x := (0 : ℝ))).preimage_mem_nhds
        (by simpa using hU.mem_nhds hv)
      obtain ⟨δ, hδ, hball⟩ := Metric.nhds_basis_ball.mem_iff.mp hnhds
      have hnz : (δ / 2 : ℝ) • (1 ⊗ₜ[ℚ] (1 : PerronField β) : PerronSpace β) ≠ 0 := fun h0 ↦ by
        have hdom := congrArg (PerronSpace.domEval β) h0
        simp at hdom; linarith
      exact ⟨_, hball (by
        rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (half_pos hδ)]
        exact half_lt_self hδ), hnz⟩
    · exact ⟨v, hv, hv0⟩
  obtain ⟨x, hxU, hx0⟩ := (denseRange_embedQ hβ).exists_mem_open (hU.sdiff isClosed_singleton) hU_ne
  obtain ⟨m, u, hm, hmu⟩ := exists_pos_nat_smul_mem_range_embedO hβ x
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  have hu0 : u ≠ 0 := fun hu ↦ hx0 <|
    (smul_eq_zero.mp (by simpa [hu] using hmu : (m : ℝ) • embedQ β x = 0)).resolve_left hm_ne
  refine ⟨m, u, hm, hu0, ?_⟩
  rw [← hmu, smul_smul, inv_mul_cancel₀ hm_ne, one_smul]
  exact hxU

end Topology

end PerronSpace

/-! ### Invariant Perron Cone and Dominant Eigenvector -/

section PerronCone

/-- The invariant open Perron cone set in `PerronSpace β`:
`{v | 0 < domEval β v ∧ ∀ σ ≠ domComplexAlgHom β, ‖conjEval β σ v‖ < domEval β v}`. -/
def perronOpenConeSet (β : ℝ) : Set (PerronSpace β) :=
  {v | 0 < PerronSpace.domEval β v ∧
    ∀ σ : PerronField β →ₐ[ℚ] ℂ, σ ≠ PerronField.domComplexAlgHom β →
      ‖PerronSpace.conjEval β σ v‖ < PerronSpace.domEval β v}

/-- Membership characterization for `perronOpenConeSet`. -/
@[simp, grind =]
theorem mem_perronOpenConeSet_iff {β : ℝ} {v : PerronSpace β} :
    v ∈ perronOpenConeSet β ↔
      0 < PerronSpace.domEval β v ∧
        ∀ σ : PerronField β →ₐ[ℚ] ℂ, σ ≠ PerronField.domComplexAlgHom β →
          ‖PerronSpace.conjEval β σ v‖ < PerronSpace.domEval β v :=
  Iff.rfl

/-- `0` is not in `perronOpenConeSet β`. -/
theorem zero_notMem_perronOpenConeSet (β : ℝ) : (0 : PerronSpace β) ∉ perronOpenConeSet β := by
  simp

/-- `perronOpenConeSet β` is closed under addition. -/
theorem perronOpenConeSet_add_mem {β : ℝ} {u v : PerronSpace β} (hu : u ∈ perronOpenConeSet β)
    (hv : v ∈ perronOpenConeSet β) : u + v ∈ perronOpenConeSet β := by
  refine ⟨by rw [map_add]; exact add_pos hu.1 hv.1, fun σ hσ ↦ ?_⟩
  rw [map_add, map_add]
  exact (norm_add_le _ _).trans_lt (add_lt_add (hu.2 σ hσ) (hv.2 σ hσ))

/-- `perronOpenConeSet β` is closed under scaling by positive reals. -/
theorem perronOpenConeSet_smul_mem {β : ℝ} {c : ℝ} (hc : 0 < c) {v : PerronSpace β}
    (hv : v ∈ perronOpenConeSet β) : c • v ∈ perronOpenConeSet β := by
  refine ⟨by rw [map_smul, smul_eq_mul]; exact mul_pos hc hv.1, fun σ hσ ↦ ?_⟩
  rw [map_smul, map_smul, smul_eq_mul, Complex.real_smul, norm_mul, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos hc]
  exact mul_lt_mul_of_pos_left (hv.2 σ hσ) hc

/-- The pointed cone `insert 0 (perronOpenConeSet β)` in `PerronSpace β`. -/
noncomputable def perronOpenCone (β : ℝ) : PointedCone ℝ (PerronSpace β) where
  carrier := insert 0 (perronOpenConeSet β)
  zero_mem' := Set.mem_insert 0 _
  add_mem' {u v} hu hv := by
    rcases hu with rfl | hu
    · simpa using hv
    · rcases hv with rfl | hv
      · simpa using Or.inr hu
      · exact Or.inr (perronOpenConeSet_add_mem hu hv)
  smul_mem' c u hu := by
    change (c : ℝ) • u ∈ insert 0 (perronOpenConeSet β)
    rcases eq_or_lt_of_le c.2 with hc0 | hcpos
    · rw [← hc0, zero_smul]
      exact Set.mem_insert 0 _
    · rcases hu with rfl | hu
      · simp
      · exact Or.inr (perronOpenConeSet_smul_mem hcpos hu)

/-- Membership in `perronOpenCone β` holds iff `v = 0` or `v ∈ perronOpenConeSet β`. -/
@[simp, grind =]
theorem mem_perronOpenCone_iff {β : ℝ} {v : PerronSpace β} :
    v ∈ perronOpenCone β ↔ v = 0 ∨ v ∈ perronOpenConeSet β :=
  Iff.rfl

/-- The invariant closed Perron cone set in `PerronSpace β`:
`{v | 0 ≤ domEval β v ∧ ∀ σ ≠ domComplexAlgHom β, ‖conjEval β σ v‖ ≤ domEval β v}`. -/
def perronClosedConeSet (β : ℝ) : Set (PerronSpace β) :=
  {v | 0 ≤ PerronSpace.domEval β v ∧
    ∀ σ : PerronField β →ₐ[ℚ] ℂ, σ ≠ PerronField.domComplexAlgHom β →
      ‖PerronSpace.conjEval β σ v‖ ≤ PerronSpace.domEval β v}

/-- Membership characterization for `perronClosedConeSet`. -/
@[simp, grind =]
theorem mem_perronClosedConeSet_iff {β : ℝ} {v : PerronSpace β} :
    v ∈ perronClosedConeSet β ↔
      0 ≤ PerronSpace.domEval β v ∧
        ∀ σ : PerronField β →ₐ[ℚ] ℂ, σ ≠ PerronField.domComplexAlgHom β →
          ‖PerronSpace.conjEval β σ v‖ ≤ PerronSpace.domEval β v :=
  Iff.rfl

/-- The invariant closed Perron pointed cone in `PerronSpace β`. -/
noncomputable def perronClosedCone (β : ℝ) : PointedCone ℝ (PerronSpace β) where
  carrier := perronClosedConeSet β
  zero_mem' := ⟨le_rfl, fun _ _ ↦ by simp⟩
  add_mem' {u v} hu hv := ⟨by rw [map_add]; exact add_nonneg hu.1 hv.1, fun σ hσ ↦ by
    rw [map_add, map_add]
    exact (norm_add_le _ _).trans (add_le_add (hu.2 σ hσ) (hv.2 σ hσ))⟩
  smul_mem' c u hu := by
    change (c : ℝ) • u ∈ perronClosedConeSet β
    refine ⟨by rw [map_smul, smul_eq_mul]; exact mul_nonneg c.2 hu.1, fun σ hσ ↦ ?_⟩
    rw [map_smul, map_smul, smul_eq_mul, Complex.real_smul, norm_mul, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg c.2]
    exact mul_le_mul_of_nonneg_left (hu.2 σ hσ) c.2

/-- Membership in `perronClosedCone β` coincides with `perronClosedConeSet β`. -/
@[simp, grind =]
theorem mem_perronClosedCone_iff {β : ℝ} {v : PerronSpace β} :
    v ∈ perronClosedCone β ↔ v ∈ perronClosedConeSet β :=
  Iff.rfl

/-- Every vector in `perronOpenCone β` lies in `perronClosedCone β`. -/
theorem perronOpenCone_le_perronClosedCone (β : ℝ) :
    perronOpenCone β ≤ perronClosedCone β := by
  intro v hv
  rcases mem_perronOpenCone_iff.mp hv with rfl | hv
  · exact (perronClosedCone β).zero_mem
  · exact ⟨hv.1.le, fun σ hσ ↦ (hv.2 σ hσ).le⟩

/-- Any nonzero vector in `perronClosedCone β` has strictly positive `domEval` when `β` is
algebraic over `ℚ`. -/
theorem domEval_pos_of_mem_perronClosedCone {β : ℝ} (hβ : IsAlgebraic ℚ β)
    {v : PerronSpace β} (hv : v ∈ perronClosedCone β) (hv0 : v ≠ 0) :
    0 < PerronSpace.domEval β v := by
  rcases lt_or_eq_of_le hv.1 with hpos | heq
  · exact hpos
  · exfalso
    apply hv0
    apply perronConjPi_injective hβ
    ext σ
    rw [perronConjPi_apply, map_zero, Pi.zero_apply]
    by_cases hσ : σ = PerronField.domComplexAlgHom β
    · rw [hσ, PerronSpace.conjEval_domComplexAlgHom, ← heq, Complex.ofReal_zero]
    · have hle := hv.2 σ hσ
      rw [← heq] at hle
      exact norm_eq_zero.mp (le_antisymm hle (norm_nonneg _))

/-- The affine unit slice `domEval β v = 1` of `perronOpenConeSet β`. -/
def perronSlice (β : ℝ) : Set (PerronSpace β) :=
  {v ∈ perronOpenConeSet β | PerronSpace.domEval β v = 1}

/-- The affine unit slice `domEval β v = 1` of `perronClosedConeSet β`. -/
def perronClosedSlice (β : ℝ) : Set (PerronSpace β) :=
  {v ∈ perronClosedConeSet β | PerronSpace.domEval β v = 1}

/-- Membership characterization for `perronSlice`. -/
@[simp, grind =]
theorem mem_perronSlice_iff {β : ℝ} {v : PerronSpace β} :
    v ∈ perronSlice β ↔
      PerronSpace.domEval β v = 1 ∧
        ∀ σ : PerronField β →ₐ[ℚ] ℂ, σ ≠ PerronField.domComplexAlgHom β →
          ‖PerronSpace.conjEval β σ v‖ < 1 := by
  refine ⟨fun ⟨hv, h1⟩ ↦ ⟨h1, fun σ hσ ↦ by simpa [h1] using hv.2 σ hσ⟩,
    fun ⟨h1, h⟩ ↦ ⟨⟨by linarith, fun σ hσ ↦ by simpa [h1] using h σ hσ⟩, h1⟩⟩

/-- Membership characterization for `perronClosedSlice`. -/
@[simp, grind =]
theorem mem_perronClosedSlice_iff {β : ℝ} {v : PerronSpace β} :
    v ∈ perronClosedSlice β ↔
      PerronSpace.domEval β v = 1 ∧
        ∀ σ : PerronField β →ₐ[ℚ] ℂ, σ ≠ PerronField.domComplexAlgHom β →
          ‖PerronSpace.conjEval β σ v‖ ≤ 1 := by
  refine ⟨fun ⟨hv, h1⟩ ↦ ⟨h1, fun σ hσ ↦ by simpa [h1] using hv.2 σ hσ⟩,
    fun ⟨h1, h⟩ ↦ ⟨⟨by linarith, fun σ hσ ↦ by simpa [h1] using h σ hσ⟩, h1⟩⟩

/-- `1 ⊗ₜ[ℚ] 1` belongs to `perronClosedSlice β`. -/
theorem one_tmul_one_mem_perronClosedSlice (β : ℝ) :
    (1 ⊗ₜ[ℚ] (1 : PerronField β) : PerronSpace β) ∈ perronClosedSlice β := by
  simp

/-- `perronOpenConeSet β` is open in `PerronSpace β` whenever `β` is algebraic over `ℚ`. -/
theorem perronOpenConeSet_isOpen {β : ℝ} (hβ : IsAlgebraic ℚ β)
    [TopologicalSpace (PerronSpace β)] [IsModuleTopology ℝ (PerronSpace β)] :
    IsOpen (perronOpenConeSet β) := by
  have _ : NumberField (PerronField β) := numberField_perronField hβ
  have h1 : IsOpen {v : PerronSpace β | 0 < PerronSpace.domEval β v} :=
    isOpen_lt continuous_const (continuous_domEval β)
  have h2 : IsOpen (⋂ σ ∈ {σ : PerronField β →ₐ[ℚ] ℂ | σ ≠ PerronField.domComplexAlgHom β},
      {v : PerronSpace β | ‖PerronSpace.conjEval β σ v‖ < PerronSpace.domEval β v}) := by
    refine Set.Finite.isOpen_biInter (Set.toFinite _) fun σ _ ↦ ?_
    exact isOpen_lt (continuous_norm.comp (continuous_conjEval β σ)) (continuous_domEval β)
  convert h1.inter h2
  ext v
  simp [perronOpenConeSet]

/-- `perronClosedSlice β` is compact in `PerronSpace β` whenever `β` is algebraic over `ℚ`. -/
theorem perronClosedSlice_isCompact {β : ℝ} (hβ : IsAlgebraic ℚ β)
    [TopologicalSpace (PerronSpace β)] [IsModuleTopology ℝ (PerronSpace β)] :
    IsCompact (perronClosedSlice β) := by
  classical
  have _ : NumberField (PerronField β) := numberField_perronField hβ
  let e := tensorPowerBasisContinuousEquiv hβ
  have hclosed : IsClosed (perronClosedSlice β) := by
    have h1 : IsClosed {v : PerronSpace β | PerronSpace.domEval β v = 1} :=
      isClosed_eq (continuous_domEval β) continuous_const
    have h2 : IsClosed (⋂ σ ∈ {σ : PerronField β →ₐ[ℚ] ℂ | σ ≠ PerronField.domComplexAlgHom β},
        {v : PerronSpace β | ‖PerronSpace.conjEval β σ v‖ ≤ 1}) :=
      isClosed_biInter fun σ _ ↦
        isClosed_le (continuous_norm.comp (continuous_conjEval β σ)) continuous_const
    convert h1.inter h2
    ext v
    simp [mem_perronClosedSlice_iff]
  obtain ⟨c, hc_pos, hbound⟩ := exists_pos_bound_perronConjPi hβ
  have hImg_sub : e '' perronClosedSlice β ⊆ Metric.closedBall 0 (1 / c) := by
    rintro x ⟨v, hv, rfl⟩
    rw [mem_perronClosedSlice_iff] at hv
    have hv_bound : ∀ σ : PerronField β →ₐ[ℚ] ℂ, ‖PerronSpace.conjEval β σ v‖ ≤ 1 := by
      intro σ
      by_cases hσ : σ = PerronField.domComplexAlgHom β
      · rw [hσ, PerronSpace.conjEval_domComplexAlgHom, hv.1]; simp
      · exact hv.2 σ hσ
    rw [Metric.mem_closedBall, dist_zero_right, le_div_iff₀ hc_pos, mul_comm]
    exact hbound v 1 zero_le_one hv_bound
  have hImg_comp : IsCompact (e '' perronClosedSlice β) :=
    (isCompact_closedBall (0 : Fin (minpoly ℚ β).natDegree → ℝ) (1 / c)).of_isClosed_subset
      (e.toHomeomorph.isClosed_image.mpr hclosed) hImg_sub
  rw [show perronClosedSlice β = e.symm '' (e '' perronClosedSlice β) by ext v; simp]
  exact hImg_comp.image e.symm.continuous

private noncomputable def perronCofactorPoly (β : ℝ) : ℝ[X] :=
  ((minpoly ℚ β).map (algebraMap ℚ ℝ)) /ₘ (X - C β)

private lemma perronCofactorPoly_mul (β : ℝ) :
    (X - C β) * perronCofactorPoly β = (minpoly ℚ β).map (algebraMap ℚ ℝ) :=
  mul_divByMonic_eq_iff_isRoot.mpr (by rw [IsRoot, eval_map_algebraMap, minpoly.aeval])

private lemma natDegree_perronCofactorPoly_lt {β : ℝ} (hβ : IsAlgebraic ℚ β) :
    (perronCofactorPoly β).natDegree < (minpoly ℚ β).natDegree := by
  have hmul := perronCofactorPoly_mul β
  have hne : (minpoly ℚ β).map (algebraMap ℚ ℝ) ≠ 0 :=
    ((minpoly.monic hβ.isIntegral).map _).ne_zero
  have hqne : perronCofactorPoly β ≠ 0 := fun h0 ↦ hne (by simpa [h0] using hmul.symm)
  have hdeg : ((minpoly ℚ β).map (algebraMap ℚ ℝ)).natDegree =
      (X - C β).natDegree + (perronCofactorPoly β).natDegree := by
    rw [← hmul, natDegree_mul (X_sub_C_ne_zero β) hqne]
  rw [(minpoly.monic hβ.isIntegral).natDegree_map, natDegree_X_sub_C] at hdeg
  omega

private lemma eval_perronCofactorPoly_ne_zero {β : ℝ} (hβ : IsAlgebraic ℚ β) :
    eval β (perronCofactorPoly β) ≠ 0 := by
  obtain ⟨a, b, hab⟩ :=
    ((minpoly.irreducible hβ.isIntegral).separable :
      IsCoprime (minpoly ℚ β) (derivative (minpoly ℚ β)))
  have haeval : aeval β (derivative (minpoly ℚ β)) ≠ 0 := fun h0 ↦ by
    have h1 := congrArg (aeval β) hab
    simp [minpoly.aeval, h0] at h1
  have hmul_deriv := congrArg derivative (perronCofactorPoly_mul β)
  rw [derivative_mul, derivative_X_sub_C, one_mul, derivative_map] at hmul_deriv
  have hev := congrArg (eval β) hmul_deriv
  simp only [eval_add, eval_mul, eval_sub, eval_X, eval_C, sub_self, zero_mul, add_zero,
    eval_map_algebraMap] at hev
  rwa [hev]

/-- The dominant Perron eigenvector in `PerronSpace β`, characterized by `domEval = 1` and
`conjEval σ = 0` for all `σ ≠ domComplexAlgHom β`. -/
noncomputable def perronEigenvector {β : ℝ} (_hβ : IsAlgebraic ℚ β) : PerronSpace β :=
  (eval β (((minpoly ℚ β).map (algebraMap ℚ ℝ)) /ₘ (X - C β)))⁻¹ •
    ∑ i : Fin (minpoly ℚ β).natDegree,
      ((((minpoly ℚ β).map (algebraMap ℚ ℝ)) /ₘ (X - C β)).coeff (i : ℕ)) ⊗ₜ[ℚ]
        (IntermediateField.AdjoinSimple.gen ℚ β ^ (i : ℕ))

/-- `domEval β (perronEigenvector hβ) = 1`. -/
@[simp]
theorem domEval_perronEigenvector {β : ℝ} (hβ : IsAlgebraic ℚ β) :
    PerronSpace.domEval β (perronEigenvector hβ) = 1 := by
  rw [perronEigenvector, map_smul, smul_eq_mul, map_sum]
  change (eval β (perronCofactorPoly β))⁻¹ *
      (∑ i : Fin (minpoly ℚ β).natDegree,
        PerronSpace.domEval β
          (((perronCofactorPoly β).coeff (i : ℕ)) ⊗ₜ[ℚ]
            (IntermediateField.AdjoinSimple.gen ℚ β ^ (i : ℕ)))) = 1
  have hsum :
      (∑ i : Fin (minpoly ℚ β).natDegree,
          PerronSpace.domEval β
            (((perronCofactorPoly β).coeff (i : ℕ)) ⊗ₜ[ℚ]
              (IntermediateField.AdjoinSimple.gen ℚ β ^ (i : ℕ)))) =
        eval β (perronCofactorPoly β) := by
    simp only [PerronSpace.domEval_tmul, IntermediateField.coe_pow,
      IntermediateField.AdjoinSimple.coe_gen]
    rw [Fin.sum_univ_eq_sum_range (fun i ↦ (perronCofactorPoly β).coeff i * β ^ i)]
    exact (eval_eq_sum_range' (natDegree_perronCofactorPoly_lt hβ) β).symm
  rw [hsum, inv_mul_cancel₀ (eval_perronCofactorPoly_ne_zero hβ)]

/-- For `σ ≠ domComplexAlgHom β`, `conjEval β σ (perronEigenvector hβ) = 0`. -/
@[simp]
theorem conjEval_perronEigenvector_ne {β : ℝ} (hβ : IsAlgebraic ℚ β)
    {σ : PerronField β →ₐ[ℚ] ℂ} (hσ : σ ≠ PerronField.domComplexAlgHom β) :
    PerronSpace.conjEval β σ (perronEigenvector hβ) = 0 := by
  have hgen_ne : σ (IntermediateField.AdjoinSimple.gen ℚ β) ≠ (β : ℂ) := fun h ↦ hσ <|
    (IntermediateField.adjoin.powerBasis hβ.isIntegral).algHom_ext (by simpa using h)
  rw [perronEigenvector, map_smul, Complex.real_smul, map_sum, mul_eq_zero]
  right
  change (∑ i : Fin (minpoly ℚ β).natDegree,
      PerronSpace.conjEval β σ
        (((perronCofactorPoly β).coeff (i : ℕ)) ⊗ₜ[ℚ]
          (IntermediateField.AdjoinSimple.gen ℚ β ^ (i : ℕ)))) = 0
  have hsum :
      (∑ i : Fin (minpoly ℚ β).natDegree,
          PerronSpace.conjEval β σ
            (((perronCofactorPoly β).coeff (i : ℕ)) ⊗ₜ[ℚ]
              (IntermediateField.AdjoinSimple.gen ℚ β ^ (i : ℕ)))) =
        eval₂ (algebraMap ℝ ℂ) (σ (IntermediateField.AdjoinSimple.gen ℚ β))
          (perronCofactorPoly β) := by
    simp_rw [PerronSpace.conjEval_tmul, map_pow, ← Complex.coe_algebraMap]
    rw [Fin.sum_univ_eq_sum_range
      (fun i ↦
        algebraMap ℝ ℂ ((perronCofactorPoly β).coeff i) *
          σ (IntermediateField.AdjoinSimple.gen ℚ β) ^ i)]
    exact (eval₂_eq_sum_range' (algebraMap ℝ ℂ) (natDegree_perronCofactorPoly_lt hβ) _).symm
  rw [hsum]
  have hev := congrArg (eval₂ (algebraMap ℝ ℂ) (σ (IntermediateField.AdjoinSimple.gen ℚ β)))
    (perronCofactorPoly_mul β)
  rw [eval₂_mul, eval₂_sub, eval₂_X, eval₂_C, eval₂_map, Complex.coe_algebraMap] at hev
  have hzero : eval₂ ((algebraMap ℝ ℂ).comp (algebraMap ℚ ℝ))
      (σ (IntermediateField.AdjoinSimple.gen ℚ β)) (minpoly ℚ β) = 0 := by
    rw [show (algebraMap ℝ ℂ).comp (algebraMap ℚ ℝ) = algebraMap ℚ ℂ from
      RingHom.ext (fun q ↦ by simp), ← aeval_def, Polynomial.aeval_algHom_apply]
    have hmin : aeval (IntermediateField.AdjoinSimple.gen ℚ β) (minpoly ℚ β) = 0 :=
      (IntermediateField.val (PerronField β)).injective (by simp [minpoly.aeval])
    rw [hmin, map_zero]
  rw [hzero] at hev
  exact (mul_eq_zero.mp hev).resolve_left (sub_ne_zero.mpr hgen_ne)

/-- `perronEigenvector hβ` belongs to `perronSlice β`. -/
theorem perronEigenvector_mem_perronSlice {β : ℝ} (hβ : IsAlgebraic ℚ β) :
    perronEigenvector hβ ∈ perronSlice β := by
  rw [mem_perronSlice_iff]
  refine ⟨domEval_perronEigenvector hβ, fun σ hσ ↦ ?_⟩
  rw [conjEval_perronEigenvector_ne hβ hσ, norm_zero]
  exact zero_lt_one

/-- `perronEigenvector hβ` belongs to `perronOpenConeSet β`. -/
theorem perronEigenvector_mem_perronOpenConeSet {β : ℝ} (hβ : IsAlgebraic ℚ β) :
    perronEigenvector hβ ∈ perronOpenConeSet β :=
  (perronEigenvector_mem_perronSlice hβ).1

/-- `perronEigenvector hβ` is an eigenvector of `1 ⊗ₜ[ℚ] gen` with eigenvalue `β`. -/
theorem mul_gen_perronEigenvector {β : ℝ} (hβ : IsAlgebraic ℚ β) :
    (1 ⊗ₜ[ℚ] IntermediateField.AdjoinSimple.gen ℚ β) * perronEigenvector hβ =
      β • perronEigenvector hβ := by
  apply perronConjPi_injective hβ
  ext σ
  simp only [perronConjPi_apply, map_mul, map_smul, Complex.real_smul, PerronSpace.conjEval_tmul,
    Complex.ofReal_one, one_mul]
  by_cases hσ : σ = PerronField.domComplexAlgHom β
  · subst hσ
    simp [PerronSpace.conjEval_domComplexAlgHom]
  · simp [conjEval_perronEigenvector_ne hβ hσ]

/-- Uniqueness of `perronEigenvector hβ`: any `v` with `domEval β v = 1` and `conjEval β σ v = 0`
for all `σ ≠ domComplexAlgHom β` equals `perronEigenvector hβ`. -/
theorem eq_perronEigenvector {β : ℝ} (hβ : IsAlgebraic ℚ β) {v : PerronSpace β}
    (h1 : PerronSpace.domEval β v = 1)
    (h0 : ∀ σ : PerronField β →ₐ[ℚ] ℂ, σ ≠ PerronField.domComplexAlgHom β →
      PerronSpace.conjEval β σ v = 0) :
    v = perronEigenvector hβ := by
  apply perronConjPi_injective hβ
  ext σ
  simp only [perronConjPi_apply]
  by_cases hσ : σ = PerronField.domComplexAlgHom β
  · rw [hσ, PerronSpace.conjEval_domComplexAlgHom, PerronSpace.conjEval_domComplexAlgHom,
      h1, domEval_perronEigenvector]
  · rw [h0 σ hσ, conjEval_perronEigenvector_ne hβ hσ]

/-- For a Perron number `β`, every non-dominant embedding `σ : ℚ⟮β⟯ →ₐ[ℚ] ℂ` satisfies
`‖σ gen‖ < β`. -/
theorem norm_algHom_gen_lt {β : ℝ} (hβ : β.IsPerron) {σ : PerronField β →ₐ[ℚ] ℂ}
    (hσ : σ ≠ PerronField.domComplexAlgHom β) :
    ‖σ (IntermediateField.AdjoinSimple.gen ℚ β)‖ < β := by
  have hroot : σ (IntermediateField.AdjoinSimple.gen ℚ β) ∈ (minpoly ℚ β).rootSet ℂ := by
    rw [mem_rootSet_of_ne (minpoly.ne_zero hβ.isIntegral.tower_top), Polynomial.aeval_algHom_apply]
    have h0 : aeval (IntermediateField.AdjoinSimple.gen ℚ β) (minpoly ℚ β) = 0 :=
      (IntermediateField.val (PerronField β)).injective (by simp [minpoly.aeval])
    rw [h0, map_zero]
  have hne : σ (IntermediateField.AdjoinSimple.gen ℚ β) ≠ (β : ℂ) := fun h ↦
    hσ ((IntermediateField.adjoin.powerBasis hβ.isIntegral.tower_top).algHom_ext (by simpa using h))
  exact hβ.norm_lt_self hroot hne

/-- **Proper invariance**: for a Perron number `β`, multiplying any nonzero vector
`v ∈ perronClosedCone β` by `1 ⊗ₜ[ℚ] gen` places it strictly inside `perronOpenConeSet β`. -/
theorem mul_gen_mem_perronOpenConeSet_of_mem_perronClosedCone {β : ℝ} (hβ : β.IsPerron)
    {v : PerronSpace β} (hv : v ∈ perronClosedCone β) (hv0 : v ≠ 0) :
    (1 ⊗ₜ[ℚ] IntermediateField.AdjoinSimple.gen ℚ β) * v ∈ perronOpenConeSet β := by
  have hβ_alg := hβ.isAlgebraic
  have hdom_pos : 0 < PerronSpace.domEval β v := domEval_pos_of_mem_perronClosedCone hβ_alg hv hv0
  have hdom_mul :
      PerronSpace.domEval β ((1 ⊗ₜ[ℚ] IntermediateField.AdjoinSimple.gen ℚ β) * v) =
        β * PerronSpace.domEval β v := by
    rw [map_mul, PerronSpace.domEval_tmul, one_mul, IntermediateField.AdjoinSimple.coe_gen]
  refine ⟨by rw [hdom_mul]; exact mul_pos hβ.pos hdom_pos, fun σ hσ ↦ ?_⟩
  rw [map_mul, PerronSpace.conjEval_tmul, Complex.ofReal_one, one_mul, norm_mul, hdom_mul]
  exact (mul_le_mul_of_nonneg_left (hv.2 σ hσ) (norm_nonneg _)).trans_lt
    (mul_lt_mul_of_pos_right (norm_algHom_gen_lt hβ hσ) hdom_pos)

end PerronCone

end NumberField
