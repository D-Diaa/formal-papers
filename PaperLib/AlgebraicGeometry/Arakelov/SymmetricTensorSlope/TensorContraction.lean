module

public import PaperLib.AlgebraicGeometry.Arakelov.SymmetricTensorSlope.KroneckerFrame

import Mathlib.LinearAlgebra.LinearIndependent.BaseChange
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.InnerProductSpace.Gram.Fischer
import TauCeti.Analysis.Matrix.PosSemidef.Determinant

/-!
# Dual Tensor Contraction, Sharp Cauchy--Schwarz, and Subquotient Gram Covolumes

Building on `PaperLib.AlgebraicGeometry.Arakelov.SymmetricTensorSlope.KroneckerFrame`, this
module formalizes dual contraction of rational tensors along integral linear functionals, the sharp
Hilbert--Schmidt Cauchy--Schwarz contraction inequality with rank-one pure-tensor equality
attainment, the Loewner positive-semidefinite subquotient Gram covolume contraction theorem, and
concrete `Fin 2 × Fin 2` sharpness and entanglement witnesses (Jean-Benoît Bost, *Duke Math. J.*
**82** (1996), 21--70, Appendix A, Huayi Chen, *J. Algebraic Geom.* **19** (2010), 575--603,
§§3--4, and Enrico Bombieri and Walter Gubler, *Heights in Diophantine Geometry*, Cambridge
University Press (2006)).

Given nonsingular metric frames `M₁ : Matrix ι₁ ι₁ ℝ` and `M₂ : Matrix ι₂ ι₂ ℝ` and an integral
covector `ξ : ι₁ → ℤ`, the contraction operator `contractLeft ξ : (ι₁ × ι₂ → ℚ) →ₗ[ℚ] (ι₂ → ℚ)`
sends any rational subspace `W ≤ (ι₁ × ι₂ → ℚ)` into `I₁ := W.map (contractLeft ξ) ≤ (ι₂ → ℚ)` with
kernel `W₁ := W ⊓ LinearMap.ker (contractLeft ξ)` contained inside the lower-rank tensor ambient
space `pureTensorSubspace (LinearMap.ker (dotIntRat ξ)) ⊤`. Comparing the covolume of `W` under
`kroneckerFrame M₁ M₂` against the covolumes of `W₁` and `I₁` provides the inductive step bounding
the maximal Arakelov slope of a tensor product of Euclidean lattices.

The main results established here are:

1. **Integral contraction and sublattice structure**: `dotIntRat`, `contractLeft`, and
   `contractLeftInt`, preservation of integral points `contractLeft_mem_intPoints`, exact integral
   kernel identification `intPoints_inf_ker_contractLeft`, rank-nullity
   `finrank_eq_finrank_inf_ker_add_finrank_map_contractLeft`, and kernel factorization
   `ker_contractLeft_eq_pureTensorSubspace`.
2. **Sharp Hilbert--Schmidt Cauchy--Schwarz contraction**: pointwise duality identity
   `mulVec_contractReal_eq_sum_dual`, contraction bound `sum_sq_mulVec_contractLeft_le`, and exact
   equality attainment `sum_sq_mulVec_contractLeft_eq_aligned_pureTensor` on rank-one pure tensors
   aligned with `(M₁ᵀ * M₁)⁻¹ *ᵥ ξ`.
3. **Subquotient Gram covolume contraction theorem**: orthogonalized block Gram determinant
   factorization `det_gram_sumElim_orthogonal_add_span`, Loewner quadratic-to-determinant Gram
   inequality `det_gram_le_pow_mul_det_gram_of_quad_le`, and the subquotient covolume bound
   `frameSubspaceCovolume_map_contractLeft_le` (together with its ratio form
   `frameSubspaceCovolume_map_contractLeft_le_div` and combined package
   `subquotient_covolume_contractLeft`).
4. **Concrete `Fin 2 × Fin 2` witnesses**: comparison between the pure tensor line
   `pureBasisLine = ℚ ∙ (e₀ ⊗ e₀)` (covolume `1`, sharp equality in contraction) and the entangled
   diagonal line `entangledDiagLine = ℚ ∙ (e₀ ⊗ e₀ + e₁ ⊗ e₁)` (indecomposable as any
   `pureTensorSubspace`, covolume `√2 > 1`, strict contraction gap), plus the primitive skewed
   entangled witness `skewEntangledLine = ℚ ∙ (2 e₀ ⊗ e₀ + e₁ ⊗ e₁)` exhibiting a proper index-`2`
   contracted integral sublattice `Γ < I₁.intPoints`.

## Main declarations

- `Arakelov.SymmetricTensorSlope.dotIntRat`,
  `Arakelov.SymmetricTensorSlope.contractLeft`,
  `Arakelov.SymmetricTensorSlope.contractLeftInt`,
  `Arakelov.SymmetricTensorSlope.contractLeft_mem_intPoints`.
- `Arakelov.SymmetricTensorSlope.mulVec_contractReal_eq_sum_dual`,
  `Arakelov.SymmetricTensorSlope.sum_sq_mulVec_contractLeft_le`,
  `Arakelov.SymmetricTensorSlope.sum_sq_mulVec_contractLeft_eq_aligned_pureTensor`.
- `Arakelov.SymmetricTensorSlope.finrank_eq_finrank_inf_ker_add_finrank_map_contractLeft`,
  `Arakelov.SymmetricTensorSlope.ker_contractLeft_eq_pureTensorSubspace`,
  `Arakelov.SymmetricTensorSlope.inf_ker_contractLeft_le_pureTensorSubspace`,
  `Arakelov.SymmetricTensorSlope.det_gram_sumElim_orthogonal_add_span`,
  `Arakelov.SymmetricTensorSlope.det_gram_le_pow_mul_det_gram_of_quad_le`,
  `Arakelov.SymmetricTensorSlope.frameSubspaceCovolume_map_contractLeft_le`,
  `Arakelov.SymmetricTensorSlope.frameSubspaceCovolume_map_contractLeft_le_div`,
  `Arakelov.SymmetricTensorSlope.subquotient_covolume_contractLeft`.
- `Arakelov.SymmetricTensorSlope.pureBasisLine`,
  `Arakelov.SymmetricTensorSlope.entangledDiagLine`,
  `Arakelov.SymmetricTensorSlope.skewEntangledLine`,
  `Arakelov.SymmetricTensorSlope.entangledDiagLine_ne_pureTensorSubspace`,
  `Arakelov.SymmetricTensorSlope.pureBasisLine_contractLeft_sharp`,
  `Arakelov.SymmetricTensorSlope.entangledDiagLine_contractLeft_strict_lt`,
  `Arakelov.SymmetricTensorSlope.skewEntangledLine_image_not_saturated`.
-/

@[expose] public section

open Matrix Module Submodule
open scoped InnerProductSpace Kronecker

namespace Arakelov.SymmetricTensorSlope

/-! ### 1. Dual Contraction Operator, Integral Lattices, and Kernel Factorization -/

/-- The rational linear functional `u ↦ ∑ i, (ξ i : ℚ) * u i` associated with an integral covector
`ξ : ι₁ → ℤ`. -/
def dotIntRat {ι₁ : Type*} [Fintype ι₁] (ξ : ι₁ → ℤ) : (ι₁ → ℚ) →ₗ[ℚ] ℚ where
  toFun u := ∑ i, (ξ i : ℚ) * u i
  map_add' u₁ u₂ := by
    simp [mul_add, Finset.sum_add_distrib]
  map_smul' c u := by
    simp [Finset.mul_sum, mul_left_comm]

/-- Evaluation of `dotIntRat ξ`. -/
@[simp]
theorem dotIntRat_apply {ι₁ : Type*} [Fintype ι₁] (ξ : ι₁ → ℤ) (u : ι₁ → ℚ) :
    dotIntRat ξ u = ∑ i, (ξ i : ℚ) * u i :=
  rfl

/-- `dotIntRat 0 = 0`. -/
@[simp]
theorem dotIntRat_zero {ι₁ : Type*} [Fintype ι₁] :
    dotIntRat (0 : ι₁ → ℤ) = 0 := by
  ext u
  simp

/-- **Left dual contraction** `contractLeft ξ : (ι₁ × ι₂ → ℚ) →ₗ[ℚ] (ι₂ → ℚ)` against an integral
functional `ξ : ι₁ → ℤ`, sending `ω` to `fun j ↦ ∑ i, (ξ i : ℚ) * ω (i, j)`. -/
def contractLeft {ι₁ ι₂ : Type*} [Fintype ι₁] (ξ : ι₁ → ℤ) :
    (ι₁ × ι₂ → ℚ) →ₗ[ℚ] (ι₂ → ℚ) where
  toFun ω j := ∑ i, (ξ i : ℚ) * ω (i, j)
  map_add' ω₁ ω₂ := by
    ext j
    simp [mul_add, Finset.sum_add_distrib]
  map_smul' c ω := by
    ext j
    simp [Finset.mul_sum, mul_left_comm]

/-- Coordinate evaluation of `contractLeft ξ ω`. -/
@[simp]
theorem contractLeft_apply {ι₁ ι₂ : Type*} [Fintype ι₁] (ξ : ι₁ → ℤ)
    (ω : ι₁ × ι₂ → ℚ) (j : ι₂) :
    contractLeft ξ ω j = ∑ i, (ξ i : ℚ) * ω (i, j) :=
  rfl

/-- Contraction by the zero covector is the zero linear map. -/
@[simp]
theorem contractLeft_zero {ι₁ ι₂ : Type*} [Fintype ι₁] :
    contractLeft (0 : ι₁ → ℤ) = (0 : (ι₁ × ι₂ → ℚ) →ₗ[ℚ] (ι₂ → ℚ)) := by
  ext ω j
  simp

/-- Action of `contractLeft ξ` on a decomposable tensor `fun (i, j) ↦ u₁ i * u₂ j`. -/
theorem contractLeft_pureTensor {ι₁ ι₂ : Type*} [Fintype ι₁] (ξ : ι₁ → ℤ)
    (u₁ : ι₁ → ℚ) (u₂ : ι₂ → ℚ) :
    contractLeft ξ (fun (i, j) ↦ u₁ i * u₂ j) = dotIntRat ξ u₁ • u₂ := by
  ext j
  simp only [contractLeft_apply, dotIntRat_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

/-- The underlying `ℤ`-linear contraction `(ι₁ × ι₂ → ℤ) →ₗ[ℤ] (ι₂ → ℤ)` on integer tensors. -/
def contractLeftInt {ι₁ ι₂ : Type*} [Fintype ι₁] (ξ : ι₁ → ℤ) :
    (ι₁ × ι₂ → ℤ) →ₗ[ℤ] (ι₂ → ℤ) where
  toFun z j := ∑ i, ξ i * z (i, j)
  map_add' z₁ z₂ := by
    ext j
    simp [mul_add, Finset.sum_add_distrib]
  map_smul' c z := by
    ext j
    simp [Finset.mul_sum, mul_left_comm]

/-- Coordinate evaluation of `contractLeftInt ξ z`. -/
@[simp]
theorem contractLeftInt_apply {ι₁ ι₂ : Type*} [Fintype ι₁] (ξ : ι₁ → ℤ)
    (z : ι₁ × ι₂ → ℤ) (j : ι₂) :
    contractLeftInt ξ z j = ∑ i, ξ i * z (i, j) :=
  rfl

/-- Integral contraction by `0` vanishes. -/
@[simp]
theorem contractLeftInt_zero {ι₁ ι₂ : Type*} [Fintype ι₁] :
    contractLeftInt (0 : ι₁ → ℤ) = (0 : (ι₁ × ι₂ → ℤ) →ₗ[ℤ] (ι₂ → ℤ)) := by
  ext z j
  simp

/-- Compatibility of `contractLeftInt` and `contractLeft` under `Int.cast` into `ℚ`. -/
theorem ratCast_contractLeftInt {ι₁ ι₂ : Type*} [Fintype ι₁] (ξ : ι₁ → ℤ)
    (z : ι₁ × ι₂ → ℤ) :
    (fun j ↦ ((contractLeftInt ξ z j : ℤ) : ℚ)) = contractLeft ξ (fun p ↦ (z p : ℚ)) := by
  ext j
  simp

/-- **Integrality preservation**: if `ω ∈ W.intPoints`, then its integral contraction
`contractLeftInt ξ ω` lies in `(W.map (contractLeft ξ)).intPoints`. -/
theorem contractLeft_mem_intPoints {ι₁ ι₂ : Type*} [Fintype ι₁] {ξ : ι₁ → ℤ}
    {W : Submodule ℚ (ι₁ × ι₂ → ℚ)} {ω : ι₁ × ι₂ → ℤ} (hω : ω ∈ Submodule.intPoints W) :
    contractLeftInt ξ ω ∈ Submodule.intPoints (W.map (contractLeft ξ)) := by
  rw [Submodule.mem_intPoints, ratCast_contractLeftInt]
  exact Submodule.mem_map_of_mem (Submodule.mem_intPoints.mp hω)

/-- Inclusion of the contracted integral lattice `(W.intPoints).map (contractLeftInt ξ)` inside the
saturated image lattice `(W.map (contractLeft ξ)).intPoints`. -/
theorem map_contractLeftInt_intPoints_le {ι₁ ι₂ : Type*} [Fintype ι₁] (ξ : ι₁ → ℤ)
    (W : Submodule ℚ (ι₁ × ι₂ → ℚ)) :
    W.intPoints.map (contractLeftInt ξ) ≤ (W.map (contractLeft ξ)).intPoints := by
  rintro _ ⟨ω, hω, rfl⟩
  exact contractLeft_mem_intPoints hω

/-- Exact identification of the integral points of `W ⊓ LinearMap.ker (contractLeft ξ)` with the
integral kernel inside `W.intPoints`. -/
theorem intPoints_inf_ker_contractLeft {ι₁ ι₂ : Type*} [Fintype ι₁] (ξ : ι₁ → ℤ)
    (W : Submodule ℚ (ι₁ × ι₂ → ℚ)) :
    (W ⊓ LinearMap.ker (contractLeft ξ)).intPoints =
      W.intPoints ⊓ LinearMap.ker (contractLeftInt ξ) := by
  ext z
  simp only [Submodule.mem_inf, Submodule.mem_intPoints, LinearMap.mem_ker]
  refine and_congr_right fun _ ↦ ?_
  rw [← ratCast_contractLeftInt ξ z, funext_iff, funext_iff]
  exact forall_congr' fun j ↦ Int.cast_eq_zero

/-- **Rank-nullity for `contractLeft ξ` restricted to a rational subspace `W`**:
`finrank ℚ W = finrank ℚ (W ⊓ ker (contractLeft ξ)) + finrank ℚ (W.map (contractLeft ξ))`. -/
theorem finrank_eq_finrank_inf_ker_add_finrank_map_contractLeft
    {ι₁ ι₂ : Type*} [Fintype ι₁] [Finite ι₂]
    (ξ : ι₁ → ℤ) (W : Submodule ℚ (ι₁ × ι₂ → ℚ)) :
    Module.finrank ℚ W =
      Module.finrank ℚ ↥(W ⊓ LinearMap.ker (contractLeft ξ)) +
        Module.finrank ℚ ↥(W.map (contractLeft ξ)) := by
  cases nonempty_fintype ι₂
  let f : W →ₗ[ℚ] (ι₂ → ℚ) := (contractLeft ξ).domRestrict W
  have hrange : LinearMap.range f = W.map (contractLeft ξ) :=
    LinearMap.range_domRestrict W (contractLeft ξ)
  have hle : W ⊓ LinearMap.ker (contractLeft ξ) ≤ W := inf_le_left
  have hker_eq : LinearMap.ker f = (W ⊓ LinearMap.ker (contractLeft ξ)).comap W.subtype := by
    ext ⟨x, hx⟩
    simp [f]
  have hker_finrank :
      Module.finrank ℚ (LinearMap.ker f) =
        Module.finrank ℚ ↥(W ⊓ LinearMap.ker (contractLeft ξ)) := by
    rw [hker_eq]
    exact LinearEquiv.finrank_eq (Submodule.comapSubtypeEquivOfLe hle)
  have hrn := LinearMap.finrank_range_add_finrank_ker f
  rw [hrange, hker_finrank, add_comm] at hrn
  exact hrn.symm

/-- Exact identification `ker (contractLeft ξ) = pureTensorSubspace (ker (dotIntRat ξ)) ⊤`. -/
theorem ker_contractLeft_eq_pureTensorSubspace {ι₁ : Type*} (ι₂ : Type*)
    [Fintype ι₁] [Finite ι₂] (ξ : ι₁ → ℤ) :
    LinearMap.ker (contractLeft (ι₂ := ι₂) ξ) =
      pureTensorSubspace (LinearMap.ker (dotIntRat ξ)) (⊤ : Submodule ℚ (ι₂ → ℚ)) := by
  classical
  cases nonempty_fintype ι₂
  refine le_antisymm (fun ω hω ↦ ?_) (Submodule.span_le.2 ?_)
  · have hdecomp : ω = ∑ j₀ : ι₂, fun (i, j) ↦
        ω (i, j₀) * (Pi.single j₀ (1 : ℚ) : ι₂ → ℚ) j := by
      ext ⟨i, j⟩
      simp [Pi.single_apply]
    rw [hdecomp]
    refine Submodule.sum_mem _ fun j₀ _ ↦ ?_
    have hu₁ : (fun i ↦ ω (i, j₀)) ∈ LinearMap.ker (dotIntRat ξ) := by
      rw [LinearMap.mem_ker, dotIntRat_apply]
      exact congrFun hω j₀
    convert pureTensor_mem_pureTensorSubspace hu₁ (Submodule.mem_top :
      (Pi.single j₀ (1 : ℚ) : ι₂ → ℚ) ∈ (⊤ : Submodule ℚ (ι₂ → ℚ))) using 1
  · rintro _ ⟨u₁, hu₁, u₂, _, rfl⟩
    rw [LinearMap.mem_ker] at hu₁
    rw [SetLike.mem_coe, LinearMap.mem_ker, contractLeft_pureTensor, hu₁, zero_smul]

/-- **Kernel subspace factorization**: the intersection `W ⊓ ker (contractLeft ξ)` lies inside
`pureTensorSubspace (ker (dotIntRat ξ)) ⊤`. -/
theorem inf_ker_contractLeft_le_pureTensorSubspace {ι₁ ι₂ : Type*} [Fintype ι₁] [Finite ι₂]
    (ξ : ι₁ → ℤ) (W : Submodule ℚ (ι₁ × ι₂ → ℚ)) :
    W ⊓ LinearMap.ker (contractLeft ξ) ≤
      pureTensorSubspace (LinearMap.ker (dotIntRat ξ)) ⊤ :=
  inf_le_right.trans_eq (ker_contractLeft_eq_pureTensorSubspace ι₂ ξ)

/-! ### 2. Sharp Real Cauchy--Schwarz Contraction Inequality -/

/-- Pointwise dual-frame identity relating `M₂ *ᵥ (contractReal ξ ω)` and the Kronecker frame
image `kroneckerFrame M₁ M₂ *ᵥ ω` when `IsUnit M₁.det`. -/
theorem mulVec_contractReal_eq_sum_dual {ι₁ ι₂ : Type*} [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂]
    {M₁ : Matrix ι₁ ι₁ ℝ} (hM₁ : IsUnit M₁.det) (M₂ : Matrix ι₂ ι₂ ℝ)
    (ξ : ι₁ → ℝ) (ω : ι₁ × ι₂ → ℝ) (j : ι₂) :
    (M₂ *ᵥ fun j' ↦ ∑ i, ξ i * ω (i, j')) j =
      ∑ a : ι₁, ((M₁⁻¹)ᵀ *ᵥ ξ) a * (kroneckerFrame M₁ M₂ *ᵥ ω) (a, j) := by
  set η : ι₁ → ℝ := (M₁⁻¹)ᵀ *ᵥ ξ
  have hξ : M₁ᵀ *ᵥ η = ξ := by
    dsimp only [η]
    rw [Matrix.mulVec_mulVec, ← Matrix.transpose_mul, Matrix.nonsing_inv_mul M₁ hM₁,
      Matrix.transpose_one, Matrix.one_mulVec]
  have hξ_coord (i : ι₁) : ξ i = ∑ a : ι₁, M₁ a i * η a := by
    have hi := congrFun hξ i
    simpa [Matrix.mulVec, dotProduct] using hi.symm
  have hLHS : (M₂ *ᵥ fun j' ↦ ∑ i, ξ i * ω (i, j')) j =
      ∑ j' : ι₂, M₂ j j' * ∑ i : ι₁, (∑ a : ι₁, M₁ a i * η a) * ω (i, j') := by
    rw [Matrix.mulVec, dotProduct]
    refine Finset.sum_congr rfl fun j' _ ↦ ?_
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← hξ_coord i]
  rw [hLHS]
  calc
    ∑ j' : ι₂, M₂ j j' * ∑ i : ι₁, (∑ a : ι₁, M₁ a i * η a) * ω (i, j')
      = ∑ j' : ι₂, ∑ i : ι₁, ∑ a : ι₁, η a * (M₁ a i * M₂ j j' * ω (i, j')) := by
          refine Finset.sum_congr rfl fun j' _ ↦ ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.sum_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun a _ ↦ ?_
          ring
    _ = ∑ j' : ι₂, ∑ a : ι₁, ∑ i : ι₁, η a * (M₁ a i * M₂ j j' * ω (i, j')) := by
          refine Finset.sum_congr rfl fun j' _ ↦ ?_
          exact Finset.sum_comm
    _ = ∑ a : ι₁, ∑ j' : ι₂, ∑ i : ι₁, η a * (M₁ a i * M₂ j j' * ω (i, j')) :=
          Finset.sum_comm
    _ = ∑ a : ι₁, ∑ i : ι₁, ∑ j' : ι₂, η a * (M₁ a i * M₂ j j' * ω (i, j')) := by
          refine Finset.sum_congr rfl fun a _ ↦ ?_
          exact Finset.sum_comm
    _ = ∑ a : ι₁, η a * (kroneckerFrame M₁ M₂ *ᵥ ω) (a, j) := by
          refine Finset.sum_congr rfl fun a _ ↦ ?_
          rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j' _ ↦ ?_
          rfl

/-- Real Cauchy--Schwarz Hilbert--Schmidt contraction inequality for an arbitrary real covector
`ξ : ι₁ → ℝ`. -/
theorem sum_sq_mulVec_contractReal_le {ι₁ ι₂ : Type*} [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂]
    {M₁ : Matrix ι₁ ι₁ ℝ} (hM₁ : IsUnit M₁.det) (M₂ : Matrix ι₂ ι₂ ℝ)
    (ξ : ι₁ → ℝ) (ω : ι₁ × ι₂ → ℝ) :
    (∑ j : ι₂, ((M₂ *ᵥ fun j' ↦ ∑ i, ξ i * ω (i, j')) j) ^ 2) ≤
      (∑ i : ι₁, (((M₁⁻¹)ᵀ *ᵥ ξ) i) ^ 2) *
        ∑ p : ι₁ × ι₂, ((kroneckerFrame M₁ M₂ *ᵥ ω) p) ^ 2 := by
  calc
    (∑ j : ι₂, ((M₂ *ᵥ fun j' ↦ ∑ i, ξ i * ω (i, j')) j) ^ 2)
      = ∑ j : ι₂, (∑ a : ι₁, ((M₁⁻¹)ᵀ *ᵥ ξ) a * (kroneckerFrame M₁ M₂ *ᵥ ω) (a, j)) ^ 2 := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [mulVec_contractReal_eq_sum_dual hM₁ M₂ ξ ω j]
    _ ≤ ∑ j : ι₂, (∑ a : ι₁, (((M₁⁻¹)ᵀ *ᵥ ξ) a) ^ 2) *
          ∑ a : ι₁, ((kroneckerFrame M₁ M₂ *ᵥ ω) (a, j)) ^ 2 := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
            (fun a ↦ ((M₁⁻¹)ᵀ *ᵥ ξ) a) (fun a ↦ (kroneckerFrame M₁ M₂ *ᵥ ω) (a, j))
    _ = (∑ a : ι₁, (((M₁⁻¹)ᵀ *ᵥ ξ) a) ^ 2) *
          ∑ j : ι₂, ∑ a : ι₁, ((kroneckerFrame M₁ M₂ *ᵥ ω) (a, j)) ^ 2 := by
          rw [← Finset.mul_sum]
    _ = (∑ i : ι₁, (((M₁⁻¹)ᵀ *ᵥ ξ) i) ^ 2) *
          ∑ p : ι₁ × ι₂, ((kroneckerFrame M₁ M₂ *ᵥ ω) p) ^ 2 := by
          congr 1
          rw [Fintype.sum_prod_type, Finset.sum_comm]

/-- **Sharp real Cauchy--Schwarz contraction bound**: for invertible `M₁` and any `M₂`,
`ξ : ι₁ → ℤ`, and `ω : ι₁ × ι₂ → ℝ`, the Euclidean squared norm of the contracted vector under `M₂`
is bounded by `‖(M₁⁻¹)ᵀ *ᵥ ξ‖₂² * ‖kroneckerFrame M₁ M₂ *ᵥ ω‖₂²`. -/
theorem sum_sq_mulVec_contractLeft_le {ι₁ ι₂ : Type*} [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂]
    {M₁ : Matrix ι₁ ι₁ ℝ} (hM₁ : IsUnit M₁.det) (M₂ : Matrix ι₂ ι₂ ℝ)
    (ξ : ι₁ → ℤ) (ω : ι₁ × ι₂ → ℝ) :
    (∑ j, ((M₂ *ᵥ fun j' ↦ ∑ i, (ξ i : ℝ) * ω (i, j')) j) ^ 2) ≤
      (∑ i, (((M₁⁻¹)ᵀ *ᵥ fun i' ↦ (ξ i' : ℝ)) i) ^ 2) *
        ∑ p, ((kroneckerFrame M₁ M₂ *ᵥ ω) p) ^ 2 :=
  sum_sq_mulVec_contractReal_le hM₁ M₂ (fun i' ↦ (ξ i' : ℝ)) ω

/-- Inverse-Gram factorization `(M₁ᵀ * M₁)⁻¹ *ᵥ x = M₁⁻¹ *ᵥ ((M₁⁻¹)ᵀ *ᵥ x)` for nonsingular `M₁`. -/
theorem inv_gram_mulVec_eq {ι₁ : Type*} [Fintype ι₁] [DecidableEq ι₁]
    {M₁ : Matrix ι₁ ι₁ ℝ} (hM₁ : IsUnit M₁.det) (x : ι₁ → ℝ) :
    (M₁ᵀ * M₁)⁻¹ *ᵥ x = M₁⁻¹ *ᵥ ((M₁⁻¹)ᵀ *ᵥ x) := by
  have hinv : (M₁ᵀ * M₁)⁻¹ = M₁⁻¹ * (M₁⁻¹)ᵀ := by
    refine Matrix.inv_eq_right_inv ?_
    calc
      (M₁ᵀ * M₁) * (M₁⁻¹ * (M₁⁻¹)ᵀ)
        = M₁ᵀ * (M₁ * M₁⁻¹) * (M₁⁻¹)ᵀ := by simp [Matrix.mul_assoc]
      _ = M₁ᵀ * (M₁⁻¹)ᵀ := by rw [Matrix.mul_nonsing_inv M₁ hM₁, Matrix.mul_one]
      _ = (M₁⁻¹ * M₁)ᵀ := by rw [← Matrix.transpose_mul]
      _ = 1 := by rw [Matrix.nonsing_inv_mul M₁ hM₁, Matrix.transpose_one]
  rw [hinv, Matrix.mulVec_mulVec]

/-- **Sharp equality attainment in Cauchy--Schwarz contraction**: on any rank-one pure tensor
`ω (i, j) = ((M₁ᵀ * M₁)⁻¹ *ᵥ ξ) i * v j` aligned with `(M₁ᵀ * M₁)⁻¹ *ᵥ ξ`, the contraction
inequality `sum_sq_mulVec_contractLeft_le` holds with exact equality. -/
theorem sum_sq_mulVec_contractLeft_eq_aligned_pureTensor
    {ι₁ ι₂ : Type*} [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂]
    {M₁ : Matrix ι₁ ι₁ ℝ} (hM₁ : IsUnit M₁.det) (M₂ : Matrix ι₂ ι₂ ℝ)
    (ξ : ι₁ → ℤ) (v : ι₂ → ℝ) :
    let u := (M₁ᵀ * M₁)⁻¹ *ᵥ fun i' ↦ (ξ i' : ℝ)
    let ω : ι₁ × ι₂ → ℝ := fun (i, j) ↦ u i * v j
    (∑ j, ((M₂ *ᵥ fun j' ↦ ∑ i, (ξ i : ℝ) * ω (i, j')) j) ^ 2) =
      (∑ i, (((M₁⁻¹)ᵀ *ᵥ fun i' ↦ (ξ i' : ℝ)) i) ^ 2) *
        ∑ p, ((kroneckerFrame M₁ M₂ *ᵥ ω) p) ^ 2 := by
  intro u ω
  set η : ι₁ → ℝ := (M₁⁻¹)ᵀ *ᵥ fun i' ↦ (ξ i' : ℝ)
  have hMu : M₁ *ᵥ u = η := by
    dsimp only [u, η]
    rw [inv_gram_mulVec_eq hM₁, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv M₁ hM₁,
      Matrix.one_mulVec]
  have hω_eq : ω = fun q : ι₁ × ι₂ ↦ u q.1 * v q.2 := rfl
  have hKω : ∀ p : ι₁ × ι₂, (kroneckerFrame M₁ M₂ *ᵥ ω) p = η p.1 * (M₂ *ᵥ v) p.2 := by
    intro p
    rw [hω_eq, kroneckerFrame_mulVec_pure M₁ M₂ u v p, hMu]
  have hLHS :
      (∑ j, ((M₂ *ᵥ fun j' ↦ ∑ i, (ξ i : ℝ) * ω (i, j')) j) ^ 2) =
        (∑ a, η a ^ 2) ^ 2 * ∑ j, ((M₂ *ᵥ v) j) ^ 2 := by
    calc
      (∑ j, ((M₂ *ᵥ fun j' ↦ ∑ i, (ξ i : ℝ) * ω (i, j')) j) ^ 2)
        = ∑ j, (∑ a, η a * (η a * (M₂ *ᵥ v) j)) ^ 2 := by
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [mulVec_contractReal_eq_sum_dual hM₁ M₂ (fun i' ↦ (ξ i' : ℝ)) ω j]
            congr 1
            refine Finset.sum_congr rfl fun a _ ↦ ?_
            rw [hKω (a, j)]
      _ = ∑ j, ((∑ a, η a ^ 2) * (M₂ *ᵥ v) j) ^ 2 := by
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            congr 1
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun a _ ↦ ?_
            ring
      _ = ∑ j, (∑ a, η a ^ 2) ^ 2 * ((M₂ *ᵥ v) j) ^ 2 := by
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            ring
      _ = (∑ a, η a ^ 2) ^ 2 * ∑ j, ((M₂ *ᵥ v) j) ^ 2 := by
            rw [← Finset.mul_sum]
  have hRHS :
      (∑ i, η i ^ 2) * (∑ p, ((kroneckerFrame M₁ M₂ *ᵥ ω) p) ^ 2) =
        (∑ a, η a ^ 2) ^ 2 * ∑ j, ((M₂ *ᵥ v) j) ^ 2 := by
    have hpure : (∑ p : ι₁ × ι₂, ((kroneckerFrame M₁ M₂ *ᵥ ω) p) ^ 2) =
        (∑ a, η a ^ 2) * ∑ j, ((M₂ *ᵥ v) j) ^ 2 := by
      simp_rw [hKω]
      exact sum_sq_pure η (M₂ *ᵥ v)
    rw [hpure]
    ring
  exact hLHS.trans hRHS.symm

/-! ### 3. Loewner Gram Determinant Bound and Subquotient Covolume Contraction -/

/-- **Block-triangular Gram determinant invariance under orthogonalization**: if `v₀ : Fin k → E`
is pointwise orthogonal to `u : Fin m → E` and each difference `v r - v₀ r` lies in the real span
of `u`, then `det (gram ℝ (Sum.elim u v)) = det (gram ℝ u) * det (gram ℝ v₀)`. -/
theorem det_gram_sumElim_orthogonal_add_span {E : Type*} [SeminormedAddCommGroup E]
    [InnerProductSpace ℝ E] {m k : ℕ} (u : Fin m → E) (v v₀ : Fin k → E)
    (horth : ∀ (a : Fin m) (r : Fin k), ⟪u a, v₀ r⟫_ℝ = 0)
    (hdiff : ∀ r : Fin k, v r - v₀ r ∈ Submodule.span ℝ (Set.range u)) :
    (Matrix.gram ℝ (Sum.elim u v)).det =
      (Matrix.gram ℝ u).det * (Matrix.gram ℝ v₀).det := by
  have hc : ∀ r : Fin k, ∃ c : Fin m → ℝ, v r = v₀ r + ∑ a : Fin m, c a • u a := by
    intro r
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp (hdiff r)
    exact ⟨c, eq_add_of_sub_eq' hc.symm⟩
  choose C hC using hc
  let T : Matrix (Fin m ⊕ Fin k) (Fin m ⊕ Fin k) ℝ :=
    Matrix.fromBlocks 1 (Matrix.of fun a r ↦ C r a) 0 1
  have hsum_rel : ∀ s : Fin m ⊕ Fin k,
      Sum.elim u v s = ∑ t : Fin m ⊕ Fin k, T t s • Sum.elim u v₀ t := by
    intro s
    cases s with
    | inl a₀ =>
      rw [Fintype.sum_sum_type]
      simp only [Sum.elim_inl, Sum.elim_inr, T, Matrix.fromBlocks_apply₁₁,
        Matrix.fromBlocks_apply₂₁, Matrix.zero_apply, zero_smul, Finset.sum_const_zero, add_zero,
        Matrix.one_apply, ite_smul, one_smul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    | inr r₀ =>
      rw [Fintype.sum_sum_type]
      simp only [Sum.elim_inr, Sum.elim_inl, T, Matrix.fromBlocks_apply₁₂,
        Matrix.fromBlocks_apply₂₂, Matrix.of_apply, Matrix.one_apply, ite_smul, one_smul,
        zero_smul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      rw [hC r₀, add_comm]
  have hgram_T :
      Matrix.gram ℝ (Sum.elim u v) = Tᵀ * Matrix.gram ℝ (Sum.elim u v₀) * T := by
    ext s₁ s₂
    have hL : Matrix.gram ℝ (Sum.elim u v) s₁ s₂ =
        ∑ x, ∑ y, T x s₁ * T y s₂ * ⟪Sum.elim u v₀ x, Sum.elim u v₀ y⟫_ℝ := by
      rw [Matrix.gram_apply, hsum_rel s₁, hsum_rel s₂, sum_inner]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [inner_sum]
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      rw [inner_smul_left, inner_smul_right, RCLike.conj_to_real]
      ring
    have hR : (Tᵀ * Matrix.gram ℝ (Sum.elim u v₀) * T) s₁ s₂ =
        ∑ x, ∑ y, T x s₁ * T y s₂ * ⟪Sum.elim u v₀ x, Sum.elim u v₀ y⟫_ℝ := by
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.gram_apply]
      calc
        ∑ y, (∑ x, T x s₁ * ⟪Sum.elim u v₀ x, Sum.elim u v₀ y⟫_ℝ) * T y s₂
          = ∑ y, ∑ x, T x s₁ * T y s₂ * ⟪Sum.elim u v₀ x, Sum.elim u v₀ y⟫_ℝ := by
              refine Finset.sum_congr rfl fun y _ ↦ ?_
              rw [Finset.sum_mul]
              refine Finset.sum_congr rfl fun x _ ↦ ?_
              ring
        _ = ∑ x, ∑ y, T x s₁ * T y s₂ * ⟪Sum.elim u v₀ x, Sum.elim u v₀ y⟫_ℝ :=
              Finset.sum_comm
    exact hL.trans hR.symm
  have hdetT : T.det = 1 := by
    dsimp only [T]
    rw [Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, Matrix.det_one, mul_one]
  have hgram_orth :
      Matrix.gram ℝ (Sum.elim u v₀) =
        Matrix.fromBlocks (Matrix.gram ℝ u) 0 0 (Matrix.gram ℝ v₀) := by
    rw [Matrix.gram_sumElim u v₀]
    have hzero : (Matrix.of fun a r ↦ ⟪u a, v₀ r⟫_ℝ) = 0 := by
      ext a r
      exact horth a r
    rw [hzero, Matrix.conjTranspose_zero]
  rw [hgram_T, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, hdetT, one_mul, mul_one,
    hgram_orth, Matrix.det_fromBlocks_zero₁₂]

/-- **Loewner quadratic-to-determinant Gram inequality**: if every linear combination of
`y : Fin k → E₂` has squared norm at most `C` times the squared norm of the same linear combination
of `v₀ : Fin k → E₁`, then `det (gram ℝ y) ≤ C ^ k * det (gram ℝ v₀)`. -/
theorem det_gram_le_pow_mul_det_gram_of_quad_le
    {E₁ E₂ : Type*} [SeminormedAddCommGroup E₁] [InnerProductSpace ℝ E₁]
    [SeminormedAddCommGroup E₂] [InnerProductSpace ℝ E₂]
    {k : ℕ} (y : Fin k → E₂) (v₀ : Fin k → E₁) {C : ℝ}
    (hquad : ∀ x : Fin k → ℝ, ‖∑ r : Fin k, x r • y r‖ ^ 2 ≤ C * ‖∑ r : Fin k, x r • v₀ r‖ ^ 2) :
    (Matrix.gram ℝ y).det ≤ C ^ k * (Matrix.gram ℝ v₀).det := by
  let G₁ : Matrix (Fin k) (Fin k) ℝ := Matrix.gram ℝ y
  let G₂ : Matrix (Fin k) (Fin k) ℝ := Matrix.gram ℝ v₀
  let D : Matrix (Fin k) (Fin k) ℝ := C • G₂ - G₁
  have hHerm : D.IsHermitian := by
    ext r s
    simp [D, G₁, G₂, Matrix.gram_apply, real_inner_comm]
  have hPSD : D.PosSemidef := by
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hHerm fun x ↦ ?_
    have h1 : star x ⬝ᵥ G₁ *ᵥ x = ‖∑ r, x r • y r‖ ^ 2 := by
      rw [Matrix.star_dotProduct_gram_mulVec, real_inner_self_eq_norm_sq]
    have h2 : star x ⬝ᵥ G₂ *ᵥ x = ‖∑ r, x r • v₀ r‖ ^ 2 := by
      rw [Matrix.star_dotProduct_gram_mulVec, real_inner_self_eq_norm_sq]
    have hsub : star x ⬝ᵥ D *ᵥ x = C * (star x ⬝ᵥ G₂ *ᵥ x) - star x ⬝ᵥ G₁ *ᵥ x := by
      simp [D, Matrix.sub_mulVec, Matrix.smul_mulVec, dotProduct_sub, dotProduct_smul, smul_eq_mul]
    rw [hsub, h1, h2]
    linarith [hquad x]
  have hle := (Matrix.posSemidef_gram ℝ y).det_le_det_add hPSD
  have hadd : G₁ + D = C • G₂ := by
    simp [D]
  rw [hadd, Matrix.det_smul, Fintype.card_fin] at hle
  exact hle

/-- **Subquotient Gram Covolume Contraction Theorem**: for nonsingular metric frames `M₁, M₂`, any
integral covector `ξ : ι₁ → ℤ`, and any rational subspace `W : Submodule ℚ (ι₁ × ι₂ → ℚ)`, setting
`W₁ := W ⊓ ker (contractLeft ξ)` and `I₁ := W.map (contractLeft ξ)`,
`frameSubspaceCovolume M₂ I₁ * frameSubspaceCovolume (kroneckerFrame M₁ M₂) W₁ ≤
  ‖(M₁⁻¹)ᵀ *ᵥ ξ‖₂ ^ finrank ℚ I₁ * frameSubspaceCovolume (kroneckerFrame M₁ M₂) W`. -/
theorem frameSubspaceCovolume_map_contractLeft_le
    {ι₁ ι₂ : Type*} [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂]
    {M₁ : Matrix ι₁ ι₁ ℝ} {M₂ : Matrix ι₂ ι₂ ℝ}
    (hM₁ : IsUnit M₁.det) (hM₂ : IsUnit M₂.det)
    (ξ : ι₁ → ℤ) (W : Submodule ℚ (ι₁ × ι₂ → ℚ)) :
    frameSubspaceCovolume M₂ (W.map (contractLeft ξ)) *
        frameSubspaceCovolume (kroneckerFrame M₁ M₂) (W ⊓ LinearMap.ker (contractLeft ξ)) ≤
      (√(∑ i, (((M₁⁻¹)ᵀ *ᵥ fun i' ↦ (ξ i' : ℝ)) i) ^ 2)) ^
          (Module.finrank ℚ (W.map (contractLeft ξ))) *
        frameSubspaceCovolume (kroneckerFrame M₁ M₂) W := by
  set W₁ : Submodule ℚ (ι₁ × ι₂ → ℚ) := W ⊓ LinearMap.ker (contractLeft ξ)
  set I₁ : Submodule ℚ (ι₂ → ℚ) := W.map (contractLeft ξ)
  set K : Matrix (ι₁ × ι₂) (ι₁ × ι₂) ℝ := kroneckerFrame M₁ M₂
  set φℤ : (ι₁ × ι₂ → ℤ) →ₗ[ℤ] (ι₂ → ℤ) := contractLeftInt ξ
  set Γ : Submodule ℤ (ι₂ → ℤ) := W.intPoints.map φℤ
  -- Step 1: Identify `finrank ℤ Γ = finrank ℚ I₁` and choose a `Fin k`-indexed `ℤ`-basis `g`.
  let bΓ₀ := Module.finBasis ℤ Γ
  have hli_ΓQ : LinearIndependent ℚ (fun r j ↦ ((bΓ₀ r : ι₂ → ℤ) j : ℚ)) := by
    have hliZ : LinearIndependent ℤ (fun r ↦ (bΓ₀ r : ι₂ → ℤ)) :=
      bΓ₀.linearIndependent.map' Γ.subtype Γ.ker_subtype
    have hQ :=
      (linearIndependent_algebraMap_comp_iff (S := ℚ) (v := fun r ↦ (bΓ₀ r : ι₂ → ℤ))).2 hliZ
    simpa [Function.comp_def] using hQ
  have hspan_ΓQ : Submodule.span ℚ (Set.range fun r j ↦ ((bΓ₀ r : ι₂ → ℤ) j : ℚ)) = I₁ := by
    refine le_antisymm (Submodule.span_le.2 ?_) ?_
    · rintro _ ⟨r, rfl⟩
      exact Submodule.mem_intPoints.mp (map_contractLeftInt_intPoints_le ξ W (bΓ₀ r).2)
    · set bW₀ := Module.finBasis ℤ W.intPoints
      have hI₁_eq : I₁ = Submodule.span ℚ
          (Set.range fun a ↦ contractLeft ξ (fun p ↦ ((bW₀ a : ι₁ × ι₂ → ℤ) p : ℚ))) := by
        dsimp only [I₁]
        conv_lhs => rw [← Submodule.span_intCast_basis_intPoints bW₀]
        rw [Submodule.map_span, ← Set.range_comp']
      rw [hI₁_eq, Submodule.span_le]
      rintro _ ⟨a, rfl⟩
      change contractLeft ξ (fun p ↦ ((bW₀ a : ι₁ × ι₂ → ℤ) p : ℚ)) ∈
        Submodule.span ℚ (Set.range fun r j ↦ ((bΓ₀ r : ι₂ → ℤ) j : ℚ))
      rw [← ratCast_contractLeftInt ξ (bW₀ a : ι₁ × ι₂ → ℤ)]
      have hmemΓ : φℤ (bW₀ a) ∈ Γ := Submodule.mem_map_of_mem (bW₀ a).2
      have hsum : (⟨φℤ (bW₀ a), hmemΓ⟩ : Γ) =
          ∑ r, bΓ₀.repr ⟨φℤ (bW₀ a), hmemΓ⟩ r • bΓ₀ r :=
        (bΓ₀.sum_repr ⟨φℤ (bW₀ a), hmemΓ⟩).symm
      have hval : φℤ (bW₀ a) = ∑ r, bΓ₀.repr ⟨φℤ (bW₀ a), hmemΓ⟩ r • (bΓ₀ r : ι₂ → ℤ) := by
        ext j
        have hj := congrArg (fun u : Γ ↦ (u : ι₂ → ℤ) j) hsum
        rw [coe_finset_sum_intSubmodule] at hj
        simpa using hj
      have hvalQ : (fun j ↦ ((φℤ (bW₀ a) j : ℤ) : ℚ)) =
          ∑ r, (bΓ₀.repr ⟨φℤ (bW₀ a), hmemΓ⟩ r : ℚ) • (fun j ↦ ((bΓ₀ r : ι₂ → ℤ) j : ℚ)) := by
        ext j
        have hj := congrFun hval j
        simp [hj, zsmul_eq_mul]
      rw [hvalQ]
      exact Submodule.sum_mem _ fun r _ ↦
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨r, rfl⟩)
  set k : ℕ := Module.finrank ℚ I₁
  have hk_eq : Module.finrank ℤ Γ = k := by
    dsimp only [k]
    rw [← hspan_ΓQ, finrank_span_eq_card hli_ΓQ, Fintype.card_fin]
  let g : Basis (Fin k) ℤ Γ := bΓ₀.reindex (finCongr hk_eq)
  -- Step 2: Split `0 → W₁.intPoints → W.intPoints → Γ → 0` into an adapted `ℤ`-basis of `W`.
  have hlift : ∀ r : Fin k, ∃ w ∈ W.intPoints, φℤ w = (g r : ι₂ → ℤ) :=
    fun r ↦ Submodule.mem_map.mp (g r).2
  choose wLift hwLift_mem hwLift_eq using hlift
  set m : ℕ := Module.finrank ℤ W₁.intPoints
  let b₁ : Basis (Fin m) ℤ W₁.intPoints := Module.finBasis ℤ W₁.intPoints
  have hW₁_le : W₁.intPoints ≤ W.intPoints := by
    rw [intPoints_inf_ker_contractLeft]
    exact inf_le_left
  let zW : Fin m ⊕ Fin k → W.intPoints :=
    Sum.elim (fun a ↦ ⟨(b₁ a : ι₁ × ι₂ → ℤ), hW₁_le (b₁ a).2⟩)
      (fun r ↦ ⟨wLift r, hwLift_mem r⟩)
  have hφ_b₁ : ∀ a : Fin m, φℤ (b₁ a : ι₁ × ι₂ → ℤ) = 0 := by
    intro a
    exact ((Submodule.ext_iff.mp (intPoints_inf_ker_contractLeft ξ W)
      (b₁ a : ι₁ × ι₂ → ℤ)).mp (b₁ a).2).2
  have hli_zW : LinearIndependent ℤ zW := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hcoe_vec : (∑ s, c s • (zW s : ι₁ × ι₂ → ℤ)) = 0 := by
      have hmap := congrArg W.intPoints.subtype hc
      simpa [map_sum] using hmap
    have hφ_sum : φℤ (∑ s, c s • (zW s : ι₁ × ι₂ → ℤ)) = 0 := by
      rw [hcoe_vec, map_zero]
    rw [Fintype.sum_sum_type, map_add, map_sum, map_sum] at hφ_sum
    simp only [zW, Sum.elim_inl, Sum.elim_inr, map_smul, hφ_b₁, smul_zero,
      Finset.sum_const_zero, zero_add, hwLift_eq] at hφ_sum
    have h_in_Γ : ∑ r : Fin k, c (Sum.inr r) • g r = 0 := by
      apply Subtype.ext
      ext j
      rw [coe_finset_sum_intSubmodule]
      simpa using congrFun hφ_sum j
    have hc_inr : ∀ r : Fin k, c (Sum.inr r) = 0 :=
      (Fintype.linearIndependent_iff.mp g.linearIndependent) (fun r ↦ c (Sum.inr r)) h_in_Γ
    have hc_inl_sum : ∑ a : Fin m, c (Sum.inl a) • b₁ a = 0 := by
      apply Subtype.ext
      ext p
      rw [coe_finset_sum_intSubmodule]
      have hp := congrFun hcoe_vec p
      rw [Fintype.sum_sum_type] at hp
      simp only [zW, Sum.elim_inl, Sum.elim_inr, hc_inr, zero_smul, Finset.sum_const_zero,
        add_zero] at hp
      simpa using hp
    have hc_inl : ∀ a : Fin m, c (Sum.inl a) = 0 :=
      (Fintype.linearIndependent_iff.mp b₁.linearIndependent) (fun a ↦ c (Sum.inl a)) hc_inl_sum
    intro s
    cases s with
    | inl a => exact hc_inl a
    | inr r => exact hc_inr r
  have hspan_zW : Submodule.span ℤ (Set.range zW) = ⊤ := by
    refine top_unique fun x _ ↦ ?_
    let y : Γ := ⟨φℤ (x : ι₁ × ι₂ → ℤ), Submodule.mem_map_of_mem x.2⟩
    let x₀ : W.intPoints := x - ∑ r : Fin k, g.repr y r • zW (Sum.inr r)
    have hx₀_mem : (x₀ : ι₁ × ι₂ → ℤ) ∈ W₁.intPoints := by
      rw [intPoints_inf_ker_contractLeft]
      refine ⟨x₀.2, ?_⟩
      change φℤ (x₀ : ι₁ × ι₂ → ℤ) = 0
      have hy_sum : y = ∑ r : Fin k, g.repr y r • g r := (g.sum_repr y).symm
      have hφ_y : (y : ι₂ → ℤ) = ∑ r : Fin k, g.repr y r • (g r : ι₂ → ℤ) := by
        ext j
        have hj := congrArg (fun u : Γ ↦ (u : ι₂ → ℤ) j) hy_sum
        rw [coe_finset_sum_intSubmodule] at hj
        simpa using hj
      have hx₀_coe :
          (x₀ : ι₁ × ι₂ → ℤ) = (x : ι₁ × ι₂ → ℤ) - ∑ r : Fin k, g.repr y r • wLift r := by
        ext p
        change (x : ι₁ × ι₂ → ℤ) p -
          ((∑ r : Fin k, g.repr y r • zW (Sum.inr r) : W.intPoints) : ι₁ × ι₂ → ℤ) p = _
        rw [coe_finset_sum_intSubmodule]
        simp [zW]
      rw [hx₀_coe, map_sub, map_sum]
      simp only [map_smul, hwLift_eq]
      exact sub_eq_zero.mpr hφ_y
    have hx₀_sum : x₀ = ∑ a : Fin m, b₁.repr ⟨(x₀ : ι₁ × ι₂ → ℤ), hx₀_mem⟩ a • zW (Sum.inl a) := by
      apply Subtype.ext
      ext p
      rw [coe_finset_sum_intSubmodule]
      have hb₁_sum : (⟨(x₀ : ι₁ × ι₂ → ℤ), hx₀_mem⟩ : W₁.intPoints) =
          ∑ a : Fin m, b₁.repr ⟨(x₀ : ι₁ × ι₂ → ℤ), hx₀_mem⟩ a • b₁ a :=
        (b₁.sum_repr ⟨(x₀ : ι₁ × ι₂ → ℤ), hx₀_mem⟩).symm
      have hp := congrArg (fun u : W₁.intPoints ↦ (u : ι₁ × ι₂ → ℤ) p) hb₁_sum
      rw [coe_finset_sum_intSubmodule] at hp
      simpa [zW] using hp
    have hx_eq : x = (∑ a : Fin m, b₁.repr ⟨(x₀ : ι₁ × ι₂ → ℤ), hx₀_mem⟩ a • zW (Sum.inl a)) +
        ∑ r : Fin k, g.repr y r • zW (Sum.inr r) := by
      rw [← hx₀_sum]
      simp [x₀]
    rw [hx_eq]
    refine Submodule.add_mem _ ?_ ?_
    · exact Submodule.sum_mem _ fun a _ ↦
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨Sum.inl a, rfl⟩)
    · exact Submodule.sum_mem _ fun r _ ↦
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨Sum.inr r, rfl⟩)
  let bW : Basis (Fin m ⊕ Fin k) ℤ W.intPoints := Basis.mk hli_zW hspan_zW.ge
  -- Step 3: Finite-index comparison between `Γ ≤ I₁.intPoints` under `M₂`.
  let bI : Basis (Fin k) ℤ I₁.intPoints :=
    (Module.finBasis ℤ I₁.intPoints).reindex (finCongr (Submodule.finrank_intPoints I₁))
  have hΓ_le_I : Γ ≤ I₁.intPoints := map_contractLeftInt_intPoints_le ξ W
  let P : Matrix (Fin k) (Fin k) ℤ :=
    Matrix.of fun r s ↦ bI.repr ⟨(g r : ι₂ → ℤ), hΓ_le_I (g r).2⟩ s
  let yΓ : Fin k → EuclideanSpace ℝ ι₂ :=
    fun r ↦ WithLp.toLp 2 (M₂ *ᵥ fun j ↦ ((g r : ι₂ → ℤ) j : ℝ))
  have hg_P : (fun r (j : ι₂) ↦ (g r : ι₂ → ℤ) j) =
      fun r j ↦ ∑ s : Fin k, P r s * (bI s : ι₂ → ℤ) j := by
    ext r j
    have hsum : (⟨(g r : ι₂ → ℤ), hΓ_le_I (g r).2⟩ : I₁.intPoints) =
        ∑ s : Fin k, P r s • bI s :=
      (bI.sum_repr ⟨(g r : ι₂ → ℤ), hΓ_le_I (g r).2⟩).symm
    have hj := congrArg (fun u : I₁.intPoints ↦ (u : ι₂ → ℤ) j) hsum
    rw [coe_finset_sum_intSubmodule] at hj
    simpa [zsmul_eq_mul] using hj
  have hAΓ_eq : frameBasisMatrix M₂ (fun r ↦ (g r : ι₂ → ℤ)) =
      P.map (Int.castRingHom ℝ) * frameBasisMatrix M₂ (fun s ↦ (bI s : ι₂ → ℤ)) := by
    rw [hg_P]
    exact frameBasisMatrix_intLinear M₂ P (fun s ↦ (bI s : ι₂ → ℤ))
  have hdet_yΓ_pos : 0 < (Matrix.gram ℝ yΓ).det := by
    have hliZ : LinearIndependent ℤ (fun r ↦ (g r : ι₂ → ℤ)) :=
      g.linearIndependent.map' Γ.subtype Γ.ker_subtype
    have hliR : LinearIndependent ℝ (fun r j ↦ ((g r : ι₂ → ℤ) j : ℝ)) := by
      have hR :=
        (linearIndependent_algebraMap_comp_iff (S := ℝ) (v := fun r ↦ (g r : ι₂ → ℤ))).2 hliZ
      simpa [Function.comp_def] using hR
    have hinj_M₂ : Function.Injective M₂.mulVecLin := by
      intro x₁ x₂ hx
      have hinv := congrArg (M₂⁻¹ *ᵥ ·) hx
      simpa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul M₂ hM₂] using hinv
    have hli_M₂ : LinearIndependent ℝ (fun r ↦ M₂ *ᵥ fun j ↦ ((g r : ι₂ → ℤ) j : ℝ)) := by
      simpa [Function.comp_def] using hliR.map' M₂.mulVecLin (LinearMap.ker_eq_bot.mpr hinj_M₂)
    have hli_yΓ : LinearIndependent ℝ yΓ := by
      simpa [yΓ, Function.comp_def] using
        hli_M₂.map' (WithLp.linearEquiv 2 ℝ (ι₂ → ℝ)).symm.toLinearMap (LinearEquiv.ker _)
    exact (Matrix.posDef_gram_of_linearIndependent hli_yΓ).det_pos
  have hcovI_le_yΓ : frameSubspaceCovolume M₂ I₁ ^ 2 ≤ (Matrix.gram ℝ yΓ).det := by
    have hgram_eq : (Matrix.gram ℝ yΓ).det =
        (P.det : ℝ) ^ 2 * frameSubspaceCovolume M₂ I₁ ^ 2 := by
      rw [← frameBasisMatrix_mul_transpose_eq_gram M₂ (fun r ↦ (g r : ι₂ → ℤ)),
        frameSubspaceCovolume_sq_eq_det_mul_transpose M₂ bI]
      change (frameBasisMatrix M₂ (fun r ↦ (g r : ι₂ → ℤ)) *
          (frameBasisMatrix M₂ (fun r ↦ (g r : ι₂ → ℤ)))ᵀ).det =
        (P.det : ℝ) ^ 2 *
          (frameBasisMatrix M₂ (fun s ↦ (bI s : ι₂ → ℤ)) *
            (frameBasisMatrix M₂ (fun s ↦ (bI s : ι₂ → ℤ)))ᵀ).det
      rw [hAΓ_eq, Matrix.transpose_mul, ← Matrix.mul_assoc,
        Matrix.mul_assoc (P.map (Int.castRingHom ℝ)), Matrix.det_mul, Matrix.det_mul,
        Matrix.det_transpose]
      have hdetP : (P.map (Int.castRingHom ℝ)).det = (P.det : ℝ) := by
        simpa using (RingHom.map_det (Int.castRingHom ℝ) P).symm
      rw [hdetP]
      ring
    have hP_ne : P.det ≠ 0 := by
      intro h0
      rw [hgram_eq, h0] at hdet_yΓ_pos
      norm_num at hdet_yΓ_pos
    have hP_sq_ge_one : (1 : ℝ) ≤ (P.det : ℝ) ^ 2 := by
      have h1Z : (1 : ℤ) ≤ P.det ^ 2 := by
        have habs : (1 : ℤ) ≤ |P.det| := Int.one_le_abs hP_ne
        nlinarith [sq_abs P.det]
      exact_mod_cast h1Z
    rw [hgram_eq]
    nlinarith [sq_nonneg (frameSubspaceCovolume M₂ I₁)]
  -- Step 4: Orthogonalize the lift basis vectors against `W₁`'s real span under `K`.
  let u : Fin m → EuclideanSpace ℝ (ι₁ × ι₂) :=
    fun a ↦ WithLp.toLp 2 (K *ᵥ fun p ↦ ((b₁ a : ι₁ × ι₂ → ℤ) p : ℝ))
  let v : Fin k → EuclideanSpace ℝ (ι₁ × ι₂) :=
    fun r ↦ WithLp.toLp 2 (K *ᵥ fun p ↦ (wLift r p : ℝ))
  let U_sub : Submodule ℝ (EuclideanSpace ℝ (ι₁ × ι₂)) := Submodule.span ℝ (Set.range u)
  have hproj : ∀ r : Fin k, ∃ u_p ∈ U_sub, ∃ v_o ∈ U_subᗮ, v r = u_p + v_o := by
    intro r
    obtain ⟨u_p, hu_p, v_o, hv_o, huv⟩ := U_sub.exists_add_mem_mem_orthogonal (v r)
    exact ⟨u_p, hu_p, v_o, hv_o, huv⟩
  choose u_proj hu_proj v_orth hv_orth hv_decomp using hproj
  have hc_proj : ∀ r : Fin k, ∃ c : Fin m → ℝ, u_proj r = ∑ a : Fin m, c a • u a := by
    intro r
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp (hu_proj r)
    exact ⟨c, hc.symm⟩
  choose C_orth hC_orth using hc_proj
  let ω_orth : Fin k → (ι₁ × ι₂ → ℝ) := fun r p ↦
    (wLift r p : ℝ) - ∑ a : Fin m, C_orth r a * ((b₁ a : ι₁ × ι₂ → ℤ) p : ℝ)
  have hv_orth_eq : ∀ r : Fin k, v_orth r = WithLp.toLp 2 (K *ᵥ ω_orth r) := by
    intro r
    have hlin : WithLp.toLp 2 (K *ᵥ ω_orth r) = v r - u_proj r := by
      ext p
      rw [hC_orth r]
      simp only [ω_orth, v, u, Matrix.mulVec, dotProduct,
        WithLp.ofLp_sub, WithLp.ofLp_sum, WithLp.ofLp_smul, Pi.sub_apply,
        Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      calc
        (∑ q, K p q * ((wLift r q : ℝ) - ∑ a, C_orth r a * ((b₁ a : ι₁ × ι₂ → ℤ) q : ℝ)))
          = (∑ q, K p q * (wLift r q : ℝ)) -
              ∑ q, ∑ a, C_orth r a * (K p q * ((b₁ a : ι₁ × ι₂ → ℤ) q : ℝ)) := by
              rw [← Finset.sum_sub_distrib]
              refine Finset.sum_congr rfl fun q _ ↦ ?_
              rw [mul_sub, Finset.mul_sum]
              congr 1
              refine Finset.sum_congr rfl fun a _ ↦ ?_
              ring
        _ = (∑ q, K p q * (wLift r q : ℝ)) -
              ∑ a, C_orth r a * ∑ q, K p q * ((b₁ a : ι₁ × ι₂ → ℤ) q : ℝ) := by
              congr 1
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun a _ ↦ ?_
              rw [← Finset.mul_sum]
    rw [hlin, hv_decomp r, add_sub_cancel_left]
  have hcontract_ω_orth : ∀ (r : Fin k) (j' : ι₂),
      (∑ i : ι₁, (ξ i : ℝ) * ω_orth r (i, j')) = ((g r : ι₂ → ℤ) j' : ℝ) := by
    intro r j'
    have hb₁_zero : ∀ a : Fin m,
        (∑ i : ι₁, (ξ i : ℝ) * ((b₁ a : ι₁ × ι₂ → ℤ) (i, j') : ℝ)) = 0 := by
      intro a
      have h0 := congrFun (hφ_b₁ a) j'
      have h0R := congrArg (Int.cast (R := ℝ)) h0
      simpa [φℤ] using h0R
    calc
      (∑ i : ι₁, (ξ i : ℝ) * ω_orth r (i, j'))
        = (∑ i : ι₁, (ξ i : ℝ) * (wLift r (i, j') : ℝ)) -
            ∑ i : ι₁, ∑ a : Fin m,
              C_orth r a * ((ξ i : ℝ) * ((b₁ a : ι₁ × ι₂ → ℤ) (i, j') : ℝ)) := by
            rw [← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            simp only [ω_orth, mul_sub, Finset.mul_sum]
            congr 1
            refine Finset.sum_congr rfl fun a _ ↦ ?_
            ring
      _ = (∑ i : ι₁, (ξ i : ℝ) * (wLift r (i, j') : ℝ)) -
            ∑ a : Fin m, C_orth r a *
              ∑ i : ι₁, (ξ i : ℝ) * ((b₁ a : ι₁ × ι₂ → ℤ) (i, j') : ℝ) := by
            congr 1
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun a _ ↦ ?_
            rw [← Finset.mul_sum]
      _ = ∑ i : ι₁, (ξ i : ℝ) * (wLift r (i, j') : ℝ) := by
            simp [hb₁_zero]
      _ = ((g r : ι₂ → ℤ) j' : ℝ) := by
            have h := congrFun (hwLift_eq r) j'
            have hR := congrArg (Int.cast (R := ℝ)) h
            simpa [φℤ] using hR
  -- Step 5: Apply Loewner Gram determinant bound on `Fin k` and combine with block factorization.
  set C_sq : ℝ := ∑ i : ι₁, (((M₁⁻¹)ᵀ *ᵥ fun i' ↦ (ξ i' : ℝ)) i) ^ 2
  have hquad : ∀ x : Fin k → ℝ,
      ‖∑ r : Fin k, x r • yΓ r‖ ^ 2 ≤ C_sq * ‖∑ r : Fin k, x r • v_orth r‖ ^ 2 := by
    intro x
    let ωx : ι₁ × ι₂ → ℝ := fun p ↦ ∑ r : Fin k, x r * ω_orth r p
    have hy_norm :
        ‖∑ r : Fin k, x r • yΓ r‖ ^ 2 =
          ∑ j : ι₂, ((M₂ *ᵥ fun j' ↦ ∑ i : ι₁, (ξ i : ℝ) * ωx (i, j')) j) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Real.norm_eq_abs, sq_abs]
      congr 1
      have hvec : (fun j' : ι₂ ↦ ∑ i : ι₁, (ξ i : ℝ) * ωx (i, j')) =
          fun j' ↦ ∑ r : Fin k, x r * ((g r : ι₂ → ℤ) j' : ℝ) := by
        ext j'
        calc
          (∑ i : ι₁, (ξ i : ℝ) * ∑ r : Fin k, x r * ω_orth r (i, j'))
            = ∑ i : ι₁, ∑ r : Fin k, x r * ((ξ i : ℝ) * ω_orth r (i, j')) := by
                refine Finset.sum_congr rfl fun i _ ↦ ?_
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun r _ ↦ ?_
                ring
          _ = ∑ r : Fin k, x r * ∑ i : ι₁, (ξ i : ℝ) * ω_orth r (i, j') := by
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun r _ ↦ ?_
                rw [← Finset.mul_sum]
          _ = ∑ r : Fin k, x r * ((g r : ι₂ → ℤ) j' : ℝ) := by
                refine Finset.sum_congr rfl fun r _ ↦ ?_
                rw [hcontract_ω_orth r j']
      rw [hvec]
      simp only [yΓ, WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply,
        Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct]
      calc
        (∑ r : Fin k, x r * ∑ j' : ι₂, M₂ j j' * ((g r : ι₂ → ℤ) j' : ℝ))
          = ∑ r : Fin k, ∑ j' : ι₂, M₂ j j' * (x r * ((g r : ι₂ → ℤ) j' : ℝ)) := by
              refine Finset.sum_congr rfl fun r _ ↦ ?_
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun j' _ ↦ ?_
              ring
        _ = ∑ j' : ι₂, M₂ j j' * ∑ r : Fin k, x r * ((g r : ι₂ → ℤ) j' : ℝ) := by
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun j' _ ↦ ?_
              rw [← Finset.mul_sum]
    have hv_norm :
        ‖∑ r : Fin k, x r • v_orth r‖ ^ 2 = ∑ p : ι₁ × ι₂, ((K *ᵥ ωx) p) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [Real.norm_eq_abs, sq_abs]
      congr 1
      simp only [hv_orth_eq, WithLp.ofLp_sum, WithLp.ofLp_smul,
        Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct, ωx]
      calc
        (∑ r : Fin k, x r * ∑ q : ι₁ × ι₂, K p q * ω_orth r q)
          = ∑ r : Fin k, ∑ q : ι₁ × ι₂, K p q * (x r * ω_orth r q) := by
              refine Finset.sum_congr rfl fun r _ ↦ ?_
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun q _ ↦ ?_
              ring
        _ = ∑ q : ι₁ × ι₂, K p q * ∑ r : Fin k, x r * ω_orth r q := by
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun q _ ↦ ?_
              rw [← Finset.mul_sum]
    rw [hy_norm, hv_norm]
    exact sum_sq_mulVec_contractLeft_le hM₁ M₂ ξ ωx
  have hloewner : (Matrix.gram ℝ yΓ).det ≤ C_sq ^ k * (Matrix.gram ℝ v_orth).det :=
    det_gram_le_pow_mul_det_gram_of_quad_le yΓ v_orth hquad
  have hgram_W :
      frameSubspaceCovolume K W ^ 2 =
        frameSubspaceCovolume K W₁ ^ 2 * (Matrix.gram ℝ v_orth).det := by
    rw [frameSubspaceCovolume_sq_eq_det_gram K bW, frameSubspaceCovolume_sq_eq_det_gram K b₁]
    have hbW_vec :
        (fun s : Fin m ⊕ Fin k ↦ WithLp.toLp 2 (K *ᵥ fun p ↦ ((bW s : ι₁ × ι₂ → ℤ) p : ℝ))) =
          Sum.elim u v := by
      ext s
      cases s with
      | inl a => simp [bW, zW, u]
      | inr r => simp [bW, zW, v]
    rw [hbW_vec]
    refine det_gram_sumElim_orthogonal_add_span u v v_orth (fun a r ↦ ?_) (fun r ↦ ?_)
    · exact Submodule.inner_right_of_mem_orthogonal
        (Submodule.subset_span (Set.mem_range_self a)) (hv_orth r)
    · rw [hv_decomp r, add_sub_cancel_right]
      exact hu_proj r
  have hC_nonneg : 0 ≤ C_sq := Finset.sum_nonneg fun i _ ↦ sq_nonneg _
  have hsq_ineq :
      (frameSubspaceCovolume M₂ I₁ * frameSubspaceCovolume K W₁) ^ 2 ≤
        ((√C_sq) ^ k * frameSubspaceCovolume K W) ^ 2 := by
    have hsqrt_pow : ((√C_sq) ^ k) ^ 2 = C_sq ^ k := by
      rw [← pow_mul, mul_comm k 2, pow_mul, Real.sq_sqrt hC_nonneg]
    calc
      (frameSubspaceCovolume M₂ I₁ * frameSubspaceCovolume K W₁) ^ 2
        = frameSubspaceCovolume M₂ I₁ ^ 2 * frameSubspaceCovolume K W₁ ^ 2 := by ring
      _ ≤ (Matrix.gram ℝ yΓ).det * frameSubspaceCovolume K W₁ ^ 2 :=
        mul_le_mul_of_nonneg_right hcovI_le_yΓ (sq_nonneg _)
      _ ≤ (C_sq ^ k * (Matrix.gram ℝ v_orth).det) * frameSubspaceCovolume K W₁ ^ 2 :=
        mul_le_mul_of_nonneg_right hloewner (sq_nonneg _)
      _ = C_sq ^ k * (frameSubspaceCovolume K W₁ ^ 2 * (Matrix.gram ℝ v_orth).det) := by ring
      _ = C_sq ^ k * frameSubspaceCovolume K W ^ 2 := by rw [← hgram_W]
      _ = ((√C_sq) ^ k * frameSubspaceCovolume K W) ^ 2 := by
        rw [mul_pow, hsqrt_pow]
  have hRHS_nonneg : 0 ≤ (√C_sq) ^ k * frameSubspaceCovolume K W :=
    mul_nonneg (pow_nonneg (Real.sqrt_nonneg _) _) (frameSubspaceCovolume_nonneg K W)
  exact le_of_pow_le_pow_left₀ two_ne_zero hRHS_nonneg hsq_ineq

/-- Divided ratio form of `frameSubspaceCovolume_map_contractLeft_le`, bounding
`frameSubspaceCovolume M₂ (W.map (contractLeft ξ))` by the quotient of `frameSubspaceCovolume` on
`W` and `W ⊓ ker (contractLeft ξ)`. -/
theorem frameSubspaceCovolume_map_contractLeft_le_div
    {ι₁ ι₂ : Type*} [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂]
    {M₁ : Matrix ι₁ ι₁ ℝ} {M₂ : Matrix ι₂ ι₂ ℝ}
    (hM₁ : IsUnit M₁.det) (hM₂ : IsUnit M₂.det)
    (ξ : ι₁ → ℤ) (W : Submodule ℚ (ι₁ × ι₂ → ℚ)) :
    frameSubspaceCovolume M₂ (W.map (contractLeft ξ)) ≤
      (√(∑ i, (((M₁⁻¹)ᵀ *ᵥ fun i' ↦ (ξ i' : ℝ)) i) ^ 2)) ^
          (Module.finrank ℚ (W.map (contractLeft ξ))) *
        (frameSubspaceCovolume (kroneckerFrame M₁ M₂) W /
          frameSubspaceCovolume (kroneckerFrame M₁ M₂) (W ⊓ LinearMap.ker (contractLeft ξ))) := by
  have hpos :
      0 < frameSubspaceCovolume (kroneckerFrame M₁ M₂) (W ⊓ LinearMap.ker (contractLeft ξ)) :=
    frameSubspaceCovolume_pos (isUnit_det_kroneckerFrame hM₁ hM₂) _
  rw [← mul_div_assoc, le_div_iff₀ hpos]
  exact frameSubspaceCovolume_map_contractLeft_le hM₁ hM₂ ξ W

/-- Combined subquotient rank-nullity, kernel pure-tensor containment, and Gram covolume
contraction package for `contractLeft ξ` on a rational subspace `W`. -/
theorem subquotient_covolume_contractLeft
    {ι₁ ι₂ : Type*} [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂]
    {M₁ : Matrix ι₁ ι₁ ℝ} {M₂ : Matrix ι₂ ι₂ ℝ}
    (hM₁ : IsUnit M₁.det) (hM₂ : IsUnit M₂.det)
    (ξ : ι₁ → ℤ) (W : Submodule ℚ (ι₁ × ι₂ → ℚ)) :
    let W₁ := W ⊓ LinearMap.ker (contractLeft ξ)
    let I₁ := W.map (contractLeft ξ)
    Module.finrank ℚ W = Module.finrank ℚ W₁ + Module.finrank ℚ I₁ ∧
      W₁ ≤ pureTensorSubspace (LinearMap.ker (dotIntRat ξ)) ⊤ ∧
      frameSubspaceCovolume M₂ I₁ * frameSubspaceCovolume (kroneckerFrame M₁ M₂) W₁ ≤
        (√(∑ i, (((M₁⁻¹)ᵀ *ᵥ fun i' ↦ (ξ i' : ℝ)) i) ^ 2)) ^ (Module.finrank ℚ I₁) *
          frameSubspaceCovolume (kroneckerFrame M₁ M₂) W :=
  ⟨finrank_eq_finrank_inf_ker_add_finrank_map_contractLeft ξ W,
    inf_ker_contractLeft_le_pureTensorSubspace ξ W,
    frameSubspaceCovolume_map_contractLeft_le hM₁ hM₂ ξ W⟩

/-! ### 4. Concrete Non-Vacuity and Sharpness Witnesses on `Fin 2 × Fin 2` -/

/-- The pure basis tensor `e₀ ⊗ e₀ : Fin 2 × Fin 2 → ℚ` supported at `(0, 0)`. -/
def pureBasisTensor : Fin 2 × Fin 2 → ℚ :=
  fun p ↦ if p = (0, 0) then 1 else 0

/-- Evaluation of `pureBasisTensor` at `(0, 0)`. -/
@[simp]
theorem pureBasisTensor_zero_zero : pureBasisTensor (0, 0) = 1 :=
  rfl

/-- The one-dimensional rational subspace `ℚ ∙ (e₀ ⊗ e₀)` in `Fin 2 × Fin 2 → ℚ`. -/
def pureBasisLine : Submodule ℚ (Fin 2 × Fin 2 → ℚ) :=
  ℚ ∙ pureBasisTensor

/-- The entangled diagonal (Bell) tensor `e₀ ⊗ e₀ + e₁ ⊗ e₁ : Fin 2 × Fin 2 → ℚ`. -/
def entangledDiagTensor : Fin 2 × Fin 2 → ℚ :=
  fun p ↦ if p.1 = p.2 then 1 else 0

/-- Diagonal evaluation of `entangledDiagTensor`. -/
@[simp]
theorem entangledDiagTensor_diag (i : Fin 2) : entangledDiagTensor (i, i) = 1 := by
  simp [entangledDiagTensor]

/-- The one-dimensional entangled diagonal subspace `ℚ ∙ (e₀ ⊗ e₀ + e₁ ⊗ e₁)` in
`Fin 2 × Fin 2 → ℚ`. -/
def entangledDiagLine : Submodule ℚ (Fin 2 × Fin 2 → ℚ) :=
  ℚ ∙ entangledDiagTensor

/-- The primitive skewed entangled tensor `2 e₀ ⊗ e₀ + e₁ ⊗ e₁ : Fin 2 × Fin 2 → ℚ`. -/
def skewEntangledTensor : Fin 2 × Fin 2 → ℚ :=
  fun p ↦ if p = (0, 0) then 2 else if p = (1, 1) then 1 else 0

/-- The rational line `ℚ ∙ (2 e₀ ⊗ e₀ + e₁ ⊗ e₁)` whose contraction along `![1, 0]` has index-`2`
integral image lattice. -/
def skewEntangledLine : Submodule ℚ (Fin 2 × Fin 2 → ℚ) :=
  ℚ ∙ skewEntangledTensor

/-- `pureBasisLine` coincides with `pureTensorSubspace (ℚ ∙ e₀) (ℚ ∙ e₀)`. -/
theorem pureBasisLine_eq_pureTensorSubspace :
    pureBasisLine =
      pureTensorSubspace (ℚ ∙ (Pi.single (0 : Fin 2) (1 : ℚ) : Fin 2 → ℚ))
        (ℚ ∙ (Pi.single (0 : Fin 2) (1 : ℚ) : Fin 2 → ℚ)) := by
  have hpure_eq : pureBasisTensor =
      fun (i, j) ↦ (Pi.single (0 : Fin 2) (1 : ℚ) : Fin 2 → ℚ) i *
        (Pi.single (0 : Fin 2) (1 : ℚ) : Fin 2 → ℚ) j := by
    ext ⟨i, j⟩
    fin_cases i
    · fin_cases j
      · simp [pureBasisTensor]
      · simp [pureBasisTensor]
    · fin_cases j
      · simp [pureBasisTensor]
      · simp [pureBasisTensor]
  refine le_antisymm ?_ (Submodule.span_le.2 ?_)
  · rw [pureBasisLine, Submodule.span_singleton_le_iff_mem, hpure_eq]
    exact pureTensor_mem_pureTensorSubspace
      (Submodule.mem_span_singleton_self _) (Submodule.mem_span_singleton_self _)
  · rintro _ ⟨u₁, hu₁, u₂, hu₂, rfl⟩
    rw [Submodule.mem_span_singleton] at hu₁ hu₂
    obtain ⟨c₁, rfl⟩ := hu₁
    obtain ⟨c₂, rfl⟩ := hu₂
    rw [SetLike.mem_coe, pureBasisLine, Submodule.mem_span_singleton]
    refine ⟨c₁ * c₂, ?_⟩
    ext ⟨i, j⟩
    rw [Pi.smul_apply, smul_eq_mul, hpure_eq]
    simp only [Pi.smul_apply, smul_eq_mul]
    ring

/-- `pureBasisLine` has dimension `1` over `ℚ`. -/
theorem finrank_pureBasisLine : Module.finrank ℚ pureBasisLine = 1 := by
  have hne : pureBasisTensor ≠ 0 := by
    intro h0
    have h00 : pureBasisTensor (0, 0) = 0 := congrFun h0 (0, 0)
    simp at h00
  exact finrank_span_singleton hne

/-- Helper constructing a `Fin 1`-indexed `ℤ`-basis of `L.intPoints` for a rational line
`L = ℚ ∙ v` generated by an integral vector `z : ι → ℤ` having a coordinate equal to `1`. -/
private noncomputable def singletonIntBasisOfCoordOne {ι : Type*}
    (z : ι → ℤ) (i₀ : ι) (hi₀ : z i₀ = 1) :
    Basis (Fin 1) ℤ (ℚ ∙ (fun i ↦ (z i : ℚ))).intPoints :=
  Basis.mk
    (v := fun _ ↦ ⟨z, Submodule.mem_intPoints.mpr (Submodule.mem_span_singleton_self _)⟩)
    (by
      rw [Fintype.linearIndependent_iff]
      intro c hc k
      fin_cases k
      have hval := congrArg
        (fun u : (ℚ ∙ (fun i ↦ (z i : ℚ))).intPoints ↦ (u : ι → ℤ) i₀) hc
      rw [coe_finset_sum_intSubmodule] at hval
      simpa [Fin.sum_univ_one, hi₀, zsmul_eq_mul] using hval)
    (top_unique fun w _ ↦ by
      obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.mp (Submodule.mem_intPoints.mp w.2)
      have hr_eq : r = ((w : ι → ℤ) i₀ : ℚ) := by
        have hi := congrFun hr i₀
        simpa [hi₀] using hi
      have hw_eq : w = (w : ι → ℤ) i₀ •
          (⟨z, Submodule.mem_intPoints.mpr (Submodule.mem_span_singleton_self _)⟩ :
            (ℚ ∙ (fun i ↦ (z i : ℚ))).intPoints) := by
        apply Subtype.ext
        ext i
        apply Int.cast_injective (α := ℚ)
        have hi := congrFun hr i
        rw [hr_eq] at hi
        simpa [zsmul_eq_mul] using hi.symm
      rw [hw_eq]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩)).ge

/-- Covolume formula for a rational line `ℚ ∙ z` generated by an integer vector with a unit
coordinate `z i₀ = 1` under the standard frame `M = 1`. -/
private theorem frameSubspaceCovolume_one_span_coord_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    (z : ι → ℤ) (i₀ : ι) (hi₀ : z i₀ = 1) :
    frameSubspaceCovolume (1 : Matrix ι ι ℝ) (ℚ ∙ (fun i ↦ (z i : ℚ))) =
      √(∑ i : ι, (z i : ℝ) ^ 2) := by
  let b := singletonIntBasisOfCoordOne z i₀ hi₀
  have hb0 : (b 0 : ι → ℤ) = z := by
    simp [b, singletonIntBasisOfCoordOne]
  rw [frameSubspaceCovolume_eq_of_basis (1 : Matrix ι ι ℝ) b]
  congr 1
  rw [Matrix.det_unique]
  simp only [Fin.default_eq_zero, Matrix.mul_apply, Matrix.of_apply, Matrix.transpose_apply,
    Matrix.one_mulVec, hb0]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

/-- The standard Euclidean covolume of `pureBasisLine` on `Fin 2 × Fin 2` is `1`. -/
theorem frameSubspaceCovolume_pureBasisLine :
    frameSubspaceCovolume
        (kroneckerFrame (1 : Matrix (Fin 2) (Fin 2) ℝ) (1 : Matrix (Fin 2) (Fin 2) ℝ))
        pureBasisLine = 1 := by
  let z : Fin 2 × Fin 2 → ℤ := fun p ↦ if p = (0, 0) then 1 else 0
  have hv : pureBasisTensor = fun p ↦ (z p : ℚ) := by
    ext p
    by_cases hp : p = (0, 0)
    · simp only [pureBasisTensor, z, hp, ↓reduceIte]
      norm_num
    · simp only [pureBasisTensor, z, hp, ↓reduceIte]
      norm_num
  rw [kroneckerFrame_one, pureBasisLine, hv,
    frameSubspaceCovolume_one_span_coord_one z (0, 0) (by simp [z]), Fintype.sum_prod_type]
  have hsum : (∑ i : Fin 2, ∑ j : Fin 2, (z (i, j) : ℝ) ^ 2) = 1 := by
    rw [Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
    norm_num [z]
  rw [hsum, Real.sqrt_one]

/-- **Sharp subquotient attainment on `pureBasisLine`**: contracting `pureBasisLine` along
`ξ = ![1, 0]` yields a rank-`1` image subspace on which `frameSubspaceCovolume_map_contractLeft_le`
holds with exact equality `1 = 1`. -/
theorem pureBasisLine_contractLeft_sharp :
    let M : Matrix (Fin 2) (Fin 2) ℝ := 1
    let ξ : Fin 2 → ℤ := ![1, 0]
    let I₁ := pureBasisLine.map (contractLeft ξ)
    let W₁ := pureBasisLine ⊓ LinearMap.ker (contractLeft ξ)
    Module.finrank ℚ I₁ = 1 ∧
      frameSubspaceCovolume M I₁ * frameSubspaceCovolume (kroneckerFrame M M) W₁ =
        (√(∑ i, (((M⁻¹)ᵀ *ᵥ fun i' ↦ (ξ i' : ℝ)) i) ^ 2)) ^ (Module.finrank ℚ I₁) *
          frameSubspaceCovolume (kroneckerFrame M M) pureBasisLine := by
  intro M ξ I₁ W₁
  let z₀ : Fin 2 → ℤ := ![1, 0]
  have himg : contractLeft ξ pureBasisTensor = fun j ↦ (z₀ j : ℚ) := by
    ext j
    fin_cases j
    · simp [contractLeft_apply, ξ, pureBasisTensor, z₀]
    · simp [contractLeft_apply, ξ, pureBasisTensor, z₀]
  have hI₁ : I₁ = ℚ ∙ (fun j ↦ (z₀ j : ℚ)) := by
    dsimp only [I₁, pureBasisLine]
    rw [Submodule.map_span, Set.image_singleton, himg]
  have hfinI : Module.finrank ℚ I₁ = 1 := by
    rw [hI₁]
    refine finrank_span_singleton ?_
    intro h0
    have h00 := congrFun h0 0
    simp [z₀] at h00
  have hW₁ : W₁ = ⊥ := by
    have hrn := finrank_eq_finrank_inf_ker_add_finrank_map_contractLeft ξ pureBasisLine
    change Module.finrank ℚ pureBasisLine = Module.finrank ℚ W₁ + Module.finrank ℚ I₁ at hrn
    rw [finrank_pureBasisLine, hfinI] at hrn
    have h0 : Module.finrank ℚ W₁ = 0 := by omega
    exact Submodule.finrank_eq_zero.mp h0
  have hcovI : frameSubspaceCovolume M I₁ = 1 := by
    dsimp only [M]
    rw [hI₁, frameSubspaceCovolume_one_span_coord_one z₀ 0 (by simp [z₀])]
    simp [z₀, Fin.sum_univ_two]
  have hdual : √(∑ i, (((M⁻¹)ᵀ *ᵥ fun i' ↦ (ξ i' : ℝ)) i) ^ 2) = 1 := by
    simp [M, ξ, Fin.sum_univ_two]
  refine ⟨hfinI, ?_⟩
  rw [hcovI, hW₁, frameSubspaceCovolume_bot, hdual, hfinI]
  dsimp only [M]
  rw [frameSubspaceCovolume_pureBasisLine]
  norm_num

/-- **Indecomposability of `entangledDiagTensor`**: `e₀ ⊗ e₀ + e₁ ⊗ e₁` is not a rank-one pure
tensor over `ℚ`. -/
theorem entangledDiagTensor_not_pure :
    ¬ ∃ (u₁ u₂ : Fin 2 → ℚ), entangledDiagTensor = fun (i, j) ↦ u₁ i * u₂ j := by
  rintro ⟨u₁, u₂, h⟩
  have h00 : u₁ 0 * u₂ 0 = 1 := by
    have := congrFun h (0, 0)
    simpa [entangledDiagTensor] using this.symm
  have h11 : u₁ 1 * u₂ 1 = 1 := by
    have := congrFun h (1, 1)
    simpa [entangledDiagTensor] using this.symm
  have h01 : u₁ 0 * u₂ 1 = 0 := by
    have := congrFun h (0, 1)
    simpa [entangledDiagTensor] using this.symm
  have hprod : (u₁ 0 * u₂ 0) * (u₁ 1 * u₂ 1) = (u₁ 0 * u₂ 1) * (u₁ 1 * u₂ 0) := by ring
  rw [h00, h11, h01] at hprod
  norm_num at hprod

/-- `entangledDiagLine` has dimension `1` over `ℚ`. -/
theorem finrank_entangledDiagLine : Module.finrank ℚ entangledDiagLine = 1 := by
  have hne : entangledDiagTensor ≠ 0 := by
    intro h0
    have h00 : entangledDiagTensor (0, 0) = 0 := congrFun h0 (0, 0)
    simp at h00
  exact finrank_span_singleton hne

/-- **Subspace entanglement**: `entangledDiagLine` is not equal to `pureTensorSubspace U₁ U₂` for
any rational subspaces `U₁, U₂ : Submodule ℚ (Fin 2 → ℚ)`. -/
theorem entangledDiagLine_ne_pureTensorSubspace
    (U₁ U₂ : Submodule ℚ (Fin 2 → ℚ)) :
    entangledDiagLine ≠ pureTensorSubspace U₁ U₂ := by
  intro hEq
  have hrank : Module.finrank ℚ U₁ * Module.finrank ℚ U₂ = 1 := by
    have hr : Module.finrank ℚ entangledDiagLine =
        Module.finrank ℚ ↥(pureTensorSubspace U₁ U₂) := by
      rw [hEq]
    rw [finrank_entangledDiagLine, finrank_pureTensorSubspace] at hr
    exact hr.symm
  have hr₁ : Module.finrank ℚ U₁ = 1 := Nat.eq_one_of_mul_eq_one_right hrank
  have hr₂ : Module.finrank ℚ U₂ = 1 := Nat.eq_one_of_mul_eq_one_left hrank
  let b₁ := Module.finBasisOfFinrankEq ℚ U₁ hr₁
  let b₂ := Module.finBasisOfFinrankEq ℚ U₂ hr₂
  have hU₁ : U₁ = ℚ ∙ (b₁ 0 : Fin 2 → ℚ) := by
    refine le_antisymm (fun x hx ↦ ?_) ((U₁.span_singleton_le_iff_mem _).mpr (b₁ 0).2)
    have hsum := (b₁.sum_repr ⟨x, hx⟩).symm
    rw [Fin.sum_univ_one] at hsum
    rw [Submodule.mem_span_singleton]
    exact ⟨b₁.repr ⟨x, hx⟩ 0, (congrArg Subtype.val hsum).symm⟩
  have hU₂ : U₂ = ℚ ∙ (b₂ 0 : Fin 2 → ℚ) := by
    refine le_antisymm (fun x hx ↦ ?_) ((U₂.span_singleton_le_iff_mem _).mpr (b₂ 0).2)
    have hsum := (b₂.sum_repr ⟨x, hx⟩).symm
    rw [Fin.sum_univ_one] at hsum
    rw [Submodule.mem_span_singleton]
    exact ⟨b₂.repr ⟨x, hx⟩ 0, (congrArg Subtype.val hsum).symm⟩
  have hpure_le :
      pureTensorSubspace U₁ U₂ ≤
        ℚ ∙ (fun (i, j) ↦ (b₁ 0 : Fin 2 → ℚ) i * (b₂ 0 : Fin 2 → ℚ) j) := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨u₁, hu₁, u₂, hu₂, rfl⟩
    rw [hU₁, Submodule.mem_span_singleton] at hu₁
    rw [hU₂, Submodule.mem_span_singleton] at hu₂
    rw [SetLike.mem_coe, Submodule.mem_span_singleton]
    obtain ⟨c₁, rfl⟩ := hu₁
    obtain ⟨c₂, rfl⟩ := hu₂
    refine ⟨c₁ * c₂, ?_⟩
    ext ⟨i, j⟩
    simp only [Pi.smul_apply, smul_eq_mul]
    ring
  have hmem : entangledDiagTensor ∈
      ℚ ∙ (fun (i, j) ↦ (b₁ 0 : Fin 2 → ℚ) i * (b₂ 0 : Fin 2 → ℚ) j) := by
    refine hpure_le ?_
    rw [← hEq]
    exact Submodule.mem_span_singleton_self entangledDiagTensor
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hmem
  refine entangledDiagTensor_not_pure ⟨c • (b₁ 0 : Fin 2 → ℚ), (b₂ 0 : Fin 2 → ℚ), ?_⟩
  ext ⟨i, j⟩
  have hij := congrFun hc.symm (i, j)
  simpa [mul_assoc] using hij

/-- The standard Euclidean covolume of the entangled diagonal line `entangledDiagLine` is `√2`. -/
theorem frameSubspaceCovolume_entangledDiagLine :
    frameSubspaceCovolume
        (kroneckerFrame (1 : Matrix (Fin 2) (Fin 2) ℝ) (1 : Matrix (Fin 2) (Fin 2) ℝ))
        entangledDiagLine = √2 := by
  let z : Fin 2 × Fin 2 → ℤ := fun p ↦ if p.1 = p.2 then 1 else 0
  have hv : entangledDiagTensor = fun p ↦ (z p : ℚ) := by
    ext p
    by_cases hp : p.1 = p.2
    · simp only [entangledDiagTensor, z, hp, ↓reduceIte]
      norm_num
    · simp only [entangledDiagTensor, z, hp, ↓reduceIte]
      norm_num
  rw [kroneckerFrame_one, entangledDiagLine, hv,
    frameSubspaceCovolume_one_span_coord_one z (0, 0) (by simp [z]), Fintype.sum_prod_type]
  simp [z]

/-- **Entanglement covolume penalty**: on `Fin 2 × Fin 2` with the standard Euclidean metric,
`pureBasisLine` has strictly smaller covolume (`1`) than `entangledDiagLine` (`√2`), corresponding
to an Arakelov degree drop of `(1 / 2) * log 2`. -/
theorem frameSubspaceCovolume_pureBasisLine_lt_entangledDiagLine :
    frameSubspaceCovolume
        (kroneckerFrame (1 : Matrix (Fin 2) (Fin 2) ℝ) (1 : Matrix (Fin 2) (Fin 2) ℝ))
        pureBasisLine <
      frameSubspaceCovolume
        (kroneckerFrame (1 : Matrix (Fin 2) (Fin 2) ℝ) (1 : Matrix (Fin 2) (Fin 2) ℝ))
        entangledDiagLine := by
  rw [frameSubspaceCovolume_pureBasisLine, frameSubspaceCovolume_entangledDiagLine]
  exact Real.one_lt_sqrt_two

/-- **Strict subquotient contraction gap on `entangledDiagLine`**: contracting `entangledDiagLine`
along `ξ = ![1, 0]` produces a strict inequality `1 < √2` between the left-hand and right-hand
sides of `frameSubspaceCovolume_map_contractLeft_le`. -/
theorem entangledDiagLine_contractLeft_strict_lt :
    let M : Matrix (Fin 2) (Fin 2) ℝ := 1
    let ξ : Fin 2 → ℤ := ![1, 0]
    let I₁ := entangledDiagLine.map (contractLeft ξ)
    let W₁ := entangledDiagLine ⊓ LinearMap.ker (contractLeft ξ)
    frameSubspaceCovolume M I₁ * frameSubspaceCovolume (kroneckerFrame M M) W₁ <
      (√(∑ i, (((M⁻¹)ᵀ *ᵥ fun i' ↦ (ξ i' : ℝ)) i) ^ 2)) ^ (Module.finrank ℚ I₁) *
        frameSubspaceCovolume (kroneckerFrame M M) entangledDiagLine := by
  intro M ξ I₁ W₁
  let z₀ : Fin 2 → ℤ := ![1, 0]
  have himg : contractLeft ξ entangledDiagTensor = fun j ↦ (z₀ j : ℚ) := by
    ext j
    fin_cases j
    · simp [contractLeft_apply, ξ, entangledDiagTensor, z₀]
    · simp [contractLeft_apply, ξ, entangledDiagTensor, z₀]
  have hI₁ : I₁ = ℚ ∙ (fun j ↦ (z₀ j : ℚ)) := by
    dsimp only [I₁, entangledDiagLine]
    rw [Submodule.map_span, Set.image_singleton, himg]
  have hfinI : Module.finrank ℚ I₁ = 1 := by
    rw [hI₁]
    refine finrank_span_singleton ?_
    intro h0
    have h00 := congrFun h0 0
    simp [z₀] at h00
  have hW₁ : W₁ = ⊥ := by
    have hrn := finrank_eq_finrank_inf_ker_add_finrank_map_contractLeft ξ entangledDiagLine
    change Module.finrank ℚ entangledDiagLine = Module.finrank ℚ W₁ + Module.finrank ℚ I₁ at hrn
    rw [finrank_entangledDiagLine, hfinI] at hrn
    have h0 : Module.finrank ℚ W₁ = 0 := by omega
    exact Submodule.finrank_eq_zero.mp h0
  have hcovI : frameSubspaceCovolume M I₁ = 1 := by
    dsimp only [M]
    rw [hI₁, frameSubspaceCovolume_one_span_coord_one z₀ 0 (by simp [z₀])]
    simp [z₀, Fin.sum_univ_two]
  have hdual : √(∑ i, (((M⁻¹)ᵀ *ᵥ fun i' ↦ (ξ i' : ℝ)) i) ^ 2) = 1 := by
    simp [M, ξ, Fin.sum_univ_two]
  rw [hcovI, hW₁, frameSubspaceCovolume_bot, hdual, hfinI]
  dsimp only [M]
  rw [frameSubspaceCovolume_entangledDiagLine]
  simpa using Real.one_lt_sqrt_two

/-- **Non-saturation of contracted integral lattices**: for `skewEntangledLine =
ℚ ∙ (2 e₀ ⊗ e₀ + e₁ ⊗ e₁)` and `ξ = ![1, 0]`, the contracted integral lattice
`skewEntangledLine.intPoints.map (contractLeftInt ξ)` is strictly contained in the saturated image
lattice `(skewEntangledLine.map (contractLeft ξ)).intPoints`, witnessing that the finite-index
factor `|det P| ≥ 1` in the subquotient covolume proof can exceed `1`. -/
theorem skewEntangledLine_image_not_saturated :
    let ξ : Fin 2 → ℤ := ![1, 0]
    skewEntangledLine.intPoints.map (contractLeftInt ξ) <
      (skewEntangledLine.map (contractLeft ξ)).intPoints := by
  intro ξ
  refine lt_of_le_of_ne (map_contractLeftInt_intPoints_le ξ skewEntangledLine) ?_
  intro hEq
  let e₀ : Fin 2 → ℤ := ![1, 0]
  have he₀_mem : e₀ ∈ (skewEntangledLine.map (contractLeft ξ)).intPoints := by
    rw [Submodule.mem_intPoints, Submodule.mem_map]
    refine ⟨(1 / 2 : ℚ) • skewEntangledTensor,
      Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _), ?_⟩
    ext j
    fin_cases j
    · simp [contractLeft_apply, ξ, skewEntangledTensor, e₀]
    · simp [contractLeft_apply, ξ, skewEntangledTensor, e₀]
  rw [← hEq, Submodule.mem_map] at he₀_mem
  obtain ⟨w, hw_mem, hw_eq⟩ := he₀_mem
  obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.mp (Submodule.mem_intPoints.mp hw_mem)
  have hr_int : r = (w (1, 1) : ℚ) := by
    have h11 := congrFun hr (1, 1)
    simpa [skewEntangledTensor] using h11
  have hw00 : w (0, 0) = 2 * w (1, 1) := by
    apply Int.cast_injective (α := ℚ)
    have h00 := congrFun hr (0, 0)
    rw [hr_int] at h00
    simpa [skewEntangledTensor, mul_comm] using h00.symm
  have h1 : 2 * w (1, 1) = 1 := by
    have h0 := congrFun hw_eq 0
    simpa [contractLeftInt_apply, ξ, e₀, Fin.sum_univ_two, hw00] using h0
  omega

end Arakelov.SymmetricTensorSlope

end
