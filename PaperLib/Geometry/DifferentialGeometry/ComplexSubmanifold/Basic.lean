module

public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
public import Mathlib.LinearAlgebra.Matrix.BilinearForm
public import Mathlib.LinearAlgebra.UnitaryGroup

import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import TauCeti.LinearAlgebra.Matrix.OrthogonalGroup.Basic

/-!
# Extrinsic Differential Geometry of Complex Analytic Submanifolds

Foundational extrinsic differential geometry for complex analytic maps `x : (Fin n → ℂ) →
(Fin p → ℂ)` with respect to the complex bilinear dot product `u ⬝ᵥ v`:

1. **Coordinate tangents, second derivatives, and first fundamental form**:
   `ComplexSubmanifold.coordTangent`, `ComplexSubmanifold.coordSecondDeriv`,
   `ComplexSubmanifold.firstFundForm`, `ComplexSubmanifold.IsAnalyticImmersion`,
   `ComplexSubmanifold.IsNonisotropicImmersion`.
2. **Tangent/normal splitting and second fundamental form**:
   `ComplexSubmanifold.tangentSubmodule`, `ComplexSubmanifold.bilinearOrthogonal`,
   `ComplexSubmanifold.projTangent`, `ComplexSubmanifold.projNormal`,
   `ComplexSubmanifold.secondFundForm`, orthogonality, symmetry, and projection properties.
3. **Conjugate systems, isothermal-conjugate systems, and isometries**:
   `ComplexSubmanifold.IsConjugateSystemOn`, `ComplexSubmanifold.IsIsothermalConjugateCodimOneOn`,
   `ComplexSubmanifold.IsIsometricOn`, and Euclidean rigid-motion invariance.
4. **Christoffel symbols, Riemann curvature, Gauss formula, and Gauss equation**:
   `ComplexSubmanifold.christoffelFirst`, `ComplexSubmanifold.christoffel`,
   `ComplexSubmanifold.riemannCoord`, `ComplexSubmanifold.gaussFormula`,
   `ComplexSubmanifold.gaussEquation`, and isometric invariance of curvature.
5. **Weingarten focal pairs and rolling motions**:
   `ComplexSubmanifold.IsFocalPairOn`, `ComplexSubmanifold.IsRollingMotion`, and rigid-motion
   composition/inversion identities.

## Main declarations

- `ComplexSubmanifold.coordTangent`, `ComplexSubmanifold.coordSecondDeriv`,
  `ComplexSubmanifold.firstFundForm`, `ComplexSubmanifold.IsAnalyticImmersion`,
  `ComplexSubmanifold.IsNonisotropicImmersion`
- `ComplexSubmanifold.tangentSubmodule`, `ComplexSubmanifold.bilinearOrthogonal`,
  `ComplexSubmanifold.projTangent`, `ComplexSubmanifold.projNormal`,
  `ComplexSubmanifold.secondFundForm`
- `ComplexSubmanifold.IsConjugateSystemOn`, `ComplexSubmanifold.IsIsothermalConjugateCodimOneOn`,
  `ComplexSubmanifold.IsIsometricOn`
- `ComplexSubmanifold.christoffelFirst`, `ComplexSubmanifold.christoffel`,
  `ComplexSubmanifold.riemannCoord`, `ComplexSubmanifold.gaussFormula`,
  `ComplexSubmanifold.gaussEquation`
- `ComplexSubmanifold.IsFocalPairOn`, `ComplexSubmanifold.IsRollingMotion`
-/

@[expose] public section

open Filter Metric Set Topology
open scoped Matrix

namespace ComplexSubmanifold

/-! ### 1. Coordinate Tangents, Second Derivatives, and First Fundamental Form -/

section FirstOrder

/-- The `j`-th complex coordinate tangent vector `∂_{u^j} x(u) = Dx(u)(e_j)`. -/
noncomputable def coordTangent {n p : ℕ} (x : (Fin n → ℂ) → (Fin p → ℂ))
    (u : Fin n → ℂ) (j : Fin n) : Fin p → ℂ :=
  fderiv ℂ x u (Pi.single j 1)

theorem coordTangent_def {n p : ℕ} (x : (Fin n → ℂ) → (Fin p → ℂ))
    (u : Fin n → ℂ) (j : Fin n) :
    coordTangent x u j = fderiv ℂ x u (Pi.single j 1) := rfl

/-- The `(j, k)` complex coordinate second partial derivative `∂_{u^j}(∂_{u^k} x)(u)`. -/
noncomputable def coordSecondDeriv {n p : ℕ} (x : (Fin n → ℂ) → (Fin p → ℂ))
    (u : Fin n → ℂ) (j k : Fin n) : Fin p → ℂ :=
  fderiv ℂ (fun v ↦ coordTangent x v k) u (Pi.single j 1)

theorem coordSecondDeriv_def {n p : ℕ} (x : (Fin n → ℂ) → (Fin p → ℂ))
    (u : Fin n → ℂ) (j k : Fin n) :
    coordSecondDeriv x u j k = fderiv ℂ (fun v ↦ coordTangent x v k) u (Pi.single j 1) := rfl

/-- Expansion of the Fréchet derivative `fderiv ℂ x u v` in coordinate tangent vectors. -/
theorem fderiv_apply_eq_sum {n p : ℕ} (x : (Fin n → ℂ) → (Fin p → ℂ))
    (u v : Fin n → ℂ) :
    fderiv ℂ x u v = ∑ j : Fin n, v j • coordTangent x u j := by
  have hv : v = ∑ j : Fin n, v j • (Pi.single j (1 : ℂ) : Fin n → ℂ) := by
    ext i
    simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [hv]
  simp only [map_sum, map_smul, coordTangent_def]

/-- Coordinate tangent vectors are analytic wherever `x` is analytic. -/
theorem analyticAt_coordTangent {n p : ℕ} {x : (Fin n → ℂ) → (Fin p → ℂ)} {u : Fin n → ℂ}
    (hx : AnalyticAt ℂ x u) (j : Fin n) :
    AnalyticAt ℂ (fun v ↦ coordTangent x v j) u := by
  change AnalyticAt ℂ
    ((ContinuousLinearMap.apply ℂ (Fin p → ℂ) (Pi.single j (1 : ℂ))) ∘ fderiv ℂ x) u
  exact (ContinuousLinearMap.analyticAt _ _).comp hx.fderiv

/-- Second coordinate derivatives agree with the second Fréchet derivative of `x`. -/
theorem coordSecondDeriv_eq_snd_fderiv {n p : ℕ} {x : (Fin n → ℂ) → (Fin p → ℂ)}
    {u : Fin n → ℂ} (hx : AnalyticAt ℂ x u) (j k : Fin n) :
    coordSecondDeriv x u j k = fderiv ℂ (fderiv ℂ x) u (Pi.single j 1) (Pi.single k 1) := by
  rw [coordSecondDeriv_def]
  have h1 : DifferentiableAt ℂ (fderiv ℂ x) u := hx.fderiv.differentiableAt
  have h2 := h1.hasFDerivAt.clm_apply (hasFDerivAt_const (Pi.single k (1 : ℂ)) u)
  simpa [coordTangent_def] using congrArg (· (Pi.single j 1)) h2.fderiv

/-- Mixed coordinate second derivatives commute at any analytic point. -/
theorem coordSecondDeriv_comm {n p : ℕ} {x : (Fin n → ℂ) → (Fin p → ℂ)} {u : Fin n → ℂ}
    (hx : AnalyticAt ℂ x u) (j k : Fin n) :
    coordSecondDeriv x u j k = coordSecondDeriv x u k j := by
  rw [coordSecondDeriv_eq_snd_fderiv hx j k, coordSecondDeriv_eq_snd_fderiv hx k j]
  exact (hx.contDiffAt (n := (2 : ℕ))).isSymmSndFDerivAt (by simp) _ _

/-- Coordinate tangents commute with post-composition by a constant affine rigid motion. -/
theorem coordTangent_const_affine {n p : ℕ} (Q : Matrix (Fin p) (Fin p) ℂ) (t : Fin p → ℂ)
    {x : (Fin n → ℂ) → (Fin p → ℂ)} {u : Fin n → ℂ} (hx : DifferentiableAt ℂ x u)
    (j : Fin n) :
    coordTangent (fun v ↦ Q *ᵥ x v + t) u j = Q *ᵥ coordTangent x u j := by
  let QL : (Fin p → ℂ) →L[ℂ] (Fin p → ℂ) := Matrix.mulVecLin Q |>.toContinuousLinearMap
  have hd : HasFDerivAt (fun v ↦ QL (x v) + t) (QL.comp (fderiv ℂ x u)) u :=
    (QL.hasFDerivAt.comp u hx.hasFDerivAt).add_const t
  have hfun : (fun v ↦ Q *ᵥ x v + t) = fun v ↦ QL (x v) + t := rfl
  rw [coordTangent_def, hfun, hd.fderiv]
  rfl

/-- Second derivatives commute with post-composition by a constant affine map. -/
theorem coordSecondDeriv_const_affine {n p : ℕ} (Q : Matrix (Fin p) (Fin p) ℂ) (t : Fin p → ℂ)
    {x : (Fin n → ℂ) → (Fin p → ℂ)} {U : Set (Fin n → ℂ)} (hU : IsOpen U)
    (hx : AnalyticOnNhd ℂ x U) {u : Fin n → ℂ} (hu : u ∈ U) (j k : Fin n) :
    coordSecondDeriv (fun v ↦ Q *ᵥ x v + t) u j k = Q *ᵥ coordSecondDeriv x u j k := by
  let QL : (Fin p → ℂ) →L[ℂ] (Fin p → ℂ) := Matrix.mulVecLin Q |>.toContinuousLinearMap
  have hev : (fun v ↦ coordTangent (fun w ↦ Q *ᵥ x w + t) v k) =ᶠ[𝓝 u]
      fun v ↦ QL (coordTangent x v k) := by
    filter_upwards [hU.mem_nhds hu] with v hv
    exact coordTangent_const_affine Q t (hx v hv).differentiableAt k
  have htan : DifferentiableAt ℂ (fun v ↦ coordTangent x v k) u :=
    (analyticAt_coordTangent (hx u hu) k).differentiableAt
  have hcomp : fderiv ℂ (fun v ↦ QL (coordTangent x v k)) u =
      QL.comp (fderiv ℂ (fun v ↦ coordTangent x v k) u) :=
    (QL.hasFDerivAt.comp u htan.hasFDerivAt).fderiv
  rw [coordSecondDeriv_def, hev.fderiv_eq, hcomp]
  rfl

/-- The complexified first fundamental form `g_{jk}(u) = ∂_{u^j} x(u) ⬝ᵥ ∂_{u^k} x(u)`. -/
noncomputable def firstFundForm {n p : ℕ} (x : (Fin n → ℂ) → (Fin p → ℂ))
    (u : Fin n → ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun j k ↦ coordTangent x u j ⬝ᵥ coordTangent x u k

theorem firstFundForm_def {n p : ℕ} (x : (Fin n → ℂ) → (Fin p → ℂ)) (u : Fin n → ℂ) :
    firstFundForm x u = Matrix.of fun j k ↦ coordTangent x u j ⬝ᵥ coordTangent x u k := rfl

@[simp]
theorem firstFundForm_apply {n p : ℕ} (x : (Fin n → ℂ) → (Fin p → ℂ)) (u : Fin n → ℂ)
    (j k : Fin n) :
    firstFundForm x u j k = coordTangent x u j ⬝ᵥ coordTangent x u k := rfl

theorem firstFundForm_isSymm {n p : ℕ} (x : (Fin n → ℂ) → (Fin p → ℂ)) (u : Fin n → ℂ) :
    (firstFundForm x u).IsSymm := by
  ext j k
  simp [firstFundForm_apply, dotProduct_comm]

theorem fderiv_dotProduct_eq_firstFundForm {n p : ℕ} (x : (Fin n → ℂ) → (Fin p → ℂ))
    (u v w : Fin n → ℂ) :
    fderiv ℂ x u v ⬝ᵥ fderiv ℂ x u w =
      ∑ j : Fin n, ∑ k : Fin n, v j * w k * firstFundForm x u j k := by
  rw [fderiv_apply_eq_sum x u v, fderiv_apply_eq_sum x u w, sum_dotProduct]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [dotProduct_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, firstFundForm_apply]
  ring

/-- Local invariance of the first fundamental form under complex affine orthogonal motions. -/
theorem firstFundForm_const_orthogonal_affine {n p : ℕ} {Q : Matrix (Fin p) (Fin p) ℂ}
    (hQ : Q ∈ Matrix.orthogonalGroup (Fin p) ℂ) (t : Fin p → ℂ)
    {x : (Fin n → ℂ) → (Fin p → ℂ)} {u : Fin n → ℂ} (hx : DifferentiableAt ℂ x u) :
    firstFundForm (fun v ↦ Q *ᵥ x v + t) u = firstFundForm x u := by
  ext j k
  rw [firstFundForm_apply, firstFundForm_apply,
    coordTangent_const_affine Q t hx j, coordTangent_const_affine Q t hx k]
  exact Matrix.mem_orthogonalGroup_iff_dotProduct_mulVec.mp hQ _ _

/-- A map `x : (Fin n → ℂ) → (Fin p → ℂ)` is a **complex analytic immersion** on `U` if it is
analytic on `U` and `fderiv ℂ x u` is injective at every `u ∈ U`. -/
def IsAnalyticImmersion {n p : ℕ} (x : (Fin n → ℂ) → (Fin p → ℂ))
    (U : Set (Fin n → ℂ)) : Prop :=
  AnalyticOnNhd ℂ x U ∧ ∀ u ∈ U, Function.Injective (fderiv ℂ x u)

theorem isAnalyticImmersion_iff {n p : ℕ} (x : (Fin n → ℂ) → (Fin p → ℂ))
    (U : Set (Fin n → ℂ)) :
    IsAnalyticImmersion x U ↔ AnalyticOnNhd ℂ x U ∧ ∀ u ∈ U, Function.Injective (fderiv ℂ x u) :=
  Iff.rfl

/-- An analytic immersion is **non-isotropic** on `U` if its complexified first fundamental form
is nondegenerate (`det ≠ 0`) everywhere on `U`. -/
def IsNonisotropicImmersion {n p : ℕ} (x : (Fin n → ℂ) → (Fin p → ℂ))
    (U : Set (Fin n → ℂ)) : Prop :=
  IsAnalyticImmersion x U ∧ ∀ u ∈ U, (firstFundForm x u).det ≠ 0

theorem isNonisotropicImmersion_iff {n p : ℕ} (x : (Fin n → ℂ) → (Fin p → ℂ))
    (U : Set (Fin n → ℂ)) :
    IsNonisotropicImmersion x U ↔
      IsAnalyticImmersion x U ∧ ∀ u ∈ U, (firstFundForm x u).det ≠ 0 :=
  Iff.rfl

theorem isAnalyticImmersion_of_firstFundForm_det_ne_zero {n p : ℕ}
    {x : (Fin n → ℂ) → (Fin p → ℂ)} {U : Set (Fin n → ℂ)}
    (han : AnalyticOnNhd ℂ x U) (hdet : ∀ u ∈ U, (firstFundForm x u).det ≠ 0) :
    IsNonisotropicImmersion x U := by
  refine ⟨⟨han, fun u hu v₁ v₂ hv ↦ ?_⟩, hdet⟩
  have hsub : fderiv ℂ x u (v₁ - v₂) = 0 := by rw [map_sub, hv, sub_self]
  have hmv : firstFundForm x u *ᵥ (v₁ - v₂) = 0 := by
    ext j
    have hdot : coordTangent x u j ⬝ᵥ fderiv ℂ x u (v₁ - v₂) = 0 := by rw [hsub, dotProduct_zero]
    rw [fderiv_apply_eq_sum, dotProduct_sum] at hdot
    calc
      (firstFundForm x u *ᵥ (v₁ - v₂)) j
          = ∑ i : Fin n, (coordTangent x u j ⬝ᵥ coordTangent x u i) * (v₁ - v₂) i := rfl
      _ = ∑ i : Fin n, coordTangent x u j ⬝ᵥ ((v₁ - v₂) i • coordTangent x u i) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [dotProduct_smul, smul_eq_mul, mul_comm]
      _ = 0 := hdot
  exact sub_eq_zero.mp (Matrix.mulVec_injective_of_det_ne_zero (hdet u hu) (by simpa using hmv))

end FirstOrder

/-! ### 2. Tangent/Normal Splitting and Second Fundamental Form -/

section SecondOrder

/-- Tangent submodule `im(Dx(u))` inside `Fin p → ℂ`. -/
noncomputable def tangentSubmodule {n p : ℕ} (x : (Fin n → ℂ) → (Fin p → ℂ))
    (u : Fin n → ℂ) : Submodule ℂ (Fin p → ℂ) :=
  LinearMap.range (fderiv ℂ x u).toLinearMap

theorem tangentSubmodule_def {n p : ℕ} (x : (Fin n → ℂ) → (Fin p → ℂ)) (u : Fin n → ℂ) :
    tangentSubmodule x u = LinearMap.range (fderiv ℂ x u).toLinearMap := rfl

theorem coordTangent_mem_tangentSubmodule {n p : ℕ} (x : (Fin n → ℂ) → (Fin p → ℂ))
    (u : Fin n → ℂ) (j : Fin n) :
    coordTangent x u j ∈ tangentSubmodule x u :=
  ⟨Pi.single j 1, rfl⟩

theorem tangentSubmodule_eq_span {n p : ℕ} (x : (Fin n → ℂ) → (Fin p → ℂ)) (u : Fin n → ℂ) :
    tangentSubmodule x u = Submodule.span ℂ (Set.range (coordTangent x u)) := by
  apply le_antisymm
  · rintro _ ⟨v, rfl⟩
    change fderiv ℂ x u v ∈ _
    rw [fderiv_apply_eq_sum]
    exact Submodule.sum_mem _ fun j _ ↦
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  · rw [Submodule.span_le]
    rintro _ ⟨j, rfl⟩
    exact coordTangent_mem_tangentSubmodule x u j

/-- Orthogonal complement of `W` with respect to the complex symmetric bilinear dot product. -/
def bilinearOrthogonal {p : ℕ} (W : Submodule ℂ (Fin p → ℂ)) : Submodule ℂ (Fin p → ℂ) :=
  (Matrix.toBilin' (1 : Matrix (Fin p) (Fin p) ℂ)).orthogonal W

theorem bilinearOrthogonal_def {p : ℕ} (W : Submodule ℂ (Fin p → ℂ)) :
    bilinearOrthogonal W = (Matrix.toBilin' (1 : Matrix (Fin p) (Fin p) ℂ)).orthogonal W := rfl

@[simp]
theorem mem_bilinearOrthogonal_iff {p : ℕ} {W : Submodule ℂ (Fin p → ℂ)} {v : Fin p → ℂ} :
    v ∈ bilinearOrthogonal W ↔ ∀ w ∈ W, w ⬝ᵥ v = 0 := by
  simp only [bilinearOrthogonal_def, LinearMap.BilinForm.mem_orthogonal_iff,
    Matrix.toBilin'_apply', Matrix.one_mulVec]

theorem mem_bilinearOrthogonal_tangentSubmodule_iff {n p : ℕ}
    {x : (Fin n → ℂ) → (Fin p → ℂ)} {u : Fin n → ℂ} {v : Fin p → ℂ} :
    v ∈ bilinearOrthogonal (tangentSubmodule x u) ↔ ∀ j : Fin n, coordTangent x u j ⬝ᵥ v = 0 := by
  rw [mem_bilinearOrthogonal_iff, tangentSubmodule_eq_span]
  constructor
  · intro h j
    exact h _ (Submodule.subset_span ⟨j, rfl⟩)
  · intro h w hw
    induction hw using Submodule.span_induction with
    | mem _ hmem => obtain ⟨j, rfl⟩ := hmem; exact h j
    | zero => simp
    | add _ _ _ _ ha hb => rw [add_dotProduct, ha, hb, add_zero]
    | smul c _ _ ha => rw [smul_dotProduct, ha, smul_zero]

/-- Complex bilinear orthogonal projection onto `tangentSubmodule x u`. -/
noncomputable def projTangent {n p : ℕ} (x : (Fin n → ℂ) → (Fin p → ℂ))
    (u : Fin n → ℂ) (w : Fin p → ℂ) : Fin p → ℂ :=
  ∑ j : Fin n, (∑ k : Fin n, (firstFundForm x u)⁻¹ j k * (coordTangent x u k ⬝ᵥ w)) •
    coordTangent x u j

theorem projTangent_def {n p : ℕ} (x : (Fin n → ℂ) → (Fin p → ℂ))
    (u : Fin n → ℂ) (w : Fin p → ℂ) :
    projTangent x u w = ∑ j : Fin n,
      (∑ k : Fin n, (firstFundForm x u)⁻¹ j k * (coordTangent x u k ⬝ᵥ w)) •
        coordTangent x u j := rfl

/-- Complex bilinear orthogonal projection onto `bilinearOrthogonal (tangentSubmodule x u)`. -/
noncomputable def projNormal {n p : ℕ} (x : (Fin n → ℂ) → (Fin p → ℂ))
    (u : Fin n → ℂ) (w : Fin p → ℂ) : Fin p → ℂ :=
  w - projTangent x u w

theorem projNormal_def {n p : ℕ} (x : (Fin n → ℂ) → (Fin p → ℂ))
    (u : Fin n → ℂ) (w : Fin p → ℂ) :
    projNormal x u w = w - projTangent x u w := rfl

@[simp]
theorem projTangent_add_projNormal {n p : ℕ} (x : (Fin n → ℂ) → (Fin p → ℂ))
    (u : Fin n → ℂ) (w : Fin p → ℂ) :
    projTangent x u w + projNormal x u w = w := by
  simp [projNormal_def]

@[simp]
theorem projTangent_add {n p : ℕ} (x : (Fin n → ℂ) → (Fin p → ℂ))
    (u : Fin n → ℂ) (w₁ w₂ : Fin p → ℂ) :
    projTangent x u (w₁ + w₂) = projTangent x u w₁ + projTangent x u w₂ := by
  simp only [projTangent_def, dotProduct_add, mul_add, Finset.sum_add_distrib, add_smul]

@[simp]
theorem projTangent_smul {n p : ℕ} (x : (Fin n → ℂ) → (Fin p → ℂ))
    (u : Fin n → ℂ) (c : ℂ) (w : Fin p → ℂ) :
    projTangent x u (c • w) = c • projTangent x u w := by
  simp only [projTangent_def, dotProduct_smul, smul_eq_mul, Finset.smul_sum, smul_smul]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  congr 1
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  ring

@[simp]
theorem projTangent_zero {n p : ℕ} (x : (Fin n → ℂ) → (Fin p → ℂ)) (u : Fin n → ℂ) :
    projTangent x u 0 = 0 := by
  simp [projTangent_def]

@[simp]
theorem projNormal_add {n p : ℕ} (x : (Fin n → ℂ) → (Fin p → ℂ))
    (u : Fin n → ℂ) (w₁ w₂ : Fin p → ℂ) :
    projNormal x u (w₁ + w₂) = projNormal x u w₁ + projNormal x u w₂ := by
  simp only [projNormal_def, projTangent_add]
  abel

@[simp]
theorem projNormal_smul {n p : ℕ} (x : (Fin n → ℂ) → (Fin p → ℂ))
    (u : Fin n → ℂ) (c : ℂ) (w : Fin p → ℂ) :
    projNormal x u (c • w) = c • projNormal x u w := by
  simp only [projNormal_def, projTangent_smul, smul_sub]

@[simp]
theorem projNormal_zero {n p : ℕ} (x : (Fin n → ℂ) → (Fin p → ℂ)) (u : Fin n → ℂ) :
    projNormal x u 0 = 0 := by
  simp [projNormal_def]

theorem projTangent_mem_tangentSubmodule {n p : ℕ} (x : (Fin n → ℂ) → (Fin p → ℂ))
    (u : Fin n → ℂ) (w : Fin p → ℂ) :
    projTangent x u w ∈ tangentSubmodule x u :=
  Submodule.sum_mem _ fun j _ ↦
    Submodule.smul_mem _ _ (coordTangent_mem_tangentSubmodule x u j)

theorem dotProduct_coordTangent_projTangent {n p : ℕ} {x : (Fin n → ℂ) → (Fin p → ℂ)}
    {u : Fin n → ℂ} (hdet : (firstFundForm x u).det ≠ 0) (l : Fin n) (w : Fin p → ℂ) :
    coordTangent x u l ⬝ᵥ projTangent x u w = coordTangent x u l ⬝ᵥ w := by
  have hmul : firstFundForm x u * (firstFundForm x u)⁻¹ = 1 :=
    Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hdet)
  rw [projTangent_def, dotProduct_sum]
  calc
    ∑ j : Fin n, coordTangent x u l ⬝ᵥ
        ((∑ k : Fin n, (firstFundForm x u)⁻¹ j k * (coordTangent x u k ⬝ᵥ w)) •
          coordTangent x u j)
        = ∑ j : Fin n, ∑ k : Fin n,
            (firstFundForm x u l j * (firstFundForm x u)⁻¹ j k) * (coordTangent x u k ⬝ᵥ w) := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [dotProduct_smul, smul_eq_mul, Finset.sum_mul]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [firstFundForm_apply]
          ring
    _ = ∑ k : Fin n, ((firstFundForm x u * (firstFundForm x u)⁻¹) l k) *
          (coordTangent x u k ⬝ᵥ w) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [Matrix.mul_apply, Finset.sum_mul]
    _ = coordTangent x u l ⬝ᵥ w := by
          simp [hmul, Matrix.one_apply]

theorem dotProduct_coordTangent_projNormal {n p : ℕ} {x : (Fin n → ℂ) → (Fin p → ℂ)}
    {u : Fin n → ℂ} (hdet : (firstFundForm x u).det ≠ 0) (l : Fin n) (w : Fin p → ℂ) :
    coordTangent x u l ⬝ᵥ projNormal x u w = 0 := by
  rw [projNormal_def, dotProduct_sub, dotProduct_coordTangent_projTangent hdet l w, sub_self]

theorem projNormal_mem_bilinearOrthogonal {n p : ℕ} {x : (Fin n → ℂ) → (Fin p → ℂ)}
    {u : Fin n → ℂ} (hdet : (firstFundForm x u).det ≠ 0) (w : Fin p → ℂ) :
    projNormal x u w ∈ bilinearOrthogonal (tangentSubmodule x u) :=
  mem_bilinearOrthogonal_tangentSubmodule_iff.mpr fun l ↦
    dotProduct_coordTangent_projNormal hdet l w

theorem isCompl_tangentSubmodule_bilinearOrthogonal {n p : ℕ} {x : (Fin n → ℂ) → (Fin p → ℂ)}
    {u : Fin n → ℂ} (hdet : (firstFundForm x u).det ≠ 0) :
    IsCompl (tangentSubmodule x u) (bilinearOrthogonal (tangentSubmodule x u)) := by
  rw [isCompl_iff, disjoint_iff_inf_le, codisjoint_iff_le_sup]
  refine ⟨fun w ⟨hwT, hwN⟩ ↦ ?_, fun w _ ↦ ?_⟩
  · rw [tangentSubmodule_def] at hwT
    obtain ⟨v, hv⟩ := hwT
    have hmv : firstFundForm x u *ᵥ v = 0 := by
      ext j
      have hdot : coordTangent x u j ⬝ᵥ w = 0 :=
        mem_bilinearOrthogonal_tangentSubmodule_iff.mp hwN j
      rw [← hv] at hdot
      change coordTangent x u j ⬝ᵥ fderiv ℂ x u v = 0 at hdot
      rw [fderiv_apply_eq_sum, dotProduct_sum] at hdot
      calc
        (firstFundForm x u *ᵥ v) j
            = ∑ i : Fin n, (coordTangent x u j ⬝ᵥ coordTangent x u i) * v i := rfl
        _ = ∑ i : Fin n, coordTangent x u j ⬝ᵥ (v i • coordTangent x u i) := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [dotProduct_smul, smul_eq_mul, mul_comm]
        _ = 0 := hdot
    have hv0 : v = 0 := Matrix.mulVec_injective_of_det_ne_zero hdet (by simpa using hmv)
    rw [← hv, hv0, map_zero]
    exact Submodule.zero_mem _
  · rw [← projTangent_add_projNormal x u w]
    exact Submodule.add_mem_sup (projTangent_mem_tangentSubmodule x u w)
      (projNormal_mem_bilinearOrthogonal hdet w)

theorem projNormal_eq_zero_iff_mem_tangentSubmodule {n p : ℕ} {x : (Fin n → ℂ) → (Fin p → ℂ)}
    {u : Fin n → ℂ} (hdet : (firstFundForm x u).det ≠ 0) {w : Fin p → ℂ} :
    projNormal x u w = 0 ↔ w ∈ tangentSubmodule x u := by
  constructor
  · intro h
    have heq := projTangent_add_projNormal x u w
    rw [h, add_zero] at heq
    rw [← heq]
    exact projTangent_mem_tangentSubmodule x u w
  · intro hw
    have hcomp := isCompl_tangentSubmodule_bilinearOrthogonal hdet
    have hmem : projNormal x u w ∈
        tangentSubmodule x u ⊓ bilinearOrthogonal (tangentSubmodule x u) :=
      ⟨sub_mem hw (projTangent_mem_tangentSubmodule x u w),
        projNormal_mem_bilinearOrthogonal hdet w⟩
    have hbot : tangentSubmodule x u ⊓ bilinearOrthogonal (tangentSubmodule x u) = ⊥ :=
      hcomp.disjoint.eq_bot
    rwa [hbot, Submodule.mem_bot] at hmem

theorem projTangent_eq_self_of_mem {n p : ℕ} {x : (Fin n → ℂ) → (Fin p → ℂ)}
    {u : Fin n → ℂ} (hdet : (firstFundForm x u).det ≠ 0) {w : Fin p → ℂ}
    (hw : w ∈ tangentSubmodule x u) :
    projTangent x u w = w := by
  have hn := (projNormal_eq_zero_iff_mem_tangentSubmodule hdet).mpr hw
  have heq := projTangent_add_projNormal x u w
  rwa [hn, add_zero] at heq

theorem projNormal_eq_self_of_mem_bilinearOrthogonal {n p : ℕ} {x : (Fin n → ℂ) → (Fin p → ℂ)}
    {u : Fin n → ℂ} {w : Fin p → ℂ}
    (hw : w ∈ bilinearOrthogonal (tangentSubmodule x u)) :
    projNormal x u w = w := by
  have htan : projTangent x u w = 0 := by
    rw [projTangent_def]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    have hsum : (∑ k : Fin n, (firstFundForm x u)⁻¹ j k * (coordTangent x u k ⬝ᵥ w)) = 0 :=
      Finset.sum_eq_zero fun k _ ↦ by
        rw [mem_bilinearOrthogonal_tangentSubmodule_iff.mp hw k, mul_zero]
    rw [hsum, zero_smul]
  rw [projNormal_def, htan, sub_zero]

/-- Vector-valued second fundamental form `II_{jk}(u) = P_N(∂_{u^j} ∂_{u^k} x(u))`. -/
noncomputable def secondFundForm {n p : ℕ} (x : (Fin n → ℂ) → (Fin p → ℂ))
    (u : Fin n → ℂ) (j k : Fin n) : Fin p → ℂ :=
  projNormal x u (coordSecondDeriv x u j k)

theorem secondFundForm_def {n p : ℕ} (x : (Fin n → ℂ) → (Fin p → ℂ))
    (u : Fin n → ℂ) (j k : Fin n) :
    secondFundForm x u j k = projNormal x u (coordSecondDeriv x u j k) := rfl

theorem secondFundForm_comm {n p : ℕ} {x : (Fin n → ℂ) → (Fin p → ℂ)} {u : Fin n → ℂ}
    (hx : AnalyticAt ℂ x u) (j k : Fin n) :
    secondFundForm x u j k = secondFundForm x u k j := by
  rw [secondFundForm_def, secondFundForm_def, coordSecondDeriv_comm hx j k]

theorem secondFundForm_mem_bilinearOrthogonal {n p : ℕ} {x : (Fin n → ℂ) → (Fin p → ℂ)}
    {u : Fin n → ℂ} (hdet : (firstFundForm x u).det ≠ 0) (j k : Fin n) :
    secondFundForm x u j k ∈ bilinearOrthogonal (tangentSubmodule x u) :=
  projNormal_mem_bilinearOrthogonal hdet _

theorem dotProduct_coordTangent_secondFundForm {n p : ℕ} {x : (Fin n → ℂ) → (Fin p → ℂ)}
    {u : Fin n → ℂ} (hdet : (firstFundForm x u).det ≠ 0) (l j k : Fin n) :
    coordTangent x u l ⬝ᵥ secondFundForm x u j k = 0 :=
  dotProduct_coordTangent_projNormal hdet l _

theorem dotProduct_secondFundForm_of_mem_bilinearOrthogonal {n p : ℕ}
    {x : (Fin n → ℂ) → (Fin p → ℂ)} {u : Fin n → ℂ} {ν : Fin p → ℂ}
    (hν : ν ∈ bilinearOrthogonal (tangentSubmodule x u)) (j k : Fin n) :
    ν ⬝ᵥ secondFundForm x u j k = ν ⬝ᵥ coordSecondDeriv x u j k := by
  rw [secondFundForm_def, projNormal_def, dotProduct_sub]
  have h0 : ν ⬝ᵥ projTangent x u (coordSecondDeriv x u j k) = 0 := by
    rw [dotProduct_comm]
    exact mem_bilinearOrthogonal_iff.mp hν _ (projTangent_mem_tangentSubmodule x u _)
  rw [h0, sub_zero]

theorem secondFundForm_const_orthogonal_affine {n p : ℕ} {Q : Matrix (Fin p) (Fin p) ℂ}
    (hQ : Q ∈ Matrix.orthogonalGroup (Fin p) ℂ) (t : Fin p → ℂ)
    {x : (Fin n → ℂ) → (Fin p → ℂ)} {U : Set (Fin n → ℂ)} (hU : IsOpen U)
    (hx : AnalyticOnNhd ℂ x U) {u : Fin n → ℂ} (hu : u ∈ U) (j k : Fin n) :
    secondFundForm (fun v ↦ Q *ᵥ x v + t) u j k = Q *ᵥ secondFundForm x u j k := by
  have hxd : DifferentiableAt ℂ x u := (hx u hu).differentiableAt
  have h1 : firstFundForm (fun v ↦ Q *ᵥ x v + t) u = firstFundForm x u :=
    firstFundForm_const_orthogonal_affine hQ t hxd
  have h2 (m : Fin n) :
      coordTangent (fun v ↦ Q *ᵥ x v + t) u m ⬝ᵥ Q *ᵥ coordSecondDeriv x u j k =
        coordTangent x u m ⬝ᵥ coordSecondDeriv x u j k := by
    rw [coordTangent_const_affine Q t hxd m]
    exact Matrix.mem_orthogonalGroup_iff_dotProduct_mulVec.mp hQ _ _
  rw [secondFundForm_def, secondFundForm_def, projNormal_def, projNormal_def,
    coordSecondDeriv_const_affine Q t hU hx hu j k, Matrix.mulVec_sub]
  congr 1
  rw [projTangent_def, projTangent_def, Matrix.mulVec_sum]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [Matrix.mulVec_smul, h1, coordTangent_const_affine Q t hxd l]
  congr 1
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [h2 m]

end SecondOrder

/-! ### 3. Conjugate Coordinates, Isothermal-Conjugate Systems, and Isometries -/

section Systems

/-- `(u^1, ..., u^n)` is a **conjugate coordinate system** on `x` over `U` if every off-diagonal
second fundamental form component `secondFundForm x u j k` (`j ≠ k`) vanishes on `U`. -/
def IsConjugateSystemOn {n p : ℕ} (x : (Fin n → ℂ) → (Fin p → ℂ))
    (U : Set (Fin n → ℂ)) : Prop :=
  ∀ u ∈ U, ∀ j k : Fin n, j ≠ k → secondFundForm x u j k = 0

theorem isConjugateSystemOn_iff {n p : ℕ} (x : (Fin n → ℂ) → (Fin p → ℂ))
    (U : Set (Fin n → ℂ)) :
    IsConjugateSystemOn x U ↔ ∀ u ∈ U, ∀ j k : Fin n, j ≠ k → secondFundForm x u j k = 0 :=
  Iff.rfl

theorem isConjugateSystemOn_iff_coordSecondDeriv_mem {n p : ℕ} {x : (Fin n → ℂ) → (Fin p → ℂ)}
    {U : Set (Fin n → ℂ)} (hdet : ∀ u ∈ U, (firstFundForm x u).det ≠ 0) :
    IsConjugateSystemOn x U ↔
      ∀ u ∈ U, ∀ j k : Fin n, j ≠ k → coordSecondDeriv x u j k ∈ tangentSubmodule x u := by
  refine ⟨fun h u hu j k hjk ↦ ?_, fun h u hu j k hjk ↦ ?_⟩
  · exact (projNormal_eq_zero_iff_mem_tangentSubmodule (hdet u hu)).mp (h u hu j k hjk)
  · exact (projNormal_eq_zero_iff_mem_tangentSubmodule (hdet u hu)).mpr (h u hu j k hjk)

/-- A codimension-one immersion `x : (Fin n → ℂ) → (Fin (n + 1) → ℂ)` is in
**isothermal-conjugate** coordinates on `U` if `x` is a non-isotropic immersion whose second
fundamental form vanishes off the diagonal and has equal diagonal normal vectors at each point. -/
def IsIsothermalConjugateCodimOneOn {n : ℕ} (x : (Fin n → ℂ) → (Fin (n + 1) → ℂ))
    (U : Set (Fin n → ℂ)) : Prop :=
  IsNonisotropicImmersion x U ∧
    ∀ u ∈ U, ∀ j k : Fin n,
      (j ≠ k → secondFundForm x u j k = 0) ∧ secondFundForm x u j j = secondFundForm x u k k

theorem isIsothermalConjugateCodimOneOn_iff {n : ℕ} (x : (Fin n → ℂ) → (Fin (n + 1) → ℂ))
    (U : Set (Fin n → ℂ)) :
    IsIsothermalConjugateCodimOneOn x U ↔
      IsNonisotropicImmersion x U ∧
        ∀ u ∈ U, ∀ j k : Fin n,
          (j ≠ k → secondFundForm x u j k = 0) ∧
            secondFundForm x u j j = secondFundForm x u k k :=
  Iff.rfl

/-- Two immersions `x` and `x₀` into possibly different complex Euclidean spaces are **isometric**
on `U` if their complexified first fundamental forms coincide pointwise on `U`. -/
def IsIsometricOn {n p₁ p₂ : ℕ} (x : (Fin n → ℂ) → (Fin p₁ → ℂ))
    (x₀ : (Fin n → ℂ) → (Fin p₂ → ℂ)) (U : Set (Fin n → ℂ)) : Prop :=
  ∀ u ∈ U, firstFundForm x u = firstFundForm x₀ u

theorem isIsometricOn_iff {n p₁ p₂ : ℕ} (x : (Fin n → ℂ) → (Fin p₁ → ℂ))
    (x₀ : (Fin n → ℂ) → (Fin p₂ → ℂ)) (U : Set (Fin n → ℂ)) :
    IsIsometricOn x x₀ U ↔ ∀ u ∈ U, firstFundForm x u = firstFundForm x₀ u :=
  Iff.rfl

theorem IsIsometricOn.symm {n p₁ p₂ : ℕ} {x : (Fin n → ℂ) → (Fin p₁ → ℂ)}
    {x₀ : (Fin n → ℂ) → (Fin p₂ → ℂ)} {U : Set (Fin n → ℂ)} (h : IsIsometricOn x x₀ U) :
    IsIsometricOn x₀ x U := fun u hu ↦ (h u hu).symm

theorem IsIsometricOn.trans {n p₁ p₂ p₃ : ℕ} {x : (Fin n → ℂ) → (Fin p₁ → ℂ)}
    {y : (Fin n → ℂ) → (Fin p₂ → ℂ)} {z : (Fin n → ℂ) → (Fin p₃ → ℂ)}
    {U : Set (Fin n → ℂ)} (h₁ : IsIsometricOn x y U) (h₂ : IsIsometricOn y z U) :
    IsIsometricOn x z U := fun u hu ↦ (h₁ u hu).trans (h₂ u hu)

theorem isIsometricOn_const_orthogonal_affine {n p : ℕ} {Q : Matrix (Fin p) (Fin p) ℂ}
    (hQ : Q ∈ Matrix.orthogonalGroup (Fin p) ℂ) (t : Fin p → ℂ)
    {x : (Fin n → ℂ) → (Fin p → ℂ)} {U : Set (Fin n → ℂ)}
    (hx : ∀ u ∈ U, DifferentiableAt ℂ x u) :
    IsIsometricOn (fun v ↦ Q *ᵥ x v + t) x U := fun u hu ↦
  firstFundForm_const_orthogonal_affine hQ t (hx u hu)

end Systems

/-! ### 4. Christoffel Symbols, Gauss Formula, and Gauss Equation -/

section GaussEquation

/-- Christoffel symbols of the first kind `Γ_{m, jk}` of a complex metric `g`. -/
noncomputable def christoffelFirst {n : ℕ} (g : (Fin n → ℂ) → Matrix (Fin n) (Fin n) ℂ)
    (u : Fin n → ℂ) (m j k : Fin n) : ℂ :=
  (2 : ℂ)⁻¹ *
    (fderiv ℂ (fun v ↦ g v m k) u (Pi.single j 1) +
      fderiv ℂ (fun v ↦ g v m j) u (Pi.single k 1) -
      fderiv ℂ (fun v ↦ g v j k) u (Pi.single m 1))

theorem christoffelFirst_def {n : ℕ} (g : (Fin n → ℂ) → Matrix (Fin n) (Fin n) ℂ)
    (u : Fin n → ℂ) (m j k : Fin n) :
    christoffelFirst g u m j k = (2 : ℂ)⁻¹ *
      (fderiv ℂ (fun v ↦ g v m k) u (Pi.single j 1) +
        fderiv ℂ (fun v ↦ g v m j) u (Pi.single k 1) -
        fderiv ℂ (fun v ↦ g v j k) u (Pi.single m 1)) := rfl

/-- Christoffel symbols of the second kind `Γ^l_{jk}` of a complex metric `g`. -/
noncomputable def christoffel {n : ℕ} (g : (Fin n → ℂ) → Matrix (Fin n) (Fin n) ℂ)
    (u : Fin n → ℂ) (l j k : Fin n) : ℂ :=
  ∑ m : Fin n, (g u)⁻¹ l m * christoffelFirst g u m j k

theorem christoffel_def {n : ℕ} (g : (Fin n → ℂ) → Matrix (Fin n) (Fin n) ℂ)
    (u : Fin n → ℂ) (l j k : Fin n) :
    christoffel g u l j k = ∑ m : Fin n, (g u)⁻¹ l m * christoffelFirst g u m j k := rfl

private lemma fderiv_dotProduct_apply {n p : ℕ} {a b : (Fin n → ℂ) → (Fin p → ℂ)}
    {u : Fin n → ℂ} (ha : DifferentiableAt ℂ a u) (hb : DifferentiableAt ℂ b u) (v : Fin n → ℂ) :
    fderiv ℂ (fun y ↦ a y ⬝ᵥ b y) u v =
      fderiv ℂ a u v ⬝ᵥ b u + a u ⬝ᵥ fderiv ℂ b u v := by
  let proj (r : Fin p) : (Fin p → ℂ) →L[ℂ] ℂ :=
    ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin p ↦ ℂ) r
  have hac (r : Fin p) : HasFDerivAt (fun y ↦ a y r) ((proj r).comp (fderiv ℂ a u)) u :=
    (proj r).hasFDerivAt.comp u ha.hasFDerivAt
  have hbc (r : Fin p) : HasFDerivAt (fun y ↦ b y r) ((proj r).comp (fderiv ℂ b u)) u :=
    (proj r).hasFDerivAt.comp u hb.hasFDerivAt
  have hfd (r : Fin p) :
      HasFDerivAt (fun y ↦ a y r * b y r)
        (b u r • ((proj r).comp (fderiv ℂ a u)) + a u r • ((proj r).comp (fderiv ℂ b u))) u := by
    have h1 := (hac r).fun_mul (hbc r)
    simpa only [add_comm] using h1
  have hsum := HasFDerivAt.sum (u := Finset.univ) fun r _ ↦ hfd r
  have hfn : (fun y ↦ a y ⬝ᵥ b y) = ∑ r : Fin p, fun y ↦ a y r * b y r := by
    ext y
    simp [dotProduct]
  have hval := congrArg (· v) hsum.fderiv
  rw [← hfn] at hval
  rw [hval]
  simp only [sum_apply, add_apply, smul_apply, ContinuousLinearMap.coe_comp, Function.comp_apply,
    ContinuousLinearMap.proj_apply, proj, smul_eq_mul, Finset.sum_add_distrib, dotProduct]
  congr 1
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  ring

private lemma analyticAt_firstFundForm_entry {n p : ℕ} {x : (Fin n → ℂ) → (Fin p → ℂ)}
    {u : Fin n → ℂ} (hx : AnalyticAt ℂ x u) (j k : Fin n) :
    AnalyticAt ℂ (fun v ↦ firstFundForm x v j k) u := by
  have h1 := analyticAt_coordTangent hx j
  have h2 := analyticAt_coordTangent hx k
  let proj (r : Fin p) : (Fin p → ℂ) →L[ℂ] ℂ :=
    ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin p ↦ ℂ) r
  change AnalyticAt ℂ (fun v ↦ ∑ r : Fin p, coordTangent x v j r * coordTangent x v k r) u
  exact Finset.analyticAt_fun_sum _ fun r _ ↦
    (((proj r).analyticAt _).comp h1).mul (((proj r).analyticAt _).comp h2)

theorem fderiv_firstFundForm_entry {n p : ℕ} {x : (Fin n → ℂ) → (Fin p → ℂ)} {u : Fin n → ℂ}
    (hx : AnalyticAt ℂ x u) (a b c : Fin n) :
    fderiv ℂ (fun v ↦ firstFundForm x v a b) u (Pi.single c 1) =
      coordSecondDeriv x u c a ⬝ᵥ coordTangent x u b +
        coordTangent x u a ⬝ᵥ coordSecondDeriv x u c b := by
  have ha := (analyticAt_coordTangent hx a).differentiableAt
  have hb := (analyticAt_coordTangent hx b).differentiableAt
  simpa only [firstFundForm_apply, coordSecondDeriv_def] using
    fderiv_dotProduct_apply ha hb (Pi.single c 1)

/-- Koszul's formula for the first-kind Christoffel symbols of `firstFundForm x`. -/
theorem christoffelFirst_firstFundForm {n p : ℕ} {x : (Fin n → ℂ) → (Fin p → ℂ)} {u : Fin n → ℂ}
    (hx : AnalyticAt ℂ x u) (m j k : Fin n) :
    christoffelFirst (firstFundForm x) u m j k =
      coordTangent x u m ⬝ᵥ coordSecondDeriv x u j k := by
  rw [christoffelFirst_def, fderiv_firstFundForm_entry hx m k j,
    fderiv_firstFundForm_entry hx m j k, fderiv_firstFundForm_entry hx j k m,
    coordSecondDeriv_comm hx j k, coordSecondDeriv_comm hx k m, coordSecondDeriv_comm hx j m]
  have hc1 : coordSecondDeriv x u m j ⬝ᵥ coordTangent x u k =
      coordTangent x u k ⬝ᵥ coordSecondDeriv x u m j := dotProduct_comm _ _
  have hc2 : coordSecondDeriv x u m k ⬝ᵥ coordTangent x u j =
      coordTangent x u j ⬝ᵥ coordSecondDeriv x u m k := dotProduct_comm _ _
  rw [hc1, hc2]
  ring

/-- Extrinsic formula for the second-kind Christoffel symbols of `firstFundForm x`. -/
theorem christoffel_firstFundForm {n p : ℕ} {x : (Fin n → ℂ) → (Fin p → ℂ)} {u : Fin n → ℂ}
    (hx : AnalyticAt ℂ x u) (l j k : Fin n) :
    christoffel (firstFundForm x) u l j k =
      ∑ m : Fin n, (firstFundForm x u)⁻¹ l m *
        (coordTangent x u m ⬝ᵥ coordSecondDeriv x u j k) := by
  rw [christoffel_def]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [christoffelFirst_firstFundForm hx m j k]

/-- **Gauss formula**: `∂_{u^j} ∂_{u^k} x = ∑ l, Γ^l_{jk} ∂_{u^l} x + II_{jk}`. -/
theorem gaussFormula {n p : ℕ} {x : (Fin n → ℂ) → (Fin p → ℂ)} {u : Fin n → ℂ}
    (hx : AnalyticAt ℂ x u) (j k : Fin n) :
    coordSecondDeriv x u j k =
      (∑ l : Fin n, christoffel (firstFundForm x) u l j k • coordTangent x u l) +
        secondFundForm x u j k := by
  rw [secondFundForm_def, projNormal_def]
  have htan : projTangent x u (coordSecondDeriv x u j k) =
      ∑ l : Fin n, christoffel (firstFundForm x) u l j k • coordTangent x u l := by
    rw [projTangent_def]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [christoffel_firstFundForm hx l j k]
  rw [htan]
  abel

/-- Local congruence of Christoffel symbols on open sets under an isometry. -/
theorem christoffel_eq_of_isIsometricOn {n p₁ p₂ : ℕ} {x : (Fin n → ℂ) → (Fin p₁ → ℂ)}
    {x₀ : (Fin n → ℂ) → (Fin p₂ → ℂ)} {U : Set (Fin n → ℂ)} (hU : IsOpen U)
    (hiso : IsIsometricOn x x₀ U) {u : Fin n → ℂ} (hu : u ∈ U) (l j k : Fin n) :
    christoffel (firstFundForm x) u l j k = christoffel (firstFundForm x₀) u l j k := by
  have hfx (a b c : Fin n) :
      fderiv ℂ (fun v ↦ firstFundForm x v a b) u (Pi.single c 1) =
        fderiv ℂ (fun v ↦ firstFundForm x₀ v a b) u (Pi.single c 1) := by
    have hev : (fun v ↦ firstFundForm x v a b) =ᶠ[𝓝 u] fun v ↦ firstFundForm x₀ v a b := by
      filter_upwards [hU.mem_nhds hu] with v hv
      rw [hiso v hv]
    rw [hev.fderiv_eq]
  rw [christoffel_def, christoffel_def, hiso u hu]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [christoffelFirst_def, christoffelFirst_def, hfx m k j, hfx m j k, hfx j k m]

/-- Covariant `(0, 4)` Riemann curvature tensor `R_{ijkl}` in coordinates from metric `g`. -/
noncomputable def riemannCoord {n : ℕ} (g : (Fin n → ℂ) → Matrix (Fin n) (Fin n) ℂ)
    (u : Fin n → ℂ) (i j k l : Fin n) : ℂ :=
  ∑ m : Fin n, g u i m *
    (fderiv ℂ (fun v ↦ christoffel g v m l j) u (Pi.single k 1) -
      fderiv ℂ (fun v ↦ christoffel g v m k j) u (Pi.single l 1) +
      ∑ r : Fin n,
        (christoffel g u r l j * christoffel g u m k r -
          christoffel g u r k j * christoffel g u m l r))

theorem riemannCoord_def {n : ℕ} (g : (Fin n → ℂ) → Matrix (Fin n) (Fin n) ℂ)
    (u : Fin n → ℂ) (i j k l : Fin n) :
    riemannCoord g u i j k l = ∑ m : Fin n, g u i m *
      (fderiv ℂ (fun v ↦ christoffel g v m l j) u (Pi.single k 1) -
        fderiv ℂ (fun v ↦ christoffel g v m k j) u (Pi.single l 1) +
        ∑ r : Fin n,
          (christoffel g u r l j * christoffel g u m k r -
            christoffel g u r k j * christoffel g u m l r)) := rfl

theorem riemannCoord_eq_of_isIsometricOn {n p₁ p₂ : ℕ} {x : (Fin n → ℂ) → (Fin p₁ → ℂ)}
    {x₀ : (Fin n → ℂ) → (Fin p₂ → ℂ)} {U : Set (Fin n → ℂ)} (hU : IsOpen U)
    (hiso : IsIsometricOn x x₀ U) {u : Fin n → ℂ} (hu : u ∈ U) (i j k l : Fin n) :
    riemannCoord (firstFundForm x) u i j k l = riemannCoord (firstFundForm x₀) u i j k l := by
  have hchr (a b c : Fin n) :
      (fun v ↦ christoffel (firstFundForm x) v a b c) =ᶠ[𝓝 u]
        fun v ↦ christoffel (firstFundForm x₀) v a b c := by
    filter_upwards [hU.mem_nhds hu] with v hv
    exact christoffel_eq_of_isIsometricOn hU hiso hv a b c
  rw [riemannCoord_def, riemannCoord_def, hiso u hu]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  congr 1
  rw [(hchr m l j).fderiv_eq, (hchr m k j).fderiv_eq]
  congr 1
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [christoffel_eq_of_isIsometricOn hU hiso hu r l j,
    christoffel_eq_of_isIsometricOn hU hiso hu m k r,
    christoffel_eq_of_isIsometricOn hU hiso hu r k j,
    christoffel_eq_of_isIsometricOn hU hiso hu m l r]

private lemma analyticAt_matrix_det_pi {n : ℕ} {M : (Fin n → ℂ) → Matrix (Fin n) (Fin n) ℂ}
    {u : Fin n → ℂ} (hM : ∀ a b : Fin n, AnalyticAt ℂ (fun v ↦ M v a b) u) :
    AnalyticAt ℂ (fun v ↦ (M v).det) u := by
  have hdet : (fun v ↦ (M v).det) = fun v ↦
      ∑ σ : Equiv.Perm (Fin n), ((Equiv.Perm.sign σ : ℤ) : ℂ) * ∏ i : Fin n, M v (σ i) i := by
    ext v
    rw [Matrix.det_apply']
  rw [hdet]
  refine Finset.analyticAt_fun_sum _ fun σ _ ↦ AnalyticAt.mul analyticAt_const ?_
  exact Finset.analyticAt_fun_prod _ fun i _ ↦ hM (σ i) i

private lemma analyticAt_matrix_adjugate_entry {n : ℕ}
    {M : (Fin n → ℂ) → Matrix (Fin n) (Fin n) ℂ} {u : Fin n → ℂ}
    (hM : ∀ a b : Fin n, AnalyticAt ℂ (fun v ↦ M v a b) u) (a b : Fin n) :
    AnalyticAt ℂ (fun v ↦ (M v).adjugate a b) u := by
  have hadj : (fun v ↦ (M v).adjugate a b) = fun v ↦
      (Matrix.updateRow (M v) b (Pi.single a 1)).det := by
    ext v
    exact Matrix.adjugate_apply (M v) a b
  rw [hadj]
  refine analyticAt_matrix_det_pi fun r c ↦ ?_
  by_cases hr : r = b
  · subst hr
    simp only [Matrix.updateRow_self]
    exact analyticAt_const
  · simp only [Matrix.updateRow_ne hr]
    exact hM r c

private lemma analyticAt_christoffel {n p : ℕ} {x : (Fin n → ℂ) → (Fin p → ℂ)}
    {u : Fin n → ℂ} (hx : AnalyticAt ℂ x u) (hdet : (firstFundForm x u).det ≠ 0)
    (l j k : Fin n) :
    AnalyticAt ℂ (fun v ↦ christoffel (firstFundForm x) v l j k) u := by
  have hg (a b : Fin n) : AnalyticAt ℂ (fun v ↦ firstFundForm x v a b) u :=
    analyticAt_firstFundForm_entry hx a b
  have hdet_an : AnalyticAt ℂ (fun v ↦ (firstFundForm x v).det) u := analyticAt_matrix_det_pi hg
  have hinv_e (m : Fin n) : AnalyticAt ℂ (fun v ↦ (firstFundForm x v)⁻¹ l m) u := by
    have hfm : (fun v ↦ (firstFundForm x v)⁻¹ l m) =
        fun v ↦ (firstFundForm x v).det⁻¹ * (firstFundForm x v).adjugate l m := by
      ext v
      rw [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv']
    rw [hfm]
    exact (hdet_an.inv hdet).mul (analyticAt_matrix_adjugate_entry hg l m)
  have htan (m : Fin n) : AnalyticAt ℂ (fun v ↦ coordTangent x v m) u :=
    analyticAt_coordTangent hx m
  have hsec : AnalyticAt ℂ (fun v ↦ coordSecondDeriv x v j k) u := by
    change AnalyticAt ℂ
      ((ContinuousLinearMap.apply ℂ (Fin p → ℂ) (Pi.single j (1 : ℂ))) ∘
        fderiv ℂ (fun v ↦ coordTangent x v k)) u
    exact (ContinuousLinearMap.analyticAt _ _).comp (htan k).fderiv
  let proj (r : Fin p) : (Fin p → ℂ) →L[ℂ] ℂ :=
    ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin p ↦ ℂ) r
  have hdot (m : Fin n) :
      AnalyticAt ℂ (fun v ↦ coordTangent x v m ⬝ᵥ coordSecondDeriv x v j k) u := by
    change AnalyticAt ℂ (fun v ↦ ∑ r : Fin p, coordTangent x v m r * coordSecondDeriv x v j k r) u
    exact Finset.analyticAt_fun_sum _ fun r _ ↦
      (((proj r).analyticAt _).comp (htan m)).mul (((proj r).analyticAt _).comp hsec)
  have hev : (fun v ↦ christoffel (firstFundForm x) v l j k) =ᶠ[𝓝 u]
      fun v ↦ ∑ m : Fin n, (firstFundForm x v)⁻¹ l m *
        (coordTangent x v m ⬝ᵥ coordSecondDeriv x v j k) := by
    filter_upwards [hx.eventually_analyticAt] with v hv
    exact christoffel_firstFundForm hv l j k
  refine AnalyticAt.congr ?_ hev.symm
  exact Finset.analyticAt_fun_sum _ fun m _ ↦ (hinv_e m).mul (hdot m)

private lemma fderiv_secondFundForm_dotProduct {n p : ℕ} {x : (Fin n → ℂ) → (Fin p → ℂ)}
    {U : Set (Fin n → ℂ)} (hU : IsOpen U) (hx : AnalyticOnNhd ℂ x U)
    (hdet : ∀ u ∈ U, (firstFundForm x u).det ≠ 0) {u : Fin n → ℂ} (hu : u ∈ U)
    (i j k l : Fin n) :
    coordTangent x u i ⬝ᵥ fderiv ℂ (fun v ↦ secondFundForm x v l j) u (Pi.single k 1) =
      -(secondFundForm x u l j ⬝ᵥ secondFundForm x u k i) := by
  have hsec_an : AnalyticAt ℂ (fun v ↦ coordSecondDeriv x v l j) u := by
    change AnalyticAt ℂ
      ((ContinuousLinearMap.apply ℂ (Fin p → ℂ) (Pi.single l (1 : ℂ))) ∘
        fderiv ℂ (fun v ↦ coordTangent x v j)) u
    exact (ContinuousLinearMap.analyticAt _ _).comp (analyticAt_coordTangent (hx u hu) j).fderiv
  have hchr_an (m : Fin n) : AnalyticAt ℂ (fun v ↦ christoffel (firstFundForm x) v m l j) u :=
    analyticAt_christoffel (hx u hu) (hdet u hu) m l j
  have htan_an (m : Fin n) : AnalyticAt ℂ (fun v ↦ coordTangent x v m) u :=
    analyticAt_coordTangent (hx u hu) m
  have hsum_an : AnalyticAt ℂ
      (fun v ↦ ∑ m : Fin n, christoffel (firstFundForm x) v m l j • coordTangent x v m) u :=
    Finset.analyticAt_fun_sum _ fun m _ ↦ (hchr_an m).smul (htan_an m)
  have hev : (fun v ↦ secondFundForm x v l j) =ᶠ[𝓝 u]
      fun v ↦ coordSecondDeriv x v l j -
        ∑ m : Fin n, christoffel (firstFundForm x) v m l j • coordTangent x v m := by
    filter_upwards [hU.mem_nhds hu] with v hv
    exact eq_sub_of_add_eq' (gaussFormula (hx v hv) l j).symm
  have hII_diff : DifferentiableAt ℂ (fun v ↦ secondFundForm x v l j) u :=
    ((hsec_an.sub hsum_an).congr hev.symm).differentiableAt
  have h0_ev : (fun v ↦ coordTangent x v i ⬝ᵥ secondFundForm x v l j) =ᶠ[𝓝 u] 0 := by
    filter_upwards [hU.mem_nhds hu] with v hv
    exact dotProduct_coordTangent_secondFundForm (hdet v hv) i l j
  have h0 : fderiv ℂ (fun v ↦ coordTangent x v i ⬝ᵥ secondFundForm x v l j) u (Pi.single k 1) =
      0 := by
    rw [h0_ev.fderiv_eq]
    simp
  rw [fderiv_dotProduct_apply (htan_an i).differentiableAt hII_diff (Pi.single k 1)] at h0
  change coordSecondDeriv x u k i ⬝ᵥ secondFundForm x u l j +
    coordTangent x u i ⬝ᵥ fderiv ℂ (fun v ↦ secondFundForm x v l j) u (Pi.single k 1) = 0 at h0
  have hdot_eq : coordSecondDeriv x u k i ⬝ᵥ secondFundForm x u l j =
      secondFundForm x u l j ⬝ᵥ secondFundForm x u k i := by
    rw [dotProduct_comm]
    exact (dotProduct_secondFundForm_of_mem_bilinearOrthogonal
      (secondFundForm_mem_bilinearOrthogonal (hdet u hu) l j) k i).symm
  rw [hdot_eq] at h0
  exact eq_neg_of_add_eq_zero_right h0

private lemma coordTangent_dotProduct_fderiv_secondDeriv {n p : ℕ}
    {x : (Fin n → ℂ) → (Fin p → ℂ)} {U : Set (Fin n → ℂ)} (hU : IsOpen U)
    (hx : AnalyticOnNhd ℂ x U) (hdet : ∀ u ∈ U, (firstFundForm x u).det ≠ 0)
    {u : Fin n → ℂ} (hu : u ∈ U) (i j k l : Fin n) :
    coordTangent x u i ⬝ᵥ
        fderiv ℂ (fun v ↦ coordSecondDeriv x v l j) u (Pi.single k 1) =
      (∑ m : Fin n, firstFundForm x u i m *
        (fderiv ℂ (fun v ↦ christoffel (firstFundForm x) v m l j) u (Pi.single k 1) +
          ∑ r : Fin n, christoffel (firstFundForm x) u r l j *
            christoffel (firstFundForm x) u m k r)) -
      secondFundForm x u l j ⬝ᵥ secondFundForm x u k i := by
  have hev : (fun v ↦ coordSecondDeriv x v l j) =ᶠ[𝓝 u]
      fun v ↦ (∑ m : Fin n, christoffel (firstFundForm x) v m l j • coordTangent x v m) +
        secondFundForm x v l j := by
    filter_upwards [hU.mem_nhds hu] with v hv
    exact gaussFormula (hx v hv) l j
  have hchr_an (m : Fin n) : AnalyticAt ℂ (fun v ↦ christoffel (firstFundForm x) v m l j) u :=
    analyticAt_christoffel (hx u hu) (hdet u hu) m l j
  have htan_an (m : Fin n) : AnalyticAt ℂ (fun v ↦ coordTangent x v m) u :=
    analyticAt_coordTangent (hx u hu) m
  have hsec_an : AnalyticAt ℂ (fun v ↦ coordSecondDeriv x v l j) u := by
    change AnalyticAt ℂ
      ((ContinuousLinearMap.apply ℂ (Fin p → ℂ) (Pi.single l (1 : ℂ))) ∘
        fderiv ℂ (fun v ↦ coordTangent x v j)) u
    exact (ContinuousLinearMap.analyticAt _ _).comp (analyticAt_coordTangent (hx u hu) j).fderiv
  have hsum_an : AnalyticAt ℂ
      (fun v ↦ ∑ m : Fin n, christoffel (firstFundForm x) v m l j • coordTangent x v m) u :=
    Finset.analyticAt_fun_sum _ fun m _ ↦ (hchr_an m).smul (htan_an m)
  have hev_II : (fun v ↦ secondFundForm x v l j) =ᶠ[𝓝 u]
      fun v ↦ coordSecondDeriv x v l j -
        ∑ m : Fin n, christoffel (firstFundForm x) v m l j • coordTangent x v m := by
    filter_upwards [hU.mem_nhds hu] with v hv
    exact eq_sub_of_add_eq' (gaussFormula (hx v hv) l j).symm
  have hII_diff : DifferentiableAt ℂ (fun v ↦ secondFundForm x v l j) u :=
    ((hsec_an.sub hsum_an).congr hev_II.symm).differentiableAt
  have hterm (m : Fin n) : HasFDerivAt
      (fun v ↦ christoffel (firstFundForm x) v m l j • coordTangent x v m)
      ((fderiv ℂ (fun v ↦ christoffel (firstFundForm x) v m l j) u).smulRight (coordTangent x u m) +
        christoffel (firstFundForm x) u m l j • fderiv ℂ (fun v ↦ coordTangent x v m) u) u := by
    simpa only [add_comm] using
      (hchr_an m).differentiableAt.hasFDerivAt.fun_smul (htan_an m).differentiableAt.hasFDerivAt
  have hsum_fd := HasFDerivAt.sum (u := Finset.univ) fun m _ ↦ hterm m
  have hfn :
      (fun v ↦ (∑ m : Fin n, christoffel (firstFundForm x) v m l j • coordTangent x v m) +
        secondFundForm x v l j) =
      (∑ m : Fin n, fun v ↦ christoffel (firstFundForm x) v m l j • coordTangent x v m) +
        (fun v ↦ secondFundForm x v l j) := by
    ext v
    simp
  have hfd_val :
      fderiv ℂ (fun v ↦ coordSecondDeriv x v l j) u (Pi.single k 1) =
        (∑ m : Fin n,
          (fderiv ℂ (fun v ↦ christoffel (firstFundForm x) v m l j) u (Pi.single k 1) •
            coordTangent x u m +
          christoffel (firstFundForm x) u m l j • coordSecondDeriv x u k m)) +
        fderiv ℂ (fun v ↦ secondFundForm x v l j) u (Pi.single k 1) := by
    rw [hev.fderiv_eq, hfn, (hsum_fd.add hII_diff.hasFDerivAt).fderiv]
    simp [coordSecondDeriv_def]
  rw [hfd_val, dotProduct_add, dotProduct_sum,
    fderiv_secondFundForm_dotProduct hU hx hdet hu i j k l, sub_eq_add_neg]
  congr 1
  have hdot_sec (r : Fin n) :
      coordTangent x u i ⬝ᵥ coordSecondDeriv x u k r =
        ∑ m : Fin n, firstFundForm x u i m * christoffel (firstFundForm x) u m k r := by
    have hgf := gaussFormula (hx u hu) k r
    have heq := congrArg (coordTangent x u i ⬝ᵥ ·) hgf
    rw [dotProduct_add, dotProduct_sum, dotProduct_coordTangent_secondFundForm (hdet u hu) i k r,
      add_zero] at heq
    rw [heq]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [dotProduct_smul, smul_eq_mul, firstFundForm_apply]
    ring
  calc
    ∑ m : Fin n, coordTangent x u i ⬝ᵥ
        (fderiv ℂ (fun v ↦ christoffel (firstFundForm x) v m l j) u (Pi.single k 1) •
          coordTangent x u m +
        christoffel (firstFundForm x) u m l j • coordSecondDeriv x u k m)
        = ∑ m : Fin n,
            firstFundForm x u i m *
              fderiv ℂ (fun v ↦ christoffel (firstFundForm x) v m l j) u (Pi.single k 1) +
          ∑ r : Fin n, christoffel (firstFundForm x) u r l j *
            (∑ m : Fin n, firstFundForm x u i m * christoffel (firstFundForm x) u m k r) := by
          simp only [dotProduct_add, dotProduct_smul, smul_eq_mul, Finset.sum_add_distrib]
          congr 1
          · refine Finset.sum_congr rfl fun m _ ↦ ?_
            rw [firstFundForm_apply]
            ring
          · refine Finset.sum_congr rfl fun r _ ↦ ?_
            rw [hdot_sec r]
    _ = ∑ m : Fin n, firstFundForm x u i m *
          (fderiv ℂ (fun v ↦ christoffel (firstFundForm x) v m l j) u (Pi.single k 1) +
            ∑ r : Fin n, christoffel (firstFundForm x) u r l j *
              christoffel (firstFundForm x) u m k r) := by
          simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
          congr 1
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun r _ ↦ ?_
          ring

/-- **Gauss equation**: on an open set `U`, if `x` is analytic at `u ∈ U` and `firstFundForm x` is
nondegenerate on `U`, then `R_{ijkl} = II_{lj} ⬝ᵥ II_{ki} - II_{kj} ⬝ᵥ II_{li}`. -/
theorem gaussEquation {n p : ℕ} {x : (Fin n → ℂ) → (Fin p → ℂ)} {U : Set (Fin n → ℂ)}
    (hU : IsOpen U) (hx : AnalyticOnNhd ℂ x U) (hdet : ∀ u ∈ U, (firstFundForm x u).det ≠ 0)
    {u : Fin n → ℂ} (hu : u ∈ U) (i j k l : Fin n) :
    riemannCoord (firstFundForm x) u i j k l =
      secondFundForm x u l j ⬝ᵥ secondFundForm x u k i -
        secondFundForm x u k j ⬝ᵥ secondFundForm x u l i := by
  have hsymm_deriv :
      fderiv ℂ (fun v ↦ coordSecondDeriv x v l j) u (Pi.single k 1) =
        fderiv ℂ (fun v ↦ coordSecondDeriv x v k j) u (Pi.single l 1) := by
    let g := fun v ↦ coordTangent x v j
    have hg : AnalyticAt ℂ g u := analyticAt_coordTangent (hx u hu) j
    have hfd (a : Fin n) :
        fderiv ℂ (fun v ↦ fderiv ℂ g v (Pi.single a 1)) u =
          (fderiv ℂ (fderiv ℂ g) u).flip (Pi.single a 1) := by
      simpa using (hg.fderiv.differentiableAt.hasFDerivAt.clm_apply
        (hasFDerivAt_const (Pi.single a (1 : ℂ)) u)).fderiv
    change fderiv ℂ (fun v ↦ fderiv ℂ g v (Pi.single l 1)) u (Pi.single k 1) =
      fderiv ℂ (fun v ↦ fderiv ℂ g v (Pi.single k 1)) u (Pi.single l 1)
    rw [hfd l, hfd k]
    change fderiv ℂ (fderiv ℂ g) u (Pi.single k 1) (Pi.single l 1) =
      fderiv ℂ (fderiv ℂ g) u (Pi.single l 1) (Pi.single k 1)
    exact (hg.contDiffAt (n := (2 : ℕ))).isSymmSndFDerivAt (by simp) _ _
  have h1 := coordTangent_dotProduct_fderiv_secondDeriv hU hx hdet hu i j k l
  have h2 := coordTangent_dotProduct_fderiv_secondDeriv hU hx hdet hu i j l k
  have hdiff := congrArg (coordTangent x u i ⬝ᵥ ·) hsymm_deriv
  rw [h1, h2] at hdiff
  have hriem :
      riemannCoord (firstFundForm x) u i j k l -
        (secondFundForm x u l j ⬝ᵥ secondFundForm x u k i -
          secondFundForm x u k j ⬝ᵥ secondFundForm x u l i) = 0 := by
    have hsub := sub_eq_zero.mpr hdiff
    rw [riemannCoord_def]
    calc
      (∑ m : Fin n, firstFundForm x u i m *
          (fderiv ℂ (fun v ↦ christoffel (firstFundForm x) v m l j) u (Pi.single k 1) -
            fderiv ℂ (fun v ↦ christoffel (firstFundForm x) v m k j) u (Pi.single l 1) +
            ∑ r : Fin n,
              (christoffel (firstFundForm x) u r l j * christoffel (firstFundForm x) u m k r -
                christoffel (firstFundForm x) u r k j * christoffel (firstFundForm x) u m l r))) -
        (secondFundForm x u l j ⬝ᵥ secondFundForm x u k i -
          secondFundForm x u k j ⬝ᵥ secondFundForm x u l i)
          = ((∑ m : Fin n, firstFundForm x u i m *
                (fderiv ℂ (fun v ↦ christoffel (firstFundForm x) v m l j) u (Pi.single k 1) +
                  ∑ r : Fin n, christoffel (firstFundForm x) u r l j *
                    christoffel (firstFundForm x) u m k r)) -
              secondFundForm x u l j ⬝ᵥ secondFundForm x u k i) -
            ((∑ m : Fin n, firstFundForm x u i m *
                (fderiv ℂ (fun v ↦ christoffel (firstFundForm x) v m k j) u (Pi.single l 1) +
                  ∑ r : Fin n, christoffel (firstFundForm x) u r k j *
                    christoffel (firstFundForm x) u m l r)) -
              secondFundForm x u k j ⬝ᵥ secondFundForm x u l i) := by
            simp only [mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib]
            ring
      _ = 0 := hsub
  exact sub_eq_zero.mp hriem

/-- **Gauss invariance under isometry**: isometric non-isotropic analytic immersions on an open
set satisfy the same pairwise second fundamental form quadratic identity. -/
theorem secondFundForm_dotProduct_eq_of_isIsometricOn {n p₁ p₂ : ℕ}
    {x : (Fin n → ℂ) → (Fin p₁ → ℂ)} {x₀ : (Fin n → ℂ) → (Fin p₂ → ℂ)}
    {U : Set (Fin n → ℂ)} (hU : IsOpen U) (hx : IsNonisotropicImmersion x U)
    (hx₀ : IsNonisotropicImmersion x₀ U) (hiso : IsIsometricOn x x₀ U)
    {u : Fin n → ℂ} (hu : u ∈ U) (i j k l : Fin n) :
    secondFundForm x u l j ⬝ᵥ secondFundForm x u k i -
        secondFundForm x u k j ⬝ᵥ secondFundForm x u l i =
      secondFundForm x₀ u l j ⬝ᵥ secondFundForm x₀ u k i -
        secondFundForm x₀ u k j ⬝ᵥ secondFundForm x₀ u l i := by
  rw [← gaussEquation hU hx.1.1 hx.2 hu i j k l,
    ← gaussEquation hU hx₀.1.1 hx₀.2 hu i j k l]
  exact riemannCoord_eq_of_isIsometricOn hU hiso hu i j k l

/-- When `x` and `x₀` are isometric and share a conjugate coordinate system `(u^1, ..., u^n)`,
`II^x_{jj} ⬝ᵥ II^x_{kk} = II^{x₀}_{jj} ⬝ᵥ II^{x₀}_{kk}` for all `j ≠ k`. -/
theorem secondFundForm_diag_dotProduct_eq_of_isConjugateSystemOn {n p₁ p₂ : ℕ}
    {x : (Fin n → ℂ) → (Fin p₁ → ℂ)} {x₀ : (Fin n → ℂ) → (Fin p₂ → ℂ)}
    {U : Set (Fin n → ℂ)} (hU : IsOpen U) (hx : IsNonisotropicImmersion x U)
    (hx₀ : IsNonisotropicImmersion x₀ U) (hiso : IsIsometricOn x x₀ U)
    (hconj : IsConjugateSystemOn x U) (hconj₀ : IsConjugateSystemOn x₀ U)
    {u : Fin n → ℂ} (hu : u ∈ U) {j k : Fin n} (hjk : j ≠ k) :
    secondFundForm x u k k ⬝ᵥ secondFundForm x u j j =
      secondFundForm x₀ u k k ⬝ᵥ secondFundForm x₀ u j j := by
  have h := secondFundForm_dotProduct_eq_of_isIsometricOn hU hx hx₀ hiso hu j k j k
  rw [hconj u hu j k hjk, hconj₀ u hu j k hjk] at h
  simpa using h

end GaussEquation

/-! ### 5. Weingarten Focal Pairs and Rolling Motions -/

section FocalAndRolling

/-- Two analytic immersions `x₀, x₁ : (Fin n → ℂ) → (Fin p → ℂ)` form a **focal pair** of a line
congruence on `U` if the joining displacement `x₁ u - x₀ u` is nonzero and lies in the
intersection of both tangent spaces at every `u ∈ U`. -/
def IsFocalPairOn {n p : ℕ} (x₀ x₁ : (Fin n → ℂ) → (Fin p → ℂ))
    (U : Set (Fin n → ℂ)) : Prop :=
  IsAnalyticImmersion x₀ U ∧ IsAnalyticImmersion x₁ U ∧
    ∀ u ∈ U, x₁ u - x₀ u ≠ 0 ∧ x₁ u - x₀ u ∈ tangentSubmodule x₀ u ⊓ tangentSubmodule x₁ u

theorem isFocalPairOn_iff {n p : ℕ} (x₀ x₁ : (Fin n → ℂ) → (Fin p → ℂ))
    (U : Set (Fin n → ℂ)) :
    IsFocalPairOn x₀ x₁ U ↔
      IsAnalyticImmersion x₀ U ∧ IsAnalyticImmersion x₁ U ∧
        ∀ u ∈ U, x₁ u - x₀ u ≠ 0 ∧ x₁ u - x₀ u ∈ tangentSubmodule x₀ u ⊓ tangentSubmodule x₁ u :=
  Iff.rfl

theorem IsFocalPairOn.symm {n p : ℕ} {x₀ x₁ : (Fin n → ℂ) → (Fin p → ℂ)}
    {U : Set (Fin n → ℂ)} (h : IsFocalPairOn x₀ x₁ U) :
    IsFocalPairOn x₁ x₀ U := by
  refine ⟨h.2.1, h.1, fun u hu ↦ ?_⟩
  obtain ⟨hne, hT0, hT1⟩ := h.2.2 u hu
  refine ⟨fun h0 ↦ hne (neg_eq_zero.mp (by rw [neg_sub, h0])), ?_⟩
  have hneg : x₀ u - x₁ u = -(x₁ u - x₀ u) := (neg_sub _ _).symm
  rw [hneg]
  exact ⟨Submodule.neg_mem _ hT1, Submodule.neg_mem _ hT0⟩

/-- A moving Euclidean rigid motion `(R(u), t(u)) ∈ O_p(ℂ) ⋉ ℂ^p` is a **rolling motion** of `x₀`
on `x` over `U` if at each `u ∈ U` the affine isometry `y ↦ R(u) *ᵥ y + t(u)` maps `x₀(u)` to
`x(u)` and its linear part `R(u)` carries `∂_{u^j} x₀(u)` to `∂_{u^j} x(u)` for every `j`. -/
def IsRollingMotion {n p : ℕ} (x₀ x : (Fin n → ℂ) → (Fin p → ℂ))
    (R : (Fin n → ℂ) → Matrix (Fin p) (Fin p) ℂ) (t : (Fin n → ℂ) → (Fin p → ℂ))
    (U : Set (Fin n → ℂ)) : Prop :=
  ∀ u ∈ U,
    R u ∈ Matrix.orthogonalGroup (Fin p) ℂ ∧
    R u *ᵥ x₀ u + t u = x u ∧
    ∀ j : Fin n, R u *ᵥ coordTangent x₀ u j = coordTangent x u j

theorem isRollingMotion_iff {n p : ℕ} (x₀ x : (Fin n → ℂ) → (Fin p → ℂ))
    (R : (Fin n → ℂ) → Matrix (Fin p) (Fin p) ℂ) (t : (Fin n → ℂ) → (Fin p → ℂ))
    (U : Set (Fin n → ℂ)) :
    IsRollingMotion x₀ x R t U ↔
      ∀ u ∈ U,
        R u ∈ Matrix.orthogonalGroup (Fin p) ℂ ∧
        R u *ᵥ x₀ u + t u = x u ∧
        ∀ j : Fin n, R u *ᵥ coordTangent x₀ u j = coordTangent x u j :=
  Iff.rfl

theorem IsRollingMotion.isIsometricOn {n p : ℕ} {x₀ x : (Fin n → ℂ) → (Fin p → ℂ)}
    {R : (Fin n → ℂ) → Matrix (Fin p) (Fin p) ℂ} {t : (Fin n → ℂ) → (Fin p → ℂ)}
    {U : Set (Fin n → ℂ)} (h : IsRollingMotion x₀ x R t U) :
    IsIsometricOn x x₀ U := by
  intro u hu
  obtain ⟨hR, -, htan⟩ := h u hu
  ext j k
  rw [firstFundForm_apply, firstFundForm_apply, ← htan j, ← htan k]
  exact Matrix.mem_orthogonalGroup_iff_dotProduct_mulVec.mp hR _ _

theorem IsRollingMotion.comp {n p : ℕ} {x₀ x₁ x₂ : (Fin n → ℂ) → (Fin p → ℂ)}
    {R₁ R₂ : (Fin n → ℂ) → Matrix (Fin p) (Fin p) ℂ}
    {t₁ t₂ : (Fin n → ℂ) → (Fin p → ℂ)} {U : Set (Fin n → ℂ)}
    (h₁ : IsRollingMotion x₀ x₁ R₁ t₁ U) (h₂ : IsRollingMotion x₁ x₂ R₂ t₂ U) :
    IsRollingMotion x₀ x₂ (fun u ↦ R₂ u * R₁ u) (fun u ↦ R₂ u *ᵥ t₁ u + t₂ u) U := by
  intro u hu
  obtain ⟨hR1, hx1, ht1⟩ := h₁ u hu
  obtain ⟨hR2, hx2, ht2⟩ := h₂ u hu
  refine ⟨Submonoid.mul_mem _ hR2 hR1, ?_, fun j ↦ ?_⟩
  · rw [← Matrix.mulVec_mulVec, ← add_assoc, ← Matrix.mulVec_add, hx1, hx2]
  · rw [← Matrix.mulVec_mulVec, ht1 j, ht2 j]

theorem IsRollingMotion.symm {n p : ℕ} {x₀ x : (Fin n → ℂ) → (Fin p → ℂ)}
    {R : (Fin n → ℂ) → Matrix (Fin p) (Fin p) ℂ} {t : (Fin n → ℂ) → (Fin p → ℂ)}
    {U : Set (Fin n → ℂ)} (h : IsRollingMotion x₀ x R t U) :
    IsRollingMotion x x₀ (fun u ↦ (R u)ᵀ) (fun u ↦ -((R u)ᵀ *ᵥ t u)) U := by
  intro u hu
  obtain ⟨hR, hx, ht⟩ := h u hu
  have hRT : (R u)ᵀ ∈ Matrix.orthogonalGroup (Fin p) ℂ := by
    rw [Matrix.mem_orthogonalGroup_iff, Matrix.transpose_transpose]
    exact (Matrix.mem_orthogonalGroup_iff' _ _).mp hR
  have hRtR : (R u)ᵀ * R u = 1 := (Matrix.mem_orthogonalGroup_iff' _ _).mp hR
  refine ⟨hRT, ?_, fun j ↦ ?_⟩
  · dsimp only
    rw [← hx, Matrix.mulVec_add, Matrix.mulVec_mulVec, hRtR, Matrix.one_mulVec, add_assoc,
      add_neg_cancel, add_zero]
  · rw [← ht j, Matrix.mulVec_mulVec, hRtR, Matrix.one_mulVec]

end FocalAndRolling

end ComplexSubmanifold
