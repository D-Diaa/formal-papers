module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Symmetric

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.LinearAlgebra.Matrix.Block

/-!
# Free-Boundary Strip Domains, Flattening Diffeomorphisms, and Transformed Stokes Operators

This module develops the general geometric and differential-operator calculus for free-boundary
incompressible viscous fluid layers over an arbitrary cross-section `B` and over Euclidean
coordinates `EuclideanSpace ℝ (Fin n)`:
1. **Strip-like graph domains and boundaries**: `stripDomain ζ` (`Ω_ζ = {0 < x_n < ζ(x')}`),
   `graphSurface ζ` (`Σ_ζ = {x_n = ζ(x')}`), `bottomSurface B` (`Σ_0 = {x_n = 0}`), and the
   canonical top-boundary projection `topSurfaceEquiv b : Σ_b ≃ B`.
2. **Vertical flattening maps `𝔉_η` and `𝔉_η⁻¹`**: `flatteningMap b η` and `invFlatteningMap b η`
   between the fixed equilibrium strip `Ω_b` and the perturbed strip `Ω_{b + η}` when `b > 0`
   and `b + η(x') > 0`, bundled as `flatteningEquiv`, preserving `Σ_0`, mapping `Σ_b` onto
   `Σ_{b + η}`, and mapping `Ω_b` onto `Ω_{b + η}`.
3. **Jacobian and inverse-transpose geometry matrix `𝒜 = (∇𝔉_η)⁻ᵀ`**: explicit `(d + 1) × (d + 1)`
   matrices `flatteningJacMatrix`, `flatteningGeomMatrix`, scalar Jacobian `flatteningJacDet`
   (`𝒥 = 1 + η / b`), and inverse Jacobian `flatteningInvJac` (`𝒦 = b / (b + η)`), with exact
   determinant identity `det (∇𝔉_η) = 1 + η / b` and exact matrix inversion `(∇𝔉_η)ᵀ * 𝒜 = 1`
   and `𝒜 * (∇𝔉_η)ᵀ = 1`.
4. **Transformed `𝒜`-differential operators and classical Newtonian stress**: `coordPartial`,
   `matGrad` (`∇_𝒜`), `matConvect` (`X · ∇_𝒜 u`), `matDiv` (`div_𝒜`), `matSymGrad` (`𝔻_𝒜`),
   `matStress` (`S_𝒜(p, u) = p I - 𝔻_𝒜 u`), `matTensorDiv` (`div_𝒜 M`), `matLaplacian` (`Δ_𝒜 u`),
   standard identity-matrix specializations (`euclidGrad`, `euclidDiv`, `symGrad`,
   `newtonianStress`, `tensorDiv`, `euclidVecLaplacian`), surface normals `nonUnitNormal` and
   `unitUpperNormal`, `meanCurvatureOp`, and the exact identity
   `div S(p, u) = ∇p - Δu - ∇(div u)` (reducing to `∇p - Δu` on divergence-free fields).

## Main declarations

- `StripFlattening.stripDomain`, `StripFlattening.graphSurface`, `StripFlattening.bottomSurface`,
  `StripFlattening.topSurfaceEquiv`.
- `StripFlattening.flatteningMap`, `StripFlattening.invFlatteningMap`,
  `StripFlattening.flatteningEquiv`, `StripFlattening.image_stripDomain_flatteningMap`,
  `StripFlattening.image_graphSurface_flatteningMap`,
  `StripFlattening.flatteningMap_bottomSurface`.
- `StripFlattening.flatteningJacDet`, `StripFlattening.flatteningInvJac`,
  `StripFlattening.flatteningJacMatrix`, `StripFlattening.flatteningGeomMatrix`,
  `StripFlattening.det_flatteningJacMatrix`,
  `StripFlattening.transpose_flatteningJacMatrix_mul_geomMatrix`,
  `StripFlattening.geomMatrix_mul_transpose_flatteningJacMatrix`.
- `StripFlattening.coordPartial`, `StripFlattening.matGrad`, `StripFlattening.matConvect`,
  `StripFlattening.matDiv`, `StripFlattening.matSymGrad`, `StripFlattening.matStress`,
  `StripFlattening.matTensorDiv`, `StripFlattening.matLaplacian`,
  `StripFlattening.isSymm_matSymGrad`, `StripFlattening.isSymm_matStress`.
- `StripFlattening.euclidGrad`, `StripFlattening.euclidDiv`, `StripFlattening.symGrad`,
  `StripFlattening.newtonianStress`, `StripFlattening.tensorDiv`,
  `StripFlattening.euclidVecLaplacian`, `StripFlattening.nonUnitNormal`,
  `StripFlattening.unitUpperNormal`, `StripFlattening.meanCurvatureOp`,
  `StripFlattening.outerProdMatrix`,
  `StripFlattening.tensorDiv_newtonianStress`,
  `StripFlattening.tensorDiv_newtonianStress_of_div_eq_zero`.
-/

public section

noncomputable section

open Matrix Set
open scoped ContDiff Matrix

namespace StripFlattening

/-! ### Part 1: Strip-Like Domains, Boundaries, and Vertical Flattening Bijections -/

section Domains

variable {B : Type*}

/-- Strip-like fluid domain `Ω_ζ = {(x', x_n) ∈ B × ℝ | 0 < x_n ∧ x_n < ζ(x')}`. -/
def stripDomain (ζ : B → ℝ) : Set (B × ℝ) :=
  {x : B × ℝ | 0 < x.2 ∧ x.2 < ζ x.1}

@[simp]
theorem mem_stripDomain_iff {ζ : B → ℝ} {x : B × ℝ} :
    x ∈ stripDomain ζ ↔ 0 < x.2 ∧ x.2 < ζ x.1 := Iff.rfl

/-- Upper graph hypersurface `Σ_ζ = {(x', x_n) ∈ B × ℝ | x_n = ζ(x')}`. -/
def graphSurface (ζ : B → ℝ) : Set (B × ℝ) :=
  {x : B × ℝ | x.2 = ζ x.1}

@[simp]
theorem mem_graphSurface_iff {ζ : B → ℝ} {x : B × ℝ} :
    x ∈ graphSurface ζ ↔ x.2 = ζ x.1 := Iff.rfl

/-- Flat rigid lower boundary `Σ_0 = {(x', x_n) ∈ B × ℝ | x_n = 0}`. -/
def bottomSurface (B : Type*) : Set (B × ℝ) :=
  {x : B × ℝ | x.2 = 0}

@[simp]
theorem mem_bottomSurface_iff {x : B × ℝ} :
    x ∈ bottomSurface B ↔ x.2 = 0 := Iff.rfl

/-- Canonical identification `π : Σ_b ≃ B` sending `((x', b), rfl)` to `x'`. -/
def topSurfaceEquiv (b : ℝ) : graphSurface (fun _ : B ↦ b) ≃ B where
  toFun x := x.1.1
  invFun x' := ⟨(x', b), rfl⟩
  left_inv x := Subtype.ext (Prod.ext rfl x.2.symm)
  right_inv _ := rfl

/-- Vertical flattening map `𝔉_η(x', x_n) = (x', x_n + x_n η(x') / b)`. -/
def flatteningMap (b : ℝ) (η : B → ℝ) (x : B × ℝ) : B × ℝ :=
  (x.1, x.2 + x.2 * η x.1 / b)

@[simp]
theorem flatteningMap_apply (b : ℝ) (η : B → ℝ) (x : B × ℝ) :
    flatteningMap b η x = (x.1, x.2 + x.2 * η x.1 / b) := by rfl

/-- Inverse flattening map `𝔉_η⁻¹(y', y_n) = (y', b y_n / (b + η(y')))`. -/
def invFlatteningMap (b : ℝ) (η : B → ℝ) (y : B × ℝ) : B × ℝ :=
  (y.1, b * y.2 / (b + η y.1))

@[simp]
theorem invFlatteningMap_apply (b : ℝ) (η : B → ℝ) (y : B × ℝ) :
    invFlatteningMap b η y = (y.1, b * y.2 / (b + η y.1)) := by rfl

theorem flatteningMap_zero (b : ℝ) (x : B × ℝ) :
    flatteningMap b (0 : B → ℝ) x = x := by
  ext <;> simp [flatteningMap]

/-- Left inverse law `𝔉_η⁻¹(𝔉_η(x)) = x` whenever `b ≠ 0` and `b + η(x') ≠ 0`. -/
theorem invFlatteningMap_flatteningMap {b : ℝ} (hb : b ≠ 0) {η : B → ℝ}
    (x : B × ℝ) (hη : b + η x.1 ≠ 0) :
    invFlatteningMap b η (flatteningMap b η x) = x := by
  ext
  · rfl
  · dsimp [flatteningMap, invFlatteningMap]
    field_simp [hb, hη]

/-- Right inverse law `𝔉_η(𝔉_η⁻¹(y)) = y` whenever `b ≠ 0` and `b + η(y') ≠ 0`. -/
theorem flatteningMap_invFlatteningMap {b : ℝ} (hb : b ≠ 0) {η : B → ℝ}
    (y : B × ℝ) (hη : b + η y.1 ≠ 0) :
    flatteningMap b η (invFlatteningMap b η y) = y := by
  ext
  · rfl
  · dsimp [flatteningMap, invFlatteningMap]
    field_simp [hb, hη]

/-- Bundled ambient bijection `𝔉_η : (B × ℝ) ≃ (B × ℝ)` when `b ≠ 0` and `∀ x', b + η(x') ≠ 0`. -/
def flatteningEquiv {b : ℝ} (hb : b ≠ 0) {η : B → ℝ} (hη : ∀ x', b + η x' ≠ 0) :
    (B × ℝ) ≃ (B × ℝ) where
  toFun := flatteningMap b η
  invFun := invFlatteningMap b η
  left_inv x := invFlatteningMap_flatteningMap hb x (hη x.1)
  right_inv y := flatteningMap_invFlatteningMap hb y (hη y.1)

@[simp]
theorem flatteningEquiv_apply {b : ℝ} (hb : b ≠ 0) {η : B → ℝ}
    (hη : ∀ x', b + η x' ≠ 0) (x : B × ℝ) :
    flatteningEquiv hb hη x = flatteningMap b η x := by rfl

@[simp]
theorem flatteningEquiv_symm_apply {b : ℝ} (hb : b ≠ 0) {η : B → ℝ}
    (hη : ∀ x', b + η x' ≠ 0) (y : B × ℝ) :
    (flatteningEquiv hb hη).symm y = invFlatteningMap b η y := by rfl

/-- `flatteningMap b η` fixes every point on `bottomSurface B` (`x_n = 0`). -/
theorem flatteningMap_bottomSurface (b : ℝ) (η : B → ℝ) {x : B × ℝ}
    (hx : x ∈ bottomSurface B) :
    flatteningMap b η x = x := by
  rcases x with ⟨x', xₙ⟩
  rw [mem_bottomSurface_iff] at hx
  subst hx
  simp [flatteningMap]

/-- `flatteningMap b η` maps the equilibrium top boundary `Σ_b` onto `Σ_{b + η}` when `b ≠ 0`. -/
theorem image_graphSurface_flatteningMap {b : ℝ} (hb : b ≠ 0) (η : B → ℝ) :
    flatteningMap b η '' graphSurface (fun _ : B ↦ b) =
      graphSurface (fun x' : B ↦ b + η x') := by
  ext ⟨y', yₙ⟩
  constructor
  · rintro ⟨⟨x', xₙ⟩, hx, hxy⟩
    rw [mem_graphSurface_iff] at hx ⊢
    subst hx
    injection hxy with hx' hyₙ
    subst hx'
    rw [← hyₙ]
    field_simp [hb]
  · intro hy
    rw [mem_graphSurface_iff] at hy
    dsimp at hy
    refine ⟨(y', b), rfl, ?_⟩
    ext
    · rfl
    · dsimp [flatteningMap]
      rw [hy]
      field_simp [hb]

/-- When `b > 0` and `∀ x', 0 < b + η x'`, `flatteningMap b η` maps the flat equilibrium strip
`Ω_b` onto the perturbed fluid strip `Ω_{b + η}`. -/
theorem image_stripDomain_flatteningMap {b : ℝ} (hb : 0 < b) {η : B → ℝ}
    (hη : ∀ x', 0 < b + η x') :
    flatteningMap b η '' stripDomain (fun _ : B ↦ b) =
      stripDomain (fun x' : B ↦ b + η x') := by
  ext y
  have hfactor : ∀ (x' : B) (t : ℝ), t + t * η x' / b = t * ((b + η x') / b) := by
    intro x' t
    field_simp [hb.ne']
  constructor
  · rintro ⟨x, ⟨hx0, hxb⟩, rfl⟩
    have hpos : 0 < (b + η x.1) / b := div_pos (hη x.1) hb
    refine ⟨?_, ?_⟩
    · dsimp [flatteningMap]
      rw [hfactor]
      exact mul_pos hx0 hpos
    · dsimp [flatteningMap]
      rw [hfactor]
      calc
        x.2 * ((b + η x.1) / b) < b * ((b + η x.1) / b) :=
          mul_lt_mul_of_pos_right hxb hpos
        _ = b + η x.1 := mul_div_cancel₀ _ hb.ne'
  · intro ⟨hy0, hytop⟩
    refine ⟨invFlatteningMap b η y, ?_, flatteningMap_invFlatteningMap hb.ne' y (hη y.1).ne'⟩
    refine ⟨?_, ?_⟩
    · dsimp [invFlatteningMap]
      exact div_pos (mul_pos hb hy0) (hη y.1)
    · dsimp [invFlatteningMap]
      rw [div_lt_iff₀ (hη y.1)]
      exact mul_lt_mul_of_pos_left hytop hb

end Domains

/-! ### Part 2: Jacobian Determinant `𝒥`, Inverse `𝒦`, and Matrix `𝒜 = (∇𝔉_η)⁻ᵀ` -/

/-- Scalar Jacobian determinant `𝒥(b, η) = 1 + η / b` of the flattening map. -/
@[expose]
def flatteningJacDet (b ηx : ℝ) : ℝ :=
  1 + ηx / b

theorem flatteningJacDet_def (b ηx : ℝ) :
    flatteningJacDet b ηx = 1 + ηx / b := by rfl

/-- Inverse Jacobian factor `𝒦(b, η) = b / (b + η)`. -/
@[expose]
def flatteningInvJac (b ηx : ℝ) : ℝ :=
  b / (b + ηx)

theorem flatteningInvJac_def (b ηx : ℝ) :
    flatteningInvJac b ηx = b / (b + ηx) := by rfl

/-- Reciprocal identity `𝒥 * 𝒦 = 1` when `b ≠ 0` and `b + η ≠ 0`. -/
theorem flatteningJacDet_mul_invJac {b ηx : ℝ} (hb : b ≠ 0) (hη : b + ηx ≠ 0) :
    flatteningJacDet b ηx * flatteningInvJac b ηx = 1 := by
  dsimp [flatteningJacDet, flatteningInvJac]
  field_simp [hb, hη]

/-- The `(d + 1) × (d + 1)` Jacobian matrix `∇𝔉_η(x)` with block form
`[[I_d, 0], [x_n (∇'η)ᵀ / b, 1 + η / b]]`. -/
@[expose]
def flatteningJacMatrix {d : ℕ} (b xₙ ηx : ℝ) (gradEta : Fin d → ℝ) :
    Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ :=
  Matrix.of <|
    Fin.lastCases
      (Fin.lastCases (1 + ηx / b) fun j ↦ xₙ * gradEta j / b)
      (fun i ↦ Fin.lastCases 0 fun j ↦ if i = j then 1 else 0)

/-- The `(d + 1) × (d + 1)` inverse-transpose geometry matrix `𝒜(x) = (∇𝔉_η(x))⁻ᵀ` with block
form `[[I_d, -x_n ∇'η / (b + η)], [0, b / (b + η)]]`. -/
@[expose]
def flatteningGeomMatrix {d : ℕ} (b xₙ ηx : ℝ) (gradEta : Fin d → ℝ) :
    Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ :=
  Matrix.of <|
    Fin.lastCases
      (Fin.lastCases (b / (b + ηx)) fun _ ↦ 0)
      (fun i ↦ Fin.lastCases (-xₙ * gradEta i / (b + ηx)) fun j ↦ if i = j then 1 else 0)

@[simp]
theorem flatteningJacMatrix_zero {d : ℕ} (b xₙ : ℝ) :
    flatteningJacMatrix b xₙ 0 (0 : Fin d → ℝ) = 1 := by
  ext i j
  refine Fin.lastCases ?_ (fun i' ↦ ?_) i <;> refine Fin.lastCases ?_ (fun j' ↦ ?_) j
  · simp [flatteningJacMatrix]
  · simp [flatteningJacMatrix, (Fin.castSucc_lt_last j').ne']
  · simp [flatteningJacMatrix, (Fin.castSucc_lt_last i').ne]
  · simp [flatteningJacMatrix, Matrix.one_apply, Fin.castSucc_inj]

@[simp]
theorem flatteningGeomMatrix_zero {d : ℕ} {b : ℝ} (hb : b ≠ 0) (xₙ : ℝ) :
    flatteningGeomMatrix b xₙ 0 (0 : Fin d → ℝ) = 1 := by
  ext i j
  refine Fin.lastCases ?_ (fun i' ↦ ?_) i <;> refine Fin.lastCases ?_ (fun j' ↦ ?_) j
  · simp [flatteningGeomMatrix, hb]
  · simp [flatteningGeomMatrix, (Fin.castSucc_lt_last j').ne']
  · simp [flatteningGeomMatrix, (Fin.castSucc_lt_last i').ne]
  · simp [flatteningGeomMatrix, Matrix.one_apply, Fin.castSucc_inj]

/-- Exact determinant formula `det (flatteningJacMatrix b xₙ ηx gradEta) = 1 + ηx / b`. -/
theorem det_flatteningJacMatrix {d : ℕ} (b xₙ ηx : ℝ) (gradEta : Fin d → ℝ) :
    (flatteningJacMatrix b xₙ ηx gradEta).det = flatteningJacDet b ηx := by
  rw [← Matrix.det_transpose]
  have htri : Matrix.IsUpperTriangular (flatteningJacMatrix b xₙ ηx gradEta)ᵀ := by
    intro i j
    revert i
    refine Fin.lastCases ?_ (fun j' ↦ ?_) j
    · intro i hij
      exact absurd hij (not_lt_of_ge (Fin.le_last i))
    · intro i
      refine Fin.lastCases ?_ (fun i' ↦ ?_) i
      · intro _
        simp [flatteningJacMatrix]
      · intro hij
        have hne : j' ≠ i' := (Fin.castSucc_lt_castSucc_iff.mp hij).ne
        simp [flatteningJacMatrix, hne]
  rw [Matrix.det_of_isUpperTriangular htri, Fin.prod_univ_castSucc]
  have hones : (∏ i : Fin d, (flatteningJacMatrix b xₙ ηx gradEta)ᵀ i.castSucc i.castSucc) = 1 := by
    refine Finset.prod_eq_one fun i _ ↦ ?_
    simp [flatteningJacMatrix]
  rw [hones, one_mul]
  simp [flatteningJacMatrix, flatteningJacDet]

/-- Exact right-inverse identity `(∇𝔉_η)ᵀ * 𝒜 = I_{d + 1}` when `b ≠ 0` and `b + η ≠ 0`. -/
theorem transpose_flatteningJacMatrix_mul_geomMatrix {d : ℕ} {b xₙ ηx : ℝ}
    (hb : b ≠ 0) (hη : b + ηx ≠ 0) (gradEta : Fin d → ℝ) :
    (flatteningJacMatrix b xₙ ηx gradEta)ᵀ * flatteningGeomMatrix b xₙ ηx gradEta = 1 := by
  ext r c
  rw [Matrix.mul_apply, Fin.sum_univ_castSucc]
  refine Fin.lastCases ?_ (fun i ↦ ?_) r <;> refine Fin.lastCases ?_ (fun j ↦ ?_) c
  · have hsum : (∑ k : Fin d,
        (flatteningJacMatrix b xₙ ηx gradEta)ᵀ (Fin.last d) k.castSucc *
          flatteningGeomMatrix b xₙ ηx gradEta k.castSucc (Fin.last d)) = 0 := by
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      simp [flatteningJacMatrix]
    rw [hsum, zero_add]
    simp only [Matrix.transpose_apply, flatteningJacMatrix, Fin.lastCases_last,
      flatteningGeomMatrix, Matrix.of_apply, Matrix.one_apply_eq]
    field_simp [hb, hη]
  · have hsum : (∑ k : Fin d,
        (flatteningJacMatrix b xₙ ηx gradEta)ᵀ (Fin.last d) k.castSucc *
          flatteningGeomMatrix b xₙ ηx gradEta k.castSucc j.castSucc) = 0 := by
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      simp [flatteningJacMatrix]
    rw [hsum, zero_add]
    simp [flatteningJacMatrix, flatteningGeomMatrix, (Fin.castSucc_lt_last j).ne']
  · have hsum : (∑ k : Fin d,
        (flatteningJacMatrix b xₙ ηx gradEta)ᵀ i.castSucc k.castSucc *
          flatteningGeomMatrix b xₙ ηx gradEta k.castSucc (Fin.last d)) =
        -xₙ * gradEta i / (b + ηx) := by
      rw [Finset.sum_eq_single i]
      · simp [flatteningJacMatrix, flatteningGeomMatrix]
      · intro k _ hki
        simp [flatteningJacMatrix, hki]
      · intro hi; exact False.elim (hi (Finset.mem_univ i))
    rw [hsum]
    simp only [Matrix.transpose_apply, flatteningJacMatrix, Fin.lastCases_last,
      Fin.lastCases_castSucc, flatteningGeomMatrix, Matrix.of_apply, Matrix.one_apply,
      (Fin.castSucc_lt_last i).ne, ↓reduceIte]
    field_simp [hb, hη]
    ring
  · have hsum : (∑ k : Fin d,
        (flatteningJacMatrix b xₙ ηx gradEta)ᵀ i.castSucc k.castSucc *
          flatteningGeomMatrix b xₙ ηx gradEta k.castSucc j.castSucc) =
        if i = j then 1 else 0 := by
      rw [Finset.sum_eq_single i]
      · simp [flatteningJacMatrix, flatteningGeomMatrix]
      · intro k _ hki
        simp [flatteningJacMatrix, hki]
      · intro hi; exact False.elim (hi (Finset.mem_univ i))
    rw [hsum]
    simp [flatteningJacMatrix, flatteningGeomMatrix, Matrix.one_apply, Fin.castSucc_inj]

/-- Exact left-inverse identity `𝒜 * (∇𝔉_η)ᵀ = I_{d + 1}` when `b ≠ 0` and `b + η ≠ 0`. -/
theorem geomMatrix_mul_transpose_flatteningJacMatrix {d : ℕ} {b xₙ ηx : ℝ}
    (hb : b ≠ 0) (hη : b + ηx ≠ 0) (gradEta : Fin d → ℝ) :
    flatteningGeomMatrix b xₙ ηx gradEta * (flatteningJacMatrix b xₙ ηx gradEta)ᵀ = 1 :=
  mul_eq_one_comm.mpr (transpose_flatteningJacMatrix_mul_geomMatrix hb hη gradEta)

/-! ### Part 3: Transformed `𝒜`-Differential Operators and Classical Stress Calculus -/

/-- Coordinate partial derivative `∂_k f(x) = fderiv ℝ f x e_k` on `EuclideanSpace ℝ (Fin n)`. -/
@[expose]
def coordPartial {n : ℕ} {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (k : Fin n) (f : EuclideanSpace ℝ (Fin n) → V) (x : EuclideanSpace ℝ (Fin n)) : V :=
  fderiv ℝ f x (EuclideanSpace.single k (1 : ℝ))

theorem coordPartial_def {n : ℕ} {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (k : Fin n) (f : EuclideanSpace ℝ (Fin n) → V) (x : EuclideanSpace ℝ (Fin n)) :
    coordPartial k f x = fderiv ℝ f x (EuclideanSpace.single k (1 : ℝ)) := by rfl

/-- Transformed gradient `(∇_𝒜 f)_i = ∑_j 𝒜_{ij} ∂_j f`. -/
@[expose]
def matGrad {n : ℕ} (A : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 fun i ↦ ∑ j : Fin n, A x i j * coordPartial j f x

theorem matGrad_def {n : ℕ} (A : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    matGrad A f x = WithLp.toLp 2 fun i ↦ ∑ j : Fin n, A x i j * coordPartial j f x := by rfl

/-- Transformed directional convection `(X · ∇_𝒜 u)_i = ∑_{j, k} X_j 𝒜_{jk} ∂_k u_i`. -/
@[expose]
def matConvect {n : ℕ} (A : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (X u : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 fun i ↦
    ∑ j : Fin n, ∑ k : Fin n, (X x).ofLp j * A x j k * coordPartial k (fun y ↦ (u y).ofLp i) x

theorem matConvect_def {n : ℕ} (A : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (X u : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) :
    matConvect A X u x = WithLp.toLp 2 fun i ↦
      ∑ j : Fin n, ∑ k : Fin n,
        (X x).ofLp j * A x j k * coordPartial k (fun y ↦ (u y).ofLp i) x := by rfl

/-- Transformed divergence `div_𝒜 X = ∑_{i, j} 𝒜_{ij} ∂_j X_i`. -/
@[expose]
def matDiv {n : ℕ} (A : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (X : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ∑ i : Fin n, ∑ j : Fin n, A x i j * coordPartial j (fun y ↦ (X y).ofLp i) x

theorem matDiv_def {n : ℕ} (A : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (X : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) :
    matDiv A X x =
      ∑ i : Fin n, ∑ j : Fin n, A x i j * coordPartial j (fun y ↦ (X y).ofLp i) x := by rfl

/-- Transformed symmetrized gradient `(𝔻_𝒜 u)_{ij} = ∑_k (𝒜_{ik} ∂_k u_j + 𝒜_{jk} ∂_k u_i)`. -/
@[expose]
def matSymGrad {n : ℕ} (A : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (u : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦
    ∑ k : Fin n,
      (A x i k * coordPartial k (fun y ↦ (u y).ofLp j) x +
        A x j k * coordPartial k (fun y ↦ (u y).ofLp i) x)

theorem matSymGrad_def {n : ℕ} (A : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (u : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) :
    matSymGrad A u x = Matrix.of fun i j ↦
      ∑ k : Fin n,
        (A x i k * coordPartial k (fun y ↦ (u y).ofLp j) x +
          A x j k * coordPartial k (fun y ↦ (u y).ofLp i) x) := by rfl

/-- Transformed Newtonian stress tensor `S_𝒜(p, u) = p I - 𝔻_𝒜 u`. -/
@[expose]
def matStress {n : ℕ} (A : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (p : EuclideanSpace ℝ (Fin n) → ℝ)
    (u : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) : Matrix (Fin n) (Fin n) ℝ :=
  p x • (1 : Matrix (Fin n) (Fin n) ℝ) - matSymGrad A u x

theorem matStress_def {n : ℕ} (A : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (p : EuclideanSpace ℝ (Fin n) → ℝ)
    (u : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) :
    matStress A p u x = p x • (1 : Matrix (Fin n) (Fin n) ℝ) - matSymGrad A u x := by rfl

/-- Transformed row-wise tensor divergence `(div_𝒜 M)_i = ∑_{j, k} 𝒜_{jk} ∂_k M_{ij}`. -/
@[expose]
def matTensorDiv {n : ℕ} (A : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (M : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 fun i ↦
    ∑ j : Fin n, ∑ k : Fin n, A x j k * coordPartial k (fun y ↦ M y i j) x

theorem matTensorDiv_def {n : ℕ} (A : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (M : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    matTensorDiv A M x = WithLp.toLp 2 fun i ↦
      ∑ j : Fin n, ∑ k : Fin n, A x j k * coordPartial k (fun y ↦ M y i j) x := by rfl

/-- Transformed vector Laplacian `(Δ_𝒜 u)_i = ∑_{j, k, m} 𝒜_{jk} ∂_k (𝒜_{jm} ∂_m u_i)`. -/
@[expose]
def matLaplacian {n : ℕ} (A : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (u : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 fun i ↦
    ∑ j : Fin n, ∑ k : Fin n,
      A x j k * coordPartial k
        (fun y ↦ ∑ m : Fin n, A y j m * coordPartial m (fun z ↦ (u z).ofLp i) y) x

theorem matLaplacian_def {n : ℕ} (A : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (u : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) :
    matLaplacian A u x = WithLp.toLp 2 fun i ↦
      ∑ j : Fin n, ∑ k : Fin n,
        A x j k * coordPartial k
          (fun y ↦ ∑ m : Fin n, A y j m * coordPartial m (fun z ↦ (u z).ofLp i) y) x := by rfl

/-- Standard Euclidean gradient `∇f` (`matGrad (fun _ ↦ 1) f`). -/
@[expose]
def euclidGrad {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 fun i ↦ coordPartial i f x

theorem euclidGrad_def {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    euclidGrad f x = WithLp.toLp 2 fun i ↦ coordPartial i f x := by rfl

/-- Standard Euclidean divergence `div X = ∑_i ∂_i X_i`. -/
@[expose]
def euclidDiv {n : ℕ} (X : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ∑ i : Fin n, coordPartial i (fun y ↦ (X y).ofLp i) x

theorem euclidDiv_def {n : ℕ} (X : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) :
    euclidDiv X x = ∑ i : Fin n, coordPartial i (fun y ↦ (X y).ofLp i) x := by rfl

/-- Standard symmetrized velocity gradient `𝔻u = ∇u + (∇u)ᵀ`. -/
@[expose]
def symGrad {n : ℕ} (u : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦
    coordPartial j (fun y ↦ (u y).ofLp i) x + coordPartial i (fun y ↦ (u y).ofLp j) x

theorem symGrad_def {n : ℕ} (u : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) :
    symGrad u x = Matrix.of fun i j ↦
      coordPartial j (fun y ↦ (u y).ofLp i) x + coordPartial i (fun y ↦ (u y).ofLp j) x := by rfl

/-- Standard Newtonian viscous stress tensor `S(p, u) = p I - 𝔻u`. -/
@[expose]
def newtonianStress {n : ℕ} (p : EuclideanSpace ℝ (Fin n) → ℝ)
    (u : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) : Matrix (Fin n) (Fin n) ℝ :=
  p x • (1 : Matrix (Fin n) (Fin n) ℝ) - symGrad u x

theorem newtonianStress_def {n : ℕ} (p : EuclideanSpace ℝ (Fin n) → ℝ)
    (u : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) :
    newtonianStress p u x = p x • (1 : Matrix (Fin n) (Fin n) ℝ) - symGrad u x := by rfl

/-- Standard row-wise tensor divergence `(div M)_i = ∑_j ∂_j M_{ij}`. -/
@[expose]
def tensorDiv {n : ℕ} (M : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 fun i ↦ ∑ j : Fin n, coordPartial j (fun y ↦ M y i j) x

theorem tensorDiv_def {n : ℕ} (M : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    tensorDiv M x = WithLp.toLp 2 fun i ↦ ∑ j : Fin n, coordPartial j (fun y ↦ M y i j) x := by rfl

/-- Componentwise Euclidean vector Laplacian `(Δu)_i = ∑_j ∂_j (∂_j u_i)`. -/
@[expose]
def euclidVecLaplacian {n : ℕ} (u : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 fun i ↦
    ∑ j : Fin n, coordPartial j (coordPartial j (fun y ↦ (u y).ofLp i)) x

theorem euclidVecLaplacian_def {n : ℕ} (u : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) :
    euclidVecLaplacian u x = WithLp.toLp 2 fun i ↦
      ∑ j : Fin n, coordPartial j (coordPartial j (fun y ↦ (u y).ofLp i)) x := by rfl

/-- Rank-one outer-product matrix `(v ⊗ w)_{ij} = v_i w_j`. -/
@[expose]
def outerProdMatrix {n : ℕ} (v w : EuclideanSpace ℝ (Fin n)) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦ v.ofLp i * w.ofLp j

theorem outerProdMatrix_def {n : ℕ} (v w : EuclideanSpace ℝ (Fin n)) :
    outerProdMatrix v w = Matrix.of fun i j ↦ v.ofLp i * w.ofLp j := by rfl

/-- Non-unit upper graph normal `𝒩 = (-∇'η, 1) ∈ EuclideanSpace ℝ (Fin (d + 1))`. -/
@[expose]
def nonUnitNormal {d : ℕ} (gradEta : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin (d + 1)) :=
  WithLp.toLp 2 <| Fin.lastCases 1 fun i ↦ -(gradEta.ofLp i)

theorem nonUnitNormal_def {d : ℕ} (gradEta : EuclideanSpace ℝ (Fin d)) :
    nonUnitNormal gradEta = WithLp.toLp 2 (Fin.lastCases 1 fun i ↦ -(gradEta.ofLp i)) := by rfl

/-- Unit outward upper graph normal `ν = (-∇'η, 1) / √(1 + ‖∇'η‖²)`. -/
@[expose]
def unitUpperNormal {d : ℕ} (gradEta : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin (d + 1)) :=
  (Real.sqrt (1 + ‖gradEta‖ ^ 2))⁻¹ • nonUnitNormal gradEta

theorem unitUpperNormal_def {d : ℕ} (gradEta : EuclideanSpace ℝ (Fin d)) :
    unitUpperNormal gradEta = (Real.sqrt (1 + ‖gradEta‖ ^ 2))⁻¹ • nonUnitNormal gradEta := by rfl

/-- Mean-curvature operator `ℋ(η)(x') = div' (∇'η / √(1 + ‖∇'η‖²))(x')` on `ℝ^d`. -/
@[expose]
def meanCurvatureOp {d : ℕ} (η : EuclideanSpace ℝ (Fin d) → ℝ)
    (x' : EuclideanSpace ℝ (Fin d)) : ℝ :=
  euclidDiv (fun y' ↦ (Real.sqrt (1 + ‖euclidGrad η y'‖ ^ 2))⁻¹ • euclidGrad η y') x'

theorem meanCurvatureOp_def {d : ℕ} (η : EuclideanSpace ℝ (Fin d) → ℝ)
    (x' : EuclideanSpace ℝ (Fin d)) :
    meanCurvatureOp η x' =
      euclidDiv (fun y' ↦ (Real.sqrt (1 + ‖euclidGrad η y'‖ ^ 2))⁻¹ • euclidGrad η y') x' := by rfl

/-- Symmetry of the transformed strain tensor `𝔻_𝒜 u`. -/
theorem isSymm_matSymGrad {n : ℕ} (A : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (u : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) :
    (matSymGrad A u x).IsSymm := by
  ext i j
  simp only [Matrix.transpose_apply, matSymGrad, Matrix.of_apply]
  refine Finset.sum_congr rfl fun k _ ↦ add_comm _ _

/-- Symmetry of the transformed Newtonian stress tensor `S_𝒜(p, u)`. -/
theorem isSymm_matStress {n : ℕ} (A : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (p : EuclideanSpace ℝ (Fin n) → ℝ)
    (u : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) :
    (matStress A p u x).IsSymm :=
  (Matrix.isSymm_one.smul (p x)).sub (isSymm_matSymGrad A u x)

@[simp]
theorem matGrad_one {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    matGrad (fun _ ↦ 1) f x = euclidGrad f x := by
  ext i
  simp [matGrad, euclidGrad, Matrix.one_apply]

@[simp]
theorem matDiv_one {n : ℕ} (X : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) :
    matDiv (fun _ ↦ 1) X x = euclidDiv X x := by
  dsimp [matDiv, euclidDiv]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp [Matrix.one_apply]

@[simp]
theorem matSymGrad_one {n : ℕ} (u : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) :
    matSymGrad (fun _ ↦ 1) u x = symGrad u x := by
  ext i j
  dsimp [matSymGrad, symGrad]
  rw [Finset.sum_add_distrib]
  have h1 : (∑ k : Fin n, (1 : Matrix (Fin n) (Fin n) ℝ) i k *
      coordPartial k (fun y ↦ (u y).ofLp j) x) = coordPartial i (fun y ↦ (u y).ofLp j) x := by
    simp [Matrix.one_apply]
  have h2 : (∑ k : Fin n, (1 : Matrix (Fin n) (Fin n) ℝ) j k *
      coordPartial k (fun y ↦ (u y).ofLp i) x) = coordPartial j (fun y ↦ (u y).ofLp i) x := by
    simp [Matrix.one_apply]
  rw [h1, h2, add_comm]

@[simp]
theorem matStress_one {n : ℕ} (p : EuclideanSpace ℝ (Fin n) → ℝ)
    (u : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) :
    matStress (fun _ ↦ 1) p u x = newtonianStress p u x := by
  simp [matStress, newtonianStress]

/-- Every `unitUpperNormal gradEta` has unit Euclidean norm (`‖ν‖ = 1`). -/
@[simp]
theorem norm_unitUpperNormal {d : ℕ} (gradEta : EuclideanSpace ℝ (Fin d)) :
    ‖unitUpperNormal gradEta‖ = 1 := by
  have hnorm_sq : ‖nonUnitNormal gradEta‖ ^ 2 = 1 + ‖gradEta‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_castSucc]
    simp [nonUnitNormal, add_comm]
  have hpos : 0 < Real.sqrt (1 + ‖gradEta‖ ^ 2) :=
    Real.sqrt_pos.mpr (by positivity)
  have hnorm : ‖nonUnitNormal gradEta‖ = Real.sqrt (1 + ‖gradEta‖ ^ 2) := by
    rw [← Real.sqrt_sq (norm_nonneg _), hnorm_sq]
  rw [unitUpperNormal, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hpos, hnorm,
    inv_mul_cancel₀ hpos.ne']

/-- Dot product identity `(w', w_n) · (-∇'η, 1) = w_n - w' · ∇'η` encoding the kinematic
transport boundary condition. -/
theorem inner_nonUnitNormal_Horizontal {d : ℕ} (gradEta wHoriz : EuclideanSpace ℝ (Fin d))
    (wVert : ℝ) :
    inner ℝ (WithLp.toLp 2 (Fin.lastCases wVert fun i ↦ wHoriz.ofLp i))
      (nonUnitNormal gradEta) = wVert - inner ℝ wHoriz gradEta := by
  rw [PiLp.inner_apply, PiLp.inner_apply, Fin.sum_univ_castSucc]
  simp only [RCLike.inner_apply, conj_trivial, nonUnitNormal, Fin.lastCases_castSucc,
    Fin.lastCases_last, one_mul, neg_mul, Finset.sum_neg_distrib]
  ring

private theorem coordPartial_add {n : ℕ} {f g : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hf : DifferentiableAt ℝ f x)
    (hg : DifferentiableAt ℝ g x) (k : Fin n) :
    coordPartial k (fun y ↦ f y + g y) x = coordPartial k f x + coordPartial k g x := by
  change fderiv ℝ (f + g) x (EuclideanSpace.single k 1) = _
  rw [fderiv_add hf hg]
  rfl

private theorem coordPartial_sub {n : ℕ} {f g : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hf : DifferentiableAt ℝ f x)
    (hg : DifferentiableAt ℝ g x) (k : Fin n) :
    coordPartial k (fun y ↦ f y - g y) x = coordPartial k f x - coordPartial k g x := by
  change fderiv ℝ (f - g) x (EuclideanSpace.single k 1) = _
  rw [fderiv_sub hf hg]
  rfl

private theorem coordPartial_sum {n : ℕ} {ι : Type*} (s : Finset ι)
    {f : ι → EuclideanSpace ℝ (Fin n) → ℝ} {x : EuclideanSpace ℝ (Fin n)}
    (hf : ∀ a ∈ s, DifferentiableAt ℝ (f a) x) (k : Fin n) :
    coordPartial k (fun y ↦ ∑ a ∈ s, f a y) x = ∑ a ∈ s, coordPartial k (f a) x := by
  dsimp [coordPartial]
  rw [fderiv_fun_sum hf, sum_apply]

private theorem coordPartial_comm {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : ContDiff ℝ 2 f) (i j : Fin n) (x : EuclideanSpace ℝ (Fin n)) :
    coordPartial j (coordPartial i f) x = coordPartial i (coordPartial j f) x := by
  have hfun : ∀ k : Fin n, coordPartial k f =
      (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single k (1 : ℝ))) ∘ fderiv ℝ f :=
    fun _ ↦ rfl
  have hf1 : ContDiff ℝ 1 (fderiv ℝ f) :=
    ((contDiff_succ_iff_fderiv (n := (1 : ℕ))).mp hf).2.2
  have hd : DifferentiableAt ℝ (fderiv ℝ f) x :=
    (((contDiff_succ_iff_fderiv (n := (0 : ℕ))).mp hf1).1) x
  rw [coordPartial, coordPartial, hfun i, hfun j,
    fderiv_comp x (ContinuousLinearMap.differentiableAt _) hd,
    fderiv_comp x (ContinuousLinearMap.differentiableAt _) hd]
  simp only [ContinuousLinearMap.fderiv, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.apply_apply]
  exact (hf.contDiffAt.isSymmSndFDerivAt (by norm_num)).eq
    (EuclideanSpace.single j 1) (EuclideanSpace.single i 1)

/-- Exact identity `div S(p, u) = ∇p - Δu - ∇(div u)` for `C¹` pressure `p` and `C²` velocity
`u`. -/
theorem tensorDiv_newtonianStress {n : ℕ} {p : EuclideanSpace ℝ (Fin n) → ℝ}
    {u : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hp : Differentiable ℝ p) (hu : ContDiff ℝ 2 u) (x : EuclideanSpace ℝ (Fin n)) :
    tensorDiv (newtonianStress p u) x =
      euclidGrad p x - euclidVecLaplacian u x - euclidGrad (euclidDiv u) x := by
  have hu_comp : ∀ k : Fin n, ContDiff ℝ 2 (fun y : EuclideanSpace ℝ (Fin n) ↦ (u y).ofLp k) := by
    intro k
    exact (EuclideanSpace.proj k : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ).contDiff.comp hu
  have hu_part_diff : ∀ k m : Fin n,
      DifferentiableAt ℝ (coordPartial k (fun y ↦ (u y).ofLp m)) x := by
    intro k m
    have hcd : ContDiff ℝ 1 (fderiv ℝ (fun y ↦ (u y).ofLp m)) :=
      ((contDiff_succ_iff_fderiv (n := (1 : ℕ))).mp (hu_comp m)).2.2
    have hcd_app : ContDiff ℝ 1 (coordPartial k (fun y ↦ (u y).ofLp m)) := by
      change ContDiff ℝ 1
        ((ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single k 1)) ∘
          fderiv ℝ (fun y ↦ (u y).ofLp m))
      exact (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single k 1)).contDiff.comp hcd
    exact (((contDiff_succ_iff_fderiv (n := (0 : ℕ))).mp hcd_app).1) x
  ext i
  simp only [tensorDiv, euclidGrad, euclidVecLaplacian, PiLp.sub_apply]
  have hterm : ∀ j : Fin n,
      coordPartial j (fun y ↦ newtonianStress p u y i j) x =
        (if i = j then coordPartial j p x else 0) -
          coordPartial j (coordPartial j (fun y ↦ (u y).ofLp i)) x -
          coordPartial j (coordPartial i (fun y ↦ (u y).ofLp j)) x := by
    intro j
    have hfirst : DifferentiableAt ℝ (fun y ↦ if i = j then p y else 0) x := by
      by_cases hij : i = j
      · simp [hij, hp x]
      · simp [hij]
    have hsecond : DifferentiableAt ℝ
        (fun y ↦ coordPartial j (fun z ↦ (u z).ofLp i) y +
          coordPartial i (fun z ↦ (u z).ofLp j) y) x :=
      (hu_part_diff j i).add (hu_part_diff i j)
    have hnewton : (fun y ↦ newtonianStress p u y i j) =
        fun y ↦ (if i = j then p y else 0) -
          (coordPartial j (fun z ↦ (u z).ofLp i) y +
            coordPartial i (fun z ↦ (u z).ofLp j) y) := by
      funext y
      by_cases hij : i = j
      · subst hij; simp [newtonianStress, symGrad]
      · simp [newtonianStress, symGrad, hij]
    rw [hnewton, coordPartial_sub hfirst hsecond j,
      coordPartial_add (hu_part_diff j i) (hu_part_diff i j) j]
    have hp_ij : coordPartial j (fun y ↦ if i = j then p y else 0) x =
        if i = j then coordPartial j p x else 0 := by
      by_cases hij : i = j
      · subst hij; simp
      · simp [hij, coordPartial]
    rw [hp_ij]
    ring
  simp_rw [hterm, Finset.sum_sub_distrib]
  have hsum_p : (∑ j : Fin n, if i = j then coordPartial j p x else 0) = coordPartial i p x := by
    simp
  have hsum_div : coordPartial i (euclidDiv u) x =
      ∑ j : Fin n, coordPartial j (coordPartial i (fun y ↦ (u y).ofLp j)) x := by
    unfold euclidDiv
    rw [coordPartial_sum Finset.univ (fun j _ ↦ hu_part_diff j j) i]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    exact (coordPartial_comm (hu_comp j) i j x).symm
  rw [hsum_p, hsum_div]

/-- When `div u = 0` identically, `div S(p, u) = ∇p - Δu`. -/
theorem tensorDiv_newtonianStress_of_div_eq_zero {n : ℕ}
    {p : EuclideanSpace ℝ (Fin n) → ℝ}
    {u : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hp : Differentiable ℝ p) (hu : ContDiff ℝ 2 u)
    (hdiv : ∀ y, euclidDiv u y = 0) (x : EuclideanSpace ℝ (Fin n)) :
    tensorDiv (newtonianStress p u) x = euclidGrad p x - euclidVecLaplacian u x := by
  rw [tensorDiv_newtonianStress hp hu x]
  have hgrad0 : euclidGrad (euclidDiv u) x = 0 := by
    have hzero : euclidDiv u = fun _ ↦ (0 : ℝ) := funext hdiv
    ext i
    simp [euclidGrad, coordPartial, hzero]
  rw [hgrad0, sub_zero]

end StripFlattening
