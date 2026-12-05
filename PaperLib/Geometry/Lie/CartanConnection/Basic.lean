module

public import TauCeti.Geometry.Manifold.DifferentialForm.Integration.TopForm
public import TauCeti.Geometry.Manifold.DifferentialForm.Regularity
public import TauCeti.Geometry.Manifold.DifferentialForm.Wedge.Smooth.Basic

import TauCeti.Geometry.Manifold.DifferentialForm.Integration.BoundarylessStokes
import TauCeti.Geometry.Manifold.DifferentialForm.Wedge.Leibniz
import TauCeti.Geometry.Manifold.DifferentialForm.Wedge.Smooth.Assoc

/-!
# Matrix-Valued Differential Forms, Skew-Symmetric Connections, and Exterior Covariant Calculus

On a smooth manifold `M` modeled on a real normed space `E` via a model with corners `I`, this
module develops matrix- and vector-valued exterior algebra over `TauCeti.SmoothForm I M ℝ k`,
skew-symmetric (`𝔰𝔬(ι)`-valued) connection and curvature forms with explicit two-dimensional scalar
and three-dimensional axial-vector identifications, the exterior covariant derivatives `D_ω`,
`D*_ω`, and `D^End_ω`, graded pairing Leibniz rules, and covariant Stokes integration by parts:

1. **Degree-clean `SmoothForm` wedge helpers and matrix/vector/pairing wedges**:
   degree-transported graded commutativity (`wedge_comm_cast`) and associativity
   (`wedge_assoc_cast`), matrix wedge `matWedge` (`∧ₘ`), matrix-vector wedge `matVecWedge` (`∧ᵥ`),
   vector-matrix wedge `vecMatWedge` (`ᵥ∧`), inner-pairing wedge `pairWedge`, and matrix-trace
   wedge `traceWedge`, together with bilinearity, associativity, and graded commutativity laws over
   any `C¹` manifold without finite-dimensionality assumptions.
2. **Skew-symmetric (`𝔰𝔬(ι)`-valued) differential forms**:
   the predicate `IsSkewForm` and submodule `skewFormSubmodule I M ι k`, the two-dimensional scalar
   linear equivalence `finTwoSkewFormEquiv` (`ω ↦ ![![0, ω], ![-ω, 0]]`), and the three-dimensional
   right-handed axial-vector linear equivalence `finThreeAxialFormEquiv`
   (`A 1 2 = v 0, A 2 0 = v 1, A 0 1 = v 2`).
3. **Exterior covariant derivatives `D_ω`, `D*_ω`, `D^End_ω`**:
   `extCovDeriv`, `dualExtCovDeriv`, and `endExtCovDeriv` over any `C²` manifold, linearity,
   cast-free evaluation formulas in degrees `0`, `1`, and `2`, agreement `dualExtCovDeriv =
   extCovDeriv` for skew-symmetric `ω`, and preservation of skew-symmetry by `endExtCovDeriv`.
4. **Graded pairing Leibniz rules and covariant Stokes integration by parts**:
   `mextDerivₗ_pairWedge` and `mextDerivₗ_traceWedge` (with cast-free low-degree specializations),
   topological support bounds, and oriented manifold integration by parts
   `integralTopForm_pairWedge_extCovDeriv` and `integralTopForm_traceWedge_endExtCovDeriv`.

## Main declarations

- `PaperLib.CartanConnection.wedge_comm_cast`, `PaperLib.CartanConnection.wedge_assoc_cast`,
  `PaperLib.CartanConnection.matWedge`, `PaperLib.CartanConnection.matVecWedge`,
  `PaperLib.CartanConnection.vecMatWedge`, `PaperLib.CartanConnection.pairWedge`,
  `PaperLib.CartanConnection.traceWedge`.
- `PaperLib.CartanConnection.matWedge_assoc`, `PaperLib.CartanConnection.matWedge_matVecWedge`,
  `PaperLib.CartanConnection.vecMatWedge_matWedge`,
  `PaperLib.CartanConnection.pairWedge_matVecWedge_eq_vecMatWedge`,
  `PaperLib.CartanConnection.traceWedge_matWedge_left`,
  `PaperLib.CartanConnection.traceWedge_matWedge_right`,
  `PaperLib.CartanConnection.pairWedge_comm`, `PaperLib.CartanConnection.traceWedge_comm`.
- `PaperLib.CartanConnection.IsSkewForm`, `PaperLib.CartanConnection.skewFormSubmodule`,
  `PaperLib.CartanConnection.finTwoSkewFormEquiv`,
  `PaperLib.CartanConnection.finThreeAxialFormEquiv`.
- `PaperLib.CartanConnection.extCovDeriv`, `PaperLib.CartanConnection.dualExtCovDeriv`,
  `PaperLib.CartanConnection.endExtCovDeriv`,
  `PaperLib.CartanConnection.IsSkewForm.endExtCovDeriv`,
  `PaperLib.CartanConnection.dualExtCovDeriv_eq_extCovDeriv_of_isSkewForm`.
- `PaperLib.CartanConnection.mextDerivₗ_pairWedge`,
  `PaperLib.CartanConnection.mextDerivₗ_traceWedge`,
  `PaperLib.CartanConnection.integralTopForm_pairWedge_extCovDeriv`,
  `PaperLib.CartanConnection.integralTopForm_traceWedge_endExtCovDeriv`.

## References

- R. W. Sharpe, *Differential Geometry: Cartan's Generalization of Klein's Erlangen Program*,
  Springer-Verlag, New York (2000).
- A. Čap and J. Slovák, *Parabolic Geometries I*, American Mathematical Society (2009),
  doi:10.1090/surv/154.
- S. Kobayashi, *Transformation Groups in Differential Geometry*, Springer-Verlag, Berlin (1972),
  doi:10.1007/978-3-642-61981-6.
- J. M. Lee, *Introduction to Smooth Manifolds*, 2nd ed., Springer-Verlag, New York (2012),
  doi:10.1007/978-1-4419-9982-5.
-/

public section

open Set TauCeti
open scoped Manifold Matrix

namespace PaperLib.CartanConnection

/-! ### Degree-clean `SmoothForm` wedge helpers -/

section WedgeHelpers
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]

private lemma cast_self_eq {n : ℕ} (h : n = n) (φ : SmoothForm I M ℝ n) :
    LinearEquiv.cast (R := ℝ) (M := fun q : ℕ ↦ SmoothForm I M ℝ q) h φ = φ := by
  have hr : h = rfl := Subsingleton.elim h rfl
  rw [hr]; rfl

/-- Transporting the left factor of `SmoothForm.wedge` across a degree equality. -/
theorem wedge_cast_left {k k' l : ℕ} (hk : k = k') (hkl : k + l = k' + l)
    (φ : SmoothForm I M ℝ k) (ψ : SmoothForm I M ℝ l) :
    SmoothForm.wedge
        (LinearEquiv.cast (R := ℝ) (M := fun q : ℕ ↦ SmoothForm I M ℝ q) hk φ) ψ =
      LinearEquiv.cast (R := ℝ) (M := fun q : ℕ ↦ SmoothForm I M ℝ q) hkl
        (SmoothForm.wedge φ ψ) := by
  subst hk; exact (cast_self_eq hkl _).symm

/-- Transporting the right factor of `SmoothForm.wedge` across a degree equality. -/
theorem wedge_cast_right {k l l' : ℕ} (hl : l = l') (hkl : k + l = k + l')
    (φ : SmoothForm I M ℝ k) (ψ : SmoothForm I M ℝ l) :
    SmoothForm.wedge φ
        (LinearEquiv.cast (R := ℝ) (M := fun q : ℕ ↦ SmoothForm I M ℝ q) hl ψ) =
      LinearEquiv.cast (R := ℝ) (M := fun q : ℕ ↦ SmoothForm I M ℝ q) hkl
        (SmoothForm.wedge φ ψ) := by
  subst hl; exact (cast_self_eq hkl _).symm

/-- Graded commutativity of the real smooth-form wedge bundled in `SmoothForm I M ℝ (k + l)`. -/
theorem wedge_comm_cast {k l : ℕ} (φ : SmoothForm I M ℝ k) (ψ : SmoothForm I M ℝ l) :
    SmoothForm.wedge φ ψ =
      (-1 : ℝ) ^ (k * l) •
        LinearEquiv.cast (R := ℝ) (M := fun q : ℕ ↦ SmoothForm I M ℝ q) (Nat.add_comm l k)
          (SmoothForm.wedge ψ φ) := by
  apply SmoothBundleForm.ext; intro x v
  rw [SmoothForm.wedge_comm φ ψ x v, Submodule.coe_smul, Pi.smul_apply,
    ContinuousAlternatingMap.smul_apply, SmoothForm.cast_apply]

/-- Smooth real-valued one-forms anticommute under the wedge product. -/
theorem wedge_one_comm (φ ψ : SmoothForm I M ℝ 1) :
    SmoothForm.wedge φ ψ = -SmoothForm.wedge ψ φ := by
  rw [wedge_comm_cast φ ψ, cast_self_eq]; simp

/-- The wedge square of any smooth real-valued one-form vanishes. -/
@[simp, grind =] theorem wedge_one_self (φ : SmoothForm I M ℝ 1) : SmoothForm.wedge φ φ = 0 := by
  have h2 : (2 : ℝ) • SmoothForm.wedge φ φ = 0 := by
    rw [two_smul, ← neg_eq_iff_add_eq_zero]; exact (wedge_one_comm φ φ).symm
  exact (smul_eq_zero.mp h2).resolve_left two_ne_zero

/-- Associativity of the real smooth-form wedge bundled in `SmoothForm I M ℝ (k + l + m)`. -/
theorem wedge_assoc_cast {k l m : ℕ} (φ : SmoothForm I M ℝ k) (ψ : SmoothForm I M ℝ l)
    (χ : SmoothForm I M ℝ m) :
    SmoothForm.wedge (SmoothForm.wedge φ ψ) χ =
      LinearEquiv.cast (R := ℝ) (M := fun q : ℕ ↦ SmoothForm I M ℝ q)
        (Nat.add_assoc k l m).symm (SmoothForm.wedge φ (SmoothForm.wedge ψ χ)) := by
  apply SmoothBundleForm.ext; intro x v
  rw [SmoothForm.wedge_assoc_apply φ ψ χ x v, SmoothForm.cast_apply]

/-- Cast-free associativity of the wedge product of three smooth real-valued one-forms. -/
theorem wedge_assoc_one (φ ψ χ : SmoothForm I M ℝ 1) :
    SmoothForm.wedge (SmoothForm.wedge φ ψ) χ = SmoothForm.wedge φ (SmoothForm.wedge ψ χ) := by
  rw [wedge_assoc_cast φ ψ χ, cast_self_eq]

end WedgeHelpers

/-! ### Matrix, vector, pairing, and trace wedges -/

section MatrixVectorWedge
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  {ι κ ν ρ : Type*} {k l m : ℕ}

/-- Matrix-matrix wedge product `(A ∧ₘ B) i j = ∑ r, A i r ∧ B r j` of smooth form matrices. -/
noncomputable def matWedge [Fintype κ] (A : Matrix ι κ (SmoothForm I M ℝ k))
    (B : Matrix κ ν (SmoothForm I M ℝ l)) : Matrix ι ν (SmoothForm I M ℝ (k + l)) :=
  Matrix.of fun i j ↦ ∑ r, SmoothForm.wedge (A i r) (B r j)

/-- Scoped notation `A ∧ₘ B` for `matWedge A B`. -/
scoped infixl:70 " ∧ₘ " => matWedge

/-- Defining equation for `matWedge`. -/
theorem matWedge_def [Fintype κ] (A : Matrix ι κ (SmoothForm I M ℝ k))
    (B : Matrix κ ν (SmoothForm I M ℝ l)) :
    matWedge A B = Matrix.of fun i j ↦ ∑ r, SmoothForm.wedge (A i r) (B r j) := by rfl

@[simp, grind =] theorem matWedge_apply [Fintype κ] (A : Matrix ι κ (SmoothForm I M ℝ k))
    (B : Matrix κ ν (SmoothForm I M ℝ l)) (i : ι) (j : ν) :
    matWedge A B i j = ∑ r, SmoothForm.wedge (A i r) (B r j) := by rfl

@[simp, grind =] theorem matWedge_zero_left [Fintype κ] (B : Matrix κ ν (SmoothForm I M ℝ l)) :
    matWedge (0 : Matrix ι κ (SmoothForm I M ℝ k)) B = 0 := Matrix.ext fun _ _ ↦ by simp

@[simp, grind =] theorem matWedge_zero_right [Fintype κ] (A : Matrix ι κ (SmoothForm I M ℝ k)) :
    matWedge A (0 : Matrix κ ν (SmoothForm I M ℝ l)) = 0 := Matrix.ext fun _ _ ↦ by simp

@[simp, grind =] theorem matWedge_add_left [Fintype κ] (A₁ A₂ : Matrix ι κ (SmoothForm I M ℝ k))
    (B : Matrix κ ν (SmoothForm I M ℝ l)) :
    matWedge (A₁ + A₂) B = matWedge A₁ B + matWedge A₂ B :=
  Matrix.ext fun _ _ ↦ by simp [Finset.sum_add_distrib]

@[simp, grind =] theorem matWedge_add_right [Fintype κ] (A : Matrix ι κ (SmoothForm I M ℝ k))
    (B₁ B₂ : Matrix κ ν (SmoothForm I M ℝ l)) :
    matWedge A (B₁ + B₂) = matWedge A B₁ + matWedge A B₂ :=
  Matrix.ext fun _ _ ↦ by simp [Finset.sum_add_distrib]

@[simp, grind =] theorem matWedge_neg_left [Fintype κ] (A : Matrix ι κ (SmoothForm I M ℝ k))
    (B : Matrix κ ν (SmoothForm I M ℝ l)) : matWedge (-A) B = -matWedge A B :=
  Matrix.ext fun _ _ ↦ by simp

@[simp, grind =] theorem matWedge_neg_right [Fintype κ] (A : Matrix ι κ (SmoothForm I M ℝ k))
    (B : Matrix κ ν (SmoothForm I M ℝ l)) : matWedge A (-B) = -matWedge A B :=
  Matrix.ext fun _ _ ↦ by simp

@[simp, grind =] theorem matWedge_sub_left [Fintype κ] (A₁ A₂ : Matrix ι κ (SmoothForm I M ℝ k))
    (B : Matrix κ ν (SmoothForm I M ℝ l)) :
    matWedge (A₁ - A₂) B = matWedge A₁ B - matWedge A₂ B := by
  rw [sub_eq_add_neg, matWedge_add_left, matWedge_neg_left, sub_eq_add_neg]

@[simp, grind =] theorem matWedge_sub_right [Fintype κ] (A : Matrix ι κ (SmoothForm I M ℝ k))
    (B₁ B₂ : Matrix κ ν (SmoothForm I M ℝ l)) :
    matWedge A (B₁ - B₂) = matWedge A B₁ - matWedge A B₂ := by
  rw [sub_eq_add_neg, matWedge_add_right, matWedge_neg_right, sub_eq_add_neg]

@[simp, grind =] theorem matWedge_smul_left [Fintype κ] (c : ℝ)
    (A : Matrix ι κ (SmoothForm I M ℝ k)) (B : Matrix κ ν (SmoothForm I M ℝ l)) :
    matWedge (c • A) B = c • matWedge A B := Matrix.ext fun _ _ ↦ by simp [Finset.smul_sum]

@[simp, grind =] theorem matWedge_smul_right [Fintype κ] (c : ℝ)
    (A : Matrix ι κ (SmoothForm I M ℝ k)) (B : Matrix κ ν (SmoothForm I M ℝ l)) :
    matWedge A (c • B) = c • matWedge A B := Matrix.ext fun _ _ ↦ by simp [Finset.smul_sum]

/-- Matrix-vector wedge product `(A ∧ᵥ α) i = ∑ r, A i r ∧ α r`. -/
noncomputable def matVecWedge [Fintype κ] (A : Matrix ι κ (SmoothForm I M ℝ k))
    (α : κ → SmoothForm I M ℝ l) : ι → SmoothForm I M ℝ (k + l) :=
  fun i ↦ ∑ r, SmoothForm.wedge (A i r) (α r)

/-- Scoped notation `A ∧ᵥ α` for `matVecWedge A α`. -/
scoped infixr:68 " ∧ᵥ " => matVecWedge

/-- Defining equation for `matVecWedge`. -/
theorem matVecWedge_def [Fintype κ] (A : Matrix ι κ (SmoothForm I M ℝ k))
    (α : κ → SmoothForm I M ℝ l) :
    matVecWedge A α = fun i ↦ ∑ r, SmoothForm.wedge (A i r) (α r) := by rfl

@[simp, grind =] theorem matVecWedge_apply [Fintype κ] (A : Matrix ι κ (SmoothForm I M ℝ k))
    (α : κ → SmoothForm I M ℝ l) (i : ι) :
    matVecWedge A α i = ∑ r, SmoothForm.wedge (A i r) (α r) := by rfl

@[simp, grind =] theorem matVecWedge_zero_left [Fintype κ] (α : κ → SmoothForm I M ℝ l) :
    matVecWedge (0 : Matrix ι κ (SmoothForm I M ℝ k)) α = 0 := funext fun _ ↦ by simp

@[simp, grind =] theorem matVecWedge_zero_right [Fintype κ] (A : Matrix ι κ (SmoothForm I M ℝ k)) :
    matVecWedge A (0 : κ → SmoothForm I M ℝ l) = 0 := funext fun _ ↦ by simp

@[simp, grind =] theorem matVecWedge_add_left [Fintype κ] (A₁ A₂ : Matrix ι κ (SmoothForm I M ℝ k))
    (α : κ → SmoothForm I M ℝ l) :
    matVecWedge (A₁ + A₂) α = matVecWedge A₁ α + matVecWedge A₂ α :=
  funext fun _ ↦ by simp [Finset.sum_add_distrib]

@[simp, grind =] theorem matVecWedge_add_right [Fintype κ] (A : Matrix ι κ (SmoothForm I M ℝ k))
    (α₁ α₂ : κ → SmoothForm I M ℝ l) :
    matVecWedge A (α₁ + α₂) = matVecWedge A α₁ + matVecWedge A α₂ :=
  funext fun _ ↦ by simp [Finset.sum_add_distrib]

@[simp, grind =] theorem matVecWedge_neg_left [Fintype κ] (A : Matrix ι κ (SmoothForm I M ℝ k))
    (α : κ → SmoothForm I M ℝ l) : matVecWedge (-A) α = -matVecWedge A α := funext fun _ ↦ by simp

@[simp, grind =] theorem matVecWedge_neg_right [Fintype κ] (A : Matrix ι κ (SmoothForm I M ℝ k))
    (α : κ → SmoothForm I M ℝ l) : matVecWedge A (-α) = -matVecWedge A α := funext fun _ ↦ by simp

@[simp, grind =] theorem matVecWedge_sub_left [Fintype κ] (A₁ A₂ : Matrix ι κ (SmoothForm I M ℝ k))
    (α : κ → SmoothForm I M ℝ l) :
    matVecWedge (A₁ - A₂) α = matVecWedge A₁ α - matVecWedge A₂ α := by
  rw [sub_eq_add_neg, matVecWedge_add_left, matVecWedge_neg_left, sub_eq_add_neg]

@[simp, grind =] theorem matVecWedge_sub_right [Fintype κ] (A : Matrix ι κ (SmoothForm I M ℝ k))
    (α₁ α₂ : κ → SmoothForm I M ℝ l) :
    matVecWedge A (α₁ - α₂) = matVecWedge A α₁ - matVecWedge A α₂ := by
  rw [sub_eq_add_neg, matVecWedge_add_right, matVecWedge_neg_right, sub_eq_add_neg]

@[simp, grind =] theorem matVecWedge_smul_left [Fintype κ] (c : ℝ)
    (A : Matrix ι κ (SmoothForm I M ℝ k)) (α : κ → SmoothForm I M ℝ l) :
    matVecWedge (c • A) α = c • matVecWedge A α := funext fun _ ↦ by simp [Finset.smul_sum]

@[simp, grind =] theorem matVecWedge_smul_right [Fintype κ] (c : ℝ)
    (A : Matrix ι κ (SmoothForm I M ℝ k)) (α : κ → SmoothForm I M ℝ l) :
    matVecWedge A (c • α) = c • matVecWedge A α := funext fun _ ↦ by simp [Finset.smul_sum]

/-- Vector-matrix wedge product `(β ᵥ∧ A) i = ∑ r, β r ∧ A r i`. -/
noncomputable def vecMatWedge [Fintype κ] (β : κ → SmoothForm I M ℝ k)
    (A : Matrix κ ι (SmoothForm I M ℝ l)) : ι → SmoothForm I M ℝ (k + l) :=
  fun i ↦ ∑ r, SmoothForm.wedge (β r) (A r i)

/-- Scoped notation `β ᵥ∧ A` for `vecMatWedge β A`. -/
scoped infixl:68 " ᵥ∧ " => vecMatWedge

/-- Defining equation for `vecMatWedge`. -/
theorem vecMatWedge_def [Fintype κ] (β : κ → SmoothForm I M ℝ k)
    (A : Matrix κ ι (SmoothForm I M ℝ l)) :
    vecMatWedge β A = fun i ↦ ∑ r, SmoothForm.wedge (β r) (A r i) := by rfl

@[simp, grind =] theorem vecMatWedge_apply [Fintype κ] (β : κ → SmoothForm I M ℝ k)
    (A : Matrix κ ι (SmoothForm I M ℝ l)) (i : ι) :
    vecMatWedge β A i = ∑ r, SmoothForm.wedge (β r) (A r i) := by rfl

@[simp, grind =] theorem vecMatWedge_zero_left [Fintype κ] (A : Matrix κ ι (SmoothForm I M ℝ l)) :
    vecMatWedge (0 : κ → SmoothForm I M ℝ k) A = 0 := funext fun _ ↦ by simp

@[simp, grind =] theorem vecMatWedge_zero_right [Fintype κ] (β : κ → SmoothForm I M ℝ k) :
    vecMatWedge β (0 : Matrix κ ι (SmoothForm I M ℝ l)) = 0 := funext fun _ ↦ by simp

@[simp, grind =] theorem vecMatWedge_add_left [Fintype κ] (β₁ β₂ : κ → SmoothForm I M ℝ k)
    (A : Matrix κ ι (SmoothForm I M ℝ l)) :
    vecMatWedge (β₁ + β₂) A = vecMatWedge β₁ A + vecMatWedge β₂ A :=
  funext fun _ ↦ by simp [Finset.sum_add_distrib]

@[simp, grind =] theorem vecMatWedge_add_right [Fintype κ] (β : κ → SmoothForm I M ℝ k)
    (A₁ A₂ : Matrix κ ι (SmoothForm I M ℝ l)) :
    vecMatWedge β (A₁ + A₂) = vecMatWedge β A₁ + vecMatWedge β A₂ :=
  funext fun _ ↦ by simp [Finset.sum_add_distrib]

@[simp, grind =] theorem vecMatWedge_neg_left [Fintype κ] (β : κ → SmoothForm I M ℝ k)
    (A : Matrix κ ι (SmoothForm I M ℝ l)) : vecMatWedge (-β) A = -vecMatWedge β A :=
  funext fun _ ↦ by simp

@[simp, grind =] theorem vecMatWedge_neg_right [Fintype κ] (β : κ → SmoothForm I M ℝ k)
    (A : Matrix κ ι (SmoothForm I M ℝ l)) : vecMatWedge β (-A) = -vecMatWedge β A :=
  funext fun _ ↦ by simp

@[simp, grind =] theorem vecMatWedge_sub_left [Fintype κ] (β₁ β₂ : κ → SmoothForm I M ℝ k)
    (A : Matrix κ ι (SmoothForm I M ℝ l)) :
    vecMatWedge (β₁ - β₂) A = vecMatWedge β₁ A - vecMatWedge β₂ A := by
  rw [sub_eq_add_neg, vecMatWedge_add_left, vecMatWedge_neg_left, sub_eq_add_neg]

@[simp, grind =] theorem vecMatWedge_sub_right [Fintype κ] (β : κ → SmoothForm I M ℝ k)
    (A₁ A₂ : Matrix κ ι (SmoothForm I M ℝ l)) :
    vecMatWedge β (A₁ - A₂) = vecMatWedge β A₁ - vecMatWedge β A₂ := by
  rw [sub_eq_add_neg, vecMatWedge_add_right, vecMatWedge_neg_right, sub_eq_add_neg]

@[simp, grind =] theorem vecMatWedge_smul_left [Fintype κ] (c : ℝ) (β : κ → SmoothForm I M ℝ k)
    (A : Matrix κ ι (SmoothForm I M ℝ l)) : vecMatWedge (c • β) A = c • vecMatWedge β A :=
  funext fun _ ↦ by simp [Finset.smul_sum]

@[simp, grind =] theorem vecMatWedge_smul_right [Fintype κ] (c : ℝ) (β : κ → SmoothForm I M ℝ k)
    (A : Matrix κ ι (SmoothForm I M ℝ l)) : vecMatWedge β (c • A) = c • vecMatWedge β A :=
  funext fun _ ↦ by simp [Finset.smul_sum]

/-- Inner-pairing wedge product `∑ i, β i ∧ α i` of two `ι`-tuples of smooth forms. -/
noncomputable def pairWedge [Fintype ι] (β : ι → SmoothForm I M ℝ k)
    (α : ι → SmoothForm I M ℝ l) : SmoothForm I M ℝ (k + l) :=
  ∑ i, SmoothForm.wedge (β i) (α i)

/-- Defining equation for `pairWedge`. -/
theorem pairWedge_def [Fintype ι] (β : ι → SmoothForm I M ℝ k) (α : ι → SmoothForm I M ℝ l) :
    pairWedge β α = ∑ i, SmoothForm.wedge (β i) (α i) := by rfl

private lemma sum_smoothForm_apply {γ : Type*} {n : ℕ} (s : Finset γ)
    (φ : γ → SmoothForm I M ℝ n) (x : M) (v : Fin n → TangentSpace I x) :
    (∑ c ∈ s, φ c).1 x v = ∑ c ∈ s, (φ c).1 x v := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | @insert a t ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, SmoothForm.add_toRoughForm, Pi.add_apply,
      ContinuousAlternatingMap.add_apply, ih]

@[simp, grind =] theorem pairWedge_apply [Fintype ι] (β : ι → SmoothForm I M ℝ k)
    (α : ι → SmoothForm I M ℝ l) (x : M) (v : Fin (k + l) → TangentSpace I x) :
    (pairWedge β α).1 x v = ∑ i, (SmoothForm.wedge (β i) (α i)).1 x v :=
  sum_smoothForm_apply Finset.univ (fun i ↦ SmoothForm.wedge (β i) (α i)) x v

@[simp, grind =] theorem pairWedge_zero_left [Fintype ι] (α : ι → SmoothForm I M ℝ l) :
    pairWedge (0 : ι → SmoothForm I M ℝ k) α = 0 := by simp [pairWedge_def]

@[simp, grind =] theorem pairWedge_zero_right [Fintype ι] (β : ι → SmoothForm I M ℝ k) :
    pairWedge β (0 : ι → SmoothForm I M ℝ l) = 0 := by simp [pairWedge_def]

@[simp, grind =] theorem pairWedge_add_left [Fintype ι] (β₁ β₂ : ι → SmoothForm I M ℝ k)
    (α : ι → SmoothForm I M ℝ l) : pairWedge (β₁ + β₂) α = pairWedge β₁ α + pairWedge β₂ α := by
  simp [pairWedge_def, Finset.sum_add_distrib]

@[simp, grind =] theorem pairWedge_add_right [Fintype ι] (β : ι → SmoothForm I M ℝ k)
    (α₁ α₂ : ι → SmoothForm I M ℝ l) : pairWedge β (α₁ + α₂) = pairWedge β α₁ + pairWedge β α₂ := by
  simp [pairWedge_def, Finset.sum_add_distrib]

@[simp, grind =] theorem pairWedge_neg_left [Fintype ι] (β : ι → SmoothForm I M ℝ k)
    (α : ι → SmoothForm I M ℝ l) : pairWedge (-β) α = -pairWedge β α := by simp [pairWedge_def]

@[simp, grind =] theorem pairWedge_neg_right [Fintype ι] (β : ι → SmoothForm I M ℝ k)
    (α : ι → SmoothForm I M ℝ l) : pairWedge β (-α) = -pairWedge β α := by simp [pairWedge_def]

@[simp, grind =] theorem pairWedge_sub_left [Fintype ι] (β₁ β₂ : ι → SmoothForm I M ℝ k)
    (α : ι → SmoothForm I M ℝ l) : pairWedge (β₁ - β₂) α = pairWedge β₁ α - pairWedge β₂ α := by
  rw [sub_eq_add_neg, pairWedge_add_left, pairWedge_neg_left, sub_eq_add_neg]

@[simp, grind =] theorem pairWedge_sub_right [Fintype ι] (β : ι → SmoothForm I M ℝ k)
    (α₁ α₂ : ι → SmoothForm I M ℝ l) : pairWedge β (α₁ - α₂) = pairWedge β α₁ - pairWedge β α₂ := by
  rw [sub_eq_add_neg, pairWedge_add_right, pairWedge_neg_right, sub_eq_add_neg]

@[simp, grind =] theorem pairWedge_smul_left [Fintype ι] (c : ℝ) (β : ι → SmoothForm I M ℝ k)
    (α : ι → SmoothForm I M ℝ l) : pairWedge (c • β) α = c • pairWedge β α := by
  simp [pairWedge_def, Finset.smul_sum]

@[simp, grind =] theorem pairWedge_smul_right [Fintype ι] (c : ℝ) (β : ι → SmoothForm I M ℝ k)
    (α : ι → SmoothForm I M ℝ l) : pairWedge β (c • α) = c • pairWedge β α := by
  simp [pairWedge_def, Finset.smul_sum]

/-- Transporting the left tuple in `pairWedge` across a degree equality. -/
theorem pairWedge_cast_left [Fintype ι] {k' : ℕ} (hk : k = k') (hkl : k + l = k' + l)
    (β : ι → SmoothForm I M ℝ k) (α : ι → SmoothForm I M ℝ l) :
    pairWedge
        (fun i ↦ LinearEquiv.cast (R := ℝ) (M := fun q : ℕ ↦ SmoothForm I M ℝ q) hk (β i)) α =
      LinearEquiv.cast (R := ℝ) (M := fun q : ℕ ↦ SmoothForm I M ℝ q) hkl (pairWedge β α) := by
  subst hk; exact (cast_self_eq hkl _).symm

/-- Transporting the right tuple in `pairWedge` across a degree equality. -/
theorem pairWedge_cast_right [Fintype ι] {l' : ℕ} (hl : l = l') (hkl : k + l = k + l')
    (β : ι → SmoothForm I M ℝ k) (α : ι → SmoothForm I M ℝ l) :
    pairWedge β
        (fun i ↦ LinearEquiv.cast (R := ℝ) (M := fun q : ℕ ↦ SmoothForm I M ℝ q) hl (α i)) =
      LinearEquiv.cast (R := ℝ) (M := fun q : ℕ ↦ SmoothForm I M ℝ q) hkl (pairWedge β α) := by
  subst hl; exact (cast_self_eq hkl _).symm

/-- Matrix-trace wedge product `∑ i, ∑ j, B i j ∧ A j i` (`Tr(B ∧ₘ A)`). -/
noncomputable def traceWedge [Fintype ι] [Fintype κ] (B : Matrix ι κ (SmoothForm I M ℝ k))
    (A : Matrix κ ι (SmoothForm I M ℝ l)) : SmoothForm I M ℝ (k + l) :=
  ∑ i, ∑ j, SmoothForm.wedge (B i j) (A j i)

/-- Defining equation for `traceWedge`. -/
theorem traceWedge_def [Fintype ι] [Fintype κ] (B : Matrix ι κ (SmoothForm I M ℝ k))
    (A : Matrix κ ι (SmoothForm I M ℝ l)) :
    traceWedge B A = ∑ i, ∑ j, SmoothForm.wedge (B i j) (A j i) := by rfl

/-- `traceWedge B A` equals the diagonal sum of `matWedge B A`. -/
theorem traceWedge_eq_sum_diag [Fintype ι] [Fintype κ] (B : Matrix ι κ (SmoothForm I M ℝ k))
    (A : Matrix κ ι (SmoothForm I M ℝ l)) : traceWedge B A = ∑ i, matWedge B A i i := by rfl

@[simp, grind =] theorem traceWedge_apply [Fintype ι] [Fintype κ]
    (B : Matrix ι κ (SmoothForm I M ℝ k)) (A : Matrix κ ι (SmoothForm I M ℝ l))
    (x : M) (v : Fin (k + l) → TangentSpace I x) :
    (traceWedge B A).1 x v = ∑ i, ∑ j, (SmoothForm.wedge (B i j) (A j i)).1 x v := by
  rw [traceWedge_def, sum_smoothForm_apply]
  exact Finset.sum_congr rfl fun _ _ ↦ sum_smoothForm_apply Finset.univ _ x v

@[simp, grind =] theorem traceWedge_zero_left [Fintype ι] [Fintype κ]
    (A : Matrix κ ι (SmoothForm I M ℝ l)) :
    traceWedge (0 : Matrix ι κ (SmoothForm I M ℝ k)) A = 0 := by simp [traceWedge_def]

@[simp, grind =] theorem traceWedge_zero_right [Fintype ι] [Fintype κ]
    (B : Matrix ι κ (SmoothForm I M ℝ k)) :
    traceWedge B (0 : Matrix κ ι (SmoothForm I M ℝ l)) = 0 := by simp [traceWedge_def]

@[simp, grind =] theorem traceWedge_add_left [Fintype ι] [Fintype κ]
    (B₁ B₂ : Matrix ι κ (SmoothForm I M ℝ k)) (A : Matrix κ ι (SmoothForm I M ℝ l)) :
    traceWedge (B₁ + B₂) A = traceWedge B₁ A + traceWedge B₂ A := by
  simp [traceWedge_def, Finset.sum_add_distrib]

@[simp, grind =] theorem traceWedge_add_right [Fintype ι] [Fintype κ]
    (B : Matrix ι κ (SmoothForm I M ℝ k)) (A₁ A₂ : Matrix κ ι (SmoothForm I M ℝ l)) :
    traceWedge B (A₁ + A₂) = traceWedge B A₁ + traceWedge B A₂ := by
  simp [traceWedge_def, Finset.sum_add_distrib]

@[simp, grind =] theorem traceWedge_neg_left [Fintype ι] [Fintype κ]
    (B : Matrix ι κ (SmoothForm I M ℝ k)) (A : Matrix κ ι (SmoothForm I M ℝ l)) :
    traceWedge (-B) A = -traceWedge B A := by simp [traceWedge_def]

@[simp, grind =] theorem traceWedge_neg_right [Fintype ι] [Fintype κ]
    (B : Matrix ι κ (SmoothForm I M ℝ k)) (A : Matrix κ ι (SmoothForm I M ℝ l)) :
    traceWedge B (-A) = -traceWedge B A := by simp [traceWedge_def]

@[simp, grind =] theorem traceWedge_sub_left [Fintype ι] [Fintype κ]
    (B₁ B₂ : Matrix ι κ (SmoothForm I M ℝ k)) (A : Matrix κ ι (SmoothForm I M ℝ l)) :
    traceWedge (B₁ - B₂) A = traceWedge B₁ A - traceWedge B₂ A := by
  rw [sub_eq_add_neg, traceWedge_add_left, traceWedge_neg_left, sub_eq_add_neg]

@[simp, grind =] theorem traceWedge_sub_right [Fintype ι] [Fintype κ]
    (B : Matrix ι κ (SmoothForm I M ℝ k)) (A₁ A₂ : Matrix κ ι (SmoothForm I M ℝ l)) :
    traceWedge B (A₁ - A₂) = traceWedge B A₁ - traceWedge B A₂ := by
  rw [sub_eq_add_neg, traceWedge_add_right, traceWedge_neg_right, sub_eq_add_neg]

@[simp, grind =] theorem traceWedge_smul_left [Fintype ι] [Fintype κ] (c : ℝ)
    (B : Matrix ι κ (SmoothForm I M ℝ k)) (A : Matrix κ ι (SmoothForm I M ℝ l)) :
    traceWedge (c • B) A = c • traceWedge B A := by simp [traceWedge_def, Finset.smul_sum]

@[simp, grind =] theorem traceWedge_smul_right [Fintype ι] [Fintype κ] (c : ℝ)
    (B : Matrix ι κ (SmoothForm I M ℝ k)) (A : Matrix κ ι (SmoothForm I M ℝ l)) :
    traceWedge B (c • A) = c • traceWedge B A := by simp [traceWedge_def, Finset.smul_sum]

/-- Transporting the left matrix in `traceWedge` across a degree equality. -/
theorem traceWedge_cast_left [Fintype ι] [Fintype κ] {k' : ℕ} (hk : k = k')
    (hkl : k + l = k' + l) (B : Matrix ι κ (SmoothForm I M ℝ k))
    (A : Matrix κ ι (SmoothForm I M ℝ l)) :
    traceWedge
        (B.map (LinearEquiv.cast (R := ℝ) (M := fun q : ℕ ↦ SmoothForm I M ℝ q) hk)) A =
      LinearEquiv.cast (R := ℝ) (M := fun q : ℕ ↦ SmoothForm I M ℝ q) hkl (traceWedge B A) := by
  subst hk; exact (cast_self_eq hkl _).symm

/-- Transporting the right matrix in `traceWedge` across a degree equality. -/
theorem traceWedge_cast_right [Fintype ι] [Fintype κ] {l' : ℕ} (hl : l = l')
    (hkl : k + l = k + l') (B : Matrix ι κ (SmoothForm I M ℝ k))
    (A : Matrix κ ι (SmoothForm I M ℝ l)) :
    traceWedge B
        (A.map (LinearEquiv.cast (R := ℝ) (M := fun q : ℕ ↦ SmoothForm I M ℝ q) hl)) =
      LinearEquiv.cast (R := ℝ) (M := fun q : ℕ ↦ SmoothForm I M ℝ q) hkl (traceWedge B A) := by
  subst hl; exact (cast_self_eq hkl _).symm

private lemma double_sum_wedge_assoc {α₁ α₂ : Type*} [Fintype α₁] [Fintype α₂]
    (f : α₁ → SmoothForm I M ℝ k) (g : α₁ → α₂ → SmoothForm I M ℝ l)
    (h : α₂ → SmoothForm I M ℝ m) :
    (∑ b : α₂, SmoothForm.wedge (∑ a : α₁, SmoothForm.wedge (f a) (g a b)) (h b)) =
      LinearEquiv.cast (R := ℝ) (M := fun q : ℕ ↦ SmoothForm I M ℝ q) (Nat.add_assoc k l m).symm
        (∑ a : α₁, SmoothForm.wedge (f a) (∑ b : α₂, SmoothForm.wedge (g a b) (h b))) := by
  simp_rw [map_sum, LinearMap.sum_apply, wedge_assoc_cast]; exact Finset.sum_comm

/-- Associativity of `matWedge` transported across `(k + l) + m = k + (l + m)`. -/
theorem matWedge_assoc [Fintype κ] [Fintype ν] (A : Matrix ι κ (SmoothForm I M ℝ k))
    (B : Matrix κ ν (SmoothForm I M ℝ l)) (C : Matrix ν ρ (SmoothForm I M ℝ m)) :
    matWedge (matWedge A B) C =
      (matWedge A (matWedge B C)).map
        (LinearEquiv.cast (R := ℝ) (M := fun q : ℕ ↦ SmoothForm I M ℝ q)
          (Nat.add_assoc k l m).symm) :=
  Matrix.ext fun i j ↦ double_sum_wedge_assoc (A i) B (fun s ↦ C s j)

/-- Cast-free associativity of `matWedge` on matrices of smooth one-forms. -/
theorem matWedge_assoc_one [Fintype κ] [Fintype ν] (A : Matrix ι κ (SmoothForm I M ℝ 1))
    (B : Matrix κ ν (SmoothForm I M ℝ 1)) (C : Matrix ν ρ (SmoothForm I M ℝ 1)) :
    matWedge (matWedge A B) C = matWedge A (matWedge B C) := by
  rw [matWedge_assoc]; refine Matrix.ext fun i j ↦ ?_; rw [Matrix.map_apply, cast_self_eq]

/-- Associativity `(A ∧ₘ B) ∧ᵥ α = cast (A ∧ᵥ (B ∧ᵥ α))` of matrix and matrix-vector wedges. -/
theorem matWedge_matVecWedge [Fintype κ] [Fintype ν] (A : Matrix ι κ (SmoothForm I M ℝ k))
    (B : Matrix κ ν (SmoothForm I M ℝ l)) (α : ν → SmoothForm I M ℝ m) :
    matVecWedge (matWedge A B) α =
      fun i ↦ LinearEquiv.cast (R := ℝ) (M := fun q : ℕ ↦ SmoothForm I M ℝ q)
        (Nat.add_assoc k l m).symm (matVecWedge A (matVecWedge B α) i) :=
  funext fun i ↦ double_sum_wedge_assoc (A i) B α

/-- Cast-free associativity `(A ∧ₘ B) ∧ᵥ α = A ∧ᵥ (B ∧ᵥ α)` on smooth one-forms. -/
theorem matWedge_matVecWedge_one [Fintype κ] [Fintype ν] (A : Matrix ι κ (SmoothForm I M ℝ 1))
    (B : Matrix κ ν (SmoothForm I M ℝ 1)) (α : ν → SmoothForm I M ℝ 1) :
    matVecWedge (matWedge A B) α = matVecWedge A (matVecWedge B α) := by
  rw [matWedge_matVecWedge]; exact funext fun _ ↦ cast_self_eq _ _

/-- Associativity `(β ᵥ∧ A) ᵥ∧ B = cast (β ᵥ∧ (A ∧ₘ B))` of vector-matrix and matrix wedges. -/
theorem vecMatWedge_matWedge [Fintype ι] [Fintype κ] (β : ι → SmoothForm I M ℝ k)
    (A : Matrix ι κ (SmoothForm I M ℝ l)) (B : Matrix κ ν (SmoothForm I M ℝ m)) :
    vecMatWedge (vecMatWedge β A) B =
      fun j ↦ LinearEquiv.cast (R := ℝ) (M := fun q : ℕ ↦ SmoothForm I M ℝ q)
        (Nat.add_assoc k l m).symm (vecMatWedge β (matWedge A B) j) :=
  funext fun j ↦ double_sum_wedge_assoc β A (fun r ↦ B r j)

/-- Cast-free associativity `(β ᵥ∧ A) ᵥ∧ B = β ᵥ∧ (A ∧ₘ B)` on smooth one-forms. -/
theorem vecMatWedge_matWedge_one [Fintype ι] [Fintype κ] (β : ι → SmoothForm I M ℝ 1)
    (A : Matrix ι κ (SmoothForm I M ℝ 1)) (B : Matrix κ ν (SmoothForm I M ℝ 1)) :
    vecMatWedge (vecMatWedge β A) B = vecMatWedge β (matWedge A B) := by
  rw [vecMatWedge_matWedge]; exact funext fun _ ↦ cast_self_eq _ _

/-- Adjoint associativity `pairWedge β (A ∧ᵥ α) = cast (pairWedge (β ᵥ∧ A) α)`. -/
theorem pairWedge_matVecWedge_eq_vecMatWedge [Fintype ι] [Fintype κ]
    (β : ι → SmoothForm I M ℝ k) (A : Matrix ι κ (SmoothForm I M ℝ l))
    (α : κ → SmoothForm I M ℝ m) :
    pairWedge β (matVecWedge A α) =
      LinearEquiv.cast (R := ℝ) (M := fun q : ℕ ↦ SmoothForm I M ℝ q)
        (Nat.add_assoc k l m) (pairWedge (vecMatWedge β A) α) := by
  have h : pairWedge (vecMatWedge β A) α =
      LinearEquiv.cast (R := ℝ) (M := fun q : ℕ ↦ SmoothForm I M ℝ q)
        (Nat.add_assoc k l m).symm (pairWedge β (matVecWedge A α)) :=
    double_sum_wedge_assoc β A α
  rw [h, SmoothForm.cast_cast, cast_self_eq]

/-- Left associativity `traceWedge (B ∧ₘ C) A = cast (traceWedge B (C ∧ₘ A))`. -/
theorem traceWedge_matWedge_left [Fintype ι] [Fintype κ] [Fintype ν]
    (B : Matrix ι κ (SmoothForm I M ℝ k)) (C : Matrix κ ν (SmoothForm I M ℝ l))
    (A : Matrix ν ι (SmoothForm I M ℝ m)) :
    traceWedge (matWedge B C) A =
      LinearEquiv.cast (R := ℝ) (M := fun q : ℕ ↦ SmoothForm I M ℝ q)
        (Nat.add_assoc k l m).symm (traceWedge B (matWedge C A)) := by
  rw [traceWedge_def, traceWedge_def, map_sum]
  exact Finset.sum_congr rfl fun i _ ↦ double_sum_wedge_assoc (B i) C (fun r ↦ A r i)

/-- Right associativity `traceWedge B (C ∧ₘ A) = cast (traceWedge (B ∧ₘ C) A)`. -/
theorem traceWedge_matWedge_right [Fintype ι] [Fintype κ] [Fintype ν]
    (B : Matrix ι κ (SmoothForm I M ℝ k)) (C : Matrix κ ν (SmoothForm I M ℝ l))
    (A : Matrix ν ι (SmoothForm I M ℝ m)) :
    traceWedge B (matWedge C A) =
      LinearEquiv.cast (R := ℝ) (M := fun q : ℕ ↦ SmoothForm I M ℝ q)
        (Nat.add_assoc k l m) (traceWedge (matWedge B C) A) := by
  rw [traceWedge_matWedge_left, SmoothForm.cast_cast, cast_self_eq]

/-- Graded commutativity of `pairWedge` with sign `(-1) ^ (k * l)`. -/
theorem pairWedge_comm [Fintype ι] (β : ι → SmoothForm I M ℝ k) (α : ι → SmoothForm I M ℝ l) :
    pairWedge β α =
      (-1 : ℝ) ^ (k * l) •
        LinearEquiv.cast (R := ℝ) (M := fun q : ℕ ↦ SmoothForm I M ℝ q) (Nat.add_comm l k)
          (pairWedge α β) := by
  rw [pairWedge_def, pairWedge_def, map_sum, Finset.smul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ wedge_comm_cast (β i) (α i)

/-- Graded cyclic commutativity `Tr(B ∧ₘ A) = (-1) ^ (k * l) • Tr(A ∧ₘ B)` of `traceWedge`. -/
theorem traceWedge_comm [Fintype ι] [Fintype κ] (B : Matrix ι κ (SmoothForm I M ℝ k))
    (A : Matrix κ ι (SmoothForm I M ℝ l)) :
    traceWedge B A =
      (-1 : ℝ) ^ (k * l) •
        LinearEquiv.cast (R := ℝ) (M := fun q : ℕ ↦ SmoothForm I M ℝ q) (Nat.add_comm l k)
          (traceWedge A B) := by
  rw [traceWedge_def, traceWedge_def, map_sum, Finset.smul_sum, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [map_sum, Finset.smul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ wedge_comm_cast (B i j) (A j i)

end MatrixVectorWedge

/-! ### Skew-symmetric (`𝔰𝔬(ι)`-valued) differential forms and 2D/3D identifications -/

section SkewAlgebraHelpers

private lemma skewMat2_skew {α : Type*} [AddCommGroup α] (x : α) (i j : Fin 2) :
    Matrix.of ![![0, x], ![-x, 0]] j i = -Matrix.of ![![0, x], ![-x, 0]] i j := by
  fin_cases i <;> fin_cases j <;> simp

private lemma skewMat2_add {α : Type*} [AddCommGroup α] (x y : α) :
    (Matrix.of ![![0, x + y], ![-(x + y), 0]] : Matrix (Fin 2) (Fin 2) α) =
      Matrix.of ![![0, x], ![-x, 0]] + Matrix.of ![![0, y], ![-y, 0]] :=
  Matrix.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> simp [neg_add_rev, add_comm]

private lemma skewMat2_smul {α : Type*} [AddCommGroup α] [Module ℝ α] (c : ℝ) (x : α) :
    (Matrix.of ![![0, c • x], ![-(c • x), 0]] : Matrix (Fin 2) (Fin 2) α) =
      c • Matrix.of ![![0, x], ![-x, 0]] :=
  Matrix.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> simp

private lemma axialMat3_skew {α : Type*} [AddCommGroup α] (v : Fin 3 → α) (i j : Fin 3) :
    Matrix.of ![![0, v 2, -v 1], ![-v 2, 0, v 0], ![v 1, -v 0, 0]] j i =
      -Matrix.of ![![0, v 2, -v 1], ![-v 2, 0, v 0], ![v 1, -v 0, 0]] i j := by
  fin_cases i <;> fin_cases j <;> simp

private lemma axialMat3_add {α : Type*} [AddCommGroup α] (u v : Fin 3 → α) :
    (Matrix.of ![![0, (u + v) 2, -(u + v) 1], ![-(u + v) 2, 0, (u + v) 0],
        ![(u + v) 1, -(u + v) 0, 0]] : Matrix (Fin 3) (Fin 3) α) =
      Matrix.of ![![0, u 2, -u 1], ![-u 2, 0, u 0], ![u 1, -u 0, 0]] +
        Matrix.of ![![0, v 2, -v 1], ![-v 2, 0, v 0], ![v 1, -v 0, 0]] :=
  Matrix.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> simp [neg_add_rev, add_comm]

private lemma axialMat3_smul {α : Type*} [AddCommGroup α] [Module ℝ α] (c : ℝ) (v : Fin 3 → α) :
    (Matrix.of ![![0, (c • v) 2, -(c • v) 1], ![-(c • v) 2, 0, (c • v) 0],
        ![(c • v) 1, -(c • v) 0, 0]] : Matrix (Fin 3) (Fin 3) α) =
      c • Matrix.of ![![0, v 2, -v 1], ![-v 2, 0, v 0], ![v 1, -v 0, 0]] :=
  Matrix.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> simp

end SkewAlgebraHelpers

section SkewForms
variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 1 M] {ι : Type*} {k : ℕ}

/-- A square matrix of smooth differential `k`-forms is skew-symmetric (`𝔰𝔬(ι)`-valued) when
`A j i = -A i j` for all indices `i, j : ι`. -/
def IsSkewForm (A : Matrix ι ι (SmoothForm I M ℝ k)) : Prop := ∀ i j, A j i = -A i j

/-- Defining characterization of `IsSkewForm`. -/
@[grind =] theorem isSkewForm_iff {A : Matrix ι ι (SmoothForm I M ℝ k)} :
    IsSkewForm A ↔ ∀ i j, A j i = -A i j := Iff.rfl

/-- Matrix-transpose characterization `Aᵀ = -A` of `IsSkewForm`. -/
theorem isSkewForm_iff_transpose {A : Matrix ι ι (SmoothForm I M ℝ k)} :
    IsSkewForm A ↔ Aᵀ = -A :=
  ⟨fun h ↦ Matrix.ext fun i j ↦ h i j, fun h i j ↦ congr_arg (fun N ↦ N i j) h⟩

/-- Every diagonal entry of a skew-symmetric matrix of smooth differential forms vanishes. -/
theorem IsSkewForm.apply_self_eq_zero {A : Matrix ι ι (SmoothForm I M ℝ k)}
    (hA : IsSkewForm A) (i : ι) : A i i = 0 := by
  have h2 : (2 : ℝ) • A i i = 0 := by
    rw [two_smul, ← neg_eq_iff_add_eq_zero]; exact (hA i i).symm
  exact (smul_eq_zero.mp h2).resolve_left two_ne_zero

/-- The zero matrix of smooth differential forms is skew-symmetric. -/
@[simp] theorem isSkewForm_zero : IsSkewForm (0 : Matrix ι ι (SmoothForm I M ℝ k)) :=
  fun _ _ ↦ by simp

/-- Skew-symmetric differential-form matrices are closed under addition. -/
theorem IsSkewForm.add {A B : Matrix ι ι (SmoothForm I M ℝ k)}
    (hA : IsSkewForm A) (hB : IsSkewForm B) : IsSkewForm (A + B) :=
  fun i j ↦ by rw [Matrix.add_apply, Matrix.add_apply, hA i j, hB i j, neg_add_rev, add_comm]

/-- Skew-symmetric differential-form matrices are closed under negation. -/
theorem IsSkewForm.neg {A : Matrix ι ι (SmoothForm I M ℝ k)} (hA : IsSkewForm A) :
    IsSkewForm (-A) := fun i j ↦ by rw [Matrix.neg_apply, Matrix.neg_apply, hA i j]

/-- Skew-symmetric differential-form matrices are closed under subtraction. -/
theorem IsSkewForm.sub {A B : Matrix ι ι (SmoothForm I M ℝ k)}
    (hA : IsSkewForm A) (hB : IsSkewForm B) : IsSkewForm (A - B) := by
  rw [sub_eq_add_neg]; exact hA.add hB.neg

/-- Skew-symmetric differential-form matrices are closed under real scalar multiplication. -/
theorem IsSkewForm.smul {A : Matrix ι ι (SmoothForm I M ℝ k)} (c : ℝ) (hA : IsSkewForm A) :
    IsSkewForm (c • A) := fun i j ↦ by rw [Matrix.smul_apply, Matrix.smul_apply, hA i j, smul_neg]

variable (I M ι k) in
/-- Bundled `ℝ`-submodule of skew-symmetric (`𝔰𝔬(ι)`-valued) smooth differential `k`-forms. -/
def skewFormSubmodule : Submodule ℝ (Matrix ι ι (SmoothForm I M ℝ k)) where
  carrier := {A | IsSkewForm A}
  zero_mem' := isSkewForm_zero
  add_mem' hA hB := hA.add hB
  smul_mem' c _ hA := hA.smul c

@[simp, grind =] theorem mem_skewFormSubmodule {A : Matrix ι ι (SmoothForm I M ℝ k)} :
    A ∈ skewFormSubmodule I M ι k ↔ IsSkewForm A := Iff.rfl

@[simp, grind =] theorem skewFormSubmodule_coe_apply_self (A : skewFormSubmodule I M ι k)
    (i : ι) : A.1 i i = 0 := A.2.apply_self_eq_zero i

/-- Two-dimensional scalar identification `Ω^k(M) ≃ₗ[ℝ] Ω^k(M, 𝔰𝔬(2))` sending `ω` to
`Matrix.of ![![0, ω], ![-ω, 0]]`. -/
noncomputable def finTwoSkewFormEquiv :
    SmoothForm I M ℝ k ≃ₗ[ℝ] skewFormSubmodule I M (Fin 2) k where
  toFun ω := ⟨Matrix.of ![![0, ω], ![-ω, 0]], skewMat2_skew ω⟩
  invFun A := A.1 0 1
  map_add' ω₁ ω₂ := Subtype.ext (skewMat2_add ω₁ ω₂)
  map_smul' c ω := Subtype.ext (skewMat2_smul c ω)
  left_inv _ := rfl
  right_inv A := Subtype.ext <| Matrix.ext fun i j ↦ by
    fin_cases i <;> fin_cases j
    · exact (A.2.apply_self_eq_zero 0).symm
    · rfl
    · exact (A.2 0 1).symm
    · exact (A.2.apply_self_eq_zero 1).symm

/-- Underlying `2 × 2` matrix of `finTwoSkewFormEquiv ω`. -/
@[simp, grind =] theorem finTwoSkewFormEquiv_apply (ω : SmoothForm I M ℝ k) :
    (finTwoSkewFormEquiv ω).1 = Matrix.of ![![0, ω], ![-ω, 0]] := by rfl

/-- Inverse of `finTwoSkewFormEquiv` extracts the `(0, 1)` entry. -/
@[simp, grind =] theorem finTwoSkewFormEquiv_symm_apply (A : skewFormSubmodule I M (Fin 2) k) :
    finTwoSkewFormEquiv.symm A = A.1 0 1 := by rfl

/-- For any scalar smooth one-form `ω`, `(finTwoSkewFormEquiv ω) ∧ₘ (finTwoSkewFormEquiv ω) = 0`. -/
@[grind =] theorem matWedge_finTwoSkewFormEquiv_self_one (ω : SmoothForm I M ℝ 1) :
    matWedge (finTwoSkewFormEquiv ω).1 (finTwoSkewFormEquiv ω).1 = 0 := by
  refine Matrix.ext (Fin.forall_fin_two.mpr ⟨Fin.forall_fin_two.mpr ⟨?_, ?_⟩,
    Fin.forall_fin_two.mpr ⟨?_, ?_⟩⟩) <;>
    simp [Fin.sum_univ_two]

/-- Action of a two-dimensional skew matrix `finTwoSkewFormEquiv ω` on a pair of forms `α`. -/
theorem matVecWedge_finTwoSkewFormEquiv_apply {l : ℕ} (ω : SmoothForm I M ℝ k)
    (α : Fin 2 → SmoothForm I M ℝ l) :
    matVecWedge (finTwoSkewFormEquiv ω).1 α =
      ![SmoothForm.wedge ω (α 1), -SmoothForm.wedge ω (α 0)] :=
  funext (Fin.forall_fin_two.mpr ⟨by simp [Fin.sum_univ_two], by simp [Fin.sum_univ_two]⟩)

/-- Three-dimensional right-handed axial-vector identification
`(Fin 3 → Ω^k(M)) ≃ₗ[ℝ] Ω^k(M, 𝔰𝔬(3))` with `A 1 2 = v 0`, `A 2 0 = v 1`, `A 0 1 = v 2`. -/
noncomputable def finThreeAxialFormEquiv :
    (Fin 3 → SmoothForm I M ℝ k) ≃ₗ[ℝ] skewFormSubmodule I M (Fin 3) k where
  toFun v := ⟨Matrix.of ![![0, v 2, -v 1], ![-v 2, 0, v 0], ![v 1, -v 0, 0]], axialMat3_skew v⟩
  invFun A := ![A.1 1 2, A.1 2 0, A.1 0 1]
  map_add' u v := Subtype.ext (axialMat3_add u v)
  map_smul' c v := Subtype.ext (axialMat3_smul c v)
  left_inv v := funext fun i ↦ by fin_cases i <;> rfl
  right_inv A := Subtype.ext <| Matrix.ext fun i j ↦ by
    fin_cases i <;> fin_cases j
    · exact (A.2.apply_self_eq_zero 0).symm
    · rfl
    · exact (A.2 2 0).symm
    · exact (A.2 0 1).symm
    · exact (A.2.apply_self_eq_zero 1).symm
    · rfl
    · rfl
    · exact (A.2 1 2).symm
    · exact (A.2.apply_self_eq_zero 2).symm

/-- Underlying `3 × 3` skew matrix of `finThreeAxialFormEquiv v`. -/
@[simp, grind =] theorem finThreeAxialFormEquiv_apply (v : Fin 3 → SmoothForm I M ℝ k) :
    (finThreeAxialFormEquiv v).1 =
      Matrix.of ![![0, v 2, -v 1], ![-v 2, 0, v 0], ![v 1, -v 0, 0]] := by rfl

/-- Inverse of `finThreeAxialFormEquiv` extracts `![A 1 2, A 2 0, A 0 1]`. -/
@[simp, grind =] theorem finThreeAxialFormEquiv_symm_apply
    (A : skewFormSubmodule I M (Fin 3) k) :
    finThreeAxialFormEquiv.symm A = ![A.1 1 2, A.1 2 0, A.1 0 1] := by rfl

/-- Half-Levi-Civita formula `v_E = (1 / 2) ε_E^{CD} A_{CD}` for `finThreeAxialFormEquiv.symm`. -/
theorem finThreeAxialFormEquiv_symm_eq_half_sub (A : skewFormSubmodule I M (Fin 3) k) :
    finThreeAxialFormEquiv.symm A =
      ![(1 / 2 : ℝ) • (A.1 1 2 - A.1 2 1),
        (1 / 2 : ℝ) • (A.1 2 0 - A.1 0 2),
        (1 / 2 : ℝ) • (A.1 0 1 - A.1 1 0)] := by
  have hhalf (x : SmoothForm I M ℝ k) : x = (1 / 2 : ℝ) • (x - -x) := by
    rw [sub_neg_eq_add, ← two_smul ℝ x, smul_smul]; norm_num
  funext i; fin_cases i
  · change A.1 1 2 = (1 / 2 : ℝ) • (A.1 1 2 - A.1 2 1)
    rw [A.2 1 2]; exact hhalf (A.1 1 2)
  · change A.1 2 0 = (1 / 2 : ℝ) • (A.1 2 0 - A.1 0 2)
    rw [A.2 2 0]; exact hhalf (A.1 2 0)
  · change A.1 0 1 = (1 / 2 : ℝ) • (A.1 0 1 - A.1 1 0)
    rw [A.2 0 1]; exact hhalf (A.1 0 1)

end SkewForms

/-! ### Exterior covariant derivatives `D_ω`, `D*_ω`, `D^End_ω` -/

section ExtCovDeriv
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 2 M]
  {ι : Type*} [Fintype ι] {p : ℕ}

/-- Fundamental exterior covariant derivative `(D_ω α) i = d(α i) + ∑ k, cast (ω i k ∧ α k)`. -/
noncomputable def extCovDeriv (ω : Matrix ι ι (SmoothForm I M ℝ 1))
    (α : ι → SmoothForm I M ℝ p) : ι → SmoothForm I M ℝ (p + 1) :=
  fun i ↦ mextDerivₗ I p (α i) +
    LinearEquiv.cast (R := ℝ) (M := fun q : ℕ ↦ SmoothForm I M ℝ q) (Nat.add_comm 1 p)
      (matVecWedge ω α i)

/-- Defining equation for `extCovDeriv`. -/
theorem extCovDeriv_def (ω : Matrix ι ι (SmoothForm I M ℝ 1)) (α : ι → SmoothForm I M ℝ p) :
    extCovDeriv ω α =
      fun i ↦ mextDerivₗ I p (α i) +
        LinearEquiv.cast (R := ℝ) (M := fun q : ℕ ↦ SmoothForm I M ℝ q) (Nat.add_comm 1 p)
          (matVecWedge ω α i) := by rfl

@[grind =] theorem extCovDeriv_apply (ω : Matrix ι ι (SmoothForm I M ℝ 1))
    (α : ι → SmoothForm I M ℝ p) (i : ι) :
    extCovDeriv ω α i =
      mextDerivₗ I p (α i) +
        ∑ k, LinearEquiv.cast (R := ℝ) (M := fun q : ℕ ↦ SmoothForm I M ℝ q) (Nat.add_comm 1 p)
          (SmoothForm.wedge (ω i k) (α k)) := by
  change mextDerivₗ I p (α i) +
    LinearEquiv.cast (R := ℝ) (M := fun q : ℕ ↦ SmoothForm I M ℝ q) (Nat.add_comm 1 p)
      (matVecWedge ω α i) = _
  rw [matVecWedge_apply, map_sum]

@[simp, grind =] theorem extCovDeriv_zero (ω : Matrix ι ι (SmoothForm I M ℝ 1)) :
    extCovDeriv ω (0 : ι → SmoothForm I M ℝ p) = 0 :=
  funext fun _ ↦ by simp only [extCovDeriv_def, Pi.zero_apply, matVecWedge_zero_right, map_zero,
    add_zero]

@[simp, grind =] theorem extCovDeriv_zero_conn (α : ι → SmoothForm I M ℝ p) :
    extCovDeriv (0 : Matrix ι ι (SmoothForm I M ℝ 1)) α = fun i ↦ mextDerivₗ I p (α i) :=
  funext fun _ ↦ by simp only [extCovDeriv_def, matVecWedge_zero_left, Pi.zero_apply, map_zero,
    add_zero]

@[simp, grind =] theorem extCovDeriv_add (ω : Matrix ι ι (SmoothForm I M ℝ 1))
    (α₁ α₂ : ι → SmoothForm I M ℝ p) :
    extCovDeriv ω (α₁ + α₂) = extCovDeriv ω α₁ + extCovDeriv ω α₂ := by
  funext i; simp only [extCovDeriv_def, Pi.add_apply, map_add, matVecWedge_add_right]; abel

@[simp, grind =] theorem extCovDeriv_neg (ω : Matrix ι ι (SmoothForm I M ℝ 1))
    (α : ι → SmoothForm I M ℝ p) : extCovDeriv ω (-α) = -extCovDeriv ω α := by
  funext i; simp only [extCovDeriv_def, Pi.neg_apply, map_neg, matVecWedge_neg_right]; abel

@[simp, grind =] theorem extCovDeriv_sub (ω : Matrix ι ι (SmoothForm I M ℝ 1))
    (α₁ α₂ : ι → SmoothForm I M ℝ p) :
    extCovDeriv ω (α₁ - α₂) = extCovDeriv ω α₁ - extCovDeriv ω α₂ := by
  rw [sub_eq_add_neg, extCovDeriv_add, extCovDeriv_neg, sub_eq_add_neg]

@[simp, grind =] theorem extCovDeriv_smul (c : ℝ) (ω : Matrix ι ι (SmoothForm I M ℝ 1))
    (α : ι → SmoothForm I M ℝ p) : extCovDeriv ω (c • α) = c • extCovDeriv ω α := by
  funext i; simp only [extCovDeriv_def, Pi.smul_apply, map_smul, matVecWedge_smul_right, smul_add]

/-- Connection-perturbation formula `D_{ω + η} α = D_ω α + cast (η ∧ᵥ α)`. -/
theorem extCovDeriv_add_conn (ω η : Matrix ι ι (SmoothForm I M ℝ 1))
    (α : ι → SmoothForm I M ℝ p) (i : ι) :
    extCovDeriv (ω + η) α i =
      extCovDeriv ω α i +
        LinearEquiv.cast (R := ℝ) (M := fun q : ℕ ↦ SmoothForm I M ℝ q) (Nat.add_comm 1 p)
          (matVecWedge η α i) := by
  simp only [extCovDeriv_def, matVecWedge_add_left, Pi.add_apply, map_add, add_assoc]

/-- Cast-free degree-zero formula `(D_ω α) i = d(α i) + (ω ∧ᵥ α) i`. -/
theorem extCovDeriv_zero_deg_apply (ω : Matrix ι ι (SmoothForm I M ℝ 1))
    (α : ι → SmoothForm I M ℝ 0) (i : ι) :
    extCovDeriv ω α i = mextDerivₗ I 0 (α i) + matVecWedge ω α i := by rfl

/-- Cast-free degree-one formula `(D_ω α) i = d(α i) + (ω ∧ᵥ α) i`. -/
theorem extCovDeriv_one_apply (ω : Matrix ι ι (SmoothForm I M ℝ 1))
    (α : ι → SmoothForm I M ℝ 1) (i : ι) :
    extCovDeriv ω α i = mextDerivₗ I 1 (α i) + matVecWedge ω α i := by rfl

/-- Cast-free degree-two formula `(D_ω α) i = d(α i) + (ω ∧ᵥ α) i`. -/
theorem extCovDeriv_two_apply (ω : Matrix ι ι (SmoothForm I M ℝ 1))
    (α : ι → SmoothForm I M ℝ 2) (i : ι) :
    extCovDeriv ω α i = mextDerivₗ I 2 (α i) + matVecWedge ω α i := by rfl

/-- Dual exterior covariant derivative `(D*_ω β) i = d(β i) - ∑ k, cast (ω k i ∧ β k)`. -/
noncomputable def dualExtCovDeriv (ω : Matrix ι ι (SmoothForm I M ℝ 1))
    (β : ι → SmoothForm I M ℝ p) : ι → SmoothForm I M ℝ (p + 1) :=
  fun i ↦ mextDerivₗ I p (β i) -
    ∑ k, LinearEquiv.cast (R := ℝ) (M := fun q : ℕ ↦ SmoothForm I M ℝ q) (Nat.add_comm 1 p)
      (SmoothForm.wedge (ω k i) (β k))

/-- Defining equation for `dualExtCovDeriv`. -/
theorem dualExtCovDeriv_def (ω : Matrix ι ι (SmoothForm I M ℝ 1))
    (β : ι → SmoothForm I M ℝ p) :
    dualExtCovDeriv ω β =
      fun i ↦ mextDerivₗ I p (β i) -
        ∑ k, LinearEquiv.cast (R := ℝ) (M := fun q : ℕ ↦ SmoothForm I M ℝ q) (Nat.add_comm 1 p)
          (SmoothForm.wedge (ω k i) (β k)) := by rfl

@[grind =] theorem dualExtCovDeriv_apply (ω : Matrix ι ι (SmoothForm I M ℝ 1))
    (β : ι → SmoothForm I M ℝ p) (i : ι) :
    dualExtCovDeriv ω β i =
      mextDerivₗ I p (β i) -
        ∑ k, LinearEquiv.cast (R := ℝ) (M := fun q : ℕ ↦ SmoothForm I M ℝ q) (Nat.add_comm 1 p)
          (SmoothForm.wedge (ω k i) (β k)) := by rfl

/-- Cast-free right-wedge representation `(D*_ω β) i = d(β i) - (-1) ^ p • ∑ k, β k ∧ ω k i`. -/
theorem dualExtCovDeriv_apply_eq_sub_sum_wedge (ω : Matrix ι ι (SmoothForm I M ℝ 1))
    (β : ι → SmoothForm I M ℝ p) (i : ι) :
    dualExtCovDeriv ω β i =
      mextDerivₗ I p (β i) - (-1 : ℝ) ^ p • ∑ k, SmoothForm.wedge (β k) (ω k i) := by
  rw [dualExtCovDeriv_apply, Finset.smul_sum]
  congr 1; refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [wedge_comm_cast (ω k i) (β k), one_mul, map_smul, SmoothForm.cast_cast, cast_self_eq]

/-- Vector-matrix wedge form `D*_ω β = dβ - (-1) ^ p • (β ᵥ∧ ω)`. -/
theorem dualExtCovDeriv_eq_sub_vecMatWedge (ω : Matrix ι ι (SmoothForm I M ℝ 1))
    (β : ι → SmoothForm I M ℝ p) :
    dualExtCovDeriv ω β = fun i ↦ mextDerivₗ I p (β i) - (-1 : ℝ) ^ p • vecMatWedge β ω i :=
  funext (dualExtCovDeriv_apply_eq_sub_sum_wedge ω β)

@[simp, grind =] theorem dualExtCovDeriv_zero (ω : Matrix ι ι (SmoothForm I M ℝ 1)) :
    dualExtCovDeriv ω (0 : ι → SmoothForm I M ℝ p) = 0 :=
  funext fun _ ↦ by simp only [dualExtCovDeriv_eq_sub_vecMatWedge, Pi.zero_apply, map_zero,
    vecMatWedge_zero_left, smul_zero, sub_zero]

@[simp, grind =] theorem dualExtCovDeriv_zero_conn (β : ι → SmoothForm I M ℝ p) :
    dualExtCovDeriv (0 : Matrix ι ι (SmoothForm I M ℝ 1)) β = fun i ↦ mextDerivₗ I p (β i) :=
  funext fun _ ↦ by simp only [dualExtCovDeriv_eq_sub_vecMatWedge, vecMatWedge_zero_right,
    Pi.zero_apply, smul_zero, sub_zero]

@[simp, grind =] theorem dualExtCovDeriv_add (ω : Matrix ι ι (SmoothForm I M ℝ 1))
    (β₁ β₂ : ι → SmoothForm I M ℝ p) :
    dualExtCovDeriv ω (β₁ + β₂) = dualExtCovDeriv ω β₁ + dualExtCovDeriv ω β₂ := by
  funext i
  simp only [dualExtCovDeriv_eq_sub_vecMatWedge, Pi.add_apply, map_add, vecMatWedge_add_left,
    smul_add]; abel

@[simp, grind =] theorem dualExtCovDeriv_neg (ω : Matrix ι ι (SmoothForm I M ℝ 1))
    (β : ι → SmoothForm I M ℝ p) : dualExtCovDeriv ω (-β) = -dualExtCovDeriv ω β := by
  funext i
  simp only [dualExtCovDeriv_eq_sub_vecMatWedge, Pi.neg_apply, map_neg, vecMatWedge_neg_left,
    smul_neg]; abel

@[simp, grind =] theorem dualExtCovDeriv_sub (ω : Matrix ι ι (SmoothForm I M ℝ 1))
    (β₁ β₂ : ι → SmoothForm I M ℝ p) :
    dualExtCovDeriv ω (β₁ - β₂) = dualExtCovDeriv ω β₁ - dualExtCovDeriv ω β₂ := by
  rw [sub_eq_add_neg, dualExtCovDeriv_add, dualExtCovDeriv_neg, sub_eq_add_neg]

@[simp, grind =] theorem dualExtCovDeriv_smul (c : ℝ) (ω : Matrix ι ι (SmoothForm I M ℝ 1))
    (β : ι → SmoothForm I M ℝ p) : dualExtCovDeriv ω (c • β) = c • dualExtCovDeriv ω β := by
  funext i
  simp only [dualExtCovDeriv_eq_sub_vecMatWedge, Pi.smul_apply, map_smul, vecMatWedge_smul_left,
    smul_sub, smul_comm c ((-1 : ℝ) ^ p)]

/-- Cast-free degree-zero formula `(D*_ω β) i = d(β i) - ∑ k, ω k i ∧ β k`. -/
theorem dualExtCovDeriv_zero_deg_apply (ω : Matrix ι ι (SmoothForm I M ℝ 1))
    (β : ι → SmoothForm I M ℝ 0) (i : ι) :
    dualExtCovDeriv ω β i = mextDerivₗ I 0 (β i) - ∑ k, SmoothForm.wedge (ω k i) (β k) := by rfl

/-- Cast-free degree-one formula `(D*_ω β) i = d(β i) - ∑ k, ω k i ∧ β k`. -/
theorem dualExtCovDeriv_one_apply (ω : Matrix ι ι (SmoothForm I M ℝ 1))
    (β : ι → SmoothForm I M ℝ 1) (i : ι) :
    dualExtCovDeriv ω β i = mextDerivₗ I 1 (β i) - ∑ k, SmoothForm.wedge (ω k i) (β k) := by rfl

/-- Cast-free degree-two formula `(D*_ω β) i = d(β i) - ∑ k, ω k i ∧ β k`. -/
theorem dualExtCovDeriv_two_apply (ω : Matrix ι ι (SmoothForm I M ℝ 1))
    (β : ι → SmoothForm I M ℝ 2) (i : ι) :
    dualExtCovDeriv ω β i = mextDerivₗ I 2 (β i) - ∑ k, SmoothForm.wedge (ω k i) (β k) := by rfl

/-- When `ω` is skew-symmetric (`ω ∈ Ω^1(M, 𝔰𝔬(ι))`), `dualExtCovDeriv ω` equals `extCovDeriv ω`. -/
theorem dualExtCovDeriv_eq_extCovDeriv_of_isSkewForm {ω : Matrix ι ι (SmoothForm I M ℝ 1)}
    (hω : IsSkewForm ω) (β : ι → SmoothForm I M ℝ p) :
    dualExtCovDeriv ω β = extCovDeriv ω β := by
  funext i; rw [dualExtCovDeriv_apply, extCovDeriv_apply]
  have hsum : (∑ k, LinearEquiv.cast (R := ℝ) (M := fun q : ℕ ↦ SmoothForm I M ℝ q)
      (Nat.add_comm 1 p) (SmoothForm.wedge (ω k i) (β k))) =
      -∑ k, LinearEquiv.cast (R := ℝ) (M := fun q : ℕ ↦ SmoothForm I M ℝ q)
        (Nat.add_comm 1 p) (SmoothForm.wedge (ω i k) (β k)) := by
    rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [hω i k, LinearMap.map_neg₂, map_neg]
  rw [hsum, sub_neg_eq_add]

/-- Endomorphism exterior covariant derivative
`(D^End_ω A) i j = d(A i j) + ∑ k, cast (ω i k ∧ A k j) - (-1) ^ p • ∑ k, A i k ∧ ω k j`. -/
noncomputable def endExtCovDeriv (ω : Matrix ι ι (SmoothForm I M ℝ 1))
    (A : Matrix ι ι (SmoothForm I M ℝ p)) : Matrix ι ι (SmoothForm I M ℝ (p + 1)) :=
  Matrix.of fun i j ↦
    mextDerivₗ I p (A i j) +
      (∑ k, LinearEquiv.cast (R := ℝ) (M := fun q : ℕ ↦ SmoothForm I M ℝ q) (Nat.add_comm 1 p)
        (SmoothForm.wedge (ω i k) (A k j))) -
      (-1 : ℝ) ^ p • ∑ k, SmoothForm.wedge (A i k) (ω k j)

/-- Defining equation for `endExtCovDeriv`. -/
theorem endExtCovDeriv_def (ω : Matrix ι ι (SmoothForm I M ℝ 1))
    (A : Matrix ι ι (SmoothForm I M ℝ p)) :
    endExtCovDeriv ω A =
      Matrix.of fun i j ↦
        mextDerivₗ I p (A i j) +
          (∑ k, LinearEquiv.cast (R := ℝ) (M := fun q : ℕ ↦ SmoothForm I M ℝ q) (Nat.add_comm 1 p)
            (SmoothForm.wedge (ω i k) (A k j))) -
          (-1 : ℝ) ^ p • ∑ k, SmoothForm.wedge (A i k) (ω k j) := by rfl

@[grind =] theorem endExtCovDeriv_apply (ω : Matrix ι ι (SmoothForm I M ℝ 1))
    (A : Matrix ι ι (SmoothForm I M ℝ p)) (i j : ι) :
    endExtCovDeriv ω A i j =
      mextDerivₗ I p (A i j) +
        (∑ k, LinearEquiv.cast (R := ℝ) (M := fun q : ℕ ↦ SmoothForm I M ℝ q) (Nat.add_comm 1 p)
          (SmoothForm.wedge (ω i k) (A k j))) -
        (-1 : ℝ) ^ p • ∑ k, SmoothForm.wedge (A i k) (ω k j) := by rfl

/-- Matrix-wedge commutator expression `D^End_ω A = dA + cast (ω ∧ₘ A) - (-1) ^ p • (A ∧ₘ ω)`. -/
theorem endExtCovDeriv_eq_add_matWedge_sub (ω : Matrix ι ι (SmoothForm I M ℝ 1))
    (A : Matrix ι ι (SmoothForm I M ℝ p)) :
    endExtCovDeriv ω A =
      A.map (mextDerivₗ I p) +
        (matWedge ω A).map
          (LinearEquiv.cast (R := ℝ) (M := fun q : ℕ ↦ SmoothForm I M ℝ q) (Nat.add_comm 1 p)) -
        (-1 : ℝ) ^ p • matWedge A ω :=
  Matrix.ext fun _ _ ↦ by simp [endExtCovDeriv_apply, matWedge_apply]

@[simp, grind =] theorem endExtCovDeriv_zero (ω : Matrix ι ι (SmoothForm I M ℝ 1)) :
    endExtCovDeriv ω (0 : Matrix ι ι (SmoothForm I M ℝ p)) = 0 := by
  rw [endExtCovDeriv_eq_add_matWedge_sub]
  refine Matrix.ext fun _ _ ↦ ?_
  simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.map_apply, Matrix.zero_apply, map_zero,
    matWedge_zero_right, matWedge_zero_left, smul_zero, add_zero, sub_zero]

@[simp, grind =] theorem endExtCovDeriv_zero_conn (A : Matrix ι ι (SmoothForm I M ℝ p)) :
    endExtCovDeriv (0 : Matrix ι ι (SmoothForm I M ℝ 1)) A = A.map (mextDerivₗ I p) := by
  rw [endExtCovDeriv_eq_add_matWedge_sub]
  refine Matrix.ext fun _ _ ↦ ?_
  simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.map_apply, matWedge_zero_left,
    matWedge_zero_right, Matrix.zero_apply, map_zero, smul_zero, add_zero, sub_zero]

@[simp, grind =] theorem endExtCovDeriv_add (ω : Matrix ι ι (SmoothForm I M ℝ 1))
    (A₁ A₂ : Matrix ι ι (SmoothForm I M ℝ p)) :
    endExtCovDeriv ω (A₁ + A₂) = endExtCovDeriv ω A₁ + endExtCovDeriv ω A₂ := by
  rw [endExtCovDeriv_eq_add_matWedge_sub, endExtCovDeriv_eq_add_matWedge_sub,
    endExtCovDeriv_eq_add_matWedge_sub]
  refine Matrix.ext fun i j ↦ ?_
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.map_apply, map_add,
    matWedge_add_right, matWedge_add_left, smul_add]; abel

@[simp, grind =] theorem endExtCovDeriv_neg (ω : Matrix ι ι (SmoothForm I M ℝ 1))
    (A : Matrix ι ι (SmoothForm I M ℝ p)) : endExtCovDeriv ω (-A) = -endExtCovDeriv ω A := by
  rw [endExtCovDeriv_eq_add_matWedge_sub, endExtCovDeriv_eq_add_matWedge_sub]
  refine Matrix.ext fun i j ↦ ?_
  simp only [Matrix.neg_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
    Matrix.map_apply, map_neg, matWedge_neg_right, matWedge_neg_left, smul_neg]; abel

@[simp, grind =] theorem endExtCovDeriv_sub (ω : Matrix ι ι (SmoothForm I M ℝ 1))
    (A₁ A₂ : Matrix ι ι (SmoothForm I M ℝ p)) :
    endExtCovDeriv ω (A₁ - A₂) = endExtCovDeriv ω A₁ - endExtCovDeriv ω A₂ := by
  rw [sub_eq_add_neg, endExtCovDeriv_add, endExtCovDeriv_neg, sub_eq_add_neg]

@[simp, grind =] theorem endExtCovDeriv_smul (c : ℝ) (ω : Matrix ι ι (SmoothForm I M ℝ 1))
    (A : Matrix ι ι (SmoothForm I M ℝ p)) : endExtCovDeriv ω (c • A) = c • endExtCovDeriv ω A := by
  rw [endExtCovDeriv_eq_add_matWedge_sub, endExtCovDeriv_eq_add_matWedge_sub]
  refine Matrix.ext fun i j ↦ ?_
  simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.map_apply, map_smul,
    matWedge_smul_right, matWedge_smul_left, smul_sub, smul_add, smul_comm c ((-1 : ℝ) ^ p)]

/-- Cast-free degree-zero formula `(D^End_ω A) i j = d(A i j) + (ω ∧ₘ A) i j - (A ∧ₘ ω) i j`. -/
theorem endExtCovDeriv_zero_deg_apply (ω : Matrix ι ι (SmoothForm I M ℝ 1))
    (A : Matrix ι ι (SmoothForm I M ℝ 0)) (i j : ι) :
    endExtCovDeriv ω A i j = mextDerivₗ I 0 (A i j) + matWedge ω A i j - matWedge A ω i j := by
  rw [endExtCovDeriv_eq_add_matWedge_sub, Matrix.sub_apply, Matrix.add_apply, Matrix.map_apply,
    Matrix.map_apply, cast_self_eq, pow_zero, one_smul]

/-- Cast-free degree-one formula `(D^End_ω A) i j = d(A i j) + (ω ∧ₘ A) i j + (A ∧ₘ ω) i j`. -/
theorem endExtCovDeriv_one_apply (ω : Matrix ι ι (SmoothForm I M ℝ 1))
    (A : Matrix ι ι (SmoothForm I M ℝ 1)) (i j : ι) :
    endExtCovDeriv ω A i j = mextDerivₗ I 1 (A i j) + matWedge ω A i j + matWedge A ω i j := by
  rw [endExtCovDeriv_eq_add_matWedge_sub, Matrix.sub_apply, Matrix.add_apply, Matrix.map_apply,
    Matrix.map_apply, cast_self_eq, pow_one, neg_one_smul, Matrix.neg_apply, sub_neg_eq_add]

/-- Cast-free degree-two formula `(D^End_ω A) i j = d(A i j) + (ω ∧ₘ A) i j - (A ∧ₘ ω) i j`. -/
theorem endExtCovDeriv_two_apply (ω : Matrix ι ι (SmoothForm I M ℝ 1))
    (A : Matrix ι ι (SmoothForm I M ℝ 2)) (i j : ι) :
    endExtCovDeriv ω A i j = mextDerivₗ I 2 (A i j) + matWedge ω A i j - matWedge A ω i j := by
  rw [endExtCovDeriv_eq_add_matWedge_sub, Matrix.sub_apply, Matrix.add_apply, Matrix.map_apply,
    Matrix.map_apply, cast_self_eq, neg_one_sq, one_smul]

/-- Preservation of skew-symmetry: if `ω` and `A` are skew-symmetric, so is `endExtCovDeriv ω A`. -/
theorem IsSkewForm.endExtCovDeriv {ω : Matrix ι ι (SmoothForm I M ℝ 1)}
    {A : Matrix ι ι (SmoothForm I M ℝ p)} (hω : IsSkewForm ω) (hA : IsSkewForm A) :
    IsSkewForm (PaperLib.CartanConnection.endExtCovDeriv ω A) := by
  intro i j; rw [endExtCovDeriv_apply, endExtCovDeriv_apply, hA i j, map_neg]
  have h1 : (∑ k, LinearEquiv.cast (R := ℝ) (M := fun q : ℕ ↦ SmoothForm I M ℝ q)
      (Nat.add_comm 1 p) (SmoothForm.wedge (ω j k) (A k i))) =
      (-1 : ℝ) ^ p • ∑ k, SmoothForm.wedge (A i k) (ω k j) := by
    rw [Finset.smul_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hk : SmoothForm.wedge (ω j k) (A k i) = SmoothForm.wedge (ω k j) (A i k) := by
      rw [hω k j, hA i k, LinearMap.map_neg₂, map_neg, neg_neg]
    rw [hk, wedge_comm_cast (ω k j) (A i k), one_mul, map_smul, SmoothForm.cast_cast, cast_self_eq]
  have h2 : (-1 : ℝ) ^ p • (∑ k, SmoothForm.wedge (A j k) (ω k i)) =
      ∑ k, LinearEquiv.cast (R := ℝ) (M := fun q : ℕ ↦ SmoothForm I M ℝ q)
        (Nat.add_comm 1 p) (SmoothForm.wedge (ω i k) (A k j)) := by
    rw [Finset.smul_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [hA k j, hω i k, LinearMap.map_neg₂, map_neg, neg_neg, wedge_comm_cast (A k j) (ω i k),
      mul_one, smul_smul, ← mul_pow]; norm_num
  rw [h1, h2]; abel

end ExtCovDeriv

/-! ### Graded pairing Leibniz rules and covariant Stokes integration by parts -/

section PairingLeibnizStokes

section LeibnizAndSupport
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 2 M]
  {ι : Type*} [Fintype ι] {p q : ℕ}

/-- **Graded Leibniz rule for `pairWedge`**:
`d(pairWedge β α) = cast (pairWedge (D*_ω β) α) + (-1) ^ p • cast (pairWedge β (D_ω α))`. -/
theorem mextDerivₗ_pairWedge (ω : Matrix ι ι (SmoothForm I M ℝ 1))
    (β : ι → SmoothForm I M ℝ p) (α : ι → SmoothForm I M ℝ q) :
    mextDerivₗ I (p + q) (pairWedge β α) =
      LinearEquiv.cast (R := ℝ) (M := fun r : ℕ ↦ SmoothForm I M ℝ r)
        (show p + 1 + q = p + q + 1 by omega) (pairWedge (dualExtCovDeriv ω β) α) +
      (-1 : ℝ) ^ p • LinearEquiv.cast (R := ℝ) (M := fun r : ℕ ↦ SmoothForm I M ℝ r)
        (show p + (q + 1) = p + q + 1 by omega) (pairWedge β (extCovDeriv ω α)) := by
  have hd : mextDerivₗ I (p + q) (pairWedge β α) =
      LinearEquiv.cast (R := ℝ) (M := fun r : ℕ ↦ SmoothForm I M ℝ r)
        (show p + 1 + q = p + q + 1 by omega) (pairWedge (fun i ↦ mextDerivₗ I p (β i)) α) +
      (-1 : ℝ) ^ p • LinearEquiv.cast (R := ℝ) (M := fun r : ℕ ↦ SmoothForm I M ℝ r)
        (show p + (q + 1) = p + q + 1 by omega) (pairWedge β (fun i ↦ mextDerivₗ I q (α i))) := by
    rw [pairWedge_def, map_sum, pairWedge_def, pairWedge_def, map_sum, map_sum, Finset.smul_sum,
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ SmoothForm.mextDerivₗ_wedge (β i) (α i)
  have hconn : LinearEquiv.cast (R := ℝ) (M := fun r : ℕ ↦ SmoothForm I M ℝ r)
      (show p + (q + 1) = p + q + 1 by omega)
      (pairWedge β fun i ↦ LinearEquiv.cast (R := ℝ) (M := fun r : ℕ ↦ SmoothForm I M ℝ r)
        (Nat.add_comm 1 q) (matVecWedge ω α i)) =
      LinearEquiv.cast (R := ℝ) (M := fun r : ℕ ↦ SmoothForm I M ℝ r)
        (show p + 1 + q = p + q + 1 by omega) (pairWedge (vecMatWedge β ω) α) := by
    rw [pairWedge_cast_right (Nat.add_comm 1 q) (show p + (1 + q) = p + (q + 1) by omega),
      SmoothForm.cast_cast, pairWedge_matVecWedge_eq_vecMatWedge, SmoothForm.cast_cast]
  rw [hd, dualExtCovDeriv_eq_sub_vecMatWedge, extCovDeriv_def,
    show (fun i ↦ mextDerivₗ I p (β i) - (-1 : ℝ) ^ p • vecMatWedge β ω i) =
      (fun i ↦ mextDerivₗ I p (β i)) - (-1 : ℝ) ^ p • vecMatWedge β ω from rfl,
    show (fun i ↦ mextDerivₗ I q (α i) +
        LinearEquiv.cast (R := ℝ) (M := fun r : ℕ ↦ SmoothForm I M ℝ r) (Nat.add_comm 1 q)
          (matVecWedge ω α i)) =
      (fun i ↦ mextDerivₗ I q (α i)) +
        fun i ↦ LinearEquiv.cast (R := ℝ) (M := fun r : ℕ ↦ SmoothForm I M ℝ r) (Nat.add_comm 1 q)
          (matVecWedge ω α i) from rfl,
    pairWedge_sub_left, pairWedge_smul_left, map_sub, map_smul,
    pairWedge_add_right, map_add, smul_add, hconn]; abel

/-- Cast-free pairing Leibniz rule in degrees `(1, 1)` (producing a `3`-form). -/
theorem mextDerivₗ_pairWedge_one_one (ω : Matrix ι ι (SmoothForm I M ℝ 1))
    (β α : ι → SmoothForm I M ℝ 1) :
    mextDerivₗ I 2 (pairWedge β α) =
      pairWedge (dualExtCovDeriv ω β) α - pairWedge β (extCovDeriv ω α) := by
  rw [mextDerivₗ_pairWedge ω β α, cast_self_eq, cast_self_eq, pow_one, neg_one_smul, sub_eq_add_neg]

/-- Cast-free pairing Leibniz rule in degrees `(0, 1)` (producing a `2`-form). -/
theorem mextDerivₗ_pairWedge_zero_one (ω : Matrix ι ι (SmoothForm I M ℝ 1))
    (β : ι → SmoothForm I M ℝ 0) (α : ι → SmoothForm I M ℝ 1) :
    mextDerivₗ I 1 (pairWedge β α) =
      pairWedge (dualExtCovDeriv ω β) α + pairWedge β (extCovDeriv ω α) := by
  rw [mextDerivₗ_pairWedge ω β α, cast_self_eq, cast_self_eq, pow_zero, one_smul]

/-- Cast-free pairing Leibniz rule in degrees `(1, 2)` (producing a `4`-form). -/
theorem mextDerivₗ_pairWedge_one_two (ω : Matrix ι ι (SmoothForm I M ℝ 1))
    (β : ι → SmoothForm I M ℝ 1) (α : ι → SmoothForm I M ℝ 2) :
    mextDerivₗ I 3 (pairWedge β α) =
      pairWedge (dualExtCovDeriv ω β) α - pairWedge β (extCovDeriv ω α) := by
  rw [mextDerivₗ_pairWedge ω β α, cast_self_eq, cast_self_eq, pow_one, neg_one_smul, sub_eq_add_neg]

/-- **Graded Leibniz rule for `traceWedge`**:
`d(traceWedge B A) = cast (traceWedge (D^End_ω B) A) + (-1) ^ p • cast (traceWedge B (D^End_ω A))`.
-/
theorem mextDerivₗ_traceWedge (ω : Matrix ι ι (SmoothForm I M ℝ 1))
    (B : Matrix ι ι (SmoothForm I M ℝ p)) (A : Matrix ι ι (SmoothForm I M ℝ q)) :
    mextDerivₗ I (p + q) (traceWedge B A) =
      LinearEquiv.cast (R := ℝ) (M := fun r : ℕ ↦ SmoothForm I M ℝ r)
        (show p + 1 + q = p + q + 1 by omega) (traceWedge (endExtCovDeriv ω B) A) +
      (-1 : ℝ) ^ p • LinearEquiv.cast (R := ℝ) (M := fun r : ℕ ↦ SmoothForm I M ℝ r)
        (show p + (q + 1) = p + q + 1 by omega) (traceWedge B (endExtCovDeriv ω A)) := by
  have hd : mextDerivₗ I (p + q) (traceWedge B A) =
      LinearEquiv.cast (R := ℝ) (M := fun r : ℕ ↦ SmoothForm I M ℝ r)
        (show p + 1 + q = p + q + 1 by omega) (traceWedge (B.map (mextDerivₗ I p)) A) +
      (-1 : ℝ) ^ p • LinearEquiv.cast (R := ℝ) (M := fun r : ℕ ↦ SmoothForm I M ℝ r)
        (show p + (q + 1) = p + q + 1 by omega) (traceWedge B (A.map (mextDerivₗ I q))) := by
    rw [traceWedge_def, traceWedge_def, traceWedge_def, map_sum, map_sum, map_sum, Finset.smul_sum,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_sum, map_sum, map_sum, Finset.smul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ SmoothForm.mextDerivₗ_wedge (B i j) (A j i)
  have hc1 : LinearEquiv.cast (R := ℝ) (M := fun r : ℕ ↦ SmoothForm I M ℝ r)
      (show p + (q + 1) = p + q + 1 by omega)
      (traceWedge B ((matWedge ω A).map
        (LinearEquiv.cast (R := ℝ) (M := fun r : ℕ ↦ SmoothForm I M ℝ r) (Nat.add_comm 1 q)))) =
      LinearEquiv.cast (R := ℝ) (M := fun r : ℕ ↦ SmoothForm I M ℝ r)
        (show p + 1 + q = p + q + 1 by omega) (traceWedge (matWedge B ω) A) := by
    rw [traceWedge_cast_right (Nat.add_comm 1 q) (show p + (1 + q) = p + (q + 1) by omega),
      SmoothForm.cast_cast, traceWedge_matWedge_right, SmoothForm.cast_cast]
  have hc2 : (-1 : ℝ) ^ p • (-1 : ℝ) ^ q •
      LinearEquiv.cast (R := ℝ) (M := fun r : ℕ ↦ SmoothForm I M ℝ r)
        (show p + (q + 1) = p + q + 1 by omega) (traceWedge B (matWedge A ω)) =
      LinearEquiv.cast (R := ℝ) (M := fun r : ℕ ↦ SmoothForm I M ℝ r)
        (show p + 1 + q = p + q + 1 by omega)
        (traceWedge ((matWedge ω B).map
          (LinearEquiv.cast (R := ℝ) (M := fun r : ℕ ↦ SmoothForm I M ℝ r) (Nat.add_comm 1 p)))
          A) := by
    rw [traceWedge_matWedge_right, SmoothForm.cast_cast, cast_self_eq,
      traceWedge_comm (matWedge B A) ω, mul_one, traceWedge_matWedge_right ω B A,
      SmoothForm.cast_cast, smul_smul, smul_smul, ← pow_add, ← mul_pow,
      show (-1 : ℝ) * -1 = 1 by norm_num, one_pow, one_smul,
      traceWedge_cast_left (Nat.add_comm 1 p) (show 1 + p + q = p + 1 + q by omega),
      SmoothForm.cast_cast]
  rw [hd, endExtCovDeriv_eq_add_matWedge_sub ω B, endExtCovDeriv_eq_add_matWedge_sub ω A,
    traceWedge_sub_left, traceWedge_add_left, traceWedge_smul_left, map_sub, map_add, map_smul,
    traceWedge_sub_right, traceWedge_add_right, traceWedge_smul_right, map_sub, map_add, map_smul,
    smul_sub, smul_add, hc1, hc2]; abel

/-- Cast-free trace Leibniz rule in degrees `(1, 1)` (producing a `3`-form). -/
theorem mextDerivₗ_traceWedge_one_one (ω : Matrix ι ι (SmoothForm I M ℝ 1))
    (B A : Matrix ι ι (SmoothForm I M ℝ 1)) :
    mextDerivₗ I 2 (traceWedge B A) =
      traceWedge (endExtCovDeriv ω B) A - traceWedge B (endExtCovDeriv ω A) := by
  rw [mextDerivₗ_traceWedge ω B A, cast_self_eq, cast_self_eq, pow_one, neg_one_smul,
    sub_eq_add_neg]

private lemma tsupport_cast_eq {a b : ℕ} (h : a = b) (φ : SmoothForm I M ℝ a) :
    _root_.tsupport (α := E [⋀^Fin b]→L[ℝ] ℝ)
        (LinearEquiv.cast (R := ℝ) (M := fun r : ℕ ↦ SmoothForm I M ℝ r) h φ).1 =
      _root_.tsupport (α := E [⋀^Fin a]→L[ℝ] ℝ) φ.1 := by
  subst h; rfl

private lemma tsupport_finset_sum_subset {γ : Type*} {n : ℕ} (s : Finset γ)
    (φ : γ → SmoothForm I M ℝ n) :
    _root_.tsupport (α := E [⋀^Fin n]→L[ℝ] ℝ) (∑ c ∈ s, φ c).1 ⊆
      ⋃ c ∈ s, _root_.tsupport (α := E [⋀^Fin n]→L[ℝ] ℝ) (φ c).1 := by
  classical
  induction s using Finset.induction_on with
  | empty => change _root_.tsupport (0 : M → E [⋀^Fin n]→L[ℝ] ℝ) ⊆ _; simp
  | @insert a t ha ih =>
    rw [Finset.sum_insert ha, SmoothForm.add_toRoughForm, Finset.set_biUnion_insert]
    exact (_root_.tsupport_add (show M → E [⋀^Fin n]→L[ℝ] ℝ from (φ a).1) (∑ c ∈ t, φ c).1).trans
      (union_subset_union Subset.rfl ih)

private lemma tsupport_wedge_subset_left {a b : ℕ} (φ : SmoothForm I M ℝ a)
    (ψ : SmoothForm I M ℝ b) :
    _root_.tsupport (α := E [⋀^Fin (a + b)]→L[ℝ] ℝ) (SmoothForm.wedge φ ψ).1 ⊆
      _root_.tsupport (α := E [⋀^Fin a]→L[ℝ] ℝ) φ.1 := by
  rw [SmoothForm.coe_wedge, RoughForm.wedge_def]
  exact RoughForm.tsupport_wedgeWith_subset_left _ φ.1 ψ.1

private lemma tsupport_wedge_subset_right {a b : ℕ} (φ : SmoothForm I M ℝ a)
    (ψ : SmoothForm I M ℝ b) :
    _root_.tsupport (α := E [⋀^Fin (a + b)]→L[ℝ] ℝ) (SmoothForm.wedge φ ψ).1 ⊆
      _root_.tsupport (α := E [⋀^Fin b]→L[ℝ] ℝ) ψ.1 := by
  rw [SmoothForm.coe_wedge, RoughForm.wedge_def]
  exact RoughForm.tsupport_wedgeWith_subset_right _ φ.1 ψ.1

/-- Topological support of `pairWedge β α` is contained in `⋃ i, tsupport (β i)`. -/
theorem tsupport_pairWedge_subset_left (β : ι → SmoothForm I M ℝ p) (α : ι → SmoothForm I M ℝ q) :
    _root_.tsupport (α := E [⋀^Fin (p + q)]→L[ℝ] ℝ) (pairWedge β α).1 ⊆
      ⋃ i, _root_.tsupport (α := E [⋀^Fin p]→L[ℝ] ℝ) (β i).1 :=
  (tsupport_finset_sum_subset Finset.univ _).trans <| iUnion₂_subset fun i _ ↦
    (tsupport_wedge_subset_left (β i) (α i)).trans
      (subset_iUnion (fun j ↦ _root_.tsupport (α := E [⋀^Fin p]→L[ℝ] ℝ) (β j).1) i)

/-- Topological support of `pairWedge β α` is contained in `⋃ i, tsupport (α i)`. -/
theorem tsupport_pairWedge_subset_right (β : ι → SmoothForm I M ℝ p) (α : ι → SmoothForm I M ℝ q) :
    _root_.tsupport (α := E [⋀^Fin (p + q)]→L[ℝ] ℝ) (pairWedge β α).1 ⊆
      ⋃ i, _root_.tsupport (α := E [⋀^Fin q]→L[ℝ] ℝ) (α i).1 :=
  (tsupport_finset_sum_subset Finset.univ _).trans <| iUnion₂_subset fun i _ ↦
    (tsupport_wedge_subset_right (β i) (α i)).trans
      (subset_iUnion (fun j ↦ _root_.tsupport (α := E [⋀^Fin q]→L[ℝ] ℝ) (α j).1) i)

/-- Topological support of `traceWedge B A` is contained in `⋃ i, ⋃ j, tsupport (B i j)`. -/
theorem tsupport_traceWedge_subset_left (B : Matrix ι ι (SmoothForm I M ℝ p))
    (A : Matrix ι ι (SmoothForm I M ℝ q)) :
    _root_.tsupport (α := E [⋀^Fin (p + q)]→L[ℝ] ℝ) (traceWedge B A).1 ⊆
      ⋃ i, ⋃ j, _root_.tsupport (α := E [⋀^Fin p]→L[ℝ] ℝ) (B i j).1 := by
  rw [traceWedge_def]
  refine (tsupport_finset_sum_subset Finset.univ _).trans (iUnion₂_subset fun i _ ↦ ?_)
  refine (tsupport_finset_sum_subset Finset.univ _).trans (iUnion₂_subset fun j _ ↦ ?_)
  exact (tsupport_wedge_subset_left (B i j) (A j i)).trans
    (subset_iUnion₂ (s := fun i j ↦ _root_.tsupport (α := E [⋀^Fin p]→L[ℝ] ℝ) (B i j).1) i j)

/-- Topological support of `traceWedge B A` is contained in `⋃ i, ⋃ j, tsupport (A j i)`. -/
theorem tsupport_traceWedge_subset_right (B : Matrix ι ι (SmoothForm I M ℝ p))
    (A : Matrix ι ι (SmoothForm I M ℝ q)) :
    _root_.tsupport (α := E [⋀^Fin (p + q)]→L[ℝ] ℝ) (traceWedge B A).1 ⊆
      ⋃ i, ⋃ j, _root_.tsupport (α := E [⋀^Fin q]→L[ℝ] ℝ) (A j i).1 := by
  rw [traceWedge_def]
  refine (tsupport_finset_sum_subset Finset.univ _).trans (iUnion₂_subset fun i _ ↦ ?_)
  refine (tsupport_finset_sum_subset Finset.univ _).trans (iUnion₂_subset fun j _ ↦ ?_)
  exact (tsupport_wedge_subset_right (B i j) (A j i)).trans
    (subset_iUnion₂ (s := fun i j ↦ _root_.tsupport (α := E [⋀^Fin q]→L[ℝ] ℝ) (A j i).1) i j)

end LeibnizAndSupport

section CovariantStokes
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I (⊤ : ℕ∞) M] [T2Space M] [SigmaCompactSpace M] {ι : Type*} [Fintype ι] {p q : ℕ}

private lemma integralTopForm_covariant_ibp_aux (o : Manifold.Orientation I M (Fin (p + q + 1)))
    (γ : SmoothForm I M ℝ (p + q)) (Φ Ψ : SmoothForm I M ℝ (p + q + 1))
    (hdγ : mextDerivₗ I (p + q) γ = Φ + (-1 : ℝ) ^ p • Ψ)
    (hc : IsCompact (_root_.tsupport (α := E [⋀^Fin (p + q)]→L[ℝ] ℝ) γ.1))
    (hd : Disjoint (_root_.tsupport (α := E [⋀^Fin (p + q)]→L[ℝ] ℝ) γ.1) (I.boundary M))
    (hsupp : IsCompact (_root_.tsupport (α := E [⋀^Fin (p + q + 1)]→L[ℝ] ℝ) Φ.1) ∨
      IsCompact (_root_.tsupport (α := E [⋀^Fin (p + q + 1)]→L[ℝ] ℝ) Ψ.1)) :
    integralTopForm o Ψ.1 = -(-1 : ℝ) ^ p * integralTopForm o Φ.1 := by
  have hc_sum : IsCompact (_root_.tsupport (α := E [⋀^Fin (p + q + 1)]→L[ℝ] ℝ)
      (Φ + (-1 : ℝ) ^ p • Ψ).1) := by
    rw [← hdγ, mextDerivₗ_apply]; exact RoughForm.isCompact_tsupport_mextDeriv hc
  have hcΦΨ : IsCompact (_root_.tsupport (α := E [⋀^Fin (p + q + 1)]→L[ℝ] ℝ) Φ.1) ∧
      IsCompact (_root_.tsupport (α := E [⋀^Fin (p + q + 1)]→L[ℝ] ℝ)
        ((-1 : ℝ) ^ p • Ψ).1) := by
    rcases hsupp with hcΦ | hcΨ
    · refine ⟨hcΦ, ?_⟩
      have heq : (-1 : ℝ) ^ p • Ψ = (Φ + (-1 : ℝ) ^ p • Ψ) + (-1 : ℝ) • Φ := by
        rw [neg_one_smul]; abel
      rw [heq]
      exact RoughForm.isCompact_tsupport_add hc_sum
        (hcΦ.of_isClosed_subset (_root_.isClosed_tsupport _) (RoughForm.tsupport_smul_subset _ Φ.1))
    · have hcΨ' : IsCompact (_root_.tsupport (α := E [⋀^Fin (p + q + 1)]→L[ℝ] ℝ)
          ((-1 : ℝ) ^ p • Ψ).1) :=
        hcΨ.of_isClosed_subset (_root_.isClosed_tsupport _) (RoughForm.tsupport_smul_subset _ Ψ.1)
      refine ⟨?_, hcΨ'⟩
      have heq : Φ = (Φ + (-1 : ℝ) ^ p • Ψ) + (-1 : ℝ) • ((-1 : ℝ) ^ p • Ψ) := by
        rw [neg_one_smul]; abel
      rw [heq]
      exact RoughForm.isCompact_tsupport_add hc_sum
        (hcΨ'.of_isClosed_subset (_root_.isClosed_tsupport _)
          (RoughForm.tsupport_smul_subset _ ((-1 : ℝ) ^ p • Ψ).1))
  have hzero : integralTopForm o (Φ + (-1 : ℝ) ^ p • Ψ).1 = 0 := by
    rw [← hdγ, mextDerivₗ_apply]
    exact integralTopForm_mextDeriv_eq_zero_of_disjoint_boundary o
      (γ.isSmoothForm.of_le (by simp)) hc hd
  rw [SmoothForm.add_toRoughForm,
    integralTopForm_add o (Φ.isSmoothForm.of_le bot_le)
      (((-1 : ℝ) ^ p • Ψ).isSmoothForm.of_le bot_le) hcΦΨ.1 hcΦΨ.2,
    Submodule.coe_smul, integralTopForm_smul] at hzero
  have hsq : (-1 : ℝ) ^ p * (-1 : ℝ) ^ p = 1 := by rw [← mul_pow]; norm_num
  linear_combination ((-1 : ℝ) ^ p) * hzero - integralTopForm o Ψ.1 * hsq

/-- **Covariant Stokes integration by parts for `pairWedge`**: on an oriented smooth manifold `M`
of dimension `p + q + 1`, if `pairWedge β α` has compact topological support disjoint from
`I.boundary M` and either pairing integrand has compact support, then
`∫_M pairWedge β (D_ω α) = -(-1) ^ p * ∫_M pairWedge (D*_ω β) α`. -/
theorem integralTopForm_pairWedge_extCovDeriv
    (o : Manifold.Orientation I M (Fin (p + q + 1))) (ω : Matrix ι ι (SmoothForm I M ℝ 1))
    (β : ι → SmoothForm I M ℝ p) (α : ι → SmoothForm I M ℝ q)
    (hc : IsCompact (_root_.tsupport (α := E [⋀^Fin (p + q)]→L[ℝ] ℝ) (pairWedge β α).1))
    (hd : Disjoint (_root_.tsupport (α := E [⋀^Fin (p + q)]→L[ℝ] ℝ) (pairWedge β α).1)
      (I.boundary M))
    (hsupp :
      IsCompact (_root_.tsupport (α := E [⋀^Fin (p + 1 + q)]→L[ℝ] ℝ)
        (pairWedge (dualExtCovDeriv ω β) α).1) ∨
      IsCompact (_root_.tsupport (α := E [⋀^Fin (p + (q + 1))]→L[ℝ] ℝ)
        (pairWedge β (extCovDeriv ω α)).1)) :
    integralTopForm o
        (LinearEquiv.cast (R := ℝ) (M := fun r : ℕ ↦ SmoothForm I M ℝ r)
          (show p + (q + 1) = p + q + 1 by omega) (pairWedge β (extCovDeriv ω α))).1 =
      -(-1 : ℝ) ^ p *
        integralTopForm o
          (LinearEquiv.cast (R := ℝ) (M := fun r : ℕ ↦ SmoothForm I M ℝ r)
            (show p + 1 + q = p + q + 1 by omega) (pairWedge (dualExtCovDeriv ω β) α)).1 := by
  refine integralTopForm_covariant_ibp_aux o (pairWedge β α) _ _ (mextDerivₗ_pairWedge ω β α) hc hd
    ?_
  rw [tsupport_cast_eq, tsupport_cast_eq]; exact hsupp

/-- Covariant Stokes integration by parts for `pairWedge` when each component `α i` is compactly
supported away from `I.boundary M`. -/
theorem integralTopForm_pairWedge_extCovDeriv_of_compactSupport_right
    (o : Manifold.Orientation I M (Fin (p + q + 1))) (ω : Matrix ι ι (SmoothForm I M ℝ 1))
    (β : ι → SmoothForm I M ℝ p) (α : ι → SmoothForm I M ℝ q)
    (hcα : ∀ i, IsCompact (_root_.tsupport (α := E [⋀^Fin q]→L[ℝ] ℝ) (α i).1))
    (hdα : ∀ i, Disjoint (_root_.tsupport (α := E [⋀^Fin q]→L[ℝ] ℝ) (α i).1) (I.boundary M)) :
    integralTopForm o
        (LinearEquiv.cast (R := ℝ) (M := fun r : ℕ ↦ SmoothForm I M ℝ r)
          (show p + (q + 1) = p + q + 1 by omega) (pairWedge β (extCovDeriv ω α))).1 =
      -(-1 : ℝ) ^ p *
        integralTopForm o
          (LinearEquiv.cast (R := ℝ) (M := fun r : ℕ ↦ SmoothForm I M ℝ r)
            (show p + 1 + q = p + q + 1 by omega) (pairWedge (dualExtCovDeriv ω β) α)).1 := by
  have hcU := isCompact_iUnion hcα
  exact integralTopForm_pairWedge_extCovDeriv o ω β α
    (hcU.of_isClosed_subset (_root_.isClosed_tsupport _) (tsupport_pairWedge_subset_right β α))
    ((disjoint_iUnion_left.mpr hdα).mono_left (tsupport_pairWedge_subset_right β α))
    (Or.inl (hcU.of_isClosed_subset (_root_.isClosed_tsupport _)
      (tsupport_pairWedge_subset_right (dualExtCovDeriv ω β) α)))

/-- **Covariant Stokes integration by parts for `traceWedge`**: on an oriented smooth manifold `M`
of dimension `p + q + 1`, if `traceWedge B A` has compact topological support disjoint from
`I.boundary M` and either trace integrand has compact support, then
`∫_M traceWedge B (D^End_ω A) = -(-1) ^ p * ∫_M traceWedge (D^End_ω B) A`. -/
theorem integralTopForm_traceWedge_endExtCovDeriv
    (o : Manifold.Orientation I M (Fin (p + q + 1))) (ω : Matrix ι ι (SmoothForm I M ℝ 1))
    (B : Matrix ι ι (SmoothForm I M ℝ p)) (A : Matrix ι ι (SmoothForm I M ℝ q))
    (hc : IsCompact (_root_.tsupport (α := E [⋀^Fin (p + q)]→L[ℝ] ℝ) (traceWedge B A).1))
    (hd : Disjoint (_root_.tsupport (α := E [⋀^Fin (p + q)]→L[ℝ] ℝ) (traceWedge B A).1)
      (I.boundary M))
    (hsupp :
      IsCompact (_root_.tsupport (α := E [⋀^Fin (p + 1 + q)]→L[ℝ] ℝ)
        (traceWedge (endExtCovDeriv ω B) A).1) ∨
      IsCompact (_root_.tsupport (α := E [⋀^Fin (p + (q + 1))]→L[ℝ] ℝ)
        (traceWedge B (endExtCovDeriv ω A)).1)) :
    integralTopForm o
        (LinearEquiv.cast (R := ℝ) (M := fun r : ℕ ↦ SmoothForm I M ℝ r)
          (show p + (q + 1) = p + q + 1 by omega) (traceWedge B (endExtCovDeriv ω A))).1 =
      -(-1 : ℝ) ^ p *
        integralTopForm o
          (LinearEquiv.cast (R := ℝ) (M := fun r : ℕ ↦ SmoothForm I M ℝ r)
            (show p + 1 + q = p + q + 1 by omega) (traceWedge (endExtCovDeriv ω B) A)).1 := by
  refine integralTopForm_covariant_ibp_aux o (traceWedge B A) _ _ (mextDerivₗ_traceWedge ω B A) hc
    hd ?_
  rw [tsupport_cast_eq, tsupport_cast_eq]; exact hsupp

/-- Covariant Stokes integration by parts for `traceWedge` when each entry `A j i` is compactly
supported away from `I.boundary M`. -/
theorem integralTopForm_traceWedge_endExtCovDeriv_of_compactSupport_right
    (o : Manifold.Orientation I M (Fin (p + q + 1))) (ω : Matrix ι ι (SmoothForm I M ℝ 1))
    (B : Matrix ι ι (SmoothForm I M ℝ p)) (A : Matrix ι ι (SmoothForm I M ℝ q))
    (hcA : ∀ i j, IsCompact (_root_.tsupport (α := E [⋀^Fin q]→L[ℝ] ℝ) (A j i).1))
    (hdA : ∀ i j, Disjoint (_root_.tsupport (α := E [⋀^Fin q]→L[ℝ] ℝ) (A j i).1)
      (I.boundary M)) :
    integralTopForm o
        (LinearEquiv.cast (R := ℝ) (M := fun r : ℕ ↦ SmoothForm I M ℝ r)
          (show p + (q + 1) = p + q + 1 by omega) (traceWedge B (endExtCovDeriv ω A))).1 =
      -(-1 : ℝ) ^ p *
        integralTopForm o
          (LinearEquiv.cast (R := ℝ) (M := fun r : ℕ ↦ SmoothForm I M ℝ r)
            (show p + 1 + q = p + q + 1 by omega) (traceWedge (endExtCovDeriv ω B) A)).1 := by
  have hcU := isCompact_iUnion fun i ↦ isCompact_iUnion (hcA i)
  have hdU : Disjoint (⋃ i, ⋃ j, _root_.tsupport (α := E [⋀^Fin q]→L[ℝ] ℝ) (A j i).1)
      (I.boundary M) :=
    disjoint_iUnion_left.mpr fun i ↦ disjoint_iUnion_left.mpr (hdA i)
  exact integralTopForm_traceWedge_endExtCovDeriv o ω B A
    (hcU.of_isClosed_subset (_root_.isClosed_tsupport _) (tsupport_traceWedge_subset_right B A))
    (hdU.mono_left (tsupport_traceWedge_subset_right B A))
    (Or.inl (hcU.of_isClosed_subset (_root_.isClosed_tsupport _)
      (tsupport_traceWedge_subset_right (endExtCovDeriv ω B) A)))

end CovariantStokes

end PairingLeibnizStokes

end PaperLib.CartanConnection
