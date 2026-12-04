module

public import PaperLib.Algebra.TransposedPoisson.Graded
public import PaperLib.AlgebraicGeometry.CalabiYau.TianTodorov.Defs
public import Mathlib.Algebra.Polynomial.Derivative
public import TauCeti.LinearAlgebra.ExteriorAlgebra.IntegerGrading

import PaperLib.AlgebraicGeometry.CalabiYau.TianTodorov.Unobstructedness
import TauCeti.LinearAlgebra.CliffordAlgebra.Contraction

/-!
# Polynomial--Exterior Differential Batalin--Vilkovisky Witness

This module constructs an explicit differential Batalin--Vilkovisky (dBV) algebra over an arbitrary
commutative ring `R`, together with non-vacuity and separation witnesses (reusing the canonical
Koszul graded-commutativity instance `TauCeti.instIsGradedCommutativeExteriorIntegerGrading` from
`PaperLib.Algebra.TransposedPoisson.Graded`):

- **Explicit polynomial--exterior dBV witness**: on `R[X] ᵍ⊗[R] ⋀_R(θ₀, θ₁, θ₂)` (`PolyExtBV R`),
  the operators `d = θ₂ ∂/∂X` (`polyExtBVDiff R`) and `Δ = (∂/∂X) ι_{θ₀}` (`polyExtBVOp R`) form a
  dBV algebra (`isDiffBVAlgebra_polyExtBV`) satisfying `HasDegreeFourDDelta`
  (`hasDegreeFourDDelta_polyExtBV`).
- **Non-vacuity and separation witnesses**: when `[Nontrivial R]`, `{X θ₁, θ₀ θ₂}_Δ = θ₁ θ₂ ≠ 0`,
  `θ₀ θ₂` is a nonzero divergence-free degree-`2` `d`-cocycle, `X θ₀ θ₁` violates both `Δ = 0` and
  `d = 0`, and `LinearMap.id` on `PolyExtBV R` fails `IsBVOperator`.

## Main declarations

- `TauCeti.PolyExtBV`, `TauCeti.polyExtBVGrading`, `TauCeti.polyExtDerivX`,
  `TauCeti.polyExtDerivX_def`, `TauCeti.polyExtDerivX_tmul`, `TauCeti.polyExtContract0`,
  `TauCeti.polyExtContract0_def`, `TauCeti.polyExtContract0_tmul`, `TauCeti.polyExtBVDiff`,
  `TauCeti.polyExtBVDiff_def`, `TauCeti.polyExtBVDiff_tmul`, `TauCeti.polyExtBVOp`,
  `TauCeti.polyExtBVOp_def`, `TauCeti.polyExtBVOp_tmul`.
- `TauCeti.isDiffBVAlgebra_polyExtBV`, `TauCeti.hasDegreeFourDDelta_polyExtBV`,
  `TauCeti.polyExtBV_tianTodorovBracket_witness`, `TauCeti.polyExtBV_cocycle_theta0_theta2`,
  `TauCeti.polyExtBV_exists_isFormalBTTDeformation`,
  `TauCeti.polyExtBV_non_cocycle_X_theta0_theta1`, `TauCeti.exists_nontrivial_not_isBVOperator`.
-/

@[expose] public section

open scoped TensorProduct Polynomial

namespace TauCeti

private lemma units_smul_mul_assoc {B : Type*} [Ring B] (u : ℤˣ) (x y : B) :
    (u • x) * y = u • (x * y) := by rcases Int.units_eq_one_or u with h | h <;> simp [h]

section PolyExtWitness

/-- The polynomial--exterior carrier `R[X] ᵍ⊗[R] ⋀_R(R³)` realizing the explicit differential
Batalin--Vilkovisky witness over an arbitrary commutative ring `R`. -/
abbrev PolyExtBV (R : Type*) [CommRing R] : Type _ :=
  trivialGrading R R[X] ᵍ⊗[R] TauCeti.ExteriorAlgebra.integerGrading R (Fin 3 → R)

/-- Total exterior-degree `ℤ`-grading on `PolyExtBV R` (`deg X = 0`, `deg θ_r = 1`). -/
noncomputable abbrev polyExtBVGrading (R : Type*) [CommRing R] :
    ℤ → Submodule R (PolyExtBV R) :=
  gradedTensorGrading (trivialGrading R R[X])
    (TauCeti.ExteriorAlgebra.integerGrading R (Fin 3 → R))

/-- Polynomial partial-derivative operator `∂/∂X ⊗ id` on `PolyExtBV R`. -/
noncomputable def polyExtDerivX (R : Type*) [CommRing R] :
    PolyExtBV R →ₗ[R] PolyExtBV R :=
  (GradedTensorProduct.of R (trivialGrading R R[X])
      (TauCeti.ExteriorAlgebra.integerGrading R (Fin 3 → R))).toLinearMap ∘ₗ
    TensorProduct.map Polynomial.derivative LinearMap.id ∘ₗ
    (GradedTensorProduct.of R (trivialGrading R R[X])
      (TauCeti.ExteriorAlgebra.integerGrading R (Fin 3 → R))).symm.toLinearMap

/-- Explicit definition of `polyExtDerivX`. -/
theorem polyExtDerivX_def (R : Type*) [CommRing R] :
    polyExtDerivX R =
      (GradedTensorProduct.of R (trivialGrading R R[X])
          (TauCeti.ExteriorAlgebra.integerGrading R (Fin 3 → R))).toLinearMap ∘ₗ
        TensorProduct.map Polynomial.derivative LinearMap.id ∘ₗ
        (GradedTensorProduct.of R (trivialGrading R R[X])
          (TauCeti.ExteriorAlgebra.integerGrading R (Fin 3 → R))).symm.toLinearMap := rfl

/-- Evaluation of `polyExtDerivX` on a pure graded tensor `p ᵍ⊗ₜ[R] w`. -/
@[simp, grind =]
theorem polyExtDerivX_tmul (R : Type*) [CommRing R] (p : R[X])
    (w : _root_.ExteriorAlgebra R (Fin 3 → R)) :
    polyExtDerivX R (p ᵍ⊗ₜ[R] w) = Polynomial.derivative p ᵍ⊗ₜ[R] w := by
  simp [polyExtDerivX, GradedTensorProduct.tmul]

/-- Interior contraction operator `id ⊗ ι_{θ₀}` on `PolyExtBV R`. -/
noncomputable def polyExtContract0 (R : Type*) [CommRing R] :
    PolyExtBV R →ₗ[R] PolyExtBV R :=
  (GradedTensorProduct.of R (trivialGrading R R[X])
      (TauCeti.ExteriorAlgebra.integerGrading R (Fin 3 → R))).toLinearMap ∘ₗ
    TensorProduct.map LinearMap.id
      (CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm R (Fin 3 → R)))
        ((Pi.basisFun R (Fin 3)).coord 0)) ∘ₗ
    (GradedTensorProduct.of R (trivialGrading R R[X])
      (TauCeti.ExteriorAlgebra.integerGrading R (Fin 3 → R))).symm.toLinearMap

/-- Explicit definition of `polyExtContract0`. -/
theorem polyExtContract0_def (R : Type*) [CommRing R] :
    polyExtContract0 R =
      (GradedTensorProduct.of R (trivialGrading R R[X])
          (TauCeti.ExteriorAlgebra.integerGrading R (Fin 3 → R))).toLinearMap ∘ₗ
        TensorProduct.map LinearMap.id
          (CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm R (Fin 3 → R)))
            ((Pi.basisFun R (Fin 3)).coord 0)) ∘ₗ
        (GradedTensorProduct.of R (trivialGrading R R[X])
          (TauCeti.ExteriorAlgebra.integerGrading R (Fin 3 → R))).symm.toLinearMap := rfl

/-- Evaluation of `polyExtContract0` on a pure graded tensor `p ᵍ⊗ₜ[R] w`. -/
@[simp, grind =]
theorem polyExtContract0_tmul (R : Type*) [CommRing R] (p : R[X])
    (w : _root_.ExteriorAlgebra R (Fin 3 → R)) :
    polyExtContract0 R (p ᵍ⊗ₜ[R] w) =
      p ᵍ⊗ₜ[R] CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm R (Fin 3 → R)))
        ((Pi.basisFun R (Fin 3)).coord 0) w := by
  simp [polyExtContract0, GradedTensorProduct.tmul]

/-- The degree-`+1` differential `d = θ₂ ∂/∂X` on `PolyExtBV R`. -/
noncomputable def polyExtBVDiff (R : Type*) [CommRing R] : PolyExtBV R →ₗ[R] PolyExtBV R :=
  (GradedTensorProduct.mulHom (trivialGrading R R[X])
      (TauCeti.ExteriorAlgebra.integerGrading R (Fin 3 → R))
      ((1 : R[X]) ᵍ⊗ₜ[R] _root_.ExteriorAlgebra.ι R (Pi.basisFun R (Fin 3) 2))) ∘ₗ
    polyExtDerivX R

/-- Explicit definition of `polyExtBVDiff`. -/
theorem polyExtBVDiff_def (R : Type*) [CommRing R] :
    polyExtBVDiff R =
      (GradedTensorProduct.mulHom (trivialGrading R R[X])
          (TauCeti.ExteriorAlgebra.integerGrading R (Fin 3 → R))
          ((1 : R[X]) ᵍ⊗ₜ[R] _root_.ExteriorAlgebra.ι R (Pi.basisFun R (Fin 3) 2))) ∘ₗ
        polyExtDerivX R := rfl

/-- Evaluation of `polyExtBVDiff` on a pure graded tensor `p ᵍ⊗ₜ[R] w`. -/
@[simp, grind =]
theorem polyExtBVDiff_tmul (R : Type*) [CommRing R] (p : R[X])
    (w : _root_.ExteriorAlgebra R (Fin 3 → R)) :
    polyExtBVDiff R (p ᵍ⊗ₜ[R] w) =
      Polynomial.derivative p ᵍ⊗ₜ[R]
        (_root_.ExteriorAlgebra.ι R (Pi.basisFun R (Fin 3) 2) * w) := by
  rw [polyExtBVDiff_def, LinearMap.comp_apply, polyExtDerivX_tmul,
    ← GradedTensorProduct.mul_def]
  have h1 : Polynomial.derivative p ∈ trivialGrading R R[X] 0 :=
    (mem_trivialGrading_iff R R[X]).mpr (Or.inl rfl)
  have hθ : _root_.ExteriorAlgebra.ι R (Pi.basisFun R (Fin 3) 2) ∈
      TauCeti.ExteriorAlgebra.integerGrading R (Fin 3 → R) 1 :=
    TauCeti.ExteriorAlgebra.ι_mem_integerGrading_one _
  rw [GradedTensorProduct.tmul_coe_mul_coe_tmul _ _ (1 : R[X]) ⟨_, hθ⟩
    ⟨Polynomial.derivative p, h1⟩ w, mul_zero, zpow_zero, one_smul, one_mul]

/-- The degree-`(-1)` Batalin--Vilkovisky divergence operator `Δ = (∂/∂X) ι_{θ₀}` on
`PolyExtBV R`. -/
noncomputable def polyExtBVOp (R : Type*) [CommRing R] : PolyExtBV R →ₗ[R] PolyExtBV R :=
  polyExtDerivX R ∘ₗ polyExtContract0 R

/-- Explicit definition of `polyExtBVOp`. -/
theorem polyExtBVOp_def (R : Type*) [CommRing R] :
    polyExtBVOp R = polyExtDerivX R ∘ₗ polyExtContract0 R := rfl

/-- Evaluation of `polyExtBVOp` on a pure graded tensor `p ᵍ⊗ₜ[R] w`. -/
@[simp, grind =]
theorem polyExtBVOp_tmul (R : Type*) [CommRing R] (p : R[X])
    (w : _root_.ExteriorAlgebra R (Fin 3 → R)) :
    polyExtBVOp R (p ᵍ⊗ₜ[R] w) =
      Polynomial.derivative p ᵍ⊗ₜ[R]
        CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm R (Fin 3 → R)))
          ((Pi.basisFun R (Fin 3)).coord 0) w := by
  simp [polyExtBVOp]

private theorem polyExt_tmul_neg (R : Type*) [CommRing R] (p : R[X])
    (w : _root_.ExteriorAlgebra R (Fin 3 → R)) :
    (p ᵍ⊗ₜ[R] (-w) : PolyExtBV R) = -(p ᵍ⊗ₜ[R] w) := by
  simpa using gradedTensor_tmul_smul (trivialGrading R R[X])
    (TauCeti.ExteriorAlgebra.integerGrading R (Fin 3 → R)) (-1 : R) p w

private theorem polyExt_tmul_mul_tmul (R : Type*) [CommRing R] {q : ℤ} (a a' : R[X])
    {b : _root_.ExteriorAlgebra R (Fin 3 → R)}
    (hb : b ∈ TauCeti.ExteriorAlgebra.integerGrading R (Fin 3 → R) q)
    (b' : _root_.ExteriorAlgebra R (Fin 3 → R)) :
    ((a ᵍ⊗ₜ[R] b) * (a' ᵍ⊗ₜ[R] b') : PolyExtBV R) = (a * a') ᵍ⊗ₜ[R] (b * b') := by
  have ha' : a' ∈ trivialGrading R R[X] 0 := (mem_trivialGrading_iff R R[X]).mpr (Or.inl rfl)
  rw [GradedTensorProduct.tmul_coe_mul_coe_tmul _ _ a ⟨b, hb⟩ ⟨a', ha'⟩ b',
    mul_zero, zpow_zero, one_smul]

private theorem polyExt_tmul_mem (R : Type*) [CommRing R] {q : ℤ} (p : R[X])
    {w : _root_.ExteriorAlgebra R (Fin 3 → R)}
    (hw : w ∈ TauCeti.ExteriorAlgebra.integerGrading R (Fin 3 → R) q) :
    (p ᵍ⊗ₜ[R] w : PolyExtBV R) ∈ polyExtBVGrading R q := by
  simpa only [polyExtBVGrading, zero_add] using
    tmul_mem_gradedTensorGrading (trivialGrading R R[X])
      (TauCeti.ExteriorAlgebra.integerGrading R (Fin 3 → R))
      ((mem_trivialGrading_iff R R[X]).mpr (Or.inl rfl)) hw

private noncomputable def polyExtCoord (R : Type*) [CommRing R] (n : ℕ) (s : Finset (Fin 3)) :
    PolyExtBV R →ₗ[R] R :=
  (TensorProduct.AlgebraTensorModule.rid R R R).toLinearMap ∘ₗ
    TensorProduct.map (Polynomial.lcoeff R n)
      (((Pi.basisFun R (Fin 3)).ExteriorAlgebra).coord s) ∘ₗ
    (GradedTensorProduct.of R (trivialGrading R R[X])
      (TauCeti.ExteriorAlgebra.integerGrading R (Fin 3 → R))).symm.toLinearMap

@[simp]
private theorem polyExtCoord_tmul (R : Type*) [CommRing R] (n : ℕ) (s : Finset (Fin 3))
    (p : R[X]) (w : _root_.ExteriorAlgebra R (Fin 3 → R)) :
    polyExtCoord R n s (p ᵍ⊗ₜ[R] w) =
      p.coeff n * (((Pi.basisFun R (Fin 3)).ExteriorAlgebra).coord s w) := by
  simp [polyExtCoord, GradedTensorProduct.tmul, mul_comm]

private theorem polyExt_one_tmul_basis_ne_zero (R : Type*) [CommRing R] [Nontrivial R]
    (s : Finset (Fin 3)) :
    ((1 : R[X]) ᵍ⊗ₜ[R] ((Pi.basisFun R (Fin 3)).ExteriorAlgebra s) : PolyExtBV R) ≠ 0 := by
  intro h0
  have hcoord := congrArg (polyExtCoord R 0 s) h0
  rw [polyExtCoord_tmul, LinearMap.map_zero, AddMonoidAlgebra.coeff_one_zero, one_mul,
    Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_eq_same] at hcoord
  exact one_ne_zero hcoord

private theorem polyExt_linearMap_leibniz (R : Type*) [CommRing R] {k : ℤ}
    {D : PolyExtBV R →ₗ[R] PolyExtBV R}
    (htmul : ∀ (q : ℤ) (a a' : R[X]) (b b' : _root_.ExteriorAlgebra R (Fin 3 → R)),
      b ∈ TauCeti.ExteriorAlgebra.integerGrading R (Fin 3 → R) q →
      D ((a ᵍ⊗ₜ[R] b) * (a' ᵍ⊗ₜ[R] b')) - D (a ᵍ⊗ₜ[R] b) * (a' ᵍ⊗ₜ[R] b') -
        (k * q).negOnePow • ((a ᵍ⊗ₜ[R] b) * D (a' ᵍ⊗ₜ[R] b')) = 0)
    {n : ℤ} {z : PolyExtBV R} (hz : z ∈ polyExtBVGrading R n) (y : PolyExtBV R) :
    D (z * y) = D z * y + (k * n).negOnePow • (z * D y) := by
  let mulP := GradedTensorProduct.mulHom (trivialGrading R R[X])
    (TauCeti.ExteriorAlgebra.integerGrading R (Fin 3 → R))
  have hmem : z ∈ LinearMap.ker
      (D ∘ₗ mulP.flip y - mulP.flip y ∘ₗ D - (k * n).negOnePow • mulP.flip (D y)) := by
    refine gradedTensorGrading_le (trivialGrading R R[X])
      (TauCeti.ExteriorAlgebra.integerGrading R (Fin 3 → R)) (fun _ a ha b hb ↦ ?_) hz
    rw [LinearMap.mem_ker]
    have hy : y ∈ (⊤ : Submodule R (PolyExtBV R)) := trivial
    rw [← gradedTensor_eq_top_of_tmul_mem (trivialGrading R R[X])
      (TauCeti.ExteriorAlgebra.integerGrading R (Fin 3 → R))
      (C := LinearMap.ker ((D ∘ₗ mulP (a ᵍ⊗ₜ[R] b)) - mulP (D (a ᵍ⊗ₜ[R] b)) -
        (k * n).negOnePow • (mulP (a ᵍ⊗ₜ[R] b) ∘ₗ D)))
      (fun _ _ a' ha' b' _ ↦ ?_)] at hy
    · simpa [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.flip_apply] using hy
    · rw [LinearMap.mem_ker]
      rcases (mem_trivialGrading_iff R R[X]).mp ha with rfl | rfl
      · rcases (mem_trivialGrading_iff R R[X]).mp ha' with rfl | rfl
        · simp only [sub_zero] at hb
          rcases Int.units_eq_one_or (k * n).negOnePow with hs | hs
          · simpa only [mulP, hs, one_smul, LinearMap.sub_apply, LinearMap.comp_apply,
              ← GradedTensorProduct.mul_def] using htmul n a a' b b' hb
          · simpa only [mulP, hs, Units.neg_smul, one_smul, LinearMap.sub_apply,
              LinearMap.neg_apply, LinearMap.comp_apply, ← GradedTensorProduct.mul_def] using
              htmul n a a' b b' hb
        · simp [mulP]
      · simp [mulP]
  have hmem' : D (z * y) - D z * y - (k * n).negOnePow • (z * D y) = 0 := by
    rcases Int.units_eq_one_or (k * n).negOnePow with hs | hs
    · simpa only [mulP, hs, one_smul, LinearMap.mem_ker, LinearMap.sub_apply,
        LinearMap.comp_apply, LinearMap.flip_apply, ← GradedTensorProduct.mul_def] using hmem
    · simpa only [mulP, hs, Units.neg_smul, one_smul, LinearMap.mem_ker, LinearMap.sub_apply,
        LinearMap.neg_apply, LinearMap.comp_apply, LinearMap.flip_apply,
        ← GradedTensorProduct.mul_def] using hmem
  calc
    D (z * y) = D (z * y) - (D (z * y) - D z * y - (k * n).negOnePow • (z * D y)) := by
      rw [hmem', sub_zero]
    _ = D z * y + (k * n).negOnePow • (z * D y) := by abel

private theorem isGradedDerivation_polyExtDerivX (R : Type*) [CommRing R] :
    IsGradedDerivation (polyExtBVGrading R) 0 (polyExtDerivX R) where
  map_mem {n z} hz := by
    refine gradedTensorGrading_le (trivialGrading R R[X])
      (TauCeti.ExteriorAlgebra.integerGrading R (Fin 3 → R))
      (C := (polyExtBVGrading R (n + 0)).comap (polyExtDerivX R)) (fun _ a ha b hb ↦ ?_) hz
    rw [Submodule.mem_comap, polyExtDerivX_tmul]
    rcases (mem_trivialGrading_iff R R[X]).mp ha with rfl | rfl
    · simpa using polyExt_tmul_mem R (Polynomial.derivative a) hb
    · simp
  leibniz {_ _} hz y := polyExt_linearMap_leibniz R (fun _ a a' b b' hb ↦ by
    rw [zero_mul, Int.negOnePow_zero, one_smul, polyExt_tmul_mul_tmul R a a' hb b',
      polyExtDerivX_tmul, polyExtDerivX_tmul, polyExtDerivX_tmul, Polynomial.derivative_mul,
      gradedTensor_add_tmul, polyExt_tmul_mul_tmul R (Polynomial.derivative a) a' hb b',
      polyExt_tmul_mul_tmul R a (Polynomial.derivative a') hb b']
    abel) hz y

private theorem isGradedDerivation_polyExtContract0 (R : Type*) [CommRing R] :
    IsGradedDerivation (polyExtBVGrading R) (-1) (polyExtContract0 R) where
  map_mem {n z} hz := by
    refine gradedTensorGrading_le (trivialGrading R R[X])
      (TauCeti.ExteriorAlgebra.integerGrading R (Fin 3 → R))
      (C := (polyExtBVGrading R (n + -1)).comap (polyExtContract0 R)) (fun p a ha b hb ↦ ?_) hz
    rw [Submodule.mem_comap, polyExtContract0_tmul]
    have hcb := TauCeti.ExteriorAlgebra.contractLeft_mem_integerGrading
      ((Pi.basisFun R (Fin 3)).coord 0) hb
    simpa only [show p + (n - p - 1) = n + -1 by ring] using
      tmul_mem_gradedTensorGrading _ _ ha hcb
  leibniz {_ _} hz y := polyExt_linearMap_leibniz R (fun q a a' b b' hb ↦ by
    have hcb := TauCeti.ExteriorAlgebra.contractLeft_mem_integerGrading
      ((Pi.basisFun R (Fin 3)).coord 0) hb
    have hsign : ((-1 : ℤ) * q).negOnePow = q.negOnePow := by
      rw [show (-1 : ℤ) * q = -q by ring, Int.negOnePow_neg]
    rw [hsign, polyExt_tmul_mul_tmul R a a' hb b', polyExtContract0_tmul, polyExtContract0_tmul,
      polyExtContract0_tmul, CliffordAlgebra.contractLeft_mul,
      TauCeti.ExteriorAlgebra.involute_of_mem_integerGrading hb, smul_mul_assoc,
      gradedTensor_tmul_add, polyExt_tmul_mul_tmul R a a' hcb b',
      polyExt_tmul_mul_tmul R a a' hb _]
    rcases Int.units_eq_one_or q.negOnePow with hq | hq
    · simp only [hq, one_smul]; abel
    · simp only [hq, Units.neg_smul, one_smul, polyExt_tmul_neg]; abel) hz y

/-- On `PolyExtBV R = R[X] ᵍ⊗[R] ⋀_R(R³)` over any `[CommRing R]`, `d = θ₂ ∂/∂X` and
`Δ = (∂/∂X) ι_{θ₀}` form a **differential Batalin--Vilkovisky `R`-algebra**. -/
theorem isDiffBVAlgebra_polyExtBV (R : Type*) [CommRing R] :
    IsDiffBVAlgebra (polyExtBVGrading R) (polyExtBVDiff R) (polyExtBVOp R) := by
  have hD₀ := isGradedDerivation_polyExtDerivX R
  have hD₁ := isGradedDerivation_polyExtContract0 R
  have hcomm : polyExtDerivX R ∘ₗ polyExtContract0 R = polyExtContract0 R ∘ₗ polyExtDerivX R :=
    gradedTensor_linearMap_ext (trivialGrading R R[X])
      (TauCeti.ExteriorAlgebra.integerGrading R (Fin 3 → R)) fun _ _ _ _ _ _ ↦ by
      simp [LinearMap.comp_apply]
  have hsq1 : polyExtContract0 R ∘ₗ polyExtContract0 R = 0 :=
    gradedTensor_linearMap_ext (trivialGrading R R[X])
      (TauCeti.ExteriorAlgebra.integerGrading R (Fin 3 → R)) fun _ _ _ _ _ _ ↦ by
      simp [LinearMap.comp_apply, CliffordAlgebra.contractLeft_contractLeft]
  have hBV : IsBVOperator (polyExtBVGrading R) (polyExtBVOp R) :=
    polyExtBVOp_def R ▸ isBVOperator_comp_of_comm hD₀ hD₁ hcomm hsq1
  let θ₂ : PolyExtBV R := (1 : R[X]) ᵍ⊗ₜ[R] _root_.ExteriorAlgebra.ι R (Pi.basisFun R (Fin 3) 2)
  have hθ2 : θ₂ ∈ polyExtBVGrading R 1 :=
    polyExt_tmul_mem R 1 (TauCeti.ExteriorAlgebra.ι_mem_integerGrading_one _)
  have hDG : IsDGAlgebra (polyExtBVGrading R) (polyExtBVDiff R) := by
    rw [isDGAlgebra_iff_isGradedDerivation_and_sq_zero]
    refine ⟨{ map_mem := fun {n z} hz ↦ ?_, leibniz := fun {n z} hz y ↦ ?_ }, fun z ↦ ?_⟩
    · rw [polyExtBVDiff_def, LinearMap.comp_apply, ← GradedTensorProduct.mul_def, add_comm n 1]
      exact SetLike.mul_mem_graded hθ2 (by simpa using hD₀.map_mem hz)
    · simp only [polyExtBVDiff_def, LinearMap.comp_apply, ← GradedTensorProduct.mul_def, one_mul]
      change θ₂ * polyExtDerivX R (z * y) = θ₂ * polyExtDerivX R z * y +
        n.negOnePow • (z * (θ₂ * polyExtDerivX R y))
      rw [hD₀.leibniz hz y, zero_mul, Int.negOnePow_zero, one_smul, mul_add,
        ← mul_assoc θ₂ (polyExtDerivX R z) y, ← mul_assoc θ₂ z (polyExtDerivX R y),
        IsGradedCommutative.mul_comm_of_mem_one_left hθ2 hz,
        units_smul_mul_assoc, mul_assoc z θ₂ (polyExtDerivX R y)]
    · have hz_top : z ∈ (⊤ : Submodule R (PolyExtBV R)) := trivial
      rw [← gradedTensor_eq_top_of_tmul_mem (trivialGrading R R[X])
        (TauCeti.ExteriorAlgebra.integerGrading R (Fin 3 → R))
        (C := LinearMap.ker (polyExtBVDiff R ∘ₗ polyExtBVDiff R))
        (fun _ _ _ _ _ _ ↦ by
          rw [LinearMap.mem_ker, LinearMap.comp_apply, polyExtBVDiff_tmul, polyExtBVDiff_tmul,
            ← mul_assoc, _root_.ExteriorAlgebra.ι_sq_zero, zero_mul, gradedTensor_tmul_zero])]
        at hz_top
      exact hz_top
  have hanti : polyExtBVDiff R ∘ₗ polyExtBVOp R + polyExtBVOp R ∘ₗ polyExtBVDiff R = 0 :=
    gradedTensor_linearMap_ext (trivialGrading R R[X])
      (TauCeti.ExteriorAlgebra.integerGrading R (Fin 3 → R)) fun _ _ _ _ _ _ ↦ by
      simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.zero_apply,
        polyExtBVOp_tmul, polyExtBVDiff_tmul, CliffordAlgebra.contractLeft_ι_mul]
      have hc02 : ((Pi.basisFun R (Fin 3)).coord 0) (Pi.basisFun R (Fin 3) 2) = 0 := by
        simp [Module.Basis.coord_apply]
      rw [hc02, zero_smul, zero_sub, polyExt_tmul_neg R, add_neg_cancel]
  exact ⟨⟨hDG, inferInstance⟩, hBV, hanti⟩

/-- `PolyExtBV R` vanishes in degree `4` (`⋀^4(R³) = 0`), hence satisfies the degree-`4`
`d Δ`-condition `HasDegreeFourDDelta` unconditionally over every `[CommRing R]`. -/
theorem hasDegreeFourDDelta_polyExtBV (R : Type*) [CommRing R] :
    HasDegreeFourDDelta (polyExtBVGrading R) (polyExtBVDiff R) (polyExtBVOp R) := by
  intro w hw _
  have hw0 : w = 0 := by
    have hbot : polyExtBVGrading R 4 = ⊥ := eq_bot_iff.mpr <|
      gradedTensorGrading_le (trivialGrading R R[X])
        (TauCeti.ExteriorAlgebra.integerGrading R (Fin 3 → R)) fun _ a ha b hb ↦ by
        rcases (mem_trivialGrading_iff R R[X]).mp ha with rfl | rfl
        · simp only [sub_zero] at hb
          change b ∈ TauCeti.ExteriorAlgebra.integerGrading R (Fin 3 → R) (4 : ℕ) at hb
          rw [TauCeti.ExteriorAlgebra.integerGrading_natCast] at hb
          have hcard34 : Nat.card (Fin 3) < 4 := by simp
          have : Subsingleton (⋀[R]^4 (Fin 3 → R)) :=
            exteriorPower.subsingleton_of_span_eq_top_of_card_lt (Pi.basisFun R (Fin 3))
              (Pi.basisFun R (Fin 3)).span_eq 4 hcard34
          have hb0 : b = 0 :=
            congrArg Subtype.val (Subsingleton.elim (⟨b, hb⟩ : ⋀[R]^4 (Fin 3 → R)) 0)
          rw [hb0, gradedTensor_tmul_zero]
          exact Submodule.zero_mem _
        · simp
    exact (Submodule.eq_bot_iff _).mp hbot w hw
  exact ⟨0, zero_mem _, by rw [hw0, map_zero, map_zero]⟩

/-- **Nonzero Tian--Todorov bracket witness on `PolyExtBV R`**: `{X θ₁, θ₀ θ₂}_Δ = θ₁ θ₂`, which
is nonzero whenever `[Nontrivial R]`. -/
theorem polyExtBV_tianTodorovBracket_witness (R : Type*) [CommRing R] [Nontrivial R] :
    let b := Pi.basisFun R (Fin 3)
    let u : PolyExtBV R := Polynomial.X ᵍ⊗ₜ[R] _root_.ExteriorAlgebra.ι R (b 1)
    let v : PolyExtBV R := (1 : R[X]) ᵍ⊗ₜ[R]
      (_root_.ExteriorAlgebra.ι R (b 0) * _root_.ExteriorAlgebra.ι R (b 2))
    let w : PolyExtBV R := (1 : R[X]) ᵍ⊗ₜ[R]
      (_root_.ExteriorAlgebra.ι R (b 1) * _root_.ExteriorAlgebra.ι R (b 2))
    tianTodorovBracket (polyExtBVGrading R) (polyExtBVOp R) u v = w ∧ w ≠ 0 := by
  intro b u v w
  have hb1 : _root_.ExteriorAlgebra.ι R (b 1) ∈
      TauCeti.ExteriorAlgebra.integerGrading R (Fin 3 → R) 1 :=
    TauCeti.ExteriorAlgebra.ι_mem_integerGrading_one (b 1)
  have hu : u ∈ polyExtBVGrading R 1 := polyExt_tmul_mem R Polynomial.X hb1
  have hc0 : (b.coord 0) (b 0) = 1 := by simp [b, Module.Basis.coord_apply]
  have hc1 : (b.coord 0) (b 1) = 0 := by simp [b, Module.Basis.coord_apply]
  have hc2 : (b.coord 0) (b 2) = 0 := by simp [b, Module.Basis.coord_apply]
  have hΔu : polyExtBVOp R u = 0 := by
    change polyExtBVOp R (Polynomial.X ᵍ⊗ₜ[R] _root_.ExteriorAlgebra.ι R (b 1)) = 0
    rw [polyExtBVOp_tmul, CliffordAlgebra.contractLeft_ι, hc1, map_zero, gradedTensor_tmul_zero]
  have hΔv : polyExtBVOp R v = 0 := by
    change polyExtBVOp R ((1 : R[X]) ᵍ⊗ₜ[R] _) = 0
    rw [polyExtBVOp_tmul, Polynomial.derivative_one, gradedTensor_zero_tmul]
  have huv : u * v = Polynomial.X ᵍ⊗ₜ[R]
      (_root_.ExteriorAlgebra.ι R (b 1) *
        (_root_.ExteriorAlgebra.ι R (b 0) * _root_.ExteriorAlgebra.ι R (b 2))) := by
    simpa [u, v] using polyExt_tmul_mul_tmul R Polynomial.X 1 hb1 _
  have hbr : tianTodorovBracket (polyExtBVGrading R) (polyExtBVOp R) u v = w := by
    rw [tianTodorovBracket_apply_of_mem hu, hΔu, hΔv, zero_mul, smul_zero, mul_zero,
      sub_zero, sub_zero, Int.negOnePow_one, Units.neg_smul, one_smul, huv, polyExtBVOp_tmul,
      Polynomial.derivative_X, CliffordAlgebra.contractLeft_ι_mul, hc1, zero_smul, zero_sub,
      CliffordAlgebra.contractLeft_ι_mul, hc0, one_smul,
      CliffordAlgebra.contractLeft_ι, hc2, RingHom.map_zero, mul_zero, sub_zero,
      polyExt_tmul_neg R, neg_neg]
  refine ⟨hbr, ?_⟩
  change ((1 : R[X]) ᵍ⊗ₜ[R] _) ≠ 0
  rw [(TauCeti.ExteriorAlgebra.basis_pair b (by decide : (1 : Fin 3) < 2)).symm]
  exact polyExt_one_tmul_basis_ne_zero R {1, 2}

/-- **Positive divergence-free `d`-cocycle witness**: `θ₀ θ₂ ∈ polyExtBVGrading R 2` is nonzero
when `[Nontrivial R]` and satisfies `d(θ₀ θ₂) = 0` and `Δ(θ₀ θ₂) = 0`. -/
theorem polyExtBV_cocycle_theta0_theta2 (R : Type*) [CommRing R] [Nontrivial R] :
    let b := Pi.basisFun R (Fin 3)
    let γ₁ : PolyExtBV R := (1 : R[X]) ᵍ⊗ₜ[R]
      (_root_.ExteriorAlgebra.ι R (b 0) * _root_.ExteriorAlgebra.ι R (b 2))
    γ₁ ∈ polyExtBVGrading R 2 ∧ γ₁ ≠ 0 ∧
      polyExtBVDiff R γ₁ = 0 ∧ polyExtBVOp R γ₁ = 0 := by
  intro b γ₁
  have hmem : γ₁ ∈ polyExtBVGrading R 2 := polyExt_tmul_mem R 1 <| by
    simpa using SetLike.mul_mem_graded
      (TauCeti.ExteriorAlgebra.ι_mem_integerGrading_one (b 0))
      (TauCeti.ExteriorAlgebra.ι_mem_integerGrading_one (b 2))
  have hne : γ₁ ≠ 0 := by
    change ((1 : R[X]) ᵍ⊗ₜ[R] _) ≠ 0
    rw [(TauCeti.ExteriorAlgebra.basis_pair b (by decide : (0 : Fin 3) < 2)).symm]
    exact polyExt_one_tmul_basis_ne_zero R {0, 2}
  exact ⟨hmem, hne, by simp [γ₁], by simp [γ₁]⟩

/-- **Non-vacuity witness for the algebraic Bogomolov--Tian--Todorov theorem**: over any
nontrivial commutative ring `R` with `IsUnit (6 : R)`, the nonzero divergence-free degree-`2`
`d`-cocycle `θ₀ θ₂` on `PolyExtBV R` extends via `exists_isFormalBTTDeformation_of_isUnit_six`
to an all-order formal Maurer--Cartan deformation `γ` with `γ 1 = θ₀ θ₂` and `γ 1 ≠ 0`. -/
theorem polyExtBV_exists_isFormalBTTDeformation (R : Type*) [CommRing R] [Nontrivial R]
    (h6 : IsUnit (6 : R)) :
    let b := Pi.basisFun R (Fin 3)
    let γ₁ : PolyExtBV R := (1 : R[X]) ᵍ⊗ₜ[R]
      (_root_.ExteriorAlgebra.ι R (b 0) * _root_.ExteriorAlgebra.ι R (b 2))
    let _ : Invertible (2 : R) :=
      (isUnit_of_mul_isUnit_left ((show (2 : R) * 3 = 6 by ring).symm ▸ h6)).invertible
    ∃ γ : ℕ → PolyExtBV R,
      IsFormalBTTDeformation (polyExtBVGrading R) (polyExtBVDiff R) (polyExtBVOp R) γ₁ γ ∧
        γ 1 = γ₁ ∧ γ 1 ≠ 0 := by
  intro b γ₁
  obtain ⟨hmem, hne, hd, hΔ⟩ := polyExtBV_cocycle_theta0_theta2 R
  obtain ⟨γ, hγ⟩ :=
    (isDiffBVAlgebra_polyExtBV R).exists_isFormalBTTDeformation_of_isUnit_six h6
      (hasDegreeFourDDelta_polyExtBV R) hmem hd hΔ
  exact ⟨γ, hγ, hγ.2.1, hγ.2.1.symm ▸ hne⟩

/-- **Negative degree-`2` separation witness**: `X θ₀ θ₁ ∈ polyExtBVGrading R 2` violates both
`Δ = 0` and `d = 0` whenever `[Nontrivial R]`. -/
theorem polyExtBV_non_cocycle_X_theta0_theta1 (R : Type*) [CommRing R] [Nontrivial R] :
    let b := Pi.basisFun R (Fin 3)
    let η : PolyExtBV R := Polynomial.X ᵍ⊗ₜ[R]
      (_root_.ExteriorAlgebra.ι R (b 0) * _root_.ExteriorAlgebra.ι R (b 1))
    η ∈ polyExtBVGrading R 2 ∧ polyExtBVOp R η ≠ 0 ∧ polyExtBVDiff R η ≠ 0 := by
  intro b η
  have hmem : η ∈ polyExtBVGrading R 2 := polyExt_tmul_mem R Polynomial.X <| by
    simpa using SetLike.mul_mem_graded
      (TauCeti.ExteriorAlgebra.ι_mem_integerGrading_one (b 0))
      (TauCeti.ExteriorAlgebra.ι_mem_integerGrading_one (b 1))
  refine ⟨hmem, ?_, ?_⟩
  · have hc0 : (b.coord 0) (b 0) = 1 := by simp [b, Module.Basis.coord_apply]
    have hc1 : (b.coord 0) (b 1) = 0 := by simp [b, Module.Basis.coord_apply]
    change polyExtBVOp R (Polynomial.X ᵍ⊗ₜ[R] _) ≠ 0
    rw [polyExtBVOp_tmul, Polynomial.derivative_X, CliffordAlgebra.contractLeft_ι_mul,
      hc0, one_smul, CliffordAlgebra.contractLeft_ι, hc1, RingHom.map_zero, mul_zero, sub_zero,
      ← TauCeti.ExteriorAlgebra.basis_singleton b 1]
    exact polyExt_one_tmul_basis_ne_zero R {1}
  · change polyExtBVDiff R (Polynomial.X ᵍ⊗ₜ[R] _) ≠ 0
    rw [polyExtBVDiff_tmul, Polynomial.derivative_X]
    have hswap : _root_.ExteriorAlgebra.ι R (b 2) *
        (_root_.ExteriorAlgebra.ι R (b 0) * _root_.ExteriorAlgebra.ι R (b 1)) =
        b.ExteriorAlgebra ({0, 1, 2} : Finset (Fin 3)) := by
      rw [(TauCeti.ExteriorAlgebra.basis_pair b (by decide : (0 : Fin 3) < 1)).symm,
        TauCeti.ExteriorAlgebra.ι_mul_basis,
        ite_eq_right_iff.mpr fun h2 ↦
          absurd h2 (by decide : (2 : Fin 3) ∉ ({0, 1} : Finset (Fin 3))),
        TauCeti.ExteriorAlgebra.basisEraseSign_eq_neg_one_pow_card_filter_lt]
      have hcard : (Finset.filter (fun j : Fin 3 ↦ j < 2)
          (insert 2 ({0, 1} : Finset (Fin 3)))).card = 2 := by decide
      have hins : insert (2 : Fin 3) ({0, 1} : Finset (Fin 3)) = {0, 1, 2} := by decide
      rw [hcard, sq, neg_one_mul, neg_neg, one_smul, hins]
    rw [hswap]
    exact polyExt_one_tmul_basis_ne_zero R {0, 1, 2}

/-- **Non-tautology witness for `IsBVOperator`**: over every nontrivial commutative ring `R`, the
identity endomorphism on `PolyExtBV R` fails `IsBVOperator`. -/
theorem exists_nontrivial_not_isBVOperator (R : Type*) [CommRing R] [Nontrivial R] :
    Nontrivial (PolyExtBV R) ∧
      ¬ IsBVOperator (polyExtBVGrading R) (LinearMap.id : PolyExtBV R →ₗ[R] PolyExtBV R) := by
  have h1 : ((1 : PolyExtBV R) : PolyExtBV R) ≠ 0 := by
    have hone : (1 : PolyExtBV R) = (1 : R[X]) ᵍ⊗ₜ[R] (1 : _root_.ExteriorAlgebra R (Fin 3 → R)) :=
      rfl
    have hext1 : (1 : _root_.ExteriorAlgebra R (Fin 3 → R)) =
        (Pi.basisFun R (Fin 3)).ExteriorAlgebra ∅ := by
      simp [Module.Basis.exteriorAlgebra_eq_prod_map_sort]
    rw [hone, hext1]
    exact polyExt_one_tmul_basis_ne_zero R ∅
  exact ⟨⟨1, 0, h1⟩, fun hBV ↦ h1 hBV.map_one⟩

end PolyExtWitness

end TauCeti
