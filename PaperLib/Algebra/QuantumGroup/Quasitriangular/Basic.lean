module

public import PaperLib.RingTheory.TensorProduct.LegEmbedding
public import Mathlib.RingTheory.Bialgebra.Equiv
public import Mathlib.RingTheory.HopfAlgebra.Basic

import Mathlib.RingTheory.HopfAlgebra.Convolution
import Mathlib.RingTheory.HopfAlgebra.TensorProduct
import TauCeti.Algebra.Bialgebra.TensorProduct

/-!
# Quasitriangular Bialgebras and Universal $R$-Matrices

We formalize general universal $R$-matrices (`Bialgebra.IsUniversalRMatrix`,
`Bialgebra.UniversalRMatrix`), Sweedler leg units (`leg12Unit`, `leg13Unit`, `leg23Unit`),
Drinfeld's algebraic quantum Yang–Baxter equation (`yang_baxter`), monodromy centrality on
coproducts (`monodromy_mul_comul`), counit normalization (`lid_rTensor_counit_rElem`,
`rid_lTensor_counit_rElem`), opposite universal $R$-matrices (`symmOp`), surjective pushforward
(`mapOfSurjective`), bialgebra-equivalence transport (`congr`), trivial cocommutative
$R$-matrices (`trivialOfCocomm`), and Hopf antipode inversion identities
(`rTensor_antipode_rElem`, `lTensor_antipode_invElem`, `map_antipode_rElem`,
`map_antipode_invElem`).

## Main declarations

- `Bialgebra.IsUniversalRMatrix`, `Bialgebra.isUniversalRMatrix_iff`, `Bialgebra.UniversalRMatrix`.
- `Bialgebra.UniversalRMatrix.yang_baxter`, `Bialgebra.UniversalRMatrix.monodromy_mul_comul`,
  `Bialgebra.UniversalRMatrix.lid_rTensor_counit_rElem`, `Bialgebra.UniversalRMatrix.symmOp`,
  `Bialgebra.UniversalRMatrix.mapOfSurjective`, `Bialgebra.UniversalRMatrix.congr`,
  `Bialgebra.isUniversalRMatrix_one_iff`, `Bialgebra.UniversalRMatrix.trivialOfCocomm`.
- `Bialgebra.UniversalRMatrix.rTensor_antipode_rElem`,
  `Bialgebra.UniversalRMatrix.lTensor_antipode_invElem`,
  `Bialgebra.UniversalRMatrix.map_antipode_rElem`,
  `Bialgebra.UniversalRMatrix.map_antipode_invElem`.
-/

@[expose] public section
open scoped TensorProduct
open PaperLib.Algebra.TensorProduct
  (include12 include13 include23 includeThird commute_include12_includeThird)

namespace Bialgebra
section Definitions
variable {R B : Type*} [CommSemiring R] [Semiring B] [Bialgebra R B]

/-- Predicate asserting that `r : (B ⊗[R] B)ˣ` is a universal $R$-matrix on `B`. -/
def IsUniversalRMatrix (r : (B ⊗[R] B)ˣ) : Prop :=
  (∀ x : B, _root_.TensorProduct.comm R B B (Coalgebra.comul x) * r.val =
      r.val * Coalgebra.comul x) ∧
    Algebra.TensorProduct.assoc R R R B B B
        ((Algebra.TensorProduct.map (Bialgebra.comulAlgHom R B) (AlgHom.id R B)) r.val) =
      include13 B r.val * include23 B r.val ∧
    (Algebra.TensorProduct.map (AlgHom.id R B) (Bialgebra.comulAlgHom R B)) r.val =
      include13 B r.val * include12 B r.val

/-- Characterization of `Bialgebra.IsUniversalRMatrix` by quasi-cocommutativity and hexagons. -/
@[simp, grind =] theorem isUniversalRMatrix_iff (r : (B ⊗[R] B)ˣ) : IsUniversalRMatrix r ↔
    (∀ x : B, _root_.TensorProduct.comm R B B (Coalgebra.comul x) * r.val =
        r.val * Coalgebra.comul x) ∧
      Algebra.TensorProduct.assoc R R R B B B
          ((Algebra.TensorProduct.map (Bialgebra.comulAlgHom R B) (AlgHom.id R B)) r.val) =
        include13 B r.val * include23 B r.val ∧
      (Algebra.TensorProduct.map (AlgHom.id R B) (Bialgebra.comulAlgHom R B)) r.val =
        include13 B r.val * include12 B r.val := Iff.rfl

variable (R B) in
/-- Bundled universal $R$-matrix (quasitriangular structure) on an `R`-bialgebra `B`. -/
@[ext] structure UniversalRMatrix where
  /-- Underlying invertible element `ℛ ∈ (B ⊗[R] B)ˣ`. -/
  rUnit : (B ⊗[R] B)ˣ
  /-- Quasi-cocommutativity: `Δᵒᵖ(x) * ℛ = ℛ * Δ(x)` for every `x : B`. -/
  comulOp_mul_eq (x : B) :
    _root_.TensorProduct.comm R B B (Coalgebra.comul x) * rUnit.val = rUnit.val * Coalgebra.comul x
  /-- Left hexagon coproduct law in `B ⊗[R] (B ⊗[R] B)`. -/
  comul_left : Algebra.TensorProduct.assoc R R R B B B
      ((Algebra.TensorProduct.map (Bialgebra.comulAlgHom R B) (AlgHom.id R B)) rUnit.val) =
    include13 B rUnit.val * include23 B rUnit.val
  /-- Right hexagon coproduct law in `B ⊗[R] (B ⊗[R] B)`. -/
  comul_right : (Algebra.TensorProduct.map (AlgHom.id R B) (Bialgebra.comulAlgHom R B)) rUnit.val =
    include13 B rUnit.val * include12 B rUnit.val

namespace UniversalRMatrix
/-- Construct a bundled `UniversalRMatrix R B` from a unit satisfying `IsUniversalRMatrix`. -/
def ofIsUniversalRMatrix (r : (B ⊗[R] B)ˣ) (hr : IsUniversalRMatrix r) : UniversalRMatrix R B :=
  ⟨r, hr.1, hr.2.1, hr.2.2⟩

/-- The underlying unit of `ofIsUniversalRMatrix r hr` is `r`. -/
@[simp, grind =] theorem ofIsUniversalRMatrix_rUnit (r : (B ⊗[R] B)ˣ)
    (hr : IsUniversalRMatrix r) : (ofIsUniversalRMatrix r hr).rUnit = r := rfl

/-- The underlying unit of any bundled `UniversalRMatrix` satisfies `IsUniversalRMatrix`. -/
theorem isUniversalRMatrix_rUnit (𝓡 : UniversalRMatrix R B) : IsUniversalRMatrix 𝓡.rUnit :=
  ⟨𝓡.comulOp_mul_eq, 𝓡.comul_left, 𝓡.comul_right⟩

/-- Underlying tensor element `ℛ ∈ B ⊗[R] B` of a universal $R$-matrix. -/
def rElem (𝓡 : UniversalRMatrix R B) : B ⊗[R] B := 𝓡.rUnit.val

/-- Underlying inverse tensor element `ℛ⁻¹ ∈ B ⊗[R] B` of a universal $R$-matrix. -/
def invElem (𝓡 : UniversalRMatrix R B) : B ⊗[R] B := (𝓡.rUnit⁻¹).val

/-- Equational definition of `UniversalRMatrix.rElem`. -/
theorem rElem_def (𝓡 : UniversalRMatrix R B) : 𝓡.rElem = 𝓡.rUnit.val := rfl

/-- Equational definition of `UniversalRMatrix.invElem`. -/
theorem invElem_def (𝓡 : UniversalRMatrix R B) : 𝓡.invElem = (𝓡.rUnit⁻¹).val := rfl

/-- Underlying tensor element of `ofIsUniversalRMatrix r hr`. -/
@[simp, grind =] theorem rElem_ofIsUniversalRMatrix (r : (B ⊗[R] B)ˣ)
    (hr : IsUniversalRMatrix r) : (ofIsUniversalRMatrix r hr).rElem = r.val := rfl

/-- Underlying inverse tensor element of `ofIsUniversalRMatrix r hr`. -/
@[simp, grind =] theorem invElem_ofIsUniversalRMatrix (r : (B ⊗[R] B)ˣ)
    (hr : IsUniversalRMatrix r) : (ofIsUniversalRMatrix r hr).invElem = (r⁻¹).val := rfl

/-- Right inverse identity `ℛ * ℛ⁻¹ = 1` in `B ⊗[R] B`. -/
@[simp, grind =] theorem rElem_mul_invElem (𝓡 : UniversalRMatrix R B) : 𝓡.rElem * 𝓡.invElem = 1 :=
  𝓡.rUnit.val_inv

/-- Left inverse identity `ℛ⁻¹ * ℛ = 1` in `B ⊗[R] B`. -/
@[simp, grind =] theorem invElem_mul_rElem (𝓡 : UniversalRMatrix R B) : 𝓡.invElem * 𝓡.rElem = 1 :=
  𝓡.rUnit.inv_val

/-- Quasi-cocommutativity on `rElem`: `τ(Δ(x)) * ℛ = ℛ * Δ(x)` for all `x : B`. -/
theorem comulOp_mul_rElem (𝓡 : UniversalRMatrix R B) (x : B) :
    _root_.TensorProduct.comm R B B (Coalgebra.comul x) * 𝓡.rElem =
      𝓡.rElem * Coalgebra.comul x := 𝓡.comulOp_mul_eq x

/-- Conjugation form of quasi-cocommutativity: `τ(Δ(x)) = ℛ * Δ(x) * ℛ⁻¹`. -/
theorem comulOp_eq_conj (𝓡 : UniversalRMatrix R B) (x : B) :
    _root_.TensorProduct.comm R B B (Coalgebra.comul x) = 𝓡.rElem * Coalgebra.comul x * 𝓡.invElem :=
  by rw [← 𝓡.comulOp_mul_rElem x, mul_assoc, 𝓡.rElem_mul_invElem, mul_one]

/-- Inverse quasi-cocommutativity: `Δ(x) * ℛ⁻¹ = ℛ⁻¹ * τ(Δ(x))` for all `x : B`. -/
theorem comul_mul_invElem (𝓡 : UniversalRMatrix R B) (x : B) :
    Coalgebra.comul x * 𝓡.invElem = 𝓡.invElem * _root_.TensorProduct.comm R B B (Coalgebra.comul x)
    := (Units.mul_right_inj 𝓡.rUnit).mp <| by
  change 𝓡.rElem * (Coalgebra.comul x * 𝓡.invElem) =
    𝓡.rElem * (𝓡.invElem * _root_.TensorProduct.comm R B B (Coalgebra.comul x))
  rw [← mul_assoc, ← 𝓡.comulOp_mul_rElem x, mul_assoc, 𝓡.rElem_mul_invElem, mul_one,
    ← mul_assoc, 𝓡.rElem_mul_invElem, one_mul]

/-- Left hexagon coproduct law stated in terms of `𝓡.rElem`. -/
theorem comul_left_rElem (𝓡 : UniversalRMatrix R B) : Algebra.TensorProduct.assoc R R R B B B
    ((Algebra.TensorProduct.map (Bialgebra.comulAlgHom R B) (AlgHom.id R B)) 𝓡.rElem) =
    include13 B 𝓡.rElem * include23 B 𝓡.rElem :=
  𝓡.comul_left

/-- Right hexagon coproduct law stated in terms of `𝓡.rElem`. -/
theorem comul_right_rElem (𝓡 : UniversalRMatrix R B) :
    (Algebra.TensorProduct.map (AlgHom.id R B) (Bialgebra.comulAlgHom R B)) 𝓡.rElem =
      include13 B 𝓡.rElem * include12 B 𝓡.rElem :=
  𝓡.comul_right

/-- First-two-leg unit `ℛ₁₂ = ι₁₂(ℛ) ∈ (B ⊗[R] (B ⊗[R] B))ˣ`. -/
def leg12Unit (𝓡 : UniversalRMatrix R B) : (B ⊗[R] (B ⊗[R] B))ˣ :=
  Units.map (include12 B (R := R) (A := B) (B := B)).toMonoidHom 𝓡.rUnit

/-- Outer-two-leg unit `ℛ₁₃ = ι₁₃(ℛ) ∈ (B ⊗[R] (B ⊗[R] B))ˣ`. -/
def leg13Unit (𝓡 : UniversalRMatrix R B) : (B ⊗[R] (B ⊗[R] B))ˣ :=
  Units.map (include13 B (R := R) (A := B) (C := B)).toMonoidHom 𝓡.rUnit

/-- Last-two-leg unit `ℛ₂₃ = ι₂₃(ℛ) ∈ (B ⊗[R] (B ⊗[R] B))ˣ`. -/
def leg23Unit (𝓡 : UniversalRMatrix R B) : (B ⊗[R] (B ⊗[R] B))ˣ :=
  Units.map (include23 B (R := R) (B := B) (C := B)).toMonoidHom 𝓡.rUnit

/-- Coercion of `𝓡.leg12Unit` to `B ⊗[R] (B ⊗[R] B)` is `include12 B 𝓡.rElem`. -/
@[simp, grind =] theorem coe_leg12Unit (𝓡 : UniversalRMatrix R B) :
    (𝓡.leg12Unit : B ⊗[R] (B ⊗[R] B)) = include12 B 𝓡.rElem := rfl

/-- Coercion of `𝓡.leg13Unit` to `B ⊗[R] (B ⊗[R] B)` is `include13 B 𝓡.rElem`. -/
@[simp, grind =] theorem coe_leg13Unit (𝓡 : UniversalRMatrix R B) :
    (𝓡.leg13Unit : B ⊗[R] (B ⊗[R] B)) = include13 B 𝓡.rElem := rfl

/-- Coercion of `𝓡.leg23Unit` to `B ⊗[R] (B ⊗[R] B)` is `include23 B 𝓡.rElem`. -/
@[simp, grind =] theorem coe_leg23Unit (𝓡 : UniversalRMatrix R B) :
    (𝓡.leg23Unit : B ⊗[R] (B ⊗[R] B)) = include23 B 𝓡.rElem := rfl

/-- Coercion of `𝓡.leg12Unit⁻¹` to `B ⊗[R] (B ⊗[R] B)` is `include12 B 𝓡.invElem`. -/
@[simp, grind =] theorem coe_inv_leg12Unit (𝓡 : UniversalRMatrix R B) :
    ((𝓡.leg12Unit⁻¹ : (B ⊗[R] (B ⊗[R] B))ˣ) : B ⊗[R] (B ⊗[R] B)) =
      include12 B 𝓡.invElem := rfl

/-- Coercion of `𝓡.leg13Unit⁻¹` to `B ⊗[R] (B ⊗[R] B)` is `include13 B 𝓡.invElem`. -/
@[simp, grind =] theorem coe_inv_leg13Unit (𝓡 : UniversalRMatrix R B) :
    ((𝓡.leg13Unit⁻¹ : (B ⊗[R] (B ⊗[R] B))ˣ) : B ⊗[R] (B ⊗[R] B)) =
      include13 B 𝓡.invElem := rfl

/-- Coercion of `𝓡.leg23Unit⁻¹` to `B ⊗[R] (B ⊗[R] B)` is `include23 B 𝓡.invElem`. -/
@[simp, grind =] theorem coe_inv_leg23Unit (𝓡 : UniversalRMatrix R B) :
    ((𝓡.leg23Unit⁻¹ : (B ⊗[R] (B ⊗[R] B))ˣ) : B ⊗[R] (B ⊗[R] B)) =
      include23 B 𝓡.invElem := rfl

/-- Left hexagon coproduct law on `ℛ⁻¹`: `α((Δ ⊗ id)(ℛ⁻¹)) = ℛ₂₃⁻¹ * ℛ₁₃⁻¹`. -/
theorem comul_left_invElem (𝓡 : UniversalRMatrix R B) : Algebra.TensorProduct.assoc R R R B B B
    ((Algebra.TensorProduct.map (Bialgebra.comulAlgHom R B) (AlgHom.id R B)) 𝓡.invElem) =
    include23 B 𝓡.invElem * include13 B 𝓡.invElem := by
  let Φ := (Algebra.TensorProduct.assoc R R R B B B).toAlgHom.comp
    (Algebra.TensorProduct.map (Bialgebra.comulAlgHom R B) (AlgHom.id R B))
  have h := congrArg (fun u : (B ⊗[R] (B ⊗[R] B))ˣ ↦ Units.val u⁻¹)
    (Units.ext 𝓡.comul_left : Units.map Φ.toMonoidHom 𝓡.rUnit = 𝓡.leg13Unit * 𝓡.leg23Unit)
  rwa [← map_inv, mul_inv_rev] at h

/-- Right hexagon coproduct law on `ℛ⁻¹`: `(id ⊗ Δ)(ℛ⁻¹) = ℛ₁₂⁻¹ * ℛ₁₃⁻¹`. -/
theorem comul_right_invElem (𝓡 : UniversalRMatrix R B) :
    (Algebra.TensorProduct.map (AlgHom.id R B) (Bialgebra.comulAlgHom R B)) 𝓡.invElem =
      include12 B 𝓡.invElem * include13 B 𝓡.invElem :=
  by
  let Ψ := Algebra.TensorProduct.map (AlgHom.id R B) (Bialgebra.comulAlgHom R B)
  have h := congrArg (fun u : (B ⊗[R] (B ⊗[R] B))ˣ ↦ Units.val u⁻¹)
    (Units.ext 𝓡.comul_right : Units.map Ψ.toMonoidHom 𝓡.rUnit = 𝓡.leg13Unit * 𝓡.leg12Unit)
  rwa [← map_inv, mul_inv_rev] at h

/-- Flipped tensor unit `ℛ₂₁ = τ(ℛ) ∈ (B ⊗[R] B)ˣ`. -/
def flipUnit (𝓡 : UniversalRMatrix R B) : (B ⊗[R] B)ˣ :=
  Units.map (Algebra.TensorProduct.comm R B B).toAlgHom.toMonoidHom 𝓡.rUnit

/-- Coercion of `𝓡.flipUnit` to `B ⊗[R] B` is `τ(ℛ)`. -/
@[simp, grind =] theorem coe_flipUnit (𝓡 : UniversalRMatrix R B) :
    (𝓡.flipUnit : B ⊗[R] B) = _root_.TensorProduct.comm R B B 𝓡.rElem := rfl

/-- Coercion of `𝓡.flipUnit⁻¹` to `B ⊗[R] B` is `τ(ℛ⁻¹)`. -/
@[simp, grind =] theorem coe_inv_flipUnit (𝓡 : UniversalRMatrix R B) :
    ((𝓡.flipUnit⁻¹ : (B ⊗[R] B)ˣ) : B ⊗[R] B) = _root_.TensorProduct.comm R B B 𝓡.invElem := rfl

/-- Monodromy unit `𝒬 = ℛ₂₁ * ℛ ∈ (B ⊗[R] B)ˣ`. -/
def monodromyUnit (𝓡 : UniversalRMatrix R B) : (B ⊗[R] B)ˣ := 𝓡.flipUnit * 𝓡.rUnit

/-- Equational definition of `UniversalRMatrix.monodromyUnit`. -/
theorem monodromyUnit_def (𝓡 : UniversalRMatrix R B) : 𝓡.monodromyUnit = 𝓡.flipUnit * 𝓡.rUnit := rfl

/-- Coercion of `𝓡.monodromyUnit` to `B ⊗[R] B` is `τ(ℛ) * ℛ`. -/
@[simp, grind =] theorem coe_monodromyUnit (𝓡 : UniversalRMatrix R B) :
    (𝓡.monodromyUnit : B ⊗[R] B) = _root_.TensorProduct.comm R B B 𝓡.rElem * 𝓡.rElem := rfl

/-- Coercion of `𝓡.monodromyUnit⁻¹` to `B ⊗[R] B` is `ℛ⁻¹ * τ(ℛ⁻¹)`. -/
@[simp, grind =] theorem coe_inv_monodromyUnit (𝓡 : UniversalRMatrix R B) :
    ((𝓡.monodromyUnit⁻¹ : (B ⊗[R] B)ˣ) : B ⊗[R] B) =
      𝓡.invElem * _root_.TensorProduct.comm R B B 𝓡.invElem := by
  rw [monodromyUnit_def, mul_inv_rev, Units.val_mul, coe_inv_flipUnit, invElem_def]

/-- A universal $R$-matrix `𝓡` is **triangular** if `𝓡.flipUnit * 𝓡.rUnit = 1`. -/
def IsTriangular (𝓡 : UniversalRMatrix R B) : Prop := 𝓡.flipUnit * 𝓡.rUnit = 1

/-- Characterization of `UniversalRMatrix.IsTriangular` as `𝓡.flipUnit * 𝓡.rUnit = 1`. -/
@[simp, grind =] theorem isTriangular_iff (𝓡 : UniversalRMatrix R B) :
    𝓡.IsTriangular ↔ 𝓡.flipUnit * 𝓡.rUnit = 1 := Iff.rfl

/-- Triangularity is equivalent to `𝓡.flipUnit = 𝓡.rUnit⁻¹`. -/
theorem isTriangular_iff_flipUnit_eq_inv (𝓡 : UniversalRMatrix R B) :
    𝓡.IsTriangular ↔ 𝓡.flipUnit = 𝓡.rUnit⁻¹ := mul_eq_one_iff_eq_inv

/-- Triangularity in `B ⊗[R] B`: `τ(ℛ) * ℛ = 1`. -/
theorem isTriangular_iff_comm_rElem_mul_rElem (𝓡 : UniversalRMatrix R B) :
    𝓡.IsTriangular ↔ _root_.TensorProduct.comm R B B 𝓡.rElem * 𝓡.rElem = 1 := by
  rw [isTriangular_iff, Units.ext_iff, Units.val_mul, coe_flipUnit, Units.val_one, rElem_def]

/-- Algebraic quantum Yang–Baxter equation in `B ⊗[R] (B ⊗[R] B)`. -/
theorem yang_baxter_elem (𝓡 : UniversalRMatrix R B) :
    include12 B 𝓡.rElem * include13 B 𝓡.rElem *
        include23 B 𝓡.rElem =
      include23 B 𝓡.rElem * include13 B 𝓡.rElem *
        include12 B 𝓡.rElem := by
  let Δop := (Algebra.TensorProduct.comm R B B).toAlgHom.comp (Bialgebra.comulAlgHom R B)
  let Φ := (Algebra.TensorProduct.assoc R R R B B B).toAlgHom.comp
    (Algebra.TensorProduct.map (Bialgebra.comulAlgHom R B) (AlgHom.id R B))
  let Ψ := (Algebra.TensorProduct.assoc R R R B B B).toAlgHom.comp
    (Algebra.TensorProduct.map Δop (AlgHom.id R B))
  let i12 : B ⊗[R] B →ₐ[R] B ⊗[R] (B ⊗[R] B) := include12 B
  have hintertwine : Ψ 𝓡.rElem * i12 𝓡.rElem = i12 𝓡.rElem * Φ 𝓡.rElem :=
    LinearMap.congr_fun (_root_.TensorProduct.ext' fun x y ↦ by
      have ha (w : B ⊗[R] B) : Algebra.TensorProduct.assoc R R R B B B (w ⊗ₜ[R] y) =
          i12 w * includeThird R B B y := by
        induction w using _root_.TensorProduct.inductionOn with
        | tmul _ _ => simp [i12]
        | add u v hu hv => rw [_root_.TensorProduct.add_tmul, map_add, map_add, add_mul, hu, hv]
      change Ψ (x ⊗ₜ[R] y) * i12 𝓡.rElem = i12 𝓡.rElem * Φ (x ⊗ₜ[R] y)
      rw [show Ψ (x ⊗ₜ[R] y) = i12 (_root_.TensorProduct.comm R B B (Coalgebra.comul x)) *
            includeThird R B B y from ha _,
        show Φ (x ⊗ₜ[R] y) = i12 (Coalgebra.comul x) *
            includeThird R B B y from ha _,
        mul_assoc, (commute_include12_includeThird 𝓡.rElem y).symm.eq,
        ← mul_assoc, ← map_mul, 𝓡.comulOp_mul_rElem, map_mul, mul_assoc] :
      LinearMap.mulRight R (i12 𝓡.rElem) ∘ₗ Ψ.toLinearMap =
        LinearMap.mulLeft R (i12 𝓡.rElem) ∘ₗ Φ.toLinearMap) 𝓡.rElem
  let τ12 := PaperLib.AlgHom.leg12 B (Algebra.TensorProduct.comm R B B).toAlgHom
  have hΦR : Φ 𝓡.rElem = _ := 𝓡.comul_left_rElem
  have hΨR : Ψ 𝓡.rElem = include23 B 𝓡.rElem *
      include13 B 𝓡.rElem := by
    rw [show Ψ = τ12.comp Φ from Algebra.TensorProduct.ext' fun _ _ ↦ by
      simp [Ψ, Φ, τ12, Δop, PaperLib.AlgHom.leg12_def], AlgHom.comp_apply, hΦR, map_mul]
    exact congrArg₂ (· * ·)
      (AlgHom.congr_fun (Algebra.TensorProduct.ext' fun _ _ ↦ rfl :
        τ12.comp (include13 B) = include23 B) 𝓡.rElem)
      (AlgHom.congr_fun (Algebra.TensorProduct.ext' fun _ _ ↦ rfl :
        τ12.comp (include23 B) = include13 B) 𝓡.rElem)
  have hmain := hintertwine.symm; rw [hΦR, hΨR] at hmain; simpa only [mul_assoc] using hmain

/-- Algebraic quantum Yang–Baxter equation in `(B ⊗[R] (B ⊗[R] B))ˣ`. -/
theorem yang_baxter (𝓡 : UniversalRMatrix R B) :
    𝓡.leg12Unit * 𝓡.leg13Unit * 𝓡.leg23Unit = 𝓡.leg23Unit * 𝓡.leg13Unit * 𝓡.leg12Unit :=
  Units.ext 𝓡.yang_baxter_elem

/-- Inverse quantum Yang–Baxter equation in `(B ⊗[R] (B ⊗[R] B))ˣ`. -/
theorem yang_baxter_inv (𝓡 : UniversalRMatrix R B) :
    𝓡.leg23Unit⁻¹ * 𝓡.leg13Unit⁻¹ * 𝓡.leg12Unit⁻¹ =
      𝓡.leg12Unit⁻¹ * 𝓡.leg13Unit⁻¹ * 𝓡.leg23Unit⁻¹ := by
  simpa only [mul_inv_rev, mul_assoc] using congrArg Inv.inv 𝓡.yang_baxter

/-- Inverse quantum Yang–Baxter equation in `B ⊗[R] (B ⊗[R] B)`. -/
theorem yang_baxter_inv_elem (𝓡 : UniversalRMatrix R B) :
    include23 B 𝓡.invElem * include13 B 𝓡.invElem *
        include12 B 𝓡.invElem =
      include12 B 𝓡.invElem * include13 B 𝓡.invElem *
        include23 B 𝓡.invElem := congrArg Units.val 𝓡.yang_baxter_inv

/-- Flipped quasi-cocommutativity: `Δ(x) * τ(ℛ) = τ(ℛ) * τ(Δ(x))` for every `x : B`. -/
theorem comul_mul_comm_rElem (𝓡 : UniversalRMatrix R B) (x : B) :
    Coalgebra.comul x * _root_.TensorProduct.comm R B B 𝓡.rElem =
      _root_.TensorProduct.comm R B B 𝓡.rElem * _root_.TensorProduct.comm R B B (Coalgebra.comul x)
    := by
  have h := congrArg (Algebra.TensorProduct.comm R B B) (𝓡.comulOp_mul_rElem x)
  rw [map_mul, map_mul] at h
  change _root_.TensorProduct.comm R B B (_root_.TensorProduct.comm R B B (Coalgebra.comul x)) *
      _root_.TensorProduct.comm R B B 𝓡.rElem = _root_.TensorProduct.comm R B B 𝓡.rElem *
      _root_.TensorProduct.comm R B B (Coalgebra.comul x) at h
  rwa [_root_.TensorProduct.comm_comm] at h

/-- The monodromy element `𝒬 = τ(ℛ) * ℛ` commutes with `Δ(x)` for every `x : B`. -/
theorem monodromy_mul_comul (𝓡 : UniversalRMatrix R B) (x : B) :
    (𝓡.monodromyUnit : B ⊗[R] B) * Coalgebra.comul x =
      Coalgebra.comul x * (𝓡.monodromyUnit : B ⊗[R] B) := by
  rw [coe_monodromyUnit, mul_assoc, ← 𝓡.comulOp_mul_rElem x, ← mul_assoc,
    ← 𝓡.comul_mul_comm_rElem x, mul_assoc]

/-- The inverse monodromy element `𝒬⁻¹` commutes with `Δ(x)` for every `x : B`. -/
theorem monodromy_inv_mul_comul (𝓡 : UniversalRMatrix R B) (x : B) :
    ((𝓡.monodromyUnit⁻¹ : (B ⊗[R] B)ˣ) : B ⊗[R] B) * Coalgebra.comul x =
      Coalgebra.comul x * ((𝓡.monodromyUnit⁻¹ : (B ⊗[R] B)ˣ) : B ⊗[R] B) :=
  (Commute.units_inv_left (𝓡.monodromy_mul_comul x)).eq

/-- Coproduct formula for `ν⁻¹` when `(ℛ₂₁ * ℛ) * Δ(ν) = ν ⊗ ν`:
`Δ(ν⁻¹) = (ℛ₂₁ * ℛ) * (ν⁻¹ ⊗ ν⁻¹)`. -/
theorem comul_inv_eq_monodromy_mul (𝓡 : UniversalRMatrix R B) (ν : Bˣ)
    (hν_comul : (𝓡.monodromyUnit : B ⊗[R] B) * Coalgebra.comul (R := R) (ν : B) =
      (ν : B) ⊗ₜ[R] (ν : B)) :
    Coalgebra.comul (R := R) ((ν⁻¹ : Bˣ) : B) =
      (𝓡.monodromyUnit : B ⊗[R] B) * (((ν⁻¹ : Bˣ) : B) ⊗ₜ[R] ((ν⁻¹ : Bˣ) : B)) := by
  let Δν : (B ⊗[R] B)ˣ := Units.map (Bialgebra.comulAlgHom R B).toMonoidHom ν
  refine (Units.mul_right_inj Δν).mp ?_
  change Coalgebra.comul (ν : B) * Coalgebra.comul ((ν⁻¹ : Bˣ) : B) =
    Coalgebra.comul (ν : B) *
      ((𝓡.monodromyUnit : B ⊗[R] B) * (((ν⁻¹ : Bˣ) : B) ⊗ₜ[R] ((ν⁻¹ : Bˣ) : B)))
  rw [← Bialgebra.comul_mul, Units.mul_inv, Bialgebra.comul_one, ← mul_assoc,
    ← 𝓡.monodromy_mul_comul, hν_comul, Algebra.TensorProduct.tmul_mul_tmul,
    Units.mul_inv, Algebra.TensorProduct.one_def]

private lemma projectRight_eq_lid (z : B ⊗[R] B) :
    TauCeti.Bialgebra.TensorProduct.projectRight (R := R) z =
      _root_.TensorProduct.lid R B (Coalgebra.counit.rTensor B z) := by
  induction z using _root_.TensorProduct.inductionOn with
  | tmul _ _ => simp
  | add u v hu hv => simp [map_add, hu, hv]

private lemma projectLeft_eq_rid (z : B ⊗[R] B) :
    TauCeti.Bialgebra.TensorProduct.projectLeft (R := R) z =
      _root_.TensorProduct.rid R B (Coalgebra.counit.lTensor B z) := by
  induction z using _root_.TensorProduct.inductionOn with
  | tmul _ _ => simp
  | add u v hu hv => simp [map_add, hu, hv]

/-- Left counit normalization: `λ_B((ε ⊗ id_B)(ℛ)) = 1_B`. -/
@[simp, grind =] theorem lid_rTensor_counit_rElem (𝓡 : UniversalRMatrix R B) :
    _root_.TensorProduct.lid R B (Coalgebra.counit.rTensor B 𝓡.rElem) = 1 := by
  let pR : B ⊗[R] B →ₐ[R] B := (TauCeti.Bialgebra.TensorProduct.projectRight (R := R)).toAlgHom
  let Λ₁ : B ⊗[R] (B ⊗[R] B) →ₐ[R] B ⊗[R] B :=
    (TauCeti.Bialgebra.TensorProduct.projectRight (R := R) (H₁ := B) (H₂ := B ⊗[R] B)).toAlgHom
  have hstep := congrArg Λ₁ 𝓡.comul_left_rElem; rw [map_mul] at hstep
  have hL : Λ₁ (Algebra.TensorProduct.assoc R R R B B B
      ((Algebra.TensorProduct.map (Bialgebra.comulAlgHom R B) (AlgHom.id R B)) 𝓡.rElem)) =
      𝓡.rElem := AlgHom.congr_fun (Algebra.TensorProduct.ext' fun x y ↦ by
    have hw (w : B ⊗[R] B) : Λ₁ (Algebra.TensorProduct.assoc R R R B B B (w ⊗ₜ[R] y)) =
        pR w ⊗ₜ[R] y := by
      induction w using _root_.TensorProduct.inductionOn with
      | tmul _ _ => simp [Λ₁, pR, _root_.TensorProduct.smul_tmul']
      | add u v hu hv => simp [_root_.TensorProduct.add_tmul, map_add, hu, hv]
    have hc : pR (Coalgebra.comul (R := R) x) = x := by
      rw [show pR _ = _ from projectRight_eq_lid _, Coalgebra.rTensor_counit_comul,
        _root_.TensorProduct.lid_tmul, one_smul]
    exact (hw (Coalgebra.comul x)).trans (congrArg (· ⊗ₜ[R] y) hc) :
    Λ₁.comp ((Algebra.TensorProduct.assoc R R R B B B).toAlgHom.comp
      (Algebra.TensorProduct.map (Bialgebra.comulAlgHom R B) (AlgHom.id R B))) =
      AlgHom.id R (B ⊗[R] B)) 𝓡.rElem
  have h13 : Λ₁ (include13 B 𝓡.rElem) = 1 ⊗ₜ[R] pR 𝓡.rElem :=
    AlgHom.congr_fun (Algebra.TensorProduct.ext' fun _ _ ↦ by simp [Λ₁, pR] :
      Λ₁.comp (include13 B) =
        Algebra.TensorProduct.includeRight.comp pR) 𝓡.rElem
  have h23 : Λ₁ (include23 B 𝓡.rElem) = 𝓡.rElem :=
    AlgHom.congr_fun (Algebra.TensorProduct.ext' fun _ _ ↦ by simp [Λ₁] :
      Λ₁.comp (include23 B) = AlgHom.id R (B ⊗[R] B)) 𝓡.rElem
  rw [hL, h13, h23] at hstep
  simpa [pR, ← projectRight_eq_lid] using congrArg pR
    ((Units.mul_left_inj 𝓡.rUnit).mp (by rw [one_mul]; exact hstep.symm) :
      (1 : B) ⊗ₜ[R] pR 𝓡.rElem = 1)

/-- Right counit normalization: `ρ_B((id_B ⊗ ε)(ℛ)) = 1_B`. -/
@[simp, grind =] theorem rid_lTensor_counit_rElem (𝓡 : UniversalRMatrix R B) :
    _root_.TensorProduct.rid R B (Coalgebra.counit.lTensor B 𝓡.rElem) = 1 := by
  let pL : B ⊗[R] B →ₐ[R] B := (TauCeti.Bialgebra.TensorProduct.projectLeft (R := R)).toAlgHom
  let Λ₃ := Algebra.TensorProduct.map (AlgHom.id R B) pL
  have hstep := congrArg Λ₃ 𝓡.comul_right_rElem; rw [map_mul] at hstep
  have hR : Λ₃ ((Algebra.TensorProduct.map (AlgHom.id R B) (Bialgebra.comulAlgHom R B)) 𝓡.rElem) =
      𝓡.rElem := AlgHom.congr_fun (Algebra.TensorProduct.ext' fun x y ↦ by
    have hc : pL (Coalgebra.comul (R := R) y) = y := by
      rw [show pL _ = _ from projectLeft_eq_rid _, Coalgebra.lTensor_counit_comul,
        _root_.TensorProduct.rid_tmul, one_smul]
    exact congrArg (x ⊗ₜ[R] ·) hc :
    Λ₃.comp (Algebra.TensorProduct.map (AlgHom.id R B) (Bialgebra.comulAlgHom R B)) =
      AlgHom.id R (B ⊗[R] B)) 𝓡.rElem
  have h13 : Λ₃ (include13 B 𝓡.rElem) = pL 𝓡.rElem ⊗ₜ[R] 1 :=
    AlgHom.congr_fun (Algebra.TensorProduct.ext' fun _ _ ↦ by
      simp [Λ₃, pL, _root_.TensorProduct.smul_tmul'] :
      Λ₃.comp (include13 B) =
        Algebra.TensorProduct.includeLeft.comp pL) 𝓡.rElem
  have h12 : Λ₃ (include12 B 𝓡.rElem) = 𝓡.rElem :=
    AlgHom.congr_fun (Algebra.TensorProduct.ext' fun _ _ ↦ by simp [Λ₃, pL] :
      Λ₃.comp (include12 B) = AlgHom.id R (B ⊗[R] B)) 𝓡.rElem
  rw [hR, h13, h12] at hstep
  simpa [pL, ← projectLeft_eq_rid] using congrArg pL
    ((Units.mul_left_inj 𝓡.rUnit).mp (by rw [one_mul]; exact hstep.symm) :
      pL 𝓡.rElem ⊗ₜ[R] (1 : B) = 1)

/-- Left counit normalization on `ℛ⁻¹`: `λ_B((ε ⊗ id_B)(ℛ⁻¹)) = 1_B`. -/
@[simp, grind =] theorem lid_rTensor_counit_invElem (𝓡 : UniversalRMatrix R B) :
    _root_.TensorProduct.lid R B (Coalgebra.counit.rTensor B 𝓡.invElem) = 1 := by
  have h1 : TauCeti.Bialgebra.TensorProduct.projectRight (R := R) 𝓡.rElem = 1 :=
    (projectRight_eq_lid 𝓡.rElem).trans 𝓡.lid_rTensor_counit_rElem
  rw [← projectRight_eq_lid]
  calc TauCeti.Bialgebra.TensorProduct.projectRight (R := R) 𝓡.invElem
      = TauCeti.Bialgebra.TensorProduct.projectRight (R := R) 𝓡.rElem *
          TauCeti.Bialgebra.TensorProduct.projectRight (R := R) 𝓡.invElem := by rw [h1, one_mul]
    _ = 1 := by rw [← map_mul, 𝓡.rElem_mul_invElem, map_one]

/-- Right counit normalization on `ℛ⁻¹`: `ρ_B((id_B ⊗ ε)(ℛ⁻¹)) = 1_B`. -/
@[simp, grind =] theorem rid_lTensor_counit_invElem (𝓡 : UniversalRMatrix R B) :
    _root_.TensorProduct.rid R B (Coalgebra.counit.lTensor B 𝓡.invElem) = 1 := by
  have h1 : TauCeti.Bialgebra.TensorProduct.projectLeft (R := R) 𝓡.rElem = 1 :=
    (projectLeft_eq_rid 𝓡.rElem).trans 𝓡.rid_lTensor_counit_rElem
  rw [← projectLeft_eq_rid]
  calc TauCeti.Bialgebra.TensorProduct.projectLeft (R := R) 𝓡.invElem
      = TauCeti.Bialgebra.TensorProduct.projectLeft (R := R) 𝓡.rElem *
          TauCeti.Bialgebra.TensorProduct.projectLeft (R := R) 𝓡.invElem := by rw [h1, one_mul]
    _ = 1 := by rw [← map_mul, 𝓡.rElem_mul_invElem, map_one]

/-- Opposite universal $R$-matrix `ℛᵒᵖ = ℛ₂₁⁻¹ = τ(ℛ⁻¹)` on `B`. -/
def symmOp (𝓡 : UniversalRMatrix R B) : UniversalRMatrix R B where
  rUnit := 𝓡.flipUnit⁻¹
  comulOp_mul_eq x := by
    have h := congrArg (Algebra.TensorProduct.comm R B B) (𝓡.comul_mul_invElem x)
    rw [map_mul, map_mul] at h
    change _root_.TensorProduct.comm R B B (Coalgebra.comul x) *
        _root_.TensorProduct.comm R B B 𝓡.invElem = _root_.TensorProduct.comm R B B 𝓡.invElem *
        _root_.TensorProduct.comm R B B (_root_.TensorProduct.comm R B B (Coalgebra.comul x)) at h
    rwa [_root_.TensorProduct.comm_comm] at h
  comul_left := by
    let α := Algebra.TensorProduct.assoc R R R B B B
    let τ := (Algebra.TensorProduct.comm R B B).toAlgHom
    let C123 := α.toAlgHom.comp (Algebra.TensorProduct.comm R B (B ⊗[R] B)).toAlgHom
    have h := congrArg C123 𝓡.comul_right_invElem; rw [map_mul] at h
    exact (AlgHom.congr_fun (Algebra.TensorProduct.ext' fun _ _ ↦ rfl :
        C123.comp (Algebra.TensorProduct.map (AlgHom.id R B) (Bialgebra.comulAlgHom R B)) =
          (α.toAlgHom.comp (Algebra.TensorProduct.map (Bialgebra.comulAlgHom R B)
            (AlgHom.id R B))).comp τ) 𝓡.invElem).symm.trans (h.trans (congrArg₂ (· * ·)
        (AlgHom.congr_fun (Algebra.TensorProduct.ext' fun _ _ ↦ rfl :
          C123.comp (include12 B) =
            (include13 B).comp τ) 𝓡.invElem)
        (AlgHom.congr_fun (Algebra.TensorProduct.ext' fun _ _ ↦ rfl :
          C123.comp (include13 B) =
            (include23 B).comp τ) 𝓡.invElem)))
  comul_right := by
    let α := Algebra.TensorProduct.assoc R R R B B B
    let τ := (Algebra.TensorProduct.comm R B B).toAlgHom
    let C312 := (Algebra.TensorProduct.comm R (B ⊗[R] B) B).toAlgHom.comp α.symm.toAlgHom
    have hC : C312.comp (α.toAlgHom.comp (Algebra.TensorProduct.map (Bialgebra.comulAlgHom R B)
        (AlgHom.id R B))) = (Algebra.TensorProduct.map (AlgHom.id R B)
        (Bialgebra.comulAlgHom R B)).comp τ := Algebra.TensorProduct.ext' fun a b ↦ by
      change (Algebra.TensorProduct.comm R (B ⊗[R] B) B)
          (α.symm (α (Coalgebra.comul a ⊗ₜ[R] b))) = b ⊗ₜ[R] Coalgebra.comul a
      rw [AlgEquiv.symm_apply_apply]; rfl
    have h := congrArg C312 𝓡.comul_left_invElem; rw [map_mul] at h
    exact (AlgHom.congr_fun hC 𝓡.invElem).symm.trans (h.trans (congrArg₂ (· * ·)
      (AlgHom.congr_fun (Algebra.TensorProduct.ext' fun _ _ ↦ rfl :
        C312.comp (include23 B) =
          (include13 B).comp τ) 𝓡.invElem)
      (AlgHom.congr_fun (Algebra.TensorProduct.ext' fun _ _ ↦ rfl :
        C312.comp (include13 B) =
          (include12 B).comp τ) 𝓡.invElem)))

/-- The underlying unit of `𝓡.symmOp` is `𝓡.flipUnit⁻¹`. -/
@[simp, grind =] theorem symmOp_rUnit (𝓡 : UniversalRMatrix R B) : 𝓡.symmOp.rUnit = 𝓡.flipUnit⁻¹ :=
  rfl

/-- The underlying tensor element of `𝓡.symmOp` is `τ(ℛ⁻¹)`. -/
@[simp, grind =] theorem symmOp_rElem (𝓡 : UniversalRMatrix R B) :
    𝓡.symmOp.rElem = _root_.TensorProduct.comm R B B 𝓡.invElem := rfl

/-- The underlying inverse tensor element of `𝓡.symmOp` is `τ(ℛ)`. -/
@[simp, grind =] theorem symmOp_invElem (𝓡 : UniversalRMatrix R B) :
    𝓡.symmOp.invElem = _root_.TensorProduct.comm R B B 𝓡.rElem := by
  change ((𝓡.flipUnit⁻¹)⁻¹ : (B ⊗[R] B)ˣ).val = _root_.TensorProduct.comm R B B 𝓡.rElem
  rw [inv_inv, coe_flipUnit]

/-- Taking the opposite universal $R$-matrix twice recovers `ℛ`: `(ℛᵒᵖ)ᵒᵖ = ℛ`. -/
@[simp, grind =] theorem symmOp_symmOp (𝓡 : UniversalRMatrix R B) : 𝓡.symmOp.symmOp = 𝓡 := by
  ext1; apply Units.ext; change _root_.TensorProduct.comm R B B 𝓡.symmOp.invElem = 𝓡.rElem
  rw [symmOp_invElem, _root_.TensorProduct.comm_comm]

/-- A universal $R$-matrix `ℛ` is triangular if and only if `ℛᵒᵖ = ℛ`. -/
theorem isTriangular_iff_symmOp_eq_self (𝓡 : UniversalRMatrix R B) :
    𝓡.IsTriangular ↔ 𝓡.symmOp = 𝓡 := by
  rw [isTriangular_iff_flipUnit_eq_inv, UniversalRMatrix.ext_iff, symmOp_rUnit]
  exact ⟨fun h ↦ by rw [h, inv_inv], fun h ↦ inv_inj.mp (by simpa using h)⟩

/-- Pushforward of a universal $R$-matrix along a surjective `R`-bialgebra homomorphism. -/
def mapOfSurjective {B' : Type*} [Semiring B'] [Bialgebra R B'] (𝓡 : UniversalRMatrix R B)
    (f : B →ₐc[R] B') (hf : Function.Surjective f) : UniversalRMatrix R B' where
  rUnit := Units.map
    (Algebra.TensorProduct.map (f : B →ₐ[R] B') (f : B →ₐ[R] B')).toMonoidHom 𝓡.rUnit
  comulOp_mul_eq y := by
    obtain ⟨x, rfl⟩ := hf y
    let f2 := Algebra.TensorProduct.map (f : B →ₐ[R] B') (f : B →ₐ[R] B')
    have hcomm (z : B ⊗[R] B) : _root_.TensorProduct.comm R B' B' (f2 z) =
        f2 (_root_.TensorProduct.comm R B B z) :=
      AlgHom.congr_fun (Algebra.TensorProduct.ext' fun _ _ ↦ rfl :
        (Algebra.TensorProduct.comm R B' B').toAlgHom.comp f2 =
          f2.comp (Algebra.TensorProduct.comm R B B).toAlgHom) z
    change _root_.TensorProduct.comm R B' B' (Coalgebra.comul (f x)) * f2 𝓡.rElem =
      f2 𝓡.rElem * Coalgebra.comul (f x)
    rw [show Coalgebra.comul (f x) = f2 (Coalgebra.comul x) from
      (AlgHom.congr_fun (BialgHom.map_comp_comulAlgHom f) x).symm, hcomm,
      ← map_mul, 𝓡.comulOp_mul_rElem, map_mul]
  comul_left := by
    let f2 := Algebra.TensorProduct.map (f : B →ₐ[R] B') (f : B →ₐ[R] B')
    let f3 := Algebra.TensorProduct.map (f : B →ₐ[R] B') f2
    let α := Algebra.TensorProduct.assoc R R R B B B
    let α' := Algebra.TensorProduct.assoc R R R B' B' B'
    have hlhs : (α'.toAlgHom.comp (Algebra.TensorProduct.map (Bialgebra.comulAlgHom R B')
        (AlgHom.id R B'))).comp f2 = f3.comp (α.toAlgHom.comp (Algebra.TensorProduct.map
        (Bialgebra.comulAlgHom R B) (AlgHom.id R B))) := Algebra.TensorProduct.ext' fun a b ↦ by
      have hc : (Bialgebra.comulAlgHom R B') (f a) = f2 (Coalgebra.comul a) :=
        (AlgHom.congr_fun (BialgHom.map_comp_comulAlgHom f) a).symm
      have hstep (w : B ⊗[R] B) : α' (f2 w ⊗ₜ[R] f b) = f3 (α (w ⊗ₜ[R] b)) := by
        induction w using _root_.TensorProduct.inductionOn with
        | tmul _ _ => rfl | add u v hu hv => simp [map_add, _root_.TensorProduct.add_tmul, hu, hv]
      change α' ((Bialgebra.comulAlgHom R B') (f a) ⊗ₜ[R] f b) = f3 (α (Coalgebra.comul a ⊗ₜ[R] b))
      rw [hc, hstep]
    exact (AlgHom.congr_fun hlhs 𝓡.rElem).trans ((congrArg f3 𝓡.comul_left_rElem).trans
      ((map_mul f3 _ _).trans (congrArg₂ (· * ·)
        (AlgHom.congr_fun (Algebra.TensorProduct.ext' fun _ _ ↦ by simp [f2, f3] :
          (include13 B').comp f2 =
            f3.comp (include13 B)) 𝓡.rElem).symm
        (AlgHom.congr_fun (Algebra.TensorProduct.ext' fun _ _ ↦ by simp [f2, f3] :
          (include23 B').comp f2 =
            f3.comp (include23 B)) 𝓡.rElem).symm)))
  comul_right := by
    let f2 := Algebra.TensorProduct.map (f : B →ₐ[R] B') (f : B →ₐ[R] B')
    let f3 := Algebra.TensorProduct.map (f : B →ₐ[R] B') f2
    have hlhs : (Algebra.TensorProduct.map (AlgHom.id R B') (Bialgebra.comulAlgHom R B')).comp f2 =
        f3.comp (Algebra.TensorProduct.map (AlgHom.id R B) (Bialgebra.comulAlgHom R B)) :=
      Algebra.TensorProduct.ext' fun a b ↦ by
        have hc : (Bialgebra.comulAlgHom R B') (f b) = f2 (Coalgebra.comul b) :=
          (AlgHom.congr_fun (BialgHom.map_comp_comulAlgHom f) b).symm
        change f a ⊗ₜ[R] (Bialgebra.comulAlgHom R B') (f b) = f3 (a ⊗ₜ[R] Coalgebra.comul b)
        rw [hc]; rfl
    exact (AlgHom.congr_fun hlhs 𝓡.rElem).trans ((congrArg f3 𝓡.comul_right_rElem).trans
      ((map_mul f3 _ _).trans (congrArg₂ (· * ·)
        (AlgHom.congr_fun (Algebra.TensorProduct.ext' fun _ _ ↦ by simp [f2, f3] :
          (include13 B').comp f2 =
            f3.comp (include13 B)) 𝓡.rElem).symm
        (AlgHom.congr_fun (Algebra.TensorProduct.ext' fun _ _ ↦ by simp [f2, f3] :
          (include12 B').comp f2 =
            f3.comp (include12 B)) 𝓡.rElem).symm)))

/-- The underlying unit of `𝓡.mapOfSurjective f hf` is `(f ⊗ f)(𝓡.rUnit)`. -/
@[simp, grind =] theorem mapOfSurjective_rUnit {B' : Type*} [Semiring B'] [Bialgebra R B']
    (𝓡 : UniversalRMatrix R B) (f : B →ₐc[R] B') (hf : Function.Surjective f) :
    (𝓡.mapOfSurjective f hf).rUnit =
      Units.map (Algebra.TensorProduct.map (f : B →ₐ[R] B') (f : B →ₐ[R] B')).toMonoidHom 𝓡.rUnit :=
  rfl

/-- The underlying tensor element of `𝓡.mapOfSurjective f hf` is `(f ⊗ f)(ℛ)`. -/
@[simp, grind =] theorem mapOfSurjective_rElem {B' : Type*} [Semiring B'] [Bialgebra R B']
    (𝓡 : UniversalRMatrix R B) (f : B →ₐc[R] B') (hf : Function.Surjective f) :
    (𝓡.mapOfSurjective f hf).rElem =
      Algebra.TensorProduct.map (f : B →ₐ[R] B') (f : B →ₐ[R] B') 𝓡.rElem := rfl

/-- The underlying inverse tensor element of `𝓡.mapOfSurjective f hf` is `(f ⊗ f)(ℛ⁻¹)`. -/
@[simp, grind =] theorem mapOfSurjective_invElem {B' : Type*} [Semiring B'] [Bialgebra R B']
    (𝓡 : UniversalRMatrix R B) (f : B →ₐc[R] B') (hf : Function.Surjective f) :
    (𝓡.mapOfSurjective f hf).invElem =
      Algebra.TensorProduct.map (f : B →ₐ[R] B') (f : B →ₐ[R] B') 𝓡.invElem := rfl

/-- Surjective bialgebra homomorphisms preserve triangularity of universal $R$-matrices. -/
theorem IsTriangular.mapOfSurjective {B' : Type*} [Semiring B'] [Bialgebra R B']
    {𝓡 : UniversalRMatrix R B} (h : 𝓡.IsTriangular) (f : B →ₐc[R] B') (hf : Function.Surjective f) :
    (𝓡.mapOfSurjective f hf).IsTriangular := by
  let f2 := Algebra.TensorProduct.map (f : B →ₐ[R] B') (f : B →ₐ[R] B')
  have hcomm : _root_.TensorProduct.comm R B' B' (f2 𝓡.rElem) =
      f2 (_root_.TensorProduct.comm R B B 𝓡.rElem) :=
    AlgHom.congr_fun (Algebra.TensorProduct.ext' fun _ _ ↦ rfl :
      (Algebra.TensorProduct.comm R B' B').toAlgHom.comp f2 =
        f2.comp (Algebra.TensorProduct.comm R B B).toAlgHom) 𝓡.rElem
  rw [isTriangular_iff_comm_rElem_mul_rElem] at h ⊢
  change _root_.TensorProduct.comm R B' B' (f2 𝓡.rElem) * f2 𝓡.rElem = 1
  rw [hcomm, ← map_mul, h, map_one]

/-- Transport of a universal $R$-matrix along an `R`-bialgebra equivalence `e : B ≃ₐc[R] B'`. -/
def congr {B' : Type*} [Semiring B'] [Bialgebra R B'] (𝓡 : UniversalRMatrix R B)
    (e : B ≃ₐc[R] B') : UniversalRMatrix R B' := 𝓡.mapOfSurjective (e : B →ₐc[R] B') e.surjective

/-- Equational definition of `UniversalRMatrix.congr`. -/
theorem congr_def {B' : Type*} [Semiring B'] [Bialgebra R B'] (𝓡 : UniversalRMatrix R B)
    (e : B ≃ₐc[R] B') : 𝓡.congr e = 𝓡.mapOfSurjective (e : B →ₐc[R] B') e.surjective := rfl

/-- The underlying tensor element of `𝓡.congr e` is `(e ⊗ e)(ℛ)`. -/
@[simp, grind =] theorem congr_rElem {B' : Type*} [Semiring B'] [Bialgebra R B']
    (𝓡 : UniversalRMatrix R B) (e : B ≃ₐc[R] B') : (𝓡.congr e).rElem =
      Algebra.TensorProduct.map (e : B →ₐ[R] B') (e : B →ₐ[R] B') 𝓡.rElem := rfl

/-- The underlying inverse tensor element of `𝓡.congr e` is `(e ⊗ e)(ℛ⁻¹)`. -/
@[simp, grind =] theorem congr_invElem {B' : Type*} [Semiring B'] [Bialgebra R B']
    (𝓡 : UniversalRMatrix R B) (e : B ≃ₐc[R] B') : (𝓡.congr e).invElem =
      Algebra.TensorProduct.map (e : B →ₐ[R] B') (e : B →ₐ[R] B') 𝓡.invElem := rfl

/-- Transporting a universal $R$-matrix along `BialgEquiv.refl R B` is the identity. -/
@[simp, grind =] theorem congr_refl (𝓡 : UniversalRMatrix R B) :
    𝓡.congr (BialgEquiv.refl R B) = 𝓡 := by
  ext1; apply Units.ext
  change (Algebra.TensorProduct.map (AlgHom.id R B) (AlgHom.id R B)) 𝓡.rElem = 𝓡.rElem
  rw [Algebra.TensorProduct.map_id, AlgHom.id_apply]

/-- Functoriality of `UniversalRMatrix.congr` under composition of bialgebra equivalences. -/
@[simp, grind =] theorem congr_trans {B' B'' : Type*} [Semiring B'] [Bialgebra R B'] [Semiring B'']
    [Bialgebra R B''] (𝓡 : UniversalRMatrix R B) (e₁ : B ≃ₐc[R] B') (e₂ : B' ≃ₐc[R] B'') :
    (𝓡.congr e₁).congr e₂ = 𝓡.congr (e₁.trans e₂) := by
  ext1; apply Units.ext; exact AlgHom.congr_fun (Algebra.TensorProduct.ext' fun _ _ ↦ rfl :
    (Algebra.TensorProduct.map (e₂ : B' →ₐ[R] B'') (e₂ : B' →ₐ[R] B'')).comp
      (Algebra.TensorProduct.map (e₁ : B →ₐ[R] B') (e₁ : B →ₐ[R] B')) =
      Algebra.TensorProduct.map (e₁.trans e₂ : B →ₐ[R] B'') (e₁.trans e₂ : B →ₐ[R] B'')) 𝓡.rElem

/-- Transport along a bialgebra isomorphism preserves and reflects triangularity. -/
theorem isTriangular_congr_iff {B' : Type*} [Semiring B'] [Bialgebra R B']
    (𝓡 : UniversalRMatrix R B) (e : B ≃ₐc[R] B') : (𝓡.congr e).IsTriangular ↔ 𝓡.IsTriangular := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.mapOfSurjective (e : B →ₐc[R] B') e.surjective⟩
  have hsymm := h.mapOfSurjective (e.symm : B' →ₐc[R] B) e.symm.surjective
  rwa [← congr_def, congr_trans,
    show e.trans e.symm = BialgEquiv.refl R B from BialgEquiv.ext e.symm_apply_apply,
    congr_refl] at hsymm
end UniversalRMatrix

/-- The identity unit `1 ∈ (B ⊗[R] B)ˣ` is a universal $R$-matrix on `B` if and only if `B` is
cocommutative (`τ(Δ(x)) = Δ(x)` for all `x : B`). -/
theorem isUniversalRMatrix_one_iff : IsUniversalRMatrix (1 : (B ⊗[R] B)ˣ) ↔
    ∀ x : B, _root_.TensorProduct.comm R B B (Coalgebra.comul x) = Coalgebra.comul x := by
  simp [isUniversalRMatrix_iff]

namespace UniversalRMatrix
variable (R B) in
/-- Trivial universal $R$-matrix `1 ⊗ 1` on a cocommutative `R`-bialgebra `B`. -/
def trivialOfCocomm [Coalgebra.IsCocomm R B] : UniversalRMatrix R B :=
  ofIsUniversalRMatrix 1 (isUniversalRMatrix_one_iff.mpr (Coalgebra.comm_comul R))

/-- The underlying unit of `trivialOfCocomm R B` is `1`. -/
@[simp, grind =] theorem trivialOfCocomm_rUnit [Coalgebra.IsCocomm R B] :
    (trivialOfCocomm R B).rUnit = 1 := rfl

/-- The underlying tensor element of `trivialOfCocomm R B` is `1`. -/
@[simp, grind =] theorem trivialOfCocomm_rElem [Coalgebra.IsCocomm R B] :
    (trivialOfCocomm R B).rElem = 1 := rfl

/-- The underlying inverse tensor element of `trivialOfCocomm R B` is `1`. -/
@[simp, grind =] theorem trivialOfCocomm_invElem [Coalgebra.IsCocomm R B] :
    (trivialOfCocomm R B).invElem = 1 := rfl

/-- The trivial universal $R$-matrix `1 ⊗ 1` on a cocommutative bialgebra is triangular. -/
theorem isTriangular_trivialOfCocomm [Coalgebra.IsCocomm R B] :
    (trivialOfCocomm R B).IsTriangular := by
  rw [isTriangular_iff_comm_rElem_mul_rElem, trivialOfCocomm_rElem, mul_one]
  exact map_one (Algebra.TensorProduct.comm R B B)
end UniversalRMatrix
end Definitions

namespace UniversalRMatrix
section Antipode
variable {R H : Type*} [CommSemiring R] [Semiring H] [HopfAlgebra R H]

/-- Left antipode inversion identity on an `R`-Hopf algebra `H`: `(S ⊗ id_H)(ℛ) = ℛ⁻¹`. -/
@[simp, grind =] theorem rTensor_antipode_rElem (𝓡 : UniversalRMatrix R H) :
    (HopfAlgebra.antipode R).rTensor H 𝓡.rElem = 𝓡.invElem := by
  let S := HopfAlgebra.antipode R (A := H)
  let M12 := (LinearMap.mul' R H ∘ₗ S.rTensor H).rTensor H ∘ₗ
    (_root_.TensorProduct.assoc R H H H).symm.toLinearMap
  have hM12_assoc (w : H ⊗[R] H) (y : H) : M12 (Algebra.TensorProduct.assoc R R R H H H (w ⊗ₜ[R] y))
      = LinearMap.mul' R H (S.rTensor H w) ⊗ₜ[R] y := by
    induction w using _root_.TensorProduct.inductionOn with
    | tmul _ _ => rfl | add u v hu hv => simp [_root_.TensorProduct.add_tmul, map_add, hu, hv]
  have hM12_left : M12 (Algebra.TensorProduct.assoc R R R H H H
      ((Algebra.TensorProduct.map (Bialgebra.comulAlgHom R H) (AlgHom.id R H)) 𝓡.rElem)) =
      1 ⊗ₜ[R] _root_.TensorProduct.lid R H (Coalgebra.counit.rTensor H 𝓡.rElem) := by
    induction 𝓡.rElem using _root_.TensorProduct.inductionOn with
    | tmul x y =>
      rw [Algebra.TensorProduct.map_tmul, Bialgebra.comulAlgHom_apply, AlgHom.id_apply, hM12_assoc,
        HopfAlgebra.mul_antipode_rTensor_comul_apply, LinearMap.rTensor_tmul,
        _root_.TensorProduct.lid_tmul, Algebra.algebraMap_eq_smul_one,
        _root_.TensorProduct.smul_tmul, _root_.TensorProduct.tmul_smul]
    | add u v hu hv => simp [map_add, _root_.TensorProduct.tmul_add, hu, hv]
  have hM12_prod (u v : H ⊗[R] H) : M12 (include13 H u *
      include23 H v) = S.rTensor H u * v := by
    induction u using _root_.TensorProduct.inductionOn with
    | tmul p q =>
      induction v using _root_.TensorProduct.inductionOn with
      | tmul r s => simp [M12]
      | add v₁ v₂ hv₁ hv₂ => rw [map_add, mul_add, map_add, hv₁, hv₂, mul_add]
    | add u₁ u₂ hu₁ hu₂ => rw [map_add, add_mul, map_add, hu₁, hu₂, map_add, add_mul]
  have hstep := congrArg M12 𝓡.comul_left_rElem
  rw [hM12_left, 𝓡.lid_rTensor_counit_rElem, ← Algebra.TensorProduct.one_def, hM12_prod] at hstep
  exact (Units.mul_left_inj 𝓡.rUnit).mp (hstep.symm.trans 𝓡.invElem_mul_rElem.symm)

/-- Right antipode inversion identity on an `R`-Hopf algebra `H`: `(id_H ⊗ S)(ℛ⁻¹) = ℛ`. -/
@[simp, grind =] theorem lTensor_antipode_invElem (𝓡 : UniversalRMatrix R H) :
    (HopfAlgebra.antipode R).lTensor H 𝓡.invElem = 𝓡.rElem := by
  let S := HopfAlgebra.antipode R (A := H)
  let N23 := (LinearMap.mul' R H ∘ₗ S.lTensor H).lTensor H
  have hN23_right : N23 ((Algebra.TensorProduct.map (AlgHom.id R H) (Bialgebra.comulAlgHom R H))
      𝓡.invElem) = _root_.TensorProduct.rid R H (Coalgebra.counit.lTensor H 𝓡.invElem) ⊗ₜ[R] 1 := by
    induction 𝓡.invElem using _root_.TensorProduct.inductionOn with
    | tmul x y =>
      change x ⊗ₜ[R] LinearMap.mul' R H (S.lTensor H (Coalgebra.comul y)) =
        _root_.TensorProduct.rid R H (Coalgebra.counit.lTensor H (x ⊗ₜ[R] y)) ⊗ₜ[R] 1
      rw [HopfAlgebra.mul_antipode_lTensor_comul_apply, LinearMap.lTensor_tmul,
        _root_.TensorProduct.rid_tmul, Algebra.algebraMap_eq_smul_one,
        _root_.TensorProduct.tmul_smul, _root_.TensorProduct.smul_tmul']
    | add u v hu hv => simp [map_add, _root_.TensorProduct.add_tmul, hu, hv]
  have hN23_prod (w u : H ⊗[R] H) : N23 (include12 H w *
      include13 H u) = w * S.lTensor H u := by
    induction w using _root_.TensorProduct.inductionOn with
    | tmul p q =>
      induction u using _root_.TensorProduct.inductionOn with
      | tmul r s => simp [N23]
      | add u₁ u₂ hu₁ hu₂ => rw [map_add, mul_add, map_add, hu₁, hu₂, map_add, mul_add]
    | add w₁ w₂ hw₁ hw₂ => rw [map_add, add_mul, map_add, hw₁, hw₂, add_mul]
  have hstep := congrArg N23 𝓡.comul_right_invElem
  rw [hN23_right, 𝓡.rid_lTensor_counit_invElem, ← Algebra.TensorProduct.one_def, hN23_prod] at hstep
  exact (Units.mul_right_inj (𝓡.rUnit⁻¹)).mp (hstep.symm.trans 𝓡.invElem_mul_rElem.symm)

/-- Diagonal antipode invariance on an `R`-Hopf algebra `H`: `(S ⊗ S)(ℛ) = ℛ`. -/
@[simp, grind =] theorem map_antipode_rElem (𝓡 : UniversalRMatrix R H) :
    _root_.TensorProduct.map (HopfAlgebra.antipode R) (HopfAlgebra.antipode R) 𝓡.rElem = 𝓡.rElem :=
  by rw [LinearMap.congr_fun (_root_.TensorProduct.ext' fun _ _ ↦ rfl :
      _root_.TensorProduct.map (HopfAlgebra.antipode R (A := H)) (HopfAlgebra.antipode R) =
        (HopfAlgebra.antipode R).lTensor H ∘ₗ (HopfAlgebra.antipode R).rTensor H) 𝓡.rElem,
    LinearMap.comp_apply, 𝓡.rTensor_antipode_rElem, 𝓡.lTensor_antipode_invElem]

/-- Diagonal antipode invariance of `ℛ⁻¹`: `(S ⊗ S)(ℛ⁻¹) = ℛ⁻¹`. -/
@[simp, grind =] theorem map_antipode_invElem (𝓡 : UniversalRMatrix R H) :
    _root_.TensorProduct.map (HopfAlgebra.antipode R) (HopfAlgebra.antipode R) 𝓡.invElem =
      𝓡.invElem := by
  have hanti (u v : H ⊗[R] H) :
      _root_.TensorProduct.map (HopfAlgebra.antipode R) (HopfAlgebra.antipode R) (u * v) =
        _root_.TensorProduct.map (HopfAlgebra.antipode R) (HopfAlgebra.antipode R) v *
          _root_.TensorProduct.map (HopfAlgebra.antipode R) (HopfAlgebra.antipode R) u := by
    simpa only [_root_.TensorProduct.antipode_def, _root_.TensorProduct.AlgebraTensorModule.map_eq]
      using HopfAlgebra.antipode_mul_antidistrib (R := R) u v
  have hprod : _root_.TensorProduct.map (HopfAlgebra.antipode R) (HopfAlgebra.antipode R)
      𝓡.invElem * 𝓡.rElem = 1 := by
    rw [← 𝓡.map_antipode_rElem, ← hanti 𝓡.rElem 𝓡.invElem, 𝓡.rElem_mul_invElem,
      Algebra.TensorProduct.one_def]; simp
  exact (Units.mul_left_inj 𝓡.rUnit).mp (hprod.trans 𝓡.invElem_mul_rElem.symm)
end Antipode
end UniversalRMatrix
end Bialgebra
