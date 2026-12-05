module

public import PaperLib.Algebra.QuantumGroup.DrinfeldElement
public import PaperLib.RingTheory.TensorProduct.LegEmbedding
public import Mathlib.Algebra.Algebra.Opposite
import PaperLib.Algebra.QuantumGroup.Quasitriangular.Examples
import TauCeti.Algebra.HopfAlgebra.InverseAntipode

/-!
# Oriented Quantum Algebras and the Quasitriangular Hopf Bridge

Over a commutative semiring `R` and associative unital `R`-algebra `H`, we formalize oriented
quantum algebras `(H, r, D, U)` (`Algebra.IsOrientedQuantum`, `Algebra.OrientedQuantum`) and the
bridge from quasitriangular Hopf algebras `(H, ℛ)`:
1. `Algebra.TensorProduct.opRightLinearEquiv`: `A ⊗[R] B ≃ₗ[R] A ⊗[R] Bᵐᵒᵖ` and intertwining.
2. `Algebra.IsOrientedQuantum` / `Algebra.OrientedQuantum`: full `rElem`/`invElem`/opposite-unit/
   Sweedler-leg API, `swapAut`, `tensorProduct`, and `congr`.
3. Quasitriangular bridge and Sweedler witnesses: `Bialgebra.isUnit_of_comul_left_counit`,
   `Bialgebra.UniversalRMatrix.ofComulCounit`, `HopfAlgebra.invAntipodeAlgEquivOp`,
   `HopfAlgebra.invAntipodeSqAlgEquiv`, `Bialgebra.UniversalRMatrix.toOrientedQuantum`, and
   non-degenerate witnesses on `HopfAlgebra.SweedlerFour ℚ`.

All constructions and proofs are formalized under standard Lean axioms.
-/

public section

open scoped TensorProduct
open PaperLib.Algebra.TensorProduct (include12 include13 include23)

/-! ### 1. Opposite Right-Tensor Equivalence -/

namespace Algebra.TensorProduct

/-- The `R`-linear equivalence `A ⊗[R] B ≃ₗ[R] A ⊗[R] Bᵐᵒᵖ` acting as the identity on the left
factor and `MulOpposite.opLinearEquiv R` on the right factor. -/
def opRightLinearEquiv (R A B : Type*) [CommSemiring R] [AddCommMonoid A] [Module R A]
    [Semiring B] [Algebra R B] : A ⊗[R] B ≃ₗ[R] A ⊗[R] Bᵐᵒᵖ :=
  _root_.TensorProduct.congr (LinearEquiv.refl R A) (MulOpposite.opLinearEquiv R)

/-- Equational definition of `Algebra.TensorProduct.opRightLinearEquiv`. -/
theorem opRightLinearEquiv_def (R A B : Type*) [CommSemiring R] [AddCommMonoid A] [Module R A]
    [Semiring B] [Algebra R B] : opRightLinearEquiv R A B =
      _root_.TensorProduct.congr (LinearEquiv.refl R A) (MulOpposite.opLinearEquiv R) := by rfl

@[simp, grind =] theorem opRightLinearEquiv_tmul {R A B : Type*} [CommSemiring R]
    [AddCommMonoid A] [Module R A] [Semiring B] [Algebra R B] (a : A) (b : B) :
    opRightLinearEquiv R A B (a ⊗ₜ[R] b) = a ⊗ₜ[R] MulOpposite.op b := by rfl

@[simp, grind =] theorem opRightLinearEquiv_symm_tmul {R A B : Type*} [CommSemiring R]
    [AddCommMonoid A] [Module R A] [Semiring B] [Algebra R B] (a : A) (b : Bᵐᵒᵖ) :
    (opRightLinearEquiv R A B).symm (a ⊗ₜ[R] b) = a ⊗ₜ[R] b.unop := by rfl

@[simp, grind =] theorem opRightLinearEquiv_one {R A B : Type*} [CommSemiring R] [Semiring A]
    [Algebra R A] [Semiring B] [Algebra R B] : opRightLinearEquiv R A B (1 : A ⊗[R] B) = 1 := by
  rw [one_def, opRightLinearEquiv_tmul, MulOpposite.op_one, ← one_def]

@[simp, grind =] theorem opRightLinearEquiv_symm_one {R A B : Type*} [CommSemiring R] [Semiring A]
    [Algebra R A] [Semiring B] [Algebra R B] :
    (opRightLinearEquiv R A B).symm (1 : A ⊗[R] Bᵐᵒᵖ) = 1 := by
  rw [one_def, opRightLinearEquiv_symm_tmul, MulOpposite.unop_one, ← one_def]

/-- `Algebra.TensorProduct.congr f g.op` intertwines `opRightLinearEquiv` with
`Algebra.TensorProduct.map f.toAlgHom g.toAlgHom`. -/
theorem congr_op_opRightLinearEquiv {R A B A' B' : Type*} [CommSemiring R] [Semiring A]
    [Algebra R A] [Semiring B] [Algebra R B] [Semiring A'] [Algebra R A'] [Semiring B']
    [Algebra R B'] (f : A ≃ₐ[R] A') (g : B ≃ₐ[R] B') (z : A ⊗[R] B) :
    congr f g.op (opRightLinearEquiv R A B z) =
      opRightLinearEquiv R A' B' (map f.toAlgHom g.toAlgHom z) := by
  induction z using _root_.TensorProduct.inductionOn with
  | tmul _ _ => rfl | add _ _ hu hv => simp only [map_add, hu, hv]

end Algebra.TensorProduct

/-! ### 2. Oriented Quantum Algebras -/

namespace Algebra

section OrientedQuantumDef

variable {R H : Type*} [CommSemiring R] [Semiring H] [Algebra R H]

/-- Predicate asserting that `(r, D, U)` equips the `R`-algebra `H` with an oriented quantum
algebra structure. -/
def IsOrientedQuantum (r : (H ⊗[R] H)ˣ) (D U : H ≃ₐ[R] H) : Prop :=
  D.trans U = U.trans D ∧
    TensorProduct.opRightLinearEquiv R H H (TensorProduct.map D.toAlgHom (AlgHom.id R H)
      (r⁻¹).val) * TensorProduct.opRightLinearEquiv R H H
      (TensorProduct.map (AlgHom.id R H) U.toAlgHom r.val) = 1 ∧
    TensorProduct.opRightLinearEquiv R H H (TensorProduct.map (AlgHom.id R H) U.toAlgHom r.val) *
      TensorProduct.opRightLinearEquiv R H H
        (TensorProduct.map D.toAlgHom (AlgHom.id R H) (r⁻¹).val) = 1 ∧
    TensorProduct.map D.toAlgHom D.toAlgHom r.val = r.val ∧
    TensorProduct.map U.toAlgHom U.toAlgHom r.val = r.val ∧
    include12 H r.val * include13 H r.val *
      include23 H r.val = include23 H r.val *
      include13 H r.val * include12 H r.val

/-- Characterization of `Algebra.IsOrientedQuantum` in terms of its six defining equations. -/
@[simp, grind =] theorem isOrientedQuantum_iff (r : (H ⊗[R] H)ˣ) (D U : H ≃ₐ[R] H) :
    IsOrientedQuantum r D U ↔ D.trans U = U.trans D ∧
      TensorProduct.opRightLinearEquiv R H H (TensorProduct.map D.toAlgHom (AlgHom.id R H)
        (r⁻¹).val) * TensorProduct.opRightLinearEquiv R H H
        (TensorProduct.map (AlgHom.id R H) U.toAlgHom r.val) = 1 ∧
      TensorProduct.opRightLinearEquiv R H H
        (TensorProduct.map (AlgHom.id R H) U.toAlgHom r.val) *
        TensorProduct.opRightLinearEquiv R H H
          (TensorProduct.map D.toAlgHom (AlgHom.id R H) (r⁻¹).val) = 1 ∧
      TensorProduct.map D.toAlgHom D.toAlgHom r.val = r.val ∧
      TensorProduct.map U.toAlgHom U.toAlgHom r.val = r.val ∧
      include12 H r.val * include13 H r.val *
        include23 H r.val = include23 H r.val *
        include13 H r.val * include12 H r.val := Iff.rfl

variable (R H) in
/-- Bundled oriented quantum algebra `(r, D, U)` on an associative unital `R`-algebra `H`. -/
@[ext] structure OrientedQuantum where
  /-- Underlying invertible tensor `r ∈ (H ⊗[R] H)ˣ`. -/
  rUnit : (H ⊗[R] H)ˣ
  /-- First commuting `R`-algebra automorphism `D : H ≃ₐ[R] H`. -/
  autD : H ≃ₐ[R] H
  /-- Second commuting `R`-algebra automorphism `U : H ≃ₐ[R] H`. -/
  autU : H ≃ₐ[R] H
  /-- Commutativity of `autD` and `autU`: `D.trans U = U.trans D`. -/
  commute_aut : autD.trans autU = autU.trans autD
  /-- Right inverse in `H ⊗[R] Hᵐᵒᵖ`: `(D ⊗ id)(r⁻¹) * (id ⊗ U)(r) = 1`. -/
  mul_opRight_eq_one : TensorProduct.opRightLinearEquiv R H H
      (TensorProduct.map autD.toAlgHom (AlgHom.id R H) (rUnit⁻¹).val) *
    TensorProduct.opRightLinearEquiv R H H
      (TensorProduct.map (AlgHom.id R H) autU.toAlgHom rUnit.val) = 1
  /-- Left inverse in `H ⊗[R] Hᵐᵒᵖ`: `(id ⊗ U)(r) * (D ⊗ id)(r⁻¹) = 1`. -/
  opRight_mul_eq_one : TensorProduct.opRightLinearEquiv R H H
      (TensorProduct.map (AlgHom.id R H) autU.toAlgHom rUnit.val) *
    TensorProduct.opRightLinearEquiv R H H
      (TensorProduct.map autD.toAlgHom (AlgHom.id R H) (rUnit⁻¹).val) = 1
  /-- Invariance of `r` under `autD ⊗ autD`. -/
  map_autD_rElem : TensorProduct.map autD.toAlgHom autD.toAlgHom rUnit.val = rUnit.val
  /-- Invariance of `r` under `autU ⊗ autU`. -/
  map_autU_rElem : TensorProduct.map autU.toAlgHom autU.toAlgHom rUnit.val = rUnit.val
  /-- Quantum Yang–Baxter equation `r₁₂ r₁₃ r₂₃ = r₂₃ r₁₃ r₁₂` in `H ⊗[R] (H ⊗[R] H)`. -/
  yang_baxter_elem : include12 H rUnit.val * include13 H rUnit.val *
    include23 H rUnit.val = include23 H rUnit.val *
    include13 H rUnit.val * include12 H rUnit.val

end OrientedQuantumDef

namespace OrientedQuantum

section BasicAPI

variable {R H : Type*} [CommSemiring R] [Semiring H] [Algebra R H]

/-- Construct a bundled `OrientedQuantum R H` from `IsOrientedQuantum r D U`. -/
def ofIsOrientedQuantum (r : (H ⊗[R] H)ˣ) (D U : H ≃ₐ[R] H) (h : IsOrientedQuantum r D U) :
    OrientedQuantum R H := ⟨r, D, U, h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2⟩

@[simp, grind =] theorem ofIsOrientedQuantum_rUnit (r : (H ⊗[R] H)ˣ) (D U : H ≃ₐ[R] H)
    (h : IsOrientedQuantum r D U) : (ofIsOrientedQuantum r D U h).rUnit = r := by rfl

@[simp, grind =] theorem ofIsOrientedQuantum_autD (r : (H ⊗[R] H)ˣ) (D U : H ≃ₐ[R] H)
    (h : IsOrientedQuantum r D U) : (ofIsOrientedQuantum r D U h).autD = D := by rfl

@[simp, grind =] theorem ofIsOrientedQuantum_autU (r : (H ⊗[R] H)ˣ) (D U : H ≃ₐ[R] H)
    (h : IsOrientedQuantum r D U) : (ofIsOrientedQuantum r D U h).autU = U := by rfl

/-- Any bundled `OrientedQuantum R H` satisfies `Algebra.IsOrientedQuantum`. -/
theorem isOrientedQuantum_rUnit (𝒪 : OrientedQuantum R H) :
    IsOrientedQuantum 𝒪.rUnit 𝒪.autD 𝒪.autU :=
  ⟨𝒪.commute_aut, 𝒪.mul_opRight_eq_one, 𝒪.opRight_mul_eq_one, 𝒪.map_autD_rElem,
    𝒪.map_autU_rElem, 𝒪.yang_baxter_elem⟩

/-- Underlying tensor element `r ∈ H ⊗[R] H` of an oriented quantum algebra. -/
def rElem (𝒪 : OrientedQuantum R H) : H ⊗[R] H := 𝒪.rUnit.val

/-- Underlying inverse tensor element `r⁻¹ ∈ H ⊗[R] H` of an oriented quantum algebra. -/
def invElem (𝒪 : OrientedQuantum R H) : H ⊗[R] H := (𝒪.rUnit⁻¹).val

@[simp, grind =] theorem rElem_ofIsOrientedQuantum (r : (H ⊗[R] H)ˣ) (D U : H ≃ₐ[R] H)
    (h : IsOrientedQuantum r D U) : (ofIsOrientedQuantum r D U h).rElem = r.val := by rfl

@[simp, grind =] theorem invElem_ofIsOrientedQuantum (r : (H ⊗[R] H)ˣ) (D U : H ≃ₐ[R] H)
    (h : IsOrientedQuantum r D U) : (ofIsOrientedQuantum r D U h).invElem = (r⁻¹).val := by rfl

variable (𝒪 : OrientedQuantum R H)

/-- Equational definition of `OrientedQuantum.rElem`. -/
theorem rElem_def : 𝒪.rElem = 𝒪.rUnit.val := by rfl

/-- Equational definition of `OrientedQuantum.invElem`. -/
theorem invElem_def : 𝒪.invElem = (𝒪.rUnit⁻¹).val := by rfl

@[simp, grind =] theorem rElem_mul_invElem : 𝒪.rElem * 𝒪.invElem = 1 := 𝒪.rUnit.val_inv

@[simp, grind =] theorem invElem_mul_rElem : 𝒪.invElem * 𝒪.rElem = 1 := 𝒪.rUnit.inv_val

/-- Pointwise evaluation of `commute_aut`: `U(D(h)) = D(U(h))`. -/
theorem commute_aut_apply (h : H) : 𝒪.autU (𝒪.autD h) = 𝒪.autD (𝒪.autU h) :=
  AlgEquiv.congr_fun 𝒪.commute_aut h

/-- Pointwise commutation `D(U(h)) = U(D(h))`. -/
theorem autD_autU_apply (h : H) : 𝒪.autD (𝒪.autU h) = 𝒪.autU (𝒪.autD h) :=
  (𝒪.commute_aut_apply h).symm

/-- Pointwise commutation `U(D(h)) = D(U(h))`. -/
theorem autU_autD_apply (h : H) : 𝒪.autU (𝒪.autD h) = 𝒪.autD (𝒪.autU h) :=
  𝒪.commute_aut_apply h

private lemma map_invElem_of_map_rElem (A : H ≃ₐ[R] H)
    (hA : TensorProduct.map A.toAlgHom A.toAlgHom 𝒪.rUnit.val = 𝒪.rUnit.val) :
    TensorProduct.map A.toAlgHom A.toAlgHom 𝒪.invElem = 𝒪.invElem := by
  refine (Units.mul_right_inj 𝒪.rUnit).mp ?_
  have h := congrArg (TensorProduct.map A.toAlgHom A.toAlgHom) 𝒪.rElem_mul_invElem
  rw [map_mul, map_one, rElem_def, hA, ← 𝒪.rUnit.val_inv, invElem_def] at h; exact h

/-- Invariance of `r⁻¹` under `autD ⊗ autD`. -/
theorem map_autD_invElem :
    TensorProduct.map 𝒪.autD.toAlgHom 𝒪.autD.toAlgHom 𝒪.invElem = 𝒪.invElem :=
  map_invElem_of_map_rElem 𝒪 𝒪.autD 𝒪.map_autD_rElem

/-- Invariance of `r⁻¹` under `autU ⊗ autU`. -/
theorem map_autU_invElem :
    TensorProduct.map 𝒪.autU.toAlgHom 𝒪.autU.toAlgHom 𝒪.invElem = 𝒪.invElem :=
  map_invElem_of_map_rElem 𝒪 𝒪.autU 𝒪.map_autU_rElem

/-- Opposite right-tensor inverse equation in terms of `invElem` and `rElem`. -/
theorem mul_opRight_eq_one_elem : TensorProduct.opRightLinearEquiv R H H
    (TensorProduct.map 𝒪.autD.toAlgHom (AlgHom.id R H) 𝒪.invElem) *
    TensorProduct.opRightLinearEquiv R H H
      (TensorProduct.map (AlgHom.id R H) 𝒪.autU.toAlgHom 𝒪.rElem) = 1 := 𝒪.mul_opRight_eq_one

/-- Reversed opposite right-tensor inverse equation in terms of `rElem` and `invElem`. -/
theorem opRight_mul_eq_one_elem : TensorProduct.opRightLinearEquiv R H H
    (TensorProduct.map (AlgHom.id R H) 𝒪.autU.toAlgHom 𝒪.rElem) *
    TensorProduct.opRightLinearEquiv R H H
      (TensorProduct.map 𝒪.autD.toAlgHom (AlgHom.id R H) 𝒪.invElem) = 1 := 𝒪.opRight_mul_eq_one

/-- Bundled unit `(D ⊗ id)(r⁻¹)` in `(H ⊗[R] Hᵐᵒᵖ)ˣ` with inverse `(id ⊗ U)(r)`. -/
def opLeftInvUnit : (H ⊗[R] Hᵐᵒᵖ)ˣ :=
  ⟨TensorProduct.opRightLinearEquiv R H H (TensorProduct.map 𝒪.autD.toAlgHom (AlgHom.id R H)
      𝒪.invElem), TensorProduct.opRightLinearEquiv R H H (TensorProduct.map (AlgHom.id R H)
      𝒪.autU.toAlgHom 𝒪.rElem), 𝒪.mul_opRight_eq_one, 𝒪.opRight_mul_eq_one⟩

/-- Bundled unit `(id ⊗ U)(r)` in `(H ⊗[R] Hᵐᵒᵖ)ˣ`, equal to `𝒪.opLeftInvUnit⁻¹`. -/
def opRightUnit : (H ⊗[R] Hᵐᵒᵖ)ˣ := 𝒪.opLeftInvUnit⁻¹

@[simp, grind =] theorem coe_opLeftInvUnit : (𝒪.opLeftInvUnit : H ⊗[R] Hᵐᵒᵖ) =
    TensorProduct.opRightLinearEquiv R H H
      (TensorProduct.map 𝒪.autD.toAlgHom (AlgHom.id R H) 𝒪.invElem) := by rfl

@[simp, grind =] theorem coe_opRightUnit : (𝒪.opRightUnit : H ⊗[R] Hᵐᵒᵖ) =
    TensorProduct.opRightLinearEquiv R H H
      (TensorProduct.map (AlgHom.id R H) 𝒪.autU.toAlgHom 𝒪.rElem) := by rfl

@[simp, grind =] theorem coe_inv_opRightUnit :
    ((𝒪.opRightUnit⁻¹ : (H ⊗[R] Hᵐᵒᵖ)ˣ) : H ⊗[R] Hᵐᵒᵖ) = TensorProduct.opRightLinearEquiv R H H
      (TensorProduct.map 𝒪.autD.toAlgHom (AlgHom.id R H) 𝒪.invElem) := by rfl

@[simp, grind =] theorem inv_opLeftInvUnit : 𝒪.opLeftInvUnit⁻¹ = 𝒪.opRightUnit := by rfl

/-- First-two-leg unit `r₁₂ ∈ (H ⊗[R] (H ⊗[R] H))ˣ`. -/
def leg12Unit : (H ⊗[R] (H ⊗[R] H))ˣ :=
  Units.map (include12 H (R := R) (A := H) (B := H)).toMonoidHom 𝒪.rUnit

/-- Outer-two-leg unit `r₁₃ ∈ (H ⊗[R] (H ⊗[R] H))ˣ`. -/
def leg13Unit : (H ⊗[R] (H ⊗[R] H))ˣ :=
  Units.map (include13 H (R := R) (A := H) (C := H)).toMonoidHom 𝒪.rUnit

/-- Last-two-leg unit `r₂₃ ∈ (H ⊗[R] (H ⊗[R] H))ˣ`. -/
def leg23Unit : (H ⊗[R] (H ⊗[R] H))ˣ :=
  Units.map (include23 H (R := R) (B := H) (C := H)).toMonoidHom 𝒪.rUnit

@[simp, grind =] theorem coe_leg12Unit :
    (𝒪.leg12Unit : H ⊗[R] (H ⊗[R] H)) = include12 H 𝒪.rElem := by rfl

@[simp, grind =] theorem coe_leg13Unit :
    (𝒪.leg13Unit : H ⊗[R] (H ⊗[R] H)) = include13 H 𝒪.rElem := by rfl

@[simp, grind =] theorem coe_leg23Unit :
    (𝒪.leg23Unit : H ⊗[R] (H ⊗[R] H)) = include23 H 𝒪.rElem := by rfl

@[simp, grind =] theorem coe_inv_leg12Unit : ((𝒪.leg12Unit⁻¹ : (H ⊗[R] (H ⊗[R] H))ˣ) :
    H ⊗[R] (H ⊗[R] H)) = include12 H 𝒪.invElem := by rfl

@[simp, grind =] theorem coe_inv_leg13Unit : ((𝒪.leg13Unit⁻¹ : (H ⊗[R] (H ⊗[R] H))ˣ) :
    H ⊗[R] (H ⊗[R] H)) = include13 H 𝒪.invElem := by rfl

@[simp, grind =] theorem coe_inv_leg23Unit : ((𝒪.leg23Unit⁻¹ : (H ⊗[R] (H ⊗[R] H))ˣ) :
    H ⊗[R] (H ⊗[R] H)) = include23 H 𝒪.invElem := by rfl

/-- Quantum Yang–Baxter equation in `(H ⊗[R] (H ⊗[R] H))ˣ`. -/
theorem yang_baxter :
    𝒪.leg12Unit * 𝒪.leg13Unit * 𝒪.leg23Unit = 𝒪.leg23Unit * 𝒪.leg13Unit * 𝒪.leg12Unit :=
  Units.ext 𝒪.yang_baxter_elem

/-- Inverse quantum Yang–Baxter equation in `(H ⊗[R] (H ⊗[R] H))ˣ`. -/
theorem yang_baxter_inv : 𝒪.leg23Unit⁻¹ * 𝒪.leg13Unit⁻¹ * 𝒪.leg12Unit⁻¹ =
    𝒪.leg12Unit⁻¹ * 𝒪.leg13Unit⁻¹ * 𝒪.leg23Unit⁻¹ := by
  simpa only [mul_inv_rev, mul_assoc] using congrArg Inv.inv 𝒪.yang_baxter

/-- Inverse quantum Yang–Baxter equation in `H ⊗[R] (H ⊗[R] H)`. -/
theorem yang_baxter_inv_elem : include23 H 𝒪.invElem *
    include13 H 𝒪.invElem * include12 H 𝒪.invElem =
    include12 H 𝒪.invElem * include13 H 𝒪.invElem *
      include23 H 𝒪.invElem := congrArg Units.val 𝒪.yang_baxter_inv

/-- Equivalent form `r₁₃ r₂₃ = r₁₂⁻¹ r₂₃ r₁₃ r₁₂` of the quantum Yang–Baxter equation. -/
theorem include13_mul_include23_eq :
    include13 H 𝒪.rElem * include23 H 𝒪.rElem =
      include12 H 𝒪.invElem * include23 H 𝒪.rElem *
        include13 H 𝒪.rElem * include12 H 𝒪.rElem := by
  simpa only [mul_assoc, inv_mul_cancel_left, Units.val_mul, coe_leg12Unit, coe_leg13Unit,
    coe_leg23Unit, coe_inv_leg12Unit] using
    congrArg (fun u : (H ⊗[R] (H ⊗[R] H))ˣ ↦ (u : H ⊗[R] (H ⊗[R] H)))
      (congrArg (𝒪.leg12Unit⁻¹ * ·) 𝒪.yang_baxter)

end BasicAPI

section SwapAut

variable {R H : Type*} [CommSemiring R] [Semiring H] [Algebra R H] (𝒪 : OrientedQuantum R H)

private lemma swapAut_left_eq :
    TensorProduct.map 𝒪.autU.toAlgHom 𝒪.autD.toAlgHom
        (TensorProduct.map 𝒪.autD.toAlgHom (AlgHom.id R H) (𝒪.rUnit⁻¹).val) =
      TensorProduct.map 𝒪.autU.toAlgHom (AlgHom.id R H) (𝒪.rUnit⁻¹).val := by
  have h1 : (TensorProduct.map 𝒪.autU.toAlgHom 𝒪.autD.toAlgHom).comp
      (TensorProduct.map 𝒪.autD.toAlgHom (AlgHom.id R H)) =
      (TensorProduct.map 𝒪.autU.toAlgHom (AlgHom.id R H)).comp
        (TensorProduct.map 𝒪.autD.toAlgHom 𝒪.autD.toAlgHom) :=
    TensorProduct.ext' fun _ _ ↦ by simp
  rw [← AlgHom.comp_apply, h1, AlgHom.comp_apply, ← invElem_def, 𝒪.map_autD_invElem]

private lemma swapAut_right_eq :
    TensorProduct.map 𝒪.autU.toAlgHom 𝒪.autD.toAlgHom
        (TensorProduct.map (AlgHom.id R H) 𝒪.autU.toAlgHom 𝒪.rUnit.val) =
      TensorProduct.map (AlgHom.id R H) 𝒪.autD.toAlgHom 𝒪.rUnit.val := by
  have h1 : (TensorProduct.map 𝒪.autU.toAlgHom 𝒪.autD.toAlgHom).comp
      (TensorProduct.map (AlgHom.id R H) 𝒪.autU.toAlgHom) =
      (TensorProduct.map (AlgHom.id R H) 𝒪.autD.toAlgHom).comp
        (TensorProduct.map 𝒪.autU.toAlgHom 𝒪.autU.toAlgHom) :=
    TensorProduct.ext' fun _ _ ↦ by simp
  rw [← AlgHom.comp_apply, h1, AlgHom.comp_apply, 𝒪.map_autU_rElem]

/-- Swapping `D` and `U` of `(H, r, D, U)` produces `(H, r, U, D)`. -/
def swapAut : OrientedQuantum R H where
  rUnit := 𝒪.rUnit; autD := 𝒪.autU; autU := 𝒪.autD; commute_aut := 𝒪.commute_aut.symm
  mul_opRight_eq_one := by
    have h := congrArg (TensorProduct.congr 𝒪.autU 𝒪.autD.op) 𝒪.mul_opRight_eq_one
    rwa [map_mul, map_one, TensorProduct.congr_op_opRightLinearEquiv,
      TensorProduct.congr_op_opRightLinearEquiv, swapAut_left_eq, swapAut_right_eq] at h
  opRight_mul_eq_one := by
    have h := congrArg (TensorProduct.congr 𝒪.autU 𝒪.autD.op) 𝒪.opRight_mul_eq_one
    rwa [map_mul, map_one, TensorProduct.congr_op_opRightLinearEquiv,
      TensorProduct.congr_op_opRightLinearEquiv, swapAut_right_eq, swapAut_left_eq] at h
  map_autD_rElem := 𝒪.map_autU_rElem; map_autU_rElem := 𝒪.map_autD_rElem
  yang_baxter_elem := 𝒪.yang_baxter_elem

@[simp, grind =] theorem swapAut_rUnit : 𝒪.swapAut.rUnit = 𝒪.rUnit := by rfl

@[simp, grind =] theorem swapAut_rElem : 𝒪.swapAut.rElem = 𝒪.rElem := by rfl

@[simp, grind =] theorem swapAut_invElem : 𝒪.swapAut.invElem = 𝒪.invElem := by rfl

@[simp, grind =] theorem swapAut_autD : 𝒪.swapAut.autD = 𝒪.autU := by rfl

@[simp, grind =] theorem swapAut_autU : 𝒪.swapAut.autU = 𝒪.autD := by rfl

@[simp, grind =] theorem swapAut_swapAut : 𝒪.swapAut.swapAut = 𝒪 := by rfl

end SwapAut

section TensorProduct

variable {R H H' : Type*} [CommSemiring R] [Semiring H] [Algebra R H]
  [Semiring H'] [Algebra R H']

private def tmulUnit {A B : Type*} [Semiring A] [Algebra R A] [Semiring B] [Algebra R B]
    (u : Aˣ) (v : Bˣ) : (A ⊗[R] B)ˣ :=
  ⟨u.val ⊗ₜ[R] v.val, (u⁻¹).val ⊗ₜ[R] (v⁻¹).val,
    by rw [TensorProduct.tmul_mul_tmul, Units.mul_inv, Units.mul_inv, TensorProduct.one_def],
    by rw [TensorProduct.tmul_mul_tmul, Units.inv_mul, Units.inv_mul, TensorProduct.one_def]⟩

private def opTensorAlgHom (A B : Type*) [Semiring A] [Algebra R A] [Semiring B] [Algebra R B] :
    Aᵐᵒᵖ ⊗[R] Bᵐᵒᵖ →ₐ[R] (A ⊗[R] B)ᵐᵒᵖ :=
  TensorProduct.algHomOfLinearMapTensorProduct (R := R) (S := R)
    ((MulOpposite.opLinearEquiv R).toLinearMap ∘ₗ _root_.TensorProduct.map
      (MulOpposite.opLinearEquiv R).symm.toLinearMap
      (MulOpposite.opLinearEquiv R).symm.toLinearMap)
    (fun _ _ _ _ ↦ by
      simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, _root_.TensorProduct.map_tmul,
        MulOpposite.coe_opLinearEquiv_symm, MulOpposite.coe_opLinearEquiv, MulOpposite.unop_mul]
      rw [← TensorProduct.tmul_mul_tmul, ← MulOpposite.op_mul])
    (by rw [LinearMap.comp_apply, _root_.TensorProduct.map_tmul]; simp [← TensorProduct.one_def])

private def tensorOpBridge (A B : Type*) [Semiring A] [Algebra R A] [Semiring B] [Algebra R B] :
    (A ⊗[R] Aᵐᵒᵖ) ⊗[R] (B ⊗[R] Bᵐᵒᵖ) →ₐ[R] (A ⊗[R] B) ⊗[R] (A ⊗[R] B)ᵐᵒᵖ :=
  (TensorProduct.map (AlgHom.id R (A ⊗[R] B)) (opTensorAlgHom (R := R) A B)).comp
    (TensorProduct.tensorTensorTensorComm R R R R A Aᵐᵒᵖ B Bᵐᵒᵖ).toAlgHom

private lemma map_congr_tensorComm (f₁ g₁ : H →ₐ[R] H) (f₂ g₂ : H' →ₐ[R] H')
    (z : H ⊗[R] H) (z' : H' ⊗[R] H') :
    TensorProduct.map (TensorProduct.map f₁ f₂) (TensorProduct.map g₁ g₂)
        (TensorProduct.tensorTensorTensorComm R R R R H H H' H' (z ⊗ₜ[R] z')) =
      TensorProduct.tensorTensorTensorComm R R R R H H H' H'
        (TensorProduct.map f₁ g₁ z ⊗ₜ[R] TensorProduct.map f₂ g₂ z') := by
  induction z using _root_.TensorProduct.inductionOn with
  | tmul _ _ => induction z' using _root_.TensorProduct.inductionOn with
    | tmul _ _ => rfl
    | add _ _ hu hv => simp only [_root_.TensorProduct.tmul_add, map_add, hu, hv]
  | add _ _ hu hv => simp only [_root_.TensorProduct.add_tmul, map_add, hu, hv]

private lemma tensorOpBridge_map (f₁ g₁ : H →ₐ[R] H) (f₂ g₂ : H' →ₐ[R] H')
    (z : H ⊗[R] H) (z' : H' ⊗[R] H') :
    tensorOpBridge (R := R) H H' (TensorProduct.opRightLinearEquiv R H H
          (TensorProduct.map f₁ g₁ z) ⊗ₜ[R] TensorProduct.opRightLinearEquiv R H' H'
          (TensorProduct.map f₂ g₂ z')) =
      TensorProduct.opRightLinearEquiv R (H ⊗[R] H') (H ⊗[R] H')
        (TensorProduct.map (TensorProduct.map f₁ f₂) (TensorProduct.map g₁ g₂)
          (TensorProduct.tensorTensorTensorComm R R R R H H H' H' (z ⊗ₜ[R] z'))) := by
  rw [map_congr_tensorComm]
  set w := TensorProduct.map f₁ g₁ z; set w' := TensorProduct.map f₂ g₂ z'
  induction w using _root_.TensorProduct.inductionOn with
  | tmul _ _ => induction w' using _root_.TensorProduct.inductionOn with
    | tmul _ _ =>
      simp only [tensorOpBridge, opTensorAlgHom, AlgHom.comp_apply,
        TensorProduct.opRightLinearEquiv_tmul, AlgEquiv.coe_toAlgHom,
        TensorProduct.tensorTensorTensorComm_tmul, TensorProduct.map_tmul, AlgHom.id_apply,
        TensorProduct.algHomOfLinearMapTensorProduct_apply, LinearMap.comp_apply,
        _root_.TensorProduct.map_tmul, LinearEquiv.coe_coe, MulOpposite.coe_opLinearEquiv_symm,
        MulOpposite.unop_op, MulOpposite.coe_opLinearEquiv]
    | add _ _ hu hv => simp only [_root_.TensorProduct.tmul_add, map_add, hu, hv]
  | add _ _ hu hv => simp only [_root_.TensorProduct.add_tmul, map_add, hu, hv]

private lemma tensorProduct_op_bridge_unit (f₁ g₁ f₂ g₂ : H →ₐ[R] H)
    (f₁' g₁' f₂' g₂' : H' →ₐ[R] H') (u₁ u₂ : H ⊗[R] H) (v₁ v₂ : H' ⊗[R] H')
    (hu : TensorProduct.opRightLinearEquiv R H H (TensorProduct.map f₁ g₁ u₁) *
      TensorProduct.opRightLinearEquiv R H H (TensorProduct.map f₂ g₂ u₂) = 1)
    (hv : TensorProduct.opRightLinearEquiv R H' H' (TensorProduct.map f₁' g₁' v₁) *
      TensorProduct.opRightLinearEquiv R H' H' (TensorProduct.map f₂' g₂' v₂) = 1) :
    TensorProduct.opRightLinearEquiv R (H ⊗[R] H') (H ⊗[R] H')
        (TensorProduct.map (TensorProduct.map f₁ f₁') (TensorProduct.map g₁ g₁')
          (TensorProduct.tensorTensorTensorComm R R R R H H H' H' (u₁ ⊗ₜ[R] v₁))) *
      TensorProduct.opRightLinearEquiv R (H ⊗[R] H') (H ⊗[R] H')
        (TensorProduct.map (TensorProduct.map f₂ f₂') (TensorProduct.map g₂ g₂')
          (TensorProduct.tensorTensorTensorComm R R R R H H H' H' (u₂ ⊗ₜ[R] v₂))) = 1 := by
  have hprod : (TensorProduct.opRightLinearEquiv R H H (TensorProduct.map f₁ g₁ u₁) ⊗ₜ[R]
      TensorProduct.opRightLinearEquiv R H' H' (TensorProduct.map f₁' g₁' v₁)) *
      (TensorProduct.opRightLinearEquiv R H H (TensorProduct.map f₂ g₂ u₂) ⊗ₜ[R]
      TensorProduct.opRightLinearEquiv R H' H' (TensorProduct.map f₂' g₂' v₂)) = 1 := by
    rw [TensorProduct.tmul_mul_tmul, hu, hv, ← TensorProduct.one_def]
  have h1 : tensorOpBridge (R := R) H H' 1 = 1 := by
    change tensorOpBridge (R := R) H H' ((1 ⊗ₜ[R] 1) ⊗ₜ[R] (1 ⊗ₜ[R] 1)) = 1
    simp only [tensorOpBridge, opTensorAlgHom, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom,
      TensorProduct.tensorTensorTensorComm_tmul, TensorProduct.map_tmul, AlgHom.id_apply,
      TensorProduct.algHomOfLinearMapTensorProduct_apply, LinearMap.comp_apply,
      _root_.TensorProduct.map_tmul, LinearEquiv.coe_coe, MulOpposite.coe_opLinearEquiv_symm,
      MulOpposite.unop_one, MulOpposite.coe_opLinearEquiv]
    simp [← TensorProduct.one_def]
  have h := congrArg (tensorOpBridge (R := R) H H') hprod
  rw [map_mul, h1, tensorOpBridge_map, tensorOpBridge_map] at h; exact h

private def yangBaxterTripleEquiv :
    (H ⊗[R] (H ⊗[R] H)) ⊗[R] (H' ⊗[R] (H' ⊗[R] H')) ≃ₐ[R]
      (H ⊗[R] H') ⊗[R] ((H ⊗[R] H') ⊗[R] (H ⊗[R] H')) :=
  (TensorProduct.tensorTensorTensorComm R R R R H (H ⊗[R] H) H' (H' ⊗[R] H')).trans
    (TensorProduct.congr AlgEquiv.refl (TensorProduct.tensorTensorTensorComm R R R R H H H' H'))

private lemma yangBaxterTripleEquiv_leg
    (f : H ⊗[R] H →ₐ[R] H ⊗[R] (H ⊗[R] H)) (f' : H' ⊗[R] H' →ₐ[R] H' ⊗[R] (H' ⊗[R] H'))
    (F : (H ⊗[R] H') ⊗[R] (H ⊗[R] H') →ₐ[R] (H ⊗[R] H') ⊗[R] ((H ⊗[R] H') ⊗[R] (H ⊗[R] H')))
    (h0 : ∀ a b c d, yangBaxterTripleEquiv (f (a ⊗ₜ[R] b) ⊗ₜ[R] f' (c ⊗ₜ[R] d)) =
      F (TensorProduct.tensorTensorTensorComm R R R R H H H' H'
        ((a ⊗ₜ[R] b) ⊗ₜ[R] (c ⊗ₜ[R] d)))) (z : H ⊗[R] H) (w : H' ⊗[R] H') :
    yangBaxterTripleEquiv (f z ⊗ₜ[R] f' w) =
      F (TensorProduct.tensorTensorTensorComm R R R R H H H' H' (z ⊗ₜ[R] w)) := by
  induction z using _root_.TensorProduct.inductionOn with
  | tmul a b => induction w using _root_.TensorProduct.inductionOn with
    | tmul c d => exact h0 a b c d
    | add _ _ hu hv => simp only [_root_.TensorProduct.tmul_add, map_add, hu, hv]
  | add _ _ hu hv => simp only [_root_.TensorProduct.add_tmul, map_add, hu, hv]

private lemma tensorProduct_map_diag (A : H ≃ₐ[R] H) (A' : H' ≃ₐ[R] H') (z : H ⊗[R] H)
    (z' : H' ⊗[R] H') (hA : TensorProduct.map A.toAlgHom A.toAlgHom z = z)
    (hA' : TensorProduct.map A'.toAlgHom A'.toAlgHom z' = z') :
    TensorProduct.map (TensorProduct.congr A A').toAlgHom (TensorProduct.congr A A').toAlgHom
        (TensorProduct.tensorTensorTensorComm R R R R H H H' H' (z ⊗ₜ[R] z')) =
      TensorProduct.tensorTensorTensorComm R R R R H H H' H' (z ⊗ₜ[R] z') := by
  change TensorProduct.map (TensorProduct.map A.toAlgHom A'.toAlgHom)
    (TensorProduct.map A.toAlgHom A'.toAlgHom) _ = _; rw [map_congr_tensorComm, hA, hA']

/-- Tensor product of two oriented quantum algebras `(H, r, D, U)` and `(H', r', D', U')` over
`R`, with tensor `Φ(r ⊗ r')` and automorphisms `D ⊗ D'` and `U ⊗ U'`. -/
def tensorProduct (𝒪 : OrientedQuantum R H) (𝒪' : OrientedQuantum R H') :
    OrientedQuantum R (H ⊗[R] H') where
  rUnit := Units.map
    (TensorProduct.tensorTensorTensorComm R R R R H H H' H').toAlgHom.toMonoidHom
    (tmulUnit (R := R) 𝒪.rUnit 𝒪'.rUnit)
  autD := TensorProduct.congr 𝒪.autD 𝒪'.autD
  autU := TensorProduct.congr 𝒪.autU 𝒪'.autU
  commute_aut := by
    rw [← TensorProduct.congr_trans, ← TensorProduct.congr_trans, 𝒪.commute_aut, 𝒪'.commute_aut]
  mul_opRight_eq_one := by
    rw [← TensorProduct.map_id]
    exact tensorProduct_op_bridge_unit 𝒪.autD.toAlgHom (AlgHom.id R H) (AlgHom.id R H)
      𝒪.autU.toAlgHom 𝒪'.autD.toAlgHom (AlgHom.id R H') (AlgHom.id R H') 𝒪'.autU.toAlgHom
      𝒪.invElem 𝒪.rElem 𝒪'.invElem 𝒪'.rElem 𝒪.mul_opRight_eq_one_elem 𝒪'.mul_opRight_eq_one_elem
  opRight_mul_eq_one := by
    rw [← TensorProduct.map_id]
    exact tensorProduct_op_bridge_unit (AlgHom.id R H) 𝒪.autU.toAlgHom 𝒪.autD.toAlgHom
      (AlgHom.id R H) (AlgHom.id R H') 𝒪'.autU.toAlgHom 𝒪'.autD.toAlgHom (AlgHom.id R H')
      𝒪.rElem 𝒪.invElem 𝒪'.rElem 𝒪'.invElem 𝒪.opRight_mul_eq_one_elem 𝒪'.opRight_mul_eq_one_elem
  map_autD_rElem := tensorProduct_map_diag 𝒪.autD 𝒪'.autD _ _ 𝒪.map_autD_rElem 𝒪'.map_autD_rElem
  map_autU_rElem := tensorProduct_map_diag 𝒪.autU 𝒪'.autU _ _ 𝒪.map_autU_rElem 𝒪'.map_autU_rElem
  yang_baxter_elem := by
    have h12 := yangBaxterTripleEquiv_leg (include12 H) (include12 H')
      (include12 (H ⊗[R] H')) (fun _ _ _ _ ↦ rfl) 𝒪.rUnit.val 𝒪'.rUnit.val
    have h13 := yangBaxterTripleEquiv_leg (include13 H) (include13 H')
      (include13 (H ⊗[R] H')) (fun _ _ _ _ ↦ rfl) 𝒪.rUnit.val 𝒪'.rUnit.val
    have h23 := yangBaxterTripleEquiv_leg (include23 H) (include23 H')
      (include23 (H ⊗[R] H')) (fun _ _ _ _ ↦ rfl) 𝒪.rUnit.val 𝒪'.rUnit.val
    have hYB := congrArg yangBaxterTripleEquiv
      (congrArg₂ (· ⊗ₜ[R] ·) 𝒪.yang_baxter_elem 𝒪'.yang_baxter_elem)
    have hval : (Units.map (TensorProduct.tensorTensorTensorComm R R R R H H H'
        H').toAlgHom.toMonoidHom (tmulUnit (R := R) 𝒪.rUnit 𝒪'.rUnit)).val =
        TensorProduct.tensorTensorTensorComm R R R R H H H' H'
          (𝒪.rUnit.val ⊗ₜ[R] 𝒪'.rUnit.val) := rfl
    rw [hval]; simpa only [← TensorProduct.tmul_mul_tmul, map_mul, h12, h13, h23] using hYB

variable (𝒪 : OrientedQuantum R H) (𝒪' : OrientedQuantum R H')

@[simp, grind =] theorem tensorProduct_rElem : (𝒪.tensorProduct 𝒪').rElem =
    TensorProduct.tensorTensorTensorComm R R R R H H H' H' (𝒪.rElem ⊗ₜ[R] 𝒪'.rElem) := by rfl

@[simp, grind =] theorem tensorProduct_invElem : (𝒪.tensorProduct 𝒪').invElem =
    TensorProduct.tensorTensorTensorComm R R R R H H H' H' (𝒪.invElem ⊗ₜ[R] 𝒪'.invElem) := by rfl

@[simp, grind =] theorem tensorProduct_autD :
    (𝒪.tensorProduct 𝒪').autD = TensorProduct.congr 𝒪.autD 𝒪'.autD := by rfl

@[simp, grind =] theorem tensorProduct_autU :
    (𝒪.tensorProduct 𝒪').autU = TensorProduct.congr 𝒪.autU 𝒪'.autU := by rfl

end TensorProduct

section Congr

variable {R H H' H'' : Type*} [CommSemiring R] [Semiring H] [Algebra R H]
  [Semiring H'] [Algebra R H'] [Semiring H''] [Algebra R H'']

private lemma congr_left_map (e : H ≃ₐ[R] H') (D : H ≃ₐ[R] H) (z : H ⊗[R] H) :
    TensorProduct.map e.toAlgHom e.toAlgHom (TensorProduct.map D.toAlgHom (AlgHom.id R H) z) =
      TensorProduct.map ((e.symm.trans D).trans e).toAlgHom (AlgHom.id R H')
        (TensorProduct.map e.toAlgHom e.toAlgHom z) := by
  rw [← AlgHom.comp_apply, ← AlgHom.comp_apply]
  exact AlgHom.congr_fun (TensorProduct.ext' fun _ _ ↦ by simp) z

private lemma congr_right_map (e : H ≃ₐ[R] H') (U : H ≃ₐ[R] H) (z : H ⊗[R] H) :
    TensorProduct.map e.toAlgHom e.toAlgHom (TensorProduct.map (AlgHom.id R H) U.toAlgHom z) =
      TensorProduct.map (AlgHom.id R H') ((e.symm.trans U).trans e).toAlgHom
        (TensorProduct.map e.toAlgHom e.toAlgHom z) := by
  rw [← AlgHom.comp_apply, ← AlgHom.comp_apply]
  exact AlgHom.congr_fun (TensorProduct.ext' fun _ _ ↦ by simp) z

private lemma congr_diag_map (e : H ≃ₐ[R] H') (A : H ≃ₐ[R] H) {z : H ⊗[R] H}
    (hz : TensorProduct.map A.toAlgHom A.toAlgHom z = z) :
    TensorProduct.map ((e.symm.trans A).trans e).toAlgHom ((e.symm.trans A).trans e).toAlgHom
        (TensorProduct.map e.toAlgHom e.toAlgHom z) =
      TensorProduct.map e.toAlgHom e.toAlgHom z := by
  have hcomp : (TensorProduct.map ((e.symm.trans A).trans e).toAlgHom
      ((e.symm.trans A).trans e).toAlgHom).comp (TensorProduct.map e.toAlgHom e.toAlgHom) =
      (TensorProduct.map e.toAlgHom e.toAlgHom).comp (TensorProduct.map A.toAlgHom A.toAlgHom) :=
    TensorProduct.ext' fun _ _ ↦ by simp
  rw [← AlgHom.comp_apply, hcomp, AlgHom.comp_apply, hz]

/-- Transport an oriented quantum algebra structure along `e : H ≃ₐ[R] H'`. -/
def congr (𝒪 : OrientedQuantum R H) (e : H ≃ₐ[R] H') : OrientedQuantum R H' where
  rUnit := Units.map (TensorProduct.congr e e).toAlgHom.toMonoidHom 𝒪.rUnit
  autD := (e.symm.trans 𝒪.autD).trans e; autU := (e.symm.trans 𝒪.autU).trans e
  commute_aut := by
    ext x; simp only [AlgEquiv.trans_apply, AlgEquiv.symm_apply_apply]
    exact congrArg e (𝒪.commute_aut_apply (e.symm x))
  mul_opRight_eq_one := by
    have h := congrArg (TensorProduct.congr e e.op) 𝒪.mul_opRight_eq_one
    rwa [map_mul, map_one, TensorProduct.congr_op_opRightLinearEquiv,
      TensorProduct.congr_op_opRightLinearEquiv, congr_left_map, congr_right_map] at h
  opRight_mul_eq_one := by
    have h := congrArg (TensorProduct.congr e e.op) 𝒪.opRight_mul_eq_one
    rwa [map_mul, map_one, TensorProduct.congr_op_opRightLinearEquiv,
      TensorProduct.congr_op_opRightLinearEquiv, congr_right_map, congr_left_map] at h
  map_autD_rElem := congr_diag_map e 𝒪.autD 𝒪.map_autD_rElem
  map_autU_rElem := congr_diag_map e 𝒪.autU 𝒪.map_autU_rElem
  yang_baxter_elem := by
    let e₂ := TensorProduct.map e.toAlgHom e.toAlgHom
    let e₃ := TensorProduct.congr e (TensorProduct.congr e e)
    have h12 : e₃.toAlgHom.comp (include12 H) =
        (include12 H').comp e₂ := TensorProduct.ext' fun _ _ ↦ by simp [e₂, e₃]
    have h13 : e₃.toAlgHom.comp (include13 H) =
        (include13 H').comp e₂ := TensorProduct.ext' fun _ _ ↦ by simp [e₂, e₃]
    have h23 : e₃.toAlgHom.comp (include23 H) =
        (include23 H').comp e₂ := TensorProduct.ext' fun _ _ ↦ by simp [e₂, e₃]
    have h := congrArg e₃ 𝒪.yang_baxter_elem; simp only [map_mul] at h
    change include12 H' (e₂ 𝒪.rUnit.val) *
        include13 H' (e₂ 𝒪.rUnit.val) *
        include23 H' (e₂ 𝒪.rUnit.val) =
      include23 H' (e₂ 𝒪.rUnit.val) *
        include13 H' (e₂ 𝒪.rUnit.val) *
        include12 H' (e₂ 𝒪.rUnit.val)
    simpa only [← AlgEquiv.coe_toAlgHom, ← AlgHom.comp_apply, h12, h13, h23] using h

variable (𝒪 : OrientedQuantum R H)

@[simp, grind =] theorem congr_rElem (e : H ≃ₐ[R] H') :
    (𝒪.congr e).rElem = TensorProduct.map e.toAlgHom e.toAlgHom 𝒪.rElem := by rfl

@[simp, grind =] theorem congr_invElem (e : H ≃ₐ[R] H') :
    (𝒪.congr e).invElem = TensorProduct.map e.toAlgHom e.toAlgHom 𝒪.invElem := by rfl

@[simp, grind =] theorem congr_autD (e : H ≃ₐ[R] H') :
    (𝒪.congr e).autD = (e.symm.trans 𝒪.autD).trans e := by rfl

@[simp, grind =] theorem congr_autU (e : H ≃ₐ[R] H') :
    (𝒪.congr e).autU = (e.symm.trans 𝒪.autU).trans e := by rfl

@[simp, grind =] theorem congr_refl : 𝒪.congr AlgEquiv.refl = 𝒪 := by
  ext1
  · apply Units.ext
    change TensorProduct.map (AlgHom.id R H) (AlgHom.id R H) 𝒪.rUnit.val = 𝒪.rUnit.val
    rw [TensorProduct.map_id, AlgHom.id_apply]
  · ext x; simp
  · ext x; simp

@[simp, grind =] theorem congr_trans (e₁ : H ≃ₐ[R] H') (e₂ : H' ≃ₐ[R] H'') :
    (𝒪.congr e₁).congr e₂ = 𝒪.congr (e₁.trans e₂) := by
  ext1
  · apply Units.ext
    exact AlgHom.congr_fun (TensorProduct.ext' fun _ _ ↦ rfl :
      (TensorProduct.map e₂.toAlgHom e₂.toAlgHom).comp
        (TensorProduct.map e₁.toAlgHom e₁.toAlgHom) =
        TensorProduct.map (e₁.trans e₂).toAlgHom (e₁.trans e₂).toAlgHom) 𝒪.rUnit.val
  · ext x; simp
  · ext x; simp

end Congr

end OrientedQuantum

end Algebra

/-! ### 3. Quasitriangular Hopf Algebra Bridge -/

namespace HopfAlgebra

variable {R H : Type*} [CommSemiring R] [Semiring H] [HopfAlgebra R H]
  (hS : Function.Bijective (HopfAlgebra.antipode R : H →ₗ[R] H))

/-- The inverse antipode `S⁻¹` as an `R`-algebra equivalence `H ≃ₐ[R] Hᵐᵒᵖ`. -/
noncomputable def invAntipodeAlgEquivOp : H ≃ₐ[R] Hᵐᵒᵖ :=
  let fwd : H →ₐ[R] Hᵐᵒᵖ := AlgHom.ofLinearMap
    ((MulOpposite.opLinearEquiv R).toLinearMap ∘ₗ TauCeti.HopfAlgebra.inverseAntipode hS)
    (MulOpposite.op_injective (by simp))
    (fun _ _ ↦ MulOpposite.op_injective (by simp [TauCeti.HopfAlgebra.inverseAntipode_mul]))
  let bwd : Hᵐᵒᵖ →ₐ[R] H := AlgHom.ofLinearMap
    ((HopfAlgebra.antipode R).comp (MulOpposite.opLinearEquiv R).symm.toLinearMap)
    (by simp) (fun _ _ ↦ by simp [HopfAlgebra.antipode_mul_antidistrib])
  AlgEquiv.ofAlgHom fwd bwd
    (AlgHom.ext fun x ↦ MulOpposite.unop_injective (by
      change TauCeti.HopfAlgebra.inverseAntipode hS (HopfAlgebra.antipode R x.unop) = x.unop
      exact TauCeti.HopfAlgebra.inverseAntipode_antipode hS x.unop))
    (AlgHom.ext fun x ↦ by
      change HopfAlgebra.antipode R (TauCeti.HopfAlgebra.inverseAntipode hS x) = x
      exact TauCeti.HopfAlgebra.antipode_inverseAntipode hS x)

@[simp, grind =] theorem invAntipodeAlgEquivOp_symm_apply (x : Hᵐᵒᵖ) :
    (invAntipodeAlgEquivOp hS).symm x = HopfAlgebra.antipode R x.unop := by rfl

@[simp, grind =] theorem invAntipodeAlgEquivOp_apply (h : H) : invAntipodeAlgEquivOp hS h =
    MulOpposite.op ((LinearEquiv.ofBijective (HopfAlgebra.antipode R) hS).symm h) := by
  apply MulOpposite.unop_injective; apply hS.injective
  rw [← invAntipodeAlgEquivOp_symm_apply hS, AlgEquiv.symm_apply_apply, MulOpposite.unop_op]
  exact ((LinearEquiv.ofBijective (HopfAlgebra.antipode R) hS).apply_symm_apply h).symm

/-- The inverse square `S⁻²` of a bijective antipode as `H ≃ₐ[R] H`. -/
noncomputable def invAntipodeSqAlgEquiv : H ≃ₐ[R] H :=
  let e := invAntipodeAlgEquivOp hS; e.trans (e.op.trans (AlgEquiv.opOp R H).symm)

@[simp, grind =] theorem invAntipodeSqAlgEquiv_symm_apply (h : H) :
    (invAntipodeSqAlgEquiv hS).symm h = HopfAlgebra.antipode R (HopfAlgebra.antipode R h) := by
  rfl

@[simp, grind =] theorem invAntipodeSqAlgEquiv_apply (h : H) : invAntipodeSqAlgEquiv hS h =
    (LinearEquiv.ofBijective (HopfAlgebra.antipode R) hS).symm
      ((LinearEquiv.ofBijective (HopfAlgebra.antipode R) hS).symm h) := by
  apply hS.injective; apply hS.injective
  rw [← invAntipodeSqAlgEquiv_symm_apply hS, AlgEquiv.symm_apply_apply]
  have hid (y : H) : HopfAlgebra.antipode R
      ((LinearEquiv.ofBijective (HopfAlgebra.antipode R) hS).symm y) = y :=
    (LinearEquiv.ofBijective (HopfAlgebra.antipode R) hS).apply_symm_apply y
  rw [hid, hid]

/-- Applying `S²` after `S⁻²` yields the identity. -/
theorem antipode_antipode_invAntipodeSqAlgEquiv (h : H) :
    HopfAlgebra.antipode R (HopfAlgebra.antipode R (invAntipodeSqAlgEquiv hS h)) = h := by
  rw [← invAntipodeSqAlgEquiv_symm_apply hS, AlgEquiv.symm_apply_apply]

/-- Applying `S⁻²` after `S²` yields the identity. -/
theorem invAntipodeSqAlgEquiv_antipode_antipode (h : H) :
    invAntipodeSqAlgEquiv hS (HopfAlgebra.antipode R (HopfAlgebra.antipode R h)) = h := by
  rw [← invAntipodeSqAlgEquiv_symm_apply hS, AlgEquiv.apply_symm_apply]

end HopfAlgebra

namespace Bialgebra

section ComulCounitUnit

variable {R H : Type*} [CommSemiring R] [Semiring H] [HopfAlgebra R H]

private lemma contract12_comul_left (f : H ⊗[R] H →ₗ[R] H)
    (hf : ∀ x : H, f (Coalgebra.comul (R := R) x) = algebraMap R H (Coalgebra.counit x))
    (z : H ⊗[R] H) : (f.rTensor H ∘ₗ (_root_.TensorProduct.assoc R H H H).symm.toLinearMap)
        (Algebra.TensorProduct.assoc R R R H H H
          ((Algebra.TensorProduct.map (Bialgebra.comulAlgHom R H) (AlgHom.id R H)) z)) =
      1 ⊗ₜ[R] _root_.TensorProduct.lid R H (Coalgebra.counit.rTensor H z) := by
  let M := f.rTensor H ∘ₗ (_root_.TensorProduct.assoc R H H H).symm.toLinearMap
  have hassoc (w : H ⊗[R] H) (y : H) :
      M (Algebra.TensorProduct.assoc R R R H H H (w ⊗ₜ[R] y)) = f w ⊗ₜ[R] y := by
    induction w using _root_.TensorProduct.inductionOn with
    | tmul _ _ => rfl
    | add _ _ hu hv => simp only [_root_.TensorProduct.add_tmul, map_add, hu, hv]
  induction z using _root_.TensorProduct.inductionOn with
  | tmul x y =>
    rw [Algebra.TensorProduct.map_tmul, Bialgebra.comulAlgHom_apply, AlgHom.id_apply, hassoc, hf,
      LinearMap.rTensor_tmul, _root_.TensorProduct.lid_tmul, Algebra.algebraMap_eq_smul_one,
      _root_.TensorProduct.smul_tmul, _root_.TensorProduct.tmul_smul]
  | add _ _ hu hv => simp only [map_add, _root_.TensorProduct.tmul_add, hu, hv]

/-- Under the left hexagon coproduct axiom and left counit normalization in a Hopf algebra,
`(S ⊗ id)(r)` is a two-sided inverse of `r` in `H ⊗[R] H`. -/
theorem mul_rTensor_antipode_of_comul_left_counit (r : H ⊗[R] H)
    (hleft : Algebra.TensorProduct.assoc R R R H H H
        ((Algebra.TensorProduct.map (Bialgebra.comulAlgHom R H) (AlgHom.id R H)) r) =
      include13 H r * include23 H r)
    (hcounitL : _root_.TensorProduct.lid R H (Coalgebra.counit.rTensor H r) = 1) :
    r * (HopfAlgebra.antipode R).rTensor H r = 1 ∧
      (HopfAlgebra.antipode R).rTensor H r * r = 1 := by
  let S := HopfAlgebra.antipode R (A := H)
  let M12R := (LinearMap.mul' R H ∘ₗ S.lTensor H).rTensor H ∘ₗ
    (_root_.TensorProduct.assoc R H H H).symm.toLinearMap
  let M12L := (LinearMap.mul' R H ∘ₗ S.rTensor H).rTensor H ∘ₗ
    (_root_.TensorProduct.assoc R H H H).symm.toLinearMap
  have hM12R_left := contract12_comul_left (LinearMap.mul' R H ∘ₗ S.lTensor H)
    (fun x ↦ HopfAlgebra.mul_antipode_lTensor_comul_apply x) r
  have hM12L_left := contract12_comul_left (LinearMap.mul' R H ∘ₗ S.rTensor H)
    (fun x ↦ HopfAlgebra.mul_antipode_rTensor_comul_apply x) r
  have hM12R_prod (u v : H ⊗[R] H) :
      M12R (include13 H u * include23 H v) =
        u * S.rTensor H v := by
    induction u using _root_.TensorProduct.inductionOn with
    | tmul _ _ => induction v using _root_.TensorProduct.inductionOn with
      | tmul _ _ => simp [M12R]
      | add _ _ hv₁ hv₂ => rw [map_add, mul_add, map_add, hv₁, hv₂, ← mul_add, ← map_add]
    | add _ _ hu₁ hu₂ => rw [map_add, add_mul, map_add, hu₁, hu₂, ← add_mul]
  have hM12L_prod (u v : H ⊗[R] H) :
      M12L (include13 H u * include23 H v) =
        S.rTensor H u * v := by
    induction u using _root_.TensorProduct.inductionOn with
    | tmul _ _ => induction v using _root_.TensorProduct.inductionOn with
      | tmul _ _ => simp [M12L]
      | add _ _ hv₁ hv₂ => rw [map_add, mul_add, map_add, hv₁, hv₂, ← mul_add]
    | add _ _ hu₁ hu₂ => rw [map_add, add_mul, map_add, hu₁, hu₂, ← add_mul, ← map_add]
  have hR := congrArg M12R hleft; have hL := congrArg M12L hleft
  rw [hM12R_left, hcounitL, ← Algebra.TensorProduct.one_def, hM12R_prod] at hR
  rw [hM12L_left, hcounitL, ← Algebra.TensorProduct.one_def, hM12L_prod] at hL
  exact ⟨hR.symm, hL.symm⟩

/-- Invertibility criterion for an $R$-matrix tensor in a Hopf algebra: the left hexagon law and
left counit normalization imply `IsUnit r`. -/
theorem isUnit_of_comul_left_counit (r : H ⊗[R] H)
    (hleft : Algebra.TensorProduct.assoc R R R H H H
        ((Algebra.TensorProduct.map (Bialgebra.comulAlgHom R H) (AlgHom.id R H)) r) =
      include13 H r * include23 H r)
    (hcounitL : _root_.TensorProduct.lid R H (Coalgebra.counit.rTensor H r) = 1) : IsUnit r :=
  let h := mul_rTensor_antipode_of_comul_left_counit r hleft hcounitL
  ⟨⟨r, (HopfAlgebra.antipode R).rTensor H r, h.1, h.2⟩, rfl⟩

section OfComulCounit

variable (r : H ⊗[R] H)
  (hcomm : ∀ x : H, _root_.TensorProduct.comm R H H (Coalgebra.comul x) * r =
    r * Coalgebra.comul x)
  (hleft : Algebra.TensorProduct.assoc R R R H H H
      ((Algebra.TensorProduct.map (Bialgebra.comulAlgHom R H) (AlgHom.id R H)) r) =
    include13 H r * include23 H r)
  (hright : (Algebra.TensorProduct.map (AlgHom.id R H) (Bialgebra.comulAlgHom R H)) r =
    include13 H r * include12 H r)
  (hcounitL : _root_.TensorProduct.lid R H (Coalgebra.counit.rTensor H r) = 1)

/-- Construct a `UniversalRMatrix R H` on a Hopf algebra from quasi-cocommutativity, both hexagon
laws, and left counit normalization. -/
def UniversalRMatrix.ofComulCounit : UniversalRMatrix R H where
  rUnit := let h := mul_rTensor_antipode_of_comul_left_counit r hleft hcounitL
    ⟨r, (HopfAlgebra.antipode R).rTensor H r, h.1, h.2⟩
  comulOp_mul_eq := hcomm; comul_left := hleft; comul_right := hright

@[simp, grind =] theorem UniversalRMatrix.ofComulCounit_rElem :
    (UniversalRMatrix.ofComulCounit r hcomm hleft hright hcounitL).rElem = r := by rfl

@[simp, grind =] theorem UniversalRMatrix.ofComulCounit_invElem :
    (UniversalRMatrix.ofComulCounit r hcomm hleft hright hcounitL).invElem =
      (HopfAlgebra.antipode R).rTensor H r := by rfl

end OfComulCounit

end ComulCounitUnit

namespace UniversalRMatrix

section ToOrientedQuantum

variable {R H : Type*} [CommSemiring R] [Semiring H] [HopfAlgebra R H]

private lemma invAntipodeAlgEquivOp_antipode
    (hS : Function.Bijective (HopfAlgebra.antipode R : H →ₗ[R] H)) (b : H) :
    HopfAlgebra.invAntipodeAlgEquivOp hS (HopfAlgebra.antipode R b) = MulOpposite.op b := by
  apply (HopfAlgebra.invAntipodeAlgEquivOp hS).symm.injective; simp

private lemma op_invAntipodeSqAlgEquiv_antipode
    (hS : Function.Bijective (HopfAlgebra.antipode R : H →ₗ[R] H)) (b : H) :
    MulOpposite.op (HopfAlgebra.invAntipodeSqAlgEquiv hS (HopfAlgebra.antipode R b)) =
      HopfAlgebra.invAntipodeAlgEquivOp hS b := by
  apply MulOpposite.unop_injective; apply hS.injective
  have h2 : HopfAlgebra.antipode R (HopfAlgebra.invAntipodeAlgEquivOp hS b).unop = b := by
    rw [← HopfAlgebra.invAntipodeAlgEquivOp_symm_apply hS, AlgEquiv.symm_apply_apply]
  exact (hS.injective (HopfAlgebra.antipode_antipode_invAntipodeSqAlgEquiv hS _)).trans h2.symm

variable (𝓡 : UniversalRMatrix R H)

private lemma toOrientedQuantum_op_prod :
    Algebra.TensorProduct.opRightLinearEquiv R H H ((Algebra.TensorProduct.map
        (AlgEquiv.refl : H ≃ₐ[R] H).toAlgHom (AlgHom.id R H)) (𝓡.rUnit⁻¹).val) *
      Algebra.TensorProduct.opRightLinearEquiv R H H ((Algebra.TensorProduct.map (AlgHom.id R H)
        (HopfAlgebra.invAntipodeSqAlgEquiv 𝓡.antipode_bijective).toAlgHom) 𝓡.rUnit.val) = 1 ∧
    Algebra.TensorProduct.opRightLinearEquiv R H H ((Algebra.TensorProduct.map (AlgHom.id R H)
        (HopfAlgebra.invAntipodeSqAlgEquiv 𝓡.antipode_bijective).toAlgHom) 𝓡.rUnit.val) *
      Algebra.TensorProduct.opRightLinearEquiv R H H ((Algebra.TensorProduct.map
        (AlgEquiv.refl : H ≃ₐ[R] H).toAlgHom (AlgHom.id R H)) (𝓡.rUnit⁻¹).val) = 1 := by
  let e := HopfAlgebra.invAntipodeAlgEquivOp 𝓡.antipode_bijective
  let U := HopfAlgebra.invAntipodeSqAlgEquiv 𝓡.antipode_bijective
  let Ψ : H ⊗[R] H →ₐ[R] H ⊗[R] Hᵐᵒᵖ := Algebra.TensorProduct.map (AlgHom.id R H) e.toAlgHom
  have hΨ_lTensor (z : H ⊗[R] H) : Ψ ((HopfAlgebra.antipode R).lTensor H z) =
      Algebra.TensorProduct.opRightLinearEquiv R H H z := by
    induction z using _root_.TensorProduct.inductionOn with
    | tmul a b =>
      simp only [Ψ, LinearMap.lTensor_tmul, Algebra.TensorProduct.map_tmul, AlgHom.id_apply,
        Algebra.TensorProduct.opRightLinearEquiv_tmul]
      exact congrArg (a ⊗ₜ[R] ·) (invAntipodeAlgEquivOp_antipode 𝓡.antipode_bijective b)
    | add _ _ hu hv => simp only [map_add, hu, hv]
  have hΨ_U (z : H ⊗[R] H) : Ψ z = Algebra.TensorProduct.opRightLinearEquiv R H H
      ((Algebra.TensorProduct.map (AlgHom.id R H) U.toAlgHom)
        ((HopfAlgebra.antipode R).lTensor H z)) := by
    induction z using _root_.TensorProduct.inductionOn with
    | tmul a b =>
      simp only [Ψ, LinearMap.lTensor_tmul, Algebra.TensorProduct.map_tmul, AlgHom.id_apply,
        Algebra.TensorProduct.opRightLinearEquiv_tmul]
      exact congrArg (a ⊗ₜ[R] ·) (op_invAntipodeSqAlgEquiv_antipode 𝓡.antipode_bijective b).symm
    | add _ _ hu hv => simp only [map_add, hu, hv]
  have h1 : Ψ 𝓡.rElem = Algebra.TensorProduct.opRightLinearEquiv R H H 𝓡.invElem := by
    conv_lhs => rw [← 𝓡.lTensor_antipode_invElem]; exact hΨ_lTensor 𝓡.invElem
  have h2 : Ψ 𝓡.invElem = Algebra.TensorProduct.opRightLinearEquiv R H H
      ((Algebra.TensorProduct.map (AlgHom.id R H) U.toAlgHom) 𝓡.rElem) := by
    rw [hΨ_U, 𝓡.lTensor_antipode_invElem]
  have hid : Algebra.TensorProduct.map (AlgEquiv.refl : H ≃ₐ[R] H).toAlgHom (AlgHom.id R H)
      (𝓡.rUnit⁻¹).val = 𝓡.invElem := by
    change Algebra.TensorProduct.map (AlgHom.id R H) (AlgHom.id R H) 𝓡.invElem = 𝓡.invElem
    rw [Algebra.TensorProduct.map_id, AlgHom.id_apply]
  refine ⟨?_, ?_⟩
  · have h := congrArg Ψ 𝓡.rElem_mul_invElem
    rw [map_mul, map_one, h1, h2] at h; simpa only [hid, ← rElem_def] using h
  · have h := congrArg Ψ 𝓡.invElem_mul_rElem
    rw [map_mul, map_one, h1, h2] at h; simpa only [hid, ← rElem_def] using h

/-- Every quasitriangular Hopf algebra `(H, ℛ)` gives an oriented quantum algebra
`(H, ℛ, id_H, S⁻²)`. -/
noncomputable def toOrientedQuantum : Algebra.OrientedQuantum R H where
  rUnit := 𝓡.rUnit; autD := AlgEquiv.refl
  autU := HopfAlgebra.invAntipodeSqAlgEquiv 𝓡.antipode_bijective; commute_aut := rfl
  mul_opRight_eq_one := (toOrientedQuantum_op_prod 𝓡).1
  opRight_mul_eq_one := (toOrientedQuantum_op_prod 𝓡).2
  map_autD_rElem := by
    change Algebra.TensorProduct.map (AlgHom.id R H) (AlgHom.id R H) 𝓡.rUnit.val = 𝓡.rUnit.val
    rw [Algebra.TensorProduct.map_id, AlgHom.id_apply]
  map_autU_rElem := by
    let U := HopfAlgebra.invAntipodeSqAlgEquiv 𝓡.antipode_bijective
    let S := HopfAlgebra.antipode R (A := H)
    have hS2 : Algebra.TensorProduct.map U.symm.toAlgHom U.symm.toAlgHom 𝓡.rUnit.val =
        𝓡.rUnit.val := by
      have hss : _root_.TensorProduct.map S S 𝓡.rElem = 𝓡.rElem := 𝓡.map_antipode_rElem
      have h1 : (Algebra.TensorProduct.map U.symm.toAlgHom U.symm.toAlgHom).toLinearMap =
          (_root_.TensorProduct.map S S).comp (_root_.TensorProduct.map S S) :=
        _root_.TensorProduct.ext' fun _ _ ↦ rfl
      exact (LinearMap.congr_fun h1 𝓡.rUnit.val).trans (by
        change _root_.TensorProduct.map S S (_root_.TensorProduct.map S S 𝓡.rElem) = 𝓡.rElem
        rw [hss, hss])
    have hcongr := congrArg (Algebra.TensorProduct.congr U U) hS2
    simpa only [Algebra.TensorProduct.congr_apply, ← AlgHom.comp_apply,
      show (Algebra.TensorProduct.map U.toAlgHom U.toAlgHom).comp
        (Algebra.TensorProduct.map U.symm.toAlgHom U.symm.toAlgHom) = AlgHom.id R (H ⊗[R] H) from
        Algebra.TensorProduct.ext' fun _ _ ↦ by simp, AlgHom.id_apply] using hcongr.symm
  yang_baxter_elem := 𝓡.yang_baxter_elem

@[simp, grind =] theorem toOrientedQuantum_rUnit : 𝓡.toOrientedQuantum.rUnit = 𝓡.rUnit := by rfl

@[simp, grind =] theorem toOrientedQuantum_rElem : 𝓡.toOrientedQuantum.rElem = 𝓡.rElem := by rfl

@[simp, grind =] theorem toOrientedQuantum_invElem :
    𝓡.toOrientedQuantum.invElem = 𝓡.invElem := by rfl

@[simp, grind =] theorem toOrientedQuantum_autD :
    𝓡.toOrientedQuantum.autD = AlgEquiv.refl := by rfl

@[simp, grind =] theorem toOrientedQuantum_autU :
    𝓡.toOrientedQuantum.autU = HopfAlgebra.invAntipodeSqAlgEquiv 𝓡.antipode_bijective := by rfl

end ToOrientedQuantum

end UniversalRMatrix

end Bialgebra

/-! ### 4. Concrete Non-Degenerate Witnesses on Sweedler's Four-Dimensional Hopf Algebra -/

namespace HopfAlgebra.SweedlerFour

section Witnesses

open Bialgebra

private def cx2Op (R : Type*) [CommRing R] : SweedlerFour R ⊗[R] (SweedlerFour R)ᵐᵒᵖ →ₗ[R] R :=
  (_root_.TensorProduct.lid R R).toLinearMap ∘ₗ
    _root_.TensorProduct.map cxHom (cxHom ∘ₗ (MulOpposite.opLinearEquiv R).symm.toLinearMap)

private lemma cx2Op_opRight_mul {R : Type*} [CommRing R] (a b c d : SweedlerFour R) :
    cx2Op R (Algebra.TensorProduct.opRightLinearEquiv R (SweedlerFour R) (SweedlerFour R)
        (a ⊗ₜ[R] b) * Algebra.TensorProduct.opRightLinearEquiv R (SweedlerFour R) (SweedlerFour R)
        (c ⊗ₜ[R] d)) = (a * c).cx * (d * b).cx := by
  simp [cx2Op, Algebra.TensorProduct.opRightLinearEquiv_tmul, Algebra.TensorProduct.tmul_mul_tmul,
    ← MulOpposite.op_mul]

/-- On `SweedlerFour R` (`2 ∈ Rˣ`, `[Nontrivial R]`), the oriented quantum algebra induced by
`radfordRMatrix μ` has a nontrivial automorphism `autU ≠ AlgEquiv.refl`. -/
theorem radfordRMatrix_toOrientedQuantum_autU_ne_refl {R : Type*} [CommRing R]
    [Invertible (2 : R)] [Nontrivial R] (μ : R) :
    (UniversalRMatrix.toOrientedQuantum (radfordRMatrix μ)).autU ≠ AlgEquiv.refl := by
  intro heq
  have hx := congrArg (fun e : SweedlerFour R ≃ₐ[R] SweedlerFour R ↦ e.symm x) heq
  rw [UniversalRMatrix.toOrientedQuantum_autU, AlgEquiv.refl_symm,
    HopfAlgebra.invAntipodeSqAlgEquiv_symm_apply, antipode_sq_x] at hx
  have hcx := congrArg cx hx
  simp only [AlgEquiv.coe_refl, id_eq, neg_cx, x_cx] at hcx
  have h2 : (2 : R) = 0 := by
    calc (2 : R) = 1 + 1 := one_add_one_eq_two.symm
      _ = -1 + 1 := by rw [hcx]
      _ = 0 := neg_add_cancel 1
  exact one_ne_zero (((mul_invOf_self (2 : R)).symm.trans (congrArg (· * ⅟(2 : R)) h2)).trans
    (zero_mul _))

/-- On `SweedlerFour R` (`2 ∈ Rˣ`, `[Nontrivial R]`), `(radfordRMatrix μ).rUnit ≠ 1`. -/
theorem radfordRMatrix_rUnit_ne_one {R : Type*} [CommRing R] [Invertible (2 : R)] [Nontrivial R]
    (μ : R) : (radfordRMatrix μ).rUnit ≠ 1 := by
  intro heq
  have hval := congrArg Units.val heq; change (radfordRMatrix μ).rElem = 1 at hval
  let φ : SweedlerFour R ⊗[R] SweedlerFour R →ₗ[R] R :=
    (_root_.TensorProduct.lid R R).toLinearMap ∘ₗ _root_.TensorProduct.map c1Hom cgHom
  have hφ := congrArg (fun z ↦ (2 : R) * φ z) hval
  simp only [radfordRMatrix_rElem, radfordRZero_def, φ, map_add, map_sub, map_smul,
    LinearMap.comp_apply, _root_.TensorProduct.map_tmul, LinearEquiv.coe_coe,
    _root_.TensorProduct.lid_tmul, c1Hom_apply, cgHom_apply, one_c1, g_c1, x_c1, gx_c1, one_cg,
    g_cg, x_cg, gx_cg, Algebra.TensorProduct.one_def, smul_eq_mul, mul_one, mul_zero, add_zero,
    zero_add, sub_zero, mul_invOf_self] at hφ
  exact one_ne_zero hφ

/-- Over any nontrivial commutative ring `R` with `2 ∈ Rˣ`, `(radfordRMatrix 1).rUnit` fails to
be an oriented quantum algebra with trivial automorphisms `(AlgEquiv.refl, AlgEquiv.refl)`. -/
theorem not_isOrientedQuantum_radfordRMatrix_refl {R : Type*} [CommRing R] [Invertible (2 : R)]
    [Nontrivial R] :
    ¬ Algebra.IsOrientedQuantum (radfordRMatrix (1 : R)).rUnit AlgEquiv.refl AlgEquiv.refl := by
  intro h; have hmul := h.2.1
  have hrefl : (AlgEquiv.refl : SweedlerFour R ≃ₐ[R] SweedlerFour R).toAlgHom =
      AlgHom.id R (SweedlerFour R) := rfl
  simp only [hrefl, Algebra.TensorProduct.map_id, AlgHom.id_apply] at hmul
  let t : SweedlerFour R ⊗[R] SweedlerFour R :=
    x ⊗ₜ[R] x - x ⊗ₜ[R] gx + gx ⊗ₜ[R] x + gx ⊗ₜ[R] gx
  let t' : SweedlerFour R ⊗[R] SweedlerFour R :=
    x ⊗ₜ[R] x + x ⊗ₜ[R] gx - gx ⊗ₜ[R] x + gx ⊗ₜ[R] gx
  have hr : (radfordRMatrix (1 : R)).rUnit.val = radfordRZero + ⅟(2 : R) • t := by
    rw [← UniversalRMatrix.rElem_def, radfordRMatrix_rElem, one_mul]
  have hrInv : ((radfordRMatrix (1 : R)).rUnit⁻¹ : (SweedlerFour R ⊗[R] SweedlerFour R)ˣ).val =
      radfordRZero + ⅟(2 : R) • t' := by
    rw [← UniversalRMatrix.invElem_def, radfordRMatrix_invElem, one_mul]
  have hφ := congrArg (cx2Op R) hmul; rw [hrInv, hr] at hφ
  simp only [map_add, map_sub, map_smul, add_mul, mul_add, sub_mul, mul_sub, smul_mul_assoc,
    mul_smul_comm, radfordRZero_def, t, t', cx2Op_opRight_mul, one_mul, mul_one, g_mul_g, g_mul_x,
    x_mul_g, g_mul_gx, gx_mul_g, x_mul_x, x_mul_gx, gx_mul_x, gx_mul_gx, zero_cx, neg_cx, one_cx,
    g_cx, x_cx, gx_cx, smul_eq_mul, mul_zero, zero_mul, add_zero, zero_add, sub_zero,
    neg_zero] at hφ
  have h1 : cx2Op R (1 : SweedlerFour R ⊗[R] (SweedlerFour R)ᵐᵒᵖ) = 0 := by
    simp [cx2Op, Algebra.TensorProduct.one_def]
  have hsum : ⅟(2 : R) * ⅟(2 : R) + ⅟(2 : R) * ⅟(2 : R) + (0 - ⅟(2 : R) * (⅟(2 : R) * -1)) -
      ⅟(2 : R) * (⅟(2 : R) * -1) + (⅟(2 : R) * ⅟(2 : R) - ⅟(2 : R) * (⅟(2 : R) * -1) +
      ⅟(2 : R) * ⅟(2 : R) + (0 - ⅟(2 : R) * (⅟(2 : R) * -1))) = 2 := by
    calc _ = 2 * ((⅟(2 : R) * 2) * (⅟(2 : R) * 2)) := by ring
      _ = 2 := by rw [invOf_mul_self, mul_one, mul_one]
  rw [h1, hsum] at hφ
  exact one_ne_zero (((invOf_mul_self (2 : R)).symm.trans (congrArg (⅟(2 : R) * ·) hφ)).trans
    (mul_zero _))

/-- Non-degenerate positive witness for `Algebra.OrientedQuantum` on `SweedlerFour ℚ`, with
`rUnit ≠ 1` and `autU ≠ AlgEquiv.refl`. -/
theorem exists_orientedQuantum_sweedlerFour :
    ∃ 𝒪 : Algebra.OrientedQuantum ℚ (SweedlerFour ℚ),
      𝒪.rUnit ≠ 1 ∧ 𝒪.autU ≠ AlgEquiv.refl := by
  let _ : Invertible (2 : ℚ) := invertibleOfNonzero (by norm_num)
  exact ⟨UniversalRMatrix.toOrientedQuantum (radfordRMatrix (1 : ℚ)),
    radfordRMatrix_rUnit_ne_one 1, radfordRMatrix_toOrientedQuantum_autU_ne_refl 1⟩

/-- Negative witness for `Algebra.IsOrientedQuantum` on `SweedlerFour ℚ` showing that
`radfordRMatrix 1` fails the opposite-inverse axiom when `D = U = AlgEquiv.refl`. -/
theorem exists_not_isOrientedQuantum_sweedlerFour :
    ∃ (r : (SweedlerFour ℚ ⊗[ℚ] SweedlerFour ℚ)ˣ)
      (D U : SweedlerFour ℚ ≃ₐ[ℚ] SweedlerFour ℚ), ¬ Algebra.IsOrientedQuantum r D U := by
  let _ : Invertible (2 : ℚ) := invertibleOfNonzero (by norm_num)
  exact ⟨(radfordRMatrix (1 : ℚ)).rUnit, AlgEquiv.refl, AlgEquiv.refl,
    not_isOrientedQuantum_radfordRMatrix_refl⟩

end Witnesses

end HopfAlgebra.SweedlerFour
