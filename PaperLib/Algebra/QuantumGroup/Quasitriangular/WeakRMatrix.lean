module

public import PaperLib.Algebra.Bialgebra.SweedlerFour
public import PaperLib.Algebra.QuantumGroup.Quasitriangular.Basic
public import PaperLib.RingTheory.TensorProduct.LegEmbedding
public import TauCeti.Algebra.HopfAlgebra.InverseAntipode

import PaperLib.Algebra.QuantumGroup.Quasitriangular.Examples
import Mathlib.RingTheory.HopfAlgebra.TensorProduct
import TauCeti.Algebra.Bialgebra.TensorProduct

/-!
# Weak $R$-Matrices Between Bialgebras

We formalize weak $R$-matrices (invertible skew-copairings) between two (not necessarily
equal) $R$-bialgebras `B₁` and `B₂` over a commutative semiring `R`:

1. **Definition and basic API**: `Bialgebra.IsWeakRMatrix` and the bundled structure
   `Bialgebra.WeakRMatrix R B₁ B₂` asserting that `r ∈ (B₁ ⊗[R] B₂)ˣ` satisfies the two
   hexagon coproduct laws `(Δ₁ ⊗ id₂)(r) = r₁₃ r₂₃` and `(id₁ ⊗ Δ₂)(r) = r₁₃ r₁₂`,
   together with `rElem`, `invElem`, inverse hexagon laws, and counit normalizations
   `lid_rTensor_counit_rElem`, `rid_lTensor_counit_rElem`, `lid_rTensor_counit_invElem`, and
   `rid_lTensor_counit_invElem`.
2. **Transport and canonical constructors**: bialgebra-equivalence transport
   `Bialgebra.WeakRMatrix.congr`, the universally valid trivial weak $R$-matrix
   `Bialgebra.WeakRMatrix.trivial` (`1 ⊗ 1`), and the forgetful conversion
   `Bialgebra.UniversalRMatrix.toWeakRMatrix` from universal $R$-matrices on `B` to weak
   $R$-matrices on `(B, B)`.
3. **Hopf algebra antipode identities (Chen 1998)**: over any two `R`-Hopf algebras `H₁` and
   `H₂`, the hexagon equations alone yield `(S₁ ⊗ id₂)(r) = r⁻¹`, `(id₁ ⊗ S₂)(r⁻¹) = r`,
   `(id₁ ⊗ S₂⁻¹)(r) = r⁻¹` (when `S₂` is bijective), `(S₁ ⊗ S₂)(r) = r`,
   `(S₁ ⊗ S₂)(r⁻¹) = r⁻¹`, and `(S₁⁻¹ ⊗ S₂⁻¹)(r) = r` (when `S₁` and `S₂` are bijective).
4. **Non-degenerate witnesses on Sweedler's Hopf algebra**: concrete existence of a
   nontrivial weak $R$-matrix and a non-weak-$R$-matrix unit in `(SweedlerFour ℚ ⊗[ℚ]
   SweedlerFour ℚ)ˣ`.

## Main declarations

- `Bialgebra.IsWeakRMatrix`, `Bialgebra.isWeakRMatrix_iff`, `Bialgebra.WeakRMatrix`.
- `Bialgebra.WeakRMatrix.lid_rTensor_counit_rElem`,
  `Bialgebra.WeakRMatrix.rid_lTensor_counit_rElem`,
  `Bialgebra.WeakRMatrix.lid_rTensor_counit_invElem`,
  `Bialgebra.WeakRMatrix.rid_lTensor_counit_invElem`.
- `Bialgebra.WeakRMatrix.congr`, `Bialgebra.WeakRMatrix.trivial`,
  `Bialgebra.UniversalRMatrix.toWeakRMatrix`.
- `Bialgebra.WeakRMatrix.rTensor_antipode_rElem`,
  `Bialgebra.WeakRMatrix.lTensor_antipode_invElem`,
  `Bialgebra.WeakRMatrix.lTensor_inverseAntipode_rElem`,
  `Bialgebra.WeakRMatrix.map_antipode_rElem`,
  `Bialgebra.WeakRMatrix.map_antipode_invElem`,
  `Bialgebra.WeakRMatrix.map_inverseAntipode_rElem`.
- `Bialgebra.exists_nontrivial_isWeakRMatrix_sweedlerFour`,
  `Bialgebra.exists_not_isWeakRMatrix_sweedlerFour`.
-/

public section
open scoped TensorProduct
open PaperLib.Algebra.TensorProduct (include12 include13 include23 include12_tmul include13_tmul)

namespace Bialgebra

section Definitions

variable {R B₁ B₂ : Type*} [CommSemiring R] [Semiring B₁] [Bialgebra R B₁]
  [Semiring B₂] [Bialgebra R B₂]

/-- Predicate asserting that `r : (B₁ ⊗[R] B₂)ˣ` is a weak $R$-matrix between `B₁` and `B₂`. -/
def IsWeakRMatrix (r : (B₁ ⊗[R] B₂)ˣ) : Prop :=
  Algebra.TensorProduct.assoc R R R B₁ B₁ B₂
      ((Algebra.TensorProduct.map (Bialgebra.comulAlgHom R B₁) (AlgHom.id R B₂)) r.val) =
    include13 B₁ r.val * include23 B₁ r.val ∧
  (Algebra.TensorProduct.map (AlgHom.id R B₁) (Bialgebra.comulAlgHom R B₂)) r.val =
    include13 B₂ r.val * include12 B₂ r.val

/-- Characterization of `Bialgebra.IsWeakRMatrix` by the two hexagon coproduct laws. -/
@[simp, grind =] theorem isWeakRMatrix_iff (r : (B₁ ⊗[R] B₂)ˣ) :
    IsWeakRMatrix r ↔
      Algebra.TensorProduct.assoc R R R B₁ B₁ B₂
          ((Algebra.TensorProduct.map (Bialgebra.comulAlgHom R B₁) (AlgHom.id R B₂)) r.val) =
        include13 B₁ r.val * include23 B₁ r.val ∧
      (Algebra.TensorProduct.map (AlgHom.id R B₁) (Bialgebra.comulAlgHom R B₂)) r.val =
        include13 B₂ r.val * include12 B₂ r.val :=
  Iff.rfl

variable (R B₁ B₂) in
/-- Bundled weak $R$-matrix between two `R`-bialgebras `B₁` and `B₂`. -/
@[ext] structure WeakRMatrix where
  /-- Underlying invertible element `r ∈ (B₁ ⊗[R] B₂)ˣ`. -/
  rUnit : (B₁ ⊗[R] B₂)ˣ
  /-- Left hexagon coproduct law `(Δ₁ ⊗ id₂)(r) = r₁₃ r₂₃` in `B₁ ⊗[R] (B₁ ⊗[R] B₂)`. -/
  comul_left : Algebra.TensorProduct.assoc R R R B₁ B₁ B₂
      ((Algebra.TensorProduct.map (Bialgebra.comulAlgHom R B₁) (AlgHom.id R B₂)) rUnit.val) =
    include13 B₁ rUnit.val * include23 B₁ rUnit.val
  /-- Right hexagon coproduct law `(id₁ ⊗ Δ₂)(r) = r₁₃ r₁₂` in `B₁ ⊗[R] (B₂ ⊗[R] B₂)`. -/
  comul_right :
    (Algebra.TensorProduct.map (AlgHom.id R B₁) (Bialgebra.comulAlgHom R B₂)) rUnit.val =
      include13 B₂ rUnit.val * include12 B₂ rUnit.val

namespace WeakRMatrix

/-- Construct a bundled `WeakRMatrix R B₁ B₂` from a unit satisfying `IsWeakRMatrix`. -/
def ofIsWeakRMatrix (r : (B₁ ⊗[R] B₂)ˣ) (hr : IsWeakRMatrix r) : WeakRMatrix R B₁ B₂ :=
  ⟨r, hr.1, hr.2⟩

/-- The underlying unit of `ofIsWeakRMatrix r hr` is `r`. -/
@[simp, grind =] theorem ofIsWeakRMatrix_rUnit (r : (B₁ ⊗[R] B₂)ˣ) (hr : IsWeakRMatrix r) :
    (ofIsWeakRMatrix r hr).rUnit = r := by rfl

/-- The underlying unit of any bundled `WeakRMatrix` satisfies `IsWeakRMatrix`. -/
theorem isWeakRMatrix_rUnit (r : WeakRMatrix R B₁ B₂) : IsWeakRMatrix r.rUnit :=
  ⟨r.comul_left, r.comul_right⟩

/-- Underlying tensor element `r ∈ B₁ ⊗[R] B₂` of a weak $R$-matrix. -/
def rElem (r : WeakRMatrix R B₁ B₂) : B₁ ⊗[R] B₂ := r.rUnit.val

/-- Underlying inverse tensor element `r⁻¹ ∈ B₁ ⊗[R] B₂` of a weak $R$-matrix. -/
def invElem (r : WeakRMatrix R B₁ B₂) : B₁ ⊗[R] B₂ := (r.rUnit⁻¹).val

/-- Equational definition of `WeakRMatrix.rElem`. -/
theorem rElem_def (r : WeakRMatrix R B₁ B₂) : r.rElem = r.rUnit.val := by rfl

/-- Equational definition of `WeakRMatrix.invElem`. -/
theorem invElem_def (r : WeakRMatrix R B₁ B₂) : r.invElem = (r.rUnit⁻¹).val := by rfl

/-- Underlying tensor element of `ofIsWeakRMatrix r hr`. -/
@[simp, grind =] theorem rElem_ofIsWeakRMatrix (r : (B₁ ⊗[R] B₂)ˣ) (hr : IsWeakRMatrix r) :
    (ofIsWeakRMatrix r hr).rElem = r.val := by rfl

/-- Underlying inverse tensor element of `ofIsWeakRMatrix r hr`. -/
@[simp, grind =] theorem invElem_ofIsWeakRMatrix (r : (B₁ ⊗[R] B₂)ˣ) (hr : IsWeakRMatrix r) :
    (ofIsWeakRMatrix r hr).invElem = (r⁻¹).val := by rfl

/-- Right inverse identity `r * r⁻¹ = 1` in `B₁ ⊗[R] B₂`. -/
@[simp, grind =] theorem rElem_mul_invElem (r : WeakRMatrix R B₁ B₂) :
    r.rElem * r.invElem = 1 := r.rUnit.val_inv

/-- Left inverse identity `r⁻¹ * r = 1` in `B₁ ⊗[R] B₂`. -/
@[simp, grind =] theorem invElem_mul_rElem (r : WeakRMatrix R B₁ B₂) :
    r.invElem * r.rElem = 1 := r.rUnit.inv_val

/-- Left hexagon coproduct law stated in terms of `r.rElem`. -/
theorem comul_left_rElem (r : WeakRMatrix R B₁ B₂) :
    Algebra.TensorProduct.assoc R R R B₁ B₁ B₂
        ((Algebra.TensorProduct.map (Bialgebra.comulAlgHom R B₁) (AlgHom.id R B₂)) r.rElem) =
      include13 B₁ r.rElem * include23 B₁ r.rElem :=
  r.comul_left

/-- Right hexagon coproduct law stated in terms of `r.rElem`. -/
theorem comul_right_rElem (r : WeakRMatrix R B₁ B₂) :
    (Algebra.TensorProduct.map (AlgHom.id R B₁) (Bialgebra.comulAlgHom R B₂)) r.rElem =
      include13 B₂ r.rElem * include12 B₂ r.rElem :=
  r.comul_right

/-- Left hexagon coproduct law on `r⁻¹`: `α((Δ₁ ⊗ id₂)(r⁻¹)) = r₂₃⁻¹ * r₁₃⁻¹`. -/
theorem comul_left_invElem (r : WeakRMatrix R B₁ B₂) :
    Algebra.TensorProduct.assoc R R R B₁ B₁ B₂
        ((Algebra.TensorProduct.map (Bialgebra.comulAlgHom R B₁) (AlgHom.id R B₂)) r.invElem) =
      include23 B₁ r.invElem *
        include13 B₁ r.invElem := by
  let Φ := (Algebra.TensorProduct.assoc R R R B₁ B₁ B₂).toAlgHom.comp
    (Algebra.TensorProduct.map (Bialgebra.comulAlgHom R B₁) (AlgHom.id R B₂))
  let u13 : (B₁ ⊗[R] (B₁ ⊗[R] B₂))ˣ :=
    Units.map (include13 B₁ (R := R) (A := B₁) (C := B₂)).toMonoidHom
      r.rUnit
  let u23 : (B₁ ⊗[R] (B₁ ⊗[R] B₂))ˣ :=
    Units.map (include23 B₁ (R := R) (B := B₁) (C := B₂)).toMonoidHom
      r.rUnit
  have h := congrArg (fun u : (B₁ ⊗[R] (B₁ ⊗[R] B₂))ˣ ↦ Units.val u⁻¹)
    (Units.ext r.comul_left : Units.map Φ.toMonoidHom r.rUnit = u13 * u23)
  rw [← map_inv, mul_inv_rev] at h
  exact h

/-- Right hexagon coproduct law on `r⁻¹`: `(id₁ ⊗ Δ₂)(r⁻¹) = r₁₂⁻¹ * r₁₃⁻¹`. -/
theorem comul_right_invElem (r : WeakRMatrix R B₁ B₂) :
    (Algebra.TensorProduct.map (AlgHom.id R B₁) (Bialgebra.comulAlgHom R B₂)) r.invElem =
      include12 B₂ r.invElem *
        include13 B₂ r.invElem := by
  let Ψ := Algebra.TensorProduct.map (AlgHom.id R B₁) (Bialgebra.comulAlgHom R B₂)
  let u13 : (B₁ ⊗[R] (B₂ ⊗[R] B₂))ˣ :=
    Units.map (include13 B₂ (R := R) (A := B₁) (C := B₂)).toMonoidHom
      r.rUnit
  let u12 : (B₁ ⊗[R] (B₂ ⊗[R] B₂))ˣ :=
    Units.map (include12 B₂ (R := R) (A := B₁) (B := B₂)).toMonoidHom
      r.rUnit
  have h := congrArg (fun u : (B₁ ⊗[R] (B₂ ⊗[R] B₂))ˣ ↦ Units.val u⁻¹)
    (Units.ext r.comul_right : Units.map Ψ.toMonoidHom r.rUnit = u13 * u12)
  rw [← map_inv, mul_inv_rev] at h
  exact h

private lemma projectRight_eq_lid {A C : Type*} [Semiring A] [Bialgebra R A] [Semiring C]
    [Bialgebra R C] (z : A ⊗[R] C) :
    TauCeti.Bialgebra.TensorProduct.projectRight (R := R) z =
      _root_.TensorProduct.lid R C (Coalgebra.counit.rTensor C z) := by
  induction z using _root_.TensorProduct.inductionOn with
  | tmul _ _ => simp
  | add u v hu hv => simp [map_add, hu, hv]

private lemma projectLeft_eq_rid {A C : Type*} [Semiring A] [Bialgebra R A] [Semiring C]
    [Bialgebra R C] (z : A ⊗[R] C) :
    TauCeti.Bialgebra.TensorProduct.projectLeft (R := R) z =
      _root_.TensorProduct.rid R A (Coalgebra.counit.lTensor A z) := by
  induction z using _root_.TensorProduct.inductionOn with
  | tmul _ _ => simp
  | add u v hu hv => simp [map_add, hu, hv]

/-- Left counit normalization: `λ_{B₂}((ε₁ ⊗ id_{B₂})(r)) = 1_{B₂}`. -/
@[simp, grind =] theorem lid_rTensor_counit_rElem (r : WeakRMatrix R B₁ B₂) :
    _root_.TensorProduct.lid R B₂ (Coalgebra.counit.rTensor B₂ r.rElem) = 1 := by
  let pR : B₁ ⊗[R] B₂ →ₐ[R] B₂ :=
    (TauCeti.Bialgebra.TensorProduct.projectRight (R := R)).toAlgHom
  let pR₁ : B₁ ⊗[R] B₁ →ₐ[R] B₁ :=
    (TauCeti.Bialgebra.TensorProduct.projectRight (R := R)).toAlgHom
  let Λ₁ : B₁ ⊗[R] (B₁ ⊗[R] B₂) →ₐ[R] B₁ ⊗[R] B₂ :=
    (TauCeti.Bialgebra.TensorProduct.projectRight (R := R)
      (H₁ := B₁) (H₂ := B₁ ⊗[R] B₂)).toAlgHom
  have hstep := congrArg Λ₁ r.comul_left_rElem
  rw [map_mul] at hstep
  have hL : Λ₁ (Algebra.TensorProduct.assoc R R R B₁ B₁ B₂
      ((Algebra.TensorProduct.map (Bialgebra.comulAlgHom R B₁) (AlgHom.id R B₂)) r.rElem)) =
      r.rElem := AlgHom.congr_fun (Algebra.TensorProduct.ext' fun x y ↦ by
    have hw (w : B₁ ⊗[R] B₁) : Λ₁ (Algebra.TensorProduct.assoc R R R B₁ B₁ B₂ (w ⊗ₜ[R] y)) =
        pR₁ w ⊗ₜ[R] y := by
      induction w using _root_.TensorProduct.inductionOn with
      | tmul _ _ => simp [Λ₁, pR₁, _root_.TensorProduct.smul_tmul']
      | add u v hu hv => simp [_root_.TensorProduct.add_tmul, map_add, hu, hv]
    have hc : pR₁ (Coalgebra.comul (R := R) x) = x := by
      rw [show pR₁ _ = _ from projectRight_eq_lid _, Coalgebra.rTensor_counit_comul,
        _root_.TensorProduct.lid_tmul, one_smul]
    exact (hw (Coalgebra.comul x)).trans (congrArg (· ⊗ₜ[R] y) hc) :
    Λ₁.comp ((Algebra.TensorProduct.assoc R R R B₁ B₁ B₂).toAlgHom.comp
      (Algebra.TensorProduct.map (Bialgebra.comulAlgHom R B₁) (AlgHom.id R B₂))) =
      AlgHom.id R (B₁ ⊗[R] B₂)) r.rElem
  have h13 : Λ₁ (include13 B₁ r.rElem) = 1 ⊗ₜ[R] pR r.rElem :=
    AlgHom.congr_fun (Algebra.TensorProduct.ext' fun _ _ ↦ by simp [Λ₁, pR] :
      Λ₁.comp (include13 B₁) =
        Algebra.TensorProduct.includeRight.comp pR) r.rElem
  have h23 : Λ₁ (include23 B₁ r.rElem) = r.rElem :=
    AlgHom.congr_fun (Algebra.TensorProduct.ext' fun _ _ ↦ by simp [Λ₁] :
      Λ₁.comp (include23 B₁) = AlgHom.id R (B₁ ⊗[R] B₂)) r.rElem
  rw [hL, h13, h23] at hstep
  simpa [pR, ← projectRight_eq_lid] using congrArg pR
    ((Units.mul_left_inj r.rUnit).mp (by rw [one_mul]; exact hstep.symm) :
      (1 : B₁) ⊗ₜ[R] pR r.rElem = 1)

/-- Right counit normalization: `ρ_{B₁}((id_{B₁} ⊗ ε₂)(r)) = 1_{B₁}`. -/
@[simp, grind =] theorem rid_lTensor_counit_rElem (r : WeakRMatrix R B₁ B₂) :
    _root_.TensorProduct.rid R B₁ (Coalgebra.counit.lTensor B₁ r.rElem) = 1 := by
  let pL : B₁ ⊗[R] B₂ →ₐ[R] B₁ :=
    (TauCeti.Bialgebra.TensorProduct.projectLeft (R := R)).toAlgHom
  let pL₂ : B₂ ⊗[R] B₂ →ₐ[R] B₂ :=
    (TauCeti.Bialgebra.TensorProduct.projectLeft (R := R)).toAlgHom
  let Λ₃ := Algebra.TensorProduct.map (AlgHom.id R B₁) pL₂
  have hstep := congrArg Λ₃ r.comul_right_rElem
  rw [map_mul] at hstep
  have hR : Λ₃ ((Algebra.TensorProduct.map (AlgHom.id R B₁)
      (Bialgebra.comulAlgHom R B₂)) r.rElem) = r.rElem :=
    AlgHom.congr_fun (Algebra.TensorProduct.ext' fun x y ↦ by
      have hc : pL₂ (Coalgebra.comul (R := R) y) = y := by
        rw [show pL₂ _ = _ from projectLeft_eq_rid _, Coalgebra.lTensor_counit_comul,
          _root_.TensorProduct.rid_tmul, one_smul]
      exact congrArg (x ⊗ₜ[R] ·) hc :
      Λ₃.comp (Algebra.TensorProduct.map (AlgHom.id R B₁) (Bialgebra.comulAlgHom R B₂)) =
        AlgHom.id R (B₁ ⊗[R] B₂)) r.rElem
  have h13 : Λ₃ (include13 B₂ r.rElem) = pL r.rElem ⊗ₜ[R] 1 :=
    AlgHom.congr_fun (Algebra.TensorProduct.ext' fun _ _ ↦ by
      simp [Λ₃, pL, pL₂, _root_.TensorProduct.smul_tmul'] :
      Λ₃.comp (include13 B₂) =
        Algebra.TensorProduct.includeLeft.comp pL) r.rElem
  have h12 : Λ₃ (include12 B₂ r.rElem) = r.rElem :=
    AlgHom.congr_fun (Algebra.TensorProduct.ext' fun _ _ ↦ by simp [Λ₃, pL₂] :
      Λ₃.comp (include12 B₂) = AlgHom.id R (B₁ ⊗[R] B₂)) r.rElem
  rw [hR, h13, h12] at hstep
  simpa [pL, ← projectLeft_eq_rid] using congrArg pL
    ((Units.mul_left_inj r.rUnit).mp (by rw [one_mul]; exact hstep.symm) :
      pL r.rElem ⊗ₜ[R] (1 : B₂) = 1)

/-- Left counit normalization on `r⁻¹`: `λ_{B₂}((ε₁ ⊗ id_{B₂})(r⁻¹)) = 1_{B₂}`. -/
@[simp, grind =] theorem lid_rTensor_counit_invElem (r : WeakRMatrix R B₁ B₂) :
    _root_.TensorProduct.lid R B₂ (Coalgebra.counit.rTensor B₂ r.invElem) = 1 := by
  have h1 : TauCeti.Bialgebra.TensorProduct.projectRight (R := R) r.rElem = 1 :=
    (projectRight_eq_lid r.rElem).trans r.lid_rTensor_counit_rElem
  rw [← projectRight_eq_lid]
  calc TauCeti.Bialgebra.TensorProduct.projectRight (R := R) r.invElem
      = TauCeti.Bialgebra.TensorProduct.projectRight (R := R) r.rElem *
          TauCeti.Bialgebra.TensorProduct.projectRight (R := R) r.invElem := by rw [h1, one_mul]
    _ = 1 := by rw [← map_mul, r.rElem_mul_invElem, map_one]

/-- Right counit normalization on `r⁻¹`: `ρ_{B₁}((id_{B₁} ⊗ ε₂)(r⁻¹)) = 1_{B₁}`. -/
@[simp, grind =] theorem rid_lTensor_counit_invElem (r : WeakRMatrix R B₁ B₂) :
    _root_.TensorProduct.rid R B₁ (Coalgebra.counit.lTensor B₁ r.invElem) = 1 := by
  have h1 : TauCeti.Bialgebra.TensorProduct.projectLeft (R := R) r.rElem = 1 :=
    (projectLeft_eq_rid r.rElem).trans r.rid_lTensor_counit_rElem
  rw [← projectLeft_eq_rid]
  calc TauCeti.Bialgebra.TensorProduct.projectLeft (R := R) r.invElem
      = TauCeti.Bialgebra.TensorProduct.projectLeft (R := R) r.rElem *
          TauCeti.Bialgebra.TensorProduct.projectLeft (R := R) r.invElem := by rw [h1, one_mul]
    _ = 1 := by rw [← map_mul, r.rElem_mul_invElem, map_one]

/-- Transport of a weak $R$-matrix along `R`-bialgebra equivalences `e₁ : B₁ ≃ₐc[R] B₁'`
and `e₂ : B₂ ≃ₐc[R] B₂'`. -/
def congr {B₁' B₂' : Type*} [Semiring B₁'] [Bialgebra R B₁'] [Semiring B₂'] [Bialgebra R B₂']
    (r : WeakRMatrix R B₁ B₂) (e₁ : B₁ ≃ₐc[R] B₁') (e₂ : B₂ ≃ₐc[R] B₂') :
    WeakRMatrix R B₁' B₂' where
  rUnit := Units.map
    (Algebra.TensorProduct.map (e₁ : B₁ →ₐ[R] B₁') (e₂ : B₂ →ₐ[R] B₂')).toMonoidHom r.rUnit
  comul_left := by
    let e12 := Algebra.TensorProduct.map (e₁ : B₁ →ₐ[R] B₁') (e₂ : B₂ →ₐ[R] B₂')
    let e112 := Algebra.TensorProduct.map (e₁ : B₁ →ₐ[R] B₁') e12
    let α := Algebra.TensorProduct.assoc R R R B₁ B₁ B₂
    let α' := Algebra.TensorProduct.assoc R R R B₁' B₁' B₂'
    have hlhs : (α'.toAlgHom.comp (Algebra.TensorProduct.map (Bialgebra.comulAlgHom R B₁')
        (AlgHom.id R B₂'))).comp e12 = e112.comp (α.toAlgHom.comp (Algebra.TensorProduct.map
        (Bialgebra.comulAlgHom R B₁) (AlgHom.id R B₂))) := Algebra.TensorProduct.ext' fun a b ↦ by
      have hc : (Bialgebra.comulAlgHom R B₁') (e₁ a) =
          (Algebra.TensorProduct.map (e₁ : B₁ →ₐ[R] B₁') (e₁ : B₁ →ₐ[R] B₁'))
            (Coalgebra.comul a) :=
        (AlgHom.congr_fun (BialgHom.map_comp_comulAlgHom (e₁ : B₁ →ₐc[R] B₁')) a).symm
      have hstep (w : B₁ ⊗[R] B₁) :
          α' (Algebra.TensorProduct.map (e₁ : B₁ →ₐ[R] B₁') (e₁ : B₁ →ₐ[R] B₁') w ⊗ₜ[R] e₂ b) =
            e112 (α (w ⊗ₜ[R] b)) := by
        induction w using _root_.TensorProduct.inductionOn with
        | tmul _ _ => rfl
        | add u v hu hv => simp [map_add, _root_.TensorProduct.add_tmul, hu, hv]
      change α' ((Bialgebra.comulAlgHom R B₁') (e₁ a) ⊗ₜ[R] e₂ b) =
        e112 (α (Coalgebra.comul a ⊗ₜ[R] b))
      rw [hc, hstep]
    exact (AlgHom.congr_fun hlhs r.rElem).trans ((congrArg e112 r.comul_left_rElem).trans
      ((map_mul e112 _ _).trans (congrArg₂ (· * ·)
        (AlgHom.congr_fun (Algebra.TensorProduct.ext' fun _ _ ↦ by simp [e12, e112] :
          (include13 B₁').comp e12 =
            e112.comp (include13 B₁)) r.rElem).symm
        (AlgHom.congr_fun (Algebra.TensorProduct.ext' fun _ _ ↦ by simp [e12, e112] :
          (include23 B₁').comp e12 =
            e112.comp (include23 B₁)) r.rElem).symm)))
  comul_right := by
    let e12 := Algebra.TensorProduct.map (e₁ : B₁ →ₐ[R] B₁') (e₂ : B₂ →ₐ[R] B₂')
    let e22 := Algebra.TensorProduct.map (e₂ : B₂ →ₐ[R] B₂') (e₂ : B₂ →ₐ[R] B₂')
    let e122 := Algebra.TensorProduct.map (e₁ : B₁ →ₐ[R] B₁') e22
    have hlhs : (Algebra.TensorProduct.map (AlgHom.id R B₁')
        (Bialgebra.comulAlgHom R B₂')).comp e12 = e122.comp (Algebra.TensorProduct.map
        (AlgHom.id R B₁) (Bialgebra.comulAlgHom R B₂)) := Algebra.TensorProduct.ext' fun a b ↦ by
      have hc : (Bialgebra.comulAlgHom R B₂') (e₂ b) = e22 (Coalgebra.comul b) :=
        (AlgHom.congr_fun (BialgHom.map_comp_comulAlgHom (e₂ : B₂ →ₐc[R] B₂')) b).symm
      change e₁ a ⊗ₜ[R] (Bialgebra.comulAlgHom R B₂') (e₂ b) =
        e122 (a ⊗ₜ[R] Coalgebra.comul b)
      rw [hc]; rfl
    exact (AlgHom.congr_fun hlhs r.rElem).trans ((congrArg e122 r.comul_right_rElem).trans
      ((map_mul e122 _ _).trans (congrArg₂ (· * ·)
        (AlgHom.congr_fun (Algebra.TensorProduct.ext' fun _ _ ↦ by simp [e12, e22, e122] :
          (include13 B₂').comp e12 =
            e122.comp (include13 B₂)) r.rElem).symm
        (AlgHom.congr_fun (Algebra.TensorProduct.ext' fun _ _ ↦ by simp [e12, e22, e122] :
          (include12 B₂').comp e12 =
            e122.comp (include12 B₂)) r.rElem).symm)))

/-- The underlying unit of `r.congr e₁ e₂` is `(e₁ ⊗ e₂)(r.rUnit)`. -/
@[simp, grind =] theorem congr_rUnit {B₁' B₂' : Type*} [Semiring B₁'] [Bialgebra R B₁']
    [Semiring B₂'] [Bialgebra R B₂'] (r : WeakRMatrix R B₁ B₂) (e₁ : B₁ ≃ₐc[R] B₁')
    (e₂ : B₂ ≃ₐc[R] B₂') : (r.congr e₁ e₂).rUnit =
      Units.map (Algebra.TensorProduct.map (e₁ : B₁ →ₐ[R] B₁') (e₂ : B₂ →ₐ[R] B₂')).toMonoidHom
        r.rUnit := by
  rfl

/-- The underlying tensor element of `r.congr e₁ e₂` is `(e₁ ⊗ e₂)(r.rElem)`. -/
@[simp, grind =] theorem congr_rElem {B₁' B₂' : Type*} [Semiring B₁'] [Bialgebra R B₁']
    [Semiring B₂'] [Bialgebra R B₂'] (r : WeakRMatrix R B₁ B₂) (e₁ : B₁ ≃ₐc[R] B₁')
    (e₂ : B₂ ≃ₐc[R] B₂') : (r.congr e₁ e₂).rElem =
      Algebra.TensorProduct.map (e₁ : B₁ →ₐ[R] B₁') (e₂ : B₂ →ₐ[R] B₂') r.rElem := by
  rfl

/-- The underlying inverse tensor element of `r.congr e₁ e₂` is `(e₁ ⊗ e₂)(r.invElem)`. -/
@[simp, grind =] theorem congr_invElem {B₁' B₂' : Type*} [Semiring B₁'] [Bialgebra R B₁']
    [Semiring B₂'] [Bialgebra R B₂'] (r : WeakRMatrix R B₁ B₂) (e₁ : B₁ ≃ₐc[R] B₁')
    (e₂ : B₂ ≃ₐc[R] B₂') : (r.congr e₁ e₂).invElem =
      Algebra.TensorProduct.map (e₁ : B₁ →ₐ[R] B₁') (e₂ : B₂ →ₐ[R] B₂') r.invElem := by
  rfl

/-- Transporting a weak $R$-matrix along identity bialgebra equivalences is the identity. -/
@[simp, grind =] theorem congr_refl (r : WeakRMatrix R B₁ B₂) :
    r.congr (BialgEquiv.refl R B₁) (BialgEquiv.refl R B₂) = r := by
  ext1; apply Units.ext
  change (Algebra.TensorProduct.map (AlgHom.id R B₁) (AlgHom.id R B₂)) r.rElem = r.rElem
  rw [Algebra.TensorProduct.map_id, AlgHom.id_apply]

/-- Functoriality of `WeakRMatrix.congr` under composition of bialgebra equivalences. -/
@[simp, grind =] theorem congr_trans {B₁' B₂' B₁'' B₂'' : Type*} [Semiring B₁'] [Bialgebra R B₁']
    [Semiring B₂'] [Bialgebra R B₂'] [Semiring B₁''] [Bialgebra R B₁''] [Semiring B₂'']
    [Bialgebra R B₂''] (r : WeakRMatrix R B₁ B₂) (e₁ : B₁ ≃ₐc[R] B₁') (e₂ : B₂ ≃ₐc[R] B₂')
    (e₁' : B₁' ≃ₐc[R] B₁'') (e₂' : B₂' ≃ₐc[R] B₂'') :
    (r.congr e₁ e₂).congr e₁' e₂' = r.congr (e₁.trans e₁') (e₂.trans e₂') := by
  ext1; apply Units.ext
  exact AlgHom.congr_fun (Algebra.TensorProduct.ext' fun _ _ ↦ rfl :
    (Algebra.TensorProduct.map (e₁' : B₁' →ₐ[R] B₁'') (e₂' : B₂' →ₐ[R] B₂'')).comp
      (Algebra.TensorProduct.map (e₁ : B₁ →ₐ[R] B₁') (e₂ : B₂ →ₐ[R] B₂')) =
      Algebra.TensorProduct.map (e₁.trans e₁' : B₁ →ₐ[R] B₁'')
        (e₂.trans e₂' : B₂ →ₐ[R] B₂'')) r.rElem

variable (R B₁ B₂) in
/-- Trivial weak $R$-matrix `1 ⊗ 1`, valid on any two `R`-bialgebras `B₁` and `B₂`. -/
def trivial : WeakRMatrix R B₁ B₂ where
  rUnit := 1
  comul_left := by simp
  comul_right := by simp

/-- The underlying unit of `WeakRMatrix.trivial R B₁ B₂` is `1`. -/
@[simp, grind =] theorem trivial_rUnit : (trivial R B₁ B₂).rUnit = 1 := by rfl

/-- The underlying tensor element of `WeakRMatrix.trivial R B₁ B₂` is `1`. -/
@[simp, grind =] theorem trivial_rElem : (trivial R B₁ B₂).rElem = 1 := by rfl

/-- The underlying inverse tensor element of `WeakRMatrix.trivial R B₁ B₂` is `1`. -/
@[simp, grind =] theorem trivial_invElem : (trivial R B₁ B₂).invElem = 1 := by rfl

end WeakRMatrix

/-- The identity unit `1 ∈ (B₁ ⊗[R] B₂)ˣ` is always a weak $R$-matrix for any two
`R`-bialgebras `B₁` and `B₂`. -/
theorem isWeakRMatrix_one : IsWeakRMatrix (1 : (B₁ ⊗[R] B₂)ˣ) :=
  (WeakRMatrix.trivial R B₁ B₂).isWeakRMatrix_rUnit

end Definitions

section UniversalConversion

variable {R : Type*} [CommSemiring R]

/-- Forgetful conversion from a universal $R$-matrix on `B` to a weak $R$-matrix on `(B, B)`. -/
def UniversalRMatrix.toWeakRMatrix {B : Type*} [Semiring B] [Bialgebra R B]
    (𝓡 : UniversalRMatrix R B) : WeakRMatrix R B B where
  rUnit := 𝓡.rUnit
  comul_left := 𝓡.comul_left
  comul_right := 𝓡.comul_right

/-- The underlying unit of `𝓡.toWeakRMatrix` is `𝓡.rUnit`. -/
@[simp, grind =] theorem UniversalRMatrix.toWeakRMatrix_rUnit {B : Type*} [Semiring B]
    [Bialgebra R B] (𝓡 : UniversalRMatrix R B) : 𝓡.toWeakRMatrix.rUnit = 𝓡.rUnit := by rfl

/-- The underlying tensor element of `𝓡.toWeakRMatrix` is `𝓡.rElem`. -/
@[simp, grind =] theorem UniversalRMatrix.toWeakRMatrix_rElem {B : Type*} [Semiring B]
    [Bialgebra R B] (𝓡 : UniversalRMatrix R B) : 𝓡.toWeakRMatrix.rElem = 𝓡.rElem := by rfl

/-- The underlying inverse tensor element of `𝓡.toWeakRMatrix` is `𝓡.invElem`. -/
@[simp, grind =] theorem UniversalRMatrix.toWeakRMatrix_invElem {B : Type*} [Semiring B]
    [Bialgebra R B] (𝓡 : UniversalRMatrix R B) : 𝓡.toWeakRMatrix.invElem = 𝓡.invElem := by rfl

end UniversalConversion

namespace WeakRMatrix

section Antipode

variable {R H₁ H₂ : Type*} [CommSemiring R] [Semiring H₁] [HopfAlgebra R H₁]
  [Semiring H₂] [HopfAlgebra R H₂]

/-- Left antipode inversion identity on `R`-Hopf algebras `(H₁, H₂)`: `(S₁ ⊗ id)(r) = r⁻¹`. -/
@[simp, grind =] theorem rTensor_antipode_rElem (r : WeakRMatrix R H₁ H₂) :
    (HopfAlgebra.antipode R).rTensor H₂ r.rElem = r.invElem := by
  let S₁ := HopfAlgebra.antipode R (A := H₁)
  let M12 := (LinearMap.mul' R H₁ ∘ₗ S₁.rTensor H₁).rTensor H₂ ∘ₗ
    (_root_.TensorProduct.assoc R H₁ H₁ H₂).symm.toLinearMap
  have hM12_assoc (w : H₁ ⊗[R] H₁) (y : H₂) :
      M12 (Algebra.TensorProduct.assoc R R R H₁ H₁ H₂ (w ⊗ₜ[R] y)) =
        LinearMap.mul' R H₁ (S₁.rTensor H₁ w) ⊗ₜ[R] y := by
    induction w using _root_.TensorProduct.inductionOn with
    | tmul _ _ => rfl
    | add u v hu hv => simp [_root_.TensorProduct.add_tmul, map_add, hu, hv]
  have hM12_left : M12 (Algebra.TensorProduct.assoc R R R H₁ H₁ H₂
      ((Algebra.TensorProduct.map (Bialgebra.comulAlgHom R H₁) (AlgHom.id R H₂)) r.rElem)) =
      1 ⊗ₜ[R] _root_.TensorProduct.lid R H₂ (Coalgebra.counit.rTensor H₂ r.rElem) := by
    induction r.rElem using _root_.TensorProduct.inductionOn with
    | tmul x y =>
      rw [Algebra.TensorProduct.map_tmul, Bialgebra.comulAlgHom_apply, AlgHom.id_apply,
        hM12_assoc, HopfAlgebra.mul_antipode_rTensor_comul_apply, LinearMap.rTensor_tmul,
        _root_.TensorProduct.lid_tmul, Algebra.algebraMap_eq_smul_one,
        _root_.TensorProduct.smul_tmul, _root_.TensorProduct.tmul_smul]
    | add u v hu hv => simp [map_add, _root_.TensorProduct.tmul_add, hu, hv]
  have hM12_prod (u v : H₁ ⊗[R] H₂) :
      M12 (include13 H₁ u * include23 H₁ v) =
        S₁.rTensor H₂ u * v := by
    induction u using _root_.TensorProduct.inductionOn with
    | tmul p q =>
      induction v using _root_.TensorProduct.inductionOn with
      | tmul a b => simp [M12]
      | add v₁ v₂ hv₁ hv₂ => rw [map_add, mul_add, map_add, hv₁, hv₂, mul_add]
    | add u₁ u₂ hu₁ hu₂ => rw [map_add, add_mul, map_add, hu₁, hu₂, map_add, add_mul]
  have hstep := congrArg M12 r.comul_left_rElem
  rw [hM12_left, r.lid_rTensor_counit_rElem, ← Algebra.TensorProduct.one_def, hM12_prod] at hstep
  exact (Units.mul_left_inj r.rUnit).mp (hstep.symm.trans r.invElem_mul_rElem.symm)

/-- Right antipode inversion identity on `R`-Hopf algebras `(H₁, H₂)`: `(id ⊗ S₂)(r⁻¹) = r`. -/
@[simp, grind =] theorem lTensor_antipode_invElem (r : WeakRMatrix R H₁ H₂) :
    (HopfAlgebra.antipode R).lTensor H₁ r.invElem = r.rElem := by
  let S₂ := HopfAlgebra.antipode R (A := H₂)
  let N23 := (LinearMap.mul' R H₂ ∘ₗ S₂.lTensor H₂).lTensor H₁
  have hN23_right : N23 ((Algebra.TensorProduct.map (AlgHom.id R H₁)
      (Bialgebra.comulAlgHom R H₂)) r.invElem) =
      _root_.TensorProduct.rid R H₁ (Coalgebra.counit.lTensor H₁ r.invElem) ⊗ₜ[R] 1 := by
    induction r.invElem using _root_.TensorProduct.inductionOn with
    | tmul x y =>
      change x ⊗ₜ[R] LinearMap.mul' R H₂ (S₂.lTensor H₂ (Coalgebra.comul y)) =
        _root_.TensorProduct.rid R H₁ (Coalgebra.counit.lTensor H₁ (x ⊗ₜ[R] y)) ⊗ₜ[R] 1
      rw [HopfAlgebra.mul_antipode_lTensor_comul_apply, LinearMap.lTensor_tmul,
        _root_.TensorProduct.rid_tmul, Algebra.algebraMap_eq_smul_one,
        _root_.TensorProduct.tmul_smul, _root_.TensorProduct.smul_tmul']
    | add u v hu hv => simp [map_add, _root_.TensorProduct.add_tmul, hu, hv]
  have hN23_prod (w u : H₁ ⊗[R] H₂) :
      N23 (include12 H₂ w * include13 H₂ u) =
        w * S₂.lTensor H₁ u := by
    induction w using _root_.TensorProduct.inductionOn with
    | tmul p q =>
      induction u using _root_.TensorProduct.inductionOn with
      | tmul a b => simp [N23]
      | add u₁ u₂ hu₁ hu₂ => rw [map_add, mul_add, map_add, hu₁, hu₂, map_add, mul_add]
    | add w₁ w₂ hw₁ hw₂ => rw [map_add, add_mul, map_add, hw₁, hw₂, add_mul]
  have hstep := congrArg N23 r.comul_right_invElem
  rw [hN23_right, r.rid_lTensor_counit_invElem, ← Algebra.TensorProduct.one_def,
    hN23_prod] at hstep
  exact (Units.mul_right_inj (r.rUnit⁻¹)).mp (hstep.symm.trans r.invElem_mul_rElem.symm)

/-- Inverse-antipode inversion identity on `R`-Hopf algebras `(H₁, H₂)` when `S₂` is bijective:
`(id ⊗ S₂⁻¹)(r) = r⁻¹`. -/
theorem lTensor_inverseAntipode_rElem (r : WeakRMatrix R H₁ H₂)
    (hS₂ : Function.Bijective (HopfAlgebra.antipode R : H₂ →ₗ[R] H₂)) :
    (TauCeti.HopfAlgebra.inverseAntipode hS₂).lTensor H₁ r.rElem = r.invElem := by
  have hid (z : H₁ ⊗[R] H₂) :
      (TauCeti.HopfAlgebra.inverseAntipode hS₂).lTensor H₁
        ((HopfAlgebra.antipode R).lTensor H₁ z) = z := by
    induction z using _root_.TensorProduct.inductionOn with
    | tmul a b => simp
    | add u v hu hv => simp [map_add, hu, hv]
  rw [← r.lTensor_antipode_invElem]
  exact hid r.invElem

/-- Diagonal antipode invariance on `R`-Hopf algebras `(H₁, H₂)`: `(S₁ ⊗ S₂)(r) = r`. -/
@[simp, grind =] theorem map_antipode_rElem (r : WeakRMatrix R H₁ H₂) :
    _root_.TensorProduct.map (HopfAlgebra.antipode R) (HopfAlgebra.antipode R) r.rElem =
      r.rElem := by
  rw [LinearMap.congr_fun (_root_.TensorProduct.ext' fun _ _ ↦ rfl :
      _root_.TensorProduct.map (HopfAlgebra.antipode R (A := H₁))
        (HopfAlgebra.antipode R (A := H₂)) =
        (HopfAlgebra.antipode R).lTensor H₁ ∘ₗ (HopfAlgebra.antipode R).rTensor H₂) r.rElem,
    LinearMap.comp_apply, r.rTensor_antipode_rElem, r.lTensor_antipode_invElem]

/-- Diagonal antipode invariance of `r⁻¹` on `R`-Hopf algebras `(H₁, H₂)`:
`(S₁ ⊗ S₂)(r⁻¹) = r⁻¹`. -/
@[simp, grind =] theorem map_antipode_invElem (r : WeakRMatrix R H₁ H₂) :
    _root_.TensorProduct.map (HopfAlgebra.antipode R) (HopfAlgebra.antipode R) r.invElem =
      r.invElem := by
  have hanti (u v : H₁ ⊗[R] H₂) :
      _root_.TensorProduct.map (HopfAlgebra.antipode R) (HopfAlgebra.antipode R) (u * v) =
        _root_.TensorProduct.map (HopfAlgebra.antipode R) (HopfAlgebra.antipode R) v *
          _root_.TensorProduct.map (HopfAlgebra.antipode R) (HopfAlgebra.antipode R) u := by
    simpa only [_root_.TensorProduct.antipode_def,
        _root_.TensorProduct.AlgebraTensorModule.map_eq] using
      HopfAlgebra.antipode_mul_antidistrib (R := R) u v
  have hprod : _root_.TensorProduct.map (HopfAlgebra.antipode R) (HopfAlgebra.antipode R)
      r.invElem * r.rElem = 1 := by
    rw [← r.map_antipode_rElem, ← hanti r.rElem r.invElem, r.rElem_mul_invElem,
      Algebra.TensorProduct.one_def]
    simp
  exact (Units.mul_left_inj r.rUnit).mp (hprod.trans r.invElem_mul_rElem.symm)

/-- Diagonal inverse-antipode invariance on `R`-Hopf algebras `(H₁, H₂)` when `S₁` and `S₂`
are bijective: `(S₁⁻¹ ⊗ S₂⁻¹)(r) = r`. -/
theorem map_inverseAntipode_rElem (r : WeakRMatrix R H₁ H₂)
    (hS₁ : Function.Bijective (HopfAlgebra.antipode R : H₁ →ₗ[R] H₁))
    (hS₂ : Function.Bijective (HopfAlgebra.antipode R : H₂ →ₗ[R] H₂)) :
    _root_.TensorProduct.map (TauCeti.HopfAlgebra.inverseAntipode hS₁)
      (TauCeti.HopfAlgebra.inverseAntipode hS₂) r.rElem = r.rElem := by
  have hid (z : H₁ ⊗[R] H₂) :
      _root_.TensorProduct.map (TauCeti.HopfAlgebra.inverseAntipode hS₁)
        (TauCeti.HopfAlgebra.inverseAntipode hS₂)
        (_root_.TensorProduct.map (HopfAlgebra.antipode R) (HopfAlgebra.antipode R) z) = z := by
    induction z using _root_.TensorProduct.inductionOn with
    | tmul a b => simp
    | add u v hu hv => simp [map_add, hu, hv]
  conv_lhs => rw [← r.map_antipode_rElem]
  exact hid r.rElem

end Antipode

end WeakRMatrix

section Witnesses

/-- Existence of a nontrivial weak $R$-matrix in `(SweedlerFour ℚ ⊗[ℚ] SweedlerFour ℚ)ˣ`. -/
theorem exists_nontrivial_isWeakRMatrix_sweedlerFour :
    ∃ r : (HopfAlgebra.SweedlerFour ℚ ⊗[ℚ] HopfAlgebra.SweedlerFour ℚ)ˣ,
      IsWeakRMatrix r ∧ r ≠ 1 := by
  let _ : Invertible (2 : ℚ) := invertibleOfNonzero (by norm_num)
  refine ⟨(HopfAlgebra.SweedlerFour.radfordRMatrix (0 : ℚ)).rUnit,
    (HopfAlgebra.SweedlerFour.radfordRMatrix (0 : ℚ)).toWeakRMatrix.isWeakRMatrix_rUnit, ?_⟩
  exact fun h ↦ HopfAlgebra.SweedlerFour.not_bialgebraIsUniversalRMatrix_one
    (h ▸ (HopfAlgebra.SweedlerFour.radfordRMatrix (0 : ℚ)).isUniversalRMatrix_rUnit)

/-- Existence of a unit in `(SweedlerFour ℚ ⊗[ℚ] SweedlerFour ℚ)ˣ` that is not a weak
$R$-matrix. -/
theorem exists_not_isWeakRMatrix_sweedlerFour :
    ∃ r : (HopfAlgebra.SweedlerFour ℚ ⊗[ℚ] HopfAlgebra.SweedlerFour ℚ)ˣ,
      ¬ IsWeakRMatrix r := by
  let u : HopfAlgebra.SweedlerFour ℚ ⊗[ℚ] HopfAlgebra.SweedlerFour ℚ :=
    HopfAlgebra.SweedlerFour.g ⊗ₜ[ℚ] 1
  have hu : u * u = 1 := by
    simp [u, Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.one_def]
  let r : (HopfAlgebra.SweedlerFour ℚ ⊗[ℚ] HopfAlgebra.SweedlerFour ℚ)ˣ := ⟨u, u, hu, hu⟩
  refine ⟨r, fun hr ↦ ?_⟩
  have hR := (isWeakRMatrix_iff r).mp hr |>.2
  let ψ1 : HopfAlgebra.SweedlerFour ℚ ⊗[ℚ] HopfAlgebra.SweedlerFour ℚ →ₗ[ℚ] ℚ :=
    (_root_.TensorProduct.lid ℚ ℚ).toLinearMap ∘ₗ
      _root_.TensorProduct.map HopfAlgebra.SweedlerFour.c1Hom HopfAlgebra.SweedlerFour.c1Hom
  let ψ : HopfAlgebra.SweedlerFour ℚ ⊗[ℚ]
      (HopfAlgebra.SweedlerFour ℚ ⊗[ℚ] HopfAlgebra.SweedlerFour ℚ) →ₗ[ℚ] ℚ :=
    (_root_.TensorProduct.lid ℚ ℚ).toLinearMap ∘ₗ
      _root_.TensorProduct.map HopfAlgebra.SweedlerFour.cgHom ψ1
  have hψ := congrArg ψ hR
  change ψ (HopfAlgebra.SweedlerFour.g ⊗ₜ[ℚ] Coalgebra.comul (1 : HopfAlgebra.SweedlerFour ℚ)) =
    ψ (include13 (HopfAlgebra.SweedlerFour ℚ) u *
      include12 (HopfAlgebra.SweedlerFour ℚ) u) at hψ
  simp only [u, Bialgebra.comul_one, include13_tmul,
    include12_tmul, Algebra.TensorProduct.tmul_mul_tmul,
    HopfAlgebra.SweedlerFour.g_mul_g, mul_one, Algebra.TensorProduct.one_def,
    ψ, ψ1, LinearMap.comp_apply, _root_.TensorProduct.map_tmul, LinearEquiv.coe_coe,
    _root_.TensorProduct.lid_tmul, HopfAlgebra.SweedlerFour.cgHom_apply,
    HopfAlgebra.SweedlerFour.c1Hom_apply, HopfAlgebra.SweedlerFour.g_cg,
    HopfAlgebra.SweedlerFour.one_c1, smul_eq_mul] at hψ
  exact one_ne_zero hψ

end Witnesses

end Bialgebra
