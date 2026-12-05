module

public import PaperLib.Algebra.QuantumGroup.Quasitriangular.OrientedQuantum
public import PaperLib.Algebra.Bialgebra.SweedlerFour
import PaperLib.Algebra.QuantumGroup.Quasitriangular.Examples

/-!
# Radford's Tensor Product of an Oriented Quantum Algebra

Over a commutative semiring `R` and associative unital `R`-algebra `H`, this module formalizes
Radford's oriented quantum algebra structure on the tensor square `H ⊗[R] H` associated to an
oriented quantum algebra `(H, r, D, U)` (`Algebra.OrientedQuantum.radfordTensor`), with tensor
element `r̃ = R^l r_i ⊗ R^m r_j ⊗ r^i r^j ⊗ R_l R_m` (where `R = r⁻¹`) and commuting
automorphisms `D ⊗ D` and `U ⊗ U`.

## Main declarations

- `Algebra.OrientedQuantum.radfordTensorRElem`,
  `Algebra.OrientedQuantum.radfordTensorInvElem`,
  `Algebra.OrientedQuantum.radfordTensorRUnit`: the underlying tensor element `r̃`, its explicit
  inverse `r̃⁻¹`, and the bundled unit in `((H ⊗[R] H) ⊗[R] (H ⊗[R] H))ˣ`.
- `Algebra.OrientedQuantum.radfordTensor`,
  `Algebra.OrientedQuantum.isOrientedQuantum_radfordTensor`: the oriented quantum algebra
  `(H ⊗[R] H, r̃, D ⊗ D, U ⊗ U)` together with its `@[simp, grind =]` API and pure-tensor
  evaluation formulas (`radfordTensor_pure_tmul`, `radfordTensorRElem_of_tmul`).
- `HopfAlgebra.SweedlerFour.radfordTensor_radfordRMatrix_rUnit_ne_one`,
  `HopfAlgebra.SweedlerFour.radfordTensor_radfordRMatrix_autU_ne_refl`,
  `HopfAlgebra.SweedlerFour.radfordTensor_radfordRMatrix_ne_tensorProduct`,
  `HopfAlgebra.SweedlerFour.exists_radfordTensor_orientedQuantum_sweedlerFour`: non-degenerate
  witnesses on `HopfAlgebra.SweedlerFour` separating `radfordTensor` from `1` and from the
  direct tensor product `tensorProduct`.

All constructions and proofs are formalized under standard Lean axioms.
-/

public section

open scoped TensorProduct
open PaperLib.Algebra.TensorProduct
  (includeFirst includeSecond includeThird include12 include13 include23
   include12_tmul include13_tmul include23_tmul
   commute_includeFirst_includeSecond commute_includeFirst_includeThird
   commute_includeSecond_includeThird liftThree liftThree_tmul)

namespace Algebra.OrientedQuantum

private lemma algHom_map_one {R A B : Type*} [CommSemiring R] [Semiring A] [Algebra R A]
    [Semiring B] [Algebra R B] (f : A →ₐ[R] B) : f 1 = 1 :=
  map_one f

private lemma algHom_map_mul {R A B : Type*} [CommSemiring R] [Semiring A] [Algebra R A]
    [Semiring B] [Algebra R B] (f : A →ₐ[R] B) (x y : A) : f (x * y) = f x * f y :=
  map_mul f x y

private lemma algHom_map_add {R A B : Type*} [CommSemiring R] [Semiring A] [Algebra R A]
    [Semiring B] [Algebra R B] (f : A →ₐ[R] B) (x y : A) : f (x + y) = f x + f y :=
  map_add f x y

section FourLegAndElements

variable {R H : Type*} [CommSemiring R] [Semiring H] [Algebra R H]

private def inPair (q : Fin 2) : H →ₐ[R] H ⊗[R] H :=
  match q with
  | 0 => (TensorProduct.includeLeft : H →ₐ[R] H ⊗[R] H)
  | 1 => (TensorProduct.includeRight : H →ₐ[R] H ⊗[R] H)

private lemma commute_inPair {p q : Fin 2} (hpq : p ≠ q) (a b : H) :
    Commute (inPair (R := R) p a) (inPair (R := R) q b) := by
  fin_cases p <;> fin_cases q
  · exact False.elim (hpq rfl)
  · exact (Commute.one_right a).tmul (R := R) (Commute.one_left b)
  · exact (Commute.one_left b).tmul (R := R) (Commute.one_right a)
  · exact False.elim (hpq rfl)

private def block4 (p : Fin 2) : H ⊗[R] H →ₐ[R] (H ⊗[R] H) ⊗[R] (H ⊗[R] H) :=
  match p with
  | 0 => (TensorProduct.includeLeft : H ⊗[R] H →ₐ[R] (H ⊗[R] H) ⊗[R] (H ⊗[R] H))
  | 1 => (TensorProduct.includeRight : H ⊗[R] H →ₐ[R] (H ⊗[R] H) ⊗[R] (H ⊗[R] H))

private lemma commute_block4 {p q : Fin 2} (hpq : p ≠ q) (x y : H ⊗[R] H) :
    Commute (block4 (R := R) p x) (block4 (R := R) q y) := by
  fin_cases p <;> fin_cases q
  · exact False.elim (hpq rfl)
  · exact (Commute.one_right x).tmul (R := R) (Commute.one_left y)
  · exact (Commute.one_left y).tmul (R := R) (Commute.one_right x)
  · exact False.elim (hpq rfl)

private def leg4 (i : Fin 4) : H →ₐ[R] (H ⊗[R] H) ⊗[R] (H ⊗[R] H) :=
  (block4 ⟨i.val / 2, by omega⟩).comp (inPair ⟨i.val % 2, by omega⟩)

private lemma leg4_zero (a : H) : leg4 (R := R) 0 a = (a ⊗ₜ[R] 1) ⊗ₜ[R] (1 ⊗ₜ[R] 1) := rfl

private lemma leg4_one (a : H) : leg4 (R := R) 1 a = (1 ⊗ₜ[R] a) ⊗ₜ[R] (1 ⊗ₜ[R] 1) := rfl

private lemma leg4_two (a : H) : leg4 (R := R) 2 a = (1 ⊗ₜ[R] 1) ⊗ₜ[R] (a ⊗ₜ[R] 1) := rfl

private lemma leg4_three (a : H) : leg4 (R := R) 3 a = (1 ⊗ₜ[R] 1) ⊗ₜ[R] (1 ⊗ₜ[R] a) := rfl

private lemma commute_leg4 {i j : Fin 4} (hij : i ≠ j) (a b : H) :
    Commute (leg4 (R := R) i a) (leg4 (R := R) j b) := by
  by_cases hdiv : (⟨i.val / 2, by omega⟩ : Fin 2) = ⟨j.val / 2, by omega⟩
  · have hmod : (⟨i.val % 2, by omega⟩ : Fin 2) ≠ ⟨j.val % 2, by omega⟩ := by
      intro h; apply hij; apply Fin.ext
      have hd : i.val / 2 = j.val / 2 := Fin.ext_iff.mp hdiv
      have hm : i.val % 2 = j.val % 2 := Fin.ext_iff.mp h
      omega
    change Commute (block4 (R := R) ⟨i.val / 2, _⟩ (inPair (R := R) ⟨i.val % 2, _⟩ a))
      (block4 (R := R) ⟨j.val / 2, _⟩ (inPair (R := R) ⟨j.val % 2, _⟩ b))
    rw [hdiv]
    exact (commute_inPair hmod a b).map (block4 (R := R) ⟨j.val / 2, _⟩)
  · exact commute_block4 hdiv _ _

private def pair4 (i j : Fin 4) (hij : i ≠ j) :
    H ⊗[R] H →ₐ[R] (H ⊗[R] H) ⊗[R] (H ⊗[R] H) :=
  TensorProduct.lift (leg4 i) (leg4 j) (commute_leg4 hij)

private lemma pair4_tmul {i j : Fin 4} (hij : i ≠ j) (a b : H) :
    pair4 i j hij (a ⊗ₜ[R] b) = leg4 i a * leg4 j b := rfl

private lemma pair4_three_zero : pair4 (R := R) (H := H) 3 0 (by decide) =
    (TensorProduct.map (TensorProduct.includeLeft : H →ₐ[R] H ⊗[R] H)
        (TensorProduct.includeRight : H →ₐ[R] H ⊗[R] H)).comp
      (TensorProduct.comm R H H).toAlgHom := by
  refine TensorProduct.ext' fun a b ↦ ?_
  simp [pair4_tmul, leg4_three, leg4_zero, TensorProduct.tmul_mul_tmul]

private lemma pair4_three_one : pair4 (R := R) (H := H) 3 1 (by decide) =
    (TensorProduct.map (TensorProduct.includeRight : H →ₐ[R] H ⊗[R] H)
        (TensorProduct.includeRight : H →ₐ[R] H ⊗[R] H)).comp
      (TensorProduct.comm R H H).toAlgHom := by
  refine TensorProduct.ext' fun a b ↦ ?_
  simp [pair4_tmul, leg4_three, leg4_one, TensorProduct.tmul_mul_tmul]

private lemma pair4_zero_two : pair4 (R := R) (H := H) 0 2 (by decide) =
    TensorProduct.map (TensorProduct.includeLeft : H →ₐ[R] H ⊗[R] H)
      (TensorProduct.includeLeft : H →ₐ[R] H ⊗[R] H) := by
  refine TensorProduct.ext' fun a b ↦ ?_
  simp [pair4_tmul, leg4_zero, leg4_two, TensorProduct.tmul_mul_tmul]

private lemma pair4_one_two : pair4 (R := R) (H := H) 1 2 (by decide) =
    TensorProduct.map (TensorProduct.includeRight : H →ₐ[R] H ⊗[R] H)
      (TensorProduct.includeLeft : H →ₐ[R] H ⊗[R] H) := by
  refine TensorProduct.ext' fun a b ↦ ?_
  simp [pair4_tmul, leg4_one, leg4_two, TensorProduct.tmul_mul_tmul]

variable (𝒪 : OrientedQuantum R H)

/-- Underlying tensor element `r̃ = R^l r_i ⊗ R^m r_j ⊗ r^i r^j ⊗ R_l R_m` of Radford's
oriented quantum algebra structure on `H ⊗[R] H`, where `R = r⁻¹`. -/
def radfordTensorRElem : (H ⊗[R] H) ⊗[R] (H ⊗[R] H) :=
  TensorProduct.map (TensorProduct.includeLeft : H →ₐ[R] H ⊗[R] H)
      (TensorProduct.includeRight : H →ₐ[R] H ⊗[R] H) (TensorProduct.comm R H H 𝒪.invElem) *
    TensorProduct.map (TensorProduct.includeRight : H →ₐ[R] H ⊗[R] H)
      (TensorProduct.includeRight : H →ₐ[R] H ⊗[R] H) (TensorProduct.comm R H H 𝒪.invElem) *
    TensorProduct.map (TensorProduct.includeLeft : H →ₐ[R] H ⊗[R] H)
      (TensorProduct.includeLeft : H →ₐ[R] H ⊗[R] H) 𝒪.rElem *
    TensorProduct.map (TensorProduct.includeRight : H →ₐ[R] H ⊗[R] H)
      (TensorProduct.includeLeft : H →ₐ[R] H ⊗[R] H) 𝒪.rElem

/-- Equational definition of `Algebra.OrientedQuantum.radfordTensorRElem`. -/
theorem radfordTensorRElem_def : 𝒪.radfordTensorRElem =
    TensorProduct.map (TensorProduct.includeLeft : H →ₐ[R] H ⊗[R] H)
        (TensorProduct.includeRight : H →ₐ[R] H ⊗[R] H) (TensorProduct.comm R H H 𝒪.invElem) *
      TensorProduct.map (TensorProduct.includeRight : H →ₐ[R] H ⊗[R] H)
        (TensorProduct.includeRight : H →ₐ[R] H ⊗[R] H) (TensorProduct.comm R H H 𝒪.invElem) *
      TensorProduct.map (TensorProduct.includeLeft : H →ₐ[R] H ⊗[R] H)
        (TensorProduct.includeLeft : H →ₐ[R] H ⊗[R] H) 𝒪.rElem *
      TensorProduct.map (TensorProduct.includeRight : H →ₐ[R] H ⊗[R] H)
        (TensorProduct.includeLeft : H →ₐ[R] H ⊗[R] H) 𝒪.rElem := by rfl

/-- Explicit multiplicative inverse `r̃⁻¹` of `radfordTensorRElem`. -/
def radfordTensorInvElem : (H ⊗[R] H) ⊗[R] (H ⊗[R] H) :=
  TensorProduct.map (TensorProduct.includeRight : H →ₐ[R] H ⊗[R] H)
      (TensorProduct.includeLeft : H →ₐ[R] H ⊗[R] H) 𝒪.invElem *
    TensorProduct.map (TensorProduct.includeLeft : H →ₐ[R] H ⊗[R] H)
      (TensorProduct.includeLeft : H →ₐ[R] H ⊗[R] H) 𝒪.invElem *
    TensorProduct.map (TensorProduct.includeRight : H →ₐ[R] H ⊗[R] H)
      (TensorProduct.includeRight : H →ₐ[R] H ⊗[R] H) (TensorProduct.comm R H H 𝒪.rElem) *
    TensorProduct.map (TensorProduct.includeLeft : H →ₐ[R] H ⊗[R] H)
      (TensorProduct.includeRight : H →ₐ[R] H ⊗[R] H) (TensorProduct.comm R H H 𝒪.rElem)

/-- Equational definition of `Algebra.OrientedQuantum.radfordTensorInvElem`. -/
theorem radfordTensorInvElem_def : 𝒪.radfordTensorInvElem =
    TensorProduct.map (TensorProduct.includeRight : H →ₐ[R] H ⊗[R] H)
        (TensorProduct.includeLeft : H →ₐ[R] H ⊗[R] H) 𝒪.invElem *
      TensorProduct.map (TensorProduct.includeLeft : H →ₐ[R] H ⊗[R] H)
        (TensorProduct.includeLeft : H →ₐ[R] H ⊗[R] H) 𝒪.invElem *
      TensorProduct.map (TensorProduct.includeRight : H →ₐ[R] H ⊗[R] H)
        (TensorProduct.includeRight : H →ₐ[R] H ⊗[R] H) (TensorProduct.comm R H H 𝒪.rElem) *
      TensorProduct.map (TensorProduct.includeLeft : H →ₐ[R] H ⊗[R] H)
        (TensorProduct.includeRight : H →ₐ[R] H ⊗[R] H) (TensorProduct.comm R H H 𝒪.rElem) := by
  rfl

private lemma radfordTensorRElem_eq_pair4 : 𝒪.radfordTensorRElem =
    pair4 3 0 (by decide) 𝒪.invElem * pair4 3 1 (by decide) 𝒪.invElem *
      pair4 0 2 (by decide) 𝒪.rElem * pair4 1 2 (by decide) 𝒪.rElem := by
  rw [radfordTensorRElem_def, pair4_three_zero, pair4_three_one, pair4_zero_two, pair4_one_two]
  rfl

private lemma radfordTensorInvElem_eq_pair4 : 𝒪.radfordTensorInvElem =
    pair4 1 2 (by decide) 𝒪.invElem * pair4 0 2 (by decide) 𝒪.invElem *
      pair4 3 1 (by decide) 𝒪.rElem * pair4 3 0 (by decide) 𝒪.rElem := by
  rw [radfordTensorInvElem_def, pair4_one_two, pair4_zero_two, pair4_three_one, pair4_three_zero]
  rfl

/-- Right-inverse identity `r̃ * r̃⁻¹ = 1` in `(H ⊗[R] H) ⊗[R] (H ⊗[R] H)`. -/
@[simp, grind =] theorem radfordTensorRElem_mul_radfordTensorInvElem :
    𝒪.radfordTensorRElem * 𝒪.radfordTensorInvElem = 1 := by
  rw [radfordTensorRElem_eq_pair4, radfordTensorInvElem_eq_pair4]
  have h12 : pair4 (R := R) 1 2 (by decide) 𝒪.rElem * pair4 1 2 (by decide) 𝒪.invElem = 1 := by
    rw [← map_mul, 𝒪.rElem_mul_invElem, map_one]
  have h02 : pair4 (R := R) 0 2 (by decide) 𝒪.rElem * pair4 0 2 (by decide) 𝒪.invElem = 1 := by
    rw [← map_mul, 𝒪.rElem_mul_invElem, map_one]
  have h31 : pair4 (R := R) 3 1 (by decide) 𝒪.invElem * pair4 3 1 (by decide) 𝒪.rElem = 1 := by
    rw [← map_mul, 𝒪.invElem_mul_rElem, map_one]
  have h30 : pair4 (R := R) 3 0 (by decide) 𝒪.invElem * pair4 3 0 (by decide) 𝒪.rElem = 1 := by
    rw [← map_mul, 𝒪.invElem_mul_rElem, map_one]
  simp only [mul_assoc]
  rw [← mul_assoc (pair4 1 2 _ 𝒪.rElem), h12, one_mul,
    ← mul_assoc (pair4 0 2 _ 𝒪.rElem), h02, one_mul,
    ← mul_assoc (pair4 3 1 _ 𝒪.invElem), h31, one_mul, h30]

/-- Left-inverse identity `r̃⁻¹ * r̃ = 1` in `(H ⊗[R] H) ⊗[R] (H ⊗[R] H)`. -/
@[simp, grind =] theorem radfordTensorInvElem_mul_radfordTensorRElem :
    𝒪.radfordTensorInvElem * 𝒪.radfordTensorRElem = 1 := by
  rw [radfordTensorRElem_eq_pair4, radfordTensorInvElem_eq_pair4]
  have h30 : pair4 (R := R) 3 0 (by decide) 𝒪.rElem * pair4 3 0 (by decide) 𝒪.invElem = 1 := by
    rw [← map_mul, 𝒪.rElem_mul_invElem, map_one]
  have h31 : pair4 (R := R) 3 1 (by decide) 𝒪.rElem * pair4 3 1 (by decide) 𝒪.invElem = 1 := by
    rw [← map_mul, 𝒪.rElem_mul_invElem, map_one]
  have h02 : pair4 (R := R) 0 2 (by decide) 𝒪.invElem * pair4 0 2 (by decide) 𝒪.rElem = 1 := by
    rw [← map_mul, 𝒪.invElem_mul_rElem, map_one]
  have h12 : pair4 (R := R) 1 2 (by decide) 𝒪.invElem * pair4 1 2 (by decide) 𝒪.rElem = 1 := by
    rw [← map_mul, 𝒪.invElem_mul_rElem, map_one]
  simp only [mul_assoc]
  rw [← mul_assoc (pair4 3 0 _ 𝒪.rElem), h30, one_mul,
    ← mul_assoc (pair4 3 1 _ 𝒪.rElem), h31, one_mul,
    ← mul_assoc (pair4 0 2 _ 𝒪.invElem), h02, one_mul, h12]

/-- Bundled unit `r̃ ∈ ((H ⊗[R] H) ⊗[R] (H ⊗[R] H))ˣ` for Radford's tensor construction. -/
def radfordTensorRUnit : ((H ⊗[R] H) ⊗[R] (H ⊗[R] H))ˣ :=
  ⟨𝒪.radfordTensorRElem, 𝒪.radfordTensorInvElem,
    𝒪.radfordTensorRElem_mul_radfordTensorInvElem,
    𝒪.radfordTensorInvElem_mul_radfordTensorRElem⟩

/-- Value of `radfordTensorRUnit` in `(H ⊗[R] H) ⊗[R] (H ⊗[R] H)`. -/
@[simp, grind =] theorem coe_radfordTensorRUnit :
    (𝒪.radfordTensorRUnit : (H ⊗[R] H) ⊗[R] (H ⊗[R] H)) = 𝒪.radfordTensorRElem := by rfl

/-- Value of `radfordTensorRUnit⁻¹` in `(H ⊗[R] H) ⊗[R] (H ⊗[R] H)`. -/
@[simp, grind =] theorem coe_inv_radfordTensorRUnit :
    ((𝒪.radfordTensorRUnit⁻¹ : ((H ⊗[R] H) ⊗[R] (H ⊗[R] H))ˣ) :
      (H ⊗[R] H) ⊗[R] (H ⊗[R] H)) = 𝒪.radfordTensorInvElem := by rfl

/-- Pure-tensor evaluation of the four-fold Radford tensor product
`R^l r_i ⊗ R^m r_j ⊗ r^i r^j ⊗ R_l R_m`. -/
theorem radfordTensor_pure_tmul (R₁ R₂ R₁' R₂' r₁ r₂ r₁' r₂' : H) :
    TensorProduct.map (TensorProduct.includeLeft : H →ₐ[R] H ⊗[R] H)
        (TensorProduct.includeRight : H →ₐ[R] H ⊗[R] H) (TensorProduct.comm R H H (R₁ ⊗ₜ[R] R₂)) *
      TensorProduct.map (TensorProduct.includeRight : H →ₐ[R] H ⊗[R] H)
        (TensorProduct.includeRight : H →ₐ[R] H ⊗[R] H)
        (TensorProduct.comm R H H (R₁' ⊗ₜ[R] R₂')) *
      TensorProduct.map (TensorProduct.includeLeft : H →ₐ[R] H ⊗[R] H)
        (TensorProduct.includeLeft : H →ₐ[R] H ⊗[R] H) (r₁ ⊗ₜ[R] r₂) *
      TensorProduct.map (TensorProduct.includeRight : H →ₐ[R] H ⊗[R] H)
        (TensorProduct.includeLeft : H →ₐ[R] H ⊗[R] H) (r₁' ⊗ₜ[R] r₂') =
    ((R₂ * r₁) ⊗ₜ[R] (R₂' * r₁')) ⊗ₜ[R] ((r₂ * r₂') ⊗ₜ[R] (R₁ * R₁')) := by
  simp only [TensorProduct.comm_tmul, TensorProduct.map_tmul, TensorProduct.includeLeft_apply,
    TensorProduct.includeRight_apply, TensorProduct.tmul_mul_tmul, one_mul, mul_one]

/-- Specialization of `radfordTensorRElem` when `rElem` and `invElem` are pure tensors. -/
theorem radfordTensorRElem_of_tmul {a b c d : H} (hr : 𝒪.rElem = a ⊗ₜ[R] b)
    (hR : 𝒪.invElem = c ⊗ₜ[R] d) :
    𝒪.radfordTensorRElem = ((d * a) ⊗ₜ[R] (d * a)) ⊗ₜ[R] ((b * b) ⊗ₜ[R] (c * c)) := by
  rw [radfordTensorRElem_def, hr, hR, radfordTensor_pure_tmul]

end FourLegAndElements

section OppositeInverseProof

variable {R H : Type*} [CommSemiring R] [Semiring H] [Algebra R H]

private def opLeg1 : H →ₐ[R] (H ⊗[R] H) ⊗[R] (H ⊗[R] H)ᵐᵒᵖ :=
  TensorProduct.includeLeft.comp TensorProduct.includeLeft

private def opLeg2 : H →ₐ[R] (H ⊗[R] H) ⊗[R] (H ⊗[R] H)ᵐᵒᵖ :=
  TensorProduct.includeLeft.comp TensorProduct.includeRight

private def opLeg3 : Hᵐᵒᵖ →ₐ[R] (H ⊗[R] H) ⊗[R] (H ⊗[R] H)ᵐᵒᵖ :=
  TensorProduct.includeRight.comp (TensorProduct.includeLeft : H →ₐ[R] H ⊗[R] H).op

private def opLeg4 : Hᵐᵒᵖ →ₐ[R] (H ⊗[R] H) ⊗[R] (H ⊗[R] H)ᵐᵒᵖ :=
  TensorProduct.includeRight.comp (TensorProduct.includeRight : H →ₐ[R] H ⊗[R] H).op

private def opPair13 : H ⊗[R] Hᵐᵒᵖ →ₐ[R] (H ⊗[R] H) ⊗[R] (H ⊗[R] H)ᵐᵒᵖ :=
  TensorProduct.lift opLeg1 opLeg3 fun a b ↦
    (Commute.one_right (a ⊗ₜ[R] (1 : H))).tmul
      (Commute.one_left (MulOpposite.op (b.unop ⊗ₜ[R] (1 : H))))

private def opPair23 : H ⊗[R] Hᵐᵒᵖ →ₐ[R] (H ⊗[R] H) ⊗[R] (H ⊗[R] H)ᵐᵒᵖ :=
  TensorProduct.lift opLeg2 opLeg3 fun a b ↦
    (Commute.one_right ((1 : H) ⊗ₜ[R] a)).tmul
      (Commute.one_left (MulOpposite.op (b.unop ⊗ₜ[R] (1 : H))))

private def opPair14Op : H ⊗[R] Hᵐᵒᵖ →ₐ[R] ((H ⊗[R] H) ⊗[R] (H ⊗[R] H)ᵐᵒᵖ)ᵐᵒᵖ :=
  TensorProduct.lift ((opLeg4 (R := R) (H := H)).op.comp (AlgEquiv.opOp R H).toAlgHom)
    (opLeg1 (R := R) (H := H)).op fun a b ↦ by
      change Commute (MulOpposite.op (opLeg4 (MulOpposite.op a)))
        (MulOpposite.op (opLeg1 b.unop))
      exact ((Commute.one_left (b.unop ⊗ₜ[R] (1 : H))).tmul
        (Commute.one_right (MulOpposite.op ((1 : H) ⊗ₜ[R] a)))).op

private def opPair24Op : H ⊗[R] Hᵐᵒᵖ →ₐ[R] ((H ⊗[R] H) ⊗[R] (H ⊗[R] H)ᵐᵒᵖ)ᵐᵒᵖ :=
  TensorProduct.lift ((opLeg4 (R := R) (H := H)).op.comp (AlgEquiv.opOp R H).toAlgHom)
    (opLeg2 (R := R) (H := H)).op fun a b ↦ by
      change Commute (MulOpposite.op (opLeg4 (MulOpposite.op a)))
        (MulOpposite.op (opLeg2 b.unop))
      exact ((Commute.one_left ((1 : H) ⊗ₜ[R] b.unop)).tmul
        (Commute.one_right (MulOpposite.op ((1 : H) ⊗ₜ[R] a)))).op

private def opMap14 (z : H ⊗[R] Hᵐᵒᵖ) : (H ⊗[R] H) ⊗[R] (H ⊗[R] H)ᵐᵒᵖ :=
  (opPair14Op z).unop

private def opMap24 (z : H ⊗[R] Hᵐᵒᵖ) : (H ⊗[R] H) ⊗[R] (H ⊗[R] H)ᵐᵒᵖ :=
  (opPair24Op z).unop

private lemma opPair13_tmul (a : H) (b : Hᵐᵒᵖ) :
    opPair13 (R := R) (a ⊗ₜ[R] b) = (a ⊗ₜ[R] 1) ⊗ₜ[R] MulOpposite.op (b.unop ⊗ₜ[R] 1) := by
  simp [opPair13, opLeg1, opLeg3, TensorProduct.tmul_mul_tmul]

private lemma opPair23_tmul (a : H) (b : Hᵐᵒᵖ) :
    opPair23 (R := R) (a ⊗ₜ[R] b) = (1 ⊗ₜ[R] a) ⊗ₜ[R] MulOpposite.op (b.unop ⊗ₜ[R] 1) := by
  simp [opPair23, opLeg2, opLeg3, TensorProduct.tmul_mul_tmul]

private lemma opMap14_tmul (a : H) (b : Hᵐᵒᵖ) :
    opMap14 (R := R) (a ⊗ₜ[R] b) = (b.unop ⊗ₜ[R] 1) ⊗ₜ[R] MulOpposite.op (1 ⊗ₜ[R] a) := by
  simp [opMap14, opPair14Op, opLeg4, opLeg1, TensorProduct.tmul_mul_tmul]

private lemma opMap24_tmul (a : H) (b : Hᵐᵒᵖ) :
    opMap24 (R := R) (a ⊗ₜ[R] b) = (1 ⊗ₜ[R] b.unop) ⊗ₜ[R] MulOpposite.op (1 ⊗ₜ[R] a) := by
  simp [opMap24, opPair24Op, opLeg4, opLeg2, TensorProduct.tmul_mul_tmul]

private lemma opMap14_add (x y : H ⊗[R] Hᵐᵒᵖ) :
    opMap14 (R := R) (x + y) = opMap14 x + opMap14 y := by
  simp [opMap14]

private lemma opMap24_add (x y : H ⊗[R] Hᵐᵒᵖ) :
    opMap24 (R := R) (x + y) = opMap24 x + opMap24 y := by
  simp [opMap24]

private lemma opMap14_mul_eq_one {u v : H ⊗[R] Hᵐᵒᵖ} (h : v * u = 1) :
    opMap14 (R := R) u * opMap14 v = 1 := by
  apply MulOpposite.op_injective
  rw [MulOpposite.op_mul, MulOpposite.op_one]
  change opPair14Op v * opPair14Op u = 1
  rw [← map_mul, h, map_one]

private lemma opMap24_mul_eq_one {u v : H ⊗[R] Hᵐᵒᵖ} (h : v * u = 1) :
    opMap24 (R := R) u * opMap24 v = 1 := by
  apply MulOpposite.op_injective
  rw [MulOpposite.op_mul, MulOpposite.op_one]
  change opPair24Op v * opPair24Op u = 1
  rw [← map_mul, h, map_one]

private lemma opRight_inv_factor (w23 w13 w42 w41 : H ⊗[R] H) :
    TensorProduct.opRightLinearEquiv R (H ⊗[R] H) (H ⊗[R] H)
        (pair4 1 2 (by decide) w23 * pair4 0 2 (by decide) w13 *
          pair4 3 1 (by decide) w42 * pair4 3 0 (by decide) w41) =
      opPair13 (TensorProduct.opRightLinearEquiv R H H w13) *
        opPair23 (TensorProduct.opRightLinearEquiv R H H w23) *
        opMap14 (TensorProduct.opRightLinearEquiv R H H w41) *
        opMap24 (TensorProduct.opRightLinearEquiv R H H w42) := by
  induction w23 using _root_.TensorProduct.inductionOn with
  | tmul a2 b2 => induction w13 using _root_.TensorProduct.inductionOn with
    | tmul a1 b1 => induction w42 using _root_.TensorProduct.inductionOn with
      | tmul a4 b4 => induction w41 using _root_.TensorProduct.inductionOn with
        | tmul a3 b3 =>
          simp only [pair4_tmul, leg4_zero, leg4_one, leg4_two, leg4_three,
            TensorProduct.tmul_mul_tmul, one_mul, mul_one, TensorProduct.opRightLinearEquiv_tmul,
            opPair13_tmul, opPair23_tmul, opMap14_tmul, opMap24_tmul, MulOpposite.unop_op,
            ← MulOpposite.op_mul]
        | add _ _ hx hy =>
          simp only [map_add, mul_add, hx, hy, opMap14_add, add_mul]
      | add _ _ hx hy =>
        simp only [map_add, mul_add, add_mul, hx, hy, opMap24_add]
    | add _ _ hx hy =>
      simp only [map_add, mul_add, add_mul, hx, hy]
  | add _ _ hx hy =>
    simp only [map_add, add_mul, mul_add, hx, hy]

private lemma opRight_r_factor (w41 w42 w13 w23 : H ⊗[R] H) :
    TensorProduct.opRightLinearEquiv R (H ⊗[R] H) (H ⊗[R] H)
        (pair4 3 0 (by decide) w41 * pair4 3 1 (by decide) w42 *
          pair4 0 2 (by decide) w13 * pair4 1 2 (by decide) w23) =
      opMap24 (TensorProduct.opRightLinearEquiv R H H w42) *
        opMap14 (TensorProduct.opRightLinearEquiv R H H w41) *
        opPair23 (TensorProduct.opRightLinearEquiv R H H w23) *
        opPair13 (TensorProduct.opRightLinearEquiv R H H w13) := by
  induction w41 using _root_.TensorProduct.inductionOn with
  | tmul a3 b3 => induction w42 using _root_.TensorProduct.inductionOn with
    | tmul a4 b4 => induction w13 using _root_.TensorProduct.inductionOn with
      | tmul a1 b1 => induction w23 using _root_.TensorProduct.inductionOn with
        | tmul a2 b2 =>
          simp only [pair4_tmul, leg4_zero, leg4_one, leg4_two, leg4_three,
            TensorProduct.tmul_mul_tmul, one_mul, mul_one, TensorProduct.opRightLinearEquiv_tmul,
            opPair13_tmul, opPair23_tmul, opMap14_tmul, opMap24_tmul, MulOpposite.unop_op,
            ← MulOpposite.op_mul]
        | add _ _ hx hy =>
          simp only [map_add, mul_add, add_mul, hx, hy]
      | add _ _ hx hy =>
        simp only [map_add, mul_add, add_mul, hx, hy]
    | add _ _ hx hy =>
      simp only [map_add, mul_add, add_mul, hx, hy, opMap24_add]
  | add _ _ hx hy =>
    simp only [map_add, add_mul, mul_add, hx, hy, opMap14_add]

private lemma map_left_comp_pair4 (A : H →ₐ[R] H) (i j : Fin 4) (hij : i ≠ j) :
    (TensorProduct.map (TensorProduct.map A A) (AlgHom.id R (H ⊗[R] H))).comp (pair4 i j hij) =
      (pair4 i j hij).comp (TensorProduct.map (if i < 2 then A else AlgHom.id R H)
        (if j < 2 then A else AlgHom.id R H)) := by
  refine TensorProduct.ext' fun a b ↦ ?_
  fin_cases i <;> fin_cases j <;>
    simp [pair4_tmul, leg4_zero, leg4_one, leg4_two, leg4_three, TensorProduct.tmul_mul_tmul]

private lemma map_right_comp_pair4 (B : H →ₐ[R] H) (i j : Fin 4) (hij : i ≠ j) :
    (TensorProduct.map (AlgHom.id R (H ⊗[R] H)) (TensorProduct.map B B)).comp (pair4 i j hij) =
      (pair4 i j hij).comp (TensorProduct.map (if 2 ≤ i then B else AlgHom.id R H)
        (if 2 ≤ j then B else AlgHom.id R H)) := by
  refine TensorProduct.ext' fun a b ↦ ?_
  fin_cases i <;> fin_cases j <;>
    simp [pair4_tmul, leg4_zero, leg4_one, leg4_two, leg4_three, TensorProduct.tmul_mul_tmul]

private lemma map_diag_comp_pair4 (A : H →ₐ[R] H) (i j : Fin 4) (hij : i ≠ j) :
    (TensorProduct.map (TensorProduct.map A A) (TensorProduct.map A A)).comp (pair4 i j hij) =
      (pair4 i j hij).comp (TensorProduct.map A A) := by
  refine TensorProduct.ext' fun a b ↦ ?_
  fin_cases i <;> fin_cases j <;>
    simp [pair4_tmul, leg4_zero, leg4_one, leg4_two, leg4_three, TensorProduct.tmul_mul_tmul]

private lemma radfordTensor_op_left (𝒪 : OrientedQuantum R H) :
    TensorProduct.opRightLinearEquiv R (H ⊗[R] H) (H ⊗[R] H)
        (TensorProduct.map (TensorProduct.congr 𝒪.autD 𝒪.autD).toAlgHom
          (AlgHom.id R (H ⊗[R] H)) (𝒪.radfordTensorRUnit⁻¹).val) =
      opPair13 (TensorProduct.opRightLinearEquiv R H H
          (TensorProduct.map 𝒪.autD.toAlgHom (AlgHom.id R H) 𝒪.invElem)) *
        opPair23 (TensorProduct.opRightLinearEquiv R H H
          (TensorProduct.map 𝒪.autD.toAlgHom (AlgHom.id R H) 𝒪.invElem)) *
        opMap14 (TensorProduct.opRightLinearEquiv R H H
          (TensorProduct.map (AlgHom.id R H) 𝒪.autD.toAlgHom 𝒪.rElem)) *
        opMap24 (TensorProduct.opRightLinearEquiv R H H
          (TensorProduct.map (AlgHom.id R H) 𝒪.autD.toAlgHom 𝒪.rElem)) := by
  rw [coe_inv_radfordTensorRUnit, radfordTensorInvElem_eq_pair4]
  have hmap : TensorProduct.map (TensorProduct.congr 𝒪.autD 𝒪.autD).toAlgHom
        (AlgHom.id R (H ⊗[R] H)) =
      TensorProduct.map (TensorProduct.map 𝒪.autD.toAlgHom 𝒪.autD.toAlgHom)
        (AlgHom.id R (H ⊗[R] H)) := rfl
  have h0 : ((0 : Fin 4) < 2) = True := eq_true (by decide)
  have h1 : ((1 : Fin 4) < 2) = True := eq_true (by decide)
  have h2 : ((2 : Fin 4) < 2) = False := eq_false (by decide)
  have h3 : ((3 : Fin 4) < 2) = False := eq_false (by decide)
  conv_lhs =>
    arg 2
    rw [hmap, map_mul, map_mul, map_mul]
    simp only [← AlgHom.comp_apply, map_left_comp_pair4, h0, h1, h2, h3, ite_true, ite_false]
  exact opRight_inv_factor _ _ _ _

private lemma radfordTensor_op_right (𝒪 : OrientedQuantum R H) :
    TensorProduct.opRightLinearEquiv R (H ⊗[R] H) (H ⊗[R] H)
        (TensorProduct.map (AlgHom.id R (H ⊗[R] H))
          (TensorProduct.congr 𝒪.autU 𝒪.autU).toAlgHom 𝒪.radfordTensorRUnit.val) =
      opMap24 (TensorProduct.opRightLinearEquiv R H H
          (TensorProduct.map 𝒪.autU.toAlgHom (AlgHom.id R H) 𝒪.invElem)) *
        opMap14 (TensorProduct.opRightLinearEquiv R H H
          (TensorProduct.map 𝒪.autU.toAlgHom (AlgHom.id R H) 𝒪.invElem)) *
        opPair23 (TensorProduct.opRightLinearEquiv R H H
          (TensorProduct.map (AlgHom.id R H) 𝒪.autU.toAlgHom 𝒪.rElem)) *
        opPair13 (TensorProduct.opRightLinearEquiv R H H
          (TensorProduct.map (AlgHom.id R H) 𝒪.autU.toAlgHom 𝒪.rElem)) := by
  rw [coe_radfordTensorRUnit, radfordTensorRElem_eq_pair4]
  have hmap : TensorProduct.map (AlgHom.id R (H ⊗[R] H))
        (TensorProduct.congr 𝒪.autU 𝒪.autU).toAlgHom =
      TensorProduct.map (AlgHom.id R (H ⊗[R] H))
        (TensorProduct.map 𝒪.autU.toAlgHom 𝒪.autU.toAlgHom) := rfl
  have h0 : (2 ≤ (0 : Fin 4)) = False := eq_false (by decide)
  have h1 : (2 ≤ (1 : Fin 4)) = False := eq_false (by decide)
  have h2 : (2 ≤ (2 : Fin 4)) = True := eq_true (by decide)
  have h3 : (2 ≤ (3 : Fin 4)) = True := eq_true (by decide)
  conv_lhs =>
    arg 2
    rw [hmap, map_mul, map_mul, map_mul]
    simp only [← AlgHom.comp_apply, map_right_comp_pair4, h0, h1, h2, h3, ite_true, ite_false]
  exact opRight_r_factor _ _ _ _

private lemma swapAut_mul_opRight_eq_one (𝒪 : OrientedQuantum R H) :
    TensorProduct.opRightLinearEquiv R H H
        (TensorProduct.map 𝒪.autU.toAlgHom (AlgHom.id R H) 𝒪.invElem) *
      TensorProduct.opRightLinearEquiv R H H
        (TensorProduct.map (AlgHom.id R H) 𝒪.autD.toAlgHom 𝒪.rElem) = 1 := by
  simpa only [swapAut_autD, swapAut_autU, swapAut_invElem, swapAut_rElem] using
    𝒪.swapAut.mul_opRight_eq_one_elem

private lemma swapAut_opRight_mul_eq_one (𝒪 : OrientedQuantum R H) :
    TensorProduct.opRightLinearEquiv R H H
        (TensorProduct.map (AlgHom.id R H) 𝒪.autD.toAlgHom 𝒪.rElem) *
      TensorProduct.opRightLinearEquiv R H H
        (TensorProduct.map 𝒪.autU.toAlgHom (AlgHom.id R H) 𝒪.invElem) = 1 := by
  simpa only [swapAut_autD, swapAut_autU, swapAut_invElem, swapAut_rElem] using
    𝒪.swapAut.opRight_mul_eq_one_elem

private lemma cancel4 {M : Type*} [Monoid M] {a b c d a' b' c' d' : M}
    (ha : a * a' = 1) (hb : b * b' = 1) (hc : c * c' = 1) (hd : d * d' = 1) :
    a * b * c * d * (d' * c' * b' * a') = 1 := by
  simp only [mul_assoc]
  rw [← mul_assoc d d', hd, one_mul, ← mul_assoc c c', hc, one_mul,
    ← mul_assoc b b', hb, one_mul, ha]

private lemma radfordTensor_mul_opRight_eq_one (𝒪 : OrientedQuantum R H) :
    TensorProduct.opRightLinearEquiv R (H ⊗[R] H) (H ⊗[R] H)
        (TensorProduct.map (TensorProduct.congr 𝒪.autD 𝒪.autD).toAlgHom
          (AlgHom.id R (H ⊗[R] H)) (𝒪.radfordTensorRUnit⁻¹).val) *
      TensorProduct.opRightLinearEquiv R (H ⊗[R] H) (H ⊗[R] H)
        (TensorProduct.map (AlgHom.id R (H ⊗[R] H))
          (TensorProduct.congr 𝒪.autU 𝒪.autU).toAlgHom 𝒪.radfordTensorRUnit.val) = 1 := by
  rw [radfordTensor_op_left, radfordTensor_op_right]
  exact cancel4
    (by rw [← map_mul, 𝒪.mul_opRight_eq_one_elem, map_one])
    (by rw [← map_mul, 𝒪.mul_opRight_eq_one_elem, map_one])
    (opMap14_mul_eq_one (swapAut_mul_opRight_eq_one 𝒪))
    (opMap24_mul_eq_one (swapAut_mul_opRight_eq_one 𝒪))

private lemma radfordTensor_opRight_mul_eq_one (𝒪 : OrientedQuantum R H) :
    TensorProduct.opRightLinearEquiv R (H ⊗[R] H) (H ⊗[R] H)
        (TensorProduct.map (AlgHom.id R (H ⊗[R] H))
          (TensorProduct.congr 𝒪.autU 𝒪.autU).toAlgHom 𝒪.radfordTensorRUnit.val) *
      TensorProduct.opRightLinearEquiv R (H ⊗[R] H) (H ⊗[R] H)
        (TensorProduct.map (TensorProduct.congr 𝒪.autD 𝒪.autD).toAlgHom
          (AlgHom.id R (H ⊗[R] H)) (𝒪.radfordTensorRUnit⁻¹).val) = 1 := by
  rw [radfordTensor_op_left, radfordTensor_op_right]
  exact cancel4
    (opMap24_mul_eq_one (swapAut_opRight_mul_eq_one 𝒪))
    (opMap14_mul_eq_one (swapAut_opRight_mul_eq_one 𝒪))
    (by rw [← map_mul, 𝒪.opRight_mul_eq_one_elem, map_one])
    (by rw [← map_mul, 𝒪.opRight_mul_eq_one_elem, map_one])

end OppositeInverseProof

section YangBaxterProof

variable {R H : Type*} [CommSemiring R] [Semiring H] [Algebra R H]

private lemma mul_assoc3 {A B C : Type*} [Semiring A] [Algebra R A]
    [Semiring B] [Algebra R B] [Semiring C] [Algebra R C]
    (x y z : A ⊗[R] (B ⊗[R] C)) : x * y * z = x * (y * z) :=
  mul_assoc x y z

private lemma one_mul3 {A B C : Type*} [Semiring A] [Algebra R A]
    [Semiring B] [Algebra R B] [Semiring C] [Algebra R C]
    (x : A ⊗[R] (B ⊗[R] C)) : 1 * x = x :=
  one_mul x

private lemma mul_one3 {A B C : Type*} [Semiring A] [Algebra R A]
    [Semiring B] [Algebra R B] [Semiring C] [Algebra R C]
    (x : A ⊗[R] (B ⊗[R] C)) : x * 1 = x :=
  mul_one x

private lemma mul_add3 {A B C : Type*} [Semiring A] [Algebra R A]
    [Semiring B] [Algebra R B] [Semiring C] [Algebra R C]
    (x y z : A ⊗[R] (B ⊗[R] C)) : x * (y + z) = x * y + x * z :=
  mul_add x y z

private lemma add_mul3 {A B C : Type*} [Semiring A] [Algebra R A]
    [Semiring B] [Algebra R B] [Semiring C] [Algebra R C]
    (x y z : A ⊗[R] (B ⊗[R] C)) : (x + y) * z = x * z + y * z :=
  add_mul x y z

private lemma mul_assoc6 (x y z : (H ⊗[R] H) ⊗[R] ((H ⊗[R] H) ⊗[R] (H ⊗[R] H))) :
    x * y * z = x * (y * z) :=
  mul_assoc3 x y z

private lemma one_mul6 (x : (H ⊗[R] H) ⊗[R] ((H ⊗[R] H) ⊗[R] (H ⊗[R] H))) : 1 * x = x :=
  one_mul3 x

private lemma mul_one6 (x : (H ⊗[R] H) ⊗[R] ((H ⊗[R] H) ⊗[R] (H ⊗[R] H))) : x * 1 = x :=
  mul_one3 x

private def block6 (p : Fin 3) :
    H ⊗[R] H →ₐ[R] (H ⊗[R] H) ⊗[R] ((H ⊗[R] H) ⊗[R] (H ⊗[R] H)) :=
  match p with
  | 0 => includeFirst R (H ⊗[R] H) (H ⊗[R] H)
  | 1 => includeSecond R (H ⊗[R] H) (H ⊗[R] H)
  | 2 => includeThird R (H ⊗[R] H) (H ⊗[R] H)

private def leg6 (i : Fin 6) :
    H →ₐ[R] (H ⊗[R] H) ⊗[R] ((H ⊗[R] H) ⊗[R] (H ⊗[R] H)) :=
  (block6 ⟨i.val / 2, by omega⟩).comp (inPair ⟨i.val % 2, by omega⟩)

private lemma commute_block6 {p q : Fin 3} (hpq : p ≠ q) (x y : H ⊗[R] H) :
    Commute (block6 (R := R) p x) (block6 (R := R) q y) := by
  fin_cases p <;> fin_cases q
  · exact False.elim (hpq rfl)
  · exact commute_includeFirst_includeSecond x y
  · exact commute_includeFirst_includeThird x y
  · exact (commute_includeFirst_includeSecond y x).symm
  · exact False.elim (hpq rfl)
  · exact commute_includeSecond_includeThird x y
  · exact (commute_includeFirst_includeThird y x).symm
  · exact (commute_includeSecond_includeThird y x).symm
  · exact False.elim (hpq rfl)

private lemma commute_leg6 {i j : Fin 6} (hij : i ≠ j) (a b : H) :
    Commute (leg6 (R := R) i a) (leg6 (R := R) j b) := by
  by_cases hdiv : (⟨i.val / 2, by omega⟩ : Fin 3) = ⟨j.val / 2, by omega⟩
  · have hmod : (⟨i.val % 2, by omega⟩ : Fin 2) ≠ ⟨j.val % 2, by omega⟩ := by
      intro h; apply hij; apply Fin.ext
      have hd : i.val / 2 = j.val / 2 := Fin.ext_iff.mp hdiv
      have hm : i.val % 2 = j.val % 2 := Fin.ext_iff.mp h
      omega
    change Commute (block6 (R := R) ⟨i.val / 2, _⟩ (inPair (R := R) ⟨i.val % 2, _⟩ a))
      (block6 (R := R) ⟨j.val / 2, _⟩ (inPair (R := R) ⟨j.val % 2, _⟩ b))
    rw [hdiv]
    exact (commute_inPair hmod a b).map (block6 (R := R) ⟨j.val / 2, _⟩)
  · exact commute_block6 hdiv _ _

private def pair6 (i j : Fin 6) (hij : i ≠ j) :
    H ⊗[R] H →ₐ[R] (H ⊗[R] H) ⊗[R] ((H ⊗[R] H) ⊗[R] (H ⊗[R] H)) :=
  TensorProduct.lift (leg6 i) (leg6 j) (commute_leg6 hij)

private lemma pair6_tmul {i j : Fin 6} (hij : i ≠ j) (a b : H) :
    pair6 (R := R) i j hij (a ⊗ₜ[R] b) = leg6 i a * leg6 j b := rfl

private lemma commute_mul_right6 {a b c : (H ⊗[R] H) ⊗[R] ((H ⊗[R] H) ⊗[R] (H ⊗[R] H))}
    (hab : Commute a b) (hac : Commute a c) : Commute a (b * c) := by
  change a * (b * c) = (b * c) * a
  rw [← mul_assoc6, hab.eq, mul_assoc6, hac.eq, ← mul_assoc6]

private lemma commute_mul_left6 {a b c : (H ⊗[R] H) ⊗[R] ((H ⊗[R] H) ⊗[R] (H ⊗[R] H))}
    (hac : Commute a c) (hbc : Commute b c) : Commute (a * b) c := by
  change (a * b) * c = c * (a * b)
  rw [mul_assoc6, hbc.eq, ← mul_assoc6, hac.eq, mul_assoc6]

private lemma commute_add_right6 {a b c : (H ⊗[R] H) ⊗[R] ((H ⊗[R] H) ⊗[R] (H ⊗[R] H))}
    (hab : Commute a b) (hac : Commute a c) : Commute a (b + c) := by
  change a * (b + c) = (b + c) * a
  rw [mul_add3, add_mul3, hab.eq, hac.eq]

private lemma commute_add_left6 {a b c : (H ⊗[R] H) ⊗[R] ((H ⊗[R] H) ⊗[R] (H ⊗[R] H))}
    (hac : Commute a c) (hbc : Commute b c) : Commute (a + b) c := by
  change (a + b) * c = c * (a + b)
  rw [add_mul3, mul_add3, hac.eq, hbc.eq]

private lemma commute_pair6 {i j k l : Fin 6} (hij : i ≠ j) (hkl : k ≠ l)
    (hik : i ≠ k) (hil : i ≠ l) (hjk : j ≠ k) (hjl : j ≠ l) (z w : H ⊗[R] H) :
    Commute (pair6 (R := R) i j hij z) (pair6 (R := R) k l hkl w) := by
  induction z using _root_.TensorProduct.inductionOn with
  | tmul a b => induction w using _root_.TensorProduct.inductionOn with
    | tmul c d =>
      change Commute (leg6 (R := R) i a * leg6 (R := R) j b)
        (leg6 (R := R) k c * leg6 (R := R) l d)
      exact commute_mul_left6
        (commute_mul_right6 (commute_leg6 hik a c) (commute_leg6 hil a d))
        (commute_mul_right6 (commute_leg6 hjk b c) (commute_leg6 hjl b d))
    | add _ _ hx hy =>
      rw [algHom_map_add (pair6 (R := R) (H := H) k l hkl)]
      exact commute_add_right6 hx hy
  | add _ _ hx hy =>
    rw [algHom_map_add (pair6 (R := R) (H := H) i j hij)]
    exact commute_add_left6 hx hy

private def shift13 (k : Fin 4) : Fin 6 :=
  match k with | 0 => 0 | 1 => 1 | 2 => 4 | 3 => 5

private lemma shift13_injective : Function.Injective shift13 := by
  intro a b h; fin_cases a <;> fin_cases b <;> simp_all [shift13]

private lemma include12_comp_pair4 (i j : Fin 4) (hij : i ≠ j) :
    (include12 (H ⊗[R] H)).comp (pair4 (R := R) (H := H) i j hij) =
      pair6 (i.castAdd 2) (j.castAdd 2)
        (fun h ↦ hij (Fin.ext (Fin.mk.inj h))) := by
  refine TensorProduct.ext' fun a b ↦ ?_
  have hl : ∀ k : Fin 4, ∀ c : H,
      include12 (H ⊗[R] H) (leg4 (R := R) k c) = leg6 (k.castAdd 2) c := by
    intro k c; fin_cases k <;> rfl
  simp [pair4_tmul, pair6_tmul, hl]

private lemma include13_comp_pair4 (i j : Fin 4) (hij : i ≠ j) :
    (include13 (H ⊗[R] H)).comp (pair4 (R := R) (H := H) i j hij) =
      pair6 (shift13 i) (shift13 j) (shift13_injective.ne hij) := by
  refine TensorProduct.ext' fun a b ↦ ?_
  have hl : ∀ k : Fin 4, ∀ c : H,
      include13 (H ⊗[R] H) (leg4 (R := R) k c) = leg6 (shift13 k) c := by
    intro k c; fin_cases k <;> rfl
  simp [pair4_tmul, pair6_tmul, hl]

private lemma include23_comp_pair4 (i j : Fin 4) (hij : i ≠ j) :
    (include23 (H ⊗[R] H)).comp (pair4 (R := R) (H := H) i j hij) =
      pair6 (i.natAdd 2) (j.natAdd 2)
        (fun h ↦ hij (Fin.ext (Nat.add_left_cancel (congrArg Fin.val h)))) := by
  refine TensorProduct.ext' fun a b ↦ ?_
  have hl : ∀ k : Fin 4, ∀ c : H,
      include23 (H ⊗[R] H) (leg4 (R := R) k c) = leg6 (k.natAdd 2) c := by
    intro k c; fin_cases k <;> rfl
  simp [pair4_tmul, pair6_tmul, hl]

private def r6 (𝒪 : OrientedQuantum R H) (i j : Fin 6) (hij : i ≠ j) :
    (H ⊗[R] H) ⊗[R] ((H ⊗[R] H) ⊗[R] (H ⊗[R] H)) :=
  pair6 i j hij 𝒪.rElem

private def R6 (𝒪 : OrientedQuantum R H) (i j : Fin 6) (hij : i ≠ j) :
    (H ⊗[R] H) ⊗[R] ((H ⊗[R] H) ⊗[R] (H ⊗[R] H)) :=
  pair6 i j hij 𝒪.invElem

private lemma hc_rr (𝒪 : OrientedQuantum R H) (i j k l : Fin 6) {hij : i ≠ j} {hkl : k ≠ l}
    (hik : i ≠ k := by decide) (hil : i ≠ l := by decide)
    (hjk : j ≠ k := by decide) (hjl : j ≠ l := by decide) :
    r6 𝒪 i j hij * r6 𝒪 k l hkl = r6 𝒪 k l hkl * r6 𝒪 i j hij :=
  (commute_pair6 hij hkl hik hil hjk hjl 𝒪.rElem 𝒪.rElem).eq

private lemma hc_RR (𝒪 : OrientedQuantum R H) (i j k l : Fin 6) {hij : i ≠ j} {hkl : k ≠ l}
    (hik : i ≠ k := by decide) (hil : i ≠ l := by decide)
    (hjk : j ≠ k := by decide) (hjl : j ≠ l := by decide) :
    R6 𝒪 i j hij * R6 𝒪 k l hkl = R6 𝒪 k l hkl * R6 𝒪 i j hij :=
  (commute_pair6 hij hkl hik hil hjk hjl 𝒪.invElem 𝒪.invElem).eq

private lemma hc_rR (𝒪 : OrientedQuantum R H) (i j k l : Fin 6) {hij : i ≠ j} {hkl : k ≠ l}
    (hik : i ≠ k := by decide) (hil : i ≠ l := by decide)
    (hjk : j ≠ k := by decide) (hjl : j ≠ l := by decide) :
    r6 𝒪 i j hij * R6 𝒪 k l hkl = R6 𝒪 k l hkl * r6 𝒪 i j hij :=
  (commute_pair6 hij hkl hik hil hjk hjl 𝒪.rElem 𝒪.invElem).eq

private lemma r6_mul_R6 (𝒪 : OrientedQuantum R H) (i j : Fin 6) (hij : i ≠ j) :
    r6 𝒪 i j hij * R6 𝒪 i j hij = 1 := by
  rw [r6, R6, ← algHom_map_mul (pair6 (R := R) (H := H) i j hij), 𝒪.rElem_mul_invElem,
    algHom_map_one (pair6 (R := R) (H := H) i j hij)]

private lemma R6_mul_r6 (𝒪 : OrientedQuantum R H) (i j : Fin 6) (hij : i ≠ j) :
    R6 𝒪 i j hij * r6 𝒪 i j hij = 1 := by
  rw [r6, R6, ← algHom_map_mul (pair6 (R := R) (H := H) i j hij), 𝒪.invElem_mul_rElem,
    algHom_map_one (pair6 (R := R) (H := H) i j hij)]

private def liftThree6 (i j k : Fin 6) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    H ⊗[R] (H ⊗[R] H) →ₐ[R] (H ⊗[R] H) ⊗[R] ((H ⊗[R] H) ⊗[R] (H ⊗[R] H)) :=
  liftThree (leg6 i) (leg6 j) (leg6 k)
    (commute_leg6 hij) (commute_leg6 hik) (commute_leg6 hjk)

private lemma liftThree6_comp (i j k : Fin 6) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    (liftThree6 (R := R) (H := H) i j k hij hik hjk).comp (include12 H) =
        pair6 i j hij ∧
      (liftThree6 (R := R) (H := H) i j k hij hik hjk).comp (include13 H) =
        pair6 i k hik ∧
      (liftThree6 (R := R) (H := H) i j k hij hik hjk).comp (include23 H) =
        pair6 j k hjk := by
  refine ⟨TensorProduct.ext' fun a b ↦ ?_, TensorProduct.ext' fun a c ↦ ?_,
    TensorProduct.ext' fun b c ↦ ?_⟩
  · change liftThree6 i j k hij hik hjk (include12 H (a ⊗ₜ[R] b)) =
      pair6 i j hij (a ⊗ₜ[R] b)
    rw [include12_tmul, liftThree6, liftThree_tmul, pair6_tmul,
      algHom_map_one (leg6 (R := R) k), mul_one6]
  · change liftThree6 i j k hij hik hjk (include13 H (a ⊗ₜ[R] c)) =
      pair6 i k hik (a ⊗ₜ[R] c)
    rw [include13_tmul, liftThree6, liftThree_tmul, pair6_tmul,
      algHom_map_one (leg6 (R := R) j), one_mul6]
  · change liftThree6 i j k hij hik hjk (include23 H (b ⊗ₜ[R] c)) =
      pair6 j k hjk (b ⊗ₜ[R] c)
    rw [include23_tmul, liftThree6, liftThree_tmul, pair6_tmul,
      algHom_map_one (leg6 (R := R) i), one_mul6]

private lemma pair6_ybe (𝒪 : OrientedQuantum R H) (i j k : Fin 6)
    (hij : i ≠ j := by decide) (hik : i ≠ k := by decide) (hjk : j ≠ k := by decide) :
    r6 𝒪 i j hij * r6 𝒪 i k hik * r6 𝒪 j k hjk =
      r6 𝒪 j k hjk * r6 𝒪 i k hik * r6 𝒪 i j hij := by
  obtain ⟨h12, h13, h23⟩ := liftThree6_comp (R := R) (H := H) i j k hij hik hjk
  have h := congrArg (liftThree6 (R := R) (H := H) i j k hij hik hjk) 𝒪.yang_baxter_elem
  simp only [map_mul, ← AlgHom.comp_apply, h12, h13, h23, ← 𝒪.rElem_def] at h
  exact h

private lemma pair6_ybe_inv (𝒪 : OrientedQuantum R H) (i j k : Fin 6)
    (hij : i ≠ j := by decide) (hik : i ≠ k := by decide) (hjk : j ≠ k := by decide) :
    R6 𝒪 j k hjk * R6 𝒪 i k hik * R6 𝒪 i j hij =
      R6 𝒪 i j hij * R6 𝒪 i k hik * R6 𝒪 j k hjk := by
  obtain ⟨h12, h13, h23⟩ := liftThree6_comp (R := R) (H := H) i j k hij hik hjk
  have h := congrArg (liftThree6 (R := R) (H := H) i j k hij hik hjk) 𝒪.yang_baxter_inv_elem
  simp only [map_mul, ← AlgHom.comp_apply, h12, h13, h23] at h
  exact h

private lemma pair6_r_r_mul_R (𝒪 : OrientedQuantum R H) (i j k : Fin 6)
    (hij : i ≠ j := by decide) (hik : i ≠ k := by decide) (hjk : j ≠ k := by decide) :
    r6 𝒪 i k hik * r6 𝒪 j k hjk * R6 𝒪 i j hij =
      R6 𝒪 i j hij * r6 𝒪 j k hjk * r6 𝒪 i k hik :=
  calc r6 𝒪 i k hik * r6 𝒪 j k hjk * R6 𝒪 i j hij
      = R6 𝒪 i j hij * (r6 𝒪 i j hij * r6 𝒪 i k hik * r6 𝒪 j k hjk) * R6 𝒪 i j hij := by
        rw [mul_assoc6 (r6 𝒪 i j hij), ← mul_assoc6 (R6 𝒪 i j hij) (r6 𝒪 i j hij),
          R6_mul_r6, one_mul6]
    _ = R6 𝒪 i j hij * (r6 𝒪 j k hjk * r6 𝒪 i k hik * r6 𝒪 i j hij) * R6 𝒪 i j hij := by
        rw [pair6_ybe 𝒪 i j k hij hik hjk]
    _ = R6 𝒪 i j hij * r6 𝒪 j k hjk * r6 𝒪 i k hik := by
        simp only [mul_assoc6, r6_mul_R6, mul_one6]

private lemma pair6_r_mul_R_R (𝒪 : OrientedQuantum R H) (i j k : Fin 6)
    (hij : i ≠ j := by decide) (hik : i ≠ k := by decide) (hjk : j ≠ k := by decide) :
    r6 𝒪 j k hjk * R6 𝒪 i j hij * R6 𝒪 i k hik =
      R6 𝒪 i k hik * R6 𝒪 i j hij * r6 𝒪 j k hjk :=
  calc r6 𝒪 j k hjk * R6 𝒪 i j hij * R6 𝒪 i k hik
      = (r6 𝒪 j k hjk * (R6 𝒪 i j hij * R6 𝒪 i k hik * R6 𝒪 j k hjk)) * r6 𝒪 j k hjk := by
        simp only [mul_assoc6, R6_mul_r6, mul_one6]
    _ = (r6 𝒪 j k hjk * (R6 𝒪 j k hjk * R6 𝒪 i k hik * R6 𝒪 i j hij)) * r6 𝒪 j k hjk := by
        rw [← pair6_ybe_inv 𝒪 i j k hij hik hjk]
    _ = R6 𝒪 i k hik * R6 𝒪 i j hij * r6 𝒪 j k hjk := by
        simp only [← mul_assoc6, r6_mul_R6, one_mul6]

private lemma swap2 {a b : (H ⊗[R] H) ⊗[R] ((H ⊗[R] H) ⊗[R] (H ⊗[R] H))}
    (h : a * b = b * a) (c : (H ⊗[R] H) ⊗[R] ((H ⊗[R] H) ⊗[R] (H ⊗[R] H))) :
    a * (b * c) = b * (a * c) := by
  rw [← mul_assoc6, h, mul_assoc6]

private lemma rew3 {a b c p q r : (H ⊗[R] H) ⊗[R] ((H ⊗[R] H) ⊗[R] (H ⊗[R] H))}
    (h : a * b * c = p * q * r)
    (d : (H ⊗[R] H) ⊗[R] ((H ⊗[R] H) ⊗[R] (H ⊗[R] H))) :
    a * (b * (c * d)) = p * (q * (r * d)) := by
  rw [← mul_assoc6, ← mul_assoc6, h, mul_assoc6, mul_assoc6]

private lemma rew3_tail {a b c p q r : (H ⊗[R] H) ⊗[R] ((H ⊗[R] H) ⊗[R] (H ⊗[R] H))}
    (h : a * b * c = p * q * r) : a * (b * c) = p * (q * r) := by
  rw [← mul_assoc6, h, mul_assoc6]

private lemma radfordTensor_yang_baxter (𝒪 : OrientedQuantum R H) :
    include12 (H ⊗[R] H) 𝒪.radfordTensorRUnit.val *
        include13 (H ⊗[R] H) 𝒪.radfordTensorRUnit.val *
        include23 (H ⊗[R] H) 𝒪.radfordTensorRUnit.val =
      include23 (H ⊗[R] H) 𝒪.radfordTensorRUnit.val *
        include13 (H ⊗[R] H) 𝒪.radfordTensorRUnit.val *
        include12 (H ⊗[R] H) 𝒪.radfordTensorRUnit.val := by
  rw [coe_radfordTensorRUnit, radfordTensorRElem_eq_pair4]
  have h12 : include12 (H ⊗[R] H)
      (pair4 3 0 (by decide) 𝒪.invElem * pair4 3 1 (by decide) 𝒪.invElem *
        pair4 0 2 (by decide) 𝒪.rElem * pair4 1 2 (by decide) 𝒪.rElem) =
      R6 𝒪 3 0 (by decide) * R6 𝒪 3 1 (by decide) *
        r6 𝒪 0 2 (by decide) * r6 𝒪 1 2 (by decide) := by
    simp only [map_mul, ← AlgHom.comp_apply, include12_comp_pair4]; rfl
  have h13 : include13 (H ⊗[R] H)
      (pair4 3 0 (by decide) 𝒪.invElem * pair4 3 1 (by decide) 𝒪.invElem *
        pair4 0 2 (by decide) 𝒪.rElem * pair4 1 2 (by decide) 𝒪.rElem) =
      R6 𝒪 5 0 (by decide) * R6 𝒪 5 1 (by decide) *
        r6 𝒪 0 4 (by decide) * r6 𝒪 1 4 (by decide) := by
    simp only [map_mul, ← AlgHom.comp_apply, include13_comp_pair4]; rfl
  have h23 : include23 (H ⊗[R] H)
      (pair4 3 0 (by decide) 𝒪.invElem * pair4 3 1 (by decide) 𝒪.invElem *
        pair4 0 2 (by decide) 𝒪.rElem * pair4 1 2 (by decide) 𝒪.rElem) =
      R6 𝒪 5 2 (by decide) * R6 𝒪 5 3 (by decide) *
        r6 𝒪 2 4 (by decide) * r6 𝒪 3 4 (by decide) := by
    simp only [map_mul, ← AlgHom.comp_apply, include23_comp_pair4]; rfl
  rw [h12, h13, h23]
  have hLHS :
      (R6 𝒪 3 0 (by decide) * R6 𝒪 3 1 (by decide) * r6 𝒪 0 2 (by decide) *
          r6 𝒪 1 2 (by decide)) *
        (R6 𝒪 5 0 (by decide) * R6 𝒪 5 1 (by decide) * r6 𝒪 0 4 (by decide) *
          r6 𝒪 1 4 (by decide)) *
        (R6 𝒪 5 2 (by decide) * R6 𝒪 5 3 (by decide) * r6 𝒪 2 4 (by decide) *
          r6 𝒪 3 4 (by decide)) =
      (R6 𝒪 3 0 (by decide) * R6 𝒪 3 1 (by decide) * R6 𝒪 5 2 (by decide) * R6 𝒪 5 0 (by decide) *
          R6 𝒪 5 1 (by decide) * R6 𝒪 5 3 (by decide)) *
        (r6 𝒪 0 2 (by decide) * r6 𝒪 1 2 (by decide) * r6 𝒪 0 4 (by decide) *
          r6 𝒪 1 4 (by decide) * r6 𝒪 2 4 (by decide) * r6 𝒪 3 4 (by decide)) := by
    simp only [mul_assoc6]
    rw [swap2 (hc_rR 𝒪 1 4 5 2), swap2 (hc_rR 𝒪 0 4 5 2),
      swap2 (hc_rR 𝒪 1 4 5 3), swap2 (hc_rR 𝒪 0 4 5 3),
      swap2 (hc_rR 𝒪 1 2 5 0),
      rew3 (pair6_r_mul_R_R 𝒪 5 1 2),
      rew3 (pair6_r_mul_R_R 𝒪 5 0 2),
      swap2 (hc_rR 𝒪 1 2 5 3), swap2 (hc_rR 𝒪 0 2 5 1), swap2 (hc_rR 𝒪 0 2 5 3)]
  have hRHS :
      (R6 𝒪 5 2 (by decide) * R6 𝒪 5 3 (by decide) * r6 𝒪 2 4 (by decide) *
          r6 𝒪 3 4 (by decide)) *
        (R6 𝒪 5 0 (by decide) * R6 𝒪 5 1 (by decide) * r6 𝒪 0 4 (by decide) *
          r6 𝒪 1 4 (by decide)) *
        (R6 𝒪 3 0 (by decide) * R6 𝒪 3 1 (by decide) * r6 𝒪 0 2 (by decide) *
          r6 𝒪 1 2 (by decide)) =
      (R6 𝒪 5 2 (by decide) * R6 𝒪 5 3 (by decide) * R6 𝒪 5 0 (by decide) * R6 𝒪 5 1 (by decide) *
          R6 𝒪 3 0 (by decide) * R6 𝒪 3 1 (by decide)) *
        (r6 𝒪 2 4 (by decide) * r6 𝒪 0 4 (by decide) * r6 𝒪 1 4 (by decide) *
          r6 𝒪 3 4 (by decide) * r6 𝒪 0 2 (by decide) * r6 𝒪 1 2 (by decide)) := by
    simp only [mul_assoc6]
    rw [swap2 (hc_rR 𝒪 3 4 5 0), swap2 (hc_rR 𝒪 3 4 5 1),
      swap2 (hc_rR 𝒪 2 4 5 0), swap2 (hc_rR 𝒪 2 4 5 1),
      swap2 (hc_rR 𝒪 1 4 3 0),
      rew3 (pair6_r_r_mul_R 𝒪 3 0 4),
      swap2 (hc_rR 𝒪 2 4 3 0),
      rew3 (pair6_r_r_mul_R 𝒪 3 1 4),
      swap2 (hc_rR 𝒪 0 4 3 1), swap2 (hc_rR 𝒪 2 4 3 1)]
  have hR :
      R6 𝒪 3 0 (by decide) * R6 𝒪 3 1 (by decide) * R6 𝒪 5 2 (by decide) * R6 𝒪 5 0 (by decide) *
          R6 𝒪 5 1 (by decide) * R6 𝒪 5 3 (by decide) =
        R6 𝒪 5 2 (by decide) * R6 𝒪 5 3 (by decide) * R6 𝒪 5 0 (by decide) *
          R6 𝒪 5 1 (by decide) * R6 𝒪 3 0 (by decide) * R6 𝒪 3 1 (by decide) := by
    simp only [mul_assoc6]
    rw [swap2 (hc_RR 𝒪 3 1 5 2), swap2 (hc_RR 𝒪 3 0 5 2), swap2 (hc_RR 𝒪 3 1 5 0),
      rew3_tail (pair6_ybe_inv 𝒪 5 3 1), rew3 (pair6_ybe_inv 𝒪 5 3 0),
      swap2 (hc_RR 𝒪 3 0 5 1)]
  have hr :
      r6 𝒪 0 2 (by decide) * r6 𝒪 1 2 (by decide) * r6 𝒪 0 4 (by decide) * r6 𝒪 1 4 (by decide) *
          r6 𝒪 2 4 (by decide) * r6 𝒪 3 4 (by decide) =
        r6 𝒪 2 4 (by decide) * r6 𝒪 0 4 (by decide) * r6 𝒪 1 4 (by decide) *
          r6 𝒪 3 4 (by decide) * r6 𝒪 0 2 (by decide) * r6 𝒪 1 2 (by decide) := by
    simp only [mul_assoc6]
    rw [swap2 (hc_rr 𝒪 1 2 0 4), rew3 (pair6_ybe 𝒪 1 2 4), rew3 (pair6_ybe 𝒪 0 2 4),
      hc_rr 𝒪 1 2 3 4, swap2 (hc_rr 𝒪 0 2 1 4), swap2 (hc_rr 𝒪 0 2 3 4)]
  rw [hLHS, hRHS, hR, hr]

end YangBaxterProof

section RadfordTensorDef

variable {R H : Type*} [CommSemiring R] [Semiring H] [Algebra R H]

private lemma radfordTensor_map_diag (𝒪 : OrientedQuantum R H) (A : H ≃ₐ[R] H)
    (hr : TensorProduct.map A.toAlgHom A.toAlgHom 𝒪.rElem = 𝒪.rElem)
    (hR : TensorProduct.map A.toAlgHom A.toAlgHom 𝒪.invElem = 𝒪.invElem) :
    TensorProduct.map (TensorProduct.congr A A).toAlgHom (TensorProduct.congr A A).toAlgHom
        𝒪.radfordTensorRUnit.val = 𝒪.radfordTensorRUnit.val := by
  rw [coe_radfordTensorRUnit, radfordTensorRElem_eq_pair4]
  have hmap : TensorProduct.map (TensorProduct.congr A A).toAlgHom
      (TensorProduct.congr A A).toAlgHom =
      TensorProduct.map (TensorProduct.map A.toAlgHom A.toAlgHom)
        (TensorProduct.map A.toAlgHom A.toAlgHom) := rfl
  rw [hmap, map_mul, map_mul, map_mul]
  simp only [← AlgHom.comp_apply, map_diag_comp_pair4]
  simp only [AlgHom.comp_apply, hr, hR]

/-- Radford's oriented quantum algebra structure `(H ⊗[R] H, r̃, D ⊗ D, U ⊗ U)` on the tensor
square of an oriented quantum algebra `(H, r, D, U)`. -/
def radfordTensor (𝒪 : OrientedQuantum R H) : OrientedQuantum R (H ⊗[R] H) where
  rUnit := 𝒪.radfordTensorRUnit
  autD := TensorProduct.congr 𝒪.autD 𝒪.autD
  autU := TensorProduct.congr 𝒪.autU 𝒪.autU
  commute_aut := by
    rw [← TensorProduct.congr_trans, ← TensorProduct.congr_trans, 𝒪.commute_aut]
  mul_opRight_eq_one := radfordTensor_mul_opRight_eq_one 𝒪
  opRight_mul_eq_one := radfordTensor_opRight_mul_eq_one 𝒪
  map_autD_rElem := radfordTensor_map_diag 𝒪 𝒪.autD
    (by rw [rElem_def]; exact 𝒪.map_autD_rElem) 𝒪.map_autD_invElem
  map_autU_rElem := radfordTensor_map_diag 𝒪 𝒪.autU
    (by rw [rElem_def]; exact 𝒪.map_autU_rElem) 𝒪.map_autU_invElem
  yang_baxter_elem := radfordTensor_yang_baxter 𝒪

variable (𝒪 : OrientedQuantum R H)

/-- Underlying unit of `𝒪.radfordTensor`. -/
@[simp, grind =] theorem radfordTensor_rUnit :
    𝒪.radfordTensor.rUnit = 𝒪.radfordTensorRUnit := by rfl

/-- Underlying tensor element of `𝒪.radfordTensor`. -/
@[simp, grind =] theorem radfordTensor_rElem :
    𝒪.radfordTensor.rElem = 𝒪.radfordTensorRElem := by
  rw [rElem_def, radfordTensor_rUnit, coe_radfordTensorRUnit]

/-- Underlying inverse tensor element of `𝒪.radfordTensor`. -/
@[simp, grind =] theorem radfordTensor_invElem :
    𝒪.radfordTensor.invElem = 𝒪.radfordTensorInvElem := by
  rw [invElem_def, radfordTensor_rUnit, coe_inv_radfordTensorRUnit]

/-- First automorphism of `𝒪.radfordTensor` is `TensorProduct.congr 𝒪.autD 𝒪.autD`. -/
@[simp, grind =] theorem radfordTensor_autD :
    𝒪.radfordTensor.autD = TensorProduct.congr 𝒪.autD 𝒪.autD := by rfl

/-- Second automorphism of `𝒪.radfordTensor` is `TensorProduct.congr 𝒪.autU 𝒪.autU`. -/
@[simp, grind =] theorem radfordTensor_autU :
    𝒪.radfordTensor.autU = TensorProduct.congr 𝒪.autU 𝒪.autU := by rfl

/-- Explicit four-factor formula for `𝒪.radfordTensor.rElem`. -/
theorem radfordTensor_rElem_eq : 𝒪.radfordTensor.rElem =
    TensorProduct.map (TensorProduct.includeLeft : H →ₐ[R] H ⊗[R] H)
        (TensorProduct.includeRight : H →ₐ[R] H ⊗[R] H) (TensorProduct.comm R H H 𝒪.invElem) *
      TensorProduct.map (TensorProduct.includeRight : H →ₐ[R] H ⊗[R] H)
        (TensorProduct.includeRight : H →ₐ[R] H ⊗[R] H) (TensorProduct.comm R H H 𝒪.invElem) *
      TensorProduct.map (TensorProduct.includeLeft : H →ₐ[R] H ⊗[R] H)
        (TensorProduct.includeLeft : H →ₐ[R] H ⊗[R] H) 𝒪.rElem *
      TensorProduct.map (TensorProduct.includeRight : H →ₐ[R] H ⊗[R] H)
        (TensorProduct.includeLeft : H →ₐ[R] H ⊗[R] H) 𝒪.rElem := by
  rw [radfordTensor_rElem, radfordTensorRElem_def]

/-- `IsOrientedQuantum` witness for `𝒪.radfordTensor`. -/
theorem isOrientedQuantum_radfordTensor :
    IsOrientedQuantum 𝒪.radfordTensorRUnit (TensorProduct.congr 𝒪.autD 𝒪.autD)
      (TensorProduct.congr 𝒪.autU 𝒪.autU) :=
  𝒪.radfordTensor.isOrientedQuantum_rUnit

end RadfordTensorDef

end Algebra.OrientedQuantum

namespace HopfAlgebra.SweedlerFour

section Witnesses

open Bialgebra

private def signChar {R : Type*} [CommRing R] : SweedlerFour R →ₐ[R] R :=
  liftAlgHom (-1) 0 (by simp) (by simp) (by simp)

private def evalQuad {R : Type*} [CommRing R] :
    (SweedlerFour R ⊗[R] SweedlerFour R) ⊗[R] (SweedlerFour R ⊗[R] SweedlerFour R) →ₐ[R] R :=
  Algebra.TensorProduct.lift
    (Algebra.TensorProduct.lift (signChar (R := R)) (counitAlgHom (R := R))
      fun _ _ ↦ Commute.all _ _)
    (Algebra.TensorProduct.lift (counitAlgHom (R := R)) (signChar (R := R))
      fun _ _ ↦ Commute.all _ _)
    fun _ _ ↦ Commute.all _ _

private lemma two_mul_radfordRZero_map {R : Type*} [CommRing R] [Invertible (2 : R)]
    (f₁ f₂ : SweedlerFour R →ₐ[R] R) :
    (Algebra.TensorProduct.lift f₁ f₂ fun _ _ ↦ Commute.all _ _) radfordRZero =
      ⅟(2 : R) * (1 + f₂ g + f₁ g - f₁ g * f₂ g) := by
  rw [radfordRZero_def, map_smul, smul_eq_mul]
  simp only [map_sub, map_add, Algebra.TensorProduct.lift_tmul, map_one, one_mul, mul_one]

private lemma radfordRMatrix_lift_eq {R : Type*} [CommRing R] [Invertible (2 : R)]
    (μ : R) (f₁ f₂ : SweedlerFour R →ₐ[R] R)
    (h1x : f₁ x = 0) (h2x : f₂ x = 0) (h1gx : f₁ gx = 0) (h2gx : f₂ gx = 0) :
    (Algebra.TensorProduct.lift f₁ f₂ fun _ _ ↦ Commute.all _ _) (radfordRMatrix μ).rElem =
      ⅟(2 : R) * (1 + f₂ g + f₁ g - f₁ g * f₂ g) ∧
    (Algebra.TensorProduct.lift f₁ f₂ fun _ _ ↦ Commute.all _ _) (radfordRMatrix μ).invElem =
      ⅟(2 : R) * (1 + f₂ g + f₁ g - f₁ g * f₂ g) := by
  have hz : (Algebra.TensorProduct.lift f₁ f₂ fun _ _ ↦ Commute.all _ _)
      (x ⊗ₜ[R] x - x ⊗ₜ[R] gx + gx ⊗ₜ[R] x + gx ⊗ₜ[R] gx) = 0 := by
    simp [h1x, h2x, h1gx, h2gx]
  have hz' : (Algebra.TensorProduct.lift f₁ f₂ fun _ _ ↦ Commute.all _ _)
      (x ⊗ₜ[R] x + x ⊗ₜ[R] gx - gx ⊗ₜ[R] x + gx ⊗ₜ[R] gx) = 0 := by
    simp [h1x, h2x, h1gx, h2gx]
  constructor <;> [rw [radfordRMatrix_rElem]; rw [radfordRMatrix_invElem]] <;>
    simp only [map_add, map_smul, smul_eq_mul, hz, hz', mul_zero, add_zero,
      two_mul_radfordRZero_map]

private lemma evalQuad_map {R : Type*} [CommRing R]
    (f g : SweedlerFour R →ₐ[R] SweedlerFour R ⊗[R] SweedlerFour R)
    (f₁ f₂ : SweedlerFour R →ₐ[R] R)
    (h : ∀ a b : SweedlerFour R, evalQuad (R := R) (f a ⊗ₜ[R] g b) = f₁ a * f₂ b)
    (z : SweedlerFour R ⊗[R] SweedlerFour R) :
    evalQuad (Algebra.TensorProduct.map f g z) =
      Algebra.TensorProduct.lift f₁ f₂ (fun _ _ ↦ Commute.all _ _) z := by
  induction z using _root_.TensorProduct.inductionOn with
  | tmul a b => simpa using h a b
  | add x y hx hy =>
    rw [map_add, Algebra.OrientedQuantum.algHom_map_add (evalQuad (R := R)), hx, hy, map_add]

private lemma evalQuad_radfordTensor_radfordRMatrix {R : Type*} [CommRing R] [Invertible (2 : R)]
    (μ : R) :
    evalQuad ((UniversalRMatrix.toOrientedQuantum (radfordRMatrix μ)).radfordTensor.rUnit :
      (SweedlerFour R ⊗[R] SweedlerFour R) ⊗[R] (SweedlerFour R ⊗[R] SweedlerFour R)) = -1 := by
  let φ₁ := Algebra.TensorProduct.lift (signChar (R := R)) (counitAlgHom (R := R))
    fun _ _ ↦ Commute.all _ _
  let φ₂ := Algebra.TensorProduct.lift (counitAlgHom (R := R)) (counitAlgHom (R := R))
    fun _ _ ↦ Commute.all _ _
  let φ₃ := Algebra.TensorProduct.lift (signChar (R := R)) (signChar (R := R))
    fun _ _ ↦ Commute.all _ _
  have hp41 (z : SweedlerFour R ⊗[R] SweedlerFour R) :
      evalQuad (Algebra.TensorProduct.map (Algebra.TensorProduct.includeLeft :
          SweedlerFour R →ₐ[R] _) (Algebra.TensorProduct.includeRight :
          SweedlerFour R →ₐ[R] _) (Algebra.TensorProduct.comm R _ _ z)) = φ₃ z := by
    rw [evalQuad_map _ _ (signChar (R := R)) (signChar (R := R)) (fun a b ↦ by simp [evalQuad])]
    induction z using _root_.TensorProduct.inductionOn with
    | tmul a b => simp [φ₃, mul_comm]
    | add x y hx hy => rw [map_add, map_add, hx, hy, map_add]
  have hp42 (z : SweedlerFour R ⊗[R] SweedlerFour R) :
      evalQuad (Algebra.TensorProduct.map (Algebra.TensorProduct.includeRight :
          SweedlerFour R →ₐ[R] _) (Algebra.TensorProduct.includeRight :
          SweedlerFour R →ₐ[R] _) (Algebra.TensorProduct.comm R _ _ z)) = φ₁ z := by
    rw [evalQuad_map _ _ (counitAlgHom (R := R)) (signChar (R := R))
      (fun a b ↦ by simp [evalQuad])]
    induction z using _root_.TensorProduct.inductionOn with
    | tmul a b => simp [φ₁, mul_comm]
    | add x y hx hy => rw [map_add, map_add, hx, hy, map_add]
  have hp13 (z : SweedlerFour R ⊗[R] SweedlerFour R) :
      evalQuad (Algebra.TensorProduct.map (Algebra.TensorProduct.includeLeft :
          SweedlerFour R →ₐ[R] _) (Algebra.TensorProduct.includeLeft :
          SweedlerFour R →ₐ[R] _) z) = φ₁ z :=
    evalQuad_map _ _ _ _ (fun a b ↦ by simp [evalQuad]) z
  have hp23 (z : SweedlerFour R ⊗[R] SweedlerFour R) :
      evalQuad (Algebra.TensorProduct.map (Algebra.TensorProduct.includeRight :
          SweedlerFour R →ₐ[R] _) (Algebra.TensorProduct.includeLeft :
          SweedlerFour R →ₐ[R] _) z) = φ₂ z :=
    evalQuad_map _ _ _ _ (fun a b ↦ by simp [evalQuad]) z
  rw [← Algebra.OrientedQuantum.rElem_def, Algebra.OrientedQuantum.radfordTensor_rElem_eq,
    UniversalRMatrix.toOrientedQuantum_rElem, UniversalRMatrix.toOrientedQuantum_invElem,
    Algebra.OrientedQuantum.algHom_map_mul (evalQuad (R := R)),
    Algebra.OrientedQuantum.algHom_map_mul (evalQuad (R := R)),
    Algebra.OrientedQuantum.algHom_map_mul (evalQuad (R := R)), hp41, hp42, hp13, hp23]
  have hss := (radfordRMatrix_lift_eq μ signChar signChar (by simp [signChar])
    (by simp [signChar]) (by simp [signChar]) (by simp [signChar])).2
  have hsc := (radfordRMatrix_lift_eq μ signChar counitAlgHom (by simp [signChar]) (by simp)
    (by simp [signChar]) (by simp)).2
  have hsc' := (radfordRMatrix_lift_eq μ signChar counitAlgHom (by simp [signChar]) (by simp)
    (by simp [signChar]) (by simp)).1
  have hcc := (radfordRMatrix_lift_eq μ counitAlgHom counitAlgHom (by simp) (by simp) (by simp)
    (by simp)).1
  change φ₃ _ * φ₁ _ * φ₁ _ * φ₂ _ = -1
  rw [hss, hsc, hsc', hcc]
  have hsg : signChar (g : SweedlerFour R) = -1 := by simp [signChar]
  simp only [hsg, counitAlgHom_g]
  have htwo : (⅟(2 : R) * (1 + 1 + -1 - -1 * 1) : R) = 1 := by
    calc ⅟(2 : R) * (1 + 1 + -1 - -1 * 1) = ⅟(2 : R) * 2 := by ring
      _ = 1 := invOf_mul_self 2
  have hneg : (⅟(2 : R) * (1 + -1 + -1 - -1 * -1) : R) = -1 := by
    calc ⅟(2 : R) * (1 + -1 + -1 - -1 * -1) = -(⅟(2 : R) * 2) := by ring
      _ = -1 := by rw [invOf_mul_self]
  have hccv : (⅟(2 : R) * (1 + 1 + 1 - 1 * 1) : R) = 1 := by
    calc ⅟(2 : R) * (1 + 1 + 1 - 1 * 1) = ⅟(2 : R) * 2 := by ring
      _ = 1 := invOf_mul_self 2
  rw [hneg, htwo, hccv, mul_one, mul_one, mul_one]

private lemma evalQuad_tensorProduct_radfordRMatrix {R : Type*} [CommRing R] [Invertible (2 : R)]
    (μ : R) :
    evalQuad (((UniversalRMatrix.toOrientedQuantum (radfordRMatrix μ)).tensorProduct
      (UniversalRMatrix.toOrientedQuantum (radfordRMatrix μ))).rUnit :
      (SweedlerFour R ⊗[R] SweedlerFour R) ⊗[R] (SweedlerFour R ⊗[R] SweedlerFour R)) = 1 := by
  rw [← Algebra.OrientedQuantum.rElem_def, Algebra.OrientedQuantum.tensorProduct_rElem,
    UniversalRMatrix.toOrientedQuantum_rElem]
  have hcomp : ∀ z w : SweedlerFour R ⊗[R] SweedlerFour R,
      evalQuad (Algebra.TensorProduct.tensorTensorTensorComm R R R R _ _ _ _ (z ⊗ₜ[R] w)) =
        (Algebra.TensorProduct.lift (signChar (R := R)) (counitAlgHom (R := R))
          fun _ _ ↦ Commute.all _ _) z *
        (Algebra.TensorProduct.lift (counitAlgHom (R := R)) (signChar (R := R))
          fun _ _ ↦ Commute.all _ _) w := by
    intro z w
    induction z using _root_.TensorProduct.inductionOn with
    | tmul a b => induction w using _root_.TensorProduct.inductionOn with
      | tmul c d => simp [evalQuad]; ring
      | add x y hx hy =>
        rw [_root_.TensorProduct.tmul_add, map_add,
          Algebra.OrientedQuantum.algHom_map_add (evalQuad (R := R)), hx, hy, map_add, mul_add]
    | add x y hx hy =>
      rw [_root_.TensorProduct.add_tmul, map_add,
        Algebra.OrientedQuantum.algHom_map_add (evalQuad (R := R)), hx, hy, map_add, add_mul]
  rw [hcomp]
  have h1 := (radfordRMatrix_lift_eq μ signChar counitAlgHom (by simp [signChar]) (by simp)
    (by simp [signChar]) (by simp)).1
  have h2 := (radfordRMatrix_lift_eq μ counitAlgHom signChar (by simp) (by simp [signChar])
    (by simp) (by simp [signChar])).1
  rw [h1, h2]
  have hsg : signChar (g : SweedlerFour R) = -1 := by simp [signChar]
  simp only [hsg, counitAlgHom_g]
  have htwo1 : (⅟(2 : R) * (1 + 1 + -1 - -1 * 1) : R) = 1 := by
    calc ⅟(2 : R) * (1 + 1 + -1 - -1 * 1) = ⅟(2 : R) * 2 := by ring
      _ = 1 := invOf_mul_self 2
  have htwo2 : (⅟(2 : R) * (1 + -1 + 1 - 1 * -1) : R) = 1 := by
    calc ⅟(2 : R) * (1 + -1 + 1 - 1 * -1) = ⅟(2 : R) * 2 := by ring
      _ = 1 := invOf_mul_self 2
  rw [htwo1, htwo2, mul_one]

private lemma neg_one_ne_one_of_invertible_two {R : Type*} [CommRing R] [Invertible (2 : R)]
    [Nontrivial R] : (-1 : R) ≠ 1 := by
  intro h
  have h2 : (2 : R) = 0 := by
    calc (2 : R) = 1 + 1 := one_add_one_eq_two.symm
      _ = -1 + 1 := by rw [h]
      _ = 0 := neg_add_cancel 1
  exact one_ne_zero (((mul_invOf_self (2 : R)).symm.trans (congrArg (· * ⅟(2 : R)) h2)).trans
    (zero_mul _))

/-- Over any nontrivial commutative ring `R` with `2 ∈ Rˣ`, the Radford tensor `rUnit` induced by
`radfordRMatrix μ` is nontrivial (`rUnit ≠ 1`). -/
theorem radfordTensor_radfordRMatrix_rUnit_ne_one {R : Type*} [CommRing R]
    [Invertible (2 : R)] [Nontrivial R] (μ : R) :
    (UniversalRMatrix.toOrientedQuantum (radfordRMatrix μ)).radfordTensor.rUnit ≠ 1 := by
  intro heq
  have h := congrArg (fun u : ((SweedlerFour R ⊗[R] SweedlerFour R) ⊗[R]
      (SweedlerFour R ⊗[R] SweedlerFour R))ˣ ↦ evalQuad (R := R) u.val) heq
  rw [evalQuad_radfordTensor_radfordRMatrix, Units.val_one,
    Algebra.OrientedQuantum.algHom_map_one (evalQuad (R := R))] at h
  exact neg_one_ne_one_of_invertible_two h

/-- Over any nontrivial commutative ring `R` with `2 ∈ Rˣ`, the automorphism `autU` of
`(radfordRMatrix μ).toOrientedQuantum.radfordTensor` is nontrivial (`autU ≠ AlgEquiv.refl`). -/
theorem radfordTensor_radfordRMatrix_autU_ne_refl {R : Type*} [CommRing R]
    [Invertible (2 : R)] [Nontrivial R] (μ : R) :
    (UniversalRMatrix.toOrientedQuantum (radfordRMatrix μ)).radfordTensor.autU ≠
      AlgEquiv.refl := by
  intro heq
  have hx := congrArg (fun e : SweedlerFour R ⊗[R] SweedlerFour R ≃ₐ[R] _ ↦
    e.symm ((x : SweedlerFour R) ⊗ₜ[R] 1)) heq
  rw [Algebra.OrientedQuantum.radfordTensor_autU, ← Algebra.TensorProduct.congr_symm,
    Algebra.TensorProduct.congr_apply, Algebra.TensorProduct.map_tmul, AlgEquiv.coe_toAlgHom,
    AlgEquiv.refl_symm, AlgEquiv.coe_refl, id_eq,
    UniversalRMatrix.toOrientedQuantum_autU, HopfAlgebra.invAntipodeSqAlgEquiv_symm_apply,
    antipode_sq_x, map_one] at hx
  let ψ : SweedlerFour R ⊗[R] SweedlerFour R →ₗ[R] R :=
    (_root_.TensorProduct.lid R R).toLinearMap ∘ₗ _root_.TensorProduct.map cxHom c1Hom
  have hψ := congrArg ψ hx
  simp only [ψ, LinearMap.comp_apply, _root_.TensorProduct.map_tmul, LinearEquiv.coe_coe,
    _root_.TensorProduct.lid_tmul, map_neg, cxHom_apply, c1Hom_apply, x_cx, one_c1, smul_eq_mul,
    mul_one] at hψ
  exact neg_one_ne_one_of_invertible_two hψ

/-- Over any nontrivial commutative ring `R` with `2 ∈ Rˣ`, Radford's tensor construction
`radfordTensor` on `(radfordRMatrix μ).toOrientedQuantum` is distinct from the direct tensor
product `tensorProduct`. -/
theorem radfordTensor_radfordRMatrix_ne_tensorProduct {R : Type*} [CommRing R]
    [Invertible (2 : R)] [Nontrivial R] (μ : R) :
    (UniversalRMatrix.toOrientedQuantum (radfordRMatrix μ)).radfordTensor ≠
      (UniversalRMatrix.toOrientedQuantum (radfordRMatrix μ)).tensorProduct
        (UniversalRMatrix.toOrientedQuantum (radfordRMatrix μ)) := by
  intro heq
  have h := congrArg (fun 𝒪 : Algebra.OrientedQuantum R (SweedlerFour R ⊗[R] SweedlerFour R) ↦
    evalQuad (R := R) 𝒪.rUnit.val) heq
  rw [evalQuad_radfordTensor_radfordRMatrix, evalQuad_tensorProduct_radfordRMatrix] at h
  exact neg_one_ne_one_of_invertible_two h

/-- Concrete non-degenerate witness on `SweedlerFour ℚ`: there exists an oriented quantum algebra
`𝒪` over `ℚ` whose Radford tensor `𝒪.radfordTensor` has `rUnit ≠ 1`, `autU ≠ AlgEquiv.refl`, and
differs from `𝒪.tensorProduct 𝒪`. -/
theorem exists_radfordTensor_orientedQuantum_sweedlerFour :
    ∃ 𝒪 : Algebra.OrientedQuantum ℚ (SweedlerFour ℚ),
      𝒪.radfordTensor.rUnit ≠ 1 ∧ 𝒪.radfordTensor.autU ≠ AlgEquiv.refl ∧
      𝒪.radfordTensor ≠ 𝒪.tensorProduct 𝒪 := by
  let _ : Invertible (2 : ℚ) := invertibleOfNonzero (by norm_num)
  exact ⟨UniversalRMatrix.toOrientedQuantum (radfordRMatrix (1 : ℚ)),
    radfordTensor_radfordRMatrix_rUnit_ne_one 1,
    radfordTensor_radfordRMatrix_autU_ne_refl 1,
    radfordTensor_radfordRMatrix_ne_tensorProduct 1⟩

end Witnesses

end HopfAlgebra.SweedlerFour
