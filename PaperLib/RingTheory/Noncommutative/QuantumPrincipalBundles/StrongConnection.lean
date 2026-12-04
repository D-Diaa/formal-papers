module

public import PaperLib.RingTheory.Noncommutative.QuantumPrincipalBundles.Adjoint
public import PaperLib.RingTheory.Noncommutative.QuantumPrincipalBundles.Canonical

/-!
# Miyashita-Ulbrich Intertwining, Strong Connections, and Maurer-Cartan Connections

For a right `H`-comodule algebra `A` over an `R`-Hopf algebra `H` (without any commutativity or
flatness assumption on `A` or `H`), this module establishes the Miyashita-Ulbrich diagonal
intertwining property of `totalCanonicalMap`, develops the theory of strong connections for Hopf
algebras with bijective antipode, proves that every strong connection induces a left `A`-linear
section of `totalCanonicalMap` (hence `HasSurjectiveCanonicalMap R H A`), lifts `translationMap`
over balanced Hopf-Galois extensions, intertwines the right adjoint coaction of `H` with the
diagonal coaction on `A ⊗[R] A`, constructs the Maurer-Cartan strong connection on the regular
Hopf bundle `H`, and proves functorial pushforward of strong connections along equivariant
`R`-algebra homomorphisms.

## Main declarations

- `TauCeti.ComoduleAlgebra.tensorCoact_rightAdjoint_comp_totalCanonicalMap`,
  `TauCeti.ComoduleAlgebra.tensorCoact_rightAdjoint_totalCanonicalMap`,
  `TauCeti.ComoduleAlgebra.totalCanonicalDiagonalHom`: Miyashita-Ulbrich intertwining of the
  diagonal right `H`-coaction on `A ⊗[R] A` with the diagonal right `H`-coaction of `(A, ρ)` and
  `(H, rightAdjoint R H)` on `A ⊗[R] H`.
- `TauCeti.ComoduleAlgebra.IsStrongConnection`,
  `TauCeti.ComoduleAlgebra.StrongConnection`: predicate and bundled structure for strong
  connections `ℓ : H →ₗ[R] A ⊗[R] A` on a right `H`-comodule algebra `A` when `HopfAlgebra.antipode`
  is bijective.
- `TauCeti.ComoduleAlgebra.totalCanonicalMap_strongConnection`,
  `TauCeti.ComoduleAlgebra.StrongConnection.canonicalSection`,
  `TauCeti.ComoduleAlgebra.StrongConnection.hasSurjectiveCanonicalMap`,
  `TauCeti.ComoduleAlgebra.mk_strongConnection_eq_translationMap`: canonical-map evaluation
  `totalCanonicalMap R H A (ℓ h) = 1 ⊗ₜ[R] h`, left `A`-linear section splitting
  `totalCanonicalMap R H A`, surjectivity of the total canonical map, and quotient agreement with
  `translationMap R H A` on balanced Hopf-Galois extensions.
- `TauCeti.ComoduleAlgebra.StrongConnection.tensorCoact_apply`,
  `TauCeti.ComoduleAlgebra.StrongConnection.toRightAdjointHom`,
  `TauCeti.ComoduleAlgebra.StrongConnection.mul_apply_eq_zero_of_mem_augmentationSubmodule`:
  right-adjoint colinearity `tensorCoact (ℓ h) = (ℓ ⊗ id) (rightAdjointCoact R H h)` and vanishing
  under `LinearMap.mul'` on `Comodule.augmentationSubmodule R H`.
- `TauCeti.ComoduleAlgebra.maurerCartanMap`,
  `TauCeti.ComoduleAlgebra.isStrongConnection_maurerCartanMap`,
  `TauCeti.ComoduleAlgebra.maurerCartanStrongConnection`: the Maurer-Cartan map `(S ⊗ id) ∘ Δ` and
  its strong-connection structure on the regular Hopf bundle `H`.
- `TauCeti.ComoduleAlgebra.contragredientLeftCoact_algHom`,
  `TauCeti.ComoduleAlgebra.isStrongConnection_comp_map_algHom`,
  `TauCeti.ComoduleAlgebra.StrongConnection.mapAlgHom`: equivariant pushforward of strong
  connections along `H`-colinear `R`-algebra homomorphisms.
- `TauCeti.ComoduleAlgebra.nonempty_strongConnection_addMonoidAlgebra_int_witness`,
  `TauCeti.ComoduleAlgebra.isEmpty_strongConnection_trivial_int_addMonoidAlgebra`: positive and
  negative non-vacuity witnesses on `AddMonoidAlgebra ℤ ℤ`.
-/

public section

open scoped TensorProduct

namespace TauCeti.ComoduleAlgebra

/-! ### Miyashita-Ulbrich diagonal intertwining -/

section MiyashitaUlbrichHopfHelpers

variable {R H : Type*} [CommSemiring R] [Semiring H] [HopfAlgebra R H]

private noncomputable def mulRightSnd : H ⊗[R] (H ⊗[R] H) →ₗ[R] H ⊗[R] H :=
  (LinearMap.mul' R H).lTensor H ∘ₗ (TensorProduct.assoc R H H H).toLinearMap ∘ₗ
    (TensorProduct.comm R H H).toLinearMap.rTensor H ∘ₗ
    (TensorProduct.assoc R H H H).symm.toLinearMap

private lemma mulRightSnd_tmul (h₁ u v : H) :
    mulRightSnd (R := R) (h₁ ⊗ₜ[R] (u ⊗ₜ[R] v)) = u ⊗ₜ[R] (h₁ * v) := by simp [mulRightSnd]

private noncomputable def adjointFromThree : H ⊗[R] (H ⊗[R] H) →ₗ[R] H ⊗[R] H :=
  (LinearMap.mul' R H).lTensor H ∘ₗ (TensorProduct.assoc R H H H).toLinearMap ∘ₗ
    ((HopfAlgebra.antipode R).lTensor H ∘ₗ
      (TensorProduct.comm R H H).toLinearMap).rTensor H ∘ₗ
    (TensorProduct.assoc R H H H).symm.toLinearMap

private lemma adjointFromThree_tmul (x u v : H) :
    adjointFromThree (R := R) (x ⊗ₜ[R] (u ⊗ₜ[R] v)) =
      u ⊗ₜ[R] (HopfAlgebra.antipode R x * v) := by simp [adjointFromThree]

private lemma rightAdjointCoact_eq_adjointFromThree (h : H) :
    Comodule.rightAdjointCoact R H h =
      adjointFromThree
        ((Coalgebra.comul (R := R) (A := H)).lTensor H (Coalgebra.comul (R := R) h)) := by
  rw [Comodule.rightAdjointCoact_apply, Comodule.leftRegularCoact_apply]
  have hinner :
      (LinearMap.mul' R H ∘ₗ (TensorProduct.comm R H H).toLinearMap).lTensor H ∘ₗ
          (TensorProduct.assoc R H H H).toLinearMap ∘ₗ
          (Coalgebra.comul (R := R)).rTensor H ∘ₗ (HopfAlgebra.antipode R).lTensor H ∘ₗ
          (TensorProduct.comm R H H).toLinearMap =
        adjointFromThree ∘ₗ (Coalgebra.comul (R := R) (A := H)).lTensor H :=
    TensorProduct.ext' fun x y ↦ by
      simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, TensorProduct.comm_tmul,
        LinearMap.lTensor_tmul, LinearMap.rTensor_tmul]
      induction Coalgebra.comul (R := R) y using TensorProduct.inductionOn with
      | tmul u v => simp [adjointFromThree_tmul]
      | add p q hp hq =>
        simp only [map_add, TensorProduct.add_tmul, TensorProduct.tmul_add] at hp hq ⊢; rw [hp, hq]
  exact LinearMap.congr_fun hinner (Coalgebra.comul (R := R) h)

private lemma mulRightSnd_lTensor_rightAdjointCoact_comul (k : H) :
    mulRightSnd ((Comodule.rightAdjointCoact R H).lTensor H (Coalgebra.comul (R := R) k)) =
      Coalgebra.comul (R := R) k := by
  let cancelLeft : H ⊗[R] H →ₗ[R] H := LinearMap.mul' R H ∘ₗ (HopfAlgebra.antipode R).lTensor H
  have hadj : Comodule.rightAdjointCoact R H =
      adjointFromThree ∘ₗ (Coalgebra.comul (R := R) (A := H)).lTensor H ∘ₗ
        Coalgebra.comul (R := R) := LinearMap.ext rightAdjointCoact_eq_adjointFromThree
  have hassocMul : mulRightSnd ∘ₗ adjointFromThree.lTensor H =
      mulRightSnd ∘ₗ cancelLeft.rTensor (H ⊗[R] H) ∘ₗ
        (TensorProduct.assoc R H H (H ⊗[R] H)).symm.toLinearMap := by
    ext h₁ x u v; simp [adjointFromThree_tmul, mulRightSnd_tmul, cancelLeft, mul_assoc]
  have hreassoc :
      (TensorProduct.assoc R H H (H ⊗[R] H)).symm.toLinearMap ∘ₗ
          ((Coalgebra.comul (R := R) (A := H)).lTensor H).lTensor H ∘ₗ
          (TensorProduct.assoc R H H H).toLinearMap =
        (Coalgebra.comul (R := R) (A := H)).lTensor (H ⊗[R] H) := by ext p₁ p₂ c; simp
  have hfour :
      (TensorProduct.assoc R H H (H ⊗[R] H)).symm
          ((((Coalgebra.comul (R := R) (A := H)).lTensor H) ∘ₗ
              Coalgebra.comul (R := R)).lTensor H (Coalgebra.comul (R := R) k)) =
        TensorProduct.map (Coalgebra.comul (R := R)) (Coalgebra.comul (R := R))
          (Coalgebra.comul (R := R) k) := by
    have hmap : (Coalgebra.comul (R := R) (A := H)).lTensor (H ⊗[R] H) ∘ₗ
        (Coalgebra.comul (R := R)).rTensor H =
        TensorProduct.map (Coalgebra.comul (R := R)) (Coalgebra.comul (R := R)) := by ext a b; simp
    rw [LinearMap.lTensor_comp_apply, ← Coalgebra.coassoc_apply]
    exact LinearMap.congr_fun
      (by simpa only [LinearMap.comp_assoc] using
        congrArg (· ∘ₗ (Coalgebra.comul (R := R) (A := H)).rTensor H) hreassoc |>.trans hmap)
      (Coalgebra.comul (R := R) k)
  have hsmul (r : R) (q : H ⊗[R] H) : mulRightSnd (algebraMap R H r ⊗ₜ[R] q) = r • q :=
    LinearMap.congr_fun
      (show mulRightSnd ∘ₗ TensorProduct.mk R H (H ⊗[R] H) (algebraMap R H r) =
          r • LinearMap.id from TensorProduct.ext' fun u v ↦ by
        rw [LinearMap.comp_apply, TensorProduct.mk_apply, mulRightSnd_tmul, ← Algebra.smul_def,
          TensorProduct.tmul_smul, LinearMap.smul_apply, LinearMap.id_apply]) q
  have hcancel : mulRightSnd ∘ₗ cancelLeft.rTensor (H ⊗[R] H) ∘ₗ
      TensorProduct.map (Coalgebra.comul (R := R)) (Coalgebra.comul (R := R)) =
      Coalgebra.comul (R := R) ∘ₗ (TensorProduct.lid R H).toLinearMap ∘ₗ
        (Coalgebra.counit (R := R)).rTensor H := by
    ext a b
    have ha : cancelLeft (Coalgebra.comul (R := R) a) =
        algebraMap R H (Coalgebra.counit (R := R) a) :=
      HopfAlgebra.mul_antipode_lTensor_comul_apply a
    simp [ha, hsmul]
  have hstep := LinearMap.congr_fun hassocMul
    ((((Coalgebra.comul (R := R) (A := H)).lTensor H) ∘ₗ
        Coalgebra.comul (R := R)).lTensor H (Coalgebra.comul (R := R) k))
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe] at hstep
  rw [hadj, LinearMap.lTensor_comp_apply, hstep, hfour]
  simpa only [LinearMap.comp_apply, LinearEquiv.coe_coe,
    Coalgebra.rTensor_counit_comul, TensorProduct.lid_tmul, one_smul] using
    LinearMap.congr_fun hcancel (Coalgebra.comul (R := R) k)

end MiyashitaUlbrichHopfHelpers

section MiyashitaUlbrichCombineHelper

variable {R H A : Type*} [CommSemiring R] [Semiring H] [Algebra R H] [Semiring A] [Algebra R A]

private noncomputable def combineLeft (a₀ : A) (a₁ : H) :
    A ⊗[R] (H ⊗[R] H) →ₗ[R] (A ⊗[R] H) ⊗[R] H :=
  TensorProduct.map ((LinearMap.mulLeft R a₀).rTensor H) (LinearMap.mulLeft R a₁) ∘ₗ
    (TensorProduct.assoc R A H H).symm.toLinearMap

private lemma combineLeft_tmul (a₀ x₀ : A) (a₁ u w : H) :
    combineLeft a₀ a₁ (x₀ ⊗ₜ[R] (u ⊗ₜ[R] w)) = ((a₀ * x₀) ⊗ₜ[R] u) ⊗ₜ[R] (a₁ * w) := by
  simp [combineLeft]

end MiyashitaUlbrichCombineHelper

section MiyashitaUlbrich

variable (R H A : Type*) [CommSemiring R] [Semiring H] [HopfAlgebra R H]
  [Semiring A] [Algebra R A] [ComoduleAlgebra R H A]

/-- **Miyashita-Ulbrich diagonal intertwining** (linear-map form): `totalCanonicalMap R H A`
intertwines the diagonal right `H`-coaction `Comodule.tensorCoact` on `A ⊗[R] A` with the
diagonal right `H`-coaction of `(A, Comodule.coact)` and `(H, Comodule.rightAdjoint R H)` on
`A ⊗[R] H`. -/
theorem tensorCoact_rightAdjoint_comp_totalCanonicalMap :
    (let : Comodule R H H := Comodule.rightAdjoint R H;
      Comodule.tensorCoact (R := R) (C := H) (M := A) (N := H)) ∘ₗ
        (totalCanonicalMap R H A).restrictScalars R =
      TensorProduct.map ((totalCanonicalMap R H A).restrictScalars R)
          (LinearMap.id : H →ₗ[R] H) ∘ₗ
        Comodule.tensorCoact (R := R) (C := H) (M := A) (N := A) := by
  let : Comodule R H H := Comodule.rightAdjoint R H
  refine TensorProduct.ext' fun a b ↦ ?_
  simp only [LinearMap.comp_apply, LinearMap.restrictScalars_apply, totalCanonicalMap_tmul,
    Comodule.tensorCoact_tmul]
  let lhsFor (p : A ⊗[R] H) : A ⊗[R] H →ₗ[R] (A ⊗[R] H) ⊗[R] H :=
    Comodule.tensorCombine (R := R) (C := H) (M := A) (N := H) ∘ₗ
      TensorProduct.map (LinearMap.mulLeft R p ∘ₗ Comodule.coact (R := R) (C := H) (M := A))
        (Comodule.rightAdjointCoact R H)
  have hlhs : Comodule.tensorCoact (R := R) (C := H) (M := A) (N := H) ∘ₗ
      LinearMap.mulLeft R (a ⊗ₜ[R] (1 : H)) = lhsFor (Comodule.coact (R := R) (C := H) a) := by
    ext x k
    simp [lhsFor, Algebra.TensorProduct.tmul_mul_tmul, one_mul, Comodule.tensorCoact_tmul,
      Comodule.rightAdjoint_coact]
  rw [← LinearMap.mulLeft_apply R (a ⊗ₜ[R] (1 : H)), ← LinearMap.comp_apply, hlhs]
  suffices hgen : ∀ p : A ⊗[R] H, lhsFor p (Comodule.coact (R := R) (C := H) b) =
      TensorProduct.map ((totalCanonicalMap R H A).restrictScalars R) (LinearMap.id : H →ₗ[R] H)
        (Comodule.tensorCombine (R := R) (C := H) (M := A) (N := A)
          (p ⊗ₜ[R] Comodule.coact (R := R) (C := H) b)) from
    hgen (Comodule.coact (R := R) (C := H) a)
  intro p
  induction p using TensorProduct.inductionOn with
  | tmul a₀ a₁ =>
    have hstep1 : lhsFor (a₀ ⊗ₜ[R] a₁) = combineLeft a₀ a₁ ∘ₗ
        (mulRightSnd ∘ₗ (Comodule.rightAdjointCoact R H).lTensor H).lTensor A ∘ₗ
        (TensorProduct.assoc R A H H).toLinearMap ∘ₗ
        (Comodule.coact (R := R) (C := H)).rTensor H :=
      TensorProduct.ext' fun x k ↦ by
        simp only [lhsFor, LinearMap.comp_apply, TensorProduct.map_tmul, LinearMap.mulLeft_apply,
          LinearMap.rTensor_tmul, LinearEquiv.coe_coe]
        induction Comodule.coact (R := R) (C := H) x using TensorProduct.inductionOn with
        | tmul x₀ h₁ =>
          simp only [Algebra.TensorProduct.tmul_mul_tmul, TensorProduct.assoc_tmul,
            LinearMap.lTensor_tmul, LinearMap.comp_apply]
          induction Comodule.rightAdjointCoact R H k using TensorProduct.inductionOn with
          | tmul u v => simp [mulRightSnd_tmul, combineLeft_tmul, mul_assoc]
          | add r s hr hs => simp only [TensorProduct.tmul_add, map_add] at hr hs ⊢; rw [hr, hs]
        | add r s hr hs =>
          simp only [mul_add, TensorProduct.add_tmul, map_add] at hr hs ⊢; rw [hr, hs]
    have hstep2 : combineLeft a₀ a₁ ∘ₗ (TensorProduct.assoc R A H H).toLinearMap ∘ₗ
          (Comodule.coact (R := R) (C := H)).rTensor H =
        TensorProduct.map ((totalCanonicalMap R H A).restrictScalars R)
            (LinearMap.id : H →ₗ[R] H) ∘ₗ
          Comodule.tensorCombine (R := R) (C := H) (M := A) (N := A) ∘ₗ
          TensorProduct.mk R (A ⊗[R] H) (A ⊗[R] H) (a₀ ⊗ₜ[R] a₁) :=
      TensorProduct.ext' fun x k ↦ by
        simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearMap.rTensor_tmul,
          TensorProduct.mk_apply, Comodule.tensorCombine_tmul_tmul, TensorProduct.map_tmul,
          LinearMap.restrictScalars_apply, LinearMap.id_apply, totalCanonicalMap_tmul]
        induction Comodule.coact (R := R) (C := H) x using TensorProduct.inductionOn with
        | tmul x₀ u => simp [combineLeft_tmul]
        | add r s hr hs =>
          simp only [TensorProduct.add_tmul, map_add, mul_add] at hr hs ⊢; rw [hr, hs]
    have hcancel : (mulRightSnd ∘ₗ (Comodule.rightAdjointCoact R H).lTensor H) ∘ₗ
        Coalgebra.comul (R := R) (A := H) = Coalgebra.comul (R := R) (A := H) :=
      LinearMap.ext mulRightSnd_lTensor_rightAdjointCoact_comul
    have h1 := LinearMap.congr_fun hstep1 (Comodule.coact (R := R) (C := H) b)
    have h2 := LinearMap.congr_fun hstep2 (Comodule.coact (R := R) (C := H) b)
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, TensorProduct.mk_apply] at h1 h2
    rw [h1, Comodule.coassoc_apply, ← LinearMap.lTensor_comp_apply, hcancel,
      ← Comodule.coassoc_apply, h2]
  | add u v hu hv =>
    have hadd : lhsFor (u + v) = lhsFor u + lhsFor v := by
      ext x k; simp [lhsFor, add_mul, TensorProduct.add_tmul]
    rw [LinearMap.congr_fun hadd _, LinearMap.add_apply, hu, hv, TensorProduct.add_tmul, map_add,
      map_add]

variable {R H A} in
/-- **Miyashita-Ulbrich diagonal intertwining** (pointwise form): applying the diagonal right
`H`-coaction of `(A, Comodule.coact)` and `(H, Comodule.rightAdjoint R H)` to
`totalCanonicalMap R H A z` agrees with applying `totalCanonicalMap R H A` to the first two legs of
`Comodule.tensorCoact z`. -/
theorem tensorCoact_rightAdjoint_totalCanonicalMap (z : A ⊗[R] A) :
    (let : Comodule R H H := Comodule.rightAdjoint R H;
      Comodule.tensorCoact (R := R) (C := H) (M := A) (N := H) (totalCanonicalMap R H A z)) =
      TensorProduct.map ((totalCanonicalMap R H A).restrictScalars R) (LinearMap.id : H →ₗ[R] H)
        (Comodule.tensorCoact (R := R) (C := H) (M := A) (N := A) z) :=
  LinearMap.congr_fun (tensorCoact_rightAdjoint_comp_totalCanonicalMap R H A) z

/-- `totalCanonicalMap R H A` bundled as a morphism of right `H`-comodules from `(A ⊗[R] A)` with
the diagonal coaction `Comodule.tensor R H A A` to `(A ⊗[R] H)` with the diagonal coaction of `A`
and `Comodule.rightAdjoint R H`. -/
noncomputable def totalCanonicalDiagonalHom :
    let : Comodule R H (A ⊗[R] A) := Comodule.tensor R H A A
    let : Comodule R H H := Comodule.rightAdjoint R H
    let : Comodule R H (A ⊗[R] H) := Comodule.tensor R H A H
    Comodule.Hom R H (A ⊗[R] A) (A ⊗[R] H) :=
  let : Comodule R H (A ⊗[R] A) := Comodule.tensor R H A A
  let : Comodule R H H := Comodule.rightAdjoint R H
  let : Comodule R H (A ⊗[R] H) := Comodule.tensor R H A H
  { toLinearMap := (totalCanonicalMap R H A).restrictScalars R
    map_coact := (tensorCoact_rightAdjoint_comp_totalCanonicalMap R H A).symm }

/-- Definitional underlying `R`-linear map of `totalCanonicalDiagonalHom`. -/
theorem totalCanonicalDiagonalHom_def :
    (let : Comodule R H (A ⊗[R] A) := Comodule.tensor R H A A;
      let : Comodule R H H := Comodule.rightAdjoint R H;
      let : Comodule R H (A ⊗[R] H) := Comodule.tensor R H A H;
      (totalCanonicalDiagonalHom R H A).toLinearMap) =
      (totalCanonicalMap R H A).restrictScalars R := (rfl)

variable {R H A} in
/-- Pointwise evaluation of `totalCanonicalDiagonalHom R H A` agrees with
`totalCanonicalMap R H A`. -/
@[simp, grind =]
theorem totalCanonicalDiagonalHom_apply (z : A ⊗[R] A) :
    (let : Comodule R H (A ⊗[R] A) := Comodule.tensor R H A A;
      let : Comodule R H H := Comodule.rightAdjoint R H;
      let : Comodule R H (A ⊗[R] H) := Comodule.tensor R H A H;
      totalCanonicalDiagonalHom R H A z) = totalCanonicalMap R H A z := (rfl)

end MiyashitaUlbrich

/-! ### Strong connections and canonical sections -/

section CombineLeftRightHelper

variable {R H A : Type*} [CommSemiring R] [Semiring H] [HopfAlgebra R H]
  [AddCommMonoid A] [Module R A]

private noncomputable def combineLeftRight :
    ((H ⊗[R] A) ⊗[R] A) ⊗[R] H →ₗ[R] (A ⊗[R] A) ⊗[R] H :=
  Comodule.tensorCombine (R := R) (C := H) (M := A) (N := A) ∘ₗ
    ((TensorProduct.comm R H A).toLinearMap ∘ₗ
      (HopfAlgebra.antipode R).rTensor A).rTensor (A ⊗[R] H) ∘ₗ
    (TensorProduct.assoc R (H ⊗[R] A) A H).toLinearMap

private lemma combineLeftRight_tmul (k : H) (x y : A) (m : H) :
    combineLeftRight (((k ⊗ₜ[R] x) ⊗ₜ[R] y) ⊗ₜ[R] m) =
      (x ⊗ₜ[R] y) ⊗ₜ[R] (HopfAlgebra.antipode R k * m) := by simp [combineLeftRight]

end CombineLeftRightHelper

section StrongConnectionSemiring

variable (R H A : Type*) [CommSemiring R] [Semiring H] [HopfAlgebra R H]
  [Semiring A] [Algebra R A] [ComoduleAlgebra R H A]

/-- Predicate asserting that an `R`-linear map `ℓ : H →ₗ[R] A ⊗[R] A` is a **strong connection**
on a right `H`-comodule algebra `A` over an `R`-Hopf algebra `H` with bijective antipode `hS`:
`ℓ(1) = 1 ⊗ₜ 1`, `μ_A(ℓ(h)) = ε(h) 1_A`, right `H`-colinearity on the right factor of `A ⊗[R] A`,
and contragredient left `H`-colinearity on the left factor of `A ⊗[R] A`. -/
def IsStrongConnection
    (hS : Function.Bijective (HopfAlgebra.antipode R : H →ₗ[R] H))
    (ℓ : H →ₗ[R] A ⊗[R] A) : Prop :=
  ℓ 1 = 1 ⊗ₜ[R] 1 ∧
    (∀ h : H, LinearMap.mul' R A (ℓ h) = algebraMap R A (Coalgebra.counit (R := R) h)) ∧
    (∀ h : H,
      (TensorProduct.assoc R A A H).symm ((Comodule.coact (R := R) (C := H)).lTensor A (ℓ h)) =
        ℓ.rTensor H (Coalgebra.comul (R := R) h)) ∧
    (∀ h : H,
      (Comodule.contragredientLeftCoact hS).rTensor A (ℓ h) =
        (TensorProduct.assoc R H A A).symm (ℓ.lTensor H (Coalgebra.comul (R := R) h)))

variable {R H A} in
/-- Definitional unfolding of `IsStrongConnection`. -/
theorem isStrongConnection_def
    {hS : Function.Bijective (HopfAlgebra.antipode R : H →ₗ[R] H)} {ℓ : H →ₗ[R] A ⊗[R] A} :
    IsStrongConnection R H A hS ℓ =
      (ℓ 1 = 1 ⊗ₜ[R] 1 ∧
        (∀ h : H, LinearMap.mul' R A (ℓ h) = algebraMap R A (Coalgebra.counit (R := R) h)) ∧
        (∀ h : H,
          (TensorProduct.assoc R A A H).symm
              ((Comodule.coact (R := R) (C := H)).lTensor A (ℓ h)) =
            ℓ.rTensor H (Coalgebra.comul (R := R) h)) ∧
        (∀ h : H,
          (Comodule.contragredientLeftCoact hS).rTensor A (ℓ h) =
            (TensorProduct.assoc R H A A).symm (ℓ.lTensor H (Coalgebra.comul (R := R) h)))) :=
  (rfl)

variable {R H A} in
/-- Characterization of `IsStrongConnection` by unit preservation, multiplication-counit
normalization, right `H`-colinearity, and contragredient left `H`-colinearity. -/
@[simp, grind =]
theorem isStrongConnection_iff
    {hS : Function.Bijective (HopfAlgebra.antipode R : H →ₗ[R] H)} {ℓ : H →ₗ[R] A ⊗[R] A} :
    IsStrongConnection R H A hS ℓ ↔
      ℓ 1 = 1 ⊗ₜ[R] 1 ∧
        (∀ h : H, LinearMap.mul' R A (ℓ h) = algebraMap R A (Coalgebra.counit (R := R) h)) ∧
        (∀ h : H,
          (TensorProduct.assoc R A A H).symm
              ((Comodule.coact (R := R) (C := H)).lTensor A (ℓ h)) =
            ℓ.rTensor H (Coalgebra.comul (R := R) h)) ∧
        (∀ h : H,
          (Comodule.contragredientLeftCoact hS).rTensor A (ℓ h) =
            (TensorProduct.assoc R H A A).symm (ℓ.lTensor H (Coalgebra.comul (R := R) h))) :=
  Iff.rfl

/-- A **strong connection** on a right `H`-comodule algebra `A` over an `R`-Hopf algebra `H` with
bijective antipode `hS`: an `R`-linear map `H →ₗ[R] A ⊗[R] A` that preserves `1`, contracts under
multiplication to `algebraMap R A ∘ counit`, and is bicovariant with respect to the right
`H`-coaction on the right leg and `Comodule.contragredientLeftCoact hS` on the left leg. -/
structure StrongConnection
    (hS : Function.Bijective (HopfAlgebra.antipode R : H →ₗ[R] H))
    extends H →ₗ[R] A ⊗[R] A where
  /-- Normalization on the unit: `ℓ(1) = 1 ⊗ₜ[R] 1`. -/
  map_one' : toLinearMap 1 = 1 ⊗ₜ[R] 1
  /-- Multiplication-counit normalization: `μ_A(ℓ(h)) = algebraMap R A (ε(h))`. -/
  mul_apply' (h : H) :
    LinearMap.mul' R A (toLinearMap h) = algebraMap R A (Coalgebra.counit (R := R) h)
  /-- Right `H`-colinearity on the right tensor factor of `A ⊗[R] A`. -/
  right_coact' (h : H) :
    (TensorProduct.assoc R A A H).symm
        ((Comodule.coact (R := R) (C := H)).lTensor A (toLinearMap h)) =
      toLinearMap.rTensor H (Coalgebra.comul (R := R) h)
  /-- Contragredient left `H`-colinearity on the left tensor factor of `A ⊗[R] A`. -/
  left_coact' (h : H) :
    (Comodule.contragredientLeftCoact hS).rTensor A (toLinearMap h) =
      (TensorProduct.assoc R H A A).symm (toLinearMap.lTensor H (Coalgebra.comul (R := R) h))

namespace StrongConnection

variable {R H A} {hS : Function.Bijective (HopfAlgebra.antipode R : H →ₗ[R] H)}

/-- `FunLike` instance coercing a strong connection to a function `H → A ⊗[R] A`. -/
instance instFunLike : FunLike (StrongConnection R H A hS) H (A ⊗[R] A) where
  coe ℓ := ℓ.toLinearMap
  coe_injective ℓ₁ ℓ₂ h := by
    have hlin : ℓ₁.toLinearMap = ℓ₂.toLinearMap := LinearMap.ext (congrFun h)
    cases ℓ₁; cases ℓ₂; cases hlin; rfl

/-- `LinearMapClass` instance making every strong connection an `R`-linear map. -/
instance instLinearMapClass : LinearMapClass (StrongConnection R H A hS) R H (A ⊗[R] A) where
  map_add ℓ := ℓ.toLinearMap.map_add
  map_smulₛₗ ℓ := ℓ.toLinearMap.map_smul

/-- Two strong connections are equal when they agree pointwise on `H`. -/
@[ext]
theorem ext {ℓ₁ ℓ₂ : StrongConnection R H A hS} (h : ∀ x : H, ℓ₁ x = ℓ₂ x) : ℓ₁ = ℓ₂ :=
  DFunLike.ext ℓ₁ ℓ₂ h

/-- A strong connection is uniquely determined by its underlying `R`-linear map. -/
theorem toLinearMap_injective :
    Function.Injective (StrongConnection.toLinearMap :
      StrongConnection R H A hS → H →ₗ[R] A ⊗[R] A) := by
  intro ℓ₁ ℓ₂ h; ext x; exact LinearMap.congr_fun h x

/-- Function coercion of `ℓ.toLinearMap` agrees with function coercion of `ℓ`. -/
@[simp]
theorem coe_toLinearMap (ℓ : StrongConnection R H A hS) : ⇑ℓ.toLinearMap = ℓ := (rfl)

/-- Coercing a `StrongConnection` via `LinearMapClass` recovers its underlying `toLinearMap`. -/
@[simp]
theorem ofClass_eq_toLinearMap (ℓ : StrongConnection R H A hS) :
    (ℓ : H →ₗ[R] A ⊗[R] A) = ℓ.toLinearMap := (rfl)

/-- A strong connection maps `1 : H` to `1 ⊗ₜ[R] 1`. -/
@[simp, grind =]
theorem map_one (ℓ : StrongConnection R H A hS) : ℓ 1 = 1 ⊗ₜ[R] 1 := ℓ.map_one'

/-- A strong connection maps `algebraMap R H r` to `algebraMap R A r ⊗ₜ[R] 1`. -/
@[simp]
theorem map_algebraMap (ℓ : StrongConnection R H A hS) (r : R) :
    ℓ (algebraMap R H r) = algebraMap R A r ⊗ₜ[R] 1 := by
  rw [Algebra.algebraMap_eq_smul_one, map_smul, ℓ.map_one, TensorProduct.smul_tmul',
    ← Algebra.algebraMap_eq_smul_one]

/-- Multiplying the two tensor legs of `ℓ h` recovers `algebraMap R A (counit h)`. -/
@[simp, grind =]
theorem mul_apply (ℓ : StrongConnection R H A hS) (h : H) :
    LinearMap.mul' R A (ℓ h) = algebraMap R A (Coalgebra.counit (R := R) h) := ℓ.mul_apply' h

/-- Applying the left `A`-linear multiplication map `mulLeftLinear R A` to `ℓ h` recovers
`algebraMap R A (counit h)`. -/
@[simp, grind =]
theorem mulLeftLinear_apply (ℓ : StrongConnection R H A hS) (h : H) :
    mulLeftLinear R A (ℓ h) = algebraMap R A (Coalgebra.counit (R := R) h) := by
  rw [mulLeftLinear_apply_eq_mul', ℓ.mul_apply]

/-- Right `H`-colinearity of a strong connection `ℓ` on the right leg of `A ⊗[R] A`. -/
theorem right_coact (ℓ : StrongConnection R H A hS) (h : H) :
    (TensorProduct.assoc R A A H).symm
        ((Comodule.coact (R := R) (C := H)).lTensor A (ℓ h)) =
      ℓ.toLinearMap.rTensor H (Coalgebra.comul (R := R) h) := ℓ.right_coact' h

/-- Contragredient left `H`-colinearity of a strong connection `ℓ` on the left leg of
`A ⊗[R] A`. -/
theorem left_coact (ℓ : StrongConnection R H A hS) (h : H) :
    (Comodule.contragredientLeftCoact hS).rTensor A (ℓ h) =
      (TensorProduct.assoc R H A A).symm (ℓ.toLinearMap.lTensor H (Coalgebra.comul (R := R) h)) :=
  ℓ.left_coact' h

/-- The underlying linear map of any bundled `StrongConnection` satisfies `IsStrongConnection`. -/
theorem isStrongConnection (ℓ : StrongConnection R H A hS) :
    IsStrongConnection R H A hS ℓ.toLinearMap :=
  ⟨ℓ.map_one', ℓ.mul_apply', ℓ.right_coact', ℓ.left_coact'⟩

/-- Bundle an `R`-linear map satisfying `IsStrongConnection` into a `StrongConnection`. -/
def ofIsStrongConnection {ℓ : H →ₗ[R] A ⊗[R] A} (hℓ : IsStrongConnection R H A hS ℓ) :
    StrongConnection R H A hS := ⟨ℓ, hℓ.1, hℓ.2.1, hℓ.2.2.1, hℓ.2.2.2⟩

/-- Definitional unfolding of `StrongConnection.ofIsStrongConnection`. -/
theorem ofIsStrongConnection_def {ℓ : H →ₗ[R] A ⊗[R] A} {hℓ : IsStrongConnection R H A hS ℓ} :
    ofIsStrongConnection hℓ =
      ⟨ℓ, (isStrongConnection_iff.mp hℓ).1, (isStrongConnection_iff.mp hℓ).2.1,
        (isStrongConnection_iff.mp hℓ).2.2.1, (isStrongConnection_iff.mp hℓ).2.2.2⟩ := (rfl)

/-- The underlying linear map of `ofIsStrongConnection hℓ` is `ℓ`. -/
@[simp]
theorem toLinearMap_ofIsStrongConnection {ℓ : H →ₗ[R] A ⊗[R] A}
    {hℓ : IsStrongConnection R H A hS ℓ} : (ofIsStrongConnection hℓ).toLinearMap = ℓ := (rfl)

/-- Pointwise evaluation of `ofIsStrongConnection hℓ` agrees with `ℓ`. -/
@[simp, grind =]
theorem ofIsStrongConnection_apply {ℓ : H →ₗ[R] A ⊗[R] A} {hℓ : IsStrongConnection R H A hS ℓ}
    (h : H) : ofIsStrongConnection hℓ h = ℓ h := (rfl)

end StrongConnection

variable {R H A} {hS : Function.Bijective (HopfAlgebra.antipode R : H →ₗ[R] H)}

/-- Factorization of `totalCanonicalMap R H A` as `(id ⊗ ρ)` followed by `(assoc)⁻¹` and
`(μ_A ⊗ id_H)`. -/
theorem totalCanonicalMap_apply_eq_rTensor_mul' (z : A ⊗[R] A) :
    totalCanonicalMap R H A z =
      (LinearMap.mul' R A).rTensor H
        ((TensorProduct.assoc R A A H).symm
          ((Comodule.coact (R := R) (C := H)).lTensor A z)) := by
  induction z using TensorProduct.inductionOn with
  | tmul x y =>
    rw [totalCanonicalMap_tmul, LinearMap.lTensor_tmul]
    induction Comodule.coact (R := R) (C := H) y using TensorProduct.inductionOn with
    | tmul y₀ h => simp
    | add u v hu hv => rw [mul_add, TensorProduct.tmul_add, map_add, map_add, ← hu, ← hv]
  | add u v hu hv => rw [map_add, map_add, map_add, map_add, hu, hv]

/-- Applying `totalCanonicalMap R H A` to `ℓ h` for any strong connection `ℓ` yields
`1 ⊗ₜ[R] h`. -/
@[simp, grind =]
theorem totalCanonicalMap_strongConnection (ℓ : StrongConnection R H A hS) (h : H) :
    totalCanonicalMap R H A (ℓ h) = 1 ⊗ₜ[R] h := by
  rw [totalCanonicalMap_apply_eq_rTensor_mul', ℓ.right_coact, ← LinearMap.rTensor_comp_apply]
  have hmul : LinearMap.mul' R A ∘ₗ ℓ.toLinearMap =
      Algebra.linearMap R A ∘ₗ Coalgebra.counit (R := R) := LinearMap.ext ℓ.mul_apply
  rw [hmul, LinearMap.rTensor_comp_apply, Coalgebra.rTensor_counit_comul, LinearMap.rTensor_tmul,
    Algebra.linearMap_apply, map_one]

namespace StrongConnection

/-- The left `A`-linear canonical section `A ⊗[R] H →ₗ[A] A ⊗[R] A` induced by a strong connection
`ℓ`, sending `a ⊗ₜ[R] h` to `a • ℓ h`. -/
noncomputable def canonicalSection (ℓ : StrongConnection R H A hS) : A ⊗[R] H →ₗ[A] A ⊗[R] A :=
  TensorProduct.AlgebraTensorModule.lift
    (LinearMap.toSpanSingleton A (H →ₗ[R] A ⊗[R] A) ℓ.toLinearMap)

/-- Definitional unfolding of `StrongConnection.canonicalSection`. -/
theorem canonicalSection_def (ℓ : StrongConnection R H A hS) :
    ℓ.canonicalSection =
      TensorProduct.AlgebraTensorModule.lift
        (LinearMap.toSpanSingleton A (H →ₗ[R] A ⊗[R] A) ℓ.toLinearMap) := (rfl)

/-- On pure tensors `a ⊗ₜ[R] h`, `ℓ.canonicalSection` returns `a • ℓ h`. -/
@[simp, grind =]
theorem canonicalSection_tmul (ℓ : StrongConnection R H A hS) (a : A) (h : H) :
    ℓ.canonicalSection (a ⊗ₜ[R] h) = a • ℓ h := (rfl)

/-- `ℓ.canonicalSection` is a right inverse to `totalCanonicalMap R H A` as a left `A`-linear
map. -/
@[simp]
theorem totalCanonicalMap_comp_canonicalSection (ℓ : StrongConnection R H A hS) :
    totalCanonicalMap R H A ∘ₗ ℓ.canonicalSection = LinearMap.id :=
  TensorProduct.AlgebraTensorModule.ext fun a h ↦ by simp [TensorProduct.smul_tmul']

/-- Pointwise right-inverse identity `totalCanonicalMap R H A (ℓ.canonicalSection w) = w`. -/
@[simp, grind =]
theorem totalCanonicalMap_canonicalSection (ℓ : StrongConnection R H A hS) (w : A ⊗[R] H) :
    totalCanonicalMap R H A (ℓ.canonicalSection w) = w :=
  LinearMap.congr_fun ℓ.totalCanonicalMap_comp_canonicalSection w

/-- The left `A`-linear section `ℓ.canonicalSection` is injective. -/
theorem injective_canonicalSection (ℓ : StrongConnection R H A hS) :
    Function.Injective ℓ.canonicalSection :=
  Function.LeftInverse.injective ℓ.totalCanonicalMap_canonicalSection

/-- Every strong connection on `A` witnesses surjectivity of `totalCanonicalMap R H A`. -/
theorem hasSurjectiveCanonicalMap (ℓ : StrongConnection R H A hS) :
    HasSurjectiveCanonicalMap R H A :=
  ⟨Function.RightInverse.surjective ℓ.totalCanonicalMap_canonicalSection⟩

private lemma combineLeftRight_contragredient_coact (z : A ⊗[R] A) :
    combineLeftRight
        (((Comodule.contragredientLeftCoact hS).rTensor A).rTensor H
          ((TensorProduct.assoc R A A H).symm
            ((Comodule.coact (R := R) (C := H)).lTensor A z))) =
      Comodule.tensorCoact (R := R) (C := H) (M := A) (N := A) z := by
  induction z using TensorProduct.inductionOn with
  | tmul x y =>
    rw [LinearMap.lTensor_tmul, Comodule.tensorCoact_tmul]
    induction Comodule.coact (R := R) (C := H) y using TensorProduct.inductionOn with
    | tmul y₀ m => simp [combineLeftRight]
    | add u v hu hv => simp only [TensorProduct.tmul_add, map_add] at hu hv ⊢; rw [hu, hv]
  | add u v hu hv => simp only [map_add] at hu hv ⊢; rw [hu, hv]

/-- **Adjoint equivariance of strong connections**: every strong connection `ℓ` intertwines
`Comodule.rightAdjointCoact R H` on `H` with the diagonal right `H`-coaction `Comodule.tensorCoact`
on `A ⊗[R] A`. -/
theorem tensorCoact_apply (ℓ : StrongConnection R H A hS) (h : H) :
    Comodule.tensorCoact (R := R) (C := H) (M := A) (N := A) (ℓ h) =
      ℓ.toLinearMap.rTensor H (Comodule.rightAdjointCoact R H h) := by
  rw [← combineLeftRight_contragredient_coact (hS := hS) (ℓ h), ℓ.right_coact,
    ← LinearMap.rTensor_comp_apply]
  have hleft : (Comodule.contragredientLeftCoact hS).rTensor A ∘ₗ ℓ.toLinearMap =
      (TensorProduct.assoc R H A A).symm.toLinearMap ∘ₗ
        ℓ.toLinearMap.lTensor H ∘ₗ Coalgebra.comul (R := R) := LinearMap.ext ℓ.left_coact
  have hcoassoc : (Coalgebra.comul (R := R)).rTensor H (Coalgebra.comul (R := R) h) =
      (TensorProduct.assoc R H H H).symm
        ((Coalgebra.comul (R := R)).lTensor H (Coalgebra.comul (R := R) h)) := by
    rw [← Coalgebra.coassoc_apply, LinearEquiv.symm_apply_apply]
  have hmatch :
      combineLeftRight ∘ₗ
          ((TensorProduct.assoc R H A A).symm.toLinearMap.rTensor H ∘ₗ
            (ℓ.toLinearMap.lTensor H).rTensor H ∘ₗ
            (TensorProduct.assoc R H H H).symm.toLinearMap ∘ₗ
            (Coalgebra.comul (R := R)).lTensor H) =
        ℓ.toLinearMap.rTensor H ∘ₗ
          (LinearMap.mul' R H ∘ₗ (TensorProduct.comm R H H).toLinearMap).lTensor H ∘ₗ
          (TensorProduct.assoc R H H H).toLinearMap ∘ₗ
          (Coalgebra.comul (R := R)).rTensor H ∘ₗ (HopfAlgebra.antipode R).lTensor H ∘ₗ
          (TensorProduct.comm R H H).toLinearMap :=
    TensorProduct.ext' fun k q ↦ by
      simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearMap.lTensor_tmul,
        TensorProduct.comm_tmul, LinearMap.rTensor_tmul]
      induction Coalgebra.comul (R := R) q using TensorProduct.inductionOn with
      | tmul u m =>
        simp only [TensorProduct.assoc_symm_tmul, LinearMap.rTensor_tmul, LinearMap.lTensor_tmul,
          TensorProduct.assoc_tmul, LinearMap.comp_apply, LinearEquiv.coe_coe,
          TensorProduct.comm_tmul, LinearMap.mul'_apply]
        induction ℓ u using TensorProduct.inductionOn with
        | tmul x y => simp [combineLeftRight_tmul]
        | add r s hr hs =>
          simp only [TensorProduct.tmul_add, TensorProduct.add_tmul, map_add] at hr hs ⊢
          rw [hr, hs]
      | add r s hr hs =>
        simp only [TensorProduct.tmul_add, TensorProduct.add_tmul, map_add] at hr hs ⊢; rw [hr, hs]
  rw [hleft, LinearMap.rTensor_comp_apply, LinearMap.rTensor_comp_apply, hcoassoc,
    Comodule.rightAdjointCoact_apply, Comodule.leftRegularCoact_apply]
  exact LinearMap.congr_fun hmatch (Coalgebra.comul (R := R) h)

/-- A strong connection `ℓ` bundled as a morphism of right `H`-comodules from
`(H, Comodule.rightAdjoint R H)` to `(A ⊗[R] A, Comodule.tensor R H A A)`. -/
noncomputable def toRightAdjointHom (ℓ : StrongConnection R H A hS) :
    let : Comodule R H H := Comodule.rightAdjoint R H
    let : Comodule R H (A ⊗[R] A) := Comodule.tensor R H A A
    Comodule.Hom R H H (A ⊗[R] A) :=
  let : Comodule R H H := Comodule.rightAdjoint R H
  let : Comodule R H (A ⊗[R] A) := Comodule.tensor R H A A
  { toLinearMap := ℓ.toLinearMap
    map_coact := LinearMap.ext fun h ↦ by
      simp only [LinearMap.comp_apply, Comodule.tensor_coact, Comodule.rightAdjoint_coact]
      exact (ℓ.tensorCoact_apply h).symm }

/-- Definitional underlying linear map of `StrongConnection.toRightAdjointHom`. -/
theorem toRightAdjointHom_def (ℓ : StrongConnection R H A hS) :
    (let : Comodule R H H := Comodule.rightAdjoint R H;
      let : Comodule R H (A ⊗[R] A) := Comodule.tensor R H A A;
      ℓ.toRightAdjointHom.toLinearMap) = ℓ.toLinearMap := (rfl)

/-- Pointwise evaluation of `ℓ.toRightAdjointHom` agrees with `ℓ`. -/
@[simp, grind =]
theorem toRightAdjointHom_apply (ℓ : StrongConnection R H A hS) (h : H) :
    (let : Comodule R H H := Comodule.rightAdjoint R H;
      let : Comodule R H (A ⊗[R] A) := Comodule.tensor R H A A;
      ℓ.toRightAdjointHom h) = ℓ h := (rfl)

/-- Every strong connection maps elements of `Comodule.augmentationSubmodule R H` into the kernel
of `LinearMap.mul' R A`. -/
theorem mul_apply_eq_zero_of_mem_augmentationSubmodule
    (ℓ : StrongConnection R H A hS) {h : H} (hh : h ∈ Comodule.augmentationSubmodule R H) :
    LinearMap.mul' R A (ℓ h) = 0 := by
  rw [ℓ.mul_apply, Comodule.mem_augmentationSubmodule.mp hh, map_zero]

end StrongConnection

end StrongConnectionSemiring

section StrongConnectionBalancedHopfGalois

variable {R H A : Type*} [CommRing R] [Semiring H] [HopfAlgebra R H]
  [Ring A] [Algebra R A] [ComoduleAlgebra R H A] [IsBalancedHopfGalois R H A]
  {hS : Function.Bijective (HopfAlgebra.antipode R : H →ₗ[R] H)}

/-- On a balanced Hopf-Galois extension, projecting `ℓ h` modulo `balancingSubmodule R H A`
recovers `translationMap R H A h`. -/
@[simp, grind =]
theorem mk_strongConnection_eq_translationMap (ℓ : StrongConnection R H A hS) (h : H) :
    (Submodule.Quotient.mk (ℓ h) : (A ⊗[R] A) ⧸ balancingSubmodule R H A) =
      translationMap R H A h := by
  apply (balancedCanonicalEquiv R H A).injective
  rw [balancedCanonicalEquiv_mk, totalCanonicalMap_strongConnection,
    balancedCanonicalEquiv_translationMap]

/-- Composing a strong connection `ℓ` with the quotient map onto
`(A ⊗[R] A) ⧸ balancingSubmodule R H A` recovers `translationMap R H A` as an `R`-linear map. -/
theorem mkQ_comp_strongConnection_eq_translationMap (ℓ : StrongConnection R H A hS) :
    ((balancingSubmodule R H A).mkQ.restrictScalars R).comp ℓ.toLinearMap =
      translationMap R H A :=
  LinearMap.ext (mk_strongConnection_eq_translationMap ℓ)

end StrongConnectionBalancedHopfGalois

/-! ### Maurer-Cartan strong connection and equivariant pushforward -/

section MaurerCartan

variable (R H : Type*) [CommSemiring R] [Semiring H] [HopfAlgebra R H]

/-- The **Maurer-Cartan map** `H →ₗ[R] H ⊗[R] H` of an `R`-Hopf algebra `H`, sending `h` to
`(S ⊗ id_H)(Δ(h))`. -/
noncomputable def maurerCartanMap : H →ₗ[R] H ⊗[R] H :=
  (HopfAlgebra.antipode R).rTensor H ∘ₗ Coalgebra.comul (R := R)

/-- Definitional unfolding of `maurerCartanMap`. -/
theorem maurerCartanMap_def :
    maurerCartanMap R H = (HopfAlgebra.antipode R).rTensor H ∘ₗ Coalgebra.comul (R := R) := (rfl)

variable {R H}

/-- Pointwise evaluation of `maurerCartanMap`. -/
theorem maurerCartanMap_apply (h : H) :
    maurerCartanMap R H h = (HopfAlgebra.antipode R).rTensor H (Coalgebra.comul (R := R) h) := (rfl)

/-- `maurerCartanMap R H` is unital, sending `1 : H` to `1 ⊗ₜ[R] 1`. -/
@[simp, grind =]
theorem maurerCartanMap_one : maurerCartanMap R H 1 = 1 ⊗ₜ[R] 1 := by
  rw [maurerCartanMap_apply, Bialgebra.comul_one, Algebra.TensorProduct.one_def,
    LinearMap.rTensor_tmul, HopfAlgebra.antipode_one]

/-- `maurerCartanMap R H` sends `algebraMap R H r` to `algebraMap R H r ⊗ₜ[R] 1`. -/
@[simp]
theorem maurerCartanMap_algebraMap (r : R) :
    maurerCartanMap R H (algebraMap R H r) = algebraMap R H r ⊗ₜ[R] 1 := by
  rw [Algebra.algebraMap_eq_smul_one, map_smul, maurerCartanMap_one, TensorProduct.smul_tmul',
    ← Algebra.algebraMap_eq_smul_one]

/-- Multiplying the two tensor legs of `maurerCartanMap R H h` recovers
`algebraMap R H (counit h)`. -/
@[simp, grind =]
theorem mul_maurerCartanMap (h : H) :
    LinearMap.mul' R H (maurerCartanMap R H h) = algebraMap R H (Coalgebra.counit (R := R) h) := by
  rw [maurerCartanMap_apply, HopfAlgebra.mul_antipode_rTensor_comul_apply]

/-- For any Hopf algebra `H` with bijective antipode `hS`, `maurerCartanMap R H` is a strong
connection on the regular comodule algebra `H`. -/
theorem isStrongConnection_maurerCartanMap
    (hS : Function.Bijective (HopfAlgebra.antipode R : H →ₗ[R] H)) :
    IsStrongConnection R H H hS (maurerCartanMap R H) := by
  refine ⟨maurerCartanMap_one, mul_maurerCartanMap, fun h ↦ ?_, fun h ↦ ?_⟩
  · rw [Comodule.instSelf_coact, maurerCartanMap_apply, maurerCartanMap_def,
      LinearMap.rTensor_comp_apply]
    have hcomm :
        (TensorProduct.assoc R H H H).symm.toLinearMap ∘ₗ
            (Coalgebra.comul (R := R)).lTensor H ∘ₗ (HopfAlgebra.antipode R).rTensor H =
          ((HopfAlgebra.antipode R).rTensor H).rTensor H ∘ₗ
            (TensorProduct.assoc R H H H).symm.toLinearMap ∘ₗ
            (Coalgebra.comul (R := R)).lTensor H := by
      have h1 : (Coalgebra.comul (R := R)).lTensor H ∘ₗ (HopfAlgebra.antipode R).rTensor H =
          (HopfAlgebra.antipode R).rTensor (H ⊗[R] H) ∘ₗ (Coalgebra.comul (R := R)).lTensor H := by
        ext a b; simp
      have h2 : (TensorProduct.assoc R H H H).symm.toLinearMap ∘ₗ
          (HopfAlgebra.antipode R).rTensor (H ⊗[R] H) =
          ((HopfAlgebra.antipode R).rTensor H).rTensor H ∘ₗ
            (TensorProduct.assoc R H H H).symm.toLinearMap := by ext a b₁ b₂; simp
      rw [h1, ← LinearMap.comp_assoc, h2, LinearMap.comp_assoc]
    have hc := LinearMap.congr_fun hcomm (Coalgebra.comul (R := R) h)
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe] at hc
    rw [hc, ← Coalgebra.coassoc_apply, LinearEquiv.symm_apply_apply]
  · rw [maurerCartanMap_apply, ← LinearMap.rTensor_comp_apply]
    have hant : Comodule.contragredientLeftCoact (M := H) hS ∘ₗ HopfAlgebra.antipode R =
        (HopfAlgebra.antipode R).lTensor H ∘ₗ Coalgebra.comul (R := R) :=
      LinearMap.ext (Comodule.contragredientLeftCoact_antipode hS)
    have hcoassoc : (Coalgebra.comul (R := R)).rTensor H (Coalgebra.comul (R := R) h) =
        (TensorProduct.assoc R H H H).symm
          ((Coalgebra.comul (R := R)).lTensor H (Coalgebra.comul (R := R) h)) := by
      rw [← Coalgebra.coassoc_apply, LinearEquiv.symm_apply_apply]
    have hshift : ((HopfAlgebra.antipode R).lTensor H).rTensor H ∘ₗ
        (TensorProduct.assoc R H H H).symm.toLinearMap =
        (TensorProduct.assoc R H H H).symm.toLinearMap ∘ₗ
          ((HopfAlgebra.antipode R).rTensor H).lTensor H := by ext a b₁ b₂; simp
    rw [hant, LinearMap.rTensor_comp_apply, hcoassoc]
    simpa only [LinearMap.comp_apply, LinearEquiv.coe_coe, ← LinearMap.lTensor_comp_apply,
      maurerCartanMap_def] using
      LinearMap.congr_fun hshift ((Coalgebra.comul (R := R)).lTensor H (Coalgebra.comul (R := R) h))

variable (R H) in
/-- The **Maurer-Cartan strong connection** on the regular Hopf bundle `H` over itself, sending
`h` to `(S ⊗ id_H)(Δ(h))`. -/
noncomputable def maurerCartanStrongConnection
    (hS : Function.Bijective (HopfAlgebra.antipode R : H →ₗ[R] H)) :
    StrongConnection R H H hS :=
  StrongConnection.ofIsStrongConnection (isStrongConnection_maurerCartanMap hS)

variable (R H) in
/-- Definitional unfolding of `maurerCartanStrongConnection`. -/
theorem maurerCartanStrongConnection_def
    {hS : Function.Bijective (HopfAlgebra.antipode R : H →ₗ[R] H)} :
    maurerCartanStrongConnection R H hS =
      StrongConnection.ofIsStrongConnection (isStrongConnection_maurerCartanMap hS) := (rfl)

/-- Pointwise evaluation of `maurerCartanStrongConnection R H hS` agrees with
`maurerCartanMap R H`. -/
@[simp, grind =]
theorem maurerCartanStrongConnection_apply
    {hS : Function.Bijective (HopfAlgebra.antipode R : H →ₗ[R] H)} (h : H) :
    maurerCartanStrongConnection R H hS h = maurerCartanMap R H h := (rfl)

/-- The underlying `R`-linear map of `maurerCartanStrongConnection R H hS` is
`maurerCartanMap R H`. -/
@[simp]
theorem toLinearMap_maurerCartanStrongConnection
    {hS : Function.Bijective (HopfAlgebra.antipode R : H →ₗ[R] H)} :
    (maurerCartanStrongConnection R H hS).toLinearMap = maurerCartanMap R H := (rfl)

end MaurerCartan

section EquivariantPushforward

variable {R H B A : Type*} [CommSemiring R] [Semiring H] [HopfAlgebra R H]
  [Semiring B] [Algebra R B] [ComoduleAlgebra R H B]
  [Semiring A] [Algebra R A] [ComoduleAlgebra R H A]

/-- Any right `H`-colinear `R`-algebra homomorphism `φ : B →ₐ[R] A` intertwines the contragredient
left `H`-coactions `Comodule.contragredientLeftCoact hS` on `B` and `A`. -/
theorem contragredientLeftCoact_algHom
    (hS : Function.Bijective (HopfAlgebra.antipode R : H →ₗ[R] H)) (φ : B →ₐ[R] A)
    (hφ : ∀ b : B, Comodule.coact (R := R) (C := H) (φ b) =
      φ.toLinearMap.rTensor H (Comodule.coact (R := R) (C := H) b)) (x : B) :
    Comodule.contragredientLeftCoact hS (φ x) =
      φ.toLinearMap.lTensor H (Comodule.contragredientLeftCoact hS x) := by
  rw [Comodule.contragredientLeftCoact_apply, Comodule.contragredientLeftCoact_apply, hφ x]
  induction Comodule.coact (R := R) (C := H) x using TensorProduct.inductionOn with
  | tmul b h => simp
  | add u v hu hv => simp [hu, hv]

/-- Pushing an `R`-linear map satisfying `IsStrongConnection` forward along a right `H`-colinear
`R`-algebra homomorphism `φ : B →ₐ[R] A` preserves `IsStrongConnection`. -/
theorem isStrongConnection_comp_map_algHom
    {hS : Function.Bijective (HopfAlgebra.antipode R : H →ₗ[R] H)}
    {ℓ : H →ₗ[R] B ⊗[R] B} (hℓ : IsStrongConnection R H B hS ℓ) (φ : B →ₐ[R] A)
    (hφ : ∀ b : B, Comodule.coact (R := R) (C := H) (φ b) =
      φ.toLinearMap.rTensor H (Comodule.coact (R := R) (C := H) b)) :
    IsStrongConnection R H A hS (TensorProduct.map φ.toLinearMap φ.toLinearMap ∘ₗ ℓ) := by
  rcases hℓ with ⟨hone, hmul, hrcoact, hlcoact⟩
  refine ⟨by simp [hone], fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_⟩
  · have hmulMap : LinearMap.mul' R A ∘ₗ TensorProduct.map φ.toLinearMap φ.toLinearMap =
        φ.toLinearMap ∘ₗ LinearMap.mul' R B := by ext x y; simp
    rw [LinearMap.comp_apply, ← LinearMap.comp_apply, hmulMap, LinearMap.comp_apply, hmul,
      AlgHom.toLinearMap_apply, AlgHom.commutes]
  · have hrmap :
        (TensorProduct.assoc R A A H).symm.toLinearMap ∘ₗ
            (Comodule.coact (R := R) (C := H)).lTensor A ∘ₗ
            TensorProduct.map φ.toLinearMap φ.toLinearMap =
          (TensorProduct.map φ.toLinearMap φ.toLinearMap).rTensor H ∘ₗ
            (TensorProduct.assoc R B B H).symm.toLinearMap ∘ₗ
            (Comodule.coact (R := R) (C := H)).lTensor B := by
      have h1 : (Comodule.coact (R := R) (C := H)).lTensor A ∘ₗ
          TensorProduct.map φ.toLinearMap φ.toLinearMap =
          TensorProduct.map φ.toLinearMap (φ.toLinearMap.rTensor H) ∘ₗ
            (Comodule.coact (R := R) (C := H)).lTensor B := by ext x y; simp [hφ]
      have h2 : (TensorProduct.assoc R A A H).symm.toLinearMap ∘ₗ
          TensorProduct.map φ.toLinearMap (φ.toLinearMap.rTensor H) =
          (TensorProduct.map φ.toLinearMap φ.toLinearMap).rTensor H ∘ₗ
            (TensorProduct.assoc R B B H).symm.toLinearMap := by ext x y₀ k; simp
      rw [h1, ← LinearMap.comp_assoc, h2, LinearMap.comp_assoc]
    have hr := LinearMap.congr_fun hrmap (ℓ h)
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe] at hr
    rw [LinearMap.comp_apply, hr, hrcoact, LinearMap.rTensor_comp_apply]
  · have hlmap : (Comodule.contragredientLeftCoact hS).rTensor A ∘ₗ
        TensorProduct.map φ.toLinearMap φ.toLinearMap =
        TensorProduct.map (φ.toLinearMap.lTensor H) φ.toLinearMap ∘ₗ
          (Comodule.contragredientLeftCoact hS).rTensor B := by
      ext x y; simp [contragredientLeftCoact_algHom hS φ hφ]
    have hassoc : TensorProduct.map (φ.toLinearMap.lTensor H) φ.toLinearMap ∘ₗ
        (TensorProduct.assoc R H B B).symm.toLinearMap =
        (TensorProduct.assoc R H A A).symm.toLinearMap ∘ₗ
          (TensorProduct.map φ.toLinearMap φ.toLinearMap).lTensor H := by ext k x₀ y; simp
    have hl := LinearMap.congr_fun hlmap (ℓ h)
    simp only [LinearMap.comp_apply] at hl
    rw [LinearMap.comp_apply, hl, hlcoact]
    simpa only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearMap.lTensor_comp_apply] using
      LinearMap.congr_fun hassoc (ℓ.lTensor H (Coalgebra.comul (R := R) h))

namespace StrongConnection

/-- Push a strong connection `ℓ` on `B` forward along a right `H`-colinear `R`-algebra homomorphism
`φ : B →ₐ[R] A` via `φ ⊗ φ`. -/
noncomputable def mapAlgHom
    {hS : Function.Bijective (HopfAlgebra.antipode R : H →ₗ[R] H)}
    (ℓ : StrongConnection R H B hS) (φ : B →ₐ[R] A)
    (hφ : ∀ b : B, Comodule.coact (R := R) (C := H) (φ b) =
      φ.toLinearMap.rTensor H (Comodule.coact (R := R) (C := H) b)) :
    StrongConnection R H A hS :=
  ofIsStrongConnection (isStrongConnection_comp_map_algHom ℓ.isStrongConnection φ hφ)

/-- Definitional unfolding of `StrongConnection.mapAlgHom`. -/
theorem mapAlgHom_def
    {hS : Function.Bijective (HopfAlgebra.antipode R : H →ₗ[R] H)}
    (ℓ : StrongConnection R H B hS) (φ : B →ₐ[R] A)
    {hφ : ∀ b : B, Comodule.coact (R := R) (C := H) (φ b) =
      φ.toLinearMap.rTensor H (Comodule.coact (R := R) (C := H) b)} :
    ℓ.mapAlgHom φ hφ =
      ofIsStrongConnection (isStrongConnection_comp_map_algHom ℓ.isStrongConnection φ hφ) := (rfl)

/-- Pointwise evaluation of `ℓ.mapAlgHom φ hφ` applies
`TensorProduct.map φ.toLinearMap φ.toLinearMap` to `ℓ h`. -/
@[simp, grind =]
theorem mapAlgHom_apply
    {hS : Function.Bijective (HopfAlgebra.antipode R : H →ₗ[R] H)}
    (ℓ : StrongConnection R H B hS) (φ : B →ₐ[R] A)
    {hφ : ∀ b : B, Comodule.coact (R := R) (C := H) (φ b) =
      φ.toLinearMap.rTensor H (Comodule.coact (R := R) (C := H) b)} (h : H) :
    ℓ.mapAlgHom φ hφ h = TensorProduct.map φ.toLinearMap φ.toLinearMap (ℓ h) := (rfl)

/-- The underlying `R`-linear map of `ℓ.mapAlgHom φ hφ` is
`TensorProduct.map φ.toLinearMap φ.toLinearMap ∘ₗ ℓ.toLinearMap`. -/
@[simp]
theorem toLinearMap_mapAlgHom
    {hS : Function.Bijective (HopfAlgebra.antipode R : H →ₗ[R] H)}
    (ℓ : StrongConnection R H B hS) (φ : B →ₐ[R] A)
    {hφ : ∀ b : B, Comodule.coact (R := R) (C := H) (φ b) =
      φ.toLinearMap.rTensor H (Comodule.coact (R := R) (C := H) b)} :
    (ℓ.mapAlgHom φ hφ).toLinearMap =
      TensorProduct.map φ.toLinearMap φ.toLinearMap ∘ₗ ℓ.toLinearMap := (rfl)

end StrongConnection

end EquivariantPushforward

/-! ### Non-vacuity witnesses on `AddMonoidAlgebra ℤ ℤ` -/

section Witnesses

private lemma bijective_antipode_addMonoidAlgebra_int :
    Function.Bijective
      (HopfAlgebra.antipode ℤ : AddMonoidAlgebra ℤ ℤ →ₗ[ℤ] AddMonoidAlgebra ℤ ℤ) :=
  Function.Involutive.bijective fun x ↦ TauCeti.HopfAlgebra.antipode_antipode (R := ℤ) x

/-- Positive non-degenerate witness on `[Nontrivial]` carriers: the group Hopf algebra
`AddMonoidAlgebra ℤ ℤ` over `ℤ` has a bijective antipode and carries a strong connection acting
nontrivially on the generator `AddMonoidAlgebra.single 1 1`. -/
theorem nonempty_strongConnection_addMonoidAlgebra_int_witness :
    ∃ hS : Function.Bijective
        (HopfAlgebra.antipode ℤ : AddMonoidAlgebra ℤ ℤ →ₗ[ℤ] AddMonoidAlgebra ℤ ℤ),
      ∃ ℓ : StrongConnection ℤ (AddMonoidAlgebra ℤ ℤ) (AddMonoidAlgebra ℤ ℤ) hS,
        ℓ (AddMonoidAlgebra.single (1 : ℤ) (1 : ℤ)) ≠
          (1 : AddMonoidAlgebra ℤ ℤ) ⊗ₜ[ℤ] AddMonoidAlgebra.single (1 : ℤ) (1 : ℤ) := by
  refine ⟨bijective_antipode_addMonoidAlgebra_int,
    maurerCartanStrongConnection ℤ (AddMonoidAlgebra ℤ ℤ) bijective_antipode_addMonoidAlgebra_int,
    fun h ↦ isBalancedHopfGalois_addMonoidAlgebra_int_witness.2 ?_⟩
  have hmk := congrArg
    (Submodule.Quotient.mk (p := balancingSubmodule ℤ
      (AddMonoidAlgebra ℤ ℤ) (AddMonoidAlgebra ℤ ℤ))) h
  rwa [mk_strongConnection_eq_translationMap] at hmk

/-- Negative non-degenerate witness on `[Nontrivial]` carriers: `ℤ` equipped with the trivial
coaction of the Hopf algebra `AddMonoidAlgebra ℤ ℤ` (whose antipode is bijective) admits no strong
connection. -/
theorem isEmpty_strongConnection_trivial_int_addMonoidAlgebra :
    let : ComoduleAlgebra ℤ (AddMonoidAlgebra ℤ ℤ) ℤ := trivial ℤ (AddMonoidAlgebra ℤ ℤ) ℤ
    (∃ hS : Function.Bijective
        (HopfAlgebra.antipode ℤ : AddMonoidAlgebra ℤ ℤ →ₗ[ℤ] AddMonoidAlgebra ℤ ℤ),
      IsEmpty (StrongConnection ℤ (AddMonoidAlgebra ℤ ℤ) ℤ hS)) ∧
      ∀ (hS : Function.Bijective
          (HopfAlgebra.antipode ℤ : AddMonoidAlgebra ℤ ℤ →ₗ[ℤ] AddMonoidAlgebra ℤ ℤ))
        (ℓ : AddMonoidAlgebra ℤ ℤ →ₗ[ℤ] ℤ ⊗[ℤ] ℤ),
        ¬ IsStrongConnection ℤ (AddMonoidAlgebra ℤ ℤ) ℤ hS ℓ := by
  let : ComoduleAlgebra ℤ (AddMonoidAlgebra ℤ ℤ) ℤ := trivial ℤ (AddMonoidAlgebra ℤ ℤ) ℤ
  have hempty : ∀ hS : Function.Bijective
      (HopfAlgebra.antipode ℤ : AddMonoidAlgebra ℤ ℤ →ₗ[ℤ] AddMonoidAlgebra ℤ ℤ),
      IsEmpty (StrongConnection ℤ (AddMonoidAlgebra ℤ ℤ) ℤ hS) :=
    fun hS ↦ ⟨fun ℓ ↦ not_hasSurjectiveCanonicalMap_trivial_int_addMonoidAlgebra.1
      ℓ.hasSurjectiveCanonicalMap⟩
  exact ⟨⟨bijective_antipode_addMonoidAlgebra_int,
      hempty bijective_antipode_addMonoidAlgebra_int⟩,
    fun hS ℓ hℓ ↦ (hempty hS).false (StrongConnection.ofIsStrongConnection hℓ)⟩

end Witnesses

end TauCeti.ComoduleAlgebra
