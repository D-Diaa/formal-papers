module

public import PaperLib.Algebra.QuantumGroup.Quasitriangular.BicrossedCoproduct
public import Mathlib.RingTheory.HopfAlgebra.TensorProduct
public import TauCeti.Algebra.HopfAlgebra.InverseAntipode

/-!
# Bicrossed Coproduct Hopf Algebras

Given `R`-Hopf algebras `H₁`, `H₂` over a commutative semiring `R` and a weak $R$-matrix
`r : WeakRMatrix R H₁ H₂`, we construct the twisted Hopf algebra antipode on
`Bialgebra.BicrossedCoproduct r`: `S̄(z) = r⁻¹ * (S₁ ⊗ S₂)(z) * r`. When `S₁` and `S₂` are
bijective, `S̄` is bijective and satisfies `S̄⁻² = S₁⁻² ⊗ S₂⁻²` (identifying the inverse-antipode
squared automorphism with the direct tensor product).

## Main declarations

- `Bialgebra.BicrossedCoproduct.antipodeLinearMap`,
  `Bialgebra.BicrossedCoproduct.antipodeLinearMap_def`: twisted antipode linear endomorphism.
- `Bialgebra.BicrossedCoproduct.instHopfAlgebra`,
  `Bialgebra.BicrossedCoproduct.antipode_ofTensor`,
  `Bialgebra.BicrossedCoproduct.antipode_ofTensor_tmul`: canonical `HopfAlgebra R` instance.
- `Bialgebra.BicrossedCoproduct.antipode_bijective_of`,
  `Bialgebra.BicrossedCoproduct.inverseAntipode_ofTensor`,
  `Bialgebra.BicrossedCoproduct.inverseAntipode_ofTensor_eq_map`,
  `Bialgebra.BicrossedCoproduct.inverseAntipode_sq_ofTensor`: bijectivity and inverse-antipode
  formulas.
-/

public section

open scoped TensorProduct

namespace Bialgebra.BicrossedCoproduct

section HopfAlgebra
variable {R H₁ H₂ : Type*} [CommSemiring R] [Semiring H₁] [HopfAlgebra R H₁] [Semiring H₂]
  [HopfAlgebra R H₂]

private noncomputable def antipodeBase (r : WeakRMatrix R H₁ H₂) : H₁ ⊗[R] H₂ →ₗ[R] H₁ ⊗[R] H₂ :=
  LinearMap.mulLeft R r.invElem ∘ₗ LinearMap.mulRight R r.rElem ∘ₗ
    HopfAlgebra.antipode R (A := H₁ ⊗[R] H₂)

private lemma antipodeBase_apply (r : WeakRMatrix R H₁ H₂) (z : H₁ ⊗[R] H₂) :
    antipodeBase r z = r.invElem * HopfAlgebra.antipode R z * r.rElem := (mul_assoc _ _ _).symm

/-- Twisted antipode `R`-linear endomorphism on `BicrossedCoproduct r` given by
`ofTensor z ↦ ofTensor (r.invElem * (S₁ ⊗ S₂)(z) * r.rElem)`. -/
noncomputable def antipodeLinearMap {r : WeakRMatrix R H₁ H₂} :
    BicrossedCoproduct r →ₗ[R] BicrossedCoproduct r :=
  (toTensorAlgEquiv (r := r)).symm.toLinearMap ∘ₗ antipodeBase r ∘ₗ
    (toTensorAlgEquiv (r := r)).toLinearMap

/-- Equational definition of `BicrossedCoproduct.antipodeLinearMap`. -/
theorem antipodeLinearMap_def {r : WeakRMatrix R H₁ H₂} (x : BicrossedCoproduct r) :
    antipodeLinearMap x = ofTensor (r.invElem * HopfAlgebra.antipode R x.toTensor * r.rElem) := by
  simp only [antipodeLinearMap, LinearMap.comp_apply, AlgEquiv.toLinearMap_apply,
    toTensorAlgEquiv_apply, antipodeBase_apply, toTensorAlgEquiv_symm_apply]

private def sandwichMul (f₁ : H₁ →ₗ[R] H₁) (f₂ : H₂ →ₗ[R] H₂) :
    H₁ ⊗[R] H₂ →ₗ[R] H₁ ⊗[R] H₂ →ₗ[R] H₁ ⊗[R] H₂ :=
  LinearMap.flip <| _root_.TensorProduct.lift
    { toFun x :=
        { toFun y :=
            LinearMap.mulRight R (f₁ x ⊗ₜ[R] 1) ∘ₗ LinearMap.mulLeft R ((1 : H₁) ⊗ₜ[R] f₂ y)
          map_add' _ _ := LinearMap.ext fun _ ↦ by
            simp [map_add, _root_.TensorProduct.tmul_add, add_mul]
          map_smul' _ _ := LinearMap.ext fun _ ↦ by simp [_root_.TensorProduct.tmul_smul] }
      map_add' _ _ := LinearMap.ext fun _ ↦ LinearMap.ext fun _ ↦ by
        simp [map_add, _root_.TensorProduct.add_tmul, mul_add]
      map_smul' _ _ := LinearMap.ext fun _ ↦ LinearMap.ext fun _ ↦ by
        simp [map_smul, _root_.TensorProduct.smul_tmul] }

private lemma innerR_lTensor_antipode (u w : H₁ ⊗[R] H₂) :
    sandwichMul (R := R) LinearMap.id (HopfAlgebra.antipode R)
        ((HopfAlgebra.antipode R).lTensor H₁ w) u =
      (HopfAlgebra.antipode R).lTensor H₁ (w * u) := by
  induction u using _root_.TensorProduct.inductionOn with
  | tmul => induction w using _root_.TensorProduct.inductionOn with
    | tmul =>
      simp [sandwichMul, Algebra.TensorProduct.tmul_mul_tmul, HopfAlgebra.antipode_mul_antidistrib]
    | add _ _ h₁ h₂ => simp only [map_add, LinearMap.add_apply, add_mul, h₁, h₂]
  | add _ _ h₁ h₂ => simp only [map_add, mul_add, h₁, h₂]

private lemma innerL_rTensor_antipode (b u : H₁ ⊗[R] H₂) :
    sandwichMul (R := R) (HopfAlgebra.antipode R) LinearMap.id
        ((HopfAlgebra.antipode R).rTensor H₂ u) b =
      (HopfAlgebra.antipode R).rTensor H₂ (b * u) := by
  induction b using _root_.TensorProduct.inductionOn with
  | tmul => induction u using _root_.TensorProduct.inductionOn with
    | tmul =>
      simp [sandwichMul, Algebra.TensorProduct.tmul_mul_tmul, HopfAlgebra.antipode_mul_antidistrib]
    | add _ _ h₁ h₂ => simp only [map_add, LinearMap.add_apply, mul_add, h₁, h₂]
  | add _ _ h₁ h₂ => simp only [map_add, add_mul, h₁, h₂]

private lemma comulBase_eq (r : WeakRMatrix R H₁ H₂) (z : H₁ ⊗[R] H₂) :
    (swapMidUnit r : (H₁ ⊗[R] H₂) ⊗[R] (H₁ ⊗[R] H₂)) * Coalgebra.comul z *
        (((swapMidUnit r)⁻¹ : ((H₁ ⊗[R] H₂) ⊗[R] (H₁ ⊗[R] H₂))ˣ) :
          (H₁ ⊗[R] H₂) ⊗[R] (H₁ ⊗[R] H₂)) =
      Algebra.TensorProduct.map (toTensorAlgEquiv (r := r)).toAlgHom
        (toTensorAlgEquiv (r := r)).toAlgHom
        (Coalgebra.comul (ofTensor z : BicrossedCoproduct r)) :=
  (comul_ofTensor_eq z).symm

private lemma antipodeBase_rTensor_comul (r : WeakRMatrix R H₁ H₂) (z : H₁ ⊗[R] H₂) :
    LinearMap.mul' R (H₁ ⊗[R] H₂) ((antipodeBase r).rTensor (H₁ ⊗[R] H₂)
        (swapMidAlgHom r.rElem * Coalgebra.comul (R := R) z * swapMidAlgHom r.invElem)) =
      algebraMap R (H₁ ⊗[R] H₂) (Coalgebra.counit (R := R) z) := by
  let H₁₂ := H₁ ⊗[R] H₂
  let M_r : H₁₂ ⊗[R] H₁₂ →ₗ[R] H₁₂ := LinearMap.mul' R H₁₂ ∘ₗ (antipodeBase r).rTensor H₁₂
  let innerR := sandwichMul (R := R) (H₁ := H₁) (H₂ := H₂) LinearMap.id (HopfAlgebra.antipode R)
  have h1 (w₁ w₂ : H₁₂) (x₂ : H₁) (y₂ : H₂) :
      M_r (swapMidAlgHom r.rElem * (w₁ ⊗ₜ[R] w₂) * swapMidAlgHom (x₂ ⊗ₜ[R] y₂)) =
        r.invElem * ((1 : H₁) ⊗ₜ[R] HopfAlgebra.antipode R y₂) *
          (HopfAlgebra.antipode R w₁ * w₂) * (x₂ ⊗ₜ[R] 1) := by
    let l₁ := M_r ∘ₗ LinearMap.mulRight R (swapMidAlgHom (x₂ ⊗ₜ[R] y₂)) ∘ₗ
      LinearMap.mulRight R (w₁ ⊗ₜ[R] w₂) ∘ₗ swapMidAlgHom.toLinearMap
    let r₁ := LinearMap.mulRight R (x₂ ⊗ₜ[R] 1) ∘ₗ LinearMap.mulRight R w₂ ∘ₗ LinearMap.mulLeft R
      (r.invElem * ((1 : H₁) ⊗ₜ[R] HopfAlgebra.antipode R y₂) * HopfAlgebra.antipode R w₁) ∘ₗ
      innerR r.rElem
    have heq₁ : l₁ = r₁ := _root_.TensorProduct.ext' fun x₁ y₁ ↦ by
      have ha1 (y : H₂) : HopfAlgebra.antipode R ((1 : H₁) ⊗ₜ[R] y) =
          (1 : H₁) ⊗ₜ[R] HopfAlgebra.antipode R y := by
        simp [_root_.TensorProduct.antipode_def, _root_.TensorProduct.AlgebraTensorModule.map_tmul]
      have hs1 : HopfAlgebra.antipode R (((1 : H₁) ⊗ₜ[R] y₁) * w₁ * ((1 : H₁) ⊗ₜ[R] y₂)) =
          ((1 : H₁) ⊗ₜ[R] HopfAlgebra.antipode R y₂) * HopfAlgebra.antipode R w₁ *
            ((1 : H₁) ⊗ₜ[R] HopfAlgebra.antipode R y₁) := by
        rw [HopfAlgebra.antipode_mul_antidistrib, HopfAlgebra.antipode_mul_antidistrib, ha1, ha1,
          mul_assoc]
      simp only [l₁, r₁, M_r, LinearMap.comp_apply, AlgHom.toLinearMap_apply,
        LinearMap.mulRight_apply, LinearMap.mulLeft_apply, swapMidAlgHom_tmul,
        Algebra.TensorProduct.tmul_mul_tmul, LinearMap.rTensor_tmul, LinearMap.mul'_apply,
        antipodeBase_apply, hs1]
      change _ = _ * (((1 : H₁) ⊗ₜ[R] _) * r.rElem * (x₁ ⊗ₜ[R] 1)) * _ * _
      simp only [mul_assoc]
    have hinner : innerR r.rElem r.rElem = (1 : H₁₂) := by
      nth_rw 1 [← r.lTensor_antipode_invElem]
      rw [innerR_lTensor_antipode, r.invElem_mul_rElem, Algebra.TensorProduct.one_def]
      simp [LinearMap.lTensor_tmul]
    simpa only [l₁, r₁, LinearMap.comp_apply, AlgHom.toLinearMap_apply, LinearMap.mulRight_apply,
      LinearMap.mulLeft_apply, hinner, mul_one, mul_assoc] using LinearMap.congr_fun heq₁ r.rElem
  have h2 (x₂ : H₁) (y₂ : H₂) :
      M_r (swapMidAlgHom r.rElem * Coalgebra.comul (R := R) z * swapMidAlgHom (x₂ ⊗ₜ[R] y₂)) =
        Coalgebra.counit (R := R) z •
          (r.invElem * ((HopfAlgebra.antipode R).lTensor H₁ (x₂ ⊗ₜ[R] y₂))) := by
    let l₂ := M_r ∘ₗ LinearMap.mulRight R (swapMidAlgHom (x₂ ⊗ₜ[R] y₂)) ∘ₗ
      LinearMap.mulLeft R (swapMidAlgHom r.rElem)
    let r₂ := LinearMap.mulRight R (x₂ ⊗ₜ[R] 1) ∘ₗ
      LinearMap.mulLeft R (r.invElem * ((1 : H₁) ⊗ₜ[R] HopfAlgebra.antipode R y₂)) ∘ₗ
      LinearMap.mul' R H₁₂ ∘ₗ (HopfAlgebra.antipode R (A := H₁₂)).rTensor H₁₂
    have hres := LinearMap.congr_fun (_root_.TensorProduct.ext' fun w₁ w₂ ↦ by
      simpa only [l₂, r₂, LinearMap.comp_apply, LinearMap.mulLeft_apply, LinearMap.mulRight_apply,
        LinearMap.rTensor_tmul, LinearMap.mul'_apply, mul_assoc] using h1 w₁ w₂ x₂ y₂ :
      l₂ = r₂) (Coalgebra.comul z)
    rw [show r₂ (Coalgebra.comul z) = r.invElem * ((1 : H₁) ⊗ₜ[R] HopfAlgebra.antipode R y₂) *
        algebraMap R H₁₂ (Coalgebra.counit (R := R) z) * (x₂ ⊗ₜ[R] 1) by
        simp only [r₂, LinearMap.comp_apply, LinearMap.mulLeft_apply, LinearMap.mulRight_apply,
          HopfAlgebra.mul_antipode_rTensor_comul_apply],
      Algebra.algebraMap_eq_smul_one, mul_smul_comm, mul_one, smul_mul_assoc] at hres
    simpa [l₂, LinearMap.lTensor_tmul, Algebra.TensorProduct.tmul_mul_tmul, mul_assoc] using hres
  let l₃ := M_r ∘ₗ LinearMap.mulLeft R (swapMidAlgHom r.rElem * Coalgebra.comul (R := R) z) ∘ₗ
    swapMidAlgHom.toLinearMap
  let r₃ := Coalgebra.counit (R := R) z •
    (LinearMap.mulLeft R r.invElem ∘ₗ (HopfAlgebra.antipode R).lTensor H₁)
  simpa only [M_r, l₃, r₃, LinearMap.comp_apply, AlgHom.toLinearMap_apply, LinearMap.mulLeft_apply,
    LinearMap.smul_apply, r.lTensor_antipode_invElem, r.invElem_mul_rElem,
    Algebra.algebraMap_eq_smul_one, mul_assoc] using LinearMap.congr_fun
    (_root_.TensorProduct.ext' fun x₂ y₂ ↦ by
      simpa only [l₃, r₃, LinearMap.comp_apply, AlgHom.toLinearMap_apply, LinearMap.mulLeft_apply,
        LinearMap.smul_apply, mul_assoc] using h2 x₂ y₂ : l₃ = r₃) r.invElem

private lemma antipodeBase_lTensor_comul (r : WeakRMatrix R H₁ H₂) (z : H₁ ⊗[R] H₂) :
    LinearMap.mul' R (H₁ ⊗[R] H₂) ((antipodeBase r).lTensor (H₁ ⊗[R] H₂)
        (swapMidAlgHom r.rElem * Coalgebra.comul (R := R) z * swapMidAlgHom r.invElem)) =
      algebraMap R (H₁ ⊗[R] H₂) (Coalgebra.counit (R := R) z) := by
  let H₁₂ := H₁ ⊗[R] H₂
  let N_r : H₁₂ ⊗[R] H₁₂ →ₗ[R] H₁₂ := LinearMap.mul' R H₁₂ ∘ₗ (antipodeBase r).lTensor H₁₂
  let innerL := sandwichMul (R := R) (H₁ := H₁) (H₂ := H₂) (HopfAlgebra.antipode R) LinearMap.id
  have h1 (x₁ : H₁) (y₁ : H₂) (w₁ w₂ : H₁₂) :
      N_r (swapMidAlgHom (x₁ ⊗ₜ[R] y₁) * (w₁ ⊗ₜ[R] w₂) * swapMidAlgHom r.invElem) =
        ((1 : H₁) ⊗ₜ[R] y₁) * (w₁ * HopfAlgebra.antipode R w₂) *
          (HopfAlgebra.antipode R x₁ ⊗ₜ[R] 1) * r.rElem := by
    let l₁ := N_r ∘ₗ LinearMap.mulLeft R (swapMidAlgHom (x₁ ⊗ₜ[R] y₁) * (w₁ ⊗ₜ[R] w₂)) ∘ₗ
      swapMidAlgHom.toLinearMap
    let r₁ := LinearMap.mulRight R (HopfAlgebra.antipode R w₂ *
        (HopfAlgebra.antipode R x₁ ⊗ₜ[R] 1) * r.rElem) ∘ₗ
      LinearMap.mulLeft R (((1 : H₁) ⊗ₜ[R] y₁) * w₁) ∘ₗ innerL r.invElem
    have heq₁ : l₁ = r₁ := _root_.TensorProduct.ext' fun x₂ y₂ ↦ by
      have ha1 (x : H₁) : HopfAlgebra.antipode R (x ⊗ₜ[R] (1 : H₂)) =
          HopfAlgebra.antipode R x ⊗ₜ[R] (1 : H₂) := by
        simp [_root_.TensorProduct.antipode_def, _root_.TensorProduct.AlgebraTensorModule.map_tmul]
      have hs1 : HopfAlgebra.antipode R ((x₁ ⊗ₜ[R] (1 : H₂)) * w₂ * (x₂ ⊗ₜ[R] 1)) =
          (HopfAlgebra.antipode R x₂ ⊗ₜ[R] (1 : H₂)) * HopfAlgebra.antipode R w₂ *
            (HopfAlgebra.antipode R x₁ ⊗ₜ[R] 1) := by
        rw [HopfAlgebra.antipode_mul_antidistrib, HopfAlgebra.antipode_mul_antidistrib, ha1, ha1,
          mul_assoc]
      simp only [l₁, r₁, N_r, LinearMap.comp_apply, AlgHom.toLinearMap_apply,
        LinearMap.mulLeft_apply, LinearMap.mulRight_apply, swapMidAlgHom_tmul,
        Algebra.TensorProduct.tmul_mul_tmul, LinearMap.lTensor_tmul, LinearMap.mul'_apply,
        antipodeBase_apply, hs1]
      change _ = _ * (((1 : H₁) ⊗ₜ[R] _) * r.invElem * (_ ⊗ₜ[R] 1)) * _
      simp only [LinearMap.id_apply, mul_assoc]
    have hinner : innerL r.invElem r.invElem = (1 : H₁₂) := by
      nth_rw 1 [← r.rTensor_antipode_rElem]
      rw [innerL_rTensor_antipode, r.invElem_mul_rElem, Algebra.TensorProduct.one_def]
      simp [LinearMap.rTensor_tmul]
    simpa only [l₁, r₁, LinearMap.comp_apply, AlgHom.toLinearMap_apply, LinearMap.mulLeft_apply,
      LinearMap.mulRight_apply, hinner, mul_one, mul_assoc] using LinearMap.congr_fun heq₁ r.invElem
  have h2 (x₁ : H₁) (y₁ : H₂) :
      N_r (swapMidAlgHom (x₁ ⊗ₜ[R] y₁) * Coalgebra.comul (R := R) z * swapMidAlgHom r.invElem) =
        Coalgebra.counit (R := R) z •
          (((HopfAlgebra.antipode R).rTensor H₂ (x₁ ⊗ₜ[R] y₁)) * r.rElem) := by
    let l₂ := N_r ∘ₗ LinearMap.mulRight R (swapMidAlgHom r.invElem) ∘ₗ
      LinearMap.mulLeft R (swapMidAlgHom (x₁ ⊗ₜ[R] y₁))
    let r₂ := LinearMap.mulRight R ((HopfAlgebra.antipode R x₁ ⊗ₜ[R] 1) * r.rElem) ∘ₗ
      LinearMap.mulLeft R ((1 : H₁) ⊗ₜ[R] y₁) ∘ₗ LinearMap.mul' R H₁₂ ∘ₗ
      (HopfAlgebra.antipode R (A := H₁₂)).lTensor H₁₂
    have hres := LinearMap.congr_fun (_root_.TensorProduct.ext' fun w₁ w₂ ↦ by
      simpa only [l₂, r₂, LinearMap.comp_apply, LinearMap.mulLeft_apply, LinearMap.mulRight_apply,
        LinearMap.lTensor_tmul, LinearMap.mul'_apply, mul_assoc] using h1 x₁ y₁ w₁ w₂ :
      l₂ = r₂) (Coalgebra.comul z)
    rw [show r₂ (Coalgebra.comul z) = ((1 : H₁) ⊗ₜ[R] y₁) *
        algebraMap R H₁₂ (Coalgebra.counit (R := R) z) *
        (HopfAlgebra.antipode R x₁ ⊗ₜ[R] 1) * r.rElem by
        simp only [r₂, LinearMap.comp_apply, LinearMap.mulLeft_apply, LinearMap.mulRight_apply,
          HopfAlgebra.mul_antipode_lTensor_comul_apply, mul_assoc],
      Algebra.algebraMap_eq_smul_one, mul_smul_comm, mul_one, smul_mul_assoc,
      smul_mul_assoc] at hres
    simpa [l₂, LinearMap.rTensor_tmul, Algebra.TensorProduct.tmul_mul_tmul, mul_assoc] using hres
  let l₃ := N_r ∘ₗ LinearMap.mulRight R (Coalgebra.comul (R := R) z * swapMidAlgHom r.invElem) ∘ₗ
    swapMidAlgHom.toLinearMap
  let r₃ := Coalgebra.counit (R := R) z •
    (LinearMap.mulRight R r.rElem ∘ₗ (HopfAlgebra.antipode R).rTensor H₂)
  simpa only [N_r, l₃, r₃, LinearMap.comp_apply, AlgHom.toLinearMap_apply, LinearMap.mulRight_apply,
    LinearMap.smul_apply, r.rTensor_antipode_rElem, r.invElem_mul_rElem,
    Algebra.algebraMap_eq_smul_one, mul_assoc] using LinearMap.congr_fun
    (_root_.TensorProduct.ext' fun x₁ y₁ ↦ by
      simpa only [l₃, r₃, LinearMap.comp_apply, AlgHom.toLinearMap_apply, LinearMap.mulRight_apply,
        LinearMap.smul_apply, mul_assoc] using h2 x₁ y₁ : l₃ = r₃) r.rElem

/-- Canonical `R`-Hopf algebra structure on `BicrossedCoproduct r` when `H₁` and `H₂` are
`R`-Hopf algebras. -/
noncomputable instance instHopfAlgebra {r : WeakRMatrix R H₁ H₂} :
    HopfAlgebra R (BicrossedCoproduct r) where
  __ := instBialgebra
  antipode := antipodeLinearMap
  mul_antipode_rTensor_comul := LinearMap.ext fun x ↦ by
    let e := toTensorAlgEquiv (r := r); apply e.injective
    have hm (w : BicrossedCoproduct r ⊗[R] BicrossedCoproduct r) :
        e (LinearMap.mul' R _ (antipodeLinearMap.rTensor _ w)) = LinearMap.mul' R (H₁ ⊗[R] H₂)
          ((antipodeBase r).rTensor (H₁ ⊗[R] H₂) (Algebra.TensorProduct.map
            e.toAlgHom e.toAlgHom w)) :=
      _root_.TensorProduct.inductionOn w (fun a b ↦ by
        dsimp only [e]
        simp only [LinearMap.rTensor_tmul, LinearMap.mul'_apply, map_mul, antipodeLinearMap_def,
          Algebra.TensorProduct.map_tmul, AlgEquiv.toAlgHom_apply, toTensorAlgEquiv_apply,
          antipodeBase_apply])
        (fun _ _ h₁ h₂ ↦ by simp only [map_add, h₁, h₂])
    change e (LinearMap.mul' R _ (antipodeLinearMap.rTensor _ (Coalgebra.comul x))) =
      e (algebraMap R _ (Coalgebra.counit (R := R) x))
    rw [hm]; conv_lhs => rw [← ofTensor_toTensor x, ← comulBase_eq]
    rw [coe_swapMidUnit, coe_inv_swapMidUnit, antipodeBase_rTensor_comul r x.toTensor,
      AlgEquiv.commutes]
    congr 1; conv_rhs => rw [← ofTensor_toTensor x, counit_ofTensor]
  mul_antipode_lTensor_comul := LinearMap.ext fun x ↦ by
    let e := toTensorAlgEquiv (r := r); apply e.injective
    have hm (w : BicrossedCoproduct r ⊗[R] BicrossedCoproduct r) :
        e (LinearMap.mul' R _ (antipodeLinearMap.lTensor _ w)) = LinearMap.mul' R (H₁ ⊗[R] H₂)
          ((antipodeBase r).lTensor (H₁ ⊗[R] H₂) (Algebra.TensorProduct.map
            e.toAlgHom e.toAlgHom w)) :=
      _root_.TensorProduct.inductionOn w (fun a b ↦ by
        dsimp only [e]
        simp only [LinearMap.lTensor_tmul, LinearMap.mul'_apply, map_mul, antipodeLinearMap_def,
          Algebra.TensorProduct.map_tmul, AlgEquiv.toAlgHom_apply, toTensorAlgEquiv_apply,
          antipodeBase_apply])
        (fun _ _ h₁ h₂ ↦ by simp only [map_add, h₁, h₂])
    change e (LinearMap.mul' R _ (antipodeLinearMap.lTensor _ (Coalgebra.comul x))) =
      e (algebraMap R _ (Coalgebra.counit (R := R) x))
    rw [hm]; conv_lhs => rw [← ofTensor_toTensor x, ← comulBase_eq]
    rw [coe_swapMidUnit, coe_inv_swapMidUnit, antipodeBase_lTensor_comul r x.toTensor,
      AlgEquiv.commutes]
    congr 1; conv_rhs => rw [← ofTensor_toTensor x, counit_ofTensor]

/-- Evaluation of the antipode on `ofTensor z : BicrossedCoproduct r`. -/
@[simp, grind =] theorem antipode_ofTensor {r : WeakRMatrix R H₁ H₂} (z : H₁ ⊗[R] H₂) :
    HopfAlgebra.antipode R (ofTensor z : BicrossedCoproduct r) =
      ofTensor (r.invElem * HopfAlgebra.antipode R z * r.rElem) :=
  antipodeLinearMap_def (ofTensor z)

/-- Evaluation of the antipode on a pure tensor `ofTensor (b₁ ⊗ₜ[R] b₂)`. -/
theorem antipode_ofTensor_tmul {r : WeakRMatrix R H₁ H₂} (b₁ : H₁) (b₂ : H₂) :
    HopfAlgebra.antipode R (ofTensor (b₁ ⊗ₜ[R] b₂) : BicrossedCoproduct r) =
      ofTensor (r.invElem * (HopfAlgebra.antipode R b₁ ⊗ₜ[R] HopfAlgebra.antipode R b₂) *
        r.rElem) := by
  rw [antipode_ofTensor, _root_.TensorProduct.antipode_def,
    _root_.TensorProduct.AlgebraTensorModule.map_tmul]

private lemma map_inverseAntipode_mul
    (hS₁ : Function.Bijective (HopfAlgebra.antipode R : H₁ →ₗ[R] H₁))
    (hS₂ : Function.Bijective (HopfAlgebra.antipode R : H₂ →ₗ[R] H₂)) (u v : H₁ ⊗[R] H₂) :
    _root_.TensorProduct.map (TauCeti.HopfAlgebra.inverseAntipode hS₁)
        (TauCeti.HopfAlgebra.inverseAntipode hS₂) (u * v) =
      _root_.TensorProduct.map (TauCeti.HopfAlgebra.inverseAntipode hS₁)
          (TauCeti.HopfAlgebra.inverseAntipode hS₂) v *
        _root_.TensorProduct.map (TauCeti.HopfAlgebra.inverseAntipode hS₁)
          (TauCeti.HopfAlgebra.inverseAntipode hS₂) u := by
  induction u using _root_.TensorProduct.inductionOn with
  | tmul => induction v using _root_.TensorProduct.inductionOn with
    | tmul =>
      simp [Algebra.TensorProduct.tmul_mul_tmul, TauCeti.HopfAlgebra.inverseAntipode_mul]
    | add _ _ h₁ h₂ => simp only [mul_add, map_add, add_mul, h₁, h₂]
  | add _ _ h₁ h₂ => simp only [add_mul, map_add, mul_add, h₁, h₂]

private lemma map_inverseAntipode_invElem (r : WeakRMatrix R H₁ H₂)
    (hS₁ : Function.Bijective (HopfAlgebra.antipode R : H₁ →ₗ[R] H₁))
    (hS₂ : Function.Bijective (HopfAlgebra.antipode R : H₂ →ₗ[R] H₂)) :
    _root_.TensorProduct.map (TauCeti.HopfAlgebra.inverseAntipode hS₁)
        (TauCeti.HopfAlgebra.inverseAntipode hS₂) r.invElem = r.invElem := by
  have hprod : _root_.TensorProduct.map (TauCeti.HopfAlgebra.inverseAntipode hS₁)
      (TauCeti.HopfAlgebra.inverseAntipode hS₂) r.invElem * r.rElem = r.invElem * r.rElem := by
    conv_lhs => rw [← r.map_inverseAntipode_rElem hS₁ hS₂]
    rw [← map_inverseAntipode_mul hS₁ hS₂, r.rElem_mul_invElem, Algebra.TensorProduct.one_def,
      _root_.TensorProduct.map_tmul, TauCeti.HopfAlgebra.inverseAntipode_one,
      TauCeti.HopfAlgebra.inverseAntipode_one, ← Algebra.TensorProduct.one_def, r.invElem_mul_rElem]
  rw [r.rElem_def] at hprod; exact (Units.mul_left_inj r.rUnit).mp hprod

private lemma antipode_inv_eq {r : WeakRMatrix R H₁ H₂}
    (hS₁ : Function.Bijective (HopfAlgebra.antipode R : H₁ →ₗ[R] H₁))
    (hS₂ : Function.Bijective (HopfAlgebra.antipode R : H₂ →ₗ[R] H₂)) (z : H₁ ⊗[R] H₂) :
    HopfAlgebra.antipode R (ofTensor (r.invElem * _root_.TensorProduct.map
        (TauCeti.HopfAlgebra.inverseAntipode hS₁) (TauCeti.HopfAlgebra.inverseAntipode hS₂) z *
        r.rElem) : BicrossedCoproduct r) = ofTensor z := by
  have hST : HopfAlgebra.antipode R (_root_.TensorProduct.map
      (TauCeti.HopfAlgebra.inverseAntipode hS₁) (TauCeti.HopfAlgebra.inverseAntipode hS₂) z) = z :=
    _root_.TensorProduct.inductionOn z
      (fun _ _ ↦ by simp [_root_.TensorProduct.antipode_def,
        _root_.TensorProduct.AlgebraTensorModule.map_tmul])
      (fun _ _ h₁ h₂ ↦ by simp only [map_add, h₁, h₂])
  have hSr : HopfAlgebra.antipode R r.rElem = r.rElem := by
    rw [_root_.TensorProduct.antipode_def, _root_.TensorProduct.AlgebraTensorModule.map_eq,
      r.map_antipode_rElem]
  have hSinv : HopfAlgebra.antipode R r.invElem = r.invElem := by
    rw [_root_.TensorProduct.antipode_def, _root_.TensorProduct.AlgebraTensorModule.map_eq,
      r.map_antipode_invElem]
  rw [antipode_ofTensor, HopfAlgebra.antipode_mul_antidistrib,
    HopfAlgebra.antipode_mul_antidistrib, hSr, hSinv, hST]
  simp only [mul_assoc, r.invElem_mul_rElem, mul_one]
  rw [← mul_assoc r.invElem r.rElem, r.invElem_mul_rElem, one_mul]

/-- If the antipodes of `H₁` and `H₂` are bijective, then the antipode of
`BicrossedCoproduct r` is bijective. -/
theorem antipode_bijective_of {r : WeakRMatrix R H₁ H₂}
    (hS₁ : Function.Bijective (HopfAlgebra.antipode R : H₁ →ₗ[R] H₁))
    (hS₂ : Function.Bijective (HopfAlgebra.antipode R : H₂ →ₗ[R] H₂)) :
    Function.Bijective
      (HopfAlgebra.antipode R : BicrossedCoproduct r →ₗ[R] BicrossedCoproduct r) := by
  let T := _root_.TensorProduct.map (TauCeti.HopfAlgebra.inverseAntipode hS₁)
    (TauCeti.HopfAlgebra.inverseAntipode hS₂)
  refine Function.bijective_iff_has_inverse.mpr ⟨fun x ↦
    ofTensor (r.invElem * T x.toTensor * r.rElem), fun x ↦ ?_, fun x ↦ ?_⟩
  · have hTS (z : H₁ ⊗[R] H₂) : T (HopfAlgebra.antipode R z) = z :=
      _root_.TensorProduct.inductionOn z (fun _ _ ↦ by simp [T, _root_.TensorProduct.antipode_def,
        _root_.TensorProduct.AlgebraTensorModule.map_tmul])
        (fun _ _ h₁ h₂ ↦ by simp only [map_add, h₁, h₂])
    rcases x with ⟨z⟩
    rw [antipode_ofTensor]; dsimp only
    rw [map_inverseAntipode_mul hS₁ hS₂,
      map_inverseAntipode_mul hS₁ hS₂, r.map_inverseAntipode_rElem hS₁ hS₂,
      map_inverseAntipode_invElem r hS₁ hS₂, hTS]
    simp only [mul_assoc, r.invElem_mul_rElem, mul_one]
    rw [← mul_assoc r.invElem r.rElem, r.invElem_mul_rElem, one_mul]
  · rcases x with ⟨z⟩; exact antipode_inv_eq hS₁ hS₂ z

/-- Explicit inverse-antipode formula `S̄⁻¹(ofTensor z) = ofTensor (r⁻¹ * (S₁⁻¹ ⊗ S₂⁻¹)(z) * r)`
on `BicrossedCoproduct r`. -/
theorem inverseAntipode_ofTensor {r : WeakRMatrix R H₁ H₂}
    (hS₁ : Function.Bijective (HopfAlgebra.antipode R : H₁ →ₗ[R] H₁))
    (hS₂ : Function.Bijective (HopfAlgebra.antipode R : H₂ →ₗ[R] H₂))
    (hS : Function.Bijective (HopfAlgebra.antipode R :
      BicrossedCoproduct r →ₗ[R] BicrossedCoproduct r)) (z : H₁ ⊗[R] H₂) :
    TauCeti.HopfAlgebra.inverseAntipode hS (ofTensor z) =
      ofTensor (r.invElem * _root_.TensorProduct.map (TauCeti.HopfAlgebra.inverseAntipode hS₁)
        (TauCeti.HopfAlgebra.inverseAntipode hS₂) z * r.rElem) :=
  hS.injective <| (TauCeti.HopfAlgebra.antipode_inverseAntipode hS _).trans
    (antipode_inv_eq hS₁ hS₂ z).symm

/-- Conjugated inverse-antipode formula
`S̄⁻¹(ofTensor z) = ofTensor ((S₁⁻¹ ⊗ S₂⁻¹)(r * z * r⁻¹))` on `BicrossedCoproduct r`. -/
theorem inverseAntipode_ofTensor_eq_map {r : WeakRMatrix R H₁ H₂}
    (hS₁ : Function.Bijective (HopfAlgebra.antipode R : H₁ →ₗ[R] H₁))
    (hS₂ : Function.Bijective (HopfAlgebra.antipode R : H₂ →ₗ[R] H₂))
    (hS : Function.Bijective (HopfAlgebra.antipode R :
      BicrossedCoproduct r →ₗ[R] BicrossedCoproduct r)) (z : H₁ ⊗[R] H₂) :
    TauCeti.HopfAlgebra.inverseAntipode hS (ofTensor z) =
      ofTensor (_root_.TensorProduct.map (TauCeti.HopfAlgebra.inverseAntipode hS₁)
        (TauCeti.HopfAlgebra.inverseAntipode hS₂) (r.rElem * z * r.invElem)) := by
  rw [inverseAntipode_ofTensor hS₁ hS₂ hS z, map_inverseAntipode_mul hS₁ hS₂,
    map_inverseAntipode_mul hS₁ hS₂, r.map_inverseAntipode_rElem hS₁ hS₂,
    map_inverseAntipode_invElem r hS₁ hS₂, mul_assoc]

/-- Square of the inverse antipode on `BicrossedCoproduct r`:
`S̄⁻²(ofTensor z) = ofTensor ((S₁⁻² ⊗ S₂⁻²)(z))`. -/
theorem inverseAntipode_sq_ofTensor {r : WeakRMatrix R H₁ H₂}
    (hS₁ : Function.Bijective (HopfAlgebra.antipode R : H₁ →ₗ[R] H₁))
    (hS₂ : Function.Bijective (HopfAlgebra.antipode R : H₂ →ₗ[R] H₂))
    (hS : Function.Bijective (HopfAlgebra.antipode R :
      BicrossedCoproduct r →ₗ[R] BicrossedCoproduct r)) (z : H₁ ⊗[R] H₂) :
    TauCeti.HopfAlgebra.inverseAntipode hS (TauCeti.HopfAlgebra.inverseAntipode hS (ofTensor z)) =
      ofTensor (_root_.TensorProduct.map
        ((TauCeti.HopfAlgebra.inverseAntipode hS₁).comp (TauCeti.HopfAlgebra.inverseAntipode hS₁))
        ((TauCeti.HopfAlgebra.inverseAntipode hS₂).comp (TauCeti.HopfAlgebra.inverseAntipode hS₂))
        z) := by
  rw [inverseAntipode_ofTensor hS₁ hS₂ hS z, inverseAntipode_ofTensor hS₁ hS₂ hS,
    map_inverseAntipode_mul hS₁ hS₂, map_inverseAntipode_mul hS₁ hS₂,
    r.map_inverseAntipode_rElem hS₁ hS₂, map_inverseAntipode_invElem r hS₁ hS₂,
    ← LinearMap.comp_apply, ← _root_.TensorProduct.map_comp]
  simp only [mul_assoc, r.invElem_mul_rElem, mul_one]
  rw [← mul_assoc r.invElem r.rElem, r.invElem_mul_rElem, one_mul]
end HopfAlgebra

end Bialgebra.BicrossedCoproduct
