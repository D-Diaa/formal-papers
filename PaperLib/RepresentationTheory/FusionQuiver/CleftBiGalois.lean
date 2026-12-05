module

public import PaperLib.RepresentationTheory.FusionQuiver.CocycleGauge

import TauCeti.Algebra.HopfAlgebra.Antipode

/-!
# Cleft Comodule Algebras, Doi–Takeuchi Classification, and Schauenburg Bi-Galois Objects

Over commutative rings, this module develops one-sided crossed-product deformations `CleftDeform σ`,
normalized cleaving maps `TauCeti.ComoduleAlgebra.CleavingMap`, the Doi–Takeuchi measuring cocycle
`measuringCocycle` and cleft classification `cleftEquiv`, and Schauenburg's bi-Galois theorem
`HopfAlgebra.CleftDeform.isBiGaloisObject` under standard Lean axioms.

## Main declarations

- `HopfAlgebra.CleftDeform`, `TauCeti.ComoduleAlgebra.CleavingMap`,
  `TauCeti.ComoduleAlgebra.CleavingMap.measuringCocycle`,
  `TauCeti.ComoduleAlgebra.CleavingMap.cleftEquiv`,
  `HopfAlgebra.CleftDeform.isBiGaloisObject`,
  `TauCeti.ComoduleAlgebra.CleavingMap.isRightHopfGaloisObject`.
-/

open scoped Coalgebra TensorProduct
open Coalgebra WithConv

@[expose] public section

namespace HopfAlgebra

/-- One-sided left-twisted crossed-product carrier $K_\sigma$ on $K$ with multiplication
$x \bullet_\sigma y = \sum \sigma(x_{(1)} \otimes y_{(1)})\,(x_{(2)} y_{(2)})$, right $K$-coaction,
and left $K^\sigma$-coaction. -/
def CleftDeform {R K : Type*} [CommRing R] [Ring K] [Bialgebra R K]
    (_σ : TwoCocycle R K) : Type _ := K

namespace CleftDeform
section Bialg
variable {R K : Type*} [CommRing R] [Ring K] [Bialgebra R K] (σ : TwoCocycle R K)

instance instAddCommGroup : AddCommGroup (CleftDeform σ) := inferInstanceAs (AddCommGroup K)

instance instModule : Module R (CleftDeform σ) := inferInstanceAs (Module R K)

/-- Underlying $R$-linear equivalence `CleftDeform σ ≃ₗ[R] K`. -/
def linearEquiv : CleftDeform σ ≃ₗ[R] K := LinearEquiv.refl R K

theorem linearEquiv_def : linearEquiv σ = LinearEquiv.refl R K := rfl

/-- Underlying $R$-bilinear crossed-product map
$x \otimes y \mapsto \sum \sigma(x_{(1)}, y_{(1)})\,x_{(2)} y_{(2)}$. -/
noncomputable def mulMap : K ⊗[R] K →ₗ[R] K := LinearMap.mul' R K ∘ₗ lSlice σ.toLinearMap

theorem mulMap_def : mulMap σ = LinearMap.mul' R K ∘ₗ lSlice σ.toLinearMap := rfl

theorem mulMap_tmul {ι κ : Type*} {x y : K} (rx : Coalgebra.Repr R x ι)
    (ry : Coalgebra.Repr R y κ) :
    mulMap σ (x ⊗ₜ[R] y) =
      ∑ i ∈ rx.index, ∑ j ∈ ry.index,
        σ (rx.left i ⊗ₜ[R] ry.left j) • (rx.right i * ry.right j) := by
  simp only [mulMap, LinearMap.comp_apply, lSlice_repr _ (rx.tmul ry), Coalgebra.Repr.tmul_index,
    Coalgebra.Repr.tmul_left, Coalgebra.Repr.tmul_right, Finset.sum_product, map_sum, map_smul,
    LinearMap.mul'_apply, TwoCocycle.toLinearMap_apply]

private theorem mulMap_one_tmul (a : K) : mulMap σ (1 ⊗ₜ[R] a) = a := by
  let h1 : Coalgebra.Repr R (1 : K) Unit :=
    ⟨{()}, fun _ ↦ 1, fun _ ↦ 1, by simp [Bialgebra.comul_one, Algebra.TensorProduct.one_def]⟩
  simpa [mulMap_tmul σ h1 (ℛ R a), h1] using Coalgebra.sum_counit_smul (ℛ R a)

private theorem mulMap_tmul_one (a : K) : mulMap σ (a ⊗ₜ[R] 1) = a := by
  let h1 : Coalgebra.Repr R (1 : K) Unit :=
    ⟨{()}, fun _ ↦ 1, fun _ ↦ 1, by simp [Bialgebra.comul_one, Algebra.TensorProduct.one_def]⟩
  simpa [mulMap_tmul σ (ℛ R a) h1, h1] using Coalgebra.sum_counit_smul (ℛ R a)

private theorem mulMap_assoc (a b c : K) :
    mulMap σ (mulMap σ (a ⊗ₜ[R] b) ⊗ₜ[R] c) =
      mulMap σ (a ⊗ₜ[R] mulMap σ (b ⊗ₜ[R] c)) := by
  let φL : (K ⊗[R] K) ⊗[R] K →ₗc[R] K ⊗[R] K :=
    Coalgebra.TensorProduct.map NormalizedOneCochain.mulCoalgHom (CoalgHom.id R K)
  let φR : (K ⊗[R] K) ⊗[R] K →ₗc[R] K ⊗[R] K :=
    (Coalgebra.TensorProduct.map (CoalgHom.id R K) NormalizedOneCochain.mulCoalgHom).comp
      (Coalgebra.TensorProduct.assoc R R K K K).toCoalgHom
  have hφL (x y z : K) : φL.toLinearMap ((x ⊗ₜ[R] y) ⊗ₜ[R] z) = (x * y) ⊗ₜ[R] z := rfl
  have hφR (x y z : K) : φR.toLinearMap ((x ⊗ₜ[R] y) ⊗ₜ[R] z) = x ⊗ₜ[R] (y * z) := rfl
  let pL : (K ⊗[R] K) ⊗[R] K →ₗ[R] R :=
    (TensorProduct.rid R R).toLinearMap ∘ₗ TensorProduct.map σ.toLinearMap Coalgebra.counit
  let pR : (K ⊗[R] K) ⊗[R] K →ₗ[R] R :=
    (TensorProduct.lid R R).toLinearMap ∘ₗ TensorProduct.map Coalgebra.counit σ.toLinearMap ∘ₗ
      (TensorProduct.assoc R K K K).toLinearMap
  have hpL : TensorProduct.map (lSlice σ.toLinearMap) LinearMap.id = lSlice pL :=
    TensorProduct.ext_threefold fun x y z ↦ by
      rw [TensorProduct.map_tmul, lSlice_repr _ ((ℛ R x).tmul (ℛ R y)),
        lSlice_repr _ (((ℛ R x).tmul (ℛ R y)).tmul (ℛ R z)), TensorProduct.sum_tmul]
      simp only [Coalgebra.Repr.tmul_index, Coalgebra.Repr.tmul_left, Coalgebra.Repr.tmul_right,
        Finset.sum_product, pL, LinearMap.comp_apply, TensorProduct.map_tmul, LinearEquiv.coe_coe,
        TensorProduct.rid_tmul, LinearMap.id_apply, smul_eq_mul, mul_smul]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by
        simp_rw [smul_comm (Coalgebra.counit (R := R) _), ← TensorProduct.tmul_smul]
        rw [← TensorProduct.tmul_sum, ← Finset.smul_sum, Coalgebra.sum_counit_smul,
          TensorProduct.tmul_smul, TensorProduct.tmul_smul, ← TensorProduct.smul_tmul']
  have hpR : (TensorProduct.assoc R K K K).symm.toLinearMap ∘ₗ
      TensorProduct.map LinearMap.id (lSlice σ.toLinearMap) ∘ₗ
        (TensorProduct.assoc R K K K).toLinearMap = lSlice pR :=
    TensorProduct.ext_threefold fun x y z ↦ by
      simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, TensorProduct.assoc_tmul,
        TensorProduct.map_tmul, LinearMap.id_apply]
      rw [lSlice_repr _ ((ℛ R y).tmul (ℛ R z)),
        lSlice_repr _ (((ℛ R x).tmul (ℛ R y)).tmul (ℛ R z)), TensorProduct.tmul_sum, map_sum]
      simp only [Coalgebra.Repr.tmul_index, Coalgebra.Repr.tmul_left, Coalgebra.Repr.tmul_right,
        Finset.sum_product, pR, LinearMap.comp_apply, TensorProduct.map_tmul, LinearEquiv.coe_coe,
        TensorProduct.assoc_tmul, TensorProduct.lid_tmul, smul_eq_mul, mul_smul]
      conv_rhs => rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun _ _ ↦ ?_
      conv_rhs => rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun _ _ ↦ ?_
      simp_rw [smul_comm (Coalgebra.counit (R := R) _), TensorProduct.smul_tmul']
      rw [← TensorProduct.sum_tmul, ← TensorProduct.sum_tmul, ← Finset.smul_sum,
        Coalgebra.sum_counit_smul, ← TensorProduct.smul_tmul', TensorProduct.tmul_smul, map_smul,
        TensorProduct.assoc_symm_tmul, ← TensorProduct.smul_tmul', ← TensorProduct.smul_tmul']
  have hLHS : (WithConv.toConv pL * WithConv.toConv (σ.toLinearMap ∘ₗ φL.toLinearMap)).ofConv =
      twoCocycleLHS σ.toLinearMap :=
    TensorProduct.ext_threefold fun x y z ↦ by
      rw [(((ℛ R x).tmul (ℛ R y)).tmul (ℛ R z)).convMul_apply,
        twoCocycleLHS_tmul σ.toLinearMap (ℛ R x) (ℛ R y) z]
      simp only [Coalgebra.Repr.tmul_index, Coalgebra.Repr.tmul_left, Coalgebra.Repr.tmul_right,
        Finset.sum_product, pL, LinearMap.comp_apply, TensorProduct.map_tmul,
        LinearEquiv.coe_coe, TensorProduct.rid_tmul, smul_eq_mul, hφL]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by
        simp_rw [mul_assoc, mul_left_comm (Coalgebra.counit (R := R) _), ← Finset.mul_sum]
        congr 1
        simp_rw [← smul_eq_mul, ← map_smul, ← TensorProduct.tmul_smul, ← map_sum,
          ← TensorProduct.tmul_sum, Coalgebra.sum_counit_smul]
  have hRHS : (WithConv.toConv pR * WithConv.toConv (σ.toLinearMap ∘ₗ φR.toLinearMap)).ofConv =
      twoCocycleRHS σ.toLinearMap :=
    TensorProduct.ext_threefold fun x y z ↦ by
      rw [(((ℛ R x).tmul (ℛ R y)).tmul (ℛ R z)).convMul_apply,
        twoCocycleRHS_tmul σ.toLinearMap x (ℛ R y) (ℛ R z)]
      simp only [Coalgebra.Repr.tmul_index, Coalgebra.Repr.tmul_left, Coalgebra.Repr.tmul_right,
        Finset.sum_product, pR, LinearMap.comp_apply, TensorProduct.map_tmul,
        LinearEquiv.coe_coe, TensorProduct.assoc_tmul, TensorProduct.lid_tmul, smul_eq_mul, hφR]
      conv_lhs => rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun _ _ ↦ ?_
      conv_lhs => rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun _ _ ↦ ?_
      simp_rw [mul_assoc, mul_left_comm (Coalgebra.counit (R := R) _), ← Finset.mul_sum]
      congr 1
      simp_rw [← smul_eq_mul, ← map_smul, TensorProduct.smul_tmul', ← map_sum,
        ← TensorProduct.sum_tmul, Coalgebra.sum_counit_smul]
  let F : (K ⊗[R] K) ⊗[R] K →ₗ[R] K :=
    LinearMap.mul' R K ∘ₗ TensorProduct.map (LinearMap.mul' R K) LinearMap.id
  have hFR : LinearMap.mul' R K ∘ₗ φR.toLinearMap = F :=
    TensorProduct.ext_threefold fun _ _ _ ↦ (mul_assoc ..).symm
  have hEqL : mulMap σ ∘ₗ TensorProduct.map (mulMap σ) LinearMap.id =
      F ∘ₗ lSlice (twoCocycleLHS σ.toLinearMap) := by
    calc mulMap σ ∘ₗ TensorProduct.map (mulMap σ) LinearMap.id
        = LinearMap.mul' R K ∘ₗ (lSlice σ.toLinearMap ∘ₗ φL.toLinearMap) ∘ₗ
            TensorProduct.map (lSlice σ.toLinearMap) LinearMap.id := by
          rw [mulMap_def, ← LinearMap.comp_id (LinearMap.id (R := R) (M := K)),
            TensorProduct.map_comp]
          simp only [LinearMap.comp_assoc]; rfl
      _ = F ∘ₗ lSlice (σ.toLinearMap ∘ₗ φL.toLinearMap) ∘ₗ lSlice pL := by
          rw [lSlice_coalgHom φL σ.toLinearMap, hpL]; simp only [LinearMap.comp_assoc]; rfl
      _ = F ∘ₗ lSlice (twoCocycleLHS σ.toLinearMap) := by
          rw [lSlice_comp, hLHS]
  have hEqR : mulMap σ ∘ₗ TensorProduct.map LinearMap.id (mulMap σ) ∘ₗ
      (TensorProduct.assoc R K K K).toLinearMap =
      F ∘ₗ lSlice (twoCocycleRHS σ.toLinearMap) := by
    calc mulMap σ ∘ₗ TensorProduct.map LinearMap.id (mulMap σ) ∘ₗ
          (TensorProduct.assoc R K K K).toLinearMap
        = LinearMap.mul' R K ∘ₗ (lSlice σ.toLinearMap ∘ₗ φR.toLinearMap) ∘ₗ
            ((TensorProduct.assoc R K K K).symm.toLinearMap ∘ₗ
              TensorProduct.map LinearMap.id (lSlice σ.toLinearMap) ∘ₗ
                (TensorProduct.assoc R K K K).toLinearMap) := by
          refine TensorProduct.ext_threefold fun x y z ↦ ?_
          simp only [mulMap_def, LinearMap.comp_apply, LinearEquiv.coe_coe,
            TensorProduct.assoc_tmul, TensorProduct.map_tmul, LinearMap.id_apply]
          congr 2
          change _ = TensorProduct.map LinearMap.id (LinearMap.mul' R K)
            ((TensorProduct.assoc R K K K)
              ((TensorProduct.assoc R K K K).symm (x ⊗ₜ[R] lSlice σ.toLinearMap (y ⊗ₜ[R] z))))
          rw [LinearEquiv.apply_symm_apply]; rfl
      _ = (LinearMap.mul' R K ∘ₗ φR.toLinearMap) ∘ₗ
            (lSlice (σ.toLinearMap ∘ₗ φR.toLinearMap) ∘ₗ lSlice pR) := by
          rw [lSlice_coalgHom φR σ.toLinearMap, hpR]; simp only [LinearMap.comp_assoc]
      _ = F ∘ₗ lSlice (twoCocycleRHS σ.toLinearMap) := by
          rw [hFR, lSlice_comp, hRHS]
  have hAll : mulMap σ ∘ₗ TensorProduct.map (mulMap σ) LinearMap.id =
      mulMap σ ∘ₗ TensorProduct.map LinearMap.id (mulMap σ) ∘ₗ
        (TensorProduct.assoc R K K K).toLinearMap := by
    rw [hEqL, hEqR, σ.cocycle]
  exact LinearMap.congr_fun hAll ((a ⊗ₜ[R] b) ⊗ₜ[R] c)

noncomputable instance instRing : Ring (CleftDeform σ) where
  __ := instAddCommGroup σ
  one := (linearEquiv σ).symm 1
  mul x y := (linearEquiv σ).symm (mulMap σ (linearEquiv σ x ⊗ₜ[R] linearEquiv σ y))
  left_distrib a b c := by
    change mulMap σ (linearEquiv σ a ⊗ₜ[R] (linearEquiv σ b + linearEquiv σ c)) =
      mulMap σ (linearEquiv σ a ⊗ₜ[R] linearEquiv σ b) +
        mulMap σ (linearEquiv σ a ⊗ₜ[R] linearEquiv σ c)
    rw [TensorProduct.tmul_add, map_add]
  right_distrib a b c := by
    change mulMap σ ((linearEquiv σ a + linearEquiv σ b) ⊗ₜ[R] linearEquiv σ c) =
      mulMap σ (linearEquiv σ a ⊗ₜ[R] linearEquiv σ c) +
        mulMap σ (linearEquiv σ b ⊗ₜ[R] linearEquiv σ c)
    rw [TensorProduct.add_tmul, map_add]
  zero_mul a := by change mulMap σ (0 ⊗ₜ[R] linearEquiv σ a) = 0; simp
  mul_zero a := by change mulMap σ (linearEquiv σ a ⊗ₜ[R] 0) = 0; simp
  one_mul a := by exact mulMap_one_tmul σ (linearEquiv σ a)
  mul_one a := by exact mulMap_tmul_one σ (linearEquiv σ a)
  mul_assoc a b c := by exact mulMap_assoc σ (linearEquiv σ a) (linearEquiv σ b) (linearEquiv σ c)

noncomputable instance instAlgebra : Algebra R (CleftDeform σ) where
  smul r x := r • x
  algebraMap :=
    { toFun := fun r ↦ (linearEquiv σ).symm (algebraMap R K r)
      map_one' := map_one (algebraMap R K)
      map_mul' := fun r s ↦ by
        change algebraMap R K (r * s) = mulMap σ (algebraMap R K r ⊗ₜ[R] algebraMap R K s)
        rw [Algebra.algebraMap_eq_smul_one r, ← TensorProduct.smul_tmul', map_smul,
          mulMap_one_tmul, Algebra.smul_def, map_mul]
      map_zero' := map_zero (algebraMap R K)
      map_add' := fun r s ↦ map_add (algebraMap R K) r s }
  commutes' r x := by
    change mulMap σ (algebraMap R K r ⊗ₜ[R] linearEquiv σ x) =
      mulMap σ (linearEquiv σ x ⊗ₜ[R] algebraMap R K r)
    rw [Algebra.algebraMap_eq_smul_one, ← TensorProduct.smul_tmul', TensorProduct.tmul_smul,
      map_smul, map_smul, mulMap_one_tmul, mulMap_tmul_one]
  smul_def' r x := by
    change r • linearEquiv σ x = mulMap σ (algebraMap R K r ⊗ₜ[R] linearEquiv σ x)
    rw [Algebra.algebraMap_eq_smul_one, ← TensorProduct.smul_tmul', map_smul, mulMap_one_tmul]

@[simp, grind =] theorem linearEquiv_one : linearEquiv σ 1 = 1 := rfl

@[simp, grind =] theorem linearEquiv_mul (x y : CleftDeform σ) :
    linearEquiv σ (x * y) = mulMap σ (linearEquiv σ x ⊗ₜ[R] linearEquiv σ y) := rfl

private theorem transport_coassoc {A₁ A₂ A₃ AL AR : Type*}
    [AddCommGroup A₁] [Module R A₁] [AddCommGroup A₂] [Module R A₂]
    [AddCommGroup A₃] [Module R A₃] [AddCommGroup AL] [Module R AL]
    [AddCommGroup AR] [Module R AR]
    (e₁ : A₁ ≃ₗ[R] K) (e₂ : A₂ ≃ₗ[R] K) (e₃ : A₃ ≃ₗ[R] K)
    (eL : AL ≃ₗ[R] K) (eR : AR ≃ₗ[R] K) (k : K) :
    TensorProduct.assoc R A₁ A₂ A₃
      ((TensorProduct.map e₁.symm.toLinearMap e₂.symm.toLinearMap ∘ₗ
        Coalgebra.comul (R := R) (A := K) ∘ₗ eL.toLinearMap).rTensor A₃
        (TensorProduct.map eL.symm.toLinearMap e₃.symm.toLinearMap (Coalgebra.comul k))) =
      (TensorProduct.map e₂.symm.toLinearMap e₃.symm.toLinearMap ∘ₗ
        Coalgebra.comul (R := R) (A := K) ∘ₗ eR.toLinearMap).lTensor A₁
        (TensorProduct.map e₁.symm.toLinearMap eR.symm.toLinearMap (Coalgebra.comul k)) := by
  let e3 := TensorProduct.congr e₁ (TensorProduct.congr e₂ e₃)
  apply e3.injective
  have hL (w : K ⊗[R] K) : e3 (TensorProduct.assoc R A₁ A₂ A₃
      ((TensorProduct.map e₁.symm.toLinearMap e₂.symm.toLinearMap ∘ₗ
        Coalgebra.comul (R := R) (A := K) ∘ₗ eL.toLinearMap).rTensor A₃
        (TensorProduct.map eL.symm.toLinearMap e₃.symm.toLinearMap w))) =
      TensorProduct.assoc R K K K ((Coalgebra.comul (R := R) (A := K)).rTensor K w) := by
    induction w using TensorProduct.inductionOn with
    | add _ _ h₁ h₂ => simp only [map_add, h₁, h₂]
    | tmul a b =>
      simp only [TensorProduct.map_tmul, LinearEquiv.coe_toLinearMap, LinearMap.rTensor_tmul,
        LinearMap.comp_apply, LinearEquiv.apply_symm_apply]
      induction Coalgebra.comul (R := R) a using TensorProduct.inductionOn with
      | add _ _ h₁ h₂ => simp only [TensorProduct.add_tmul, map_add, h₁, h₂]
      | tmul _ _ => simp [e3]
  have hR (w : K ⊗[R] K) : e3 ((TensorProduct.map e₂.symm.toLinearMap e₃.symm.toLinearMap ∘ₗ
      Coalgebra.comul (R := R) (A := K) ∘ₗ eR.toLinearMap).lTensor A₁
      (TensorProduct.map e₁.symm.toLinearMap eR.symm.toLinearMap w)) =
      (Coalgebra.comul (R := R) (A := K)).lTensor K w := by
    induction w using TensorProduct.inductionOn with
    | add _ _ h₁ h₂ => simp only [map_add, h₁, h₂]
    | tmul a b =>
      simp only [TensorProduct.map_tmul, LinearEquiv.coe_toLinearMap, LinearMap.lTensor_tmul,
        LinearMap.comp_apply, LinearEquiv.apply_symm_apply]
      induction Coalgebra.comul (R := R) b using TensorProduct.inductionOn with
      | add _ _ h₁ h₂ => simp only [TensorProduct.tmul_add, map_add, h₁, h₂]
      | tmul _ _ => simp [e3]
  exact (hL _).trans ((Coalgebra.coassoc_apply (R := R) (A := K) k).trans (hR _).symm)

noncomputable instance instComodule : TauCeti.Comodule R K (CleftDeform σ) where
  coact := TensorProduct.map (linearEquiv σ).symm.toLinearMap LinearMap.id ∘ₗ
    Coalgebra.comul (R := R) (A := K) ∘ₗ (linearEquiv σ).toLinearMap
  coassoc := LinearMap.ext fun x ↦ by
    simpa only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.refl_symm,
      LinearEquiv.refl_toLinearMap, TensorProduct.map_id, LinearMap.id_comp, LinearMap.comp_id]
      using transport_coassoc (linearEquiv σ) (LinearEquiv.refl R K) (LinearEquiv.refl R K)
        (linearEquiv σ) (LinearEquiv.refl R K) (linearEquiv σ x)
  lTensor_counit_comp_coact := LinearMap.ext fun x ↦ by
    let e2 := TensorProduct.congr (linearEquiv σ) (LinearEquiv.refl R R)
    apply e2.injective
    have hL (w : K ⊗[R] K) : e2 ((Coalgebra.counit (R := R) (A := K)).lTensor (CleftDeform σ)
        (TensorProduct.map (linearEquiv σ).symm.toLinearMap LinearMap.id w)) =
        (Coalgebra.counit (R := R) (A := K)).lTensor K w := by
      induction w using TensorProduct.inductionOn with
      | add _ _ h₁ h₂ => simp only [map_add, h₁, h₂]
      | tmul _ _ => simp [e2]
    exact (hL _).trans ((Coalgebra.lTensor_counit_comul (R := R) (A := K) (linearEquiv σ x)).trans
      (by simp [e2]))

private theorem congr_coact (x : CleftDeform σ) :
    TensorProduct.congr (linearEquiv σ) (LinearEquiv.refl R K)
      (TauCeti.Comodule.coact (R := R) (C := K) x) =
      Coalgebra.comul (R := R) (linearEquiv σ x) := by
  change (TensorProduct.map (linearEquiv σ).toLinearMap LinearMap.id ∘ₗ
    TensorProduct.map (linearEquiv σ).symm.toLinearMap LinearMap.id)
      (Coalgebra.comul (R := R) (linearEquiv σ x)) = _
  rw [← TensorProduct.map_comp]; simp

noncomputable instance instComoduleAlgebra : TauCeti.ComoduleAlgebra R K (CleftDeform σ) where
  __ := instComodule σ
  coact_one := by
    let e := TensorProduct.congr (linearEquiv σ) (LinearEquiv.refl R K)
    apply e.injective
    rw [congr_coact, linearEquiv_one, Bialgebra.comul_one, Algebra.TensorProduct.one_def,
      Algebra.TensorProduct.one_def, TensorProduct.congr_tmul, linearEquiv_one,
      LinearEquiv.refl_apply]
  coact_mul x y := by
    let e := TensorProduct.congr (linearEquiv σ) (LinearEquiv.refl R K)
    apply e.injective
    have hmul : ∀ u v : CleftDeform σ ⊗[R] K,
        e (u * v) = TensorProduct.map (mulMap σ) (LinearMap.mul' R K)
          (TensorProduct.tensorTensorTensorComm R K K K K (e u ⊗ₜ[R] e v)) := by
      intro u v
      induction u using TensorProduct.inductionOn with
      | add _ _ h₁ h₂ => simp only [add_mul, map_add, TensorProduct.add_tmul, h₁, h₂]
      | tmul a₁ k₁ =>
        induction v using TensorProduct.inductionOn with
        | add _ _ h₁ h₂ => simp only [mul_add, map_add, TensorProduct.tmul_add, h₁, h₂]
        | tmul a₂ k₂ => simp [e, Algebra.TensorProduct.tmul_mul_tmul]
    rw [hmul, congr_coact, congr_coact, congr_coact, linearEquiv_mul, mulMap_def]
    have hcom := LinearMap.congr_fun
      (NormalizedOneCochain.mulCoalgHom (R := R) (K := K)).map_comp_comul
      (lSlice σ.toLinearMap (linearEquiv σ x ⊗ₜ[R] linearEquiv σ y))
    simp only [LinearMap.comp_apply, NormalizedOneCochain.mulCoalgHom_toLinearMap] at hcom
    change Coalgebra.comul (LinearMap.mul' R K
      (lSlice σ.toLinearMap (linearEquiv σ x ⊗ₜ[R] linearEquiv σ y))) =
      TensorProduct.map (mulMap σ) (LinearMap.mul' R K)
        (Coalgebra.comul (linearEquiv σ x ⊗ₜ[R] linearEquiv σ y))
    rw [← hcom, comul_lSlice, ← LinearMap.comp_apply, ← TensorProduct.map_comp, LinearMap.comp_id]
    rfl

noncomputable instance instLeftComodule :
    Coalgebra.LeftComodule R (CocycleDeform σ) (CleftDeform σ) where
  lcoact := TensorProduct.map (CocycleDeform.linearEquiv σ).symm.toLinearMap
    (linearEquiv σ).symm.toLinearMap ∘ₗ Coalgebra.comul (R := R) (A := K) ∘ₗ
    (linearEquiv σ).toLinearMap
  lcoassoc := LinearMap.ext fun x ↦ by
    have hΔ : Coalgebra.comul (R := R) (A := CocycleDeform σ) =
        TensorProduct.map (CocycleDeform.linearEquiv σ).symm.toLinearMap
          (CocycleDeform.linearEquiv σ).symm.toLinearMap ∘ₗ
        Coalgebra.comul (R := R) (A := K) ∘ₗ (CocycleDeform.linearEquiv σ).toLinearMap := rfl
    simpa only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, hΔ] using
      transport_coassoc (CocycleDeform.linearEquiv σ) (CocycleDeform.linearEquiv σ)
        (linearEquiv σ) (CocycleDeform.linearEquiv σ) (linearEquiv σ) (linearEquiv σ x)
  lcounit := LinearMap.ext fun x ↦ by
    let e2 := TensorProduct.congr (LinearEquiv.refl R R) (linearEquiv σ)
    apply e2.injective
    have hL (w : K ⊗[R] K) : e2 ((Coalgebra.counit (R := R) (A := CocycleDeform σ)).rTensor
        (CleftDeform σ) (TensorProduct.map (CocycleDeform.linearEquiv σ).symm.toLinearMap
          (linearEquiv σ).symm.toLinearMap w)) =
        (Coalgebra.counit (R := R) (A := K)).rTensor K w := by
      induction w using TensorProduct.inductionOn with
      | add _ _ h₁ h₂ => simp only [map_add, h₁, h₂]
      | tmul _ _ => simp [e2]
    exact (hL _).trans ((Coalgebra.rTensor_counit_comul (R := R) (A := K) (linearEquiv σ x)).trans
      (by simp [e2]))

private theorem congr_lcoact (x : CleftDeform σ) :
    TensorProduct.congr (CocycleDeform.linearEquiv σ) (linearEquiv σ)
      (Coalgebra.LeftComodule.lcoact (R := R) (C := CocycleDeform σ) x) =
      Coalgebra.comul (R := R) (linearEquiv σ x) := by
  change (TensorProduct.map (CocycleDeform.linearEquiv σ).toLinearMap (linearEquiv σ).toLinearMap ∘ₗ
    TensorProduct.map (CocycleDeform.linearEquiv σ).symm.toLinearMap
      (linearEquiv σ).symm.toLinearMap) (Coalgebra.comul (R := R) (linearEquiv σ x)) = _
  rw [← TensorProduct.map_comp]; simp

noncomputable instance instLeftComoduleAlgebra :
    Coalgebra.LeftComoduleAlgebra R (CocycleDeform σ) (CleftDeform σ) where
  __ := instLeftComodule σ
  lcoact_one := by
    let e := TensorProduct.congr (CocycleDeform.linearEquiv σ) (linearEquiv σ)
    apply e.injective
    have h1 : CocycleDeform.linearEquiv σ 1 = 1 := rfl
    rw [congr_lcoact, linearEquiv_one, Bialgebra.comul_one, Algebra.TensorProduct.one_def,
      Algebra.TensorProduct.one_def, TensorProduct.congr_tmul, h1, linearEquiv_one]
  lcoact_mul x y := by
    let e := TensorProduct.congr (CocycleDeform.linearEquiv σ) (linearEquiv σ)
    apply e.injective
    have hmul : ∀ u v : CocycleDeform σ ⊗[R] CleftDeform σ,
        e (u * v) = TensorProduct.map (CocycleDeform.deformedMulMap σ) (mulMap σ)
          (TensorProduct.tensorTensorTensorComm R K K K K (e u ⊗ₜ[R] e v)) := by
      intro u v
      induction u using TensorProduct.inductionOn with
      | add _ _ h₁ h₂ => simp only [add_mul, map_add, TensorProduct.add_tmul, h₁, h₂]
      | tmul a₁ k₁ =>
        induction v using TensorProduct.inductionOn with
        | add _ _ h₁ h₂ => simp only [mul_add, map_add, TensorProduct.tmul_add, h₁, h₂]
        | tmul a₂ k₂ => simp [e, Algebra.TensorProduct.tmul_mul_tmul]
    rw [hmul, congr_lcoact, congr_lcoact, congr_lcoact, linearEquiv_mul,
      TwoCocycle.deformedMulMap_eq_slices, mulMap_def]
    have hcom := LinearMap.congr_fun
      (NormalizedOneCochain.mulCoalgHom (R := R) (K := K)).map_comp_comul
      (lSlice σ.toLinearMap (linearEquiv σ x ⊗ₜ[R] linearEquiv σ y))
    simp only [LinearMap.comp_apply, NormalizedOneCochain.mulCoalgHom_toLinearMap] at hcom
    change Coalgebra.comul (LinearMap.mul' R K
      (lSlice σ.toLinearMap (linearEquiv σ x ⊗ₜ[R] linearEquiv σ y))) =
      TensorProduct.map (LinearMap.mul' R K ∘ₗ lSlice σ.toLinearMap ∘ₗ rSlice σ.inv)
        (LinearMap.mul' R K ∘ₗ lSlice σ.toLinearMap)
        (Coalgebra.comul (linearEquiv σ x ⊗ₜ[R] linearEquiv σ y))
    rw [← hcom, comul_lSlice]
    have hkey : TensorProduct.map (lSlice σ.toLinearMap) LinearMap.id
        (Coalgebra.comul (linearEquiv σ x ⊗ₜ[R] linearEquiv σ y)) =
        TensorProduct.map (lSlice σ.toLinearMap ∘ₗ rSlice σ.inv) (lSlice σ.toLinearMap)
          (Coalgebra.comul (linearEquiv σ x ⊗ₜ[R] linearEquiv σ y)) := by
      calc _ = TensorProduct.map (lSlice σ.toLinearMap) (lSlice σ.toLinearMap ∘ₗ lSlice σ.inv)
            (Coalgebra.comul (linearEquiv σ x ⊗ₜ[R] linearEquiv σ y)) := by
            rw [lSlice_comp, ofConv_eq_counit σ.inv_convMul]
            change _ = TensorProduct.map (lSlice σ.toLinearMap) (lSlice Coalgebra.counit) _
            rw [lSlice_counit]
        _ = (TensorProduct.map (lSlice σ.toLinearMap) (lSlice σ.toLinearMap) ∘ₗ
              TensorProduct.map LinearMap.id (lSlice σ.inv))
              (Coalgebra.comul (linearEquiv σ x ⊗ₜ[R] linearEquiv σ y)) := by
            rw [← TensorProduct.map_comp, LinearMap.comp_id]
        _ = _ := by
            rw [LinearMap.comp_apply, ← rSlice_left_eq_lSlice_right, ← LinearMap.comp_apply,
              ← TensorProduct.map_comp, LinearMap.comp_id]
    rw [hkey, ← LinearMap.comp_apply, ← TensorProduct.map_comp, ← LinearMap.comp_assoc]

noncomputable instance instBicomoduleAlgebra :
    Coalgebra.BicomoduleAlgebra R (CocycleDeform σ) K (CleftDeform σ) where
  bicomodule_compat := LinearMap.ext fun x ↦ by
    have hco : TauCeti.Comodule.coact (R := R) (C := K) (M := CleftDeform σ) =
        TensorProduct.map (linearEquiv σ).symm.toLinearMap LinearMap.id ∘ₗ
          Coalgebra.comul (R := R) (A := K) ∘ₗ (linearEquiv σ).toLinearMap := rfl
    have hlco : Coalgebra.LeftComodule.lcoact (R := R) (C := CocycleDeform σ) (M := CleftDeform σ) =
        TensorProduct.map (CocycleDeform.linearEquiv σ).symm.toLinearMap
          (linearEquiv σ).symm.toLinearMap ∘ₗ
          Coalgebra.comul (R := R) (A := K) ∘ₗ (linearEquiv σ).toLinearMap := rfl
    simpa only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.refl_symm,
      LinearEquiv.refl_toLinearMap, hco, hlco] using
      transport_coassoc (CocycleDeform.linearEquiv σ) (linearEquiv σ) (LinearEquiv.refl R K)
        (linearEquiv σ) (linearEquiv σ) (linearEquiv σ x)

@[simp] theorem coinvariants_eq_bot :
    TauCeti.ComoduleAlgebra.coinvariants R K (CleftDeform σ) = ⊥ := by
  ext x; rw [TauCeti.ComoduleAlgebra.mem_coinvariants, Algebra.mem_bot]
  refine ⟨fun hx ↦ ⟨Coalgebra.counit (R := R) (linearEquiv σ x), ?_⟩,
    by rintro ⟨r, rfl⟩; simp [TauCeti.ComoduleAlgebra.coact_algebraMap]⟩
  have hx' := congrArg (TensorProduct.congr (linearEquiv σ) (LinearEquiv.refl R K)) hx
  rw [congr_coact, TensorProduct.congr_tmul, LinearEquiv.refl_apply] at hx'
  have hc := congrArg ((TensorProduct.lid R K).toLinearMap ∘ₗ
    (Coalgebra.counit (R := R) (A := K)).rTensor K) hx'
  apply (linearEquiv σ).injective
  simpa only [LinearMap.comp_apply, LinearEquiv.coe_coe, Coalgebra.rTensor_counit_comul,
    LinearMap.rTensor_tmul, TensorProduct.lid_tmul, one_smul, Algebra.algebraMap_eq_smul_one,
    map_smul, linearEquiv_one] using hc.symm

@[simp] theorem leftCoinvariants_eq_bot :
    Coalgebra.LeftComoduleAlgebra.leftCoinvariants R (CocycleDeform σ) (CleftDeform σ) = ⊥ := by
  ext x; rw [Coalgebra.LeftComoduleAlgebra.mem_leftCoinvariants, Algebra.mem_bot]
  refine ⟨fun hx ↦ ⟨Coalgebra.counit (R := R) (linearEquiv σ x), ?_⟩,
    by rintro ⟨r, rfl⟩; simp [Coalgebra.LeftComoduleAlgebra.lcoact_algebraMap]⟩
  have hx' := congrArg (TensorProduct.congr (CocycleDeform.linearEquiv σ) (linearEquiv σ)) hx
  have h1 : CocycleDeform.linearEquiv σ 1 = 1 := rfl
  rw [congr_lcoact, TensorProduct.congr_tmul, h1] at hx'
  have hc := congrArg ((TensorProduct.rid R K).toLinearMap ∘ₗ
    (Coalgebra.counit (R := R) (A := K)).lTensor K) hx'
  apply (linearEquiv σ).injective
  simpa only [LinearMap.comp_apply, LinearEquiv.coe_coe, Coalgebra.lTensor_counit_comul,
    LinearMap.lTensor_tmul, TensorProduct.rid_tmul, one_smul, Algebra.algebraMap_eq_smul_one,
    map_smul, linearEquiv_one] using hc.symm
end Bialg
end CleftDeform
end HopfAlgebra

end

public section

namespace TauCeti.ComoduleAlgebra
/-- A normalized convolution-invertible right $K$-colinear **cleaving map** $\Phi \colon K \to A$
for a right $K$-comodule algebra $A$. -/
@[ext] structure CleavingMap (R K A : Type*) [CommRing R] [Ring K] [Bialgebra R K]
    [Ring A] [Algebra R A] [ComoduleAlgebra R K A] where
  /-- Underlying right $K$-colinear map $\Phi \colon K \to A$. -/
  toComoduleHom : Comodule.Hom R K K A
  /-- Explicit convolution inverse $\Phi^{-1} \colon K \to_R A$. -/
  inv : K →ₗ[R] A
  /-- Right convolution inverse law $\Phi * \Phi^{-1} = \eta_A \circ \varepsilon_K$. -/
  convMul_inv : WithConv.toConv toComoduleHom.toLinearMap * WithConv.toConv inv = 1
  /-- Left convolution inverse law $\Phi^{-1} * \Phi = \eta_A \circ \varepsilon_K$. -/
  inv_convMul : WithConv.toConv inv * WithConv.toConv toComoduleHom.toLinearMap = 1
  /-- Unit normalization $\Phi(1_K) = 1_A$. -/
  map_one : toComoduleHom 1 = 1

namespace CleavingMap
variable {R K A : Type*} [CommRing R] [Ring K] [HopfAlgebra R K]
  [Ring A] [Algebra R A] [ComoduleAlgebra R K A]

instance : FunLike (CleavingMap R K A) K A where
  coe Φ := Φ.toComoduleHom
  coe_injective Φ₁ Φ₂ h := by
    have hlin : Φ₁.toComoduleHom = Φ₂.toComoduleHom :=
      Comodule.Hom.ext (fun x ↦ congr_fun h x)
    have hinv : Φ₁.inv = Φ₂.inv := WithConv.toConv_injective <|
      left_inv_eq_right_inv (hlin ▸ Φ₁.inv_convMul) Φ₂.convMul_inv
    cases Φ₁; cases Φ₂; simp only at hlin hinv; subst hlin; subst hinv; rfl

@[simp, grind =] theorem coe_toComoduleHom (Φ : CleavingMap R K A) : ⇑Φ.toComoduleHom = Φ := rfl

@[simp, grind =] theorem apply_one (Φ : CleavingMap R K A) : Φ 1 = 1 := Φ.map_one

@[simp, grind =] theorem inv_one (Φ : CleavingMap R K A) : Φ.inv 1 = 1 := by
  let h1 : Coalgebra.Repr R (1 : K) Unit :=
    ⟨{()}, fun _ ↦ 1, fun _ ↦ 1, by simp [Bialgebra.comul_one, Algebra.TensorProduct.one_def]⟩
  have h := congrArg (fun f : WithConv (K →ₗ[R] A) ↦ f.ofConv 1) Φ.convMul_inv
  rw [h1.convMul_apply] at h; simpa [h1, Φ.map_one] using h

/-- Existence of a `CleavingMap` implies `IsCleft`. -/
theorem toIsCleft (Φ : CleavingMap R K A) : IsCleft R K A :=
  (isCleft_iff R K A).mpr
    ⟨Φ.toComoduleHom, ⟨⟨WithConv.toConv Φ.toComoduleHom.toLinearMap, WithConv.toConv Φ.inv,
      Φ.convMul_inv, Φ.inv_convMul⟩, rfl⟩⟩

omit [ComoduleAlgebra R K A] in
private theorem incR_convMul_invAntipode (ψ : K →ₗ[R] A) :
    let incR := (Algebra.TensorProduct.includeRight (R := R) (A := A) (B := K)).toLinearMap
    let rhs : K →ₗ[R] A ⊗[R] K := TensorProduct.map ψ (HopfAlgebra.antipode R) ∘ₗ
      (TensorProduct.comm R K K).toLinearMap ∘ₗ Coalgebra.comul
    (WithConv.toConv incR * WithConv.toConv rhs).ofConv =
      (Algebra.TensorProduct.includeLeft (R := R) (S := R) (A := A) (B := K)).toLinearMap ∘ₗ ψ := by
  intro incR rhs; ext y; rw [(ℛ R y).convMul_apply]
  let T : K ⊗[R] (K ⊗[R] K) →ₗ[R] A ⊗[R] K := (TensorProduct.comm R K A).toLinearMap ∘ₗ
    TensorProduct.map
      (LinearMap.mul' R K ∘ₗ TensorProduct.map LinearMap.id (HopfAlgebra.antipode R)) ψ ∘ₗ
    (TensorProduct.assoc R K K K).symm.toLinearMap
  have h1 : ∑ i ∈ (ℛ R y).index, incR ((ℛ R y).left i) * rhs ((ℛ R y).right i) =
      ∑ i ∈ (ℛ R y).index, ∑ j ∈ (ℛ R ((ℛ R y).right i)).index,
        T (((ℛ R y).left i) ⊗ₜ[R] (((ℛ R ((ℛ R y).right i)).left j) ⊗ₜ[R]
          ((ℛ R ((ℛ R y).right i)).right j))) :=
    Finset.sum_congr rfl fun i _ ↦ by
      simp only [incR, rhs, LinearMap.comp_apply, ← (ℛ R ((ℛ R y).right i)).eq, map_sum,
        Finset.mul_sum, T]
      exact Finset.sum_congr rfl fun _ _ ↦ by simp [Algebra.TensorProduct.tmul_mul_tmul]
  rw [h1, ← HopfAlgebra.sum_coassoc T y]
  have hS (u : K) :
      ∑ j ∈ (ℛ R u).index, (ℛ R u).left j * HopfAlgebra.antipode R ((ℛ R u).right j) =
      algebraMap R K (Coalgebra.counit u) := by
    simpa [← (ℛ R u).eq, map_sum] using HopfAlgebra.mul_antipode_lTensor_comul_apply (R := R) u
  simp only [T, LinearMap.comp_apply, LinearEquiv.coe_coe, TensorProduct.assoc_symm_tmul,
    TensorProduct.map_tmul, LinearMap.mul'_apply, LinearMap.id_apply, TensorProduct.comm_tmul,
    ← TensorProduct.tmul_sum, hS, Algebra.algebraMap_eq_smul_one]
  simp_rw [← TensorProduct.smul_tmul, ← map_smul, ← TensorProduct.sum_tmul, ← map_sum,
    Coalgebra.sum_counit_smul]
  rfl

/-- Anti-colinearity of $\Phi^{-1}$:
$\rho(\Phi^{-1}(x)) = \sum \Phi^{-1}(x_{(2)}) \otimes S(x_{(1)})$. -/
theorem coact_inv (Φ : CleavingMap R K A) (x : K) :
    Comodule.coact (R := R) (C := K) (Φ.inv x) =
      TensorProduct.map Φ.inv (HopfAlgebra.antipode R)
        (TensorProduct.comm R K K (Coalgebra.comul x)) := by
  let ρ := (coactAlgHom R K A).convPostcomp (C := K)
  let incL := (Algebra.TensorProduct.includeLeft (R := R) (S := R) (A := A) (B := K)).toLinearMap
  let incR := (Algebra.TensorProduct.includeRight (R := R) (A := A) (B := K)).toLinearMap
  let rhs : K →ₗ[R] A ⊗[R] K := TensorProduct.map Φ.inv (HopfAlgebra.antipode R) ∘ₗ
    (TensorProduct.comm R K K).toLinearMap ∘ₗ Coalgebra.comul
  have hco : ρ (WithConv.toConv Φ.toComoduleHom.toLinearMap) =
      WithConv.toConv (incL ∘ₗ Φ.toComoduleHom.toLinearMap) * WithConv.toConv incR := by
    apply WithConv.ext; ext y
    rw [AlgHom.convPostcomp_apply_ofConv, LinearMap.comp_apply, toLinearMap_coactAlgHom,
      (ℛ R y).convMul_apply]
    change Comodule.coact (R := R) (C := K) (Φ.toComoduleHom y) = _
    rw [← Φ.toComoduleHom.map_coact_apply y]
    change TensorProduct.map Φ.toComoduleHom.toLinearMap LinearMap.id (Coalgebra.comul y) = _
    rw [← (ℛ R y).eq, map_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by simp [incL, incR, Algebra.TensorProduct.tmul_mul_tmul]
  have hR : ρ (WithConv.toConv Φ.toComoduleHom.toLinearMap) * WithConv.toConv rhs = 1 := by
    rw [hco, mul_assoc, WithConv.ofConv_injective (incR_convMul_invAntipode Φ.inv)]
    change (Algebra.TensorProduct.includeLeft (R := R) (S := R) (A := A) (B := K)).convPostcomp
      (C := K) (WithConv.toConv Φ.toComoduleHom.toLinearMap) *
      (Algebra.TensorProduct.includeLeft (R := R) (S := R) (A := A) (B := K)).convPostcomp
      (C := K) (WithConv.toConv Φ.inv) = 1
    rw [← map_mul, Φ.convMul_inv, _root_.map_one]
  have hL : ρ (WithConv.toConv Φ.inv) * ρ (WithConv.toConv Φ.toComoduleHom.toLinearMap) = 1 := by
    rw [← map_mul, Φ.inv_convMul, _root_.map_one]
  have heq : ρ (WithConv.toConv Φ.inv) = WithConv.toConv rhs := by
    rw [← mul_one (ρ (WithConv.toConv Φ.inv)), ← hR, ← mul_assoc, hL, one_mul]
  have hx := LinearMap.congr_fun (congrArg WithConv.ofConv heq) x
  simpa only [ρ, rhs, AlgHom.convPostcomp_apply_ofConv, LinearMap.comp_apply,
    toLinearMap_coactAlgHom, LinearEquiv.coe_coe] using hx

/-- Coinvariant projection $q_\Phi(a) = \sum a_{(0)}\,\Phi^{-1}(a_{(1)}) \in A^{\mathrm{co}\,K}$. -/
@[expose] noncomputable def coinvProj (Φ : CleavingMap R K A) : A →ₗ[R] A :=
  LinearMap.mul' R A ∘ₗ TensorProduct.map LinearMap.id Φ.inv ∘ₗ Comodule.coact (R := R) (C := K)

theorem coinvProj_def (Φ : CleavingMap R K A) :
    Φ.coinvProj =
      LinearMap.mul' R A ∘ₗ TensorProduct.map LinearMap.id Φ.inv ∘ₗ
        Comodule.coact (R := R) (C := K) := rfl

theorem coinvProj_mem_coinvariants (Φ : CleavingMap R K A) (a : A) :
    Φ.coinvProj a ∈ coinvariants R K A := by
  rw [mem_coinvariants]
  let incR := (Algebra.TensorProduct.includeRight (R := R) (A := A) (B := K)).toLinearMap
  let rhs : K →ₗ[R] A ⊗[R] K := TensorProduct.map Φ.inv (HopfAlgebra.antipode R) ∘ₗ
    (TensorProduct.comm R K K).toLinearMap ∘ₗ Coalgebra.comul
  let M : (A ⊗[R] K) ⊗[R] K →ₗ[R] A ⊗[R] K :=
    LinearMap.mul' R (A ⊗[R] K) ∘ₗ TensorProduct.map LinearMap.id rhs
  have h1 : Comodule.coact (R := R) (C := K) (Φ.coinvProj a) =
      M ((Comodule.coact (R := R) (C := K)).rTensor K (Comodule.coact a)) := by
    simp only [coinvProj, LinearMap.comp_apply]
    induction Comodule.coact (R := R) (C := K) a using TensorProduct.inductionOn with
    | add u v hu hv => simp only [map_add, hu, hv]
    | tmul a₀ k =>
      change Comodule.coact (R := R) (C := K) (a₀ * Φ.inv k) = _
      rw [ComoduleAlgebra.coact_mul, Φ.coact_inv]; rfl
  have h2 : M ((Comodule.coact (R := R) (C := K)).rTensor K (Comodule.coact a)) =
      M ((TensorProduct.assoc R A K K).symm (Coalgebra.comul.lTensor A (Comodule.coact a))) := by
    rw [← Comodule.coassoc_apply]
    simp only [LinearEquiv.symm_apply_apply]
  have h3 (w : A ⊗[R] K) :
      M ((TensorProduct.assoc R A K K).symm (Coalgebra.comul.lTensor A w)) =
        LinearMap.mul' R A (TensorProduct.map LinearMap.id Φ.inv w) ⊗ₜ[R] (1 : K) := by
    induction w using TensorProduct.inductionOn with
    | add u v hu hv => simp only [map_add, TensorProduct.add_tmul, hu, hv]
    | tmul a₀ k =>
      rw [LinearMap.lTensor_tmul, ← (ℛ R k).eq, TensorProduct.tmul_sum, map_sum, map_sum]
      have hk := LinearMap.congr_fun (incR_convMul_invAntipode Φ.inv) k
      rw [(ℛ R k).convMul_apply] at hk
      have hmul : ∑ i ∈ (ℛ R k).index, M ((TensorProduct.assoc R A K K).symm
          (a₀ ⊗ₜ[R] ((ℛ R k).left i ⊗ₜ[R] (ℛ R k).right i))) =
          (a₀ ⊗ₜ[R] (1 : K)) *
            ∑ i ∈ (ℛ R k).index, incR ((ℛ R k).left i) * rhs ((ℛ R k).right i) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ ↦ by
          simp [M, incR, ← mul_assoc, Algebra.TensorProduct.tmul_mul_tmul]
      rw [hmul, hk]; simp [Algebra.TensorProduct.tmul_mul_tmul]
  rw [h1, h2, h3]; rfl

private theorem coinvProj_mul_apply (Φ : CleavingMap R K A) (a : A) :
    LinearMap.mul' R A (TensorProduct.map Φ.coinvProj Φ.toComoduleHom.toLinearMap
      (Comodule.coact a)) = a := by
  let N : (A ⊗[R] K) ⊗[R] K →ₗ[R] A := LinearMap.mul' R A ∘ₗ
    TensorProduct.map (LinearMap.mul' R A ∘ₗ TensorProduct.map LinearMap.id Φ.inv)
      Φ.toComoduleHom.toLinearMap
  have h1 : LinearMap.mul' R A (TensorProduct.map Φ.coinvProj Φ.toComoduleHom.toLinearMap
      (Comodule.coact a)) =
      N ((Comodule.coact (R := R) (C := K)).rTensor K (Comodule.coact a)) := by
    induction Comodule.coact (R := R) (C := K) a using TensorProduct.inductionOn with
    | add u v hu hv => simp only [map_add, hu, hv]
    | tmul _ _ => rfl
  have h2 (w : A ⊗[R] K) : N ((TensorProduct.assoc R A K K).symm ((Coalgebra.comul).lTensor A w)) =
      LinearMap.mul' R A (TensorProduct.map LinearMap.id
        (WithConv.toConv Φ.inv * WithConv.toConv Φ.toComoduleHom.toLinearMap).ofConv w) := by
    induction w using TensorProduct.inductionOn with
    | add u v hu hv => simp only [map_add, hu, hv]
    | tmul a₀ k =>
      rw [LinearMap.lTensor_tmul, ← (ℛ R k).eq, TensorProduct.tmul_sum, map_sum, map_sum,
        TensorProduct.map_tmul, (ℛ R k).convMul_apply, LinearMap.id_apply, LinearMap.mul'_apply,
        Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ mul_assoc ..
  have h1' : N ((Comodule.coact (R := R) (C := K)).rTensor K (Comodule.coact a)) =
      N ((TensorProduct.assoc R A K K).symm (Coalgebra.comul.lTensor A (Comodule.coact a))) := by
    rw [← Comodule.coassoc_apply]; simp only [LinearEquiv.symm_apply_apply]
  rw [h1, h1', h2, Φ.inv_convMul]
  have hc := LinearMap.congr_fun (Comodule.lTensor_counit_comp_coact (R := R) (C := K) (M := A)) a
  simp only [LinearMap.comp_apply] at hc
  have h3 (u : A ⊗[R] K) : LinearMap.mul' R A (TensorProduct.map LinearMap.id
      ((1 : WithConv (K →ₗ[R] A)).ofConv) u) =
      LinearMap.mul' R A (TensorProduct.map LinearMap.id (Algebra.linearMap R A)
        ((Coalgebra.counit (R := R)).lTensor A u)) := by
    induction u using TensorProduct.inductionOn with
    | add u v hu hv => simp only [map_add, hu, hv]
    | tmul _ _ => rfl
  rw [h3, hc]; simp

section Measuring
variable (Φ : CleavingMap R K A) (hcoinv : coinvariants R K A = ⊥)
  (hinj : Function.Injective (algebraMap R A))

private noncomputable def liftScalar {X : Type*} [AddCommGroup X] [Module R X]
    (f : X →ₗ[R] A) (hf : ∀ x, f x ∈ coinvariants R K A) : X →ₗ[R] R :=
  (LinearEquiv.ofInjective (Algebra.linearMap R A) hinj).symm.toLinearMap ∘ₗ
    f.codRestrict (LinearMap.range (Algebra.linearMap R A)) fun x ↦ by
      have hx := hf x; rwa [hcoinv, Algebra.mem_bot] at hx

private theorem algebraMap_liftScalar {X : Type*} [AddCommGroup X] [Module R X]
    (f : X →ₗ[R] A) (hf : ∀ x, f x ∈ coinvariants R K A) (x : X) :
    algebraMap R A (liftScalar hcoinv hinj f hf x) = f x := by
  let e := LinearEquiv.ofInjective (Algebra.linearMap R A) hinj
  change (e (e.symm ⟨f x, _⟩)).1 = f x; simp

private noncomputable def mulPhi : K ⊗[R] K →ₗ[R] A :=
  LinearMap.mul' R A ∘ₗ TensorProduct.map Φ.toComoduleHom.toLinearMap Φ.toComoduleHom.toLinearMap

private noncomputable def invPairPhi : K ⊗[R] K →ₗ[R] A :=
  LinearMap.mul' R A ∘ₗ (TensorProduct.comm R A A).toLinearMap ∘ₗ TensorProduct.map Φ.inv Φ.inv

private noncomputable def rawMeasuring : K ⊗[R] K →ₗ[R] A :=
  (WithConv.toConv (mulPhi Φ) * WithConv.toConv (Φ.inv ∘ₗ LinearMap.mul' R K)).ofConv

private noncomputable def rawMeasuringInv : K ⊗[R] K →ₗ[R] A :=
  (WithConv.toConv (Φ.toComoduleHom.toLinearMap ∘ₗ LinearMap.mul' R K) *
    WithConv.toConv (invPairPhi Φ)).ofConv

omit [ComoduleAlgebra R K A] in
private theorem convMul_pair_cancel {f g : K →ₗ[R] A}
    (hfg : WithConv.toConv f * WithConv.toConv g = 1) :
    WithConv.toConv (LinearMap.mul' R A ∘ₗ TensorProduct.map f f) *
      WithConv.toConv (LinearMap.mul' R A ∘ₗ (TensorProduct.comm R A A).toLinearMap ∘ₗ
        TensorProduct.map g g) = 1 := by
  apply WithConv.ext; refine TensorProduct.ext' fun x y ↦ ?_
  rw [((ℛ R x).tmul (ℛ R y)).convMul_apply]
  simp only [Coalgebra.Repr.tmul_index, Coalgebra.Repr.tmul_left, Coalgebra.Repr.tmul_right,
    Finset.sum_product, LinearMap.comp_apply, TensorProduct.map_tmul, LinearEquiv.coe_coe,
    TensorProduct.comm_tmul, LinearMap.mul'_apply]
  have hc (z : K) : ∑ i ∈ (ℛ R z).index, f ((ℛ R z).left i) * g ((ℛ R z).right i) =
      algebraMap R A (Coalgebra.counit z) := by
    simpa [(ℛ R z).convMul_apply] using LinearMap.congr_fun (congrArg WithConv.ofConv hfg) z
  calc _ = ∑ i ∈ (ℛ R x).index, f ((ℛ R x).left i) *
          (∑ j ∈ (ℛ R y).index, f ((ℛ R y).left j) * g ((ℛ R y).right j)) *
          g ((ℛ R x).right i) :=
        Finset.sum_congr rfl fun _ _ ↦ by simp only [Finset.mul_sum, Finset.sum_mul, mul_assoc]
    _ = algebraMap R A (Coalgebra.counit (R := R) (x ⊗ₜ[R] y)) := by
        simp_rw [hc y, ← Algebra.commutes _ (f _), mul_assoc, ← Finset.mul_sum, hc x, ← map_mul,
          TensorProduct.counit_tmul, smul_eq_mul]

private theorem rawMeasuring_convMul_inv :
    WithConv.toConv (rawMeasuring Φ) * WithConv.toConv (rawMeasuringInv Φ) = 1 ∧
      WithConv.toConv (rawMeasuringInv Φ) * WithConv.toConv (rawMeasuring Φ) = 1 := by
  let mCo := (HopfAlgebra.NormalizedOneCochain.mulCoalgHom (R := R) (K := K)).convPrecomp (A := A)
  have hm1 : WithConv.toConv (Φ.inv ∘ₗ LinearMap.mul' R K) *
      WithConv.toConv (Φ.toComoduleHom.toLinearMap ∘ₗ LinearMap.mul' R K) = 1 := by
    change mCo (WithConv.toConv Φ.inv) * mCo (WithConv.toConv Φ.toComoduleHom.toLinearMap) = 1
    rw [← map_mul, Φ.inv_convMul, _root_.map_one]
  have hm2 : WithConv.toConv (Φ.toComoduleHom.toLinearMap ∘ₗ LinearMap.mul' R K) *
      WithConv.toConv (Φ.inv ∘ₗ LinearMap.mul' R K) = 1 := by
    change mCo (WithConv.toConv Φ.toComoduleHom.toLinearMap) * mCo (WithConv.toConv Φ.inv) = 1
    rw [← map_mul, Φ.convMul_inv, _root_.map_one]
  have hp1 : WithConv.toConv (mulPhi Φ) * WithConv.toConv (invPairPhi Φ) = 1 :=
    convMul_pair_cancel Φ.convMul_inv
  have hp2 : WithConv.toConv (invPairPhi Φ) * WithConv.toConv (mulPhi Φ) = 1 := by
    let sw : K ⊗[R] K ≃ₗc[R] K ⊗[R] K :=
      { TensorProduct.comm R K K with
        counit_comp := TensorProduct.ext' fun x y ↦ by simp [TensorProduct.counit_tmul, mul_comm]
        map_comp_comul := TensorProduct.ext' fun x y ↦ by
          simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, TensorProduct.comm_tmul]
          rw [← ((ℛ R x).tmul (ℛ R y)).eq, ← ((ℛ R y).tmul (ℛ R x)).eq, map_sum]
          simp only [Coalgebra.Repr.tmul_index, Coalgebra.Repr.tmul_left, Coalgebra.Repr.tmul_right,
            Finset.sum_product]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ rfl }
    have hsw := sw.toCoalgHom.convPrecomp.map_mul
      (WithConv.toConv (LinearMap.mul' R A ∘ₗ TensorProduct.map Φ.inv Φ.inv))
      (WithConv.toConv (LinearMap.mul' R A ∘ₗ (TensorProduct.comm R A A).toLinearMap ∘ₗ
        TensorProduct.map Φ.toComoduleHom.toLinearMap Φ.toComoduleHom.toLinearMap))
    have heq1 : sw.toCoalgHom.convPrecomp
        (WithConv.toConv (LinearMap.mul' R A ∘ₗ TensorProduct.map Φ.inv Φ.inv)) =
        WithConv.toConv (invPairPhi Φ) := WithConv.ext <| TensorProduct.ext' fun _ _ ↦ rfl
    have heq2 : sw.toCoalgHom.convPrecomp
        (WithConv.toConv (LinearMap.mul' R A ∘ₗ (TensorProduct.comm R A A).toLinearMap ∘ₗ
          TensorProduct.map Φ.toComoduleHom.toLinearMap Φ.toComoduleHom.toLinearMap)) =
        WithConv.toConv (mulPhi Φ) := WithConv.ext <| TensorProduct.ext' fun _ _ ↦ rfl
    rw [← heq1, ← heq2]
    exact hsw.symm.trans (by rw [convMul_pair_cancel Φ.inv_convMul, _root_.map_one])
  exact ⟨by change (WithConv.toConv (mulPhi Φ) * _) * (_ * WithConv.toConv (invPairPhi Φ)) = 1
            rw [mul_assoc, ← mul_assoc (WithConv.toConv (Φ.inv ∘ₗ _)), hm1, one_mul, hp1],
         by change (_ * WithConv.toConv (invPairPhi Φ)) * (WithConv.toConv (mulPhi Φ) * _) = 1
            rw [mul_assoc, ← mul_assoc (WithConv.toConv (invPairPhi Φ)), hp2, one_mul, hm2]⟩

private theorem rawMeasuring_coact_eq :
    (coactAlgHom R K A).convPostcomp (WithConv.toConv (rawMeasuring Φ)) =
      (Algebra.TensorProduct.includeLeft (R := R) (S := R) (A := A) (B := K)).convPostcomp
        (WithConv.toConv (rawMeasuring Φ)) := by
  let incL := (Algebra.TensorProduct.includeLeft (R := R) (S := R) (A := A) (B := K)).toLinearMap
  let incR := (Algebra.TensorProduct.includeRight (R := R) (A := A) (B := K)).toLinearMap
  let rhs : K →ₗ[R] A ⊗[R] K := TensorProduct.map Φ.inv (HopfAlgebra.antipode R) ∘ₗ
    (TensorProduct.comm R K K).toLinearMap ∘ₗ Coalgebra.comul
  have h1 : (coactAlgHom R K A).convPostcomp (WithConv.toConv (mulPhi Φ)) =
      WithConv.toConv (incL ∘ₗ mulPhi Φ) * WithConv.toConv (incR ∘ₗ LinearMap.mul' R K) := by
    apply WithConv.ext; refine TensorProduct.ext' fun x y ↦ ?_
    rw [AlgHom.convPostcomp_apply_ofConv, LinearMap.comp_apply, toLinearMap_coactAlgHom,
      ((ℛ R x).tmul (ℛ R y)).convMul_apply]
    change Comodule.coact (R := R) (C := K) (Φ.toComoduleHom x * Φ.toComoduleHom y) = _
    rw [coact_mul, ← Φ.toComoduleHom.map_coact_apply x, ← Φ.toComoduleHom.map_coact_apply y]
    change TensorProduct.map Φ.toComoduleHom.toLinearMap LinearMap.id (Coalgebra.comul x) *
        TensorProduct.map Φ.toComoduleHom.toLinearMap LinearMap.id (Coalgebra.comul y) = _
    rw [← (ℛ R x).eq, ← (ℛ R y).eq, map_sum, map_sum, Finset.sum_mul]
    simp only [Coalgebra.Repr.tmul_index, Coalgebra.Repr.tmul_left, Coalgebra.Repr.tmul_right,
      Finset.sum_product, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by
      simp [incL, incR, mulPhi, Algebra.TensorProduct.tmul_mul_tmul]
  have h2 : (coactAlgHom R K A).convPostcomp (WithConv.toConv (Φ.inv ∘ₗ LinearMap.mul' R K)) =
      WithConv.toConv (rhs ∘ₗ LinearMap.mul' R K) :=
    WithConv.ext <| TensorProduct.ext' fun x y ↦ by
      simpa only [AlgHom.convPostcomp_apply_ofConv, LinearMap.comp_apply, toLinearMap_coactAlgHom,
        LinearMap.mul'_apply, rhs, LinearEquiv.coe_coe] using Φ.coact_inv (x * y)
  have h3 : WithConv.toConv (incR ∘ₗ LinearMap.mul' R K) *
      WithConv.toConv (rhs ∘ₗ LinearMap.mul' R K) =
      WithConv.toConv (incL ∘ₗ Φ.inv ∘ₗ LinearMap.mul' R K) :=
    ((HopfAlgebra.NormalizedOneCochain.mulCoalgHom (R := R) (K := K)).convPrecomp.map_mul
      (WithConv.toConv incR) (WithConv.toConv rhs)).symm.trans
      (congrArg _ (WithConv.ofConv_injective (incR_convMul_invAntipode Φ.inv)))
  change (coactAlgHom R K A).convPostcomp (WithConv.toConv (mulPhi Φ) * _) = _
  rw [map_mul, h1, h2, mul_assoc, h3]
  exact ((Algebra.TensorProduct.includeLeft (R := R) (S := R) (A := A) (B := K)).convPostcomp
    |>.map_mul (WithConv.toConv (mulPhi Φ))
      (WithConv.toConv (Φ.inv ∘ₗ LinearMap.mul' R K))).symm

private theorem rawMeasuring_mem (z : K ⊗[R] K) : rawMeasuring Φ z ∈ coinvariants R K A := by
  rw [mem_coinvariants]
  have h := LinearMap.congr_fun (congrArg WithConv.ofConv (rawMeasuring_coact_eq Φ)) z
  simpa only [AlgHom.convPostcomp_apply_ofConv, LinearMap.comp_apply, toLinearMap_coactAlgHom,
    AlgHom.toLinearMap_apply, Algebra.TensorProduct.includeLeft_apply] using h

private theorem rawMeasuringInv_mem (z : K ⊗[R] K) : rawMeasuringInv Φ z ∈ coinvariants R K A := by
  let ρ := (coactAlgHom R K A).convPostcomp (C := K ⊗[R] K)
  let ι := (Algebra.TensorProduct.includeLeft (R := R) (S := R) (A := A) (B := K)).convPostcomp
    (C := K ⊗[R] K)
  obtain ⟨hR, hL⟩ := rawMeasuring_convMul_inv Φ
  have hρ : ρ (WithConv.toConv (rawMeasuringInv Φ)) * ρ (WithConv.toConv (rawMeasuring Φ)) = 1 := by
    rw [← map_mul, hL, _root_.map_one]
  have hι : ρ (WithConv.toConv (rawMeasuring Φ)) * ι (WithConv.toConv (rawMeasuringInv Φ)) = 1 := by
    rw [rawMeasuring_coact_eq, ← map_mul, hR, _root_.map_one]
  have heq : ρ (WithConv.toConv (rawMeasuringInv Φ)) = ι (WithConv.toConv (rawMeasuringInv Φ)) := by
    rw [← mul_one (ρ (WithConv.toConv (rawMeasuringInv Φ))), ← hι, ← mul_assoc, hρ, one_mul]
  rw [mem_coinvariants]
  have h := LinearMap.congr_fun (congrArg WithConv.ofConv heq) z
  simpa only [ρ, ι, AlgHom.convPostcomp_apply_ofConv, LinearMap.comp_apply, toLinearMap_coactAlgHom,
    AlgHom.toLinearMap_apply, Algebra.TensorProduct.includeLeft_apply] using h

/-- Explicit $R$-linear equivalence $K \simeq_R A$ induced by a cleaving map when
$A^{\mathrm{co}\,K} = \bot$. -/
noncomputable def linearEquivOfCleaving : K ≃ₗ[R] A :=
  let q₀ := liftScalar hcoinv hinj Φ.coinvProj Φ.coinvProj_mem_coinvariants
  let inv : A →ₗ[R] K := (TensorProduct.lid R K).toLinearMap ∘ₗ q₀.rTensor K ∘ₗ Comodule.coact
  have hq (y : K) : q₀ (Φ y) = Coalgebra.counit y := hinj <| by
    rw [algebraMap_liftScalar, coinvProj, LinearMap.comp_apply, LinearMap.comp_apply,
      ← Φ.coe_toComoduleHom, ← Φ.toComoduleHom.map_coact_apply y]
    change LinearMap.mul' R A (TensorProduct.map LinearMap.id Φ.inv
      (TensorProduct.map Φ.toComoduleHom.toLinearMap LinearMap.id (Coalgebra.comul y))) = _
    rw [← (ℛ R y).eq, map_sum, map_sum, map_sum]
    have hinv := LinearMap.congr_fun (congrArg WithConv.ofConv Φ.convMul_inv) y
    rwa [(ℛ R y).convMul_apply] at hinv
  LinearEquiv.ofLinearMap Φ.toComoduleHom.toLinearMap inv
    (LinearMap.ext fun a ↦ by
      have hstep (w : A ⊗[R] K) :
          Φ.toComoduleHom.toLinearMap (TensorProduct.lid R K (q₀.rTensor K w)) =
            LinearMap.mul' R A (TensorProduct.map Φ.coinvProj Φ.toComoduleHom.toLinearMap w) := by
        induction w using TensorProduct.inductionOn with
        | add u v hu hv => simp only [map_add, hu, hv]
        | tmul a₀ k =>
          simp only [LinearMap.rTensor_tmul, TensorProduct.lid_tmul, map_smul,
            TensorProduct.map_tmul, LinearMap.mul'_apply]
          rw [Algebra.smul_def, algebraMap_liftScalar]
      exact (hstep (Comodule.coact a)).trans (Φ.coinvProj_mul_apply a))
    (LinearMap.ext fun x ↦ by
      change TensorProduct.lid R K (q₀.rTensor K (Comodule.coact (R := R) (C := K)
        (Φ.toComoduleHom x))) = x
      rw [← Φ.toComoduleHom.map_coact_apply x]
      change TensorProduct.lid R K (q₀.rTensor K
        (TensorProduct.map Φ.toComoduleHom.toLinearMap LinearMap.id (Coalgebra.comul x))) = x
      rw [← (ℛ R x).eq, map_sum, map_sum, map_sum]
      simp only [TensorProduct.map_tmul, LinearMap.id_apply, LinearMap.rTensor_tmul,
        TensorProduct.lid_tmul, Comodule.Hom.coe_toLinearMap, Φ.coe_toComoduleHom, hq]
      exact Coalgebra.sum_counit_smul (ℛ R x))

@[simp, grind =] theorem linearEquivOfCleaving_apply (x : K) :
    linearEquivOfCleaving Φ hcoinv hinj x = Φ x := by rfl

/-- The Doi–Takeuchi **measuring Hopf $2$-cocycle** $\sigma_\Phi \in Z^2(K, R)$ of a normalized
cleaving map $\Phi \colon K \to A$. -/
noncomputable def measuringCocycle : HopfAlgebra.TwoCocycle R K :=
  let s := liftScalar hcoinv hinj (rawMeasuring Φ) (rawMeasuring_mem Φ)
  let si := liftScalar hcoinv hinj (rawMeasuringInv Φ) (rawMeasuringInv_mem Φ)
  have hs : Algebra.linearMap R A ∘ₗ s = rawMeasuring Φ :=
    LinearMap.ext (algebraMap_liftScalar hcoinv hinj _ _)
  have hsi : Algebra.linearMap R A ∘ₗ si = rawMeasuringInv Φ :=
    LinearMap.ext (algebraMap_liftScalar hcoinv hinj _ _)
  have injConv : Function.Injective ((Algebra.ofId R A).convPostcomp (C := K ⊗[R] K)) :=
    fun f g h ↦ WithConv.ext <| LinearMap.ext fun z ↦ hinj <| by
      have hz := LinearMap.congr_fun (congrArg WithConv.ofConv h) z
      simpa only [AlgHom.convPostcomp_apply_ofConv, LinearMap.comp_apply, AlgHom.toLinearMap_apply,
        Algebra.ofId_apply] using hz
  let ms : K ⊗[R] K →ₗ[R] K := LinearMap.mul' R K ∘ₗ HopfAlgebra.lSlice s
  let mCo := (HopfAlgebra.NormalizedOneCochain.mulCoalgHom (R := R) (K := K)).convPrecomp (A := A)
  have hmulPhi : WithConv.toConv (Algebra.linearMap R A ∘ₗ s) *
      WithConv.toConv (Φ.toComoduleHom.toLinearMap ∘ₗ LinearMap.mul' R K) =
      WithConv.toConv (mulPhi Φ) := by
    rw [hs]
    change (WithConv.toConv (mulPhi Φ) * mCo (WithConv.toConv Φ.inv)) *
      mCo (WithConv.toConv Φ.toComoduleHom.toLinearMap) = _
    rw [mul_assoc, ← map_mul, Φ.inv_convMul, _root_.map_one, mul_one]
  have hcross (x y : K) : Φ (ms (x ⊗ₜ[R] y)) = Φ x * Φ y := by
    have hxy := LinearMap.congr_fun (congrArg WithConv.ofConv hmulPhi) (x ⊗ₜ[R] y)
    rw [((ℛ R x).tmul (ℛ R y)).convMul_apply] at hxy
    rw [← Φ.coe_toComoduleHom, ← Comodule.Hom.coe_toLinearMap]
    simp only [ms, LinearMap.comp_apply, HopfAlgebra.lSlice_repr s ((ℛ R x).tmul (ℛ R y)),
      Coalgebra.Repr.tmul_index, Coalgebra.Repr.tmul_left, Coalgebra.Repr.tmul_right,
      map_sum, map_smul, LinearMap.mul'_apply]
    simpa only [Algebra.smul_def, mulPhi, LinearMap.comp_apply, TensorProduct.map_tmul,
      LinearMap.mul'_apply, WithConv.ofConv_toConv, Algebra.linearMap_apply,
      Coalgebra.Repr.tmul_index, Coalgebra.Repr.tmul_left, Coalgebra.Repr.tmul_right] using hxy
  have hcounit (u v : K) : Coalgebra.counit (R := R) (ms (u ⊗ₜ[R] v)) = s (u ⊗ₜ[R] v) := by
    have h1 : ms (u ⊗ₜ[R] v) = ∑ i ∈ (ℛ R u).index, ∑ j ∈ (ℛ R v).index,
        s ((ℛ R u).left i ⊗ₜ[R] (ℛ R v).left j) • ((ℛ R u).right i * (ℛ R v).right j) := by
      simp [ms, HopfAlgebra.lSlice_repr s ((ℛ R u).tmul (ℛ R v)), Coalgebra.Repr.tmul_index,
        Finset.sum_product, map_sum]
    have hcu (w : K) :
        ∑ i ∈ (ℛ R w).index, Coalgebra.counit (R := R) ((ℛ R w).right i) • (ℛ R w).left i = w := by
      have h := congrArg (TensorProduct.rid R K) (Coalgebra.sum_tmul_counit_eq (ℛ R w))
      simpa only [map_sum, TensorProduct.rid_tmul, one_smul] using h
    rw [h1, map_sum]; simp only [map_sum, map_smul, Bialgebra.counit_mul, smul_eq_mul]
    conv_rhs => rw [← hcu u, ← hcu v, TensorProduct.sum_tmul]
    simp only [map_sum, TensorProduct.tmul_sum, TensorProduct.smul_tmul_smul, map_smul, smul_eq_mul]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ mul_comm ..
  let h1 : Coalgebra.Repr R (1 : K) Unit :=
    ⟨{()}, fun _ ↦ 1, fun _ ↦ 1, by simp [Bialgebra.comul_one, Algebra.TensorProduct.one_def]⟩
  { toLinearMap := s
    inv := si
    convMul_inv := by
      apply injConv; rw [map_mul, _root_.map_one]
      change WithConv.toConv (Algebra.linearMap R A ∘ₗ s) *
        WithConv.toConv (Algebra.linearMap R A ∘ₗ si) = 1
      rw [hs, hsi]; exact (rawMeasuring_convMul_inv Φ).1
    inv_convMul := by
      apply injConv; rw [map_mul, _root_.map_one]
      change WithConv.toConv (Algebra.linearMap R A ∘ₗ si) *
        WithConv.toConv (Algebra.linearMap R A ∘ₗ s) = 1
      rw [hsi, hs]; exact (rawMeasuring_convMul_inv Φ).2
    one_left := fun x ↦ hinj <| by
      have hx := LinearMap.congr_fun hs (1 ⊗ₜ[R] x)
      simp only [LinearMap.comp_apply, Algebra.linearMap_apply, rawMeasuring,
        (h1.tmul (ℛ R x)).convMul_apply, Coalgebra.Repr.tmul_index, Coalgebra.Repr.tmul_left,
        Coalgebra.Repr.tmul_right, Finset.sum_product, Finset.sum_singleton, mulPhi,
        TensorProduct.map_tmul, LinearMap.mul'_apply, h1, Comodule.Hom.coe_toLinearMap,
        Φ.map_one, one_mul] at hx
      have hinv := LinearMap.congr_fun (congrArg WithConv.ofConv Φ.convMul_inv) x
      rw [(ℛ R x).convMul_apply, LinearMap.convOne_apply] at hinv; exact hx.trans hinv
    one_right := fun x ↦ hinj <| by
      have hx := LinearMap.congr_fun hs (x ⊗ₜ[R] 1)
      simp only [LinearMap.comp_apply, Algebra.linearMap_apply, rawMeasuring,
        ((ℛ R x).tmul h1).convMul_apply, Coalgebra.Repr.tmul_index, Coalgebra.Repr.tmul_left,
        Coalgebra.Repr.tmul_right, Finset.sum_product, Finset.sum_singleton, mulPhi,
        TensorProduct.map_tmul, LinearMap.mul'_apply, h1, Comodule.Hom.coe_toLinearMap,
        Φ.map_one, mul_one] at hx
      have hinv := LinearMap.congr_fun (congrArg WithConv.ofConv Φ.convMul_inv) x
      rw [(ℛ R x).convMul_apply, LinearMap.convOne_apply] at hinv; exact hx.trans hinv
    cocycle := TensorProduct.ext' fun xy z ↦ by
      induction xy using TensorProduct.inductionOn with
      | add _ _ h₁ h₂ => simp [TensorProduct.add_tmul, h₁, h₂]
      | tmul x y =>
        have hassoc : ms (ms (x ⊗ₜ[R] y) ⊗ₜ[R] z) = ms (x ⊗ₜ[R] ms (y ⊗ₜ[R] z)) :=
          (linearEquivOfCleaving Φ hcoinv hinj).injective <| by
            change Φ (ms (ms (x ⊗ₜ[R] y) ⊗ₜ[R] z)) = Φ (ms (x ⊗ₜ[R] ms (y ⊗ₜ[R] z)))
            rw [hcross, hcross, mul_assoc, ← hcross, ← hcross]
        have heq := congrArg (Coalgebra.counit (R := R)) hassoc
        rw [hcounit, hcounit] at heq
        have hL : s (ms (x ⊗ₜ[R] y) ⊗ₜ[R] z) =
            HopfAlgebra.twoCocycleLHS s ((x ⊗ₜ[R] y) ⊗ₜ[R] z) := by
          rw [HopfAlgebra.twoCocycleLHS_tmul s (ℛ R x) (ℛ R y)]
          simp only [ms, LinearMap.comp_apply, HopfAlgebra.lSlice_repr s ((ℛ R x).tmul (ℛ R y)),
            Coalgebra.Repr.tmul_index, Coalgebra.Repr.tmul_left, Coalgebra.Repr.tmul_right,
            Finset.sum_product, map_sum, LinearMap.mul'_apply, map_smul, TensorProduct.sum_tmul,
            ← TensorProduct.smul_tmul', smul_eq_mul]
        have hR : s (x ⊗ₜ[R] ms (y ⊗ₜ[R] z)) =
            HopfAlgebra.twoCocycleRHS s ((x ⊗ₜ[R] y) ⊗ₜ[R] z) := by
          rw [HopfAlgebra.twoCocycleRHS_tmul s x (ℛ R y) (ℛ R z)]
          simp only [ms, LinearMap.comp_apply, HopfAlgebra.lSlice_repr s ((ℛ R y).tmul (ℛ R z)),
            Coalgebra.Repr.tmul_index, Coalgebra.Repr.tmul_left, Coalgebra.Repr.tmul_right,
            Finset.sum_product, map_sum, LinearMap.mul'_apply, map_smul, TensorProduct.tmul_sum,
            TensorProduct.tmul_smul, smul_eq_mul]
        exact hL.symm.trans (heq.trans hR) }

/-- **Doi–Takeuchi cleft classification**: $\Phi$ induces a right $K$-comodule algebra isomorphism
$K_{\sigma_\Phi} \simeq A$. -/
noncomputable def cleftEquiv :
    Equiv R K (HopfAlgebra.CleftDeform (measuringCocycle Φ hcoinv hinj)) A :=
  let σ := measuringCocycle Φ hcoinv hinj
  let e := (HopfAlgebra.CleftDeform.linearEquiv σ).trans (linearEquivOfCleaving Φ hcoinv hinj)
  let mCo := (HopfAlgebra.NormalizedOneCochain.mulCoalgHom (R := R) (K := K)).convPrecomp (A := A)
  let eAlg : HopfAlgebra.CleftDeform σ ≃ₐ[R] A :=
    AlgEquiv.ofLinearEquiv e Φ.map_one fun x y ↦ by
      have hs : Algebra.linearMap R A ∘ₗ σ.toLinearMap = rawMeasuring Φ :=
        LinearMap.ext (algebraMap_liftScalar hcoinv hinj (rawMeasuring Φ) (rawMeasuring_mem Φ))
      have hmulPhi : WithConv.toConv (Algebra.linearMap R A ∘ₗ σ.toLinearMap) *
          WithConv.toConv (Φ.toComoduleHom.toLinearMap ∘ₗ LinearMap.mul' R K) =
          WithConv.toConv (mulPhi Φ) := by
        rw [hs]; change (WithConv.toConv (mulPhi Φ) * mCo (WithConv.toConv Φ.inv)) *
          mCo (WithConv.toConv Φ.toComoduleHom.toLinearMap) = _
        rw [mul_assoc, ← map_mul, Φ.inv_convMul, _root_.map_one, mul_one]
      let xk := HopfAlgebra.CleftDeform.linearEquiv σ x
      let yk := HopfAlgebra.CleftDeform.linearEquiv σ y
      have hxy := LinearMap.congr_fun (congrArg WithConv.ofConv hmulPhi) (xk ⊗ₜ[R] yk)
      rw [((ℛ R xk).tmul (ℛ R yk)).convMul_apply] at hxy
      change Φ.toComoduleHom.toLinearMap (HopfAlgebra.CleftDeform.mulMap σ (xk ⊗ₜ[R] yk)) =
        Φ.toComoduleHom.toLinearMap xk * Φ.toComoduleHom.toLinearMap yk
      simp only [HopfAlgebra.CleftDeform.mulMap_tmul σ (ℛ R xk) (ℛ R yk), map_sum, map_smul]
      simpa only [Algebra.smul_def, mulPhi, LinearMap.comp_apply, TensorProduct.map_tmul,
        LinearMap.mul'_apply, WithConv.ofConv_toConv, Algebra.linearMap_apply,
        HopfAlgebra.TwoCocycle.toLinearMap_apply, Coalgebra.Repr.tmul_index,
        Coalgebra.Repr.tmul_left, Coalgebra.Repr.tmul_right, Finset.sum_product] using hxy
  { __ := eAlg
    map_coact' := AlgHom.ext fun x ↦ by
      simp only [AlgHom.comp_apply, coactAlgHom_apply]
      change Comodule.coact (R := R) (C := K)
          (Φ.toComoduleHom (HopfAlgebra.CleftDeform.linearEquiv σ x)) =
        TensorProduct.map (Φ.toComoduleHom.toLinearMap ∘ₗ
            (HopfAlgebra.CleftDeform.linearEquiv σ).toLinearMap) LinearMap.id
          (TensorProduct.map (HopfAlgebra.CleftDeform.linearEquiv σ).symm.toLinearMap LinearMap.id
            (Coalgebra.comul (R := R) (HopfAlgebra.CleftDeform.linearEquiv σ x)))
      rw [← LinearMap.comp_apply, ← TensorProduct.map_comp, LinearMap.comp_assoc,
        LinearEquiv.comp_coe, LinearEquiv.symm_trans_self, LinearEquiv.refl_toLinearMap,
        LinearMap.comp_id, LinearMap.id_comp, ← Φ.toComoduleHom.map_coact_apply]; rfl }

@[simp, grind =] theorem cleftEquiv_apply
    (x : HopfAlgebra.CleftDeform (measuringCocycle Φ hcoinv hinj)) :
    cleftEquiv Φ hcoinv hinj x =
      Φ (HopfAlgebra.CleftDeform.linearEquiv (measuringCocycle Φ hcoinv hinj) x) := by rfl
end Measuring
end CleavingMap
end TauCeti.ComoduleAlgebra

end

@[expose] public section

namespace HopfAlgebra.CleftDeform
section BiGalois
variable {R K : Type*} [CommRing R] [Ring K] [HopfAlgebra R K] (σ : TwoCocycle R K)

/-- Convolution inverse of $\mathrm{id}_K \colon K \to K_\sigma$. -/
noncomputable def idInvMap : K →ₗ[R] CleftDeform σ :=
  (linearEquiv σ).symm.toLinearMap ∘ₗ (WithConv.toConv (HopfAlgebra.antipode R) *
    WithConv.toConv (Algebra.linearMap R K ∘ₗ CocycleDeform.antipodeRightTwist σ)).ofConv

private theorem reprAntipode {ι : Type*} {x : K} (rx : Coalgebra.Repr R x ι) :
    ∃ rS : Coalgebra.Repr R (HopfAlgebra.antipode R x) ι,
      rS.index = rx.index ∧ (∀ i, rS.left i = HopfAlgebra.antipode R (rx.right i)) ∧
        ∀ i, rS.right i = HopfAlgebra.antipode R (rx.left i) :=
  ⟨⟨rx.index, fun i ↦ HopfAlgebra.antipode R (rx.right i),
    fun i ↦ HopfAlgebra.antipode R (rx.left i), by
      rw [TauCeti.HopfAlgebra.antipode_comul_antidistrib_apply, ← rx.eq, map_sum, map_sum]; rfl⟩,
    rfl, fun _ ↦ rfl, fun _ ↦ rfl⟩

private theorem idCleavingMap_convMul_inv_sub (w : K) :
    ∑ i ∈ (ℛ R w).index, mulMap σ ((ℛ R w).left i ⊗ₜ[R]
      HopfAlgebra.antipode R ((ℛ R w).right i)) =
      algebraMap R K (CocycleDeform.antipodeLeftTwist σ w) := by
  let T : (K ⊗[R] K) ⊗[R] (K ⊗[R] K) →ₗ[R] K := (TensorProduct.lid R K).toLinearMap ∘ₗ
    TensorProduct.map (σ.toLinearMap ∘ₗ TensorProduct.map LinearMap.id (HopfAlgebra.antipode R))
      (LinearMap.mul' R K ∘ₗ TensorProduct.map LinearMap.id (HopfAlgebra.antipode R)) ∘ₗ
    (TensorProduct.tensorTensorTensorComm R K K K K).toLinearMap ∘ₗ
    TensorProduct.map LinearMap.id (TensorProduct.comm R K K).toLinearMap
  have hL : ∑ i ∈ (ℛ R w).index, mulMap σ ((ℛ R w).left i ⊗ₜ[R]
      HopfAlgebra.antipode R ((ℛ R w).right i)) =
      ∑ i ∈ (ℛ R w).index, ∑ j ∈ (ℛ R ((ℛ R w).left i)).index,
        ∑ k ∈ (ℛ R ((ℛ R w).right i)).index,
          T ((((ℛ R ((ℛ R w).left i)).left j) ⊗ₜ[R] ((ℛ R ((ℛ R w).left i)).right j)) ⊗ₜ[R]
            (((ℛ R ((ℛ R w).right i)).left k) ⊗ₜ[R] ((ℛ R ((ℛ R w).right i)).right k))) :=
    Finset.sum_congr rfl fun i _ ↦ by
      obtain ⟨rS, h1, h2, h3⟩ := reprAntipode (ℛ R ((ℛ R w).right i))
      rw [mulMap_tmul σ (ℛ R ((ℛ R w).left i)) rS, h1]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by simp [T, h2, h3]
  rw [hL, sum_coassoc₄ T w]
  have hS (u : K) :
      ∑ k ∈ (ℛ R u).index, (ℛ R u).left k * HopfAlgebra.antipode R ((ℛ R u).right k) =
      algebraMap R K (Coalgebra.counit u) := by
    simpa [← (ℛ R u).eq, map_sum] using HopfAlgebra.mul_antipode_lTensor_comul_apply (R := R) u
  simp only [T, LinearMap.comp_apply, TensorProduct.map_tmul, LinearMap.id_apply,
    TensorProduct.comm_tmul, TensorProduct.tensorTensorTensorComm_tmul, LinearMap.mul'_apply,
    LinearEquiv.coe_coe, TensorProduct.lid_tmul, ← Finset.smul_sum, hS,
    Algebra.algebraMap_eq_smul_one, smul_comm _ (Coalgebra.counit _)]
  have hc (a y : K) : ∑ j ∈ (ℛ R y).index, Coalgebra.counit (R := R) ((ℛ R y).left j) •
      σ (a ⊗ₜ[R] HopfAlgebra.antipode R ((ℛ R y).right j)) =
      σ (a ⊗ₜ[R] HopfAlgebra.antipode R y) := by
    conv_rhs => rw [← Coalgebra.sum_counit_smul (ℛ R y)]
    simp [map_sum, TensorProduct.tmul_sum, map_smul, TensorProduct.tmul_smul]
  simp_rw [smul_smul, ← smul_eq_mul, ← Finset.sum_smul, TwoCocycle.toLinearMap_apply, hc]
  rw [CocycleDeform.antipodeLeftTwist_repr σ (ℛ R w)]

private theorem idCleavingMap_convMul_inv :
    WithConv.toConv (linearEquiv σ).symm.toLinearMap * WithConv.toConv (idInvMap σ) = 1 := by
  apply WithConv.ext; ext x
  apply (linearEquiv σ).injective
  rw [(ℛ R x).convMul_apply, LinearMap.convOne_apply, map_sum]
  simp only [linearEquiv_mul, LinearEquiv.coe_toLinearMap, LinearEquiv.apply_symm_apply,
    idInvMap, LinearMap.comp_apply]
  let U : K ⊗[R] (K ⊗[R] K) →ₗ[R] K := (TensorProduct.rid R K).toLinearMap ∘ₗ
    TensorProduct.map (mulMap σ ∘ₗ TensorProduct.map LinearMap.id (HopfAlgebra.antipode R))
      (CocycleDeform.antipodeRightTwist σ) ∘ₗ (TensorProduct.assoc R K K K).symm.toLinearMap
  have h1 : ∑ i ∈ (ℛ R x).index, mulMap σ ((ℛ R x).left i ⊗ₜ[R]
      (WithConv.toConv (HopfAlgebra.antipode R) *
        WithConv.toConv (Algebra.linearMap R K ∘ₗ CocycleDeform.antipodeRightTwist σ)).ofConv
        ((ℛ R x).right i)) =
      ∑ i ∈ (ℛ R x).index, ∑ j ∈ (ℛ R ((ℛ R x).right i)).index,
        U (((ℛ R x).left i) ⊗ₜ[R] (((ℛ R ((ℛ R x).right i)).left j) ⊗ₜ[R]
          ((ℛ R ((ℛ R x).right i)).right j))) :=
    Finset.sum_congr rfl fun i _ ↦ by
      rw [(ℛ R ((ℛ R x).right i)).convMul_apply, TensorProduct.tmul_sum, map_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by
        simp [U, Algebra.algebraMap_eq_smul_one, TensorProduct.tmul_smul]
  rw [h1, ← sum_coassoc U x]
  have hl := LinearMap.congr_fun
    (congrArg WithConv.ofConv (CocycleDeform.antipodeLeftTwist_convMul_rightTwist σ)) x
  rw [(ℛ R x).convMul_apply, LinearMap.convOne_apply] at hl
  have halg : linearEquiv σ (algebraMap R (CleftDeform σ) (Coalgebra.counit x)) =
      algebraMap R K (Coalgebra.counit x) := rfl
  rw [halg]
  simpa [U, ← Finset.smul_sum, idCleavingMap_convMul_inv_sub σ, Algebra.algebraMap_eq_smul_one,
    smul_smul, mul_comm, ← Finset.sum_smul] using congrArg (algebraMap R K) hl

private theorem idCleavingMap_inv_convMul_sub (z : K) :
    ∑ i ∈ (ℛ R z).index, ∑ j ∈ (ℛ R ((ℛ R z).right i)).index,
      CocycleDeform.antipodeRightTwist σ ((ℛ R ((ℛ R z).right i)).left j) *
        σ (HopfAlgebra.antipode R ((ℛ R z).left i) ⊗ₜ[R] ((ℛ R ((ℛ R z).right i)).right j)) =
      Coalgebra.counit (R := R) z := by
  let Ψ : (K ⊗[R] K) ⊗[R] (K ⊗[R] K) →ₗ[R] R := LinearMap.mul' R R ∘ₗ
    TensorProduct.map σ.inv σ.toLinearMap ∘ₗ
    (TensorProduct.tensorTensorTensorComm R K K K K).toLinearMap ∘ₗ
    TensorProduct.map (TensorProduct.map (HopfAlgebra.antipode R) (HopfAlgebra.antipode R) ∘ₗ
      (TensorProduct.comm R K K).toLinearMap) LinearMap.id
  have hR := (sum_coassoc₄ Ψ z).symm
  have hRHS : ∑ i ∈ (ℛ R z).index, ∑ j ∈ (ℛ R ((ℛ R z).left i)).index,
      ∑ k ∈ (ℛ R ((ℛ R z).right i)).index,
        Ψ ((((ℛ R ((ℛ R z).left i)).left j) ⊗ₜ[R] ((ℛ R ((ℛ R z).left i)).right j)) ⊗ₜ[R]
          (((ℛ R ((ℛ R z).right i)).left k) ⊗ₜ[R] ((ℛ R ((ℛ R z).right i)).right k))) =
      Coalgebra.counit (R := R) z := by
    calc _ = ∑ i ∈ (ℛ R z).index,
            Coalgebra.counit (R := R) ((ℛ R z).left i) *
              Coalgebra.counit (R := R) ((ℛ R z).right i) :=
          Finset.sum_congr rfl fun i _ ↦ by
            obtain ⟨rS, h1, h2, h3⟩ := reprAntipode (ℛ R ((ℛ R z).left i))
            have hinv := LinearMap.congr_fun (ofConv_eq_counit σ.inv_convMul)
              (HopfAlgebra.antipode R ((ℛ R z).left i) ⊗ₜ[R] (ℛ R z).right i)
            rw [(rS.tmul (ℛ R ((ℛ R z).right i))).convMul_apply] at hinv
            simp only [Coalgebra.Repr.tmul_index, Coalgebra.Repr.tmul_left,
              Coalgebra.Repr.tmul_right, Finset.sum_product, h1, h2, h3, LinearMap.comp_apply,
              Algebra.linearMap_apply, TensorProduct.counit_tmul, HopfAlgebra.counit_antipode,
              smul_eq_mul] at hinv
            have hinv' : ∑ x ∈ (ℛ R ((ℛ R z).left i)).index, ∑ k ∈ (ℛ R ((ℛ R z).right i)).index,
                σ.inv (HopfAlgebra.antipode R ((ℛ R ((ℛ R z).left i)).right x) ⊗ₜ[R]
                  (ℛ R ((ℛ R z).right i)).left k) *
                σ.toLinearMap (HopfAlgebra.antipode R ((ℛ R ((ℛ R z).left i)).left x) ⊗ₜ[R]
                  (ℛ R ((ℛ R z).right i)).right k) =
                Coalgebra.counit (R := R) ((ℛ R z).left i) *
                  Coalgebra.counit (R := R) ((ℛ R z).right i) := by
              simpa only [Algebra.algebraMap_self, RingHom.id_apply, mul_comm] using hinv
            exact (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ rfl).trans hinv'
      _ = Coalgebra.counit (R := R) z := by
          have hc := congrArg (Coalgebra.counit (R := R)) (Coalgebra.sum_counit_smul (ℛ R z))
          simpa only [map_sum, map_smul, smul_eq_mul] using hc
  exact (Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
    rw [CocycleDeform.antipodeRightTwist_repr σ (ℛ R ((ℛ R ((ℛ R z).right i)).left j)),
      Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ ↦ by simp [Ψ]).trans (hR.trans hRHS)

private theorem idCleavingMap_inv_convMul_hp (p q : K) :
    mulMap σ ((WithConv.toConv (HopfAlgebra.antipode R) *
      WithConv.toConv (Algebra.linearMap R K ∘ₗ CocycleDeform.antipodeRightTwist σ)).ofConv p
        ⊗ₜ[R] q) =
      ∑ k ∈ (ℛ R p).index, ∑ j ∈ (ℛ R ((ℛ R p).right k)).index, ∑ l ∈ (ℛ R q).index,
        (CocycleDeform.antipodeRightTwist σ ((ℛ R ((ℛ R p).right k)).right j) *
          σ (HopfAlgebra.antipode R ((ℛ R ((ℛ R p).right k)).left j) ⊗ₜ[R] (ℛ R q).left l)) •
          (HopfAlgebra.antipode R ((ℛ R p).left k) * (ℛ R q).right l) := by
  rw [(ℛ R p).convMul_apply, TensorProduct.sum_tmul, map_sum]
  simp only [LinearMap.comp_apply, Algebra.linearMap_apply]
  have h1 : ∀ k ∈ (ℛ R p).index,
      mulMap σ ((HopfAlgebra.antipode R ((ℛ R p).left k) *
        algebraMap R K (CocycleDeform.antipodeRightTwist σ ((ℛ R p).right k))) ⊗ₜ[R] q) =
      ∑ j ∈ (ℛ R ((ℛ R p).left k)).index, ∑ l ∈ (ℛ R q).index,
        (CocycleDeform.antipodeRightTwist σ ((ℛ R p).right k) *
          σ (HopfAlgebra.antipode R ((ℛ R ((ℛ R p).left k)).right j) ⊗ₜ[R] (ℛ R q).left l)) •
          (HopfAlgebra.antipode R ((ℛ R ((ℛ R p).left k)).left j) * (ℛ R q).right l) :=
    fun k _ ↦ by
      obtain ⟨rS, e1, e2, e3⟩ := reprAntipode (ℛ R ((ℛ R p).left k))
      rw [Algebra.algebraMap_eq_smul_one, mul_smul_comm, mul_one, ← TensorProduct.smul_tmul',
        map_smul, mulMap_tmul σ rS (ℛ R q), e1, Finset.smul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by
        rw [Finset.smul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by simp [e2, e3, smul_smul]
  rw [Finset.sum_congr rfl h1]
  let Tp : K ⊗[R] (K ⊗[R] K) →ₗ[R] K := ∑ l ∈ (ℛ R q).index,
    (LinearMap.mul' R K ∘ₗ TensorProduct.map (HopfAlgebra.antipode R) LinearMap.id) ∘ₗ
      TensorProduct.map LinearMap.id (LinearMap.smulRight (LinearMap.mul' R R ∘ₗ
        (TensorProduct.comm R R R).toLinearMap ∘ₗ
        TensorProduct.map (σ.toLinearMap ∘ₗ (TensorProduct.mk R K K).flip ((ℛ R q).left l) ∘ₗ
          HopfAlgebra.antipode R) (CocycleDeform.antipodeRightTwist σ)) ((ℛ R q).right l))
  simpa [Tp, LinearMap.sum_apply, Algebra.mul_smul_comm] using sum_coassoc Tp p

private theorem idCleavingMap_inv_convMul :
    WithConv.toConv (idInvMap σ) * WithConv.toConv (linearEquiv σ).symm.toLinearMap = 1 := by
  apply WithConv.ext; ext x
  apply (linearEquiv σ).injective
  rw [(ℛ R x).convMul_apply, LinearMap.convOne_apply, map_sum]
  simp only [linearEquiv_mul, LinearEquiv.coe_toLinearMap, LinearEquiv.apply_symm_apply,
    idInvMap, LinearMap.comp_apply]
  have halg : linearEquiv σ (algebraMap R (CleftDeform σ) (Coalgebra.counit x)) =
      algebraMap R K (Coalgebra.counit x) := rfl
  rw [halg]
  simp_rw [idCleavingMap_inv_convMul_hp σ]
  let pairR : K ⊗[R] K →ₗ[R] R := LinearMap.mul' R R ∘ₗ
    TensorProduct.map (CocycleDeform.antipodeRightTwist σ) σ.toLinearMap ∘ₗ
    (TensorProduct.assoc R K K K).toLinearMap ∘ₗ
    TensorProduct.map ((TensorProduct.comm R K K).toLinearMap ∘ₗ
      TensorProduct.map (HopfAlgebra.antipode R) LinearMap.id ∘ₗ Coalgebra.comul) LinearMap.id
  let W : (K ⊗[R] K) ⊗[R] (K ⊗[R] K) →ₗ[R] K := (TensorProduct.lid R K).toLinearMap ∘ₗ
    TensorProduct.map pairR (LinearMap.mul' R K ∘ₗ
      TensorProduct.map (HopfAlgebra.antipode R) LinearMap.id) ∘ₗ
    (TensorProduct.comm R (K ⊗[R] K) (K ⊗[R] K)).toLinearMap ∘ₗ
    (TensorProduct.tensorTensorTensorComm R K K K K).toLinearMap ∘ₗ
    TensorProduct.map LinearMap.id (TensorProduct.comm R K K).toLinearMap
  have hW := sum_coassoc₄ W x
  have hL : ∑ i ∈ (ℛ R x).index, ∑ k ∈ (ℛ R ((ℛ R x).left i)).index,
      ∑ j ∈ (ℛ R ((ℛ R ((ℛ R x).left i)).right k)).index, ∑ l ∈ (ℛ R ((ℛ R x).right i)).index,
        (CocycleDeform.antipodeRightTwist σ ((ℛ R ((ℛ R ((ℛ R x).left i)).right k)).right j) *
          σ (HopfAlgebra.antipode R ((ℛ R ((ℛ R ((ℛ R x).left i)).right k)).left j) ⊗ₜ[R]
            (ℛ R ((ℛ R x).right i)).left l)) •
          (HopfAlgebra.antipode R ((ℛ R ((ℛ R x).left i)).left k) *
            (ℛ R ((ℛ R x).right i)).right l) =
      ∑ i ∈ (ℛ R x).index, ∑ k ∈ (ℛ R ((ℛ R x).left i)).index,
        ∑ l ∈ (ℛ R ((ℛ R x).right i)).index,
          W ((((ℛ R ((ℛ R x).left i)).left k) ⊗ₜ[R] ((ℛ R ((ℛ R x).left i)).right k)) ⊗ₜ[R]
            (((ℛ R ((ℛ R x).right i)).left l) ⊗ₜ[R] ((ℛ R ((ℛ R x).right i)).right l))) :=
    Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun k _ ↦ by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun l _ ↦ by
        simp [W, pairR, ← (ℛ R ((ℛ R ((ℛ R x).left i)).right k)).eq, TensorProduct.sum_tmul,
          map_sum]
  rw [hL, hW]
  have hinner (z : K) : ∑ k ∈ (ℛ R z).index,
      pairR ((ℛ R z).left k ⊗ₜ[R] (ℛ R z).right k) = Coalgebra.counit (R := R) z := by
    let Tz : K ⊗[R] (K ⊗[R] K) →ₗ[R] R := LinearMap.mul' R R ∘ₗ
      TensorProduct.map (CocycleDeform.antipodeRightTwist σ) σ.toLinearMap ∘ₗ
      (TensorProduct.leftComm R K K K).toLinearMap ∘ₗ
      TensorProduct.map (HopfAlgebra.antipode R) LinearMap.id
    have hz := sum_coassoc Tz z
    exact (Finset.sum_congr rfl fun k _ ↦ by
      simp [pairR, Tz, ← (ℛ R ((ℛ R z).left k)).eq, TensorProduct.sum_tmul, map_sum]).trans
      (hz.trans (by simpa [Tz] using idCleavingMap_inv_convMul_sub σ z))
  have hmid (a y : K) : ∑ j ∈ (ℛ R y).index,
      (∑ k ∈ (ℛ R ((ℛ R y).left j)).index,
        pairR (((ℛ R ((ℛ R y).left j)).left k) ⊗ₜ[R] ((ℛ R ((ℛ R y).left j)).right k))) •
        (HopfAlgebra.antipode R a * (ℛ R y).right j) =
      HopfAlgebra.antipode R a * y := by
    simp_rw [hinner, ← Algebra.mul_smul_comm, ← Finset.mul_sum, Coalgebra.sum_counit_smul]
  simp only [W, LinearMap.comp_apply, TensorProduct.map_tmul, LinearMap.id_apply,
    TensorProduct.comm_tmul, TensorProduct.tensorTensorTensorComm_tmul, LinearMap.mul'_apply,
    LinearEquiv.coe_coe, TensorProduct.lid_tmul, ← Finset.sum_smul]
  simp_rw [hmid]
  simpa [← (ℛ R x).eq, map_sum] using HopfAlgebra.mul_antipode_rTensor_comul_apply (R := R) x

/-- Canonical normalized cleaving map $\mathrm{id}_K \colon K \to K_\sigma$. -/
noncomputable def idCleavingMap : TauCeti.ComoduleAlgebra.CleavingMap R K (CleftDeform σ) where
  toComoduleHom := ⟨(linearEquiv σ).symm.toLinearMap, LinearMap.ext fun x ↦ by
    change TensorProduct.map (linearEquiv σ).symm.toLinearMap LinearMap.id
      (Coalgebra.comul (R := R) (linearEquiv σ ((linearEquiv σ).symm x))) = _
    rw [LinearEquiv.apply_symm_apply]; rfl⟩
  inv := idInvMap σ
  map_one := rfl
  convMul_inv := by exact idCleavingMap_convMul_inv σ
  inv_convMul := by exact idCleavingMap_inv_convMul σ

@[simp, grind =] theorem idCleavingMap_apply (x : K) :
    idCleavingMap σ x = (linearEquiv σ).symm x := (rfl)

@[simp, grind =] theorem idCleavingMap_inv : (idCleavingMap σ).inv = idInvMap σ := (rfl)

/-- `CleftDeform σ` is a cleft right $K$-comodule algebra. -/
theorem isCleft : TauCeti.ComoduleAlgebra.IsCleft R K (CleftDeform σ) :=
  (idCleavingMap σ).toIsCleft

private theorem idInv_right_cancel (u : K) :
    ∑ j ∈ (ℛ R u).index, (linearEquiv σ).symm ((ℛ R u).left j) * idInvMap σ ((ℛ R u).right j) =
      algebraMap R (CleftDeform σ) (Coalgebra.counit u) := by
  simpa [(ℛ R u).convMul_apply, LinearMap.convOne_apply] using
    LinearMap.congr_fun (congrArg WithConv.ofConv (idCleavingMap_convMul_inv σ)) u

private theorem idInv_left_cancel (u : K) :
    ∑ j ∈ (ℛ R u).index, idInvMap σ ((ℛ R u).left j) * (linearEquiv σ).symm ((ℛ R u).right j) =
      algebraMap R (CleftDeform σ) (Coalgebra.counit u) := by
  simpa [(ℛ R u).convMul_apply, LinearMap.convOne_apply] using
    LinearMap.congr_fun (congrArg WithConv.ofConv (idCleavingMap_inv_convMul σ)) u

/-- Bijectivity of the right Hopf–Galois canonical map on `CleftDeform σ`. -/
theorem bijective_totalCanonicalMap :
    Function.Bijective (TauCeti.ComoduleAlgebra.totalCanonicalMap R K (CleftDeform σ)) := by
  let invCan : CleftDeform σ ⊗[R] K →ₗ[R] CleftDeform σ ⊗[R] CleftDeform σ :=
    TensorProduct.map (LinearMap.mul' R (CleftDeform σ)) LinearMap.id ∘ₗ
      (TensorProduct.assoc R (CleftDeform σ) (CleftDeform σ) (CleftDeform σ)).symm.toLinearMap ∘ₗ
      (TensorProduct.map (idInvMap σ) (linearEquiv σ).symm.toLinearMap ∘ₗ
        Coalgebra.comul).lTensor (CleftDeform σ)
  refine Function.bijective_iff_has_inverse.mpr ⟨invCan, fun ab ↦ ?_, fun ak ↦ ?_⟩
  · induction ab using TensorProduct.inductionOn with
    | add _ _ hx hy => simp [hx, hy]
    | tmul a b =>
      rw [TauCeti.ComoduleAlgebra.totalCanonicalMap_tmul]
      let bk : K := linearEquiv σ b
      let P : K ⊗[R] (K ⊗[R] K) →ₗ[R] CleftDeform σ ⊗[R] CleftDeform σ := TensorProduct.map
        (LinearMap.mulLeft R a ∘ₗ LinearMap.mul' R (CleftDeform σ) ∘ₗ
          TensorProduct.map (linearEquiv σ).symm.toLinearMap (idInvMap σ))
        (linearEquiv σ).symm.toLinearMap ∘ₗ (TensorProduct.assoc R K K K).symm.toLinearMap
      have h1 : invCan ((a ⊗ₜ[R] 1) * TauCeti.Comodule.coact b) =
          ∑ i ∈ (ℛ R bk).index, ∑ j ∈ (ℛ R ((ℛ R bk).right i)).index,
            P (((ℛ R bk).left i) ⊗ₜ[R] (((ℛ R ((ℛ R bk).right i)).left j) ⊗ₜ[R]
              ((ℛ R ((ℛ R bk).right i)).right j))) := by
        change invCan ((a ⊗ₜ[R] (1 : K)) *
          TensorProduct.map (linearEquiv σ).symm.toLinearMap LinearMap.id (Coalgebra.comul bk)) = _
        rw [← (ℛ R bk).eq, map_sum, Finset.mul_sum, map_sum]
        exact Finset.sum_congr rfl fun i _ ↦ by
          simp [Algebra.TensorProduct.tmul_mul_tmul, invCan, P,
            ← (ℛ R ((ℛ R bk).right i)).eq, TensorProduct.tmul_sum, map_sum, mul_assoc]
      rw [h1, ← sum_coassoc P bk]
      simp only [P, LinearMap.comp_apply, LinearEquiv.coe_coe, TensorProduct.assoc_symm_tmul,
        TensorProduct.map_tmul, LinearMap.mul'_apply, LinearMap.mulLeft_apply]
      simp_rw [← TensorProduct.sum_tmul, ← Finset.mul_sum, idInv_right_cancel σ,
        ← Algebra.commutes _ a, ← Algebra.smul_def, TensorProduct.smul_tmul,
        ← TensorProduct.tmul_sum]
      simpa [bk, ← map_smul, ← map_sum] using
        congrArg (fun z ↦ a ⊗ₜ[R] (linearEquiv σ).symm z) (Coalgebra.sum_counit_smul (ℛ R bk))
  · induction ak using TensorProduct.inductionOn with
    | add _ _ hx hy => simp [hx, hy]
    | tmul a k =>
      let Q : K ⊗[R] (K ⊗[R] K) →ₗ[R] CleftDeform σ ⊗[R] K := TensorProduct.map
        (LinearMap.mulLeft R a ∘ₗ LinearMap.mul' R (CleftDeform σ) ∘ₗ
          TensorProduct.map (idInvMap σ) (linearEquiv σ).symm.toLinearMap) LinearMap.id ∘ₗ
        (TensorProduct.assoc R K K K).symm.toLinearMap
      have h1 :
          TauCeti.ComoduleAlgebra.totalCanonicalMap R K (CleftDeform σ) (invCan (a ⊗ₜ[R] k)) =
          ∑ i ∈ (ℛ R k).index, ∑ j ∈ (ℛ R ((ℛ R k).right i)).index,
            Q (((ℛ R k).left i) ⊗ₜ[R] (((ℛ R ((ℛ R k).right i)).left j) ⊗ₜ[R]
              ((ℛ R ((ℛ R k).right i)).right j))) := by
        simp only [invCan, LinearMap.comp_apply, LinearMap.lTensor_tmul, ← (ℛ R k).eq,
          TensorProduct.tmul_sum, map_sum, LinearEquiv.coe_coe, TensorProduct.assoc_symm_tmul,
          TensorProduct.map_tmul, LinearMap.mul'_apply, LinearMap.id_apply,
          TauCeti.ComoduleAlgebra.totalCanonicalMap_tmul]
        exact Finset.sum_congr rfl fun i _ ↦ by
          change _ * TensorProduct.map (linearEquiv σ).symm.toLinearMap LinearMap.id
            (Coalgebra.comul (linearEquiv σ ((linearEquiv σ).symm ((ℛ R k).right i)))) = _
          rw [LinearEquiv.apply_symm_apply, ← (ℛ R ((ℛ R k).right i)).eq, map_sum, Finset.mul_sum]
          exact Finset.sum_congr rfl fun _ _ ↦ by
            simp [Q, Algebra.TensorProduct.tmul_mul_tmul, mul_assoc]
      rw [h1, ← sum_coassoc Q k]
      simp only [Q, LinearMap.comp_apply, LinearEquiv.coe_coe, TensorProduct.assoc_symm_tmul,
        TensorProduct.map_tmul, LinearMap.mul'_apply, LinearMap.mulLeft_apply, LinearMap.id_apply]
      simp_rw [← TensorProduct.sum_tmul, ← Finset.mul_sum, idInv_left_cancel σ,
        ← Algebra.commutes _ a, ← Algebra.smul_def, TensorProduct.smul_tmul,
        ← TensorProduct.tmul_sum, Coalgebra.sum_counit_smul]

/-- Bijectivity of the left Hopf–Galois canonical map on `CleftDeform σ`. -/
theorem bijective_leftCanonicalMap :
    Function.Bijective
      (Coalgebra.LeftComoduleAlgebra.leftTotalCanonicalMap R (CocycleDeform σ)
        (CleftDeform σ)) := by
  let invL : CocycleDeform σ ⊗[R] CleftDeform σ →ₗ[R] CleftDeform σ ⊗[R] CleftDeform σ :=
    TensorProduct.map LinearMap.id (LinearMap.mul' R (CleftDeform σ)) ∘ₗ
      (TensorProduct.assoc R (CleftDeform σ) (CleftDeform σ) (CleftDeform σ)).toLinearMap ∘ₗ
      ((TensorProduct.map (linearEquiv σ).symm.toLinearMap (idInvMap σ) ∘ₗ Coalgebra.comul) ∘ₗ
        (CocycleDeform.linearEquiv σ).toLinearMap).rTensor (CleftDeform σ)
  have hcu (w : K) :
      ∑ i ∈ (ℛ R w).index, Coalgebra.counit (R := R) ((ℛ R w).right i) • (ℛ R w).left i = w := by
    have h := congrArg (TensorProduct.rid R K) (Coalgebra.sum_tmul_counit_eq (ℛ R w))
    simpa only [map_sum, TensorProduct.rid_tmul, one_smul] using h
  refine Function.bijective_iff_has_inverse.mpr ⟨invL, fun ab ↦ ?_, fun kb ↦ ?_⟩
  · induction ab using TensorProduct.inductionOn with
    | add _ _ hx hy => simp [hx, hy]
    | tmul a b =>
      rw [Coalgebra.LeftComoduleAlgebra.leftTotalCanonicalMap_tmul]
      let ak : K := linearEquiv σ a
      let P : K ⊗[R] (K ⊗[R] K) →ₗ[R] CleftDeform σ ⊗[R] CleftDeform σ := TensorProduct.map
        (linearEquiv σ).symm.toLinearMap
        (LinearMap.mulRight R b ∘ₗ LinearMap.mul' R (CleftDeform σ) ∘ₗ
          TensorProduct.map (idInvMap σ) (linearEquiv σ).symm.toLinearMap)
      have h1 : invL (Coalgebra.LeftComodule.lcoact a * (1 ⊗ₜ[R] b)) =
          ∑ i ∈ (ℛ R ak).index, ∑ j ∈ (ℛ R ((ℛ R ak).left i)).index,
            P ((((ℛ R ((ℛ R ak).left i)).left j)) ⊗ₜ[R]
              ((((ℛ R ((ℛ R ak).left i)).right j)) ⊗ₜ[R] (ℛ R ak).right i)) := by
        change invL (TensorProduct.map (CocycleDeform.linearEquiv σ).symm.toLinearMap
          (linearEquiv σ).symm.toLinearMap (Coalgebra.comul ak) * (1 ⊗ₜ[R] b)) = _
        rw [← (ℛ R ak).eq, map_sum, Finset.sum_mul, map_sum]
        exact Finset.sum_congr rfl fun i _ ↦ by
          simp [Algebra.TensorProduct.tmul_mul_tmul, invL, P,
            ← (ℛ R ((ℛ R ak).left i)).eq, TensorProduct.sum_tmul, map_sum, mul_assoc]
      rw [h1, sum_coassoc P ak]
      simp only [P, LinearMap.comp_apply, TensorProduct.map_tmul, LinearMap.mul'_apply,
        LinearMap.mulRight_apply, LinearEquiv.coe_toLinearMap]
      simp_rw [← TensorProduct.tmul_sum, ← Finset.sum_mul, idInv_left_cancel σ, ← Algebra.smul_def,
        ← TensorProduct.smul_tmul, ← TensorProduct.sum_tmul]
      simpa [ak, ← map_smul, ← map_sum] using
        congrArg (fun z ↦ (linearEquiv σ).symm z ⊗ₜ[R] b) (hcu ak)
  · induction kb using TensorProduct.inductionOn with
    | add _ _ hx hy => simp [hx, hy]
    | tmul k b =>
      let kk : K := CocycleDeform.linearEquiv σ k
      let Q : K ⊗[R] (K ⊗[R] K) →ₗ[R] CocycleDeform σ ⊗[R] CleftDeform σ := TensorProduct.map
        (CocycleDeform.linearEquiv σ).symm.toLinearMap
        (LinearMap.mulRight R b ∘ₗ LinearMap.mul' R (CleftDeform σ) ∘ₗ
          TensorProduct.map (linearEquiv σ).symm.toLinearMap (idInvMap σ))
      have h1 :
          Coalgebra.LeftComoduleAlgebra.leftTotalCanonicalMap R (CocycleDeform σ) (CleftDeform σ)
            (invL (k ⊗ₜ[R] b)) =
          ∑ i ∈ (ℛ R kk).index, ∑ j ∈ (ℛ R ((ℛ R kk).left i)).index,
            Q ((((ℛ R ((ℛ R kk).left i)).left j)) ⊗ₜ[R]
              ((((ℛ R ((ℛ R kk).left i)).right j)) ⊗ₜ[R] (ℛ R kk).right i)) := by
        simp only [invL, LinearMap.comp_apply, LinearMap.rTensor_tmul, LinearEquiv.coe_toLinearMap]
        change Coalgebra.LeftComoduleAlgebra.leftTotalCanonicalMap R (CocycleDeform σ)
          (CleftDeform σ) (TensorProduct.map LinearMap.id (LinearMap.mul' R (CleftDeform σ))
            ((TensorProduct.assoc R (CleftDeform σ) (CleftDeform σ) (CleftDeform σ))
              ((TensorProduct.map (linearEquiv σ).symm.toLinearMap (idInvMap σ)
                (Coalgebra.comul kk)) ⊗ₜ[R] b))) = _
        rw [← (ℛ R kk).eq, map_sum, TensorProduct.sum_tmul, map_sum, map_sum, map_sum]
        exact Finset.sum_congr rfl fun i _ ↦ by
          simp only [TensorProduct.map_tmul, LinearEquiv.coe_toLinearMap, TensorProduct.assoc_tmul,
            LinearMap.id_apply, LinearMap.mul'_apply,
            Coalgebra.LeftComoduleAlgebra.leftTotalCanonicalMap_tmul]
          change TensorProduct.map (CocycleDeform.linearEquiv σ).symm.toLinearMap
            (linearEquiv σ).symm.toLinearMap (Coalgebra.comul ((ℛ R kk).left i)) * _ = _
          rw [← (ℛ R ((ℛ R kk).left i)).eq, map_sum, Finset.sum_mul]
          exact Finset.sum_congr rfl fun _ _ ↦ by
            simp [Q, Algebra.TensorProduct.tmul_mul_tmul, mul_assoc]
      rw [h1, sum_coassoc Q kk]
      simp only [Q, LinearMap.comp_apply, TensorProduct.map_tmul, LinearMap.mul'_apply,
        LinearMap.mulRight_apply, LinearEquiv.coe_toLinearMap]
      simp_rw [← TensorProduct.tmul_sum, ← Finset.sum_mul, idInv_right_cancel σ, ← Algebra.smul_def,
        ← TensorProduct.smul_tmul, ← TensorProduct.sum_tmul]
      simpa [kk, ← map_smul, ← map_sum] using
        congrArg (fun z ↦ (CocycleDeform.linearEquiv σ).symm z ⊗ₜ[R] b) (hcu kk)

/-- **Schauenburg cleft bi-Galois theorem**: over a nontrivial commutative ring $R$, $K_\sigma$ is
a $(K^\sigma, K)$-bi-Galois object. -/
theorem isBiGaloisObject [Nontrivial R] :
    TauCeti.ComoduleAlgebra.IsBiGaloisObject R (CocycleDeform σ) K (CleftDeform σ) := by
  have : Nontrivial (CleftDeform σ) := ⟨⟨1, 0, fun h10 ↦ one_ne_zero (α := R) <| by
    simpa [Bialgebra.counit_one] using
      congrArg (fun z ↦ Coalgebra.counit (R := R) (linearEquiv σ z)) h10⟩⟩
  exact (TauCeti.ComoduleAlgebra.isBiGaloisObject_iff R (CocycleDeform σ) K (CleftDeform σ)).mpr
    ⟨inferInstance,
      (Coalgebra.LeftComoduleAlgebra.isLeftHopfGaloisObject_iff R _ _).mpr
        ⟨this, leftCoinvariants_eq_bot σ, bijective_leftCanonicalMap σ⟩,
      (TauCeti.ComoduleAlgebra.isRightHopfGaloisObject_iff R K _).mpr
        ⟨this, coinvariants_eq_bot σ, bijective_totalCanonicalMap σ⟩⟩
end BiGalois
end CleftDeform
end HopfAlgebra

namespace TauCeti.ComoduleAlgebra.CleavingMap
variable {R K A : Type*} [CommRing R] [Ring K] [HopfAlgebra R K]
  [Ring A] [Algebra R A] [ComoduleAlgebra R K A]

/-- **Doi–Takeuchi Hopf–Galois corollary**: every cleft right $K$-comodule algebra $(A, \Phi)$ with
$A^{\mathrm{co}\,K} = \bot$ and $R \hookrightarrow A$ injective over nontrivial $R$ is a right
$K$-Hopf–Galois object. -/
theorem isRightHopfGaloisObject (Φ : CleavingMap R K A) [Nontrivial R]
    (hcoinv : coinvariants R K A = ⊥) (hinj : Function.Injective (algebraMap R A)) :
    IsRightHopfGaloisObject R K A := by
  have : Nontrivial A := hinj.nontrivial
  let e := Φ.cleftEquiv hcoinv hinj
  let eL := e.toAlgEquiv.toLinearEquiv
  have hcomm : (totalCanonicalMap R K A).restrictScalars R ∘ₗ
      TensorProduct.map eL.toLinearMap eL.toLinearMap =
      TensorProduct.map eL.toLinearMap LinearMap.id ∘ₗ (totalCanonicalMap R K
        (HopfAlgebra.CleftDeform (Φ.measuringCocycle hcoinv hinj))).restrictScalars R :=
    TensorProduct.ext' fun x y ↦ by
      have hco := AlgHom.congr_fun e.map_coact' y
      simp only [AlgHom.comp_apply, coactAlgHom_apply] at hco
      simp only [LinearMap.comp_apply, TensorProduct.map_tmul, LinearMap.restrictScalars_apply,
        totalCanonicalMap_tmul, LinearEquiv.coe_toLinearMap]
      change (e.toAlgEquiv.toAlgHom x ⊗ₜ[R] (1 : K)) *
          Comodule.coact (R := R) (C := K) (e.toAlgEquiv.toAlgHom y) =
        Algebra.TensorProduct.map e.toAlgEquiv.toAlgHom (AlgHom.id R K)
          ((x ⊗ₜ[R] (1 : K)) * Comodule.coact (R := R) (C := K) y)
      rw [hco, map_mul, Algebra.TensorProduct.map_tmul, AlgHom.id_apply]
  have hbij : Function.Bijective ((totalCanonicalMap R K A).restrictScalars R ∘ₗ
      TensorProduct.map eL.toLinearMap eL.toLinearMap) :=
    hcomm ▸ (TensorProduct.congr eL (LinearEquiv.refl R K)).bijective.comp
      (HopfAlgebra.CleftDeform.bijective_totalCanonicalMap _)
  exact (isRightHopfGaloisObject_iff R K A).mpr
    ⟨this, hcoinv, (Function.Bijective.of_comp_iff _ (TensorProduct.congr eL eL).bijective).mp hbij⟩
end TauCeti.ComoduleAlgebra.CleavingMap
