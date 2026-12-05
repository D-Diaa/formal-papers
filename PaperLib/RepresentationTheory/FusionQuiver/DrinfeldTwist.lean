module

public import PaperLib.Algebra.HopfAlgebra.Maschke
public import PaperLib.Algebra.HopfAlgebra.TwoCocycleHopf
public import PaperLib.Algebra.Bialgebra.SweedlerFour
public import Mathlib.LinearAlgebra.Trace
public import TauCeti.Algebra.Bialgebra.Module.TensorProduct
public import TauCeti.Algebra.Category.HopfModuleCat.Monoidal
public import TauCeti.Algebra.HopfAlgebra.FiniteDual.Functoriality

/-!
# Dual Drinfeld Twists and Semisimple–Cosemisimple / Larson–Radford Theory

Over commutative rings and fields, this module constructs dual Drinfeld comultiplication twists
`HopfAlgebra.DrinfeldTwist` and `HopfAlgebra.DrinfeldTwistDeform` with their monoidal equivalence
of module categories `HopfAlgebra.DrinfeldTwist.modEquivalence`, together with
semisimple–cosemisimple duality `HopfAlgebra.isSemisimpleRing_convolutionDual_iff`, the
Larson–Radford involutive antipode criterion, and the Sweedler four-dimensional sharpness theorem
under standard Lean axioms.

## Main declarations

- `HopfAlgebra.DrinfeldTwist`, `HopfAlgebra.DrinfeldTwist.twistUnit`,
  `HopfAlgebra.DrinfeldTwistDeform`, `HopfAlgebra.DrinfeldTwist.modEquivalence`.
- `HopfAlgebra.isSemisimpleRing_convolutionDual_iff`,
  `HopfAlgebra.counit_mul_cointegral_one_eq_trace_antipode_sq`,
  `HopfAlgebra.semisimple_and_unimodular_of_antipode_sq_eq_id`,
  `HopfAlgebra.SweedlerFour.antipode_pow_four_and_not_semisimple`.
-/

open scoped Coalgebra TensorProduct
open Coalgebra WithConv CategoryTheory MonoidalCategory
open PaperLib.Algebra.TensorProduct (include12 include23 include12_tmul include23_tmul)

@[expose] public section

namespace HopfAlgebra

/-! ### 1. Dual Drinfeld Twists, Twisted Hopf Algebras $H^J$, and Module Categories -/

/-- A **Drinfeld $2$-cocycle twist** $J \in (H \otimes_R H)^\times$ on an $R$-Hopf algebra $H$. -/
@[ext] structure DrinfeldTwist (R H : Type*) [CommSemiring R] [Semiring H] [HopfAlgebra R H] where
  /-- Underlying invertible $2$-tensor $J \in (H \otimes_R H)^\times$. -/
  val : (H ⊗[R] H)ˣ
  /-- Left counit normalization $(\varepsilon \otimes \mathrm{id})(J) = 1_H$. -/
  counit_left : TensorProduct.lid R H ((Coalgebra.counit (R := R)).rTensor H (val : H ⊗[R] H)) = 1
  /-- Right counit normalization $(\mathrm{id} \otimes \varepsilon)(J) = 1_H$. -/
  counit_right : TensorProduct.rid R H ((Coalgebra.counit (R := R)).lTensor H (val : H ⊗[R] H)) = 1
  /-- Dual pentagon ($2$-cocycle) identity $J_{12}(\Delta \otimes \mathrm{id})(J) =
  J_{23}(\mathrm{id} \otimes \Delta)(J)$ in $H \otimes_R (H \otimes_R H)$. -/
  pentagon : include12 H (val : H ⊗[R] H) *
      TensorProduct.assoc R H H H ((Coalgebra.comul (R := R)).rTensor H (val : H ⊗[R] H)) =
    include23 H (val : H ⊗[R] H) *
      (Coalgebra.comul (R := R)).lTensor H (val : H ⊗[R] H)

namespace DrinfeldTwist
section Basic
variable {R H : Type*} [CommRing R] [Ring H] [HopfAlgebra R H]

variable (R H) in
/-- Trivial Drinfeld twist $J = 1 \otimes 1$. -/
def trivial : DrinfeldTwist R H where
  val := 1
  counit_left := by simp [Algebra.TensorProduct.one_def]
  counit_right := by simp [Algebra.TensorProduct.one_def]
  pentagon := by simp [Algebra.TensorProduct.one_def, Bialgebra.comul_one]

@[simp, grind =] theorem trivial_val : (trivial R H).val = 1 := (rfl)

instance : Inhabited (DrinfeldTwist R H) := ⟨trivial R H⟩

private theorem counit_left_inv (J : DrinfeldTwist R H) :
    TensorProduct.lid R H ((Coalgebra.counit (R := R)).rTensor H (↑J.val⁻¹ : H ⊗[R] H)) = 1 := by
  let f : H ⊗[R] H →ₐ[R] H := (Algebra.TensorProduct.lid R H).toAlgHom.comp
    (Algebra.TensorProduct.map (Bialgebra.counitAlgHom R H) (AlgHom.id R H))
  have hf (z : H ⊗[R] H) :
      f z = TensorProduct.lid R H ((Coalgebra.counit (R := R)).rTensor H z) := by
    induction z using TensorProduct.inductionOn with
    | add _ _ hx hy => simp only [map_add, hx, hy]
    | tmul _ _ => rfl
  have hmul := f.map_mul (J.val : H ⊗[R] H) (↑J.val⁻¹)
  rw [Units.mul_inv, map_one] at hmul
  change 1 = f (J.val : H ⊗[R] H) * f (↑J.val⁻¹ : H ⊗[R] H) at hmul
  rw [hf, hf, J.counit_left, one_mul] at hmul
  exact hmul.symm

private theorem counit_right_inv (J : DrinfeldTwist R H) :
    TensorProduct.rid R H ((Coalgebra.counit (R := R)).lTensor H (↑J.val⁻¹ : H ⊗[R] H)) = 1 := by
  let f : H ⊗[R] H →ₐ[R] H := (Algebra.TensorProduct.rid R R H).toAlgHom.comp
    (Algebra.TensorProduct.map (AlgHom.id R H) (Bialgebra.counitAlgHom R H))
  have hf (z : H ⊗[R] H) :
      f z = TensorProduct.rid R H ((Coalgebra.counit (R := R)).lTensor H z) := by
    induction z using TensorProduct.inductionOn with
    | add _ _ hx hy => simp only [map_add, hx, hy]
    | tmul _ _ => rfl
  have hmul := f.map_mul (J.val : H ⊗[R] H) (↑J.val⁻¹)
  rw [Units.mul_inv, map_one] at hmul
  change 1 = f (J.val : H ⊗[R] H) * f (↑J.val⁻¹ : H ⊗[R] H) at hmul
  rw [hf, hf, J.counit_right, one_mul] at hmul
  exact hmul.symm

/-- Canonical antipode twist unit $u_J = \mu_H((\mathrm{id} \otimes S)(J)) \in H^\times$ with
inverse $u_J^{-1} = \mu_H((S \otimes \mathrm{id})(J^{-1}))$. -/
noncomputable def twistUnit (J : DrinfeldTwist R H) : Hˣ :=
  let uMap : H ⊗[R] H →ₗ[R] H := LinearMap.mul' R H ∘ₗ TensorProduct.map LinearMap.id (antipode R)
  let vMap : H ⊗[R] H →ₗ[R] H := LinearMap.mul' R H ∘ₗ TensorProduct.map (antipode R) LinearMap.id
  let d12Alg : H ⊗[R] H →ₐ[R] H ⊗[R] (H ⊗[R] H) :=
    (Algebra.TensorProduct.assoc R R R H H H).toAlgHom.comp
      (Algebra.TensorProduct.map (Bialgebra.comulAlgHom R H) (AlgHom.id R H))
  let d23Alg : H ⊗[R] H →ₐ[R] H ⊗[R] (H ⊗[R] H) :=
    Algebra.TensorProduct.map (AlgHom.id R H) (Bialgebra.comulAlgHom R H)
  let j12 := Units.map (include12 (R := R) H).toMonoidHom J.val
  let j23 := Units.map (include23 (R := R) H).toMonoidHom J.val
  let d12 := Units.map d12Alg.toMonoidHom J.val
  let d23 := Units.map d23Alg.toMonoidHom J.val
  have hp : j12 * d12 = j23 * d23 := Units.ext <| by
    have hd12 (z : H ⊗[R] H) :
        d12Alg z = TensorProduct.assoc R H H H ((Coalgebra.comul (R := R)).rTensor H z) := by
      induction z using TensorProduct.inductionOn with
      | add _ _ hx hy => simp only [map_add, hx, hy]
      | tmul _ _ => rfl
    have hd23 (z : H ⊗[R] H) : d23Alg z = (Coalgebra.comul (R := R)).lTensor H z := by
      induction z using TensorProduct.inductionOn with
      | add _ _ hx hy => simp only [map_add, hx, hy]
      | tmul _ _ => rfl
    simpa [j12, j23, d12, d23, hd12, hd23] using J.pentagon
  have hp1 : (↑(j23⁻¹ * j12) : H ⊗[R] (H ⊗[R] H)) = ↑(d23 * d12⁻¹) :=
    congrArg Units.val (inv_mul_eq_iff_eq_mul.mpr (by rw [← mul_assoc, ← hp, mul_inv_cancel_right]))
  have hp2 : (↑(j12⁻¹ * j23) : H ⊗[R] (H ⊗[R] H)) = ↑(d12 * d23⁻¹) :=
    congrArg Units.val (inv_mul_eq_iff_eq_mul.mpr (by rw [← mul_assoc, hp, mul_inv_cancel_right]))
  { val := uMap (J.val : H ⊗[R] H)
    inv := vMap (↑J.val⁻¹ : H ⊗[R] H)
    val_inv := by
      let Ψ : H ⊗[R] (H ⊗[R] H) →ₗ[R] H := LinearMap.mul' R H ∘ₗ
        TensorProduct.map LinearMap.id
          (LinearMap.mul' R H ∘ₗ TensorProduct.map (antipode R) LinearMap.id)
      have hL (w z : H ⊗[R] H) : Ψ (include23 H w *
          include12 H z) = uMap z * vMap w := by
        induction w using TensorProduct.inductionOn with
        | add _ _ h₁ h₂ => simp only [map_add, add_mul, mul_add, h₁, h₂]
        | tmul i₁ i₂ =>
          induction z using TensorProduct.inductionOn with
          | add _ _ h₁ h₂ => simp only [map_add, mul_add, add_mul, h₁, h₂]
          | tmul j₁ j₂ =>
            simp [Ψ, uMap, vMap, include23_tmul,
              include12_tmul, Algebra.TensorProduct.tmul_mul_tmul,
              antipode_mul_antidistrib, mul_assoc]
      have hR (z w : H ⊗[R] H) : Ψ (d23Alg z * d12Alg w) =
          TensorProduct.rid R H ((Coalgebra.counit (R := R)).lTensor H z) *
            TensorProduct.lid R H ((Coalgebra.counit (R := R)).rTensor H w) := by
        induction z using TensorProduct.inductionOn with
        | add _ _ h₁ h₂ => simp only [map_add, add_mul, h₁, h₂]
        | tmul j₁ j₂ =>
          induction w using TensorProduct.inductionOn with
          | add _ _ h₁ h₂ => simp only [map_add, mul_add, h₁, h₂]
          | tmul i₁ i₂ =>
            change Ψ ((j₁ ⊗ₜ[R] Coalgebra.comul j₂) *
              TensorProduct.assoc R H H H (Coalgebra.comul i₁ ⊗ₜ[R] i₂)) = _
            rw [← (ℛ R j₂).eq, ← (ℛ R i₁).eq, TensorProduct.tmul_sum, TensorProduct.sum_tmul,
              map_sum, Finset.sum_mul, map_sum]
            have hS1 : ∑ k ∈ (ℛ R i₁).index, (ℛ R i₁).left k * antipode R ((ℛ R i₁).right k) =
                algebraMap R H (Coalgebra.counit i₁) := by
              simpa [← (ℛ R i₁).eq, map_sum] using mul_antipode_lTensor_comul_apply (R := R) i₁
            have hS2 : ∑ l ∈ (ℛ R j₂).index, antipode R ((ℛ R j₂).left l) * (ℛ R j₂).right l =
                algebraMap R H (Coalgebra.counit j₂) := by
              simpa [← (ℛ R j₂).eq, map_sum] using mul_antipode_rTensor_comul_apply (R := R) j₂
            calc _ = ∑ l ∈ (ℛ R j₂).index, j₁ * (
                    (∑ k ∈ (ℛ R i₁).index, (ℛ R i₁).left k * antipode R ((ℛ R i₁).right k)) *
                    (antipode R ((ℛ R j₂).left l) * (ℛ R j₂).right l) * i₂) :=
                  Finset.sum_congr rfl fun l _ ↦ by
                    rw [Finset.mul_sum, map_sum]
                    simp only [Finset.sum_mul, Finset.mul_sum]
                    exact Finset.sum_congr rfl fun k _ ↦ by
                      simp only [Ψ, LinearMap.comp_apply, TensorProduct.assoc_tmul,
                        Algebra.TensorProduct.tmul_mul_tmul, TensorProduct.map_tmul,
                        LinearMap.id_apply, LinearMap.mul'_apply, antipode_mul_antidistrib,
                        mul_assoc]
              _ = j₁ * ((algebraMap R H (Coalgebra.counit i₁) *
                    (∑ l ∈ (ℛ R j₂).index,
                      antipode R ((ℛ R j₂).left l) * (ℛ R j₂).right l)) * i₂) := by
                  simp_rw [hS1, ← Finset.mul_sum, ← Finset.sum_mul, ← Finset.mul_sum]
              _ = _ := by
                  rw [hS2]
                  simp [Algebra.algebraMap_eq_smul_one, smul_smul, mul_comm]
      have key := congrArg Ψ hp1
      simpa [j23, j12, d23, d12, ← map_inv, hL, hR, J.counit_right, J.counit_left_inv] using key
    inv_val := by
      let Ψ' : H ⊗[R] (H ⊗[R] H) →ₗ[R] H := LinearMap.mul' R H ∘ₗ
        TensorProduct.map (antipode R)
          (LinearMap.mul' R H ∘ₗ TensorProduct.map LinearMap.id (antipode R))
      have hL (w z : H ⊗[R] H) : Ψ' (include12 H w *
          include23 H z) = vMap w * uMap z := by
        induction w using TensorProduct.inductionOn with
        | add _ _ h₁ h₂ => simp only [map_add, add_mul, h₁, h₂]
        | tmul i₁ i₂ =>
          induction z using TensorProduct.inductionOn with
          | add _ _ h₁ h₂ => simp only [map_add, mul_add, h₁, h₂]
          | tmul j₁ j₂ =>
            simp [Ψ', uMap, vMap, include23_tmul,
              include12_tmul, Algebra.TensorProduct.tmul_mul_tmul, mul_assoc]
      have hR (z w : H ⊗[R] H) : Ψ' (d12Alg z * d23Alg w) =
          antipode R (TensorProduct.rid R H ((Coalgebra.counit (R := R)).lTensor H w)) *
            antipode R (TensorProduct.lid R H ((Coalgebra.counit (R := R)).rTensor H z)) := by
        induction z using TensorProduct.inductionOn with
        | add _ _ h₁ h₂ => simp only [map_add, add_mul, mul_add, h₁, h₂]
        | tmul j₁ j₂ =>
          induction w using TensorProduct.inductionOn with
          | add _ _ h₁ h₂ => simp only [map_add, mul_add, add_mul, h₁, h₂]
          | tmul i₁ i₂ =>
            change Ψ' (TensorProduct.assoc R H H H (Coalgebra.comul j₁ ⊗ₜ[R] j₂) *
              (i₁ ⊗ₜ[R] Coalgebra.comul i₂)) = _
            rw [← (ℛ R j₁).eq, ← (ℛ R i₂).eq, TensorProduct.sum_tmul, TensorProduct.tmul_sum,
              map_sum, Finset.sum_mul, map_sum]
            have hS1 : ∑ k ∈ (ℛ R j₁).index, antipode R ((ℛ R j₁).left k) * (ℛ R j₁).right k =
                algebraMap R H (Coalgebra.counit j₁) := by
              simpa [← (ℛ R j₁).eq, map_sum] using mul_antipode_rTensor_comul_apply (R := R) j₁
            have hS2 : ∑ l ∈ (ℛ R i₂).index, (ℛ R i₂).left l * antipode R ((ℛ R i₂).right l) =
                algebraMap R H (Coalgebra.counit i₂) := by
              simpa [← (ℛ R i₂).eq, map_sum] using mul_antipode_lTensor_comul_apply (R := R) i₂
            calc _ = ∑ k ∈ (ℛ R j₁).index, antipode R i₁ * (antipode R ((ℛ R j₁).left k) *
                    (ℛ R j₁).right k) *
                    (∑ l ∈ (ℛ R i₂).index, (ℛ R i₂).left l * antipode R ((ℛ R i₂).right l)) *
                    antipode R j₂ :=
                  Finset.sum_congr rfl fun k _ ↦ by
                    rw [Finset.mul_sum, map_sum]
                    simp only [Finset.sum_mul, Finset.mul_sum]
                    exact Finset.sum_congr rfl fun l _ ↦ by
                      simp only [Ψ', LinearMap.comp_apply, TensorProduct.assoc_tmul,
                        Algebra.TensorProduct.tmul_mul_tmul, TensorProduct.map_tmul,
                        LinearMap.id_apply, LinearMap.mul'_apply, antipode_mul_antidistrib,
                        mul_assoc]
              _ = (antipode R i₁ * (∑ k ∈ (ℛ R j₁).index,
                    antipode R ((ℛ R j₁).left k) * (ℛ R j₁).right k)) *
                  algebraMap R H (Coalgebra.counit i₂) * antipode R j₂ := by
                  simp_rw [hS2]
                  rw [← Finset.sum_mul, ← Finset.sum_mul, ← Finset.mul_sum]
              _ = _ := by
                  rw [hS1]
                  simp [Algebra.algebraMap_eq_smul_one, smul_smul, mul_comm]
      have key := congrArg Ψ' hp2
      simpa [j12, j23, d12, d23, ← map_inv, hL, hR, J.counit_left, J.counit_right_inv,
        HopfAlgebra.antipode_one] using key }

@[simp, grind =] theorem twistUnit_val (J : DrinfeldTwist R H) :
    (J.twistUnit : H) =
      LinearMap.mul' R H (TensorProduct.map LinearMap.id (antipode R) (J.val : H ⊗[R] H)) := (rfl)

@[simp, grind =] theorem twistUnit_inv_val (J : DrinfeldTwist R H) :
    (↑J.twistUnit⁻¹ : H) =
      LinearMap.mul' R H (TensorProduct.map (antipode R) LinearMap.id (↑J.val⁻¹ : H ⊗[R] H)) :=
  (rfl)

private theorem sum_antipode_twistUnitInv_mul (J : DrinfeldTwist R H) :
    LinearMap.mul' R H (TensorProduct.map (LinearMap.mulRight R (↑J.twistUnit⁻¹ : H) ∘ₗ antipode R)
      LinearMap.id (J.val : H ⊗[R] H)) = 1 := by
  let B : (H ⊗[R] H) ⊗[R] (H ⊗[R] H) →ₗ[R] H :=
    (LinearMap.mul' R H ∘ₗ TensorProduct.map (antipode R) LinearMap.id) ∘ₗ
      LinearMap.mul' R (H ⊗[R] H)
  have h1 : B (↑J.val⁻¹ ⊗ₜ[R] (J.val : H ⊗[R] H)) = 1 := by
    simp [B, Units.inv_mul, Algebra.TensorProduct.one_def, HopfAlgebra.antipode_one]
  have h2 (u v : H ⊗[R] H) : B (u ⊗ₜ[R] v) = LinearMap.mul' R H
      (TensorProduct.map (LinearMap.mulRight R
        (LinearMap.mul' R H (TensorProduct.map (antipode R) LinearMap.id u)) ∘ₗ antipode R)
        LinearMap.id v) := by
    induction v using TensorProduct.inductionOn with
    | add _ _ h₁ h₂ => simp only [TensorProduct.tmul_add, map_add, h₁, h₂]
    | tmul j₁ j₂ =>
      induction u using TensorProduct.inductionOn with
      | add _ _ h₁ h₂ =>
        simp only [TensorProduct.add_tmul, map_add, TensorProduct.map_tmul, LinearMap.comp_apply,
          LinearMap.mulRight_apply, LinearMap.id_apply, LinearMap.mul'_apply, mul_add]
          at h₁ h₂ ⊢
        rw [h₁, h₂]
      | tmul i₁ i₂ =>
        simp [B, Algebra.TensorProduct.tmul_mul_tmul, antipode_mul_antidistrib, mul_assoc]
  exact (h2 _ _).symm.trans h1

private theorem sum_mul_twistUnit_antipode (J : DrinfeldTwist R H) :
    LinearMap.mul' R H (TensorProduct.map (LinearMap.mulRight R (J.twistUnit : H)) (antipode R)
      (↑J.val⁻¹ : H ⊗[R] H)) = 1 := by
  let B : (H ⊗[R] H) ⊗[R] (H ⊗[R] H) →ₗ[R] H :=
    (LinearMap.mul' R H ∘ₗ TensorProduct.map LinearMap.id (antipode R)) ∘ₗ
      LinearMap.mul' R (H ⊗[R] H)
  have h1 : B (↑J.val⁻¹ ⊗ₜ[R] (J.val : H ⊗[R] H)) = 1 := by
    simp [B, Units.inv_mul, Algebra.TensorProduct.one_def, HopfAlgebra.antipode_one]
  have h2 (u v : H ⊗[R] H) : B (u ⊗ₜ[R] v) = LinearMap.mul' R H
      (TensorProduct.map (LinearMap.mulRight R
        (LinearMap.mul' R H (TensorProduct.map LinearMap.id (antipode R) v))) (antipode R) u) := by
    induction u using TensorProduct.inductionOn with
    | add _ _ h₁ h₂ => simp only [TensorProduct.add_tmul, map_add, h₁, h₂]
    | tmul i₁ i₂ =>
      induction v using TensorProduct.inductionOn with
      | add _ _ h₁ h₂ =>
        simp only [TensorProduct.tmul_add, map_add, TensorProduct.map_tmul,
          LinearMap.mulRight_apply, LinearMap.mul'_apply, mul_add, add_mul] at h₁ h₂ ⊢
        rw [h₁, h₂]
      | tmul j₁ j₂ =>
        simp [B, Algebra.TensorProduct.tmul_mul_tmul, antipode_mul_antidistrib, mul_assoc]
  exact (h2 _ _).symm.trans h1
end Basic
end DrinfeldTwist

/-- Comultiplication-twisted Hopf algebra carrier $H^J$ for a Drinfeld twist
$J \in (H \otimes_R H)^\times$, retaining the algebra and counit of $H$ with twisted coproduct
$\Delta^J(h) = J\,\Delta(h)\,J^{-1}$ and antipode $S^J(h) = u_J S(h) u_J^{-1}$. -/
def DrinfeldTwistDeform {R H : Type*} [CommRing R] [Ring H] [HopfAlgebra R H]
    (_J : DrinfeldTwist R H) : Type _ := H

namespace DrinfeldTwistDeform
variable {R H : Type*} [CommRing R] [Ring H] [HopfAlgebra R H] (J : DrinfeldTwist R H)

instance instRing : Ring (DrinfeldTwistDeform J) := inferInstanceAs (Ring H)

instance instAlgebra : Algebra R (DrinfeldTwistDeform J) := inferInstanceAs (Algebra R H)

/-- Canonical $R$-algebra isomorphism `DrinfeldTwistDeform J ≃ₐ[R] H`. -/
def algEquiv : DrinfeldTwistDeform J ≃ₐ[R] H := AlgEquiv.refl

/-- Twisted comultiplication `h ↦ J * Δ(h) * J⁻¹` as an $R$-algebra homomorphism. -/
noncomputable def comulAlg :
    DrinfeldTwistDeform J →ₐ[R] DrinfeldTwistDeform J ⊗[R] DrinfeldTwistDeform J :=
  (Algebra.TensorProduct.congr (algEquiv J).symm (algEquiv J).symm).toAlgHom.comp
    { toFun h := (J.val : H ⊗[R] H) * Coalgebra.comul (R := R) (A := H) (algEquiv J h) *
        (↑J.val⁻¹ : H ⊗[R] H)
      map_one' := by
        rw [map_one, Bialgebra.comul_one, mul_one, Units.mul_inv]
      map_mul' x y := by
        rw [map_mul, Bialgebra.comul_mul]
        calc (J.val : H ⊗[R] H) * (Coalgebra.comul (R := R) (A := H) (algEquiv J x) *
              Coalgebra.comul (R := R) (A := H) (algEquiv J y)) * (↑J.val⁻¹ : H ⊗[R] H)
            = (J.val : H ⊗[R] H) * (Coalgebra.comul (R := R) (A := H) (algEquiv J x) *
                ((↑J.val⁻¹ : H ⊗[R] H) * (J.val : H ⊗[R] H)) *
                Coalgebra.comul (R := R) (A := H) (algEquiv J y)) * (↑J.val⁻¹ : H ⊗[R] H) := by
              rw [Units.inv_mul, mul_one]
          _ = _ := by simp only [mul_assoc]
      map_zero' := by simp
      map_add' x y := by simp [mul_add, add_mul]
      commutes' r := by
        rw [AlgEquiv.commutes]
        change (J.val : H ⊗[R] H) * Bialgebra.comulAlgHom R H (algebraMap R H r) *
          (↑J.val⁻¹ : H ⊗[R] H) = algebraMap R (H ⊗[R] H) r
        rw [AlgHom.commutes, ← Algebra.commutes _ (J.val : H ⊗[R] H), mul_assoc, Units.mul_inv,
          mul_one] }

@[simp, grind =] theorem congr_comulAlg (h : DrinfeldTwistDeform J) :
    TensorProduct.congr (algEquiv J).toLinearEquiv (algEquiv J).toLinearEquiv (comulAlg J h) =
      (J.val : H ⊗[R] H) * Coalgebra.comul (R := R) (A := H) (algEquiv J h) *
        (↑J.val⁻¹ : H ⊗[R] H) := by
  let e2 := Algebra.TensorProduct.congr (algEquiv J) (algEquiv J)
  change e2 (e2.symm _) = _
  exact e2.apply_symm_apply _

noncomputable instance instCoalgebra : Coalgebra R (DrinfeldTwistDeform J) where
  comul := (comulAlg J).toLinearMap
  counit := Coalgebra.counit (R := R) (A := H) ∘ₗ (algEquiv J).toLinearMap
  coassoc := by
    apply LinearMap.ext; intro h
    let e := (algEquiv J).toLinearEquiv
    let e2 := TensorProduct.congr e e
    let e3 := TensorProduct.congr e e2
    apply e3.injective
    let d1 := Algebra.TensorProduct.map (Bialgebra.comulAlgHom R H) (AlgHom.id R H)
    let d2 := Algebra.TensorProduct.map (AlgHom.id R H) (Bialgebra.comulAlgHom R H)
    let α := (Algebra.TensorProduct.assoc R R R H H H).toAlgHom
    have hL : e3 (TensorProduct.assoc R (DrinfeldTwistDeform J) (DrinfeldTwistDeform J)
        (DrinfeldTwistDeform J) ((comulAlg J).toLinearMap.rTensor _ (comulAlg J h))) =
        include12 H (J.val : H ⊗[R] H) *
          (α (d1 (J.val : H ⊗[R] H)) * α (d1 (Coalgebra.comul (R := R) (A := H) (algEquiv J h))) *
            α (d1 (↑J.val⁻¹ : H ⊗[R] H))) *
          include12 H (↑J.val⁻¹ : H ⊗[R] H) := by
      have eq (z : DrinfeldTwistDeform J ⊗[R] DrinfeldTwistDeform J) :
          e3 (TensorProduct.assoc R (DrinfeldTwistDeform J) (DrinfeldTwistDeform J)
            (DrinfeldTwistDeform J) ((comulAlg J).toLinearMap.rTensor _ z)) =
            include12 H (J.val : H ⊗[R] H) * α (d1 (e2 z)) *
              include12 H (↑J.val⁻¹ : H ⊗[R] H) := by
        induction z using TensorProduct.inductionOn with
        | add _ _ hx hy => simp only [map_add, mul_add, add_mul, hx, hy]
        | tmul a b =>
          have h1 (w : DrinfeldTwistDeform J ⊗[R] DrinfeldTwistDeform J) :
              e3 (TensorProduct.assoc R (DrinfeldTwistDeform J) (DrinfeldTwistDeform J)
                (DrinfeldTwistDeform J) (w ⊗ₜ[R] b)) =
                TensorProduct.assoc R H H H (e2 w ⊗ₜ[R] algEquiv J b) := by
            induction w using TensorProduct.inductionOn with
            | add _ _ h₁ h₂ => simp only [TensorProduct.add_tmul, map_add, h₁, h₂]
            | tmul _ _ => simp [e3, e2, e]
          rw [LinearMap.rTensor_tmul, AlgHom.toLinearMap_apply, h1, congr_comulAlg]
          have m1 (u v : H ⊗[R] H) (c : H) : TensorProduct.assoc R H H H ((u * v) ⊗ₜ[R] c) =
              include12 H u * TensorProduct.assoc R H H H (v ⊗ₜ[R] c) := by
            induction u using TensorProduct.inductionOn with
            | add _ _ h₁ h₂ => simp only [add_mul, TensorProduct.add_tmul, map_add, h₁, h₂]
            | tmul _ _ =>
              induction v using TensorProduct.inductionOn with
              | add _ _ h₁ h₂ => simp only [mul_add, TensorProduct.add_tmul, map_add, h₁, h₂]
              | tmul _ _ =>
                simp [include12_tmul, Algebra.TensorProduct.tmul_mul_tmul]
          have m2 (u v : H ⊗[R] H) (c : H) : TensorProduct.assoc R H H H ((u * v) ⊗ₜ[R] c) =
              TensorProduct.assoc R H H H (u ⊗ₜ[R] c) * include12 H v := by
            induction u using TensorProduct.inductionOn with
            | add _ _ h₁ h₂ => simp only [add_mul, TensorProduct.add_tmul, map_add, h₁, h₂]
            | tmul _ _ =>
              induction v using TensorProduct.inductionOn with
              | add _ _ h₁ h₂ => simp only [mul_add, TensorProduct.add_tmul, map_add, h₁, h₂]
              | tmul _ _ =>
                simp [include12_tmul, Algebra.TensorProduct.tmul_mul_tmul]
          have ha (w : H ⊗[R] H) (c : H) : TensorProduct.assoc R H H H (w ⊗ₜ[R] c) =
              α (w ⊗ₜ[R] c) := by
            induction w using TensorProduct.inductionOn with
            | add _ _ h₁ h₂ => simp only [TensorProduct.add_tmul, map_add, h₁, h₂]
            | tmul _ _ => rfl
          rw [m2, m1, ha]; simp [e2, e, d1]
      rw [eq, congr_comulAlg]; simp [map_mul, mul_assoc]
    have hR : e3 ((comulAlg J).toLinearMap.lTensor _ (comulAlg J h)) =
        include23 H (J.val : H ⊗[R] H) *
          (d2 (J.val : H ⊗[R] H) * d2 (Coalgebra.comul (R := R) (A := H) (algEquiv J h)) *
            d2 (↑J.val⁻¹ : H ⊗[R] H)) *
          include23 H (↑J.val⁻¹ : H ⊗[R] H) := by
      have eq (z : DrinfeldTwistDeform J ⊗[R] DrinfeldTwistDeform J) :
          e3 ((comulAlg J).toLinearMap.lTensor _ z) =
            include23 H (J.val : H ⊗[R] H) * d2 (e2 z) *
              include23 H (↑J.val⁻¹ : H ⊗[R] H) := by
        induction z using TensorProduct.inductionOn with
        | add _ _ hx hy => simp only [map_add, mul_add, add_mul, hx, hy]
        | tmul a b =>
          rw [LinearMap.lTensor_tmul, AlgHom.toLinearMap_apply]
          change e a ⊗ₜ[R] e2 (comulAlg J b) = _
          rw [congr_comulAlg]
          have m1 (c : H) (u v : H ⊗[R] H) : c ⊗ₜ[R] (u * v) =
              include23 H u * (c ⊗ₜ[R] v) := by
            induction u using TensorProduct.inductionOn with
            | add _ _ h₁ h₂ => simp [add_mul, TensorProduct.tmul_add, h₁, h₂]
            | tmul _ _ =>
              simp [include23_tmul, Algebra.TensorProduct.tmul_mul_tmul]
          have m2 (c : H) (u v : H ⊗[R] H) : c ⊗ₜ[R] (u * v) =
              (c ⊗ₜ[R] u) * include23 H v := by
            induction v using TensorProduct.inductionOn with
            | add _ _ h₁ h₂ => simp [mul_add, TensorProduct.tmul_add, h₁, h₂]
            | tmul _ _ =>
              simp [include23_tmul, Algebra.TensorProduct.tmul_mul_tmul]
          rw [m2, m1]; simp [e2, e, d2]
      rw [eq, congr_comulAlg]; simp [map_mul, mul_assoc]
    have e1 (z : H ⊗[R] H) :
        α (d1 z) = TensorProduct.assoc R H H H (Coalgebra.comul.rTensor H z) := by
      induction z using TensorProduct.inductionOn with
      | add _ _ hx hy => simp [hx, hy]
      | tmul _ _ => rfl
    have e2' (z : H ⊗[R] H) : d2 z = Coalgebra.comul.lTensor H z := by
      induction z using TensorProduct.inductionOn with
      | add _ _ hx hy => simp [hx, hy]
      | tmul _ _ => rfl
    have hp : include12 H (J.val : H ⊗[R] H) * α (d1 (J.val : H ⊗[R] H)) =
        include23 H (J.val : H ⊗[R] H) * d2 (J.val : H ⊗[R] H) := by
      rw [e1, e2']; exact J.pentagon
    have hpinv : α (d1 (↑J.val⁻¹ : H ⊗[R] H)) *
        include12 H (↑J.val⁻¹ : H ⊗[R] H) =
        d2 (↑J.val⁻¹ : H ⊗[R] H) * include23 H (↑J.val⁻¹ : H ⊗[R] H) := by
      have hmul :
          (include12 H (J.val : H ⊗[R] H) * α (d1 (J.val : H ⊗[R] H))) *
            (α (d1 (↑J.val⁻¹ : H ⊗[R] H)) *
              include12 H (↑J.val⁻¹ : H ⊗[R] H)) = 1 := by
        calc _ = include12 H (J.val : H ⊗[R] H) *
                (α (d1 (J.val : H ⊗[R] H)) * α (d1 (↑J.val⁻¹ : H ⊗[R] H))) *
                include12 H (↑J.val⁻¹ : H ⊗[R] H) := by simp [mul_assoc]
          _ = 1 := by simp [← map_mul]
      have hl : (d2 (↑J.val⁻¹ : H ⊗[R] H) *
            include23 H (↑J.val⁻¹ : H ⊗[R] H)) *
          (include23 H (J.val : H ⊗[R] H) * d2 (J.val : H ⊗[R] H)) = 1 := by
        calc _ = d2 (↑J.val⁻¹ : H ⊗[R] H) *
                (include23 H (↑J.val⁻¹ : H ⊗[R] H) *
                  include23 H (J.val : H ⊗[R] H)) *
                d2 (J.val : H ⊗[R] H) := by simp [mul_assoc]
          _ = 1 := by simp [← map_mul]
      calc α (d1 (↑J.val⁻¹ : H ⊗[R] H)) * include12 H (↑J.val⁻¹ : H ⊗[R] H)
          = (d2 (↑J.val⁻¹ : H ⊗[R] H) * include23 H (↑J.val⁻¹ : H ⊗[R] H)) *
              (include23 H (J.val : H ⊗[R] H) * d2 (J.val : H ⊗[R] H)) *
              (α (d1 (↑J.val⁻¹ : H ⊗[R] H)) *
                include12 H (↑J.val⁻¹ : H ⊗[R] H)) := by rw [hl, one_mul]
        _ = _ := by rw [← hp, mul_assoc, hmul, mul_one]
    have hco : α (d1 (Coalgebra.comul (R := R) (A := H) (algEquiv J h))) =
        d2 (Coalgebra.comul (R := R) (A := H) (algEquiv J h)) := by
      rw [e1, e2']; exact Coalgebra.coassoc_apply (algEquiv J h)
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, AlgHom.toLinearMap_apply]
    rw [hL, hR, hco]
    calc _ = (include12 H (J.val : H ⊗[R] H) * α (d1 (J.val : H ⊗[R] H))) *
            d2 (Coalgebra.comul (R := R) (A := H) (algEquiv J h)) *
            (α (d1 (↑J.val⁻¹ : H ⊗[R] H)) *
              include12 H (↑J.val⁻¹ : H ⊗[R] H)) := by simp [mul_assoc]
      _ = _ := by rw [hp, hpinv]; simp [mul_assoc]
  rTensor_counit_comp_comul := by
    apply LinearMap.ext; intro h
    let e := (algEquiv J).toLinearEquiv
    apply (TensorProduct.congr (LinearEquiv.refl R R) e).injective
    apply (TensorProduct.lid R H).injective
    let f : H ⊗[R] H →ₐ[R] H := (Algebra.TensorProduct.lid R H).toAlgHom.comp
      (Algebra.TensorProduct.map (Bialgebra.counitAlgHom R H) (AlgHom.id R H))
    have hf (z : H ⊗[R] H) :
        TensorProduct.lid R H ((Coalgebra.counit (R := R) (A := H)).rTensor H z) = f z := by
      induction z using TensorProduct.inductionOn with
      | add _ _ hx hy => simp [hx, hy]
      | tmul _ _ => rfl
    have hstep (z : DrinfeldTwistDeform J ⊗[R] DrinfeldTwistDeform J) :
        TensorProduct.lid R H (TensorProduct.congr (LinearEquiv.refl R R) e
          ((Coalgebra.counit (R := R) (A := H) ∘ₗ (algEquiv J).toLinearMap).rTensor _ z)) =
          TensorProduct.lid R H ((Coalgebra.counit (R := R) (A := H)).rTensor H
            (TensorProduct.congr e e z)) := by
      induction z using TensorProduct.inductionOn with
      | add _ _ hx hy => simp only [map_add, hx, hy]
      | tmul _ _ => simp [e]
    simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply]
    rw [hstep, congr_comulAlg, hf, map_mul, map_mul]
    simp_rw [← hf]
    rw [J.counit_left, J.counit_left_inv, Coalgebra.rTensor_counit_comul]
    simp [e]
  lTensor_counit_comp_comul := by
    apply LinearMap.ext; intro h
    let e := (algEquiv J).toLinearEquiv
    apply (TensorProduct.congr e (LinearEquiv.refl R R)).injective
    apply (TensorProduct.rid R H).injective
    let f : H ⊗[R] H →ₐ[R] H := (Algebra.TensorProduct.rid R R H).toAlgHom.comp
      (Algebra.TensorProduct.map (AlgHom.id R H) (Bialgebra.counitAlgHom R H))
    have hf (z : H ⊗[R] H) :
        TensorProduct.rid R H ((Coalgebra.counit (R := R) (A := H)).lTensor H z) = f z := by
      induction z using TensorProduct.inductionOn with
      | add _ _ hx hy => simp [hx, hy]
      | tmul _ _ => rfl
    have hstep (z : DrinfeldTwistDeform J ⊗[R] DrinfeldTwistDeform J) :
        TensorProduct.rid R H (TensorProduct.congr e (LinearEquiv.refl R R)
          ((Coalgebra.counit (R := R) (A := H) ∘ₗ (algEquiv J).toLinearMap).lTensor _ z)) =
          TensorProduct.rid R H ((Coalgebra.counit (R := R) (A := H)).lTensor H
            (TensorProduct.congr e e z)) := by
      induction z using TensorProduct.inductionOn with
      | add _ _ hx hy => simp only [map_add, hx, hy]
      | tmul _ _ => simp [e]
    simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply]
    rw [hstep, congr_comulAlg, hf, map_mul, map_mul]
    simp_rw [← hf]
    rw [J.counit_right, J.counit_right_inv, Coalgebra.lTensor_counit_comul]
    simp [e]

noncomputable instance instBialgebra : Bialgebra R (DrinfeldTwistDeform J) :=
  Bialgebra.mk' R (DrinfeldTwistDeform J)
    (by
      change Coalgebra.counit (R := R) (A := H) (algEquiv J 1) = 1
      rw [map_one, Bialgebra.counit_one])
    (fun {a b} ↦ by
      change Coalgebra.counit (R := R) (A := H) (algEquiv J (a * b)) = _
      rw [map_mul, Bialgebra.counit_mul]; rfl)
    (comulAlg J).map_one
    (fun {a b} ↦ (comulAlg J).map_mul a b)

/-- **Drinfeld comultiplication twist Hopf algebra** $H^J$ with $S^J(h) = u_J S(h) u_J^{-1}$. -/
noncomputable instance instHopfAlgebra : HopfAlgebra R (DrinfeldTwistDeform J) :=
  let sJ : H →ₗ[R] H := LinearMap.mulLeft R (J.twistUnit : H) ∘ₗ
    LinearMap.mulRight R (↑J.twistUnit⁻¹ : H) ∘ₗ antipode R
  { __ := instBialgebra J
    antipode := (algEquiv J).symm.toLinearMap ∘ₗ sJ ∘ₗ (algEquiv J).toLinearMap
    mul_antipode_rTensor_comul := by
      apply LinearMap.ext; intro h
      apply (algEquiv J).injective
      have hconv (z : DrinfeldTwistDeform J ⊗[R] DrinfeldTwistDeform J) :
          algEquiv J (LinearMap.mul' R (DrinfeldTwistDeform J)
            (((algEquiv J).symm.toLinearMap ∘ₗ sJ ∘ₗ (algEquiv J).toLinearMap).rTensor _ z)) =
            LinearMap.mul' R H (sJ.rTensor H
              (TensorProduct.congr (algEquiv J).toLinearEquiv (algEquiv J).toLinearEquiv z)) := by
        induction z using TensorProduct.inductionOn with
        | add _ _ hx hy => simp only [map_add, hx, hy]
        | tmul _ _ => simp
      have hstep (w v : H ⊗[R] H) : LinearMap.mul' R H
          (sJ.rTensor H ((J.val : H ⊗[R] H) * w * v)) = (J.twistUnit : H) *
            LinearMap.mul' R H (TensorProduct.map (LinearMap.mulRight R
              (LinearMap.mul' R H ((antipode R).rTensor H w)) ∘ₗ antipode R) LinearMap.id v) := by
        induction v using TensorProduct.inductionOn with
        | add _ _ hx hy => simp [mul_add, map_add, hx, hy]
        | tmul i₁ i₂ =>
          induction w using TensorProduct.inductionOn with
          | add _ _ hx hy =>
            simp only [mul_add, add_mul, map_add, TensorProduct.map_tmul, LinearMap.comp_apply,
              LinearMap.mulRight_apply, LinearMap.id_apply, LinearMap.mul'_apply] at hx hy ⊢
            rw [hx, hy]
          | tmul h₁ h₂ =>
            have hu : ∀ u : H ⊗[R] H, LinearMap.mul' R H (sJ.rTensor H (u * (h₁ ⊗ₜ[R] h₂) *
                (i₁ ⊗ₜ[R] i₂))) = (J.twistUnit : H) * (antipode R i₁ * antipode R h₁ *
                  LinearMap.mul' R H (TensorProduct.map (LinearMap.mulRight R
                    (↑J.twistUnit⁻¹ : H) ∘ₗ antipode R) LinearMap.id u) * h₂ * i₂) := by
              intro u
              induction u using TensorProduct.inductionOn with
              | add _ _ hx hy => simp only [add_mul, mul_add, map_add, hx, hy]
              | tmul j₁ j₂ =>
                simp [sJ, Algebra.TensorProduct.tmul_mul_tmul, antipode_mul_antidistrib, mul_assoc]
            rw [hu, J.sum_antipode_twistUnitInv_mul]; simp [mul_assoc]
      simp only [LinearMap.comp_apply, Algebra.linearMap_apply, AlgEquiv.commutes]
      change algEquiv J (LinearMap.mul' R (DrinfeldTwistDeform J)
        (((algEquiv J).symm.toLinearMap ∘ₗ sJ ∘ₗ (algEquiv J).toLinearMap).rTensor _
          (comulAlg J h))) = algebraMap R H (Coalgebra.counit (R := R) (A := H) (algEquiv J h))
      rw [hconv, congr_comulAlg, hstep, mul_antipode_rTensor_comul_apply]
      have hv (v : H ⊗[R] H) : LinearMap.mul' R H (TensorProduct.map
          (LinearMap.mulRight R (algebraMap R H (Coalgebra.counit (R := R) (A := H)
            (algEquiv J h))) ∘ₗ antipode R)
          LinearMap.id v) = algebraMap R H (Coalgebra.counit (R := R) (A := H) (algEquiv J h)) *
            LinearMap.mul' R H (TensorProduct.map (antipode R) LinearMap.id v) := by
        induction v using TensorProduct.inductionOn with
        | add _ _ hx hy => simp only [mul_add, map_add, hx, hy]
        | tmul i₁ i₂ => simp [← Algebra.commutes _ (antipode R i₁), mul_assoc]
      rw [hv, ← mul_assoc, ← Algebra.commutes _ (J.twistUnit : H), mul_assoc]
      change algebraMap R H (Coalgebra.counit (R := R) (A := H) (algEquiv J h)) *
        ((J.twistUnit : H) * (↑J.twistUnit⁻¹ : H)) = _
      rw [Units.mul_inv, mul_one]
    mul_antipode_lTensor_comul := by
      apply LinearMap.ext; intro h
      apply (algEquiv J).injective
      have hconv (z : DrinfeldTwistDeform J ⊗[R] DrinfeldTwistDeform J) :
          algEquiv J (LinearMap.mul' R (DrinfeldTwistDeform J)
            (((algEquiv J).symm.toLinearMap ∘ₗ sJ ∘ₗ (algEquiv J).toLinearMap).lTensor _ z)) =
            LinearMap.mul' R H (sJ.lTensor H
              (TensorProduct.congr (algEquiv J).toLinearEquiv (algEquiv J).toLinearEquiv z)) := by
        induction z using TensorProduct.inductionOn with
        | add _ _ hx hy => simp only [map_add, hx, hy]
        | tmul _ _ => simp
      have hstep (u w : H ⊗[R] H) : LinearMap.mul' R H
          (sJ.lTensor H (u * w * (↑J.val⁻¹ : H ⊗[R] H))) =
            LinearMap.mul' R H (TensorProduct.map LinearMap.id
              (LinearMap.mulLeft R (LinearMap.mul' R H ((antipode R).lTensor H w)) ∘ₗ antipode R)
                u) * (↑J.twistUnit⁻¹ : H) := by
        induction u using TensorProduct.inductionOn with
        | add _ _ hx hy => simp only [add_mul, map_add, hx, hy]
        | tmul j₁ j₂ =>
          induction w using TensorProduct.inductionOn with
          | add _ _ hx hy =>
            simp only [mul_add, add_mul, map_add, TensorProduct.map_tmul, LinearMap.comp_apply,
              LinearMap.mulLeft_apply, LinearMap.id_apply, LinearMap.mul'_apply] at hx hy ⊢
            rw [hx, hy]
          | tmul h₁ h₂ =>
            have hv : ∀ v : H ⊗[R] H, LinearMap.mul' R H (sJ.lTensor H ((j₁ ⊗ₜ[R] j₂) *
                (h₁ ⊗ₜ[R] h₂) * v)) = (j₁ * (h₁ * (LinearMap.mul' R H
                  (TensorProduct.map (LinearMap.mulRight R (J.twistUnit : H)) (antipode R) v) *
                  antipode R h₂) * antipode R j₂)) * (↑J.twistUnit⁻¹ : H) := by
              intro v
              induction v using TensorProduct.inductionOn with
              | add _ _ hx hy => simp only [mul_add, add_mul, map_add, hx, hy]
              | tmul i₁ i₂ =>
                simp [sJ, Algebra.TensorProduct.tmul_mul_tmul, antipode_mul_antidistrib, mul_assoc]
            rw [hv, J.sum_mul_twistUnit_antipode]; simp [mul_assoc]
      simp only [LinearMap.comp_apply, Algebra.linearMap_apply, AlgEquiv.commutes]
      change algEquiv J (LinearMap.mul' R (DrinfeldTwistDeform J)
        (((algEquiv J).symm.toLinearMap ∘ₗ sJ ∘ₗ (algEquiv J).toLinearMap).lTensor _
          (comulAlg J h))) = algebraMap R H (Coalgebra.counit (R := R) (A := H) (algEquiv J h))
      rw [hconv, congr_comulAlg, hstep, mul_antipode_lTensor_comul_apply]
      have hu (u : H ⊗[R] H) : LinearMap.mul' R H (TensorProduct.map LinearMap.id
          (LinearMap.mulLeft R (algebraMap R H (Coalgebra.counit (R := R) (A := H)
            (algEquiv J h))) ∘ₗ antipode R) u) =
          algebraMap R H (Coalgebra.counit (R := R) (A := H) (algEquiv J h)) *
            LinearMap.mul' R H (TensorProduct.map LinearMap.id (antipode R) u) := by
        induction u using TensorProduct.inductionOn with
        | add _ _ hx hy => simp only [mul_add, map_add, hx, hy]
        | tmul j₁ j₂ =>
          simp only [TensorProduct.map_tmul, LinearMap.id_apply, LinearMap.comp_apply,
            LinearMap.mulLeft_apply, LinearMap.mul'_apply]
          rw [← mul_assoc, ← Algebra.commutes _ j₁, mul_assoc]
      rw [hu, mul_assoc]
      change algebraMap R H (Coalgebra.counit (R := R) (A := H) (algEquiv J h)) *
        ((J.twistUnit : H) * (↑J.twistUnit⁻¹ : H)) = _
      rw [Units.mul_inv, mul_one] }

@[simp, grind =] theorem comul_apply (h : DrinfeldTwistDeform J) :
    Coalgebra.comul (R := R) h = comulAlg J h := by rfl

@[simp, grind =] theorem counit_apply (h : DrinfeldTwistDeform J) :
    Coalgebra.counit (R := R) h = Coalgebra.counit (R := R) (algEquiv J h) := by rfl

@[simp, grind =] theorem antipode_apply (h : DrinfeldTwistDeform J) :
    algEquiv J (antipode R h) =
      (J.twistUnit : H) * antipode R (algEquiv J h) * (↑J.twistUnit⁻¹ : H) := by
  change algEquiv J ((algEquiv J).symm
    ((J.twistUnit : H) * (antipode R (algEquiv J h) * (↑J.twistUnit⁻¹ : H)))) = _
  rw [AlgEquiv.apply_symm_apply, mul_assoc]
end DrinfeldTwistDeform
end HopfAlgebra

end

public section

namespace HopfAlgebra
namespace DrinfeldTwist
section ModEquiv
variable {k H : Type*} [Field k] [Ring H] [HopfAlgebra k H] (J : DrinfeldTwist k H)

/-- Scalar-transported `H`-module instance on a `DrinfeldTwistDeform J`-module. -/
@[expose, instance_reducible]
def toHMod (X : Type*) [AddCommGroup X] [Module (DrinfeldTwistDeform J) X] :
    Module H X := ‹Module (DrinfeldTwistDeform J) X›

/-- Scalar-transported `DrinfeldTwistDeform J`-module instance on an `H`-module. -/
@[expose, instance_reducible]
def toJMod (X : Type*) [AddCommGroup X] [Module H X] :
    Module (DrinfeldTwistDeform J) X := ‹Module H X›

/-- Underlying $k$-linear functor
`TauCeti.HopfModuleCat k (DrinfeldTwistDeform J) ⥤ TauCeti.HopfModuleCat k H`. -/
@[expose] def modFunctor :
    TauCeti.HopfModuleCat k (DrinfeldTwistDeform J) ⥤ TauCeti.HopfModuleCat k H where
  obj X := @TauCeti.HopfModuleCat.of k H _ (X : Type _) X.isAddCommGroup (toHMod J X)
  map {X Y} f := ConcreteCategory.ofHom (C := ModuleCat H)
    { toFun := f.hom, map_add' := f.hom.map_add', map_smul' := f.hom.map_smul' }

/-- Inverse functor
`TauCeti.HopfModuleCat k H ⥤ TauCeti.HopfModuleCat k (DrinfeldTwistDeform J)`. -/
@[expose] def modInvFunctor :
    TauCeti.HopfModuleCat k H ⥤ TauCeti.HopfModuleCat k (DrinfeldTwistDeform J) where
  obj X :=
    @TauCeti.HopfModuleCat.of k (DrinfeldTwistDeform J) _ (X : Type _)
      X.isAddCommGroup (toJMod J X)
  map {X Y} f := ConcreteCategory.ofHom (C := ModuleCat (DrinfeldTwistDeform J))
    { toFun := f.hom, map_add' := f.hom.map_add', map_smul' := f.hom.map_smul' }

@[simp, grind =] theorem modFunctor_map_hom_apply
    {X Y : TauCeti.HopfModuleCat k (DrinfeldTwistDeform J)} (f : X ⟶ Y)
    (x : (modFunctor J).obj X) :
    ((modFunctor J).map f).hom x = f.hom x := rfl

@[simp, grind =] theorem modInvFunctor_map_hom_apply
    {X Y : TauCeti.HopfModuleCat k H} (f : X ⟶ Y) (x : (modInvFunctor J).obj X) :
    ((modInvFunctor J).map f).hom x = f.hom x := rfl

instance : (modFunctor J).Additive where
  map_add := by intros; rfl

instance : (modFunctor J).Linear k where
  map_smul := by intros; rfl

private def objEquiv (X : TauCeti.HopfModuleCat k (DrinfeldTwistDeform J)) :
    ((modFunctor J).obj X : Type _) ≃ₗ[k] (X : Type _) where
  toFun := id
  invFun := id
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private theorem objEquiv_smul (X : TauCeti.HopfModuleCat k (DrinfeldTwistDeform J))
    (h : H) (x : (modFunctor J).obj X) :
    objEquiv J X (h • x) = (DrinfeldTwistDeform.algEquiv J).symm h • objEquiv J X x := rfl

private theorem objEquiv_map {X Y : TauCeti.HopfModuleCat k (DrinfeldTwistDeform J)}
    (f : X ⟶ Y) (x : (modFunctor J).obj X) :
    objEquiv J Y (((modFunctor J).map f).hom x) = f.hom (objEquiv J X x) := rfl

private theorem tensorEquiv_smul' {A : Type*} [Ring A] [Bialgebra k A]
    (M N : TauCeti.HopfModuleCat k A) (a : A) (z : (M ⊗ N : TauCeti.HopfModuleCat k A)) :
    TauCeti.BialgebraModule.tensorEquiv k A M N (a • z) =
      TauCeti.BialgebraModule.tensorPairAction k M N (Coalgebra.comul a)
        (TauCeti.BialgebraModule.tensorEquiv k A M N z) :=
  (TauCeti.BialgebraModule.tensorEquiv_smul k A M N a z).trans
    (TauCeti.BialgebraModule.tensorAction_apply k A M N a _)

private theorem trivialEquiv_smul' {A : Type*} [Ring A] [Bialgebra k A]
    (a : A) (r : (𝟙_ (TauCeti.HopfModuleCat k A) : TauCeti.HopfModuleCat k A)) :
    TauCeti.BialgebraModule.trivialEquiv k A (a • r) =
      Coalgebra.counit (R := k) a * TauCeti.BialgebraModule.trivialEquiv k A r :=
  TauCeti.BialgebraModule.trivialEquiv_smul k A a r

private noncomputable def tensorAlgEquiv :
    H ⊗[k] H ≃ₐ[k] DrinfeldTwistDeform J ⊗[k] DrinfeldTwistDeform J :=
  Algebra.TensorProduct.congr (DrinfeldTwistDeform.algEquiv J).symm
    (DrinfeldTwistDeform.algEquiv J).symm

private theorem tensorAlgEquiv_comul (h : H) :
    tensorAlgEquiv J ((J.val : H ⊗[k] H) * Coalgebra.comul h * (↑J.val⁻¹ : H ⊗[k] H)) =
      Coalgebra.comul (R := k) ((DrinfeldTwistDeform.algEquiv J).symm h) := by
  apply (TensorProduct.congr (DrinfeldTwistDeform.algEquiv J).toLinearEquiv
    (DrinfeldTwistDeform.algEquiv J).toLinearEquiv).injective
  rw [DrinfeldTwistDeform.comul_apply, DrinfeldTwistDeform.congr_comulAlg,
    AlgEquiv.apply_symm_apply]
  exact (tensorAlgEquiv J).symm_apply_apply _

private theorem congr_tensorPairAction
    (X Y : TauCeti.HopfModuleCat k (DrinfeldTwistDeform J)) (t : H ⊗[k] H)
    (w : ((modFunctor J).obj X : Type _) ⊗[k] ((modFunctor J).obj Y : Type _)) :
    TensorProduct.congr (objEquiv J X) (objEquiv J Y)
      (TauCeti.BialgebraModule.tensorPairAction k
        ((modFunctor J).obj X) ((modFunctor J).obj Y) t w) =
      TauCeti.BialgebraModule.tensorPairAction k X Y (tensorAlgEquiv J t)
        (TensorProduct.congr (objEquiv J X) (objEquiv J Y) w) := by
  induction t using TensorProduct.inductionOn with
  | add _ _ h₁ h₂ => simp only [map_add, LinearMap.add_apply, h₁, h₂]
  | tmul a b =>
    induction w using TensorProduct.inductionOn with
    | add _ _ h₁ h₂ => simp only [map_add, h₁, h₂]
    | tmul x y =>
      have hta : tensorAlgEquiv J (a ⊗ₜ[k] b) =
          (DrinfeldTwistDeform.algEquiv J).symm a ⊗ₜ[k]
            (DrinfeldTwistDeform.algEquiv J).symm b := rfl
      rw [TauCeti.BialgebraModule.tensorPairAction_tmul, TensorProduct.congr_tmul,
        TensorProduct.congr_tmul, hta, TauCeti.BialgebraModule.tensorPairAction_tmul,
        objEquiv_smul, objEquiv_smul]

private def toCarrier (M N : TauCeti.HopfModuleCat k (DrinfeldTwistDeform J)) :
    TauCeti.BialgebraModule.Tensor k (DrinfeldTwistDeform J) M N →ₗ[k]
      ((M ⊗ N : TauCeti.HopfModuleCat k (DrinfeldTwistDeform J)) : Type _) where
  toFun := id
  map_add' _ _ := rfl
  map_smul' c z := by
    change c • z = (algebraMap k (DrinfeldTwistDeform J) c) • z
    exact (IsScalarTower.algebraMap_smul (DrinfeldTwistDeform J) c z).symm

private noncomputable def tmul2 (X Y : TauCeti.HopfModuleCat k (DrinfeldTwistDeform J))
    (x : (modFunctor J).obj X) (y : (modFunctor J).obj Y) :
    H ⊗[k] H →ₗ[k] ((X ⊗ Y : TauCeti.HopfModuleCat k (DrinfeldTwistDeform J)) : Type _) :=
  (toCarrier J X Y).comp
    ({ toFun t := (TauCeti.BialgebraModule.tensorEquiv k (DrinfeldTwistDeform J) X Y).symm
         (TensorProduct.congr (objEquiv J X) (objEquiv J Y)
           (TauCeti.BialgebraModule.tensorPairAction k
             ((modFunctor J).obj X) ((modFunctor J).obj Y) t (x ⊗ₜ[k] y)))
       map_add' _ _ := by simp
       map_smul' _ _ := by simp } :
      H ⊗[k] H →ₗ[k] TauCeti.BialgebraModule.Tensor k (DrinfeldTwistDeform J) X Y)

private theorem tmul2_tmul (X Y : TauCeti.HopfModuleCat k (DrinfeldTwistDeform J))
    (x : (modFunctor J).obj X) (y : (modFunctor J).obj Y) (a b : H) :
    tmul2 J X Y x y (a ⊗ₜ[k] b) =
      (TauCeti.BialgebraModule.tmul k (DrinfeldTwistDeform J)
        (objEquiv J X (a • x)) (objEquiv J Y (b • y)) :
        (X ⊗ Y : TauCeti.HopfModuleCat k (DrinfeldTwistDeform J))) := by
  simp [tmul2, toCarrier, TauCeti.BialgebraModule.tensorPairAction_tmul,
    ← TauCeti.BialgebraModule.tensorEquiv_symm_tmul]

private theorem smul_tmul_eq_tmul2 (X Y : TauCeti.HopfModuleCat k (DrinfeldTwistDeform J))
    (h : H) (x : (modFunctor J).obj X) (y : (modFunctor J).obj Y) :
    (DrinfeldTwistDeform.algEquiv J).symm h •
        (TauCeti.BialgebraModule.tmul k (DrinfeldTwistDeform J)
          (objEquiv J X x) (objEquiv J Y y) :
          (X ⊗ Y : TauCeti.HopfModuleCat k (DrinfeldTwistDeform J))) =
      tmul2 J X Y x y ((J.val : H ⊗[k] H) * Coalgebra.comul h * (↑J.val⁻¹ : H ⊗[k] H)) := by
  apply (TauCeti.BialgebraModule.tensorEquiv k (DrinfeldTwistDeform J) X Y).injective
  rw [tensorEquiv_smul', ← tensorAlgEquiv_comul J h, TauCeti.BialgebraModule.tensorEquiv_tmul,
    ← TensorProduct.congr_tmul (objEquiv J X) (objEquiv J Y), ← congr_tensorPairAction J X Y]
  simp [tmul2, toCarrier]

private noncomputable def modIso
    (X Y : TauCeti.HopfModuleCat k (DrinfeldTwistDeform J)) :
    ((modFunctor J).obj X ⊗ (modFunctor J).obj Y) ≅ (modFunctor J).obj (X ⊗ Y) := by
  let FX := (modFunctor J).obj X
  let FY := (modFunctor J).obj Y
  let eXY := TensorProduct.congr (objEquiv J X) (objEquiv J Y)
  let fwd : ((FX ⊗ FY : TauCeti.HopfModuleCat k H) : Type _) →ₗ[H]
      ((modFunctor J).obj (X ⊗ Y) : Type _) :=
    { toFun z := (objEquiv J (X ⊗ Y)).symm
        ((TauCeti.BialgebraModule.tensorEquiv k (DrinfeldTwistDeform J) X Y).symm
          (eXY (TauCeti.BialgebraModule.tensorPairAction k FX FY (J.val : H ⊗[k] H)
            (TauCeti.BialgebraModule.tensorEquiv k H FX FY z))))
      map_add' z₁ z₂ := by simp
      map_smul' h z := by
        apply (objEquiv J (X ⊗ Y)).injective
        apply (TauCeti.BialgebraModule.tensorEquiv k (DrinfeldTwistDeform J) X Y).injective
        simp only [RingHom.id_apply, objEquiv_smul, LinearEquiv.apply_symm_apply]
        rw [tensorEquiv_smul' FX FY, tensorEquiv_smul' X Y, LinearEquiv.apply_symm_apply,
          ← tensorAlgEquiv_comul J h, ← congr_tensorPairAction J X Y]
        congr 1; dsimp only [FX, FY]
        simp only [← LinearMap.comp_apply, ← Module.End.mul_eq_comp, ← map_mul, mul_assoc,
          Units.inv_mul, mul_one] }
  let bwd : ((modFunctor J).obj (X ⊗ Y) : Type _) →ₗ[H]
      ((FX ⊗ FY : TauCeti.HopfModuleCat k H) : Type _) :=
    { toFun z := (TauCeti.BialgebraModule.tensorEquiv k H FX FY).symm
        (TauCeti.BialgebraModule.tensorPairAction k FX FY (↑J.val⁻¹ : H ⊗[k] H)
          (eXY.symm (TauCeti.BialgebraModule.tensorEquiv k (DrinfeldTwistDeform J) X Y
            (objEquiv J (X ⊗ Y) z))))
      map_add' z₁ z₂ := by simp
      map_smul' h z := by
        apply (TauCeti.BialgebraModule.tensorEquiv k H FX FY).injective
        simp only [RingHom.id_apply, objEquiv_smul, LinearEquiv.apply_symm_apply]
        rw [tensorEquiv_smul' X Y, tensorEquiv_smul' FX FY, LinearEquiv.apply_symm_apply,
          ← tensorAlgEquiv_comul J h]
        let w := TauCeti.BialgebraModule.tensorEquiv k (DrinfeldTwistDeform J) X Y
          (objEquiv J (X ⊗ Y) z)
        have hact := congr_tensorPairAction J X Y
          ((J.val : H ⊗[k] H) * Coalgebra.comul h * (↑J.val⁻¹ : H ⊗[k] H)) (eXY.symm w)
        rw [LinearEquiv.apply_symm_apply] at hact
        rw [← hact, LinearEquiv.symm_apply_apply]
        dsimp only [FX, FY, w]
        simp only [← LinearMap.comp_apply, ← Module.End.mul_eq_comp, ← map_mul, ← mul_assoc,
          Units.inv_mul, one_mul] }
  refine
    { hom := ConcreteCategory.ofHom (C := ModuleCat H) fwd
      inv := ConcreteCategory.ofHom (C := ModuleCat H) bwd
      hom_inv_id := ?_
      inv_hom_id := ?_ }
  · apply TauCeti.HopfModuleCat.hom_ext; ext z
    apply (TauCeti.BialgebraModule.tensorEquiv k H FX FY).injective
    simp only [TauCeti.HopfModuleCat.hom_comp, TauCeti.HopfModuleCat.hom_id, LinearMap.comp_apply,
      LinearMap.id_apply]
    change TauCeti.BialgebraModule.tensorEquiv k H FX FY (bwd (fwd z)) = _
    simp only [bwd, fwd, LinearMap.coe_mk, AddHom.coe_mk, LinearEquiv.apply_symm_apply,
      LinearEquiv.symm_apply_apply]
    rw [← LinearMap.comp_apply, ← Module.End.mul_eq_comp, ← map_mul, Units.inv_mul, map_one,
      one_apply_eq_self]
  · apply TauCeti.HopfModuleCat.hom_ext; ext z
    apply (objEquiv J (X ⊗ Y)).injective
    apply (TauCeti.BialgebraModule.tensorEquiv k (DrinfeldTwistDeform J) X Y).injective
    simp only [TauCeti.HopfModuleCat.hom_comp, TauCeti.HopfModuleCat.hom_id, LinearMap.comp_apply,
      LinearMap.id_apply]
    change TauCeti.BialgebraModule.tensorEquiv k (DrinfeldTwistDeform J) X Y
      (objEquiv J (X ⊗ Y) (fwd (bwd z))) = _
    simp only [fwd, bwd, LinearMap.coe_mk, AddHom.coe_mk, LinearEquiv.apply_symm_apply]
    rw [← LinearMap.comp_apply, ← Module.End.mul_eq_comp, ← map_mul, Units.mul_inv, map_one,
      one_apply_eq_self, LinearEquiv.apply_symm_apply]

private theorem modIso_hom_tmul (X Y : TauCeti.HopfModuleCat k (DrinfeldTwistDeform J))
    (x : (modFunctor J).obj X) (y : (modFunctor J).obj Y) :
    objEquiv J (X ⊗ Y) ((modIso J X Y).hom.hom (TauCeti.BialgebraModule.tmul k H x y)) =
      tmul2 J X Y x y (J.val : H ⊗[k] H) := by
  simp [modIso, tmul2, toCarrier]

private noncomputable def unitIso :
    (𝟙_ (TauCeti.HopfModuleCat k H)) ≅
      (modFunctor J).obj (𝟙_ (TauCeti.HopfModuleCat k (DrinfeldTwistDeform J))) := by
  let UJ := 𝟙_ (TauCeti.HopfModuleCat k (DrinfeldTwistDeform J))
  let fwd : ((𝟙_ (TauCeti.HopfModuleCat k H) : TauCeti.HopfModuleCat k H) : Type _) →ₗ[H]
      ((modFunctor J).obj UJ : Type _) :=
    { toFun r := (objEquiv J UJ).symm
        ((TauCeti.BialgebraModule.trivialEquiv k (DrinfeldTwistDeform J)).symm
          (TauCeti.BialgebraModule.trivialEquiv k H r))
      map_add' r s := by simp
      map_smul' h r := by
        apply (objEquiv J UJ).injective
        apply (TauCeti.BialgebraModule.trivialEquiv k (DrinfeldTwistDeform J)).injective
        simp only [RingHom.id_apply, objEquiv_smul, LinearEquiv.apply_symm_apply]
        rw [trivialEquiv_smul' (A := H), trivialEquiv_smul' (A := DrinfeldTwistDeform J),
          LinearEquiv.apply_symm_apply, DrinfeldTwistDeform.counit_apply,
          AlgEquiv.apply_symm_apply] }
  let bwd : ((modFunctor J).obj UJ : Type _) →ₗ[H]
      ((𝟙_ (TauCeti.HopfModuleCat k H) : TauCeti.HopfModuleCat k H) : Type _) :=
    { toFun r := (TauCeti.BialgebraModule.trivialEquiv k H).symm
        (TauCeti.BialgebraModule.trivialEquiv k (DrinfeldTwistDeform J) (objEquiv J UJ r))
      map_add' r s := by simp
      map_smul' h r := by
        apply (TauCeti.BialgebraModule.trivialEquiv k H).injective
        simp only [RingHom.id_apply, objEquiv_smul, LinearEquiv.apply_symm_apply]
        rw [trivialEquiv_smul' (A := DrinfeldTwistDeform J), trivialEquiv_smul' (A := H),
          LinearEquiv.apply_symm_apply, DrinfeldTwistDeform.counit_apply,
          AlgEquiv.apply_symm_apply] }
  refine
    { hom := ConcreteCategory.ofHom (C := ModuleCat H) fwd
      inv := ConcreteCategory.ofHom (C := ModuleCat H) bwd
      hom_inv_id := TauCeti.HopfModuleCat.hom_ext <| LinearMap.ext fun r ↦ by
        change bwd (fwd r) = r
        simp [fwd, bwd]
      inv_hom_id := TauCeti.HopfModuleCat.hom_ext <| LinearMap.ext fun r ↦ by
        change fwd (bwd r) = r
        simp [fwd, bwd] }

private theorem include12_mul_one_tmul (q : H ⊗[k] H) (b₂ : H) :
    include12 H q * (1 ⊗ₜ[k] (1 ⊗ₜ[k] b₂)) =
      TensorProduct.assoc k H H H (q ⊗ₜ[k] b₂) := by
  induction q using TensorProduct.inductionOn with
  | add _ _ h₁ h₂ => simp only [map_add, add_mul, TensorProduct.add_tmul, h₁, h₂]
  | tmul _ _ => simp [include12_tmul, Algebra.TensorProduct.tmul_mul_tmul]

private theorem include12_comm_one_tmul (u : H ⊗[k] H) (b₂ : H) :
    include12 H u * (1 ⊗ₜ[k] (1 ⊗ₜ[k] b₂)) =
      (1 ⊗ₜ[k] (1 ⊗ₜ[k] b₂)) * include12 H u := by
  induction u using TensorProduct.inductionOn with
  | add _ _ h₁ h₂ => simp only [map_add, add_mul, mul_add, h₁, h₂]
  | tmul _ _ => simp [include12_tmul, Algebra.TensorProduct.tmul_mul_tmul]

private theorem include23_comm_tmul_one (u : H ⊗[k] H) (b₁ : H) :
    include23 H u * (b₁ ⊗ₜ[k] (1 ⊗ₜ[k] 1)) =
      (b₁ ⊗ₜ[k] (1 ⊗ₜ[k] 1)) * include23 H u := by
  induction u using TensorProduct.inductionOn with
  | add _ _ h₁ h₂ => simp only [map_add, add_mul, mul_add, h₁, h₂]
  | tmul _ _ => simp [include23_tmul, Algebra.TensorProduct.tmul_mul_tmul]

private theorem include23_mul_tmul_one (q : H ⊗[k] H) (b₁ : H) :
    include23 H q * (b₁ ⊗ₜ[k] (1 ⊗ₜ[k] 1)) = b₁ ⊗ₜ[k] q := by
  induction q using TensorProduct.inductionOn with
  | add _ _ h₁ h₂ => simp only [map_add, add_mul, TensorProduct.tmul_add, h₁, h₂]
  | tmul _ _ => simp [include23_tmul, Algebra.TensorProduct.tmul_mul_tmul]

/-- Monoidal structure $\mu_{X, Y}(x \otimes y) = J \cdot (x \otimes y)$ on `modFunctor J`
(whose inverse is $J^{-1} \cdot (x \otimes y)$). -/
noncomputable def modFunctorCoreMonoidal : (modFunctor J).CoreMonoidal where
  εIso := unitIso J
  μIso := modIso J
  μIso_hom_natural_left {X Y} f Z := by
    apply TauCeti.HopfModuleCat.tensor_ext; intro x z
    apply (objEquiv J (Y ⊗ Z)).injective
    simp only [TauCeti.HopfModuleCat.hom_comp, LinearMap.comp_apply,
      TauCeti.HopfModuleCat.whiskerRight_tmul, objEquiv_map, modIso_hom_tmul]
    have h (t : H ⊗[k] H) : tmul2 J Y Z (((modFunctor J).map f).hom x) z t =
        (f ▷ Z).hom (tmul2 J X Z x z t) := by
      induction t using TensorProduct.inductionOn with
      | add _ _ h₁ h₂ => simp only [map_add, h₁, h₂]
      | tmul a b =>
        rw [tmul2_tmul, tmul2_tmul, TauCeti.HopfModuleCat.whiskerRight_tmul]
        simp only [objEquiv_smul, objEquiv_map, f.hom.map_smul]
    exact h (J.val : H ⊗[k] H)
  μIso_hom_natural_right {X Y} Z g := by
    apply TauCeti.HopfModuleCat.tensor_ext; intro z x
    apply (objEquiv J (Z ⊗ Y)).injective
    simp only [TauCeti.HopfModuleCat.hom_comp, LinearMap.comp_apply,
      TauCeti.HopfModuleCat.whiskerLeft_tmul, objEquiv_map, modIso_hom_tmul]
    have h (t : H ⊗[k] H) : tmul2 J Z Y z (((modFunctor J).map g).hom x) t =
        (Z ◁ g).hom (tmul2 J Z X z x t) := by
      induction t using TensorProduct.inductionOn with
      | add _ _ h₁ h₂ => simp only [map_add, h₁, h₂]
      | tmul a b =>
        rw [tmul2_tmul, tmul2_tmul, TauCeti.HopfModuleCat.whiskerLeft_tmul]
        simp only [objEquiv_smul, objEquiv_map, g.hom.map_smul]
    exact h (J.val : H ⊗[k] H)
  associativity X Y Z := by
    apply TauCeti.HopfModuleCat.tensor_ext; intro u z
    induction u using TauCeti.BialgebraModule.Tensor.inductionOn with
    | hadd _ _ h₁ h₂ =>
      simp only [TauCeti.BialgebraModule.add_tmul, map_add] at h₁ h₂ ⊢
      exact congrArg₂ _ h₁ h₂
    | htmul x y =>
      apply (objEquiv J (X ⊗ (Y ⊗ Z))).injective
      let YZ : TauCeti.HopfModuleCat k (DrinfeldTwistDeform J) := Y ⊗ Z
      let f1 : H →ₗ[k] (X : Type _) :=
        { toFun h₁ := objEquiv J X (h₁ • x)
          map_add' _ _ := by simp [add_smul]
          map_smul' _ _ := by simp [smul_assoc] }
      let tmul3 : H ⊗[k] (H ⊗[k] H) →ₗ[k]
          ((X ⊗ YZ : TauCeti.HopfModuleCat k (DrinfeldTwistDeform J)) : Type _) :=
        (toCarrier J X YZ).comp <|
          (TauCeti.BialgebraModule.tensorEquiv k (DrinfeldTwistDeform J) X YZ).symm.toLinearMap ∘ₗ
            TensorProduct.map f1 (tmul2 J Y Z y z)
      have htmul3 (t₁ t₂ t₃ : H) : tmul3 (t₁ ⊗ₜ[k] (t₂ ⊗ₜ[k] t₃)) =
          TauCeti.BialgebraModule.tmul k (DrinfeldTwistDeform J) (objEquiv J X (t₁ • x))
            (TauCeti.BialgebraModule.tmul k (DrinfeldTwistDeform J)
              (objEquiv J Y (t₂ • y)) (objEquiv J Z (t₃ • z)) : YZ) := by
        change (TauCeti.BialgebraModule.tensorEquiv k (DrinfeldTwistDeform J) X YZ).symm
          (objEquiv J X (t₁ • x) ⊗ₜ[k] tmul2 J Y Z y z (t₂ ⊗ₜ[k] t₃)) = _
        rw [tmul2_tmul, TauCeti.BialgebraModule.tensorEquiv_symm_tmul]
        rfl
      have hL (a b : H ⊗[k] H) :
          (α_ X Y Z).hom.hom
            (tmul2 J (X ⊗ Y) Z ((objEquiv J (X ⊗ Y)).symm (tmul2 J X Y x y a)) z b) =
          tmul3 (include12 H (J.val : H ⊗[k] H) *
            TensorProduct.assoc k H H H ((Coalgebra.comul (R := k)).rTensor H b) *
            include12 H (↑J.val⁻¹ : H ⊗[k] H) *
            include12 H a) := by
        induction b using TensorProduct.inductionOn with
        | add _ _ h₁ h₂ => simp only [map_add, mul_add, add_mul, h₁, h₂]
        | tmul b₁ b₂ =>
          rw [tmul2_tmul, objEquiv_smul J (X ⊗ Y), LinearEquiv.apply_symm_apply]
          induction a using TensorProduct.inductionOn with
          | add _ _ h₁ h₂ =>
            simp only [map_add, smul_add, TauCeti.BialgebraModule.add_tmul, mul_add, h₁, h₂]
          | tmul a₁ a₂ =>
            rw [tmul2_tmul, smul_tmul_eq_tmul2]
            have hw (t : H ⊗[k] H) : (α_ X Y Z).hom.hom
                (TauCeti.BialgebraModule.tmul k (DrinfeldTwistDeform J)
                  (tmul2 J X Y (a₁ • x) (a₂ • y) t) (objEquiv J Z (b₂ • z))) =
                tmul3 (include12 H t * (a₁ ⊗ₜ[k] (a₂ ⊗ₜ[k] b₂))) := by
              induction t using TensorProduct.inductionOn with
              | add _ _ h₁ h₂ =>
                simp only [map_add, TauCeti.BialgebraModule.add_tmul, add_mul, h₁, h₂]
              | tmul t₁ t₂ =>
                rw [tmul2_tmul, TauCeti.HopfModuleCat.associator_hom_tmul]
                simp only [include12_tmul,
                  Algebra.TensorProduct.tmul_mul_tmul, htmul3, mul_smul, one_mul]
                rfl
            rw [hw]; congr 1
            have ha : (a₁ ⊗ₜ[k] (a₂ ⊗ₜ[k] b₂) : H ⊗[k] (H ⊗[k] H)) =
                (1 ⊗ₜ[k] (1 ⊗ₜ[k] b₂)) * include12 H (a₁ ⊗ₜ[k] a₂) := by
              simp [include12_tmul, Algebra.TensorProduct.tmul_mul_tmul]
            rw [ha, map_mul, map_mul]
            calc _ = include12 H (J.val : H ⊗[k] H) *
                    (include12 H (Coalgebra.comul b₁) *
                      (include12 H (↑J.val⁻¹ : H ⊗[k] H) *
                        (1 ⊗ₜ[k] (1 ⊗ₜ[k] b₂)))) *
                    include12 H (a₁ ⊗ₜ[k] a₂) := by simp [mul_assoc]
              _ = _ := by
                rw [include12_comm_one_tmul, ← mul_assoc _ (1 ⊗ₜ[k] (1 ⊗ₜ[k] b₂)),
                  include12_mul_one_tmul]
                simp [LinearMap.rTensor_tmul, mul_assoc]
      have hR (a b : H ⊗[k] H) :
          tmul2 J X (Y ⊗ Z) x ((objEquiv J (Y ⊗ Z)).symm (tmul2 J Y Z y z a)) b =
          tmul3 (include23 H (J.val : H ⊗[k] H) *
            (Coalgebra.comul (R := k)).lTensor H b *
            include23 H (↑J.val⁻¹ : H ⊗[k] H) *
            include23 H a) := by
        induction b using TensorProduct.inductionOn with
        | add _ _ h₁ h₂ => simp only [map_add, mul_add, add_mul, h₁, h₂]
        | tmul b₁ b₂ =>
          rw [tmul2_tmul, objEquiv_smul J (Y ⊗ Z), LinearEquiv.apply_symm_apply]
          induction a using TensorProduct.inductionOn with
          | add _ _ h₁ h₂ =>
            simp only [map_add, smul_add, TauCeti.BialgebraModule.tmul_add, mul_add, h₁, h₂]
          | tmul a₁ a₂ =>
            rw [tmul2_tmul, smul_tmul_eq_tmul2]
            have hw (t : H ⊗[k] H) :
                (TauCeti.BialgebraModule.tmul k (DrinfeldTwistDeform J)
                  (objEquiv J X (b₁ • x)) (tmul2 J Y Z (a₁ • y) (a₂ • z) t) :
                  (X ⊗ YZ : TauCeti.HopfModuleCat k (DrinfeldTwistDeform J))) =
                tmul3 (include23 H t * (b₁ ⊗ₜ[k] (a₁ ⊗ₜ[k] a₂))) := by
              induction t using TensorProduct.inductionOn with
              | add _ _ h₁ h₂ =>
                simp only [map_add, TauCeti.BialgebraModule.tmul_add, add_mul, h₁, h₂]
              | tmul t₁ t₂ =>
                rw [tmul2_tmul]
                simp only [include23_tmul,
                  Algebra.TensorProduct.tmul_mul_tmul, htmul3, mul_smul, one_mul]
                rfl
            rw [hw]; congr 1
            have ha : (b₁ ⊗ₜ[k] (a₁ ⊗ₜ[k] a₂) : H ⊗[k] (H ⊗[k] H)) =
                (b₁ ⊗ₜ[k] (1 ⊗ₜ[k] 1)) * include23 H (a₁ ⊗ₜ[k] a₂) := by
              simp [include23_tmul, Algebra.TensorProduct.tmul_mul_tmul]
            rw [ha, map_mul, map_mul]
            calc _ = include23 H (J.val : H ⊗[k] H) *
                    (include23 H (Coalgebra.comul b₂) *
                      (include23 H (↑J.val⁻¹ : H ⊗[k] H) *
                        (b₁ ⊗ₜ[k] (1 ⊗ₜ[k] 1)))) *
                    include23 H (a₁ ⊗ₜ[k] a₂) := by simp [mul_assoc]
              _ = _ := by
                rw [include23_comm_tmul_one,
                  ← mul_assoc _ (b₁ ⊗ₜ[k] ((1 : H) ⊗ₜ[k] (1 : H))),
                  include23_mul_tmul_one]
                simp [LinearMap.lTensor_tmul, mul_assoc]
      have hwR : (((modFunctor J).obj X ◁ (modIso J Y Z).hom).hom
          ((α_ ((modFunctor J).obj X) ((modFunctor J).obj Y) ((modFunctor J).obj Z)).hom.hom
            (TauCeti.BialgebraModule.tmul k H
              (TauCeti.BialgebraModule.tmul k H x y :
                ((modFunctor J).obj X ⊗ (modFunctor J).obj Y : TauCeti.HopfModuleCat k H)) z))) =
          TauCeti.BialgebraModule.tmul k H x
            ((modIso J Y Z).hom.hom (TauCeti.BialgebraModule.tmul k H y z)) := by
        rw [TauCeti.HopfModuleCat.associator_hom_tmul]
        exact TauCeti.HopfModuleCat.whiskerLeft_tmul (modIso J Y Z).hom x
          (TauCeti.BialgebraModule.tmul k H y z)
      rw [TauCeti.HopfModuleCat.hom_comp, TauCeti.HopfModuleCat.hom_comp,
        LinearMap.comp_apply, LinearMap.comp_apply,
        TauCeti.HopfModuleCat.hom_comp, TauCeti.HopfModuleCat.hom_comp,
        LinearMap.comp_apply, LinearMap.comp_apply,
        TauCeti.HopfModuleCat.whiskerRight_tmul, objEquiv_map, modIso_hom_tmul,
        hwR, modIso_hom_tmul,
        ← LinearEquiv.symm_apply_apply (objEquiv J (X ⊗ Y)) ((modIso J X Y).hom.hom _),
        modIso_hom_tmul,
        ← LinearEquiv.symm_apply_apply (objEquiv J (Y ⊗ Z)) ((modIso J Y Z).hom.hom _),
        modIso_hom_tmul, hL, hR]
      have h12 : include12 H (↑J.val⁻¹ : H ⊗[k] H) *
          include12 H (J.val : H ⊗[k] H) = 1 := by
        rw [← map_mul, Units.inv_mul, map_one]
      have h23 : include23 H (↑J.val⁻¹ : H ⊗[k] H) *
          include23 H (J.val : H ⊗[k] H) = 1 := by
        rw [← map_mul, Units.inv_mul, map_one]
      simp only [mul_assoc, h12, h23, mul_one, J.pentagon]
  left_unitality X := by
    apply TauCeti.HopfModuleCat.tensor_ext; intro r x
    let UJ := 𝟙_ (TauCeti.HopfModuleCat k (DrinfeldTwistDeform J))
    apply (objEquiv J X).injective
    simp only [TauCeti.HopfModuleCat.hom_comp, LinearMap.comp_apply,
      TauCeti.HopfModuleCat.leftUnitor_hom_tmul, TauCeti.HopfModuleCat.whiskerRight_tmul,
      objEquiv_map, modIso_hom_tmul]
    have hl (t : H ⊗[k] H) : (λ_ X).hom.hom (tmul2 J UJ X ((unitIso J).hom.hom r) x t) =
        objEquiv J X (TauCeti.BialgebraModule.trivialEquiv k H r •
          (TensorProduct.lid k H ((Coalgebra.counit (R := k)).rTensor H t) • x)) := by
      induction t using TensorProduct.inductionOn with
      | add _ _ h₁ h₂ => simp only [map_add, add_smul, smul_add, h₁, h₂]
      | tmul a b =>
        rw [tmul2_tmul, TauCeti.HopfModuleCat.leftUnitor_hom_tmul, objEquiv_smul,
          trivialEquiv_smul' (A := DrinfeldTwistDeform J), DrinfeldTwistDeform.counit_apply,
          AlgEquiv.apply_symm_apply]
        have hu : TauCeti.BialgebraModule.trivialEquiv k (DrinfeldTwistDeform J)
            (objEquiv J UJ ((unitIso J).hom.hom r)) =
            TauCeti.BialgebraModule.trivialEquiv k H r := by simp [unitIso, UJ]
        rw [hu, LinearMap.rTensor_tmul, TensorProduct.lid_tmul, smul_assoc, smul_comm, ← mul_smul,
          mul_comm, ← (objEquiv J X).map_smul]
    rw [hl, J.counit_left, one_smul]
  right_unitality X := by
    apply TauCeti.HopfModuleCat.tensor_ext; intro x r
    let UJ := 𝟙_ (TauCeti.HopfModuleCat k (DrinfeldTwistDeform J))
    apply (objEquiv J X).injective
    simp only [TauCeti.HopfModuleCat.hom_comp, LinearMap.comp_apply,
      TauCeti.HopfModuleCat.rightUnitor_hom_tmul, TauCeti.HopfModuleCat.whiskerLeft_tmul,
      objEquiv_map, modIso_hom_tmul]
    have hr (t : H ⊗[k] H) : (ρ_ X).hom.hom (tmul2 J X UJ x ((unitIso J).hom.hom r) t) =
        objEquiv J X (TauCeti.BialgebraModule.trivialEquiv k H r •
          (TensorProduct.rid k H ((Coalgebra.counit (R := k)).lTensor H t) • x)) := by
      induction t using TensorProduct.inductionOn with
      | add _ _ h₁ h₂ => simp only [map_add, add_smul, smul_add, h₁, h₂]
      | tmul a b =>
        rw [tmul2_tmul, TauCeti.HopfModuleCat.rightUnitor_hom_tmul, objEquiv_smul,
          trivialEquiv_smul' (A := DrinfeldTwistDeform J), DrinfeldTwistDeform.counit_apply,
          AlgEquiv.apply_symm_apply]
        have hu : TauCeti.BialgebraModule.trivialEquiv k (DrinfeldTwistDeform J)
            (objEquiv J UJ ((unitIso J).hom.hom r)) =
            TauCeti.BialgebraModule.trivialEquiv k H r := by simp [unitIso, UJ]
        rw [hu, LinearMap.lTensor_tmul, TensorProduct.rid_tmul, smul_assoc, smul_comm, ← mul_smul,
          mul_comm, ← (objEquiv J X).map_smul]
    rw [hr, J.counit_right, one_smul]

noncomputable instance : (modFunctor J).Monoidal := (modFunctorCoreMonoidal J).toMonoidal

/-- **$k$-linear monoidal equivalence** between $H^J$-modules and $H$-modules induced by a
Drinfeld twist $J$. -/
@[expose] def modEquivalence :
    TauCeti.HopfModuleCat k (DrinfeldTwistDeform J) ≌ TauCeti.HopfModuleCat k H where
  functor := modFunctor J
  inverse := modInvFunctor J
  unitIso := NatIso.ofComponents (fun _X ↦
    { hom := ConcreteCategory.ofHom (C := ModuleCat (DrinfeldTwistDeform J))
        { toFun := id, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
      inv := ConcreteCategory.ofHom (C := ModuleCat (DrinfeldTwistDeform J))
        { toFun := id, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
      hom_inv_id := rfl
      inv_hom_id := rfl }) fun _ ↦ rfl
  counitIso := NatIso.ofComponents (fun _X ↦
    { hom := ConcreteCategory.ofHom (C := ModuleCat H)
        { toFun := id, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
      inv := ConcreteCategory.ofHom (C := ModuleCat H)
        { toFun := id, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
      hom_inv_id := rfl
      inv_hom_id := rfl }) fun _ ↦ rfl
  functor_unitIso_comp _ := rfl

@[simp, grind =] theorem modEquivalence_functor :
    (modEquivalence J).functor = modFunctor J := by rfl

@[simp, grind =] theorem modEquivalence_inverse :
    (modEquivalence J).inverse = modInvFunctor J := by rfl

noncomputable instance : (modEquivalence J).functor.Monoidal :=
  inferInstanceAs (modFunctor J).Monoidal

noncomputable instance : (modEquivalence J).inverse.Monoidal :=
  (modEquivalence J).inverseMonoidal

noncomputable instance : (modEquivalence J).IsMonoidal := by
  dsimp [CategoryTheory.Equivalence.IsMonoidal]
  infer_instance
end ModEquiv
end DrinfeldTwist

/-! ### 2. Semisimple–Cosemisimple Duality and Larson–Radford Involutive Antipode Criterion -/

universe u v

section LarsonRadford
variable {k : Type u} {H : Type v} [Field k] [Ring H] [HopfAlgebra k H] [FiniteDimensional k H]

/-- **Semisimple–cosemisimple duality**: for a finite-dimensional Hopf algebra $H$ over a field $k$,
the dual Hopf algebra `TauCeti.ConvolutionDual k H` is semisimple as a ring if and only if $H$ is
cosemisimple (`TauCeti.Coalgebra.IsLinearlyReductive k H`). -/
theorem isSemisimpleRing_convolutionDual_iff :
    IsSemisimpleRing (TauCeti.ConvolutionDual k H) ↔
      TauCeti.Coalgebra.IsLinearlyReductive.{u, v, u} k H := by
  have h1 := isSemisimpleRing_iff_exists_leftIntegral_counit_ne_zero (k := k)
    (H := TauCeti.ConvolutionDual k H)
  have h2 := (isLinearlyReductive_tfae_of_finiteDimensional (k := k) (H := H)).out 1 3
  rw [h1, h2]
  have hmem (φ : TauCeti.ConvolutionDual k H) :
      φ ∈ TauCeti.leftIntegral k (TauCeti.ConvolutionDual k H) ↔
        φ.ofConv.IsLeftInvariantIntegral := by
    rw [TauCeti.mem_leftIntegral_iff, LinearMap.isLeftInvariantIntegral_iff]
    refine ⟨fun h x ↦ ?_, fun h ψ ↦ WithConv.ext <| LinearMap.ext fun x ↦ ?_⟩
    · apply (Module.Free.chooseBasis k H).eval_injective
      ext ψ
      have hψ := congrArg (fun f : TauCeti.ConvolutionDual k H ↦ f.ofConv x) (h (toConv ψ))
      change (toConv ψ * φ) x = _ at hψ
      rw [TauCeti.ConvolutionDual.mul_apply_eq_lTensor] at hψ
      simpa [TauCeti.ConvolutionDual.counit_apply, map_smul, smul_eq_mul, mul_comm] using hψ
    · change (ψ * φ) x = (Coalgebra.counit (R := k) ψ • φ) x
      rw [TauCeti.ConvolutionDual.mul_apply_eq_lTensor, h x, map_smul, smul_eq_mul, mul_comm]
      rfl
  refine ⟨fun ⟨φ, hφ, hc⟩ ↦ ?_, fun ⟨ψ, hψ, hone⟩ ↦ ?_⟩
  · have hc' : φ.ofConv 1 ≠ 0 := hc
    refine ⟨(φ.ofConv 1)⁻¹ • φ.ofConv, (TauCeti.isLeftCointegral_def _).mpr fun x ↦ ?_,
      by simp [hc']⟩
    simpa [LinearMap.smul_apply, smul_smul] using
      congrArg ((φ.ofConv 1)⁻¹ • ·) (LinearMap.isLeftInvariantIntegral_iff.mp ((hmem φ).mp hφ) x)
  · exact ⟨toConv ψ, (hmem _).mpr (LinearMap.isLeftInvariantIntegral_iff.mpr
      ((TauCeti.isLeftCointegral_def ψ).mp hψ)),
      by simp [TauCeti.ConvolutionDual.counit_apply, hone]⟩

/-- **Larson–Radford involutive trace identity**: when $S^2 = \mathrm{id}_H$, for any left integral
$\Lambda \in \int_H^l$ and right-invariant integral $\lambda \in \int_{H^*}^r$ normalized by
$\lambda(\Lambda) = 1$,
$\varepsilon(\Lambda)\,\lambda(1_H) = \mathrm{Tr}_H(S^2) = (\dim_k H) \cdot 1_k$. -/
theorem counit_mul_cointegral_one_eq_trace_antipode_sq
    (hS2 : (antipode k : H →ₗ[k] H) ∘ₗ antipode k = LinearMap.id)
    {Λ : H} (hΛ : Λ ∈ TauCeti.leftIntegral k H) {φ : H →ₗ[k] k}
    (hφ : φ.IsRightInvariantIntegral) (hnorm : φ Λ = 1) :
    Coalgebra.counit (R := k) Λ * φ 1 =
        LinearMap.trace k H ((antipode k : H →ₗ[k] H) ∘ₗ antipode k) ∧
      LinearMap.trace k H ((antipode k : H →ₗ[k] H) ∘ₗ antipode k) = (Module.finrank k H : k) := by
  refine ⟨?_, by rw [hS2, LinearMap.trace_id]⟩
  have hrec := hφ.sum_apply_mul_smul_antipode hΛ hnorm (ℛ k Λ)
  have hid : (antipode k : H →ₗ[k] H) ∘ₗ antipode k = ∑ i ∈ (ℛ k Λ).index,
      dualTensorHom k H H ((φ ∘ₗ LinearMap.mulRight k ((ℛ k Λ).left i)) ⊗ₜ[k]
        antipode k ((ℛ k Λ).right i)) := LinearMap.ext fun x ↦ by
    rw [hS2]; simpa [map_sum, dualTensorHom_apply] using (hrec x).symm
  rw [hid, map_sum]
  simp only [LinearMap.trace_eq_contract_apply, contractLeft_apply, LinearMap.comp_apply,
    LinearMap.mulRight_apply, ← map_sum]
  have hS2_apply (x : H) : antipode k (antipode k x) = x := LinearMap.congr_fun hS2 x
  have hsum : ∑ i ∈ (ℛ k Λ).index, antipode k ((ℛ k Λ).right i) * (ℛ k Λ).left i =
      Coalgebra.counit (R := k) Λ • (1 : H) := by
    have h1 : ∀ i ∈ (ℛ k Λ).index, antipode k ((ℛ k Λ).right i) * (ℛ k Λ).left i =
        antipode k (antipode k ((ℛ k Λ).left i) * (ℛ k Λ).right i) := fun i _ ↦ by
      rw [antipode_mul_antidistrib, hS2_apply]
    rw [Finset.sum_congr rfl h1, ← map_sum]
    have h2 : ∑ i ∈ (ℛ k Λ).index, antipode k ((ℛ k Λ).left i) * (ℛ k Λ).right i =
        Coalgebra.counit (R := k) Λ • (1 : H) := by
      simpa [← (ℛ k Λ).eq, map_sum, Algebra.algebraMap_eq_smul_one] using
        mul_antipode_rTensor_comul_apply (R := k) Λ
    rw [h2, map_smul, HopfAlgebra.antipode_one]
  rw [hsum, map_smul, smul_eq_mul]

/-- **Larson–Radford involutive antipode criterion**: if $S^2 = \mathrm{id}_H$ and
$(\dim_k H) \cdot 1_k \ne 0$ in $k$, then both $H$ and $H^*$ are semisimple and unimodular. -/
theorem semisimple_and_unimodular_of_antipode_sq_eq_id
    (hS2 : (antipode k : H →ₗ[k] H) ∘ₗ antipode k = LinearMap.id)
    (hchar : (Module.finrank k H : k) ≠ 0) :
    IsSemisimpleRing H ∧ IsSemisimpleRing (TauCeti.ConvolutionDual k H) ∧
      Bialgebra.IsUnimodular k H ∧ Bialgebra.IsUnimodular k (TauCeti.ConvolutionDual k H) := by
  obtain ⟨φ, hφ, hφ0⟩ := exists_ne_zero_isRightInvariantIntegral (k := k) (H := H)
  obtain ⟨Λ, hnorm, -⟩ :=
    (hφ.isFrobeniusFunctional hφ0).existsUnique_leftIntegral_apply_eq_one
  obtain ⟨htr, hdim⟩ := counit_mul_cointegral_one_eq_trace_antipode_sq hS2 Λ.2 hφ hnorm
  have hprod : Coalgebra.counit (R := k) (Λ : H) * φ 1 ≠ 0 := by rw [htr, hdim]; exact hchar
  have hssH : IsSemisimpleRing H :=
    (isSemisimpleRing_iff_exists_leftIntegral_counit_ne_zero (k := k) (H := H)).mpr
      ⟨(Λ : H), Λ.2, left_ne_zero_of_mul hprod⟩
  have hssDual : IsSemisimpleRing (TauCeti.ConvolutionDual k H) :=
    isSemisimpleRing_convolutionDual_iff.mpr <|
      (isLinearlyReductive_iff_exists_isRightCointegral k H).mpr
        ⟨(φ 1)⁻¹ • φ, (TauCeti.isRightCointegral_def _).mpr fun x ↦ by
          simpa [LinearMap.smul_apply, smul_smul] using
            congrArg ((φ 1)⁻¹ • ·) (LinearMap.isRightInvariantIntegral_iff.mp hφ x),
         by simp [right_ne_zero_of_mul hprod]⟩
  exact ⟨hssH, hssDual, @isUnimodular_of_isSemisimpleRing k H _ _ _ hssH,
    @isUnimodular_of_isSemisimpleRing k (TauCeti.ConvolutionDual k H) _ _ _ hssDual⟩
end LarsonRadford

namespace SweedlerFour
/-- Over a field $k$ with $\mathrm{char}(k) \ne 2$, Sweedler's $4$-dimensional Hopf algebra
$H_4(k)$ has $S^2 \ne \mathrm{id}$, $S^4 = \mathrm{id}$, and neither $H_4(k)$ nor $H_4(k)^*$ is
semisimple. -/
theorem antipode_pow_four_and_not_semisimple {k : Type*} [Field k] (h2 : (2 : k) ≠ 0) :
    (antipode k : SweedlerFour k →ₗ[k] SweedlerFour k) ∘ₗ antipode k ≠ LinearMap.id ∧
      ((antipode k : SweedlerFour k →ₗ[k] SweedlerFour k) ∘ₗ antipode k) ∘ₗ
        (antipode k ∘ₗ antipode k) = LinearMap.id ∧
      ¬ IsSemisimpleRing (SweedlerFour k) ∧
      ¬ IsSemisimpleRing (TauCeti.ConvolutionDual k (SweedlerFour k)) := by
  refine ⟨fun h ↦ ?_, ?_, fun hss ↦ SweedlerFour.not_isUnimodular h2
    (@isUnimodular_of_isSemisimpleRing k (SweedlerFour k) _ _ _ hss),
    fun hss ↦ SweedlerFour.not_isLinearlyReductive k (isSemisimpleRing_convolutionDual_iff.mp hss)⟩
  · have hx := congrArg cx (LinearMap.congr_fun h (x : SweedlerFour k))
    simp only [LinearMap.comp_apply, LinearMap.id_apply, antipode_x, map_neg, antipode_gx,
      neg_cx, x_cx] at hx
    exact h2 <| (one_add_one_eq_two.symm.trans (congrArg (· + (1 : k)) hx.symm)).trans
      (neg_add_cancel 1)
  · apply SweedlerFour.linearMap_ext <;> simp
end SweedlerFour
end HopfAlgebra
