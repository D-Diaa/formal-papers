module

public import PaperLib.Algebra.Bialgebra.SweedlerFour
public import PaperLib.Algebra.HopfAlgebra.Antipode
public import TauCeti.Algebra.HopfAlgebra.FiniteDual.Basic
public import TauCeti.Algebra.HopfAlgebra.InverseAntipode

import PaperLib.Algebra.HopfAlgebra.HopfModule
import Mathlib.RingTheory.HopfAlgebra.TensorProduct
import TauCeti.Algebra.HopfAlgebra.Antipode

/-!
# Skew-Hopf Pairings and the Canonical Pairing with the Coopposite Convolution Dual

We develop skew-Hopf pairings (`HopfAlgebra.IsHopfPairing`, `HopfAlgebra.HopfPairing`) between two
`R`-bialgebras `H` and `K` matching `K` with `H^{*\mathrm{cop}}`, establish antipode and inverse
antipode compatibility (`pair_antipode_antipode`, `pair_inverseAntipode_left`,
`pair_antipode_left_eq_inverseAntipode_right`, `pair_inverseAntipode_right`,
`pair_inverseAntipode_antipode`), construct the canonical skew-Hopf pairing `HopfPairing.dualCoop`
between a finite projective `R`-bialgebra `H` and `Coalgebra.Coop (TauCeti.ConvolutionDual R H)`,
prove the inverse-antipode formula for the coopposite dual over a field
(`HopfPairing.dualCoop_antipode_eq_inverseAntipode`), and exhibit a non-cocommutative witness on
`HopfAlgebra.SweedlerFour ℚ`.

## Main declarations

- `HopfAlgebra.IsHopfPairing`, `HopfAlgebra.isHopfPairing_iff`, `HopfAlgebra.HopfPairing`:
  skew-Hopf pairings `H →ₗ[R] K →ₗ[R] R` matching `K` with `H^{*\mathrm{cop}}`.
- `HopfAlgebra.HopfPairing.pair_antipode_antipode`,
  `HopfAlgebra.HopfPairing.pair_inverseAntipode_left`,
  `HopfAlgebra.HopfPairing.pair_antipode_left_eq_inverseAntipode_right`,
  `HopfAlgebra.HopfPairing.pair_inverseAntipode_right`,
  `HopfAlgebra.HopfPairing.pair_inverseAntipode_antipode`,
  `HopfAlgebra.HopfPairing.pair_antipode_left_eq_pair_antipode_right_of_isCocomm`:
  antipode and inverse-antipode compatibility identities.
- `HopfAlgebra.HopfPairing.dualCoop`, `HopfAlgebra.HopfPairing.dualCoop_bijective_antipode`,
  `HopfAlgebra.HopfPairing.dualCoop_conv_bijective_antipode`,
  `HopfAlgebra.HopfPairing.dualCoop_inverseAntipode_conv_apply`,
  `HopfAlgebra.HopfPairing.dualCoop_antipode_eq_inverseAntipode`,
  `HopfAlgebra.HopfPairing.dualCoop_antipode_apply`,
  `HopfAlgebra.HopfPairing.dualCoop_antipode_ne_cop_antipode_sweedlerFour`:
  canonical pairing with `Coalgebra.Coop (TauCeti.ConvolutionDual R H)`, dual antipode formulas,
  and the `HopfAlgebra.SweedlerFour ℚ` witness.
-/

public section

open Coalgebra Bialgebra TensorProduct WithConv

namespace HopfAlgebra

section IsHopfPairing

variable {R H K : Type*} [CommSemiring R] [Semiring H] [Bialgebra R H] [Semiring K]
  [Bialgebra R K]

/-- Predicate asserting that an `R`-bilinear pairing `pair : H →ₗ[R] K →ₗ[R] R` is a skew-Hopf
pairing matching `K` with `H^{*\mathrm{cop}}`. -/
class IsHopfPairing (pair : H →ₗ[R] K →ₗ[R] R) : Prop where
  /-- Multiplication on `K` dualizes comultiplication on `H`:
  `pair a (b₁ * b₂) = ∑ pair a₍₁₎ b₁ * pair a₍₂₎ b₂`. -/
  pair_mul_right' : ∀ (a : H) (b₁ b₂ : K),
    pair a (b₁ * b₂) =
      LinearMap.mul' R R (_root_.TensorProduct.map (pair.flip b₁) (pair.flip b₂)
        (Coalgebra.comul (R := R) a))
  /-- Unit on `K` dualizes the counit on `H`: `pair a 1 = ε(a)`. -/
  pair_one_right' : ∀ a : H, pair a 1 = Coalgebra.counit (R := R) a
  /-- Multiplication on `H` dualizes reversed comultiplication on `K`:
  `pair (a₁ * a₂) b = ∑ pair a₂ b₍₁₎ * pair a₁ b₍₂₎`. -/
  pair_mul_left' : ∀ (a₁ a₂ : H) (b : K),
    pair (a₁ * a₂) b =
      LinearMap.mul' R R (_root_.TensorProduct.map (pair a₂) (pair a₁)
        (Coalgebra.comul (R := R) b))
  /-- Unit on `H` dualizes the counit on `K`: `pair 1 b = ε(b)`. -/
  pair_one_left' : ∀ b : K, pair 1 b = Coalgebra.counit (R := R) b

/-- Characterization of `HopfAlgebra.IsHopfPairing` by its four pairing axioms. -/
@[grind =]
theorem isHopfPairing_iff (pair : H →ₗ[R] K →ₗ[R] R) :
    IsHopfPairing pair ↔
      (∀ (a : H) (b₁ b₂ : K), pair a (b₁ * b₂) =
        LinearMap.mul' R R (_root_.TensorProduct.map (pair.flip b₁) (pair.flip b₂)
          (Coalgebra.comul (R := R) a))) ∧
      (∀ a : H, pair a 1 = Coalgebra.counit (R := R) a) ∧
      (∀ (a₁ a₂ : H) (b : K), pair (a₁ * a₂) b =
        LinearMap.mul' R R (_root_.TensorProduct.map (pair a₂) (pair a₁)
          (Coalgebra.comul (R := R) b))) ∧
      (∀ b : K, pair 1 b = Coalgebra.counit (R := R) b) :=
  ⟨fun h ↦ ⟨h.1, h.2, h.3, h.4⟩, fun ⟨h1, h2, h3, h4⟩ ↦ ⟨h1, h2, h3, h4⟩⟩

end IsHopfPairing

/-- Bundled skew-Hopf pairing `H →ₗ[R] K →ₗ[R] R` between two `R`-bialgebras `H` and `K`. -/
@[ext]
structure HopfPairing (R H K : Type*) [CommSemiring R] [Semiring H] [Bialgebra R H]
    [Semiring K] [Bialgebra R K] where
  /-- Underlying `R`-bilinear map `H →ₗ[R] K →ₗ[R] R`. -/
  toLinearMap : H →ₗ[R] K →ₗ[R] R
  /-- Multiplication on `K` dualizes comultiplication on `H`. -/
  pair_mul_right' : ∀ (a : H) (b₁ b₂ : K),
    toLinearMap a (b₁ * b₂) =
      LinearMap.mul' R R (_root_.TensorProduct.map (toLinearMap.flip b₁) (toLinearMap.flip b₂)
        (Coalgebra.comul (R := R) a))
  /-- Unit on `K` dualizes the counit on `H`. -/
  pair_one_right' : ∀ a : H, toLinearMap a 1 = Coalgebra.counit (R := R) a
  /-- Multiplication on `H` dualizes reversed comultiplication on `K`. -/
  pair_mul_left' : ∀ (a₁ a₂ : H) (b : K),
    toLinearMap (a₁ * a₂) b =
      LinearMap.mul' R R (_root_.TensorProduct.map (toLinearMap a₂) (toLinearMap a₁)
        (Coalgebra.comul (R := R) b))
  /-- Unit on `H` dualizes the counit on `K`. -/
  pair_one_left' : ∀ b : K, toLinearMap 1 b = Coalgebra.counit (R := R) b

namespace HopfPairing

section BialgebraAPI

variable {R H K : Type*} [CommSemiring R] [Semiring H] [Bialgebra R H] [Semiring K]
  [Bialgebra R K]

/-- `FunLike` instance viewing `P : HopfPairing R H K` as a map `H → (K →ₗ[R] R)`. -/
instance instFunLike : FunLike (HopfPairing R H K) H (K →ₗ[R] R) where
  coe P := P.toLinearMap
  coe_injective P₁ P₂ h := by
    cases P₁; cases P₂
    congr 1
    exact DFunLike.coe_injective h

/-- `LinearMapClass` instance for `HopfPairing R H K`. -/
instance instLinearMapClass : LinearMapClass (HopfPairing R H K) R H (K →ₗ[R] R) where
  map_add P := P.toLinearMap.map_add
  map_smulₛₗ P := P.toLinearMap.map_smul

/-- Coercion of `P.toLinearMap` agrees with `P`. -/
@[simp, grind =]
theorem coe_toLinearMap (P : HopfPairing R H K) : ⇑P.toLinearMap = P := by rfl

/-- Construct a bundled `HopfPairing` from a bilinear map satisfying `IsHopfPairing`. -/
def ofIsHopfPairing (pair : H →ₗ[R] K →ₗ[R] R) (hp : IsHopfPairing pair) :
    HopfPairing R H K :=
  ⟨pair, hp.1, hp.2, hp.3, hp.4⟩

/-- Unfolding equation for `HopfPairing.ofIsHopfPairing`. -/
theorem ofIsHopfPairing_def (pair : H →ₗ[R] K →ₗ[R] R) (hp : IsHopfPairing pair) :
    (ofIsHopfPairing pair hp).toLinearMap = pair := by rfl

/-- Evaluation of `HopfPairing.ofIsHopfPairing` at `(a, b)`. -/
@[simp, grind =]
theorem ofIsHopfPairing_apply (pair : H →ₗ[R] K →ₗ[R] R) (hp : IsHopfPairing pair)
    (a : H) (b : K) : ofIsHopfPairing pair hp a b = pair a b := by rfl

/-- The underlying bilinear map of any `HopfPairing` satisfies `IsHopfPairing`. -/
theorem isHopfPairing (P : HopfPairing R H K) : IsHopfPairing P.toLinearMap :=
  ⟨P.pair_mul_right', P.pair_one_right', P.pair_mul_left', P.pair_one_left'⟩

/-- Multiplication on `K` dualizes comultiplication on `H`. -/
@[simp, grind =]
theorem pair_mul_right (P : HopfPairing R H K) (a : H) (b₁ b₂ : K) :
    P a (b₁ * b₂) =
      LinearMap.mul' R R (_root_.TensorProduct.map (P.toLinearMap.flip b₁)
        (P.toLinearMap.flip b₂) (Coalgebra.comul (R := R) a)) :=
  P.pair_mul_right' a b₁ b₂

/-- Unit on `K` dualizes the counit on `H`. -/
@[simp, grind =]
theorem pair_one_right (P : HopfPairing R H K) (a : H) :
    P a 1 = Coalgebra.counit (R := R) a :=
  P.pair_one_right' a

/-- Multiplication on `H` dualizes reversed comultiplication on `K`. -/
@[simp, grind =]
theorem pair_mul_left (P : HopfPairing R H K) (a₁ a₂ : H) (b : K) :
    P (a₁ * a₂) b =
      LinearMap.mul' R R (_root_.TensorProduct.map (P a₂) (P a₁)
        (Coalgebra.comul (R := R) b)) :=
  P.pair_mul_left' a₁ a₂ b

/-- Unit on `H` dualizes the counit on `K`. -/
@[simp, grind =]
theorem pair_one_left (P : HopfPairing R H K) (b : K) :
    P 1 b = Coalgebra.counit (R := R) b :=
  P.pair_one_left' b

/-- Sweedler-sum expansion of `P a (b₁ * b₂)` along a coproduct representation of `a`. -/
theorem pair_mul_right_sum (P : HopfPairing R H K) {a : H} {ι : Type*} (r : Repr R a ι)
    (b₁ b₂ : K) :
    P a (b₁ * b₂) = ∑ i ∈ r.index, P (r.left i) b₁ * P (r.right i) b₂ := by
  rw [pair_mul_right, ← r.eq, map_sum, map_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ rfl

/-- Sweedler-sum expansion of `P (a₁ * a₂) b` along a coproduct representation of `b`. -/
theorem pair_mul_left_sum (P : HopfPairing R H K) (a₁ a₂ : H) {b : K} {ι : Type*}
    (r : Repr R b ι) :
    P (a₁ * a₂) b = ∑ i ∈ r.index, P a₂ (r.left i) * P a₁ (r.right i) := by
  rw [pair_mul_left, ← r.eq, map_sum, map_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ rfl

/-- Evaluating a `HopfPairing` on `algebraMap R H r` yields `r * ε(b)`. -/
@[simp, grind =]
theorem pair_algebraMap_left (P : HopfPairing R H K) (r : R) (b : K) :
    P (algebraMap R H r) b = r * Coalgebra.counit (R := R) b := by
  rw [Algebra.algebraMap_eq_smul_one, map_smul, LinearMap.smul_apply, smul_eq_mul,
    pair_one_left]

/-- Evaluating a `HopfPairing` on `algebraMap R K r` yields `r * ε(a)`. -/
@[simp, grind =]
theorem pair_algebraMap_right (P : HopfPairing R H K) (a : H) (r : R) :
    P a (algebraMap R K r) = r * Coalgebra.counit (R := R) a := by
  rw [Algebra.algebraMap_eq_smul_one, map_smul, smul_eq_mul, pair_one_right]

end BialgebraAPI

section Antipode

variable {R H K : Type*} [CommSemiring R] [Semiring H] [HopfAlgebra R H] [Semiring K]
  [HopfAlgebra R K]

/-- Every Hopf pairing intertwines the antipodes of `H` and `K`:
`P (antipode R a) (antipode R b) = P a b`. -/
@[simp, grind =]
theorem pair_antipode_antipode (P : HopfPairing R H K) (a : H) (b : K) :
    P (antipode R a) (antipode R b) = P a b := by
  let pTen : H ⊗[R] K →ₗ[R] R := _root_.TensorProduct.lift P.toLinearMap
  let pRightS : H ⊗[R] K →ₗ[R] R := pTen ∘ₗ (antipode R (A := K)).lTensor H
  let pBothS : H ⊗[R] K →ₗ[R] R :=
    pTen ∘ₗ _root_.TensorProduct.map (antipode R) (antipode R)
  have h1 : toConv pTen * toConv pRightS = (1 : WithConv (H ⊗[R] K →ₗ[R] R)) := by
    apply WithConv.ofConv_injective; apply _root_.TensorProduct.ext'; intro x y
    rw [LinearMap.convMul_apply, LinearMap.convOne_apply, _root_.TensorProduct.comul_tmul,
      _root_.TensorProduct.counit_tmul, smul_eq_mul, Algebra.algebraMap_self_apply]
    have htb (tb : K ⊗[R] K) :
        LinearMap.mul' R R (_root_.TensorProduct.map pTen pRightS
          (AlgebraTensorModule.tensorTensorTensorComm R R R R H H K K
            (Coalgebra.comul (R := R) x ⊗ₜ[R] tb))) =
          P x (LinearMap.mul' R K ((antipode R).lTensor K tb)) := by
      induction tb using _root_.TensorProduct.inductionOn with
      | add u v hu hv => simp only [_root_.TensorProduct.tmul_add, map_add, hu, hv]
      | tmul b₁ b₂ =>
        have hta (ta : H ⊗[R] H) :
            LinearMap.mul' R R (_root_.TensorProduct.map pTen pRightS
              (AlgebraTensorModule.tensorTensorTensorComm R R R R H H K K
                (ta ⊗ₜ[R] (b₁ ⊗ₜ[R] b₂)))) =
              LinearMap.mul' R R (_root_.TensorProduct.map (P.toLinearMap.flip b₁)
                (P.toLinearMap.flip (antipode R b₂)) ta) := by
          induction ta using _root_.TensorProduct.inductionOn with
          | add u v hu hv => simp only [_root_.TensorProduct.add_tmul, map_add, hu, hv]
          | tmul a₁ a₂ => rfl
        rw [hta, LinearMap.lTensor_tmul, LinearMap.mul'_apply, P.pair_mul_right]
    rw [htb, HopfAlgebra.mul_antipode_lTensor_comul_apply, P.pair_algebraMap_right]
  have h2 : toConv pRightS * toConv pBothS = (1 : WithConv (H ⊗[R] K →ₗ[R] R)) := by
    apply WithConv.ofConv_injective; apply _root_.TensorProduct.ext'; intro x y
    rw [LinearMap.convMul_apply, LinearMap.convOne_apply, _root_.TensorProduct.comul_tmul,
      _root_.TensorProduct.counit_tmul, smul_eq_mul, Algebra.algebraMap_self_apply]
    have hta (ta : H ⊗[R] H) :
        LinearMap.mul' R R (_root_.TensorProduct.map pRightS pBothS
          (AlgebraTensorModule.tensorTensorTensorComm R R R R H H K K
            (ta ⊗ₜ[R] Coalgebra.comul (R := R) y))) =
          P (LinearMap.mul' R H ((antipode R).lTensor H ta)) (antipode R y) := by
      induction ta using _root_.TensorProduct.inductionOn with
      | add u v hu hv =>
        simp only [_root_.TensorProduct.add_tmul, map_add, LinearMap.add_apply, hu, hv]
      | tmul a₁ a₂ =>
        have htb (tb : K ⊗[R] K) :
            LinearMap.mul' R R (_root_.TensorProduct.map pRightS pBothS
              (AlgebraTensorModule.tensorTensorTensorComm R R R R H H K K
                ((a₁ ⊗ₜ[R] a₂) ⊗ₜ[R] tb))) =
              LinearMap.mul' R R (_root_.TensorProduct.map (P (antipode R a₂)) (P a₁)
                (_root_.TensorProduct.map (antipode R) (antipode R)
                  (_root_.TensorProduct.comm R K K tb))) := by
          induction tb using _root_.TensorProduct.inductionOn with
          | add u v hu hv => simp only [_root_.TensorProduct.tmul_add, map_add, hu, hv]
          | tmul b₁ b₂ =>
            simp only [AlgebraTensorModule.tensorTensorTensorComm_tmul,
              _root_.TensorProduct.map_tmul, LinearMap.mul'_apply,
              _root_.TensorProduct.comm_tmul]
            exact mul_comm _ _
        rw [htb, ← TauCeti.HopfAlgebra.antipode_comul_antidistrib_apply,
          LinearMap.lTensor_tmul, LinearMap.mul'_apply, P.pair_mul_left]
    rw [hta, HopfAlgebra.mul_antipode_lTensor_comul_apply, P.pair_algebraMap_left,
      HopfAlgebra.counit_antipode, mul_comm]
  have heq : pTen = pBothS := WithConv.toConv_injective (left_inv_eq_right_inv h1 h2)
  exact (LinearMap.congr_fun heq (a ⊗ₜ[R] b)).symm

/-- Moving a bijective inverse antipode from the left argument to the right antipode:
`P (S_H⁻¹ a) b = P a (S_K b)`. -/
theorem pair_inverseAntipode_left (P : HopfPairing R H K)
    (hSH : Function.Bijective (antipode R : H →ₗ[R] H)) (a : H) (b : K) :
    P (TauCeti.HopfAlgebra.inverseAntipode hSH a) b = P a (antipode R b) := by
  rw [← P.pair_antipode_antipode (TauCeti.HopfAlgebra.inverseAntipode hSH a) b,
    TauCeti.HopfAlgebra.antipode_inverseAntipode]

/-- Moving the left antipode to a bijective inverse antipode on the right:
`P (S_H a) b = P a (S_K⁻¹ b)`. -/
theorem pair_antipode_left_eq_inverseAntipode_right (P : HopfPairing R H K)
    (hSK : Function.Bijective (antipode R : K →ₗ[R] K)) (a : H) (b : K) :
    P (antipode R a) b = P a (TauCeti.HopfAlgebra.inverseAntipode hSK b) := by
  rw [← P.pair_antipode_antipode a (TauCeti.HopfAlgebra.inverseAntipode hSK b),
    TauCeti.HopfAlgebra.antipode_inverseAntipode]

/-- Moving a bijective inverse antipode from the right argument to the left antipode:
`P a (S_K⁻¹ b) = P (S_H a) b`. -/
theorem pair_inverseAntipode_right (P : HopfPairing R H K)
    (hSK : Function.Bijective (antipode R : K →ₗ[R] K)) (a : H) (b : K) :
    P a (TauCeti.HopfAlgebra.inverseAntipode hSK b) = P (antipode R a) b :=
  (P.pair_antipode_left_eq_inverseAntipode_right hSK a b).symm

/-- Joint inverse-antipode invariance: `P (S_H⁻¹ a) (S_K⁻¹ b) = P a b`. -/
theorem pair_inverseAntipode_antipode (P : HopfPairing R H K)
    (hSH : Function.Bijective (antipode R : H →ₗ[R] H))
    (hSK : Function.Bijective (antipode R : K →ₗ[R] K)) (a : H) (b : K) :
    P (TauCeti.HopfAlgebra.inverseAntipode hSH a)
      (TauCeti.HopfAlgebra.inverseAntipode hSK b) = P a b := by
  rw [P.pair_inverseAntipode_left hSH, TauCeti.HopfAlgebra.antipode_inverseAntipode]

/-- When `S_H² = id` at `a`, `P (S_H a) b = P a (S_K b)`. -/
theorem pair_antipode_left_eq_pair_antipode_right (P : HopfPairing R H K)
    (hS : ∀ x : H, antipode R (antipode R x) = x) (a : H) (b : K) :
    P (antipode R a) b = P a (antipode R b) := by
  rw [← P.pair_antipode_antipode (antipode R a) b, hS a]

/-- When `H` is cocommutative, `S_H² = id`, hence `P (S_H a) b = P a (S_K b)`. -/
theorem pair_antipode_left_eq_pair_antipode_right_of_isCocomm [Coalgebra.IsCocomm R H]
    (P : HopfPairing R H K) (a : H) (b : K) :
    P (antipode R a) b = P a (antipode R b) :=
  P.pair_antipode_left_eq_pair_antipode_right HopfAlgebra.antipode_antipode_of_isCocomm a b

end Antipode

section DualCoop

variable (R H : Type*) [CommSemiring R] [Semiring H] [Bialgebra R H] [Module.Finite R H]
  [Module.Projective R H]

/-- Canonical skew-Hopf pairing between a finite projective `R`-bialgebra `H` and
`Coalgebra.Coop (TauCeti.ConvolutionDual R H)`. -/
noncomputable def dualCoop :
    HopfPairing R H (Coalgebra.Coop (TauCeti.ConvolutionDual R H)) where
  toLinearMap :=
    { toFun a :=
        { toFun φ := φ.uncop.ofConv a
          map_add' _ _ := rfl
          map_smul' _ _ := rfl }
      map_add' a₁ a₂ := by ext φ; exact map_add φ.uncop.ofConv a₁ a₂
      map_smul' r a := by ext φ; exact map_smul φ.uncop.ofConv r a }
  pair_mul_right' a b₁ b₂ := by
    cases b₁ with | cop φ₁ => cases b₂ with | cop φ₂ =>
    change (φ₁ * φ₂).ofConv a = _
    rw [LinearMap.convMul_apply]
    rfl
  pair_one_right' a := by
    change (1 : TauCeti.ConvolutionDual R H).ofConv a = Coalgebra.counit (R := R) a
    rw [LinearMap.ofConv_one_eq_counit]
  pair_mul_left' a₁ a₂ b := by
    cases b with | cop φ =>
    change φ.ofConv (a₁ * a₂) = _
    rw [← TauCeti.ConvolutionDual.dualDistribEquiv_comul_apply R H φ a₁ a₂]
    have hstep (w : TauCeti.ConvolutionDual R H ⊗[R] TauCeti.ConvolutionDual R H) :
        TauCeti.ConvolutionDual.dualDistribEquiv R H w (a₁ ⊗ₜ[R] a₂) =
          LinearMap.mul' R R (_root_.TensorProduct.map
            ({ toFun := fun ψ ↦ ψ.ofConv a₂, map_add' := fun _ _ ↦ rfl,
               map_smul' := fun _ _ ↦ rfl } : TauCeti.ConvolutionDual R H →ₗ[R] R)
            ({ toFun := fun ψ ↦ ψ.ofConv a₁, map_add' := fun _ _ ↦ rfl,
               map_smul' := fun _ _ ↦ rfl } : TauCeti.ConvolutionDual R H →ₗ[R] R)
            (_root_.TensorProduct.comm R _ _ w)) := by
      induction w using _root_.TensorProduct.inductionOn with
      | add u v hu hv => simp only [map_add, LinearMap.add_apply, hu, hv]
      | tmul ψ₁ ψ₂ =>
        simp only [TauCeti.ConvolutionDual.dualDistribEquiv_tmul_apply,
          _root_.TensorProduct.comm_tmul, _root_.TensorProduct.map_tmul, LinearMap.mul'_apply]
        exact mul_comm _ _
    rw [hstep, Coalgebra.Coop.comul_cop]
    have hcomp :
        _root_.TensorProduct.map
            ({ toFun := fun ψ ↦ ψ.ofConv a₂, map_add' := fun _ _ ↦ rfl,
               map_smul' := fun _ _ ↦ rfl } : TauCeti.ConvolutionDual R H →ₗ[R] R)
            ({ toFun := fun ψ ↦ ψ.ofConv a₁, map_add' := fun _ _ ↦ rfl,
               map_smul' := fun _ _ ↦ rfl } : TauCeti.ConvolutionDual R H →ₗ[R] R) =
          _root_.TensorProduct.map
            ({ toFun := fun ψ : Coop (TauCeti.ConvolutionDual R H) ↦ ψ.uncop.ofConv a₂,
               map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl })
            ({ toFun := fun ψ : Coop (TauCeti.ConvolutionDual R H) ↦ ψ.uncop.ofConv a₁,
               map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }) ∘ₗ
          _root_.TensorProduct.map (Coalgebra.Coop.coopLinearEquiv R).toLinearMap
            (Coalgebra.Coop.coopLinearEquiv R).toLinearMap := by
      apply _root_.TensorProduct.ext'
      intro _ _
      rfl
    rw [hcomp]
    rfl
  pair_one_left' b := by
    cases b with | cop φ =>
    change φ.ofConv 1 = Coalgebra.counit (R := R) (Coalgebra.Coop.cop φ)
    rw [Coalgebra.Coop.counit_cop, TauCeti.ConvolutionDual.counit_apply]

/-- Unfolding equation for `HopfPairing.dualCoop`. -/
theorem dualCoop_def (a : H) (φ : Coalgebra.Coop (TauCeti.ConvolutionDual R H)) :
    dualCoop R H a φ = φ.uncop.ofConv a := by rfl

/-- Evaluation of `HopfPairing.dualCoop R H` at `a : H` and `φ : Coop (ConvolutionDual R H)`. -/
@[simp, grind =]
theorem dualCoop_apply (a : H) (φ : Coalgebra.Coop (TauCeti.ConvolutionDual R H)) :
    dualCoop R H a φ = φ.uncop.ofConv a := by rfl

end DualCoop

section DualCoopAntipode

variable (k H : Type*) [Field k] [Ring H] [HopfAlgebra k H] [FiniteDimensional k H]

/-- Over a field `k`, the antipode of any finite-dimensional Hopf algebra `H` is bijective. -/
theorem dualCoop_bijective_antipode :
    Function.Bijective (antipode k : H →ₗ[k] H) :=
  HopfAlgebra.bijective_antipode_of_finiteDimensional

/-- Over a field `k`, the convolution dual `TauCeti.ConvolutionDual k H` of a finite-dimensional
Hopf algebra `H` has bijective antipode. -/
theorem dualCoop_conv_bijective_antipode :
    Function.Bijective
      (antipode k : TauCeti.ConvolutionDual k H →ₗ[k] TauCeti.ConvolutionDual k H) := by
  let hSH := dualCoop_bijective_antipode k H
  let Sinv := TauCeti.HopfAlgebra.inverseAntipode hSH
  let invMap : TauCeti.ConvolutionDual k H → TauCeti.ConvolutionDual k H :=
    fun φ ↦ WithConv.toConv (φ.ofConv ∘ₗ Sinv)
  refine Function.bijective_iff_has_inverse.mpr ⟨invMap, fun φ ↦ ?_, fun φ ↦ ?_⟩
  · apply WithConv.ofConv_injective
    ext x
    simp [invMap, Sinv, TauCeti.ConvolutionDual.antipode_apply]
  · apply WithConv.ofConv_injective
    ext x
    simp [invMap, Sinv, TauCeti.ConvolutionDual.antipode_apply]

/-- The inverse antipode on `TauCeti.ConvolutionDual k H` acts by precomposition with the
inverse antipode on `H`. -/
@[simp, grind =]
theorem dualCoop_inverseAntipode_conv_apply (φ : TauCeti.ConvolutionDual k H) (h : H) :
    (TauCeti.HopfAlgebra.inverseAntipode (dualCoop_conv_bijective_antipode k H) φ).ofConv h =
      φ.ofConv (TauCeti.HopfAlgebra.inverseAntipode (dualCoop_bijective_antipode k H) h) := by
  let ψ : TauCeti.ConvolutionDual k H :=
    WithConv.toConv (φ.ofConv ∘ₗ
      TauCeti.HopfAlgebra.inverseAntipode (dualCoop_bijective_antipode k H))
  have hS : antipode k ψ = φ := by
    apply WithConv.ofConv_injective
    ext x
    simp [ψ, TauCeti.ConvolutionDual.antipode_apply]
  have hEq :
      TauCeti.HopfAlgebra.inverseAntipode (dualCoop_conv_bijective_antipode k H) φ = ψ := by
    rw [← hS, TauCeti.HopfAlgebra.inverseAntipode_antipode]
  rw [hEq]
  rfl

/-- The antipode on `Coalgebra.Coop (TauCeti.ConvolutionDual k H)` is `cop ∘ S_{H^*}^{-1}`. -/
theorem dualCoop_antipode_eq_inverseAntipode (φ : TauCeti.ConvolutionDual k H) :
    @antipode k (Coalgebra.Coop (TauCeti.ConvolutionDual k H)) _ _
        (HopfAlgebra.hopfAlgebraCoop (dualCoop_conv_bijective_antipode k H)).toHopfAlgebraStruct
        (Coalgebra.Coop.cop φ) =
      Coalgebra.Coop.cop
        (TauCeti.HopfAlgebra.inverseAntipode (dualCoop_conv_bijective_antipode k H) φ) := by
  rfl

/-- Evaluating the antipode of `Coalgebra.Coop (TauCeti.ConvolutionDual k H)` on `h : H` gives
`φ (S_H⁻¹ h)`. -/
@[grind =]
theorem dualCoop_antipode_apply (φ : TauCeti.ConvolutionDual k H) (h : H) :
    (@antipode k (Coalgebra.Coop (TauCeti.ConvolutionDual k H)) _ _
        (HopfAlgebra.hopfAlgebraCoop (dualCoop_conv_bijective_antipode k H)).toHopfAlgebraStruct
        (Coalgebra.Coop.cop φ)).uncop.ofConv h =
      φ.ofConv (TauCeti.HopfAlgebra.inverseAntipode (dualCoop_bijective_antipode k H) h) := by
  rw [dualCoop_antipode_eq_inverseAntipode, Coalgebra.Coop.uncop_cop,
    dualCoop_inverseAntipode_conv_apply]

/-- Non-cocommutative witness on `HopfAlgebra.SweedlerFour ℚ`: the antipode of
`(SweedlerFour ℚ)^{*\mathrm{cop}}` differs from `cop ∘ S_{H^*}`. -/
theorem dualCoop_antipode_ne_cop_antipode_sweedlerFour :
    ∃ φ : TauCeti.ConvolutionDual ℚ (SweedlerFour ℚ),
      @antipode ℚ (Coalgebra.Coop (TauCeti.ConvolutionDual ℚ (SweedlerFour ℚ))) _ _
          (HopfAlgebra.hopfAlgebraCoop
            (dualCoop_conv_bijective_antipode ℚ (SweedlerFour ℚ))).toHopfAlgebraStruct
          (Coalgebra.Coop.cop φ) ≠
        Coalgebra.Coop.cop (antipode ℚ φ) := by
  let φ : TauCeti.ConvolutionDual ℚ (SweedlerFour ℚ) :=
    WithConv.toConv (SweedlerFour.cxHom (R := ℚ))
  refine ⟨φ, fun hEq ↦ ?_⟩
  have hval := congrArg (fun z : Coalgebra.Coop (TauCeti.ConvolutionDual ℚ (SweedlerFour ℚ)) ↦
    z.uncop.ofConv (SweedlerFour.gx (R := ℚ))) hEq
  have hSinv :
      TauCeti.HopfAlgebra.inverseAntipode (dualCoop_bijective_antipode ℚ (SweedlerFour ℚ))
        (SweedlerFour.gx (R := ℚ)) = -(SweedlerFour.x (R := ℚ)) := by
    apply (dualCoop_bijective_antipode ℚ (SweedlerFour ℚ)).injective
    rw [TauCeti.HopfAlgebra.antipode_inverseAntipode, map_neg, SweedlerFour.antipode_x, neg_neg]
  rw [dualCoop_antipode_apply, Coalgebra.Coop.uncop_cop,
    TauCeti.ConvolutionDual.antipode_apply, hSinv, SweedlerFour.antipode_gx] at hval
  change SweedlerFour.cxHom (-(SweedlerFour.x (R := ℚ))) =
    SweedlerFour.cxHom (SweedlerFour.x (R := ℚ)) at hval
  simp only [map_neg, SweedlerFour.cxHom_apply, SweedlerFour.x_cx] at hval
  norm_num at hval

end DualCoopAntipode

end HopfPairing

end HopfAlgebra
