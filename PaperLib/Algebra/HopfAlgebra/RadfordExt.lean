module

public import PaperLib.Algebra.Algebra.Frobenius
public import PaperLib.Algebra.Algebra.OuterAut
public import PaperLib.Algebra.HopfAlgebra.Maschke
public import Mathlib.RingTheory.HopfAlgebra.GroupLike

import TauCeti.Algebra.HopfAlgebra.Antipode
import TauCeti.Algebra.HopfAlgebra.Cointegral.MonoidAlgebra

/-!
# Radford's Nakayama Automorphism Formula and $S^4$ Theorem

For Hopf algebras over a commutative semiring and finite-dimensional Hopf algebras over a field:

1. **Antipode square automorphism (`HopfAlgebra.antipodeSqAlgEquiv`)**: for bijective `antipode k`,
   `S²` is a `k`-bialgebra automorphism (`H ≃ₐ[k] H` and `H ≃ₐc[k] H`) preserving comultiplication
   and counit, with finite-dimensional specialization `HopfAlgebra.antipodeSqAlgEquivOfFinite`.
2. **Convolution dressing automorphisms (`HopfAlgebra.convLeftActAlgEquiv`,
   `HopfAlgebra.convRightActAlgEquiv`)**: for `χ : H →ₐ[k] k`, left and right contractions
   `h ↦ ∑ χ(h₂) • h₁` and `h ↦ ∑ χ(h₁) • h₂` define commuting automorphisms with inverses
   `algHomCompAntipode χ`, commuting with `antipodeSqAlgEquiv`, respecting `algHomConvMul` and
   `algHomConvPow`, and satisfying `ε (convLeftActAlgEquiv χ h) = χ h` and
   `ε (convRightActAlgEquiv χ h) = χ h`.
3. **Radford's Nakayama automorphism formula (`HopfAlgebra.nakayamaAut_isLeftInvariantIntegral`)**:
   for a nonzero left-invariant integral `φ : H →ₗ[k] k` on a finite-dimensional Hopf algebra,
   `φ (antipode k u) = φ u` on `TauCeti.rightIntegral k H`, and
   `hφ.nakayamaAut = antipodeSqAlgEquiv k bijective_antipode_of_finiteDimensional *`
   `convLeftActAlgEquiv (algHomCompAntipode (modularChar k H))`,
   with power and inner-automorphism characterizations.
4. **Modular element and Radford's $S^4$ theorem (`HopfAlgebra.modularElem`,
   `HopfAlgebra.modularElemUnit`, `HopfAlgebra.antipode_pow_four_eq`)**: the group-like element
   `modularElem k H : H` representing `modularChar k (TauCeti.ConvolutionDual k H)` gives
   `(toConv φ) * toConv ψ = ψ (modularElem k H) • toConv φ` for left cointegrals `φ`, unit
   `modularElemUnit k H : Hˣ`,
   `S⁴(h) = a⁻¹ * convLeftActAlgEquiv α (convRightActAlgEquiv (α ∘ S) h) * a`,
   and in the unimodular case
   `(antipodeSqAlgEquiv ...)^2 = Algebra.conjAlgAut k H (modularElemUnit k H)⁻¹`
   and `orderOf (QuotientGroup.mk (antipodeSqAlgEquiv ...) : TauCeti.OuterAlgAut k H) ∣ 2`.
5. **Concrete witnesses**: on `HopfAlgebra.SweedlerFour ℚ` and
   `MonoidAlgebra ℚ (Multiplicative (ZMod 2))`.

## Main declarations

- `HopfAlgebra.antipodeSqAlgHom`, `HopfAlgebra.antipodeSqAlgEquiv`,
  `HopfAlgebra.antipodeSqBialgEquiv`, `HopfAlgebra.antipodeSqAlgEquivOfFinite`.
- `HopfAlgebra.algHomConvMul`, `HopfAlgebra.algHomConvPow`, `HopfAlgebra.convLeftActAlgHom`,
  `HopfAlgebra.convRightActAlgHom`, `HopfAlgebra.convLeftActAlgEquiv`,
  `HopfAlgebra.convRightActAlgEquiv`, `HopfAlgebra.convLeftActMonoidHom`.
- `HopfAlgebra.apply_antipode_eq_of_mem_rightIntegral`,
  `HopfAlgebra.nakayamaAut_isLeftInvariantIntegral`,
  `HopfAlgebra.nakayamaAut_isLeftInvariantIntegral_pow`,
  `HopfAlgebra.nakayamaAut_isLeftInvariantIntegral_pow_mem_innerAlgAut_iff`,
  `HopfAlgebra.exists_isSymmetricFrobeniusFunctional_iff_inner_and_isUnimodular`.
- `HopfAlgebra.modularElem`, `HopfAlgebra.toConv_isLeftInvariantIntegral_mul`,
  `HopfAlgebra.isGroupLikeElem_modularElem`, `HopfAlgebra.modularElemUnit`,
  `HopfAlgebra.antipodeSqAlgEquiv_sq`, `HopfAlgebra.antipode_pow_four_eq`,
  `HopfAlgebra.antipodeSqAlgEquiv_sq_of_isUnimodular`,
  `HopfAlgebra.orderOf_outerAlgAut_antipodeSq_dvd_two`.
- `HopfAlgebra.SweedlerFour.radford_witness_rat`,
  `HopfAlgebra.monoidAlgebra_zmod2_radford_witness_rat`.

## Formalization notes

None.
-/

@[expose] public section

open scoped TensorProduct Coalgebra
open WithConv TauCeti.HopfAlgebra

namespace HopfAlgebra

/-! ### 1. The antipode square automorphism -/

section AntipodeSq
variable {k H : Type*} [CommSemiring k] [Semiring H] [HopfAlgebra k H]
variable (k H) in /-- The square `S ∘ S` of the antipode as `H →ₐ[k] H`. -/
def antipodeSqAlgHom : H →ₐ[k] H :=
  AlgHom.ofLinearMap ((antipode k).comp (antipode k))
    (by simp) (fun a b ↦ by simp [antipode_mul_antidistrib])

/-- Pointwise evaluation of `HopfAlgebra.antipodeSqAlgHom k H`. -/
@[simp, grind =] theorem antipodeSqAlgHom_apply (a : H) :
    antipodeSqAlgHom k H a = antipode k (antipode k a) := rfl

/-- `HopfAlgebra.antipodeSqAlgHom k H` preserves `Coalgebra.comul`. -/
theorem comul_antipodeSqAlgHom (a : H) :
    Coalgebra.comul (R := k) (antipodeSqAlgHom k H a) =
      _root_.TensorProduct.map (antipodeSqAlgHom k H).toLinearMap
        (antipodeSqAlgHom k H).toLinearMap (Coalgebra.comul (R := k) a) := by
  simp only [antipodeSqAlgHom_apply, antipode_comul_antidistrib_apply]
  generalize Coalgebra.comul (R := k) a = z
  induction z using TensorProduct.inductionOn with
  | add u v hu hv => simp only [map_add, hu, hv]
  | tmul x y => simp

variable (k) in /-- When `antipode k` is bijective, `S²` is a `k`-algebra automorphism `H ≃ₐ[k] H`.
-/
noncomputable def antipodeSqAlgEquiv (hS : Function.Bijective (antipode k : H → H)) : H ≃ₐ[k] H :=
  AlgEquiv.ofAlgHom (antipodeSqAlgHom k H)
    (AlgHom.ofLinearMap ((inverseAntipode hS).comp (inverseAntipode hS))
      (by simp) (fun a b ↦ by simp [inverseAntipode_mul]))
    (AlgHom.ext fun a ↦ by simp) (AlgHom.ext fun a ↦ by simp)

variable (k) in /-- Underlying `k`-algebra endomorphism of `HopfAlgebra.antipodeSqAlgEquiv`. -/
theorem antipodeSqAlgEquiv_def (hS : Function.Bijective (antipode k : H → H)) :
    (antipodeSqAlgEquiv k hS).toAlgHom = antipodeSqAlgHom k H := rfl

/-- Pointwise evaluation of `HopfAlgebra.antipodeSqAlgEquiv k hS` at `a : H` is `S (S a)`. -/
@[simp, grind =] theorem antipodeSqAlgEquiv_apply (hS : Function.Bijective (antipode k : H → H))
    (a : H) : antipodeSqAlgEquiv k hS a = antipode k (antipode k a) := rfl

/-- Pointwise evaluation of `(HopfAlgebra.antipodeSqAlgEquiv k hS).symm` at `a : H`. -/
@[simp, grind =] theorem antipodeSqAlgEquiv_symm_apply
    (hS : Function.Bijective (antipode k : H → H)) (a : H) :
    (antipodeSqAlgEquiv k hS).symm a = inverseAntipode hS (inverseAntipode hS a) := rfl

/-- `(HopfAlgebra.antipodeSqAlgEquiv k hS) ^ 2` evaluates to `S⁴`. -/
@[simp, grind =] theorem antipodeSqAlgEquiv_sq_apply
    (hS : Function.Bijective (antipode k : H → H)) (a : H) :
    ((antipodeSqAlgEquiv k hS) ^ 2) a = antipode k (antipode k (antipode k (antipode k a))) := by
  rw [sq, AlgEquiv.mul_apply, antipodeSqAlgEquiv_apply, antipodeSqAlgEquiv_apply]

/-- `HopfAlgebra.antipodeSqAlgEquiv k hS` preserves `Coalgebra.counit`. -/
@[grind =] theorem counit_antipodeSqAlgEquiv (hS : Function.Bijective (antipode k : H → H))
    (a : H) :
    Coalgebra.counit (R := k) (antipodeSqAlgEquiv k hS a) = Coalgebra.counit (R := k) a := by
  simp

/-- `(HopfAlgebra.antipodeSqAlgEquiv k hS).symm` preserves `Coalgebra.counit`. -/
@[grind =] theorem counit_antipodeSqAlgEquiv_symm
    (hS : Function.Bijective (antipode k : H → H)) (a : H) :
    Coalgebra.counit (R := k) ((antipodeSqAlgEquiv k hS).symm a) =
      Coalgebra.counit (R := k) a := by
  conv_rhs => rw [← (antipodeSqAlgEquiv k hS).apply_symm_apply a]
  rw [counit_antipodeSqAlgEquiv]

/-- Precomposing `Bialgebra.counitAlgHom k H` with `antipodeSqAlgEquiv k hS` leaves it fixed. -/
@[simp, grind =] theorem counitAlgHom_comp_antipodeSqAlgEquiv
    (hS : Function.Bijective (antipode k : H → H)) :
    (Bialgebra.counitAlgHom k H).comp (antipodeSqAlgEquiv k hS).toAlgHom =
      Bialgebra.counitAlgHom k H :=
  AlgHom.ext fun a ↦ counit_antipodeSqAlgEquiv hS a

/-- `HopfAlgebra.antipodeSqAlgEquiv k hS` preserves `Coalgebra.comul`. -/
theorem comul_antipodeSqAlgEquiv (hS : Function.Bijective (antipode k : H → H)) (a : H) :
    Coalgebra.comul (R := k) (antipodeSqAlgEquiv k hS a) =
      _root_.TensorProduct.map (antipodeSqAlgEquiv k hS).toLinearMap
        (antipodeSqAlgEquiv k hS).toLinearMap (Coalgebra.comul (R := k) a) :=
  comul_antipodeSqAlgHom a

variable (k) in /-- When `antipode k` is bijective, `S²` is a `k`-bialgebra automorphism
`H ≃ₐc[k] H`. -/
noncomputable def antipodeSqBialgEquiv (hS : Function.Bijective (antipode k : H → H)) :
    H ≃ₐc[k] H :=
  BialgEquiv.ofAlgEquiv (antipodeSqAlgEquiv k hS) (counitAlgHom_comp_antipodeSqAlgEquiv hS)
    (AlgHom.ext fun a ↦ by
      simp only [AlgHom.comp_apply, Bialgebra.comulAlgHom_apply, AlgEquiv.coe_toAlgHom]
      exact (comul_antipodeSqAlgEquiv hS a).symm)

/-- Pointwise evaluation of `HopfAlgebra.antipodeSqBialgEquiv k hS` at `a : H` is `S (S a)`. -/
@[simp, grind =] theorem antipodeSqBialgEquiv_apply (hS : Function.Bijective (antipode k : H → H))
    (a : H) : antipodeSqBialgEquiv k hS a = antipode k (antipode k a) := rfl

/-- Pointwise evaluation of `(HopfAlgebra.antipodeSqBialgEquiv k hS).symm` at `a : H`. -/
@[simp, grind =] theorem antipodeSqBialgEquiv_symm_apply
    (hS : Function.Bijective (antipode k : H → H)) (a : H) :
    (antipodeSqBialgEquiv k hS).symm a = inverseAntipode hS (inverseAntipode hS a) := rfl

/-- `(HopfAlgebra.antipodeSqAlgEquiv k hS).symm` preserves `Coalgebra.comul`. -/
theorem comul_antipodeSqAlgEquiv_symm (hS : Function.Bijective (antipode k : H → H)) (a : H) :
    Coalgebra.comul (R := k) ((antipodeSqAlgEquiv k hS).symm a) =
      _root_.TensorProduct.map (antipodeSqAlgEquiv k hS).symm.toLinearMap
        (antipodeSqAlgEquiv k hS).symm.toLinearMap (Coalgebra.comul (R := k) a) :=
  (CoalgHomClass.map_comp_comul_apply (antipodeSqBialgEquiv k hS).symm a).symm
end AntipodeSq

section FiniteAntipodeSq
variable (k H : Type*) [Field k] [Ring H] [HopfAlgebra k H] [FiniteDimensional k H]
/-- Specialization of `HopfAlgebra.antipodeSqAlgEquiv` to finite-dimensional `k`-Hopf algebras. -/
noncomputable def antipodeSqAlgEquivOfFinite : H ≃ₐ[k] H :=
  antipodeSqAlgEquiv k bijective_antipode_of_finiteDimensional

/-- Definitional unfolding of `HopfAlgebra.antipodeSqAlgEquivOfFinite`. -/
theorem antipodeSqAlgEquivOfFinite_def :
    antipodeSqAlgEquivOfFinite k H =
      antipodeSqAlgEquiv k bijective_antipode_of_finiteDimensional := rfl

variable {k H} in
/-- Pointwise evaluation of `HopfAlgebra.antipodeSqAlgEquivOfFinite k H` is `S (S a)`. -/
@[simp, grind =] theorem antipodeSqAlgEquivOfFinite_apply (a : H) :
    antipodeSqAlgEquivOfFinite k H a = antipode k (antipode k a) := rfl
end FiniteAntipodeSq

/-! ### 2. Convolution multiplication of characters and left/right dressing automorphisms -/

section CharacterConvolution
variable {k H : Type*} [CommSemiring k] [Semiring H] [Bialgebra k H]
/-- Convolution product of two `k`-algebra characters `χ ψ : H →ₐ[k] k`. -/
noncomputable def algHomConvMul (χ ψ : H →ₐ[k] k) : H →ₐ[k] k := (toConv χ * toConv ψ).ofConv

/-- Definitional unfolding of `HopfAlgebra.algHomConvMul`. -/
theorem algHomConvMul_def (χ ψ : H →ₐ[k] k) :
    algHomConvMul χ ψ = (toConv χ * toConv ψ).ofConv := rfl

/-- Wrapping `HopfAlgebra.algHomConvMul χ ψ` in `WithConv` recovers `toConv χ * toConv ψ`. -/
@[simp, grind =] theorem toConv_algHomConvMul (χ ψ : H →ₐ[k] k) :
    toConv (algHomConvMul χ ψ) = toConv χ * toConv ψ := rfl

/-- Sweedler sum evaluation of `HopfAlgebra.algHomConvMul χ ψ`. -/
theorem algHomConvMul_apply_sum (χ ψ : H →ₐ[k] k) {h : H} {ι : Type*}
    (r : Coalgebra.Repr k h ι) :
    algHomConvMul χ ψ h = ∑ i ∈ r.index, χ (r.left i) * ψ (r.right i) := by
  change (toConv χ.toLinearMap * toConv ψ.toLinearMap).ofConv h = _; rw [r.convMul_apply]; rfl

/-- `Bialgebra.counitAlgHom k H` is a right identity for `HopfAlgebra.algHomConvMul`. -/
@[simp, grind =] theorem algHomConvMul_counitAlgHom (χ : H →ₐ[k] k) :
    algHomConvMul χ (Bialgebra.counitAlgHom k H) = χ :=
  WithConv.toConv_injective <| (toConv_algHomConvMul χ _).trans (mul_one _)

/-- `Bialgebra.counitAlgHom k H` is a left identity for `HopfAlgebra.algHomConvMul`. -/
@[simp, grind =] theorem counitAlgHom_algHomConvMul (χ : H →ₐ[k] k) :
    algHomConvMul (Bialgebra.counitAlgHom k H) χ = χ :=
  WithConv.toConv_injective <| (toConv_algHomConvMul _ χ).trans (one_mul _)

/-- The `n`-th convolution power of a `k`-algebra character `χ : H →ₐ[k] k`. -/
noncomputable def algHomConvPow (χ : H →ₐ[k] k) (n : ℕ) : H →ₐ[k] k := (toConv χ ^ n).ofConv

/-- Definitional unfolding of `HopfAlgebra.algHomConvPow`. -/
theorem algHomConvPow_def (χ : H →ₐ[k] k) (n : ℕ) :
    algHomConvPow χ n = (toConv χ ^ n).ofConv := rfl

/-- Wrapping `HopfAlgebra.algHomConvPow χ n` in `WithConv` recovers `toConv χ ^ n`. -/
@[simp, grind =] theorem toConv_algHomConvPow (χ : H →ₐ[k] k) (n : ℕ) :
    toConv (algHomConvPow χ n) = toConv χ ^ n := rfl

/-- Zeroth convolution power of any character is `Bialgebra.counitAlgHom k H`. -/
@[simp, grind =] theorem algHomConvPow_zero (χ : H →ₐ[k] k) :
    algHomConvPow χ 0 = Bialgebra.counitAlgHom k H := by
  ext h; change (1 : WithConv (H →ₐ[k] k)) h = Coalgebra.counit (R := k) h; simp

/-- First convolution power of any character is itself. -/
@[simp, grind =] theorem algHomConvPow_one (χ : H →ₐ[k] k) : algHomConvPow χ 1 = χ :=
  WithConv.toConv_injective (by simp)

/-- Successor recurrence for `HopfAlgebra.algHomConvPow`. -/
theorem algHomConvPow_succ (χ : H →ₐ[k] k) (n : ℕ) :
    algHomConvPow χ (n + 1) = algHomConvMul (algHomConvPow χ n) χ :=
  WithConv.toConv_injective (by simp [pow_succ])

/-- Left-step successor recurrence for `HopfAlgebra.algHomConvPow`. -/
theorem algHomConvPow_succ' (χ : H →ₐ[k] k) (n : ℕ) :
    algHomConvPow χ (n + 1) = algHomConvMul χ (algHomConvPow χ n) :=
  WithConv.toConv_injective (by simp [pow_succ'])

/-- `algHomConvPow χ n = Bialgebra.counitAlgHom k H` iff `(toConv χ) ^ n = 1`. -/
theorem algHomConvPow_eq_counitAlgHom_iff (χ : H →ₐ[k] k) (n : ℕ) :
    algHomConvPow χ n = Bialgebra.counitAlgHom k H ↔ (toConv χ : WithConv (H →ₐ[k] k)) ^ n = 1 := by
  rw [← algHomConvPow_zero χ, ← WithConv.toConv_injective.eq_iff, toConv_algHomConvPow,
    toConv_algHomConvPow, pow_zero]
end CharacterConvolution

section CharacterHopf
variable {k H : Type*} [CommSemiring k] [Semiring H] [HopfAlgebra k H]
/-- Precomposing `Bialgebra.counitAlgHom k H` with `antipode k` leaves it unchanged. -/
@[simp, grind =] theorem algHomCompAntipode_counitAlgHom :
    algHomCompAntipode (Bialgebra.counitAlgHom k H) = Bialgebra.counitAlgHom k H := by ext h; simp

/-- Precomposing `algHomCompAntipode χ` with `antipode k` recovers `χ`. -/
@[simp, grind =] theorem algHomCompAntipode_algHomCompAntipode (χ : H →ₐ[k] k) :
    algHomCompAntipode (algHomCompAntipode χ) = χ := by ext h; simp

/-- Right convolution inverse identity for `algHomConvMul`: `χ * (χ ∘ S) = ε`. -/
@[simp, grind =] theorem algHomConvMul_algHomCompAntipode (χ : H →ₐ[k] k) :
    algHomConvMul χ (algHomCompAntipode χ) = Bialgebra.counitAlgHom k H := by
  ext h; rw [algHomConvMul_apply_sum χ (algHomCompAntipode χ) (ℛ k h)]
  calc ∑ i ∈ (ℛ k h).index, χ ((ℛ k h).left i) * χ (antipode k ((ℛ k h).right i))
      = χ (∑ i ∈ (ℛ k h).index, (ℛ k h).left i * antipode k ((ℛ k h).right i)) := by
          simp [map_sum]
    _ = Coalgebra.counit (R := k) h := by rw [sum_mul_antipode_eq_algebraMap_counit (ℛ k h)]; simp

/-- Left convolution inverse identity for `algHomConvMul`: `(χ ∘ S) * χ = ε`. -/
@[simp, grind =] theorem algHomCompAntipode_algHomConvMul (χ : H →ₐ[k] k) :
    algHomConvMul (algHomCompAntipode χ) χ = Bialgebra.counitAlgHom k H := by
  ext h; rw [algHomConvMul_apply_sum (algHomCompAntipode χ) χ (ℛ k h)]
  calc ∑ i ∈ (ℛ k h).index, χ (antipode k ((ℛ k h).left i)) * χ ((ℛ k h).right i)
      = χ (∑ i ∈ (ℛ k h).index, antipode k ((ℛ k h).left i) * (ℛ k h).right i) := by
          simp [map_sum]
    _ = Coalgebra.counit (R := k) h := by rw [sum_antipode_mul_eq_algebraMap_counit (ℛ k h)]; simp

/-- `algHomCompAntipode` reverses `algHomConvMul`: `(χ * ψ) ∘ S = (ψ ∘ S) * (χ ∘ S)`. -/
theorem algHomCompAntipode_algHomConvMul_eq (χ ψ : H →ₐ[k] k) :
    algHomCompAntipode (algHomConvMul χ ψ) =
      algHomConvMul (algHomCompAntipode ψ) (algHomCompAntipode χ) := by
  classical
  ext h
  let r := ℛ k h
  rw [algHomCompAntipode_apply, algHomConvMul_apply_sum (algHomCompAntipode ψ) _ r]
  have h1 : (algHomConvMul χ ψ) (antipode k h) =
      TensorProduct.lid k k (_root_.TensorProduct.map χ.toLinearMap ψ.toLinearMap
        (Coalgebra.comul (antipode k h))) := by
    change (toConv χ.toLinearMap * toConv ψ.toLinearMap).ofConv (antipode k h) = _
    rw [LinearMap.convMul_apply]
    induction Coalgebra.comul (R := k) (antipode k h) using TensorProduct.inductionOn with
    | add u v hu hv => simp only [map_add, hu, hv]
    | tmul a b => simp
  rw [h1, antipode_comul_antidistrib_apply, ← r.eq, map_sum, map_sum, map_sum, map_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by simp [mul_comm]

/-- `algHomConvPow (algHomCompAntipode χ) n = algHomCompAntipode (algHomConvPow χ n)`. -/
theorem algHomConvPow_algHomCompAntipode (χ : H →ₐ[k] k) (n : ℕ) :
    algHomConvPow (algHomCompAntipode χ) n = algHomCompAntipode (algHomConvPow χ n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [algHomConvPow_succ, ih, algHomConvPow_succ', algHomCompAntipode_algHomConvMul_eq]

/-- `(toConv (algHomCompAntipode χ)) ^ n = 1` iff `(toConv χ) ^ n = 1`. -/
theorem convPow_algHomCompAntipode_eq_one_iff (χ : H →ₐ[k] k) (n : ℕ) :
    (toConv (algHomCompAntipode χ) : WithConv (H →ₐ[k] k)) ^ n = 1 ↔
      (toConv χ : WithConv (H →ₐ[k] k)) ^ n = 1 := by
  simp_rw [← algHomConvPow_eq_counitAlgHom_iff, algHomConvPow_algHomCompAntipode]
  exact ⟨fun h ↦ by simpa using congrArg algHomCompAntipode h,
    fun h ↦ by rw [h, algHomCompAntipode_counitAlgHom]⟩
end CharacterHopf

section DressingAutomorphisms
variable {k H : Type*} [CommSemiring k] [Semiring H]
private lemma sum_coassoc_trilinear [Module k H] [Coalgebra k H]
    (F : H →ₗ[k] H →ₗ[k] H →ₗ[k] H) {h : H} {ι : Type*} (r : Coalgebra.Repr k h ι) :
    ∑ i ∈ r.index, ∑ j ∈ (ℛ k (r.left i)).index,
        F ((ℛ k (r.left i)).left j) ((ℛ k (r.left i)).right j) (r.right i) =
      ∑ i ∈ r.index, ∑ j ∈ (ℛ k (r.right i)).index,
        F (r.left i) ((ℛ k (r.right i)).left j) ((ℛ k (r.right i)).right j) := by
  let T₁ : H →ₗ[k] H ⊗[k] H →ₗ[k] H :=
    { toFun := fun a ↦ TensorProduct.lift (F a)
      map_add' := fun _ _ ↦ TensorProduct.ext' fun _ _ ↦ by simp
      map_smul' := fun _ _ ↦ TensorProduct.ext' fun _ _ ↦ by simp }
  let T : H ⊗[k] (H ⊗[k] H) →ₗ[k] H := TensorProduct.lift T₁
  simpa [T, T₁, map_sum] using
    congrArg T (Coalgebra.sum_tmul_tmul_eq r (fun i ↦ ℛ k (r.left i)) (fun i ↦ ℛ k (r.right i)))

variable [HopfAlgebra k H]
/-- Left convolution dressing endomorphism `h ↦ ∑ χ(h₂) • h₁` induced by `χ : H →ₐ[k] k`. -/
noncomputable def convLeftActAlgHom (χ : H →ₐ[k] k) : H →ₐ[k] H :=
  ((Algebra.TensorProduct.rid k k H).toAlgHom.comp
    (Algebra.TensorProduct.map (AlgHom.id k H) χ)).comp (Bialgebra.comulAlgHom k H)

/-- Right convolution dressing endomorphism `h ↦ ∑ χ(h₁) • h₂` induced by `χ : H →ₐ[k] k`. -/
noncomputable def convRightActAlgHom (χ : H →ₐ[k] k) : H →ₐ[k] H :=
  ((Algebra.TensorProduct.lid k H).toAlgHom.comp
    (Algebra.TensorProduct.map χ (AlgHom.id k H))).comp (Bialgebra.comulAlgHom k H)

private lemma convLeftActAlgHom_apply (χ : H →ₐ[k] k) (h : H) :
    convLeftActAlgHom χ h =
      TensorProduct.rid k H (χ.toLinearMap.lTensor H (Coalgebra.comul h)) := by
  change (Algebra.TensorProduct.rid k k H)
    (Algebra.TensorProduct.map (AlgHom.id k H) χ (Coalgebra.comul h)) = _
  induction Coalgebra.comul (R := k) h using TensorProduct.inductionOn with
  | add u v hu hv => simp only [map_add, hu, hv]
  | tmul a b => rfl

private lemma convRightActAlgHom_apply (χ : H →ₐ[k] k) (h : H) :
    convRightActAlgHom χ h =
      TensorProduct.lid k H (χ.toLinearMap.rTensor H (Coalgebra.comul h)) := by
  change (Algebra.TensorProduct.lid k H)
    (Algebra.TensorProduct.map χ (AlgHom.id k H) (Coalgebra.comul h)) = _
  induction Coalgebra.comul (R := k) h using TensorProduct.inductionOn with
  | add u v hu hv => simp only [map_add, hu, hv]
  | tmul a b => rfl

private lemma convLeftActAlgHom_apply_sum (χ : H →ₐ[k] k) {h : H} {ι : Type*}
    (r : Coalgebra.Repr k h ι) :
    convLeftActAlgHom χ h = ∑ i ∈ r.index, χ (r.right i) • r.left i := by
  rw [convLeftActAlgHom_apply, ← r.eq]; simp

private lemma convRightActAlgHom_apply_sum (χ : H →ₐ[k] k) {h : H} {ι : Type*}
    (r : Coalgebra.Repr k h ι) :
    convRightActAlgHom χ h = ∑ i ∈ r.index, χ (r.left i) • r.right i := by
  rw [convRightActAlgHom_apply, ← r.eq]; simp

private lemma convLeftActAlgHom_comp (χ ψ : H →ₐ[k] k) :
    (convLeftActAlgHom χ).comp (convLeftActAlgHom ψ) = convLeftActAlgHom (algHomConvMul χ ψ) := by
  classical
  ext h
  let F : H →ₗ[k] H →ₗ[k] H →ₗ[k] H := LinearMap.mk₂ k
    (fun a b ↦ { toFun := fun c ↦ (χ b * ψ c) • a
                 map_add' := fun _ _ ↦ by simp [mul_add, add_smul]
                 map_smul' := fun r _ ↦ by simp [smul_smul]; congr 1; ring })
    (fun _ _ _ ↦ by ext; simp [smul_add])
    (fun r _ _ ↦ by ext; simp [smul_smul]; congr 1; ring)
    (fun _ _ _ ↦ by ext; simp [add_mul, add_smul])
    (fun r _ _ ↦ by ext; simp [smul_smul]; congr 1; ring)
  have hco := sum_coassoc_trilinear F (ℛ k h)
  simp only [F, LinearMap.mk₂_apply, LinearMap.coe_mk, AddHom.coe_mk] at hco
  calc convLeftActAlgHom χ (convLeftActAlgHom ψ h)
      = ∑ i ∈ (ℛ k h).index, ψ ((ℛ k h).right i) • convLeftActAlgHom χ ((ℛ k h).left i) := by
          rw [convLeftActAlgHom_apply_sum ψ (ℛ k h), map_sum]; simp_rw [map_smul]
    _ = ∑ i ∈ (ℛ k h).index, ∑ j ∈ (ℛ k ((ℛ k h).left i)).index,
          (χ ((ℛ k ((ℛ k h).left i)).right j) * ψ ((ℛ k h).right i)) •
            (ℛ k ((ℛ k h).left i)).left j :=
          Finset.sum_congr rfl fun i _ ↦ by
            rw [convLeftActAlgHom_apply_sum χ _, Finset.smul_sum]
            exact Finset.sum_congr rfl fun j _ ↦ by rw [smul_smul, mul_comm]
    _ = ∑ i ∈ (ℛ k h).index, (algHomConvMul χ ψ ((ℛ k h).right i)) • (ℛ k h).left i := by
          rw [hco]; exact Finset.sum_congr rfl fun i _ ↦ by
            rw [algHomConvMul_apply_sum χ ψ _, Finset.sum_smul]
    _ = convLeftActAlgHom (algHomConvMul χ ψ) h := (convLeftActAlgHom_apply_sum _ (ℛ k h)).symm

private lemma convRightActAlgHom_comp (χ ψ : H →ₐ[k] k) :
    (convRightActAlgHom χ).comp (convRightActAlgHom ψ) =
      convRightActAlgHom (algHomConvMul ψ χ) := by
  classical
  ext h
  let G : H →ₗ[k] H →ₗ[k] H →ₗ[k] H := LinearMap.mk₂ k
    (fun a b ↦ (ψ a * χ b) • LinearMap.id)
    (fun _ _ _ ↦ by ext; simp [add_mul, add_smul])
    (fun r _ _ ↦ by ext; simp [smul_smul]; congr 1; ring)
    (fun _ _ _ ↦ by ext; simp [mul_add, add_smul])
    (fun r _ _ ↦ by ext; simp [smul_smul]; congr 1; ring)
  have hco := sum_coassoc_trilinear G (ℛ k h)
  simp only [G, LinearMap.mk₂_apply, LinearMap.smul_apply, LinearMap.id_apply] at hco
  calc convRightActAlgHom χ (convRightActAlgHom ψ h)
      = ∑ i ∈ (ℛ k h).index, ψ ((ℛ k h).left i) • convRightActAlgHom χ ((ℛ k h).right i) := by
          rw [convRightActAlgHom_apply_sum ψ (ℛ k h), map_sum]; simp_rw [map_smul]
    _ = ∑ i ∈ (ℛ k h).index, ∑ j ∈ (ℛ k ((ℛ k h).right i)).index,
          (ψ ((ℛ k h).left i) * χ ((ℛ k ((ℛ k h).right i)).left j)) •
            (ℛ k ((ℛ k h).right i)).right j :=
          Finset.sum_congr rfl fun i _ ↦ by
            rw [convRightActAlgHom_apply_sum χ _, Finset.smul_sum]
            exact Finset.sum_congr rfl fun j _ ↦ by rw [smul_smul]
    _ = ∑ i ∈ (ℛ k h).index, (algHomConvMul ψ χ ((ℛ k h).left i)) • (ℛ k h).right i := by
          rw [← hco]; exact Finset.sum_congr rfl fun i _ ↦ by
            rw [algHomConvMul_apply_sum ψ χ _, Finset.sum_smul]
    _ = convRightActAlgHom (algHomConvMul ψ χ) h := (convRightActAlgHom_apply_sum _ (ℛ k h)).symm

private lemma convLeftActAlgHom_counitAlgHom :
    convLeftActAlgHom (Bialgebra.counitAlgHom k H) = AlgHom.id k H := by
  ext h; rw [convLeftActAlgHom_apply, Bialgebra.toLinearMap_counitAlgHom,
    Coalgebra.lTensor_counit_comul, TensorProduct.rid_tmul, one_smul]; rfl

private lemma convRightActAlgHom_counitAlgHom :
    convRightActAlgHom (Bialgebra.counitAlgHom k H) = AlgHom.id k H := by
  ext h; rw [convRightActAlgHom_apply, Bialgebra.toLinearMap_counitAlgHom,
    Coalgebra.rTensor_counit_comul, TensorProduct.lid_tmul, one_smul]; rfl

/-- Left convolution dressing automorphism `H ≃ₐ[k] H` sending `h ↦ ∑ χ(h₂) • h₁`, with inverse
`convLeftActAlgEquiv (algHomCompAntipode χ)`. -/
noncomputable def convLeftActAlgEquiv (χ : H →ₐ[k] k) : H ≃ₐ[k] H :=
  AlgEquiv.ofAlgHom (convLeftActAlgHom χ) (convLeftActAlgHom (algHomCompAntipode χ))
    (by rw [convLeftActAlgHom_comp, algHomConvMul_algHomCompAntipode,
      convLeftActAlgHom_counitAlgHom])
    (by rw [convLeftActAlgHom_comp, algHomCompAntipode_algHomConvMul,
      convLeftActAlgHom_counitAlgHom])

/-- Right convolution dressing automorphism `H ≃ₐ[k] H` sending `h ↦ ∑ χ(h₁) • h₂`, with inverse
`convRightActAlgEquiv (algHomCompAntipode χ)`. -/
noncomputable def convRightActAlgEquiv (χ : H →ₐ[k] k) : H ≃ₐ[k] H :=
  AlgEquiv.ofAlgHom (convRightActAlgHom χ) (convRightActAlgHom (algHomCompAntipode χ))
    (by rw [convRightActAlgHom_comp, algHomCompAntipode_algHomConvMul,
      convRightActAlgHom_counitAlgHom])
    (by rw [convRightActAlgHom_comp, algHomConvMul_algHomCompAntipode,
      convRightActAlgHom_counitAlgHom])

/-- Evaluation of `HopfAlgebra.convLeftActAlgEquiv χ` via `TensorProduct.rid` and `lTensor`. -/
@[simp, grind =] theorem convLeftActAlgEquiv_apply (χ : H →ₐ[k] k) (h : H) :
    convLeftActAlgEquiv χ h =
      TensorProduct.rid k H (χ.toLinearMap.lTensor H (Coalgebra.comul h)) :=
  convLeftActAlgHom_apply χ h

/-- Evaluation of `HopfAlgebra.convRightActAlgEquiv χ` via `TensorProduct.lid` and `rTensor`. -/
@[simp, grind =] theorem convRightActAlgEquiv_apply (χ : H →ₐ[k] k) (h : H) :
    convRightActAlgEquiv χ h =
      TensorProduct.lid k H (χ.toLinearMap.rTensor H (Coalgebra.comul h)) :=
  convRightActAlgHom_apply χ h

/-- Sweedler sum evaluation of `HopfAlgebra.convLeftActAlgEquiv χ` along `Coalgebra.Repr`. -/
theorem convLeftActAlgEquiv_apply_sum (χ : H →ₐ[k] k) {h : H} {ι : Type*}
    (r : Coalgebra.Repr k h ι) :
    convLeftActAlgEquiv χ h = ∑ i ∈ r.index, χ (r.right i) • r.left i :=
  convLeftActAlgHom_apply_sum χ r

/-- Sweedler sum evaluation of `HopfAlgebra.convRightActAlgEquiv χ` along `Coalgebra.Repr`. -/
theorem convRightActAlgEquiv_apply_sum (χ : H →ₐ[k] k) {h : H} {ι : Type*}
    (r : Coalgebra.Repr k h ι) :
    convRightActAlgEquiv χ h = ∑ i ∈ r.index, χ (r.left i) • r.right i :=
  convRightActAlgHom_apply_sum χ r

/-- Inverse of `HopfAlgebra.convLeftActAlgEquiv χ`. -/
@[simp, grind =] theorem convLeftActAlgEquiv_symm (χ : H →ₐ[k] k) :
    (convLeftActAlgEquiv χ).symm = convLeftActAlgEquiv (algHomCompAntipode χ) := by ext h; rfl

/-- Inverse of `HopfAlgebra.convRightActAlgEquiv χ`. -/
@[simp, grind =] theorem convRightActAlgEquiv_symm (χ : H →ₐ[k] k) :
    (convRightActAlgEquiv χ).symm = convRightActAlgEquiv (algHomCompAntipode χ) := by ext h; rfl

/-- `convLeftActAlgEquiv (Bialgebra.counitAlgHom k H)` is `1 : H ≃ₐ[k] H`. -/
@[simp, grind =] theorem convLeftActAlgEquiv_counitAlgHom :
    convLeftActAlgEquiv (Bialgebra.counitAlgHom k H) = 1 :=
  AlgEquiv.ext fun h ↦ AlgHom.congr_fun convLeftActAlgHom_counitAlgHom h

/-- `convRightActAlgEquiv (Bialgebra.counitAlgHom k H)` is `1 : H ≃ₐ[k] H`. -/
@[simp, grind =] theorem convRightActAlgEquiv_counitAlgHom :
    convRightActAlgEquiv (Bialgebra.counitAlgHom k H) = 1 :=
  AlgEquiv.ext fun h ↦ AlgHom.congr_fun convRightActAlgHom_counitAlgHom h

/-- `convLeftActAlgEquiv` respects convolution multiplication `algHomConvMul`. -/
@[simp] theorem convLeftActAlgEquiv_mul (χ ψ : H →ₐ[k] k) :
    convLeftActAlgEquiv χ * convLeftActAlgEquiv ψ = convLeftActAlgEquiv (algHomConvMul χ ψ) :=
  AlgEquiv.ext fun h ↦ AlgHom.congr_fun (convLeftActAlgHom_comp χ ψ) h

/-- `convRightActAlgEquiv` reverses convolution multiplication `algHomConvMul`. -/
@[simp] theorem convRightActAlgEquiv_mul (χ ψ : H →ₐ[k] k) :
    convRightActAlgEquiv χ * convRightActAlgEquiv ψ = convRightActAlgEquiv (algHomConvMul ψ χ) :=
  AlgEquiv.ext fun h ↦ AlgHom.congr_fun (convRightActAlgHom_comp χ ψ) h

/-- Powers of `convLeftActAlgEquiv χ` equal `convLeftActAlgEquiv (algHomConvPow χ n)`. -/
@[simp] theorem convLeftActAlgEquiv_pow (χ : H →ₐ[k] k) (n : ℕ) :
    convLeftActAlgEquiv χ ^ n = convLeftActAlgEquiv (algHomConvPow χ n) := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, ih, convLeftActAlgEquiv_mul, algHomConvPow_succ]

/-- Powers of `convRightActAlgEquiv χ` equal `convRightActAlgEquiv (algHomConvPow χ n)`. -/
@[simp] theorem convRightActAlgEquiv_pow (χ : H →ₐ[k] k) (n : ℕ) :
    convRightActAlgEquiv χ ^ n = convRightActAlgEquiv (algHomConvPow χ n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, ih, convRightActAlgEquiv_mul, ← algHomConvPow_succ', algHomConvPow_succ]

/-- `convLeftActAlgEquiv` as a monoid homomorphism `WithConv (H →ₐ[k] k) →* (H ≃ₐ[k] H)`. -/
noncomputable def convLeftActMonoidHom : WithConv (H →ₐ[k] k) →* (H ≃ₐ[k] H) where
  toFun χ := convLeftActAlgEquiv χ.ofConv
  map_one' := by
    rw [show (1 : WithConv (H →ₐ[k] k)).ofConv = Bialgebra.counitAlgHom k H from
      algHomConvPow_zero (Bialgebra.counitAlgHom k H), convLeftActAlgEquiv_counitAlgHom]
  map_mul' χ ψ := (convLeftActAlgEquiv_mul χ.ofConv ψ.ofConv).symm

/-- Definitional evaluation of `HopfAlgebra.convLeftActMonoidHom`. -/
theorem convLeftActMonoidHom_def (χ : WithConv (H →ₐ[k] k)) :
    convLeftActMonoidHom χ = convLeftActAlgEquiv χ.ofConv := rfl

/-- Evaluation of `HopfAlgebra.convLeftActMonoidHom` at `toConv χ`. -/
@[simp, grind =] theorem convLeftActMonoidHom_toConv (χ : H →ₐ[k] k) :
    convLeftActMonoidHom (toConv χ) = convLeftActAlgEquiv χ := rfl

/-- Applying `Coalgebra.counit` after `convLeftActAlgEquiv χ` recovers `χ`. -/
@[grind =] theorem counit_convLeftActAlgEquiv (χ : H →ₐ[k] k) (h : H) :
    Coalgebra.counit (R := k) (convLeftActAlgEquiv χ h) = χ h := by
  rw [convLeftActAlgEquiv_apply_sum χ (ℛ k h), map_sum]
  calc ∑ i ∈ (ℛ k h).index, Coalgebra.counit (R := k) (χ ((ℛ k h).right i) • (ℛ k h).left i)
      = χ (∑ i ∈ (ℛ k h).index, Coalgebra.counit (R := k) ((ℛ k h).left i) •
          (ℛ k h).right i) := by simp [map_sum, Algebra.smul_def, mul_comm]
    _ = χ h := by rw [Coalgebra.sum_counit_smul (ℛ k h)]

/-- Applying `Coalgebra.counit` after `convRightActAlgEquiv χ` recovers `χ`. -/
@[grind =] theorem counit_convRightActAlgEquiv (χ : H →ₐ[k] k) (h : H) :
    Coalgebra.counit (R := k) (convRightActAlgEquiv χ h) = χ h := by
  rw [convRightActAlgEquiv_apply_sum χ (ℛ k h), map_sum]
  calc ∑ i ∈ (ℛ k h).index, Coalgebra.counit (R := k) (χ ((ℛ k h).left i) • (ℛ k h).right i)
      = χ (∑ i ∈ (ℛ k h).index, Coalgebra.counit (R := k) ((ℛ k h).right i) •
          (ℛ k h).left i) := by simp [map_sum, Algebra.smul_def, mul_comm]
    _ = χ h := by rw [Coalgebra.sum_smul_counit (ℛ k h)]

/-- Injectivity of `convLeftActAlgEquiv` on characters `H →ₐ[k] k`. -/
@[simp, grind =] theorem convLeftActAlgEquiv_inj {χ ψ : H →ₐ[k] k} :
    convLeftActAlgEquiv χ = convLeftActAlgEquiv ψ ↔ χ = ψ :=
  ⟨fun h ↦ AlgHom.ext fun x ↦ by
    simpa only [counit_convLeftActAlgEquiv] using
      congrArg (Coalgebra.counit (R := k)) (AlgEquiv.congr_fun h x), fun h ↦ by rw [h]⟩

/-- Injectivity of `convRightActAlgEquiv` on characters `H →ₐ[k] k`. -/
@[simp, grind =] theorem convRightActAlgEquiv_inj {χ ψ : H →ₐ[k] k} :
    convRightActAlgEquiv χ = convRightActAlgEquiv ψ ↔ χ = ψ :=
  ⟨fun h ↦ AlgHom.ext fun x ↦ by
    simpa only [counit_convRightActAlgEquiv] using
      congrArg (Coalgebra.counit (R := k)) (AlgEquiv.congr_fun h x), fun h ↦ by rw [h]⟩

/-- `convLeftActAlgEquiv χ = 1` if and only if `χ = Bialgebra.counitAlgHom k H`. -/
@[simp, grind =] theorem convLeftActAlgEquiv_eq_one_iff (χ : H →ₐ[k] k) :
    convLeftActAlgEquiv χ = 1 ↔ χ = Bialgebra.counitAlgHom k H := by
  rw [← convLeftActAlgEquiv_counitAlgHom (k := k) (H := H), convLeftActAlgEquiv_inj]

/-- `convRightActAlgEquiv χ = 1` if and only if `χ = Bialgebra.counitAlgHom k H`. -/
@[simp, grind =] theorem convRightActAlgEquiv_eq_one_iff (χ : H →ₐ[k] k) :
    convRightActAlgEquiv χ = 1 ↔ χ = Bialgebra.counitAlgHom k H := by
  rw [← convRightActAlgEquiv_counitAlgHom (k := k) (H := H), convRightActAlgEquiv_inj]

/-- Left and right convolution dressing automorphisms commute pairwise. -/
theorem convLeftActAlgEquiv_comm_convRightActAlgEquiv (χ ψ : H →ₐ[k] k) :
    convLeftActAlgEquiv χ * convRightActAlgEquiv ψ =
      convRightActAlgEquiv ψ * convLeftActAlgEquiv χ := by
  classical
  ext h
  let G : H →ₗ[k] H →ₗ[k] H →ₗ[k] H := LinearMap.mk₂ k
    (fun a b ↦ { toFun := fun c ↦ (ψ a * χ c) • b
                 map_add' := fun _ _ ↦ by simp [mul_add, add_smul]
                 map_smul' := fun r _ ↦ by simp [smul_smul]; congr 1; ring })
    (fun _ _ _ ↦ by ext; simp [add_mul, add_smul])
    (fun r _ _ ↦ by ext; simp [smul_smul]; congr 1; ring)
    (fun _ _ _ ↦ by ext; simp [smul_add])
    (fun r _ _ ↦ by ext; simp [smul_smul]; congr 1; ring)
  have hco := sum_coassoc_trilinear G (ℛ k h)
  simp only [G, LinearMap.mk₂_apply, LinearMap.coe_mk, AddHom.coe_mk] at hco
  calc (convLeftActAlgEquiv χ * convRightActAlgEquiv ψ) h
      = ∑ i ∈ (ℛ k h).index, ψ ((ℛ k h).left i) • convLeftActAlgEquiv χ ((ℛ k h).right i) := by
          rw [AlgEquiv.mul_apply, convRightActAlgEquiv_apply_sum ψ (ℛ k h), map_sum]
          simp_rw [map_smul]
    _ = ∑ i ∈ (ℛ k h).index, ∑ j ∈ (ℛ k ((ℛ k h).right i)).index,
          (ψ ((ℛ k h).left i) * χ ((ℛ k ((ℛ k h).right i)).right j)) •
            (ℛ k ((ℛ k h).right i)).left j :=
          Finset.sum_congr rfl fun i _ ↦ by
            rw [convLeftActAlgEquiv_apply_sum χ _, Finset.smul_sum]
            exact Finset.sum_congr rfl fun j _ ↦ by rw [smul_smul]
    _ = ∑ i ∈ (ℛ k h).index, χ ((ℛ k h).right i) • convRightActAlgEquiv ψ ((ℛ k h).left i) := by
          rw [← hco]; exact Finset.sum_congr rfl fun i _ ↦ by
            rw [convRightActAlgEquiv_apply_sum ψ _, Finset.smul_sum]
            exact Finset.sum_congr rfl fun j _ ↦ by rw [smul_smul, mul_comm]
    _ = (convRightActAlgEquiv ψ * convLeftActAlgEquiv χ) h := by
          rw [AlgEquiv.mul_apply, convLeftActAlgEquiv_apply_sum χ (ℛ k h), map_sum]
          simp_rw [map_smul]

/-- `antipodeSqAlgEquiv` commutes with `convLeftActAlgEquiv χ`. -/
theorem antipodeSqAlgEquiv_comm_convLeftActAlgEquiv
    (hS : Function.Bijective (antipode k : H → H)) (χ : H →ₐ[k] k) :
    antipodeSqAlgEquiv k hS * convLeftActAlgEquiv χ =
      convLeftActAlgEquiv χ * antipodeSqAlgEquiv k hS := by
  ext h
  rw [AlgEquiv.mul_apply, AlgEquiv.mul_apply, convLeftActAlgEquiv_apply, convLeftActAlgEquiv_apply,
    comul_antipodeSqAlgEquiv hS h, antipodeSqAlgEquiv_apply]
  induction Coalgebra.comul (R := k) h using TensorProduct.inductionOn with
  | add u v hu hv => simp only [map_add, hu, hv]
  | tmul a b => simp [algHom_antipode_antipode]

/-- `antipodeSqAlgEquiv` commutes with `convRightActAlgEquiv χ`. -/
theorem antipodeSqAlgEquiv_comm_convRightActAlgEquiv
    (hS : Function.Bijective (antipode k : H → H)) (χ : H →ₐ[k] k) :
    antipodeSqAlgEquiv k hS * convRightActAlgEquiv χ =
      convRightActAlgEquiv χ * antipodeSqAlgEquiv k hS := by
  ext h
  rw [AlgEquiv.mul_apply, AlgEquiv.mul_apply, convRightActAlgEquiv_apply,
    convRightActAlgEquiv_apply, comul_antipodeSqAlgEquiv hS h, antipodeSqAlgEquiv_apply]
  induction Coalgebra.comul (R := k) h using TensorProduct.inductionOn with
  | add u v hu hv => simp only [map_add, hu, hv]
  | tmul a b => simp [algHom_antipode_antipode]

/-- Intertwining `S (convLeftActAlgEquiv χ h) = convRightActAlgEquiv (algHomCompAntipode χ) (S h)`.
-/
theorem antipode_convLeftActAlgEquiv (χ : H →ₐ[k] k) (h : H) :
    antipode k (convLeftActAlgEquiv χ h) =
      convRightActAlgEquiv (algHomCompAntipode χ) (antipode k h) := by
  rw [convLeftActAlgEquiv_apply, convRightActAlgEquiv_apply, antipode_comul_antidistrib_apply]
  induction Coalgebra.comul (R := k) h using TensorProduct.inductionOn with
  | add u v hu hv => simp only [map_add, hu, hv]
  | tmul a b => simp [algHom_antipode_antipode]

/-- Intertwining `S (convRightActAlgEquiv χ h) = convLeftActAlgEquiv (algHomCompAntipode χ) (S h)`.
-/
theorem antipode_convRightActAlgEquiv (χ : H →ₐ[k] k) (h : H) :
    antipode k (convRightActAlgEquiv χ h) =
      convLeftActAlgEquiv (algHomCompAntipode χ) (antipode k h) := by
  rw [convRightActAlgEquiv_apply, convLeftActAlgEquiv_apply, antipode_comul_antidistrib_apply]
  induction Coalgebra.comul (R := k) h using TensorProduct.inductionOn with
  | add u v hu hv => simp only [map_add, hu, hv]
  | tmul a b => simp [algHom_antipode_antipode]

/-- Conjugation by a group-like unit `u : Hˣ` commutes with `convLeftActAlgEquiv χ`. -/
theorem conjAlgAut_comm_convLeftActAlgEquiv {u : Hˣ} (hu : IsGroupLikeElem k (u : H))
    (χ : H →ₐ[k] k) :
    Algebra.conjAlgAut k H u * convLeftActAlgEquiv χ =
      convLeftActAlgEquiv χ * Algebra.conjAlgAut k H u := by
  ext h
  have huinv : IsGroupLikeElem k (↑u⁻¹ : H) := isGroupLikeElem_unitsInv.mpr hu
  simp only [AlgEquiv.mul_apply, Algebra.conjAlgAut_apply, convLeftActAlgEquiv_apply]
  rw [Bialgebra.comul_mul, Bialgebra.comul_mul, hu.comul_eq_tmul_self, huinv.comul_eq_tmul_self]
  induction Coalgebra.comul (R := k) h using TensorProduct.inductionOn with
  | add x y hx hy => simp only [add_mul, mul_add, map_add, hx, hy]
  | tmul a b =>
    simp only [Algebra.TensorProduct.tmul_mul_tmul, LinearMap.lTensor_tmul,
      AlgHom.toLinearMap_apply, TensorProduct.rid_tmul, map_mul]
    rw [show χ (u : H) * χ b * χ (↑u⁻¹ : H) = χ b from by
      rw [mul_right_comm, ← map_mul, Units.mul_inv, map_one, one_mul],
      Algebra.mul_smul_comm, Algebra.smul_mul_assoc]

/-- Conjugation by a group-like unit `u : Hˣ` commutes with `convRightActAlgEquiv χ`. -/
theorem conjAlgAut_comm_convRightActAlgEquiv {u : Hˣ} (hu : IsGroupLikeElem k (u : H))
    (χ : H →ₐ[k] k) :
    Algebra.conjAlgAut k H u * convRightActAlgEquiv χ =
      convRightActAlgEquiv χ * Algebra.conjAlgAut k H u := by
  ext h
  have huinv : IsGroupLikeElem k (↑u⁻¹ : H) := isGroupLikeElem_unitsInv.mpr hu
  simp only [AlgEquiv.mul_apply, Algebra.conjAlgAut_apply, convRightActAlgEquiv_apply]
  rw [Bialgebra.comul_mul, Bialgebra.comul_mul, hu.comul_eq_tmul_self, huinv.comul_eq_tmul_self]
  induction Coalgebra.comul (R := k) h using TensorProduct.inductionOn with
  | add x y hx hy => simp only [add_mul, mul_add, map_add, hx, hy]
  | tmul a b =>
    simp only [Algebra.TensorProduct.tmul_mul_tmul, LinearMap.rTensor_tmul,
      AlgHom.toLinearMap_apply, TensorProduct.lid_tmul, map_mul]
    rw [show χ (u : H) * χ a * χ (↑u⁻¹ : H) = χ a from by
      rw [mul_right_comm, ← map_mul, Units.mul_inv, map_one, one_mul],
      Algebra.mul_smul_comm, Algebra.smul_mul_assoc]
end DressingAutomorphisms

/-! ### 3. Radford's Nakayama automorphism formula -/

section NakayamaFormula
variable {k H : Type*} [Field k] [Ring H] [HopfAlgebra k H] [FiniteDimensional k H]

omit [FiniteDimensional k H] in
private lemma strong_invariance_left_right {φ : H →ₗ[k] k} (hφL : φ.IsLeftInvariantIntegral)
    {t : H} (ht : t ∈ TauCeti.leftIntegral k H) {u : H} (hu : u ∈ TauCeti.rightIntegral k H) :
    φ u • t = φ t • antipode k u := by
  classical
  have hsi := hφL.strong_invariance (ℛ k t) (ℛ k u)
  have hlhs : ∑ i ∈ (ℛ k t).index, φ (u * (ℛ k t).right i) • (ℛ k t).left i = φ u • t := by
    have hstep (i : _) : φ (u * (ℛ k t).right i) • (ℛ k t).left i =
        (φ u * Coalgebra.counit (R := k) ((ℛ k t).right i)) • (ℛ k t).left i := by
      rw [TauCeti.mem_rightIntegral_iff.mp hu, map_smul, smul_eq_mul, mul_comm]
    simp_rw [hstep, ← smul_smul, ← Finset.smul_sum, Coalgebra.sum_smul_counit (ℛ k t)]
  have hrhs : ∑ j ∈ (ℛ k u).index, φ ((ℛ k u).right j * t) • antipode k ((ℛ k u).left j) =
      φ t • antipode k u := by
    have hstep (j : _) : φ ((ℛ k u).right j * t) • antipode k ((ℛ k u).left j) =
        (φ t * Coalgebra.counit (R := k) ((ℛ k u).right j)) • antipode k ((ℛ k u).left j) := by
      rw [TauCeti.mem_leftIntegral_iff.mp ht, map_smul, smul_eq_mul, mul_comm]
    simp_rw [hstep, ← smul_smul, ← Finset.smul_sum, ← map_smul, ← map_sum,
      Coalgebra.sum_smul_counit (ℛ k u), map_smul]
  rw [hlhs, hrhs] at hsi; exact hsi

/-- Every left-invariant integral `φ : H →ₗ[k] k` on a finite-dimensional `k`-Hopf algebra
satisfies `φ (antipode k u) = φ u` for every `u ∈ TauCeti.rightIntegral k H`. -/
theorem apply_antipode_eq_of_mem_rightIntegral {φ : H →ₗ[k] k}
    (hφL : φ.IsLeftInvariantIntegral) {u : H} (hu : u ∈ TauCeti.rightIntegral k H) :
    φ (antipode k u) = φ u := by
  by_cases hφ0 : φ = 0
  · subst hφ0; simp
  · obtain ⟨t, ht1, -⟩ := (hφL.isFrobeniusFunctional hφ0).existsUnique_leftIntegral_apply_eq_one
    have heq := congrArg φ (strong_invariance_left_right hφL t.property hu)
    simpa only [map_smul, ht1, smul_eq_mul, one_mul, mul_one] using heq.symm

private noncomputable def antipodeRepr {x : H} {ι : Type*} (r : Coalgebra.Repr k x ι) :
    Coalgebra.Repr k (antipode k x) ι where
  index := r.index; left i := antipode k (r.right i); right i := antipode k (r.left i)
  eq := by rw [antipode_comul_antidistrib_apply, ← r.eq]; simp

private lemma sum_apply_mul_antipode_smul_eq_self {φ : H →ₗ[k] k}
    (hφL : φ.IsLeftInvariantIntegral) {u : H} (hu : u ∈ TauCeti.rightIntegral k H)
    (hφu : φ u = 1) {ι : Type*} (r : Coalgebra.Repr k u ι) (b : H) :
    ∑ i ∈ r.index, φ (b * antipode k (r.left i)) • r.right i = b := by
  classical
  apply (bijective_antipode_of_finiteDimensional (k := k) (H := H)).injective
  have hsi := hφL.strong_invariance (antipodeRepr r) (ℛ k b)
  have hlhs : ∑ i ∈ (antipodeRepr r).index,
      φ (b * (antipodeRepr r).right i) • (antipodeRepr r).left i =
      antipode k (∑ i ∈ r.index, φ (b * antipode k (r.left i)) • r.right i) := by
    simp [antipodeRepr, map_sum, map_smul]
  have hSu_mem : antipode k u ∈ TauCeti.leftIntegral k H := TauCeti.antipode_mem_leftIntegral hu
  have hSu_val : φ (antipode k u) = 1 :=
    (apply_antipode_eq_of_mem_rightIntegral hφL hu).trans hφu
  have hrhs : ∑ j ∈ (ℛ k b).index,
      φ ((ℛ k b).right j * antipode k u) • antipode k ((ℛ k b).left j) = antipode k b := by
    have hstep (j : _) : φ ((ℛ k b).right j * antipode k u) • antipode k ((ℛ k b).left j) =
        Coalgebra.counit (R := k) ((ℛ k b).right j) • antipode k ((ℛ k b).left j) := by
      rw [TauCeti.mem_leftIntegral_iff.mp hSu_mem, map_smul, hSu_val, smul_eq_mul, mul_one]
    simp_rw [hstep, ← map_smul, ← map_sum, Coalgebra.sum_smul_counit (ℛ k b)]
  rw [hlhs, hrhs] at hsi; exact hsi

private lemma sum_apply_mul_smul_antipode_eq_nakayama {φ : H →ₗ[k] k}
    (hφL : φ.IsLeftInvariantIntegral) {u : H} (hu : u ∈ TauCeti.rightIntegral k H)
    (hφu : φ u = 1) {ι : Type*} (r : Coalgebra.Repr k u ι) (a : H) :
    ∑ i ∈ r.index, φ (a * r.right i) • antipode k (r.left i) =
      antipodeSqAlgEquiv k bijective_antipode_of_finiteDimensional
        (convLeftActAlgEquiv (algHomCompAntipode (modularChar k H)) a) := by
  classical
  have hsi := congrArg (antipode k) (hφL.strong_invariance r (ℛ k a))
  have hrhs : ∑ j ∈ (ℛ k a).index,
      φ ((ℛ k a).right j * u) • antipode k ((ℛ k a).left j) =
      ∑ j ∈ (ℛ k a).index,
        modularChar k H (antipode k ((ℛ k a).right j)) • antipode k ((ℛ k a).left j) :=
    Finset.sum_congr rfl fun j _ ↦ by
      rw [mul_eq_modularChar_antipode_smul hu, map_smul, hφu, smul_eq_mul, mul_one]
  rw [hrhs] at hsi
  simpa only [map_sum, map_smul, antipodeSqAlgEquiv_apply,
    convLeftActAlgEquiv_apply_sum (algHomCompAntipode (modularChar k H)) (ℛ k a),
    algHomCompAntipode_apply] using hsi

/-- **Radford's Nakayama Automorphism Formula**: for a nonzero left-invariant integral
`φ : H →ₗ[k] k` on a finite-dimensional `k`-Hopf algebra `H`, `hφ.nakayamaAut` equals
`antipodeSqAlgEquiv k bijective_antipode_of_finiteDimensional` times
`convLeftActAlgEquiv (algHomCompAntipode (modularChar k H))`. -/
theorem nakayamaAut_isLeftInvariantIntegral {φ : H →ₗ[k] k}
    (hφL : φ.IsLeftInvariantIntegral) (hφ0 : φ ≠ 0) :
    (hφL.isFrobeniusFunctional hφ0).nakayamaAut =
      antipodeSqAlgEquiv k bijective_antipode_of_finiteDimensional *
        convLeftActAlgEquiv (algHomCompAntipode (modularChar k H)) := by
  classical
  have hφ := hφL.isFrobeniusFunctional hφ0
  obtain ⟨u, hφu, -⟩ := hφ.existsUnique_rightIntegral_apply_eq_one
  let σ : H ≃ₐ[k] H := antipodeSqAlgEquiv k bijective_antipode_of_finiteDimensional *
    convLeftActAlgEquiv (algHomCompAntipode (modularChar k H))
  ext a; refine congrFun (hφ.coe_nakayamaAut_eq (σ := ⇑σ) fun x b ↦ ?_) a
  let r := ℛ k (u : H)
  calc φ (b * σ x)
      = φ (b * ∑ i ∈ r.index, φ (x * r.right i) • antipode k (r.left i)) := by
          rw [sum_apply_mul_smul_antipode_eq_nakayama hφL u.property hφu r x]; rfl
    _ = ∑ i ∈ r.index, φ (x * r.right i) * φ (b * antipode k (r.left i)) := by
          simp [Finset.mul_sum, map_sum, map_smul, smul_eq_mul]
    _ = φ (x * ∑ i ∈ r.index, φ (b * antipode k (r.left i)) • r.right i) := by
          simp [Finset.mul_sum, map_sum, map_smul, smul_eq_mul, mul_comm]
    _ = φ (x * b) := by rw [sum_apply_mul_antipode_smul_eq_self hφL u.property hφu r b]

/-- Pointwise evaluation of `HopfAlgebra.nakayamaAut_isLeftInvariantIntegral`. -/
@[simp, grind =] theorem nakayamaAut_isLeftInvariantIntegral_apply {φ : H →ₗ[k] k}
    (hφL : φ.IsLeftInvariantIntegral) (hφ0 : φ ≠ 0) (a : H) :
    (hφL.isFrobeniusFunctional hφ0).nakayamaAut a =
      antipode k (antipode k (convLeftActAlgEquiv (algHomCompAntipode (modularChar k H)) a)) := by
  rw [nakayamaAut_isLeftInvariantIntegral hφL hφ0]; rfl

/-- Power formula for Radford's Nakayama automorphism. -/
theorem nakayamaAut_isLeftInvariantIntegral_pow {φ : H →ₗ[k] k}
    (hφL : φ.IsLeftInvariantIntegral) (hφ0 : φ ≠ 0) (n : ℕ) :
    (hφL.isFrobeniusFunctional hφ0).nakayamaAut ^ n =
      antipodeSqAlgEquiv k bijective_antipode_of_finiteDimensional ^ n *
        convLeftActAlgEquiv (algHomConvPow (algHomCompAntipode (modularChar k H)) n) := by
  have hcomm : Commute
      (antipodeSqAlgEquiv k (bijective_antipode_of_finiteDimensional (k := k) (H := H)))
      (convLeftActAlgEquiv (algHomCompAntipode (modularChar k H))) :=
    antipodeSqAlgEquiv_comm_convLeftActAlgEquiv _ _
  rw [nakayamaAut_isLeftInvariantIntegral hφL hφ0, hcomm.mul_pow, convLeftActAlgEquiv_pow]

/-- Inner-automorphism criterion for powers of Radford's Nakayama automorphism:
`(hφ.nakayamaAut) ^ n ∈ TauCeti.innerAlgAut k H` iff
`(antipodeSqAlgEquiv ...) ^ n ∈ TauCeti.innerAlgAut k H` and
`(toConv (modularChar k H)) ^ n = 1` in `WithConv (H →ₐ[k] k)`. -/
theorem nakayamaAut_isLeftInvariantIntegral_pow_mem_innerAlgAut_iff {φ : H →ₗ[k] k}
    (hφL : φ.IsLeftInvariantIntegral) (hφ0 : φ ≠ 0) (n : ℕ) :
    (hφL.isFrobeniusFunctional hφ0).nakayamaAut ^ n ∈ TauCeti.innerAlgAut k H ↔
      antipodeSqAlgEquiv k bijective_antipode_of_finiteDimensional ^ n ∈
          TauCeti.innerAlgAut k H ∧
        (toConv (modularChar k H) : WithConv (H →ₐ[k] k)) ^ n = 1 := by
  rw [nakayamaAut_isLeftInvariantIntegral_pow hφL hφ0 n]
  refine ⟨fun hmem ↦ ?_, fun ⟨hS2, hpow⟩ ↦ ?_⟩
  · obtain ⟨u, hu⟩ := (TauCeti.mem_innerAlgAut_iff k H _).mp hmem
    have hcS2 : ∀ (m : ℕ) (y : H), Coalgebra.counit (R := k)
        ((antipodeSqAlgEquiv k (bijective_antipode_of_finiteDimensional (k := k) (H := H)) ^ m)
          y) = Coalgebra.counit (R := k) y := fun m ↦ by
      induction m with
      | zero => simp
      | succ m ih => intro y; rw [pow_succ', AlgEquiv.mul_apply, counit_antipodeSqAlgEquiv, ih]
    have hpowInv : algHomConvPow (algHomCompAntipode (modularChar k H)) n =
        Bialgebra.counitAlgHom k H := AlgHom.ext fun x ↦ by
      have hcou := congrArg (Coalgebra.counit (R := k)) (hu x)
      rwa [AlgEquiv.mul_apply, hcS2, counit_convLeftActAlgEquiv, Bialgebra.counit_mul,
        Bialgebra.counit_mul, mul_right_comm, ← Bialgebra.counit_mul, Units.mul_inv,
        Bialgebra.counit_one, one_mul] at hcou
    rw [hpowInv, convLeftActAlgEquiv_counitAlgHom, mul_one] at hmem
    exact ⟨hmem, (convPow_algHomCompAntipode_eq_one_iff (modularChar k H) n).mp
      ((algHomConvPow_eq_counitAlgHom_iff _ n).mp hpowInv)⟩
  · have hpowInv : algHomConvPow (algHomCompAntipode (modularChar k H)) n =
        Bialgebra.counitAlgHom k H :=
      (algHomConvPow_eq_counitAlgHom_iff _ n).mpr
        ((convPow_algHomCompAntipode_eq_one_iff (modularChar k H) n).mpr hpow)
    rwa [hpowInv, convLeftActAlgEquiv_counitAlgHom, mul_one]

/-- Pointwise `algHomConvPow` formulation of
`HopfAlgebra.nakayamaAut_isLeftInvariantIntegral_pow_mem_innerAlgAut_iff`. -/
theorem nakayamaAut_isLeftInvariantIntegral_pow_mem_innerAlgAut_iff_algHomConvPow
    {φ : H →ₗ[k] k} (hφL : φ.IsLeftInvariantIntegral) (hφ0 : φ ≠ 0) (n : ℕ) :
    (hφL.isFrobeniusFunctional hφ0).nakayamaAut ^ n ∈ TauCeti.innerAlgAut k H ↔
      antipodeSqAlgEquiv k bijective_antipode_of_finiteDimensional ^ n ∈
          TauCeti.innerAlgAut k H ∧
        algHomConvPow (modularChar k H) n = Bialgebra.counitAlgHom k H := by
  rw [nakayamaAut_isLeftInvariantIntegral_pow_mem_innerAlgAut_iff hφL hφ0 n,
    algHomConvPow_eq_counitAlgHom_iff]

/-- Inner-automorphism criterion for Radford's Nakayama automorphism (`n = 1`):
`hφ.nakayamaAut ∈ TauCeti.innerAlgAut k H` iff `S² ∈ TauCeti.innerAlgAut k H` and `H` is
unimodular. -/
theorem nakayamaAut_isLeftInvariantIntegral_mem_innerAlgAut_iff {φ : H →ₗ[k] k}
    (hφL : φ.IsLeftInvariantIntegral) (hφ0 : φ ≠ 0) :
    (hφL.isFrobeniusFunctional hφ0).nakayamaAut ∈ TauCeti.innerAlgAut k H ↔
      antipodeSqAlgEquiv k bijective_antipode_of_finiteDimensional ∈ TauCeti.innerAlgAut k H ∧
        Bialgebra.IsUnimodular k H := by
  have h := nakayamaAut_isLeftInvariantIntegral_pow_mem_innerAlgAut_iff_algHomConvPow hφL hφ0 1
  simpa only [pow_one, algHomConvPow_one, ← isUnimodular_iff_modularChar_eq_counitAlgHom] using h

/-- **Frobenius–Hopf symmetry theorem**: a finite-dimensional `k`-Hopf algebra `H` admits a
symmetric Frobenius functional iff `S² ∈ TauCeti.innerAlgAut k H` and `H` is unimodular. -/
theorem exists_isSymmetricFrobeniusFunctional_iff_inner_and_isUnimodular :
    (∃ ψ : H →ₗ[k] k, ψ.IsSymmetricFrobeniusFunctional) ↔
      antipodeSqAlgEquiv k bijective_antipode_of_finiteDimensional ∈ TauCeti.innerAlgAut k H ∧
        Bialgebra.IsUnimodular k H := by
  obtain ⟨φ, hφL, hφ0⟩ := exists_ne_zero_isLeftInvariantIntegral (k := k) (H := H)
  rw [(hφL.isFrobeniusFunctional hφ0).exists_isSymmetricFrobeniusFunctional_iff_mem_innerAlgAut,
    nakayamaAut_isLeftInvariantIntegral_mem_innerAlgAut_iff hφL hφ0]
end NakayamaFormula

/-! ### 4. Modular element of `H*` and Radford's $S^4$ theorem -/

section ModularElemAndS4
variable {k H : Type*} [Field k] [Ring H] [HopfAlgebra k H] [FiniteDimensional k H]

variable (k H) in /-- Modular element `a ∈ H` representing `modularChar k (ConvolutionDual k H)`
under `Module.evalEquiv k H`. -/
noncomputable def modularElem : H :=
  (Module.evalEquiv k H).symm
    ((modularChar k (TauCeti.ConvolutionDual k H)).toLinearMap ∘ₗ
      (WithConv.linearEquiv k (Module.Dual k H)).symm.toLinearMap)

variable (k H) in /-- Definitional unfolding of `HopfAlgebra.modularElem`. -/
theorem modularElem_def :
    modularElem k H = (Module.evalEquiv k H).symm
      ((modularChar k (TauCeti.ConvolutionDual k H)).toLinearMap ∘ₗ
        (WithConv.linearEquiv k (Module.Dual k H)).symm.toLinearMap) := rfl

/-- Evaluating `ψ : Module.Dual k H` at `modularElem k H` equals
`modularChar k (TauCeti.ConvolutionDual k H) (toConv ψ)`. -/
@[simp, grind =] theorem apply_modularElem (ψ : Module.Dual k H) :
    ψ (modularElem k H) = modularChar k (TauCeti.ConvolutionDual k H) (toConv ψ) := by
  have h := congrArg (fun f : Module.Dual k (Module.Dual k H) ↦ f ψ)
    ((Module.evalEquiv k H).apply_symm_apply
      ((modularChar k (TauCeti.ConvolutionDual k H)).toLinearMap ∘ₗ
        (WithConv.linearEquiv k (Module.Dual k H)).symm.toLinearMap))
  simp [modularElem_def] at h ⊢

/-- Evaluating `ψ.ofConv` at `modularElem k H` equals
`modularChar k (TauCeti.ConvolutionDual k H) ψ`. -/
@[grind =] theorem ofConv_apply_modularElem (ψ : TauCeti.ConvolutionDual k H) :
    ψ.ofConv (modularElem k H) = modularChar k (TauCeti.ConvolutionDual k H) ψ :=
  apply_modularElem ψ.ofConv

/-- Every left cointegral `φ : H →ₗ[k] k` satisfies
`(toConv φ) * toConv ψ = ψ (modularElem k H) • toConv φ` in `TauCeti.ConvolutionDual k H`. -/
theorem toConv_isLeftInvariantIntegral_mul {φ : H →ₗ[k] k}
    (hφL : φ.IsLeftInvariantIntegral) (ψ : Module.Dual k H) :
    (toConv φ : TauCeti.ConvolutionDual k H) * toConv ψ = ψ (modularElem k H) • toConv φ := by
  have hmem : (toConv φ : TauCeti.ConvolutionDual k H) ∈
      TauCeti.leftIntegral k (TauCeti.ConvolutionDual k H) := by
    rw [TauCeti.mem_leftIntegral_iff]
    intro η
    have hlc : TauCeti.IsLeftCointegral φ :=
      (TauCeti.isLeftCointegral_def φ).mpr (LinearMap.isLeftInvariantIntegral_iff.mp hφL)
    simpa only [TauCeti.ConvolutionDual.counit_apply] using hlc.convMul η
  rw [mul_eq_modularChar_smul hmem (toConv ψ), apply_modularElem]

/-- Contraction of the first coproduct leg of `h : H` against a left-invariant integral `φ` equals
`φ h • modularElem k H`. -/
theorem lid_rTensor_comul_of_isLeftInvariantIntegral {φ : H →ₗ[k] k}
    (hφL : φ.IsLeftInvariantIntegral) (h : H) :
    TensorProduct.lid k H (φ.rTensor H (Coalgebra.comul h)) = φ h • modularElem k H := by
  refine sub_eq_zero.mp <| (Module.forall_dual_apply_eq_zero_iff k _).mp fun ψ ↦ ?_
  have heq := congrArg (fun η : TauCeti.ConvolutionDual k H ↦ η.ofConv h)
    (toConv_isLeftInvariantIntegral_mul hφL ψ)
  rw [TauCeti.ConvolutionDual.mul_apply_eq_rTensor] at heq
  simpa [sub_eq_zero, mul_comm] using heq

/-- Uniqueness of `modularElem k H` via `TensorProduct.lid (φ.rTensor H (comul h)) = φ h • g₀`.
-/
theorem eq_modularElem_of_lid_rTensor_comul {φ : H →ₗ[k] k} (hφL : φ.IsLeftInvariantIntegral)
    (hφ0 : φ ≠ 0) {g₀ : H}
    (hg₀ : ∀ h : H, TensorProduct.lid k H (φ.rTensor H (Coalgebra.comul h)) = φ h • g₀) :
    modularElem k H = g₀ := by
  obtain ⟨h₀, hh₀⟩ := DFunLike.ne_iff.mp hφ0
  exact smul_right_injective H hh₀
    ((lid_rTensor_comul_of_isLeftInvariantIntegral hφL h₀).symm.trans (hg₀ h₀))

/-- The modular element `HopfAlgebra.modularElem k H` is group-like in `H`. -/
theorem isGroupLikeElem_modularElem : IsGroupLikeElem k (modularElem k H) where
  counit_eq_one := by
    rw [← (LinearMap.ofConv_one_eq_counit :
      (1 : TauCeti.ConvolutionDual k H).ofConv = Coalgebra.counit (R := k)),
      ofConv_apply_modularElem, map_one]
  comul_eq_tmul_self := by
    rw [← sub_eq_zero, ← Module.forall_dual_apply_eq_zero_iff k]
    intro Φ; obtain ⟨w, rfl⟩ := (TensorProduct.dualDistribEquiv k H H).surjective Φ
    rw [map_sub, sub_eq_zero]
    induction w using TensorProduct.inductionOn with
    | add u v hu hv => simp only [map_add, LinearMap.add_apply, hu, hv]
    | tmul φ ψ =>
      have hmul : TensorProduct.dualDistribEquiv k H H (φ ⊗ₜ[k] ψ)
          (Coalgebra.comul (R := k) (modularElem k H)) =
          ((toConv φ : TauCeti.ConvolutionDual k H) * toConv ψ).ofConv (modularElem k H) := by
        rw [LinearMap.convMul_apply]
        generalize Coalgebra.comul (R := k) (modularElem k H) = z
        induction z using TensorProduct.inductionOn with
        | add u v hu hv => simp only [map_add, hu, hv]
        | tmul x y => simp [mul_comm]
      rw [hmul, ofConv_apply_modularElem, map_mul, ← apply_modularElem φ, ← apply_modularElem ψ]
      simp [mul_comm]

/-- The counit of `HopfAlgebra.modularElem k H` is `1`. -/
@[grind =] theorem counit_modularElem :
    Coalgebra.counit (R := k) (modularElem k H) = 1 :=
  (isGroupLikeElem_modularElem (k := k) (H := H)).counit_eq_one

/-- The comultiplication of `HopfAlgebra.modularElem k H` is
`modularElem k H ⊗ₜ[k] modularElem k H`. -/
theorem comul_modularElem :
    Coalgebra.comul (R := k) (modularElem k H) = modularElem k H ⊗ₜ[k] modularElem k H :=
  (isGroupLikeElem_modularElem (k := k) (H := H)).comul_eq_tmul_self

variable (k H) in /-- Modular element packaged as `modularElemUnit k H : Hˣ`. -/
noncomputable def modularElemUnit : Hˣ :=
  GroupLike.toUnits k ⟨modularElem k H, isGroupLikeElem_modularElem⟩

variable (k H) in /-- Definitional unfolding of `HopfAlgebra.modularElemUnit`. -/
theorem modularElemUnit_def :
    modularElemUnit k H = GroupLike.toUnits k ⟨modularElem k H, isGroupLikeElem_modularElem⟩ := rfl

/-- Underlying algebra element of `HopfAlgebra.modularElemUnit k H` is `modularElem k H`. -/
@[simp, grind =] theorem val_modularElemUnit : (modularElemUnit k H : H) = modularElem k H := rfl

/-- Underlying algebra element of `(HopfAlgebra.modularElemUnit k H)⁻¹` is `S (modularElem k H)`.
-/
@[simp, grind =] theorem val_inv_modularElemUnit :
    (↑(modularElemUnit k H)⁻¹ : H) = antipode k (modularElem k H) := rfl

/-- If `H` is cocommutative, then `HopfAlgebra.modularElem k H = 1`. -/
theorem modularElem_eq_one_of_isCocomm [Coalgebra.IsCocomm k H] : modularElem k H = 1 := by
  have hchar : modularChar k (TauCeti.ConvolutionDual k H) =
      Bialgebra.counitAlgHom k (TauCeti.ConvolutionDual k H) :=
    isUnimodular_iff_modularChar_eq_counitAlgHom.mp inferInstance
  refine sub_eq_zero.mp <| (Module.forall_dual_apply_eq_zero_iff k _).mp fun ψ ↦ ?_
  rw [map_sub, apply_modularElem, hchar, Bialgebra.counitAlgHom_apply,
    TauCeti.ConvolutionDual.counit_apply, WithConv.ofConv_toConv, sub_self]

private lemma isRightInvariantIntegral_comp_antipode {φ : H →ₗ[k] k}
    (hφL : φ.IsLeftInvariantIntegral) : (φ ∘ₗ antipode k).IsRightInvariantIntegral := by
  have hS := bijective_antipode_of_finiteDimensional (k := k) (H := H)
  rw [LinearMap.isRightInvariantIntegral_iff]; intro h; apply hS.injective
  rw [LinearMap.comp_apply, map_smul, antipode_one,
    ← LinearMap.isLeftInvariantIntegral_iff.mp hφL (antipode k h), antipode_comul_antidistrib_apply]
  induction Coalgebra.comul (R := k) h using TensorProduct.inductionOn with
  | add u v hu hv => simp only [map_add, hu, hv]
  | tmul a b => simp

private lemma isRightInvariantIntegral_comp_mulLeft_modularElem {φ : H →ₗ[k] k}
    (hφL : φ.IsLeftInvariantIntegral) :
    (φ ∘ₗ LinearMap.mulLeft k (modularElem k H)).IsRightInvariantIntegral := by
  rw [LinearMap.isRightInvariantIntegral_iff]; intro h
  have hlid := lid_rTensor_comul_of_isLeftInvariantIntegral hφL (modularElem k H * h)
  rw [Bialgebra.comul_mul, comul_modularElem] at hlid
  have hleft : TensorProduct.lid k H (φ.rTensor H ((modularElem k H ⊗ₜ[k] modularElem k H) *
        Coalgebra.comul (R := k) h)) = modularElem k H * TensorProduct.lid k H
        ((φ ∘ₗ LinearMap.mulLeft k (modularElem k H)).rTensor H (Coalgebra.comul h)) := by
    induction Coalgebra.comul (R := k) h using TensorProduct.inductionOn with
    | add u v hu hv => simp only [mul_add, map_add, hu, hv]
    | tmul a b => simp [Algebra.mul_smul_comm]
  rw [hleft] at hlid
  simpa only [← mul_assoc, ← val_modularElemUnit, Units.inv_mul, one_mul,
    Algebra.mul_smul_comm, mul_one, LinearMap.comp_apply, LinearMap.mulLeft_apply] using
    congrArg ((↑(modularElemUnit k H)⁻¹ : H) * ·) hlid

private lemma nakayamaAut_comp_antipode_eq {φ : H →ₗ[k] k}
    (hφL : φ.IsLeftInvariantIntegral) (hφ0 : φ ≠ 0) :
    let hS := bijective_antipode_of_finiteDimensional (k := k) (H := H)
    let hψ := (isRightInvariantIntegral_comp_antipode hφL).isFrobeniusFunctional fun h0 ↦
      hφ0 <| LinearMap.ext fun y ↦ by
        obtain ⟨x, rfl⟩ := hS.surjective y; exact LinearMap.congr_fun h0 x
    hψ.nakayamaAut = (antipodeSqAlgEquiv k hS)⁻¹ *
      convRightActAlgEquiv (algHomCompAntipode (modularChar k H)) := by
  intro hS hψ; have hφ := hφL.isFrobeniusFunctional hφ0
  have hnak1 : ∀ x : H,
      hψ.nakayamaAut x = inverseAntipode hS (hφ.nakayamaAut.symm (antipode k x)) := fun x ↦
    congrFun (hψ.coe_nakayamaAut_eq
      (σ := fun z ↦ inverseAntipode hS (hφ.nakayamaAut.symm (antipode k z))) fun a b ↦ by
        simp only [LinearMap.comp_apply, antipode_mul_antidistrib, antipode_inverseAntipode]
        rw [← hφ.apply_mul_nakayamaAut, hφ.nakayamaAut.apply_symm_apply]) x
  ext x; rw [hnak1 x, AlgEquiv.mul_apply, AlgEquiv.coe_inv]
  have hsymm : hφ.nakayamaAut.symm =
      convLeftActAlgEquiv (modularChar k H) * (antipodeSqAlgEquiv k hS).symm := by
    rw [nakayamaAut_isLeftInvariantIntegral hφL hφ0]; ext y
    change ((antipodeSqAlgEquiv k hS *
      convLeftActAlgEquiv (algHomCompAntipode (modularChar k H)))⁻¹) y = _
    rw [mul_inv_rev]
    change (convLeftActAlgEquiv (algHomCompAntipode (modularChar k H))).symm
      ((antipodeSqAlgEquiv k hS).symm y) = _
    rw [convLeftActAlgEquiv_symm, algHomCompAntipode_algHomCompAntipode]; rfl
  rw [hsymm, AlgEquiv.mul_apply, show (antipodeSqAlgEquiv k hS).symm (antipode k x) =
      inverseAntipode hS x by rw [antipodeSqAlgEquiv_symm_apply, inverseAntipode_antipode]]
  apply hS.injective; rw [antipode_inverseAntipode]; apply hS.injective
  rw [antipode_convLeftActAlgEquiv, antipode_inverseAntipode]
  change _ = antipodeSqAlgEquiv k hS ((antipodeSqAlgEquiv k hS).symm _)
  rw [AlgEquiv.apply_symm_apply]

/-- **Radford's $S^4$ Theorem (bundled automorphism form)**:
`(antipodeSqAlgEquiv k bijective_antipode_of_finiteDimensional) ^ 2` equals
`Algebra.conjAlgAut k H (modularElemUnit k H)⁻¹ * convLeftActAlgEquiv (modularChar k H) *`
`convRightActAlgEquiv (algHomCompAntipode (modularChar k H))`. -/
theorem antipodeSqAlgEquiv_sq :
    antipodeSqAlgEquiv k (bijective_antipode_of_finiteDimensional (k := k) (H := H)) ^ 2 =
      Algebra.conjAlgAut k H (modularElemUnit k H)⁻¹ *
        convLeftActAlgEquiv (modularChar k H) *
        convRightActAlgEquiv (algHomCompAntipode (modularChar k H)) := by
  have : Nontrivial H := Bialgebra.nontrivial k
  have hS := bijective_antipode_of_finiteDimensional (k := k) (H := H)
  obtain ⟨φ, hφL, hφ0⟩ := exists_ne_zero_isLeftInvariantIntegral (k := k) (H := H)
  have hφ := hφL.isFrobeniusFunctional hφ0
  let ψ : H →ₗ[k] k := φ ∘ₗ antipode k
  have hψR : ψ.IsRightInvariantIntegral := isRightInvariantIntegral_comp_antipode hφL
  have hψ0 : ψ ≠ 0 := fun h0 ↦ hφ0 <| LinearMap.ext fun y ↦ by
    obtain ⟨x, rfl⟩ := hS.surjective y; exact LinearMap.congr_fun h0 x
  have hψ := hψR.isFrobeniusFunctional hψ0
  let ψ₁ : H →ₗ[k] k := φ ∘ₗ LinearMap.mulLeft k (modularElem k H)
  have hψ₁R : ψ₁.IsRightInvariantIntegral := isRightInvariantIntegral_comp_mulLeft_modularElem hφL
  have hψ₁F : ψ₁.IsFrobeniusFunctional := hφ.comp_mulLeft_unit (modularElemUnit k H)
  have hψ₁0 : ψ₁ ≠ 0 := fun h0 ↦ LinearMap.not_isFrobeniusFunctional_zero (h0 ▸ hψ₁F)
  let rψ : TauCeti.rightCointegrals k H := ⟨ψ, (TauCeti.mem_rightCointegrals ψ).mpr
    ((TauCeti.isRightCointegral_def ψ).mpr (LinearMap.isRightInvariantIntegral_iff.mp hψR))⟩
  let rψ₁ : TauCeti.rightCointegrals k H := ⟨ψ₁, (TauCeti.mem_rightCointegrals ψ₁).mpr
    ((TauCeti.isRightCointegral_def ψ₁).mpr (LinearMap.isRightInvariantIntegral_iff.mp hψ₁R))⟩
  obtain ⟨c, hc⟩ := ((finrank_eq_one_iff_of_ne_zero' rψ₁ fun h ↦
    hψ₁0 (congrArg Subtype.val h)).mp (finrank_rightCointegrals k H)) rψ
  have hψ_eq : ψ = c • ψ₁ := (congrArg Subtype.val hc).symm
  have hnak_eq : hψ.nakayamaAut = hψ₁F.nakayamaAut := by
    ext x; refine congrFun (hψ.coe_nakayamaAut_eq (σ := ⇑hψ₁F.nakayamaAut) fun a b ↦ ?_) x
    simp [hψ_eq, smul_eq_mul, hψ₁F.apply_mul_nakayamaAut a b]
  have hconj :
      MulSemiringAction.toAlgAut (ConjAct Hˣ) k H (ConjAct.toConjAct (modularElemUnit k H)) =
        Algebra.conjAlgAut k H (modularElemUnit k H) := by
    ext x; simp [Algebra.conjAlgAut_apply, ConjAct.units_smul_def]
  have hnak_ψ₁ : hψ₁F.nakayamaAut =
      antipodeSqAlgEquiv k hS * convLeftActAlgEquiv (algHomCompAntipode (modularChar k H)) *
        Algebra.conjAlgAut k H (modularElemUnit k H) := by
    rw [show hψ₁F.nakayamaAut =
        (hφ.comp_mulLeft_unit (modularElemUnit k H)).nakayamaAut from rfl,
      hφ.nakayamaAut_comp_mulLeft_unit, nakayamaAut_isLeftInvariantIntegral hφL hφ0, hconj]
  have heq : (antipodeSqAlgEquiv k hS)⁻¹ *
      convRightActAlgEquiv (algHomCompAntipode (modularChar k H)) =
      antipodeSqAlgEquiv k hS * convLeftActAlgEquiv (algHomCompAntipode (modularChar k H)) *
        Algebra.conjAlgAut k H (modularElemUnit k H) :=
    (nakayamaAut_comp_antipode_eq hφL hφ0).symm.trans (hnak_eq.trans hnak_ψ₁)
  have h1 := congrArg (antipodeSqAlgEquiv k hS * ·) heq
  rw [← mul_assoc (antipodeSqAlgEquiv k hS), mul_inv_cancel, one_mul,
    ← mul_assoc (antipodeSqAlgEquiv k hS), ← mul_assoc (antipodeSqAlgEquiv k hS), ← sq] at h1
  have h2 := congrArg (· * (Algebra.conjAlgAut k H (modularElemUnit k H))⁻¹) h1
  rw [mul_assoc _ (Algebra.conjAlgAut k H (modularElemUnit k H)), mul_inv_cancel, mul_one,
    ← Algebra.conjAlgAut_inv] at h2
  have h3 := congrArg (· * convLeftActAlgEquiv (modularChar k H)) h2
  have hcancel : convLeftActAlgEquiv (algHomCompAntipode (modularChar k H)) *
      convLeftActAlgEquiv (modularChar k H) = 1 := by
    rw [convLeftActAlgEquiv_mul, algHomCompAntipode_algHomConvMul,
      convLeftActAlgEquiv_counitAlgHom]
  rw [mul_assoc ((antipodeSqAlgEquiv k hS) ^ 2), hcancel, mul_one] at h3
  rw [← h3, mul_assoc (convRightActAlgEquiv _),
    conjAlgAut_comm_convLeftActAlgEquiv isGroupLikeElem_modularElem.unitsInv _,
    ← mul_assoc (convRightActAlgEquiv _), ← convLeftActAlgEquiv_comm_convRightActAlgEquiv,
    mul_assoc (convLeftActAlgEquiv _),
    ← conjAlgAut_comm_convRightActAlgEquiv isGroupLikeElem_modularElem.unitsInv _,
    ← mul_assoc (convLeftActAlgEquiv _),
    ← conjAlgAut_comm_convLeftActAlgEquiv isGroupLikeElem_modularElem.unitsInv _,
    mul_assoc (Algebra.conjAlgAut k H (modularElemUnit k H)⁻¹)]

/-- **Radford's $S^4$ Theorem**: for any finite-dimensional `k`-Hopf algebra `H` and all `h : H`,
`S⁴(h) = a⁻¹ * convLeftActAlgEquiv α (convRightActAlgEquiv (algHomCompAntipode α) h) * a`. -/
theorem antipode_pow_four_eq (h : H) :
    antipode k (antipode k (antipode k (antipode k h))) =
      (↑(modularElemUnit k H)⁻¹ : H) *
        convLeftActAlgEquiv (modularChar k H)
          (convRightActAlgEquiv (algHomCompAntipode (modularChar k H)) h) *
        (modularElemUnit k H : H) := by
  have hsq := AlgEquiv.congr_fun (antipodeSqAlgEquiv_sq (k := k) (H := H)) h
  rw [antipodeSqAlgEquiv_sq_apply] at hsq
  simpa [AlgEquiv.mul_apply, Algebra.conjAlgAut_apply] using hsq

section Unimodular
variable [Bialgebra.IsUnimodular k H]

/-- When `H` is unimodular, `(antipodeSqAlgEquiv ...)^2` equals
`Algebra.conjAlgAut k H (modularElemUnit k H)⁻¹`. -/
theorem antipodeSqAlgEquiv_sq_of_isUnimodular :
    antipodeSqAlgEquiv k (bijective_antipode_of_finiteDimensional (k := k) (H := H)) ^ 2 =
      Algebra.conjAlgAut k H (modularElemUnit k H)⁻¹ := by
  have hα : modularChar k H = Bialgebra.counitAlgHom k H :=
    isUnimodular_iff_modularChar_eq_counitAlgHom.mp ‹Bialgebra.IsUnimodular k H›
  rw [antipodeSqAlgEquiv_sq, hα, algHomCompAntipode_counitAlgHom,
    convLeftActAlgEquiv_counitAlgHom, convRightActAlgEquiv_counitAlgHom, mul_one, mul_one]

/-- Pointwise Radford $S^4$ formula for unimodular finite-dimensional Hopf algebras:
`S⁴(h) = a⁻¹ * h * a`. -/
theorem antipode_pow_four_eq_of_isUnimodular (h : H) :
    antipode k (antipode k (antipode k (antipode k h))) =
      (↑(modularElemUnit k H)⁻¹ : H) * h * (modularElemUnit k H : H) := by
  have hsq := AlgEquiv.congr_fun (antipodeSqAlgEquiv_sq_of_isUnimodular (k := k) (H := H)) h
  rw [antipodeSqAlgEquiv_sq_apply] at hsq
  simpa [Algebra.conjAlgAut_apply] using hsq

/-- When `H` is unimodular, `(antipodeSqAlgEquiv ...)^2 ∈ TauCeti.innerAlgAut k H`. -/
theorem antipodeSqAlgEquiv_sq_mem_innerAlgAut_of_isUnimodular :
    antipodeSqAlgEquiv k (bijective_antipode_of_finiteDimensional (k := k) (H := H)) ^ 2 ∈
      TauCeti.innerAlgAut k H := by
  rw [antipodeSqAlgEquiv_sq_of_isUnimodular, ← Algebra.range_conjAlgAut]
  exact ⟨(modularElemUnit k H)⁻¹, rfl⟩

/-- When `H` is unimodular, the outer-automorphism class of `antipodeSqAlgEquiv` in
`TauCeti.OuterAlgAut k H` has order dividing `2`. -/
theorem orderOf_outerAlgAut_antipodeSq_dvd_two :
    orderOf (QuotientGroup.mk
      (antipodeSqAlgEquiv k (bijective_antipode_of_finiteDimensional (k := k) (H := H))) :
        TauCeti.OuterAlgAut k H) ∣ 2 := by
  refine orderOf_dvd_of_pow_eq_one ?_
  rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff]
  exact antipodeSqAlgEquiv_sq_mem_innerAlgAut_of_isUnimodular

end Unimodular

end ModularElemAndS4

/-! ### 5. Concrete witnesses on `SweedlerFour ℚ` and `MonoidAlgebra ℚ (Multiplicative (ZMod 2))` -/

namespace SweedlerFour

/-- `cgxHom : SweedlerFour R →ₗ[R] R` is a left-invariant integral on `SweedlerFour R`. -/
theorem cgxHom_isLeftInvariantIntegral {R : Type*} [CommRing R] :
    (cgxHom : SweedlerFour R →ₗ[R] R).IsLeftInvariantIntegral := by
  rw [LinearMap.isLeftInvariantIntegral_iff]; intro h
  exact LinearMap.congr_fun (linearMap_ext (by simp [Algebra.TensorProduct.one_def]) (by simp)
    (by simp [map_add]) (by simp [map_add]) :
      (TensorProduct.rid R (SweedlerFour R)).toLinearMap ∘ₗ
        (cgxHom : SweedlerFour R →ₗ[R] R).lTensor (SweedlerFour R) ∘ₗ Coalgebra.comul =
        LinearMap.toSpanSingleton R (SweedlerFour R) 1 ∘ₗ cgxHom) h

/-- Over any nontrivial commutative ring `R`, `cgxHom : SweedlerFour R →ₗ[R] R` is nonzero. -/
theorem cgxHom_ne_zero {R : Type*} [CommRing R] [Nontrivial R] :
    (cgxHom : SweedlerFour R →ₗ[R] R) ≠ 0 := fun h0 ↦ by
  have h1 := LinearMap.congr_fun h0 (gx : SweedlerFour R); simp at h1

section FieldWitness
variable {k : Type*} [Field k]

/-- Over any field `k`, `HopfAlgebra.modularElem k (SweedlerFour k) = SweedlerFour.g`. -/
theorem modularElem_eq_g : modularElem k (SweedlerFour k) = (g : SweedlerFour k) := by
  refine eq_modularElem_of_lid_rTensor_comul cgxHom_isLeftInvariantIntegral cgxHom_ne_zero
    fun h ↦ ?_
  exact LinearMap.congr_fun (linearMap_ext (by simp [Algebra.TensorProduct.one_def]) (by simp)
    (by simp [map_add]) (by simp [map_add]) :
      (TensorProduct.lid k (SweedlerFour k)).toLinearMap ∘ₗ
        (cgxHom : SweedlerFour k →ₗ[k] k).rTensor (SweedlerFour k) ∘ₗ Coalgebra.comul =
        LinearMap.toSpanSingleton k (SweedlerFour k) g ∘ₗ cgxHom) h

/-- Evaluation of the Nakayama automorphism of `cgxHom` on `g` is `-g`. -/
theorem nakayamaAut_cgxHom_g :
    (cgxHom_isLeftInvariantIntegral.isFrobeniusFunctional (cgxHom_ne_zero (R := k))).nakayamaAut
      (g : SweedlerFour k) = -g := by
  rw [nakayamaAut_isLeftInvariantIntegral_apply cgxHom_isLeftInvariantIntegral cgxHom_ne_zero,
    convLeftActAlgEquiv_apply, comul_g, LinearMap.lTensor_tmul, AlgHom.toLinearMap_apply,
    algHomCompAntipode_apply, antipode_g, modularChar_g, TensorProduct.rid_tmul, map_smul, map_smul,
    antipode_g, antipode_g, neg_one_smul]

/-- Evaluation of the Nakayama automorphism of `cgxHom` on `x` is `-x`. -/
theorem nakayamaAut_cgxHom_x :
    (cgxHom_isLeftInvariantIntegral.isFrobeniusFunctional (cgxHom_ne_zero (R := k))).nakayamaAut
      (x : SweedlerFour k) = -x := by
  rw [nakayamaAut_isLeftInvariantIntegral_apply cgxHom_isLeftInvariantIntegral cgxHom_ne_zero]
  have hαx : modularChar k (SweedlerFour k) (x : SweedlerFour k) = 0 :=
    sq_eq_zero_iff.mp (by rw [← map_pow, sq, x_mul_x, map_zero])
  have hαgx : modularChar k (SweedlerFour k) (gx : SweedlerFour k) = 0 := by
    rw [← g_mul_x, map_mul, hαx, mul_zero]
  rw [convLeftActAlgEquiv_apply, comul_x, map_add, LinearMap.lTensor_tmul,
    LinearMap.lTensor_tmul, AlgHom.toLinearMap_apply, AlgHom.toLinearMap_apply,
    algHomCompAntipode_apply, algHomCompAntipode_apply, antipode_x, antipode_one, map_neg, hαgx,
    neg_zero, map_one, map_add, TensorProduct.rid_tmul, TensorProduct.rid_tmul, zero_smul,
    one_smul, zero_add, antipode_sq_x]

end FieldWitness

/-- Combined non-vacuity and separation witness on `HopfAlgebra.SweedlerFour ℚ`. -/
theorem radford_witness_rat :
    Nontrivial (SweedlerFour ℚ) ∧
      modularElem ℚ (SweedlerFour ℚ) = g ∧
      modularElem ℚ (SweedlerFour ℚ) ≠ 1 ∧
      (cgxHom : SweedlerFour ℚ →ₗ[ℚ] ℚ).IsLeftInvariantIntegral ∧
      (cgxHom : SweedlerFour ℚ →ₗ[ℚ] ℚ) ≠ 0 ∧
      (let hφ := cgxHom_isLeftInvariantIntegral.isFrobeniusFunctional
        (cgxHom_ne_zero (R := ℚ))
       hφ.nakayamaAut =
         antipodeSqAlgEquiv ℚ bijective_antipode_of_finiteDimensional *
           convLeftActAlgEquiv (algHomCompAntipode (modularChar ℚ (SweedlerFour ℚ))) ∧
       hφ.nakayamaAut ≠ 1 ∧
       hφ.nakayamaAut ∉ TauCeti.innerAlgAut ℚ (SweedlerFour ℚ) ∧
       hφ.nakayamaAut ^ 2 = 1 ∧
       hφ.nakayamaAut ^ 2 ∈ TauCeti.innerAlgAut ℚ (SweedlerFour ℚ)) ∧
      (¬ ∃ ψ : SweedlerFour ℚ →ₗ[ℚ] ℚ, ψ.IsSymmetricFrobeniusFunctional) ∧
      (∀ h : SweedlerFour ℚ, antipode ℚ (antipode ℚ (antipode ℚ (antipode ℚ h))) = h) := by
  let hφ := cgxHom_isLeftInvariantIntegral.isFrobeniusFunctional (cgxHom_ne_zero (R := ℚ))
  have hgne : (g : SweedlerFour ℚ) ≠ 1 := fun h1 ↦ by
    have hc := congrArg c1 h1; simp at hc
  have hnot_in : hφ.nakayamaAut ∉ TauCeti.innerAlgAut ℚ (SweedlerFour ℚ) := fun hin ↦
    SweedlerFour.not_isUnimodular two_ne_zero
      ((nakayamaAut_isLeftInvariantIntegral_mem_innerAlgAut_iff
        cgxHom_isLeftInvariantIntegral (cgxHom_ne_zero (R := ℚ))).mp hin).2
  have hne1 : hφ.nakayamaAut ≠ 1 := fun h1 ↦ hnot_in (h1 ▸ (TauCeti.innerAlgAut _ _).one_mem)
  have hsq1 : hφ.nakayamaAut ^ 2 = 1 := by
    apply AlgEquiv.coe_toAlgHom_injective; apply algHom_ext
    · change hφ.nakayamaAut (hφ.nakayamaAut g) = g
      rw [nakayamaAut_cgxHom_g, map_neg, nakayamaAut_cgxHom_g, neg_neg]
    · change hφ.nakayamaAut (hφ.nakayamaAut x) = x
      rw [nakayamaAut_cgxHom_x, map_neg, nakayamaAut_cgxHom_x, neg_neg]
  have hnosym : ¬ ∃ ψ : SweedlerFour ℚ →ₗ[ℚ] ℚ, ψ.IsSymmetricFrobeniusFunctional := by
    rw [exists_isSymmetricFrobeniusFunctional_iff_inner_and_isUnimodular]
    exact fun h ↦ SweedlerFour.not_isUnimodular two_ne_zero h.2
  have hs4 : ∀ h : SweedlerFour ℚ, antipode ℚ (antipode ℚ (antipode ℚ (antipode ℚ h))) = h :=
    fun h ↦ LinearMap.congr_fun (linearMap_ext (by simp) (by simp) (by simp) (by simp) :
      (antipode ℚ).comp ((antipode ℚ).comp ((antipode ℚ).comp (antipode ℚ))) =
        (LinearMap.id : SweedlerFour ℚ →ₗ[ℚ] SweedlerFour ℚ)) h
  exact ⟨inferInstance, modularElem_eq_g, modularElem_eq_g (k := ℚ) ▸ hgne,
    cgxHom_isLeftInvariantIntegral, cgxHom_ne_zero,
    ⟨nakayamaAut_isLeftInvariantIntegral cgxHom_isLeftInvariantIntegral cgxHom_ne_zero,
      hne1, hnot_in, hsq1, hsq1 ▸ (TauCeti.innerAlgAut _ _).one_mem⟩,
    hnosym, hs4⟩

end SweedlerFour

/-- Positive `[Nontrivial]` unimodular and symmetric witness on
`MonoidAlgebra ℚ (Multiplicative (ZMod 2))`. -/
theorem monoidAlgebra_zmod2_radford_witness_rat :
    Nontrivial (MonoidAlgebra ℚ (Multiplicative (ZMod 2))) ∧
      Bialgebra.IsUnimodular ℚ (MonoidAlgebra ℚ (Multiplicative (ZMod 2))) ∧
      modularElem ℚ (MonoidAlgebra ℚ (Multiplicative (ZMod 2))) = 1 ∧
      antipodeSqAlgEquiv ℚ (bijective_antipode_of_finiteDimensional (k := ℚ)
        (H := MonoidAlgebra ℚ (Multiplicative (ZMod 2)))) = 1 ∧
      (let φ : MonoidAlgebra ℚ (Multiplicative (ZMod 2)) →ₗ[ℚ] ℚ :=
         (MonoidAlgebra.basis (Multiplicative (ZMod 2)) ℚ).coord 1
       ∃ (hφL : φ.IsLeftInvariantIntegral) (hφ0 : φ ≠ 0),
         (hφL.isFrobeniusFunctional hφ0).nakayamaAut = 1 ∧
           (hφL.isFrobeniusFunctional hφ0).nakayamaAut ∈
             TauCeti.innerAlgAut ℚ (MonoidAlgebra ℚ (Multiplicative (ZMod 2)))) ∧
      orderOf (QuotientGroup.mk
        (antipodeSqAlgEquiv ℚ (bijective_antipode_of_finiteDimensional (k := ℚ)
          (H := MonoidAlgebra ℚ (Multiplicative (ZMod 2))))) :
          TauCeti.OuterAlgAut ℚ (MonoidAlgebra ℚ (Multiplicative (ZMod 2)))) ∣ 2 ∧
      (∀ h : MonoidAlgebra ℚ (Multiplicative (ZMod 2)),
        antipode ℚ (antipode ℚ (antipode ℚ (antipode ℚ h))) = h) := by
  let H := MonoidAlgebra ℚ (Multiplicative (ZMod 2))
  let φ : H →ₗ[ℚ] ℚ := (MonoidAlgebra.basis (Multiplicative (ZMod 2)) ℚ).coord 1
  have hφL : φ.IsLeftInvariantIntegral :=
    LinearMap.isLeftInvariantIntegral_iff.mpr <|
      (TauCeti.isLeftCointegral_def φ).mp TauCeti.isLeftCointegral_monoidAlgebra_coord_one
  have hφ0 : φ ≠ 0 := fun h0 ↦ by
    have h1 := LinearMap.congr_fun h0 (MonoidAlgebra.basis (Multiplicative (ZMod 2)) ℚ 1)
    simp only [φ, Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_eq_same,
      LinearMap.zero_apply, one_ne_zero] at h1
  have hS2_lin : (antipode ℚ : H →ₗ[ℚ] H).comp (antipode ℚ) = LinearMap.id := by
    apply (MonoidAlgebra.basis (Multiplicative (ZMod 2)) ℚ).ext; intro g
    simp [MonoidAlgebra.basis_apply]
  have hS2 : antipodeSqAlgEquiv ℚ
      (bijective_antipode_of_finiteDimensional (k := ℚ) (H := H)) = 1 :=
    AlgEquiv.ext fun h ↦ LinearMap.congr_fun hS2_lin h
  have hnak : (hφL.isFrobeniusFunctional hφ0).nakayamaAut = 1 := by
    rw [nakayamaAut_isLeftInvariantIntegral hφL hφ0, hS2, one_mul,
      isUnimodular_iff_modularChar_eq_counitAlgHom.mp
        (inferInstance : Bialgebra.IsUnimodular ℚ H),
      algHomCompAntipode_counitAlgHom, convLeftActAlgEquiv_counitAlgHom]
  have hnak_in : (hφL.isFrobeniusFunctional hφ0).nakayamaAut ∈ TauCeti.innerAlgAut ℚ H := by
    rw [hnak]; exact (TauCeti.innerAlgAut ℚ H).one_mem
  have hs4 : ∀ h : H, antipode ℚ (antipode ℚ (antipode ℚ (antipode ℚ h))) = h := fun h ↦ by
    have h2 (x : H) : antipode ℚ (antipode ℚ x) = x := LinearMap.congr_fun hS2_lin x
    rw [h2, h2]
  exact ⟨inferInstance, inferInstance, modularElem_eq_one_of_isCocomm, hS2,
    ⟨hφL, hφ0, hnak, hnak_in⟩, orderOf_outerAlgAut_antipodeSq_dvd_two, hs4⟩

end HopfAlgebra
