module

public import PaperLib.RingTheory.MvPowerSeries.Ideal
public import PaperLib.RingTheory.Polynomial.Armendariz
public import Mathlib.RingTheory.PowerSeries.Basic

import PaperLib.RingTheory.PowerSeries.Jacobson
import Mathlib.RingTheory.PowerSeries.NoZeroDivisors

/-!
# Power-Series Armendariz Semirings, Reducedness, and Annihilator Correspondences

For an associative unital semiring `R`, `R` is *power-series Armendariz*
(`Ring.IsPowerSeriesArmendariz R`) if `f * g = 0` in `R⟦X⟧` forces
`PowerSeries.coeff i f * PowerSeries.coeff j g = 0` for all `i j : ℕ`. Following Rege and Chabert
(1997) and Kim and Lee (2000), this module develops:

1. **Definition and zero-divisor instances (`Ring.IsPowerSeriesArmendariz`)**: coefficientwise
   product equivalence `f * g = 0 ↔ ∀ i j : ℕ, coeff i f * coeff j g = 0` in `R⟦X⟧`, plus instances
   for `NoZeroDivisors` and `Subsingleton` semirings.
2. **Polynomial bridge, central idempotents, and permanence**: bridge to `Ring.IsArmendariz R` and
   `Ring.IsArmendariz R[X]`, centrality of idempotents and univariate power-series idempotent
   rigidity (`PowerSeries.isIdempotentElem_iff_of_isPowerSeriesArmendariz`), injective pullback,
   ring-isomorphism invariance, subsemiring/subring inheritance, binary and indexed product
   equivalences (`Prod.isPowerSeriesArmendariz_iff`, `Pi.isPowerSeriesArmendariz_iff`), and
   opposite-semiring duality (`PowerSeries.opRingEquiv`, `MulOpposite.isPowerSeriesArmendariz_iff`).
3. **Reduced semirings and formal power series reducedness**: strong induction on `i + j` proving
   `Ring.isPowerSeriesArmendariz_of_isReduced` over arbitrary reduced semirings, the univariate
   characterization `PowerSeries.isReduced_iff : IsReduced R⟦X⟧ ↔ IsReduced R`, and the multivariate
   commutative characterization `MvPowerSeries.isReduced_iff` together with
   `MvPowerSeries.isPowerSeriesArmendariz_of_isReduced`.
4. **Kim--Lee annihilator equivalence and Rege--Chabert dual-number dichotomy**: `List.TFAE`
   annihilator equivalences (`Ring.isPowerSeriesArmendariz_annihilator_tfae`,
   `Ring.isPowerSeriesArmendariz_comm_tfae`), `DualNumber.instIsPowerSeriesArmendariz` over integral
   domains, and concrete `[Nontrivial]` separation witnesses on `DualNumber ℤ`,
   `DualNumber (ZMod 4)`, and `Matrix (Fin 2) (Fin 2) R`.

## Main declarations

* `Ring.IsPowerSeriesArmendariz`, `Ring.isPowerSeriesArmendariz_def`,
  `Ring.isPowerSeriesArmendariz_iff`, `PowerSeries.mul_eq_zero_of_coeff_mul_eq_zero`,
  `PowerSeries.mul_eq_zero_iff_coeff_mul_eq_zero`,
  `Ring.instIsPowerSeriesArmendarizOfNoZeroDivisors`,
  `Ring.instIsPowerSeriesArmendarizOfSubsingleton`.
* `Ring.IsPowerSeriesArmendariz.isArmendariz`, `Polynomial.isArmendariz_of_isPowerSeriesArmendariz`,
  `IsIdempotentElem.commute_of_isPowerSeriesArmendariz`,
  `IsIdempotentElem.mem_center_of_isPowerSeriesArmendariz`,
  `MvPowerSeries.isIdempotentElem_iff_of_isPowerSeriesArmendariz`,
  `PowerSeries.isIdempotentElem_iff_of_isPowerSeriesArmendariz`,
  `Ring.IsPowerSeriesArmendariz.of_injective`, `RingEquiv.isPowerSeriesArmendariz_iff`,
  `Subsemiring.instIsPowerSeriesArmendariz`, `Subring.instIsPowerSeriesArmendariz`,
  `Prod.isPowerSeriesArmendariz_iff`, `Pi.isPowerSeriesArmendariz_iff`, `PowerSeries.opRingEquiv`,
  `MulOpposite.isPowerSeriesArmendariz_iff`.
* `Ring.isPowerSeriesArmendariz_of_isReduced`, `PowerSeries.instIsReduced`,
  `PowerSeries.isReduced_iff`, `MvPowerSeries.instIsReducedOfIsReduced`,
  `MvPowerSeries.isReduced_iff`, `MvPowerSeries.isPowerSeriesArmendariz_of_isReduced`.
* `Ring.isPowerSeriesArmendariz_annihilator_tfae`, `PowerSeries.span_range_coeff_mul_eq_bot_iff`,
  `Ring.isPowerSeriesArmendariz_comm_tfae`, `DualNumber.instIsPowerSeriesArmendariz`,
  `DualNumber.isPowerSeriesArmendariz_and_not_isReduced_int`,
  `DualNumber.not_isPowerSeriesArmendariz_zmod_four`, `Matrix.not_isPowerSeriesArmendariz_fin_two`.
-/

@[expose] public section

open Polynomial PowerSeries

/-! ### 1. Definition and Elementary Instances -/

namespace Ring

/-- An associative unital semiring `R` is *power-series Armendariz* if whenever two formal power
series `f, g : R⟦X⟧` satisfy `f * g = 0`, every pair of coefficients satisfies
`PowerSeries.coeff i f * PowerSeries.coeff j g = 0`. -/
class IsPowerSeriesArmendariz (R : Type*) [Semiring R] : Prop where
  /-- Pairwise vanishing of coefficients of orthogonal formal power series in `R⟦X⟧`. -/
  coeff_mul_eq_zero :
    ∀ ⦃f g : R⟦X⟧⦄, f * g = 0 → ∀ i j : ℕ, PowerSeries.coeff i f * PowerSeries.coeff j g = 0

section BasicAPI

variable {R : Type*} [Semiring R]

/-- Untyped definitional characterization of `Ring.IsPowerSeriesArmendariz`. -/
theorem isPowerSeriesArmendariz_def :
    Ring.IsPowerSeriesArmendariz R ↔
      ∀ ⦃f g : R⟦X⟧⦄, f * g = 0 → ∀ i j : ℕ, PowerSeries.coeff i f * PowerSeries.coeff j g = 0 :=
  ⟨fun h ↦ h.coeff_mul_eq_zero, fun h ↦ ⟨h⟩⟩

/-- Characterization of `Ring.IsPowerSeriesArmendariz` with explicit power-series binders. -/
@[grind =]
theorem isPowerSeriesArmendariz_iff :
    Ring.IsPowerSeriesArmendariz R ↔
      ∀ f g : R⟦X⟧, f * g = 0 → ∀ i j : ℕ, PowerSeries.coeff i f * PowerSeries.coeff j g = 0 :=
  ⟨fun h f g hfg ↦ @IsPowerSeriesArmendariz.coeff_mul_eq_zero R _ h f g hfg,
    fun h ↦ ⟨fun {_ _} hfg ↦ h _ _ hfg⟩⟩

end BasicAPI

end Ring

namespace PowerSeries

section Semiring

variable {R : Type*} [Semiring R]

/-- In any semiring `R`, pairwise vanishing `coeff i f * coeff j g = 0` for all `i j : ℕ` forces
`f * g = 0` in `R⟦X⟧`. -/
theorem mul_eq_zero_of_coeff_mul_eq_zero {f g : R⟦X⟧}
    (h : ∀ i j : ℕ, coeff i f * coeff j g = 0) : f * g = 0 := by
  ext n
  rw [coeff_mul, map_zero]
  exact Finset.sum_eq_zero fun x _ ↦ h x.1 x.2

/-- Over a power-series Armendariz semiring `R`, two formal power series `f, g : R⟦X⟧` satisfy
`f * g = 0` if and only if `coeff i f * coeff j g = 0` for all `i j : ℕ`. -/
theorem mul_eq_zero_iff_coeff_mul_eq_zero [Ring.IsPowerSeriesArmendariz R] {f g : R⟦X⟧} :
    f * g = 0 ↔ ∀ i j : ℕ, coeff i f * coeff j g = 0 :=
  ⟨fun hfg ↦ Ring.IsPowerSeriesArmendariz.coeff_mul_eq_zero hfg, mul_eq_zero_of_coeff_mul_eq_zero⟩

end Semiring

end PowerSeries

namespace Ring

/-- Every semiring without nonzero zero divisors (in particular, every domain and every division
ring) is power-series Armendariz. -/
instance instIsPowerSeriesArmendarizOfNoZeroDivisors {R : Type*} [Semiring R] [NoZeroDivisors R] :
    Ring.IsPowerSeriesArmendariz R where
  coeff_mul_eq_zero {f g} hfg i j := by
    rcases mul_eq_zero.mp hfg with rfl | rfl
    · rw [map_zero, zero_mul]
    · rw [map_zero, mul_zero]

/-- Every subsingleton semiring is trivially power-series Armendariz. -/
instance instIsPowerSeriesArmendarizOfSubsingleton {R : Type*} [Semiring R] [Subsingleton R] :
    Ring.IsPowerSeriesArmendariz R where
  coeff_mul_eq_zero {_ _} _ _ _ := Subsingleton.elim _ _

end Ring

/-! ### 2. Polynomial Bridge, Central Idempotents, and Structural Permanence -/

section PolynomialBridgeAndIdempotents

/-- Every power-series Armendariz semiring `R` is polynomial Armendariz (`Ring.IsArmendariz R`),
via the canonical coefficient-preserving semiring embedding `R[X] →+* R⟦X⟧`. -/
theorem Ring.IsPowerSeriesArmendariz.isArmendariz {R : Type*} [Semiring R]
    [Ring.IsPowerSeriesArmendariz R] : Ring.IsArmendariz R where
  coeff_mul_eq_zero {f g} hfg i j := by
    have hps : (f : R⟦X⟧) * (g : R⟦X⟧) = 0 := by
      rw [← Polynomial.coe_mul, hfg, Polynomial.coe_zero]
    simpa only [Polynomial.coeff_coe] using
      Ring.IsPowerSeriesArmendariz.coeff_mul_eq_zero hps i j

/-- If `R` is a power-series Armendariz semiring, then the univariate polynomial semiring `R[X]`
is polynomial Armendariz (`Ring.IsArmendariz R[X]`). -/
theorem Polynomial.isArmendariz_of_isPowerSeriesArmendariz {R : Type*} [Semiring R]
    [Ring.IsPowerSeriesArmendariz R] : Ring.IsArmendariz R[X] := by
  have : Ring.IsArmendariz R := Ring.IsPowerSeriesArmendariz.isArmendariz
  infer_instance

/-- In a power-series Armendariz ring `R`, every idempotent element `e * e = e` commutes with
every element `r : R`. -/
theorem IsIdempotentElem.commute_of_isPowerSeriesArmendariz {R : Type*} [Ring R]
    [Ring.IsPowerSeriesArmendariz R] {e : R} (he : IsIdempotentElem e) (r : R) : Commute e r := by
  have : Ring.IsArmendariz R := Ring.IsPowerSeriesArmendariz.isArmendariz
  exact he.commute_of_isArmendariz r

/-- Every idempotent element in a power-series Armendariz ring belongs to `Subring.center R`. -/
theorem IsIdempotentElem.mem_center_of_isPowerSeriesArmendariz {R : Type*} [Ring R]
    [Ring.IsPowerSeriesArmendariz R] {e : R} (he : IsIdempotentElem e) :
    e ∈ Subring.center R :=
  Subring.mem_center_iff.mpr fun r ↦ (he.commute_of_isPowerSeriesArmendariz r).symm

/-- `Subsemiring.center` form of `IsIdempotentElem.mem_center_of_isPowerSeriesArmendariz`. -/
theorem IsIdempotentElem.mem_subsemiringCenter_of_isPowerSeriesArmendariz {R : Type*} [Ring R]
    [Ring.IsPowerSeriesArmendariz R] {e : R} (he : IsIdempotentElem e) :
    e ∈ Subsemiring.center R :=
  Subsemiring.mem_center_iff.mpr fun r ↦ (he.commute_of_isPowerSeriesArmendariz r).symm

/-- Over a power-series Armendariz ring `R` and any variable index type `σ`, a multivariate formal
power series `f : MvPowerSeries σ R` is idempotent if and only if its constant coefficient
`constantCoeff f` is idempotent and `f = C (constantCoeff f)`. -/
theorem MvPowerSeries.isIdempotentElem_iff_of_isPowerSeriesArmendariz {σ R : Type*} [Ring R]
    [Ring.IsPowerSeriesArmendariz R] {f : MvPowerSeries σ R} :
    IsIdempotentElem f ↔
      IsIdempotentElem (MvPowerSeries.constantCoeff f) ∧
        f = MvPowerSeries.C (MvPowerSeries.constantCoeff f) :=
  MvPowerSeries.isIdempotentElem_iff_of_mem_center
    fun _ he ↦ he.mem_center_of_isPowerSeriesArmendariz

/-- Over a power-series Armendariz ring `R`, a formal power series `f : R⟦X⟧` is idempotent if and
only if its constant coefficient `constantCoeff f` is idempotent and `f = C (constantCoeff f)`. -/
theorem PowerSeries.isIdempotentElem_iff_of_isPowerSeriesArmendariz {R : Type*} [Ring R]
    [Ring.IsPowerSeriesArmendariz R] {f : R⟦X⟧} :
    IsIdempotentElem f ↔
      IsIdempotentElem (PowerSeries.constantCoeff f) ∧
        f = PowerSeries.C (PowerSeries.constantCoeff f) :=
  PowerSeries.isIdempotentElem_iff_of_mem_center
    fun _ he ↦ he.mem_center_of_isPowerSeriesArmendariz

/-- Over a power-series Armendariz ring `R`, every idempotent formal power series `f : R⟦X⟧` has
the form `C e` for a central idempotent `e ∈ Subring.center R`. -/
theorem PowerSeries.exists_central_idempotent_eq_C_of_isPowerSeriesArmendariz {R : Type*} [Ring R]
    [Ring.IsPowerSeriesArmendariz R] {f : R⟦X⟧} (hf : IsIdempotentElem f) :
    ∃ e : R, IsIdempotentElem e ∧ e ∈ Subring.center R ∧ f = PowerSeries.C e := by
  obtain ⟨he, hfeq⟩ :=
    (PowerSeries.isIdempotentElem_iff_of_isPowerSeriesArmendariz (f := f)).mp hf
  exact ⟨PowerSeries.constantCoeff f, he, he.mem_center_of_isPowerSeriesArmendariz, hfeq⟩

end PolynomialBridgeAndIdempotents

section Permanence

/-- **Injective Pullback**: if `φ : S → R` is an injective semiring homomorphism and `R` is
power-series Armendariz, then `S` is power-series Armendariz. -/
theorem Ring.IsPowerSeriesArmendariz.of_injective {S R F : Type*} [Semiring S] [Semiring R]
    [FunLike F S R] [RingHomClass F S R] [Ring.IsPowerSeriesArmendariz R] (φ : F)
    (hφ : Function.Injective φ) : Ring.IsPowerSeriesArmendariz S where
  coeff_mul_eq_zero {f g} hfg i j := by
    let ψ : S →+* R := φ
    have hmap : f.map ψ * g.map ψ = 0 := by
      rw [← map_mul, hfg, map_zero]
    have hij := Ring.IsPowerSeriesArmendariz.coeff_mul_eq_zero hmap i j
    rw [PowerSeries.coeff_map, PowerSeries.coeff_map, ← map_mul] at hij
    exact hφ (hij.trans (map_zero ψ).symm)

/-- Semiring isomorphisms preserve and reflect `Ring.IsPowerSeriesArmendariz`. -/
theorem RingEquiv.isPowerSeriesArmendariz_iff {S R : Type*} [Semiring S] [Semiring R]
    (e : S ≃+* R) : Ring.IsPowerSeriesArmendariz S ↔ Ring.IsPowerSeriesArmendariz R :=
  ⟨fun _ ↦ Ring.IsPowerSeriesArmendariz.of_injective e.symm e.symm.injective,
    fun _ ↦ Ring.IsPowerSeriesArmendariz.of_injective e e.injective⟩

namespace Subsemiring

/-- Every subsemiring of a power-series Armendariz semiring is power-series Armendariz. -/
instance instIsPowerSeriesArmendariz {R : Type*} [Semiring R]
    [Ring.IsPowerSeriesArmendariz R] (S : Subsemiring R) : Ring.IsPowerSeriesArmendariz S :=
  Ring.IsPowerSeriesArmendariz.of_injective S.subtype Subtype.val_injective

end Subsemiring

namespace Subring

/-- Every subring of a power-series Armendariz ring is power-series Armendariz. -/
instance instIsPowerSeriesArmendariz {R : Type*} [Ring R]
    [Ring.IsPowerSeriesArmendariz R] (S : Subring R) : Ring.IsPowerSeriesArmendariz S :=
  Ring.IsPowerSeriesArmendariz.of_injective S.subtype Subtype.val_injective

end Subring

namespace Ring

/-- Binary direct products of power-series Armendariz semirings are power-series Armendariz. -/
instance instIsPowerSeriesArmendarizProd {R₁ R₂ : Type*} [Semiring R₁] [Semiring R₂]
    [Ring.IsPowerSeriesArmendariz R₁] [Ring.IsPowerSeriesArmendariz R₂] :
    Ring.IsPowerSeriesArmendariz (R₁ × R₂) where
  coeff_mul_eq_zero {f g} hfg i j := by
    let π₁ : R₁ × R₂ →+* R₁ := RingHom.fst R₁ R₂
    let π₂ : R₁ × R₂ →+* R₂ := RingHom.snd R₁ R₂
    have h₁ : f.map π₁ * g.map π₁ = 0 := by rw [← map_mul, hfg, map_zero]
    have h₂ : f.map π₂ * g.map π₂ = 0 := by rw [← map_mul, hfg, map_zero]
    have hij₁ := Ring.IsPowerSeriesArmendariz.coeff_mul_eq_zero h₁ i j
    have hij₂ := Ring.IsPowerSeriesArmendariz.coeff_mul_eq_zero h₂ i j
    rw [PowerSeries.coeff_map, PowerSeries.coeff_map] at hij₁ hij₂
    exact Prod.ext hij₁ hij₂

end Ring

private theorem isPowerSeriesArmendariz_fst_of_prod {R₁ R₂ : Type*} [Semiring R₁] [Semiring R₂]
    (h : Ring.IsPowerSeriesArmendariz (R₁ × R₂)) : Ring.IsPowerSeriesArmendariz R₁ where
  coeff_mul_eq_zero {f g} hfg i j := by
    let F : (R₁ × R₂)⟦X⟧ := PowerSeries.mk fun n ↦ (PowerSeries.coeff n f, 0)
    let G : (R₁ × R₂)⟦X⟧ := PowerSeries.mk fun n ↦ (PowerSeries.coeff n g, 0)
    have hFG : F * G = 0 := by
      ext n
      · rw [map_zero, Prod.fst_zero, PowerSeries.coeff_mul, Prod.fst_sum]
        simp only [F, G, PowerSeries.coeff_mk, Prod.fst_mul, ← PowerSeries.coeff_mul, hfg, map_zero]
      · rw [map_zero, Prod.snd_zero, PowerSeries.coeff_mul, Prod.snd_sum]
        exact Finset.sum_eq_zero fun x _ ↦ by simp [F, G]
    have hij := h.coeff_mul_eq_zero hFG i j
    simp only [F, G, PowerSeries.coeff_mk] at hij
    exact (Prod.ext_iff.mp hij).1

/-- A binary direct product `R₁ × R₂` of semirings is power-series Armendariz if and only if both
`R₁` and `R₂` are power-series Armendariz. -/
@[simp, grind =]
theorem Prod.isPowerSeriesArmendariz_iff {R₁ R₂ : Type*} [Semiring R₁] [Semiring R₂] :
    Ring.IsPowerSeriesArmendariz (R₁ × R₂) ↔
      Ring.IsPowerSeriesArmendariz R₁ ∧ Ring.IsPowerSeriesArmendariz R₂ :=
  ⟨fun h ↦
      ⟨isPowerSeriesArmendariz_fst_of_prod h,
        isPowerSeriesArmendariz_fst_of_prod
          ((RingEquiv.prodComm : R₁ × R₂ ≃+* R₂ × R₁).isPowerSeriesArmendariz_iff.mp h)⟩,
    fun ⟨_, _⟩ ↦ inferInstance⟩

namespace Ring

/-- Arbitrary indexed products `∀ ι, R ι` of power-series Armendariz semirings are power-series
Armendariz. -/
instance instIsPowerSeriesArmendarizPi {I : Type*} {R : I → Type*} [∀ ι, Semiring (R ι)]
    [∀ ι, Ring.IsPowerSeriesArmendariz (R ι)] : Ring.IsPowerSeriesArmendariz (∀ ι, R ι) where
  coeff_mul_eq_zero {f g} hfg i j := funext fun ι ↦ by
    have hι : f.map (Pi.evalRingHom R ι) * g.map (Pi.evalRingHom R ι) = 0 := by
      rw [← map_mul, hfg, map_zero]
    have hij := Ring.IsPowerSeriesArmendariz.coeff_mul_eq_zero hι i j
    rw [PowerSeries.coeff_map, PowerSeries.coeff_map, Pi.evalRingHom_apply,
      Pi.evalRingHom_apply] at hij
    exact hij

end Ring

/-- An indexed direct product `∀ ι, R ι` of semirings is power-series Armendariz if and only if
every factor `R ι` is power-series Armendariz. -/
@[simp]
theorem Pi.isPowerSeriesArmendariz_iff {I : Type*} {R : I → Type*} [∀ ι, Semiring (R ι)] :
    Ring.IsPowerSeriesArmendariz (∀ ι, R ι) ↔ ∀ ι, Ring.IsPowerSeriesArmendariz (R ι) := by
  classical
  refine ⟨fun h ι ↦ ⟨fun {f g} hfg i j ↦ ?_⟩, fun _ ↦ inferInstance⟩
  let singleSeries : (R ι)⟦X⟧ → (∀ k, R k)⟦X⟧ :=
    fun p ↦ PowerSeries.mk fun n ↦ Pi.single ι (PowerSeries.coeff n p)
  have hFG : singleSeries f * singleSeries g = 0 := by
    ext m k
    rw [map_zero, Pi.zero_apply, PowerSeries.coeff_mul]
    change (Pi.evalRingHom R k) (∑ x ∈ Finset.antidiagonal m,
      PowerSeries.coeff x.1 (singleSeries f) * PowerSeries.coeff x.2 (singleSeries g)) = 0
    rw [map_sum]
    by_cases hk : k = ι
    · subst hk
      simp only [singleSeries, Pi.evalRingHom_apply, PowerSeries.coeff_mk, Pi.mul_apply,
        Pi.single_eq_same, ← PowerSeries.coeff_mul, hfg, map_zero]
    · exact Finset.sum_eq_zero fun x _ ↦ by
        simp only [singleSeries, Pi.evalRingHom_apply, PowerSeries.coeff_mk, Pi.mul_apply,
          Pi.single_eq_of_ne hk, zero_mul]
  have hij := congr_fun (h.coeff_mul_eq_zero hFG i j) ι
  simpa only [singleSeries, PowerSeries.coeff_mk, Pi.mul_apply, Pi.single_eq_same,
    Pi.zero_apply] using hij

end Permanence

namespace PowerSeries

section Opposite

open MulOpposite

variable (R : Type*) [Semiring R]

/-- Canonical semiring isomorphism `(R⟦X⟧)ᵐᵒᵖ ≃+* Rᵐᵒᵖ⟦X⟧` acting coefficientwise via
`MulOpposite.op`, specializing `MvPowerSeries.mulOppositeRingEquiv`. -/
def opRingEquiv : R⟦X⟧ᵐᵒᵖ ≃+* Rᵐᵒᵖ⟦X⟧ :=
  MvPowerSeries.mulOppositeRingEquiv Unit R

/-- Unfolding equation for `PowerSeries.opRingEquiv`. -/
theorem opRingEquiv_def :
    opRingEquiv R = MvPowerSeries.mulOppositeRingEquiv Unit R := rfl

variable {R}

/-- Coefficient extraction through `PowerSeries.opRingEquiv`. -/
theorem coeff_opRingEquiv (p : R⟦X⟧ᵐᵒᵖ) (n : ℕ) :
    coeff n (opRingEquiv R p) = op (coeff n (unop p)) :=
  MvPowerSeries.coeff_mulOppositeRingEquiv (Finsupp.single () n) p

/-- Coefficient extraction through `(PowerSeries.opRingEquiv R).symm`. -/
theorem coeff_opRingEquiv_symm (q : Rᵐᵒᵖ⟦X⟧) (n : ℕ) :
    coeff n (unop ((opRingEquiv R).symm q)) = unop (coeff n q) :=
  MvPowerSeries.coeff_unop_mulOppositeRingEquiv_symm (Finsupp.single () n) q

/-- Explicit formula for `PowerSeries.opRingEquiv R` via `PowerSeries.mk`. -/
@[simp, grind =]
theorem opRingEquiv_apply (p : R⟦X⟧ᵐᵒᵖ) :
    opRingEquiv R p = mk fun n ↦ op (coeff n (unop p)) :=
  PowerSeries.ext fun n ↦ by rw [coeff_opRingEquiv, coeff_mk]

/-- Explicit formula for `(PowerSeries.opRingEquiv R).symm` via `PowerSeries.mk`. -/
@[simp, grind =]
theorem opRingEquiv_symm_apply (q : Rᵐᵒᵖ⟦X⟧) :
    (opRingEquiv R).symm q = op (mk fun n ↦ unop (coeff n q)) :=
  unop_injective <| PowerSeries.ext fun n ↦ by rw [coeff_opRingEquiv_symm, unop_op, coeff_mk]

/-- Evaluating `PowerSeries.opRingEquiv R` on `MulOpposite.op f`. -/
theorem opRingEquiv_op (f : R⟦X⟧) :
    opRingEquiv R (op f) = mk fun n ↦ op (coeff n f) :=
  opRingEquiv_apply (op f)

/-- `PowerSeries.opRingEquiv` sends `op (C a)` to `C (op a)`. -/
theorem opRingEquiv_op_C (a : R) : opRingEquiv R (op (C a)) = C (op a) :=
  MvPowerSeries.mulOppositeRingEquiv_op_C a

/-- `PowerSeries.opRingEquiv` sends `op X` to `X`. -/
theorem opRingEquiv_op_X : opRingEquiv R (op (X : R⟦X⟧)) = X :=
  MvPowerSeries.mulOppositeRingEquiv_op_X ()

end Opposite

end PowerSeries

section OppositeArmendariz

namespace Ring

/-- If `R` is a power-series Armendariz semiring, then its opposite semiring `Rᵐᵒᵖ` is
power-series Armendariz. -/
instance instIsPowerSeriesArmendarizMulOpposite {R : Type*} [Semiring R]
    [Ring.IsPowerSeriesArmendariz R] : Ring.IsPowerSeriesArmendariz Rᵐᵒᵖ where
  coeff_mul_eq_zero {F G} hFG i j := by
    let e := PowerSeries.opRingEquiv R
    let f : R⟦X⟧ := MulOpposite.unop (e.symm F)
    let g : R⟦X⟧ := MulOpposite.unop (e.symm G)
    have hF : e (MulOpposite.op f) = F := by
      simp only [f, MulOpposite.op_unop, e.apply_symm_apply]
    have hG : e (MulOpposite.op g) = G := by
      simp only [g, MulOpposite.op_unop, e.apply_symm_apply]
    have hgf : g * f = 0 := by
      apply MulOpposite.op_injective
      apply e.injective
      rw [MulOpposite.op_mul, map_mul, hF, hG, hFG, MulOpposite.op_zero, map_zero]
    have hji : PowerSeries.coeff j g * PowerSeries.coeff i f = 0 :=
      Ring.IsPowerSeriesArmendariz.coeff_mul_eq_zero hgf j i
    have hFi : PowerSeries.coeff i F = MulOpposite.op (PowerSeries.coeff i f) := by
      rw [← hF]; exact PowerSeries.coeff_opRingEquiv (MulOpposite.op f) i
    have hGj : PowerSeries.coeff j G = MulOpposite.op (PowerSeries.coeff j g) := by
      rw [← hG]; exact PowerSeries.coeff_opRingEquiv (MulOpposite.op g) j
    rw [hFi, hGj, ← MulOpposite.op_mul, hji, MulOpposite.op_zero]

end Ring

/-- **Opposite Duality**: the opposite semiring `Rᵐᵒᵖ` is power-series Armendariz if and only if
`R` is power-series Armendariz. -/
@[simp]
theorem MulOpposite.isPowerSeriesArmendariz_iff {R : Type*} [Semiring R] :
    Ring.IsPowerSeriesArmendariz Rᵐᵒᵖ ↔ Ring.IsPowerSeriesArmendariz R :=
  ⟨fun _ ↦ (RingEquiv.opOp R).isPowerSeriesArmendariz_iff.mpr inferInstance,
    fun _ ↦ inferInstance⟩

end OppositeArmendariz

/-! ### 3. Reduced Semirings and Reducedness of Formal Power Series -/

section ReducedPowerSeries

/-- **Reduced Semirings Are Power-Series Armendariz**: every reduced associative unital semiring
`R` (without assuming commutativity or negation) is power-series Armendariz, proved by strong
induction on `i + j` using reversibility (`Ring.IsReversible`) and semicommutativity
(`Ring.IsSemicommutative`) of reduced semirings. -/
theorem Ring.isPowerSeriesArmendariz_of_isReduced (R : Type*) [Semiring R] [IsReduced R] :
    Ring.IsPowerSeriesArmendariz R where
  coeff_mul_eq_zero {f g} hfg i j := by
    have key : ∀ s : ℕ, ∀ u v : ℕ, u + v = s →
        PowerSeries.coeff u f * PowerSeries.coeff v g = 0 := by
      intro s
      induction s using Nat.strong_induction_on with
      | ind s ih =>
        intro u v huv
        have hcoeff : ∑ p ∈ Finset.antidiagonal s,
            PowerSeries.coeff p.1 f * PowerSeries.coeff p.2 g = 0 := by
          simpa only [PowerSeries.coeff_mul, map_zero] using congr_arg (PowerSeries.coeff s) hfg
        have hmul :
            (PowerSeries.coeff u f * PowerSeries.coeff v g) *
              ∑ p ∈ Finset.antidiagonal s,
                PowerSeries.coeff p.1 f * PowerSeries.coeff p.2 g = 0 := by
          rw [hcoeff, mul_zero]
        rw [Finset.mul_sum, Finset.sum_eq_single (u, v)] at hmul
        · exact IsReduced.eq_zero _ ⟨2, by rw [sq, hmul]⟩
        · intro p hp hne
          have hpsum : p.1 + p.2 = s := Finset.mem_antidiagonal.mp hp
          rcases lt_trichotomy p.1 u with hlt | heq | hgt
          · have huv' : PowerSeries.coeff p.1 f * PowerSeries.coeff v g = 0 :=
              ih (p.1 + v) (by omega) p.1 v rfl
            have hrev : PowerSeries.coeff v g * PowerSeries.coeff p.1 f = 0 :=
              Ring.IsReversible.mul_zero_comm huv'
            calc (PowerSeries.coeff u f * PowerSeries.coeff v g) *
                  (PowerSeries.coeff p.1 f * PowerSeries.coeff p.2 g)
              _ = PowerSeries.coeff u f *
                    (PowerSeries.coeff v g * PowerSeries.coeff p.1 f) *
                    PowerSeries.coeff p.2 g := by simp only [mul_assoc]
              _ = 0 := by rw [hrev, mul_zero, zero_mul]
          · exfalso; apply hne; ext <;> omega
          · have huv' : PowerSeries.coeff u f * PowerSeries.coeff p.2 g = 0 :=
              ih (u + p.2) (by omega) u p.2 rfl
            have hins :
                PowerSeries.coeff u f *
                  (PowerSeries.coeff v g * PowerSeries.coeff p.1 f) *
                  PowerSeries.coeff p.2 g = 0 :=
              Ring.IsSemicommutative.mul_zero_insert huv'
                (PowerSeries.coeff v g * PowerSeries.coeff p.1 f)
            simpa only [mul_assoc] using hins
        · intro hmem
          exact absurd (Finset.mem_antidiagonal.mpr huv) hmem
    exact key (i + j) i j rfl

namespace Ring

/-- Every reduced associative unital semiring is power-series Armendariz. -/
instance instIsPowerSeriesArmendarizOfIsReduced {R : Type*} [Semiring R] [IsReduced R] :
    Ring.IsPowerSeriesArmendariz R :=
  Ring.isPowerSeriesArmendariz_of_isReduced R

end Ring

namespace PowerSeries

/-- Over any reduced associative unital semiring `R` (not assumed commutative), the univariate
formal power series semiring `R⟦X⟧` is reduced. -/
instance instIsReduced {R : Type*} [Semiring R] [IsReduced R] : IsReduced R⟦X⟧ := by
  refine (isReduced_iff_pow_one_lt 2 one_lt_two).mpr fun f hf ↦ ?_
  rw [sq] at hf
  ext n
  rw [map_zero]
  have hnn : PowerSeries.coeff n f * PowerSeries.coeff n f = 0 :=
    Ring.IsPowerSeriesArmendariz.coeff_mul_eq_zero hf n n
  exact IsReduced.eq_zero _ ⟨2, by rw [sq, hnn]⟩

end PowerSeries

/-- For any associative unital semiring `R`, the univariate formal power series semiring `R⟦X⟧` is
reduced if and only if `R` is reduced. -/
@[simp]
theorem PowerSeries.isReduced_iff {R : Type*} [Semiring R] :
    IsReduced R⟦X⟧ ↔ IsReduced R :=
  ⟨fun _ ↦ ⟨fun r ⟨n, hrn⟩ ↦ PowerSeries.C_injective <| by
      rw [map_zero]
      exact IsReduced.eq_zero _ ⟨n, by rw [← map_pow, hrn, map_zero]⟩⟩,
    fun _ ↦ inferInstance⟩

namespace MvPowerSeries

/-- Over any reduced commutative ring `R` and any index set `σ`, the multivariate formal power
series ring `MvPowerSeries σ R` is reduced. -/
instance instIsReducedOfIsReduced {σ R : Type*} [CommRing R] [IsReduced R] :
    IsReduced (MvPowerSeries σ R) where
  eq_zero _ hf := MvPowerSeries.ext fun d ↦ by
    rw [map_zero]
    exact (MvPowerSeries.coeff_isNilpotent_of_isNilpotent hf d).eq_zero

end MvPowerSeries

/-- Over any commutative ring `R` and any index set `σ`, the multivariate formal power series ring
`MvPowerSeries σ R` is reduced if and only if `R` is reduced. -/
@[simp]
theorem MvPowerSeries.isReduced_iff {σ R : Type*} [CommRing R] :
    IsReduced (MvPowerSeries σ R) ↔ IsReduced R :=
  ⟨fun h ↦ ⟨fun r ⟨n, hrn⟩ ↦ MvPowerSeries.C_injective (σ := σ) <| by
      rw [map_zero]
      exact h.eq_zero (MvPowerSeries.C r) ⟨n, by rw [← map_pow, hrn, map_zero]⟩⟩,
    fun _ ↦ inferInstance⟩

/-- Over any reduced commutative ring `R` and any index set `σ`, the multivariate formal power
series ring `MvPowerSeries σ R` is power-series Armendariz. -/
theorem MvPowerSeries.isPowerSeriesArmendariz_of_isReduced {σ R : Type*} [CommRing R]
    [IsReduced R] : Ring.IsPowerSeriesArmendariz (MvPowerSeries σ R) :=
  Ring.isPowerSeriesArmendariz_of_isReduced (MvPowerSeries σ R)

end ReducedPowerSeries

/-! ### 4. Kim--Lee Annihilator Equivalence and Rege--Chabert Dual-Number Dichotomy -/

section AnnihilatorCorrespondence

/-- An element `x : R` lies in the right annihilator of the coefficient set
`Set.range (fun i ↦ PowerSeries.coeff i f)` if and only if `PowerSeries.coeff i f * x = 0` for
every `i : ℕ`. -/
theorem PowerSeries.mem_rightAnnihilator_coeffs_iff {R : Type*} [Semiring R] {f : R⟦X⟧} {x : R} :
    x ∈ Ring.rightAnnihilator (Set.range fun i : ℕ ↦ PowerSeries.coeff i f) ↔
      ∀ i : ℕ, PowerSeries.coeff i f * x = 0 := by
  rw [Ring.mem_rightAnnihilator, Set.forall_mem_range]

/-- An element `x : R` lies in the left annihilator of the coefficient set
`Set.range (fun j ↦ PowerSeries.coeff j g)` if and only if `x * PowerSeries.coeff j g = 0` for
every `j : ℕ`. -/
theorem PowerSeries.mem_leftAnnihilator_coeffs_iff {R : Type*} [Semiring R] {g : R⟦X⟧} {x : R} :
    x ∈ Ring.leftAnnihilator (Set.range fun j : ℕ ↦ PowerSeries.coeff j g) ↔
      ∀ j : ℕ, x * PowerSeries.coeff j g = 0 := by
  rw [Ring.mem_leftAnnihilator, Set.forall_mem_range]

/-- **Kim--Lee Formal Power Series Annihilator Correspondence**: for any associative unital
semiring `R`, the following are equivalent:
1. `R` is power-series Armendariz;
2. for all `f, g : R⟦X⟧`, `g ∈ Ring.rightAnnihilator ({f} : Set R⟦X⟧)` iff every coefficient
   `PowerSeries.coeff j g` lies in `Ring.rightAnnihilator (Set.range fun i ↦ coeff i f)`;
3. for all `f, g : R⟦X⟧`, `f ∈ Ring.leftAnnihilator ({g} : Set R⟦X⟧)` iff every coefficient
   `PowerSeries.coeff i f` lies in `Ring.leftAnnihilator (Set.range fun j ↦ coeff j g)`. -/
theorem Ring.isPowerSeriesArmendariz_annihilator_tfae (R : Type*) [Semiring R] :
    List.TFAE
      [Ring.IsPowerSeriesArmendariz R,
       ∀ f g : R⟦X⟧, g ∈ Ring.rightAnnihilator ({f} : Set R⟦X⟧) ↔
         ∀ j : ℕ, PowerSeries.coeff j g ∈
           Ring.rightAnnihilator (Set.range fun i : ℕ ↦ PowerSeries.coeff i f),
       ∀ f g : R⟦X⟧, f ∈ Ring.leftAnnihilator ({g} : Set R⟦X⟧) ↔
         ∀ i : ℕ, PowerSeries.coeff i f ∈
           Ring.leftAnnihilator (Set.range fun j : ℕ ↦ PowerSeries.coeff j g)] := by
  tfae_have 1 → 2 := fun h f g ↦ by
    simp_rw [PowerSeries.mem_rightAnnihilator_coeffs_iff, Ring.mem_rightAnnihilator,
      Set.mem_singleton_iff, forall_eq]
    exact ⟨fun hfg j i ↦ h.coeff_mul_eq_zero hfg i j,
      fun hcoeff ↦ PowerSeries.mul_eq_zero_of_coeff_mul_eq_zero fun i j ↦ hcoeff j i⟩
  tfae_have 2 → 3 := fun h f g ↦ by
    have hfg_right := h f g
    simp_rw [PowerSeries.mem_rightAnnihilator_coeffs_iff, Ring.mem_rightAnnihilator,
      Set.mem_singleton_iff, forall_eq] at hfg_right
    simp_rw [PowerSeries.mem_leftAnnihilator_coeffs_iff, Ring.mem_leftAnnihilator,
      Set.mem_singleton_iff, forall_eq]
    exact ⟨fun hfg i j ↦ hfg_right.mp hfg j i, PowerSeries.mul_eq_zero_of_coeff_mul_eq_zero⟩
  tfae_have 3 → 1 := fun h ↦ ⟨fun {f g} hfg i j ↦ by
    have hfg_left := h f g
    simp_rw [PowerSeries.mem_leftAnnihilator_coeffs_iff, Ring.mem_leftAnnihilator,
      Set.mem_singleton_iff, forall_eq] at hfg_left
    exact hfg_left.mp hfg i j⟩
  tfae_finish

/-- Over a commutative semiring `R`, the product of the ideals generated by the coefficients of
`f : R⟦X⟧` and `g : R⟦X⟧` vanishes if and only if `coeff i f * coeff j g = 0` for all `i j : ℕ`. -/
theorem PowerSeries.span_range_coeff_mul_eq_bot_iff {R : Type*} [CommSemiring R] {f g : R⟦X⟧} :
    Ideal.span (Set.range fun i : ℕ ↦ PowerSeries.coeff i f) *
        Ideal.span (Set.range fun j : ℕ ↦ PowerSeries.coeff j g) = ⊥ ↔
      ∀ i j : ℕ, PowerSeries.coeff i f * PowerSeries.coeff j g = 0 := by
  refine ⟨fun h i j ↦ ?_, fun h ↦ ?_⟩
  · rw [← Ideal.mem_bot, ← h]
    exact Submodule.mul_mem_mul (Ideal.subset_span ⟨i, rfl⟩) (Ideal.subset_span ⟨j, rfl⟩)
  · rw [Ideal.span_mul_span, Ideal.span_eq_bot]
    rintro _ ⟨_, ⟨i, rfl⟩, _, ⟨j, rfl⟩, rfl⟩
    exact h i j

/-- **Commutative Kim--Lee and Coefficient-Span Characterization**: over a commutative semiring
`R`, `Ring.IsPowerSeriesArmendariz R`, the right-annihilator decomposition, the left-annihilator
decomposition, and the coefficient-span ideal product criterion
`∀ f g : R⟦X⟧, f * g = 0 ↔ Ideal.span (range (coeff · f)) * Ideal.span (range (coeff · g)) = ⊥`
are all equivalent. -/
theorem Ring.isPowerSeriesArmendariz_comm_tfae (R : Type*) [CommSemiring R] :
    List.TFAE
      [Ring.IsPowerSeriesArmendariz R,
       ∀ f g : R⟦X⟧, g ∈ Ring.rightAnnihilator ({f} : Set R⟦X⟧) ↔
         ∀ j : ℕ, PowerSeries.coeff j g ∈
           Ring.rightAnnihilator (Set.range fun i : ℕ ↦ PowerSeries.coeff i f),
       ∀ f g : R⟦X⟧, f ∈ Ring.leftAnnihilator ({g} : Set R⟦X⟧) ↔
         ∀ i : ℕ, PowerSeries.coeff i f ∈
           Ring.leftAnnihilator (Set.range fun j : ℕ ↦ PowerSeries.coeff j g),
       ∀ f g : R⟦X⟧, f * g = 0 ↔
         Ideal.span (Set.range fun i : ℕ ↦ PowerSeries.coeff i f) *
           Ideal.span (Set.range fun j : ℕ ↦ PowerSeries.coeff j g) = ⊥] := by
  have h123 := Ring.isPowerSeriesArmendariz_annihilator_tfae R
  tfae_have 1 ↔ 2 := h123.out 1 2
  tfae_have 2 ↔ 3 := h123.out 2 3
  tfae_have 1 ↔ 4 := by
    simp only [Ring.isPowerSeriesArmendariz_iff, PowerSeries.span_range_coeff_mul_eq_bot_iff]
    exact ⟨fun h f g ↦ ⟨h f g, PowerSeries.mul_eq_zero_of_coeff_mul_eq_zero⟩,
      fun h f g hfg ↦ (h f g).mp hfg⟩
  tfae_finish

end AnnihilatorCorrespondence

namespace DualNumber

open TrivSqZeroExt

/-- **Rege--Chabert Power-Series Dual-Number Theorem**: for any commutative integral domain `D`,
the dual-number ring `DualNumber D` (`D[ε] = D ⊕ D ε`, `ε ^ 2 = 0`) is power-series Armendariz. -/
instance instIsPowerSeriesArmendariz {D : Type*} [CommRing D] [IsDomain D] :
    Ring.IsPowerSeriesArmendariz (DualNumber D) where
  coeff_mul_eq_zero {f g} hfg i j := by
    let p₀ : D⟦X⟧ := f.map (TrivSqZeroExt.fstHom D D D).toRingHom
    let q₀ : D⟦X⟧ := g.map (TrivSqZeroExt.fstHom D D D).toRingHom
    let p₁ : D⟦X⟧ := PowerSeries.mk fun n ↦ (PowerSeries.coeff n f).snd
    let q₁ : D⟦X⟧ := PowerSeries.mk fun n ↦ (PowerSeries.coeff n g).snd
    have hp₀ : ∀ k, PowerSeries.coeff k p₀ = (PowerSeries.coeff k f).fst :=
      fun k ↦ PowerSeries.coeff_map _ k f
    have hq₀ : ∀ k, PowerSeries.coeff k q₀ = (PowerSeries.coeff k g).fst :=
      fun k ↦ PowerSeries.coeff_map _ k g
    have hp0q0 : p₀ * q₀ = 0 := by rw [← map_mul, hfg, map_zero]
    have hp0q1_add : p₀ * q₁ + p₁ * q₀ = 0 := by
      ext n
      have hn : (PowerSeries.coeff n (f * g)).snd = 0 := by rw [hfg, map_zero, snd_zero]
      rw [map_add, PowerSeries.coeff_mul, PowerSeries.coeff_mul, map_zero]
      rw [PowerSeries.coeff_mul, TrivSqZeroExt.snd_sum] at hn
      simpa only [DualNumber.snd_mul, hp₀, hq₀, p₁, q₁, PowerSeries.coeff_mk,
        Finset.sum_add_distrib] using hn
    have h_both_fst :
        p₀ = 0 → q₀ = 0 → PowerSeries.coeff i f * PowerSeries.coeff j g = 0 := fun hp0 hq0 ↦ by
      have hfi : (PowerSeries.coeff i f).fst = 0 := by
        simpa only [hp₀, map_zero] using congr_arg (PowerSeries.coeff i) hp0
      have hgj : (PowerSeries.coeff j g).fst = 0 := by
        simpa only [hq₀, map_zero] using congr_arg (PowerSeries.coeff j) hq0
      ext <;> simp [hfi, hgj]
    rcases mul_eq_zero.mp hp0q0 with hp0 | hq0
    · rw [hp0, zero_mul, zero_add] at hp0q1_add
      rcases mul_eq_zero.mp hp0q1_add with hp1 | hq0
      · have hfi : PowerSeries.coeff i f = 0 := TrivSqZeroExt.ext
          (by simpa only [hp₀, map_zero, fst_zero] using congr_arg (PowerSeries.coeff i) hp0)
          (by simpa only [p₁, PowerSeries.coeff_mk, map_zero, snd_zero] using
            congr_arg (PowerSeries.coeff i) hp1)
        rw [hfi, zero_mul]
      · exact h_both_fst hp0 hq0
    · rw [hq0, mul_zero, add_zero] at hp0q1_add
      rcases mul_eq_zero.mp hp0q1_add with hp0 | hq1
      · exact h_both_fst hp0 hq0
      · have hgj : PowerSeries.coeff j g = 0 := TrivSqZeroExt.ext
          (by simpa only [hq₀, map_zero, fst_zero] using congr_arg (PowerSeries.coeff j) hq0)
          (by simpa only [q₁, PowerSeries.coeff_mk, map_zero, snd_zero] using
            congr_arg (PowerSeries.coeff j) hq1)
        rw [hgj, mul_zero]

/-- `DualNumber ℤ` is a nontrivial commutative power-series Armendariz ring that is not reduced. -/
theorem isPowerSeriesArmendariz_and_not_isReduced_int :
    Ring.IsPowerSeriesArmendariz (DualNumber ℤ) ∧ ¬ IsReduced (DualNumber ℤ) :=
  ⟨inferInstance, DualNumber.not_isReduced_int⟩

/-- Over `ZMod 4`, the commutative dual-number ring `DualNumber (ZMod 4)` is not power-series
Armendariz. -/
theorem not_isPowerSeriesArmendariz_zmod_four :
    ¬ Ring.IsPowerSeriesArmendariz (DualNumber (ZMod 4)) := fun h ↦
  DualNumber.not_isArmendariz_zmod_four (@Ring.IsPowerSeriesArmendariz.isArmendariz _ _ h)

end DualNumber

namespace Matrix

/-- Over any nontrivial associative unital ring `R`, the `2 × 2` matrix ring
`Matrix (Fin 2) (Fin 2) R` is not power-series Armendariz. -/
theorem not_isPowerSeriesArmendariz_fin_two {R : Type*} [Ring R] [Nontrivial R] :
    ¬ Ring.IsPowerSeriesArmendariz (Matrix (Fin 2) (Fin 2) R) := fun h ↦
  Matrix.not_isArmendariz_fin_two (@Ring.IsPowerSeriesArmendariz.isArmendariz _ _ h)

end Matrix
