module

public import Mathlib.RingTheory.DiscreteValuationRing.Basic
public import Mathlib.RingTheory.KrullDimension.Basic
public import Mathlib.RingTheory.LaurentSeries
public import Mathlib.Topology.MetricSpace.Pseudo.Defs
public import TauCeti.RingTheory.NovikovSeries.LeadingTerm
public import TauCeti.RingTheory.NovikovSeries.PowerSeries
public import TauCeti.RingTheory.NovikovSeries.TopologicalRing

import PaperLib.RingTheory.NovikovSeries.ValuationRing
import Mathlib.GroupTheory.ArchimedeanDensely
import Mathlib.Topology.Algebra.Order.ArchimedeanDiscrete
import Mathlib.Topology.Instances.Real.Lemmas
import TauCeti.Algebra.Group.ZMultiples
import TauCeti.RingTheory.NovikovSeries.Equiv
import TauCeti.RingTheory.NovikovSeries.LaurentSeries
import TauCeti.RingTheory.Valuation.IdempotentMaximalIdeal

/-!
# Prime Spectrum, Discrete Valuation Rings, and Dense-Period Idempotence for Novikov Rings

This module establishes the Krull-dimensional structure and the discrete-versus-dense period
dichotomy for the nonnegative Novikov valuation subring `nonnegSubring F N` (`Λ₀(F, H, N)`) and its
positive-period ideal `posIdeal F N` (`Λ₊(F, H, N)`) inside `NovikovSeries F H N`:

1. **Prime spectrum and Krull dimension one**:
   - Over a field `F` with injective `N : H →+ ℝ`, the unique maximal ideal of `nonnegSubring F N`
     equals `posIdeal F N`. When `H` is nontrivial, `posIdeal F N ≠ ⊥`, every nonzero prime ideal
     of `nonnegSubring F N` equals `posIdeal F N` (`Spec(Λ₀) = {⊥, posIdeal F N}`), and
     `ringKrullDim (nonnegSubring F N) = 1` regardless of whether `N.range` is discrete or dense.
2. **Discrete period groups, power-series presentation, and the four-way DVR equivalence**:
   - When `H = ℤ • γ₀` with `0 < N γ₀`, pushing univariate formal power series forward along
     `X ↦ single γ₀ 1` yields `ofPowerSeriesNonnegAlgEquiv : R⟦X⟧ ≃ₐ[R] nonnegSubring R N` carrying
     `Ideal.span {X}` onto `posIdeal R N = Ideal.span {⟨single γ₀ 1, ...⟩}`
     (`posIdeal_eq_span_single`), and reindexing Laurent series yields
     `toLaurentSeriesAlgEquiv : NovikovSeries R H N ≃ₐ[S] R⸨X⸩`.
   - Over a field `F` and abelian group `H` with injective `N : H →+ ℝ`, the following four
     conditions are equivalent (`isDiscreteValuationRing_nonnegSubring_tfae`):
     `IsDiscreteValuationRing (nonnegSubring F N)`,
     `IsPrincipalIdealRing (nonnegSubring F N) ∧ ¬ IsField (nonnegSubring F N)`,
     `IsNoetherianRing (nonnegSubring F N) ∧ Nontrivial H`, and
     `Nontrivial H ∧ DiscreteTopology N.range` (or `Nontrivial H ∧ IsAddCyclic N.range`).
3. **Dense-period idempotence, non-Noetherianity, and non-adic separation**:
   - By the Archimedean subgroup trichotomy (`range_period_trichotomy`), `N.range ≤ ℝ` is trivial,
     nontrivial discrete cyclic, or dense in `ℝ`.
   - Whenever `F` is a field, `N : H →+ ℝ` is injective, and `N.range` is dense in `ℝ`, the maximal
     ideal `posIdeal F N` is nonzero, idempotent (`posIdeal F N * posIdeal F N = posIdeal F N`), and
     not finitely generated, so `nonnegSubring F N` is a one-dimensional non-Noetherian valuation
     domain that is not `posIdeal F N`-adically Hausdorff
     (`¬ IsHausdorff (posIdeal F N) (nonnegSubring F N)`).
   - Concrete examples illustrate both sides of the dichotomy on `(ℚ, ℤ, Int.castAddHom ℝ)` and
     `(ℚ, ℚ, (Rat.castHom ℝ).toAddMonoidHom)`.

## Main declarations

- `TauCeti.NovikovSeries.maximalIdeal_nonnegSubring_eq_posIdeal_of_injective`,
  `TauCeti.NovikovSeries.posIdeal_ne_bot_of_injective`,
  `TauCeti.NovikovSeries.eq_posIdeal_of_isPrime_of_ne_bot`,
  `TauCeti.NovikovSeries.ringKrullDim_nonnegSubring_of_injective`
- `TauCeti.NovikovSeries.intAddEquivOfZMultiples`,
  `TauCeti.NovikovSeries.ofPowerSeriesNonnegAlgEquiv`,
  `TauCeti.NovikovSeries.map_span_X_ofPowerSeriesNonnegAlgEquiv`,
  `TauCeti.NovikovSeries.posIdeal_eq_span_single`,
  `TauCeti.NovikovSeries.toLaurentSeriesAlgEquiv`,
  `TauCeti.NovikovSeries.exists_unique_pos_generator_of_discrete`
- `TauCeti.NovikovSeries.isDiscreteValuationRing_nonnegSubring_tfae`,
  `TauCeti.NovikovSeries.isDiscreteValuationRing_nonnegSubring_iff_discrete`,
  `TauCeti.NovikovSeries.isDiscreteValuationRing_nonnegSubring_iff_isAddCyclic`
- `TauCeti.NovikovSeries.range_period_trichotomy`,
  `TauCeti.NovikovSeries.isIdempotentElem_posIdeal_of_dense`,
  `TauCeti.NovikovSeries.posIdeal_pow_eq_self_of_dense`,
  `TauCeti.NovikovSeries.not_fg_posIdeal_of_dense`,
  `TauCeti.NovikovSeries.not_isNoetherianRing_nonnegSubring_of_dense`,
  `TauCeti.NovikovSeries.not_isHausdorff_posIdeal_of_dense`
- `TauCeti.NovikovSeries.isDiscreteValuationRing_nonnegSubring_rat_int`
-/

public section

noncomputable section

open scoped LaurentSeries PowerSeries

namespace TauCeti.NovikovSeries

/-! ### Prime spectrum and Krull dimension one -/

section PrimeSpectrumAndKrullDim

variable {F H : Type*} [Field F] [AddCommGroup H] {N : H →+ ℝ}

/-- Over a field `F` with injective period homomorphism `N : H →+ ℝ`, the unique maximal
ideal of the local ring `nonnegSubring F N` equals `posIdeal F N`. -/
theorem maximalIdeal_nonnegSubring_eq_posIdeal_of_injective
    [IsLocalRing (nonnegSubring F N)] (hN : Function.Injective N) :
    IsLocalRing.maximalIdeal (nonnegSubring F N) = posIdeal F N :=
  (maximalIdeal_nonnegSubring_eq_posIdeal_iff_isField fun _ hh ↦ (map_eq_zero_iff N hN).1 hh).2
    (Field.toIsField F)

/-- Over a nontrivial ring `R` and nontrivial additive group `H` with injective `N : H →+ ℝ`,
the positive-period ideal `posIdeal R N` is nonzero (`posIdeal R N ≠ ⊥`). -/
theorem posIdeal_ne_bot_of_injective {R : Type*} [Ring R] [Nontrivial R] [Nontrivial H]
    (hN : Function.Injective N) : posIdeal R N ≠ ⊥ := by
  obtain ⟨g, hg⟩ := exists_ne (0 : H)
  have hNg : N g ≠ 0 := fun h0 ↦ hg (hN (h0.trans (map_zero N).symm))
  obtain ⟨γ, hγ⟩ : ∃ γ : H, 0 < N γ :=
    hNg.lt_or_gt.elim (fun hlt ↦ ⟨-g, by simpa using hlt⟩) (fun hgt ↦ ⟨g, hgt⟩)
  intro hbot
  have hmem :
      (⟨single γ 1, single_mem_nonnegSubring hγ.le 1⟩ : nonnegSubring R N) ∈ posIdeal R N :=
    single_mem_posIdeal hγ 1
  rw [hbot, Ideal.mem_bot, Subtype.ext_iff] at hmem
  exact one_ne_zero (single_eq_zero_iff.1 hmem)

/-- Over a field `F` and abelian group `H` with injective `N : H →+ ℝ`, every nonzero prime
ideal `P` of `nonnegSubring F N` equals `posIdeal F N` (so when `H` is nontrivial, the prime
spectrum is `{⊥, posIdeal F N}`). -/
theorem eq_posIdeal_of_isPrime_of_ne_bot (hN : Function.Injective N)
    {P : Ideal (nonnegSubring F N)} (hP : P.IsPrime) (hP0 : P ≠ ⊥) :
    P = posIdeal F N := by
  let _ : IsLocalRing (nonnegSubring F N) := isLocalRing_nonnegSubring_of_injective (R := F) hN
  have hle : P ≤ posIdeal F N :=
    maximalIdeal_nonnegSubring_eq_posIdeal_of_injective (F := F) hN ▸
      IsLocalRing.le_maximalIdeal hP.ne_top
  refine le_antisymm hle fun y hy ↦ ?_
  by_cases hy0 : y = 0
  · subst hy0; exact P.zero_mem
  obtain ⟨x, hxP, hx0⟩ := P.ne_bot_iff.1 hP0
  have hy_pos : 0 < (y : NovikovSeries F H N).order := (mem_posIdeal_iff_order_pos hy0).1 hy
  obtain ⟨m, hm⟩ := Archimedean.arch (x : NovikovSeries F H N).order hy_pos
  let _ := isDomain_nonnegSubring_of_injective (R := F) hN
  have hym0 : y ^ (m + 1) ≠ 0 := pow_ne_zero (m + 1) hy0
  have hdvd : x ∣ y ^ (m + 1) := by
    rw [dvd_iff_order_le_of_injective hN hx0 hym0]
    have := noZeroDivisors_addMonoidAlgebra_of_injective hN (R := F)
    have hpow_ord : ∀ k : ℕ, ((y ^ (k + 1) : nonnegSubring F N) : NovikovSeries F H N).order =
        (k + 1) • (y : NovikovSeries F H N).order := fun k ↦ by
      induction k with
      | zero => simp
      | succ k ih =>
        have hk0 : ((y ^ (k + 1) : nonnegSubring F N) : NovikovSeries F H N) ≠ 0 :=
          Subtype.coe_injective.ne (pow_ne_zero (k + 1) hy0)
        rw [pow_succ, Subring.coe_mul, order_mul hk0 (Subtype.coe_injective.ne hy0), ih,
          ← succ_nsmul _ (k + 1)]
    rw [hpow_ord m, succ_nsmul]
    linarith
  exact hP.mem_of_pow_mem (m + 1) (P.mem_of_dvd hdvd hxP)

/-- Over a field `F` and nontrivial abelian group `H` with injective `N : H →+ ℝ`, the
nonnegative Novikov subring `nonnegSubring F N` has Krull dimension `1` (whether `N(H)` is
discrete or dense in `ℝ`). -/
theorem ringKrullDim_nonnegSubring_of_injective [Nontrivial H] (hN : Function.Injective N) :
    ringKrullDim (nonnegSubring F N) = 1 := by
  let _ : IsDomain (nonnegSubring F N) := isDomain_nonnegSubring_of_injective (R := F) hN
  let _ : IsLocalRing (nonnegSubring F N) := isLocalRing_nonnegSubring_of_injective (R := F) hN
  have hmax : (posIdeal F N).IsMaximal :=
    maximalIdeal_nonnegSubring_eq_posIdeal_of_injective (F := F) hN ▸
      IsLocalRing.maximalIdeal.isMaximal (nonnegSubring F N)
  have hle1 : Ring.KrullDimLE 1 (nonnegSubring F N) :=
    Ring.KrullDimLE.mk₁' fun P hP0 hP ↦ eq_posIdeal_of_isPrime_of_ne_bot hN hP hP0 ▸ hmax
  have hne : posIdeal F N ≠ ⊥ := posIdeal_ne_bot_of_injective hN
  refine le_antisymm (Ring.krullDimLE_iff.1 hle1) ?_
  rw [ringKrullDim, Order.one_le_krullDim_iff]
  exact ⟨⟨⊥, Ideal.isPrime_bot⟩, ⟨posIdeal F N, hmax.isPrime⟩,
    lt_of_le_of_ne (bot_le (a := posIdeal F N))
      fun heq ↦ hne (congrArg PrimeSpectrum.asIdeal heq).symm⟩

end PrimeSpectrumAndKrullDim

/-! ### Discrete period groups, power-series presentation, and the four-way DVR equivalence -/

section DiscretePowerSeriesAndDVR

/-- When `H = ℤ • γ₀` with `0 < N γ₀`, the additive equivalence `ℤ ≃+ H` sending
`m ↦ m • γ₀` rescales the standard period `Int.castAddHom ℝ` by `N γ₀ > 0`. -/
def intAddEquivOfZMultiples {H : Type*} [AddCommGroup H] {N : H →+ ℝ} {γ₀ : H}
    (hγ₀ : 0 < N γ₀) (hgen : ∀ h : H, h ∈ AddSubgroup.zmultiples γ₀) : ℤ ≃+ H :=
  have hnotfin : ¬ IsOfFinAddOrder γ₀ := fun hfin ↦ by
    have hpos : 0 < addOrderOf γ₀ := IsOfFinAddOrder.addOrderOf_pos hfin
    have hmul : N (addOrderOf γ₀ • γ₀) = 0 := by rw [addOrderOf_nsmul_eq_zero, map_zero]
    rw [map_nsmul, nsmul_eq_mul] at hmul
    exact (mul_pos (Nat.cast_pos.2 hpos) hγ₀).ne' hmul
  (TauCeti.intEquivZMultiples hnotfin).trans
    ((AddEquiv.addSubgroupCongr (eq_top_iff.2 fun h _ ↦ hgen h)).trans AddSubgroup.topEquiv)

/-- `intAddEquivOfZMultiples hγ₀ hgen` maps `m : ℤ` to `m • γ₀`. -/
@[simp]
theorem intAddEquivOfZMultiples_apply {H : Type*} [AddCommGroup H] {N : H →+ ℝ} {γ₀ : H}
    (hγ₀ : 0 < N γ₀) (hgen : ∀ h : H, h ∈ AddSubgroup.zmultiples γ₀) (m : ℤ) :
    intAddEquivOfZMultiples hγ₀ hgen m = m • γ₀ := by
  simp [intAddEquivOfZMultiples]

/-- `(intAddEquivOfZMultiples hγ₀ hgen).symm` maps `m • γ₀` back to `m`. -/
@[simp]
theorem intAddEquivOfZMultiples_symm_zsmul {H : Type*} [AddCommGroup H] {N : H →+ ℝ} {γ₀ : H}
    (hγ₀ : 0 < N γ₀) (hgen : ∀ h : H, h ∈ AddSubgroup.zmultiples γ₀) (m : ℤ) :
    (intAddEquivOfZMultiples hγ₀ hgen).symm (m • γ₀) = m := by
  simpa only [intAddEquivOfZMultiples_apply] using
    (intAddEquivOfZMultiples hγ₀ hgen).symm_apply_apply m

/-- When `H = ℤ • γ₀` with `0 < N γ₀`, pushing formal power series forward along
`X ↦ single γ₀ 1` yields an `R`-algebra isomorphism `R⟦X⟧ ≃ₐ[R] nonnegSubring R N`. -/
def ofPowerSeriesNonnegAlgEquiv (R : Type*) {H : Type*} [CommRing R] [AddCommGroup H]
    {N : H →+ ℝ} {γ₀ : H} (hγ₀ : 0 < N γ₀)
    (hgen : ∀ h : H, h ∈ AddSubgroup.zmultiples γ₀) :
    R⟦X⟧ ≃ₐ[R] nonnegSubring R N :=
  let φ : R⟦X⟧ →+* nonnegSubring R N :=
    (ofPowerSeries (R := R) (N := N) γ₀ hγ₀).codRestrict (nonnegSubring R N)
      (ofPowerSeries_mem_nonnegSubring hγ₀)
  let eZ := intAddEquivOfZMultiples hγ₀ hgen
  let ψ : nonnegSubring R N → R⟦X⟧ := fun a ↦
    PowerSeries.mk fun n : ℕ ↦ (a : NovikovSeries R H N).coeff (n • γ₀)
  AlgEquiv.ofRingEquiv (f :=
    { toFun := φ
      invFun := ψ
      left_inv := fun f ↦ by
        ext n
        change PowerSeries.coeff n (PowerSeries.mk _) = PowerSeries.coeff n f
        rw [PowerSeries.coeff_mk]
        exact coeff_ofPowerSeries_nsmul hγ₀ f n
      right_inv := fun a ↦ Subtype.ext <| ext fun h ↦ by
        obtain ⟨m, hm_eq⟩ := eZ.surjective h
        rw [intAddEquivOfZMultiples_apply] at hm_eq
        subst hm_eq
        change (ofPowerSeries γ₀ hγ₀ (ψ a)).coeff (m • γ₀) =
          (a : NovikovSeries R H N).coeff (m • γ₀)
        by_cases hm : 0 ≤ m
        · lift m to ℕ using hm
          rw [natCast_zsmul, coeff_ofPowerSeries_nsmul hγ₀, PowerSeries.coeff_mk]
        · have hNneg : N (m • γ₀) < 0 := by
            rw [map_zsmul, zsmul_eq_mul]
            exact mul_neg_of_neg_of_pos (Int.cast_lt_zero.2 (not_le.1 hm)) hγ₀
          rw [mem_nonnegSubring.1 (ofPowerSeries_mem_nonnegSubring hγ₀ (ψ a)) _ hNneg,
            mem_nonnegSubring.1 a.2 _ hNneg]
      map_mul' := φ.map_mul
      map_add' := φ.map_add }) fun r ↦ Subtype.ext <| by
    change ofPowerSeries γ₀ hγ₀ (algebraMap R R⟦X⟧ r) =
      algebraMap R (NovikovSeries R H N) r
    rw [PowerSeries.algebraMap_apply, ofPowerSeries_C, NovikovSeries.algebraMap_apply]

/-- Coerced to `NovikovSeries R H N`, `ofPowerSeriesNonnegAlgEquiv` coincides with
`ofPowerSeries γ₀ hγ₀`. -/
@[simp]
theorem coe_ofPowerSeriesNonnegAlgEquiv (R : Type*) {H : Type*} [CommRing R] [AddCommGroup H]
    {N : H →+ ℝ} {γ₀ : H} (hγ₀ : 0 < N γ₀)
    (hgen : ∀ h : H, h ∈ AddSubgroup.zmultiples γ₀) (f : R⟦X⟧) :
    (ofPowerSeriesNonnegAlgEquiv R hγ₀ hgen f : NovikovSeries R H N) =
      ofPowerSeries γ₀ hγ₀ f := by rfl

/-- `ofPowerSeriesNonnegAlgEquiv` maps `PowerSeries.X` to the generator monomial `single γ₀ 1`. -/
@[simp]
theorem ofPowerSeriesNonnegAlgEquiv_X (R : Type*) {H : Type*} [CommRing R] [AddCommGroup H]
    {N : H →+ ℝ} {γ₀ : H} (hγ₀ : 0 < N γ₀)
    (hgen : ∀ h : H, h ∈ AddSubgroup.zmultiples γ₀) :
    ofPowerSeriesNonnegAlgEquiv R hγ₀ hgen (PowerSeries.X : R⟦X⟧) =
      ⟨single γ₀ 1, single_mem_nonnegSubring hγ₀.le 1⟩ :=
  Subtype.ext (ofPowerSeries_X hγ₀)

/-- The `n`-th coefficient of `(ofPowerSeriesNonnegAlgEquiv R hγ₀ hgen).symm a` equals
`(a : NovikovSeries R H N).coeff (n • γ₀)`. -/
@[simp]
theorem coeff_ofPowerSeriesNonnegAlgEquiv_symm (R : Type*) {H : Type*} [CommRing R]
    [AddCommGroup H] {N : H →+ ℝ} {γ₀ : H} (hγ₀ : 0 < N γ₀)
    (hgen : ∀ h : H, h ∈ AddSubgroup.zmultiples γ₀) (a : nonnegSubring R N) (n : ℕ) :
    PowerSeries.coeff n ((ofPowerSeriesNonnegAlgEquiv R hγ₀ hgen).symm a) =
      (a : NovikovSeries R H N).coeff (n • γ₀) := by
  change PowerSeries.coeff n
    (PowerSeries.mk fun k : ℕ ↦ (a : NovikovSeries R H N).coeff (k • γ₀)) = _
  exact PowerSeries.coeff_mk n _

/-- Under `ofPowerSeriesNonnegAlgEquiv`, the principal ideal `(X)` in `R⟦X⟧` maps onto
`posIdeal R N = (single γ₀ 1)`. -/
theorem map_span_X_ofPowerSeriesNonnegAlgEquiv (R : Type*) {H : Type*} [CommRing R]
    [AddCommGroup H] {N : H →+ ℝ} {γ₀ : H} (hγ₀ : 0 < N γ₀)
    (hgen : ∀ h : H, h ∈ AddSubgroup.zmultiples γ₀) :
    Ideal.map (ofPowerSeriesNonnegAlgEquiv R hγ₀ hgen).toRingHom
        (Ideal.span {(PowerSeries.X : R⟦X⟧)}) =
      posIdeal R N := by
  let e := ofPowerSeriesNonnegAlgEquiv R hγ₀ hgen
  rw [Ideal.map_span, Set.image_singleton,
    show (ofPowerSeriesNonnegAlgEquiv R hγ₀ hgen).toRingHom PowerSeries.X =
      ofPowerSeriesNonnegAlgEquiv R hγ₀ hgen PowerSeries.X from rfl,
    ofPowerSeriesNonnegAlgEquiv_X R hγ₀ hgen]
  refine le_antisymm (Ideal.span_le.2 (Set.singleton_subset_iff.2 (single_mem_posIdeal hγ₀ 1)))
    fun a ha ↦ ?_
  have hX : PowerSeries.X ∣ e.symm a := by
    rw [PowerSeries.X_dvd_iff, ← PowerSeries.coeff_zero_eq_constantCoeff,
      coeff_ofPowerSeriesNonnegAlgEquiv_symm R hγ₀ hgen, zero_smul]
    exact mem_posIdeal.1 ha 0 (map_zero N).le
  obtain ⟨g, hg⟩ := hX
  rw [Ideal.mem_span_singleton]
  refine ⟨e g, ?_⟩
  rw [← e.apply_symm_apply a, hg, _root_.map_mul]
  change e PowerSeries.X * e g = _
  rw [ofPowerSeriesNonnegAlgEquiv_X R hγ₀ hgen]

/-- When `H = ℤ • γ₀` with `0 < N γ₀`, the positive-period ideal `posIdeal R N` is the principal
ideal generated by `single γ₀ 1`. -/
theorem posIdeal_eq_span_single (R : Type*) {H : Type*} [CommRing R] [AddCommGroup H]
    {N : H →+ ℝ} {γ₀ : H} (hγ₀ : 0 < N γ₀)
    (hgen : ∀ h : H, h ∈ AddSubgroup.zmultiples γ₀) :
    posIdeal R N =
      Ideal.span {⟨single γ₀ 1, single_mem_nonnegSubring hγ₀.le 1⟩} := by
  rw [← map_span_X_ofPowerSeriesNonnegAlgEquiv R hγ₀ hgen, Ideal.map_span, Set.image_singleton,
    show (ofPowerSeriesNonnegAlgEquiv R hγ₀ hgen).toRingHom PowerSeries.X =
      ofPowerSeriesNonnegAlgEquiv R hγ₀ hgen PowerSeries.X from rfl,
    ofPowerSeriesNonnegAlgEquiv_X R hγ₀ hgen]

/-- When `H = ℤ • γ₀` with `0 < N γ₀`, the full Novikov algebra `NovikovSeries R H N` over an
`S`-algebra `R` is canonically `S`-algebra isomorphic to the formal Laurent series algebra
`R⸨X⸩` via `m • γ₀ ↦ X ^ m`. -/
def toLaurentSeriesAlgEquiv (S R : Type*) {H : Type*} [CommSemiring S] [Semiring R] [Algebra S R]
    [AddCommGroup H] {N : H →+ ℝ} {γ₀ : H} (hγ₀ : 0 < N γ₀)
    (hgen : ∀ h : H, h ∈ AddSubgroup.zmultiples γ₀) :
    NovikovSeries R H N ≃ₐ[S] R⸨X⸩ :=
  have hscale : ∃ c > 0, ∀ m : ℤ,
      N (intAddEquivOfZMultiples hγ₀ hgen m) = c * Int.castAddHom ℝ m :=
    ⟨N γ₀, hγ₀, fun m ↦ by
      rw [intAddEquivOfZMultiples_apply, map_zsmul, zsmul_eq_mul, mul_comm]
      rfl⟩
  (domCongr S (R := R) (intAddEquivOfZMultiples hγ₀ hgen) hscale).symm.trans
    (AlgEquiv.ofRingEquiv (f := toLaurentSeries (R := R)) (toLaurentSeries_algebraMap (R := R)))

/-- The `m`-th coefficient of `toLaurentSeriesAlgEquiv S R hγ₀ hgen a` equals
`a.coeff (m • γ₀)`. -/
@[simp]
theorem coeff_toLaurentSeriesAlgEquiv (S R : Type*) {H : Type*} [CommSemiring S] [Semiring R]
    [Algebra S R] [AddCommGroup H] {N : H →+ ℝ} {γ₀ : H} (hγ₀ : 0 < N γ₀)
    (hgen : ∀ h : H, h ∈ AddSubgroup.zmultiples γ₀) (a : NovikovSeries R H N) (m : ℤ) :
    (toLaurentSeriesAlgEquiv S R hγ₀ hgen a).coeff m = a.coeff (m • γ₀) := by
  simp [toLaurentSeriesAlgEquiv]

/-- `toLaurentSeriesAlgEquiv` sends the monomial `single (m • γ₀) r` to
`HahnSeries.single m r`. -/
@[simp]
theorem toLaurentSeriesAlgEquiv_single_zsmul (S R : Type*) {H : Type*} [CommSemiring S]
    [Semiring R] [Algebra S R] [AddCommGroup H] {N : H →+ ℝ} {γ₀ : H} (hγ₀ : 0 < N γ₀)
    (hgen : ∀ h : H, h ∈ AddSubgroup.zmultiples γ₀) (m : ℤ) (r : R) :
    toLaurentSeriesAlgEquiv S R hγ₀ hgen (single (m • γ₀) r) = HahnSeries.single m r := by
  simp [toLaurentSeriesAlgEquiv]

/-- The `(m • γ₀)`-th coefficient of `(toLaurentSeriesAlgEquiv S R hγ₀ hgen).symm f` equals
`f.coeff m`. -/
@[simp]
theorem coeff_toLaurentSeriesAlgEquiv_symm_zsmul (S R : Type*) {H : Type*} [CommSemiring S]
    [Semiring R] [Algebra S R] [AddCommGroup H] {N : H →+ ℝ} {γ₀ : H} (hγ₀ : 0 < N γ₀)
    (hgen : ∀ h : H, h ∈ AddSubgroup.zmultiples γ₀) (f : R⸨X⸩) (m : ℤ) :
    ((toLaurentSeriesAlgEquiv S R hγ₀ hgen).symm f).coeff (m • γ₀) = f.coeff m := by
  simp [toLaurentSeriesAlgEquiv]

/-- `(toLaurentSeriesAlgEquiv S R hγ₀ hgen).symm` sends `HahnSeries.single m r` to
`single (m • γ₀) r`. -/
@[simp]
theorem toLaurentSeriesAlgEquiv_symm_single (S R : Type*) {H : Type*} [CommSemiring S]
    [Semiring R] [Algebra S R] [AddCommGroup H] {N : H →+ ℝ} {γ₀ : H} (hγ₀ : 0 < N γ₀)
    (hgen : ∀ h : H, h ∈ AddSubgroup.zmultiples γ₀) (m : ℤ) (r : R) :
    (toLaurentSeriesAlgEquiv S R hγ₀ hgen).symm (HahnSeries.single m r) =
      single (m • γ₀) r := by
  apply (toLaurentSeriesAlgEquiv S R hγ₀ hgen).injective
  rw [AlgEquiv.apply_symm_apply, toLaurentSeriesAlgEquiv_single_zsmul]

/-- When `H` is nontrivial, `N : H →+ ℝ` is injective, and `N.range` is discrete in `ℝ`, there
is a unique generator `γ₀ : H` of `H = ℤ • γ₀` having strictly positive period `0 < N γ₀`. -/
theorem exists_unique_pos_generator_of_discrete {H : Type*} [AddCommGroup H] [Nontrivial H]
    {N : H →+ ℝ} (hN : Function.Injective N) [DiscreteTopology N.range] :
    ∃! γ₀ : H, 0 < N γ₀ ∧ ∀ h : H, h ∈ AddSubgroup.zmultiples γ₀ := by
  classical
  have hcyc : IsAddCyclic N.range := AddSubgroup.isAddCyclic_iff_discreteTopology.2 inferInstance
  obtain ⟨⟨c₀, γ₁, hγ₁⟩, hgen_range⟩ := hcyc.exists_zsmul_surjective
  have hγ₁_ne : γ₁ ≠ 0 := fun h0 ↦ by
    obtain ⟨h, hh⟩ := exists_ne (0 : H)
    obtain ⟨m, hm⟩ := hgen_range ⟨N h, h, rfl⟩
    have hm' := congrArg Subtype.val hm
    simp [← hγ₁, h0] at hm'
    exact hh (hN (hm'.symm.trans (map_zero N).symm))
  have hNγ₁_ne : N γ₁ ≠ 0 := fun hz ↦ hγ₁_ne (hN (hz.trans (map_zero N).symm))
  let γ₀ : H := if 0 < N γ₁ then γ₁ else -γ₁
  have hγ₀_pos : 0 < N γ₀ := by
    dsimp only [γ₀]; split_ifs with hp
    · exact hp
    · rw [map_neg, neg_pos]; exact lt_of_le_of_ne (not_lt.1 hp) hNγ₁_ne
  have hγ₀_gen : ∀ h : H, h ∈ AddSubgroup.zmultiples γ₀ := fun h ↦ by
    obtain ⟨m, hm⟩ := hgen_range ⟨N h, h, rfl⟩
    have hm' : m • N γ₁ = N h := by simpa [← hγ₁] using congrArg Subtype.val hm
    dsimp only [γ₀]; split_ifs with hp
    · exact ⟨m, hN (by simpa using hm')⟩
    · exact ⟨-m, hN (by simpa using hm')⟩
  refine ⟨γ₀, ⟨hγ₀_pos, hγ₀_gen⟩, fun γ ⟨hγ_pos, hγ_gen⟩ ↦ ?_⟩
  obtain ⟨m, hm_eq⟩ := AddSubgroup.mem_zmultiples_iff.1 (hγ_gen γ₀)
  obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.1 (hγ₀_gen γ)
  have hmk1 : m * k = 1 := by
    have hNmk := congrArg N (show (m * k) • γ = (1 : ℤ) • γ by
      rw [mul_comm, mul_zsmul, hm_eq, hk, one_zsmul])
    rw [map_zsmul, map_zsmul, zsmul_eq_mul, zsmul_eq_mul] at hNmk
    exact Int.cast_injective (mul_right_cancel₀ hγ_pos.ne' hNmk)
  have hm_pos : 0 < m := by
    by_contra hm_le
    have hle : N (m • γ) ≤ 0 := by
      rw [map_zsmul, zsmul_eq_mul]
      exact mul_nonpos_of_nonpos_of_nonneg (Int.cast_nonpos.2 (not_lt.1 hm_le)) hγ_pos.le
    rw [hm_eq] at hle; linarith
  have hm1 : m = 1 := by
    rcases Int.isUnit_iff.1 (.of_mul_eq_one k hmk1) with rfl | rfl
    · rfl
    · omega
  rw [← hm_eq, hm1, one_zsmul]

private theorem discreteTopology_range_of_disjoint_Ioo {H : Type*} [AddCommGroup H] {N : H →+ ℝ}
    {c₀ : ℝ} (hc₀ : 0 < c₀) (hdisj : ∀ g : H, 0 < N g → c₀ ≤ N g) :
    DiscreteTopology N.range :=
  AddSubgroup.isAddCyclic_iff_discreteTopology.1 <|
    AddSubgroup.isAddCyclic_of_disjoint_Ioo_zero hc₀ <|
      Set.disjoint_left.2 fun _ ⟨g, hg⟩ hx ↦ (hdisj g (hg ▸ hx.1)).not_gt (hg ▸ hx.2)

/-- **Four-way discrete valuation ring equivalence**: over a field `F` and abelian group `H` with
injective period homomorphism `N : H →+ ℝ`, the following conditions are equivalent:
1. `nonnegSubring F N` is a discrete valuation ring (`IsDiscreteValuationRing`);
2. `nonnegSubring F N` is a principal ideal domain and not a field;
3. `nonnegSubring F N` is Noetherian and `H` is nontrivial;
4. `H` is nontrivial and `N.range` is a discrete subgroup of `ℝ`. -/
theorem isDiscreteValuationRing_nonnegSubring_tfae
    {F H : Type*} [Field F] [AddCommGroup H] {N : H →+ ℝ} [IsDomain (nonnegSubring F N)]
    (hN : Function.Injective N) :
    List.TFAE
      [IsDiscreteValuationRing (nonnegSubring F N),
       IsPrincipalIdealRing (nonnegSubring F N) ∧ ¬ IsField (nonnegSubring F N),
       IsNoetherianRing (nonnegSubring F N) ∧ Nontrivial H,
       Nontrivial H ∧ DiscreteTopology N.range] := by
  let _ : IsLocalRing (nonnegSubring F N) := isLocalRing_nonnegSubring_of_injective (R := F) hN
  let _ : ValuationRing (nonnegSubring F N) := valuationRing_nonnegSubring_of_injective (F := F) hN
  tfae_have 1 → 2
  | hdvr =>
    ⟨hdvr.toIsPrincipalIdealRing, IsDiscreteValuationRing.not_isField (nonnegSubring F N)⟩
  tfae_have 2 → 3
  | ⟨hpid, hnotF⟩ => by
    refine ⟨inferInstance, ?_⟩
    by_contra htriv
    have : Subsingleton H := not_nontrivial_iff_subsingleton.1 htriv
    have hpos_bot : posIdeal F N = ⊥ := by
      ext a
      rw [mem_posIdeal, Ideal.mem_bot, Subtype.ext_iff]
      refine ⟨fun ha ↦ ext fun h ↦ Subsingleton.elim h 0 ▸ ha 0 (map_zero N).le,
        fun ha h _ ↦ by simp [ha]⟩
    let eF : nonnegSubring F N ≃+* F :=
      (RingEquiv.quotientBot (nonnegSubring F N)).symm.trans <|
        (Ideal.quotEquivOfEq hpos_bot.symm).trans (quotientPosIdealConstRingEquivOfInjective hN)
    exact hnotF (eF.toMulEquiv.isField (Field.toIsField F))
  tfae_have 3 → 4
  | ⟨hnoeth, hnt⟩ => by
    refine ⟨hnt, ?_⟩
    have : IsBezout (nonnegSubring F N) := inferInstance
    have : IsPrincipalIdealRing (nonnegSubring F N) := inferInstance
    obtain ⟨π, hπ⟩ := IsPrincipalIdealRing.principal (posIdeal F N)
    have hpos_ne : posIdeal F N ≠ ⊥ := posIdeal_ne_bot_of_injective hN
    have hπ0 : π ≠ 0 := fun h0 ↦ hpos_ne <| by
      rw [hπ, Ideal.submodule_span_eq, h0, Ideal.span_singleton_eq_bot]
    have hπ_mem : π ∈ posIdeal F N := hπ ▸ Submodule.mem_span_singleton_self π
    refine discreteTopology_range_of_disjoint_Ioo ((mem_posIdeal_iff_order_pos hπ0).1 hπ_mem)
      fun g hg ↦ ?_
    let eg : nonnegSubring F N := ⟨single g 1, single_mem_nonnegSubring hg.le 1⟩
    have heg0 : eg ≠ 0 := fun h0 ↦ one_ne_zero (single_eq_zero_iff.1 (congrArg Subtype.val h0))
    have hdvd : π ∣ eg := by
      rw [← Ideal.mem_span_singleton, ← Ideal.submodule_span_eq, ← hπ]
      exact single_mem_posIdeal hg 1
    simpa [eg, order_single (one_ne_zero : (1 : F) ≠ 0)] using
      (dvd_iff_order_le_of_injective hN hπ0 heg0).1 hdvd
  tfae_have 4 → 1
  | ⟨hnt, hdisc⟩ => by
    obtain ⟨γ₀, ⟨hγ₀, hgen⟩, -⟩ := exists_unique_pos_generator_of_discrete hN
    let e := (ofPowerSeriesNonnegAlgEquiv F hγ₀ hgen).toRingEquiv
    exact
      { toIsPrincipalIdealRing := IsPrincipalIdealRing.of_surjective e.toRingHom e.surjective
        toIsLocalRing := inferInstance
        not_a_field' := maximalIdeal_nonnegSubring_eq_posIdeal_of_injective (F := F) hN ▸
          posIdeal_ne_bot_of_injective hN }
  tfae_finish

/-- Over a field `F` and abelian group `H` with injective `N : H →+ ℝ`, `nonnegSubring F N` is a
discrete valuation ring if and only if `H` is nontrivial and `N.range` is discrete in `ℝ`. -/
theorem isDiscreteValuationRing_nonnegSubring_iff_discrete
    {F H : Type*} [Field F] [AddCommGroup H] {N : H →+ ℝ} [IsDomain (nonnegSubring F N)]
    (hN : Function.Injective N) :
    IsDiscreteValuationRing (nonnegSubring F N) ↔ Nontrivial H ∧ DiscreteTopology N.range :=
  (isDiscreteValuationRing_nonnegSubring_tfae (F := F) hN).out 1 4

/-- Over a field `F` and abelian group `H` with injective `N : H →+ ℝ`, `nonnegSubring F N` is a
discrete valuation ring if and only if `H` is nontrivial and `N.range` is cyclic (`IsAddCyclic`). -/
theorem isDiscreteValuationRing_nonnegSubring_iff_isAddCyclic
    {F H : Type*} [Field F] [AddCommGroup H] {N : H →+ ℝ} [IsDomain (nonnegSubring F N)]
    (hN : Function.Injective N) :
    IsDiscreteValuationRing (nonnegSubring F N) ↔ Nontrivial H ∧ IsAddCyclic N.range :=
  (isDiscreteValuationRing_nonnegSubring_iff_discrete (F := F) hN).trans
    (and_congr_right' AddSubgroup.isAddCyclic_iff_discreteTopology.symm)

end DiscretePowerSeriesAndDVR

/-! ### Dense-period idempotence, non-Noetherianity, and non-adic separation -/

section DensePeriodDichotomy

/-- **Archimedean period-subgroup trichotomy**: for any additive group `H` and period homomorphism
`N : H →+ ℝ`, the period subgroup `N.range ≤ ℝ` is either trivial (`N.range = ⊥`),
nontrivial and discrete in `ℝ` (hence infinite cyclic), or dense in `ℝ`. -/
theorem range_period_trichotomy {H : Type*} [AddGroup H] (N : H →+ ℝ) :
    N.range = ⊥ ∨ (N.range ≠ ⊥ ∧ DiscreteTopology N.range) ∨
      Dense (N.range : Set ℝ) := by
  rcases N.range.dense_or_isCyclic with hdense | hcyc
  · exact Or.inr (Or.inr hdense)
  · by_cases hbot : N.range = ⊥
    · exact Or.inl hbot
    · exact Or.inr (Or.inl ⟨hbot, AddSubgroup.isAddCyclic_iff_discreteTopology.1 hcyc⟩)

/-- When `Set.range N` is dense in `ℝ`, the exponent monoid `H` is nontrivial. -/
theorem nontrivial_of_dense_range {H : Type*} [AddMonoid H] {N : H →+ ℝ}
    (hdense : Dense (Set.range N)) : Nontrivial H := by
  obtain ⟨x, hxIoo, ⟨g, rfl⟩⟩ := hdense.inter_open_nonempty (Set.Ioo (0 : ℝ) 1) isOpen_Ioo
    ⟨1 / 2, by norm_num, by norm_num⟩
  exact ⟨⟨g, 0, fun hg0 ↦ hxIoo.1.ne' (by simp [hg0])⟩⟩

section DenseInjective

variable {F H : Type*} [Field F] [AddCommGroup H] {N : H →+ ℝ}

/-- Over a field `F` with injective `N : H →+ ℝ` and `N.range` dense in `ℝ`, the maximal ideal
`posIdeal F N` is nonzero (`posIdeal F N ≠ ⊥`). -/
theorem posIdeal_ne_bot_of_dense (hN : Function.Injective N)
    (hdense : Dense (N.range : Set ℝ)) :
    posIdeal F N ≠ ⊥ := by
  have := nontrivial_of_dense_range (N := N) (by simpa using hdense)
  exact posIdeal_ne_bot_of_injective hN

/-- **Dense-period idempotence**: over a field `F` with injective `N : H →+ ℝ` and `N.range`
dense in `ℝ`, the maximal ideal `posIdeal F N` is idempotent
(`posIdeal F N * posIdeal F N = posIdeal F N`, i.e. `IsIdempotentElem (posIdeal F N)`). -/
theorem isIdempotentElem_posIdeal_of_dense (hN : Function.Injective N)
    (hdense : Dense (N.range : Set ℝ)) :
    IsIdempotentElem (posIdeal F N) := by
  let _ : IsDomain (nonnegSubring F N) := isDomain_nonnegSubring_of_injective (R := F) hN
  let _ : IsLocalRing (nonnegSubring F N) := isLocalRing_nonnegSubring_of_injective (R := F) hN
  let _ : ValuationRing (nonnegSubring F N) := valuationRing_nonnegSubring_of_injective (F := F) hN
  have hmax_eq := maximalIdeal_nonnegSubring_eq_posIdeal_of_injective (F := F) hN
  rw [← hmax_eq]
  refine TauCeti.ValuationRing.isIdempotentElem_maximalIdeal_of_not_fg fun hfg ↦ ?_
  have : IsBezout (nonnegSubring F N) := inferInstance
  obtain ⟨π, hπ⟩ := IsBezout.isPrincipal_of_FG _ (hmax_eq ▸ hfg)
  have hπ0 : π ≠ 0 := fun h0 ↦ posIdeal_ne_bot_of_dense hN hdense <| by
    rw [hπ, Ideal.submodule_span_eq, h0, Ideal.span_singleton_eq_bot]
  have hc₀ : 0 < (π : NovikovSeries F H N).order :=
    (mem_posIdeal_iff_order_pos hπ0).1 (hπ ▸ Submodule.mem_span_singleton_self π)
  obtain ⟨x, hxIoo, ⟨g, rfl⟩⟩ := hdense.inter_open_nonempty
    (Set.Ioo 0 (π : NovikovSeries F H N).order) isOpen_Ioo
    ⟨(π : NovikovSeries F H N).order / 2, half_pos hc₀, half_lt_self hc₀⟩
  let eg : nonnegSubring F N := ⟨single g 1, single_mem_nonnegSubring hxIoo.1.le 1⟩
  have heg0 : eg ≠ 0 := fun h0 ↦ one_ne_zero (single_eq_zero_iff.1 (congrArg Subtype.val h0))
  have hdvd : π ∣ eg := by
    rw [← Ideal.mem_span_singleton, ← Ideal.submodule_span_eq, ← hπ]
    exact single_mem_posIdeal hxIoo.1 1
  have hle := (dvd_iff_order_le_of_injective hN hπ0 heg0).1 hdvd
  rw [show (eg : NovikovSeries F H N) = single g 1 from rfl,
    order_single (one_ne_zero : (1 : F) ≠ 0)] at hle
  exact hle.not_gt hxIoo.2

/-- Every positive power `(posIdeal F N) ^ n` (`n ≠ 0`) equals `posIdeal F N` when `N` is
injective and `N.range` is dense in `ℝ`. -/
theorem posIdeal_pow_eq_self_of_dense (hN : Function.Injective N)
    (hdense : Dense (N.range : Set ℝ)) {n : ℕ} (hn : n ≠ 0) :
    posIdeal F N ^ n = posIdeal F N := by
  have hidem : posIdeal F N * posIdeal F N = posIdeal F N :=
    isIdempotentElem_posIdeal_of_dense (F := F) hN hdense
  induction n with
  | zero => exact absurd rfl hn
  | succ m ih =>
    by_cases hm : m = 0
    · subst hm; exact Submodule.pow_one (posIdeal F N)
    · rw [(posIdeal F N).pow_succ, ih hm]
      exact hidem

/-- Over a field `F` with injective `N : H →+ ℝ` and `N.range` dense in `ℝ`, the maximal ideal
`posIdeal F N` is not finitely generated (`¬ (posIdeal F N).FG`). -/
theorem not_fg_posIdeal_of_dense (hN : Function.Injective N)
    (hdense : Dense (N.range : Set ℝ)) :
    ¬ (posIdeal F N).FG := by
  let _ : IsDomain (nonnegSubring F N) := isDomain_nonnegSubring_of_injective (R := F) hN
  let _ : IsLocalRing (nonnegSubring F N) := isLocalRing_nonnegSubring_of_injective (R := F) hN
  let _ : ValuationRing (nonnegSubring F N) := valuationRing_nonnegSubring_of_injective (F := F) hN
  have hmax_eq := maximalIdeal_nonnegSubring_eq_posIdeal_of_injective (F := F) hN
  have hne : IsLocalRing.maximalIdeal (nonnegSubring F N) ≠ ⊥ :=
    hmax_eq ▸ posIdeal_ne_bot_of_dense hN hdense
  have hidem : IsIdempotentElem (IsLocalRing.maximalIdeal (nonnegSubring F N)) :=
    hmax_eq ▸ isIdempotentElem_posIdeal_of_dense hN hdense
  exact hmax_eq ▸ (TauCeti.ValuationRing.isIdempotentElem_maximalIdeal_iff hne).1 hidem

/-- Over a field `F` with injective `N : H →+ ℝ` and `N.range` dense in `ℝ`,
`nonnegSubring F N` is not Noetherian (`¬ IsNoetherianRing (nonnegSubring F N)`). -/
theorem not_isNoetherianRing_nonnegSubring_of_dense (hN : Function.Injective N)
    (hdense : Dense (N.range : Set ℝ)) :
    ¬ IsNoetherianRing (nonnegSubring F N) := fun hnoeth ↦
  not_fg_posIdeal_of_dense (F := F) hN hdense (hnoeth.noetherian (posIdeal F N))

/-- Over a field `F` with injective `N : H →+ ℝ` and `N.range` dense in `ℝ`,
`nonnegSubring F N` is not `posIdeal F N`-adically Hausdorff
(`¬ IsHausdorff (posIdeal F N) (nonnegSubring F N)`), since
`⋂_{n ≥ 1} (posIdeal F N)^n = posIdeal F N ≠ ⊥` (even though `nonnegSubring F N` is
Hausdorff in the period topology). -/
theorem not_isHausdorff_posIdeal_of_dense (hN : Function.Injective N)
    (hdense : Dense (N.range : Set ℝ)) :
    ¬ IsHausdorff (posIdeal F N) (nonnegSubring F N) := fun hhaus ↦ by
  obtain ⟨x, hxI, hx0⟩ := (posIdeal F N).ne_bot_iff.1 (posIdeal_ne_bot_of_dense hN hdense)
  refine hx0 (IsHausdorff.haus hhaus x fun n ↦ ?_)
  rw [SModEq.zero]
  by_cases hn : n = 0
  · subst hn; simp
  · rw [Ideal.smul_top_eq_map, show algebraMap (nonnegSubring F N) (nonnegSubring F N) =
        RingHom.id _ from rfl, Ideal.map_id, Submodule.restrictScalars_self,
      posIdeal_pow_eq_self_of_dense hN hdense hn]
    exact hxI

end DenseInjective

end DensePeriodDichotomy

/-! ### Concrete examples (discrete DVR versus dense idempotent valuation ring) -/

section ConcreteExamples

/-- Over `ℚ` on `H = ℤ` with `N = Int.castAddHom ℝ`, `nonnegSubring ℚ (Int.castAddHom ℝ)` is a
discrete valuation ring (`IsDiscreteValuationRing`) of Krull dimension `1`. -/
theorem isDiscreteValuationRing_nonnegSubring_rat_int :
    IsDiscreteValuationRing (nonnegSubring ℚ (Int.castAddHom ℝ)) ∧
      ringKrullDim (nonnegSubring ℚ (Int.castAddHom ℝ)) = 1 := by
  have hinj : Function.Injective (Int.castAddHom ℝ) := Int.cast_injective
  refine ⟨?_, ringKrullDim_nonnegSubring_of_injective hinj⟩
  have hdisc : DiscreteTopology (Int.castAddHom ℝ).range := by
    refine discreteTopology_range_of_disjoint_Ioo (c₀ := (1 : ℝ)) one_pos fun m hm ↦ ?_
    change (0 : ℝ) < (m : ℝ) at hm
    change (1 : ℝ) ≤ (m : ℝ)
    have hm1 : ((1 : ℤ) : ℝ) ≤ (m : ℝ) := Int.cast_le.2 (Int.cast_pos.1 hm)
    simpa using hm1
  exact (isDiscreteValuationRing_nonnegSubring_iff_discrete (F := ℚ) hinj).2
    ⟨inferInstance, hdisc⟩

/- Over `ℚ` on `H = ℚ` with `N = (Rat.castHom ℝ).toAddMonoidHom`, `nonnegSubring ℚ N` is a
nontrivial one-dimensional valuation domain (`IsDomain` and `PreValuationRing`) whose maximal ideal
`posIdeal` is nonzero, idempotent, and not finitely generated, and which is neither Noetherian nor
`posIdeal`-adically Hausdorff. -/
example :
    IsDomain (nonnegSubring ℚ (Rat.castHom ℝ).toAddMonoidHom) ∧
      PreValuationRing (nonnegSubring ℚ (Rat.castHom ℝ).toAddMonoidHom) ∧
      ringKrullDim (nonnegSubring ℚ (Rat.castHom ℝ).toAddMonoidHom) = 1 ∧
      posIdeal ℚ (Rat.castHom ℝ).toAddMonoidHom ≠ ⊥ ∧
      IsIdempotentElem (posIdeal ℚ (Rat.castHom ℝ).toAddMonoidHom) ∧
      ¬ (posIdeal ℚ (Rat.castHom ℝ).toAddMonoidHom).FG ∧
      ¬ IsNoetherianRing (nonnegSubring ℚ (Rat.castHom ℝ).toAddMonoidHom) ∧
      ¬ IsHausdorff (posIdeal ℚ (Rat.castHom ℝ).toAddMonoidHom)
          (nonnegSubring ℚ (Rat.castHom ℝ).toAddMonoidHom) := by
  let N : ℚ →+ ℝ := (Rat.castHom ℝ).toAddMonoidHom
  have hinj : Function.Injective N := Rat.cast_injective (α := ℝ)
  have hdense : Dense (N.range : Set ℝ) := by
    have hrange : (N.range : Set ℝ) = Set.range (Rat.cast : ℚ → ℝ) := rfl
    rw [hrange]
    exact Rat.denseRange_cast
  exact ⟨isDomain_nonnegSubring_of_injective hinj,
    preValuationRing_nonnegSubring_of_injective hinj,
    ringKrullDim_nonnegSubring_of_injective hinj,
    posIdeal_ne_bot_of_dense hinj hdense,
    isIdempotentElem_posIdeal_of_dense hinj hdense,
    not_fg_posIdeal_of_dense hinj hdense,
    not_isNoetherianRing_nonnegSubring_of_dense hinj hdense,
    not_isHausdorff_posIdeal_of_dense hinj hdense⟩

end ConcreteExamples

end TauCeti.NovikovSeries
