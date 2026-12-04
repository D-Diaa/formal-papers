module

public import PaperLib.AlgebraicGeometry.Berkovich.AdicInterop.SpectrumComparison
public import PaperLib.AlgebraicGeometry.Berkovich.TateSlice.Basic
public import PaperLib.AlgebraicGeometry.Berkovich.TateSlice.Eval
public import PaperLib.AlgebraicGeometry.AdicSpace.Berkovich
public import PaperLib.AlgebraicGeometry.AdicSpace.RankOne
public import TauCeti.AlgebraicGeometry.AdicSpace.Cont.Basic
public import TauCeti.AlgebraicGeometry.AdicSpace.Affinoid
public import TauCeti.AlgebraicGeometry.AdicSpace.Spa.RationalSubset.Basic
public import TauCeti.RingTheory.Valuation.ValuativeRel.RankLeOne

import TauCeti.Topology.Homeomorph.SetCongr

/-!
# Rank-One Adic Valuations, Hausdorff Quotients, Tate Algebras, and Affinoid Subdomains

This module bridges Huber's continuous valuation spectrum `Cont(A)`, the affinoid adic spectrum
`Spa(A, A°)`, the maximal-point Hausdorff quotient `Spa(A, A°)ₛₑₚ`, and affinoid adic spaces
`TauCeti.AdicSpace.ofPair` with both bounded Berkovich spectrum carriers
`_root_.BerkovichSpectrum A` and `AlgebraicGeometry.BerkovichSpectrum A`, and specializes the
comparison to multivariate Tate algebras `MvPowerSeries.TateAlgebra n F` and Huber/Berkovich
rational, Weierstrass, and Laurent affinoid subdomain loci.

## Main declarations

- `AlgebraicGeometry.BerkovichAdicInterop.contRankLeOne`,
  `AlgebraicGeometry.BerkovichAdicInterop.mem_spa_powerBoundedSubring_of_mem_contRankLeOne`,
  `AlgebraicGeometry.BerkovichAdicInterop.contRankLeOneHomeomorphSpaRankLeOne`:
  automatic membership of every continuous rank-at-most-one valuation on a Tate ring in
  `Spa(A, A°)` and its homeomorphism with `spaRankLeOne (powerBoundedSubring A)`.
- `AlgebraicGeometry.BerkovichAdicInterop.rankOneContToBerkovich`,
  `AlgebraicGeometry.BerkovichAdicInterop.rankOneContToAlgGeomSpectrum`,
  `AlgebraicGeometry.BerkovichAdicInterop.berkovichToRankOneCont`,
  `AlgebraicGeometry.BerkovichAdicInterop.bijective_rankOneContToBerkovich`,
  `AlgebraicGeometry.BerkovichAdicInterop.bijective_rankOneContToAlgGeomSpectrum`:
  continuous canonical bijections between `contRankLeOne A` and both Berkovich spectrum carriers.
- `AlgebraicGeometry.BerkovichAdicInterop.spaSepHomeomorphAlgGeomSpectrum`,
  `AlgebraicGeometry.BerkovichAdicInterop.hausdorffQuotient_rankOne_bridge`,
  `AlgebraicGeometry.BerkovichAdicInterop.affinoidAdicToAlgGeomSpectrum`,
  `AlgebraicGeometry.BerkovichAdicInterop.affinoidAdicToAlgGeomSpectrum_comapOfPair`:
  maximal-generalization / Hausdorff-quotient identification `Spa(A, A°)ₛₑₚ ≃ₜ ℳ(A)` and
  functorial compatibility with `TauCeti.AdicSpace.ofPairHomeomorph` and `comapOfPair`.
- `AlgebraicGeometry.BerkovichAdicInterop.tateGaussPoint`,
  `AlgebraicGeometry.BerkovichAdicInterop.tateGaussPoint_isMultiplicative`,
  `AlgebraicGeometry.BerkovichAdicInterop.tateGaussPoint_mem_spectrum`,
  `AlgebraicGeometry.BerkovichAdicInterop.tateEvalPoint`,
  `AlgebraicGeometry.BerkovichAdicInterop.tateEvalAlgGeomPoint`:
  Gauss point seminorm, Shilov maximality, and restricted power series evaluation compatibility on
  `MvPowerSeries.TateAlgebra n F`.
- `AlgebraicGeometry.BerkovichAdicInterop.berkovichRationalLocus`,
  `AlgebraicGeometry.BerkovichAdicInterop.rationalDomain_preimage_closed`,
  `AlgebraicGeometry.BerkovichAdicInterop.weierstrassLocus`,
  `AlgebraicGeometry.BerkovichAdicInterop.laurentLocus`:
  closedness, compactness, and Huber `rationalSubset` preimage compatibility for rational,
  Weierstrass, and Laurent affinoid subdomain loci.
-/

public section

universe u

open TauCeti TauCeti.Huber TauCeti.ValuationSpectrum Filter
open scoped NNReal Topology

namespace AlgebraicGeometry.BerkovichAdicInterop

/-! ### 1. Continuous Rank-One Valuations in `Cont(A)` / `Spa(A, A°)` and Both Berkovich Spectra -/

section ContinuousRankOne

/-- The locus of continuous rank-at-most-one valuations in Huber's continuous valuation spectrum
`TauCeti.ValuationSpectrum.cont A`. -/
def contRankLeOne (A : Type u) [CommRing A] [TopologicalSpace A] : Set (Spv A) :=
  {x : Spv A | x ∈ cont A ∧ @ValuativeRel.IsRankLeOne A _ x.toValuativeRel}

/-- Definitional expansion of `contRankLeOne`. -/
theorem contRankLeOne_def (A : Type u) [CommRing A] [TopologicalSpace A] :
    contRankLeOne A = {x : Spv A | x ∈ cont A ∧ @ValuativeRel.IsRankLeOne A _ x.toValuativeRel} :=
  by rfl

/-- Membership characterization for `contRankLeOne A`. -/
@[simp, grind =]
theorem mem_contRankLeOne_iff {A : Type u} [CommRing A] [TopologicalSpace A] {x : Spv A} :
    x ∈ contRankLeOne A ↔ x ∈ cont A ∧ @ValuativeRel.IsRankLeOne A _ x.toValuativeRel :=
  by rfl

/-- On any Tate ring `A`, every continuous rank-at-most-one valuation automatically satisfies
`v(a) ≤ 1` for every power-bounded element `a ∈ A°`, hence belongs to `Spa(A, A°)`. -/
theorem mem_spa_powerBoundedSubring_of_mem_contRankLeOne {A : Type u} [CommRing A]
    [TopologicalSpace A] [IsTopologicalRing A] [IsTateRing A] {x : Spv A}
    (hx : x ∈ contRankLeOne A) :
    x ∈ spa (powerBoundedSubring A) := by
  rcases hx with ⟨hx_cont, hx_rk⟩
  rw [mem_spa_iff]
  refine ⟨(mem_cont_iff x).mp hx_cont, fun a ha ↦ ?_⟩
  let _ : ValuativeRel A := x.toValuativeRel
  have _ : ValuativeRel.IsRankLeOne A := hx_rk
  by_contra hnot
  have h1lt : (1 : A) <ᵥ a := ValuativeRel.not_vle.mp hnot
  obtain ⟨ϖ, hϖ⟩ := IsTateRing.exists_isPseudoUniformizer (A := A)
  obtain ⟨u, rfl⟩ := hϖ.isUnit
  have hU_open : IsOpen {y : A | x.valuation y < x.valuation 1} :=
    (Valuation.isContinuous_def.mp ((isContinuous_def x).mp ((mem_cont_iff x).mp hx_cont))) 1
  have hU_mem : {y : A | x.valuation y < x.valuation 1} ∈ 𝓝 (0 : A) :=
    hU_open.mem_nhds (by simp)
  have hbdd : IsBounded (Set.range (a ^ · : ℕ → A)) :=
    isPowerBounded_iff.mp (mem_powerBoundedSubring.mp ha)
  obtain ⟨m, hm⟩ := hbdd.exists_pow_mul_subset hϖ.isTopologicallyNilpotent hU_mem
  have hpow : ∀ n : ℕ, a ^ n ≤ᵥ (1 : A) ^ n * ((↑u⁻¹ : A) ^ m) := fun n ↦ by
    have hmem : (u : A) ^ m * a ^ n ∈ {y : A | x.valuation y < x.valuation 1} :=
      hm (Set.mul_mem_mul (Set.mem_singleton ((u : A) ^ m)) ⟨n, rfl⟩)
    have hlt1 : x.valuation ((u : A) ^ m * a ^ n) < x.valuation 1 := hmem
    have hle1 : (u : A) ^ m * a ^ n ≤ᵥ (1 : A) :=
      (ValuationSpectrum.valuation_le_iff x _ _).mp hlt1.le
    have hmul :
        ((↑u⁻¹ : A) ^ m) * ((u : A) ^ m * a ^ n) ≤ᵥ ((↑u⁻¹ : A) ^ m) * (1 : A) :=
      ValuativeRel.mul_vle_mul_right hle1 ((↑u⁻¹ : A) ^ m)
    have hcancel : ((↑u⁻¹ : A) ^ m) * ((u : A) ^ m * a ^ n) = a ^ n := by
      calc ((↑u⁻¹ : A) ^ m) * ((u : A) ^ m * a ^ n)
          = ((↑u⁻¹ : A) * (u : A)) ^ m * a ^ n := by rw [mul_pow]; ring
        _ = (1 : A) ^ m * a ^ n := by rw [Units.inv_mul]
        _ = a ^ n := by rw [one_pow, one_mul]
    rw [hcancel, mul_one] at hmul
    simpa only [one_pow, one_mul] using hmul
  exact ValuativeRel.not_isRankLeOne_of_forall_pow_vle h1lt hpow hx_rk

/-- Canonical homeomorphism identifying `contRankLeOne A` with
`spaRankLeOne (powerBoundedSubring A)` for any Tate ring `A`. -/
def contRankLeOneHomeomorphSpaRankLeOne (A : Type u) [CommRing A] [TopologicalSpace A]
    [IsTopologicalRing A] [IsTateRing A] :
    contRankLeOne A ≃ₜ spaRankLeOne (powerBoundedSubring A) where
  toFun x := ⟨⟨x.1, mem_spa_powerBoundedSubring_of_mem_contRankLeOne x.2⟩,
    mem_spaRankLeOne_iff.mpr x.2.2⟩
  invFun y := ⟨y.1.1, ⟨(mem_cont_iff y.1.1).mpr ((mem_spa_iff _ _).mp y.1.2).1,
    mem_spaRankLeOne_iff.mp y.2⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun :=
    (continuous_subtype_val.subtype_mk _).subtype_mk _
  continuous_invFun :=
    (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _

@[simp, grind =]
theorem coe_contRankLeOneHomeomorphSpaRankLeOne {A : Type u} [CommRing A] [TopologicalSpace A]
    [IsTopologicalRing A] [IsTateRing A] (x : contRankLeOne A) :
    ((contRankLeOneHomeomorphSpaRankLeOne A x : spa (powerBoundedSubring A)) : Spv A) = x.1 :=
  by rfl

@[simp, grind =]
theorem coe_contRankLeOneHomeomorphSpaRankLeOne_symm {A : Type u} [CommRing A] [TopologicalSpace A]
    [IsTopologicalRing A] [IsTateRing A] (y : spaRankLeOne (powerBoundedSubring A)) :
    ((contRankLeOneHomeomorphSpaRankLeOne A).symm y : Spv A) = y.1.1 :=
  by rfl

end ContinuousRankOne

section RankOneContBerkovich

variable {A : Type u} [SeminormedCommRing A] [IsUltrametricDist A]

/-- Inverse map sending a bounded ultrametric multiplicative seminorm
`v : _root_.BerkovichSpectrum A` to its continuous rank-at-most-one valuation class in
`contRankLeOne A`. -/
noncomputable def berkovichToRankOneCont {ϖ : A} (hϖ : IsPseudoUniformizer ϖ)
    (v : _root_.BerkovichSpectrum A) : contRankLeOne A :=
  ⟨v.toBerkovichSeminorm.toValuationSpectrum,
    ⟨(mem_cont_iff _).mpr ((mem_spa_iff (powerBoundedSubring A) _).mp
      (toValuationSpectrum_mem_spa_powerBoundedSubring hϖ v)).1,
      isRankLeOne_toValuationSpectrum v.toBerkovichSeminorm⟩⟩

@[simp, grind =]
theorem coe_berkovichToRankOneCont {ϖ : A} (hϖ : IsPseudoUniformizer ϖ)
    (v : _root_.BerkovichSpectrum A) :
    (berkovichToRankOneCont hϖ v : Spv A) = v.toBerkovichSeminorm.toValuationSpectrum :=
  by rfl

/-- Canonical map sending every continuous rank-at-most-one valuation `x ∈ contRankLeOne A` to the
corresponding bounded ultrametric multiplicative seminorm in `_root_.BerkovichSpectrum A`,
normalized at a multiplicative pseudouniformizer `u : Aˣ`. -/
noncomputable def rankOneContToBerkovich {u : Aˣ} (hu₁ : ‖(u : A)‖ < 1)
    (hu_mul : ‖(u : A)‖ * ‖(↑u⁻¹ : A)‖ = 1) (x : contRankLeOne A) :
    _root_.BerkovichSpectrum A :=
  have : IsTateRing A := isTateRing_of_mul_inv_norm_eq_one hu₁
  spaSepHomeomorphBerkovichSpectrum hu₁ hu_mul
    (toSpaSep (le_refl (powerBoundedSubring A))
      ⟨x.1, mem_spa_powerBoundedSubring_of_mem_contRankLeOne x.2⟩)

/-- Canonical map sending every continuous rank-at-most-one valuation `x ∈ contRankLeOne A` to the
corresponding point of `AlgebraicGeometry.BerkovichSpectrum A`. -/
noncomputable def rankOneContToAlgGeomSpectrum {u : Aˣ} (hu₁ : ‖(u : A)‖ < 1)
    (hu_mul : ‖(u : A)‖ * ‖(↑u⁻¹ : A)‖ = 1) (x : contRankLeOne A) :
    AlgebraicGeometry.BerkovichSpectrum A :=
  spectrumHomeomorph A (rankOneContToBerkovich hu₁ hu_mul x)

/-- Evaluating `rankOneContToBerkovich hu₁ hu_mul x` on the normalizing unit `u` yields
`‖(u : A)‖`. -/
@[simp, grind =]
theorem rankOneContToBerkovich_apply_unit {u : Aˣ} (hu₁ : ‖(u : A)‖ < 1)
    (hu_mul : ‖(u : A)‖ * ‖(↑u⁻¹ : A)‖ = 1) (x : contRankLeOne A) :
    rankOneContToBerkovich hu₁ hu_mul x (u : A) = ‖(u : A)‖ := by
  have : IsTateRing A := isTateRing_of_mul_inv_norm_eq_one hu₁
  exact berkovichSpectrum_apply_unit_of_mul_inv_norm_eq_one hu_mul
    (rankOneContToBerkovich hu₁ hu_mul x)

/-- Recovering the Huber valuation spectrum point of `rankOneContToBerkovich hu₁ hu_mul x` returns
`x.1` identically. -/
@[simp, grind =]
theorem toValuationSpectrum_rankOneContToBerkovich {u : Aˣ} (hu₁ : ‖(u : A)‖ < 1)
    (hu_mul : ‖(u : A)‖ * ‖(↑u⁻¹ : A)‖ = 1) (x : contRankLeOne A) :
    (rankOneContToBerkovich hu₁ hu_mul x).toBerkovichSeminorm.toValuationSpectrum = x.1 := by
  have : IsTateRing A := isTateRing_of_mul_inv_norm_eq_one hu₁
  let y : spaRankLeOne (powerBoundedSubring A) :=
    contRankLeOneHomeomorphSpaRankLeOne A x
  have h1 : (rankOneContToBerkovich hu₁ hu_mul x).toBerkovichSeminorm =
      spaNormalizedSeminorm (le_refl (powerBoundedSubring A))
        (isPseudoUniformizer_of_norm_lt_one hu₁)
        (norm_pos_of_mul_inv_norm_eq_one hu_mul) hu₁ (y : spa (powerBoundedSubring A)) := by
    unfold rankOneContToBerkovich
    dsimp only
    rw [spaSepHomeomorphBerkovichSpectrum_apply, toBerkovichSeminorm_spaSepToBerkovichSpectrum,
      spaSepToBerkovichSeminorm_toSpaSep]
    rfl
  rw [h1, toValuationSpectrum_spaNormalizedSeminorm, spaMaximalGen_coe]
  rfl

/-- Recovering the Huber valuation spectrum point of `rankOneContToAlgGeomSpectrum hu₁ hu_mul x`
returns `x.1` identically. -/
@[simp, grind =]
theorem toSpv_rankOneContToAlgGeomSpectrum {u : Aˣ} (hu₁ : ‖(u : A)‖ < 1)
    (hu_mul : ‖(u : A)‖ * ‖(↑u⁻¹ : A)‖ = 1) (x : contRankLeOne A) :
    (rankOneContToAlgGeomSpectrum hu₁ hu_mul x).toSpv
        (AlgebraicGeometry.BerkovichSpectrum.mem_ultrametricLocus_iff.mpr
          (isUltrametric_of_isUltrametricDist (rankOneContToAlgGeomSpectrum hu₁ hu_mul x))) =
      x.1 := by
  unfold rankOneContToAlgGeomSpectrum
  rw [toSpv_spectrumHomeomorph, toValuationSpectrum_rankOneContToBerkovich]

/-- The prime support ideal of `rankOneContToAlgGeomSpectrum hu₁ hu_mul x` coincides with
`x.1.supp`. -/
@[simp, grind =]
theorem supportIdeal_rankOneContToAlgGeomSpectrum {u : Aˣ} (hu₁ : ‖(u : A)‖ < 1)
    (hu_mul : ‖(u : A)‖ * ‖(↑u⁻¹ : A)‖ = 1) (x : contRankLeOne A) :
    (rankOneContToAlgGeomSpectrum hu₁ hu_mul x).suppIdeal = x.1.supp := by
  unfold rankOneContToAlgGeomSpectrum
  rw [supportIdeal_eq_bridge]
  have hspv := toValuationSpectrum_rankOneContToBerkovich hu₁ hu_mul x
  rw [← hspv]
  exact (BerkovichSeminorm.supp_toValuationSpectrum _).symm

/-- `rankOneContToBerkovich hu₁ hu_mul` is continuous for the subspace topology on
`contRankLeOne A` and the Gel'fand topology on `_root_.BerkovichSpectrum A`. -/
@[continuity, fun_prop]
theorem continuous_rankOneContToBerkovich {u : Aˣ} (hu₁ : ‖(u : A)‖ < 1)
    (hu_mul : ‖(u : A)‖ * ‖(↑u⁻¹ : A)‖ = 1) :
    Continuous (rankOneContToBerkovich hu₁ hu_mul) := by
  have : IsTateRing A := isTateRing_of_mul_inv_norm_eq_one hu₁
  exact (spaSepHomeomorphBerkovichSpectrum hu₁ hu_mul).continuous.comp <|
    (continuous_toSpaSep (le_refl (powerBoundedSubring A))).comp <|
      continuous_subtype_val.subtype_mk _

/-- `rankOneContToAlgGeomSpectrum hu₁ hu_mul` is continuous into
`AlgebraicGeometry.BerkovichSpectrum A`. -/
@[continuity, fun_prop]
theorem continuous_rankOneContToAlgGeomSpectrum {u : Aˣ} (hu₁ : ‖(u : A)‖ < 1)
    (hu_mul : ‖(u : A)‖ * ‖(↑u⁻¹ : A)‖ = 1) :
    Continuous (rankOneContToAlgGeomSpectrum hu₁ hu_mul) :=
  (spectrumHomeomorph A).continuous.comp (continuous_rankOneContToBerkovich hu₁ hu_mul)

/-- `berkovichToRankOneCont` is a left inverse to `rankOneContToBerkovich`. -/
@[simp, grind =]
theorem berkovichToRankOneCont_rankOneContToBerkovich {u : Aˣ} (hu₁ : ‖(u : A)‖ < 1)
    (hu_mul : ‖(u : A)‖ * ‖(↑u⁻¹ : A)‖ = 1) (x : contRankLeOne A) :
    berkovichToRankOneCont (isPseudoUniformizer_of_norm_lt_one hu₁)
      (rankOneContToBerkovich hu₁ hu_mul x) = x :=
  Subtype.ext (toValuationSpectrum_rankOneContToBerkovich hu₁ hu_mul x)

/-- `rankOneContToBerkovich` is a left inverse to `berkovichToRankOneCont`. -/
@[simp, grind =]
theorem rankOneContToBerkovich_berkovichToRankOneCont {u : Aˣ} (hu₁ : ‖(u : A)‖ < 1)
    (hu_mul : ‖(u : A)‖ * ‖(↑u⁻¹ : A)‖ = 1) (v : _root_.BerkovichSpectrum A) :
    rankOneContToBerkovich hu₁ hu_mul
      (berkovichToRankOneCont (isPseudoUniformizer_of_norm_lt_one hu₁) v) = v := by
  have : IsTateRing A := isTateRing_of_mul_inv_norm_eq_one hu₁
  have hpu := isPseudoUniformizer_of_norm_lt_one hu₁
  unfold rankOneContToBerkovich
  dsimp only
  have hsep : toSpaSep (le_refl (powerBoundedSubring A))
      ⟨(berkovichToRankOneCont hpu v).1,
        mem_spa_powerBoundedSubring_of_mem_contRankLeOne (berkovichToRankOneCont hpu v).2⟩ =
      berkovichSpectrumToSpaSep v := by
    rw [berkovichSpectrumToSpaSep_def hpu]
    rfl
  rw [hsep, ← spaSepHomeomorphBerkovichSpectrum_symm_eq hu₁ hu_mul,
    Homeomorph.apply_symm_apply]

/-- `rankOneContToBerkovich hu₁ hu_mul` is a bijection between `contRankLeOne A` and
`_root_.BerkovichSpectrum A`. -/
theorem bijective_rankOneContToBerkovich {u : Aˣ} (hu₁ : ‖(u : A)‖ < 1)
    (hu_mul : ‖(u : A)‖ * ‖(↑u⁻¹ : A)‖ = 1) :
    Function.Bijective (rankOneContToBerkovich hu₁ hu_mul) :=
  Function.bijective_iff_has_inverse.mpr
    ⟨berkovichToRankOneCont (isPseudoUniformizer_of_norm_lt_one hu₁),
      berkovichToRankOneCont_rankOneContToBerkovich hu₁ hu_mul,
      rankOneContToBerkovich_berkovichToRankOneCont hu₁ hu_mul⟩

/-- `rankOneContToAlgGeomSpectrum hu₁ hu_mul` is a bijection between `contRankLeOne A` and
`AlgebraicGeometry.BerkovichSpectrum A`. -/
theorem bijective_rankOneContToAlgGeomSpectrum {u : Aˣ} (hu₁ : ‖(u : A)‖ < 1)
    (hu_mul : ‖(u : A)‖ * ‖(↑u⁻¹ : A)‖ = 1) :
    Function.Bijective (rankOneContToAlgGeomSpectrum hu₁ hu_mul) :=
  (spectrumHomeomorph A).bijective.comp (bijective_rankOneContToBerkovich hu₁ hu_mul)

end RankOneContBerkovich

/-! ### 2. Maximal-Generalization Quotient and `TauCeti.AdicSpace.ofPair` Compatibility -/

section HausdorffQuotientAndAffinoidAdic

/-- Over any nontrivially normed field `K`, every ultrametric commutative normed `K`-algebra `A`
with `‖(1 : A)‖ = 1` admits a canonical homeomorphism
`SpaSep (le_refl (powerBoundedSubring A)) ≃ₜ AlgebraicGeometry.BerkovichSpectrum A`. -/
noncomputable def spaSepHomeomorphAlgGeomSpectrumOfNormedAlgebra (K : Type*)
    [NontriviallyNormedField K] (A : Type u) [SeminormedCommRing A] [IsUltrametricDist A]
    [NormedAlgebra K A] [NormOneClass A] :
    have : IsTateRing A := IsTateRing.of_normedAlgebra K A
    SpaSep (le_refl (powerBoundedSubring A)) ≃ₜ AlgebraicGeometry.BerkovichSpectrum A :=
  have : IsTateRing A := IsTateRing.of_normedAlgebra K A
  (spaSepHomeomorphBerkovichSpectrumOfNormedAlgebra K A).trans (spectrumHomeomorph A)

variable {A : Type u} [SeminormedCommRing A] [IsUltrametricDist A]

/-- Canonical homeomorphism identifying the maximal-point Hausdorff quotient
`SpaSep (le_refl (powerBoundedSubring A))` with `AlgebraicGeometry.BerkovichSpectrum A`. -/
noncomputable def spaSepHomeomorphAlgGeomSpectrum {u : Aˣ} (hu₁ : ‖(u : A)‖ < 1)
    (hu_mul : ‖(u : A)‖ * ‖(↑u⁻¹ : A)‖ = 1) :
    have : IsTateRing A := isTateRing_of_mul_inv_norm_eq_one hu₁
    SpaSep (le_refl (powerBoundedSubring A)) ≃ₜ AlgebraicGeometry.BerkovichSpectrum A :=
  have : IsTateRing A := isTateRing_of_mul_inv_norm_eq_one hu₁
  (spaSepHomeomorphBerkovichSpectrum hu₁ hu_mul).trans (spectrumHomeomorph A)

@[simp, grind =]
theorem spaSepHomeomorphAlgGeomSpectrum_apply {u : Aˣ} (hu₁ : ‖(u : A)‖ < 1)
    (hu_mul : ‖(u : A)‖ * ‖(↑u⁻¹ : A)‖ = 1) :
    have : IsTateRing A := isTateRing_of_mul_inv_norm_eq_one hu₁
    ∀ q : SpaSep (le_refl (powerBoundedSubring A)),
      spaSepHomeomorphAlgGeomSpectrum hu₁ hu_mul q =
        spectrumHomeomorph A (spaSepHomeomorphBerkovichSpectrum hu₁ hu_mul q) :=
  have : IsTateRing A := isTateRing_of_mul_inv_norm_eq_one hu₁
  fun _ ↦ by rfl

@[simp, grind =]
theorem spaSepHomeomorphAlgGeomSpectrum_symm_apply {u : Aˣ} (hu₁ : ‖(u : A)‖ < 1)
    (hu_mul : ‖(u : A)‖ * ‖(↑u⁻¹ : A)‖ = 1) :
    have : IsTateRing A := isTateRing_of_mul_inv_norm_eq_one hu₁
    ∀ w : AlgebraicGeometry.BerkovichSpectrum A,
      (spaSepHomeomorphAlgGeomSpectrum hu₁ hu_mul).symm w =
        berkovichSpectrumToSpaSep ((spectrumHomeomorph A).symm w) := by
  have : IsTateRing A := isTateRing_of_mul_inv_norm_eq_one hu₁
  dsimp only
  intro w
  unfold spaSepHomeomorphAlgGeomSpectrum
  dsimp only
  rw [Homeomorph.symm_trans_apply, spaSepHomeomorphBerkovichSpectrum_symm_eq]

/-- **Maximal-generalization / Berkovich Hausdorff quotient bridge**: for every
`x : spa (powerBoundedSubring A)`, passing to the Hausdorff quotient `SpaSep` and applying
`spaSepHomeomorphAlgGeomSpectrum` equals applying `rankOneContToAlgGeomSpectrum` to the unique
rank-at-most-one maximal generization `spaMaximalGen (le_refl _) x`. -/
theorem hausdorffQuotient_rankOne_bridge {u : Aˣ} (hu₁ : ‖(u : A)‖ < 1)
    (hu_mul : ‖(u : A)‖ * ‖(↑u⁻¹ : A)‖ = 1) :
    have : IsTateRing A := isTateRing_of_mul_inv_norm_eq_one hu₁
    ∀ x : spa (powerBoundedSubring A),
      spaSepHomeomorphAlgGeomSpectrum hu₁ hu_mul
          (toSpaSep (le_refl (powerBoundedSubring A)) x) =
        rankOneContToAlgGeomSpectrum hu₁ hu_mul
          ((contRankLeOneHomeomorphSpaRankLeOne A).symm
            (spaMaximalGen (le_refl (powerBoundedSubring A)) x)) := by
  have : IsTateRing A := isTateRing_of_mul_inv_norm_eq_one hu₁
  dsimp only
  intro x
  unfold rankOneContToAlgGeomSpectrum rankOneContToBerkovich
  dsimp only
  rw [spaSepHomeomorphAlgGeomSpectrum_apply]
  congr 2
  have hsub :
      (⟨((contRankLeOneHomeomorphSpaRankLeOne A).symm
          (spaMaximalGen (le_refl (powerBoundedSubring A)) x)).1,
        mem_spa_powerBoundedSubring_of_mem_contRankLeOne
          ((contRankLeOneHomeomorphSpaRankLeOne A).symm
            (spaMaximalGen (le_refl (powerBoundedSubring A)) x)).2⟩ :
        spa (powerBoundedSubring A)) =
      (spaMaximalGen (le_refl (powerBoundedSubring A)) x : spa (powerBoundedSubring A)) :=
    Subtype.ext rfl
  rw [hsub, toSpaSep_coe_spaMaximalGen]

/-- The corresponding maximal-generalization bridge directly into `_root_.BerkovichSpectrum A`. -/
theorem hausdorffQuotient_rankOne_berkovich_bridge {u : Aˣ} (hu₁ : ‖(u : A)‖ < 1)
    (hu_mul : ‖(u : A)‖ * ‖(↑u⁻¹ : A)‖ = 1) :
    have : IsTateRing A := isTateRing_of_mul_inv_norm_eq_one hu₁
    ∀ x : spa (powerBoundedSubring A),
      spaSepHomeomorphBerkovichSpectrum hu₁ hu_mul
          (toSpaSep (le_refl (powerBoundedSubring A)) x) =
        rankOneContToBerkovich hu₁ hu_mul
          ((contRankLeOneHomeomorphSpaRankLeOne A).symm
            (spaMaximalGen (le_refl (powerBoundedSubring A)) x)) := by
  have : IsTateRing A := isTateRing_of_mul_inv_norm_eq_one hu₁
  dsimp only
  intro x
  exact (spectrumHomeomorph A).injective (hausdorffQuotient_rankOne_bridge hu₁ hu_mul x)

section AffinoidAdic

variable [IsTateRing A]

private def powerBoundedSpaCongr (R : Type u) [CommRing R] [TopologicalSpace R]
    [IsTopologicalRing R] [IsHuberRing R] :
    spa (Pair.powerBounded R).plus ≃ₜ spa (powerBoundedSubring R) :=
  Homeomorph.setCongr (congrArg spa (Pair.powerBounded_plus (A := R)))

/-- Canonical continuous surjection from the underlying topological space of the sheafy affinoid
adic space `TauCeti.AdicSpace.ofPair (Pair.powerBounded A) hS` to
`AlgebraicGeometry.BerkovichSpectrum A`, obtained by composing `TauCeti.AdicSpace.ofPairHomeomorph`
with the maximal-point Hausdorff quotient homeomorphism `spaSepHomeomorphAlgGeomSpectrum`. -/
noncomputable def affinoidAdicToAlgGeomSpectrum {u : Aˣ} (hu₁ : ‖(u : A)‖ < 1)
    (hu_mul : ‖(u : A)‖ * ‖(↑u⁻¹ : A)‖ = 1)
    (hS : IsSheafyForEveryPresentation (Pair.powerBounded A).plus) :
    (TauCeti.AdicSpace.ofPair (Pair.powerBounded A) hS).obj →
      AlgebraicGeometry.BerkovichSpectrum A :=
  fun x ↦
    spaSepHomeomorphAlgGeomSpectrum hu₁ hu_mul
      (toSpaSep (le_refl (powerBoundedSubring A))
        (powerBoundedSpaCongr A
          (TauCeti.AdicSpace.ofPairHomeomorph (Pair.powerBounded A) hS x)))

/-- `affinoidAdicToAlgGeomSpectrum` is continuous. -/
@[continuity, fun_prop]
theorem continuous_affinoidAdicToAlgGeomSpectrum {u : Aˣ} (hu₁ : ‖(u : A)‖ < 1)
    (hu_mul : ‖(u : A)‖ * ‖(↑u⁻¹ : A)‖ = 1)
    (hS : IsSheafyForEveryPresentation (Pair.powerBounded A).plus) :
    Continuous (affinoidAdicToAlgGeomSpectrum hu₁ hu_mul hS) :=
  (spaSepHomeomorphAlgGeomSpectrum hu₁ hu_mul).continuous.comp <|
    (continuous_toSpaSep (le_refl (powerBoundedSubring A))).comp <|
      (powerBoundedSpaCongr A).continuous.comp
        (TauCeti.AdicSpace.ofPairHomeomorph (Pair.powerBounded A) hS).continuous

/-- `affinoidAdicToAlgGeomSpectrum` is surjective onto `AlgebraicGeometry.BerkovichSpectrum A`. -/
theorem surjective_affinoidAdicToAlgGeomSpectrum {u : Aˣ} (hu₁ : ‖(u : A)‖ < 1)
    (hu_mul : ‖(u : A)‖ * ‖(↑u⁻¹ : A)‖ = 1)
    (hS : IsSheafyForEveryPresentation (Pair.powerBounded A).plus) :
    Function.Surjective (affinoidAdicToAlgGeomSpectrum hu₁ hu_mul hS) :=
  (spaSepHomeomorphAlgGeomSpectrum hu₁ hu_mul).surjective.comp <|
    (surjective_toSpaSep (le_refl (powerBoundedSubring A))).comp <|
      (powerBoundedSpaCongr A).surjective.comp
        (TauCeti.AdicSpace.ofPairHomeomorph (Pair.powerBounded A) hS).surjective

/-- Evaluating `affinoidAdicToAlgGeomSpectrum` at a point `x` of the affinoid adic space agrees
with applying `rankOneContToAlgGeomSpectrum` to the maximal rank-one generization of
`TauCeti.AdicSpace.ofPairHomeomorph _ _ x`. -/
theorem affinoidAdicToAlgGeomSpectrum_eq_rankOne_maximalGen {u : Aˣ} (hu₁ : ‖(u : A)‖ < 1)
    (hu_mul : ‖(u : A)‖ * ‖(↑u⁻¹ : A)‖ = 1)
    (hS : IsSheafyForEveryPresentation (Pair.powerBounded A).plus)
    (x : (TauCeti.AdicSpace.ofPair (Pair.powerBounded A) hS).obj) :
    affinoidAdicToAlgGeomSpectrum hu₁ hu_mul hS x =
      rankOneContToAlgGeomSpectrum hu₁ hu_mul
        ((contRankLeOneHomeomorphSpaRankLeOne A).symm
          (spaMaximalGen (le_refl (powerBoundedSubring A))
            (Homeomorph.setCongr (congrArg spa (Pair.powerBounded_plus (A := A)))
              (TauCeti.AdicSpace.ofPairHomeomorph (Pair.powerBounded A) hS x)))) :=
  hausdorffQuotient_rankOne_bridge hu₁ hu_mul
    (powerBoundedSpaCongr A (TauCeti.AdicSpace.ofPairHomeomorph (Pair.powerBounded A) hS x))

/-- Naturality of `affinoidAdicToAlgGeomSpectrum` with respect to morphisms of sheafy affinoid
adic spaces `TauCeti.AdicSpace.comapOfPair` induced by bounded Huber-pair morphisms. -/
theorem affinoidAdicToAlgGeomSpectrum_comapOfPair {B : Type u} [SeminormedCommRing B]
    [IsUltrametricDist B] [IsTateRing B] {uA : Aˣ} {uB : Bˣ}
    (huA₁ : ‖(uA : A)‖ < 1) (huA_mul : ‖(uA : A)‖ * ‖(↑uA⁻¹ : A)‖ = 1)
    (huB₁ : ‖(uB : B)‖ < 1) (huB_mul : ‖(uB : B)‖ * ‖(↑uB⁻¹ : B)‖ = 1)
    (hSA : IsSheafyForEveryPresentation (Pair.powerBounded A).plus)
    (hSB : IsSheafyForEveryPresentation (Pair.powerBounded B).plus)
    (φ : Pair.Hom (Pair.powerBounded A) (Pair.powerBounded B))
    (hφ_bdd : ∃ C > (0 : ℝ), ∀ a : A, ‖φ.toRingHom a‖ ≤ C * ‖a‖)
    (y : (TauCeti.AdicSpace.ofPair (Pair.powerBounded B) hSB).obj) :
    affinoidAdicToAlgGeomSpectrum huA₁ huA_mul hSA
        ((TauCeti.AdicSpace.comapOfPair hSA hSB φ).hom.base y) =
      AlgebraicGeometry.BerkovichSpectrum.comap φ.toRingHom hφ_bdd
        (affinoidAdicToAlgGeomSpectrum huB₁ huB_mul hSB y) := by
  have hpuA := isPseudoUniformizer_of_norm_lt_one huA₁
  let xB₀ : spa (Pair.powerBounded B).plus :=
    TauCeti.AdicSpace.ofPairHomeomorph (Pair.powerBounded B) hSB y
  let xB : spa (powerBoundedSubring B) := powerBoundedSpaCongr B xB₀
  let φ_spa : spa (powerBoundedSubring B) → spa (powerBoundedSubring A) :=
    fun z ↦ powerBoundedSpaCongr A (φ.spaComap ((powerBoundedSpaCongr B).symm z))
  have hφ_spa_cont : Continuous φ_spa :=
    (powerBoundedSpaCongr A).continuous.comp <|
      φ.continuous_spaComap.comp (powerBoundedSpaCongr B).symm.continuous
  let vB : _root_.BerkovichSpectrum B :=
    spaSepHomeomorphBerkovichSpectrum huB₁ huB_mul
      (toSpaSep (le_refl (powerBoundedSubring B)) xB)
  let vA : _root_.BerkovichSpectrum A := boundedComap φ.toRingHom hφ_bdd vB
  have hvA_alg :
      AlgebraicGeometry.BerkovichSpectrum.comap φ.toRingHom hφ_bdd
          (affinoidAdicToAlgGeomSpectrum huB₁ huB_mul hSB y) =
        spectrumHomeomorph A vA :=
    comap_spectrumHomeomorph_natural φ.toRingHom hφ_bdd vB
  rw [hvA_alg]
  have hbase :
      powerBoundedSpaCongr A
          (TauCeti.AdicSpace.ofPairHomeomorph (Pair.powerBounded A) hSA
            ((TauCeti.AdicSpace.comapOfPair hSA hSB φ).hom.base y)) =
        φ_spa xB := by
    rw [TauCeti.AdicSpace.ofPairHomeomorph_comapOfPair_apply hSA hSB φ y]
    change powerBoundedSpaCongr A (φ.spaComap xB₀) =
      powerBoundedSpaCongr A
        (φ.spaComap ((powerBoundedSpaCongr B).symm (powerBoundedSpaCongr B xB₀)))
    rw [Homeomorph.symm_apply_apply]
  unfold affinoidAdicToAlgGeomSpectrum
  rw [hbase, spaSepHomeomorphAlgGeomSpectrum_apply]
  congr 1
  apply _root_.BerkovichSpectrum.isClosedEmbedding_toBerkovichSeminorm.injective
  rw [spaSepHomeomorphBerkovichSpectrum_apply, toBerkovichSeminorm_spaSepToBerkovichSpectrum,
    spaSepToBerkovichSeminorm_toSpaSep]
  symm
  refine eq_spaNormalizedSeminorm_of_toValuationSpectrum_eq (le_refl (powerBoundedSubring A))
    hpuA (norm_pos_of_mul_inv_norm_eq_one huA_mul) huA₁ ?_
    (berkovichSpectrum_apply_unit_of_mul_inv_norm_eq_one huA_mul vA)
  have hvB_spv : vB.toBerkovichSeminorm.toValuationSpectrum =
      ((spaMaximalGen (le_refl (powerBoundedSubring B)) xB : spa (powerBoundedSubring B)) :
        Spv B) := by
    dsimp only [vB]
    rw [spaSepHomeomorphBerkovichSpectrum_apply, toBerkovichSeminorm_spaSepToBerkovichSpectrum,
      spaSepToBerkovichSeminorm_toSpaSep, toValuationSpectrum_spaNormalizedSeminorm]
  have hspecB :
      (spaMaximalGen (le_refl (powerBoundedSubring B)) xB : spa (powerBoundedSubring B)) ⤳ xB :=
    coe_spaMaximalGen_specializes (le_refl (powerBoundedSubring B)) xB
  have hspecA :
      φ_spa (spaMaximalGen (le_refl (powerBoundedSubring B)) xB :
          spa (powerBoundedSubring B)) ⤳
        φ_spa xB :=
    hspecB.map hφ_spa_cont
  have hmax_eq :
      spaMaximalGen (le_refl (powerBoundedSubring A))
          (φ_spa (spaMaximalGen (le_refl (powerBoundedSubring B)) xB :
            spa (powerBoundedSubring B))) =
        spaMaximalGen (le_refl (powerBoundedSubring A)) (φ_spa xB) :=
    spaMaximalGen_eq_of_specializes (le_refl (powerBoundedSubring A)) hspecA
  have hvA_sem : vA.toBerkovichSeminorm = vB.toBerkovichSeminorm.comap φ.toRingHom :=
    BerkovichSeminorm.ext fun a ↦ boundedComap_apply φ.toRingHom hφ_bdd vB a
  have hvA_spv : vA.toBerkovichSeminorm.toValuationSpectrum =
      (φ_spa (spaMaximalGen (le_refl (powerBoundedSubring B)) xB :
        spa (powerBoundedSubring B)) : Spv A) := by
    rw [hvA_sem, ← BerkovichSeminorm.toValuationSpectrum_comap φ.toRingHom vB.toBerkovichSeminorm,
      hvB_spv]
    dsimp only [φ_spa, powerBoundedSpaCongr]
    simp only [Homeomorph.setCongr_apply, Homeomorph.setCongr_symm_apply, Pair.Hom.spaComap_val]
  have hpt_eq :
      (berkovichSpectrumToSpaRankLeOne hpuA vA : spa (powerBoundedSubring A)) =
        φ_spa (spaMaximalGen (le_refl (powerBoundedSubring B)) xB :
          spa (powerBoundedSubring B)) :=
    Subtype.ext ((coe_berkovichSpectrumToSpaRankLeOne hpuA vA).trans hvA_spv)
  have hmax_vA :
      spaMaximalGen (le_refl (powerBoundedSubring A))
          (φ_spa (spaMaximalGen (le_refl (powerBoundedSubring B)) xB :
            spa (powerBoundedSubring B))) =
        berkovichSpectrumToSpaRankLeOne hpuA vA := by
    rw [← hpt_eq, spaMaximalGen_coe]
  rw [← hmax_eq, hmax_vA, coe_berkovichSpectrumToSpaRankLeOne]

end AffinoidAdic

end HausdorffQuotientAndAffinoidAdic

/-! ### 3. `MvPowerSeries.TateAlgebra` Gauss Point and Restricted Evaluation Compatibility -/

section TateAlgebraBridge

/-- The canonical Gauss point `η_{0, 1}` in
`_root_.BerkovichSpectrum (MvPowerSeries.TateAlgebra n F)` for any ultrametric commutative normed
ring `F` with multiplicative norm and `‖(1 : F)‖ = 1`. -/
noncomputable def tateGaussPoint (n : ℕ) (F : Type*) [NormedCommRing F] [IsUltrametricDist F]
    [NormMulClass F] [NormOneClass F] :
    _root_.BerkovichSpectrum (MvPowerSeries.TateAlgebra n F) where
  toBerkovichSeminorm :=
    { toFun := fun f ↦ ‖f‖
      map_zero' := norm_zero
      add_le' := fun f g ↦ norm_add_le f g
      neg' := norm_neg
      map_one' := by
        change ‖(MvPowerSeries.TateAlgebra.C (1 : F) : MvPowerSeries.TateAlgebra n F)‖ = 1
        rw [MvPowerSeries.TateAlgebra.norm_C, norm_one]
      map_mul' := norm_mul
      map_add_le_max' := MvPowerSeries.TateAlgebra.norm_add_le_max }
  le_norm' _ := le_rfl

/-- The canonical Gauss point in
`AlgebraicGeometry.BerkovichSpectrum (MvPowerSeries.TateAlgebra n F)`, matching `tateGaussPoint n F`
via `spectrumHomeomorph`. -/
noncomputable def tateGaussAlgGeomPoint (n : ℕ) (F : Type*) [NormedCommRing F] [IsUltrametricDist F]
    [NormMulClass F] [NormOneClass F] :
    AlgebraicGeometry.BerkovichSpectrum (MvPowerSeries.TateAlgebra n F) :=
  spectrumHomeomorph (MvPowerSeries.TateAlgebra n F) (tateGaussPoint n F)

variable {n : ℕ} {F : Type*} [NormedCommRing F] [IsUltrametricDist F]

/-- The Gauss norm on `MvPowerSeries.TateAlgebra n F` is multiplicative whenever the coefficient
norm on `F` is multiplicative (`[NormMulClass F]`). -/
theorem tateGaussPoint_isMultiplicative [NormMulClass F]
    (f g : MvPowerSeries.TateAlgebra n F) :
    ‖f * g‖ = ‖f‖ * ‖g‖ :=
  norm_mul f g

/-- Evaluating `tateGaussPoint n F` at `f : TateAlgebra n F` yields `‖f‖`. -/
@[simp, grind =]
theorem tateGaussPoint_apply [NormMulClass F] [NormOneClass F]
    (f : MvPowerSeries.TateAlgebra n F) :
    tateGaussPoint n F f = ‖f‖ :=
  by rfl

/-- Evaluating `tateGaussPoint n F` equals the supremum of coefficient norms. -/
theorem tateGaussPoint_eq_iSup_coeff [NormMulClass F] [NormOneClass F]
    (f : MvPowerSeries.TateAlgebra n F) :
    tateGaussPoint n F f = ⨆ I : Fin n →₀ ℕ, ‖MvPowerSeries.TateAlgebra.coeff I f‖ := by
  rw [tateGaussPoint_apply]
  exact MvPowerSeries.TateAlgebra.norm_eq_iSup_coeff f

/-- Evaluating `tateGaussPoint n F` on a constant series `C c` yields `‖c‖`. -/
theorem tateGaussPoint_C [NormMulClass F] [NormOneClass F] (c : F) :
    tateGaussPoint n F (MvPowerSeries.TateAlgebra.C c) = ‖c‖ := by
  rw [tateGaussPoint_apply]
  exact MvPowerSeries.TateAlgebra.norm_C c

/-- Evaluating `tateGaussPoint n F` on any coordinate variable `X i` yields `1`. -/
theorem tateGaussPoint_X [NormMulClass F] [NormOneClass F] (i : Fin n) :
    tateGaussPoint n F (MvPowerSeries.TateAlgebra.X i) = 1 := by
  rw [tateGaussPoint_apply]
  exact MvPowerSeries.TateAlgebra.norm_X i

/-- The prime support ideal of `tateGaussPoint n F` is the zero ideal `⊥`. -/
@[simp, grind =]
theorem supp_tateGaussPoint [NormMulClass F] [NormOneClass F] :
    (tateGaussPoint n F).toBerkovichSeminorm.supp = ⊥ := by
  ext f
  rw [BerkovichSeminorm.mem_supp_iff, Ideal.mem_bot]
  change tateGaussPoint n F f = 0 ↔ f = 0
  rw [tateGaussPoint_apply, norm_eq_zero]

/-- Evaluating `tateGaussAlgGeomPoint n F` at `f : TateAlgebra n F` yields `‖f‖`. -/
@[simp, grind =]
theorem tateGaussAlgGeomPoint_apply [NormMulClass F] [NormOneClass F]
    (f : MvPowerSeries.TateAlgebra n F) :
    tateGaussAlgGeomPoint n F f = ‖f‖ := by
  rw [tateGaussAlgGeomPoint, evalSeminorm_spectrumHomeomorph, tateGaussPoint_apply]

/-- The Gauss norm `f ↦ ‖f‖` on `MvPowerSeries.TateAlgebra n F` realizes a point in both
`_root_.BerkovichSpectrum (TateAlgebra n F)` and
`AlgebraicGeometry.BerkovichSpectrum (TateAlgebra n F)` matched by `spectrumHomeomorph`. -/
theorem tateGaussPoint_mem_spectrum [NormMulClass F] [NormOneClass F] :
    (∃ v : _root_.BerkovichSpectrum (MvPowerSeries.TateAlgebra n F), ∀ f, v f = ‖f‖) ∧
      (∃ w : AlgebraicGeometry.BerkovichSpectrum (MvPowerSeries.TateAlgebra n F),
        w = spectrumHomeomorph (MvPowerSeries.TateAlgebra n F) (tateGaussPoint n F) ∧
          ∀ f, w f = ‖f‖) :=
  ⟨⟨tateGaussPoint n F, tateGaussPoint_apply⟩,
    ⟨tateGaussAlgGeomPoint n F, rfl, tateGaussAlgGeomPoint_apply⟩⟩

/-- Shilov maximality of the Gauss point: every point of
`AlgebraicGeometry.BerkovichSpectrum (MvPowerSeries.TateAlgebra n F)` is bounded pointwise by
`tateGaussAlgGeomPoint n F`. -/
theorem apply_le_tateGaussAlgGeomPoint [NormMulClass F] [NormOneClass F]
    (v : AlgebraicGeometry.BerkovichSpectrum (MvPowerSeries.TateAlgebra n F))
    (f : MvPowerSeries.TateAlgebra n F) :
    v f ≤ tateGaussAlgGeomPoint n F f := by
  rw [tateGaussAlgGeomPoint_apply]
  exact v.apply_le_norm f

/-- Naturality of `spectrumHomeomorph` under pullback along `MvPowerSeries.TateAlgebra.aeval` for
any complete ultrametric normed commutative `F`-algebra `A` and contractive `y : Fin n → A`. -/
theorem tateAevalComap_spectrumHomeomorph_natural {A : Type*} [NormedCommRing A]
    [IsUltrametricDist A] [CompleteSpace A] [Algebra F A]
    (y : Fin n → A) (halg : ∀ c : F, ‖algebraMap F A c‖ ≤ ‖c‖) (hy : ∀ i, ‖y i‖ ≤ 1)
    (v : _root_.BerkovichSpectrum A) :
    AlgebraicGeometry.BerkovichSpectrum.comap
        (MvPowerSeries.TateAlgebra.aeval y halg hy).toRingHom
        ⟨1, zero_lt_one, fun f ↦ by
          simpa only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, one_mul] using
            MvPowerSeries.TateAlgebra.norm_aeval_le y halg hy f⟩
        (spectrumHomeomorph A v) =
      spectrumHomeomorph (MvPowerSeries.TateAlgebra n F)
        (_root_.BerkovichSpectrum.comap
          (MvPowerSeries.TateAlgebra.aeval y halg hy).toRingHom
          (fun f ↦ by
            simpa only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe] using
              MvPowerSeries.TateAlgebra.norm_aeval_le y halg hy f) v) :=
  comap_spectrumHomeomorph_contractive_natural
    (MvPowerSeries.TateAlgebra.aeval y halg hy).toRingHom
    (fun f ↦ by
      simpa only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe] using
        MvPowerSeries.TateAlgebra.norm_aeval_le y halg hy f) v

section RestrictedEvaluation

variable [CompleteSpace F]

private theorem norm_tateEvalAlgHom_le (x : Fin n → F) (hx : ∀ i, ‖x i‖ ≤ 1)
    (f : MvPowerSeries.TateAlgebra n F) :
    ‖MvPowerSeries.TateAlgebra.evalAlgHom x hx f‖ ≤ ‖f‖ :=
  MvPowerSeries.TateAlgebra.norm_aeval_le x (fun _ ↦ le_rfl) hx f

/-- Classical evaluation point in `_root_.BerkovichSpectrum (MvPowerSeries.TateAlgebra n F)`
associated to a point `x : Fin n → F` of the closed unit polydisc `∀ i, ‖x i‖ ≤ 1`. -/
noncomputable def tateEvalPoint [NormMulClass F] [NormOneClass F]
    (x : Fin n → F) (hx : ∀ i, ‖x i‖ ≤ 1) :
    _root_.BerkovichSpectrum (MvPowerSeries.TateAlgebra n F) :=
  _root_.BerkovichSpectrum.comap (MvPowerSeries.TateAlgebra.evalAlgHom x hx).toRingHom
    (norm_tateEvalAlgHom_le x hx)
    { toBerkovichSeminorm :=
        { toFun := norm
          map_zero' := norm_zero
          add_le' := norm_add_le
          neg' := norm_neg
          map_one' := norm_one
          map_mul' := norm_mul
          map_add_le_max' := IsUltrametricDist.norm_add_le_max }
      le_norm' := fun _ ↦ le_rfl }

/-- Evaluating `tateEvalPoint x hx` at `f : TateAlgebra n F` equals `‖TateAlgebra.eval f x‖`. -/
@[simp, grind =]
theorem tateEvalPoint_apply [NormMulClass F] [NormOneClass F]
    (x : Fin n → F) (hx : ∀ i, ‖x i‖ ≤ 1) (f : MvPowerSeries.TateAlgebra n F) :
    tateEvalPoint x hx f = ‖MvPowerSeries.TateAlgebra.eval f x‖ := by
  change ‖MvPowerSeries.TateAlgebra.evalAlgHom x hx f‖ = ‖MvPowerSeries.TateAlgebra.eval f x‖
  rw [MvPowerSeries.TateAlgebra.evalAlgHom_apply]

/-- Classical evaluation point in
`AlgebraicGeometry.BerkovichSpectrum (MvPowerSeries.TateAlgebra n F)`. -/
noncomputable def tateEvalAlgGeomPoint [NormMulClass F] [NormOneClass F]
    (x : Fin n → F) (hx : ∀ i, ‖x i‖ ≤ 1) :
    AlgebraicGeometry.BerkovichSpectrum (MvPowerSeries.TateAlgebra n F) :=
  spectrumHomeomorph (MvPowerSeries.TateAlgebra n F) (tateEvalPoint x hx)

/-- Evaluating `tateEvalAlgGeomPoint x hx` at `f` equals `‖TateAlgebra.eval f x‖`. -/
@[simp, grind =]
theorem tateEvalAlgGeomPoint_apply [NormMulClass F] [NormOneClass F]
    (x : Fin n → F) (hx : ∀ i, ‖x i‖ ≤ 1) (f : MvPowerSeries.TateAlgebra n F) :
    tateEvalAlgGeomPoint x hx f = ‖MvPowerSeries.TateAlgebra.eval f x‖ := by
  rw [tateEvalAlgGeomPoint, evalSeminorm_spectrumHomeomorph, tateEvalPoint_apply]

/-- Evaluating `tateEvalPoint x hx` on a coordinate variable `X i` yields `‖x i‖`. -/
theorem tateEvalPoint_X [NormMulClass F] [NormOneClass F]
    (x : Fin n → F) (hx : ∀ i, ‖x i‖ ≤ 1) (i : Fin n) :
    tateEvalPoint x hx (MvPowerSeries.TateAlgebra.X i) = ‖x i‖ := by
  rw [tateEvalPoint_apply, MvPowerSeries.TateAlgebra.eval_X]

/-- Evaluating `tateEvalPoint x hx` on a constant series `C c` yields `‖c‖`. -/
theorem tateEvalPoint_C [NormMulClass F] [NormOneClass F]
    (x : Fin n → F) (hx : ∀ i, ‖x i‖ ≤ 1) (c : F) :
    tateEvalPoint x hx (MvPowerSeries.TateAlgebra.C c) = ‖c‖ := by
  rw [tateEvalPoint_apply, MvPowerSeries.TateAlgebra.eval_C]

/-- Evaluating `tateEvalPoint` at the origin `0 : Fin n → F` recovers `‖constantCoeff f‖`. -/
theorem tateEvalPoint_zero_apply [NormMulClass F] [NormOneClass F]
    (f : MvPowerSeries.TateAlgebra n F) :
    tateEvalPoint (n := n) (F := F) (0 : Fin n → F) (fun _ ↦ by simp) f =
      ‖MvPowerSeries.TateAlgebra.constantCoeff f‖ := by
  rw [tateEvalPoint_apply, MvPowerSeries.TateAlgebra.eval_zero]

/-- Every classical evaluation point is bounded pointwise by the Gauss point
`tateGaussPoint n F`. -/
theorem tateEvalPoint_le_tateGaussPoint [NormMulClass F] [NormOneClass F]
    (x : Fin n → F) (hx : ∀ i, ‖x i‖ ≤ 1) (f : MvPowerSeries.TateAlgebra n F) :
    tateEvalPoint x hx f ≤ tateGaussPoint n F f :=
  (tateEvalPoint x hx).le_norm f

/-- Continuity of the classical-point embedding `{x : Fin n → F // ∀ i, ‖x i‖ ≤ 1} →
_root_.BerkovichSpectrum (MvPowerSeries.TateAlgebra n F)` via uniform approximation by partial
sums of monomials. -/
theorem continuous_tateEvalPoint [NormMulClass F] [NormOneClass F] :
    Continuous (fun x : {x : Fin n → F // ∀ i, ‖x i‖ ≤ 1} ↦ tateEvalPoint x.1 x.2) := by
  refine _root_.BerkovichSpectrum.isClosedEmbedding_coe.isInducing.continuous_iff.mpr <|
    continuous_pi fun f ↦ ?_
  have hfun : (fun x : {x : Fin n → F // ∀ i, ‖x i‖ ≤ 1} ↦
      (DFunLike.coe ∘ fun y : {x : Fin n → F // ∀ i, ‖x i‖ ≤ 1} ↦ tateEvalPoint y.1 y.2) x f) =
      fun x ↦ ‖MvPowerSeries.TateAlgebra.eval f x.1‖ :=
    funext fun x ↦ tateEvalPoint_apply x.1 x.2 f
  rw [hfun]
  refine continuous_norm.comp ?_
  rw [continuous_iff_continuousAt]
  intro x₀
  rw [Metric.continuousAt_iff]
  intro ε hε
  let S : Finset (Fin n →₀ ℕ) :=
    (MvPowerSeries.TateAlgebra.finite_le_norm_coeff f (half_pos hε)).toFinset
  let p : MvPowerSeries.TateAlgebra n F :=
    ∑ I ∈ S, MvPowerSeries.TateAlgebra.monomial I (MvPowerSeries.TateAlgebra.coeff I f)
  let r : MvPowerSeries.TateAlgebra n F := f - p
  have hr_norm : ‖r‖ < ε := by
    rw [MvPowerSeries.TateAlgebra.norm_lt_iff]
    intro I
    have hcoeff_p :
        MvPowerSeries.TateAlgebra.coeff I p =
          if I ∈ S then MvPowerSeries.TateAlgebra.coeff I f else 0 := by
      simp only [p, map_sum, MvPowerSeries.TateAlgebra.coeff_monomial, Finset.sum_ite_eq]
    have hcoeff_r : MvPowerSeries.TateAlgebra.coeff I r =
        if I ∈ S then 0 else MvPowerSeries.TateAlgebra.coeff I f := by
      simp only [r, map_sub, hcoeff_p]
      split_ifs <;> simp
    rw [hcoeff_r]
    split_ifs with hI
    · simpa using hε
    · have hnot : ¬ (ε / 2 ≤ ‖MvPowerSeries.TateAlgebra.coeff I f‖) := by
        simpa only [S, Set.Finite.mem_toFinset, Set.mem_ofPred_eq] using hI
      linarith [not_le.mp hnot]
  have hp_cont : Continuous (fun x : {x : Fin n → F // ∀ i, ‖x i‖ ≤ 1} ↦
      MvPowerSeries.TateAlgebra.eval p x.1) := by
    have hpfun : (fun x : {x : Fin n → F // ∀ i, ‖x i‖ ≤ 1} ↦
        MvPowerSeries.TateAlgebra.eval p x.1) =
        fun x ↦ ∑ I ∈ S, MvPowerSeries.TateAlgebra.coeff I f * ∏ i : Fin n, x.1 i ^ I i := by
      funext x
      rw [← MvPowerSeries.TateAlgebra.evalAlgHom_apply x.1 x.2 p]
      simp only [p, map_sum, MvPowerSeries.TateAlgebra.evalAlgHom_apply,
        MvPowerSeries.TateAlgebra.eval_monomial]
    rw [hpfun]
    have hprod_cont : ∀ I : Fin n →₀ ℕ,
        Continuous (fun x : {x : Fin n → F // ∀ i, ‖x i‖ ≤ 1} ↦ ∏ i : Fin n, x.1 i ^ I i) := by
      intro I
      induction (Finset.univ : Finset (Fin n)) using Finset.induction_on with
      | empty => simpa only [Finset.prod_empty] using continuous_const
      | @insert i s hi hs =>
        simp only [Finset.prod_insert hi]
        exact Continuous.mul
          (Continuous.pow (f := fun x : {x : Fin n → F // ∀ j, ‖x j‖ ≤ 1} ↦ x.1 i)
            ((continuous_apply i).comp continuous_subtype_val) (I i))
          hs
    induction S using Finset.induction_on with
    | empty => simpa only [Finset.sum_empty] using continuous_const
    | @insert I s hI hs =>
      simp only [Finset.sum_insert hI]
      exact Continuous.add (Continuous.mul continuous_const (hprod_cont I)) hs
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp hp_cont.continuousAt ε hε
  refine ⟨δ, hδ_pos, fun x hx_dist ↦ ?_⟩
  rw [dist_eq_norm]
  have hsplit : MvPowerSeries.TateAlgebra.eval f x.1 - MvPowerSeries.TateAlgebra.eval f x₀.1 =
      (MvPowerSeries.TateAlgebra.eval p x.1 - MvPowerSeries.TateAlgebra.eval p x₀.1) +
        (MvPowerSeries.TateAlgebra.eval r x.1 - MvPowerSeries.TateAlgebra.eval r x₀.1) := by
    have hf_eq : f = p + r := by simp [r]
    have h1 := map_add (MvPowerSeries.TateAlgebra.evalAlgHom x.1 x.2) p r
    have h2 := map_add (MvPowerSeries.TateAlgebra.evalAlgHom x₀.1 x₀.2) p r
    simp only [MvPowerSeries.TateAlgebra.evalAlgHom_apply, ← hf_eq] at h1 h2
    rw [h1, h2]
    ring
  rw [hsplit]
  have hrx : ‖MvPowerSeries.TateAlgebra.eval r x.1‖ < ε := by
    rw [← MvPowerSeries.TateAlgebra.evalAlgHom_apply x.1 x.2 r]
    exact (norm_tateEvalAlgHom_le x.1 x.2 r).trans_lt hr_norm
  have hrx₀ : ‖MvPowerSeries.TateAlgebra.eval r x₀.1‖ < ε := by
    rw [← MvPowerSeries.TateAlgebra.evalAlgHom_apply x₀.1 x₀.2 r]
    exact (norm_tateEvalAlgHom_le x₀.1 x₀.2 r).trans_lt hr_norm
  have hp_lt :
      ‖MvPowerSeries.TateAlgebra.eval p x.1 - MvPowerSeries.TateAlgebra.eval p x₀.1‖ < ε := by
    simpa only [dist_eq_norm] using hδ hx_dist
  have hr_diff :
      ‖MvPowerSeries.TateAlgebra.eval r x.1 - MvPowerSeries.TateAlgebra.eval r x₀.1‖ < ε := by
    rw [sub_eq_add_neg]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt (by rw [norm_neg]; exact max_lt hrx hrx₀)
  exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt hp_lt hr_diff)

end RestrictedEvaluation

end TateAlgebraBridge

/-! ### 4. Huber Rational, Weierstrass, and Laurent Affinoid Subdomain Loci -/

section AffinoidSubdomainLoci

variable {A : Type*} [SeminormedCommRing A]

/-- The Berkovich rational-domain locus `{v ∈ ℳ(A) | (∀ t ∈ T, v t ≤ v s) ∧ v s ≠ 0}` associated
to a finite numerator set `T : Finset A` and denominator `s : A`. -/
def berkovichRationalLocus (T : Finset A) (s : A) :
    Set (AlgebraicGeometry.BerkovichSpectrum A) :=
  {v : AlgebraicGeometry.BerkovichSpectrum A | (∀ t ∈ T, v t ≤ v s) ∧ v s ≠ 0}

/-- Definitional expansion of `berkovichRationalLocus`. -/
theorem berkovichRationalLocus_def (T : Finset A) (s : A) :
    berkovichRationalLocus T s =
      {v : AlgebraicGeometry.BerkovichSpectrum A | (∀ t ∈ T, v t ≤ v s) ∧ v s ≠ 0} :=
  by rfl

/-- Membership characterization for `berkovichRationalLocus T s`. -/
@[simp, grind =]
theorem mem_berkovichRationalLocus_iff {T : Finset A} {s : A}
    {v : AlgebraicGeometry.BerkovichSpectrum A} :
    v ∈ berkovichRationalLocus T s ↔ (∀ t ∈ T, v t ≤ v s) ∧ v s ≠ 0 :=
  by rfl

/-- When `insert s T` generates the unit ideal `⊤`, any `v ∈ AlgebraicGeometry.BerkovichSpectrum A`
satisfying `∀ t ∈ T, v t ≤ v s` automatically satisfies `v s ≠ 0`. -/
theorem ne_zero_of_forall_le_of_span_eq_top {T : Finset A} {s : A}
    (hspan : Ideal.span (insert s (T : Set A)) = ⊤)
    {v : AlgebraicGeometry.BerkovichSpectrum A} (hv : ∀ t ∈ T, v t ≤ v s) :
    v s ≠ 0 := by
  intro hs0
  have hle : Ideal.span (insert s (T : Set A)) ≤ v.suppIdeal := by
    rw [Ideal.span_le]
    intro a ha
    rw [SetLike.mem_coe, AlgebraicGeometry.BerkovichSpectrum.mem_suppIdeal_iff]
    rcases Set.mem_insert_iff.mp ha with rfl | haT
    · exact hs0
    · exact le_antisymm ((hv a haT).trans_eq hs0) (v.apply_nonneg a)
  rw [hspan, top_le_iff] at hle
  exact v.instIsPrimeSuppIdeal.ne_top hle

/-- When `Ideal.span (insert s (T : Set A)) = ⊤`, the nonvanishing condition `v s ≠ 0` is redundant
and `berkovichRationalLocus T s` equals the finite intersection `⋂ t ∈ T, {v | v t ≤ v s}`. -/
theorem berkovichRationalLocus_eq_iInter_of_span_eq_top {T : Finset A} {s : A}
    (hspan : Ideal.span (insert s (T : Set A)) = ⊤) :
    berkovichRationalLocus T s =
      ⋂ t ∈ T, {v : AlgebraicGeometry.BerkovichSpectrum A | v t ≤ v s} := by
  ext v
  simp only [mem_berkovichRationalLocus_iff, Set.mem_iInter, Set.mem_ofPred_eq]
  exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, ne_zero_of_forall_le_of_span_eq_top hspan h⟩⟩

/-- The Weierstrass affinoid subdomain locus `{v ∈ ℳ(A) | ∀ f ∈ F, v f ≤ 1}`. -/
def weierstrassLocus (F : Finset A) : Set (AlgebraicGeometry.BerkovichSpectrum A) :=
  {v : AlgebraicGeometry.BerkovichSpectrum A | ∀ f ∈ F, v f ≤ 1}

/-- Definitional expansion of `weierstrassLocus`. -/
theorem weierstrassLocus_def (F : Finset A) :
    weierstrassLocus F = {v : AlgebraicGeometry.BerkovichSpectrum A | ∀ f ∈ F, v f ≤ 1} :=
  by rfl

/-- Membership characterization for `weierstrassLocus F`. -/
@[simp, grind =]
theorem mem_weierstrassLocus_iff {F : Finset A} {v : AlgebraicGeometry.BerkovichSpectrum A} :
    v ∈ weierstrassLocus F ↔ ∀ f ∈ F, v f ≤ 1 :=
  by rfl

/-- Every Weierstrass locus `weierstrassLocus F` is a rational locus with denominator `1`. -/
theorem weierstrassLocus_eq_berkovichRationalLocus (F : Finset A) :
    weierstrassLocus F = berkovichRationalLocus F 1 := by
  ext v
  simp only [mem_weierstrassLocus_iff, mem_berkovichRationalLocus_iff, v.map_one]
  exact ⟨fun h ↦ ⟨h, one_ne_zero⟩, fun h ↦ h.1⟩

/-- Every Weierstrass locus `weierstrassLocus F` is closed in
`AlgebraicGeometry.BerkovichSpectrum A`. -/
theorem isClosed_weierstrassLocus (F : Finset A) :
    IsClosed (weierstrassLocus F) := by
  have hEq : weierstrassLocus F =
      ⋂ f ∈ F, {v : AlgebraicGeometry.BerkovichSpectrum A | v f ≤ 1} := by
    ext v; simp
  rw [hEq]
  exact isClosed_biInter fun f _ ↦
    isClosed_le (AlgebraicGeometry.BerkovichSpectrum.continuous_eval f) continuous_const

/-- Every Weierstrass locus `weierstrassLocus F` is compact in
`AlgebraicGeometry.BerkovichSpectrum A`. -/
theorem isCompact_weierstrassLocus (F : Finset A) :
    IsCompact (weierstrassLocus F) :=
  (isClosed_weierstrassLocus F).isCompact

/-- The Laurent affinoid subdomain locus
`{v ∈ ℳ(A) | (∀ f ∈ F, v f ≤ 1) ∧ (∀ g ∈ G, 1 ≤ v g)}`. -/
def laurentLocus (F G : Finset A) : Set (AlgebraicGeometry.BerkovichSpectrum A) :=
  {v : AlgebraicGeometry.BerkovichSpectrum A | (∀ f ∈ F, v f ≤ 1) ∧ (∀ g ∈ G, 1 ≤ v g)}

/-- Definitional expansion of `laurentLocus`. -/
theorem laurentLocus_def (F G : Finset A) :
    laurentLocus F G =
      {v : AlgebraicGeometry.BerkovichSpectrum A | (∀ f ∈ F, v f ≤ 1) ∧ (∀ g ∈ G, 1 ≤ v g)} :=
  by rfl

/-- Membership characterization for `laurentLocus F G`. -/
@[simp, grind =]
theorem mem_laurentLocus_iff {F G : Finset A} {v : AlgebraicGeometry.BerkovichSpectrum A} :
    v ∈ laurentLocus F G ↔ (∀ f ∈ F, v f ≤ 1) ∧ (∀ g ∈ G, 1 ≤ v g) :=
  by rfl

/-- `laurentLocus F G` decomposes as the intersection of `weierstrassLocus F` with the rational
loci `berkovichRationalLocus {1} g` for `g ∈ G`. -/
theorem laurentLocus_eq_weierstrass_inter (F G : Finset A) :
    laurentLocus F G = weierstrassLocus F ∩ ⋂ g ∈ G, berkovichRationalLocus {1} g := by
  ext v
  simp only [mem_laurentLocus_iff, Set.mem_inter_iff, mem_weierstrassLocus_iff, Set.mem_iInter,
    mem_berkovichRationalLocus_iff, Finset.mem_singleton, forall_eq, v.map_one]
  refine ⟨fun ⟨hF, hG⟩ ↦ ⟨hF, fun g hg ↦ ⟨hG g hg, (zero_lt_one.trans_le (hG g hg)).ne'⟩⟩,
    fun ⟨hF, hG⟩ ↦ ⟨hF, fun g hg ↦ (hG g hg).1⟩⟩

/-- Every Laurent locus `laurentLocus F G` is closed in `AlgebraicGeometry.BerkovichSpectrum A`. -/
theorem isClosed_laurentLocus (F G : Finset A) :
    IsClosed (laurentLocus F G) := by
  have hEq : laurentLocus F G =
      weierstrassLocus F ∩ ⋂ g ∈ G, {v : AlgebraicGeometry.BerkovichSpectrum A | 1 ≤ v g} := by
    ext v; simp
  rw [hEq]
  refine (isClosed_weierstrassLocus F).inter (isClosed_biInter fun g _ ↦ ?_)
  exact isClosed_le continuous_const (AlgebraicGeometry.BerkovichSpectrum.continuous_eval g)

/-- Every Laurent locus `laurentLocus F G` is compact in `AlgebraicGeometry.BerkovichSpectrum A`. -/
theorem isCompact_laurentLocus (F G : Finset A) :
    IsCompact (laurentLocus F G) :=
  (isClosed_laurentLocus F G).isCompact

variable [IsUltrametricDist A]

/-- On any ultrametric commutative seminormed ring `A` admitting a pseudouniformizer `ϖ`, the
preimage of Huber's rational subset `rationalSubset (powerBoundedSubring A) T s` under the
canonical map `v ↦ v.toSpv _` from `AlgebraicGeometry.BerkovichSpectrum A` equals
`berkovichRationalLocus T s`. -/
theorem preimage_toSpv_rationalSubset_eq_berkovichRationalLocus {ϖ : A}
    (hϖ : IsPseudoUniformizer ϖ) (T : Finset A) (s : A) :
    (fun v : AlgebraicGeometry.BerkovichSpectrum A ↦
        v.toSpv (AlgebraicGeometry.BerkovichSpectrum.mem_ultrametricLocus_iff.mpr
          (isUltrametric_of_isUltrametricDist v))) ⁻¹'
        rationalSubset (powerBoundedSubring A) T s =
      berkovichRationalLocus T s := by
  ext v
  simp only [Set.mem_preimage, mem_rationalSubset_iff, mem_berkovichRationalLocus_iff]
  have hspv :
      v.toSpv (AlgebraicGeometry.BerkovichSpectrum.mem_ultrametricLocus_iff.mpr
          (isUltrametric_of_isUltrametricDist v)) =
        ((spectrumHomeomorph A).symm v).toBerkovichSeminorm.toValuationSpectrum := by
    have h := toSpv_spectrumHomeomorph ((spectrumHomeomorph A).symm v)
    simpa only [Homeomorph.apply_symm_apply] using h
  have hmem_spa :
      v.toSpv (AlgebraicGeometry.BerkovichSpectrum.mem_ultrametricLocus_iff.mpr
          (isUltrametric_of_isUltrametricDist v)) ∈ spa (powerBoundedSubring A) := by
    rw [hspv]
    exact toValuationSpectrum_mem_spa_powerBoundedSubring hϖ ((spectrumHomeomorph A).symm v)
  have hvle_iff : ∀ a b : A,
      (v.toSpv (AlgebraicGeometry.BerkovichSpectrum.mem_ultrametricLocus_iff.mpr
          (isUltrametric_of_isUltrametricDist v))).toValuativeRel.vle a b ↔ v a ≤ v b := by
    intro a b
    rw [hspv, BerkovichSeminorm.vle_toValuationSpectrum_iff]
    change (spectrumHomeomorph A).symm v a ≤ (spectrumHomeomorph A).symm v b ↔ v a ≤ v b
    rw [evalSeminorm_spectrumHomeomorph_symm, evalSeminorm_spectrumHomeomorph_symm]
  constructor
  · rintro ⟨_, hT, hs⟩
    refine ⟨fun t ht ↦ (hvle_iff t s).mp (hT t ht), fun hs0 ↦ hs ?_⟩
    exact (hvle_iff s 0).mpr (by rw [hs0, v.map_zero])
  · rintro ⟨hT, hs⟩
    refine ⟨hmem_spa, fun t ht ↦ (hvle_iff t s).mpr (hT t ht), fun hs0 ↦ hs ?_⟩
    have hle := (hvle_iff s 0).mp hs0
    rw [v.map_zero] at hle
    exact le_antisymm hle (v.apply_nonneg s)

/-- **Closedness of rational-domain preimages in the Berkovich spectrum**: for any finite `T` and
`s : A` such that `Ideal.span (insert s (T : Set A)) = ⊤`, the preimage of Huber's rational subset
`rationalSubset (powerBoundedSubring A) T s` in `AlgebraicGeometry.BerkovichSpectrum A` is
closed. -/
theorem rationalDomain_preimage_closed {ϖ : A} (hϖ : IsPseudoUniformizer ϖ)
    (T : Finset A) (s : A) (hspan : Ideal.span (insert s (T : Set A)) = ⊤) :
    IsClosed ((fun v : AlgebraicGeometry.BerkovichSpectrum A ↦
        v.toSpv (AlgebraicGeometry.BerkovichSpectrum.mem_ultrametricLocus_iff.mpr
          (isUltrametric_of_isUltrametricDist v))) ⁻¹'
        rationalSubset (powerBoundedSubring A) T s) := by
  rw [preimage_toSpv_rationalSubset_eq_berkovichRationalLocus hϖ T s,
    berkovichRationalLocus_eq_iInter_of_span_eq_top hspan]
  refine isClosed_biInter fun t _ ↦ ?_
  exact isClosed_le (AlgebraicGeometry.BerkovichSpectrum.continuous_eval t)
    (AlgebraicGeometry.BerkovichSpectrum.continuous_eval s)

/-- Every Berkovich rational-domain preimage under `Ideal.span (insert s (T : Set A)) = ⊤` is
compact in `AlgebraicGeometry.BerkovichSpectrum A`. -/
theorem rationalDomain_preimage_compact {ϖ : A} (hϖ : IsPseudoUniformizer ϖ)
    (T : Finset A) (s : A) (hspan : Ideal.span (insert s (T : Set A)) = ⊤) :
    IsCompact ((fun v : AlgebraicGeometry.BerkovichSpectrum A ↦
        v.toSpv (AlgebraicGeometry.BerkovichSpectrum.mem_ultrametricLocus_iff.mpr
          (isUltrametric_of_isUltrametricDist v))) ⁻¹'
        rationalSubset (powerBoundedSubring A) T s) :=
  (rationalDomain_preimage_closed hϖ T s hspan).isCompact

/-- On an ultrametric Tate ring, the Huber openness condition
`IsOpen (Ideal.span (T : Set A) : Set A)` automatically forces
`Ideal.span (insert s (T : Set A)) = ⊤`, so the preimage of every `spaRationalFamily` member in
`AlgebraicGeometry.BerkovichSpectrum A` is closed. -/
theorem rationalDomain_preimage_closed_of_isOpen_span {ϖ : A} (hϖ : IsPseudoUniformizer ϖ)
    (T : Finset A) (s : A) (hopen : IsOpen (Ideal.span (T : Set A) : Set A)) :
    IsClosed ((fun v : AlgebraicGeometry.BerkovichSpectrum A ↦
        v.toSpv (AlgebraicGeometry.BerkovichSpectrum.mem_ultrametricLocus_iff.mpr
          (isUltrametric_of_isUltrametricDist v))) ⁻¹'
        rationalSubset (powerBoundedSubring A) T s) := by
  have hT_top : Ideal.span (T : Set A) = ⊤ := by
    have h0 : (Ideal.span (T : Set A) : Set A) ∈ 𝓝 (0 : A) :=
      hopen.mem_nhds (Ideal.zero_mem _)
    obtain ⟨n, hn⟩ := (hϖ.isTopologicallyNilpotent.eventually h0).exists
    exact Ideal.eq_top_of_isUnit_mem _ hn (hϖ.isUnit.pow n)
  have hspan : Ideal.span (insert s (T : Set A)) = ⊤ := by
    rw [eq_top_iff, ← hT_top]
    exact Ideal.span_mono (Set.subset_insert s (T : Set A))
  exact rationalDomain_preimage_closed hϖ T s hspan

/-- The Weierstrass locus equals the preimage of Huber's rational subset
`rationalSubset (powerBoundedSubring A) F 1`. -/
theorem preimage_toSpv_weierstrass_eq {ϖ : A} (hϖ : IsPseudoUniformizer ϖ) (F : Finset A) :
    (fun v : AlgebraicGeometry.BerkovichSpectrum A ↦
        v.toSpv (AlgebraicGeometry.BerkovichSpectrum.mem_ultrametricLocus_iff.mpr
          (isUltrametric_of_isUltrametricDist v))) ⁻¹'
        rationalSubset (powerBoundedSubring A) F 1 =
      weierstrassLocus F := by
  rw [preimage_toSpv_rationalSubset_eq_berkovichRationalLocus hϖ F 1,
    weierstrassLocus_eq_berkovichRationalLocus]

/-- `laurentLocus F G` coincides with the preimage of the intersection of Huber's rational subsets
`rationalSubset (powerBoundedSubring A) F 1` and
`⋂ g ∈ G, rationalSubset (powerBoundedSubring A) {1} g`. -/
theorem preimage_toSpv_laurent_eq {ϖ : A} (hϖ : IsPseudoUniformizer ϖ) (F G : Finset A) :
    (fun v : AlgebraicGeometry.BerkovichSpectrum A ↦
        v.toSpv (AlgebraicGeometry.BerkovichSpectrum.mem_ultrametricLocus_iff.mpr
          (isUltrametric_of_isUltrametricDist v))) ⁻¹'
        (rationalSubset (powerBoundedSubring A) F 1 ∩
          ⋂ g ∈ G, rationalSubset (powerBoundedSubring A) {1} g) =
      laurentLocus F G := by
  rw [Set.preimage_inter, Set.preimage_iInter₂, preimage_toSpv_weierstrass_eq hϖ F]
  simp_rw [preimage_toSpv_rationalSubset_eq_berkovichRationalLocus hϖ]
  exact (laurentLocus_eq_weierstrass_inter F G).symm

end AffinoidSubdomainLoci

/-! ### 5. Concrete Non-Vacuity Witnesses on `ℚ_[p]` and `MvPowerSeries.TateAlgebra 1 ℚ_[p]` -/

section ConcreteWitnesses

/-- Concrete non-vacuity witness on `ℚ_[p]`: there exists a multiplicative pseudouniformizer
`u : ℚ_[p]ˣ` (`p`) for which the `p`-adic valuation point in `contRankLeOne ℚ_[p]` maps under
`rankOneContToBerkovich` to `_root_.BerkovichSpectrum.ofNorm` and under
`rankOneContToAlgGeomSpectrum` to `spectrumHomeomorph ℚ_[p] _root_.BerkovichSpectrum.ofNorm`. -/
theorem padic_rankOneContToBerkovich_ofNorm (p : ℕ) [Fact p.Prime] :
    ∃ (u : ℚ_[p]ˣ) (hu₁ : ‖(u : ℚ_[p])‖ < 1) (hu_mul : ‖(u : ℚ_[p])‖ * ‖(↑u⁻¹ : ℚ_[p])‖ = 1),
      let x := berkovichToRankOneCont (isPseudoUniformizer_of_norm_lt_one hu₁)
        (_root_.BerkovichSpectrum.ofNorm : _root_.BerkovichSpectrum ℚ_[p])
      rankOneContToBerkovich hu₁ hu_mul x = _root_.BerkovichSpectrum.ofNorm ∧
        rankOneContToAlgGeomSpectrum hu₁ hu_mul x =
          spectrumHomeomorph ℚ_[p] _root_.BerkovichSpectrum.ofNorm := by
  have hp0 : (p : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  let u : ℚ_[p]ˣ := Units.mk0 (p : ℚ_[p]) hp0
  have hu₁ : ‖(u : ℚ_[p])‖ < 1 := by
    change ‖(p : ℚ_[p])‖ < 1
    rw [Padic.norm_p]
    exact inv_lt_one_of_one_lt₀ (Nat.one_lt_cast.mpr (Fact.out : p.Prime).one_lt)
  have hu_mul : ‖(u : ℚ_[p])‖ * ‖(↑u⁻¹ : ℚ_[p])‖ = 1 := by
    change ‖(p : ℚ_[p])‖ * ‖(p : ℚ_[p])⁻¹‖ = 1
    rw [norm_inv, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hp0)]
  refine ⟨u, hu₁, hu_mul, rankOneContToBerkovich_berkovichToRankOneCont hu₁ hu_mul _, ?_⟩
  unfold rankOneContToAlgGeomSpectrum
  rw [rankOneContToBerkovich_berkovichToRankOneCont hu₁ hu_mul]

/-- Concrete Hausdorff-quotient witness on `ℚ_[p]`: `hausdorffQuotient_rankOne_bridge` evaluates
faithfully on the `p`-adic valuation point of `spa (powerBoundedSubring ℚ_[p])`. -/
theorem padic_hausdorffQuotient_bridge_witness (p : ℕ) [Fact p.Prime] :
    ∃ (u : ℚ_[p]ˣ) (hu₁ : ‖(u : ℚ_[p])‖ < 1) (hu_mul : ‖(u : ℚ_[p])‖ * ‖(↑u⁻¹ : ℚ_[p])‖ = 1),
      have : IsTateRing ℚ_[p] := isTateRing_of_mul_inv_norm_eq_one hu₁
      let v₀ : _root_.BerkovichSpectrum ℚ_[p] := _root_.BerkovichSpectrum.ofNorm
      let x : spa (powerBoundedSubring ℚ_[p]) :=
        ⟨v₀.toBerkovichSeminorm.toValuationSpectrum,
          toValuationSpectrum_mem_spa_powerBoundedSubring (isPseudoUniformizer_of_norm_lt_one hu₁)
            v₀⟩
      spaSepHomeomorphAlgGeomSpectrum hu₁ hu_mul
          (toSpaSep (le_refl (powerBoundedSubring ℚ_[p])) x) =
        spectrumHomeomorph ℚ_[p] v₀ := by
  have hp0 : (p : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  let u : ℚ_[p]ˣ := Units.mk0 (p : ℚ_[p]) hp0
  have hu₁ : ‖(u : ℚ_[p])‖ < 1 := by
    change ‖(p : ℚ_[p])‖ < 1
    rw [Padic.norm_p]
    exact inv_lt_one_of_one_lt₀ (Nat.one_lt_cast.mpr (Fact.out : p.Prime).one_lt)
  have hu_mul : ‖(u : ℚ_[p])‖ * ‖(↑u⁻¹ : ℚ_[p])‖ = 1 := by
    change ‖(p : ℚ_[p])‖ * ‖(p : ℚ_[p])⁻¹‖ = 1
    rw [norm_inv, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hp0)]
  refine ⟨u, hu₁, hu_mul, ?_⟩
  have : IsTateRing ℚ_[p] := isTateRing_of_mul_inv_norm_eq_one hu₁
  dsimp only
  let v₀ : _root_.BerkovichSpectrum ℚ_[p] := _root_.BerkovichSpectrum.ofNorm
  let x : spa (powerBoundedSubring ℚ_[p]) :=
    ⟨v₀.toBerkovichSeminorm.toValuationSpectrum,
      toValuationSpectrum_mem_spa_powerBoundedSubring (isPseudoUniformizer_of_norm_lt_one hu₁) v₀⟩
  rw [hausdorffQuotient_rankOne_bridge hu₁ hu_mul x]
  have hmax :
      (contRankLeOneHomeomorphSpaRankLeOne ℚ_[p]).symm
          (spaMaximalGen (le_refl (powerBoundedSubring ℚ_[p])) x) =
        berkovichToRankOneCont (isPseudoUniformizer_of_norm_lt_one hu₁) v₀ := by
    have hx_eq : x = (berkovichSpectrumToSpaRankLeOne (isPseudoUniformizer_of_norm_lt_one hu₁) v₀ :
        spa (powerBoundedSubring ℚ_[p])) :=
      Subtype.ext (coe_berkovichSpectrumToSpaRankLeOne _ _).symm
    apply Subtype.ext
    rw [coe_contRankLeOneHomeomorphSpaRankLeOne_symm, coe_berkovichToRankOneCont, hx_eq,
      spaMaximalGen_coe, coe_berkovichSpectrumToSpaRankLeOne]
  rw [hmax]
  unfold rankOneContToAlgGeomSpectrum
  rw [rankOneContToBerkovich_berkovichToRankOneCont hu₁ hu_mul]

/-- Concrete separation witness on the 1-variable `p`-adic Tate algebra
`MvPowerSeries.TateAlgebra 1 ℚ_[p]`: the Gauss point `tateGaussPoint 1 ℚ_[p]` and the origin
evaluation point `tateEvalPoint 0 _` are distinct points (taking values `1` and `0` on `X 0`). -/
theorem padicTate_gaussPoint_ne_evalZero (p : ℕ) [Fact p.Prime] :
    tateGaussPoint 1 ℚ_[p] ≠
      tateEvalPoint (n := 1) (F := ℚ_[p]) (0 : Fin 1 → ℚ_[p]) (fun _ ↦ by simp) := by
  intro h
  have hval := congrArg (fun v : _root_.BerkovichSpectrum (MvPowerSeries.TateAlgebra 1 ℚ_[p]) ↦
    v (MvPowerSeries.TateAlgebra.X (0 : Fin 1))) h
  simp only [tateGaussPoint_X, tateEvalPoint_X, Pi.zero_apply, norm_zero] at hval
  exact one_ne_zero hval

/-- Concrete Weierstrass and Laurent subdomain witness on `MvPowerSeries.TateAlgebra 1 ℚ_[p]`:
both the Gauss point and the origin lie in the closed unit disc Weierstrass locus
`weierstrassLocus {X 0}`, whereas the Gauss point lies in the unit circle Laurent locus
`laurentLocus {X 0} {X 0}` and the origin does not. -/
theorem padicTate_weierstrass_laurent_witness (p : ℕ) [Fact p.Prime] :
    let X₀ : MvPowerSeries.TateAlgebra 1 ℚ_[p] := MvPowerSeries.TateAlgebra.X 0
    let η := tateGaussAlgGeomPoint 1 ℚ_[p]
    let o := tateEvalAlgGeomPoint (n := 1) (F := ℚ_[p]) (0 : Fin 1 → ℚ_[p]) (fun _ ↦ by simp)
    η ∈ weierstrassLocus ({X₀} : Finset (MvPowerSeries.TateAlgebra 1 ℚ_[p])) ∧
      o ∈ weierstrassLocus ({X₀} : Finset (MvPowerSeries.TateAlgebra 1 ℚ_[p])) ∧
      η ∈ laurentLocus ({X₀} : Finset (MvPowerSeries.TateAlgebra 1 ℚ_[p])) {X₀} ∧
      o ∉ laurentLocus ({X₀} : Finset (MvPowerSeries.TateAlgebra 1 ℚ_[p])) {X₀} := by
  intro X₀ η o
  have hηX : η X₀ = 1 := by
    dsimp only [η, X₀]
    rw [tateGaussAlgGeomPoint_apply, MvPowerSeries.TateAlgebra.norm_X]
  have hoX : o X₀ = 0 := by
    dsimp only [o, X₀]
    rw [tateEvalAlgGeomPoint_apply, MvPowerSeries.TateAlgebra.eval_X, Pi.zero_apply, norm_zero]
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [hηX]
  · simp [hoX]
  · simp [hηX]
  · simp [hoX]

end ConcreteWitnesses

end AlgebraicGeometry.BerkovichAdicInterop
