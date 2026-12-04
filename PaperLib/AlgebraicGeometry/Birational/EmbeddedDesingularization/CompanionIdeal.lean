module

public import PaperLib.AlgebraicGeometry.Birational.EmbeddedDesingularization.CleanBoundary

import PaperLib.AlgebraicGeometry.ResolutionOfSingularities.TangentCone.Basic
import Mathlib.RingTheory.Localization.FractionRing
import TauCeti.RingTheory.RegularLocalRing.Normal

/-!
# Companion Marked Ideals, Clean-Stratum Permissibility, and Sharpness

This module formalizes the Włodarczyk–Kollár companion marked ideal (`companionMarkedIdeal` and
`companionOfFactorization`) separating a residual clean factor `I_clean` of target multiplicity `c`
from an accumulated exceptional divisor `D_mon` inside a marked ideal `M = (D_mon * I_clean, b)` on
any scheme `X : Scheme.{u}`, following Bierstone–Milman (1997, §4.11–4.14), Włodarczyk (2005, §3.7,
Step 1 Case 1), and Kollár (2007, Chapter 3, §3.92–3.96).

## Main declarations

* `AlgebraicGeometry.EmbeddedDesingularization.CompanionIdeal.companionMarkedIdeal` and
  `companionOfFactorization`: the homogenized sum `⟨I_clean ^ (b - c) ⊔ D_mon ^ c, c * (b - c)⟩`
  via `MarkedIdeal.hadd` when `c < b`, and `⟨I_clean, b⟩` when `b ≤ c`.
* `AlgebraicGeometry.EmbeddedDesingularization.CompanionIdeal` singular-locus intersection,
  clean-stratum equivalence, and permissibility transfer:
  `singularLocus_companionMarkedIdeal`, `mem_singularLocus_mul_iff_companionMarkedIdeal`,
  `singularLocus_companionMarkedIdeal_eq_stratum`, `isPermissible_of_companion`, and
  `totalTransform_le_of_isPermissible_companion`.
* `AlgebraicGeometry.EmbeddedDesingularization.CompanionIdeal` Cartier colon distributivity and
  companion transform commutation: `colon_sup_of_isEffectiveCartier_le`,
  `markedTransform_companionMarkedIdeal`, `markedTransform_companionMarkedIdeal_of_le`, and
  `markedTransform_companionOfFactorization`.
* `AlgebraicGeometry.EmbeddedDesingularization.CompanionIdeal` Kollár's sharpness counterexample
  for `⟨x * z⟩` (`b = 2`), 1-step resolution via `⟨x, z⟩`, arithmetic companion witnesses on
  `Spec (.of ℤ)`, and the cuspidal cylinder `⟨x * (z^2 - y^3)⟩` (`b = 3`) on `𝔸³_ℚ`:
  `not_singularLocus_clean_subset_xz`, `not_isPermissibleCenter_bad_xz`,
  `isResolved_markedTransform_xz`, `singularLocus_companion_cuspCylinder_eq_singleton`,
  `orderAt_lt_two_clean_transform_cuspCylinder_yChart`,
  `orderAt_lt_two_clean_transform_cuspCylinder_zChart`, and
  `isResolved_markedTransform_cuspCylinder`.
-/

@[expose] public section

universe u

open CategoryTheory CategoryTheory.Limits IsLocalRing TopologicalSpace
open TauCeti.AlgebraicGeometry TauCeti.Localization
open AlgebraicGeometry.EmbeddedDesingularization.CleanBoundary

namespace AlgebraicGeometry.EmbeddedDesingularization.CompanionIdeal

attribute [local instance] instIsOpenImmersionSpecBlowupChartι instIsRegularSpecMvPolynomial

/-! ### 1. Companion Marked Ideals on `Scheme.{u}` -/

section Definitions

variable {X : Scheme.{u}}

/-- The Włodarczyk–Kollár *companion marked ideal* `Comp(I_clean, D_mon, b, c)`: the homogenized
sum `⟨I_clean ^ (b - c) ⊔ D_mon ^ c, c * (b - c)⟩` via `MarkedIdeal.hadd` when `c < b`, and
`⟨I_clean, b⟩` when `b ≤ c`. -/
def companionMarkedIdeal (I_clean D_mon : X.IdealSheafData) (b c : ℕ) : MarkedIdeal X :=
  if c < b then
    MarkedIdeal.hadd ⟨I_clean ^ (b - c), c * (b - c)⟩ ⟨D_mon ^ c, c * (b - c)⟩
  else
    ⟨I_clean, b⟩

theorem companionMarkedIdeal_def (I_clean D_mon : X.IdealSheafData) (b c : ℕ) :
    companionMarkedIdeal I_clean D_mon b c =
      if c < b then
        MarkedIdeal.hadd ⟨I_clean ^ (b - c), c * (b - c)⟩ ⟨D_mon ^ c, c * (b - c)⟩
      else
        ⟨I_clean, b⟩ := rfl

theorem companionMarkedIdeal_of_lt (I_clean D_mon : X.IdealSheafData) {b c : ℕ} (hcb : c < b) :
    companionMarkedIdeal I_clean D_mon b c =
      ⟨I_clean ^ (b - c) ⊔ D_mon ^ c, c * (b - c)⟩ := by
  simp only [companionMarkedIdeal_def, hcb, ↓reduceIte, MarkedIdeal.hadd_def]

theorem companionMarkedIdeal_of_le (I_clean D_mon : X.IdealSheafData) {b c : ℕ} (hbc : b ≤ c) :
    companionMarkedIdeal I_clean D_mon b c = ⟨I_clean, b⟩ := by
  have hnot : ¬ c < b := not_lt_of_ge hbc
  simp only [companionMarkedIdeal_def, hnot, ↓reduceIte]

@[simp, grind =]
theorem companionMarkedIdeal_ideal_of_lt (I_clean D_mon : X.IdealSheafData) {b c : ℕ}
    (hcb : c < b) :
    (companionMarkedIdeal I_clean D_mon b c).ideal = I_clean ^ (b - c) ⊔ D_mon ^ c := by
  rw [companionMarkedIdeal_of_lt I_clean D_mon hcb]

@[simp, grind =]
theorem companionMarkedIdeal_mult_of_lt (I_clean D_mon : X.IdealSheafData) {b c : ℕ}
    (hcb : c < b) :
    (companionMarkedIdeal I_clean D_mon b c).mult = c * (b - c) := by
  rw [companionMarkedIdeal_of_lt I_clean D_mon hcb]

/-- Companion marked ideal `Comp(F, c)` attached to `F : BoundaryFactorization X` at order `c`. -/
def companionOfFactorization (F : BoundaryFactorization X) (c : ℕ) : MarkedIdeal X :=
  companionMarkedIdeal F.clean F.monomial F.marked.mult c

theorem companionOfFactorization_def (F : BoundaryFactorization X) (c : ℕ) :
    companionOfFactorization F c = companionMarkedIdeal F.clean F.monomial F.marked.mult c := rfl

end Definitions

/-! ### 2. Singular-Locus Intersection, Clean-Stratum Equivalence, and Permissibility Transfer -/

section SingularAndPermissible

variable {X : Scheme.{u}}

/-- Unconditionally on `X`, for `c < b`, `Sing(Comp(I_clean, D_mon, b, c))` is the intersection of
`Sing(I_clean ^ (b - c), c * (b - c))` and `Sing(D_mon ^ c, c * (b - c))`. -/
theorem singularLocus_companionMarkedIdeal_eq_inter_pow (I_clean D_mon : X.IdealSheafData)
    {b c : ℕ} (hcb : c < b) :
    (companionMarkedIdeal I_clean D_mon b c).singularLocus =
      (⟨I_clean ^ (b - c), c * (b - c)⟩ : MarkedIdeal X).singularLocus ∩
        (⟨D_mon ^ c, c * (b - c)⟩ : MarkedIdeal X).singularLocus := by
  simp only [companionMarkedIdeal_def, hcb, ↓reduceIte]
  exact MarkedIdeal.singularLocus_hadd rfl

/-- Unconditionally on `X`, for `c < b`,
`Sing(I_clean, c) ∩ Sing(D_mon, b - c) ⊆ Sing(Comp(I_clean, D_mon, b, c))`. -/
theorem inter_singularLocus_subset_companionMarkedIdeal (I_clean D_mon : X.IdealSheafData)
    {b c : ℕ} (hcb : c < b) :
    (⟨I_clean, c⟩ : MarkedIdeal X).singularLocus ∩
        (⟨D_mon, b - c⟩ : MarkedIdeal X).singularLocus ⊆
      (companionMarkedIdeal I_clean D_mon b c).singularLocus := by
  rw [singularLocus_companionMarkedIdeal_eq_inter_pow I_clean D_mon hcb]
  rintro x ⟨hx₁, hx₂⟩
  have hpow₁ : ((⟨I_clean, c⟩ : MarkedIdeal X) ^ (b - c)) = ⟨I_clean ^ (b - c), c * (b - c)⟩ :=
    MarkedIdeal.ext rfl (Nat.mul_comm (b - c) c)
  refine ⟨?_, MarkedIdeal.singularLocus_subset_pow ⟨D_mon, b - c⟩ c hx₂⟩
  rw [← hpow₁]
  exact MarkedIdeal.singularLocus_subset_pow ⟨I_clean, c⟩ (b - c) hx₁

theorem singularLocus_companionMarkedIdeal_of_le (I_clean D_mon : X.IdealSheafData)
    {b c : ℕ} (hbc : b ≤ c) :
    (companionMarkedIdeal I_clean D_mon b c).singularLocus =
      (⟨I_clean, b⟩ : MarkedIdeal X).singularLocus := by
  rw [companionMarkedIdeal_of_le I_clean D_mon hbc]

theorem singularLocus_companionMarkedIdeal_subset_of_le (I_clean D_mon : X.IdealSheafData)
    {b c : ℕ} (hbc : b ≤ c) :
    (companionMarkedIdeal I_clean D_mon b c).singularLocus ⊆
      (⟨D_mon * I_clean, b⟩ : MarkedIdeal X).singularLocus := by
  rw [singularLocus_companionMarkedIdeal_of_le I_clean D_mon hbc]
  exact MarkedIdeal.singularLocus_anti_ideal (fun _ ↦ Ideal.mul_le_right) b

/-- Stalkwise additivity of `orderAt` at points with regular local ring `𝒪_{X,x}`. -/
theorem orderAt_mul_of_isRegularLocalRing_stalk (I J : X.IdealSheafData) (x : X)
    [IsRegularLocalRing (X.presheaf.stalk x)] :
    (I * J).orderAt x = I.orderAt x + J.orderAt x := by
  rw [Scheme.IdealSheafData.orderAt_def, Scheme.IdealSheafData.stalkIdeal_mul,
    IsRegularLocalRing.localOrder_mul, ← Scheme.IdealSheafData.orderAt_def,
    ← Scheme.IdealSheafData.orderAt_def]

/-- Stalkwise power homogeneity of `orderAt` at points with regular local ring `𝒪_{X,x}`. -/
theorem orderAt_pow_of_isRegularLocalRing_stalk (I : X.IdealSheafData) (k : ℕ) (x : X)
    [IsRegularLocalRing (X.presheaf.stalk x)] :
    (I ^ k).orderAt x = k • I.orderAt x := by
  rw [Scheme.IdealSheafData.orderAt_def, Scheme.IdealSheafData.stalkIdeal_pow,
    IsRegularLocalRing.localOrder_pow_all, ← Scheme.IdealSheafData.orderAt_def]

@[scoped simp, grind =]
theorem orderAt_mul_of_isRegular [IsRegular X] (I J : X.IdealSheafData) (x : X) :
    (I * J).orderAt x = I.orderAt x + J.orderAt x :=
  orderAt_mul_of_isRegularLocalRing_stalk I J x

@[scoped simp, grind =]
theorem orderAt_pow_of_isRegular [IsRegular X] (I : X.IdealSheafData) (k : ℕ) (x : X) :
    (I ^ k).orderAt x = k • I.orderAt x :=
  orderAt_pow_of_isRegularLocalRing_stalk I k x

private lemma enat_nsmul_le_iff {k m : ℕ} (hk : 0 < k) {z : ℕ∞} :
    ((k * m : ℕ) : ℕ∞) ≤ k • z ↔ (m : ℕ∞) ≤ z := by
  cases z with
  | top =>
    obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
    rw [succ_nsmul, add_top]
    simp
  | coe d =>
    change ((k * m : ℕ) : ℕ∞) ≤ ((k * d : ℕ) : ℕ∞) ↔ ((m : ℕ) : ℕ∞) ≤ ((d : ℕ) : ℕ∞)
    rw [Nat.cast_le, Nat.cast_le]
    exact ⟨fun h ↦ Nat.le_of_mul_le_mul_left h hk, Nat.mul_le_mul_left k⟩

/-- On a regular scheme `X`, scalar powers `M ^ k` (`0 < k`) preserve `singularLocus`. -/
theorem singularLocus_pow_of_isRegular [IsRegular X] (M : MarkedIdeal X) {k : ℕ} (hk : 0 < k) :
    (M ^ k).singularLocus = M.singularLocus := by
  ext x
  rw [MarkedIdeal.mem_singularLocus_iff, MarkedIdeal.mem_singularLocus_iff, MarkedIdeal.pow_mult,
    MarkedIdeal.pow_ideal, orderAt_pow_of_isRegular]
  exact enat_nsmul_le_iff hk

/-- **Exact singular-locus intersection**: on regular `X`, for `0 < c < b`,
`Sing(Comp(I_clean, D_mon, b, c)) = Sing(I_clean, c) ∩ Sing(D_mon, b - c)`. -/
theorem singularLocus_companionMarkedIdeal [IsRegular X] (I_clean D_mon : X.IdealSheafData)
    {b c : ℕ} (hc : 0 < c) (hcb : c < b) :
    (companionMarkedIdeal I_clean D_mon b c).singularLocus =
      (⟨I_clean, c⟩ : MarkedIdeal X).singularLocus ∩
        (⟨D_mon, b - c⟩ : MarkedIdeal X).singularLocus := by
  rw [singularLocus_companionMarkedIdeal_eq_inter_pow I_clean D_mon hcb]
  have hpow₁ : (⟨I_clean ^ (b - c), c * (b - c)⟩ : MarkedIdeal X) =
      (⟨I_clean, c⟩ : MarkedIdeal X) ^ (b - c) :=
    MarkedIdeal.ext rfl (Nat.mul_comm c (b - c))
  have hpow₂ : (⟨D_mon ^ c, c * (b - c)⟩ : MarkedIdeal X) =
      (⟨D_mon, b - c⟩ : MarkedIdeal X) ^ c := rfl
  rw [hpow₁, hpow₂, singularLocus_pow_of_isRegular _ (Nat.sub_pos_of_lt hcb),
    singularLocus_pow_of_isRegular _ hc]

/-- **Pointwise clean-stratum equivalence**: at regular stalks `x` with `I_clean.orderAt x = c`
(`0 < c`), `x ∈ Sing(D_mon * I_clean, b) ↔ x ∈ Sing(Comp(I_clean, D_mon, b, c))`. -/
theorem mem_singularLocus_mul_iff_companionMarkedIdeal (I_clean D_mon : X.IdealSheafData)
    {b c : ℕ} (hc : 0 < c) {x : X} [IsRegularLocalRing (X.presheaf.stalk x)]
    (hord : I_clean.orderAt x = c) :
    x ∈ (⟨D_mon * I_clean, b⟩ : MarkedIdeal X).singularLocus ↔
      x ∈ (companionMarkedIdeal I_clean D_mon b c).singularLocus := by
  by_cases hcb : c < b
  · rw [singularLocus_companionMarkedIdeal_eq_inter_pow I_clean D_mon hcb, Set.mem_inter_iff,
      MarkedIdeal.mem_singularLocus_iff, MarkedIdeal.mem_singularLocus_iff,
      MarkedIdeal.mem_singularLocus_iff]
    dsimp only
    rw [orderAt_mul_of_isRegularLocalRing_stalk, orderAt_pow_of_isRegularLocalRing_stalk,
      orderAt_pow_of_isRegularLocalRing_stalk, hord]
    have h₁ : ((c * (b - c) : ℕ) : ℕ∞) ≤ (b - c) • (c : ℕ∞) := by
      rw [Nat.mul_comm c (b - c)]
      exact (enat_nsmul_le_iff (Nat.sub_pos_of_lt hcb)).mpr le_rfl
    rw [and_iff_right h₁, enat_nsmul_le_iff hc]
    cases D_mon.orderAt x with
    | top => simp
    | coe d =>
      rw [← Nat.cast_add, Nat.cast_le, Nat.cast_le]
      omega
  · have hbc : b ≤ c := le_of_not_gt hcb
    rw [companionMarkedIdeal_of_le I_clean D_mon hbc, MarkedIdeal.mem_singularLocus_iff,
      MarkedIdeal.mem_singularLocus_iff]
    dsimp only
    rw [orderAt_mul_of_isRegularLocalRing_stalk, hord]
    exact iff_of_true ((Nat.cast_le.mpr hbc).trans le_add_self) (Nat.cast_le.mpr hbc)

theorem mem_singularLocus_iff_companionOfFactorization (F : BoundaryFactorization X)
    {c : ℕ} (hc : 0 < c) {x : X} [IsRegularLocalRing (X.presheaf.stalk x)]
    (hord : F.clean.orderAt x = c) :
    x ∈ F.marked.singularLocus ↔ x ∈ (companionOfFactorization F c).singularLocus := by
  obtain ⟨⟨I, b⟩, D_mon, I_clean, _, hmul⟩ := F
  dsimp only [companionOfFactorization] at hord ⊢
  subst hmul
  exact mem_singularLocus_mul_iff_companionMarkedIdeal I_clean D_mon hc hord

/-- **Global maximum clean-order stratum identification**: when `0 < c < b` and
`∀ x, I_clean.orderAt x ≤ c` on regular `X`, `Sing(Comp)` equals the `orderAt = c` stratum of
`Sing(D_mon * I_clean, b)`. -/
theorem singularLocus_companionMarkedIdeal_eq_stratum [IsRegular X]
    (I_clean D_mon : X.IdealSheafData) {b c : ℕ} (hc : 0 < c) (hcb : c < b)
    (hmax : ∀ x : X, I_clean.orderAt x ≤ c) :
    (companionMarkedIdeal I_clean D_mon b c).singularLocus =
      {x : X | x ∈ (⟨D_mon * I_clean, b⟩ : MarkedIdeal X).singularLocus ∧
        I_clean.orderAt x = c} := by
  ext x
  refine ⟨fun hx ↦ ?_, fun ⟨hxM, hord⟩ ↦
    (mem_singularLocus_mul_iff_companionMarkedIdeal I_clean D_mon hc hord).mp hxM⟩
  have hx' := hx
  rw [singularLocus_companionMarkedIdeal I_clean D_mon hc hcb] at hx'
  have hord : I_clean.orderAt x = c := le_antisymm (hmax x) hx'.1
  exact ⟨(mem_singularLocus_mul_iff_companionMarkedIdeal I_clean D_mon hc hord).mpr hx, hord⟩

theorem singularLocus_companionMarkedIdeal_subset_of_orderAt_le [IsRegular X]
    (I_clean D_mon : X.IdealSheafData) {b c : ℕ} (hc : 0 < c) (hcb : c < b)
    (hmax : ∀ x : X, I_clean.orderAt x ≤ c) :
    (companionMarkedIdeal I_clean D_mon b c).singularLocus ⊆
      (⟨D_mon * I_clean, b⟩ : MarkedIdeal X).singularLocus := by
  rw [singularLocus_companionMarkedIdeal_eq_stratum I_clean D_mon hc hcb hmax]
  exact fun _ hx ↦ hx.1

theorem mul_le_pow_of_clean_of_monomial {I_clean D_mon C : X.IdealSheafData} {b c : ℕ}
    (hcb : c ≤ b) (hI : I_clean ≤ C ^ c) (hD : D_mon ≤ C ^ (b - c)) :
    D_mon * I_clean ≤ C ^ b := by
  rw [← Nat.sub_add_cancel hcb, pow_add]
  exact fun U ↦ Ideal.mul_mono (hD U) (hI U)

theorem companionMarkedIdeal_ideal_le_pow {I_clean D_mon C : X.IdealSheafData} {b c : ℕ}
    (hcb : c < b) (hI : I_clean ≤ C ^ c) (hD : D_mon ≤ C ^ (b - c)) :
    (companionMarkedIdeal I_clean D_mon b c).ideal ≤ C ^ (c * (b - c)) := by
  rw [companionMarkedIdeal_ideal_of_lt I_clean D_mon hcb, sup_le_iff]
  refine ⟨fun U ↦ ?_, fun U ↦ ?_⟩
  · simp only [Scheme.IdealSheafData.ideal_pow, Pi.pow_apply, pow_mul]
    exact pow_le_pow_left' (hI U) (b - c)
  · simp only [Scheme.IdealSheafData.ideal_pow, Pi.pow_apply, Nat.mul_comm c (b - c), pow_mul]
    exact pow_le_pow_left' (hD U) c

/-- **Permissibility transfer**: whenever `c < b`, `I_clean ≤ C ^ c`, and `D_mon ≤ C ^ (b - c)`,
both `D_mon * I_clean ≤ C ^ b` and
`(companionMarkedIdeal I_clean D_mon b c).ideal ≤ C ^ (c * (b - c))` hold. -/
theorem isPermissible_of_companion {I_clean D_mon C : X.IdealSheafData} {b c : ℕ}
    (hcb : c < b) (hI : I_clean ≤ C ^ c) (hD : D_mon ≤ C ^ (b - c)) :
    D_mon * I_clean ≤ C ^ b ∧
      (⟨D_mon * I_clean, b⟩ : MarkedIdeal X).IsPermissibleCenter C ∧
      (companionMarkedIdeal I_clean D_mon b c).ideal ≤ C ^ (c * (b - c)) ∧
      (companionMarkedIdeal I_clean D_mon b c).IsPermissibleCenter C := by
  have hmul := mul_le_pow_of_clean_of_monomial hcb.le hI hD
  have hcomp := companionMarkedIdeal_ideal_le_pow hcb hI hD
  refine ⟨hmul, hmul, hcomp, ?_⟩
  rw [MarkedIdeal.isPermissibleCenter_iff, companionMarkedIdeal_mult_of_lt I_clean D_mon hcb]
  exact hcomp

theorem isPermissible_of_companion_ge {I_clean D_mon C : X.IdealSheafData} {b c : ℕ}
    (hbc : b ≤ c) (hC : (companionMarkedIdeal I_clean D_mon b c).IsPermissibleCenter C) :
    (⟨D_mon * I_clean, b⟩ : MarkedIdeal X).IsPermissibleCenter C := by
  rw [companionMarkedIdeal_of_le I_clean D_mon hbc, MarkedIdeal.isPermissibleCenter_iff] at hC
  have hle : D_mon * I_clean ≤ I_clean := fun _ ↦ Ideal.mul_le_right
  exact hle.trans hC

private lemma pow_le_span_pow_imp_le_of_integrallyClosed {A : Type*} [CommRing A]
    [IsDomain A] [IsIntegrallyClosed A] {J : Ideal A} {v : A} {k : ℕ} (hk : 0 < k)
    (hle : J ^ k ≤ Ideal.span {v ^ k}) : J ≤ Ideal.span {v} := by
  intro f hf
  by_cases hv : v = 0
  · subst hv
    rw [zero_pow hk.ne', Ideal.span_singleton_zero] at hle
    have hfk : f ^ k = 0 := Ideal.mem_bot.mp (hle (Ideal.pow_mem_pow hf k))
    rw [Ideal.span_singleton_zero, Ideal.mem_bot]
    exact eq_zero_of_pow_eq_zero hfk
  · obtain ⟨q, hq⟩ := Ideal.mem_span_singleton.mp (hle (Ideal.pow_mem_pow hf k))
    let K := FractionRing A
    let z : K := algebraMap A K f / algebraMap A K v
    have hvK : algebraMap A K v ≠ 0 :=
      (IsFractionRing.to_map_eq_zero_iff (R := A) (K := K)).not.mpr hv
    have hzk : z ^ k = algebraMap A K q := by
      rw [div_pow, div_eq_iff (pow_ne_zero k hvK), ← map_pow, ← map_pow, ← map_mul, mul_comm q]
      exact congrArg (algebraMap A K) hq
    have hint : _root_.IsIntegral A z :=
      ⟨Polynomial.X ^ k - Polynomial.C q, Polynomial.monic_X_pow_sub_C q hk.ne', by simp [hzk]⟩
    obtain ⟨r, hr⟩ := _root_.IsIntegrallyClosed.isIntegral_iff.mp hint
    have hrv : algebraMap A K (v * r) = algebraMap A K f := by
      rw [map_mul, hr]
      exact mul_div_cancel₀ _ hvK
    exact Ideal.mem_span_singleton.mpr ⟨r, (IsFractionRing.injective A K hrv).symm⟩

private lemma le_of_pow_le_pow_isEffectiveCartier {Y : Scheme.{u}} [IsRegular Y]
    {D J : Y.IdealSheafData} (hD : D.IsEffectiveCartier) {k : ℕ} (hk : 0 < k)
    (hle : J ^ k ≤ D ^ k) : J ≤ D := by
  choose U hxU a _ hUa using (Scheme.IdealSheafData.isEffectiveCartier_iff D).mp hD
  refine Scheme.IdealSheafData.le_of_iSup_eq_top U
    (eq_top_iff.mpr fun y _ ↦ Opens.mem_iSup.mpr ⟨y, hxU y⟩) fun y f hf ↦ ?_
  let W := U y
  have : IsRegularRing Γ(Y, W) := IsRegular.component_regular W
  let Kcol : Ideal Γ(Y, W) := (D.ideal W).colon {f}
  suffices htop : Kcol = ⊤ by
    have h1 : (1 : Γ(Y, W)) ∈ Kcol := htop ▸ Submodule.mem_top
    simpa [Kcol, Submodule.mem_colon_singleton] using h1
  by_contra hne
  obtain ⟨𝔪, hmax, hK𝔪⟩ := Ideal.exists_le_maximal Kcol hne
  have : 𝔪.IsPrime := hmax.isPrime
  let A := Localization.AtPrime 𝔪
  have hpowW : J.ideal W ^ k ≤ Ideal.span {a y ^ k} := by
    have hW := hle W
    rwa [Scheme.IdealSheafData.ideal_pow, Pi.pow_apply, Scheme.IdealSheafData.ideal_pow,
      Pi.pow_apply, hUa y, Ideal.span_singleton_pow] at hW
  have hpowA : (J.ideal W).map (algebraMap Γ(Y, W) A) ^ k ≤
      Ideal.span {algebraMap Γ(Y, W) A (a y) ^ k} := by
    rw [← Ideal.map_pow, ← map_pow, ← Set.image_singleton, ← Ideal.map_span]
    exact Ideal.map_mono hpowW
  have hleA : (J.ideal W).map (algebraMap Γ(Y, W) A) ≤
      (D.ideal W).map (algebraMap Γ(Y, W) A) := by
    rw [hUa y, Ideal.map_span, Set.image_singleton]
    exact pow_le_span_pow_imp_le_of_integrallyClosed hk hpowA
  obtain ⟨s, hs𝔪, hsf⟩ := (IsLocalization.algebraMap_mem_map_algebraMap_iff 𝔪.primeCompl A
    (D.ideal W) f).mp (hleA (Ideal.mem_map_of_mem _ hf))
  exact hs𝔪 (hK𝔪 (Submodule.mem_colon_singleton.mpr hsf))

/-- **Converse blowup divisibility on regular blowups**: when `0 < c < b`, `C.blowup` is regular,
and `C` is permissible for `companionMarkedIdeal I_clean D_mon b c`, pullback divisibility holds on
`C.blowup` for `I_clean`, `D_mon`, and `D_mon * I_clean`. -/
theorem totalTransform_le_of_isPermissible_companion {I_clean D_mon C : X.IdealSheafData}
    [IsRegular C.blowup] {b c : ℕ} (hc : 0 < c) (hcb : c < b)
    (hC : (companionMarkedIdeal I_clean D_mon b c).IsPermissibleCenter C) :
    C.totalTransform I_clean ≤ C.exceptionalIdealSheaf ^ c ∧
      C.totalTransform D_mon ≤ C.exceptionalIdealSheaf ^ (b - c) ∧
      C.totalTransform (D_mon * I_clean) ≤ C.exceptionalIdealSheaf ^ b := by
  rw [MarkedIdeal.isPermissibleCenter_iff, companionMarkedIdeal_ideal_of_lt I_clean D_mon hcb,
    companionMarkedIdeal_mult_of_lt I_clean D_mon hcb, sup_le_iff] at hC
  have hI_pow : C.totalTransform I_clean ^ (b - c) ≤
      (C.exceptionalIdealSheaf ^ c) ^ (b - c) := by
    rw [← Scheme.IdealSheafData.totalTransform_pow, ← pow_mul,
      ← Scheme.IdealSheafData.totalTransform_self, ← Scheme.IdealSheafData.totalTransform_pow]
    exact Scheme.IdealSheafData.comap_mono C.blowupToBase hC.1
  have hD_pow : C.totalTransform D_mon ^ c ≤ (C.exceptionalIdealSheaf ^ (b - c)) ^ c := by
    rw [← Scheme.IdealSheafData.totalTransform_pow, ← pow_mul, Nat.mul_comm (b - c) c,
      ← Scheme.IdealSheafData.totalTransform_self, ← Scheme.IdealSheafData.totalTransform_pow]
    exact Scheme.IdealSheafData.comap_mono C.blowupToBase hC.2
  have hI_le := le_of_pow_le_pow_isEffectiveCartier
    (C.isEffectiveCartier_exceptionalIdealSheaf_pow c) (Nat.sub_pos_of_lt hcb) hI_pow
  have hD_le := le_of_pow_le_pow_isEffectiveCartier
    (C.isEffectiveCartier_exceptionalIdealSheaf_pow (b - c)) hc hD_pow
  refine ⟨hI_le, hD_le, ?_⟩
  rw [Scheme.IdealSheafData.totalTransform_mul]
  exact mul_le_pow_of_clean_of_monomial hcb.le hI_le hD_le

end SingularAndPermissible

/-! ### 3. Cartier Colon Distributivity, Companion Transform Commutation, and Chart Strata -/

section CommutationAndCharts

variable {X : Scheme.{u}}

/-- **Colon distributivity over sums under an effective Cartier bound**. -/
theorem colon_sup_of_isEffectiveCartier_le {Y : Scheme.{u}} {D A B : Y.IdealSheafData}
    (hD : D.IsEffectiveCartier) (hA : A ≤ D) (hB : B ≤ D) :
    (A ⊔ B).colon D = A.colon D ⊔ B.colon D := by
  have hdist : D * A.colon D ⊔ D * B.colon D = D * (A.colon D ⊔ B.colon D) := by
    ext U : 2
    simp only [Scheme.IdealSheafData.ideal_sup, Pi.sup_apply, Scheme.IdealSheafData.ideal_mul,
      Pi.mul_apply]
    exact (Ideal.mul_sup (D.ideal U) ((A.colon D).ideal U) ((B.colon D).ideal U)).symm
  conv_lhs => rw [hD.le_iff_eq_mul_colon.mp hA, hD.le_iff_eq_mul_colon.mp hB, hdist]
  exact hD.colon_mul_self_left _

/-- **Companion transform commutation (`c < b`)**: `companionMarkedIdeal` commutes with
`markedTransform C` when `C.totalTransform I_clean ≤ E_C ^ c` and
`C.totalTransform D_mon ≤ E_C ^ (b - c)`. -/
theorem markedTransform_companionMarkedIdeal {C I_clean D_mon : X.IdealSheafData} {b c : ℕ}
    (hcb : c < b) (hI : C.totalTransform I_clean ≤ C.exceptionalIdealSheaf ^ c)
    (hD : C.totalTransform D_mon ≤ C.exceptionalIdealSheaf ^ (b - c)) :
    (companionMarkedIdeal I_clean D_mon b c).markedTransform C =
      companionMarkedIdeal (C.controlledTransform I_clean c)
        (C.controlledTransform D_mon (b - c)) b c := by
  rw [companionMarkedIdeal_of_lt I_clean D_mon hcb, companionMarkedIdeal_of_lt _ _ hcb,
    MarkedIdeal.markedTransform_def]
  refine MarkedIdeal.ext ?_ rfl
  dsimp only
  let E := C.exceptionalIdealSheaf
  let n := c * (b - c)
  have hEn : (E ^ n).IsEffectiveCartier := C.isEffectiveCartier_exceptionalIdealSheaf_pow n
  have hfacI := (C.totalTransform_le_pow_iff_eq_mul_controlledTransform I_clean c).mp hI
  have hfacD := (C.totalTransform_le_pow_iff_eq_mul_controlledTransform D_mon (b - c)).mp hD
  have hAI : C.totalTransform (I_clean ^ (b - c)) =
      E ^ n * C.controlledTransform I_clean c ^ (b - c) := by
    rw [Scheme.IdealSheafData.totalTransform_pow, hfacI, mul_pow, ← pow_mul]
  have hBD : C.totalTransform (D_mon ^ c) =
      E ^ n * C.controlledTransform D_mon (b - c) ^ c := by
    rw [Scheme.IdealSheafData.totalTransform_pow, hfacD, mul_pow, ← pow_mul,
      Nat.mul_comm (b - c) c]
  have hAI_le : C.totalTransform (I_clean ^ (b - c)) ≤ E ^ n :=
    hAI.symm ▸ fun _ ↦ Ideal.mul_le_left
  have hBD_le : C.totalTransform (D_mon ^ c) ≤ E ^ n :=
    hBD.symm ▸ fun _ ↦ Ideal.mul_le_left
  rw [Scheme.IdealSheafData.controlledTransform_def, ← Scheme.IdealSheafData.totalTransform_def,
    Scheme.IdealSheafData.totalTransform_sup, colon_sup_of_isEffectiveCartier_le hEn hAI_le hBD_le]
  conv_lhs => rw [hAI, hBD]
  rw [hEn.colon_mul_self_left, hEn.colon_mul_self_left]

theorem markedTransform_companionMarkedIdeal_of_le {C I_clean D_mon : X.IdealSheafData}
    (D'_mon : C.blowup.IdealSheafData) {b c : ℕ} (hbc : b ≤ c) :
    (companionMarkedIdeal I_clean D_mon b c).markedTransform C =
      companionMarkedIdeal (C.controlledTransform I_clean b) D'_mon b c := by
  rw [companionMarkedIdeal_of_le I_clean D_mon hbc, companionMarkedIdeal_of_le _ D'_mon hbc,
    MarkedIdeal.markedTransform_def]

theorem markedTransform_companionOfFactorization (F : BoundaryFactorization X)
    (C : X.IdealSheafData) {I'_clean D'_mon : C.blowup.IdealSheafData} {c m : ℕ}
    (hcb : c < F.marked.mult) (hb : F.marked.mult ≤ m + c)
    (hI : C.totalTransform F.clean = C.exceptionalIdealSheaf ^ c * I'_clean)
    (hD : C.totalTransform F.monomial = C.exceptionalIdealSheaf ^ m * D'_mon)
    (hCart : D'_mon.IsEffectiveCartier) :
    (companionOfFactorization F c).markedTransform C =
      companionOfFactorization (F.blowupTransform C hb hI hD hCart) c := by
  have hI_le : C.totalTransform F.clean ≤ C.exceptionalIdealSheaf ^ c :=
    hI.symm ▸ fun _ ↦ Ideal.mul_le_left
  have hD_le : C.totalTransform F.monomial ≤ C.exceptionalIdealSheaf ^ (F.marked.mult - c) := by
    have hm : F.marked.mult - c + (m + c - F.marked.mult) = m := by omega
    rw [hD, ← hm, pow_add, mul_assoc]
    exact fun _ ↦ Ideal.mul_le_left
  have hI_ctrl : C.controlledTransform F.clean c = I'_clean := by
    rw [Scheme.IdealSheafData.controlledTransform_def, ← Scheme.IdealSheafData.totalTransform_def,
      hI, (C.isEffectiveCartier_exceptionalIdealSheaf_pow c).colon_mul_self_left]
  rw [companionOfFactorization_def, markedTransform_companionMarkedIdeal hcb hI_le hD_le,
    hI_ctrl, controlledTransform_monomial_eq_pow_mul hcb.le hb hD]
  rfl

theorem singularLocus_companion_coordBoundaryFactorization (K : Type u) [Field K] {σ : Type u}
    [Finite σ] (S : Finset σ) (e : σ → ℕ) (I_clean : Ideal (MvPolynomial σ K)) {b c : ℕ}
    (hc : 0 < c) (hcb : c < b) :
    (companionOfFactorization (coordBoundaryFactorization K S e I_clean b) c).singularLocus =
      (⟨specIdealSheaf I_clean, c⟩ : MarkedIdeal _).singularLocus ∩
        (⟨specIdealSheaf (coordMonomialIdeal K S e), b - c⟩ : MarkedIdeal _).singularLocus :=
  singularLocus_companionMarkedIdeal _ _ hc hcb

theorem singularLocus_companion_coordBoundaryFactorization_eq_stratum (K : Type u) [Field K]
    {σ : Type u} [Finite σ] (S : Finset σ) (e : σ → ℕ) (I_clean : Ideal (MvPolynomial σ K))
    {b c : ℕ} (hc : 0 < c) (hcb : c < b)
    (hmax : ∀ x : Spec (.of (MvPolynomial σ K)), (specIdealSheaf I_clean).orderAt x ≤ c) :
    (companionOfFactorization (coordBoundaryFactorization K S e I_clean b) c).singularLocus =
      {x : Spec (.of (MvPolynomial σ K)) |
        x ∈ (coordBoundaryFactorization K S e I_clean b).marked.singularLocus ∧
          (specIdealSheaf I_clean).orderAt x = c} := by
  rw [companionOfFactorization_def, coordBoundaryFactorization_clean,
    coordBoundaryFactorization_monomial, coordBoundaryFactorization_marked, specIdealSheaf_mul]
  exact singularLocus_companionMarkedIdeal_eq_stratum
    (specIdealSheaf I_clean) (specIdealSheaf (coordMonomialIdeal K S e)) hc hcb hmax

end CommutationAndCharts

/-! ### 4. Kollár's Sharpness Counterexample and Concrete Companion Resolutions -/

section SharpnessAndWitnesses

private lemma le_orderAt_span_singleton_of_mem_pow {A : Type*} [CommRing A] {p : PrimeSpectrum A}
    {f : A} {n : ℕ} (hf : f ∈ p.asIdeal ^ n) :
    (n : ℕ∞) ≤ (Ideal.span {f}).orderAt p := by
  rw [Ideal.natCast_le_orderAt_iff, ← Localization.AtPrime.map_eq_maximalIdeal, ← Ideal.map_pow]
  exact Ideal.map_mono ((Ideal.span_singleton_le_iff_mem _).mpr hf)

private lemma derivation_mem_of_mem_sq {A : Type*} [CommRing A] (D : Derivation ℤ A A)
    {I : Ideal A} {x : A} (hx : x ∈ I ^ 2) : D x ∈ I := by
  rw [sq] at hx
  refine Submodule.mul_induction_on' (fun a ha b hb ↦ ?_) (fun u _ v _ hu hv ↦ ?_) hx
  · rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    exact I.add_mem (I.mul_mem_right (D b) ha) (I.mul_mem_right (D a) hb)
  · rw [map_add]
    exact I.add_mem hu hv

private lemma derivation_mem_prime_of_two_le_orderAt {A : Type*} [CommRing A]
    (D : Derivation ℤ A A) {f : A} (p : PrimeSpectrum A)
    (hord : (2 : ℕ∞) ≤ (Ideal.span {f}).orderAt p) :
    D f ∈ p.asIdeal := by
  have hmem := hord
  rw [show (2 : ℕ∞) = ((2 : ℕ) : ℕ∞) from rfl, Ideal.natCast_le_orderAt_iff,
    ← Localization.AtPrime.map_eq_maximalIdeal, ← Ideal.map_pow, Ideal.map_le_iff_le_comap,
    Ideal.span_singleton_le_iff_mem, Ideal.mem_comap,
    IsLocalization.algebraMap_mem_map_algebraMap_iff p.asIdeal.primeCompl] at hmem
  obtain ⟨s, hsP, hsf⟩ := hmem
  have hfP : f ∈ p.asIdeal :=
    (p.isPrime.mem_or_mem (Ideal.pow_le_self two_ne_zero hsf)).resolve_left hsP
  have hDsf : s * D f + f * D s ∈ p.asIdeal := by
    simpa only [Derivation.leibniz, smul_eq_mul] using derivation_mem_of_mem_sq D hsf
  have hsDf : s * D f ∈ p.asIdeal := by
    have hsub := p.asIdeal.sub_mem hDsf (p.asIdeal.mul_mem_right (D s) hfP)
    rwa [add_sub_cancel_right] at hsub
  exact (p.isPrime.mem_or_mem hsDf).resolve_left hsP

private lemma derivation_iter_two_mem_prime_of_three_le_orderAt {A : Type*} [CommRing A]
    (D : Derivation ℤ A A) {f : A} (p : PrimeSpectrum A)
    (hord : (3 : ℕ∞) ≤ (Ideal.span {f}).orderAt p) :
    D (D f) ∈ p.asIdeal := by
  have hD_cube : ∀ x ∈ p.asIdeal ^ 3, D x ∈ p.asIdeal ^ 2 := by
    intro x hx
    rw [show p.asIdeal ^ 3 = p.asIdeal * p.asIdeal ^ 2 from pow_succ' p.asIdeal 2] at hx
    refine Submodule.mul_induction_on' (fun a ha b hb ↦ ?_) (fun u _ v _ hu hv ↦ ?_) hx
    · rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
      have haDb : a * D b ∈ p.asIdeal ^ 2 := by
        rw [sq]
        exact Ideal.mul_mem_mul ha (derivation_mem_of_mem_sq D hb)
      exact (p.asIdeal ^ 2).add_mem haDb ((p.asIdeal ^ 2).mul_mem_right (D a) hb)
    · rw [map_add]
      exact (p.asIdeal ^ 2).add_mem hu hv
  have hmem := hord
  rw [show (3 : ℕ∞) = ((3 : ℕ) : ℕ∞) from rfl, Ideal.natCast_le_orderAt_iff,
    ← Localization.AtPrime.map_eq_maximalIdeal, ← Ideal.map_pow, Ideal.map_le_iff_le_comap,
    Ideal.span_singleton_le_iff_mem, Ideal.mem_comap,
    IsLocalization.algebraMap_mem_map_algebraMap_iff p.asIdeal.primeCompl] at hmem
  obtain ⟨s, hsP, hsf⟩ := hmem
  have hD_s2f : D (s * (s * f)) ∈ p.asIdeal ^ 2 := hD_cube _ ((p.asIdeal ^ 3).mul_mem_left s hsf)
  have hexp : D (s * (s * f)) = s ^ 2 * D f + 2 * ((s * f) * D s) := by
    simp only [Derivation.leibniz, smul_eq_mul]
    ring
  rw [hexp] at hD_s2f
  have hsf2 : s * f ∈ p.asIdeal ^ 2 := Ideal.pow_le_pow_right (by decide : 2 ≤ 3) hsf
  have hs2Df : s ^ 2 * D f ∈ p.asIdeal ^ 2 := by
    have hsub := (p.asIdeal ^ 2).sub_mem hD_s2f
      ((p.asIdeal ^ 2).mul_mem_left 2 ((p.asIdeal ^ 2).mul_mem_right (D s) hsf2))
    rwa [add_sub_cancel_right] at hsub
  have hs2P : s ^ 2 ∉ p.asIdeal := fun h ↦ hsP (p.isPrime.mem_of_pow_mem 2 h)
  have hord2 : (2 : ℕ∞) ≤ (Ideal.span {D f}).orderAt p := by
    rw [show (2 : ℕ∞) = ((2 : ℕ) : ℕ∞) from rfl, Ideal.natCast_le_orderAt_iff,
      ← Localization.AtPrime.map_eq_maximalIdeal, ← Ideal.map_pow, Ideal.map_le_iff_le_comap,
      Ideal.span_singleton_le_iff_mem, Ideal.mem_comap,
      IsLocalization.algebraMap_mem_map_algebraMap_iff p.asIdeal.primeCompl]
    exact ⟨s ^ 2, hs2P, hs2Df⟩
  exact derivation_mem_prime_of_two_le_orderAt D p hord2

private noncomputable def pderivZ {n : ℕ} (i : Fin n) :
    Derivation ℤ (MvPolynomial (Fin n) ℚ) (MvPolynomial (Fin n) ℚ) :=
  (MvPolynomial.pderiv i : Derivation ℚ _ _).restrictScalars ℤ

private lemma orderAt_span_lt_two_of_isUnit_pderiv {n : ℕ} (k : Fin n)
    {g : MvPolynomial (Fin n) ℚ} (hu : IsUnit (MvPolynomial.pderiv k g))
    (q : PrimeSpectrum (MvPolynomial (Fin n) ℚ)) :
    (Ideal.span {g}).orderAt q < 2 := by
  by_contra hnot
  have hmem : MvPolynomial.pderiv k g ∈ q.asIdeal :=
    derivation_mem_prime_of_two_le_orderAt (pderivZ k) q (not_lt.mp hnot)
  exact q.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem q.asIdeal hmem hu)

private lemma orderAt_comap_ringEquiv_lt {R S : Type u} [CommRing R] [CommRing S] (e : R ≃+* S)
    {I : Ideal R} {b : ℕ} (h : ∀ q : PrimeSpectrum R, I.orderAt q < b) (p : Spec (.of S)) :
    (specIdealSheaf (I.map e.toRingHom)).orderAt p < b := by
  let p' : PrimeSpectrum S := p
  change (specIdealSheaf (I.map e.toRingHom)).orderAt (p' : Spec (.of S)) < b
  rw [orderAt_specIdealSheaf]
  let q : PrimeSpectrum R := PrimeSpectrum.comap e.toRingHom p'
  have hsub : q.asIdeal.primeCompl.map e.toMonoidHom = p'.asIdeal.primeCompl := by
    ext s
    refine ⟨fun ⟨r, hr, hrs⟩ hsp ↦ hr ?_,
      fun hsp ↦ ⟨e.symm s, fun hrq ↦ hsp ?_, e.apply_symm_apply s⟩⟩
    · have hrs' : e r = s := hrs
      change e r ∈ p'.asIdeal
      rwa [hrs']
    · have hs : e (e.symm s) ∈ p'.asIdeal := hrq
      rwa [e.apply_symm_apply] at hs
  let eLoc := IsLocalization.ringEquivOfRingEquiv (Localization.AtPrime q.asIdeal)
    (Localization.AtPrime p'.asIdeal) e hsub
  have hf : eLoc.toRingHom.comp (algebraMap R (Localization.AtPrime q.asIdeal)) =
      (algebraMap S (Localization.AtPrime p'.asIdeal)).comp e.toRingHom :=
    RingHom.ext (IsLocalization.ringEquivOfRingEquiv_eq hsub)
  have hmax : (maximalIdeal (Localization.AtPrime q.asIdeal)).map eLoc.toRingHom =
      maximalIdeal (Localization.AtPrime p'.asIdeal) := by
    ext z
    rw [Ideal.mem_map_iff_of_surjective eLoc.toRingHom eLoc.surjective]
    refine ⟨fun ⟨w, hw, hwz⟩ ↦ ?_, fun hz ↦ ⟨eLoc.symm z, ?_, eLoc.apply_symm_apply z⟩⟩
    · rw [mem_maximalIdeal, mem_nonunits_iff] at hw ⊢
      exact fun hu ↦ hw (by simpa [← hwz] using hu.map eLoc.symm.toRingHom)
    · rw [mem_maximalIdeal, mem_nonunits_iff] at hz ⊢
      exact fun hu ↦ hz (by simpa using hu.map eLoc.toRingHom)
  have hord_eq : (I.map e.toRingHom).orderAt p' = I.orderAt q := by
    apply ENat.eq_of_forall_natCast_le_iff
    intro m
    rw [Ideal.natCast_le_orderAt_iff, Ideal.natCast_le_orderAt_iff, Ideal.map_map, ← hf,
      ← Ideal.map_map, ← hmax, ← Ideal.map_pow, Ideal.map_le_iff_le_comap,
      Ideal.comap_map_of_bijective eLoc.toRingHom eLoc.bijective]
  exact hord_eq ▸ h q

private noncomputable def evalUnit0 : Poly3Q →+* ℚ :=
  MvPolynomial.eval fun i : Fin 3 ↦ if i = 0 then 1 else 0

private noncomputable def pt100Prime : PrimeSpectrum (MvPolynomial (Fin 3) ℚ) :=
  ⟨RingHom.ker evalUnit0,
    (RingHom.ker_isMaximal_of_surjective evalUnit0 fun r ↦
      ⟨MvPolynomial.C r, by simp [evalUnit0]⟩).isPrime⟩

/-- **Sharpness Part 1a**: `Sing(⟨X₂⟩, 1)` is NOT contained in `Sing(⟨X₀ * X₂⟩, 2)` on `𝔸³_ℚ`. -/
theorem not_singularLocus_clean_subset_xz :
    ¬ ((⟨specIdealSheaf (Ideal.span {(MvPolynomial.X 2 : Poly3Q)}), 1⟩ :
          MarkedIdeal (Spec (.of Poly3Q))).singularLocus ⊆
        xzBoundaryFactorization.marked.singularLocus) := by
  intro hsub
  let x100 : Spec (.of Poly3Q) := pt100Prime
  have hp_clean : x100 ∈
      (⟨specIdealSheaf (Ideal.span {(MvPolynomial.X 2 : Poly3Q)}), 1⟩ :
        MarkedIdeal (Spec (.of Poly3Q))).singularLocus := by
    rw [MarkedIdeal.mem_singularLocus_iff]
    change (1 : ℕ∞) ≤ (specIdealSheaf (Ideal.span {(MvPolynomial.X 2 : Poly3Q)})).orderAt
      (pt100Prime : Spec (.of (MvPolynomial (Fin 3) ℚ)))
    rw [orderAt_specIdealSheaf, Ideal.one_le_orderAt_iff, Ideal.span_singleton_le_iff_mem]
    change evalUnit0 (MvPolynomial.X 2) = 0
    simp [evalUnit0]
  have hp_xz : (2 : ℕ∞) ≤
      (Ideal.span {(MvPolynomial.X 0 : Poly3Q) * MvPolynomial.X 2}).orderAt pt100Prime := by
    have hmem := hsub hp_clean
    rw [xzBoundaryFactorization_def, coordBoundaryFactorization_marked, x0_mul_x2_ideal_eq,
      MarkedIdeal.mem_singularLocus_iff] at hmem
    rw [← orderAt_specIdealSheaf]
    exact hmem
  have hder : MvPolynomial.pderiv 2 ((MvPolynomial.X 0 : Poly3Q) * MvPolynomial.X 2) ∈
      pt100Prime.asIdeal :=
    derivation_mem_prime_of_two_le_orderAt (pderivZ 2) pt100Prime hp_xz
  have hx0 : (MvPolynomial.X 0 : Poly3Q) ∈ pt100Prime.asIdeal := by
    simpa [MvPolynomial.pderiv_X] using hder
  have hev0 : evalUnit0 (MvPolynomial.X 0) = 0 := hx0
  simp [evalUnit0] at hev0

/-- **Sharpness Part 1b**: `C_bad = ⟨X₂⟩` is NOT permissible for `⟨⟨X₀ * X₂⟩, 2⟩`. -/
theorem not_isPermissibleCenter_bad_xz :
    ¬ xzBoundaryFactorization.marked.IsPermissibleCenter
        (specIdealSheaf (Ideal.span {(MvPolynomial.X 2 : Poly3Q)})) := by
  rw [xzBoundaryFactorization_def, coordBoundaryFactorization_marked, x0_mul_x2_ideal_eq,
    MarkedIdeal.isPermissibleCenter_iff, ← specIdealSheaf_pow, specIdealSheaf_le_iff,
    Ideal.span_singleton_pow, Ideal.span_singleton_le_iff_mem]
  intro hmem
  obtain ⟨q, hq⟩ := Ideal.mem_span_singleton.mp hmem
  have hd := congrArg (evalUnit0 ∘ MvPolynomial.pderiv 2) hq
  simp [Function.comp_apply, evalUnit0, sq, MvPolynomial.pderiv_X] at hd

/-- **Sharpness Part 2a**: `Comp(xzBoundaryFactorization, 1) = ⟨⟨X₀, X₂⟩, 1⟩`. -/
theorem companion_xz_eq :
    companionOfFactorization xzBoundaryFactorization 1 =
      ⟨specIdealSheaf (Ideal.span {(MvPolynomial.X 0 : Poly3Q), MvPolynomial.X 2}), 1⟩ := by
  rw [companionOfFactorization_def, xzBoundaryFactorization_def, coordBoundaryFactorization_clean,
    coordBoundaryFactorization_monomial, coordBoundaryFactorization_marked,
    companionMarkedIdeal_of_lt _ _ (by decide : 1 < 2)]
  refine MarkedIdeal.ext ?_ rfl
  dsimp only
  rw [show 2 - 1 = 1 from rfl, pow_one, pow_one, ← specIdealSheaf_sup, specIdealSheaf_inj,
    coordMonomialIdeal_def, coordMonomial_def, Finset.prod_singleton, Finsupp.single_eq_same,
    pow_one, sup_comm, ← Ideal.span_union, Set.singleton_union]

/-- **Sharpness Part 2b**: `Sing(Comp(xzBoundaryFactorization, 1)) = Sing(⟨X₀ * X₂⟩, 2)`. -/
theorem singularLocus_companion_eq_singularLocus_xz :
    (companionOfFactorization xzBoundaryFactorization 1).singularLocus =
      xzBoundaryFactorization.marked.singularLocus := by
  ext x
  rw [companion_xz_eq, xzBoundaryFactorization_def, coordBoundaryFactorization_marked,
    x0_mul_x2_ideal_eq, MarkedIdeal.mem_singularLocus_iff, MarkedIdeal.mem_singularLocus_iff]
  dsimp only
  let p : PrimeSpectrum (MvPolynomial (Fin 3) ℚ) := x
  change ((1 : ℕ) : ℕ∞) ≤
      (specIdealSheaf (Ideal.span {(MvPolynomial.X 0 : Poly3Q), MvPolynomial.X 2})).orderAt
        (p : Spec (.of (MvPolynomial (Fin 3) ℚ))) ↔
    ((2 : ℕ) : ℕ∞) ≤
      (specIdealSheaf (Ideal.span {(MvPolynomial.X 0 : Poly3Q) * MvPolynomial.X 2})).orderAt
        (p : Spec (.of (MvPolynomial (Fin 3) ℚ)))
  rw [orderAt_specIdealSheaf, orderAt_specIdealSheaf, Nat.cast_one, Ideal.one_le_orderAt_iff,
    Ideal.span_le]
  refine ⟨fun hsub ↦ le_orderAt_span_singleton_of_mem_pow ?_, fun hord y hy ↦ ?_⟩
  · rw [sq]
    exact Ideal.mul_mem_mul (hsub (Set.mem_insert _ _)) (hsub (Set.mem_insert_of_mem _ rfl))
  · rcases Set.mem_insert_iff.mp hy with rfl | hy2
    · have hd : MvPolynomial.pderiv 2 ((MvPolynomial.X 0 : Poly3Q) * MvPolynomial.X 2) ∈
          p.asIdeal :=
        derivation_mem_prime_of_two_le_orderAt (pderivZ 2) p hord
      simpa [MvPolynomial.pderiv_X] using hd
    · rw [Set.mem_singleton_iff.mp hy2]
      have hd : MvPolynomial.pderiv 0 ((MvPolynomial.X 0 : Poly3Q) * MvPolynomial.X 2) ∈
          p.asIdeal :=
        derivation_mem_prime_of_two_le_orderAt (pderivZ 0) p hord
      simpa [MvPolynomial.pderiv_X] using hd

/-- **Sharpness Part 2c**: `C_comp = ⟨X₀, X₂⟩` is permissible for both marked and companion ideals.
-/
theorem isPermissibleCenter_comp_xz :
    xzBoundaryFactorization.marked.IsPermissibleCenter
        (specIdealSheaf (Ideal.span {(MvPolynomial.X 0 : Poly3Q), MvPolynomial.X 2})) ∧
      (companionOfFactorization xzBoundaryFactorization 1).IsPermissibleCenter
        (specIdealSheaf (Ideal.span {(MvPolynomial.X 0 : Poly3Q), MvPolynomial.X 2})) := by
  let C := specIdealSheaf (Ideal.span {(MvPolynomial.X 0 : Poly3Q), MvPolynomial.X 2})
  have hI : xzBoundaryFactorization.clean ≤ C ^ 1 := by
    rw [pow_one, xzBoundaryFactorization_def, coordBoundaryFactorization_clean,
      specIdealSheaf_le_iff, Ideal.span_singleton_le_iff_mem]
    exact Ideal.subset_span (Set.mem_insert_of_mem _ rfl)
  have hD : xzBoundaryFactorization.monomial ≤ C ^ (2 - 1) := by
    rw [show 2 - 1 = 1 from rfl, pow_one, xzBoundaryFactorization_def,
      coordBoundaryFactorization_monomial, specIdealSheaf_le_iff, coordMonomialIdeal_def,
      coordMonomial_def, Finset.prod_singleton, Finsupp.single_eq_same, pow_one,
      Ideal.span_singleton_le_iff_mem]
    exact Ideal.subset_span (Set.mem_insert _ _)
  have htr := isPermissible_of_companion (b := 2) (c := 1) (by decide) hI hD
  rw [← xzBoundaryFactorization.ideal_eq_mul] at htr
  exact ⟨htr.2.1, htr.2.2.2⟩

/-- **Sharpness Part 3**: blowing up `C_comp = ⟨X₀, X₂⟩` resolves `⟨⟨X₀ * X₂⟩, 2⟩` in 1 step. -/
theorem isResolved_markedTransform_xz :
    (xzBoundaryFactorization.marked.markedTransform
      (specIdealSheaf
        (Ideal.span {(MvPolynomial.X 0 : Poly3Q), MvPolynomial.X 2}))).IsResolved := by
  have h23 : 2 ≤ 3 := by decide
  let sw := MvPolynomial.renameEquiv ℚ (Equiv.swap (1 : Fin 3) 2)
  let s : Fin 2 → Poly3Q := ![MvPolynomial.X 0, MvPolynomial.X 2]
  let C₀ : Ideal Poly3Q := Ideal.span {MvPolynomial.X 0, MvPolynomial.X 2}
  let I₀ : Ideal Poly3Q := Ideal.span {MvPolynomial.X 0 * MvPolynomial.X 2}
  have hb_gen (j : Fin 2) :
      sw.toRingEquiv (MvPolynomial.X (Fin.castLE h23 j)) = s j := by
    fin_cases j
    · change (MvPolynomial.rename (Equiv.swap (1 : Fin 3) 2)) (MvPolynomial.X 0) = MvPolynomial.X 0
      rw [MvPolynomial.rename_X, Equiv.swap_apply_of_ne_of_ne (by decide) (by decide)]
    · change (MvPolynomial.rename (Equiv.swap (1 : Fin 3) 2)) (MvPolynomial.X 1) = MvPolynomial.X 2
      rw [MvPolynomial.rename_X, Equiv.swap_apply_left]
  have hs : Ideal.span (Set.range s) = C₀ := by
    change Ideal.span (Set.range ![(MvPolynomial.X 0 : Poly3Q), MvPolynomial.X 2]) = C₀
    rw [Matrix.range_cons_cons_empty]
  have hC₀_eq : (coordCenterIdeal ℚ h23).map sw.toRingEquiv.toRingHom = C₀ := by
    rw [coordCenterIdeal_def, Ideal.map_span, ← Set.range_comp, ← hs]
    congr 2
    exact funext hb_gen
  rw [xzBoundaryFactorization_def, coordBoundaryFactorization_marked, x0_mul_x2_ideal_eq,
    MarkedIdeal.isResolved_iff_forall_lt]
  intro y
  obtain ⟨i₀, p, rfl⟩ := exists_specBlowupChartι_eq hs y
  rw [MarkedIdeal.markedTransform_mult, MarkedIdeal.markedTransform_ideal,
    ← Scheme.IdealSheafData.orderAt_comap_of_isOpenImmersion _ (specBlowupChartι C₀ _)]
  let a_base : Poly3Q := MvPolynomial.X (Fin.castLE h23 i₀)
  have ha_base : a_base ∈ coordCenterIdeal ℚ h23 := by
    rw [coordCenterIdeal_def]
    exact Ideal.subset_span (Set.mem_range_self i₀)
  have hb_eq : sw.toRingEquiv a_base = s i₀ := hb_gen i₀
  let B₀ := (coordCenterIdeal ℚ h23).affineBlowup a_base (Localization.Away a_base)
  let B₁ := C₀.affineBlowup (s i₀) (Localization.Away (s i₀))
  let eB : B₀ ≃+* B₁ := affineBlowupMapEquiv sw.toRingEquiv hC₀_eq ha_base hb_eq
  let eTot : Poly3Q ≃+* B₁ := (coordBlowupAlgEquiv ℚ h23 i₀).toRingEquiv.trans eB
  let j_other : Fin 2 := if i₀ = 0 then 1 else 0
  have hj_ne : j_other ≠ i₀ := by
    fin_cases i₀
    · decide
    · decide
  have hmul_div : algebraMap Poly3Q B₀ a_base *
      coordBlowupAlgEquiv ℚ h23 i₀ (MvPolynomial.X (Fin.castLE h23 j_other)) =
      algebraMap Poly3Q B₀ (MvPolynomial.X (Fin.castLE h23 j_other)) := by
    rw [coordBlowupAlgEquiv_apply_X_eq_divBy ℚ h23 i₀ j_other hj_ne]
    ext
    exact algebraMap_mul_divBy _ _
  have hprod_B₀ :
      algebraMap Poly3Q B₀ (MvPolynomial.X 0 * MvPolynomial.X 1) =
        algebraMap Poly3Q B₀ a_base ^ 2 *
          coordBlowupAlgEquiv ℚ h23 i₀ (MvPolynomial.X (Fin.castLE h23 j_other)) := by
    rw [sq, mul_assoc, hmul_div, ← map_mul]
    congr 1
    fin_cases i₀
    · rfl
    · exact mul_comm _ _
  have hsw_prod : sw.toRingEquiv ((MvPolynomial.X 0 : Poly3Q) * MvPolynomial.X 1) =
      MvPolynomial.X 0 * MvPolynomial.X 2 := by
    change (MvPolynomial.rename (Equiv.swap (1 : Fin 3) 2))
        (MvPolynomial.X 0 * MvPolynomial.X 1) = _
    rw [map_mul, MvPolynomial.rename_X, MvPolynomial.rename_X,
      Equiv.swap_apply_of_ne_of_ne (by decide) (by decide), Equiv.swap_apply_left]
  have hI₀_map : I₀.map (algebraMap Poly3Q B₁) =
      Ideal.span {algebraMap Poly3Q B₁ (s i₀) ^ 2} *
        (Ideal.span {MvPolynomial.X (Fin.castLE h23 j_other)}).map
          eTot.toRingHom := by
    rw [Ideal.map_span, Set.image_singleton, Ideal.map_span, Set.image_singleton,
      Ideal.span_singleton_mul_span_singleton]
    congr 1
    have h1 := congrArg eB hprod_B₀
    rw [← hsw_prod, ← affineBlowupMapEquiv_algebraMap sw.toRingEquiv hC₀_eq ha_base hb_eq, h1,
      map_mul, map_pow, affineBlowupMapEquiv_algebraMap sw.toRingEquiv hC₀_eq ha_base hb_eq, hb_eq]
    rfl
  dsimp only
  rw [comap_controlledTransform_specBlowupChartι_of_eq_mul C₀ I₀ _ 2 hI₀_map]
  refine orderAt_comap_ringEquiv_lt eTot (orderAt_span_lt_two_of_isUnit_pderiv
    (Fin.castLE h23 j_other) ?_) p
  rw [MvPolynomial.pderiv_X_self]
  exact isUnit_one

/-! #### Arithmetic and Cuspidal-Cylinder Companion Witnesses -/

theorem isResolved_companion_specIntTwelve :
    (companionOfFactorization specIntTwelveFactorization 1).IsResolved := by
  have hcop : Scheme.IdealSheafData.specIntPrincipalIdealSheaf 3 ⊔
      Scheme.IdealSheafData.specIntPrincipalIdealSheaf 4 = ⊤ := by
    ext U : 2
    have htop : Ideal.span {(3 : Γ(Spec (.of ℤ), ⊤))} ⊔
        Ideal.span {(4 : Γ(Spec (.of ℤ), ⊤))} = ⊤ := by
      refine (Ideal.eq_top_iff_one _).mpr ?_
      have hbez : (-1 : Γ(Spec (.of ℤ), ⊤)) * 3 + 1 * 4 = 1 := by norm_num
      rw [← hbez]
      exact add_mem
        (Ideal.mem_sup_left (Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self _)))
        (Ideal.mem_sup_right (Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self _)))
    simp only [Scheme.IdealSheafData.specIntPrincipalIdealSheaf_def,
      Scheme.IdealSheafData.ideal_sup, Pi.sup_apply, Scheme.IdealSheafData.ofIdealTop_ideal,
      ← Ideal.map_sup, Int.cast_ofNat, htop, Ideal.map_top, Scheme.IdealSheafData.ideal_top,
      Pi.top_apply]
  rw [companionOfFactorization_def, specIntTwelveFactorization_clean,
    specIntTwelveFactorization_monomial, specIntTwelveFactorization_marked,
    companionMarkedIdeal_of_lt _ _ (by decide : 1 < 2)]
  rw [show 2 - 1 = 1 from rfl, show 1 * 1 = 1 from rfl, pow_one, pow_one, hcop]
  exact MarkedIdeal.isResolved_top_one _

theorem mem_singularLocus_companion_specIntTwelve_two_six :
    specIntPrimeTwo ∈ (companionOfFactorization specIntTwelveTwoSixFactorization 1).singularLocus :=
  by
  rw [companionOfFactorization_def, specIntTwelveTwoSixFactorization_clean,
    specIntTwelveTwoSixFactorization_monomial, specIntTwelveTwoSixFactorization_marked,
    companionMarkedIdeal_of_lt _ _ (by decide : 1 < 2)]
  rw [show 2 - 1 = 1 from rfl, show 1 * 1 = 1 from rfl, pow_one, pow_one,
    sup_eq_right.mpr Scheme.IdealSheafData.specIntPrincipalIdealSheaf_six_le_two,
    MarkedIdeal.mem_singularLocus_iff]
  dsimp only
  let p : PrimeSpectrum ℤ := specIntPrimeTwo
  have h2 : Scheme.IdealSheafData.specIntPrincipalIdealSheaf 2 =
      specIdealSheaf (Ideal.span {(2 : ℤ)}) := by
    rw [specIdealSheaf_def, Scheme.IdealSheafData.specIntPrincipalIdealSheaf_def, Ideal.map_span,
      Set.image_singleton, map_ofNat]
    rfl
  change (1 : ℕ∞) ≤ (Scheme.IdealSheafData.specIntPrincipalIdealSheaf 2).orderAt
    (p : Spec (.of ℤ))
  rw [h2, orderAt_specIdealSheaf, Ideal.one_le_orderAt_iff]
  exact le_rfl

/-- **Exact singleton singular locus of the cuspidal-cylinder companion ideal**. -/
theorem singularLocus_companion_cuspCylinder_eq_singleton :
    (companionOfFactorization cuspCylinderFactorization 2).singularLocus =
      {(originPrime ℚ (Fin 3) : Spec (.of Poly3Q))} := by
  let x₀ : Spec (.of Poly3Q) := originPrime ℚ (Fin 3)
  change (companionOfFactorization cuspCylinderFactorization 2).singularLocus = {x₀}
  ext x
  let p : PrimeSpectrum (MvPolynomial (Fin 3) ℚ) := x
  have hmult : cuspCylinderFactorization.marked.mult = 3 := rfl
  rw [companionOfFactorization_def, hmult,
    singularLocus_companionMarkedIdeal _ _ (by decide : 0 < 2) (by decide : 2 < 3),
    Set.mem_inter_iff, Set.mem_singleton_iff]
  refine ⟨fun ⟨hp_clean, hp_mon⟩ ↦ ?_, fun hx_eq ↦ ?_⟩
  · rw [cuspCylinderFactorization_def, coordBoundaryFactorization_clean,
      MarkedIdeal.mem_singularLocus_iff] at hp_clean
    rw [cuspCylinderFactorization_def, coordBoundaryFactorization_monomial,
      MarkedIdeal.mem_singularLocus_iff] at hp_mon
    dsimp only at hp_clean hp_mon
    change (2 : ℕ∞) ≤ (specIdealSheaf (Ideal.span {cuspCleanPoly})).orderAt
      (p : Spec (.of (MvPolynomial (Fin 3) ℚ))) at hp_clean
    change ((3 - 2 : ℕ) : ℕ∞) ≤
      (specIdealSheaf (coordMonomialIdeal ℚ {0} (Finsupp.single 0 1))).orderAt
        (p : Spec (.of (MvPolynomial (Fin 3) ℚ))) at hp_mon
    rw [orderAt_specIdealSheaf] at hp_clean hp_mon
    have hx0 : MvPolynomial.X 0 ∈ p.asIdeal := by
      rwa [show ((3 - 2 : ℕ) : ℕ∞) = 1 from rfl, Ideal.one_le_orderAt_iff, coordMonomialIdeal_def,
        coordMonomial_def, Finset.prod_singleton, Finsupp.single_eq_same, pow_one,
        Ideal.span_singleton_le_iff_mem] at hp_mon
    have hz_der : MvPolynomial.pderiv 2 cuspCleanPoly ∈ p.asIdeal :=
      derivation_mem_prime_of_two_le_orderAt (pderivZ 2) p hp_clean
    have hy_der : MvPolynomial.pderiv 1 cuspCleanPoly ∈ p.asIdeal :=
      derivation_mem_prime_of_two_le_orderAt (pderivZ 1) p hp_clean
    have hz_eq : MvPolynomial.pderiv 2 cuspCleanPoly = 2 * MvPolynomial.X 2 := by
      simp [cuspCleanPoly_def, sq, pow_three, MvPolynomial.pderiv_X]
      ring
    have hy_eq : MvPolynomial.pderiv 1 cuspCleanPoly = -3 * MvPolynomial.X 1 ^ 2 := by
      simp [cuspCleanPoly_def, sq, pow_three, MvPolynomial.pderiv_X]
      ring
    rw [hz_eq] at hz_der
    rw [hy_eq] at hy_der
    have hx2 : MvPolynomial.X 2 ∈ p.asIdeal := by
      have hm := p.asIdeal.mul_mem_left (MvPolynomial.C (2⁻¹ : ℚ)) hz_der
      rwa [← mul_assoc, ← map_ofNat MvPolynomial.C 2, ← map_mul,
        inv_mul_cancel₀ (by norm_num : (2 : ℚ) ≠ 0), map_one, one_mul] at hm
    have hx1_sq : MvPolynomial.X 1 ^ 2 ∈ p.asIdeal := by
      have hm := p.asIdeal.mul_mem_left (MvPolynomial.C ((-3)⁻¹ : ℚ)) hy_der
      rwa [← mul_assoc, ← map_ofNat MvPolynomial.C 3, ← map_neg, ← map_mul,
        inv_mul_cancel₀ (by norm_num : (-3 : ℚ) ≠ 0), map_one, one_mul] at hm
    have hx1 : MvPolynomial.X 1 ∈ p.asIdeal := p.isPrime.mem_of_pow_mem 2 hx1_sq
    have hvars : MvPolynomial.idealOfVars (Fin 3) ℚ ≤ p.asIdeal := by
      rw [MvPolynomial.idealOfVars, Ideal.span_le]
      rintro _ ⟨i, rfl⟩
      fin_cases i
      · exact hx0
      · exact hx1
      · exact hx2
    exact PrimeSpectrum.ext ((MvPolynomial.isMaximal_idealOfVars (Fin 3) ℚ).eq_of_le
      p.isPrime.ne_top hvars).symm
  · subst hx_eq
    rw [cuspCylinderFactorization_def, coordBoundaryFactorization_clean,
      coordBoundaryFactorization_monomial, MarkedIdeal.mem_singularLocus_iff,
      MarkedIdeal.mem_singularLocus_iff]
    dsimp only
    change (2 : ℕ∞) ≤ (specIdealSheaf (Ideal.span {cuspCleanPoly})).orderAt
        (originPrime ℚ (Fin 3) : Spec (.of Poly3Q)) ∧
      ((3 - 2 : ℕ) : ℕ∞) ≤
        (specIdealSheaf (coordMonomialIdeal ℚ {0} (Finsupp.single 0 1))).orderAt
          (originPrime ℚ (Fin 3) : Spec (.of Poly3Q))
    rw [orderAt_specIdealSheaf, orderAt_specIdealSheaf, orderAt_coordMonomialIdeal_originPrime,
      Finset.sum_singleton, Finsupp.single_eq_same]
    refine ⟨le_orderAt_span_singleton_of_mem_pow ?_, le_rfl⟩
    have hx1 : MvPolynomial.X 1 ∈ (originPrime ℚ (Fin 3)).asIdeal :=
      Ideal.subset_span (Set.mem_range_self 1)
    have hx2 : MvPolynomial.X 2 ∈ (originPrime ℚ (Fin 3)).asIdeal :=
      Ideal.subset_span (Set.mem_range_self 2)
    rw [cuspCleanPoly_def]
    refine ((originPrime ℚ (Fin 3)).asIdeal ^ 2).sub_mem ?_ ?_
    · rw [sq, sq]
      exact Ideal.mul_mem_mul hx2 hx2
    · rw [pow_three, sq]
      exact Ideal.mul_mem_mul hx1 (((originPrime ℚ (Fin 3)).asIdeal).mul_mem_right _ hx1)

/-- On `𝔸³_ℚ`, `Sing(⟨X₂^2 - X₁^3⟩, 2)` is NOT contained in `Sing(⟨X₀ * (X₂^2 - X₁^3)⟩, 3)`. -/
theorem not_singularLocus_cuspClean_subset :
    ¬ ((⟨specIdealSheaf (Ideal.span {cuspCleanPoly}), 2⟩ :
          MarkedIdeal (Spec (.of Poly3Q))).singularLocus ⊆
        cuspCylinderFactorization.marked.singularLocus) := by
  intro hsub
  let x100 : Spec (.of Poly3Q) := pt100Prime
  have hp_clean : x100 ∈
      (⟨specIdealSheaf (Ideal.span {cuspCleanPoly}), 2⟩ :
        MarkedIdeal (Spec (.of Poly3Q))).singularLocus := by
    rw [MarkedIdeal.mem_singularLocus_iff]
    change (2 : ℕ∞) ≤ (specIdealSheaf (Ideal.span {cuspCleanPoly})).orderAt
      (pt100Prime : Spec (.of (MvPolynomial (Fin 3) ℚ)))
    rw [orderAt_specIdealSheaf]
    refine le_orderAt_span_singleton_of_mem_pow ?_
    have hy : MvPolynomial.X 1 ∈ pt100Prime.asIdeal := by
      change evalUnit0 (MvPolynomial.X 1) = 0
      simp [evalUnit0]
    have hz : MvPolynomial.X 2 ∈ pt100Prime.asIdeal := by
      change evalUnit0 (MvPolynomial.X 2) = 0
      simp [evalUnit0]
    rw [cuspCleanPoly_def]
    refine (pt100Prime.asIdeal ^ 2).sub_mem ?_ ?_
    · rw [sq, sq]
      exact Ideal.mul_mem_mul hz hz
    · rw [pow_three, sq]
      exact Ideal.mul_mem_mul hy (pt100Prime.asIdeal.mul_mem_right _ hy)
  have hp3 : (3 : ℕ∞) ≤
      (coordMonomialIdeal ℚ ({0} : Finset (Fin 3)) (Finsupp.single 0 1)).orderAt pt100Prime +
        (Ideal.span {cuspCleanPoly}).orderAt pt100Prime := by
    have hmem := hsub hp_clean
    rw [cuspCylinderFactorization_def, coordBoundaryFactorization_marked,
      MarkedIdeal.mem_singularLocus_iff, specIdealSheaf_mul, orderAt_mul_of_isRegular] at hmem
    dsimp only at hmem
    rw [← orderAt_specIdealSheaf, ← orderAt_specIdealSheaf]
    exact hmem
  have hx0_zero :
      (coordMonomialIdeal ℚ ({0} : Finset (Fin 3)) (Finsupp.single 0 1)).orderAt pt100Prime = 0 :=
    by
    rw [Ideal.orderAt_eq_zero_iff, coordMonomialIdeal_def, coordMonomial_def,
      Finset.prod_singleton, Finsupp.single_eq_same, pow_one, Ideal.span_singleton_le_iff_mem]
    intro hx0
    have hev0 : evalUnit0 (MvPolynomial.X 0) = 0 := hx0
    simp [evalUnit0] at hev0
  rw [hx0_zero, zero_add] at hp3
  have hd2 : MvPolynomial.pderiv 2 (MvPolynomial.pderiv 2 cuspCleanPoly) ∈ pt100Prime.asIdeal :=
    derivation_iter_two_mem_prime_of_three_le_orderAt (pderivZ 2) pt100Prime hp3
  have hd2_eq : MvPolynomial.pderiv 2 (MvPolynomial.pderiv 2 cuspCleanPoly) = 2 := by
    simp [cuspCleanPoly_def, sq, pow_three, MvPolynomial.pderiv_X]
    norm_num
  rw [hd2_eq] at hd2
  have hev2 : evalUnit0 2 = 0 := hd2
  norm_num [evalUnit0] at hev2

private lemma cuspClean_mem_center_sq : cuspCleanPoly ∈ coordCenterIdeal ℚ (le_refl 3) ^ 2 := by
  have hx1 : (MvPolynomial.X 1 : Poly3Q) ∈ coordCenterIdeal ℚ (le_refl 3) :=
    mem_coordCenterIdeal_three 1
  have hx2 : (MvPolynomial.X 2 : Poly3Q) ∈ coordCenterIdeal ℚ (le_refl 3) :=
    mem_coordCenterIdeal_three 2
  rw [cuspCleanPoly_def]
  refine (coordCenterIdeal ℚ (le_refl 3) ^ 2).sub_mem ?_ ?_
  · rw [sq, sq]
    exact Ideal.mul_mem_mul hx2 hx2
  · rw [pow_three, sq]
    exact Ideal.mul_mem_mul hx1 ((coordCenterIdeal ℚ (le_refl 3)).mul_mem_right _ hx1)

private lemma cuspMonomial_le_center :
    coordMonomialIdeal ℚ ({0} : Finset (Fin 3)) (Finsupp.single 0 1) ≤
      coordCenterIdeal ℚ (le_refl 3) := by
  rw [coordMonomialIdeal_def, coordMonomial_def, Finset.prod_singleton, Finsupp.single_eq_same,
    pow_one, Ideal.span_singleton_le_iff_mem]
  exact mem_coordCenterIdeal_three 0

/-- The origin center `⟨X₀, X₁, X₂⟩` is permissible for both `cuspCylinderFactorization.marked`
and `companionOfFactorization cuspCylinderFactorization 2`. -/
theorem isPermissibleCenter_origin_cuspCylinder :
    let C := specIdealSheaf (coordCenterIdeal ℚ (le_refl 3))
    cuspCylinderFactorization.marked.IsPermissibleCenter C ∧
      (companionOfFactorization cuspCylinderFactorization 2).IsPermissibleCenter C := by
  intro C
  have hI : cuspCylinderFactorization.clean ≤ C ^ 2 := by
    change specIdealSheaf (Ideal.span {cuspCleanPoly}) ≤ C ^ 2
    rw [← specIdealSheaf_pow, specIdealSheaf_le_iff, Ideal.span_singleton_le_iff_mem]
    exact cuspClean_mem_center_sq
  have hD : cuspCylinderFactorization.monomial ≤ C ^ (3 - 2) := by
    change specIdealSheaf (coordMonomialIdeal ℚ {0} (Finsupp.single 0 1)) ≤ C ^ (3 - 2)
    rw [show 3 - 2 = 1 from rfl, pow_one, specIdealSheaf_le_iff]
    exact cuspMonomial_le_center
  have htr := isPermissible_of_companion (b := 3) (c := 2) (by decide) hI hD
  rw [← cuspCylinderFactorization.ideal_eq_mul] at htr
  exact ⟨htr.2.1, htr.2.2.2⟩

private lemma mul_coordBlowupAlgEquiv_X (i₀ j : Fin 3) (hj : j ≠ i₀) :
    algebraMap Poly3Q
        ((coordCenterIdeal ℚ (le_refl 3)).affineBlowup
          (MvPolynomial.X (Fin.castLE (le_refl 3) i₀))
          (Localization.Away (MvPolynomial.X (R := ℚ) (Fin.castLE (le_refl 3) i₀))))
        (MvPolynomial.X (Fin.castLE (le_refl 3) i₀)) *
      coordBlowupAlgEquiv ℚ (le_refl 3) i₀ (MvPolynomial.X (Fin.castLE (le_refl 3) j)) =
      algebraMap Poly3Q _ (MvPolynomial.X (Fin.castLE (le_refl 3) j)) := by
  rw [coordBlowupAlgEquiv_apply_X_eq_divBy ℚ (le_refl 3) i₀ j hj]
  ext
  exact algebraMap_mul_divBy _ _

/-- **Clean-multiplicity drop on the `y`-chart (`i₀ = 1`)** of `Bl_{⟨X₀,X₁,X₂⟩}(𝔸³_ℚ)`. -/
theorem orderAt_lt_two_clean_transform_cuspCylinder_yChart
    (p : Spec (.of ((coordCenterIdeal ℚ (le_refl 3)).affineBlowup
      (MvPolynomial.X (Fin.castLE (le_refl 3) 1))
      (Localization.Away (MvPolynomial.X (R := ℚ) (Fin.castLE (le_refl 3) 1)))))) :
    (((specIdealSheaf (coordCenterIdeal ℚ (le_refl 3))).controlledTransform
      (specIdealSheaf (Ideal.span {cuspCleanPoly})) 2).comap
        (specBlowupChartι (coordCenterIdeal ℚ (le_refl 3))
          (mem_coordCenterIdeal_three 1))).orderAt p < 2 := by
  let C₀ := coordCenterIdeal ℚ (le_refl 3)
  let a₁ : Poly3Q := MvPolynomial.X (Fin.castLE (le_refl 3) 1)
  let B := C₀.affineBlowup a₁ (Localization.Away a₁)
  let ψ := coordBlowupAlgEquiv ℚ (le_refl 3) 1
  let g : Poly3Q := MvPolynomial.X 2 ^ 2 - MvPolynomial.X 1
  have hmap : (Ideal.span {cuspCleanPoly}).map (algebraMap Poly3Q B) =
      Ideal.span {algebraMap Poly3Q B a₁ ^ 2} *
        (Ideal.span {g}).map ψ.toRingEquiv.toRingHom := by
    rw [Ideal.map_span, Set.image_singleton, Ideal.map_span, Set.image_singleton,
      Ideal.span_singleton_mul_span_singleton]
    congr 2
    have hx1 : ψ (MvPolynomial.X 1) = algebraMap Poly3Q B a₁ :=
      coordBlowupAlgEquiv_apply_X_eq_of_eq ℚ (le_refl 3) 1
    have hx2 : algebraMap Poly3Q B a₁ * ψ (MvPolynomial.X 2) =
        algebraMap Poly3Q B (MvPolynomial.X 2) :=
      mul_coordBlowupAlgEquiv_X 1 2 (by decide)
    change algebraMap Poly3Q B cuspCleanPoly = algebraMap Poly3Q B a₁ ^ 2 * ψ g
    rw [cuspCleanPoly_def, map_sub, map_pow, ← hx2,
      show (MvPolynomial.X 1 : Poly3Q) = a₁ from rfl, map_pow]
    rw [show g = MvPolynomial.X 2 ^ 2 - MvPolynomial.X 1 from rfl, map_sub, map_pow, hx1]
    ring
  rw [comap_controlledTransform_specBlowupChartι_of_eq_mul C₀ _ _ 2 hmap]
  refine orderAt_comap_ringEquiv_lt ψ.toRingEquiv (orderAt_span_lt_two_of_isUnit_pderiv 1 ?_) p
  have hd : MvPolynomial.pderiv 1 g = -1 := by
    simp [g, sq, MvPolynomial.pderiv_X]
  rw [hd]
  exact isUnit_one.neg

/-- **Clean-multiplicity drop on the `z`-chart (`i₀ = 2`)** of `Bl_{⟨X₀,X₁,X₂⟩}(𝔸³_ℚ)`. -/
theorem orderAt_lt_two_clean_transform_cuspCylinder_zChart
    (p : Spec (.of ((coordCenterIdeal ℚ (le_refl 3)).affineBlowup
      (MvPolynomial.X (Fin.castLE (le_refl 3) 2))
      (Localization.Away (MvPolynomial.X (R := ℚ) (Fin.castLE (le_refl 3) 2)))))) :
    (((specIdealSheaf (coordCenterIdeal ℚ (le_refl 3))).controlledTransform
      (specIdealSheaf (Ideal.span {cuspCleanPoly})) 2).comap
        (specBlowupChartι (coordCenterIdeal ℚ (le_refl 3))
          (mem_coordCenterIdeal_three 2))).orderAt p < 2 := by
  let C₀ := coordCenterIdeal ℚ (le_refl 3)
  let a₂ : Poly3Q := MvPolynomial.X (Fin.castLE (le_refl 3) 2)
  let B := C₀.affineBlowup a₂ (Localization.Away a₂)
  let ψ := coordBlowupAlgEquiv ℚ (le_refl 3) 2
  let g : Poly3Q := 1 - MvPolynomial.X 2 * MvPolynomial.X 1 ^ 3
  have hmap : (Ideal.span {cuspCleanPoly}).map (algebraMap Poly3Q B) =
      Ideal.span {algebraMap Poly3Q B a₂ ^ 2} *
        (Ideal.span {g}).map ψ.toRingEquiv.toRingHom := by
    rw [Ideal.map_span, Set.image_singleton, Ideal.map_span, Set.image_singleton,
      Ideal.span_singleton_mul_span_singleton]
    congr 2
    have hx2 : ψ (MvPolynomial.X 2) = algebraMap Poly3Q B a₂ :=
      coordBlowupAlgEquiv_apply_X_eq_of_eq ℚ (le_refl 3) 2
    have hx1 : algebraMap Poly3Q B a₂ * ψ (MvPolynomial.X 1) =
        algebraMap Poly3Q B (MvPolynomial.X 1) :=
      mul_coordBlowupAlgEquiv_X 2 1 (by decide)
    change algebraMap Poly3Q B cuspCleanPoly = algebraMap Poly3Q B a₂ ^ 2 * ψ g
    rw [cuspCleanPoly_def, map_sub, map_pow, map_pow, ← hx1,
      show (MvPolynomial.X 2 : Poly3Q) = a₂ from rfl]
    rw [show g = 1 - MvPolynomial.X 2 * MvPolynomial.X 1 ^ 3 from rfl,
      map_sub, map_one, map_mul, map_pow, hx2]
    ring
  rw [comap_controlledTransform_specBlowupChartι_of_eq_mul C₀ _ _ 2 hmap]
  refine orderAt_comap_ringEquiv_lt ψ.toRingEquiv (fun q ↦ ?_) p
  by_contra hnot
  have hge := not_lt.mp hnot
  have hg_mem : g ∈ q.asIdeal :=
    (Ideal.span_singleton_le_iff_mem _).mp
      ((Ideal.one_le_orderAt_iff _ q).mp ((by decide : (1 : ℕ∞) ≤ 2).trans hge))
  have hder : MvPolynomial.pderiv 2 g ∈ q.asIdeal :=
    derivation_mem_prime_of_two_le_orderAt (pderivZ 2) q hge
  have hd : MvPolynomial.pderiv 2 g = -MvPolynomial.X 1 ^ 3 := by
    simp [g, pow_three, MvPolynomial.pderiv_X]
  rw [hd] at hder
  have h1 : (1 : Poly3Q) ∈ q.asIdeal := by
    have hadd := q.asIdeal.add_mem hg_mem
      (q.asIdeal.mul_mem_left (MvPolynomial.X 2) (q.asIdeal.neg_mem_iff.mp hder))
    simpa [g] using hadd
  exact q.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem q.asIdeal h1 isUnit_one)

private lemma cuspCylinder_chart_nonboundary_lt_three (i₀ : Fin 3) (hi₀ : 0 ≠ i₀)
    (p : Spec (.of ((coordCenterIdeal ℚ (le_refl 3)).affineBlowup
      (MvPolynomial.X (Fin.castLE (le_refl 3) i₀))
      (Localization.Away (MvPolynomial.X (R := ℚ) (Fin.castLE (le_refl 3) i₀))))))
    (hclean : (((specIdealSheaf (coordCenterIdeal ℚ (le_refl 3))).controlledTransform
      (specIdealSheaf (Ideal.span {cuspCleanPoly})) 2).comap
        (specBlowupChartι (coordCenterIdeal ℚ (le_refl 3))
          (mem_coordCenterIdeal_three i₀))).orderAt p < 2) :
    (((specIdealSheaf (coordCenterIdeal ℚ (le_refl 3))).controlledTransform
        cuspCylinderFactorization.monomial 1).comap
          (specBlowupChartι (coordCenterIdeal ℚ (le_refl 3)) (mem_coordCenterIdeal_three i₀)) *
      ((specIdealSheaf (coordCenterIdeal ℚ (le_refl 3))).controlledTransform
        cuspCylinderFactorization.clean 2).comap
          (specBlowupChartι (coordCenterIdeal ℚ (le_refl 3))
            (mem_coordCenterIdeal_three i₀))).orderAt p < 3 := by
  let C₀ := coordCenterIdeal ℚ (le_refl 3)
  let a := (MvPolynomial.X (Fin.castLE (le_refl 3) i₀) : Poly3Q)
  let B := C₀.affineBlowup a (Localization.Away a)
  let ψ := coordBlowupAlgEquiv ℚ (le_refl 3) i₀
  have : IsRegular (Spec (.of B)) := by
    have : IsRegularRing Poly3Q := TauCeti.IsRegularRing.of_smooth (R := ℚ)
    have : IsRegularRing B := IsRegularRing.of_ringEquiv ψ.toRingEquiv
    exact inferInstance
  have hmapD : (coordMonomialIdeal ℚ ({0} : Finset (Fin 3)) (Finsupp.single 0 1)).map
      (algebraMap Poly3Q B) = Ideal.span {algebraMap Poly3Q B a ^ 1} *
        (Ideal.span {(MvPolynomial.X 0 : Poly3Q)}).map ψ.toRingEquiv.toRingHom := by
    rw [pow_one, coordMonomialIdeal_def, coordMonomial_def, Finset.prod_singleton,
      Finsupp.single_eq_same, pow_one, Ideal.map_span, Set.image_singleton, Ideal.map_span,
      Set.image_singleton, Ideal.span_singleton_mul_span_singleton]
    congr 2
    exact (mul_coordBlowupAlgEquiv_X i₀ 0 hi₀).symm
  change (((specIdealSheaf C₀).controlledTransform
      (specIdealSheaf (coordMonomialIdeal ℚ {0} (Finsupp.single 0 1))) 1).comap _ *
    ((specIdealSheaf C₀).controlledTransform
      (specIdealSheaf (Ideal.span {cuspCleanPoly})) 2).comap _).orderAt p < 3
  rw [comap_controlledTransform_specBlowupChartι_of_eq_mul C₀ _ _ 1 hmapD, orderAt_mul_of_isRegular]
  have hu0 : IsUnit (MvPolynomial.pderiv (0 : Fin 3) (MvPolynomial.X 0 : Poly3Q)) := by
    rw [MvPolynomial.pderiv_X_self]
    exact isUnit_one
  have h1 : (specIdealSheaf ((Ideal.span {(MvPolynomial.X 0 : Poly3Q)}).map
      ψ.toRingEquiv.toRingHom)).orderAt p < 2 :=
    orderAt_comap_ringEquiv_lt ψ.toRingEquiv (orderAt_span_lt_two_of_isUnit_pderiv 0 hu0) p
  exact lt_of_le_of_lt (add_le_add (Order.le_of_lt_add_one h1) (Order.le_of_lt_add_one hclean))
    (by decide : (1 : ℕ∞) + 1 < 3)

/-- **Global one-step resolution of the cuspidal cylinder with boundary** under blowing up
`C = ⟨X₀, X₁, X₂⟩`. -/
theorem isResolved_markedTransform_cuspCylinder :
    (cuspCylinderFactorization.marked.markedTransform
      (specIdealSheaf (coordCenterIdeal ℚ (le_refl 3)))).IsResolved := by
  let C₀ := coordCenterIdeal ℚ (le_refl 3)
  let C := specIdealSheaf C₀
  have hD_le : C.totalTransform cuspCylinderFactorization.monomial ≤
      C.exceptionalIdealSheaf ^ (3 - 2) := by
    rw [show 3 - 2 = 1 from rfl, pow_one, ← Scheme.IdealSheafData.totalTransform_self]
    exact Scheme.IdealSheafData.comap_mono C.blowupToBase
      (specIdealSheaf_le_iff.mpr cuspMonomial_le_center)
  have hI_le : C.totalTransform cuspCylinderFactorization.clean ≤
      C.exceptionalIdealSheaf ^ 2 := by
    rw [← Scheme.IdealSheafData.totalTransform_self, ← Scheme.IdealSheafData.totalTransform_pow]
    refine Scheme.IdealSheafData.comap_mono C.blowupToBase ?_
    change specIdealSheaf (Ideal.span {cuspCleanPoly}) ≤ C ^ 2
    rw [← specIdealSheaf_pow, specIdealSheaf_le_iff, Ideal.span_singleton_le_iff_mem]
    exact cuspClean_mem_center_sq
  have hs : Ideal.span (Set.range fun i : Fin 3 ↦
      (MvPolynomial.X (Fin.castLE (le_refl 3) i) : Poly3Q)) = C₀ :=
    (coordCenterIdeal_def ℚ (le_refl 3)).symm
  rw [MarkedIdeal.isResolved_iff_forall_lt]
  intro y
  obtain ⟨i₀, p, rfl⟩ := exists_specBlowupChartι_eq hs y
  have hmult : cuspCylinderFactorization.marked.mult = 3 := rfl
  rw [MarkedIdeal.markedTransform_mult, MarkedIdeal.markedTransform_ideal,
    cuspCylinderFactorization.ideal_eq_mul, hmult,
    controlledTransform_mul_boundary (by decide : 2 ≤ 3) hD_le hI_le,
    ← Scheme.IdealSheafData.orderAt_comap_of_isOpenImmersion _ (specBlowupChartι C₀ _),
    Scheme.IdealSheafData.comap_mul, show 3 - 2 = 1 from rfl, Nat.cast_ofNat]
  fin_cases i₀
  · let a₀ : Poly3Q := MvPolynomial.X (Fin.castLE (le_refl 3) 0)
    let B := C₀.affineBlowup a₀ (Localization.Away a₀)
    let ψ := coordBlowupAlgEquiv ℚ (le_refl 3) 0
    have hmapD : (coordMonomialIdeal ℚ ({0} : Finset (Fin 3)) (Finsupp.single 0 1)).map
        (algebraMap Poly3Q B) = Ideal.span {algebraMap Poly3Q B a₀ ^ 1} * ⊤ := by
      rw [pow_one, ← Ideal.one_eq_top, mul_one, coordMonomialIdeal_def, coordMonomial_def,
        Finset.prod_singleton, Finsupp.single_eq_same, pow_one, Ideal.map_span,
        Set.image_singleton]
      rfl
    let g₀ : Poly3Q := MvPolynomial.X 2 ^ 2 - MvPolynomial.X 0 * MvPolynomial.X 1 ^ 3
    have hmapI : (Ideal.span {cuspCleanPoly}).map (algebraMap Poly3Q B) =
        Ideal.span {algebraMap Poly3Q B a₀ ^ 2} *
          (Ideal.span {g₀}).map ψ.toRingEquiv.toRingHom := by
      rw [Ideal.map_span, Set.image_singleton, Ideal.map_span, Set.image_singleton,
        Ideal.span_singleton_mul_span_singleton]
      congr 2
      have hx0 : ψ (MvPolynomial.X 0) = algebraMap Poly3Q B a₀ :=
        coordBlowupAlgEquiv_apply_X_eq_of_eq ℚ (le_refl 3) 0
      have hx1 : algebraMap Poly3Q B a₀ * ψ (MvPolynomial.X 1) =
          algebraMap Poly3Q B (MvPolynomial.X 1) :=
        mul_coordBlowupAlgEquiv_X 0 1 (by decide)
      have hx2 : algebraMap Poly3Q B a₀ * ψ (MvPolynomial.X 2) =
          algebraMap Poly3Q B (MvPolynomial.X 2) :=
        mul_coordBlowupAlgEquiv_X 0 2 (by decide)
      change algebraMap Poly3Q B cuspCleanPoly = algebraMap Poly3Q B a₀ ^ 2 * ψ g₀
      rw [cuspCleanPoly_def, map_sub, map_pow, map_pow, ← hx1, ← hx2,
        show g₀ = MvPolynomial.X 2 ^ 2 - MvPolynomial.X 0 * MvPolynomial.X 1 ^ 3 from rfl,
        map_sub, map_pow, map_mul, map_pow, hx0]
      ring
    change ((C.controlledTransform
        (specIdealSheaf (coordMonomialIdeal ℚ {0} (Finsupp.single 0 1))) 1).comap _ *
      (C.controlledTransform (specIdealSheaf (Ideal.span {cuspCleanPoly})) 2).comap _).orderAt p < 3
    rw [comap_controlledTransform_specBlowupChartι_of_eq_mul C₀ _ _ 1 hmapD, specIdealSheaf_top,
      ← Scheme.IdealSheafData.one_eq_top, one_mul,
      comap_controlledTransform_specBlowupChartι_of_eq_mul C₀ _ _ 2 hmapI]
    refine orderAt_comap_ringEquiv_lt ψ.toRingEquiv (fun q ↦ ?_) p
    by_contra hnot
    have hd2 : MvPolynomial.pderiv 2 (MvPolynomial.pderiv 2 g₀) ∈ q.asIdeal :=
      derivation_iter_two_mem_prime_of_three_le_orderAt (pderivZ 2) q (not_lt.mp hnot)
    have hd2_eq : MvPolynomial.pderiv 2 (MvPolynomial.pderiv 2 g₀) = 2 := by
      simp [g₀, sq, pow_three, MvPolynomial.pderiv_X]
      norm_num
    rw [hd2_eq] at hd2
    have hu2 : IsUnit (2 : Poly3Q) :=
      (isUnit_iff_ne_zero.mpr (by norm_num : (2 : ℚ) ≠ 0)).map MvPolynomial.C
    exact q.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem q.asIdeal hd2 hu2)
  · exact cuspCylinder_chart_nonboundary_lt_three 1 (by decide) p
      (orderAt_lt_two_clean_transform_cuspCylinder_yChart p)
  · exact cuspCylinder_chart_nonboundary_lt_three 2 (by decide) p
      (orderAt_lt_two_clean_transform_cuspCylinder_zChart p)

end SharpnessAndWitnesses

end AlgebraicGeometry.EmbeddedDesingularization.CompanionIdeal
