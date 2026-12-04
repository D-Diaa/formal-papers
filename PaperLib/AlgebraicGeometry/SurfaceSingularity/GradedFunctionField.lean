module

public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
public import Mathlib.RingTheory.GradedAlgebra.Homogeneous.Ideal
public import Mathlib.RingTheory.Ideal.Height
public import Mathlib.RingTheory.Localization.FractionRing
public import TauCeti.FieldTheory.FunctionField.Basic
public import TauCeti.FieldTheory.FunctionField.ConstantField
public import TauCeti.RingTheory.Localization.AtPrime

import Mathlib.FieldTheory.FinTrdeg
import Mathlib.RingTheory.GradedAlgebra.Radical
import Mathlib.RingTheory.Ideal.AssociatedPrime.Basic
import TauCeti.FieldTheory.IntermediateField.Adjoin.Transcendental
import TauCeti.RingTheory.DiscreteValuationRing.IntegrallyClosed
import TauCeti.RingTheory.GradedAlgebra.FiniteType
import TauCeti.RingTheory.KrullDimension.FiniteType
import TauCeti.RingTheory.SerreCondition.Normal

/-!
# Function Fields of Graded Normal Surface Domains

Given a Noetherian normal finite-type `ℕ`-graded domain `A` of Krull dimension `2` over a field `k`
with `𝒜 0 = span k {1}` and effective grading (`gcd {ℓ > 0 | 𝒜 ℓ ≠ ⊥} = 1`), this module
constructs its degree-zero rational function field `K₀ ⊂ Frac(A)`, proves `K₀ / k` is an algebraic
function field of one variable with exact constant field `k`, and establishes the Serre `(S₂)`
homogeneous height-one localization criterion for graded pieces `𝒜 ℓ`.

## Main declarations

* `AlgebraicGeometry.GradedSurfaceCurve.degreeZeroField`: the degree-zero subfield `K₀ ⊆ Frac(A)`
  consisting of homogeneous ratios `a / b` with `a, b ∈ 𝒜 n` (`b ≠ 0`).
* `AlgebraicGeometry.GradedSurfaceCurve.IsHomHeightOnePrime`: predicate for homogeneous prime
  ideals of height `1` in `A`.
* `AlgebraicGeometry.GradedSurfaceCurve.irrelevantIdeal`, `irrelevantIdeal_isMaximal`: the
  maximal irrelevant ideal `𝒜₊` when `𝒜 0 = span k {1}`.
* `AlgebraicGeometry.GradedSurfaceCurve.exists_unit_grade_one`: existence of nonzero homogeneous
  elements `u ∈ 𝒜 (M + 1)`, `v ∈ 𝒜 M` from effective grading.
* `AlgebraicGeometry.GradedSurfaceCurve.mem_grade_iff_div_gradeOne_mem`,
  `transcendental_gradeOneRatio`, `adjoin_gradeOneRatio_eq_top`: graded recognition via
  `T = u / v`, transcendence of `T` over `K₀`, and `K₀(T) = Frac(A)`.
* `AlgebraicGeometry.GradedSurfaceCurve.isFunctionField_degreeZeroField`,
  `isIntegrallyClosedIn_degreeZeroField`: `K₀ / k` is a function field with exact constants `k`.
* `AlgebraicGeometry.GradedSurfaceCurve.mem_range_algebraMap_iff_forall_homHeightOnePrime`: a
  ratio `a / b` (`a : A`, `b ∈ 𝒜 d`, `b ≠ 0`) lies in `A` iff it lies in `A_𝔭` for every
  homogeneous height-`1` prime `𝔭`.
-/

@[expose] public section

open DirectSum Ideal

open scoped nonZeroDivisors

namespace AlgebraicGeometry.GradedSurfaceCurve

noncomputable section

universe u v

variable {k : Type u} {A : Type v} [Field k] [CommRing A] [IsDomain A] [Algebra k A]

section DegreeZeroField

variable (𝒜 : ℕ → Submodule k A) [GradedAlgebra 𝒜]

/-- Predicate that a ratio `z ∈ Frac(A)` can be written as `a / b` for homogeneous elements
`a, b ∈ 𝒜 n` of common degree `n` with `b ≠ 0`. -/
def IsDegreeZeroRatio (z : FractionRing A) : Prop :=
  ∃ (n : ℕ) (a b : A), a ∈ 𝒜 n ∧ b ∈ 𝒜 n ∧ b ≠ 0 ∧
    z = algebraMap A (FractionRing A) a / algebraMap A (FractionRing A) b

/-- The **degree-zero subfield** `K₀ ⊆ Frac(A)` of a `ℕ`-graded `k`-domain `(A, 𝒜)`. -/
def degreeZeroField : IntermediateField k (FractionRing A) where
  carrier := {z : FractionRing A | IsDegreeZeroRatio 𝒜 z}
  zero_mem' := ⟨0, 0, 1, zero_mem _, SetLike.one_mem_graded _, one_ne_zero, by simp⟩
  one_mem' := ⟨0, 1, 1, SetLike.one_mem_graded _, SetLike.one_mem_graded _, one_ne_zero, by simp⟩
  add_mem' := by
    rintro x y ⟨n, a, b, ha, hb, hb0, rfl⟩ ⟨m, c, d, hc, hd, hd0, rfl⟩
    have hbK : algebraMap A (FractionRing A) b ≠ 0 :=
      mt (FaithfulSMul.algebraMap_eq_zero_iff A (FractionRing A)).mp hb0
    have hdK : algebraMap A (FractionRing A) d ≠ 0 :=
      mt (FaithfulSMul.algebraMap_eq_zero_iff A (FractionRing A)).mp hd0
    refine ⟨n + m, a * d + c * b, b * d,
      add_mem (SetLike.mul_mem_graded ha hd) (add_comm m n ▸ SetLike.mul_mem_graded hc hb),
      SetLike.mul_mem_graded hb hd, mul_ne_zero hb0 hd0, ?_⟩
    simp only [map_add, map_mul]
    field_simp
  mul_mem' := by
    rintro x y ⟨n, a, b, ha, hb, hb0, rfl⟩ ⟨m, c, d, hc, hd, hd0, rfl⟩
    refine ⟨n + m, a * c, b * d, SetLike.mul_mem_graded ha hc, SetLike.mul_mem_graded hb hd,
      mul_ne_zero hb0 hd0, ?_⟩
    simp only [map_mul]
    ring
  inv_mem' := by
    rintro x ⟨n, a, b, ha, hb, hb0, rfl⟩
    by_cases ha0 : a = 0
    · subst ha0
      simp only [map_zero, zero_div, inv_zero]
      exact ⟨0, 0, 1, zero_mem _, SetLike.one_mem_graded _, one_ne_zero, by simp⟩
    · refine ⟨n, b, a, hb, ha, ha0, ?_⟩
      rw [inv_div]
  algebraMap_mem' r := ⟨0, algebraMap k A r, 1, SetLike.algebraMap_mem_graded 𝒜 r,
    SetLike.one_mem_graded _, one_ne_zero, by
    rw [map_one, div_one, IsScalarTower.algebraMap_apply k A (FractionRing A)]⟩

@[simp]
theorem mem_degreeZeroField_iff (z : FractionRing A) :
    z ∈ degreeZeroField 𝒜 ↔
      ∃ (n : ℕ) (a b : A), a ∈ 𝒜 n ∧ b ∈ 𝒜 n ∧ b ≠ 0 ∧
        z = algebraMap A (FractionRing A) a / algebraMap A (FractionRing A) b :=
  Iff.rfl

/-- Predicate that `𝔭 : Ideal A` is a homogeneous prime ideal of height `1`. -/
def IsHomHeightOnePrime (𝔭 : Ideal A) : Prop :=
  𝔭.IsPrime ∧ 𝔭.IsHomogeneous 𝒜 ∧ 𝔭.height = 1

omit [IsDomain A] in
theorem isHomHeightOnePrime_def (𝔭 : Ideal A) :
    IsHomHeightOnePrime 𝒜 𝔭 = (𝔭.IsPrime ∧ 𝔭.IsHomogeneous 𝒜 ∧ 𝔭.height = 1) := rfl

omit [IsDomain A] in
@[simp, grind =]
theorem isHomHeightOnePrime_iff (𝔭 : Ideal A) :
    IsHomHeightOnePrime 𝒜 𝔭 ↔ 𝔭.IsPrime ∧ 𝔭.IsHomogeneous 𝒜 ∧ 𝔭.height = 1 := Iff.rfl

/-- The irrelevant ideal `𝒜₊ = span {x | ∃ d > 0, x ∈ 𝒜 d}` of `A`. -/
def irrelevantIdeal : Ideal A :=
  Ideal.span {x : A | ∃ d : ℕ, 0 < d ∧ x ∈ 𝒜 d}

omit [IsDomain A] [GradedAlgebra 𝒜] in
theorem irrelevantIdeal_def :
    irrelevantIdeal 𝒜 = Ideal.span {x : A | ∃ d : ℕ, 0 < d ∧ x ∈ 𝒜 d} := rfl

omit [IsDomain A] in
private lemma mem_irrelevantIdeal_iff_projZero_eq_zero (x : A) :
    x ∈ irrelevantIdeal 𝒜 ↔ GradedRing.projZeroRingHom' 𝒜 x = 0 := by
  classical
  constructor
  · intro hx
    rw [irrelevantIdeal_def] at hx
    refine Submodule.span_induction ?_ (by simp)
      (fun a b _ _ ha hb ↦ by rw [map_add, ha, hb, add_zero])
      (fun r a _ ha ↦ by rw [smul_eq_mul, map_mul, ha, mul_zero]) hx
    rintro y ⟨d, hd, hy⟩
    ext
    simp only [GradedRing.coe_projZeroRingHom'_apply, GradedRing.projZeroRingHom_apply,
      decompose_of_mem_ne 𝒜 hy hd.ne', ZeroMemClass.coe_zero]
  · intro hx
    have h0 : (decompose 𝒜 x 0 : A) = 0 := by
      have hcoe := congrArg Subtype.val hx
      simpa only [GradedRing.coe_projZeroRingHom'_apply, GradedRing.projZeroRingHom_apply,
        ZeroMemClass.coe_zero] using hcoe
    rw [← sum_support_decompose 𝒜 x]
    refine Ideal.sum_mem _ fun d _ ↦ ?_
    rcases Nat.eq_zero_or_pos d with rfl | hd
    · rw [h0]; exact (irrelevantIdeal 𝒜).zero_mem
    · exact Ideal.subset_span ⟨d, hd, (decompose 𝒜 x d).2⟩

/-- When `𝒜 0 = span k {1}`, `irrelevantIdeal 𝒜` is a maximal ideal of `A`. -/
theorem irrelevantIdeal_isMaximal (hzero : 𝒜 0 = Submodule.span k {(1 : A)}) :
    (irrelevantIdeal 𝒜).IsMaximal := by
  have hbij : Function.Bijective (algebraMap k (𝒜 0)) := by
    refine ⟨fun c₁ c₂ h ↦ ?_, fun ⟨a, ha⟩ ↦ ?_⟩
    · have hA : algebraMap k A c₁ = algebraMap k A c₂ := by
        rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one]
        rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one] at h
        exact congrArg Subtype.val h
      exact FaithfulSMul.algebraMap_injective k A hA
    · rw [hzero, Submodule.mem_span_singleton] at ha
      obtain ⟨c, rfl⟩ := ha
      refine ⟨c, Subtype.ext ?_⟩
      rw [Algebra.algebraMap_eq_smul_one]
      rfl
  let e : 𝒜 0 ≃+* k := (RingEquiv.ofBijective (algebraMap k (𝒜 0)) hbij).symm
  let φ : A →+* k := e.toRingHom.comp (GradedRing.projZeroRingHom' 𝒜)
  have hsurj : Function.Surjective φ := e.surjective.comp (GradedRing.projZeroRingHom'_surjective 𝒜)
  have hker : RingHom.ker φ = irrelevantIdeal 𝒜 := by
    ext x
    rw [RingHom.mem_ker, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom,
      e.map_eq_zero_iff, ← mem_irrelevantIdeal_iff_projZero_eq_zero]
  rw [← hker]
  exact RingHom.ker_isMaximal_of_surjective φ hsurj

end DegreeZeroField

section GradeOneAndTrdeg

private lemma algebraMap_frac_ne_zero {x : A} (hx : x ≠ 0) :
    algebraMap A (FractionRing A) x ≠ 0 :=
  mt (FaithfulSMul.algebraMap_eq_zero_iff A (FractionRing A)).mp hx

private lemma gradeOneRatio_ne_zero {u v : A} (hu : u ≠ 0) (hv : v ≠ 0) :
    algebraMap A (FractionRing A) u / algebraMap A (FractionRing A) v ≠ 0 :=
  div_ne_zero (algebraMap_frac_ne_zero hu) (algebraMap_frac_ne_zero hv)

variable (𝒜 : ℕ → Submodule k A) [GradedAlgebra 𝒜]

private lemma exists_graded_diff_gcd :
    ∀ (g : ℕ), 0 < g →
      (∀ d : ℕ, 1 < d → ∃ ℓ : ℕ, 0 < ℓ ∧ 𝒜 ℓ ≠ ⊥ ∧ ¬ d ∣ ℓ) →
      (∃ (d : ℕ) (u v : A), u ∈ 𝒜 (d + g) ∧ u ≠ 0 ∧ v ∈ 𝒜 d ∧ v ≠ 0) →
      ∃ (M : ℕ) (u v : A), u ∈ 𝒜 (M + 1) ∧ u ≠ 0 ∧ v ∈ 𝒜 M ∧ v ≠ 0 := by
  intro g
  induction g using Nat.strong_induction_on with
  | _ g ih =>
    intro hg heff ⟨d, u, v, hu, hu0, hv, hv0⟩
    by_cases hg1 : g = 1
    · subst hg1; exact ⟨d, u, v, hu, hu0, hv, hv0⟩
    · have hg_gt : 1 < g := by omega
      obtain ⟨ℓ, hℓpos, hℓne, hndiv⟩ := heff g hg_gt
      have ⟨w, hw, hw0⟩ : ∃ w : A, w ∈ 𝒜 ℓ ∧ w ≠ 0 := by
        by_contra! hall
        exact hℓne (Submodule.eq_bot_iff _ |>.mpr hall)
      let r : ℕ := Nat.gcd g ℓ
      have hr_pos : 0 < r := Nat.gcd_pos_of_pos_left ℓ hg
      have hr_lt : r < g := by
        have hle : r ≤ g := Nat.gcd_le_left ℓ hg
        refine lt_of_le_of_ne hle fun heq ↦ hndiv ?_
        rw [← heq]
        exact Nat.gcd_dvd_right g ℓ
      let a : ℤ := Nat.gcdA g ℓ
      let b : ℤ := Nat.gcdB g ℓ
      have hbez : (r : ℤ) = (g : ℤ) * a + (ℓ : ℤ) * b := Nat.gcd_eq_gcd_ab g ℓ
      let p₁ : ℕ := a.toNat
      let q₁ : ℕ := (-a).toNat
      let p₂ : ℕ := b.toNat
      let q₂ : ℕ := (-b).toNat
      have ha_eq : a = (p₁ : ℤ) - (q₁ : ℤ) := by dsimp [p₁, q₁]; omega
      have hb_eq : b = (p₂ : ℤ) - (q₂ : ℤ) := by dsimp [p₂, q₂]; omega
      let u' : A := u ^ p₁ * v ^ q₁ * w ^ p₂
      let v' : A := v ^ p₁ * u ^ q₁ * w ^ q₂
      let M' : ℕ := p₁ * d + q₁ * (d + g) + q₂ * ℓ
      have hdeg_eq : p₁ * (d + g) + q₁ * d + p₂ * ℓ = M' + r := by
        dsimp only [M']
        zify
        rw [hbez, ha_eq, hb_eq]
        ring
      have hu' : u' ∈ 𝒜 (M' + r) := by
        rw [← hdeg_eq]
        exact SetLike.mul_mem_graded
          (SetLike.mul_mem_graded (SetLike.pow_mem_graded p₁ hu) (SetLike.pow_mem_graded q₁ hv))
          (SetLike.pow_mem_graded p₂ hw)
      have hv' : v' ∈ 𝒜 M' :=
        SetLike.mul_mem_graded
          (SetLike.mul_mem_graded (SetLike.pow_mem_graded p₁ hv) (SetLike.pow_mem_graded q₁ hu))
          (SetLike.pow_mem_graded q₂ hw)
      have hu'0 : u' ≠ 0 :=
        mul_ne_zero (mul_ne_zero (pow_ne_zero p₁ hu0) (pow_ne_zero q₁ hv0)) (pow_ne_zero p₂ hw0)
      have hv'0 : v' ≠ 0 :=
        mul_ne_zero (mul_ne_zero (pow_ne_zero p₁ hv0) (pow_ne_zero q₁ hu0)) (pow_ne_zero q₂ hw0)
      exact ih r hr_lt hr_pos heff ⟨M', u', v', hu', hu'0, hv', hv'0⟩

/-- From an effective grading (`∀ d > 1, ∃ ℓ > 0, 𝒜 ℓ ≠ ⊥ ∧ ¬ d ∣ ℓ`), there exist nonzero
homogeneous elements `u ∈ 𝒜 (M + 1)` and `v ∈ 𝒜 M` of consecutive degrees. -/
theorem exists_unit_grade_one
    (heff : ∀ d : ℕ, 1 < d → ∃ ℓ : ℕ, 0 < ℓ ∧ 𝒜 ℓ ≠ ⊥ ∧ ¬ d ∣ ℓ) :
    ∃ (M : ℕ) (u v : A), u ∈ 𝒜 (M + 1) ∧ u ≠ 0 ∧ v ∈ 𝒜 M ∧ v ≠ 0 := by
  obtain ⟨ℓ₀, hℓ₀pos, hℓ₀ne, _⟩ := heff 2 (by omega)
  have ⟨u₀, hu₀, hu₀0⟩ : ∃ u₀ : A, u₀ ∈ 𝒜 ℓ₀ ∧ u₀ ≠ 0 := by
    by_contra! hall
    exact hℓ₀ne (Submodule.eq_bot_iff _ |>.mpr hall)
  exact exists_graded_diff_gcd 𝒜 ℓ₀ hℓ₀pos heff
    ⟨0, u₀, 1, by simpa using hu₀, hu₀0, SetLike.one_mem_graded _, one_ne_zero⟩

/-- An element `x : A` lies in `𝒜 ℓ` iff `(algebraMap A (FractionRing A) x) / T ^ ℓ` lies in
`degreeZeroField 𝒜`, where `T = u / v` for nonzero `u ∈ 𝒜 (M + 1)`, `v ∈ 𝒜 M`. -/
theorem mem_grade_iff_div_gradeOne_mem {M : ℕ} {u v : A} (hu : u ∈ 𝒜 (M + 1)) (hu0 : u ≠ 0)
    (hv : v ∈ 𝒜 M) (hv0 : v ≠ 0) (ℓ : ℕ) (x : A) :
    x ∈ 𝒜 ℓ ↔
      algebraMap A (FractionRing A) x /
          (algebraMap A (FractionRing A) u / algebraMap A (FractionRing A) v) ^ ℓ ∈
        degreeZeroField 𝒜 := by
  classical
  have huK : algebraMap A (FractionRing A) u ≠ 0 :=
    mt (FaithfulSMul.algebraMap_eq_zero_iff A (FractionRing A)).mp hu0
  have hvK : algebraMap A (FractionRing A) v ≠ 0 :=
    mt (FaithfulSMul.algebraMap_eq_zero_iff A (FractionRing A)).mp hv0
  constructor
  · intro hx
    rw [mem_degreeZeroField_iff]
    refine ⟨ℓ * (M + 1), x * v ^ ℓ, u ^ ℓ, ?_, SetLike.pow_mem_graded ℓ hu, pow_ne_zero ℓ hu0, ?_⟩
    · have hadd : ℓ + ℓ * M = ℓ * (M + 1) := by ring
      rw [← hadd]
      exact SetLike.mul_mem_graded hx (SetLike.pow_mem_graded ℓ hv)
    · simp only [map_mul, map_pow, div_pow]
      field_simp
  · intro hmem
    rw [mem_degreeZeroField_iff] at hmem
    obtain ⟨n, a, b, ha, hb, hb0, heq⟩ := hmem
    have hbK : algebraMap A (FractionRing A) b ≠ 0 :=
      mt (FaithfulSMul.algebraMap_eq_zero_iff A (FractionRing A)).mp hb0
    have hK : algebraMap A (FractionRing A) (x * v ^ ℓ * b) =
        algebraMap A (FractionRing A) (a * u ^ ℓ) := by
      simp only [map_mul, map_pow]
      have h1 : algebraMap A (FractionRing A) x =
          (algebraMap A (FractionRing A) a / algebraMap A (FractionRing A) b) *
            (algebraMap A (FractionRing A) u / algebraMap A (FractionRing A) v) ^ ℓ :=
        (div_eq_iff (pow_ne_zero ℓ (div_ne_zero huK hvK))).mp heq
      rw [h1, div_pow]
      field_simp
    have hA : x * v ^ ℓ * b = a * u ^ ℓ := IsFractionRing.injective A (FractionRing A) hK
    let c : A := v ^ ℓ * b
    have hc : c ∈ 𝒜 (ℓ * M + n) := SetLike.mul_mem_graded (SetLike.pow_mem_graded ℓ hv) hb
    have hc0 : c ≠ 0 := mul_ne_zero (pow_ne_zero ℓ hv0) hb0
    have hrhs : a * u ^ ℓ ∈ 𝒜 (ℓ + (ℓ * M + n)) := by
      have hdeg : n + ℓ * (M + 1) = ℓ + (ℓ * M + n) := by ring
      rw [← hdeg]
      exact SetLike.mul_mem_graded ha (SetLike.pow_mem_graded ℓ hu)
    have hxc : x * c ∈ 𝒜 (ℓ + (ℓ * M + n)) := by
      rw [show x * c = x * v ^ ℓ * b by dsimp [c]; ring, hA]
      exact hrhs
    have hdec_eq : x = (decompose 𝒜 x ℓ : A) := by
      conv_lhs => rw [← sum_support_decompose 𝒜 x]
      rw [Finset.sum_eq_single ℓ]
      · intro i hi hne
        have hcomp : (decompose 𝒜 (x * c) (i + (ℓ * M + n)) : A) = 0 :=
          decompose_of_mem_ne 𝒜 hxc (by omega)
        have hmul_comp : ((decompose 𝒜 x i : A) * c) = 0 := by
          have hx_eq : ∑ j ∈ (decompose 𝒜 x).support, (decompose 𝒜 x j : A) * c = x * c := by
            rw [← Finset.sum_mul, sum_support_decompose]
          have h1 : (decompose 𝒜
              (∑ j ∈ (decompose 𝒜 x).support, (decompose 𝒜 x j : A) * c)
              (i + (ℓ * M + n)) : A) = 0 := by
            rw [hx_eq]
            exact hcomp
          rw [decompose_sum, DFinsupp.finsetSum_apply, Submodule.coe_sum] at h1
          have hsingle : ∑ j ∈ (decompose 𝒜 x).support,
              (decompose 𝒜 ((decompose 𝒜 x j : A) * c) (i + (ℓ * M + n)) : A) =
              (decompose 𝒜 ((decompose 𝒜 x i : A) * c) (i + (ℓ * M + n)) : A) := by
            refine Finset.sum_eq_single i (fun j _ hji ↦ ?_) (fun hni ↦ absurd hi hni)
            exact decompose_of_mem_ne 𝒜 (SetLike.mul_mem_graded (decompose 𝒜 x j).2 hc) (by omega)
          rw [hsingle,
            decompose_of_mem_same 𝒜 (SetLike.mul_mem_graded (decompose 𝒜 x i).2 hc)] at h1
          exact h1
        rcases mul_eq_zero.mp hmul_comp with hxi | hcz
        · exact hxi
        · exact absurd hcz hc0
      · intro hnot
        have hx0 : (decompose 𝒜 x ℓ : A) = 0 := by
          simpa using DFinsupp.notMem_support_iff.mp hnot
        rw [hx0]
    rw [hdec_eq]
    exact (decompose 𝒜 x ℓ).2

/-- The grade-`1` ratio `T = u / v ∈ Frac(A)` is transcendental over `degreeZeroField 𝒜`. -/
theorem transcendental_gradeOneRatio {M : ℕ} {u v : A} (hu : u ∈ 𝒜 (M + 1)) (hu0 : u ≠ 0)
    (hv : v ∈ 𝒜 M) (hv0 : v ≠ 0) :
    Transcendental (degreeZeroField 𝒜)
      (algebraMap A (FractionRing A) u / algebraMap A (FractionRing A) v) := by
  let T : FractionRing A := algebraMap A (FractionRing A) u / algebraMap A (FractionRing A) v
  refine transcendental_iff_injective.mpr (injective_iff_map_eq_zero _ |>.mpr fun p hp ↦ ?_)
  classical
  by_contra hp0
  obtain ⟨i, hpi⟩ : ∃ i, p.coeff i ≠ 0 := by
    by_contra! hzero
    exact hp0 (by ext j; simpa using hzero j)
  let s := p.support
  have hc_data : ∀ j : s, ∃ (n : ℕ) (a b : A), a ∈ 𝒜 n ∧ b ∈ 𝒜 n ∧ b ≠ 0 ∧
      ((p.coeff j.1 : degreeZeroField 𝒜) : FractionRing A) =
        algebraMap A (FractionRing A) a / algebraMap A (FractionRing A) b :=
    fun j ↦ (mem_degreeZeroField_iff 𝒜 _).mp (p.coeff j.1).2
  choose n a b ha hb hb0 hceq using hc_data
  let d : ℕ := p.natDegree
  let B : A := ∏ j : s, b j
  have hB0 : B ≠ 0 := Finset.prod_ne_zero_iff.mpr fun j _ ↦ hb0 j
  have hB_deg : B ∈ 𝒜 (∑ j : s, n j) := by
    change (∏ j ∈ (Finset.univ : Finset s), b j) ∈ 𝒜 (∑ j ∈ (Finset.univ : Finset s), n j)
    exact SetLike.prod_mem_graded 𝒜 n b fun j _ ↦ hb j
  have hterm : ∀ j : s,
      (algebraMap A (FractionRing A) B * algebraMap A (FractionRing A) (v ^ d)) *
        (((p.coeff j.1 : degreeZeroField 𝒜) : FractionRing A) * T ^ j.1) =
      algebraMap A (FractionRing A)
        ((a j * ∏ k ∈ Finset.univ.erase j, b k) * u ^ j.1 * v ^ (d - j.1)) := by
    intro j
    have hj_le : j.1 ≤ d := Polynomial.le_natDegree_of_mem_supp _ j.2
    have hB_split : algebraMap A (FractionRing A) B =
        algebraMap A (FractionRing A) (b j) *
          algebraMap A (FractionRing A) (∏ k ∈ Finset.univ.erase j, b k) := by
      dsimp only [B]
      rw [← Finset.mul_prod_erase Finset.univ b (Finset.mem_univ j), map_mul]
    have hv_split : algebraMap A (FractionRing A) (v ^ d) =
        algebraMap A (FractionRing A) (v ^ j.1) *
          algebraMap A (FractionRing A) (v ^ (d - j.1)) := by
      rw [← map_mul, ← pow_add, Nat.add_sub_cancel' hj_le]
    have hbjK : algebraMap A (FractionRing A) (b j) ≠ 0 := algebraMap_frac_ne_zero (hb0 j)
    rw [hceq j, hB_split, hv_split]
    simp only [map_mul, map_pow, div_pow, T]
    field_simp [hbjK, algebraMap_frac_ne_zero hv0]
  have hterm_mem : ∀ j : s,
      (a j * ∏ k ∈ Finset.univ.erase j, b k) * u ^ j.1 * v ^ (d - j.1) ∈
        𝒜 ((∑ k : s, n k) + d * M + j.1) := by
    intro j
    have hj_le : j.1 ≤ d := Polynomial.le_natDegree_of_mem_supp _ j.2
    have hprod_deg : n j + ∑ k ∈ Finset.univ.erase j, n k = ∑ k : s, n k :=
      Finset.add_sum_erase Finset.univ n (Finset.mem_univ j)
    have htot : (∑ k : s, n k) + j.1 * (M + 1) + (d - j.1) * M =
        (∑ k : s, n k) + d * M + j.1 := by
      zify [hj_le]; ring
    rw [← htot, ← hprod_deg]
    exact SetLike.mul_mem_graded
      (SetLike.mul_mem_graded
        (SetLike.mul_mem_graded (ha j)
          (SetLike.prod_mem_graded 𝒜 n b fun k _ ↦ hb k))
        (SetLike.pow_mem_graded j.1 hu))
      (SetLike.pow_mem_graded (d - j.1) hv)
  have hsum_zero : algebraMap A (FractionRing A)
      (∑ j : s, (a j * ∏ k ∈ Finset.univ.erase j, b k) * u ^ j.1 * v ^ (d - j.1)) = 0 := by
    rw [map_sum]
    calc ∑ j : s, algebraMap A (FractionRing A)
            ((a j * ∏ k ∈ Finset.univ.erase j, b k) * u ^ j.1 * v ^ (d - j.1))
        = ∑ j : s, (algebraMap A (FractionRing A) B * algebraMap A (FractionRing A) (v ^ d)) *
            (((p.coeff j.1 : degreeZeroField 𝒜) : FractionRing A) * T ^ j.1) := by
          exact Finset.sum_congr rfl fun j _ ↦ (hterm j).symm
      _ = (algebraMap A (FractionRing A) B * algebraMap A (FractionRing A) (v ^ d)) *
            ∑ j : s, ((p.coeff j.1 : degreeZeroField 𝒜) : FractionRing A) * T ^ j.1 := by
          rw [← Finset.mul_sum]
      _ = (algebraMap A (FractionRing A) B * algebraMap A (FractionRing A) (v ^ d)) *
            (Polynomial.aeval T p : FractionRing A) := by
          congr 1
          rw [Polynomial.aeval_def, Polynomial.eval₂_eq_sum, Polynomial.sum_def,
            ← Finset.sum_coe_sort p.support]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rfl
      _ = 0 := by
          have hp' : Polynomial.aeval T p = 0 := by
            simpa only [Polynomial.aeval_def] using hp
          rw [hp', mul_zero]
  have hsumA : ∑ j : s, (a j * ∏ k ∈ Finset.univ.erase j, b k) * u ^ j.1 * v ^ (d - j.1) = 0 :=
    IsFractionRing.injective A (FractionRing A) (by simpa using hsum_zero)
  let i₀ : s := ⟨i, Polynomial.mem_support_iff.mpr hpi⟩
  have hcomp_i :
      (a i₀ * ∏ k ∈ Finset.univ.erase i₀, b k) * u ^ i₀.1 * v ^ (d - i₀.1) = 0 := by
    have h0 := congrArg (fun x ↦ (decompose 𝒜 x ((∑ k : s, n k) + d * M + i₀.1) : A)) hsumA
    have hrhs0 : (decompose 𝒜 0 ((∑ k : s, n k) + d * M + i₀.1) : A) = 0 := by simp
    rw [decompose_sum, DFinsupp.finsetSum_apply, Submodule.coe_sum, hrhs0] at h0
    have hsingle : ∑ j : s, (decompose 𝒜
          ((a j * ∏ k ∈ Finset.univ.erase j, b k) * u ^ j.1 * v ^ (d - j.1))
          ((∑ k : s, n k) + d * M + i₀.1) : A) =
        (decompose 𝒜
          ((a i₀ * ∏ k ∈ Finset.univ.erase i₀, b k) * u ^ i₀.1 * v ^ (d - i₀.1))
          ((∑ k : s, n k) + d * M + i₀.1) : A) := by
      refine Finset.sum_eq_single i₀ (fun j _ hji ↦ ?_) (fun h ↦ absurd (Finset.mem_univ i₀) h)
      refine decompose_of_mem_ne 𝒜 (hterm_mem j) ?_
      intro heq
      apply hji
      exact Subtype.ext (by omega)
    rw [hsingle, decompose_of_mem_same 𝒜 (hterm_mem i₀)] at h0
    exact h0
  have ha0 : a i₀ = 0 := by
    rcases mul_eq_zero.mp hcomp_i with h1 | hvz
    · rcases mul_eq_zero.mp h1 with h2 | huz
      · rcases mul_eq_zero.mp h2 with haz | hbz
        · exact haz
        · exact absurd hbz (Finset.prod_ne_zero_iff.mpr fun k _ ↦ hb0 k)
      · exact absurd huz (pow_ne_zero i₀.1 hu0)
    · exact absurd hvz (pow_ne_zero (d - i₀.1) hv0)
  have hpc0 : p.coeff i = 0 := by
    apply Subtype.ext
    have hsub := hceq i₀
    rw [ha0, map_zero, zero_div] at hsub
    exact hsub
  exact hpi hpc0

/-- Adjunction of `T = u / v` over `degreeZeroField 𝒜` generates all of `FractionRing A`. -/
theorem adjoin_gradeOneRatio_eq_top {M : ℕ} {u v : A} (hu : u ∈ 𝒜 (M + 1)) (hu0 : u ≠ 0)
    (hv : v ∈ 𝒜 M) (hv0 : v ≠ 0) :
    IntermediateField.adjoin (degreeZeroField 𝒜)
      {algebraMap A (FractionRing A) u / algebraMap A (FractionRing A) v} = ⊤ := by
  classical
  let T : FractionRing A := algebraMap A (FractionRing A) u / algebraMap A (FractionRing A) v
  let L := IntermediateField.adjoin (degreeZeroField 𝒜) {T}
  have hT0 : T ≠ 0 := gradeOneRatio_ne_zero hu0 hv0
  have hT : T ∈ L := IntermediateField.subset_adjoin _ _ (Set.mem_singleton T)
  have hA_mem : ∀ x : A, algebraMap A (FractionRing A) x ∈ L := by
    intro x
    rw [← sum_support_decompose 𝒜 x, map_sum]
    refine sum_mem fun d _ ↦ ?_
    have hcoeff : algebraMap A (FractionRing A) (decompose 𝒜 x d : A) / T ^ d ∈
        degreeZeroField 𝒜 :=
      (mem_grade_iff_div_gradeOne_mem 𝒜 hu hu0 hv hv0 d _).mp (decompose 𝒜 x d).2
    have hmul : algebraMap A (FractionRing A) (decompose 𝒜 x d : A) =
        (algebraMap A (FractionRing A) (decompose 𝒜 x d : A) / T ^ d) * T ^ d := by
      field_simp [hT0]
    rw [hmul]
    exact mul_mem (L.algebraMap_mem ⟨_, hcoeff⟩) (pow_mem hT d)
  rw [eq_top_iff]
  intro z _
  obtain ⟨⟨a, b⟩, rfl⟩ := IsLocalization.mk'_surjective A⁰ z
  change IsLocalization.mk' (FractionRing A) a b ∈ L
  rw [IsFractionRing.mk'_eq_div]
  exact div_mem (hA_mem a) (hA_mem b)

private lemma graded_proj_div_mem_adjoin {M : ℕ} {u v : A} (hu : u ∈ 𝒜 (M + 1)) (hu0 : u ≠ 0)
    (hv : v ∈ 𝒜 M) (hv0 : v ≠ 0) (s : Finset A) (hzero : 𝒜 0 = Submodule.span k {(1 : A)})
    (hgen : Algebra.adjoin (𝒜 0) (s : Set A) = ⊤) (R₀ : Subalgebra k (degreeZeroField 𝒜))
    (hs_mem : ∀ x ∈ s, ∃ d : ℕ, ∃ hx : x ∈ 𝒜 d,
      (⟨algebraMap A (FractionRing A) x /
          (algebraMap A (FractionRing A) u / algebraMap A (FractionRing A) v) ^ d,
        (mem_grade_iff_div_gradeOne_mem 𝒜 hu hu0 hv hv0 d _).mp hx⟩ :
          degreeZeroField 𝒜) ∈ R₀)
    (a : A) (n : ℕ) :
    (⟨algebraMap A (FractionRing A) (decompose 𝒜 a n : A) /
        (algebraMap A (FractionRing A) u / algebraMap A (FractionRing A) v) ^ n,
      (mem_grade_iff_div_gradeOne_mem 𝒜 hu hu0 hv hv0 n _).mp
        (decompose 𝒜 a n).2⟩ : degreeZeroField 𝒜) ∈ R₀ := by
  classical
  let T : FractionRing A := algebraMap A (FractionRing A) u / algebraMap A (FractionRing A) v
  have hadjoin_k : Algebra.adjoin k (s : Set A) = ⊤ := by
    rw [eq_top_iff]
    intro b _
    have hb : b ∈ Algebra.adjoin (𝒜 0) (s : Set A) := hgen ▸ trivial
    refine Algebra.adjoin_induction ?_ ?_ (fun _ _ _ _ h1 h2 ↦ add_mem h1 h2)
      (fun _ _ _ _ h1 h2 ↦ mul_mem h1 h2) hb
    · exact fun y hy ↦ Algebra.subset_adjoin hy
    · intro ⟨c, hc⟩
      rw [hzero, Submodule.mem_span_singleton] at hc
      obtain ⟨r, rfl⟩ := hc
      change r • (1 : A) ∈ Algebra.adjoin k (s : Set A)
      rw [← Algebra.algebraMap_eq_smul_one]
      exact Subalgebra.algebraMap_mem _ r
  have ha_mem : a ∈ Algebra.adjoin k (s : Set A) := hadjoin_k ▸ trivial
  revert n
  refine Algebra.adjoin_induction
    (p := fun z _ ↦ ∀ n : ℕ,
      (⟨algebraMap A (FractionRing A) (decompose 𝒜 z n : A) / T ^ n,
        (mem_grade_iff_div_gradeOne_mem 𝒜 hu hu0 hv hv0 n _).mp
          (decompose 𝒜 z n).2⟩ : degreeZeroField 𝒜) ∈ R₀)
    ?_ ?_ ?_ ?_ ha_mem
  · intro x hx n
    obtain ⟨d, hxd, hxm⟩ := hs_mem x hx
    by_cases hn : n = d
    · subst hn
      have heq :
          (⟨algebraMap A (FractionRing A) (decompose 𝒜 x n : A) / T ^ n,
            (mem_grade_iff_div_gradeOne_mem 𝒜 hu hu0 hv hv0 n _).mp
              (decompose 𝒜 x n).2⟩ : degreeZeroField 𝒜) =
          ⟨algebraMap A (FractionRing A) x / T ^ n,
            (mem_grade_iff_div_gradeOne_mem 𝒜 hu hu0 hv hv0 n _).mp hxd⟩ := by
        apply Subtype.ext
        dsimp only
        rw [decompose_of_mem_same 𝒜 hxd]
      rw [heq]
      exact hxm
    · have h0 : (decompose 𝒜 x n : A) = 0 :=
        decompose_of_mem_ne 𝒜 hxd (Ne.symm hn)
      have heq :
          (⟨algebraMap A (FractionRing A) (decompose 𝒜 x n : A) / T ^ n,
            (mem_grade_iff_div_gradeOne_mem 𝒜 hu hu0 hv hv0 n _).mp
              (decompose 𝒜 x n).2⟩ : degreeZeroField 𝒜) = 0 := by
        apply Subtype.ext
        dsimp only
        rw [h0, map_zero, zero_div]
        rfl
      rw [heq]
      exact R₀.zero_mem
  · intro r n
    by_cases hn : n = 0
    · subst hn
      have heq :
          (⟨algebraMap A (FractionRing A) (decompose 𝒜 (algebraMap k A r) 0 : A) / T ^ 0,
            (mem_grade_iff_div_gradeOne_mem 𝒜 hu hu0 hv hv0 0 _).mp
              (decompose 𝒜 (algebraMap k A r) 0).2⟩ : degreeZeroField 𝒜) =
          algebraMap k (degreeZeroField 𝒜) r := by
        apply Subtype.ext
        dsimp only
        rw [decompose_of_mem_same 𝒜 (SetLike.algebraMap_mem_graded 𝒜 r), pow_zero, div_one,
          ← IsScalarTower.algebraMap_apply k A (FractionRing A)]
        rfl
      rw [heq]
      exact R₀.algebraMap_mem r
    · have h0 : (decompose 𝒜 (algebraMap k A r) n : A) = 0 :=
        decompose_of_mem_ne 𝒜 (SetLike.algebraMap_mem_graded 𝒜 r) (Ne.symm hn)
      have heq :
          (⟨algebraMap A (FractionRing A) (decompose 𝒜 (algebraMap k A r) n : A) / T ^ n,
            (mem_grade_iff_div_gradeOne_mem 𝒜 hu hu0 hv hv0 n _).mp
              (decompose 𝒜 (algebraMap k A r) n).2⟩ : degreeZeroField 𝒜) = 0 := by
        apply Subtype.ext
        dsimp only
        rw [h0, map_zero, zero_div]
        rfl
      rw [heq]
      exact R₀.zero_mem
  · intro x y _ _ ihx ihy n
    have heq :
        (⟨algebraMap A (FractionRing A) (decompose 𝒜 (x + y) n : A) / T ^ n,
          (mem_grade_iff_div_gradeOne_mem 𝒜 hu hu0 hv hv0 n _).mp
            (decompose 𝒜 (x + y) n).2⟩ : degreeZeroField 𝒜) =
        ⟨algebraMap A (FractionRing A) (decompose 𝒜 x n : A) / T ^ n,
          (mem_grade_iff_div_gradeOne_mem 𝒜 hu hu0 hv hv0 n _).mp (decompose 𝒜 x n).2⟩ +
        ⟨algebraMap A (FractionRing A) (decompose 𝒜 y n : A) / T ^ n,
          (mem_grade_iff_div_gradeOne_mem 𝒜 hu hu0 hv hv0 n _).mp (decompose 𝒜 y n).2⟩ := by
      apply Subtype.ext
      change algebraMap A (FractionRing A) (decompose 𝒜 (x + y) n : A) / T ^ n =
        algebraMap A (FractionRing A) (decompose 𝒜 x n : A) / T ^ n +
        algebraMap A (FractionRing A) (decompose 𝒜 y n : A) / T ^ n
      rw [decompose_add, DirectSum.add_apply, AddSubmonoid.coe_add, map_add, add_div]
    rw [heq]
    exact R₀.add_mem (ihx n) (ihy n)
  · intro x y _ _ ihx ihy n
    have hmul : (decompose 𝒜 (x * y) n : A) =
        ∑ i ∈ (decompose 𝒜 x).support, ∑ j ∈ (decompose 𝒜 y).support,
          if i + j = n then (decompose 𝒜 x i : A) * (decompose 𝒜 y j : A) else 0 := by
      have hprod : x * y = ∑ i ∈ (decompose 𝒜 x).support, ∑ j ∈ (decompose 𝒜 y).support,
          (decompose 𝒜 x i : A) * (decompose 𝒜 y j : A) := by
        conv_lhs => rw [← sum_support_decompose 𝒜 x, ← sum_support_decompose 𝒜 y]
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun i _ ↦ Finset.mul_sum _ _ _
      have hdec := congrArg (fun z ↦ (decompose 𝒜 z n : A)) hprod
      rw [decompose_sum, DFinsupp.finsetSum_apply, Submodule.coe_sum] at hdec
      rw [hdec]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [decompose_sum, DFinsupp.finsetSum_apply, Submodule.coe_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      by_cases hij : i + j = n
      · rw [ite_eq_left hij, ← hij,
          decompose_of_mem_same 𝒜
            (SetLike.mul_mem_graded (decompose 𝒜 x i).2 (decompose 𝒜 y j).2)]
      · rw [ite_eq_right hij,
          decompose_of_mem_ne 𝒜
            (SetLike.mul_mem_graded (decompose 𝒜 x i).2 (decompose 𝒜 y j).2) hij]
    have heq :
        (⟨algebraMap A (FractionRing A) (decompose 𝒜 (x * y) n : A) / T ^ n,
          (mem_grade_iff_div_gradeOne_mem 𝒜 hu hu0 hv hv0 n _).mp
            (decompose 𝒜 (x * y) n).2⟩ : degreeZeroField 𝒜) =
        ∑ i ∈ (decompose 𝒜 x).support, ∑ j ∈ (decompose 𝒜 y).support,
          if i + j = n then
            ⟨algebraMap A (FractionRing A) (decompose 𝒜 x i : A) / T ^ i,
              (mem_grade_iff_div_gradeOne_mem 𝒜 hu hu0 hv hv0 i _).mp (decompose 𝒜 x i).2⟩ *
            ⟨algebraMap A (FractionRing A) (decompose 𝒜 y j : A) / T ^ j,
              (mem_grade_iff_div_gradeOne_mem 𝒜 hu hu0 hv hv0 j _).mp (decompose 𝒜 y j).2⟩
          else 0 := by
      apply Subtype.ext
      dsimp only
      rw [hmul, map_sum, div_eq_mul_inv, Finset.sum_mul]
      push_cast
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      by_cases hij : i + j = n
      · rw [ite_eq_left hij, ite_eq_left hij, ← div_eq_mul_inv, ← hij, pow_add]
        have hT0 : T ≠ 0 := gradeOneRatio_ne_zero hu0 hv0
        change algebraMap A (FractionRing A) ((decompose 𝒜 x i : A) * (decompose 𝒜 y j : A)) /
            (T ^ i * T ^ j) =
          (algebraMap A (FractionRing A) (decompose 𝒜 x i : A) / T ^ i) *
            (algebraMap A (FractionRing A) (decompose 𝒜 y j : A) / T ^ j)
        rw [map_mul]
        field_simp [hT0]
      · rw [ite_eq_right hij, ite_eq_right hij]
        simp
    rw [heq]
    refine R₀.sum_mem fun i _ ↦ R₀.sum_mem fun j _ ↦ ?_
    by_cases hij : i + j = n
    · rw [ite_eq_left hij]
      exact R₀.mul_mem (ihx i) (ihy j)
    · rw [ite_eq_right hij]
      exact R₀.zero_mem

/-- The degree-zero field `degreeZeroField 𝒜` of a Noetherian finite-type `ℕ`-graded domain
of Krull dimension `2` over `k` with `𝒜 0 = span k {1}` and effective grading is an algebraic
function field of one variable over `k`. -/
theorem isFunctionField_degreeZeroField [Algebra.FiniteType k A] (hdim : ringKrullDim A = 2)
    (hzero : 𝒜 0 = Submodule.span k {(1 : A)})
    (heff : ∀ d : ℕ, 1 < d → ∃ ℓ : ℕ, 0 < ℓ ∧ 𝒜 ℓ ≠ ⊥ ∧ ¬ d ∣ ℓ) :
    TauCeti.IsFunctionField k (degreeZeroField 𝒜) := by
  classical
  obtain ⟨M, u, v, hu, hu0, hv, hv0⟩ := exists_unit_grade_one 𝒜 heff
  let T : FractionRing A := algebraMap A (FractionRing A) u / algebraMap A (FractionRing A) v
  let K₀ := degreeZeroField 𝒜
  have hT_trans : Transcendental K₀ T := transcendental_gradeOneRatio 𝒜 hu hu0 hv hv0
  have hT_top : IntermediateField.adjoin K₀ {T} = ⊤ := adjoin_gradeOneRatio_eq_top 𝒜 hu hu0 hv hv0
  let : Algebra.FiniteType (𝒜 0) A := TauCeti.GradedAlgebra.finiteType_gradeZero_left 𝒜
  obtain ⟨s, hs_gen, hs_deg⟩ :=
    TauCeti.GradedAlgebra.exists_finset_adjoin_eq_top_and_mem_grade_ne_zero 𝒜
  let genFin : Finset K₀ :=
    {⟨algebraMap A (FractionRing A) u / T ^ (M + 1),
        (mem_grade_iff_div_gradeOne_mem 𝒜 hu hu0 hv hv0 (M + 1) _).mp hu⟩,
      ⟨algebraMap A (FractionRing A) v / T ^ M,
        (mem_grade_iff_div_gradeOne_mem 𝒜 hu hu0 hv hv0 M _).mp hv⟩} ∪
    s.attach.image fun x ↦
      ⟨algebraMap A (FractionRing A) x.1 / T ^ (hs_deg x.1 x.2).choose,
        (mem_grade_iff_div_gradeOne_mem 𝒜 hu hu0 hv hv0 _ _).mp
          (hs_deg x.1 x.2).choose_spec.2⟩
  let R₀ : Subalgebra k K₀ := Algebra.adjoin k (genFin : Set K₀)
  have hR₀_ft : Algebra.FiniteType k R₀ := Algebra.FiniteType.adjoin_of_finite genFin.finite_toSet
  have hR₀_frac : IsFractionRing R₀ K₀ := by
    refine IsFractionRing.of_field R₀ K₀ fun z ↦ ?_
    obtain ⟨n, a, b, ha, hb, hb0, hz⟩ := (mem_degreeZeroField_iff 𝒜 z.1).mp z.2
    have hmem_a :
        (⟨algebraMap A (FractionRing A) a / T ^ n,
          (mem_grade_iff_div_gradeOne_mem 𝒜 hu hu0 hv hv0 n _).mp ha⟩ : K₀) ∈ R₀ := by
      have ha_dec := graded_proj_div_mem_adjoin 𝒜 hu hu0 hv hv0 s hzero hs_gen R₀
        (fun x hx ↦ ⟨(hs_deg x hx).choose, (hs_deg x hx).choose_spec.2,
          Algebra.subset_adjoin (Finset.mem_coe.mpr (Finset.mem_union_right _
            (Finset.mem_image.mpr ⟨⟨x, hx⟩, Finset.mem_attach _ _, rfl⟩)))⟩)
        a n
      have hsame : (decompose 𝒜 a n : A) = a := by rw [decompose_of_mem_same 𝒜 ha]
      simpa only [hsame] using ha_dec
    have hmem_b :
        (⟨algebraMap A (FractionRing A) b / T ^ n,
          (mem_grade_iff_div_gradeOne_mem 𝒜 hu hu0 hv hv0 n _).mp hb⟩ : K₀) ∈ R₀ := by
      have hb_dec := graded_proj_div_mem_adjoin 𝒜 hu hu0 hv hv0 s hzero hs_gen R₀
        (fun x hx ↦ ⟨(hs_deg x hx).choose, (hs_deg x hx).choose_spec.2,
          Algebra.subset_adjoin (Finset.mem_coe.mpr (Finset.mem_union_right _
            (Finset.mem_image.mpr ⟨⟨x, hx⟩, Finset.mem_attach _ _, rfl⟩)))⟩)
        b n
      have hsame : (decompose 𝒜 b n : A) = b := by rw [decompose_of_mem_same 𝒜 hb]
      simpa only [hsame] using hb_dec
    have hT0 : T ≠ 0 := gradeOneRatio_ne_zero hu0 hv0
    have hbK : algebraMap A (FractionRing A) b ≠ 0 := algebraMap_frac_ne_zero hb0
    refine ⟨⟨_, hmem_a⟩, ⟨_, hmem_b⟩, ?_⟩
    apply Subtype.ext
    change z.1 = (algebraMap A (FractionRing A) a / T ^ n) /
      (algebraMap A (FractionRing A) b / T ^ n)
    rw [hz]
    field_simp [hbK, hT0]
  let : Algebra.EssFiniteType R₀ K₀ := Algebra.EssFiniteType.of_isLocalization K₀ R₀⁰
  let : Algebra.EssFiniteType k K₀ := Algebra.EssFiniteType.comp k R₀ K₀
  rw [TauCeti.isFunctionField_iff_trdeg_eq_one]
  have htrK_toNat : (Algebra.trdeg k (FractionRing A)).toNat = 2 := by
    have h1 := TauCeti.ringKrullDim_eq_toNat_trdeg_of_isFractionRing k A (FractionRing A)
    rw [hdim] at h1
    exact Nat.cast_injective (by simpa using h1.symm)
  have : Algebra.EssFiniteType A (FractionRing A) :=
    Algebra.EssFiniteType.of_isLocalization (FractionRing A) A⁰
  have : Algebra.EssFiniteType k (FractionRing A) :=
    Algebra.EssFiniteType.comp k A (FractionRing A)
  have htrK_lt : Algebra.trdeg k (FractionRing A) < Cardinal.aleph0 :=
    trdeg_lt_aleph0 k (FractionRing A)
  have htrK_eq : Algebra.trdeg k (FractionRing A) = ((2 : ℕ) : Cardinal) := by
    rw [← Cardinal.cast_toNat_of_lt_aleph0 htrK_lt, htrK_toNat]
  have htr_top : Algebra.trdeg K₀ (FractionRing A) = 1 := by
    have hcongr := (IntermediateField.topEquiv (F := K₀) (E := FractionRing A)).trdeg_eq
    rw [← hT_top] at hcongr
    rw [← hcongr, hT_trans.trdeg_adjoin_eq_one]
  have htower := trdeg_add_eq k K₀ (A := FractionRing A)
  rw [htrK_eq, htr_top] at htower
  have htr0_lt : Algebra.trdeg k K₀ < Cardinal.aleph0 := trdeg_lt_aleph0 k K₀
  obtain ⟨m, hm⟩ := Cardinal.lt_aleph0.mp htr0_lt
  rw [hm] at htower ⊢
  have hm_eq : m + 1 = 2 := by exact_mod_cast htower
  have : m = 1 := by omega
  subst this
  simp

/-- When `A` is integrally closed and `𝒜 0 = span k {1}` with effective grading, `k` is
integrally closed in `degreeZeroField 𝒜` (i.e. `k` is the exact constant field). -/
theorem isIntegrallyClosedIn_degreeZeroField [IsIntegrallyClosed A]
    (hzero : 𝒜 0 = Submodule.span k {(1 : A)})
    (heff : ∀ d : ℕ, 1 < d → ∃ ℓ : ℕ, 0 < ℓ ∧ 𝒜 ℓ ≠ ⊥ ∧ ¬ d ∣ ℓ) :
    IsIntegrallyClosedIn k (degreeZeroField 𝒜) := by
  rw [← TauCeti.algebraicClosure_eq_bot_iff_isIntegrallyClosedIn, eq_bot_iff]
  intro z hz
  obtain ⟨M, u, v, hu, hu0, hv, hv0⟩ := exists_unit_grade_one 𝒜 heff
  have hIntk : IsIntegral k z := (_root_.mem_algebraicClosure_iff.mp hz).isIntegral
  have hIntA : IsIntegral A (z : FractionRing A) :=
    (hIntk.map (degreeZeroField 𝒜).val).tower_top
  obtain ⟨a, ha⟩ := (isIntegrallyClosed_iff (FractionRing A)).mp inferInstance hIntA
  have ha0 : a ∈ 𝒜 0 := by
    rw [mem_grade_iff_div_gradeOne_mem 𝒜 hu hu0 hv hv0 0 a, pow_zero, div_one, ha]
    exact z.2
  rw [hzero, Submodule.mem_span_singleton] at ha0
  obtain ⟨c, rfl⟩ := ha0
  change z ∈ (⊥ : IntermediateField k (degreeZeroField 𝒜))
  rw [IntermediateField.mem_bot]
  refine ⟨c, Subtype.ext ?_⟩
  rw [← Algebra.algebraMap_eq_smul_one, ← IsScalarTower.algebraMap_apply k A (FractionRing A)] at ha
  exact ha

end GradeOneAndTrdeg

section SerreS2Criterion

variable (𝒜 : ℕ → Submodule k A) [GradedAlgebra 𝒜]

/-- **Serre `(S₂)` homogeneous height-1 localization criterion**: for `a : A` and a nonzero
homogeneous element `b ∈ 𝒜 d` (`b ≠ 0`), `a / b ∈ A` if and only if `a / b ∈ A_𝔭` for every
homogeneous height-`1` prime ideal `𝔭` of `A`. -/
theorem mem_range_algebraMap_iff_forall_homHeightOnePrime [IsNoetherianRing A]
    [IsIntegrallyClosed A] {a b : A} {d : ℕ} (hb : b ∈ 𝒜 d) (hb0 : b ≠ 0) :
    algebraMap A (FractionRing A) a / algebraMap A (FractionRing A) b ∈
        Set.range (algebraMap A (FractionRing A)) ↔
      ∀ (𝔭 : Ideal A) (h𝔭 : IsHomHeightOnePrime 𝒜 𝔭),
        let : 𝔭.IsPrime := h𝔭.1
        algebraMap A (FractionRing A) a / algebraMap A (FractionRing A) b ∈
          Set.range (algebraMap (Localization.AtPrime 𝔭) (FractionRing A)) := by
  constructor
  · rintro ⟨r, hr⟩ 𝔭 h𝔭
    let : 𝔭.IsPrime := h𝔭.1
    refine ⟨algebraMap A (Localization.AtPrime 𝔭) r, ?_⟩
    rw [← IsScalarTower.algebraMap_apply A (Localization.AtPrime 𝔭) (FractionRing A), hr]
  · intro hall
    by_contra hnot
    have ha_nmem : a ∉ Ideal.span ({b} : Set A) := by
      intro hmem
      obtain ⟨r, hr⟩ := Ideal.mem_span_singleton'.mp hmem
      apply hnot
      refine ⟨r, ?_⟩
      have hbK : algebraMap A (FractionRing A) b ≠ 0 :=
        mt (FaithfulSMul.algebraMap_eq_zero_iff A (FractionRing A)).mp hb0
      rw [← hr, map_mul, mul_div_cancel_right₀ _ hbK]
    let y : A ⧸ Ideal.span ({b} : Set A) := Ideal.Quotient.mk (Ideal.span ({b} : Set A)) a
    have hy0 : y ≠ 0 := by
      rwa [Ne, Ideal.Quotient.eq_zero_iff_mem]
    obtain ⟨P, hPass, hle⟩ := exists_le_isAssociatedPrime_of_isNoetherianRing A y hy0
    let : P.IsPrime := hPass.isPrime
    have hS2 : Module.SatisfiesSerreS 2 A A :=
      TauCeti.satisfiesSerreS_two_of_forall_isIntegrallyClosed fun p _ ↦
        ⟨IsLocalization.isDomain_localization p.primeCompl_le_nonZeroDivisors,
          isIntegrallyClosed_of_isLocalization (Localization.AtPrime p) p.primeCompl
            p.primeCompl_le_nonZeroDivisors⟩
    have hb_nzd : b ∈ A⁰ := mem_nonZeroDivisors_of_ne_zero hb0
    have hP_ht : P.height = 1 :=
      hS2.height_eq_one_of_isAssociatedPrime_quotient_span_singleton hb_nzd hPass
    have hcolon : ∀ r : A, r * a ∈ Ideal.span ({b} : Set A) → r ∈ P := fun r hr ↦ by
      refine hle ?_
      rw [Submodule.mem_colon_singleton, Submodule.mem_bot]
      change Ideal.Quotient.mk (Ideal.span ({b} : Set A)) (r * a) = 0
      exact Ideal.Quotient.eq_zero_iff_mem.mpr hr
    have hbP : b ∈ P := hcolon b (Ideal.mul_mem_right a _ (Ideal.subset_span rfl))
    let 𝔮 : Ideal A := (P.homogeneousCore 𝒜).toIdeal
    have h𝔮_prime : 𝔮.IsPrime := hPass.isPrime.homogeneousCore
    have h𝔮_hom : 𝔮.IsHomogeneous 𝒜 := (P.homogeneousCore 𝒜).isHomogeneous
    have hb𝔮 : b ∈ 𝔮 := Ideal.mem_homogeneousCore_of_homogeneous_of_mem ⟨d, hb⟩ hbP
    have h𝔮_ne_bot : 𝔮 ≠ ⊥ := fun hbot ↦ hb0 (by simpa [hbot] using hb𝔮)
    have h1_le_𝔮 : 1 ≤ 𝔮.height :=
      Order.one_le_iff_ne_zero.mpr (mt Ideal.height_eq_zero_iff_eq_bot.mp h𝔮_ne_bot)
    have h𝔮_eq_P : 𝔮 = P := by
      refine eq_of_le_of_not_lt (Ideal.toIdeal_homogeneousCore_le 𝒜 P) fun hlt ↦ ?_
      have hlt_ht := Ideal.height_strict_mono_of_isPrime hlt
      rw [hP_ht] at hlt_ht
      have : (1 : ℕ∞) < 1 := h1_le_𝔮.trans_lt hlt_ht
      exact lt_irrefl _ this
    have hP_hom : P.IsHomogeneous 𝒜 := h𝔮_eq_P ▸ h𝔮_hom
    obtain ⟨z, hz⟩ := hall P ⟨hPass.isPrime, hP_hom, hP_ht⟩
    obtain ⟨⟨c, ⟨s, hs⟩⟩, hz_eq⟩ := IsLocalization.mk'_surjective P.primeCompl z
    rw [← hz_eq] at hz
    dsimp only at hz
    have hz' : algebraMap A (FractionRing A) (c * b) =
        algebraMap A (FractionRing A) (s * a) := by
      have hs0 : s ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp (P.primeCompl_le_nonZeroDivisors hs)
      have hsK : algebraMap A (FractionRing A) s ≠ 0 :=
        mt (FaithfulSMul.algebraMap_eq_zero_iff A (FractionRing A)).mp hs0
      have hbK : algebraMap A (FractionRing A) b ≠ 0 :=
        mt (FaithfulSMul.algebraMap_eq_zero_iff A (FractionRing A)).mp hb0
      have heq : algebraMap (Localization.AtPrime P) (FractionRing A)
            (IsLocalization.mk' (Localization.AtPrime P) c ⟨s, hs⟩) =
          algebraMap A (FractionRing A) c / algebraMap A (FractionRing A) s := by
        refine (eq_div_iff hsK).mpr ?_
        rw [IsScalarTower.algebraMap_apply A (Localization.AtPrime P) (FractionRing A), ← map_mul,
          mul_comm, IsLocalization.mk'_spec' (Localization.AtPrime P) c ⟨s, hs⟩,
          ← IsScalarTower.algebraMap_apply A (Localization.AtPrime P) (FractionRing A)]
      rw [heq] at hz
      have hmul : algebraMap A (FractionRing A) c * algebraMap A (FractionRing A) b =
          algebraMap A (FractionRing A) a * algebraMap A (FractionRing A) s :=
        (div_eq_div_iff hsK hbK).mp hz
      rw [map_mul, map_mul, mul_comm (algebraMap A (FractionRing A) s)]
      exact hmul
    have hcb_sa : c * b = s * a := IsFractionRing.injective A (FractionRing A) hz'
    exact hs (hcolon s (hcb_sa ▸ Ideal.mul_mem_left _ c (Ideal.subset_span rfl)))

end SerreS2Criterion

end

end AlgebraicGeometry.GradedSurfaceCurve

