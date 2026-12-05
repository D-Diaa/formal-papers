module

public import PaperLib.NumberTheory.NumericalSemigroup.PseudoFrobeniusDuality
public import PaperLib.RingTheory.Ideal.FractionalIdeal.Canonical
public import PaperLib.RingTheory.LocalRing.AnalyticallyReduced
public import Mathlib.RingTheory.PowerSeries.Expand
public import Mathlib.RingTheory.PowerSeries.NoZeroDivisors
public import Mathlib.RingTheory.RegularLocalRing.Defs
public import TauCeti.RingTheory.Conductor

import PaperLib.RingTheory.Gorenstein.IwanagaGorenstein
import Mathlib.Algebra.Module.SpanRankOperations
import Mathlib.RingTheory.PowerSeries.Ideal
import Mathlib.RingTheory.PowerSeries.Order
import TauCeti.RingTheory.Henselian.Basic
import TauCeti.RingTheory.KrullDimension.Integral

/-!
# Complete Numerical Semigroup Rings, Normalization, Conductor, and Jäger's Canonical Ideal

For a commutative ring `R` and an additive submonoid `H : AddSubmonoid ℕ`, this module constructs
`PowerSeries.semigroupSubalgebra R H ⊆ R⟦X⟧` and its carrier `PowerSeries.SemigroupRing R H`.
Over a field `k` and a numerical semigroup `H` (`H.IsNumericalSemigroup`), it establishes the
complete Noetherian one-dimensional Cohen–Macaulay local domain structure of `SemigroupRing k H`,
identifies its normalization with `k⟦X⟧`, computes the conductor ideal and maximal-ideal embedding
dimension, constructs Jäger's canonical fractional ideal with its `PF(H)` generator formula,
proves its canonicity and Kunz's Gorenstein criterion, and evaluates witnesses on `⟨2, 3⟩` and
`⟨3, 4, 5⟩`.

## Main declarations

- `PowerSeries.semigroupSubalgebra`, `PowerSeries.semigroupSubring`, `PowerSeries.SemigroupRing`,
  `PowerSeries.semigroupRingEquivTop`: `R`-subalgebra `{f : R⟦X⟧ | ∀ n, coeff n f ≠ 0 → n ∈ H}`
  and its carrier, algebra instances, monomial membership, and monotonicity API.
- `PowerSeries.isUnit_semigroupRing_iff`, `PowerSeries.instIsLocalRingSemigroupRing`,
  `PowerSeries.mem_maximalIdeal_semigroupRing_iff`, `PowerSeries.semigroupRingResidueFieldEquiv`:
  local ring structure, maximal ideal, and residue field `≃+* k` for any `H : AddSubmonoid ℕ`.
- `PowerSeries.moduleFinite_powerSeries`, `PowerSeries.isNoetherianRing_semigroupRing`,
  `PowerSeries.isAdicComplete_semigroupRing`, `PowerSeries.henselianLocalRing_semigroupRing`,
  `PowerSeries.isAnalyticallyReduced_semigroupRing`, `PowerSeries.ringKrullDim_semigroupRing`,
  `PowerSeries.isCohenMacaulay_semigroupRing`: finiteness, Noetherianity, completeness,
  Henselianity, analytic reducedness, Krull dimension `1`, and Cohen–Macaulayness.
- `PowerSeries.maximalIdeal_semigroupRing_eq_span_minimalGenerators`,
  `PowerSeries.mem_maximalIdeal_sq_semigroupRing_iff`,
  `PowerSeries.spanFinrank_maximalIdeal_semigroupRing`,
  `PowerSeries.isRegularLocalRing_semigroupRing_iff`: minimal generators of `𝔪`, `𝔪 ^ 2`,
  `spanFinrank 𝔪 = H.minimalGenerators.ncard`, and regularity iff `H = ⊤`.
- `PowerSeries.fractionRingEquiv`, `PowerSeries.powerSeriesToFractionRing`,
  `PowerSeries.integralClosureEquivPowerSeries`, `PowerSeries.mem_conductor_semigroupRing_iff`,
  `PowerSeries.conductor_eq_maximalIdeal_iff`: fraction field, normalization `≃ₐ k⟦X⟧`, and
  conductor characterization.
- `PowerSeries.jagerCanonicalSubmodule`, `PowerSeries.jagerCanonicalSubmodule_eq_span`,
  `PowerSeries.jagerCanonicalFractionalIdeal`,
  `PowerSeries.isCanonical_jagerCanonicalFractionalIdeal`,
  `PowerSeries.isIwanagaGorenstein_semigroupRing_iff`: Jäger's canonical ideal, `PF(H)` generator
  formula, canonicity, Kunz's Gorenstein criterion, and witnesses on `⟨2, 3⟩` and `⟨3, 4, 5⟩`.
-/

public section

noncomputable section

open scoped nonZeroDivisors

namespace PowerSeries

/-! ### 1. Semigroup Subalgebra, Subring, Carrier, and Basic API -/

section Subalgebra

variable (R : Type*) [CommRing R] (H : AddSubmonoid ℕ)

/-- The `R`-subalgebra `R⟦H⟧ ⊆ R⟦X⟧` of formal power series whose nonzero coefficients lie at
exponents in `H : AddSubmonoid ℕ`. -/
def semigroupSubalgebra : Subalgebra R R⟦X⟧ where
  carrier := {f : R⟦X⟧ | ∀ n : ℕ, coeff n f ≠ 0 → n ∈ H}
  mul_mem' {f g} hf hg n hfg := by
    by_contra hn
    refine hfg ((coeff_mul n f g).trans (Finset.sum_eq_zero fun p hp ↦ ?_))
    have hij : p.1 + p.2 = n := Finset.mem_antidiagonal.mp hp
    by_cases hp1 : coeff p.1 f = 0
    · simp [hp1]
    · have hp2 : coeff p.2 g = 0 := by
        by_contra h; exact hn (hij ▸ H.add_mem (hf p.1 hp1) (hg p.2 h))
      simp [hp2]
  one_mem' n hn := (show n = 0 by by_contra h0; exact hn (by simp [coeff_one, h0])) ▸ H.zero_mem
  add_mem' {f g} hf hg n hfg := by
    by_contra hn
    have hf0 : coeff n f = 0 := by by_contra h; exact hn (hf n h)
    have hg0 : coeff n g = 0 := by by_contra h; exact hn (hg n h)
    exact hfg (by simp [hf0, hg0])
  zero_mem' n hn := absurd (map_zero (coeff n)) hn
  algebraMap_mem' r n hn :=
    (show n = 0 by by_contra h0; exact hn (by rw [algebraMap_eq, coeff_C_of_ne_zero h0])) ▸
      H.zero_mem

lemma semigroupSubalgebra_def :
    (semigroupSubalgebra R H : Set R⟦X⟧) =
      {f : R⟦X⟧ | ∀ n : ℕ, coeff n f ≠ 0 → n ∈ H} := by rfl

/-- The subring `R⟦H⟧ ⊆ R⟦X⟧` underlying `PowerSeries.semigroupSubalgebra R H`. -/
def semigroupSubring : Subring R⟦X⟧ := (semigroupSubalgebra R H).toSubring

lemma semigroupSubring_def : semigroupSubring R H = (semigroupSubalgebra R H).toSubring := by rfl

/-- The complete semigroup ring `R⟦H⟧` of formal power series in `R⟦X⟧` supported on `H`. -/
@[ext]
structure SemigroupRing where
  /-- The underlying formal power series in `R⟦X⟧`. -/
  val : R⟦X⟧
  /-- Support condition: every nonzero coefficient of `val` has exponent in `H`. -/
  property : val ∈ semigroupSubalgebra R H

variable {R H}

@[simp, grind =]
lemma mem_semigroupSubalgebra_iff {f : R⟦X⟧} :
    f ∈ semigroupSubalgebra R H ↔ ∀ n : ℕ, coeff n f ≠ 0 → n ∈ H := by rfl

@[simp, grind =]
lemma mem_semigroupSubring_iff {f : R⟦X⟧} :
    f ∈ semigroupSubring R H ↔ ∀ n : ℕ, coeff n f ≠ 0 → n ∈ H := by rfl

/-- Commutative ring structure on `SemigroupRing R H` inherited from `R⟦X⟧`. -/
instance instCommRingSemigroupRing : CommRing (SemigroupRing R H) :=
  let S := semigroupSubalgebra R H
  let _ : Zero (SemigroupRing R H) := ⟨⟨0, S.zero_mem⟩⟩
  let _ : One (SemigroupRing R H) := ⟨⟨1, S.one_mem⟩⟩
  let _ : Add (SemigroupRing R H) := ⟨fun a b ↦ ⟨a.1 + b.1, S.add_mem a.2 b.2⟩⟩
  let _ : Neg (SemigroupRing R H) := ⟨fun a ↦ ⟨-a.1, S.neg_mem a.2⟩⟩
  let _ : Sub (SemigroupRing R H) := ⟨fun a b ↦ ⟨a.1 - b.1, S.sub_mem a.2 b.2⟩⟩
  let _ : Mul (SemigroupRing R H) := ⟨fun a b ↦ ⟨a.1 * b.1, S.mul_mem a.2 b.2⟩⟩
  let _ : Pow (SemigroupRing R H) ℕ := ⟨fun a n ↦ ⟨a.1 ^ n, S.pow_mem a.2 n⟩⟩
  let _ : SMul ℕ (SemigroupRing R H) := ⟨fun n a ↦ ⟨n • a.1, S.nsmul_mem a.2 n⟩⟩
  let _ : SMul ℤ (SemigroupRing R H) := ⟨fun n a ↦ ⟨n • a.1, S.zsmul_mem a.2 n⟩⟩
  let _ : NatCast (SemigroupRing R H) := ⟨fun n ↦ ⟨n, S.natCast_mem n⟩⟩
  let _ : IntCast (SemigroupRing R H) := ⟨fun n ↦ ⟨n, S.intCast_mem n⟩⟩
  Function.Injective.commRing SemigroupRing.val (fun _ _ ↦ SemigroupRing.ext)
    rfl rfl (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl)

@[simp] lemma SemigroupRing.val_zero : (0 : SemigroupRing R H).val = 0 := by rfl

@[simp] lemma SemigroupRing.val_one : (1 : SemigroupRing R H).val = 1 := by rfl

@[simp] lemma SemigroupRing.val_add (a b : SemigroupRing R H) :
    (a + b).val = a.val + b.val := by rfl

@[simp] lemma SemigroupRing.val_neg (a : SemigroupRing R H) : (-a).val = -a.val := by rfl

@[simp] lemma SemigroupRing.val_sub (a b : SemigroupRing R H) :
    (a - b).val = a.val - b.val := by rfl

@[simp] lemma SemigroupRing.val_mul (a b : SemigroupRing R H) :
    (a * b).val = a.val * b.val := by rfl

@[simp] lemma SemigroupRing.val_pow (a : SemigroupRing R H) (n : ℕ) :
    (a ^ n).val = a.val ^ n := by rfl

/-- `R`-algebra structure on `SemigroupRing R H`. -/
instance instAlgebraSemigroupRing : Algebra R (SemigroupRing R H) where
  smul r a := ⟨r • a.1, (semigroupSubalgebra R H).smul_mem a.2 r⟩
  algebraMap :=
    { toFun := fun r ↦ ⟨algebraMap R R⟦X⟧ r, (semigroupSubalgebra R H).algebraMap_mem r⟩
      map_one' := SemigroupRing.ext (map_one _)
      map_mul' := fun x y ↦ SemigroupRing.ext (map_mul _ x y)
      map_zero' := SemigroupRing.ext (map_zero _)
      map_add' := fun x y ↦ SemigroupRing.ext (map_add _ x y) }
  commutes' r a := SemigroupRing.ext (Algebra.commutes r a.1)
  smul_def' r a := SemigroupRing.ext (Algebra.smul_def r a.1)

@[simp] lemma SemigroupRing.val_smul (r : R) (a : SemigroupRing R H) :
    (r • a).val = r • a.val := by rfl

@[simp] lemma SemigroupRing.val_algebraMap (r : R) :
    (algebraMap R (SemigroupRing R H) r).val = C r := by rfl

/-- Canonical `SemigroupRing R H`-algebra structure on `R⟦X⟧` via `SemigroupRing.val`. -/
instance instAlgebraSemigroupRingPowerSeries : Algebra (SemigroupRing R H) R⟦X⟧ :=
  RingHom.toAlgebra
    { toFun := SemigroupRing.val
      map_one' := rfl
      map_mul' := fun _ _ ↦ rfl
      map_zero' := rfl
      map_add' := fun _ _ ↦ rfl }

@[simp] lemma SemigroupRing.algebraMap_powerSeries_apply (a : SemigroupRing R H) :
    algebraMap (SemigroupRing R H) R⟦X⟧ a = a.val := by rfl

@[simp] lemma SemigroupRing.smul_powerSeries (a : SemigroupRing R H) (f : R⟦X⟧) :
    a • f = a.val * f := by rfl

@[simp] lemma SemigroupRing.val_sum {ι : Type*} (s : Finset ι) (f : ι → SemigroupRing R H) :
    (∑ i ∈ s, f i).val = ∑ i ∈ s, (f i).val :=
  map_sum (algebraMap (SemigroupRing R H) R⟦X⟧) f s

/-- Scalar-tower compatibility for `R → SemigroupRing R H → R⟦X⟧`. -/
instance instIsScalarTowerSemigroupRing : IsScalarTower R (SemigroupRing R H) R⟦X⟧ :=
  IsScalarTower.of_algebraMap_eq fun _ ↦ rfl

/-- Faithful action of `SemigroupRing R H` on `R⟦X⟧`. -/
instance instFaithfulSMulSemigroupRing : FaithfulSMul (SemigroupRing R H) R⟦X⟧ :=
  (faithfulSMul_iff_algebraMap_injective _ _).mpr fun _ _ ↦ SemigroupRing.ext

/-- Over a nontrivial ring `R`, `SemigroupRing R H` is nontrivial. -/
instance instNontrivialSemigroupRing [Nontrivial R] : Nontrivial (SemigroupRing R H) :=
  ⟨⟨0, 1, fun h ↦ zero_ne_one (congrArg SemigroupRing.val h)⟩⟩

/-- Over an integral domain `R`, `SemigroupRing R H` is an integral domain. -/
instance instIsDomainSemigroupRing [IsDomain R] : IsDomain (SemigroupRing R H) :=
  Function.Injective.isDomain (algebraMap (SemigroupRing R H) R⟦X⟧) fun _ _ ↦ SemigroupRing.ext

/-- Constant power series belong to `semigroupSubalgebra R H` for every `H`. -/
theorem C_mem_semigroupSubalgebra (r : R) : (C r : R⟦X⟧) ∈ semigroupSubalgebra R H :=
  (semigroupSubalgebra R H).algebraMap_mem r

/-- For `n ∈ H`, the monomial power `X ^ n` belongs to `semigroupSubalgebra R H`. -/
theorem X_pow_mem_semigroupSubalgebra {n : ℕ} (hn : n ∈ H) :
    (X ^ n : R⟦X⟧) ∈ semigroupSubalgebra R H := fun m hm ↦
  (show m = n by by_contra hne; exact hm (by simp [coeff_X_pow, hne])) ▸ hn

/-- Over a nontrivial commutative ring `R`, `X ^ n ∈ semigroupSubalgebra R H` iff `n ∈ H`. -/
@[grind =]
theorem X_pow_mem_semigroupSubalgebra_iff [Nontrivial R] {n : ℕ} :
    (X ^ n : R⟦X⟧) ∈ semigroupSubalgebra R H ↔ n ∈ H :=
  ⟨fun h ↦ h n (by simp [coeff_X_pow]), X_pow_mem_semigroupSubalgebra⟩

/-- Over a nontrivial commutative ring `R`, `X ∈ semigroupSubalgebra R H` iff `1 ∈ H`. -/
@[grind =]
theorem X_mem_semigroupSubalgebra_iff [Nontrivial R] :
    (X : R⟦X⟧) ∈ semigroupSubalgebra R H ↔ 1 ∈ H := by
  simpa using X_pow_mem_semigroupSubalgebra_iff (R := R) (H := H) (n := 1)

/-- Any monomial `monomial n r` with `n ∈ H` belongs to `semigroupSubalgebra R H`. -/
theorem monomial_mem_semigroupSubalgebra {n : ℕ} (r : R) (hn : n ∈ H) :
    monomial n r ∈ semigroupSubalgebra R H := fun m hm ↦
  (show m = n by by_contra hne; exact hm (by simp [coeff_monomial, hne])) ▸ hn

/-- For `p ∈ H` with `p ≠ 0`, `expand p hp f` belongs to `semigroupSubalgebra R H` for all `f`. -/
theorem expand_mem_semigroupSubalgebra {p : ℕ} (hp : p ≠ 0) (hpH : p ∈ H) (f : R⟦X⟧) :
    expand p hp f ∈ semigroupSubalgebra R H := fun n hn ↦ by
  obtain ⟨q, rfl⟩ : p ∣ n := by by_contra hnd; exact hn (coeff_expand_of_not_dvd p hp f hnd)
  simpa [mul_comm, smul_eq_mul] using nsmul_mem hpH q

variable (R) in
/-- For `H = ⊤`, `semigroupSubalgebra R ⊤` is the entire power series algebra `⊤`. -/
@[simp]
theorem semigroupSubalgebra_top : semigroupSubalgebra R ⊤ = ⊤ :=
  eq_top_iff.mpr fun _ _ _ _ ↦ trivial

/-- Monotonicity of `semigroupSubalgebra R` in the submonoid `H`. -/
theorem semigroupSubalgebra_mono {H₁ H₂ : AddSubmonoid ℕ} (h : H₁ ≤ H₂) :
    semigroupSubalgebra R H₁ ≤ semigroupSubalgebra R H₂ := fun _ hf n hn ↦ h (hf n hn)

variable (R) in
/-- Over a nontrivial commutative ring `R`, `H ↦ semigroupSubalgebra R H` is injective. -/
theorem semigroupSubalgebra_injective [Nontrivial R] :
    Function.Injective (semigroupSubalgebra R) := fun _ _ hEq ↦ by
  ext n; rw [← X_pow_mem_semigroupSubalgebra_iff (R := R), hEq, X_pow_mem_semigroupSubalgebra_iff]

/-- Over a nontrivial commutative ring `R`, `semigroupSubalgebra R H = ⊤` iff `H = ⊤`. -/
@[simp]
theorem semigroupSubalgebra_eq_top_iff [Nontrivial R] : semigroupSubalgebra R H = ⊤ ↔ H = ⊤ :=
  ⟨fun h ↦ semigroupSubalgebra_injective R (h.trans (semigroupSubalgebra_top R).symm),
    fun h ↦ h ▸ semigroupSubalgebra_top R⟩

variable (R) in
/-- Canonical `R`-algebra equivalence `SemigroupRing R ⊤ ≃ₐ[R] R⟦X⟧`. -/
def semigroupRingEquivTop : SemigroupRing R ⊤ ≃ₐ[R] R⟦X⟧ where
  toFun f := f.val
  invFun f := ⟨f, fun _ _ ↦ trivial⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl

@[simp] lemma coe_semigroupRingEquivTop (f : SemigroupRing R ⊤) :
    semigroupRingEquivTop R f = f.val := by rfl

@[simp] lemma coe_semigroupRingEquivTop_symm (f : R⟦X⟧) :
    ((semigroupRingEquivTop R).symm f).val = f := by rfl

end Subalgebra

/-! ### 2. Local Ring Structure, Maximal Ideal, and Residue Field -/

section LocalRing

variable {k : Type*} [Field k] {H : AddSubmonoid ℕ}

/-- Over a field `k`, `f : SemigroupRing k H` is a unit iff `constantCoeff f.val ≠ 0`. -/
@[simp, grind =]
theorem isUnit_semigroupRing_iff {f : SemigroupRing k H} :
    IsUnit f ↔ constantCoeff f.val ≠ 0 := by
  refine ⟨fun ⟨u, hu⟩ ↦ ?_, fun hc ↦ ?_⟩
  · have hmul : constantCoeff (u.1.val * u.2.val) = 1 := by
      rw [← SemigroupRing.val_mul, u.val_inv, SemigroupRing.val_one, map_one]
    rw [map_mul, hu] at hmul; exact left_ne_zero_of_mul_eq_one hmul
  · obtain ⟨u, hu⟩ := isUnit_iff_constantCoeff.mpr (isUnit_iff_ne_zero.mpr hc)
    have hgH : (↑u⁻¹ : k⟦X⟧) ∈ semigroupSubalgebra k H := by
      rw [mem_semigroupSubalgebra_iff]
      suffices ∀ n : ℕ, n ∉ H → coeff n (↑u⁻¹ : k⟦X⟧) = 0 from
        fun n hn ↦ by_contra fun hnH ↦ hn (this n hnH)
      intro n
      induction n using Nat.strong_induction_on with
      | _ n ih =>
        intro hnH
        have hn0 : n ≠ 0 := fun h0 ↦ hnH (h0 ▸ H.zero_mem)
        have hprod : coeff n (f.val * (↑u⁻¹ : k⟦X⟧)) = 0 := by
          rw [← hu, Units.mul_inv, coeff_one, ite_eq_right hn0]
        have hmem0 : ((0 : ℕ), n) ∈ Finset.antidiagonal n := by simp
        rw [coeff_mul, ← Finset.add_sum_erase _ _ hmem0] at hprod
        have hsum0 : ∑ p ∈ (Finset.antidiagonal n).erase (0, n),
            coeff p.1 f.val * coeff p.2 (↑u⁻¹ : k⟦X⟧) = 0 :=
          Finset.sum_eq_zero fun p hp ↦ by
            obtain ⟨hpne, hpanti⟩ := Finset.mem_erase.mp hp
            have hij : p.1 + p.2 = n := Finset.mem_antidiagonal.mp hpanti
            have hp1_ne : p.1 ≠ 0 := fun h10 ↦ hpne (Prod.ext h10 (by omega))
            by_cases hp2H : p.2 ∈ H
            · have hcf0 : coeff p.1 f.val = 0 := by
                by_contra hcf; exact hnH (hij ▸ H.add_mem (f.2 p.1 hcf) hp2H)
              simp [hcf0]
            · rw [ih p.2 (by omega) hp2H, mul_zero]
        rw [hsum0, add_zero, coeff_zero_eq_constantCoeff] at hprod
        exact (mul_eq_zero.mp hprod).resolve_left hc
    exact ⟨⟨f, ⟨↑u⁻¹, hgH⟩,
      SemigroupRing.ext (by change f.val * ↑u⁻¹ = 1; rw [← hu, Units.mul_inv]),
      SemigroupRing.ext (by change ↑u⁻¹ * f.val = 1; rw [← hu, Units.inv_mul])⟩, rfl⟩

variable (k H) in
/-- Over any field `k` and additive submonoid `H : AddSubmonoid ℕ`, `SemigroupRing k H` is local. -/
instance instIsLocalRingSemigroupRing : IsLocalRing (SemigroupRing k H) :=
  IsLocalRing.of_nonunits_add fun a b ha hb hab ↦ by
    rw [mem_nonunits_iff, isUnit_semigroupRing_iff, Classical.not_not] at ha hb
    exact isUnit_semigroupRing_iff.mp hab (by rw [SemigroupRing.val_add, map_add, ha, hb, add_zero])

/-- Membership in the maximal ideal of `SemigroupRing k H` is vanishing of `constantCoeff`. -/
@[grind =]
theorem mem_maximalIdeal_semigroupRing_iff {f : SemigroupRing k H} :
    f ∈ IsLocalRing.maximalIdeal (SemigroupRing k H) ↔ constantCoeff f.val = 0 := by
  rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, isUnit_semigroupRing_iff, Classical.not_not]

variable (k H)

private def semigroupRingConstantCoeff : SemigroupRing k H →+* k :=
  constantCoeff.comp (algebraMap (SemigroupRing k H) k⟦X⟧)

private lemma semigroupRingConstantCoeff_surjective :
    Function.Surjective (semigroupRingConstantCoeff k H) := fun c ↦
  ⟨algebraMap k (SemigroupRing k H) c, by simp [semigroupRingConstantCoeff]⟩

private lemma ker_semigroupRingConstantCoeff :
    RingHom.ker (semigroupRingConstantCoeff k H) =
      IsLocalRing.maximalIdeal (SemigroupRing k H) := by
  ext f; rw [RingHom.mem_ker, mem_maximalIdeal_semigroupRing_iff]; rfl

/-- Canonical isomorphism from the residue field of `SemigroupRing k H` to `k`. -/
def semigroupRingResidueFieldEquiv :
    IsLocalRing.ResidueField (SemigroupRing k H) ≃+* k :=
  (Ideal.quotEquivOfEq (ker_semigroupRingConstantCoeff k H).symm).trans
    (RingHom.quotientKerEquivOfSurjective (semigroupRingConstantCoeff_surjective k H))

variable {k H}

@[simp] theorem semigroupRingResidueFieldEquiv_residue (f : SemigroupRing k H) :
    semigroupRingResidueFieldEquiv k H (IsLocalRing.residue (SemigroupRing k H) f) =
      constantCoeff f.val := by rfl

@[simp] theorem semigroupRingResidueFieldEquiv_symm (c : k) :
    (semigroupRingResidueFieldEquiv k H).symm c =
      IsLocalRing.residue (SemigroupRing k H) (algebraMap k (SemigroupRing k H) c) := by
  apply (semigroupRingResidueFieldEquiv k H).injective
  rw [RingEquiv.apply_symm_apply, semigroupRingResidueFieldEquiv_residue]; simp

end LocalRing

/-! ### 3. Finiteness, Noetherianity, Completeness, Dimension One, and Cohen–Macaulayness -/

section FinitenessAndCompleteness

private lemma eq_sum_range_add_X_pow_mul {R : Type*} [CommRing R] (c : ℕ) (f : R⟦X⟧) :
    f = (∑ n ∈ Finset.range c, C (coeff n f) * X ^ n) + X ^ c * mk fun j ↦ coeff (c + j) f := by
  ext m
  rw [map_add, map_sum, coeff_X_pow_mul']
  split_ifs with hcm
  · rw [Finset.sum_eq_zero (fun n hn ↦ by
        rw [coeff_C_mul_X_pow, ite_eq_right (by have := Finset.mem_range.mp hn; omega)]),
      zero_add, coeff_mk, Nat.add_sub_of_le hcm]
  · rw [add_zero, Finset.sum_eq_single m]
    · rw [coeff_C_mul_X_pow, ite_eq_left rfl]
    · intro n _ hnm; rw [coeff_C_mul_X_pow, ite_eq_right hnm.symm]
    · exact fun hmr ↦ absurd (Finset.mem_range.mpr (by omega)) hmr

private lemma powerSeries_eq_sum_mod_expand {R : Type*} [CommRing R] {p : ℕ} (hp : p ≠ 0)
    (f : R⟦X⟧) :
    f = ∑ r ∈ Finset.range p, expand p hp (mk fun q ↦ coeff (p * q + r) f) * X ^ r := by
  have hp_pos : 0 < p := Nat.pos_of_ne_zero hp
  ext n
  rw [map_sum, Finset.sum_eq_single (n % p)]
  · rw [coeff_mul_X_pow', ite_eq_left (Nat.mod_le n p)]
    rw [show n - n % p = p * (n / p) by have := Nat.div_add_mod n p; omega,
      coeff_expand_mul, coeff_mk, Nat.div_add_mod]
  · intro r hr hne
    rw [coeff_mul_X_pow']
    split_ifs with hle
    · refine coeff_expand_of_not_dvd p hp _ fun ⟨q, hq⟩ ↦ hne ?_
      rw [show n = r + p * q by omega, Nat.add_mul_mod_self_left,
        Nat.mod_eq_of_lt (Finset.mem_range.mp hr)]
    · rfl
  · exact fun hnot ↦ absurd (Finset.mem_range.mpr (Nat.mod_lt n hp_pos)) hnot

private lemma span_range_pow_expand_range {R : Type*} [CommRing R] {p : ℕ} (hp : p ≠ 0) :
    Submodule.span ↥(expand p hp (R := R)).range
      (Set.range fun r : Fin p ↦ (X ^ (r : ℕ) : R⟦X⟧)) = ⊤ := by
  rw [eq_top_iff]
  rintro f -
  rw [powerSeries_eq_sum_mod_expand hp f, ← Fin.sum_univ_eq_sum_range]
  refine Submodule.sum_mem _ fun r _ ↦ ?_
  let g : ↥(expand p hp (R := R)).range :=
    ⟨expand p hp (mk fun q ↦ coeff (p * q + (r : ℕ)) f), ⟨_, rfl⟩⟩
  exact Submodule.smul_mem _ g (Submodule.subset_span ⟨r, rfl⟩)

/-- For any commutative ring `R` and numerical semigroup `H`, `R⟦X⟧` is module-finite over
`SemigroupRing R H`. -/
theorem moduleFinite_powerSeries {R : Type*} [CommRing R] {H : AddSubmonoid ℕ}
    (hH : H.IsNumericalSemigroup) : Module.Finite (SemigroupRing R H) R⟦X⟧ := by
  classical
  have hp : H.numericalMultiplicity ≠ 0 := (AddSubmonoid.numericalMultiplicity_pos hH).ne'
  refine ⟨⟨Finset.univ.image (fun r : Fin H.numericalMultiplicity ↦ (X ^ (r : ℕ) : R⟦X⟧)), ?_⟩⟩
  rw [eq_top_iff]
  rintro f -
  rw [Finset.coe_image, Finset.coe_univ, Set.image_univ]
  have hmem : f ∈ Submodule.span ↥(expand H.numericalMultiplicity hp (R := R)).range
      (Set.range fun r : Fin H.numericalMultiplicity ↦ (X ^ (r : ℕ) : R⟦X⟧)) := by
    rw [span_range_pow_expand_range hp]; trivial
  induction hmem using Submodule.span_induction with
  | mem x hx => exact Submodule.subset_span hx
  | zero => exact Submodule.zero_mem _
  | add _ _ _ _ hx hy => exact Submodule.add_mem _ hx hy
  | smul g x _ hx =>
    obtain ⟨u, hu⟩ := g.2
    let r : SemigroupRing R H :=
      ⟨g.1, hu ▸ expand_mem_semigroupSubalgebra hp (AddSubmonoid.numericalMultiplicity_mem hH) u⟩
    change r • x ∈ _
    exact Submodule.smul_mem _ r hx

/-- Over a Noetherian commutative ring `R`, `SemigroupRing R H` is Noetherian for numerical `H`. -/
theorem isNoetherianRing_semigroupRing {R : Type*} [CommRing R] [IsNoetherianRing R]
    {H : AddSubmonoid ℕ} (hH : H.IsNumericalSemigroup) : IsNoetherianRing (SemigroupRing R H) := by
  classical
  set p := H.numericalMultiplicity
  have hp : p ≠ 0 := (AddSubmonoid.numericalMultiplicity_pos hH).ne'
  let A := (expand p hp (R := R)).range
  have : IsNoetherianRing A :=
    isNoetherianRing_of_surjective R⟦X⟧ A (expand p hp).rangeRestrict.toRingHom
      (expand p hp).rangeRestrict_surjective
  have : Module.Finite A R⟦X⟧ :=
    ⟨⟨Finset.univ.image (fun r : Fin p ↦ (X ^ (r : ℕ) : R⟦X⟧)), by
      rw [Finset.coe_image, Finset.coe_univ, Set.image_univ, span_range_pow_expand_range hp]⟩⟩
  have : IsNoetherian A R⟦X⟧ := isNoetherian_of_isNoetherianRing_of_finite A R⟦X⟧
  let φ : A →+* SemigroupRing R H :=
    { toFun := fun a ↦ ⟨a.1, let ⟨u, hu⟩ := a.2;
        hu ▸ expand_mem_semigroupSubalgebra hp (AddSubmonoid.numericalMultiplicity_mem hH) u⟩
      map_one' := rfl, map_mul' := fun _ _ ↦ rfl, map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
  let _ : Algebra A (SemigroupRing R H) := φ.toAlgebra
  let ι : SemigroupRing R H →ₗ[A] R⟦X⟧ :=
    { toFun := SemigroupRing.val, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  have : Module.Finite A (SemigroupRing R H) :=
    Module.Finite.of_injective ι fun _ _ ↦ SemigroupRing.ext
  exact IsNoetherianRing.of_finite A (SemigroupRing R H)

private lemma coeff_eq_zero_of_mem_maximalIdeal_pow {k : Type*} [Field k] {H : AddSubmonoid ℕ}
    {d : ℕ} {f : SemigroupRing k H} (hf : f ∈ IsLocalRing.maximalIdeal (SemigroupRing k H) ^ d) :
    ∀ n < d, coeff n f.val = 0 := by
  induction d generalizing f with
  | zero => intro n hn; omega
  | succ d ih =>
    rw [pow_succ] at hf
    refine Submodule.mul_induction_on hf (fun a ha b hb n hn ↦ ?_) (fun x y hx hy n hn ↦ ?_)
    · rw [SemigroupRing.val_mul, coeff_mul]
      refine Finset.sum_eq_zero fun p hp ↦ ?_
      have hij : p.1 + p.2 = n := Finset.mem_antidiagonal.mp hp
      rcases eq_or_ne p.2 0 with hp20 | hp20
      · rw [hp20, coeff_zero_eq_constantCoeff, mem_maximalIdeal_semigroupRing_iff.mp hb, mul_zero]
      · rw [ih ha p.1 (by omega), zero_mul]
    · rw [SemigroupRing.val_add, map_add, hx n hn, hy n hn, add_zero]

private lemma mem_maximalIdeal_pow_of_coeff_eq_zero {k : Type*} [Field k] {H : AddSubmonoid ℕ}
    (hH : H.IsNumericalSemigroup) {d : ℕ} {f : SemigroupRing k H}
    (hf : ∀ n < (d + 1) * max H.numericalConductor H.numericalMultiplicity,
      coeff n f.val = 0) :
    f ∈ IsLocalRing.maximalIdeal (SemigroupRing k H) ^ d := by
  set c := max H.numericalConductor H.numericalMultiplicity
  have hc_pos : 1 ≤ c := le_trans (AddSubmonoid.numericalMultiplicity_pos hH) (le_max_right _ _)
  have hc_cond : H.numericalConductor ≤ c := le_max_left _ _
  let xc : SemigroupRing k H :=
    ⟨X ^ c, X_pow_mem_semigroupSubalgebra (AddSubmonoid.mem_of_numericalConductor_le hH hc_cond)⟩
  have hxc_max : xc ∈ IsLocalRing.maximalIdeal (SemigroupRing k H) := by
    rw [mem_maximalIdeal_semigroupRing_iff, ← coeff_zero_eq_constantCoeff, coeff_X_pow]
    simp [show (0 : ℕ) ≠ c by omega]
  let u : SemigroupRing k H :=
    ⟨mk fun j ↦ coeff (d * c + j) f.val, fun j hj ↦ by
      rw [coeff_mk] at hj
      have hge : (d + 1) * c ≤ d * c + j := by by_contra! hlt; exact hj (hf _ hlt)
      exact AddSubmonoid.mem_of_numericalConductor_le hH (hc_cond.trans (by nlinarith))⟩
  have hu_max : u ∈ IsLocalRing.maximalIdeal (SemigroupRing k H) := by
    rw [mem_maximalIdeal_semigroupRing_iff, ← coeff_zero_eq_constantCoeff, coeff_mk]
    exact hf (d * c + 0) (by nlinarith)
  have hfeq : f = xc ^ d * u := by
    ext n
    rw [SemigroupRing.val_mul, SemigroupRing.val_pow, ← pow_mul, mul_comm c d, coeff_X_pow_mul']
    split_ifs with hle
    · rw [coeff_mk, Nat.add_sub_of_le hle]
    · exact hf n (by nlinarith)
  rw [hfeq]
  exact Ideal.pow_le_pow_right (Nat.le_succ d)
    (by rw [pow_succ]; exact Ideal.mul_mem_mul (Ideal.pow_mem_pow hxc_max d) hu_max)

/-- Over a field `k` and numerical semigroup `H`, `SemigroupRing k H` is `𝔪`-adically complete. -/
theorem isAdicComplete_semigroupRing (k : Type*) [Field k] {H : AddSubmonoid ℕ}
    (hH : H.IsNumericalSemigroup) :
    IsAdicComplete (IsLocalRing.maximalIdeal (SemigroupRing k H)) (SemigroupRing k H) where
  toIsHausdorff :=
    { haus' := fun f hf ↦ SemigroupRing.ext <| PowerSeries.ext fun n ↦ by
        have hmem : f ∈ IsLocalRing.maximalIdeal (SemigroupRing k H) ^ (n + 1) := by
          simpa [SModEq.zero, Ideal.smul_eq_mul, Ideal.mul_top] using hf (n + 1)
        simpa using coeff_eq_zero_of_mem_maximalIdeal_pow hmem n (Nat.lt_succ_self n) }
  toIsPrecomplete :=
    { prec' := fun f hf ↦ by
        set c := max H.numericalConductor H.numericalMultiplicity
        have hc_pos : 1 ≤ c :=
          le_trans (AddSubmonoid.numericalMultiplicity_pos hH) (le_max_right _ _)
        let g : SemigroupRing k H :=
          ⟨mk fun n ↦ coeff n (f (n + 1)).val,
            fun n hn ↦ (f (n + 1)).2 n (by rwa [coeff_mk] at hn)⟩
        refine ⟨g, fun d ↦ ?_⟩
        rw [SModEq.sub_mem, Ideal.smul_eq_mul, Ideal.mul_top]
        set N := (d + 1) * c
        have hdN : d ≤ N := le_trans (Nat.le_succ d) (Nat.le_mul_of_pos_right _ hc_pos)
        have hfdN : f d - f N ∈ IsLocalRing.maximalIdeal (SemigroupRing k H) ^ d := by
          simpa [SModEq.sub_mem, Ideal.smul_eq_mul, Ideal.mul_top] using hf hdN
        have hfNg : f N - g ∈ IsLocalRing.maximalIdeal (SemigroupRing k H) ^ d := by
          refine mem_maximalIdeal_pow_of_coeff_eq_zero hH fun n hn ↦ ?_
          have hsub : f (n + 1) - f N ∈
              IsLocalRing.maximalIdeal (SemigroupRing k H) ^ (n + 1) := by
            simpa [SModEq.sub_mem, Ideal.smul_eq_mul, Ideal.mul_top] using hf hn
          have hc0 := coeff_eq_zero_of_mem_maximalIdeal_pow hsub n (Nat.lt_succ_self n)
          rw [SemigroupRing.val_sub, map_sub] at hc0 ⊢
          rw [coeff_mk]; linear_combination -hc0
        simpa using Ideal.add_mem _ hfdN hfNg }

/-- Over a field `k` and numerical semigroup `H`, `SemigroupRing k H` is a Henselian local ring. -/
theorem henselianLocalRing_semigroupRing (k : Type*) [Field k] {H : AddSubmonoid ℕ}
    (hH : H.IsNumericalSemigroup) : HenselianLocalRing (SemigroupRing k H) := by
  have := isAdicComplete_semigroupRing k hH
  exact TauCeti.IsAdicComplete.henselianLocalRing (SemigroupRing k H)

/-- Over a field `k` and numerical semigroup `H`, `SemigroupRing k H` is analytically reduced. -/
theorem isAnalyticallyReduced_semigroupRing (k : Type*) [Field k] {H : AddSubmonoid ℕ}
    (hH : H.IsNumericalSemigroup) : IsLocalRing.IsAnalyticallyReduced (SemigroupRing k H) := by
  have := isAdicComplete_semigroupRing k hH
  exact IsLocalRing.isAnalyticallyReduced_of_isAdicComplete_of_isReduced

/-- Over a field `k` and numerical semigroup `H`, `SemigroupRing k H` has Krull dimension `1`. -/
theorem ringKrullDim_semigroupRing (k : Type*) [Field k] {H : AddSubmonoid ℕ}
    (hH : H.IsNumericalSemigroup) : ringKrullDim (SemigroupRing k H) = 1 := by
  have : Module.Finite (SemigroupRing k H) k⟦X⟧ := moduleFinite_powerSeries hH
  have : Algebra.IsIntegral (SemigroupRing k H) k⟦X⟧ := Algebra.IsIntegral.of_finite _ _
  rw [← TauCeti.ringKrullDim_eq_of_isIntegral_of_faithfulSMul (R := SemigroupRing k H) (S := k⟦X⟧)]
  exact IsDiscreteValuationRing.ringKrullDim_eq_one k⟦X⟧

/-- Over a field `k` and numerical semigroup `H`, `SemigroupRing k H` is Cohen–Macaulay. -/
theorem isCohenMacaulay_semigroupRing (k : Type*) [Field k] {H : AddSubmonoid ℕ}
    (hH : H.IsNumericalSemigroup) : TauCeti.Ring.IsCohenMacaulay (SemigroupRing k H) := by
  have := isNoetherianRing_semigroupRing (R := k) hH
  exact TauCeti.Ring.isCohenMacaulay_of_isReduced_of_ringKrullDim_eq_one
    (ringKrullDim_semigroupRing k hH)

end FinitenessAndCompleteness

/-! ### 4. Minimal Generators of the Maximal Ideal, Embedding Dimension, and Regularity -/

section EmbeddingDimensionAndRegularity

variable {k : Type*} [Field k] {H : AddSubmonoid ℕ}

private def termAt (f : SemigroupRing k H) (n : ℕ) : SemigroupRing k H :=
  ⟨C (coeff n f.val) * X ^ n, fun m hm ↦ by
    rw [coeff_C_mul_X_pow] at hm
    have hmn : m = n := by by_contra hne; exact hm (ite_eq_right hne)
    exact hmn ▸ f.2 n (by rwa [hmn, ite_eq_left rfl] at hm)⟩

private lemma coeff_sub_sum_termAt {f : SemigroupRing k H} {N m : ℕ} (hm : m < N) :
    coeff m (f - ∑ n ∈ Finset.range N, termAt f n).val = 0 := by
  rw [SemigroupRing.val_sub, map_sub, SemigroupRing.val_sum, map_sum, Finset.sum_eq_single m]
  · change coeff m f.val - coeff m (C (coeff m f.val) * X ^ m) = 0
    rw [coeff_C_mul_X_pow, ite_eq_left rfl, sub_self]
  · intro n _ hnm
    change coeff m (C (coeff n f.val) * X ^ n) = 0
    rw [coeff_C_mul_X_pow, ite_eq_right hnm.symm]
  · exact fun hmr ↦ absurd (Finset.mem_range.mpr hm) hmr

/-- The maximal ideal of `SemigroupRing k H` is generated by
`{X ^ g | g ∈ H.minimalGenerators}`. -/
theorem maximalIdeal_semigroupRing_eq_span_minimalGenerators (hH : H.IsNumericalSemigroup) :
    IsLocalRing.maximalIdeal (SemigroupRing k H) =
      Ideal.span (Set.range fun g : H.minimalGenerators ↦
        (⟨X ^ g.1, X_pow_mem_semigroupSubalgebra (H.minimalGenerators_subset g.2)⟩ :
          SemigroupRing k H)) := by
  set I := Ideal.span (Set.range fun g : H.minimalGenerators ↦
    (⟨X ^ g.1, X_pow_mem_semigroupSubalgebra (H.minimalGenerators_subset g.2)⟩ :
      SemigroupRing k H))
  have hpow_mem : ∀ (h : ℕ) (hh : h ∈ H), h ≠ 0 →
      (⟨X ^ h, X_pow_mem_semigroupSubalgebra hh⟩ : SemigroupRing k H) ∈ I := by
    intro h hh hh0
    obtain ⟨g, hg, h', hh', rfl⟩ := AddSubmonoid.exists_mem_minimalGenerators_add_mem hh hh0
    have heq : (⟨X ^ (g + h'), X_pow_mem_semigroupSubalgebra hh⟩ : SemigroupRing k H) =
        ⟨X ^ g, X_pow_mem_semigroupSubalgebra (H.minimalGenerators_subset hg)⟩ *
          ⟨X ^ h', X_pow_mem_semigroupSubalgebra hh'⟩ := SemigroupRing.ext (pow_add X g h')
    exact heq ▸ I.mul_mem_right _ (Ideal.subset_span ⟨⟨g, hg⟩, rfl⟩)
  refine le_antisymm (fun f hf ↦ ?_) (Ideal.span_le.mpr ?_)
  · set c := max H.numericalConductor H.numericalMultiplicity
    have hc_pos : 1 ≤ c := le_trans (AddSubmonoid.numericalMultiplicity_pos hH) (le_max_right _ _)
    have hc_mem : c ∈ H := AddSubmonoid.mem_of_numericalConductor_le hH (le_max_left _ _)
    have hf0 : coeff 0 f.val = 0 := by
      rw [coeff_zero_eq_constantCoeff]; exact mem_maximalIdeal_semigroupRing_iff.mp hf
    let fn : SemigroupRing k H := ∑ n ∈ Finset.range (2 * c), termAt f n
    let u : SemigroupRing k H :=
      ⟨mk fun j ↦ coeff (c + j) (f - fn).val, fun j hj ↦ by
        rw [coeff_mk] at hj
        have hge : 2 * c ≤ c + j := by by_contra! hlt; exact hj (coeff_sub_sum_termAt hlt)
        exact AddSubmonoid.mem_of_numericalConductor_le hH
          (le_trans (b := c) (le_max_left _ _) (by omega))⟩
    have hrem : f - fn = ⟨X ^ c, X_pow_mem_semigroupSubalgebra hc_mem⟩ * u := by
      ext m; rw [SemigroupRing.val_mul, coeff_X_pow_mul']
      split_ifs with hcm
      · rw [coeff_mk, Nat.add_sub_of_le hcm]
      · exact coeff_sub_sum_termAt (by omega)
    have hfn_I : fn ∈ I := Ideal.sum_mem _ fun n _ ↦ by
      by_cases hcf : coeff n f.val = 0
      · rw [show termAt f n = 0 from SemigroupRing.ext (by simp [termAt, hcf])]; exact I.zero_mem
      · change algebraMap k (SemigroupRing k H) (coeff n f.val) *
          ⟨X ^ n, X_pow_mem_semigroupSubalgebra (f.2 n hcf)⟩ ∈ I
        exact I.mul_mem_left _ (hpow_mem n (f.2 n hcf) fun h0 ↦ hcf (h0 ▸ hf0))
    have hrem_I : f - fn ∈ I := hrem ▸ I.mul_mem_right _ (hpow_mem c hc_mem (by omega))
    simpa using I.add_mem hfn_I hrem_I
  · rintro _ ⟨g, rfl⟩
    have hg0 : g.1 ≠ 0 :=
      ((AddSubmonoid.isMinimalGenerator_iff H g.1).mp
        ((AddSubmonoid.mem_minimalGenerators_iff H).mp g.2)).2.1.ne'
    rw [SetLike.mem_coe, mem_maximalIdeal_semigroupRing_iff, ← coeff_zero_eq_constantCoeff,
      coeff_X_pow]
    simp [hg0.symm]

private lemma coeff_minimalGenerator_mul_maximalIdeal {r s : SemigroupRing k H}
    (hs : s ∈ IsLocalRing.maximalIdeal (SemigroupRing k H)) {g : ℕ}
    (hg : g ∈ H.minimalGenerators) :
    coeff g (r.val * s.val) = constantCoeff r.val * coeff g s.val := by
  obtain ⟨_, _, hg_ind⟩ :=
    (AddSubmonoid.isMinimalGenerator_iff H g).mp ((AddSubmonoid.mem_minimalGenerators_iff H).mp hg)
  have hmem0 : ((0 : ℕ), g) ∈ Finset.antidiagonal g := by simp
  rw [coeff_mul, ← Finset.add_sum_erase _ _ hmem0, coeff_zero_eq_constantCoeff]
  suffices ∑ p ∈ (Finset.antidiagonal g).erase (0, g), coeff p.1 r.val * coeff p.2 s.val = 0 by
    rw [this, add_zero]
  refine Finset.sum_eq_zero fun p hp ↦ ?_
  obtain ⟨hpne, hpanti⟩ := Finset.mem_erase.mp hp
  have hij : p.1 + p.2 = g := Finset.mem_antidiagonal.mp hpanti
  have hp1_ne : p.1 ≠ 0 := fun h10 ↦ hpne (Prod.ext h10 (by omega))
  rcases eq_or_ne p.2 0 with hp20 | hp2_ne
  · rw [hp20, coeff_zero_eq_constantCoeff, mem_maximalIdeal_semigroupRing_iff.mp hs, mul_zero]
  · by_cases hcr : coeff p.1 r.val = 0
    · simp [hcr]
    · have hcs : coeff p.2 s.val = 0 := by
        by_contra hcs
        exact hg_ind p.1 (r.2 p.1 hcr) p.2 (s.2 p.2 hcs)
          (Nat.pos_of_ne_zero hp1_ne) (Nat.pos_of_ne_zero hp2_ne) hij.symm
      simp [hcs]

/-- Membership in `𝔪 ^ 2` for `SemigroupRing k H`: `f ∈ 𝔪 ^ 2` iff `constantCoeff f.val = 0` and
`coeff g f.val = 0` for every minimal generator `g ∈ H.minimalGenerators`. -/
theorem mem_maximalIdeal_sq_semigroupRing_iff (hH : H.IsNumericalSemigroup)
    {f : SemigroupRing k H} :
    f ∈ IsLocalRing.maximalIdeal (SemigroupRing k H) ^ 2 ↔
      constantCoeff f.val = 0 ∧ ∀ g ∈ H.minimalGenerators, coeff g f.val = 0 := by
  refine ⟨fun hf ↦ ⟨?_, fun g hg ↦ ?_⟩, fun ⟨hf0, hfg⟩ ↦ ?_⟩
  · simpa [coeff_zero_eq_constantCoeff] using
      coeff_eq_zero_of_mem_maximalIdeal_pow hf 0 (by decide)
  · rw [pow_two] at hf
    refine Submodule.mul_induction_on hf (fun a ha b hb ↦ ?_) (fun x y hx hy ↦ ?_)
    · rw [SemigroupRing.val_mul, coeff_minimalGenerator_mul_maximalIdeal hb hg,
        mem_maximalIdeal_semigroupRing_iff.mp ha, zero_mul]
    · rw [SemigroupRing.val_add, map_add, hx, hy, add_zero]
  · set 𝔪 := IsLocalRing.maximalIdeal (SemigroupRing k H)
    set c := max H.numericalConductor H.numericalMultiplicity
    let fn : SemigroupRing k H := ∑ n ∈ Finset.range (3 * c), termAt f n
    have hrem : f - fn ∈ 𝔪 ^ 2 :=
      mem_maximalIdeal_pow_of_coeff_eq_zero hH (d := 2) fun _ hm ↦ coeff_sub_sum_termAt hm
    have hfn_sq : fn ∈ 𝔪 ^ 2 := Ideal.sum_mem _ fun n _ ↦ by
      by_cases hcf : coeff n f.val = 0
      · rw [show termAt f n = 0 from SemigroupRing.ext (by simp [termAt, hcf])]
        exact (𝔪 ^ 2).zero_mem
      · change algebraMap k (SemigroupRing k H) (coeff n f.val) *
          ⟨X ^ n, X_pow_mem_semigroupSubalgebra (f.2 n hcf)⟩ ∈ 𝔪 ^ 2
        refine Ideal.mul_mem_left _ _ ?_
        have hn_mem : n ∈ H := f.2 n hcf
        have hn_ne0 : n ≠ 0 := fun h0 ↦ hcf (by rw [h0, coeff_zero_eq_constantCoeff, hf0])
        have hn_not_min : ¬ H.IsMinimalGenerator n := fun hmin ↦
          hcf (hfg n ((AddSubmonoid.mem_minimalGenerators_iff H).mpr hmin))
        rw [AddSubmonoid.isMinimalGenerator_iff] at hn_not_min
        push Not at hn_not_min
        obtain ⟨a, ha, b, hb, ha0, hb0, hab⟩ := hn_not_min hn_mem (Nat.pos_of_ne_zero hn_ne0)
        have hmul : (⟨X ^ n, X_pow_mem_semigroupSubalgebra hn_mem⟩ : SemigroupRing k H) =
            ⟨X ^ a, X_pow_mem_semigroupSubalgebra ha⟩ *
              ⟨X ^ b, X_pow_mem_semigroupSubalgebra hb⟩ :=
          SemigroupRing.ext (show (X ^ n : k⟦X⟧) = X ^ a * X ^ b by rw [hab, pow_add])
        rw [hmul, pow_two]
        exact Ideal.mul_mem_mul
          (by rw [mem_maximalIdeal_semigroupRing_iff, ← coeff_zero_eq_constantCoeff, coeff_X_pow]
              simp [ha0.ne])
          (by rw [mem_maximalIdeal_semigroupRing_iff, ← coeff_zero_eq_constantCoeff, coeff_X_pow]
              simp [hb0.ne])
    simpa using Ideal.add_mem _ hfn_sq hrem

variable (k)

/-- For a numerical semigroup `H` over a field `k`, the minimal number of generators of the
maximal ideal of `SemigroupRing k H` equals `H.minimalGenerators.ncard`. -/
theorem spanFinrank_maximalIdeal_semigroupRing (hH : H.IsNumericalSemigroup) :
    (IsLocalRing.maximalIdeal (SemigroupRing k H)).spanFinrank = H.minimalGenerators.ncard := by
  classical
  have : IsNoetherianRing (SemigroupRing k H) := isNoetherianRing_semigroupRing hH
  have : Finite H.minimalGenerators := H.finite_minimalGenerators.to_subtype
  let _ : Fintype H.minimalGenerators := Fintype.ofFinite H.minimalGenerators
  refine le_antisymm ?_ ?_
  · rw [maximalIdeal_semigroupRing_eq_span_minimalGenerators hH]
    refine (Submodule.spanFinrank_span_le_ncard_of_finite (Set.finite_range _)).trans ?_
    rw [← Set.image_univ]
    exact (Set.ncard_image_le Set.finite_univ).trans
      (by rw [Set.ncard_univ, Nat.card_coe_set_eq])
  · set 𝔪 := IsLocalRing.maximalIdeal (SemigroupRing k H)
    obtain ⟨S, hScard, hSspan⟩ :=
      Submodule.FG.exists_span_finset_card_eq_spanFinrank 𝔪.fg_of_isNoetherianRing
    let Φ : SemigroupRing k H →ₗ[k] (H.minimalGenerators → k) :=
      { toFun := fun f g ↦ coeff g.1 f.val
        map_add' := fun f₁ f₂ ↦ funext fun g ↦ map_add (coeff g.1) f₁.val f₂.val
        map_smul' := fun c f ↦ funext fun g ↦ by simp [Algebra.smul_def, coeff_C_mul] }
    have hΦ_mul : ∀ (r s : SemigroupRing k H), s ∈ 𝔪 →
        Φ (r * s) = constantCoeff r.val • Φ s := fun r s hs ↦
      funext fun g ↦ coeff_minimalGenerator_mul_maximalIdeal hs g.2
    have hspan_top : Submodule.span k (Φ '' (S : Set (SemigroupRing k H))) = ⊤ := by
      rw [eq_top_iff]
      rintro v -
      let fv : SemigroupRing k H := ∑ g : H.minimalGenerators,
        algebraMap k (SemigroupRing k H) (v g) *
          ⟨X ^ g.1, X_pow_mem_semigroupSubalgebra (H.minimalGenerators_subset g.2)⟩
      have hfv_mem : fv ∈ Submodule.span (SemigroupRing k H) (S : Set (SemigroupRing k H)) := by
        rw [hSspan]
        refine Ideal.sum_mem _ fun g _ ↦ Ideal.mul_mem_left _ _ ?_
        have hg0 : g.1 ≠ 0 :=
          ((AddSubmonoid.isMinimalGenerator_iff H g.1).mp
            ((AddSubmonoid.mem_minimalGenerators_iff H).mp g.2)).2.1.ne'
        rw [mem_maximalIdeal_semigroupRing_iff, ← coeff_zero_eq_constantCoeff, coeff_X_pow]
        simp [hg0.symm]
      have hΦfv : Φ fv = v := by
        ext g
        have hval : fv.val = ∑ x : H.minimalGenerators, C (v x) * X ^ x.1 :=
          SemigroupRing.val_sum _ _
        change coeff g.1 fv.val = v g
        rw [hval, map_sum, Finset.sum_eq_single g]
        · rw [coeff_C_mul_X_pow]; simp
        · intro x _ hxg
          rw [coeff_C_mul_X_pow, ite_eq_right fun h ↦ hxg (Subtype.ext h.symm)]
        · exact fun hg ↦ absurd (Finset.mem_univ g) hg
      rw [← hΦfv]
      exact Submodule.span_induction (fun s hs ↦ Submodule.subset_span ⟨s, hs, rfl⟩)
        (by rw [map_zero]; exact Submodule.zero_mem _)
        (fun _ _ _ _ hx hy ↦ by rw [map_add]; exact Submodule.add_mem _ hx hy)
        (fun r x hxS hx ↦ by
          change Φ (r * x) ∈ _; rw [hΦ_mul r x (hSspan ▸ hxS)]; exact Submodule.smul_mem _ _ hx)
        hfv_mem
    have hfr : Module.finrank k (H.minimalGenerators → k) = H.minimalGenerators.ncard := by
      rw [Module.finrank_pi, Fintype.card_eq_nat_card, Nat.card_coe_set_eq]
    have hfin : H.minimalGenerators.ncard ≤ (Φ '' (S : Set (SemigroupRing k H))).ncard := by
      rw [← hfr, Module.finrank_eq_spanFinrank_of_free, ← hspan_top]
      exact Submodule.spanFinrank_span_le_ncard_of_finite ((Finset.finite_toSet S).image Φ)
    exact hfin.trans ((Set.ncard_image_le (Finset.finite_toSet S)).trans
      (by rw [Set.ncard_coe_finset, hScard]))

/-- The minimal generator count of the maximal ideal of `SemigroupRing k H` equals
`H.embeddingDimension`. -/
theorem spanFinrank_maximalIdeal_semigroupRing_eq_embeddingDimension
    (hH : H.IsNumericalSemigroup) :
    (IsLocalRing.maximalIdeal (SemigroupRing k H)).spanFinrank = H.embeddingDimension := by
  rw [AddSubmonoid.embeddingDimension_def, spanFinrank_maximalIdeal_semigroupRing k hH]

/-- Over a field `k` and numerical semigroup `H`, `SemigroupRing k H` is regular iff `H = ⊤`. -/
theorem isRegularLocalRing_semigroupRing_iff (hH : H.IsNumericalSemigroup) :
    IsRegularLocalRing (SemigroupRing k H) ↔ H = ⊤ := by
  have : IsNoetherianRing (SemigroupRing k H) := isNoetherianRing_semigroupRing hH
  rw [isRegularLocalRing_iff, spanFinrank_maximalIdeal_semigroupRing k hH,
    ringKrullDim_semigroupRing k hH, Nat.cast_eq_one, ← AddSubmonoid.embeddingDimension_def,
    AddSubmonoid.embeddingDimension_eq_one_iff_eq_top hH]

end EmbeddingDimensionAndRegularity

/-! ### 5. Common Fraction Field, Normalization `= k⟦X⟧`, and Conductor -/

section NormalizationAndConductor

variable (k : Type*) [Field k] {H : AddSubmonoid ℕ}

private lemma mul_mem_semigroupSubalgebra_of_conductor_le (hH : H.IsNumericalSemigroup) {c : ℕ}
    (hc : H.numericalConductor ≤ c) (g : k⟦X⟧) :
    X ^ c * g ∈ semigroupSubalgebra k H := fun n hn ↦ by
  rw [coeff_X_pow_mul'] at hn
  have hcn : c ≤ n := by by_contra hlt; rw [ite_eq_right hlt] at hn; exact hn rfl
  exact AddSubmonoid.mem_of_numericalConductor_le hH (hc.trans hcn)

/-- Canonical `SemigroupRing k H`-algebra isomorphism between `FractionRing (SemigroupRing k H)`
and `FractionRing k⟦X⟧`. -/
def fractionRingEquiv (hH : H.IsNumericalSemigroup) :
    FractionRing (SemigroupRing k H) ≃ₐ[SemigroupRing k H] FractionRing k⟦X⟧ := by
  let toPS : FractionRing (SemigroupRing k H) →ₐ[SemigroupRing k H] FractionRing k⟦X⟧ :=
    IsLocalization.liftAlgHom (M := (SemigroupRing k H)⁰)
      (f := Algebra.ofId (SemigroupRing k H) (FractionRing k⟦X⟧)) fun s ↦ by
        have hs0 : s.1.val ≠ 0 := fun h0 ↦ nonZeroDivisors.coe_ne_zero s (SemigroupRing.ext h0)
        change IsUnit (algebraMap k⟦X⟧ (FractionRing k⟦X⟧) s.1.val)
        exact IsLocalization.map_units (FractionRing k⟦X⟧)
          ⟨s.1.val, mem_nonZeroDivisors_of_ne_zero hs0⟩
  refine AlgEquiv.ofBijective toPS ⟨toPS.toRingHom.injective, fun q ↦ ?_⟩
  obtain ⟨a, b, rfl⟩ := IsLocalization.exists_mk'_eq k⟦X⟧⁰ q
  set c := max H.numericalConductor H.numericalMultiplicity
  have hb0 : b.1 ≠ 0 := nonZeroDivisors.coe_ne_zero b
  let a' : SemigroupRing k H :=
    ⟨X ^ c * a, mul_mem_semigroupSubalgebra_of_conductor_le k hH (le_max_left _ _) a⟩
  have hb'0 : (⟨X ^ c * b.1, mul_mem_semigroupSubalgebra_of_conductor_le k hH
      (le_max_left _ _) b.1⟩ : SemigroupRing k H) ≠ 0 := fun h0 ↦
    hb0 (X_pow_mul_cancel (k := c) (by simpa using congrArg SemigroupRing.val h0))
  let b' : (SemigroupRing k H)⁰ := ⟨_, mem_nonZeroDivisors_of_ne_zero hb'0⟩
  refine ⟨IsLocalization.mk' (FractionRing (SemigroupRing k H)) a' b', ?_⟩
  have hu := IsLocalization.map_units (FractionRing k⟦X⟧)
    ⟨X ^ c * b.1, mem_nonZeroDivisors_of_ne_zero fun h ↦ hb'0 (SemigroupRing.ext h)⟩
  apply hu.mul_left_cancel
  have hcomm : ∀ r : SemigroupRing k H,
      toPS (algebraMap (SemigroupRing k H) _ r) = algebraMap k⟦X⟧ (FractionRing k⟦X⟧) r.val :=
    fun r ↦ by
      simp [toPS, IsScalarTower.algebraMap_apply (SemigroupRing k H) k⟦X⟧ (FractionRing k⟦X⟧)]
  change algebraMap k⟦X⟧ (FractionRing k⟦X⟧) b'.1.val * toPS (IsLocalization.mk' _ a' b') =
    algebraMap k⟦X⟧ (FractionRing k⟦X⟧) (X ^ c * b.1) * IsLocalization.mk' _ a b
  calc algebraMap k⟦X⟧ (FractionRing k⟦X⟧) b'.1.val * toPS (IsLocalization.mk' _ a' b')
      = toPS (algebraMap _ _ b'.1 * IsLocalization.mk' _ a' b') := by rw [map_mul toPS, hcomm]
    _ = algebraMap k⟦X⟧ (FractionRing k⟦X⟧) (X ^ c * a) := by rw [IsLocalization.mk'_spec', hcomm]
    _ = algebraMap k⟦X⟧ (FractionRing k⟦X⟧) (X ^ c) *
          (algebraMap k⟦X⟧ (FractionRing k⟦X⟧) b.1 * IsLocalization.mk' _ a b) := by
        rw [IsLocalization.mk'_spec', map_mul]
    _ = algebraMap k⟦X⟧ (FractionRing k⟦X⟧) (X ^ c * b.1) * IsLocalization.mk' _ a b := by
        rw [map_mul, mul_assoc]

/-- Canonical `SemigroupRing k H`-algebra embedding `k⟦X⟧ →ₐ[SemigroupRing k H]
FractionRing (SemigroupRing k H)` extending the inclusion of `SemigroupRing k H`. -/
def powerSeriesToFractionRing (hH : H.IsNumericalSemigroup) :
    k⟦X⟧ →ₐ[SemigroupRing k H] FractionRing (SemigroupRing k H) :=
  (fractionRingEquiv k hH).symm.toAlgHom.comp
    (IsScalarTower.toAlgHom (SemigroupRing k H) k⟦X⟧ (FractionRing k⟦X⟧))

variable {k}

/-- `fractionRingEquiv k hH` commutes with `algebraMap` via `SemigroupRing.val`. -/
theorem fractionRingEquiv_algebraMap (hH : H.IsNumericalSemigroup) (r : SemigroupRing k H) :
    fractionRingEquiv k hH (algebraMap (SemigroupRing k H) (FractionRing (SemigroupRing k H)) r) =
      algebraMap k⟦X⟧ (FractionRing k⟦X⟧) r.val := by
  rw [AlgEquiv.commutes,
    IsScalarTower.algebraMap_apply (SemigroupRing k H) k⟦X⟧ (FractionRing k⟦X⟧),
    SemigroupRing.algebraMap_powerSeries_apply]

@[simp] theorem fractionRingEquiv_powerSeriesToFractionRing
    (hH : H.IsNumericalSemigroup) (g : k⟦X⟧) :
    fractionRingEquiv k hH (powerSeriesToFractionRing k hH g) =
      algebraMap k⟦X⟧ (FractionRing k⟦X⟧) g :=
  (fractionRingEquiv k hH).apply_symm_apply _

@[simp] theorem powerSeriesToFractionRing_coe
    (hH : H.IsNumericalSemigroup) (r : SemigroupRing k H) :
    powerSeriesToFractionRing k hH r.val =
      algebraMap (SemigroupRing k H) (FractionRing (SemigroupRing k H)) r :=
  (powerSeriesToFractionRing k hH).commutes r

/-- `powerSeriesToFractionRing k hH` is injective. -/
theorem powerSeriesToFractionRing_injective (hH : H.IsNumericalSemigroup) :
    Function.Injective (powerSeriesToFractionRing k hH) :=
  (fractionRingEquiv k hH).symm.injective.comp (IsFractionRing.injective k⟦X⟧ (FractionRing k⟦X⟧))

private lemma range_powerSeriesToFractionRing_eq_integralClosure
    (hH : H.IsNumericalSemigroup) :
    (powerSeriesToFractionRing k hH).range =
      integralClosure (SemigroupRing k H) (FractionRing (SemigroupRing k H)) := by
  have : Module.Finite (SemigroupRing k H) k⟦X⟧ := moduleFinite_powerSeries hH
  have : Algebra.IsIntegral (SemigroupRing k H) k⟦X⟧ := Algebra.IsIntegral.of_finite _ _
  refine le_antisymm (fun _ ⟨g, h⟩ ↦ h ▸ (Algebra.IsIntegral.isIntegral (R := SemigroupRing k H)
    g).map (powerSeriesToFractionRing k hH)) fun z hz ↦ ?_
  obtain ⟨g, hg⟩ := IsIntegrallyClosed.isIntegral_iff.mp
    ((hz.map (fractionRingEquiv k hH)).tower_top (A := k⟦X⟧))
  refine ⟨g, (fractionRingEquiv k hH).injective ?_⟩
  change fractionRingEquiv k hH (powerSeriesToFractionRing k hH g) = _
  rw [fractionRingEquiv_powerSeriesToFractionRing, hg]

variable (k) in
/-- The integral closure of `SemigroupRing k H` in its fraction field is canonically isomorphic as
a `SemigroupRing k H`-algebra to `k⟦X⟧`. -/
def integralClosureEquivPowerSeries (hH : H.IsNumericalSemigroup) :
    ↥(integralClosure (SemigroupRing k H) (FractionRing (SemigroupRing k H))) ≃ₐ[SemigroupRing k H]
      k⟦X⟧ :=
  ((AlgEquiv.ofInjective (powerSeriesToFractionRing k hH)
      (powerSeriesToFractionRing_injective hH)).trans
    (Subalgebra.equivOfEq _ _ (range_powerSeriesToFractionRing_eq_integralClosure hH))).symm

@[simp] theorem coe_integralClosureEquivPowerSeries_symm
    (hH : H.IsNumericalSemigroup) (g : k⟦X⟧) :
    ((integralClosureEquivPowerSeries k hH).symm g : FractionRing (SemigroupRing k H)) =
      powerSeriesToFractionRing k hH g := by rfl

/-- `integralClosureEquivPowerSeries k hH` sends `algebraMap _ _ r` to `r.val`. -/
theorem integralClosureEquivPowerSeries_algebraMap (hH : H.IsNumericalSemigroup)
    (r : SemigroupRing k H) :
    integralClosureEquivPowerSeries k hH
        (algebraMap (SemigroupRing k H)
          ↥(integralClosure (SemigroupRing k H) (FractionRing (SemigroupRing k H))) r) =
      r.val :=
  (integralClosureEquivPowerSeries k hH).commutes r

/-- Characterization of the conductor of `SemigroupRing k H` in its normalization:
`f` lies in the conductor if and only if `coeff n f.val = 0` for all `n < H.numericalConductor`. -/
theorem mem_conductor_semigroupRing_iff (hH : H.IsNumericalSemigroup) {f : SemigroupRing k H} :
    f ∈ TauCeti.Algebra.conductor (SemigroupRing k H)
        ↥(integralClosure (SemigroupRing k H) (FractionRing (SemigroupRing k H))) ↔
      ∀ n < H.numericalConductor, coeff n f.val = 0 := by
  rw [TauCeti.Algebra.mem_conductor_iff]
  have hiff : (∀ b : ↥(integralClosure (SemigroupRing k H) (FractionRing (SemigroupRing k H))),
      ∃ r : SemigroupRing k H, algebraMap (SemigroupRing k H) _ r =
        algebraMap (SemigroupRing k H) _ f * b) ↔
      ∀ g : k⟦X⟧, f.val * g ∈ semigroupSubalgebra k H := by
    refine ⟨fun hb g ↦ ?_, fun hg b ↦ ?_⟩
    · obtain ⟨r, hr⟩ := hb ((integralClosureEquivPowerSeries k hH).symm g)
      have hval := congrArg (integralClosureEquivPowerSeries k hH) hr
      rw [integralClosureEquivPowerSeries_algebraMap, map_mul,
        integralClosureEquivPowerSeries_algebraMap, AlgEquiv.apply_symm_apply] at hval
      exact hval ▸ r.2
    · let g := integralClosureEquivPowerSeries k hH b
      refine ⟨⟨f.val * g, hg g⟩, (integralClosureEquivPowerSeries k hH).injective ?_⟩
      rw [integralClosureEquivPowerSeries_algebraMap, map_mul,
        integralClosureEquivPowerSeries_algebraMap]
  rw [hiff]
  refine ⟨fun hall n hn ↦ ?_, fun hzero g m hm ↦ ?_⟩
  · by_contra hcf
    have hne_top : H ≠ ⊤ := fun htop ↦ by simp [htop] at hn
    set d := H.numericalConductor - 1 - n
    have hcf_shift : coeff (H.numericalConductor - 1) (f.val * X ^ d) ≠ 0 := by
      rwa [show H.numericalConductor - 1 = n + d by omega, coeff_mul_X_pow]
    exact AddSubmonoid.numericalConductor_sub_one_notMem hH hne_top
      (hall (X ^ d) (H.numericalConductor - 1) hcf_shift)
  · rw [coeff_mul] at hm
    obtain ⟨p, hp, hne0⟩ : ∃ p ∈ Finset.antidiagonal m, coeff p.1 f.val * coeff p.2 g ≠ 0 := by
      by_contra! hall0; exact hm (Finset.sum_eq_zero hall0)
    have hij : p.1 + p.2 = m := Finset.mem_antidiagonal.mp hp
    have hge : H.numericalConductor ≤ p.1 := by
      by_contra! hlt; exact hne0 (by rw [hzero p.1 hlt, zero_mul])
    exact AddSubmonoid.mem_of_numericalConductor_le hH (by omega)

/-- The conductor of `SemigroupRing k H` equals `⊤` if and only if `H = ⊤`. -/
theorem conductor_semigroupRing_eq_top_iff (hH : H.IsNumericalSemigroup) :
    TauCeti.Algebra.conductor (SemigroupRing k H)
        ↥(integralClosure (SemigroupRing k H) (FractionRing (SemigroupRing k H))) = ⊤ ↔
      H = ⊤ := by
  rw [Ideal.eq_top_iff_one, mem_conductor_semigroupRing_iff hH]
  refine ⟨fun h1 ↦ (AddSubmonoid.numericalConductor_eq_zero_iff hH).mp ?_,
    fun htop ↦ by simp [htop]⟩
  by_contra hc0
  have h10 : coeff 0 (1 : SemigroupRing k H).val = 0 := h1 0 (Nat.pos_of_ne_zero hc0)
  rw [SemigroupRing.val_one, coeff_one, ite_eq_left rfl] at h10
  exact one_ne_zero h10

/-- The conductor of `SemigroupRing k H` coincides with its maximal ideal if and only if `H ≠ ⊤`
and `H` contains no positive integers below `H.numericalConductor` (`H = {0} ∪ [c, ∞)`). -/
theorem conductor_eq_maximalIdeal_iff (hH : H.IsNumericalSemigroup) :
    TauCeti.Algebra.conductor (SemigroupRing k H)
        ↥(integralClosure (SemigroupRing k H) (FractionRing (SemigroupRing k H))) =
        IsLocalRing.maximalIdeal (SemigroupRing k H) ↔
      H ≠ ⊤ ∧ ∀ n : ℕ, 0 < n → n < H.numericalConductor → n ∉ H := by
  refine ⟨fun hEq ↦ ⟨fun htop ↦ ?_, fun n hn0 hnc hnH ↦ ?_⟩, fun ⟨hne, hgap⟩ ↦ ?_⟩
  · exact (IsLocalRing.maximalIdeal.isMaximal (SemigroupRing k H)).ne_top
      (hEq ▸ (conductor_semigroupRing_eq_top_iff (k := k) hH).mpr htop)
  · let fn : SemigroupRing k H := ⟨X ^ n, X_pow_mem_semigroupSubalgebra hnH⟩
    have hfn_max : fn ∈ IsLocalRing.maximalIdeal (SemigroupRing k H) := by
      rw [mem_maximalIdeal_semigroupRing_iff, ← coeff_zero_eq_constantCoeff, coeff_X_pow]
      simp [hn0.ne]
    have hfn_cond := (mem_conductor_semigroupRing_iff hH).mp (hEq.symm ▸ hfn_max) n hnc
    exact one_ne_zero ((coeff_X_pow_self (R := k) n).symm.trans hfn_cond)
  · have hc2 := hH.two_le_numericalConductor_of_ne_top hne
    ext f; rw [mem_conductor_semigroupRing_iff hH, mem_maximalIdeal_semigroupRing_iff]
    refine ⟨fun hc ↦ ?_, fun hf0 n hnc ↦ ?_⟩
    · rw [← coeff_zero_eq_constantCoeff]; exact hc 0 (by omega)
    · rcases eq_or_ne n 0 with rfl | hn0
      · rwa [coeff_zero_eq_constantCoeff]
      · by_contra hcf; exact hgap n (Nat.pos_of_ne_zero hn0) hnc (f.2 n hcf)

end NormalizationAndConductor

/-! ### 6. Jäger's Canonical Fractional Ideal and Kunz's Gorenstein Criterion -/

section JagerCanonicalIdeal

/-- Jäger's canonical `SemigroupRing R H`-submodule of `R⟦X⟧`:
`{g : R⟦X⟧ | ∀ n : ℕ, coeff n g ≠ 0 → ¬ H.memInt (H.numericalFrobenius - n)}`. -/
def jagerCanonicalSubmodule (R : Type*) [CommRing R] (H : AddSubmonoid ℕ) :
    Submodule (SemigroupRing R H) R⟦X⟧ where
  carrier := {g : R⟦X⟧ | ∀ n : ℕ, coeff n g ≠ 0 → ¬ H.memInt (H.numericalFrobenius - (n : ℤ))}
  zero_mem' n hn := absurd (map_zero (coeff n)) hn
  add_mem' {g₁ g₂} hg₁ hg₂ n hn := by
    rw [map_add] at hn
    by_cases h1 : coeff n g₁ = 0
    · rw [h1, zero_add] at hn; exact hg₂ n hn
    · exact hg₁ n h1
  smul_mem' r {g} hg n hn hmem := by
    change coeff n (r.val * g) ≠ 0 at hn
    rw [coeff_mul] at hn
    obtain ⟨p, hp, hne0⟩ : ∃ p ∈ Finset.antidiagonal n, coeff p.1 r.val * coeff p.2 g ≠ 0 := by
      by_contra! hall0; exact hn (Finset.sum_eq_zero hall0)
    have hij : p.1 + p.2 = n := Finset.mem_antidiagonal.mp hp
    have hr1 : p.1 ∈ H := r.2 p.1 (left_ne_zero_of_mul hne0)
    have hshift : H.numericalFrobenius - (p.2 : ℤ) =
        (H.numericalFrobenius - (n : ℤ)) + (p.1 : ℤ) := by rw [← hij, Nat.cast_add]; ring
    exact hg p.2 (right_ne_zero_of_mul hne0)
      (hshift ▸ AddSubmonoid.memInt_add hmem (AddSubmonoid.memInt_natCast.mpr hr1))

lemma jagerCanonicalSubmodule_def (R : Type*) [CommRing R] (H : AddSubmonoid ℕ) :
    (jagerCanonicalSubmodule R H : Set R⟦X⟧) =
      {g : R⟦X⟧ | ∀ n : ℕ, coeff n g ≠ 0 → ¬ H.memInt (H.numericalFrobenius - (n : ℤ))} := by rfl

@[simp, grind =]
lemma mem_jagerCanonicalSubmodule_iff {R : Type*} [CommRing R] {H : AddSubmonoid ℕ} {g : R⟦X⟧} :
    g ∈ jagerCanonicalSubmodule R H ↔
      ∀ n : ℕ, coeff n g ≠ 0 → ¬ H.memInt (H.numericalFrobenius - (n : ℤ)) := by rfl

/-- For `H = ⊤`, `jagerCanonicalSubmodule R ⊤` is `⊤ = R⟦X⟧`. -/
@[simp] theorem jagerCanonicalSubmodule_top (R : Type*) [CommRing R] :
    jagerCanonicalSubmodule R ⊤ = ⊤ := by
  rw [eq_top_iff]; rintro g - n _; rw [AddSubmonoid.numericalFrobenius_top]
  exact AddSubmonoid.not_memInt_of_neg (by omega)

/-- For a numerical semigroup `H`, `1 : R⟦X⟧` belongs to `jagerCanonicalSubmodule R H`. -/
theorem one_mem_jagerCanonicalSubmodule {R : Type*} [CommRing R] {H : AddSubmonoid ℕ}
    (hH : H.IsNumericalSemigroup) : (1 : R⟦X⟧) ∈ jagerCanonicalSubmodule R H := fun n hn ↦ by
  have hn0 : n = 0 := by by_contra h0; exact hn (by simp [coeff_one, h0])
  subst hn0; simpa using hH.not_memInt_numericalFrobenius

/-- **Pseudo-Frobenius generator formula**: for any numerical semigroup `H`,
`jagerCanonicalSubmodule R H` is generated over `SemigroupRing R H` by
`{X ^ (H.numericalFrobenius - x).toNat | x ∈ PF(H)}`. -/
theorem jagerCanonicalSubmodule_eq_span {R : Type*} [CommRing R] {H : AddSubmonoid ℕ}
    (hH : H.IsNumericalSemigroup) :
    jagerCanonicalSubmodule R H =
      Submodule.span (SemigroupRing R H)
        ((fun x : ℤ ↦ (X ^ (H.numericalFrobenius - x).toNat : R⟦X⟧)) '' H.pseudoFrobeniusSet) := by
  set f := H.numericalFrobenius
  set S := (fun x : ℤ ↦ (X ^ (f - x).toNat : R⟦X⟧)) '' H.pseudoFrobeniusSet
  refine le_antisymm (fun g hg ↦ ?_) (Submodule.span_le.mpr ?_)
  · set c := H.numericalConductor
    have h1_S : (1 : R⟦X⟧) ∈ S :=
      ⟨f, AddSubmonoid.numericalFrobenius_mem_pseudoFrobeniusSet hH, by simp⟩
    let tail : SemigroupRing R H :=
      ⟨X ^ c * mk fun j ↦ coeff (c + j) g, fun n hn ↦ by
        rw [coeff_X_pow_mul'] at hn
        have hcn : c ≤ n := by by_contra hlt; rw [ite_eq_right hlt] at hn; exact hn rfl
        exact AddSubmonoid.mem_of_numericalConductor_le hH hcn⟩
    rw [eq_sum_range_add_X_pow_mul c g]
    refine Submodule.add_mem _ (Submodule.sum_mem _ fun n _ ↦ ?_) ?_
    · by_cases hcf : coeff n g = 0
      · rw [hcf, map_zero, zero_mul]; exact Submodule.zero_mem _
      · obtain ⟨x, hxPF, hmem⟩ := hH.exists_mem_pseudoFrobeniusSet_sub_mem.mp (hg n hcf)
        have hxf : x ≤ f := AddSubmonoid.le_numericalFrobenius_of_mem_pseudoFrobeniusSet hH hxPF
        rw [show x - (f - (n : ℤ)) = (n : ℤ) - (f - x) by ring, AddSubmonoid.memInt_iff] at hmem
        set h := ((n : ℤ) - (f - x)).toNat
        let rh : SemigroupRing R H :=
          ⟨C (coeff n g) * X ^ h,
            mul_mem (C_mem_semigroupSubalgebra _) (X_pow_mem_semigroupSubalgebra hmem.2)⟩
        have hterm : C (coeff n g) * X ^ n = rh • (X ^ (f - x).toNat : R⟦X⟧) := by
          change C (coeff n g) * X ^ n = (C (coeff n g) * X ^ h) * X ^ (f - x).toNat
          rw [mul_assoc, ← pow_add, show h + (f - x).toNat = n by omega]
        exact hterm ▸ Submodule.smul_mem _ rh (Submodule.subset_span ⟨x, hxPF, rfl⟩)
    · have htail_eq : X ^ c * mk (fun j ↦ coeff (c + j) g) = tail • (1 : R⟦X⟧) := (mul_one _).symm
      exact htail_eq ▸ Submodule.smul_mem _ tail (Submodule.subset_span h1_S)
  · rintro _ ⟨x, hxPF, rfl⟩ n hn
    have hxf : x ≤ f := AddSubmonoid.le_numericalFrobenius_of_mem_pseudoFrobeniusSet hH hxPF
    have hn_eq : n = (f - x).toNat := by by_contra hne'; exact hn (by simp [coeff_X_pow, hne'])
    rw [hn_eq, Int.toNat_of_nonneg (by omega), show f - (f - x) = x by ring]
    exact (AddSubmonoid.mem_pseudoFrobeniusSet_iff_memInt.mp hxPF).1

/-- Over a nontrivial commutative ring `R` and numerical semigroup `H`,
`jagerCanonicalSubmodule R H = 1` iff `H` is symmetric (`PF(H) = {f(H)}`). -/
theorem jagerCanonicalSubmodule_eq_one_iff {R : Type*} [CommRing R] [Nontrivial R]
    {H : AddSubmonoid ℕ} (hH : H.IsNumericalSemigroup) :
    jagerCanonicalSubmodule R H = 1 ↔ H.pseudoFrobeniusSet = {H.numericalFrobenius} := by
  refine ⟨fun h1 ↦ Set.Subset.antisymm (fun x hx ↦ ?_)
    (Set.singleton_subset_iff.mpr
      (AddSubmonoid.numericalFrobenius_mem_pseudoFrobeniusSet hH)), fun hPF ↦ ?_⟩
  · rw [Set.mem_singleton_iff]
    have hxf : x ≤ H.numericalFrobenius :=
      AddSubmonoid.le_numericalFrobenius_of_mem_pseudoFrobeniusSet hH hx
    by_contra hne_f
    set n := (H.numericalFrobenius - x).toNat
    have hXn : (X ^ n : R⟦X⟧) ∈ jagerCanonicalSubmodule R H := by
      rw [jagerCanonicalSubmodule_eq_span hH]; exact Submodule.subset_span ⟨x, hx, rfl⟩
    rw [h1, Submodule.mem_one] at hXn
    obtain ⟨r, hr⟩ := hXn
    have hnH : n ∈ H := (X_pow_mem_semigroupSubalgebra_iff (R := R)).mp (hr ▸ r.2)
    exact hH.not_memInt_numericalFrobenius (show H.numericalFrobenius = x + (n : ℤ) by omega ▸
      (AddSubmonoid.mem_pseudoFrobeniusSet_iff_memInt.mp hx).2 n hnH (by omega))
  · rw [jagerCanonicalSubmodule_eq_span hH, hPF, Set.image_singleton, sub_self,
      Int.toNat_zero, pow_zero]
    exact le_antisymm
      (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr (Submodule.mem_one.mpr ⟨1, rfl⟩)))
      (Submodule.one_le.mpr (Submodule.subset_span rfl))

section OverField

variable (k : Type*) [Field k] {H : AddSubmonoid ℕ}

/-- Jäger's canonical fractional ideal of `SemigroupRing k H` in `FractionRing (SemigroupRing k H)`,
defined as the image of `jagerCanonicalSubmodule k H` under `powerSeriesToFractionRing k hH`. -/
def jagerCanonicalFractionalIdeal (hH : H.IsNumericalSemigroup) :
    FractionalIdeal (SemigroupRing k H)⁰ (FractionRing (SemigroupRing k H)) :=
  ⟨(jagerCanonicalSubmodule k H).map (powerSeriesToFractionRing k hH).toLinearMap, by
    set c := max H.numericalConductor H.numericalMultiplicity
    let xc : SemigroupRing k H :=
      ⟨X ^ c, X_pow_mem_semigroupSubalgebra
        (AddSubmonoid.mem_of_numericalConductor_le hH (le_max_left _ _))⟩
    have hxc0 : xc ≠ 0 := fun h0 ↦ one_ne_zero <|
      (coeff_X_pow_self (R := k) c).symm.trans
        (by simpa [xc] using congrArg (fun x : SemigroupRing k H ↦ coeff c x.val) h0)
    refine ⟨xc, mem_nonZeroDivisors_of_ne_zero hxc0, ?_⟩
    rintro _ ⟨g, _, rfl⟩
    let prod : SemigroupRing k H :=
      ⟨X ^ c * g, mul_mem_semigroupSubalgebra_of_conductor_le k hH (le_max_left _ _) g⟩
    refine ⟨prod, ?_⟩
    change algebraMap (SemigroupRing k H) _ prod = xc • powerSeriesToFractionRing k hH g
    rw [Algebra.smul_def, ← powerSeriesToFractionRing_coe hH prod,
      ← powerSeriesToFractionRing_coe hH xc, ← map_mul]⟩

lemma jagerCanonicalFractionalIdeal_def (hH : H.IsNumericalSemigroup) :
    (jagerCanonicalFractionalIdeal k hH :
        Submodule (SemigroupRing k H) (FractionRing (SemigroupRing k H))) =
      (jagerCanonicalSubmodule k H).map (powerSeriesToFractionRing k hH).toLinearMap := by rfl

@[simp]
lemma coe_jagerCanonicalFractionalIdeal (hH : H.IsNumericalSemigroup) :
    (jagerCanonicalFractionalIdeal k hH :
        Submodule (SemigroupRing k H) (FractionRing (SemigroupRing k H))) =
      (jagerCanonicalSubmodule k H).map (powerSeriesToFractionRing k hH).toLinearMap := by rfl

variable {k}

@[simp, grind =]
theorem mem_jagerCanonicalFractionalIdeal_iff (hH : H.IsNumericalSemigroup)
    {z : FractionRing (SemigroupRing k H)} :
    z ∈ jagerCanonicalFractionalIdeal k hH ↔
      ∃ g ∈ jagerCanonicalSubmodule k H, powerSeriesToFractionRing k hH g = z := by rfl

/-- `1 ≤ jagerCanonicalFractionalIdeal k hH` for every numerical semigroup `H`. -/
theorem one_le_jagerCanonicalFractionalIdeal (hH : H.IsNumericalSemigroup) :
    (1 : FractionalIdeal (SemigroupRing k H)⁰ (FractionRing (SemigroupRing k H))) ≤
      jagerCanonicalFractionalIdeal k hH := by
  intro z hz
  obtain ⟨r, rfl⟩ := (FractionalIdeal.mem_one_iff (SemigroupRing k H)⁰).mp hz
  refine (mem_jagerCanonicalFractionalIdeal_iff hH).mpr
    ⟨r.val, ?_, powerSeriesToFractionRing_coe hH r⟩
  have hmem := (jagerCanonicalSubmodule k H).smul_mem r (one_mem_jagerCanonicalSubmodule hH)
  rwa [Algebra.smul_def, SemigroupRing.algebraMap_powerSeries_apply, mul_one] at hmem

/-- `jagerCanonicalFractionalIdeal k hH` is always a regular fractional ideal. -/
theorem isRegular_jagerCanonicalFractionalIdeal (hH : H.IsNumericalSemigroup) :
    PaperLib.FractionalIdeal.IsRegular (jagerCanonicalFractionalIdeal k hH) :=
  PaperLib.FractionalIdeal.isRegular_one.mono (one_le_jagerCanonicalFractionalIdeal hH)

/-- `jagerCanonicalFractionalIdeal k hH = 1` if and only if `PF(H) = {f(H)}`. -/
theorem jagerCanonicalFractionalIdeal_eq_one_iff (hH : H.IsNumericalSemigroup) :
    jagerCanonicalFractionalIdeal k hH = 1 ↔ H.pseudoFrobeniusSet = {H.numericalFrobenius} := by
  rw [← jagerCanonicalSubmodule_eq_one_iff (R := k) hH]
  refine ⟨fun hEq ↦ le_antisymm (fun g hg ↦ ?_)
    (Submodule.one_le.mpr (one_mem_jagerCanonicalSubmodule hH)),
    fun h1 ↦ le_antisymm (fun z hz ↦ ?_) (one_le_jagerCanonicalFractionalIdeal hH)⟩
  · have hz : powerSeriesToFractionRing k hH g ∈
        (1 : FractionalIdeal (SemigroupRing k H)⁰ (FractionRing (SemigroupRing k H))) :=
      hEq ▸ (mem_jagerCanonicalFractionalIdeal_iff hH).mpr ⟨g, hg, rfl⟩
    obtain ⟨r, hr⟩ := (FractionalIdeal.mem_one_iff (SemigroupRing k H)⁰).mp hz
    have hgr : g = r.val := powerSeriesToFractionRing_injective hH
      (hr.symm.trans (powerSeriesToFractionRing_coe hH r).symm)
    exact Submodule.mem_one.mpr ⟨r, hgr.symm⟩
  · obtain ⟨g, hg, rfl⟩ := (mem_jagerCanonicalFractionalIdeal_iff hH).mp hz
    rw [h1, Submodule.mem_one] at hg
    obtain ⟨r, rfl⟩ := hg
    exact (FractionalIdeal.mem_one_iff _).mpr ⟨r, (powerSeriesToFractionRing_coe hH r).symm⟩

private lemma exists_powerSeries_of_mem_colon_maximalIdeal
    (hH : H.IsNumericalSemigroup) (hne : H ≠ ⊤)
    {hM : PaperLib.FractionalIdeal.IsRegular
      (IsLocalRing.maximalIdeal (SemigroupRing k H) :
        FractionalIdeal (SemigroupRing k H)⁰ (FractionRing (SemigroupRing k H)))}
    {z : FractionRing (SemigroupRing k H)}
    (hz : z ∈ PaperLib.FractionalIdeal.colon (jagerCanonicalFractionalIdeal k hH)
      (IsLocalRing.maximalIdeal (SemigroupRing k H) :
        FractionalIdeal (SemigroupRing k H)⁰ (FractionRing (SemigroupRing k H))) hM) :
    ∃ g : k⟦X⟧, powerSeriesToFractionRing k hH g = z ∧
      ∀ n : ℕ, n ≠ H.numericalFrobenius.toNat → coeff n g ≠ 0 →
        ¬ H.memInt (H.numericalFrobenius - (n : ℤ)) := by
  have hf1 : 1 ≤ H.numericalFrobenius := hH.one_le_numericalFrobenius_of_ne_top hne
  set fℕ := H.numericalFrobenius.toNat
  have hfℕ_eq : (fℕ : ℤ) = H.numericalFrobenius := Int.toNat_of_nonneg (by omega)
  have hfℕ_cond : fℕ + 1 = H.numericalConductor := by have := H.numericalFrobenius_add_one; omega
  have hzero_memInt : H.memInt 0 := AddSubmonoid.memInt_iff.mpr ⟨le_rfl, H.zero_mem⟩
  have hex_g : ∃ g : k⟦X⟧, powerSeriesToFractionRing k hH g = z := by
    rcases eq_or_ne z 0 with rfl | hz0
    · exact ⟨0, map_zero _⟩
    · obtain ⟨a, b, rfl⟩ := IsLocalization.exists_mk'_eq (SemigroupRing k H)⁰ z
      have ha0 : a.val ≠ 0 := fun ha ↦
        hz0 (by rw [show a = 0 from SemigroupRing.ext ha, IsLocalization.mk'_zero])
      have hb0 : b.1.val ≠ 0 := fun hb ↦ nonZeroDivisors.coe_ne_zero b (SemigroupRing.ext hb)
      set na := a.val.order.toNat; set nb := b.1.val.order.toNat
      set ua := a.val.divXPowOrder; set ub := b.1.val.divXPowOrder
      have hua_unit : IsUnit ua := isUnit_iff_constantCoeff.mpr
        (isUnit_iff_ne_zero.mpr (constantCoeff_divXPowOrder_eq_zero_iff.not.mpr ha0))
      obtain ⟨vb, hvb⟩ := isUnit_iff_constantCoeff.mpr
        (isUnit_iff_ne_zero.mpr (constantCoeff_divXPowOrder_eq_zero_iff.not.mpr hb0))
      let vbi : k⟦X⟧ := (vb⁻¹ : k⟦X⟧ˣ).1
      have hub_inv : ub * vbi = 1 := by dsimp [ub, vbi]; rw [← hvb, Units.mul_inv]
      have hinv_ub : vbi * ub = 1 := by dsimp [ub, vbi]; rw [← hvb, Units.inv_mul]
      by_cases hle : nb ≤ na
      · let g : k⟦X⟧ := X ^ (na - nb) * (ua * vbi)
        have hbg : b.1.val * g = a.val := by
          calc b.1.val * g = (X ^ nb * ub) * (X ^ (na - nb) * (ua * vbi)) := by
                  rw [X_pow_order_mul_divXPowOrder]
            _ = (X ^ nb * X ^ (na - nb)) * ua * (ub * vbi) := by ring
            _ = a.val := by
              rw [← pow_add, Nat.add_sub_of_le hle, hub_inv, mul_one, X_pow_order_mul_divXPowOrder]
        refine ⟨g, (IsLocalization.map_units (FractionRing (SemigroupRing k H)) b).mul_left_cancel
          ?_⟩
        rw [IsLocalization.mk'_spec', ← powerSeriesToFractionRing_coe hH b.1, ← map_mul, hbg,
          powerSeriesToFractionRing_coe]
      · exfalso; set d := fℕ + (nb - na)
        let rd : SemigroupRing k H := ⟨X ^ d, X_pow_mem_semigroupSubalgebra
          (AddSubmonoid.mem_of_numericalConductor_le hH (by omega))⟩
        have hrd_max : rd ∈ IsLocalRing.maximalIdeal (SemigroupRing k H) := by
          rw [mem_maximalIdeal_semigroupRing_iff, ← coeff_zero_eq_constantCoeff, coeff_X_pow]
          simp [show (0 : ℕ) ≠ d by omega]
        obtain ⟨w, hwJ, hw_eq⟩ := (mem_jagerCanonicalFractionalIdeal_iff hH).mp
          (hz _ (FractionalIdeal.mem_coeIdeal_of_mem _ hrd_max))
        have hps_eq : a.val * X ^ d = b.1.val * w := (powerSeriesToFractionRing_injective hH <| by
          rw [map_mul, hw_eq, powerSeriesToFractionRing_coe hH b.1, map_mul,
            powerSeriesToFractionRing_coe hH a, powerSeriesToFractionRing_coe hH rd,
            ← mul_assoc, IsLocalization.mk'_spec']).symm
        have hpow_eq : X ^ nb * (X ^ fℕ * ua) = X ^ nb * (ub * w) := by
          calc X ^ nb * (X ^ fℕ * ua)
              = X ^ (na + d) * ua := by rw [← mul_assoc, ← pow_add]; congr 2; omega
            _ = a.val * X ^ d := by rw [pow_add, mul_right_comm, X_pow_order_mul_divXPowOrder]
            _ = X ^ nb * (ub * w) := by
              rw [hps_eq, ← mul_assoc]; exact congrArg (· * w) X_pow_order_mul_divXPowOrder.symm
        have hw_form : w = X ^ fℕ * (vbi * ua) := by
          calc w = (vbi * ub) * w := by rw [hinv_ub, one_mul]
            _ = X ^ fℕ * (vbi * ua) := by rw [mul_assoc, ← X_pow_mul_cancel hpow_eq]; ring
        have hcf_ne : coeff fℕ w ≠ 0 := by
          rw [hw_form, coeff_X_pow_mul', ite_eq_left le_rfl, Nat.sub_self,
            coeff_zero_eq_constantCoeff]
          exact (((vb⁻¹ : k⟦X⟧ˣ).isUnit.mul hua_unit).map constantCoeff).ne_zero
        exact hwJ fℕ hcf_ne (by rw [hfℕ_eq, sub_self]; exact hzero_memInt)
  obtain ⟨g, rfl⟩ := hex_g; refine ⟨g, rfl, fun n hnf hcf hmem ↦ ?_⟩
  rw [AddSubmonoid.memInt_iff] at hmem; set h := (H.numericalFrobenius - (n : ℤ)).toNat
  let rh : SemigroupRing k H := ⟨X ^ h, X_pow_mem_semigroupSubalgebra hmem.2⟩
  have hrh_max : rh ∈ IsLocalRing.maximalIdeal (SemigroupRing k H) := by
    rw [mem_maximalIdeal_semigroupRing_iff, ← coeff_zero_eq_constantCoeff, coeff_X_pow]
    simp [show (0 : ℕ) ≠ h by omega]
  obtain ⟨w, hwJ, hw_eq⟩ := (mem_jagerCanonicalFractionalIdeal_iff hH).mp
    (hz _ (FractionalIdeal.mem_coeIdeal_of_mem _ hrh_max))
  have hgw : g * X ^ h = w := powerSeriesToFractionRing_injective hH <| by
    rw [map_mul, powerSeriesToFractionRing_coe hH rh, hw_eq]
  have hcf_w : coeff fℕ w ≠ 0 := by rwa [← hgw, show fℕ = n + h by omega, coeff_mul_X_pow]
  exact hwJ fℕ hcf_w (by rw [hfℕ_eq, sub_self]; exact hzero_memInt)

private lemma powerSeriesToFractionRing_X_pow_frobenius_mem_colon (hH : H.IsNumericalSemigroup)
    (hne : H ≠ ⊤)
    {hM : PaperLib.FractionalIdeal.IsRegular
      (IsLocalRing.maximalIdeal (SemigroupRing k H) :
        FractionalIdeal (SemigroupRing k H)⁰ (FractionRing (SemigroupRing k H)))} :
    powerSeriesToFractionRing k hH (X ^ H.numericalFrobenius.toNat) ∈
      PaperLib.FractionalIdeal.colon (jagerCanonicalFractionalIdeal k hH)
        (IsLocalRing.maximalIdeal (SemigroupRing k H) :
          FractionalIdeal (SemigroupRing k H)⁰ (FractionRing (SemigroupRing k H))) hM := by
  have hf1 : 1 ≤ H.numericalFrobenius := hH.one_le_numericalFrobenius_of_ne_top hne
  set fℕ := H.numericalFrobenius.toNat
  have hfℕ_eq : (fℕ : ℤ) = H.numericalFrobenius := Int.toNat_of_nonneg (by omega)
  intro y hy; obtain ⟨r, hr, rfl⟩ := (FractionalIdeal.mem_coeIdeal (SemigroupRing k H)⁰).mp hy
  refine (mem_jagerCanonicalFractionalIdeal_iff hH).mpr
    ⟨X ^ fℕ * r.val, fun n hn ↦ ?_, by rw [map_mul, powerSeriesToFractionRing_coe]⟩
  rw [coeff_X_pow_mul'] at hn
  have hle : fℕ ≤ n := by by_contra hlt; rw [ite_eq_right hlt] at hn; exact hn rfl
  rw [ite_eq_left hle] at hn
  have hne0 : n - fℕ ≠ 0 := fun h0 ↦ hn <| by
    rw [h0, coeff_zero_eq_constantCoeff, mem_maximalIdeal_semigroupRing_iff.mp hr]
  exact AddSubmonoid.not_memInt_of_neg (by omega)

variable (k)

/-- **Jäger's canonical ideal theorem**: over any field `k` and numerical semigroup `H`,
`jagerCanonicalFractionalIdeal k hH` is a canonical fractional ideal of `SemigroupRing k H`. -/
theorem isCanonical_jagerCanonicalFractionalIdeal (hH : H.IsNumericalSemigroup) :
    PaperLib.FractionalIdeal.IsCanonical (jagerCanonicalFractionalIdeal k hH) := by
  have : IsNoetherianRing (SemigroupRing k H) := isNoetherianRing_semigroupRing hH
  have : TauCeti.Ring.IsCohenMacaulay (SemigroupRing k H) := isCohenMacaulay_semigroupRing k hH
  have hdim := ringKrullDim_semigroupRing k hH; rcases eq_or_ne H ⊤ with rfl | hne
  · rw [(jagerCanonicalFractionalIdeal_eq_one_iff AddSubmonoid.isNumericalSemigroup_top).mpr
      (by simp)]
    have : IsPrincipalIdealRing (SemigroupRing k ⊤) := IsPrincipalIdealRing.of_surjective
      (semigroupRingEquivTop k).symm.toRingHom (semigroupRingEquivTop k).symm.surjective
    have : TauCeti.IsIwanagaGorenstein (SemigroupRing k ⊤) :=
      TauCeti.IsIwanagaGorenstein.of_isPrincipalIdealRing (SemigroupRing k ⊤)
    exact (PaperLib.FractionalIdeal.isCanonical_one_iff_isIwanagaGorenstein hdim).mpr inferInstance
  · set J := jagerCanonicalFractionalIdeal k hH
    have hJ : PaperLib.FractionalIdeal.IsRegular J := isRegular_jagerCanonicalFractionalIdeal hH
    have hM := PaperLib.FractionalIdeal.isRegular_maximalIdeal_of_isCohenMacaulay
      (Q := FractionRing (SemigroupRing k H)) hdim
    rw [PaperLib.FractionalIdeal.isCanonical_iff_length_colon_maximalIdeal_eq_one hdim hJ hM,
      Module.length_eq_one_iff]
    set A : Submodule (SemigroupRing k H) (FractionRing (SemigroupRing k H)) := ↑J
    set B : Submodule (SemigroupRing k H) (FractionRing (SemigroupRing k H)) :=
      ↑(PaperLib.FractionalIdeal.colon J (IsLocalRing.maximalIdeal (SemigroupRing k H) :
        FractionalIdeal (SemigroupRing k H)⁰ (FractionRing (SemigroupRing k H))) hM)
    have hf1 : 1 ≤ H.numericalFrobenius := hH.one_le_numericalFrobenius_of_ne_top hne
    set fℕ := H.numericalFrobenius.toNat
    have hfℕ_eq : (fℕ : ℤ) = H.numericalFrobenius := Int.toNat_of_nonneg (by omega)
    let zf := powerSeriesToFractionRing k hH (X ^ fℕ)
    have hzf_B : zf ∈ B := powerSeriesToFractionRing_X_pow_frobenius_mem_colon hH hne
    have hzf_not_A : zf ∉ A := fun hzA ↦ by
      obtain ⟨g, hgJ, hg_eq⟩ := (mem_jagerCanonicalFractionalIdeal_iff hH).mp hzA
      have hgX : g = X ^ fℕ := powerSeriesToFractionRing_injective hH hg_eq
      exact hgJ fℕ (by rw [hgX, coeff_X_pow_self]; exact one_ne_zero)
        (by rw [hfℕ_eq, sub_self]; exact AddSubmonoid.memInt_iff.mpr ⟨le_rfl, H.zero_mem⟩)
    have hAB_le : A ≤ B := fun x hx y hy ↦ by
      obtain ⟨r, _, rfl⟩ := (FractionalIdeal.mem_coeIdeal (SemigroupRing k H)⁰).mp hy
      rw [mul_comm, ← Algebra.smul_def]; exact A.smul_mem r hx
    have hdecomp : ∀ x ∈ B, ∃ g₀ ∈ jagerCanonicalSubmodule k H, ∃ c : k,
        x = powerSeriesToFractionRing k hH g₀ + algebraMap k (SemigroupRing k H) c • zf :=
      fun x hxB ↦ by
        obtain ⟨g, rfl, hg⟩ := exists_powerSeries_of_mem_colon_maximalIdeal hH hne hxB
        let g₀ : k⟦X⟧ := g - C (coeff fℕ g) * X ^ fℕ
        have hg₀ : g₀ ∈ jagerCanonicalSubmodule k H := fun n hn ↦ by
          rcases eq_or_ne n fℕ with rfl | hnf
          · exact absurd (by simp [g₀]) hn
          · exact hg n hnf (by simpa [g₀, coeff_C_mul_X_pow, hnf] using hn)
        refine ⟨g₀, hg₀, coeff fℕ g, ?_⟩
        rw [Algebra.smul_def, ← powerSeriesToFractionRing_coe hH
            (algebraMap k (SemigroupRing k H) (coeff fℕ g)), ← map_mul, ← map_add]
        congr 1; simp [g₀]
    have hcov : A.comap B.subtype ⋖ (⊤ : Submodule (SemigroupRing k H) ↥B) := by
      refine ⟨lt_top_iff_ne_top.mpr fun htop ↦ hzf_not_A
        (show (⟨zf, hzf_B⟩ : ↥B) ∈ A.comap B.subtype by rw [htop]; trivial),
        fun N hAN hNtop ↦ hNtop.ne (eq_top_iff.mpr fun y _ ↦ ?_)⟩
      have ⟨x, hxN, hx_not_A⟩ : ∃ x ∈ N, x.1 ∉ A := by
        by_contra! hallA; exact hAN.ne (le_antisymm hAN.le hallA)
      obtain ⟨g₀, hg₀, c, hxeq⟩ := hdecomp x.1 x.2
      have hc0 : c ≠ 0 := fun h0 ↦ hx_not_A <| by
        rw [hxeq, h0, map_zero, zero_smul, add_zero]
        exact (mem_jagerCanonicalFractionalIdeal_iff hH).mpr ⟨g₀, hg₀, rfl⟩
      have hg₀_A : powerSeriesToFractionRing k hH g₀ ∈ A :=
        (mem_jagerCanonicalFractionalIdeal_iff hH).mpr ⟨g₀, hg₀, rfl⟩
      have hg₀_N : (⟨powerSeriesToFractionRing k hH g₀, hAB_le hg₀_A⟩ : ↥B) ∈ N := hAN.le hg₀_A
      have hczf_N : algebraMap k (SemigroupRing k H) c • (⟨zf, hzf_B⟩ : ↥B) ∈ N := by
        convert N.sub_mem hxN hg₀_N using 1
        ext1; change _ • zf = x.1 - _; rw [hxeq, add_sub_cancel_left]
      have hzf_N : (⟨zf, hzf_B⟩ : ↥B) ∈ N := by
        simpa [← mul_smul, ← map_mul, inv_mul_cancel₀ hc0] using
          N.smul_mem (algebraMap k (SemigroupRing k H) c⁻¹) hczf_N
      obtain ⟨h₀, hh₀, d, hyeq⟩ := hdecomp y.1 y.2
      have hh₀_A : powerSeriesToFractionRing k hH h₀ ∈ A :=
        (mem_jagerCanonicalFractionalIdeal_iff hH).mpr ⟨h₀, hh₀, rfl⟩
      have hh₀_N : (⟨powerSeriesToFractionRing k hH h₀, hAB_le hh₀_A⟩ : ↥B) ∈ N := hAN.le hh₀_A
      convert N.add_mem hh₀_N (N.smul_mem (algebraMap k (SemigroupRing k H) d) hzf_N) using 1
      ext1; exact hyeq
    exact (Submodule.Quotient.equiv _ _ (Submodule.topEquiv (R := SemigroupRing k H) (M := ↥B))
      (by ext x; simp)).isSimpleModule_iff.mp
      ((covBy_iff_quot_is_simple (le_top : A.comap B.subtype ≤ ⊤)).mp hcov)

/-- **Kunz's Gorenstein criterion**: over a field `k` and numerical semigroup `H`,
`SemigroupRing k H` is Gorenstein if and only if `H` is symmetric (`PF(H) = {f(H)}`). -/
theorem isIwanagaGorenstein_semigroupRing_iff (hH : H.IsNumericalSemigroup) :
    TauCeti.IsIwanagaGorenstein (SemigroupRing k H) ↔
      H.pseudoFrobeniusSet = {H.numericalFrobenius} := by
  have : IsNoetherianRing (SemigroupRing k H) := isNoetherianRing_semigroupRing hH
  have : TauCeti.Ring.IsCohenMacaulay (SemigroupRing k H) := isCohenMacaulay_semigroupRing k hH
  have hdim := ringKrullDim_semigroupRing k hH
  rw [← PaperLib.FractionalIdeal.isCanonical_one_iff_isIwanagaGorenstein
      (Q := FractionRing (SemigroupRing k H)) hdim,
    ← jagerCanonicalFractionalIdeal_eq_one_iff (k := k) hH]
  refine ⟨fun h1 ↦ ?_, fun hEq ↦ hEq ▸ isCanonical_jagerCanonicalFractionalIdeal k hH⟩
  obtain ⟨u, hu⟩ := h1.exists_unit_mul_eq hdim (isCanonical_jagerCanonicalFractionalIdeal k hH)
  rw [mul_one] at hu
  obtain ⟨r, hr⟩ := (FractionalIdeal.mem_spanSingleton _).mp
    (hu ▸ one_le_jagerCanonicalFractionalIdeal hH (FractionalIdeal.one_mem_one _))
  obtain ⟨g, _, hgu⟩ := (mem_jagerCanonicalFractionalIdeal_iff hH).mp
    (hu.symm ▸ FractionalIdeal.mem_spanSingleton_self _ (u : FractionRing (SemigroupRing k H)))
  have hrg1 : r.val * g = 1 := powerSeriesToFractionRing_injective hH <| by
    rw [map_mul, powerSeriesToFractionRing_coe hH r, hgu, ← Algebra.smul_def, hr, map_one]
  obtain ⟨ur, rfl⟩ : IsUnit r := isUnit_semigroupRing_iff.mpr fun h0 ↦
    (one_ne_zero (α := k)) (by simpa [h0] using congrArg constantCoeff hrg1.symm)
  rw [hu]
  refine le_antisymm (FractionalIdeal.spanSingleton_le_iff_mem.mpr ?_) fun z hz ↦ ?_
  · refine (FractionalIdeal.mem_one_iff _).mpr ⟨↑ur⁻¹, ?_⟩
    apply (IsLocalization.map_units (FractionRing (SemigroupRing k H))
      ⟨ur.1, ur.isUnit.mem_nonZeroDivisors⟩).mul_left_cancel
    rw [← map_mul, Units.mul_inv, map_one, ← Algebra.smul_def, hr]
  · obtain ⟨s, rfl⟩ := (FractionalIdeal.mem_one_iff _).mp hz
    exact (FractionalIdeal.mem_spanSingleton _).mpr
      ⟨s * ur.1, by rw [mul_smul, hr, Algebra.smul_def, mul_one]⟩

end OverField
end JagerCanonicalIdeal

/-! ### 7. Concrete Witnesses on `⟨2, 3⟩` and `⟨3, 4, 5⟩` over `ℚ` -/
section ConcreteWitnesses

/-- The cusp ring `ℚ⟦X^2, X^3⟧` is not a regular local ring. -/
theorem not_isRegularLocalRing_closure_two_three :
    ¬ IsRegularLocalRing (SemigroupRing ℚ (AddSubmonoid.closure ({2, 3} : Set ℕ))) := by
  rw [isRegularLocalRing_semigroupRing_iff ℚ AddSubmonoid.isNumericalSemigroup_closure_two_three]
  exact fun htop ↦ by have := (AddSubmonoid.mem_closure_two_three_iff 1).mp (htop ▸ trivial); omega

/-- The cusp ring `ℚ⟦X^2, X^3⟧` has Krull dimension `1`. -/
theorem ringKrullDim_closure_two_three :
    ringKrullDim (SemigroupRing ℚ (AddSubmonoid.closure ({2, 3} : Set ℕ))) = 1 :=
  ringKrullDim_semigroupRing ℚ AddSubmonoid.isNumericalSemigroup_closure_two_three

/-- The cusp ring `ℚ⟦X^2, X^3⟧` is analytically reduced. -/
theorem isAnalyticallyReduced_closure_two_three :
    IsLocalRing.IsAnalyticallyReduced
      (SemigroupRing ℚ (AddSubmonoid.closure ({2, 3} : Set ℕ))) :=
  isAnalyticallyReduced_semigroupRing ℚ AddSubmonoid.isNumericalSemigroup_closure_two_three

/-- Jäger's canonical fractional ideal of the cusp ring `ℚ⟦X^2, X^3⟧` equals `1`. -/
theorem jagerCanonicalFractionalIdeal_closure_two_three :
    jagerCanonicalFractionalIdeal ℚ AddSubmonoid.isNumericalSemigroup_closure_two_three = 1 := by
  rw [jagerCanonicalFractionalIdeal_eq_one_iff, AddSubmonoid.pseudoFrobeniusSet_closure_two_three,
    AddSubmonoid.numericalFrobenius_closure_two_three]

/-- The cusp ring `ℚ⟦X^2, X^3⟧` is Gorenstein (`TauCeti.IsIwanagaGorenstein`). -/
theorem isIwanagaGorenstein_closure_two_three :
    TauCeti.IsIwanagaGorenstein (SemigroupRing ℚ (AddSubmonoid.closure ({2, 3} : Set ℕ))) := by
  rw [isIwanagaGorenstein_semigroupRing_iff ℚ AddSubmonoid.isNumericalSemigroup_closure_two_three,
    AddSubmonoid.pseudoFrobeniusSet_closure_two_three,
    AddSubmonoid.numericalFrobenius_closure_two_three]

/-- For `ℚ⟦X^3, X^4, X^5⟧`, the conductor coincides with the maximal ideal. -/
theorem conductor_closure_three_four_five_eq_maximalIdeal :
    TauCeti.Algebra.conductor (SemigroupRing ℚ (AddSubmonoid.closure ({3, 4, 5} : Set ℕ)))
        ↥(integralClosure (SemigroupRing ℚ (AddSubmonoid.closure ({3, 4, 5} : Set ℕ)))
          (FractionRing (SemigroupRing ℚ (AddSubmonoid.closure ({3, 4, 5} : Set ℕ))))) =
      IsLocalRing.maximalIdeal (SemigroupRing ℚ (AddSubmonoid.closure ({3, 4, 5} : Set ℕ))) := by
  rw [conductor_eq_maximalIdeal_iff AddSubmonoid.isNumericalSemigroup_closure_three_four_five]
  refine ⟨fun htop ↦ by
    have := (AddSubmonoid.mem_closure_three_four_five_iff 1).mp (htop ▸ trivial : 1 ∈ _); omega,
    fun n hn0 hnc ↦ ?_⟩
  rw [AddSubmonoid.numericalConductor_closure_three_four_five] at hnc
  rw [AddSubmonoid.mem_closure_three_four_five_iff]; omega

/-- The semigroup ring `ℚ⟦X^3, X^4, X^5⟧` is Cohen–Macaulay of minimal multiplicity `3`, yet not
Gorenstein. -/
theorem not_isIwanagaGorenstein_closure_three_four_five :
    ¬ TauCeti.IsIwanagaGorenstein
      (SemigroupRing ℚ (AddSubmonoid.closure ({3, 4, 5} : Set ℕ))) := by
  rw [isIwanagaGorenstein_semigroupRing_iff ℚ
      AddSubmonoid.isNumericalSemigroup_closure_three_four_five,
    AddSubmonoid.pseudoFrobeniusSet_closure_three_four_five,
    AddSubmonoid.numericalFrobenius_closure_three_four_five]
  intro hEq; have h1 : (1 : ℤ) ∈ ({2} : Set ℤ) := hEq ▸ Set.mem_insert 1 {2}; norm_num at h1

end ConcreteWitnesses
end PowerSeries
end
end
