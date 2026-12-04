module

public import Mathlib.RingTheory.DiscreteValuationRing.Basic
public import Mathlib.RingTheory.Localization.FractionRing
public import Mathlib.RingTheory.Localization.AtPrime.Basic
public import Mathlib.RingTheory.TensorProduct.Basic
public import Mathlib.RingTheory.Valuation.ValuationSubring
public import PaperLib.NumberTheory.GaloisRepresentation.ModularNewform.CastelnuovoCorrespondence
public import PaperLib.NumberTheory.GaloisRepresentation.ModularNewform.HeckeCorrRepresentation
public import TauCeti.FieldTheory.FunctionField.Divisor.Principal
public import TauCeti.FieldTheory.FunctionField.Place.Existence

import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.Nakayama
import Mathlib.Tactic.Ring

/-!
# Gauss-Valuation Divisor Reduction and Correspondence Specialization

This module develops DVR Gauss-valuation normalization and correspondence reduction under standard
Lean axioms:

1. **DVR Gauss-valuation normalization and principal divisor reduction**: for a discrete valuation
   ring `W` with uniformizer `ϖ`, fraction field `K`, residue field `κ`, and an integral
   `W`-algebra `A` in which `π = algebraMap W A ϖ` generates a separated prime ideal `𝔓 = (π)`,
   we construct the Gauss valuation `gaussVal : F_Kˣ →* Multiplicative ℤ`, the integer Gauss
   valuation `gaussValInt`, the normalization `gaussNormalize H = π ^ (-gaussValInt H) * H`,
   the Gauss valuation subring `gaussRing : ValuationSubring F_K`, and the reduction homomorphism
   `gaussReduce : F_Kˣ →* F_κˣ` (`F_K = Frac(A)`, `F_κ = Frac(A ⧸ 𝔓)`). We prove
   `reduction_principal_of_dvr_principal` (`red (div H) = div (gaussReduce H)`) and
   `fractionRingTensorFracEquiv` (`Frac(K ⊗[W] A) ≃ₐ[K] Frac(A)`).
2. **Picard specialization and correspondence reduction**: from a degree-preserving divisor
   reduction sending principal divisors to principal divisors, we construct
   `redPicZero : Pic⁰(F_K) →+ Pic⁰(F_κ)`, prove surjectivity from degree-`1` place lifting
   (`redPicZero_surjective_of_place_lift`), deduce correspondence vanishing reduction
   (`redCorr_eq_zero_of_charZero_eq_zero`) and the canonical reduction ring homomorphism
   `redCorrRingHom`, and bridge directly into
   `HeckeCorrRepresentation.ringHom_fullHeckeAlgebraInt_of_commuting_faithful`
   (`ringHom_fullHeckeAlgebraInt_of_dvr_reduction`).

## References

* M. Deuring, *Reduktion algebraischer Funktionenkörper nach Primdivisoren des Konstantenkörpers*,
  Math. Z. **47** (1942), 643–654.
* H. Stichtenoth, *Algebraic Function Fields and Codes*, 2nd ed., Graduate Texts in Mathematics
  **254**, Springer (2009), §1.1, §3.1, and §3.6.
* W. Fulton, *Intersection Theory*, 2nd ed., Springer (1998), §20.3.
-/

public section

open AlgebraicGeometry TauCeti TauCeti.AlgebraicGeometry
open PaperLib.GaloisRepresentation.ModularNewform.CastelnuovoCorrespondence
open PaperLib.GaloisRepresentation.ModularNewform.HeckeCorrRepresentation
open scoped IntermediateField TensorProduct

namespace PaperLib.GaloisRepresentation.ModularNewform.GaussDivisorReduction

/-! ### 1. DVR Gauss Valuation, Normalization, and Reduction Homomorphism -/

section GaussValuation

/-- In any Noetherian integral domain `A`, every proper nonzero principal ideal `(π)` is
`π`-adically separated (`∀ a ≠ 0, ∃ n, ¬ π ^ (n + 1) ∣ a`). -/
theorem gauss_separated_of_isNoetherianRing {A : Type*} [CommRing A] [IsDomain A]
    [IsNoetherianRing A] {π : A} (hπ0 : π ≠ 0) (hπtop : Ideal.span ({π} : Set A) ≠ ⊤) :
    ∀ a : A, a ≠ 0 → ∃ n : ℕ, ¬ π ^ (n + 1) ∣ a := by
  intro a ha
  by_contra h
  push Not at h
  let I : Ideal A := ⨅ n : ℕ, Ideal.span ({π ^ n} : Set A)
  have hI_le : I ≤ Ideal.span ({π} : Set A) • I := by
    intro x hx
    have hx_all : ∀ n : ℕ, π ^ n ∣ x := fun n ↦
      Ideal.mem_span_singleton.mp (Ideal.mem_iInf.mp hx n)
    obtain ⟨y, hy⟩ := hx_all 1
    rw [pow_one] at hy
    have hyI : y ∈ I := Ideal.mem_iInf.mpr fun n ↦ by
      obtain ⟨z, hz⟩ := hx_all (n + 1)
      rw [pow_succ', mul_assoc] at hz
      have hyeq : y = π ^ n * z := mul_left_cancel₀ hπ0 (hy.symm.trans hz)
      exact Ideal.mem_span_singleton.mpr ⟨z, hyeq⟩
    rw [hy]
    exact Ideal.mul_mem_mul (Ideal.mem_span_singleton_self π) hyI
  obtain ⟨r, hr_mem, hr_kill⟩ :=
    Submodule.exists_sub_one_mem_and_smul_eq_zero_of_fg_of_le_smul
      (Ideal.span ({π} : Set A)) I (IsNoetherian.noetherian I) hI_le
  have hr_ne : r ≠ 0 := by
    intro hr0
    rw [hr0, zero_sub, neg_mem_iff] at hr_mem
    exact hπtop (Ideal.eq_top_of_isUnit_mem _ hr_mem isUnit_one)
  have haI : a ∈ I := Ideal.mem_iInf.mpr fun n ↦ by
    cases n with
    | zero => rw [pow_zero, Ideal.span_singleton_one]; trivial
    | succ m => exact Ideal.mem_span_singleton.mpr (h m)
  exact (mul_ne_zero hr_ne ha) (hr_kill a haI)

/-- Non-negative Gauss valuation `v_π(a)` of a nonzero element `a : A` with respect to a
separated prime element `π : A`. -/
noncomputable def gaussValNat {A : Type*} [CommRing A] {π : A}
    (hsep : ∀ a : A, a ≠ 0 → ∃ n : ℕ, ¬ π ^ (n + 1) ∣ a) (a : A) (ha : a ≠ 0) : ℕ := by
  classical
  exact Nat.find (hsep a ha)

theorem pow_gaussValNat_dvd {A : Type*} [CommRing A] {π : A}
    (hsep : ∀ a : A, a ≠ 0 → ∃ n : ℕ, ¬ π ^ (n + 1) ∣ a) {a : A} (ha : a ≠ 0) :
    π ^ gaussValNat hsep a ha ∣ a := by
  classical
  cases h : gaussValNat hsep a ha with
  | zero => simp
  | succ m =>
    have hlt : m < gaussValNat hsep a ha := by omega
    have hnot := Nat.find_min (hsep a ha) hlt
    push Not at hnot
    exact hnot

theorem not_pow_succ_gaussValNat_dvd {A : Type*} [CommRing A] {π : A}
    (hsep : ∀ a : A, a ≠ 0 → ∃ n : ℕ, ¬ π ^ (n + 1) ∣ a) {a : A} (ha : a ≠ 0) :
    ¬ π ^ (gaussValNat hsep a ha + 1) ∣ a := by
  classical
  exact Nat.find_spec (hsep a ha)

/-- Unique prime-power factorization `a = π ^ (gaussValNat a) * u` with `u ∉ (π)`. -/
theorem exists_gauss_factor {A : Type*} [CommRing A] {π : A}
    (hsep : ∀ a : A, a ≠ 0 → ∃ n : ℕ, ¬ π ^ (n + 1) ∣ a) {a : A} (ha : a ≠ 0) :
    ∃ u : A, u ∉ Ideal.span ({π} : Set A) ∧ a = π ^ gaussValNat hsep a ha * u := by
  obtain ⟨u, hu⟩ := pow_gaussValNat_dvd hsep ha
  refine ⟨u, fun hmem ↦ ?_, hu⟩
  obtain ⟨v, hv⟩ := Ideal.mem_span_singleton.mp hmem
  exact not_pow_succ_gaussValNat_dvd hsep ha
    ⟨v, hu.trans (by rw [hv, pow_succ, mul_assoc])⟩

theorem gaussValNat_add_ge_min {A : Type*} [CommRing A] {π : A}
    (hsep : ∀ a : A, a ≠ 0 → ∃ n : ℕ, ¬ π ^ (n + 1) ∣ a)
    {a b : A} (ha : a ≠ 0) (hb : b ≠ 0) (hab : a + b ≠ 0) :
    min (gaussValNat hsep a ha) (gaussValNat hsep b hb) ≤ gaussValNat hsep (a + b) hab := by
  set m := min (gaussValNat hsep a ha) (gaussValNat hsep b hb)
  have hdvd : π ^ m ∣ a + b :=
    dvd_add (dvd_trans (pow_dvd_pow π (min_le_left _ _)) (pow_gaussValNat_dvd hsep ha))
      (dvd_trans (pow_dvd_pow π (min_le_right _ _)) (pow_gaussValNat_dvd hsep hb))
  by_contra hlt
  have hle : gaussValNat hsep (a + b) hab + 1 ≤ m := by omega
  exact not_pow_succ_gaussValNat_dvd hsep hab (dvd_trans (pow_dvd_pow π hle) hdvd)

variable {A : Type*} [CommRing A] [IsDomain A]

theorem gaussValNat_eq_of_eq_pow_mul {π : A} (hπ0 : π ≠ 0)
    (hsep : ∀ a : A, a ≠ 0 → ∃ n : ℕ, ¬ π ^ (n + 1) ∣ a)
    {a u : A} (ha : a ≠ 0) {n : ℕ} (hu : u ∉ Ideal.span ({π} : Set A))
    (heq : a = π ^ n * u) : gaussValNat hsep a ha = n := by
  have hdvd : π ^ n ∣ a := ⟨u, heq⟩
  have hndvd : ¬ π ^ (n + 1) ∣ a := by
    rintro ⟨v, hv⟩
    rw [heq, pow_succ, mul_assoc] at hv
    have hu' : u = π * v := mul_left_cancel₀ (pow_ne_zero n hπ0) hv
    exact hu (Ideal.mem_span_singleton.mpr ⟨v, hu'⟩)
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact not_pow_succ_gaussValNat_dvd hsep ha (dvd_trans (pow_dvd_pow π hlt) hdvd)
  · exact hndvd (dvd_trans (pow_dvd_pow π hgt) (pow_gaussValNat_dvd hsep ha))

theorem gaussValNat_eq_zero_iff {π : A} (hπ0 : π ≠ 0)
    (hsep : ∀ a : A, a ≠ 0 → ∃ n : ℕ, ¬ π ^ (n + 1) ∣ a) {a : A} (ha : a ≠ 0) :
    gaussValNat hsep a ha = 0 ↔ a ∉ Ideal.span ({π} : Set A) := by
  constructor
  · intro h0 hmem
    obtain ⟨v, hv⟩ := Ideal.mem_span_singleton.mp hmem
    have := not_pow_succ_gaussValNat_dvd hsep ha
    rw [h0, zero_add, pow_one] at this
    exact this ⟨v, hv⟩
  · intro hnot
    exact gaussValNat_eq_of_eq_pow_mul hπ0 hsep ha hnot (by simp)

theorem gaussValNat_mul {π : A} (hπ0 : π ≠ 0) (hP : (Ideal.span ({π} : Set A)).IsPrime)
    (hsep : ∀ a : A, a ≠ 0 → ∃ n : ℕ, ¬ π ^ (n + 1) ∣ a) {a b : A} (ha : a ≠ 0) (hb : b ≠ 0) :
    gaussValNat hsep (a * b) (mul_ne_zero ha hb) =
      gaussValNat hsep a ha + gaussValNat hsep b hb := by
  obtain ⟨u, hu, heqa⟩ := exists_gauss_factor hsep ha
  obtain ⟨v, hv, heqb⟩ := exists_gauss_factor hsep hb
  have huv : u * v ∉ Ideal.span ({π} : Set A) := fun h ↦ (hP.mem_or_mem h).elim hu hv
  refine gaussValNat_eq_of_eq_pow_mul hπ0 hsep (mul_ne_zero ha hb) huv ?_
  calc
    a * b = (π ^ gaussValNat hsep a ha * u) * (π ^ gaussValNat hsep b hb * v) := by
      conv_lhs => rw [heqa, heqb]
    _ = π ^ (gaussValNat hsep a ha + gaussValNat hsep b hb) * (u * v) := by
      rw [pow_add]; ring

theorem gaussValNat_self {π : A} (hπ0 : π ≠ 0) (hP : (Ideal.span ({π} : Set A)).IsPrime)
    (hsep : ∀ a : A, a ≠ 0 → ∃ n : ℕ, ¬ π ^ (n + 1) ∣ a) :
    gaussValNat hsep π hπ0 = 1 :=
  gaussValNat_eq_of_eq_pow_mul hπ0 hsep hπ0
    (fun h1 ↦ hP.ne_top (Ideal.eq_top_of_isUnit_mem _ h1 isUnit_one)) (by simp)

/-- Gauss valuation `gaussVal : F_Kˣ →* Multiplicative ℤ` on the fraction field `F_K` of `A`. -/
noncomputable def gaussVal (F_K : Type*) [Field F_K] [Algebra A F_K] [IsFractionRing A F_K]
    {π : A} (hπ0 : π ≠ 0) (hP : (Ideal.span ({π} : Set A)).IsPrime)
    (hsep : ∀ a : A, a ≠ 0 → ∃ n : ℕ, ¬ π ^ (n + 1) ∣ a) : F_Kˣ →* Multiplicative ℤ where
  toFun H :=
    let p := IsLocalization.surj (nonZeroDivisors A) (H : F_K)
    have hb : p.choose.2.1 ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp p.choose.2.2
    have ha : p.choose.1 ≠ 0 := fun ha0 ↦ by
      have hspec := p.choose_spec
      rw [ha0, map_zero] at hspec
      have hH0 : (H : F_K) = 0 := (mul_eq_zero.mp hspec).resolve_right
        ((map_ne_zero_iff (algebraMap A F_K) (IsFractionRing.injective A F_K)).mpr hb)
      exact H.ne_zero hH0
    Multiplicative.ofAdd
      ((gaussValNat hsep p.choose.1 ha : ℤ) - (gaussValNat hsep p.choose.2.1 hb : ℤ))
  map_one' := by
    dsimp only
    set p := IsLocalization.surj (nonZeroDivisors A) ((1 : F_Kˣ) : F_K)
    have hspec : algebraMap A F_K p.choose.2.1 = algebraMap A F_K p.choose.1 := by
      simpa using p.choose_spec
    have heq : p.choose.2.1 = p.choose.1 := IsFractionRing.injective A F_K hspec
    have hb : p.choose.2.1 ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp p.choose.2.2
    have ha : p.choose.1 ≠ 0 := heq ▸ hb
    have hval : gaussValNat hsep p.choose.1 ha = gaussValNat hsep p.choose.2.1 hb := by
      congr 1; exact heq.symm
    change Multiplicative.ofAdd ((gaussValNat hsep p.choose.1 ha : ℤ) -
      (gaussValNat hsep p.choose.2.1 hb : ℤ)) = 1
    rw [hval, sub_self]; rfl
  map_mul' H₁ H₂ := by
    dsimp only
    set p₁ := IsLocalization.surj (nonZeroDivisors A) (H₁ : F_K)
    set p₂ := IsLocalization.surj (nonZeroDivisors A) (H₂ : F_K)
    set p₃ := IsLocalization.surj (nonZeroDivisors A) ((H₁ * H₂ : F_Kˣ) : F_K)
    have hb₁ : p₁.choose.2.1 ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp p₁.choose.2.2
    have hb₂ : p₂.choose.2.1 ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp p₂.choose.2.2
    have hb₃ : p₃.choose.2.1 ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp p₃.choose.2.2
    have ha₁ : p₁.choose.1 ≠ 0 := fun h0 ↦ H₁.ne_zero <| (mul_eq_zero.mp
      (by simpa [h0] using p₁.choose_spec)).resolve_right
      ((map_ne_zero_iff _ (IsFractionRing.injective A F_K)).mpr hb₁)
    have ha₂ : p₂.choose.1 ≠ 0 := fun h0 ↦ H₂.ne_zero <| (mul_eq_zero.mp
      (by simpa [h0] using p₂.choose_spec)).resolve_right
      ((map_ne_zero_iff _ (IsFractionRing.injective A F_K)).mpr hb₂)
    have ha₃ : p₃.choose.1 ≠ 0 := fun h0 ↦ (H₁ * H₂).ne_zero <| (mul_eq_zero.mp
      (by simpa [h0] using p₃.choose_spec)).resolve_right
      ((map_ne_zero_iff _ (IsFractionRing.injective A F_K)).mpr hb₃)
    have hcross : p₃.choose.1 * (p₁.choose.2.1 * p₂.choose.2.1) =
        p₃.choose.2.1 * (p₁.choose.1 * p₂.choose.1) := by
      apply IsFractionRing.injective A F_K
      simp only [map_mul]
      have h1 := p₁.choose_spec
      have h2 := p₂.choose_spec
      have h3 := p₃.choose_spec
      simp only [Units.val_mul] at h3
      rw [← h1, ← h2, ← h3]; ring
    have hv := congrArg (fun x : {y : A // y ≠ 0} ↦ gaussValNat hsep x.1 x.2)
      (Subtype.ext hcross :
        (⟨p₃.choose.1 * (p₁.choose.2.1 * p₂.choose.2.1),
            mul_ne_zero ha₃ (mul_ne_zero hb₁ hb₂)⟩ : {y : A // y ≠ 0}) =
        ⟨p₃.choose.2.1 * (p₁.choose.1 * p₂.choose.1),
            mul_ne_zero hb₃ (mul_ne_zero ha₁ ha₂)⟩)
    dsimp only at hv
    rw [gaussValNat_mul hπ0 hP hsep ha₃ (mul_ne_zero hb₁ hb₂),
      gaussValNat_mul hπ0 hP hsep hb₁ hb₂,
      gaussValNat_mul hπ0 hP hsep hb₃ (mul_ne_zero ha₁ ha₂),
      gaussValNat_mul hπ0 hP hsep ha₁ ha₂] at hv
    rw [← ofAdd_add]
    congr 1
    omega

/-- Integer-valued Gauss valuation `gaussValInt F_K hπ0 hP hsep H : ℤ`. -/
noncomputable def gaussValInt (F_K : Type*) [Field F_K] [Algebra A F_K] [IsFractionRing A F_K]
    {π : A} (hπ0 : π ≠ 0) (hP : (Ideal.span ({π} : Set A)).IsPrime)
    (hsep : ∀ a : A, a ≠ 0 → ∃ n : ℕ, ¬ π ^ (n + 1) ∣ a) (H : F_Kˣ) : ℤ :=
  Multiplicative.toAdd (gaussVal F_K hπ0 hP hsep H)

theorem gaussValInt_mul {F_K : Type*} [Field F_K] [Algebra A F_K] [IsFractionRing A F_K]
    {π : A} (hπ0 : π ≠ 0) (hP : (Ideal.span ({π} : Set A)).IsPrime)
    (hsep : ∀ a : A, a ≠ 0 → ∃ n : ℕ, ¬ π ^ (n + 1) ∣ a) (H₁ H₂ : F_Kˣ) :
    gaussValInt F_K hπ0 hP hsep (H₁ * H₂) =
      gaussValInt F_K hπ0 hP hsep H₁ + gaussValInt F_K hπ0 hP hsep H₂ := by
  simp [gaussValInt, map_mul]

@[simp]
theorem gaussValInt_one {F_K : Type*} [Field F_K] [Algebra A F_K] [IsFractionRing A F_K]
    {π : A} (hπ0 : π ≠ 0) (hP : (Ideal.span ({π} : Set A)).IsPrime)
    (hsep : ∀ a : A, a ≠ 0 → ∃ n : ℕ, ¬ π ^ (n + 1) ∣ a) :
    gaussValInt F_K hπ0 hP hsep 1 = 0 := by
  simp [gaussValInt]

theorem gaussValInt_inv {F_K : Type*} [Field F_K] [Algebra A F_K] [IsFractionRing A F_K]
    {π : A} (hπ0 : π ≠ 0) (hP : (Ideal.span ({π} : Set A)).IsPrime)
    (hsep : ∀ a : A, a ≠ 0 → ∃ n : ℕ, ¬ π ^ (n + 1) ∣ a) (H : F_Kˣ) :
    gaussValInt F_K hπ0 hP hsep H⁻¹ = -gaussValInt F_K hπ0 hP hsep H := by
  simp [gaussValInt]

theorem gaussValInt_zpow {F_K : Type*} [Field F_K] [Algebra A F_K] [IsFractionRing A F_K]
    {π : A} (hπ0 : π ≠ 0) (hP : (Ideal.span ({π} : Set A)).IsPrime)
    (hsep : ∀ a : A, a ≠ 0 → ∃ n : ℕ, ¬ π ^ (n + 1) ∣ a) (H : F_Kˣ) (n : ℤ) :
    gaussValInt F_K hπ0 hP hsep (H ^ n) = n * gaussValInt F_K hπ0 hP hsep H := by
  simp [gaussValInt]

theorem gaussValInt_eq_of_mul_algebraMap {F_K : Type*} [Field F_K] [Algebra A F_K]
    [IsFractionRing A F_K] {π : A} (hπ0 : π ≠ 0) (hP : (Ideal.span ({π} : Set A)).IsPrime)
    (hsep : ∀ a : A, a ≠ 0 → ∃ n : ℕ, ¬ π ^ (n + 1) ∣ a) (H : F_Kˣ) {a b : A}
    (ha : a ≠ 0) (hb : b ≠ 0)
    (hab : (H : F_K) * algebraMap A F_K b = algebraMap A F_K a) :
    gaussValInt F_K hπ0 hP hsep H = (gaussValNat hsep a ha : ℤ) - (gaussValNat hsep b hb : ℤ) := by
  unfold gaussValInt gaussVal
  simp only [MonoidHom.coe_mk, OneHom.coe_mk, toAdd_ofAdd]
  set p := IsLocalization.surj (nonZeroDivisors A) (H : F_K)
  have hb' : p.choose.2.1 ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp p.choose.2.2
  have ha' : p.choose.1 ≠ 0 := fun h0 ↦ H.ne_zero <| (mul_eq_zero.mp
    (by simpa [h0] using p.choose_spec)).resolve_right
    ((map_ne_zero_iff _ (IsFractionRing.injective A F_K)).mpr hb')
  have hcross : p.choose.1 * b = p.choose.2.1 * a := by
    apply IsFractionRing.injective A F_K
    simp only [map_mul]
    rw [← p.choose_spec, ← hab]; ring
  have hv := congrArg (fun x : {y : A // y ≠ 0} ↦ gaussValNat hsep x.1 x.2)
    (Subtype.ext hcross :
      (⟨p.choose.1 * b, mul_ne_zero ha' hb⟩ : {y : A // y ≠ 0}) =
      ⟨p.choose.2.1 * a, mul_ne_zero hb' ha⟩)
  dsimp only at hv
  rw [gaussValNat_mul hπ0 hP hsep ha' hb, gaussValNat_mul hπ0 hP hsep hb' ha] at hv
  omega

theorem gaussValInt_algebraMap {F_K : Type*} [Field F_K] [Algebra A F_K] [IsFractionRing A F_K]
    {π : A} (hπ0 : π ≠ 0) (hP : (Ideal.span ({π} : Set A)).IsPrime)
    (hsep : ∀ a : A, a ≠ 0 → ∃ n : ℕ, ¬ π ^ (n + 1) ∣ a) {a : A} (ha : a ≠ 0) :
    gaussValInt F_K hπ0 hP hsep
        (Units.mk0 (algebraMap A F_K a)
          ((map_ne_zero_iff _ (IsFractionRing.injective A F_K)).mpr ha)) =
      (gaussValNat hsep a ha : ℤ) := by
  have h1 := gaussValInt_eq_of_mul_algebraMap hπ0 hP hsep
    (Units.mk0 (algebraMap A F_K a)
      ((map_ne_zero_iff _ (IsFractionRing.injective A F_K)).mpr ha))
    ha one_ne_zero (by simp)
  have h0 : gaussValNat hsep (1 : A) one_ne_zero = 0 :=
    (gaussValNat_eq_zero_iff hπ0 hsep one_ne_zero).mpr
      (fun hmem ↦ hP.ne_top (Ideal.eq_top_of_isUnit_mem _ hmem isUnit_one))
  rw [h0, Nat.cast_zero, sub_zero] at h1
  exact h1

/-- **Gauss Valuation Subring** `gaussRing ⊆ F_K`: elements of non-negative Gauss valuation. -/
noncomputable def gaussRing (F_K : Type*) [Field F_K] [Algebra A F_K] [IsFractionRing A F_K]
    {π : A} (hπ0 : π ≠ 0) (hP : (Ideal.span ({π} : Set A)).IsPrime)
    (hsep : ∀ a : A, a ≠ 0 → ∃ n : ℕ, ¬ π ^ (n + 1) ∣ a) : ValuationSubring F_K where
  carrier := { x : F_K | ∀ hx : x ≠ 0, 0 ≤ gaussValInt F_K hπ0 hP hsep (Units.mk0 x hx) }
  one_mem' _ := by simp
  zero_mem' hx := absurd rfl hx
  mul_mem' {x y} hx hy hxy := by
    have hx0 : x ≠ 0 := left_ne_zero_of_mul hxy
    have hy0 : y ≠ 0 := right_ne_zero_of_mul hxy
    have hmul : Units.mk0 (x * y) hxy = Units.mk0 x hx0 * Units.mk0 y hy0 := Units.ext rfl
    rw [hmul, gaussValInt_mul]
    exact add_nonneg (hx hx0) (hy hy0)
  neg_mem' {x} hx hnx := by
    have hx0 : x ≠ 0 := neg_ne_zero.mp hnx
    have hneg : Units.mk0 (-x) hnx = (-1 : F_Kˣ) * Units.mk0 x hx0 := Units.ext (by simp)
    have hm1 : gaussValInt F_K hπ0 hP hsep (-1 : F_Kˣ) = 0 := by
      have hsq : (-1 : F_Kˣ) * (-1 : F_Kˣ) = 1 := by ext; simp
      have hv := congrArg (gaussValInt F_K hπ0 hP hsep) hsq
      rw [gaussValInt_mul, gaussValInt_one] at hv
      omega
    rw [hneg, gaussValInt_mul, hm1, zero_add]
    exact hx hx0
  add_mem' {x y} hx hy hxy := by
    by_cases hx0 : x = 0
    · subst hx0; simpa using hy (by simpa using hxy)
    by_cases hy0 : y = 0
    · subst hy0; simpa using hx (by simpa using hxy)
    obtain ⟨⟨a₁, ⟨b₁, hb₁⟩⟩, h₁⟩ := IsLocalization.surj (nonZeroDivisors A) x
    obtain ⟨⟨a₂, ⟨b₂, hb₂⟩⟩, h₂⟩ := IsLocalization.surj (nonZeroDivisors A) y
    have hb₁0 : b₁ ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp hb₁
    have hb₂0 : b₂ ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp hb₂
    have ha₁0 : a₁ ≠ 0 := fun h0 ↦ hx0 <| (mul_eq_zero.mp (by simpa [h0] using h₁)).resolve_right
      ((map_ne_zero_iff _ (IsFractionRing.injective A F_K)).mpr hb₁0)
    have ha₂0 : a₂ ≠ 0 := fun h0 ↦ hy0 <| (mul_eq_zero.mp (by simpa [h0] using h₂)).resolve_right
      ((map_ne_zero_iff _ (IsFractionRing.injective A F_K)).mpr hb₂0)
    have hnum0 : a₁ * b₂ + a₂ * b₁ ≠ 0 := fun h0 ↦ hxy <| by
      have hsum : (x + y) * (algebraMap A F_K (b₁ * b₂)) =
          algebraMap A F_K (a₁ * b₂ + a₂ * b₁) := by
        simp only [map_add, map_mul]
        linear_combination algebraMap A F_K b₂ * h₁ + algebraMap A F_K b₁ * h₂
      rw [h0, map_zero] at hsum
      exact (mul_eq_zero.mp hsum).resolve_right
        ((map_ne_zero_iff _ (IsFractionRing.injective A F_K)).mpr (mul_ne_zero hb₁0 hb₂0))
    have hsum : ((Units.mk0 (x + y) hxy : F_Kˣ) : F_K) * algebraMap A F_K (b₁ * b₂) =
        algebraMap A F_K (a₁ * b₂ + a₂ * b₁) := by
      simp only [Units.val_mk0, map_add, map_mul]
      linear_combination algebraMap A F_K b₂ * h₁ + algebraMap A F_K b₁ * h₂
    rw [gaussValInt_eq_of_mul_algebraMap hπ0 hP hsep _ hnum0 (mul_ne_zero hb₁0 hb₂0) hsum,
      gaussValNat_mul hπ0 hP hsep hb₁0 hb₂0]
    have hx' := hx hx0
    have hy' := hy hy0
    rw [gaussValInt_eq_of_mul_algebraMap hπ0 hP hsep (Units.mk0 x hx0) ha₁0 hb₁0 h₁] at hx'
    rw [gaussValInt_eq_of_mul_algebraMap hπ0 hP hsep (Units.mk0 y hy0) ha₂0 hb₂0 h₂] at hy'
    have hmin := gaussValNat_add_ge_min hsep (mul_ne_zero ha₁0 hb₂0) (mul_ne_zero ha₂0 hb₁0) hnum0
    rw [gaussValNat_mul hπ0 hP hsep ha₁0 hb₂0, gaussValNat_mul hπ0 hP hsep ha₂0 hb₁0] at hmin
    omega
  mem_or_inv_mem' x := by
    by_cases hx0 : x = 0
    · left; intro h; exact absurd hx0 h
    have hxinv0 : x⁻¹ ≠ 0 := inv_ne_zero hx0
    have hinv : Units.mk0 x⁻¹ hxinv0 = (Units.mk0 x hx0)⁻¹ := Units.ext rfl
    by_cases hge : 0 ≤ gaussValInt F_K hπ0 hP hsep (Units.mk0 x hx0)
    · left; intro _; exact hge
    · right; intro _; rw [hinv, gaussValInt_inv]; omega

theorem mem_gaussRing_iff {F_K : Type*} [Field F_K] [Algebra A F_K] [IsFractionRing A F_K]
    {π : A} (hπ0 : π ≠ 0) (hP : (Ideal.span ({π} : Set A)).IsPrime)
    (hsep : ∀ a : A, a ≠ 0 → ∃ n : ℕ, ¬ π ^ (n + 1) ∣ a) {x : F_K} :
    x ∈ gaussRing F_K hπ0 hP hsep ↔
      ∀ hx : x ≠ 0, 0 ≤ gaussValInt F_K hπ0 hP hsep (Units.mk0 x hx) := Iff.rfl

/-- **Gauss-Valuation Normalization**: every `H : F_Kˣ` admits an integer `n` such that
`π ^ n * H = u / v` with `u, v ∈ A \ (π)`. -/
theorem exists_gauss_normalized {F_K : Type*} [Field F_K] [Algebra A F_K] [IsFractionRing A F_K]
    {π : A} (hπ0 : π ≠ 0) (hsep : ∀ a : A, a ≠ 0 → ∃ n : ℕ, ¬ π ^ (n + 1) ∣ a) (H : F_Kˣ) :
    ∃ (n : ℤ) (u v : A),
      u ∉ Ideal.span ({π} : Set A) ∧ v ∉ Ideal.span ({π} : Set A) ∧
      (algebraMap A F_K π) ^ n * (H : F_K) = algebraMap A F_K u / algebraMap A F_K v := by
  obtain ⟨⟨a, ⟨b, hb⟩⟩, hab⟩ := IsLocalization.surj (nonZeroDivisors A) (H : F_K)
  have hb0 : b ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp hb
  have ha0 : a ≠ 0 := fun h0 ↦ H.ne_zero <| (mul_eq_zero.mp
    (by simpa [h0] using hab)).resolve_right
    ((map_ne_zero_iff _ (IsFractionRing.injective A F_K)).mpr hb0)
  obtain ⟨u, hu, heqa⟩ := exists_gauss_factor hsep ha0
  obtain ⟨v, hv, heqb⟩ := exists_gauss_factor hsep hb0
  have hv0 : v ≠ 0 := fun h0 ↦ hv (h0 ▸ Ideal.zero_mem _)
  have hπF : algebraMap A F_K π ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective A F_K)).mpr hπ0
  have hvF : algebraMap A F_K v ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective A F_K)).mpr hv0
  refine ⟨(gaussValNat hsep b hb0 : ℤ) - (gaussValNat hsep a ha0 : ℤ), u, v, hu, hv, ?_⟩
  rw [eq_div_iff hvF, zpow_sub₀ hπF, zpow_natCast, zpow_natCast]
  have ha_map : algebraMap A F_K a =
      (algebraMap A F_K π) ^ gaussValNat hsep a ha0 * algebraMap A F_K u := by
    simpa [map_mul, map_pow] using congrArg (algebraMap A F_K) heqa
  have hb_map : algebraMap A F_K b =
      (algebraMap A F_K π) ^ gaussValNat hsep b hb0 * algebraMap A F_K v := by
    simpa [map_mul, map_pow] using congrArg (algebraMap A F_K) heqb
  have hab' : (H : F_K) * ((algebraMap A F_K π) ^ gaussValNat hsep b hb0 * algebraMap A F_K v) =
      (algebraMap A F_K π) ^ gaussValNat hsep a ha0 * algebraMap A F_K u := by
    calc
      (H : F_K) * ((algebraMap A F_K π) ^ gaussValNat hsep b hb0 * algebraMap A F_K v)
          = (H : F_K) * algebraMap A F_K b := by rw [hb_map]
      _ = algebraMap A F_K a := hab
      _ = (algebraMap A F_K π) ^ gaussValNat hsep a ha0 * algebraMap A F_K u := ha_map
  have hpow_a : (algebraMap A F_K π) ^ gaussValNat hsep a ha0 ≠ 0 := pow_ne_zero _ hπF
  calc
    (algebraMap A F_K π) ^ gaussValNat hsep b hb0 /
        (algebraMap A F_K π) ^ gaussValNat hsep a ha0 * (H : F_K) * algebraMap A F_K v
        = ((H : F_K) * ((algebraMap A F_K π) ^ gaussValNat hsep b hb0 * algebraMap A F_K v)) /
            (algebraMap A F_K π) ^ gaussValNat hsep a ha0 := by ring
    _ = ((algebraMap A F_K π) ^ gaussValNat hsep a ha0 * algebraMap A F_K u) /
            (algebraMap A F_K π) ^ gaussValNat hsep a ha0 := by rw [hab']
    _ = algebraMap A F_K u := mul_div_cancel_left₀ _ hpow_a

/-- **Gauss-Normalized Unit**: `gaussNormalize F_K hπ0 hP hsep H = π ^ (-gaussValInt H) * H`. -/
noncomputable def gaussNormalize (F_K : Type*) [Field F_K] [Algebra A F_K] [IsFractionRing A F_K]
    {π : A} (hπ0 : π ≠ 0) (hP : (Ideal.span ({π} : Set A)).IsPrime)
    (hsep : ∀ a : A, a ≠ 0 → ∃ n : ℕ, ¬ π ^ (n + 1) ∣ a) (H : F_Kˣ) : F_Kˣ :=
  (Units.mk0 (algebraMap A F_K π)
      ((map_ne_zero_iff _ (IsFractionRing.injective A F_K)).mpr hπ0)) ^
    (-gaussValInt F_K hπ0 hP hsep H) * H

theorem val_gaussNormalize {F_K : Type*} [Field F_K] [Algebra A F_K] [IsFractionRing A F_K]
    {π : A} (hπ0 : π ≠ 0) (hP : (Ideal.span ({π} : Set A)).IsPrime)
    (hsep : ∀ a : A, a ≠ 0 → ∃ n : ℕ, ¬ π ^ (n + 1) ∣ a) (H : F_Kˣ) :
    (gaussNormalize F_K hπ0 hP hsep H : F_K) =
      (algebraMap A F_K π) ^ (-gaussValInt F_K hπ0 hP hsep H) * (H : F_K) := by
  simp [gaussNormalize]

@[simp]
theorem gaussValInt_gaussNormalize {F_K : Type*} [Field F_K] [Algebra A F_K] [IsFractionRing A F_K]
    {π : A} (hπ0 : π ≠ 0) (hP : (Ideal.span ({π} : Set A)).IsPrime)
    (hsep : ∀ a : A, a ≠ 0 → ∃ n : ℕ, ¬ π ^ (n + 1) ∣ a) (H : F_Kˣ) :
    gaussValInt F_K hπ0 hP hsep (gaussNormalize F_K hπ0 hP hsep H) = 0 := by
  rw [gaussNormalize, gaussValInt_mul, gaussValInt_zpow,
    gaussValInt_algebraMap hπ0 hP hsep hπ0, gaussValNat_self hπ0 hP hsep]
  simp

theorem gaussNormalize_mul {F_K : Type*} [Field F_K] [Algebra A F_K] [IsFractionRing A F_K]
    {π : A} (hπ0 : π ≠ 0) (hP : (Ideal.span ({π} : Set A)).IsPrime)
    (hsep : ∀ a : A, a ≠ 0 → ∃ n : ℕ, ¬ π ^ (n + 1) ∣ a) (H₁ H₂ : F_Kˣ) :
    gaussNormalize F_K hπ0 hP hsep (H₁ * H₂) =
      gaussNormalize F_K hπ0 hP hsep H₁ * gaussNormalize F_K hπ0 hP hsep H₂ := by
  simp only [gaussNormalize, gaussValInt_mul, neg_add, zpow_add]
  ac_rfl

/-- Every Gauss-normalized unit `H₀` (`gaussValInt H₀ = 0`) admits a presentation `u / v` with
`u, v ∈ A \ (π)`. -/
theorem exists_ratio_notMem_of_gaussValInt_eq_zero {F_K : Type*} [Field F_K] [Algebra A F_K]
    [IsFractionRing A F_K] {π : A} (hπ0 : π ≠ 0) (hP : (Ideal.span ({π} : Set A)).IsPrime)
    (hsep : ∀ a : A, a ≠ 0 → ∃ n : ℕ, ¬ π ^ (n + 1) ∣ a) {H₀ : F_Kˣ}
    (h0 : gaussValInt F_K hπ0 hP hsep H₀ = 0) :
    ∃ u v : A, u ∉ Ideal.span ({π} : Set A) ∧ v ∉ Ideal.span ({π} : Set A) ∧
      (H₀ : F_K) = algebraMap A F_K u / algebraMap A F_K v := by
  obtain ⟨n, u, v, hu, hv, heq⟩ := exists_gauss_normalized hπ0 hsep H₀
  have hu0 : u ≠ 0 := fun h ↦ hu (h ▸ Ideal.zero_mem _)
  have hv0 : v ≠ 0 := fun h ↦ hv (h ▸ Ideal.zero_mem _)
  have hπF : algebraMap A F_K π ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective A F_K)).mpr hπ0
  have hvF : algebraMap A F_K v ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective A F_K)).mpr hv0
  have hmul : (((Units.mk0 (algebraMap A F_K π) hπF) ^ n * H₀ : F_Kˣ) : F_K) *
      algebraMap A F_K v = algebraMap A F_K u := by
    simp only [Units.val_mul, Units.val_zpow_eq_zpow_val, Units.val_mk0, heq]
    exact div_mul_cancel₀ _ hvF
  have hval := gaussValInt_eq_of_mul_algebraMap hπ0 hP hsep
    ((Units.mk0 (algebraMap A F_K π) hπF) ^ n * H₀) hu0 hv0 hmul
  rw [gaussValInt_mul, gaussValInt_zpow, gaussValInt_algebraMap hπ0 hP hsep hπ0,
    gaussValNat_self hπ0 hP hsep, h0, (gaussValNat_eq_zero_iff hπ0 hsep hu0).mpr hu,
    (gaussValNat_eq_zero_iff hπ0 hsep hv0).mpr hv] at hval
  have hn0 : n = 0 := by omega
  subst hn0
  exact ⟨u, v, hu, hv, by simpa using heq⟩

/-- **Gauss Reduction Homomorphism** `gaussReduce F_K F_κ hπ0 hP hsep : F_Kˣ →* F_κˣ` sending
`H` to the reduction modulo `𝔓 = (π)` of its Gauss-normalized unit `gaussNormalize H`. -/
noncomputable def gaussReduce (F_K F_κ : Type*) [Field F_K] [Algebra A F_K] [IsFractionRing A F_K]
    {π : A} (hπ0 : π ≠ 0) (hP : (Ideal.span ({π} : Set A)).IsPrime)
    (hsep : ∀ a : A, a ≠ 0 → ∃ n : ℕ, ¬ π ^ (n + 1) ∣ a)
    [Field F_κ] [Algebra (A ⧸ Ideal.span {π}) F_κ]
    [IsFractionRing (A ⧸ Ideal.span {π}) F_κ] : F_Kˣ →* F_κˣ := by
  let _ : (Ideal.span ({π} : Set A)).IsPrime := hP
  let q : A →+* A ⧸ Ideal.span ({π} : Set A) := Ideal.Quotient.mk (Ideal.span ({π} : Set A))
  let j : A →+* F_κ := (algebraMap (A ⧸ Ideal.span ({π} : Set A)) F_κ).comp q
  have hj_ne : ∀ a : A, a ∉ Ideal.span ({π} : Set A) → j a ≠ 0 := fun a ha h0 ↦ by
    have hqa : q a = 0 := IsFractionRing.injective (A ⧸ Ideal.span ({π} : Set A)) F_κ
      (by simpa [j] using h0)
    exact ha (Ideal.Quotient.eq_zero_iff_mem.mp hqa)
  have hchoose := fun H : F_Kˣ ↦ exists_ratio_notMem_of_gaussValInt_eq_zero hπ0 hP hsep
    (gaussValInt_gaussNormalize hπ0 hP hsep H)
  have hwell : ∀ (u₁ v₁ u₂ v₂ : A),
      u₁ ∉ Ideal.span ({π} : Set A) → v₁ ∉ Ideal.span ({π} : Set A) →
      u₂ ∉ Ideal.span ({π} : Set A) → v₂ ∉ Ideal.span ({π} : Set A) →
      algebraMap A F_K u₁ / algebraMap A F_K v₁ = algebraMap A F_K u₂ / algebraMap A F_K v₂ →
      j u₁ / j v₁ = j u₂ / j v₂ := by
    intro u₁ v₁ u₂ v₂ _ hv₁ _ hv₂ hdiv
    have hv₁0 : v₁ ≠ 0 := fun h ↦ hv₁ (h ▸ Ideal.zero_mem _)
    have hv₂0 : v₂ ≠ 0 := fun h ↦ hv₂ (h ▸ Ideal.zero_mem _)
    have hv₁F : algebraMap A F_K v₁ ≠ 0 :=
      (map_ne_zero_iff _ (IsFractionRing.injective A F_K)).mpr hv₁0
    have hv₂F : algebraMap A F_K v₂ ≠ 0 :=
      (map_ne_zero_iff _ (IsFractionRing.injective A F_K)).mpr hv₂0
    have hcross : u₁ * v₂ = u₂ * v₁ := IsFractionRing.injective A F_K <| by
      simp only [map_mul]
      exact (div_eq_div_iff hv₁F hv₂F).mp hdiv
    rw [div_eq_div_iff (hj_ne v₁ hv₁) (hj_ne v₂ hv₂), ← map_mul, ← map_mul, hcross]
  refine
    { toFun := fun H ↦
        let u := (hchoose H).choose
        let v := (hchoose H).choose_spec.choose
        let hu := (hchoose H).choose_spec.choose_spec.1
        let hv := (hchoose H).choose_spec.choose_spec.2.1
        Units.mk0 (j u / j v) (div_ne_zero (hj_ne u hu) (hj_ne v hv))
      map_one' := by
        apply Units.ext; dsimp only [Units.val_mk0, Units.val_one]
        have h1 : (1 : A) ∉ Ideal.span ({π} : Set A) :=
          fun h ↦ hP.ne_top (Ideal.eq_top_of_isUnit_mem _ h isUnit_one)
        have hnorm1 : (gaussNormalize F_K hπ0 hP hsep (1 : F_Kˣ) : F_K) =
            algebraMap A F_K 1 / algebraMap A F_K 1 := by simp [gaussNormalize]
        simpa [map_one, div_one] using hwell _ _ 1 1
          (hchoose 1).choose_spec.choose_spec.1 (hchoose 1).choose_spec.choose_spec.2.1
          h1 h1 ((hchoose 1).choose_spec.choose_spec.2.2.symm.trans hnorm1)
      map_mul' := fun H₁ H₂ ↦ by
        apply Units.ext; dsimp only [Units.val_mk0, Units.val_mul]
        set u₁ := (hchoose H₁).choose
        set v₁ := (hchoose H₁).choose_spec.choose
        set hu₁ := (hchoose H₁).choose_spec.choose_spec.1
        set hv₁ := (hchoose H₁).choose_spec.choose_spec.2.1
        set heq₁ := (hchoose H₁).choose_spec.choose_spec.2.2
        set u₂ := (hchoose H₂).choose
        set v₂ := (hchoose H₂).choose_spec.choose
        set hu₂ := (hchoose H₂).choose_spec.choose_spec.1
        set hv₂ := (hchoose H₂).choose_spec.choose_spec.2.1
        set heq₂ := (hchoose H₂).choose_spec.choose_spec.2.2
        have hu₁₂ : u₁ * u₂ ∉ Ideal.span ({π} : Set A) := fun h ↦ (hP.mem_or_mem h).elim hu₁ hu₂
        have hv₁₂ : v₁ * v₂ ∉ Ideal.span ({π} : Set A) := fun h ↦ (hP.mem_or_mem h).elim hv₁ hv₂
        have hmul_eq : (gaussNormalize F_K hπ0 hP hsep (H₁ * H₂) : F_K) =
            algebraMap A F_K (u₁ * u₂) / algebraMap A F_K (v₁ * v₂) := by
          rw [gaussNormalize_mul, Units.val_mul, heq₁, heq₂, map_mul, map_mul, div_mul_div_comm]
        have hw := hwell _ _ (u₁ * u₂) (v₁ * v₂)
          (hchoose (H₁ * H₂)).choose_spec.choose_spec.1
          (hchoose (H₁ * H₂)).choose_spec.choose_spec.2.1
          hu₁₂ hv₁₂ ((hchoose (H₁ * H₂)).choose_spec.choose_spec.2.2.symm.trans hmul_eq)
        rw [hw, map_mul, map_mul, div_mul_div_comm] }

/-- Explicit formula for `gaussReduce` on any normalized ratio `u / v` with `u, v ∈ A \ (π)`. -/
theorem gaussReduce_eq_of_gaussNormalize_eq_div (F_K F_κ : Type*) [Field F_K] [Algebra A F_K]
    [IsFractionRing A F_K] {π : A} (hπ0 : π ≠ 0) (hP : (Ideal.span ({π} : Set A)).IsPrime)
    (hsep : ∀ a : A, a ≠ 0 → ∃ n : ℕ, ¬ π ^ (n + 1) ∣ a)
    [Field F_κ] [Algebra (A ⧸ Ideal.span {π}) F_κ]
    [IsFractionRing (A ⧸ Ideal.span {π}) F_κ]
    (H : F_Kˣ) {u v : A} (_hu : u ∉ Ideal.span ({π} : Set A)) (hv : v ∉ Ideal.span ({π} : Set A))
    (heq : (gaussNormalize F_K hπ0 hP hsep H : F_K) = algebraMap A F_K u / algebraMap A F_K v) :
    (gaussReduce F_K F_κ hπ0 hP hsep H : F_κ) =
      algebraMap (A ⧸ Ideal.span ({π} : Set A)) F_κ (Ideal.Quotient.mk _ u) /
        algebraMap (A ⧸ Ideal.span ({π} : Set A)) F_κ (Ideal.Quotient.mk _ v) := by
  let _ : (Ideal.span ({π} : Set A)).IsPrime := hP
  let q : A →+* A ⧸ Ideal.span ({π} : Set A) := Ideal.Quotient.mk (Ideal.span ({π} : Set A))
  let j : A →+* F_κ := (algebraMap (A ⧸ Ideal.span ({π} : Set A)) F_κ).comp q
  have hj_ne : ∀ a : A, a ∉ Ideal.span ({π} : Set A) → j a ≠ 0 := fun a ha h0 ↦ by
    have hqa : q a = 0 := IsFractionRing.injective (A ⧸ Ideal.span ({π} : Set A)) F_κ
      (by simpa [j] using h0)
    exact ha (Ideal.Quotient.eq_zero_iff_mem.mp hqa)
  unfold gaussReduce
  dsimp only [MonoidHom.coe_mk, OneHom.coe_mk, Units.val_mk0]
  set hchoose := exists_ratio_notMem_of_gaussValInt_eq_zero hπ0 hP hsep
    (gaussValInt_gaussNormalize hπ0 hP hsep H)
  set u₁ := hchoose.choose
  set v₁ := hchoose.choose_spec.choose
  have hv₁ : v₁ ∉ Ideal.span ({π} : Set A) := hchoose.choose_spec.choose_spec.2.1
  have hv₁0 : v₁ ≠ 0 := fun h ↦ hv₁ (h ▸ Ideal.zero_mem _)
  have hv0 : v ≠ 0 := fun h ↦ hv (h ▸ Ideal.zero_mem _)
  have hdiv : algebraMap A F_K u₁ / algebraMap A F_K v₁ =
      algebraMap A F_K u / algebraMap A F_K v :=
    hchoose.choose_spec.choose_spec.2.2.symm.trans heq
  have hcross : u₁ * v = u * v₁ := IsFractionRing.injective A F_K <| by
    simp only [map_mul]
    exact (div_eq_div_iff
      ((map_ne_zero_iff _ (IsFractionRing.injective A F_K)).mpr hv₁0)
      ((map_ne_zero_iff _ (IsFractionRing.injective A F_K)).mpr hv0)).mp hdiv
  change j u₁ / j v₁ = j u / j v
  rw [div_eq_div_iff (hj_ne v₁ hv₁) (hj_ne v hv), ← map_mul, ← map_mul, hcross]

/-- On an element `a ∈ A \ (π)`, `gaussReduce (algebraMap A F_K a)` is the quotient image `ā`. -/
theorem gaussReduce_algebraMap_notMem (F_K F_κ : Type*) [Field F_K] [Algebra A F_K]
    [IsFractionRing A F_K] {π : A} (hπ0 : π ≠ 0) (hP : (Ideal.span ({π} : Set A)).IsPrime)
    (hsep : ∀ a : A, a ≠ 0 → ∃ n : ℕ, ¬ π ^ (n + 1) ∣ a)
    [Field F_κ] [Algebra (A ⧸ Ideal.span {π}) F_κ]
    [IsFractionRing (A ⧸ Ideal.span {π}) F_κ]
    {a : A} (ha : a ∉ Ideal.span ({π} : Set A)) :
    let ha0 : a ≠ 0 := fun h ↦ ha (h ▸ Ideal.zero_mem _)
    (gaussReduce F_K F_κ hπ0 hP hsep
        (Units.mk0 (algebraMap A F_K a)
          ((map_ne_zero_iff _ (IsFractionRing.injective A F_K)).mpr ha0)) : F_κ) =
      algebraMap (A ⧸ Ideal.span ({π} : Set A)) F_κ (Ideal.Quotient.mk _ a) := by
  intro ha0
  have h1 : (1 : A) ∉ Ideal.span ({π} : Set A) :=
    fun h ↦ hP.ne_top (Ideal.eq_top_of_isUnit_mem _ h isUnit_one)
  have hnorm : (gaussNormalize F_K hπ0 hP hsep
      (Units.mk0 (algebraMap A F_K a)
        ((map_ne_zero_iff _ (IsFractionRing.injective A F_K)).mpr ha0)) : F_K) =
      algebraMap A F_K a / algebraMap A F_K 1 := by
    rw [gaussNormalize, gaussValInt_algebraMap hπ0 hP hsep ha0,
      (gaussValNat_eq_zero_iff hπ0 hsep ha0).mpr ha]
    simp
  simpa [map_one, div_one] using
    gaussReduce_eq_of_gaussNormalize_eq_div F_K F_κ hπ0 hP hsep _ ha h1 hnorm

/-- **Principal Divisor Reduction from Gauss-Valuation Normalization**: if an additive divisor
reduction map `red : Divisor K F_K →+ Divisor κ F_κ` satisfies `red (div a) = div (ā)` on elements
`a ∈ A \ (ϖ A)`, then for EVERY `H ∈ F_Kˣ` (of arbitrary Gauss valuation),
`red (Divisor.principal hFK H) = Divisor.principal hFκ (gaussReduce H)`. -/
theorem reduction_principal_of_dvr_principal {W K κ F_K F_κ : Type*}
    [CommRing W] [Field K] [Algebra W K] [Field κ]
    [Algebra W A] [Field F_K] [Algebra K F_K] [Algebra W F_K] [Algebra A F_K]
    [IsFractionRing A F_K] [IsScalarTower W K F_K] [IsScalarTower W A F_K]
    {ϖ : W} (hπ0 : algebraMap W A ϖ ≠ 0)
    (hP : (Ideal.span ({algebraMap W A ϖ} : Set A)).IsPrime)
    (hsep : ∀ a : A, a ≠ 0 → ∃ n : ℕ, ¬ (algebraMap W A ϖ) ^ (n + 1) ∣ a)
    [Field F_κ] [Algebra κ F_κ] [Algebra (A ⧸ Ideal.span {algebraMap W A ϖ}) F_κ]
    [IsFractionRing (A ⧸ Ideal.span {algebraMap W A ϖ}) F_κ]
    (hFK : IsFunctionField K F_K) (hFκ : IsFunctionField κ F_κ)
    (red : Divisor K F_K →+ Divisor κ F_κ)
    (hred_reg : ∀ (a : A) (ha : a ∉ Ideal.span ({algebraMap W A ϖ} : Set A)),
      let _ : (Ideal.span ({algebraMap W A ϖ} : Set A)).IsPrime := hP
      let ha0 : a ≠ 0 := fun h ↦ ha (h ▸ Ideal.zero_mem _)
      let haF : algebraMap A F_K a ≠ 0 :=
        (map_ne_zero_iff _ (IsFractionRing.injective A F_K)).mpr ha0
      let haκ : algebraMap (A ⧸ Ideal.span ({algebraMap W A ϖ} : Set A)) F_κ
          (Ideal.Quotient.mk _ a) ≠ 0 := fun h0 ↦
        ha (Ideal.Quotient.eq_zero_iff_mem.mp
          (IsFractionRing.injective (A ⧸ Ideal.span ({algebraMap W A ϖ} : Set A)) F_κ
            (by simpa using h0)))
      red (Divisor.principal hFK (Units.mk0 (algebraMap A F_K a) haF)) =
        Divisor.principal hFκ (Units.mk0 _ haκ))
    (H : F_Kˣ) :
    red (Divisor.principal hFK H) =
      Divisor.principal hFκ (gaussReduce F_K F_κ hπ0 hP hsep H) := by
  let _ : (Ideal.span ({algebraMap W A ϖ} : Set A)).IsPrime := hP
  have hπF : algebraMap A F_K (algebraMap W A ϖ) ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective A F_K)).mpr hπ0
  have hπ_const :
      Divisor.principal hFK (Units.mk0 (algebraMap A F_K (algebraMap W A ϖ)) hπF) = 0 := by
    have hπK : algebraMap A F_K (algebraMap W A ϖ) = algebraMap K F_K (algebraMap W K ϖ) := by
      rw [← IsScalarTower.algebraMap_apply W A F_K, ← IsScalarTower.algebraMap_apply W K F_K]
    refine WeilDivisor.ext fun P ↦ ?_
    rw [Divisor.coeff_principal, WeilDivisor.coeff_zero, Units.val_mk0, hπK]
    exact P.ord_algebraMap (algebraMap W K ϖ)
  have hprin_norm : Divisor.principal hFK (gaussNormalize F_K hπ0 hP hsep H) =
      Divisor.principal hFK H := by
    rw [gaussNormalize, Divisor.principal_mul, Divisor.principal_zpow, hπ_const, smul_zero,
      zero_add]
  obtain ⟨u, v, hu, hv, hdiv⟩ :=
    exists_ratio_notMem_of_gaussValInt_eq_zero hπ0 hP hsep
      (gaussValInt_gaussNormalize hπ0 hP hsep H)
  have hu0 : u ≠ 0 := fun h ↦ hu (h ▸ Ideal.zero_mem _)
  have hv0 : v ≠ 0 := fun h ↦ hv (h ▸ Ideal.zero_mem _)
  have huF : algebraMap A F_K u ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective A F_K)).mpr hu0
  have hvF : algebraMap A F_K v ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective A F_K)).mpr hv0
  have hH₀ : gaussNormalize F_K hπ0 hP hsep H =
      Units.mk0 (algebraMap A F_K u) huF / Units.mk0 (algebraMap A F_K v) hvF :=
    Units.ext (by simpa [Units.val_div_eq_div_val] using hdiv)
  have huκ : algebraMap (A ⧸ Ideal.span ({algebraMap W A ϖ} : Set A)) F_κ
      (Ideal.Quotient.mk _ u) ≠ 0 :=
    fun h0 ↦ hu (Ideal.Quotient.eq_zero_iff_mem.mp
      (IsFractionRing.injective (A ⧸ Ideal.span ({algebraMap W A ϖ} : Set A)) F_κ
        (by simpa using h0)))
  have hvκ : algebraMap (A ⧸ Ideal.span ({algebraMap W A ϖ} : Set A)) F_κ
      (Ideal.Quotient.mk _ v) ≠ 0 :=
    fun h0 ↦ hv (Ideal.Quotient.eq_zero_iff_mem.mp
      (IsFractionRing.injective (A ⧸ Ideal.span ({algebraMap W A ϖ} : Set A)) F_κ
        (by simpa using h0)))
  have hred_eq : gaussReduce F_K F_κ hπ0 hP hsep H =
      Units.mk0 _ huκ / Units.mk0 _ hvκ :=
    Units.ext (by
      simpa [Units.val_div_eq_div_val] using
        gaussReduce_eq_of_gaussNormalize_eq_div F_K F_κ hπ0 hP hsep H hu hv hdiv)
  rw [← hprin_norm, hH₀, Divisor.principal_div, map_sub, hred_reg u hu, hred_reg v hv,
    ← Divisor.principal_div, ← hred_eq]

/-- Canonical `K`-algebra isomorphism `FractionRing (K ⊗[W] A) ≃ₐ[K] FractionRing A` for a
`W`-torsion-free domain `A`. -/
noncomputable def fractionRingTensorFracEquiv {W K : Type*} [CommRing W] [IsDomain W]
    [Field K] [Algebra W K] [IsFractionRing W K]
    [Algebra W A] [Algebra K (FractionRing A)] [IsScalarTower W K (FractionRing A)]
    [IsScalarTower W A (FractionRing A)] [IsDomain (K ⊗[W] A)] :
    FractionRing (K ⊗[W] A) ≃ₐ[K] FractionRing A := by
  let ψT : K ⊗[W] A →ₐ[W] FractionRing A :=
    Algebra.TensorProduct.lift
      (IsScalarTower.toAlgHom W K (FractionRing A))
      (IsScalarTower.toAlgHom W A (FractionRing A))
      (fun _ _ ↦ mul_comm _ _)
  have hψT_tmul (c : K) (a : A) :
      ψT (c ⊗ₜ[W] a) = algebraMap K (FractionRing A) c * algebraMap A (FractionRing A) a :=
    Algebra.TensorProduct.lift_tmul _ _ _ c a
  have hψT_inj : Function.Injective ψT := by
    intro x y hxy
    have hzero : ψT (x - y) = 0 := by rw [map_sub, hxy, sub_self]
    refine sub_eq_zero.mp ?_
    have hgen : ∀ z : K ⊗[W] A, ∃ (a : A) (s : nonZeroDivisors W),
        ((algebraMap W K s.1) ⊗ₜ[W] (1 : A)) * z = (1 : K) ⊗ₜ[W] a := fun z ↦ by
      induction z using TensorProduct.inductionOn with
      | tmul c a =>
        obtain ⟨⟨w, s⟩, hws⟩ := IsLocalization.surj (nonZeroDivisors W) c
        refine ⟨w • a, s, ?_⟩
        rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_comm (algebraMap W K s.1) c, hws,
          show algebraMap W K w = w • (1 : K) by rw [Algebra.smul_def, mul_one],
          TensorProduct.smul_tmul]
      | add z₁ z₂ ih₁ ih₂ =>
        obtain ⟨a₁, s₁, h₁⟩ := ih₁
        obtain ⟨a₂, s₂, h₂⟩ := ih₂
        refine ⟨s₂.1 • a₁ + s₁.1 • a₂, s₁ * s₂, ?_⟩
        have hfac : ((algebraMap W K (s₁ * s₂).1) ⊗ₜ[W] (1 : A)) =
            ((algebraMap W K s₁.1) ⊗ₜ[W] (1 : A)) * ((algebraMap W K s₂.1) ⊗ₜ[W] (1 : A)) := by
          rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul, Submonoid.coe_mul, map_mul]
        have h1' : ((algebraMap W K s₂.1) ⊗ₜ[W] (1 : A)) * ((1 : K) ⊗ₜ[W] a₁) =
            (1 : K) ⊗ₜ[W] (s₂.1 • a₁) := by
          rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul,
            show algebraMap W K s₂.1 = s₂.1 • (1 : K) by rw [Algebra.smul_def, mul_one],
            TensorProduct.smul_tmul]
        have h2' : ((algebraMap W K s₁.1) ⊗ₜ[W] (1 : A)) * ((1 : K) ⊗ₜ[W] a₂) =
            (1 : K) ⊗ₜ[W] (s₁.1 • a₂) := by
          rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul,
            show algebraMap W K s₁.1 = s₁.1 • (1 : K) by rw [Algebra.smul_def, mul_one],
            TensorProduct.smul_tmul]
        rw [hfac, mul_add, mul_comm ((algebraMap W K s₁.1) ⊗ₜ[W] (1 : A)), mul_assoc, h₁, h1',
          mul_comm ((algebraMap W K s₂.1) ⊗ₜ[W] (1 : A)), mul_assoc, h₂, h2',
          TensorProduct.tmul_add]
    obtain ⟨a, s, hs⟩ := hgen (x - y)
    have hψa : algebraMap A (FractionRing A) a = 0 := by
      have h1 := congrArg ψT hs
      rw [map_mul, hzero, mul_zero, hψT_tmul, map_one, one_mul] at h1
      exact h1.symm
    have ha0 : a = 0 := IsFractionRing.injective A (FractionRing A) (by simpa using hψa)
    rw [ha0, TensorProduct.tmul_zero] at hs
    have hsK : algebraMap W K s.1 ≠ 0 :=
      (map_ne_zero_iff _ (IsFractionRing.injective W K)).mpr
        (mem_nonZeroDivisors_iff_ne_zero.mp s.2)
    have hinv := congrArg (((algebraMap W K s.1)⁻¹ ⊗ₜ[W] (1 : A)) * ·) hs
    rw [← mul_assoc, Algebra.TensorProduct.tmul_mul_tmul, inv_mul_cancel₀ hsK, one_mul,
      ← Algebra.TensorProduct.one_def, one_mul, mul_zero] at hinv
    exact hinv
  let ψF : FractionRing (K ⊗[W] A) →+* FractionRing A :=
    IsFractionRing.lift hψT_inj
  have hψF_surj : Function.Surjective ψF := by
    intro z
    obtain ⟨⟨a, b⟩, hab⟩ := IsLocalization.surj (nonZeroDivisors A) z
    have hb0 : b.1 ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp b.2
    refine ⟨algebraMap (K ⊗[W] A) (FractionRing (K ⊗[W] A)) ((1 : K) ⊗ₜ[W] a) /
      algebraMap (K ⊗[W] A) (FractionRing (K ⊗[W] A)) ((1 : K) ⊗ₜ[W] b.1), ?_⟩
    rw [map_div₀, IsFractionRing.lift_algebraMap, IsFractionRing.lift_algebraMap]
    change ψT ((1 : K) ⊗ₜ[W] a) / ψT ((1 : K) ⊗ₜ[W] b.1) = z
    rw [hψT_tmul, hψT_tmul, map_one, one_mul, one_mul]
    have hbF : algebraMap A (FractionRing A) b.1 ≠ 0 :=
      (map_ne_zero_iff _ (IsFractionRing.injective A (FractionRing A))).mpr hb0
    rw [div_eq_iff hbF]
    exact hab.symm
  refine AlgEquiv.ofBijective
    { ψF with
      commutes' := fun c ↦ by
        change ψF (algebraMap K (FractionRing (K ⊗[W] A)) c) = algebraMap K (FractionRing A) c
        rw [IsScalarTower.algebraMap_apply K (K ⊗[W] A) (FractionRing (K ⊗[W] A)),
          IsFractionRing.lift_algebraMap]
        change ψT (c ⊗ₜ[W] 1) = algebraMap K (FractionRing A) c
        rw [hψT_tmul, map_one, mul_one] }
    ⟨ψF.injective, hψF_surj⟩

end GaussValuation

/-! ### 2. Picard Specialization and Correspondence Reduction -/

section CorrespondenceReduction

/-- Degree-zero Picard specialization homomorphism `redPicZero : Pic⁰(F_K) →+ Pic⁰(F_κ)` induced
by a degree-preserving divisor specialization map sending principal divisors to principal
divisors. -/
noncomputable def redPicZero {K κ F_K F_κ : Type*} [Field K] [Field κ] [Field F_K] [Field F_κ]
    [Algebra K F_K] [Algebra κ F_κ] (hFK : IsFunctionField K F_K) (hFκ : IsFunctionField κ F_κ)
    (red : Divisor K F_K →+ Divisor κ F_κ)
    (hdeg : ∀ D : Divisor K F_K, Divisor.degree (red D) = Divisor.degree D)
    (hprin : ∀ H : F_Kˣ, ∃ H' : F_κˣ,
      Divisor.principal hFκ H' = red (Divisor.principal hFK H)) :
    (Divisor.degreeClass hFK).ker →+ (Divisor.degreeClass hFκ).ker := by
  let redClass : (Place.orderSystem hFK).ClassGroup →+ (Place.orderSystem hFκ).ClassGroup :=
    WeilDivisor.OrderSystem.ClassGroup.lift (Place.orderSystem hFK)
      ((Place.orderSystem hFκ).divisorClass.comp red)
      fun H ↦ by
        obtain ⟨H', hH'⟩ := hprin (Additive.toMul H)
        rw [AddMonoidHom.comp_apply, Divisor.principalDivisor_eq hFK H, ← hH']
        have hp : Divisor.principal hFκ H' =
            (Place.orderSystem hFκ).principalDivisor (Additive.ofMul H') :=
          (Divisor.principalDivisor_eq hFκ (Additive.ofMul H')).symm
        rw [hp]
        exact (Place.orderSystem hFκ).divisorClass_principalDivisor (Additive.ofMul H')
  exact
    { toFun := fun x ↦ ⟨redClass x.1, by
        obtain ⟨D, hD⟩ := (Place.orderSystem hFK).divisorClass_surjective x.1
        have hDdeg : Divisor.degree D = 0 := by
          have hx := x.2
          rw [AddMonoidHom.mem_ker, ← hD, Divisor.degreeClass_divisorClass] at hx
          exact hx
        rw [AddMonoidHom.mem_ker, ← hD]
        have hl : redClass ((Place.orderSystem hFK).divisorClass D) =
            (Place.orderSystem hFκ).divisorClass (red D) :=
          WeilDivisor.OrderSystem.ClassGroup.lift_divisorClass (Place.orderSystem hFK) _ _ D
        rw [hl, Divisor.degreeClass_divisorClass, hdeg D, hDdeg]⟩
      map_zero' := Subtype.ext (map_zero redClass)
      map_add' := fun x y ↦ Subtype.ext (map_add redClass x.1 y.1) }

@[simp]
theorem coe_redPicZero_divisorClass {K κ F_K F_κ : Type*} [Field K] [Field κ] [Field F_K]
    [Field F_κ] [Algebra K F_K] [Algebra κ F_κ] (hFK : IsFunctionField K F_K)
    (hFκ : IsFunctionField κ F_κ) (red : Divisor K F_K →+ Divisor κ F_κ)
    (hdeg : ∀ D : Divisor K F_K, Divisor.degree (red D) = Divisor.degree D)
    (hprin : ∀ H : F_Kˣ, ∃ H' : F_κˣ,
      Divisor.principal hFκ H' = red (Divisor.principal hFK H))
    (D : Divisor K F_K) (hD : Divisor.degree D = 0) :
    (redPicZero hFK hFκ red hdeg hprin
        ⟨(Place.orderSystem hFK).divisorClass D, by
          rw [AddMonoidHom.mem_ker, Divisor.degreeClass_divisorClass]; exact hD⟩ :
        (Place.orderSystem hFκ).ClassGroup) =
      (Place.orderSystem hFκ).divisorClass (red D) :=
  WeilDivisor.OrderSystem.ClassGroup.lift_divisorClass (Place.orderSystem hFK) _ _ D

/-- If every place `P_κ : Place κ F_κ` lifts to a degree-`1` place `P_K : Place K F_K` with
`red (ofPoint P_K) = ofPoint P_κ`, then `redPicZero` is surjective. -/
theorem redPicZero_surjective_of_place_lift {K κ F_K F_κ : Type*} [Field K] [Field κ]
    [Field F_K] [Field F_κ] [Algebra K F_K] [Algebra κ F_κ]
    (hFK : IsFunctionField K F_K) (hFκ : IsFunctionField κ F_κ)
    (red : Divisor K F_K →+ Divisor κ F_κ)
    (hdeg : ∀ D : Divisor K F_K, Divisor.degree (red D) = Divisor.degree D)
    (hprin : ∀ H : F_Kˣ, ∃ H' : F_κˣ,
      Divisor.principal hFκ H' = red (Divisor.principal hFK H))
    (hlift : ∀ P : Place κ F_κ, ∃ Q : Place K F_K,
      Q.degree = 1 ∧ red (WeilDivisor.ofPoint Q) = WeilDivisor.ofPoint P) :
    Function.Surjective (redPicZero hFK hFκ red hdeg hprin) := by
  classical
  choose lift _ hlift_red using hlift
  rintro ⟨c, hc⟩
  obtain ⟨D, rfl⟩ := (Place.orderSystem hFκ).divisorClass_surjective c
  have hDdeg : Divisor.degree D = 0 := by
    rwa [AddMonoidHom.mem_ker, Divisor.degreeClass_divisorClass] at hc
  let D_K : Divisor K F_K := ∑ P ∈ D.support, (D.coeff P) • WeilDivisor.ofPoint (lift P)
  have hredD : red D_K = D := by
    dsimp only [D_K]
    rw [map_sum]
    calc
      ∑ P ∈ D.support, red ((D.coeff P) • WeilDivisor.ofPoint (lift P))
          = ∑ P ∈ D.support, (D.coeff P) • WeilDivisor.ofPoint P :=
        Finset.sum_congr rfl fun P _ ↦ by rw [map_zsmul, hlift_red P]
      _ = D := by
        refine WeilDivisor.ext fun Q ↦ ?_
        have hsum : (∑ P ∈ D.support, (D.coeff P) • WeilDivisor.ofPoint P).coeff Q =
            ∑ P ∈ D.support, ((D.coeff P) • WeilDivisor.ofPoint P).coeff Q :=
          map_sum (Finsupp.applyAddHom Q) _ _
        rw [hsum]
        by_cases hQ : Q ∈ D.support
        · rw [Finset.sum_eq_single Q
            (fun P _ hPQ ↦ by
              rw [WeilDivisor.coeff_zsmul, WeilDivisor.coeff_ofPoint_of_ne hPQ.symm, mul_zero])
            (fun h ↦ absurd hQ h),
            WeilDivisor.coeff_zsmul, WeilDivisor.coeff_ofPoint_self, mul_one]
        · rw [Finset.sum_eq_zero (fun P hP ↦ by
            have hPQ : Q ≠ P := fun h ↦ hQ (h ▸ hP)
            rw [WeilDivisor.coeff_zsmul, WeilDivisor.coeff_ofPoint_of_ne hPQ, mul_zero])]
          exact (WeilDivisor.mem_support_iff.not.mp hQ |> not_not.mp).symm
  have hDK_deg : Divisor.degree D_K = 0 := by rw [← hdeg D_K, hredD, hDdeg]
  refine ⟨⟨(Place.orderSystem hFK).divisorClass D_K, by
    rw [AddMonoidHom.mem_ker, Divisor.degreeClass_divisorClass]; exact hDK_deg⟩,
    Subtype.ext ?_⟩
  rw [coe_redPicZero_divisorClass hFK hFκ red hdeg hprin D_K hDK_deg, hredD]

/-- **Correspondence Relation Reduction**: if `redPic : P_K →+ P_κ` is surjective and two
endomorphisms `ξ_K : End(P_K)`, `ξ_κ : End(P_κ)` intertwine `redPic`
(`∀ x, redPic (ξ_K x) = ξ_κ (redPic x)`), then `ξ_K = 0` implies `ξ_κ = 0`. -/
theorem redCorr_eq_zero_of_charZero_eq_zero {P_K P_κ : Type*} [AddCommGroup P_K] [AddCommGroup P_κ]
    (redPic : P_K →+ P_κ) (hsurj : Function.Surjective redPic)
    {ξ_K : AddMonoid.End P_K} {ξ_κ : AddMonoid.End P_κ}
    (hcompat : ∀ x, redPic (ξ_K x) = ξ_κ (redPic x)) (hzero : ξ_K = 0) : ξ_κ = 0 := by
  refine AddMonoidHom.ext fun y ↦ ?_
  obtain ⟨x, rfl⟩ := hsurj y
  have h := hcompat x
  rw [hzero] at h
  change ξ_κ (redPic x) = 0
  rw [← h]
  exact map_zero redPic

/-- Subring of `redPic`-compatible correspondence pairs `(ξ_K, ξ_κ)` inside
`CorrZero hFK hexK × CorrZero hFκ hexκ`. -/
noncomputable def compatibleCorrSubring {kK kκ FK Fκ : Type*} [Field kK] [PerfectField kK]
    [Field kκ] [PerfectField kκ] [Field FK] [Field Fκ] [Algebra kK FK] [Algebra kκ Fκ]
    (hFK : IsFunctionField kK FK) (hexK : IsIntegrallyClosedIn kK FK)
    (hFκ : IsFunctionField kκ Fκ) (hexκ : IsIntegrallyClosedIn kκ Fκ)
    (redPic : GeomPicZero hFK hexK →+ GeomPicZero hFκ hexκ) :
    Subring (CorrZero hFK hexK × CorrZero hFκ hexκ) where
  carrier := { p | ∀ x, redPic (corrZeroToEnd hFK hexK p.1 x) =
    corrZeroToEnd hFκ hexκ p.2 (redPic x) }
  mul_mem' {a b} ha hb x := by
    change redPic (corrZeroToEnd hFK hexK (a.1 * b.1) x) =
      corrZeroToEnd hFκ hexκ (a.2 * b.2) (redPic x)
    rw [map_mul, map_mul]
    exact (ha (corrZeroToEnd hFK hexK b.1 x)).trans
      (congrArg (corrZeroToEnd hFκ hexκ a.2) (hb x))
  one_mem' x := by
    change redPic (corrZeroToEnd hFK hexK 1 x) = corrZeroToEnd hFκ hexκ 1 (redPic x)
    rw [map_one, map_one]; rfl
  add_mem' {a b} ha hb x := by
    change redPic (corrZeroToEnd hFK hexK (a.1 + b.1) x) =
      corrZeroToEnd hFκ hexκ (a.2 + b.2) (redPic x)
    rw [map_add, map_add]
    change redPic (corrZeroToEnd hFK hexK a.1 x + corrZeroToEnd hFK hexK b.1 x) =
      corrZeroToEnd hFκ hexκ a.2 (redPic x) + corrZeroToEnd hFκ hexκ b.2 (redPic x)
    rw [map_add, ha x, hb x]
  zero_mem' x := by
    change redPic (corrZeroToEnd hFK hexK 0 x) = corrZeroToEnd hFκ hexκ 0 (redPic x)
    rw [map_zero, map_zero]
    exact map_zero redPic
  neg_mem' {a} ha x := by
    change redPic (corrZeroToEnd hFK hexK (-a.1) x) =
      corrZeroToEnd hFκ hexκ (-a.2) (redPic x)
    rw [map_neg, map_neg]
    change redPic (-corrZeroToEnd hFK hexK a.1 x) = -corrZeroToEnd hFκ hexκ a.2 (redPic x)
    rw [map_neg, ha x]

/-- **Canonical Correspondence Reduction Ring Homomorphism**: given a surjective Picard reduction
`redPic : GeomPicZero hFK hexK →+ GeomPicZero hFκ hexκ` and any subring `R₀` of
`CorrZero hFK hexK` whose elements possess `redPic`-compatible reductions, there is a unique ring
homomorphism `redCorrRingHom : R₀ →+* CorrZero hFκ hexκ` intertwining `redPic` on `GeomPicZero`. -/
noncomputable def redCorrRingHom {kK kκ FK Fκ : Type*} [Field kK] [PerfectField kK]
    [Field kκ] [PerfectField kκ] [Field FK] [Field Fκ] [Algebra kK FK] [Algebra kκ Fκ]
    (hFK : IsFunctionField kK FK) (hexK : IsIntegrallyClosedIn kK FK)
    (hFκ : IsFunctionField kκ Fκ) (hexκ : IsIntegrallyClosedIn kκ Fκ)
    (redPic : GeomPicZero hFK hexK →+ GeomPicZero hFκ hexκ)
    (hsurj : Function.Surjective redPic)
    (R₀ : Subring (CorrZero hFK hexK))
    (hlift : ∀ ξ ∈ R₀, ∃ ζ : CorrZero hFκ hexκ,
      ∀ x, redPic (corrZeroToEnd hFK hexK ξ x) = corrZeroToEnd hFκ hexκ ζ (redPic x)) :
    R₀ →+* CorrZero hFκ hexκ := by
  have huniq : ∀ {ξ : CorrZero hFK hexK} {ζ₁ ζ₂ : CorrZero hFκ hexκ},
      (∀ x, redPic (corrZeroToEnd hFK hexK ξ x) = corrZeroToEnd hFκ hexκ ζ₁ (redPic x)) →
      (∀ x, redPic (corrZeroToEnd hFK hexK ξ x) = corrZeroToEnd hFκ hexκ ζ₂ (redPic x)) →
      ζ₁ = ζ₂ := by
    intro _ξ _ζ₁ _ζ₂ h₁ h₂
    apply corrZeroToEnd_injective hFκ hexκ
    exact AddMonoidHom.ext fun y ↦ by
      obtain ⟨x, rfl⟩ := hsurj y
      exact (h₁ x).symm.trans (h₂ x)
  refine
    { toFun := fun ξ ↦ (hlift ξ.1 ξ.2).choose
      map_one' := huniq (hlift 1 R₀.one_mem).choose_spec fun x ↦ by
        rw [map_one, map_one]; rfl
      map_mul' := fun ξ₁ ξ₂ ↦ huniq (hlift (ξ₁.1 * ξ₂.1) (R₀.mul_mem ξ₁.2 ξ₂.2)).choose_spec
        fun x ↦ by
          rw [map_mul, map_mul]
          exact ((hlift ξ₁.1 ξ₁.2).choose_spec (corrZeroToEnd hFK hexK ξ₂.1 x)).trans
            (congrArg (corrZeroToEnd hFκ hexκ (hlift ξ₁.1 ξ₁.2).choose)
              ((hlift ξ₂.1 ξ₂.2).choose_spec x))
      map_zero' := huniq (hlift 0 R₀.zero_mem).choose_spec fun x ↦ by
        rw [map_zero, map_zero]; exact map_zero redPic
      map_add' := fun ξ₁ ξ₂ ↦ huniq (hlift (ξ₁.1 + ξ₂.1) (R₀.add_mem ξ₁.2 ξ₂.2)).choose_spec
        fun x ↦ by
          rw [map_add, map_add]
          change redPic (corrZeroToEnd hFK hexK ξ₁.1 x + corrZeroToEnd hFK hexK ξ₂.1 x) =
            corrZeroToEnd hFκ hexκ (hlift ξ₁.1 ξ₁.2).choose (redPic x) +
              corrZeroToEnd hFκ hexκ (hlift ξ₂.1 ξ₂.2).choose (redPic x)
          rw [map_add, (hlift ξ₁.1 ξ₁.2).choose_spec x, (hlift ξ₂.1 ξ₂.2).choose_spec x] }

theorem redCorrRingHom_spec {kK kκ FK Fκ : Type*} [Field kK] [PerfectField kK]
    [Field kκ] [PerfectField kκ] [Field FK] [Field Fκ] [Algebra kK FK] [Algebra kκ Fκ]
    (hFK : IsFunctionField kK FK) (hexK : IsIntegrallyClosedIn kK FK)
    (hFκ : IsFunctionField kκ Fκ) (hexκ : IsIntegrallyClosedIn kκ Fκ)
    (redPic : GeomPicZero hFK hexK →+ GeomPicZero hFκ hexκ)
    (hsurj : Function.Surjective redPic)
    (R₀ : Subring (CorrZero hFK hexK))
    (hlift : ∀ ξ ∈ R₀, ∃ ζ : CorrZero hFκ hexκ,
      ∀ x, redPic (corrZeroToEnd hFK hexK ξ x) = corrZeroToEnd hFκ hexκ ζ (redPic x))
    (ξ : R₀) (x : GeomPicZero hFK hexK) :
    redPic (corrZeroToEnd hFK hexK ξ.1 x) =
      corrZeroToEnd hFκ hexκ (redCorrRingHom hFK hexK hFκ hexκ redPic hsurj R₀ hlift ξ)
        (redPic x) :=
  (hlift ξ.1 ξ.2).choose_spec x

theorem redCorrRingHom_eq_of_compat {kK kκ FK Fκ : Type*} [Field kK] [PerfectField kK]
    [Field kκ] [PerfectField kκ] [Field FK] [Field Fκ] [Algebra kK FK] [Algebra kκ Fκ]
    (hFK : IsFunctionField kK FK) (hexK : IsIntegrallyClosedIn kK FK)
    (hFκ : IsFunctionField kκ Fκ) (hexκ : IsIntegrallyClosedIn kκ Fκ)
    (redPic : GeomPicZero hFK hexK →+ GeomPicZero hFκ hexκ)
    (hsurj : Function.Surjective redPic)
    (R₀ : Subring (CorrZero hFK hexK))
    (hlift : ∀ ξ ∈ R₀, ∃ ζ : CorrZero hFκ hexκ,
      ∀ x, redPic (corrZeroToEnd hFK hexK ξ x) = corrZeroToEnd hFκ hexκ ζ (redPic x))
    (ξ : R₀) (ζ : CorrZero hFκ hexκ)
    (hcompat : ∀ x, redPic (corrZeroToEnd hFK hexK ξ.1 x) =
      corrZeroToEnd hFκ hexκ ζ (redPic x)) :
    redCorrRingHom hFK hexK hFκ hexκ redPic hsurj R₀ hlift ξ = ζ := by
  apply corrZeroToEnd_injective hFκ hexκ
  exact AddMonoidHom.ext fun y ↦ by
    obtain ⟨x, rfl⟩ := hsurj y
    exact (redCorrRingHom_spec hFK hexK hFκ hexκ redPic hsurj R₀ hlift ξ x).symm.trans (hcompat x)

/-- **Unconditional Bridge into `HeckeCorrRepresentation`**: combining a surjective Picard
specialization `redPic` with a faithful characteristic-`0` representation `act` on cusp forms
yields the unique full Hecke algebra reduction homomorphism
`HidaFamily.fullHeckeAlgebraInt M w →+* CorrZero hFκ hexκ`. -/
theorem ringHom_fullHeckeAlgebraInt_of_dvr_reduction {M : ℕ} [NeZero M] {w : ℤ}
    {kK kκ FK Fκ : Type*} [Field kK] [PerfectField kK] [Field kκ] [PerfectField kκ]
    [Field FK] [Field Fκ] [Algebra kK FK] [Algebra kκ Fκ]
    (hFK : IsFunctionField kK FK) (hexK : IsIntegrallyClosedIn kK FK)
    (hFκ : IsFunctionField kκ Fκ) (hexκ : IsIntegrallyClosedIn kκ Fκ)
    (redPic : GeomPicZero hFK hexK →+ GeomPicZero hFκ hexκ)
    (hsurj : Function.Surjective redPic)
    (act : CorrZero hFK hexK →+*
      Module.End ℂ (CuspForm ((CongruenceSubgroup.Gamma1 M).map
        (Matrix.SpecialLinearGroup.mapGL ℝ)) w))
    (hact_inj : Function.Injective act)
    (T₀ : ℕ → CorrZero hFK hexK) (D₀ : (ZMod M)ˣ → CorrZero hFK hexK)
    (T_κ : ℕ → CorrZero hFκ hexκ) (D_κ : (ZMod M)ˣ → CorrZero hFκ hexκ)
    (hT_act : ∀ (q : ℕ) (hq : q.Prime),
      act (T₀ q) = @HeckeRing.GL2.heckeTCuspNat M _ w q ⟨hq.ne_zero⟩)
    (hD_act : ∀ u : (ZMod M)ˣ, act (D₀ u) = diamondOpCusp w u)
    (hT_compat : ∀ (q : ℕ), q.Prime →
      ∀ x, redPic (corrZeroToEnd hFK hexK (T₀ q) x) =
        corrZeroToEnd hFκ hexκ (T_κ q) (redPic x))
    (hD_compat : ∀ u : (ZMod M)ˣ,
      ∀ x, redPic (corrZeroToEnd hFK hexK (D₀ u) x) =
        corrZeroToEnd hFκ hexκ (D_κ u) (redPic x)) :
    ∃! redFull : HidaFamily.fullHeckeAlgebraInt M w →+* CorrZero hFκ hexκ,
      (∀ (q : ℕ) (hq : q.Prime),
        redFull ⟨@HeckeRing.GL2.heckeTCuspNat M _ w q ⟨hq.ne_zero⟩,
          HidaFamily.heckeTCuspNat_mem_fullHeckeAlgebraInt M w hq⟩ = T_κ q) ∧
      ∀ u : (ZMod M)ˣ,
        redFull ⟨diamondOpCusp w u,
          HidaFamily.diamondOpCusp_mem_fullHeckeAlgebraInt M w u⟩ = D_κ u := by
  let S_gen : Set (CorrZero hFK hexK) :=
    { ξ | (∃ q : ℕ, q.Prime ∧ ξ = T₀ q) ∨ ∃ u : (ZMod M)ˣ, ξ = D₀ u }
  let R₀ : Subring (CorrZero hFK hexK) := Subring.closure S_gen
  have hlift : ∀ ξ ∈ R₀, ∃ ζ : CorrZero hFκ hexκ,
      ∀ x, redPic (corrZeroToEnd hFK hexK ξ x) = corrZeroToEnd hFκ hexκ ζ (redPic x) := by
    intro ξ hξ
    induction hξ using Subring.closure_induction with
    | mem x hx =>
      rcases hx with ⟨q, hq, rfl⟩ | ⟨u, rfl⟩
      · exact ⟨T_κ q, hT_compat q hq⟩
      · exact ⟨D_κ u, hD_compat u⟩
    | zero => exact ⟨0, fun x ↦ by rw [map_zero, map_zero]; exact map_zero redPic⟩
    | one => exact ⟨1, fun x ↦ by rw [map_one, map_one]; rfl⟩
    | add x y _ _ ihx ihy =>
      obtain ⟨ζx, hζx⟩ := ihx; obtain ⟨ζy, hζy⟩ := ihy
      exact ⟨ζx + ζy, fun z ↦ by
        rw [map_add, map_add]
        change redPic (corrZeroToEnd hFK hexK x z + corrZeroToEnd hFK hexK y z) =
          corrZeroToEnd hFκ hexκ ζx (redPic z) + corrZeroToEnd hFκ hexκ ζy (redPic z)
        rw [map_add, hζx z, hζy z]⟩
    | neg x _ ihx =>
      obtain ⟨ζx, hζx⟩ := ihx
      exact ⟨-ζx, fun z ↦ by
        rw [map_neg, map_neg]
        change redPic (-corrZeroToEnd hFK hexK x z) = -corrZeroToEnd hFκ hexκ ζx (redPic z)
        rw [map_neg, hζx z]⟩
    | mul x y _ _ ihx ihy =>
      obtain ⟨ζx, hζx⟩ := ihx; obtain ⟨ζy, hζy⟩ := ihy
      exact ⟨ζx * ζy, fun z ↦ by
        rw [map_mul, map_mul]
        exact (hζx (corrZeroToEnd hFK hexK y z)).trans
          (congrArg (corrZeroToEnd hFκ hexκ ζx) (hζy z))⟩
  let red : R₀ →+* CorrZero hFκ hexκ :=
    redCorrRingHom hFK hexK hFκ hexκ redPic hsurj R₀ hlift
  let T₀' : ℕ → R₀ := fun q ↦
    if hq : q.Prime then ⟨T₀ q, Subring.subset_closure (Or.inl ⟨q, hq, rfl⟩)⟩ else 0
  let D₀' : (ZMod M)ˣ → R₀ := fun u ↦ ⟨D₀ u, Subring.subset_closure (Or.inr ⟨u, rfl⟩)⟩
  refine ringHom_fullHeckeAlgebraInt_of_commuting_faithful red (act.comp R₀.subtype)
    (hact_inj.comp Subtype.val_injective) T₀' D₀' T_κ D_κ
    (fun q hq ↦ by simp [T₀', hq, hT_act q hq])
    (fun u ↦ by simp [D₀', hD_act u])
    (fun q hq ↦ by
      simp only [T₀', hq, ↓reduceDIte]
      exact redCorrRingHom_eq_of_compat hFK hexK hFκ hexκ redPic hsurj R₀ hlift _ _
        (hT_compat q hq))
    (fun u ↦ redCorrRingHom_eq_of_compat hFK hexK hFκ hexκ redPic hsurj R₀ hlift _ _
      (hD_compat u))

end CorrespondenceReduction

end PaperLib.GaloisRepresentation.ModularNewform.GaussDivisorReduction
