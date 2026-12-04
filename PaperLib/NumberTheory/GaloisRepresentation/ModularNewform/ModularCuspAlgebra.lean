module

public import PaperLib.NumberTheory.GaloisRepresentation.ModularNewform.ModularTateSplitting
public import Mathlib.RingTheory.RegularLocalRing.Defs

import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.RingTheory.AdicCompletion.AsTensorProduct
import Mathlib.RingTheory.MvPowerSeries.Equiv
import Mathlib.RingTheory.TensorProduct.Quotient
import TauCeti.RingTheory.RegularLocalRing.Basic

/-!
# Commutative Algebra Helpers for Formal Cusp Neighborhoods

This module collects self-contained commutative-algebra lemmas used in the formal analysis of the
infinity chart of `X₁(L)` over a discrete valuation ring:

1. `powerSeries_isSMulRegular_X`: `PowerSeries.X` is a nonzerodivisor on `R⟦X⟧`.
2. `flat_polynomial_powerSeries`: `R⟦X⟧` is flat over `R[X]` for any Noetherian ring `R`.
3. `isIntegrallyClosed_powerSeries_in_away`: `R⟦X⟧` is integrally closed in
   `TateLaurentRing R = R⟦X⟧[X⁻¹]` for any integral domain `R`.
4. `isRegularRing_pi`: a finite product of regular rings is a regular ring.
5. `quotientPowerSeriesPrincipalEquiv` and `tensorQuotientPowerSeriesPrincipalEquiv`:
   `R⟦X⟧ ⧸ (C ϖ) ≃+* (R ⧸ (ϖ))⟦X⟧ ≃+* (R ⧸ (ϖ)) ⊗[R] R⟦X⟧`.
-/

public section

open Polynomial PowerSeries TensorProduct
open PaperLib.GaloisRepresentation.ModularNewform.ModularTateSplitting

namespace PaperLib.GaloisRepresentation.ModularNewform.ModularCuspAlgebra

universe u

/-- `PowerSeries.X` is a nonzerodivisor on `R⟦X⟧` over any commutative ring `R`. -/
theorem powerSeries_isSMulRegular_X (R : Type u) [CommRing R] :
    IsSMulRegular R⟦X⟧ (PowerSeries.X : R⟦X⟧) := by
  intro f g hfg
  ext n
  have h1 := congrArg (PowerSeries.coeff (n + 1)) hfg
  simpa only [smul_eq_mul, PowerSeries.coeff_succ_X_mul] using h1

/-- For any Noetherian commutative ring `R`, `R⟦X⟧` is flat over `R[X]`. -/
theorem flat_polynomial_powerSeries (R : Type u) [CommRing R] [IsNoetherianRing R] :
    Module.Flat R[X] R⟦X⟧ := by
  let ePoly : MvPolynomial Unit R ≃ₐ[R] R[X] := MvPolynomial.uniqueAlgEquiv R Unit
  let I : Ideal (MvPolynomial Unit R) := Ideal.span (Set.range MvPolynomial.X)
  let eComp : MvPowerSeries Unit R ≃ₐ[MvPolynomial Unit R] AdicCompletion I
      (MvPolynomial Unit R) := MvPowerSeries.toAdicCompletionAlgEquiv Unit R
  have : IsNoetherianRing (MvPolynomial Unit R) :=
    isNoetherianRing_of_ringEquiv R[X] ePoly.symm.toRingEquiv
  have : Module.Flat (MvPolynomial Unit R) (AdicCompletion I (MvPolynomial Unit R)) :=
    AdicCompletion.flat_of_isNoetherian I
  have hflat_mv : Module.Flat (MvPolynomial Unit R) (MvPowerSeries Unit R) :=
    Module.Flat.of_linearEquiv eComp.toLinearEquiv
  have hcompat : ∀ (p : MvPolynomial Unit R) (f : PowerSeries R),
      ePoly p • f = p • (f : MvPowerSeries Unit R) := by
    intro p f
    change (algebraMap R[X] R⟦X⟧ (ePoly p)) * f =
      (algebraMap (MvPolynomial Unit R) (MvPowerSeries Unit R) p) * f
    congr 1
    exact (MvPolynomial.toMvPowerSeries_pUnitAlgEquiv (f := p)).symm
  let : Algebra (MvPolynomial Unit R) R[X] := ePoly.toRingHom.toAlgebra
  have hflat_base : Module.Flat R[X] (R[X] ⊗[MvPolynomial Unit R] MvPowerSeries Unit R) :=
    inferInstance
  let bilin : R[X] →ₗ[MvPolynomial Unit R]
      (MvPowerSeries Unit R →ₗ[MvPolynomial Unit R] R⟦X⟧) :=
    { toFun := fun q ↦
        { toFun := fun f ↦ q • (f : PowerSeries R)
          map_add' := fun f₁ f₂ ↦ smul_add q f₁ f₂
          map_smul' := fun p f ↦ by
            change q • (p • (f : MvPowerSeries Unit R)) =
              p • (q • (f : PowerSeries R) : MvPowerSeries Unit R)
            rw [← hcompat p f, ← hcompat p (q • (f : PowerSeries R)), smul_comm] }
      map_add' := fun q₁ q₂ ↦ LinearMap.ext fun f ↦ add_smul q₁ q₂ f
      map_smul' := fun p q ↦ LinearMap.ext fun f ↦ by
        change (ePoly p * q) • (f : PowerSeries R) =
          p • (q • (f : PowerSeries R) : MvPowerSeries Unit R)
        rw [mul_smul, ← hcompat p (q • (f : PowerSeries R))] }
  let eTen : (R[X] ⊗[MvPolynomial Unit R] MvPowerSeries Unit R) ≃ₗ[R[X]] R⟦X⟧ :=
    { toFun := TensorProduct.lift bilin
      invFun := fun f ↦ (1 : R[X]) ⊗ₜ[MvPolynomial Unit R] (f : MvPowerSeries Unit R)
      left_inv := fun z ↦ by
        induction z using TensorProduct.inductionOn with
        | add a b ha hb =>
          change (1 : R[X]) ⊗ₜ[MvPolynomial Unit R] (TensorProduct.lift bilin (a + b)) = a + b
          rw [map_add, tmul_add]
          exact congrArg₂ (· + ·) ha hb
        | tmul q f =>
          simp only [TensorProduct.lift.tmul, bilin, LinearMap.coe_mk, AddHom.coe_mk]
          have hq : q = ePoly (ePoly.symm q) := (ePoly.apply_symm_apply q).symm
          conv_lhs => rw [hq, hcompat]
          rw [← TensorProduct.smul_tmul, Algebra.smul_def, mul_one]
          exact congrArg (· ⊗ₜ[MvPolynomial Unit R] f) hq.symm
      right_inv := fun f ↦ by
        simp only [TensorProduct.lift.tmul, bilin, LinearMap.coe_mk, AddHom.coe_mk, one_smul]
      map_add' := fun _ _ ↦ map_add _ _ _
      map_smul' := fun q z ↦ by
        induction z using TensorProduct.inductionOn with
        | add a b ha hb =>
          simp only [smul_add, map_add] at ha hb ⊢
          rw [ha, hb]
        | tmul q' f =>
          simp only [TensorProduct.smul_tmul', smul_eq_mul, TensorProduct.lift.tmul, bilin,
            LinearMap.coe_mk, AddHom.coe_mk, RingHom.id_apply, mul_smul] }
  exact Module.Flat.of_linearEquiv eTen.symm

/-- Over an integral domain `R`, `R⟦X⟧` is integrally closed in `TateLaurentRing R = R⟦X⟧[X⁻¹]`. -/
theorem isIntegrallyClosed_powerSeries_in_away (R : Type u) [CommRing R] [IsDomain R]
    (z : TateLaurentRing R) (hz : IsIntegral R⟦X⟧ z) :
    z ∈ Set.range (algebraMap R⟦X⟧ (TateLaurentRing R)) := by
  classical
  have hinj : Function.Injective (algebraMap R⟦X⟧ (TateLaurentRing R)) :=
    IsLocalization.injective (M := Submonoid.powers (PowerSeries.X : R⟦X⟧)) (TateLaurentRing R) (by
      rintro _ ⟨k, rfl⟩
      exact mem_nonZeroDivisors_of_ne_zero (pow_ne_zero k PowerSeries.X_ne_zero))
  have hex : ∃ k : ℕ, ∃ f : R⟦X⟧,
      z * algebraMap R⟦X⟧ (TateLaurentRing R) (PowerSeries.X ^ k) =
        algebraMap R⟦X⟧ (TateLaurentRing R) f := by
    obtain ⟨⟨f, ⟨s, ⟨k, hk⟩⟩⟩, hmk⟩ :=
      IsLocalization.surj (Submonoid.powers (PowerSeries.X : R⟦X⟧)) z
    refine ⟨k, f, ?_⟩
    simpa [hk] using hmk
  set k := Nat.find hex
  obtain ⟨f, hf⟩ := Nat.find_spec hex
  change z * algebraMap R⟦X⟧ (TateLaurentRing R) (PowerSeries.X ^ k) =
      algebraMap R⟦X⟧ (TateLaurentRing R) f at hf
  by_cases hk0 : k = 0
  · refine ⟨f, ?_⟩
    rw [hk0, pow_zero, map_one, mul_one] at hf
    exact hf.symm
  · exfalso
    have hf0 : PowerSeries.constantCoeff f ≠ 0 := by
      intro h0
      obtain ⟨g, hg⟩ := PowerSeries.X_dvd_iff.mpr h0
      have hprev : ∃ g' : R⟦X⟧,
          z * algebraMap R⟦X⟧ (TateLaurentRing R) (PowerSeries.X ^ (k - 1)) =
            algebraMap R⟦X⟧ (TateLaurentRing R) g' := by
        refine ⟨g, ?_⟩
        have hXu : IsUnit (algebraMap R⟦X⟧ (TateLaurentRing R) (PowerSeries.X : R⟦X⟧)) :=
          IsLocalization.Away.algebraMap_isUnit (PowerSeries.X : R⟦X⟧)
        apply hXu.mul_right_cancel
        rw [mul_assoc, ← map_mul, ← pow_succ, Nat.sub_add_cancel (Nat.pos_of_ne_zero hk0), hf,
          ← map_mul, mul_comm g, ← hg]
      exact Nat.find_min hex (Nat.sub_lt (Nat.pos_of_ne_zero hk0) Nat.one_pos) hprev
    obtain ⟨p, hp_monic, hpz⟩ := hz
    set n := p.natDegree
    have hcoeff_n : p.coeff n = 1 := hp_monic.leadingCoeff
    have hsum : ∑ i ∈ Finset.range (n + 1),
        algebraMap R⟦X⟧ (TateLaurentRing R) (p.coeff i) * z ^ i = 0 := by
      simpa [Polynomial.eval₂_eq_sum_range, n] using hpz
    have hscaled : algebraMap R⟦X⟧ (TateLaurentRing R)
        (∑ i ∈ Finset.range (n + 1), p.coeff i * f ^ i * PowerSeries.X ^ (k * (n - i))) = 0 := by
      have h1 : (∑ i ∈ Finset.range (n + 1),
          algebraMap R⟦X⟧ (TateLaurentRing R) (p.coeff i) * z ^ i) *
          algebraMap R⟦X⟧ (TateLaurentRing R) (PowerSeries.X ^ (k * n)) = 0 := by
        rw [hsum, zero_mul]
      rw [← h1, map_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hle : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      have hpow : (PowerSeries.X : R⟦X⟧) ^ (k * n) =
          PowerSeries.X ^ (k * i) * PowerSeries.X ^ (k * (n - i)) := by
        rw [← pow_add, ← Nat.mul_add, Nat.add_sub_of_le hle]
      rw [hpow, map_mul, map_mul, map_mul, map_pow]
      have hzi : z ^ i * algebraMap R⟦X⟧ (TateLaurentRing R) (PowerSeries.X ^ (k * i)) =
          (algebraMap R⟦X⟧ (TateLaurentRing R) f) ^ i := by
        rw [pow_mul, map_pow, ← mul_pow, hf]
      calc algebraMap R⟦X⟧ (TateLaurentRing R) (p.coeff i) *
              algebraMap R⟦X⟧ (TateLaurentRing R) f ^ i *
              algebraMap R⟦X⟧ (TateLaurentRing R) (PowerSeries.X ^ (k * (n - i)))
          = algebraMap R⟦X⟧ (TateLaurentRing R) (p.coeff i) *
              (z ^ i * algebraMap R⟦X⟧ (TateLaurentRing R) (PowerSeries.X ^ (k * i))) *
              algebraMap R⟦X⟧ (TateLaurentRing R) (PowerSeries.X ^ (k * (n - i))) := by
              rw [hzi]
        _ = algebraMap R⟦X⟧ (TateLaurentRing R) (p.coeff i) * z ^ i *
              (algebraMap R⟦X⟧ (TateLaurentRing R) (PowerSeries.X ^ (k * i)) *
                algebraMap R⟦X⟧ (TateLaurentRing R) (PowerSeries.X ^ (k * (n - i)))) := by ring
    have hrel : ∑ i ∈ Finset.range (n + 1),
        p.coeff i * f ^ i * PowerSeries.X ^ (k * (n - i)) = 0 :=
      hinj (hscaled.trans (map_zero _).symm)
    have hcc := congrArg PowerSeries.constantCoeff hrel
    rw [map_sum, map_zero, Finset.sum_range_succ] at hcc
    have hlow : ∑ i ∈ Finset.range n,
        PowerSeries.constantCoeff (p.coeff i * f ^ i * PowerSeries.X ^ (k * (n - i))) = 0 := by
      refine Finset.sum_eq_zero fun i hi ↦ ?_
      have hpos : 0 < k * (n - i) :=
        Nat.mul_pos (Nat.pos_of_ne_zero hk0) (Nat.sub_pos_of_lt (Finset.mem_range.mp hi))
      simp only [map_mul, map_pow, PowerSeries.constantCoeff_X, zero_pow hpos.ne', mul_zero]
    rw [hlow, zero_add, Nat.sub_self, mul_zero, pow_zero, mul_one, hcoeff_n, one_mul, map_pow]
      at hcc
    exact pow_ne_zero n hf0 hcc

/-- A finite product of regular rings is a regular ring. -/
theorem isRegularRing_pi {ι : Type*} [Finite ι] (A : ι → Type*) [∀ i, CommRing (A i)]
    [∀ i, IsRegularRing (A i)] : IsRegularRing (∀ i, A i) := by
  classical
  cases nonempty_fintype ι
  have : IsNoetherianRing (∀ i, A i) := inferInstance
  refine ⟨fun P hP ↦ ?_⟩
  let e : ι → (∀ j, A j) := fun i j ↦ if j = i then 1 else 0
  have he_sum : ∑ i : ι, e i = 1 := by
    ext j
    simp [e]
  have hex : ∃ i : ι, e i ∉ P := by
    by_contra hall
    push Not at hall
    exact hP.ne_top ((Ideal.eq_top_iff_one P).mpr (he_sum ▸ P.sum_mem fun i _ ↦ hall i))
  obtain ⟨i, hi⟩ := hex
  have he_mem : ∀ j ≠ i, e j ∈ P := fun j hji ↦ by
    have hprod : e i * e j = 0 := by
      ext k
      simp only [Pi.mul_apply, Pi.zero_apply, e]
      split_ifs with h1 h2
      · exact (hji (h1 ▸ h2).symm).elim
      · simp
      · simp
      · simp
    exact (hP.mem_or_mem (hprod.symm ▸ P.zero_mem)).resolve_left hi
  let π : (∀ j, A j) →+* A i := Pi.evalRingHom A i
  let p : Ideal (A i) := P.map π
  have hcomap : p.comap π = P := by
    refine le_antisymm ?_ Ideal.le_comap_map
    intro f hf
    rw [Ideal.mem_comap] at hf
    have hdecomp : f = e i * f + ∑ j ∈ Finset.univ.erase i, e j * f := by
      have := congrArg (· * f) he_sum
      rw [one_mul, Finset.sum_mul, ← Finset.add_sum_erase _ _ (Finset.mem_univ i)] at this
      exact this.symm
    have hrest : ∑ j ∈ Finset.univ.erase i, e j * f ∈ P :=
      P.sum_mem fun j hj ↦ P.mul_mem_right f (he_mem j (Finset.ne_of_mem_erase hj))
    have hmem_pi : ∀ g : ∀ j, A j, g i = 0 → g ∈ P := fun g hg ↦ by
      have : e i * g = 0 := by
        ext k
        simp only [Pi.mul_apply, Pi.zero_apply, e]
        split_ifs with hk
        · subst hk; simp [hg]
        · simp
      exact (hP.mem_or_mem (this.symm ▸ P.zero_mem)).resolve_left hi
    have h1 : e i * f ∈ P := by
      obtain ⟨g, hgP, hgi⟩ : ∃ g ∈ P, π g = π f := by
        have hsurj : Function.Surjective π := Function.surjective_eval i
        exact (Ideal.mem_map_iff_of_surjective π hsurj).mp hf
      have hdiff : e i * f - e i * g ∈ P :=
        hmem_pi _ (by
          simp only [Pi.sub_apply, Pi.mul_apply, e, ↓reduceIte, one_mul]
          exact sub_eq_zero.mpr hgi.symm)
      have := P.add_mem hdiff (P.mul_mem_left (e i) hgP)
      simpa using this
    rw [hdecomp]
    exact P.add_mem h1 hrest
  have hp_prime : p.IsPrime := by
    have hsurj : Function.Surjective π := Function.surjective_eval i
    have hker : RingHom.ker π ≤ P := fun g hg ↦ by
      have hprod : e i * g = 0 := by
        ext k
        simp only [Pi.mul_apply, Pi.zero_apply, e]
        split_ifs with hk
        · subst hk; rw [one_mul]; exact RingHom.mem_ker.mp hg
        · simp
      exact (hP.mem_or_mem (hprod.symm ▸ P.zero_mem)).resolve_left hi
    exact Ideal.map_isPrime_of_surjective hsurj hker
  let φ : Localization.AtPrime P →+* Localization.AtPrime p :=
    IsLocalization.map (M := P.primeCompl) (T := p.primeCompl) (Localization.AtPrime p) π (by
      intro x hx
      change π x ∉ p
      intro hmem
      exact hx (hcomap ▸ hmem))
  have hunit_i : ∀ a ∈ p.primeCompl,
      IsUnit (algebraMap (∀ j, A j) (Localization.AtPrime P) (Pi.single i a)) := by
    intro a ha
    have hnot : (Pi.single i a : ∀ j, A j) ∉ P := by
      intro hmem
      apply ha
      have : π (Pi.single i a) ∈ p := Ideal.mem_map_of_mem π hmem
      simpa [π] using this
    exact IsLocalization.map_units (M := P.primeCompl) (Localization.AtPrime P) ⟨_, hnot⟩
  let ι : A i →+* Localization.AtPrime P :=
    { toFun := fun a ↦ algebraMap (∀ j, A j) (Localization.AtPrime P) (Pi.single i a)
      map_one' := by
        have hzero : algebraMap (∀ j, A j) (Localization.AtPrime P) (1 - e i) = 0 := by
          have hprod : e i * (1 - e i) = 0 := by
            ext k
            simp only [Pi.mul_apply, Pi.sub_apply, Pi.one_apply, Pi.zero_apply, e]
            split_ifs <;> simp
          have hu : IsUnit (algebraMap (∀ j, A j) (Localization.AtPrime P) (e i)) :=
            IsLocalization.map_units (M := P.primeCompl) (Localization.AtPrime P) ⟨e i, hi⟩
          apply hu.mul_left_cancel
          rw [← map_mul, hprod, map_zero, mul_zero]
        have hsing : (Pi.single i (1 : A i) : ∀ j, A j) = e i := by
          ext k
          by_cases hk : k = i
          · subst hk; simp [e]
          · simp [e, hk]
        rw [hsing]
        rw [map_sub, map_one, sub_eq_zero] at hzero
        exact hzero.symm
      map_mul' := fun a b ↦ by rw [← map_mul, Pi.single_mul]
      map_zero' := by rw [Pi.single_zero, map_zero]
      map_add' := fun a b ↦ by rw [← map_add, Pi.single_add] }
  let ψ : Localization.AtPrime p →+* Localization.AtPrime P :=
    IsLocalization.lift (M := p.primeCompl) (g := ι) fun ⟨a, ha⟩ ↦ hunit_i a ha
  have hφψ : φ.comp ψ = RingHom.id _ := by
    apply IsLocalization.ringHom_ext p.primeCompl
    refine RingHom.ext fun a ↦ ?_
    simp only [RingHom.comp_apply, RingHom.id_apply, ψ, IsLocalization.lift_eq]
    change φ (algebraMap (∀ j, A j) (Localization.AtPrime P) (Pi.single i a)) = _
    rw [IsLocalization.map_eq]
    simp [π]
  have hψφ : ψ.comp φ = RingHom.id _ := by
    apply IsLocalization.ringHom_ext P.primeCompl
    refine RingHom.ext fun f ↦ ?_
    simp only [RingHom.comp_apply, RingHom.id_apply, φ, IsLocalization.map_eq, ψ,
      IsLocalization.lift_eq]
    change algebraMap (∀ j, A j) (Localization.AtPrime P) (Pi.single i (f i)) =
      algebraMap (∀ j, A j) (Localization.AtPrime P) f
    have hu : IsUnit (algebraMap (∀ j, A j) (Localization.AtPrime P) (e i)) :=
      IsLocalization.map_units (M := P.primeCompl) (Localization.AtPrime P) ⟨e i, hi⟩
    apply hu.mul_left_cancel
    rw [← map_mul, ← map_mul]
    congr 1
    ext k
    simp only [Pi.mul_apply, e]
    by_cases hk : k = i
    · subst hk; simp
    · simp [hk]
  exact IsRegularLocalRing.of_ringEquiv (RingEquiv.ofRingHom ψ φ hψφ hφψ)

/-- Quotienting `R⟦X⟧` by a principal ideal `(C ϖ)` yields `(R ⧸ (ϖ))⟦X⟧`. -/
noncomputable def quotientPowerSeriesPrincipalEquiv {R : Type u} [CommRing R] (ϖ : R) :
    R⟦X⟧ ⧸ Ideal.span {PowerSeries.C ϖ} ≃+* (R ⧸ Ideal.span {ϖ})⟦X⟧ := by
  let q := Ideal.Quotient.mk (Ideal.span {ϖ})
  let φ : R⟦X⟧ →+* (R ⧸ Ideal.span {ϖ})⟦X⟧ := PowerSeries.map q
  have hsurj : Function.Surjective φ := PowerSeries.map_surjective q Ideal.Quotient.mk_surjective
  have hker : RingHom.ker φ = Ideal.span {PowerSeries.C ϖ} := by
    ext f
    rw [RingHom.mem_ker, Ideal.mem_span_singleton]
    constructor
    · intro hf
      have hdvd : ∀ n : ℕ, ∃ a : R, PowerSeries.coeff n f = ϖ * a := fun n ↦ by
        have h1 : q (PowerSeries.coeff n f) = 0 := by
          simpa [φ, PowerSeries.coeff_map] using congrArg (PowerSeries.coeff n) hf
        rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton] at h1
        exact h1
      choose a ha using hdvd
      refine ⟨PowerSeries.mk a, ?_⟩
      ext n
      rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_mk, ha n]
    · rintro ⟨g, rfl⟩
      ext n
      rw [PowerSeries.coeff_map, PowerSeries.coeff_C_mul, map_mul,
        Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self ϖ), zero_mul, map_zero]
  exact (Ideal.quotEquivOfEq hker.symm).trans (RingHom.quotientKerEquivOfSurjective hsurj)

theorem quotientPowerSeriesPrincipalEquiv_mk {R : Type u} [CommRing R] (ϖ : R) (f : R⟦X⟧) :
    quotientPowerSeriesPrincipalEquiv ϖ (Ideal.Quotient.mk _ f) =
      PowerSeries.map (Ideal.Quotient.mk (Ideal.span {ϖ})) f := by
  dsimp only [quotientPowerSeriesPrincipalEquiv]
  rw [RingEquiv.trans_apply, Ideal.quotEquivOfEq_mk]
  rfl

/-- Tensoring `R⟦X⟧` over `R` with a principal quotient `R ⧸ (ϖ)` yields `(R ⧸ (ϖ))⟦X⟧`. -/
noncomputable def tensorQuotientPowerSeriesPrincipalEquiv {R : Type u} [CommRing R] (ϖ : R) :
    (R ⧸ Ideal.span {ϖ}) ⊗[R] R⟦X⟧ ≃+* (R ⧸ Ideal.span {ϖ})⟦X⟧ := by
  let I : Ideal R := Ideal.span {ϖ}
  have hmap : Ideal.map (algebraMap R R⟦X⟧) I = Ideal.span {PowerSeries.C ϖ} := by
    rw [Ideal.map_span, Set.image_singleton]
    rfl
  exact (Algebra.TensorProduct.comm R (R ⧸ I) R⟦X⟧).toRingEquiv.trans
    ((Algebra.TensorProduct.quotIdealMapEquivTensorQuot R⟦X⟧ I).symm.toRingEquiv.trans
      ((Ideal.quotEquivOfEq hmap).trans (quotientPowerSeriesPrincipalEquiv ϖ)))

theorem tensorQuotientPowerSeriesPrincipalEquiv_tmul {R : Type u} [CommRing R] (ϖ : R)
    (r : R) (f : R⟦X⟧) :
    tensorQuotientPowerSeriesPrincipalEquiv ϖ (Ideal.Quotient.mk (Ideal.span {ϖ}) r ⊗ₜ[R] f) =
      PowerSeries.C (Ideal.Quotient.mk (Ideal.span {ϖ}) r) *
        PowerSeries.map (Ideal.Quotient.mk (Ideal.span {ϖ})) f := by
  have h1 : (Ideal.Quotient.mk (Ideal.span {ϖ}) r : R ⧸ Ideal.span {ϖ}) ⊗ₜ[R] f =
      (Ideal.Quotient.mk (Ideal.span {ϖ}) 1 : R ⧸ Ideal.span {ϖ}) ⊗ₜ[R] (PowerSeries.C r * f) := by
    have hr : (Ideal.Quotient.mk (Ideal.span {ϖ}) r : R ⧸ Ideal.span {ϖ}) =
        r • Ideal.Quotient.mk (Ideal.span {ϖ}) 1 := by
      rw [Algebra.smul_def, map_one, mul_one]; rfl
    rw [hr, TensorProduct.smul_tmul, Algebra.smul_def]
    rfl
  rw [h1]
  have h2 : (Algebra.TensorProduct.quotIdealMapEquivTensorQuot R⟦X⟧ (Ideal.span {ϖ})).symm
      ((PowerSeries.C r * f) ⊗ₜ[R] (1 : R ⧸ Ideal.span {ϖ})) =
      Ideal.Quotient.mk _ (PowerSeries.C r * f) := by
    apply (Algebra.TensorProduct.quotIdealMapEquivTensorQuot R⟦X⟧ (Ideal.span {ϖ})).injective
    rw [AlgEquiv.apply_symm_apply, Algebra.TensorProduct.quotIdealMapEquivTensorQuot_mk]
  dsimp only [tensorQuotientPowerSeriesPrincipalEquiv]
  rw [RingEquiv.trans_apply, RingEquiv.trans_apply, RingEquiv.trans_apply]
  have hcomm : (Algebra.TensorProduct.comm R (R ⧸ Ideal.span {ϖ}) R⟦X⟧).toRingEquiv
      ((Ideal.Quotient.mk (Ideal.span {ϖ}) 1 : R ⧸ Ideal.span {ϖ}) ⊗ₜ[R] (PowerSeries.C r * f)) =
      (PowerSeries.C r * f) ⊗ₜ[R] (1 : R ⧸ Ideal.span {ϖ}) := by
    change (PowerSeries.C r * f) ⊗ₜ[R] Ideal.Quotient.mk (Ideal.span {ϖ}) 1 = _
    rw [map_one]
  rw [hcomm]
  have h2' : (Algebra.TensorProduct.quotIdealMapEquivTensorQuot R⟦X⟧
      (Ideal.span {ϖ})).symm.toRingEquiv
      ((PowerSeries.C r * f) ⊗ₜ[R] (1 : R ⧸ Ideal.span {ϖ})) =
      Ideal.Quotient.mk _ (PowerSeries.C r * f) := h2
  rw [h2', Ideal.quotEquivOfEq_mk, quotientPowerSeriesPrincipalEquiv_mk, map_mul, PowerSeries.map_C]

end PaperLib.GaloisRepresentation.ModularNewform.ModularCuspAlgebra
