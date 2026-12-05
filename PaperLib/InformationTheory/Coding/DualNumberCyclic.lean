module

public import PaperLib.Algebra.DualNumber.LocalRing
public import Mathlib.Algebra.DualNumber
public import Mathlib.Algebra.Polynomial.FieldDivision
public import Mathlib.Data.ZMod.Defs
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.RingTheory.PrincipalIdealDomain

import Mathlib.Algebra.Field.ZMod
import Mathlib.FieldTheory.Separable
import Mathlib.Tactic.ComputeDegree

/-!
# Ideal Classification in Cyclic Polynomial Quotients over Dual Numbers

This module classifies all ideals of the ambient cyclic quotient ring
`(DualNumber F)[X] ⧸ Ideal.span {X ^ n - 1}` over a field `F`, building on the local chain-ring
structure and polynomial projections of `PaperLib.Algebra.DualNumber.LocalRing` under standard
Lean axioms:

1. **Quotient ring homomorphisms and infinitesimal kernel**:
   `DualNumber.CyclicCode.quotFstHom`, `DualNumber.CyclicCode.quotInlHom`, and the `R`-linear
   infinitesimal embedding `DualNumber.CyclicCode.epsQuotMap` identifying
   `RingHom.ker (quotFstHom R n)` with `R[X] ⧸ Ideal.span {X ^ n - 1}`.
2. **Complete ideal classification in `(DualNumber F)[X] ⧸ Ideal.span {X ^ n - 1}`**:
   for arbitrary `n ≠ 0`, every ideal `I` is uniquely of the form
   `Ideal.span {↑(g + ε p), ↑(ε a)}` for monic polynomials `a ∣ g ∣ X ^ n - 1` over `F` and
   reduced `p : F[X]` with `p.degree < a.degree` and `a ∣ p * ((X ^ n - 1) / g)`. When `g = a`,
   `g + ε p` divides `X ^ n - 1` in `(DualNumber F)[X]` and `I` is principal.
3. **Coprime-length principal ideal structure and annihilators**:
   when `IsUnit (n : F)`, `(DualNumber F)[X] ⧸ Ideal.span {X ^ n - 1}` is a principal ideal ring
   in which every ideal has a unique canonical generator `↑(g + ε a)` (`= span {↑g, ↑(ε a)}`), and
   `DualNumber.CyclicCode.mul_mk_inlPolyHom_add_eps_mul_eq_zero_iff` characterizes the annihilator
   of `↑(g + ε a)` as `Ideal.span {↑((X ^ n - 1) / a), ↑(ε * ((X ^ n - 1) / g))}`.
4. **Concrete witnesses** over `ZMod 3` (coprime principal ideal quotient) and `ZMod 2`
   (non-coprime ideal whose primary generator does not divide `X ^ 4 - 1` in `(DualNumber F)[X]`).

## Main declarations

* `DualNumber.CyclicCode.quotFstHom`, `DualNumber.CyclicCode.quotInlHom`,
  `DualNumber.CyclicCode.epsQuotMap`, `DualNumber.CyclicCode.ker_quotFstHom`,
  `DualNumber.CyclicCode.range_epsQuotMap_eq_ker`
* `DualNumber.CyclicCode.mk_mem_span_iff_of_dvd`,
  `DualNumber.CyclicCode.dvd_of_eps_inlPolyHom_mem_span`,
  `DualNumber.CyclicCode.mk_mem_span_inlPolyHom_pair_iff`
* `DualNumber.CyclicCode.ideal_cyclicQuot_structure`,
  `DualNumber.CyclicCode.ideal_cyclicQuot_structure_unique`,
  `DualNumber.CyclicCode.ideal_cyclicQuot_eq_span_singleton_of_eq`
* `DualNumber.CyclicCode.isCoprime_div_of_dvd_of_isUnit`,
  `DualNumber.CyclicCode.ideal_span_inlPolyHom_add_eps_mul_eq_pair`,
  `DualNumber.CyclicCode.ideal_cyclicQuot_eq_span_of_isUnit`,
  `DualNumber.CyclicCode.isPrincipalIdealRing_cyclicQuot_of_isUnit`,
  `DualNumber.CyclicCode.mul_mk_inlPolyHom_add_eps_mul_eq_zero_iff`
* `DualNumber.CyclicCode.zmod_three_pir_cyclicQuot_witness`,
  `DualNumber.CyclicCode.zmod_two_noncoprime_not_dvd_witness`
-/

public section

open Polynomial TrivSqZeroExt

namespace DualNumber

namespace CyclicCode

private lemma inlPolyHom_add_eps_mul_mul {R : Type*} [CommRing R] (f₀ f₁ g₀ g₁ : R[X]) :
    (inlPolyHom f₀ + C (eps : DualNumber R) * inlPolyHom f₁) *
        (inlPolyHom g₀ + C (eps : DualNumber R) * inlPolyHom g₁) =
      inlPolyHom (f₀ * g₀) +
        C (eps : DualNumber R) * inlPolyHom (f₀ * g₁ + f₁ * g₀) := by
  have hce :
      (C (eps : DualNumber R) * inlPolyHom f₁) *
        (C (eps : DualNumber R) * inlPolyHom g₁) = 0 := by
    rw [show (C (eps : DualNumber R) * inlPolyHom f₁) *
        (C (eps : DualNumber R) * inlPolyHom g₁) =
        (C (eps : DualNumber R) * C (eps : DualNumber R)) *
          (inlPolyHom f₁ * inlPolyHom g₁) by ring,
      ← C_mul, eps_mul_eps, map_zero, zero_mul]
  calc
    (inlPolyHom f₀ + C (eps : DualNumber R) * inlPolyHom f₁) *
        (inlPolyHom g₀ + C (eps : DualNumber R) * inlPolyHom g₁)
        = inlPolyHom f₀ * inlPolyHom g₀ +
            inlPolyHom f₀ * (C (eps : DualNumber R) * inlPolyHom g₁) +
            C (eps : DualNumber R) * inlPolyHom f₁ * inlPolyHom g₀ +
            (C (eps : DualNumber R) * inlPolyHom f₁) *
              (C (eps : DualNumber R) * inlPolyHom g₁) := by ring
    _ = inlPolyHom (f₀ * g₀) + C (eps : DualNumber R) * inlPolyHom (f₀ * g₁ + f₁ * g₀) := by
        rw [hce, add_zero]
        simp only [map_add, (inlPolyHom : R[X] →+* _).map_mul]
        ring

section QuotientHoms

variable (R : Type*) [CommRing R]

/-- The quotient projection `(DualNumber R)[X] ⧸ span {X^n - 1} →+* R[X] ⧸ span {X^n - 1}`. -/
noncomputable def quotFstHom (n : ℕ) :
    ((DualNumber R)[X] ⧸ Ideal.span ({X ^ n - 1} : Set (DualNumber R)[X])) →+*
      (R[X] ⧸ Ideal.span ({X ^ n - 1} : Set R[X])) :=
  Ideal.quotientMap (Ideal.span ({X ^ n - 1} : Set R[X])) fstPolyHom (by
    rw [Ideal.span_le, Set.singleton_subset_iff, SetLike.mem_coe, Ideal.mem_comap,
      fstPolyHom_X_pow_sub_one]
    exact Ideal.subset_span (Set.mem_singleton _))

/-- Defining equation for `DualNumber.CyclicCode.quotFstHom`. -/
theorem quotFstHom_def (n : ℕ) :
    quotFstHom R n = Ideal.quotientMap (Ideal.span ({X ^ n - 1} : Set R[X])) fstPolyHom (by
      rw [Ideal.span_le, Set.singleton_subset_iff, SetLike.mem_coe, Ideal.mem_comap,
        fstPolyHom_X_pow_sub_one]
      exact Ideal.subset_span (Set.mem_singleton _)) := by
  rfl

/-- The quotient inclusion `R[X] ⧸ span {X^n - 1} →+* (DualNumber R)[X] ⧸ span {X^n - 1}`. -/
noncomputable def quotInlHom (n : ℕ) :
    (R[X] ⧸ Ideal.span ({X ^ n - 1} : Set R[X])) →+*
      ((DualNumber R)[X] ⧸ Ideal.span ({X ^ n - 1} : Set (DualNumber R)[X])) :=
  Ideal.quotientMap (Ideal.span ({X ^ n - 1} : Set (DualNumber R)[X])) inlPolyHom (by
    rw [Ideal.span_le, Set.singleton_subset_iff, SetLike.mem_coe, Ideal.mem_comap,
      inlPolyHom_X_pow_sub_one]
    exact Ideal.subset_span (Set.mem_singleton _))

/-- Defining equation for `DualNumber.CyclicCode.quotInlHom`. -/
theorem quotInlHom_def (n : ℕ) :
    quotInlHom R n = Ideal.quotientMap (Ideal.span ({X ^ n - 1} : Set (DualNumber R)[X]))
      inlPolyHom (by
        rw [Ideal.span_le, Set.singleton_subset_iff, SetLike.mem_coe, Ideal.mem_comap,
          inlPolyHom_X_pow_sub_one]
        exact Ideal.subset_span (Set.mem_singleton _)) := by
  rfl

/-- The `R`-linear infinitesimal embedding
`R[X] ⧸ span {X^n - 1} →ₗ[R] (DualNumber R)[X] ⧸ span {X^n - 1}` sending
`↑q ↦ ↑(C ε * inlPolyHom q)`. -/
noncomputable def epsQuotMap (n : ℕ) :
    (R[X] ⧸ Ideal.span ({X ^ n - 1} : Set R[X])) →ₗ[R]
      ((DualNumber R)[X] ⧸ Ideal.span ({X ^ n - 1} : Set (DualNumber R)[X])) :=
  Submodule.liftQ ((Ideal.span ({X ^ n - 1} : Set R[X])).restrictScalars R)
    ((Ideal.Quotient.mkₐ R (Ideal.span ({X ^ n - 1} : Set (DualNumber R)[X]))).toLinearMap.comp
      epsPolyMap)
    (fun p hp ↦ by
      rw [Submodule.restrictScalars_mem, Ideal.mem_span_singleton] at hp
      obtain ⟨k, rfl⟩ := hp
      rw [LinearMap.mem_ker, LinearMap.comp_apply, AlgHom.toLinearMap_apply,
        Ideal.Quotient.mkₐ_eq_mk, epsPolyMap_apply, (inlPolyHom : R[X] →+* _).map_mul,
        inlPolyHom_X_pow_sub_one, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
      exact ⟨C (eps : DualNumber R) * inlPolyHom k, by ring⟩)

variable {R}

@[simp, grind =]
theorem quotFstHom_mk (n : ℕ) (f : (DualNumber R)[X]) :
    quotFstHom R n (Ideal.Quotient.mk _ f) = Ideal.Quotient.mk _ (fstPolyHom f) := by
  rfl

@[simp, grind =]
theorem quotInlHom_mk (n : ℕ) (f : R[X]) :
    quotInlHom R n (Ideal.Quotient.mk _ f) = Ideal.Quotient.mk _ (inlPolyHom f) := by
  rfl

@[simp, grind =]
theorem epsQuotMap_mk (n : ℕ) (f : R[X]) :
    epsQuotMap R n (Ideal.Quotient.mk _ f) =
      Ideal.Quotient.mk _ (C (eps : DualNumber R) * inlPolyHom f) := by
  change Submodule.liftQ _ _ _ (Submodule.Quotient.mk f) = _
  rw [Submodule.liftQ_apply]
  simp

/-- Left inverse identity `quotFstHom R n ∘ quotInlHom R n = id`. -/
@[simp]
theorem quotFstHom_quotInlHom (n : ℕ) (x : R[X] ⧸ Ideal.span ({X ^ n - 1} : Set R[X])) :
    quotFstHom R n (quotInlHom R n x) = x := by
  obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective x
  rw [quotInlHom_mk, quotFstHom_mk, fstPolyHom_inlPolyHom]

/-- `quotInlHom R n` is injective for every `n : ℕ`. -/
theorem quotInlHom_injective (n : ℕ) : Function.Injective (quotInlHom R n) :=
  Function.LeftInverse.injective (quotFstHom_quotInlHom n)

/-- `quotFstHom R n` is surjective for every `n : ℕ`. -/
theorem quotFstHom_surjective (n : ℕ) : Function.Surjective (quotFstHom R n) := fun q ↦ by
  obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective q
  exact ⟨Ideal.Quotient.mk _ (inlPolyHom f), by rw [quotFstHom_mk, fstPolyHom_inlPolyHom]⟩

/-- `epsQuotMap R n` is injective for every `n : ℕ`. -/
theorem epsQuotMap_injective (n : ℕ) : Function.Injective (epsQuotMap R n) := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  obtain ⟨q, rfl⟩ := Ideal.Quotient.mk_surjective x
  rw [epsQuotMap_mk, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton] at hx
  obtain ⟨f, hf⟩ := hx
  have hs := congrArg sndPolyMap hf
  rw [sndPolyMap_eps_mul_inlPolyHom, ← inlPolyHom_X_pow_sub_one, sndPolyMap_inlPolyHom_mul] at hs
  exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr ⟨sndPolyMap f, hs⟩)

/-- `epsQuotMap R n` intertwines multiplication by `↑p` with `quotInlHom R n (↑p)`. -/
theorem epsQuotMap_mul (n : ℕ) (p : R[X]) (y : R[X] ⧸ Ideal.span ({X ^ n - 1} : Set R[X])) :
    epsQuotMap R n (Ideal.Quotient.mk _ p * y) =
      quotInlHom R n (Ideal.Quotient.mk _ p) * epsQuotMap R n y := by
  obtain ⟨q, rfl⟩ := Ideal.Quotient.mk_surjective y
  rw [← map_mul, epsQuotMap_mk, quotInlHom_mk, epsQuotMap_mk, ← map_mul,
    (inlPolyHom : R[X] →+* _).map_mul]
  congr 1; ring

/-- The kernel of `quotFstHom R n` is the principal ideal generated by `↑(C ε)`. -/
theorem ker_quotFstHom (n : ℕ) :
    RingHom.ker (quotFstHom R n) =
      Ideal.span ({Ideal.Quotient.mk _ (C (eps : DualNumber R))} :
        Set ((DualNumber R)[X] ⧸ Ideal.span ({X ^ n - 1} : Set (DualNumber R)[X]))) := by
  apply le_antisymm
  · intro x hx
    obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective x
    rw [RingHom.mem_ker, quotFstHom_mk, Ideal.Quotient.eq_zero_iff_mem,
      Ideal.mem_span_singleton] at hx
    obtain ⟨q, hq⟩ := hx
    have hf :
        f = (X ^ n - 1) * inlPolyHom q + C (eps : DualNumber R) * inlPolyHom (sndPolyMap f) := by
      conv_lhs => rw [eq_inlPolyHom_add_eps_mul f, hq]
      rw [(inlPolyHom : R[X] →+* _).map_mul, inlPolyHom_X_pow_sub_one]
    have hmk :
        Ideal.Quotient.mk (Ideal.span ({X ^ n - 1} : Set (DualNumber R)[X])) f =
          Ideal.Quotient.mk _ (C (eps : DualNumber R)) *
            Ideal.Quotient.mk _ (inlPolyHom (sndPolyMap f)) := by
      rw [← map_mul, Ideal.Quotient.eq]
      have hsub : f - C (eps : DualNumber R) * inlPolyHom (sndPolyMap f) =
          (X ^ n - 1) * inlPolyHom q := by
        conv_lhs => enter [1]; rw [hf]
        ring
      rw [hsub]
      exact Ideal.mem_span_singleton.mpr ⟨inlPolyHom q, rfl⟩
    exact hmk ▸ Ideal.mem_span_singleton.mpr ⟨Ideal.Quotient.mk _ (inlPolyHom (sndPolyMap f)), rfl⟩
  · rw [Ideal.span_le, Set.singleton_subset_iff, SetLike.mem_coe, RingHom.mem_ker,
      quotFstHom_mk, fstPolyHom_eps, map_zero]

/-- The range of `epsQuotMap R n` equals `RingHom.ker (quotFstHom R n)` as an `R`-submodule. -/
theorem range_epsQuotMap_eq_ker (n : ℕ) :
    LinearMap.range (epsQuotMap R n) =
      (RingHom.ker (quotFstHom R n)).restrictScalars R := by
  ext x
  rw [LinearMap.mem_range, Submodule.restrictScalars_mem, ker_quotFstHom, Ideal.mem_span_singleton]
  constructor
  · rintro ⟨y, rfl⟩
    obtain ⟨q, rfl⟩ := Ideal.Quotient.mk_surjective y
    exact ⟨Ideal.Quotient.mk _ (inlPolyHom q), by rw [epsQuotMap_mk, map_mul]⟩
  · rintro ⟨z, rfl⟩
    obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective z
    refine ⟨Ideal.Quotient.mk _ (fstPolyHom f), ?_⟩
    rw [epsQuotMap_mk, ← map_mul]
    congr 1
    calc
      C (eps : DualNumber R) * inlPolyHom (fstPolyHom f)
          = C (eps : DualNumber R) *
              (inlPolyHom (fstPolyHom f) + C (eps : DualNumber R) * inlPolyHom (sndPolyMap f)) := by
            rw [mul_add, ← mul_assoc, ← C_mul, eps_mul_eps, map_zero, zero_mul, add_zero]
      _ = C (eps : DualNumber R) * f := by rw [← eq_inlPolyHom_add_eps_mul f]

end QuotientHoms

section IdealStructure

variable {F : Type*} [Field F]

private lemma existsUnique_monic_dvd_of_ideal_le {n : ℕ} [NeZero n]
    (K : Ideal F[X]) (hXn : (X ^ n - 1 : F[X]) ∈ K) :
    ∃! d : F[X], d.Monic ∧ d ∣ (X ^ n - 1 : F[X]) ∧ K = Ideal.span ({d} : Set F[X]) := by
  obtain ⟨d₀, hd₀⟩ := Submodule.IsPrincipal.principal K
  have hXn0 : (X ^ n - 1 : F[X]) ≠ 0 := by
    simpa only [C_1] using (monic_X_pow_sub_C (1 : F) (NeZero.ne n)).ne_zero
  have hd₀_dvd : d₀ ∣ X ^ n - 1 := by rw [hd₀, Ideal.mem_span_singleton] at hXn; exact hXn
  have hd₀_ne : d₀ ≠ 0 := fun h ↦ hXn0 (by simpa [h] using hd₀_dvd)
  let d : F[X] := d₀ * C d₀.leadingCoeff⁻¹
  have hd_monic : d.Monic := monic_mul_leadingCoeff_inv hd₀_ne
  have hd_assoc : Associated d₀ d :=
    ⟨Units.map (C : F →+* F[X]).toMonoidHom
        (Units.mk0 d₀.leadingCoeff⁻¹ (inv_ne_zero (leadingCoeff_ne_zero.mpr hd₀_ne))), rfl⟩
  have hd_span : K = Ideal.span ({d} : Set F[X]) :=
    hd₀.trans (Ideal.span_singleton_eq_span_singleton.mpr hd_assoc)
  refine ⟨d, ⟨hd_monic, hd_assoc.symm.dvd.trans hd₀_dvd, hd_span⟩, fun d' ⟨hd'_m, _, hd'_s⟩ ↦ ?_⟩
  rw [hd_span] at hd'_s
  exact eq_of_monic_of_associated hd'_m hd_monic
    (Ideal.span_singleton_eq_span_singleton.mp hd'_s).symm

/-- When `d ∣ X ^ n - 1` in `F[X]`, a residue class `↑q` lies in `Ideal.span {↑d}` inside
`F[X] ⧸ Ideal.span {X ^ n - 1}` if and only if `d ∣ q` in `F[X]`. -/
theorem mk_mem_span_iff_of_dvd {n : ℕ} {d : F[X]} (hd : d ∣ (X ^ n - 1 : F[X]))
    (q : F[X]) :
    Ideal.Quotient.mk (Ideal.span ({X ^ n - 1} : Set F[X])) q ∈
        Ideal.span ({Ideal.Quotient.mk (Ideal.span ({X ^ n - 1} : Set F[X])) d} :
          Set (F[X] ⧸ Ideal.span ({X ^ n - 1} : Set F[X]))) ↔
      d ∣ q := by
  rw [Ideal.mem_span_singleton]
  constructor
  · rintro ⟨r, hr⟩
    obtain ⟨r₀, rfl⟩ := Ideal.Quotient.mk_surjective r
    rw [← map_mul, Ideal.Quotient.eq, Ideal.mem_span_singleton] at hr
    obtain ⟨k, hk⟩ := hr
    have hq : q = d * r₀ + (X ^ n - 1) * k := by
      simpa [add_comm] using congrArg (· + d * r₀) hk
    exact hq ▸ dvd_add (dvd_mul_right d r₀) (dvd_mul_of_dvd_left hd k)
  · rintro ⟨r₀, rfl⟩
    exact ⟨Ideal.Quotient.mk _ r₀, by rw [map_mul]⟩

private lemma map_quotFstHom_span_pair (n : ℕ) (g a p : F[X]) :
    (Ideal.span
        ({Ideal.Quotient.mk _ (inlPolyHom g + C (eps : DualNumber F) * inlPolyHom p),
          Ideal.Quotient.mk _ (C (eps : DualNumber F) * inlPolyHom a)} :
          Set ((DualNumber F)[X] ⧸ Ideal.span ({X ^ n - 1} : Set (DualNumber F)[X])))).map
        (quotFstHom F n) =
      Ideal.span ({Ideal.Quotient.mk _ g} :
        Set (F[X] ⧸ Ideal.span ({X ^ n - 1} : Set F[X]))) := by
  rw [Ideal.map_span]
  apply le_antisymm
  · rw [Ideal.span_le]
    rintro _ ⟨_, (rfl | rfl), rfl⟩
    · simp only [quotFstHom_mk, map_add, map_mul, fstPolyHom_inlPolyHom, fstPolyHom_eps,
        map_zero, zero_mul, add_zero]
      exact Ideal.subset_span (Set.mem_singleton _)
    · simp only [quotFstHom_mk, map_mul, fstPolyHom_eps, map_zero, zero_mul]
      exact Ideal.zero_mem _
  · rw [Ideal.span_le, Set.singleton_subset_iff, SetLike.mem_coe]
    exact Ideal.subset_span ⟨_, Set.mem_insert _ _, by simp⟩

/-- **General ideal classification in `(DualNumber F)[X] ⧸ span {X^n - 1}`**: for any field `F` and
`n ≠ 0`, every ideal `I` is generated by `g + ε p` and `ε a` for monic polynomials
`a ∣ g ∣ X ^ n - 1` over `F` and `p : F[X]` with `p.degree < a.degree` and
`a ∣ p * ((X ^ n - 1) / g)`. -/
theorem ideal_cyclicQuot_structure {n : ℕ} [NeZero n]
    (I : Ideal ((DualNumber F)[X] ⧸ Ideal.span ({X ^ n - 1} : Set (DualNumber F)[X]))) :
    ∃ g a p : F[X],
      g.Monic ∧ a.Monic ∧ a ∣ g ∧ g ∣ (X ^ n - 1 : F[X]) ∧
      p.degree < a.degree ∧ a ∣ p * ((X ^ n - 1 : F[X]) / g) ∧
      I = Ideal.span
        ({Ideal.Quotient.mk _ (inlPolyHom g + C (eps : DualNumber F) * inlPolyHom p),
          Ideal.Quotient.mk _ (C (eps : DualNumber F) * inlPolyHom a)} :
          Set ((DualNumber F)[X] ⧸ Ideal.span ({X ^ n - 1} : Set (DualNumber F)[X]))) := by
  let Q := (DualNumber F)[X] ⧸ Ideal.span ({X ^ n - 1} : Set (DualNumber F)[X])
  let mkQ := Ideal.Quotient.mk (Ideal.span ({X ^ n - 1} : Set (DualNumber F)[X]))
  let K₁ : Ideal (F[X] ⧸ Ideal.span ({X ^ n - 1} : Set F[X])) := I.map (quotFstHom F n)
  let J₁ : Ideal F[X] := K₁.comap (Ideal.Quotient.mk (Ideal.span ({X ^ n - 1} : Set F[X])))
  have hJ₁_Xn : (X ^ n - 1 : F[X]) ∈ J₁ := by
    change Ideal.Quotient.mk _ (X ^ n - 1 : F[X]) ∈ K₁
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _))]
    exact K₁.zero_mem
  obtain ⟨g, ⟨hg_monic, hg_dvd, hJ₁_span⟩, _⟩ := existsUnique_monic_dvd_of_ideal_le J₁ hJ₁_Xn
  let J₂ : Ideal F[X] :=
    { carrier := {q : F[X] | mkQ (C (eps : DualNumber F) * inlPolyHom q) ∈ I}
      zero_mem' := by simp [mkQ]
      add_mem' := fun ha hb ↦ by simpa [mkQ, map_add, mul_add] using I.add_mem ha hb
      smul_mem' := fun r {q} hq ↦ by
        change mkQ (C (eps : DualNumber F) * inlPolyHom (r * q)) ∈ I
        rw [show C (eps : DualNumber F) * inlPolyHom (r * q) =
            inlPolyHom r * (C (eps : DualNumber F) * inlPolyHom q) by rw [map_mul]; ring, map_mul]
        exact I.mul_mem_left (mkQ (inlPolyHom r)) hq }
  have hJ₂_Xn : (X ^ n - 1 : F[X]) ∈ J₂ := by
    change mkQ (C (eps : DualNumber F) * inlPolyHom (X ^ n - 1)) ∈ I
    rw [inlPolyHom_X_pow_sub_one, mul_comm, show mkQ ((X ^ n - 1) * C (eps : DualNumber F)) = 0 from
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr ⟨_, rfl⟩)]
    exact I.zero_mem
  obtain ⟨a, ⟨ha_monic, _, hJ₂_span⟩, _⟩ := existsUnique_monic_dvd_of_ideal_le J₂ hJ₂_Xn
  have hg_mem_K₁ : Ideal.Quotient.mk (Ideal.span ({X ^ n - 1} : Set F[X])) g ∈ K₁ := by
    change g ∈ J₁; rw [hJ₁_span]; exact Ideal.subset_span (Set.mem_singleton g)
  obtain ⟨y, hyI, hy_fst⟩ :=
    (Ideal.mem_map_iff_of_surjective (quotFstHom F n) (quotFstHom_surjective n)).mp hg_mem_K₁
  obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective y
  rw [quotFstHom_mk, Ideal.Quotient.eq, Ideal.mem_span_singleton] at hy_fst
  obtain ⟨kXn, hkXn⟩ := hy_fst
  have hy_eq : mkQ f = mkQ (inlPolyHom g + C (eps : DualNumber F) * inlPolyHom (sndPolyMap f)) := by
    rw [Ideal.Quotient.eq, Ideal.mem_span_singleton]
    have hf_decomp := eq_inlPolyHom_add_eps_mul f
    have hfst : fstPolyHom f = g + (X ^ n - 1) * kXn := by
      simpa [add_comm] using congrArg (· + g) hkXn
    rw [hfst, map_add, (inlPolyHom : F[X] →+* _).map_mul, inlPolyHom_X_pow_sub_one] at hf_decomp
    refine ⟨inlPolyHom kXn, ?_⟩
    calc
      f - (inlPolyHom g + C (eps : DualNumber F) * inlPolyHom (sndPolyMap f))
          = (inlPolyHom g + (X ^ n - 1) * inlPolyHom kXn +
              C (eps : DualNumber F) * inlPolyHom (sndPolyMap f)) -
            (inlPolyHom g + C (eps : DualNumber F) * inlPolyHom (sndPolyMap f)) := by
            conv_lhs => enter [1]; rw [hf_decomp]
      _ = (X ^ n - 1) * inlPolyHom kXn := by ring
  set p₀ : F[X] := sndPolyMap f
  let p : F[X] := p₀ %ₘ a
  let q : F[X] := p₀ /ₘ a
  have hp_deg : p.degree < a.degree := Polynomial.degree_modByMonic_lt p₀ ha_monic
  have hp₀_eq : p₀ = p + a * q := (Polynomial.modByMonic_add_div p₀ a).symm
  have ha_mem_I : mkQ (C (eps : DualNumber F) * inlPolyHom a) ∈ I := by
    change a ∈ J₂; rw [hJ₂_span]; exact Ideal.subset_span (Set.mem_singleton a)
  have hgp_mem_I : mkQ (inlPolyHom g + C (eps : DualNumber F) * inlPolyHom p) ∈ I := by
    have hsub : mkQ (inlPolyHom g + C (eps : DualNumber F) * inlPolyHom p) =
        mkQ f - mkQ (inlPolyHom q) * mkQ (C (eps : DualNumber F) * inlPolyHom a) := by
      rw [hy_eq, ← map_mul, ← map_sub]
      congr 1
      rw [show p = p₀ - q * a by rw [hp₀_eq]; ring, map_sub, map_mul]; ring
    exact hsub ▸ I.sub_mem hyI (I.mul_mem_left _ ha_mem_I)
  have ha_dvd_g : a ∣ g := by
    have hg_J₂ : g ∈ J₂ := by
      change mkQ (C (eps : DualNumber F) * inlPolyHom g) ∈ I
      have heq : mkQ (C (eps : DualNumber F) * inlPolyHom g) =
          mkQ (C (eps : DualNumber F)) *
            mkQ (inlPolyHom g + C (eps : DualNumber F) * inlPolyHom p) := by
        rw [← map_mul, mul_add, ← mul_assoc, ← C_mul, eps_mul_eps, map_zero, zero_mul, add_zero]
      exact heq ▸ I.mul_mem_left _ hgp_mem_I
    rwa [hJ₂_span, Ideal.mem_span_singleton] at hg_J₂
  have ha_dvd_p : a ∣ p * ((X ^ n - 1 : F[X]) / g) := by
    set h : F[X] := (X ^ n - 1 : F[X]) / g
    have hgh : g * h = X ^ n - 1 := EuclideanDomain.mul_div_cancel' hg_monic.ne_zero hg_dvd
    have hph_J₂ : p * h ∈ J₂ := by
      change mkQ (C (eps : DualNumber F) * inlPolyHom (p * h)) ∈ I
      have heq : mkQ (C (eps : DualNumber F) * inlPolyHom (p * h)) =
          mkQ (inlPolyHom h) * mkQ (inlPolyHom g + C (eps : DualNumber F) * inlPolyHom p) := by
        rw [← map_mul, Ideal.Quotient.eq, Ideal.mem_span_singleton]
        refine ⟨-1, ?_⟩
        rw [mul_add, ← (inlPolyHom : F[X] →+* _).map_mul, mul_comm h g, hgh,
          inlPolyHom_X_pow_sub_one, (inlPolyHom : F[X] →+* _).map_mul]; ring
      exact heq ▸ I.mul_mem_left _ hgp_mem_I
    rwa [hJ₂_span, Ideal.mem_span_singleton] at hph_J₂
  refine ⟨g, a, p, hg_monic, ha_monic, ha_dvd_g, hg_dvd, hp_deg, ha_dvd_p, le_antisymm ?_ ?_⟩
  · intro z hz
    obtain ⟨w, rfl⟩ := Ideal.Quotient.mk_surjective z
    have hwfst : fstPolyHom w ∈ J₁ := Ideal.mem_map_of_mem (quotFstHom F n) hz
    rw [hJ₁_span, Ideal.mem_span_singleton] at hwfst
    obtain ⟨k, hk⟩ := hwfst
    let diff : Q :=
      mkQ w - mkQ (inlPolyHom k) * mkQ (inlPolyHom g + C (eps : DualNumber F) * inlPolyHom p)
    have hdiff_mem : diff ∈ I := I.sub_mem hz (I.mul_mem_left _ hgp_mem_I)
    have hdiff_ker : diff ∈ RingHom.ker (quotFstHom F n) := by
      rw [RingHom.mem_ker]
      dsimp [diff, mkQ]
      rw [map_sub, map_mul, quotFstHom_mk, quotFstHom_mk, quotFstHom_mk, map_add, map_mul,
        fstPolyHom_inlPolyHom, fstPolyHom_inlPolyHom, fstPolyHom_eps, zero_mul,
        add_zero, ← map_mul, hk, mul_comm g k, sub_self]
    rw [ker_quotFstHom, Ideal.mem_span_singleton] at hdiff_ker
    obtain ⟨r, hr⟩ := hdiff_ker
    obtain ⟨rf, rfl⟩ := Ideal.Quotient.mk_surjective r
    have hdiff_eps : diff = mkQ (C (eps : DualNumber F) * inlPolyHom (fstPolyHom rf)) := by
      rw [hr, ← map_mul]
      congr 1
      calc
        C (eps : DualNumber F) * rf
            = C (eps : DualNumber F) *
                (inlPolyHom (fstPolyHom rf) +
                  C (eps : DualNumber F) * inlPolyHom (sndPolyMap rf)) := by
              rw [← eq_inlPolyHom_add_eps_mul rf]
        _ = C (eps : DualNumber F) * inlPolyHom (fstPolyHom rf) := by
              rw [mul_add, ← mul_assoc, ← C_mul, eps_mul_eps, map_zero, zero_mul, add_zero]
    have hrf_J₂ : fstPolyHom rf ∈ J₂ := by
      change mkQ (C (eps : DualNumber F) * inlPolyHom (fstPolyHom rf)) ∈ I
      rwa [← hdiff_eps]
    rw [hJ₂_span, Ideal.mem_span_singleton] at hrf_J₂
    obtain ⟨s, hs⟩ := hrf_J₂
    have hdiff_span : diff ∈ Ideal.span
        ({mkQ (inlPolyHom g + C (eps : DualNumber F) * inlPolyHom p),
          mkQ (C (eps : DualNumber F) * inlPolyHom a)} : Set Q) := by
      have heq : mkQ (C (eps : DualNumber F) * inlPolyHom (a * s)) =
          mkQ (inlPolyHom s) * mkQ (C (eps : DualNumber F) * inlPolyHom a) := by
        dsimp [mkQ]
        rw [← map_mul, (inlPolyHom : F[X] →+* _).map_mul]
        congr 1; ring
      rw [hdiff_eps, hs, heq]
      exact Ideal.mul_mem_left _ _
        (Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
    have hw_eq : mkQ w = diff + mkQ (inlPolyHom k) *
        mkQ (inlPolyHom g + C (eps : DualNumber F) * inlPolyHom p) := by simp [diff]
    exact hw_eq ▸ Ideal.add_mem _ hdiff_span
      (Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_insert _ _)))
  · rw [Ideal.span_le]
    rintro z (rfl | rfl)
    · exact hgp_mem_I
    · exact ha_mem_I

/-- If `a ∣ g ∣ X ^ n - 1`, `g ≠ 0`, and `a ∣ p * ((X ^ n - 1) / g)`, then `↑(ε * inlPolyHom b)`
lies in `Ideal.span {↑(g + ε p), ↑(ε a)}` only if `a ∣ b`. -/
theorem dvd_of_eps_inlPolyHom_mem_span {n : ℕ}
    {g a p b : F[X]} (hg : g ≠ 0) (ha_dvd_g : a ∣ g) (hg_dvd : g ∣ (X ^ n - 1 : F[X]))
    (ha_dvd_p : a ∣ p * ((X ^ n - 1 : F[X]) / g))
    (hmem : Ideal.Quotient.mk (Ideal.span ({X ^ n - 1} : Set (DualNumber F)[X]))
        (C (eps : DualNumber F) * inlPolyHom b) ∈
      Ideal.span
        ({Ideal.Quotient.mk _ (inlPolyHom g + C (eps : DualNumber F) * inlPolyHom p),
          Ideal.Quotient.mk _ (C (eps : DualNumber F) * inlPolyHom a)} :
          Set ((DualNumber F)[X] ⧸ Ideal.span ({X ^ n - 1} : Set (DualNumber F)[X])))) :
    a ∣ b := by
  rw [Ideal.mem_span_pair] at hmem
  obtain ⟨c₁, c₂, hc⟩ := hmem
  obtain ⟨f₁, rfl⟩ := Ideal.Quotient.mk_surjective c₁
  obtain ⟨f₂, rfl⟩ := Ideal.Quotient.mk_surjective c₂
  set h : F[X] := (X ^ n - 1 : F[X]) / g
  have hgh : g * h = X ^ n - 1 := EuclideanDomain.mul_div_cancel' hg hg_dvd
  have hfst : (X ^ n - 1 : F[X]) ∣ fstPolyHom f₁ * g := by
    have h0 := congrArg (quotFstHom F n) hc
    simp only [map_add, map_mul, quotFstHom_mk, fstPolyHom_inlPolyHom, fstPolyHom_eps,
      map_zero, zero_mul, mul_zero, add_zero] at h0
    rw [← map_mul] at h0
    exact Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp h0)
  obtain ⟨q, hq⟩ : h ∣ fstPolyHom f₁ := by
    rw [← hgh, mul_comm g h] at hfst
    obtain ⟨k, hk⟩ := hfst
    exact ⟨k, mul_right_cancel₀ hg (hk.trans (by ring))⟩
  rw [← map_mul, ← map_mul, ← map_add, Ideal.Quotient.eq, Ideal.mem_span_singleton] at hc
  obtain ⟨kXn, hkXn⟩ := hc
  have hdecomp1 :
      f₁ = inlPolyHom (h * q) + C (eps : DualNumber F) * inlPolyHom (sndPolyMap f₁) := by
    conv_lhs => rw [eq_inlPolyHom_add_eps_mul f₁, hq]
  have hlhs :
      f₁ * (inlPolyHom g + C (eps : DualNumber F) * inlPolyHom p) +
          f₂ * (C (eps : DualNumber F) * inlPolyHom a) -
        C (eps : DualNumber F) * inlPolyHom b =
        inlPolyHom ((X ^ n - 1) * q) +
          C (eps : DualNumber F) *
            inlPolyHom (q * (p * h) + sndPolyMap f₁ * g + fstPolyHom f₂ * a - b) := by
    conv_lhs =>
      enter [1, 1]; rw [hdecomp1, inlPolyHom_add_eps_mul_mul]
    conv_lhs =>
      enter [1, 2]; rw [eq_inlPolyHom_add_eps_mul f₂,
        show C (eps : DualNumber F) * inlPolyHom a =
          inlPolyHom 0 + C (eps : DualNumber F) * inlPolyHom a by simp,
        inlPolyHom_add_eps_mul_mul]
    rw [show h * q * g = g * h * q by ring, hgh]
    simp only [mul_zero, zero_add, map_zero, map_sub, map_add, (inlPolyHom : F[X] →+* _).map_mul]
    ring
  have hsnd := congrArg sndPolyMap hkXn
  rw [hlhs, map_add, sndPolyMap_inlPolyHom, zero_add, sndPolyMap_eps_mul_inlPolyHom,
    ← inlPolyHom_X_pow_sub_one n, sndPolyMap_inlPolyHom_mul] at hsnd
  have hb_eq :
      b = q * (p * h) + sndPolyMap f₁ * g + fstPolyHom f₂ * a - (X ^ n - 1) * sndPolyMap kXn := by
    calc
      b = (q * (p * h) + sndPolyMap f₁ * g + fstPolyHom f₂ * a) -
            (q * (p * h) + sndPolyMap f₁ * g + fstPolyHom f₂ * a - b) := by ring
      _ = q * (p * h) + sndPolyMap f₁ * g + fstPolyHom f₂ * a -
            (X ^ n - 1) * sndPolyMap kXn := by rw [hsnd]
  rw [hb_eq]
  refine dvd_sub (dvd_add (dvd_add (dvd_mul_of_dvd_right ha_dvd_p q)
    (dvd_mul_of_dvd_right ha_dvd_g _)) (dvd_mul_left a _))
    (dvd_mul_of_dvd_left (ha_dvd_g.trans hg_dvd) _)

/-- Coordinatewise divisibility criterion for membership in
`Ideal.span {↑(inlPolyHom g), ↑(C ε * inlPolyHom a)}` when `a ∣ g ∣ X ^ n - 1` and `g ≠ 0`. -/
theorem mk_mem_span_inlPolyHom_pair_iff {n : ℕ} {g a : F[X]}
    (hg0 : g ≠ 0) (hag : a ∣ g) (hg : g ∣ (X ^ n - 1 : F[X])) (q : (DualNumber F)[X]) :
    Ideal.Quotient.mk (Ideal.span ({X ^ n - 1} : Set (DualNumber F)[X])) q ∈
        Ideal.span
          ({Ideal.Quotient.mk _ (inlPolyHom g),
            Ideal.Quotient.mk _ (C (eps : DualNumber F) * inlPolyHom a)} :
            Set ((DualNumber F)[X] ⧸ Ideal.span ({X ^ n - 1} : Set (DualNumber F)[X]))) ↔
      g ∣ fstPolyHom q ∧ a ∣ sndPolyMap q := by
  let mkQ := Ideal.Quotient.mk (Ideal.span ({X ^ n - 1} : Set (DualNumber F)[X]))
  have hS : ({mkQ (inlPolyHom g), mkQ (C (eps : DualNumber F) * inlPolyHom a)} : Set _) =
      {mkQ (inlPolyHom g + C (eps : DualNumber F) * inlPolyHom 0),
        mkQ (C (eps : DualNumber F) * inlPolyHom a)} := by simp [mkQ]
  rw [hS]
  constructor
  · intro hq
    have hfst : Ideal.Quotient.mk (Ideal.span ({X ^ n - 1} : Set F[X])) (fstPolyHom q) ∈
        Ideal.span
          ({Ideal.Quotient.mk _ g} : Set (F[X] ⧸ Ideal.span ({X ^ n - 1} : Set F[X]))) := by
      rw [← map_quotFstHom_span_pair n g a 0]
      exact Ideal.mem_map_of_mem (quotFstHom F n) hq
    have hg_dvd_fst : g ∣ fstPolyHom q := (mk_mem_span_iff_of_dvd hg _).mp hfst
    refine ⟨hg_dvd_fst, ?_⟩
    obtain ⟨k, hk⟩ := hg_dvd_fst
    have hsub : mkQ (C (eps : DualNumber F) * inlPolyHom (sndPolyMap q)) ∈
        Ideal.span {mkQ (inlPolyHom g + C (eps : DualNumber F) * inlPolyHom 0),
          mkQ (C (eps : DualNumber F) * inlPolyHom a)} := by
      have heq : mkQ (C (eps : DualNumber F) * inlPolyHom (sndPolyMap q)) =
          mkQ q - mkQ (inlPolyHom k) *
            mkQ (inlPolyHom g + C (eps : DualNumber F) * inlPolyHom 0) := by
        rw [← map_mul, ← map_sub]
        congr 1
        conv_rhs => enter [1]; rw [eq_inlPolyHom_add_eps_mul q, hk]
        simp only [map_zero, mul_zero, add_zero, (inlPolyHom : F[X] →+* _).map_mul]; ring
      exact heq ▸ Ideal.sub_mem _ hq
        (Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_insert _ _)))
    exact dvd_of_eps_inlPolyHom_mem_span hg0 hag hg (by simp) hsub
  · rintro ⟨⟨k₀, hk₀⟩, ⟨k₁, hk₁⟩⟩
    have heq : mkQ q =
        mkQ (inlPolyHom k₀) * mkQ (inlPolyHom g + C (eps : DualNumber F) * inlPolyHom 0) +
          mkQ (inlPolyHom k₁) * mkQ (C (eps : DualNumber F) * inlPolyHom a) := by
      rw [← map_mul, ← map_mul, ← map_add]
      congr 1
      conv_lhs => rw [eq_inlPolyHom_add_eps_mul q, hk₀, hk₁]
      simp only [map_zero, mul_zero, add_zero, (inlPolyHom : F[X] →+* _).map_mul]; ring
    exact heq ▸ Ideal.add_mem _ (Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_insert _ _)))
      (Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))))

/-- Uniqueness of the canonical triple `(g, a, p)` in `ideal_cyclicQuot_structure`. -/
theorem ideal_cyclicQuot_structure_unique {n : ℕ}
    {I : Ideal ((DualNumber F)[X] ⧸ Ideal.span ({X ^ n - 1} : Set (DualNumber F)[X]))}
    {g₁ a₁ p₁ g₂ a₂ p₂ : F[X]}
    (hg₁ : g₁.Monic) (ha₁ : a₁.Monic) (ha₁_g : a₁ ∣ g₁) (hg₁_dvd : g₁ ∣ (X ^ n - 1 : F[X]))
    (hp₁_deg : p₁.degree < a₁.degree) (ha₁_p : a₁ ∣ p₁ * ((X ^ n - 1 : F[X]) / g₁))
    (hI₁ : I = Ideal.span
      ({Ideal.Quotient.mk _ (inlPolyHom g₁ + C (eps : DualNumber F) * inlPolyHom p₁),
        Ideal.Quotient.mk _ (C (eps : DualNumber F) * inlPolyHom a₁)} :
        Set ((DualNumber F)[X] ⧸ Ideal.span ({X ^ n - 1} : Set (DualNumber F)[X]))))
    (hg₂ : g₂.Monic) (ha₂ : a₂.Monic) (ha₂_g : a₂ ∣ g₂) (hg₂_dvd : g₂ ∣ (X ^ n - 1 : F[X]))
    (hp₂_deg : p₂.degree < a₂.degree) (ha₂_p : a₂ ∣ p₂ * ((X ^ n - 1 : F[X]) / g₂))
    (hI₂ : I = Ideal.span
      ({Ideal.Quotient.mk _ (inlPolyHom g₂ + C (eps : DualNumber F) * inlPolyHom p₂),
        Ideal.Quotient.mk _ (C (eps : DualNumber F) * inlPolyHom a₂)} :
        Set ((DualNumber F)[X] ⧸ Ideal.span ({X ^ n - 1} : Set (DualNumber F)[X])))) :
    g₁ = g₂ ∧ a₁ = a₂ ∧ p₁ = p₂ := by
  have h1 := hI₁ ▸ map_quotFstHom_span_pair n g₁ a₁ p₁
  have h2 := hI₂ ▸ map_quotFstHom_span_pair n g₂ a₂ p₂
  have hg_eq : g₁ = g₂ := by
    have h12 : g₁ ∣ g₂ := (mk_mem_span_iff_of_dvd hg₁_dvd g₂).mp
      (by rw [← h1, h2]; exact Ideal.subset_span (Set.mem_singleton _))
    have h21 : g₂ ∣ g₁ := (mk_mem_span_iff_of_dvd hg₂_dvd g₁).mp
      (by rw [← h2, h1]; exact Ideal.subset_span (Set.mem_singleton _))
    exact Polynomial.eq_of_monic_of_associated hg₁ hg₂ (associated_of_dvd_dvd h12 h21)
  subst hg_eq
  have ha_eq : a₁ = a₂ := by
    have ha₂_a₁ : a₂ ∣ a₁ := dvd_of_eps_inlPolyHom_mem_span hg₁.ne_zero ha₂_g hg₂_dvd ha₂_p
      (by rw [← hI₂, hI₁]; exact Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
    have ha₁_a₂ : a₁ ∣ a₂ := dvd_of_eps_inlPolyHom_mem_span hg₁.ne_zero ha₁_g hg₁_dvd ha₁_p
      (by rw [← hI₁, hI₂]; exact Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
    exact Polynomial.eq_of_monic_of_associated ha₁ ha₂ (associated_of_dvd_dvd ha₁_a₂ ha₂_a₁)
  subst ha_eq
  have hp_eq : p₁ = p₂ := by
    have hdiff : Ideal.Quotient.mk (Ideal.span ({X ^ n - 1} : Set (DualNumber F)[X]))
        (C (eps : DualNumber F) * inlPolyHom (p₁ - p₂)) ∈ I := by
      have hsub : Ideal.Quotient.mk (Ideal.span ({X ^ n - 1} : Set (DualNumber F)[X]))
          (C (eps : DualNumber F) * inlPolyHom (p₁ - p₂)) =
          Ideal.Quotient.mk _ (inlPolyHom g₁ + C (eps : DualNumber F) * inlPolyHom p₁) -
            Ideal.Quotient.mk _ (inlPolyHom g₁ + C (eps : DualNumber F) * inlPolyHom p₂) := by
        rw [← map_sub]; congr 1; rw [map_sub, mul_sub]; ring
      rw [hsub]
      exact I.sub_mem (hI₁ ▸ Ideal.subset_span (Set.mem_insert _ _))
        (hI₂ ▸ Ideal.subset_span (Set.mem_insert _ _))
    rw [hI₁] at hdiff
    have hdvd := dvd_of_eps_inlPolyHom_mem_span hg₁.ne_zero ha₁_g hg₁_dvd ha₁_p hdiff
    exact sub_eq_zero.mp (Polynomial.eq_zero_of_dvd_of_degree_lt hdvd
      ((Polynomial.degree_sub_le p₁ p₂).trans_lt (max_lt hp₁_deg hp₂_deg)))
  exact ⟨rfl, rfl, hp_eq⟩

/-- When `g = a`, the ideal generated by `g + ε p` and `ε g` is principal generated by
`g + ε p`, and `inlPolyHom g + C ε * inlPolyHom p` divides `X ^ n - 1` in `(DualNumber F)[X]`. -/
theorem ideal_cyclicQuot_eq_span_singleton_of_eq {n : ℕ}
    {g p : F[X]} (hg : g.Monic) (hg_dvd : g ∣ (X ^ n - 1 : F[X]))
    (hg_p : g ∣ p * ((X ^ n - 1 : F[X]) / g)) :
    (inlPolyHom g + C (eps : DualNumber F) * inlPolyHom p) ∣ (X ^ n - 1 : (DualNumber F)[X]) ∧
      Ideal.span
          ({Ideal.Quotient.mk _ (inlPolyHom g + C (eps : DualNumber F) * inlPolyHom p),
            Ideal.Quotient.mk _ (C (eps : DualNumber F) * inlPolyHom g)} :
            Set ((DualNumber F)[X] ⧸ Ideal.span ({X ^ n - 1} : Set (DualNumber F)[X]))) =
        Ideal.span
          ({Ideal.Quotient.mk _ (inlPolyHom g + C (eps : DualNumber F) * inlPolyHom p)} :
            Set ((DualNumber F)[X] ⧸ Ideal.span ({X ^ n - 1} : Set (DualNumber F)[X]))) := by
  constructor
  · set h : F[X] := (X ^ n - 1 : F[X]) / g
    have hgh : g * h = X ^ n - 1 := EuclideanDomain.mul_div_cancel' hg.ne_zero hg_dvd
    obtain ⟨k, hk⟩ := hg_p
    refine ⟨inlPolyHom h + C (eps : DualNumber F) * inlPolyHom (-k), ?_⟩
    rw [inlPolyHom_add_eps_mul_mul, hgh, inlPolyHom_X_pow_sub_one,
      show g * -k + p * h = p * h - g * k by ring, ← hk, sub_self, map_zero, mul_zero, add_zero]
  · apply le_antisymm
    · rw [Ideal.span_le]
      rintro z (rfl | rfl)
      · exact Ideal.subset_span (Set.mem_singleton _)
      · have heq : Ideal.Quotient.mk (Ideal.span ({X ^ n - 1} : Set (DualNumber F)[X]))
            (C (eps : DualNumber F) * inlPolyHom g) =
            Ideal.Quotient.mk _ (C (eps : DualNumber F)) *
              Ideal.Quotient.mk _ (inlPolyHom g + C (eps : DualNumber F) * inlPolyHom p) := by
          rw [← map_mul, mul_add, ← mul_assoc, ← C_mul, eps_mul_eps, map_zero, zero_mul, add_zero]
        exact heq ▸ Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_singleton _))
    · rw [Ideal.span_le, Set.singleton_subset_iff, SetLike.mem_coe]
      exact Ideal.subset_span (Set.mem_insert _ _)

/-- When `IsUnit (n : F)` and `g ∣ X ^ n - 1`, `g` and `(X ^ n - 1) / g` are coprime in `F[X]`. -/
theorem isCoprime_div_of_dvd_of_isUnit {n : ℕ} (hn : IsUnit (n : F))
    {g : F[X]} (hg : g ∣ (X ^ n - 1 : F[X])) :
    IsCoprime g ((X ^ n - 1 : F[X]) / g) := by
  have hn0 : (n : F) ≠ 0 := hn.ne_zero
  have hn_ne : n ≠ 0 := by rintro rfl; exact hn0 Nat.cast_zero
  have hsep : (X ^ n - 1 : F[X]).Separable := by
    simpa only [C_1] using Polynomial.separable_X_pow_sub_C (1 : F) hn0 one_ne_zero
  have hg0 : g ≠ 0 := by
    intro h0; subst h0; rw [zero_dvd_iff] at hg
    exact (monic_X_pow_sub_C (1 : F) hn_ne).ne_zero (by simpa [C_1] using hg)
  rw [← EuclideanDomain.mul_div_cancel' hg0 hg] at hsep
  exact hsep.isCoprime

/-- Over a field `F` with `IsUnit (n : F)`, if `g ∣ X ^ n - 1`, then for any `a : F[X]`,
`Ideal.span {↑(g + ε a)} = Ideal.span {↑g, ↑(ε a)}`. -/
theorem ideal_span_inlPolyHom_add_eps_mul_eq_pair {n : ℕ} (hn : IsUnit (n : F))
    {g : F[X]} (hg : g ∣ (X ^ n - 1 : F[X])) (a : F[X]) :
    Ideal.span
        ({Ideal.Quotient.mk (Ideal.span ({X ^ n - 1} : Set (DualNumber F)[X]))
            (inlPolyHom g + C (eps : DualNumber F) * inlPolyHom a)} :
          Set ((DualNumber F)[X] ⧸ Ideal.span ({X ^ n - 1} : Set (DualNumber F)[X]))) =
      Ideal.span
        ({Ideal.Quotient.mk _ (inlPolyHom g),
          Ideal.Quotient.mk _ (C (eps : DualNumber F) * inlPolyHom a)} :
          Set ((DualNumber F)[X] ⧸ Ideal.span ({X ^ n - 1} : Set (DualNumber F)[X]))) := by
  have hn_ne : n ≠ 0 := by rintro rfl; exact hn.ne_zero Nat.cast_zero
  have hg0 : g ≠ 0 := by
    intro h0; subst h0; rw [zero_dvd_iff] at hg
    exact (monic_X_pow_sub_C (1 : F) hn_ne).ne_zero (by simpa [C_1] using hg)
  set h : F[X] := (X ^ n - 1 : F[X]) / g
  have hgh : g * h = X ^ n - 1 := EuclideanDomain.mul_div_cancel' hg0 hg
  obtain ⟨u₁, u₂, hu⟩ := isCoprime_div_of_dvd_of_isUnit hn hg
  let mkQ := Ideal.Quotient.mk (Ideal.span ({X ^ n - 1} : Set (DualNumber F)[X]))
  have heps_a_mem : mkQ (C (eps : DualNumber F) * inlPolyHom a) ∈
      Ideal.span ({mkQ (inlPolyHom g + C (eps : DualNumber F) * inlPolyHom a)} : Set _) := by
    have heq : mkQ (C (eps : DualNumber F) * inlPolyHom a) =
        mkQ (inlPolyHom (u₂ * h) + C (eps : DualNumber F) * inlPolyHom (u₁ * a)) *
          mkQ (inlPolyHom g + C (eps : DualNumber F) * inlPolyHom a) := by
      rw [← map_mul, Ideal.Quotient.eq, Ideal.mem_span_singleton]
      refine ⟨-(inlPolyHom u₂), ?_⟩
      rw [inlPolyHom_add_eps_mul_mul, show u₂ * h * g = u₂ * (g * h) by ring, hgh,
        show u₂ * h * a + u₁ * a * g = (u₁ * g + u₂ * h) * a by ring, hu, one_mul,
        (inlPolyHom : F[X] →+* _).map_mul, inlPolyHom_X_pow_sub_one]
      ring
    exact heq ▸ Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_singleton _))
  apply le_antisymm
  · rw [Ideal.span_le, Set.singleton_subset_iff, SetLike.mem_coe]
    exact Ideal.add_mem _ (Ideal.subset_span (Set.mem_insert _ _))
      (Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
  · rw [Ideal.span_le]
    rintro z (rfl | rfl)
    · have hsum : mkQ (inlPolyHom g) =
          mkQ (inlPolyHom g + C (eps : DualNumber F) * inlPolyHom a) -
            mkQ (C (eps : DualNumber F) * inlPolyHom a) := by
        dsimp [mkQ]; rw [← map_sub]; simp
      exact hsum ▸ Ideal.sub_mem _ (Ideal.subset_span (Set.mem_singleton _)) heps_a_mem
    · exact heps_a_mem

/-- **Coprime ideal classification in `(DualNumber F)[X] ⧸ span {X^n - 1}`**: when `IsUnit (n : F)`,
every ideal `I` equals `Ideal.span {↑(g + ε a)}` and `Ideal.span {↑g, ↑(ε a)}` for unique monic
`a ∣ g ∣ X ^ n - 1` over `F`. -/
theorem ideal_cyclicQuot_eq_span_of_isUnit {n : ℕ} (hn : IsUnit (n : F))
    (I : Ideal ((DualNumber F)[X] ⧸ Ideal.span ({X ^ n - 1} : Set (DualNumber F)[X]))) :
    ∃! p : F[X] × F[X],
      p.1.Monic ∧ p.2.Monic ∧ p.2 ∣ p.1 ∧ p.1 ∣ (X ^ n - 1 : F[X]) ∧
      I = Ideal.span
        ({Ideal.Quotient.mk _ (inlPolyHom p.1 + C (eps : DualNumber F) * inlPolyHom p.2)} :
          Set ((DualNumber F)[X] ⧸ Ideal.span ({X ^ n - 1} : Set (DualNumber F)[X]))) ∧
      I = Ideal.span
        ({Ideal.Quotient.mk _ (inlPolyHom p.1),
          Ideal.Quotient.mk _ (C (eps : DualNumber F) * inlPolyHom p.2)} :
          Set ((DualNumber F)[X] ⧸ Ideal.span ({X ^ n - 1} : Set (DualNumber F)[X]))) := by
  have : NeZero n := ⟨by rintro rfl; exact hn.ne_zero Nat.cast_zero⟩
  obtain ⟨g, a, p, hg, ha, ha_g, hg_dvd, hp_deg, ha_p, hI⟩ := ideal_cyclicQuot_structure I
  have hcop : IsCoprime a ((X ^ n - 1 : F[X]) / g) :=
    (isCoprime_div_of_dvd_of_isUnit hn hg_dvd).of_isCoprime_of_dvd_left ha_g
  have hp0 : p = 0 :=
    Polynomial.eq_zero_of_dvd_of_degree_lt (hcop.dvd_of_dvd_mul_right ha_p) hp_deg
  subst hp0
  have hI0 : I = Ideal.span
      ({Ideal.Quotient.mk _ (inlPolyHom g),
        Ideal.Quotient.mk _ (C (eps : DualNumber F) * inlPolyHom a)} :
        Set ((DualNumber F)[X] ⧸ Ideal.span ({X ^ n - 1} : Set (DualNumber F)[X]))) := by
    simpa using hI
  have hpair := ideal_span_inlPolyHom_add_eps_mul_eq_pair hn hg_dvd a
  refine ⟨(g, a), ⟨hg, ha, ha_g, hg_dvd, hI0.trans hpair.symm, hI0⟩, ?_⟩
  rintro ⟨g', a'⟩ ⟨hg', ha', ha'_g, hg'_dvd, _, hI'⟩
  have ha0_deg : (0 : F[X]).degree < a.degree := by
    rw [degree_zero, bot_lt_iff_ne_bot, degree_ne_bot]; exact ha.ne_zero
  have ha'0_deg : (0 : F[X]).degree < a'.degree := by
    rw [degree_zero, bot_lt_iff_ne_bot, degree_ne_bot]; exact ha'.ne_zero
  have hI'_rw : I = Ideal.span
      ({Ideal.Quotient.mk _ (inlPolyHom g' + C (eps : DualNumber F) * inlPolyHom 0),
        Ideal.Quotient.mk _ (C (eps : DualNumber F) * inlPolyHom a')} :
        Set ((DualNumber F)[X] ⧸ Ideal.span ({X ^ n - 1} : Set (DualNumber F)[X]))) := by
    simpa using hI'
  obtain ⟨rfl, rfl, _⟩ := ideal_cyclicQuot_structure_unique hg ha ha_g hg_dvd ha0_deg
    (by rw [zero_mul]; exact dvd_zero _) hI hg' ha' ha'_g hg'_dvd ha'0_deg
    (by rw [zero_mul]; exact dvd_zero _) hI'_rw
  rfl

/-- When `IsUnit (n : F)`, `(DualNumber F)[X] ⧸ Ideal.span {X ^ n - 1}` is a principal ideal
ring. -/
theorem isPrincipalIdealRing_cyclicQuot_of_isUnit {n : ℕ} (hn : IsUnit (n : F)) :
    IsPrincipalIdealRing
      ((DualNumber F)[X] ⧸ Ideal.span ({X ^ n - 1} : Set (DualNumber F)[X])) := ⟨fun I ↦ by
  obtain ⟨⟨g, a⟩, ⟨_, _, _, _, hI, _⟩, _⟩ := ideal_cyclicQuot_eq_span_of_isUnit hn I
  exact ⟨⟨Ideal.Quotient.mk _ (inlPolyHom g + C (eps : DualNumber F) * inlPolyHom a), hI⟩⟩⟩

/-- **Annihilator of `↑(g + ε a)` in `(DualNumber F)[X] ⧸ span {X^n - 1}`**: when `IsUnit (n : F)`
and `a ∣ g ∣ X ^ n - 1` (with `g, a` monic), a class `↑q` annihilates `↑(g + ε a)` if and only if
`↑q` belongs to `Ideal.span {↑((X ^ n - 1) / a), ↑(ε * ((X ^ n - 1) / g))}`. -/
theorem mul_mk_inlPolyHom_add_eps_mul_eq_zero_iff {n : ℕ} (hn : IsUnit (n : F))
    {g a : F[X]} (hg : g.Monic) (ha : a.Monic) (hag : a ∣ g)
    (hg_dvd : g ∣ (X ^ n - 1 : F[X])) (q : (DualNumber F)[X]) :
    Ideal.Quotient.mk (Ideal.span ({X ^ n - 1} : Set (DualNumber F)[X])) q *
        Ideal.Quotient.mk _ (inlPolyHom g + C (eps : DualNumber F) * inlPolyHom a) = 0 ↔
      Ideal.Quotient.mk _ q ∈ Ideal.span
        ({Ideal.Quotient.mk _ (inlPolyHom ((X ^ n - 1 : F[X]) / a)),
          Ideal.Quotient.mk _ (C (eps : DualNumber F) *
            inlPolyHom ((X ^ n - 1 : F[X]) / g))} :
          Set ((DualNumber F)[X] ⧸ Ideal.span ({X ^ n - 1} : Set (DualNumber F)[X]))) := by
  have hn_ne : n ≠ 0 := by rintro rfl; exact hn.ne_zero Nat.cast_zero
  have hXn0 : (X ^ n - 1 : F[X]) ≠ 0 := by
    simpa only [C_1] using (monic_X_pow_sub_C (1 : F) hn_ne).ne_zero
  have ha_dvd : a ∣ (X ^ n - 1 : F[X]) := hag.trans hg_dvd
  set ha_div : F[X] := (X ^ n - 1 : F[X]) / a
  set hg_div : F[X] := (X ^ n - 1 : F[X]) / g
  have h_a_mul : a * ha_div = X ^ n - 1 := EuclideanDomain.mul_div_cancel' ha.ne_zero ha_dvd
  have h_g_mul : g * hg_div = X ^ n - 1 := EuclideanDomain.mul_div_cancel' hg.ne_zero hg_dvd
  have hha_ne : ha_div ≠ 0 := right_ne_zero_of_mul (h_a_mul.symm ▸ hXn0)
  have hha_dvd : ha_div ∣ (X ^ n - 1 : F[X]) := ⟨a, by rw [← h_a_mul, mul_comm]⟩
  have hhg_hha : hg_div ∣ ha_div := by
    obtain ⟨c, hc⟩ := hag
    refine ⟨c, mul_left_cancel₀ ha.ne_zero ?_⟩
    rw [h_a_mul, ← h_g_mul, hc]; ring
  rw [mk_mem_span_inlPolyHom_pair_iff hha_ne hhg_hha hha_dvd q, ← map_mul,
    Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
  set q₀ : F[X] := fstPolyHom q
  set q₁ : F[X] := sndPolyMap q
  have hprod :
      q * (inlPolyHom g + C (eps : DualNumber F) * inlPolyHom a) =
        inlPolyHom (q₀ * g) + C (eps : DualNumber F) * inlPolyHom (q₀ * a + q₁ * g) := by
    conv_lhs => enter [1]; rw [eq_inlPolyHom_add_eps_mul q]
    exact inlPolyHom_add_eps_mul_mul q₀ q₁ g a
  rw [hprod]
  constructor
  · rintro ⟨r, hr⟩
    have hr_fst := congrArg fstPolyHom hr
    rw [map_add, fstPolyHom_inlPolyHom, fstPolyHom_eps_mul, add_zero, map_mul,
      fstPolyHom_X_pow_sub_one] at hr_fst
    have hr_snd := congrArg sndPolyMap hr
    rw [map_add, sndPolyMap_inlPolyHom, zero_add, sndPolyMap_eps_mul_inlPolyHom,
      ← inlPolyHom_X_pow_sub_one n, sndPolyMap_inlPolyHom_mul] at hr_snd
    have hhg_q₀ : hg_div ∣ q₀ := ⟨fstPolyHom r, mul_left_cancel₀ hg.ne_zero <| by
      rw [mul_comm, hr_fst, ← h_g_mul, mul_assoc]⟩
    obtain ⟨s, hs⟩ := hhg_q₀
    have hhg_q₁g : hg_div ∣ q₁ * g := ⟨g * sndPolyMap r - s * a, by
      calc
        q₁ * g = (q₀ * a + q₁ * g) - q₀ * a := by ring
        _ = (X ^ n - 1) * sndPolyMap r - (hg_div * s) * a := by rw [hr_snd, hs]
        _ = hg_div * (g * sndPolyMap r - s * a) := by rw [← h_g_mul]; ring⟩
    have hhg_q₁ : hg_div ∣ q₁ :=
      (isCoprime_div_of_dvd_of_isUnit hn hg_dvd).symm.dvd_of_dvd_mul_right hhg_q₁g
    obtain ⟨t, ht⟩ := id hhg_q₁
    refine ⟨⟨sndPolyMap r - t, mul_left_cancel₀ ha.ne_zero ?_⟩, hhg_q₁⟩
    calc
      a * q₀ = (q₀ * a + q₁ * g) - q₁ * g := by ring
      _ = (X ^ n - 1) * sndPolyMap r - (hg_div * t) * g := by rw [hr_snd, ht]
      _ = (X ^ n - 1) * (sndPolyMap r - t) := by
          rw [show (hg_div * t) * g = (g * hg_div) * t by ring, h_g_mul]; ring
      _ = a * (ha_div * (sndPolyMap r - t)) := by rw [← h_a_mul, mul_assoc]
  · rintro ⟨⟨u₀, hu₀⟩, ⟨u₁, hu₁⟩⟩
    obtain ⟨c, hc⟩ := hag
    refine ⟨inlPolyHom (u₀ * c) + C (eps : DualNumber F) * inlPolyHom (u₀ + u₁), ?_⟩
    have h1 : q₀ * g = (X ^ n - 1) * (u₀ * c) := by
      rw [hu₀, hc, show ha_div * u₀ * (a * c) = (a * ha_div) * (u₀ * c) by ring, h_a_mul]
    have h2 : q₀ * a + q₁ * g = (X ^ n - 1) * (u₀ + u₁) := by
      rw [hu₀, hu₁, show ha_div * u₀ * a + hg_div * u₁ * g =
        (a * ha_div) * u₀ + (g * hg_div) * u₁ by ring, h_a_mul, h_g_mul]; ring
    rw [h1, h2]
    calc
      inlPolyHom ((X ^ n - 1) * (u₀ * c)) +
          C (eps : DualNumber F) * inlPolyHom ((X ^ n - 1) * (u₀ + u₁))
          = inlPolyHom (X ^ n - 1) * inlPolyHom (u₀ * c) +
              C (eps : DualNumber F) * (inlPolyHom (X ^ n - 1) * inlPolyHom (u₀ + u₁)) := by
            simp only [(inlPolyHom : F[X] →+* _).map_mul]
      _ = (X ^ n - 1) *
            (inlPolyHom (u₀ * c) + C (eps : DualNumber F) * inlPolyHom (u₀ + u₁)) := by
            rw [inlPolyHom_X_pow_sub_one]; ring

end IdealStructure

section ConcreteWitnesses

local instance instFactPrimeTwoCyclic : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

local instance instFactPrimeThreeCyclic : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩

/-- Coprime-length witness over `ZMod 3`: `(DualNumber (ZMod 3))[X] ⧸ Ideal.span {X ^ 2 - 1}` is a
principal ideal ring, and `Ideal.span {↑((X - 1) + ε)}` equals `Ideal.span {↑(X - 1), ↑ε}`. -/
theorem zmod_three_pir_cyclicQuot_witness :
    IsPrincipalIdealRing
        ((DualNumber (ZMod 3))[X] ⧸ Ideal.span ({X ^ 2 - 1} : Set (DualNumber (ZMod 3))[X])) ∧
      Ideal.span
          ({Ideal.Quotient.mk _
              (inlPolyHom (X - 1 : (ZMod 3)[X]) +
                C (eps : DualNumber (ZMod 3)) * inlPolyHom (1 : (ZMod 3)[X]))} :
            Set ((DualNumber (ZMod 3))[X] ⧸
              Ideal.span ({X ^ 2 - 1} : Set (DualNumber (ZMod 3))[X]))) =
        Ideal.span
          ({Ideal.Quotient.mk _ (inlPolyHom (X - 1 : (ZMod 3)[X])),
            Ideal.Quotient.mk _
              (C (eps : DualNumber (ZMod 3)) * inlPolyHom (1 : (ZMod 3)[X]))} :
            Set ((DualNumber (ZMod 3))[X] ⧸
              Ideal.span ({X ^ 2 - 1} : Set (DualNumber (ZMod 3))[X]))) := by
  have hn : IsUnit ((2 : ℕ) : ZMod 3) := by decide
  have hdvd : (X - 1 : (ZMod 3)[X]) ∣ (X ^ 2 - 1 : (ZMod 3)[X]) := ⟨X + 1, by ring⟩
  exact ⟨isPrincipalIdealRing_cyclicQuot_of_isUnit hn,
    ideal_span_inlPolyHom_add_eps_mul_eq_pair hn hdvd 1⟩

/-- Non-coprime-length witness over `ZMod 2`: for `n = 4`, `g = (X + 1) ^ 3`, `a = X + 1`, and
`p = 1`, the factorization `g * a = X ^ 4 - 1` and canonical conditions `a ∣ g`,
`p.degree < a.degree < g.degree`, and `a ∣ p * a` hold, yet
`inlPolyHom g + C ε * inlPolyHom p` does **not** divide `X ^ 4 - 1` in
`(DualNumber (ZMod 2))[X]`. -/
theorem zmod_two_noncoprime_not_dvd_witness :
    let g : (ZMod 2)[X] := (X + 1) ^ 3
    let a : (ZMod 2)[X] := X + 1
    let p : (ZMod 2)[X] := 1
    g.Monic ∧ a.Monic ∧ a ∣ g ∧ g * a = (X ^ 4 - 1 : (ZMod 2)[X]) ∧
      p.degree < a.degree ∧ a.degree < g.degree ∧ a ∣ p * a ∧
      ¬ ((inlPolyHom g + C (eps : DualNumber (ZMod 2)) * inlPolyHom p) ∣
          (X ^ 4 - 1 : (DualNumber (ZMod 2))[X])) := by
  intro g a p
  have ha_mon : a.Monic := monic_X_add_C (1 : ZMod 2)
  have hg_mon : g.Monic := ha_mon.pow 3
  have hag : a ∣ g := ⟨(X + 1) ^ 2, by dsimp [g, a]; ring⟩
  have h2 : (2 : (ZMod 2)[X]) = 0 := by rw [← C_ofNat]; exact map_zero C
  have hX4 : (X + 1 : (ZMod 2)[X]) ^ 4 = X ^ 4 - 1 := sub_eq_zero.mp <| by
    rw [show (X + 1 : (ZMod 2)[X]) ^ 4 - (X ^ 4 - 1) =
      2 * (2 * X ^ 3 + 3 * X ^ 2 + 2 * X + 1) by ring, h2, zero_mul]
  have hga : g * a = X ^ 4 - 1 := by rw [← hX4]; dsimp [g, a]; ring
  have ha_nat : a.natDegree = 1 := by dsimp [a]; compute_degree!
  have hg_nat : g.natDegree = 3 := by dsimp [g]; rw [ha_mon.natDegree_pow]; simpa using ha_nat
  have hp_deg : p.degree < a.degree := by
    rw [show p = (1 : (ZMod 2)[X]) from rfl, degree_one, degree_eq_natDegree ha_mon.ne_zero, ha_nat]
    decide
  have hag_deg : a.degree < g.degree := by
    rw [degree_eq_natDegree ha_mon.ne_zero, degree_eq_natDegree hg_mon.ne_zero, ha_nat, hg_nat]
    decide
  refine ⟨hg_mon, ha_mon, hag, hga, hp_deg, hag_deg, dvd_mul_left a p, ?_⟩
  rintro ⟨q, hq⟩
  have hfst := congrArg fstPolyHom hq
  rw [fstPolyHom_X_pow_sub_one, map_mul, map_add, fstPolyHom_inlPolyHom, fstPolyHom_eps_mul,
    add_zero, ← hga] at hfst
  have hq0 : fstPolyHom q = a := mul_left_cancel₀ hg_mon.ne_zero hfst.symm
  have hsnd := congrArg sndPolyMap hq
  have hprod :
      (inlPolyHom g + C (eps : DualNumber (ZMod 2)) * inlPolyHom p) * q =
        inlPolyHom (g * a) +
          C (eps : DualNumber (ZMod 2)) * inlPolyHom (g * sndPolyMap q + a) := by
    conv_lhs => enter [2]; rw [eq_inlPolyHom_add_eps_mul q, hq0]
    rw [inlPolyHom_add_eps_mul_mul, show p = 1 from rfl, one_mul]
  rw [← inlPolyHom_X_pow_sub_one 4, sndPolyMap_inlPolyHom, hprod, map_add,
    sndPolyMap_inlPolyHom, zero_add, sndPolyMap_eps_mul_inlPolyHom] at hsnd
  have hg_dvd_a : g ∣ a := ⟨-sndPolyMap q, by
    simpa [sub_eq_add_neg] using (congrArg (· - g * sndPolyMap q) hsnd).symm⟩
  have hle := Polynomial.natDegree_le_of_dvd hg_dvd_a ha_mon.ne_zero
  omega

end ConcreteWitnesses

end CyclicCode

end DualNumber
