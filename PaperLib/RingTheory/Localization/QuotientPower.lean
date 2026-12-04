/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.Module.LocalizedModule.Basic
public import Mathlib.RingTheory.Localization.AtPrime.Basic

/-!
# Localization of Cyclic Quotients and Prime-Power Quotients

This module constructs canonical linear equivalences identifying the localization of a cyclic
quotient ring `Λ ⧸ I` at any multiplicative submonoid `S : Submonoid Λ` with the quotient of the
localized ring `Localization S` by the extended ideal `I.map (algebraMap Λ (Localization S))`,
and specializes this equivalence to powers of a prime ideal `P` at `Localization.AtPrime P`.
All results are proved unconditionally under standard Lean axioms.

## Main definitions

* `PaperLib.Localization.localizedModQuotientEquiv`: canonical `Localization S`-linear
  equivalence `LocalizedModule S (Λ ⧸ I) ≃ₗ[Localization S]
    (Localization S ⧸ I.map (algebraMap Λ (Localization S)))`.
* `PaperLib.Localization.localizedModQuotientPowEquivAtPrime`: prime-power specialization
  `LocalizedModule P.primeCompl (Λ ⧸ P ^ m) ≃ₗ[Localization.AtPrime P]
    (Localization.AtPrime P ⧸ IsLocalRing.maximalIdeal (Localization.AtPrime P) ^ m)`.

## Main results

* `PaperLib.Localization.localizedModQuotientEquiv_mk`,
  `PaperLib.Localization.localizedModQuotientEquiv_symm_mk`: forward and inverse fraction formulas
  for `localizedModQuotientEquiv`.
* `PaperLib.Localization.localizedModQuotientPowEquivAtPrime_mk`,
  `PaperLib.Localization.localizedModQuotientPowEquivAtPrime_symm_mk`: forward and inverse
  fraction formulas for `localizedModQuotientPowEquivAtPrime`.

## References

* [N. Bourbaki, *Commutative Algebra, Chapters 1--7*][bourbaki1989b] (1989), Elements of
  Mathematics, 2nd printing, Springer-Verlag, Berlin, Ch. II, Section 2, ISBN 3-540-19371-5,
  Zbl 0666.13001.
* [H. Matsumura, *Commutative Ring Theory*][matsumura1987] (1987), Cambridge University Press,
  doi:10.1017/cbo9781139171762, ISBN 9781139171762.
* D. Eisenbud, *Commutative Algebra with a View Toward Algebraic Geometry* (1995), Graduate Texts
  in Mathematics 150, Springer-Verlag, New York, Ch. 2, doi:10.1007/978-1-4612-5350-1,
  ISBN 9783540781226.

## Tags

localization, quotient ring, prime ideal, ideal power, localized module
-/

namespace PaperLib.Localization

private lemma isUnit_algebraMap_end_quotient {Λ O : Type*} [CommRing Λ] [CommRing O]
    [Algebra Λ O] (J : Ideal O) {r : Λ} (hr : IsUnit (algebraMap Λ O r)) :
    IsUnit (algebraMap Λ (Module.End Λ (O ⧸ J)) r) := by
  obtain ⟨u, hu⟩ := hr
  let φ : Module.End Λ (O ⧸ J) :=
    { toFun := fun x ↦ (↑u⁻¹ : O) • x
      map_add' := fun _ _ ↦ smul_add _ _ _
      map_smul' := fun c x ↦ by
        change (↑u⁻¹ : O) • (c • x) = c • ((↑u⁻¹ : O) • x)
        rw [← algebraMap_smul O c x, smul_smul, mul_comm, ← smul_smul, algebraMap_smul O c] }
  refine ⟨⟨algebraMap Λ _ r, φ, ?_, ?_⟩, rfl⟩
  · ext x
    rw [mul_apply_eq_comp, Module.algebraMap_end_apply]
    change r • ((↑u⁻¹ : O) • x) = x
    rw [← algebraMap_smul O r, ← hu, smul_smul, Units.mul_inv, one_smul]
  · ext x
    rw [mul_apply_eq_comp]
    change (↑u⁻¹ : O) • (algebraMap Λ (Module.End Λ _) r x) = x
    rw [Module.algebraMap_end_apply, ← algebraMap_smul O r, ← hu, smul_smul, Units.inv_mul,
      one_smul]

private noncomputable def localizedModQuotientFunΛ {Λ : Type*} [CommRing Λ]
    (S : Submonoid Λ) (I : Ideal Λ) :
    LocalizedModule S (Λ ⧸ I) →ₗ[Λ]
      (Localization S ⧸ I.map (algebraMap Λ (Localization S))) :=
  let J := I.map (algebraMap Λ (Localization S))
  let g₀ : Λ →ₗ[Λ] (Localization S ⧸ J) :=
    (Submodule.mkQ J).restrictScalars Λ ∘ₗ (Algebra.linearMap Λ (Localization S))
  have hg₀ : I ≤ LinearMap.ker g₀ := fun x hx ↦ by
    rw [LinearMap.mem_ker]
    change Submodule.mkQ J (algebraMap Λ (Localization S) x) = 0
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    exact Ideal.mem_map_of_mem _ hx
  let g : (Λ ⧸ I) →ₗ[Λ] (Localization S ⧸ J) := Submodule.liftQ I g₀ hg₀
  IsLocalizedModule.lift S (LocalizedModule.mkLinearMap S (Λ ⧸ I)) g
    (fun s ↦ isUnit_algebraMap_end_quotient J (IsLocalization.map_units _ s))

private noncomputable def localizedModQuotientFun {Λ : Type*} [CommRing Λ]
    (S : Submonoid Λ) (I : Ideal Λ) :
    LocalizedModule S (Λ ⧸ I) →ₗ[Localization S]
      (Localization S ⧸ I.map (algebraMap Λ (Localization S))) where
  toFun := localizedModQuotientFunΛ S I
  map_add' := (localizedModQuotientFunΛ S I).map_add
  map_smul' r z := by
    let fΛ := localizedModQuotientFunΛ S I
    obtain ⟨⟨a, t⟩, ha⟩ := IsLocalization.mk'_surjective S r
    dsimp only at ha
    obtain ⟨u, hu⟩ := IsLocalization.map_units (Localization S) t
    have hra : (t : Λ) • r = algebraMap Λ (Localization S) a := by
      rw [← ha, ← algebraMap_smul (Localization S), smul_eq_mul,
        IsLocalization.mk'_spec' (Localization S) a t]
    have hLHS : (u : (Localization S)ˣ) • fΛ (r • z) =
        (u : (Localization S)ˣ) • (r • fΛ z) := by
      calc (u : (Localization S)ˣ) • fΛ (r • z)
          = algebraMap Λ (Localization S) (t : Λ) • fΛ (r • z) := by rw [Units.smul_def, hu]
        _ = (t : Λ) • fΛ (r • z) := algebraMap_smul _ _ _
        _ = fΛ ((t : Λ) • (r • z)) := (fΛ.map_smul (t : Λ) _).symm
        _ = fΛ (((t : Λ) • r) • z) := by rw [← smul_assoc]
        _ = fΛ (algebraMap Λ (Localization S) a • z) := by rw [hra]
        _ = fΛ (a • z) := by rw [algebraMap_smul]
        _ = a • fΛ z := fΛ.map_smul a _
        _ = algebraMap Λ (Localization S) a • fΛ z := (algebraMap_smul _ _ _).symm
        _ = ((t : Λ) • r) • fΛ z := by rw [← hra]
        _ = (t : Λ) • (r • fΛ z) := smul_assoc _ _ _
        _ = algebraMap Λ (Localization S) (t : Λ) • (r • fΛ z) := (algebraMap_smul _ _ _).symm
        _ = (u : (Localization S)ˣ) • (r • fΛ z) := by rw [Units.smul_def, hu]
    exact (inv_smul_smul u _).symm.trans ((congrArg (fun w ↦ (u⁻¹ : _) • w) hLHS).trans
      (inv_smul_smul u _))

private lemma localizedModQuotientFun_mk {Λ : Type*} [CommRing Λ]
    (S : Submonoid Λ) (I : Ideal Λ) (a : Λ) (s : S) :
    localizedModQuotientFun S I (LocalizedModule.mk (Ideal.Quotient.mk I a) s) =
      Ideal.Quotient.mk (I.map (algebraMap Λ (Localization S)))
        (IsLocalization.mk' (Localization S) a s) := by
  let Rₛ := Localization S
  let J := I.map (algebraMap Λ Rₛ)
  let f := localizedModQuotientFun S I
  obtain ⟨u, hu⟩ := IsLocalization.map_units Rₛ s
  have hsm : (s : Λ) • LocalizedModule.mk (Ideal.Quotient.mk I a) s =
      LocalizedModule.mk (Ideal.Quotient.mk I a) 1 := by
    rw [← Submonoid.smul_def, IsLocalizedModule.mk_eq_mk', IsLocalizedModule.mk'_cancel',
      ← IsLocalizedModule.mk'_one S (LocalizedModule.mkLinearMap S (Λ ⧸ I)),
      ← IsLocalizedModule.mk_eq_mk']
  have h1 : f (LocalizedModule.mk (Ideal.Quotient.mk I a) 1) =
      Ideal.Quotient.mk J (algebraMap Λ Rₛ a) := by
    change localizedModQuotientFunΛ S I
      (LocalizedModule.mkLinearMap S (Λ ⧸ I) (Ideal.Quotient.mk I a)) = _
    dsimp only [localizedModQuotientFunΛ]
    rw [IsLocalizedModule.lift_apply]
    rfl
  have heq : (u : Rₛˣ) • f (LocalizedModule.mk (Ideal.Quotient.mk I a) s) =
      (u : Rₛˣ) • Ideal.Quotient.mk J (IsLocalization.mk' Rₛ a s) := by
    calc (u : Rₛˣ) • f (LocalizedModule.mk (Ideal.Quotient.mk I a) s)
        = algebraMap Λ Rₛ (s : Λ) • f (LocalizedModule.mk _ s) := by rw [Units.smul_def, hu]
      _ = f (algebraMap Λ Rₛ (s : Λ) • LocalizedModule.mk _ s) := (f.map_smul _ _).symm
      _ = f ((s : Λ) • LocalizedModule.mk _ s) := by rw [algebraMap_smul]
      _ = f (LocalizedModule.mk (Ideal.Quotient.mk I a) 1) := by rw [hsm]
      _ = Ideal.Quotient.mk J (algebraMap Λ Rₛ a) := h1
      _ = Ideal.Quotient.mk J (algebraMap Λ Rₛ (s : Λ) * IsLocalization.mk' Rₛ a s) := by
          rw [IsLocalization.mk'_spec' Rₛ a s]
      _ = algebraMap Λ Rₛ (s : Λ) • Ideal.Quotient.mk J (IsLocalization.mk' Rₛ a s) := by
          rfl
      _ = (u : Rₛˣ) • Ideal.Quotient.mk J (IsLocalization.mk' Rₛ a s) := by
          rw [Units.smul_def, hu]
  exact (inv_smul_smul u _).symm.trans ((congrArg (fun w ↦ (u⁻¹ : Rₛˣ) • w) heq).trans
    (inv_smul_smul u _))

/-- **Localization of a cyclic quotient ring**: for any commutative ring `Λ`, multiplicative
submonoid `S : Submonoid Λ`, and ideal `I : Ideal Λ`, `LocalizedModule S (Λ ⧸ I)` is canonically
`Localization S`-linearly equivalent to the quotient `Localization S ⧸ I.map (algebraMap Λ _)`. -/
public noncomputable def localizedModQuotientEquiv {Λ : Type*} [CommRing Λ]
    (S : Submonoid Λ) (I : Ideal Λ) :
    LocalizedModule S (Λ ⧸ I) ≃ₗ[Localization S]
      (Localization S ⧸ I.map (algebraMap Λ (Localization S))) := by
  let Rₛ := Localization S
  let J := I.map (algebraMap Λ Rₛ)
  let f := localizedModQuotientFun S I
  let mk1 : LocalizedModule S (Λ ⧸ I) := LocalizedModule.mk (Ideal.Quotient.mk I 1) 1
  let h₀ : Rₛ →ₗ[Rₛ] LocalizedModule S (Λ ⧸ I) := LinearMap.toSpanSingleton Rₛ _ mk1
  have hh₀ : J ≤ LinearMap.ker h₀ := by
    refine Ideal.map_le_iff_le_comap.mpr fun x hx ↦ ?_
    change h₀ (algebraMap Λ Rₛ x) = 0
    rw [LinearMap.toSpanSingleton_apply, algebraMap_smul]
    have hmk : x • mk1 = LocalizedModule.mk (x • Ideal.Quotient.mk I 1) 1 := by
      dsimp only [mk1]
      rw [IsLocalizedModule.mk_eq_mk', ← IsLocalizedModule.mk'_smul, ← IsLocalizedModule.mk_eq_mk']
    have hx0 : x • Ideal.Quotient.mk I 1 = 0 := by
      rw [map_one, Algebra.smul_def, mul_one, Ideal.Quotient.algebraMap_eq,
        Ideal.Quotient.eq_zero_iff_mem]
      exact hx
    rw [hmk, hx0, LocalizedModule.zero_mk]
  let hinv : (Rₛ ⧸ J) →ₗ[Rₛ] LocalizedModule S (Λ ⧸ I) := Submodule.liftQ J h₀ hh₀
  refine LinearEquiv.ofLinearMap f hinv ?_ ?_
  · refine LinearMap.ext fun x ↦ ?_
    obtain ⟨z, rfl⟩ := Submodule.mkQ_surjective J x
    obtain ⟨⟨a, s⟩, hz⟩ := IsLocalization.mk'_surjective S z
    dsimp only at hz
    rw [LinearMap.comp_apply, LinearMap.id_apply, ← hz]
    change f (hinv (Submodule.mkQ J (IsLocalization.mk' Rₛ a s))) = _
    rw [Submodule.mkQ_apply, Submodule.liftQ_apply, LinearMap.toSpanSingleton_apply, f.map_smul]
    have hf1 : f mk1 = 1 := by
      dsimp only [mk1, f]; rw [localizedModQuotientFun_mk, IsLocalization.mk'_one, map_one]; rfl
    rw [hf1]
    exact (Submodule.Quotient.mk_smul J (IsLocalization.mk' Rₛ a s) 1).symm.trans
      (by rw [smul_eq_mul, mul_one])
  · refine LinearMap.ext fun z ↦ ?_
    induction z using LocalizedModule.induction_on with | h m₀ s =>
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective m₀
    rw [LinearMap.comp_apply, LinearMap.id_apply]
    change hinv (f (LocalizedModule.mk (Ideal.Quotient.mk I a) s)) = _
    rw [localizedModQuotientFun_mk]
    change hinv (Submodule.mkQ J (IsLocalization.mk' Rₛ a s)) = _
    rw [Submodule.mkQ_apply, Submodule.liftQ_apply, LinearMap.toSpanSingleton_apply]
    dsimp only [mk1]
    rw [IsLocalizedModule.mk_eq_mk', IsLocalizedModule.mk'_smul_mk', mul_one,
      ← IsLocalizedModule.mk_eq_mk']
    congr 1
    rw [map_one, Algebra.smul_def, mul_one, Ideal.Quotient.algebraMap_eq]

/-- Forward fraction formula for `PaperLib.Localization.localizedModQuotientEquiv`. -/
@[simp, grind =]
public theorem localizedModQuotientEquiv_mk {Λ : Type*} [CommRing Λ]
    (S : Submonoid Λ) (I : Ideal Λ) (a : Λ) (s : S) :
    localizedModQuotientEquiv S I (LocalizedModule.mk (Ideal.Quotient.mk I a) s) =
      Ideal.Quotient.mk (I.map (algebraMap Λ (Localization S)))
        (IsLocalization.mk' (Localization S) a s) :=
  localizedModQuotientFun_mk S I a s

/-- Inverse fraction formula for `PaperLib.Localization.localizedModQuotientEquiv`. -/
@[simp, grind =]
public theorem localizedModQuotientEquiv_symm_mk {Λ : Type*} [CommRing Λ]
    (S : Submonoid Λ) (I : Ideal Λ) (a : Λ) (s : S) :
    (localizedModQuotientEquiv S I).symm
        (Ideal.Quotient.mk (I.map (algebraMap Λ (Localization S)))
          (IsLocalization.mk' (Localization S) a s)) =
      LocalizedModule.mk (Ideal.Quotient.mk I a) s :=
  (localizedModQuotientEquiv S I).symm_apply_eq.mpr
    (localizedModQuotientEquiv_mk S I a s).symm

/-- **Localized quotient-power identification at a prime ideal**: for any commutative ring `Λ`,
prime ideal `P : Ideal Λ`, and `m : ℕ`, `LocalizedModule P.primeCompl (Λ ⧸ P ^ m)` is canonically
`Localization.AtPrime P`-linearly equivalent to
`Localization.AtPrime P ⧸ IsLocalRing.maximalIdeal (Localization.AtPrime P) ^ m`. -/
public noncomputable def localizedModQuotientPowEquivAtPrime {Λ : Type*} [CommRing Λ]
    (P : Ideal Λ) [P.IsPrime] (m : ℕ) :
    LocalizedModule P.primeCompl (Λ ⧸ P ^ m) ≃ₗ[Localization.AtPrime P]
      (Localization.AtPrime P ⧸ IsLocalRing.maximalIdeal (Localization.AtPrime P) ^ m) :=
  (localizedModQuotientEquiv P.primeCompl (P ^ m)).trans
    (Submodule.quotEquivOfEq _ _ (by
      rw [Ideal.map_pow, Localization.AtPrime.map_eq_maximalIdeal]))

/-- Forward fraction formula for `PaperLib.Localization.localizedModQuotientPowEquivAtPrime`. -/
@[simp, grind =]
public theorem localizedModQuotientPowEquivAtPrime_mk {Λ : Type*} [CommRing Λ]
    (P : Ideal Λ) [P.IsPrime] (m : ℕ) (a : Λ) (s : P.primeCompl) :
    localizedModQuotientPowEquivAtPrime P m
        (LocalizedModule.mk (Ideal.Quotient.mk (P ^ m) a) s) =
      Ideal.Quotient.mk (IsLocalRing.maximalIdeal (Localization.AtPrime P) ^ m)
        (IsLocalization.mk' (Localization.AtPrime P) a s) := by
  dsimp only [localizedModQuotientPowEquivAtPrime]
  rw [LinearEquiv.trans_apply, localizedModQuotientEquiv_mk]
  rfl

/-- Inverse fraction formula for `PaperLib.Localization.localizedModQuotientPowEquivAtPrime`. -/
@[simp, grind =]
public theorem localizedModQuotientPowEquivAtPrime_symm_mk {Λ : Type*} [CommRing Λ]
    (P : Ideal Λ) [P.IsPrime] (m : ℕ) (a : Λ) (s : P.primeCompl) :
    (localizedModQuotientPowEquivAtPrime P m).symm
        (Ideal.Quotient.mk (IsLocalRing.maximalIdeal (Localization.AtPrime P) ^ m)
          (IsLocalization.mk' (Localization.AtPrime P) a s)) =
      LocalizedModule.mk (Ideal.Quotient.mk (P ^ m) a) s :=
  (localizedModQuotientPowEquivAtPrime P m).symm_apply_eq.mpr
    (localizedModQuotientPowEquivAtPrime_mk P m a s).symm

section Example

private lemma isPrime_span_three_int : (Ideal.span {(3 : ℤ)}).IsPrime := by
  rw [Ideal.isPrime_iff]
  refine ⟨?_, fun {a b} hab ↦ ?_⟩
  · intro htop
    have h1 : (1 : ℤ) ∈ Ideal.span {(3 : ℤ)} := htop ▸ Submodule.mem_top
    rw [Ideal.mem_span_singleton] at h1
    omega
  · simp only [Ideal.mem_span_singleton] at hab ⊢
    change ((3 : ℕ) : ℤ) ∣ a * b at hab
    change ((3 : ℕ) : ℤ) ∣ a ∨ ((3 : ℕ) : ℤ) ∣ b
    rw [Int.ofNat_dvd_left, Int.natAbs_mul, Nat.dvd_iff_mod_eq_zero, Nat.mul_mod] at hab
    rw [Int.ofNat_dvd_left, Int.ofNat_dvd_left, Nat.dvd_iff_mod_eq_zero, Nat.dvd_iff_mod_eq_zero]
    have hmod (n : ℕ) : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by omega
    rcases hmod a.natAbs with ha | ha | ha <;> rcases hmod b.natAbs with hb | hb | hb <;>
      simp_all

local instance instIsPrimeSpanThreeInt : (Ideal.span {(3 : ℤ)}).IsPrime :=
  isPrime_span_three_int

example :
    Nontrivial
      (LocalizedModule (Ideal.span {(3 : ℤ)}).primeCompl (ℤ ⧸ Ideal.span {(3 : ℤ)} ^ 2)) := by
  have hne : IsLocalRing.maximalIdeal (Localization.AtPrime (Ideal.span {(3 : ℤ)})) ^ 2 ≠ ⊤ := by
    intro htop
    have hmax := IsLocalRing.maximalIdeal.isMaximal (Localization.AtPrime (Ideal.span {(3 : ℤ)}))
    exact hmax.ne_top (top_unique (htop.symm.trans_le (Ideal.pow_le_self (by decide))))
  have hnt :
      Nontrivial
        (Localization.AtPrime (Ideal.span {(3 : ℤ)}) ⧸
          IsLocalRing.maximalIdeal (Localization.AtPrime (Ideal.span {(3 : ℤ)})) ^ 2) :=
    Ideal.Quotient.nontrivial_iff.mpr hne
  exact (localizedModQuotientPowEquivAtPrime (Ideal.span {(3 : ℤ)}) 2).toEquiv.nontrivial_congr.mpr
    hnt

end Example

end PaperLib.Localization
