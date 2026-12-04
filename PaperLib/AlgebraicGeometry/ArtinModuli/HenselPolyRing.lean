module

public import PaperLib.AlgebraicGeometry.ArtinModuli.HenselWeierstrass
public import Mathlib.RingTheory.DiscreteValuationRing.Basic
public import Mathlib.RingTheory.Localization.AtPrime.Basic
public import TauCeti.RingTheory.Henselian.Basic
public import TauCeti.RingTheory.Henselization.Local
public import TauCeti.RingTheory.Henselization.Map
public import TauCeti.RingTheory.Henselization.Noetherian

import Mathlib.RingTheory.Flat.FaithfullyFlat.Algebra
import Mathlib.RingTheory.Localization.Ideal
import Mathlib.RingTheory.MvPowerSeries.NoZeroDivisors
import Mathlib.RingTheory.Nilpotent.Lemmas
import Mathlib.RingTheory.Polynomial.Basic

/-!
# Henselization of Local Polynomial Rings Over a DVR

This module defines the local polynomial ring `polyLocRing V n = V[X₀,…,X_{n-1}]_(𝔪_V, X)`
and its henselization `henselPolyRing V n = (V[X₀,…,X_{n-1}]_(𝔪_V, X))^h`, and establishes
the structural properties needed for Artin's approximation theorem:

1. **Comparison with formal power series** (`henselToSeries`, `henselCompletionEquiv`,
   `henselToSeries_injective`, `isDomain_henselPolyRing`): for a DVR `V` with uniformizer `ϖ`
   and a complete DVR `Λ` over `V` with uniformizer `algebraMap V Λ ϖ` and surjective residue
   field map, `AdicCompletion 𝔪 (henselPolyRing V n)` is identified with
   `MvPowerSeries (Fin n) Λ`, making `henselToSeries V Λ n` injective with exact congruence
   characterization `henselToSeries_mem_pow_iff` and `exists_henselToSeries_sub_mem_pow`.
2. **Functorial automorphisms and inductive inclusions**:
   - `nagataHenselEquiv`: lifts Nagata's polynomial change of variables to `henselPolyRing`,
     compatible with `nagataPowerSeriesEquiv`.
   - `henselPolyStepEval`: evaluates `Polynomial (henselPolyRing V n)` into
     `henselPolyRing V (n + 1)` via `X ↦ X 0` and `X_j ↦ X_{j+1}`, compatible with
     `MvPowerSeries.finSuccEquiv`.

## Main declarations

- Henselian power series: `MvPowerSeries.instHenselianLocalRingFin`.
- Local polynomial rings and henselizations: `polyMaxIdeal`, `polyLocRing`, `henselPolyRing`,
  `polyToHensel`, `polyToSeries`, `polyLocToSeries`, `henselToSeries`,
  `henselPolyRing_ringHom_ext`.
- Power-series ideal-power characterization and DVR completion: `mvSeries_coeff_mem_pow`,
  `mvSeries_mem_pow_of_coeff_mem`, `quotient_pow_bijective_of_dvr`,
  `poly_to_polyLoc_quotient_pow_bijective`, `polyLoc_quotient_pow_bijective`,
  `hensel_quotient_pow_bijective`, `henselCompletionEquiv`, `henselCompletionEquiv_of`,
  `henselToSeries_injective`, `isDomain_henselPolyRing`, `henselToSeries_mem_pow_iff`,
  `exists_henselToSeries_sub_mem_pow`.
- Nagata automorphism and inductive step maps: `nagataLocMap`, `nagataLocMapInv`,
  `nagataHenselEquiv`, `henselToSeries_nagataHenselEquiv`, `polyLocSuccMap`, `henselSuccMap`,
  `henselPolyStepEval`, `henselPolyStepEval_finSuccEquiv`,
  `finSuccEquiv_henselToSeries_henselPolyStepEval`.
-/

@[expose] public section

open IsLocalRing MvPolynomial

universe u

namespace MvPowerSeries

/-- `MvPowerSeries (Fin n) Λ` is a Henselian local ring whenever `Λ` is a local ring that is
`maximalIdeal Λ`-adically complete. -/
noncomputable instance instHenselianLocalRingFin {Λ : Type u} [CommRing Λ] [IsLocalRing Λ]
    (n : ℕ) [IsAdicComplete (maximalIdeal Λ) Λ] :
    HenselianLocalRing (MvPowerSeries (Fin n) Λ) :=
  have : IsAdicComplete (maximalIdeal (MvPowerSeries (Fin n) Λ)) (MvPowerSeries (Fin n) Λ) :=
    TauCeti.AlgebraicGeometry.isAdicComplete_mvPowerSeries_fin n
  TauCeti.IsAdicComplete.henselianLocalRing (MvPowerSeries (Fin n) Λ)

end MvPowerSeries

namespace TauCeti.AlgebraicGeometry

/-! ## Section 1: Local Polynomial Rings and Their Henselizations -/

section BasicDefs

variable (V : Type u) [CommRing V] [IsLocalRing V]

/-- The maximal ideal `(𝔪_V, X₀, …, X_{n-1})` of `MvPolynomial (Fin n) V`. -/
noncomputable def polyMaxIdeal (n : ℕ) : Ideal (MvPolynomial (Fin n) V) :=
  RingHom.ker ((IsLocalRing.residue V).comp (MvPolynomial.eval (0 : Fin n → V)))

/-- A polynomial lies in `polyMaxIdeal V n` iff its constant coefficient lies in
`maximalIdeal V`. -/
theorem mem_polyMaxIdeal_iff {n : ℕ} (p : MvPolynomial (Fin n) V) :
    p ∈ polyMaxIdeal V n ↔ MvPolynomial.constantCoeff p ∈ maximalIdeal V := by
  change (IsLocalRing.residue V) (MvPolynomial.eval (0 : Fin n → V) p) = 0 ↔
    MvPolynomial.constantCoeff p ∈ maximalIdeal V
  rw [MvPolynomial.eval_zero, IsLocalRing.residue_eq_zero_iff]

/-- The ideal `polyMaxIdeal V n` is maximal. -/
instance polyMaxIdeal_isMaximal (n : ℕ) : (polyMaxIdeal V n).IsMaximal := by
  refine RingHom.ker_isMaximal_of_surjective _ fun y => ?_
  obtain ⟨r, rfl⟩ := IsLocalRing.residue_surjective y
  exact ⟨MvPolynomial.C r, by simp⟩

/-- The ideal `polyMaxIdeal V n` is prime. -/
instance polyMaxIdeal_isPrime (n : ℕ) : (polyMaxIdeal V n).IsPrime :=
  (polyMaxIdeal_isMaximal V n).isPrime

/-- A constant polynomial `C r` lies in `polyMaxIdeal V n` iff `r ∈ maximalIdeal V`. -/
theorem C_mem_polyMaxIdeal_iff {n : ℕ} (r : V) :
    MvPolynomial.C r ∈ polyMaxIdeal V n ↔ r ∈ maximalIdeal V := by
  rw [mem_polyMaxIdeal_iff, MvPolynomial.constantCoeff_C]

/-- Every indeterminate `X i` belongs to `polyMaxIdeal V n`. -/
theorem X_mem_polyMaxIdeal {n : ℕ} (i : Fin n) :
    MvPolynomial.X i ∈ polyMaxIdeal V n := by
  rw [mem_polyMaxIdeal_iff, MvPolynomial.constantCoeff_X]
  exact Ideal.zero_mem _

/-- The localization of `V[X₀,…,X_{n-1}]` at `(𝔪_V, X₀,…,X_{n-1})`. -/
noncomputable abbrev polyLocRing (n : ℕ) : Type u :=
  Localization.AtPrime (polyMaxIdeal V n)

/-- The henselization of `V[X₀,…,X_{n-1}]_(𝔪_V, X₀,…,X_{n-1})` along its maximal ideal. -/
noncomputable abbrev henselPolyRing (n : ℕ) : Type u :=
  TauCeti.Henselization.algebra (maximalIdeal (polyLocRing V n))

/-- The canonical map `V[X₀,…,X_{n-1}] →+* henselPolyRing V n`. -/
noncomputable def polyToHensel (n : ℕ) :
    MvPolynomial (Fin n) V →+* henselPolyRing V n :=
  (algebraMap (polyLocRing V n) (henselPolyRing V n)).comp
    (algebraMap (MvPolynomial (Fin n) V) (polyLocRing V n))

/-- Unfolding formula for `polyToHensel V n` as the composite of localization and
henselization. -/
theorem polyToHensel_apply {n : ℕ} (p : MvPolynomial (Fin n) V) :
    polyToHensel V n p =
      algebraMap (polyLocRing V n) (henselPolyRing V n)
        (algebraMap (MvPolynomial (Fin n) V) (polyLocRing V n) p) := rfl

/-- Extending `polyMaxIdeal V n` to `polyLocRing V n` yields its maximal ideal. -/
theorem polyMaxIdeal_map_polyLoc (n : ℕ) :
    (polyMaxIdeal V n).map (algebraMap (MvPolynomial (Fin n) V) (polyLocRing V n)) =
      maximalIdeal (polyLocRing V n) :=
  IsLocalization.AtPrime.map_eq_maximalIdeal (polyMaxIdeal V n) (polyLocRing V n)

/-- Extending `polyMaxIdeal V n` along `polyToHensel V n` yields
`maximalIdeal (henselPolyRing V n)`. -/
theorem polyMaxIdeal_map_polyToHensel (n : ℕ) :
    (polyMaxIdeal V n).map (polyToHensel V n) = maximalIdeal (henselPolyRing V n) := by
  rw [polyToHensel, ← Ideal.map_map, polyMaxIdeal_map_polyLoc,
    TauCeti.Henselization.maximalIdeal_eq_extended]

/-- `polyToHensel V n` maps elements of `polyMaxIdeal V n` into
`maximalIdeal (henselPolyRing V n)`. -/
theorem polyToHensel_mem_maximalIdeal {n : ℕ} {p : MvPolynomial (Fin n) V}
    (hp : p ∈ polyMaxIdeal V n) :
    polyToHensel V n p ∈ maximalIdeal (henselPolyRing V n) := by
  rw [← polyMaxIdeal_map_polyToHensel]
  exact Ideal.mem_map_of_mem _ hp

end BasicDefs

/-! ## Section 2: Maps to Formal Power Series -/

section SeriesMaps

/-- The canonical map `V[X₀,…,X_{n-1}] →+* Λ⟦X₀,…,X_{n-1}⟧`. -/
noncomputable def polyToSeries (V Λ : Type u) [CommRing V] [CommRing Λ] [Algebra V Λ]
    (n : ℕ) : MvPolynomial (Fin n) V →+* MvPowerSeries (Fin n) Λ :=
  MvPolynomial.coeToMvPowerSeries.ringHom.comp (MvPolynomial.map (algebraMap V Λ))

/-- `polyToSeries V Λ n` maps a constant polynomial `C r` to `C (algebraMap V Λ r)`. -/
@[simp]
theorem polyToSeries_C (V Λ : Type u) [CommRing V] [CommRing Λ] [Algebra V Λ]
    {n : ℕ} (r : V) :
    polyToSeries V Λ n (MvPolynomial.C r) = MvPowerSeries.C (algebraMap V Λ r) := by
  simp [polyToSeries, MvPolynomial.coeToMvPowerSeries.ringHom_apply]

/-- `polyToSeries V Λ n` maps each variable `X i` to the power-series variable `X i`. -/
@[simp]
theorem polyToSeries_X (V Λ : Type u) [CommRing V] [CommRing Λ] [Algebra V Λ]
    {n : ℕ} (i : Fin n) :
    polyToSeries V Λ n (MvPolynomial.X i) = MvPowerSeries.X i := by
  simp [polyToSeries, MvPolynomial.coeToMvPowerSeries.ringHom_apply]

/-- The `α`-coefficient of `polyToSeries V Λ n p` is `algebraMap V Λ (p.coeff α)`. -/
@[simp]
theorem coeff_polyToSeries (V Λ : Type u) [CommRing V] [CommRing Λ] [Algebra V Λ]
    {n : ℕ} (α : Fin n →₀ ℕ) (p : MvPolynomial (Fin n) V) :
    MvPowerSeries.coeff α (polyToSeries V Λ n p) = algebraMap V Λ (p.coeff α) := by
  simp [polyToSeries, MvPolynomial.coeToMvPowerSeries.ringHom_apply,
    MvPolynomial.coeff_coe, MvPolynomial.coeff_map]

/-- The constant coefficient of `polyToSeries V Λ n p` is
`algebraMap V Λ (MvPolynomial.constantCoeff p)`. -/
theorem constantCoeff_polyToSeries (V Λ : Type u) [CommRing V] [CommRing Λ] [Algebra V Λ]
    {n : ℕ} (p : MvPolynomial (Fin n) V) :
    MvPowerSeries.constantCoeff (polyToSeries V Λ n p) =
      algebraMap V Λ (MvPolynomial.constantCoeff p) := by
  rw [← MvPowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_polyToSeries,
    MvPolynomial.constantCoeff_eq]

variable (V Λ : Type u) [CommRing V] [IsLocalRing V] [CommRing Λ] [IsLocalRing Λ]
  [Algebra V Λ] [IsLocalHom (algebraMap V Λ)]

omit [IsLocalRing Λ] [IsLocalHom (algebraMap V Λ)] in
/-- A polynomial outside `polyMaxIdeal V n` maps to a unit in `MvPowerSeries (Fin n) Λ`. -/
theorem isUnit_polyToSeries_of_not_mem {n : ℕ} {p : MvPolynomial (Fin n) V}
    (hp : p ∉ polyMaxIdeal V n) : IsUnit (polyToSeries V Λ n p) := by
  rw [mem_polyMaxIdeal_iff, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, not_not] at hp
  rw [MvPowerSeries.isUnit_iff_constantCoeff, constantCoeff_polyToSeries]
  exact hp.map (algebraMap V Λ)

/-- `polyMaxIdeal V n` is contained in the preimage of
`maximalIdeal (MvPowerSeries (Fin n) Λ)` under `polyToSeries V Λ n`. -/
theorem polyMaxIdeal_le_comap_polyToSeries (n : ℕ) :
    polyMaxIdeal V n ≤
      (maximalIdeal (MvPowerSeries (Fin n) Λ)).comap (polyToSeries V Λ n) := by
  intro p hp
  rw [Ideal.mem_comap, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff,
    MvPowerSeries.isUnit_iff_constantCoeff, constantCoeff_polyToSeries]
  intro hu
  have h1 : IsUnit (MvPolynomial.constantCoeff p) := isUnit_of_map_unit (algebraMap V Λ) _ hu
  rw [mem_polyMaxIdeal_iff, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff] at hp
  exact hp h1

/-- The canonical local ring homomorphism `polyLocRing V n →+* Λ⟦X₀,…,X_{n-1}⟧`. -/
noncomputable def polyLocToSeries (n : ℕ) :
    polyLocRing V n →+* MvPowerSeries (Fin n) Λ :=
  IsLocalization.lift (M := (polyMaxIdeal V n).primeCompl)
    (g := polyToSeries V Λ n) (fun y => isUnit_polyToSeries_of_not_mem V Λ y.2)

omit [IsLocalRing Λ] [IsLocalHom (algebraMap V Λ)] in
/-- `polyLocToSeries V Λ n` agrees with `polyToSeries V Λ n` on polynomials. -/
@[simp]
theorem polyLocToSeries_algebraMap {n : ℕ} (p : MvPolynomial (Fin n) V) :
    polyLocToSeries V Λ n (algebraMap (MvPolynomial (Fin n) V) (polyLocRing V n) p) =
      polyToSeries V Λ n p :=
  IsLocalization.lift_eq (M := (polyMaxIdeal V n).primeCompl) _ p

omit [IsLocalRing Λ] [IsLocalHom (algebraMap V Λ)] in
/-- Composing `polyLocToSeries V Λ n` with the localization map recovers `polyToSeries V Λ n`. -/
@[simp]
theorem polyLocToSeries_comp_algebraMap (n : ℕ) :
    (polyLocToSeries V Λ n).comp (algebraMap (MvPolynomial (Fin n) V) (polyLocRing V n)) =
      polyToSeries V Λ n :=
  RingHom.ext (polyLocToSeries_algebraMap V Λ)

/-- `polyLocToSeries V Λ n` is a local ring homomorphism. -/
instance isLocalHom_polyLocToSeries (n : ℕ) : IsLocalHom (polyLocToSeries V Λ n) := by
  refine ((IsLocalRing.local_hom_tfae (polyLocToSeries V Λ n)).out 1 3).mpr ?_
  rw [← polyMaxIdeal_map_polyLoc, Ideal.map_map, polyLocToSeries_comp_algebraMap,
    Ideal.map_le_iff_le_comap]
  exact polyMaxIdeal_le_comap_polyToSeries V Λ n

/-- The canonical local ring homomorphism `henselPolyRing V n →+* Λ⟦X₀,…,X_{n-1}⟧`. -/
noncomputable def henselToSeries (n : ℕ)
    [IsAdicComplete (maximalIdeal Λ) Λ] :
    henselPolyRing V n →+* MvPowerSeries (Fin n) Λ :=
  let : Algebra (polyLocRing V n) (MvPowerSeries (Fin n) Λ) :=
    (polyLocToSeries V Λ n).toAlgebra
  (TauCeti.Henselization.lift (I := maximalIdeal (polyLocRing V n))
    (J := maximalIdeal (MvPowerSeries (Fin n) Λ))
    (IsLocalRing.map_maximalIdeal_le (polyLocToSeries V Λ n))).toRingHom

/-- `henselToSeries V Λ n` agrees with `polyLocToSeries V Λ n` on `polyLocRing V n`. -/
@[simp]
theorem henselToSeries_algebraMap {n : ℕ}
    [IsAdicComplete (maximalIdeal Λ) Λ]
    (r : polyLocRing V n) :
    henselToSeries V Λ n (algebraMap (polyLocRing V n) (henselPolyRing V n) r) =
      polyLocToSeries V Λ n r := by
  let : Algebra (polyLocRing V n) (MvPowerSeries (Fin n) Λ) :=
    (polyLocToSeries V Λ n).toAlgebra
  exact AlgHom.commutes _ r

/-- Composing `henselToSeries V Λ n` with the henselization map recovers
`polyLocToSeries V Λ n`. -/
@[simp]
theorem henselToSeries_comp_algebraMap (n : ℕ)
    [IsAdicComplete (maximalIdeal Λ) Λ] :
    (henselToSeries V Λ n).comp (algebraMap (polyLocRing V n) (henselPolyRing V n)) =
      polyLocToSeries V Λ n :=
  RingHom.ext (henselToSeries_algebraMap V Λ)

/-- `henselToSeries V Λ n` agrees with `polyToSeries V Λ n` on polynomials. -/
@[simp]
theorem henselToSeries_polyToHensel {n : ℕ}
    [IsAdicComplete (maximalIdeal Λ) Λ]
    (p : MvPolynomial (Fin n) V) :
    henselToSeries V Λ n (polyToHensel V n p) = polyToSeries V Λ n p := by
  rw [polyToHensel_apply, henselToSeries_algebraMap, polyLocToSeries_algebraMap]

/-- Composing `henselToSeries V Λ n` with `polyToHensel V n` recovers `polyToSeries V Λ n`. -/
@[simp]
theorem henselToSeries_comp_polyToHensel (n : ℕ)
    [IsAdicComplete (maximalIdeal Λ) Λ] :
    (henselToSeries V Λ n).comp (polyToHensel V n) = polyToSeries V Λ n :=
  RingHom.ext (henselToSeries_polyToHensel V Λ)

/-- `henselToSeries V Λ n` is a local ring homomorphism. -/
instance isLocalHom_henselToSeries (n : ℕ)
    [IsAdicComplete (maximalIdeal Λ) Λ] :
    IsLocalHom (henselToSeries V Λ n) := by
  refine ((IsLocalRing.local_hom_tfae (henselToSeries V Λ n)).out 1 3).mpr ?_
  rw [TauCeti.Henselization.maximalIdeal_eq_extended, TauCeti.Henselization.extended,
    Ideal.map_map, henselToSeries_comp_algebraMap]
  exact IsLocalRing.map_maximalIdeal_le (polyLocToSeries V Λ n)

/-- Two ring homomorphisms out of `henselPolyRing V n` agree if they agree on
`MvPolynomial (Fin n) V` and send the maximal ideal into the Jacobson radical of the target. -/
theorem henselPolyRing_ringHom_ext {n : ℕ} {T : Type*} [CommRing T]
    {g₁ g₂ : henselPolyRing V n →+* T}
    (h : g₁.comp (polyToHensel V n) = g₂.comp (polyToHensel V n))
    (hJ : (maximalIdeal (polyLocRing V n)).map
      (g₁.comp (algebraMap (polyLocRing V n) (henselPolyRing V n))) ≤ Ideal.jacobson ⊥) :
    g₁ = g₂ := by
  apply TauCeti.Henselization.ringHom_ext_of_map_le_jacobson _ hJ
  exact IsLocalization.ringHom_ext (polyMaxIdeal V n).primeCompl (by
    simpa only [RingHom.comp_assoc, polyToHensel] using h)

end SeriesMaps

/-! ## Section 3: Multivariate Power Series Ideal-Power Characterization -/

section MvSeriesPowers

private theorem maximalIdeal_map_ringEquiv {R S : Type*} [CommRing R] [IsLocalRing R]
    [CommRing S] [IsLocalRing S] (e : R ≃+* S) :
    (maximalIdeal R).map e.toRingHom = maximalIdeal S := by
  ext s
  constructor
  · intro hs
    have hle : (maximalIdeal R).map e.toRingHom ≤ maximalIdeal S := by
      rw [Ideal.map_le_iff_le_comap]
      intro r hr
      rw [Ideal.mem_comap]
      rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff] at hr ⊢
      intro hu
      exact hr (by simpa using hu.map e.symm.toRingHom)
    exact hle hs
  · intro hs
    have hpre : e.symm s ∈ maximalIdeal R := by
      rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff] at hs ⊢
      intro hu
      exact hs (by simpa using hu.map e.toRingHom)
    simpa using Ideal.mem_map_of_mem e.toRingHom hpre

private theorem mem_maximalIdeal_pow_map_ringEquiv {R S : Type*} [CommRing R] [IsLocalRing R]
    [CommRing S] [IsLocalRing S] (e : R ≃+* S) {k : ℕ} {r : R} :
    e r ∈ maximalIdeal S ^ k ↔ r ∈ maximalIdeal R ^ k := by
  rw [← maximalIdeal_map_ringEquiv e, ← Ideal.map_pow]
  constructor
  · intro hr
    have h1 := Ideal.mem_map_of_mem e.symm.toRingHom hr
    rw [Ideal.map_map] at h1
    have hid : e.symm.toRingHom.comp e.toRingHom = RingHom.id R := by
      ext x; simp
    simpa [hid] using h1
  · intro hr
    exact Ideal.mem_map_of_mem e.toRingHom hr

/-- Multivariate version of `coeff_mem_pow_maximalIdeal_of_mem_pow`. -/
theorem mvSeries_coeff_mem_pow {R : Type u} [CommRing R] [IsLocalRing R] :
    ∀ (n k : ℕ) (f : MvPowerSeries (Fin n) R),
      f ∈ maximalIdeal (MvPowerSeries (Fin n) R) ^ k →
      ∀ α : Fin n →₀ ℕ,
        MvPowerSeries.coeff α f ∈ maximalIdeal R ^ (k - α.sum fun _ m => m)
  | 0, k, f, hf, α => by
    have hα : α = 0 := Subsingleton.elim α 0
    subst hα
    have h0 : (0 : Fin 0 →₀ ℕ).sum (fun _ m => m) = 0 := rfl
    rw [h0, Nat.sub_zero, MvPowerSeries.coeff_zero_eq_constantCoeff_apply]
    have he := (mem_maximalIdeal_pow_map_ringEquiv
      (MvPowerSeries.isEmptyEquiv (Fin 0) R).toRingEquiv (k := k) (r := f)).mpr hf
    simpa [MvPowerSeries.isEmptyEquiv] using he
  | n + 1, k, f, hf, α => by
    let e := (MvPowerSeries.finSuccEquiv R n).toRingEquiv
    have hfe : e f ∈ maximalIdeal (PowerSeries (MvPowerSeries (Fin n) R)) ^ k :=
      (mem_maximalIdeal_pow_map_ringEquiv e).mpr hf
    let j := α 0
    let β : Fin n →₀ ℕ := Finsupp.tail α
    have hcons : Finsupp.cons j β = α := Finsupp.cons_tail α
    have hsum : (α.sum fun _ m => m) = j + (β.sum fun _ m => m) := by
      rw [← hcons, Finsupp.sum_cons]
    rw [hsum, ← Nat.sub_sub]
    by_cases hj : j ≤ k
    · have hcj : PowerSeries.coeff j (e f) ∈
          maximalIdeal (MvPowerSeries (Fin n) R) ^ (k - j) :=
        coeff_mem_pow_maximalIdeal_of_mem_pow k (e f) hfe j hj
      have hih := mvSeries_coeff_mem_pow n (k - j) (PowerSeries.coeff j (e f)) hcj β
      rwa [show MvPowerSeries.coeff β (PowerSeries.coeff j (e f)) =
          MvPowerSeries.coeff α f by
        change MvPowerSeries.coeff β (PowerSeries.coeff j (MvPowerSeries.finSuccEquiv R n f)) = _
        rw [MvPowerSeries.coeff_coeff_finSuccEquiv, hcons]] at hih
    · have hzero : k - j - β.sum (fun _ m => m) = 0 := by omega
      rw [hzero, pow_zero, Ideal.one_eq_top]
      exact Submodule.mem_top

/-- Multivariate version of `mem_pow_maximalIdeal_of_coeff_mem`. -/
theorem mvSeries_mem_pow_of_coeff_mem {R : Type u} [CommRing R] [IsLocalRing R] :
    ∀ (n k : ℕ) (f : MvPowerSeries (Fin n) R),
      (∀ α : Fin n →₀ ℕ, α.sum (fun _ m => m) < k →
        MvPowerSeries.coeff α f ∈ maximalIdeal R ^ (k - α.sum fun _ m => m)) →
      f ∈ maximalIdeal (MvPowerSeries (Fin n) R) ^ k
  | 0, k, f, hf => by
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · rw [pow_zero, Ideal.one_eq_top]; exact Submodule.mem_top
    · have h0 := hf 0 hk
      have hs : (0 : Fin 0 →₀ ℕ).sum (fun _ m => m) = 0 := rfl
      rw [hs, Nat.sub_zero, MvPowerSeries.coeff_zero_eq_constantCoeff_apply] at h0
      exact (mem_maximalIdeal_pow_map_ringEquiv
        (MvPowerSeries.isEmptyEquiv (Fin 0) R).toRingEquiv (k := k) (r := f)).mp
        (by simpa [MvPowerSeries.isEmptyEquiv] using h0)
  | n + 1, k, f, hf => by
    let e := (MvPowerSeries.finSuccEquiv R n).toRingEquiv
    refine (mem_maximalIdeal_pow_map_ringEquiv e).mp ?_
    refine mem_pow_maximalIdeal_of_coeff_mem k (e f) fun j hj => ?_
    refine mvSeries_mem_pow_of_coeff_mem n (k - j) (PowerSeries.coeff j (e f)) fun β hβ => ?_
    change MvPowerSeries.coeff β (PowerSeries.coeff j (MvPowerSeries.finSuccEquiv R n f)) ∈ _
    rw [MvPowerSeries.coeff_coeff_finSuccEquiv]
    have hlt : (Finsupp.cons j β).sum (fun _ m => m) < k := by
      rw [Finsupp.sum_cons]; omega
    have h1 := hf (Finsupp.cons j β) hlt
    rwa [Finsupp.sum_cons, ← Nat.sub_sub] at h1

end MvSeriesPowers

/-! ## Section 4: Quotient-Power Isomorphisms, Completion, and Injectivity Over DVRs -/

section DVRCompletion

variable {V Λ : Type u} [CommRing V] [IsDomain V] [IsDiscreteValuationRing V]
  [CommRing Λ] [IsDomain Λ] [IsDiscreteValuationRing Λ]
  [Algebra V Λ] [IsLocalHom (algebraMap V Λ)]

/-- For a local homomorphism of DVRs `V → Λ` preserving a uniformizer `ϖ` and surjecting on
residue fields, `V ⧸ 𝔪_V^k → Λ ⧸ 𝔪_Λ^k` is bijective for every `k : ℕ`. -/
theorem quotient_pow_bijective_of_dvr (ϖ : V) (hϖ : Irreducible ϖ)
    (hϖΛ : Irreducible (algebraMap V Λ ϖ))
    (hres : Function.Surjective (IsLocalRing.ResidueField.map (algebraMap V Λ))) (k : ℕ) :
    Function.Bijective
      (Ideal.quotientMap (maximalIdeal Λ ^ k) (algebraMap V Λ)
        ((Ideal.pow_right_mono (Ideal.map_le_iff_le_comap.mp
          (IsLocalRing.map_maximalIdeal_le (algebraMap V Λ))) k).trans
            (Ideal.le_comap_pow _ k))) := by
  have hmV : maximalIdeal V = Ideal.span {ϖ} :=
    (IsDiscreteValuationRing.irreducible_iff_uniformizer ϖ).mp hϖ
  have hmΛ : maximalIdeal Λ = Ideal.span {algebraMap V Λ ϖ} :=
    (IsDiscreteValuationRing.irreducible_iff_uniformizer (algebraMap V Λ ϖ)).mp hϖΛ
  have hpowV (m : ℕ) : maximalIdeal V ^ m = Ideal.span {ϖ ^ m} := by
    rw [hmV, Ideal.span_singleton_pow]
  have hpowΛ (m : ℕ) : maximalIdeal Λ ^ m = Ideal.span {algebraMap V Λ ϖ ^ m} := by
    rw [hmΛ, Ideal.span_singleton_pow]
  induction k with
  | zero =>
    constructor
    · intro x y _
      obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
      obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective y
      exact Ideal.Quotient.eq.mpr (by rw [pow_zero, Ideal.one_eq_top]; trivial)
    · intro y
      refine ⟨0, ?_⟩
      obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective y
      exact Ideal.Quotient.eq.mpr (by rw [pow_zero, Ideal.one_eq_top]; trivial)
  | succ k ih =>
    constructor
    · refine (injective_iff_map_eq_zero _).mpr fun x hx => ?_
      obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
      rw [Ideal.quotientMap_mk, Ideal.Quotient.eq_zero_iff_mem] at hx
      have ha_k : a ∈ maximalIdeal V ^ k := by
        have hx' : algebraMap V Λ a ∈ maximalIdeal Λ ^ k :=
          Ideal.pow_le_pow_right (Nat.le_succ k) hx
        have h0 := ih.1 (show Ideal.quotientMap (maximalIdeal Λ ^ k) (algebraMap V Λ) _
            (Ideal.Quotient.mk _ a) = Ideal.quotientMap _ _ _ 0 by
          rw [map_zero, Ideal.quotientMap_mk, Ideal.Quotient.eq_zero_iff_mem]
          exact hx')
        exact Ideal.Quotient.eq_zero_iff_mem.mp h0
      rw [hpowV k, Ideal.mem_span_singleton] at ha_k
      obtain ⟨w, rfl⟩ := ha_k
      rw [hpowΛ (k + 1), Ideal.mem_span_singleton] at hx
      obtain ⟨z, hz⟩ := hx
      have hmul : algebraMap V Λ ϖ ^ k * algebraMap V Λ w =
          algebraMap V Λ ϖ ^ k * (algebraMap V Λ ϖ * z) := by
        simpa [map_mul, map_pow, pow_succ, mul_assoc] using hz
      have hne : algebraMap V Λ ϖ ^ k ≠ 0 := pow_ne_zero k hϖΛ.ne_zero
      have hw : algebraMap V Λ w = algebraMap V Λ ϖ * z := mul_left_cancel₀ hne hmul
      have hw_mem : algebraMap V Λ w ∈ maximalIdeal Λ := by
        rw [hmΛ, Ideal.mem_span_singleton]
        exact ⟨z, hw⟩
      have hwV : w ∈ maximalIdeal V := by
        rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff] at hw_mem ⊢
        intro hu
        exact hw_mem (hu.map (algebraMap V Λ))
      rw [hmV, Ideal.mem_span_singleton] at hwV
      obtain ⟨u, rfl⟩ := hwV
      rw [Ideal.Quotient.eq_zero_iff_mem, hpowV (k + 1), Ideal.mem_span_singleton]
      exact ⟨u, by rw [pow_succ]; ring⟩
    · intro y
      obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective y
      obtain ⟨x0, hx0⟩ := ih.2 (Ideal.Quotient.mk (maximalIdeal Λ ^ k) b)
      obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x0
      rw [Ideal.quotientMap_mk, Ideal.Quotient.eq] at hx0
      have hsub : b - algebraMap V Λ a ∈ maximalIdeal Λ ^ k := by
        simpa [neg_sub] using Submodule.neg_mem _ hx0
      rw [hpowΛ k, Ideal.mem_span_singleton] at hsub
      obtain ⟨z, hz⟩ := hsub
      obtain ⟨r0, hr0⟩ := hres (IsLocalRing.residue Λ z)
      obtain ⟨u, rfl⟩ := IsLocalRing.residue_surjective r0
      rw [IsLocalRing.ResidueField.map_residue] at hr0
      have hzu : z - algebraMap V Λ u ∈ maximalIdeal Λ := Ideal.Quotient.eq.mp hr0.symm
      rw [hmΛ, Ideal.mem_span_singleton] at hzu
      obtain ⟨t, ht⟩ := hzu
      refine ⟨Ideal.Quotient.mk (maximalIdeal V ^ (k + 1)) (a + ϖ ^ k * u), ?_⟩
      rw [Ideal.quotientMap_mk, Ideal.Quotient.eq, hpowΛ (k + 1), Ideal.mem_span_singleton]
      refine ⟨-t, ?_⟩
      have hcalc : algebraMap V Λ (a + ϖ ^ k * u) - b =
          -(algebraMap V Λ ϖ ^ k * (z - algebraMap V Λ u)) := by
        rw [map_add, map_mul, map_pow]
        have : b = algebraMap V Λ a + algebraMap V Λ ϖ ^ k * z := eq_add_of_sub_eq' hz
        rw [this]
        ring
      rw [hcalc, ht, pow_succ]
      ring

private theorem finset_prod_X_pow_mem_polyMaxIdeal_pow {n : ℕ}
    (s : Finset (Fin n)) (α : Fin n →₀ ℕ) :
    ∏ i ∈ s, (MvPolynomial.X i : MvPolynomial (Fin n) V) ^ α i ∈
      polyMaxIdeal V n ^ (∑ i ∈ s, α i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp [Ideal.one_eq_top]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, pow_add]
    exact Ideal.mul_mem_mul (Ideal.pow_mem_pow (X_mem_polyMaxIdeal V a) (α a)) ih

private theorem poly_mem_pow_polyMaxIdeal_of_coeff_mem {n k : ℕ}
    (p : MvPolynomial (Fin n) V)
    (h : ∀ α : Fin n →₀ ℕ,
      p.coeff α ∈ maximalIdeal V ^ (k - α.sum fun _ m => m)) :
    p ∈ polyMaxIdeal V n ^ k := by
  classical
  rw [p.as_sum]
  refine Ideal.sum_mem _ fun α _ => ?_
  have hmon : MvPolynomial.monomial α (p.coeff α) =
      MvPolynomial.C (p.coeff α) *
        ∏ i ∈ α.support, (MvPolynomial.X i : MvPolynomial (Fin n) V) ^ α i := by
    rw [MvPolynomial.monomial_eq, Finsupp.prod]
  rw [hmon]
  have hmap : (maximalIdeal V).map (MvPolynomial.C : V →+* MvPolynomial (Fin n) V) ≤
      polyMaxIdeal V n := by
    rw [Ideal.map_le_iff_le_comap]
    intro r hr
    exact (C_mem_polyMaxIdeal_iff V r).mpr hr
  have hC : MvPolynomial.C (p.coeff α) ∈
      polyMaxIdeal V n ^ (k - α.sum fun _ m => m) := by
    have hpow := Ideal.pow_right_mono hmap (k - α.sum fun _ m => m)
    rw [← Ideal.map_pow] at hpow
    exact hpow (Ideal.mem_map_of_mem _ (h α))
  have hX : ∏ i ∈ α.support, (MvPolynomial.X i : MvPolynomial (Fin n) V) ^ α i ∈
      polyMaxIdeal V n ^ (α.sum fun _ m => m) :=
    finset_prod_X_pow_mem_polyMaxIdeal_pow α.support α
  have hmul : MvPolynomial.C (p.coeff α) *
      ∏ i ∈ α.support, (MvPolynomial.X i : MvPolynomial (Fin n) V) ^ α i ∈
      polyMaxIdeal V n ^ ((k - α.sum fun _ m => m) + (α.sum fun _ m => m)) := by
    rw [pow_add]
    exact Ideal.mul_mem_mul hC hX
  exact Ideal.pow_le_pow_right (by omega) hmul

private theorem poly_quotient_pow_bijective_of_dvr (ϖ : V) (hϖ : Irreducible ϖ)
    (hϖΛ : Irreducible (algebraMap V Λ ϖ))
    (hres : Function.Surjective (IsLocalRing.ResidueField.map (algebraMap V Λ)))
    (n k : ℕ) :
    Function.Bijective
      (Ideal.quotientMap (I := polyMaxIdeal V n ^ k)
        (maximalIdeal (MvPowerSeries (Fin n) Λ) ^ k)
        (polyToSeries V Λ n)
        ((Ideal.pow_right_mono (polyMaxIdeal_le_comap_polyToSeries V Λ n) k).trans
          (Ideal.le_comap_pow _ k))) := by
  classical
  have hbijV := quotient_pow_bijective_of_dvr ϖ hϖ hϖΛ hres
  constructor
  · refine (injective_iff_map_eq_zero _).mpr fun x hx => ?_
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
    rw [Ideal.quotientMap_mk, Ideal.Quotient.eq_zero_iff_mem] at hx
    rw [Ideal.Quotient.eq_zero_iff_mem]
    refine poly_mem_pow_polyMaxIdeal_of_coeff_mem p fun α => ?_
    have hα := mvSeries_coeff_mem_pow n k (polyToSeries V Λ n p) hx α
    rw [coeff_polyToSeries] at hα
    let qm := Ideal.quotientMap (I := maximalIdeal V ^ (k - α.sum fun _ m => m))
      (maximalIdeal Λ ^ (k - α.sum fun _ m => m)) (algebraMap V Λ)
      ((Ideal.pow_right_mono (Ideal.map_le_iff_le_comap.mp
        (IsLocalRing.map_maximalIdeal_le (algebraMap V Λ))) _).trans
          (Ideal.le_comap_pow _ _))
    have h0 : qm (Ideal.Quotient.mk _ (p.coeff α)) = qm 0 := by
      rw [map_zero, Ideal.quotientMap_mk, Ideal.Quotient.eq_zero_iff_mem]
      exact hα
    exact Ideal.Quotient.eq_zero_iff_mem.mp ((hbijV (k - α.sum fun _ m => m)).1 h0)
  · intro y
    obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective y
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · refine ⟨0, ?_⟩
      rw [map_zero]
      exact (Ideal.Quotient.eq_zero_iff_mem.mpr (by rw [pow_zero, Ideal.one_eq_top]; trivial)).symm
    · let S : Finset (Fin n →₀ ℕ) :=
        ((Finset.univ : Finset (Fin n → Fin k)).image
          (fun g => Finsupp.equivFunOnFinite.symm (fun i => (g i : ℕ)))).filter
            (fun α => α.sum (fun _ m => m) < k)
      have hmemS : ∀ α : Fin n →₀ ℕ, α ∈ S ↔ α.sum (fun _ m => m) < k := by
        intro α
        simp only [S, Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and,
          and_iff_right_iff_imp]
        intro hα
        have hi : ∀ i : Fin n, α i < k := by
          intro i
          by_cases hsup : i ∈ α.support
          · exact lt_of_le_of_lt
              (Finset.single_le_sum (f := fun j => α j) (fun _ _ => Nat.zero_le _) hsup) hα
          · rw [Finsupp.notMem_support_iff.mp hsup]
            exact hk
        refine ⟨fun i => ⟨α i, hi i⟩, ?_⟩
        ext i
        simp
      have hlift : ∀ α : Fin n →₀ ℕ,
          ∃ c : V, algebraMap V Λ c - MvPowerSeries.coeff α f ∈
            maximalIdeal Λ ^ (k - α.sum fun _ m => m) := by
        intro α
        obtain ⟨x0, hx0⟩ := (hbijV (k - α.sum fun _ m => m)).2
          (Ideal.Quotient.mk _ (MvPowerSeries.coeff α f))
        obtain ⟨c, rfl⟩ := Ideal.Quotient.mk_surjective x0
        rw [Ideal.quotientMap_mk, Ideal.Quotient.eq] at hx0
        exact ⟨c, hx0⟩
      let c : (Fin n →₀ ℕ) → V := fun α => (hlift α).choose
      let p : MvPolynomial (Fin n) V := ∑ α ∈ S, MvPolynomial.monomial α (c α)
      refine ⟨Ideal.Quotient.mk (polyMaxIdeal V n ^ k) p, ?_⟩
      rw [Ideal.quotientMap_mk, Ideal.Quotient.eq]
      refine mvSeries_mem_pow_of_coeff_mem n k (polyToSeries V Λ n p - f) fun α hα => ?_
      rw [map_sub, coeff_polyToSeries]
      have hpα : p.coeff α = c α := by
        simp only [p, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
        rw [Finset.sum_ite_eq' S α]
        simp [(hmemS α).mpr hα]
      rw [hpα]
      exact (hlift α).choose_spec

/-- The localization map `W[X] ⧸ 𝔪^k → polyLocRing W n ⧸ 𝔪^k` is bijective for every `k`. -/
theorem poly_to_polyLoc_quotient_pow_bijective (W : Type u) [CommRing W] [IsLocalRing W]
    (n k : ℕ) :
    Function.Bijective
      (TauCeti.Henselization.reducedMap (polyMaxIdeal W n ^ k) (polyLocRing W n)) := by
  refine TauCeti.Henselization.reducedMap_bijective_of_isLocalization
    (polyMaxIdeal W n ^ k) (polyMaxIdeal W n).primeCompl (polyLocRing W n) ?_
  intro x hx
  rcases hx with ⟨p, hp, rfl⟩
  rw [IsUnit.mem_submonoid_iff]
  have hunit_mod : IsUnit (Ideal.Quotient.mk (polyMaxIdeal W n) p) := by
    let : Field (MvPolynomial (Fin n) W ⧸ polyMaxIdeal W n) :=
      Ideal.Quotient.field (polyMaxIdeal W n)
    refine isUnit_iff_ne_zero.mpr ?_
    intro h0
    exact hp (Ideal.Quotient.eq_zero_iff_mem.mp h0)
  obtain ⟨q, hq⟩ := Ideal.Quotient.mk_surjective
    (↑hunit_mod.unit⁻¹ : MvPolynomial (Fin n) W ⧸ polyMaxIdeal W n)
  have h1 : Ideal.Quotient.mk (polyMaxIdeal W n) (p * q) = 1 := by
    rw [map_mul, hq]
    exact hunit_mod.mul_val_inv
  have hsub : 1 - p * q ∈ polyMaxIdeal W n := by
    have h2 : p * q - 1 ∈ polyMaxIdeal W n := Ideal.Quotient.eq.mp (by simpa using h1)
    simpa [neg_sub] using Submodule.neg_mem _ h2
  have hnil : IsNilpotent (Ideal.Quotient.mk (polyMaxIdeal W n ^ k) (1 - p * q)) := by
    refine ⟨k, ?_⟩
    rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.pow_mem_pow hsub k
  have hu : IsUnit (1 - Ideal.Quotient.mk (polyMaxIdeal W n ^ k) (1 - p * q)) :=
    hnil.isUnit_one_sub
  have heq : 1 - Ideal.Quotient.mk (polyMaxIdeal W n ^ k) (1 - p * q) =
      Ideal.Quotient.mk (polyMaxIdeal W n ^ k) p *
        Ideal.Quotient.mk (polyMaxIdeal W n ^ k) q := by
    rw [← map_one (Ideal.Quotient.mk (polyMaxIdeal W n ^ k)), ← map_sub, ← map_mul]
    congr 1
    ring
  rw [heq] at hu
  exact isUnit_of_mul_isUnit_left hu

/-- For every `k : ℕ`, `polyLocRing V n ⧸ 𝔪^k → Λ⟦X⟧ ⧸ 𝔪^k` is bijective. -/
theorem polyLoc_quotient_pow_bijective (ϖ : V) (hϖ : Irreducible ϖ)
    (hϖΛ : Irreducible (algebraMap V Λ ϖ))
    (hres : Function.Surjective (IsLocalRing.ResidueField.map (algebraMap V Λ)))
    (n k : ℕ) :
    Function.Bijective
      (Ideal.quotientMap (I := maximalIdeal (polyLocRing V n) ^ k)
        (maximalIdeal (MvPowerSeries (Fin n) Λ) ^ k)
        (polyLocToSeries V Λ n)
        ((Ideal.pow_right_mono (Ideal.map_le_iff_le_comap.mp
          (IsLocalRing.map_maximalIdeal_le (polyLocToSeries V Λ n))) k).trans
            (Ideal.le_comap_pow _ k))) := by
  have heqM : (polyMaxIdeal V n ^ k).map
      (algebraMap (MvPolynomial (Fin n) V) (polyLocRing V n)) =
      maximalIdeal (polyLocRing V n) ^ k := by
    rw [Ideal.map_pow, polyMaxIdeal_map_polyLoc]
  let qL : (MvPolynomial (Fin n) V ⧸ polyMaxIdeal V n ^ k) →+*
      (polyLocRing V n ⧸ maximalIdeal (polyLocRing V n) ^ k) :=
    (Ideal.quotientEquivAlgOfEq (polyLocRing V n) heqM).toRingEquiv.toRingHom.comp
      (TauCeti.Henselization.reducedMap (polyMaxIdeal V n ^ k) (polyLocRing V n))
  let fL := Ideal.quotientMap (I := maximalIdeal (polyLocRing V n) ^ k)
    (maximalIdeal (MvPowerSeries (Fin n) Λ) ^ k) (polyLocToSeries V Λ n)
    ((Ideal.pow_right_mono (Ideal.map_le_iff_le_comap.mp
      (IsLocalRing.map_maximalIdeal_le (polyLocToSeries V Λ n))) k).trans
        (Ideal.le_comap_pow _ k))
  let fP := Ideal.quotientMap (I := polyMaxIdeal V n ^ k)
    (maximalIdeal (MvPowerSeries (Fin n) Λ) ^ k) (polyToSeries V Λ n)
    ((Ideal.pow_right_mono (polyMaxIdeal_le_comap_polyToSeries V Λ n) k).trans
      (Ideal.le_comap_pow _ k))
  have hcomp : fL.comp qL = fP := by
    apply Ideal.Quotient.ringHom_ext
    apply RingHom.ext
    intro p
    change fL (Ideal.quotientEquivAlgOfEq (polyLocRing V n) heqM
        (TauCeti.Henselization.reducedMap (polyMaxIdeal V n ^ k) (polyLocRing V n)
          (Ideal.Quotient.mk (polyMaxIdeal V n ^ k) p))) =
      fP (Ideal.Quotient.mk (polyMaxIdeal V n ^ k) p)
    rw [TauCeti.Henselization.reducedMap_mk, Ideal.quotientEquivAlgOfEq_mk]
    dsimp only [fL, fP]
    rw [Ideal.quotientMap_mk, Ideal.quotientMap_mk, polyLocToSeries_algebraMap]
  have h1 : Function.Bijective (fL ∘ qL) := by
    have h10 : Function.Bijective fP :=
      poly_quotient_pow_bijective_of_dvr ϖ hϖ hϖΛ hres n k
    rwa [← hcomp] at h10
  have h2 : Function.Bijective qL :=
    (Ideal.quotientEquivAlgOfEq (polyLocRing V n) heqM).bijective.comp
      (poly_to_polyLoc_quotient_pow_bijective V n k)
  exact (Function.Bijective.of_comp_iff _ h2).mp h1

/-- For every `k : ℕ`, `henselPolyRing V n ⧸ 𝔪^k → Λ⟦X⟧ ⧸ 𝔪^k` is bijective. -/
theorem hensel_quotient_pow_bijective (ϖ : V) (hϖ : Irreducible ϖ)
    (hϖΛ : Irreducible (algebraMap V Λ ϖ))
    (hres : Function.Surjective (IsLocalRing.ResidueField.map (algebraMap V Λ)))
    [IsAdicComplete (maximalIdeal Λ) Λ] (n k : ℕ) :
    Function.Bijective
      (Ideal.quotientMap (I := maximalIdeal (henselPolyRing V n) ^ k)
        (maximalIdeal (MvPowerSeries (Fin n) Λ) ^ k)
        (henselToSeries V Λ n)
        ((Ideal.pow_right_mono (Ideal.map_le_iff_le_comap.mp
          (IsLocalRing.map_maximalIdeal_le (henselToSeries V Λ n))) k).trans
            (Ideal.le_comap_pow _ k))) := by
  have heqH : TauCeti.Henselization.extended (maximalIdeal (polyLocRing V n)) ^ k =
      maximalIdeal (henselPolyRing V n) ^ k := by
    rw [TauCeti.Henselization.maximalIdeal_eq_extended]
  let qH : (polyLocRing V n ⧸ maximalIdeal (polyLocRing V n) ^ k) ≃+*
      (henselPolyRing V n ⧸ maximalIdeal (henselPolyRing V n) ^ k) :=
    (TauCeti.Henselization.quotientPowEquiv (maximalIdeal (polyLocRing V n)) k).toRingEquiv.trans
      (Ideal.quotientEquivAlgOfEq (henselPolyRing V n) heqH).toRingEquiv
  let fH := Ideal.quotientMap (I := maximalIdeal (henselPolyRing V n) ^ k)
    (maximalIdeal (MvPowerSeries (Fin n) Λ) ^ k) (henselToSeries V Λ n)
    ((Ideal.pow_right_mono (Ideal.map_le_iff_le_comap.mp
      (IsLocalRing.map_maximalIdeal_le (henselToSeries V Λ n))) k).trans
        (Ideal.le_comap_pow _ k))
  let fL := Ideal.quotientMap (I := maximalIdeal (polyLocRing V n) ^ k)
    (maximalIdeal (MvPowerSeries (Fin n) Λ) ^ k) (polyLocToSeries V Λ n)
    ((Ideal.pow_right_mono (Ideal.map_le_iff_le_comap.mp
      (IsLocalRing.map_maximalIdeal_le (polyLocToSeries V Λ n))) k).trans
        (Ideal.le_comap_pow _ k))
  have hcomp : fH.comp qH.toRingHom = fL := by
    apply Ideal.Quotient.ringHom_ext
    apply RingHom.ext
    intro r
    change fH (Ideal.quotientEquivAlgOfEq (henselPolyRing V n) heqH
        (TauCeti.Henselization.quotientPowEquiv (maximalIdeal (polyLocRing V n)) k
          (Ideal.Quotient.mk (maximalIdeal (polyLocRing V n) ^ k) r))) =
      fL (Ideal.Quotient.mk (maximalIdeal (polyLocRing V n) ^ k) r)
    rw [TauCeti.Henselization.quotientPowEquiv_mk, Ideal.quotientEquivAlgOfEq_mk]
    dsimp only [fH, fL]
    rw [Ideal.quotientMap_mk, Ideal.quotientMap_mk, henselToSeries_algebraMap]
  have h1 : Function.Bijective (fH ∘ qH.toRingHom) := by
    have h10 : Function.Bijective fL :=
      polyLoc_quotient_pow_bijective ϖ hϖ hϖΛ hres n k
    rwa [← hcomp] at h10
  exact (Function.Bijective.of_comp_iff _ qH.bijective).mp h1

/-- The `𝔪`-adic completion of `henselPolyRing V n` is isomorphic to `MvPowerSeries (Fin n) Λ`. -/
noncomputable def henselCompletionEquiv (ϖ : V) (hϖ : Irreducible ϖ)
    (hϖΛ : Irreducible (algebraMap V Λ ϖ))
    (hres : Function.Surjective (IsLocalRing.ResidueField.map (algebraMap V Λ)))
    [IsAdicComplete (maximalIdeal Λ) Λ] (n : ℕ) :
    AdicCompletion (TauCeti.Henselization.extended (maximalIdeal (polyLocRing V n)))
      (henselPolyRing V n) ≃+* MvPowerSeries (Fin n) Λ := by
  let : Algebra (polyLocRing V n) (MvPowerSeries (Fin n) Λ) :=
    (polyLocToSeries V Λ n).toAlgebra
  have hcomp_s :
      IsAdicComplete (maximalIdeal (MvPowerSeries (Fin n) Λ)) (MvPowerSeries (Fin n) Λ) :=
    isAdicComplete_mvPowerSeries_fin n
  let f : polyLocRing V n →ₐ[polyLocRing V n] MvPowerSeries (Fin n) Λ :=
    Algebra.ofId (polyLocRing V n) (MvPowerSeries (Fin n) Λ)
  have hf : maximalIdeal (polyLocRing V n) ≤
      (maximalIdeal (MvPowerSeries (Fin n) Λ)).comap f :=
    Ideal.map_le_iff_le_comap.mp (IsLocalRing.map_maximalIdeal_le (polyLocToSeries V Λ n))
  have hbij : Function.Bijective (AdicCompletion.mapₐ f hf) :=
    AdicCompletion.mapₐ_bijective f hf (polyLoc_quotient_pow_bijective ϖ hϖ hϖΛ hres n)
  let e1 : AdicCompletion (TauCeti.Henselization.extended (maximalIdeal (polyLocRing V n)))
      (henselPolyRing V n) ≃+*
      AdicCompletion (maximalIdeal (polyLocRing V n)) (polyLocRing V n) :=
    (TauCeti.Henselization.completionEquiv (maximalIdeal (polyLocRing V n))).symm.toRingEquiv
  let e2 : AdicCompletion (maximalIdeal (polyLocRing V n)) (polyLocRing V n) ≃+*
      AdicCompletion (maximalIdeal (MvPowerSeries (Fin n) Λ)) (MvPowerSeries (Fin n) Λ) :=
    RingEquiv.ofBijective (AdicCompletion.mapₐ f hf).toRingHom hbij
  let e3 : AdicCompletion (maximalIdeal (MvPowerSeries (Fin n) Λ)) (MvPowerSeries (Fin n) Λ) ≃+*
      MvPowerSeries (Fin n) Λ :=
    (AdicCompletion.ofAlgEquiv (maximalIdeal (MvPowerSeries (Fin n) Λ))).symm.toRingEquiv
  exact (e1.trans e2).trans e3

/-- Under `henselCompletionEquiv`, the canonical completion map from `henselPolyRing V n` agrees
with `henselToSeries V Λ n`. -/
theorem henselCompletionEquiv_of (ϖ : V) (hϖ : Irreducible ϖ)
    (hϖΛ : Irreducible (algebraMap V Λ ϖ))
    (hres : Function.Surjective (IsLocalRing.ResidueField.map (algebraMap V Λ)))
    [IsAdicComplete (maximalIdeal Λ) Λ] (n : ℕ) (a : henselPolyRing V n) :
    henselCompletionEquiv ϖ hϖ hϖΛ hres n
      (algebraMap (henselPolyRing V n)
        (AdicCompletion (TauCeti.Henselization.extended (maximalIdeal (polyLocRing V n)))
          (henselPolyRing V n)) a) =
      henselToSeries V Λ n a := by
  let : Algebra (polyLocRing V n) (MvPowerSeries (Fin n) Λ) :=
    (polyLocToSeries V Λ n).toAlgebra
  have hcomp_s :
      IsAdicComplete (maximalIdeal (MvPowerSeries (Fin n) Λ)) (MvPowerSeries (Fin n) Λ) :=
    isAdicComplete_mvPowerSeries_fin n
  have hcomp_loc :
      ((henselCompletionEquiv ϖ hϖ hϖΛ hres n).toRingHom.comp
        (algebraMap (henselPolyRing V n)
          (AdicCompletion (TauCeti.Henselization.extended (maximalIdeal (polyLocRing V n)))
            (henselPolyRing V n)))).comp
        (algebraMap (polyLocRing V n) (henselPolyRing V n)) = polyLocToSeries V Λ n := by
    apply RingHom.ext
    intro r
    have h1 : (TauCeti.Henselization.completionEquiv (maximalIdeal (polyLocRing V n))).symm
        (AdicCompletion.of _ _ (algebraMap (polyLocRing V n) (henselPolyRing V n) r)) =
        AdicCompletion.of (maximalIdeal (polyLocRing V n)) (polyLocRing V n) r := by
      rw [← TauCeti.Henselization.completionEquiv_of]
      exact (TauCeti.Henselization.completionEquiv _).symm_apply_apply _
    change ((AdicCompletion.ofAlgEquiv (maximalIdeal (MvPowerSeries (Fin n) Λ))).symm
      (AdicCompletion.mapₐ (Algebra.ofId (polyLocRing V n) (MvPowerSeries (Fin n) Λ)) _
        ((TauCeti.Henselization.completionEquiv (maximalIdeal (polyLocRing V n))).symm
          (AdicCompletion.of _ _ (algebraMap (polyLocRing V n) (henselPolyRing V n) r))))) =
      polyLocToSeries V Λ n r
    rw [h1, AdicCompletion.mapₐ_of, AdicCompletion.ofAlgEquiv_symm_of]
    rfl
  have heq :
      (henselCompletionEquiv ϖ hϖ hϖΛ hres n).toRingHom.comp
        (algebraMap (henselPolyRing V n)
          (AdicCompletion (TauCeti.Henselization.extended (maximalIdeal (polyLocRing V n)))
            (henselPolyRing V n))) =
      henselToSeries V Λ n := by
    apply TauCeti.Henselization.ringHom_ext_of_map_le_jacobson
    · rw [hcomp_loc, henselToSeries_comp_algebraMap]
    · rw [hcomp_loc]
      exact (IsLocalRing.map_maximalIdeal_le (polyLocToSeries V Λ n)).trans
        (IsLocalRing.maximalIdeal_le_jacobson ⊥)
  exact DFunLike.congr_fun heq a

/-- `henselToSeries V Λ n` is injective for a DVR pair `(V, Λ)` with matching uniformizer and
residue field. -/
theorem henselToSeries_injective (ϖ : V) (hϖ : Irreducible ϖ)
    (hϖΛ : Irreducible (algebraMap V Λ ϖ))
    (hres : Function.Surjective (IsLocalRing.ResidueField.map (algebraMap V Λ)))
    [IsAdicComplete (maximalIdeal Λ) Λ] (n : ℕ) :
    Function.Injective (henselToSeries V Λ n) := by
  have hnoeth_poly : IsNoetherianRing (MvPolynomial (Fin n) V) := inferInstance
  have hnoeth_loc : IsNoetherianRing (polyLocRing V n) :=
    IsLocalization.isNoetherianRing (polyMaxIdeal V n).primeCompl (polyLocRing V n) hnoeth_poly
  have _ : Module.FaithfullyFlat (henselPolyRing V n)
      (AdicCompletion (TauCeti.Henselization.extended (maximalIdeal (polyLocRing V n)))
        (henselPolyRing V n)) :=
    TauCeti.Henselization.faithfullyFlat_adicCompletion (maximalIdeal (polyLocRing V n))
  have hinj_of : Function.Injective
      (algebraMap (henselPolyRing V n)
        (AdicCompletion (TauCeti.Henselization.extended (maximalIdeal (polyLocRing V n)))
          (henselPolyRing V n))) :=
    FaithfulSMul.algebraMap_injective (henselPolyRing V n)
      (AdicCompletion (TauCeti.Henselization.extended (maximalIdeal (polyLocRing V n)))
        (henselPolyRing V n))
  have hcomp :
      ⇑(henselToSeries V Λ n) =
        ⇑(henselCompletionEquiv ϖ hϖ hϖΛ hres n) ∘
          ⇑(algebraMap (henselPolyRing V n)
            (AdicCompletion (TauCeti.Henselization.extended (maximalIdeal (polyLocRing V n)))
              (henselPolyRing V n))) := by
    funext a
    exact (henselCompletionEquiv_of ϖ hϖ hϖΛ hres n a).symm
  rw [hcomp]
  exact (henselCompletionEquiv ϖ hϖ hϖΛ hres n).injective.comp hinj_of

/-- `henselPolyRing V n` is an integral domain whenever `V` admits a complete DVR extension `Λ`
with the same uniformizer and residue field. -/
theorem isDomain_henselPolyRing (ϖ : V) (hϖ : Irreducible ϖ)
    (hϖΛ : Irreducible (algebraMap V Λ ϖ))
    (hres : Function.Surjective (IsLocalRing.ResidueField.map (algebraMap V Λ)))
    [IsAdicComplete (maximalIdeal Λ) Λ] (n : ℕ) :
    IsDomain (henselPolyRing V n) := by
  let : IsDomain (MvPowerSeries (Fin n) Λ) := NoZeroDivisors.to_isDomain _
  exact Function.Injective.isDomain (henselToSeries V Λ n)
    (henselToSeries_injective ϖ hϖ hϖΛ hres n)

/-- Exact congruence criterion: `henselToSeries a ∈ 𝔪^k ↔ a ∈ 𝔪^k`. -/
theorem henselToSeries_mem_pow_iff (ϖ : V) (hϖ : Irreducible ϖ)
    (hϖΛ : Irreducible (algebraMap V Λ ϖ))
    (hres : Function.Surjective (IsLocalRing.ResidueField.map (algebraMap V Λ)))
    [IsAdicComplete (maximalIdeal Λ) Λ] {n k : ℕ} (a : henselPolyRing V n) :
    henselToSeries V Λ n a ∈ maximalIdeal (MvPowerSeries (Fin n) Λ) ^ k ↔
      a ∈ maximalIdeal (henselPolyRing V n) ^ k := by
  constructor
  · intro ha
    let qH := Ideal.quotientMap (I := maximalIdeal (henselPolyRing V n) ^ k)
      (maximalIdeal (MvPowerSeries (Fin n) Λ) ^ k) (henselToSeries V Λ n)
      ((Ideal.pow_right_mono (Ideal.map_le_iff_le_comap.mp
        (IsLocalRing.map_maximalIdeal_le (henselToSeries V Λ n))) k).trans
          (Ideal.le_comap_pow _ k))
    have hbij := hensel_quotient_pow_bijective ϖ hϖ hϖΛ hres n k
    have h0 : qH (Ideal.Quotient.mk _ a) = qH 0 := by
      rw [map_zero, Ideal.quotientMap_mk, Ideal.Quotient.eq_zero_iff_mem]
      exact ha
    exact Ideal.Quotient.eq_zero_iff_mem.mp (hbij.1 h0)
  · intro ha
    have hle : (maximalIdeal (henselPolyRing V n) ^ k).map (henselToSeries V Λ n) ≤
        maximalIdeal (MvPowerSeries (Fin n) Λ) ^ k := by
      rw [Ideal.map_pow]
      exact Ideal.pow_right_mono (IsLocalRing.map_maximalIdeal_le (henselToSeries V Λ n)) k
    exact hle (Ideal.mem_map_of_mem _ ha)

/-- Density of `henselPolyRing V n` in `MvPowerSeries (Fin n) Λ` modulo every power of `𝔪`. -/
theorem exists_henselToSeries_sub_mem_pow (ϖ : V) (hϖ : Irreducible ϖ)
    (hϖΛ : Irreducible (algebraMap V Λ ϖ))
    (hres : Function.Surjective (IsLocalRing.ResidueField.map (algebraMap V Λ)))
    [IsAdicComplete (maximalIdeal Λ) Λ] {n k : ℕ} (f : MvPowerSeries (Fin n) Λ) :
    ∃ a : henselPolyRing V n,
      henselToSeries V Λ n a - f ∈ maximalIdeal (MvPowerSeries (Fin n) Λ) ^ k := by
  obtain ⟨x0, hx0⟩ := (hensel_quotient_pow_bijective ϖ hϖ hϖΛ hres n k).2
    (Ideal.Quotient.mk _ f)
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x0
  rw [Ideal.quotientMap_mk, Ideal.Quotient.eq] at hx0
  exact ⟨a, hx0⟩

end DVRCompletion

/-! ## Section 5: Nagata Automorphism and Inductive Step Inclusion on `henselPolyRing` -/

section FunctorialMaps

variable (V : Type u) [CommRing V] [IsLocalRing V]

/-- For positive exponents `m i ≥ 1`, `nagataPolyEquiv V m` maps `polyMaxIdeal V (n + 1)` into
itself. -/
theorem nagataPolyEquiv_maps_polyMaxIdeal {n : ℕ} (m : Fin n → ℕ)
    (hm : ∀ i, 1 ≤ m i) :
    (polyMaxIdeal V (n + 1)).map (nagataPolyEquiv V m).toRingHom ≤
      polyMaxIdeal V (n + 1) := by
  have h0 : ∀ p : MvPolynomial (Fin (n + 1)) V,
      MvPolynomial.eval (0 : Fin (n + 1) → V) (nagataPolyEquiv V m p) =
        MvPolynomial.eval (0 : Fin (n + 1) → V) p := by
    intro p
    induction p using MvPolynomial.induction_on with
    | C r => rw [← MvPolynomial.algebraMap_eq, AlgEquiv.commutes]
    | add p q hp hq => simp only [map_add, hp, hq]
    | mul_X p j hp =>
      simp only [map_mul, hp]
      congr 1
      refine Fin.cases ?_ (fun i => ?_) j
      · simp [nagataPolyEquiv_X_zero]
      · have hne : m i ≠ 0 := by have := hm i; omega
        simp [nagataPolyEquiv_X_succ, zero_pow hne]
  rw [Ideal.map_le_iff_le_comap]
  intro p hp
  change nagataPolyEquiv V m p ∈ polyMaxIdeal V (n + 1)
  rw [mem_polyMaxIdeal_iff, ← MvPolynomial.eval_zero, h0 p, MvPolynomial.eval_zero]
  exact (mem_polyMaxIdeal_iff V p).mp hp

/-- For positive exponents `m i ≥ 1`, `(nagataPolyEquiv V m).symm` maps `polyMaxIdeal V (n + 1)`
into itself. -/
theorem nagataPolyEquiv_symm_maps_polyMaxIdeal {n : ℕ} (m : Fin n → ℕ)
    (hm : ∀ i, 1 ≤ m i) :
    (polyMaxIdeal V (n + 1)).map (nagataPolyEquiv V m).symm.toRingHom ≤
      polyMaxIdeal V (n + 1) := by
  have h0 : ∀ p : MvPolynomial (Fin (n + 1)) V,
      MvPolynomial.eval (0 : Fin (n + 1) → V) ((nagataPolyEquiv V m).symm p) =
        MvPolynomial.eval (0 : Fin (n + 1) → V) p := by
    intro p
    induction p using MvPolynomial.induction_on with
    | C r => rw [← MvPolynomial.algebraMap_eq, AlgEquiv.commutes]
    | add p q hp hq => simp only [map_add, hp, hq]
    | mul_X p j hp =>
      simp only [map_mul, hp]
      congr 1
      refine Fin.cases ?_ (fun i => ?_) j
      · simp [nagataPolyEquiv_symm_X_zero]
      · have hne : m i ≠ 0 := by have := hm i; omega
        simp [nagataPolyEquiv_symm_X_succ, zero_pow hne]
  rw [Ideal.map_le_iff_le_comap]
  intro p hp
  change (nagataPolyEquiv V m).symm p ∈ polyMaxIdeal V (n + 1)
  rw [mem_polyMaxIdeal_iff, ← MvPolynomial.eval_zero, h0 p, MvPolynomial.eval_zero]
  exact (mem_polyMaxIdeal_iff V p).mp hp

/-- The Nagata change of variables lifted to `polyLocRing V (n + 1)`. -/
noncomputable def nagataLocMap {n : ℕ} (m : Fin n → ℕ) (hm : ∀ i, 1 ≤ m i) :
    polyLocRing V (n + 1) →+* polyLocRing V (n + 1) :=
  IsLocalization.lift (M := (polyMaxIdeal V (n + 1)).primeCompl)
    (g := (algebraMap (MvPolynomial (Fin (n + 1)) V) (polyLocRing V (n + 1))).comp
      (nagataPolyEquiv V m).toRingHom)
    (fun y => by
      refine IsLocalization.map_units (M := (polyMaxIdeal V (n + 1)).primeCompl)
        (polyLocRing V (n + 1)) ⟨nagataPolyEquiv V m y.1, ?_⟩
      intro hmem
      have hback : (nagataPolyEquiv V m).symm (nagataPolyEquiv V m y.1) ∈
          polyMaxIdeal V (n + 1) :=
        Ideal.map_le_iff_le_comap.mp (nagataPolyEquiv_symm_maps_polyMaxIdeal V m hm) hmem
      rw [AlgEquiv.symm_apply_apply] at hback
      exact y.2 hback)

/-- The inverse Nagata change of variables lifted to `polyLocRing V (n + 1)`. -/
noncomputable def nagataLocMapInv {n : ℕ} (m : Fin n → ℕ) (hm : ∀ i, 1 ≤ m i) :
    polyLocRing V (n + 1) →+* polyLocRing V (n + 1) :=
  IsLocalization.lift (M := (polyMaxIdeal V (n + 1)).primeCompl)
    (g := (algebraMap (MvPolynomial (Fin (n + 1)) V) (polyLocRing V (n + 1))).comp
      (nagataPolyEquiv V m).symm.toRingHom)
    (fun y => by
      refine IsLocalization.map_units (M := (polyMaxIdeal V (n + 1)).primeCompl)
        (polyLocRing V (n + 1)) ⟨(nagataPolyEquiv V m).symm y.1, ?_⟩
      intro hmem
      have hfwd : nagataPolyEquiv V m ((nagataPolyEquiv V m).symm y.1) ∈
          polyMaxIdeal V (n + 1) :=
        Ideal.map_le_iff_le_comap.mp (nagataPolyEquiv_maps_polyMaxIdeal V m hm) hmem
      rw [AlgEquiv.apply_symm_apply] at hfwd
      exact y.2 hfwd)

/-- `nagataLocMap V m hm` maps the maximal ideal of `polyLocRing V (n + 1)` into itself. -/
theorem nagataLocMap_maps_maximalIdeal {n : ℕ} (m : Fin n → ℕ) (hm : ∀ i, 1 ≤ m i) :
    (maximalIdeal (polyLocRing V (n + 1))).map (nagataLocMap V m hm) ≤
      maximalIdeal (polyLocRing V (n + 1)) := by
  rw [← polyMaxIdeal_map_polyLoc, Ideal.map_map]
  have hcomp : (nagataLocMap V m hm).comp
      (algebraMap (MvPolynomial (Fin (n + 1)) V) (polyLocRing V (n + 1))) =
      (algebraMap (MvPolynomial (Fin (n + 1)) V) (polyLocRing V (n + 1))).comp
        (nagataPolyEquiv V m).toRingHom :=
    RingHom.ext fun p => IsLocalization.lift_eq _ p
  rw [hcomp, ← Ideal.map_map]
  exact Ideal.map_mono (nagataPolyEquiv_maps_polyMaxIdeal V m hm)

/-- `nagataLocMapInv V m hm` maps the maximal ideal of `polyLocRing V (n + 1)` into itself. -/
theorem nagataLocMapInv_maps_maximalIdeal {n : ℕ} (m : Fin n → ℕ) (hm : ∀ i, 1 ≤ m i) :
    (maximalIdeal (polyLocRing V (n + 1))).map (nagataLocMapInv V m hm) ≤
      maximalIdeal (polyLocRing V (n + 1)) := by
  rw [← polyMaxIdeal_map_polyLoc, Ideal.map_map]
  have hcomp : (nagataLocMapInv V m hm).comp
      (algebraMap (MvPolynomial (Fin (n + 1)) V) (polyLocRing V (n + 1))) =
      (algebraMap (MvPolynomial (Fin (n + 1)) V) (polyLocRing V (n + 1))).comp
        (nagataPolyEquiv V m).symm.toRingHom :=
    RingHom.ext fun p => IsLocalization.lift_eq _ p
  rw [hcomp, ← Ideal.map_map]
  exact Ideal.map_mono (nagataPolyEquiv_symm_maps_polyMaxIdeal V m hm)

/-- The Nagata change of variables lifted as a ring automorphism of `henselPolyRing V (n + 1)`. -/
noncomputable def nagataHenselEquiv {n : ℕ} (m : Fin n → ℕ) (hm : ∀ i, 1 ≤ m i) :
    henselPolyRing V (n + 1) ≃+* henselPolyRing V (n + 1) :=
  let fwd := TauCeti.Henselization.map (nagataLocMap V m hm) (nagataLocMap_maps_maximalIdeal V m hm)
  let inv := TauCeti.Henselization.map (nagataLocMapInv V m hm)
    (nagataLocMapInv_maps_maximalIdeal V m hm)
  have hleft : inv.comp fwd = RingHom.id _ := by
    rw [← TauCeti.Henselization.map_comp]
    have hid : (nagataLocMapInv V m hm).comp (nagataLocMap V m hm) = RingHom.id _ :=
      IsLocalization.ringHom_ext (polyMaxIdeal V (n + 1)).primeCompl (by
        apply RingHom.ext
        intro p
        change nagataLocMapInv V m hm
          (nagataLocMap V m hm (algebraMap _ _ p)) = algebraMap _ _ p
        rw [nagataLocMap, IsLocalization.lift_eq, RingHom.comp_apply,
          nagataLocMapInv, IsLocalization.lift_eq]
        change algebraMap _ _ ((nagataPolyEquiv V m).symm (nagataPolyEquiv V m p)) = _
        rw [AlgEquiv.symm_apply_apply])
    exact (TauCeti.Henselization.map_unique (RingHom.id _) (Ideal.map_id _).le _ (by
      rw [TauCeti.Henselization.map_comp_algebraMap, hid, RingHom.comp_id])).trans
      TauCeti.Henselization.map_id
  have hright : fwd.comp inv = RingHom.id _ := by
    rw [← TauCeti.Henselization.map_comp]
    have hid : (nagataLocMap V m hm).comp (nagataLocMapInv V m hm) = RingHom.id _ :=
      IsLocalization.ringHom_ext (polyMaxIdeal V (n + 1)).primeCompl (by
        apply RingHom.ext
        intro p
        change nagataLocMap V m hm
          (nagataLocMapInv V m hm (algebraMap _ _ p)) = algebraMap _ _ p
        rw [nagataLocMapInv, IsLocalization.lift_eq, RingHom.comp_apply,
          nagataLocMap, IsLocalization.lift_eq]
        change algebraMap _ _ (nagataPolyEquiv V m ((nagataPolyEquiv V m).symm p)) = _
        rw [AlgEquiv.apply_symm_apply])
    exact (TauCeti.Henselization.map_unique (RingHom.id _) (Ideal.map_id _).le _ (by
      rw [TauCeti.Henselization.map_comp_algebraMap, hid, RingHom.comp_id])).trans
      TauCeti.Henselization.map_id
  { toFun := fwd
    invFun := inv
    left_inv := fun x => DFunLike.congr_fun hleft x
    right_inv := fun x => DFunLike.congr_fun hright x
    map_mul' := fwd.map_mul
    map_add' := fwd.map_add }

/-- `nagataHenselEquiv V m hm` agrees with `nagataPolyEquiv V m` on polynomials. -/
@[simp]
theorem nagataHenselEquiv_polyToHensel {n : ℕ} (m : Fin n → ℕ) (hm : ∀ i, 1 ≤ m i)
    (p : MvPolynomial (Fin (n + 1)) V) :
    nagataHenselEquiv V m hm (polyToHensel V (n + 1) p) =
      polyToHensel V (n + 1) (nagataPolyEquiv V m p) := by
  change TauCeti.Henselization.map (nagataLocMap V m hm) _
      (algebraMap (polyLocRing V (n + 1)) _ (algebraMap _ _ p)) =
    algebraMap (polyLocRing V (n + 1)) _ (algebraMap _ _ (nagataPolyEquiv V m p))
  rw [TauCeti.Henselization.map_algebraMap]
  congr 1
  exact IsLocalization.lift_eq (M := (polyMaxIdeal V (n + 1)).primeCompl) _ p

/-- `(nagataHenselEquiv V m hm).symm` agrees with `(nagataPolyEquiv V m).symm` on polynomials. -/
@[simp]
theorem nagataHenselEquiv_symm_polyToHensel {n : ℕ} (m : Fin n → ℕ) (hm : ∀ i, 1 ≤ m i)
    (p : MvPolynomial (Fin (n + 1)) V) :
    (nagataHenselEquiv V m hm).symm (polyToHensel V (n + 1) p) =
      polyToHensel V (n + 1) ((nagataPolyEquiv V m).symm p) := by
  change TauCeti.Henselization.map (nagataLocMapInv V m hm) _
      (algebraMap (polyLocRing V (n + 1)) _ (algebraMap _ _ p)) =
    algebraMap (polyLocRing V (n + 1)) _ (algebraMap _ _ ((nagataPolyEquiv V m).symm p))
  rw [TauCeti.Henselization.map_algebraMap]
  congr 1
  exact IsLocalization.lift_eq (M := (polyMaxIdeal V (n + 1)).primeCompl) _ p

/-- `henselToSeries` intertwines `nagataHenselEquiv` with `nagataPowerSeriesEquiv`. -/
theorem henselToSeries_nagataHenselEquiv {Λ : Type u} [CommRing Λ] [IsLocalRing Λ]
    [Algebra V Λ] [IsLocalHom (algebraMap V Λ)]
    [IsAdicComplete (maximalIdeal Λ) Λ]
    {n : ℕ} (m : Fin n → ℕ) (hm : ∀ i, 1 ≤ m i) (a : henselPolyRing V (n + 1)) :
    henselToSeries V Λ (n + 1) (nagataHenselEquiv V m hm a) =
      nagataPowerSeriesEquiv Λ m hm (henselToSeries V Λ (n + 1) a) := by
  have heq :
      (henselToSeries V Λ (n + 1)).comp (nagataHenselEquiv V m hm).toRingHom =
      (nagataPowerSeriesEquiv Λ m hm).toRingHom.comp (henselToSeries V Λ (n + 1)) := by
    apply henselPolyRing_ringHom_ext V
    · apply RingHom.ext
      intro p
      change henselToSeries V Λ (n + 1) (nagataHenselEquiv V m hm (polyToHensel V (n + 1) p)) =
        nagataPowerSeriesEquiv Λ m hm (henselToSeries V Λ (n + 1) (polyToHensel V (n + 1) p))
      rw [nagataHenselEquiv_polyToHensel, henselToSeries_polyToHensel, henselToSeries_polyToHensel]
      simp only [polyToSeries, RingHom.comp_apply, MvPolynomial.coeToMvPowerSeries.ringHom_apply]
      have hcomm : MvPolynomial.map (algebraMap V Λ) (nagataPolyEquiv V m p) =
          nagataPolyEquiv Λ m (MvPolynomial.map (algebraMap V Λ) p) := by
        induction p using MvPolynomial.induction_on with
        | C r =>
          rw [← MvPolynomial.algebraMap_eq, AlgEquiv.commutes, MvPolynomial.algebraMap_eq,
            MvPolynomial.map_C, ← MvPolynomial.algebraMap_eq, AlgEquiv.commutes]
        | add p q hp hq => simp only [map_add, hp, hq]
        | mul_X p j hp =>
          simp only [map_mul, hp]
          congr 1
          refine Fin.cases ?_ (fun i => ?_) j
          · simp [nagataPolyEquiv_X_zero]
          · simp [nagataPolyEquiv_X_succ]
      rw [hcomm, ← nagataPowerSeriesEquiv_coe Λ m hm]
    · have h1 :
          ((henselToSeries V Λ (n + 1)).comp (nagataHenselEquiv V m hm).toRingHom).comp
            (algebraMap (polyLocRing V (n + 1)) (henselPolyRing V (n + 1))) =
          (polyLocToSeries V Λ (n + 1)).comp (nagataLocMap V m hm) := by
        apply RingHom.ext
        intro r
        change henselToSeries V Λ (n + 1)
          (TauCeti.Henselization.map (nagataLocMap V m hm) _ (algebraMap _ _ r)) = _
        rw [TauCeti.Henselization.map_algebraMap, henselToSeries_algebraMap]
        rfl
      rw [h1, ← Ideal.map_map]
      exact (Ideal.map_mono (nagataLocMap_maps_maximalIdeal V m hm)).trans
        ((IsLocalRing.map_maximalIdeal_le (polyLocToSeries V Λ (n + 1))).trans
          (IsLocalRing.maximalIdeal_le_jacobson ⊥))
  exact DFunLike.congr_fun heq a

/-- The variable-shift map `polyLocRing V n →+* polyLocRing V (n + 1)` sending `X j ↦ X j.succ`. -/
noncomputable def polyLocSuccMap (n : ℕ) :
    polyLocRing V n →+* polyLocRing V (n + 1) :=
  IsLocalization.lift (M := (polyMaxIdeal V n).primeCompl)
    (g := (algebraMap (MvPolynomial (Fin (n + 1)) V) (polyLocRing V (n + 1))).comp
      (MvPolynomial.rename (R := V) Fin.succ).toRingHom)
    (fun y => by
      refine IsLocalization.map_units (M := (polyMaxIdeal V (n + 1)).primeCompl)
        (polyLocRing V (n + 1)) ⟨MvPolynomial.rename Fin.succ y.1, ?_⟩
      intro hmem
      rw [SetLike.mem_coe, mem_polyMaxIdeal_iff] at hmem
      have hcc : MvPolynomial.constantCoeff (MvPolynomial.rename Fin.succ y.1) =
          MvPolynomial.constantCoeff y.1 := by
        rw [← MvPolynomial.eval_zero, ← MvPolynomial.eval_zero, MvPolynomial.eval_rename]
        rfl
      rw [hcc] at hmem
      exact y.2 ((mem_polyMaxIdeal_iff V y.1).mpr hmem))

/-- `polyLocSuccMap V n` maps `maximalIdeal (polyLocRing V n)` into
`maximalIdeal (polyLocRing V (n + 1))`. -/
theorem polyLocSuccMap_maps_maximalIdeal (n : ℕ) :
    (maximalIdeal (polyLocRing V n)).map (polyLocSuccMap V n) ≤
      maximalIdeal (polyLocRing V (n + 1)) := by
  rw [← polyMaxIdeal_map_polyLoc, Ideal.map_map]
  have hcomp : (polyLocSuccMap V n).comp
      (algebraMap (MvPolynomial (Fin n) V) (polyLocRing V n)) =
      (algebraMap (MvPolynomial (Fin (n + 1)) V) (polyLocRing V (n + 1))).comp
        (MvPolynomial.rename (R := V) Fin.succ).toRingHom :=
    RingHom.ext fun p => IsLocalization.lift_eq (M := (polyMaxIdeal V n).primeCompl) _ p
  rw [hcomp, ← Ideal.map_map, ← polyMaxIdeal_map_polyLoc]
  refine Ideal.map_mono ?_
  rw [Ideal.map_le_iff_le_comap]
  intro p hp
  change MvPolynomial.rename Fin.succ p ∈ polyMaxIdeal V (n + 1)
  rw [mem_polyMaxIdeal_iff, ← MvPolynomial.eval_zero, MvPolynomial.eval_rename]
  change MvPolynomial.eval (0 : Fin n → V) p ∈ maximalIdeal V
  rw [MvPolynomial.eval_zero]
  exact (mem_polyMaxIdeal_iff V p).mp hp

/-- The variable-shift map `henselPolyRing V n →+* henselPolyRing V (n + 1)` sending
`X j ↦ X j.succ`. -/
noncomputable def henselSuccMap (n : ℕ) :
    henselPolyRing V n →+* henselPolyRing V (n + 1) :=
  TauCeti.Henselization.map (polyLocSuccMap V n) (polyLocSuccMap_maps_maximalIdeal V n)

/-- `henselSuccMap V n` agrees with `MvPolynomial.rename Fin.succ` on polynomials. -/
@[simp]
theorem henselSuccMap_polyToHensel {n : ℕ} (p : MvPolynomial (Fin n) V) :
    henselSuccMap V n (polyToHensel V n p) =
      polyToHensel V (n + 1) (MvPolynomial.rename Fin.succ p) := by
  change TauCeti.Henselization.map (polyLocSuccMap V n) _
      (algebraMap (polyLocRing V n) _ (algebraMap _ _ p)) =
    algebraMap (polyLocRing V (n + 1)) _ (algebraMap _ _ (MvPolynomial.rename Fin.succ p))
  rw [TauCeti.Henselization.map_algebraMap]
  congr 1
  exact IsLocalization.lift_eq (M := (polyMaxIdeal V n).primeCompl) _ p

/-- `henselSuccMap V n` maps `maximalIdeal (henselPolyRing V n)` into
`maximalIdeal (henselPolyRing V (n + 1))`. -/
theorem henselSuccMap_maps_maximalIdeal (n : ℕ) :
    (maximalIdeal (henselPolyRing V n)).map (henselSuccMap V n) ≤
      maximalIdeal (henselPolyRing V (n + 1)) := by
  rw [TauCeti.Henselization.maximalIdeal_eq_extended,
    TauCeti.Henselization.maximalIdeal_eq_extended]
  exact TauCeti.Henselization.map_extended_le _ _

/-- Evaluation of `Polynomial (henselPolyRing V n)` into `henselPolyRing V (n + 1)` via
`henselSuccMap V n` on coefficients and `X ↦ X 0`. -/
noncomputable def henselPolyStepEval (n : ℕ) :
    Polynomial (henselPolyRing V n) →+* henselPolyRing V (n + 1) :=
  Polynomial.eval₂RingHom (henselSuccMap V n)
    (polyToHensel V (n + 1) (MvPolynomial.X 0))

/-- `henselPolyStepEval V n` sends a constant polynomial `C a` to `henselSuccMap V n a`. -/
@[simp]
theorem henselPolyStepEval_C {n : ℕ} (a : henselPolyRing V n) :
    henselPolyStepEval V n (Polynomial.C a) = henselSuccMap V n a :=
  Polynomial.eval₂_C _ _

/-- `henselPolyStepEval V n` sends `Polynomial.X` to `polyToHensel V (n + 1) (MvPolynomial.X 0)`. -/
@[simp]
theorem henselPolyStepEval_X (n : ℕ) :
    henselPolyStepEval V n Polynomial.X = polyToHensel V (n + 1) (MvPolynomial.X 0) :=
  Polynomial.eval₂_X _ _

/-- `henselPolyStepEval V n` inverts `MvPolynomial.finSuccEquiv V n` on polynomials mapped via
`polyToHensel`. -/
theorem henselPolyStepEval_finSuccEquiv {n : ℕ} (p : MvPolynomial (Fin (n + 1)) V) :
    henselPolyStepEval V n ((MvPolynomial.finSuccEquiv V n p).map (polyToHensel V n)) =
      polyToHensel V (n + 1) p := by
  induction p using MvPolynomial.induction_on with
  | C r =>
    have hC : MvPolynomial.finSuccEquiv V n (MvPolynomial.C r) =
        Polynomial.C (MvPolynomial.C r) :=
      (MvPolynomial.finSuccEquiv V n).eq_symm_apply.mp
        (DFunLike.congr_fun (MvPolynomial.finSuccEquiv_comp_C_eq_C (R := V) n) r).symm
    rw [hC, Polynomial.map_C, henselPolyStepEval_C, henselSuccMap_polyToHensel,
      MvPolynomial.rename_C]
  | add p q hp hq =>
    simp only [map_add, Polynomial.map_add, hp, hq]
  | mul_X p j hp =>
    simp only [map_mul, Polynomial.map_mul, hp]
    congr 1
    refine Fin.cases ?_ (fun i => ?_) j
    · simp [MvPolynomial.finSuccEquiv_X_zero]
    · simp [MvPolynomial.finSuccEquiv_X_succ]

/-- Under `MvPowerSeries.finSuccEquiv`, `henselToSeries ∘ henselPolyStepEval` agrees with mapping
polynomial coefficients through `henselToSeries V Λ n`. -/
theorem finSuccEquiv_henselToSeries_henselPolyStepEval {Λ : Type u} [CommRing Λ]
    [IsLocalRing Λ] [Algebra V Λ] [IsLocalHom (algebraMap V Λ)]
    [IsAdicComplete (maximalIdeal Λ) Λ]
    {n : ℕ} (f : Polynomial (henselPolyRing V n)) :
    MvPowerSeries.finSuccEquiv Λ n
        (henselToSeries V Λ (n + 1) (henselPolyStepEval V n f)) =
      ((f.map (henselToSeries V Λ n)) : PowerSeries (MvPowerSeries (Fin n) Λ)) := by
  have hC : ∀ a : henselPolyRing V n,
      MvPowerSeries.finSuccEquiv Λ n (henselToSeries V Λ (n + 1) (henselSuccMap V n a)) =
        PowerSeries.C (henselToSeries V Λ n a) := by
    have heq :
        ((MvPowerSeries.finSuccEquiv Λ n).toRingHom.comp (henselToSeries V Λ (n + 1))).comp
          (henselSuccMap V n) =
        PowerSeries.C.comp (henselToSeries V Λ n) := by
      apply henselPolyRing_ringHom_ext V
      · apply RingHom.ext
        intro p
        change MvPowerSeries.finSuccEquiv Λ n
          (henselToSeries V Λ (n + 1) (henselSuccMap V n (polyToHensel V n p))) =
          PowerSeries.C (henselToSeries V Λ n (polyToHensel V n p))
        rw [henselSuccMap_polyToHensel, henselToSeries_polyToHensel, henselToSeries_polyToHensel]
        induction p using MvPolynomial.induction_on with
        | C r =>
          simp [MvPowerSeries.finSuccEquiv_C]
        | add p q hp hq =>
          simp only [map_add, hp, hq]
        | mul_X p j hp =>
          simp only [map_mul, MvPolynomial.rename_X, polyToSeries_X,
            MvPowerSeries.finSuccEquiv_X_succ, hp]
      · have h1 :
            (((MvPowerSeries.finSuccEquiv Λ n).toRingHom.comp (henselToSeries V Λ (n + 1))).comp
              (henselSuccMap V n)).comp
              (algebraMap (polyLocRing V n) (henselPolyRing V n)) =
            ((MvPowerSeries.finSuccEquiv Λ n).toRingHom.comp (polyLocToSeries V Λ (n + 1))).comp
              (polyLocSuccMap V n) := by
          apply RingHom.ext
          intro r
          simp [henselSuccMap]
        rw [h1, ← Ideal.map_map]
        have hle1 := (Ideal.map_mono (polyLocSuccMap_maps_maximalIdeal V n)).trans
          (IsLocalRing.map_maximalIdeal_le (polyLocToSeries V Λ (n + 1)))
        have hle2 : (maximalIdeal (MvPowerSeries (Fin (n + 1)) Λ)).map
            (MvPowerSeries.finSuccEquiv Λ n).toRingHom ≤
            maximalIdeal (PowerSeries (MvPowerSeries (Fin n) Λ)) :=
          (maximalIdeal_map_ringEquiv (MvPowerSeries.finSuccEquiv Λ n).toRingEquiv).le
        rw [← Ideal.map_map]
        exact (Ideal.map_mono hle1).trans
          (hle2.trans (IsLocalRing.maximalIdeal_le_jacobson ⊥))
    intro a
    exact DFunLike.congr_fun heq a
  induction f using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [map_add, Polynomial.map_add, Polynomial.coe_add, hp, hq]
  | monomial k a =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.map_mul, Polynomial.map_C,
      Polynomial.map_pow, Polynomial.map_X, map_mul, map_pow,
      henselPolyStepEval_C, henselPolyStepEval_X, map_mul, map_pow, map_mul, map_pow,
      hC a, henselToSeries_polyToHensel, polyToSeries_X, MvPowerSeries.finSuccEquiv_X_zero]
    simp

/-- The image of `Polynomial.X` under `henselPolyStepEval V n` lies in
`maximalIdeal (henselPolyRing V (n + 1))`. -/
theorem henselPolyStepEval_X_mem_maximalIdeal (n : ℕ) :
    henselPolyStepEval V n Polynomial.X ∈ maximalIdeal (henselPolyRing V (n + 1)) := by
  rw [henselPolyStepEval_X]
  exact polyToHensel_mem_maximalIdeal V (X_mem_polyMaxIdeal V 0)

/-- If every coefficient of `f` lies in `maximalIdeal (henselPolyRing V n) ^ M`, then
`henselPolyStepEval V n f` lies in `maximalIdeal (henselPolyRing V (n + 1)) ^ M`. -/
theorem henselPolyStepEval_mem_maximalIdeal_pow {n M : ℕ}
    (f : Polynomial (henselPolyRing V n))
    (hf : ∀ k, f.coeff k ∈ maximalIdeal (henselPolyRing V n) ^ M) :
    henselPolyStepEval V n f ∈ maximalIdeal (henselPolyRing V (n + 1)) ^ M := by
  rw [Polynomial.as_sum_range_C_mul_X_pow f, map_sum]
  refine Ideal.sum_mem _ fun k _ => ?_
  rw [map_mul, henselPolyStepEval_C]
  have hc : henselSuccMap V n (f.coeff k) ∈ maximalIdeal (henselPolyRing V (n + 1)) ^ M := by
    have hpow := Ideal.pow_right_mono (henselSuccMap_maps_maximalIdeal V n) M
    rw [← Ideal.map_pow] at hpow
    exact hpow (Ideal.mem_map_of_mem _ (hf k))
  exact Ideal.mul_mem_right _ _ hc

/-- If the constant coefficient `f.coeff 0` is a unit, then `henselPolyStepEval V n f` is a
unit. -/
theorem isUnit_henselPolyStepEval_of_isUnit_coeff_zero {n : ℕ}
    (f : Polynomial (henselPolyRing V n)) (hu : IsUnit (f.coeff 0)) :
    IsUnit (henselPolyStepEval V n f) := by
  have hsplit : f = Polynomial.C (f.coeff 0) + Polynomial.X * f.divX := by
    ext k
    cases k with
    | zero => simp
    | succ k => simp [Polynomial.coeff_X_mul]
  rw [hsplit, map_add, map_mul, henselPolyStepEval_C]
  have h1 : IsUnit (henselSuccMap V n (f.coeff 0)) := hu.map (henselSuccMap V n)
  have h2 : henselPolyStepEval V n Polynomial.X * henselPolyStepEval V n f.divX ∈
      maximalIdeal (henselPolyRing V (n + 1)) :=
    Ideal.mul_mem_right _ _ (henselPolyStepEval_X_mem_maximalIdeal V n)
  by_contra hnot
  have hmem : henselSuccMap V n (f.coeff 0) +
      henselPolyStepEval V n Polynomial.X * henselPolyStepEval V n f.divX ∈
      maximalIdeal (henselPolyRing V (n + 1)) :=
    (IsLocalRing.mem_maximalIdeal _).mpr hnot
  have hsub := Ideal.sub_mem _ hmem h2
  rw [add_sub_cancel_right] at hsub
  exact ((IsLocalRing.mem_maximalIdeal _).mp hsub) h1

end FunctorialMaps

end TauCeti.AlgebraicGeometry
