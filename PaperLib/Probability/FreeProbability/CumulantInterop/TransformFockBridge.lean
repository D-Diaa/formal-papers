module

public import TauCeti.Probability.FreeProbability.Cumulant.Basic
public import TauCeti.Probability.FreeProbability.CentralLimit
public import TauCeti.Probability.FreeProbability.Circular
public import PaperLib.Probability.FreeProbability.FockSpace
public import PaperLib.Probability.FreeProbability.FreeBernoulli
public import PaperLib.Probability.FreeProbability.HaarUnitary
public import PaperLib.Probability.FreeProbability.STransform

import TauCeti.Probability.FreeProbability.Cumulant.BoxedConvolution.Associative
import TauCeti.RingTheory.PowerSeries.SubstInv
import TauCeti.RingTheory.PowerSeries.Substitution

/-!
# Noncrossing Cumulant, Voiculescu `R`/`S`-Transform, and Fock-Space Interoperability Bridges

This module establishes cross-stack bridges between noncrossing partition free cumulants
(`TauCeti.freeCumulant`), full Fock-space creation and annihilation operators
(`ProbabilityTheory.fockCoordCreation`, `ProbabilityTheory.fockCoordAnnihilation`,
`ProbabilityTheory.fockField`), Voiculescu's formal `R`-series (`TauCeti.rSeries`) and boxed
`S`-series (`TauCeti.sSeries`, `PowerSeries.boxedSSeries`), classical free probability laws
(semicircular, free Bernoulli, and free Poisson / Marchenko–Pastur), and polar decompositions
linking `TauCeti.IsCircular` with `ProbabilityTheory.IsHaarUnitary`.

## Main declarations

* `Probability.FreeProbability.CumulantInterop.fockInner_fockAnnihilation_left`,
  `Probability.FreeProbability.CumulantInterop.fockInner_fockField_symm`,
  `Probability.FreeProbability.CumulantInterop.fockInner_fockCoordField_symm`,
  `Probability.FreeProbability.CumulantInterop.fockCreationAnnihilation_semicircle_moments`,
  `Probability.FreeProbability.CumulantInterop.semicircle_freeCumulant_eq_ite_two`,
  `Probability.FreeProbability.CumulantInterop.isSemicircular_iff_rSeries_eq`,
  `Probability.FreeProbability.CumulantInterop.isSemicircular_iff_momentSeries_quadratic`:
  formal self-adjointness of `ℓ + ℓ*` with respect to the Fock word pairing, Catalan even moments,
  noncrossing free cumulants `κ_n = δ_{n,2}`, and `R`-series / quadratic moment-series
  characterizations of semicircular elements.
* `Probability.FreeProbability.CumulantInterop.reciprocalCauchySeries`,
  `Probability.FreeProbability.CumulantInterop.reciprocalCauchyInverseSeries`,
  `reciprocalCauchyInverseSeries_mul_freeCumulantSeries`,
  `Probability.FreeProbability.CumulantInterop.rTransform_from_tauCeti_freeCumulants`:
  formal reciprocal Cauchy series `U(X) = X · M(X)`, its compositional inverse `U^{⟨-1⟩}(X)`,
  Voiculescu's identity `U^{⟨-1⟩}(X) (1 + X R(X)) = X`, and characterizations of Voiculescu's
  `R`-transform from `TauCeti.freeCumulant`.
* `Probability.FreeProbability.CumulantInterop.rTransform_sTransform_lagrange_duality`,
  `Probability.FreeProbability.CumulantInterop.eq_sSeries_iff_mul_rSeries_subst_eq_one`,
  `Probability.FreeProbability.CumulantInterop.eq_rSeries_iff_mul_sSeries_subst_eq_one`,
  `Probability.FreeProbability.CumulantInterop.hasBernoulliMoments_rSeries_quadratic`,
  `Probability.FreeProbability.CumulantInterop.isSemicircular_add_algebraMap_sSeries_quadratic`,
  `Probability.FreeProbability.CumulantInterop.freePoisson_marchenkoPastur_cumulants`:
  formal Lagrange functional-inverse duality `S(X) R(X S(X)) = 1` and `R(X) S(X R(X)) = 1`
  between Voiculescu's `R`-series and `S`-series, recovering free Bernoulli, shifted semicircle,
  and Marchenko–Pastur / free Poisson transforms and cumulants.
* `Probability.FreeProbability.CumulantInterop.isCircular_iff_isRDiagonal_and_determining`,
  `Probability.FreeProbability.CumulantInterop.isFreePoisson_mul_star_of_isCircular`,
  `Probability.FreeProbability.CumulantInterop.circular_haarUnitary_polar_bridge`,
  `Probability.FreeProbability.CumulantInterop.isCircular_mul_of_isStarFreelyIndependentElements`:
  `R`-diagonal characterization of circular elements, Marchenko–Pastur norm-square laws, and
  Voiculescu's polar decomposition equivalence between circular elements and star-free products
  of Haar unitaries with self-adjoint semicircular or quarter-circular radial parts.

## Source correspondence

* Companion TeX (`\label{sec:fp-cumulant-r-s-fock-bridge}`):
  * `\label{thm:fp-fock-semicircle-cumulants}`:
    `fockInner_fockAnnihilation_left`, `fockInner_fockField_symm`,
    `fockInner_fockCoordField_symm`, `fockField_semicircle_moments`,
    `fockCreationAnnihilation_semicircle_moments`,
    `fockCreationAnnihilation_freeCumulant_eq_ite_two`,
    `semicircle_freeCumulant_eq_ite_two`, `isSemicircular_iff_rSeries_eq`,
    `isSemicircular_iff_freeCumulantSeries_eq`, `isSemicircular_iff_momentSeries_quadratic`.
  * `\label{def:fp-reciprocal-cauchy-series}`:
    `reciprocalCauchySeries`, `reciprocalCauchyInverseSeries`.
  * `\label{thm:fp-rtransform-from-cumulants}`:
    `reciprocalCauchyInverseSeries_mul_freeCumulantSeries`,
    `eq_rSeries_iff_subst_reciprocalCauchySeries`,
    `eq_rSeries_iff_mul_reciprocalCauchyInverseSeries`,
    `rTransform_from_tauCeti_freeCumulants`.
  * `\label{thm:fp-r-s-lagrange-duality}`:
    `boxedSSeries_mul_subst_eq_one`, `rTransform_sTransform_lagrange_duality`,
    `eq_sSeries_iff_mul_rSeries_subst_eq_one`, `eq_rSeries_iff_mul_sSeries_subst_eq_one`,
    `hasBernoulliMoments_rSeries_quadratic`,
    `isSemicircular_add_algebraMap_sSeries_quadratic`,
    `freePoisson_marchenkoPastur_cumulants`, `fockFreePoisson_marchenkoPastur_cumulants`.
  * `\label{thm:fp-circular-haar-polar-bridge}`:
    `isCircular_iff_isRDiagonal_and_determining`, `isFreePoisson_mul_star_of_isCircular`,
    `isFreePoisson_star_mul_of_isCircular`, `circular_haarUnitary_polar_bridge`,
    `isCircular_mul_of_haarUnitary_of_isSemicircular`,
    `isCircular_mul_of_isStarFreelyIndependentElements`,
    `exists_fock_semicircle_and_poisson_witness`.
-/

public section

open Finset Matrix PowerSeries ProbabilityTheory TauCeti

namespace Probability.FreeProbability.CumulantInterop

/-! ### 1. Fock `ℓ + ℓ*` Symmetry, Catalan Moments, and Semicircular Free Cumulants -/

section FockAndSemicircle

variable {R ι : Type*}

section SemiringSymmetry

variable [CommSemiring R]

/-- Left annihilation is the formal adjoint of left creation with respect to `fockInner R ι`. -/
theorem fockInner_fockAnnihilation_left (v : ι →₀ R) (x y : FreeAlgebra R ι) :
    fockInner R ι (fockAnnihilation v x) y = fockInner R ι x (fockCreation v y) := by
  rw [fockInner_comm _ y, ← fockInner_fockCreation_left, fockInner_comm _ x]

/-- A Fock field operator `fockField (fun i ↦ v i) v = ℓ(v) + ℓ(v)*` with matching creation and
annihilation vector `v` is formally symmetric (self-adjoint) with respect to `fockInner R ι`. -/
theorem fockInner_fockField_symm (v : ι →₀ R) (x y : FreeAlgebra R ι) :
    fockInner R ι (fockField (fun i ↦ v i) v x) y =
      fockInner R ι x (fockField (fun i ↦ v i) v y) := by
  simp only [fockField_apply, map_add, LinearMap.add_apply, fockInner_fockCreation_left,
    fockInner_fockAnnihilation_left]
  exact add_comm _ _

/-- Each coordinate creation-plus-annihilation operator `ℓ_i + ℓ_i*` is formally symmetric
(self-adjoint) with respect to the canonical Fock inner product `fockInner R ι`. -/
theorem fockInner_fockCoordField_symm [DecidableEq ι] (i : ι) (x y : FreeAlgebra R ι) :
    fockInner R ι ((fockCoordCreation R i + fockCoordAnnihilation R i) x) y =
      fockInner R ι x ((fockCoordCreation R i + fockCoordAnnihilation R i) y) := by
  have hpi : (Pi.single i (1 : R) : ι → R) = fun j ↦ Finsupp.single i (1 : R) j := by
    funext j
    simp [Pi.single_apply, Finsupp.single_apply, eq_comm]
  rw [fockCoordCreation_def, fockCoordAnnihilation_def, hpi, ← fockField_def]
  exact fockInner_fockField_symm (Finsupp.single i 1) x y

end SemiringSymmetry

section RingCumulants

variable [CommRing R]

/-- Vacuum moments of a general Fock creation-plus-annihilation operator `ℓ(v) + ℓ*(ξ)` vanish in
odd degree and equal `(∑_i ξ_i v_i)^{n/2} C_{n/2}` in even degree. -/
theorem fockField_semicircle_moments (ξ : ι → R) (v : ι →₀ R) (n : ℕ) :
    fockVacuumExpectation R ι ((fockCreation v + fockAnnihilation ξ) ^ n) =
      if Even n then (v.sum fun i c ↦ ξ i * c) ^ (n / 2) * (catalan (n / 2) : R) else 0 := by
  rw [← fockField_def]
  exact (isSemicircular_fockField ξ v).apply_pow n

/-- **Fock creation-plus-annihilation Catalan moments**: for any mode `i : ι`, the formally
self-adjoint operator `ℓ_i + ℓ_i*` on `FreeAlgebra R ι` has vacuum moments equal to the Catalan
numbers `C_{n/2}` in even degree and `0` in odd degree. -/
theorem fockCreationAnnihilation_semicircle_moments [DecidableEq ι] (i : ι) (n : ℕ) :
    fockVacuumExpectation R ι ((fockCoordCreation R i + fockCoordAnnihilation R i) ^ n) =
      if Even n then (catalan (n / 2) : R) else 0 := by
  rw [← fockCoordField_def, (isSemicircular_fockCoordField (R := R) i).apply_pow n, one_pow,
    one_mul]

/-- Every nonempty univariate noncrossing free cumulant of `ℓ_i + ℓ_i*` on Fock space equals `1`
in order `2` and `0` in all other orders (`κ_n = δ_{n,2}`). -/
theorem fockCreationAnnihilation_freeCumulant_eq_ite_two [DecidableEq ι] (i : ι)
    {α : Type*} [LinearOrder α] {s : Finset α} (hs : s.Nonempty) :
    freeCumulant (fockVacuumExpectation R ι)
        (fun _ ↦ fockCoordCreation R i + fockCoordAnnihilation R i) s =
      if #s = 2 then 1 else 0 := by
  rw [← fockCoordField_def]
  exact (isSemicircular_fockCoordField (R := R) i).freeCumulant_const hs

/-- **Semicircle free cumulants (`κ_n = v · δ_{n,2}`)**: for any semicircular element `a` of
variance `v` in an `R`-algebra `(A, φ)` and any `n ≠ 0`, the `n`-th univariate `TauCeti` free
cumulant `freeCumulant φ (fun _ : Fin n ↦ a) univ` equals `v` when `n = 2` and `0` otherwise. -/
theorem semicircle_freeCumulant_eq_ite_two {A : Type*} [Ring A] [Algebra R A]
    {φ : A →ₗ[R] R} {a : A} {v : R} (ha : IsSemicircular φ a v) {n : ℕ} (hn : n ≠ 0) :
    freeCumulant φ (fun _ : Fin n ↦ a) univ = if n = 2 then v else 0 := by
  have hne : (univ : Finset (Fin n)).Nonempty := ⟨⟨0, Nat.pos_of_ne_zero hn⟩, mem_univ _⟩
  simpa using ha.freeCumulant_const hne

/-- An element `a` in a normalized `R`-algebra `(A, φ)` (`φ 1 = 1`) is semicircular of variance `v`
if and only if its Voiculescu `R`-series equals `v X`. -/
theorem isSemicircular_iff_rSeries_eq {A : Type*} [Ring A] [Algebra R A]
    {φ : A →ₗ[R] R} (hφ : φ 1 = 1) {a : A} {v : R} :
    IsSemicircular φ a v ↔ rSeries φ a = C v * X := by
  rw [isSemicircular_iff_freeCumulant_const hφ]
  constructor
  · intro h
    ext n
    rw [coeff_rSeries, h (n + 1) (Nat.succ_ne_zero n), coeff_C_mul, coeff_X]
    rcases eq_or_ne n 1 with rfl | hn
    · simp
    · have hn2 : n + 1 ≠ 2 := by omega
      simp [hn2, hn]
  · intro h n hn
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
    have hm := congrArg (coeff m) h
    rw [coeff_rSeries, coeff_C_mul, coeff_X] at hm
    rcases eq_or_ne m 1 with rfl | hm1
    · simpa using hm
    · have hm2 : m + 1 ≠ 2 := by omega
      simpa [hm2, hm1] using hm

/-- An element `a` in a normalized `R`-algebra `(A, φ)` (`φ 1 = 1`) is semicircular of variance `v`
if and only if its free cumulant series equals `1 + v X^2`. -/
theorem isSemicircular_iff_freeCumulantSeries_eq {A : Type*} [Ring A] [Algebra R A]
    {φ : A →ₗ[R] R} (hφ : φ 1 = 1) {a : A} {v : R} :
    IsSemicircular φ a v ↔ freeCumulantSeries φ a = 1 + C v * X ^ 2 := by
  rw [isSemicircular_iff_rSeries_eq hφ]
  constructor
  · intro h
    rw [freeCumulantSeries_eq_one_add_X_mul_rSeries, h]
    ring
  · intro h
    rw [freeCumulantSeries_eq_one_add_X_mul_rSeries] at h
    ext n
    have hn := congrArg (coeff (n + 1)) h
    simpa [coeff_succ_X_mul, sq, ← mul_assoc, mul_comm X (C v)] using hn

private lemma subst_C_of_hasSubst {f : R⟦X⟧} (hf : HasSubst f) (c : R) :
    (C c : R⟦X⟧).subst f = C c := by
  rw [C_eq_algebraMap, ← PowerSeries.coe_substAlgHom hf, AlgHom.commutes]

/-- An element `a` in an `R`-algebra `(A, φ)` is semicircular of variance `v` if and only if its
moment series satisfies the Catalan quadratic functional equation
`momentSeries φ a = 1 + C v * X ^ 2 * momentSeries φ a ^ 2`. -/
theorem isSemicircular_iff_momentSeries_quadratic {A : Type*} [Ring A] [Algebra R A]
    {φ : A →ₗ[R] R} {a : A} {v : R} :
    IsSemicircular φ a v ↔
      momentSeries φ a = 1 + C v * X ^ 2 * momentSeries φ a ^ 2 := by
  constructor
  · intro ha
    have hr : rSeries φ a = C v * X := (isSemicircular_iff_rSeries_eq ha.apply_one).mp ha
    have hm := momentSeries_eq_one_add_X_mul_momentSeries_mul_rSeries_subst a ha.apply_one
    have hsub : HasSubst (X * momentSeries φ a) := .of_constantCoeff_zero' (by simp)
    rw [hr, subst_mul hsub, subst_C_of_hasSubst hsub, subst_X hsub] at hm
    linear_combination hm
  · intro hquad
    have hφ : φ 1 = 1 := by
      have h0 := congrArg constantCoeff hquad
      simpa [constantCoeff_momentSeries, sq] using h0
    rw [isSemicircular_iff_freeCumulantSeries_eq hφ]
    symm
    refine eq_freeCumulantSeries_of_subst_eq a hφ ?_
    have hsub : HasSubst (X * momentSeries φ a) := .of_constantCoeff_zero' (by simp)
    rw [subst_add hsub, subst_one, subst_mul hsub, subst_C_of_hasSubst hsub, subst_pow hsub,
      subst_X hsub]
    linear_combination -hquad

end RingCumulants

end FockAndSemicircle

/-! ### 2. Formal Reciprocal Cauchy Series & Voiculescu `R`-Transform from `freeCumulant` -/

section ReciprocalCauchyAndRTransform

variable {R A : Type*} [CommRing R] [Monoid A]

/-- The *formal reciprocal Cauchy series* `U_{φ, a}(X) = X · M_{φ, a}(X) = ∑_{n ≥ 0} φ(a^n) X^{n+1}`
encoding the formal Laurent expansion of the Cauchy transform `G_{φ, a}(1/X)`. -/
noncomputable def reciprocalCauchySeries (φ : A → R) (a : A) : R⟦X⟧ :=
  X * momentSeries φ a

/-- Definitional unfolding of `reciprocalCauchySeries`. -/
theorem reciprocalCauchySeries_def (φ : A → R) (a : A) :
    reciprocalCauchySeries φ a = X * momentSeries φ a := by
  rw [reciprocalCauchySeries]

@[simp]
theorem constantCoeff_reciprocalCauchySeries (φ : A → R) (a : A) :
    constantCoeff (reciprocalCauchySeries φ a) = 0 := by
  simp [reciprocalCauchySeries]

@[simp]
theorem coeff_succ_reciprocalCauchySeries (φ : A → R) (a : A) (n : ℕ) :
    coeff (n + 1) (reciprocalCauchySeries φ a) = φ (a ^ n) := by
  simp [reciprocalCauchySeries, coeff_succ_X_mul, coeff_momentSeries]

/-- When `φ 1 = 1`, the linear coefficient of `reciprocalCauchySeries φ a` is a unit (`1`). -/
theorem isUnit_coeff_one_reciprocalCauchySeries (φ : A → R) (a : A) (hφ : φ 1 = 1) :
    IsUnit (coeff 1 (reciprocalCauchySeries φ a)) := by
  rw [reciprocalCauchySeries_def]
  exact isUnit_coeff_one_X_mul_momentSeries a hφ

/-- The compositional inverse `U_{φ, a}^{⟨-1⟩}(X)` of `reciprocalCauchySeries φ a` for a normalized
functional `φ 1 = 1`, representing the reciprocal `1 / K_{φ, a}(X)` of Voiculescu's `K`-series. -/
noncomputable def reciprocalCauchyInverseSeries (φ : A → R) (a : A) (hφ : φ 1 = 1) : R⟦X⟧ :=
  (reciprocalCauchySeries φ a).substInvOfIsUnit (isUnit_coeff_one_reciprocalCauchySeries φ a hφ)

/-- Definitional unfolding of `reciprocalCauchyInverseSeries`. -/
theorem reciprocalCauchyInverseSeries_def (φ : A → R) (a : A) (hφ : φ 1 = 1) :
    reciprocalCauchyInverseSeries φ a hφ =
      (reciprocalCauchySeries φ a).substInvOfIsUnit
        (isUnit_coeff_one_reciprocalCauchySeries φ a hφ) := by
  rw [reciprocalCauchyInverseSeries]

@[simp]
theorem constantCoeff_reciprocalCauchyInverseSeries (φ : A → R) (a : A) (hφ : φ 1 = 1) :
    constantCoeff (reciprocalCauchyInverseSeries φ a hφ) = 0 := by
  simp [reciprocalCauchyInverseSeries]

/-- Right compositional-inverse identity `U(U^{⟨-1⟩}(X)) = X`. -/
@[simp]
theorem reciprocalCauchySeries_subst_inverse (φ : A → R) (a : A) (hφ : φ 1 = 1) :
    (reciprocalCauchySeries φ a).subst (reciprocalCauchyInverseSeries φ a hφ) = X := by
  rw [reciprocalCauchyInverseSeries_def]
  exact (reciprocalCauchySeries φ a).subst_substInvOfIsUnit_right
    (constantCoeff_reciprocalCauchySeries φ a) (isUnit_coeff_one_reciprocalCauchySeries φ a hφ)

/-- Left compositional-inverse identity `U^{⟨-1⟩}(U(X)) = X`. -/
@[simp]
theorem reciprocalCauchyInverseSeries_subst_self (φ : A → R) (a : A) (hφ : φ 1 = 1) :
    (reciprocalCauchyInverseSeries φ a hφ).subst (reciprocalCauchySeries φ a) = X := by
  rw [reciprocalCauchyInverseSeries_def]
  exact (reciprocalCauchySeries φ a).subst_substInvOfIsUnit_left
    (constantCoeff_reciprocalCauchySeries φ a) (isUnit_coeff_one_reciprocalCauchySeries φ a hφ)

/-- **Voiculescu's Cauchy–`R`-transform inverse relation** in `R⟦X⟧`:
`U_{φ, a}^{⟨-1⟩}(X) · (1 + X · R_{φ, a}(X)) = X` (equivalently `1 / U^{⟨-1⟩}(X) = 1/X + R(X)`). -/
theorem reciprocalCauchyInverseSeries_mul_freeCumulantSeries
    {φ : A → R} (hφ : φ 1 = 1) (a : A) :
    reciprocalCauchyInverseSeries φ a hφ * freeCumulantSeries φ a = X := by
  have hfc : freeCumulantSeries φ a =
      (momentSeries φ a).subst (reciprocalCauchyInverseSeries φ a hφ) := by
    rw [freeCumulantSeries_eq_subst_substInvOfIsUnit a hφ, reciprocalCauchyInverseSeries_def]
    congr 1
  have hsub : HasSubst (reciprocalCauchyInverseSeries φ a hφ) :=
    .of_constantCoeff_zero' (constantCoeff_reciprocalCauchyInverseSeries φ a hφ)
  have hU := reciprocalCauchySeries_subst_inverse φ a hφ
  rw [reciprocalCauchySeries_def, subst_mul hsub, subst_X hsub, ← hfc] at hU
  exact hU

/-- `R₀` equals Voiculescu's `R`-series `rSeries φ a` if and only if `1 + X * R₀` satisfies the
moment–cumulant substitution equation `(1 + X * R₀).subst (reciprocalCauchySeries φ a) = M(X)`. -/
theorem eq_rSeries_iff_subst_reciprocalCauchySeries {φ : A → R} (hφ : φ 1 = 1) (a : A)
    {R₀ : R⟦X⟧} :
    R₀ = rSeries φ a ↔
      (1 + X * R₀).subst (reciprocalCauchySeries φ a) = momentSeries φ a := by
  constructor
  · rintro rfl
    rw [← freeCumulantSeries_eq_one_add_X_mul_rSeries, reciprocalCauchySeries_def]
    exact freeCumulantSeries_subst_X_mul_momentSeries a hφ
  · intro h
    rw [reciprocalCauchySeries_def] at h
    have hC : 1 + X * R₀ = freeCumulantSeries φ a :=
      eq_freeCumulantSeries_of_subst_eq a hφ h
    rw [freeCumulantSeries_eq_one_add_X_mul_rSeries] at hC
    ext n
    simpa [coeff_succ_X_mul] using congrArg (coeff (n + 1)) hC

/-- `R₀` equals Voiculescu's `R`-series `rSeries φ a` if and only if
`reciprocalCauchyInverseSeries φ a hφ * (1 + X * R₀) = X`. -/
theorem eq_rSeries_iff_mul_reciprocalCauchyInverseSeries {φ : A → R} (hφ : φ 1 = 1) (a : A)
    {R₀ : R⟦X⟧} :
    R₀ = rSeries φ a ↔
      reciprocalCauchyInverseSeries φ a hφ * (1 + X * R₀) = X := by
  constructor
  · rintro rfl
    rw [← freeCumulantSeries_eq_one_add_X_mul_rSeries]
    exact reciprocalCauchyInverseSeries_mul_freeCumulantSeries hφ a
  · intro h
    have hEq : reciprocalCauchyInverseSeries φ a hφ * (1 + X * R₀) =
        reciprocalCauchyInverseSeries φ a hφ * freeCumulantSeries φ a :=
      h.trans (reciprocalCauchyInverseSeries_mul_freeCumulantSeries hφ a).symm
    have hsub : HasSubst (reciprocalCauchySeries φ a) :=
      .of_constantCoeff_zero' (constantCoeff_reciprocalCauchySeries φ a)
    have hS := congrArg (fun f : R⟦X⟧ ↦ f.subst (reciprocalCauchySeries φ a)) hEq
    rw [subst_mul hsub, subst_mul hsub, reciprocalCauchyInverseSeries_subst_self] at hS
    rw [reciprocalCauchySeries_def, freeCumulantSeries_subst_X_mul_momentSeries a hφ] at hS
    rw [eq_rSeries_iff_subst_reciprocalCauchySeries hφ a, reciprocalCauchySeries_def]
    ext n
    simpa [coeff_succ_X_mul] using congrArg (coeff (n + 1)) hS

/-- **Construction and functional characterizations of Voiculescu's `R`-transform from
`TauCeti.freeCumulant`**: for any normalized functional `φ 1 = 1`, `rSeries φ a` is the formal
generating series `∑_{n ≥ 0} κ_{n+1}(a) X^n` of univariate noncrossing cumulants and is uniquely
characterized both by `(1 + X R).subst (U(X)) = M(X)` and by `U^{⟨-1⟩}(X) (1 + X R(X)) = X`. -/
theorem rTransform_from_tauCeti_freeCumulants {φ : A → R} (hφ : φ 1 = 1) (a : A) (R₀ : R⟦X⟧) :
    rSeries φ a = (PowerSeries.mk fun n ↦ freeCumulant φ (fun _ : Fin (n + 1) ↦ a) univ) ∧
      (R₀ = rSeries φ a ↔
        (1 + X * R₀).subst (reciprocalCauchySeries φ a) = momentSeries φ a) ∧
      (R₀ = rSeries φ a ↔
        reciprocalCauchyInverseSeries φ a hφ * (1 + X * R₀) = X) := by
  refine ⟨?_, eq_rSeries_iff_subst_reciprocalCauchySeries hφ a,
    eq_rSeries_iff_mul_reciprocalCauchyInverseSeries hφ a⟩
  ext n
  simp [coeff_rSeries]

end ReciprocalCauchyAndRTransform

/-! ### 3. Formal Lagrange Duality Between `R`-Transform and `STransform` & Classical Laws -/

section LagrangeDualityAndClassicalLaws

variable {R : Type*} [CommRing R]

private lemma mul_X_injective {f g : R⟦X⟧} (h : X * f = X * g) : f = g := by
  ext n
  simpa [coeff_succ_X_mul] using congrArg (coeff (n + 1)) h

/-- **Symmetric formal Lagrange duality on `PowerSeries.boxedSSeries`**: for any formal power
series `R₀ ∈ R⟦X⟧` with unit constant term, setting `S₀ = (1 + X * R₀).boxedSSeries _`, both
`S₀ * R₀.subst (X * S₀) = 1` and `R₀ * S₀.subst (X * R₀) = 1` hold in `R⟦X⟧`. -/
theorem boxedSSeries_mul_subst_eq_one {R₀ : R⟦X⟧} (hR₀ : IsUnit (constantCoeff R₀)) :
    let h1 : IsUnit (coeff 1 (1 + X * R₀)) := by
      simpa [coeff_succ_X_mul, coeff_zero_eq_constantCoeff] using hR₀
    let S₀ := (1 + X * R₀).boxedSSeries h1
    S₀ * R₀.subst (X * S₀) = 1 ∧ R₀ * S₀.subst (X * R₀) = 1 := by
  intro h1 S₀
  have hc0 : constantCoeff (1 + X * R₀) = 1 := by simp
  have hleft := sub_one_subst_X_mul_boxedSSeries hc0 h1
  have hright := X_mul_boxedSSeries_subst_sub_one hc0 h1
  simp only [add_sub_cancel_left] at hleft hright
  have hsubS : HasSubst (X * S₀) := .of_constantCoeff_zero' (by simp)
  have hsubR : HasSubst (X * R₀) := .of_constantCoeff_zero' (by simp)
  rw [subst_mul hsubS, subst_X hsubS] at hleft
  rw [subst_mul hsubR, subst_X hsubR] at hright
  exact ⟨mul_X_injective (by simpa [mul_assoc] using hleft),
    mul_X_injective (by simpa [mul_assoc] using hright)⟩

/-- **Formal Lagrange / compositional-inverse duality between Voiculescu's `R`-transform and
`S`-transform**: for any element `a` in a normalized space `(A, φ)` (`φ 1 = 1`) with invertible
first moment `ha : IsUnit (φ a)`, `R = rSeries φ a` and `S = sSeries φ a ha` satisfy the
symmetric functional equations `S(X) · R(X · S(X)) = 1` and `R(X) · S(X · R(X)) = 1` in `R⟦X⟧`. -/
theorem rTransform_sTransform_lagrange_duality {A : Type*} [Monoid A] {φ : A → R}
    (hφ : φ 1 = 1) {a : A} (ha : IsUnit (φ a)) :
    sSeries φ a ha * (rSeries φ a).subst (X * sSeries φ a ha) = 1 ∧
      rSeries φ a * (sSeries φ a ha).subst (X * rSeries φ a) = 1 := by
  have hR₀ : IsUnit (constantCoeff (rSeries φ a)) := by
    simpa [constantCoeff_rSeries] using ha
  have hbox := boxedSSeries_mul_subst_eq_one hR₀
  have hS : sSeries φ a ha =
      (1 + X * rSeries φ a).boxedSSeries (by
        simpa [coeff_succ_X_mul, coeff_zero_eq_constantCoeff, constantCoeff_rSeries] using ha) := by
    rw [sSeries_eq_boxedSSeries_freeCumulantSeries a hφ ha]
    congr 1
    exact freeCumulantSeries_eq_one_add_X_mul_rSeries φ a
  simpa [← hS] using hbox

/-- `S` equals Voiculescu's `S`-series `sSeries φ a ha` if and only if
`S * (rSeries φ a).subst (X * S) = 1`. -/
theorem eq_sSeries_iff_mul_rSeries_subst_eq_one {A : Type*} [Monoid A] {φ : A → R}
    (hφ : φ 1 = 1) {a : A} (ha : IsUnit (φ a)) {S : R⟦X⟧} :
    S = sSeries φ a ha ↔ S * (rSeries φ a).subst (X * S) = 1 := by
  constructor
  · rintro rfl
    exact (rTransform_sTransform_lagrange_duality hφ ha).1
  · intro h
    rw [eq_sSeries_iff a hφ ha, freeCumulantSeries_eq_one_add_X_mul_rSeries, add_sub_cancel_left]
    have hsub : HasSubst (X * S) := .of_constantCoeff_zero' (by simp)
    rw [subst_mul hsub, subst_X hsub, mul_assoc, h, mul_one]

/-- `R₀` equals Voiculescu's `R`-series `rSeries φ a` if and only if
`R₀ * (sSeries φ a ha).subst (X * R₀) = 1` and `IsUnit (constantCoeff R₀)`. -/
theorem eq_rSeries_iff_mul_sSeries_subst_eq_one {A : Type*} [Monoid A] {φ : A → R}
    (hφ : φ 1 = 1) {a : A} (ha : IsUnit (φ a)) {R₀ : R⟦X⟧} :
    R₀ = rSeries φ a ↔
      IsUnit (constantCoeff R₀) ∧ R₀ * (sSeries φ a ha).subst (X * R₀) = 1 := by
  constructor
  · rintro rfl
    exact ⟨by simpa [constantCoeff_rSeries] using ha,
      (rTransform_sTransform_lagrange_duality hφ ha).2⟩
  · rintro ⟨hR₀, hmul⟩
    have hP0 : constantCoeff (X * R₀) = 0 := by simp
    have hP1 : IsUnit (coeff 1 (X * R₀)) := by
      simpa [coeff_succ_X_mul, coeff_zero_eq_constantCoeff] using hR₀
    have hsubR : HasSubst (X * R₀) := .of_constantCoeff_zero' hP0
    have hXR : (X * sSeries φ a ha).subst (X * R₀) = X := by
      rw [subst_mul hsubR, subst_X hsubR, mul_assoc, hmul, mul_one]
    have hinv : X * sSeries φ a ha = (X * R₀).substInvOfIsUnit hP1 := by
      have hsubI : HasSubst ((X * R₀).substInvOfIsUnit hP1) := .substInvOfIsUnit _ _
      have htmp := (subst_eq_iff_eq_subst_substInvOfIsUnit hP0 hP1).mp hXR
      rwa [subst_X hsubI] at htmp
    have hleft : (X * R₀).subst (X * sSeries φ a ha) = X := by
      rw [hinv]
      exact (X * R₀).subst_substInvOfIsUnit_right hP0 hP1
    have hXS := X_mul_sSeries_subst_freeCumulantSeries_sub_one a hφ ha
    have hsubC : HasSubst (freeCumulantSeries φ a - 1) :=
      .of_constantCoeff_zero' (by simp [constantCoeff_freeCumulantSeries])
    have hsubst_X (g : R⟦X⟧) : g.subst (X : R⟦X⟧) = g := by
      ext n
      rw [coeff_subst_eq_sum_range g (by simp), Finset.sum_eq_single n
        (fun k _ hkn ↦ by simp [coeff_X_pow, Ne.symm hkn])
        (fun hn ↦ absurd (Finset.mem_range.mpr (Nat.lt_succ_self n)) hn)]
      simp [coeff_X_pow]
    have hboth := congrArg (fun f : R⟦X⟧ ↦ f.subst (freeCumulantSeries φ a - 1)) hleft
    rw [subst_comp_subst_apply (.of_constantCoeff_zero' (by simp)) hsubC, hXS, hsubst_X,
      subst_X hsubC, freeCumulantSeries_eq_one_add_X_mul_rSeries, add_sub_cancel_left] at hboth
    exact mul_X_injective hboth

/-- **Free Bernoulli `R`-transform quadratic equation via `R`/`S` Lagrange duality**: for any free
Bernoulli element `HasBernoulliMoments φ a α c` with invertible parameters `hα : IsUnit α` and
`hc : IsUnit c`, Voiculescu's `R`-series satisfies
`X * (rSeries φ a) ^ 2 + (1 - C c * X) * rSeries φ a = C (α * c)`. -/
theorem hasBernoulliMoments_rSeries_quadratic {A : Type*} [Semiring A] [Algebra R A]
    {φ : A →ₗ[R] R} {a : A} {α c : R} (h : HasBernoulliMoments φ a α c)
    (hα : IsUnit α) (hc : IsUnit c) :
    X * (rSeries φ a) ^ 2 + (1 - C c * X) * rSeries φ a = C (α * c) := by
  have ha : IsUnit (φ a) := by rw [h.apply_self]; exact hα.mul hc
  have hdual := (rTransform_sTransform_lagrange_duality h.apply_one ha).2
  have hS := h.C_add_X_mul_sSeries hα hc
  have hsub : HasSubst (X * rSeries φ a) := .of_constantCoeff_zero' (by simp)
  have hsubS := congrArg (fun f : R⟦X⟧ ↦ f.subst (X * rSeries φ a)) hS
  rw [subst_mul hsub, subst_add hsub, subst_C_of_hasSubst hsub, subst_X hsub, subst_mul hsub,
    subst_C_of_hasSubst hsub, subst_add hsub, subst_one, subst_X hsub] at hsubS
  have hmul := congrArg (fun f : R⟦X⟧ ↦ C c * rSeries φ a * f) hsubS
  have hc_inv : c * Ring.inverse c = 1 := Ring.mul_inverse_cancel c hc
  have hCinv : C c * C (Ring.inverse c) = (1 : R⟦X⟧) := by
    rw [← map_mul, hc_inv, map_one]
  have hsimp :
      C c * rSeries φ a *
          ((C α + X * rSeries φ a) * (sSeries φ a ha).subst (X * rSeries φ a)) =
        C c * (C α + X * rSeries φ a) := by
    calc C c * rSeries φ a * ((C α + X * rSeries φ a) * (sSeries φ a ha).subst (X * rSeries φ a))
        = C c * (C α + X * rSeries φ a) *
            (rSeries φ a * (sSeries φ a ha).subst (X * rSeries φ a)) := by ring
      _ = C c * (C α + X * rSeries φ a) := by rw [hdual, mul_one]
  rw [hsimp] at hmul
  have hrhs : C c * rSeries φ a * (C (Ring.inverse c) * (1 + X * rSeries φ a)) =
      rSeries φ a * (1 + X * rSeries φ a) := by
    calc C c * rSeries φ a * (C (Ring.inverse c) * (1 + X * rSeries φ a))
        = (C c * C (Ring.inverse c)) * (rSeries φ a * (1 + X * rSeries φ a)) := by ring
      _ = rSeries φ a * (1 + X * rSeries φ a) := by rw [hCinv, one_mul]
  rw [hrhs, mul_add (C c), ← map_mul C c α, mul_comm c α] at hmul
  linear_combination -hmul

/-- **Shifted-semicircle `S`-transform quadratic equation via `R`/`S` Lagrange duality**: for a
semicircular element `s` of variance `v` shifted by an invertible scalar `m` (`hm : IsUnit m`),
the `S`-series `S` of `s + algebraMap R A m` satisfies `C v * X * S ^ 2 + C m * S = 1`. -/
theorem isSemicircular_add_algebraMap_sSeries_quadratic {A : Type*} [Ring A] [Algebra R A]
    {φ : A →ₗ[R] R} {s : A} {v m : R} (hs : IsSemicircular φ s v) (hm : IsUnit m) :
    let ha : IsUnit (φ (s + algebraMap R A m)) := by
      simpa [map_add, hs.apply_self, Algebra.algebraMap_eq_smul_one, hs.apply_one] using hm
    C v * X * (sSeries φ (s + algebraMap R A m) ha) ^ 2 +
      C m * sSeries φ (s + algebraMap R A m) ha = 1 := by
  intro ha
  have hdual := (rTransform_sTransform_lagrange_duality hs.apply_one ha).1
  have hr : rSeries φ (s + algebraMap R A m) = C v * X + C m := by
    rw [rSeries_add_algebraMap hs.apply_one, (isSemicircular_iff_rSeries_eq hs.apply_one).mp hs]
  have hsub : HasSubst (X * sSeries φ (s + algebraMap R A m) ha) :=
    .of_constantCoeff_zero' (by simp)
  rw [hr, subst_add hsub, subst_mul hsub, subst_C_of_hasSubst hsub, subst_X hsub,
    subst_C_of_hasSubst hsub] at hdual
  linear_combination hdual

/-- **Free Poisson / Marchenko–Pastur cumulants and `R`/`S`-transforms**: for any element `a` in a
normalized `R`-algebra `(A, φ)` (`φ 1 = 1`), `IsFreePoisson φ a r c` holds if and only if all
positive-order free cumulants equal `r * c ^ n` (in particular `κ_n = r` for standard
Marchenko–Pastur jump size `c = 1`), in which case `(1 - C c * X) * rSeries φ a = C (r * c)` and,
when `r, c` are units, `C c * (C r + X) * sSeries φ a _ = 1`. -/
theorem freePoisson_marchenkoPastur_cumulants {A : Type*} [Ring A] [Algebra R A]
    {φ : A →ₗ[R] R} (hφ : φ 1 = 1) {a : A} {r c : R} :
    (IsFreePoisson φ a r c ↔
      ∀ {n : ℕ}, n ≠ 0 → freeCumulant φ (fun _ : Fin n ↦ a) univ = r * c ^ n) ∧
    (IsFreePoisson φ a r c →
      (1 - C c * X) * rSeries φ a = C (r * c)) ∧
    (∀ (hp : IsFreePoisson φ a r c) (hr : IsUnit r) (hc : IsUnit c),
      C c * (C r + X) *
        sSeries φ a (by rw [hp.apply_self]; exact hr.mul hc) = 1) := by
  refine ⟨?_, fun hp ↦ hp.one_sub_C_mul_X_mul_rSeries, fun hp hr hc ↦ ?_⟩
  · exact ⟨fun h {n} hn ↦ (isFreePoisson_iff_freeCumulant_const hφ).mp h n hn,
      fun h ↦ (isFreePoisson_iff_freeCumulant_const hφ).mpr fun n hn ↦ h hn⟩
  · have hS := hp.C_add_X_mul_sSeries hr hc
    calc C c * (C r + X) * sSeries φ a _
        = C c * ((C r + X) * sSeries φ a _) := by ring
      _ = C c * C (Ring.inverse c) := by rw [hS]
      _ = 1 := by rw [← map_mul, Ring.mul_inverse_cancel c hc, map_one]

/-- Standard Marchenko–Pastur realization on Fock space (`c = 1`): every nonempty univariate free
cumulant of `fockFreePoisson r 1 i` equals the rate parameter `r` (`κ_n = r` for all `n ≥ 1`). -/
theorem fockFreePoisson_marchenkoPastur_cumulants {ι : Type*} [DecidableEq ι]
    (i : ι) (r : R) {α : Type*} [LinearOrder α] {s : Finset α} (hs : s.Nonempty) :
    freeCumulant (fockVacuumExpectation R ι) (fun _ ↦ fockFreePoisson r 1 i) s = r := by
  simpa using (isFreePoisson_fockFreePoisson (R := R) i r 1).freeCumulant_const hs

end LagrangeDualityAndClassicalLaws

/-! ### 4. Circular Elements and Haar Unitary Polar / Star-Freeness Bridge -/

section CircularHaarPolarBridge

/-- **Characterization of `TauCeti.IsCircular` via `R`-diagonality**: an element `c` in a complex
`⋆`-algebra `(A, φ)` is standard circular if and only if it is `R`-diagonal with determining
sequences `rDiagonalDeterminingSequence φ c b n = δ_{n, 0}` for both `b : Bool`. -/
theorem isCircular_iff_isRDiagonal_and_determining
    {A : Type*} [Ring A] [Algebra ℂ A] [StarRing A] {φ : A →ₗ[ℂ] ℂ} {c : A} :
    IsCircular φ c ↔
      IsRDiagonal φ c ∧
        ∀ (b : Bool) (n : ℕ), rDiagonalDeterminingSequence φ c b n = if n = 0 then 1 else 0 := by
  refine ⟨fun hc ↦ ⟨hc.isRDiagonal, hc.rDiagonalDeterminingSequence⟩, fun ⟨hrd, hdet⟩ ↦ ?_⟩
  have hconv {m : ℕ} (w : Fin m → Fin 2) :
      (![c, star c] ∘ w) = fun i : Fin m ↦ if (w i == 1) then star c else c := by
    funext i
    generalize hw : w i = a
    fin_cases a <;> simp [Function.comp_apply, hw]
  refine ⟨hrd.apply_one, fun w ↦ ?_, fun {n} hn0 hn2 w ↦ ?_⟩
  · rw [hconv]
    rcases eq_or_ne (w 0) (w 1) with heq | hne
    · have hzero : freeCumulant φ (fun i : Fin 2 ↦ if (w i == 1) then star c else c) univ = 0 := by
        refine hrd.freeCumulant_eq_zero (by decide) (fun i ↦ w i == 1) ?_
        rintro ⟨k, b, hk, hword⟩
        have hk0 : k = 0 := by omega
        subst hk0
        have h0 := hword 0
        have h1 := hword 1
        have h0' : (w 0 == 1) = b := by simpa [rDiagonalWord_apply] using h0
        have h1' : (w 1 == 1) = !b := by simpa [rDiagonalWord_apply] using h1
        rw [heq, h1'] at h0'
        cases b <;> simp at h0'
      rw [hzero]
      generalize w 0 = a, w 1 = b at heq ⊢
      subst heq
      fin_cases a <;> simp
    · generalize ha : w 0 = a, hb : w 1 = b at hne ⊢
      fin_cases a <;> fin_cases b
      · exact (hne rfl).elim
      · have hfn : (fun i : Fin 2 ↦ if (w i == 1) then star c else c) =
            fun i : Fin (2 * (0 + 1)) ↦
              if rDiagonalWord false (2 * (0 + 1)) i then star c else c := by
          funext i; fin_cases i <;> simp [ha, hb, rDiagonalWord_apply]
        rw [hfn, ← rDiagonalDeterminingSequence_def, hdet false 0]
        simp
      · have hfn : (fun i : Fin 2 ↦ if (w i == 1) then star c else c) =
            fun i : Fin (2 * (0 + 1)) ↦
              if rDiagonalWord true (2 * (0 + 1)) i then star c else c := by
          funext i; fin_cases i <;> simp [ha, hb, rDiagonalWord_apply]
        rw [hfn, ← rDiagonalDeterminingSequence_def, hdet true 0]
        simp
      · exact (hne rfl).elim
  · rw [hconv]
    by_cases halt : ∃ k b, n = 2 * (k + 1) ∧ ∀ i, (w i == 1) = rDiagonalWord b n i
    · obtain ⟨k, b, rfl, hword⟩ := halt
      have hk0 : k ≠ 0 := by omega
      have hfn : (fun i : Fin (2 * (k + 1)) ↦ if (w i == 1) then star c else c) =
          fun i : Fin (2 * (k + 1)) ↦
            if rDiagonalWord b (2 * (k + 1)) i then star c else c := by
        funext i
        rw [hword i]
      rw [hfn, ← rDiagonalDeterminingSequence_def, hdet b k, ite_eq_right hk0]
    · exact hrd.freeCumulant_eq_zero hn0 (fun i ↦ w i == 1) halt

private lemma rDiagonalSeries_eq_one_add_X_iff
    {A : Type*} [Ring A] [Algebra ℂ A] [StarRing A] {φ : A →ₗ[ℂ] ℂ} {c : A} :
    (∀ b : Bool, rDiagonalSeries φ c b = 1 + X) ↔
      ∀ (b : Bool) (n : ℕ), rDiagonalDeterminingSequence φ c b n = if n = 0 then 1 else 0 := by
  constructor
  · intro h b n
    have hn := congrArg (coeff (n + 1)) (h b)
    rw [coeff_succ_rDiagonalSeries, map_add, coeff_one, coeff_X] at hn
    rcases eq_or_ne n 0 with rfl | hn0
    · simpa using hn
    · have h1 : n + 1 ≠ 1 := by omega
      simpa [hn0, h1] using hn
  · intro h b
    ext (_ | n)
    · simp [constantCoeff_rDiagonalSeries]
    · rw [coeff_succ_rDiagonalSeries, h b n, map_add, coeff_one, coeff_X]
      rcases eq_or_ne n 0 with rfl | hn0
      · simp
      · simp [hn0]

private lemma freeCumulantSeries_eq_mk_one_iff_isFreePoisson
    {R A : Type*} [CommRing R] [Ring A] [Algebra R A] {φ : A →ₗ[R] R} (hφ : φ 1 = 1) {z : A} :
    freeCumulantSeries φ z = PowerSeries.mk 1 ↔ IsFreePoisson φ z 1 1 := by
  rw [isFreePoisson_iff_freeCumulant_const hφ]
  constructor
  · intro h n hn
    have hc := congrArg (coeff n) h
    simpa [coeff_freeCumulantSeries] using hc
  · intro h
    ext (_ | n)
    · simp
    · simpa [coeff_freeCumulantSeries] using h (n + 1) (Nat.succ_ne_zero n)

/-- For any circular element `c`, `c * star c` has the standard Marchenko–Pastur (rate `1`, jump `1`
free Poisson) distribution. -/
theorem isFreePoisson_mul_star_of_isCircular
    {A : Type*} [Ring A] [Algebra ℂ A] [StarRing A] {φ : A →ₗ[ℂ] ℂ} {c : A}
    (hc : IsCircular φ c) : IsFreePoisson φ (c * star c) 1 1 := by
  have hser := rDiagonalSeries_eq_one_add_X_iff.mpr hc.rDiagonalDeterminingSequence
  have heq : rDiagonalSeries φ c false = rDiagonalSeries φ c true :=
    (hser false).trans (hser true).symm
  have hfc := hc.isRDiagonal.freeCumulantSeries_mul_star_of_rDiagonalSeries_eq heq
  rw [hser false, one_add_X_boxedConvolution] at hfc
  exact (freeCumulantSeries_eq_mk_one_iff_isFreePoisson hc.apply_one).mp hfc

/-- For any circular element `c`, `star c * c` has the standard Marchenko–Pastur (rate `1`, jump `1`
free Poisson) distribution. -/
theorem isFreePoisson_star_mul_of_isCircular
    {A : Type*} [Ring A] [Algebra ℂ A] [StarRing A] {φ : A →ₗ[ℂ] ℂ} {c : A}
    (hc : IsCircular φ c) : IsFreePoisson φ (star c * c) 1 1 := by
  simpa using isFreePoisson_mul_star_of_isCircular hc.star

/-- **Voiculescu's polar decomposition bridge between `TauCeti.IsCircular` and
`ProbabilityTheory.IsHaarUnitary`**: if `(B_i)` is freely independent for `φ`, `i ≠ j`, `u` is a
Haar unitary with `u, star u ∈ B i`, and `x ∈ B j` is self-adjoint, then `u * x` (respectively
`x * u`) is standard circular if and only if `x ^ 2` is standard Marchenko–Pastur
(`IsFreePoisson φ (x ^ 2) 1 1`). -/
theorem circular_haarUnitary_polar_bridge
    {A ι : Type*} [Ring A] [Algebra ℂ A] [StarRing A] {φ : A →ₗ[ℂ] ℂ}
    {B : ι → Subalgebra ℂ A} (hfree : IsFreelyIndependent φ B) {i j : ι} (hij : i ≠ j)
    {u x : A} (hu : IsHaarUnitary φ u) (huB : u ∈ B i) (hsuB : star u ∈ B i)
    (hxB : x ∈ B j) (hx : IsSelfAdjoint x) :
    (IsCircular φ (u * x) ↔ IsFreePoisson φ (x ^ 2) 1 1) ∧
      (IsCircular φ (x * u) ↔ IsFreePoisson φ (x ^ 2) 1 1) := by
  have hsxB : star x ∈ B j := hx.star_eq.symm ▸ hxB
  have hux_rd : IsRDiagonal φ (u * x) :=
    hfree.isRDiagonal_mul_right hij hu.isRDiagonal huB hsuB hxB hsxB
  have hxu_rd : IsRDiagonal φ (x * u) :=
    hfree.isRDiagonal_mul_left hij hu.isRDiagonal huB hsuB hxB hsxB
  let mob : ℂ⟦X⟧ := PowerSeries.mk fun n ↦ (-1) ^ (n - 1) * (catalan (n - 1) : ℂ)
  have hmob_inv : mob.boxedConvolution (PowerSeries.mk 1) = 1 + X := by
    rw [boxedConvolution_comm, boxedConvolution_mk_one_mobius]
  have hux_iff : IsCircular φ (u * x) ↔ IsFreePoisson φ (x ^ 2) 1 1 := by
    rw [isCircular_iff_isRDiagonal_and_determining, ← rDiagonalSeries_eq_one_add_X_iff,
      and_iff_right hux_rd, ← freeCumulantSeries_eq_mk_one_iff_isFreePoisson hu.apply_one]
    constructor
    · intro hser
      have hm := hfree.rDiagonalSeries_mul_of_isSelfAdjoint hij hu huB hsuB hxB hx false
      rw [hser false] at hm
      calc freeCumulantSeries φ (x ^ 2)
          = (freeCumulantSeries φ (x ^ 2)).boxedConvolution (1 + X) :=
            (boxedConvolution_one_add_X _).symm
        _ = (freeCumulantSeries φ (x ^ 2)).boxedConvolution
              (mob.boxedConvolution (PowerSeries.mk 1)) := by rw [hmob_inv]
        _ = ((freeCumulantSeries φ (x ^ 2)).boxedConvolution mob).boxedConvolution
              (PowerSeries.mk 1) := (boxedConvolution_assoc _ _ _).symm
        _ = (1 + X : ℂ⟦X⟧).boxedConvolution (PowerSeries.mk 1) := by rw [← hm]
        _ = PowerSeries.mk 1 := one_add_X_boxedConvolution _
    · intro hfc b
      rw [hfree.rDiagonalSeries_mul_of_isSelfAdjoint hij hu huB hsuB hxB hx b, hfc,
        boxedConvolution_mk_one_mobius]
  have hxu_iff : IsCircular φ (x * u) ↔ IsFreePoisson φ (x ^ 2) 1 1 := by
    rw [isCircular_iff_isRDiagonal_and_determining, ← rDiagonalSeries_eq_one_add_X_iff,
      and_iff_right hxu_rd, ← freeCumulantSeries_eq_mk_one_iff_isFreePoisson hu.apply_one]
    constructor
    · intro hser
      have hm := hfree.rDiagonalSeries_mul_left_of_isSelfAdjoint hij hu huB hsuB hxB hx false
      rw [hser false] at hm
      calc freeCumulantSeries φ (x ^ 2)
          = (freeCumulantSeries φ (x ^ 2)).boxedConvolution (1 + X) :=
            (boxedConvolution_one_add_X _).symm
        _ = (freeCumulantSeries φ (x ^ 2)).boxedConvolution
              (mob.boxedConvolution (PowerSeries.mk 1)) := by rw [hmob_inv]
        _ = ((freeCumulantSeries φ (x ^ 2)).boxedConvolution mob).boxedConvolution
              (PowerSeries.mk 1) := (boxedConvolution_assoc _ _ _).symm
        _ = (1 + X : ℂ⟦X⟧).boxedConvolution (PowerSeries.mk 1) := by rw [← hm]
        _ = PowerSeries.mk 1 := one_add_X_boxedConvolution _
    · intro hfc b
      rw [hfree.rDiagonalSeries_mul_left_of_isSelfAdjoint hij hu huB hsuB hxB hx b, hfc,
        boxedConvolution_mk_one_mobius]
  exact ⟨hux_iff, hxu_iff⟩

/-- If `u` is a Haar unitary and `x` is a freely independent self-adjoint variance-`1` semicircular
element, then both polar products `u * x` and `x * u` are standard circular. -/
theorem isCircular_mul_of_haarUnitary_of_isSemicircular
    {A ι : Type*} [Ring A] [Algebra ℂ A] [StarRing A] {φ : A →ₗ[ℂ] ℂ}
    {B : ι → Subalgebra ℂ A} (hfree : IsFreelyIndependent φ B) {i j : ι} (hij : i ≠ j)
    {u x : A} (hu : IsHaarUnitary φ u) (huB : u ∈ B i) (hsuB : star u ∈ B i)
    (hxB : x ∈ B j) (hx : IsSelfAdjoint x) (hs : IsSemicircular φ x 1) :
    IsCircular φ (u * x) ∧ IsCircular φ (x * u) := by
  have hbr := circular_haarUnitary_polar_bridge hfree hij hu huB hsuB hxB hx
  exact ⟨hbr.1.mpr hs.isFreePoisson_sq, hbr.2.mpr hs.isFreePoisson_sq⟩

/-- **Element-level star-freeness polar bridge**: if `(a_i)` is `⋆`-freely independent in a
`ℂ`-star-algebra `(A, φ)`, `i ≠ j`, `a i` is a Haar unitary, and `a j` is self-adjoint and
variance-`1` semicircular, then `a i * a j` and `a j * a i` are circular and share the canonical
circular `⋆`-distribution with any `TauCeti.IsCircular` element `d`. -/
theorem isCircular_mul_of_isStarFreelyIndependentElements
    {A B ι : Type*} [Ring A] [Algebra ℂ A] [StarRing A] [StarModule ℂ A]
    [Ring B] [Algebra ℂ B] [StarRing B] [StarModule ℂ B]
    {φ : A →ₗ[ℂ] ℂ} {ψ : B →ₗ[ℂ] ℂ} {a : ι → A}
    (hfree : IsStarFreelyIndependentElements φ a) {i j : ι} (hij : i ≠ j)
    (hu : IsHaarUnitary φ (a i)) (hx : IsSelfAdjoint (a j)) (hs : IsSemicircular φ (a j) 1)
    {d : B} (hd : IsCircular ψ d) :
    IsCircular φ (a i * a j) ∧ IsCircular φ (a j * a i) ∧
      starDistribution φ (fun _ : Unit ↦ a i * a j) = starDistribution ψ (fun _ : Unit ↦ d) := by
  have huB : a i ∈ (StarAlgebra.adjoin ℂ {a i}).toSubalgebra :=
    StarAlgebra.self_mem_adjoin_singleton ℂ (a i)
  have hsuB : star (a i) ∈ (StarAlgebra.adjoin ℂ {a i}).toSubalgebra :=
    show star (a i) ∈ StarAlgebra.adjoin ℂ {a i} from
      star_mem (StarAlgebra.self_mem_adjoin_singleton ℂ (a i))
  have hxB : a j ∈ (StarAlgebra.adjoin ℂ {a j}).toSubalgebra :=
    StarAlgebra.self_mem_adjoin_singleton ℂ (a j)
  obtain ⟨h1, h2⟩ := isCircular_mul_of_haarUnitary_of_isSemicircular
    (isStarFreelyIndependentElements_iff.mp hfree) hij hu huB hsuB hxB hx hs
  exact ⟨h1, h2, h1.starDistribution_eq hd⟩

/-- Concrete non-vacuity witness on two-mode Fock space over `ℚ` realizing freely independent
standard semicircular (`κ_n = δ_{n,2}`) and standard Marchenko–Pastur (`κ_n = 1`) operators. -/
theorem exists_fock_semicircle_and_poisson_witness :
    ∃ (A : Type) (_ : Ring A) (_ : Algebra ℚ A) (φ : A →ₗ[ℚ] ℚ) (s p : A),
      IsFreelyIndependentElements φ ![s, p] ∧
      IsSemicircular φ s 1 ∧
      IsFreePoisson φ p 1 1 ∧
      (∀ n : ℕ, n ≠ 0 → freeCumulant φ (fun _ : Fin n ↦ s) univ = if n = 2 then 1 else 0) ∧
      (∀ n : ℕ, n ≠ 0 → freeCumulant φ (fun _ : Fin n ↦ p) univ = 1) := by
  refine ⟨Module.End ℚ (FreeAlgebra ℚ (Fin 2)), inferInstance, inferInstance,
    fockVacuumExpectation ℚ (Fin 2),
    fockCoordCreation ℚ 0 + fockCoordAnnihilation ℚ 0,
    fockFreePoisson 1 1 (1 : Fin 2), ?_, ?_, ?_, ?_, ?_⟩
  · rw [isFreelyIndependentElements_iff]
    refine ((isFreelyIndependent_fockToeplitzSubalgebra (R := ℚ) (ι := Fin 2)).comp
      (e := ![0, 1]) (fun a b hab ↦ by fin_cases a <;> fin_cases b <;> simp_all)).mono ?_
    intro k
    fin_cases k
    · refine Algebra.adjoin_le <| Set.singleton_subset_iff.2 ?_
      change ![fockCoordCreation ℚ 0 + fockCoordAnnihilation ℚ 0,
          fockFreePoisson 1 1 1] 0 ∈ fockToeplitzSubalgebra ℚ (![0, 1] 0)
      rw [Matrix.cons_val_zero, Matrix.cons_val_zero, fockToeplitzSubalgebra_def]
      exact add_mem (Algebra.subset_adjoin (by simp)) (Algebra.subset_adjoin (by simp))
    · refine Algebra.adjoin_le <| Set.singleton_subset_iff.2 ?_
      change ![fockCoordCreation ℚ 0 + fockCoordAnnihilation ℚ 0,
          fockFreePoisson 1 1 1] 1 ∈ fockToeplitzSubalgebra ℚ (![0, 1] 1)
      rw [Matrix.cons_val_one, Matrix.cons_val_fin_one, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, fockFreePoisson_def, fockToeplitzSubalgebra_def]
      exact Subalgebra.smul_mem _
        (mul_mem (add_mem (Algebra.subset_adjoin (by simp)) (one_mem _))
          (add_mem (Algebra.subset_adjoin (by simp)) (Subalgebra.smul_mem _ (one_mem _) 1))) 1
  · rw [← fockCoordField_def]
    exact isSemicircular_fockCoordField (R := ℚ) (0 : Fin 2)
  · exact isFreePoisson_fockFreePoisson (R := ℚ) (1 : Fin 2) 1 1
  · intro n hn
    exact semicircle_freeCumulant_eq_ite_two
      (by rw [← fockCoordField_def]; exact isSemicircular_fockCoordField (R := ℚ) (0 : Fin 2)) hn
  · intro n hn
    have hne : (univ : Finset (Fin n)).Nonempty := ⟨⟨0, Nat.pos_of_ne_zero hn⟩, mem_univ _⟩
    exact fockFreePoisson_marchenkoPastur_cumulants (1 : Fin 2) 1 hne

end CircularHaarPolarBridge

end Probability.FreeProbability.CumulantInterop
