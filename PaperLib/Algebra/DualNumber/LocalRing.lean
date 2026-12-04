module

public import PaperLib.Algebra.Polynomial.SelfReciprocal
public import Mathlib.Algebra.DualNumber
public import Mathlib.Data.ZMod.Defs
public import Mathlib.RingTheory.LocalRing.Defs
public import Mathlib.RingTheory.PrincipalIdealDomain
public import Mathlib.SetTheory.Cardinal.Finite

import Mathlib.Algebra.Field.ZMod
import Mathlib.FieldTheory.Finite.Basic

/-!
# Local Chain-Ring Structure and Polynomial Projections over Dual Numbers

This module establishes the local principal ideal chain-ring structure of `DualNumber F` (`F[ε]`,
with `ε ^ 2 = 0`) over a field `F`, together with canonical scalar and infinitesimal polynomial
projections on `(DualNumber R)[X]`:

1. **Cardinality, units, and local chain-ring structure of `DualNumber F`**:
   `DualNumber.natCard_eq_sq`, `DualNumber.isUnit_one_add_eps`,
   `DualNumber.isUnit_iff_fst_ne_zero`, `DualNumber.isLocalRing`, the three-element ideal chain
   `⊥ ⊂ Ideal.span {ε} ⊂ ⊤` (`DualNumber.ideal_eq_bot_or_span_eps_or_top`),
   `DualNumber.isPrincipalIdealRing`, characteristic inheritance `DualNumber.charP`, and
   finite-field length coprimality `DualNumber.isUnit_natCast_iff_coprime_card`.
2. **Scalar and infinitesimal polynomial maps over `DualNumber R`**:
   `DualNumber.fstPolyHom : (DualNumber R)[X] →+* R[X]`,
   `DualNumber.inlPolyHom : R[X] →+* (DualNumber R)[X]`,
   `DualNumber.epsPolyMap : R[X] →ₗ[R] (DualNumber R)[X]`, and
   `DualNumber.sndPolyMap : (DualNumber R)[X] →ₗ[R] R[X]`, with the unique decomposition
   `f = inlPolyHom (fstPolyHom f) + C ε * inlPolyHom (sndPolyMap f)` and degree/monicity/reverse
   preservation lemmas.
3. **Concrete non-vacuity witnesses** over `ZMod 3`.

## Main declarations

* `DualNumber.natCard_eq_sq`, `DualNumber.isUnit_one_add_eps`,
  `DualNumber.isUnit_iff_fst_ne_zero`
* `DualNumber.isLocalRing`, `DualNumber.ideal_eq_bot_or_span_eps_or_top`,
  `DualNumber.isPrincipalIdealRing`, `DualNumber.charP`,
  `DualNumber.isUnit_natCast_iff_coprime_card`
* `DualNumber.fstPolyHom`, `DualNumber.inlPolyHom`, `DualNumber.epsPolyMap`,
  `DualNumber.sndPolyMap`, `DualNumber.eq_inlPolyHom_add_eps_mul`,
  `DualNumber.inlPolyHom_add_eps_mul_inj`
* `DualNumber.monic_inlPolyHom_add_eps_mul`, `DualNumber.natDegree_inlPolyHom_add_eps_mul`
-/

public section

open Polynomial TrivSqZeroExt

namespace DualNumber

section RingStructure

/-- For any type `R`, `Nat.card (DualNumber R) = Nat.card R ^ 2`. -/
theorem natCard_eq_sq (R : Type*) : Nat.card (DualNumber R) = Nat.card R ^ 2 := by
  have e : DualNumber R ≃ R × R :=
    ⟨fun x ↦ (x.fst, x.snd), fun p ↦ ⟨p.1, p.2⟩, fun ⟨_, _⟩ ↦ rfl, fun ⟨_, _⟩ ↦ rfl⟩
  rw [Nat.card_congr e, Nat.card_prod, sq]

/-- Over any ring `R`, `1 + ε` is a unit in `DualNumber R` with inverse `1 - ε`. -/
theorem isUnit_one_add_eps {R : Type*} [Ring R] : IsUnit (1 + (eps : DualNumber R)) := by
  refine ⟨⟨1 + eps, 1 - eps, ?_, ?_⟩, rfl⟩
  · ext <;> simp
  · ext <;> simp

variable {F : Type*} [Field F]

/-- Over a field `F`, every element of `DualNumber F` with nonzero `fst` coordinate is a unit,
with explicit inverse `inl a⁻¹ - inr (a⁻¹ * b * a⁻¹)`. -/
theorem isUnit_iff_fst_ne_zero {x : DualNumber F} : IsUnit x ↔ x.fst ≠ 0 := by
  constructor
  · rintro ⟨u, rfl⟩ h0
    have h1 := congrArg TrivSqZeroExt.fst u.mul_inv
    rw [TrivSqZeroExt.fst_mul, h0, zero_mul, TrivSqZeroExt.fst_one] at h1
    exact zero_ne_one h1
  · intro hx
    refine ⟨⟨x, inl x.fst⁻¹ - inr (x.fst⁻¹ * x.snd * x.fst⁻¹), ?_, ?_⟩, rfl⟩
    · ext <;> simp [hx, mul_assoc]
    · ext <;> simp [hx, mul_assoc]

/-- Over a field `F`, `DualNumber F` is a local ring whose unique maximal ideal is
`Ideal.span {ε}`. -/
theorem isLocalRing : IsLocalRing (DualNumber F) := by
  refine IsLocalRing.of_nonunits_add fun {a b} ha hb ↦ ?_
  change ¬IsUnit a at ha
  change ¬IsUnit b at hb
  change ¬IsUnit (a + b)
  rw [isUnit_iff_fst_ne_zero, not_not] at ha hb ⊢
  simp [ha, hb]

/-- Over a field `F`, the only ideals of `DualNumber F` are `⊥`, `Ideal.span {ε}`, and `⊤`;
in particular, the ideals of `DualNumber F` form a chain of length `2`. -/
theorem ideal_eq_bot_or_span_eps_or_top (I : Ideal (DualNumber F)) :
    I = ⊥ ∨ I = Ideal.span ({(eps : DualNumber F)} : Set (DualNumber F)) ∨ I = ⊤ := by
  by_cases hunit : ∃ x ∈ I, x.fst ≠ 0
  · obtain ⟨x, hxI, hxf⟩ := hunit
    right; right
    exact Ideal.eq_top_of_isUnit_mem I hxI (isUnit_iff_fst_ne_zero.mpr hxf)
  · push Not at hunit
    by_cases hsnd : ∃ x ∈ I, x.snd ≠ 0
    · obtain ⟨x, hxI, hxs⟩ := hsnd
      right; left
      apply le_antisymm
      · intro y hy
        rw [Ideal.mem_span_singleton]
        refine ⟨inl y.snd, ?_⟩
        ext <;> simp [hunit y hy]
      · rw [Ideal.span_le, Set.singleton_subset_iff]
        have hx_eq : x = inl x.snd * eps := by
          ext <;> simp [hunit x hxI]
        have heps : eps = inl x.snd⁻¹ * x := by
          calc
            eps = inl (x.snd⁻¹ * x.snd) * eps := by rw [inv_mul_cancel₀ hxs, inl_one, one_mul]
            _ = inl x.snd⁻¹ * (inl x.snd * eps) := by rw [inl_mul, mul_assoc]
            _ = inl x.snd⁻¹ * x := by rw [← hx_eq]
        rw [heps]
        exact I.mul_mem_left (inl x.snd⁻¹) hxI
    · push Not at hsnd
      left
      rw [eq_bot_iff]
      intro x hx
      rw [Ideal.mem_bot]
      ext
      · exact hunit x hx
      · exact hsnd x hx

/-- Over a field `F`, `DualNumber F` is a principal ideal ring. -/
theorem isPrincipalIdealRing : IsPrincipalIdealRing (DualNumber F) :=
  ⟨fun I ↦ by
    rcases ideal_eq_bot_or_span_eps_or_top I with rfl | rfl | rfl
    · exact ⟨⟨0, by simp⟩⟩
    · exact ⟨⟨eps, by simp⟩⟩
    · exact ⟨⟨1, by simp⟩⟩⟩

/-- If `F` has characteristic `p`, then `DualNumber F` also has characteristic `p`. -/
theorem charP {p : ℕ} [CharP F p] : CharP (DualNumber F) p := by
  rw [charP_iff]
  intro n
  have hinj : Function.Injective (inl : F → DualNumber F) := inl_injective
  have hcast : ((n : DualNumber F)) = inl (n : F) := by
    induction n with
    | zero => simp
    | succ n ih => rw [Nat.cast_succ, Nat.cast_succ, ih, inl_add, inl_one]
  rw [hcast, ← inl_zero (R := F) (M := F), hinj.eq_iff, CharP.cast_eq_zero_iff F p]

/-- Over a finite field `F`, `(n : F)` is a unit if and only if `n` is coprime to
`Fintype.card F`. -/
theorem isUnit_natCast_iff_coprime_card [Fintype F] (n : ℕ) :
    IsUnit (n : F) ↔ Nat.Coprime n (Fintype.card F) := by
  obtain ⟨p, hchar, k, hp, hcard⟩ := FiniteField.card' (K := F)
  rw [hcard, Nat.coprime_pow_right_iff k.pos, Nat.coprime_comm, hp.coprime_iff_not_dvd,
    ← CharP.cast_eq_zero_iff F p, isUnit_iff_ne_zero]

end RingStructure

section PolyMaps

variable {R : Type*} [CommRing R]

/-- The scalar projection `(DualNumber R)[X] →+* R[X]` applying `TrivSqZeroExt.fstHom`
coefficientwise. -/
noncomputable def fstPolyHom : (DualNumber R)[X] →+* R[X] :=
  Polynomial.mapRingHom (TrivSqZeroExt.fstHom R R R)

/-- Defining equation for `DualNumber.fstPolyHom`. -/
theorem fstPolyHom_def :
    (fstPolyHom : (DualNumber R)[X] →+* R[X]) =
      Polynomial.mapRingHom (TrivSqZeroExt.fstHom R R R) := by
  rfl

/-- Application formula for `DualNumber.fstPolyHom`. -/
theorem fstPolyHom_apply (p : (DualNumber R)[X]) :
    fstPolyHom p = p.map (TrivSqZeroExt.fstHom R R R) := by
  rfl

/-- The scalar embedding `R[X] →+* (DualNumber R)[X]` applying `TrivSqZeroExt.inlHom`
coefficientwise. -/
noncomputable def inlPolyHom : R[X] →+* (DualNumber R)[X] :=
  Polynomial.mapRingHom (TrivSqZeroExt.inlHom R R)

/-- Defining equation for `DualNumber.inlPolyHom`. -/
theorem inlPolyHom_def :
    (inlPolyHom : R[X] →+* (DualNumber R)[X]) =
      Polynomial.mapRingHom (TrivSqZeroExt.inlHom R R) := by
  rfl

/-- Application formula for `DualNumber.inlPolyHom`. -/
theorem inlPolyHom_apply (p : R[X]) :
    inlPolyHom p = p.map (TrivSqZeroExt.inlHom R R) := by
  rfl

/-- The infinitesimal embedding `R[X] →ₗ[R] (DualNumber R)[X]` sending `q` to
`C ε * inlPolyHom q`. -/
noncomputable def epsPolyMap : R[X] →ₗ[R] (DualNumber R)[X] where
  toFun q := C (eps : DualNumber R) * inlPolyHom q
  map_add' p q := by simp [mul_add]
  map_smul' r q := by
    rw [Algebra.smul_def, Algebra.smul_def, RingHom.id_apply, Polynomial.algebraMap_eq]
    have h1 : inlPolyHom (C r * q) = C (algebraMap R (DualNumber R) r) * inlPolyHom q := by
      simp [inlPolyHom_apply, map_mul, algebraMap_eq_inl]
    rw [h1, mul_left_comm]
    rfl

@[simp, grind =]
theorem epsPolyMap_apply (q : R[X]) :
    epsPolyMap q = C (eps : DualNumber R) * inlPolyHom q := by
  rfl

private lemma coeff_sum_monomial_snd (p : (DualNumber R)[X]) (k : ℕ) :
    (p.sum fun n c ↦ Polynomial.monomial n c.snd).coeff k = (p.coeff k).snd := by
  rw [Polynomial.sum_def, ← lcoeff_apply, map_sum]
  simp only [lcoeff_apply, coeff_monomial, Finsupp.single_apply, Finset.sum_ite_eq']
  split_ifs with hk
  · rfl
  · rw [notMem_support_iff.mp hk, snd_zero]

/-- The infinitesimal part extraction `(DualNumber R)[X] →ₗ[R] R[X]` taking coefficientwise
`snd`. -/
noncomputable def sndPolyMap : (DualNumber R)[X] →ₗ[R] R[X] where
  toFun p := p.sum fun n c ↦ Polynomial.monomial n c.snd
  map_add' p q := by
    ext k
    rw [coeff_add, coeff_sum_monomial_snd, coeff_sum_monomial_snd, coeff_sum_monomial_snd,
      coeff_add, snd_add]
  map_smul' r p := by
    ext k
    rw [RingHom.id_apply, AddMonoidAlgebra.coeff_smul_apply, coeff_sum_monomial_snd,
      coeff_sum_monomial_snd, AddMonoidAlgebra.coeff_smul_apply]
    simp [Algebra.smul_def, TrivSqZeroExt.algebraMap_eq_inl]

/-- Defining equation for `DualNumber.sndPolyMap`. -/
theorem sndPolyMap_def (p : (DualNumber R)[X]) :
    sndPolyMap p = p.sum fun n c ↦ Polynomial.monomial n c.snd := by
  rfl

@[simp, grind =]
theorem coeff_sndPolyMap (p : (DualNumber R)[X]) (k : ℕ) :
    (sndPolyMap p).coeff k = (p.coeff k).snd :=
  coeff_sum_monomial_snd p k

@[simp, grind =]
theorem coeff_inlPolyHom (p : R[X]) (k : ℕ) :
    (inlPolyHom p).coeff k = TrivSqZeroExt.inl (p.coeff k) := by
  simp [inlPolyHom_apply]

@[simp, grind =]
theorem coeff_fstPolyHom (p : (DualNumber R)[X]) (k : ℕ) :
    (fstPolyHom p).coeff k = (p.coeff k).fst := by
  simp [fstPolyHom_apply]

@[simp, grind =]
theorem fstPolyHom_C (z : DualNumber R) :
    fstPolyHom (C z) = C z.fst := by
  ext k
  rcases k with _ | k <;> simp

/-- `fstPolyHom` sends `C ε` to `0`. -/
theorem fstPolyHom_eps :
    fstPolyHom (C (eps : DualNumber R)) = 0 := by
  simp

/-- Coordinate decomposition of any polynomial `f : (DualNumber R)[X]`:
`f = inlPolyHom (fstPolyHom f) + C ε * inlPolyHom (sndPolyMap f)`. -/
theorem eq_inlPolyHom_add_eps_mul (f : (DualNumber R)[X]) :
    f = inlPolyHom (fstPolyHom f) + C (eps : DualNumber R) * inlPolyHom (sndPolyMap f) := by
  ext k <;> simp

/-- Uniqueness of the decomposition `inlPolyHom f₀ + C ε * inlPolyHom f₁`. -/
theorem inlPolyHom_add_eps_mul_inj {f₀ f₁ g₀ g₁ : R[X]}
    (h : inlPolyHom f₀ + C (eps : DualNumber R) * inlPolyHom f₁ =
      inlPolyHom g₀ + C (eps : DualNumber R) * inlPolyHom g₁) :
    f₀ = g₀ ∧ f₁ = g₁ := by
  constructor <;> ext k <;> have hk := congrArg (fun p : (DualNumber R)[X] ↦ p.coeff k) h
  · simpa using congrArg TrivSqZeroExt.fst hk
  · simpa using congrArg TrivSqZeroExt.snd hk

@[simp]
theorem fstPolyHom_inlPolyHom (p : R[X]) : fstPolyHom (inlPolyHom p) = p := by
  ext k; simp

@[simp]
theorem sndPolyMap_inlPolyHom (p : R[X]) : sndPolyMap (inlPolyHom p) = 0 := by
  ext k; simp

@[simp]
theorem fstPolyHom_eps_mul (p : (DualNumber R)[X]) :
    fstPolyHom (C (eps : DualNumber R) * p) = 0 := by
  ext k; simp

@[simp]
theorem sndPolyMap_eps_mul_inlPolyHom (p : R[X]) :
    sndPolyMap (C (eps : DualNumber R) * inlPolyHom p) = p := by
  ext k; simp

@[simp]
theorem fstPolyHom_X_pow_sub_one (n : ℕ) :
    fstPolyHom ((X ^ n - 1 : (DualNumber R)[X])) = (X ^ n - 1 : R[X]) := by
  simp [fstPolyHom_apply]

@[simp]
theorem inlPolyHom_X_pow_sub_one (n : ℕ) :
    inlPolyHom ((X ^ n - 1 : R[X])) = (X ^ n - 1 : (DualNumber R)[X]) := by
  simp [inlPolyHom_apply]

/-- `sndPolyMap` interacts with scalar polynomials via `sndPolyMap (inlPolyHom p * f) =
p * sndPolyMap f`. -/
theorem sndPolyMap_inlPolyHom_mul (p : R[X]) (f : (DualNumber R)[X]) :
    sndPolyMap (inlPolyHom p * f) = p * sndPolyMap f := by
  conv_lhs => rw [eq_inlPolyHom_add_eps_mul f, mul_add, ← map_mul]
  rw [map_add, sndPolyMap_inlPolyHom, zero_add]
  ext k
  rw [coeff_sndPolyMap, ← mul_assoc, mul_comm (inlPolyHom p) (C (eps : DualNumber R)), mul_assoc,
    ← map_mul, coeff_C_mul, coeff_inlPolyHom, snd_mul, fst_eps, snd_eps, fst_inl, snd_inl,
    zero_mul, one_mul, zero_add]

/-- `inlPolyHom` is injective. -/
theorem inlPolyHom_injective : Function.Injective (inlPolyHom : R[X] →+* (DualNumber R)[X]) :=
  fun f g h ↦ (inlPolyHom_add_eps_mul_inj (f₀ := f) (f₁ := 0) (g₀ := g) (g₁ := 0)
    (by simpa using h)).1

/-- `inlPolyHom p` is monic whenever `p` is monic. -/
theorem inlPolyHom_monic {p : R[X]} (hp : p.Monic) : (inlPolyHom p).Monic :=
  hp.map (TrivSqZeroExt.inlHom R R)

/-- `inlPolyHom` preserves `Polynomial.natDegree`. -/
@[simp]
theorem natDegree_inlPolyHom (p : R[X]) : (inlPolyHom p).natDegree = p.natDegree := by
  rw [inlPolyHom_apply, Polynomial.natDegree_map_eq_of_injective inl_injective]

/-- `inlPolyHom` preserves `Polynomial.degree`. -/
@[simp]
theorem degree_inlPolyHom (p : R[X]) : (inlPolyHom p).degree = p.degree := by
  rw [inlPolyHom_apply, Polynomial.degree_map_eq_of_injective inl_injective]

/-- `inlPolyHom` commutes with `Polynomial.reverse`. -/
@[simp]
theorem reverse_inlPolyHom (p : R[X]) : (inlPolyHom p).reverse = inlPolyHom p.reverse := by
  refine AddMonoidAlgebra.ext (Finsupp.ext fun k ↦ ?_)
  rw [coeff_reverse, natDegree_inlPolyHom, coeff_inlPolyHom, coeff_inlPolyHom, coeff_reverse]

/-- `inlPolyHom p` is self-reciprocal if and only if `p` is self-reciprocal. -/
theorem isSelfReciprocal_inlPolyHom_iff {p : R[X]} :
    (inlPolyHom p).IsSelfReciprocal ↔ p.IsSelfReciprocal := by
  rw [Polynomial.isSelfReciprocal_iff, Polynomial.isSelfReciprocal_iff, reverse_inlPolyHom,
    inlPolyHom_injective.eq_iff]

/-- If `g` is monic and `a.degree < g.degree`, then `inlPolyHom g + C ε * inlPolyHom a` is monic.
-/
theorem monic_inlPolyHom_add_eps_mul {g a : R[X]} (hg : g.Monic) (hag : a.degree < g.degree) :
    (inlPolyHom g + C (eps : DualNumber R) * inlPolyHom a).Monic := by
  have heps_deg : (C (eps : DualNumber R) * inlPolyHom a).degree < (inlPolyHom g).degree := by
    calc
      (C (eps : DualNumber R) * inlPolyHom a).degree
          ≤ (C (eps : DualNumber R)).degree + (inlPolyHom a).degree := degree_mul_le _ _
      _ ≤ 0 + a.degree := add_le_add degree_C_le (le_of_eq (degree_inlPolyHom a))
      _ = a.degree := zero_add _
      _ < g.degree := hag
      _ = (inlPolyHom g).degree := (degree_inlPolyHom g).symm
  exact (inlPolyHom_monic hg).add_of_left heps_deg

/-- If `a.degree < g.degree`, then
`(inlPolyHom g + C ε * inlPolyHom a).natDegree = g.natDegree`. -/
theorem natDegree_inlPolyHom_add_eps_mul {g a : R[X]} (hag : a.degree < g.degree) :
    (inlPolyHom g + C (eps : DualNumber R) * inlPolyHom a).natDegree = g.natDegree := by
  have heps_deg : (C (eps : DualNumber R) * inlPolyHom a).degree < (inlPolyHom g).degree := by
    calc
      (C (eps : DualNumber R) * inlPolyHom a).degree
          ≤ (C (eps : DualNumber R)).degree + (inlPolyHom a).degree := degree_mul_le _ _
      _ ≤ 0 + a.degree := add_le_add degree_C_le (le_of_eq (degree_inlPolyHom a))
      _ = a.degree := zero_add _
      _ < g.degree := hag
      _ = (inlPolyHom g).degree := (degree_inlPolyHom g).symm
  rw [Polynomial.natDegree_add_eq_left_of_degree_lt heps_deg, natDegree_inlPolyHom]

end PolyMaps

section Witness

local instance instFactPrimeThreeLocalRing : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩

/-- Concrete witness over `ZMod 3`: `DualNumber (ZMod 3)` is a local principal ideal ring of
cardinality `9` and characteristic `3`, in which `2` is invertible and `3` is not. -/
theorem zmod_three_localRing_witness :
    Nat.card (DualNumber (ZMod 3)) = 9 ∧
      IsLocalRing (DualNumber (ZMod 3)) ∧
      IsPrincipalIdealRing (DualNumber (ZMod 3)) ∧
      IsUnit ((2 : ℕ) : ZMod 3) ∧
      ¬IsUnit ((3 : ℕ) : ZMod 3) := by
  refine ⟨?_, isLocalRing, isPrincipalIdealRing, ?_, ?_⟩
  · rw [natCard_eq_sq, Nat.card_zmod]
    norm_num
  · rw [isUnit_natCast_iff_coprime_card, ZMod.card 3]
    decide
  · rw [isUnit_natCast_iff_coprime_card, ZMod.card 3]
    decide

end Witness

end DualNumber
