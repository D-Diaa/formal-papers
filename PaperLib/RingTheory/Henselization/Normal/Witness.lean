module

public import PaperLib.RingTheory.Henselization.Normal.Basic
public import TauCeti.RingTheory.LocalRing.Unibranch

import PaperLib.RingTheory.Henselization.Normal.Unibranch
import Mathlib.RingTheory.DiscreteValuationRing.TFAE
import Mathlib.RingTheory.Int.Basic

/-!
# Discrete Valuation Ring Witness and Nodal Cubic Counterexample for Local Henselizations

This module supplies concrete positive and negative witnesses for the normality and unibranch
theory of local henselizations:

1. **Positive discrete valuation ring witness**: Localizing `ℤ` at `(5)` gives an explicit discrete
   valuation ring `ℤ_(5)` and uniformizer `5` whose local henselization remains an integrally
   closed domain and discrete valuation ring in which `5` stays irreducible
   (`TauCeti.Henselization.exists_isDiscreteValuationRing_and_irreducible_henselization`).
2. **Nodal cubic local domain counterexample**: Localizing the nodal subring
   `nodalSubring = {f ∈ ℚ[X] | f(1) = f(-1)}` at the maximal ideal `nodalMaximalIdeal` (kernel of
   evaluation at `1`) produces a `1`-dimensional local integral domain that is not a field and not
   unibranch (`TauCeti.Henselization.not_isUnibranch_localization_nodalMaximalIdeal`), whose local
   henselization is not an integral domain
   (`TauCeti.Henselization.not_isDomain_henselization_localization_nodalMaximalIdeal`,
   `TauCeti.Henselization.exists_isLocalRing_isDomain_and_not_isDomain_henselization`).

## Main declarations

- `TauCeti.Henselization.exists_isDiscreteValuationRing_and_irreducible_henselization`: positive
  `ℤ_(5)` discrete valuation ring and uniformizer preservation witness.
- `TauCeti.Henselization.nodalSubring`, `TauCeti.Henselization.nodalSubring_def`,
  `TauCeti.Henselization.mem_nodalSubring_iff`: the rational nodal cubic coordinate ring
  `{f ∈ ℚ[X] | f(1) = f(-1)}`.
- `TauCeti.Henselization.nodalEvalHom`, `TauCeti.Henselization.nodalEvalHom_def`,
  `TauCeti.Henselization.nodalEvalHom_apply`, `TauCeti.Henselization.nodalEvalHom_surjective`:
  surjective evaluation at `1` on `nodalSubring`.
- `TauCeti.Henselization.nodalMaximalIdeal`, `TauCeti.Henselization.nodalMaximalIdeal_def`,
  `TauCeti.Henselization.mem_nodalMaximalIdeal_iff`,
  `TauCeti.Henselization.nodalMaximalIdeal_isMaximal`: the maximal ideal of the node.
- `TauCeti.Henselization.not_isField_localization_nodalMaximalIdeal`,
  `TauCeti.Henselization.not_isUnibranch_localization_nodalMaximalIdeal`,
  `TauCeti.Henselization.not_isDomain_henselization_localization_nodalMaximalIdeal`,
  `TauCeti.Henselization.exists_isLocalRing_isDomain_and_not_isDomain_henselization`: non-field,
  non-unibranch, and non-domain local henselization counterexample.
-/

public section

open Polynomial

namespace TauCeti.Henselization

section Witnesses

private theorem five_int_prime : Prime (5 : ℤ) :=
  Int.prime_iff_natAbs_prime.mpr (by decide)

/-- Positive non-vacuity witness on `ℤ_(5)`: there exists a discrete valuation ring `R` and a
uniformizer `π : R` whose local henselization is an integrally closed domain and discrete valuation
ring in which `algebraMap R _ π` remains irreducible. -/
theorem exists_isDiscreteValuationRing_and_irreducible_henselization :
    ∃ (R : Type) (_ : CommRing R) (_ : IsDomain R) (_ : IsDiscreteValuationRing R) (π : R),
      Irreducible π ∧
        IsDomain (algebra (IsLocalRing.maximalIdeal R)) ∧
        IsIntegrallyClosed (algebra (IsLocalRing.maximalIdeal R)) ∧
        IsDiscreteValuationRing (algebra (IsLocalRing.maximalIdeal R)) ∧
        Irreducible (algebraMap R (algebra (IsLocalRing.maximalIdeal R)) π) := by
  let p₅ : Ideal ℤ := Ideal.span {(5 : ℤ)}
  have : p₅.IsPrime := (Ideal.span_singleton_prime (by decide : (5 : ℤ) ≠ 0)).mpr five_int_prime
  let R₅ := Localization.AtPrime p₅
  have hm₅ : IsLocalRing.maximalIdeal R₅ = Ideal.span {algebraMap ℤ R₅ 5} := by
    rw [← Localization.AtPrime.map_eq_maximalIdeal, Ideal.map_span, Set.image_singleton]
  have h5_ne_zero : algebraMap ℤ R₅ 5 ≠ 0 := by
    intro h0
    have hinj : Function.Injective (algebraMap ℤ R₅) :=
      IsLocalization.injective R₅ p₅.primeCompl_le_nonZeroDivisors
    have h50 : (5 : ℤ) = 0 := hinj (h0.trans (map_zero _).symm)
    exact absurd h50 (by decide)
  have hnotField : ¬ IsField R₅ := fun hf ↦ h5_ne_zero <| by
    have hmbot : IsLocalRing.maximalIdeal R₅ = ⊥ :=
      IsLocalRing.isField_iff_maximalIdeal_eq.mp hf
    rwa [hm₅, Ideal.span_singleton_eq_bot] at hmbot
  have hprin : (IsLocalRing.maximalIdeal R₅).IsPrincipal := ⟨⟨algebraMap ℤ R₅ 5, hm₅⟩⟩
  have hDVR : IsDiscreteValuationRing R₅ :=
    ((IsDiscreteValuationRing.TFAE R₅ hnotField).out 1 5).mpr hprin
  have hIrr5 : Irreducible (algebraMap ℤ R₅ 5) :=
    (IsDiscreteValuationRing.irreducible_iff_uniformizer (algebraMap ℤ R₅ 5)).mpr hm₅
  exact ⟨R₅, inferInstance, inferInstance, hDVR, algebraMap ℤ R₅ 5, hIrr5, inferInstance,
    inferInstance, inferInstance,
    (irreducible_algebraMap_maximalIdeal_iff (algebraMap ℤ R₅ 5)).mpr hIrr5⟩

/-- The nodal subring `{f ∈ ℚ[X] | f(1) = f(-1)}` of `ℚ[X]`, coordinate ring of the rational nodal
cubic obtained by identifying the points `1` and `-1` of `𝔸¹_ℚ`. -/
noncomputable def nodalSubring : Subring ℚ[X] where
  carrier := {f : ℚ[X] | f.eval 1 = f.eval (-1)}
  mul_mem' {a b} ha hb := by
    change a.eval 1 = a.eval (-1) at ha
    change b.eval 1 = b.eval (-1) at hb
    change (a * b).eval 1 = (a * b).eval (-1)
    rw [eval_mul, eval_mul, ha, hb]
  one_mem' := by change (1 : ℚ[X]).eval 1 = (1 : ℚ[X]).eval (-1); simp
  add_mem' {a b} ha hb := by
    change a.eval 1 = a.eval (-1) at ha
    change b.eval 1 = b.eval (-1) at hb
    change (a + b).eval 1 = (a + b).eval (-1)
    rw [eval_add, eval_add, ha, hb]
  zero_mem' := by change (0 : ℚ[X]).eval 1 = (0 : ℚ[X]).eval (-1); simp
  neg_mem' {a} ha := by
    change a.eval 1 = a.eval (-1) at ha
    change (-a).eval 1 = (-a).eval (-1)
    rw [eval_neg, eval_neg, ha]

/-- Explicit set-builder characterization of the carrier of `nodalSubring`. -/
theorem nodalSubring_def :
    (nodalSubring : Set ℚ[X]) = {f : ℚ[X] | f.eval 1 = f.eval (-1)} := by
  rfl

/-- Membership criterion for `nodalSubring`: a polynomial `f : ℚ[X]` lies in `nodalSubring` if and
only if `f.eval 1 = f.eval (-1)`. -/
@[simp, grind =]
theorem mem_nodalSubring_iff (f : ℚ[X]) :
    f ∈ nodalSubring ↔ f.eval 1 = f.eval (-1) := by
  rfl

/-- Evaluation at `1 : ℚ` restricted to `nodalSubring` as a ring homomorphism `nodalSubring →+* ℚ`.
By definition of `nodalSubring`, this agrees with evaluation at `-1`. -/
noncomputable def nodalEvalHom : nodalSubring →+* ℚ :=
  (Polynomial.evalRingHom (1 : ℚ)).comp nodalSubring.subtype

/-- Explicit factorization of `nodalEvalHom` through `nodalSubring.subtype` and evaluation at
`1 : ℚ`. -/
theorem nodalEvalHom_def :
    nodalEvalHom = (Polynomial.evalRingHom (1 : ℚ)).comp nodalSubring.subtype := by
  rfl

/-- `nodalEvalHom` evaluates a polynomial in `nodalSubring` at `1 : ℚ`. -/
@[simp, grind =]
theorem nodalEvalHom_apply (f : nodalSubring) :
    nodalEvalHom f = f.1.eval 1 := by
  rfl

/-- `nodalEvalHom` is surjective onto `ℚ` since constant polynomials belong to `nodalSubring`. -/
theorem nodalEvalHom_surjective : Function.Surjective nodalEvalHom := fun q ↦
  ⟨⟨C q, by simp⟩, by simp⟩

/-- The nodal maximal ideal `{f ∈ nodalSubring | f(1) = 0}` corresponding to the node of the
rational nodal cubic. -/
noncomputable def nodalMaximalIdeal : Ideal nodalSubring :=
  RingHom.ker nodalEvalHom

/-- Explicit definition of `nodalMaximalIdeal` as the kernel of `nodalEvalHom`. -/
theorem nodalMaximalIdeal_def :
    nodalMaximalIdeal = RingHom.ker nodalEvalHom := by
  rfl

/-- Membership criterion for `nodalMaximalIdeal`: `f : nodalSubring` lies in `nodalMaximalIdeal`
if and only if `f.1.eval 1 = 0`. -/
@[simp, grind =]
theorem mem_nodalMaximalIdeal_iff (f : nodalSubring) :
    f ∈ nodalMaximalIdeal ↔ f.1.eval 1 = 0 := by
  rfl

/-- `nodalMaximalIdeal` is a maximal ideal of `nodalSubring` since `nodalEvalHom` is surjective onto
the field `ℚ`. -/
scoped instance nodalMaximalIdeal_isMaximal : nodalMaximalIdeal.IsMaximal :=
  RingHom.ker_isMaximal_of_surjective nodalEvalHom nodalEvalHom_surjective

/-- The local ring `Localization.AtPrime nodalMaximalIdeal` at the node is not a field, since
`X ^ 2 - 1` defines a nonzero element of its maximal ideal. -/
theorem not_isField_localization_nodalMaximalIdeal :
    ¬ IsField (Localization.AtPrime nodalMaximalIdeal) := by
  intro hf
  let b : nodalSubring := ⟨X ^ 2 - 1, by norm_num⟩
  have hb_mem : b ∈ nodalMaximalIdeal := by simp [b]
  have hb_ne : b ≠ 0 := by
    intro h0
    have hev0 := congrArg (fun p : ℚ[X] ↦ p.eval 0) (congrArg Subtype.val h0)
    norm_num [b] at hev0
  let R := Localization.AtPrime nodalMaximalIdeal
  have hm_bot : IsLocalRing.maximalIdeal R = ⊥ :=
    IsLocalRing.isField_iff_maximalIdeal_eq.mp hf
  have hbR_mem : algebraMap nodalSubring R b ∈ IsLocalRing.maximalIdeal R := by
    rw [← Localization.AtPrime.map_eq_maximalIdeal]
    exact Ideal.mem_map_of_mem _ hb_mem
  rw [hm_bot, Ideal.mem_bot] at hbR_mem
  have hinj : Function.Injective (algebraMap nodalSubring R) :=
    IsLocalization.injective R nodalMaximalIdeal.primeCompl_le_nonZeroDivisors
  exact hb_ne (hinj (hbR_mem.trans (map_zero _).symm))

private noncomputable def nodalLocToFrac :
    Localization.AtPrime nodalMaximalIdeal →+* FractionRing ℚ[X] :=
  IsLocalization.lift (M := nodalMaximalIdeal.primeCompl)
    (g := (algebraMap ℚ[X] (FractionRing ℚ[X])).comp nodalSubring.subtype) fun y ↦ by
      have hy_ne : y.1.1 ≠ 0 := fun h0 ↦ y.2 (by simp [h0])
      exact IsUnit.mk0 _
        ((map_ne_zero_iff _ (IsFractionRing.injective ℚ[X] (FractionRing ℚ[X]))).mpr hy_ne)

private theorem nodalLocToFrac_algebraMap (f : nodalSubring) :
    nodalLocToFrac (algebraMap nodalSubring (Localization.AtPrime nodalMaximalIdeal) f) =
      algebraMap ℚ[X] (FractionRing ℚ[X]) f.1 :=
  IsLocalization.lift_eq _ f

private theorem nodalLocToFrac_injective : Function.Injective nodalLocToFrac := by
  rw [injective_iff_map_eq_zero]
  intro r hr
  obtain ⟨⟨f, s⟩, rfl⟩ := IsLocalization.mk'_surjective nodalMaximalIdeal.primeCompl r
  have hf0 : nodalLocToFrac (algebraMap nodalSubring _ f) = 0 := by
    rw [← IsLocalization.mk'_spec' (Localization.AtPrime nodalMaximalIdeal) f s,
      map_mul, hr, mul_zero]
  rw [nodalLocToFrac_algebraMap] at hf0
  have hf_eq : f = 0 := Subtype.ext <|
    IsFractionRing.injective ℚ[X] (FractionRing ℚ[X]) (hf0.trans (map_zero _).symm)
  dsimp only
  rw [hf_eq, IsLocalization.mk'_zero]

private noncomputable def nodalFracToFrac :
    FractionRing (Localization.AtPrime nodalMaximalIdeal) →+* FractionRing ℚ[X] :=
  IsFractionRing.lift nodalLocToFrac_injective

private theorem nodalFracToFrac_algebraMap (r : Localization.AtPrime nodalMaximalIdeal) :
    nodalFracToFrac (algebraMap _ _ r) = nodalLocToFrac r :=
  IsFractionRing.lift_algebraMap nodalLocToFrac_injective r

private theorem not_exists_mul_sub_branch_eq_one
    (t : FractionRing (Localization.AtPrime nodalMaximalIdeal))
    (ht : nodalFracToFrac t = algebraMap ℚ[X] (FractionRing ℚ[X]) X)
    (ε : ℚ) (hε : ε = 1 ∨ ε = -1)
    (u : FractionRing (Localization.AtPrime nodalMaximalIdeal))
    (hu_int : IsIntegral (Localization.AtPrime nodalMaximalIdeal) u)
    (hu_inv : u * (t - algebraMap _ _
      (algebraMap nodalSubring (Localization.AtPrime nodalMaximalIdeal) ⟨C ε, by simp⟩)) = 1) :
    False := by
  classical
  let R := Localization.AtPrime nodalMaximalIdeal
  let K₀ := FractionRing ℚ[X]
  let d : K₀ := algebraMap ℚ[X] K₀ (X - C ε)
  have hd_ne : d ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective ℚ[X] K₀)).mpr (monic_X_sub_C ε).ne_zero
  have huK : nodalFracToFrac u = 1 / d := by
    have h1 := congrArg nodalFracToFrac hu_inv
    rw [map_mul, map_sub, map_one, ht, nodalFracToFrac_algebraMap, nodalLocToFrac_algebraMap] at h1
    change nodalFracToFrac u * (algebraMap ℚ[X] K₀ X - algebraMap ℚ[X] K₀ (C ε)) = 1 at h1
    rw [← map_sub] at h1
    exact eq_one_div_of_mul_eq_one_left h1
  obtain ⟨P, hPm, hPu⟩ := hu_int
  let n := P.natDegree
  choose p hp using fun i : Fin n ↦ IsLocalization.surj nodalMaximalIdeal.primeCompl (P.coeff i)
  let s (i : Fin n) : nodalSubring := (p i).2.1
  let f (i : Fin n) : nodalSubring := (p i).1
  let Sprod : nodalSubring := ∏ i : Fin n, s i
  let Shat (i : Fin n) : nodalSubring := ∏ j ∈ Finset.univ.erase i, s j
  have hSprod_coeff (i : Fin n) :
      algebraMap ℚ[X] K₀ Sprod.1 * nodalLocToFrac (P.coeff i) =
        algebraMap ℚ[X] K₀ (f i * Shat i).1 := by
    have hsplit : Sprod = Shat i * s i :=
      (Finset.prod_erase_mul Finset.univ s (Finset.mem_univ i)).symm
    have hR : P.coeff i * algebraMap nodalSubring R (s i) = algebraMap nodalSubring R (f i) := hp i
    have hK := congrArg nodalLocToFrac hR
    rw [map_mul, nodalLocToFrac_algebraMap, nodalLocToFrac_algebraMap] at hK
    calc
      algebraMap ℚ[X] K₀ Sprod.1 * nodalLocToFrac (P.coeff i)
        = algebraMap ℚ[X] K₀ (Shat i).1 *
            (nodalLocToFrac (P.coeff i) * algebraMap ℚ[X] K₀ (s i).1) := by
              rw [hsplit]; simp [map_mul]; ring
      _ = algebraMap ℚ[X] K₀ (Shat i).1 * algebraMap ℚ[X] K₀ (f i).1 := by rw [hK]
      _ = algebraMap ℚ[X] K₀ (f i * Shat i).1 := by simp [map_mul, mul_comm]
  have heval0 : eval₂ nodalLocToFrac (nodalFracToFrac u) P = 0 := by
    have hcomp : nodalLocToFrac = nodalFracToFrac.comp (algebraMap R (FractionRing R)) := by
      ext r; exact (nodalFracToFrac_algebraMap r).symm
    rw [hcomp, ← hom_eval₂, show eval₂ (algebraMap R (FractionRing R)) u P = 0 from hPu, map_zero]
  have hPsum :
      eval₂ nodalLocToFrac (nodalFracToFrac u) P =
        (nodalFracToFrac u) ^ n +
          ∑ i : Fin n, nodalLocToFrac (P.coeff i) * (nodalFracToFrac u) ^ (i : ℕ) := by
    conv_lhs => rw [hPm.as_sum, ← Fin.sum_univ_eq_sum_range (fun i ↦ C (P.coeff i) * X ^ i)]
    rw [eval₂_add, eval₂_X_pow, eval₂_finsetSum]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [eval₂_mul, eval₂_C, eval₂_X_pow]
  have hclearedK :
      algebraMap ℚ[X] K₀
        (Sprod.1 + ∑ i : Fin n, (f i * Shat i).1 * (X - C ε) ^ (n - (i : ℕ))) = 0 := by
    have hmul0 :
        algebraMap ℚ[X] K₀ Sprod.1 *
          (eval₂ nodalLocToFrac (nodalFracToFrac u) P * d ^ n) = 0 := by
      rw [heval0, zero_mul, mul_zero]
    rw [hPsum, add_mul, Finset.sum_mul, mul_add, Finset.mul_sum] at hmul0
    have hlead :
        algebraMap ℚ[X] K₀ Sprod.1 * ((nodalFracToFrac u) ^ n * d ^ n) =
          algebraMap ℚ[X] K₀ Sprod.1 := by
      rw [huK, div_pow, one_pow, one_div_mul_cancel (pow_ne_zero n hd_ne), mul_one]
    have hterm (i : Fin n) :
        algebraMap ℚ[X] K₀ Sprod.1 *
            (nodalLocToFrac (P.coeff i) * (nodalFracToFrac u) ^ (i : ℕ) * d ^ n) =
          algebraMap ℚ[X] K₀ ((f i * Shat i).1 * (X - C ε) ^ (n - (i : ℕ))) := by
      have hdpow : d ^ n = d ^ (i : ℕ) * d ^ (n - (i : ℕ)) := by
        rw [← pow_add, Nat.add_sub_cancel' i.isLt.le]
      calc
        algebraMap ℚ[X] K₀ Sprod.1 *
            (nodalLocToFrac (P.coeff i) * (nodalFracToFrac u) ^ (i : ℕ) * d ^ n)
          = (algebraMap ℚ[X] K₀ Sprod.1 * nodalLocToFrac (P.coeff i)) *
              ((nodalFracToFrac u) ^ (i : ℕ) * d ^ (i : ℕ)) * d ^ (n - (i : ℕ)) := by
                rw [hdpow]; ring
        _ = algebraMap ℚ[X] K₀ (f i * Shat i).1 * d ^ (n - (i : ℕ)) := by
              rw [hSprod_coeff i, huK, div_pow, one_pow,
                one_div_mul_cancel (pow_ne_zero (i : ℕ) hd_ne), mul_one]
        _ = algebraMap ℚ[X] K₀ ((f i * Shat i).1 * (X - C ε) ^ (n - (i : ℕ))) := by
              simp [d, map_mul, map_pow]
    rw [map_add, map_sum]
    refine Eq.trans ?_ hmul0
    congr 1
    · exact hlead.symm
    · exact Finset.sum_congr rfl fun i _ ↦ (hterm i).symm
  have hpoly : Sprod.1 + ∑ i : Fin n, (f i * Shat i).1 * (X - C ε) ^ (n - (i : ℕ)) = 0 :=
    IsFractionRing.injective ℚ[X] K₀ (hclearedK.trans (map_zero _).symm)
  have hev := congrArg (eval ε) hpoly
  rw [eval_add, eval_finsetSum, eval_zero] at hev
  have hsum0 :
      (∑ i : Fin n, eval ε ((f i * Shat i).1 * (X - C ε) ^ (n - (i : ℕ)))) = 0 := by
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [eval_mul, eval_pow, eval_sub, eval_X, eval_C, sub_self,
      zero_pow (Nat.sub_ne_zero_of_lt i.isLt), mul_zero]
  rw [hsum0, add_zero] at hev
  have hSprod_ne : Sprod.1.eval ε ≠ 0 := by
    change (nodalSubring.subtype (∏ i : Fin n, s i)).eval ε ≠ 0
    rw [map_prod, eval_prod]
    refine Finset.prod_ne_zero_iff.mpr fun i _ ↦ ?_
    rw [Subring.subtype_apply]
    have hs1 : (s i).1.eval 1 ≠ 0 := (p i).2.2
    rcases hε with rfl | rfl
    · exact hs1
    · rwa [← (s i).2]
  exact hSprod_ne hev

/-- The local integral domain `Localization.AtPrime nodalMaximalIdeal` is not unibranch: its
normalization in its fraction field has two distinct branches corresponding to `1` and `-1`. -/
theorem not_isUnibranch_localization_nodalMaximalIdeal :
    ¬ IsLocalRing.IsUnibranch (Localization.AtPrime nodalMaximalIdeal) := by
  let R := Localization.AtPrime nodalMaximalIdeal
  intro hUni
  have hLocR' : IsLocalRing (integralClosure R (FractionRing R)) :=
    (IsLocalRing.isUnibranch_iff_isLocalRing_integralClosure (A := R)).mp hUni
  let R' := integralClosure R (FractionRing R)
  let a₀ : nodalSubring := ⟨X * (X ^ 2 - 1), by norm_num⟩
  let b₀ : nodalSubring := ⟨X ^ 2 - 1, by norm_num⟩
  have hb₀_ne : b₀ ≠ 0 := by
    intro h0
    have hev0 := congrArg (fun p : ℚ[X] ↦ p.eval 0) (congrArg Subtype.val h0)
    norm_num [b₀] at hev0
  have hinjR : Function.Injective (algebraMap nodalSubring R) :=
    IsLocalization.injective R nodalMaximalIdeal.primeCompl_le_nonZeroDivisors
  let ra : R := algebraMap nodalSubring R a₀
  let rb : R := algebraMap nodalSubring R b₀
  have hrb_ne : rb ≠ 0 := fun h0 ↦ hb₀_ne (hinjR (h0.trans (map_zero _).symm))
  have hrbK_ne : algebraMap R (FractionRing R) rb ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective R (FractionRing R))).mpr hrb_ne
  let t : FractionRing R :=
    algebraMap R (FractionRing R) ra / algebraMap R (FractionRing R) rb
  have hab_rel : a₀ ^ 2 - b₀ ^ 2 = b₀ ^ 3 := Subtype.ext (by simp [a₀, b₀]; ring)
  have ht_sq : t ^ 2 = 1 + algebraMap R (FractionRing R) rb := by
    have hR_rel : ra ^ 2 - rb ^ 2 = rb ^ 3 := by
      simpa [ra, rb, map_pow, map_sub] using congrArg (algebraMap nodalSubring R) hab_rel
    have hK_rel :
        (algebraMap R (FractionRing R) ra) ^ 2 =
          (1 + algebraMap R (FractionRing R) rb) * (algebraMap R (FractionRing R) rb) ^ 2 := by
      have h1 := congrArg (algebraMap R (FractionRing R)) hR_rel
      simp only [map_sub, map_pow] at h1
      linear_combination h1
    rw [div_pow, hK_rel, mul_div_cancel_right₀ _ (pow_ne_zero 2 hrbK_ne)]
  have ht_int : t ∈ R' := by
    refine ⟨X ^ 2 - C (1 + rb), monic_X_pow_sub_C _ two_ne_zero, ?_⟩
    simp [ht_sq]
  let t' : R' := ⟨t, ht_int⟩
  have ht_map : nodalFracToFrac t = algebraMap ℚ[X] (FractionRing ℚ[X]) X := by
    have hbQ_ne : algebraMap ℚ[X] (FractionRing ℚ[X]) (X ^ 2 - 1) ≠ 0 :=
      (map_ne_zero_iff _ (IsFractionRing.injective ℚ[X] (FractionRing ℚ[X]))).mpr
        (fun h0 ↦ hb₀_ne (Subtype.ext h0))
    change nodalFracToFrac
      (algebraMap R (FractionRing R) ra / algebraMap R (FractionRing R) rb) = _
    rw [map_div₀, nodalFracToFrac_algebraMap, nodalFracToFrac_algebraMap,
      nodalLocToFrac_algebraMap, nodalLocToFrac_algebraMap]
    change algebraMap ℚ[X] _ (X * (X ^ 2 - 1)) / algebraMap ℚ[X] _ (X ^ 2 - 1) = _
    rw [map_mul, mul_div_cancel_right₀ _ hbQ_ne]
  have hnotUnit_sub : ¬ IsUnit (t' - 1) := by
    intro hu
    let v : R' := ↑hu.unit⁻¹
    have hu1 : v.1 * (t - 1) = 1 := congrArg Subtype.val hu.val_inv_mul
    refine not_exists_mul_sub_branch_eq_one t ht_map 1 (Or.inl rfl) v.1 v.2 ?_
    have hc1 : (⟨C (1 : ℚ), by simp⟩ : nodalSubring) = 1 := Subtype.ext (by simp)
    rw [hc1, map_one, map_one]
    exact hu1
  have hnotUnit_add : ¬ IsUnit (t' + 1) := by
    intro hu
    let v : R' := ↑hu.unit⁻¹
    have hu1 : v.1 * (t + 1) = 1 := congrArg Subtype.val hu.val_inv_mul
    refine not_exists_mul_sub_branch_eq_one t ht_map (-1) (Or.inr rfl) v.1 v.2 ?_
    have hcm1 : (⟨C (-1 : ℚ), by simp⟩ : nodalSubring) = -1 := Subtype.ext (by simp)
    rw [hcm1, map_neg, map_one, map_neg, map_one, sub_neg_eq_add]
    exact hu1
  let half₀ : nodalSubring := ⟨C (1 / 2 : ℚ), by simp⟩
  have htwo_unit : IsUnit (2 : R') := by
    refine IsUnit.of_mul_eq_one (algebraMap R R' (algebraMap nodalSubring R half₀)) ?_
    have h2_eq : (2 : nodalSubring) * half₀ = 1 := Subtype.ext <| by
      change (2 : ℚ[X]) * C (1 / 2 : ℚ) = 1
      rw [← C_ofNat, ← C_mul]
      norm_num
    have h2R : (2 : R') = algebraMap R R' (algebraMap nodalSubring R 2) := by
      rw [map_ofNat, map_ofNat]
    rw [h2R, ← map_mul, ← map_mul, h2_eq, map_one, map_one]
  have hmem_sub : t' - 1 ∈ IsLocalRing.maximalIdeal R' :=
    (IsLocalRing.mem_maximalIdeal _).mpr (mem_nonunits_iff.mpr hnotUnit_sub)
  have hmem_add : t' + 1 ∈ IsLocalRing.maximalIdeal R' :=
    (IsLocalRing.mem_maximalIdeal _).mpr (mem_nonunits_iff.mpr hnotUnit_add)
  have hmem_two : (2 : R') ∈ IsLocalRing.maximalIdeal R' := by
    have hdiff : (t' + 1) - (t' - 1) = (2 : R') := by ring
    exact hdiff ▸ (IsLocalRing.maximalIdeal R').sub_mem hmem_add hmem_sub
  exact mem_nonunits_iff.mp ((IsLocalRing.mem_maximalIdeal _).mp hmem_two) htwo_unit

/-- The local henselization of the local integral domain
`Localization.AtPrime nodalMaximalIdeal` is not an integral domain. -/
theorem not_isDomain_henselization_localization_nodalMaximalIdeal :
    ¬ IsDomain (algebra (IsLocalRing.maximalIdeal (Localization.AtPrime nodalMaximalIdeal))) := by
  rw [← isUnibranch_iff_isDomain_of_isReduced (Localization.AtPrime nodalMaximalIdeal)]
  exact not_isUnibranch_localization_nodalMaximalIdeal

/-- Existential counterexample: there exists a local integral domain `R` that is not a field, is
not unibranch, and whose local henselization `algebra (IsLocalRing.maximalIdeal R)` is not an
integral domain. -/
theorem exists_isLocalRing_isDomain_and_not_isDomain_henselization :
    ∃ (R : Type) (_ : CommRing R) (_ : IsLocalRing R),
      IsDomain R ∧ ¬ IsField R ∧ ¬ IsLocalRing.IsUnibranch R ∧
        ¬ IsDomain (algebra (IsLocalRing.maximalIdeal R)) :=
  ⟨Localization.AtPrime nodalMaximalIdeal, inferInstance, inferInstance, inferInstance,
    not_isField_localization_nodalMaximalIdeal,
    not_isUnibranch_localization_nodalMaximalIdeal,
    not_isDomain_henselization_localization_nodalMaximalIdeal⟩

end Witnesses

end TauCeti.Henselization
