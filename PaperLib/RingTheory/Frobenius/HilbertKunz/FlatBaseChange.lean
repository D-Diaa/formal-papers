module

public import PaperLib.RingTheory.Frobenius.HilbertKunz.Basic
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Data.ZMod.Defs
public import Mathlib.RingTheory.Flat.Basic
public import Mathlib.RingTheory.LocalRing.RingHom.Basic
public import Mathlib.RingTheory.Localization.AtPrime.Basic
public import Mathlib.RingTheory.Regular.RegularSequence
public import Mathlib.RingTheory.RegularLocalRing.Defs

import PaperLib.RingTheory.Frobenius.Kunz.Basic
import PaperLib.RingTheory.Frobenius.Kunz.Regularity
import PaperLib.RingTheory.Regular.Transformation
import PaperLib.RingTheory.RegularLocalRing.SmallColength
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.RingTheory.Ideal.Quotient.Noetherian
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.RingTheory.RegularLocalRing.Polynomial
import Mathlib.RingTheory.RingHom.Flat
import Mathlib.RingTheory.TensorProduct.MvPolynomial
import TauCeti.RingTheory.Flat.QuotSMulTop
import TauCeti.RingTheory.KrullDimension.Fiber
import TauCeti.RingTheory.KrullDimension.Polynomial
import TauCeti.RingTheory.Length
import TauCeti.RingTheory.Length.Endomorphism
import TauCeti.RingTheory.Regular.RegularSequence
import TauCeti.RingTheory.RegularLocalRing.Basic

/-!
# Flat Local Base Change and Polynomial Invariance for Hilbert–Kunz Multiplicity and $F$-Signature

Base-change invariance of **Hilbert–Kunz multiplicity** and **$F$-signature**:

1. **Regular local ring baseline and fiber-regular flat quotients**: on a regular local ring
   `(R, 𝔪)` with `[ExpChar R p]`, `length_R (R ⧸ 𝔪^[p^e]) = (p ^ e) ^ 𝔪.spanFinrank` and
   `e_HK(𝔪) = 1`; along a flat local homomorphism `(R, 𝔪) → (S, 𝔫)` of Noetherian local rings,
   quotienting `S` by elements of `𝔫` forming a weakly regular sequence on `S ⧸ 𝔪 S` preserves
   flatness over `R`.
2. **Kunz's flat local base-change theorem** (Kunz 1976, Proposition 3.9(b)): for any flat local
   homomorphism `(R, 𝔪) → (S, 𝔫)` of Noetherian local rings with regular closed fiber `F = S ⧸ 𝔪 S`
   and `[ExpChar R p]`, every `e : ℕ` satisfies
   `length_S (S ⧸ 𝔫^[p^e]) = (p ^ e) ^ 𝔪_F.spanFinrank * length_R (R ⧸ 𝔪^[p^e])` and
   `PaperLib.Ideal.hilbertKunzRatio` / `PaperLib.Ideal.HasHilbertKunzMultiplicity` /
   `PaperLib.Ideal.hilbertKunzMultiplicity` are invariant (without perfection, excellence, or
   $F$-finiteness hypotheses).
3. **Multivariate polynomial invariance**: over any commutative ring `R` with `[ExpChar R p]` and
   any ideal `I : Ideal R`, adjoining variables preserves both bracket powers and Frobenius
   splitting ideals (`I.map C ⊔ span (range X)`), multiplies quotient length by `(p ^ e) ^ n`, and
   leaves `PaperLib.Ideal.hilbertKunzRatio`, `PaperLib.Ideal.HasHilbertKunzMultiplicity`,
   `PaperLib.Ideal.hilbertKunzMultiplicity`, `PaperLib.Ring.fSignatureRatio`,
   `PaperLib.Ring.HasFSignature`, and `PaperLib.Ring.fSignature` invariant.
4. **Concrete examples**: flat regular-fiber base change on
   `(ZMod p)[X]_{(X)} → (ZMod p)[X, Y]_{(X, Y)}` (`e_HK = 1`) and on the non-regular dual numbers
   `(ZMod p)[X]/(X^2) → ((ZMod p)[X]/(X^2))[Y]_{(X̄, Y)}` (`e_HK = 2`), plus `MvPolynomial`
   $F$-signature and Hilbert–Kunz invariance on `(ZMod p)[X] → (ZMod p)[X, Y]` (`s = 1`) and
   `MvPolynomial (Fin n) ((ZMod p)[X] ⧸ (X ^ 2))` (`s = 0 < 2 = e_HK`).

## Main results

* Regular baseline & flat quotients:
  `PaperLib.IsRegularLocalRing.length_quotient_maximalIdeal_bracketPow`,
  `PaperLib.IsRegularLocalRing.hasHilbertKunzMultiplicity_maximalIdeal`,
  `PaperLib.IsRegularLocalRing.hilbertKunzMultiplicity_maximalIdeal`,
  `PaperLib.Module.Flat.quotient_ofList_of_isWeaklyRegular_fiber`.
* Kunz flat local base change:
  `PaperLib.Ideal.length_quotient_bracketPow_of_flat_regularFiber`,
  `PaperLib.Ideal.hilbertKunzRatio_eq_of_flat_regularFiber`,
  `PaperLib.Ideal.hasHilbertKunzMultiplicity_iff_of_flat_regularFiber`,
  `PaperLib.Ideal.hilbertKunzMultiplicity_eq_of_flat_regularFiber`,
  `PaperLib.Ideal.hilbertKunzRatio_ringKrullDim_eq_of_flat_regularFiber`,
  `PaperLib.Ideal.hasHilbertKunzMultiplicity_ringKrullDim_iff_of_flat_regularFiber`,
  `PaperLib.Ideal.hilbertKunzMultiplicity_ringKrullDim_eq_of_flat_regularFiber`.
* Multivariate polynomial invariance: `PaperLib.Ideal.mem_map_C_sup_span_X_pow_iff`,
  `PaperLib.Ideal.mem_map_C_sup_span_X_iff`, `PaperLib.Ideal.isMaximal_map_C_sup_span_X`,
  `PaperLib.Ideal.bracketPow_mvPolynomial_maximalIdeal`,
  `PaperLib.Ideal.frobeniusSplittingIdeal_mvPolynomial_maximalIdeal`,
  `PaperLib.Ideal.length_quotient_map_C_sup_span_X_pow`,
  `PaperLib.Ideal.hilbertKunzRatio_mvPolynomial_maximalIdeal`,
  `PaperLib.Ideal.hasHilbertKunzMultiplicity_mvPolynomial_maximalIdeal_iff`,
  `PaperLib.Ideal.hilbertKunzMultiplicity_mvPolynomial_maximalIdeal`,
  `PaperLib.Ring.fSignatureRatio_mvPolynomial_maximalIdeal`,
  `PaperLib.Ring.hasFSignature_mvPolynomial_maximalIdeal_iff`,
  `PaperLib.Ring.fSignature_mvPolynomial_maximalIdeal`.
* Examples: `PaperLib.MvPolynomial.exists_flat_regularFiber_localization_X_Y`,
  `PaperLib.MvPolynomial.exists_flat_regularFiber_dualNumbers_localization_Y`,
  `PaperLib.MvPolynomial.hasFSignature_span_X_fin_two`,
  `PaperLib.MvPolynomial.fSignature_span_X_fin_two`,
  `PaperLib.MvPolynomial.hasFSignature_dualNumbers_mvPolynomial`,
  `PaperLib.MvPolynomial.hasHilbertKunzMultiplicity_dualNumbers_mvPolynomial`.

## References

* E. Kunz, *Characterizations of Regular Local Rings of Characteristic p*,
  Amer. J. Math. 91 (1969), 772–784.
* E. Kunz, *On Noetherian Rings of Characteristic p*, Amer. J. Math. 98 (1976), 999–1013.
* P. Monsky, *The Hilbert–Kunz function*, Math. Ann. 263 (1983), 43–49.
* H. Matsumura, *Commutative Ring Theory*, Cambridge Univ. Press, 1987.
* W. Bruns and J. Herzog, *Cohen–Macaulay Rings*, Cambridge Univ. Press, 1998.
* K. Watanabe and K. Yoshida, *Hilbert–Kunz multiplicity and an inequality between multiplicity
  and colength*, J. Algebra 230 (2000), 295–317.
* Y. Yao, *Observations on the F-signature of local rings of characteristic p*,
  J. Algebra 299 (2006), 198–218.
-/

public section

open Filter Topology
open scoped Pointwise Polynomial

namespace PaperLib

/-! ### Arithmetic helpers for `ℕ∞` and `ℝ` ratios -/

section RatioHelpers

private lemma natCast_mul_ne_top_iff {a : ℕ} (ha : a ≠ 0) (x : ℕ∞) :
    (a : ℕ∞) * x ≠ ⊤ ↔ x ≠ ⊤ := by
  cases x with
  | top =>
    have hmul : (a : ℕ∞) * ⊤ = ⊤ := ENat.mul_top (Nat.cast_ne_zero.mpr ha)
    rw [hmul]
  | coe m =>
    rw [← Nat.cast_mul]
    exact iff_of_true (ENat.natCast_ne_top _) (ENat.natCast_ne_top _)

private lemma toNat_mul_pow_div_add {q k d : ℕ} (hq : q ≠ 0) (L : ℕ∞) :
    ((((((q : ℕ∞) ^ k * L).toNat : ℕ) : ℝ)) / ((q : ℝ) ^ (d + k))) =
      ((L.toNat : ℕ) : ℝ) / ((q : ℝ) ^ d) := by
  have htoNat : ((q : ℕ∞) ^ k * L).toNat = q ^ k * L.toNat := by
    rw [← Nat.cast_pow, ENat.toNat_mul, ENat.toNat_natCast]
  have hq_ne : (q : ℝ) ^ k ≠ 0 := pow_ne_zero k (Nat.cast_ne_zero.mpr hq)
  rw [htoNat, pow_add, Nat.cast_mul, Nat.cast_pow, mul_comm ((q : ℝ) ^ d),
    mul_div_mul_left _ _ hq_ne]

end RatioHelpers

/-! ### Regular local ring Hilbert–Kunz baseline and fiber-regular flat quotients -/

namespace IsRegularLocalRing

section Baseline

variable {R : Type*} [CommRing R] [IsRegularLocalRing R]

/-- On a regular local ring `(R, 𝔪)` of exponential characteristic `p`, the colength of
`𝔪.bracketPow (p ^ e)` equals `((p ^ e : ℕ) : ℕ∞) ^ 𝔪.spanFinrank`. -/
theorem length_quotient_maximalIdeal_bracketPow (p : ℕ) [hchar : ExpChar R p] (e : ℕ) :
    Module.length R (R ⧸ (IsLocalRing.maximalIdeal R).bracketPow (p ^ e)) =
      ((p ^ e : ℕ) : ℕ∞) ^ (IsLocalRing.maximalIdeal R).spanFinrank := by
  cases hchar with
  | zero =>
    rw [one_pow, Ideal.bracketPow_one, Nat.cast_one, one_pow]
    exact Ideal.length_quotient_eq_one (IsLocalRing.maximalIdeal R)
  | prime hp =>
    have : Fact p.Prime := ⟨hp⟩
    rw [Ideal.bracketPow_pow_eq_map_iterateFrobenius (CharP.cast_eq_zero R p),
      IsRegularLocalRing.length_quotient_map_iterateFrobenius p e,
      Nat.cast_pow, ← pow_mul, mul_comm]

/-- Every regular local ring `(R, 𝔪)` of exponential characteristic `p` and Krull dimension `d`
has Hilbert–Kunz multiplicity `1`. -/
theorem hasHilbertKunzMultiplicity_maximalIdeal (p : ℕ) [ExpChar R p] {d : ℕ}
    (hd : ringKrullDim R = d) :
    Ideal.HasHilbertKunzMultiplicity (IsLocalRing.maximalIdeal R) p d 1 := by
  have hspan : (IsLocalRing.maximalIdeal R).spanFinrank = d := by
    have h := IsRegularLocalRing.spanFinrank_maximalIdeal (R := R)
    rw [hd] at h; exact_mod_cast h
  refine ⟨fun e ↦ ?_, ?_⟩
  · rw [length_quotient_maximalIdeal_bracketPow p e, hspan, ← Nat.cast_pow]
    exact ENat.natCast_ne_top _
  · have hratio : Ideal.hilbertKunzRatio (IsLocalRing.maximalIdeal R) p d = fun _ ↦ 1 :=
      funext fun e ↦ by
        rw [Ideal.hilbertKunzRatio_def, length_quotient_maximalIdeal_bracketPow p e, hspan,
          ← Nat.cast_pow, ENat.toNat_natCast, Nat.cast_pow]
        exact div_self (pow_ne_zero d (by exact_mod_cast (expChar_pow_pos R p e).ne'))
    rw [hratio]; exact tendsto_const_nhds

/-- On a regular local ring `(R, 𝔪)` of exponential characteristic `p` and Krull dimension `d`,
`hilbertKunzMultiplicity` of `𝔪` equals `1`. -/
theorem hilbertKunzMultiplicity_maximalIdeal (p : ℕ) [ExpChar R p] {d : ℕ}
    (hd : ringKrullDim R = d) :
    Ideal.hilbertKunzMultiplicity (IsLocalRing.maximalIdeal R) p d = 1 :=
  (hasHilbertKunzMultiplicity_maximalIdeal p hd).hilbertKunzMultiplicity_eq

end Baseline

end IsRegularLocalRing

namespace Module.Flat

section FiberRegularQuotient

universe u v

private lemma quotient_ofList_of_isWeaklyRegular_fiber_aux (n : ℕ) :
    ∀ {R : Type u} {S : Type v} [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
      [CommRing S] [IsLocalRing S] [IsNoetherianRing S]
      [Algebra R S] [IsLocalHom (algebraMap R S)] [Module.Flat R S]
      (zs : List S), zs.length = n →
      (∀ z ∈ zs, z ∈ IsLocalRing.maximalIdeal S) →
      RingTheory.Sequence.IsWeaklyRegular
        (S ⧸ (IsLocalRing.maximalIdeal R).map (algebraMap R S))
        (zs.map (Ideal.Quotient.mk ((IsLocalRing.maximalIdeal R).map (algebraMap R S)))) →
      Module.Flat R (S ⧸ Ideal.ofList zs) := by
  induction n with
  | zero =>
    intro R S _ _ _ _ _ _ _ _ _ zs hn _ _
    obtain rfl := List.length_eq_zero_iff.mp hn
    exact Module.Flat.of_linearEquiv
      ((Submodule.quotEquivOfEqBot (Ideal.ofList ([] : List S))
        Ideal.ofList_nil).restrictScalars R)
  | succ n ih =>
    intro R S _ _ _ _ _ _ _ _ _ zs hn hz_mem hz_reg
    obtain ⟨z, ws, rfl⟩ := List.exists_cons_of_length_eq_add_one hn
    set I : Ideal R := IsLocalRing.maximalIdeal R
    set IS : Ideal S := I.map (algebraMap R S)
    set π : S →+* S ⧸ IS := Ideal.Quotient.mk IS
    rw [List.map_cons, RingTheory.Sequence.isWeaklyRegular_cons_iff] at hz_reg
    obtain ⟨hz_reg0, hws_reg0⟩ := hz_reg
    have hz_max : z ∈ IsLocalRing.maximalIdeal S := hz_mem z List.mem_cons_self
    have hws_max : ∀ w ∈ ws, w ∈ IsLocalRing.maximalIdeal S :=
      fun w hw ↦ hz_mem w (List.mem_cons_of_mem z hw)
    have hreg_S : IsSMulRegular (S ⧸ (IS • ⊤ : Submodule S S)) z := by
      let eI : (S ⧸ (IS • ⊤ : Submodule S S)) ≃ₗ[S] (S ⧸ IS) :=
        Submodule.quotEquivOfEq _ _ (by rw [smul_eq_mul, Ideal.mul_top])
      refine (eI.isSMulRegular_congr z).mpr fun a b hab ↦ hz_reg0 ?_
      change π z * a = π z * b
      simpa only [Algebra.smul_def, Ideal.Quotient.algebraMap_eq] using hab
    have : Module.Flat R (QuotSMulTop z S) :=
      Module.Flat.quotSMulTop_of_isSMulRegular_quotient (N := S) hreg_S
    set J : Ideal S := Ideal.span {z}
    set S' := S ⧸ J
    let qS : S →+* S' := Ideal.Quotient.mk J
    have hJ_le : J ≤ IsLocalRing.maximalIdeal S := (Ideal.span_singleton_le_iff_mem _).mpr hz_max
    have : Nontrivial S' := Ideal.Quotient.nontrivial_iff.mpr
      (ne_top_of_le_ne_top (IsLocalRing.maximalIdeal.isMaximal S).ne_top hJ_le)
    have : IsLocalRing S' := IsLocalRing.of_surjective' qS Ideal.Quotient.mk_surjective
    have : IsLocalHom qS := IsLocalHom.of_surjective qS Ideal.Quotient.mk_surjective
    have : IsLocalHom (algebraMap R S') := RingHom.isLocalHom_comp qS (algebraMap R S)
    have : Module.Flat R S' :=
      Module.Flat.of_linearEquiv ((Submodule.quotEquivOfEq J (z • ⊤ : Submodule S S) (by
        rw [← Submodule.ideal_span_singleton_smul, smul_eq_mul, Ideal.mul_top])).restrictScalars R)
    set IS' : Ideal S' := I.map (algebraMap R S')
    have hIS'_eq : IS' = IS.map qS := by
      rw [show IS' = I.map (qS.comp (algebraMap R S)) from rfl, ← Ideal.map_map]
    let eF₁ : QuotSMulTop (π z) (S ⧸ IS) ≃ₗ[S ⧸ IS] (S ⧸ IS) ⧸ J.map π :=
      Submodule.quotEquivOfEq _ _ (by
        rw [← Submodule.ideal_span_singleton_smul, smul_eq_mul, Ideal.mul_top,
          show J.map π = Ideal.span {π z} by simp [J, Ideal.map_span]])
    let eF₂ : (S ⧸ IS) ⧸ J.map π ≃+* S' ⧸ IS' :=
      (DoubleQuot.quotQuotEquivComm IS J).trans (Ideal.quotEquivOfEq hIS'_eq.symm)
    let eF : QuotSMulTop (π z) (S ⧸ IS) ≃+ S' ⧸ IS' := eF₁.toAddEquiv.trans eF₂.toAddEquiv
    have hws_reg' : RingTheory.Sequence.IsWeaklyRegular (S' ⧸ IS')
        ((ws.map qS).map (Ideal.Quotient.mk IS')) := by
      rw [List.map_map]
      refine (eF.isWeaklyRegular_congr ?_).mp hws_reg0
      rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff]
      refine List.forall₂_same.mpr fun w _ x ↦ ?_
      obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ x
      obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective y
      have heF₂ : ∀ a : S, eF₂ (Ideal.Quotient.mk (J.map π) (π a)) =
          Ideal.Quotient.mk IS' (qS a) := fun _ ↦ rfl
      change eF₂ (Ideal.Quotient.mk (J.map π) (π (w * s))) =
        Ideal.Quotient.mk IS' (qS w) * eF₂ (Ideal.Quotient.mk (J.map π) (π s))
      rw [heF₂, heF₂, map_mul, map_mul]
    have hws_mem' : ∀ w' ∈ ws.map qS, w' ∈ IsLocalRing.maximalIdeal S' := by
      intro w' hw'
      obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hw'
      rw [← IsLocalRing.map_maximalIdeal_of_surjective qS Ideal.Quotient.mk_surjective]
      exact Ideal.mem_map_of_mem qS (hws_max w hw)
    have : Module.Flat R (S' ⧸ Ideal.ofList (ws.map qS)) :=
      ih (R := R) (S := S') (ws.map qS) (by simpa using hn) hws_mem' hws_reg'
    let eQ : (S ⧸ Ideal.ofList (z :: ws)) ≃ₗ[R] (S' ⧸ Ideal.ofList (ws.map qS)) :=
      ((Ideal.quotientEquivAlgOfEq S (Ideal.ofList_cons z ws)).trans <|
        (DoubleQuot.quotQuotEquivQuotSupₐ S J (Ideal.ofList ws)).symm.trans <|
          Ideal.quotientEquivAlgOfEq S (Ideal.map_ofList qS ws)).toLinearEquiv.restrictScalars R
    exact Module.Flat.of_linearEquiv eQ

/-- **Flatness of quotients by fiber-regular sequences**: let `(R, 𝔪) → (S, 𝔫)` be a flat local
homomorphism of Noetherian local rings, and let `zs : List S` consist of elements of `𝔫` whose
images in the closed fiber `S ⧸ 𝔪 S` form a weakly regular sequence. Then `S ⧸ Ideal.ofList zs` is
flat over `R`. -/
theorem quotient_ofList_of_isWeaklyRegular_fiber
    {R : Type u} {S : Type v} [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
    [CommRing S] [IsLocalRing S] [IsNoetherianRing S]
    [Algebra R S] [IsLocalHom (algebraMap R S)] [Module.Flat R S]
    {zs : List S} (hz_mem : ∀ z ∈ zs, z ∈ IsLocalRing.maximalIdeal S)
    (hz_reg : RingTheory.Sequence.IsWeaklyRegular
      (S ⧸ (IsLocalRing.maximalIdeal R).map (algebraMap R S))
      (zs.map (Ideal.Quotient.mk ((IsLocalRing.maximalIdeal R).map (algebraMap R S))))) :
    Module.Flat R (S ⧸ Ideal.ofList zs) :=
  quotient_ofList_of_isWeaklyRegular_fiber_aux zs.length zs rfl hz_mem hz_reg

end FiberRegularQuotient

end Module.Flat

/-! ### Kunz's flat local base-change theorem for Hilbert–Kunz multiplicity -/

namespace Ideal

section KunzFlatBaseChange

variable {R S : Type*} [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
  [CommRing S] [IsLocalRing S] [IsNoetherianRing S]
  [Algebra R S] [IsLocalHom (algebraMap R S)] [Module.Flat R S]
  [IsRegularLocalRing (S ⧸ (IsLocalRing.maximalIdeal R).map (algebraMap R S))]

private lemma dim_eq_add_spanFinrank_fiber {dR dS : ℕ}
    (hdR : ringKrullDim R = dR) (hdS : ringKrullDim S = dS) :
    dS = dR + (IsLocalRing.maximalIdeal
      (S ⧸ (IsLocalRing.maximalIdeal R).map (algebraMap R S))).spanFinrank := by
  have hdim := TauCeti.ringKrullDim_eq_ringKrullDim_add_ringKrullDim_quotient_map_maximalIdeal R
    (S := S)
  rw [hdR, hdS, ← IsRegularLocalRing.spanFinrank_maximalIdeal
    (R := S ⧸ (IsLocalRing.maximalIdeal R).map (algebraMap R S))] at hdim
  exact_mod_cast hdim

private lemma ringKrullDim_eq_toNat_unbotD (A : Type*) [CommRing A] [IsLocalRing A]
    [IsNoetherianRing A] :
    ringKrullDim A = (((ringKrullDim A).unbotD 0).toNat : WithBot ℕ∞) := by
  have hheight : ringKrullDim A = ((IsLocalRing.maximalIdeal A).height : WithBot ℕ∞) :=
    (IsLocalRing.maximalIdeal_height_eq_ringKrullDim (R := A)).symm
  have hne : (IsLocalRing.maximalIdeal A).height ≠ ⊤ :=
    Ideal.height_ne_top (IsLocalRing.maximalIdeal.isMaximal A).ne_top
  rw [hheight, WithBot.unbotD_coe]
  exact congrArg WithBot.some (ENat.natCast_toNat hne).symm

private lemma isFiniteLength_quotient_maximalIdeal_bracketPow (A : Type*) [CommRing A]
    [IsLocalRing A] [IsNoetherianRing A] {q : ℕ} (hq : q ≠ 0) :
    IsFiniteLength A (A ⧸ (IsLocalRing.maximalIdeal A).bracketPow q) :=
  Ideal.isFiniteLength_quotient_of_isMaximal_radical _ (by
    rw [Ideal.radical_bracketPow _ hq, (IsLocalRing.maximalIdeal.isMaximal A).isPrime.radical]
    exact IsLocalRing.maximalIdeal.isMaximal A)

/-- **Kunz's exact colength formula under flat local base change with regular closed fiber**
(Kunz 1976, Proposition 3.9(b)): let `(R, 𝔪) → (S, 𝔫)` be a flat local homomorphism of Noetherian
local rings with regular closed fiber `F := S ⧸ 𝔪 S` and `[ExpChar R p]`. Then for every `e : ℕ`,
`Module.length S (S ⧸ 𝔫.bracketPow (p ^ e)) = ((p ^ e : ℕ) : ℕ∞) ^ 𝔪_F.spanFinrank *`
`Module.length R (R ⧸ 𝔪.bracketPow (p ^ e))`. -/
theorem length_quotient_bracketPow_of_flat_regularFiber
    (p : ℕ) [hchar : ExpChar R p] (e : ℕ) :
    Module.length S (S ⧸ (IsLocalRing.maximalIdeal S).bracketPow (p ^ e)) =
      ((p ^ e : ℕ) : ℕ∞) ^ (IsLocalRing.maximalIdeal
        (S ⧸ (IsLocalRing.maximalIdeal R).map (algebraMap R S))).spanFinrank *
        Module.length R (R ⧸ (IsLocalRing.maximalIdeal R).bracketPow (p ^ e)) := by
  set I : Ideal S := (IsLocalRing.maximalIdeal R).map (algebraMap R S)
  set F := S ⧸ I
  set π : S →+* F := Ideal.Quotient.mk I
  set df : ℕ := (IsLocalRing.maximalIdeal F).spanFinrank
  cases hchar with
  | zero =>
    rw [one_pow, Ideal.bracketPow_one, Ideal.bracketPow_one, Nat.cast_one, one_pow, one_mul,
      Ideal.length_quotient_eq_one, Ideal.length_quotient_eq_one]
  | prime hp =>
    have : Fact p.Prime := ⟨hp⟩
    have hpR : (p : R) = 0 := CharP.cast_eq_zero R p
    have hpS : (p : S) = 0 := by rw [← map_natCast (algebraMap R S), hpR, map_zero]
    have hpF : (p : F) = 0 := by rw [← map_natCast π, hpS, map_zero]
    have : CharP F p := (CharP.charP_iff_prime_eq_zero hp).mpr hpF
    have hq_ne : p ^ e ≠ 0 := pow_ne_zero e hp.ne_zero
    obtain ⟨x, hx_span, hx_reg, -⟩ :=
      IsRegularLocalRing.exists_isRegular_isListSystemOfParameters_maximalIdeal F
    choose y hy using fun i : Fin df ↦ Ideal.Quotient.mk_surjective (I := I) (x i)
    have : IsLocalHom π := IsLocalHom.of_surjective π Ideal.Quotient.mk_surjective
    have hy_max : ∀ i : Fin df, y i ∈ IsLocalRing.maximalIdeal S := fun i ↦ by
      rw [← IsLocalRing.maximalIdeal_comap π, Ideal.mem_comap, hy i, ← hx_span, Ideal.ofList_ofFn]
      exact Ideal.subset_span ⟨i, rfl⟩
    have hmaxS : IsLocalRing.maximalIdeal S = I ⊔ Ideal.span (Set.range y) := by
      refine le_antisymm ?_ (sup_le (IsLocalRing.map_maximalIdeal_le (algebraMap R S))
        (Ideal.span_le.mpr (by rintro _ ⟨i, rfl⟩; exact hy_max i)))
      intro s hs
      have hπs : π s ∈ (Ideal.span (Set.range y)).map π := by
        rw [Ideal.map_span, ← Set.range_comp, show π ∘ y = x from funext hy, ← Ideal.ofList_ofFn,
          hx_span, ← IsLocalRing.map_maximalIdeal_of_surjective π Ideal.Quotient.mk_surjective]
        exact Ideal.mem_map_of_mem π hs
      obtain ⟨t, ht, hts⟩ :=
        (Ideal.mem_map_iff_of_surjective π Ideal.Quotient.mk_surjective).mp hπs
      have hsub : s - t ∈ I := by
        rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, hts, sub_self]
      simpa using Submodule.add_mem_sup hsub ht
    let zs : List S := (List.ofFn y).map (· ^ (p ^ e))
    set K : Ideal S := Ideal.ofList zs
    have hK_eq : K = Ideal.span (Set.range fun i : Fin df ↦ y i ^ (p ^ e)) := by
      have hzs : zs = List.ofFn (fun i : Fin df ↦ y i ^ (p ^ e)) := by
        rw [show zs = (List.ofFn y).map (· ^ (p ^ e)) from rfl, List.map_ofFn]; rfl
      rw [show K = Ideal.ofList zs from rfl, hzs, Ideal.ofList_ofFn]
    have hbrS : (IsLocalRing.maximalIdeal S).bracketPow (p ^ e) =
        ((IsLocalRing.maximalIdeal R).bracketPow (p ^ e)).map (algebraMap R S) ⊔ K := by
      have hrange : (· ^ (p ^ e)) '' Set.range y = Set.range fun i : Fin df ↦ y i ^ (p ^ e) := by
        rw [← Set.range_comp]; rfl
      rw [hmaxS, Ideal.sup_bracketPow_pow hpS, ← Ideal.map_bracketPow_pow hpR (algebraMap R S),
        Ideal.span_bracketPow_pow hpS, hrange, hK_eq]
    have hzs_mem : ∀ z ∈ zs, z ∈ IsLocalRing.maximalIdeal S := by
      intro z hz
      obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hz
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hw
      exact Ideal.pow_mem_of_mem _ (hy_max i) (p ^ e) (Nat.pos_of_ne_zero hq_ne)
    have hzs_map : zs.map π = (List.ofFn x).map (· ^ (p ^ e)) := by
      simp only [zs, List.map_ofFn]
      congr 1; ext i; change π (y i ^ (p ^ e)) = x i ^ (p ^ e); rw [map_pow, hy i]
    have hzs_reg : RingTheory.Sequence.IsWeaklyRegular F (zs.map π) := by
      rw [hzs_map]
      exact (RingTheory.Sequence.isWeaklyRegular_map_pow_iff F (List.ofFn x) hq_ne).mpr
        hx_reg.toIsWeaklyRegular
    set B := S ⧸ K
    let qK : S →+* B := Ideal.Quotient.mk K
    have : Module.Flat R B := Module.Flat.quotient_ofList_of_isWeaklyRegular_fiber hzs_mem hzs_reg
    set J := (IsLocalRing.maximalIdeal R).bracketPow (p ^ e)
    have hJ_fin : IsFiniteLength R (R ⧸ J) :=
      isFiniteLength_quotient_maximalIdeal_bracketPow R hq_ne
    have hJ_map : J.map (algebraMap R B) = (J.map (algebraMap R S)).map qK := by
      rw [Ideal.map_map]; rfl
    have hI_map : (IsLocalRing.maximalIdeal R).map (algebraMap R B) = I.map qK := by
      rw [Ideal.map_map]; rfl
    have hK_map : K.map π = (IsLocalRing.maximalIdeal F).bracketPow (p ^ e) := by
      rw [← hx_span, Ideal.ofList_ofFn, Ideal.span_bracketPow_pow hpF, hK_eq, Ideal.map_span,
        ← Set.range_comp, ← Set.range_comp]
      congr 1; ext z
      simp only [Set.mem_range, Function.comp_apply, map_pow, show ∀ i, π (y i) = x i from hy]
      rfl
    have hLHS : Module.length S (S ⧸ (IsLocalRing.maximalIdeal S).bracketPow (p ^ e)) =
        Module.length B (B ⧸ J.map (algebraMap R B)) := by
      let e1 : (B ⧸ J.map (algebraMap R B)) ≃ₐ[S]
          (S ⧸ (IsLocalRing.maximalIdeal S).bracketPow (p ^ e)) :=
        (Ideal.quotientEquivAlgOfEq S hJ_map).trans <|
          (DoubleQuot.quotQuotEquivQuotSupₐ S K (J.map (algebraMap R S))).trans <|
            Ideal.quotientEquivAlgOfEq S (by rw [sup_comm, hbrS])
      rw [← e1.toLinearEquiv.length_eq,
        Module.length_eq_of_surjective (S := S) (R := B) Ideal.Quotient.mk_surjective]
    have hFib : Module.length B (B ⧸ (IsLocalRing.maximalIdeal R).map (algebraMap R B)) =
        ((p ^ e : ℕ) : ℕ∞) ^ df := by
      let e2 : (B ⧸ (IsLocalRing.maximalIdeal R).map (algebraMap R B)) ≃ₐ[S]
          (F ⧸ (IsLocalRing.maximalIdeal F).bracketPow (p ^ e)) :=
        (Ideal.quotientEquivAlgOfEq S hI_map).trans <|
          (DoubleQuot.quotQuotEquivCommₐ S K I).trans <| Ideal.quotientEquivAlgOfEq S hK_map
      rw [← Module.length_eq_of_surjective (S := S) (R := B) Ideal.Quotient.mk_surjective,
        e2.toLinearEquiv.length_eq,
        Module.length_eq_of_surjective (S := S) (R := F) Ideal.Quotient.mk_surjective,
        IsRegularLocalRing.length_quotient_maximalIdeal_bracketPow p e]
    rw [hLHS, IsLocalRing.length_quotient_map_of_flat (A := R) (B := B) hJ_fin, hFib]

/-- **Kunz's Hilbert–Kunz ratio invariance under flat local base change with regular closed
fiber** (Kunz 1976, Proposition 3.9(b)): for every `e : ℕ`,
`hilbertKunzRatio (maximalIdeal S) p dS e = hilbertKunzRatio (maximalIdeal R) p dR e`. -/
theorem hilbertKunzRatio_eq_of_flat_regularFiber
    (p : ℕ) [ExpChar R p] {dR dS : ℕ}
    (hdR : ringKrullDim R = dR) (hdS : ringKrullDim S = dS) (e : ℕ) :
    hilbertKunzRatio (IsLocalRing.maximalIdeal S) p dS e =
      hilbertKunzRatio (IsLocalRing.maximalIdeal R) p dR e := by
  rw [hilbertKunzRatio_def, hilbertKunzRatio_def,
    dim_eq_add_spanFinrank_fiber (R := R) (S := S) hdR hdS,
    length_quotient_bracketPow_of_flat_regularFiber (R := R) (S := S) p e]
  exact toNat_mul_pow_div_add (expChar_pow_pos R p e).ne' _

/-- **Kunz's Hilbert–Kunz multiplicity existence invariance under flat local base change with
regular closed fiber** (Kunz 1976, Proposition 3.9(b)). -/
theorem hasHilbertKunzMultiplicity_iff_of_flat_regularFiber
    (p : ℕ) [ExpChar R p] {dR dS : ℕ}
    (hdR : ringKrullDim R = dR) (hdS : ringKrullDim S = dS) (c : ℝ) :
    HasHilbertKunzMultiplicity (IsLocalRing.maximalIdeal S) p dS c ↔
      HasHilbertKunzMultiplicity (IsLocalRing.maximalIdeal R) p dR c := by
  have hfinR : ∀ e : ℕ, Module.length R (R ⧸ (IsLocalRing.maximalIdeal R).bracketPow (p ^ e)) ≠ ⊤ :=
    fun e ↦ Module.length_ne_top_iff.mpr
      (isFiniteLength_quotient_maximalIdeal_bracketPow R (expChar_pow_pos R p e).ne')
  have hfinS : ∀ e : ℕ, Module.length S (S ⧸ (IsLocalRing.maximalIdeal S).bracketPow (p ^ e)) ≠ ⊤ :=
    fun e ↦ Module.length_ne_top_iff.mpr
      (isFiniteLength_quotient_maximalIdeal_bracketPow S (expChar_pow_pos R p e).ne')
  have hratio : hilbertKunzRatio (IsLocalRing.maximalIdeal S) p dS =
      hilbertKunzRatio (IsLocalRing.maximalIdeal R) p dR :=
    funext fun e ↦ hilbertKunzRatio_eq_of_flat_regularFiber p hdR hdS e
  rw [hasHilbertKunzMultiplicity_iff, hasHilbertKunzMultiplicity_iff, hratio]
  exact ⟨fun h ↦ ⟨hfinR, h.2⟩, fun h ↦ ⟨hfinS, h.2⟩⟩

/-- **Kunz's Hilbert–Kunz multiplicity invariance under flat local base change with regular closed
fiber** (Kunz 1976, Proposition 3.9(b)). -/
theorem hilbertKunzMultiplicity_eq_of_flat_regularFiber
    (p : ℕ) [ExpChar R p] {dR dS : ℕ}
    (hdR : ringKrullDim R = dR) (hdS : ringKrullDim S = dS) :
    hilbertKunzMultiplicity (IsLocalRing.maximalIdeal S) p dS =
      hilbertKunzMultiplicity (IsLocalRing.maximalIdeal R) p dR := by
  rw [hilbertKunzMultiplicity_def, hilbertKunzMultiplicity_def,
    show hilbertKunzRatio (IsLocalRing.maximalIdeal S) p dS =
      hilbertKunzRatio (IsLocalRing.maximalIdeal R) p dR from
      funext fun e ↦ hilbertKunzRatio_eq_of_flat_regularFiber p hdR hdS e]

/-- `ringKrullDim`-packaged form of `PaperLib.Ideal.hilbertKunzRatio_eq_of_flat_regularFiber`. -/
theorem hilbertKunzRatio_ringKrullDim_eq_of_flat_regularFiber
    (p : ℕ) [ExpChar R p] (e : ℕ) :
    hilbertKunzRatio (IsLocalRing.maximalIdeal S) p ((ringKrullDim S).unbotD 0).toNat e =
      hilbertKunzRatio (IsLocalRing.maximalIdeal R) p ((ringKrullDim R).unbotD 0).toNat e :=
  hilbertKunzRatio_eq_of_flat_regularFiber p
    (ringKrullDim_eq_toNat_unbotD R) (ringKrullDim_eq_toNat_unbotD S) e

/-- `ringKrullDim`-packaged form of
`PaperLib.Ideal.hasHilbertKunzMultiplicity_iff_of_flat_regularFiber`. -/
theorem hasHilbertKunzMultiplicity_ringKrullDim_iff_of_flat_regularFiber
    (p : ℕ) [ExpChar R p] (c : ℝ) :
    HasHilbertKunzMultiplicity (IsLocalRing.maximalIdeal S) p
        ((ringKrullDim S).unbotD 0).toNat c ↔
      HasHilbertKunzMultiplicity (IsLocalRing.maximalIdeal R) p
        ((ringKrullDim R).unbotD 0).toNat c :=
  hasHilbertKunzMultiplicity_iff_of_flat_regularFiber p
    (ringKrullDim_eq_toNat_unbotD R) (ringKrullDim_eq_toNat_unbotD S) c

/-- `ringKrullDim`-packaged form of
`PaperLib.Ideal.hilbertKunzMultiplicity_eq_of_flat_regularFiber`. -/
theorem hilbertKunzMultiplicity_ringKrullDim_eq_of_flat_regularFiber
    (p : ℕ) [ExpChar R p] :
    hilbertKunzMultiplicity (IsLocalRing.maximalIdeal S) p ((ringKrullDim S).unbotD 0).toNat =
      hilbertKunzMultiplicity (IsLocalRing.maximalIdeal R) p ((ringKrullDim R).unbotD 0).toNat :=
  hilbertKunzMultiplicity_eq_of_flat_regularFiber p
    (ringKrullDim_eq_toNat_unbotD R) (ringKrullDim_eq_toNat_unbotD S)

end KunzFlatBaseChange

end Ideal

/-! ### Polynomial-extension invariance for Hilbert–Kunz multiplicity and $F$-signature -/

section MvPolynomialIdeals

variable {R σ : Type*} [CommRing R]

private lemma coeff_eq_zero_of_mem_span_X_pow_range {q : ℕ} {f : MvPolynomial σ R}
    (hf : f ∈ Ideal.span (Set.range fun i : σ ↦ (MvPolynomial.X i : MvPolynomial σ R) ^ q)) :
    ∀ {d : σ →₀ ℕ}, (∀ i : σ, d i < q) → f.coeff d = 0 := by
  induction hf using Submodule.span_induction with
  | mem g hg =>
    rcases hg with ⟨i, rfl⟩
    intro d hd
    classical
    rw [MvPolynomial.coeff_X_pow]
    split_ifs with heq
    · exfalso
      have hdi : d i = q := by rw [← heq, Finsupp.single_eq_same]
      exact (hd i).ne hdi
    · rfl
  | zero => intro _ _; simp
  | add g₁ g₂ _ _ ih₁ ih₂ => intro _ hd; simp [ih₁ hd, ih₂ hd]
  | smul r g _ ih =>
    intro d hd
    rw [smul_eq_mul]
    classical
    rw [MvPolynomial.coeff_mul]
    refine Finset.sum_eq_zero fun uv huv ↦ ?_
    rw [Finset.mem_antidiagonal] at huv
    have hlt : ∀ i : σ, uv.2 i < q := fun i ↦ by
      have : uv.1 i + uv.2 i = d i := DFunLike.congr_fun huv i
      have := hd i; omega
    rw [ih hlt, mul_zero]

namespace Ideal

/-- Coefficient characterization of `I.map MvPolynomial.C ⊔ Ideal.span (Set.range (X · ^ q))`
on `MvPolynomial σ R`: a polynomial lies in this ideal if and only if every coefficient at a
multi-index `d` with all entries strictly less than `q` belongs to `I`. -/
theorem mem_map_C_sup_span_X_pow_iff (I : Ideal R) (q : ℕ) (f : MvPolynomial σ R) :
    f ∈ I.map (MvPolynomial.C : R →+* MvPolynomial σ R) ⊔
        Ideal.span (Set.range fun i : σ ↦ (MvPolynomial.X i : MvPolynomial σ R) ^ q) ↔
      ∀ d : σ →₀ ℕ, (∀ i : σ, d i < q) → f.coeff d ∈ I := by
  classical
  constructor
  · intro hf d hd
    rcases Submodule.mem_sup.mp hf with ⟨f₁, hf₁, f₂, hf₂, rfl⟩
    simpa [coeff_eq_zero_of_mem_span_X_pow_range hf₂ hd] using (MvPolynomial.mem_map_C_iff.mp hf₁) d
  · intro h
    rw [f.as_sum]
    refine Ideal.sum_mem _ fun d _ ↦ ?_
    by_cases hd : ∀ i : σ, d i < q
    · refine Ideal.mem_sup_left (MvPolynomial.mem_map_C_iff.mpr fun e ↦ ?_)
      rw [MvPolynomial.coeff_monomial]
      split_ifs with he
      · exact h d hd
      · exact I.zero_mem
    · push Not at hd
      obtain ⟨i, hi⟩ := hd
      refine Ideal.mem_sup_right ?_
      have hadd : d - Finsupp.single i q + Finsupp.single i q = d := by
        ext j
        by_cases hj : j = i
        · subst hj; simp [Nat.sub_add_cancel hi]
        · rw [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_eq_of_ne' (Ne.symm hj),
            tsub_zero, add_zero]
      have hdecomp : MvPolynomial.monomial d (f.coeff d) =
          MvPolynomial.monomial (d - Finsupp.single i q) (f.coeff d) *
            (MvPolynomial.X i : MvPolynomial σ R) ^ q := by
        rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial_mul_monomial, mul_one, hadd]
      rw [hdecomp]
      exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨i, rfl⟩)

/-- Constant-coefficient characterization of `I.map MvPolynomial.C ⊔ Ideal.span (Set.range X)`:
`f` lies in this ideal if and only if `MvPolynomial.constantCoeff f ∈ I`. -/
theorem mem_map_C_sup_span_X_iff (I : Ideal R) (f : MvPolynomial σ R) :
    f ∈ I.map (MvPolynomial.C : R →+* MvPolynomial σ R) ⊔
        Ideal.span (Set.range (MvPolynomial.X : σ → MvPolynomial σ R)) ↔
      MvPolynomial.constantCoeff f ∈ I := by
  have h1 : (Set.range (MvPolynomial.X : σ → MvPolynomial σ R)) =
      Set.range fun i : σ ↦ (MvPolynomial.X i : MvPolynomial σ R) ^ 1 := by simp only [pow_one]
  rw [h1, mem_map_C_sup_span_X_pow_iff]
  exact ⟨fun h ↦ h 0 (fun _ ↦ Nat.zero_lt_one), fun h d hd ↦ by
    have hd0 : d = 0 := by ext i; exact Nat.lt_one_iff.mp (hd i)
    rwa [hd0]⟩

/-- When `I : Ideal R` is maximal, `I.map MvPolynomial.C ⊔ Ideal.span (Set.range MvPolynomial.X)`
is a maximal ideal of `MvPolynomial σ R`. -/
theorem isMaximal_map_C_sup_span_X {I : Ideal R} [I.IsMaximal] :
    (I.map (MvPolynomial.C : R →+* MvPolynomial σ R) ⊔
      Ideal.span (Set.range (MvPolynomial.X : σ → MvPolynomial σ R))).IsMaximal := by
  let φ : MvPolynomial σ R →+* R ⧸ I := (Ideal.Quotient.mk I).comp MvPolynomial.constantCoeff
  have hker : RingHom.ker φ =
      I.map (MvPolynomial.C : R →+* MvPolynomial σ R) ⊔
        Ideal.span (Set.range (MvPolynomial.X : σ → MvPolynomial σ R)) := by
    ext f
    rw [RingHom.mem_ker, RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem,
      mem_map_C_sup_span_X_iff]
  have hsurj : Function.Surjective φ :=
    Ideal.Quotient.mk_surjective.comp fun r ↦ ⟨MvPolynomial.C r, MvPolynomial.constantCoeff_C σ r⟩
  let _ := Ideal.Quotient.field I
  rw [← hker, Ideal.Quotient.maximal_ideal_iff_isField_quotient]
  exact (RingHom.quotientKerEquivOfSurjective hsurj).toMulEquiv.isField (Field.toIsField (R ⧸ I))

/-- Bracket powers on `MvPolynomial σ R` for any ideal `I : Ideal R` and `[ExpChar R p]`. -/
theorem bracketPow_mvPolynomial_maximalIdeal (p : ℕ) [hchar : ExpChar R p] (σ : Type*)
    (I : Ideal R) (e : ℕ) :
    (I.map (MvPolynomial.C : R →+* MvPolynomial σ R) ⊔
        Ideal.span (Set.range (MvPolynomial.X : σ → MvPolynomial σ R))).bracketPow (p ^ e) =
      (I.bracketPow (p ^ e)).map MvPolynomial.C ⊔
        Ideal.span (Set.range fun i : σ ↦ (MvPolynomial.X i : MvPolynomial σ R) ^ (p ^ e)) := by
  cases hchar with
  | zero => simp only [one_pow, pow_one, Ideal.bracketPow_one]
  | prime hp =>
    have : Fact p.Prime := ⟨hp⟩
    have hpR : (p : R) = 0 := CharP.cast_eq_zero R p
    have hpA : (p : MvPolynomial σ R) = 0 := by rw [← map_natCast MvPolynomial.C, hpR, map_zero]
    rw [Ideal.sup_bracketPow_pow hpA, ← Ideal.map_bracketPow_pow hpR MvPolynomial.C,
      Ideal.span_bracketPow_pow hpA, ← Set.range_comp]
    rfl

/-- **Frobenius splitting ideal under adjoining polynomial variables**: for any commutative ring `R`
with `[ExpChar R p]`, any index type `σ`, any ideal `I : Ideal R`, and any `e : ℕ`,
`frobeniusSplittingIdeal (I.map C ⊔ span (range X)) p e =`
`(frobeniusSplittingIdeal I p e).map C ⊔ span (range (X · ^ (p ^ e)))`. -/
theorem frobeniusSplittingIdeal_mvPolynomial_maximalIdeal (p : ℕ) [ExpChar R p] (σ : Type*)
    (I : Ideal R) (e : ℕ) :
    frobeniusSplittingIdeal
        (I.map (MvPolynomial.C : R →+* MvPolynomial σ R) ⊔
          Ideal.span (Set.range (MvPolynomial.X : σ → MvPolynomial σ R))) p e =
      (frobeniusSplittingIdeal I p e).map MvPolynomial.C ⊔
        Ideal.span (Set.range fun i : σ ↦ (MvPolynomial.X i : MvPolynomial σ R) ^ (p ^ e)) := by
  classical
  set A := MvPolynomial σ R
  set J : Ideal A := I.map MvPolynomial.C ⊔ Ideal.span (Set.range (MvPolynomial.X : σ → A))
  set q : ℕ := p ^ e
  have hqpos : 0 < q := expChar_pow_pos R p e
  refine le_antisymm ?_ (sup_le ?_ ?_)
  · intro f hf
    rw [mem_map_C_sup_span_X_pow_iff]
    intro d hd
    rw [mem_frobeniusSplittingIdeal_iff]
    intro φ hφ
    let modF : (σ →₀ ℕ) → (σ →₀ ℕ) := fun β ↦ β.mapRange (· % q) (Nat.zero_mod q)
    let divF : (σ →₀ ℕ) → (σ →₀ ℕ) := fun β ↦ β.mapRange (· / q) (Nat.zero_div q)
    let term : (σ →₀ ℕ) → R → A := fun β c ↦
      if modF β = d then MvPolynomial.monomial (divF β) (φ c) else 0
    have hterm0 : ∀ β, term β 0 = 0 := fun β ↦ by simp [term]
    let ψ : A →+ A :=
      { toFun := fun g ↦ (AddMonoidAlgebra.coeff g).sum term
        map_zero' := by simp [Finsupp.sum_zero_index]
        map_add' := fun g₁ g₂ ↦ by
          rw [AddMonoidAlgebra.coeff_add]
          exact Finsupp.sum_add_index' hterm0 fun β c₁ c₂ ↦ by
            by_cases h : modF β = d <;> simp [term, h, map_add] }
    have hψ_mon : ∀ β c, ψ (MvPolynomial.monomial β c) = term β c := fun β c ↦ by
      change (AddMonoidAlgebra.coeff (MvPolynomial.monomial β c)).sum term = term β c
      have hsingle : AddMonoidAlgebra.coeff (MvPolynomial.monomial β c) = Finsupp.single β c := by
        ext α; simp [MvPolynomial.coeff_monomial, Finsupp.single_apply]
      rw [hsingle, Finsupp.sum_single_index (hterm0 β)]
    have hψ_lin : ∀ a y : A, ψ (a ^ q * y) = a * ψ y := fun a ↦ by
      induction a using MvPolynomial.induction_on' with
      | add a₁ a₂ ih₁ ih₂ =>
        intro y
        rw [add_pow_expChar_pow a₁ a₂ p e, add_mul, map_add, ih₁ y, ih₂ y, add_mul]
      | monomial γ u =>
        intro y
        induction y using MvPolynomial.induction_on' with
        | add y₁ y₂ ih₁ ih₂ => rw [mul_add, map_add, ih₁, ih₂, map_add, mul_add]
        | monomial β v =>
          rw [MvPolynomial.monomial_pow, MvPolynomial.monomial_mul_monomial, hψ_mon, hψ_mon]
          have hmod : modF (q • γ + β) = modF β := by
            ext i
            simp only [modF, Finsupp.mapRange_apply, Finsupp.add_apply, Finsupp.smul_apply,
              smul_eq_mul, Nat.mul_add_mod]
          by_cases h : modF β = d
          · have hdiv : divF (q • γ + β) = γ + divF β := by
              ext i
              simp only [divF, Finsupp.mapRange_apply, Finsupp.add_apply, Finsupp.smul_apply,
                smul_eq_mul, Nat.mul_add_div hqpos]
            simp only [term, hmod, h, ↓reduceIte, hdiv]
            rw [hφ, MvPolynomial.monomial_mul_monomial]
          · simp only [term, hmod, h, ↓reduceIte, mul_zero]
    have hmemJ : MvPolynomial.constantCoeff (ψ f) ∈ I :=
      (mem_map_C_sup_span_X_iff I (ψ f)).mp (hf ψ hψ_lin)
    have hterm_ne : ∀ β, β ≠ d → (term β (f.coeff β)).coeff 0 = 0 := fun β hβd ↦ by
      by_cases hmod : modF β = d
      · have hdiv_ne : divF β ≠ 0 := fun h0 ↦ hβd <| by
          ext i
          have hi_div : β i / q = 0 := by simpa [divF] using DFunLike.congr_fun h0 i
          have hi_mod : β i % q = d i := by simpa [modF] using DFunLike.congr_fun hmod i
          calc β i = q * (β i / q) + β i % q := (Nat.div_add_mod (β i) q).symm
            _ = d i := by rw [hi_div, hi_mod, mul_zero, zero_add]
        simp [term, hmod, MvPolynomial.coeff_monomial, hdiv_ne]
      · simp [term, hmod]
    have hconst : MvPolynomial.constantCoeff (ψ f) = φ (f.coeff d) := by
      change ((AddMonoidAlgebra.coeff f).sum term).coeff 0 = φ (f.coeff d)
      rw [MvPolynomial.sum_def, MvPolynomial.coeff_sum]
      by_cases hd_supp : d ∈ f.support
      · rw [Finset.sum_eq_single d (fun β _ hβd ↦ hterm_ne β hβd) (fun h ↦ absurd hd_supp h)]
        have hmod_d : modF d = d := by
          ext i; simp only [modF, Finsupp.mapRange_apply, Nat.mod_eq_of_lt (hd i)]
        have hdiv_d : divF d = 0 := by
          ext i; simp only [divF, Finsupp.mapRange_apply, Finsupp.zero_apply,
            Nat.div_eq_of_lt (hd i)]
        simp [term, hmod_d, hdiv_d]
      · rw [MvPolynomial.notMem_support_iff.mp hd_supp, map_zero]
        exact Finset.sum_eq_zero fun β hβ ↦ hterm_ne β (fun h ↦ hd_supp (h ▸ hβ))
    rwa [← hconst]
  · rw [Ideal.map_le_iff_le_comap]
    intro x hx
    rw [Ideal.mem_comap, mem_frobeniusSplittingIdeal_iff]
    intro ψ hψ
    rw [mem_map_C_sup_span_X_iff]
    let φ : R →+ R :=
      MvPolynomial.constantCoeff.toAddMonoidHom.comp (ψ.comp MvPolynomial.C.toAddMonoidHom)
    exact hx φ fun a y ↦ by
      change MvPolynomial.constantCoeff (ψ (MvPolynomial.C (a ^ q * y))) =
        a * MvPolynomial.constantCoeff (ψ (MvPolynomial.C y))
      rw [map_mul, map_pow, hψ, map_mul, MvPolynomial.constantCoeff_C]
  · rw [Ideal.span_le]
    rintro _ ⟨i, rfl⟩
    exact bracketPow_le_frobeniusSplittingIdeal J p e
      (Ideal.pow_mem_bracketPow
        (Ideal.mem_sup_right (Ideal.subset_span (Set.mem_range.mpr ⟨i, rfl⟩))) q)

end Ideal

end MvPolynomialIdeals

/-! ### Exact quotient length and invariance on `MvPolynomial (Fin n) R` -/

section MvPolynomialLength

private lemma length_quotient_pow_smul_of_isSMulRegular {R M : Type*} [CommRing R]
    [AddCommGroup M] [Module R M] {x : R} (hx : IsSMulRegular M x) (q : ℕ) :
    Module.length R (M ⧸ ((x ^ q) • ⊤ : Submodule R M)) =
      (q : ℕ∞) * Module.length R (M ⧸ (x • ⊤ : Submodule R M)) := by
  rw [← TauCeti.range_lsmul_eq_smul_top, ← TauCeti.range_lsmul_eq_smul_top]
  induction q with
  | zero =>
    have htop : LinearMap.range (LinearMap.lsmul R M (x ^ 0)) = ⊤ := by
      rw [TauCeti.range_lsmul_eq_smul_top, pow_zero, one_smul]
    have : Subsingleton (M ⧸ LinearMap.range (LinearMap.lsmul R M (x ^ 0))) :=
      Submodule.Quotient.subsingleton_iff.mpr htop
    simp
  | succ q ih =>
    have hcomp : LinearMap.lsmul R M (x ^ (q + 1)) =
        LinearMap.lsmul R M x ∘ₗ LinearMap.lsmul R M (x ^ q) := by
      ext m
      rw [LinearMap.comp_apply, LinearMap.lsmul_apply, LinearMap.lsmul_apply,
        LinearMap.lsmul_apply, ← mul_smul, ← pow_succ']
    have hx_inj : Function.Injective (LinearMap.lsmul R M x) := hx
    rw [hcomp, TauCeti.length_quotient_range_comp hx_inj, ih, Nat.cast_add, Nat.cast_one, add_mul,
      one_mul, add_comm]

private lemma length_quotient_polynomial_span_X_pow (Q : Type*) [CommRing Q] (q : ℕ) :
    Module.length Q[X] (Q[X] ⧸ Ideal.span {(Polynomial.X : Q[X]) ^ q}) =
      (q : ℕ∞) * Module.length Q Q := by
  have hX_reg : IsSMulRegular Q[X] (Polynomial.X : Q[X]) := fun f g hfg ↦ by
    ext k
    simpa only [smul_eq_mul, Polynomial.coeff_X_mul] using
      congrArg (fun p : Q[X] ↦ p.coeff (k + 1)) hfg
  have hspan : ∀ k : ℕ, (Ideal.span {(Polynomial.X : Q[X]) ^ k} : Submodule Q[X] Q[X]) =
      (Polynomial.X : Q[X]) ^ k • ⊤ := fun k ↦ by
    rw [← Submodule.ideal_span_singleton_smul, smul_eq_mul, Ideal.mul_top]
  have e_q : (Q[X] ⧸ Ideal.span {(Polynomial.X : Q[X]) ^ q}) ≃ₗ[Q[X]]
      (Q[X] ⧸ ((Polynomial.X : Q[X]) ^ q • ⊤ : Submodule Q[X] Q[X])) :=
    Submodule.quotEquivOfEq _ _ (hspan q)
  have e_1 : (Q[X] ⧸ Ideal.span {(Polynomial.X : Q[X])}) ≃ₗ[Q[X]]
      (Q[X] ⧸ ((Polynomial.X : Q[X]) • ⊤ : Submodule Q[X] Q[X])) :=
    Submodule.quotEquivOfEq _ _ (by simpa only [pow_one] using hspan 1)
  have heval_ker : RingHom.ker (Polynomial.evalRingHom (0 : Q)) =
      Ideal.span {(Polynomial.X : Q[X])} := by
    ext f
    rw [RingHom.mem_ker, Polynomial.coe_evalRingHom, Ideal.mem_span_singleton,
      Polynomial.X_dvd_iff, Polynomial.coeff_zero_eq_eval_zero]
  have : RingHomSurjective (Polynomial.evalRingHom (0 : Q)) :=
    ⟨fun r ↦ ⟨Polynomial.C r, Polynomial.eval_C⟩⟩
  let fX : (Q[X] ⧸ Ideal.span {(Polynomial.X : Q[X])}) →ₛₗ[Polynomial.evalRingHom (0 : Q)] Q :=
    { toFun := Ideal.Quotient.lift (Ideal.span {(Polynomial.X : Q[X])})
        (Polynomial.evalRingHom (0 : Q)) (fun f hf ↦ by rwa [← heval_ker] at hf)
      map_add' := map_add _
      map_smul' := fun r x ↦ by
        obtain ⟨g, rfl⟩ := Ideal.Quotient.mk_surjective x; exact Polynomial.eval_mul }
  have hfX_bij : Function.Bijective fX := by
    refine ⟨fun x y hxy ↦ ?_, fun r ↦ ⟨Ideal.Quotient.mk _ (Polynomial.C r), Polynomial.eval_C⟩⟩
    obtain ⟨g₁, rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨g₂, rfl⟩ := Ideal.Quotient.mk_surjective y
    rw [Ideal.Quotient.eq, ← heval_ker, RingHom.mem_ker, map_sub, sub_eq_zero]; exact hxy
  rw [e_q.length_eq, length_quotient_pow_smul_of_isSMulRegular hX_reg q, ← e_1.length_eq,
    LinearMap.length_eq_of_bijective fX hfX_bij]

private lemma length_quotient_polynomial_map_C_sup_span_X_pow {B : Type*} [CommRing B]
    (L : Ideal B) (q : ℕ) :
    Module.length B[X]
        (B[X] ⧸ (L.map Polynomial.C ⊔ Ideal.span {(Polynomial.X : B[X]) ^ q})) =
      (q : ℕ∞) * Module.length B (B ⧸ L) := by
  let φ : B[X] →+* (B ⧸ L)[X] := Polynomial.mapRingHom (Ideal.Quotient.mk L)
  have hφ_surj : Function.Surjective φ := Polynomial.map_surjective _ Ideal.Quotient.mk_surjective
  have : RingHomSurjective φ := ⟨hφ_surj⟩
  have hker_φ : RingHom.ker φ = L.map Polynomial.C := by
    rw [Polynomial.ker_mapRingHom, Ideal.mk_ker]
  let ψ : B[X] →+* (B ⧸ L)[X] ⧸ Ideal.span {(Polynomial.X : (B ⧸ L)[X]) ^ q} :=
    (Ideal.Quotient.mk _).comp φ
  have hψ_surj : Function.Surjective ψ := Ideal.Quotient.mk_surjective.comp hφ_surj
  have hker_ψ : RingHom.ker ψ = L.map Polynomial.C ⊔ Ideal.span {(Polynomial.X : B[X]) ^ q} := by
    refine le_antisymm ?_ (sup_le ?_ ?_)
    · intro f hf
      rw [RingHom.mem_ker, RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem,
        Ideal.mem_span_singleton] at hf
      obtain ⟨g, hg⟩ := hf
      obtain ⟨h, rfl⟩ := hφ_surj g
      have hsub : f - (Polynomial.X : B[X]) ^ q * h ∈ RingHom.ker φ := by
        rw [RingHom.mem_ker, map_sub, map_mul, map_pow,
          show φ Polynomial.X = Polynomial.X from Polynomial.map_X _, hg, sub_self]
      rw [hker_φ] at hsub
      simpa using Submodule.add_mem_sup hsub
        (Ideal.mul_mem_right h _ (Ideal.mem_span_singleton_self ((Polynomial.X : B[X]) ^ q)))
    · rw [← hker_φ]; intro f hf
      rw [RingHom.mem_ker, RingHom.comp_apply, RingHom.mem_ker.mp hf, map_zero]
    · rw [Ideal.span_singleton_le_iff_mem, RingHom.mem_ker, RingHom.comp_apply, map_pow,
        show φ Polynomial.X = Polynomial.X from Polynomial.map_X _, Ideal.Quotient.eq_zero_iff_mem]
      exact Ideal.mem_span_singleton_self _
  let f : (B[X] ⧸ (L.map Polynomial.C ⊔ Ideal.span {(Polynomial.X : B[X]) ^ q})) →ₛₗ[φ]
      ((B ⧸ L)[X] ⧸ Ideal.span {(Polynomial.X : (B ⧸ L)[X]) ^ q}) :=
    { toFun := Ideal.Quotient.lift _ ψ (fun x hx ↦ by rwa [← hker_ψ] at hx)
      map_add' := map_add _
      map_smul' := fun r x ↦ by
        obtain ⟨g, rfl⟩ := Ideal.Quotient.mk_surjective x
        change ψ (r * g) = φ r • ψ g; rw [map_mul]; rfl }
  have hf_bij : Function.Bijective f := by
    refine ⟨fun x y hxy ↦ ?_, fun z ↦ by
      obtain ⟨g, rfl⟩ := hψ_surj z; exact ⟨Ideal.Quotient.mk _ g, rfl⟩⟩
    obtain ⟨g₁, rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨g₂, rfl⟩ := Ideal.Quotient.mk_surjective y
    rw [Ideal.Quotient.eq, ← hker_ψ, RingHom.mem_ker, map_sub, sub_eq_zero]; exact hxy
  rw [LinearMap.length_eq_of_bijective f hf_bij, length_quotient_polynomial_span_X_pow (B ⧸ L) q,
    Module.length_eq_of_surjective (S := B) (R := B ⧸ L) Ideal.Quotient.mk_surjective]

namespace Ideal

/-- **Exact quotient length for `MvPolynomial (Fin n) R`**: for any commutative ring `R`,
any ideal `I : Ideal R`, and any `n, q : ℕ`,
`Module.length (MvPolynomial (Fin n) R) (MvPolynomial (Fin n) R ⧸ (I.map C ⊔ span (X · ^ q)))`
equals `(q : ℕ∞) ^ n * Module.length R (R ⧸ I)`. -/
theorem length_quotient_map_C_sup_span_X_pow {R : Type*} [CommRing R] (n : ℕ) (I : Ideal R)
    (q : ℕ) :
    Module.length (MvPolynomial (Fin n) R)
        (MvPolynomial (Fin n) R ⧸
          (I.map (MvPolynomial.C : R →+* MvPolynomial (Fin n) R) ⊔
            Ideal.span (Set.range fun i : Fin n ↦
              (MvPolynomial.X i : MvPolynomial (Fin n) R) ^ q))) =
      (q : ℕ∞) ^ n * Module.length R (R ⧸ I) := by
  induction n with
  | zero =>
    let e : MvPolynomial (Fin 0) R ≃+* R := MvPolynomial.isEmptyRingEquiv R (Fin 0)
    have hmap : (I.map (MvPolynomial.C : R →+* MvPolynomial (Fin 0) R) ⊔
        Ideal.span (Set.range fun i : Fin 0 ↦
          (MvPolynomial.X i : MvPolynomial (Fin 0) R) ^ q)).map (e : _ →+* R) = I := by
      have hempty : (Set.range fun i : Fin 0 ↦
          (MvPolynomial.X i : MvPolynomial (Fin 0) R) ^ q) = ∅ := Set.range_eq_empty _
      rw [hempty, Ideal.span_empty, sup_bot_eq, Ideal.map_map,
        show (e : MvPolynomial (Fin 0) R →+* R).comp MvPolynomial.C = RingHom.id R from
          RingHom.ext fun r ↦ by simp [e], Ideal.map_id]
    rw [← Ideal.length_quotient_map_equiv e, hmap, pow_zero, one_mul]
  | succ n ih =>
    let e : MvPolynomial (Fin (n + 1)) R ≃+* (MvPolynomial (Fin n) R)[X] :=
      (MvPolynomial.finSuccEquiv R n).toRingEquiv
    let ef : MvPolynomial (Fin (n + 1)) R →+* (MvPolynomial (Fin n) R)[X] := e
    set L : Ideal (MvPolynomial (Fin n) R) :=
      I.map MvPolynomial.C ⊔
        Ideal.span (Set.range fun i : Fin n ↦ (MvPolynomial.X i : MvPolynomial (Fin n) R) ^ q)
    have hX0 : ef (MvPolynomial.X 0) = Polynomial.X := MvPolynomial.finSuccEquiv_X_zero
    have hXsucc : ∀ j : Fin n, ef (MvPolynomial.X j.succ) = Polynomial.C (MvPolynomial.X j) :=
      fun j ↦ MvPolynomial.finSuccEquiv_X_succ
    have hC : ef.comp MvPolynomial.C = Polynomial.C.comp MvPolynomial.C :=
      RingHom.ext fun r ↦ (MvPolynomial.finSuccEquiv R n).commutes r
    have hmap : (I.map (MvPolynomial.C : R →+* MvPolynomial (Fin (n + 1)) R) ⊔
        Ideal.span (Set.range fun i : Fin (n + 1) ↦
          (MvPolynomial.X i : MvPolynomial (Fin (n + 1)) R) ^ q)).map ef =
        L.map Polynomial.C ⊔ Ideal.span {(Polynomial.X : (MvPolynomial (Fin n) R)[X]) ^ q} := by
      rw [Ideal.map_sup, Ideal.map_map, hC, ← Ideal.map_map, Ideal.map_span,
        show L.map Polynomial.C = (I.map MvPolynomial.C).map Polynomial.C ⊔
          (Ideal.span (Set.range fun i : Fin n ↦
            (MvPolynomial.X i : MvPolynomial (Fin n) R) ^ q)).map Polynomial.C from
          Ideal.map_sup _ _ _, sup_assoc]
      congr 1
      rw [Ideal.map_span]
      refine le_antisymm (Ideal.span_le.mpr ?_) (sup_le (Ideal.span_le.mpr ?_) ?_)
      · rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
        refine Fin.cases ?_ ?_ i
        · rw [map_pow, hX0]; exact Ideal.mem_sup_right (Ideal.mem_span_singleton_self _)
        · intro j
          refine Ideal.mem_sup_left (Ideal.subset_span ⟨MvPolynomial.X j ^ q, ⟨j, rfl⟩, ?_⟩)
          rw [map_pow, map_pow, hXsucc j]
      · rintro _ ⟨_, ⟨j, rfl⟩, rfl⟩
        refine Ideal.subset_span ⟨MvPolynomial.X j.succ ^ q, ⟨j.succ, rfl⟩, ?_⟩
        rw [map_pow, map_pow, hXsucc j]
      · rw [Ideal.span_singleton_le_iff_mem]
        exact Ideal.subset_span ⟨MvPolynomial.X 0 ^ q, ⟨0, rfl⟩, by rw [map_pow, hX0]⟩
    rw [← Ideal.length_quotient_map_equiv e]
    change Module.length (MvPolynomial (Fin n) R)[X] (_ ⧸ Ideal.map ef _) = _
    rw [hmap, length_quotient_polynomial_map_C_sup_span_X_pow L q, ih, ← mul_assoc, ← pow_succ']

section MvPolynomialHilbertKunz

variable {R : Type*} [CommRing R] (p : ℕ) [ExpChar R p] (n d : ℕ) (I : Ideal R)

/-- **Polynomial-extension invariance of Hilbert–Kunz ratios**: adjoining `n` variables to any
commutative ring `R` of exponential characteristic `p` preserves every `e`-th Hilbert–Kunz ratio
(shifting the dimension from `d` to `d + n`). -/
theorem hilbertKunzRatio_mvPolynomial_maximalIdeal (e : ℕ) :
    hilbertKunzRatio
        (I.map (MvPolynomial.C : R →+* MvPolynomial (Fin n) R) ⊔
          Ideal.span (Set.range (MvPolynomial.X : Fin n → MvPolynomial (Fin n) R)))
        p (d + n) e =
      hilbertKunzRatio I p d e := by
  rw [hilbertKunzRatio_def, hilbertKunzRatio_def,
    bracketPow_mvPolynomial_maximalIdeal p (Fin n) I e, length_quotient_map_C_sup_span_X_pow]
  exact toNat_mul_pow_div_add (expChar_pow_pos R p e).ne' _

/-- **Polynomial-extension invariance of `PaperLib.Ideal.HasHilbertKunzMultiplicity`**: for any
commutative ring `R` with `[ExpChar R p]` and any ideal `I : Ideal R`, adjoining `n` indeterminates
preserves existence and value of the Hilbert–Kunz multiplicity. -/
theorem hasHilbertKunzMultiplicity_mvPolynomial_maximalIdeal_iff (c : ℝ) :
    HasHilbertKunzMultiplicity
        (I.map (MvPolynomial.C : R →+* MvPolynomial (Fin n) R) ⊔
          Ideal.span (Set.range (MvPolynomial.X : Fin n → MvPolynomial (Fin n) R)))
        p (d + n) c ↔
      HasHilbertKunzMultiplicity I p d c := by
  have hfin : ∀ e : ℕ, Module.length (MvPolynomial (Fin n) R)
      (MvPolynomial (Fin n) R ⧸
        (I.map MvPolynomial.C ⊔ Ideal.span (Set.range MvPolynomial.X)).bracketPow (p ^ e)) ≠ ⊤ ↔
      Module.length R (R ⧸ I.bracketPow (p ^ e)) ≠ ⊤ := fun e ↦ by
    rw [bracketPow_mvPolynomial_maximalIdeal p (Fin n) I e,
      length_quotient_map_C_sup_span_X_pow, ← Nat.cast_pow]
    exact natCast_mul_ne_top_iff (pow_ne_zero n (expChar_pow_pos R p e).ne') _
  have hratio : hilbertKunzRatio
      (I.map (MvPolynomial.C : R →+* MvPolynomial (Fin n) R) ⊔
        Ideal.span (Set.range (MvPolynomial.X : Fin n → MvPolynomial (Fin n) R))) p (d + n) =
      hilbertKunzRatio I p d :=
    funext fun e ↦ hilbertKunzRatio_mvPolynomial_maximalIdeal p n d I e
  simp only [hasHilbertKunzMultiplicity_iff, hfin, hratio]

/-- **Polynomial-extension invariance of `PaperLib.Ideal.hilbertKunzMultiplicity`**. -/
theorem hilbertKunzMultiplicity_mvPolynomial_maximalIdeal :
    hilbertKunzMultiplicity
        (I.map (MvPolynomial.C : R →+* MvPolynomial (Fin n) R) ⊔
          Ideal.span (Set.range (MvPolynomial.X : Fin n → MvPolynomial (Fin n) R)))
        p (d + n) =
      hilbertKunzMultiplicity I p d := by
  rw [hilbertKunzMultiplicity_def, hilbertKunzMultiplicity_def,
    show hilbertKunzRatio
      (I.map (MvPolynomial.C : R →+* MvPolynomial (Fin n) R) ⊔
        Ideal.span (Set.range (MvPolynomial.X : Fin n → MvPolynomial (Fin n) R))) p (d + n) =
      hilbertKunzRatio I p d from
      funext fun e ↦ hilbertKunzRatio_mvPolynomial_maximalIdeal p n d I e]

end MvPolynomialHilbertKunz

end Ideal

namespace Ring

section MvPolynomialFSignature

variable {R : Type*} [CommRing R] (p : ℕ) [ExpChar R p] (n d : ℕ) (I : Ideal R)

/-- **Polynomial-extension invariance of $F$-signature ratios**: adjoining `n` variables to any
commutative ring `R` of exponential characteristic `p` preserves every `e`-th $F$-signature ratio
(shifting the dimension from `d` to `d + n`). -/
theorem fSignatureRatio_mvPolynomial_maximalIdeal (e : ℕ) :
    fSignatureRatio p (d + n) e
        (I.map (MvPolynomial.C : R →+* MvPolynomial (Fin n) R) ⊔
          Ideal.span (Set.range (MvPolynomial.X : Fin n → MvPolynomial (Fin n) R))) =
      fSignatureRatio p d e I := by
  rw [fSignatureRatio_def, fSignatureRatio_def,
    Ideal.frobeniusSplittingIdeal_mvPolynomial_maximalIdeal p (Fin n) I e,
    Ideal.length_quotient_map_C_sup_span_X_pow]
  exact toNat_mul_pow_div_add (expChar_pow_pos R p e).ne' _

/-- **Polynomial-extension invariance of `PaperLib.Ring.HasFSignature`**: for any commutative ring
`R` with `[ExpChar R p]` and any ideal `I : Ideal R`, adjoining `n` indeterminates preserves
existence and value of the $F$-signature. -/
theorem hasFSignature_mvPolynomial_maximalIdeal_iff (c : ℝ) :
    HasFSignature p (d + n)
        (I.map (MvPolynomial.C : R →+* MvPolynomial (Fin n) R) ⊔
          Ideal.span (Set.range (MvPolynomial.X : Fin n → MvPolynomial (Fin n) R))) c ↔
      HasFSignature p d I c := by
  have hfin : ∀ e : ℕ, Module.length (MvPolynomial (Fin n) R)
      (MvPolynomial (Fin n) R ⧸
        Ideal.frobeniusSplittingIdeal
          (I.map MvPolynomial.C ⊔ Ideal.span (Set.range MvPolynomial.X)) p e) ≠ ⊤ ↔
      Module.length R (R ⧸ Ideal.frobeniusSplittingIdeal I p e) ≠ ⊤ := fun e ↦ by
    rw [Ideal.frobeniusSplittingIdeal_mvPolynomial_maximalIdeal p (Fin n) I e,
      Ideal.length_quotient_map_C_sup_span_X_pow, ← Nat.cast_pow]
    exact natCast_mul_ne_top_iff (pow_ne_zero n (expChar_pow_pos R p e).ne') _
  have hratio : (fun e ↦ fSignatureRatio p (d + n) e
      (I.map (MvPolynomial.C : R →+* MvPolynomial (Fin n) R) ⊔
        Ideal.span (Set.range (MvPolynomial.X : Fin n → MvPolynomial (Fin n) R)))) =
      (fun e ↦ fSignatureRatio p d e I) :=
    funext fun e ↦ fSignatureRatio_mvPolynomial_maximalIdeal p n d I e
  simp only [hasFSignature_iff, hfin, hratio]

/-- **Polynomial-extension invariance of `PaperLib.Ring.fSignature`**. -/
theorem fSignature_mvPolynomial_maximalIdeal :
    fSignature p (d + n)
        (I.map (MvPolynomial.C : R →+* MvPolynomial (Fin n) R) ⊔
          Ideal.span (Set.range (MvPolynomial.X : Fin n → MvPolynomial (Fin n) R))) =
      fSignature p d I := by
  rw [fSignature_def, fSignature_def,
    show (fun e ↦ fSignatureRatio p (d + n) e
      (I.map (MvPolynomial.C : R →+* MvPolynomial (Fin n) R) ⊔
        Ideal.span (Set.range (MvPolynomial.X : Fin n → MvPolynomial (Fin n) R)))) =
      (fun e ↦ fSignatureRatio p d e I) from
      funext fun e ↦ fSignatureRatio_mvPolynomial_maximalIdeal p n d I e]

end MvPolynomialFSignature

end Ring

end MvPolynomialLength

/-! ### Domain-authentic `[Nontrivial]` witnesses -/

namespace MvPolynomial

section Witnesses

private lemma flat_regularFiber_localization_mvPolynomial
    {A : Type*} [CommRing A] (P : Ideal A) [P.IsMaximal] :
    let Q : Ideal (MvPolynomial (Fin 1) A) := P.comap MvPolynomial.constantCoeff
    have : Q.IsMaximal := Ideal.comap_isMaximal_of_surjective _
      (fun a ↦ ⟨MvPolynomial.C a, MvPolynomial.constantCoeff_C (Fin 1) a⟩)
    have : Q.LiesOver P := ⟨by ext a; simp [Q, Ideal.under_def]⟩
    let _ : Algebra (Localization.AtPrime P) (Localization.AtPrime Q) :=
      Localization.AtPrime.algebraOfLiesOver P Q
    IsLocalHom (algebraMap (Localization.AtPrime P) (Localization.AtPrime Q)) ∧
      Module.Flat (Localization.AtPrime P) (Localization.AtPrime Q) ∧
      IsRegularLocalRing (Localization.AtPrime Q ⧸
        (IsLocalRing.maximalIdeal (Localization.AtPrime P)).map
          (algebraMap (Localization.AtPrime P) (Localization.AtPrime Q))) := by
  intro Q
  have hQ_max : Q.IsMaximal := Ideal.comap_isMaximal_of_surjective _
    (fun a ↦ ⟨MvPolynomial.C a, MvPolynomial.constantCoeff_C (Fin 1) a⟩)
  have hcomap : Q.comap MvPolynomial.C = P := by ext a; simp [Q]
  have : Q.LiesOver P := ⟨hcomap.symm⟩
  let _ : Algebra (Localization.AtPrime P) (Localization.AtPrime Q) :=
    Localization.AtPrime.algebraOfLiesOver P Q
  have hloc : IsLocalHom (algebraMap (Localization.AtPrime P) (Localization.AtPrime Q)) := by
    rw [RingHom.algebraMap_toAlgebra]
    exact Localization.isLocalHom_localRingHom P Q MvPolynomial.C hcomap.symm
  have hflat : Module.Flat (Localization.AtPrime P) (Localization.AtPrime Q) := by
    rw [← RingHom.flat_algebraMap_iff, RingHom.algebraMap_toAlgebra]
    exact RingHom.Flat.localRingHom (RingHom.flat_algebraMap_iff.mpr
      (inferInstance : Module.Flat A (MvPolynomial (Fin 1) A))) Q P hcomap.symm
  obtain ⟨q, _, hq_comap⟩ : ∃ q : Ideal (P.Fiber (MvPolynomial (Fin 1) A)),
      q.IsPrime ∧ q.comap Algebra.TensorProduct.includeRight = Q := by
    let e := PrimeSpectrum.preimageEquivFiber A (MvPolynomial (Fin 1) A) ⟨P, inferInstance⟩
    refine ⟨(e ⟨⟨Q, inferInstance⟩, PrimeSpectrum.ext hcomap⟩).asIdeal, inferInstance, ?_⟩
    have h := congrArg Subtype.val
      (e.symm_apply_apply ⟨⟨Q, inferInstance⟩, PrimeSpectrum.ext hcomap⟩)
    rwa [PrimeSpectrum.preimageEquivFiber_symm_apply_coe, PrimeSpectrum.ext_iff,
      PrimeSpectrum.comap_asIdeal] at h
  have hreg_fib : IsRegularRing (P.Fiber (MvPolynomial (Fin 1) A)) :=
    IsRegularRing.of_ringEquiv
      (MvPolynomial.algebraTensorAlgEquiv A P.ResidueField).symm.toRingEquiv
  have : IsRegularLocalRing (Localization.AtPrime q) := isRegularRing_iff.mp hreg_fib q
  have hQ_eq : q.comap Algebra.TensorProduct.includeRight = Q := hq_comap
  let e_loc : Localization.AtPrime (q.comap Algebra.TensorProduct.includeRight) ≃+*
      Localization.AtPrime Q :=
    Localization.localRingEquiv _ _ (RingEquiv.refl _) (hQ_eq.trans (Ideal.comap_id Q).symm)
  let _ : Algebra (Localization.AtPrime P)
      (Localization.AtPrime (q.comap Algebra.TensorProduct.includeRight)) :=
    Localization.AtPrime.algebraOfLiesOver P _
  let e1 : Localization.AtPrime q ≃+*
      Localization.AtPrime (q.comap Algebra.TensorProduct.includeRight) ⧸
        (IsLocalRing.maximalIdeal (Localization.AtPrime P)).map
          (algebraMap (Localization.AtPrime P)
            (Localization.AtPrime (q.comap Algebra.TensorProduct.includeRight))) :=
    (Ideal.Fiber.localizationAlgEquivQuotient P q).toRingEquiv.trans
      (Ideal.quotEquivOfEq (by
        rw [← IsLocalization.AtPrime.map_eq_maximalIdeal P, Ideal.map_map,
          ← IsScalarTower.algebraMap_eq]))
  have hmap_e : ((IsLocalRing.maximalIdeal (Localization.AtPrime P)).map
      (algebraMap (Localization.AtPrime P)
        (Localization.AtPrime (q.comap Algebra.TensorProduct.includeRight)))).map
        (e_loc : _ →+* Localization.AtPrime Q) =
      (IsLocalRing.maximalIdeal (Localization.AtPrime P)).map
        (algebraMap (Localization.AtPrime P) (Localization.AtPrime Q)) := by
    rw [Ideal.map_map]
    congr 1
    apply IsLocalization.ringHom_ext P.primeCompl
    ext a
    change e_loc (Localization.localRingHom P _ MvPolynomial.C (by rw [hQ_eq, hcomap])
        (algebraMap A _ a)) =
      Localization.localRingHom P Q MvPolynomial.C hcomap.symm (algebraMap A _ a)
    rw [Localization.localRingHom_to_map, Localization.localRingHom_to_map]
    change Localization.localRingHom _ Q (RingHom.id _) (hQ_eq.trans (Ideal.comap_id Q).symm)
      (algebraMap _ _ (MvPolynomial.C a)) = _
    rw [Localization.localRingHom_to_map, RingHom.id_apply]
  let e_fib : Localization.AtPrime q ≃+* Localization.AtPrime Q ⧸
      (IsLocalRing.maximalIdeal (Localization.AtPrime P)).map
        (algebraMap (Localization.AtPrime P) (Localization.AtPrime Q)) :=
    e1.trans (Ideal.quotientEquiv _ _ e_loc hmap_e.symm)
  exact ⟨hloc, hflat, IsRegularLocalRing.of_ringEquiv (R := Localization.AtPrime q)
    { toEquiv := e_fib.toEquiv, map_mul' := e_fib.map_mul, map_add' := e_fib.map_add }⟩

/-- Positive `[Nontrivial]` flat regular-fiber witness on
`(ZMod p)[X]_{(X)} → (ZMod p)[X][Y]_{(X, Y)}`: Kunz's flat local base-change theorem transfers
`HasHilbertKunzMultiplicity p 1 1` from dimension `1` to `HasHilbertKunzMultiplicity p 2 1` in
dimension `2` (`e_HK = 1`). -/
theorem exists_flat_regularFiber_localization_X_Y (p : ℕ) [Fact p.Prime] :
    ∃ (P : Ideal (MvPolynomial (Fin 1) (ZMod p))) (_ : P.IsMaximal)
      (Q : Ideal (MvPolynomial (Fin 1) (MvPolynomial (Fin 1) (ZMod p)))) (_ : Q.IsMaximal),
      P = Ideal.span {MvPolynomial.X (0 : Fin 1)} ∧
      Q = P.map MvPolynomial.C ⊔ Ideal.span {MvPolynomial.X (0 : Fin 1)} ∧
      Nontrivial (Localization.AtPrime Q) ∧
      Ideal.HasHilbertKunzMultiplicity (R := Localization.AtPrime Q)
        (IsLocalRing.maximalIdeal (Localization.AtPrime Q)) p 2 1 ∧
      Ideal.hilbertKunzMultiplicity (R := Localization.AtPrime Q)
        (IsLocalRing.maximalIdeal (Localization.AtPrime Q)) p 2 = 1 := by
  let P : Ideal (MvPolynomial (Fin 1) (ZMod p)) :=
    (⊥ : Ideal (ZMod p)).comap MvPolynomial.constantCoeff
  have hP_eq : P = Ideal.span {MvPolynomial.X (0 : Fin 1)} := by
    ext f
    rw [Ideal.mem_comap, ← Ideal.mem_map_C_sup_span_X_iff, Ideal.map_bot, bot_sup_eq]
    simp [Set.range_unique]
  have hP_max : P.IsMaximal := Ideal.comap_isMaximal_of_surjective _
    (fun a ↦ ⟨MvPolynomial.C a, MvPolynomial.constantCoeff_C (Fin 1) a⟩)
  let Q : Ideal (MvPolynomial (Fin 1) (MvPolynomial (Fin 1) (ZMod p))) :=
    P.comap MvPolynomial.constantCoeff
  have hQ_eq : Q = P.map MvPolynomial.C ⊔ Ideal.span {MvPolynomial.X (0 : Fin 1)} := by
    ext f
    rw [Ideal.mem_comap, ← Ideal.mem_map_C_sup_span_X_iff]
    simp [Set.range_unique]
  have hQ_max : Q.IsMaximal := Ideal.comap_isMaximal_of_surjective _
    (fun a ↦ ⟨MvPolynomial.C a, MvPolynomial.constantCoeff_C (Fin 1) a⟩)
  have : Q.LiesOver P := ⟨by ext a; simp [Q, Ideal.under_def]⟩
  let _ : Algebra (Localization.AtPrime P) (Localization.AtPrime Q) :=
    Localization.AtPrime.algebraOfLiesOver P Q
  obtain ⟨_, _, _⟩ := flat_regularFiber_localization_mvPolynomial P
  have : CharP (Localization.AtPrime P) p :=
    (CharP.charP_iff_prime_eq_zero Fact.out).mpr <| by
      rw [← map_natCast (algebraMap (MvPolynomial (Fin 1) (ZMod p)) (Localization.AtPrime P)),
        CharP.cast_eq_zero, map_zero]
  have : IsRegularLocalRing (Localization.AtPrime P) :=
    isRegularRing_iff.mp (inferInstance : IsRegularRing (MvPolynomial (Fin 1) (ZMod p))) P
  have hP_ht : P.height = 1 := by
    have h := Ideal.height_comap_mvPolynomial_constantCoeff (σ := Fin 1) (⊥ : Ideal (ZMod p))
    rw [Nat.card_eq_fintype_card, Fintype.card_fin] at h
    exact h.trans (by simp)
  have hdim_P : ringKrullDim (Localization.AtPrime P) = 1 := by
    rw [IsLocalization.AtPrime.ringKrullDim_eq_height P (Localization.AtPrime P), hP_ht]; rfl
  have hdim_Q : ringKrullDim (Localization.AtPrime Q) = 2 := by
    rw [IsLocalization.AtPrime.ringKrullDim_eq_height Q (Localization.AtPrime Q),
      Ideal.height_comap_mvPolynomial_constantCoeff (σ := Fin 1) P, hP_ht,
      Nat.card_eq_fintype_card, Fintype.card_fin]
    norm_num
  have hHK : Ideal.HasHilbertKunzMultiplicity
      (IsLocalRing.maximalIdeal (Localization.AtPrime Q)) p 2 1 := by
    rw [Ideal.hasHilbertKunzMultiplicity_iff_of_flat_regularFiber (R := Localization.AtPrime P)
      (S := Localization.AtPrime Q) p hdim_P hdim_Q 1]
    exact IsRegularLocalRing.hasHilbertKunzMultiplicity_maximalIdeal p hdim_P
  exact ⟨P, hP_max, Q, hQ_max, hP_eq, hQ_eq, inferInstance, hHK, hHK.hilbertKunzMultiplicity_eq⟩

/-- Non-regular flat regular-fiber base-change witness: starting from the `0`-dimensional
non-regular Artinian local ring of dual numbers `A := (ZMod p)[X] ⧸ (X ^ 2)` (`e_HK = 2`),
localizing `A[Y]` at `(X̄, Y)` yields a `1`-dimensional non-regular Noetherian local ring with
regular closed fiber and Hilbert–Kunz multiplicity `2`. -/
theorem exists_flat_regularFiber_dualNumbers_localization_Y (p : ℕ) [Fact p.Prime] :
    let A := (ZMod p)[X] ⧸ Ideal.span {(Polynomial.X : (ZMod p)[X]) ^ 2}
    ∃ (𝔪 : Ideal A) (_ : 𝔪.IsMaximal) (Q : Ideal (MvPolynomial (Fin 1) A)) (_ : Q.IsMaximal),
      𝔪 = Ideal.span {Ideal.Quotient.mk _ (Polynomial.X : (ZMod p)[X])} ∧
      Q = 𝔪.map MvPolynomial.C ⊔ Ideal.span {MvPolynomial.X (0 : Fin 1)} ∧
      Nontrivial (Localization.AtPrime Q) ∧
      Ideal.HasHilbertKunzMultiplicity (R := Localization.AtPrime Q)
        (IsLocalRing.maximalIdeal (Localization.AtPrime Q)) p 1 2 ∧
      Ideal.hilbertKunzMultiplicity (R := Localization.AtPrime Q)
        (IsLocalRing.maximalIdeal (Localization.AtPrime Q)) p 1 = 2 := by
  intro A
  let 𝔪 : Ideal A := Ideal.span {Ideal.Quotient.mk _ (Polynomial.X : (ZMod p)[X])}
  have h𝔪_max : 𝔪.IsMaximal := by
    let π : A →+* ZMod p := Ideal.Quotient.lift _ (Polynomial.evalRingHom 0) fun f hf ↦ by
      obtain ⟨g, rfl⟩ := Ideal.mem_span_singleton.mp hf
      change Polynomial.eval 0 (Polynomial.X ^ 2 * g) = 0; simp
    have hker : RingHom.ker π = 𝔪 := by
      ext z
      obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective z
      rw [RingHom.mem_ker, Ideal.mem_span_singleton]
      change Polynomial.eval 0 f = 0 ↔
        ∃ c, Ideal.Quotient.mk _ f = Ideal.Quotient.mk _ (Polynomial.X : (ZMod p)[X]) * c
      refine ⟨fun hf0 ↦ ?_, fun ⟨c, hc⟩ ↦ ?_⟩
      · obtain ⟨g, rfl⟩ := Polynomial.X_dvd_iff.mpr (Polynomial.coeff_zero_eq_eval_zero f ▸ hf0)
        exact ⟨Ideal.Quotient.mk _ g, map_mul _ _ _⟩
      · obtain ⟨g, rfl⟩ := Ideal.Quotient.mk_surjective c
        rw [← map_mul, Ideal.Quotient.eq, Ideal.mem_span_singleton] at hc
        obtain ⟨h, hh⟩ := hc
        have h0 := congrArg (Polynomial.eval 0) hh
        rw [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_mul, Polynomial.eval_pow,
          Polynomial.eval_X, zero_mul, sub_zero, zero_pow (by decide : 2 ≠ 0), zero_mul] at h0
        exact h0
    have hsurj : Function.Surjective π := fun r ↦
      ⟨Ideal.Quotient.mk _ (Polynomial.C r), by
        change Polynomial.eval 0 (Polynomial.C r) = r; exact Polynomial.eval_C⟩
    rw [← hker, Ideal.Quotient.maximal_ideal_iff_isField_quotient]
    exact (RingHom.quotientKerEquivOfSurjective hsurj).toMulEquiv.isField (Field.toIsField (ZMod p))
  let Q : Ideal (MvPolynomial (Fin 1) A) := 𝔪.comap MvPolynomial.constantCoeff
  have hQ_eq : Q = 𝔪.map MvPolynomial.C ⊔ Ideal.span {MvPolynomial.X (0 : Fin 1)} := by
    ext f; rw [Ideal.mem_comap, ← Ideal.mem_map_C_sup_span_X_iff]; simp [Set.range_unique]
  have hQ_max : Q.IsMaximal := Ideal.comap_isMaximal_of_surjective _
    (fun a ↦ ⟨MvPolynomial.C a, MvPolynomial.constantCoeff_C (Fin 1) a⟩)
  have : Q.LiesOver 𝔪 := ⟨by ext a; simp [Q, Ideal.under_def]⟩
  let _ : Algebra (Localization.AtPrime 𝔪) (Localization.AtPrime Q) :=
    Localization.AtPrime.algebraOfLiesOver 𝔪 Q
  obtain ⟨_, _, _⟩ := flat_regularFiber_localization_mvPolynomial 𝔪
  have : Nontrivial A := Polynomial.nontrivial_quotient_span_X_sq (ZMod p)
  have : IsLocalRing A := IsLocalRing.of_unique_max_ideal ⟨𝔪, h𝔪_max, fun J hJ ↦ by
    have hle : 𝔪 ≤ J := by
      rw [Ideal.span_singleton_le_iff_mem]
      have hsq : (Ideal.Quotient.mk _ (Polynomial.X : (ZMod p)[X]) : A) ^ 2 = 0 := by
        rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem]; exact Ideal.mem_span_singleton_self _
      exact hJ.isPrime.mem_of_pow_mem 2 (hsq.symm ▸ J.zero_mem)
    exact (h𝔪_max.eq_of_le hJ.ne_top hle).symm⟩
  have h𝔪_eq : 𝔪 = IsLocalRing.maximalIdeal A := IsLocalRing.eq_maximalIdeal h𝔪_max
  have hdim_A : ringKrullDim A = 0 := by
    have hlen : Module.length A A ≠ ⊤ := by
      have h := Polynomial.length_quotient_span_X_pow (ZMod p) 2
      rw [Module.length_eq_of_surjective (S := (ZMod p)[X]) (R := A)
        Ideal.Quotient.mk_surjective] at h
      rw [h]; exact ENat.ofNat_ne_top 2
    have : IsArtinianRing A :=
      (isFiniteLength_iff_isNoetherian_isArtinian.mp (Module.length_ne_top_iff.mp hlen)).2
    exact ringKrullDimZero_iff_ringKrullDim_eq_zero.mp inferInstance
  have hbij : Function.Bijective (algebraMap A (Localization.AtPrime 𝔪)) := by
    refine ⟨IsLocalization.injective (M := 𝔪.primeCompl) (Localization.AtPrime 𝔪) fun s hs ↦ ?_,
      fun z ↦ ?_⟩
    · have hu : IsUnit (s : A) := by
        by_contra hnu
        exact hs ((SetLike.ext_iff.mp h𝔪_eq (s : A)).mpr hnu)
      exact hu.mem_nonZeroDivisors
    · obtain ⟨⟨a, s⟩, rfl⟩ := IsLocalization.mk'_surjective 𝔪.primeCompl z
      obtain ⟨u, hu_eq⟩ : IsUnit (s : A) := by
        by_contra hnu
        exact s.2 ((SetLike.ext_iff.mp h𝔪_eq (s : A)).mpr hnu)
      refine ⟨a * (u⁻¹ : Aˣ), ?_⟩
      rw [IsLocalization.eq_mk'_iff_mul_eq, ← map_mul, ← hu_eq, mul_assoc, Units.inv_mul, mul_one]
  let eA : A ≃+* Localization.AtPrime 𝔪 := RingEquiv.ofBijective _ hbij
  have hdim_locA : ringKrullDim (Localization.AtPrime 𝔪) = 0 :=
    (ringKrullDim_eq_of_ringEquiv eA).symm.trans hdim_A
  have h𝔪_ht : 𝔪.height = 0 := by
    have h := IsLocalization.AtPrime.ringKrullDim_eq_height 𝔪 (Localization.AtPrime 𝔪)
    rw [hdim_locA] at h; exact_mod_cast h.symm
  have hdim_Q : ringKrullDim (Localization.AtPrime Q) = 1 := by
    rw [IsLocalization.AtPrime.ringKrullDim_eq_height Q (Localization.AtPrime Q),
      Ideal.height_comap_mvPolynomial_constantCoeff (σ := Fin 1) 𝔪, h𝔪_ht, zero_add,
      Nat.card_eq_fintype_card, Fintype.card_fin]
    rfl
  have : CharP (Localization.AtPrime 𝔪) p :=
    (CharP.charP_iff_prime_eq_zero Fact.out).mpr <| by
      rw [← map_natCast (algebraMap A (Localization.AtPrime 𝔪)),
        ← map_natCast (Ideal.Quotient.mk _), CharP.cast_eq_zero, map_zero, map_zero]
  have hHK_locA : Ideal.HasHilbertKunzMultiplicity
      (IsLocalRing.maximalIdeal (Localization.AtPrime 𝔪)) p 0 2 := by
    have hmap : 𝔪.map (eA : A →+* Localization.AtPrime 𝔪) =
        IsLocalRing.maximalIdeal (Localization.AtPrime 𝔪) :=
      IsLocalRing.eq_maximalIdeal (Ideal.map_isMaximal_of_equiv eA)
    rw [← hmap, Ideal.hasHilbertKunzMultiplicity_map_equiv_iff]
    exact Polynomial.hasHilbertKunzMultiplicity_dualNumbers (ZMod p) (Fact.out : p.Prime).one_lt
  have hHK_Q : Ideal.HasHilbertKunzMultiplicity
      (IsLocalRing.maximalIdeal (Localization.AtPrime Q)) p 1 2 := by
    rw [Ideal.hasHilbertKunzMultiplicity_iff_of_flat_regularFiber (R := Localization.AtPrime 𝔪)
      (S := Localization.AtPrime Q) p hdim_locA hdim_Q 2]
    exact hHK_locA
  exact ⟨𝔪, h𝔪_max, Q, hQ_max, rfl, hQ_eq, inferInstance, hHK_Q, hHK_Q.hilbertKunzMultiplicity_eq⟩

/-- Positive `[Nontrivial]` $F$-signature witness on `MvPolynomial (Fin 2) (ZMod p)` obtained by
adjoining a second indeterminate to `(ZMod p)[X]` via
`PaperLib.Ring.hasFSignature_mvPolynomial_maximalIdeal_iff`. -/
theorem hasFSignature_span_X_fin_two (p : ℕ) [Fact p.Prime] :
    Nontrivial (MvPolynomial (Fin 2) (ZMod p)) ∧
      Ring.HasFSignature p 2
        (Ideal.span {MvPolynomial.X (0 : Fin 2), MvPolynomial.X (1 : Fin 2)} :
          Ideal (MvPolynomial (Fin 2) (ZMod p))) 1 := by
  let R := (ZMod p)[X]
  let 𝔪 : Ideal R := Ideal.span {(Polynomial.X : R)}
  have h2 : Ring.HasFSignature p (1 + 1)
      (𝔪.map (MvPolynomial.C : R →+* MvPolynomial (Fin 1) R) ⊔
        Ideal.span (Set.range (MvPolynomial.X : Fin 1 → MvPolynomial (Fin 1) R))) 1 :=
    (Ring.hasFSignature_mvPolynomial_maximalIdeal_iff p 1 1 𝔪 1).mpr
      (Polynomial.hasFSignature_span_X (ZMod p) p)
  let e1 : MvPolynomial (Fin 1) R ≃+* R[X] :=
    (MvPolynomial.finSuccEquiv R 0).toRingEquiv.trans
      (Polynomial.mapEquiv (MvPolynomial.isEmptyRingEquiv R (Fin 0)))
  let e2 : MvPolynomial (Fin 2) (ZMod p) ≃+* (MvPolynomial (Fin 1) (ZMod p))[X] :=
    (MvPolynomial.finSuccEquiv (ZMod p) 1).toRingEquiv
  let e3 : MvPolynomial (Fin 1) (ZMod p) ≃+* R :=
    (MvPolynomial.finSuccEquiv (ZMod p) 0).toRingEquiv.trans
      (Polynomial.mapEquiv (MvPolynomial.isEmptyRingEquiv (ZMod p) (Fin 0)))
  let e : MvPolynomial (Fin 1) R ≃+* MvPolynomial (Fin 2) (ZMod p) :=
    (e1.trans (Polynomial.mapEquiv e3.symm)).trans e2.symm
  have h1X : e1 (MvPolynomial.X 0) = Polynomial.X := by
    change Polynomial.map _ ((MvPolynomial.finSuccEquiv R 0) (MvPolynomial.X 0)) = Polynomial.X
    rw [MvPolynomial.finSuccEquiv_X_zero, Polynomial.map_X]
  have h1C : ∀ r : R, e1 (MvPolynomial.C r) = Polynomial.C r := fun r ↦ by
    change Polynomial.map _ ((MvPolynomial.finSuccEquiv R 0) (MvPolynomial.C r)) = Polynomial.C r
    rw [← MvPolynomial.algebraMap_eq, (MvPolynomial.finSuccEquiv R 0).commutes r]
    change Polynomial.map (MvPolynomial.isEmptyRingEquiv R (Fin 0) : MvPolynomial (Fin 0) R →+* R)
      (Polynomial.C (MvPolynomial.C r)) = Polynomial.C r
    rw [Polynomial.map, Polynomial.eval₂_C]
    exact congrArg Polynomial.C (by simp)
  have h3X : e3 (MvPolynomial.X 0) = Polynomial.X := by
    change Polynomial.map _ ((MvPolynomial.finSuccEquiv (ZMod p) 0) (MvPolynomial.X 0)) =
      Polynomial.X
    rw [MvPolynomial.finSuccEquiv_X_zero, Polynomial.map_X]
  have h3_symm : e3.symm Polynomial.X = MvPolynomial.X 0 := e3.injective (by simp [h3X])
  have heX0 : e (MvPolynomial.X 0) = MvPolynomial.X 0 := by
    apply e2.injective
    change e2 (e2.symm (Polynomial.map (e3.symm : _ →+* _) (e1 (MvPolynomial.X 0)))) =
      e2 (MvPolynomial.X 0)
    rw [e2.apply_symm_apply, h1X, Polynomial.map_X]
    exact (MvPolynomial.finSuccEquiv_X_zero (R := ZMod p) (n := 1)).symm
  have heCX : e (MvPolynomial.C Polynomial.X) = MvPolynomial.X 1 := by
    apply e2.injective
    change e2 (e2.symm (Polynomial.map (e3.symm : _ →+* _) (e1 (MvPolynomial.C Polynomial.X)))) =
      e2 (MvPolynomial.X 1)
    rw [e2.apply_symm_apply, h1C, Polynomial.map, Polynomial.eval₂_C, RingHom.comp_apply,
      RingEquiv.coe_toRingHom, h3_symm]
    exact (MvPolynomial.finSuccEquiv_X_succ (R := ZMod p) (n := 1) (j := 0)).symm
  have hmap : (𝔪.map (MvPolynomial.C : R →+* MvPolynomial (Fin 1) R) ⊔
      Ideal.span (Set.range (MvPolynomial.X : Fin 1 → MvPolynomial (Fin 1) R))).map
        (e : _ →+* MvPolynomial (Fin 2) (ZMod p)) =
      Ideal.span {MvPolynomial.X (0 : Fin 2), MvPolynomial.X (1 : Fin 2)} := by
    rw [Ideal.map_sup, Ideal.map_map, Ideal.map_span, Ideal.map_span]
    refine le_antisymm (sup_le (Ideal.span_le.mpr ?_) (Ideal.span_le.mpr ?_)) (Ideal.span_le.mpr ?_)
    · rintro _ ⟨_, rfl, rfl⟩
      change e (MvPolynomial.C Polynomial.X) ∈ _; rw [heCX]; exact Ideal.subset_span (by simp)
    · rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
      change e (MvPolynomial.X i) ∈ _; rw [Fin.eq_zero i, heX0]; exact Ideal.subset_span (by simp)
    · intro g hg
      rcases hg with rfl | rfl
      · exact Ideal.mem_sup_right (Ideal.subset_span ⟨MvPolynomial.X 0, ⟨0, rfl⟩, heX0⟩)
      · exact Ideal.mem_sup_left (Ideal.subset_span ⟨Polynomial.X, rfl, heCX⟩)
  refine ⟨inferInstance, ?_⟩
  rw [← hmap, Ring.hasFSignature_map_equiv_iff]
  exact h2

/-- `PaperLib.Ring.fSignature` value witness on `MvPolynomial (Fin 2) (ZMod p)` (`s = 1`). -/
theorem fSignature_span_X_fin_two (p : ℕ) [Fact p.Prime] :
    Ring.fSignature p 2
      (Ideal.span {MvPolynomial.X (0 : Fin 2), MvPolynomial.X (1 : Fin 2)} :
        Ideal (MvPolynomial (Fin 2) (ZMod p))) = 1 :=
  (hasFSignature_span_X_fin_two p).2.fSignature_eq

/-- Non-regular `[Nontrivial]` polynomial-extension $F$-signature witness: over the dual numbers
`A := (ZMod p)[X] ⧸ (X ^ 2)`, adjoining `n` variables produces a non-regular ring of dimension `n`
whose $F$-signature remains `0`. -/
theorem hasFSignature_dualNumbers_mvPolynomial (p : ℕ) [Fact p.Prime] (n : ℕ) :
    let A := (ZMod p)[X] ⧸ Ideal.span {(Polynomial.X : (ZMod p)[X]) ^ 2}
    let 𝔪 : Ideal A := Ideal.span {Ideal.Quotient.mk _ (Polynomial.X : (ZMod p)[X])}
    Nontrivial (MvPolynomial (Fin n) A) ∧
      Ring.HasFSignature p n
        (𝔪.map (MvPolynomial.C : A →+* MvPolynomial (Fin n) A) ⊔
          Ideal.span (Set.range (MvPolynomial.X : Fin n → MvPolynomial (Fin n) A))) 0 := by
  intro A 𝔪
  have : Nontrivial A := Polynomial.nontrivial_quotient_span_X_sq (ZMod p)
  have : CharP A p := (CharP.charP_iff_prime_eq_zero Fact.out).mpr <| by
    rw [← map_natCast (Ideal.Quotient.mk _), CharP.cast_eq_zero, map_zero]
  refine ⟨inferInstance, ?_⟩
  simpa only [zero_add] using
    (Ring.hasFSignature_mvPolynomial_maximalIdeal_iff p n 0 𝔪 0).mpr
      (Polynomial.hasFSignature_dualNumbers (ZMod p) (Fact.out : p.Prime).one_lt 0)

/-- Non-regular `[Nontrivial]` polynomial-extension Hilbert–Kunz witness: over the dual numbers
`A := (ZMod p)[X] ⧸ (X ^ 2)`, adjoining `n` variables produces a non-regular ring of dimension `n`
whose Hilbert–Kunz multiplicity remains `2` (strictly exceeding its $F$-signature `0`). -/
theorem hasHilbertKunzMultiplicity_dualNumbers_mvPolynomial (p : ℕ) [Fact p.Prime] (n : ℕ) :
    let A := (ZMod p)[X] ⧸ Ideal.span {(Polynomial.X : (ZMod p)[X]) ^ 2}
    let 𝔪 : Ideal A := Ideal.span {Ideal.Quotient.mk _ (Polynomial.X : (ZMod p)[X])}
    Ideal.HasHilbertKunzMultiplicity
        (𝔪.map (MvPolynomial.C : A →+* MvPolynomial (Fin n) A) ⊔
          Ideal.span (Set.range (MvPolynomial.X : Fin n → MvPolynomial (Fin n) A)))
        p n 2 := by
  intro A 𝔪
  have : Nontrivial A := Polynomial.nontrivial_quotient_span_X_sq (ZMod p)
  have : CharP A p := (CharP.charP_iff_prime_eq_zero Fact.out).mpr <| by
    rw [← map_natCast (Ideal.Quotient.mk _), CharP.cast_eq_zero, map_zero]
  simpa only [zero_add] using
    (Ideal.hasHilbertKunzMultiplicity_mvPolynomial_maximalIdeal_iff p n 0 𝔪 2).mpr
      (Polynomial.hasHilbertKunzMultiplicity_dualNumbers (ZMod p) (Fact.out : p.Prime).one_lt)

end Witnesses

end MvPolynomial

end PaperLib
