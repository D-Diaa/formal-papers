/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Algebra.Polynomial.SelfReciprocal
public import Mathlib.FieldTheory.PolynomialGaloisGroup
public import TauCeti.GroupTheory.Perm.WreathProduct.Basic

import PaperLib.Algebra.Polynomial.JoukowskyLift
import TauCeti.Algebra.Polynomial.XPow.SubC
import TauCeti.FieldTheory.GaloisGroups.Degree
import TauCeti.FieldTheory.GaloisGroups.Quartic.Examples

/-!
# Self-Reciprocal Involution, Joukowsky Galois Restriction, and Hyperoctahedral Wreath Groups

For a self-reciprocal polynomial `P : F[X]` over a field `F`, every root `r ∈ P.rootSet E` in an
extension `E / F` is nonzero in `E` and `r⁻¹ ∈ P.rootSet E` (with `(0 : F[X]).rootSet E = ∅`).
This module constructs the Galois-equivariant root-inversion involution `r ↦ r⁻¹`, establishes the
surjective Joukowsky Galois restriction `(reciprocalLift m Q).Gal →* Q.Gal` and its elementary
abelian `2`-kernel, embeds `(reciprocalLift m Q).Gal` injectively into the hyperoctahedral wreath
product `TauCeti.WreathProduct (Equiv.Perm (Fin 2)) (Q.rootSet L)` for separable Joukowsky lifts,
deduces order divisibilities `|ker| ∣ 2 ^ m` and `|Gal(J_m(Q))| ∣ 2 ^ m * m!`, and provides
rational witnesses (`X ^ 2 + 1` vs. `X ^ 4 + 1`) separating surjective and non-surjective images.

All results are proved unconditionally under standard Lean axioms.

## Main definitions

* `PaperLib.Polynomial.IsSelfReciprocal.rootSetInvEquiv`: self-inverse permutation `r ↦ r⁻¹` on
  `P.rootSet E` commuting with `Polynomial.Gal.galActionHom`, with fixed points characterized by
  `r = ±1`.
* `PaperLib.Polynomial.joukowskyRootProj`, `PaperLib.Polynomial.Gal.restrictReciprocalLift`:
  Joukowsky root map `r ↦ r + r⁻¹` and surjective Galois restriction
  `(reciprocalLift m Q).Gal →* Q.Gal`.
* `PaperLib.Polynomial.joukowskyRootGridEquivOfSection`,
  `PaperLib.Polynomial.joukowskyRootGridEquiv`: fiber-grid bijections
  `(reciprocalLift m Q).rootSet E ≃ Q.rootSet E × Fin 2` for separable Joukowsky lifts.
* `PaperLib.Polynomial.Gal.joukowskyWreathHomOfSection`,
  `PaperLib.Polynomial.Gal.joukowskyWreathHom`: injective hyperoctahedral wreath embeddings.

## Main results

* `PaperLib.Polynomial.IsSelfReciprocal.commute_galActionHom_rootSetInvEquiv`,
  `PaperLib.Polynomial.IsSelfReciprocal.even_natCard_rootSet`: Galois equivariance and root-count
  parity of reciprocal root inversion.
* `PaperLib.Polynomial.Gal.restrictReciprocalLift_surjective`,
  `PaperLib.Polynomial.Gal.mem_ker_restrictReciprocalLift_iff`,
  `PaperLib.Polynomial.Gal.sq_eq_one_of_mem_ker_restrictReciprocalLift`: surjectivity and
  elementary abelian `2`-kernel of Joukowsky Galois restriction.
* `PaperLib.Polynomial.Gal.joukowskyWreathHom_injective`,
  `PaperLib.Polynomial.Gal.natCard_ker_restrictReciprocalLift_dvd`,
  `PaperLib.Polynomial.Gal.natCard_gal_reciprocalLift_dvd_two_pow_mul_natCard_gal`,
  `PaperLib.Polynomial.Gal.natCard_gal_reciprocalLift_dvd_two_pow_mul_factorial`: wreath embedding
  and Galois order divisibilities.
* `PaperLib.Polynomial.Gal.joukowskyWreathHom_one_X_rat_surjective`,
  `PaperLib.Polynomial.Gal.not_surjective_joukowskyWreathHom_two_X_sq_sub_two_rat`: rational
  surjectivity and non-surjectivity witnesses.

## References

* [S. Lang, *Algebra*][serge_lang_algebra] (2002), Springer New York, NY, Ch. VI, Sections 1–4,
  doi:10.1007/978-1-4613-0041-0, ISBN 978-0-387-95385-4.
* [P. M. Cohn, *Basic algebra. Groups, rings and fields*][cohn_2003] (2003), London: Springer, Ch.
  3, 7, ISBN 1-85233-587-4, Zbl 1003.00001.
* [J.-P. Serre, *Topics in Galois theory*][serre-galois] (2008), Research Notes in Mathematics 1,
  Ch. 1, Section 4.4, ISBN 978-1-56881-412-4, MR2363329.

## Tags

self-reciprocal polynomial, Joukowsky lift, Galois group, wreath product, hyperoctahedral group
-/

public section

open _root_.Polynomial
open _root_.Polynomial.Gal (galActionHom galActionHom_injective prime_degree_dvd_card restrict
  restrict_smul restrict_surjective rootsEquivRootsAux smul_def smul_eq_apply coe_smul)

namespace PaperLib.Polynomial

section InvInvolution

/-- Mapping along an injective semiring homomorphism preserves `Polynomial.IsSelfReciprocal`. -/
theorem IsSelfReciprocal.map {R S : Type*} [Semiring R] [Semiring S] (f : R →+* S)
    (hf : Function.Injective f) {P : R[X]} (hP : P.IsSelfReciprocal) :
    (P.map f).IsSelfReciprocal := by
  rw [isSelfReciprocal_iff_coeff]
  intro k hk
  rw [natDegree_map_eq_of_injective hf] at hk ⊢
  rw [coeff_map, coeff_map, hP.coeff_natDegree_sub hk]

variable {F : Type*} [Field F]

/-- Every root `r ∈ P.rootSet E` of a self-reciprocal `P : F[X]` in `E / F` is nonzero in `E`. -/
theorem IsSelfReciprocal.mem_rootSet_ne_zero {E : Type*} [Field E] [Algebra F E] {P : F[X]}
    (hP : P.IsSelfReciprocal) {r : E} (hr : r ∈ P.rootSet E) : r ≠ 0 := by
  rintro rfl
  have hP0 : P ≠ 0 := ne_zero_of_mem_rootSet hr
  have haeval : aeval (0 : E) P = 0 := aeval_eq_zero_of_mem_rootSet hr
  rw [aeval_def, eval₂_at_zero] at haeval
  exact hP.coeff_zero_ne_zero hP0 ((map_eq_zero_iff (algebraMap F E)
    (algebraMap F E).injective).mp haeval)

/-- For self-reciprocal `P : F[X]`, `r ∈ P.rootSet E` implies `r⁻¹ ∈ P.rootSet E`. -/
theorem IsSelfReciprocal.inv_mem_rootSet {E : Type*} [Field E] [Algebra F E] {P : F[X]}
    (hP : P.IsSelfReciprocal) {r : E} (hr : r ∈ P.rootSet E) : r⁻¹ ∈ P.rootSet E := by
  have hr0 : r ≠ 0 := IsSelfReciprocal.mem_rootSet_ne_zero hP hr
  have hP0 : P ≠ 0 := ne_zero_of_mem_rootSet hr
  have hmap_sr : (P.map (algebraMap F E)).IsSelfReciprocal :=
    IsSelfReciprocal.map (algebraMap F E) (algebraMap F E).injective hP
  rw [mem_rootSet_of_ne hP0, aeval_def, ← eval_map] at hr ⊢
  exact (hmap_sr.eval_inv_eq_zero_iff hr0).mp hr

/-- The reciprocal root-inversion involution `P.rootSet E ≃ P.rootSet E` sending `r ↦ r⁻¹`. -/
def IsSelfReciprocal.rootSetInvEquiv (E : Type*) [Field E] [Algebra F E] {P : F[X]}
    (hP : P.IsSelfReciprocal) : Equiv.Perm (P.rootSet E) where
  toFun r := ⟨(r : E)⁻¹, IsSelfReciprocal.inv_mem_rootSet hP r.2⟩
  invFun r := ⟨(r : E)⁻¹, IsSelfReciprocal.inv_mem_rootSet hP r.2⟩
  left_inv r := Subtype.ext (inv_inv (r : E))
  right_inv r := Subtype.ext (inv_inv (r : E))

/-- Definitional expansion of `PaperLib.Polynomial.IsSelfReciprocal.rootSetInvEquiv`. -/
theorem IsSelfReciprocal.rootSetInvEquiv_def (E : Type*) [Field E] [Algebra F E] {P : F[X]}
    (hP : P.IsSelfReciprocal) :
    IsSelfReciprocal.rootSetInvEquiv E hP =
      { toFun := fun r ↦ ⟨(r : E)⁻¹, IsSelfReciprocal.inv_mem_rootSet hP r.2⟩
        invFun := fun r ↦ ⟨(r : E)⁻¹, IsSelfReciprocal.inv_mem_rootSet hP r.2⟩
        left_inv := fun r ↦ Subtype.ext (inv_inv (r : E))
        right_inv := fun r ↦ Subtype.ext (inv_inv (r : E)) } := by
  unfold IsSelfReciprocal.rootSetInvEquiv
  rfl

/-- Ambient field coercion of `PaperLib.Polynomial.IsSelfReciprocal.rootSetInvEquiv`:
`r ↦ r⁻¹`. -/
@[simp, grind =]
theorem IsSelfReciprocal.coe_rootSetInvEquiv_apply (E : Type*) [Field E] [Algebra F E] {P : F[X]}
    (hP : P.IsSelfReciprocal) (r : P.rootSet E) :
    (IsSelfReciprocal.rootSetInvEquiv E hP r : E) = (r : E)⁻¹ := by
  unfold IsSelfReciprocal.rootSetInvEquiv
  rfl

/-- `PaperLib.Polynomial.IsSelfReciprocal.rootSetInvEquiv` is its own inverse. -/
@[simp]
theorem IsSelfReciprocal.rootSetInvEquiv_symm (E : Type*) [Field E] [Algebra F E] {P : F[X]}
    (hP : P.IsSelfReciprocal) :
    (IsSelfReciprocal.rootSetInvEquiv E hP).symm = IsSelfReciprocal.rootSetInvEquiv E hP := by
  unfold IsSelfReciprocal.rootSetInvEquiv
  rfl

/-- Applying `PaperLib.Polynomial.IsSelfReciprocal.rootSetInvEquiv` twice is the identity on
`P.rootSet E`. -/
@[simp]
theorem IsSelfReciprocal.rootSetInvEquiv_apply_self (E : Type*) [Field E] [Algebra F E] {P : F[X]}
    (hP : P.IsSelfReciprocal) (r : P.rootSet E) :
    IsSelfReciprocal.rootSetInvEquiv E hP (IsSelfReciprocal.rootSetInvEquiv E hP r) = r :=
  Subtype.ext (inv_inv (r : E))

/-- In `Equiv.Perm (P.rootSet E)`, the square of `IsSelfReciprocal.rootSetInvEquiv` is `1`. -/
@[simp]
theorem IsSelfReciprocal.rootSetInvEquiv_mul_self (E : Type*) [Field E] [Algebra F E] {P : F[X]}
    (hP : P.IsSelfReciprocal) :
    IsSelfReciprocal.rootSetInvEquiv E hP * IsSelfReciprocal.rootSetInvEquiv E hP = 1 :=
  Equiv.ext (IsSelfReciprocal.rootSetInvEquiv_apply_self E hP)

/-- Intrinsic Galois equivariance of root inversion on `P.rootSet P.SplittingField`. -/
theorem IsSelfReciprocal.smul_rootSetInvEquiv_splittingField {P : F[X]}
    (hP : P.IsSelfReciprocal) (σ : P.Gal) (r : P.rootSet P.SplittingField) :
    σ • IsSelfReciprocal.rootSetInvEquiv P.SplittingField hP r =
      IsSelfReciprocal.rootSetInvEquiv P.SplittingField hP (σ • r) :=
  Subtype.ext (map_inv₀ σ (r : P.SplittingField))

/-- Galois equivariance of `PaperLib.Polynomial.IsSelfReciprocal.rootSetInvEquiv` in any
splitting extension `E / F`. -/
theorem IsSelfReciprocal.galActionHom_rootSetInvEquiv_apply (E : Type*) [Field E] [Algebra F E]
    {P : F[X]} [Fact ((P.map (algebraMap F E)).Splits)] (hP : P.IsSelfReciprocal)
    (σ : P.Gal) (r : P.rootSet E) :
    galActionHom P E σ (IsSelfReciprocal.rootSetInvEquiv E hP r) =
      IsSelfReciprocal.rootSetInvEquiv E hP (galActionHom P E σ r) := by
  have haux : ∀ z : P.rootSet P.SplittingField,
      ((rootsEquivRootsAux P E z : P.rootSet E) : E) =
        algebraMap P.SplittingField E (z : P.SplittingField) := fun _ ↦ rfl
  have hinv_equiv : ∀ x : P.rootSet E,
      (rootsEquivRootsAux P E).symm (IsSelfReciprocal.rootSetInvEquiv E hP x) =
        IsSelfReciprocal.rootSetInvEquiv P.SplittingField hP
          ((rootsEquivRootsAux P E).symm x) := fun x ↦ by
    apply (rootsEquivRootsAux P E).injective; apply Subtype.ext
    rw [Equiv.apply_symm_apply, haux, coe_rootSetInvEquiv_apply, coe_rootSetInvEquiv_apply,
      map_inv₀, ← haux, Equiv.apply_symm_apply]
  change σ • IsSelfReciprocal.rootSetInvEquiv E hP r =
    IsSelfReciprocal.rootSetInvEquiv E hP (σ • r)
  rw [smul_def, hinv_equiv, IsSelfReciprocal.smul_rootSetInvEquiv_splittingField]
  apply Subtype.ext
  rw [haux, coe_rootSetInvEquiv_apply, coe_rootSetInvEquiv_apply, map_inv₀, ← haux, ← smul_def]

/-- Every Galois permutation `Polynomial.Gal.galActionHom P E σ` commutes with
`PaperLib.Polynomial.IsSelfReciprocal.rootSetInvEquiv E hP`. -/
theorem IsSelfReciprocal.commute_galActionHom_rootSetInvEquiv (E : Type*) [Field E] [Algebra F E]
    {P : F[X]} [Fact ((P.map (algebraMap F E)).Splits)] (hP : P.IsSelfReciprocal) (σ : P.Gal) :
    Commute (galActionHom P E σ) (IsSelfReciprocal.rootSetInvEquiv E hP) :=
  Equiv.ext (IsSelfReciprocal.galActionHom_rootSetInvEquiv_apply E hP σ)

/-- A root `r : P.rootSet E` is fixed by `r ↦ r⁻¹` iff `(r : E) = 1` or `(r : E) = -1`. -/
@[simp]
theorem IsSelfReciprocal.rootSetInvEquiv_apply_eq_self_iff (E : Type*) [Field E] [Algebra F E]
    {P : F[X]} (hP : P.IsSelfReciprocal) (r : P.rootSet E) :
    IsSelfReciprocal.rootSetInvEquiv E hP r = r ↔ (r : E) = 1 ∨ (r : E) = -1 := by
  have hr0 : (r : E) ≠ 0 := IsSelfReciprocal.mem_rootSet_ne_zero hP r.2
  rw [Subtype.ext_iff, coe_rootSetInvEquiv_apply, inv_eq_iff_eq_inv,
    ← mul_left_inj' hr0, inv_mul_cancel₀ hr0, ← sq, sq_eq_one_iff]

/-- Whenever `P.eval 1 ≠ 0` and `P.eval (-1) ≠ 0`,
`PaperLib.Polynomial.IsSelfReciprocal.rootSetInvEquiv E hP` is fixed-point-free. -/
theorem IsSelfReciprocal.rootSetInvEquiv_apply_ne_self (E : Type*) [Field E] [Algebra F E]
    {P : F[X]} (hP : P.IsSelfReciprocal) (h1 : P.eval 1 ≠ 0) (hm1 : P.eval (-1) ≠ 0)
    (r : P.rootSet E) :
    IsSelfReciprocal.rootSetInvEquiv E hP r ≠ r := by
  rw [Ne, rootSetInvEquiv_apply_eq_self_iff]
  rintro (hr1 | hrm1)
  · have haeval := aeval_eq_zero_of_mem_rootSet r.2
    rw [hr1, ← map_one (algebraMap F E), aeval_algebraMap_apply, coe_aeval_eq_eval] at haeval
    exact h1 ((map_eq_zero_iff (algebraMap F E) (algebraMap F E).injective).mp haeval)
  · have haeval := aeval_eq_zero_of_mem_rootSet r.2
    rw [hrm1, ← map_one (algebraMap F E), ← map_neg, aeval_algebraMap_apply,
      coe_aeval_eq_eval] at haeval
    exact hm1 ((map_eq_zero_iff (algebraMap F E) (algebraMap F E).injective).mp haeval)

/-- When `P.eval 1 ≠ 0` and `P.eval (-1) ≠ 0`, `Fintype.card (P.rootSet E)` is even. -/
theorem IsSelfReciprocal.even_fintypeCard_rootSet (E : Type*) [Field E] [Algebra F E] {P : F[X]}
    (hP : P.IsSelfReciprocal) (h1 : P.eval 1 ≠ 0) (hm1 : P.eval (-1) ≠ 0) :
    Even (Fintype.card (P.rootSet E)) := by
  classical
  let τ := IsSelfReciprocal.rootSetInvEquiv E hP
  have hτ2 : τ ^ (2 ^ 1) = 1 := by
    rw [pow_one, sq]
    exact IsSelfReciprocal.rootSetInvEquiv_mul_self E hP
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hmod := Equiv.Perm.card_compl_support_modEq (p := 2) (n := 1) hτ2
  have hsup : τ.supportᶜ = ∅ := by
    ext r
    simp only [Finset.mem_compl, Equiv.Perm.mem_support, not_not, Finset.notMem_empty, iff_false]
    exact IsSelfReciprocal.rootSetInvEquiv_apply_ne_self E hP h1 hm1 r
  rw [hsup, Finset.card_empty] at hmod
  exact even_iff_two_dvd.mpr (Nat.modEq_zero_iff_dvd.mp hmod.symm)

/-- When `P.eval 1 ≠ 0` and `P.eval (-1) ≠ 0`, `Nat.card (P.rootSet E)` is even. -/
theorem IsSelfReciprocal.even_natCard_rootSet (E : Type*) [Field E] [Algebra F E] {P : F[X]}
    (hP : P.IsSelfReciprocal) (h1 : P.eval 1 ≠ 0) (hm1 : P.eval (-1) ≠ 0) :
    Even (Nat.card (P.rootSet E)) := by
  rw [Nat.card_eq_fintype_card]; exact IsSelfReciprocal.even_fintypeCard_rootSet E hP h1 hm1

private lemma eval_ne_zero_of_eq_inv {m : ℕ} {Q : F[X]} (hQ : Q.natDegree ≤ m)
    (hsep : (reciprocalLift m Q).Separable) {x : F} (hx0 : x ≠ 0) (hx_inv : x⁻¹ = x) :
    (reciprocalLift m Q).eval x ≠ 0 := by
  intro hx
  have hderiv := mul_eval_derivative_reciprocalLift hQ hx0
  rw [hx, mul_zero, zero_add, hx_inv, sub_self, mul_zero, zero_mul] at hderiv
  have hderiv0 : (derivative (reciprocalLift m Q)).eval x = 0 :=
    (mul_eq_zero.mp hderiv).resolve_left hx0
  obtain ⟨a, b, hab⟩ : IsCoprime (reciprocalLift m Q) (derivative (reciprocalLift m Q)) := hsep
  have hev := congr_arg (eval x) hab
  rw [eval_add, eval_mul, eval_mul, hx, hderiv0, mul_zero, mul_zero, add_zero, eval_one] at hev
  exact zero_ne_one hev

/-- Separable `reciprocalLift m Q` with `Q.natDegree ≤ m` is nonzero at `1`. -/
theorem eval_one_reciprocalLift_ne_zero {m : ℕ} {Q : F[X]} (hQ : Q.natDegree ≤ m)
    (hsep : (reciprocalLift m Q).Separable) :
    (reciprocalLift m Q).eval 1 ≠ 0 :=
  eval_ne_zero_of_eq_inv hQ hsep one_ne_zero inv_one

/-- Separable `reciprocalLift m Q` with `Q.natDegree ≤ m` is nonzero at `-1`. -/
theorem eval_neg_one_reciprocalLift_ne_zero {m : ℕ} {Q : F[X]} (hQ : Q.natDegree ≤ m)
    (hsep : (reciprocalLift m Q).Separable) :
    (reciprocalLift m Q).eval (-1) ≠ 0 :=
  eval_ne_zero_of_eq_inv hQ hsep (neg_ne_zero.mpr one_ne_zero) (by rw [inv_neg, inv_one])

/-- For separable `reciprocalLift m Q` (`Q.natDegree = m`), root inversion is fixed-point-free. -/
theorem rootSetInvEquiv_reciprocalLift_ne_self (E : Type*) [Field E] [Algebra F E] {m : ℕ}
    {Q : F[X]} (hQ : Q.natDegree = m) (hsep : (reciprocalLift m Q).Separable)
    (r : (reciprocalLift m Q).rootSet E) :
    IsSelfReciprocal.rootSetInvEquiv E (isSelfReciprocal_reciprocalLift hQ) r ≠ r :=
  IsSelfReciprocal.rootSetInvEquiv_apply_ne_self E (isSelfReciprocal_reciprocalLift hQ)
    (eval_one_reciprocalLift_ne_zero hQ.le hsep)
    (eval_neg_one_reciprocalLift_ne_zero hQ.le hsep) r

/-- Self-reciprocity, degree `2 * m`, non-vanishing at `±1`, and fixed-point-free root inversion for
a separable Joukowsky lift `reciprocalLift m Q` (`Q.natDegree = m`). -/
theorem separable_reciprocalLift_selfReciprocal_props (E : Type*) [Field E] [Algebra F E] {m : ℕ}
    {Q : F[X]} (hQ : Q.natDegree = m) (hsep : (reciprocalLift m Q).Separable) :
    (reciprocalLift m Q).IsSelfReciprocal ∧
      (reciprocalLift m Q).natDegree = 2 * m ∧
      (reciprocalLift m Q).eval 1 ≠ 0 ∧
      (reciprocalLift m Q).eval (-1) ≠ 0 ∧
      ∀ r : (reciprocalLift m Q).rootSet E,
        IsSelfReciprocal.rootSetInvEquiv E (isSelfReciprocal_reciprocalLift hQ) r ≠ r :=
  ⟨isSelfReciprocal_reciprocalLift hQ, natDegree_reciprocalLift hQ,
    eval_one_reciprocalLift_ne_zero hQ.le hsep, eval_neg_one_reciprocalLift_ne_zero hQ.le hsep,
    rootSetInvEquiv_reciprocalLift_ne_self E hQ hsep⟩

end InvInvolution

section JoukowskyProjection

/-- Over any commutative ring `R`, `Q ≠ 0` and `Q.natDegree ≤ m` imply `reciprocalLift m Q ≠ 0`. -/
theorem reciprocalLift_ne_zero {R : Type*} [CommRing R] {m : ℕ} {Q : R[X]}
    (hQ0 : Q ≠ 0) (hQ : Q.natDegree ≤ m) :
    reciprocalLift m Q ≠ 0 := fun h0 ↦
  hQ0 (by rw [← reciprocalTrace_reciprocalLift hQ, h0, map_zero])

variable {F : Type*} [Field F]

/-- Every root `r ∈ (reciprocalLift m Q).rootSet E` (`Q ≠ 0`, `Q.natDegree = m`) satisfies
`r + r⁻¹ ∈ Q.rootSet E`. -/
theorem add_inv_mem_rootSet_of_mem_rootSet_reciprocalLift {E : Type*} [Field E] [Algebra F E]
    {m : ℕ} {Q : F[X]} (hQ0 : Q ≠ 0) (hQ : Q.natDegree = m) {r : E}
    (hr : r ∈ (reciprocalLift m Q).rootSet E) :
    r + r⁻¹ ∈ Q.rootSet E := by
  have hr0 : r ≠ 0 := IsSelfReciprocal.mem_rootSet_ne_zero (isSelfReciprocal_reciprocalLift hQ) hr
  have hP0 : reciprocalLift m Q ≠ 0 := reciprocalLift_ne_zero hQ0 hQ.le
  rw [mem_rootSet_of_ne hP0, aeval_def, ← eval_map, reciprocalLift_map] at hr
  have hQ_map_deg : (Q.map (algebraMap F E)).natDegree ≤ m := by rw [natDegree_map]; exact hQ.le
  have hroot : (Q.map (algebraMap F E)).IsRoot (r + r⁻¹) :=
    (isRoot_reciprocalLift_iff hQ_map_deg hr0).mp hr
  rwa [mem_rootSet_of_ne hQ0, aeval_def, ← eval_map]

/-- The Joukowsky root projection `(reciprocalLift m Q).rootSet E → Q.rootSet E`, `r ↦ r + r⁻¹`. -/
noncomputable def joukowskyRootProj (E : Type*) [Field E] [Algebra F E] {m : ℕ} {Q : F[X]}
    (hQ0 : Q ≠ 0) (hQ : Q.natDegree = m) :
    (reciprocalLift m Q).rootSet E → Q.rootSet E :=
  fun r ↦ ⟨(r : E) + (r : E)⁻¹, add_inv_mem_rootSet_of_mem_rootSet_reciprocalLift hQ0 hQ r.2⟩

/-- Definitional expansion of `PaperLib.Polynomial.joukowskyRootProj`. -/
theorem joukowskyRootProj_def (E : Type*) [Field E] [Algebra F E] {m : ℕ} {Q : F[X]}
    (hQ0 : Q ≠ 0) (hQ : Q.natDegree = m) :
    joukowskyRootProj E hQ0 hQ =
      fun r ↦ ⟨(r : E) + (r : E)⁻¹,
        add_inv_mem_rootSet_of_mem_rootSet_reciprocalLift hQ0 hQ r.2⟩ := by
  unfold joukowskyRootProj
  rfl

/-- Ambient field coercion of `PaperLib.Polynomial.joukowskyRootProj`: `r ↦ r + r⁻¹`. -/
@[simp, grind =]
theorem coe_joukowskyRootProj_apply (E : Type*) [Field E] [Algebra F E] {m : ℕ} {Q : F[X]}
    (hQ0 : Q ≠ 0) (hQ : Q.natDegree = m) (r : (reciprocalLift m Q).rootSet E) :
    (joukowskyRootProj E hQ0 hQ r : E) = (r : E) + (r : E)⁻¹ := by
  unfold joukowskyRootProj
  rfl

private lemma exists_isRoot_reciprocalLift_of_splits {E : Type*} [Field E] [Algebra F E]
    {m : ℕ} {Q : F[X]} (hQ0 : Q ≠ 0) (hQ : Q.natDegree ≤ m)
    (hsplit : ((reciprocalLift m Q).map (algebraMap F E)).Splits) {u : AlgebraicClosure E}
    (hu : ((Q.map (algebraMap F E)).map (algebraMap E (AlgebraicClosure E))).IsRoot u) :
    ∃ r : E, ((reciprocalLift m Q).map (algebraMap F E)).IsRoot r ∧
      algebraMap E (AlgebraicClosure E) (r + r⁻¹) = u := by
  let Ω := AlgebraicClosure E
  have hP_map0 : (reciprocalLift m Q).map (algebraMap F E) ≠ 0 :=
    map_ne_zero (reciprocalLift_ne_zero hQ0 hQ)
  obtain ⟨x, hx0, hsum, _⟩ := exists_joukowsky_preimage u
  have hQ_Ω_deg : ((Q.map (algebraMap F E)).map (algebraMap E Ω)).natDegree ≤ m := by
    rw [natDegree_map, natDegree_map]; exact hQ
  have hx_root : (((reciprocalLift m Q).map (algebraMap F E)).map (algebraMap E Ω)).IsRoot x := by
    rw [reciprocalLift_map, reciprocalLift_map, isRoot_reciprocalLift_iff hQ_Ω_deg hx0, hsum]
    exact hu
  obtain ⟨r, hr_eq⟩ := hsplit.mem_range_of_isRoot hP_map0 hx_root
  have hr_root : ((reciprocalLift m Q).map (algebraMap F E)).IsRoot r := by
    rw [IsRoot.def, ← hr_eq, eval_map_algebraMap, aeval_algebraMap_apply, coe_aeval_eq_eval]
      at hx_root
    exact (map_eq_zero_iff (algebraMap E Ω) (algebraMap E Ω).injective).mp hx_root
  exact ⟨r, hr_root, by rw [map_add, map_inv₀, hr_eq, hsum]⟩

/-- If `Q ≠ 0`, `Q.natDegree ≤ m`, and `reciprocalLift m Q` splits over `E`, then `Q` splits over
`E`. -/
theorem splits_of_splits_reciprocalLift {E : Type*} [Field E] [Algebra F E] {m : ℕ} {Q : F[X]}
    (hQ0 : Q ≠ 0) (hQ : Q.natDegree ≤ m)
    (hsplit : ((reciprocalLift m Q).map (algebraMap F E)).Splits) :
    (Q.map (algebraMap F E)).Splits := by
  let Ω := AlgebraicClosure E
  have hQ_map0 : Q.map (algebraMap F E) ≠ 0 := map_ne_zero hQ0
  refine Splits.of_splits_map (algebraMap E Ω) (IsAlgClosed.splits _) fun u hu ↦ ?_
  have hu_root : ((Q.map (algebraMap F E)).map (algebraMap E Ω)).IsRoot u :=
    (mem_roots (map_ne_zero hQ_map0)).mp hu
  obtain ⟨r, _, hr⟩ := exists_isRoot_reciprocalLift_of_splits hQ0 hQ hsplit hu_root
  exact ⟨r + r⁻¹, hr⟩

/-- For `Q ≠ 0` and `Q.natDegree ≤ m`, `Q` splits over `(reciprocalLift m Q).SplittingField`. -/
theorem splits_in_splittingField_reciprocalLift {m : ℕ} {Q : F[X]} (hQ0 : Q ≠ 0)
    (hQ : Q.natDegree ≤ m) :
    (Q.map (algebraMap F (reciprocalLift m Q).SplittingField)).Splits :=
  splits_of_splits_reciprocalLift hQ0 hQ (SplittingField.splits (reciprocalLift m Q))

/-- The Joukowsky Galois restriction homomorphism `(reciprocalLift m Q).Gal →* Q.Gal`. -/
noncomputable def Gal.restrictReciprocalLift {m : ℕ} {Q : F[X]} (hQ0 : Q ≠ 0)
    (hQ : Q.natDegree ≤ m) : (reciprocalLift m Q).Gal →* Q.Gal :=
  @restrict F _ Q (reciprocalLift m Q).SplittingField _ _
    ⟨splits_in_splittingField_reciprocalLift hQ0 hQ⟩

/-- Definitional expansion of `PaperLib.Polynomial.Gal.restrictReciprocalLift`. -/
theorem Gal.restrictReciprocalLift_def {m : ℕ} {Q : F[X]} (hQ0 : Q ≠ 0)
    (hQ : Q.natDegree ≤ m) :
    Gal.restrictReciprocalLift hQ0 hQ =
      @restrict F _ Q (reciprocalLift m Q).SplittingField _ _
        ⟨splits_in_splittingField_reciprocalLift hQ0 hQ⟩ := by
  unfold Gal.restrictReciprocalLift
  rfl

/-- For `Q ≠ 0` and `Q.natDegree ≤ m`,
`PaperLib.Polynomial.Gal.restrictReciprocalLift hQ0 hQ` is surjective. -/
theorem Gal.restrictReciprocalLift_surjective {m : ℕ} {Q : F[X]} (hQ0 : Q ≠ 0)
    (hQ : Q.natDegree ≤ m) :
    Function.Surjective (Gal.restrictReciprocalLift hQ0 hQ) := by
  let : Fact ((Q.map (algebraMap F (reciprocalLift m Q).SplittingField)).Splits) :=
    ⟨splits_in_splittingField_reciprocalLift hQ0 hQ⟩
  exact restrict_surjective Q (reciprocalLift m Q).SplittingField

/-- Invariance of `PaperLib.Polynomial.joukowskyRootProj` under
`PaperLib.Polynomial.IsSelfReciprocal.rootSetInvEquiv`. -/
@[simp]
theorem joukowskyRootProj_rootSetInvEquiv (E : Type*) [Field E] [Algebra F E] {m : ℕ} {Q : F[X]}
    (hQ0 : Q ≠ 0) (hQ : Q.natDegree = m) (r : (reciprocalLift m Q).rootSet E) :
    joukowskyRootProj E hQ0 hQ
        (IsSelfReciprocal.rootSetInvEquiv E (isSelfReciprocal_reciprocalLift hQ) r) =
      joukowskyRootProj E hQ0 hQ r := by
  apply Subtype.ext
  rw [coe_joukowskyRootProj_apply, coe_joukowskyRootProj_apply,
    IsSelfReciprocal.coe_rootSetInvEquiv_apply, inv_inv, add_comm]

/-- Fiber pairing: `joukowskyRootProj` agrees on `r₁, r₂` iff `r₁ = r₂` or `r₁ = r₂⁻¹`. -/
theorem joukowskyRootProj_eq_iff (E : Type*) [Field E] [Algebra F E] {m : ℕ} {Q : F[X]}
    (hQ0 : Q ≠ 0) (hQ : Q.natDegree = m) (r₁ r₂ : (reciprocalLift m Q).rootSet E) :
    joukowskyRootProj E hQ0 hQ r₁ = joukowskyRootProj E hQ0 hQ r₂ ↔
      r₁ = r₂ ∨
        r₁ = IsSelfReciprocal.rootSetInvEquiv E (isSelfReciprocal_reciprocalLift hQ) r₂ := by
  have hr₁ : (r₁ : E) ≠ 0 :=
    IsSelfReciprocal.mem_rootSet_ne_zero (isSelfReciprocal_reciprocalLift hQ) r₁.2
  have hr₂ : (r₂ : E) ≠ 0 :=
    IsSelfReciprocal.mem_rootSet_ne_zero (isSelfReciprocal_reciprocalLift hQ) r₂.2
  rw [Subtype.ext_iff, coe_joukowskyRootProj_apply, coe_joukowskyRootProj_apply,
    Subtype.ext_iff, Subtype.ext_iff, IsSelfReciprocal.coe_rootSetInvEquiv_apply]
  refine ⟨fun h ↦ ?_, ?_⟩
  · have hfac : ((r₁ : E) - r₂) * ((r₁ : E) * r₂ - 1) = 0 := by
      have h1 : (r₁ : E) * (r₁ : E)⁻¹ = 1 := mul_inv_cancel₀ hr₁
      have h2 : (r₂ : E) * (r₂ : E)⁻¹ = 1 := mul_inv_cancel₀ hr₂
      calc ((r₁ : E) - r₂) * ((r₁ : E) * r₂ - 1)
          = (r₁ : E) * r₂ * ((r₁ + (r₁ : E)⁻¹) - (r₂ + (r₂ : E)⁻¹)) -
              r₂ * ((r₁ : E) * (r₁ : E)⁻¹ - 1) + r₁ * ((r₂ : E) * (r₂ : E)⁻¹ - 1) := by ring
        _ = 0 := by rw [h, h1, h2]; ring
    rcases mul_eq_zero.mp hfac with hsub | hmul
    · exact Or.inl (sub_eq_zero.mp hsub)
    · exact Or.inr (mul_right_cancel₀ hr₂ (by rw [inv_mul_cancel₀ hr₂]; exact sub_eq_zero.mp hmul))
  · rintro (h | h)
    · rw [h]
    · rw [h, inv_inv, add_comm]

/-- When `reciprocalLift m Q` splits over `E`, `joukowskyRootProj E hQ0 hQ` is surjective. -/
theorem joukowskyRootProj_surjective (E : Type*) [Field E] [Algebra F E] {m : ℕ} {Q : F[X]}
    (hQ0 : Q ≠ 0) (hQ : Q.natDegree = m)
    (hsplit : ((reciprocalLift m Q).map (algebraMap F E)).Splits) :
    Function.Surjective (joukowskyRootProj E hQ0 hQ) := by
  intro u
  let Ω := AlgebraicClosure E
  have hu_eval : (Q.map (algebraMap F E)).eval (u : E) = 0 := by
    rw [eval_map, ← aeval_def]; exact aeval_eq_zero_of_mem_rootSet u.2
  have hu_root : ((Q.map (algebraMap F E)).map (algebraMap E Ω)).IsRoot (algebraMap E Ω u) := by
    rw [IsRoot.def, eval_map_algebraMap, aeval_algebraMap_apply, coe_aeval_eq_eval, hu_eval,
      map_zero]
  obtain ⟨r, hr_root, hr_eq⟩ := exists_isRoot_reciprocalLift_of_splits hQ0 hQ.le hsplit hu_root
  have hr_mem : r ∈ (reciprocalLift m Q).rootSet E := by
    rw [mem_rootSet_of_ne (reciprocalLift_ne_zero hQ0 hQ.le), aeval_def, ← eval_map]
    exact hr_root
  refine ⟨⟨r, hr_mem⟩, Subtype.ext ?_⟩
  rw [coe_joukowskyRootProj_apply]
  exact (algebraMap E Ω).injective hr_eq

/-- Galois equivariance of `joukowskyRootProj` with respect to
`PaperLib.Polynomial.Gal.restrictReciprocalLift`. -/
theorem joukowskyRootProj_smul {m : ℕ} {Q : F[X]} (hQ0 : Q ≠ 0) (hQ : Q.natDegree = m)
    [Fact ((Q.map (algebraMap F (reciprocalLift m Q).SplittingField)).Splits)]
    (σ : (reciprocalLift m Q).Gal)
    (r : (reciprocalLift m Q).rootSet (reciprocalLift m Q).SplittingField) :
    joukowskyRootProj (reciprocalLift m Q).SplittingField hQ0 hQ (σ • r) =
      Gal.restrictReciprocalLift hQ0 hQ.le σ •
        joukowskyRootProj (reciprocalLift m Q).SplittingField hQ0 hQ r := by
  apply Subtype.ext
  have hres : ((Gal.restrictReciprocalLift hQ0 hQ.le σ •
      joukowskyRootProj (reciprocalLift m Q).SplittingField hQ0 hQ r :
        Q.rootSet (reciprocalLift m Q).SplittingField) :
          (reciprocalLift m Q).SplittingField) =
      σ (joukowskyRootProj (reciprocalLift m Q).SplittingField hQ0 hQ r :
        (reciprocalLift m Q).SplittingField) :=
    restrict_smul σ (joukowskyRootProj (reciprocalLift m Q).SplittingField hQ0 hQ r)
  rw [hres, coe_joukowskyRootProj_apply, coe_joukowskyRootProj_apply, coe_smul,
    map_add, map_inv₀]

/-- Kernel characterization of `PaperLib.Polynomial.Gal.restrictReciprocalLift`: `σ` lies in the
kernel iff every root `r` of `reciprocalLift m Q` is mapped to `r` or `r⁻¹`. -/
theorem Gal.mem_ker_restrictReciprocalLift_iff {m : ℕ} {Q : F[X]} (hQ0 : Q ≠ 0)
    (hQ : Q.natDegree = m) {σ : (reciprocalLift m Q).Gal} :
    σ ∈ (Gal.restrictReciprocalLift hQ0 hQ.le).ker ↔
      ∀ r : (reciprocalLift m Q).rootSet (reciprocalLift m Q).SplittingField,
        σ • r = r ∨ σ • r = IsSelfReciprocal.rootSetInvEquiv
          (reciprocalLift m Q).SplittingField (isSelfReciprocal_reciprocalLift hQ) r := by
  let L := (reciprocalLift m Q).SplittingField
  let : Fact ((Q.map (algebraMap F L)).Splits) :=
    ⟨splits_in_splittingField_reciprocalLift hQ0 hQ.le⟩
  rw [MonoidHom.mem_ker, ← (galActionHom_injective Q L).eq_iff, map_one, Equiv.ext_iff]
  have hsurj : Function.Surjective (joukowskyRootProj L hQ0 hQ) :=
    joukowskyRootProj_surjective L hQ0 hQ (SplittingField.splits (reciprocalLift m Q))
  rw [hsurj.forall]
  refine forall_congr' fun r ↦ ?_
  change (Gal.restrictReciprocalLift hQ0 hQ.le σ • joukowskyRootProj L hQ0 hQ r : Q.rootSet L) =
    joukowskyRootProj L hQ0 hQ r ↔ _
  rw [← joukowskyRootProj_smul hQ0 hQ σ r, joukowskyRootProj_eq_iff]

/-- Every element in `(PaperLib.Polynomial.Gal.restrictReciprocalLift hQ0 hQ.le).ker` satisfies
`σ ^ 2 = 1`. -/
theorem Gal.sq_eq_one_of_mem_ker_restrictReciprocalLift {m : ℕ} {Q : F[X]} (hQ0 : Q ≠ 0)
    (hQ : Q.natDegree = m) {σ : (reciprocalLift m Q).Gal}
    (hσ : σ ∈ (Gal.restrictReciprocalLift hQ0 hQ.le).ker) :
    σ ^ 2 = 1 := by
  have hker := (Gal.mem_ker_restrictReciprocalLift_iff hQ0 hQ).mp hσ
  ext x hx
  rw [sq, ← smul_eq_apply, mul_smul, smul_eq_apply, smul_eq_apply]
  change _ = x
  rcases hker ⟨x, hx⟩ with hfix | hinv
  · have h1 : σ x = x := Subtype.ext_iff.mp hfix
    rw [h1, h1]
  · have h1 : σ x = x⁻¹ := Subtype.ext_iff.mp hinv
    rw [h1, map_inv₀, h1, inv_inv]

end JoukowskyProjection

section WreathEmbedding

variable {F : Type*} [Field F]

/-- Separability of `reciprocalLift m Q` forces `Q ≠ 0`. -/
theorem ne_zero_of_separable_reciprocalLift {m : ℕ} {Q : F[X]}
    (hsep : (reciprocalLift m Q).Separable) : Q ≠ 0 := by
  rintro rfl; rw [map_zero] at hsep; exact not_separable_zero hsep

/-- If `Q.natDegree = m` and `reciprocalLift m Q` is separable over `F`, then `Q` is separable. -/
theorem separable_of_separable_reciprocalLift {m : ℕ} {Q : F[X]} (hQ : Q.natDegree = m)
    (hsep : (reciprocalLift m Q).Separable) : Q.Separable := by
  let Ω := AlgebraicClosure F
  have hmap_sep : (reciprocalLift m (Q.map (algebraMap F Ω))).Separable := by
    rw [← reciprocalLift_map]; exact (separable_map (algebraMap F Ω)).mpr hsep
  have hQ_deg : (Q.map (algebraMap F Ω)).natDegree = m := by rw [natDegree_map, hQ]
  exact (separable_map (algebraMap F Ω)).mp ((separable_reciprocalLift_iff hQ_deg).mp hmap_sep).1

/-- Chosen section `Q.rootSet L → (reciprocalLift m Q).rootSet L` of `joukowskyRootProj`. -/
noncomputable def joukowskyRootSection {m : ℕ} {Q : F[X]} (hQ0 : Q ≠ 0) (hQ : Q.natDegree = m) :
    Q.rootSet (reciprocalLift m Q).SplittingField →
      (reciprocalLift m Q).rootSet (reciprocalLift m Q).SplittingField :=
  Function.surjInv
    (joukowskyRootProj_surjective (reciprocalLift m Q).SplittingField hQ0 hQ
      (SplittingField.splits (reciprocalLift m Q)))

/-- Definitional expansion of `PaperLib.Polynomial.joukowskyRootSection`. -/
theorem joukowskyRootSection_def {m : ℕ} {Q : F[X]} (hQ0 : Q ≠ 0) (hQ : Q.natDegree = m) :
    joukowskyRootSection hQ0 hQ =
      Function.surjInv
        (joukowskyRootProj_surjective (reciprocalLift m Q).SplittingField hQ0 hQ
          (SplittingField.splits (reciprocalLift m Q))) := by
  unfold joukowskyRootSection
  rfl

/-- `PaperLib.Polynomial.joukowskyRootSection` is a right inverse to
`PaperLib.Polynomial.joukowskyRootProj`. -/
theorem joukowskyRootSection_rightInverse {m : ℕ} {Q : F[X]} (hQ0 : Q ≠ 0)
    (hQ : Q.natDegree = m) :
    Function.RightInverse (joukowskyRootSection hQ0 hQ)
      (joukowskyRootProj (reciprocalLift m Q).SplittingField hQ0 hQ) :=
  Function.rightInverse_surjInv
    (joukowskyRootProj_surjective (reciprocalLift m Q).SplittingField hQ0 hQ
      (SplittingField.splits (reciprocalLift m Q)))

/-- Existence of a right-inverse section to `PaperLib.Polynomial.joukowskyRootProj` over
`SplittingField`. -/
theorem exists_rightInverse_joukowskyRootProj {m : ℕ} {Q : F[X]} (hQ0 : Q ≠ 0)
    (hQ : Q.natDegree = m) :
    ∃ s : Q.rootSet (reciprocalLift m Q).SplittingField →
      (reciprocalLift m Q).rootSet (reciprocalLift m Q).SplittingField,
      Function.RightInverse s (joukowskyRootProj (reciprocalLift m Q).SplittingField hQ0 hQ) :=
  ⟨joukowskyRootSection hQ0 hQ, joukowskyRootSection_rightInverse hQ0 hQ⟩

/-- Applying `PaperLib.Polynomial.joukowskyRootProj` to `PaperLib.Polynomial.joukowskyRootSection`
recovers `u`. -/
@[simp, grind =]
theorem joukowskyRootProj_joukowskyRootSection {m : ℕ} {Q : F[X]} (hQ0 : Q ≠ 0)
    (hQ : Q.natDegree = m) (u : Q.rootSet (reciprocalLift m Q).SplittingField) :
    joukowskyRootProj (reciprocalLift m Q).SplittingField hQ0 hQ
      (joukowskyRootSection hQ0 hQ u) = u :=
  joukowskyRootSection_rightInverse hQ0 hQ u

/-- Fiber-grid equivalence `(reciprocalLift m Q).rootSet E ≃ Q.rootSet E × Fin 2` associated with a
section `s` of `PaperLib.Polynomial.joukowskyRootProj`, mapping `(u, 0) ↦ s u` and
`(u, 1) ↦ (s u)⁻¹`. -/
noncomputable def joukowskyRootGridEquivOfSection {E : Type*} [Field E] [Algebra F E] {m : ℕ}
    {Q : F[X]} (hQ : Q.natDegree = m) (hsep : (reciprocalLift m Q).Separable)
    {s : Q.rootSet E → (reciprocalLift m Q).rootSet E}
    (hs : Function.RightInverse s
      (joukowskyRootProj E (ne_zero_of_separable_reciprocalLift hsep) hQ)) :
    (reciprocalLift m Q).rootSet E ≃ Q.rootSet E × Fin 2 :=
  let hQ0 := ne_zero_of_separable_reciprocalLift hsep
  let ι := IsSelfReciprocal.rootSetInvEquiv E (isSelfReciprocal_reciprocalLift hQ)
  let dec := Classical.decEq ((reciprocalLift m Q).rootSet E)
  { toFun := fun r ↦
      (joukowskyRootProj E hQ0 hQ r,
        @ite _ (r = s (joukowskyRootProj E hQ0 hQ r)) (dec _ _) 0 1)
    invFun := fun p ↦ Fin.cases (s p.1) (fun _ ↦ ι (s p.1)) p.2
    left_inv := fun r ↦ by
      dsimp only
      split_ifs with hr
      · exact hr.symm
      · have heq : joukowskyRootProj E hQ0 hQ r =
            joukowskyRootProj E hQ0 hQ (s (joukowskyRootProj E hQ0 hQ r)) := (hs _).symm
        exact ((joukowskyRootProj_eq_iff E hQ0 hQ r _).mp heq).resolve_left hr |>.symm
    right_inv := fun ⟨u, j⟩ ↦ by
      fin_cases j
      · change (joukowskyRootProj E hQ0 hQ (s u),
          @ite _ (s u = s (joukowskyRootProj E hQ0 hQ (s u))) (dec _ _) (0 : Fin 2) 1) = (u, 0)
        rw [hs u, ite_eq_left rfl]
      · change (joukowskyRootProj E hQ0 hQ (ι (s u)),
          @ite _ (ι (s u) = s (joukowskyRootProj E hQ0 hQ (ι (s u)))) (dec _ _) (0 : Fin 2) 1) =
            (u, 1)
        rw [joukowskyRootProj_rootSetInvEquiv, hs u,
          ite_eq_right (rootSetInvEquiv_reciprocalLift_ne_self E hQ hsep (s u))] }

/-- Definitional action of `(joukowskyRootGridEquivOfSection hQ hsep hs).symm`. -/
theorem joukowskyRootGridEquivOfSection_def {E : Type*} [Field E] [Algebra F E] {m : ℕ}
    {Q : F[X]} (hQ : Q.natDegree = m) (hsep : (reciprocalLift m Q).Separable)
    {s : Q.rootSet E → (reciprocalLift m Q).rootSet E}
    (hs : Function.RightInverse s
      (joukowskyRootProj E (ne_zero_of_separable_reciprocalLift hsep) hQ))
    (p : Q.rootSet E × Fin 2) :
    (joukowskyRootGridEquivOfSection hQ hsep hs).symm p =
      Fin.cases (s p.1)
        (fun _ ↦ IsSelfReciprocal.rootSetInvEquiv E (isSelfReciprocal_reciprocalLift hQ) (s p.1))
        p.2 := by
  unfold joukowskyRootGridEquivOfSection
  rfl

/-- The first coordinate of `PaperLib.Polynomial.joukowskyRootGridEquivOfSection` is
`PaperLib.Polynomial.joukowskyRootProj`. -/
@[simp, grind =]
theorem joukowskyRootGridEquivOfSection_fst {E : Type*} [Field E] [Algebra F E] {m : ℕ}
    {Q : F[X]} (hQ : Q.natDegree = m) (hsep : (reciprocalLift m Q).Separable)
    {s : Q.rootSet E → (reciprocalLift m Q).rootSet E}
    (hs : Function.RightInverse s
      (joukowskyRootProj E (ne_zero_of_separable_reciprocalLift hsep) hQ))
    (r : (reciprocalLift m Q).rootSet E) :
    (joukowskyRootGridEquivOfSection hQ hsep hs r).1 =
      joukowskyRootProj E (ne_zero_of_separable_reciprocalLift hsep) hQ r := by
  unfold joukowskyRootGridEquivOfSection
  rfl

/-- `(PaperLib.Polynomial.joukowskyRootGridEquivOfSection ...).symm` sends `(u, 0)` to `s u`. -/
@[simp, grind =]
theorem joukowskyRootGridEquivOfSection_symm_zero {E : Type*} [Field E] [Algebra F E] {m : ℕ}
    {Q : F[X]} (hQ : Q.natDegree = m) (hsep : (reciprocalLift m Q).Separable)
    {s : Q.rootSet E → (reciprocalLift m Q).rootSet E}
    (hs : Function.RightInverse s
      (joukowskyRootProj E (ne_zero_of_separable_reciprocalLift hsep) hQ))
    (u : Q.rootSet E) :
    (joukowskyRootGridEquivOfSection hQ hsep hs).symm (u, 0) = s u := by
  unfold joukowskyRootGridEquivOfSection
  rfl

/-- `(PaperLib.Polynomial.joukowskyRootGridEquivOfSection ...).symm` sends `(u, 1)` to
`(s u)⁻¹`. -/
@[simp, grind =]
theorem joukowskyRootGridEquivOfSection_symm_one {E : Type*} [Field E] [Algebra F E] {m : ℕ}
    {Q : F[X]} (hQ : Q.natDegree = m) (hsep : (reciprocalLift m Q).Separable)
    {s : Q.rootSet E → (reciprocalLift m Q).rootSet E}
    (hs : Function.RightInverse s
      (joukowskyRootProj E (ne_zero_of_separable_reciprocalLift hsep) hQ))
    (u : Q.rootSet E) :
    (joukowskyRootGridEquivOfSection hQ hsep hs).symm (u, 1) =
      IsSelfReciprocal.rootSetInvEquiv E (isSelfReciprocal_reciprocalLift hQ) (s u) := by
  unfold joukowskyRootGridEquivOfSection
  rfl

/-- Canonical fiber-grid equivalence `(reciprocalLift m Q).rootSet L ≃ Q.rootSet L × Fin 2` over
`L = (reciprocalLift m Q).SplittingField`. -/
noncomputable def joukowskyRootGridEquiv {m : ℕ} {Q : F[X]} (hQ : Q.natDegree = m)
    (hsep : (reciprocalLift m Q).Separable) :
    (reciprocalLift m Q).rootSet (reciprocalLift m Q).SplittingField ≃
      Q.rootSet (reciprocalLift m Q).SplittingField × Fin 2 :=
  joukowskyRootGridEquivOfSection hQ hsep
    (joukowskyRootSection_rightInverse (ne_zero_of_separable_reciprocalLift hsep) hQ)

/-- Definitional expansion of `PaperLib.Polynomial.joukowskyRootGridEquiv`. -/
theorem joukowskyRootGridEquiv_def {m : ℕ} {Q : F[X]} (hQ : Q.natDegree = m)
    (hsep : (reciprocalLift m Q).Separable) :
    joukowskyRootGridEquiv hQ hsep =
      joukowskyRootGridEquivOfSection hQ hsep
        (joukowskyRootSection_rightInverse (ne_zero_of_separable_reciprocalLift hsep) hQ) := by
  unfold joukowskyRootGridEquiv
  rfl

/-- The first coordinate of `PaperLib.Polynomial.joukowskyRootGridEquiv` is
`PaperLib.Polynomial.joukowskyRootProj`. -/
@[simp, grind =]
theorem joukowskyRootGridEquiv_fst {m : ℕ} {Q : F[X]} (hQ : Q.natDegree = m)
    (hsep : (reciprocalLift m Q).Separable)
    (r : (reciprocalLift m Q).rootSet (reciprocalLift m Q).SplittingField) :
    (joukowskyRootGridEquiv hQ hsep r).1 =
      joukowskyRootProj (reciprocalLift m Q).SplittingField
        (ne_zero_of_separable_reciprocalLift hsep) hQ r := by
  unfold joukowskyRootGridEquiv
  exact joukowskyRootGridEquivOfSection_fst hQ hsep _ r

/-- `(PaperLib.Polynomial.joukowskyRootGridEquiv hQ hsep).symm` sends `(u, 0)` to the canonical
section value `joukowskyRootSection _ hQ u`. -/
@[simp, grind =]
theorem joukowskyRootGridEquiv_symm_zero {m : ℕ} {Q : F[X]} (hQ : Q.natDegree = m)
    (hsep : (reciprocalLift m Q).Separable)
    (u : Q.rootSet (reciprocalLift m Q).SplittingField) :
    (joukowskyRootGridEquiv hQ hsep).symm (u, 0) =
      joukowskyRootSection (ne_zero_of_separable_reciprocalLift hsep) hQ u := by
  unfold joukowskyRootGridEquiv
  exact joukowskyRootGridEquivOfSection_symm_zero hQ hsep _ u

/-- `(PaperLib.Polynomial.joukowskyRootGridEquiv hQ hsep).symm` sends `(u, 1)` to the reciprocal
of the canonical section value `joukowskyRootSection _ hQ u`. -/
@[simp, grind =]
theorem joukowskyRootGridEquiv_symm_one {m : ℕ} {Q : F[X]} (hQ : Q.natDegree = m)
    (hsep : (reciprocalLift m Q).Separable)
    (u : Q.rootSet (reciprocalLift m Q).SplittingField) :
    (joukowskyRootGridEquiv hQ hsep).symm (u, 1) =
      IsSelfReciprocal.rootSetInvEquiv (reciprocalLift m Q).SplittingField
        (isSelfReciprocal_reciprocalLift hQ)
        (joukowskyRootSection (ne_zero_of_separable_reciprocalLift hsep) hQ u) := by
  unfold joukowskyRootGridEquiv
  exact joukowskyRootGridEquivOfSection_symm_one hQ hsep _ u

/-- Conjugating the Galois permutation action along `joukowskyRootGridEquivOfSection` lands inside
the range of `TauCeti.WreathProduct.imprimitiveToPerm`. -/
theorem Gal.permCongrHom_joukowskyRootGridEquivOfSection_mem_range {m : ℕ} {Q : F[X]}
    (hQ : Q.natDegree = m) (hsep : (reciprocalLift m Q).Separable)
    {s : Q.rootSet (reciprocalLift m Q).SplittingField →
      (reciprocalLift m Q).rootSet (reciprocalLift m Q).SplittingField}
    (hs : Function.RightInverse s
      (joukowskyRootProj (reciprocalLift m Q).SplittingField
        (ne_zero_of_separable_reciprocalLift hsep) hQ))
    (σ : (reciprocalLift m Q).Gal) :
    (joukowskyRootGridEquivOfSection hQ hsep hs).permCongrHom (MulAction.toPerm σ) ∈
      (TauCeti.WreathProduct.imprimitiveToPerm (Equiv.Perm (Fin 2))
        (Q.rootSet (reciprocalLift m Q).SplittingField) (Fin 2)).range := by
  let L := (reciprocalLift m Q).SplittingField
  let hQ0 := ne_zero_of_separable_reciprocalLift hsep
  let : Fact ((Q.map (algebraMap F L)).Splits) :=
    ⟨splits_in_splittingField_reciprocalLift hQ0 hQ.le⟩
  refine TauCeti.WreathProduct.mem_range_imprimitiveToPerm_iff.mpr
    ⟨galActionHom Q L (Gal.restrictReciprocalLift hQ0 hQ.le σ), fun p ↦ ?_⟩
  change joukowskyRootProj L hQ0 hQ
      (σ • (joukowskyRootGridEquivOfSection hQ hsep hs).symm p) =
    Gal.restrictReciprocalLift hQ0 hQ.le σ • p.1
  rw [joukowskyRootProj_smul hQ0 hQ σ ((joukowskyRootGridEquivOfSection hQ hsep hs).symm p)]
  rw [show joukowskyRootProj L hQ0 hQ ((joukowskyRootGridEquivOfSection hQ hsep hs).symm p) = p.1
    from congr_arg Prod.fst ((joukowskyRootGridEquivOfSection hQ hsep hs).apply_symm_apply p)]

/-- Hyperoctahedral wreath embedding of `(reciprocalLift m Q).Gal` associated with a section `s` of
`PaperLib.Polynomial.joukowskyRootProj`. -/
noncomputable def Gal.joukowskyWreathHomOfSection {m : ℕ} {Q : F[X]} (hQ : Q.natDegree = m)
    (hsep : (reciprocalLift m Q).Separable)
    {s : Q.rootSet (reciprocalLift m Q).SplittingField →
      (reciprocalLift m Q).rootSet (reciprocalLift m Q).SplittingField}
    (hs : Function.RightInverse s
      (joukowskyRootProj (reciprocalLift m Q).SplittingField
        (ne_zero_of_separable_reciprocalLift hsep) hQ)) :
    (reciprocalLift m Q).Gal →*
      TauCeti.WreathProduct (Equiv.Perm (Fin 2))
        (Q.rootSet (reciprocalLift m Q).SplittingField) :=
  (MonoidHom.ofInjective (TauCeti.WreathProduct.imprimitiveToPerm_injective
    (Equiv.Perm (Fin 2)) (Q.rootSet (reciprocalLift m Q).SplittingField)
      (Fin 2))).symm.toMonoidHom.comp
    (((joukowskyRootGridEquivOfSection hQ hsep hs).permCongrHom.toMonoidHom.comp
      (MulAction.toPermHom (reciprocalLift m Q).Gal
        ((reciprocalLift m Q).rootSet (reciprocalLift m Q).SplittingField))).codRestrict _
      (Gal.permCongrHom_joukowskyRootGridEquivOfSection_mem_range hQ hsep hs))

/-- Passing `PaperLib.Polynomial.Gal.joukowskyWreathHomOfSection hQ hsep hs σ` through
`TauCeti.WreathProduct.imprimitiveToPerm` recovers the conjugated Galois root permutation. -/
@[simp]
theorem Gal.imprimitiveToPerm_joukowskyWreathHomOfSection {m : ℕ} {Q : F[X]}
    (hQ : Q.natDegree = m) (hsep : (reciprocalLift m Q).Separable)
    {s : Q.rootSet (reciprocalLift m Q).SplittingField →
      (reciprocalLift m Q).rootSet (reciprocalLift m Q).SplittingField}
    (hs : Function.RightInverse s
      (joukowskyRootProj (reciprocalLift m Q).SplittingField
        (ne_zero_of_separable_reciprocalLift hsep) hQ))
    (σ : (reciprocalLift m Q).Gal) :
    TauCeti.WreathProduct.imprimitiveToPerm (Equiv.Perm (Fin 2))
      (Q.rootSet (reciprocalLift m Q).SplittingField) (Fin 2)
      (Gal.joukowskyWreathHomOfSection hQ hsep hs σ) =
      (joukowskyRootGridEquivOfSection hQ hsep hs).permCongrHom (MulAction.toPerm σ) := by
  unfold Gal.joukowskyWreathHomOfSection
  exact MonoidHom.apply_ofInjective_symm
    (TauCeti.WreathProduct.imprimitiveToPerm_injective (Equiv.Perm (Fin 2))
      (Q.rootSet (reciprocalLift m Q).SplittingField) (Fin 2))
    ⟨_, Gal.permCongrHom_joukowskyRootGridEquivOfSection_mem_range hQ hsep hs σ⟩

/-- `PaperLib.Polynomial.Gal.joukowskyWreathHomOfSection` is injective for every section `s`. -/
theorem Gal.joukowskyWreathHomOfSection_injective {m : ℕ} {Q : F[X]}
    (hQ : Q.natDegree = m) (hsep : (reciprocalLift m Q).Separable)
    {s : Q.rootSet (reciprocalLift m Q).SplittingField →
      (reciprocalLift m Q).rootSet (reciprocalLift m Q).SplittingField}
    (hs : Function.RightInverse s
      (joukowskyRootProj (reciprocalLift m Q).SplittingField
        (ne_zero_of_separable_reciprocalLift hsep) hQ)) :
    Function.Injective (Gal.joukowskyWreathHomOfSection hQ hsep hs) := by
  intro σ₁ σ₂ h
  have himp := congr_arg (TauCeti.WreathProduct.imprimitiveToPerm (Equiv.Perm (Fin 2))
    (Q.rootSet (reciprocalLift m Q).SplittingField) (Fin 2)) h
  rw [imprimitiveToPerm_joukowskyWreathHomOfSection,
    imprimitiveToPerm_joukowskyWreathHomOfSection] at himp
  have hperm := (joukowskyRootGridEquivOfSection hQ hsep hs).permCongrHom.injective himp
  ext x hx
  exact Subtype.ext_iff.mp (Equiv.ext_iff.mp hperm ⟨x, hx⟩)

/-- Top permutation component of `Gal.joukowskyWreathHomOfSection` on `Q.rootSet L`. -/
theorem Gal.joukowskyWreathHomOfSection_right {m : ℕ} {Q : F[X]}
    (hQ : Q.natDegree = m) (hsep : (reciprocalLift m Q).Separable)
    [Fact ((Q.map (algebraMap F (reciprocalLift m Q).SplittingField)).Splits)]
    {s : Q.rootSet (reciprocalLift m Q).SplittingField →
      (reciprocalLift m Q).rootSet (reciprocalLift m Q).SplittingField}
    (hs : Function.RightInverse s
      (joukowskyRootProj (reciprocalLift m Q).SplittingField
        (ne_zero_of_separable_reciprocalLift hsep) hQ))
    (σ : (reciprocalLift m Q).Gal) :
    (Gal.joukowskyWreathHomOfSection hQ hsep hs σ).right =
      galActionHom Q (reciprocalLift m Q).SplittingField
        (Gal.restrictReciprocalLift (ne_zero_of_separable_reciprocalLift hsep) hQ.le σ) := by
  let L := (reciprocalLift m Q).SplittingField
  let hQ0 := ne_zero_of_separable_reciprocalLift hsep
  refine Equiv.ext fun u ↦ ?_
  have h := congr_arg (fun π ↦ (π (u, (0 : Fin 2))).1)
    (Gal.imprimitiveToPerm_joukowskyWreathHomOfSection hQ hsep hs σ)
  rw [TauCeti.WreathProduct.imprimitiveToPerm_apply] at h
  have h_rhs : (((joukowskyRootGridEquivOfSection hQ hsep hs).permCongrHom (MulAction.toPerm σ))
      (u, (0 : Fin 2))).1 = joukowskyRootProj L hQ0 hQ (σ • s u) := rfl
  rwa [h_rhs, joukowskyRootProj_smul hQ0 hQ σ (s u), hs u] at h

/-- Preimage of the base group `SemidirectProduct.inl.range` under
`PaperLib.Polynomial.Gal.joukowskyWreathHomOfSection`. -/
theorem Gal.comap_joukowskyWreathHomOfSection_range_inl {m : ℕ} {Q : F[X]}
    (hQ : Q.natDegree = m) (hsep : (reciprocalLift m Q).Separable)
    {s : Q.rootSet (reciprocalLift m Q).SplittingField →
      (reciprocalLift m Q).rootSet (reciprocalLift m Q).SplittingField}
    (hs : Function.RightInverse s
      (joukowskyRootProj (reciprocalLift m Q).SplittingField
        (ne_zero_of_separable_reciprocalLift hsep) hQ)) :
    (SemidirectProduct.inl.range).comap (Gal.joukowskyWreathHomOfSection hQ hsep hs) =
      (Gal.restrictReciprocalLift (ne_zero_of_separable_reciprocalLift hsep) hQ.le).ker := by
  let L := (reciprocalLift m Q).SplittingField
  let hQ0 := ne_zero_of_separable_reciprocalLift hsep
  let : Fact ((Q.map (algebraMap F L)).Splits) :=
    ⟨splits_in_splittingField_reciprocalLift hQ0 hQ.le⟩
  ext σ
  rw [Subgroup.mem_comap, SemidirectProduct.range_inl_eq_ker_rightHom, MonoidHom.mem_ker,
    SemidirectProduct.rightHom_eq_right, Gal.joukowskyWreathHomOfSection_right hQ hsep hs σ,
    MonoidHom.mem_ker, ← (galActionHom_injective Q L).eq_iff, map_one]

/-- Canonical injective hyperoctahedral wreath homomorphism for a separable Joukowsky lift. -/
noncomputable def Gal.joukowskyWreathHom {m : ℕ} {Q : F[X]} (hQ : Q.natDegree = m)
    (hsep : (reciprocalLift m Q).Separable) :
    (reciprocalLift m Q).Gal →*
      TauCeti.WreathProduct (Equiv.Perm (Fin 2))
        (Q.rootSet (reciprocalLift m Q).SplittingField) :=
  Gal.joukowskyWreathHomOfSection hQ hsep
    (joukowskyRootSection_rightInverse (ne_zero_of_separable_reciprocalLift hsep) hQ)

/-- Definitional expansion of `PaperLib.Polynomial.Gal.joukowskyWreathHom`. -/
theorem Gal.joukowskyWreathHom_def {m : ℕ} {Q : F[X]} (hQ : Q.natDegree = m)
    (hsep : (reciprocalLift m Q).Separable) :
    Gal.joukowskyWreathHom hQ hsep =
      Gal.joukowskyWreathHomOfSection hQ hsep
        (joukowskyRootSection_rightInverse (ne_zero_of_separable_reciprocalLift hsep) hQ) := by
  unfold Gal.joukowskyWreathHom
  rfl

/-- Passing `PaperLib.Polynomial.Gal.joukowskyWreathHom hQ hsep σ` through
`TauCeti.WreathProduct.imprimitiveToPerm` recovers the conjugated Galois root permutation. -/
@[simp]
theorem Gal.imprimitiveToPerm_joukowskyWreathHom {m : ℕ} {Q : F[X]} (hQ : Q.natDegree = m)
    (hsep : (reciprocalLift m Q).Separable) (σ : (reciprocalLift m Q).Gal) :
    TauCeti.WreathProduct.imprimitiveToPerm (Equiv.Perm (Fin 2))
      (Q.rootSet (reciprocalLift m Q).SplittingField) (Fin 2)
      (Gal.joukowskyWreathHom hQ hsep σ) =
      (joukowskyRootGridEquiv hQ hsep).permCongrHom (MulAction.toPerm σ) :=
  Gal.imprimitiveToPerm_joukowskyWreathHomOfSection hQ hsep _ σ

/-- `PaperLib.Polynomial.Gal.joukowskyWreathHom` is injective. -/
theorem Gal.joukowskyWreathHom_injective {m : ℕ} {Q : F[X]} (hQ : Q.natDegree = m)
    (hsep : (reciprocalLift m Q).Separable) :
    Function.Injective (Gal.joukowskyWreathHom hQ hsep) :=
  Gal.joukowskyWreathHomOfSection_injective hQ hsep _

/-- Top permutation component of `PaperLib.Polynomial.Gal.joukowskyWreathHom` on `Q.rootSet L`. -/
theorem Gal.joukowskyWreathHom_right {m : ℕ} {Q : F[X]} (hQ : Q.natDegree = m)
    (hsep : (reciprocalLift m Q).Separable)
    [Fact ((Q.map (algebraMap F (reciprocalLift m Q).SplittingField)).Splits)]
    (σ : (reciprocalLift m Q).Gal) :
    (Gal.joukowskyWreathHom hQ hsep σ).right =
      galActionHom Q (reciprocalLift m Q).SplittingField
        (Gal.restrictReciprocalLift (ne_zero_of_separable_reciprocalLift hsep) hQ.le σ) :=
  Gal.joukowskyWreathHomOfSection_right hQ hsep _ σ

/-- Preimage of `SemidirectProduct.inl.range` under
`PaperLib.Polynomial.Gal.joukowskyWreathHom`. -/
theorem Gal.comap_joukowskyWreathHom_range_inl {m : ℕ} {Q : F[X]} (hQ : Q.natDegree = m)
    (hsep : (reciprocalLift m Q).Separable) :
    (SemidirectProduct.inl.range).comap (Gal.joukowskyWreathHom hQ hsep) =
      (Gal.restrictReciprocalLift (ne_zero_of_separable_reciprocalLift hsep) hQ.le).ker :=
  Gal.comap_joukowskyWreathHomOfSection_range_inl hQ hsep _

private lemma natCard_rootSet_splittingField_reciprocalLift {m : ℕ} {Q : F[X]}
    (hQ : Q.natDegree = m) (hsep : (reciprocalLift m Q).Separable) :
    Nat.card (Q.rootSet (reciprocalLift m Q).SplittingField) = m := by
  let L := (reciprocalLift m Q).SplittingField
  let hQ0 := ne_zero_of_separable_reciprocalLift hsep
  have hQ_sep : Q.Separable := separable_of_separable_reciprocalLift hQ hsep
  have hQ_split : (Q.map (algebraMap F L)).Splits :=
    splits_in_splittingField_reciprocalLift hQ0 hQ.le
  rw [Nat.card_eq_fintype_card, card_rootSet_eq_natDegree hQ_sep hQ_split, hQ]

private lemma natCard_perm_fin_two : Nat.card (Equiv.Perm (Fin 2)) = 2 := by
  rw [Nat.card_perm, Nat.card_eq_fintype_card, Fintype.card_fin]
  rfl

/-- Exact cardinality `2 ^ m * m!` of
`TauCeti.WreathProduct (Equiv.Perm (Fin 2)) (Q.rootSet L)`. -/
theorem Gal.natCard_wreathProduct_perm_fin_two_rootSet {m : ℕ} {Q : F[X]} (hQ : Q.natDegree = m)
    (hsep : (reciprocalLift m Q).Separable) :
    Nat.card (TauCeti.WreathProduct (Equiv.Perm (Fin 2))
      (Q.rootSet (reciprocalLift m Q).SplittingField)) = 2 ^ m * m.factorial := by
  rw [TauCeti.WreathProduct.card, natCard_perm_fin_two,
    natCard_rootSet_splittingField_reciprocalLift hQ hsep]

/-- `Gal.joukowskyWreathHom` is surjective iff `Nat.card (reciprocalLift m Q).Gal = 2 ^ m * m!`. -/
theorem Gal.joukowskyWreathHom_surjective_iff_natCard_eq {m : ℕ} {Q : F[X]}
    (hQ : Q.natDegree = m) (hsep : (reciprocalLift m Q).Separable) :
    Function.Surjective (Gal.joukowskyWreathHom hQ hsep) ↔
      Nat.card (reciprocalLift m Q).Gal = 2 ^ m * m.factorial := by
  let L := (reciprocalLift m Q).SplittingField
  have hinj := Gal.joukowskyWreathHom_injective hQ hsep
  have : Finite (TauCeti.WreathProduct (Equiv.Perm (Fin 2)) (Q.rootSet L)) :=
    Finite.of_equiv _ SemidirectProduct.equivProd.symm
  rw [← Gal.natCard_wreathProduct_perm_fin_two_rootSet hQ hsep]
  refine ⟨fun hsurj ↦ Nat.card_congr (Equiv.ofBijective _ ⟨hinj, hsurj⟩), fun hcard ↦ ?_⟩
  exact ((Nat.bijective_iff_injective_and_card (Gal.joukowskyWreathHom hQ hsep)).mpr
    ⟨hinj, hcard⟩).2

/-- The order of `(Gal.restrictReciprocalLift _ _).ker` divides `2 ^ m` when `reciprocalLift m Q` is
separable and `Q.natDegree = m`. -/
theorem Gal.natCard_ker_restrictReciprocalLift_dvd {m : ℕ} {Q : F[X]} (hQ : Q.natDegree = m)
    (hsep : (reciprocalLift m Q).Separable) :
    Nat.card (Gal.restrictReciprocalLift (ne_zero_of_separable_reciprocalLift hsep) hQ.le).ker ∣
      2 ^ m := by
  let L := (reciprocalLift m Q).SplittingField
  have hcard_base : Nat.card (Q.rootSet L → Equiv.Perm (Fin 2)) = 2 ^ m := by
    rw [Nat.card_fun, natCard_perm_fin_two, natCard_rootSet_splittingField_reciprocalLift hQ hsep]
  let B : Subgroup (TauCeti.WreathProduct (Equiv.Perm (Fin 2)) (Q.rootSet L)) :=
    SemidirectProduct.inl.range
  have hcard_range : Nat.card B = 2 ^ m := by
    rw [← hcard_base]
    exact Nat.card_congr (MonoidHom.ofInjective SemidirectProduct.inl_injective).toEquiv.symm
  let K := B.comap (Gal.joukowskyWreathHom hQ hsep)
  have hmap_le : K.map (Gal.joukowskyWreathHom hQ hsep) ≤ B := Subgroup.map_comap_le _ _
  have hcard_K : Nat.card K = Nat.card (K.map (Gal.joukowskyWreathHom hQ hsep)) :=
    (Subgroup.card_map_of_injective (K := K) (Gal.joukowskyWreathHom_injective hQ hsep)).symm
  rw [← Gal.comap_joukowskyWreathHom_range_inl hQ hsep, hcard_K, ← hcard_range]
  exact Subgroup.card_dvd_of_le hmap_le

/-- For `Q.natDegree = m` with `reciprocalLift m Q` separable,
`Nat.card (reciprocalLift m Q).Gal ∣ 2 ^ m * Nat.card Q.Gal`. -/
theorem Gal.natCard_gal_reciprocalLift_dvd_two_pow_mul_natCard_gal {m : ℕ} {Q : F[X]}
    (hQ : Q.natDegree = m) (hsep : (reciprocalLift m Q).Separable) :
    Nat.card (reciprocalLift m Q).Gal ∣ 2 ^ m * Nat.card Q.Gal := by
  let hQ0 := ne_zero_of_separable_reciprocalLift hsep
  let φ := Gal.restrictReciprocalLift hQ0 hQ.le
  have hquot : (reciprocalLift m Q).Gal ⧸ φ.ker ≃* Q.Gal :=
    QuotientGroup.quotientKerEquivOfSurjective φ (Gal.restrictReciprocalLift_surjective hQ0 hQ.le)
  rw [Subgroup.card_eq_card_quotient_mul_card_subgroup φ.ker, Nat.card_congr hquot.toEquiv,
    mul_comm]
  exact mul_dvd_mul_right (Gal.natCard_ker_restrictReciprocalLift_dvd hQ hsep) (Nat.card Q.Gal)

/-- For `Q.natDegree = m` with `reciprocalLift m Q` separable,
`Nat.card (reciprocalLift m Q).Gal ∣ 2 ^ m * m.factorial`. -/
theorem Gal.natCard_gal_reciprocalLift_dvd_two_pow_mul_factorial {m : ℕ} {Q : F[X]}
    (hQ : Q.natDegree = m) (hsep : (reciprocalLift m Q).Separable) :
    Nat.card (reciprocalLift m Q).Gal ∣ 2 ^ m * m.factorial :=
  (Gal.natCard_gal_reciprocalLift_dvd_two_pow_mul_natCard_gal hQ hsep).trans
    (mul_dvd_mul_left (2 ^ m) (hQ ▸ natCard_gal_dvd_factorial_natDegree Q))

end WreathEmbedding

section RationalWitnesses

/-- Over `ℚ`, `reciprocalLift 1 X = X ^ 2 + 1`. -/
@[simp]
theorem reciprocalLift_one_X_rat :
    reciprocalLift 1 (X : ℚ[X]) = X ^ 2 + 1 := by
  rw [reciprocalLift_one, coeff_X_one, coeff_X_zero, C_1, C_0]; ring

/-- Over `ℚ`, `Nat.card (X ^ 2 + 1).Gal = 2`. -/
theorem natCard_gal_X_sq_add_one_rat :
    Nat.card (X ^ 2 + 1 : ℚ[X]).Gal = 2 := by
  have hirr : Irreducible (X ^ 2 + 1 : ℚ[X]) := irreducible_X_sq_add_one ℚ
  have hdeg : (X ^ 2 + 1 : ℚ[X]).natDegree = 2 := by compute_degree!
  have hdvd2 : 2 ∣ Nat.card (X ^ 2 + 1 : ℚ[X]).Gal := by
    have h := prime_degree_dvd_card hirr (by rw [hdeg]; exact Nat.prime_two)
    rwa [hdeg] at h
  have hdvd_fact : Nat.card (X ^ 2 + 1 : ℚ[X]).Gal ∣ 2 := by
    have h := natCard_gal_dvd_factorial_natDegree (X ^ 2 + 1 : ℚ[X])
    rwa [hdeg] at h
  exact Nat.dvd_antisymm hdvd_fact hdvd2

/-- Over `ℚ`, `reciprocalLift 1 X` is separable. -/
theorem separable_reciprocalLift_one_X_rat :
    (reciprocalLift 1 (X : ℚ[X])).Separable := by
  rw [reciprocalLift_one_X_rat]; exact (irreducible_X_sq_add_one ℚ).separable

/-- Positive surjectivity witness over `ℚ`: `Gal.joukowskyWreathHom` for `m = 1`, `Q = X` is
surjective onto `C_2 ≀ S_1`. -/
theorem Gal.joukowskyWreathHom_one_X_rat_surjective :
    Function.Surjective
      (Gal.joukowskyWreathHom (natDegree_X : (X : ℚ[X]).natDegree = 1)
        separable_reciprocalLift_one_X_rat) := by
  rw [Gal.joukowskyWreathHom_surjective_iff_natCard_eq, reciprocalLift_one_X_rat,
    natCard_gal_X_sq_add_one_rat]; norm_num

/-- Over `ℚ`, `reciprocalLift 2 (X ^ 2 - 2) = X ^ 4 + 1`. -/
@[simp]
theorem reciprocalLift_two_X_sq_sub_two_rat :
    reciprocalLift 2 (X ^ 2 - 2 : ℚ[X]) = X ^ 4 + 1 := by
  rw [reciprocalLift_two]
  rw [show (X ^ 2 - 2 : ℚ[X]).coeff 2 = 1 by simp, show (X ^ 2 - 2 : ℚ[X]).coeff 1 = 0 by simp,
    show (X ^ 2 - 2 : ℚ[X]).coeff 0 = -2 by simp]; norm_num

/-- Over `ℚ`, `reciprocalLift 2 (X ^ 2 - 2) = X ^ 4 + 1` is irreducible. -/
theorem irreducible_reciprocalLift_two_X_sq_sub_two_rat :
    Irreducible (reciprocalLift 2 (X ^ 2 - 2 : ℚ[X])) := by
  rw [reciprocalLift_two_X_sq_sub_two_rat]; exact TauCeti.irreducible_X_pow_four_add_one

/-- Over `ℚ`, `reciprocalLift 2 (X ^ 2 - 2) = X ^ 4 + 1` is separable. -/
theorem separable_reciprocalLift_two_X_sq_sub_two_rat :
    (reciprocalLift 2 (X ^ 2 - 2 : ℚ[X])).Separable :=
  irreducible_reciprocalLift_two_X_sq_sub_two_rat.separable

/-- Over `ℚ`, `Nat.card (reciprocalLift 2 (X ^ 2 - 2)).Gal = 4`. -/
theorem natCard_gal_reciprocalLift_two_X_sq_sub_two_rat :
    Nat.card (reciprocalLift 2 (X ^ 2 - 2 : ℚ[X])).Gal = 4 := by
  rw [reciprocalLift_two_X_sq_sub_two_rat]; exact TauCeti.natCard_gal_X_pow_four_add_one

/-- Negative surjectivity witness over `ℚ`: for `m = 2` and `Q = X ^ 2 - 2`,
`reciprocalLift 2 Q = X ^ 4 + 1` has Galois order `4 < 8`, so `Gal.joukowskyWreathHom` is not
surjective. -/
theorem Gal.not_surjective_joukowskyWreathHom_two_X_sq_sub_two_rat :
    ¬ Function.Surjective
      (Gal.joukowskyWreathHom (by compute_degree! : (X ^ 2 - 2 : ℚ[X]).natDegree = 2)
        separable_reciprocalLift_two_X_sq_sub_two_rat) := by
  rw [Gal.joukowskyWreathHom_surjective_iff_natCard_eq,
    natCard_gal_reciprocalLift_two_X_sq_sub_two_rat]; norm_num

end RationalWitnesses

end PaperLib.Polynomial

section SanityExample

open _root_.Polynomial PaperLib

-- Sanity check verifying `open PaperLib` access and `PaperLib.Polynomial.joukowskyRootProj`
-- invariance on `reciprocalLift 1 X = X ^ 2 + 1 : ℚ[X]`.
example (r : (reciprocalLift 1 (X : ℚ[X])).rootSet (reciprocalLift 1 (X : ℚ[X])).SplittingField) :
    Polynomial.joukowskyRootProj (reciprocalLift 1 (X : ℚ[X])).SplittingField X_ne_zero
        (natDegree_X : (X : ℚ[X]).natDegree = 1)
        (Polynomial.IsSelfReciprocal.rootSetInvEquiv (reciprocalLift 1 (X : ℚ[X])).SplittingField
          (isSelfReciprocal_reciprocalLift (natDegree_X : (X : ℚ[X]).natDegree = 1)) r) =
      Polynomial.joukowskyRootProj (reciprocalLift 1 (X : ℚ[X])).SplittingField X_ne_zero
        (natDegree_X : (X : ℚ[X]).natDegree = 1) r := by
  simp

end SanityExample
