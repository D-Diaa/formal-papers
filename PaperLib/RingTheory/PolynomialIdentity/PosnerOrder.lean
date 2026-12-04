module

public import PaperLib.Algebra.PolynomialIdentity.CharZeroMultilinear
public import PaperLib.Algebra.PolynomialIdentity.Defs.TIdeal
public import PaperLib.Algebra.PolynomialIdentity.Posner
public import PaperLib.RingTheory.OreLocalization.DenominatorSet
public import PaperLib.RingTheory.SimpleRing.Primitive
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

import PaperLib.Algebra.PolynomialIdentity.Kaplansky
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-!
# Posner's Classical Order Theorem, T-Ideal Equivalence, and Ring-Level Kaplansky Structure

This module establishes the ring-level Kaplansky structure theorem for left and right primitive
polynomial identity (`PI`) rings without assuming a base field, Posner's full polynomial-identity
and verbal $T$-ideal equivalence between a prime ring and its Posner quotient, and Posner's
classical order theorem realizing every prime `PI` ring as a two-sided Goldie order in its
finite-dimensional central simple Posner quotient. All results are proved unconditionally under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main results

- `PaperLib.RingTheory.PolynomialIdentity.exists_monic_multilinear_satisfiesPoly_of_isPrimeRing`:
  every prime `PI` ring satisfies a monic homogeneous multilinear integer identity of minimal
  degree `2 * Algebra.piDegree A`.
- `PaperLib.RingTheory.PolynomialIdentity.satisfiesPoly_posnerQuotient_iff_of_isMultilinearOn`,
  `PaperLib.RingTheory.PolynomialIdentity.satisfiesPoly_posnerQuotient_iff`,
  `PaperLib.RingTheory.PolynomialIdentity.satisfiesPoly_int_posnerQuotient_iff`,
  `PaperLib.RingTheory.PolynomialIdentity.tIdeal_posnerQuotient_eq`:
  Posner's polynomial-identity and $T$-ideal equivalence between a prime ring `A` and its Posner
  quotient `IsPrimeRing.PosnerQuotient A` (for arbitrary, not necessarily multilinear, polynomials).
- `PaperLib.RingTheory.PolynomialIdentity.kaplansky_leftPrimitive_pi`,
  `PaperLib.RingTheory.PolynomialIdentity.kaplansky_rightPrimitive_pi`,
  `PaperLib.RingTheory.PolynomialIdentity.isSimpleRing_iff_isLeftPrimitiveRing_of_isPI`,
  `PaperLib.RingTheory.PolynomialIdentity.isSimpleRing_iff_isRightPrimitiveRing_of_isPI`,
  `PaperLib.RingTheory.PolynomialIdentity.isPrimitive_iff_isMaximal_twoSidedIdeal_of_isPI`:
  ring-level Kaplansky structure theorem for left and right primitive `PI` rings and coincidence of
  primitive and maximal two-sided ideals in `PI` rings.
- `PaperLib.RingTheory.PolynomialIdentity.isArtinianRing_posnerQuotient`,
  `PaperLib.RingTheory.PolynomialIdentity.isSemisimpleRing_posnerQuotient`,
  `PaperLib.RingTheory.PolynomialIdentity.isUnit_numeratorRingHom_of_mem_nonZeroDivisors`,
  `PaperLib.RingTheory.PolynomialIdentity.isDenominatorSet_nonZeroDivisors_of_isPrimeRing_isPI`,
  `PaperLib.RingTheory.PolynomialIdentity.isGoldieRing_of_isPrimeRing_isPI`,
  `PaperLib.RingTheory.PolynomialIdentity.goldieQuotientRingEquivPosnerQuotient`,
  `PaperLib.RingTheory.PolynomialIdentity.isLeftAndRightOreLocalization_posnerQuotient`,
  `PaperLib.RingTheory.PolynomialIdentity.exists_mul_eq_centerNonZero_of_mem_nonZeroDivisors`,
  `PaperLib.RingTheory.PolynomialIdentity.exists_mem_center_ne_zero_of_isEssential`,
  `PaperLib.RingTheory.PolynomialIdentity.posner_classical_order_theorem`:
  Posner's classical order and two-sided Goldie theorem for prime `PI` rings.

## References

- I. Kaplansky, *Rings with a polynomial identity*, Bull. Amer. Math. Soc. 54 (1948), 575–580.
  DOI: `10.1090/s0002-9904-1948-09049-8`.
- E. C. Posner, *Prime rings satisfying a polynomial identity*, Proc. Amer. Math. Soc. 11 (1960),
  180–183. DOI: `10.1090/s0002-9939-1960-0111765-5`.
- L. H. Rowen, *Some results on the center of a ring with polynomial identity*, Bull. Amer. Math.
  Soc. 79 (1973), 219–223. DOI: `10.1090/s0002-9904-1973-13162-3`.
- L. H. Rowen, *Polynomial Identities in Ring Theory*, Pure and Applied Mathematics, vol. 84,
  Academic Press, New York, 1980, Chapter 1, §§1.3, 1.5, 1.7.
  DOI: `10.1016/s0079-8169(08)x6032-5`.
- A. Braun, *The nilpotency of the radical in a finitely generated PI ring*, J. Algebra 89 (1984),
  375–396, §2. DOI: `10.1016/0021-8693(84)90224-2`.
- J. C. McConnell and J. C. Robson, *Noncommutative Noetherian Rings*, Graduate Studies in
  Mathematics, vol. 30, Amer. Math. Soc., Providence, RI, 2001. DOI: `10.1090/gsm/030`.
-/

public section

open scoped nonZeroDivisors TensorProduct

namespace PaperLib.RingTheory.PolynomialIdentity

universe u

/-! ### 1. Multilinear Identities and Posner's T-Ideal Equivalence -/

section MultilinearAndTIdeal

/-- Every prime `PI` ring `A` satisfies `1 ≤ Algebra.piDegree A`,
`Algebra.minPIDegree A = 2 * Algebra.piDegree A`, and a monic homogeneous multilinear integer
identity `FreeAlgebra.multilinearPoly ℤ c` of degree `Algebra.minPIDegree A` with `c 1 = 1`. -/
theorem exists_monic_multilinear_satisfiesPoly_of_isPrimeRing {A : Type u} [Ring A]
    [IsPrimeRing A] [Algebra.IsPI ℤ A] :
    1 ≤ Algebra.piDegree A ∧
      Algebra.minPIDegree A = 2 * Algebra.piDegree A ∧
      ∃ c : Equiv.Perm (Fin (Algebra.minPIDegree A)) → ℤ,
        c 1 = 1 ∧ Algebra.SatisfiesPoly ℤ A (FreeAlgebra.multilinearPoly ℤ c) := by
  have hpos := IsPrimeRing.posner_theorem (A := A)
  have hpi : 1 ≤ Algebra.piDegree A := hpos.2.2.1
  have hmin : Algebra.minPIDegree A = 2 * Algebra.piDegree A := hpos.2.2.2.1
  have h1 : 1 ≤ Algebra.minPIDegree A := by omega
  obtain ⟨_, _, f, hf_monic, hf_deg, hsat⟩ :=
    Algebra.mem_monicPIDegreeSet_iff.mp (Algebra.minPIDegree_mem_of_one_le h1)
  obtain ⟨w₀, hw₀_len, hw₀_one⟩ := FreeAlgebra.isMonic_iff.mp hf_monic
  obtain ⟨⟨c, hc1, hsat_c⟩, _, _⟩ :=
    Algebra.exists_multilinear_satisfiesPoly_of_satisfiesPoly
      hf_deg.le le_rfl (hw₀_len.trans hf_deg) (hw₀_one ▸ isUnit_one) hsat
  exact ⟨hpi, hmin, c, hc1, hsat_c⟩

private noncomputable def numeratorAlgHom {R A : Type*} [CommRing R] [Ring A] [IsPrimeRing A]
    [Algebra R A] : A →ₐ[R] IsPrimeRing.PosnerQuotient A where
  toRingHom := OreLocalization.numeratorRingHom (S := IsPrimeRing.centerNonZero A)
  commutes' _ := rfl

private lemma list_prod_map_center_mul {M : Type*} [Monoid M] {X : Type*}
    (z : X → M) (hz : ∀ x, z x ∈ Submonoid.center M) (a : X → M) :
    ∀ l : List X,
      (l.map fun x ↦ z x * a x).prod = (l.map z).prod * (l.map a).prod
  | [] => by simp
  | x :: xs => by
    simp only [List.map_cons, List.prod_cons, list_prod_map_center_mul z hz a xs]
    rw [mul_assoc (z x), ← mul_assoc (a x),
      ((Submonoid.list_prod_mem (Submonoid.center M) fun _ hy ↦ by
        obtain ⟨y, _, rfl⟩ := List.mem_map.mp hy
        exact hz y).comm (a x)).symm,
      mul_assoc, mul_assoc]

private lemma wordCoeff_sum {R X ι : Type*} [CommRing R] (s : Finset ι)
    (g : ι → FreeAlgebra R X) (w : FreeMonoid X) :
    FreeAlgebra.wordCoeff (∑ i ∈ s, g i) w = ∑ i ∈ s, FreeAlgebra.wordCoeff (g i) w := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, FreeAlgebra.wordCoeff_add, ih, Finset.sum_insert ha]

private lemma freeAlgebra_eq_sum_support {R X : Type*} [CommRing R] (f : FreeAlgebra R X) :
    f = ∑ w ∈ (FreeAlgebra.equivMonoidAlgebraFreeMonoid f).coeff.support,
      FreeAlgebra.wordCoeff f w • (w.toList.map (FreeAlgebra.ι R)).prod := by
  classical
  apply FreeAlgebra.ext
  intro w
  rw [wordCoeff_sum]
  simp only [FreeAlgebra.wordCoeff_smul, smul_eq_mul, FreeAlgebra.wordCoeff_list_prod_map_ι]
  have hite : ∀ u : FreeMonoid X,
      FreeAlgebra.wordCoeff f u * (if w.toList = u.toList then (1 : R) else 0) =
        if u = w then FreeAlgebra.wordCoeff f w else 0 := by
    intro u
    by_cases hu : u = w
    · subst hu; simp
    · have hne : w.toList ≠ u.toList := fun h ↦
        hu (by simpa using congrArg FreeMonoid.ofList h.symm)
      simp [hu, hne]
  simp_rw [hite, Finset.sum_ite_eq']
  by_cases hw : w ∈ (FreeAlgebra.equivMonoidAlgebraFreeMonoid f).coeff.support
  · simp [hw]
  · simp only [hw, ↓reduceIte]
    rw [FreeAlgebra.wordCoeff_def]
    exact Finsupp.notMem_support_iff.mp hw

/-- **Multilinear identity equivalence with the Posner quotient**: for any commutative ring `R`,
prime `R`-algebra `A`, finite variable set `S : Finset X`, and polynomial `f : FreeAlgebra R X`
multilinear on `S`, `IsPrimeRing.PosnerQuotient A` satisfies `f` if and only if `A` satisfies
`f`. -/
theorem satisfiesPoly_posnerQuotient_iff_of_isMultilinearOn {R X A : Type*} [CommRing R]
    [Ring A] [IsPrimeRing A] [Algebra R A] {S : Finset X} {f : FreeAlgebra R X}
    (hf : FreeAlgebra.IsMultilinearOn S f) :
    Algebra.SatisfiesPoly R (IsPrimeRing.PosnerQuotient A) f ↔ Algebra.SatisfiesPoly R A f := by
  classical
  constructor
  · intro hsat
    exact hsat.of_injective (numeratorAlgHom (R := R) (A := A))
      (IsPrimeRing.numeratorRingHom_centerNonZero_injective A)
  · intro hsat v
    have hq : ∀ x : X, ∃ (a : A) (s : IsPrimeRing.centerNonZero A), v x = a /ₒ s := fun x ↦ by
      induction v x using OreLocalization.ind with | _ a s => exact ⟨a, s, rfl⟩
    choose a s hrs using hq
    let zSub : X → Subring.center (IsPrimeRing.PosnerQuotient A) := fun x ↦
      ⟨(1 : A) /ₒ s x, OreLocalization.one_oreDiv_mem_center
        (IsPrimeRing.isCentralSubmonoid_centerNonZero A) (s x)⟩
    let zC : IsPrimeRing.PosnerQuotient A :=
      (∏ x ∈ S, zSub x : Subring.center (IsPrimeRing.PosnerQuotient A))
    have hv : ∀ x : X, v x = (zSub x : IsPrimeRing.PosnerQuotient A) *
        OreLocalization.numeratorRingHom (a x) := fun x ↦ by
      rw [hrs x, OreLocalization.oreDiv_eq_inv_mul_numeratorRingHom]; rfl
    have hterm : ∀ w ∈ (FreeAlgebra.equivMonoidAlgebraFreeMonoid f).coeff.support,
        FreeAlgebra.wordCoeff f w • (w.toList.map v).prod =
          zC * OreLocalization.numeratorRingHom
            (FreeAlgebra.wordCoeff f w • (w.toList.map a).prod) := by
      intro w hw
      have hne : FreeAlgebra.wordCoeff f w ≠ 0 := Finsupp.mem_support_iff.mp hw
      obtain ⟨hnodup, hmem⟩ := hf w hne
      have htoFinset : w.toList.toFinset = S := by
        ext x; simp [hmem x]
      have hz_prod : (w.toList.map fun x ↦ (zSub x : IsPrimeRing.PosnerQuotient A)).prod = zC := by
        have hmap : (w.toList.map fun x ↦ (zSub x : IsPrimeRing.PosnerQuotient A)) =
            (w.toList.map zSub).map (Subring.center (IsPrimeRing.PosnerQuotient A)).subtype := by
          rw [List.map_map]; rfl
        rw [hmap, ← map_list_prod]
        dsimp only [zC]
        rw [← htoFinset, List.prod_toFinset _ hnodup]
        rfl
      have hlist : (w.toList.map v).prod =
          zC * OreLocalization.numeratorRingHom (w.toList.map a).prod := by
        have h1 : w.toList.map v =
            w.toList.map fun x ↦ (zSub x : IsPrimeRing.PosnerQuotient A) *
              OreLocalization.numeratorRingHom (a x) := by
          congr 1; ext x; exact hv x
        have h2 : (w.toList.map fun x ↦
            OreLocalization.numeratorRingHom (S := IsPrimeRing.centerNonZero A) (a x)) =
            (w.toList.map a).map
              (OreLocalization.numeratorRingHom (S := IsPrimeRing.centerNonZero A)) := by
          rw [List.map_map]; rfl
        rw [h1, list_prod_map_center_mul (fun x ↦ (zSub x : IsPrimeRing.PosnerQuotient A))
          (fun x ↦ Submonoid.mem_center_iff.mpr (Subring.mem_center_iff.mp (zSub x).2))
          (fun x ↦ OreLocalization.numeratorRingHom (a x)) w.toList, hz_prod, h2, ← map_list_prod]
      rw [hlist, ← Algebra.mul_smul_comm]
      congr 1
      rw [Algebra.smul_def, Algebra.smul_def, map_mul]
      rfl
    have hlift_v : FreeAlgebra.lift R v f =
        ∑ w ∈ (FreeAlgebra.equivMonoidAlgebraFreeMonoid f).coeff.support,
          FreeAlgebra.wordCoeff f w • (w.toList.map v).prod := by
      conv_lhs => rw [freeAlgebra_eq_sum_support f]
      rw [map_sum]
      refine Finset.sum_congr rfl fun w _ ↦ ?_
      rw [map_smul, map_list_prod, List.map_map]
      congr 2; ext x; simp
    have hlift_a : FreeAlgebra.lift R a f =
        ∑ w ∈ (FreeAlgebra.equivMonoidAlgebraFreeMonoid f).coeff.support,
          FreeAlgebra.wordCoeff f w • (w.toList.map a).prod := by
      conv_lhs => rw [freeAlgebra_eq_sum_support f]
      rw [map_sum]
      refine Finset.sum_congr rfl fun w _ ↦ ?_
      rw [map_smul, map_list_prod, List.map_map]
      congr 2; ext x; simp
    rw [hlift_v, Finset.sum_congr rfl hterm, ← Finset.mul_sum, ← map_sum, ← hlift_a,
      hsat a, map_zero, mul_zero]

private noncomputable def evalCenterAlgHom {R Q : Type*} [CommRing R] [Ring Q] [Algebra R Q]
    (c : Subring.center Q) : Polynomial Q →ₐ[R] Q where
  toRingHom := Polynomial.eval₂RingHom' (RingHom.id Q) c.1 fun q ↦
    Subring.mem_center_iff.mp c.2 q
  commutes' r := by
    change Polynomial.eval₂ (RingHom.id Q) c.1 (Polynomial.C (algebraMap R Q r)) = algebraMap R Q r
    simp

private lemma evalCenterAlgHom_X {R Q : Type*} [CommRing R] [Ring Q] [Algebra R Q]
    (c : Subring.center Q) :
    evalCenterAlgHom (R := R) c Polynomial.X = c.1 := by
  change Polynomial.eval₂ (RingHom.id Q) c.1 Polynomial.X = c.1
  simp

private lemma evalCenterAlgHom_C {R Q : Type*} [CommRing R] [Ring Q] [Algebra R Q]
    (c : Subring.center Q) (q : Q) :
    evalCenterAlgHom (R := R) c (Polynomial.C q) = q := by
  change Polynomial.eval₂ (RingHom.id Q) c.1 (Polynomial.C q) = q
  simp

private lemma polynomial_eq_zero_of_evalCenter_eq_zero_infinite {Q : Type*} [Ring Q]
    (hfield : IsField (Subring.center Q)) {T : Set (Subring.center Q)} (hT : T.Infinite)
    (P : Polynomial Q)
    (hP : ∀ c ∈ T, Polynomial.eval₂ (RingHom.id Q) c.1 P = 0) : P = 0 := by
  classical
  let _ : Field (Subring.center Q) := hfield.toField
  let b := Module.Basis.ofVectorSpace (Subring.center Q) Q
  ext n
  rw [Polynomial.coeff_zero]
  apply b.repr.injective
  refine Finsupp.ext fun i ↦ ?_
  rw [map_zero, Finsupp.zero_apply]
  let φ : Q →ₗ[Subring.center Q] Subring.center Q :=
    (Finsupp.lapply i).comp b.repr.toLinearMap
  let p : Polynomial (Subring.center Q) :=
    P.sum fun k q ↦ Polynomial.monomial k (φ q)
  have hp_coeff : ∀ k : ℕ, p.coeff k = φ (P.coeff k) := fun k ↦ by
    dsimp only [p]
    rw [Polynomial.coeff_sum, Polynomial.sum_def]
    simp only [Polynomial.coeff_monomial, Finsupp.single_apply, Finset.sum_ite_eq']
    by_cases hk : k ∈ P.support
    · simp [hk]
    · simp only [hk, ↓reduceIte]
      rw [Polynomial.notMem_support_iff.mp hk, map_zero]
  have hp_eval : ∀ c : Subring.center Q,
      Polynomial.eval c p = φ (Polynomial.eval₂ (RingHom.id Q) c.1 P) := fun c ↦ by
    dsimp only [p]
    rw [Polynomial.eval₂_eq_sum, Polynomial.sum_def, Polynomial.sum_def, map_sum,
      ← Polynomial.coe_evalRingHom, map_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Polynomial.coe_evalRingHom, Polynomial.eval_monomial]
    have hsmul : P.coeff k * c.1 ^ k = c ^ k • P.coeff k := by
      change P.coeff k * c.1 ^ k = (c ^ k : Subring.center Q).1 * P.coeff k
      rw [Subring.coe_pow]
      exact Subring.mem_center_iff.mp (Subring.pow_mem _ c.2 k) (P.coeff k)
    rw [RingHom.id_apply, hsmul, map_smul, smul_eq_mul, mul_comm]
  have hroots : T ⊆ {c : Subring.center Q | Polynomial.IsRoot p c} := fun c hc ↦ by
    change Polynomial.IsRoot p c
    rw [Polynomial.IsRoot.def, hp_eval, hP c hc, map_zero]
  have hp0 : p = 0 := by
    by_contra hpne
    have hfin : {c : Subring.center Q | Polynomial.IsRoot p c}.Finite :=
      Polynomial.finite_setOfPred_isRoot hpne
    exact hT (hfin.subset hroots)
  have h0 := hp_coeff n
  rw [hp0, Polynomial.coeff_zero] at h0
  exact h0.symm

private lemma isField_center_posnerQuotient_of_isPrimeRing (A : Type*) [Ring A] [IsPrimeRing A] :
    IsField (Subring.center (IsPrimeRing.PosnerQuotient A)) :=
  (IsPrimeRing.centerPosnerQuotientRingEquivFractionRing A).toMulEquiv.isField
    (Field.toIsField (FractionRing (Subring.center A)))

/-- **Posner's polynomial identity equivalence**: for any commutative ring `R`, any prime
`R`-algebra `A`, and any noncommutative polynomial `f : FreeAlgebra R X` (not necessarily
multilinear or homogeneous), `IsPrimeRing.PosnerQuotient A` satisfies `f` if and only if `A`
satisfies `f`. -/
theorem satisfiesPoly_posnerQuotient_iff {R X A : Type*} [CommRing R] [Ring A] [IsPrimeRing A]
    [Algebra R A] (f : FreeAlgebra R X) :
    Algebra.SatisfiesPoly R (IsPrimeRing.PosnerQuotient A) f ↔ Algebra.SatisfiesPoly R A f := by
  classical
  constructor
  · intro hsat
    exact hsat.of_injective (numeratorAlgHom (R := R) (A := A))
      (IsPrimeRing.numeratorRingHom_centerNonZero_injective A)
  · intro hsat
    by_cases hfin : Finite (Subring.center A)
    · have : Finite (Subring.center A) := hfin
      have hZfield : IsField (Subring.center A) := Finite.isField_of_domain (Subring.center A)
      have hsurj : Function.Surjective (numeratorAlgHom (R := R) (A := A)) := by
        intro q
        induction q using OreLocalization.ind with
        | _ r s =>
          have hs_mem := (IsPrimeRing.mem_centerNonZero_iff A).mp s.2
          have hs_ne : (⟨s.1, hs_mem.1⟩ : Subring.center A) ≠ 0 := by
            intro h0
            exact hs_mem.2 (congrArg Subtype.val h0)
          obtain ⟨t, ht⟩ := hZfield.mul_inv_cancel hs_ne
          refine ⟨t.1 * r, ?_⟩
          have hst : s.1 * t.1 = 1 := by
            have := congrArg Subtype.val ht
            simpa using this
          change OreLocalization.numeratorRingHom (t.1 * r) = r /ₒ s
          have hunit : IsUnit (OreLocalization.numeratorRingHom
              (S := IsPrimeRing.centerNonZero A) s.1) :=
            (OreLocalization.numeratorUnit (S := IsPrimeRing.centerNonZero A) s).isUnit
          refine hunit.mul_left_cancel ?_
          rw [OreLocalization.numeratorRingHom_coe_mul_oreDiv, ← map_mul, ← mul_assoc, hst,
            one_mul]
      exact hsat.of_surjective (numeratorAlgHom (R := R) (A := A)) hsurj
    · have : Infinite (Subring.center A) := not_finite_iff_infinite.mp hfin
      intro v
      let S : Finset X :=
        (FreeAlgebra.equivMonoidAlgebraFreeMonoid f).coeff.support.biUnion fun w ↦ w.toList.toFinset
      have hq : ∀ x : X, ∃ (r : A) (s : IsPrimeRing.centerNonZero A), v x = r /ₒ s := fun x ↦ by
        induction v x using OreLocalization.ind with | _ r s => exact ⟨r, s, rfl⟩
      choose r s hrs using hq
      let sz : X → Subring.center A := fun x ↦
        ⟨(s x).1, ((IsPrimeRing.mem_centerNonZero_iff A).mp (s x).2).1⟩
      have hsz_ne : ∀ x : X, sz x ≠ 0 := fun x h0 ↦
        ((IsPrimeRing.mem_centerNonZero_iff A).mp (s x).2).2 (congrArg Subtype.val h0)
      let sProdZ : Subring.center A := ∏ x ∈ S, sz x
      have hsProdZ_ne : (sProdZ : A) ≠ 0 := by
        intro h0
        have h1 : sProdZ = 0 := Subtype.ext h0
        rw [Finset.prod_eq_zero_iff] at h1
        obtain ⟨x, _, hx⟩ := h1
        exact hsz_ne x hx
      let sProd : IsPrimeRing.centerNonZero A :=
        ⟨sProdZ.1, (IsPrimeRing.mem_centerNonZero_iff A).mpr ⟨sProdZ.2, hsProdZ_ne⟩⟩
      let a : X → A := fun x ↦
        if x ∈ S then ((∏ y ∈ S.erase x, sz y : Subring.center A) : A) * r x else 0
      let cInv : Subring.center (IsPrimeRing.PosnerQuotient A) :=
        ⟨(1 : A) /ₒ sProd, OreLocalization.one_oreDiv_mem_center
          (IsPrimeRing.isCentralSubmonoid_centerNonZero A) sProd⟩
      have hv_eq : ∀ x ∈ S, v x = cInv.1 * OreLocalization.numeratorRingHom (a x) := by
        intro x hx
        have hs_eq :
            (sProd : A) = (s x : A) * ((∏ y ∈ S.erase x, sz y : Subring.center A) : A) := by
          have : sProdZ = sz x * ∏ y ∈ S.erase x, sz y := (Finset.mul_prod_erase S sz hx).symm
          exact congrArg Subtype.val this
        have hunit : IsUnit (OreLocalization.numeratorRingHom
            (S := IsPrimeRing.centerNonZero A) (sProd : A)) :=
          (OreLocalization.numeratorUnit (S := IsPrimeRing.centerNonZero A) sProd).isUnit
        refine hunit.mul_left_cancel ?_
        have h1 : OreLocalization.numeratorRingHom (S := IsPrimeRing.centerNonZero A) (sProd : A) *
            (cInv.1 * OreLocalization.numeratorRingHom (a x)) =
            OreLocalization.numeratorRingHom (a x) := by
          rw [← mul_assoc]
          have hc : OreLocalization.numeratorRingHom
              (S := IsPrimeRing.centerNonZero A) (sProd : A) * cInv.1 = 1 := by
            change OreLocalization.numeratorRingHom (S := IsPrimeRing.centerNonZero A) (sProd : A) *
              ((1 : A) /ₒ sProd) = 1
            rw [OreLocalization.numeratorRingHom_coe_mul_oreDiv, map_one]
          rw [hc, one_mul]
        rw [h1]
        simp only [a, hx, ↓reduceIte, hs_eq, map_mul, hrs x]
        have hcomm : OreLocalization.numeratorRingHom (S := IsPrimeRing.centerNonZero A)
            ((∏ y ∈ S.erase x, sz y : Subring.center A) : A) ∈
            Subring.center (IsPrimeRing.PosnerQuotient A) :=
          OreLocalization.numeratorRingHom_mem_center (∏ y ∈ S.erase x, sz y).2
        rw [mul_assoc, (Subring.mem_center_iff.mp hcomm (r x /ₒ s x)).symm, ← mul_assoc,
          OreLocalization.numeratorRingHom_coe_mul_oreDiv,
          Subring.mem_center_iff.mp hcomm]
      let v' : X → IsPrimeRing.PosnerQuotient A := fun x ↦
        cInv.1 * OreLocalization.numeratorRingHom (a x)
      have hv_lift : FreeAlgebra.lift R v f = FreeAlgebra.lift R v' f := by
        conv_lhs => rw [freeAlgebra_eq_sum_support f]
        conv_rhs => rw [freeAlgebra_eq_sum_support f]
        rw [map_sum, map_sum]
        refine Finset.sum_congr rfl fun w hw ↦ ?_
        rw [map_smul, map_smul, map_list_prod, map_list_prod, List.map_map, List.map_map]
        congr 2
        refine List.map_congr_left fun x hx ↦ ?_
        simp only [Function.comp_apply, FreeAlgebra.lift_ι_apply]
        exact hv_eq x (Finset.mem_biUnion.mpr ⟨w, hw, List.mem_toFinset.mpr hx⟩)
      let wPoly : X → Polynomial (IsPrimeRing.PosnerQuotient A) := fun x ↦
        Polynomial.X * Polynomial.C (OreLocalization.numeratorRingHom (a x))
      let P : Polynomial (IsPrimeRing.PosnerQuotient A) := FreeAlgebra.lift R wPoly f
      have heval_P : ∀ c : Subring.center (IsPrimeRing.PosnerQuotient A),
          evalCenterAlgHom (R := R) c P =
            FreeAlgebra.lift R (fun x ↦ c.1 * OreLocalization.numeratorRingHom (a x)) f :=
        fun c ↦ by
        have hcomp : (evalCenterAlgHom (R := R) c).comp (FreeAlgebra.lift R wPoly) =
            FreeAlgebra.lift R (fun x ↦ c.1 * OreLocalization.numeratorRingHom (a x)) := by
          ext x
          simp only [Function.comp_apply, AlgHom.comp_apply, FreeAlgebra.lift_ι_apply, wPoly,
            map_mul, evalCenterAlgHom_X, evalCenterAlgHom_C]
        exact AlgHom.congr_fun hcomp f
      let embedZ : Subring.center A → Subring.center (IsPrimeRing.PosnerQuotient A) := fun z ↦
        ⟨OreLocalization.numeratorRingHom (S := IsPrimeRing.centerNonZero A) z.1,
          OreLocalization.numeratorRingHom_mem_center z.2⟩
      have hembedZ_inj : Function.Injective embedZ := fun z₁ z₂ h ↦
        Subtype.ext (IsPrimeRing.numeratorRingHom_centerNonZero_injective A
          (congrArg Subtype.val h))
      have hT_inf : (Set.range embedZ).Infinite := Set.infinite_range_of_injective hembedZ_inj
      have hP_zero : P = 0 := by
        refine polynomial_eq_zero_of_evalCenter_eq_zero_infinite
          (isField_center_posnerQuotient_of_isPrimeRing A) hT_inf P ?_
        rintro c ⟨z, rfl⟩
        change evalCenterAlgHom (R := R) (embedZ z) P = 0
        rw [heval_P]
        have hcomp : (numeratorAlgHom (R := R) (A := A)).comp
            (FreeAlgebra.lift R (fun x ↦ z.1 * a x)) =
            FreeAlgebra.lift R (fun x ↦ (embedZ z).1 * OreLocalization.numeratorRingHom (a x)) := by
          ext x
          simp [numeratorAlgHom, embedZ]
        rw [← AlgHom.congr_fun hcomp f, AlgHom.comp_apply, hsat (fun x ↦ z.1 * a x), map_zero]
      rw [hv_lift]
      have h0 := heval_P cInv
      rw [hP_zero, map_zero] at h0
      exact h0.symm

/-- `ℤ`-specialized form of Posner's polynomial identity equivalence: a prime ring `A` and its
Posner quotient `IsPrimeRing.PosnerQuotient A` satisfy the exact same integer polynomials. -/
theorem satisfiesPoly_int_posnerQuotient_iff {X A : Type*} [Ring A] [IsPrimeRing A]
    (f : FreeAlgebra ℤ X) :
    Algebra.SatisfiesPoly ℤ (IsPrimeRing.PosnerQuotient A) f ↔ Algebra.SatisfiesPoly ℤ A f :=
  satisfiesPoly_posnerQuotient_iff f

/-- Equality of verbal $T$-ideals over `ℤ` for a prime ring `A` and its Posner quotient. -/
theorem tIdeal_posnerQuotient_eq (X A : Type*) [Ring A] [IsPrimeRing A] :
    Algebra.tIdeal ℤ X (IsPrimeRing.PosnerQuotient A) = Algebra.tIdeal ℤ X A := by
  ext f
  simp only [Algebra.mem_tIdeal_iff]
  exact satisfiesPoly_int_posnerQuotient_iff f

end MultilinearAndTIdeal

/-! ### 2. Ring-Level Kaplansky Structure Theorem -/

section KaplanskyRingLevel

private lemma algebra_int_eq {R : Type*} [Ring R] (a₁ a₂ : Algebra ℤ R) : a₁ = a₂ := by
  apply Algebra.algebra_ext
  intro n
  have h1 : @algebraMap ℤ R _ _ a₁ n = n := map_intCast (@algebraMap ℤ R _ _ a₁) n
  have h2 : @algebraMap ℤ R _ _ a₂ n = n := map_intCast (@algebraMap ℤ R _ _ a₂) n
  exact h1.trans h2.symm

private lemma isPI_int_mulOpposite {A : Type*} [Ring A] [Algebra.IsPI ℤ A] :
    @Algebra.IsPI ℤ Aᵐᵒᵖ _ _ (Ring.toIntAlgebra Aᵐᵒᵖ) := by
  have h : @Algebra.IsPI ℤ Aᵐᵒᵖ _ _ (MulOpposite.instAlgebra) := Algebra.instIsPIMulOpposite
  rw [algebra_int_eq (Ring.toIntAlgebra Aᵐᵒᵖ) MulOpposite.instAlgebra]
  exact h

private lemma isSimpleRing_of_mulOpposite {A : Type*} [Ring A] [IsSimpleRing Aᵐᵒᵖ] :
    IsSimpleRing A := by
  rw [← TwoSidedIdeal.isMaximal_bot_iff_isSimpleRing, TwoSidedIdeal.isMaximal_iff]
  have hmax : IsCoatom (⊥ : TwoSidedIdeal Aᵐᵒᵖ) :=
    (TwoSidedIdeal.isMaximal_iff).mp
      (TwoSidedIdeal.isMaximal_bot_iff_isSimpleRing.mpr inferInstance)
  refine ⟨fun hbot ↦ hmax.1 (TwoSidedIdeal.ext fun x ↦ by
    simp only [TwoSidedIdeal.mem_bot, TwoSidedIdeal.mem_top, iff_true]
    have h0 : x.unop ∈ (⊥ : TwoSidedIdeal A) := hbot ▸ TwoSidedIdeal.mem_top A
    exact MulOpposite.unop_injective ((TwoSidedIdeal.mem_bot A).mp h0)), fun I hI ↦ ?_⟩
  let Iop : TwoSidedIdeal Aᵐᵒᵖ := TwoSidedIdeal.mk' {x : Aᵐᵒᵖ | x.unop ∈ I}
    I.zero_mem
    (fun {x y} hx hy ↦ I.add_mem hx hy)
    (fun {x} hx ↦ I.neg_mem hx)
    (fun {x y} hy ↦ I.mul_mem_right y.unop x.unop hy)
    (fun {x y} hx ↦ I.mul_mem_left y.unop x.unop hx)
  have hmem_Iop : ∀ x : Aᵐᵒᵖ, x ∈ Iop ↔ x.unop ∈ I := fun x ↦
    TwoSidedIdeal.mem_mk' _ _ _ _ _ _ x
  have hIop_gt : (⊥ : TwoSidedIdeal Aᵐᵒᵖ) < Iop := by
    rw [bot_lt_iff_ne_bot]
    intro heq
    apply hI.ne'
    ext a
    simp only [TwoSidedIdeal.mem_bot]
    constructor
    · intro ha
      have hmem : MulOpposite.op a ∈ Iop := (hmem_Iop (MulOpposite.op a)).mpr ha
      rw [heq, TwoSidedIdeal.mem_bot] at hmem
      exact MulOpposite.op_injective hmem
    · rintro rfl; exact I.zero_mem
  have hIop_top : Iop = ⊤ := hmax.2 Iop hIop_gt
  ext a
  simp only [TwoSidedIdeal.mem_top, iff_true]
  have hmem : MulOpposite.op a ∈ Iop := hIop_top ▸ TwoSidedIdeal.mem_top Aᵐᵒᵖ
  exact (hmem_Iop (MulOpposite.op a)).mp hmem

private lemma isSimpleRing_and_isArtinianRing_of_isLeftPrimitiveRing_isPI {A : Type u} [Ring A]
    [IsLeftPrimitiveRing A] [Algebra.IsPI ℤ A] :
    IsSimpleRing A ∧ IsArtinianRing A := by
  obtain ⟨hpi, hmin, c, hc1, hsat⟩ :=
    exists_monic_multilinear_satisfiesPoly_of_isPrimeRing (A := A)
  obtain ⟨M, instG, instM, hSimple, hFaith⟩ := isLeftPrimitiveRing_iff.mp ‹IsLeftPrimitiveRing A›
  let _ := instG
  let _ := instM
  have _ := hSimple
  have _ := hFaith
  let _ : DivisionRing (Module.End A M) := by classical exact Module.End.instDivisionRing
  have hc_ne : algebraMap ℤ (Module.End A M) (c 1) ≠ 0 := by
    rw [hc1, map_one]
    exact one_ne_zero
  have hkap := Algebra.finrank_end_op_and_algEquiv_matrix_of_multilinear (R := ℤ) (A := A)
    (M := M) (d := Algebra.minPIDegree A) (by omega) le_rfl hsat hc_ne
  exact ⟨hkap.2.2.2.2.2.2.1, hkap.2.2.2.2.2.2.2⟩

/-- For any left primitive `PI` ring `A`, `Subring.center A` is a field. -/
theorem isField_center_of_isLeftPrimitiveRing_isPI {A : Type u} [Ring A]
    [IsLeftPrimitiveRing A] [Algebra.IsPI ℤ A] :
    IsField (Subring.center A) := by
  have _ : IsSimpleRing A :=
    (isSimpleRing_and_isArtinianRing_of_isLeftPrimitiveRing_isPI (A := A)).1
  exact IsSimpleRing.isField_center A

/-- For any right primitive `PI` ring `A`, `Subring.center A` is a field. -/
theorem isField_center_of_isRightPrimitiveRing_isPI {A : Type u} [Ring A]
    [IsRightPrimitiveRing A] [Algebra.IsPI ℤ A] :
    IsField (Subring.center A) := by
  have _ : IsLeftPrimitiveRing Aᵐᵒᵖ := isRightPrimitiveRing_iff.mp ‹IsRightPrimitiveRing A›
  have _ : @Algebra.IsPI ℤ Aᵐᵒᵖ _ _ (Ring.toIntAlgebra Aᵐᵒᵖ) := isPI_int_mulOpposite
  have _ : IsSimpleRing Aᵐᵒᵖ :=
    (@isSimpleRing_and_isArtinianRing_of_isLeftPrimitiveRing_isPI Aᵐᵒᵖ _ _ _).1
  have _ : IsSimpleRing A := isSimpleRing_of_mulOpposite
  exact IsSimpleRing.isField_center A

private lemma isCentral_of_algEquiv_matrix {Z A D : Type*} [Field Z] [Ring A] [Algebra Z A]
    [Algebra.IsCentral Z A] [DivisionRing D] [Algebra Z D] {m : ℕ} (hm : 1 ≤ m)
    (e : A ≃ₐ[Z] Matrix (Fin m) (Fin m) D) : Algebra.IsCentral Z D := by
  constructor
  intro x hx
  let M : Matrix (Fin m) (Fin m) D := Matrix.scalar (Fin m) x
  have hM : M ∈ Subalgebra.center Z (Matrix (Fin m) (Fin m) D) := by
    rw [Subalgebra.mem_center_iff]
    intro B
    ext i j
    simp only [M, Matrix.scalar_apply, Matrix.mul_diagonal, Matrix.diagonal_mul]
    exact Subalgebra.mem_center_iff.mp hx (B i j)
  have heM : e.symm M ∈ Subalgebra.center Z A := by
    rw [Subalgebra.mem_center_iff]
    intro a
    apply e.injective
    rw [map_mul, map_mul, e.apply_symm_apply]
    exact Subalgebra.mem_center_iff.mp hM (e a)
  obtain ⟨z, hz⟩ := Algebra.IsCentral.out heM
  refine ⟨z, ?_⟩
  have hmat : Matrix.scalar (Fin m) (algebraMap Z D z) = M := by
    have h1 := congrArg e hz
    rw [e.apply_symm_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, Algebra.ofId_apply,
      e.commutes] at h1
    exact h1
  have h00 := congrArg (fun N : Matrix (Fin m) (Fin m) D ↦ N ⟨0, hm⟩ ⟨0, hm⟩) hmat
  simpa [M] using h00

private lemma finiteDimensional_of_algEquiv_matrix {Z A D : Type*} [Field Z] [Ring A]
    [Algebra Z A] [FiniteDimensional Z A] [DivisionRing D] [Algebra Z D] {m : ℕ} (hm : 1 ≤ m)
    (e : A ≃ₐ[Z] Matrix (Fin m) (Fin m) D) : FiniteDimensional Z D := by
  have _ : FiniteDimensional Z (Matrix (Fin m) (Fin m) D) :=
    Module.Finite.equiv e.toLinearEquiv
  let f : D →ₗ[Z] Matrix (Fin m) (Fin m) D :=
    { toFun := fun d ↦ Matrix.scalar (Fin m) d
      map_add' := fun d₁ d₂ ↦ by
        ext i j; simp only [Matrix.scalar_apply, Matrix.add_apply, Matrix.diagonal_apply]
        split_ifs <;> simp
      map_smul' := fun z d ↦ by
        ext i j; simp only [Matrix.scalar_apply, Matrix.smul_apply, Matrix.diagonal_apply,
          RingHom.id_apply, Algebra.smul_def]
        split_ifs <;> simp }
  have hf : Function.Injective f := fun d₁ d₂ h ↦ by
    have h00 := congrArg (fun N : Matrix (Fin m) (Fin m) D ↦ N ⟨0, hm⟩ ⟨0, hm⟩) h
    simpa [f] using h00
  exact Module.Finite.of_injective f hf

/-- **Kaplansky's Structure Theorem for Left Primitive PI Rings** (ring-level, with no base field
assumed): every left primitive ring `A` satisfying a proper integer polynomial identity is simple
and left Artinian, its center `Z = Subring.center A` is a field, `A` is a finite-dimensional central
simple `Z`-algebra of degree `Algebra.piDegree A ≥ 1` and dimension `Algebra.piDegree A ^ 2`,
splits over `AlgebraicClosure Z`, and is isomorphic over `Z` to `Matrix (Fin m) (Fin m) D` for a
finite-dimensional central division `Z`-algebra `D` with `1 ≤ m` and
`m * TauCeti.Algebra.deg Z D = Algebra.piDegree A`. -/
theorem kaplansky_leftPrimitive_pi {A : Type u} [Ring A] [IsLeftPrimitiveRing A]
    [Algebra.IsPI ℤ A] :
    let Z := Subring.center A
    let _ : Field Z := isField_center_of_isLeftPrimitiveRing_isPI.toField
    IsSimpleRing A ∧
      IsArtinianRing A ∧
      IsField Z ∧
      Algebra.IsCentral Z A ∧
      FiniteDimensional Z A ∧
      1 ≤ Algebra.piDegree A ∧
      Algebra.minPIDegree A = 2 * Algebra.piDegree A ∧
      TauCeti.Algebra.deg Z A = Algebra.piDegree A ∧
      Module.finrank Z A = Algebra.piDegree A ^ 2 ∧
      Nonempty (AlgebraicClosure Z ⊗[Z] A ≃ₐ[AlgebraicClosure Z]
        Matrix (Fin (Algebra.piDegree A)) (Fin (Algebra.piDegree A)) (AlgebraicClosure Z)) ∧
      ∃ (m : ℕ) (D : Type u) (_ : DivisionRing D) (_ : Algebra Z D),
        Algebra.IsCentral Z D ∧
          FiniteDimensional Z D ∧
          1 ≤ m ∧
          m * TauCeti.Algebra.deg Z D = Algebra.piDegree A ∧
          Nonempty (A ≃ₐ[Z] Matrix (Fin m) (Fin m) D) := by
  obtain ⟨hsimple, hart⟩ := isSimpleRing_and_isArtinianRing_of_isLeftPrimitiveRing_isPI (A := A)
  have _ : IsSimpleRing A := hsimple
  have _ : IsArtinianRing A := hart
  let Z := Subring.center A
  let _ : Field Z := isField_center_of_isLeftPrimitiveRing_isPI.toField
  have hZfield : IsField Z := isField_center_of_isLeftPrimitiveRing_isPI
  have hcent : Algebra.IsCentral Z A :=
    ⟨fun x hx ↦ ⟨⟨x, Subring.mem_center_iff.mpr fun g ↦
      Subalgebra.mem_center_iff.mp hx g⟩, rfl⟩⟩
  obtain ⟨hpi, hmin, c, hc1, hsat⟩ :=
    exists_monic_multilinear_satisfiesPoly_of_isPrimeRing (A := A)
  let fZ : FreeAlgebra Z (Fin (Algebra.minPIDegree A)) :=
    FreeAlgebra.multilinearPoly Z (Int.castRingHom Z ∘ c)
  have hfZ_ne : fZ ≠ 0 :=
    (FreeAlgebra.isMonic_multilinearPoly (by simp [hc1])).ne_zero
  have hfZ_deg : fZ.totalDegree ≤ Algebra.minPIDegree A :=
    (FreeAlgebra.totalDegree_multilinearPoly_of_one (by simp [hc1])).le
  have hfZ_sat : Algebra.SatisfiesPoly Z A fZ := fun v ↦ by
    have h0 := hsat v
    rw [FreeAlgebra.lift_multilinearPoly] at h0 ⊢
    simpa [fZ, Algebra.smul_def] using h0
  have hsimp_kap := IsSimpleRing.finiteDimensional_center_of_satisfiesPoly hfZ_ne hfZ_deg hfZ_sat
  have hfinZA : FiniteDimensional Z A := hsimp_kap.1
  have hdeg_eq : TauCeti.Algebra.deg Z A = Algebra.piDegree A :=
    (IsSimpleRing.piDegree_eq_deg Z A).symm
  have hfinrank : Module.finrank Z A = Algebra.piDegree A ^ 2 := by
    rw [← hdeg_eq]; exact hsimp_kap.2.2.1
  have hsplit : Nonempty (AlgebraicClosure Z ⊗[Z] A ≃ₐ[AlgebraicClosure Z]
      Matrix (Fin (Algebra.piDegree A)) (Fin (Algebra.piDegree A)) (AlgebraicClosure Z)) := by
    rw [← hdeg_eq]; exact hsimp_kap.2.2.2.2
  obtain ⟨M, instG, instM, hSimpleM, hFaithM⟩ :=
    isLeftPrimitiveRing_iff.mp ‹IsLeftPrimitiveRing A›
  let _ := instG
  let _ := instM
  have _ := hSimpleM
  have _ := hFaithM
  let _ : Module Z M := Module.compHom M (algebraMap Z A)
  have _ : IsScalarTower Z A M :=
    ⟨fun z a m ↦ by change (z.1 * a) • m = z.1 • (a • m); rw [mul_smul]⟩
  have hmod_kap := Algebra.finrank_end_op_and_algEquiv_matrix_of_satisfiesPoly
    (K := Z) (A := A) (M := M) hfZ_ne hfZ_deg hfZ_sat
  let E := Module.End A M
  let _ : DivisionRing E := by classical exact Module.End.instDivisionRing
  let m : ℕ := Module.finrank E M
  have hm_pos : 1 ≤ m := hmod_kap.2.1
  obtain ⟨eMat⟩ := hmod_kap.2.2.2.2.1
  have hcentD : Algebra.IsCentral Z Eᵐᵒᵖ := isCentral_of_algEquiv_matrix hm_pos eMat
  have hfinD : FiniteDimensional Z Eᵐᵒᵖ := finiteDimensional_of_algEquiv_matrix hm_pos eMat
  have hfinrank_D : Module.finrank Z Eᵐᵒᵖ = TauCeti.Algebra.deg Z Eᵐᵒᵖ ^ 2 :=
    (TauCeti.Algebra.deg_sq Z Eᵐᵒᵖ).symm
  have hfinrank_mat : Module.finrank Z (Matrix (Fin m) (Fin m) Eᵐᵒᵖ) =
      m ^ 2 * Module.finrank Z Eᵐᵒᵖ := by
    rw [Module.finrank_matrix, Fintype.card_fin, sq, mul_assoc]
  have hm_deg_sq : (m * TauCeti.Algebra.deg Z Eᵐᵒᵖ) ^ 2 = Algebra.piDegree A ^ 2 := by
    calc (m * TauCeti.Algebra.deg Z Eᵐᵒᵖ) ^ 2
        = m ^ 2 * TauCeti.Algebra.deg Z Eᵐᵒᵖ ^ 2 := mul_pow m _ 2
      _ = m ^ 2 * Module.finrank Z Eᵐᵒᵖ := by rw [hfinrank_D]
      _ = Module.finrank Z (Matrix (Fin m) (Fin m) Eᵐᵒᵖ) := hfinrank_mat.symm
      _ = Module.finrank Z A := eMat.toLinearEquiv.finrank_eq.symm
      _ = Algebra.piDegree A ^ 2 := hfinrank
  have hm_deg : m * TauCeti.Algebra.deg Z Eᵐᵒᵖ = Algebra.piDegree A :=
    Nat.pow_left_injective (by norm_num : 2 ≠ 0) hm_deg_sq
  refine ⟨hsimple, hart, hZfield, hcent, hfinZA, hpi, hmin, hdeg_eq, hfinrank, hsplit,
    m, Eᵐᵒᵖ, inferInstance, inferInstance, hcentD, hfinD, hm_pos, hm_deg, ⟨eMat⟩⟩

/-- **Kaplansky's Structure Theorem for Right Primitive PI Rings**: right-primitive analogue of
`kaplansky_leftPrimitive_pi`. -/
theorem kaplansky_rightPrimitive_pi {A : Type u} [Ring A] [IsRightPrimitiveRing A]
    [Algebra.IsPI ℤ A] :
    let Z := Subring.center A
    let _ : Field Z := isField_center_of_isRightPrimitiveRing_isPI.toField
    IsSimpleRing A ∧
      IsArtinianRing A ∧
      IsField Z ∧
      Algebra.IsCentral Z A ∧
      FiniteDimensional Z A ∧
      1 ≤ Algebra.piDegree A ∧
      Algebra.minPIDegree A = 2 * Algebra.piDegree A ∧
      TauCeti.Algebra.deg Z A = Algebra.piDegree A ∧
      Module.finrank Z A = Algebra.piDegree A ^ 2 ∧
      Nonempty (AlgebraicClosure Z ⊗[Z] A ≃ₐ[AlgebraicClosure Z]
        Matrix (Fin (Algebra.piDegree A)) (Fin (Algebra.piDegree A)) (AlgebraicClosure Z)) ∧
      ∃ (m : ℕ) (D : Type u) (_ : DivisionRing D) (_ : Algebra Z D),
        Algebra.IsCentral Z D ∧
          FiniteDimensional Z D ∧
          1 ≤ m ∧
          m * TauCeti.Algebra.deg Z D = Algebra.piDegree A ∧
          Nonempty (A ≃ₐ[Z] Matrix (Fin m) (Fin m) D) := by
  have _ : IsLeftPrimitiveRing Aᵐᵒᵖ := isRightPrimitiveRing_iff.mp ‹IsRightPrimitiveRing A›
  have _ : @Algebra.IsPI ℤ Aᵐᵒᵖ _ _ (Ring.toIntAlgebra Aᵐᵒᵖ) := isPI_int_mulOpposite
  have _ : IsSimpleRing Aᵐᵒᵖ :=
    (@isSimpleRing_and_isArtinianRing_of_isLeftPrimitiveRing_isPI Aᵐᵒᵖ _ _ _).1
  have _ : IsSimpleRing A := isSimpleRing_of_mulOpposite
  have _ : IsLeftPrimitiveRing A := inferInstance
  exact kaplansky_leftPrimitive_pi (A := A)

/-- For any `PI` ring `A`, simplicity coincides with left primitivity. -/
theorem isSimpleRing_iff_isLeftPrimitiveRing_of_isPI {A : Type u} [Ring A] [Algebra.IsPI ℤ A] :
    IsSimpleRing A ↔ IsLeftPrimitiveRing A :=
  ⟨fun _ ↦ inferInstance, fun _ ↦
    (isSimpleRing_and_isArtinianRing_of_isLeftPrimitiveRing_isPI (A := A)).1⟩

/-- For any `PI` ring `A`, simplicity coincides with right primitivity. -/
theorem isSimpleRing_iff_isRightPrimitiveRing_of_isPI {A : Type u} [Ring A] [Algebra.IsPI ℤ A] :
    IsSimpleRing A ↔ IsRightPrimitiveRing A :=
  ⟨fun _ ↦ inferInstance, fun _ ↦ (kaplansky_rightPrimitive_pi (A := A)).1⟩

/-- In any `PI` ring `A`, a two-sided ideal `P` is left primitive (`P.asIdeal.IsPrimitive`) if and
only if `P` is a maximal two-sided ideal (`P.IsMaximal`, equivalently `IsCoatom P`). -/
theorem isPrimitive_iff_isMaximal_twoSidedIdeal_of_isPI {A : Type u} [Ring A] [Algebra.IsPI ℤ A]
    (P : TwoSidedIdeal A) :
    P.asIdeal.IsPrimitive ↔ P.IsMaximal := by
  let π : A →ₐ[ℤ] A ⧸ P :=
    { TwoSidedIdeal.Quotient.mkRingHom P with commutes' := fun _ ↦ by simp }
  have hπ : Function.Surjective π := fun q ↦ by
    obtain ⟨a, ha⟩ := TwoSidedIdeal.Quotient.mk_surjective P q
    refine ⟨a, ?_⟩
    change (TwoSidedIdeal.Quotient.mkRingHom P) a = q
    rw [TwoSidedIdeal.Quotient.coe_mkRingHom]
    exact ha
  have hpi : Algebra.IsPI ℤ (A ⧸ P) := Algebra.IsPI.of_surjective π hπ
  have _ : @Algebra.IsPI ℤ (A ⧸ P) _ _ (Ring.toIntAlgebra (A ⧸ P)) := by
    rw [algebra_int_eq (Ring.toIntAlgebra (A ⧸ P)) (TwoSidedIdeal.Quotient.algebra P)]
    exact hpi
  rw [← TwoSidedIdeal.isLeftPrimitiveRing_quotient_iff_isPrimitive,
    ← @isSimpleRing_iff_isLeftPrimitiveRing_of_isPI (A ⧸ P) _ ‹_›,
    ← TwoSidedIdeal.isMaximal_iff_isSimpleRing_quotient]

end KaplanskyRingLevel

/-! ### 3. Posner's Classical Order and Two-Sided Goldie Theorem -/

section PosnerClassicalOrder

private lemma leftTorsionSet_centerNonZero_eq_zero {A : Type*} [Ring A] [IsPrimeRing A] :
    OreLocalization.leftTorsionSet (IsPrimeRing.centerNonZero A) = {0} := by
  ext r
  simp only [OreLocalization.mem_leftTorsionSet_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨s, hs⟩
    exact (mem_nonZeroDivisors_iff.mp (IsPrimeRing.isRegularSubmonoid_centerNonZero A s.2)).1 r hs
  · rintro rfl
    exact ⟨1, mul_zero _⟩

private lemma isLeftDenominatorSetWith_centerNonZero_bot {A : Type*} [Ring A] [IsPrimeRing A] :
    OreLocalization.IsLeftDenominatorSetWith (IsPrimeRing.centerNonZero A) ⊥ := by
  refine ⟨OreLocalization.isLeftDenominatorSet_iff_nonempty_oreSet.mpr
    ⟨IsPrimeRing.zero_notMem_centerNonZero A, ⟨inferInstance⟩⟩, fun r ↦ ?_⟩
  rw [TwoSidedIdeal.mem_bot, leftTorsionSet_centerNonZero_eq_zero, Set.mem_singleton_iff]

/-- The Posner quotient `IsPrimeRing.PosnerQuotient A` of any prime `PI` ring `A` is left
Artinian. -/
theorem isArtinianRing_posnerQuotient {A : Type u} [Ring A] [IsPrimeRing A] [Algebra.IsPI ℤ A] :
    IsArtinianRing (IsPrimeRing.PosnerQuotient A) := by
  let Q := IsPrimeRing.PosnerQuotient A
  let ZQ := Subring.center Q
  let _ : Field ZQ := IsPrimeRing.isField_center_posnerQuotient.toField
  have _ : FiniteDimensional ZQ Q := (IsPrimeRing.posner_theorem (A := A)).2.1
  exact isArtinian_of_tower ZQ (inferInstance : IsArtinian ZQ Q)

/-- The Posner quotient `IsPrimeRing.PosnerQuotient A` of any prime `PI` ring `A` is semisimple. -/
theorem isSemisimpleRing_posnerQuotient {A : Type u} [Ring A] [IsPrimeRing A] [Algebra.IsPI ℤ A] :
    IsSemisimpleRing (IsPrimeRing.PosnerQuotient A) := by
  have _ : IsSimpleRing (IsPrimeRing.PosnerQuotient A) := IsPrimeRing.isSimpleRing_posnerQuotient
  have _ : IsArtinianRing (IsPrimeRing.PosnerQuotient A) := isArtinianRing_posnerQuotient
  exact inferInstance

/-- Every two-sided regular element `c ∈ nonZeroDivisors A` of a prime `PI` ring `A` maps to a unit
in `IsPrimeRing.PosnerQuotient A`. -/
theorem isUnit_numeratorRingHom_of_mem_nonZeroDivisors {A : Type u} [Ring A] [IsPrimeRing A]
    [Algebra.IsPI ℤ A] {c : A} (hc : c ∈ nonZeroDivisors A) :
    IsUnit (OreLocalization.numeratorRingHom (S := IsPrimeRing.centerNonZero A) c) := by
  have _ : IsSemisimpleRing (IsPrimeRing.PosnerQuotient A) := isSemisimpleRing_posnerQuotient
  exact OreLocalization.isUnit_numeratorRingHom_of_mem_nonZeroDivisors_of_isSemisimpleRing
    (S := IsPrimeRing.centerNonZero A) leftTorsionSet_centerNonZero_eq_zero ⟨c, hc⟩

private lemma isPrimeRing_mulOpposite {A : Type*} [Ring A] [IsPrimeRing A] :
    IsPrimeRing Aᵐᵒᵖ := by
  rw [isPrimeRing_iff_forall_mul_mul_eq_zero]
  refine ⟨inferInstance, fun a b hab ↦ ?_⟩
  have h := (isPrimeRing_iff_forall_mul_mul_eq_zero (R := A)).mp inferInstance |>.2
    b.unop a.unop fun r ↦ by
      have hr := congrArg MulOpposite.unop (hab (MulOpposite.op r))
      simpa [mul_assoc] using hr
  exact h.symm.imp (fun h0 ↦ MulOpposite.unop_injective (by simpa using h0))
    (fun h0 ↦ MulOpposite.unop_injective (by simpa using h0))

private lemma nonZeroDivisors_op_eq {A : Type*} [Ring A] :
    (nonZeroDivisors A).op = nonZeroDivisors Aᵐᵒᵖ := by
  ext x
  exact (OreLocalization.mem_nonZeroDivisors_mulOpposite_iff (x := x.unop)).symm

/-- In any prime `PI` ring `A`, the submonoid `nonZeroDivisors A` of regular elements is a
two-sided denominator set (`OreLocalization.IsDenominatorSet`). -/
theorem isDenominatorSet_nonZeroDivisors_of_isPrimeRing_isPI {A : Type u} [Ring A]
    [IsPrimeRing A] [Algebra.IsPI ℤ A] :
    OreLocalization.IsDenominatorSet (nonZeroDivisors A) := by
  have hleft : OreLocalization.IsLeftDenominatorSet (nonZeroDivisors A) := by
    have _ : IsSemisimpleRing (IsPrimeRing.PosnerQuotient A) := isSemisimpleRing_posnerQuotient
    exact (OreLocalization.isLeftDenominatorSetWith_nonZeroDivisors_of_isSemisimpleRing
      (S := IsPrimeRing.centerNonZero A)
      isLeftDenominatorSetWith_centerNonZero_bot).isLeftDenominatorSet
  have hright : OreLocalization.IsRightDenominatorSet (nonZeroDivisors A) := by
    rw [OreLocalization.isRightDenominatorSet_iff_isLeftDenominatorSet_mulOpposite,
      nonZeroDivisors_op_eq]
    have _ : IsPrimeRing Aᵐᵒᵖ := isPrimeRing_mulOpposite
    have _ : @Algebra.IsPI ℤ Aᵐᵒᵖ _ _ (Ring.toIntAlgebra Aᵐᵒᵖ) := isPI_int_mulOpposite
    have _ : IsSemisimpleRing (IsPrimeRing.PosnerQuotient Aᵐᵒᵖ) :=
      @isSemisimpleRing_posnerQuotient Aᵐᵒᵖ _ _ ‹_›
    exact (OreLocalization.isLeftDenominatorSetWith_nonZeroDivisors_of_isSemisimpleRing
      (S := IsPrimeRing.centerNonZero Aᵐᵒᵖ)
      isLeftDenominatorSetWith_centerNonZero_bot).isLeftDenominatorSet
  exact ⟨hleft, hright⟩

/-- Every prime `PI` ring `A` is a two-sided Goldie ring (`IsGoldieRing A`). -/
theorem isGoldieRing_of_isPrimeRing_isPI {A : Type u} [Ring A] [IsPrimeRing A]
    [Algebra.IsPI ℤ A] :
    IsGoldieRing A := by
  have hleft : IsLeftGoldieRing A := by
    have _ : IsSemisimpleRing (IsPrimeRing.PosnerQuotient A) := isSemisimpleRing_posnerQuotient
    exact (OreLocalization.isSemiprimeRing_and_isLeftGoldieRing_of_isSemisimpleRing
      (S := IsPrimeRing.centerNonZero A) leftTorsionSet_centerNonZero_eq_zero).2
  have hright : IsRightGoldieRing A := by
    rw [isRightGoldieRing_iff_isLeftGoldieRing_mulOpposite]
    have _ : IsPrimeRing Aᵐᵒᵖ := isPrimeRing_mulOpposite
    have _ : @Algebra.IsPI ℤ Aᵐᵒᵖ _ _ (Ring.toIntAlgebra Aᵐᵒᵖ) := isPI_int_mulOpposite
    have _ : IsSemisimpleRing (IsPrimeRing.PosnerQuotient Aᵐᵒᵖ) :=
      @isSemisimpleRing_posnerQuotient Aᵐᵒᵖ _ _ ‹_›
    exact (OreLocalization.isSemiprimeRing_and_isLeftGoldieRing_of_isSemisimpleRing
      (S := IsPrimeRing.centerNonZero Aᵐᵒᵖ) leftTorsionSet_centerNonZero_eq_zero).2
  exact ⟨hleft, hright⟩

section GoldieQuotientEquiv

variable {A : Type u} [Ring A] [IsPrimeRing A] [Algebra.IsPI ℤ A]
  [OreLocalization.OreSet (nonZeroDivisors A)]

/-- Canonical ring isomorphism `GoldieQuotient A ≃+* IsPrimeRing.PosnerQuotient A` identifying
the classical quotient ring of a prime `PI` ring `A` with its central Posner quotient. -/
noncomputable def goldieQuotientRingEquivPosnerQuotient :
    GoldieQuotient A ≃+* IsPrimeRing.PosnerQuotient A :=
  @OreLocalization.goldieQuotientRingEquivOfIsSemisimpleRing A _
    (IsPrimeRing.centerNonZero A) _ _ isSemisimpleRing_posnerQuotient
    leftTorsionSet_centerNonZero_eq_zero

/-- Evaluating `goldieQuotientRingEquivPosnerQuotient` on an Ore fraction `r /ₒ c`. -/
@[simp, grind =]
theorem goldieQuotientRingEquivPosnerQuotient_oreDiv (r : A) (c : nonZeroDivisors A) :
    goldieQuotientRingEquivPosnerQuotient (r /ₒ c) =
      ↑(isUnit_numeratorRingHom_of_mem_nonZeroDivisors c.2).unit⁻¹ *
        OreLocalization.numeratorRingHom (S := IsPrimeRing.centerNonZero A) r := by
  have _ : IsSemisimpleRing (IsPrimeRing.PosnerQuotient A) := isSemisimpleRing_posnerQuotient
  exact OreLocalization.goldieQuotientRingEquivOfIsSemisimpleRing_oreDiv
    (S := IsPrimeRing.centerNonZero A) leftTorsionSet_centerNonZero_eq_zero r c

/-- Definitional characterization of `goldieQuotientRingEquivPosnerQuotient` via
`OreLocalization.ringEquivOfLeOfIsUnit`. -/
lemma goldieQuotientRingEquivPosnerQuotient_def :
    goldieQuotientRingEquivPosnerQuotient (A := A) =
      OreLocalization.ringEquivOfLeOfIsUnit
        (OreLocalization.isRegularSubmonoid_iff.mp (IsPrimeRing.isRegularSubmonoid_centerNonZero A))
        (fun c ↦ isUnit_numeratorRingHom_of_mem_nonZeroDivisors c.2) := by
  apply RingEquiv.ext
  exact OreLocalization.ind fun r c ↦ by
    rw [goldieQuotientRingEquivPosnerQuotient_oreDiv, OreLocalization.ringEquivOfLeOfIsUnit_oreDiv]

/-- `goldieQuotientRingEquivPosnerQuotient` intertwines the canonical numerator homomorphisms. -/
@[grind =]
theorem goldieQuotientRingEquivPosnerQuotient_numeratorRingHom (r : A) :
    goldieQuotientRingEquivPosnerQuotient (OreLocalization.numeratorRingHom r) =
      OreLocalization.numeratorRingHom (S := IsPrimeRing.centerNonZero A) r := by
  have _ : IsSemisimpleRing (IsPrimeRing.PosnerQuotient A) := isSemisimpleRing_posnerQuotient
  exact OreLocalization.goldieQuotientRingEquivOfIsSemisimpleRing_numeratorRingHom
    (S := IsPrimeRing.centerNonZero A) leftTorsionSet_centerNonZero_eq_zero r

/-- Evaluating `(goldieQuotientRingEquivPosnerQuotient).symm` on a central fraction `r /ₒ s`. -/
@[simp, grind =]
theorem goldieQuotientRingEquivPosnerQuotient_symm_oreDiv (r : A)
    (s : IsPrimeRing.centerNonZero A) :
    (goldieQuotientRingEquivPosnerQuotient (A := A)).symm (r /ₒ s) =
      r /ₒ ⟨s.1, IsPrimeRing.isRegularSubmonoid_centerNonZero A s.2⟩ := by
  have _ : IsSemisimpleRing (IsPrimeRing.PosnerQuotient A) := isSemisimpleRing_posnerQuotient
  exact OreLocalization.goldieQuotientRingEquivOfIsSemisimpleRing_symm_oreDiv
    (S := IsPrimeRing.centerNonZero A) leftTorsionSet_centerNonZero_eq_zero r s

/-- The inverse of `goldieQuotientRingEquivPosnerQuotient` intertwines canonical numerator
homomorphisms. -/
@[grind =]
theorem goldieQuotientRingEquivPosnerQuotient_symm_numeratorRingHom (r : A) :
    (goldieQuotientRingEquivPosnerQuotient (A := A)).symm
        (OreLocalization.numeratorRingHom (S := IsPrimeRing.centerNonZero A) r) =
      OreLocalization.numeratorRingHom r := by
  have _ : IsSemisimpleRing (IsPrimeRing.PosnerQuotient A) := isSemisimpleRing_posnerQuotient
  exact OreLocalization.goldieQuotientRingEquivOfIsSemisimpleRing_symm_numeratorRingHom
    (S := IsPrimeRing.centerNonZero A) leftTorsionSet_centerNonZero_eq_zero r

end GoldieQuotientEquiv

/-- For any prime `PI` ring `A`, the canonical embedding `A →+* IsPrimeRing.PosnerQuotient A` is
simultaneously a left and a right Ore localization at `nonZeroDivisors A`. -/
theorem isLeftAndRightOreLocalization_posnerQuotient {A : Type u} [Ring A] [IsPrimeRing A]
    [Algebra.IsPI ℤ A] :
    OreLocalization.IsLeftOreLocalization (nonZeroDivisors A)
        (OreLocalization.numeratorRingHom (S := IsPrimeRing.centerNonZero A) (R := A)) ∧
      OreLocalization.IsRightOreLocalization (nonZeroDivisors A)
        (OreLocalization.numeratorRingHom (S := IsPrimeRing.centerNonZero A) (R := A)) := by
  have hinj := IsPrimeRing.numeratorRingHom_centerNonZero_injective A
  have hunit : ∀ c : nonZeroDivisors A,
      IsUnit (OreLocalization.numeratorRingHom (S := IsPrimeRing.centerNonZero A) (c : A)) :=
    fun c ↦ isUnit_numeratorRingHom_of_mem_nonZeroDivisors c.2
  refine ⟨⟨hinj, hunit, fun q ↦ ?_⟩, ⟨hinj, hunit, fun q ↦ ?_⟩⟩
  · induction q using OreLocalization.ind with
    | _ r s =>
      exact ⟨r, ⟨s.1, IsPrimeRing.isRegularSubmonoid_centerNonZero A s.2⟩,
        OreLocalization.numeratorRingHom_coe_mul_oreDiv r s⟩
  · induction q using OreLocalization.ind with
    | _ r s =>
      exact ⟨r, ⟨s.1, IsPrimeRing.isRegularSubmonoid_centerNonZero A s.2⟩,
        OreLocalization.oreDiv_mul_numeratorRingHom_coe
          (IsPrimeRing.isCentralSubmonoid_centerNonZero A) r s⟩

/-- **Central clearing of regular elements**: for every regular element `c ∈ nonZeroDivisors A` of
a prime `PI` ring `A`, there exist `b : A` and `s : IsPrimeRing.centerNonZero A` such that
`c * b = s.1` and `b * c = s.1`. -/
theorem exists_mul_eq_centerNonZero_of_mem_nonZeroDivisors {A : Type u} [Ring A]
    [IsPrimeRing A] [Algebra.IsPI ℤ A] {c : A} (hc : c ∈ nonZeroDivisors A) :
    ∃ (b : A) (s : IsPrimeRing.centerNonZero A), c * b = s.1 ∧ b * c = s.1 := by
  let u := (isUnit_numeratorRingHom_of_mem_nonZeroDivisors hc).unit
  have hu : (u : IsPrimeRing.PosnerQuotient A) =
      OreLocalization.numeratorRingHom (S := IsPrimeRing.centerNonZero A) c :=
    (isUnit_numeratorRingHom_of_mem_nonZeroDivisors hc).unit_spec
  obtain ⟨b, s, hbs⟩ : ∃ (b : A) (s : IsPrimeRing.centerNonZero A), (↑u⁻¹ : _) = b /ₒ s := by
    induction (↑u⁻¹ : IsPrimeRing.PosnerQuotient A) using OreLocalization.ind with
    | _ b s => exact ⟨b, s, rfl⟩
  have hcb : c * b = s.1 := by
    apply IsPrimeRing.numeratorRingHom_centerNonZero_injective A
    rw [map_mul, ← hu, ← OreLocalization.numeratorRingHom_coe_mul_oreDiv b s, ← hbs,
      ← mul_assoc,
      ← OreLocalization.numeratorRingHom_coe_mul_comm
        (IsPrimeRing.isCentralSubmonoid_centerNonZero A) s u,
      mul_assoc, Units.mul_inv, mul_one]
  have hbc : b * c = s.1 := by
    apply IsPrimeRing.numeratorRingHom_centerNonZero_injective A
    rw [map_mul, ← hu, ← OreLocalization.numeratorRingHom_coe_mul_oreDiv b s, ← hbs,
      mul_assoc, Units.inv_mul, mul_one]
  exact ⟨b, s, hcb, hbc⟩

/-- **Central intersection of essential left ideals**: every essential left ideal `L` of a prime
`PI` ring `A` contains a nonzero central element `s ∈ Subring.center A`. -/
theorem exists_mem_center_ne_zero_of_isEssential {A : Type u} [Ring A] [IsPrimeRing A]
    [Algebra.IsPI ℤ A] {L : Submodule A A} (hL : TauCeti.IsEssential L) :
    ∃ s ∈ Subring.center A, s ≠ 0 ∧ s ∈ L := by
  have hG := isGoldieRing_of_isPrimeRing_isPI (A := A)
  obtain ⟨c, hcL, hcreg⟩ :=
    (IsSemiprimeRing.isEssential_iff_exists_mem_nonZeroDivisors inferInstance
      hG.isLeftGoldieRing).mp hL
  obtain ⟨b, s, _, hbc⟩ := exists_mul_eq_centerNonZero_of_mem_nonZeroDivisors hcreg
  have hs := (IsPrimeRing.mem_centerNonZero_iff A).mp s.2
  exact ⟨s.1, hs.1, hs.2, hbc ▸ L.smul_mem b hcL⟩

/-- **Posner's Classical Order Theorem**: for every prime `PI` ring `A`, its central localization
`Q = IsPrimeRing.PosnerQuotient A` is a simple, left Artinian, semisimple, finite-dimensional
central simple algebra of degree `Algebra.piDegree A ≥ 1` and dimension `Algebra.piDegree A ^ 2`
over `Subring.center Q ≃+* FractionRing (Subring.center A)`; `A` is a two-sided Goldie ring whose
regular submonoid `nonZeroDivisors A` is a two-sided denominator set; the canonical embedding
`A →+* Q` is simultaneously a left and right Ore localization at `nonZeroDivisors A` identifying
`GoldieQuotient A ≃+* Q`; and `A` and `Q` satisfy the exact same polynomial identities over `ℤ`. -/
theorem posner_classical_order_theorem {A : Type u} [Ring A] [IsPrimeRing A] [Algebra.IsPI ℤ A] :
    let Q := IsPrimeRing.PosnerQuotient A
    let ZQ := Subring.center Q
    let _ : Field ZQ := IsPrimeRing.isField_center_posnerQuotient.toField
    IsSimpleRing Q ∧
      IsArtinianRing Q ∧
      IsSemisimpleRing Q ∧
      Algebra.IsCentral ZQ Q ∧
      FiniteDimensional ZQ Q ∧
      1 ≤ Algebra.piDegree A ∧
      Algebra.minPIDegree A = 2 * Algebra.piDegree A ∧
      TauCeti.Algebra.deg ZQ Q = Algebra.piDegree A ∧
      Module.finrank ZQ Q = Algebra.piDegree A ^ 2 ∧
      Nonempty (ZQ ≃+* FractionRing (Subring.center A)) ∧
      IsGoldieRing A ∧
      OreLocalization.IsDenominatorSet (nonZeroDivisors A) ∧
      OreLocalization.IsLeftOreLocalization (nonZeroDivisors A)
        (OreLocalization.numeratorRingHom (S := IsPrimeRing.centerNonZero A) (R := A)) ∧
      OreLocalization.IsRightOreLocalization (nonZeroDivisors A)
        (OreLocalization.numeratorRingHom (S := IsPrimeRing.centerNonZero A) (R := A)) ∧
      (∃ (_ : OreLocalization.OreSet (nonZeroDivisors A)),
        Nonempty (GoldieQuotient A ≃+* Q)) ∧
      ∀ (X : Type) (f : FreeAlgebra ℤ X),
        Algebra.SatisfiesPoly ℤ Q f ↔ Algebra.SatisfiesPoly ℤ A f := by
  have hpos := IsPrimeRing.posner_theorem (A := A)
  have hG := isGoldieRing_of_isPrimeRing_isPI (A := A)
  have hden := isDenominatorSet_nonZeroDivisors_of_isPrimeRing_isPI (A := A)
  have hore := isLeftAndRightOreLocalization_posnerQuotient (A := A)
  let _ : OreLocalization.OreSet (nonZeroDivisors A) := hden.isLeftDenominatorSet.oreSet
  exact ⟨IsPrimeRing.isSimpleRing_posnerQuotient, isArtinianRing_posnerQuotient,
    isSemisimpleRing_posnerQuotient, hpos.1, hpos.2.1, hpos.2.2.1, hpos.2.2.2.1,
    hpos.2.2.2.2.1, hpos.2.2.2.2.2, ⟨IsPrimeRing.centerPosnerQuotientRingEquivFractionRing A⟩,
    hG, hden, hore.1, hore.2, ⟨inferInstance, ⟨goldieQuotientRingEquivPosnerQuotient⟩⟩,
    fun _ f ↦ satisfiesPoly_int_posnerQuotient_iff f⟩

end PosnerClassicalOrder

/-! ### 4. Concrete Non-Degenerate Witnesses -/

-- Positive witness: `Matrix (Fin 2) (Fin 2) ℤ` is a nontrivial prime PI two-sided Goldie order
-- of PI-degree 2 whose Posner quotient is simple Artinian.
example :
    Nontrivial (Matrix (Fin 2) (Fin 2) ℤ) ∧
      IsPrimeRing (Matrix (Fin 2) (Fin 2) ℤ) ∧
      Algebra.IsPI ℤ (Matrix (Fin 2) (Fin 2) ℤ) ∧
      Algebra.piDegree (Matrix (Fin 2) (Fin 2) ℤ) = 2 ∧
      IsGoldieRing (Matrix (Fin 2) (Fin 2) ℤ) ∧
      OreLocalization.IsDenominatorSet (nonZeroDivisors (Matrix (Fin 2) (Fin 2) ℤ)) := by
  have _ : IsPrimeRing ℤ := Int.isPrimeRing
  have _ : IsPrimeRing (Matrix (Fin 2) (Fin 2) ℤ) := matrix_isPrimeRing_iff.mpr inferInstance
  have hpi_int : @Algebra.IsPI ℤ (Matrix (Fin 2) (Fin 2) ℤ) _ _
      (Ring.toIntAlgebra (Matrix (Fin 2) (Fin 2) ℤ)) := by
    have h1 : 1 ≤ Algebra.minPIDegree (Matrix (Fin 2) (Fin 2) ℤ) := by
      rw [(Matrix.minPIDegree_and_piDegree_fin_two_int).1]; omega
    obtain ⟨_, _, f, hf_m, _, hsat⟩ :=
      Algebra.mem_monicPIDegreeSet_iff.mp (Algebra.minPIDegree_mem_of_one_le h1)
    exact @Algebra.IsPI.of_satisfiesPoly_fin ℤ (Matrix (Fin 2) (Fin 2) ℤ) _ _
      (Ring.toIntAlgebra _) _ f hf_m.hasUnitWordCoeff hsat
  have hpi : Algebra.IsPI ℤ (Matrix (Fin 2) (Fin 2) ℤ) := by
    rw [algebra_int_eq Matrix.instAlgebra (Ring.toIntAlgebra (Matrix (Fin 2) (Fin 2) ℤ))]
    exact hpi_int
  exact ⟨inferInstance, inferInstance, hpi,
    (Matrix.minPIDegree_and_piDegree_fin_two_int).2,
    @isGoldieRing_of_isPrimeRing_isPI (Matrix (Fin 2) (Fin 2) ℤ) _ _ hpi_int,
    @isDenominatorSet_nonZeroDivisors_of_isPrimeRing_isPI (Matrix (Fin 2) (Fin 2) ℤ) _ _ hpi_int⟩

-- Sharpness witness: `Module.End ℚ (ℕ →₀ ℚ)` is nontrivial and left primitive, yet neither simple
-- nor a `PI` ring over `ℤ` (showing the necessity of `Algebra.IsPI ℤ A` in Kaplansky's theorem).
example :
    Nontrivial (Module.End ℚ (ℕ →₀ ℚ)) ∧
      IsLeftPrimitiveRing (Module.End ℚ (ℕ →₀ ℚ)) ∧
      ¬ IsSimpleRing (Module.End ℚ (ℕ →₀ ℚ)) ∧
      ¬ Algebra.IsPI ℤ (Module.End ℚ (ℕ →₀ ℚ)) := by
  have h := Module.End.isLeftPrimitiveRing_and_not_isSimpleRing_finsupp_rat
  refine ⟨h.1, h.2.1, h.2.2.2.2, fun hpi ↦ ?_⟩
  have _ : IsLeftPrimitiveRing (Module.End ℚ (ℕ →₀ ℚ)) := h.2.1
  have hpi_int : @Algebra.IsPI ℤ (Module.End ℚ (ℕ →₀ ℚ)) _ _
      (Ring.toIntAlgebra (Module.End ℚ (ℕ →₀ ℚ))) := by
    rw [algebra_int_eq (Ring.toIntAlgebra (Module.End ℚ (ℕ →₀ ℚ))) _]
    exact hpi
  exact h.2.2.2.2
    ((@isSimpleRing_iff_isLeftPrimitiveRing_of_isPI (Module.End ℚ (ℕ →₀ ℚ)) _ hpi_int).mpr
      inferInstance)

end PaperLib.RingTheory.PolynomialIdentity
