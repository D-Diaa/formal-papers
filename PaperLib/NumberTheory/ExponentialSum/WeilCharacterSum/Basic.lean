module

public import PaperLib.NumberTheory.ExponentialSum.WeilCharacterSum.Defs
public import Mathlib.Analysis.Real.Sqrt

import PaperLib.NumberTheory.ExponentialSum.KummerCount
import PaperLib.NumberTheory.ExponentialSum.MonicLSeries
import Mathlib.FieldTheory.Finite.Basic
import TauCeti.FieldTheory.FunctionField.ConstantExtension.Unramified
import TauCeti.FieldTheory.FunctionField.Place.Extension.Radical
import TauCeti.FieldTheory.FunctionField.Place.Extension.Tower
import TauCeti.FieldTheory.FunctionField.Place.RatFunc.Order
import TauCeti.FieldTheory.FunctionField.Place.RatFunc.Residue
import TauCeti.FieldTheory.Kummer.Cyclic

/-!
# Weil's Character Sum Bound for General Polynomials over `ZMod p`

Building on `PaperLib.NumberTheory.ExponentialSum.WeilCharacterSum.Defs`, this module proves
Weil's sharp character sum bound for arbitrary polynomials over $\mathbb{F}_p$ unconditionally
under standard Lean axioms:

1. **Kummer cover and local fibre splitting**: construction of the degree-$d$ Kummer function-field
   cover $K = \mathbb{F}_p(X)[y]/(y^d - \prod_{q \in S} q^{e(q)})$, exact constant-field
   verification $\mathbb{F}_p = \widetilde{\mathbb{F}_p} \subset K$, and unramified/ramified local
   fibre trace sums matching `PaperLib.ExponentialSum.polyWeight`.
2. **General Weil bound over $\mathbb{F}_p$**: zeta-polynomial factorization against the
   polynomial $L$-functions `PaperLib.ExponentialSum.polyLPoly`, Curve Riemann Hypothesis
   application, reduction from arbitrary $f \in \mathbb{F}_p[X]$ by removing $d$-th powers and
   common exponent divisors (measured by `PaperLib.ExponentialSum.distinctRootCount`), giving
   `PaperLib.ZMod.norm_sum_mulChar_eval_le` and its integer-polynomial specialization
   `PaperLib.ZMod.norm_sum_mulChar_eval_intPoly_le`.

## Main results

* `PaperLib.ZMod.norm_sum_mulChar_eval_le`: Weil's character sum bound for general polynomials
  $f \in (\mathbb{Z}/p\mathbb{Z})[X]$ not of the form $c g^{\mathrm{ord}(\chi)}$.
* `PaperLib.ZMod.norm_sum_mulChar_eval_intPoly_le`: integer-polynomial specialization modulo $p$.

## References

* A. Weil, *On some exponential sums* (1948), Proc. Nat. Acad. Sci. U.S.A. **34**, 204–207,
  DOI `10.1073/pnas.34.5.204`.
* L. Carlitz and S. Uchiyama, *Bounds for exponential sums* (1957), Duke Math. J.,
  DOI `10.1215/s0012-7094-57-02406-7`.
* E. Bombieri, *On exponential sums in finite fields* (1966), Amer. J. Math. **88**, 71–105,
  DOI `10.2307/2373048`.
* W. M. Schmidt, *Equations over Finite Fields: An Elementary Approach* (1976), Lecture Notes in
  Mathematics **536**, Springer, Chapter II, DOI `10.1007/bfb0080437`.
* C. J. Moreno and O. Moreno, *Exponential sums and Goppa codes. I* (1991), Proc. Amer. Math.
  Soc., DOI `10.1090/s0002-9939-1991-1028291-1`.
* R. Lidl and H. Niederreiter, *Finite Fields* (1996), Cambridge University Press,
  DOI `10.1017/cbo9780511525926`.

## Tags

finite field, exponential sum, multiplicative character, Weil bound, Kummer extension
-/

public section

open Polynomial Finset TauCeti PaperLib.ExponentialSum ExponentialSum
open scoped BigOperators IntermediateField PowerSeries

namespace PaperLib.ZMod

/-! ### 1. Kummer cover, exact constant field, local fibre splitting, and Weil bound -/

section WeilPolyBound

variable {p : ℕ} [Fact p.Prime]

private lemma norm_mulChar_apply_eq_one (χ : MulChar (ZMod p) ℂ) {u : ZMod p} (hu : u ≠ 0) :
    ‖χ u‖ = 1 := by
  have hd := ExponentialSum.orderOf_mulChar_pos χ
  have hpow : ‖χ u‖ ^ orderOf χ = 1 := by
    rw [← norm_pow, ← MulChar.pow_apply' χ hd.ne', pow_orderOf_eq_one,
      MulChar.one_apply (isUnit_iff_ne_zero.mpr hu), norm_one]
  by_contra hne; rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact (pow_lt_one₀ (norm_nonneg _) hlt hd.ne').ne hpow
  · exact (one_lt_pow₀ hgt hd.ne').ne' hpow

private lemma eq_C_leadingCoeff_mul_prod_normalizedFactors {f : (ZMod p)[X]} (hf : f ≠ 0) :
    f = C f.leadingCoeff * (UniqueFactorizationMonoid.normalizedFactors f).prod := by
  have hprod := UniqueFactorizationMonoid.prod_normalizedFactors_eq hf
  rw [normalize_apply, Polynomial.coe_normUnit_of_ne_zero hf, mul_comm] at hprod
  rw [hprod, ← mul_assoc, ← map_mul, mul_inv_cancel₀ (leadingCoeff_ne_zero.mpr hf), map_one,
    one_mul]

private lemma norm_residue_adicOfIrreducible {q : (ZMod p)[X]} (hq : Irreducible q)
    (g : (ZMod p)[X])
    (hg : algebraMap (ZMod p)[X] (RatFunc (ZMod p)) g ∈ (Place.adicOfIrreducible hq).integers) :
    Algebra.norm (ZMod p) (IsLocalRing.residue (Place.adicOfIrreducible hq).integers ⟨_, hg⟩) =
      Algebra.norm (ZMod p) (AdjoinRoot.mk q g) := by
  revert hg; rw [Place.adicOfIrreducible_def hq]; intro hg
  set P := Place.ofPrime (ZMod p) (RatFunc (ZMod p))
    (IsDedekindDomain.HeightOneSpectrum.ofIrreducible hq)
  rw [show IsLocalRing.residue P.integers ⟨_, hg⟩ = algebraMap (ZMod p)[X] P.ResidueField g by
      rw [Place.algebraMap_residueField]; congr 1,
    ← Place.quotientAlgEquivResidueFieldOfPrime_mk, Algebra.norm_eq_of_algEquiv,
    ← Ideal.quotientEquivAlgOfEq_mk (ZMod p)
      (IsDedekindDomain.HeightOneSpectrum.ofIrreducible_asIdeal hq).symm,
    Algebra.norm_eq_of_algEquiv]; rfl

private lemma algebraMap_mem_integers_adicOfIrreducible {q : (ZMod p)[X]} (hq : Irreducible q)
    (r : (ZMod p)[X]) :
    algebraMap (ZMod p)[X] (RatFunc (ZMod p)) r ∈ (Place.adicOfIrreducible hq).integers := by
  rw [Place.mem_integers_iff_ord_nonneg, Place.ord_adicOfIrreducible_algebraMap hq]
  exact Nat.cast_nonneg _

private lemma not_dvd_prod_pow_of_ne {r : (ZMod p)[X]} (hrm : r.Monic) (hri : Irreducible r)
    {t : Finset (ZMod p)[X]} (ht : ∀ q ∈ t, q.Monic ∧ Irreducible q ∧ q ≠ r)
    (e : (ZMod p)[X] → ℕ) : ¬ r ∣ ∏ q ∈ t, q ^ (e q) := by
  induction t using Finset.induction with
  | empty => intro h1; exact hri.not_isUnit (isUnit_of_dvd_one (by simpa using h1))
  | insert q s hq ih =>
    intro hdiv; rw [prod_insert hq] at hdiv; rcases hri.prime.dvd_or_dvd hdiv with h1 | h2
    · obtain ⟨hqm, hqi, hqne⟩ := ht q (mem_insert_self _ _)
      exact hqne (eq_of_monic_of_associated hqm hrm
        ((hri.associated_of_dvd hqi (hri.prime.dvd_of_dvd_pow h1)).symm))
    · exact ih (fun q' hq' ↦ ht q' (mem_insert_of_mem hq')) h2

private lemma isIntegrallyClosedIn_of_kummer {d : ℕ} (hd_pos : 0 < d) (hd : d ∣ p - 1)
    {u : RatFunc (ZMod p)} (hord : ∀ ℓ : ℕ, ℓ.Prime → ℓ ∣ d →
      ∃ P : Place (ZMod p) (RatFunc (ZMod p)), ¬ (ℓ : ℤ) ∣ P.ord u)
    [Fact (Irreducible (X ^ d - C u : (RatFunc (ZMod p))[X]))] :
    IsIntegrallyClosedIn (ZMod p) (AdjoinRoot (X ^ d - C u : (RatFunc (ZMod p))[X])) := by
  have _ : NeZero d := ⟨hd_pos.ne'⟩
  obtain ⟨ζ, hζ⟩ := ExponentialSum.exists_isPrimitiveRoot_of_dvd_card_sub_one
    (F := ZMod p) hd_pos (by rwa [ZMod.card])
  have hζ_rf := hζ.map_of_injective (algebraMap (ZMod p) (RatFunc (ZMod p))).injective
  let K := AdjoinRoot (X ^ d - C u : (RatFunc (ZMod p))[X])
  set y : K := AdjoinRoot.root (X ^ d - C u : (RatFunc (ZMod p))[X])
  have hF : IsFunctionField (ZMod p) (RatFunc (ZMod p)) := IsFunctionField.ratFunc (ZMod p)
  have hmon : (X ^ d - C u : (RatFunc (ZMod p))[X]).Monic := monic_X_pow_sub_C u hd_pos.ne'
  have hy_pow : y ^ d = algebraMap (RatFunc (ZMod p)) K u := by
    have h0 := AdjoinRoot.eval₂_root (X ^ d - C u : (RatFunc (ZMod p))[X])
    rw [eval₂_sub, eval₂_pow, eval₂_X, eval₂_C] at h0; exact sub_eq_zero.mp h0
  have hgen : (RatFunc (ZMod p))⟮y⟯ = ⊤ := IntermediateField.adjoin_root_eq_top _
  let _ : FiniteDimensional (RatFunc (ZMod p)) K := (AdjoinRoot.powerBasis hmon.ne_zero).finite
  have hfin : Module.finrank (RatFunc (ZMod p)) K = d := by
    rw [(AdjoinRoot.powerBasis hmon.ne_zero).finrank, AdjoinRoot.powerBasis_dim hmon.ne_zero,
      natDegree_X_pow_sub_C]
  refine isIntegrallyClosedIn_iff_forall_isAlgebraic.mpr fun c hc ↦ ?_
  let k' := (ZMod p)⟮c⟯; let E := constantCompositum (RatFunc (ZMod p)) k' K
  let _ := IntermediateField.adjoin.finiteDimensional hc.isIntegral
  have _ : Finite k' := Module.finite_of_finite (ZMod p)
  let _ : Algebra.IsSeparable (ZMod p) k' := inferInstance
  let _ : Algebra k' E := constantCompositumAlgebra (RatFunc (ZMod p)) k' K
  have _ := isScalarTower_base_constantCompositum (ZMod p) (RatFunc (ZMod p)) k' K
  have _ := isScalarTower_constantCompositum (RatFunc (ZMod p)) k' K
  have hcomp : constantCompositum (RatFunc (ZMod p)) k' E = ⊤ :=
    (constantCompositum_eq_top_iff (RatFunc (ZMod p)) k' K E).mpr rfl
  let _ := finiteDimensional_of_constantCompositum_eq_top (k := ZMod p) hcomp
  let _ : FiniteDimensional E K := FiniteDimensional.right (RatFunc (ZMod p)) E K
  have hK_gen : E⟮y⟯ = ⊤ := top_unique fun _ _ ↦
    (IntermediateField.adjoin_simple_le_iff.mpr (IntermediateField.mem_adjoin_simple_self E y) :
      (RatFunc (ZMod p))⟮y⟯ ≤ (E⟮y⟯).restrictScalars _) (hgen.symm ▸ IntermediateField.mem_top)
  obtain ⟨w, _, hw_pow⟩ := TauCeti.exists_pow_finrank_eq_algebraMap
    (hζ_rf.map_of_injective (algebraMap (RatFunc (ZMod p)) E).injective)
    (by rw [hy_pow, ← IsScalarTower.algebraMap_apply (RatFunc (ZMod p)) E K]) hK_gen
  set m := Module.finrank E K; set r := Module.finrank (RatFunc (ZMod p)) E
  have hrm : r * m = d := (Module.finrank_mul_finrank (RatFunc (ZMod p)) E K).trans hfin
  rw [show d / m = r by rw [← hrm, Nat.mul_div_cancel _ Module.finrank_pos]] at hw_pow
  have hr1 : r = 1 := by
    by_contra hrne1; obtain ⟨ℓ, hℓ, hℓr⟩ := Nat.exists_prime_and_dvd hrne1
    obtain ⟨P, hP⟩ := hord ℓ hℓ (hℓr.trans ⟨m, hrm.symm⟩)
    obtain ⟨Q_F, hQF⟩ := Place.restrict_surjective_of_finiteDimensional (k' := ZMod p)
      (F' := E) hF hF.finite_extension P
    have he1 : Q_F.ramificationIdx (RatFunc (ZMod p)) = 1 := by
      simpa only [Place.ramificationIdx_def, Place.valuation_constantsEquiv] using
        Place.ramificationIdx_eq_one_of_constantCompositum_eq_top (k := ZMod p) hcomp
          (Place.constantsEquiv (ZMod p) k' E Q_F)
    have hord_eq : Q_F.ord (algebraMap (RatFunc (ZMod p)) E u) = P.ord u := by
      have h := Place.ord_algebraMap_restrict (k := ZMod p) (k' := ZMod p)
        (F := RatFunc (ZMod p)) (F' := E) Q_F u
      change Q_F.restrict (ZMod p) (RatFunc (ZMod p)) = P at hQF
      rwa [he1, hQF, Nat.cast_one, one_mul] at h
    exact hP (dvd_trans (Int.natCast_dvd_natCast.mpr hℓr)
      ⟨Q_F.ord w, by rw [← hord_eq, ← hw_pow, Q_F.ord_pow]⟩)
  have hcE : c ∈ E := algebraMap_mem_constantCompositum (RatFunc (ZMod p)) k' K
    ⟨c, IntermediateField.mem_adjoin_simple_self (ZMod p) c⟩
  rw [IntermediateField.finrank_eq_one_iff.mp hr1, IntermediateField.mem_bot] at hcE
  obtain ⟨f, hf⟩ := hcE
  obtain ⟨a, ha⟩ := IsIntegrallyClosedIn.isIntegral_iff.mp
    (isIntegral_algebraMap_iff.mp (hf ▸ hc.isIntegral))
  exact ⟨a, by rw [IsScalarTower.algebraMap_apply (ZMod p) (RatFunc (ZMod p)) K, ha, hf]⟩

private lemma kummer_unramified_fibre_sum {L : Type*} [Field L] [Algebra (ZMod p) L]
    [Algebra (RatFunc (ZMod p)) L] [IsScalarTower (ZMod p) (RatFunc (ZMod p)) L]
    [FiniteDimensional (RatFunc (ZMod p)) L] (ψ : MulChar (ZMod p) ℂ) {w : L}
    {r u₀_poly : (ZMod p)[X]} (hri : Irreducible r) (hu₀_ne : u₀_poly ≠ 0) (hndvd : ¬ r ∣ u₀_poly)
    (hgen : (RatFunc (ZMod p))⟮w⟯ = ⊤)
    (hmin : minpoly (RatFunc (ZMod p)) w =
      X ^ orderOf ψ - C (algebraMap (ZMod p)[X] (RatFunc (ZMod p)) u₀_poly)) {k : ℕ} (hk : 0 < k) :
    (∀ R : Place (ZMod p) L, R.restrict (ZMod p) (RatFunc (ZMod p)) = Place.adicOfIrreducible hri →
      Place.ramificationIdx (RatFunc (ZMod p)) R = 1) ∧
    (∑ R ∈ (Place.finite_setOf_restrict_eq (ZMod p) (RatFunc (ZMod p)) (k' := ZMod p) (F' := L)
        (Place.adicOfIrreducible hri)).toFinset,
      if Place.relativeDegree (ZMod p) (RatFunc (ZMod p)) R ∣ k then
        (Place.relativeDegree (ZMod p) (RatFunc (ZMod p)) R : ℂ) else 0) =
      1 + ∑ j ∈ Ico 1 (orderOf ψ),
        ((ψ ^ j) (Algebra.norm (ZMod p) (AdjoinRoot.mk r u₀_poly))) ^ k := by
  classical
  set g := orderOf ψ; set F := RatFunc (ZMod p)
  set u₀ : F := algebraMap (ZMod p)[X] F u₀_poly; set P := Place.adicOfIrreducible hri
  have hg_pos := ExponentialSum.orderOf_mulChar_pos ψ
  have hg_dvd := ExponentialSum.orderOf_mulChar_dvd_card_sub_one ψ
  have hF : IsFunctionField (ZMod p) F := IsFunctionField.ratFunc (ZMod p)
  have hu_mem : u₀ ∈ P.integers := algebraMap_mem_integers_adicOfIrreducible hri u₀_poly
  have hPord0 : P.ord u₀ = 0 := by
    rw [Place.ord_adicOfIrreducible_algebraMap hri, multiplicity_eq_zero_of_not_dvd hndvd]; rfl
  set c₀ : P.ResidueField := IsLocalRing.residue P.integers ⟨u₀, hu_mem⟩
  have hc₀_ne : c₀ ≠ 0 := fun h0 ↦ by
    have hpos := (P.mem_maximalIdeal_iff_ord_pos (RatFunc.algebraMap_ne_zero hu₀_ne)).mp
      ((IsLocalRing.residue_eq_zero_iff _).mp h0)
    change 0 < P.ord u₀ at hpos; omega
  have _ := P.finiteDimensional_residueField hF
  have _ : Finite P.ResidueField := Module.finite_of_finite (ZMod p)
  have hgL : (g : P.ResidueField) ≠ 0 := by
    rw [← map_natCast (algebraMap (ZMod p) P.ResidueField)]
    exact (_root_.map_ne_zero _).mpr (ExponentialSum.natCast_ne_zero_of_dvd_card_sub_one hg_dvd)
  have hsep := separable_X_pow_sub_C c₀ hgL hc₀_ne
  have hmon : (X ^ g - C c₀ : P.ResidueField[X]).Monic := monic_X_pow_sub_C c₀ hg_pos.ne'
  set Sfac :=
    (UniqueFactorizationMonoid.normalizedFactors (X ^ g - C c₀ : P.ResidueField[X])).toFinset
  set φ : P.integers[X] := X ^ g - C ⟨u₀, hu_mem⟩
  have hφ_min : φ.map (algebraMap P.integers F) = minpoly F w := by
    rw [hmin]; simp only [φ, Polynomial.map_sub, Polynomial.map_pow, map_X, map_C]; rfl
  have hprod : ∏ γ : Sfac, (γ : P.ResidueField[X]) = φ.map (IsLocalRing.residue P.integers) := by
    rw [show φ.map (IsLocalRing.residue P.integers) = X ^ g - C c₀ by simp [φ, c₀],
      show (∏ γ : Sfac, (γ : P.ResidueField[X])) = ∏ γ ∈ Sfac, γ from
        prod_coe_sort Sfac (fun γ ↦ γ),
      prod_eq_multiset_prod, Multiset.toFinset_val, Multiset.dedup_eq_self.mpr
        ((UniqueFactorizationMonoid.squarefree_iff_nodup_normalizedFactors hmon.ne_zero).mp
          hsep.squarefree),
      Multiset.map_id', UniqueFactorizationMonoid.prod_normalizedFactors_eq hmon.ne_zero,
      hmon.normalize_eq_self]
  have hfm : ∀ i : Sfac, (i.1 : P.ResidueField[X]).Monic := fun i ↦
    ((Polynomial.mem_normalizedFactors_iff hmon.ne_zero).mp (Multiset.mem_toFinset.mp i.2)).2.1
  have hfi : ∀ i : Sfac, Irreducible (i.1 : P.ResidueField[X]) := fun i ↦
    ((Polynomial.mem_normalizedFactors_iff hmon.ne_zero).mp (Multiset.mem_toFinset.mp i.2)).1
  refine ⟨fun R hR ↦ Place.ramificationIdx_eq_one_of_prod_eq_map_residue (k := ZMod p)
      (k' := ZMod p) hF P hgen hφ_min (ι := Sfac) (γ := Subtype.val) hfm hfi Subtype.val_injective
      hprod hR, ?_⟩
  obtain ⟨e, he⟩ := Place.exists_equiv_restrict_eq_of_prod_eq_map_residue (k := ZMod p)
    (k' := ZMod p) hF P hgen hφ_min (ι := Sfac) (γ := Subtype.val) hfm hfi Subtype.val_injective
    hprod
  have hsum : (∑ R ∈ (Place.finite_setOf_restrict_eq (ZMod p) F (k' := ZMod p) (F' := L)
        P).toFinset, if Place.relativeDegree (ZMod p) F R ∣ k then
          (Place.relativeDegree (ZMod p) F R : ℂ) else 0) =
      ∑ γ ∈ Sfac, if γ.natDegree ∣ k then (γ.natDegree : ℂ) else 0 :=
    (Finset.sum_bij (fun γ hγ ↦ (e ⟨γ, hγ⟩).1)
      (fun γ hγ ↦ (Set.Finite.mem_toFinset _).mpr (e ⟨γ, hγ⟩).2)
      (fun _ _ _ _ heq ↦ congrArg Subtype.val (e.injective (Subtype.ext heq)))
      (fun R hR ↦ ⟨(e.symm ⟨R, (Set.Finite.mem_toFinset _).mp hR⟩).1,
        (e.symm ⟨R, (Set.Finite.mem_toFinset _).mp hR⟩).2, by simp⟩)
      fun γ hγ ↦ by rw [he ⟨γ, hγ⟩]).symm
  rw [hsum, ExponentialSum.sum_natDegree_factors_X_pow_sub_C (F := ZMod p) ψ hc₀_ne hk,
    norm_residue_adicOfIrreducible hri u₀_poly hu_mem]

private lemma kummer_poly_fibre_sum_mem {χ : MulChar (ZMod p) ℂ} {S : Finset (ZMod p)[X]}
    (hS : ∀ q ∈ S, q.Monic ∧ Irreducible q) {e : (ZMod p)[X] → ℕ}
    (he : ∀ q ∈ S, 1 ≤ e q ∧ e q < orderOf χ) {K : Type*} [Field K] [Algebra (ZMod p) K]
    [Algebra (RatFunc (ZMod p)) K] [IsScalarTower (ZMod p) (RatFunc (ZMod p)) K]
    [FiniteDimensional (RatFunc (ZMod p)) K] {y : K} (hgen : (RatFunc (ZMod p))⟮y⟯ = ⊤)
    (hfin : Module.finrank (RatFunc (ZMod p)) K = orderOf χ)
    (hy_pow : y ^ orderOf χ = algebraMap (RatFunc (ZMod p)) K
      (algebraMap (ZMod p)[X] (RatFunc (ZMod p)) (∏ q ∈ S, q ^ (e q))))
    {r : (ZMod p)[X]} (hrm : r.Monic) (hri : Irreducible r) (hrS : r ∈ S) {k : ℕ} (hk_pos : 0 < k) :
    let d := orderOf χ; let F := RatFunc (ZMod p); let P := Place.adicOfIrreducible hri
    (∑ Q ∈ (Place.finite_setOf_restrict_eq (ZMod p) F (k' := ZMod p) (F' := K) P).toFinset,
      if Place.relativeDegree (ZMod p) F Q ∣ k then
        (Place.relativeDegree (ZMod p) F Q : ℂ) else 0) =
      1 + ∑ j ∈ Ico 1 d, (polyWeight (χ ^ j) (S.filter fun q ↦ ¬ d ∣ j * e q) e r) ^ k := by
  classical
  intro d F P
  have hd_pos := ExponentialSum.orderOf_mulChar_pos χ
  have hF : IsFunctionField (ZMod p) F := IsFunctionField.ratFunc (ZMod p)
  have hK : IsFunctionField (ZMod p) K := hF.finite_extension
  set h : (ZMod p)[X] := ∏ q ∈ S, q ^ (e q); set u : F := algebraMap (ZMod p)[X] F h
  set g := Nat.gcd d (e r); set a := d / g; set b := e r / g
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left _ hd_pos
  have hga : g * a = d := Nat.mul_div_cancel' (Nat.gcd_dvd_left d (e r))
  have hgb : g * b = e r := Nat.mul_div_cancel' (Nat.gcd_dvd_right d (e r))
  have ha_pos : 0 < a := Nat.div_pos (Nat.le_of_dvd hd_pos (Nat.gcd_dvd_left _ _)) hg_pos
  have hcop_ab : Nat.Coprime a b := Nat.coprime_div_gcd_div_gcd hg_pos (m := d) (n := e r)
  set hr_poly : (ZMod p)[X] := ∏ q ∈ S.erase r, q ^ (e q)
  set u_r : F := algebraMap (ZMod p)[X] F hr_poly; set rF : F := algebraMap (ZMod p)[X] F r
  have hrF_ne : rF ≠ 0 := RatFunc.algebraMap_ne_zero hri.ne_zero
  have hrK_ne : algebraMap F K rF ≠ 0 := (_root_.map_ne_zero _).mpr hrF_ne
  have hhr_mon : hr_poly.Monic :=
    monic_prod_of_monic _ _ fun q hq ↦ (hS q (mem_erase.mp hq).2).1.pow _
  have hu_eq : u = u_r * rF ^ (e r) := by
    simp only [u, u_r, rF, h, hr_poly, ← map_pow, ← map_mul]
    exact congrArg _ (prod_erase_mul S (fun q ↦ q ^ (e q)) hrS).symm
  set z : K := y ^ a * (algebraMap F K rF) ^ (-(b : ℤ))
  have hz_pow : z ^ g = algebraMap F K u_r := by
    calc z ^ g = y ^ d * (algebraMap F K rF) ^ (-(e r : ℤ)) := by
          rw [mul_pow, ← pow_mul, mul_comm a g, hga,
            ← zpow_natCast ((algebraMap F K rF) ^ (-(b : ℤ))), ← zpow_mul]
          congr 2; push_cast [← hgb]; ring
      _ = algebraMap F K u_r * (algebraMap F K rF ^ (e r) *
            (algebraMap F K rF) ^ (-(e r : ℤ))) := by rw [hy_pow, hu_eq, map_mul, map_pow]; ring
      _ = algebraMap F K u_r := by
          rw [← zpow_natCast, ← zpow_add₀ hrK_ne, add_neg_cancel, zpow_zero, mul_one]
  let K₀ : IntermediateField F K := F⟮z⟯
  let _ : Algebra (ZMod p) K₀ :=
    { algebraMap := (algebraMap F K₀).comp (algebraMap (ZMod p) F)
      commutes' := fun _ _ ↦ mul_comm _ _
      smul_def' := fun c w ↦ Subtype.ext <| by
        change c • (w : K) = algebraMap F K (algebraMap (ZMod p) F c) * (w : K)
        rw [← IsScalarTower.algebraMap_apply (ZMod p) F K, Algebra.smul_def] }
  have _ : IsScalarTower (ZMod p) F K₀ := ⟨fun a x w ↦ Subtype.ext <| smul_assoc a x (w : K)⟩
  have _ : IsScalarTower (ZMod p) K₀ K := ⟨fun a w t ↦ smul_mul_assoc a (w : K) t⟩
  set z₀ : K₀ := ⟨z, IntermediateField.mem_adjoin_simple_self F z⟩
  have hz₀_pow : z₀ ^ g = algebraMap F K₀ u_r := Subtype.ext hz_pow
  have hK₀_gen : F⟮z₀⟯ = ⊤ := top_unique fun ⟨w, hw⟩ _ ↦ by
    obtain ⟨x, hx, hxw⟩ := (IntermediateField.adjoin_simple_le_iff.mpr
      ⟨z₀, IntermediateField.mem_adjoin_simple_self F z₀, rfl⟩ :
        K₀ ≤ (IntermediateField.adjoin F {z₀}).map K₀.val) hw
    rwa [show (⟨w, hw⟩ : K₀) = x from Subtype.ext hxw.symm]
  have hK_gen₀ : K₀⟮y⟯ = ⊤ := top_unique fun _ _ ↦
    (IntermediateField.adjoin_simple_le_iff.mpr (IntermediateField.mem_adjoin_simple_self K₀ y) :
      F⟮y⟯ ≤ (K₀⟮y⟯).restrictScalars F) (hgen.symm ▸ IntermediateField.mem_top)
  have hy_pow₀ : y ^ a = algebraMap K₀ K (z₀ * algebraMap F K₀ (rF ^ b)) := by
    change y ^ a = z * algebraMap F K (rF ^ b); simp only [z, map_pow, mul_assoc]
    rw [← zpow_natCast (algebraMap F K rF) b, ← zpow_add₀ hrK_ne, neg_add_cancel, zpow_zero,
      mul_one]
  let _ : FiniteDimensional F K₀ := FiniteDimensional.left F K₀ K
  let _ : FiniteDimensional K₀ K := FiniteDimensional.right F K₀ K
  have hz₀_int : IsIntegral F z₀ :=
    ⟨X ^ g - C u_r, monic_X_pow_sub_C u_r hg_pos.ne', by simp [hz₀_pow]⟩
  have hy_int₀ : IsIntegral K₀ y :=
    ⟨X ^ a - C (z₀ * algebraMap F K₀ (rF ^ b)), monic_X_pow_sub_C _ ha_pos.ne', by simp [hy_pow₀]⟩
  have hdvd₀ : minpoly F z₀ ∣ X ^ g - C u_r :=
    minpoly.dvd F z₀ (by rw [map_sub, aeval_X_pow, aeval_C, hz₀_pow, sub_self])
  have hfin_le₀ : Module.finrank F K₀ ≤ g := by
    rw [← IntermediateField.finrank_top', ← hK₀_gen, IntermediateField.adjoin.finrank hz₀_int]
    exact (natDegree_le_of_dvd hdvd₀ (monic_X_pow_sub_C u_r hg_pos.ne').ne_zero).trans_eq
      (natDegree_X_pow_sub_C u_r)
  have hfin_le₁ : Module.finrank K₀ K ≤ a := by
    rw [← IntermediateField.finrank_top', ← hK_gen₀, IntermediateField.adjoin.finrank hy_int₀]
    exact (natDegree_le_of_dvd (minpoly.dvd K₀ y (p := X ^ a - C (z₀ * algebraMap F K₀ (rF ^ b)))
      (by rw [map_sub, aeval_X_pow, aeval_C, hy_pow₀, sub_self]))
      (monic_X_pow_sub_C _ ha_pos.ne').ne_zero).trans_eq (natDegree_X_pow_sub_C _)
  have hmul_fin : Module.finrank F K₀ * Module.finrank K₀ K = g * a :=
    (Module.finrank_mul_finrank F K₀ K).trans (hfin.trans hga.symm)
  have hfin₀ : Module.finrank F K₀ = g := by nlinarith
  have hfin₁ : Module.finrank K₀ K = a := by nlinarith
  have hord_a : orderOf (χ ^ a) = g := by
    rw [orderOf_pow' χ ha_pos.ne', Nat.gcd_eq_right ⟨g, by rw [mul_comm, hga]⟩,
      show d / a = g by rw [← hga, Nat.mul_div_cancel _ ha_pos]]
  have hmin₀ : minpoly F z₀ = X ^ orderOf (χ ^ a) - C u_r := by
    rw [hord_a]
    exact (eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic hz₀_int)
      (monic_X_pow_sub_C u_r hg_pos.ne') hdvd₀ (by
        rw [natDegree_X_pow_sub_C, ← IntermediateField.adjoin.finrank hz₀_int, hK₀_gen,
          IntermediateField.finrank_top', hfin₀])).symm
  have hndvd_hr : ¬ r ∣ hr_poly := not_dvd_prod_pow_of_ne hrm hri
    (fun q hq ↦ ⟨(hS q (mem_erase.mp hq).2).1, (hS q (mem_erase.mp hq).2).2, (mem_erase.mp hq).1⟩) e
  obtain ⟨hram₀, hsum₀⟩ := kummer_unramified_fibre_sum (L := K₀) (χ ^ a) hri hhr_mon.ne_zero
    hndvd_hr hK₀_gen hmin₀ hk_pos
  have hK₀ : IsFunctionField (ZMod p) K₀ := hF.finite_extension
  have htr_over : ∀ (Q : Place (ZMod p) K), Q.restrict (ZMod p) F = P →
      Place.IsTotallyRamified K₀ Q := fun Q hQP ↦ by
    set R := Q.restrict (ZMod p) K₀
    have hRP : R.restrict (ZMod p) F = P := by rw [Place.restrict_restrict]; exact hQP
    have hP0 : P.ord u_r = 0 := by
      rw [Place.ord_adicOfIrreducible_algebraMap hri, multiplicity_eq_zero_of_not_dvd hndvd_hr]; rfl
    have hRz : R.ord z₀ = 0 := (mul_eq_zero.mp <| by
      rw [← R.ord_pow, hz₀_pow, Place.ord_algebraMap_restrict (ZMod p) F R u_r, hRP, hP0,
        mul_zero]).resolve_left (by exact_mod_cast hg_pos.ne')
    have hRr : R.ord (algebraMap F K₀ rF) = 1 := by
      rw [Place.ord_algebraMap_restrict (ZMod p) F R rF, hram₀ R hRP, hRP,
        Place.ord_adicOfIrreducible_algebraMap_irreducible hri hri,
        ite_eq_left (Associated.refl _)]; simp
    have hz₀_ne : z₀ ≠ 0 := fun h0 ↦ RatFunc.algebraMap_ne_zero hhr_mon.ne_zero <|
      (algebraMap F K₀).injective (by rw [map_zero, ← hz₀_pow, h0, zero_pow hg_pos.ne'])
    have hRelt : R.ord (z₀ * algebraMap F K₀ (rF ^ b)) = b := by
      rw [R.ord_mul hz₀_ne ((_root_.map_ne_zero _).mpr (pow_ne_zero b hrF_ne)), hRz, zero_add,
        map_pow, R.ord_pow, hRr, mul_one]
    exact Place.isTotallyRamified_of_pow_eq_of_gcd_ord_eq_one (ZMod p) K₀ hfin₁ hy_pow₀
      ha_pos.ne' (by change Int.gcd a (R.ord _) = 1; rw [hRelt]; exact hcop_ab.gcd_eq_one)
  let lift := fun R : Place (ZMod p) K₀ ↦
    (Place.restrict_surjective_of_finiteDimensional (k' := ZMod p) (F' := K) hK₀ hK R).choose
  have hlift : ∀ R : Place (ZMod p) K₀, (lift R).restrict (ZMod p) K₀ = R := fun R ↦
    (Place.restrict_surjective_of_finiteDimensional (k' := ZMod p) (F' := K) hK₀ hK R).choose_spec
  have hfib_eq : (∑ Q ∈ (Place.finite_setOf_restrict_eq (ZMod p) F (k' := ZMod p) (F' := K)
        P).toFinset, if Place.relativeDegree (ZMod p) F Q ∣ k then
          (Place.relativeDegree (ZMod p) F Q : ℂ) else 0) =
      ∑ R ∈ (Place.finite_setOf_restrict_eq (ZMod p) F (k' := ZMod p) (F' := K₀) P).toFinset,
        if Place.relativeDegree (ZMod p) F R ∣ k then (Place.relativeDegree (ZMod p) F R : ℂ) else 0
      :=
    Finset.sum_bij' (fun Q _ ↦ Q.restrict (ZMod p) K₀) (fun R _ ↦ lift R)
      (fun Q hQ ↦ (Set.Finite.mem_toFinset _).mpr <| by
        change (Q.restrict (ZMod p) K₀).restrict (ZMod p) F = P
        rw [Place.restrict_restrict]; exact (Set.Finite.mem_toFinset _).mp hQ)
      (fun R hR ↦ (Set.Finite.mem_toFinset _).mpr <| by
        change (lift R).restrict (ZMod p) F = P
        rw [← Place.restrict_restrict (k₀ := ZMod p) (k₁ := ZMod p) (k₂ := ZMod p)
          (F₀ := F) (F₁ := K₀) (F₂ := K) (lift R), hlift R]
        exact (Set.Finite.mem_toFinset _).mp hR)
      (fun Q hQ ↦ Place.eq_of_isTotallyRamified (ZMod p) K₀
        (htr_over Q ((Set.Finite.mem_toFinset _).mp hQ)) (hlift (Q.restrict (ZMod p) K₀)))
      (fun R _ ↦ hlift R)
      (fun Q hQ ↦ by
        have hf1 := Place.relativeDegree_eq_one_of_isTotallyRamified (ZMod p) K₀
          (htr_over Q ((Set.Finite.mem_toFinset _).mp hQ))
        have ht := Place.relativeDegree_restrict_mul (k₀ := ZMod p) (k₁ := ZMod p) (k₂ := ZMod p)
          (F₀ := F) (F₁ := K₀) (F₂ := K) Q
        rw [hf1, one_mul] at ht; rw [ht])
  rw [hfib_eq, hsum₀, hord_a, sum_Ico_ramified_polyWeight hS he hrm hri hrS hk_pos]

private lemma monicLSeries_const_one_mul :
    ExponentialSum.monicLSeries (fun _ : (ZMod p)[X] ↦ (1 : ℂ)) *
      (1 - PowerSeries.C (p : ℂ) * PowerSeries.X) = 1 := by
  have h1 : ExponentialSum.monicLSeries (fun _ : (ZMod p)[X] ↦ (1 : ℂ)) =
      twistedEulerFactor 1 (p : ℂ) := by
    ext n
    rw [ExponentialSum.coeff_monicLSeries, coeff_twistedEulerFactor]
    simp [ZMod.card]
  rw [h1]
  simpa only [pow_one] using twistedEulerFactor_mul_one_sub Nat.one_pos (p : ℂ)

private lemma norm_sum_mulChar_reduced_le {χ : MulChar (ZMod p) ℂ} (hχ : χ ≠ 1)
    {S : Finset (ZMod p)[X]} (hS : ∀ q ∈ S, q.Monic ∧ Irreducible q)
    {e : (ZMod p)[X] → ℕ} (he : ∀ q ∈ S, 1 ≤ e q ∧ e q < orderOf χ)
    (hcop : ∀ ℓ : ℕ, ℓ.Prime → ℓ ∣ orderOf χ → ∃ q ∈ S, ¬ ℓ ∣ e q) :
    ‖∑ x : ZMod p, χ ((∏ q ∈ S, q ^ (e q)).eval x)‖ ≤
      ((∑ q ∈ S, q.natDegree : ℝ) - 1) * Real.sqrt p := by
  classical
  set d := orderOf χ; set F := RatFunc (ZMod p)
  have hd_pos := ExponentialSum.orderOf_mulChar_pos χ
  have hd_two : 2 ≤ d := by have : d ≠ 1 := fun h1 ↦ hχ (orderOf_eq_one_iff.mp h1); omega
  have hd_dvd : d ∣ p - 1 := by
    simpa [ZMod.card] using ExponentialSum.orderOf_mulChar_dvd_card_sub_one χ
  set h : (ZMod p)[X] := ∏ q ∈ S, q ^ (e q); set u : F := algebraMap (ZMod p)[X] F h
  have hhm : h.Monic := monic_prod_of_monic S (fun r ↦ r ^ (e r)) fun r hr ↦ (hS r hr).1.pow _
  have hord : ∀ ℓ : ℕ, ℓ.Prime → ℓ ∣ d → ∃ P : Place (ZMod p) F, ¬ (ℓ : ℤ) ∣ P.ord u := by
    intro ℓ hℓ hℓd; obtain ⟨q, hqS, hℓe⟩ := hcop ℓ hℓ hℓd
    refine ⟨Place.adicOfIrreducible (hS q hqS).2, ?_⟩
    rw [Place.ord_adicOfIrreducible_algebraMap (hS q hqS).2]
    have hsplit : h = q ^ (e q) * ∏ r ∈ S.erase q, r ^ (e r) := by
      rw [mul_comm, prod_erase_mul S (fun r ↦ r ^ (e r)) hqS]
    have hnd : ¬ q ∣ ∏ r ∈ S.erase q, r ^ (e r) := not_dvd_prod_pow_of_ne (hS q hqS).1 (hS q hqS).2
      (fun r hr ↦
        ⟨(hS r (mem_erase.mp hr).2).1, (hS r (mem_erase.mp hr).2).2, (mem_erase.mp hr).1⟩) e
    have hmult : multiplicity q h = e q := le_antisymm (by
      by_contra hgt
      have hdvd := dvd_trans (pow_dvd_pow q (by omega : e q + 1 ≤ _)) (pow_multiplicity_dvd q h)
      rw [hsplit, pow_succ, mul_dvd_mul_iff_left (pow_ne_zero _ (hS q hqS).2.ne_zero)] at hdvd
      exact hnd hdvd)
      (by
        have hfm := FiniteMultiplicity.of_not_isUnit (hS q hqS).2.not_isUnit hhm.ne_zero
        exact hfm.le_multiplicity_of_pow_dvd ⟨_, hsplit⟩)
    rw [hmult]; exact_mod_cast hℓe
  have hirr : Irreducible (X ^ d - C u : F[X]) := by
    have _ : NeZero d := ⟨hd_pos.ne'⟩
    obtain ⟨ζ, hζ⟩ := ExponentialSum.exists_isPrimitiveRoot_of_dvd_card_sub_one
      (F := ZMod p) hd_pos (by rwa [ZMod.card])
    refine TauCeti.X_pow_sub_C_irreducible_of_isPrimitiveRoot
      (hζ.map_of_injective (algebraMap (ZMod p) F).injective) fun ℓ hℓ hℓd c hc ↦ ?_
    obtain ⟨P, hP⟩ := hord ℓ hℓ hℓd; exact hP ⟨P.ord c, by rw [← hc, P.ord_pow]⟩
  have _ : Fact (Irreducible (X ^ d - C u : F[X])) := ⟨hirr⟩
  let K := AdjoinRoot (X ^ d - C u : F[X]); set y : K := AdjoinRoot.root (X ^ d - C u : F[X])
  have hex : IsIntegrallyClosedIn (ZMod p) K := isIntegrallyClosedIn_of_kummer hd_pos hd_dvd hord
  have hmon_d : (X ^ d - C u : F[X]).Monic := monic_X_pow_sub_C u hd_pos.ne'
  let _ : FiniteDimensional F K := (AdjoinRoot.powerBasis hmon_d.ne_zero).finite
  have hgen : F⟮y⟯ = ⊤ := IntermediateField.adjoin_root_eq_top _
  have hfin : Module.finrank F K = d := by
    rw [(AdjoinRoot.powerBasis hmon_d.ne_zero).finrank, AdjoinRoot.powerBasis_dim hmon_d.ne_zero,
      natDegree_X_pow_sub_C]
  have hy_pow : y ^ d = algebraMap F K u := by
    have h0 := AdjoinRoot.eval₂_root (X ^ d - C u : F[X])
    rw [eval₂_sub, eval₂_pow, eval₂_X, eval₂_C] at h0; exact sub_eq_zero.mp h0
  have hmin : minpoly F y = X ^ d - C u :=
    (minpoly.eq_of_irreducible_of_monic hirr (by rw [aeval_def]; exact AdjoinRoot.eval₂_root _)
      hmon_d).symm
  have hF : IsFunctionField (ZMod p) F := IsFunctionField.ratFunc (ZMod p)
  have hK : IsFunctionField (ZMod p) K := hF.finite_extension
  set Sinf := (Place.finite_setOf_restrict_eq (ZMod p) F (k' := ZMod p) (F' := K)
    (Place.infty (ZMod p))).toFinset
  have hS_pos : ∀ Q ∈ Sinf, 0 < Q.degree := fun Q _ ↦ Q.one_le_degree_of_isFunctionField hK
  let Sj : ℕ → Finset (ZMod p)[X] := fun j ↦ S.filter fun q ↦ ¬ d ∣ j * e q
  have hSj_ex : ∀ j ∈ Ico 1 d, ∃ q₀ ∈ Sj j, (χ ^ j) ^ (e q₀) ≠ 1 := fun j hj ↦ by
    obtain ⟨hj1, hjd⟩ := mem_Ico.mp hj
    have hne : ∃ q ∈ S, ¬ d ∣ j * e q := by
      by_contra hall; push Not at hall
      have hdiv : d / Nat.gcd d j ≠ 1 := fun h1 ↦ by
        have hg_eq : Nat.gcd d j = d := by
          have := Nat.mul_div_cancel' (Nat.gcd_dvd_left d j); rwa [h1, mul_one] at this
        exact absurd (Nat.le_of_dvd (by omega) (hg_eq ▸ Nat.gcd_dvd_right d j)) (by omega)
      obtain ⟨ℓ, hℓ, hℓdiv⟩ := Nat.exists_prime_and_dvd hdiv
      obtain ⟨q, hqS, hℓe⟩ := hcop ℓ hℓ (hℓdiv.trans (Nat.div_dvd_of_dvd (Nat.gcd_dvd_left d j)))
      have hgd_pos := Nat.gcd_pos_of_pos_left j hd_pos
      have h1 : d / Nat.gcd d j ∣ (j / Nat.gcd d j) * e q :=
        (Nat.mul_dvd_mul_iff_left hgd_pos).mp <| by
          rw [Nat.mul_div_cancel' (Nat.gcd_dvd_left d j), ← mul_assoc,
            Nat.mul_div_cancel' (Nat.gcd_dvd_right d j)]; exact hall q hqS
      exact hℓe (hℓdiv.trans ((Nat.coprime_div_gcd_div_gcd hgd_pos).dvd_of_dvd_mul_left h1))
    obtain ⟨q₀, hq₀S, hnd⟩ := hne
    exact ⟨q₀, mem_filter.mpr ⟨hq₀S, hnd⟩, fun h1 ↦ hnd <| by
      rw [← pow_mul] at h1; exact orderOf_dvd_of_pow_eq_one h1⟩
  have hS1_eq : Sj 1 = S := by
    ext q; simp only [Sj, mem_filter, one_mul, and_iff_left_iff_imp]
    intro hq hdvd; have ⟨h1, h2⟩ := he q hq; have := Nat.le_of_dvd (by omega) hdvd; omega
  have hM_pos : 0 < ∑ q ∈ S, q.natDegree := by
    obtain ⟨q₀, hq₀, _⟩ := hSj_ex 1 (mem_Ico.mpr ⟨le_rfl, hd_two⟩); rw [hS1_eq] at hq₀
    exact lt_of_lt_of_le (natDegree_pos_iff_degree_pos.mpr
      (degree_pos_of_irreducible (hS q₀ hq₀).2)) (single_le_sum (fun _ _ ↦ Nat.zero_le _) hq₀)
  have hfin_sum : ∀ {n : ℕ}, 0 < n →
      (∑ Q ∈ (Place.finite_setOf_degree_le hK n).toFinset.filter (· ∉ Sinf),
        if Q.degree ∣ n then (Q.degree : ℂ) else 0) =
        ExponentialSum.monicTraceSum (fun _ : (ZMod p)[X] ↦ (1 : ℂ)) n +
          ∑ j ∈ Ico 1 d, ExponentialSum.monicTraceSum (polyWeight (χ ^ j) (Sj j) e) n :=
    fun {n} hn ↦ by
    set T_K := (Place.finite_setOf_degree_le hK n).toFinset.filter (· ∉ Sinf)
    let toPoly : Place (ZMod p) K → (ZMod p)[X] := fun Q ↦
      match (Place.ratFuncEquivMonicIrreducible (ZMod p)).symm (Q.restrict (ZMod p) F) with
      | none => 0 | some q => q.1
    have htoPoly : ∀ Q : Place (ZMod p) K, Q ∉ Sinf → ∃ (r : (ZMod p)[X]) (_ : r.Monic)
        (hri : Irreducible r), toPoly Q = r ∧ Q.restrict (ZMod p) F = Place.adicOfIrreducible hri :=
      fun Q hQ ↦ by
        rcases hopt : (Place.ratFuncEquivMonicIrreducible (ZMod p)).symm (Q.restrict (ZMod p) F)
          with _ | ⟨r, hrm, hri⟩
        · have := congrArg (Place.ratFuncEquivMonicIrreducible (ZMod p)) hopt
          rw [Equiv.apply_symm_apply, Place.ratFuncEquivMonicIrreducible_none] at this
          exact absurd ((Set.Finite.mem_toFinset _).mpr this) hQ
        · have := congrArg (Place.ratFuncEquivMonicIrreducible (ZMod p)) hopt
          rw [Equiv.apply_symm_apply, Place.ratFuncEquivMonicIrreducible_some] at this
          exact ⟨r, hrm, hri, by simp [toPoly, hopt], this⟩
    rw [← sum_fiberwise_of_maps_to (t := ExponentialSum.monicIrredsLe (ZMod p) n) (g := toPoly)
      (fun Q hQ ↦ by
        obtain ⟨hQdeg, hQnot⟩ := mem_filter.mp hQ
        obtain ⟨r, hrm, hri, hto, hQr⟩ := htoPoly Q hQnot
        rw [hto, ExponentialSum.mem_monicIrredsLe]
        have hle : r.natDegree ≤ Q.degree := by
          rw [← Place.degree_adicOfIrreducible hri, ← hQr,
            Place.degree_eq_degree_restrict_mul_relativeDegree (ZMod p) F Q]
          exact Nat.le_mul_of_pos_right _ (Place.one_le_relativeDegree (ZMod p) F Q)
        exact ⟨hrm, hri, hle.trans ((Set.Finite.mem_toFinset _).mp hQdeg)⟩)]
    have hmatch : ∀ r ∈ ExponentialSum.monicIrredsLe (ZMod p) n,
        (∑ Q ∈ T_K.filter (fun Q ↦ toPoly Q = r), if Q.degree ∣ n then (Q.degree : ℂ) else 0) =
        (if r.natDegree ∣ n then
          (r.natDegree : ℂ) * ((fun _ : (ZMod p)[X] ↦ (1 : ℂ)) r) ^ (n / r.natDegree) else 0) +
          ∑ j ∈ Ico 1 d, if r.natDegree ∣ n then
            (r.natDegree : ℂ) * (polyWeight (χ ^ j) (Sj j) e r) ^ (n / r.natDegree) else 0 := by
      intro r hr; obtain ⟨hrm, hri, _⟩ := ExponentialSum.mem_monicIrredsLe.mp hr
      simp only [one_pow, mul_one]
      have hfib_eq : (∑ Q ∈ T_K.filter (fun Q ↦ toPoly Q = r), if Q.degree ∣ n then (Q.degree : ℂ)
          else 0) = ∑ Q ∈ (Place.finite_setOf_restrict_eq (ZMod p) F (k' := ZMod p) (F' := K)
            (Place.adicOfIrreducible hri)).toFinset, if Q.degree ∣ n then (Q.degree : ℂ) else 0 :=
        sum_subset (fun Q hQ ↦ by
          obtain ⟨hQT, hto⟩ := mem_filter.mp hQ
          obtain ⟨r', _, _, hto', hres'⟩ := htoPoly Q (mem_filter.mp hQT).2
          have : r' = r := hto'.symm.trans hto; subst this
          exact (Set.Finite.mem_toFinset _).mpr hres')
          (fun Q hQ hnot ↦ by
            by_cases hdvd : Q.degree ∣ n
            · exfalso; apply hnot
              have hQr : Q.restrict (ZMod p) F = Place.adicOfIrreducible hri :=
                (Set.Finite.mem_toFinset _).mp hQ
              refine mem_filter.mpr ⟨mem_filter.mpr ⟨(Set.Finite.mem_toFinset _).mpr
                (Nat.le_of_dvd hn hdvd), fun hm ↦ Place.adicOfIrreducible_ne_infty hri
                  (hQr.symm.trans ((Set.Finite.mem_toFinset _).mp hm))⟩, ?_⟩
              simp only [toPoly, hQr,
                Place.ratFuncEquivMonicIrreducible_symm_adicOfIrreducible (ZMod p) ⟨r, hrm, hri⟩]
            · simp [hdvd])
      rw [hfib_eq]; set P := Place.adicOfIrreducible hri
      have hP_deg := Place.degree_adicOfIrreducible hri
      have hr_pos : 0 < r.natDegree :=
        natDegree_pos_iff_degree_pos.mpr (degree_pos_of_irreducible hri)
      by_cases hrn : r.natDegree ∣ n
      · simp only [hrn, ↓reduceIte]; set k := n / r.natDegree
        have hk_pos : 0 < k := Nat.div_pos (Nat.le_of_dvd hn hrn) hr_pos
        have hk_mul : r.natDegree * k = n := Nat.mul_div_cancel' hrn
        have hterm : ∀ Q ∈ (Place.finite_setOf_restrict_eq (ZMod p) F (k' := ZMod p) (F' := K)
            P).toFinset, (if Q.degree ∣ n then (Q.degree : ℂ) else 0) = (r.natDegree : ℂ) *
            (if Place.relativeDegree (ZMod p) F Q ∣ k then
              (Place.relativeDegree (ZMod p) F Q : ℂ) else 0) := fun Q hQ ↦ by
          have hQdeg : Q.degree = r.natDegree * Place.relativeDegree (ZMod p) F Q := by
            rw [Place.degree_eq_degree_restrict_mul_relativeDegree (ZMod p) F Q,
              (Set.Finite.mem_toFinset _).mp hQ, hP_deg]
          have hdvd_iff : Q.degree ∣ n ↔ Place.relativeDegree (ZMod p) F Q ∣ k := by
            rw [hQdeg, ← hk_mul, mul_dvd_mul_iff_left hr_pos.ne']
          by_cases hdiv : Place.relativeDegree (ZMod p) F Q ∣ k
          · rw [ite_eq_left (hdvd_iff.mpr hdiv), ite_eq_left hdiv, hQdeg, Nat.cast_mul]
          · rw [ite_eq_right (mt hdvd_iff.mp hdiv), ite_eq_right hdiv, mul_zero]
        rw [sum_congr rfl hterm, ← mul_sum, ← mul_sum, ← mul_one_add]; congr 1
        by_cases hrS : r ∈ S
        · exact kummer_poly_fibre_sum_mem hS he hgen hfin hy_pow hrm hri hrS hk_pos
        · have hndvd_h : ¬ r ∣ h := not_dvd_prod_pow_of_ne hrm hri
            (fun q hq ↦ ⟨(hS q hq).1, (hS q hq).2, fun heq ↦ hrS (heq ▸ hq)⟩) e
          rw [(kummer_unramified_fibre_sum (L := K) χ hri hhm.ne_zero hndvd_h hgen hmin hk_pos).2]
          congr 1; exact sum_congr rfl fun j _ ↦ by
            rw [polyWeight_filter_eq_norm_of_not_mem hS Subset.rfl hrm hri hrS (filter_subset _ S)]
      · simp only [hrn, ↓reduceIte, sum_const_zero, add_zero]
        exact sum_eq_zero fun Q hQ ↦ by
          have hnd : ¬ Q.degree ∣ n := fun hdvd ↦ hrn <| by
            rw [Place.degree_eq_degree_restrict_mul_relativeDegree (ZMod p) F Q,
              (Set.Finite.mem_toFinset _).mp hQ, hP_deg] at hdvd
            exact dvd_trans (dvd_mul_right _ _) hdvd
          simp [hnd]
    rw [sum_congr rfl hmatch, sum_add_distrib, sum_comm]
    simp only [ExponentialSum.monicTraceSum_def]
  have hZ_K : PowerSeries.map (Int.castRingHom ℂ) (zetaSeries (ZMod p) K) =
      (∏ Q ∈ Sinf, PowerSeries.eulerFactor ℂ Q.degree) *
        ExponentialSum.monicLSeries (fun _ : (ZMod p)[X] ↦ (1 : ℂ)) *
        ∏ j ∈ Ico 1 d, ExponentialSum.monicLSeries (polyWeight (χ ^ j) (Sj j) e) := by
    rw [show PowerSeries.map (Int.castRingHom ℂ) (zetaSeries (ZMod p) K) =
        PowerSeries.map (Rat.castHom ℂ)
          (PowerSeries.map (Int.castRingHom ℚ) (zetaSeries (ZMod p) K)) by ext k; simp,
      map_zetaSeries_eq_seqZeta hK, ZMod.map_ratCast_seqZeta,
      show (∏ Q ∈ Sinf, PowerSeries.eulerFactor ℂ Q.degree) = PowerSeries.seqZeta
        (fun n ↦ ∑ Q ∈ Sinf, if Q.degree ∣ n then (Q.degree : ℂ) else 0) by
        rw [PowerSeries.seqZeta_sum]; refine prod_congr rfl fun Q hQ ↦ ?_
        rw [← show PowerSeries.map (Rat.castHom ℂ) (PowerSeries.eulerFactor ℚ Q.degree) =
            PowerSeries.eulerFactor ℂ Q.degree by ext k; simp [PowerSeries.coeff_eulerFactor],
          PowerSeries.eulerFactor_eq_seqZeta (hS_pos Q hQ), ZMod.map_ratCast_seqZeta]
        exact PowerSeries.seqZeta_congr fun _ _ ↦ by split_ifs <;> simp,
      ExponentialSum.monicLSeries_eq_seqZeta rfl (fun _ _ _ _ ↦ (mul_one 1).symm),
      prod_congr rfl fun j _ ↦ ExponentialSum.monicLSeries_eq_seqZeta (polyWeight_one _ _ _)
        (fun _ _ h₁ h₂ ↦ polyWeight_mul _ _ _ h₁ h₂),
      ← PowerSeries.seqZeta_sum, ← PowerSeries.seqZeta_add_apply, ← PowerSeries.seqZeta_add_apply]
    refine PowerSeries.seqZeta_congr fun n hn0 ↦ ?_; have hn : 0 < n := Nat.pos_of_ne_zero hn0
    have hsupp : (Function.support fun Q : Place (ZMod p) K ↦ if Q.degree ∣ n then Q.degree else 0)
        ⊆ ((Place.finite_setOf_degree_le hK n).toFinset : Set (Place (ZMod p) K)) := fun Q hQ ↦ by
      simp only [Function.mem_support, ne_eq, ite_eq_right_iff, Classical.not_imp] at hQ
      exact (Set.Finite.mem_toFinset _).mpr (Nat.le_of_dvd hn hQ.1)
    have hKsum : (placeDegreeDivSum (ZMod p) K n : ℂ) =
        ∑ Q ∈ (Place.finite_setOf_degree_le hK n).toFinset,
          if Q.degree ∣ n then (Q.degree : ℂ) else 0 := by
      rw [placeDegreeDivSum_def, finsum_eq_sum_of_support_subset _ hsupp, Nat.cast_sum]
      exact sum_congr rfl fun _ _ ↦ by split_ifs <;> simp
    have hseq : (placeDegreeDivSum (ZMod p) K n : ℂ) =
        (∑ Q ∈ Sinf, if Q.degree ∣ n then (Q.degree : ℂ) else 0) +
          ExponentialSum.monicTraceSum (fun _ : (ZMod p)[X] ↦ (1 : ℂ)) n +
          ∑ j ∈ Ico 1 d, ExponentialSum.monicTraceSum (polyWeight (χ ^ j) (Sj j) e) n := by
      rw [hKsum, ← sum_filter_add_sum_filter_not _ (· ∈ Sinf),
        sum_subset (fun _ hQ ↦ (mem_filter.mp hQ).2) (fun Q hQ hnot ↦ by
          by_cases hdvd : Q.degree ∣ n
          · exact absurd (mem_filter.mpr
              ⟨(Set.Finite.mem_toFinset _).mpr (Nat.le_of_dvd hn hdvd), hQ⟩) hnot
          · simp [hdvd]), hfin_sum hn, add_assoc]
    simpa using hseq
  have hLK_coe : (((zetaPolynomial (ZMod p) K).map (Int.castRingHom ℂ) : ℂ[X]) : PowerSeries ℂ) =
      (1 - PowerSeries.X) * (1 - PowerSeries.C (p : ℂ) * PowerSeries.X) *
        PowerSeries.map (Int.castRingHom ℂ) (zetaSeries (ZMod p) K) := by
    rw [show (((zetaPolynomial (ZMod p) K).map (Int.castRingHom ℂ) : ℂ[X]) : PowerSeries ℂ) =
        PowerSeries.map (Int.castRingHom ℂ) (clearedZetaSeries (ZMod p) K) by
        rw [← coe_zetaPolynomial hK (exists_divisor_degree_eq_one hK hex)]; ext k; simp,
      clearedZetaSeries_def]
    simp only [map_mul, map_sub, map_one, PowerSeries.map_X, map_natCast, Nat.card_zmod]
  let Pj : ℕ → ℂ[X] := fun j ↦ polyLPoly (χ ^ j) (Sj j) e ((∑ q ∈ Sj j, q.natDegree) - 1)
  have hPj_prod : (∏ j ∈ Ico 1 d, ((Pj j : ℂ[X]) : PowerSeries ℂ)) =
      ∏ j ∈ Ico 1 d, ExponentialSum.monicLSeries (polyWeight (χ ^ j) (Sj j) e) :=
    prod_congr rfl fun j hj ↦ by
      obtain ⟨q₀, hq₀, hψ₀⟩ := hSj_ex j hj
      exact coe_polyLPoly_eq (fun q hq ↦ hS q (mem_filter.mp hq).1) hq₀ hψ₀
  have hpoly_ps : (((zetaPolynomial (ZMod p) K).map (Int.castRingHom ℂ) *
      ∏ Q ∈ Sinf, (1 - (X : ℂ[X]) ^ Q.degree) : ℂ[X]) : PowerSeries ℂ) =
      (((1 - (X : ℂ[X])) * ∏ j ∈ Ico 1 d, Pj j : ℂ[X]) : PowerSeries ℂ) := by
    change coeToPowerSeries.ringHom _ = coeToPowerSeries.ringHom _
    simp only [map_mul, map_prod, map_sub, map_one, map_pow, coeToPowerSeries.ringHom_apply, coe_X]
    rw [hPj_prod, hLK_coe, hZ_K]
    calc _ = (1 - PowerSeries.X) * ((∏ Q ∈ Sinf, PowerSeries.eulerFactor ℂ Q.degree) *
              ∏ Q ∈ Sinf, (1 - PowerSeries.X ^ Q.degree)) *
            (ExponentialSum.monicLSeries (fun _ : (ZMod p)[X] ↦ (1 : ℂ)) *
              (1 - PowerSeries.C (p : ℂ) * PowerSeries.X)) *
            ∏ j ∈ Ico 1 d, ExponentialSum.monicLSeries (polyWeight (χ ^ j) (Sj j) e) := by ring
      _ = _ := by rw [PowerSeries.prod_eulerFactor_mul_prod ℂ Sinf Place.degree hS_pos,
            monicLSeries_const_one_mul, mul_one, mul_one]
  set P1 : ℂ[X] := Pj 1
  have hP1_dvd : P1 ∣ (zetaPolynomial (ZMod p) K).map (Int.castRingHom ℂ) *
      ∏ Q ∈ Sinf, (1 - (X : ℂ[X]) ^ Q.degree) := by
    rw [coe_injective ℂ hpoly_ps]
    exact (dvd_prod_of_mem Pj (mem_Ico.mpr ⟨le_rfl, hd_two⟩)).mul_left _
  have hP1_coe :
      ((P1 : ℂ[X]) : PowerSeries ℂ) = ExponentialSum.monicLSeries (polyWeight χ S e) := by
    obtain ⟨q₀, hq₀, hψ₀⟩ := hSj_ex 1 (mem_Ico.mpr ⟨le_rfl, hd_two⟩)
    have h1 : ((Pj 1 : ℂ[X]) : PowerSeries ℂ) =
        ExponentialSum.monicLSeries (polyWeight (χ ^ 1) (Sj 1) e) :=
      coe_polyLPoly_eq (fun q hq ↦ hS q (mem_filter.mp hq).1) hq₀ hψ₀
    simpa only [P1, pow_one, hS1_eq] using h1
  have hP1_c0 : P1.coeff 0 = 1 := by
    have h0 := congrArg (PowerSeries.coeff 0) hP1_coe
    rwa [coeff_coe, ExponentialSum.coeff_zero_monicLSeries, polyWeight_one] at h0
  have hP1_c1 : P1.coeff 1 = ∑ x : ZMod p, χ (h.eval x) := by
    have h1 := congrArg (PowerSeries.coeff 1) hP1_coe
    rwa [coeff_coe, coeff_one_monicLSeries_polyWeight χ (fun q hq ↦ (hS q hq).1) e] at h1
  have hP1_deg : P1.natDegree ≤ (∑ q ∈ S, q.natDegree) - 1 := by
    simpa only [P1, Pj, hS1_eq] using
      natDegree_polyLPoly_le (χ ^ 1) S e ((∑ q ∈ S, q.natDegree) - 1)
  rw [← hP1_c1, show ((∑ q ∈ S, q.natDegree : ℝ) - 1) =
      (((∑ q ∈ S, q.natDegree) - 1 : ℕ) : ℝ) by rw [Nat.cast_sub hM_pos]; simp]
  refine norm_coeff_one_le_of_roots_bound (Real.sqrt_nonneg p) hP1_c0 hP1_deg fun ω _ hω_eval ↦ ?_
  obtain ⟨R, hR⟩ := hP1_dvd
  have hev : ((zetaPolynomial (ZMod p) K).map (Int.castRingHom ℂ) *
      ∏ Q ∈ Sinf, (1 - (X : ℂ[X]) ^ Q.degree)).eval ω⁻¹ = 0 := by
    rw [hR, eval_mul, hω_eval, zero_mul]
  rcases mul_eq_zero.mp (by rwa [eval_mul] at hev) with hLK0 | hinf0
  · have hnorm := norm_eq_inv_sqrt_of_aeval_zetaPolynomial_eq_zero hK hex
      (by rw [aeval_def, ← eval_map]; exact hLK0)
    rw [Nat.card_zmod, norm_inv, inv_inj] at hnorm; exact hnorm.le
  · rw [eval_prod, prod_eq_zero_iff] at hinf0; obtain ⟨Q, hQ, hQ0⟩ := hinf0
    simp only [eval_sub, eval_one, eval_pow, eval_X, sub_eq_zero] at hQ0
    have h1 : ‖ω⁻¹‖ ^ Q.degree = 1 := by rw [← norm_pow, hQ0.symm, norm_one]
    have hnorm_inv : ‖ω⁻¹‖ = 1 := by
      by_contra hne; rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact (pow_lt_one₀ (norm_nonneg _) hlt (hS_pos Q hQ).ne').ne h1
      · exact (one_lt_pow₀ hgt (hS_pos Q hQ).ne').ne' h1
    rw [norm_inv, inv_eq_one] at hnorm_inv
    exact hnorm_inv ▸ Real.one_le_sqrt.mpr (by exact_mod_cast (Fact.out : p.Prime).one_le)

/-- **Weil's character sum bound for general polynomials over `ZMod p`**:
for a prime $p$, a nontrivial multiplicative character $\chi : \mathbb{F}_p \to \mathbb{C}$ of
order $d = \mathrm{orderOf}(\chi)$, and a polynomial $f \in \mathbb{F}_p[X]$ not of the form
$C(c) \cdot g^d$ for any $c \in \mathbb{F}_p$ and $g \in \mathbb{F}_p[X]$,
$\|\sum_{x \in \mathbb{F}_p} \chi(f(x))\| \le (\mathrm{distinctRootCount}(f) - 1)\sqrt{p}$. -/
theorem norm_sum_mulChar_eval_le {χ : MulChar (ZMod p) ℂ} (hχ : χ ≠ 1)
    {f : (ZMod p)[X]} (hf : ¬ ∃ (c : ZMod p) (g : (ZMod p)[X]), f = C c * g ^ orderOf χ) :
    ‖∑ x : ZMod p, χ (f.eval x)‖ ≤ ((distinctRootCount f : ℝ) - 1) * Real.sqrt p := by
  classical
  set d := orderOf χ
  have hd_two : 2 ≤ d := by
    have := ExponentialSum.orderOf_mulChar_pos χ
    have : d ≠ 1 := fun h1 ↦ hχ (orderOf_eq_one_iff.mp h1); omega
  have hd_pos : 0 < d := by omega
  have hf_ne : f ≠ 0 := fun h0 ↦ hf ⟨0, 1, by simp [h0]⟩
  set S := (UniqueFactorizationMonoid.normalizedFactors f).toFinset
  let e : (ZMod p)[X] → ℕ := fun q ↦ (UniqueFactorizationMonoid.normalizedFactors f).count q
  have hS : ∀ q ∈ S, q.Monic ∧ Irreducible q := fun q hq ↦
    let h := (Polynomial.mem_normalizedFactors_iff hf_ne).mp (Multiset.mem_toFinset.mp hq)
    ⟨h.2.1, h.1⟩
  have hf_fac : f = C f.leadingCoeff * ∏ q ∈ S, q ^ (e q) := by
    conv_lhs => rw [eq_C_leadingCoeff_mul_prod_normalizedFactors hf_ne]
    rw [Finset.prod_multiset_count]
  rw [distinctRootCount_eq_sum_natDegree_normalizedFactors hf_ne,
    show ‖∑ x : ZMod p, χ (f.eval x)‖ = ‖∑ x : ZMod p, χ ((∏ q ∈ S, q ^ (e q)).eval x)‖ by
      rw [show (∑ x : ZMod p, χ (f.eval x)) =
          χ f.leadingCoeff * ∑ x : ZMod p, χ ((∏ q ∈ S, q ^ (e q)).eval x) by
        rw [mul_sum]; exact sum_congr rfl fun _ _ ↦ by
          conv_lhs => rw [hf_fac]; rw [eval_mul, eval_C, map_mul],
        norm_mul, norm_mulChar_apply_eq_one χ (leadingCoeff_ne_zero.mpr hf_ne), one_mul]]
  set S₁ := S.filter fun q ↦ e q % d ≠ 0; set S₀ := S.filter fun q ↦ e q % d = 0
  have hS₁_ne : S₁.Nonempty := by
    by_contra hemp; rw [not_nonempty_iff_eq_empty] at hemp
    refine hf ⟨f.leadingCoeff, ∏ q ∈ S, q ^ (e q / d), ?_⟩
    conv_lhs => rw [hf_fac]
    rw [← prod_pow]; congr 1; refine prod_congr rfl fun q hq ↦ ?_
    have hm0 : e q % d = 0 := by
      by_contra hne; exact notMem_empty q (hemp ▸ mem_filter.mpr ⟨hq, hne⟩)
    rw [← pow_mul, mul_comm, Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hm0)]
  set h_poly : (ZMod p)[X] := ∏ q ∈ S₁, q ^ (e q % d)
  set k_poly : (ZMod p)[X] := ∏ q ∈ S, q ^ (e q / d)
  have hprod_eq : ∏ q ∈ S, q ^ (e q) = h_poly * k_poly ^ d := by
    rw [show k_poly ^ d = ∏ q ∈ S, q ^ (d * (e q / d)) by
        dsimp only [k_poly]; rw [← prod_pow]
        exact prod_congr rfl fun _ _ ↦ by rw [← pow_mul, mul_comm],
      show h_poly = ∏ q ∈ S, q ^ (e q % d) by
        rw [← prod_filter_mul_prod_filter_not S (fun q ↦ e q % d ≠ 0),
          show (∏ q ∈ S with ¬ e q % d ≠ 0, q ^ (e q % d)) = 1 from
            prod_eq_one fun q hq ↦ by rw [not_ne_iff.mp (mem_filter.mp hq).2, pow_zero], mul_one],
      ← prod_mul_distrib]
    exact prod_congr rfl fun _ _ ↦ by rw [← pow_add, add_comm, Nat.div_add_mod]
  set bad : Finset (ZMod p) := univ.filter fun x ↦ k_poly.eval x = 0 ∧ h_poly.eval x ≠ 0
  have hdiff : ‖∑ x : ZMod p, χ ((∏ q ∈ S, q ^ (e q)).eval x)‖ ≤
      ‖∑ x : ZMod p, χ (h_poly.eval x)‖ + (bad.card : ℝ) := by
    have hsub : (∑ x : ZMod p, χ ((∏ q ∈ S, q ^ (e q)).eval x)) -
        (∑ x : ZMod p, χ (h_poly.eval x)) = ∑ x ∈ bad, (-χ (h_poly.eval x)) := by
      rw [← sum_sub_distrib, ← sum_subset (subset_univ bad)]
      · exact sum_congr rfl fun x hx ↦ by
          rw [hprod_eq, eval_mul, eval_pow, (mem_filter.mp hx).2.1, zero_pow hd_pos.ne', mul_zero,
            MulChar.map_nonunit _ not_isUnit_zero, zero_sub]
      · intro x _ hxnot
        simp only [bad, mem_filter, mem_univ, true_and, not_and, not_not] at hxnot
        rw [hprod_eq, eval_mul, eval_pow]; by_cases hk0 : k_poly.eval x = 0
        · rw [hxnot hk0, zero_mul, MulChar.map_nonunit _ not_isUnit_zero, sub_self]
        · rw [map_mul, map_pow, ← MulChar.pow_apply' χ hd_pos.ne', pow_orderOf_eq_one,
            MulChar.one_apply (isUnit_iff_ne_zero.mpr hk0), mul_one, sub_self]
    have hle1 : ‖(∑ x : ZMod p, χ ((∏ q ∈ S, q ^ (e q)).eval x)) -
        ∑ x : ZMod p, χ (h_poly.eval x)‖ ≤ (bad.card : ℝ) := by
      rw [hsub]; calc _ ≤ ∑ x ∈ bad, ‖-χ (h_poly.eval x)‖ := norm_sum_le _ _
        _ ≤ ∑ _x ∈ bad, (1 : ℝ) := sum_le_sum fun x hx ↦ by
            rw [norm_neg, norm_mulChar_apply_eq_one χ (mem_filter.mp hx).2.2]
        _ = (bad.card : ℝ) := by simp
    linarith [norm_sub_norm_le (∑ x : ZMod p, χ ((∏ q ∈ S, q ^ (e q)).eval x))
      (∑ x : ZMod p, χ (h_poly.eval x))]
  have hbad_le : bad.card ≤ ∑ q ∈ S₀, q.natDegree := by
    have hinj : ∀ x ∈ bad, (X - C x : (ZMod p)[X]) ∈ S₀ := fun x hx ↦ by
      obtain ⟨hk0, hhne⟩ := (mem_filter.mp hx).2; rw [eval_prod, prod_eq_zero_iff] at hk0
      obtain ⟨q, hqS, hq0⟩ := hk0; rw [eval_pow, pow_eq_zero_iff'] at hq0
      have hq_eq : q = X - C x := eq_of_monic_of_associated (hS q hqS).1 (monic_X_sub_C x)
        ((irreducible_X_sub_C x).associated_of_dvd (hS q hqS).2 (dvd_iff_isRoot.mpr hq0.1)).symm
      rw [← hq_eq]; refine mem_filter.mpr ⟨hqS, ?_⟩; by_contra hne0
      have hqS₁ : q ∈ S₁ := mem_filter.mpr ⟨hqS, hne0⟩
      exact hhne (by
        rw [eval_prod]; exact prod_eq_zero hqS₁ (by rw [eval_pow, hq0.1, zero_pow hne0]))
    calc bad.card = (bad.image fun x : ZMod p ↦ (X - C x : (ZMod p)[X])).card :=
          (card_image_of_injective bad fun _ _ heq ↦ by
            simpa using congrArg (fun g : (ZMod p)[X] ↦ g.coeff 0) heq).symm
      _ ≤ S₀.card := card_le_card (image_subset_iff.mpr hinj)
      _ = ∑ _q ∈ S₀, 1 := by simp
      _ ≤ ∑ q ∈ S₀, q.natDegree := sum_le_sum fun q hq ↦
          natDegree_pos_iff_degree_pos.mpr (degree_pos_of_irreducible (hS q (mem_filter.mp hq).1).2)
  set g₀ : ℕ := Nat.gcd d (S₁.gcd fun q ↦ e q % d)
  have hg₀_dvd_d : g₀ ∣ d := Nat.gcd_dvd_left _ _
  have hg₀_dvd_e : ∀ q ∈ S₁, g₀ ∣ e q % d := fun _ hq ↦ (Nat.gcd_dvd_right _ _).trans (gcd_dvd hq)
  have hg₀_pos : 0 < g₀ := Nat.pos_of_dvd_of_pos hg₀_dvd_d hd_pos
  have hg₀_lt : g₀ < d := by
    obtain ⟨q₀, hq₀⟩ := hS₁_ne
    exact (Nat.le_of_dvd (Nat.pos_of_ne_zero (mem_filter.mp hq₀).2)
      (hg₀_dvd_e q₀ hq₀)).trans_lt (Nat.mod_lt _ hd_pos)
  set χ' : MulChar (ZMod p) ℂ := χ ^ g₀
  have hord_χ' : orderOf χ' = d / g₀ := by
    rw [orderOf_pow' χ hg₀_pos.ne', Nat.gcd_eq_right hg₀_dvd_d]
  have hχ'_ne : χ' ≠ 1 := fun h1 ↦ by
    have hmul := Nat.mul_div_cancel' hg₀_dvd_d
    rw [← hord_χ', orderOf_eq_one_iff.mpr h1, mul_one] at hmul; omega
  let e' : (ZMod p)[X] → ℕ := fun q ↦ (e q % d) / g₀
  have he' : ∀ q ∈ S₁, 1 ≤ e' q ∧ e' q < orderOf χ' := fun q hq ↦ by
    have hpos := Nat.pos_of_ne_zero (mem_filter.mp hq).2
    have hlt := Nat.mod_lt (e q) hd_pos; rw [hord_χ']
    refine ⟨Nat.div_pos (Nat.le_of_dvd hpos (hg₀_dvd_e q hq)) hg₀_pos, ?_⟩
    rw [Nat.div_lt_iff_lt_mul hg₀_pos, Nat.div_mul_cancel hg₀_dvd_d]
    have := Nat.mul_div_cancel' (hg₀_dvd_e q hq); omega
  have hcop' : ∀ ℓ : ℕ, ℓ.Prime → ℓ ∣ orderOf χ' → ∃ q ∈ S₁, ¬ ℓ ∣ e' q := by
    intro ℓ hℓ hℓd; by_contra hall; push Not at hall
    have hlg_d : g₀ * ℓ ∣ d := by
      rw [hord_χ'] at hℓd; have h1 := Nat.mul_dvd_mul_left g₀ hℓd
      rwa [Nat.mul_div_cancel' hg₀_dvd_d] at h1
    have hdvd_self : g₀ * ℓ ∣ g₀ := Nat.dvd_gcd hlg_d (dvd_gcd fun q hq ↦ by
      have h1 := Nat.mul_dvd_mul_left g₀ (hall q hq)
      rwa [Nat.mul_div_cancel' (hg₀_dvd_e q hq)] at h1)
    have := Nat.le_of_dvd hg₀_pos hdvd_self; have := hℓ.two_le; nlinarith
  have hsum_red : ∑ x : ZMod p, χ (h_poly.eval x) =
      ∑ x : ZMod p, χ' ((∏ q ∈ S₁, q ^ (e' q)).eval x) := sum_congr rfl fun x _ ↦ by
    have hpow : h_poly = (∏ q ∈ S₁, q ^ (e' q)) ^ g₀ := by
      rw [← prod_pow]; exact prod_congr rfl fun q hq ↦ by
        rw [← pow_mul, mul_comm, Nat.mul_div_cancel' (hg₀_dvd_e q hq)]
    rw [hpow, eval_pow, map_pow, MulChar.pow_apply' χ hg₀_pos.ne']
  have hbound₁ :=
    norm_sum_mulChar_reduced_le hχ'_ne (fun q hq ↦ hS q (mem_filter.mp hq).1) he' hcop'
  rw [← hsum_red] at hbound₁
  have hsum_S : ∑ q ∈ S, q.natDegree = (∑ q ∈ S₁, q.natDegree) + ∑ q ∈ S₀, q.natDegree := by
    rw [← sum_filter_add_sum_filter_not S (fun q ↦ e q % d ≠ 0)]; congr 2; ext q; simp [S₀]
  have hbad_real : (bad.card : ℝ) ≤ (∑ q ∈ S₀, q.natDegree : ℝ) * Real.sqrt p :=
    (by exact_mod_cast hbad_le : (bad.card : ℝ) ≤ (∑ q ∈ S₀, q.natDegree : ℝ)).trans
      (le_mul_of_one_le_right (by positivity)
        (Real.one_le_sqrt.mpr (by exact_mod_cast (Fact.out : p.Prime).one_le)))
  have hcast : ((∑ q ∈ S, q.natDegree : ℕ) : ℝ) =
      (∑ q ∈ S₁, q.natDegree : ℝ) + (∑ q ∈ S₀, q.natDegree : ℝ) := by rw [hsum_S]; push_cast; rfl
  rw [hcast]; linarith

/-- **Integer-polynomial form of Weil's character sum bound over `ZMod p`**: for a prime $p$, a
nontrivial multiplicative character $\chi : \mathbb{F}_p \to \mathbb{C}$, and $f \in \mathbb{Z}[X]$
whose reduction modulo $p$ is not of the form $C(c) \cdot g^{\mathrm{orderOf}(\chi)}$,
$\|\sum_{x \in \mathbb{F}_p} \chi(f(x))\| \le (\mathrm{distinctRootCount}(f \bmod p) - 1)
\sqrt{p}$. -/
theorem norm_sum_mulChar_eval_intPoly_le {χ : MulChar (ZMod p) ℂ} (hχ : χ ≠ 1) {f : ℤ[X]}
    (hf : ¬ ∃ (c : ZMod p) (g : (ZMod p)[X]),
      f.map (Int.castRingHom (ZMod p)) = C c * g ^ orderOf χ) :
    ‖∑ x : ZMod p, χ ((f.map (Int.castRingHom (ZMod p))).eval x)‖ ≤
      ((distinctRootCount (f.map (Int.castRingHom (ZMod p))) : ℝ) - 1) * Real.sqrt p :=
  norm_sum_mulChar_eval_le hχ hf

end WeilPolyBound

/-! ### 2. Concrete witnesses over `ZMod 5` -/

section Witnesses

private def leg5 (x : ZMod 5) : ℤ := if x = 0 then 0 else if x = 1 ∨ x = 4 then 1 else -1

private def leg5Char : MulChar (ZMod 5) ℂ where
  toFun x := (leg5 x : ℂ)
  map_one' := by
    have h1 : leg5 1 = 1 := by decide
    change (leg5 1 : ℂ) = 1; rw [h1, Int.cast_one]
  map_mul' a b := by
    have hmul : ∀ u v : ZMod 5, leg5 (u * v) = leg5 u * leg5 v := by decide
    rw [hmul a b, Int.cast_mul]
  map_nonunit' a ha := by
    have _ : Fact (Nat.Prime 5) := ⟨by decide⟩
    have h0 : a = 0 := not_ne_iff.mp fun hne ↦ ha (isUnit_iff_ne_zero.mpr hne); simp [h0, leg5]

private lemma leg5Char_ne_one : leg5Char ≠ 1 := by
  have h2ne : (2 : ZMod 5) ≠ 0 := by decide
  have hl2 : leg5 2 = -1 := by decide
  have _ : Fact (Nat.Prime 5) := ⟨by decide⟩; intro h
  have h2 := congrArg (fun ψ : MulChar (ZMod 5) ℂ ↦ ψ 2) h
  rw [MulChar.one_apply (isUnit_iff_ne_zero.mpr h2ne)] at h2
  change (leg5 2 : ℂ) = 1 at h2; rw [hl2] at h2; norm_num at h2

private lemma irreducible_X_sq_add_two_mod_five :
    let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
    Irreducible (X ^ 2 + C 2 : (ZMod 5)[X]) := by
  let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
  have hdeg : (X ^ 2 + C 2 : (ZMod 5)[X]).natDegree = 2 := by
    rw [natDegree_add_eq_left_of_natDegree_lt (by simp), natDegree_X_pow]
  have hno : ∀ x : ZMod 5, (X ^ 2 + C 2 : (ZMod 5)[X]).eval x ≠ 0 := fun x ↦ by
    simp only [eval_add, eval_pow, eval_X, eval_C]; revert x; decide
  refine ⟨fun hu ↦ by have := natDegree_eq_zero_of_isUnit hu; omega, fun a b hab ↦ ?_⟩
  have hne : a ≠ 0 ∧ b ≠ 0 := ⟨fun h0 ↦ by
    rw [h0, zero_mul] at hab; have := congrArg natDegree hab; rw [hdeg, natDegree_zero] at this
    omega, fun h0 ↦ by
    rw [h0, mul_zero] at hab; have := congrArg natDegree hab; rw [hdeg, natDegree_zero] at this
    omega⟩
  have hsum : a.natDegree + b.natDegree = 2 := by rw [← natDegree_mul hne.1 hne.2, ← hab, hdeg]
  by_cases ha : a.natDegree = 0
  · exact Or.inl (isUnit_iff_degree_eq_zero.mpr (by rw [degree_eq_natDegree hne.1, ha]; rfl))
  · by_cases hb : b.natDegree = 0
    · exact Or.inr (isUnit_iff_degree_eq_zero.mpr (by rw [degree_eq_natDegree hne.2, hb]; rfl))
    · exfalso; have ha1 : a.natDegree = 1 := by omega
      have hlc : a.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hne.1
      set r : ZMod 5 := -a.coeff 0 * a.leadingCoeff⁻¹
      have har : a.eval r = 0 := by
        conv_lhs => rw [eq_X_add_C_of_degree_le_one
          (by rw [degree_eq_natDegree hne.1, ha1]; exact le_rfl : a.degree ≤ 1)]
        simp only [eval_add, eval_mul, eval_C, eval_X, r]
        rw [show a.coeff 1 = a.leadingCoeff by rw [← ha1]; rfl]; field_simp [hlc]; ring
      exact hno r (by rw [hab, eval_mul, har, zero_mul])

/-- **Concrete root-count witness**: $X^2 + 2$ is irreducible over $\mathbb{Z}/5\mathbb{Z}$ and
satisfies `PaperLib.ExponentialSum.distinctRootCount (X ^ 2 + C 2 : (ZMod 5)[X]) = 2`. -/
private theorem distinctRootCount_X_sq_add_two_mod_five :
    let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
    distinctRootCount (X ^ 2 + C 2 : (ZMod 5)[X]) = 2 := by
  intro _
  rw [distinctRootCount_of_irreducible irreducible_X_sq_add_two_mod_five,
    natDegree_add_eq_left_of_natDegree_lt (by simp), natDegree_X_pow]

/-- **Non-vacuity witness for `PaperLib.ZMod.norm_sum_mulChar_eval_le` on a non-split irreducible
polynomial**: over $\mathbb{Z}/5\mathbb{Z}$, the Legendre character $\chi$ of order $2$ and the
irreducible polynomial $f = X^2 + 2$ satisfy all hypotheses of Weil's bound with
$\sum_{x \in \mathbb{F}_5} \chi(x^2 + 2) = -1$ and `distinctRootCount f = 2`. -/
private theorem nonvacuity_weil_poly_mod_five :
    let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
    ∃ χ : MulChar (ZMod 5) ℂ, χ ≠ 1 ∧ orderOf χ = 2 ∧
      (¬ ∃ (c : ZMod 5) (g : (ZMod 5)[X]), (X ^ 2 + C 2 : (ZMod 5)[X]) = C c * g ^ orderOf χ) ∧
      (∑ x : ZMod 5, χ ((X ^ 2 + C 2 : (ZMod 5)[X]).eval x)) = -1 ∧
      ‖∑ x : ZMod 5, χ ((X ^ 2 + C 2 : (ZMod 5)[X]).eval x)‖ ≤
        ((distinctRootCount (X ^ 2 + C 2 : (ZMod 5)[X]) : ℝ) - 1) * Real.sqrt 5 := by
  let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
  have hsq5 : ∀ a : ZMod 5, a ≠ 0 → leg5 a * leg5 a = 1 := by decide
  have hsum5 : ∑ x : ZMod 5, leg5 (x ^ 2 + 2) = -1 := by decide
  have hχ2 : leg5Char ^ 2 = 1 := MulChar.ext fun u ↦ by
    rw [MulChar.pow_apply_coe, MulChar.one_apply_coe, sq]
    change (leg5 u : ℂ) * (leg5 u : ℂ) = 1; rw [← Int.cast_mul, hsq5 u u.ne_zero, Int.cast_one]
  have hord : orderOf leg5Char = 2 := by
    have hd := orderOf_dvd_of_pow_eq_one hχ2
    have : orderOf leg5Char ≠ 1 := fun h1 ↦ leg5Char_ne_one (orderOf_eq_one_iff.mp h1)
    have := Nat.pos_of_dvd_of_pos hd (by decide); have := Nat.le_of_dvd (by decide) hd; omega
  have hnsq : ¬ ∃ (c : ZMod 5) (g : (ZMod 5)[X]),
      (X ^ 2 + C 2 : (ZMod 5)[X]) = C c * g ^ orderOf leg5Char := by
    rw [hord]; rintro ⟨c, g, hcg⟩
    have hdeg : (X ^ 2 + C 2 : (ZMod 5)[X]).natDegree = 2 := by
      rw [natDegree_add_eq_left_of_natDegree_lt (by simp), natDegree_X_pow]
    have hcu : IsUnit (C c : (ZMod 5)[X]) := isUnit_C.mpr (isUnit_iff_ne_zero.mpr fun hc0 ↦ by
      rw [hc0, map_zero, zero_mul] at hcg
      have := congrArg natDegree hcg; rw [hdeg, natDegree_zero] at this; omega)
    have hirr : Irreducible (g ^ 2) := (associated_unit_mul_left (g ^ 2) (C c) hcu).irreducible
      (hcg ▸ irreducible_X_sq_add_two_mod_five)
    rw [sq] at hirr
    have hgu : IsUnit g := (hirr.isUnit_or_isUnit rfl).elim id id
    have h0 : (C c * g ^ 2).natDegree = 0 := by
      rw [natDegree_C_mul (isUnit_iff_ne_zero.mp (isUnit_C.mp hcu)), natDegree_pow,
        natDegree_eq_zero_of_isUnit hgu, mul_zero]
    rw [← hcg, hdeg] at h0; omega
  have hbound := norm_sum_mulChar_eval_le (p := 5) leg5Char_ne_one hnsq
  refine ⟨leg5Char, leg5Char_ne_one, hord, hnsq, ?_, hbound⟩
  have hev : ∀ x : ZMod 5, (X ^ 2 + C 2 : (ZMod 5)[X]).eval x = x ^ 2 + 2 := fun x ↦ by
    simp
  simp_rw [hev]
  calc ∑ x : ZMod 5, leg5Char (x ^ 2 + 2)
      = ((∑ x : ZMod 5, leg5 (x ^ 2 + 2) : ℤ) : ℂ) := by
          push_cast; exact sum_congr rfl fun _ _ ↦ rfl
    _ = -1 := by rw [hsum5]; norm_num

/-- **Necessity of the non-$d$-th-power hypothesis in `PaperLib.ZMod.norm_sum_mulChar_eval_le`**:
for the Legendre character $\chi$ modulo $5$ (order $2$) and $f = X^2$,
`distinctRootCount (X ^ 2) = 1`, giving RHS $0$, whereas
$\|\sum_{x \in \mathbb{F}_5} \chi(x^2)\| = 4 > 0$. -/
private theorem counterexample_square_poly_mod_five :
    let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
    ∃ χ : MulChar (ZMod 5) ℂ, χ ≠ 1 ∧
      distinctRootCount (X ^ 2 : (ZMod 5)[X]) = 1 ∧
      ((distinctRootCount (X ^ 2 : (ZMod 5)[X]) : ℝ) - 1) * Real.sqrt 5 <
        ‖∑ x : ZMod 5, χ ((X ^ 2 : (ZMod 5)[X]).eval x)‖ := by
  classical
  intro _
  have hsum5 : ∑ x : ZMod 5, leg5 (x ^ 2) = 4 := by decide
  have hrc : distinctRootCount (X ^ 2 : (ZMod 5)[X]) = 1 := by
    let ι := algebraMap (ZMod 5) (AlgebraicClosure (ZMod 5))
    rw [distinctRootCount_def,
      show ((X ^ 2 : (ZMod 5)[X]).map ι).roots.toFinset = {0} by ext α; simp, card_singleton]
  have hval : ∑ x : ZMod 5, leg5Char ((X ^ 2 : (ZMod 5)[X]).eval x) = 4 := by
    calc _ = ((∑ x : ZMod 5, leg5 (x ^ 2) : ℤ) : ℂ) := by
            push_cast; exact sum_congr rfl fun _ _ ↦ by simp [leg5Char]
      _ = 4 := by rw [hsum5]; norm_num
  refine ⟨leg5Char, leg5Char_ne_one, hrc, ?_⟩; rw [hrc, hval]; norm_num

end Witnesses

end PaperLib.ZMod
