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
# Weil's Character Sum Bound for General Polynomials over Finite Fields

Building on `PaperLib.NumberTheory.ExponentialSum.WeilCharacterSum.Defs`, this module proves
Weil's sharp character sum bound for arbitrary polynomials over an arbitrary finite field $F$
unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), together
with concrete non-vacuity and hypothesis-sharpness checks over $\mathbb{Z}/5\mathbb{Z}$:

1. **Kummer cover and local fibre splitting**: construction of the degree-$d$ Kummer
   function-field cover $K = F(X)[y]/(y^d - \prod_{q \in S} q^{e(q)})$, exact constant-field
   verification $F = \widetilde{F} \subset K$, and unramified/ramified local fibre trace sums
   matching `PaperLib.ExponentialSum.polyWeight`.
2. **General Weil bound over $F$**: zeta-polynomial factorization against the polynomial
   $L$-functions `PaperLib.ExponentialSum.polyLPoly` (using the constant weight
   `fun _ : F[X] ↦ (1 : ℂ)` for the $j = 0$ factor), Curve Riemann Hypothesis application, and
   reduction from arbitrary $f \in F[X]$ by removing $d$-th powers and common exponent divisors,
   giving `PaperLib.ExponentialSum.norm_sum_mulChar_eval_le_distinctRootCount` and its nonzero
   scalar multiple corollary
   `PaperLib.ExponentialSum.norm_sum_mulChar_C_mul_eval_le_distinctRootCount`.
3. **Concrete verification over $\mathbb{Z}/5\mathbb{Z}$**: private non-split irreducible
   witness ($X^2 + 2$) and hypothesis-sharpness counterexample ($X^2$) over $\mathbb{F}_5$.

## Main results

* `PaperLib.ExponentialSum.norm_sum_mulChar_eval_le_distinctRootCount`
* `PaperLib.ExponentialSum.norm_sum_mulChar_C_mul_eval_le_distinctRootCount`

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

finite field, exponential sum, multiplicative character, Weil bound, polynomial L-series
-/

public section

open Polynomial Finset TauCeti ExponentialSum
open scoped BigOperators IntermediateField PowerSeries

namespace PaperLib.ExponentialSum

/-! ### 1. Kummer cover, exact constant field, local fibre splitting, and Weil bound -/

section WeilPolyBound

variable {F : Type*} [Field F]

private lemma norm_mulChar_apply_eq_one [Finite F] (χ : MulChar F ℂ) {u : F} (hu : u ≠ 0) :
    ‖χ u‖ = 1 := by
  have hd := orderOf_mulChar_pos χ
  have hpow : ‖χ u‖ ^ orderOf χ = 1 := by
    rw [← norm_pow, ← MulChar.pow_apply' χ hd.ne', pow_orderOf_eq_one,
      MulChar.one_apply (isUnit_iff_ne_zero.mpr hu), norm_one]
  by_contra hne; rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact (pow_lt_one₀ (norm_nonneg _) hlt hd.ne').ne hpow
  · exact (one_lt_pow₀ hgt hd.ne').ne' hpow

private lemma eq_C_leadingCoeff_mul_prod_normalizedFactors [DecidableEq F] {f : F[X]}
    (hf : f ≠ 0) :
    f = C f.leadingCoeff * (UniqueFactorizationMonoid.normalizedFactors f).prod := by
  have hprod := UniqueFactorizationMonoid.prod_normalizedFactors_eq hf
  rw [normalize_apply, Polynomial.coe_normUnit_of_ne_zero hf, mul_comm] at hprod
  rw [hprod, ← mul_assoc, ← map_mul, mul_inv_cancel₀ (leadingCoeff_ne_zero.mpr hf), map_one,
    one_mul]

private lemma norm_residue_adicOfIrreducible {q : F[X]} (hq : Irreducible q) (g : F[X])
    (hg : algebraMap F[X] (RatFunc F) g ∈ (Place.adicOfIrreducible hq).integers) :
    Algebra.norm F (IsLocalRing.residue (Place.adicOfIrreducible hq).integers ⟨_, hg⟩) =
      Algebra.norm F (AdjoinRoot.mk q g) := by
  revert hg; rw [Place.adicOfIrreducible_def hq]; intro hg
  set P := Place.ofPrime F (RatFunc F) (IsDedekindDomain.HeightOneSpectrum.ofIrreducible hq)
  rw [show IsLocalRing.residue P.integers ⟨_, hg⟩ = algebraMap F[X] P.ResidueField g by
      rw [Place.algebraMap_residueField]; congr 1,
    ← Place.quotientAlgEquivResidueFieldOfPrime_mk, Algebra.norm_eq_of_algEquiv,
    ← Ideal.quotientEquivAlgOfEq_mk F
      (IsDedekindDomain.HeightOneSpectrum.ofIrreducible_asIdeal hq).symm,
    Algebra.norm_eq_of_algEquiv]; rfl

private lemma algebraMap_mem_integers_adicOfIrreducible {q : F[X]} (hq : Irreducible q)
    (r : F[X]) :
    algebraMap F[X] (RatFunc F) r ∈ (Place.adicOfIrreducible hq).integers := by
  rw [Place.mem_integers_iff_ord_nonneg, Place.ord_adicOfIrreducible_algebraMap hq]
  exact Nat.cast_nonneg _

private lemma not_dvd_prod_pow_of_ne {r : F[X]} (hrm : r.Monic)
    (hri : Irreducible r) {t : Finset F[X]} (ht : ∀ q ∈ t, q.Monic ∧ Irreducible q ∧ q ≠ r)
    (e : F[X] → ℕ) : ¬ r ∣ ∏ q ∈ t, q ^ (e q) := by
  classical
  induction t using Finset.induction with
  | empty => intro h1; exact hri.not_isUnit (isUnit_of_dvd_one (by simpa using h1))
  | insert q s hq ih =>
    intro hdiv; rw [prod_insert hq] at hdiv; rcases hri.prime.dvd_or_dvd hdiv with h1 | h2
    · obtain ⟨hqm, hqi, hqne⟩ := ht q (mem_insert_self _ _)
      exact hqne (eq_of_monic_of_associated hqm hrm
        ((hri.associated_of_dvd hqi (hri.prime.dvd_of_dvd_pow h1)).symm))
    · exact ih (fun q' hq' ↦ ht q' (mem_insert_of_mem hq')) h2

private lemma kummer_unramified_fibre_sum [Finite F] {L : Type*} [Field L] [Algebra F L]
    [Algebra (RatFunc F) L] [IsScalarTower F (RatFunc F) L]
    [FiniteDimensional (RatFunc F) L] (ψ : MulChar F ℂ) {w : L}
    {r u₀_poly : F[X]} (hri : Irreducible r) (hu₀_ne : u₀_poly ≠ 0) (hndvd : ¬ r ∣ u₀_poly)
    (hgen : (RatFunc F)⟮w⟯ = ⊤)
    (hmin : minpoly (RatFunc F) w =
      X ^ orderOf ψ - C (algebraMap F[X] (RatFunc F) u₀_poly)) {k : ℕ} (hk : 0 < k) :
    (∀ R : Place F L, R.restrict F (RatFunc F) = Place.adicOfIrreducible hri →
      Place.ramificationIdx (RatFunc F) R = 1) ∧
    (∑ R ∈ (Place.finite_setOf_restrict_eq F (RatFunc F) (k' := F) (F' := L)
        (Place.adicOfIrreducible hri)).toFinset,
      if Place.relativeDegree F (RatFunc F) R ∣ k then
        (Place.relativeDegree F (RatFunc F) R : ℂ) else 0) =
      1 + ∑ j ∈ Ico 1 (orderOf ψ),
        ((ψ ^ j) (Algebra.norm F (AdjoinRoot.mk r u₀_poly))) ^ k := by
  classical
  let _ := Fintype.ofFinite F
  set g := orderOf ψ; set K₀ := RatFunc F
  set u₀ : K₀ := algebraMap F[X] K₀ u₀_poly; set P := Place.adicOfIrreducible hri
  have hg_pos := orderOf_mulChar_pos ψ
  have hg_dvd := orderOf_mulChar_dvd_card_sub_one ψ
  have hF : IsFunctionField F K₀ := IsFunctionField.ratFunc F
  have hu_mem : u₀ ∈ P.integers := algebraMap_mem_integers_adicOfIrreducible hri u₀_poly
  have hPord0 : P.ord u₀ = 0 := by
    rw [Place.ord_adicOfIrreducible_algebraMap hri, multiplicity_eq_zero_of_not_dvd hndvd]; rfl
  set c₀ : P.ResidueField := IsLocalRing.residue P.integers ⟨u₀, hu_mem⟩
  have hc₀_ne : c₀ ≠ 0 := fun h0 ↦ by
    have hpos := (P.mem_maximalIdeal_iff_ord_pos (RatFunc.algebraMap_ne_zero hu₀_ne)).mp
      ((IsLocalRing.residue_eq_zero_iff _).mp h0)
    change 0 < P.ord u₀ at hpos; omega
  have _ := P.finiteDimensional_residueField hF
  have _ : Finite P.ResidueField := Module.finite_of_finite F
  have hgL : (g : P.ResidueField) ≠ 0 := by
    rw [← map_natCast (algebraMap F P.ResidueField)]
    exact (_root_.map_ne_zero _).mpr (natCast_ne_zero_of_dvd_card_sub_one hg_dvd)
  have hsep := separable_X_pow_sub_C c₀ hgL hc₀_ne
  have hmon : (X ^ g - C c₀ : P.ResidueField[X]).Monic := monic_X_pow_sub_C c₀ hg_pos.ne'
  set Sfac :=
    (UniqueFactorizationMonoid.normalizedFactors (X ^ g - C c₀ : P.ResidueField[X])).toFinset
  set φ : P.integers[X] := X ^ g - C ⟨u₀, hu_mem⟩
  have hφ_min : φ.map (algebraMap P.integers K₀) = minpoly K₀ w := by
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
  refine ⟨fun R hR ↦ Place.ramificationIdx_eq_one_of_prod_eq_map_residue (k := F)
      (k' := F) hF P hgen hφ_min (ι := Sfac) (γ := Subtype.val) hfm hfi Subtype.val_injective
      hprod hR, ?_⟩
  obtain ⟨e, he⟩ := Place.exists_equiv_restrict_eq_of_prod_eq_map_residue (k := F)
    (k' := F) hF P hgen hφ_min (ι := Sfac) (γ := Subtype.val) hfm hfi Subtype.val_injective hprod
  have hsum : (∑ R ∈ (Place.finite_setOf_restrict_eq F K₀ (k' := F) (F' := L)
        P).toFinset, if Place.relativeDegree F K₀ R ∣ k then
          (Place.relativeDegree F K₀ R : ℂ) else 0) =
      ∑ γ ∈ Sfac, if γ.natDegree ∣ k then (γ.natDegree : ℂ) else 0 :=
    (Finset.sum_bij (fun γ hγ ↦ (e ⟨γ, hγ⟩).1)
      (fun γ hγ ↦ (Set.Finite.mem_toFinset _).mpr (e ⟨γ, hγ⟩).2)
      (fun _ _ _ _ heq ↦ congrArg Subtype.val (e.injective (Subtype.ext heq)))
      (fun R hR ↦ ⟨(e.symm ⟨R, (Set.Finite.mem_toFinset _).mp hR⟩).1,
        (e.symm ⟨R, (Set.Finite.mem_toFinset _).mp hR⟩).2, by simp⟩)
      fun γ hγ ↦ by rw [he ⟨γ, hγ⟩]).symm
  rw [hsum, sum_natDegree_factors_X_pow_sub_C (F := F) ψ hc₀_ne hk,
    norm_residue_adicOfIrreducible hri u₀_poly hu_mem]

private lemma kummer_poly_fibre_sum_mem [Finite F] {χ : MulChar F ℂ} {S : Finset F[X]}
    (hS : ∀ q ∈ S, q.Monic ∧ Irreducible q) {e : F[X] → ℕ}
    (he : ∀ q ∈ S, 1 ≤ e q ∧ e q < orderOf χ) {K : Type*} [Field K] [Algebra F K]
    [Algebra (RatFunc F) K] [IsScalarTower F (RatFunc F) K]
    [FiniteDimensional (RatFunc F) K] {y : K} (hgen : (RatFunc F)⟮y⟯ = ⊤)
    (hfin : Module.finrank (RatFunc F) K = orderOf χ)
    (hy_pow : y ^ orderOf χ = algebraMap (RatFunc F) K
      (algebraMap F[X] (RatFunc F) (∏ q ∈ S, q ^ (e q))))
    {r : F[X]} (hrm : r.Monic) (hri : Irreducible r) (hrS : r ∈ S) {k : ℕ} (hk_pos : 0 < k) :
    let d := orderOf χ; let Kbase := RatFunc F; let P := Place.adicOfIrreducible hri
    (∑ Q ∈ (Place.finite_setOf_restrict_eq F Kbase (k' := F) (F' := K) P).toFinset,
      if Place.relativeDegree F Kbase Q ∣ k then
        (Place.relativeDegree F Kbase Q : ℂ) else 0) =
      1 + ∑ j ∈ Ico 1 d, (polyWeight (χ ^ j) (S.filter fun q ↦ ¬ d ∣ j * e q) e r) ^ k := by
  classical
  intro d Kbase P
  have hd_pos := orderOf_mulChar_pos χ
  have hF : IsFunctionField F Kbase := IsFunctionField.ratFunc F
  have hK : IsFunctionField F K := hF.finite_extension
  set h : F[X] := ∏ q ∈ S, q ^ (e q); set u : Kbase := algebraMap F[X] Kbase h
  set g := Nat.gcd d (e r); set a := d / g; set b := e r / g
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left _ hd_pos
  have hga : g * a = d := Nat.mul_div_cancel' (Nat.gcd_dvd_left d (e r))
  have hgb : g * b = e r := Nat.mul_div_cancel' (Nat.gcd_dvd_right d (e r))
  have ha_pos : 0 < a := Nat.div_pos (Nat.le_of_dvd hd_pos (Nat.gcd_dvd_left _ _)) hg_pos
  have hcop_ab : Nat.Coprime a b := Nat.coprime_div_gcd_div_gcd hg_pos (m := d) (n := e r)
  set hr_poly : F[X] := ∏ q ∈ S.erase r, q ^ (e q)
  set u_r : Kbase := algebraMap F[X] Kbase hr_poly; set rF : Kbase := algebraMap F[X] Kbase r
  have hrF_ne : rF ≠ 0 := RatFunc.algebraMap_ne_zero hri.ne_zero
  have hrK_ne : algebraMap Kbase K rF ≠ 0 := (_root_.map_ne_zero _).mpr hrF_ne
  have hhr_mon : hr_poly.Monic :=
    monic_prod_of_monic _ _ fun q hq ↦ (hS q (mem_erase.mp hq).2).1.pow _
  have hu_eq : u = u_r * rF ^ (e r) := by
    simp only [u, u_r, rF, h, hr_poly, ← map_pow, ← map_mul]
    exact congrArg _ (prod_erase_mul S (fun q ↦ q ^ (e q)) hrS).symm
  set z : K := y ^ a * (algebraMap Kbase K rF) ^ (-(b : ℤ))
  have hz_pow : z ^ g = algebraMap Kbase K u_r := by
    calc z ^ g = y ^ d * (algebraMap Kbase K rF) ^ (-(e r : ℤ)) := by
          rw [mul_pow, ← pow_mul, mul_comm a g, hga,
            ← zpow_natCast ((algebraMap Kbase K rF) ^ (-(b : ℤ))), ← zpow_mul]
          congr 2; push_cast [← hgb]; ring
      _ = algebraMap Kbase K u_r * (algebraMap Kbase K rF ^ (e r) *
            (algebraMap Kbase K rF) ^ (-(e r : ℤ))) := by
          rw [hy_pow, hu_eq, map_mul, map_pow]; ring
      _ = algebraMap Kbase K u_r := by
          rw [← zpow_natCast, ← zpow_add₀ hrK_ne, add_neg_cancel, zpow_zero, mul_one]
  let K₀ : IntermediateField Kbase K := Kbase⟮z⟯
  let _ : Algebra F K₀ :=
    { algebraMap := (algebraMap Kbase K₀).comp (algebraMap F Kbase)
      commutes' := fun _ _ ↦ mul_comm _ _
      smul_def' := fun c w ↦ Subtype.ext <| by
        change c • (w : K) = algebraMap Kbase K (algebraMap F Kbase c) * (w : K)
        rw [← IsScalarTower.algebraMap_apply F Kbase K, Algebra.smul_def] }
  have _ : IsScalarTower F Kbase K₀ := ⟨fun a x w ↦ Subtype.ext <| smul_assoc a x (w : K)⟩
  have _ : IsScalarTower F K₀ K := ⟨fun a w t ↦ smul_mul_assoc a (w : K) t⟩
  set z₀ : K₀ := ⟨z, IntermediateField.mem_adjoin_simple_self Kbase z⟩
  have hz₀_pow : z₀ ^ g = algebraMap Kbase K₀ u_r := Subtype.ext hz_pow
  have hK₀_gen : Kbase⟮z₀⟯ = ⊤ := top_unique fun ⟨w, hw⟩ _ ↦ by
    obtain ⟨x, hx, hxw⟩ := (IntermediateField.adjoin_simple_le_iff.mpr
      ⟨z₀, IntermediateField.mem_adjoin_simple_self Kbase z₀, rfl⟩ :
        K₀ ≤ (IntermediateField.adjoin Kbase {z₀}).map K₀.val) hw
    rwa [show (⟨w, hw⟩ : K₀) = x from Subtype.ext hxw.symm]
  have hK_gen₀ : K₀⟮y⟯ = ⊤ := top_unique fun _ _ ↦
    (IntermediateField.adjoin_simple_le_iff.mpr (IntermediateField.mem_adjoin_simple_self K₀ y) :
      Kbase⟮y⟯ ≤ (K₀⟮y⟯).restrictScalars Kbase) (hgen.symm ▸ IntermediateField.mem_top)
  have hy_pow₀ : y ^ a = algebraMap K₀ K (z₀ * algebraMap Kbase K₀ (rF ^ b)) := by
    change y ^ a = z * algebraMap Kbase K (rF ^ b); simp only [z, map_pow, mul_assoc]
    rw [← zpow_natCast (algebraMap Kbase K rF) b, ← zpow_add₀ hrK_ne, neg_add_cancel, zpow_zero,
      mul_one]
  let _ : FiniteDimensional Kbase K₀ := FiniteDimensional.left Kbase K₀ K
  let _ : FiniteDimensional K₀ K := FiniteDimensional.right Kbase K₀ K
  have hz₀_int : IsIntegral Kbase z₀ :=
    ⟨X ^ g - C u_r, monic_X_pow_sub_C u_r hg_pos.ne', by simp [hz₀_pow]⟩
  have hy_int₀ : IsIntegral K₀ y :=
    ⟨X ^ a - C (z₀ * algebraMap Kbase K₀ (rF ^ b)), monic_X_pow_sub_C _ ha_pos.ne',
      by simp [hy_pow₀]⟩
  have hdvd₀ : minpoly Kbase z₀ ∣ X ^ g - C u_r :=
    minpoly.dvd Kbase z₀ (by rw [map_sub, aeval_X_pow, aeval_C, hz₀_pow, sub_self])
  have hfin_le₀ : Module.finrank Kbase K₀ ≤ g := by
    rw [← IntermediateField.finrank_top', ← hK₀_gen, IntermediateField.adjoin.finrank hz₀_int]
    exact (natDegree_le_of_dvd hdvd₀ (monic_X_pow_sub_C u_r hg_pos.ne').ne_zero).trans_eq
      (natDegree_X_pow_sub_C u_r)
  have hfin_le₁ : Module.finrank K₀ K ≤ a := by
    rw [← IntermediateField.finrank_top', ← hK_gen₀, IntermediateField.adjoin.finrank hy_int₀]
    have hpoly_ne := (monic_X_pow_sub_C (z₀ * algebraMap Kbase K₀ (rF ^ b)) ha_pos.ne').ne_zero
    have hmin_dvd := minpoly.dvd K₀ y (p := X ^ a - C (z₀ * algebraMap Kbase K₀ (rF ^ b)))
      (by rw [map_sub, aeval_X_pow, aeval_C, hy_pow₀, sub_self])
    exact (natDegree_le_of_dvd hmin_dvd hpoly_ne).trans_eq (natDegree_X_pow_sub_C _)
  have hmul_fin : Module.finrank Kbase K₀ * Module.finrank K₀ K = g * a :=
    (Module.finrank_mul_finrank Kbase K₀ K).trans (hfin.trans hga.symm)
  have hfin₀ : Module.finrank Kbase K₀ = g := by nlinarith
  have hfin₁ : Module.finrank K₀ K = a := by nlinarith
  have hord_a : orderOf (χ ^ a) = g := by
    rw [orderOf_pow' χ ha_pos.ne', Nat.gcd_eq_right ⟨g, by rw [mul_comm, hga]⟩,
      show d / a = g by rw [← hga, Nat.mul_div_cancel _ ha_pos]]
  have hmin₀ : minpoly Kbase z₀ = X ^ orderOf (χ ^ a) - C u_r := by
    rw [hord_a]
    exact (eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic hz₀_int)
      (monic_X_pow_sub_C u_r hg_pos.ne') hdvd₀ (by
        rw [natDegree_X_pow_sub_C, ← IntermediateField.adjoin.finrank hz₀_int, hK₀_gen,
          IntermediateField.finrank_top', hfin₀])).symm
  have hndvd_hr : ¬ r ∣ hr_poly := not_dvd_prod_pow_of_ne hrm hri
    (fun q hq ↦ ⟨(hS q (mem_erase.mp hq).2).1, (hS q (mem_erase.mp hq).2).2,
      (mem_erase.mp hq).1⟩) e
  obtain ⟨hram₀, hsum₀⟩ := kummer_unramified_fibre_sum (L := K₀) (χ ^ a) hri hhr_mon.ne_zero
    hndvd_hr hK₀_gen hmin₀ hk_pos
  have hK₀ : IsFunctionField F K₀ := hF.finite_extension
  have htr_over : ∀ (Q : Place F K), Q.restrict F Kbase = P →
      Place.IsTotallyRamified K₀ Q := fun Q hQP ↦ by
    set R := Q.restrict F K₀
    have hRP : R.restrict F Kbase = P := by rw [Place.restrict_restrict]; exact hQP
    have hP0 : P.ord u_r = 0 := by
      rw [Place.ord_adicOfIrreducible_algebraMap hri,
        multiplicity_eq_zero_of_not_dvd hndvd_hr]; rfl
    have hRz : R.ord z₀ = 0 := (mul_eq_zero.mp <| by
      rw [← R.ord_pow, hz₀_pow, Place.ord_algebraMap_restrict F Kbase R u_r, hRP, hP0,
        mul_zero]).resolve_left (by exact_mod_cast hg_pos.ne')
    have hRr : R.ord (algebraMap Kbase K₀ rF) = 1 := by
      rw [Place.ord_algebraMap_restrict F Kbase R rF, hram₀ R hRP, hRP,
        Place.ord_adicOfIrreducible_algebraMap_irreducible hri hri,
        ite_eq_left (Associated.refl _)]; simp
    have hz₀_ne : z₀ ≠ 0 := fun h0 ↦ RatFunc.algebraMap_ne_zero hhr_mon.ne_zero <|
      (algebraMap Kbase K₀).injective (by rw [map_zero, ← hz₀_pow, h0, zero_pow hg_pos.ne'])
    have hRelt : R.ord (z₀ * algebraMap Kbase K₀ (rF ^ b)) = b := by
      rw [R.ord_mul hz₀_ne ((_root_.map_ne_zero _).mpr (pow_ne_zero b hrF_ne)), hRz, zero_add,
        map_pow, R.ord_pow, hRr, mul_one]
    exact Place.isTotallyRamified_of_pow_eq_of_gcd_ord_eq_one F K₀ hfin₁ hy_pow₀
      ha_pos.ne' (by change Int.gcd a (R.ord _) = 1; rw [hRelt]; exact hcop_ab.gcd_eq_one)
  let lift := fun R : Place F K₀ ↦
    (Place.restrict_surjective_of_finiteDimensional (k' := F) (F' := K) hK₀ hK R).choose
  have hlift : ∀ R : Place F K₀, (lift R).restrict F K₀ = R := fun R ↦
    (Place.restrict_surjective_of_finiteDimensional (k' := F) (F' := K) hK₀ hK R).choose_spec
  have hfib_eq : (∑ Q ∈ (Place.finite_setOf_restrict_eq F Kbase (k' := F) (F' := K)
        P).toFinset, if Place.relativeDegree F Kbase Q ∣ k then
          (Place.relativeDegree F Kbase Q : ℂ) else 0) =
      ∑ R ∈ (Place.finite_setOf_restrict_eq F Kbase (k' := F) (F' := K₀) P).toFinset,
        if Place.relativeDegree F Kbase R ∣ k then (Place.relativeDegree F Kbase R : ℂ) else 0
      :=
    Finset.sum_bij' (fun Q _ ↦ Q.restrict F K₀) (fun R _ ↦ lift R)
      (fun Q hQ ↦ (Set.Finite.mem_toFinset _).mpr <| by
        change (Q.restrict F K₀).restrict F Kbase = P
        rw [Place.restrict_restrict]; exact (Set.Finite.mem_toFinset _).mp hQ)
      (fun R hR ↦ (Set.Finite.mem_toFinset _).mpr <| by
        change (lift R).restrict F Kbase = P
        rw [← Place.restrict_restrict (k₀ := F) (k₁ := F) (k₂ := F)
          (F₀ := Kbase) (F₁ := K₀) (F₂ := K) (lift R), hlift R]
        exact (Set.Finite.mem_toFinset _).mp hR)
      (fun Q hQ ↦ Place.eq_of_isTotallyRamified F K₀
        (htr_over Q ((Set.Finite.mem_toFinset _).mp hQ)) (hlift (Q.restrict F K₀)))
      (fun R _ ↦ hlift R)
      (fun Q hQ ↦ by
        have hf1 := Place.relativeDegree_eq_one_of_isTotallyRamified F K₀
          (htr_over Q ((Set.Finite.mem_toFinset _).mp hQ))
        have ht := Place.relativeDegree_restrict_mul (k₀ := F) (k₁ := F) (k₂ := F)
          (F₀ := Kbase) (F₁ := K₀) (F₂ := K) Q
        rw [hf1, one_mul] at ht; rw [ht])
  rw [hfib_eq, hsum₀, hord_a, sum_Ico_ramified_polyWeight hS he hrm hri hrS hk_pos]

variable [Fintype F]

private lemma monicLSeries_const_one_mul :
    monicLSeries (fun _ : F[X] ↦ (1 : ℂ)) *
      (1 - PowerSeries.C (Fintype.card F : ℂ) * PowerSeries.X) = 1 := by
  have h1 : monicLSeries (fun _ : F[X] ↦ (1 : ℂ)) =
      twistedEulerFactor 1 (Fintype.card F : ℂ) := by
    ext n; rw [coeff_monicLSeries, coeff_twistedEulerFactor]; simp
  rw [h1, ← pow_one PowerSeries.X]
  exact twistedEulerFactor_mul_one_sub Nat.one_pos (Fintype.card F : ℂ)

private lemma isIntegrallyClosedIn_of_kummer {d : ℕ} (hd_pos : 0 < d)
    (hd : d ∣ Fintype.card F - 1) {u : RatFunc F}
    (hord : ∀ ℓ : ℕ, ℓ.Prime → ℓ ∣ d → ∃ P : Place F (RatFunc F), ¬ (ℓ : ℤ) ∣ P.ord u)
    [Fact (Irreducible (X ^ d - C u : (RatFunc F)[X]))] :
    IsIntegrallyClosedIn F (AdjoinRoot (X ^ d - C u : (RatFunc F)[X])) := by
  classical
  have _ : NeZero d := ⟨hd_pos.ne'⟩
  obtain ⟨ζ, hζ⟩ := exists_isPrimitiveRoot_of_dvd_card_sub_one (F := F) hd_pos hd
  have hζ_rf := hζ.map_of_injective (algebraMap F (RatFunc F)).injective
  let K := AdjoinRoot (X ^ d - C u : (RatFunc F)[X])
  set y : K := AdjoinRoot.root (X ^ d - C u : (RatFunc F)[X])
  have hF : IsFunctionField F (RatFunc F) := IsFunctionField.ratFunc F
  have hmon : (X ^ d - C u : (RatFunc F)[X]).Monic := monic_X_pow_sub_C u hd_pos.ne'
  have hy_pow : y ^ d = algebraMap (RatFunc F) K u := by
    have h0 := AdjoinRoot.eval₂_root (X ^ d - C u : (RatFunc F)[X])
    rw [eval₂_sub, eval₂_pow, eval₂_X, eval₂_C] at h0; exact sub_eq_zero.mp h0
  have hgen : (RatFunc F)⟮y⟯ = ⊤ := IntermediateField.adjoin_root_eq_top _
  let _ : FiniteDimensional (RatFunc F) K := (AdjoinRoot.powerBasis hmon.ne_zero).finite
  have hfin : Module.finrank (RatFunc F) K = d := by
    rw [(AdjoinRoot.powerBasis hmon.ne_zero).finrank, AdjoinRoot.powerBasis_dim hmon.ne_zero,
      natDegree_X_pow_sub_C]
  refine isIntegrallyClosedIn_iff_forall_isAlgebraic.mpr fun c hc ↦ ?_
  let k' := F⟮c⟯; let E := constantCompositum (RatFunc F) k' K
  let _ := IntermediateField.adjoin.finiteDimensional hc.isIntegral
  have _ : Finite k' := Module.finite_of_finite F
  let _ : Algebra.IsSeparable F k' := inferInstance
  let _ : Algebra k' E := constantCompositumAlgebra (RatFunc F) k' K
  have _ := isScalarTower_base_constantCompositum F (RatFunc F) k' K
  have _ := isScalarTower_constantCompositum (RatFunc F) k' K
  have hcomp : constantCompositum (RatFunc F) k' E = ⊤ :=
    (constantCompositum_eq_top_iff (RatFunc F) k' K E).mpr rfl
  let _ := finiteDimensional_of_constantCompositum_eq_top (k := F) hcomp
  let _ : FiniteDimensional E K := FiniteDimensional.right (RatFunc F) E K
  have hK_gen : E⟮y⟯ = ⊤ := top_unique fun _ _ ↦
    (IntermediateField.adjoin_simple_le_iff.mpr (IntermediateField.mem_adjoin_simple_self E y) :
      (RatFunc F)⟮y⟯ ≤ (E⟮y⟯).restrictScalars _) (hgen.symm ▸ IntermediateField.mem_top)
  obtain ⟨w, _, hw_pow⟩ := TauCeti.exists_pow_finrank_eq_algebraMap
    (hζ_rf.map_of_injective (algebraMap (RatFunc F) E).injective)
    (by rw [hy_pow, ← IsScalarTower.algebraMap_apply (RatFunc F) E K]) hK_gen
  set m := Module.finrank E K; set r := Module.finrank (RatFunc F) E
  have hrm : r * m = d := (Module.finrank_mul_finrank (RatFunc F) E K).trans hfin
  rw [show d / m = r by rw [← hrm, Nat.mul_div_cancel _ Module.finrank_pos]] at hw_pow
  have hr1 : r = 1 := by
    by_contra hrne1; obtain ⟨ℓ, hℓ, hℓr⟩ := Nat.exists_prime_and_dvd hrne1
    obtain ⟨P, hP⟩ := hord ℓ hℓ (hℓr.trans ⟨m, hrm.symm⟩)
    obtain ⟨Q_F, hQF⟩ := Place.restrict_surjective_of_finiteDimensional (k' := F)
      (F' := E) hF hF.finite_extension P
    have he1 : Q_F.ramificationIdx (RatFunc F) = 1 := by
      simpa only [Place.ramificationIdx_def, Place.valuation_constantsEquiv] using
        Place.ramificationIdx_eq_one_of_constantCompositum_eq_top (k := F) hcomp
          (Place.constantsEquiv F k' E Q_F)
    have hord_eq : Q_F.ord (algebraMap (RatFunc F) E u) = P.ord u := by
      have h := Place.ord_algebraMap_restrict (k := F) (k' := F) (F := RatFunc F) (F' := E) Q_F u
      change Q_F.restrict F (RatFunc F) = P at hQF
      rwa [he1, hQF, Nat.cast_one, one_mul] at h
    exact hP (dvd_trans (Int.natCast_dvd_natCast.mpr hℓr)
      ⟨Q_F.ord w, by rw [← hord_eq, ← hw_pow, Q_F.ord_pow]⟩)
  have hcE : c ∈ E := algebraMap_mem_constantCompositum (RatFunc F) k' K
    ⟨c, IntermediateField.mem_adjoin_simple_self F c⟩
  rw [IntermediateField.finrank_eq_one_iff.mp hr1, IntermediateField.mem_bot] at hcE
  obtain ⟨f, hf⟩ := hcE
  obtain ⟨a, ha⟩ := IsIntegrallyClosedIn.isIntegral_iff.mp
    (isIntegral_algebraMap_iff.mp (hf ▸ hc.isIntegral))
  exact ⟨a, by rw [IsScalarTower.algebraMap_apply F (RatFunc F) K, ha, hf]⟩

private lemma norm_sum_mulChar_reduced_le {χ : MulChar F ℂ} (hχ : χ ≠ 1)
    {S : Finset F[X]} (hS : ∀ q ∈ S, q.Monic ∧ Irreducible q)
    {e : F[X] → ℕ} (he : ∀ q ∈ S, 1 ≤ e q ∧ e q < orderOf χ)
    (hcop : ∀ ℓ : ℕ, ℓ.Prime → ℓ ∣ orderOf χ → ∃ q ∈ S, ¬ ℓ ∣ e q) :
    ‖∑ x : F, χ ((∏ q ∈ S, q ^ (e q)).eval x)‖ ≤
      ((∑ q ∈ S, q.natDegree : ℝ) - 1) * Real.sqrt (Fintype.card F) := by
  classical
  set d := orderOf χ; set Kbase := RatFunc F
  have hd_pos := orderOf_mulChar_pos χ
  have hd_two : 2 ≤ d := by have : d ≠ 1 := fun h1 ↦ hχ (orderOf_eq_one_iff.mp h1); omega
  have hd_dvd : d ∣ Fintype.card F - 1 := orderOf_mulChar_dvd_card_sub_one χ
  set h : F[X] := ∏ q ∈ S, q ^ (e q); set u : Kbase := algebraMap F[X] Kbase h
  have hhm : h.Monic := monic_prod_of_monic S (fun r ↦ r ^ (e r)) fun r hr ↦ (hS r hr).1.pow _
  have hord : ∀ ℓ : ℕ, ℓ.Prime → ℓ ∣ d → ∃ P : Place F Kbase, ¬ (ℓ : ℤ) ∣ P.ord u := by
    intro ℓ hℓ hℓd; obtain ⟨q, hqS, hℓe⟩ := hcop ℓ hℓ hℓd
    refine ⟨Place.adicOfIrreducible (hS q hqS).2, ?_⟩
    rw [Place.ord_adicOfIrreducible_algebraMap (hS q hqS).2]
    have hsplit : h = q ^ (e q) * ∏ r ∈ S.erase q, r ^ (e r) := by
      rw [mul_comm, prod_erase_mul S (fun r ↦ r ^ (e r)) hqS]
    have hnd : ¬ q ∣ ∏ r ∈ S.erase q, r ^ (e r) :=
      not_dvd_prod_pow_of_ne (hS q hqS).1 (hS q hqS).2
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
  have hirr : Irreducible (X ^ d - C u : Kbase[X]) := by
    have _ : NeZero d := ⟨hd_pos.ne'⟩
    obtain ⟨ζ, hζ⟩ := exists_isPrimitiveRoot_of_dvd_card_sub_one (F := F) hd_pos hd_dvd
    refine TauCeti.X_pow_sub_C_irreducible_of_isPrimitiveRoot
      (hζ.map_of_injective (algebraMap F Kbase).injective) fun ℓ hℓ hℓd c hc ↦ ?_
    obtain ⟨P, hP⟩ := hord ℓ hℓ hℓd; exact hP ⟨P.ord c, by rw [← hc, P.ord_pow]⟩
  have _ : Fact (Irreducible (X ^ d - C u : Kbase[X])) := ⟨hirr⟩
  let K := AdjoinRoot (X ^ d - C u : Kbase[X])
  set y : K := AdjoinRoot.root (X ^ d - C u : Kbase[X])
  have hex : IsIntegrallyClosedIn F K := isIntegrallyClosedIn_of_kummer hd_pos hd_dvd hord
  have hmon_d : (X ^ d - C u : Kbase[X]).Monic := monic_X_pow_sub_C u hd_pos.ne'
  let _ : FiniteDimensional Kbase K := (AdjoinRoot.powerBasis hmon_d.ne_zero).finite
  have hgen : Kbase⟮y⟯ = ⊤ := IntermediateField.adjoin_root_eq_top _
  have hfin : Module.finrank Kbase K = d := by
    rw [(AdjoinRoot.powerBasis hmon_d.ne_zero).finrank, AdjoinRoot.powerBasis_dim hmon_d.ne_zero,
      natDegree_X_pow_sub_C]
  have hy_pow : y ^ d = algebraMap Kbase K u := by
    have h0 := AdjoinRoot.eval₂_root (X ^ d - C u : Kbase[X])
    rw [eval₂_sub, eval₂_pow, eval₂_X, eval₂_C] at h0; exact sub_eq_zero.mp h0
  have hmin : minpoly Kbase y = X ^ d - C u :=
    (minpoly.eq_of_irreducible_of_monic hirr (by rw [aeval_def]; exact AdjoinRoot.eval₂_root _)
      hmon_d).symm
  have hF : IsFunctionField F Kbase := IsFunctionField.ratFunc F
  have hK : IsFunctionField F K := hF.finite_extension
  set Sinf := (Place.finite_setOf_restrict_eq F Kbase (k' := F) (F' := K)
    (Place.infty F)).toFinset
  have hS_pos : ∀ Q ∈ Sinf, 0 < Q.degree := fun Q _ ↦ Q.one_le_degree_of_isFunctionField hK
  let Sj : ℕ → Finset F[X] := fun j ↦ S.filter fun q ↦ ¬ d ∣ j * e q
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
        monicTraceSum (fun _ : F[X] ↦ (1 : ℂ)) n +
          ∑ j ∈ Ico 1 d, monicTraceSum (polyWeight (χ ^ j) (Sj j) e) n := fun {n} hn ↦ by
    set T_K := (Place.finite_setOf_degree_le hK n).toFinset.filter (· ∉ Sinf)
    let toPoly : Place F K → F[X] := fun Q ↦
      match (Place.ratFuncEquivMonicIrreducible F).symm (Q.restrict F Kbase) with
      | none => 0 | some q => q.1
    have htoPoly : ∀ Q : Place F K, Q ∉ Sinf → ∃ (r : F[X]) (_ : r.Monic)
        (hri : Irreducible r), toPoly Q = r ∧ Q.restrict F Kbase = Place.adicOfIrreducible hri :=
      fun Q hQ ↦ by
        rcases hopt : (Place.ratFuncEquivMonicIrreducible F).symm (Q.restrict F Kbase)
          with _ | ⟨r, hrm, hri⟩
        · have := congrArg (Place.ratFuncEquivMonicIrreducible F) hopt
          rw [Equiv.apply_symm_apply, Place.ratFuncEquivMonicIrreducible_none] at this
          exact absurd ((Set.Finite.mem_toFinset _).mpr this) hQ
        · have := congrArg (Place.ratFuncEquivMonicIrreducible F) hopt
          rw [Equiv.apply_symm_apply, Place.ratFuncEquivMonicIrreducible_some] at this
          exact ⟨r, hrm, hri, by simp [toPoly, hopt], this⟩
    rw [← sum_fiberwise_of_maps_to (t := monicIrredsLe F n) (g := toPoly)
      (fun Q hQ ↦ by
        obtain ⟨hQdeg, hQnot⟩ := mem_filter.mp hQ
        obtain ⟨r, hrm, hri, hto, hQr⟩ := htoPoly Q hQnot; rw [hto, mem_monicIrredsLe]
        have hle : r.natDegree ≤ Q.degree := by
          rw [← Place.degree_adicOfIrreducible hri, ← hQr,
            Place.degree_eq_degree_restrict_mul_relativeDegree F Kbase Q]
          exact Nat.le_mul_of_pos_right _ (Place.one_le_relativeDegree F Kbase Q)
        exact ⟨hrm, hri, hle.trans ((Set.Finite.mem_toFinset _).mp hQdeg)⟩)]
    have hmatch : ∀ r ∈ monicIrredsLe F n,
        (∑ Q ∈ T_K.filter (fun Q ↦ toPoly Q = r), if Q.degree ∣ n then (Q.degree : ℂ) else 0) =
        (if r.natDegree ∣ n then (r.natDegree : ℂ) * (1 : ℂ) ^ (n / r.natDegree) else 0) +
          ∑ j ∈ Ico 1 d, if r.natDegree ∣ n then
            (r.natDegree : ℂ) * (polyWeight (χ ^ j) (Sj j) e r) ^ (n / r.natDegree) else 0 := by
      intro r hr; obtain ⟨hrm, hri, _⟩ := mem_monicIrredsLe.mp hr
      simp only [one_pow, mul_one]
      have hfib_eq : (∑ Q ∈ T_K.filter (fun Q ↦ toPoly Q = r), if Q.degree ∣ n then (Q.degree : ℂ)
          else 0) = ∑ Q ∈ (Place.finite_setOf_restrict_eq F Kbase (k' := F) (F' := K)
            (Place.adicOfIrreducible hri)).toFinset, if Q.degree ∣ n then (Q.degree : ℂ) else 0 :=
        sum_subset (fun Q hQ ↦ by
          obtain ⟨hQT, hto⟩ := mem_filter.mp hQ
          obtain ⟨r', _, _, hto', hres'⟩ := htoPoly Q (mem_filter.mp hQT).2
          have : r' = r := hto'.symm.trans hto; subst this
          exact (Set.Finite.mem_toFinset _).mpr hres')
          (fun Q hQ hnot ↦ by
            by_cases hdvd : Q.degree ∣ n
            · exfalso; apply hnot
              have hQr : Q.restrict F Kbase = Place.adicOfIrreducible hri :=
                (Set.Finite.mem_toFinset _).mp hQ
              refine mem_filter.mpr ⟨mem_filter.mpr ⟨(Set.Finite.mem_toFinset _).mpr
                (Nat.le_of_dvd hn hdvd), fun hm ↦ Place.adicOfIrreducible_ne_infty hri
                  (hQr.symm.trans ((Set.Finite.mem_toFinset _).mp hm))⟩, ?_⟩
              simp only [toPoly, hQr,
                Place.ratFuncEquivMonicIrreducible_symm_adicOfIrreducible F ⟨r, hrm, hri⟩]
            · simp [hdvd])
      rw [hfib_eq]; set P := Place.adicOfIrreducible hri
      have hP_deg := Place.degree_adicOfIrreducible hri
      have hr_pos : 0 < r.natDegree :=
        natDegree_pos_iff_degree_pos.mpr (degree_pos_of_irreducible hri)
      by_cases hrn : r.natDegree ∣ n
      · simp only [hrn, ↓reduceIte]; set k := n / r.natDegree
        have hk_pos : 0 < k := Nat.div_pos (Nat.le_of_dvd hn hrn) hr_pos
        have hk_mul : r.natDegree * k = n := Nat.mul_div_cancel' hrn
        have hterm : ∀ Q ∈ (Place.finite_setOf_restrict_eq F Kbase (k' := F) (F' := K)
            P).toFinset, (if Q.degree ∣ n then (Q.degree : ℂ) else 0) = (r.natDegree : ℂ) *
            (if Place.relativeDegree F Kbase Q ∣ k then
              (Place.relativeDegree F Kbase Q : ℂ) else 0) := fun Q hQ ↦ by
          have hQdeg : Q.degree = r.natDegree * Place.relativeDegree F Kbase Q := by
            rw [Place.degree_eq_degree_restrict_mul_relativeDegree F Kbase Q,
              (Set.Finite.mem_toFinset _).mp hQ, hP_deg]
          have hdvd_iff : Q.degree ∣ n ↔ Place.relativeDegree F Kbase Q ∣ k := by
            rw [hQdeg, ← hk_mul, mul_dvd_mul_iff_left hr_pos.ne']
          by_cases hdiv : Place.relativeDegree F Kbase Q ∣ k
          · rw [ite_eq_left (hdvd_iff.mpr hdiv), ite_eq_left hdiv, hQdeg, Nat.cast_mul]
          · rw [ite_eq_right (mt hdvd_iff.mp hdiv), ite_eq_right hdiv, mul_zero]
        rw [sum_congr rfl hterm, ← mul_sum, ← mul_sum, ← mul_one_add]; congr 1
        by_cases hrS : r ∈ S
        · exact kummer_poly_fibre_sum_mem hS he hgen hfin hy_pow hrm hri hrS hk_pos
        · have hndvd_h : ¬ r ∣ h := not_dvd_prod_pow_of_ne hrm hri
            (fun q hq ↦ ⟨(hS q hq).1, (hS q hq).2, fun heq ↦ hrS (heq ▸ hq)⟩) e
          rw [(kummer_unramified_fibre_sum (L := K) χ hri hhm.ne_zero hndvd_h hgen hmin hk_pos).2]
          congr 1; exact sum_congr rfl fun j _ ↦ by
            rw [polyWeight_filter_eq_norm_of_not_mem hS Subset.rfl hrm hri hrS
              (filter_subset _ S)]
      · simp only [hrn, ↓reduceIte, sum_const_zero, add_zero]
        exact sum_eq_zero fun Q hQ ↦ by
          have hnd : ¬ Q.degree ∣ n := fun hdvd ↦ hrn <| by
            rw [Place.degree_eq_degree_restrict_mul_relativeDegree F Kbase Q,
              (Set.Finite.mem_toFinset _).mp hQ, hP_deg] at hdvd
            exact dvd_trans (dvd_mul_right _ _) hdvd
          simp [hnd]
    rw [sum_congr rfl hmatch, sum_add_distrib, sum_comm]; simp only [monicTraceSum_def]
  have hZ_K : PowerSeries.map (Int.castRingHom ℂ) (zetaSeries F K) =
      (∏ Q ∈ Sinf, PowerSeries.eulerFactor ℂ Q.degree) *
        monicLSeries (fun _ : F[X] ↦ (1 : ℂ)) *
        ∏ j ∈ Ico 1 d, monicLSeries (polyWeight (χ ^ j) (Sj j) e) := by
    rw [show PowerSeries.map (Int.castRingHom ℂ) (zetaSeries F K) =
        PowerSeries.map (Rat.castHom ℂ)
          (PowerSeries.map (Int.castRingHom ℚ) (zetaSeries F K)) by ext k; simp,
      map_zetaSeries_eq_seqZeta hK, ZMod.map_ratCast_seqZeta,
      show (∏ Q ∈ Sinf, PowerSeries.eulerFactor ℂ Q.degree) = PowerSeries.seqZeta
        (fun n ↦ ∑ Q ∈ Sinf, if Q.degree ∣ n then (Q.degree : ℂ) else 0) by
        rw [PowerSeries.seqZeta_sum]; refine prod_congr rfl fun Q hQ ↦ ?_
        rw [← show PowerSeries.map (Rat.castHom ℂ) (PowerSeries.eulerFactor ℚ Q.degree) =
            PowerSeries.eulerFactor ℂ Q.degree by ext k; simp [PowerSeries.coeff_eulerFactor],
          PowerSeries.eulerFactor_eq_seqZeta (hS_pos Q hQ), ZMod.map_ratCast_seqZeta]
        exact PowerSeries.seqZeta_congr fun _ _ ↦ by split_ifs <;> simp,
      monicLSeries_eq_seqZeta rfl (fun _ _ _ _ ↦ (mul_one 1).symm),
      prod_congr rfl fun j _ ↦ monicLSeries_eq_seqZeta (polyWeight_one _ _ _)
        (fun _ _ h₁ h₂ ↦ polyWeight_mul _ _ _ h₁ h₂),
      ← PowerSeries.seqZeta_sum, ← PowerSeries.seqZeta_add_apply, ← PowerSeries.seqZeta_add_apply]
    refine PowerSeries.seqZeta_congr fun n hn0 ↦ ?_; have hn : 0 < n := Nat.pos_of_ne_zero hn0
    have hsupp : (Function.support fun Q : Place F K ↦ if Q.degree ∣ n then Q.degree else 0)
        ⊆ ((Place.finite_setOf_degree_le hK n).toFinset : Set (Place F K)) := fun Q hQ ↦ by
      simp only [Function.mem_support, ne_eq, ite_eq_right_iff, Classical.not_imp] at hQ
      exact (Set.Finite.mem_toFinset _).mpr (Nat.le_of_dvd hn hQ.1)
    have hKsum : (placeDegreeDivSum F K n : ℂ) =
        ∑ Q ∈ (Place.finite_setOf_degree_le hK n).toFinset,
          if Q.degree ∣ n then (Q.degree : ℂ) else 0 := by
      rw [placeDegreeDivSum_def, finsum_eq_sum_of_support_subset _ hsupp, Nat.cast_sum]
      exact sum_congr rfl fun _ _ ↦ by split_ifs <;> simp
    have hseq : (placeDegreeDivSum F K n : ℂ) =
        (∑ Q ∈ Sinf, if Q.degree ∣ n then (Q.degree : ℂ) else 0) +
          monicTraceSum (fun _ : F[X] ↦ (1 : ℂ)) n +
          ∑ j ∈ Ico 1 d, monicTraceSum (polyWeight (χ ^ j) (Sj j) e) n := by
      rw [hKsum, ← sum_filter_add_sum_filter_not _ (· ∈ Sinf),
        sum_subset (fun _ hQ ↦ (mem_filter.mp hQ).2) (fun Q hQ hnot ↦ by
          by_cases hdvd : Q.degree ∣ n
          · exact absurd (mem_filter.mpr
              ⟨(Set.Finite.mem_toFinset _).mpr (Nat.le_of_dvd hn hdvd), hQ⟩) hnot
          · simp [hdvd]), hfin_sum hn, add_assoc]
    simpa using hseq
  have hLK_coe : (((zetaPolynomial F K).map (Int.castRingHom ℂ) : ℂ[X]) : PowerSeries ℂ) =
      (1 - PowerSeries.X) * (1 - PowerSeries.C (Fintype.card F : ℂ) * PowerSeries.X) *
        PowerSeries.map (Int.castRingHom ℂ) (zetaSeries F K) := by
    rw [show (((zetaPolynomial F K).map (Int.castRingHom ℂ) : ℂ[X]) : PowerSeries ℂ) =
        PowerSeries.map (Int.castRingHom ℂ) (clearedZetaSeries F K) by
        rw [← coe_zetaPolynomial hK (exists_divisor_degree_eq_one hK hex)]; ext k; simp,
      clearedZetaSeries_def]
    simp only [map_mul, map_sub, map_one, PowerSeries.map_X, map_natCast,
      Nat.card_eq_fintype_card]
  let Pj : ℕ → ℂ[X] := fun j ↦ polyLPoly (χ ^ j) (Sj j) e ((∑ q ∈ Sj j, q.natDegree) - 1)
  have hPj_prod : (∏ j ∈ Ico 1 d, ((Pj j : ℂ[X]) : PowerSeries ℂ)) =
      ∏ j ∈ Ico 1 d, monicLSeries (polyWeight (χ ^ j) (Sj j) e) :=
    prod_congr rfl fun j hj ↦ by
      obtain ⟨q₀, hq₀, hψ₀⟩ := hSj_ex j hj
      exact coe_polyLPoly_eq (fun q hq ↦ hS q (mem_filter.mp hq).1) hq₀ hψ₀
  have hpoly_ps : (((zetaPolynomial F K).map (Int.castRingHom ℂ) *
      ∏ Q ∈ Sinf, (1 - (X : ℂ[X]) ^ Q.degree) : ℂ[X]) : PowerSeries ℂ) =
      (((1 - (X : ℂ[X])) * ∏ j ∈ Ico 1 d, Pj j : ℂ[X]) : PowerSeries ℂ) := by
    change coeToPowerSeries.ringHom _ = coeToPowerSeries.ringHom _
    simp only [map_mul, map_prod, map_sub, map_one, map_pow, coeToPowerSeries.ringHom_apply,
      coe_X]
    rw [hPj_prod, hLK_coe, hZ_K]
    calc _ = (1 - PowerSeries.X) * ((∏ Q ∈ Sinf, PowerSeries.eulerFactor ℂ Q.degree) *
              ∏ Q ∈ Sinf, (1 - PowerSeries.X ^ Q.degree)) *
            (monicLSeries (fun _ : F[X] ↦ (1 : ℂ)) *
              (1 - PowerSeries.C (Fintype.card F : ℂ) * PowerSeries.X)) *
            ∏ j ∈ Ico 1 d, monicLSeries (polyWeight (χ ^ j) (Sj j) e) := by ring
      _ = _ := by rw [PowerSeries.prod_eulerFactor_mul_prod ℂ Sinf Place.degree hS_pos,
            monicLSeries_const_one_mul, mul_one, mul_one]
  set P1 : ℂ[X] := Pj 1
  have hP1_dvd : P1 ∣ (zetaPolynomial F K).map (Int.castRingHom ℂ) *
      ∏ Q ∈ Sinf, (1 - (X : ℂ[X]) ^ Q.degree) := by
    rw [coe_injective ℂ hpoly_ps]
    exact (dvd_prod_of_mem Pj (mem_Ico.mpr ⟨le_rfl, hd_two⟩)).mul_left _
  have hP1_coe : ((P1 : ℂ[X]) : PowerSeries ℂ) = monicLSeries (polyWeight χ S e) := by
    obtain ⟨q₀, hq₀, hψ₀⟩ := hSj_ex 1 (mem_Ico.mpr ⟨le_rfl, hd_two⟩)
    have h1 : ((Pj 1 : ℂ[X]) : PowerSeries ℂ) = monicLSeries (polyWeight (χ ^ 1) (Sj 1) e) :=
      coe_polyLPoly_eq (fun q hq ↦ hS q (mem_filter.mp hq).1) hq₀ hψ₀
    simpa only [P1, pow_one, hS1_eq] using h1
  have hP1_c0 : P1.coeff 0 = 1 := by
    have h0 := congrArg (PowerSeries.coeff 0) hP1_coe
    rwa [coeff_coe, coeff_zero_monicLSeries, polyWeight_one] at h0
  have hP1_c1 : P1.coeff 1 = ∑ x : F, χ (h.eval x) := by
    have h1 := congrArg (PowerSeries.coeff 1) hP1_coe
    rwa [coeff_coe, coeff_one_monicLSeries_polyWeight χ (fun q hq ↦ (hS q hq).1) e] at h1
  have hP1_deg : P1.natDegree ≤ (∑ q ∈ S, q.natDegree) - 1 := by
    simpa only [P1, Pj, hS1_eq] using
      natDegree_polyLPoly_le (χ ^ 1) S e ((∑ q ∈ S, q.natDegree) - 1)
  rw [← hP1_c1, show ((∑ q ∈ S, q.natDegree : ℝ) - 1) =
      (((∑ q ∈ S, q.natDegree) - 1 : ℕ) : ℝ) by rw [Nat.cast_sub hM_pos]; simp]
  refine norm_coeff_one_le_of_roots_bound (Real.sqrt_nonneg (Fintype.card F)) hP1_c0 hP1_deg
    fun ω _ hω_eval ↦ ?_
  obtain ⟨R, hR⟩ := hP1_dvd
  have hev : ((zetaPolynomial F K).map (Int.castRingHom ℂ) *
      ∏ Q ∈ Sinf, (1 - (X : ℂ[X]) ^ Q.degree)).eval ω⁻¹ = 0 := by
    rw [hR, eval_mul, hω_eval, zero_mul]
  rcases mul_eq_zero.mp (by rwa [eval_mul] at hev) with hLK0 | hinf0
  · have hnorm := norm_eq_inv_sqrt_of_aeval_zetaPolynomial_eq_zero hK hex
      (by rw [aeval_def, ← eval_map]; exact hLK0)
    rw [Nat.card_eq_fintype_card, norm_inv, inv_inj] at hnorm; exact hnorm.le
  · rw [eval_prod, prod_eq_zero_iff] at hinf0; obtain ⟨Q, hQ, hQ0⟩ := hinf0
    simp only [eval_sub, eval_one, eval_pow, eval_X, sub_eq_zero] at hQ0
    have h1 : ‖ω⁻¹‖ ^ Q.degree = 1 := by rw [← norm_pow, hQ0.symm, norm_one]
    have hnorm_inv : ‖ω⁻¹‖ = 1 := by
      by_contra hne; rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact (pow_lt_one₀ (norm_nonneg _) hlt (hS_pos Q hQ).ne').ne h1
      · exact (one_lt_pow₀ hgt (hS_pos Q hQ).ne').ne' h1
    rw [norm_inv, inv_eq_one] at hnorm_inv
    exact hnorm_inv ▸ Real.one_le_sqrt.mpr (by exact_mod_cast Fintype.card_pos)

/-- **Weil's character sum bound for general polynomials over an arbitrary finite field**:
for any finite field $F$, nontrivial multiplicative character $\chi : F \to \mathbb{C}$ of order
$d = \mathrm{orderOf}(\chi)$, and polynomial $f \in F[X]$ not of the form $C(c) \cdot g^d$ for
any $c \in F$ and $g \in F[X]$,
$\|\sum_{x \in F} \chi(f(x))\| \le (\mathrm{distinctRootCount}(f) - 1)\sqrt{|F|}$. -/
theorem norm_sum_mulChar_eval_le_distinctRootCount {χ : MulChar F ℂ} (hχ : χ ≠ 1) {f : F[X]}
    (hf : ¬ ∃ (c : F) (g : F[X]), f = C c * g ^ orderOf χ) :
    ‖∑ x : F, χ (f.eval x)‖ ≤ ((distinctRootCount f : ℝ) - 1) * Real.sqrt (Fintype.card F) := by
  classical
  set d := orderOf χ
  have hd_two : 2 ≤ d := by
    have := orderOf_mulChar_pos χ
    have : d ≠ 1 := fun h1 ↦ hχ (orderOf_eq_one_iff.mp h1); omega
  have hd_pos : 0 < d := by omega
  have hf_ne : f ≠ 0 := fun h0 ↦ hf ⟨0, 1, by simp [h0]⟩
  set S := (UniqueFactorizationMonoid.normalizedFactors f).toFinset
  let e : F[X] → ℕ := fun q ↦ (UniqueFactorizationMonoid.normalizedFactors f).count q
  have hS : ∀ q ∈ S, q.Monic ∧ Irreducible q := fun q hq ↦
    let h := (Polynomial.mem_normalizedFactors_iff hf_ne).mp (Multiset.mem_toFinset.mp hq)
    ⟨h.2.1, h.1⟩
  have hf_fac : f = C f.leadingCoeff * ∏ q ∈ S, q ^ (e q) := by
    conv_lhs => rw [eq_C_leadingCoeff_mul_prod_normalizedFactors hf_ne]
    rw [Finset.prod_multiset_count]
  rw [distinctRootCount_eq_sum_natDegree_normalizedFactors hf_ne,
    show ‖∑ x : F, χ (f.eval x)‖ = ‖∑ x : F, χ ((∏ q ∈ S, q ^ (e q)).eval x)‖ by
      rw [show (∑ x : F, χ (f.eval x)) =
          χ f.leadingCoeff * ∑ x : F, χ ((∏ q ∈ S, q ^ (e q)).eval x) by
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
  set h_poly : F[X] := ∏ q ∈ S₁, q ^ (e q % d)
  set k_poly : F[X] := ∏ q ∈ S, q ^ (e q / d)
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
  set bad : Finset F := univ.filter fun x ↦ k_poly.eval x = 0 ∧ h_poly.eval x ≠ 0
  have hdiff : ‖∑ x : F, χ ((∏ q ∈ S, q ^ (e q)).eval x)‖ ≤
      ‖∑ x : F, χ (h_poly.eval x)‖ + (bad.card : ℝ) := by
    have hsub : (∑ x : F, χ ((∏ q ∈ S, q ^ (e q)).eval x)) -
        (∑ x : F, χ (h_poly.eval x)) = ∑ x ∈ bad, (-χ (h_poly.eval x)) := by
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
    have hle1 : ‖(∑ x : F, χ ((∏ q ∈ S, q ^ (e q)).eval x)) -
        ∑ x : F, χ (h_poly.eval x)‖ ≤ (bad.card : ℝ) := by
      rw [hsub]; calc _ ≤ ∑ x ∈ bad, ‖-χ (h_poly.eval x)‖ := norm_sum_le _ _
        _ ≤ ∑ _x ∈ bad, (1 : ℝ) := sum_le_sum fun x hx ↦ by
            rw [norm_neg, norm_mulChar_apply_eq_one χ (mem_filter.mp hx).2.2]
        _ = (bad.card : ℝ) := by simp
    linarith [norm_sub_norm_le (∑ x : F, χ ((∏ q ∈ S, q ^ (e q)).eval x))
      (∑ x : F, χ (h_poly.eval x))]
  have hbad_le : bad.card ≤ ∑ q ∈ S₀, q.natDegree := by
    have hinj : ∀ x ∈ bad, (X - C x : F[X]) ∈ S₀ := fun x hx ↦ by
      obtain ⟨hk0, hhne⟩ := (mem_filter.mp hx).2; rw [eval_prod, prod_eq_zero_iff] at hk0
      obtain ⟨q, hqS, hq0⟩ := hk0; rw [eval_pow, pow_eq_zero_iff'] at hq0
      have hq_eq : q = X - C x := eq_of_monic_of_associated (hS q hqS).1 (monic_X_sub_C x)
        ((irreducible_X_sub_C x).associated_of_dvd (hS q hqS).2 (dvd_iff_isRoot.mpr hq0.1)).symm
      rw [← hq_eq]; refine mem_filter.mpr ⟨hqS, ?_⟩; by_contra hne0
      exact hhne (by
        rw [eval_prod]; exact prod_eq_zero (mem_filter.mpr ⟨hqS, hne0⟩)
          (by rw [eval_pow, hq0.1, zero_pow hne0]))
    calc bad.card = (bad.image fun x : F ↦ (X - C x : F[X])).card :=
          (card_image_of_injective bad fun _ _ heq ↦ by
            simpa using congrArg (fun g : F[X] ↦ g.coeff 0) heq).symm
      _ ≤ S₀.card := card_le_card (image_subset_iff.mpr hinj)
      _ = ∑ _q ∈ S₀, 1 := by simp
      _ ≤ ∑ q ∈ S₀, q.natDegree := sum_le_sum fun q hq ↦
          natDegree_pos_iff_degree_pos.mpr
            (degree_pos_of_irreducible (hS q (mem_filter.mp hq).1).2)
  set g₀ : ℕ := Nat.gcd d (S₁.gcd fun q ↦ e q % d)
  have hg₀_dvd_d : g₀ ∣ d := Nat.gcd_dvd_left _ _
  have hg₀_dvd_e : ∀ q ∈ S₁, g₀ ∣ e q % d := fun _ hq ↦ (Nat.gcd_dvd_right _ _).trans (gcd_dvd hq)
  have hg₀_pos : 0 < g₀ := Nat.pos_of_dvd_of_pos hg₀_dvd_d hd_pos
  have hg₀_lt : g₀ < d := by
    obtain ⟨q₀, hq₀⟩ := hS₁_ne
    exact (Nat.le_of_dvd (Nat.pos_of_ne_zero (mem_filter.mp hq₀).2)
      (hg₀_dvd_e q₀ hq₀)).trans_lt (Nat.mod_lt _ hd_pos)
  set χ' : MulChar F ℂ := χ ^ g₀
  have hord_χ' : orderOf χ' = d / g₀ := by
    rw [orderOf_pow' χ hg₀_pos.ne', Nat.gcd_eq_right hg₀_dvd_d]
  have hχ'_ne : χ' ≠ 1 := fun h1 ↦ by
    have hmul := Nat.mul_div_cancel' hg₀_dvd_d
    rw [← hord_χ', orderOf_eq_one_iff.mpr h1, mul_one] at hmul; omega
  let e' : F[X] → ℕ := fun q ↦ (e q % d) / g₀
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
  have hsum_red : ∑ x : F, χ (h_poly.eval x) =
      ∑ x : F, χ' ((∏ q ∈ S₁, q ^ (e' q)).eval x) := sum_congr rfl fun x _ ↦ by
    have hpow : h_poly = (∏ q ∈ S₁, q ^ (e' q)) ^ g₀ := by
      rw [← prod_pow]; exact prod_congr rfl fun q hq ↦ by
        rw [← pow_mul, mul_comm, Nat.mul_div_cancel' (hg₀_dvd_e q hq)]
    rw [hpow, eval_pow, map_pow, MulChar.pow_apply' χ hg₀_pos.ne']
  have hbound₁ :=
    norm_sum_mulChar_reduced_le hχ'_ne (fun q hq ↦ hS q (mem_filter.mp hq).1) he' hcop'
  rw [← hsum_red] at hbound₁
  have hsum_S : ∑ q ∈ S, q.natDegree = (∑ q ∈ S₁, q.natDegree) + ∑ q ∈ S₀, q.natDegree := by
    rw [← sum_filter_add_sum_filter_not S (fun q ↦ e q % d ≠ 0)]; congr 2; ext q; simp [S₀]
  have hbad_real : (bad.card : ℝ) ≤ (∑ q ∈ S₀, q.natDegree : ℝ) * Real.sqrt (Fintype.card F) :=
    (by exact_mod_cast hbad_le : (bad.card : ℝ) ≤ (∑ q ∈ S₀, q.natDegree : ℝ)).trans
      (le_mul_of_one_le_right (by positivity)
        (Real.one_le_sqrt.mpr (by exact_mod_cast Fintype.card_pos)))
  have hcast : ((∑ q ∈ S, q.natDegree : ℕ) : ℝ) =
      (∑ q ∈ S₁, q.natDegree : ℝ) + (∑ q ∈ S₀, q.natDegree : ℝ) := by rw [hsum_S]; push_cast; rfl
  rw [hcast]; linarith

/-- **Scalar-scaled form of Weil's character sum bound over an arbitrary finite field**: for
$a \neq 0$, a nontrivial character $\chi : F \to \mathbb{C}$, and $f \in F[X]$ not of the form
$C(c) \cdot g^{\mathrm{orderOf}(\chi)}$,
$\|\sum_{x \in F} \chi(a \cdot f(x))\| \le (\mathrm{distinctRootCount}(f) - 1)\sqrt{|F|}$. -/
theorem norm_sum_mulChar_C_mul_eval_le_distinctRootCount {χ : MulChar F ℂ} (hχ : χ ≠ 1) {a : F}
    (ha : a ≠ 0) {f : F[X]} (hf : ¬ ∃ (c : F) (g : F[X]), f = C c * g ^ orderOf χ) :
    ‖∑ x : F, χ (a * f.eval x)‖ ≤
      ((distinctRootCount f : ℝ) - 1) * Real.sqrt (Fintype.card F) := by
  have hca : ¬ ∃ (c : F) (g : F[X]), C a * f = C c * g ^ orderOf χ := by
    rintro ⟨c, g, hcg⟩; refine hf ⟨a⁻¹ * c, g, ?_⟩
    have hmul := congrArg (C a⁻¹ * ·) hcg
    rwa [← mul_assoc, ← map_mul, inv_mul_cancel₀ ha, map_one, one_mul, ← mul_assoc,
      ← map_mul] at hmul
  have hbound := norm_sum_mulChar_eval_le_distinctRootCount hχ hca
  rw [distinctRootCount_C_mul ha f] at hbound
  simpa only [eval_mul, eval_C] using hbound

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
    have h0 : a = 0 := not_ne_iff.mp fun hne ↦ ha (isUnit_iff_ne_zero.mpr hne)
    simp [h0, leg5]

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

/-- **Non-vacuity witness for `PaperLib.ExponentialSum.norm_sum_mulChar_eval_le_distinctRootCount`
on a non-split irreducible polynomial**: over $\mathbb{Z}/5\mathbb{Z}$, the Legendre character
$\chi$ of order $2$ and the irreducible polynomial $f = X^2 + 2$ satisfy all hypotheses of Weil's
bound with $\sum_{x \in \mathbb{F}_5} \chi(x^2 + 2) = -1$ and `distinctRootCount f = 2`. -/
private theorem nonvacuity_weil_poly_finite_field :
    let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
    ∃ χ : MulChar (ZMod 5) ℂ, χ ≠ 1 ∧ orderOf χ = 2 ∧
      (¬ ∃ (c : ZMod 5) (g : (ZMod 5)[X]), (X ^ 2 + C 2 : (ZMod 5)[X]) = C c * g ^ orderOf χ) ∧
      (∑ x : ZMod 5, χ ((X ^ 2 + C 2 : (ZMod 5)[X]).eval x)) = -1 ∧
      ‖∑ x : ZMod 5, χ ((X ^ 2 + C 2 : (ZMod 5)[X]).eval x)‖ ≤
        ((distinctRootCount (X ^ 2 + C 2 : (ZMod 5)[X]) : ℝ) - 1) *
          Real.sqrt (Fintype.card (ZMod 5)) := by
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
  refine ⟨leg5Char, leg5Char_ne_one, hord, hnsq, ?_,
    norm_sum_mulChar_eval_le_distinctRootCount (F := ZMod 5) leg5Char_ne_one hnsq⟩
  have hev : ∀ x : ZMod 5, (X ^ 2 + C 2 : (ZMod 5)[X]).eval x = x ^ 2 + 2 := fun x ↦ by
    simp
  simp_rw [hev]
  calc ∑ x : ZMod 5, leg5Char (x ^ 2 + 2)
      = ((∑ x : ZMod 5, leg5 (x ^ 2 + 2) : ℤ) : ℂ) := by
          push_cast; exact sum_congr rfl fun _ _ ↦ rfl
    _ = -1 := by rw [hsum5]; norm_num

/-- **Necessity of the non-$d$-th-power hypothesis in
`PaperLib.ExponentialSum.norm_sum_mulChar_eval_le_distinctRootCount`**: for the Legendre character
$\chi$ modulo $5$ (order $2$) and $f = X^2$, `distinctRootCount (X ^ 2) = 1`, giving RHS $0$,
whereas $\|\sum_{x \in \mathbb{F}_5} \chi(x^2)\| = 4 > 0$. -/
private theorem counterexample_square_poly_finite_field :
    let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
    ∃ χ : MulChar (ZMod 5) ℂ, χ ≠ 1 ∧
      distinctRootCount (X ^ 2 : (ZMod 5)[X]) = 1 ∧
      ((distinctRootCount (X ^ 2 : (ZMod 5)[X]) : ℝ) - 1) * Real.sqrt (Fintype.card (ZMod 5)) <
        ‖∑ x : ZMod 5, χ ((X ^ 2 : (ZMod 5)[X]).eval x)‖ := by
  classical
  intro _
  have hsum5 : ∑ x : ZMod 5, leg5 (x ^ 2) = 4 := by decide
  have hrc : distinctRootCount (X ^ 2 : (ZMod 5)[X]) = 1 := by
    let ι := algebraMap (ZMod 5) (AlgebraicClosure (ZMod 5))
    rw [distinctRootCount_def,
      show ((X ^ 2 : (ZMod 5)[X]).map ι).roots.toFinset = {0} by ext α; simp, card_singleton]
  have hev : ∀ x : ZMod 5, (X ^ 2 : (ZMod 5)[X]).eval x = x ^ 2 := fun x ↦ by simp
  have hval : ∑ x : ZMod 5, leg5Char ((X ^ 2 : (ZMod 5)[X]).eval x) = 4 := by
    simp_rw [hev]
    calc _ = ((∑ x : ZMod 5, leg5 (x ^ 2) : ℤ) : ℂ) := by
            push_cast; exact sum_congr rfl fun _ _ ↦ rfl
      _ = 4 := by rw [hsum5]; norm_num
  refine ⟨leg5Char, leg5Char_ne_one, hrc, ?_⟩; rw [hrc, hval]; norm_num

end Witnesses

end PaperLib.ExponentialSum
