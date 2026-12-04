module

/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

public import PaperLib.FieldTheory.Galois.BertiniNoether
public import PaperLib.NumberTheory.ClassFieldHecke.FunctionFieldChebotarev

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.FieldTheory.Galois.Basic
import Mathlib.FieldTheory.SeparableDegree
import Mathlib.GroupTheory.GroupAction.Basic
import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.RingTheory.Polynomial.Content
import TauCeti.FieldTheory.FunctionField.Basic
import TauCeti.FieldTheory.FunctionField.ConstantField
import TauCeti.FieldTheory.FunctionField.Different.Basic
import TauCeti.FieldTheory.FunctionField.Different.Derivative
import TauCeti.FieldTheory.FunctionField.Different.Tame
import TauCeti.FieldTheory.FunctionField.Divisor.Principal
import TauCeti.FieldTheory.FunctionField.Divisor.ProductFormula
import TauCeti.FieldTheory.FunctionField.Place.Extension.Basic
import TauCeti.FieldTheory.FunctionField.Place.Extension.Existence
import TauCeti.FieldTheory.FunctionField.Place.Extension.Inertia
import TauCeti.FieldTheory.FunctionField.Place.Extension.Unramified
import TauCeti.FieldTheory.FunctionField.Place.RatFunc.Basic
import TauCeti.FieldTheory.FunctionField.Place.RatFunc.Order
import TauCeti.FieldTheory.FunctionField.RiemannRoch.Equiv
import TauCeti.FieldTheory.FunctionField.RiemannRoch.Genus
import TauCeti.FieldTheory.FunctionField.RiemannRoch.RatFunc

/-!
# Uniform Function-Field Reduction Bounds and Rootless-Fiber Chebotarev Density

This module establishes the uniform-in-`q` function-field estimates needed to apply the explicit
effective function-field Chebotarev theorem
(`TauCeti.FunctionField.effective_chebotarev_functionField_explicit`) to the modulo-`p` reductions
of a fixed integral bivariate Galois cover:

1. **Uniform genus bound (`PaperLib.genus_adjoinRoot_le_of_monic`)**: for a monic bivariate
   polynomial `g : (k[X])[X]` of `Y`-degree `N ≥ 1` and `X`-degree `≤ M` whose generic rational
   function polynomial `g_K = bivariateToRatFunc g` is irreducible over `RatFunc k`, the function
   field `E = AdjoinRoot g_K` satisfies `genus k E ≤ M * N ^ 2`.
2. **Uniform branch-place bound (`PaperLib.ncard_branchPlaces_adjoinRoot_le`)**: given a Bézout
   identity `A * g + B * g' = C Δ` in `(k[X])[X]` with `Δ ≠ 0`, `g_K` is separable over
   `RatFunc k` and `(Place.branchPlaces k (AdjoinRoot g_K)).ncard ≤ Δ.natDegree + 1`.
3. **Jordan's derangement lemma (`PaperLib.exists_gal_no_fixed_point_of_transitive`)**: every
   finite group acting transitively on a finite set of cardinality `≥ 2` contains a
   fixed-point-free element.
4. **Rootless-fiber lower bound over `𝔽_q` (`PaperLib.card_rootless_mod_p_ge`)**: for a geometric
   Galois cover `L = AdjoinRoot g_K / RatFunc Fq` and a monic irreducible separable polynomial
   `h : (Fq[X])[X]` of degree `≥ 2` splitting in `L`, the number of `a : Fq` for which
   `h(a, Y) ∈ Fq[Y]` has no root in `Fq` is at least `q / N - C(M, N, deg Δ_g, deg Δ_h) √q`.

## Main results

* `PaperLib.genus_adjoinRoot_le_of_monic`
* `PaperLib.genus_algebraicClosure_eq_of_isIntegrallyClosedIn`
* `PaperLib.genus_algebraicClosure_adjoinRoot_le_of_monic`
* `PaperLib.separable_bivariateToRatFunc_of_bezout`
* `PaperLib.ncard_branchPlaces_adjoinRoot_le`
* `PaperLib.exists_gal_no_fixed_point_of_transitive`
* `PaperLib.card_rootless_mod_p_ge`

Corresponds 1-to-1
(`\label{sec:mrc-modp-reduction-chebotarev}`).

## References

* H. Stichtenoth (2009), *Algebraic Function Fields and Codes*, 2nd ed., GTM 254, Springer,
  Sections I.4 and III.5 (DOI: `10.1007/978-3-642-00353-0`).
* C. Jordan (1872), "Recherches sur les substitutions", *J. Math. Pures Appl.* (2) **17**,
  351–367.
* S. D. Cohen (1981), "The Distribution of Galois Groups and Hilbert's Irreducibility Theorem",
  *Proc. London Math. Soc.* (3) **43**, no. 2, 227–250 (DOI: `10.1112/plms/s3-43.2.227`).
* J.-P. Serre (1997), *Lectures on the Mordell–Weil Theorem*, 3rd ed., Vieweg, Ch. 9 & Ch. 13
  (DOI: `10.1007/978-3-663-10632-6`).
-/

public section

open Finset Polynomial TauCeti
open scoped BigOperators IntermediateField

namespace PaperLib

/-! ### 1. Pole-order and uniform genus bounds for `AdjoinRoot (bivariateToRatFunc g)` -/

section UniformGenusBound

private lemma valuation_sum_lt {E : Type*} [Field E] {Γ : Type*}
    [LinearOrderedCommGroupWithZero Γ] (v : Valuation E Γ) {ι : Type*} (s : Finset ι)
    (f : ι → E) {b : Γ} (hb : 0 < b) (h : ∀ i ∈ s, v (f i) < b) :
    v (∑ i ∈ s, f i) < b := by
  classical
  induction s using Finset.induction with
  | empty => simpa [map_zero] using hb
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact lt_of_le_of_lt (v.map_add _ _) (max_lt (h a (Finset.mem_insert_self a s))
      (ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi)))

private lemma ord_bivariate_coeff_ge {k : Type*} [Field k] {E : Type*} [Field E]
    [Algebra k E] [Algebra (RatFunc k) E] [IsScalarTower k (RatFunc k) E]
    [Algebra.IsIntegral (RatFunc k) E]
    (Q : Place k E) {c : k[X]} {M : ℕ} (hc_deg : c.natDegree ≤ M) :
    (M : ℤ) * min (Q.ord (algebraMap (RatFunc k) E RatFunc.X)) 0 ≤
      Q.ord (algebraMap (RatFunc k) E (algebraMap k[X] (RatFunc k) c)) := by
  rcases eq_or_ne c 0 with rfl | _hc0
  · simp only [map_zero, Q.ord_zero]
    exact mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg M) (min_le_right _ _)
  set P := Q.restrict k (RatFunc k)
  have hQ_c : Q.ord (algebraMap (RatFunc k) E (algebraMap k[X] (RatFunc k) c)) =
      (Place.ramificationIdx (RatFunc k) Q : ℤ) * P.ord (algebraMap k[X] (RatFunc k) c) :=
    Place.ord_algebraMap_restrict k (RatFunc k) Q _
  have hQ_X : Q.ord (algebraMap (RatFunc k) E RatFunc.X) =
      (Place.ramificationIdx (RatFunc k) Q : ℤ) * P.ord RatFunc.X :=
    Place.ord_algebraMap_restrict k (RatFunc k) Q RatFunc.X
  have he_nonneg : (0 : ℤ) ≤ (Place.ramificationIdx (RatFunc k) Q : ℤ) :=
    Nat.cast_nonneg _
  rw [hQ_c, hQ_X]
  rcases Place.eq_infty_or_exists_eq_adicOfIrreducible P with hP | ⟨q, hq, hP⟩
  · rw [hP, Place.ord_infty, Place.ord_infty, RatFunc.intDegree_polynomial, RatFunc.intDegree_X]
    have hdeg_le : (c.natDegree : ℤ) ≤ M := Int.ofNat_le.mpr hc_deg
    have hmin_le : min ((Place.ramificationIdx (RatFunc k) Q : ℤ) * (-1)) 0 =
        (Place.ramificationIdx (RatFunc k) Q : ℤ) * (-1) :=
      min_eq_left (by nlinarith)
    rw [hmin_le]
    nlinarith
  · rw [hP, Place.ord_adicOfIrreducible_algebraMap hq]
    have h1 : (0 : ℤ) ≤ (Place.ramificationIdx (RatFunc k) Q : ℤ) *
        (multiplicity q c : ℤ) := mul_nonneg he_nonneg (Nat.cast_nonneg _)
    have h2 : (M : ℤ) * min ((Place.ramificationIdx (RatFunc k) Q : ℤ) *
        (Place.adicOfIrreducible hq).ord RatFunc.X) 0 ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg M) (min_le_right _ _)
    exact h2.trans h1

private lemma ord_root_ge_of_monic_bivariate {k : Type*} [Field k] {E : Type*} [Field E]
    [Algebra k E] [Algebra (RatFunc k) E] [IsScalarTower k (RatFunc k) E]
    [Algebra.IsIntegral (RatFunc k) E]
    (Q : Place k E) {g : (k[X])[X]} (hg : g.Monic) {M : ℕ}
    (hM : ∀ j, (g.coeff j).natDegree ≤ M)
    {y : E} (hy : Polynomial.aeval y (bivariateToRatFunc g) = 0) :
    (M : ℤ) * min (Q.ord (algebraMap (RatFunc k) E RatFunc.X)) 0 ≤ Q.ord y := by
  by_cases hy0 : y = 0
  · rw [hy0, Q.ord_zero]
    exact mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg M) (min_le_right _ _)
  by_contra hlt
  push Not at hlt
  have hQ_neg : Q.ord y < 0 :=
    hlt.trans_le (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg M) (min_le_right _ _))
  set N := g.natDegree
  have hgK_monic : (bivariateToRatFunc g).Monic := bivariateToRatFunc_monic hg
  have hgK_deg : (bivariateToRatFunc g).natDegree = N := natDegree_bivariateToRatFunc hg
  have hsum : y ^ N + ∑ j ∈ Finset.range N,
      algebraMap (RatFunc k) E (algebraMap k[X] (RatFunc k) (g.coeff j)) * y ^ j = 0 := by
    have h1 := hy
    rw [Polynomial.aeval_def, Polynomial.eval₂_eq_sum_range, hgK_deg, Finset.sum_range_succ,
      ← hgK_deg, hgK_monic.coeff_natDegree, map_one, one_mul, add_comm, hgK_deg] at h1
    simpa [bivariateToRatFunc_def] using h1
  have hpow_eq : y ^ N = -(∑ j ∈ Finset.range N,
      algebraMap (RatFunc k) E (algebraMap k[X] (RatFunc k) (g.coeff j)) * y ^ j) :=
    eq_neg_of_add_eq_zero_left hsum
  have hterm_lt : ∀ j ∈ Finset.range N,
      Q.valuation (algebraMap (RatFunc k) E (algebraMap k[X] (RatFunc k) (g.coeff j)) * y ^ j) <
        Q.valuation (y ^ N) := by
    intro j hj
    have hj_lt : j < N := Finset.mem_range.mp hj
    by_cases hc0 : g.coeff j = 0
    · rw [hc0, map_zero, map_zero, zero_mul, map_zero]
      exact zero_lt_iff.mpr ((map_ne_zero Q.valuation).mpr (pow_ne_zero N hy0))
    · have hcE : algebraMap (RatFunc k) E (algebraMap k[X] (RatFunc k) (g.coeff j)) ≠ 0 := by
        intro h0
        have h1 : algebraMap k[X] (RatFunc k) (g.coeff j) = 0 :=
          FaithfulSMul.algebraMap_injective (RatFunc k) E (by simpa using h0)
        exact hc0 (FaithfulSMul.algebraMap_injective k[X] (RatFunc k) (by simpa using h1))
      have hterm_ne :
          algebraMap (RatFunc k) E (algebraMap k[X] (RatFunc k) (g.coeff j)) * y ^ j ≠ 0 :=
        mul_ne_zero hcE (pow_ne_zero j hy0)
      have hord_c := ord_bivariate_coeff_ge Q (hM j)
      have hord_term : Q.ord (y ^ N) <
          Q.ord (algebraMap (RatFunc k) E (algebraMap k[X] (RatFunc k) (g.coeff j)) * y ^ j) := by
        rw [Q.ord_pow, Q.ord_mul hcE (pow_ne_zero j hy0), Q.ord_pow]
        have hj1 : ((j : ℤ) + 1) ≤ (N : ℤ) := by exact_mod_cast hj_lt
        nlinarith
      rw [Q.valuation_eq_exp_neg_ord hterm_ne, Q.valuation_eq_exp_neg_ord (pow_ne_zero N hy0)]
      exact WithZero.exp_lt_exp.mpr (neg_lt_neg hord_term)
  have hval_sum_lt : Q.valuation (∑ j ∈ Finset.range N,
      algebraMap (RatFunc k) E (algebraMap k[X] (RatFunc k) (g.coeff j)) * y ^ j) <
      Q.valuation (y ^ N) := by
    have hne : Q.valuation (y ^ N) ≠ 0 := (map_ne_zero Q.valuation).mpr (pow_ne_zero N hy0)
    have hpos : (0 : WithZero (Multiplicative ℤ)) < Q.valuation (y ^ N) := zero_lt_iff.mpr hne
    exact valuation_sum_lt Q.valuation _ _ hpos hterm_lt
  rw [← Valuation.map_neg Q.valuation, ← hpow_eq] at hval_sum_lt
  exact lt_irrefl _ hval_sum_lt

private lemma genus_le_of_ladder {k F : Type*} [Field k] [Field F] [Algebra k F]
    (hF : IsFunctionField k F) {B C : Divisor k F} {n : ℕ}
    (hn : 1 ≤ n) (hdegB : Divisor.degree B = n) (hC : 0 ≤ C)
    (hladder : ∀ l : ℕ, n * (l + 1) ≤ Divisor.dim (l • B + C))
    {c : ℕ} (hc : Divisor.degree C + 1 - (n : ℤ) ≤ (c : ℤ)) :
    genus k F ≤ c := by
  have hn' : (1 : ℤ) ≤ n := by exact_mod_cast hn
  have hdeg : ∀ l : ℕ, Divisor.degree (l • B) = (l : ℤ) * n := fun l ↦ by
    rw [map_nsmul, hdegB, nsmul_eq_mul]
  have hlow : ∀ l : ℕ, (n : ℤ) * (l + 1) - Divisor.degree C ≤ Divisor.dim (l • B) := by
    intro l
    have hmono := Divisor.dim_le_dim_add_degree_sub hF
      (le_add_of_nonneg_right hC : l • B ≤ l • B + C)
    have hgrow : ((n : ℤ) * (l + 1)) ≤ (Divisor.dim (l • B + C) : ℤ) := by
      exact_mod_cast hladder l
    rw [Divisor.degree_add, hdeg l] at hmono
    linarith
  refine genus_le fun A ↦ ?_
  obtain ⟨l, hlge⟩ : ∃ l : ℕ, Divisor.degree C + Divisor.degree A⁺ ≤ (l : ℤ) :=
    ⟨(Divisor.degree C + Divisor.degree A⁺).toNat, Int.self_le_toNat _⟩
  have hposA : (0 : Divisor k F) ≤ A⁺ := posPart_nonneg A
  have hdrop := Divisor.dim_le_dim_add_degree_sub hF (sub_le_self (l • B) hposA)
  rw [Divisor.degree_sub, hdeg l] at hdrop
  have hbig : (l : ℤ) + 1 ≤ (n : ℤ) * (l + 1) :=
    le_mul_of_one_le_left (by positivity) hn'
  have hpos : 1 ≤ Divisor.dim (l • B - A⁺) := by
    have h : (1 : ℤ) ≤ Divisor.dim (l • B - A⁺) := by linarith [hlow l]
    exact_mod_cast h
  have hne : riemannRochSpace (l • B - A) ≠ ⊥ :=
    (Divisor.one_le_dim_iff_riemannRochSpace_ne_bot hF _).mp
      (hpos.trans (Divisor.dim_mono hF (sub_le_sub_left (le_posPart A) (l • B))))
  have hfinal := Divisor.dim_sub_degree_le_of_riemannRochSpace_ne_bot hF hne
  rw [hdeg l] at hfinal
  linarith [hlow l]

private lemma adjoin_algebraMap_X_eq_range {k : Type*} [Field k] {E : Type*} [Field E]
    [Algebra k E] [Algebra (RatFunc k) E] [IsScalarTower k (RatFunc k) E] :
    (k⟮algebraMap (RatFunc k) E RatFunc.X⟯ : IntermediateField k E) =
      (IsScalarTower.toAlgHom k (RatFunc k) E).fieldRange := by
  have hmap : (IntermediateField.adjoin k ({RatFunc.X} : Set (RatFunc k))).map
      (IsScalarTower.toAlgHom k (RatFunc k) E) =
      k⟮algebraMap (RatFunc k) E RatFunc.X⟯ := by
    rw [IntermediateField.adjoin_map, Set.image_singleton]
    rfl
  rw [← hmap, RatFunc.adjoin_X]
  ext z
  simp

private lemma transcendental_algebraMap_X {k : Type*} [Field k] {E : Type*} [Field E]
    [Algebra k E] [Algebra (RatFunc k) E] [IsScalarTower k (RatFunc k) E] :
    Transcendental k (algebraMap (RatFunc k) E RatFunc.X) := by
  intro ⟨p, hp0, hpe⟩
  apply RatFunc.transcendental_X (K := k)
  refine ⟨p, hp0, ?_⟩
  apply FaithfulSMul.algebraMap_injective (RatFunc k) E
  have hhom :
      (IsScalarTower.toAlgHom k (RatFunc k) E) (Polynomial.aeval (RatFunc.X : RatFunc k) p) =
      Polynomial.aeval (algebraMap (RatFunc k) E RatFunc.X) p :=
    (Polynomial.aeval_algHom_apply (IsScalarTower.toAlgHom k (RatFunc k) E) RatFunc.X p).symm
  rw [map_zero]
  exact hhom.trans hpe

private lemma finrank_adjoin_X_eq_finrank_ratFunc {k : Type*} [Field k] {E : Type*} [Field E]
    [Algebra k E] [Algebra (RatFunc k) E] [IsScalarTower k (RatFunc k) E] :
    Module.finrank k⟮algebraMap (RatFunc k) E RatFunc.X⟯ E = Module.finrank (RatFunc k) E := by
  let e : RatFunc k ≃ₐ[k] k⟮algebraMap (RatFunc k) E RatFunc.X⟯ :=
    (AlgEquiv.ofInjectiveField (IsScalarTower.toAlgHom k (RatFunc k) E)).trans
      (IntermediateField.equivOfEq adjoin_algebraMap_X_eq_range.symm)
  let σ : RatFunc k ≃+* k⟮algebraMap (RatFunc k) E RatFunc.X⟯ := e.toRingEquiv
  have hsmul : ∀ (r : RatFunc k) (x : E),
      (AddEquiv.refl E) (r • x) = σ r • (AddEquiv.refl E) x := fun r x ↦ by
    change r • x = (e r : E) * x
    rw [Algebra.smul_def]
    rfl
  have hrank := lift_rank_eq_of_equiv_equiv σ (AddEquiv.refl E) σ.bijective hsmul
  simpa only [Module.finrank, Cardinal.toNat_lift] using (congrArg Cardinal.toNat hrank).symm

/-- **Uniform genus bound for monic bivariate covers**: if `g : (k[X])[X]` is monic of degree
`N ≥ 1` with `X`-degree `≤ M`, and `g_K = bivariateToRatFunc g` is irreducible over `RatFunc k`,
then `E = AdjoinRoot g_K` has genus `≤ M * N ^ 2`. -/
theorem genus_adjoinRoot_le_of_monic {k : Type*} [Field k] {g : (k[X])[X]}
    (hg : g.Monic) (hdeg : 1 ≤ g.natDegree) {M : ℕ} (hM : ∀ j, (g.coeff j).natDegree ≤ M)
    (hirr : Irreducible (bivariateToRatFunc g)) :
    let _ : Fact (Irreducible (bivariateToRatFunc g)) := ⟨hirr⟩
    genus k (AdjoinRoot (bivariateToRatFunc g)) ≤ M * g.natDegree ^ 2 := by
  classical
  dsimp only
  let _ : Fact (Irreducible (bivariateToRatFunc g)) := ⟨hirr⟩
  let gK : (RatFunc k)[X] := bivariateToRatFunc g
  let E := AdjoinRoot gK
  have hgK_ne : gK ≠ 0 := hirr.ne_zero
  have hgK_deg : gK.natDegree = g.natDegree := natDegree_bivariateToRatFunc hg
  let pb : PowerBasis (RatFunc k) E := AdjoinRoot.powerBasis hgK_ne
  have hfinE : FiniteDimensional (RatFunc k) E := pb.finite
  have hE : IsFunctionField k E := (IsFunctionField.ratFunc k).finite_extension
  set N := g.natDegree
  set y : E := AdjoinRoot.root gK
  set x : E := algebraMap (RatFunc k) E RatFunc.X
  have hx_trans : Transcendental k x := transcendental_algebraMap_X
  have hx0 : x ≠ 0 := hx_trans.ne_zero
  have hfinrank_E : Module.finrank (RatFunc k) E = N := by
    rw [pb.finrank, AdjoinRoot.powerBasis_dim, hgK_deg]
  have hfinrank_x : Module.finrank k⟮x⟯ E = N :=
    finrank_adjoin_X_eq_finrank_ratFunc.trans hfinrank_E
  by_cases hy0 : y = 0
  · have hgK_X : gK = X := by
      have hdvd : X ∣ gK := by
        have h0 : aeval (0 : E) gK = 0 := by
          conv_lhs => rw [← hy0]
          change aeval (AdjoinRoot.root gK) gK = 0
          rw [AdjoinRoot.aeval_eq, AdjoinRoot.mk_self]
        have hcoeff0 : gK.coeff 0 = 0 := by
          apply FaithfulSMul.algebraMap_injective (RatFunc k) E
          simpa [Polynomial.aeval_def, Polynomial.eval₂_at_zero] using h0
        exact Polynomial.X_dvd_iff.mpr hcoeff0
      have hdeg_le : gK.natDegree ≤ (X : (RatFunc k)[X]).natDegree := by
        obtain ⟨q, hq⟩ := hdvd
        rcases hirr.isUnit_or_isUnit hq with hu | hu
        · exact absurd hu Polynomial.irreducible_X.not_isUnit
        · have hq0 : q.natDegree = 0 := Polynomial.natDegree_eq_zero_of_isUnit hu
          have hqne : q ≠ 0 := hu.ne_zero
          rw [hq, Polynomial.natDegree_mul Polynomial.X_ne_zero hqne, hq0, add_zero]
      exact Polynomial.eq_of_monic_of_dvd_of_natDegree_le Polynomial.monic_X
        (bivariateToRatFunc_monic hg) hdvd hdeg_le
    have hN1 : N = 1 := by rw [← hgK_deg, hgK_X, Polynomial.natDegree_X]
    have hE_rf : E ≃ₐ[k] RatFunc k :=
      (AlgEquiv.ofBijective (IsScalarTower.toAlgHom k (RatFunc k) E)
        ⟨(IsScalarTower.toAlgHom k (RatFunc k) E).injective, by
          intro z
          have htop : (IsScalarTower.toAlgHom k (RatFunc k) E).fieldRange = ⊤ := by
            rw [← adjoin_algebraMap_X_eq_range]
            have hdim : Module.finrank k⟮x⟯ E = 1 := hfinrank_x.trans hN1
            exact IntermediateField.finrank_eq_one_iff_eq_top.mp hdim
          have hz : z ∈ (IsScalarTower.toAlgHom k (RatFunc k) E).fieldRange := htop ▸ trivial
          exact hz⟩).symm
    have hg0 : genus k E = 0 := by
      rw [genus_eq_of_ringEquiv (RingEquiv.refl k) hE_rf.symm.toRingEquiv
        (fun c ↦ hE_rf.symm.commutes c), genus_ratFunc]
    change genus k E ≤ M * N ^ 2
    rw [hg0]
    exact Nat.zero_le _
  set xu : Eˣ := Units.mk0 x hx0
  set B : Divisor k E := Divisor.poles hE xu
  have hdegB : Divisor.degree B = (N : ℤ) := by
    have h := Divisor.degree_poles hE xu hx_trans
    simpa only [B, xu, Units.val_mk0] using h.trans (congrArg Nat.cast hfinrank_x)
  set C : Divisor k E := (N * M) • B
  have hC_nonneg : 0 ≤ C := nsmul_nonneg (Divisor.poles_nonneg hE xu) (N * M)
  have hdegC : Divisor.degree C = (N : ℤ) * (M : ℤ) * (N : ℤ) := by
    simp only [C, map_nsmul, hdegB, nsmul_eq_mul, Nat.cast_mul]
  let c : Fin N → Eˣ := fun j ↦ Units.mk0 (y ^ (j : ℕ)) (pow_ne_zero _ hy0)
  have hc_poles : ∀ j : Fin N, Divisor.poles hE (c j) ≤ C := by
    intro j P
    change (Divisor.poles hE (c j)).coeff P ≤ C.coeff P
    have hy_ord := ord_root_ge_of_monic_bivariate P hg hM (y := y)
      (by rw [AdjoinRoot.aeval_eq, AdjoinRoot.mk_self])
    rw [Divisor.coeff_poles]
    have hC_coeff : C.coeff P = (N * M : ℤ) * (-P.ord x ⊔ 0) := by
      change ((N * M) • B).coeff P = _
      rw [AlgebraicGeometry.WeilDivisor.coeff, Finsupp.smul_apply, nsmul_eq_mul]
      change ((N * M : ℕ) : ℤ) * B.coeff P = _
      rw [Divisor.coeff_poles]
      simp [xu]
    rw [hC_coeff]
    have hord_pow : P.ord (c j : E) = (j : ℤ) * P.ord y := by
      simp [c, P.ord_pow]
    rw [hord_pow]
    have hmin : -(min (P.ord x) 0) = (-P.ord x ⊔ 0) := by omega
    have hy_neg : -P.ord y ≤ (M : ℤ) * (-P.ord x ⊔ 0) := by
      rw [← hmin]
      linarith
    have h1 : -((j : ℤ) * P.ord y) ≤ (j : ℤ) * ((M : ℤ) * (-P.ord x ⊔ 0)) := by
      have hj0 : (0 : ℤ) ≤ (j : ℤ) := Nat.cast_nonneg _
      nlinarith
    have h2 : (j : ℤ) * ((M : ℤ) * (-P.ord x ⊔ 0)) ≤ (N * M : ℤ) * (-P.ord x ⊔ 0) := by
      have hjN : (j : ℤ) ≤ (N : ℤ) := Int.ofNat_le.mpr j.isLt.le
      have hnn : 0 ≤ (M : ℤ) * (-P.ord x ⊔ 0) :=
        mul_nonneg (Nat.cast_nonneg M) (le_max_right _ _)
      nlinarith
    exact max_le (h1.trans h2) (mul_nonneg (by positivity) (le_max_right _ _))
  have hc_li : LinearIndependent k⟮x⟯ (fun j : Fin N ↦ (c j : E)) := by
    rw [linearIndependent_iff']
    intro s w hsw i hi
    have heq_range : ∀ j : Fin N, ∃ r : RatFunc k, algebraMap (RatFunc k) E r = (w j : E) := by
      intro j
      have hmem : (w j : E) ∈ (IsScalarTower.toAlgHom k (RatFunc k) E).fieldRange :=
        adjoin_algebraMap_X_eq_range (k := k) (E := E) ▸ (w j).2
      exact hmem
    choose r hr using heq_range
    have hpb_li : LinearIndependent (RatFunc k) (fun j : Fin N ↦ y ^ (j : ℕ)) := by
      have hbasis := pb.basis.linearIndependent
      let eFin : Fin N ≃ Fin pb.dim := finCongr (by rw [AdjoinRoot.powerBasis_dim, hgK_deg])
      have hcomp := hbasis.comp eFin eFin.injective
      have hfun : (⇑pb.basis ∘ ⇑eFin) = (fun j : Fin N ↦ y ^ (j : ℕ)) :=
        funext fun j ↦ by simp [pb, AdjoinRoot.powerBasis_gen, eFin, y]
      rwa [hfun] at hcomp
    have hsum0 : ∑ j ∈ s, r j • y ^ (j : ℕ) = 0 := by
      convert hsw using 1
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Algebra.smul_def, hr j]
      rfl
    have hri0 : r i = 0 := (linearIndependent_iff'.mp hpb_li) s r hsum0 i hi
    apply Subtype.ext
    rw [← hr i, hri0, map_zero]
    rfl
  have hladder : ∀ l : ℕ, N * (l + 1) ≤ Divisor.dim (l • B + C) := fun l ↦ by
    have h := Divisor.card_mul_succ_le_dim_nsmul_poles_add hE xu hx_trans c hc_li hc_poles l
    simpa only [Fintype.card_fin] using h
  refine genus_le_of_ladder hE hdeg hdegB hC_nonneg hladder ?_
  rw [hdegC]
  have hN1 : (1 : ℤ) ≤ (N : ℤ) := by exact_mod_cast hdeg
  push_cast
  nlinarith

/-- For a geometric extension (`IsIntegrallyClosedIn k E`), the genus of `E` over its exact
constant field `algebraicClosure k E` equals `genus k E`. -/
theorem genus_algebraicClosure_eq_of_isIntegrallyClosedIn {k E : Type*} [Field k] [Field E]
    [Algebra k E] (hgeom : IsIntegrallyClosedIn k E) :
    genus (algebraicClosure k E) E = genus k E := by
  have hbot : algebraicClosure k E = ⊥ :=
    algebraicClosure_eq_bot_iff_isIntegrallyClosedIn.mpr hgeom
  let e : k ≃ₐ[k] algebraicClosure k E :=
    (IntermediateField.botEquiv k E).symm.trans (IntermediateField.equivOfEq hbot.symm)
  exact genus_eq_of_ringEquiv e.toRingEquiv (RingEquiv.refl E) fun c ↦ by
    change algebraMap k E c = (e c : E)
    have : e c = algebraMap k (algebraicClosure k E) c := e.commutes c
    rw [this]
    rfl

/-- Uniform genus bound over the exact constant field `algebraicClosure k E` for a geometric
monic bivariate cover `E = AdjoinRoot (bivariateToRatFunc g)`. -/
theorem genus_algebraicClosure_adjoinRoot_le_of_monic {k : Type*} [Field k] {g : (k[X])[X]}
    (hg : g.Monic) (hdeg : 1 ≤ g.natDegree) {M : ℕ} (hM : ∀ j, (g.coeff j).natDegree ≤ M)
    (hirr : Irreducible (bivariateToRatFunc g))
    (hgeom :
      let _ : Fact (Irreducible (bivariateToRatFunc g)) := ⟨hirr⟩
      IsIntegrallyClosedIn k (AdjoinRoot (bivariateToRatFunc g))) :
    let _ : Fact (Irreducible (bivariateToRatFunc g)) := ⟨hirr⟩
    genus (algebraicClosure k (AdjoinRoot (bivariateToRatFunc g)))
      (AdjoinRoot (bivariateToRatFunc g)) ≤ M * g.natDegree ^ 2 := by
  dsimp only
  let _ : Fact (Irreducible (bivariateToRatFunc g)) := ⟨hirr⟩
  rw [genus_algebraicClosure_eq_of_isIntegrallyClosedIn hgeom]
  exact genus_adjoinRoot_le_of_monic hg hdeg hM hirr

end UniformGenusBound

/-! ### 2. Separability and uniform branch-place bound from a bivariate Bézout identity -/

section UniformBranchBound

/-- A bivariate Bézout identity `A * g + B * derivative g = C Δ` with `Δ ≠ 0` implies that
`bivariateToRatFunc g` is separable over `RatFunc k`. -/
theorem separable_bivariateToRatFunc_of_bezout {k : Type*} [Field k] {g A B : (k[X])[X]}
    {Δ : k[X]} (hΔ : Δ ≠ 0) (hbez : A * g + B * derivative g = C Δ) :
    (bivariateToRatFunc g).Separable := by
  let φ : k[X] →+* RatFunc k := algebraMap k[X] (RatFunc k)
  have hΔK : φ Δ ≠ 0 := by
    intro h0
    exact hΔ (FaithfulSMul.algebraMap_injective k[X] (RatFunc k) (by simpa [φ] using h0))
  have hmap : bivariateToRatFunc A * bivariateToRatFunc g +
      bivariateToRatFunc B * derivative (bivariateToRatFunc g) = C (φ Δ) := by
    have h1 := congrArg (Polynomial.map φ) hbez
    simpa [bivariateToRatFunc_def, φ, Polynomial.map_add, Polynomial.map_mul,
      Polynomial.derivative_map, Polynomial.map_C] using h1
  refine ⟨C (φ Δ)⁻¹ * bivariateToRatFunc A, C (φ Δ)⁻¹ * bivariateToRatFunc B, ?_⟩
  calc (C (φ Δ)⁻¹ * bivariateToRatFunc A) * bivariateToRatFunc g +
        (C (φ Δ)⁻¹ * bivariateToRatFunc B) * derivative (bivariateToRatFunc g)
      = C (φ Δ)⁻¹ * (bivariateToRatFunc A * bivariateToRatFunc g +
          bivariateToRatFunc B * derivative (bivariateToRatFunc g)) := by ring
    _ = C (φ Δ)⁻¹ * C (φ Δ) := by rw [hmap]
    _ = 1 := by rw [← map_mul, inv_mul_cancel₀ hΔK, map_one]

private lemma card_monic_irreducible_divisors_le_natDegree {k : Type*} [Field k]
    {Δ : k[X]} (hΔ : Δ ≠ 0) :
    ({q : k[X] | q.Monic ∧ Irreducible q ∧ q ∣ Δ}).Finite ∧
      ({q : k[X] | q.Monic ∧ Irreducible q ∧ q ∣ Δ}).ncard ≤ Δ.natDegree := by
  classical
  let s : Finset k[X] := (UniqueFactorizationMonoid.normalizedFactors Δ).toFinset
  have hsub : {q : k[X] | q.Monic ∧ Irreducible q ∧ q ∣ Δ} ⊆ (s : Set k[X]) := by
    intro q ⟨hqm, hqirr, hqdvd⟩
    rw [Finset.mem_coe, Multiset.mem_toFinset]
    obtain ⟨r, hr_mem, hr_assoc⟩ :=
      UniqueFactorizationMonoid.exists_mem_normalizedFactors_of_dvd hΔ hqirr hqdvd
    have hr_norm : normalize r = r :=
      UniqueFactorizationMonoid.normalize_normalized_factor r hr_mem
    have hq_norm : normalize q = q := hqm.normalize_eq_self
    have hqr : q = r := by
      rw [← hq_norm, ← hr_norm]
      exact normalize_eq_normalize_iff_associated.mpr hr_assoc
    rwa [hqr]
  have hfin : ({q : k[X] | q.Monic ∧ Irreducible q ∧ q ∣ Δ}).Finite :=
    s.finite_toSet.subset hsub
  refine ⟨hfin, ?_⟩
  have hle1 : ({q : k[X] | q.Monic ∧ Irreducible q ∧ q ∣ Δ}).ncard ≤ s.card := by
    simpa [Set.ncard_coe_finset] using Set.ncard_le_ncard hsub s.finite_toSet
  have hle2 : s.card ≤ (UniqueFactorizationMonoid.normalizedFactors Δ).card :=
    Multiset.toFinset_card_le _
  have hcard_le_deg : (UniqueFactorizationMonoid.normalizedFactors Δ).card ≤ Δ.natDegree := by
    have hprod_assoc := UniqueFactorizationMonoid.prod_normalizedFactors hΔ
    have hprod_ne : (UniqueFactorizationMonoid.normalizedFactors Δ).prod ≠ 0 :=
      Multiset.prod_ne_zero fun h0 ↦
        (UniqueFactorizationMonoid.irreducible_of_normalized_factor 0 h0).ne_zero rfl
    have hdeg_eq :
        (UniqueFactorizationMonoid.normalizedFactors Δ).prod.natDegree = Δ.natDegree := by
      obtain ⟨u, hu⟩ := hprod_assoc
      have hu0 : (u : k[X]).natDegree = 0 := Polynomial.natDegree_eq_zero_of_isUnit u.isUnit
      conv_rhs => rw [← hu]
      rw [Polynomial.natDegree_mul hprod_ne u.ne_zero, hu0, add_zero]
    rw [← hdeg_eq, Polynomial.natDegree_multiset_prod _
      (fun h0 ↦ (UniqueFactorizationMonoid.irreducible_of_normalized_factor 0 h0).ne_zero rfl)]
    have hcard_sum : ∀ m : Multiset k[X],
        (∀ q ∈ m, 1 ≤ q.natDegree) → m.card ≤ (m.map Polynomial.natDegree).sum := fun m ↦ by
      refine Multiset.induction_on m (by simp) fun a s ih h ↦ ?_
      have ha : 1 ≤ a.natDegree := h a (Multiset.mem_cons_self a s)
      have hs := ih fun q hq ↦ h q (Multiset.mem_cons_of_mem hq)
      simp only [Multiset.card_cons, Multiset.map_cons, Multiset.sum_cons]
      omega
    exact hcard_sum _ fun q hq ↦
      (UniqueFactorizationMonoid.irreducible_of_normalized_factor q hq).natDegree_pos
  exact hle1.trans (hle2.trans hcard_le_deg)

/-- **Uniform branch-place bound**: given `g, A, B : (k[X])[X]` and `Δ : k[X]` with `g.Monic`,
`Irreducible (bivariateToRatFunc g)`, `Δ ≠ 0`, and `A * g + B * derivative g = C Δ`, the
extension `AdjoinRoot (bivariateToRatFunc g) / RatFunc k` has at most `Δ.natDegree + 1` branch
places. -/
theorem ncard_branchPlaces_adjoinRoot_le {k : Type*} [Field k] {g A B : (k[X])[X]}
    {Δ : k[X]} (hg : g.Monic) (hirr : Irreducible (bivariateToRatFunc g))
    (hΔ : Δ ≠ 0) (hbez : A * g + B * derivative g = C Δ) :
    let _ : Fact (Irreducible (bivariateToRatFunc g)) := ⟨hirr⟩
    let _ : FiniteDimensional (RatFunc k) (AdjoinRoot (bivariateToRatFunc g)) :=
      (AdjoinRoot.powerBasis hirr.ne_zero).finite
    (Place.branchPlaces (k := k) (F := RatFunc k) k
      (AdjoinRoot (bivariateToRatFunc g))).ncard ≤ Δ.natDegree + 1 := by
  classical
  dsimp only
  let _ : Fact (Irreducible (bivariateToRatFunc g)) := ⟨hirr⟩
  let gK : (RatFunc k)[X] := bivariateToRatFunc g
  let E := AdjoinRoot gK
  have hgK_ne : gK ≠ 0 := hirr.ne_zero
  have hgK_sep : gK.Separable := separable_bivariateToRatFunc_of_bezout hΔ hbez
  let _ : FiniteDimensional (RatFunc k) E := (AdjoinRoot.powerBasis hgK_ne).finite
  have hsepE : Algebra.IsSeparable (RatFunc k) E := by
    have hy_sep : IsSeparable (RatFunc k) (AdjoinRoot.root gK) := by
      have hmin : minpoly (RatFunc k) (AdjoinRoot.root gK) = gK :=
        (minpoly.eq_of_irreducible_of_monic hirr
          (by rw [AdjoinRoot.aeval_eq, AdjoinRoot.mk_self]) (bivariateToRatFunc_monic hg)).symm
      rwa [IsSeparable, hmin]
    have htop : (RatFunc k)⟮AdjoinRoot.root gK⟯ = ⊤ := by
      rw [eq_top_iff]
      intro z _
      rw [← IntermediateField.mem_toSubalgebra,
        IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic
          (Algebra.IsAlgebraic.isAlgebraic _),
        AdjoinRoot.adjoinRoot_eq_top]
      trivial
    have _ : Algebra.IsSeparable (RatFunc k) ↥(RatFunc k)⟮AdjoinRoot.root gK⟯ :=
      (IntermediateField.isSeparable_adjoin_simple_iff_isSeparable (F := RatFunc k) (E := E)).mpr
        hy_sep
    let eTop : ↥(RatFunc k)⟮AdjoinRoot.root gK⟯ ≃ₐ[RatFunc k] E :=
      (IntermediateField.equivOfEq htop).trans IntermediateField.topEquiv
    refine ⟨fun z ↦ ?_⟩
    have hz := eTop.isSeparable_iff.mpr
      (Algebra.IsSeparable.isSeparable (RatFunc k) (eTop.symm z))
    simpa using hz
  have hE : IsFunctionField k E := (IsFunctionField.ratFunc k).finite_extension
  set y : E := AdjoinRoot.root gK
  have hgen : (RatFunc k)⟮y⟯ = ⊤ := by
    rw [eq_top_iff]
    intro z _
    rw [← IntermediateField.mem_toSubalgebra,
      IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic
        (Algebra.IsAlgebraic.isAlgebraic _),
      AdjoinRoot.adjoinRoot_eq_top]
    trivial
  let M : ℕ := (Finset.range (g.natDegree + 1)).sup (fun j ↦ (g.coeff j).natDegree)
  have hM : ∀ j, (g.coeff j).natDegree ≤ M := fun j ↦ by
    by_cases hj : j < g.natDegree + 1
    · exact Finset.le_sup (f := fun j ↦ (g.coeff j).natDegree) (Finset.mem_range.mpr hj)
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), Polynomial.natDegree_zero]
      exact Nat.zero_le _
  let badFin : Set (Place k (RatFunc k)) :=
    (fun q : {q : k[X] // q.Monic ∧ Irreducible q ∧ q ∣ Δ} ↦
      Place.adicOfIrreducible q.2.2.1) '' Set.univ
  have hbad_sub : Place.branchPlaces (k := k) (F := RatFunc k) k E ⊆
      insert (Place.infty k) badFin := by
    intro P hP
    rw [Place.mem_branchPlaces_iff] at hP
    by_cases hPinf : P = Place.infty k
    · exact Set.mem_insert_iff.mpr (Or.inl hPinf)
    · right
      rcases Place.eq_infty_or_exists_eq_adicOfIrreducible P with hinf | ⟨q₀, hq₀, hPq⟩
      · exact absurd hinf hPinf
      let q : k[X] := C q₀.leadingCoeff⁻¹ * q₀
      have hq_unit : IsUnit (C q₀.leadingCoeff⁻¹ : k[X]) :=
        Polynomial.isUnit_C.mpr
          (inv_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hq₀.ne_zero)).isUnit
      have hq_assoc : Associated q₀ q :=
        ⟨hq_unit.unit, by simp [q, mul_comm]⟩
      have hqm : q.Monic := by
        rw [Polynomial.Monic, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C,
          inv_mul_cancel₀ (Polynomial.leadingCoeff_ne_zero.mpr hq₀.ne_zero)]
      have hqirr : Irreducible q := hq_assoc.irreducible hq₀
      have hPq' : P = Place.adicOfIrreducible hqirr := by
        rw [hPq]
        exact (Place.adicOfIrreducible_eq_adicOfIrreducible_iff hq₀ hqirr).mpr hq_assoc
      have hqdvd : q ∣ Δ := by
        by_contra hndvd
        apply hP
        rw [Place.isUnramified_iff]
        refine ⟨Place.restrict_surjective_of_finiteDimensional (IsFunctionField.ratFunc k) hE P,
          fun Q hQP ↦ ?_⟩
        have hpoly_int : ∀ c : k[X], algebraMap k[X] (RatFunc k) c ∈ P.integers := fun c ↦ by
          rw [P.mem_integers_iff_ord_nonneg, hPq', Place.ord_adicOfIrreducible_algebraMap hqirr]
          exact Nat.cast_nonneg _
        have hcoeff_int : ∀ i, gK.coeff i ∈ (Q.restrict k (RatFunc k)).integers := fun i ↦ by
          rw [hQP]
          simpa [gK, bivariateToRatFunc_def] using hpoly_int (g.coeff i)
        have hQX_nonneg : 0 ≤ Q.ord (algebraMap (RatFunc k) E RatFunc.X) := by
          rw [Place.ord_algebraMap_restrict k (RatFunc k) Q, hQP, hPq', ← RatFunc.algebraMap_X,
            Place.ord_adicOfIrreducible_algebraMap hqirr]
          exact mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
        have hy_int : y ∈ Q.integers := by
          rw [Q.mem_integers_iff_ord_nonneg]
          have h1 := ord_root_ge_of_monic_bivariate Q hg hM (y := y)
            (by rw [AdjoinRoot.aeval_eq, AdjoinRoot.mk_self])
          have hmin0 : min (Q.ord (algebraMap (RatFunc k) E RatFunc.X)) 0 = 0 :=
            min_eq_right hQX_nonneg
          rw [hmin0, mul_zero] at h1
          exact h1
        have haeval_int : ∀ H : (k[X])[X],
            Polynomial.aeval y (bivariateToRatFunc H) ∈ Q.integers := fun H ↦ by
          rw [Polynomial.aeval_def, Polynomial.eval₂_eq_sum_range]
          refine Subring.sum_mem Q.integers.toSubring fun i _ ↦ ?_
          refine Subring.mul_mem Q.integers.toSubring ?_
            (Subring.pow_mem Q.integers.toSubring hy_int i)
          have hci : algebraMap k[X] (RatFunc k) (H.coeff i) ∈
              (Q.restrict k (RatFunc k)).integers := hQP ▸ hpoly_int (H.coeff i)
          rw [bivariateToRatFunc_def, Polynomial.coeff_map]
          exact (Place.mem_integers_restrict_iff k (RatFunc k) Q _).mp hci
        have hB_int : Polynomial.aeval y (bivariateToRatFunc B) ∈ Q.integers := haeval_int B
        have hg'_int : Polynomial.aeval y (derivative gK) ∈ Q.integers := by
          have hder : derivative gK = bivariateToRatFunc (derivative g) := by
            rw [bivariateToRatFunc_def, show gK = g.map (algebraMap k[X] (RatFunc k)) from
              bivariateToRatFunc_def g, Polynomial.derivative_map]
          rw [hder]
          exact haeval_int (derivative g)
        have hprod_eq : Polynomial.aeval y (bivariateToRatFunc B) *
            Polynomial.aeval y (derivative gK) =
            algebraMap (RatFunc k) E (algebraMap k[X] (RatFunc k) Δ) := by
          have h1 := congrArg (fun H : (k[X])[X] ↦ Polynomial.aeval y (bivariateToRatFunc H)) hbez
          have hy0 : Polynomial.aeval y gK = 0 := by
            rw [AdjoinRoot.aeval_eq, AdjoinRoot.mk_self]
          have hder : bivariateToRatFunc (derivative g) = derivative gK := by
            rw [bivariateToRatFunc_def, show gK = g.map (algebraMap k[X] (RatFunc k)) from
              bivariateToRatFunc_def g, Polynomial.derivative_map]
          have hC : bivariateToRatFunc (C Δ) = C (algebraMap k[X] (RatFunc k) Δ) := by
            rw [bivariateToRatFunc_def, Polynomial.map_C]
          simp only [bivariateToRatFunc_def, Polynomial.map_add, Polynomial.map_mul,
            map_add, map_mul] at h1
          rw [← bivariateToRatFunc_def g, show bivariateToRatFunc g = gK from rfl, hy0, mul_zero,
            zero_add, ← bivariateToRatFunc_def B, ← bivariateToRatFunc_def (derivative g), hder,
            ← bivariateToRatFunc_def (C Δ), hC, Polynomial.aeval_C] at h1
          exact h1
        have hPΔ_ord : P.ord (algebraMap k[X] (RatFunc k) Δ) = 0 := by
          rw [hPq', Place.ord_adicOfIrreducible_algebraMap hqirr, Nat.cast_eq_zero,
            multiplicity_eq_zero_of_not_dvd hndvd]
        have hΔK_ne : algebraMap k[X] (RatFunc k) Δ ≠ 0 := fun h0 ↦
          hΔ (FaithfulSMul.algebraMap_injective k[X] (RatFunc k) (by simpa using h0))
        have hPΔ_val : P.valuation (algebraMap k[X] (RatFunc k) Δ) = 1 := by
          rw [P.valuation_eq_exp_neg_ord hΔK_ne, hPΔ_ord, neg_zero, WithZero.exp_zero]
        have hQΔ_val :
            Q.valuation (algebraMap (RatFunc k) E (algebraMap k[X] (RatFunc k) Δ)) = 1 := by
          rw [Place.valuation_algebraMap_restrict k (RatFunc k) Q, hQP, hPΔ_val, one_pow]
        have hB_le : Q.valuation (Polynomial.aeval y (bivariateToRatFunc B)) ≤ 1 :=
          Q.mem_integers_iff.mp hB_int
        have hg'_le : Q.valuation (Polynomial.aeval y (derivative gK)) ≤ 1 :=
          Q.mem_integers_iff.mp hg'_int
        have hg'_val : Q.valuation (Polynomial.aeval y (derivative gK)) = 1 := by
          have hmul : Q.valuation (Polynomial.aeval y (bivariateToRatFunc B)) *
              Q.valuation (Polynomial.aeval y (derivative gK)) = 1 := by
            rw [← map_mul, hprod_eq, hQΔ_val]
          exact le_antisymm hg'_le (by
            by_contra hlt
            push Not at hlt
            have hlt1 : Q.valuation (Polynomial.aeval y (bivariateToRatFunc B)) *
                Q.valuation (Polynomial.aeval y (derivative gK)) < 1 := by
              calc Q.valuation (Polynomial.aeval y (bivariateToRatFunc B)) *
                    Q.valuation (Polynomial.aeval y (derivative gK))
                  ≤ 1 * Q.valuation (Polynomial.aeval y (derivative gK)) :=
                    mul_le_mul_of_nonneg_right hB_le zero_le
                _ = Q.valuation (Polynomial.aeval y (derivative gK)) := one_mul _
                _ < 1 := hlt
            exact (ne_of_lt hlt1) hmul)
        have hdiff0 : Place.differentExponent k (RatFunc k) Q = 0 :=
          Place.differentExponent_eq_zero_of_valuation_aeval_derivative_eq_one k (RatFunc k)
            hgen (bivariateToRatFunc_monic hg) hcoeff_int
            (by rw [AdjoinRoot.aeval_eq, AdjoinRoot.mk_self]) hg'_val
        exact (Place.ramificationIdx_eq_one_and_isSeparable_iff_isUnramifiedAt k (RatFunc k) Q).mpr
          ((Place.differentExponent_eq_zero_iff k (RatFunc k) Q).mp hdiff0)
      exact ⟨⟨q, hqm, hqirr, hqdvd⟩, Set.mem_univ _, hPq'.symm⟩
  obtain ⟨hdiv_fin, hdiv_card⟩ := card_monic_irreducible_divisors_le_natDegree hΔ
  have hbad_fin : badFin.Finite := by
    have _ : Finite {q : k[X] // q.Monic ∧ Irreducible q ∧ q ∣ Δ} := hdiv_fin.to_subtype
    exact Set.finite_univ.image _
  have hbad_card : badFin.ncard ≤ Δ.natDegree := by
    have _ : Finite {q : k[X] // q.Monic ∧ Irreducible q ∧ q ∣ Δ} := hdiv_fin.to_subtype
    calc badFin.ncard
        ≤ (Set.univ : Set {q : k[X] // q.Monic ∧ Irreducible q ∧ q ∣ Δ}).ncard :=
          Set.ncard_image_le Set.finite_univ
      _ = ({q : k[X] | q.Monic ∧ Irreducible q ∧ q ∣ Δ}).ncard := by
          rw [Set.ncard_univ]
          exact Nat.card_coe_set_eq {q : k[X] | q.Monic ∧ Irreducible q ∧ q ∣ Δ}
      _ ≤ Δ.natDegree := hdiv_card
  calc (Place.branchPlaces (k := k) (F := RatFunc k) k E).ncard
      ≤ (insert (Place.infty k) badFin).ncard :=
        Set.ncard_le_ncard hbad_sub (hbad_fin.insert _)
    _ ≤ badFin.ncard + 1 := Set.ncard_insert_le _ _
    _ ≤ Δ.natDegree + 1 := Nat.add_le_add_right hbad_card 1

end UniformBranchBound

/-! ### 3. Jordan's derangement lemma for transitive finite group actions -/

section JordanLemma

/-- **Jordan's derangement lemma**: if a finite group `G` acts transitively on a finite set `X`
of cardinality at least `2`, then there exists `σ : G` with no fixed point in `X`. -/
theorem exists_gal_no_fixed_point_of_transitive {G X : Type*} [Group G] [Finite G]
    [Finite X] [MulAction G X] [MulAction.IsPretransitive G X] (hcard : 2 ≤ Nat.card X) :
    ∃ σ : G, ∀ x : X, σ • x ≠ x := by
  classical
  let _ : Fintype G := Fintype.ofFinite G
  let _ : Fintype X := Fintype.ofFinite X
  have hX2 : 2 ≤ Fintype.card X := by simpa [Nat.card_eq_fintype_card] using hcard
  have hXpos : 0 < Fintype.card X := by omega
  have hGpos : 0 < Fintype.card G := Fintype.card_pos
  by_contra hall
  push Not at hall
  have hsum_gt : Fintype.card G <
      ∑ σ : G, (Finset.univ.filter fun x : X ↦ σ • x = x).card := by
    have hsplit : ∑ σ : G, (Finset.univ.filter fun x : X ↦ σ • x = x).card =
        (Finset.univ.filter fun x : X ↦ (1 : G) • x = x).card +
          ∑ σ ∈ Finset.univ.erase (1 : G),
            (Finset.univ.filter fun x : X ↦ σ • x = x).card := by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (1 : G))]
    have h1 : (Finset.univ.filter fun x : X ↦ (1 : G) • x = x).card = Fintype.card X := by
      have : (Finset.univ.filter fun x : X ↦ (1 : G) • x = x) = Finset.univ := by
        ext x; simp
      rw [this, Finset.card_univ]
    have hrest : (Finset.univ.erase (1 : G)).card ≤
        ∑ σ ∈ Finset.univ.erase (1 : G),
          (Finset.univ.filter fun x : X ↦ σ • x = x).card := by
      calc (Finset.univ.erase (1 : G)).card
          = ∑ _σ ∈ Finset.univ.erase (1 : G), 1 := by simp
        _ ≤ ∑ σ ∈ Finset.univ.erase (1 : G),
              (Finset.univ.filter fun x : X ↦ σ • x = x).card := by
            refine Finset.sum_le_sum fun σ _ ↦ ?_
            obtain ⟨x, hx⟩ := hall σ
            exact Finset.card_pos.mpr ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ x, hx⟩⟩
    have herase : (Finset.univ.erase (1 : G)).card = Fintype.card G - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
    omega
  have hswap : ∑ σ : G, (Finset.univ.filter fun x : X ↦ σ • x = x).card =
      ∑ x : X, (Finset.univ.filter fun σ : G ↦ σ • x = x).card := by
    simp only [Finset.card_filter]
    exact Finset.sum_comm
  have hstab : ∀ x : X,
      Fintype.card X * (Finset.univ.filter fun σ : G ↦ σ • x = x).card = Fintype.card G := by
    intro x
    have horb : (MulAction.orbit G x) = Set.univ := Set.eq_univ_of_forall fun y ↦ by
      obtain ⟨g, rfl⟩ := MulAction.exists_smul_eq G x y
      exact MulAction.mem_orbit x g
    have hcard_orb : Fintype.card (MulAction.orbit G x) = Fintype.card X := by
      have h1 : Fintype.card (MulAction.orbit G x) = Fintype.card (Set.univ : Set X) :=
        Fintype.card_congr (Equiv.subtypeEquivRight fun y ↦ by rw [horb])
      simpa using h1
    have hcard_stab : Fintype.card (MulAction.stabilizer G x) =
        (Finset.univ.filter fun σ : G ↦ σ • x = x).card := by
      rw [← Fintype.card_coe]
      refine Fintype.card_congr
        { toFun := fun g ↦ ⟨g.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, g.2⟩⟩
          invFun := fun g ↦ ⟨g.1, (Finset.mem_filter.mp g.2).2⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl }
    have hos := MulAction.card_orbit_mul_card_stabilizer_eq_card_group G x
    rwa [hcard_orb, hcard_stab] at hos
  have hmul_sum : Fintype.card X *
      ∑ x : X, (Finset.univ.filter fun σ : G ↦ σ • x = x).card =
      Fintype.card X * Fintype.card G := by
    rw [Finset.mul_sum]
    calc ∑ x : X, Fintype.card X * (Finset.univ.filter fun σ : G ↦ σ • x = x).card
        = ∑ _x : X, Fintype.card G := Finset.sum_congr rfl fun x _ ↦ hstab x
      _ = Fintype.card X * Fintype.card G := by simp
  have hsum_eq :
      ∑ x : X, (Finset.univ.filter fun σ : G ↦ σ • x = x).card = Fintype.card G :=
    Nat.eq_of_mul_eq_mul_left hXpos hmul_sum
  omega

end JordanLemma

/-! ### 4. Rootless-fiber lower bound mod `q` via explicit function-field Chebotarev -/

section RootlessFiberDensity

private lemma eval_residue_of_adicOfIrreducible_X_sub_C {Fq : Type*} [Field Fq]
    {L : Type*} [Field L] [Algebra Fq L] [Algebra (RatFunc Fq) L]
    [IsScalarTower Fq (RatFunc Fq) L] [Algebra.IsIntegral (RatFunc Fq) L]
    {a : Fq} {Q : Place Fq L}
    (hQ : Q.restrict Fq (RatFunc Fq) = Place.adicOfIrreducible (irreducible_X_sub_C a))
    (c : Fq[X])
    (hc : algebraMap (RatFunc Fq) L (algebraMap Fq[X] (RatFunc Fq) c) ∈ Q.integers) :
    IsLocalRing.residue Q.integers ⟨_, hc⟩ =
      algebraMap Fq Q.ResidueField (c.eval a) := by
  let P := Place.adicOfIrreducible (irreducible_X_sub_C a)
  have hpoly_P : ∀ p : Fq[X], algebraMap Fq[X] (RatFunc Fq) p ∈ P.integers := fun p ↦ by
    rw [P.mem_integers_iff_ord_nonneg, Place.ord_adicOfIrreducible_algebraMap]
    exact Nat.cast_nonneg _
  have hpoly_Q : ∀ p : Fq[X],
      algebraMap (RatFunc Fq) L (algebraMap Fq[X] (RatFunc Fq) p) ∈ Q.integers := fun p ↦
    (Place.mem_integers_restrict_iff Fq (RatFunc Fq) Q _).mp (hQ.symm ▸ hpoly_P p)
  have hstep : ∀ p : Fq[X],
      IsLocalRing.residue Q.integers
        ⟨algebraMap (RatFunc Fq) L (algebraMap Fq[X] (RatFunc Fq) p), hpoly_Q p⟩ =
        algebraMap Fq Q.ResidueField (p.eval a) := by
    intro p
    induction p using Polynomial.induction_on' with
    | add p₁ p₂ hp₁ hp₂ =>
      have hsub : (⟨algebraMap (RatFunc Fq) L (algebraMap Fq[X] (RatFunc Fq) (p₁ + p₂)),
          hpoly_Q (p₁ + p₂)⟩ : Q.integers) =
          ⟨algebraMap (RatFunc Fq) L (algebraMap Fq[X] (RatFunc Fq) p₁), hpoly_Q p₁⟩ +
          ⟨algebraMap (RatFunc Fq) L (algebraMap Fq[X] (RatFunc Fq) p₂), hpoly_Q p₂⟩ := by
        ext; simp
      rw [hsub, map_add, hp₁, hp₂, Polynomial.eval_add, map_add]
    | monomial n r =>
      have hC_eq : IsLocalRing.residue Q.integers
          ⟨algebraMap (RatFunc Fq) L (algebraMap Fq[X] (RatFunc Fq) (C r)), hpoly_Q (C r)⟩ =
          algebraMap Fq Q.ResidueField r := by
        have hsub : (⟨algebraMap (RatFunc Fq) L (algebraMap Fq[X] (RatFunc Fq) (C r)),
            hpoly_Q (C r)⟩ : Q.integers) = algebraMap Fq Q.integers r := by
          ext
          change algebraMap (RatFunc Fq) L (algebraMap Fq[X] (RatFunc Fq) (C r)) =
            algebraMap Fq L r
          rw [RatFunc.algebraMap_C, ← RatFunc.algebraMap_eq_C,
            ← IsScalarTower.algebraMap_apply Fq (RatFunc Fq) L]
        rw [hsub]
        rfl
      have hX_eq : IsLocalRing.residue Q.integers
          ⟨algebraMap (RatFunc Fq) L (algebraMap Fq[X] (RatFunc Fq) X), hpoly_Q X⟩ =
          algebraMap Fq Q.ResidueField a := by
        rw [← sub_eq_zero]
        have hA : (algebraMap Fq Q.ResidueField a) =
            IsLocalRing.residue Q.integers (algebraMap Fq Q.integers a) := rfl
        rw [hA, ← map_sub, Q.residue_eq_zero_iff_valuation_lt_one]
        have hval_sub : ((⟨algebraMap (RatFunc Fq) L (algebraMap Fq[X] (RatFunc Fq) X),
            hpoly_Q X⟩ - algebraMap Fq Q.integers a : Q.integers) : L) =
            algebraMap (RatFunc Fq) L (algebraMap Fq[X] (RatFunc Fq) (X - C a)) := by
          change algebraMap (RatFunc Fq) L (algebraMap Fq[X] (RatFunc Fq) X) - algebraMap Fq L a = _
          rw [IsScalarTower.algebraMap_apply Fq (RatFunc Fq) L, RatFunc.algebraMap_eq_C,
            ← RatFunc.algebraMap_C, ← map_sub, ← map_sub]
        rw [hval_sub, Place.valuation_algebraMap_restrict Fq (RatFunc Fq) Q, hQ]
        have hlt1 : P.valuation (algebraMap Fq[X] (RatFunc Fq) (X - C a)) < 1 := by
          have hne : algebraMap Fq[X] (RatFunc Fq) (X - C a) ≠ 0 := by
            intro h0
            have h1 : X - C a = 0 :=
              FaithfulSMul.algebraMap_injective Fq[X] (RatFunc Fq) (h0.trans (map_zero _).symm)
            exact Polynomial.X_sub_C_ne_zero a h1
          rw [P.valuation_eq_exp_neg_ord hne, ← WithZero.exp_zero, WithZero.exp_lt_exp]
          have hord1 : P.ord (algebraMap Fq[X] (RatFunc Fq) (X - C a)) = 1 := by
            simp [P, RatFunc.algebraMap_X, RatFunc.algebraMap_C]
          omega
        exact pow_lt_one₀ zero_le hlt1 (Place.ramificationIdx_pos (RatFunc Fq) Q).ne'
      have hmon : (⟨algebraMap (RatFunc Fq) L (algebraMap Fq[X] (RatFunc Fq) (monomial n r)),
          hpoly_Q (monomial n r)⟩ : Q.integers) =
          ⟨algebraMap (RatFunc Fq) L (algebraMap Fq[X] (RatFunc Fq) (C r)), hpoly_Q (C r)⟩ *
          (⟨algebraMap (RatFunc Fq) L (algebraMap Fq[X] (RatFunc Fq) X), hpoly_Q X⟩) ^ n := by
        ext
        simp [← Polynomial.C_mul_X_pow_eq_monomial]
      rw [hmon, map_mul, map_pow, hC_eq, hX_eq, Polynomial.eval_monomial, map_mul, map_pow]
  exact hstep c

private lemma no_root_of_artin_symbol_derangement {Fq : Type*} [Field Fq] [Fintype Fq]
    {L : Type*} [Field L] [Algebra Fq L] [Algebra (RatFunc Fq) L]
    [IsScalarTower Fq (RatFunc Fq) L] [FiniteDimensional (RatFunc Fq) L]
    {h A_h B_h : (Fq[X])[X]} {Δ_h : Fq[X]} (hh : h.Monic)
    (hbez : A_h * h + B_h * derivative h = C Δ_h)
    (hsplits : ((bivariateToRatFunc h).map (algebraMap (RatFunc Fq) L)).Splits)
    {τ : L ≃ₐ[RatFunc Fq] L}
    (hder : ∀ α : L, Polynomial.aeval α (bivariateToRatFunc h) = 0 → τ α ≠ α)
    {a : Fq} (hΔa : Δ_h.eval a ≠ 0)
    (hart : TauCeti.FunctionField.HasUnramifiedPlaceArtinSymbol Fq (RatFunc Fq) L
      (Place.adicOfIrreducible (irreducible_X_sub_C a)) τ) :
    ∀ r : Fq, (h.map (Polynomial.evalRingHom a)).eval r ≠ 0 := by
  classical
  obtain ⟨_, Q, hQ, hτ_dec, hfrob⟩ := hart
  set P := Place.adicOfIrreducible (irreducible_X_sub_C a)
  set hK : (RatFunc Fq)[X] := bivariateToRatFunc h
  set hL : L[X] := hK.map (algebraMap (RatFunc Fq) L)
  have hhL_monic : hL.Monic := (bivariateToRatFunc_monic hh).map _
  have hprod_L : hL = (hL.roots.map fun α ↦ X - C α).prod :=
    hsplits.eq_prod_roots_of_monic hhL_monic
  let M : ℕ := (Finset.range (h.natDegree + 1)).sup (fun j ↦ (h.coeff j).natDegree)
  have hM : ∀ j, (h.coeff j).natDegree ≤ M := fun j ↦ by
    by_cases hj : j < h.natDegree + 1
    · exact Finset.le_sup (f := fun j ↦ (h.coeff j).natDegree) (Finset.mem_range.mpr hj)
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), Polynomial.natDegree_zero]
      exact Nat.zero_le _
  have hQX_nonneg : 0 ≤ Q.ord (algebraMap (RatFunc Fq) L RatFunc.X) := by
    rw [Place.ord_algebraMap_restrict Fq (RatFunc Fq) Q, hQ, ← RatFunc.algebraMap_X,
      Place.ord_adicOfIrreducible_algebraMap]
    exact mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hroot_int : ∀ α ∈ hL.roots, α ∈ Q.integers := fun α hα ↦ by
    have hae : Polynomial.aeval α hK = 0 := by
      have hr := (Polynomial.mem_roots hhL_monic.ne_zero).mp hα
      simpa [hL, Polynomial.aeval_def, Polynomial.eval_map] using hr
    rw [Q.mem_integers_iff_ord_nonneg]
    have h1 := ord_root_ge_of_monic_bivariate Q hh hM hae
    rwa [min_eq_right hQX_nonneg, mul_zero] at h1
  let liftRoot : {α : L // α ∈ hL.roots} → Q.integers :=
    fun α ↦ ⟨α.1, hroot_int α.1 α.2⟩
  let hInt : Q.integers[X] := (hL.roots.attach.map fun α ↦ X - C (liftRoot α)).prod
  have hInt_map_L : hInt.map (algebraMap Q.integers L) = hL := by
    rw [hprod_L]
    simp only [hInt, Polynomial.map_multiset_prod, Multiset.map_map]
    congr 1
    have h1 : Multiset.map
        (Polynomial.map (algebraMap Q.integers L) ∘ fun α : {α : L // α ∈ hL.roots} ↦
          X - C (liftRoot α)) hL.roots.attach =
        Multiset.map ((fun α : L ↦ X - C α) ∘ Subtype.val) hL.roots.attach := by
      refine Multiset.map_congr rfl fun α _ ↦ ?_
      simp [liftRoot]
    rw [h1, ← Multiset.map_map, Multiset.attach_map_val]
  let ha : Fq[X] := h.map (Polynomial.evalRingHom a)
  have hInt_res : hInt.map (IsLocalRing.residue Q.integers) =
      ha.map (algebraMap Fq Q.ResidueField) := by
    apply AddMonoidAlgebra.ext
    apply Finsupp.ext
    intro j
    rw [Polynomial.coeff_map, Polynomial.coeff_map, Polynomial.coeff_map]
    have hcoeff_eq : (algebraMap Q.integers L) (hInt.coeff j) =
        algebraMap (RatFunc Fq) L (algebraMap Fq[X] (RatFunc Fq) (h.coeff j)) := by
      have h1 := congrArg (fun p : L[X] ↦ p.coeff j) hInt_map_L
      simpa [hL, hK, bivariateToRatFunc_def] using h1
    have hmem :
        algebraMap (RatFunc Fq) L (algebraMap Fq[X] (RatFunc Fq) (h.coeff j)) ∈ Q.integers :=
      hcoeff_eq ▸ (hInt.coeff j).2
    have hsub : hInt.coeff j = ⟨_, hmem⟩ := Subtype.ext hcoeff_eq
    rw [hsub, eval_residue_of_adicOfIrreducible_X_sub_C hQ (h.coeff j) hmem]
    simp [Polynomial.coe_evalRingHom]
  have hres_prod : ha.map (algebraMap Fq Q.ResidueField) =
      (hL.roots.attach.map fun α ↦
        X - C (IsLocalRing.residue Q.integers (liftRoot α))).prod := by
    rw [← hInt_res]
    simp only [hInt, Polynomial.map_multiset_prod, Multiset.map_map]
    congr 1
    refine Multiset.map_congr rfl fun α _ ↦ ?_
    simp
  intro r hr
  have hbar_root :
      (ha.map (algebraMap Fq Q.ResidueField)).eval (algebraMap Fq Q.ResidueField r) = 0 := by
    rw [Polynomial.eval_map, Polynomial.eval₂_at_apply, hr, map_zero]
  have hbar_mem : (0 : Q.ResidueField) ∈
      (hL.roots.attach.map fun α ↦
        (X - C (IsLocalRing.residue Q.integers (liftRoot α))).eval
          (algebraMap Fq Q.ResidueField r)) := by
    rw [hres_prod, Polynomial.eval_multiset_prod, Multiset.prod_eq_zero_iff,
      Multiset.map_map] at hbar_root
    exact hbar_root
  obtain ⟨α, _, hα_eval⟩ := Multiset.mem_map.mp hbar_mem
  have hres_α : IsLocalRing.residue Q.integers (liftRoot α) = algebraMap Fq Q.ResidueField r := by
    simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_eq_zero] at hα_eval
    exact hα_eval.symm
  have hPdeg : P.degree = 1 := Place.degree_adicOfIrreducible_X_sub_C a
  let g_dec : Q.integers.decompositionSubgroup (RatFunc Fq) := ⟨τ, hτ_dec⟩
  have hres_τα : IsLocalRing.residue Q.integers (g_dec • liftRoot α) =
      IsLocalRing.residue Q.integers (liftRoot α) := by
    rw [← Place.residueAut_residue (RatFunc Fq) Q g_dec (liftRoot α),
      hfrob (IsLocalRing.residue Q.integers (liftRoot α)), hPdeg, pow_one, hres_α, ← map_pow,
      FiniteField.pow_card]
  have hτα_root : τ α.1 ∈ hL.roots := by
    rw [Polynomial.mem_roots hhL_monic.ne_zero]
    have hae : Polynomial.aeval α.1 hK = 0 := by
      have h1 := (Polynomial.mem_roots hhL_monic.ne_zero).mp α.2
      simpa [hL, Polynomial.aeval_def, Polynomial.eval_map] using h1
    have h2 : Polynomial.aeval (τ α.1) hK = 0 := by
      have h3 := Polynomial.aeval_algHom_apply τ.toAlgHom α.1 hK
      simpa [hae] using h3
    simpa [hL, Polynomial.aeval_def, Polynomial.eval_map] using h2
  have hτα_ne : τ α.1 ≠ α.1 := by
    have hae : Polynomial.aeval α.1 hK = 0 := by
      have h1 := (Polynomial.mem_roots hhL_monic.ne_zero).mp α.2
      simpa [hL, Polynomial.aeval_def, Polynomial.eval_map] using h1
    exact hder α.1 hae
  let β : {x : L // x ∈ hL.roots} := ⟨τ α.1, hτα_root⟩
  have hαβ_ne : α ≠ β := fun h ↦ hτα_ne (congrArg Subtype.val h).symm
  have hres_β : IsLocalRing.residue Q.integers (liftRoot β) = algebraMap Fq Q.ResidueField r := by
    have hsub : liftRoot β = g_dec • liftRoot α := by
      ext
      simp [liftRoot, β, g_dec, ValuationSubring.coe_decompositionSubgroup_smul]
    rw [hsub, hres_τα, hres_α]
  have hnd : (α ::ₘ {β} : Multiset {x : L // x ∈ hL.roots}) ≤ hL.roots.attach := by
    rw [Multiset.le_iff_count]
    intro x
    by_cases hxα : x = α
    · rw [hxα]
      have h1 : Multiset.count α (α ::ₘ {β}) = 1 := by simp [hαβ_ne]
      rw [h1]
      exact Nat.one_le_iff_ne_zero.mpr (Multiset.count_ne_zero.mpr (Multiset.mem_attach _ α))
    · by_cases hxβ : x = β
      · rw [hxβ]
        have h1 : Multiset.count β (α ::ₘ {β}) = 1 := by simp [Ne.symm hαβ_ne]
        rw [h1]
        exact Nat.one_le_iff_ne_zero.mpr (Multiset.count_ne_zero.mpr (Multiset.mem_attach _ β))
      · have h0 : Multiset.count x (α ::ₘ {β}) = 0 := by simp [hxα, hxβ]
        omega
  have hsq_dvd : (X - C (algebraMap Fq Q.ResidueField r)) ^ 2 ∣
      ha.map (algebraMap Fq Q.ResidueField) := by
    rw [hres_prod]
    have hmap_le := Multiset.map_le_map (f := fun x : {x : L // x ∈ hL.roots} ↦
      X - C (IsLocalRing.residue Q.integers (liftRoot x))) hnd
    have hprod_dvd := Multiset.prod_dvd_prod_of_le hmap_le
    simpa [hres_α, hres_β, sq] using hprod_dvd
  have hbez_a : (A_h.map (Polynomial.evalRingHom a)) * ha +
      (B_h.map (Polynomial.evalRingHom a)) * derivative ha = C (Δ_h.eval a) := by
    have h1 := congrArg (Polynomial.map (Polynomial.evalRingHom a)) hbez
    simpa [ha, Polynomial.map_add, Polynomial.map_mul, Polynomial.derivative_map,
      Polynomial.map_C, Polynomial.coe_evalRingHom] using h1
  have hbez_res := congrArg (Polynomial.map (algebraMap Fq Q.ResidueField)) hbez_a
  have hderiv_zero : (derivative (ha.map (algebraMap Fq Q.ResidueField))).eval
      (algebraMap Fq Q.ResidueField r) = 0 := by
    obtain ⟨q, hq⟩ := hsq_dvd
    rw [hq, Polynomial.derivative_mul, Polynomial.derivative_pow, Polynomial.derivative_X_sub_C]
    simp
  have hzero_eq : (0 : Q.ResidueField) = algebraMap Fq Q.ResidueField (Δ_h.eval a) := by
    have h1 := congrArg (Polynomial.eval (algebraMap Fq Q.ResidueField r)) hbez_res
    simp only [Polynomial.map_add, Polynomial.map_mul, ← Polynomial.derivative_map,
      Polynomial.map_C, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
      hbar_root, hderiv_zero, mul_zero, add_zero] at h1
    exact h1
  exact hΔa ((map_eq_zero (algebraMap Fq Q.ResidueField)).mp hzero_eq.symm)

private lemma gal_isPretransitive_rootSet {K L : Type*} [Field K] [Field L] [Algebra K L]
    [IsGalois K L] {p : K[X]} (hp : Irreducible p) :
    MulAction.IsPretransitive (L ≃ₐ[K] L) (p.rootSet L) := by
  refine ⟨fun ⟨α, hα⟩ ⟨β, hβ⟩ ↦ ?_⟩
  have hα_root : Polynomial.aeval α p = 0 := (Polynomial.mem_rootSet_of_ne hp.ne_zero).mp hα
  have hβ_root : Polynomial.aeval β p = 0 := (Polynomial.mem_rootSet_of_ne hp.ne_zero).mp hβ
  have hα_int : IsIntegral K α := Algebra.IsIntegral.isIntegral α
  have hβ_int : IsIntegral K β := Algebra.IsIntegral.isIntegral β
  have hmon : (C p.leadingCoeff⁻¹ * p).Monic := by
    rw [Polynomial.Monic, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C,
      inv_mul_cancel₀ (Polynomial.leadingCoeff_ne_zero.mpr hp.ne_zero)]
  have hassoc : Associated p (C p.leadingCoeff⁻¹ * p) :=
    ⟨(Polynomial.isUnit_C.mpr
      (inv_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hp.ne_zero)).isUnit).unit,
      by simp [mul_comm]⟩
  have hirr' : Irreducible (C p.leadingCoeff⁻¹ * p) := hassoc.irreducible hp
  have hmin_α : minpoly K α = C p.leadingCoeff⁻¹ * p :=
    (minpoly.eq_of_irreducible_of_monic hirr' (by simp [hα_root]) hmon).symm
  have hmin_β : minpoly K β = C p.leadingCoeff⁻¹ * p :=
    (minpoly.eq_of_irreducible_of_monic hirr' (by simp [hβ_root]) hmon).symm
  let pbα := IntermediateField.adjoin.powerBasis hα_int
  let pbβ := IntermediateField.adjoin.powerBasis hβ_int
  have hmin_pb : minpoly K pbα.gen = minpoly K pbβ.gen := by
    rw [IntermediateField.adjoin.powerBasis_gen, IntermediateField.adjoin.powerBasis_gen,
      IntermediateField.minpoly_eq, IntermediateField.minpoly_eq]
    exact hmin_α.trans hmin_β.symm
  let eSub : K⟮α⟯ ≃ₐ[K] K⟮β⟯ := pbα.equivOfMinpoly pbβ hmin_pb
  have hσ_α : (eSub.liftNormal L : L ≃ₐ[K] L) α = β := by
    have h1 := AlgEquiv.liftNormal_commutes eSub L pbα.gen
    have hgen : eSub pbα.gen = pbβ.gen := pbα.equivOfMinpoly_gen pbβ hmin_pb
    rw [hgen] at h1
    simpa [pbα, pbβ, IntermediateField.adjoin.powerBasis_gen] using h1
  refine ⟨eSub.liftNormal L, ?_⟩
  ext
  exact hσ_α

/-- **Rootless-fiber Chebotarev lower bound over `𝔽_q`**: given a geometric Galois bivariate
cover `L = AdjoinRoot (bivariateToRatFunc g) / RatFunc Fq` (with `g` monic of degree `N ≥ 1`,
`X`-degree `≤ M`, Bézout identity `A_g * g + B_g * g' = C Δ_g`) and a monic irreducible
separable polynomial `h : (Fq[X])[X]` of degree `≥ 2` splitting in `L` (with Bézout identity
`A_h * h + B_h * h' = C Δ_h`), the number of `a : Fq` such that `h(a, Y)` has no root in `Fq`
satisfies the explicit lower bound `q / N - C(M, N, deg Δ_g, deg Δ_h) √q`. -/
theorem card_rootless_mod_p_ge {Fq : Type*} [Field Fq] [Finite Fq]
    {g A_g B_g : (Fq[X])[X]} {Δ_g : Fq[X]}
    (hg : g.Monic) (hdeg_g : 1 ≤ g.natDegree) {M : ℕ} (hM : ∀ j, (g.coeff j).natDegree ≤ M)
    (hirr_g : Irreducible (bivariateToRatFunc g))
    (hΔg : Δ_g ≠ 0) (hbez_g : A_g * g + B_g * derivative g = C Δ_g)
    (hgeom :
      let _ : Fact (Irreducible (bivariateToRatFunc g)) := ⟨hirr_g⟩
      IsIntegrallyClosedIn Fq (AdjoinRoot (bivariateToRatFunc g)))
    (hgal :
      let _ : Fact (Irreducible (bivariateToRatFunc g)) := ⟨hirr_g⟩
      IsGalois (RatFunc Fq) (AdjoinRoot (bivariateToRatFunc g)))
    {h A_h B_h : (Fq[X])[X]} {Δ_h : Fq[X]}
    (hh : h.Monic) (hdeg_h : 2 ≤ h.natDegree)
    (hirr_h : Irreducible (bivariateToRatFunc h))
    (hΔh : Δ_h ≠ 0) (hbez_h : A_h * h + B_h * derivative h = C Δ_h)
    (hsplits_h :
      let _ : Fact (Irreducible (bivariateToRatFunc g)) := ⟨hirr_g⟩
      ((bivariateToRatFunc h).map
        (algebraMap (RatFunc Fq) (AdjoinRoot (bivariateToRatFunc g)))).Splits) :
    (({a : Fq | ∀ r : Fq, (h.map (Polynomial.evalRingHom a)).eval r ≠ 0}).ncard : ℝ) ≥
      (Nat.card Fq : ℝ) / (g.natDegree : ℝ) -
        ((1 + 2 * ((M * g.natDegree ^ 2 : ℕ) : ℝ)) +
          (g.natDegree : ℝ) ^ 2 * ((Δ_g.natDegree + 1 : ℕ) : ℝ) +
          (g.natDegree : ℝ) ^ 2 * 4 +
          ((Δ_h.natDegree + 1 : ℕ) : ℝ)) * Real.sqrt (Nat.card Fq : ℝ) := by
  classical
  let _ : Fintype Fq := Fintype.ofFinite Fq
  let _ : Fact (Irreducible (bivariateToRatFunc g)) := ⟨hirr_g⟩
  let gK : (RatFunc Fq)[X] := bivariateToRatFunc g
  let hK : (RatFunc Fq)[X] := bivariateToRatFunc h
  let L := AdjoinRoot gK
  have hfinL : FiniteDimensional (RatFunc Fq) L := (AdjoinRoot.powerBasis hirr_g.ne_zero).finite
  have _ : IsGalois (RatFunc Fq) L := hgal
  have hfinrank_L : Module.finrank (RatFunc Fq) L = g.natDegree := by
    rw [(AdjoinRoot.powerBasis hirr_g.ne_zero).finrank, AdjoinRoot.powerBasis_dim,
      natDegree_bivariateToRatFunc hg]
  have hhK_sep : hK.Separable := separable_bivariateToRatFunc_of_bezout hΔh hbez_h
  have hcard_roots : Nat.card (hK.rootSet L) = h.natDegree := by
    have h1 := Polynomial.card_rootSet_eq_natDegree hhK_sep hsplits_h
    rw [Nat.card_eq_fintype_card, h1, natDegree_bivariateToRatFunc hh]
  let _ : MulAction.IsPretransitive (L ≃ₐ[RatFunc Fq] L) (hK.rootSet L) :=
    gal_isPretransitive_rootSet hirr_h
  obtain ⟨σ, hσ_der⟩ :=
    exists_gal_no_fixed_point_of_transitive (G := L ≃ₐ[RatFunc Fq] L) (X := hK.rootSet L)
      (by omega)
  have hσ_der' : ∀ α : L, Polynomial.aeval α hK = 0 → σ α ≠ α := fun α hα ↦ by
    have hmem : α ∈ hK.rootSet L := (Polynomial.mem_rootSet_of_ne hirr_h.ne_zero).mpr hα
    intro heq
    exact hσ_der ⟨α, hmem⟩ (Subtype.ext heq)
  let S : Set (Place Fq (RatFunc Fq)) :=
    insert (Place.infty Fq)
      ((fun a : Fq ↦ Place.adicOfIrreducible (irreducible_X_sub_C a)) ''
        {a : Fq | Δ_h.eval a = 0})
  have hS_fin : S.Finite := (Set.toFinite _).image _ |>.insert _
  have hS_card : S.ncard ≤ Δ_h.natDegree + 1 := by
    have hroots_card : ({a : Fq | Δ_h.eval a = 0}).ncard ≤ Δ_h.natDegree := by
      have hsub : {a : Fq | Δ_h.eval a = 0} ⊆ (Δ_h.roots.toFinset : Set Fq) := fun a ha ↦ by
        rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hΔh]
        exact ha
      calc ({a : Fq | Δ_h.eval a = 0}).ncard
          ≤ (Δ_h.roots.toFinset : Set Fq).ncard :=
            Set.ncard_le_ncard hsub Δ_h.roots.toFinset.finite_toSet
        _ = Δ_h.roots.toFinset.card := Set.ncard_coe_finset _
        _ ≤ Δ_h.roots.card := Multiset.toFinset_card_le _
        _ ≤ Δ_h.natDegree := Polynomial.card_roots' Δ_h
    calc S.ncard
        ≤ ((fun a : Fq ↦ Place.adicOfIrreducible (irreducible_X_sub_C a)) ''
            {a : Fq | Δ_h.eval a = 0}).ncard + 1 := Set.ncard_insert_le _ _
      _ ≤ ({a : Fq | Δ_h.eval a = 0}).ncard + 1 :=
          Nat.add_le_add_right (Set.ncard_image_le (Set.toFinite _)) 1
      _ ≤ Δ_h.natDegree + 1 := Nat.add_le_add_right hroots_card 1
  let goodPlaces : Set (Place Fq (RatFunc Fq)) :=
    {P : Place Fq (RatFunc Fq) |
      P ∉ S ∧ P.degree = 1 ∧
        P ∈ TauCeti.FunctionField.placeFrobeniusSet Fq (RatFunc Fq) L (ConjClasses.mk σ)}
  let rootless : Set Fq :=
    {a : Fq | ∀ r : Fq, (h.map (Polynomial.evalRingHom a)).eval r ≠ 0}
  have hplaces_le_rootless :
      TauCeti.FunctionField.chebotarevPlaceCount Fq (RatFunc Fq) L S (ConjClasses.mk σ) 1 ≤
        rootless.ncard := by
    rw [TauCeti.FunctionField.chebotarevPlaceCount_def]
    have hsub : goodPlaces ⊆
        (fun a : Fq ↦ Place.adicOfIrreducible (irreducible_X_sub_C a)) '' rootless := by
      intro P ⟨hPnotS, hPdeg, hPfrob⟩
      rcases Place.eq_infty_or_exists_eq_adicOfIrreducible_X_sub_C hPdeg with rfl | ⟨a, rfl⟩
      · exact absurd (Set.mem_insert _ _) hPnotS
      refine ⟨a, ?_, rfl⟩
      have hΔa : Δ_h.eval a ≠ 0 := fun h0 ↦
        hPnotS (Set.mem_insert_of_mem _ ⟨a, h0, rfl⟩)
      obtain ⟨τ, hτ_conj, hτ_art⟩ := hPfrob
      have hisConj : IsConj σ τ :=
        ConjClasses.mk_eq_mk_iff_isConj.mp
          (ConjClasses.mem_carrier_iff_mk_eq.mp hτ_conj).symm
      obtain ⟨c, hc⟩ := hisConj
      have hτ_eq : τ = (c : L ≃ₐ[RatFunc Fq] L) * σ * (c : L ≃ₐ[RatFunc Fq] L)⁻¹ := by
        have h1 : (c : L ≃ₐ[RatFunc Fq] L) * σ = τ * (c : L ≃ₐ[RatFunc Fq] L) := hc.eq
        calc τ = τ * (c : L ≃ₐ[RatFunc Fq] L) * (c : L ≃ₐ[RatFunc Fq] L)⁻¹ := by group
          _ = (c : L ≃ₐ[RatFunc Fq] L) * σ * (c : L ≃ₐ[RatFunc Fq] L)⁻¹ := by
              rw [← h1]
      have hτ_der : ∀ α : L, Polynomial.aeval α hK = 0 → τ α ≠ α := by
        intro α hα heq
        let g0 : L ≃ₐ[RatFunc Fq] L := (c : L ≃ₐ[RatFunc Fq] L)
        have hginv_root : Polynomial.aeval (g0⁻¹ α) hK = 0 := by
          have h1 := Polynomial.aeval_algHom_apply g0⁻¹.toAlgHom α hK
          simpa [hα] using h1
        have hfix : σ (g0⁻¹ α) = g0⁻¹ α := by
          have hstep : g0 (σ (g0⁻¹ α)) = α := by
            simpa [g0, hτ_eq, AlgEquiv.mul_apply] using heq
          exact (AlgEquiv.symm_apply_apply g0 (σ (g0⁻¹ α))).symm.trans (congrArg g0.symm hstep)
        exact hσ_der' (g0⁻¹ α) hginv_root hfix
      exact no_root_of_artin_symbol_derangement hh hbez_h hsplits_h hτ_der hΔa hτ_art
    have hrootless_fin : rootless.Finite := Set.toFinite rootless
    have himg_fin :
        ((fun a : Fq ↦ Place.adicOfIrreducible (irreducible_X_sub_C a)) '' rootless).Finite :=
      hrootless_fin.image _
    calc goodPlaces.ncard
        ≤ ((fun a : Fq ↦ Place.adicOfIrreducible (irreducible_X_sub_C a)) '' rootless).ncard :=
          Set.ncard_le_ncard hsub himg_fin
      _ ≤ rootless.ncard := Set.ncard_image_le hrootless_fin
  have hcomp :=
    TauCeti.FunctionField.isFrobeniusCompatibleAtDeg_of_isIntegrallyClosedIn (K := RatFunc Fq)
      hgeom σ (1 : ℤ)
  have hcheb :=
    TauCeti.FunctionField.effective_chebotarev_functionField_explicit
      (IsFunctionField.ratFunc Fq) hS_fin σ (n := 1) le_rfl hcomp
  have hfL : Module.finrank Fq (algebraicClosure Fq L) = 1 := by
    rw [algebraicClosure_eq_bot_iff_isIntegrallyClosedIn.mpr hgeom,
      IntermediateField.finrank_bot]
  have hgeom_rf : IsIntegrallyClosedIn Fq (RatFunc Fq) :=
    algebraicClosure_eq_bot_iff_isIntegrallyClosedIn.mp (algebraicClosure_ratFunc Fq)
  have hfK : Module.finrank Fq (algebraicClosure Fq (RatFunc Fq)) = 1 := by
    rw [algebraicClosure_ratFunc Fq, IntermediateField.finrank_bot]
  have hgK : genus (algebraicClosure Fq (RatFunc Fq)) (RatFunc Fq) = 0 := by
    rw [genus_algebraicClosure_eq_of_isIntegrallyClosedIn hgeom_rf, genus_ratFunc]
  have hgL : genus (algebraicClosure Fq L) L ≤ M * g.natDegree ^ 2 :=
    genus_algebraicClosure_adjoinRoot_le_of_monic hg hdeg_g hM hirr_g hgeom
  have hbr : (Place.branchPlaces (k := Fq) (F := RatFunc Fq) Fq L).ncard ≤ Δ_g.natDegree + 1 :=
    ncard_branchPlaces_adjoinRoot_le hg hirr_g hΔg hbez_g
  have hconj_ge1 : (1 : ℝ) ≤ (Nat.card (ConjClasses.carrier (ConjClasses.mk σ)) : ℝ) := by
    have hmem : σ ∈ ConjClasses.carrier (ConjClasses.mk σ) :=
      ConjClasses.mem_carrier_iff_mk_eq.mpr rfl
    have hpos : 0 < Nat.card (ConjClasses.carrier (ConjClasses.mk σ)) := by
      have _ : Nonempty (ConjClasses.carrier (ConjClasses.mk σ)) := ⟨⟨σ, hmem⟩⟩
      exact Nat.card_pos
    exact_mod_cast hpos
  have hq_nonneg : (0 : ℝ) ≤ (Nat.card Fq : ℝ) := Nat.cast_nonneg _
  have hsqrt : (Nat.card Fq : ℝ) ^ ((1 : ℕ) / (2 : ℝ)) = Real.sqrt (Nat.card Fq : ℝ) := by
    rw [Nat.cast_one, Real.sqrt_eq_rpow]
  have hmain_ge :
      (Nat.card Fq : ℝ) / (g.natDegree : ℝ) ≤
        ((Module.finrank Fq (algebraicClosure Fq L) : ℝ) *
          (Nat.card (ConjClasses.carrier (ConjClasses.mk σ)) : ℝ) /
          (Module.finrank (RatFunc Fq) L : ℝ)) * ((Nat.card Fq : ℝ) ^ 1 / (1 : ℕ)) := by
    rw [hfL, hfinrank_L]
    simp only [Nat.cast_one, one_mul, pow_one, div_one]
    have hNpos : (0 : ℝ) < (g.natDegree : ℝ) := by exact_mod_cast hdeg_g
    calc (Nat.card Fq : ℝ) / (g.natDegree : ℝ)
        = (1 / (g.natDegree : ℝ)) * (Nat.card Fq : ℝ) := by ring
      _ ≤ ((Nat.card (ConjClasses.carrier (ConjClasses.mk σ)) : ℝ) / (g.natDegree : ℝ)) *
            (Nat.card Fq : ℝ) :=
          mul_le_mul_of_nonneg_right
            (div_le_div_of_nonneg_right hconj_ge1 hNpos.le) hq_nonneg
  have herr_le :
      ((Module.finrank Fq (algebraicClosure Fq L) : ℝ) *
          (1 + 2 * (genus (algebraicClosure Fq L) L : ℝ)) +
        (Module.finrank Fq (algebraicClosure Fq L) : ℝ) *
          (Module.finrank (RatFunc Fq) L : ℝ) ^ 2 *
          ((Place.branchPlaces (k := Fq) (F := RatFunc Fq) Fq L).ncard : ℝ) +
        (Module.finrank Fq (algebraicClosure Fq L) : ℝ) *
          (Module.finrank (RatFunc Fq) L : ℝ) ^ 2 *
          (2 * (Module.finrank Fq (algebraicClosure Fq (RatFunc Fq)) : ℝ) *
            (2 + 2 * (genus (algebraicClosure Fq (RatFunc Fq)) (RatFunc Fq) : ℝ))) +
        (S.ncard : ℝ)) ≤
      ((1 + 2 * ((M * g.natDegree ^ 2 : ℕ) : ℝ)) +
        (g.natDegree : ℝ) ^ 2 * ((Δ_g.natDegree + 1 : ℕ) : ℝ) +
        (g.natDegree : ℝ) ^ 2 * 4 +
        ((Δ_h.natDegree + 1 : ℕ) : ℝ)) := by
    rw [hfL, hfK, hgK, hfinrank_L]
    have hgL' :
        (genus (algebraicClosure Fq L) L : ℝ) ≤ ((M * g.natDegree ^ 2 : ℕ) : ℝ) := by
      exact_mod_cast hgL
    have hbr' : ((Place.branchPlaces (k := Fq) (F := RatFunc Fq) Fq L).ncard : ℝ) ≤
        ((Δ_g.natDegree + 1 : ℕ) : ℝ) := by
      exact_mod_cast hbr
    have hS' : (S.ncard : ℝ) ≤ ((Δ_h.natDegree + 1 : ℕ) : ℝ) := by
      exact_mod_cast hS_card
    have hN2 : (0 : ℝ) ≤ (g.natDegree : ℝ) ^ 2 := sq_nonneg _
    simp only [Nat.cast_one, Nat.cast_zero, one_mul, mul_zero, add_zero]
    nlinarith
  have hlow := (abs_sub_le_iff.mp hcheb).2
  rw [hsqrt] at hlow
  have hrootless_ge :
      (TauCeti.FunctionField.chebotarevPlaceCount
          Fq (RatFunc Fq) L S (ConjClasses.mk σ) 1 : ℝ) ≤
        (rootless.ncard : ℝ) := by
    exact_mod_cast hplaces_le_rootless
  have hsqrt_nn : 0 ≤ Real.sqrt (Nat.card Fq : ℝ) := Real.sqrt_nonneg _
  have herr_mul := mul_le_mul_of_nonneg_right herr_le hsqrt_nn
  linarith

end RootlessFiberDensity

end PaperLib
