/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Combinatorics.PolynomialRank.Basic
public import PaperLib.Combinatorics.Additive.PolynomialRank.DiscreteDiff

import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.Data.Fintype.BigOperators
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import PaperLib.Combinatorics.PolynomialRank.AffineEquidist

/-!
# Polynomial Factor Regularization over Finite Prime Fields

This module defines bias-regularity (`IsRegularFactor`) for finite tuples of multivariate
polynomials over `ZMod p` via multilinearized discrete differences (`multiDiffPolyFlat`), and
proves that any bounded-degree tuple of polynomials can be regularized into a regular factor of
uniformly bounded size conditional on the lower-degree high-bias rank hypothesis
(`HighBiasRankHyp`).

## Main declarations

* `PaperLib.Combinatorics.PolynomialRank.multiDiffPolyFlat`: flattened `e`-th multilinearized
  difference polynomial in `Fin (e * n)` variables.
* `PaperLib.Combinatorics.PolynomialRank.IsRegularFactor`: bias-regularity predicate for a finite
  tuple of polynomials `R : Fin M → MvPolynomial (Fin n) (ZMod p)` in terms of multilinearized
  differences.
* `PaperLib.Combinatorics.PolynomialRank.HighBiasRankHyp`: inductive high-bias rank hypothesis
  at frequency `1` over `ZMod p`.
* `PaperLib.Combinatorics.PolynomialRank.exists_regular_factor`: inductive regularization of any
  bounded-degree tuple of polynomials into a regular factor of uniformly bounded size.

## References

* B. Green and T. Tao, *The distribution of polynomials over finite fields, with applications to
  the Gowers norms*, Contributions to Discrete Mathematics 4(2) (2009), 1–36, §2.
* T. Kaufman and S. Lovett, *Worst case to average case reductions for polynomials*, Proc. 49th
  Annual IEEE Symposium on Foundations of Computer Science (FOCS 2008), 166–175.
-/

public section

open MvPolynomial Finset

namespace PaperLib.Combinatorics.PolynomialRank

section Preliminaries

/-- Total degree of a finite sum of multivariate polynomials is at most the supremum of degrees. -/
theorem totalDegree_finsetSum_le {σ R ι : Type*} [CommSemiring R] (s : Finset ι)
    (f : ι → MvPolynomial σ R) :
    (∑ i ∈ s, f i).totalDegree ≤ s.sup fun i ↦ (f i).totalDegree := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sup_insert]
    exact (totalDegree_add _ _).trans (max_le_max le_rfl ih)

/-- Total degree of a finite product of multivariate polynomials is at most the sum of degrees. -/
theorem totalDegree_finsetProd_le {σ R ι : Type*} [CommSemiring R] (s : Finset ι)
    (f : ι → MvPolynomial σ R) :
    (∏ i ∈ s, f i).totalDegree ≤ ∑ i ∈ s, (f i).totalDegree := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    exact (totalDegree_mul _ _).trans (add_le_add le_rfl ih)

private lemma totalDegree_finsetProd_of_isDomain {σ R ι : Type*} [CommRing R] [IsDomain R]
    (s : Finset ι) (f : ι → MvPolynomial σ R) (hf : ∀ i ∈ s, f i ≠ 0) :
    (∏ i ∈ s, f i).totalDegree = ∑ i ∈ s, (f i).totalDegree := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have ha0 : f a ≠ 0 := hf a (Finset.mem_insert_self a s)
    have hs0 : ∀ i ∈ s, f i ≠ 0 := fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have hprod0 : (∏ i ∈ s, f i) ≠ 0 := Finset.prod_ne_zero_iff.mpr hs0
    rw [Finset.prod_insert ha, Finset.sum_insert ha,
      totalDegree_mul_of_isDomain ha0 hprod0, ih hs0]

/-- An affine polynomial over `ZMod p` with positive full-alphabet bias at a nonzero frequency
must be constant. -/
theorem totalDegree_zero_of_univ_affine_bias {p n : ℕ} [Fact p.Prime] {s : ZMod p}
    (hs : s ≠ 0) {P : MvPolynomial (Fin n) (ZMod p)} (hP : P.totalDegree ≤ 1)
    {ε : ℝ} (hε : 0 < ε) (hbias : ε ≤ ‖ZMod.polyBoxAvg Finset.univ s P‖) :
    P.totalDegree = 0 := by
  have hne1 (c : ZMod p) (hc : c ≠ 0) :
      (AddChar.mulShift (ZMod.stdAddChar (N := p)) c) ≠ 1 := by
    intro heq
    have h1 := DFunLike.congr_fun heq 1
    simp only [AddChar.mulShift_apply, mul_one, one_apply] at h1
    exact ZMod.injective_stdAddChar.ne hc
      (h1.trans (AddChar.map_zero_eq_one (ZMod.stdAddChar (N := p))).symm)
  have hvars_empty : P.vars = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro i hi
    have hfac := ZMod.norm_polyBoxAvg_affine_eq (p := p) (S := Finset.univ)
      Finset.univ_nonempty s hP
    have hci : P.coeff (Finsupp.single i 1) ≠ 0 := by
      obtain ⟨m, hm, him⟩ := (mem_vars_iff_mem_support i).mp hi
      have hmi1 : 1 ≤ m i := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp him)
      have hm_deg1 : m.degree = 1 :=
        le_antisymm ((le_totalDegree hm).trans hP) (hmi1.trans (m.le_degree i))
      obtain ⟨k, rfl⟩ := (Set.ext_iff.mp Finsupp.range_single_one m).mpr hm_deg1
      have hik : i = k := by simpa using him
      subst hik
      exact mem_support_iff.mp hm
    have hcoeff0 : ∑ t ∈ (Finset.univ : Finset (ZMod p)),
        (ZMod.stdAddChar (N := p) (s * P.coeff (Finsupp.single i 1) * t) : ℂ) = 0 := by
      have hsc_ne : s * P.coeff (Finsupp.single i 1) ≠ 0 := mul_ne_zero hs hci
      have hsum := AddChar.sum_eq_zero_of_ne_one (hne1 _ hsc_ne)
      simpa [AddChar.mulShift_apply, mul_comm] using hsum
    have hzero : ‖ZMod.polyBoxAvg (Finset.univ : Finset (ZMod p)) s P‖ = 0 := by
      rw [hfac, Finset.prod_eq_zero hi]
      rw [hcoeff0, mul_zero, norm_zero]
    linarith
  exact Nat.eq_zero_of_le_zero <| Finset.sup_le fun m hm ↦ by
    by_cases hm0 : m = 0
    · simp [hm0]
    · obtain ⟨i, hi⟩ := Finsupp.support_nonempty_iff.mpr hm0
      have hmem : i ∈ P.vars := (mem_vars_iff_mem_support i).mpr ⟨m, hm, hi⟩
      rw [hvars_empty] at hmem
      exact absurd hmem (Finset.notMem_empty i)

private lemma hasPolyProductRank_eq_C_mul_prod_nonconst' {σ : Type*} {F : Type*} [Field F]
    {d : ℕ} {T : MvPolynomial σ F}
    (hprod : HasPolyProductRank (d - 1) T) (hdeg : T.totalDegree ≤ d) :
    ∃ (c : F) (m : ℕ) (f : Fin m → MvPolynomial σ F),
      m ≤ d ∧ (∀ j, (f j).totalDegree ≤ d - 1) ∧ T = C c * ∏ j, f j := by
  classical
  by_cases hT0 : T = 0
  · refine ⟨0, 0, Fin.elim0, Nat.zero_le d, fun j ↦ Fin.elim0 j, ?_⟩
    simp [hT0]
  rcases hprod with ⟨k, g, hg, hTeq⟩
  have hg0 : ∀ i : Fin k, g i ≠ 0 := by
    intro i hi
    apply hT0
    rw [hTeq]
    exact Finset.prod_eq_zero (Finset.mem_univ i) hi
  rw [hTeq] at hdeg
  let nonconst := Finset.univ.filter fun i : Fin k ↦ 1 ≤ (g i).totalDegree
  let consts := Finset.univ.filter fun i : Fin k ↦ (g i).totalDegree = 0
  have hpart : Disjoint nonconst consts ∧ nonconst ∪ consts = Finset.univ := by
    refine ⟨Finset.disjoint_left.mpr fun i h1 h2 ↦ ?_, Finset.ext fun i ↦ ?_⟩
    · rw [Finset.mem_filter] at h1 h2; omega
    · simp only [nonconst, consts, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
        true_and, iff_true]; omega
  have hc_prod : ∃ c : F, ∏ i ∈ consts, g i = C c := by
    refine ⟨∏ i ∈ consts, (g i).coeff 0, ?_⟩
    rw [map_prod]
    exact Finset.prod_congr rfl fun i hi ↦
      totalDegree_eq_zero_iff_eq_C.mp (Finset.mem_filter.mp hi).2
  obtain ⟨c, hc⟩ := hc_prod
  let m := #nonconst
  let eqv : Fin m ≃ nonconst := nonconst.equivFin.symm
  have hm_le : m ≤ d := by
    have hdeg_nonconst :
        (∏ i ∈ nonconst, g i).totalDegree = ∑ i ∈ nonconst, (g i).totalDegree :=
      totalDegree_finsetProd_of_isDomain nonconst g fun i _ ↦ hg0 i
    have hdeg_prod : (∏ i ∈ nonconst, g i).totalDegree ≤ d := by
      have hc0 : c ≠ 0 := by
        intro hc0
        have : (∏ i ∈ consts, g i) = 0 := by rw [hc, hc0, map_zero]
        obtain ⟨i, _, hi⟩ := Finset.prod_eq_zero_iff.mp this
        exact hg0 i hi
      have hne_prod : (∏ i ∈ nonconst, g i) ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr fun i _ ↦ hg0 i
      have hsplit : (∏ i : Fin k, g i) = C c * ∏ i ∈ nonconst, g i := by
        rw [← hpart.2, Finset.prod_union hpart.1, mul_comm, hc]
      rw [hsplit, totalDegree_mul_of_isDomain (C_ne_zero.mpr hc0) hne_prod,
        totalDegree_C, zero_add] at hdeg
      exact hdeg
    calc m = #nonconst := rfl
      _ = ∑ _i ∈ nonconst, 1 := Finset.card_eq_sum_ones nonconst
      _ ≤ ∑ i ∈ nonconst, (g i).totalDegree :=
        Finset.sum_le_sum fun i hi ↦ (Finset.mem_filter.mp hi).2
      _ = (∏ i ∈ nonconst, g i).totalDegree := hdeg_nonconst.symm
      _ ≤ d := hdeg_prod
  refine ⟨c, m, fun j ↦ g (eqv j).1, hm_le, fun j ↦ hg (eqv j).1, ?_⟩
  rw [hTeq, ← hpart.2, Finset.prod_union hpart.1, mul_comm (∏ i ∈ nonconst, g i), hc]
  congr 1
  rw [← Finset.prod_coe_sort nonconst]
  exact (Equiv.prod_comp eqv (fun i : nonconst ↦ g i.1)).symm

private lemma exists_poly_comp_of_polyRank_le' {n d r : ℕ} {F : Type*} [Field F]
    (hd : 2 ≤ d) {P : MvPolynomial (Fin n) F} (hdeg : P.totalDegree ≤ d)
    (hrk : polyRank (d - 1) P ≤ r) :
    ∃ (m : ℕ) (Q : Fin m → MvPolynomial (Fin n) F) (G : MvPolynomial (Fin m) F),
      m ≤ d * r ∧ (∀ j, (Q j).totalDegree ≤ d - 1) ∧ P = aeval Q G := by
  have hd1 : d - 1 ≠ 0 := by omega
  have hr : HasDegreeRankLe (d - 1) r P := by
    simpa [hd1] using polyRank_le_iff.mp hrk
  rcases hr with ⟨T, hT, hPsum⟩
  have hfac (i : Fin r) :
      ∃ (c : F) (m : ℕ) (f : Fin m → MvPolynomial (Fin n) F),
        m ≤ d ∧ (∀ j, (f j).totalDegree ≤ d - 1) ∧ T i = C c * ∏ j, f j :=
    hasPolyProductRank_eq_C_mul_prod_nonconst' (hT i).1 ((hT i).2.trans hdeg)
  choose c m f hm hf hTeq using hfac
  let M := ∑ i : Fin r, m i
  let Q : Fin M → MvPolynomial (Fin n) F :=
    fun idx ↦ f (finSigmaFinEquiv.symm idx).1 (finSigmaFinEquiv.symm idx).2
  let G : MvPolynomial (Fin M) F :=
    ∑ i : Fin r, C (c i) * ∏ j : Fin (m i), X (finSigmaFinEquiv ⟨i, j⟩)
  refine ⟨M, Q, G, ?_, fun idx ↦ hf _ _, ?_⟩
  · calc M = ∑ i : Fin r, m i := rfl
      _ ≤ ∑ _i : Fin r, d := Finset.sum_le_sum fun i _ ↦ hm i
      _ = d * r := by simp [mul_comm]
  · rw [hPsum]
    simp only [G, map_sum, map_mul, aeval_C, algebraMap_eq, map_prod, aeval_X, Q]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hTeq i]
    congr 1
    exact Finset.prod_congr rfl fun j _ ↦ by rw [Equiv.symm_apply_apply]

private lemma hasPolyRankLe_C_mul_of_ne_zero {σ F : Type*} [Field F] {d k : ℕ}
    {P : MvPolynomial σ F} {c : F} (hc : c ≠ 0) (hP : HasPolyRankLe d k P) :
    HasPolyRankLe d k (C c * P) := by
  have hdeg_eq : (C c * P).totalDegree = P.totalDegree := by
    by_cases hP0 : P = 0
    · simp [hP0]
    · rw [totalDegree_mul_of_isDomain (C_ne_zero.mpr hc) hP0, totalDegree_C, zero_add]
  by_cases hd0 : d = 0
  · subst hd0
    rw [hasPolyRankLe_zero_eq] at hP ⊢
    rcases hP with ⟨a, m, hsum⟩
    refine ⟨fun i ↦ c * a i, m, ?_⟩
    rw [hsum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ C_mul_monomial
  · rw [hasPolyRankLe_of_ne_zero hd0] at hP ⊢
    rcases hP with ⟨Q, hQ, hsum⟩
    refine ⟨fun i ↦ C c * Q i, fun i ↦ ?_, ?_⟩
    · refine ⟨(hasPolyProductRank_C d c).mul (hQ i).1, ?_⟩
      rw [hdeg_eq]
      exact (totalDegree_mul _ _).trans (by simp [(hQ i).2])
    · rw [hsum, Finset.mul_sum]

/-- Nonzero scalar multiplication preserves `polyRank`. -/
theorem polyRank_C_mul_eq {σ F : Type*} [Field F] (d : ℕ) {c : F} (hc : c ≠ 0)
    (P : MvPolynomial σ F) :
    polyRank d (C c * P) = polyRank d P := by
  apply le_antisymm
  · exact polyRank_le_iff.mpr (hasPolyRankLe_C_mul_of_ne_zero hc (hasPolyRankLe_polyRank d P))
  · have hinv : P = C c⁻¹ * (C c * P) := by
      rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ hc, map_one, one_mul]
    conv_lhs => rw [hinv]
    exact polyRank_le_iff.mpr
      (hasPolyRankLe_C_mul_of_ne_zero (inv_ne_zero hc) (hasPolyRankLe_polyRank d (C c * P)))

private lemma hasPolyRankLe_rename_equiv {σ τ R : Type*} [CommRing R] (e : σ ≃ τ)
    {d k : ℕ} {P : MvPolynomial σ R} (hP : HasPolyRankLe d k P) :
    HasPolyRankLe d k (rename e P) := by
  have hdeg_ren (Q : MvPolynomial σ R) : (rename e Q).totalDegree = Q.totalDegree := by
    apply le_antisymm (totalDegree_rename_le e Q)
    have hback : Q = rename e.symm (rename e Q) := by
      rw [rename_rename]
      simp
    conv_lhs => rw [hback]
    exact totalDegree_rename_le e.symm (rename e Q)
  by_cases hd0 : d = 0
  · subst hd0
    rw [hasPolyRankLe_zero_eq] at hP ⊢
    rcases hP with ⟨a, m, hsum⟩
    refine ⟨a, fun i ↦ Finsupp.mapDomain e (m i), ?_⟩
    rw [hsum, map_sum]
    exact Finset.sum_congr rfl fun i _ ↦ rename_monomial e (m i) (a i)
  · rw [hasPolyRankLe_of_ne_zero hd0] at hP ⊢
    rcases hP with ⟨Q, hQ, hsum⟩
    refine ⟨fun i ↦ rename e (Q i), fun i ↦ ?_, by rw [hsum, map_sum]⟩
    refine ⟨?_, by rw [hdeg_ren, hdeg_ren]; exact (hQ i).2⟩
    rcases (hQ i).1 with ⟨m, f, hf, hQeq⟩
    refine ⟨m, fun j ↦ rename e (f j), fun j ↦ by rw [hdeg_ren]; exact hf j, ?_⟩
    dsimp only
    rw [hQeq, map_prod]

private lemma polyRank_rename_equiv_le {σ τ R : Type*} [CommRing R] (e : σ ≃ τ)
    (d : ℕ) (P : MvPolynomial σ R) :
    polyRank d (rename e P) ≤ polyRank d P :=
  polyRank_le_iff.mpr (hasPolyRankLe_rename_equiv e (hasPolyRankLe_polyRank d P))

/-- Flattened `e`-th multilinearized difference polynomial in `Fin (e * n)` variables. -/
noncomputable def multiDiffPolyFlat (e : ℕ) {n : ℕ} {R : Type*} [CommRing R]
    (P : MvPolynomial (Fin n) R) : MvPolynomial (Fin (e * n)) R :=
  rename finProdFinEquiv (multiDiffPoly e P)

private lemma totalDegree_multiDiffPolyFlat_le (e : ℕ) {n : ℕ} {R : Type*} [CommRing R]
    (P : MvPolynomial (Fin n) R) :
    (multiDiffPolyFlat e P).totalDegree ≤ P.totalDegree :=
  (totalDegree_rename_le finProdFinEquiv _).trans (totalDegree_multiDiffPoly_le e P)

private lemma polyRank_multiDiffPoly_le_flat (e d : ℕ) {n : ℕ} {R : Type*} [CommRing R]
    (P : MvPolynomial (Fin n) R) :
    polyRank d (multiDiffPoly e P) ≤ polyRank d (multiDiffPolyFlat e P) := by
  have hback : multiDiffPoly e P = rename finProdFinEquiv.symm (multiDiffPolyFlat e P) := by
    simp only [multiDiffPolyFlat, rename_rename]
    have hid :
        (finProdFinEquiv.symm ∘ finProdFinEquiv : Fin e × Fin n → Fin e × Fin n) = id := by
      ext q <;> simp
    rw [hid, rename_id]
    rfl
  conv_lhs => rw [hback]
  exact polyRank_rename_equiv_le finProdFinEquiv.symm d _

/-- Evaluation of the flattened multilinearized difference polynomial `multiDiffPolyFlat`. -/
@[simp]
theorem eval_multiDiffPolyFlat (e : ℕ) {n : ℕ} {R : Type*} [CommRing R]
    (z : Fin (e * n) → R) (P : MvPolynomial (Fin n) R) :
    eval z (multiDiffPolyFlat e P) =
      eval (fun q : Fin e × Fin n ↦ z (finProdFinEquiv q)) (multiDiffPoly e P) := by
  simp only [multiDiffPolyFlat, eval_rename]
  rfl

private lemma totalDegree_zero_of_multiDiffPolyFlat_one_bias {p n : ℕ} [Fact p.Prime]
    {P : MvPolynomial (Fin n) (ZMod p)} (hP : P.totalDegree ≤ 1)
    {γ : ℝ} (hγ : 0 < γ)
    (hbias : γ ≤ ‖ZMod.polyBoxAvg Finset.univ 1 (multiDiffPolyFlat 1 P)‖) :
    P.totalDegree = 0 := by
  have hflat1 : (multiDiffPolyFlat 1 P).totalDegree ≤ 1 :=
    (totalDegree_multiDiffPolyFlat_le 1 P).trans hP
  have hflat0 : (multiDiffPolyFlat 1 P).totalDegree = 0 :=
    totalDegree_zero_of_univ_affine_bias one_ne_zero hflat1 hγ hbias
  have hmd0 : (multiDiffPoly 1 P).totalDegree = 0 := by
    have hback : multiDiffPoly 1 P = rename finProdFinEquiv.symm (multiDiffPolyFlat 1 P) := by
      simp only [multiDiffPolyFlat, rename_rename]
      have hid :
          (finProdFinEquiv.symm ∘ finProdFinEquiv : Fin 1 × Fin n → Fin 1 × Fin n) = id := by
        ext q <;> simp
      rw [hid, rename_id]
      rfl
    rw [hback]
    exact Nat.eq_zero_of_le_zero ((totalDegree_rename_le _ _).trans hflat0.le)
  have hdiag := aeval_diag_multiDiffPoly (e := 1) hP
  simp only [Nat.factorial_one, Nat.cast_one, map_one, one_mul] at hdiag
  have hc := totalDegree_eq_zero_iff_eq_C.mp hmd0
  rw [hc, aeval_C, algebraMap_eq] at hdiag
  have hhom1 : P.homogeneousComponent 1 = 0 := by
    ext m
    have h0 : (0 : MvPolynomial (Fin n) (ZMod p)).coeff m = 0 := by simp
    rw [coeff_homogeneousComponent, h0]
    split_ifs with hm
    · have h1 := congrArg (fun Q : MvPolynomial (Fin n) (ZMod p) ↦ Q.coeff m) hdiag.symm
      simp only [coeff_homogeneousComponent, hm, ↓reduceIte, coeff_C] at h1
      have hm0 : m ≠ 0 := by intro h0'; subst h0'; simp at hm
      simp only [hm0.symm, ↓reduceIte] at h1
      exact h1
    · rfl
  refine Nat.eq_zero_of_le_zero (Finset.sup_le fun m hm ↦ ?_)
  have hle : m.degree ≤ 1 := (le_totalDegree hm).trans hP
  by_cases hm1 : m.degree = 1
  · have hc0 : (P.homogeneousComponent 1).coeff m = 0 := by rw [hhom1]; simp
    rw [coeff_homogeneousComponent] at hc0
    simp only [hm1, ↓reduceIte] at hc0
    exact absurd hc0 (mem_support_iff.mp hm)
  · change m.degree ≤ 0; omega

private lemma aeval_comp_eq {σ τ υ R : Type*} [CommRing R]
    (R' : τ → MvPolynomial σ R) (Ψ : υ → MvPolynomial τ R) (Φ : MvPolynomial υ R) :
    aeval (fun i ↦ aeval R' (Ψ i)) Φ = aeval R' (aeval Ψ Φ) := by
  rw [comp_aeval_apply]

end Preliminaries

section FactorRegularization

/-- Regularity of a polynomial factor `R : Fin M → MvPolynomial (Fin n) (ZMod p)` at tolerance
schedule `δ : ℕ → ℝ`: every component is nonconstant, and every nontrivial homogeneous-degree
linear combination of components of degree `e ≥ 1` retains exact degree `e` and has
multilinearized `e`-th difference Fourier bias strictly below `δ M`. -/
@[expose]
def IsRegularFactor {p n M : ℕ} [NeZero p] (δ : ℕ → ℝ)
    (R : Fin M → MvPolynomial (Fin n) (ZMod p)) : Prop :=
  (∀ j, 1 ≤ (R j).totalDegree) ∧
  ∀ e, 1 ≤ e → ∀ c : Fin M → ZMod p,
    (∀ j, c j ≠ 0 → (R j).totalDegree = e) → (∃ j, c j ≠ 0) →
    (∑ j, C (c j) * R j).totalDegree = e ∧
    ‖ZMod.polyBoxAvg Finset.univ 1 (multiDiffPolyFlat e (∑ j, C (c j) * R j))‖ < δ M

/-- Inductive hypothesis for full-alphabet equidistribution up to degree `e_max`
at frequency `1`. -/
@[expose]
def HighBiasRankHyp (p e_max : ℕ) [Fact p.Prime] : Prop :=
  ∀ e, 1 ≤ e → e ≤ e_max → ∀ γ : ℝ, 0 < γ →
    ∃ H : ℕ, ∀ (m : ℕ), 1 ≤ m → ∀ (Q : MvPolynomial (Fin m) (ZMod p)),
      Q.totalDegree ≤ e → γ ≤ ‖ZMod.polyBoxAvg Finset.univ 1 Q‖ → polyRank (e - 1) Q ≤ H

/-- Regularization of a bounded-degree tuple of polynomials into an `IsRegularFactor` of
uniformly bounded size, conditional on `HighBiasRankHyp p e_max` (`lem:poly-rank-regularize`). -/
theorem exists_regular_factor {p : ℕ} [Fact p.Prime] :
    ∀ (e_max : ℕ), e_max < p → HighBiasRankHyp p e_max →
      ∀ (δ : ℕ → ℝ), Antitone δ → (∀ k, 0 < δ k) → ∀ (m : ℕ),
        ∃ B : ℕ, ∀ (n : ℕ), 1 ≤ n →
          ∀ (Q : Fin m → MvPolynomial (Fin n) (ZMod p)),
            (∀ i, (Q i).totalDegree ≤ e_max) →
            ∃ (M : ℕ) (R : Fin M → MvPolynomial (Fin n) (ZMod p)),
              M ≤ B ∧ IsRegularFactor δ R ∧ (∀ j, (R j).totalDegree ≤ e_max) ∧
              (∀ i, ∃ Ψ : MvPolynomial (Fin M) (ZMod p), Q i = aeval R Ψ) := by
  intro e_max
  induction e_max with
  | zero =>
    intro _ _ δ _ _ m
    refine ⟨0, fun n _ Q hQ ↦ ⟨0, Fin.elim0, le_rfl, ?_, fun j ↦ Fin.elim0 j, fun i ↦ ?_⟩⟩
    · refine ⟨fun j ↦ Fin.elim0 j, fun _ _ _ _ ⟨j, _⟩ ↦ Fin.elim0 j⟩
    · have h0 : (Q i).totalDegree = 0 := Nat.eq_zero_of_le_zero (hQ i)
      have hc := totalDegree_eq_zero_iff_eq_C.mp h0
      exact ⟨C ((Q i).coeff 0), by rw [aeval_C, algebraMap_eq, ← hc]⟩
  | succ e ih_e =>
    intro hep hhyp δ hδ_anti hδ_pos m
    have hhyp_e : HighBiasRankHyp p e := fun e' h1 hle ↦ hhyp e' h1 (hle.trans (Nat.le_succ e))
    have haux : ∀ (a m_low : ℕ),
        ∃ B : ℕ, ∀ (n : ℕ), 1 ≤ n →
          ∀ (T : Fin a → MvPolynomial (Fin n) (ZMod p))
            (L : Fin m_low → MvPolynomial (Fin n) (ZMod p)),
            (∀ i, (T i).totalDegree = e + 1) → (∀ i, (L i).totalDegree ≤ e) →
            ∃ (M : ℕ) (R : Fin M → MvPolynomial (Fin n) (ZMod p)),
              M ≤ B ∧ IsRegularFactor δ R ∧ (∀ j, (R j).totalDegree ≤ e + 1) ∧
              (∀ i, ∃ Ψ : MvPolynomial (Fin M) (ZMod p), T i = aeval R Ψ) ∧
              (∀ i, ∃ Ψ : MvPolynomial (Fin M) (ZMod p), L i = aeval R Ψ) := by
      intro a
      induction a with
      | zero =>
        intro m_low
        obtain ⟨B, hB⟩ := ih_e (by omega) hhyp_e δ hδ_anti hδ_pos m_low
        refine ⟨B, fun n hn T L _ hL ↦ ?_⟩
        obtain ⟨M, R, hMB, hreg, hRdeg, hLexp⟩ := hB n hn L hL
        exact ⟨M, R, hMB, hreg, fun j ↦ (hRdeg j).trans (Nat.le_succ e),
          fun i ↦ Fin.elim0 i, hLexp⟩
      | succ a ih_a =>
        intro m_low
        let δ_low : ℕ → ℝ := fun r ↦ δ (a + 1 + r)
        have hδlow_anti : Antitone δ_low := fun r₁ r₂ hle ↦ hδ_anti (by omega)
        have hδlow_pos : ∀ r, 0 < δ_low r := fun r ↦ hδ_pos _
        obtain ⟨B_low, hB_low⟩ := ih_e (by omega) hhyp_e δ_low hδlow_anti hδlow_pos m_low
        let γ_top : ℝ := δ (a + 1 + B_low)
        have hγ_pos : 0 < γ_top := hδ_pos _
        obtain ⟨H, hH⟩ := hhyp (e + 1) (Nat.succ_pos e) le_rfl γ_top hγ_pos
        let K_add : ℕ := (e + 1) * (H + 1)
        have hK_pos : 0 < K_add := Nat.mul_pos (Nat.succ_pos e) (Nat.succ_pos H)
        obtain ⟨B_rec, hB_rec⟩ := ih_a (m_low + K_add)
        refine ⟨max (a + 1 + B_low) B_rec, fun n hn T L hT hL ↦ ?_⟩
        by_cases hreg_top :
            ∀ c : Fin (a + 1) → ZMod p, (∃ i, c i ≠ 0) →
              (∑ i, C (c i) * T i).totalDegree = e + 1 ∧
              ‖ZMod.polyBoxAvg Finset.univ 1
                (multiDiffPolyFlat (e + 1) (∑ i, C (c i) * T i))‖ < γ_top
        · obtain ⟨r, R_low, hrB, hreg_low, hRlow_deg, hLexp⟩ := hB_low n hn L hL
          let M := (a + 1) + r
          let R : Fin M → MvPolynomial (Fin n) (ZMod p) := Fin.append T R_low
          refine ⟨M, R, (Nat.add_le_add_left hrB (a + 1)).trans (le_max_left _ _), ?_, ?_, ?_, ?_⟩
          · refine ⟨fun j ↦ ?_, fun e' he' c hc hne ↦ ?_⟩
            · refine Fin.addCases (fun i ↦ ?_) (fun k ↦ ?_) j
              · simp [R, hT i]
              · simp [R, hreg_low.1 k]
            · have hR_top (i : Fin (a + 1)) : (R (Fin.castAdd r i)).totalDegree = e + 1 := by
                simp [R, hT i]
              have hR_bot (k : Fin r) : (R (Fin.natAdd (a + 1) k)).totalDegree ≤ e := by
                simp [R, hRlow_deg k]
              by_cases heq : e' = e + 1
              · subst heq
                have hc_bot (k : Fin r) : c (Fin.natAdd (a + 1) k) = 0 := by
                  by_contra hck
                  have h1 := hc (Fin.natAdd (a + 1) k) hck
                  have h2 := hR_bot k
                  omega
                let c_top : Fin (a + 1) → ZMod p := fun i ↦ c (Fin.castAdd r i)
                have hne_top : ∃ i, c_top i ≠ 0 := by
                  rcases hne with ⟨j, hj⟩
                  refine Fin.addCases (fun i h ↦ ⟨i, h⟩) (fun k h ↦ absurd (hc_bot k) h) j hj
                have hsum_eq :
                    (∑ j : Fin M, C (c j) * R j) = ∑ i : Fin (a + 1), C (c_top i) * T i := by
                  rw [Fin.sum_univ_add]
                  have hbot0 : (∑ k : Fin r, C (c (Fin.natAdd (a + 1) k)) *
                      R (Fin.natAdd (a + 1) k)) = 0 :=
                    Finset.sum_eq_zero fun k _ ↦ by rw [hc_bot k, map_zero, zero_mul]
                  rw [hbot0, add_zero]
                  refine Finset.sum_congr rfl fun i _ ↦ ?_
                  simp [R, c_top]
                rw [hsum_eq]
                obtain ⟨hd_eq, hbias_lt⟩ := hreg_top c_top hne_top
                exact ⟨hd_eq, hbias_lt.trans_le (hδ_anti (Nat.add_le_add_left hrB (a + 1)))⟩
              · have he'_le : e' ≤ e := by
                  rcases hne with ⟨j, hj⟩
                  have hdj := hc j hj
                  have hle : (R j).totalDegree ≤ e + 1 :=
                    Fin.addCases (fun i ↦ by simp [R, hT i])
                      (fun k ↦ by
                        simp only [R, Fin.append_right]
                        exact (hRlow_deg k).trans (Nat.le_succ e)) j
                  omega
                have hc_top (i : Fin (a + 1)) : c (Fin.castAdd r i) = 0 := by
                  by_contra hci
                  have h1 := hc (Fin.castAdd r i) hci
                  have h2 := hR_top i
                  omega
                let c_bot : Fin r → ZMod p := fun k ↦ c (Fin.natAdd (a + 1) k)
                have hne_bot : ∃ k, c_bot k ≠ 0 := by
                  rcases hne with ⟨j, hj⟩
                  refine Fin.addCases (fun i h ↦ absurd (hc_top i) h) (fun k h ↦ ⟨k, h⟩) j hj
                have hc_bot_deg (k : Fin r) (hck : c_bot k ≠ 0) :
                    (R_low k).totalDegree = e' := by
                  have h1 := hc (Fin.natAdd (a + 1) k) hck
                  simpa [R] using h1
                have hsum_eq :
                    (∑ j : Fin M, C (c j) * R j) = ∑ k : Fin r, C (c_bot k) * R_low k := by
                  rw [Fin.sum_univ_add]
                  have htop0 : (∑ i : Fin (a + 1), C (c (Fin.castAdd r i)) *
                      R (Fin.castAdd r i)) = 0 :=
                    Finset.sum_eq_zero fun i _ ↦ by rw [hc_top i, map_zero, zero_mul]
                  rw [htop0, zero_add]
                  refine Finset.sum_congr rfl fun k _ ↦ ?_
                  simp [R, c_bot]
                rw [hsum_eq]
                exact hreg_low.2 e' he' c_bot hc_bot_deg hne_bot
          · intro j
            refine Fin.addCases (fun i ↦ ?_) (fun k ↦ ?_) j
            · simp [R, hT i]
            · simp only [R, Fin.append_right]
              exact (hRlow_deg k).trans (Nat.le_succ e)
          · intro i
            exact ⟨X (Fin.castAdd r i), by simp [R]⟩
          · intro i
            obtain ⟨Ψ, hΨ⟩ := hLexp i
            refine ⟨rename (Fin.natAdd (a + 1)) Ψ, ?_⟩
            rw [hΨ, aeval_rename]
            congr 1
            ext k
            simp [R]
        · push Not at hreg_top
          obtain ⟨c, ⟨i₀, hi₀⟩, hbad⟩ := hreg_top
          let S : MvPolynomial (Fin n) (ZMod p) := ∑ i : Fin (a + 1), C (c i) * T i
          have hS_deg : S.totalDegree ≤ e + 1 := by
            refine (totalDegree_finsetSum_le _ _).trans (Finset.sup_le fun i _ ↦ ?_)
            exact (totalDegree_mul _ _).trans (by simp [hT i])
          have hex_U :
              ∃ (U : Fin K_add → MvPolynomial (Fin n) (ZMod p))
                (Ψ_S : MvPolynomial (Fin K_add) (ZMod p)),
                (∀ k, (U k).totalDegree ≤ e) ∧ S = aeval U Ψ_S := by
            by_cases hS_lt : S.totalDegree ≤ e
            · refine ⟨fun k ↦ if k.1 = 0 then S else 0, X ⟨0, hK_pos⟩, fun k ↦ ?_, by simp⟩
              dsimp only
              split_ifs
              · exact hS_lt
              · simp
            · have hS_eq : S.totalDegree = e + 1 := by omega
              have hbias_ge :
                  γ_top ≤ ‖ZMod.polyBoxAvg Finset.univ 1 (multiDiffPolyFlat (e + 1) S)‖ :=
                hbad hS_eq
              by_cases he0 : e = 0
              · subst he0
                have hS0 :=
                  totalDegree_zero_of_multiDiffPolyFlat_one_bias hS_deg hγ_pos hbias_ge
                omega
              · have hmd_deg : (multiDiffPolyFlat (e + 1) S).totalDegree ≤ e + 1 :=
                  (totalDegree_multiDiffPolyFlat_le (e + 1) S).trans hS_deg
                have hmn1 : 1 ≤ (e + 1) * n := Nat.mul_pos (Nat.succ_pos e) hn
                have hrk_flat : polyRank e (multiDiffPolyFlat (e + 1) S) ≤ H :=
                  hH ((e + 1) * n) hmn1 (multiDiffPolyFlat (e + 1) S) hmd_deg hbias_ge
                have hrk_md : polyRank e (multiDiffPoly (e + 1) S) ≤ H :=
                  (polyRank_multiDiffPoly_le_flat (e + 1) e S).trans hrk_flat
                have hrk_S : polyRank e S ≤ H + 1 :=
                  polyRank_le_of_multiDiffPoly (Nat.succ_pos e) hep hS_deg hrk_md
                obtain ⟨m', U', Ψ', hm'_le, hU'_deg, hS_eq'⟩ :=
                  exists_poly_comp_of_polyRank_le' (d := e + 1) (by omega) hS_deg hrk_S
                let U : Fin K_add → MvPolynomial (Fin n) (ZMod p) :=
                  fun k ↦ if h : k.1 < m' then U' ⟨k.1, h⟩ else 0
                let emb : Fin m' → Fin K_add := fun j ↦ ⟨j.1, j.2.trans_le hm'_le⟩
                refine ⟨U, rename emb Ψ', fun k ↦ ?_, ?_⟩
                · simp only [U]
                  split_ifs with h
                  · exact hU'_deg _
                  · simp
                · rw [hS_eq', aeval_rename]
                  congr 1
                  ext j
                  simp [U, emb, j.2]
          obtain ⟨U, Ψ_S, hU_deg, hS_eq⟩ := hex_U
          let T' : Fin a → MvPolynomial (Fin n) (ZMod p) := fun i ↦ T (i₀.succAbove i)
          let L' : Fin (m_low + K_add) → MvPolynomial (Fin n) (ZMod p) := Fin.append L U
          have hT' : ∀ i, (T' i).totalDegree = e + 1 := fun i ↦ hT _
          have hL' : ∀ i, (L' i).totalDegree ≤ e :=
            fun i ↦ Fin.addCases (fun j ↦ by simp [L', hL j]) (fun k ↦ by simp [L', hU_deg k]) i
          obtain ⟨M, R, hMB, hreg, hRdeg, hT'exp, hL'exp⟩ := hB_rec n hn T' L' hT' hL'
          refine ⟨M, R, hMB.trans (le_max_right _ _), hreg, hRdeg, fun i ↦ ?_, fun i ↦ ?_⟩
          · by_cases hi : i = i₀
            · rw [hi]
              choose Ψ_U hΨ_U using fun k ↦ hL'exp (Fin.natAdd m_low k)
              choose Ψ_T' hΨ_T' using hT'exp
              have hS_R : S = aeval R (aeval Ψ_U Ψ_S) := by
                have hUeq : U = fun k ↦ aeval R (Ψ_U k) :=
                  funext fun k ↦ by simpa [L'] using hΨ_U k
                rw [hS_eq, ← aeval_comp_eq, ← hUeq]
              have hT_other :
                  (∑ j : Fin a, C (c (i₀.succAbove j)) * T' j) =
                    aeval R (∑ j : Fin a, C (c (i₀.succAbove j)) * Ψ_T' j) := by
                simp only [map_sum, map_mul, aeval_C, algebraMap_eq]
                exact Finset.sum_congr rfl fun j _ ↦ by rw [← hΨ_T' j]
              have hsplit_S :
                  S = C (c i₀) * T i₀ + ∑ j : Fin a, C (c (i₀.succAbove j)) * T' j := by
                simpa [S, T'] using Fin.sum_univ_succAbove (fun i ↦ C (c i) * T i) i₀
              have hTi0 :
                  T i₀ = C (c i₀)⁻¹ * (S - ∑ j : Fin a, C (c (i₀.succAbove j)) * T' j) := by
                rw [hsplit_S, add_sub_cancel_right, ← mul_assoc, ← map_mul,
                  inv_mul_cancel₀ hi₀, map_one, one_mul]
              refine ⟨C (c i₀)⁻¹ * (aeval Ψ_U Ψ_S -
                ∑ j : Fin a, C (c (i₀.succAbove j)) * Ψ_T' j), ?_⟩
              rw [hTi0, map_mul, aeval_C, algebraMap_eq, map_sub, hS_R, hT_other]
            · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hi
              exact hT'exp j
          · simpa [L'] using hL'exp (Fin.castAdd K_add i)
    classical
    choose B_aux hB_aux using haux
    refine ⟨(Finset.range (m + 1)).sup (fun a ↦ B_aux a (m - a)), fun n hn Q hQ ↦ ?_⟩
    let top := Finset.univ.filter fun i : Fin m ↦ (Q i).totalDegree = e + 1
    let low := Finset.univ.filter fun i : Fin m ↦ (Q i).totalDegree ≤ e
    have hdisj : Disjoint top low := Finset.disjoint_left.mpr fun i h1 h2 ↦ by
      rw [Finset.mem_filter] at h1 h2; omega
    have hunion : top ∪ low = Finset.univ := Finset.ext fun i ↦ by
      simp only [top, low, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
        true_and, iff_true]
      have := hQ i; omega
    have hcard_sum : #top + #low = m := by
      rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fin]
    have htop_le : #top ≤ m := by omega
    have hlow_eq : #low = m - #top := by omega
    let eq_top : Fin #top ≃ top := top.equivFin.symm
    let eq_low : Fin (m - #top) ≃ low := (finCongr hlow_eq.symm).trans low.equivFin.symm
    let T : Fin #top → MvPolynomial (Fin n) (ZMod p) := fun j ↦ Q (eq_top j).1
    let L : Fin (m - #top) → MvPolynomial (Fin n) (ZMod p) := fun j ↦ Q (eq_low j).1
    have hT : ∀ j, (T j).totalDegree = e + 1 := fun j ↦ (Finset.mem_filter.mp (eq_top j).2).2
    have hL : ∀ j, (L j).totalDegree ≤ e := fun j ↦ (Finset.mem_filter.mp (eq_low j).2).2
    obtain ⟨M, R, hMB, hreg, hRdeg, hTexp, hLexp⟩ := hB_aux #top (m - #top) n hn T L hT hL
    have hB_le : B_aux #top (m - #top) ≤
        (Finset.range (m + 1)).sup (fun a ↦ B_aux a (m - a)) :=
      Finset.le_sup (f := fun a ↦ B_aux a (m - a)) (Finset.mem_range.mpr (by omega))
    refine ⟨M, R, hMB.trans hB_le, hreg, hRdeg, fun i ↦ ?_⟩
    by_cases hi : (Q i).totalDegree = e + 1
    · have hmem : i ∈ top := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩
      obtain ⟨Ψ, hΨ⟩ := hTexp (eq_top.symm ⟨i, hmem⟩)
      exact ⟨Ψ, by simpa [T] using hΨ⟩
    · have hmem : i ∈ low := Finset.mem_filter.mpr ⟨Finset.mem_univ i, by have := hQ i; omega⟩
      obtain ⟨Ψ, hΨ⟩ := hLexp (eq_low.symm ⟨i, hmem⟩)
      exact ⟨Ψ, by simpa [L] using hΨ⟩

end FactorRegularization

end PaperLib.Combinatorics.PolynomialRank
