module

public import PaperLib.Algebra.ClusterAlgebra.FiniteTypeBackward
public import PaperLib.Algebra.ClusterAlgebra.GeometricLaurent
public import PaperLib.Algebra.ClusterAlgebra.TruncatedLaurent

import PaperLib.Algebra.ClusterAlgebra.Duality
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Rat.Cast.CharZero
import Mathlib.RingTheory.AlgebraicIndependent.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Chamber Uniqueness of Cluster Variables and Finiteness of Finite-Type Cluster Algebras

This module proves that cluster variables of a skew-symmetric cluster seed are uniquely determined
by the `c`-matrix of the corresponding tropical `y`-seed, and combines this with
`PaperLib.ClusterAlgebra.finite_cMatrix_of_acyclic_posDef` to prove the backward direction of the
Fomin--Zelevinsky finite-type classification:

1. `PaperLib.ClusterAlgebra.universalGeometricSeed_x_eq_of_cMatrix_eq`: for the universal geometric
   seed on the principal wide matrix `W₀ = [B₀ | -I]`, equal `c`-matrices imply identical cluster
   tuples in `FractionRing (MvPolynomial (I ⊕ I) ℤ)`.
2. `PaperLib.ClusterAlgebra.clusterSeed_x_eq_of_cMatrix_eq`: specializing `f ↦ 1`, for any
   coefficient-free skew-symmetric cluster seed `s₀` with algebraically independent initial cluster
   variables over `ℚ`, equal `c`-matrices imply `(s₀.mutateWord w₁).x = (s₀.mutateWord w₂).x`.
3. `PaperLib.ClusterAlgebra.finite_clusterVariables_of_acyclic_posDef`: every skew-symmetric
   cluster seed whose diagram graph is acyclic and whose Cartan counterpart is positive definite
   has only finitely many cluster variables.

## References

* S. Fomin and A. Zelevinsky, *Cluster algebras II: Finite type classification*,
  Invent. Math. **154** (2003), no. 1, 63--121, Theorem 1.4.
  DOI: `10.1007/s00222-003-0302-y`.
* M. Gross, P. Hacking, S. Keel, and M. Kontsevich, *Canonical bases for cluster algebras*,
  J. Amer. Math. Soc. **31** (2018), no. 2, 497--608, Theorem 1.24, Section 5, and Corollary 5.5.
  DOI: `10.1090/jams/890`.
-/

public section

namespace PaperLib.ClusterAlgebra

open Matrix TauCeti _root_.ClusterAlgebra

/-! ### 1. Principal Wide Matrix and Universal Matching Predicate -/

section PrincipalWide

/-- The wide extended exchange matrix `W₀ = [B₀ | -I]` on `I × (I ⊕ I)` attached to a square
exchange matrix `B₀`. -/
@[expose] def principalWideMatrix {I : Type*} [DecidableEq I] (B₀ : Matrix I I ℤ) :
    Matrix I (I ⊕ I) ℤ :=
  Matrix.of fun i ↦ Sum.elim (B₀ i) ((-1 : Matrix I I ℤ) i)

private lemma principalPart_principalWideMatrix {I : Type*} [DecidableEq I] (B₀ : Matrix I I ℤ) :
    _root_.ClusterAlgebra.principalPart (principalWideMatrix B₀) = B₀ := by
  ext i j; rfl

private lemma algebraicIndependent_int_congr {ι F : Type*} {z : ι → F}
    {r₁ r₂ : CommRing F} (hr : r₁ = r₂)
    {a₁ : @Algebra ℤ F _ r₁.toSemiring} {a₂ : @Algebra ℤ F _ r₂.toSemiring}
    (h : @AlgebraicIndependent ι ℤ F z _ r₁ a₁) :
    @AlgebraicIndependent ι ℤ F z _ r₂ a₂ := by
  subst hr
  obtain rfl : a₁ = a₂ := by
    let _ := r₁
    exact Algebra.algebra_ext a₁ a₂ fun _ ↦ by
      rw [RingHom.eq_intCast' (@algebraMap ℤ F _ r₁.toSemiring a₁),
        RingHom.eq_intCast' (@algebraMap ℤ F _ r₁.toSemiring a₂)]
  exact h

private lemma universalGeometricSeed_mutateWord_x_ne_zero {I : Type*} [Fintype I] [DecidableEq I]
    {B₀ : Matrix I I ℤ} (hSkew : B₀ᵀ = -B₀) (u : List I) (k : I) :
    ((_root_.ClusterAlgebra.universalGeometricSeed (principalWideMatrix B₀)).mutateWord u).x k ≠
      0 := by
  have hhd : (_root_.ClusterAlgebra.principalPart
      (principalWideMatrix B₀)).IsSkewSymmetrizer (fun _ ↦ 1) := by
    rw [principalPart_principalWideMatrix]; exact isSkewSymmetrizer_ones_of_skew hSkew
  have h0 : @AlgebraicIndependent (I ⊕ I) ℤ (FractionRing (MvPolynomial (I ⊕ I) ℤ))
      (Sum.elim (_root_.ClusterAlgebra.universalGeometricSeed (principalWideMatrix B₀)).x
        (_root_.ClusterAlgebra.universalGeometricSeed (principalWideMatrix B₀)).f)
      _ (FractionRing.field (MvPolynomial (I ⊕ I) ℤ)).toCommRing
      (Ring.toIntAlgebra (FractionRing (MvPolynomial (I ⊕ I) ℤ))) :=
    algebraicIndependent_int_congr rfl
      (_root_.ClusterAlgebra.algebraicIndependent_universalGeometricSeed (principalWideMatrix B₀))
  have hu := @GeometricSeed.algebraicIndependent_mutateWord I I
    (FractionRing (MvPolynomial (I ⊕ I) ℤ)) _ _ _ (FractionRing.field _)
    (_root_.ClusterAlgebra.universalGeometricSeed (principalWideMatrix B₀)) (fun _ ↦ 1) hhd h0 u
  exact @GeometricSeed.x_ne_zero_of_algebraicIndependent ℤ I I _ _ _ (Ring.toIntAlgebra _) _ _ hu k

private lemma universalGeometricSeed_principalWide_B {I : Type*} [Fintype I] [DecidableEq I]
    {B₀ : Matrix I I ℤ} (hSkew : B₀ᵀ = -B₀) (w : List I) :
    (∀ i j : I,
      ((_root_.ClusterAlgebra.universalGeometricSeed (principalWideMatrix B₀)).mutateWord w).B
        i (Sum.inl j) = (ySeedAtWord B₀ w).exchange i j) ∧
    (∀ i j : I,
      ((_root_.ClusterAlgebra.universalGeometricSeed (principalWideMatrix B₀)).mutateWord w).B
        i (Sum.inr j) = -(ySeedAtWord B₀ w).cMatrix i j) := by
  have hB₀ : B₀.IsSkewSymmetrizer (fun _ ↦ 1) := isSkewSymmetrizer_ones_of_skew hSkew
  induction w using List.reverseRecOn with
  | nil =>
    refine ⟨fun i j ↦ rfl, fun i j ↦ ?_⟩
    simp [principalWideMatrix, Matrix.one_apply]
  | append_singleton u k ih =>
    rcases ih with ⟨hBl, hBr⟩
    rw [_root_.ClusterAlgebra.GeometricSeed.mutateWord_append,
      _root_.ClusterAlgebra.GeometricSeed.mutateWord_singleton, ySeedAtWord_append_singleton]
    set Y := ySeedAtWord B₀ u
    have hSkew_u : Y.exchangeᵀ = -Y.exchange := by
      have := hB₀.matrixAtWord u
      ext i j
      have hEx : Y.exchange = matrixAtWord B₀ u := ySeedAtWord_exchange B₀ u
      rw [hEx]
      simpa using this.mul_apply j i
    have hsc : IsSignCoherentVec (Y.cMatrix k) :=
      isSignCoherentVec_cMatrix_of_isSkewSymmetrizer hB₀ u k
    refine ⟨fun i j ↦ ?_, fun i j ↦ ?_⟩
    · simp only [_root_.ClusterAlgebra.GeometricSeed.mutate_B, TropicalYSeed.mutate_exchange,
        _root_.ClusterAlgebra.wideMatrixMutation_apply_inl]
      by_cases hi : i = k
      · subst hi; simp [squareMatrixMutation_apply_row, hBl]
      · by_cases hj : j = k
        · subst hj; simp [squareMatrixMutation_apply_col, hBl]
        · simp only [hi, hj, or_self, ↓reduceIte, squareMatrixMutation_apply_of_ne hi hj, hBl]
    · simp only [_root_.ClusterAlgebra.GeometricSeed.mutate_B, TropicalYSeed.mutate_cMatrix,
        _root_.ClusterAlgebra.wideMatrixMutation_apply_inr, cMatrixMutation_apply]
      by_cases hi : i = k
      · subst hi; simp [hBr]
      · simp only [hi, ↓reduceIte, hBl, hBr]
        have hBik : Y.exchange i k = -Y.exchange k i := by
          have := congr_fun (congr_fun hSkew_u k) i
          simpa using this
        rw [hBik]
        rcases isSignCoherentVec_iff.mp hsc with hpos | hneg
        · have hne : Y.cMatrix k ≠ 0 := ySeedAtWord_cMatrix_ne_zero B₀ u k
          have hsign : cVectorSign (Y.cMatrix k) = 1 := by
            refine cVectorSign_eq_one_iff.mpr ?_
            by_contra hall; push Not at hall
            exact hne (funext fun m ↦ le_antisymm (hall m) (hpos m))
          have h1 : (-Y.cMatrix k j)⁺ = 0 := posPart_eq_zero.mpr (by linarith [hpos j])
          have h2 : (-Y.cMatrix k j)⁻ = Y.cMatrix k j := by
            rw [negPart_neg, posPart_eq_self.mpr (hpos j)]
          rw [hsign, one_mul, h1, h2, mul_zero, add_zero, negPart_neg]; ring
        · have hsign : cVectorSign (Y.cMatrix k) = -1 := cVectorSign_eq_neg_one_iff.mpr hneg
          have h1 : (-Y.cMatrix k j)⁺ = -Y.cMatrix k j :=
            posPart_eq_self.mpr (by linarith [hneg j])
          have h2 : (-Y.cMatrix k j)⁻ = 0 := negPart_eq_zero.mpr (by linarith [hneg j])
          rw [hsign, neg_one_mul, h1, h2, mul_zero, sub_zero]; ring

/-- Universal-seed Laurent matching predicate `MatchesTrunc B₀ L y u`: `y` admits a polynomial
over initial-cluster-monomial representation `P / x^e` whose truncated series in `TruncLaurent I L`
equals `u`. -/
private def MatchesTrunc {I : Type*} [Fintype I] [DecidableEq I] (B₀ : Matrix I I ℤ) (L : ℕ)
    (y : FractionRing (MvPolynomial (I ⊕ I) ℤ)) (u : TruncLaurent I L) : Prop :=
  ∃ (P : MvPolynomial (I ⊕ I) ℤ) (e : I → ℕ),
    y = algebraMap (MvPolynomial (I ⊕ I) ℤ) _ P /
        ∏ k : I, (_root_.ClusterAlgebra.universalGeometricSeed (principalWideMatrix B₀)).x k ^ e k ∧
    u * xMonomial L (toIntVec e) = mvPolyToTrunc L P

private lemma prod_univ_x_eq_algebraMap {I : Type*} [Fintype I] [DecidableEq I]
    (B₀ : Matrix I I ℤ) (e : I → ℕ) :
    (∏ k : I, (_root_.ClusterAlgebra.universalGeometricSeed (principalWideMatrix B₀)).x k ^ e k) =
      algebraMap (MvPolynomial (I ⊕ I) ℤ) _ (∏ k : I, MvPolynomial.X (Sum.inl k) ^ e k) := by
  simp [map_prod, map_pow]

private lemma prod_univ_x_ne_zero {I : Type*} [Fintype I] [DecidableEq I]
    (B₀ : Matrix I I ℤ) (e : I → ℕ) :
    (∏ k : I, (_root_.ClusterAlgebra.universalGeometricSeed (principalWideMatrix B₀)).x k ^ e k) ≠
      0 := by
  refine Finset.prod_ne_zero_iff.mpr fun k _ ↦ pow_ne_zero _ ?_
  intro h0
  simp at h0

private lemma mvPolyToTrunc_prod_X_inl {I : Type*} [Fintype I] [DecidableEq I] (L : ℕ)
    (e : I → ℕ) :
    mvPolyToTrunc L (∏ k : I, MvPolynomial.X (Sum.inl k) ^ e k) = xMonomial L (toIntVec e) := by
  rw [map_prod]
  simp only [map_pow, mvPolyToTrunc_X_inl]
  exact prod_xMonomial L e

private lemma matchesTrunc_unique {I : Type*} [Fintype I] [DecidableEq I] {B₀ : Matrix I I ℤ}
    {L : ℕ} {y : FractionRing (MvPolynomial (I ⊕ I) ℤ)} {u₁ u₂ : TruncLaurent I L}
    (h₁ : MatchesTrunc B₀ L y u₁) (h₂ : MatchesTrunc B₀ L y u₂) : u₁ = u₂ := by
  obtain ⟨P₁, e₁, hy₁, hu₁⟩ := h₁
  obtain ⟨P₂, e₂, hy₂, hu₂⟩ := h₂
  have hdiv : algebraMap (MvPolynomial (I ⊕ I) ℤ) _ P₁ /
      ∏ k : I, (_root_.ClusterAlgebra.universalGeometricSeed (principalWideMatrix B₀)).x k ^ e₁ k =
      algebraMap (MvPolynomial (I ⊕ I) ℤ) _ P₂ /
      ∏ k : I, (_root_.ClusterAlgebra.universalGeometricSeed (principalWideMatrix B₀)).x k ^ e₂ k :=
    hy₁.symm.trans hy₂
  rw [div_eq_div_iff (prod_univ_x_ne_zero B₀ e₁) (prod_univ_x_ne_zero B₀ e₂),
    prod_univ_x_eq_algebraMap, prod_univ_x_eq_algebraMap, ← map_mul, ← map_mul] at hdiv
  have hPeq : P₁ * (∏ k : I, MvPolynomial.X (Sum.inl k) ^ e₂ k) =
      P₂ * (∏ k : I, MvPolynomial.X (Sum.inl k) ^ e₁ k) :=
    IsFractionRing.injective _ _ hdiv
  have hT := congrArg (mvPolyToTrunc L) hPeq
  rw [map_mul, map_mul, mvPolyToTrunc_prod_X_inl, mvPolyToTrunc_prod_X_inl, ← hu₁, ← hu₂] at hT
  have hmul : xMonomial L (toIntVec e₁ + toIntVec e₂) * u₁ =
      xMonomial L (toIntVec e₁ + toIntVec e₂) * u₂ := by
    rw [xMonomial_add]
    calc xMonomial L (toIntVec e₁) * xMonomial L (toIntVec e₂) * u₁
        = u₁ * xMonomial L (toIntVec e₁) * xMonomial L (toIntVec e₂) := by ring
      _ = u₂ * xMonomial L (toIntVec e₂) * xMonomial L (toIntVec e₁) := hT
      _ = xMonomial L (toIntVec e₁) * xMonomial L (toIntVec e₂) * u₂ := by ring
  exact truncLaurent_mul_left_cancel (xMonomial_coeff_zero L (toIntVec e₁ + toIntVec e₂)) hmul

private lemma matchesTrunc_one {I : Type*} [Fintype I] [DecidableEq I] (B₀ : Matrix I I ℤ)
    (L : ℕ) : MatchesTrunc B₀ L 1 1 :=
  ⟨1, 0, by simp, by simp [xMonomial_zero]⟩

private lemma matchesTrunc_x {I : Type*} [Fintype I] [DecidableEq I] (B₀ : Matrix I I ℤ)
    (L : ℕ) (i : I) :
    MatchesTrunc B₀ L
      ((_root_.ClusterAlgebra.universalGeometricSeed (principalWideMatrix B₀)).x i)
      (xMonomial L (Pi.single i 1)) :=
  ⟨MvPolynomial.X (Sum.inl i), 0, by simp, by simp [xMonomial_zero, mvPolyToTrunc_X_inl]⟩

private lemma matchesTrunc_f {I : Type*} [Fintype I] [DecidableEq I] (B₀ : Matrix I I ℤ)
    (L : ℕ) (i : I) :
    MatchesTrunc B₀ L
      ((_root_.ClusterAlgebra.universalGeometricSeed (principalWideMatrix B₀)).f i)
      (fMonomial L (Pi.single i 1)) :=
  ⟨MvPolynomial.X (Sum.inr i), 0, by simp, by simp [xMonomial_zero, mvPolyToTrunc_X_inr]⟩

private lemma matchesTrunc_mul {I : Type*} [Fintype I] [DecidableEq I] {B₀ : Matrix I I ℤ}
    {L : ℕ} {y₁ y₂ : FractionRing (MvPolynomial (I ⊕ I) ℤ)} {u₁ u₂ : TruncLaurent I L}
    (h₁ : MatchesTrunc B₀ L y₁ u₁) (h₂ : MatchesTrunc B₀ L y₂ u₂) :
    MatchesTrunc B₀ L (y₁ * y₂) (u₁ * u₂) := by
  obtain ⟨P₁, e₁, hy₁, hu₁⟩ := h₁
  obtain ⟨P₂, e₂, hy₂, hu₂⟩ := h₂
  refine ⟨P₁ * P₂, e₁ + e₂, ?_, ?_⟩
  · rw [hy₁, hy₂, div_mul_div_comm, map_mul]
    congr 1
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun k _ ↦ (pow_add _ _ _).symm
  · have hto : toIntVec (e₁ + e₂) = toIntVec e₁ + toIntVec e₂ := by
      ext i; simp [toIntVec_apply]
    rw [hto, xMonomial_add, map_mul, ← hu₁, ← hu₂]; ring

private lemma matchesTrunc_add {I : Type*} [Fintype I] [DecidableEq I] {B₀ : Matrix I I ℤ}
    {L : ℕ} {y₁ y₂ : FractionRing (MvPolynomial (I ⊕ I) ℤ)} {u₁ u₂ : TruncLaurent I L}
    (h₁ : MatchesTrunc B₀ L y₁ u₁) (h₂ : MatchesTrunc B₀ L y₂ u₂) :
    MatchesTrunc B₀ L (y₁ + y₂) (u₁ + u₂) := by
  obtain ⟨P₁, e₁, hy₁, hu₁⟩ := h₁
  obtain ⟨P₂, e₂, hy₂, hu₂⟩ := h₂
  refine ⟨P₁ * (∏ k : I, MvPolynomial.X (Sum.inl k) ^ e₂ k) +
      P₂ * (∏ k : I, MvPolynomial.X (Sum.inl k) ^ e₁ k), e₁ + e₂, ?_, ?_⟩
  · rw [hy₁, hy₂, div_add_div _ _ (prod_univ_x_ne_zero B₀ e₁) (prod_univ_x_ne_zero B₀ e₂),
      map_add, map_mul, map_mul, ← prod_univ_x_eq_algebraMap B₀, ← prod_univ_x_eq_algebraMap B₀]
    congr 1
    · rw [mul_comm (∏ k : I, _)]
    · rw [← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun k _ ↦ (pow_add _ _ _).symm
  · have hto : toIntVec (e₁ + e₂) = toIntVec e₁ + toIntVec e₂ := by
      ext i; simp [toIntVec_apply]
    rw [hto, xMonomial_add, map_add, map_mul, map_mul, mvPolyToTrunc_prod_X_inl,
      mvPolyToTrunc_prod_X_inl, ← hu₁, ← hu₂]; ring

private lemma matchesTrunc_pow {I : Type*} [Fintype I] [DecidableEq I] {B₀ : Matrix I I ℤ}
    {L : ℕ} {y : FractionRing (MvPolynomial (I ⊕ I) ℤ)} {u : TruncLaurent I L}
    (h : MatchesTrunc B₀ L y u) (k : ℕ) : MatchesTrunc B₀ L (y ^ k) (u ^ k) := by
  induction k with
  | zero => simpa using matchesTrunc_one B₀ L
  | succ k ih => rw [pow_succ, pow_succ]; exact matchesTrunc_mul ih h

private lemma matchesTrunc_prod {I : Type*} [Fintype I] [DecidableEq I] {B₀ : Matrix I I ℤ}
    {L : ℕ} {α : Type*} (s : Finset α)
    {y : α → FractionRing (MvPolynomial (I ⊕ I) ℤ)} {u : α → TruncLaurent I L}
    (h : ∀ a ∈ s, MatchesTrunc B₀ L (y a) (u a)) :
    MatchesTrunc B₀ L (∏ a ∈ s, y a) (∏ a ∈ s, u a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using matchesTrunc_one B₀ L
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact matchesTrunc_mul (h a (Finset.mem_insert_self _ _))
      (ih fun b hb ↦ h b (Finset.mem_insert_of_mem hb))

private lemma matchesTrunc_of_div {I : Type*} [Fintype I] [DecidableEq I] (B₀ : Matrix I I ℤ)
    (L : ℕ) (P : MvPolynomial (I ⊕ I) ℤ) (e : I → ℕ) :
    MatchesTrunc B₀ L
      (algebraMap (MvPolynomial (I ⊕ I) ℤ) _ P /
        ∏ k : I, (_root_.ClusterAlgebra.universalGeometricSeed (principalWideMatrix B₀)).x k ^ e k)
      (mvPolyToTrunc L P * xMonomial L (-toIntVec e)) := by
  refine ⟨P, e, rfl, ?_⟩
  rw [mul_assoc, ← xMonomial_add, neg_add_cancel, xMonomial_zero, mul_one]

end PrincipalWide

/-! ### 2. Scattering Chamber Evaluation Theorem -/

section ChamberEval

/-- Upper bound on the `expDeg` of all `c`-vectors encountered along prefixes of `w`, defined by
structural recursion on the reversed list. -/
private def maxPrefixDegRev {I : Type*} [Fintype I] [DecidableEq I] (B₀ : Matrix I I ℤ) :
    List I → ℕ
  | [] => 1
  | k :: urev =>
    max (maxPrefixDegRev B₀ urev)
      (expDeg (absVec ((ySeedAtWord B₀ urev.reverse).cMatrix k)))

private def maxPrefixDeg {I : Type*} [Fintype I] [DecidableEq I] (B₀ : Matrix I I ℤ)
    (w : List I) : ℕ :=
  maxPrefixDegRev B₀ w.reverse

private lemma one_le_maxPrefixDeg {I : Type*} [Fintype I] [DecidableEq I] (B₀ : Matrix I I ℤ)
    (w : List I) : 1 ≤ maxPrefixDeg B₀ w := by
  induction w using List.reverseRecOn with
  | nil => simp [maxPrefixDeg, maxPrefixDegRev]
  | append_singleton u k ih =>
    simp only [maxPrefixDeg, List.reverse_append, List.reverse_cons, List.reverse_nil,
      List.nil_append, List.singleton_append, maxPrefixDegRev]
    exact le_trans ih (le_max_left _ _)

private lemma maxPrefixDeg_append_singleton {I : Type*} [Fintype I] [DecidableEq I]
    (B₀ : Matrix I I ℤ) (u : List I) (k : I) :
    maxPrefixDeg B₀ (u ++ [k]) =
      max (maxPrefixDeg B₀ u) (expDeg (absVec ((ySeedAtWord B₀ u).cMatrix k))) := by
  simp [maxPrefixDeg, maxPrefixDegRev]

/-- Existence of a generic point in `clusterFacet` straddled by adjacent chambers on opposite sides
of the facet, lying inside the two adjacent cluster cones `wm` and `wm ++ [Sum.inl k]`. -/
private lemma exists_generic_clusterFacet_point {I : Type*} [Fintype I] [DecidableEq I]
    {B₀ : Matrix I I ℤ} (hSkew : B₀ᵀ = -B₀) (w : List I) (k : I) {L : ℕ}
    (hdeg : expDeg (absVec ((ySeedAtWord B₀ w).cMatrix k)) ≤ L) :
    let Bm := unimodularLiftMatrix B₀
    let dm := unimodularLiftSymmetrizer (fun _ : I ↦ (1 : ℤ))
    let wm := w.map Sum.inl
    let am := absVec ((ySeedAtWord Bm wm).cMatrix (Sum.inl k))
    ∃ (q₀ q₁ q₂ : I ⊕ I → ℚ)
      (hq₁_ne : ∀ b ∈ primVecs (I ⊕ I) L, dotQ dm b q₁ ≠ 0)
      (hq₂_ne : ∀ b ∈ primVecs (I ⊕ I) L, dotQ dm b q₂ ≠ 0),
      q₀ ∈ clusterFacet dm Bm wm (Sum.inl k) ∧
      (∀ b ∈ primVecs (I ⊕ I) L, b ≠ am → dotQ dm b q₀ ≠ 0) ∧
      Adjacent (primVecs (I ⊕ I) L) dm am
        (chamberOfPoint (primVecs (I ⊕ I) L) dm hq₁_ne)
        (chamberOfPoint (primVecs (I ⊕ I) L) dm hq₂_ne) ∧
      (∀ b ∈ primVecs (I ⊕ I) L, b ≠ am →
        (chamberOfPoint (primVecs (I ⊕ I) L) dm hq₁_ne).sign b = decide (0 < dotQ dm b q₀)) ∧
      (if cVectorSign ((ySeedAtWord B₀ w).cMatrix k) = 1 then
        q₁ ∈ clusterCone dm Bm wm ∧ q₂ ∈ clusterCone dm Bm (wm ++ [Sum.inl k])
      else
        q₂ ∈ clusterCone dm Bm wm ∧ q₁ ∈ clusterCone dm Bm (wm ++ [Sum.inl k])) := by
  intro Bm dm wm am
  have hB₀ : B₀.IsSkewSymmetrizer (fun _ ↦ 1) := isSkewSymmetrizer_ones_of_skew hSkew
  have hBlift : Bm.IsSkewSymmetrizer dm := isSkewSymmetrizer_unimodularLiftMatrix hB₀
  have hsc_lift : IsSignCoherentVec ((ySeedAtWord Bm wm).cMatrix (Sum.inl k)) :=
    isSignCoherentVec_cMatrix_of_isSkewSymmetrizer hBlift wm (Sum.inl k)
  have hc_lift_ne : (ySeedAtWord Bm wm).cMatrix (Sum.inl k) ≠ 0 :=
    ySeedAtWord_cMatrix_ne_zero Bm wm (Sum.inl k)
  have hprim : IsPrimVec am := isPrimVec_absVec_cMatrix Bm wm (Sum.inl k)
  have ham_eq : am = Sum.elim (absVec ((ySeedAtWord B₀ w).cMatrix k)) 0 := by
    have hfull := ySeedAtWord_unimodularLift_map_inl_full B₀ w
    ext (i | i)
    · simp only [am, absVec_apply, Sum.elim_inl]; exact congrArg Int.natAbs (hfull.2.1 k i)
    · simp only [am, absVec_apply, Sum.elim_inr, Pi.zero_apply]
      rw [show (ySeedAtWord Bm wm).cMatrix (Sum.inl k) (Sum.inr i) = 0 from hfull.2.2.1 k i]
      rfl
  have ham_deg : expDeg am ≤ L := by
    rw [ham_eq]; simpa [expDeg_def, Fintype.sum_sum_type] using hdeg
  have ham_mem : am ∈ primVecs (I ⊕ I) L := mem_primVecs.mpr ⟨ham_deg, hprim⟩
  obtain ⟨q₀_init, hq₀_init⟩ := clusterFacet_nonempty hBlift.pos Bm wm (Sum.inl k)
  have hq₀_am : dotQ dm am q₀_init = 0 :=
    (dotQ_absVec_eq_zero_iff dm hc_lift_ne hsc_lift q₀_init).mpr
      (mem_clusterFacet_iff.mp hq₀_init).1
  let P : Finset (I ⊕ I → ℚ) :=
    (Finset.univ.erase (Sum.inl k)).image (fun r ↦ ratRow (ySeedAtWord Bm wm).cMatrix r)
  let P_mut : Finset (I ⊕ I → ℚ) :=
    (Finset.univ.erase (Sum.inl k)).image
      (fun r ↦ ratRow (ySeedAtWord Bm (wm ++ [Sum.inl k])).cMatrix r)
  let T : Finset (I ⊕ I → ℚ) :=
    ((primVecs (I ⊕ I) L).erase am).image toRatVec
  obtain ⟨q₀, hq₀_a, hq₀_P, hq₀_T⟩ :=
    exists_wall_point_avoiding hBlift.pos hprim.1 hq₀_am P T
      (fun p hp ↦ by
        rcases Finset.mem_image.mp hp with ⟨r, hr, rfl⟩
        exact ((mem_clusterFacet_iff.mp hq₀_init).2 r (Finset.mem_erase.mp hr).1).ne')
      (fun t ht ↦ by
        rcases Finset.mem_image.mp ht with ⟨b, hb, rfl⟩
        obtain ⟨hbne, hbA⟩ := Finset.mem_erase.mp hb
        exact toRatVec_ne_smul_of_prim hprim (primVecs_isPrimVec b hbA) hbne)
  have hq₀_facet : q₀ ∈ clusterFacet dm Bm wm (Sum.inl k) := by
    refine mem_clusterFacet_iff.mpr
      ⟨(dotQ_absVec_eq_zero_iff dm hc_lift_ne hsc_lift q₀).mp hq₀_a, fun r hrk ↦ ?_⟩
    exact (hq₀_P _ (Finset.mem_image.mpr
      ⟨r, Finset.mem_erase.mpr ⟨hrk, Finset.mem_univ r⟩, rfl⟩)).1
      ((mem_clusterFacet_iff.mp hq₀_init).2 r hrk)
  have hq₀_av : ∀ b ∈ primVecs (I ⊕ I) L, b ≠ am → dotQ dm b q₀ ≠ 0 := fun b hb hba ↦ by
    have h := hq₀_T (toRatVec b) (Finset.mem_image.mpr ⟨b, Finset.mem_erase.mpr ⟨hba, hb⟩, rfl⟩)
    rwa [weightedDotQ_toRatVec] at h
  have hq₀_mut_pos : ∀ r : I ⊕ I, r ≠ Sum.inl k →
      0 < weightedDotQ dm (ratRow (ySeedAtWord Bm (wm ++ [Sum.inl k])).cMatrix r) q₀ := by
    intro r hrk
    rw [ySeedAtWord_append_singleton, TropicalYSeed.mutate_cMatrix]
    have hrow : ratRow (cMatrixMutation (ySeedAtWord Bm wm).cMatrix
        (ySeedAtWord Bm wm).exchange (Sum.inl k)) r =
        ratRow (ySeedAtWord Bm wm).cMatrix r +
          (((cVectorSign ((ySeedAtWord Bm wm).cMatrix (Sum.inl k)) *
              (ySeedAtWord Bm wm).exchange (Sum.inl k) r)⁺ : ℤ) : ℚ) •
            ratRow (ySeedAtWord Bm wm).cMatrix (Sum.inl k) := by
      ext j; simp [ratRow_apply, cMatrixMutation_apply, hrk]
    rw [hrow, weightedDotQ_add_left, weightedDotQ_smul_left,
      (mem_clusterFacet_iff.mp hq₀_facet).1, mul_zero, add_zero]
    exact (mem_clusterFacet_iff.mp hq₀_facet).2 r hrk
  let U : Finset (I ⊕ I → ℚ) := T ∪ (P ∪ P_mut)
  have hq₀_U : ∀ u ∈ U, weightedDotQ dm u q₀ ≠ 0 := by
    intro u hu
    rcases Finset.mem_union.mp hu with hT | hPP
    · exact hq₀_T u hT
    · rcases Finset.mem_union.mp hPP with hP | hPm
      · rcases Finset.mem_image.mp hP with ⟨r, hr, rfl⟩
        exact ((mem_clusterFacet_iff.mp hq₀_facet).2 r (Finset.mem_erase.mp hr).1).ne'
      · rcases Finset.mem_image.mp hPm with ⟨r, hr, rfl⟩
        exact (hq₀_mut_pos r (Finset.mem_erase.mp hr).1).ne'
  obtain ⟨q₁, q₂, hq₁_a, hq₂_a, hstr⟩ :=
    exists_wall_straddle hBlift.pos hprim.1 hq₀_a U hq₀_U
  have hq₁_ne : ∀ b ∈ primVecs (I ⊕ I) L, dotQ dm b q₁ ≠ 0 := fun b hb ↦ by
    by_cases hba : b = am
    · rw [hba]; exact hq₁_a.ne'
    · have hs := hstr (toRatVec b)
        (Finset.mem_union_left _
          (Finset.mem_image.mpr ⟨b, Finset.mem_erase.mpr ⟨hba, hb⟩, rfl⟩))
      rw [weightedDotQ_toRatVec, weightedDotQ_toRatVec, weightedDotQ_toRatVec] at hs
      rcases lt_or_gt_of_ne (hq₀_av b hb hba) with h | h
      · exact (hs.2 h).1.ne
      · exact (hs.1 h).1.ne'
  have hq₂_ne : ∀ b ∈ primVecs (I ⊕ I) L, dotQ dm b q₂ ≠ 0 := fun b hb ↦ by
    by_cases hba : b = am
    · rw [hba]; exact hq₂_a.ne
    · have hs := hstr (toRatVec b)
        (Finset.mem_union_left _
          (Finset.mem_image.mpr ⟨b, Finset.mem_erase.mpr ⟨hba, hb⟩, rfl⟩))
      rw [weightedDotQ_toRatVec, weightedDotQ_toRatVec, weightedDotQ_toRatVec] at hs
      rcases lt_or_gt_of_ne (hq₀_av b hb hba) with h | h
      · exact (hs.2 h).2.ne
      · exact (hs.1 h).2.ne'
  have hadj : Adjacent (primVecs (I ⊕ I) L) dm am
      (chamberOfPoint (primVecs (I ⊕ I) L) dm hq₁_ne)
      (chamberOfPoint (primVecs (I ⊕ I) L) dm hq₂_ne) := by
    refine ⟨ham_mem,
      by rw [chamberOfPoint_sign hq₁_ne ham_mem]; simp [hq₁_a],
      by rw [chamberOfPoint_sign hq₂_ne ham_mem]; simp [not_lt.mpr hq₂_a.le],
      fun b hb hba ↦ ?_⟩
    rw [chamberOfPoint_sign hq₁_ne hb, chamberOfPoint_sign hq₂_ne hb]
    have hs := hstr (toRatVec b)
      (Finset.mem_union_left _
        (Finset.mem_image.mpr ⟨b, Finset.mem_erase.mpr ⟨hba, hb⟩, rfl⟩))
    rw [weightedDotQ_toRatVec, weightedDotQ_toRatVec, weightedDotQ_toRatVec] at hs
    rcases lt_or_gt_of_ne (hq₀_av b hb hba) with h | h
    · simp [not_lt.mpr (hs.2 h).1.le, not_lt.mpr (hs.2 h).2.le]
    · simp [(hs.1 h).1, (hs.1 h).2]
  have hsigns : ∀ b ∈ primVecs (I ⊕ I) L, b ≠ am →
      (chamberOfPoint (primVecs (I ⊕ I) L) dm hq₁_ne).sign b = decide (0 < dotQ dm b q₀) := by
    intro b hb hba
    rw [chamberOfPoint_sign hq₁_ne hb]
    have hs := hstr (toRatVec b)
      (Finset.mem_union_left _
        (Finset.mem_image.mpr ⟨b, Finset.mem_erase.mpr ⟨hba, hb⟩, rfl⟩))
    rw [weightedDotQ_toRatVec, weightedDotQ_toRatVec, weightedDotQ_toRatVec] at hs
    rcases lt_or_gt_of_ne (hq₀_av b hb hba) with h | h
    · simp [not_lt.mpr h.le, not_lt.mpr (hs.2 h).1.le]
    · simp [h, (hs.1 h).1]
  have hother : ∀ r : I ⊕ I, r ≠ Sum.inl k →
      0 < weightedDotQ dm (ratRow (ySeedAtWord Bm wm).cMatrix r) q₁ ∧
      0 < weightedDotQ dm (ratRow (ySeedAtWord Bm wm).cMatrix r) q₂ := fun r hrk ↦
    (hstr _ (Finset.mem_union_right T (Finset.mem_union_left P_mut
      (Finset.mem_image.mpr ⟨r, Finset.mem_erase.mpr ⟨hrk, Finset.mem_univ r⟩, rfl⟩)))).1
      ((mem_clusterFacet_iff.mp hq₀_facet).2 r hrk)
  have hother_mut : ∀ r : I ⊕ I, r ≠ Sum.inl k →
      0 < weightedDotQ dm (ratRow (ySeedAtWord Bm (wm ++ [Sum.inl k])).cMatrix r) q₁ ∧
      0 < weightedDotQ dm (ratRow (ySeedAtWord Bm (wm ++ [Sum.inl k])).cMatrix r) q₂ := fun r hrk ↦
    (hstr _ (Finset.mem_union_right T (Finset.mem_union_right P
      (Finset.mem_image.mpr ⟨r, Finset.mem_erase.mpr ⟨hrk, Finset.mem_univ r⟩, rfl⟩)))).1
      (hq₀_mut_pos r hrk)
  have hsign_eq : cVectorSign ((ySeedAtWord Bm wm).cMatrix (Sum.inl k)) =
      cVectorSign ((ySeedAtWord B₀ w).cMatrix k) := by
    have hfull := ySeedAtWord_unimodularLift_map_inl_full B₀ w
    by_cases h : ∃ j : I, 0 < (ySeedAtWord B₀ w).cMatrix k j
    · rw [cVectorSign_eq_one_iff.mpr h, cVectorSign_eq_one_iff]
      obtain ⟨j, hj⟩ := h
      exact ⟨Sum.inl j, by rwa [hfull.2.1]⟩
    · have hle : ∀ j : I, (ySeedAtWord B₀ w).cMatrix k j ≤ 0 := fun j ↦ not_lt.mp fun hj ↦ h ⟨j, hj⟩
      rw [cVectorSign_eq_neg_one_iff.mpr hle, cVectorSign_eq_neg_one_iff]
      rintro (j | j)
      · rw [hfull.2.1]; exact hle j
      · rw [hfull.2.2.1]
  have hc_dot : ∀ q : I ⊕ I → ℚ,
      weightedDotQ dm (ratRow (ySeedAtWord Bm wm).cMatrix (Sum.inl k)) q =
        (cVectorSign ((ySeedAtWord B₀ w).cMatrix k) : ℚ) * dotQ dm am q := by
    intro q
    have hvec := cVec_eq_sign_smul_absVec hc_lift_ne hsc_lift
    rw [hsign_eq] at hvec
    rw [weightedDotQ_def, dotQ_def, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hj := congr_fun hvec j
    simp only [Pi.smul_apply, smul_eq_mul, toIntVec_apply] at hj
    simp only [ratRow_apply, hj, Int.cast_mul, Int.cast_natCast]
    ring
  have hmut_k : ∀ q : I ⊕ I → ℚ,
      weightedDotQ dm (ratRow (ySeedAtWord Bm (wm ++ [Sum.inl k])).cMatrix (Sum.inl k)) q =
        -weightedDotQ dm (ratRow (ySeedAtWord Bm wm).cMatrix (Sum.inl k)) q := by
    intro q
    rw [ySeedAtWord_append_singleton, TropicalYSeed.mutate_cMatrix]
    have hrow : ratRow (cMatrixMutation (ySeedAtWord Bm wm).cMatrix
        (ySeedAtWord Bm wm).exchange (Sum.inl k)) (Sum.inl k) =
        -ratRow (ySeedAtWord Bm wm).cMatrix (Sum.inl k) := by
      ext j; simp [ratRow_apply, cMatrixMutation_apply]
    rw [hrow, weightedDotQ_neg_left]
  refine ⟨q₀, q₁, q₂, hq₁_ne, hq₂_ne, hq₀_facet, hq₀_av, hadj, hsigns, ?_⟩
  rcases cVectorSign_eq_one_or_neg_one ((ySeedAtWord B₀ w).cMatrix k) with h1 | hm1
  · simp only [h1, ↓reduceIte]
    refine ⟨mem_clusterCone_iff.mpr fun r ↦ ?_, mem_clusterCone_iff.mpr fun r ↦ ?_⟩
    · by_cases hrk : r = Sum.inl k
      · subst hrk; rw [hc_dot, h1]; simpa using hq₁_a
      · exact (hother r hrk).1
    · by_cases hrk : r = Sum.inl k
      · subst hrk; rw [hmut_k, hc_dot, h1]; simp only [Int.cast_one, one_mul]; linarith
      · exact (hother_mut r hrk).2
  · have hne1 : cVectorSign ((ySeedAtWord B₀ w).cMatrix k) ≠ 1 := by omega
    simp only [hne1, ↓reduceIte]
    refine ⟨mem_clusterCone_iff.mpr fun r ↦ ?_, mem_clusterCone_iff.mpr fun r ↦ ?_⟩
    · by_cases hrk : r = Sum.inl k
      · subst hrk; rw [hc_dot, hm1]; simp only [Int.cast_neg, Int.cast_one, neg_one_mul]; linarith
      · exact (hother r hrk).2
    · by_cases hrk : r = Sum.inl k
      · subst hrk; rw [hmut_k, hc_dot, hm1]
        simp only [Int.cast_neg, Int.cast_one, neg_one_mul, neg_neg]; exact hq₁_a
      · exact (hother_mut r hrk).1

/-- Core GHKK chamber-evaluation theorem for skew-symmetric exchange matrices: for any word `w`
and truncation degree `L ≥ maxPrefixDeg B₀ w`, the constant value `g` of the lifted canonical
scattering diagram on `clusterCone dm Bm (w.map Sum.inl)` evaluates `-gVector B₀ w i` to the
truncated Laurent expansion of
`((universalGeometricSeed (principalWideMatrix B₀)).mutateWord w).x i`. -/
private theorem exists_chamber_eval_matches {I : Type*} [Fintype I] [DecidableEq I]
    {B₀ : Matrix I I ℤ} (hSkew : B₀ᵀ = -B₀) (w : List I) {L : ℕ}
    (hL : maxPrefixDeg B₀ w ≤ L) :
    let Bm := unimodularLiftMatrix B₀
    let dm := unimodularLiftSymmetrizer (fun _ : I ↦ (1 : ℤ))
    let hBlift := isSkewSymmetrizer_unimodularLiftMatrix (isSkewSymmetrizer_ones_of_skew hSkew)
    let hUlift := isUnit_det_unimodularLiftMatrix B₀
    ∃ g : ScatteringGroup Bm dm L,
      InrInvariant g ∧
      (∀ (q : I ⊕ I → ℚ), q ∈ clusterCone dm Bm (w.map Sum.inl) →
        ∀ (hq_ne : ∀ b ∈ primVecs (I ⊕ I) L, dotQ dm b q ≠ 0),
        (canonicalDiagram hBlift hUlift L).eval (chamberOfPoint (primVecs (I ⊕ I) L) dm hq_ne) =
          g) ∧
      (∀ i : I, MatchesTrunc B₀ L
        (((_root_.ClusterAlgebra.universalGeometricSeed (principalWideMatrix B₀)).mutateWord w).x i)
        (evalTrunc L g (-gVector B₀ w i))) := by
  intro Bm dm hBlift hUlift
  have hB₀ : B₀.IsSkewSymmetrizer (fun _ ↦ 1) := isSkewSymmetrizer_ones_of_skew hSkew
  have hnegT : -B₀ᵀ = B₀ := by rw [hSkew, neg_neg]
  induction w using List.reverseRecOn with
  | nil =>
    refine ⟨1, inrInvariant_one L, fun q hqc hq_ne ↦ ?_, fun i ↦ ?_⟩
    · have hpos : ∀ j : I ⊕ I, 0 < q j := by
        intro j
        have hj := (mem_clusterCone_iff.mp hqc) j
        simp only [List.map_nil] at hj
        have hrow : ratRow (ySeedAtWord Bm []).cMatrix j = Pi.single j (1 : ℚ) := by
          ext m; simp [ratRow_apply, Matrix.one_apply, Pi.single_apply, eq_comm]
        rw [hrow, weightedDotQ_single_left] at hj
        have hd1 : (dm j : ℚ) = 1 := by cases j <;> rfl
        rw [hd1, mul_one, one_mul] at hj
        exact hj
      have hch : chamberOfPoint (primVecs (I ⊕ I) L) dm hq_ne =
          posChamber (primVecs (I ⊕ I) L) dm hBlift.pos primVecs_ne_zero := by
        apply Chamber.ext
        intro b hb
        rw [chamberOfPoint_sign hq_ne hb, posChamber_sign hBlift.pos primVecs_ne_zero hb]
        have hb0 : b ≠ 0 := primVecs_ne_zero b hb
        have hex : ∃ j : I ⊕ I, 0 < b j := by
          by_contra hall; push Not at hall
          exact hb0 (funext fun j ↦ Nat.eq_zero_of_le_zero (hall j))
        obtain ⟨j₀, hj₀⟩ := hex
        have hdot : 0 < dotQ dm b q := by
          rw [dotQ_def]
          refine Finset.sum_pos' (fun j _ ↦ ?_) ⟨j₀, Finset.mem_univ j₀, ?_⟩
          · have hd1 : (dm j : ℚ) = 1 := by cases j <;> rfl
            rw [hd1, one_mul]
            exact mul_nonneg (Nat.cast_nonneg _) (hpos j).le
          · have hd1 : (dm j₀ : ℚ) = 1 := by cases j₀ <;> rfl
            rw [hd1, one_mul]
            exact mul_pos (Nat.cast_pos.mpr hj₀) (hpos j₀)
        simp [hdot]
      rw [hch, (canonicalDiagram hBlift hUlift L).eval_posChamber]
    · rw [evalTrunc_one, neg_neg]
      have hg0 : gVector B₀ [] i = Pi.single i 1 := by
        ext j; simp [gVector_apply, gMatrix_nil, Matrix.one_apply, Pi.single_apply, eq_comm]
      rw [hg0]
      exact matchesTrunc_x B₀ L i
  | append_singleton u k ih =>
    have hL_split := maxPrefixDeg_append_singleton B₀ u k
    rw [hL_split] at hL
    have hLu : maxPrefixDeg B₀ u ≤ L := le_trans (le_max_left _ _) hL
    have hdeg_k : expDeg (absVec ((ySeedAtWord B₀ u).cMatrix k)) ≤ L :=
      le_trans (le_max_right _ _) hL
    have hL1 : 1 ≤ L := le_trans (one_le_maxPrefixDeg B₀ u) hLu
    obtain ⟨g_u, hg_u_inv, hg_u_eval, hg_u_match⟩ := ih hLu
    set c_k : I → ℤ := (ySeedAtWord B₀ u).cMatrix k
    set ε_k : ℤ := cVectorSign c_k
    set a_k : I → ℕ := absVec c_k
    set am_k : I ⊕ I → ℕ := Sum.elim a_k 0
    have hc_k_ne : c_k ≠ 0 := ySeedAtWord_cMatrix_ne_zero B₀ u k
    have hsc_k : IsSignCoherentVec c_k := isSignCoherentVec_cMatrix_of_isSkewSymmetrizer hB₀ u k
    have ha_k_ne : a_k ≠ 0 := by
      intro h0
      apply hc_k_ne
      have hvec := cVec_eq_sign_smul_absVec hc_k_ne hsc_k
      rw [show absVec c_k = 0 from h0, toIntVec_zero, smul_zero] at hvec
      exact hvec
    have hW_eq_am : absVec ((ySeedAtWord Bm (u.map Sum.inl)).cMatrix (Sum.inl k)) = am_k := by
      have hfull := ySeedAtWord_unimodularLift_map_inl_full B₀ u
      ext (i | i)
      · simp only [am_k, a_k, c_k, absVec_apply, Sum.elim_inl]
        exact congrArg Int.natAbs (hfull.2.1 k i)
      · simp only [am_k, absVec_apply, Sum.elim_inr, Pi.zero_apply]
        rw [show (ySeedAtWord Bm (u.map Sum.inl)).cMatrix (Sum.inl k) (Sum.inr i) = 0 from
          hfull.2.2.1 k i]
        rfl
    set W : ScatteringGroup Bm dm L := expMap hBlift hUlift ((ε_k : ℚ) • rayWallLie 1 L am_k)
    set g : ScatteringGroup Bm dm L := g_u * W
    obtain ⟨q₀, q₁, q₂, hq₁_ne, hq₂_ne, hq₀_facet, hq₀_av, hadj, hsigns, hcones⟩ :=
      exists_generic_clusterFacet_point hSkew u k hdeg_k
    have hlog_eq :=
      canonicalDiagram_clusterFacet_log_eq hBlift hUlift (u.map Sum.inl) (Sum.inl k)
        (by rw [hW_eq_am]; simpa [am_k, expDeg_def, Fintype.sum_sum_type] using hdeg_k)
        hq₀_facet hq₀_av hadj hsigns
    have hd_inl : ((dm (Sum.inl k) : ℚ)⁻¹) = 1 := by simp [dm]
    rw [hd_inl, hW_eq_am] at hlog_eq
    have hcross : ((canonicalDiagram hBlift hUlift L).eval
        (chamberOfPoint (primVecs (I ⊕ I) L) dm hq₁_ne))⁻¹ *
        (canonicalDiagram hBlift hUlift L).eval
        (chamberOfPoint (primVecs (I ⊕ I) L) dm hq₂_ne) =
        expMap hBlift hUlift (rayWallLie 1 L am_k) := by
      rw [← hlog_eq, expMap_logMap hBlift hUlift]
    have hg_eval : ∀ (q : I ⊕ I → ℚ) (hqc : q ∈ clusterCone dm Bm ((u ++ [k]).map Sum.inl))
        (hq_ne : ∀ b ∈ primVecs (I ⊕ I) L, dotQ dm b q ≠ 0),
        (canonicalDiagram hBlift hUlift L).eval (chamberOfPoint (primVecs (I ⊕ I) L) dm hq_ne) =
          g := by
      intro q hqc hq_ne
      rw [List.map_append, List.map_singleton] at hqc
      rcases cVectorSign_eq_one_or_neg_one c_k with h1 | hm1
      · simp only [c_k, h1, ↓reduceIte] at hcones
        have hq₁_eq : (canonicalDiagram hBlift hUlift L).eval
            (chamberOfPoint (primVecs (I ⊕ I) L) dm hq₁_ne) = g_u :=
          hg_u_eval q₁ hcones.1 hq₁_ne
        have hq_eq : (canonicalDiagram hBlift hUlift L).eval
            (chamberOfPoint (primVecs (I ⊕ I) L) dm hq_ne) =
            (canonicalDiagram hBlift hUlift L).eval
              (chamberOfPoint (primVecs (I ⊕ I) L) dm hq₂_ne) :=
          canonicalDiagram_const_on_clusterCone hBlift hUlift (u.map Sum.inl ++ [Sum.inl k]) hL1
            hqc hcones.2 hq_ne hq₂_ne
        rw [hq_eq]
        have hW1 : W = expMap hBlift hUlift (rayWallLie 1 L am_k) := by
          simp [W, ε_k, h1]
        rw [hq₁_eq] at hcross
        calc (canonicalDiagram hBlift hUlift L).eval
              (chamberOfPoint (primVecs (I ⊕ I) L) dm hq₂_ne)
            = g_u * (g_u⁻¹ * (canonicalDiagram hBlift hUlift L).eval
                (chamberOfPoint (primVecs (I ⊕ I) L) dm hq₂_ne)) := by simp
          _ = g_u * W := by rw [hcross, hW1]
          _ = g := rfl
      · have hne1 : cVectorSign c_k ≠ 1 := by omega
        simp only [c_k, hne1, ↓reduceIte] at hcones
        have hq₂_eq : (canonicalDiagram hBlift hUlift L).eval
            (chamberOfPoint (primVecs (I ⊕ I) L) dm hq₂_ne) = g_u :=
          hg_u_eval q₂ hcones.1 hq₂_ne
        have hq_eq : (canonicalDiagram hBlift hUlift L).eval
            (chamberOfPoint (primVecs (I ⊕ I) L) dm hq_ne) =
            (canonicalDiagram hBlift hUlift L).eval
              (chamberOfPoint (primVecs (I ⊕ I) L) dm hq₁_ne) :=
          canonicalDiagram_const_on_clusterCone hBlift hUlift (u.map Sum.inl ++ [Sum.inl k]) hL1
            hqc hcones.2 hq_ne hq₁_ne
        rw [hq_eq]
        have hWm1 : W = (expMap hBlift hUlift (rayWallLie 1 L am_k))⁻¹ := by
          rw [← expMap_neg hBlift hUlift]
          simp [W, ε_k, hm1]
        rw [hq₂_eq] at hcross
        have hinv := congrArg (fun x ↦ g_u * x⁻¹) hcross
        simp only [_root_.mul_inv_rev, inv_inv] at hinv
        calc (canonicalDiagram hBlift hUlift L).eval
              (chamberOfPoint (primVecs (I ⊕ I) L) dm hq₁_ne)
            = g_u * (g_u⁻¹ * (canonicalDiagram hBlift hUlift L).eval
                (chamberOfPoint (primVecs (I ⊕ I) L) dm hq₁_ne)) := by simp
          _ = g_u * W := by rw [hinv, ← hWm1]
          _ = g := rfl
    refine ⟨g, inrInvariant_mul hg_u_inv (inrInvariant_exp_rayWall hSkew L ha_k_ne ε_k),
      hg_eval, fun i ↦ ?_⟩
    have hdot_dual : ε_k * weightedDot (fun _ ↦ 1) (toIntVec a_k) (-gVector B₀ (u ++ [k]) i) =
        if i = k then 1 else 0 := by
      have hvec : c_k = ε_k • toIntVec a_k := cVec_eq_sign_smul_absVec hc_k_ne hsc_k
      have h1 : ε_k * weightedDot (fun _ ↦ 1) (toIntVec a_k) (-gVector B₀ (u ++ [k]) i) =
          -(gVector B₀ (u ++ [k]) i ⬝ᵥ c_k) := by
        rw [weightedDot_def, dotProduct, Finset.mul_sum, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        have hm := congr_fun hvec m
        simp only [Pi.smul_apply, smul_eq_mul] at hm
        simp only [one_mul, Pi.neg_apply, hm]
        ring
      have h2 := dotProduct_gVector_cMatrix_neg_transpose hB₀ (u ++ [k]) i k
      rw [hnegT, ySeedAtWord_append_singleton, TropicalYSeed.mutate_cMatrix] at h2
      have hck_neg : cMatrixMutation (ySeedAtWord B₀ u).cMatrix (ySeedAtWord B₀ u).exchange k k =
          -c_k := by
        ext m; simp [c_k, cMatrixMutation_apply]
      rw [hck_neg, dotProduct_neg] at h2
      rw [h1, h2]
    by_cases hik : i = k
    · subst i
      simp only [↓reduceIte] at hdot_dual
      have hstep_eval : evalTrunc L g (-gVector B₀ (u ++ [k]) k) =
          evalTrunc L g_u (-gVector B₀ (u ++ [k]) k) +
          evalTrunc L g_u (-gVector B₀ (u ++ [k]) k - B₀.mulVec (toIntVec a_k)) *
            fMonomial L a_k :=
        evalTrunc_mul_rayWall_one hSkew L hg_u_inv ha_k_ne hdeg_k ε_k
          (-gVector B₀ (u ++ [k]) k) hdot_dual
      set s_u :=
        (_root_.ClusterAlgebra.universalGeometricSeed (principalWideMatrix B₀)).mutateWord u
      set B_u := (ySeedAtWord B₀ u).exchange
      have hB_u_eq : B_u = matrixAtWord B₀ u := ySeedAtWord_exchange B₀ u
      have hB_u_skew : ∀ a b : I, B_u a b = -B_u b a := by
        intro a b
        have h := (hB₀.matrixAtWord u).mul_apply a b
        simp only [one_mul] at h
        rw [hB_u_eq]
        exact h
      have hg_sum : -(gVector B₀ u k + gVector B₀ (u ++ [k]) k) =
          ∑ m : I, ((ε_k * B_u k m)⁺.natAbs : ℤ) • (-gVector B₀ u m) := by
        have hrec := gVector_append_singleton_same_of_isSkewSymmetrizer hB₀ u k
        ext j
        have hj := congr_fun hrec j
        simp only [Pi.neg_apply, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
          ← hB_u_eq] at hj ⊢
        have hneg_sum : -(gVector B₀ u k j + gVector B₀ (u ++ [k]) k j) =
            ∑ m : I, (-ε_k * B_u m k)⁺ * (-gVector B₀ u m j) := by
          rw [hj]
          have hsimp : -(gVector B₀ u k j + (-gVector B₀ u k j +
              ∑ m : I, (-ε_k * B_u m k)⁺ * gVector B₀ u m j)) =
              -(∑ m : I, (-ε_k * B_u m k)⁺ * gVector B₀ u m j) := by ring
          rw [show (cVectorSign ((ySeedAtWord B₀ u).cMatrix k)) = ε_k from rfl, hsimp,
            ← Finset.sum_neg_distrib]
          exact Finset.sum_congr rfl fun m _ ↦ by ring
        rw [hneg_sum]
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        have hbm : -ε_k * B_u m k = ε_k * B_u k m := by rw [hB_u_skew m k]; ring
        rw [hbm, Int.natAbs_of_nonneg (posPart_nonneg _)]
      have hfirst : B₀.mulVec (toIntVec a_k) =
          -(∑ m : I, (ε_k * B_u k m) • gVector B₀ u m) := by
        have hfd := gMatrix_mul_matrixAtWord hB₀ u
        have ha_eq : toIntVec a_k = ε_k • c_k := by
          have hvec := cVec_eq_sign_smul_absVec hc_k_ne hsc_k
          rcases cVectorSign_eq_one_or_neg_one c_k with h1 | hm1
          · rw [h1, one_smul] at hvec
            rw [show ε_k = 1 from h1, one_smul]; exact hvec.symm
          · rw [hm1, neg_one_smul] at hvec
            rw [show ε_k = -1 from hm1, neg_one_smul, hvec, neg_neg]
        ext j
        have hjk := congr_fun (congr_fun hfd j) k
        simp only [Matrix.mul_apply, Matrix.transpose_apply, ← hB_u_eq] at hjk
        have hmul : (B₀.mulVec (toIntVec a_k)) j = ε_k * ∑ m : I, B₀ j m * c_k m := by
          rw [ha_eq, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct]
        rw [hmul, ← hjk]
        simp only [Pi.neg_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
          ← Finset.sum_neg_distrib, Finset.mul_sum]
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        rw [gVector_apply, hB_u_skew k m]; ring
      have hg_sum2 : -(gVector B₀ u k + gVector B₀ (u ++ [k]) k) - B₀.mulVec (toIntVec a_k) =
          ∑ m : I, ((ε_k * B_u k m)⁻.natAbs : ℤ) • (-gVector B₀ u m) := by
        rw [hg_sum, hfirst, sub_neg_eq_add]
        ext j
        simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
          ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        have hp : ((ε_k * B_u k m)⁺.natAbs : ℤ) = (ε_k * B_u k m)⁺ :=
          Int.natAbs_of_nonneg (posPart_nonneg _)
        have hn : ((ε_k * B_u k m)⁻.natAbs : ℤ) = (ε_k * B_u k m)⁻ :=
          Int.natAbs_of_nonneg (negPart_nonneg _)
        have hpn := posPart_sub_negPart (ε_k * B_u k m)
        rw [hp, hn]
        simp only [Pi.neg_apply]
        linear_combination -(gVector B₀ u m j) * hpn
      have hterm1 : evalTrunc L g_u (-gVector B₀ u k) *
          evalTrunc L g_u (-gVector B₀ (u ++ [k]) k) =
          ∏ m : I, evalTrunc L g_u (-gVector B₀ u m) ^ (ε_k * B_u k m)⁺.natAbs := by
        rw [← evalTrunc_add, show -gVector B₀ u k + -gVector B₀ (u ++ [k]) k =
          -(gVector B₀ u k + gVector B₀ (u ++ [k]) k) by ext j; simp; ring,
          hg_sum, evalTrunc_sum]
        exact Finset.prod_congr rfl fun m _ ↦ evalTrunc_nsmul L g_u _ _
      have hterm2 : evalTrunc L g_u (-gVector B₀ u k) *
          (evalTrunc L g_u (-gVector B₀ (u ++ [k]) k - B₀.mulVec (toIntVec a_k)) *
            fMonomial L a_k) =
          (∏ m : I, evalTrunc L g_u (-gVector B₀ u m) ^ (ε_k * B_u k m)⁻.natAbs) *
            fMonomial L a_k := by
        rw [← mul_assoc, ← evalTrunc_add,
          show -gVector B₀ u k + (-gVector B₀ (u ++ [k]) k - B₀.mulVec (toIntVec a_k)) =
            -(gVector B₀ u k + gVector B₀ (u ++ [k]) k) - B₀.mulVec (toIntVec a_k) by
              ext j; simp; ring,
          hg_sum2, evalTrunc_sum]
        congr 1
        exact Finset.prod_congr rfl fun m _ ↦ evalTrunc_nsmul L g_u _ _
      have hprod_eq : evalTrunc L g_u (-gVector B₀ u k) *
          evalTrunc L g (-gVector B₀ (u ++ [k]) k) =
          (∏ m : I, evalTrunc L g_u (-gVector B₀ u m) ^ (ε_k * B_u k m)⁺.natAbs) +
          (∏ m : I, evalTrunc L g_u (-gVector B₀ u m) ^ (ε_k * B_u k m)⁻.natAbs) *
            fMonomial L a_k := by
        rw [hstep_eval, mul_add, hterm1, hterm2]
      have hB_univ := universalGeometricSeed_principalWide_B hSkew u
      have hf_eq : ∀ j : I, s_u.f j =
          (_root_.ClusterAlgebra.universalGeometricSeed (principalWideMatrix B₀)).f j := by
        intro j; simp [s_u]
      have hmatch_exch : MatchesTrunc B₀ L (s_u.exchangePoly k)
          (evalTrunc L g_u (-gVector B₀ u k) * evalTrunc L g (-gVector B₀ (u ++ [k]) k)) := by
        rw [hprod_eq, _root_.ClusterAlgebra.GeometricSeed.exchangePoly_def,
          _root_.ClusterAlgebra.GeometricSeed.clusterPosMonomial_def,
          _root_.ClusterAlgebra.GeometricSeed.clusterNegMonomial_def,
          _root_.ClusterAlgebra.GeometricSeed.stablePosMonomial_def,
          _root_.ClusterAlgebra.GeometricSeed.stableNegMonomial_def]
        have hcp : MatchesTrunc B₀ L (∏ m : I, s_u.x m ^ (B_u k m)⁺.natAbs)
            (∏ m : I, evalTrunc L g_u (-gVector B₀ u m) ^ (B_u k m)⁺.natAbs) :=
          matchesTrunc_prod Finset.univ fun m _ ↦ matchesTrunc_pow (hg_u_match m) _
        have hcn : MatchesTrunc B₀ L (∏ m : I, s_u.x m ^ (B_u k m)⁻.natAbs)
            (∏ m : I, evalTrunc L g_u (-gVector B₀ u m) ^ (B_u k m)⁻.natAbs) :=
          matchesTrunc_prod Finset.univ fun m _ ↦ matchesTrunc_pow (hg_u_match m) _
        have hf_a : MatchesTrunc B₀ L
            (∏ j : I, (_root_.ClusterAlgebra.universalGeometricSeed
              (principalWideMatrix B₀)).f j ^ a_k j)
            (fMonomial L a_k) := by
          rw [← prod_fMonomial L a_k]
          exact matchesTrunc_prod Finset.univ fun j _ ↦ matchesTrunc_pow (matchesTrunc_f B₀ L j) _
        have hbl : ∀ m : I, s_u.B k (Sum.inl m) = B_u k m := fun m ↦ hB_univ.1 k m
        have hbr : ∀ j : I, s_u.B k (Sum.inr j) = -c_k j := fun j ↦ hB_univ.2 k j
        simp only [hbl, hbr, hf_eq]
        rcases cVectorSign_eq_one_or_neg_one c_k with h1 | hm1
        · have hc_pos : ∀ j : I, 0 ≤ c_k j := by
            rcases isSignCoherentVec_iff.mp hsc_k with hp | hn
            · exact hp
            · exfalso; have := cVectorSign_eq_neg_one_iff.mpr hn; omega
          have hsp : (∏ j : I, (_root_.ClusterAlgebra.universalGeometricSeed
              (principalWideMatrix B₀)).f j ^ (-c_k j)⁺.natAbs) = 1 := by
            refine Finset.prod_eq_one fun j _ ↦ ?_
            rw [posPart_eq_zero.mpr (by linarith [hc_pos j])]; simp
          have hsn : ∀ j : I, (-c_k j)⁻.natAbs = a_k j := fun j ↦ by
            rw [negPart_neg, posPart_eq_self.mpr (hc_pos j)]; exact (absVec_apply c_k j).symm
          rw [hsp, mul_one]
          simp only [hsn, show ε_k = 1 from h1, one_mul]
          exact matchesTrunc_add hcp (matchesTrunc_mul hcn hf_a)
        · have hc_neg : ∀ j : I, c_k j ≤ 0 := by
            rcases isSignCoherentVec_iff.mp hsc_k with hp | hn
            · exfalso
              have hex : ∃ j, 0 < c_k j := by
                by_contra hall; push Not at hall
                exact hc_k_ne (funext fun j ↦ le_antisymm (hall j) (hp j))
              have := cVectorSign_eq_one_iff.mpr hex; omega
            · exact hn
          have hsn : (∏ j : I, (_root_.ClusterAlgebra.universalGeometricSeed
              (principalWideMatrix B₀)).f j ^ (-c_k j)⁻.natAbs) = 1 := by
            refine Finset.prod_eq_one fun j _ ↦ ?_
            rw [negPart_eq_zero.mpr (by linarith [hc_neg j])]; simp
          have hsp : ∀ j : I, (-c_k j)⁺.natAbs = a_k j := fun j ↦ by
            rw [posPart_eq_self.mpr (by linarith [hc_neg j]), Int.natAbs_neg]
            exact (absVec_apply c_k j).symm
          rw [hsn, mul_one]
          simp only [hsp]
          simp only [show ε_k = -1 from hm1, neg_one_mul, posPart_neg, negPart_neg]
          rw [add_comm]
          exact matchesTrunc_add hcn (matchesTrunc_mul hcp hf_a)
      have hhd : (_root_.ClusterAlgebra.principalPart
          (principalWideMatrix B₀)).IsSkewSymmetrizer (fun _ ↦ 1) := by
        rw [principalPart_principalWideMatrix]; exact hB₀
      obtain ⟨P_new, e_new, hP_new⟩ :=
        _root_.ClusterAlgebra.universalGeometricSeed_eq_div_clusterMonomial hhd (u ++ [k]) k
      have hmatch_new : MatchesTrunc B₀ L
          (((_root_.ClusterAlgebra.universalGeometricSeed
            (principalWideMatrix B₀)).mutateWord (u ++ [k])).x k)
          (mvPolyToTrunc L P_new * xMonomial L (-toIntVec e_new)) := by
        rw [hP_new]; exact matchesTrunc_of_div B₀ L P_new e_new
      have hx_ne : s_u.x k ≠ 0 := universalGeometricSeed_mutateWord_x_ne_zero hSkew u k
      have hrel : s_u.x k *
          (((_root_.ClusterAlgebra.universalGeometricSeed
            (principalWideMatrix B₀)).mutateWord (u ++ [k])).x k) = s_u.exchangePoly k := by
        rw [_root_.ClusterAlgebra.GeometricSeed.mutateWord_append,
          _root_.ClusterAlgebra.GeometricSeed.mutateWord_singleton]
        exact s_u.mul_mutate_x_same hx_ne
      have hmatch_prod := matchesTrunc_mul (hg_u_match k) hmatch_new
      rw [hrel] at hmatch_prod
      have heq_prod : evalTrunc L g_u (-gVector B₀ u k) *
          (mvPolyToTrunc L P_new * xMonomial L (-toIntVec e_new)) =
          evalTrunc L g_u (-gVector B₀ u k) * evalTrunc L g (-gVector B₀ (u ++ [k]) k) :=
        matchesTrunc_unique hmatch_prod hmatch_exch
      have hv_eq := truncLaurent_mul_left_cancel (evalTrunc_coeff_zero L g_u (-gVector B₀ u k))
        heq_prod
      rwa [hv_eq] at hmatch_new
    · simp only [hik, ↓reduceIte] at hdot_dual
      have hzero_eval := evalTrunc_mul_rayWall_zero hSkew L g_u ha_k_ne ε_k
        (-gVector B₀ (u ++ [k]) i) hdot_dual
      have hg_ne : gVector B₀ (u ++ [k]) i = gVector B₀ u i :=
        gVector_append_singleton_of_ne B₀ u hik
      rw [hzero_eval, hg_ne, _root_.ClusterAlgebra.GeometricSeed.mutateWord_append,
        _root_.ClusterAlgebra.GeometricSeed.mutateWord_singleton,
        _root_.ClusterAlgebra.GeometricSeed.mutate_x_of_ne _ hik]
      exact hg_u_match i

end ChamberEval

/-! ### 3. Chamber Uniqueness and Finiteness of Cluster Variables -/

section UniquenessAndFiniteness

/-- For a skew-symmetric matrix `B₀`, if two mutation words `w₁, w₂` yield the same `c`-matrix,
then the universal geometric seed on `[B₀ | -I]` has identical cluster tuples at `w₁` and `w₂`. -/
theorem universalGeometricSeed_x_eq_of_cMatrix_eq {I : Type*} [Fintype I] [DecidableEq I]
    {B₀ : Matrix I I ℤ} (hSkew : B₀ᵀ = -B₀) {w₁ w₂ : List I}
    (hC : (ySeedAtWord B₀ w₁).cMatrix = (ySeedAtWord B₀ w₂).cMatrix) (i : I) :
    ((_root_.ClusterAlgebra.universalGeometricSeed (principalWideMatrix B₀)).mutateWord w₁).x i =
      ((_root_.ClusterAlgebra.universalGeometricSeed (principalWideMatrix B₀)).mutateWord w₂).x i :=
  by
  have hB₀ : B₀.IsSkewSymmetrizer (fun _ ↦ 1) := isSkewSymmetrizer_ones_of_skew hSkew
  have hBlift := isSkewSymmetrizer_unimodularLiftMatrix hB₀
  have hhd : (_root_.ClusterAlgebra.principalPart
      (principalWideMatrix B₀)).IsSkewSymmetrizer (fun _ ↦ 1) := by
    rw [principalPart_principalWideMatrix]; exact hB₀
  obtain ⟨P₁, e₁, hP₁⟩ :=
    _root_.ClusterAlgebra.universalGeometricSeed_eq_div_clusterMonomial hhd w₁ i
  obtain ⟨P₂, e₂, hP₂⟩ :=
    _root_.ClusterAlgebra.universalGeometricSeed_eq_div_clusterMonomial hhd w₂ i
  let Q₁ : MvPolynomial (I ⊕ I) ℤ := P₁ * ∏ k : I, MvPolynomial.X (Sum.inl k) ^ e₂ k
  let Q₂ : MvPolynomial (I ⊕ I) ℤ := P₂ * ∏ k : I, MvPolynomial.X (Sum.inl k) ^ e₁ k
  let L : ℕ := max (max (maxPrefixDeg B₀ w₁) (maxPrefixDeg B₀ w₂))
    (max Q₁.totalDegree Q₂.totalDegree)
  have hL₁ : maxPrefixDeg B₀ w₁ ≤ L := le_trans (le_max_left _ _) (le_max_left _ _)
  have hL₂ : maxPrefixDeg B₀ w₂ ≤ L := le_trans (le_max_right _ _) (le_max_left _ _)
  obtain ⟨g₁, _, hg₁_eval, hg₁_match⟩ := exists_chamber_eval_matches hSkew w₁ hL₁
  obtain ⟨g₂, _, hg₂_eval, hg₂_match⟩ := exists_chamber_eval_matches hSkew w₂ hL₂
  -- Show g₁ = g₂ by producing a generic point in the intersection of both lifted cluster cones.
  have hg_eq : g₁ = g₂ := by
    obtain ⟨q, hq₁⟩ := clusterCone_nonempty hB₀.pos B₀ w₁
    have hq₂ : q ∈ clusterCone (fun _ ↦ 1) B₀ w₂ := by
      rw [mem_clusterCone_iff] at hq₁ ⊢
      simpa [hC] using hq₁
    obtain ⟨M, hM⟩ := exists_large_inr_pos (B₀ := B₀) hB₀.pos q [w₁, w₂]
    let x₀ : I ⊕ I → ℚ := Sum.elim q (fun _ ↦ M)
    have hx₀₁ : x₀ ∈ clusterCone (unimodularLiftSymmetrizer (fun _ ↦ 1))
        (unimodularLiftMatrix B₀) (w₁.map Sum.inl) := by
      refine mem_clusterCone_iff.mpr ?_
      rintro (r | r)
      · rw [weightedDotQ_unimodularLift_inl]; exact (mem_clusterCone_iff.mp hq₁) r
      · exact hM w₁ (by simp) r
    have hx₀₂ : x₀ ∈ clusterCone (unimodularLiftSymmetrizer (fun _ ↦ 1))
        (unimodularLiftMatrix B₀) (w₂.map Sum.inl) := by
      refine mem_clusterCone_iff.mpr ?_
      rintro (r | r)
      · rw [weightedDotQ_unimodularLift_inl]; exact (mem_clusterCone_iff.mp hq₂) r
      · exact hM w₂ (by simp) r
    let P_all : Finset (I ⊕ I → ℚ) :=
      Finset.univ.image (fun r ↦ ratRow (ySeedAtWord (unimodularLiftMatrix B₀)
        (w₁.map Sum.inl)).cMatrix r) ∪
      Finset.univ.image (fun r ↦ ratRow (ySeedAtWord (unimodularLiftMatrix B₀)
        (w₂.map Sum.inl)).cMatrix r)
    let T_all : Finset (I ⊕ I → ℚ) := (primVecs (I ⊕ I) L).image toRatVec
    obtain ⟨q', hq'P, hq'T⟩ := exists_small_perturb hBlift.pos x₀ P_all T_all
      (fun p hp ↦ by
        rcases Finset.mem_union.mp hp with h1 | h2
        · rcases Finset.mem_image.mp h1 with ⟨r, _, rfl⟩
          exact (mem_clusterCone_iff.mp hx₀₁) r
        · rcases Finset.mem_image.mp h2 with ⟨r, _, rfl⟩
          exact (mem_clusterCone_iff.mp hx₀₂) r)
      (fun t ht ↦ by
        rcases Finset.mem_image.mp ht with ⟨b, hb, rfl⟩
        intro h0
        apply primVecs_ne_zero b hb
        ext r
        have hr := congr_fun h0 r
        simp only [toRatVec_apply, Pi.zero_apply, Nat.cast_eq_zero] at hr
        exact hr)
    have hq'_ne : ∀ b ∈ primVecs (I ⊕ I) L,
        dotQ (unimodularLiftSymmetrizer (fun _ ↦ 1)) b q' ≠ 0 := fun b hb ↦ by
      have h := hq'T (toRatVec b) (Finset.mem_image.mpr ⟨b, hb, rfl⟩)
      rwa [weightedDotQ_toRatVec] at h
    have hq'₁ : q' ∈ clusterCone (unimodularLiftSymmetrizer (fun _ ↦ 1))
        (unimodularLiftMatrix B₀) (w₁.map Sum.inl) :=
      mem_clusterCone_iff.mpr fun r ↦
        hq'P _ (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨r, Finset.mem_univ r, rfl⟩))
    have hq'₂ : q' ∈ clusterCone (unimodularLiftSymmetrizer (fun _ ↦ 1))
        (unimodularLiftMatrix B₀) (w₂.map Sum.inl) :=
      mem_clusterCone_iff.mpr fun r ↦
        hq'P _ (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨r, Finset.mem_univ r, rfl⟩))
    rw [← hg₁_eval q' hq'₁ hq'_ne, hg₂_eval q' hq'₂ hq'_ne]
  -- Show gVector B₀ w₁ i = gVector B₀ w₂ i from Second Duality.
  have hgvec_eq : gVector B₀ w₁ i = gVector B₀ w₂ i := by
    have hnegT : -B₀ᵀ = B₀ := by rw [hSkew, neg_neg]
    have h1 := cMatrix_neg_transpose_mul_gMatrix hB₀ w₁
    have h2 := gMatrix_mul_cMatrix_neg_transpose hB₀ w₂
    rw [hnegT] at h1 h2
    have hG : gMatrix B₀ w₁ = gMatrix B₀ w₂ := by
      calc gMatrix B₀ w₁ = 1 * gMatrix B₀ w₁ := (Matrix.one_mul _).symm
        _ = (gMatrix B₀ w₂ * (ySeedAtWord B₀ w₂).cMatrix) * gMatrix B₀ w₁ := by rw [h2]
        _ = gMatrix B₀ w₂ * ((ySeedAtWord B₀ w₁).cMatrix * gMatrix B₀ w₁) := by
            rw [Matrix.mul_assoc, hC]
        _ = gMatrix B₀ w₂ * 1 := by rw [h1]
        _ = gMatrix B₀ w₂ := Matrix.mul_one _
    ext r; rw [gVector_apply, gVector_apply, hG]
  -- Conclude equality of the two universal Laurent polynomials via injectivity of mvPolyToTrunc L.
  have hm₁ := hg₁_match i
  have hm₂ := hg₂_match i
  have h1_div : MatchesTrunc B₀ L
      (((_root_.ClusterAlgebra.universalGeometricSeed (principalWideMatrix B₀)).mutateWord w₁).x i)
      (mvPolyToTrunc L P₁ * xMonomial L (-toIntVec e₁)) := by
    rw [hP₁]; exact matchesTrunc_of_div B₀ L P₁ e₁
  have h2_div : MatchesTrunc B₀ L
      (((_root_.ClusterAlgebra.universalGeometricSeed (principalWideMatrix B₀)).mutateWord w₂).x i)
      (mvPolyToTrunc L P₂ * xMonomial L (-toIntVec e₂)) := by
    rw [hP₂]; exact matchesTrunc_of_div B₀ L P₂ e₂
  have hu₁ := matchesTrunc_unique h1_div hm₁
  have hu₂ := matchesTrunc_unique h2_div hm₂
  rw [hg_eq, hgvec_eq] at hu₁
  have hu_eq : mvPolyToTrunc L P₁ * xMonomial L (-toIntVec e₁) =
      mvPolyToTrunc L P₂ * xMonomial L (-toIntVec e₂) := hu₁.trans hu₂.symm
  have hQ_trunc : mvPolyToTrunc L Q₁ = mvPolyToTrunc L Q₂ := by
    simp only [Q₁, Q₂, map_mul, mvPolyToTrunc_prod_X_inl]
    have hmul := congrArg (fun u ↦ u * (xMonomial L (toIntVec e₁) * xMonomial L (toIntVec e₂)))
      hu_eq
    have hcancel₁ : mvPolyToTrunc L P₁ * xMonomial L (-toIntVec e₁) *
        (xMonomial L (toIntVec e₁) * xMonomial L (toIntVec e₂)) =
        mvPolyToTrunc L P₁ * xMonomial L (toIntVec e₂) := by
      calc mvPolyToTrunc L P₁ * xMonomial L (-toIntVec e₁) *
            (xMonomial L (toIntVec e₁) * xMonomial L (toIntVec e₂))
          = mvPolyToTrunc L P₁ * (xMonomial L (-toIntVec e₁) * xMonomial L (toIntVec e₁)) *
            xMonomial L (toIntVec e₂) := by ring
        _ = mvPolyToTrunc L P₁ * xMonomial L (toIntVec e₂) := by
            rw [← xMonomial_add, neg_add_cancel, xMonomial_zero, mul_one]
    have hcancel₂ : mvPolyToTrunc L P₂ * xMonomial L (-toIntVec e₂) *
        (xMonomial L (toIntVec e₁) * xMonomial L (toIntVec e₂)) =
        mvPolyToTrunc L P₂ * xMonomial L (toIntVec e₁) := by
      calc mvPolyToTrunc L P₂ * xMonomial L (-toIntVec e₂) *
            (xMonomial L (toIntVec e₁) * xMonomial L (toIntVec e₂))
          = mvPolyToTrunc L P₂ * (xMonomial L (-toIntVec e₂) * xMonomial L (toIntVec e₂)) *
            xMonomial L (toIntVec e₁) := by ring
        _ = mvPolyToTrunc L P₂ * xMonomial L (toIntVec e₁) := by
            rw [← xMonomial_add, neg_add_cancel, xMonomial_zero, mul_one]
    rw [hcancel₁, hcancel₂] at hmul
    exact hmul
  have hQ_eq : Q₁ = Q₂ :=
    mvPolyToTrunc_inj_of_totalDegree_le
      (le_trans (le_max_left _ _) (le_max_right _ _))
      (le_trans (le_max_right _ _) (le_max_right _ _))
      hQ_trunc
  rw [hP₁, hP₂, div_eq_div_iff (prod_univ_x_ne_zero B₀ e₁) (prod_univ_x_ne_zero B₀ e₂),
    prod_univ_x_eq_algebraMap, prod_univ_x_eq_algebraMap, ← map_mul, ← map_mul]
  exact congrArg (algebraMap (MvPolynomial (I ⊕ I) ℤ) _) hQ_eq

/-- Specialization matching predicate between the universal geometric seed on `[s₀.B | -I]` and a
coefficient-free cluster seed `s₀ : TauCeti.ClusterSeed I F` (sending `x_i ↦ s₀.x i`, `f_i ↦ 1`).
-/
private def MatchesSpec {I F : Type*} [Fintype I] [DecidableEq I] [Field F]
    (s₀ : TauCeti.ClusterSeed I F)
    (y : FractionRing (MvPolynomial (I ⊕ I) ℤ)) (z : F) : Prop :=
  ∃ (P : MvPolynomial (I ⊕ I) ℤ) (e : I → ℕ),
    y = algebraMap (MvPolynomial (I ⊕ I) ℤ) _ P /
        ∏ k : I, (_root_.ClusterAlgebra.universalGeometricSeed (principalWideMatrix s₀.B)).x k ^
          e k ∧
    z * ∏ k : I, s₀.x k ^ e k =
      MvPolynomial.eval₂Hom (Int.castRingHom F) (Sum.elim s₀.x (fun _ ↦ 1)) P

private lemma matchesSpec_unique {I F : Type*} [Fintype I] [DecidableEq I] [Field F]
    {s₀ : TauCeti.ClusterSeed I F} (hx : ∀ k : I, s₀.x k ≠ 0)
    {y : FractionRing (MvPolynomial (I ⊕ I) ℤ)} {z₁ z₂ : F}
    (h₁ : MatchesSpec s₀ y z₁) (h₂ : MatchesSpec s₀ y z₂) : z₁ = z₂ := by
  obtain ⟨P₁, e₁, hy₁, hz₁⟩ := h₁
  obtain ⟨P₂, e₂, hy₂, hz₂⟩ := h₂
  have hdiv : algebraMap (MvPolynomial (I ⊕ I) ℤ) _ P₁ /
      ∏ k : I, (_root_.ClusterAlgebra.universalGeometricSeed (principalWideMatrix s₀.B)).x k ^
        e₁ k =
      algebraMap (MvPolynomial (I ⊕ I) ℤ) _ P₂ /
      ∏ k : I, (_root_.ClusterAlgebra.universalGeometricSeed (principalWideMatrix s₀.B)).x k ^
        e₂ k := hy₁.symm.trans hy₂
  rw [div_eq_div_iff (prod_univ_x_ne_zero s₀.B e₁) (prod_univ_x_ne_zero s₀.B e₂),
    prod_univ_x_eq_algebraMap, prod_univ_x_eq_algebraMap, ← map_mul, ← map_mul] at hdiv
  have hPeq : P₁ * (∏ k : I, MvPolynomial.X (Sum.inl k) ^ e₂ k) =
      P₂ * (∏ k : I, MvPolynomial.X (Sum.inl k) ^ e₁ k) :=
    IsFractionRing.injective _ _ hdiv
  let φ := MvPolynomial.eval₂Hom (Int.castRingHom F) (Sum.elim s₀.x (fun _ : I ↦ (1 : F)))
  have hφ_prod : ∀ e : I → ℕ, φ (∏ k : I, MvPolynomial.X (Sum.inl k) ^ e k) =
      ∏ k : I, s₀.x k ^ e k := fun e ↦ by
    simp [φ, map_prod, map_pow]
  have hφ := congrArg φ hPeq
  rw [map_mul, map_mul, hφ_prod e₂, hφ_prod e₁, ← hz₁, ← hz₂] at hφ
  have hne₁ : (∏ k : I, s₀.x k ^ e₁ k) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun k _ ↦ pow_ne_zero _ (hx k)
  have hne₂ : (∏ k : I, s₀.x k ^ e₂ k) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun k _ ↦ pow_ne_zero _ (hx k)
  have hmul : z₁ * ((∏ k : I, s₀.x k ^ e₁ k) * (∏ k : I, s₀.x k ^ e₂ k)) =
      z₂ * ((∏ k : I, s₀.x k ^ e₁ k) * (∏ k : I, s₀.x k ^ e₂ k)) := by
    calc z₁ * ((∏ k : I, s₀.x k ^ e₁ k) * (∏ k : I, s₀.x k ^ e₂ k))
        = (z₁ * ∏ k : I, s₀.x k ^ e₁ k) * ∏ k : I, s₀.x k ^ e₂ k := by ring
      _ = (z₂ * ∏ k : I, s₀.x k ^ e₂ k) * ∏ k : I, s₀.x k ^ e₁ k := hφ
      _ = z₂ * ((∏ k : I, s₀.x k ^ e₁ k) * (∏ k : I, s₀.x k ^ e₂ k)) := by ring
  exact mul_right_cancel₀ (mul_ne_zero hne₁ hne₂) hmul

private lemma matchesSpec_one {I F : Type*} [Fintype I] [DecidableEq I] [Field F]
    (s₀ : TauCeti.ClusterSeed I F) : MatchesSpec s₀ 1 1 :=
  ⟨1, 0, by simp, by simp⟩

private lemma matchesSpec_x {I F : Type*} [Fintype I] [DecidableEq I] [Field F]
    (s₀ : TauCeti.ClusterSeed I F) (i : I) :
    MatchesSpec s₀
      ((_root_.ClusterAlgebra.universalGeometricSeed (principalWideMatrix s₀.B)).x i) (s₀.x i) :=
  ⟨MvPolynomial.X (Sum.inl i), 0, by simp, by simp⟩

private lemma matchesSpec_f {I F : Type*} [Fintype I] [DecidableEq I] [Field F]
    (s₀ : TauCeti.ClusterSeed I F) (i : I) :
    MatchesSpec s₀
      ((_root_.ClusterAlgebra.universalGeometricSeed (principalWideMatrix s₀.B)).f i) 1 :=
  ⟨MvPolynomial.X (Sum.inr i), 0, by simp, by simp⟩

private lemma matchesSpec_mul {I F : Type*} [Fintype I] [DecidableEq I] [Field F]
    {s₀ : TauCeti.ClusterSeed I F} {y₁ y₂ : FractionRing (MvPolynomial (I ⊕ I) ℤ)} {z₁ z₂ : F}
    (h₁ : MatchesSpec s₀ y₁ z₁) (h₂ : MatchesSpec s₀ y₂ z₂) :
    MatchesSpec s₀ (y₁ * y₂) (z₁ * z₂) := by
  obtain ⟨P₁, e₁, hy₁, hz₁⟩ := h₁
  obtain ⟨P₂, e₂, hy₂, hz₂⟩ := h₂
  refine ⟨P₁ * P₂, e₁ + e₂, ?_, ?_⟩
  · rw [hy₁, hy₂, div_mul_div_comm, map_mul]
    congr 1
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun k _ ↦ (pow_add _ _ _).symm
  · rw [map_mul, ← hz₁, ← hz₂]
    have hprod : (∏ k : I, s₀.x k ^ (e₁ + e₂) k) =
        (∏ k : I, s₀.x k ^ e₁ k) * (∏ k : I, s₀.x k ^ e₂ k) := by
      rw [← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun k _ ↦ pow_add _ _ _
    rw [hprod]; ring

private lemma matchesSpec_add {I F : Type*} [Fintype I] [DecidableEq I] [Field F]
    {s₀ : TauCeti.ClusterSeed I F} {y₁ y₂ : FractionRing (MvPolynomial (I ⊕ I) ℤ)} {z₁ z₂ : F}
    (h₁ : MatchesSpec s₀ y₁ z₁) (h₂ : MatchesSpec s₀ y₂ z₂) :
    MatchesSpec s₀ (y₁ + y₂) (z₁ + z₂) := by
  obtain ⟨P₁, e₁, hy₁, hz₁⟩ := h₁
  obtain ⟨P₂, e₂, hy₂, hz₂⟩ := h₂
  refine ⟨P₁ * (∏ k : I, MvPolynomial.X (Sum.inl k) ^ e₂ k) +
      P₂ * (∏ k : I, MvPolynomial.X (Sum.inl k) ^ e₁ k), e₁ + e₂, ?_, ?_⟩
  · rw [hy₁, hy₂, div_add_div _ _ (prod_univ_x_ne_zero s₀.B e₁) (prod_univ_x_ne_zero s₀.B e₂),
      map_add, map_mul, map_mul, ← prod_univ_x_eq_algebraMap s₀.B,
      ← prod_univ_x_eq_algebraMap s₀.B]
    congr 1
    · rw [mul_comm (∏ k : I, _)]
    · rw [← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun k _ ↦ (pow_add _ _ _).symm
  · have hprod : (∏ k : I, s₀.x k ^ (e₁ + e₂) k) =
        (∏ k : I, s₀.x k ^ e₁ k) * (∏ k : I, s₀.x k ^ e₂ k) := by
      rw [← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun k _ ↦ pow_add _ _ _
    have hφ_prod : ∀ e : I → ℕ,
        MvPolynomial.eval₂Hom (Int.castRingHom F) (Sum.elim s₀.x (fun _ : I ↦ (1 : F)))
          (∏ k : I, MvPolynomial.X (Sum.inl k) ^ e k) = ∏ k : I, s₀.x k ^ e k := fun e ↦ by
      simp [map_prod, map_pow]
    rw [map_add, map_mul, map_mul, hφ_prod e₂, hφ_prod e₁, ← hz₁, ← hz₂, hprod]; ring

private lemma matchesSpec_pow {I F : Type*} [Fintype I] [DecidableEq I] [Field F]
    {s₀ : TauCeti.ClusterSeed I F} {y : FractionRing (MvPolynomial (I ⊕ I) ℤ)} {z : F}
    (h : MatchesSpec s₀ y z) (k : ℕ) : MatchesSpec s₀ (y ^ k) (z ^ k) := by
  induction k with
  | zero => simpa using matchesSpec_one s₀
  | succ k ih => rw [pow_succ, pow_succ]; exact matchesSpec_mul ih h

private lemma matchesSpec_prod {I F : Type*} [Fintype I] [DecidableEq I] [Field F]
    {s₀ : TauCeti.ClusterSeed I F} {α : Type*} (s : Finset α)
    {y : α → FractionRing (MvPolynomial (I ⊕ I) ℤ)} {z : α → F}
    (h : ∀ a ∈ s, MatchesSpec s₀ (y a) (z a)) :
    MatchesSpec s₀ (∏ a ∈ s, y a) (∏ a ∈ s, z a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using matchesSpec_one s₀
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact matchesSpec_mul (h a (Finset.mem_insert_self _ _))
      (ih fun b hb ↦ h b (Finset.mem_insert_of_mem hb))

private def toWideMatrix {K : Type*} (B : Matrix K K ℤ) : Matrix K (K ⊕ Empty) ℤ :=
  Matrix.of fun i j ↦ Sum.elim (B i) Empty.elim j

private lemma principalPart_toWideMatrix {K : Type*} (B : Matrix K K ℤ) :
    _root_.ClusterAlgebra.principalPart (toWideMatrix B) = B := by
  ext i j; rfl

private lemma wideMatrixMutation_toWideMatrix {K : Type*} [DecidableEq K]
    (B : Matrix K K ℤ) (k : K) :
    _root_.ClusterAlgebra.wideMatrixMutation (toWideMatrix B) k =
      toWideMatrix (TauCeti.matrixMutation (Function.Embedding.refl K) B k) := by
  ext i j
  cases j with
  | inl j =>
    simp only [toWideMatrix, Matrix.of_apply, Sum.elim_inl, Sum.getLeft?_inl, Option.some.injEq,
      _root_.ClusterAlgebra.wideMatrixMutation_apply, TauCeti.matrixMutation_apply,
      Function.Embedding.refl_apply]
  | inr e => exact Empty.elim e

private def toGeometricSeed {K F : Type*} (s : ClusterSeed K F) :
    _root_.ClusterAlgebra.GeometricSeed K Empty F where
  x := s.x
  f := Empty.elim
  B := toWideMatrix s.B

private lemma matrixMutation_skew_local {K : Type*} [DecidableEq K] {B : Matrix K K ℤ}
    (hSkew : Bᵀ = -B) (k : K) :
    (TauCeti.matrixMutation (Function.Embedding.refl K) B k)ᵀ =
      -TauCeti.matrixMutation (Function.Embedding.refl K) B k := by
  ext i j
  have hji : ∀ a b, B b a = -B a b := fun a b ↦ by
    simpa using congrFun (congrFun hSkew a) b
  simp only [Matrix.transpose_apply, Matrix.neg_apply, TauCeti.matrixMutation_apply,
    Function.Embedding.refl_apply]
  split_ifs with h1 h2
  · rw [hji i j]
  · tauto
  · tauto
  · rw [hji i j, hji k j, hji i k, posPart_neg, negPart_neg, posPart_neg, negPart_neg]; ring

private lemma toGeometricSeed_mutate {K F : Type*} [Fintype K] [DecidableEq K] [Field F]
    {s : ClusterSeed K F} (hSkew : s.Bᵀ = -s.B) (k : K) :
    (toGeometricSeed s).mutate k = toGeometricSeed (s.mutate k) := by
  ext i j
  · by_cases hi : i = k
    · subst hi
      simp only [toGeometricSeed, _root_.ClusterAlgebra.GeometricSeed.mutate_x_same,
        ClusterSeed.mutate_x_same, _root_.ClusterAlgebra.GeometricSeed.exchangePoly_def,
        _root_.ClusterAlgebra.GeometricSeed.clusterPosMonomial_def,
        _root_.ClusterAlgebra.GeometricSeed.clusterNegMonomial_def,
        _root_.ClusterAlgebra.GeometricSeed.stablePosMonomial_def,
        _root_.ClusterAlgebra.GeometricSeed.stableNegMonomial_def,
        TauCeti.clusterExchangeBinomial_def, TauCeti.clusterPosMonomial_def,
        TauCeti.clusterNegMonomial_def, Finset.univ_eq_empty, Finset.prod_empty, mul_one,
        toWideMatrix, Matrix.of_apply, Sum.elim_inl]
      have hsr : ∀ r, s.B i r = -s.B r i := fun r ↦ by
        simpa using congrFun (congrFun hSkew r) i
      congr 1; rw [add_comm]; congr 1
      · exact Finset.prod_congr rfl fun r _ ↦ by
          rw [hsr r, negPart_neg]; congr 1; have := posPart_nonneg (s.B r i); omega
      · exact Finset.prod_congr rfl fun r _ ↦ by
          rw [hsr r, posPart_neg]; congr 1; have := negPart_nonneg (s.B r i); omega
    · simp only [toGeometricSeed, _root_.ClusterAlgebra.GeometricSeed.mutate_x_of_ne _ hi,
        ClusterSeed.mutate_x_of_ne _ hi]
  · exact Empty.elim i
  · exact congrFun (congrFun (wideMatrixMutation_toWideMatrix s.B k) i) j

private lemma toGeometricSeed_mutateWord {K F : Type*} [Fintype K] [DecidableEq K] [Field F]
    {s : ClusterSeed K F} (hSkew : s.Bᵀ = -s.B) (w : List K) :
    (toGeometricSeed s).mutateWord w = toGeometricSeed (s.mutateWord w) := by
  induction w generalizing s with
  | nil => rfl
  | cons k w ih =>
    simp only [_root_.ClusterAlgebra.GeometricSeed.mutateWord_cons, ClusterSeed.mutateWord_cons,
      toGeometricSeed_mutate hSkew]
    exact ih (matrixMutation_skew_local hSkew k)

private lemma algebraicIndependent_int_empty {I F : Type*} [Field F] [CharZero F]
    {x : I → F} (hAlg : AlgebraicIndependent ℚ x) :
    AlgebraicIndependent ℤ (Sum.elim x Empty.elim) := by
  have hZ : AlgebraicIndependent ℤ x :=
    AlgebraicIndependent.restrictScalars (R := ℤ) (K := ℚ)
      (RingHom.injective_int (algebraMap ℤ ℚ)) hAlg
  have hcomp : x ∘ (Sum.elim id Empty.elim : I ⊕ Empty → I) = Sum.elim x Empty.elim := by
    funext i; cases i with
    | inl a => rfl
    | inr e => exact Empty.elim e
  rw [← hcomp]
  refine hZ.comp (Sum.elim id Empty.elim : I ⊕ Empty → I) ?_
  rintro (a | e) (b | e) hab
  · simpa using hab
  · exact Empty.elim e
  · exact Empty.elim e
  · exact Empty.elim e

private lemma clusterSeed_mutateWord_x_ne_zero {I F : Type*} [Fintype I] [DecidableEq I]
    [Field F] [CharZero F] {s₀ : TauCeti.ClusterSeed I F}
    (hAlg : AlgebraicIndependent ℚ s₀.x) (hSkew : s₀.Bᵀ = -s₀.B) (w : List I) (i : I) :
    (s₀.mutateWord w).x i ≠ 0 := by
  have hd : (_root_.ClusterAlgebra.principalPart (toGeometricSeed s₀).B).IsSkewSymmetrizer
      (fun _ ↦ 1) := by
    rw [toGeometricSeed, principalPart_toWideMatrix]
    exact isSkewSymmetrizer_ones_of_skew hSkew
  have hZ : AlgebraicIndependent ℤ (Sum.elim (toGeometricSeed s₀).x (toGeometricSeed s₀).f) :=
    algebraicIndependent_int_empty hAlg
  have hZw := (toGeometricSeed s₀).algebraicIndependent_mutateWord hd hZ w
  rw [toGeometricSeed_mutateWord hSkew w] at hZw
  exact (toGeometricSeed (s₀.mutateWord w)).x_ne_zero_of_algebraicIndependent hZw i

private lemma clusterSeed_mutateWord_B_eq_ySeed {I F : Type*} [Fintype I] [DecidableEq I]
    [Field F] (s₀ : TauCeti.ClusterSeed I F) (w : List I) :
    (s₀.mutateWord w).B = (ySeedAtWord s₀.B w).exchange := by
  induction w using List.reverseRecOn with
  | nil => rfl
  | append_singleton u k ih =>
    rw [ClusterSeed.mutateWord_append, ClusterSeed.mutateWord_singleton,
      ClusterSeed.mutate_B, ih, ySeedAtWord_append_singleton, TropicalYSeed.mutate_exchange]
    ext i j
    by_cases hi : i = k
    · subst hi
      simp [TauCeti.matrixMutation_apply, squareMatrixMutation_apply_row]
    · by_cases hj : j = k
      · subst hj
        simp [squareMatrixMutation_apply_col]
      · simp only [TauCeti.matrixMutation_apply, Function.Embedding.refl_apply, hi, hj, or_self,
          ↓reduceIte, squareMatrixMutation_apply_of_ne hi hj]

private lemma matchesSpec_mutateWord {I F : Type*} [Fintype I] [DecidableEq I] [Field F]
    [CharZero F] {s₀ : TauCeti.ClusterSeed I F} (hAlg : AlgebraicIndependent ℚ s₀.x)
    (hSkew : s₀.Bᵀ = -s₀.B) (w : List I) (i : I) :
    MatchesSpec s₀
      (((_root_.ClusterAlgebra.universalGeometricSeed (principalWideMatrix s₀.B)).mutateWord w).x i)
      ((s₀.mutateWord w).x i) := by
  have hx₀ : ∀ k : I, s₀.x k ≠ 0 := fun k ↦ by
    simpa using clusterSeed_mutateWord_x_ne_zero hAlg hSkew [] k
  have hhd : (_root_.ClusterAlgebra.principalPart
      (principalWideMatrix s₀.B)).IsSkewSymmetrizer (fun _ ↦ 1) := by
    rw [principalPart_principalWideMatrix]; exact isSkewSymmetrizer_ones_of_skew hSkew
  induction w using List.reverseRecOn generalizing i with
  | nil => exact matchesSpec_x s₀ i
  | append_singleton u k ih =>
    by_cases hik : i = k
    · subst i
      set su_univ :=
        (_root_.ClusterAlgebra.universalGeometricSeed (principalWideMatrix s₀.B)).mutateWord u
      set s_u := s₀.mutateWord u
      have hB_u_univ := (universalGeometricSeed_principalWide_B hSkew u).1
      have hB_u_seed := clusterSeed_mutateWord_B_eq_ySeed s₀ u
      have hpos : MatchesSpec s₀ (su_univ.clusterPosMonomial k)
          (∏ m : I, s_u.x m ^ (s_u.B k m)⁺.natAbs) := by
        rw [_root_.ClusterAlgebra.GeometricSeed.clusterPosMonomial_def]
        refine matchesSpec_prod Finset.univ fun m _ ↦ ?_
        rw [hB_u_univ k m, ← hB_u_seed]
        exact matchesSpec_pow (ih m) _
      have hneg : MatchesSpec s₀ (su_univ.clusterNegMonomial k)
          (∏ m : I, s_u.x m ^ (s_u.B k m)⁻.natAbs) := by
        rw [_root_.ClusterAlgebra.GeometricSeed.clusterNegMonomial_def]
        refine matchesSpec_prod Finset.univ fun m _ ↦ ?_
        rw [hB_u_univ k m, ← hB_u_seed]
        exact matchesSpec_pow (ih m) _
      have hsp : MatchesSpec s₀ (su_univ.stablePosMonomial k) 1 := by
        rw [_root_.ClusterAlgebra.GeometricSeed.stablePosMonomial_def]
        have hp : MatchesSpec s₀
            (∏ m : I, su_univ.f m ^ (su_univ.B k (Sum.inr m))⁺.natAbs)
            (∏ m : I, (1 : F) ^ (su_univ.B k (Sum.inr m))⁺.natAbs) := by
          refine matchesSpec_prod Finset.univ fun m _ ↦ ?_
          have hf : su_univ.f m =
              (_root_.ClusterAlgebra.universalGeometricSeed (principalWideMatrix s₀.B)).f m := by
            simp [su_univ]
          rw [hf]
          exact matchesSpec_pow (matchesSpec_f s₀ m) _
        simpa using hp
      have hsn : MatchesSpec s₀ (su_univ.stableNegMonomial k) 1 := by
        rw [_root_.ClusterAlgebra.GeometricSeed.stableNegMonomial_def]
        have hn : MatchesSpec s₀
            (∏ m : I, su_univ.f m ^ (su_univ.B k (Sum.inr m))⁻.natAbs)
            (∏ m : I, (1 : F) ^ (su_univ.B k (Sum.inr m))⁻.natAbs) := by
          refine matchesSpec_prod Finset.univ fun m _ ↦ ?_
          have hf : su_univ.f m =
              (_root_.ClusterAlgebra.universalGeometricSeed (principalWideMatrix s₀.B)).f m := by
            simp [su_univ]
          rw [hf]
          exact matchesSpec_pow (matchesSpec_f s₀ m) _
        simpa using hn
      have hexch_spec : MatchesSpec s₀ (su_univ.exchangePoly k)
          ((∏ m : I, s_u.x m ^ (s_u.B k m)⁺.natAbs) +
            (∏ m : I, s_u.x m ^ (s_u.B k m)⁻.natAbs)) := by
        rw [_root_.ClusterAlgebra.GeometricSeed.exchangePoly_def]
        simpa using matchesSpec_add (matchesSpec_mul hpos hsp) (matchesSpec_mul hneg hsn)
      obtain ⟨P_new, e_new, hP_new⟩ :=
        _root_.ClusterAlgebra.universalGeometricSeed_eq_div_clusterMonomial hhd (u ++ [k]) k
      let φ := MvPolynomial.eval₂Hom (Int.castRingHom F) (Sum.elim s₀.x (fun _ : I ↦ (1 : F)))
      let z_new : F := φ P_new / ∏ m : I, s₀.x m ^ e_new m
      have hdenom_ne : (∏ m : I, s₀.x m ^ e_new m) ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr fun m _ ↦ pow_ne_zero _ (hx₀ m)
      have hz_new_spec : MatchesSpec s₀
          (((_root_.ClusterAlgebra.universalGeometricSeed
            (principalWideMatrix s₀.B)).mutateWord (u ++ [k])).x k) z_new :=
        ⟨P_new, e_new, hP_new, by simp [z_new, φ, div_mul_cancel₀ _ hdenom_ne]⟩
      have hxu_ne : su_univ.x k ≠ 0 := universalGeometricSeed_mutateWord_x_ne_zero hSkew u k
      have hrel_univ : su_univ.x k *
          (((_root_.ClusterAlgebra.universalGeometricSeed
            (principalWideMatrix s₀.B)).mutateWord (u ++ [k])).x k) = su_univ.exchangePoly k := by
        rw [_root_.ClusterAlgebra.GeometricSeed.mutateWord_append,
          _root_.ClusterAlgebra.GeometricSeed.mutateWord_singleton]
        exact su_univ.mul_mutate_x_same hxu_ne
      have hmul_spec := matchesSpec_mul (ih k) hz_new_spec
      rw [hrel_univ] at hmul_spec
      have heq_exch : s_u.x k * z_new =
          (∏ m : I, s_u.x m ^ (s_u.B k m)⁺.natAbs) +
            (∏ m : I, s_u.x m ^ (s_u.B k m)⁻.natAbs) :=
        matchesSpec_unique hx₀ hmul_spec hexch_spec
      have hrel_seed : s_u.x k * ((s₀.mutateWord (u ++ [k])).x k) =
          (∏ m : I, s_u.x m ^ (s_u.B k m)⁺.natAbs) +
            (∏ m : I, s_u.x m ^ (s_u.B k m)⁻.natAbs) := by
        rw [ClusterSeed.mutateWord_append, ClusterSeed.mutateWord_singleton]
        have hx_ne : s_u.x k ≠ 0 := clusterSeed_mutateWord_x_ne_zero hAlg hSkew u k
        have hSkew_u : s_u.Bᵀ = -s_u.B := by
          rw [hB_u_seed, ySeedAtWord_exchange]
          have := (isSkewSymmetrizer_ones_of_skew hSkew).matrixAtWord u
          ext a b; simpa using this.mul_apply b a
        have hmut_x := congrArg (fun g ↦ g.x k) (toGeometricSeed_mutate hSkew_u k)
        change s_u.x k * (s_u.mutate k).x k = _
        have hstep := (toGeometricSeed s_u).mul_mutate_x_same (k := k) hx_ne
        rw [hmut_x] at hstep
        simpa [toGeometricSeed, toWideMatrix, _root_.ClusterAlgebra.GeometricSeed.exchangePoly_def,
          _root_.ClusterAlgebra.GeometricSeed.clusterPosMonomial_def,
          _root_.ClusterAlgebra.GeometricSeed.clusterNegMonomial_def,
          _root_.ClusterAlgebra.GeometricSeed.stablePosMonomial_def,
          _root_.ClusterAlgebra.GeometricSeed.stableNegMonomial_def] using hstep
      have hz_eq : z_new = (s₀.mutateWord (u ++ [k])).x k :=
        mul_left_cancel₀ (clusterSeed_mutateWord_x_ne_zero hAlg hSkew u k)
          (heq_exch.trans hrel_seed.symm)
      rwa [hz_eq] at hz_new_spec
    · rw [_root_.ClusterAlgebra.GeometricSeed.mutateWord_append,
        _root_.ClusterAlgebra.GeometricSeed.mutateWord_singleton,
        _root_.ClusterAlgebra.GeometricSeed.mutate_x_of_ne _ hik,
        ClusterSeed.mutateWord_append, ClusterSeed.mutateWord_singleton,
        ClusterSeed.mutate_x_of_ne _ hik]
      exact ih i

/-- If two mutation words `w₁, w₂` produce the same `c`-matrix for a skew-symmetric cluster seed
`s₀` with algebraically independent initial cluster variables over `ℚ`, then their mutated cluster
tuples coincide: `(s₀.mutateWord w₁).x = (s₀.mutateWord w₂).x`. -/
theorem clusterSeed_x_eq_of_cMatrix_eq {I F : Type*} [Fintype I] [DecidableEq I]
    [Field F] [CharZero F] {s₀ : TauCeti.ClusterSeed I F}
    (hAlg : AlgebraicIndependent ℚ s₀.x) (hSkew : s₀.Bᵀ = -s₀.B) {w₁ w₂ : List I}
    (hC : (ySeedAtWord s₀.B w₁).cMatrix = (ySeedAtWord s₀.B w₂).cMatrix) :
    (s₀.mutateWord w₁).x = (s₀.mutateWord w₂).x := by
  have hx₀ : ∀ k : I, s₀.x k ≠ 0 := fun k ↦ by
    simpa using clusterSeed_mutateWord_x_ne_zero hAlg hSkew [] k
  ext i
  have h1 := matchesSpec_mutateWord hAlg hSkew w₁ i
  have h2 := matchesSpec_mutateWord hAlg hSkew w₂ i
  rw [universalGeometricSeed_x_eq_of_cMatrix_eq hSkew hC i] at h1
  exact matchesSpec_unique hx₀ h1 h2

/-- **Backward Direction of the Fomin--Zelevinsky Finite-Type Classification**: every
skew-symmetric cluster seed `s₀` with algebraically independent initial cluster variables whose
diagram graph is acyclic and whose Cartan counterpart is positive definite has only finitely many
cluster variables. -/
theorem finite_clusterVariables_of_acyclic_posDef {I F : Type*} [Fintype I] [DecidableEq I]
    [Field F] [CharZero F] {s₀ : TauCeti.ClusterSeed I F}
    (hAlg : AlgebraicIndependent ℚ s₀.x) (hSkew : s₀.Bᵀ = -s₀.B)
    (hAcyc : (TauCeti.diagramGraph s₀.B).IsAcyclic)
    (hPos : ((cartanCounterpart s₀.B).map (Int.cast : ℤ → ℚ)).PosDef) :
    s₀.clusterVariables.Finite := by
  have hCfin : (Set.range fun w : List I ↦ (ySeedAtWord s₀.B w).cMatrix).Finite :=
    finite_cMatrix_of_acyclic_posDef hSkew hAcyc hPos
  have hProdFin : (Set.range (fun w : List I ↦ (ySeedAtWord s₀.B w).cMatrix) ×ˢ
      (Set.univ : Set I)).Finite :=
    hCfin.prod Set.finite_univ
  let f : (Matrix I I ℤ × I) → F := fun p ↦
    @dite _ (∃ w : List I, (ySeedAtWord s₀.B w).cMatrix = p.1) (Classical.propDecidable _)
      (fun h ↦ (s₀.mutateWord (Classical.choose h)).x p.2) (fun _ ↦ 0)
  have hsub : s₀.clusterVariables ⊆
      f '' (Set.range (fun w : List I ↦ (ySeedAtWord s₀.B w).cMatrix) ×ˢ (Set.univ : Set I)) := by
    rintro y ⟨w, i, rfl⟩
    refine ⟨((ySeedAtWord s₀.B w).cMatrix, i), ⟨⟨w, rfl⟩, Set.mem_univ i⟩, ?_⟩
    have hex : ∃ w' : List I, (ySeedAtWord s₀.B w').cMatrix = (ySeedAtWord s₀.B w).cMatrix :=
      ⟨w, rfl⟩
    change @dite _ (∃ w' : List I, (ySeedAtWord s₀.B w').cMatrix = (ySeedAtWord s₀.B w).cMatrix)
      (Classical.propDecidable _) _ _ = _
    rw [dite_eq_left hex]
    exact congr_fun (clusterSeed_x_eq_of_cMatrix_eq hAlg hSkew (Classical.choose_spec hex)) i
  exact (hProdFin.image f).subset hsub

end UniquenessAndFiniteness

end PaperLib.ClusterAlgebra
