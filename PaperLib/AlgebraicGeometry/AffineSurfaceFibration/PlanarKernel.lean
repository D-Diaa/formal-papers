module

public import PaperLib.AlgebraicGeometry.AffineSurfaceFibration.LinearHypersurface
public import Mathlib.RingTheory.Localization.FractionRing

import PaperLib.AlgebraicGeometry.AffineSurfaceFibration.WeightedFactorization

/-!
# Miyanishi's 2D LFI Kernel Theorem and Infinite-Field Linearizability Descent

This module proves Miyanishi's 2D LFI Kernel Theorem over an arbitrary field of any characteristic
and the infinite-field specialization descent lemma for bivariate polynomial linearizability.

## Main declarations

* `MvPolynomial.exists_isCoordinate_mem_kerSubalgebra`
* `MvPolynomial.exists_isCoordinate_kerSubalgebra_eq_adjoin`
* `MvPolynomial.exists_isCoordinate_adjoin_of_mem_kerSubalgebra`
* `MvPolynomial.isLinearizable_of_mem_kerSubalgebra_of_irreducible_map`
* `MvPolynomial.isLinearizable_or_exists_isCoordinate_adjoin_of_mem_kerSubalgebra`
* `MvPolynomial.exists_aeval_ne_zero_of_infinite`
* `MvPolynomial.exists_isCoordinate_adjoin_of_fractionRing_mvPolynomial`
* `MvPolynomial.isLinearizable_of_isLinearizable_fractionRing_mvPolynomial`
* `MvPolynomial.isLinearizable_or_exists_isCoordinate_adjoin_of_fractionRing_mvPolynomial`
-/

public section

namespace MvPolynomial

open PaperLib.MvPolynomial
open Algebra Algebra.HigherDerivation

/-! ### 3. Miyanishi's 2D LFI Kernel Theorem over an arbitrary field -/

section PlanarKernelProof

variable {L : Type*} [Field L]

private lemma mvWeightedLeading_eq {σ : Type*} (w : σ → ℕ) (p : MvPolynomial σ L) :
    mvWeightedLeading w p = weightedHomogeneousComponent w (p.weightedTotalDegree w) p := rfl

private lemma monomial_fin2_eq {R : Type*} [CommRing R] (a b : ℕ) (c : R) :
    monomial (Finsupp.single 0 a + Finsupp.single 1 b) c =
      C c * (X 0 : MvPolynomial (Fin 2) R) ^ a * (X 1 : MvPolynomial (Fin 2) R) ^ b := by
  rw [X_pow_eq_monomial, X_pow_eq_monomial, C_mul_monomial, monomial_mul_monomial, mul_one, mul_one]

private lemma weightedTotalDegree_eq_of_isWeightedHomogeneous {R : Type*} [CommRing R]
    {w : Fin 2 → ℕ} {d : ℕ} {p : MvPolynomial (Fin 2) R}
    (hp : p.IsWeightedHomogeneous w d) (hne : p ≠ 0) : p.weightedTotalDegree w = d := by
  classical
  obtain ⟨m₀, hm₀⟩ := support_nonempty.mpr hne
  refine le_antisymm ?_ ?_
  · rw [weightedTotalDegree]
    exact Finset.sup_le fun m hm ↦ le_of_eq (hp (mem_support_iff.mp hm))
  · rw [weightedTotalDegree, ← hp (mem_support_iff.mp hm₀)]
    exact Finset.le_sup (f := fun s ↦ Finsupp.weight w s) hm₀

private lemma totalDegree_eq_weightedTotalDegree_one (p : MvPolynomial (Fin 2) L) :
    p.weightedTotalDegree ![1, 1] = p.totalDegree := by
  classical
  rw [weightedTotalDegree, totalDegree]
  refine Finset.sup_congr rfl fun m _ ↦ ?_
  rw [weight_fin2, Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Fin.sum_univ_two]
  simp

private lemma totalDegree_aeval_le_weighted (w : Fin 2 → ℕ)
    (φ : MvPolynomial (Fin 2) L →ₐ[L] MvPolynomial (Fin 2) L)
    (hφ : ∀ i : Fin 2, (φ (X i)).totalDegree ≤ w i) (p : MvPolynomial (Fin 2) L) :
    (φ p).totalDegree ≤ p.weightedTotalDegree w := by
  classical
  conv_lhs => rw [p.as_sum, map_sum]
  refine le_trans (totalDegree_finsetSum _ _) (Finset.sup_le fun m hm ↦ ?_)
  have hmon : monomial m (p.coeff m) = C (p.coeff m) * X 0 ^ m 0 * X 1 ^ m 1 := by
    rw [← monomial_fin2_eq, ← fin2_finsupp_eq]
  rw [hmon, map_mul, map_mul, map_pow, map_pow, C_eq_algebraMap, AlgHom.commutes,
    ← C_eq_algebraMap]
  have h1 : (C (p.coeff m) * φ (X 0) ^ m 0 * φ (X 1) ^ m 1).totalDegree ≤
      (C (p.coeff m) * φ (X 0) ^ m 0).totalDegree + (φ (X 1) ^ m 1).totalDegree :=
    totalDegree_mul _ _
  have h2 : (C (p.coeff m) * φ (X 0) ^ m 0).totalDegree ≤
      (C (p.coeff m)).totalDegree + (φ (X 0) ^ m 0).totalDegree :=
    totalDegree_mul _ _
  have h3 : (φ (X 0) ^ m 0).totalDegree ≤ m 0 * (φ (X 0)).totalDegree := totalDegree_pow _ _
  have h4 : (φ (X 1) ^ m 1).totalDegree ≤ m 1 * (φ (X 1)).totalDegree := totalDegree_pow _ _
  have hC : (C (p.coeff m) : MvPolynomial (Fin 2) L).totalDegree = 0 := totalDegree_C _
  have hle_m : Finsupp.weight w m ≤ p.weightedTotalDegree w :=
    Finset.le_sup (f := fun s ↦ Finsupp.weight w s) hm
  have hwm : Finsupp.weight w m = m 0 * w 0 + m 1 * w 1 := by
    rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ ↦ by simp), Fin.sum_univ_two]
    simp [mul_comm]
  have h0w : m 0 * (φ (X 0)).totalDegree ≤ m 0 * w 0 := Nat.mul_le_mul_left _ (hφ 0)
  have h1w : m 1 * (φ (X 1)).totalDegree ≤ m 1 * w 1 := Nat.mul_le_mul_left _ (hφ 1)
  omega

private lemma mem_adjoin_X_zero_iff (p : MvPolynomial (Fin 2) L) :
    p ∈ Algebra.adjoin L ({X 0} : Set (MvPolynomial (Fin 2) L)) ↔
      ∀ m ∈ p.support, m 1 = 0 := by
  classical
  constructor
  · intro hp
    refine Algebra.adjoin_induction (s := ({X 0} : Set (MvPolynomial (Fin 2) L)))
      (p := fun q _ ↦ ∀ m ∈ q.support, m 1 = 0) ?_ ?_ ?_ ?_ hp
    · rintro q hq m hm
      rw [Set.mem_singleton_iff] at hq
      subst hq
      rw [X, support_monomial] at hm
      simp only [one_ne_zero, ↓reduceIte, Finset.mem_singleton] at hm
      subst hm; simp
    · intro r m hm
      rw [← C_eq_algebraMap, C_apply, support_monomial] at hm
      split_ifs at hm with hr
      · simp at hm
      · rw [Finset.mem_singleton] at hm; subst hm; simp
    · intro x y _ _ ihx ihy m hm
      rcases Finset.mem_union.mp (support_add hm) with hmx | hmy
      · exact ihx m hmx
      · exact ihy m hmy
    · intro x y _ _ ihx ihy m hm
      rcases Finset.mem_add.mp (support_mul x y hm) with ⟨m₁, hm₁, m₂, hm₂, rfl⟩
      simp [ihx m₁ hm₁, ihy m₂ hm₂]
  · intro hall
    rw [p.as_sum]
    refine Subalgebra.sum_mem _ fun m hm ↦ ?_
    rw [fin2_finsupp_eq m, hall m hm, monomial_fin2_eq, pow_zero, mul_one, C_eq_algebraMap]
    exact Subalgebra.mul_mem _ (Subalgebra.algebraMap_mem _ _)
      (Subalgebra.pow_mem _ (Algebra.subset_adjoin (Set.mem_singleton _)) _)

/-- If `X 0 ∈ ker(D)` for a nontrivial LFI higher derivation `D` on `L[X 0, X 1]`, then
`ker(D) = Algebra.adjoin L {X 0}`. -/
private lemma kerSubalgebra_eq_adjoin_X_zero
    {D : HigherDerivation L (MvPolynomial (Fin 2) L)} (hD : D.IsLFI)
    (hD_nt : D.kerSubalgebra hD.1 ≠ ⊤)
    (hX0 : (X 0 : MvPolynomial (Fin 2) L) ∈ D.kerSubalgebra hD.1) :
    D.kerSubalgebra hD.1 = Algebra.adjoin L ({X 0} : Set (MvPolynomial (Fin 2) L)) := by
  classical
  refine le_antisymm ?_ (Algebra.adjoin_le (Set.singleton_subset_iff.mpr hX0))
  intro p hp
  by_contra hnot
  rw [mem_adjoin_X_zero_iff] at hnot
  push Not at hnot
  obtain ⟨m₀, hm₀, hm₀1⟩ := hnot
  have hn_pos : 0 < p.degreeOf 1 := by
    have hle : m₀ 1 ≤ p.degreeOf 1 := by
      rw [degreeOf_eq_sup]
      exact Finset.le_sup (f := fun s : Fin 2 →₀ ℕ ↦ s 1) hm₀
    omega
  let n := p.degreeOf 1
  let c : ℕ → MvPolynomial (Fin 2) L := fun j ↦
    ∑ m ∈ p.support.filter (fun m ↦ m 1 = j), C (p.coeff m) * X 0 ^ (m 0)
  have hc_mem : ∀ j, c j ∈ D.kerSubalgebra hD.1 := fun j ↦
    Subalgebra.sum_mem _ fun m _ ↦
      Subalgebra.mul_mem _ (Subalgebra.algebraMap_mem _ _) (Subalgebra.pow_mem _ hX0 _)
  have hp_eq : p = ∑ j ∈ Finset.range (n + 1), c j * X 1 ^ j := by
    have h1 : ∑ j ∈ Finset.range (n + 1), c j * X 1 ^ j =
        ∑ j ∈ Finset.range (n + 1),
          ∑ m ∈ p.support.filter (fun m ↦ m 1 = j), monomial m (p.coeff m) := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun m hm ↦ ?_
      have hm1 : m 1 = j := (Finset.mem_filter.mp hm).2
      rw [← hm1, ← monomial_fin2_eq, ← fin2_finsupp_eq]
    rw [h1, Finset.sum_fiberwise_of_maps_to (g := fun m : Fin 2 →₀ ℕ ↦ m 1)
      (t := Finset.range (n + 1))]
    · exact p.as_sum
    · intro m hm
      rw [Finset.mem_range]
      have hle : m 1 ≤ n := by
        dsimp only [n]; rw [degreeOf_eq_sup]; exact Finset.le_sup (f := fun s ↦ s 1) hm
      omega
  have hcn_ne : c n ≠ 0 := by
    have hex_mn : ∃ m ∈ p.support, m 1 = n := by
      have hne : p.support.Nonempty := ⟨m₀, hm₀⟩
      obtain ⟨m, hm, hm_eq⟩ := Finset.exists_mem_eq_sup' hne (fun s : Fin 2 →₀ ℕ ↦ s 1)
      refine ⟨m, hm, ?_⟩
      dsimp only [n]
      rw [degreeOf_eq_sup, ← Finset.sup'_eq_sup hne]
      exact hm_eq.symm
    obtain ⟨m, hm, hmn⟩ := hex_mn
    intro h0
    have hc_eq := congr_arg (fun q : MvPolynomial (Fin 2) L ↦ q.coeff (Finsupp.single 0 (m 0))) h0
    simp only [AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply] at hc_eq
    dsimp only [c] at hc_eq
    rw [coeff_sum] at hc_eq
    rw [Finset.sum_eq_single m] at hc_eq
    · simp only [X_pow_eq_monomial, C_mul_monomial, coeff_monomial, ↓reduceIte, mul_one] at hc_eq
      exact mem_support_iff.mp hm hc_eq
    · intro m' hm' hne
      have hm'1 : m' 1 = n := (Finset.mem_filter.mp hm').2
      have hm'0 : m' 0 ≠ m 0 := by
        intro heq
        apply hne
        rw [fin2_finsupp_eq m', fin2_finsupp_eq m, heq, hm'1, hmn]
      rw [X_pow_eq_monomial, C_mul_monomial, coeff_monomial]
      have hsne : Finsupp.single (0 : Fin 2) (m' 0) ≠ Finsupp.single 0 (m 0) := by
        intro heq
        exact hm'0 (by simpa using DFunLike.congr_fun heq 0)
      simp [hsne]
    · intro hnot; exact absurd (Finset.mem_filter.mpr ⟨hm, hmn⟩) hnot
  let Ksub := D.kerSubalgebra hD.1
  let Q : Polynomial Ksub :=
    (∑ j ∈ Finset.range (n + 1), Polynomial.C ⟨c j, hc_mem j⟩ * Polynomial.X ^ j) -
      Polynomial.C ⟨p, hp⟩
  have hQ_ne : Q ≠ 0 := by
    intro h0
    have hcoeff := congr_arg (fun r : Polynomial Ksub ↦ r.coeff n) h0
    rw [Polynomial.coeff_zero] at hcoeff
    dsimp only [Q] at hcoeff
    simp only [Polynomial.coeff_sub, Polynomial.coeff_C, show n ≠ 0 by omega, ↓reduceIte,
      sub_zero, Polynomial.finsetSum_coeff] at hcoeff
    rw [Finset.sum_eq_single n] at hcoeff
    · simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, ↓reduceIte, mul_one] at hcoeff
      exact hcn_ne (congr_arg Subtype.val hcoeff)
    · intro j _ hjn
      simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, Ne.symm hjn]
    · intro hnot; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self n)) hnot
  have hQ_eval : Polynomial.aeval (R := Ksub) (X 1 : MvPolynomial (Fin 2) L) Q = 0 := by
    dsimp only [Q]
    rw [map_sub, map_sum, Polynomial.aeval_C]
    have hsum : ∑ j ∈ Finset.range (n + 1),
        Polynomial.aeval (R := Ksub) (X 1 : MvPolynomial (Fin 2) L)
          (Polynomial.C ⟨c j, hc_mem j⟩ * Polynomial.X ^ j) = p := by
      rw [hp_eq]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [map_mul, Polynomial.aeval_C, map_pow, Polynomial.aeval_X]
      rfl
    rw [hsum]
    exact sub_self p
  have hX1 : (X 1 : MvPolynomial (Fin 2) L) ∈ D.kerSubalgebra hD.1 :=
    hD.mem_kerSubalgebra_of_isAlgebraic ⟨Q, hQ_ne, hQ_eval⟩
  apply hD_nt
  rw [_root_.eq_top_iff]
  intro r _
  suffices ∀ p : MvPolynomial (Fin 2) L, p ∈ D.kerSubalgebra hD.1 from this r
  intro p
  induction p using MvPolynomial.induction_on with
  | C a => exact Subalgebra.algebraMap_mem _ a
  | add a b iha ihb => exact Subalgebra.add_mem _ iha ihb
  | mul_X a i iha =>
    fin_cases i
    · exact Subalgebra.mul_mem _ iha hX0
    · exact Subalgebra.mul_mem _ iha hX1

private lemma kerSubalgebra_ne_top_conjAlgEquiv {R A B : Type*}
    [CommRing R] [CommRing A] [CommRing B] [Algebra R A] [Algebra R B]
    {D : HigherDerivation R A} (hD : D.IsLFI) (hnt : D.kerSubalgebra hD.1 ≠ ⊤)
    (e : A ≃ₐ[R] B) :
    (D.conjAlgEquiv e).kerSubalgebra (hD.conjAlgEquiv e).1 ≠ ⊤ := by
  intro htop
  apply hnt
  rw [_root_.eq_top_iff]
  intro r _
  have hmem : e r ∈ (D.conjAlgEquiv e).kerSubalgebra (hD.conjAlgEquiv e).1 := by
    rw [htop]; trivial
  intro n hn
  have h0 := hmem n hn
  simp only [conjAlgEquiv_apply, AlgEquiv.symm_apply_apply] at h0
  exact e.injective (h0.trans (map_zero e).symm)

private lemma exists_linearAut_of_linearForm {a₀ b₀ : L} (hab : a₀ ≠ 0 ∨ b₀ ≠ 0) :
    ∃ e : MvPolynomial (Fin 2) L ≃ₐ[L] MvPolynomial (Fin 2) L,
      e (C a₀ * X 0 + C b₀ * X 1) = X 0 ∧
      (∀ d p, mvWeightedComp ![1, 1] d (e p) = e (mvWeightedComp ![1, 1] d p)) ∧
      (∀ p, (e p).totalDegree = p.totalDegree) := by
  have hmake : ∀ {u v : L} (hu : u ≠ 0),
      ∃ e : MvPolynomial (Fin 2) L ≃ₐ[L] MvPolynomial (Fin 2) L,
        e (C u * X 0 + C v * X 1) = X 0 ∧
        (∀ i : Fin 2, (e (X i)).IsWeightedHomogeneous ![1, 1] 1) ∧
        (∀ i : Fin 2, (e.symm (X i)).IsWeightedHomogeneous ![1, 1] 1) := by
    intro u v hu
    let toFun : MvPolynomial (Fin 2) L →ₐ[L] MvPolynomial (Fin 2) L :=
      aeval ![C u⁻¹ * (X 0 - C v * X 1), X 1]
    let invFun : MvPolynomial (Fin 2) L →ₐ[L] MvPolynomial (Fin 2) L :=
      aeval ![C u * X 0 + C v * X 1, X 1]
    have hli : toFun.comp invFun = AlgHom.id L _ := by
      refine algHom_ext fun i ↦ ?_
      fin_cases i
      · change toFun (invFun (X 0)) = X 0
        simp only [toFun, invFun, aeval_X, Matrix.cons_val_zero, map_add, map_mul, aeval_C,
          Matrix.cons_val_one, ← C_eq_algebraMap]
        rw [← mul_assoc, ← map_mul, mul_inv_cancel₀ hu, map_one, one_mul, sub_add_cancel]
      · simp [toFun, invFun]
    have hri : invFun.comp toFun = AlgHom.id L _ := by
      refine algHom_ext fun i ↦ ?_
      fin_cases i
      · change invFun (toFun (X 0)) = X 0
        simp only [toFun, invFun, aeval_X, Matrix.cons_val_zero, map_mul, map_sub, aeval_C,
          Matrix.cons_val_one, ← C_eq_algebraMap]
        rw [add_sub_cancel_right, ← mul_assoc, ← map_mul, inv_mul_cancel₀ hu, map_one, one_mul]
      · simp [toFun, invFun]
    let e : MvPolynomial (Fin 2) L ≃ₐ[L] MvPolynomial (Fin 2) L :=
      AlgEquiv.ofAlgHom toFun invFun hli hri
    have hX0 : (X 0 : MvPolynomial (Fin 2) L).IsWeightedHomogeneous ![1, 1] 1 :=
      isWeightedHomogeneous_X (R := L) ![1, 1] 0
    have hX1 : (X 1 : MvPolynomial (Fin 2) L).IsWeightedHomogeneous ![1, 1] 1 :=
      isWeightedHomogeneous_X (R := L) ![1, 1] 1
    refine ⟨e, ?_, ?_, ?_⟩
    · have := AlgHom.congr_fun hli (X 0)
      simpa [e, invFun] using this
    · intro i
      fin_cases i
      · change (e (X 0)).IsWeightedHomogeneous ![1, 1] 1
        have he0 : e (X 0) = C u⁻¹ * (X 0 - C v * X 1) := by simp [e, toFun]
        rw [he0]
        have h1 := (isWeightedHomogeneous_C ![1, 1] v).mul hX1
        rw [zero_add] at h1
        have h2 := (isWeightedHomogeneous_C ![1, 1] u⁻¹).mul (hX0.sub h1)
        rwa [zero_add] at h2
      · change (e (X 1)).IsWeightedHomogeneous ![1, 1] 1
        have he1 : e (X 1) = X 1 := by simp [e, toFun]
        rw [he1]; exact hX1
    · intro i
      fin_cases i
      · change (e.symm (X 0)).IsWeightedHomogeneous ![1, 1] 1
        have hes0 : e.symm (X 0) = C u * X 0 + C v * X 1 := by simp [e, invFun]
        rw [hes0]
        have h1 := (isWeightedHomogeneous_C ![1, 1] u).mul hX0
        have h2 := (isWeightedHomogeneous_C ![1, 1] v).mul hX1
        rw [zero_add] at h1 h2
        exact h1.add h2
      · change (e.symm (X 1)).IsWeightedHomogeneous ![1, 1] 1
        have hes1 : e.symm (X 1) = X 1 := by simp [e, invFun]
        rw [hes1]; exact hX1
  have hhom_pres : ∀ (e : MvPolynomial (Fin 2) L ≃ₐ[L] MvPolynomial (Fin 2) L),
      (∀ i : Fin 2, (e (X i)).IsWeightedHomogeneous ![1, 1] 1) →
      (∀ i : Fin 2, (e.symm (X i)).IsWeightedHomogeneous ![1, 1] 1) →
      (∀ d p, mvWeightedComp ![1, 1] d (e p) = e (mvWeightedComp ![1, 1] d p)) ∧
      (∀ p, (e p).totalDegree = p.totalDegree) := by
    intro e he hes
    have hpres : ∀ (k : ℕ) (q : MvPolynomial (Fin 2) L),
        q.IsWeightedHomogeneous ![1, 1] k → (e q).IsWeightedHomogeneous ![1, 1] k := by
      intro k q hq
      rw [q.as_sum, map_sum]
      refine IsWeightedHomogeneous.sum _ _ _ fun m hm ↦ ?_
      have hmon : monomial m (q.coeff m) = C (q.coeff m) * X 0 ^ m 0 * X 1 ^ m 1 := by
        rw [← monomial_fin2_eq, ← fin2_finsupp_eq]
      rw [hmon, map_mul, map_mul, map_pow, map_pow,
        C_eq_algebraMap, AlgEquiv.commutes, ← C_eq_algebraMap]
      have hdeg : m 0 + m 1 = k := by
        have hw := hq (mem_support_iff.mp hm)
        rw [weight_fin2] at hw; omega
      have h1 := ((isWeightedHomogeneous_C ![1, 1] (q.coeff m)).mul ((he 0).pow (m 0))).mul
        ((he 1).pow (m 1))
      simpa [hdeg] using h1
    have hcomp : ∀ d p, mvWeightedComp ![1, 1] d (e p) = e (mvWeightedComp ![1, 1] d p) := by
      intro d p
      obtain ⟨s, hs⟩ := mvWeightedComp_sum ![1, 1] p
      conv_lhs => rw [hs, map_sum, map_sum]
      have hsame : ∀ j : ℤ,
          mvWeightedComp ![1, 1] j (e (mvWeightedComp ![1, 1] j p)) =
            e (mvWeightedComp ![1, 1] j p) := by
        intro j
        by_cases hj : 0 ≤ j
        · have hq : (mvWeightedComp ![1, 1] j p).IsWeightedHomogeneous ![1, 1] j.toNat := by
            rw [mvWeightedComp_of_nonneg _ hj]
            exact weightedHomogeneousComponent_isWeightedHomogeneous j.toNat p
          have hres := (hpres j.toNat _ hq).weightedHomogeneousComponent_same
          rw [← mvWeightedComp_of_nonneg ![1, 1] hj] at hres
          exact hres
        · simp [mvWeightedComp_of_neg _ (lt_of_not_ge hj)]
      by_cases hds : d ∈ s
      · rw [Finset.sum_eq_single d]
        · exact hsame d
        · intro j _ hjd
          rw [← hsame j, mvWeightedComp_orth ![1, 1] d j _ (Ne.symm hjd)]
        · intro hnot; exact absurd hds hnot
      · have hp0 : mvWeightedComp ![1, 1] d p = 0 := by
          rw [congr_arg (mvWeightedComp ![1, 1] d) hs, map_sum]
          exact Finset.sum_eq_zero fun j hj ↦
            mvWeightedComp_orth ![1, 1] d j p (fun h ↦ hds (h ▸ hj))
        rw [hp0, map_zero]
        refine Finset.sum_eq_zero fun j hj ↦ ?_
        rw [← hsame j, mvWeightedComp_orth ![1, 1] d j _ (fun h ↦ hds (h ▸ hj))]
    have hle_deg : ∀ (φ : MvPolynomial (Fin 2) L ≃ₐ[L] MvPolynomial (Fin 2) L),
        (∀ i : Fin 2, (φ (X i)).IsWeightedHomogeneous ![1, 1] 1) →
        ∀ p, (φ p).totalDegree ≤ p.totalDegree := by
      intro φ hφ p
      conv_rhs => rw [← totalDegree_eq_weightedTotalDegree_one]
      refine totalDegree_aeval_le_weighted ![1, 1] φ.toAlgHom (fun i ↦ ?_) p
      rw [← totalDegree_eq_weightedTotalDegree_one]
      have h1 : (φ (X i)).weightedTotalDegree ![1, 1] ≤ 1 := by
        rw [weightedTotalDegree]
        refine Finset.sup_le fun m hm ↦ le_of_eq (hφ i (mem_support_iff.mp hm))
      fin_cases i <;> simpa using h1
    refine ⟨hcomp, fun p ↦ le_antisymm (hle_deg e he p) ?_⟩
    simpa using hle_deg e.symm hes (e p)
  by_cases ha : a₀ ≠ 0
  · obtain ⟨e, he0, heh, hesh⟩ := hmake ha
    obtain ⟨hc, hd⟩ := hhom_pres e heh hesh
    exact ⟨e, he0, hc, hd⟩
  · have hb : b₀ ≠ 0 := hab.resolve_left ha
    have ha0 : a₀ = 0 := not_not.mp ha
    obtain ⟨e₁, he₁, he₁h, he₁sh⟩ := hmake (u := b₀) (v := a₀) hb
    let e := (swapAut (R := L) (0 : Fin 2) 1).trans e₁
    have heh : ∀ i : Fin 2, (e (X i)).IsWeightedHomogeneous ![1, 1] 1 := fun i ↦ by
      fin_cases i
      · change (e (X 0)).IsWeightedHomogeneous ![1, 1] 1
        simp only [e, AlgEquiv.trans_apply, swapAut_X_left]; exact he₁h 1
      · change (e (X 1)).IsWeightedHomogeneous ![1, 1] 1
        simp only [e, AlgEquiv.trans_apply, swapAut_X_right]; exact he₁h 0
    have hesh : ∀ i : Fin 2, (e.symm (X i)).IsWeightedHomogeneous ![1, 1] 1 := fun i ↦ by
      have hsw : ∀ j : Fin 2,
          ((swapAut (R := L) (0 : Fin 2) 1).symm (X j)).IsWeightedHomogeneous ![1, 1] 1 := by
        intro j; fin_cases j
        · change ((swapAut (R := L) (0 : Fin 2) 1).symm (X 0)).IsWeightedHomogeneous ![1, 1] 1
          rw [swapAut_symm, swapAut_X_left]; exact isWeightedHomogeneous_X (R := L) ![1, 1] 1
        · change ((swapAut (R := L) (0 : Fin 2) 1).symm (X 1)).IsWeightedHomogeneous ![1, 1] 1
          rw [swapAut_symm, swapAut_X_right]; exact isWeightedHomogeneous_X (R := L) ![1, 1] 0
      have h1 := he₁sh i
      change ((swapAut (R := L) (0 : Fin 2) 1).symm (e₁.symm (X i))).IsWeightedHomogeneous
        ![1, 1] 1
      rw [(e₁.symm (X i)).as_sum, map_sum]
      refine IsWeightedHomogeneous.sum _ _ _ fun m hm ↦ ?_
      have hmon : monomial m ((e₁.symm (X i)).coeff m) =
          C ((e₁.symm (X i)).coeff m) * X 0 ^ m 0 * X 1 ^ m 1 := by
        rw [← monomial_fin2_eq, ← fin2_finsupp_eq]
      rw [hmon, map_mul, map_mul, map_pow, map_pow,
        C_eq_algebraMap, AlgEquiv.commutes, ← C_eq_algebraMap]
      have hdeg : m 0 + m 1 = 1 := by
        have hw := h1 (mem_support_iff.mp hm)
        rw [weight_fin2] at hw; omega
      have h2 := ((isWeightedHomogeneous_C ![1, 1] ((e₁.symm (X i)).coeff m)).mul
        ((hsw 0).pow (m 0))).mul ((hsw 1).pow (m 1))
      simpa [hdeg] using h2
    obtain ⟨hc, hd⟩ := hhom_pres e heh hesh
    refine ⟨e, ?_, hc, hd⟩
    have hsw : (swapAut (R := L) (0 : Fin 2) 1) (C a₀ * X 0 + C b₀ * X 1) =
        C b₀ * X 0 + C a₀ * X 1 := by
      rw [map_add, map_mul, map_mul, C_eq_algebraMap,
        AlgEquiv.commutes, AlgEquiv.commutes, ← C_eq_algebraMap,
        swapAut_X_left, swapAut_X_right, add_comm]
    change e₁ ((swapAut (R := L) (0 : Fin 2) 1) (C a₀ * X 0 + C b₀ * X 1)) = X 0
    rw [hsw]
    exact he₁

/-- **Miyanishi's 2D LFI Coordinate Existence Theorem (arbitrary field, all characteristics)**:
every nontrivial LFI higher `L`-derivation on `MvPolynomial (Fin 2) L` contains a coordinate
in its kernel. -/
theorem exists_isCoordinate_mem_kerSubalgebra
    {D : HigherDerivation L (MvPolynomial (Fin 2) L)} (hD : D.IsLFI)
    (hD_nt : D.kerSubalgebra hD.1 ≠ ⊤) :
    ∃ u : MvPolynomial (Fin 2) L, u.IsCoordinate ∧ u ∈ D.kerSubalgebra hD.1 := by
  classical
  -- Step 0: strong induction on d = g.totalDegree ≥ 1 for g ∈ ker(D)
  suffices hstrong : ∀ (d : ℕ), 1 ≤ d →
      ∀ (D : HigherDerivation L (MvPolynomial (Fin 2) L)) (hD : D.IsLFI),
        D.kerSubalgebra hD.1 ≠ ⊤ →
        ∀ g ∈ D.kerSubalgebra hD.1, g.totalDegree = d →
          ∃ u : MvPolynomial (Fin 2) L, u.IsCoordinate ∧ u ∈ D.kerSubalgebra hD.1 by
    have hker_ne_bot : D.kerSubalgebra hD.1 ≠ ⊥ := by
      intro hbot
      obtain ⟨ePoly⟩ := hD.exists_algEquiv_polynomial_of_kerSubalgebra_eq_bot hbot hD_nt
      have htr := ePoly.trdeg_eq
      rw [Polynomial.trdeg_of_isDomain, MvPolynomial.trdeg_of_isDomain] at htr
      simp at htr
    have hex_g : ∃ g ∈ D.kerSubalgebra hD.1, 1 ≤ g.totalDegree := by
      by_contra hall
      push Not at hall
      apply hker_ne_bot
      rw [eq_bot_iff]
      intro g hg
      have hd0 : g.totalDegree = 0 := by have := hall g hg; omega
      have hC : g = C (g.coeff 0) := totalDegree_eq_zero_iff_eq_C.mp hd0
      rw [hC, C_eq_algebraMap]
      exact Subalgebra.algebraMap_mem _ _
    obtain ⟨g, hg, hgd⟩ := hex_g
    exact hstrong g.totalDegree hgd D hD hD_nt g hg rfl
  intro d
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro hd1 D hD hD_nt g hg hgd
    -- Base case d = 1: linear polynomial is a coordinate
    by_cases hd_eq1 : d = 1
    · have hlin : g = C (g.coeff 0) + C (g.coeff (Finsupp.single 0 1)) * X 0 +
          C (g.coeff (Finsupp.single 1 1)) * X 1 := by
        ext m
        have hm_cases : m = 0 ∨ m = Finsupp.single 0 1 ∨ m = Finsupp.single 1 1 ∨
            2 ≤ m 0 + m 1 := by
          by_cases h0 : m 0 + m 1 ≥ 2
          · exact Or.inr (Or.inr (Or.inr h0))
          · have hlt : m 0 + m 1 ≤ 1 := by omega
            have h1 : (m 0 = 0 ∧ m 1 = 0) ∨ (m 0 = 1 ∧ m 1 = 0) ∨ (m 0 = 0 ∧ m 1 = 1) := by omega
            rcases h1 with ⟨h00, h01⟩ | ⟨h10, h11⟩ | ⟨h20, h21⟩
            · left; rw [fin2_finsupp_eq m, h00, h01]; simp
            · right; left; rw [fin2_finsupp_eq m, h10, h11]; simp
            · right; right; left; rw [fin2_finsupp_eq m, h20, h21]; simp
        rcases hm_cases with rfl | rfl | rfl | hge
        · simp [coeff_C, coeff_C_mul, coeff_X]
        · have h01 : (0 : Fin 2 →₀ ℕ) ≠ Finsupp.single 0 1 := Ne.symm (by simp)
          simp [coeff_C, coeff_C_mul, coeff_X, Finsupp.single_eq_single_iff, h01]
        · have h02 : (0 : Fin 2 →₀ ℕ) ≠ Finsupp.single 1 1 := Ne.symm (by simp)
          simp [coeff_C, coeff_C_mul, coeff_X, Finsupp.single_eq_single_iff, h02]
        · have hgm0 : g.coeff m = 0 := by
            by_contra hne
            have hle : m 0 + m 1 ≤ g.totalDegree := by
              rw [totalDegree]
              have hsum : m.sum (fun _ k ↦ k) = m 0 + m 1 := by
                rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Fin.sum_univ_two]
              rw [← hsum]
              exact Finset.le_sup (f := fun s : Fin 2 →₀ ℕ ↦ s.sum fun _ e ↦ e)
                (mem_support_iff.mpr hne)
            omega
          have hne0 : (0 : Fin 2 →₀ ℕ) ≠ m := fun h ↦ by subst h; simp at hge
          have hne1 : Finsupp.single (0 : Fin 2) 1 ≠ m := fun h ↦ by subst h; simp at hge
          have hne2 : Finsupp.single (1 : Fin 2) 1 ≠ m := fun h ↦ by subst h; simp at hge
          simp only [hgm0, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_C, hne0,
            ↓reduceIte, X, C_mul_monomial, coeff_monomial, hne1, hne2, add_zero]
      have hab : g.coeff (Finsupp.single 0 1) ≠ 0 ∨ g.coeff (Finsupp.single 1 1) ≠ 0 := by
        by_contra hboth
        push Not at hboth
        rw [hboth.1, hboth.2] at hlin
        simp only [map_zero, zero_mul, add_zero] at hlin
        have : g.totalDegree = 0 := by rw [hlin, totalDegree_C]
        omega
      obtain ⟨e, he0, _, _⟩ := exists_linearAut_of_linearForm hab
      have hcoord : g.IsCoordinate := by
        have hlin' : g - C (g.coeff 0) = C (g.coeff (Finsupp.single 0 1)) * X 0 +
            C (g.coeff (Finsupp.single 1 1)) * X 1 := by
          conv_lhs => arg 1; rw [hlin]
          ring
        have h1 : (g - C (g.coeff 0)).IsCoordinate := by
          rw [hlin', isCoordinate_iff_exists_apply_X 0]
          exact ⟨e.symm, by simpa using (congr_arg e.symm he0).symm⟩
        have h2 := h1.add_C (g.coeff 0)
        rwa [sub_add_cancel] at h2
      exact ⟨g, hcoord, hg⟩
    -- Inductive case d ≥ 2
    have hd2 : 2 ≤ d := by omega
    -- Step 1: (1, 1)-homogenize D -> Dh, find linear form in ker(Dh) via AlgebraicClosure
    let w1 : Fin 2 → ℕ := ![1, 1]
    have hg_ne : g ≠ 0 := fun h0 ↦ by rw [h0, totalDegree_zero] at hgd; omega
    obtain ⟨M1, Dh, hDh, hDh_nt, hDh_hom, hDh_lead⟩ :=
      exists_weightedHomogenized_mvPolynomial w1 hD hD_nt
    let g1 := mvWeightedLeading w1 g
    have hg1_ker : g1 ∈ Dh.kerSubalgebra hDh.1 := hDh_lead g hg
    have hg1_ne : g1 ≠ 0 := mvWeightedLeading_ne_zero w1 hg_ne
    have hg1_deg : g.weightedTotalDegree w1 = d := by
      rw [totalDegree_eq_weightedTotalDegree_one, hgd]
    have hg1_wh : g1.IsWeightedHomogeneous w1 d :=
      hg1_deg ▸ mvWeightedLeading_isWeightedHomogeneous w1 g
    -- Base change Dh to AlgebraicClosure L to extract a linear factor in ker(Dh_bar)
    let Lbar := AlgebraicClosure L
    let ι : MvPolynomial (Fin 2) L →+* MvPolynomial (Fin 2) Lbar :=
      MvPolynomial.map (algebraMap L Lbar)
    let Dh_bar := Dh.mvPolynomialBaseChange (L := Lbar) hDh.2.1
    have hDh_bar : Dh_bar.IsLFI := isLFI_mvPolynomialBaseChange hDh
    have hg1_bar_ne : ι g1 ≠ 0 := fun h0 ↦
      hg1_ne (MvPolynomial.map_injective _ (algebraMap L Lbar).injective
        (h0.trans (map_zero _).symm))
    have hg1_bar_wh : (ι g1).IsWeightedHomogeneous w1 d := fun m hm ↦
      hg1_wh (by rw [coeff_map] at hm; exact fun h0 ↦ hm (by rw [h0, map_zero]))
    have hg1_bar_ker : ι g1 ∈ Dh_bar.kerSubalgebra hDh_bar.1 := by
      intro n hn
      rw [mvPolynomialBaseChange_map, hg1_ker n hn, map_zero]
    have hex_lin_bar : ∃ a b : Lbar, (a ≠ 0 ∨ b ≠ 0) ∧
        C a * ι (X 0) + C b * ι (X 1) ∈ Dh_bar.kerSubalgebra hDh_bar.1 := by
      rcases exists_weighted_factor_of_isWeightedHomogeneous one_pos one_pos
          (Nat.coprime_one_left 1) hg1_bar_wh (by omega) with
          ⟨q, hq⟩ | ⟨q, hq⟩ | ⟨μ, hμ0, q, hq⟩
      · have hq0 : q ≠ 0 := right_ne_zero_of_mul (hq ▸ hg1_bar_ne)
        have hX0 := ((hDh_bar.mul_mem_kerSubalgebra_iff (X_ne_zero 0) hq0).mp (hq ▸ hg1_bar_ker)).1
        exact ⟨1, 0, Or.inl one_ne_zero, by simpa [ι] using hX0⟩
      · have hq0 : q ≠ 0 := right_ne_zero_of_mul (hq ▸ hg1_bar_ne)
        have hX1 := ((hDh_bar.mul_mem_kerSubalgebra_iff (X_ne_zero 1) hq0).mp (hq ▸ hg1_bar_ker)).1
        exact ⟨0, 1, Or.inr one_ne_zero, by simpa [ι] using hX1⟩
      · have hq0 : q ≠ 0 := right_ne_zero_of_mul (hq ▸ hg1_bar_ne)
        have hf0 : (X 0 ^ 1 - C μ * X 1 ^ 1 : MvPolynomial (Fin 2) Lbar) ≠ 0 :=
          left_ne_zero_of_mul (hq ▸ hg1_bar_ne)
        have hfK := ((hDh_bar.mul_mem_kerSubalgebra_iff hf0 hq0).mp (hq ▸ hg1_bar_ker)).1
        refine ⟨1, -μ, Or.inl one_ne_zero, ?_⟩
        have heq : C (1 : Lbar) * ι (X 0) + C (-μ) * ι (X 1) = X 0 ^ 1 - C μ * X 1 ^ 1 := by
          simp only [ι, map_X, map_one, one_mul, map_neg, pow_one]; ring
        rwa [heq]
    obtain ⟨a_bar, b_bar, hab_bar, hlin_bar⟩ := hex_lin_bar
    obtain ⟨a₀, b₀, hab₀, hlin₀⟩ :=
      exists_mem_kerSubalgebra_linearComb_of_baseChange hDh hab_bar hlin_bar
    -- Step 2: linear coordinate change sending C a₀ * X 0 + C b₀ * X 1 -> X 0
    obtain ⟨e, he0, he_comp, he_deg⟩ := exists_linearAut_of_linearForm hab₀
    let D' := D.conjAlgEquiv e
    have hD' : D'.IsLFI := hD.conjAlgEquiv e
    have hD'_nt : D'.kerSubalgebra hD'.1 ≠ ⊤ := kerSubalgebra_ne_top_conjAlgEquiv hD hD_nt e
    let g' := e g
    have hg'_ker : g' ∈ D'.kerSubalgebra hD'.1 := fun n hn ↦ by
      simp only [D', g', conjAlgEquiv_apply, AlgEquiv.symm_apply_apply, hg n hn, map_zero]
    have hg'_deg : g'.totalDegree = d := (he_deg g).trans hgd
    -- Check if g' ∈ adjoin L {X 0}: if so, X 0 ∈ ker(D') -> coordinate e.symm (X 0) ∈ ker(D)!
    by_cases hg'_X0 : g' ∈ Algebra.adjoin L ({X 0} : Set (MvPolynomial (Fin 2) L))
    · have hsub_ker : g' - C (g'.coeff 0) ∈ D'.kerSubalgebra hD'.1 :=
        Subalgebra.sub_mem _ hg'_ker (Subalgebra.algebraMap_mem _ _)
      have hX0_dvd : X 0 ∣ (g' - C (g'.coeff 0)) := by
        refine X_dvd_of_forall_pos 0 fun m hm ↦ ?_
        have hneq0 : m ≠ 0 := by
          intro h0; subst h0
          have hc : (g' - C (g'.coeff 0)).coeff 0 = 0 := by
            simp [AddMonoidAlgebra.coeff_sub, coeff_C]
          exact mem_support_iff.mp hm hc
        have hm1 : m 1 = 0 := by
          have hm_g' : m ∈ g'.support := by
            by_contra hnot
            have hc : (g' - C (g'.coeff 0)).coeff m = 0 := by
              simp only [AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply,
                notMem_support_iff.mp hnot, coeff_C, Ne.symm hneq0, ↓reduceIte, sub_zero]
            exact mem_support_iff.mp hm hc
          exact (mem_adjoin_X_zero_iff g').mp hg'_X0 m hm_g'
        by_contra h0
        have hm0 : m 0 = 0 := by omega
        exact hneq0 (by rw [fin2_finsupp_eq m, hm0, hm1]; simp)
      rcases hX0_dvd with ⟨q, hq⟩
      have hsub_ne : g' - C (g'.coeff 0) ≠ 0 := by
        intro h0
        have heq : g' = C (g'.coeff 0) := sub_eq_zero.mp h0
        have : g'.totalDegree = 0 := by rw [heq, totalDegree_C]
        omega
      have hq0 : q ≠ 0 := right_ne_zero_of_mul (hq ▸ hsub_ne)
      have hX0_ker : (X 0 : MvPolynomial (Fin 2) L) ∈ D'.kerSubalgebra hD'.1 :=
        ((hD'.mul_mem_kerSubalgebra_iff (X_ne_zero 0) hq0).mp (hq ▸ hsub_ker)).1
      refine ⟨e.symm (X 0), (isCoordinate_X 0).algEquiv e.symm, fun n hn ↦ ?_⟩
      have h0 := hX0_ker n hn
      simp only [D', conjAlgEquiv_apply] at h0
      exact e.injective (h0.trans (map_zero e).symm)
    -- Step 3: Show the (1, 1)-leading form of g' is C α * X 0 ^ d with α ≠ 0
    let Dh' := Dh.conjAlgEquiv e
    have hDh' : Dh'.IsLFI := hDh.conjAlgEquiv e
    have hDh'_nt : Dh'.kerSubalgebra hDh'.1 ≠ ⊤ := kerSubalgebra_ne_top_conjAlgEquiv hDh hDh_nt e
    have hX0_Dh' : (X 0 : MvPolynomial (Fin 2) L) ∈ Dh'.kerSubalgebra hDh'.1 := by
      intro n hn
      have hs0 : e.symm (X 0) = C a₀ * X 0 + C b₀ * X 1 := by
        simpa using (congr_arg e.symm he0).symm
      simp only [Dh', conjAlgEquiv_apply, hs0, hlin₀ n hn, map_zero]
    have hDh'_ker_eq := kerSubalgebra_eq_adjoin_X_zero hDh' hDh'_nt hX0_Dh'
    have hg'1_eq : mvWeightedLeading w1 g' = e g1 := by
      have hg'deg : g'.weightedTotalDegree w1 = d := by
        rw [totalDegree_eq_weightedTotalDegree_one, hg'_deg]
      have h1 := he_comp (d : ℤ) g
      rw [mvWeightedComp_of_nonneg w1 (Int.natCast_nonneg d), Int.toNat_natCast] at h1
      simpa [mvWeightedLeading_eq, hg'deg, hg1_deg, g', g1] using h1
    have hg'1_ker : mvWeightedLeading w1 g' ∈ Algebra.adjoin L ({X 0} : Set _) := by
      rw [← hDh'_ker_eq, hg'1_eq]
      intro n hn
      simp only [Dh', conjAlgEquiv_apply, AlgEquiv.symm_apply_apply, hg1_ker n hn, map_zero]
    let α : L := g'.coeff (Finsupp.single 0 d)
    have hα_ne : α ≠ 0 := by
      have hne1 : mvWeightedLeading w1 g' ≠ 0 := by
        rw [hg'1_eq]
        exact fun h0 ↦ hg1_ne (e.injective (h0.trans (map_zero e).symm))
      obtain ⟨m, hm⟩ := support_nonempty.mpr hne1
      have hm1 : m 1 = 0 := (mem_adjoin_X_zero_iff _).mp hg'1_ker m hm
      have hmw : m 0 + m 1 = d := by
        have hg'deg : g'.weightedTotalDegree w1 = d := by
          rw [totalDegree_eq_weightedTotalDegree_one, hg'_deg]
        have hw := (hg'deg ▸ mvWeightedLeading_isWeightedHomogeneous w1 g') (mem_support_iff.mp hm)
        rw [weight_fin2] at hw; omega
      have hmeq : m = Finsupp.single 0 d := by
        rw [fin2_finsupp_eq m, hm1, show m 0 = d by omega]; simp
      have hc := mem_support_iff.mp hm
      rw [hmeq, mvWeightedLeading_eq, totalDegree_eq_weightedTotalDegree_one, hg'_deg,
        coeff_weightedHomogeneousComponent] at hc
      have hwt : Finsupp.weight w1 (Finsupp.single 0 d) = d := by rw [weight_fin2]; simp
      simpa [hwt, α] using hc
    have hm_lt_d : ∀ m ∈ g'.support, 1 ≤ m 1 → m 0 + m 1 < d := by
      intro m hm hm1
      have hle : m 0 + m 1 ≤ d := by
        rw [← hg'_deg, totalDegree]
        have hsum : m.sum (fun _ k ↦ k) = m 0 + m 1 := by
          rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Fin.sum_univ_two]
        rw [← hsum]
        exact Finset.le_sup (f := fun s : Fin 2 →₀ ℕ ↦ s.sum fun _ e ↦ e) hm
      by_contra hge
      have heq : m 0 + m 1 = d := by omega
      have hwt : Finsupp.weight w1 m = g'.weightedTotalDegree w1 := by
        rw [totalDegree_eq_weightedTotalDegree_one, hg'_deg, weight_fin2]; omega
      have hmem1 : m ∈ (mvWeightedLeading w1 g').support := by
        simp only [mem_support_iff, mvWeightedLeading_eq, coeff_weightedHomogeneousComponent,
          hwt, ↓reduceIte]
        exact mem_support_iff.mp hm
      have := (mem_adjoin_X_zero_iff _).mp hg'1_ker m hmem1
      omega
    -- Step 4: Choose weight (q, p) via ρ = min { (d - m 0) / m 1 | m ∈ g'.support, m 1 ≥ 1 }
    let S₁ : Finset (Fin 2 →₀ ℕ) := g'.support.filter (fun m ↦ 1 ≤ m 1)
    have hS₁ : S₁.Nonempty := by
      rw [mem_adjoin_X_zero_iff] at hg'_X0
      push Not at hg'_X0
      obtain ⟨m, hm, hm1⟩ := hg'_X0
      exact ⟨m, Finset.mem_filter.mpr ⟨hm, Nat.pos_of_ne_zero hm1⟩⟩
    let ratio : (Fin 2 →₀ ℕ) → ℚ := fun m ↦ ((d - m 0 : ℕ) : ℚ) / (m 1 : ℚ)
    let ρ : ℚ := S₁.inf' hS₁ ratio
    obtain ⟨mstar, hmstar_mem, hmstar_eq⟩ := Finset.exists_mem_eq_inf' hS₁ ratio
    have hmstar_supp : mstar ∈ g'.support := (Finset.mem_filter.mp hmstar_mem).1
    have hmstar_1 : 1 ≤ mstar 1 := (Finset.mem_filter.mp hmstar_mem).2
    have hρ_gt1 : (1 : ℚ) < ρ := by
      dsimp only [ρ]; rw [hmstar_eq]
      dsimp only [ratio]
      have hlt := hm_lt_d mstar hmstar_supp hmstar_1
      have hm1_pos : (0 : ℚ) < (mstar 1 : ℚ) := by positivity
      rw [one_lt_div hm1_pos]
      have : mstar 1 < d - mstar 0 := by omega
      exact_mod_cast this
    let p : ℕ := ρ.num.toNat
    let q : ℕ := ρ.den
    have hq_pos : 0 < q := ρ.pos
    have hρ_num_pos : 0 < ρ.num := Rat.num_pos.mpr (lt_trans zero_lt_one hρ_gt1)
    have hp_cast : (p : ℤ) = ρ.num := Int.toNat_of_nonneg (le_of_lt hρ_num_pos)
    have hp_pos : 0 < p := by omega
    have hρ_eq : (p : ℚ) / (q : ℚ) = ρ := by
      have h1 : (ρ.num : ℚ) / (ρ.den : ℚ) = ρ := Rat.num_div_den ρ
      rw [← h1]
      dsimp only [q]
      congr 1
      exact_mod_cast hp_cast
    have hqp : q < p := by
      have h1 : (1 : ℚ) < (p : ℚ) / (q : ℚ) := hρ_eq ▸ hρ_gt1
      have hq_posQ : (0 : ℚ) < (q : ℚ) := by positivity
      rw [one_lt_div hq_posQ] at h1
      exact_mod_cast h1
    have hcop : Nat.Coprime p q := by
      have hred := ρ.reduced
      have habs : ρ.num.natAbs = p := by omega
      rwa [habs] at hred
    let w : Fin 2 → ℕ := ![q, p]
    have hwt_le : ∀ m ∈ g'.support, Finsupp.weight w m ≤ d * q := by
      intro m hm
      rw [weight_fin2]
      by_cases hm1 : m 1 = 0
      · have hle : m 0 ≤ d := by
          rw [← hg'_deg, totalDegree]
          have hsum : m.sum (fun _ k ↦ k) = m 0 := by
            rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Fin.sum_univ_two, hm1, add_zero]
          rw [← hsum]; exact Finset.le_sup (f := fun s : Fin 2 →₀ ℕ ↦ s.sum fun _ e ↦ e) hm
        rw [hm1, zero_mul, add_zero]
        exact Nat.mul_le_mul_right q hle
      · have hm1_pos : 1 ≤ m 1 := Nat.pos_of_ne_zero hm1
        have hlt := hm_lt_d m hm hm1_pos
        have hleQ : (p : ℚ) / (q : ℚ) ≤ ((d - m 0 : ℕ) : ℚ) / (m 1 : ℚ) := by
          rw [hρ_eq]
          exact Finset.inf'_le ratio (Finset.mem_filter.mpr ⟨hm, hm1_pos⟩)
        have hqQ : (0 : ℚ) < (q : ℚ) := by positivity
        have hm1Q : (0 : ℚ) < (m 1 : ℚ) := by positivity
        have hcross : (p : ℚ) * (m 1 : ℚ) ≤ ((d - m 0 : ℕ) : ℚ) * (q : ℚ) :=
          (div_le_div_iff₀ hqQ hm1Q).mp hleQ
        have hnat : p * m 1 ≤ (d - m 0) * q := by exact_mod_cast hcross
        have hsub : m 0 ≤ d := by omega
        zify [hsub] at hnat ⊢
        linarith
    have hmstar_wt : Finsupp.weight w mstar = d * q := by
      rw [weight_fin2]
      have hlt := hm_lt_d mstar hmstar_supp hmstar_1
      have heqQ : (p : ℚ) / (q : ℚ) = ((d - mstar 0 : ℕ) : ℚ) / (mstar 1 : ℚ) := by
        rw [hρ_eq]; dsimp only [ρ]; rw [hmstar_eq]
      have hqQ : (0 : ℚ) ≠ (q : ℚ) := by positivity
      have hm1Q : (0 : ℚ) ≠ (mstar 1 : ℚ) := by positivity
      have hcross : (p : ℚ) * (mstar 1 : ℚ) = ((d - mstar 0 : ℕ) : ℚ) * (q : ℚ) :=
        (div_eq_div_iff hqQ.symm hm1Q.symm).mp heqQ
      have hnat : p * mstar 1 = (d - mstar 0) * q := by exact_mod_cast hcross
      have hsub : mstar 0 ≤ d := by omega
      zify [hsub] at hnat ⊢
      linarith
    have hg'_wdeg : g'.weightedTotalDegree w = d * q := by
      refine le_antisymm ?_ ?_
      · rw [weightedTotalDegree]; exact Finset.sup_le hwt_le
      · rw [weightedTotalDegree, ← hmstar_wt]; exact Finset.le_sup hmstar_supp
    -- Step 5: (q, p)-homogenize D' -> Δ, base change to Lbar, extract y = X 0 ^ p - C μ * X 1 ^ q
    obtain ⟨M2, Δ, hΔ, hΔ_nt, hΔ_hom, hΔ_lead⟩ :=
      exists_weightedHomogenized_mvPolynomial w hD' hD'_nt
    let gw := mvWeightedLeading w g'
    have hgw_ker : gw ∈ Δ.kerSubalgebra hΔ.1 := hΔ_lead g' hg'_ker
    have hgw_wh : gw.IsWeightedHomogeneous w (d * q) :=
      hg'_wdeg ▸ mvWeightedLeading_isWeightedHomogeneous w g'
    have hgw_c0 : gw.coeff (Finsupp.single 0 d) = α := by
      dsimp only [gw]
      rw [mvWeightedLeading_eq, hg'_wdeg, coeff_weightedHomogeneousComponent]
      have hwt : Finsupp.weight w (Finsupp.single 0 d) = d * q := by rw [weight_fin2]; simp
      simp [hwt, α]
    have hgw_cstar : gw.coeff mstar = g'.coeff mstar := by
      dsimp only [gw]
      simp only [mvWeightedLeading_eq, hg'_wdeg, coeff_weightedHomogeneousComponent, hmstar_wt,
        ↓reduceIte]
    let Δ_bar := Δ.mvPolynomialBaseChange (L := Lbar) hΔ.2.1
    have hΔ_bar : Δ_bar.IsLFI := isLFI_mvPolynomialBaseChange hΔ
    have hΔ_bar_nt : Δ_bar.kerSubalgebra hΔ_bar.1 ≠ ⊤ :=
      kerSubalgebra_ne_top_mvPolynomialBaseChange hΔ hΔ_nt
    have hΔ_bar_hom : IsHomogeneousOfSlope (mvWeightedComp w) Δ_bar M2 :=
      isHomogeneousOfSlope_mvPolynomialBaseChange w hΔ hΔ_hom
    have hgw_bar_ker : ι gw ∈ Δ_bar.kerSubalgebra hΔ_bar.1 := fun n hn ↦ by
      rw [mvPolynomialBaseChange_map, hgw_ker n hn, map_zero]
    have hgw_bar_wh : (ι gw).IsWeightedHomogeneous w (d * q) := fun m hm ↦
      hgw_wh (by rw [coeff_map] at hm; exact fun h0 ↦ hm (by rw [h0, map_zero]))
    have hgw_bar_ne : ι gw ≠ 0 := fun h0 ↦ by
      have hc := congr_arg (fun r : MvPolynomial (Fin 2) Lbar ↦ r.coeff (Finsupp.single 0 d)) h0
      simp only [ι, coeff_map, hgw_c0, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply] at hc
      exact hα_ne ((algebraMap L Lbar).injective (hc.trans (map_zero _).symm))
    -- Rule out X 0 ∣ ι gw and X 1 ∣ ι gw
    have hnot_X0 : ¬ (X 0 ∣ ι gw) := by
      rintro ⟨r, hr⟩
      have hr0 : r ≠ 0 := right_ne_zero_of_mul (hr ▸ hgw_bar_ne)
      have hX0K : (X 0 : MvPolynomial (Fin 2) Lbar) ∈ Δ_bar.kerSubalgebra hΔ_bar.1 :=
        ((hΔ_bar.mul_mem_kerSubalgebra_iff (X_ne_zero 0) hr0).mp (hr ▸ hgw_bar_ker)).1
      have hkeq := kerSubalgebra_eq_adjoin_X_zero hΔ_bar hΔ_bar_nt hX0K
      have hm_supp : mstar ∈ (ι gw).support := by
        rw [mem_support_iff, coeff_map, hgw_cstar]
        intro h0
        exact mem_support_iff.mp hmstar_supp
          ((algebraMap L Lbar).injective (h0.trans (map_zero _).symm))
      have := (mem_adjoin_X_zero_iff (ι gw)).mp (hkeq ▸ hgw_bar_ker) mstar hm_supp
      omega
    have hnot_X1 : ¬ (X 1 ∣ ι gw) := by
      rintro ⟨r, hr⟩
      have hc := congr_arg (fun t : MvPolynomial (Fin 2) Lbar ↦ t.coeff (Finsupp.single 0 d)) hr
      rw [coeff_map, hgw_c0, X, coeff_monomial_mul'] at hc
      have hnotle : ¬ (Finsupp.single (1 : Fin 2) 1 ≤ Finsupp.single 0 d) := by
        intro hle
        have h1 := hle 1
        simp at h1
      simp only [hnotle, ↓reduceIte] at hc
      exact hα_ne ((algebraMap L Lbar).injective (hc.trans (map_zero _).symm))
    -- Extract y = X 0 ^ p - C μ * X 1 ^ q ∈ ker(Δ_bar)
    have hex_μ : ∃ μ : Lbar, μ ≠ 0 ∧ (X 0 ^ p - C μ * X 1 ^ q) ∣ ι gw := by
      rcases exists_weighted_factor_of_isWeightedHomogeneous hq_pos hp_pos hcop
          hgw_bar_wh (Nat.mul_pos (by omega) hq_pos) with h0 | h1 | h2
      · exact absurd h0 hnot_X0
      · exact absurd h1 hnot_X1
      · exact h2
    obtain ⟨μ, hμ0, r_fac, hr_fac⟩ := hex_μ
    have hr_fac0 : r_fac ≠ 0 := right_ne_zero_of_mul (hr_fac ▸ hgw_bar_ne)
    have hy_ne0 : (X 0 ^ p - C μ * X 1 ^ q : MvPolynomial (Fin 2) Lbar) ≠ 0 :=
      left_ne_zero_of_mul (hr_fac ▸ hgw_bar_ne)
    have hy_ker : (X 0 ^ p - C μ * X 1 ^ q : MvPolynomial (Fin 2) Lbar) ∈
        Δ_bar.kerSubalgebra hΔ_bar.1 :=
      ((hΔ_bar.mul_mem_kerSubalgebra_iff hy_ne0 hr_fac0).mp (hr_fac ▸ hgw_bar_ker)).1
    -- Step 6: Slice obstruction forces q = 1!
    have hq_eq1 : q = 1 :=
      coprime_weight_q_eq_one_of_mem_ker hq_pos hqp hcop hΔ_bar hΔ_bar_nt hΔ_bar_hom hμ0 hy_ker
    have hp2 : 2 ≤ p := by omega
    -- Rewrite ι gw = C c₀ * (X 0 ^ p - C μ * X 1) ^ s
    have hgw_bar_comp : mvWeightedComp w ((d * q : ℕ) : ℤ) (ι gw) = ι gw := by
      rw [mvWeightedComp_of_nonneg w (Int.natCast_nonneg _), Int.toNat_natCast]
      exact hgw_bar_wh.weightedHomogeneousComponent_same
    obtain ⟨c₀, s, hgw_bar_pow⟩ :=
      weighted_ker_eq_pow_of_mem_ker hq_pos hp_pos hcop hΔ_bar hΔ_bar_nt hμ0 hy_ker
        ((d * q : ℕ) : ℤ) (ι gw) hgw_bar_ne hgw_bar_comp hgw_bar_ker
    -- Step 7: Descent of μ to L via 2-vector scalar descent
    have hX0p_not : (X 0 ^ p : MvPolynomial (Fin 2) L) ∉ Δ.kerSubalgebra hΔ.1 := by
      intro hmem
      have hbar : (X 0 ^ p : MvPolynomial (Fin 2) Lbar) ∈ Δ_bar.kerSubalgebra hΔ_bar.1 := by
        intro n hn
        have h1 := hmem n hn
        have h2 : ι (X 0 ^ p) = (X 0 ^ p : MvPolynomial (Fin 2) Lbar) := by simp [ι]
        rw [← h2, mvPolynomialBaseChange_map, h1, map_zero]
      have hpow : (X 0 : MvPolynomial (Fin 2) Lbar) * X 0 ^ (p - 1) = X 0 ^ p := by
        rw [← pow_succ']; congr 1; omega
      rw [← hpow] at hbar
      have hX0K := ((hΔ_bar.mul_mem_kerSubalgebra_iff (X_ne_zero 0)
        (pow_ne_zero _ (X_ne_zero 0))).mp hbar).1
      have hkeq := kerSubalgebra_eq_adjoin_X_zero hΔ_bar hΔ_bar_nt hX0K
      have hm_supp : mstar ∈ (ι gw).support := by
        rw [mem_support_iff, coeff_map, hgw_cstar]
        intro h0
        exact mem_support_iff.mp hmstar_supp
          ((algebraMap L Lbar).injective (h0.trans (map_zero _).symm))
      have := (mem_adjoin_X_zero_iff (ι gw)).mp (hkeq ▸ hgw_bar_ker) mstar hm_supp
      omega
    have hy_lin : ι (X 0 ^ p) + C (-μ) * ι (X 1) ∈ Δ_bar.kerSubalgebra hΔ_bar.1 := by
      have heq : ι (X 0 ^ p) + C (-μ) * ι (X 1) = X 0 ^ p - C μ * X 1 ^ q := by
        simp only [ι, map_pow, map_X, hq_eq1, pow_one, map_neg]; ring
      rwa [heq]
    obtain ⟨μ₀, hμ₀_map, _⟩ :=
      exists_eq_algebraMap_of_mem_kerSubalgebra_baseChange hΔ hX0p_not hy_lin
    let lam : L := -μ₀
    have hlam_map : algebraMap L Lbar lam = μ := by
      dsimp only [lam]; rw [map_neg, hμ₀_map, neg_neg]
    have hlam0 : lam ≠ 0 := fun h0 ↦ hμ0 (by rw [← hlam_map, h0, map_zero])
    -- Check d = s * p and c₀ = algebraMap L Lbar α, pulling back gw
    have hsd : s * p = d := by
      have h1 : (ι gw).weightedTotalDegree w = d := by
        have h2 := weightedTotalDegree_eq_of_isWeightedHomogeneous hgw_bar_wh hgw_bar_ne
        rw [hq_eq1, mul_one] at h2; exact h2
      have h2 : (C c₀ * (X 0 ^ p - C μ * X 1 ^ q) ^ s :
          MvPolynomial (Fin 2) Lbar).IsWeightedHomogeneous w (s * p) := by
        have hy_wh : (X 0 ^ p - C μ * X 1 ^ q : MvPolynomial (Fin 2) Lbar).IsWeightedHomogeneous
            w p := by
          have ha : (X 0 ^ p : MvPolynomial (Fin 2) Lbar).IsWeightedHomogeneous w p := by
            simpa [w, hq_eq1] using (isWeightedHomogeneous_X (R := Lbar) w 0).pow p
          have hb : (C μ * X 1 ^ q : MvPolynomial (Fin 2) Lbar).IsWeightedHomogeneous w p := by
            simpa [w, hq_eq1] using
              (isWeightedHomogeneous_C w μ).mul ((isWeightedHomogeneous_X (R := Lbar) w 1).pow q)
          exact ha.sub hb
        have hpow := hy_wh.pow s
        simpa using (isWeightedHomogeneous_C w c₀).mul hpow
      have h3 := weightedTotalDegree_eq_of_isWeightedHomogeneous h2 (hgw_bar_pow ▸ hgw_bar_ne)
      rw [← hgw_bar_pow, h1] at h3
      exact h3.symm
    have hc₀_eq : c₀ = algebraMap L Lbar α := by
      have hlead_pow : ((X 0 ^ p - C μ * X 1 ^ q : MvPolynomial (Fin 2) Lbar) ^ s).coeff
          (Finsupp.single 0 (s * p)) = 1 := by
        have hsub : (X 0 ^ p - C μ * X 1 ^ q : MvPolynomial (Fin 2) Lbar) ^ s =
            ∑ j ∈ Finset.range (s + 1),
              (s.choose j : Lbar) • ((X 0 ^ p) ^ j * (-C μ * X 1 ^ q) ^ (s - j)) := by
          rw [sub_eq_add_neg, add_pow]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [Algebra.smul_def, ← C_eq_algebraMap, map_natCast, mul_comm, neg_mul]
        rw [hsub, coeff_sum]
        rw [Finset.sum_eq_single s]
        · simp only [Nat.choose_self, Nat.cast_one, one_smul, Nat.sub_self, pow_zero, mul_one]
          rw [← pow_mul, mul_comm p s, X_pow_eq_monomial, coeff_monomial]
          simp
        · intro j hj hjs
          have hjlt : j < s := by have := Finset.mem_range.mp hj; omega
          have hterm : (X 0 ^ p : MvPolynomial (Fin 2) Lbar) ^ j *
              (-C μ * X 1 ^ q) ^ (s - j) =
              C ((-μ) ^ (s - j)) * X 0 ^ (j * p) * X 1 ^ ((s - j) * q) := by
            rw [← map_neg, mul_pow, ← map_pow, ← pow_mul, ← pow_mul, mul_comm p j, mul_comm q]
            ring
          rw [coeff_smul, hterm, ← monomial_fin2_eq, coeff_monomial]
          have hne : Finsupp.single (0 : Fin 2) (j * p) + Finsupp.single 1 ((s - j) * q) ≠
              Finsupp.single 0 (s * p) := by
            intro heq
            have h1 := DFunLike.congr_fun heq 1
            simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.single_eq_same,
              Finsupp.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0), zero_add] at h1
            have : 0 < (s - j) * q := Nat.mul_pos (by omega) hq_pos
            omega
          simp [hne]
        · intro hnot; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self s)) hnot
      have hc := congr_arg (fun r : MvPolynomial (Fin 2) Lbar ↦ r.coeff (Finsupp.single 0 d))
        hgw_bar_pow
      rw [coeff_map, hgw_c0, coeff_C_mul, ← hsd, hlead_pow, mul_one] at hc
      exact hc.symm
    have hgw_eq : gw = C α * (X 0 ^ p - C lam * X 1) ^ s := by
      apply MvPolynomial.map_injective (algebraMap L Lbar) (algebraMap L Lbar).injective
      change ι gw = ι (C α * (X 0 ^ p - C lam * X 1) ^ s)
      rw [hgw_bar_pow, hc₀_eq]
      simp [ι, hlam_map, hq_eq1]
    -- Step 8: Elementary automorphism τ : X 0 ↦ X 0, X 1 ↦ C lam⁻¹ * X 0 ^ p + X 1 drops deg!
    let τ_to : MvPolynomial (Fin 2) L →ₐ[L] MvPolynomial (Fin 2) L :=
      aeval ![X 0, C lam⁻¹ * X 0 ^ p + X 1]
    let τ_inv : MvPolynomial (Fin 2) L →ₐ[L] MvPolynomial (Fin 2) L :=
      aeval ![X 0, -C lam⁻¹ * X 0 ^ p + X 1]
    have hτ_li : τ_to.comp τ_inv = AlgHom.id L _ := by
      refine algHom_ext fun i ↦ ?_
      fin_cases i
      · simp [τ_to, τ_inv]
      · simp [τ_to, τ_inv]
    have hτ_ri : τ_inv.comp τ_to = AlgHom.id L _ := by
      refine algHom_ext fun i ↦ ?_
      fin_cases i
      · simp [τ_to, τ_inv]
      · simp [τ_to, τ_inv]
    let τ : MvPolynomial (Fin 2) L ≃ₐ[L] MvPolynomial (Fin 2) L :=
      AlgEquiv.ofAlgHom τ_to τ_inv hτ_li hτ_ri
    have hτ_X0 : τ (X 0) = X 0 := by simp [τ, τ_to]
    have hτ_X1 : τ (X 1) = C lam⁻¹ * X 0 ^ p + X 1 := by simp [τ, τ_to]
    have hτ_gw : τ gw = C α * (-C lam * X 1) ^ s := by
      rw [hgw_eq, map_mul, map_pow, map_sub, map_mul, map_pow, C_eq_algebraMap,
        AlgEquiv.commutes, AlgEquiv.commutes, ← C_eq_algebraMap, hτ_X0, hτ_X1]
      congr 2
      rw [mul_add, ← mul_assoc, ← map_mul, mul_inv_cancel₀ hlam0, map_one, one_mul]
      ring
    have hτ_gw_deg : (τ gw).totalDegree < d := by
      rw [hτ_gw]
      have h1 : (C α * (-C lam * X 1) ^ s : MvPolynomial (Fin 2) L).totalDegree ≤
          (C α : MvPolynomial (Fin 2) L).totalDegree +
            ((-C lam * X 1 : MvPolynomial (Fin 2) L) ^ s).totalDegree :=
        totalDegree_mul (C α : MvPolynomial (Fin 2) L) ((-C lam * X 1 : MvPolynomial (Fin 2) L) ^ s)
      have h2 : ((-C lam * X 1) ^ s : MvPolynomial (Fin 2) L).totalDegree ≤
          s * (-C lam * X 1 : MvPolynomial (Fin 2) L).totalDegree := totalDegree_pow _ _
      have h3 : (-C lam * X 1 : MvPolynomial (Fin 2) L).totalDegree ≤ 1 := by
        rw [← map_neg]
        exact le_trans (totalDegree_mul _ _) (by rw [totalDegree_C, totalDegree_X])
      have hC0 : (C α : MvPolynomial (Fin 2) L).totalDegree = 0 := totalDegree_C α
      have hs_pos : 1 ≤ s := by
        by_contra h0
        have : s = 0 := by omega
        rw [this, zero_mul] at hsd; omega
      have hle_s : (C α * (-C lam * X 1) ^ s : MvPolynomial (Fin 2) L).totalDegree ≤ s := by
        have : s * (-C lam * X 1 : MvPolynomial (Fin 2) L).totalDegree ≤ s * 1 :=
          Nat.mul_le_mul_left s h3
        omega
      have hs_lt : s < d := by nlinarith
      omega
    have hτ_rem_deg : (τ (g' - gw)).totalDegree < d := by
      have hrem_wdeg : (g' - gw).weightedTotalDegree w < d := by
        rw [weightedTotalDegree]
        have hlt_all : ∀ m ∈ (g' - gw).support, Finsupp.weight w m < d := by
          intro m hm
          have hmg' : m ∈ g'.support := by
            by_contra hnot
            have h0 : (g' - gw).coeff m = 0 := by
              rw [AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply, notMem_support_iff.mp hnot]
              dsimp only [gw]
              rw [mvWeightedLeading_eq, coeff_weightedHomogeneousComponent]
              split_ifs <;> simp [notMem_support_iff.mp hnot]
            exact mem_support_iff.mp hm h0
          have hle := hwt_le m hmg'
          rw [hq_eq1, mul_one] at hle
          by_contra hge
          have heq : Finsupp.weight w m = d := by omega
          have h0 : (g' - gw).coeff m = 0 := by
            rw [AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply]
            dsimp only [gw]
            simp only [mvWeightedLeading_eq, hg'_wdeg, hq_eq1, mul_one,
              coeff_weightedHomogeneousComponent, heq, ↓reduceIte, sub_self]
          exact mem_support_iff.mp hm h0
        rcases Finset.eq_empty_or_nonempty (g' - gw).support with hemp | hne
        · rw [hemp]; simp; omega
        · rw [Finset.sup_lt_iff (by omega : 0 < d)]
          exact hlt_all
      have hφ : ∀ i : Fin 2, (τ (X i)).totalDegree ≤ w i := fun i ↦ by
        fin_cases i
        · change (τ (X 0)).totalDegree ≤ w 0; rw [hτ_X0, totalDegree_X]; simp [w, hq_eq1]
        · change (τ (X 1)).totalDegree ≤ w 1; rw [hτ_X1]
          have h1 := totalDegree_add (C lam⁻¹ * X 0 ^ p : MvPolynomial (Fin 2) L) (X 1)
          have h2 : (C lam⁻¹ * X 0 ^ p : MvPolynomial (Fin 2) L).totalDegree ≤ p := by
            refine le_trans (totalDegree_mul _ _) ?_
            rw [totalDegree_C, zero_add]
            exact le_trans (totalDegree_pow _ _) (by rw [totalDegree_X]; simp)
          have h3 : (X 1 : MvPolynomial (Fin 2) L).totalDegree = 1 := totalDegree_X 1
          simp only [w, Matrix.cons_val_one, Matrix.cons_val_zero]
          exact le_trans h1 (max_le h2 (by omega))
      exact lt_of_le_of_lt (totalDegree_aeval_le_weighted w τ.toAlgHom hφ (g' - gw)) hrem_wdeg
    have hτg'_deg_lt : (τ g').totalDegree < d := by
      have hdecomp : τ g' = τ gw + τ (g' - gw) := by rw [← map_add, add_sub_cancel]
      rw [hdecomp]
      exact lt_of_le_of_lt (totalDegree_add _ _) (max_lt hτ_gw_deg hτ_rem_deg)
    have hτg'_deg_pos : 1 ≤ (τ g').totalDegree := by
      by_contra h0
      have hd0 : (τ g').totalDegree = 0 := by omega
      have hC : τ g' = C ((τ g').coeff 0) := totalDegree_eq_zero_iff_eq_C.mp hd0
      have hg'C : g' = C ((τ g').coeff 0) := by
        apply τ.injective
        conv_lhs => rw [hC]
        rw [C_eq_algebraMap, AlgEquiv.commutes]
      have : g'.totalDegree = 0 := by rw [hg'C, totalDegree_C]
      omega
    -- Apply strong IH to D''.conjAlgEquiv τ and τ g'
    let D'' := D'.conjAlgEquiv τ
    have hD'' : D''.IsLFI := hD'.conjAlgEquiv τ
    have hD''_nt : D''.kerSubalgebra hD''.1 ≠ ⊤ := kerSubalgebra_ne_top_conjAlgEquiv hD' hD'_nt τ
    have hτg'_ker : τ g' ∈ D''.kerSubalgebra hD''.1 := fun n hn ↦ by
      simp only [D'', conjAlgEquiv_apply, AlgEquiv.symm_apply_apply, hg'_ker n hn, map_zero]
    obtain ⟨u'', hu''_coord, hu''_ker⟩ :=
      ih (τ g').totalDegree hτg'_deg_lt hτg'_deg_pos D'' hD'' hD''_nt (τ g') hτg'_ker rfl
    refine ⟨e.symm (τ.symm u''), (hu''_coord.algEquiv τ.symm).algEquiv e.symm, fun n hn ↦ ?_⟩
    have h0 := hu''_ker n hn
    simp only [D'', D', conjAlgEquiv_apply] at h0
    exact e.injective (τ.injective (h0.trans (by simp)))

/-- **Miyanishi's 2D LFI Kernel Theorem (arbitrary field, all characteristics)**:
the kernel of every nontrivial LFI higher `L`-derivation on `MvPolynomial (Fin 2) L` equals
`Algebra.adjoin L {u}` for some coordinate `u`. -/
theorem exists_isCoordinate_kerSubalgebra_eq_adjoin
    {D : HigherDerivation L (MvPolynomial (Fin 2) L)} (hD : D.IsLFI)
    (hD_nt : D.kerSubalgebra hD.1 ≠ ⊤) :
    ∃ u : MvPolynomial (Fin 2) L, u.IsCoordinate ∧
      D.kerSubalgebra hD.1 = Algebra.adjoin L ({u} : Set (MvPolynomial (Fin 2) L)) := by
  obtain ⟨u, hu_coord, hu_ker⟩ := exists_isCoordinate_mem_kerSubalgebra hD hD_nt
  rw [isCoordinate_iff_exists_apply_X 0] at hu_coord
  obtain ⟨e, he⟩ := hu_coord
  let D' := D.conjAlgEquiv e.symm
  have hD' : D'.IsLFI := hD.conjAlgEquiv e.symm
  have hD'_nt : D'.kerSubalgebra hD'.1 ≠ ⊤ := kerSubalgebra_ne_top_conjAlgEquiv hD hD_nt e.symm
  have hX0 : (X 0 : MvPolynomial (Fin 2) L) ∈ D'.kerSubalgebra hD'.1 := fun n hn ↦ by
    simp only [D', conjAlgEquiv_apply, AlgEquiv.symm_symm, he, hu_ker n hn, map_zero]
  have hker' := kerSubalgebra_eq_adjoin_X_zero hD' hD'_nt hX0
  refine ⟨u, (isCoordinate_iff_exists_apply_X 0 u).mpr ⟨e, he⟩, ?_⟩
  ext p
  constructor
  · intro hp
    have hp' : e.symm p ∈ D'.kerSubalgebra hD'.1 := fun n hn ↦ by
      simp only [D', conjAlgEquiv_apply, AlgEquiv.symm_symm, AlgEquiv.apply_symm_apply,
        hp n hn, map_zero]
    rw [hker'] at hp'
    have hmap : e (e.symm p) ∈ Subalgebra.map e.toAlgHom
        (Algebra.adjoin L ({X 0} : Set (MvPolynomial (Fin 2) L))) := ⟨e.symm p, hp', rfl⟩
    rw [AlgEquiv.apply_symm_apply, AlgHom.map_adjoin, Set.image_singleton] at hmap
    simpa [he] using hmap
  · exact fun hp ↦ Algebra.adjoin_le (Set.singleton_subset_iff.mpr hu_ker) hp

/-- Any bivariate polynomial lying in the kernel of a nontrivial LFI higher derivation over a field
lies in `L[u]` for some coordinate `u` of `L[X_0, X_1]`. -/
theorem exists_isCoordinate_adjoin_of_mem_kerSubalgebra
    {D : HigherDerivation L (MvPolynomial (Fin 2) L)} (hD : D.IsLFI)
    (hD_nt : D.kerSubalgebra hD.1 ≠ ⊤)
    {f : MvPolynomial (Fin 2) L} (hf : f ∈ D.kerSubalgebra hD.1) :
    ∃ u : MvPolynomial (Fin 2) L, u.IsCoordinate ∧
      f ∈ Algebra.adjoin L ({u} : Set (MvPolynomial (Fin 2) L)) := by
  obtain ⟨u, hu_coord, hker⟩ := exists_isCoordinate_kerSubalgebra_eq_adjoin hD hD_nt
  exact ⟨u, hu_coord, hker ▸ hf⟩

/-- Any bivariate polynomial lying in the kernel of a nontrivial LFI higher derivation over a field
that remains irreducible over an algebraically closed extension is linearizable over the base
field (in fact a coordinate). -/
theorem isLinearizable_of_mem_kerSubalgebra_of_irreducible_map
    {D : HigherDerivation L (MvPolynomial (Fin 2) L)} (hD : D.IsLFI)
    (hD_nt : D.kerSubalgebra hD.1 ≠ ⊤)
    {M : Type*} [Field M] [IsAlgClosed M] [Algebra L M]
    {f : MvPolynomial (Fin 2) L} (hf : f ∈ D.kerSubalgebra hD.1)
    (hirr : Irreducible (MvPolynomial.map (algebraMap L M) f)) :
    IsLinearizable f := by
  obtain ⟨u, hu_coord, hf_mem⟩ := exists_isCoordinate_adjoin_of_mem_kerSubalgebra hD hD_nt hf
  exact IsCoordinate.isLinearizable
    (isCoordinate_of_mem_adjoin_isCoordinate_of_irreducible_map hu_coord hf_mem hirr)

/-- Any bivariate polynomial lying in the kernel of a nontrivial LFI higher derivation over a field
is either linearizable or lies in `L[u]` for some coordinate `u` of `L[X_0, X_1]`. -/
theorem isLinearizable_or_exists_isCoordinate_adjoin_of_mem_kerSubalgebra
    {D : HigherDerivation L (MvPolynomial (Fin 2) L)} (hD : D.IsLFI)
    (hD_nt : D.kerSubalgebra hD.1 ≠ ⊤)
    {f : MvPolynomial (Fin 2) L} (hf : f ∈ D.kerSubalgebra hD.1) :
    IsLinearizable f ∨ ∃ u : MvPolynomial (Fin 2) L, u.IsCoordinate ∧
      f ∈ Algebra.adjoin L ({u} : Set (MvPolynomial (Fin 2) L)) :=
  Or.inr (exists_isCoordinate_adjoin_of_mem_kerSubalgebra hD hD_nt hf)

end PlanarKernelProof

/-! ### 4. Infinite-field specialization descent for `IsLinearizable` and coordinate subalgebras -/

section SpecializationDescent

private lemma exists_aeval_ne_zero_fin {K : Type*} [Field K] [Infinite K] :
    ∀ {n : ℕ} {H : MvPolynomial (Fin n) K}, H ≠ 0 → ∃ c : Fin n → K, aeval c H ≠ 0 := by
  classical
  intro n
  induction n with
  | zero =>
    intro H hH
    refine ⟨Fin.elim0, ?_⟩
    have hC : H = C (H.coeff 0) := by
      ext m
      have hm : m = 0 := by ext i; exact Fin.elim0 i
      subst hm; simp
    rw [hC, aeval_C]
    simp only [Algebra.algebraMap_self, RingHom.id_apply]
    intro h0
    exact hH (by rw [hC, h0, map_zero])
  | succ n ih =>
    intro H hH
    let P : Polynomial (MvPolynomial (Fin n) K) := finSuccEquiv K n H
    have hP0 : P ≠ 0 := fun h0 ↦ hH ((finSuccEquiv K n).injective (h0.trans (map_zero _).symm))
    have hlead0 : P.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hP0
    obtain ⟨c', hc'⟩ := ih hlead0
    let Q : Polynomial K := P.map (aeval c').toRingHom
    have hQ0 : Q ≠ 0 := by
      intro h0
      have hc := congr_arg (fun q : Polynomial K ↦ q.coeff P.natDegree) h0
      rw [Polynomial.coeff_zero, Polynomial.coeff_map] at hc
      exact hc' hc
    obtain ⟨c₀, hc₀⟩ := Infinite.exists_notMem_finset Q.roots.toFinset
    have hQc₀ : Q.eval c₀ ≠ 0 := by
      intro hroot
      apply hc₀
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hQ0]
      exact hroot
    refine ⟨Fin.cons c₀ c', ?_⟩
    have heval : aeval (Fin.cons c₀ c') H = Q.eval c₀ := by
      have h1 := eval_eq_eval_mv_eval' (s := c') (y := c₀) (f := H)
      simpa [Q, P, aeval_def] using h1
    rw [heval]
    exact hQc₀

/-- Over an infinite field `K`, every nonzero multivariate polynomial in finitely many variables
has a nonvanishing evaluation point in `K`. -/
theorem exists_aeval_ne_zero_of_infinite {K σ : Type*} [Field K] [Infinite K] [Finite σ]
    {H : MvPolynomial σ K} (hH : H ≠ 0) : ∃ c : σ → K, aeval c H ≠ 0 := by
  classical
  let _ : Fintype σ := Fintype.ofFinite σ
  let e : σ ≃ Fin (Fintype.card σ) := Fintype.equivFin σ
  let H' : MvPolynomial (Fin (Fintype.card σ)) K := rename e H
  have hH' : H' ≠ 0 := fun h0 ↦ hH ((renameEquiv K e).injective (h0.trans (map_zero _).symm))
  obtain ⟨c', hc'⟩ := exists_aeval_ne_zero_fin hH'
  refine ⟨c' ∘ e, ?_⟩
  have heq : aeval (c' ∘ e) H = aeval c' H' := by
    dsimp only [H']
    rw [aeval_rename]
  rwa [heq]

private lemma map_polynomial_aeval_X_zero {R S : Type*} [CommRing R] [CommRing S] (g : R →+* S)
    (P : Polynomial R) :
    MvPolynomial.map g (Polynomial.aeval (X 0 : MvPolynomial (Fin 2) R) P) =
      Polynomial.aeval (X 0 : MvPolynomial (Fin 2) S) (Polynomial.map g P) := by
  induction P using Polynomial.induction_on' with
  | add P₁ P₂ ih₁ ih₂ => simp [map_add, Polynomial.map_add, ih₁, ih₂]
  | monomial n r => simp [Polynomial.aeval_monomial, map_mul, map_pow]

private lemma exists_algEquiv_aeval_add_mul_of_fractionRing_mvPolynomial
    {K σ : Type*} [Field K] [Infinite K] [Finite σ] {f : MvPolynomial (Fin 2) K}
    (φ : MvPolynomial (Fin 2) (FractionRing (MvPolynomial σ K)) ≃ₐ[FractionRing (MvPolynomial σ K)]
      MvPolynomial (Fin 2) (FractionRing (MvPolynomial σ K)))
    (a₀ a₁ : Polynomial (FractionRing (MvPolynomial σ K)))
    (hφ : φ (MvPolynomial.map (algebraMap K (FractionRing (MvPolynomial σ K))) f) =
      Polynomial.aeval (X 0) a₀ + Polynomial.aeval (X 0) a₁ * X 1) :
    ∃ (φK : MvPolynomial (Fin 2) K ≃ₐ[K] MvPolynomial (Fin 2) K) (b₀ b₁ : Polynomial K),
      (a₁ ≠ 0 → b₁ ≠ 0) ∧ (a₁ = 0 → b₁ = 0) ∧
      φK f = Polynomial.aeval (X 0) b₀ + Polynomial.aeval (X 0) b₁ * X 1 := by
  classical
  let R := MvPolynomial σ K
  let L := FractionRing R
  -- Collect all coefficients in L of φ(X 0), φ(X 1), φ.symm(X 0), φ.symm(X 1), a₀, a₁
  let S : Finset L :=
    (φ (X 0)).support.image (fun m ↦ (φ (X 0)).coeff m) ∪
    (φ (X 1)).support.image (fun m ↦ (φ (X 1)).coeff m) ∪
    (φ.symm (X 0)).support.image (fun m ↦ (φ.symm (X 0)).coeff m) ∪
    (φ.symm (X 1)).support.image (fun m ↦ (φ.symm (X 1)).coeff m) ∪
    a₀.support.image (fun n ↦ a₀.coeff n) ∪
    a₁.support.image (fun n ↦ a₁.coeff n)
  have hex_frac : ∀ x : L, ∃ (num : R) (den : nonZeroDivisors R),
      algebraMap R L den.1 * x = algebraMap R L num := fun x ↦ by
    obtain ⟨⟨num, den⟩, hx⟩ := IsLocalization.surj (nonZeroDivisors R) x
    exact ⟨num, den, by rw [mul_comm]; exact hx⟩
  let numOf : L → R := fun x ↦ Classical.choose (hex_frac x)
  let denOf : L → nonZeroDivisors R := fun x ↦ Classical.choose (Classical.choose_spec (hex_frac x))
  have hfrac_spec : ∀ x : L, algebraMap R L (denOf x).1 * x = algebraMap R L (numOf x) :=
    fun x ↦ Classical.choose_spec (Classical.choose_spec (hex_frac x))
  let num₀ : R :=
    if h : a₁ ≠ 0 then numOf (a₁.coeff (Classical.choose (Polynomial.support_nonempty.mpr h)))
    else 1
  have hnum₀_ne : num₀ ≠ 0 := by
    dsimp only [num₀]; split_ifs with ha₁
    · intro h0
      have hn₀ := Classical.choose_spec (Polynomial.support_nonempty.mpr ha₁)
      have hmul := hfrac_spec (a₁.coeff (Classical.choose (Polynomial.support_nonempty.mpr ha₁)))
      rw [h0, map_zero, mul_eq_zero] at hmul
      rcases hmul with hden0 | hcoeff0
      · exact nonZeroDivisors.ne_zero (denOf _).2
          (IsFractionRing.injective R L (hden0.trans (map_zero _).symm))
      · exact Polynomial.mem_support_iff.mp hn₀ hcoeff0
    · exact one_ne_zero
  let H : R := num₀ * ∏ x ∈ S, (denOf x).1
  have hH0 : H ≠ 0 := mul_ne_zero hnum₀_ne
    (Finset.prod_ne_zero_iff.mpr fun x _ ↦ nonZeroDivisors.ne_zero (denOf x).2)
  obtain ⟨c, hcH⟩ := exists_aeval_ne_zero_of_infinite hH0
  have hc_num₀ : aeval c num₀ ≠ 0 := fun h0 ↦ hcH (by dsimp only [H]; rw [map_mul, h0, zero_mul])
  -- Multiplicative submonoid U = { r ∈ R | aeval c r ≠ 0 }
  let U : Submonoid R :=
    { carrier := { r | aeval c r ≠ 0 }
      one_mem' := by simp
      mul_mem' := fun {r₁ r₂} h₁ h₂ ↦
        show aeval c (r₁ * r₂) ≠ 0 by rw [map_mul]; exact mul_ne_zero h₁ h₂ }
  have hU_le : U ≤ nonZeroDivisors R := fun r hr ↦
    mem_nonZeroDivisors_iff_ne_zero.mpr (fun h0 ↦ hr (by rw [h0, map_zero]))
  have hden_mem : ∀ x ∈ S, (denOf x).1 ∈ U := fun x hx h0 ↦ by
    apply hcH; dsimp only [H]; rw [map_mul, map_prod, Finset.prod_eq_zero hx h0, mul_zero]
  let R_U := Localization U
  -- Injective ring hom j : R_U →+* L and evaluation ring hom ψ : R_U →+* K
  let j : R_U →+* L :=
    IsLocalization.lift (M := U) (g := algebraMap R L) fun u ↦
      IsLocalization.map_units L ⟨u.1, hU_le u.2⟩
  have hj_alg : ∀ r : R, j (algebraMap R R_U r) = algebraMap R L r :=
    fun r ↦ IsLocalization.lift_eq _ r
  have hj_inj : Function.Injective j := by
    intro x y hxy
    induction x using Localization.induction_on with
    | H p =>
      induction y using Localization.induction_on with
      | H q =>
        rcases p with ⟨r₁, u₁⟩; rcases q with ⟨r₂, u₂⟩
        have hmk : ∀ (r : R) (u : U),
            j (Localization.mk r u) * algebraMap R L u.1 = algebraMap R L r := fun r u ↦ by
          have h1 : Localization.mk r u * algebraMap R R_U u.1 = algebraMap R R_U r := by
            rw [← Localization.mk_one_eq_algebraMap, ← Localization.mk_one_eq_algebraMap,
              Localization.mk_mul, Localization.mk_eq_mk_iff, Localization.r_iff_exists]
            exact ⟨1, by simp only [Submonoid.coe_one, Submonoid.coe_mul]; ring⟩
          have h2 := congr_arg j h1; rw [map_mul, hj_alg, hj_alg] at h2; exact h2
        have h1 : algebraMap R L (r₁ * u₂.1) = algebraMap R L (r₂ * u₁.1) := by
          rw [map_mul, map_mul, ← hmk r₁ u₁, ← hmk r₂ u₂, hxy]; ring
        have h2 : r₁ * u₂.1 = r₂ * u₁.1 := IsFractionRing.injective R L h1
        rw [Localization.mk_eq_mk_iff, Localization.r_iff_exists]
        exact ⟨1, by dsimp; linear_combination h2⟩
  let ψ : R_U →+* K :=
    IsLocalization.lift (M := U) (g := (aeval c).toRingHom) fun u ↦
      IsUnit.mk0 (aeval c u.1) u.2
  have hψK : ψ.comp (algebraMap K R_U) = RingHom.id K := by
    ext k
    simp only [RingHom.comp_apply, RingHom.id_apply, IsScalarTower.algebraMap_apply K R R_U, ψ,
      IsLocalization.lift_eq, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, AlgHom.commutes,
      Algebra.algebraMap_self]
  -- Lift each element of S to R_U
  let liftElem : ∀ x : L, R_U := fun x ↦
    if h : x ∈ S then Localization.mk (numOf x) ⟨(denOf x).1, hden_mem x h⟩ else 0
  have hlift_spec : ∀ x ∈ S, j (liftElem x) = x := by
    intro x hx; simp only [liftElem, hx, ↓reduceDIte]
    have h1 : Localization.mk (numOf x) ⟨(denOf x).1, hden_mem x hx⟩ *
        algebraMap R R_U (denOf x).1 = algebraMap R R_U (numOf x) := by
      rw [← Localization.mk_one_eq_algebraMap, ← Localization.mk_one_eq_algebraMap,
        Localization.mk_mul, Localization.mk_eq_mk_iff, Localization.r_iff_exists]
      exact ⟨1, by simp only [Submonoid.coe_one, Submonoid.coe_mul]; ring⟩
    have h2 := congr_arg j h1; rw [map_mul, hj_alg, hj_alg, ← hfrac_spec x] at h2
    have hdenL : algebraMap R L (denOf x).1 ≠ 0 :=
      fun h0 ↦ nonZeroDivisors.ne_zero (denOf x).2
        (IsFractionRing.injective R L (h0.trans (map_zero _).symm))
    exact mul_right_cancel₀ hdenL (by linear_combination h2)
  -- Lift MvPolynomials and Polynomials whose coefficients lie in S
  let liftMv : MvPolynomial (Fin 2) L → MvPolynomial (Fin 2) R_U := fun p ↦
    ∑ m ∈ p.support, monomial m (liftElem (p.coeff m))
  have hliftMv_map : ∀ p : MvPolynomial (Fin 2) L,
      (∀ m ∈ p.support, p.coeff m ∈ S) → MvPolynomial.map j (liftMv p) = p := by
    intro p hp; dsimp only [liftMv]; rw [map_sum]; conv_rhs => rw [p.as_sum]
    exact Finset.sum_congr rfl fun m hm ↦ by rw [map_monomial, hlift_spec _ (hp m hm)]
  let liftPoly : Polynomial L → Polynomial R_U := fun P ↦
    ∑ n ∈ P.support, Polynomial.monomial n (liftElem (P.coeff n))
  have hliftPoly_map : ∀ P : Polynomial L,
      (∀ n ∈ P.support, P.coeff n ∈ S) → Polynomial.map j (liftPoly P) = P := by
    intro P hP; dsimp only [liftPoly]; rw [Polynomial.map_sum]; conv_rhs => rw [P.as_sum_support]
    exact Finset.sum_congr rfl fun n hn ↦ by rw [Polynomial.map_monomial, hlift_spec _ (hP n hn)]
  let p₀ := liftMv (φ (X 0)); let p₁ := liftMv (φ (X 1))
  let q₀ := liftMv (φ.symm (X 0)); let q₁ := liftMv (φ.symm (X 1))
  let b₀ := liftPoly a₀; let b₁ := liftPoly a₁
  have hp₀ : MvPolynomial.map j p₀ = φ (X 0) := hliftMv_map _ fun m hm ↦ by
    simp only [S, Finset.mem_union, Finset.mem_image]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl ⟨m, hm, rfl⟩))))
  have hp₁ : MvPolynomial.map j p₁ = φ (X 1) := hliftMv_map _ fun m hm ↦ by
    simp only [S, Finset.mem_union, Finset.mem_image]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨m, hm, rfl⟩))))
  have hq₀ : MvPolynomial.map j q₀ = φ.symm (X 0) := hliftMv_map _ fun m hm ↦ by
    simp only [S, Finset.mem_union, Finset.mem_image]
    exact Or.inl (Or.inl (Or.inl (Or.inr ⟨m, hm, rfl⟩)))
  have hq₁ : MvPolynomial.map j q₁ = φ.symm (X 1) := hliftMv_map _ fun m hm ↦ by
    simp only [S, Finset.mem_union, Finset.mem_image]
    exact Or.inl (Or.inl (Or.inr ⟨m, hm, rfl⟩))
  have hb₀ : Polynomial.map j b₀ = a₀ := hliftPoly_map _ fun n hn ↦ by
    simp only [S, Finset.mem_union, Finset.mem_image]; exact Or.inl (Or.inr ⟨n, hn, rfl⟩)
  have hb₁ : Polynomial.map j b₁ = a₁ := hliftPoly_map _ fun n hn ↦ by
    simp only [S, Finset.mem_union, Finset.mem_image]; exact Or.inr ⟨n, hn, rfl⟩
  -- Build AlgEquiv over R_U and verify relations via injectivity of MvPolynomial.map j
  let Φ_U : MvPolynomial (Fin 2) R_U →ₐ[R_U] MvPolynomial (Fin 2) R_U := aeval ![p₀, p₁]
  let Ψ_U : MvPolynomial (Fin 2) R_U →ₐ[R_U] MvPolynomial (Fin 2) R_U := aeval ![q₀, q₁]
  have hmap_aeval : ∀ (v : Fin 2 → MvPolynomial (Fin 2) R_U) (r : MvPolynomial (Fin 2) R_U),
      MvPolynomial.map j (aeval v r) =
        aeval (fun i ↦ MvPolynomial.map j (v i)) (MvPolynomial.map j r) := by
    intro v r; induction r using MvPolynomial.induction_on with
    | C a => simp
    | add r₁ r₂ ih₁ ih₂ => rw [map_add, map_add, map_add, map_add, ih₁, ih₂]
    | mul_X r i ih => rw [map_mul, map_mul, map_mul, map_mul, aeval_X, map_X, aeval_X, ih]
  have hmap_Φ : ∀ r : MvPolynomial (Fin 2) R_U,
      MvPolynomial.map j (Φ_U r) = φ (MvPolynomial.map j r) := fun r ↦ by
    rw [hmap_aeval]
    have hv : (fun i : Fin 2 ↦ MvPolynomial.map j (![p₀, p₁] i)) = fun i ↦ φ (X i) := by
      funext i; fin_cases i <;> [exact hp₀; exact hp₁]
    have hφ_eq : aeval (fun i : Fin 2 ↦ φ (X i)) = φ.toAlgHom := algHom_ext fun i ↦ by simp
    rw [hv]; exact AlgHom.congr_fun hφ_eq (MvPolynomial.map j r)
  have hmap_Ψ : ∀ r : MvPolynomial (Fin 2) R_U,
      MvPolynomial.map j (Ψ_U r) = φ.symm (MvPolynomial.map j r) := fun r ↦ by
    rw [hmap_aeval]
    have hv : (fun i : Fin 2 ↦ MvPolynomial.map j (![q₀, q₁] i)) = fun i ↦ φ.symm (X i) := by
      funext i; fin_cases i <;> [exact hq₀; exact hq₁]
    have hφ_eq : aeval (fun i : Fin 2 ↦ φ.symm (X i)) = φ.symm.toAlgHom :=
      algHom_ext fun i ↦ by simp
    rw [hv]; exact AlgHom.congr_fun hφ_eq (MvPolynomial.map j r)
  have hli : Φ_U.comp Ψ_U = AlgHom.id R_U _ := by
    refine algHom_ext fun i ↦ MvPolynomial.map_injective j hj_inj ?_
    simp only [AlgHom.comp_apply, AlgHom.id_apply, hmap_Φ, hmap_Ψ, AlgEquiv.apply_symm_apply]
  have hri : Ψ_U.comp Φ_U = AlgHom.id R_U _ := by
    refine algHom_ext fun i ↦ MvPolynomial.map_injective j hj_inj ?_
    simp only [AlgHom.comp_apply, AlgHom.id_apply, hmap_Ψ, hmap_Φ, AlgEquiv.symm_apply_apply]
  let φ_U : MvPolynomial (Fin 2) R_U ≃ₐ[R_U] MvPolynomial (Fin 2) R_U :=
    AlgEquiv.ofAlgHom Φ_U Ψ_U hli hri
  have hf_U : φ_U (MvPolynomial.map (algebraMap K R_U) f) =
      Polynomial.aeval (X 0) b₀ + Polynomial.aeval (X 0) b₁ * X 1 := by
    apply MvPolynomial.map_injective j hj_inj
    have hjK : j.comp (algebraMap K R_U) = algebraMap K L := by
      ext k; simp only [RingHom.comp_apply, IsScalarTower.algebraMap_apply K R R_U, hj_alg,
        IsScalarTower.algebraMap_apply K R L]
    change MvPolynomial.map j (Φ_U (MvPolynomial.map (algebraMap K R_U) f)) = _
    rw [hmap_Φ, MvPolynomial.map_map, hjK, hφ]
    rw [map_add, map_mul, map_X, map_polynomial_aeval_X_zero, map_polynomial_aeval_X_zero,
      hb₀, hb₁]
  refine ⟨algEquivMap ψ φ_U, b₀.map ψ, b₁.map ψ, ?_, ?_, ?_⟩
  · intro ha₁
    let n₀ := Classical.choose (Polynomial.support_nonempty.mpr ha₁)
    have hn₀ : n₀ ∈ a₁.support := Classical.choose_spec (Polynomial.support_nonempty.mpr ha₁)
    have ha₁_n₀ : a₁.coeff n₀ ∈ S := by
      simp only [S, Finset.mem_union, Finset.mem_image]; exact Or.inr ⟨n₀, hn₀, rfl⟩
    have hb₁_n₀ : b₁.coeff n₀ = liftElem (a₁.coeff n₀) := by
      apply hj_inj; have hc := congr_arg (fun P : Polynomial L ↦ P.coeff n₀) hb₁
      rw [Polynomial.coeff_map] at hc; rw [hc, hlift_spec _ ha₁_n₀]
    have hψ_coeff : ψ (b₁.coeff n₀) ≠ 0 := by
      rw [hb₁_n₀]; simp only [liftElem, ha₁_n₀, ↓reduceDIte]
      have hψ_num : ψ (Localization.mk (numOf (a₁.coeff n₀))
          ⟨(denOf (a₁.coeff n₀)).1, hden_mem _ ha₁_n₀⟩) *
          aeval c (denOf (a₁.coeff n₀)).1 = aeval c (numOf (a₁.coeff n₀)) := by
        have h1 : Localization.mk (numOf (a₁.coeff n₀))
            ⟨(denOf (a₁.coeff n₀)).1, hden_mem _ ha₁_n₀⟩ *
            algebraMap R R_U (denOf (a₁.coeff n₀)).1 =
            algebraMap R R_U (numOf (a₁.coeff n₀)) := by
          rw [← Localization.mk_one_eq_algebraMap, ← Localization.mk_one_eq_algebraMap,
            Localization.mk_mul, Localization.mk_eq_mk_iff, Localization.r_iff_exists]
          exact ⟨1, by simp only [Submonoid.coe_one, Submonoid.coe_mul]; ring⟩
        have h2 := congr_arg ψ h1
        have hψ_alg : ∀ r : R, ψ (algebraMap R R_U r) = aeval c r := fun r ↦ by
          change IsLocalization.lift _ (algebraMap R R_U r) = _; exact IsLocalization.lift_eq _ r
        rwa [map_mul, hψ_alg, hψ_alg] at h2
      intro h0; rw [h0, zero_mul] at hψ_num
      have hnum₀_eq : num₀ = numOf (a₁.coeff n₀) := by dsimp only [num₀]; split_ifs; rfl
      exact hc_num₀ (hnum₀_eq ▸ hψ_num.symm)
    intro h0; have hc := congr_arg (fun P : Polynomial K ↦ P.coeff n₀) h0
    rw [Polynomial.coeff_zero, Polynomial.coeff_map] at hc; exact hψ_coeff hc
  · intro ha₁; have hb₁0 : b₁ = 0 := by dsimp only [b₁, liftPoly]; simp [ha₁]
    simp [hb₁0]
  · have hf_K := congr_arg (MvPolynomial.map ψ) hf_U
    rw [← algEquivMap_map ψ φ_U, MvPolynomial.map_map, hψK, MvPolynomial.map_id] at hf_K
    rw [hf_K, map_add, map_mul, map_X, map_polynomial_aeval_X_zero,
      map_polynomial_aeval_X_zero]

/-- **Infinite-Field Linearizability Descent**:
over any infinite field `K` and finite variable type `σ`, if `f : MvPolynomial (Fin 2) K` becomes
linearizable over `FractionRing (MvPolynomial σ K)`, then `f` is already linearizable over `K`. -/
theorem isLinearizable_of_isLinearizable_fractionRing_mvPolynomial
    {K σ : Type*} [Field K] [Infinite K] [Finite σ] {f : MvPolynomial (Fin 2) K}
    (hf : IsLinearizable (MvPolynomial.map (algebraMap K (FractionRing (MvPolynomial σ K))) f)) :
    IsLinearizable f := by
  rcases hf with ⟨φ, a₀, a₁, ha₁, hφ⟩
  obtain ⟨φK, b₀, b₁, hb₁, _, hφK⟩ :=
    exists_algEquiv_aeval_add_mul_of_fractionRing_mvPolynomial φ a₀ a₁ hφ
  exact ⟨φK, b₀, b₁, hb₁ ha₁, hφK⟩

/-- **Infinite-Field Coordinate-Adjoin Descent**:
over any infinite field `K` and finite variable type `σ`, if `f : MvPolynomial (Fin 2) K` lies in
`L[u_L]` for some coordinate `u_L` of `L[X_0, X_1]` over `L = FractionRing (MvPolynomial σ K)`,
then `f` already lies in `K[u]` for some coordinate `u` of `K[X_0, X_1]`. -/
theorem exists_isCoordinate_adjoin_of_fractionRing_mvPolynomial
    {K σ : Type*} [Field K] [Infinite K] [Finite σ] {f : MvPolynomial (Fin 2) K}
    (hf : ∃ uL : MvPolynomial (Fin 2) (FractionRing (MvPolynomial σ K)), uL.IsCoordinate ∧
      MvPolynomial.map (algebraMap K (FractionRing (MvPolynomial σ K))) f ∈
        Algebra.adjoin (FractionRing (MvPolynomial σ K)) ({uL} :
          Set (MvPolynomial (Fin 2) (FractionRing (MvPolynomial σ K))))) :
    ∃ u : MvPolynomial (Fin 2) K, u.IsCoordinate ∧
      f ∈ Algebra.adjoin K ({u} : Set (MvPolynomial (Fin 2) K)) := by
  let L := FractionRing (MvPolynomial σ K)
  rcases hf with ⟨uL, huL, hf_mem⟩
  obtain ⟨φ, hφ⟩ := (isCoordinate_iff_exists_apply_X (0 : Fin 2) uL).mp huL
  have hmap : φ.symm (MvPolynomial.map (algebraMap K L) f) ∈
      Algebra.adjoin L ({X (0 : Fin 2)} : Set (MvPolynomial (Fin 2) L)) := by
    have h1 : φ.symm (MvPolynomial.map (algebraMap K L) f) ∈
        Subalgebra.map φ.symm.toAlgHom
          (Algebra.adjoin L ({uL} : Set (MvPolynomial (Fin 2) L))) := ⟨_, hf_mem, rfl⟩
    rw [AlgHom.map_adjoin, Set.image_singleton] at h1
    have hφu : φ.symm.toAlgHom uL = X 0 := by
      change φ.symm uL = X 0
      rw [← hφ, AlgEquiv.symm_apply_apply]
    rwa [hφu] at h1
  rw [Algebra.adjoin_singleton_eq_range_aeval] at hmap
  rcases hmap with ⟨a₀, ha₀⟩
  obtain ⟨φK, b₀, b₁, _, hb₁0, hφK⟩ :=
    exists_algEquiv_aeval_add_mul_of_fractionRing_mvPolynomial φ.symm a₀ 0 (by
      change φ.symm (MvPolynomial.map (algebraMap K L) f) = _
      rw [← ha₀, map_zero, zero_mul, add_zero]
      rfl)
  have hφKf : φK f = Polynomial.aeval (X 0) b₀ := by
    rw [hφK, hb₁0 rfl, map_zero, zero_mul, add_zero]
  refine ⟨φK.symm (X 0), (isCoordinate_X 0).algEquiv φK.symm, ?_⟩
  rw [Algebra.adjoin_singleton_eq_range_aeval]
  refine ⟨b₀, ?_⟩
  apply φK.injective
  change φK (Polynomial.aeval (φK.symm (X 0)) b₀) = φK f
  rw [← Polynomial.aeval_algHom_apply]
  rw [AlgEquiv.apply_symm_apply, hφKf]

/-- Combined infinite-field descent: if `f_L` is linearizable or lies in `L[u_L]` for a
coordinate `u_L` over `L = FractionRing (MvPolynomial σ K)`, then `f` satisfies the same dichotomy
over `K`. -/
theorem isLinearizable_or_exists_isCoordinate_adjoin_of_fractionRing_mvPolynomial
    {K σ : Type*} [Field K] [Infinite K] [Finite σ] {f : MvPolynomial (Fin 2) K}
    (hf : IsLinearizable (MvPolynomial.map (algebraMap K (FractionRing (MvPolynomial σ K))) f) ∨
      ∃ uL : MvPolynomial (Fin 2) (FractionRing (MvPolynomial σ K)), uL.IsCoordinate ∧
        MvPolynomial.map (algebraMap K (FractionRing (MvPolynomial σ K))) f ∈
          Algebra.adjoin (FractionRing (MvPolynomial σ K)) ({uL} :
            Set (MvPolynomial (Fin 2) (FractionRing (MvPolynomial σ K))))) :
    IsLinearizable f ∨ ∃ u : MvPolynomial (Fin 2) K, u.IsCoordinate ∧
      f ∈ Algebra.adjoin K ({u} : Set (MvPolynomial (Fin 2) K)) :=
  hf.imp isLinearizable_of_isLinearizable_fractionRing_mvPolynomial
    exists_isCoordinate_adjoin_of_fractionRing_mvPolynomial

end SpecializationDescent

end MvPolynomial
