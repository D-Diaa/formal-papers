module

public import PaperLib.AlgebraicTopology.ToricTopology.QuasitoricBasis

import PaperLib.AlgebraicTopology.ToricTopology.BottTower.Cohomology
import Mathlib.Algebra.Algebra.Hom.Rat

/-!
# Rational Product-of-Projective-Spaces Rigidity for Quasitoric Manifolds

Proves the rational cohomological rigidity theorems of Choi--Panov--Suh and Choi--Masuda--Suh for
quasitoric manifolds over compact simple $H$-polytopes whose rational cohomology ring is
graded-isomorphic to $H^*(\prod_{i=0}^{h-1} \mathbb{C}P^{n_i}; \mathbb{Q})$ with all $n_i > 1$:
linear factorization of sums of $r$-th powers ($r \ge 3$), generalized Bott-tower and combinatorial
product-of-simplices rigidity, and concrete positive and negative witnesses.

## Main declarations

- `AlgebraicTopology.exists_bottTower_of_ratCohomologyEquiv`: if a compact simple $d$-dimensional
  $H$-polytope `P` with unimodularly split characteristic map `Λ` has rational quasitoric
  cohomology ring graded-isomorphic to $H^*(\prod_{i=0}^{h-1} \mathbb{C}P^{n_i}; \mathbb{Q})$
  with all $n_i > 1$, then $d = \sum_{i=0}^{h-1} n_i$ and `(P, Λ)` is equivalent to the
  characteristic pair of a $\mathbb{Q}$-trivial generalized Bott tower `B` with fiber dimensions
  `n ∘ σ`.
- `AlgebraicTopology.exists_prodSimplex_equiv_of_ratCohomologyEquiv`: combinatorial rigidity
  identifying `P.toFaceLowerSet` with `prodSimplexLowerSet n`.
- `AlgebraicTopology.exists_prodSimplex_two_ratCohomologyEquiv_witness`,
  `AlgebraicTopology.not_exists_ratCohomologyEquiv_stdSimplex_two_prod_two_two`: concrete positive
  ($\Delta^2 \times \Delta^2$) and negative ($\Delta^2$ vs $\mathbb{C}P^2 \times \mathbb{C}P^2$)
  witnesses.
-/

@[expose] public section

namespace AlgebraicTopology

open PaperLib.AlgebraicTopology

/-! ### 1. Linear factorization and rational product-of-projective-spaces rigidity -/

section ProductRigidityCore

open Finset MvPolynomial GeomHPolytope GeneralizedBottTower

private lemma eval₂_sum_two_nonzero {ι R S : Type*} [Fintype ι] [CommRing R] [CommRing S]
    {f : R →+* S} {j₀ j₁ : ι} (hj₁ : j₁ ≠ j₀) {v : ι → S}
    (hv : ∀ j, j ≠ j₀ → j ≠ j₁ → v j = 0) {k : ℕ} (hk : k ≠ 0) (w : ι → R) :
    eval₂Hom f v (∑ j : ι, w j • (X j : MvPolynomial ι R) ^ k) =
      f (w j₀) * v j₀ ^ k + f (w j₁) * v j₁ ^ k := by
  classical
  rw [map_sum, ← add_sum_erase _ _ (mem_univ j₀),
    ← add_sum_erase _ _ (mem_erase.mpr ⟨hj₁, mem_univ j₁⟩), sum_eq_zero fun j hj ↦ by
      rw [smul_eq_C_mul, map_mul, map_pow, eval₂Hom_X',
        hv j (mem_erase.mp (mem_erase.mp hj).2).1 (mem_erase.mp hj).1, zero_pow hk, mul_zero],
    add_zero]; simp [smul_eq_C_mul]

open Polynomial in
private lemma linear_factor_prod_eq_sum_pow {ι : Type*} [Fintype ι] {r : ℕ} (hr : 3 ≤ r)
    (c : Fin r → ι → ℚ) (a : ι → ℚ)
    (hL : ∀ k : Fin r, (∑ j : ι, c k j • (MvPolynomial.X j : MvPolynomial ι ℚ)) ≠ 0)
    (heq : ∏ k : Fin r, (∑ j : ι, c k j • (MvPolynomial.X j : MvPolynomial ι ℚ)) =
      ∑ j : ι, a j • (MvPolynomial.X j : MvPolynomial ι ℚ) ^ r) :
    ∃ j₀ : ι, a j₀ ≠ 0 ∧ (∀ j : ι, j ≠ j₀ → a j = 0) ∧
      ∀ k : Fin r, c k j₀ ≠ 0 ∧ ∀ j : ι, j ≠ j₀ → c k j = 0 := by
  classical
  obtain ⟨j₀, haj₀⟩ : ∃ j₀ : ι, a j₀ ≠ 0 := by
    by_contra hall; push Not at hall
    exact (prod_ne_zero_iff.mpr fun k _ ↦ hL k)
      (heq.trans (sum_eq_zero fun j _ ↦ by rw [hall j, zero_smul]))
  have ha_other : ∀ j : ι, j ≠ j₀ → a j = 0 := fun j₁ hj₁ ↦ by
    by_contra haj₁
    let v : ι → Polynomial ℝ := fun j ↦ if j = j₀ then Polynomial.X else if j = j₁ then 1 else 0
    let ev := eval₂Hom (Polynomial.C.comp (Rat.castHom ℝ)) v
    let P : Polynomial ℝ := Polynomial.C (a j₀ : ℝ) * Polynomial.X ^ r + Polynomial.C (a j₁ : ℝ)
    let Q : Fin r → Polynomial ℝ := fun k ↦
      Polynomial.C (c k j₀ : ℝ) * Polynomial.X + Polynomial.C (c k j₁ : ℝ)
    have hPeq : ∏ k : Fin r, Q k = P := by
      have hv0 : ∀ j, j ≠ j₀ → j ≠ j₁ → v j = 0 := fun j h0 h1 ↦ by simp [v, h0, h1]
      have hev_r : ev (∑ j : ι, a j • (MvPolynomial.X j : MvPolynomial ι ℚ) ^ r) = P := by
        simpa [ev, v, P, hj₁] using eval₂_sum_two_nonzero (f := Polynomial.C.comp (Rat.castHom ℝ))
          (v := v) hj₁ hv0 (by omega : r ≠ 0) a
      have hev_L : ∀ k : Fin r, ev (∑ j : ι, c k j • (MvPolynomial.X j : MvPolynomial ι ℚ)) = Q k :=
        fun k ↦ by
          simpa [ev, v, Q, hj₁] using eval₂_sum_two_nonzero
            (f := Polynomial.C.comp (Rat.castHom ℝ)) (v := v) hj₁ hv0 one_ne_zero (c k)
      have h := congrArg ev heq; rw [map_prod, hev_r] at h; simpa [hev_L] using h
    have hAj₀ : (a j₀ : ℝ) ≠ 0 := Rat.cast_ne_zero.mpr haj₀
    have hAj₁ : (a j₁ : ℝ) ≠ 0 := Rat.cast_ne_zero.mpr haj₁
    have hPdeg : P.natDegree = r := by
      dsimp only [P]; rw [natDegree_add_eq_left_of_natDegree_lt, natDegree_C_mul_X_pow r _ hAj₀]
      rw [natDegree_C, natDegree_C_mul_X_pow r _ hAj₀]; omega
    have hPne : P ≠ 0 := fun h ↦ by rw [h, natDegree_zero] at hPdeg; omega
    have hQdeg_le : ∀ k : Fin r, (Q k).natDegree ≤ 1 := fun k ↦
      (natDegree_add_le _ _).trans (max_le (natDegree_mul_le.trans (by simp)) (by simp))
    have hQdeg : ∀ k : Fin r, (Q k).natDegree = 1 := fun k ↦ by
      have hsum : ∑ m : Fin r, (Q m).natDegree = r := by
        rw [← natDegree_prod _ _ fun m _ h0 ↦ hPne (by rw [← hPeq, prod_eq_zero (mem_univ m) h0]),
          hPeq, hPdeg]
      by_contra hne
      have hlt : ∑ m : Fin r, (Q m).natDegree < ∑ _m : Fin r, 1 := sum_lt_sum
        (fun m _ ↦ hQdeg_le m) ⟨k, mem_univ k, lt_of_le_of_ne (hQdeg_le k) hne⟩
      simp at hlt; omega
    have hProots_card : P.roots.card = r := by
      rw [← hPeq, roots_prod _ _ (by rwa [hPeq]), Multiset.card_bind]
      have hQroots : ∀ k : Fin r, (Q k).roots.card = 1 := fun k ↦ by
        have hck : (c k j₀ : ℝ) ≠ 0 := fun h0 ↦ by have hd := hQdeg k; simp [Q, h0] at hd
        have hQfac : Q k = Polynomial.C (c k j₀ : ℝ) *
            (Polynomial.X - Polynomial.C (-(c k j₁ : ℝ) / (c k j₀ : ℝ))) := by
          dsimp only [Q]; rw [mul_sub, ← Polynomial.C_mul, neg_div, mul_neg, mul_div_cancel₀ _ hck,
            Polynomial.C_neg, sub_neg_eq_add]
        rw [hQfac, roots_C_mul _ hck, roots_X_sub_C]; simp
      simp [hQroots]
    have hPnodup : P.roots.Nodup := Multiset.nodup_iff_count_le_one.mpr fun t ↦ by
      by_cases ht : t ∈ P.roots
      · by_contra hgt
        obtain ⟨q, hq⟩ := (le_rootMultiplicity_iff hPne).mp
          (show 2 ≤ P.rootMultiplicity t by rw [← count_roots]; omega)
        have hderiv : derivative P =
            Polynomial.C ((a j₀ : ℝ) * (r : ℝ)) * Polynomial.X ^ (r - 1) := by
          dsimp only [P]; rw [derivative_add, derivative_C, add_zero, derivative_C_mul,
            derivative_X_pow, Polynomial.C_mul, Polynomial.C_eq_natCast]; ring
        have hdt0 : Polynomial.eval t (derivative P) = 0 := by
          have hd := congrArg derivative hq
          rw [derivative_mul, derivative_pow, derivative_sub, derivative_X, derivative_C,
            sub_zero, mul_one] at hd; rw [hd]; simp [zero_pow (by decide : (2 : ℕ) ≠ 0)]
        rw [hderiv, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
          Polynomial.eval_X] at hdt0
        have ht0 : t = 0 := by
          by_contra htn; exact pow_ne_zero (r - 1) htn ((mul_eq_zero.mp hdt0).resolve_left
            (mul_ne_zero hAj₀ (Nat.cast_ne_zero.mpr (by omega))))
        have hPt : Polynomial.eval t P = 0 := (mem_roots hPne).mp ht
        rw [ht0] at hPt; simp [P, zero_pow (by omega : r ≠ 0), hAj₁] at hPt
      · simp [Multiset.count_eq_zero_of_notMem ht]
    obtain ⟨t₀, ht₀⟩ := Multiset.card_pos_iff_exists_mem.mp (by omega : 0 < P.roots.card)
    have hsub : P.roots.toFinset ⊆ ({t₀, -t₀} : Finset ℝ) := fun t ht ↦ by
      have hPt : Polynomial.eval t P = 0 := (mem_roots hPne).mp (Multiset.mem_toFinset.mp ht)
      have hPt₀ : Polynomial.eval t₀ P = 0 := (mem_roots hPne).mp ht₀
      simp only [P, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_pow, Polynomial.eval_X] at hPt hPt₀
      have hpow : t ^ r = t₀ ^ r := mul_left_cancel₀ hAj₀ (by linarith)
      rcases abs_eq_abs.mp ((pow_left_inj₀ (abs_nonneg t) (abs_nonneg t₀) (by omega : r ≠ 0)).mp
        (by rw [← abs_pow, ← abs_pow, hpow])) with rfl | rfl <;> simp
    have hle2 := (Multiset.toFinset_card_of_nodup hPnodup).symm.trans_le
      ((card_le_card hsub).trans card_le_two); omega
  have heq' : ∏ k : Fin r, (∑ j : ι, c k j • (MvPolynomial.X j : MvPolynomial ι ℚ)) =
      a j₀ • (MvPolynomial.X j₀ : MvPolynomial ι ℚ) ^ r := by
    rw [heq, sum_eq_single j₀]
    · exact fun j _ hj ↦ by rw [ha_other j hj, zero_smul]
    · exact fun h ↦ (h (mem_univ _)).elim
  have hc_other : ∀ k : Fin r, ∀ j : ι, j ≠ j₀ → c k j = 0 := fun k j hj ↦ by
    let v : ι → Polynomial ℚ := fun j' ↦ if j' = j₀ then 1 else if j' = j then Polynomial.X else 0
    let ev := eval₂Hom Polynomial.C v
    let Q : Fin r → Polynomial ℚ := fun m ↦
      Polynomial.C (c m j) * Polynomial.X + Polynomial.C (c m j₀)
    have hprod_C : ∏ m : Fin r, Q m = Polynomial.C (a j₀) := by
      have hev_L : ∀ m : Fin r, ev (∑ j' : ι, c m j' • (MvPolynomial.X j' : MvPolynomial ι ℚ)) =
          Q m := fun m ↦ by
        simpa [ev, v, Q, hj, add_comm] using eval₂_sum_two_nonzero (f := Polynomial.C) (v := v) hj
          (fun j' h0 h1 ↦ by simp [v, h0, h1]) one_ne_zero (c m)
      have h := congrArg ev heq'; rw [map_prod, MvPolynomial.smul_eq_C_mul, map_mul, map_pow] at h
      simpa [hev_L, ev, v] using h
    have hk0 : (Q k).natDegree = 0 := sum_eq_zero_iff.mp (by
      rw [← natDegree_prod _ _ fun m _ h0 ↦ Polynomial.C_ne_zero.mpr haj₀
        (by rw [← hprod_C, prod_eq_zero (mem_univ m) h0]), hprod_C, natDegree_C]) k (mem_univ k)
    by_contra hckj
    have hdeg1 : (Q k).natDegree = 1 := by
      dsimp only [Q]; rw [natDegree_add_eq_left_of_natDegree_lt, natDegree_C_mul_X _ hckj]
      rw [natDegree_C, natDegree_C_mul_X _ hckj]; omega
    omega
  refine ⟨j₀, haj₀, ha_other, fun k ↦ ⟨fun h0 ↦ hL k (sum_eq_zero fun j _ ↦ ?_), hc_other k⟩⟩
  by_cases hj : j = j₀ <;> simp [hj, h0, hc_other]

private lemma mem_span_X_pow_iff {ι : Type*} (d : ι → ℕ) (p : MvPolynomial ι ℚ) :
    p ∈ Ideal.span (Set.range fun i : ι ↦ (X i : MvPolynomial ι ℚ) ^ d i) ↔
      ∀ m ∈ p.support, ∃ i : ι, d i ≤ m i := by
  have hset : (Set.range fun i : ι ↦ (X i : MvPolynomial ι ℚ) ^ d i) =
      (fun u : ι →₀ ℕ ↦ monomial u (1 : ℚ)) '' Set.range (fun i : ι ↦ Finsupp.single i (d i)) := by
    ext q; simp [X_pow_eq_monomial]
  rw [hset, mem_ideal_span_monomial_image]
  refine forall₂_congr fun m _ ↦ ⟨fun ⟨_, ⟨i, rfl⟩, hle⟩ ↦ ⟨i, by simpa using hle i⟩,
    fun ⟨i, hi⟩ ↦ ⟨Finsupp.single i (d i), ⟨i, rfl⟩, fun j ↦ ?_⟩⟩
  by_cases hji : j = i
  · subst hji; simpa using hi
  · rw [Finsupp.single_eq_of_ne hji]; exact Nat.zero_le _

private lemma finsupp_le_sum_support {ι : Type*} (m : ι →₀ ℕ) (i : ι) :
    m i ≤ ∑ j ∈ m.support, m j := by
  classical
  exact if him : i ∈ m.support then single_le_sum (fun _ _ ↦ Nat.zero_le _) him
  else by rw [Finsupp.notMem_support_iff.mp him]; exact Nat.zero_le _

private lemma eq_zero_of_mem_span_X_pow_of_lt {ι : Type*} {d : ι → ℕ} {k : ℕ}
    {p : MvPolynomial ι ℚ} (hp : p.IsHomogeneous k)
    (hmem : p ∈ Ideal.span (Set.range fun i : ι ↦ (X i : MvPolynomial ι ℚ) ^ d i))
    (hlt : ∀ i : ι, k < d i) : p = 0 := by
  rw [← support_eq_empty, eq_empty_iff_forall_notMem]
  intro m hm; obtain ⟨i, hi⟩ := (mem_span_X_pow_iff d p).mp hmem m hm
  have hsum : ∑ j ∈ m.support, m j = k := by
    simpa [Finsupp.weight_apply, Finsupp.sum] using hp (mem_support_iff.mp hm)
  have := finsupp_le_sum_support m i; have := hlt i; omega

private lemma eq_sum_pow_of_mem_span_X_pow_of_le {ι : Type*} [Fintype ι] {d : ι → ℕ} {N : ℕ}
    (hN : 0 < N) {p : MvPolynomial ι ℚ} (hp : p.IsHomogeneous N)
    (hmem : p ∈ Ideal.span (Set.range fun i : ι ↦ (X i : MvPolynomial ι ℚ) ^ d i))
    (hle : ∀ i : ι, N ≤ d i) :
    p = ∑ i : ι, (if d i = N then p.coeff (Finsupp.single i N) else 0) •
      (X i : MvPolynomial ι ℚ) ^ N := by
  classical
  ext m; rw [coeff_sum]; by_cases hm : m ∈ p.support
  · obtain ⟨i, hi⟩ := (mem_span_X_pow_iff d p).mp hmem m hm
    have hsum : ∑ j ∈ m.support, m j = N := by
      simpa [Finsupp.weight_apply, Finsupp.sum] using hp (mem_support_iff.mp hm)
    have hmi := finsupp_le_sum_support m i; have hdi : d i = N := le_antisymm (by omega) (hle i)
    have hm_eq := finsupp_eq_single_of_sum_eq_of_le hN hsum (by omega : N ≤ m i)
    subst hm_eq; rw [sum_eq_single i]
    · simp [hdi, X_pow_eq_monomial, coeff_monomial]
    · intro j _ hji; split_ifs
      · rw [coeff_smul, X_pow_eq_monomial, coeff_monomial,
          ite_eq_right (finsupp_single_ne_of_ne hN.ne' hji), smul_zero]
      · simp
    · exact fun h ↦ (h (mem_univ _)).elim
  · have h0 : p.coeff m = 0 := notMem_support_iff.mp hm
    rw [h0]; symm; refine sum_eq_zero fun i _ ↦ ?_
    rw [coeff_smul, X_pow_eq_monomial, coeff_monomial]
    by_cases hmeq : Finsupp.single i N = m <;> simp [hmeq, h0]

private lemma exists_nonFace_blocks {F : Type*} [Fintype F] {d h : ℕ}
    {P : GeomHPolytope F d} (hP : P.IsCompactSimpleHPolytope)
    {Λ : (F → ℤ) →ₗ[ℤ] (Fin d → ℤ)} (hΛ : Λ.IsUnimodularlySplit P.toFaceLowerSet)
    {n : Fin h → ℕ} (hn : ∀ i : Fin h, 1 < n i)
    (e : QuasitoricCohomologyRing P.toFaceLowerSet Λ ℚ ≃+*
      (trivialGeneralizedBottTower n (fun i ↦ Nat.zero_lt_of_lt (hn i))).BottCohomologyRing ℚ)
    (he : IsGradedRingEquiv
      (fun k ↦ (quasitoricHomogeneousSubmodule P.toFaceLowerSet Λ ℚ k : Set _))
      (fun k ↦ ((trivialGeneralizedBottTower n
        (fun i ↦ Nat.zero_lt_of_lt (hn i))).bottHomogeneousSubmodule ℚ k : Set _)) e) :
    let B₀ := trivialGeneralizedBottTower n (fun i ↦ Nat.zero_lt_of_lt (hn i))
    let c₀ : F → Fin h → ℚ := fun f i ↦
      B₀.h2Coord ℚ i (e (quasitoricCohomologyVar P.toFaceLowerSet Λ ℚ f))
    Fintype.card F = d + h ∧
    (∀ j : Fin d, ∑ f : F, (Λ (Pi.classicalSingle f 1) j : ℚ) •
        (∑ i : Fin h, c₀ f i • (X i : MvPolynomial (Fin h) ℚ)) = 0) ∧
    ∃ S : Fin h → Finset F,
      (∀ i : Fin h, (S i : Set F) ∉ P.toFaceLowerSet) ∧
      (∀ i : Fin h, (S i).card = n i + 1) ∧
      (∀ i₁ i₂ : Fin h, i₁ ≠ i₂ → Disjoint (S i₁) (S i₂)) ∧
      (∀ i : Fin h, ∀ f ∈ S i, c₀ f i ≠ 0 ∧ ∀ k : Fin h, k ≠ i → n i ≤ n k → c₀ f k = 0) := by
  classical
  let hn₀ : ∀ i : Fin h, 0 < n i := fun i ↦ Nat.zero_lt_of_lt (hn i)
  let B₀ := trivialGeneralizedBottTower n hn₀; let eAlg := e.toRatAlgEquiv
  let c₀ : F → Fin h → ℚ := fun f i ↦
    B₀.h2Coord ℚ i (e (quasitoricCohomologyVar P.toFaceLowerSet Λ ℚ f))
  let L₀ : F → MvPolynomial (Fin h) ℚ := fun f ↦ ∑ i : Fin h, c₀ f i • X i
  let φ_lin : MvPolynomial F ℚ →ₐ[ℚ] MvPolynomial (Fin h) ℚ := aeval L₀
  have hφ_mk : ∀ p : MvPolynomial F ℚ,
      B₀.bottCohomologyMk ℚ (φ_lin p) = eAlg (quasitoricCohomologyMk P.toFaceLowerSet Λ ℚ p) := by
    have hcomp : (B₀.bottCohomologyMk ℚ).comp φ_lin =
        eAlg.toAlgHom.comp (quasitoricCohomologyMk P.toFaceLowerSet Λ ℚ) := algHom_ext fun f ↦ by
      simp only [AlgHom.comp_apply, quasitoricCohomologyMk_X, φ_lin, aeval_X, L₀, map_sum, map_smul]
      exact (eq_sum_h2Coord_smul_of_mem_bottHomogeneousSubmodule_one <|
        (he 1 (quasitoricCohomologyVar P.toFaceLowerSet Λ ℚ f)).mpr
          (quasitoricCohomologyVar_mem_quasitoricHomogeneousSubmodule_one _ _ _ f)).symm
    exact fun p ↦ DFunLike.congr_fun hcomp p
  have hdeg1_inj : ∀ {q₁ q₂ : MvPolynomial (Fin h) ℚ}, q₁.IsHomogeneous 1 → q₂.IsHomogeneous 1 →
      B₀.bottCohomologyMk ℚ q₁ = B₀.bottCohomologyMk ℚ q₂ → q₁ = q₂ := by
    intro q₁ q₂ hq₁ hq₂ hmk
    have hq_sub : ∀ {q : MvPolynomial (Fin h) ℚ}, q.IsHomogeneous 1 →
        q = ∑ i : Fin h, B₀.h2Coord ℚ i (B₀.bottCohomologyMk ℚ q) • X i := fun {q} hq ↦ by
      conv_lhs => rw [isHomogeneous_one_eq_sum hq]
      refine sum_congr rfl fun i _ ↦ congrArg (· • X i) ?_
      conv_rhs => rw [isHomogeneous_one_eq_sum hq, map_sum]
      simp only [map_smul, ← bottCohomologyGen_def]
      exact (B₀.h2Coord_sum_smul_gen ℚ (fun j ↦ q.coeff (Finsupp.single j 1)) i).symm
    rw [hq_sub hq₁, hq_sub hq₂, hmk]
  have hφ_hom : ∀ {p : MvPolynomial F ℚ}, p.IsHomogeneous 1 → (φ_lin p).IsHomogeneous 1 := by
    intro p hp; rw [isHomogeneous_one_eq_sum hp, map_sum]
    exact IsHomogeneous.sum _ _ _ fun f _ ↦ by
      rw [map_smul, Algebra.smul_def, algebraMap_eq, show φ_lin (X f) = L₀ f from aeval_X L₀ f]
      exact (isHomogeneous_sum_smul_X (c₀ f)).C_mul _
  have hφ_lin_zero : ∀ j : Fin d, φ_lin (charLinearForm Λ ℚ j) = 0 := fun j ↦
    hdeg1_inj (hφ_hom (isHomogeneous_sum_smul_X _)) (isHomogeneous_zero _ _ 1)
      (by rw [hφ_mk, quasitoricCohomologyMk_charLinearForm_eq_zero, map_zero, map_zero])
  have hφ_lin_ideal : ∀ l ∈ charLinearIdeal Λ ℚ, φ_lin l = 0 :=
    fun _ ↦ map_eq_zero_of_mem_charLinearIdeal φ_lin hφ_lin_zero
  have hvertex_li : ∀ {τ : Finset F}, τ ∈ P.geomNerve → τ.card = d →
      (univ \ τ).card = h ∧ LinearIndependent ℚ (fun g : {g : F // g ∉ τ} ↦ c₀ g.1) := by
    intro τ hτ hτcard
    let bP := quasitoricH2BasisOfVertex hP hΛ hτ hτcard ℚ; let bB := B₀.h2Basis ℚ
    let e₁ : quasitoricHomogeneousSubmodule P.toFaceLowerSet Λ ℚ 1 ≃ₗ[ℚ]
        B₀.bottHomogeneousSubmodule ℚ 1 :=
      { toFun := fun x ↦ ⟨eAlg x.1, (he 1 x.1).mpr x.2⟩
        invFun := fun y ↦ ⟨eAlg.symm y.1, (he 1 (eAlg.symm y.1)).mp <| by
          change e (eAlg.symm y.1) ∈ B₀.bottHomogeneousSubmodule ℚ 1
          have hEq : e (eAlg.symm y.1) = y.1 := eAlg.apply_symm_apply y.1; rw [hEq]; exact y.2⟩
        map_add' := fun _ _ ↦ Subtype.ext (map_add eAlg _ _)
        map_smul' := fun r _ ↦ Subtype.ext (map_smul eAlg r _)
        left_inv := fun x ↦ Subtype.ext (eAlg.symm_apply_apply x.1)
        right_inv := fun y ↦ Subtype.ext (eAlg.apply_symm_apply y.1) }
    refine ⟨?_, ?_⟩
    · have hcard_eq : Fintype.card {g : F // g ∉ τ} = h := by
        rw [← Module.finrank_eq_card_basis bP, e₁.finrank_eq]
        simpa using Module.finrank_eq_card_basis bB
      rw [← hcard_eq, Fintype.card_subtype]; congr 1; ext g; simp
    · rw [Fintype.linearIndependent_iff]; intro α hα
      refine Fintype.linearIndependent_iff.mp bP.linearIndependent α (e₁.injective ?_)
      rw [map_zero, map_sum]; apply bB.repr.injective; ext i
      rw [map_zero, map_sum, Finsupp.coe_zero, Pi.zero_apply]
      simpa [bB, e₁, bP, c₀, eAlg, sum_apply, Pi.smul_apply, smul_eq_mul] using congrFun hα i
  have hFcard : Fintype.card F = d + h := by
    obtain ⟨w, hw⟩ := hP.vertices_nonempty; have hwcard := (mem_vertices_iff.mp hw).2
    have hsdiff := (hvertex_li (activeFacets_mem_geomNerve hw) hwcard).1
    have hsum := card_sdiff_add_card_eq_card (subset_univ (P.activeFacets w))
    simp only [card_univ] at hsum; omega
  have hind : ∀ (m : ℕ) (I : Finset (Fin h)), I.card = m → (∀ i ∈ I, ∀ j ∉ I, n j < n i) →
      ∀ (S₀ : Fin h → Finset F), (∀ j ∉ I, (S₀ j : Set F) ∉ P.toFaceLowerSet) →
        (∀ j ∉ I, (S₀ j).card = n j + 1) →
        (∀ j₁ ∉ I, ∀ j₂ ∉ I, j₁ ≠ j₂ → Disjoint (S₀ j₁) (S₀ j₂)) →
        (∀ j ∉ I, ∀ f ∈ S₀ j, c₀ f j ≠ 0 ∧ ∀ i : Fin h, i ≠ j → n j ≤ n i → c₀ f i = 0) →
      ∃ S : Fin h → Finset F, (∀ i : Fin h, (S i : Set F) ∉ P.toFaceLowerSet) ∧
        (∀ i : Fin h, (S i).card = n i + 1) ∧
        (∀ i₁ i₂ : Fin h, i₁ ≠ i₂ → Disjoint (S i₁) (S i₂)) ∧
        (∀ i : Fin h, ∀ f ∈ S i, c₀ f i ≠ 0 ∧ ∀ k : Fin h, k ≠ i → n i ≤ n k → c₀ f k = 0) := by
    intro m; induction m using Nat.strong_induction_on with | ind m ih =>
      intro I hIm hIord S₀ hS₀_nf hS₀_card hS₀_disj hS₀_c; by_cases hI : I.Nonempty
      · set N : ℕ := I.inf' hI n
        have hN_le : ∀ i ∈ I, N ≤ n i := fun i hi ↦ inf'_le n hi
        have hN_gt : ∀ j ∉ I, n j < N := fun j hj ↦ (lt_inf'_iff hI).mpr fun i hi ↦ hIord i hi j hj
        have hN_ge2 : 2 ≤ N := by obtain ⟨i₀, _, _⟩ := exists_mem_eq_inf' hI n; have := hn i₀; omega
        set I_eq := I.filter fun i ↦ n i = N; set I' := I.filter fun i ↦ N < n i
        have hI'_lt : I'.card < m := by
          rw [← hIm]; refine card_lt_card (Finset.ssubset_iff_subset_ne.mpr
            ⟨filter_subset _ _, fun h ↦ ?_⟩)
          obtain ⟨i₀, hi₀, _⟩ := exists_mem_eq_inf' hI n
          rw [← h] at hi₀; have := (mem_filter.mp hi₀).2; omega
        have hI'_ord : ∀ i ∈ I', ∀ j ∉ I', n j < n i := fun i hi j hj ↦ by
          have hiN := (mem_filter.mp hi).2; by_cases hjI : j ∈ I
          · have : n j ≤ N := not_lt.mp fun hlt ↦ hj (mem_filter.mpr ⟨hjI, hlt⟩); omega
          · exact (hN_gt j hjI).trans hiN
        set F_lt : Finset F := (univ \ I).biUnion S₀
        have houtside_nz : ∀ f : F, f ∉ F_lt → ∃ i ∈ I, c₀ f i ≠ 0 := by
          intro f hf_lt; by_contra hzero; push Not at hzero
          obtain ⟨w, hw, hfw⟩ := hP.exists_vertex_notMem f; set τ := P.activeFacets w
          have hτ : τ ∈ P.geomNerve := activeFacets_mem_geomNerve hw
          have hex_g : ∀ j : {j : Fin h // j ∉ I}, ∃ g ∈ S₀ j.1, g ∉ τ := fun j ↦ by
            by_contra hsub; push Not at hsub
            exact hS₀_nf j.1 j.2 (P.toFaceLowerSet.lower (coe_subset.mpr hsub)
              (coe_mem_toFaceLowerSet_iff.mpr hτ))
          choose g hgS hgτ using hex_g
          let proj : (Fin h → ℚ) →ₗ[ℚ] ({j : Fin h // j ∉ I} → ℚ) :=
            { toFun := fun v j ↦ v j.1, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
          let idx : Option {j : Fin h // j ∉ I} → {u : F // u ∉ τ} := fun o ↦
            match o with | none => ⟨f, hfw⟩ | some j => ⟨g j, hgτ j⟩
          have hidx_inj : Function.Injective idx := by
            rintro (⟨⟩ | j₁) (⟨⟩ | j₂) heq
            · rfl
            · have hfg : f = g j₂ := congrArg Subtype.val heq
              exact (hf_lt (mem_biUnion.mpr ⟨j₂.1, mem_sdiff.mpr ⟨mem_univ _, j₂.2⟩,
                hfg.symm ▸ hgS j₂⟩)).elim
            · have hfg : g j₁ = f := congrArg Subtype.val heq
              exact (hf_lt (mem_biUnion.mpr ⟨j₁.1, mem_sdiff.mpr ⟨mem_univ _, j₁.2⟩,
                hfg ▸ hgS j₁⟩)).elim
            · have hgg : g j₁ = g j₂ := congrArg Subtype.val heq; congr 1; by_contra hne
              exact disjoint_left.mp (hS₀_disj j₁.1 j₁.2 j₂.1 j₂.2 (fun h ↦ hne (Subtype.ext h)))
                (hgS j₁) (hgg ▸ hgS j₂)
          have hvec_li : LinearIndependent ℚ (fun o ↦ proj (c₀ (idx o).1)) := by
            rw [Fintype.linearIndependent_iff]; intro α hα
            refine Fintype.linearIndependent_iff.mp
              ((hvertex_li hτ (mem_vertices_iff.mp hw).2).2.comp idx hidx_inj) α (funext fun k ↦ ?_)
            by_cases hk : k ∈ I
            · rw [Finset.sum_apply]; refine sum_eq_zero fun o _ ↦ ?_
              cases o with
              | none => simp [idx, hzero k hk]
              | some j => simp [idx, (hS₀_c j.1 j.2 (g j) (hgS j)).2 k
                  (fun h ↦ by subst h; exact j.2 hk) (hIord k hk j.1 j.2).le]
            · simpa [proj, Finset.sum_apply, Pi.smul_apply] using congrFun hα ⟨k, hk⟩
          have hcard_le := hvec_li.fintype_card_le_finrank
          rw [Module.finrank_pi, Fintype.card_option] at hcard_le; omega
        let π_I : MvPolynomial (Fin h) ℚ →ₐ[ℚ] MvPolynomial I ℚ :=
          aeval fun k ↦ if hk : k ∈ I then X ⟨k, hk⟩ else 0
        let J_I : Ideal (MvPolynomial I ℚ) :=
          Ideal.span (Set.range fun i : I ↦ (X i : MvPolynomial I ℚ) ^ (n i.1 + 1))
        have hπ_ideal : ∀ p ∈ B₀.bottCohomologyIdeal ℚ, π_I p ∈ J_I := fun p hp ↦ by
          rw [bottCohomologyIdeal_def] at hp
          refine Submodule.span_induction ?_ (by rw [map_zero]; exact J_I.zero_mem)
            (fun _ _ _ _ hx hy ↦ by rw [map_add]; exact J_I.add_mem hx hy)
            (fun _ _ _ hx ↦ by rw [smul_eq_mul, map_mul]; exact J_I.mul_mem_left _ hx) hp
          rintro _ ⟨k, rfl⟩; rw [stageRelationPoly_trivialGeneralizedBottTower, map_pow]
          by_cases hk : k ∈ I
          · simp only [π_I, aeval_X, hk, ↓reduceDIte]; exact Ideal.subset_span ⟨⟨k, hk⟩, rfl⟩
          · simp only [π_I, aeval_X, hk, ↓reduceDIte, zero_pow (Nat.succ_ne_zero _)]
            exact J_I.zero_mem
        have hπ_L₀ : ∀ f : F, π_I (L₀ f) = ∑ i : I, c₀ f i.1 • X i := fun f ↦ by
          simp only [L₀, map_sum, map_smul, π_I, aeval_X]
          rw [← sum_subset (subset_univ I) (fun k _ hk ↦ by simp [hk]), ← sum_coe_sort I]
          exact sum_congr rfl fun i _ ↦ by simp [i.2]
        have hπ_L₀_zero : ∀ f ∈ F_lt, π_I (L₀ f) = 0 := fun f hf ↦ by
          obtain ⟨j, hj, hfj⟩ := mem_biUnion.mp hf; have hjI := (mem_sdiff.mp hj).2
          rw [hπ_L₀]; exact sum_eq_zero fun i _ ↦ by
            rw [(hS₀_c j hjI f hfj).2 i.1 (fun h ↦ by subst h; exact hjI i.2)
              (hIord i.1 i.2 j hjI).le, zero_smul]
        have hπ_L₀_ne : ∀ f : F, f ∉ F_lt → π_I (L₀ f) ≠ 0 := fun f hf h0 ↦ by
          obtain ⟨i, hi, hne⟩ := houtside_nz f hf
          have hc := congrArg (fun p : MvPolynomial I ℚ ↦ p.coeff (Finsupp.single ⟨i, hi⟩ 1)) h0
          rw [hπ_L₀, coeff_single_one_sum_smul_X, AddMonoidAlgebra.coeff_zero, Finsupp.coe_zero,
            Pi.zero_apply] at hc; exact hne hc
        have hnf_mem_J : ∀ T : Finset F, (T : Set F) ∉ P.toFaceLowerSet →
            (∏ f ∈ T, π_I (L₀ f)) ∈ J_I := fun T hTnf ↦ by
          have hmem_B : φ_lin (squarefreeMonomial ℚ T) ∈ B₀.bottCohomologyIdeal ℚ := by
            rw [← bottCohomologyMk_eq_zero_iff, hφ_mk, quasitoricCohomologyMk_eq_zero_iff.mpr
              (Submodule.mem_sup_left
                ((squarefreeMonomial_mem_stanleyReisnerIdeal_iff ℚ).mpr hTnf)), map_zero]
          rw [← show π_I (φ_lin (squarefreeMonomial ℚ T)) = ∏ f ∈ T, π_I (L₀ f) by
            rw [squarefreeMonomial_def, map_prod, map_prod]
            exact prod_congr rfl fun f _ ↦ by simp [φ_lin]]
          exact hπ_ideal _ hmem_B
        have hnf_card_ge : ∀ T : Finset F, (T : Set F) ∉ P.toFaceLowerSet → Disjoint T F_lt →
            N + 1 ≤ T.card := fun T hTnf hTdisj ↦ by
          by_contra hlt
          exact (prod_ne_zero_iff.mpr fun f hf ↦ hπ_L₀_ne f (disjoint_left.mp hTdisj hf))
            (eq_zero_of_mem_span_X_pow_of_lt (by
                simpa using IsHomogeneous.prod T (fun f ↦ π_I (L₀ f)) (fun _ ↦ 1)
                  (fun f _ ↦ hπ_L₀ f ▸ isHomogeneous_sum_smul_X _))
              (hnf_mem_J T hTnf) fun i ↦ by have := hN_le i.1 i.2; omega)
        have hnf_collapse : ∀ T : Finset F, (T : Set F) ∉ P.toFaceLowerSet → Disjoint T F_lt →
            T.card = N + 1 → ∃ k : I,
              (∏ f ∈ T, π_I (L₀ f)) = (∏ f ∈ T, c₀ f k.1) • (X k : MvPolynomial I ℚ) ^ (N + 1) ∧
              ∀ f ∈ T, c₀ f k.1 ≠ 0 ∧ ∀ i : Fin h, i ≠ k.1 → n k.1 ≤ n i → c₀ f i = 0 := by
          intro T hTnf hTdisj hTcard
          have hhom : (∏ f ∈ T, π_I (L₀ f)).IsHomogeneous (N + 1) := by
            rw [← hTcard]; simpa using IsHomogeneous.prod T (fun f ↦ π_I (L₀ f)) (fun _ ↦ 1)
              (fun f _ ↦ hπ_L₀ f ▸ isHomogeneous_sum_smul_X _)
          have hsum := eq_sum_pow_of_mem_span_X_pow_of_le (Nat.succ_pos N) hhom (hnf_mem_J T hTnf)
            (fun i ↦ by have := hN_le i.1 i.2; omega)
          let eT : Fin (N + 1) ≃ T := Fintype.equivOfCardEq (by simp [hTcard])
          have hprod_fin : ∏ f ∈ T, π_I (L₀ f) =
              ∏ r : Fin (N + 1), ∑ i : I, c₀ (eT r).1 i.1 • X i := by
            rw [← prod_coe_sort T, ← Equiv.prod_comp eT]
            exact prod_congr rfl fun r _ ↦ hπ_L₀ (eT r).1
          obtain ⟨k, hak, _, hck⟩ := linear_factor_prod_eq_sum_pow (by omega : 3 ≤ N + 1)
            (fun r i ↦ c₀ (eT r).1 i.1) (fun i ↦ if n i.1 + 1 = N + 1 then
              (∏ f ∈ T, π_I (L₀ f)).coeff (Finsupp.single i (N + 1)) else 0)
            (fun r ↦ by rw [← hπ_L₀ (eT r).1]; exact hπ_L₀_ne _ (disjoint_left.mp hTdisj (eT r).2))
            (hprod_fin.symm.trans hsum)
          have hnk : n k.1 = N := by
            by_contra hne; exact hak (ite_eq_right (by omega : n k.1 + 1 ≠ N + 1))
          have hcf : ∀ f ∈ T, c₀ f k.1 ≠ 0 ∧ ∀ i : Fin h, i ≠ k.1 → n k.1 ≤ n i → c₀ f i = 0 := by
            intro f hf; have hr := hck (eT.symm ⟨f, hf⟩); simp only [Equiv.apply_symm_apply] at hr
            exact ⟨hr.1, fun i hik hni ↦ hr.2 ⟨i, by by_contra hnot; have := hN_gt i hnot; omega⟩
              (fun h ↦ hik (congrArg Subtype.val h))⟩
          refine ⟨k, ?_, hcf⟩
          rw [prod_congr rfl fun f hf ↦ by
            rw [hπ_L₀, sum_eq_single k]
            · exact fun j _ hjk ↦ by
                rw [(hcf f hf).2 j.1 (fun h ↦ hjk (Subtype.ext h)) (hnk ▸ hN_le j.1 j.2), zero_smul]
            · exact fun habs ↦ (habs (mem_univ _)).elim, prod_smul, prod_const, hTcard]
        have hex_block : ∀ i : Fin h, i ∈ I_eq →
            ∃ T : Finset F, (T : Set F) ∉ P.toFaceLowerSet ∧ Disjoint T F_lt ∧ T.card = N + 1 ∧
              ∀ f ∈ T, c₀ f i ≠ 0 ∧ ∀ k : Fin h, k ≠ i → n i ≤ n k → c₀ f k = 0 := by
          intro i hi_eq; have hiI := (mem_filter.mp hi_eq).1; have hni := (mem_filter.mp hi_eq).2
          obtain ⟨p₁, hp₁_hom, hp₁_eq⟩ := mem_quasitoricHomogeneousSubmodule_iff.mp <|
            (he 1 (eAlg.symm (B₀.bottCohomologyGen ℚ i))).mp <| by
              change e (eAlg.symm (B₀.bottCohomologyGen ℚ i)) ∈ B₀.bottHomogeneousSubmodule ℚ 1
              have hEq : e (eAlg.symm (B₀.bottCohomologyGen ℚ i)) = B₀.bottCohomologyGen ℚ i :=
                eAlg.apply_symm_apply _
              rw [hEq]; exact B₀.bottCohomologyGen_mem_bottHomogeneousSubmodule_one ℚ i
          have hφ_p₁ : φ_lin p₁ = X i := hdeg1_inj (hφ_hom hp₁_hom) (isHomogeneous_X ℚ i) <| by
            rw [hφ_mk, hp₁_eq, eAlg.apply_symm_apply, ← bottCohomologyGen_def]
          have hp₁_pow : p₁ ^ (N + 1) ∈ quasitoricCohomologyIdeal P.toFaceLowerSet Λ ℚ := by
            rw [← quasitoricCohomologyMk_eq_zero_iff]; apply eAlg.injective
            rw [map_zero, ← hφ_mk, map_pow, hφ_p₁, map_pow, ← bottCohomologyGen_def, ← hni]
            exact trivialGeneralizedBottTower_bottCohomologyGen_pow_eq_zero ℚ n hn₀ i
          rw [quasitoricCohomologyIdeal_def, Submodule.mem_sup] at hp₁_pow
          obtain ⟨s, hs, l, hl, hsl⟩ := hp₁_pow
          have hXcomp : (X ⟨i, hiI⟩ : MvPolynomial I ℚ) ^ (N + 1) =
              ∑ m ∈ s.support, homogeneousComponent (N + 1)
                (π_I (φ_lin (monomial m (s.coeff m)))) := by
            have hXeq : (X ⟨i, hiI⟩ : MvPolynomial I ℚ) ^ (N + 1) = π_I (φ_lin s) := by
              have h1 := congrArg (fun q ↦ π_I (φ_lin q)) hsl
              rw [map_add, map_add, hφ_lin_ideal l hl, map_zero, add_zero, map_pow, hφ_p₁,
                map_pow] at h1; simpa [π_I, hiI] using h1.symm
            calc _ = homogeneousComponent (N + 1) ((X ⟨i, hiI⟩ : MvPolynomial I ℚ) ^ (N + 1)) := by
                      rw [homogeneousComponent_of_mem (by
                        simpa using (isHomogeneous_X ℚ (⟨i, hiI⟩ : I)).pow (N + 1))]; simp
              _ = homogeneousComponent (N + 1) (π_I (φ_lin s)) := by rw [hXeq]
              _ = _ := by conv_lhs => rw [s.as_sum]; rw [map_sum, map_sum, map_sum]
          obtain ⟨m, hm_supp, hm_ne⟩ : ∃ m ∈ s.support, (homogeneousComponent (N + 1)
              (π_I (φ_lin (monomial m (s.coeff m))))).coeff
              (Finsupp.single ⟨i, hiI⟩ (N + 1)) ≠ 0 := by
            have hcoeff1 := congrArg
              (fun p : MvPolynomial I ℚ ↦ p.coeff (Finsupp.single ⟨i, hiI⟩ (N + 1))) hXcomp
            rw [X_pow_eq_monomial, coeff_monomial, coeff_sum] at hcoeff1
            by_contra hall; push Not at hall; rw [sum_eq_zero hall] at hcoeff1; simp at hcoeff1
          have hTnf : (m.support : Set F) ∉ P.toFaceLowerSet :=
            (mem_stanleyReisnerIdeal_iff ℚ).mp hs m hm_supp
          have hmon_eval : π_I (φ_lin (monomial m (s.coeff m))) =
              s.coeff m • ∏ f ∈ m.support, π_I (L₀ f) ^ m f := by
            change π_I (aeval L₀ (monomial m (s.coeff m))) = _
            rw [aeval_monomial, map_mul, algebraMap_eq, C_eq_smul_one, map_smul, map_one,
              smul_mul_assoc, one_mul, Finsupp.prod, map_prod]
            exact congrArg (s.coeff m • ·) (prod_congr rfl fun f _ ↦ map_pow _ _ _)
          have hmon_hom : (π_I (φ_lin (monomial m (s.coeff m)))).IsHomogeneous
              (∑ f ∈ m.support, m f) := by
            rw [hmon_eval, Algebra.smul_def, algebraMap_eq]
            exact IsHomogeneous.C_mul (IsHomogeneous.prod m.support (fun f ↦ π_I (L₀ f) ^ m f)
              (fun f ↦ m f) fun f _ ↦ by
                have hpow := (hπ_L₀ f ▸ isHomogeneous_sum_smul_X (c₀ f ∘ Subtype.val)).pow (m f)
                simpa using hpow) _
          have hdeg_eq : ∑ f ∈ m.support, m f = N + 1 := by
            by_contra hne
            have h0 : homogeneousComponent (N + 1) (π_I (φ_lin (monomial m (s.coeff m)))) = 0 := by
              rw [homogeneousComponent_of_mem hmon_hom]; simp [Ne.symm hne]
            rw [h0] at hm_ne; simp at hm_ne
          have hdisj : Disjoint m.support F_lt := disjoint_left.mpr fun f hf hf_lt ↦ by
            have hprod0 : ∏ g ∈ m.support, π_I (L₀ g) ^ m g = 0 := prod_eq_zero hf
              (by rw [hπ_L₀_zero f hf_lt, zero_pow (Finsupp.mem_support_iff.mp hf)])
            rw [hmon_eval, hprod0, smul_zero, map_zero] at hm_ne; simp at hm_ne
          have hcard_eq : m.support.card = N + 1 := le_antisymm
            ((show m.support.card ≤ ∑ f ∈ m.support, m f by
                simpa using sum_le_sum fun f (hf : f ∈ m.support) ↦
                  Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hf)).trans_eq hdeg_eq)
            (hnf_card_ge m.support hTnf hdisj)
          have hmf1 : ∀ f ∈ m.support, m f = 1 := fun f hf ↦ by
            have h1 := Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hf); by_contra hne
            have hlt : ∑ _g ∈ m.support, 1 < ∑ g ∈ m.support, m g := sum_lt_sum
              (fun g hg ↦ Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hg))
              ⟨f, hf, by omega⟩
            simp [hcard_eq, hdeg_eq] at hlt
          obtain ⟨k, hk_prod, hk_c⟩ := hnf_collapse m.support hTnf hdisj hcard_eq
          have hki : k = ⟨i, hiI⟩ := by
            by_contra hne
            have hcomp : homogeneousComponent (N + 1) (π_I (φ_lin (monomial m (s.coeff m)))) =
                (s.coeff m * ∏ f ∈ m.support, c₀ f k.1) • (X k : MvPolynomial I ℚ) ^ (N + 1) := by
              rw [homogeneousComponent_of_mem hmon_hom, ite_eq_left hdeg_eq.symm, hmon_eval,
                prod_congr rfl (fun f hf ↦ by rw [hmf1 f hf, pow_one]), hk_prod, smul_smul]
            rw [hcomp, coeff_smul, X_pow_eq_monomial, coeff_monomial,
              ite_eq_right (finsupp_single_ne_of_ne (Nat.succ_ne_zero N) hne), smul_zero] at hm_ne
            exact hm_ne rfl
          subst hki; exact ⟨m.support, hTnf, hdisj, hcard_eq, hk_c⟩
        let S₁ : Fin h → Finset F := fun j ↦
          if hj : j ∈ I_eq then Classical.choose (hex_block j hj) else S₀ j
        have hS₁_eq : ∀ j ∈ I_eq, (S₁ j : Set F) ∉ P.toFaceLowerSet ∧
            Disjoint (S₁ j) F_lt ∧ (S₁ j).card = N + 1 ∧
              ∀ f ∈ S₁ j, c₀ f j ≠ 0 ∧ ∀ k : Fin h, k ≠ j → n j ≤ n k → c₀ f k = 0 :=
          fun j hj ↦ by simpa [S₁, hj] using Classical.choose_spec (hex_block j hj)
        have hS₁_old : ∀ j ∉ I, S₁ j = S₀ j := fun j hjI ↦ by
          simp [S₁, show j ∉ I_eq from fun h ↦ hjI (mem_filter.mp h).1]
        have hnotI' : ∀ j, j ∉ I' → j ∈ I_eq ∨ j ∉ I := fun j hj ↦
          if hjI : j ∈ I then Or.inl (mem_filter.mpr ⟨hjI, le_antisymm
            (not_lt.mp fun hlt ↦ hj (mem_filter.mpr ⟨hjI, hlt⟩)) (hN_le j hjI)⟩) else Or.inr hjI
        refine ih I'.card hI'_lt I' rfl hI'_ord S₁
          (fun j hj ↦ (hnotI' j hj).elim (fun h ↦ (hS₁_eq j h).1)
            (fun h ↦ hS₁_old j h ▸ hS₀_nf j h))
          (fun j hj ↦ (hnotI' j hj).elim (fun h ↦ (mem_filter.mp h).2 ▸ (hS₁_eq j h).2.2.1)
            (fun h ↦ hS₁_old j h ▸ hS₀_card j h))
          (fun j₁ hj₁ j₂ hj₂ hne ↦ by
            rcases hnotI' j₁ hj₁ with h1 | h1 <;> rcases hnotI' j₂ hj₂ with h2 | h2
            · exact disjoint_left.mpr fun f hf1 hf2 ↦ ((hS₁_eq j₁ h1).2.2.2 f hf1).1
                (((hS₁_eq j₂ h2).2.2.2 f hf2).2 j₁ hne
                  (by rw [(mem_filter.mp h1).2, (mem_filter.mp h2).2]))
            · rw [hS₁_old j₂ h2]; exact (hS₁_eq j₁ h1).2.1.mono_right (fun f hf ↦ mem_biUnion.mpr
                ⟨j₂, mem_sdiff.mpr ⟨mem_univ _, h2⟩, hf⟩)
            · rw [hS₁_old j₁ h1]; exact ((hS₁_eq j₂ h2).2.1.mono_right (fun f hf ↦ mem_biUnion.mpr
                ⟨j₁, mem_sdiff.mpr ⟨mem_univ _, h1⟩, hf⟩)).symm
            · rw [hS₁_old j₁ h1, hS₁_old j₂ h2]; exact hS₀_disj j₁ h1 j₂ h2 hne)
          (fun j hj f hf ↦ (hnotI' j hj).elim (fun h ↦ (hS₁_eq j h).2.2.2 f hf)
            (fun h ↦ hS₀_c j h f (hS₁_old j h ▸ hf)))
      · rw [not_nonempty_iff_eq_empty] at hI; subst hI
        exact ⟨S₀, fun i ↦ hS₀_nf i (notMem_empty i), fun i ↦ hS₀_card i (notMem_empty i),
          fun i₁ i₂ hne ↦ hS₀_disj i₁ (notMem_empty i₁) i₂ (notMem_empty i₂) hne,
          fun i ↦ hS₀_c i (notMem_empty i)⟩
  obtain ⟨S, hS_nf, hS_card, hS_disj, hS_c⟩ :=
    hind (univ : Finset (Fin h)).card univ rfl (fun _ _ _ hj ↦ (hj (mem_univ _)).elim) (fun _ ↦ ∅)
      (fun _ hj ↦ (hj (mem_univ _)).elim) (fun _ hj ↦ (hj (mem_univ _)).elim)
      (fun _ hj _ _ _ ↦ (hj (mem_univ _)).elim) (fun _ hj _ _ ↦ (hj (mem_univ _)).elim)
  exact ⟨hFcard, fun j ↦ by simpa [φ_lin, aeval_charLinearForm, L₀, c₀, B₀] using hφ_lin_zero j,
    S, hS_nf, hS_card, hS_disj, hS_c⟩

private lemma prodSimplex_nerve_of_nonFace_blocks {F : Type*} [Fintype F] {d h : ℕ}
    {P : GeomHPolytope F d} (hP : P.IsCompactSimpleHPolytope)
    {n : Fin h → ℕ} (hFcard : Fintype.card F = d + h) {S : Fin h → Finset F}
    (hS_nf : ∀ i : Fin h, (S i : Set F) ∉ P.toFaceLowerSet)
    (hS_card : ∀ i : Fin h, (S i).card = n i + 1)
    (hS_disj : ∀ i₁ i₂ : Fin h, i₁ ≠ i₂ → Disjoint (S i₁) (S i₂)) :
    d = ∑ i : Fin h, n i ∧ (∀ f : F, ∃! i : Fin h, f ∈ S i) ∧
    (∀ w ∈ P.vertices, ∀ i : Fin h, ∃! f : F, f ∈ S i ∧ f ∉ P.activeFacets w) ∧
    (∀ τ : Finset F, τ ∈ P.geomNerve ↔ ∀ i : Fin h, ¬ S i ⊆ τ) := by
  classical
  have hvertex_sdiff : ∀ {w : Fin d → ℝ}, w ∈ P.vertices →
      (∀ i : Fin h, (S i \ P.activeFacets w).card = 1) ∧
      univ \ P.activeFacets w = univ.biUnion fun i ↦ S i \ P.activeFacets w := by
    intro w hw; set τ : Finset F := P.activeFacets w
    have hτ : τ ∈ P.geomNerve := activeFacets_mem_geomNerve hw
    have hge1 : ∀ i : Fin h, 1 ≤ (S i \ τ).card := fun i ↦ card_pos.mpr <| by
      by_contra hempty; rw [not_nonempty_iff_eq_empty, sdiff_eq_empty_iff_subset] at hempty
      exact hS_nf i (P.toFaceLowerSet.lower (coe_subset.mpr hempty)
        (coe_mem_toFaceLowerSet_iff.mpr hτ))
    have hdisj' : ∀ i₁ ∈ (univ : Finset (Fin h)), ∀ i₂ ∈ (univ : Finset (Fin h)),
        i₁ ≠ i₂ → Disjoint (S i₁ \ τ) (S i₂ \ τ) := fun i₁ _ i₂ _ hne ↦
      (hS_disj i₁ i₂ hne).mono sdiff_subset sdiff_subset
    have hsub : (univ.biUnion fun i : Fin h ↦ S i \ τ) ⊆ univ \ τ := fun f hf ↦ by
      obtain ⟨i, _, hfi⟩ := mem_biUnion.mp hf
      exact mem_sdiff.mpr ⟨mem_univ f, (mem_sdiff.mp hfi).2⟩
    have hsdiff_card : (univ \ τ).card = h := by
      have hsum := card_sdiff_add_card_eq_card (subset_univ τ)
      have hτcard : τ.card = d := (mem_vertices_iff.mp hw).2; simp only [card_univ] at hsum; omega
    have hsum_le : ∑ i : Fin h, (S i \ τ).card ≤ h :=
      (card_biUnion hdisj').symm.trans_le ((card_le_card hsub).trans_eq hsdiff_card)
    have hcard1 : ∀ i : Fin h, (S i \ τ).card = 1 := fun i ↦ by
      by_contra hne
      have hlt : ∑ _j : Fin h, 1 < ∑ j : Fin h, (S j \ τ).card := sum_lt_sum (fun j _ ↦ hge1 j)
        ⟨i, mem_univ i, lt_of_le_of_ne (hge1 i) (Ne.symm hne)⟩
      simp at hlt; omega
    refine ⟨hcard1, (eq_of_subset_of_card_le hsub ?_).symm⟩
    rw [card_biUnion hdisj']; simp [hcard1, hsdiff_card]
  have hpart : ∀ f : F, ∃! i : Fin h, f ∈ S i := fun f ↦ by
    obtain ⟨w, hw, hfw⟩ := hP.exists_vertex_notMem f
    obtain ⟨i, _, hfi⟩ := mem_biUnion.mp <| (hvertex_sdiff hw).2 ▸ mem_sdiff.mpr ⟨mem_univ f, hfw⟩
    exact ⟨i, (mem_sdiff.mp hfi).1, fun j hfj ↦ by
      by_contra hne; exact disjoint_left.mp (hS_disj j i hne) hfj (mem_sdiff.mp hfi).1⟩
  have hd_eq : d = ∑ i : Fin h, n i := by
    have hcard_bi : Fintype.card F = ∑ i : Fin h, (S i).card := by
      rw [← card_univ, show (univ : Finset F) = univ.biUnion S by
        ext f; simp only [mem_univ, mem_biUnion, true_and, true_iff]; exact (hpart f).exists,
        card_biUnion fun i₁ _ i₂ _ hne ↦ hS_disj i₁ i₂ hne]
    simp_rw [hS_card, sum_add_distrib, sum_const, card_univ, Fintype.card_fin, smul_eq_mul,
      mul_one] at hcard_bi; omega
  have hex_vertex_choice : ∀ (miss : ∀ i : Fin h, {f : F // f ∈ S i}),
      ∃ w ∈ P.vertices, P.activeFacets w = univ \ univ.image (fun i ↦ (miss i).1) := by
    obtain ⟨w₀, hw₀⟩ := hP.vertices_nonempty
    have hex_m₀ : ∀ i : Fin h, ∃ f : {f : F // f ∈ S i}, S i \ P.activeFacets w₀ = {f.1} := by
      intro i; obtain ⟨f, hf⟩ := card_eq_one.mp ((hvertex_sdiff hw₀).1 i)
      exact ⟨⟨f, (mem_sdiff.mp (hf ▸ mem_singleton_self f)).1⟩, hf⟩
    choose miss₀ hmiss₀ using hex_m₀
    have hw₀_eq : P.activeFacets w₀ = univ \ univ.image (fun i ↦ (miss₀ i).1) := by
      have hsdiff_eq : univ \ P.activeFacets w₀ = univ.image (fun i ↦ (miss₀ i).1) := by
        rw [(hvertex_sdiff hw₀).2]
        ext f; simp only [mem_biUnion, mem_univ, true_and, mem_image, hmiss₀, mem_singleton]
        exact ⟨fun ⟨i, hi⟩ ↦ ⟨i, hi.symm⟩, fun ⟨i, hi⟩ ↦ ⟨i, hi.symm⟩⟩
      ext f; by_cases hf : f ∈ P.activeFacets w₀ <;> simp [hf, ← hsdiff_eq]
    have hind_miss : ∀ (k : ℕ) (miss : ∀ i : Fin h, {f : F // f ∈ S i}),
        (univ.filter fun i : Fin h ↦ miss i ≠ miss₀ i).card = k →
        ∃ w ∈ P.vertices, P.activeFacets w = univ \ univ.image (fun i ↦ (miss i).1) := by
      intro k; induction k with
      | zero =>
        intro miss hk; have heq : miss = miss₀ := funext fun i ↦ by
          by_contra hne
          exact notMem_empty i (card_eq_zero.mp hk ▸ mem_filter.mpr ⟨mem_univ i, hne⟩)
        subst heq; exact ⟨w₀, hw₀, hw₀_eq⟩
      | succ k ih =>
        intro miss hk
        obtain ⟨i₀, hi₀⟩ := card_pos.mp
          (by omega : 0 < (univ.filter fun i ↦ miss i ≠ miss₀ i).card)
        have hi₀_ne : miss i₀ ≠ miss₀ i₀ := (mem_filter.mp hi₀).2
        let miss' : ∀ i : Fin h, {f : F // f ∈ S i} := fun i ↦
          if hEq : i = i₀ then hEq ▸ miss₀ i₀ else miss i
        have hcard' : (univ.filter fun i : Fin h ↦ miss' i ≠ miss₀ i).card = k := by
          have hfilt : (univ.filter fun i : Fin h ↦ miss' i ≠ miss₀ i) =
              (univ.filter fun i : Fin h ↦ miss i ≠ miss₀ i).erase i₀ := by
            ext i; by_cases hEq : i = i₀
            · subst hEq; simp [miss']
            · simp [miss', hEq]
          rw [hfilt, card_erase_of_mem hi₀, hk]; omega
        obtain ⟨w, hw, hw_act⟩ := ih miss' hcard'
        have hmiss_in_w : (miss i₀).1 ∈ P.activeFacets w := by
          rw [hw_act, mem_sdiff]; refine ⟨mem_univ _, fun hmem ↦ ?_⟩
          obtain ⟨j, _, hj⟩ := mem_image.mp hmem; by_cases hji : j = i₀
          · subst hji; simp only [miss', ↓reduceDIte] at hj; exact hi₀_ne (Subtype.ext hj.symm)
          · exact disjoint_left.mp (hS_disj j i₀ hji) (miss' j).2 (hj ▸ (miss i₀).2)
        obtain ⟨w', hw', f', hf'w, hw'_act⟩ := hP.exists_ridge_exchange hw hmiss_in_w
        obtain ⟨j, _, rfl⟩ := mem_image.mp (show f' ∈ univ.image (fun i ↦ (miss' i).1) by
          by_contra hnot; exact hf'w (hw_act ▸ mem_sdiff.mpr ⟨mem_univ _, hnot⟩))
        have hji₀ : j = i₀ := by
          by_contra hne
          have hsub : S j ⊆ P.activeFacets w' := fun g hg ↦ by
            rw [hw'_act]; by_cases hgm : g = (miss' j).1
            · exact hgm ▸ mem_insert_self _ _
            · refine mem_insert_of_mem (mem_erase.mpr ⟨fun heq ↦
                disjoint_left.mp (hS_disj j i₀ hne) hg (heq ▸ (miss i₀).2), ?_⟩)
              rw [hw_act, mem_sdiff]; refine ⟨mem_univ g, fun hmem ↦ ?_⟩
              obtain ⟨m, _, hm⟩ := mem_image.mp hmem; by_cases hmj : m = j
              · subst hmj; exact hgm hm.symm
              · exact disjoint_left.mp (hS_disj m j hmj) (miss' m).2 (hm ▸ hg)
          exact hS_nf j (P.toFaceLowerSet.lower (coe_subset.mpr hsub)
            (coe_mem_toFaceLowerSet_iff.mpr (activeFacets_mem_geomNerve hw')))
        rw [hji₀] at hw'_act; refine ⟨w', hw', ?_⟩; rw [hw'_act, hw_act]; ext f
        simp only [mem_insert, mem_erase, mem_sdiff, mem_univ, true_and, mem_image]; constructor
        · rintro (rfl | ⟨hne_i₀, hnot_miss'⟩)
          · rintro ⟨m, hm⟩; by_cases hmi : m = i₀
            · subst hmi; simp only [miss', ↓reduceDIte] at hm; exact hi₀_ne (Subtype.ext hm)
            · exact disjoint_left.mp (hS_disj m i₀ hmi) (miss m).2 (hm ▸ (miss' i₀).2)
          · rintro ⟨m, hm⟩; by_cases hmi : m = i₀
            · subst hmi; exact hne_i₀ hm.symm
            · exact hnot_miss' ⟨m, by simpa [miss', hmi] using hm⟩
        · intro hnot_miss; by_cases hf0 : f = (miss' i₀).1
          · exact Or.inl hf0
          · refine Or.inr ⟨fun heq ↦ hnot_miss ⟨i₀, heq.symm⟩, fun ⟨m, hm⟩ ↦ ?_⟩
            by_cases hmi : m = i₀
            · subst hmi; exact hf0 hm.symm
            · exact hnot_miss ⟨m, by simpa [miss', hmi] using hm⟩
    exact fun miss ↦ hind_miss _ miss rfl
  refine ⟨hd_eq, hpart, fun w hw i ↦ by
      obtain ⟨f, hf⟩ := card_eq_one.mp ((hvertex_sdiff hw).1 i)
      exact ⟨f, mem_sdiff.mp (hf ▸ mem_singleton_self f), fun g ⟨hgS, hgτ⟩ ↦
        mem_singleton.mp (hf ▸ mem_sdiff.mpr ⟨hgS, hgτ⟩)⟩,
    fun τ ↦ ⟨fun hτ i hsub ↦ hS_nf i (P.toFaceLowerSet.lower (coe_subset.mpr hsub)
      (coe_mem_toFaceLowerSet_iff.mpr hτ)), fun hnot ↦ ?_⟩⟩
  have hex_miss : ∀ i : Fin h, ∃ f : {f : F // f ∈ S i}, f.1 ∉ τ := fun i ↦ by
    by_contra hall; push Not at hall; exact hnot i fun f hf ↦ hall ⟨f, hf⟩
  choose miss hmiss_not using hex_miss; obtain ⟨w, hw, hw_act⟩ := hex_vertex_choice miss
  have hsub : τ ⊆ P.activeFacets w := fun f hf ↦ by
    rw [hw_act, mem_sdiff]; refine ⟨mem_univ f, fun hmem ↦ ?_⟩
    obtain ⟨i, _, hi⟩ := mem_image.mp hmem; exact hmiss_not i (hi ▸ hf)
  exact mem_geomNerve_iff.mpr ⟨w, P.faceSet_anti hsub
    ((subset_activeFacets_iff_mem_faceSet (mem_vertices_iff.mp hw).1).mp Subset.rfl)⟩

/-- **Generalized Bott-tower rigidity for rational products of $\mathbb{C}P^{n_i}$ ($n_i > 1$)**:
if a compact simple $d$-dimensional $H$-polytope `P` with unimodular characteristic map `Λ` has
rational quasitoric cohomology ring graded-isomorphic to
$H^*(\prod_{i=0}^{h-1} \mathbb{C}P^{n_i}; \mathbb{Q})$ with all $n_i > 1$, then
$d = \sum_{i=0}^{h-1} n_i$ and `(P, Λ)` is equivalent to `(prodSimplex B.fiberDim, B.bottCharMap)`
for a $\mathbb{Q}$-trivial generalized Bott tower `B` with `B.fiberDim = n ∘ σ`. -/
theorem exists_bottTower_of_ratCohomologyEquiv
    {F : Type*} [Fintype F] {d h : ℕ}
    {P : GeomHPolytope F d} (hP : P.IsCompactSimpleHPolytope)
    {Λ : (F → ℤ) →ₗ[ℤ] (Fin d → ℤ)} (hΛ : Λ.IsUnimodularlySplit P.toFaceLowerSet)
    {n : Fin h → ℕ} (hn : ∀ i : Fin h, 1 < n i)
    (e : QuasitoricCohomologyRing P.toFaceLowerSet Λ ℚ ≃+*
      (trivialGeneralizedBottTower n (fun i ↦ Nat.zero_lt_of_lt (hn i))).BottCohomologyRing ℚ)
    (he : IsGradedRingEquiv
      (fun k ↦ (quasitoricHomogeneousSubmodule P.toFaceLowerSet Λ ℚ k : Set _))
      (fun k ↦ ((trivialGeneralizedBottTower n
        (fun i ↦ Nat.zero_lt_of_lt (hn i))).bottHomogeneousSubmodule ℚ k : Set _)) e) :
    d = ∑ i : Fin h, n i ∧
    ∃ (σ : Equiv.Perm (Fin h)) (B : GeneralizedBottTower h) (_hfd : B.fiberDim = n ∘ σ)
      (φ : F ≃ Σ i : Fin h, Fin (B.fiberDim i + 1))
      (A : (Fin d → ℤ) ≃ₗ[ℤ] ((Σ i : Fin h, Fin (B.fiberDim i)) → ℤ)) (ε : F → ℤˣ),
      B.IsQTrivial ∧
      (∀ S : Set F, S ∈ P.toFaceLowerSet ↔ φ '' S ∈ prodSimplexLowerSet B.fiberDim) ∧
      (∀ f : F, A (Λ (Pi.classicalSingle f 1)) =
        (ε f : ℤ) • B.bottCharMap (Pi.classicalSingle (φ f) 1)) := by
  classical
  let hn₀ : ∀ i : Fin h, 0 < n i := fun i ↦ Nat.zero_lt_of_lt (hn i)
  let B₀ := trivialGeneralizedBottTower n hn₀
  let c₀ : F → Fin h → ℚ := fun f i ↦
    B₀.h2Coord ℚ i (e (quasitoricCohomologyVar P.toFaceLowerSet Λ ℚ f))
  obtain ⟨hFcard, hlin_sum, S, hS_nf, hS_card, hS_disj, hS_c⟩ :=
    exists_nonFace_blocks hP hΛ hn e he
  obtain ⟨hd, hpart, huniq_v, hnerve⟩ :=
    prodSimplex_nerve_of_nonFace_blocks hP hFcard hS_nf hS_card hS_disj
  let σ : Equiv.Perm (Fin h) := Tuple.sort n; have hmono : Monotone (n ∘ σ) := Tuple.monotone_sort n
  obtain ⟨w₀, hw₀⟩ := hP.vertices_nonempty; set τ₀ : Finset F := P.activeFacets w₀
  have hw₀card : τ₀.card = d := (mem_vertices_iff.mp hw₀).2
  have hτ₀_nerve : τ₀ ∈ P.geomNerve := activeFacets_mem_geomNerve hw₀
  choose lastF hlast_spec hlast_uniq using fun i : Fin h ↦ huniq_v w₀ hw₀ (σ i)
  have hlast_mem : ∀ i : Fin h, lastF i ∈ S (σ i) := fun i ↦ (hlast_spec i).1
  have hlast_notτ : ∀ i : Fin h, lastF i ∉ τ₀ := fun i ↦ (hlast_spec i).2
  let coordEquiv : ∀ i : Fin h, Fin (n (σ i)) ≃ ((S (σ i)).erase (lastF i)) := fun i ↦
    Fintype.equivOfCardEq (by
      rw [Fintype.card_coe, card_erase_of_mem (hlast_mem i), hS_card (σ i), Fintype.card_fin]
      omega)
  let coordF : ∀ (i : Fin h), Fin (n (σ i)) → F := fun i r ↦ (coordEquiv i r).1
  have hcoord_mem_S : ∀ i r, coordF i r ∈ S (σ i) := fun i r ↦ mem_of_mem_erase (coordEquiv i r).2
  have hcoord_ne_last : ∀ i r, coordF i r ≠ lastF i := fun i r ↦ (mem_erase.mp (coordEquiv i r).2).1
  have hcoord_mem_τ : ∀ i r, coordF i r ∈ τ₀ := fun i r ↦ by
    by_contra hnot; exact hcoord_ne_last i r (hlast_uniq i _ ⟨hcoord_mem_S i r, hnot⟩)
  let eτ : τ₀ ≃ Σ i : Fin h, Fin (n (σ i)) :=
    (Equiv.ofBijective (fun q : Σ i : Fin h, Fin (n (σ i)) ↦
        (⟨coordF q.1 q.2, hcoord_mem_τ q.1 q.2⟩ : τ₀))
      ⟨fun ⟨i₁, r₁⟩ ⟨i₂, r₂⟩ heq ↦ by
          have hval : coordF i₁ r₁ = coordF i₂ r₂ := congrArg Subtype.val heq
          have hi : i₁ = i₂ :=
            σ.injective ((hpart _).unique (hcoord_mem_S i₁ r₁) (hval ▸ hcoord_mem_S i₂ r₂))
          subst hi; exact congrArg (Sigma.mk i₁) ((coordEquiv i₁).injective (Subtype.ext hval)),
       fun ⟨f, hfτ⟩ ↦ by
          obtain ⟨j, hfj⟩ := (hpart f).exists; let i := σ.symm j
          have hfi : f ∈ (S (σ i)).erase (lastF i) :=
            mem_erase.mpr ⟨fun h ↦ hlast_notτ i (h ▸ hfτ), by simpa [i] using hfj⟩
          exact ⟨⟨i, (coordEquiv i).symm ⟨f, hfi⟩⟩, Subtype.ext (by simp [coordF])⟩⟩).symm
  let A₀ : (Fin d → ℤ) ≃ₗ[ℤ] ((Σ i : Fin h, Fin (n (σ i))) → ℤ) :=
    (vertexFaceEquiv hΛ hτ₀_nerve hw₀card).symm.trans (LinearEquiv.funCongrLeft ℤ ℤ eτ.symm)
  have hA₀_coord : ∀ (i : Fin h) (r : Fin (n (σ i))),
      A₀ (Λ (Pi.classicalSingle (coordF i r) 1)) = Pi.classicalSingle ⟨i, r⟩ 1 := fun i r ↦ by
    have hL : Λ (Pi.classicalSingle (coordF i r) 1) =
        vertexFaceEquiv hΛ hτ₀_nerve hw₀card
          (Pi.classicalSingle ⟨coordF i r, hcoord_mem_τ i r⟩ 1) := by
      rw [vertexFaceEquiv_apply, LinearMap.faceRestrict_classicalSingle]
    ext q; simp only [A₀, LinearEquiv.trans_apply, hL, LinearEquiv.symm_apply_apply,
      LinearEquiv.funCongrLeft_apply]
    change Pi.classicalSingle (eτ.symm ⟨i, r⟩) (1 : ℤ) (eτ.symm q) =
      Pi.classicalSingle (⟨i, r⟩ : Σ i : Fin h, Fin (n (σ i))) (1 : ℤ) q
    by_cases hq : q = ⟨i, r⟩
    · subst hq; rw [Pi.classicalSingle_eq_same, Pi.classicalSingle_eq_same]
    · rw [Pi.classicalSingle_eq_of_ne (eτ.symm.injective.ne hq), Pi.classicalSingle_eq_of_ne hq]
  let v : ∀ (i : Fin h), Fin (n (σ i)) → Fin h → ℤ := fun i r k ↦
    A₀ (Λ (Pi.classicalSingle (lastF k) 1)) ⟨i, r⟩
  have hrel_coord : ∀ (i : Fin h) (r : Fin (n (σ i))) (m : Fin h),
      c₀ (coordF i r) m + ∑ k : Fin h, (v i r k : ℚ) * c₀ (lastF k) m = 0 := fun i r m ↦ by
    have hlin_m : ∀ j : Fin d, ∑ f : F, (Λ (Pi.classicalSingle f 1) j : ℚ) * c₀ f m = 0 := by
      intro j; have hcoeff := congrArg (fun p : MvPolynomial (Fin h) ℚ ↦
        p.coeff (Finsupp.single m 1)) (hlin_sum j)
      rw [coeff_sum] at hcoeff
      simpa [coeff_smul, coeff_single_one_sum_smul_X, smul_eq_mul] using hcoeff
    have hsum_F : ∑ f : F, (A₀ (Λ (Pi.classicalSingle f 1)) ⟨i, r⟩ : ℚ) * c₀ f m = 0 := by
      have h0 : ∑ j : Fin d, (A₀ (Pi.classicalSingle j 1) ⟨i, r⟩ : ℚ) *
          (∑ f : F, (Λ (Pi.classicalSingle f 1) j : ℚ) * c₀ f m) = 0 :=
        sum_eq_zero fun j _ ↦ by rw [hlin_m j, mul_zero]
      rw [← h0]; simp_rw [mul_sum]; rw [sum_comm]; refine sum_congr rfl fun f _ ↦ ?_
      rw [linearEquiv_comp_apply_eq_sum A₀ Λ f ⟨i, r⟩, Int.cast_sum, sum_mul]
      exact sum_congr rfl fun j _ ↦ by rw [Int.cast_mul]; ring
    rw [← union_sdiff_of_subset (subset_univ τ₀), sum_union disjoint_sdiff] at hsum_F
    have hτsum : ∑ f ∈ τ₀, (A₀ (Λ (Pi.classicalSingle f 1)) ⟨i, r⟩ : ℚ) * c₀ f m =
        c₀ (coordF i r) m := by
      rw [← sum_coe_sort τ₀, ← Equiv.sum_comp eτ.symm, sum_eq_single ⟨i, r⟩]
      · change (A₀ (Λ (Pi.classicalSingle (coordF i r) 1)) ⟨i, r⟩ : ℚ) * c₀ (coordF i r) m = _
        rw [hA₀_coord, Pi.classicalSingle_eq_same, Int.cast_one, one_mul]
      · rintro ⟨i', r'⟩ _ hne
        change (A₀ (Λ (Pi.classicalSingle (coordF i' r') 1)) ⟨i, r⟩ : ℚ) * c₀ (coordF i' r') m = 0
        rw [hA₀_coord, Pi.classicalSingle_eq_of_ne (Ne.symm hne), Int.cast_zero, zero_mul]
      · exact fun h ↦ (h (mem_univ _)).elim
    have hcsum : ∑ f ∈ univ \ τ₀, (A₀ (Λ (Pi.classicalSingle f 1)) ⟨i, r⟩ : ℚ) * c₀ f m =
        ∑ k : Fin h, (v i r k : ℚ) * c₀ (lastF k) m := by
      symm; refine sum_bij (fun k _ ↦ lastF k) (fun k _ ↦ mem_sdiff.mpr ⟨mem_univ _, hlast_notτ k⟩)
        (fun k₁ _ k₂ _ heq ↦ by
          by_contra hne; exact disjoint_left.mp
            (hS_disj (σ k₁) (σ k₂) (σ.injective.ne hne)) (hlast_mem k₁) (heq ▸ hlast_mem k₂))
        (fun f hf ↦ by
          obtain ⟨j, hj⟩ := (hpart f).exists
          exact ⟨σ.symm j, mem_univ _,
            (hlast_uniq (σ.symm j) f ⟨by simpa using hj, (mem_sdiff.mp hf).2⟩).symm⟩)
        (fun _ _ ↦ rfl)
    rwa [hτsum, hcsum] at hsum_F
  have hv_upper : ∀ (i : Fin h) (r : Fin (n (σ i))) (k : Fin h), i < k → v i r k = 0 := by
    intro i r
    have hind_k : ∀ (t : ℕ) (k : Fin h), h - 1 - k.1 = t → i < k → v i r k = 0 := by
      intro t; induction t using Nat.strong_induction_on with | ind t iht =>
        intro k hkt hik; have hrel := hrel_coord i r (σ k)
        have hci : c₀ (coordF i r) (σ k) = 0 := (hS_c (σ i) (coordF i r) (hcoord_mem_S i r)).2
          (σ k) (σ.injective.ne hik.ne') (hmono hik.le)
        rw [hci, zero_add, sum_eq_single k] at hrel
        · exact Int.cast_eq_zero.mp ((mul_eq_zero.mp hrel).resolve_right
            (hS_c (σ k) (lastF k) (hlast_mem k)).1)
        · intro k' _ hk'k; rcases lt_or_gt_of_ne hk'k with hlt | hgt
          · have hc0 : c₀ (lastF k') (σ k) = 0 := (hS_c (σ k') (lastF k') (hlast_mem k')).2
              (σ k) (σ.injective.ne hlt.ne') (hmono hlt.le)
            rw [hc0, mul_zero]
          · rw [iht (h - 1 - k'.1) (by omega) k' rfl (hik.trans hgt), Int.cast_zero, zero_mul]
        · exact fun h ↦ (h (mem_univ _)).elim
    exact fun k hik ↦ hind_k (h - 1 - k.1) k rfl hik
  have hv_unit : ∀ (i : Fin h) (r : Fin (n (σ i))), IsUnit (v i r i) := fun i r ↦ by
    let τ₁ : Finset F := insert (lastF i) (τ₀.erase (coordF i r))
    have hτ₁_nerve : τ₁ ∈ P.geomNerve := (hnerve τ₁).mpr fun j hsub ↦ by
      by_cases hji : j = σ i
      · subst hji; rcases mem_insert.mp (hsub (hcoord_mem_S i r)) with heq | her
        · exact hcoord_ne_last i r heq
        · exact (mem_erase.mp her).1 rfl
      · have hlj : lastF (σ.symm j) ∈ S j := by simpa using hlast_mem (σ.symm j)
        rcases mem_insert.mp (hsub hlj) with heq | her
        · exact disjoint_left.mp (hS_disj j (σ i) hji) hlj (heq ▸ hlast_mem i)
        · exact hlast_notτ (σ.symm j) (mem_of_mem_erase her)
    have hτ₁_card : τ₁.card = d := by
      rw [card_insert_of_notMem (fun h ↦ hlast_notτ i (mem_of_mem_erase h)),
        card_erase_of_mem (hcoord_mem_τ i r), hw₀card]
      have : 0 < τ₀.card := card_pos.mpr ⟨coordF i r, hcoord_mem_τ i r⟩; omega
    obtain ⟨u, hu⟩ := (LinearMap.bijective_faceRestrict_of_exists_leftInverse
      (Fintype.equivOfCardEq (by
        rw [Fintype.card_coe, hτ₁_card, ← hw₀card, ← Fintype.card_coe τ₀]
        exact Fintype.card_congr eτ))
      (((LinearMap.isUnimodularlySplit_comp_equiv_iff A₀ Λ P.toFaceLowerSet).mpr hΛ)
        τ₁ (coe_mem_toFaceLowerSet_iff.mpr hτ₁_nerve))).2 (Pi.classicalSingle ⟨i, r⟩ 1)
    have hu_at := congrFun hu ⟨i, r⟩
    rw [LinearMap.faceRestrict_apply_eq_sum, Finset.sum_apply, Pi.classicalSingle_eq_same,
      sum_eq_single (⟨lastF i, mem_insert_self _ _⟩ : τ₁)] at hu_at
    · simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, Pi.smul_apply, smul_eq_mul] at hu_at
      exact IsUnit.of_mul_eq_one_right (u ⟨lastF i, mem_insert_self _ _⟩) hu_at
    · intro a _ ha_ne
      have ha_er := (mem_insert.mp a.2).resolve_left fun h ↦ ha_ne (Subtype.ext h)
      have ha_τ := mem_of_mem_erase ha_er; let q := eτ ⟨a.1, ha_τ⟩
      have ha_eq : a.1 = coordF q.1 q.2 :=
        (congrArg Subtype.val (eτ.symm_apply_apply ⟨a.1, ha_τ⟩)).symm
      have hq_ne : q ≠ ⟨i, r⟩ := fun h ↦ (mem_erase.mp ha_er).1 (ha_eq.trans (by rw [h]))
      simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, Pi.smul_apply, smul_eq_mul]
      rw [ha_eq, hA₀_coord, Pi.classicalSingle_eq_of_ne (Ne.symm hq_ne), mul_zero]
    · exact fun h ↦ (h (mem_univ _)).elim
  let u_diag : ∀ (i : Fin h), Fin (n (σ i)) → ℤˣ := fun i r ↦ -(hv_unit i r).unit
  have hu_diag_mul : ∀ (i : Fin h) (r : Fin (n (σ i))), (u_diag i r : ℤ) * v i r i = -1 :=
    fun i r ↦ by
      have hsq : v i r i * v i r i = 1 := by
        rcases Int.isUnit_iff.mp (hv_unit i r) with h1 | h1 <;> simp [h1]
      change (-(IsUnit.unit (hv_unit i r) : ℤ)) * v i r i = -1; rw [IsUnit.unit_spec, neg_mul, hsq]
  let B : GeneralizedBottTower h :=
    { fiberDim := n ∘ σ, fiberDim_pos := fun i ↦ hn₀ (σ i)
      exponent := fun i r k ↦ if i ≤ k then 0 else -((u_diag i r : ℤ) * v i r k)
      exponent_eq_zero_of_ge := fun i r k hik ↦ by simp [hik] }
  let A : (Fin d → ℤ) ≃ₗ[ℤ] ((Σ i : Fin h, Fin (B.fiberDim i)) → ℤ) :=
    A₀.trans (TopologicalSpace.signDiag fun q ↦ u_diag q.1 q.2)
  let φ_inv : (Σ i : Fin h, Fin (B.fiberDim i + 1)) → F :=
    fun p ↦ Fin.lastCases (lastF p.1) (fun r ↦ coordF p.1 r) p.2
  have hφ_inv_mem : ∀ p : Σ i : Fin h, Fin (B.fiberDim i + 1), φ_inv p ∈ S (σ p.1) := by
    rintro ⟨i, r⟩; cases r using Fin.lastCases with
    | last => simpa [φ_inv] using hlast_mem i
    | cast j => simpa [φ_inv] using hcoord_mem_S i j
  let φ : F ≃ Σ i : Fin h, Fin (B.fiberDim i + 1) :=
    (Equiv.ofBijective φ_inv ⟨fun ⟨i₁, r₁⟩ ⟨i₂, r₂⟩ heq ↦ by
        have hi : i₁ = i₂ :=
          σ.injective ((hpart _).unique (hφ_inv_mem ⟨i₁, r₁⟩) (heq ▸ hφ_inv_mem ⟨i₂, r₂⟩))
        subst hi; refine congrArg (Sigma.mk i₁) ?_
        cases r₁ using Fin.lastCases with
        | last =>
          cases r₂ using Fin.lastCases with
          | last => rfl
          | cast j₂ => exact (hcoord_ne_last i₁ j₂ (by simpa [φ_inv] using heq.symm)).elim
        | cast j₁ =>
          cases r₂ using Fin.lastCases with
          | last => exact (hcoord_ne_last i₁ j₁ (by simpa [φ_inv] using heq)).elim
          | cast j₂ =>
            have heq' : coordF i₁ j₁ = coordF i₁ j₂ := by simpa [φ_inv] using heq
            exact congrArg Fin.castSucc ((coordEquiv i₁).injective (Subtype.ext heq')),
      fun f ↦ by
        obtain ⟨j, hfj⟩ := (hpart f).exists; let i := σ.symm j
        have hmemS : f ∈ S (σ i) := by simpa [i] using hfj
        by_cases hf : f = lastF i
        · exact ⟨⟨i, Fin.last (B.fiberDim i)⟩, by simpa [φ_inv] using hf.symm⟩
        · exact ⟨⟨i, ((coordEquiv i).symm ⟨f, mem_erase.mpr ⟨hf, hmemS⟩⟩).castSucc⟩,
            by simp [φ_inv, coordF]⟩⟩).symm
  have hφ_mem : ∀ (i : Fin h) (f : F), f ∈ S (σ i) ↔ (φ f).1 = i := fun i f ↦ by
    obtain ⟨p, rfl⟩ := φ.symm.surjective f; rw [Equiv.apply_symm_apply]
    exact ⟨fun hf ↦ σ.injective ((hpart _).unique (hφ_inv_mem p) hf), fun h ↦ h ▸ hφ_inv_mem p⟩
  have hF_equiv : ∀ T : Set F, T ∈ P.toFaceLowerSet ↔ φ '' T ∈ prodSimplexLowerSet B.fiberDim :=
    fun T ↦ by
      obtain ⟨τ, rfl⟩ : ∃ τ : Finset F, (τ : Set F) = T :=
        ⟨(Set.toFinite T).toFinset, (Set.toFinite T).coe_toFinset⟩
      rw [coe_mem_toFaceLowerSet_iff, hnerve τ, mem_prodSimplexLowerSet_iff]
      refine ⟨fun hnot i ↦ ?_, fun hnot j hsub ↦ ?_⟩
      · obtain ⟨f, hfi, hfτ⟩ : ∃ f ∈ S (σ i), f ∉ τ := by
          by_contra h; push Not at h; exact hnot (σ i) h
        have hfst : (φ f).1 = i := (hφ_mem i f).mp hfi
        exact ⟨hfst ▸ (φ f).2, fun ⟨g, hgτ, hge⟩ ↦ hfτ
          ((φ.injective (hge.trans (Sigma.ext hfst.symm (by cases hfst; rfl)))) ▸ hgτ)⟩
      · obtain ⟨r, hr⟩ := hnot (σ.symm j)
        exact hr ⟨φ.symm ⟨σ.symm j, r⟩, mem_coe.mpr (hsub (by
          simpa using (hφ_mem (σ.symm j) _).mpr (by simp))), φ.apply_symm_apply _⟩
  let ε₀ : (Σ i : Fin h, Fin (B.fiberDim i + 1)) → ℤˣ :=
    fun p ↦ Fin.lastCases 1 (fun r ↦ u_diag p.1 r) p.2
  let ε : F → ℤˣ := fun f ↦ ε₀ (φ f)
  have hA_eq : ∀ f : F, A (Λ (Pi.classicalSingle f 1)) =
      (ε f : ℤ) • B.bottCharMap (Pi.classicalSingle (φ f) 1) := by
    intro f; obtain ⟨⟨i, r⟩, rfl⟩ := φ.symm.surjective f; dsimp only [ε]; rw [φ.apply_symm_apply]
    cases r using Fin.lastCases with
    | last =>
      rw [show φ.symm ⟨i, Fin.last (B.fiberDim i)⟩ = lastF i from by
          change φ_inv ⟨i, Fin.last (B.fiberDim i)⟩ = lastF i; simp [φ_inv],
        show ε₀ ⟨i, Fin.last (B.fiberDim i)⟩ = 1 by simp [ε₀], Units.val_one, one_smul,
        bottCharMap_classicalSingle_last]
      ext ⟨j, s⟩; simp only [A, LinearEquiv.trans_apply, TopologicalSpace.signDiag_apply]
      change (u_diag j s : ℤ) * v j s i = -B.associatedMatrixEntry j s i
      rcases lt_trichotomy i j with hij | rfl | hji
      · rw [B.associatedMatrixEntry_of_ne s hij.ne]
        change (u_diag j s : ℤ) * v j s i = -(if j ≤ i then 0 else -((u_diag j s : ℤ) * v j s i))
        simp [not_le.mpr hij]
      · rw [B.associatedMatrixEntry_self, hu_diag_mul i s]
      · rw [B.associatedMatrixEntry_of_ne s hji.ne', hv_upper j s i hji, mul_zero]
        change 0 = -(if j ≤ i then 0 else -((u_diag j s : ℤ) * v j s i)); simp [hji.le]
    | cast r =>
      rw [show φ.symm ⟨i, r.castSucc⟩ = coordF i r from by
          change φ_inv ⟨i, r.castSucc⟩ = coordF i r; simp [φ_inv],
        show ε₀ ⟨i, r.castSucc⟩ = u_diag i r by simp [ε₀], bottCharMap_classicalSingle_castSucc]
      ext ⟨j, s⟩; simp only [A, LinearEquiv.trans_apply, TopologicalSpace.signDiag_apply,
        hA₀_coord i r, Pi.smul_apply, smul_eq_mul]
      by_cases hjs : (⟨j, s⟩ : Σ a : Fin h, Fin (B.fiberDim a)) = ⟨i, r⟩
      · rcases Sigma.mk.inj hjs with ⟨rfl, h2⟩; rcases eq_of_heq h2 with rfl; simp
      · rw [Pi.classicalSingle_eq_of_ne hjs, mul_zero, mul_zero]
  have hB_QTriv : B.IsQTrivial := by
    have hσ₀ := isAdmissibleStagePerm_trivialGeneralizedBottTower n hn₀ σ
    exact ⟨(((B.bottToQuasitoricCohomologyAlgEquiv ℚ).toRingEquiv.trans
        (quasitoricCohomologyAlgEquivOfEquiv (R := ℚ) φ hF_equiv A ε hA_eq).toRingEquiv.symm
        ).trans e).trans (B₀.permuteCohomologyAlgEquiv ℚ σ hσ₀).toRingEquiv.symm,
      (((B.isGradedRingEquiv_bottToQuasitoricCohomologyAlgEquiv ℚ).trans
        (isGradedRingEquiv_quasitoricCohomologyAlgEquivOfEquiv (R := ℚ) φ hF_equiv A ε hA_eq).symm
        ).trans he).trans (B₀.isGradedRingEquiv_permuteCohomologyAlgEquiv ℚ σ hσ₀).symm⟩
  exact ⟨hd, σ, B, rfl, φ, A, ε, hB_QTriv, hF_equiv, hA_eq⟩

/-- **Combinatorial rigidity for rational products of $\mathbb{C}P^{n_i}$ ($n_i > 1$)**:
under the same hypotheses as `exists_bottTower_of_ratCohomologyEquiv`, $d = \sum_{i=0}^{h-1} n_i$
and `P.toFaceLowerSet` is combinatorially isomorphic to `prodSimplexLowerSet n`. -/
theorem exists_prodSimplex_equiv_of_ratCohomologyEquiv
    {F : Type*} [Fintype F] {d h : ℕ}
    {P : GeomHPolytope F d} (hP : P.IsCompactSimpleHPolytope)
    {Λ : (F → ℤ) →ₗ[ℤ] (Fin d → ℤ)} (hΛ : Λ.IsUnimodularlySplit P.toFaceLowerSet)
    {n : Fin h → ℕ} (hn : ∀ i : Fin h, 1 < n i)
    (e : QuasitoricCohomologyRing P.toFaceLowerSet Λ ℚ ≃+*
      (trivialGeneralizedBottTower n (fun i ↦ Nat.zero_lt_of_lt (hn i))).BottCohomologyRing ℚ)
    (he : IsGradedRingEquiv
      (fun k ↦ (quasitoricHomogeneousSubmodule P.toFaceLowerSet Λ ℚ k : Set _))
      (fun k ↦ ((trivialGeneralizedBottTower n
        (fun i ↦ Nat.zero_lt_of_lt (hn i))).bottHomogeneousSubmodule ℚ k : Set _)) e) :
    d = ∑ i : Fin h, n i ∧
    ∃ φ : F ≃ Σ i : Fin h, Fin (n i + 1),
      ∀ S : Set F, S ∈ P.toFaceLowerSet ↔ φ '' S ∈ prodSimplexLowerSet n := by
  obtain ⟨hd, σ, B, hfd, φ₀, _, _, _, hF₀, _⟩ :=
    exists_bottTower_of_ratCohomologyEquiv hP hΛ hn e he
  let eCast : (Σ i : Fin h, Fin (B.fiberDim i + 1)) ≃ (Σ i : Fin h, Fin (n (σ i) + 1)) :=
    Equiv.sigmaCongrRight fun i ↦ finCongr (congrArg (· + 1) (congrFun hfd i))
  let ψ : (Σ i : Fin h, Fin (B.fiberDim i + 1)) ≃ (Σ i : Fin h, Fin (n i + 1)) :=
    eCast.trans (Equiv.sigmaCongrLeft (β := fun i ↦ Fin (n i + 1)) σ)
  refine ⟨hd, φ₀.trans ψ, fun S ↦ ?_⟩; rw [hF₀ S, Equiv.coe_trans, Set.image_comp]
  have hψ : ∀ T : Set (Σ i : Fin h, Fin (B.fiberDim i + 1)),
      T ∈ prodSimplexLowerSet B.fiberDim ↔ ψ '' T ∈ prodSimplexLowerSet n := fun T ↦ by
    simp only [mem_prodSimplexLowerSet_iff, Set.mem_image, not_exists, not_and]
    refine ⟨fun hT j ↦ ?_, fun hT i ↦ ?_⟩
    · obtain ⟨r, hr⟩ := hT (σ.symm j)
      have hj_eq : B.fiberDim (σ.symm j) + 1 = n j + 1 := by rw [hfd]; simp
      refine ⟨(finCongr hj_eq) r, fun p hp hpeq ↦ hr ?_⟩
      have hψ_val : ψ ⟨σ.symm j, r⟩ = ⟨j, (finCongr hj_eq) r⟩ :=
        Sigma.ext (by simp [ψ, eCast]) <| (Fin.heq_ext_iff (by simp [ψ, eCast])).mpr <| by
          change ((Equiv.sigmaCongrLeft (β := fun i ↦ Fin (n i + 1)) σ)
            ⟨σ.symm j, finCongr (congrArg (· + 1) (congrFun hfd (σ.symm j))) r⟩).2.1 = r.1
          rw [Equiv.sigmaCongrLeft_apply]; simp
      exact (ψ.injective (hpeq.trans hψ_val.symm)) ▸ hp
    · obtain ⟨r, hr⟩ := hT (σ i)
      refine ⟨(finCongr (congrArg (· + 1) (congrFun hfd i))).symm r, fun hmem ↦ hr _ hmem ?_⟩
      simp [ψ, eCast, Equiv.sigmaCongrLeft_apply]
  exact hψ (φ₀ '' S)

end ProductRigidityCore

/-! ### 2. Nontrivial positive and negative witnesses -/

section Witnesses

open GeomHPolytope GeneralizedBottTower

/-- Positive witness: over $\Delta^2 \times \Delta^2$ with its trivial generalized Bott
characteristic map, the hypotheses of `exists_prodSimplex_equiv_of_ratCohomologyEquiv` hold. -/
theorem exists_prodSimplex_two_ratCohomologyEquiv_witness :
    let n : Fin 2 → ℕ := fun _ ↦ 2
    let hn : ∀ i : Fin 2, 1 < n i := fun _ ↦ by decide
    let hn₀ : ∀ i : Fin 2, 0 < n i := fun i ↦ Nat.zero_lt_of_lt (hn i)
    let P := prodSimplex n
    let eDim : Fin (∑ i : Fin 2, n i) ≃ Σ i : Fin 2, Fin (n i) := Fintype.equivOfCardEq (by decide)
    let Λ : ((Σ i : Fin 2, Fin (n i + 1)) → ℤ) →ₗ[ℤ] (Fin (∑ i : Fin 2, n i) → ℤ) :=
      (LinearEquiv.funCongrLeft ℤ ℤ eDim).toLinearMap.comp
        (trivialGeneralizedBottTower n hn₀).bottCharMap
    P.IsCompactSimpleHPolytope ∧ Λ.IsUnimodularlySplit P.toFaceLowerSet ∧
    ∃ e : QuasitoricCohomologyRing P.toFaceLowerSet Λ ℚ ≃+*
        (trivialGeneralizedBottTower n hn₀).BottCohomologyRing ℚ,
      IsGradedRingEquiv
        (fun k ↦ (quasitoricHomogeneousSubmodule P.toFaceLowerSet Λ ℚ k : Set _))
        (fun k ↦ ((trivialGeneralizedBottTower n hn₀).bottHomogeneousSubmodule ℚ k : Set _)) e := by
  intro n hn hn₀ P eDim Λ; let B₀ := trivialGeneralizedBottTower n hn₀
  let A : ((Σ i : Fin 2, Fin (n i)) → ℤ) ≃ₗ[ℤ] (Fin (∑ i : Fin 2, n i) → ℤ) :=
    LinearEquiv.funCongrLeft ℤ ℤ eDim
  have hF : ∀ S : Set (Σ i : Fin 2, Fin (n i + 1)),
      S ∈ P.toFaceLowerSet ↔ Equiv.refl _ '' S ∈ prodSimplexLowerSet B₀.fiberDim := fun S ↦ by
    change S ∈ P.toFaceLowerSet ↔ (fun x ↦ x) '' S ∈ prodSimplexLowerSet n
    rw [Set.image_id', toFaceLowerSet_prodSimplex]
  have hA : ∀ i : Σ a : Fin 2, Fin (n a + 1), A.symm (Λ (Pi.classicalSingle i 1)) =
      (1 : ℤˣ) • B₀.bottCharMap (Pi.classicalSingle (Equiv.refl _ i) 1) := fun i ↦ by
    change A.symm (A (B₀.bottCharMap (Pi.classicalSingle i 1))) = _
    rw [A.symm_apply_apply (B₀.bottCharMap (Pi.classicalSingle i 1))]; simp; rfl
  exact ⟨isCompactSimpleHPolytope_prodSimplex n hn₀, toFaceLowerSet_prodSimplex n ▸
      (LinearMap.isUnimodularlySplit_comp_equiv_iff A B₀.bottCharMap _).mpr
        B₀.isUnimodularlySplit_bottCharMap,
    (quasitoricCohomologyAlgEquivOfEquiv (R := ℚ) (Equiv.refl _) hF A.symm (fun _ ↦ 1) hA
      ).toRingEquiv.trans (B₀.bottToQuasitoricCohomologyAlgEquiv ℚ).symm.toRingEquiv,
    (isGradedRingEquiv_quasitoricCohomologyAlgEquivOfEquiv (R := ℚ) (Equiv.refl _) hF A.symm
      (fun _ ↦ 1) hA).trans (B₀.isGradedRingEquiv_bottToQuasitoricCohomologyAlgEquiv ℚ).symm⟩

/-- Negative witness: there is no graded ring isomorphism between the rational quasitoric cohomology
ring of $\Delta^2$ (dimension $2$) and $H^*(\mathbb{C}P^2 \times \mathbb{C}P^2; \mathbb{Q})$
(dimension $4$). -/
theorem not_exists_ratCohomologyEquiv_stdSimplex_two_prod_two_two :
    let n : Fin 2 → ℕ := fun _ ↦ 2
    let hn : ∀ i : Fin 2, 1 < n i := fun _ ↦ by decide
    let P := stdSimplex 2
    let Λ := TopologicalSpace.stdSimplexCharMap 2
    ¬ ∃ e : QuasitoricCohomologyRing P.toFaceLowerSet Λ ℚ ≃+*
        (trivialGeneralizedBottTower n (fun i ↦ Nat.zero_lt_of_lt (hn i))).BottCohomologyRing ℚ,
      IsGradedRingEquiv
        (fun k ↦ (quasitoricHomogeneousSubmodule P.toFaceLowerSet Λ ℚ k : Set _))
        (fun k ↦ ((trivialGeneralizedBottTower n
          (fun i ↦ Nat.zero_lt_of_lt (hn i))).bottHomogeneousSubmodule ℚ k : Set _)) e := by
  intro n hn P Λ ⟨e, he⟩
  have hd := (exists_prodSimplex_equiv_of_ratCohomologyEquiv
    (isCompactSimpleHPolytope_stdSimplex 2 (by decide))
    (toFaceLowerSet_stdSimplex 2 ▸ TopologicalSpace.isUnimodularlySplit_stdSimplexCharMap 2)
    hn e he).1
  simp [n] at hd

end Witnesses
end AlgebraicTopology
