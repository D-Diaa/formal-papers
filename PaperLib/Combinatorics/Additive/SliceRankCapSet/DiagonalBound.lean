module

public import PaperLib.Combinatorics.Additive.SliceRankCapSet.Basic
public import Mathlib.Data.ZMod.Defs

import Mathlib.Data.Fintype.BigOperators
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# The Croot–Lev–Pach Diagonal Support Bound over Finite Fields

Building on `PaperLib.Combinatorics.Additive.SliceRankCapSet.Basic`, this module establishes the
Croot–Lev–Pach–Ellenberg–Gijswijt diagonal nonvanishing bound over arbitrary finite fields `K` and
finite coordinate index sets `σ`, proved under standard Lean axioms: if `α + β + γ = 0` in `K` and
`P ∈ PaperLib.MvPolynomial.restrictReducedTotalDegree σ K d` vanishes at `α • a + β • b` for all
distinct `a, b ∈ A`, then `eval (-γ • a) P ≠ 0` for at most
`2 * PaperLib.MvPolynomial.reducedMonomialCount σ K (d / 2)` elements `a ∈ A`. Specializing
`(α, β, γ) = (1, -1, 0)` yields the difference-vanishing zero criterion, and a concrete example over
`ZMod 3` demonstrates sharpness of the factor `2`.

## Main results

* `PaperLib.MvPolynomial.natCard_eval_neg_smul_ne_zero_le`: `Set`-based Croot–Lev–Pach diagonal
  support bound over an arbitrary finite field `K` and finite index set `σ`.
* `PaperLib.MvPolynomial.card_filter_eval_neg_smul_ne_zero_le`: `Finset`-filtered diagonal support
  bound.
* `PaperLib.MvPolynomial.eval_zero_eq_zero_of_eval_sub_eq_zero`: `(1, -1, 0)` difference-vanishing
  criterion forcing `eval 0 P = 0` once
  `2 * PaperLib.MvPolynomial.reducedMonomialCount σ K (d / 2) < A.card`.
* `PaperLib.MvPolynomial.sharpness_diagonal_support_zmod_three`: sharpness witness over `ZMod 3`
  attaining equality `2 = 2 * 1`.

## References

* T. Tao and V. H. Vu, *Additive Combinatorics*, Cambridge University Press, 2006,
  DOI `10.1017/cbo9780511755149`.
* J. H. van Lint and R. Wilson, *A Course in Combinatorics*, 2nd ed., Cambridge University Press,
  2001, DOI `10.1017/cbo9780511987045`.
* R. Meshulam, *On subsets of finite abelian groups with no 3-term arithmetic progressions*,
  J. Combin. Theory Ser. A **71** (1995), 168–172, DOI `10.1016/0097-3165(95)90024-1`.
* E. Naslund and W. F. Sawin, *Upper bounds for sunflower-free sets*, Forum Math. Sigma **5**
  (2017), e15, DOI `10.1017/fms.2017.12`.
* E. Naslund, *The partition rank of a tensor and k-right corners in $\mathbb{F}_q^n$*,
  J. Combin. Theory Ser. A **174** (2020), 105190, DOI `10.1016/j.jcta.2019.105190`.
* Y. Zhao, *Graph Theory and Additive Combinatorics*, Cambridge University Press, 2023,
  DOI `10.1017/9781009310956`.
-/

public section

namespace PaperLib.MvPolynomial

open _root_.MvPolynomial

section CLPHelpers

private lemma eq_zero_of_degree_eq_zero {σ : Type*} {s : σ →₀ ℕ} (h : s.degree = 0) :
    s = 0 := by
  ext i
  change s i = 0
  by_contra hi
  have hle : s i ≤ s.degree :=
    Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finsupp.mem_support_iff.mpr hi)
  omega

private lemma degree_eq_sum_univ {σ : Type*} [Fintype σ] (s : σ →₀ ℕ) :
    s.degree = ∑ i : σ, s i := by
  classical
  change (∑ i ∈ s.support, s i) = ∑ i : σ, s i
  exact Finset.sum_subset (Finset.subset_univ _) fun i _ hi ↦ Finsupp.notMem_support_iff.mp hi

end CLPHelpers

section CLPBound

private noncomputable def fstExponent {σ : Type*} [Finite σ] (u : (σ ⊕ σ) →₀ ℕ) : σ →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun i : σ ↦ u (Sum.inl i)

private noncomputable def sndExponent {σ : Type*} [Finite σ] (u : (σ ⊕ σ) →₀ ℕ) : σ →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun i : σ ↦ u (Sum.inr i)

private lemma fstExponent_apply {σ : Type*} [Finite σ] (u : (σ ⊕ σ) →₀ ℕ) (i : σ) :
    fstExponent u i = u (Sum.inl i) := by
  simp [fstExponent]

private lemma sndExponent_apply {σ : Type*} [Finite σ] (u : (σ ⊕ σ) →₀ ℕ) (i : σ) :
    sndExponent u i = u (Sum.inr i) := by
  simp [sndExponent]

private lemma degree_fst_add_snd {σ : Type*} [Finite σ] (u : (σ ⊕ σ) →₀ ℕ) :
    (fstExponent u).degree + (sndExponent u).degree = u.degree := by
  cases nonempty_fintype σ
  rw [degree_eq_sum_univ, degree_eq_sum_univ, degree_eq_sum_univ, Fintype.sum_sum_type]
  simp [fstExponent_apply, sndExponent_apply]

private lemma eval_sumElim_monomial {σ K : Type*} [Finite σ] [CommSemiring K]
    (u : (σ ⊕ σ) →₀ ℕ) (c : K) (x y : σ → K) :
    eval (Sum.elim x y) (monomial u c) =
      c * eval x (monomial (fstExponent u) 1) * eval y (monomial (sndExponent u) 1) := by
  cases nonempty_fintype σ
  rw [eval_monomial, eval_monomial, eval_monomial, one_mul, one_mul, mul_assoc,
    Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _),
    Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _),
    Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _), Fintype.prod_sum_type]
  simp [fstExponent_apply, sndExponent_apply]

private lemma mem_support_one_eq_zero {τ K : Type*} [CommSemiring K] {u : τ →₀ ℕ}
    (hu : u ∈ (1 : MvPolynomial τ K).support) : u = 0 := by
  have hm : (1 : MvPolynomial τ K) = monomial 0 1 := rfl
  rw [hm] at hu
  exact Finset.mem_singleton.mp (support_monomial_subset hu)

private lemma mem_support_X_eq_single {τ K : Type*} [CommSemiring K] {j : τ} {u : τ →₀ ℕ}
    (hu : u ∈ (X j : MvPolynomial τ K).support) : u = Finsupp.single j 1 := by
  rw [X] at hu
  exact Finset.mem_singleton.mp (support_monomial_subset hu)

private lemma support_linear_pow {σ K : Type*} [CommRing K]
    (α β : K) (i : σ) :
    ∀ (k : ℕ) {u : (σ ⊕ σ) →₀ ℕ},
      u ∈ ((C α * X (Sum.inl i) + C β * X (Sum.inr i) :
        MvPolynomial (σ ⊕ σ) K) ^ k).support →
      u (Sum.inl i) + u (Sum.inr i) ≤ k ∧
        ∀ z : σ ⊕ σ, z ≠ Sum.inl i → z ≠ Sum.inr i → u z = 0
  | 0, u, hu => by
    rw [pow_zero] at hu
    have hu0 : u = 0 := mem_support_one_eq_zero hu
    subst hu0
    simp
  | k + 1, u, hu => by
    classical
    rw [pow_succ] at hu
    obtain ⟨v, hv, w, hw, rfl⟩ := Finset.mem_add.mp (support_mul _ _ hu)
    obtain ⟨hv_sum, hv_out⟩ := support_linear_pow α β i k hv
    have hw_prop :
        w (Sum.inl i) + w (Sum.inr i) ≤ 1 ∧
          ∀ z : σ ⊕ σ, z ≠ Sum.inl i → z ≠ Sum.inr i → w z = 0 := by
      rcases Finset.mem_union.mp (support_add hw) with hwl | hwr
      · rw [C_mul'] at hwl
        have hw1 : w = Finsupp.single (Sum.inl i) 1 :=
          mem_support_X_eq_single (support_smul hwl)
        subst hw1
        refine ⟨by simp, fun z hz1 _ ↦ Finsupp.single_eq_of_ne hz1⟩
      · rw [C_mul'] at hwr
        have hw1 : w = Finsupp.single (Sum.inr i) 1 :=
          mem_support_X_eq_single (support_smul hwr)
        subst hw1
        refine ⟨by simp, fun z _ hz2 ↦ Finsupp.single_eq_of_ne hz2⟩
    refine ⟨?_, fun z hz1 hz2 ↦ by simp [hv_out z hz1 hz2, hw_prop.2 z hz1 hz2]⟩
    simp only [Finsupp.add_apply]
    omega

private lemma support_prod_linear_pow {σ K : Type*} [CommRing K]
    (α β : K) (s : σ →₀ ℕ) (S : Finset σ) :
    ∀ {u : (σ ⊕ σ) →₀ ℕ},
      u ∈ (∏ i ∈ S,
        (C α * X (Sum.inl i) + C β * X (Sum.inr i) :
          MvPolynomial (σ ⊕ σ) K) ^ s i).support →
      (∀ i ∈ S, u (Sum.inl i) + u (Sum.inr i) ≤ s i) ∧
        (∀ i ∉ S, u (Sum.inl i) = 0 ∧ u (Sum.inr i) = 0) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    intro u hu
    rw [Finset.prod_empty] at hu
    have hu0 : u = 0 := mem_support_one_eq_zero hu
    subst hu0
    simp
  | insert j T hj ih =>
    intro u hu
    rw [Finset.prod_insert hj] at hu
    obtain ⟨v, hv, w, hw, rfl⟩ := Finset.mem_add.mp (support_mul _ _ hu)
    obtain ⟨hv_j, hv_out⟩ := support_linear_pow α β j (s j) hv
    obtain ⟨hw_in, hw_out⟩ := ih hw
    refine ⟨?_, ?_⟩
    · intro i hi
      rcases Finset.mem_insert.mp hi with rfl | hiT
      · have hwj := hw_out i hj
        simp only [Finsupp.add_apply, hwj.1, hwj.2, add_zero]
        exact hv_j
      · have hij : i ≠ j := fun h ↦ hj (h ▸ hiT)
        have hv1 : v (Sum.inl i) = 0 := hv_out (Sum.inl i) (by simp [hij]) (by simp)
        have hv2 : v (Sum.inr i) = 0 := hv_out (Sum.inr i) (by simp) (by simp [hij])
        simp only [Finsupp.add_apply, hv1, hv2, zero_add]
        exact hw_in i hiT
    · intro i hi
      have hij : i ≠ j := fun h ↦ hi (h ▸ Finset.mem_insert_self j T)
      have hiT : i ∉ T := fun h ↦ hi (Finset.mem_insert_of_mem h)
      have hv1 : v (Sum.inl i) = 0 := hv_out (Sum.inl i) (by simp [hij]) (by simp)
      have hv2 : v (Sum.inr i) = 0 := hv_out (Sum.inr i) (by simp) (by simp [hij])
      have hwi := hw_out i hiT
      simp [hv1, hv2, hwi.1, hwi.2]

private lemma bivariate_shift_support {σ K : Type*} [Finite σ] [CommRing K]
    [Fintype K] {d : ℝ} (α β : K) {P : MvPolynomial σ K}
    (hP : P ∈ restrictReducedTotalDegree σ K d) :
    let Φ : MvPolynomial σ K →ₐ[K] MvPolynomial (σ ⊕ σ) K :=
      aeval fun i : σ ↦ C α * X (Sum.inl i) + C β * X (Sum.inr i)
    ∀ u ∈ (Φ P).support,
      (∀ i : σ, fstExponent u i ≤ Fintype.card K - 1) ∧
      (∀ i : σ, sndExponent u i ≤ Fintype.card K - 1) ∧
      (u.degree : ℝ) ≤ d := by
  classical
  cases nonempty_fintype σ
  intro Φ
  rw [mem_restrictReducedTotalDegree] at hP
  have hsum :
      ∀ u ∈ (Φ (∑ s ∈ P.support, monomial s (P.coeff s))).support,
        (∀ i : σ, fstExponent u i ≤ Fintype.card K - 1) ∧
        (∀ i : σ, sndExponent u i ≤ Fintype.card K - 1) ∧
        (u.degree : ℝ) ≤ d := by
    rw [map_sum]
    refine Finset.sum_induction (fun s ↦ Φ (monomial s (P.coeff s)))
      (fun (Q : MvPolynomial (σ ⊕ σ) K) ↦ ∀ u ∈ Q.support,
        (∀ i : σ, fstExponent u i ≤ Fintype.card K - 1) ∧
        (∀ i : σ, sndExponent u i ≤ Fintype.card K - 1) ∧
        (u.degree : ℝ) ≤ d) ?_ ?_ ?_
    · intro p q ihp ihq u hu
      rcases Finset.mem_union.mp (support_add hu) with hup | huq
      · exact ihp u hup
      · exact ihq u huq
    · intro u hu
      exact (Finset.notMem_empty u hu).elim
    · intro s hs u hu
      obtain ⟨hs_red, hs_deg⟩ := hP s hs
      have hmon :
          Φ (monomial s (P.coeff s)) =
            P.coeff s • ∏ i : σ, (C α * X (Sum.inl i) + C β * X (Sum.inr i) :
              MvPolynomial (σ ⊕ σ) K) ^ s i := by
        rw [monomial_eq, map_mul, aeval_C, ← Algebra.smul_def,
          Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _), map_prod]
        congr 1
        refine Finset.prod_congr rfl fun i _ ↦ ?_
        rw [map_pow, aeval_X]
      rw [hmon] at hu
      obtain ⟨hin, _⟩ := support_prod_linear_pow α β s Finset.univ (support_smul hu)
      refine ⟨fun i ↦ ?_, fun i ↦ ?_, ?_⟩
      · rw [fstExponent_apply]
        exact (Nat.le_add_right _ _).trans ((hin i (Finset.mem_univ i)).trans (hs_red i))
      · rw [sndExponent_apply]
        exact (Nat.le_add_left _ _).trans ((hin i (Finset.mem_univ i)).trans (hs_red i))
      · have hudeg : u.degree ≤ s.degree := by
          rw [← degree_fst_add_snd u, degree_eq_sum_univ, degree_eq_sum_univ, degree_eq_sum_univ,
            ← Finset.sum_add_distrib]
          refine Finset.sum_le_sum fun i _ ↦ ?_
          rw [fstExponent_apply, sndExponent_apply]
          exact hin i (Finset.mem_univ i)
        exact (Nat.cast_le.mpr hudeg).trans hs_deg
  simpa only [← P.as_sum] using hsum

/-- **Croot–Lev–Pach Diagonal Support Bound**: over a finite field `K` and finite coordinate index
type `σ`, let `A ⊆ σ → K` be any subset and let `α, β, γ : K` satisfy `α + β + γ = 0`. If
`P ∈ restrictReducedTotalDegree σ K d` satisfies `eval (α • a + β • b) P = 0` for all distinct
`a, b ∈ A`, then `eval (-γ • a) P ≠ 0` for at most `2 * reducedMonomialCount σ K (d / 2)` elements
`a ∈ A`. -/
theorem natCard_eval_neg_smul_ne_zero_le {σ K : Type*} [Field K] [Fintype K] [Finite σ]
    (A : Set (σ → K)) {α β γ : K} (hsum : α + β + γ = 0) {d : ℝ}
    {P : MvPolynomial σ K} (hP : P ∈ restrictReducedTotalDegree σ K d)
    (hvanish : ∀ a ∈ A, ∀ b ∈ A, a ≠ b → eval (α • a + β • b) P = 0) :
    Nat.card {a : σ → K // a ∈ A ∧ eval (-γ • a) P ≠ 0} ≤
      2 * reducedMonomialCount σ K (d / 2) := by
  classical
  cases nonempty_fintype σ
  let Φ : MvPolynomial σ K →ₐ[K] MvPolynomial (σ ⊕ σ) K :=
    aeval fun i : σ ↦ C α * X (Sum.inl i) + C β * X (Sum.inr i)
  let Q : MvPolynomial (σ ⊕ σ) K := Φ P
  have hQ_eval : ∀ (R : MvPolynomial σ K) (x y : σ → K),
      eval (Sum.elim x y) (Φ R) = eval (α • x + β • y) R := by
    intro R x y
    induction R using MvPolynomial.induction_on with
    | C c => simp [Φ]
    | add p q hp hq => simp [map_add, hp, hq]
    | mul_X p i hp =>
      rw [map_mul, map_mul, hp]
      simp [Φ]
  have hQ_supp := bivariate_shift_support α β hP
  let hfinE := finite_reducedExponentsLE σ K (d / 2)
  have : Fintype (reducedExponentsLE σ K (d / 2)) := hfinE.fintype
  let E : Finset (σ →₀ ℕ) := hfinE.toFinset
  have hE_card : E.card = reducedMonomialCount σ K (d / 2) := by
    rw [reducedMonomialCount_eq_natCard, Nat.card_eq_fintype_card, Set.Finite.card_toFinset]
  let U₁ : Finset ((σ ⊕ σ) →₀ ℕ) := Q.support.filter fun u ↦ fstExponent u ∈ E
  let U₂ : Finset ((σ ⊕ σ) →₀ ℕ) := Q.support \ U₁
  have hU₂_snd : ∀ u ∈ U₂, sndExponent u ∈ E := by
    intro u hu
    obtain ⟨huQ, hunot⟩ := Finset.mem_sdiff.mp hu
    obtain ⟨hfst_red, hsnd_red, hudeg⟩ := hQ_supp u huQ
    rw [Set.Finite.mem_toFinset, mem_reducedExponentsLE]
    refine ⟨hsnd_red, ?_⟩
    have hgt : d / 2 < ((fstExponent u).degree : ℝ) := by
      by_contra hle
      have hmem : fstExponent u ∈ E := by
        rw [Set.Finite.mem_toFinset, mem_reducedExponentsLE]
        exact ⟨hfst_red, not_lt.mp hle⟩
      exact hunot (Finset.mem_filter.mpr ⟨huQ, hmem⟩)
    have hdeg_eq :
        ((fstExponent u).degree : ℝ) + ((sndExponent u).degree : ℝ) = (u.degree : ℝ) := by
      exact_mod_cast degree_fst_add_snd u
    linarith
  let F : (σ →₀ ℕ) → (A → K) := fun s b ↦
    ∑ u ∈ U₁.filter (fun u ↦ fstExponent u = s),
      Q.coeff u * eval b.1 (monomial (sndExponent u) 1)
  let mFun : (σ →₀ ℕ) → (A → K) := fun t b ↦ eval b.1 (monomial t 1)
  let G : (σ →₀ ℕ) → (σ → K) → K := fun t x ↦
    ∑ u ∈ U₂.filter (fun u ↦ sndExponent u = t),
      Q.coeff u * eval x (monomial (fstExponent u) 1)
  have hrow_decomp : ∀ (a b : A),
      eval (α • a.1 + β • b.1) P =
        (∑ s ∈ E, eval a.1 (monomial s 1) * F s b) + (∑ t ∈ E, G t a.1 * mFun t b) := by
    intro a b
    rw [← hQ_eval P a.1 b.1]
    change eval (Sum.elim a.1 b.1) Q = _
    rw [Q.as_sum, eval_sum]
    have hsplit : U₁ ∪ U₂ = Q.support := Finset.union_sdiff_of_subset (Finset.filter_subset _ _)
    have hdisj : Disjoint U₁ U₂ := Finset.disjoint_sdiff
    rw [← hsplit, Finset.sum_union hdisj]
    congr 1
    · have h1 :
          (∑ u ∈ U₁, eval (Sum.elim a.1 b.1) (monomial u (Q.coeff u))) =
            ∑ s ∈ E, ∑ u ∈ U₁.filter (fun u ↦ fstExponent u = s),
              eval (Sum.elim a.1 b.1) (monomial u (Q.coeff u)) := by
        exact (Finset.sum_fiberwise_of_maps_to
          (fun u hu ↦ (Finset.mem_filter.mp hu).2) _).symm
      rw [h1]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      simp only [F, Finset.mul_sum]
      refine Finset.sum_congr rfl fun u hu ↦ ?_
      have hfs : fstExponent u = s := (Finset.mem_filter.mp hu).2
      rw [eval_sumElim_monomial, hfs]
      ring
    · have h2 :
          (∑ u ∈ U₂, eval (Sum.elim a.1 b.1) (monomial u (Q.coeff u))) =
            ∑ t ∈ E, ∑ u ∈ U₂.filter (fun u ↦ sndExponent u = t),
              eval (Sum.elim a.1 b.1) (monomial u (Q.coeff u)) := by
        exact (Finset.sum_fiberwise_of_maps_to hU₂_snd _).symm
      rw [h2]
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      simp only [G, mFun, Finset.sum_mul]
      refine Finset.sum_congr rfl fun u hu ↦ ?_
      have hst : sndExponent u = t := (Finset.mem_filter.mp hu).2
      rw [eval_sumElim_monomial, hst]
  let gen : Finset (A → K) := E.image F ∪ E.image mFun
  let W : Submodule K (A → K) := Submodule.span K (gen : Set (A → K))
  have hW_dim : Module.finrank K W ≤ 2 * reducedMonomialCount σ K (d / 2) := by
    have h1 : Module.finrank K W ≤ gen.card := by
      simpa using finrank_span_le_card (R := K) (gen : Set (A → K))
    have h2 : gen.card ≤ 2 * E.card := by
      calc
        gen.card ≤ (E.image F).card + (E.image mFun).card := Finset.card_union_le _ _
        _ ≤ E.card + E.card := Nat.add_le_add Finset.card_image_le Finset.card_image_le
        _ = 2 * E.card := (two_mul E.card).symm
    exact h1.trans (hE_card ▸ h2)
  let A' := {a : σ → K // a ∈ A ∧ eval (-γ • a) P ≠ 0}
  let rowVec : A' → W := fun a ↦
    ⟨fun b : A ↦ eval (α • a.1 + β • b.1) P, by
      have heq : (fun b : A ↦ eval (α • a.1 + β • b.1) P) =
          (∑ s ∈ E, eval a.1 (monomial s 1) • F s) + (∑ t ∈ E, G t a.1 • mFun t) := by
        ext b
        simpa [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using
          hrow_decomp ⟨a.1, a.2.1⟩ b
      rw [heq]
      refine Submodule.add_mem _
        (Submodule.sum_mem _ fun s hs ↦ Submodule.smul_mem _ _ (Submodule.subset_span ?_))
        (Submodule.sum_mem _ fun t ht ↦ Submodule.smul_mem _ _ (Submodule.subset_span ?_))
      · exact Finset.mem_coe.mpr (Finset.mem_union_left _ (Finset.mem_image_of_mem F hs))
      · exact Finset.mem_coe.mpr (Finset.mem_union_right _ (Finset.mem_image_of_mem mFun ht))⟩
  have hαβ : α + β = -γ := eq_neg_of_add_eq_zero_left hsum
  have hlin : LinearIndependent K rowVec := by
    rw [Fintype.linearIndependent_iff]
    intro g hg a₀
    have hval : (∑ a : A', g a • (rowVec a).1) ⟨a₀.1, a₀.2.1⟩ = 0 := by
      have h0 := congrArg (fun v : W ↦ v.1 ⟨a₀.1, a₀.2.1⟩) hg
      simpa using h0
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hval
    rw [Finset.sum_eq_single a₀] at hval
    · change g a₀ * eval (α • a₀.1 + β • a₀.1) P = 0 at hval
      have hdiag : eval (α • a₀.1 + β • a₀.1) P = eval (-γ • a₀.1) P := by
        rw [← add_smul, hαβ]
      rw [hdiag] at hval
      exact (mul_eq_zero.mp hval).resolve_right a₀.2.2
    · intro a _ ha
      have hne : a.1 ≠ a₀.1 := fun h ↦ ha (Subtype.ext h)
      have hv : eval (α • a.1 + β • a₀.1) P = 0 := hvanish a.1 a.2.1 a₀.1 a₀.2.1 hne
      simp [rowVec, hv]
    · intro ha₀; exact (ha₀ (Finset.mem_univ a₀)).elim
  have hcard_le : Fintype.card A' ≤ Module.finrank K W := hlin.fintype_card_le_finrank
  rw [Nat.card_eq_fintype_card]
  exact hcard_le.trans hW_dim

/-- `Finset`-filtered version of `PaperLib.MvPolynomial.natCard_eval_neg_smul_ne_zero_le`. -/
theorem card_filter_eval_neg_smul_ne_zero_le {σ K : Type*} [Field K] [Fintype K] [DecidableEq K]
    [Finite σ] (A : Finset (σ → K)) {α β γ : K} (hsum : α + β + γ = 0) {d : ℝ}
    {P : MvPolynomial σ K} (hP : P ∈ restrictReducedTotalDegree σ K d)
    (hvanish : ∀ a ∈ A, ∀ b ∈ A, a ≠ b → eval (α • a + β • b) P = 0) :
    (A.filter fun a ↦ eval (-γ • a) P ≠ 0).card ≤
      2 * reducedMonomialCount σ K (d / 2) := by
  classical
  cases nonempty_fintype σ
  have hcard :
      (A.filter fun a ↦ eval (-γ • a) P ≠ 0).card =
        Nat.card {a : σ → K // a ∈ (A : Set (σ → K)) ∧ eval (-γ • a) P ≠ 0} := by
    rw [Nat.card_eq_fintype_card, ← Fintype.card_coe]
    exact Fintype.card_congr
      { toFun := fun a ↦ ⟨a.1, (Finset.mem_filter.mp a.2).1, (Finset.mem_filter.mp a.2).2⟩
        invFun := fun a ↦ ⟨a.1, Finset.mem_filter.mpr ⟨a.2.1, a.2.2⟩⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
  rw [hcard]
  exact natCard_eval_neg_smul_ne_zero_le (A : Set (σ → K)) hsum hP hvanish

/-- **Croot–Lev–Pach `(1, -1, 0)` Difference-Vanishing Criterion**: if
`2 * reducedMonomialCount σ K (d / 2) < A.card` and `P ∈ restrictReducedTotalDegree σ K d`
satisfies `eval (a - b) P = 0` for all distinct `a, b ∈ A`, then `eval 0 P = 0`. -/
theorem eval_zero_eq_zero_of_eval_sub_eq_zero {σ K : Type*} [Field K] [Fintype K] [Finite σ]
    (A : Finset (σ → K)) {d : ℝ} {P : MvPolynomial σ K}
    (hcard : 2 * reducedMonomialCount σ K (d / 2) < A.card)
    (hP : P ∈ restrictReducedTotalDegree σ K d)
    (hvanish : ∀ a ∈ A, ∀ b ∈ A, a ≠ b → eval (a - b) P = 0) :
    eval 0 P = 0 := by
  classical
  cases nonempty_fintype σ
  by_contra h0
  have hsum : (1 : K) + (-1 : K) + 0 = 0 := by ring
  have hvan' : ∀ a ∈ (A : Set (σ → K)), ∀ b ∈ (A : Set (σ → K)), a ≠ b →
      eval ((1 : K) • a + (-1 : K) • b) P = 0 := by
    intro a ha b hb hab
    simpa [sub_eq_add_neg] using hvanish a ha b hb hab
  have hle := natCard_eval_neg_smul_ne_zero_le (A : Set (σ → K)) hsum hP hvan'
  have heq : Nat.card {a : σ → K // a ∈ (A : Set (σ → K)) ∧ eval (-(0 : K) • a) P ≠ 0} =
      A.card := by
    rw [Nat.card_eq_fintype_card, ← Fintype.card_coe]
    refine Fintype.card_congr
      { toFun := fun a ↦ ⟨a.1, a.2.1⟩
        invFun := fun a ↦ ⟨a.1, a.2, by simpa using h0⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
  omega

/-- **Sharpness Witness over `ZMod 3`**: for `σ = Fin 1`, `K = ZMod 3`, `d = 1`,
`(α, β, γ) = (1, 1, 1)`, `A = {0, 1}`, and
`P = X 0 - 1 ∈ restrictReducedTotalDegree (Fin 1) (ZMod 3) 1`, all hypotheses of
`PaperLib.MvPolynomial.card_filter_eval_neg_smul_ne_zero_le` hold and equality
`2 = 2 * reducedMonomialCount (Fin 1) (ZMod 3) (1 / 2)` is attained. -/
theorem sharpness_diagonal_support_zmod_three :
    (1 : ZMod 3) + 1 + 1 = 0 ∧
      (X 0 - 1 : MvPolynomial (Fin 1) (ZMod 3)) ∈ restrictReducedTotalDegree (Fin 1) (ZMod 3) 1 ∧
      (∀ a ∈ ({0, 1} : Finset (Fin 1 → ZMod 3)),
        ∀ b ∈ ({0, 1} : Finset (Fin 1 → ZMod 3)), a ≠ b →
          eval ((1 : ZMod 3) • a + (1 : ZMod 3) • b)
            (X 0 - 1 : MvPolynomial (Fin 1) (ZMod 3)) = 0) ∧
      (({0, 1} : Finset (Fin 1 → ZMod 3)).filter fun a ↦
        eval (-(1 : ZMod 3) • a) (X 0 - 1 : MvPolynomial (Fin 1) (ZMod 3)) ≠ 0).card = 2 ∧
      2 * reducedMonomialCount (Fin 1) (ZMod 3) (1 / 2) = 2 := by
  refine ⟨by decide, ?_, ?_, ?_, ?_⟩
  · have hX : (X 0 : MvPolynomial (Fin 1) (ZMod 3)) ∈
        restrictReducedTotalDegree (Fin 1) (ZMod 3) 1 := by
      have hmem : Finsupp.single (0 : Fin 1) 1 ∈ reducedExponentsLE (Fin 1) (ZMod 3) 1 := by
        rw [mem_reducedExponentsLE]
        refine ⟨fun i ↦ ?_, by simp⟩
        fin_cases i
        simp [ZMod.card]
      rw [X]
      exact monomial_mem_restrictReducedTotalDegree hmem (1 : ZMod 3)
    have h1 : (1 : MvPolynomial (Fin 1) (ZMod 3)) ∈
        restrictReducedTotalDegree (Fin 1) (ZMod 3) 1 := by
      have hmem : (0 : Fin 1 →₀ ℕ) ∈ reducedExponentsLE (Fin 1) (ZMod 3) 1 := by
        rw [zero_mem_reducedExponentsLE]
        norm_num
      exact monomial_mem_restrictReducedTotalDegree hmem (1 : ZMod 3)
    exact Submodule.sub_mem _ hX h1
  · intro a ha b hb hab
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · exact (hab rfl).elim
    · simp
    · simp
    · exact (hab rfl).elim
  · have h01 : (0 : Fin 1 → ZMod 3) ≠ 1 := by
      intro h
      have := congrFun h 0
      revert this
      decide
    have hev0 : eval (-(1 : ZMod 3) • (0 : Fin 1 → ZMod 3))
        (X 0 - 1 : MvPolynomial (Fin 1) (ZMod 3)) ≠ 0 := by
      simp
    have hev1 : eval (-(1 : ZMod 3) • (1 : Fin 1 → ZMod 3))
        (X 0 - 1 : MvPolynomial (Fin 1) (ZMod 3)) ≠ 0 := by
      simp only [map_sub, eval_X, map_one]
      decide
    have hfilt :
        (({0, 1} : Finset (Fin 1 → ZMod 3)).filter fun a ↦
          eval (-(1 : ZMod 3) • a) (X 0 - 1) ≠ 0) = {0, 1} := by
      ext a
      simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton, and_iff_left_iff_imp]
      rintro (rfl | rfl)
      · exact hev0
      · exact hev1
    rw [hfilt, Finset.card_pair h01]
  · have heq : reducedExponentsLE (Fin 1) (ZMod 3) (1 / 2) = {(0 : Fin 1 →₀ ℕ)} := by
      ext s
      simp only [mem_reducedExponentsLE, Set.mem_singleton_iff]
      constructor
      · rintro ⟨_, hdeg⟩
        have h0 : s.degree = 0 := by
          by_contra hne
          have hge : 1 ≤ s.degree := Nat.pos_of_ne_zero hne
          have hge_r : (1 : ℝ) ≤ (s.degree : ℝ) := by exact_mod_cast hge
          linarith
        exact eq_zero_of_degree_eq_zero h0
      · rintro rfl
        refine ⟨fun _ ↦ Nat.zero_le _, by norm_num⟩
    rw [reducedMonomialCount_eq_natCard, heq, Nat.card_unique]

end CLPBound

end PaperLib.MvPolynomial
