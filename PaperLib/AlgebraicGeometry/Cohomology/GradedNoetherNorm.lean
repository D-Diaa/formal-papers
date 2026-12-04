module

public import Mathlib.Algebra.MvPolynomial.Equiv
public import Mathlib.RingTheory.GradedAlgebra.Radical
public import Mathlib.RingTheory.Ideal.MinimalPrime.Basic
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import TauCeti.RingTheory.GradedAlgebra.Homogeneous.Quotient
public import TauCeti.RingTheory.KrullDimension.FiniteType

import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.RingTheory.Finiteness.Ideal
import Mathlib.RingTheory.Ideal.MinimalPrime.Noetherian
import Mathlib.RingTheory.Noetherian.Basic
import Mathlib.Algebra.Polynomial.Basic

/-!
# Homogeneous Cyclic Ideal Chains and Homogeneous Noether Normalization

This module provides the first part of the graded algebraic infrastructure for the
characteristic-`0` proof of Fujita's vanishing theorem:

1. **Homogeneous minimal primes and cyclic ideal chains**: every minimal prime of a homogeneous
   ideal in an `ℕ`-graded commutative ring is homogeneous, and every homogeneous ideal `I` of
   `K[X₀, …, X_N]` connects to `⊤` by a finite chain of single-generator extensions
   `L_{k+1} = L_k + ⟨g_k⟩` whose colon ideals `C_k = (L_k : g_k)` are either homogeneous primes
   containing `I` or strictly drop Krull dimension.
2. **Homogeneous Noether normalization over an infinite field**: for any proper homogeneous ideal
   `I ⊂ K[X₀, …, X_{n-1}]` over an infinite field `K`, there exist degree-`1` forms
   `y₀, …, y_{s-1}` giving an injective integral graded `K`-algebra map
   `K[Y₀, …, Y_{s-1}] ↪ K[X]/I` with `dim(K[X]/I) = s`, and every degree-`1` element satisfies
   a monic homogeneous polynomial over `K[Y]`.

## Main declarations

* `AlgebraicGeometry.exists_homogeneous_cyclic_chain`
* `AlgebraicGeometry.exists_homogeneous_noether_normalization`
* `AlgebraicGeometry.exists_monic_homogeneous_aeval_eq_zero`
-/

public section

open DirectSum Polynomial MvPolynomial

attribute [local instance] MvPolynomial.gradedAlgebra

universe u

namespace AlgebraicGeometry

/-! ### 1. Homogeneous Minimal Primes, Colon Ideals, and Cyclic Chains -/

section HomogeneousChain

/-- If `I` is a homogeneous ideal and `g` is homogeneous of degree `e`, then `I.colon (span {g})`
is a homogeneous ideal. -/
theorem isHomogeneous_colon_span_singleton {A σ : Type*} [CommRing A] [SetLike σ A]
    [AddSubgroupClass σ A] (𝒜 : ℕ → σ) [GradedRing 𝒜] {I : Ideal A}
    (hI : I.IsHomogeneous 𝒜) {e : ℕ} {g : A} (hg : g ∈ 𝒜 e) :
    (I.colon (Ideal.span {g})).IsHomogeneous 𝒜 := by
  intro d x hx
  rw [Ideal.mem_colon_span_singleton] at hx ⊢
  have hproj : GradedRing.proj 𝒜 (d + e) (x * g) ∈ I := hI (d + e) hx
  have hmul : GradedRing.proj 𝒜 (d + e) (x * g) = GradedRing.proj 𝒜 d x * g := by
    classical
    conv_lhs => rw [← DirectSum.sum_support_decompose 𝒜 x, Finset.sum_mul, map_sum]
    have hterm : ∀ i, GradedRing.proj 𝒜 (d + e) ((DirectSum.decompose 𝒜 x i : A) * g) =
        if i = d then (DirectSum.decompose 𝒜 x i : A) * g else 0 := by
      intro i
      rw [GradedRing.proj_apply,
        DirectSum.decompose_of_mem 𝒜
          (SetLike.mul_mem_graded (DirectSum.decompose 𝒜 x i).2 hg),
        DirectSum.coe_of_apply]
      by_cases h1 : i = d <;> simp [h1]
    simp_rw [hterm, Finset.sum_ite_eq', DFinsupp.mem_support_iff, ne_eq]
    split_ifs with h0
    · simp [GradedRing.proj_apply, h0]
    · rfl
  rwa [hmul] at hproj

/-- Every minimal prime of a homogeneous ideal in an `ℕ`-graded ring is homogeneous. -/
theorem isHomogeneous_of_mem_minimalPrimes {A σ : Type*} [CommRing A] [SetLike σ A]
    [AddSubgroupClass σ A] (𝒜 : ℕ → σ) [GradedRing 𝒜] {I P : Ideal A}
    (hI : I.IsHomogeneous 𝒜) (hP : P ∈ I.minimalPrimes) :
    P.IsHomogeneous 𝒜 := by
  have hPprime : P.IsPrime := hP.1.1
  have hcorePrime : (P.homogeneousCore 𝒜).toIdeal.IsPrime :=
    hPprime.homogeneousCore
  have hIcore : I ≤ (P.homogeneousCore 𝒜).toIdeal := by
    rw [← hI.toIdeal_homogeneousCore_eq_self]
    exact Ideal.homogeneousCore_mono 𝒜 hP.1.2
  have hle : P ≤ (P.homogeneousCore 𝒜).toIdeal :=
    hP.2 ⟨hcorePrime, hIcore⟩ (Ideal.toIdeal_homogeneousCore_le 𝒜 P)
  have heq : P = (P.homogeneousCore 𝒜).toIdeal :=
    le_antisymm hle (Ideal.toIdeal_homogeneousCore_le 𝒜 P)
  rw [heq]
  exact (P.homogeneousCore 𝒜).isHomogeneous

private lemma ideal_prod_list_le_of_radical_pow_le {A : Type*} [CommRing A] [IsNoetherianRing A]
    (I : Ideal A) :
    ∃ qs : List (Ideal A), (∀ Q ∈ qs, Q ∈ I.minimalPrimes) ∧ qs.prod ≤ I := by
  classical
  have hfin : I.minimalPrimes.Finite := Ideal.finite_minimalPrimes_of_isNoetherianRing A I
  obtain ⟨e, he⟩ := I.exists_radical_pow_le_of_fg (IsNoetherian.noetherian I.radical)
  let s : Finset (Ideal A) := hfin.toFinset
  have hprod_le : s.prod id ≤ I.radical := by
    rw [← I.sInf_minimalPrimes, le_sInf_iff]
    intro Q hQ
    have hQs : Q ∈ s := hfin.mem_toFinset.mpr hQ
    exact Ideal.prod_le_inf.trans (Finset.inf_le hQs)
  let l : List (Ideal A) := s.toList
  have hl_prod : l.prod = s.prod id := by
    simp [l, Finset.prod_toList]
  refine ⟨(List.replicate e l).flatten, ?_, ?_⟩
  · intro Q hQ
    rw [List.mem_flatten] at hQ
    obtain ⟨m, hm, hQm⟩ := hQ
    rw [List.mem_replicate] at hm
    rcases hm with ⟨_, rfl⟩
    exact hfin.mem_toFinset.mp (Finset.mem_toList.mp hQm)
  · rw [List.prod_flatten, List.map_replicate, List.prod_replicate, hl_prod]
    exact (Ideal.pow_right_mono hprod_le e).trans he

/-- Adding finitely many homogeneous generators one at a time builds a cyclic chain from `L` to
`L ⊔ Ideal.span gs`. -/
private lemma exists_cyclic_chain_of_gens {K : Type u} [Field K] {N : ℕ}
    (L : HomogeneousIdeal (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) K))
    (gs : List (Σ e : ℕ, MvPolynomial.homogeneousSubmodule (Fin (N + 1)) K e)) :
    ∃ (t : ℕ)
      (Ls : Fin (t + 1) → HomogeneousIdeal (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) K))
      (es : Fin t → ℕ)
      (g : Fin t → MvPolynomial (Fin (N + 1)) K)
      (Cs : Fin t → HomogeneousIdeal (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) K)),
      Ls 0 = L ∧
      (Ls (Fin.last t)).toIdeal =
        L.toIdeal ⊔ Ideal.span
          {a : MvPolynomial (Fin (N + 1)) K |
            a ∈ gs.map fun p ↦ (p.2 : MvPolynomial (Fin (N + 1)) K)} ∧
      (∀ k : Fin t, g k ∈ MvPolynomial.homogeneousSubmodule (Fin (N + 1)) K (es k)) ∧
      (∀ k : Fin t, (Ls k.succ).toIdeal = (Ls k.castSucc).toIdeal ⊔ Ideal.span {g k}) ∧
      (∀ k : Fin t, (Cs k).toIdeal = (Ls k.castSucc).toIdeal.colon (Ideal.span {g k})) ∧
      (∀ k : Fin t, g k ∈ L.toIdeal ⊔ Ideal.span
        {a : MvPolynomial (Fin (N + 1)) K |
          a ∈ gs.map fun p ↦ (p.2 : MvPolynomial (Fin (N + 1)) K)}) := by
  classical
  let 𝒜 := MvPolynomial.homogeneousSubmodule (Fin (N + 1)) K
  induction gs generalizing L with
  | nil =>
    refine ⟨0, fun _ ↦ L, Fin.elim0, Fin.elim0, Fin.elim0, rfl, by simp,
      fun k ↦ Fin.elim0 k, fun k ↦ Fin.elim0 k, fun k ↦ Fin.elim0 k, fun k ↦ Fin.elim0 k⟩
  | cons p rest ih =>
    let L1 : HomogeneousIdeal 𝒜 :=
      ⟨L.toIdeal ⊔ Ideal.span {(p.2 : MvPolynomial (Fin (N + 1)) K)},
        L.isHomogeneous.sup (Ideal.homogeneous_span 𝒜 _ fun _ hx ↦ by
          rw [Set.mem_singleton_iff.mp hx]; exact ⟨p.1, p.2.2⟩)⟩
    let C0 : HomogeneousIdeal 𝒜 :=
      ⟨L.toIdeal.colon (Ideal.span {(p.2 : MvPolynomial (Fin (N + 1)) K)}),
        isHomogeneous_colon_span_singleton 𝒜 L.isHomogeneous p.2.2⟩
    obtain ⟨t, Ls, es, g, Cs, h0, hlast, hdeg, hstep, hcol, hmem⟩ := ih L1
    have hset :
        {a : MvPolynomial (Fin (N + 1)) K |
          a ∈ List.map (fun q : Σ e : ℕ, 𝒜 e ↦ (q.2 : MvPolynomial (Fin (N + 1)) K))
            (p :: rest)} =
        insert (p.2 : MvPolynomial (Fin (N + 1)) K)
          {a : MvPolynomial (Fin (N + 1)) K |
            a ∈ List.map (fun q : Σ e : ℕ, 𝒜 e ↦ (q.2 : MvPolynomial (Fin (N + 1)) K))
              rest} := by
      ext a; simp
    refine ⟨t + 1,
      Fin.cons L Ls,
      Fin.cons p.1 es,
      Fin.cons (p.2 : MvPolynomial (Fin (N + 1)) K) g,
      Fin.cons C0 Cs,
      by simp, ?_, ?_, ?_, ?_, ?_⟩
    · rw [← Fin.succ_last, Fin.cons_succ, hlast]
      change (L.toIdeal ⊔ Ideal.span {(p.2 : MvPolynomial (Fin (N + 1)) K)}) ⊔ _ = _
      rw [sup_assoc, ← Ideal.span_union, Set.singleton_union, hset]
    · intro k
      refine Fin.cases ?_ ?_ k
      · simp
      · intro j; simpa using hdeg j
    · intro k
      refine Fin.cases ?_ ?_ k
      · simp [h0, L1]
      · intro j; simpa using hstep j
    · intro k
      refine Fin.cases ?_ ?_ k
      · simp [C0]
      · intro j; simpa using hcol j
    · intro k
      refine Fin.cases ?_ ?_ k
      · simp only [Fin.cons_zero]
        rw [hset]
        exact Ideal.mem_sup_right (Ideal.subset_span (Set.mem_insert _ _))
      · intro j
        simp only [Fin.cons_succ]
        have hj := hmem j
        have heq : L1.toIdeal ⊔ Ideal.span
            {a : MvPolynomial (Fin (N + 1)) K |
              a ∈ List.map (fun q : Σ e : ℕ, 𝒜 e ↦ (q.2 : MvPolynomial (Fin (N + 1)) K))
                rest} =
            L.toIdeal ⊔ Ideal.span
              {a : MvPolynomial (Fin (N + 1)) K |
                a ∈ List.map (fun q : Σ e : ℕ, 𝒜 e ↦ (q.2 : MvPolynomial (Fin (N + 1)) K))
                  (p :: rest)} := by
          change (L.toIdeal ⊔ Ideal.span {(p.2 : MvPolynomial (Fin (N + 1)) K)}) ⊔ _ = _
          rw [sup_assoc, ← Ideal.span_union, Set.singleton_union, hset]
        exact heq ▸ hj

/-- Every homogeneous ideal in a Noetherian `ℕ`-graded ring is generated by a finite list of
homogeneous elements. -/
theorem exists_homogeneous_generators {A σ : Type*} [CommRing A] [IsNoetherianRing A]
    [SetLike σ A] [AddSubgroupClass σ A] (𝒜 : ℕ → σ) [GradedRing 𝒜]
    (I : HomogeneousIdeal 𝒜) :
    ∃ gs : List (Σ e : ℕ, 𝒜 e),
      I.toIdeal = Ideal.span {a : A | a ∈ gs.map fun p ↦ (p.2 : A)} := by
  classical
  obtain ⟨S, hS⟩ := IsNoetherian.noetherian I.toIdeal
  let T : Finset (Σ e : ℕ, 𝒜 e) :=
    S.biUnion fun f ↦ (DirectSum.decompose 𝒜 f).support.attach.image fun i ↦
      ⟨i.1, DirectSum.decompose 𝒜 f i.1⟩
  refine ⟨T.toList, le_antisymm ?_ ?_⟩
  · rw [← hS, Ideal.span_le]
    intro f hf
    rw [← DirectSum.sum_support_decompose 𝒜 f]
    refine Ideal.sum_mem _ fun i hi ↦ Ideal.subset_span ?_
    simp only [Set.mem_ofPred_eq, List.mem_map, Finset.mem_toList, T,
      Finset.mem_biUnion, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists]
    exact ⟨⟨i, DirectSum.decompose 𝒜 f i⟩, ⟨f, hf, i, hi, rfl⟩, rfl⟩
  · rw [Ideal.span_le]
    intro x hx
    simp only [Set.mem_ofPred_eq, List.mem_map, Finset.mem_toList, T,
      Finset.mem_biUnion, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists] at hx
    obtain ⟨⟨e, a⟩, ⟨f, hf, i, _, hEq⟩, rfl⟩ := hx
    cases hEq
    have hfI : f ∈ I.toIdeal := hS ▸ Ideal.subset_span hf
    exact I.isHomogeneous e hfI

/-- Concatenation helper for cyclic homogeneous chains. -/
private lemma concat_cyclic_chains {K : Type u} [Field K] {N : ℕ}
    {I J M : HomogeneousIdeal (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) K)}
    {P : HomogeneousIdeal (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) K) → Prop}
    (h1 : ∃ (t : ℕ)
      (Ls : Fin (t + 1) → HomogeneousIdeal (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) K))
      (es : Fin t → ℕ) (g : Fin t → MvPolynomial (Fin (N + 1)) K)
      (Cs : Fin t → HomogeneousIdeal (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) K)),
      Ls 0 = I ∧ Ls (Fin.last t) = J ∧
      (∀ k : Fin t, g k ∈ MvPolynomial.homogeneousSubmodule (Fin (N + 1)) K (es k)) ∧
      (∀ k : Fin t, (Ls k.succ).toIdeal = (Ls k.castSucc).toIdeal ⊔ Ideal.span {g k}) ∧
      (∀ k : Fin t, (Cs k).toIdeal = (Ls k.castSucc).toIdeal.colon (Ideal.span {g k})) ∧
      (∀ k : Fin t, P (Cs k)))
    (h2 : ∃ (t : ℕ)
      (Ls : Fin (t + 1) → HomogeneousIdeal (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) K))
      (es : Fin t → ℕ) (g : Fin t → MvPolynomial (Fin (N + 1)) K)
      (Cs : Fin t → HomogeneousIdeal (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) K)),
      Ls 0 = J ∧ Ls (Fin.last t) = M ∧
      (∀ k : Fin t, g k ∈ MvPolynomial.homogeneousSubmodule (Fin (N + 1)) K (es k)) ∧
      (∀ k : Fin t, (Ls k.succ).toIdeal = (Ls k.castSucc).toIdeal ⊔ Ideal.span {g k}) ∧
      (∀ k : Fin t, (Cs k).toIdeal = (Ls k.castSucc).toIdeal.colon (Ideal.span {g k})) ∧
      (∀ k : Fin t, P (Cs k))) :
    ∃ (t : ℕ)
      (Ls : Fin (t + 1) → HomogeneousIdeal (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) K))
      (es : Fin t → ℕ) (g : Fin t → MvPolynomial (Fin (N + 1)) K)
      (Cs : Fin t → HomogeneousIdeal (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) K)),
      Ls 0 = I ∧ Ls (Fin.last t) = M ∧
      (∀ k : Fin t, g k ∈ MvPolynomial.homogeneousSubmodule (Fin (N + 1)) K (es k)) ∧
      (∀ k : Fin t, (Ls k.succ).toIdeal = (Ls k.castSucc).toIdeal ⊔ Ideal.span {g k}) ∧
      (∀ k : Fin t, (Cs k).toIdeal = (Ls k.castSucc).toIdeal.colon (Ideal.span {g k})) ∧
      (∀ k : Fin t, P (Cs k)) := by
  rcases h1 with ⟨t₁, L₁, e₁, g₁, C₁, h10, h1last, h1deg, h1step, h1col, h1P⟩
  rcases h2 with ⟨t₂, L₂, e₂, g₂, C₂, h20, h2last, h2deg, h2step, h2col, h2P⟩
  let Ls : Fin (t₁ + t₂ + 1) →
      HomogeneousIdeal (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) K) :=
    fun k ↦ if h : k.1 ≤ t₁ then L₁ ⟨k.1, by omega⟩ else L₂ ⟨k.1 - t₁, by omega⟩
  let es : Fin (t₁ + t₂) → ℕ :=
    fun k ↦ if h : k.1 < t₁ then e₁ ⟨k.1, h⟩ else e₂ ⟨k.1 - t₁, by omega⟩
  let g : Fin (t₁ + t₂) → MvPolynomial (Fin (N + 1)) K :=
    fun k ↦ if h : k.1 < t₁ then g₁ ⟨k.1, h⟩ else g₂ ⟨k.1 - t₁, by omega⟩
  let Cs : Fin (t₁ + t₂) →
      HomogeneousIdeal (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) K) :=
    fun k ↦ if h : k.1 < t₁ then C₁ ⟨k.1, h⟩ else C₂ ⟨k.1 - t₁, by omega⟩
  refine ⟨t₁ + t₂, Ls, es, g, Cs, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [Ls, h10]
  · simp only [Ls, Fin.val_last]
    split_ifs with h
    · have ht2 : t₂ = 0 := by omega
      subst ht2
      have h12 : L₁ ⟨t₁ + 0, by omega⟩ = L₁ (Fin.last t₁) :=
        congrArg L₁ (Fin.ext (by simp))
      rw [h12, h1last, ← h20]
      exact h2last
    · have hsub : t₁ + t₂ - t₁ = t₂ := by omega
      convert h2last using 2
      exact Fin.ext hsub
  · intro k
    simp only [es, g]
    split_ifs with h
    · exact h1deg ⟨k.1, h⟩
    · exact h2deg ⟨k.1 - t₁, by omega⟩
  · intro k
    simp only [Ls, g, Fin.val_succ, Fin.val_castSucc]
    by_cases h : k.1 < t₁
    · rw [dite_eq_left_of_eq_true (eq_true (by omega)),
        dite_eq_left_of_eq_true (eq_true (by omega)),
        dite_eq_left_of_eq_true (eq_true h)]
      exact h1step ⟨k.1, h⟩
    · rw [dite_eq_right_of_eq_false (eq_false (by omega)),
        dite_eq_right_of_eq_false (eq_false h)]
      by_cases heq : k.1 = t₁
      · rw [dite_eq_left_of_eq_true (eq_true (by omega))]
        have hL1 : L₁ ⟨k.1, by omega⟩ = L₂ 0 := by
          have : (⟨k.1, by omega⟩ : Fin (t₁ + 1)) = Fin.last t₁ := Fin.ext heq
          rw [this, h1last, h20]
        rw [hL1]
        have hidx : (⟨k.1 + 1 - t₁, by omega⟩ : Fin (t₂ + 1)) =
            (⟨k.1 - t₁, by omega⟩ : Fin t₂).succ :=
          Fin.ext (by simp; omega)
        have hidx0 : (0 : Fin (t₂ + 1)) = (⟨k.1 - t₁, by omega⟩ : Fin t₂).castSucc :=
          Fin.ext (by simp; omega)
        rw [hidx, hidx0]
        exact h2step ⟨k.1 - t₁, by omega⟩
      · rw [dite_eq_right_of_eq_false (eq_false (by omega))]
        have hidx : (⟨k.1 + 1 - t₁, by omega⟩ : Fin (t₂ + 1)) =
            (⟨k.1 - t₁, by omega⟩ : Fin t₂).succ :=
          Fin.ext (by simp; omega)
        have hidx0 : (⟨k.1 - t₁, by omega⟩ : Fin (t₂ + 1)) =
            (⟨k.1 - t₁, by omega⟩ : Fin t₂).castSucc := Fin.ext rfl
        rw [hidx, hidx0]
        exact h2step ⟨k.1 - t₁, by omega⟩
  · intro k
    simp only [Ls, g, Cs, Fin.val_castSucc]
    by_cases h : k.1 < t₁
    · rw [dite_eq_left_of_eq_true (eq_true h),
        dite_eq_left_of_eq_true (eq_true (by omega)),
        dite_eq_left_of_eq_true (eq_true h)]
      exact h1col ⟨k.1, h⟩
    · rw [dite_eq_right_of_eq_false (eq_false h),
        dite_eq_right_of_eq_false (eq_false h)]
      by_cases heq : k.1 = t₁
      · rw [dite_eq_left_of_eq_true (eq_true (by omega))]
        have hL1 : L₁ ⟨k.1, by omega⟩ = L₂ 0 := by
          have : (⟨k.1, by omega⟩ : Fin (t₁ + 1)) = Fin.last t₁ := Fin.ext heq
          rw [this, h1last, h20]
        rw [hL1]
        have hidx0 : (0 : Fin (t₂ + 1)) = (⟨k.1 - t₁, by omega⟩ : Fin t₂).castSucc :=
          Fin.ext (by simp; omega)
        rw [hidx0]
        exact h2col ⟨k.1 - t₁, by omega⟩
      · rw [dite_eq_right_of_eq_false (eq_false (by omega))]
        have hidx0 : (⟨k.1 - t₁, by omega⟩ : Fin (t₂ + 1)) =
            (⟨k.1 - t₁, by omega⟩ : Fin t₂).castSucc := Fin.ext rfl
        rw [hidx0]
        exact h2col ⟨k.1 - t₁, by omega⟩
  · intro k
    simp only [Cs]
    split_ifs with h
    · exact h1P ⟨k.1, h⟩
    · exact h2P ⟨k.1 - t₁, by omega⟩

/-- **Homogeneous cyclic chain theorem**: every homogeneous ideal `I` of `K[X₀, …, X_N]`
connects to `⊤` by a finite chain of single-generator homogeneous extensions
`L_{k+1} = L_k + ⟨g_k⟩` whose colon ideals `C_k = (L_k : g_k)` are either homogeneous primes
containing `I` or have Krull dimension strictly smaller than `K[X] / I`. -/
theorem exists_homogeneous_cyclic_chain {K : Type u} [Field K] {N : ℕ}
    (I : HomogeneousIdeal (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) K)) :
    ∃ (t : ℕ)
      (Ls : Fin (t + 1) → HomogeneousIdeal (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) K))
      (es : Fin t → ℕ)
      (g : Fin t → MvPolynomial (Fin (N + 1)) K)
      (Cs : Fin t → HomogeneousIdeal (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) K)),
      Ls 0 = I ∧
      Ls (Fin.last t) = ⊤ ∧
      (∀ k : Fin t, g k ∈ MvPolynomial.homogeneousSubmodule (Fin (N + 1)) K (es k)) ∧
      (∀ k : Fin t, (Ls k.succ).toIdeal = (Ls k.castSucc).toIdeal ⊔ Ideal.span {g k}) ∧
      (∀ k : Fin t, (Cs k).toIdeal = (Ls k.castSucc).toIdeal.colon (Ideal.span {g k})) ∧
      (∀ k : Fin t,
        ((Cs k).toIdeal.IsPrime ∧ I ≤ Cs k) ∨
        ringKrullDim (MvPolynomial (Fin (N + 1)) K ⧸ (Cs k).toIdeal) + 1 ≤
          ringKrullDim (MvPolynomial (Fin (N + 1)) K ⧸ I.toIdeal)) := by
  classical
  let 𝒜 := MvPolynomial.homogeneousSubmodule (Fin (N + 1)) K
  let PProp : HomogeneousIdeal 𝒜 → Prop := fun C ↦
    (C.toIdeal.IsPrime ∧ I ≤ C) ∨
      ringKrullDim (MvPolynomial (Fin (N + 1)) K ⧸ C.toIdeal) + 1 ≤
        ringKrullDim (MvPolynomial (Fin (N + 1)) K ⧸ I.toIdeal)
  obtain ⟨qs, hqs_mem, hqs_le⟩ := ideal_prod_list_le_of_radical_pow_le I.toIdeal
  have haux : ∀ (l : List (Ideal (MvPolynomial (Fin (N + 1)) K))),
      (∀ Q ∈ l, Q ∈ I.toIdeal.minimalPrimes) →
      ∀ (L : HomogeneousIdeal 𝒜), I ≤ L → l.prod ≤ L.toIdeal →
      ∃ (t : ℕ) (Ls : Fin (t + 1) → HomogeneousIdeal 𝒜) (es : Fin t → ℕ)
        (g : Fin t → MvPolynomial (Fin (N + 1)) K) (Cs : Fin t → HomogeneousIdeal 𝒜),
        Ls 0 = L ∧ Ls (Fin.last t) = ⊤ ∧
        (∀ k : Fin t, g k ∈ 𝒜 (es k)) ∧
        (∀ k : Fin t, (Ls k.succ).toIdeal = (Ls k.castSucc).toIdeal ⊔ Ideal.span {g k}) ∧
        (∀ k : Fin t, (Cs k).toIdeal = (Ls k.castSucc).toIdeal.colon (Ideal.span {g k})) ∧
        (∀ k : Fin t, PProp (Cs k)) := by
    intro l
    induction l with
    | nil =>
      intro _ L _ htop
      have hLtop : L = ⊤ :=
        HomogeneousIdeal.toIdeal_injective (top_le_iff.mp (by simpa using htop))
      refine ⟨0, fun _ ↦ L, Fin.elim0, Fin.elim0, Fin.elim0, rfl, hLtop,
        fun k ↦ Fin.elim0 k, fun k ↦ Fin.elim0 k, fun k ↦ Fin.elim0 k,
        fun k ↦ Fin.elim0 k⟩
    | cons Q rest ih =>
      intro hmem L hIL hprod
      have hQmin : Q ∈ I.toIdeal.minimalPrimes := hmem Q (List.mem_cons_self ..)
      have hQprime : Q.IsPrime := hQmin.1.1
      have hIQ : I.toIdeal ≤ Q := hQmin.1.2
      have hQhom : Q.IsHomogeneous 𝒜 :=
        isHomogeneous_of_mem_minimalPrimes 𝒜 I.isHomogeneous hQmin
      have hrest_hom : rest.prod.IsHomogeneous 𝒜 := by
        have : ∀ l' : List (Ideal (MvPolynomial (Fin (N + 1)) K)),
            (∀ Q' ∈ l', Q'.IsHomogeneous 𝒜) → l'.prod.IsHomogeneous 𝒜 := by
          intro l'
          induction l' with
          | nil =>
            intro _
            simpa using (⊤ : HomogeneousIdeal 𝒜).isHomogeneous
          | cons A B ihB =>
            intro hAB
            simpa only [List.prod_cons] using
              (hAB A (List.mem_cons_self ..)).mul
                (ihB fun Q' hQ' ↦ hAB Q' (List.mem_cons_of_mem _ hQ'))
        exact this rest fun Q' hQ' ↦
          isHomogeneous_of_mem_minimalPrimes 𝒜 I.isHomogeneous
            (hmem Q' (List.mem_cons_of_mem _ hQ'))
      let J : HomogeneousIdeal 𝒜 := ⟨L.toIdeal ⊔ rest.prod, L.isHomogeneous.sup hrest_hom⟩
      have hQJ : Q * J.toIdeal ≤ L.toIdeal := by
        rw [show J.toIdeal = L.toIdeal ⊔ rest.prod from rfl, Ideal.mul_sup]
        refine sup_le Ideal.mul_le_right ?_
        simpa only [List.prod_cons] using hprod
      obtain ⟨gs, hgs⟩ := exists_homogeneous_generators 𝒜 ⟨rest.prod, hrest_hom⟩
      obtain ⟨t₁, Ls₁, es₁, g₁, Cs₁, h10, h1last, h1deg, h1step, h1col, h1mem⟩ :=
        exists_cyclic_chain_of_gens L gs
      have h1last' : Ls₁ (Fin.last t₁) = J := by
        apply HomogeneousIdeal.toIdeal_injective
        rw [h1last, ← hgs]
      have hLmono : ∀ k : Fin (t₁ + 1), L ≤ Ls₁ k := by
        intro k
        induction k using Fin.induction with
        | zero => rw [h10]
        | succ j ihj =>
          exact ihj.trans (by
            change (Ls₁ j.castSucc).toIdeal ≤ (Ls₁ j.succ).toIdeal
            rw [h1step j]; exact le_sup_left)
      have h1P : ∀ k : Fin t₁, PProp (Cs₁ k) := by
        intro k
        have hQle : Q ≤ (Cs₁ k).toIdeal := by
          intro q hq
          rw [h1col k, Ideal.mem_colon_span_singleton]
          have hgkJ : g₁ k ∈ J.toIdeal := by
            have := h1mem k
            rwa [← hgs] at this
          have hmemL : q * g₁ k ∈ L.toIdeal := hQJ (Ideal.mul_mem_mul hq hgkJ)
          exact hLmono k.castSucc hmemL
        by_cases hEq : (Cs₁ k).toIdeal = Q
        · left
          exact ⟨hEq ▸ hQprime, by
            change I.toIdeal ≤ (Cs₁ k).toIdeal; rw [hEq]; exact hIQ⟩
        · right
          have hlt : Q < (Cs₁ k).toIdeal := lt_of_le_of_ne hQle (Ne.symm hEq)
          have hstep1 : ringKrullDim (MvPolynomial (Fin (N + 1)) K ⧸ (Cs₁ k).toIdeal) + 1 ≤
              ringKrullDim (MvPolynomial (Fin (N + 1)) K ⧸ Q) :=
            TauCeti.ringKrullDim_quotient_add_one_le_of_lt hlt
          have hstep2 : ringKrullDim (MvPolynomial (Fin (N + 1)) K ⧸ Q) ≤
              ringKrullDim (MvPolynomial (Fin (N + 1)) K ⧸ I.toIdeal) :=
            ringKrullDim_le_of_surjective _ (Ideal.Quotient.factor_surjective hIQ)
          exact hstep1.trans hstep2
      have h2 := ih (fun Q' hQ' ↦ hmem Q' (List.mem_cons_of_mem _ hQ')) J
        (hIL.trans (le_sup_left : L.toIdeal ≤ L.toIdeal ⊔ rest.prod))
        (le_sup_right : rest.prod ≤ L.toIdeal ⊔ rest.prod)
      exact concat_cyclic_chains
        ⟨t₁, Ls₁, es₁, g₁, Cs₁, h10, h1last', h1deg, h1step, h1col, h1P⟩ h2
  exact haux qs hqs_mem I le_rfl hqs_le

end HomogeneousChain

/-! ### 2. Homogeneous Noether Normalization and Weighted Characteristic Polynomials -/

section HomogeneousNoether

/-- The homogeneous linear shear sending `X 0 ↦ X 0` and
`X i ↦ X i + a i • X 0` for `i ≠ 0`. -/
private noncomputable def homogeneousShear {K : Type u} [CommRing K] {m : ℕ}
    (a : Fin (m + 1) → K) :
    MvPolynomial (Fin (m + 1)) K →ₐ[K] MvPolynomial (Fin (m + 1)) K :=
  MvPolynomial.aeval fun i ↦
    if i = 0 then MvPolynomial.X 0 else MvPolynomial.X i + MvPolynomial.C (a i) * MvPolynomial.X 0

/-- The inverse of `homogeneousShear a` is `homogeneousShear (fun i ↦ -a i)`. -/
private noncomputable def homogeneousShearEquiv {K : Type u} [CommRing K] {m : ℕ}
    (a : Fin (m + 1) → K) :
    MvPolynomial (Fin (m + 1)) K ≃ₐ[K] MvPolynomial (Fin (m + 1)) K :=
  AlgEquiv.ofAlgHom (homogeneousShear a) (homogeneousShear fun i ↦ -a i)
    (by
      apply MvPolynomial.algHom_ext
      intro i
      simp only [AlgHom.comp_apply, AlgHom.id_apply, homogeneousShear, MvPolynomial.aeval_X]
      split_ifs with hi
      · simp [hi]
      · simp [hi, map_add, map_mul, map_neg])
    (by
      apply MvPolynomial.algHom_ext
      intro i
      simp only [AlgHom.comp_apply, AlgHom.id_apply, homogeneousShear, MvPolynomial.aeval_X]
      split_ifs with hi
      · simp [hi]
      · simp [hi, map_add, map_mul, map_neg])

/-- `homogeneousShear a` preserves total-degree homogeneity. -/
private theorem homogeneousShear_mem_homogeneousSubmodule {K : Type u} [CommRing K] {m d : ℕ}
    (a : Fin (m + 1) → K) {f : MvPolynomial (Fin (m + 1)) K}
    (hf : f ∈ MvPolynomial.homogeneousSubmodule (Fin (m + 1)) K d) :
    homogeneousShear a f ∈ MvPolynomial.homogeneousSubmodule (Fin (m + 1)) K d := by
  change (homogeneousShear a f).IsHomogeneous d
  change f.IsHomogeneous d at hf
  rw [MvPolynomial.as_sum f, map_sum]
  refine MvPolynomial.IsHomogeneous.sum _ _ _ fun s hs ↦ ?_
  have hsd : ∑ i ∈ s.support, s i = d := by
    have hcoeff : f.coeff s ≠ 0 := MvPolynomial.mem_support_iff.mp hs
    have hdeg := hf hcoeff
    simpa [Finsupp.weight_apply, Finsupp.sum] using hdeg
  have hC_map : homogeneousShear a (MvPolynomial.C (f.coeff s)) = MvPolynomial.C (f.coeff s) := by
    simp [homogeneousShear]
  rw [MvPolynomial.monomial_eq, map_mul, hC_map]
  have hC : (MvPolynomial.C (f.coeff s) : MvPolynomial (Fin (m + 1)) K).IsHomogeneous 0 :=
    MvPolynomial.isHomogeneous_C _ _
  have hprod : (homogeneousShear a (s.prod fun i k ↦ MvPolynomial.X i ^ k)).IsHomogeneous d := by
    rw [Finsupp.prod, map_prod]
    rw [← hsd]
    refine MvPolynomial.IsHomogeneous.prod _ _ _ fun i _ ↦ ?_
    rw [map_pow]
    have h1 : (homogeneousShear a (MvPolynomial.X i)).IsHomogeneous 1 := by
      simp only [homogeneousShear, MvPolynomial.aeval_X]
      split_ifs
      · exact MvPolynomial.isHomogeneous_X K 0
      · refine (MvPolynomial.isHomogeneous_X K i).add ?_
        simpa using (MvPolynomial.isHomogeneous_C _ (a i)).mul (MvPolynomial.isHomogeneous_X K 0)
    simpa [one_mul] using h1.pow (s i)
  simpa using hC.mul hprod

/-- Evaluating `homogeneousShear a f` at `e₀ = (1, 0, …, 0)` equals `eval a f` when
`a 0 = 1`. -/
private theorem eval_single_zero_homogeneousShear {K : Type u} [CommRing K] {m : ℕ}
    {a : Fin (m + 1) → K} (ha0 : a 0 = 1) (f : MvPolynomial (Fin (m + 1)) K) :
    MvPolynomial.eval (Pi.single 0 (1 : K)) (homogeneousShear a f) = MvPolynomial.eval a f := by
  have hcomp : (MvPolynomial.aeval (R := K) (Pi.single 0 (1 : K))).comp (homogeneousShear a) =
      MvPolynomial.aeval a := by
    apply MvPolynomial.algHom_ext
    intro i
    simp only [AlgHom.comp_apply, homogeneousShear, MvPolynomial.aeval_X]
    split_ifs with hi
    · subst hi; simp [ha0]
    · simp [Pi.single_eq_of_ne hi]
  exact AlgHom.congr_fun hcomp f

/-- For a homogeneous polynomial `g` of degree `D` in `m + 1` variables, its `finSuccEquiv` image
has `natDegree ≤ D` and degree-`D` coefficient `C (eval (Pi.single 0 1) g)`. -/
private lemma finSuccEquiv_coeff_eq_C_eval_single_zero {K : Type u} [CommRing K] {m D : ℕ}
    {g : MvPolynomial (Fin (m + 1)) K} (hg : g.IsHomogeneous D) :
    ((MvPolynomial.finSuccEquiv K m g).coeff D =
        MvPolynomial.C (MvPolynomial.eval (Pi.single 0 (1 : K)) g)) ∧
      (∀ k > D, (MvPolynomial.finSuccEquiv K m g).coeff k = 0) := by
  have heval : MvPolynomial.eval (Pi.single 0 (1 : K)) g = g.coeff (Finsupp.single 0 D) := by
    rw [MvPolynomial.eval_eq', Finset.sum_eq_single (Finsupp.single 0 D)]
    · rw [Finset.prod_eq_one, mul_one]
      intro i _
      by_cases hi : i = 0
      · subst hi; simp
      · simp [Finsupp.single_eq_of_ne hi]
    · intro s hs hne
      have hsd : ∑ i ∈ s.support, s i = D := by
        simpa [Finsupp.weight_apply, Finsupp.sum] using hg (MvPolynomial.mem_support_iff.mp hs)
      have hex : ∃ j : Fin (m + 1), j ≠ 0 ∧ s j ≠ 0 := by
        by_contra hall
        push Not at hall
        apply hne
        ext j
        by_cases hj : j = 0
        · subst hj
          have hsub : s.support ⊆ {0} := fun i hi ↦ by
            by_contra hi0
            exact (Finsupp.mem_support_iff.mp hi) (hall i (Finset.notMem_singleton.mp hi0))
          have h0 : s 0 = D := by
            have := Finset.sum_subset hsub (fun i _ hi ↦ Finsupp.notMem_support_iff.mp hi)
            rw [Finset.sum_singleton] at this
            omega
          simp [h0]
        · simp [hall j hj, Finsupp.single_eq_of_ne hj]
      obtain ⟨j, hj0, hjs⟩ := hex
      have hzero :
          (∏ i : Fin (m + 1),
            ((Pi.single (0 : Fin (m + 1)) (1 : K) : Fin (m + 1) → K) i) ^ s i) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ j)
          (by simp [Pi.single_eq_of_ne hj0, zero_pow hjs])
      rw [hzero, mul_zero]
    · intro hnot
      rw [MvPolynomial.notMem_support_iff.mp hnot, zero_mul]
  constructor
  · ext s
    rw [MvPolynomial.finSuccEquiv_coeff_coeff, MvPolynomial.coeff_C]
    split_ifs with hs
    · subst hs
      rw [heval]
      congr 1
      ext i
      refine Fin.cases ?_ ?_ i <;> simp
    · have hne_deg : ∑ i ∈ (Finsupp.cons D s).support, (Finsupp.cons D s) i ≠ D := by
        have hpos : ∃ j : Fin m, s j ≠ 0 := by
          by_contra h0
          push Not at h0
          exact hs (Finsupp.ext fun j ↦ (h0 j).symm)
        obtain ⟨j, hj⟩ := hpos
        have hsum : ∑ i ∈ (Finsupp.cons D s).support, (Finsupp.cons D s) i ≥ D + 1 := by
          have h0 : (Finsupp.cons D s) 0 = D := Finsupp.cons_zero D s
          have hj' : (Finsupp.cons D s) j.succ = s j := Finsupp.cons_succ j D s
          have hmem : j.succ ∈ (Finsupp.cons D s).support :=
            Finsupp.mem_support_iff.mpr (by rwa [hj'])
          by_cases hD0 : D = 0
          · have hle : (Finsupp.cons D s) j.succ ≤
                ∑ i ∈ (Finsupp.cons D s).support, (Finsupp.cons D s) i :=
              Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hmem
            omega
          · have h0mem : (0 : Fin (m + 1)) ∈ (Finsupp.cons D s).support :=
              Finsupp.mem_support_iff.mpr (by rwa [h0])
            have hpair : ({0, j.succ} : Finset (Fin (m + 1))) ⊆ (Finsupp.cons D s).support := by
              intro i hi
              simp only [Finset.mem_insert, Finset.mem_singleton] at hi
              rcases hi with rfl | rfl <;> assumption
            have hle := Finset.sum_le_sum_of_subset (f := fun i ↦ (Finsupp.cons D s) i) hpair
            rw [Finset.sum_pair (Fin.succ_ne_zero j).symm, h0, hj'] at hle
            omega
        omega
      by_contra hnz
      have hwt : ∑ i ∈ (Finsupp.cons D s).support, (Finsupp.cons D s) i = D := by
        simpa [Finsupp.weight_apply, Finsupp.sum] using hg hnz
      exact hne_deg hwt
  · intro k hk
    ext s
    rw [MvPolynomial.finSuccEquiv_coeff_coeff, AddMonoidAlgebra.coeff_zero]
    by_contra hnz
    have hdeg := hg hnz
    have hle : k ≤ ∑ i ∈ (Finsupp.cons k s).support, (Finsupp.cons k s) i := by
      have h0mem : (0 : Fin (m + 1)) ∈ (Finsupp.cons k s).support :=
        Finsupp.mem_support_iff.mpr (by rw [Finsupp.cons_zero]; omega)
      have := Finset.single_le_sum (f := fun i ↦ (Finsupp.cons k s) i)
        (fun _ _ ↦ Nat.zero_le _) h0mem
      simpa using this
    have hsum : ∑ i ∈ (Finsupp.cons k s).support, (Finsupp.cons k s) i = D := by
      simpa [Finsupp.weight_apply, Finsupp.sum] using hdeg
    omega

/-- **Homogeneous Noether normalization over an infinite field**: for any proper homogeneous
ideal `I` of `K[X₀, …, X_{n-1}]` over an infinite field `K`, there exist `s ≤ n` and
degree-`1` forms `y₀, …, y_{s-1}` giving an injective integral graded `K`-algebra map
`K[Y₀, …, Y_{s-1}] ↪ K[X]/I`, and `ringKrullDim (K[X]/I) = s`. -/
theorem exists_homogeneous_noether_normalization {K : Type u} [Field K] [Infinite K]
    {n : ℕ} (I : HomogeneousIdeal (MvPolynomial.homogeneousSubmodule (Fin n) K))
    (hI : I.toIdeal ≠ ⊤) :
    ∃ (s : ℕ) (_ : s ≤ n) (y : Fin s → MvPolynomial (Fin n) K),
      (∀ t, y t ∈ MvPolynomial.homogeneousSubmodule (Fin n) K 1) ∧
      Function.Injective
        ((Ideal.Quotient.mkₐ K I.toIdeal).comp (MvPolynomial.aeval y)) ∧
      ((Ideal.Quotient.mkₐ K I.toIdeal).comp (MvPolynomial.aeval y)).IsIntegral ∧
      (∀ m f, f ∈ MvPolynomial.homogeneousSubmodule (Fin s) K m →
        ((Ideal.Quotient.mkₐ K I.toIdeal).comp (MvPolynomial.aeval y)) f ∈
          I.quotientGrading m) ∧
      ringKrullDim (MvPolynomial (Fin n) K ⧸ I.toIdeal) = (s : WithBot ℕ∞) := by
  classical
  have hmain : ∀ (n : ℕ) (I : HomogeneousIdeal (MvPolynomial.homogeneousSubmodule (Fin n) K)),
      I.toIdeal ≠ ⊤ →
      ∃ (s : ℕ) (_ : s ≤ n) (y : Fin s → MvPolynomial (Fin n) K),
        (∀ t, y t ∈ MvPolynomial.homogeneousSubmodule (Fin n) K 1) ∧
        Function.Injective
          ((Ideal.Quotient.mkₐ K I.toIdeal).comp (MvPolynomial.aeval y)) ∧
        ((Ideal.Quotient.mkₐ K I.toIdeal).comp (MvPolynomial.aeval y)).IsIntegral := by
    intro n
    induction n with
    | zero =>
      intro I hI
      have hid0 : ∀ p : MvPolynomial (Fin 0) K,
          MvPolynomial.aeval (R := K) (Fin.elim0 : Fin 0 → MvPolynomial (Fin 0) K) p = p := by
        intro p
        rw [MvPolynomial.eq_C_of_isEmpty p]
        simp
      refine ⟨0, le_rfl, Fin.elim0, fun t ↦ Fin.elim0 t, ?_, ?_⟩
      · intro a b hab
        have hsub : a - b ∈ I.toIdeal := by
          apply Ideal.Quotient.eq.mp
          rw [AlgHom.comp_apply, AlgHom.comp_apply, hid0, hid0] at hab
          exact hab
        have hC : a - b = MvPolynomial.C ((a - b).coeff 0) :=
          MvPolynomial.eq_C_of_isEmpty (a - b)
        by_contra hne
        have hc : (a - b).coeff 0 ≠ 0 :=
          fun h0 ↦ hne (sub_eq_zero.mp (by rw [hC, h0, map_zero]))
        have h1 : (1 : MvPolynomial (Fin 0) K) ∈ I.toIdeal := by
          have hmul := I.toIdeal.mul_mem_left (MvPolynomial.C ((a - b).coeff 0)⁻¹) hsub
          have hmul_eq : MvPolynomial.C ((a - b).coeff 0)⁻¹ * (a - b) = 1 := by
            conv_lhs => rhs; rw [hC]
            rw [← map_mul, inv_mul_cancel₀ hc, map_one]
          rwa [hmul_eq] at hmul
        exact hI ((Ideal.eq_top_iff_one _).mpr h1)
      · have hsurj : Function.Surjective
            ((Ideal.Quotient.mkₐ K I.toIdeal).comp (MvPolynomial.aeval (Fin.elim0 :
              Fin 0 → MvPolynomial (Fin 0) K))) := by
          intro q
          obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective q
          refine ⟨p, ?_⟩
          rw [AlgHom.comp_apply, hid0]
          rfl
        exact RingHom.isIntegral_of_surjective _ hsurj
    | succ m ih =>
      intro I hI
      by_cases hbot : I.toIdeal = ⊥
      · refine ⟨m + 1, le_rfl, MvPolynomial.X,
          fun t ↦ MvPolynomial.isHomogeneous_X K t, ?_, ?_⟩
        · have hid : MvPolynomial.aeval (R := K) (MvPolynomial.X : Fin (m + 1) →
              MvPolynomial (Fin (m + 1)) K) = AlgHom.id K _ := by
            apply MvPolynomial.algHom_ext; intro i; simp
          rw [hid, AlgHom.comp_id]
          exact (Ideal.Quotient.mk_bijective_iff_eq_bot I.toIdeal).mpr hbot |>.1
        · have hid : MvPolynomial.aeval (R := K) (MvPolynomial.X : Fin (m + 1) →
              MvPolynomial (Fin (m + 1)) K) = AlgHom.id K _ := by
            apply MvPolynomial.algHom_ext; intro i; simp
          rw [hid, AlgHom.comp_id]
          exact RingHom.isIntegral_of_surjective _ Ideal.Quotient.mk_surjective
      · obtain ⟨f₀, hf₀I, hf₀ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hbot
        -- Pick a nonzero homogeneous component `f` of `f₀` in `I`.
        have hex : ∃ D : ℕ,
            GradedRing.proj (MvPolynomial.homogeneousSubmodule (Fin (m + 1)) K) D f₀ ≠ 0 := by
          by_contra hall
          push Not at hall
          apply hf₀ne
          rw [← DirectSum.sum_support_decompose
            (MvPolynomial.homogeneousSubmodule (Fin (m + 1)) K) f₀]
          exact Finset.sum_eq_zero fun i _ ↦ by simpa [GradedRing.proj_apply] using hall i
        obtain ⟨D, hDne⟩ := hex
        let f := GradedRing.proj (MvPolynomial.homogeneousSubmodule (Fin (m + 1)) K) D f₀
        have hfI : f ∈ I.toIdeal := I.isHomogeneous D hf₀I
        have hfhom : f.IsHomogeneous D :=
          (DirectSum.decompose (MvPolynomial.homogeneousSubmodule (Fin (m + 1)) K) f₀ D).2
        have hDpos : 0 < D := by
          by_contra hD0
          have h0 : D = 0 := by omega
          subst h0
          have hfC : f = MvPolynomial.C (f.coeff 0) := by
            conv_lhs => rw [MvPolynomial.as_sum f]
            rw [Finset.sum_subset (s₂ := {0})]
            · rw [Finset.sum_singleton, MvPolynomial.C_apply]
            · intro s hs
              rw [Finset.mem_singleton]
              have hdeg := hfhom (MvPolynomial.mem_support_iff.mp hs)
              ext i
              have : s i ≤ ∑ j ∈ s.support, s j := by
                by_cases hi : i ∈ s.support
                · exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hi
                · simp [Finsupp.notMem_support_iff.mp hi]
              have hsum : ∑ j ∈ s.support, s j = 0 := by
                simpa [Finsupp.weight_apply, Finsupp.sum] using hdeg
              simp only [Finsupp.coe_zero, Pi.zero_apply]
              omega
            · intro s _ hs
              simp [MvPolynomial.notMem_support_iff.mp hs]
          change f ≠ 0 at hDne
          have hcne : f.coeff 0 ≠ 0 := fun h0 ↦ hDne (by rw [hfC, h0, map_zero])
          have h1 : (1 : MvPolynomial (Fin (m + 1)) K) ∈ I.toIdeal := by
            have hmul := I.toIdeal.mul_mem_left (MvPolynomial.C (f.coeff 0)⁻¹) hfI
            have hmul_eq : MvPolynomial.C (f.coeff 0)⁻¹ * f = 1 := by
              conv_lhs => rhs; rw [hfC]
              rw [← map_mul, inv_mul_cancel₀ hcne, map_one]
            rwa [hmul_eq] at hmul
          exact hI ((Ideal.eq_top_iff_one _).mpr h1)
        -- Find a point `a` where `eval a f ≠ 0`; some coordinate `a i₀ ≠ 0`.
        have heval : ∃ a : Fin (m + 1) → K, MvPolynomial.eval a f ≠ 0 := by
          by_contra hall
          push Not at hall
          exact hDne (MvPolynomial.funext fun a ↦ by rw [hall a, map_zero])
        obtain ⟨a₀, ha₀⟩ := heval
        have hi₀ : ∃ i₀ : Fin (m + 1), a₀ i₀ ≠ 0 := by
          by_contra hall
          push Not at hall
          have hzero : a₀ = 0 := funext hall
          rw [hzero] at ha₀
          have : MvPolynomial.eval (0 : Fin (m + 1) → K) f = 0 := by
            rw [MvPolynomial.eval_eq']
            refine Finset.sum_eq_zero fun s hs ↦ ?_
            have hsum : ∑ i ∈ s.support, s i = D := by
              simpa [Finsupp.weight_apply, Finsupp.sum] using
                hfhom (MvPolynomial.mem_support_iff.mp hs)
            have hne : s.support.Nonempty := by
              by_contra hemp
              rw [Finset.not_nonempty_iff_eq_empty] at hemp
              rw [hemp, Finset.sum_empty] at hsum
              omega
            obtain ⟨j, hj⟩ := hne
            have hprod : (∏ i : Fin (m + 1), ((0 : Fin (m + 1) → K) i) ^ s i) = 0 :=
              Finset.prod_eq_zero (Finset.mem_univ j)
                (by simp [Finsupp.mem_support_iff.mp hj])
            rw [hprod, mul_zero]
          exact ha₀ this
        obtain ⟨i₀, hi₀ne⟩ := hi₀
        -- Swap `i₀` to `0`, then rescale `a` so `a 0 = 1`, then apply `homogeneousShear a`.
        let sw : Equiv.Perm (Fin (m + 1)) := Equiv.swap 0 i₀
        let eSwap : MvPolynomial (Fin (m + 1)) K ≃ₐ[K] MvPolynomial (Fin (m + 1)) K :=
          MvPolynomial.renameEquiv K sw
        let a : Fin (m + 1) → K := fun j ↦ (a₀ i₀)⁻¹ * a₀ (sw j)
        have ha0 : a 0 = 1 := by simp [a, sw, inv_mul_cancel₀ hi₀ne]
        let e : MvPolynomial (Fin (m + 1)) K ≃ₐ[K] MvPolynomial (Fin (m + 1)) K :=
          eSwap.trans (homogeneousShearEquiv a)
        -- `e` preserves homogeneity in both directions.
        have he_hom : ∀ d p, p ∈ MvPolynomial.homogeneousSubmodule (Fin (m + 1)) K d →
            e p ∈ MvPolynomial.homogeneousSubmodule (Fin (m + 1)) K d := fun d p hp ↦
          homogeneousShear_mem_homogeneousSubmodule a
            (MvPolynomial.IsHomogeneous.rename_isHomogeneous (f := sw) hp)
        have he_symm_hom : ∀ d p, p ∈ MvPolynomial.homogeneousSubmodule (Fin (m + 1)) K d →
            e.symm p ∈ MvPolynomial.homogeneousSubmodule (Fin (m + 1)) K d := fun d p hp ↦
          MvPolynomial.IsHomogeneous.rename_isHomogeneous (f := sw.symm)
            (homogeneousShear_mem_homogeneousSubmodule (fun i ↦ -a i) hp)
        let J : Ideal (MvPolynomial (Fin (m + 1)) K) := I.toIdeal.map e.toRingHom
        have hJhom : J.IsHomogeneous (MvPolynomial.homogeneousSubmodule (Fin (m + 1)) K) := by
          intro d p hp
          obtain ⟨q, hqI, rfl⟩ :=
            (Ideal.mem_map_iff_of_surjective e.toRingHom e.surjective).mp hp
          have hproj : GradedRing.proj (MvPolynomial.homogeneousSubmodule (Fin (m + 1)) K) d (e q) =
              e (GradedRing.proj (MvPolynomial.homogeneousSubmodule (Fin (m + 1)) K) d q) := by
            have hdecomp : e q = ∑ i ∈ (DirectSum.decompose
                (MvPolynomial.homogeneousSubmodule (Fin (m + 1)) K) q).support,
                e (DirectSum.decompose (MvPolynomial.homogeneousSubmodule (Fin (m + 1)) K) q i :
                  MvPolynomial (Fin (m + 1)) K) := by
              conv_lhs => rw [← DirectSum.sum_support_decompose
                (MvPolynomial.homogeneousSubmodule (Fin (m + 1)) K) q, map_sum]
            rw [hdecomp, map_sum]
            have hterm :
                ∀ i, GradedRing.proj (MvPolynomial.homogeneousSubmodule (Fin (m + 1)) K) d
                (e (DirectSum.decompose (MvPolynomial.homogeneousSubmodule (Fin (m + 1)) K) q i :
                  MvPolynomial (Fin (m + 1)) K)) =
                if i = d then e (DirectSum.decompose
                  (MvPolynomial.homogeneousSubmodule (Fin (m + 1)) K) q i :
                  MvPolynomial (Fin (m + 1)) K) else 0 := by
              intro i
              rw [GradedRing.proj_apply,
                DirectSum.decompose_of_mem _ (he_hom i _ (DirectSum.decompose _ q i).2),
                DirectSum.coe_of_apply]
              by_cases h1 : i = d <;> simp [h1]
            simp_rw [hterm, Finset.sum_ite_eq', DFinsupp.mem_support_iff, ne_eq]
            split_ifs with h0
            · simp [GradedRing.proj_apply, h0]
            · rfl
          change GradedRing.proj (MvPolynomial.homogeneousSubmodule (Fin (m + 1)) K) d (e q) ∈ J
          rw [hproj]
          exact Ideal.mem_map_of_mem e.toRingHom (I.isHomogeneous d hqI)
        -- `g := e f ∈ J` is homogeneous of degree `D` with nonzero leading coeff in `X 0`.
        let g := e f
        have hgJ : g ∈ J := Ideal.mem_map_of_mem e.toRingHom hfI
        have hghom : g.IsHomogeneous D := he_hom D f hfhom
        have hgeval : MvPolynomial.eval (Pi.single 0 (1 : K)) g ≠ 0 := by
          have h1 : MvPolynomial.eval (Pi.single 0 (1 : K)) g =
              MvPolynomial.eval a (eSwap f) :=
            eval_single_zero_homogeneousShear ha0 (eSwap f)
          have h2 : MvPolynomial.eval a (eSwap f) =
              MvPolynomial.eval (fun i ↦ (a₀ i₀)⁻¹ * a₀ i) f := by
            change MvPolynomial.eval a (MvPolynomial.rename sw f) = _
            rw [MvPolynomial.eval_rename]
            have hfn : a ∘ sw = fun i ↦ (a₀ i₀)⁻¹ * a₀ i := by
              funext i; simp [a, sw]
            rw [hfn]
          have h3 : MvPolynomial.eval (fun i ↦ (a₀ i₀)⁻¹ * a₀ i) f =
              (a₀ i₀)⁻¹ ^ D * MvPolynomial.eval a₀ f := by
            rw [MvPolynomial.eval_eq', MvPolynomial.eval_eq', Finset.mul_sum]
            refine Finset.sum_congr rfl fun s hs ↦ ?_
            have hsd : ∑ i : Fin (m + 1), s i = D := by
              rw [← Finset.sum_subset (Finset.subset_univ s.support)
                (fun i _ hi ↦ Finsupp.notMem_support_iff.mp hi)]
              simpa [Finsupp.weight_apply, Finsupp.sum] using
                hfhom (MvPolynomial.mem_support_iff.mp hs)
            simp_rw [mul_pow]
            rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hsd]
            ring
          rw [h1, h2, h3]
          exact mul_ne_zero (pow_ne_zero D (inv_ne_zero hi₀ne)) ha₀
        -- Pull back `J` along `ι : K[X_0,...,X_{m-1}] → K[X_0,...,X_m]` (`X_j ↦ X_{j+1}`).
        let ι : MvPolynomial (Fin m) K →ₐ[K] MvPolynomial (Fin (m + 1)) K :=
          MvPolynomial.rename Fin.succ
        let I' : HomogeneousIdeal (MvPolynomial.homogeneousSubmodule (Fin m) K) :=
          ⟨J.comap ι.toRingHom, by
            intro d p hp
            have hιp : ι p ∈ J := hp
            have hproj : ι (GradedRing.proj (MvPolynomial.homogeneousSubmodule (Fin m) K) d p) =
                GradedRing.proj (MvPolynomial.homogeneousSubmodule (Fin (m + 1)) K) d (ι p) := by
              conv_rhs => rw [← DirectSum.sum_support_decompose
                (MvPolynomial.homogeneousSubmodule (Fin m) K) p, map_sum, map_sum]
              have hterm : ∀ i,
                  GradedRing.proj (MvPolynomial.homogeneousSubmodule (Fin (m + 1)) K) d
                    (ι (DirectSum.decompose (MvPolynomial.homogeneousSubmodule (Fin m) K) p i :
                      MvPolynomial (Fin m) K)) =
                  if i = d then ι (DirectSum.decompose
                    (MvPolynomial.homogeneousSubmodule (Fin m) K) p i :
                    MvPolynomial (Fin m) K) else 0 := by
                intro i
                have hmem :
                    ι (DirectSum.decompose (MvPolynomial.homogeneousSubmodule (Fin m) K) p i :
                      MvPolynomial (Fin m) K) ∈
                      MvPolynomial.homogeneousSubmodule (Fin (m + 1)) K i :=
                  MvPolynomial.IsHomogeneous.rename_isHomogeneous (f := Fin.succ)
                    (DirectSum.decompose (MvPolynomial.homogeneousSubmodule (Fin m) K) p i).2
                rw [GradedRing.proj_apply, DirectSum.decompose_of_mem _ hmem,
                  DirectSum.coe_of_apply]
                by_cases h1 : i = d <;> simp [h1]
              simp_rw [hterm, Finset.sum_ite_eq', DFinsupp.mem_support_iff, ne_eq]
              split_ifs with h0
              · simp [GradedRing.proj_apply, h0]
              · rfl
            change ι (GradedRing.proj (MvPolynomial.homogeneousSubmodule (Fin m) K) d p) ∈ J
            rw [hproj]
            exact hJhom d hιp⟩
        have hI'top : I'.toIdeal ≠ ⊤ := by
          intro htop
          have h1 : (1 : MvPolynomial (Fin (m + 1)) K) ∈ J := by
            have h1' : (1 : MvPolynomial (Fin m) K) ∈ J.comap ι.toRingHom :=
              (Ideal.eq_top_iff_one _).mp htop
            simpa using Ideal.mem_comap.mp h1'
          have h1I : (1 : MvPolynomial (Fin (m + 1)) K) ∈ I.toIdeal := by
            obtain ⟨q, hq, hqe⟩ :=
              (Ideal.mem_map_iff_of_surjective e.toRingHom e.surjective).mp h1
            have : q = 1 := e.injective (hqe.trans (map_one e).symm)
            exact this ▸ hq
          exact hI ((Ideal.eq_top_iff_one _).mpr h1I)
        -- Apply induction hypothesis to `I'`.
        obtain ⟨s, hs, y', hy'deg, hy'inj, hy'int⟩ := ih I' hI'top
        -- Map `y'` into `K[X_0,...,X_m]` via `e.symm ∘ ι`.
        let y : Fin s → MvPolynomial (Fin (m + 1)) K := fun t ↦ e.symm (ι (y' t))
        refine ⟨s, Nat.le_succ_of_le hs, y, ?_, ?_, ?_⟩
        · intro t
          exact he_symm_hom 1 _
            (MvPolynomial.IsHomogeneous.rename_isHomogeneous (f := Fin.succ) (hy'deg t))
        · -- Injectivity: `e` gives `K[X]/I ≃ K[X]/J`, and `K[X']/I' ↪ K[X]/J` is injective.
          have hcomp : ((Ideal.Quotient.mkₐ K J).comp ι).comp (MvPolynomial.aeval y') =
              (Ideal.Quotient.mkₐ K J).comp (e.toAlgHom.comp (MvPolynomial.aeval y)) := by
            apply MvPolynomial.algHom_ext
            intro t
            simp [y]
          have hιbar_inj : Function.Injective
              (Ideal.Quotient.liftₐ I'.toIdeal ((Ideal.Quotient.mkₐ K J).comp ι)
                (fun _ hp ↦ Ideal.Quotient.eq_zero_iff_mem.mpr hp)) := by
            intro a b hab
            obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective a
            obtain ⟨q, rfl⟩ := Ideal.Quotient.mk_surjective b
            rw [Ideal.Quotient.eq]
            change ι (p - q) ∈ J
            rw [map_sub, ← Ideal.Quotient.eq]
            exact hab
          intro a b hab
          apply hy'inj
          apply hιbar_inj
          have h1 : (Ideal.Quotient.liftₐ I'.toIdeal ((Ideal.Quotient.mkₐ K J).comp ι)
              (fun _ hp ↦ Ideal.Quotient.eq_zero_iff_mem.mpr hp))
              (((Ideal.Quotient.mkₐ K I'.toIdeal).comp (MvPolynomial.aeval y')) a) =
              ((Ideal.Quotient.mkₐ K J).comp (e.toAlgHom.comp (MvPolynomial.aeval y))) a :=
            AlgHom.congr_fun hcomp a
          have h2 : (Ideal.Quotient.liftₐ I'.toIdeal ((Ideal.Quotient.mkₐ K J).comp ι)
              (fun _ hp ↦ Ideal.Quotient.eq_zero_iff_mem.mpr hp))
              (((Ideal.Quotient.mkₐ K I'.toIdeal).comp (MvPolynomial.aeval y')) b) =
              ((Ideal.Quotient.mkₐ K J).comp (e.toAlgHom.comp (MvPolynomial.aeval y))) b :=
            AlgHom.congr_fun hcomp b
          rw [h1, h2]
          simp only [AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk]
          rw [Ideal.Quotient.eq, ← map_sub]
          exact Ideal.mem_map_of_mem e.toRingHom (Ideal.Quotient.eq.mp hab)
        · -- Integrality: `K[X']/I' ↪ K[X]/J` is integral because `X 0` satisfies the monic
          -- polynomial `(C c⁻¹) * finSuccEquiv g ∈ (K[X'])[T]`.
          let qMap : (MvPolynomial (Fin (m + 1)) K ⧸ I.toIdeal) ≃+*
              (MvPolynomial (Fin (m + 1)) K ⧸ J) :=
            Ideal.quotientEquiv I.toIdeal J e.toRingEquiv rfl
          let jMap : (MvPolynomial (Fin m) K ⧸ I'.toIdeal) →+*
              (MvPolynomial (Fin (m + 1)) K ⧸ J) :=
            Ideal.Quotient.lift I'.toIdeal ((Ideal.Quotient.mk J).comp ι.toRingHom)
              fun _ hp ↦ Ideal.Quotient.eq_zero_iff_mem.mpr hp
          have hj_int : jMap.IsIntegral := by
            let _ : Algebra (MvPolynomial (Fin m) K ⧸ I'.toIdeal)
                (MvPolynomial (Fin (m + 1)) K ⧸ J) := jMap.toAlgebra
            have hX0 : IsIntegral (MvPolynomial (Fin m) K ⧸ I'.toIdeal)
                (Ideal.Quotient.mk J (MvPolynomial.X 0)) := by
              let c := MvPolynomial.eval (Pi.single 0 (1 : K)) g
              let p₀ : Polynomial (MvPolynomial (Fin m) K) :=
                Polynomial.C (MvPolynomial.C c⁻¹) * MvPolynomial.finSuccEquiv K m g
              obtain ⟨hcoeffD, hcoeffGt⟩ := finSuccEquiv_coeff_eq_C_eval_single_zero hghom
              have hp₀_deg : p₀.natDegree ≤ D := by
                refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun k hk ↦ ?_
                simp [p₀, hcoeffGt k hk]
              have hp₀_coeffD : p₀.coeff D = 1 := by
                simp only [p₀, Polynomial.coeff_C_mul, hcoeffD, ← map_mul, c,
                  inv_mul_cancel₀ hgeval, map_one]
              have hp₀_monic : p₀.Monic := by
                have hdeg : p₀.natDegree = D := le_antisymm hp₀_deg
                  (Polynomial.le_natDegree_of_ne_zero (by rw [hp₀_coeffD]; exact one_ne_zero))
                rw [Polynomial.Monic, Polynomial.leadingCoeff, hdeg, hp₀_coeffD]
              refine ⟨p₀.map (Ideal.Quotient.mk I'.toIdeal), hp₀_monic.map _, ?_⟩
              rw [Polynomial.eval₂_map]
              have hcomp_j : (algebraMap (MvPolynomial (Fin m) K ⧸ I'.toIdeal)
                  (MvPolynomial (Fin (m + 1)) K ⧸ J)).comp (Ideal.Quotient.mk I'.toIdeal) =
                  (Ideal.Quotient.mk J).comp ι.toRingHom := by
                apply MvPolynomial.ringHom_ext <;> intro _ <;> rfl
              rw [hcomp_j]
              have heval_fin : ∀ q : MvPolynomial (Fin (m + 1)) K,
                  Polynomial.eval₂ ((Ideal.Quotient.mk J).comp ι.toRingHom)
                    (Ideal.Quotient.mk J (MvPolynomial.X 0)) (MvPolynomial.finSuccEquiv K m q) =
                    Ideal.Quotient.mk J q := by
                intro q
                have h1 : Polynomial.eval₂ ((Ideal.Quotient.mk J).comp ι.toRingHom)
                    (Ideal.Quotient.mk J (MvPolynomial.X 0)) (MvPolynomial.finSuccEquiv K m q) =
                    Ideal.Quotient.mk J
                      (Polynomial.eval₂ ι.toRingHom (MvPolynomial.X 0)
                        (MvPolynomial.finSuccEquiv K m q)) := by
                  rw [← Polynomial.hom_eval₂]
                rw [h1]
                congr 1
                have h3 : (MvPolynomial.aeval (R := K) (Fin.cons (MvPolynomial.X 0)
                    (fun j : Fin m ↦ MvPolynomial.X j.succ))) = AlgHom.id K _ := by
                  apply MvPolynomial.algHom_ext
                  intro i
                  refine Fin.cases ?_ ?_ i <;> simp
                have h4 : ∀ p : MvPolynomial (Fin (m + 1)) K,
                    Polynomial.eval₂ ι.toRingHom (MvPolynomial.X 0)
                      (MvPolynomial.finSuccEquiv K m p) =
                    (MvPolynomial.aeval (R := K) (Fin.cons (MvPolynomial.X 0)
                      (fun j : Fin m ↦ MvPolynomial.X j.succ))) p := by
                  intro p
                  induction p using MvPolynomial.induction_on with
                  | C r =>
                    have hfC : MvPolynomial.finSuccEquiv K m (MvPolynomial.C r) =
                        Polynomial.C (MvPolynomial.C r) := by
                      simpa [MvPolynomial.algebraMap_eq, Polynomial.algebraMap_apply] using
                        (MvPolynomial.finSuccEquiv K m).commutes r
                    rw [hfC, Polynomial.eval₂_C, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq]
                    exact MvPolynomial.rename_C Fin.succ r
                  | add p₁ p₂ hp₁ hp₂ =>
                    rw [map_add, map_add, Polynomial.eval₂_add, hp₁, hp₂]
                  | mul_X p₁ i hp₁ =>
                    rw [map_mul, map_mul, Polynomial.eval₂_mul, hp₁]
                    congr 1
                    refine Fin.cases ?_ ?_ i
                    · simp [MvPolynomial.finSuccEquiv_X_zero]
                    · intro j; simp [ι, MvPolynomial.finSuccEquiv_X_succ]
                rw [h4 q, h3, AlgHom.id_apply]
              simp only [p₀, Polynomial.eval₂_mul, Polynomial.eval₂_C, RingHom.comp_apply,
                heval_fin g, Ideal.Quotient.eq_zero_iff_mem.mpr hgJ, mul_zero]
            change ∀ q, IsIntegral (MvPolynomial (Fin m) K ⧸ I'.toIdeal) q
            intro q
            obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective q
            induction p using MvPolynomial.induction_on with
            | C r =>
              have hC : Ideal.Quotient.mk J (MvPolynomial.C r) =
                  algebraMap (MvPolynomial (Fin m) K ⧸ I'.toIdeal) _
                    (Ideal.Quotient.mk I'.toIdeal (MvPolynomial.C r)) := by
                change Ideal.Quotient.mk J (MvPolynomial.C r) =
                  Ideal.Quotient.mk J (ι (MvPolynomial.C r))
                simp [ι]
              rw [hC]
              exact isIntegral_algebraMap
            | add p₁ p₂ hp₁ hp₂ =>
              rw [map_add]
              exact hp₁.add hp₂
            | mul_X p₁ i hp₁ =>
              rw [map_mul]
              refine hp₁.mul ?_
              refine Fin.cases ?_ ?_ i
              · exact hX0
              · intro j
                have hX : Ideal.Quotient.mk J (MvPolynomial.X j.succ) =
                    algebraMap (MvPolynomial (Fin m) K ⧸ I'.toIdeal) _
                      (Ideal.Quotient.mk I'.toIdeal (MvPolynomial.X j)) := by
                  change Ideal.Quotient.mk J (MvPolynomial.X j.succ) =
                    Ideal.Quotient.mk J (ι (MvPolynomial.X j))
                  simp [ι]
                rw [hX]
                exact isIntegral_algebraMap
          have hfact : ((Ideal.Quotient.mkₐ K I.toIdeal).comp (MvPolynomial.aeval y)).toRingHom =
              qMap.symm.toRingHom.comp
                (jMap.comp ((Ideal.Quotient.mkₐ K I'.toIdeal).comp
                  (MvPolynomial.aeval y')).toRingHom) := by
            apply MvPolynomial.ringHom_ext
            · intro r
              simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
                AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk, MvPolynomial.aeval_C,
                MvPolynomial.algebraMap_eq, qMap, jMap]
              rw [Ideal.Quotient.lift_mk, RingHom.comp_apply]
              have hstep := Ideal.quotientEquiv_symm_mk I.toIdeal J e.toRingEquiv rfl
                (ι (MvPolynomial.C r))
              have heC : e.symm (ι (MvPolynomial.C r)) = MvPolynomial.C r := by
                simp only [ι, MvPolynomial.rename_C]
                simpa [MvPolynomial.algebraMap_eq] using e.symm.commutes r
              exact (congrArg (Ideal.Quotient.mk I.toIdeal) heC).symm.trans hstep.symm
            · intro t
              simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
                AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk, MvPolynomial.aeval_X,
                qMap, jMap, y]
              rw [Ideal.Quotient.lift_mk, RingHom.comp_apply]
              exact (Ideal.quotientEquiv_symm_mk I.toIdeal J e.toRingEquiv rfl _).symm
          change
            ((Ideal.Quotient.mkₐ K I.toIdeal).comp (MvPolynomial.aeval y)).toRingHom.IsIntegral
          rw [hfact]
          exact (hy'int.trans _ _ hj_int).trans _ _
            (RingHom.isIntegral_of_surjective _ qMap.symm.surjective)
  obtain ⟨s, hs, y, hydeg, hyinj, hyint⟩ := hmain n I hI
  let φ := (Ideal.Quotient.mkₐ K I.toIdeal).comp (MvPolynomial.aeval y)
  have hgrad : ∀ m f, f ∈ MvPolynomial.homogeneousSubmodule (Fin s) K m →
      φ f ∈ I.quotientGrading m := by
    intro m f hf
    have haeval : (MvPolynomial.aeval y f).IsHomogeneous m := by
      rw [MvPolynomial.as_sum f, map_sum]
      refine MvPolynomial.IsHomogeneous.sum _ _ _ fun d hd ↦ ?_
      have hdm : ∑ i ∈ d.support, d i = m := by
        simpa [Finsupp.weight_apply, Finsupp.sum] using hf (MvPolynomial.mem_support_iff.mp hd)
      rw [MvPolynomial.monomial_eq, map_mul, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq]
      have hprod :
          (MvPolynomial.aeval y
            (d.prod fun i k ↦ (MvPolynomial.X (R := K) i) ^ k)).IsHomogeneous m := by
        rw [Finsupp.prod, map_prod, ← hdm]
        refine MvPolynomial.IsHomogeneous.prod _ _ _ fun i _ ↦ ?_
        rw [map_pow, MvPolynomial.aeval_X]
        simpa [one_mul] using (hydeg i).pow (d i)
      simpa using (MvPolynomial.isHomogeneous_C _ _).mul hprod
    exact (TauCeti.GradedAlgebra.mem_quotientPiece_iff _ _).mpr
      ⟨MvPolynomial.aeval y f, haeval, rfl⟩
  have hdim : ringKrullDim (MvPolynomial (Fin n) K ⧸ I.toIdeal) = (s : WithBot ℕ∞) := by
    have := TauCeti.ringKrullDim_eq_of_injective_of_isIntegral_mvPolynomial φ.toRingHom hyinj hyint
    simpa using this
  exact ⟨s, hs, y, hydeg, hyinj, hyint, hgrad, hdim⟩

/-- Weighted-degree predicate on polynomials over an `ℕ`-graded ring `R`: every coefficient
`p.coeff k` lies in `ℛ (w - k)` when `k ≤ w` and vanishes when `w < k`. -/
def IsWeightedHomogeneous {R σ : Type*} [CommRing R] [SetLike σ R]
    (ℛ : ℕ → σ) (w : ℤ) (p : Polynomial R) : Prop :=
  ∀ k : ℕ, (w < k → p.coeff k = 0) ∧ ((k : ℤ) ≤ w → p.coeff k ∈ ℛ (w - k).toNat)

theorem isWeightedHomogeneous_zero {R σ : Type*} [CommRing R] [SetLike σ R]
    [AddSubgroupClass σ R] (ℛ : ℕ → σ) (w : ℤ) :
    IsWeightedHomogeneous ℛ w (0 : Polynomial R) := fun _ ↦
  ⟨fun _ ↦ by simp, fun _ ↦ by simp [zero_mem]⟩

theorem isWeightedHomogeneous_one {R σ : Type*} [CommRing R] [SetLike σ R] [AddSubgroupClass σ R]
    (ℛ : ℕ → σ) [GradedRing ℛ] : IsWeightedHomogeneous ℛ 0 (1 : Polynomial R) := by
  intro k
  constructor
  · intro hk
    have hk0 : k ≠ 0 := by omega
    simp [Polynomial.coeff_one, hk0]
  · intro hk
    have hk0 : k = 0 := by omega
    subst hk0
    simpa using SetLike.GradedOne.one_mem (A := ℛ)

theorem isWeightedHomogeneous_add {R σ : Type*} [CommRing R] [SetLike σ R] [AddSubgroupClass σ R]
    (ℛ : ℕ → σ) {w : ℤ} {p q : Polynomial R}
    (hp : IsWeightedHomogeneous ℛ w p) (hq : IsWeightedHomogeneous ℛ w q) :
    IsWeightedHomogeneous ℛ w (p + q) := fun k ↦
  ⟨fun hk ↦ by rw [Polynomial.coeff_add, (hp k).1 hk, (hq k).1 hk, add_zero],
   fun hk ↦ by rw [Polynomial.coeff_add]; exact add_mem ((hp k).2 hk) ((hq k).2 hk)⟩

theorem isWeightedHomogeneous_neg {R σ : Type*} [CommRing R] [SetLike σ R] [AddSubgroupClass σ R]
    (ℛ : ℕ → σ) {w : ℤ} {p : Polynomial R} (hp : IsWeightedHomogeneous ℛ w p) :
    IsWeightedHomogeneous ℛ w (-p) := fun k ↦
  ⟨fun hk ↦ by rw [Polynomial.coeff_neg, (hp k).1 hk, neg_zero],
   fun hk ↦ by rw [Polynomial.coeff_neg]; exact neg_mem ((hp k).2 hk)⟩

theorem isWeightedHomogeneous_mul {R σ : Type*} [CommRing R] [SetLike σ R] [AddSubgroupClass σ R]
    (ℛ : ℕ → σ) [GradedRing ℛ] {w₁ w₂ : ℤ} {p q : Polynomial R}
    (hp : IsWeightedHomogeneous ℛ w₁ p) (hq : IsWeightedHomogeneous ℛ w₂ q) :
    IsWeightedHomogeneous ℛ (w₁ + w₂) (p * q) := by
  intro k
  constructor
  · intro hk
    rw [Polynomial.coeff_mul]
    refine Finset.sum_eq_zero fun ab hab ↦ ?_
    have hsum : ab.1 + ab.2 = k := Finset.mem_antidiagonal.mp hab
    by_cases h1 : w₁ < ab.1
    · rw [(hp ab.1).1 h1, zero_mul]
    · have h2 : w₂ < ab.2 := by omega
      rw [(hq ab.2).1 h2, mul_zero]
  · intro hk
    rw [Polynomial.coeff_mul]
    refine sum_mem fun ab hab ↦ ?_
    have hsum : ab.1 + ab.2 = k := Finset.mem_antidiagonal.mp hab
    by_cases h1 : w₁ < ab.1
    · rw [(hp ab.1).1 h1, zero_mul]; exact zero_mem _
    · by_cases h2 : w₂ < ab.2
      · rw [(hq ab.2).1 h2, mul_zero]; exact zero_mem _
      · have hm := SetLike.mul_mem_graded ((hp ab.1).2 (by omega)) ((hq ab.2).2 (by omega))
        have hdeg : (w₁ - ab.1).toNat + (w₂ - ab.2).toNat = (w₁ + w₂ - k).toNat := by omega
        exact hdeg ▸ hm

theorem isWeightedHomogeneous_prod {R σ ι : Type*} [CommRing R] [SetLike σ R]
    [AddSubgroupClass σ R] (ℛ : ℕ → σ) [GradedRing ℛ] (s : Finset ι)
    (w : ι → ℤ) (f : ι → Polynomial R)
    (hf : ∀ i ∈ s, IsWeightedHomogeneous ℛ (w i) (f i)) :
    IsWeightedHomogeneous ℛ (∑ i ∈ s, w i) (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa using isWeightedHomogeneous_one ℛ
  | insert a t ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha]
    exact isWeightedHomogeneous_mul ℛ (hf a (Finset.mem_insert_self a t))
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- **Weighted Cayley–Hamilton**: if `S` is a graded `R`-algebra which is finite as an `R`-module
via a degree-preserving `R`-algebra structure, then every homogeneous `x ∈ 𝒮 1` satisfies
a monic weighted-homogeneous `p ∈ R[T]` (i.e. `p.coeff k ∈ ℛ (p.natDegree - k)`). -/
theorem exists_monic_homogeneous_aeval_eq_zero {R S σ τ : Type*} [CommRing R] [CommRing S]
    [Algebra R S] [SetLike σ R] [AddSubgroupClass σ R] [SetLike τ S] [AddSubgroupClass τ S]
    (ℛ : ℕ → σ) (𝒮 : ℕ → τ) [GradedRing ℛ] [GradedRing 𝒮]
    (hgrad : ∀ d r, r ∈ ℛ d → algebraMap R S r ∈ 𝒮 d)
    [Module.Finite R S] {x : S} (hx : x ∈ 𝒮 1) :
    ∃ p : Polynomial R, p.Monic ∧
      (∀ k ≤ p.natDegree, p.coeff k ∈ ℛ (p.natDegree - k)) ∧
      Polynomial.aeval x p = 0 := by
  classical
  obtain ⟨r₀, gens, hgens⟩ := Module.Finite.exists_fin (R := R) (M := S)
  -- Collect all homogeneous components of the generators `gens`.
  let pieces : Finset (Σ d : ℕ, 𝒮 d) :=
    Finset.univ.biUnion fun i : Fin r₀ ↦
      (DirectSum.decompose 𝒮 (gens i)).support.attach.image fun d ↦
        ⟨d.1, DirectSum.decompose 𝒮 (gens i) d.1⟩
  let eFin := pieces.equivFin
  let r := pieces.card
  let deg : Fin r → ℕ := fun i ↦ (eFin.symm i).1.1
  let m : Fin r → S := fun i ↦ ((eFin.symm i).1.2 : S)
  have hm_deg : ∀ i : Fin r, m i ∈ 𝒮 (deg i) := fun i ↦ (eFin.symm i).1.2.2
  have hm_span : Submodule.span R (Set.range m) = ⊤ := by
    rw [eq_top_iff, ← hgens, Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    rw [← DirectSum.sum_support_decompose 𝒮 (gens i)]
    refine Submodule.sum_mem _ fun d hd ↦ Submodule.subset_span ?_
    have hmem : (⟨d, DirectSum.decompose 𝒮 (gens i) d⟩ : Σ d : ℕ, 𝒮 d) ∈ pieces := by
      simp only [pieces, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image,
        Finset.mem_attach, Subtype.exists]
      exact ⟨i, d, hd, rfl⟩
    refine ⟨eFin ⟨⟨d, DirectSum.decompose 𝒮 (gens i) d⟩, hmem⟩, ?_⟩
    change ((eFin.symm (eFin ⟨⟨d, DirectSum.decompose 𝒮 (gens i) d⟩, hmem⟩)).1.2 : S) = _
    rw [Equiv.symm_apply_apply]
  -- Express `x * m i` as an `R`-linear combination of `m j` and take homogeneous parts.
  have hex : ∀ i : Fin r, ∃ a : Fin r → R,
      (∀ j, (deg i + 1 < deg j → a j = 0) ∧
        (deg j ≤ deg i + 1 → a j ∈ ℛ (deg i + 1 - deg j))) ∧
      x * m i = ∑ j : Fin r, a j • m j := by
    intro i
    have hmem : x * m i ∈ Submodule.span R (Set.range m) := hm_span ▸ Submodule.mem_top
    rw [Submodule.mem_span_range_iff_exists_fun] at hmem
    obtain ⟨c, hc⟩ := hmem
    let a : Fin r → R := fun j ↦
      if deg j ≤ deg i + 1 then GradedRing.proj ℛ (deg i + 1 - deg j) (c j) else 0
    refine ⟨a, fun j ↦ ⟨fun hlt ↦ by simp [a, Nat.not_le.mpr hlt], fun hle ↦ by
      simp only [a, hle, ↓reduceIte]
      exact (DirectSum.decompose ℛ (c j) _).2⟩, ?_⟩
    have hxm : x * m i ∈ 𝒮 (deg i + 1) := by
      simpa [add_comm] using SetLike.mul_mem_graded hx (hm_deg i)
    have hproj := congrArg (GradedRing.proj 𝒮 (deg i + 1)) hc
    have hxm_proj : GradedRing.proj 𝒮 (deg i + 1) (x * m i) = x * m i := by
      rw [GradedRing.proj_apply, DirectSum.decompose_of_mem_same 𝒮 hxm]
    rw [hxm_proj] at hproj
    rw [← hproj, map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Algebra.smul_def, Algebra.smul_def]
    conv_lhs => rw [← DirectSum.sum_support_decompose ℛ (c j), map_sum, Finset.sum_mul, map_sum]
    have hterm : ∀ d, GradedRing.proj 𝒮 (deg i + 1)
        (algebraMap R S (DirectSum.decompose ℛ (c j) d : R) * m j) =
        if d + deg j = deg i + 1 then
          algebraMap R S (DirectSum.decompose ℛ (c j) d : R) * m j else 0 := by
      intro d
      rw [GradedRing.proj_apply,
        DirectSum.decompose_of_mem 𝒮
          (SetLike.mul_mem_graded (hgrad d _ (DirectSum.decompose ℛ (c j) d).2) (hm_deg j)),
        DirectSum.coe_of_apply]
      by_cases h1 : d + deg j = deg i + 1 <;> simp [h1]
    simp_rw [hterm]
    by_cases hle : deg j ≤ deg i + 1
    · simp only [a, hle, ↓reduceIte, GradedRing.proj_apply]
      have heq_iff : ∀ d, d + deg j = deg i + 1 ↔ d = deg i + 1 - deg j := fun d ↦ by omega
      simp_rw [heq_iff, Finset.sum_ite_eq', DFinsupp.mem_support_iff, ne_eq]
      split_ifs with h0
      · simp [h0]
      · rfl
    · simp only [a, hle, ↓reduceIte, map_zero, zero_mul]
      refine Finset.sum_eq_zero fun d _ ↦ ?_
      simp [show d + deg j ≠ deg i + 1 by omega]
  by_cases hnt : Nontrivial R
  · choose A₀ hAdeg hAeq using hex
    let A : Matrix (Fin r) (Fin r) R := Matrix.of A₀
    let p : Polynomial R := A.charpoly
    refine ⟨p, Matrix.charpoly_monic A, ?_, ?_⟩
    · -- Weighted homogeneity of `A.charpoly`.
      have hM : ∀ i j : Fin r,
          IsWeightedHomogeneous ℛ ((deg i : ℤ) + 1 - deg j) ((Matrix.charmatrix A) i j) := by
        intro i j k
        by_cases hij : i = j
        · subst hij
          rw [Matrix.charmatrix_apply_eq]
          simp only [Polynomial.coeff_sub, Polynomial.coeff_X, Polynomial.coeff_C]
          constructor
          · intro hk
            have hk1 : k ≠ 1 := by omega
            have hk0 : k ≠ 0 := by omega
            simp [hk1.symm, hk0]
          · intro hk
            by_cases hk0 : k = 0
            · subst hk0
              have h1 : ((deg i : ℤ) + 1 - deg i - (0 : ℕ)).toNat = 1 := by omega
              rw [h1]
              simp only [one_ne_zero, ↓reduceIte, zero_sub]
              exact neg_mem (by simpa [A] using (hAdeg i i).2 (by omega))
            · by_cases hk1 : k = 1
              · subst hk1
                simp only [↓reduceIte, one_ne_zero, sub_zero]
                have h0 : ((deg i : ℤ) + 1 - deg i - (1 : ℕ)).toNat = 0 := by omega
                rw [h0]
                exact SetLike.GradedOne.one_mem
              · omega
        · rw [Matrix.charmatrix_apply_ne _ _ _ hij]
          simp only [Polynomial.coeff_neg, Polynomial.coeff_C]
          constructor
          · intro hk
            by_cases hk0 : k = 0
            · subst hk0
              simp only [↓reduceIte, neg_eq_zero]
              exact (hAdeg i j).1 (by omega)
            · simp [hk0]
          · intro hk
            by_cases hk0 : k = 0
            · subst hk0
              simp only [↓reduceIte]
              have hle : deg j ≤ deg i + 1 := by omega
              have heq : ((deg i : ℤ) + 1 - deg j - (0 : ℕ)).toNat = deg i + 1 - deg j := by
                omega
              rw [heq]
              exact neg_mem ((hAdeg i j).2 hle)
            · simp [hk0, zero_mem]
      have hdet : IsWeightedHomogeneous ℛ (r : ℤ) p := by
        change IsWeightedHomogeneous ℛ (r : ℤ) (Matrix.charmatrix A).det
        rw [Matrix.det_apply]
        have hsum : ∀ s : Finset (Equiv.Perm (Fin r)),
            IsWeightedHomogeneous ℛ (r : ℤ)
              (∑ σ ∈ s,
                Equiv.Perm.sign σ • ∏ i : Fin r, Matrix.charmatrix A (σ i) i) := by
          intro s
          induction s using Finset.induction_on with
          | empty => simpa using isWeightedHomogeneous_zero ℛ (r : ℤ)
          | insert σ t hσ ih =>
            rw [Finset.sum_insert hσ]
            refine isWeightedHomogeneous_add ℛ ?_ ih
            have hprod := isWeightedHomogeneous_prod ℛ Finset.univ
              (fun i ↦ (deg (σ i) : ℤ) + 1 - deg i)
              (fun i ↦ Matrix.charmatrix A (σ i) i)
              (fun i _ ↦ hM (σ i) i)
            have hwt : ∑ i : Fin r, ((deg (σ i) : ℤ) + 1 - deg i) = (r : ℤ) := by
              simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const,
                Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
              have hperm : ∑ i : Fin r, (deg (σ i) : ℤ) = ∑ i : Fin r, (deg i : ℤ) :=
                Equiv.sum_comp σ (fun i ↦ (deg i : ℤ))
              omega
            rw [hwt] at hprod
            rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h1 | hm1
            · rw [h1, one_smul]
              exact hprod
            · rw [hm1, Units.smul_def, Units.val_neg, Units.val_one, neg_one_zsmul]
              exact isWeightedHomogeneous_neg ℛ hprod
        exact hsum Finset.univ
      intro k hk
      have hdeg : p.natDegree = r := by
        simp [p, r]
      have hmem := (hdet k).2 (by omega)
      have hsub : ((r : ℤ) - k).toNat = p.natDegree - k := by omega
      rwa [hsub] at hmem
    · -- Vanishing `aeval x A.charpoly = 0` via Cramer's rule (`B.adjugate * B = B.det • 1`).
      let B : Matrix (Fin r) (Fin r) S := Matrix.scalar (Fin r) x - A.map (algebraMap R S)
      have hBm : B.mulVec m = 0 := by
        ext i
        simp only [B, Matrix.mulVec, dotProduct, Matrix.sub_apply, Matrix.scalar_apply,
          Matrix.diagonal_apply, Matrix.map_apply, Pi.zero_apply, sub_mul, Finset.sum_sub_distrib]
        have h1 : ∑ j : Fin r, (if i = j then x else 0) * m j = x * m i := by
          simp [Finset.sum_ite_eq]
        rw [h1, hAeq i, sub_eq_zero]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Algebra.smul_def]; rfl
      have hdetm : ∀ i : Fin r, B.det * m i = 0 := by
        have h1 : (B.adjugate * B).mulVec m = 0 := by
          rw [← Matrix.mulVec_mulVec, hBm, Matrix.mulVec_zero]
        rw [Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec] at h1
        intro i
        simpa using congrFun h1 i
      have hdet0 : B.det = 0 := by
        have h1mem : (1 : S) ∈ Submodule.span R (Set.range m) := hm_span ▸ Submodule.mem_top
        rw [Submodule.mem_span_range_iff_exists_fun] at h1mem
        obtain ⟨c, hc⟩ := h1mem
        calc B.det = B.det * 1 := (mul_one _).symm
          _ = B.det * ∑ i, c i • m i := by rw [hc]
          _ = ∑ i, algebraMap R S (c i) * (B.det * m i) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [Algebra.smul_def]; ring
          _ = 0 := Finset.sum_eq_zero fun i _ ↦ by rw [hdetm i, mul_zero]
      have heval : Polynomial.aeval x p = B.det := by
        rw [Polynomial.aeval_def, ← Polynomial.eval_map, ← Matrix.charpoly_map]
        change (Polynomial.evalRingHom x) (Matrix.charmatrix (A.map (algebraMap R S))).det = B.det
        rw [RingHom.map_det]
        congr 1
        ext i j
        by_cases hij : i = j
        · subst hij
          simp [B, Matrix.charmatrix_apply_eq]
        · simp [B, hij]
      rw [heval, hdet0]
  · have hsub : Subsingleton R := not_nontrivial_iff_subsingleton.mp hnt
    refine ⟨1, Polynomial.monic_one, fun k _ ↦ ?_, ?_⟩
    · rw [hsub.elim ((1 : Polynomial R).coeff k) 0]; exact zero_mem _
    · have h01 : (1 : R) = 0 := hsub.elim 1 0
      have h01S : (1 : S) = 0 := by
        simpa using congrArg (algebraMap R S) h01
      simp [h01S]

end HomogeneousNoether


end AlgebraicGeometry
