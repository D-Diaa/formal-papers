module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Finsupp.Lex
public import TauCeti.RingTheory.MvPolynomial.OrderAt

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.MeanInequalities
import Mathlib.Data.Fin.Tuple.Finset
import TauCeti.Algebra.MvPolynomial.Equiv
import TauCeti.Data.Finsupp.Fin

/-!
# Polynomial Footprint and Multiplicity Root Bounds

This module proves three quantitative bounds on the number of roots (counted with or without
multiplicity) of a nonzero multivariate polynomial over an arbitrary field `K` inside a Cartesian
box, together with concrete base-case and sharpness examples:

1. **Geil–Høholdt footprint bound (`\label{thm:fpb_geil_hoholdt}`) and box-translation corollary
   (`\label{cor:fpb_box_translation}`)**: for a nonzero polynomial `f : MvPolynomial (Fin m) K`
   with lexicographically maximal exponent `e` in `f.support` and a box `Fintype.piFinset S` with
   `e j < (S j).card` for all `j`, the number of roots of `f` in the box is at most
   `(∏ j, (S j).card) - ∏ j, ((S j).card - e j)`. Translating by the componentwise lower bound
   `a` of `f.support` yields `(∏ j, (S j).card) - ∏ j, ((S j).card - (b j - a j))` on boxes of
   nonzero field elements `S : Fin m → Finset Kˣ`.
2. **Augot–Stepanov multiplicity Schwartz–Zippel bound (`\label{thm:fpb_augot_stepanov}`)**: for
   `1 ≤ m`, a nonzero polynomial `f : MvPolynomial (Fin m) K`, and a finite subset `S : Finset K`,
   the sum of vanishing orders `∑ x ∈ Fintype.piFinset (fun _ ↦ S), (f.orderAt x).toNat` is at
   most `f.totalDegree * S.card ^ (m - 1)`.
3. **Geil–Thomsen multiplicity footprint bound (`\label{thm:fpb_geil_thomsen}`)**: for `1 ≤ m`,
   `1 ≤ r`, a nonzero polynomial `f : MvPolynomial (Fin m) K` with lex-maximal exponent `e`, and
   a box `S : Fin m → Finset Kˣ` satisfying the Geil–Thomsen threshold inequalities
   (`MvPolynomial.geilThomsenThreshold`, `\label{def:fpb_geil_thomsen_threshold}`), the number of
   points in `Fintype.piFinset S` where `f` vanishes to order at least `r` is at most
   `(∏ j, ((S j).card : ℝ)) - ∏ j, (((S j).card : ℝ) - (e j : ℝ) / r)`.

## Main declarations

* `MvPolynomial.ncard_roots_box_le_footprint`: Geil–Høholdt footprint bound on Cartesian boxes.
* `MvPolynomial.ncard_roots_box_le_of_mem_Icc`: box-translation corollary on boxes of units.
* `MvPolynomial.sum_orderAt_toNat_le_totalDegree_mul_pow`: Augot–Stepanov multiplicity
  Schwartz–Zippel bound.
* `MvPolynomial.geilThomsenThreshold`, `MvPolynomial.geilThomsenThreshold_def`: Geil–Thomsen
  degree-to-grid-size threshold function.
* `MvPolynomial.ncard_roots_orderAt_box_le`: Geil–Thomsen multiplicity footprint bound.
* `MvPolynomial.ncard_roots_box_le_footprint_sharpness`,
  `MvPolynomial.ncard_roots_orderAt_box_le_base`: sharpness and base-case witnesses.
-/

public section

open Finset Fintype

namespace MvPolynomial

/-! ### Section 1: Geil–Høholdt Footprint Bound -/

private lemma toLex_tail_le_of_toLex_cons_le {m : ℕ} {u e : Fin (m + 1) →₀ ℕ}
    (h0 : u 0 = e 0) (hle : toLex u ≤ toLex e) :
    toLex (Finsupp.tail u) ≤ toLex (Finsupp.tail e) := by
  rw [← Finsupp.cons_tail u, ← Finsupp.cons_tail e, h0] at hle
  rcases eq_or_lt_of_le hle with heq | hlt
  · have htail : Finsupp.tail u = Finsupp.tail e := by
      simpa using congrArg (Finsupp.tail ∘ ofLex) heq
    rw [htail]
  · rw [Finsupp.toLex_cons_lt_toLex_cons_iff] at hlt
    rcases hlt with hlt0 | ⟨_, hlt_tail⟩
    · exact absurd hlt0 (lt_irrefl _)
    · exact le_of_lt hlt_tail

private lemma card_roots_univariate_le {K : Type*} [Field K] [DecidableEq K]
    (p : Polynomial K) (hp : p ≠ 0) (S : Finset K) :
    #{x ∈ S | p.eval x = 0} ≤ p.natDegree := by
  calc #{x ∈ S | p.eval x = 0} ≤ #p.roots.toFinset := by
        refine Finset.card_le_card fun x hx ↦ ?_
        rw [Finset.mem_filter] at hx
        rw [Multiset.mem_toFinset, Polynomial.mem_roots hp]
        exact hx.2
    _ ≤ Multiset.card p.roots := p.roots.toFinset_card_le
    _ ≤ p.natDegree := p.card_roots'

private lemma footprint_arith_nat {M' P' N' s₀ d₀ : ℕ}
    (hNM : N' ≤ M') (hPM : P' ≤ M') (hNP : N' ≤ M' - P') (hd : d₀ ≤ s₀) :
    N' * s₀ + (M' - N') * d₀ ≤ M' * s₀ - P' * (s₀ - d₀) := by
  have hprod : P' * (s₀ - d₀) ≤ M' * s₀ :=
    Nat.mul_le_mul hPM (Nat.sub_le s₀ d₀)
  have h1 : (N' : ℤ) ≤ M' := Int.ofNat_le.mpr hNM
  have h2 : (N' : ℤ) ≤ (M' : ℤ) - P' := by
    have h2' : (N' : ℤ) ≤ ((M' - P' : ℕ) : ℤ) := Int.ofNat_le.mpr hNP
    rwa [Nat.cast_sub hPM] at h2'
  have h3 : (d₀ : ℤ) ≤ s₀ := Int.ofNat_le.mpr hd
  rw [← Int.ofNat_le, Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hNM,
    Nat.cast_sub hprod, Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hd]
  nlinarith

private lemma card_filter_piFinset_cons {m : ℕ} {α : Fin (m + 1) → Type*}
    (S : ∀ i, Finset (α i)) (P : (∀ i, α i) → Prop) [DecidablePred P] :
    #{x ∈ Fintype.piFinset S | P x} =
      ∑ x' ∈ Fintype.piFinset (Fin.tail S), #{x₀ ∈ S 0 | P (Fin.cons x₀ x')} := by
  classical
  have hpi : Fintype.piFinset S =
      (S 0 ×ˢ Fintype.piFinset (Fin.tail S)).map (Fin.consEquiv α).toEmbedding := by
    have h := Finset.filter_piFinset_eq_map_consEquiv S (fun _ ↦ True)
    simp only [Finset.filter_true] at h
    exact h
  rw [hpi, Finset.filter_map, Finset.card_map, Finset.product_eq_biUnion_right,
    Finset.filter_biUnion, Finset.card_biUnion]
  · refine Finset.sum_congr rfl fun x' _ ↦ ?_
    rw [Finset.filter_image,
      Finset.card_image_of_injective _ (fun _ _ h ↦ (Prod.mk.inj h).1)]
    rfl
  · intro x₁ _ x₂ _ hne
    simp only [Function.onFun, Finset.disjoint_left]
    intro p hp₁ hp₂
    rw [Finset.mem_filter, Finset.mem_image] at hp₁ hp₂
    obtain ⟨⟨_, _, rfl⟩, _⟩ := hp₁
    obtain ⟨⟨_, _, heq⟩, _⟩ := hp₂
    exact hne (Prod.mk.inj heq).2.symm

/-- **Geil–Høholdt footprint bound**: if `f : MvPolynomial (Fin m) K` is nonzero with
lexicographically maximal exponent `e` in `f.support`, and `e j < (S j).card` for every
`j : Fin m`, then `f` has at most `(∏ j, (S j).card) - ∏ j, ((S j).card - e j)` roots in the
Cartesian box `Fintype.piFinset S`. -/
theorem ncard_roots_box_le_footprint {K : Type*} [Field K] [DecidableEq K] :
    ∀ {m : ℕ} {f : MvPolynomial (Fin m) K} {e : Fin m →₀ ℕ},
      e ∈ f.support → (∀ u ∈ f.support, toLex u ≤ toLex e) →
      ∀ (S : Fin m → Finset K), (∀ j, e j < (S j).card) →
        #{x ∈ Fintype.piFinset S | eval x f = 0} ≤
          (∏ j, (S j).card) - ∏ j, ((S j).card - e j)
  | 0, f, e, he_supp, _, S, _ => by
    have hcoeff : f.coeff 0 ≠ 0 := by
      have he0 : e = 0 := Subsingleton.elim e 0
      simpa [he0] using mem_support_iff.mp he_supp
    have hempty : {x ∈ Fintype.piFinset S | eval x f = 0} = ∅ := by
      ext x; simp only [Finset.mem_filter, notMem_empty, iff_false, not_and]
      intro _; rw [f.eq_C_of_isEmpty, eval_C]; simpa using hcoeff
    rw [hempty]; simp
  | m + 1, f, e, he_supp, he_max, S, hS => by
    generalize hp : finSuccEquiv K m f = p
    let d₀ : ℕ := e 0; let e' : Fin m →₀ ℕ := Finsupp.tail e
    let g : MvPolynomial (Fin m) K := p.coeff d₀
    have hg_supp : e' ∈ g.support := by
      rw [mem_support_iff,
        show g.coeff e' = f.coeff (e'.cons d₀) by rw [← finSuccEquiv_coeff_coeff, hp],
        Finsupp.cons_tail e]
      exact mem_support_iff.mp he_supp
    have hg_max : ∀ u ∈ g.support, toLex u ≤ toLex e' := fun u hu ↦
      toLex_tail_le_of_toLex_cons_le (by simp [d₀]) (he_max (u.cons d₀)
        (by rw [mem_support_iff, ← finSuccEquiv_coeff_coeff, hp]; exact mem_support_iff.mp hu))
    have hp_high : ∀ k > d₀, p.coeff k = 0 := by
      intro k hk; ext u; simp only [AddMonoidAlgebra.coeff_zero]
      rw [← hp, finSuccEquiv_coeff_coeff]
      by_contra hne
      have hle := he_max (u.cons k) (mem_support_iff.mpr hne)
      rw [(Finsupp.cons_tail e).symm] at hle
      rcases eq_or_lt_of_le hle with heq | hlt
      · have hk0 : k = d₀ := by
          simpa using congrArg (fun z : Lex (Fin (m + 1) →₀ ℕ) ↦ (ofLex z) 0) heq
        omega
      · rw [Finsupp.toLex_cons_lt_toLex_cons_iff] at hlt; omega
    let B' : Finset (Fin m → K) := Fintype.piFinset (Fin.tail S)
    let Z' : Finset (Fin m → K) := {x' ∈ B' | eval x' g = 0}
    let NZ' : Finset (Fin m → K) := {x' ∈ B' | eval x' g ≠ 0}
    have hsplit := card_filter_piFinset_cons S (fun x ↦ eval x f = 0)
    have hsum_split : ∑ x' ∈ B', #{x₀ ∈ S 0 | eval (Fin.cons x₀ x') f = 0} =
        (∑ x' ∈ Z', #{x₀ ∈ S 0 | eval (Fin.cons x₀ x') f = 0}) +
          ∑ x' ∈ NZ', #{x₀ ∈ S 0 | eval (Fin.cons x₀ x') f = 0} :=
      (Finset.sum_filter_add_sum_filter_not B' (fun x' ↦ eval x' g = 0) _).symm
    have hZ'_bound : ∑ x' ∈ Z', #{x₀ ∈ S 0 | eval (Fin.cons x₀ x') f = 0} ≤ #Z' * (S 0).card := by
      calc ∑ x' ∈ Z', #{x₀ ∈ S 0 | eval (Fin.cons x₀ x') f = 0}
          ≤ ∑ _x' ∈ Z', (S 0).card := Finset.sum_le_sum fun _ _ ↦ Finset.card_filter_le _ _
        _ = #Z' * (S 0).card := by simp
    have hNZ'_bound : ∑ x' ∈ NZ', #{x₀ ∈ S 0 | eval (Fin.cons x₀ x') f = 0} ≤ #NZ' * d₀ := by
      calc ∑ x' ∈ NZ', #{x₀ ∈ S 0 | eval (Fin.cons x₀ x') f = 0}
          ≤ ∑ _x' ∈ NZ', d₀ := by
            refine Finset.sum_le_sum fun x' hx' ↦ ?_
            have hgx' : eval x' g ≠ 0 := (Finset.mem_filter.mp hx').2
            let q : Polynomial K := p.map (eval x')
            have hqd₀ : q.coeff d₀ ≠ 0 := by simpa [q, g, Polynomial.coeff_map] using hgx'
            have hq_ne : q ≠ 0 := fun hq0 ↦ hqd₀ (by simp [hq0])
            have hq_deg : q.natDegree ≤ d₀ :=
              Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun k hk ↦ by
                simp [q, Polynomial.coeff_map, hp_high k hk]
            have hfib : {x₀ ∈ S 0 | eval (Fin.cons x₀ x') f = 0} = {x₀ ∈ S 0 | q.eval x₀ = 0} := by
              ext x₀; simp [q, ← hp, eval_eq_eval_mv_eval']
            rw [hfib]
            exact (card_roots_univariate_le q hq_ne (S 0)).trans hq_deg
        _ = #NZ' * d₀ := by simp
    have hNZ'_card : #NZ' = #B' - #Z' := by
      have hsum_card := Finset.sum_filter_add_sum_filter_not B' (fun x' ↦ eval x' g = 0) (fun _ ↦ 1)
      simp only [Finset.sum_const, smul_eq_mul, mul_one] at hsum_card
      exact Nat.eq_sub_of_add_eq' hsum_card
    have hIH : #Z' ≤ #B' - ∏ j : Fin m, ((Fin.tail S j).card - e' j) := by
      simpa [Z', B', card_piFinset] using
        ncard_roots_box_le_footprint hg_supp hg_max (Fin.tail S) fun j ↦ hS j.succ
    have hZ'_le_B' : #Z' ≤ #B' := Finset.card_filter_le _ _
    have hP'_le_B' : (∏ j : Fin m, ((Fin.tail S j).card - e' j)) ≤ #B' := by
      simpa [B', card_piFinset] using
        Finset.prod_le_prod fun j _ ↦ Nat.sub_le (Fin.tail S j).card (e' j)
    calc #{x ∈ Fintype.piFinset S | eval x f = 0}
        = (∑ x' ∈ Z', #{x₀ ∈ S 0 | eval (Fin.cons x₀ x') f = 0}) +
            ∑ x' ∈ NZ', #{x₀ ∈ S 0 | eval (Fin.cons x₀ x') f = 0} := hsplit.trans hsum_split
      _ ≤ #Z' * (S 0).card + (#B' - #Z') * d₀ := by
          rw [← hNZ'_card]; exact Nat.add_le_add hZ'_bound hNZ'_bound
      _ ≤ #B' * (S 0).card - (∏ j : Fin m, ((Fin.tail S j).card - e' j)) * ((S 0).card - d₀) :=
          footprint_arith_nat hZ'_le_B' hP'_le_B' hIH (le_of_lt (hS 0))
      _ = (∏ j : Fin (m + 1), (S j).card) - ∏ j : Fin (m + 1), ((S j).card - e j) := by
          simp [B', card_piFinset, Fin.prod_univ_succ, Fin.tail, d₀, e', Finsupp.tail_apply,
            mul_comm]

/-- **Box-translation corollary**: if the support of a nonzero polynomial
`f : MvPolynomial (Fin m) K` lies in the coordinatewise interval `[a, b]` and
`b j - a j < (S j).card` on a box `S : Fin m → Finset Kˣ` of nonzero field elements, then `f` has
at most `(∏ j, (S j).card) - ∏ j, ((S j).card - (b j - a j))` roots in `Fintype.piFinset S`. -/
theorem ncard_roots_box_le_of_mem_Icc {K : Type*} [Field K] [DecidableEq K]
    {m : ℕ} {f : MvPolynomial (Fin m) K} (hf : f ≠ 0)
    {a b : Fin m → ℕ}
    (hsupp : ∀ u ∈ f.support, ∀ j, a j ≤ u j ∧ u j ≤ b j)
    (S : Fin m → Finset Kˣ) (hS : ∀ j, b j - a j < (S j).card) :
    #{x ∈ Fintype.piFinset S | eval (fun j ↦ (x j : K)) f = 0} ≤
      (∏ j, (S j).card) - ∏ j, ((S j).card - (b j - a j)) := by
  let a₀ : Fin m →₀ ℕ := Finsupp.equivFunOnFinite.symm a
  let g : MvPolynomial (Fin m) K := ∑ u ∈ f.support, monomial (u - a₀) (f.coeff u)
  have hfac : f = monomial a₀ 1 * g := by
    calc f = ∑ u ∈ f.support, monomial u (f.coeff u) := f.as_sum
      _ = ∑ u ∈ f.support, monomial a₀ 1 * monomial (u - a₀) (f.coeff u) := by
          refine Finset.sum_congr rfl fun u hu ↦ ?_
          rw [monomial_mul_monomial, one_mul]
          have hadd : a₀ + (u - a₀) = u := by
            ext i; simp [a₀, Nat.add_sub_of_le (hsupp u hu i).1]
          rw [hadd]
      _ = monomial a₀ 1 * g := by rw [← Finset.mul_sum]
  have hg_ne : g ≠ 0 := fun hg0 ↦ hf (by rw [hfac, hg0, mul_zero])
  let suppLex : Finset (Lex (Fin m →₀ ℕ)) := g.support.image toLex
  have hsuppLex_ne : suppLex.Nonempty := (support_nonempty.mpr hg_ne).image _
  let emaxLex := suppLex.max' hsuppLex_ne
  let e : Fin m →₀ ℕ := ofLex emaxLex
  have he_supp : e ∈ g.support := by
    rcases Finset.mem_image.mp (Finset.max'_mem suppLex hsuppLex_ne) with ⟨u, hu, heq⟩
    have : u = e := by simpa [e] using congrArg ofLex heq
    rwa [← this]
  have he_max : ∀ u ∈ g.support, toLex u ≤ toLex e := fun u hu ↦ by
    simpa [e] using Finset.le_max' suppLex (toLex u) (Finset.mem_image_of_mem _ hu)
  have he_le_ba : ∀ j, e j ≤ b j - a j := by
    intro j
    have hg_coeff_ne : g.coeff e ≠ 0 := mem_support_iff.mp he_supp
    have hex : ∃ u ∈ f.support, u - a₀ = e := by
      by_contra hno; push Not at hno; apply hg_coeff_ne
      simp only [g, coeff_sum, coeff_monomial]
      exact Finset.sum_eq_zero fun u hu ↦ ite_eq_right_iff.mpr fun h ↦ absurd h (hno u hu)
    obtain ⟨u, hu, hue⟩ := hex
    rw [← hue, Finsupp.tsub_apply]
    exact Nat.sub_le_sub_right (hsupp u hu j).2 (a j)
  let emb : Kˣ ↪ K := ⟨Units.val, Units.val_injective⟩
  let S' : Fin m → Finset K := fun j ↦ (S j).map emb
  have hS'_card : ∀ j, (S' j).card = (S j).card := fun j ↦ Finset.card_map emb
  have hS' : ∀ j, e j < (S' j).card := fun j ↦ by
    rw [hS'_card]; exact lt_of_le_of_lt (he_le_ba j) (hS j)
  let mapBox : (Fin m → Kˣ) → (Fin m → K) := fun x j ↦ (x j : K)
  have hmapBox_inj : Function.Injective mapBox := fun _ _ hxy ↦
    funext fun j ↦ Units.ext (congrFun hxy j)
  have hsub : #{x ∈ Fintype.piFinset S | eval (fun j ↦ (x j : K)) f = 0} ≤
      #{y ∈ Fintype.piFinset S' | eval y g = 0} := by
    rw [← Finset.card_image_of_injective _ hmapBox_inj]
    refine Finset.card_le_card fun y hy ↦ ?_
    rcases Finset.mem_image.mp hy with ⟨x, hx, rfl⟩
    rw [Finset.mem_filter, Fintype.mem_piFinset] at hx ⊢
    refine ⟨fun j ↦ Finset.mem_map_of_mem emb (hx.1 j), ?_⟩
    have hfeval := hx.2
    rw [hfac, eval_mul, eval_monomial] at hfeval
    have hunit_ne : (1 * a₀.prod fun j k ↦ (x j : K) ^ k) ≠ 0 := by
      rw [one_mul, Finsupp.prod]
      exact Finset.prod_ne_zero_iff.mpr fun j _ ↦ pow_ne_zero _ (Units.ne_zero (x j))
    exact (mul_eq_zero.mp hfeval).resolve_left hunit_ne
  calc #{x ∈ Fintype.piFinset S | eval (fun j ↦ (x j : K)) f = 0}
      ≤ #{y ∈ Fintype.piFinset S' | eval y g = 0} := hsub
    _ ≤ (∏ j, (S' j).card) - ∏ j, ((S' j).card - e j) :=
        ncard_roots_box_le_footprint he_supp he_max S' hS'
    _ ≤ (∏ j, (S j).card) - ∏ j, ((S j).card - (b j - a j)) := by
        simp only [hS'_card]
        exact Nat.sub_le_sub_left
          (Finset.prod_le_prod fun j _ ↦ Nat.sub_le_sub_left (he_le_ba j) _) _

/-! ### Section 2: Augot–Stepanov Multiplicity Schwartz–Zippel Bound -/

private lemma rootMultiplicity_le_iff_taylor_coeff_zero {K : Type*} [Field K]
    {p : Polynomial K} (hp : p ≠ 0) (a : K) (n : ℕ) :
    n ≤ p.rootMultiplicity a ↔ ∀ k < n, (Polynomial.taylor a p).coeff k = 0 := by
  have hp_eq : p = (Polynomial.taylor a p).comp (Polynomial.X - Polynomial.C a) := by
    rw [Polynomial.taylor_apply, Polynomial.comp_assoc]
    simp
  rw [Polynomial.le_rootMultiplicity_iff hp]
  constructor
  · rintro ⟨q, rfl⟩ k hk
    have hcomp :
        Polynomial.taylor a ((Polynomial.X - Polynomial.C a) ^ n * q) =
          Polynomial.X ^ n * Polynomial.taylor a q := by
      simp [Polynomial.taylor_mul]
    rw [hcomp, Polynomial.coeff_X_pow_mul']
    exact ite_eq_right_iff.mpr fun hle ↦ absurd hle (not_le.mpr hk)
  · intro hzero
    have hdvd : Polynomial.X ^ n ∣ Polynomial.taylor a p := by
      rw [Polynomial.X_pow_dvd_iff]
      exact hzero
    rcases hdvd with ⟨q, hq⟩
    refine ⟨q.comp (Polynomial.X - Polynomial.C a), ?_⟩
    conv_lhs => rw [hp_eq, hq]
    simp [Polynomial.mul_comp]

private lemma taylor_coeff_rootMultiplicity_ne_zero {K : Type*} [Field K]
    {p : Polynomial K} (hp : p ≠ 0) (a : K) :
    (Polynomial.taylor a p).coeff (p.rootMultiplicity a) ≠ 0 := by
  intro hzero
  have hle : p.rootMultiplicity a + 1 ≤ p.rootMultiplicity a := by
    rw [rootMultiplicity_le_iff_taylor_coeff_zero hp]
    intro k hk
    rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hk) with hlt | rfl
    · exact (rootMultiplicity_le_iff_taylor_coeff_zero hp a _).mp le_rfl k hlt
    · exact hzero
  omega

private lemma sum_count_multiset_le_card {α : Type*} [DecidableEq α] (S : Finset α)
    (M : Multiset α) : ∑ a ∈ S, Multiset.count a M ≤ Multiset.card M := by
  induction M using Multiset.induction_on with
  | empty => simp
  | cons x M ih =>
    simp only [Multiset.count_cons, Finset.sum_add_distrib, Multiset.card_cons]
    have hind : (∑ a ∈ S, if a = x then 1 else 0) ≤ 1 := by
      by_cases hx : x ∈ S <;> simp [Finset.sum_ite_eq', hx]
    omega

private lemma sum_rootMultiplicity_le_natDegree {K : Type*} [Field K]
    {p : Polynomial K} (S : Finset K) :
    ∑ a ∈ S, p.rootMultiplicity a ≤ p.natDegree := by
  classical
  calc ∑ a ∈ S, p.rootMultiplicity a
      = ∑ a ∈ S, Multiset.count a p.roots :=
        Finset.sum_congr rfl fun _ _ ↦ (Polynomial.count_roots p).symm
    _ ≤ Multiset.card p.roots := sum_count_multiset_le_card S p.roots
    _ ≤ p.natDegree := p.card_roots'

private lemma coeff_taylor_C_monomial {K : Type*} [CommRing K] {n : ℕ}
    (x₀ : K) (c : MvPolynomial (Fin n) K) (k k₀ : ℕ) :
    (Polynomial.taylor (C x₀) (Polynomial.monomial k c)).coeff k₀ =
      C ((Polynomial.taylor x₀ (Polynomial.monomial k (1 : K))).coeff k₀) * c := by
  rw [← Polynomial.C_mul_X_pow_eq_monomial, ← Polynomial.C_mul_X_pow_eq_monomial,
    Polynomial.C_1, one_mul, Polynomial.taylor_mul, Polynomial.taylor_C, Polynomial.coeff_C_mul]
  have hpow : Polynomial.taylor (C x₀) ((Polynomial.X : Polynomial (MvPolynomial (Fin n) K)) ^ k) =
      (Polynomial.taylor x₀ (Polynomial.X ^ k)).map C := by
    simp [Polynomial.taylor_apply]
  rw [hpow, Polynomial.coeff_map, mul_comm]

private lemma degree_cons {n : ℕ} (k : ℕ) (u : Fin n →₀ ℕ) :
    (u.cons k).degree = u.degree + k := by
  simp only [Finsupp.degree_apply]
  rw [Finset.sum_subset (Finset.subset_univ (u.cons k).support)
      (fun i _ hi ↦ Finsupp.notMem_support_iff.mp hi),
    Finset.sum_subset (Finset.subset_univ u.support)
      (fun i _ hi ↦ Finsupp.notMem_support_iff.mp hi),
    Fin.sum_univ_succ]
  simp [Nat.add_comm]

private lemma degree_snoc {n : ℕ} (u : Fin n →₀ ℕ) (k : ℕ) :
    (u.snoc k).degree = u.degree + k := by
  simp only [Finsupp.degree_apply]
  rw [Finset.sum_subset (Finset.subset_univ (u.snoc k).support)
      (fun i _ hi ↦ Finsupp.notMem_support_iff.mp hi),
    Finset.sum_subset (Finset.subset_univ u.support)
      (fun i _ hi ↦ Finsupp.notMem_support_iff.mp hi),
    Fin.sum_univ_castSucc]
  simp

private lemma poly_sum_coeff {R : Type*} [Semiring R] (s : Finset ℕ)
    (g : ℕ → Polynomial R) (m : ℕ) :
    (∑ k ∈ s, g k).coeff m = ∑ k ∈ s, (g k).coeff m := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha _ => simp [Finset.sum_insert ha]

private lemma finSuccEquiv_natDegree_le {R : Type*} [CommSemiring R] {n : ℕ}
    (f : MvPolynomial (Fin (n + 1)) R) :
    (finSuccEquiv R n f).natDegree ≤ f.totalDegree := by
  refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun k hk ↦ ?_
  ext u
  simp only [AddMonoidAlgebra.coeff_zero]
  rw [finSuccEquiv_coeff_coeff]
  by_contra hne
  have hdeg : (u.cons k).degree ≤ f.totalDegree := le_totalDegree (mem_support_iff.mpr hne)
  rw [degree_cons] at hdeg
  omega

/-- **Augot–Stepanov multiplicity Schwartz–Zippel bound**: for `1 ≤ m`, a nonzero polynomial
`f : MvPolynomial (Fin m) K`, and a finite subset `S : Finset K`, the sum of vanishing orders of
`f` over the cube `S ^ m` is at most `f.totalDegree * S.card ^ (m - 1)`. -/
theorem sum_orderAt_toNat_le_totalDegree_mul_pow {K : Type*} [Field K] :
    ∀ {m : ℕ}, 1 ≤ m → ∀ {f : MvPolynomial (Fin m) K}, f ≠ 0 → ∀ (S : Finset K),
      ∑ x ∈ Fintype.piFinset (fun _ : Fin m ↦ S), (f.orderAt x).toNat ≤
        f.totalDegree * S.card ^ (m - 1)
  | 0, hm, _, _, _ => by omega
  | 1, _, f, hf, S => by
    classical
    generalize hP : finSuccEquiv K 0 f = P
    let p : Polynomial K := P.map (eval Fin.elim0)
    have hp_ne : p ≠ 0 := by
      intro hp0
      apply hf
      apply (finSuccEquiv K 0).injective
      rw [hP, map_zero]
      ext k
      have hk := congrArg (fun q : Polynomial K ↦ q.coeff k) hp0
      simp only [p, Polynomial.coeff_map, Polynomial.coeff_zero] at hk
      simp only [Polynomial.coeff_zero]
      have h0 : P.coeff k = C ((P.coeff k).coeff 0) := (P.coeff k).eq_C_of_isEmpty
      rw [h0, eval_C] at hk
      rw [h0, hk, map_zero]
    have hp_deg : p.natDegree ≤ f.totalDegree := by
      calc p.natDegree ≤ P.natDegree := Polynomial.natDegree_map_le
        _ = (finSuccEquiv K 0 f).natDegree := by rw [hP]
        _ ≤ f.totalDegree := finSuccEquiv_natDegree_le f
    have hpt (x₀ : K) : (f.orderAt (fun _ : Fin 1 ↦ x₀)).toNat ≤ p.rootMultiplicity x₀ := by
      let k₀ := p.rootMultiplicity x₀
      have hne : (Polynomial.taylor x₀ p).coeff k₀ ≠ 0 :=
        taylor_coeff_rootMultiplicity_ne_zero hp_ne x₀
      have hmv_ne : (taylor (fun _ : Fin 1 ↦ x₀) f).coeff ((0 : Fin 0 →₀ ℕ).cons k₀) ≠ 0 := by
        rw [coeff_taylor_cons, hP]
        have hev : ((taylor (Fin.tail fun _ : Fin 1 ↦ x₀))
            (((Polynomial.taylor (C x₀)) P).coeff k₀)).coeff 0 =
            (Polynomial.taylor x₀ p).coeff k₀ := by
          have hp_map : Polynomial.taylor x₀ p =
              (Polynomial.taylor (C x₀) P).map (eval Fin.elim0) := by
            simp [p, Polynomial.taylor_apply, Polynomial.map_comp]
          rw [hp_map, Polynomial.coeff_map]
          have htail : (Fin.tail fun _ : Fin 1 ↦ x₀) = Fin.elim0 := Subsingleton.elim _ _
          rw [htail]
          generalize ((Polynomial.taylor (C x₀)) P).coeff k₀ = q
          induction q using MvPolynomial.induction_on' with
          | monomial d c =>
            have hd0 : d = 0 := Subsingleton.elim _ _
            subst hd0
            simp
          | add q₁ q₂ ih₁ ih₂ => simp [ih₁, ih₂]
        rwa [hev]
      have hord : f.orderAt (fun _ : Fin 1 ↦ x₀) ≤ (k₀ : ℕ∞) := by
        have h := orderAt_le hmv_ne; rw [degree_cons] at h; simpa using h
      exact ENat.toNat_le_of_le_natCast hord
    have hcube : ∑ x ∈ Fintype.piFinset (fun _ : Fin 1 ↦ S), (f.orderAt x).toNat =
        ∑ x₀ ∈ S, (f.orderAt (fun _ : Fin 1 ↦ x₀)).toNat := by
      have hpi : Fintype.piFinset (fun _ : Fin 1 ↦ S) =
          (S ×ˢ Fintype.piFinset (fun _ : Fin 0 ↦ S)).map
            (Fin.consEquiv (fun _ : Fin 1 ↦ K)).toEmbedding := by
        have h := Finset.filter_piFinset_eq_map_consEquiv (fun _ : Fin 1 ↦ S) (fun _ ↦ True)
        simp only [Finset.filter_true] at h; exact h
      rw [hpi, Finset.sum_map, Finset.sum_product]
      refine Finset.sum_congr rfl fun x₀ _ ↦ ?_
      have huniv0 : Fintype.piFinset (fun _ : Fin 0 ↦ S) = {Fin.elim0} := by
        ext y; simp only [Fintype.mem_piFinset, Finset.mem_singleton]
        exact ⟨fun _ ↦ Subsingleton.elim _ _, fun h i ↦ Fin.elim0 i⟩
      rw [huniv0, Finset.sum_singleton]
      congr 2; ext i; fin_cases i; simp
    rw [hcube, Nat.sub_self, pow_zero, mul_one]
    calc ∑ x₀ ∈ S, (f.orderAt (fun _ : Fin 1 ↦ x₀)).toNat
        ≤ ∑ x₀ ∈ S, p.rootMultiplicity x₀ := Finset.sum_le_sum fun x₀ _ ↦ hpt x₀
      _ ≤ p.natDegree := sum_rootMultiplicity_le_natDegree S
      _ ≤ f.totalDegree := hp_deg
  | (n + 1) + 1, _, f, hf, S => by
    generalize hP : finSuccEquiv K (n + 1) f = P
    have hP_ne : P ≠ 0 := by rw [← hP]; exact EmbeddingLike.map_ne_zero_iff.mpr hf
    let D : ℕ := P.natDegree
    let gD : MvPolynomial (Fin (n + 1)) K := P.coeff D
    have hgD_ne : gD ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hP_ne
    have hdeg_sum : gD.totalDegree + D ≤ f.totalDegree := by
      rw [totalDegree, Finset.sup_add (support_nonempty.mpr hgD_ne)]
      refine Finset.sup_le fun u hu ↦ ?_
      have hcons_supp : u.cons D ∈ f.support := by
        rw [mem_support_iff, ← finSuccEquiv_coeff_coeff, hP]; exact mem_support_iff.mp hu
      have hdeg : (u.cons D).degree ≤ f.totalDegree := le_totalDegree hcons_supp
      rwa [degree_cons] at hdeg
    have hpt_fiber (x' : Fin (n + 1) → K) :
        ∑ x₀ ∈ S, (f.orderAt (Fin.cons x₀ x')).toNat ≤ S.card * (gD.orderAt x').toNat + D := by
      classical
      obtain ⟨μ, hμ⟩ := ENat.ne_top_iff_exists.mp (orderAt_eq_top_iff.not.mpr hgD_ne)
      have hμ_toNat : (gD.orderAt x').toNat = μ := by rw [← hμ]; rfl
      obtain ⟨α', hα'_ne, hα'_deg⟩ := (orderAt_eq_coe_iff.mp hμ.symm).1
      let h : Polynomial K := ∑ k ∈ Finset.range (D + 1),
        Polynomial.monomial k ((taylor x' (P.coeff k)).coeff α')
      have hhD : h.coeff D ≠ 0 := by
        have hmem : D ∈ Finset.range (D + 1) := Finset.mem_range.mpr (Nat.lt_succ_self D)
        dsimp only [h]; rw [poly_sum_coeff, Finset.sum_eq_single D]
        · simpa [gD] using hα'_ne
        · intro k _ hne; rw [Polynomial.coeff_monomial, Finsupp.single_apply]
          exact ite_eq_right_iff.mpr fun heq ↦ absurd heq hne
        · intro hnot; exact absurd hmem hnot
      have hh_ne : h ≠ 0 := fun hh0 ↦ hhD (by simp [hh0])
      have hh_deg : h.natDegree ≤ D := by
        refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun k hk ↦ ?_
        dsimp only [h]; rw [poly_sum_coeff]
        refine Finset.sum_eq_zero fun j hj ↦ ?_
        rw [Polynomial.coeff_monomial, Finsupp.single_apply]
        refine ite_eq_right_iff.mpr fun heq ↦ ?_
        have hj' : j ≤ D := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj); omega
      have hstep (x₀ : K) : (f.orderAt (Fin.cons x₀ x')).toNat ≤ μ + h.rootMultiplicity x₀ := by
        let k₀ := h.rootMultiplicity x₀
        have hk₀_ne : (Polynomial.taylor x₀ h).coeff k₀ ≠ 0 :=
          taylor_coeff_rootMultiplicity_ne_zero hh_ne x₀
        have hP_sum : P = ∑ k ∈ Finset.range (D + 1), Polynomial.monomial k (P.coeff k) :=
          Polynomial.as_sum_range' P (D + 1) (Nat.lt_succ_self D)
        have hcoeff_eq :
            (taylor (Fin.cons x₀ x') f).coeff (α'.cons k₀) = (Polynomial.taylor x₀ h).coeff k₀ := by
          rw [coeff_taylor_cons, Fin.cons_zero, Fin.tail_cons, hP, hP_sum, map_sum,
            poly_sum_coeff, map_sum, coeff_sum]
          dsimp only [h]; rw [map_sum, poly_sum_coeff]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [coeff_taylor_C_monomial, C_mul', map_smul, coeff_smul, smul_eq_mul,
            ← Polynomial.C_mul_X_pow_eq_monomial, ← Polynomial.C_mul_X_pow_eq_monomial,
            Polynomial.C_1, one_mul, Polynomial.taylor_mul, Polynomial.taylor_C,
            Polynomial.coeff_C_mul, mul_comm]
        have hmv_ne : (taylor (Fin.cons x₀ x') f).coeff (α'.cons k₀) ≠ 0 := by rwa [hcoeff_eq]
        have hord : f.orderAt (Fin.cons x₀ x') ≤ ((μ + k₀ : ℕ) : ℕ∞) := by
          have h1 := orderAt_le hmv_ne; rw [degree_cons, hα'_deg] at h1; exact h1
        exact ENat.toNat_le_of_le_natCast hord
      calc ∑ x₀ ∈ S, (f.orderAt (Fin.cons x₀ x')).toNat
          ≤ ∑ x₀ ∈ S, (μ + h.rootMultiplicity x₀) := Finset.sum_le_sum fun x₀ _ ↦ hstep x₀
        _ = S.card * μ + ∑ x₀ ∈ S, h.rootMultiplicity x₀ := by
            simp [Finset.sum_add_distrib, mul_comm]
        _ ≤ S.card * (gD.orderAt x').toNat + D := by
            rw [hμ_toNat]
            exact Nat.add_le_add_left ((sum_rootMultiplicity_le_natDegree S).trans hh_deg) _
    have hIH := sum_orderAt_toNat_le_totalDegree_mul_pow (Nat.succ_pos n) hgD_ne S
    have hcube :
        ∑ x ∈ Fintype.piFinset (fun _ : Fin ((n + 1) + 1) ↦ S), (f.orderAt x).toNat =
          ∑ x' ∈ Fintype.piFinset (fun _ : Fin (n + 1) ↦ S),
            ∑ x₀ ∈ S, (f.orderAt (Fin.cons x₀ x')).toNat := by
      have hpi : Fintype.piFinset (fun _ : Fin ((n + 1) + 1) ↦ S) =
          (S ×ˢ Fintype.piFinset (fun _ : Fin (n + 1) ↦ S)).map
            (Fin.consEquiv (fun _ : Fin ((n + 1) + 1) ↦ K)).toEmbedding := by
        have h := Finset.filter_piFinset_eq_map_consEquiv
          (fun _ : Fin ((n + 1) + 1) ↦ S) (fun _ ↦ True)
        simp only [Finset.filter_true] at h; exact h
      rw [hpi, Finset.sum_map, Finset.sum_product_right]; rfl
    rw [hcube]
    calc ∑ x' ∈ Fintype.piFinset (fun _ : Fin (n + 1) ↦ S),
          ∑ x₀ ∈ S, (f.orderAt (Fin.cons x₀ x')).toNat
        ≤ ∑ x' ∈ Fintype.piFinset (fun _ : Fin (n + 1) ↦ S), (S.card * (gD.orderAt x').toNat + D) :=
          Finset.sum_le_sum fun x' _ ↦ hpt_fiber x'
      _ = S.card * (∑ x' ∈ Fintype.piFinset (fun _ : Fin (n + 1) ↦ S), (gD.orderAt x').toNat) +
            D * S.card ^ (n + 1) := by
          simp [Finset.sum_add_distrib, ← Finset.mul_sum, card_piFinset, mul_comm]
      _ ≤ S.card * (gD.totalDegree * S.card ^ n) + D * S.card ^ (n + 1) :=
          Nat.add_le_add_right (Nat.mul_le_mul_left _ hIH) _
      _ = (gD.totalDegree + D) * S.card ^ (n + 1) := by rw [pow_succ']; ring
      _ ≤ f.totalDegree * S.card ^ (n + 1) := Nat.mul_le_mul_right _ hdeg_sum

/-! ### Section 3: Geil–Thomsen Multiplicity Footprint Bound -/

/-- The Geil–Thomsen degree-to-grid-size threshold
`(r ^ (1 / k) - 1) / (r ^ (1 / k) - 1 / r)` controlling the induction step for multiplicity
footprint bounds in `k` remaining coordinates at vanishing multiplicity `r`. -/
@[expose] noncomputable def geilThomsenThreshold (r : ℕ) (k : ℕ) : ℝ :=
  (r ^ ((1 : ℝ) / k) - 1) / (r ^ ((1 : ℝ) / k) - (1 : ℝ) / r)

/-- Definitional unfolding of `MvPolynomial.geilThomsenThreshold`. -/
theorem geilThomsenThreshold_def (r : ℕ) (k : ℕ) :
    geilThomsenThreshold r k =
      (r ^ ((1 : ℝ) / k) - 1) / (r ^ ((1 : ℝ) / k) - (1 : ℝ) / r) :=
  rfl

private lemma geilThomsenThreshold_zero_left (k : ℕ) :
    geilThomsenThreshold 1 k = 0 := by
  simp [geilThomsenThreshold]

private lemma geilThomsenThreshold_pos_and_lt_one {r k : ℕ} (hr : 2 ≤ r) (hk : 1 ≤ k) :
    0 < geilThomsenThreshold r k ∧ geilThomsenThreshold r k < 1 := by
  have hr1 : (1 : ℝ) < (r : ℝ) := by exact_mod_cast hr
  have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hu1 : (1 : ℝ) < (r : ℝ) ^ ((1 : ℝ) / k) :=
    Real.one_lt_rpow hr1 (div_pos zero_lt_one hkpos)
  have hinv : (1 : ℝ) / r < 1 := (div_lt_one (by positivity)).mpr hr1
  have hden : 0 < (r : ℝ) ^ ((1 : ℝ) / k) - (1 : ℝ) / r := by linarith
  rw [geilThomsenThreshold]
  refine ⟨div_pos (by linarith) hden, (div_lt_one hden).mpr (by linarith)⟩

private lemma geilThomsenThreshold_two_antitone {k : ℕ} (hk : 1 ≤ k) :
    geilThomsenThreshold 2 (k + 1) ≤ geilThomsenThreshold 2 k := by
  have hk1 : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hk2 : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos k
  have hexp : (1 : ℝ) / ((k + 1 : ℕ) : ℝ) ≤ (1 : ℝ) / (k : ℝ) :=
    one_div_le_one_div_of_le hk1 (by exact_mod_cast Nat.le_succ k)
  have ha1 : (1 : ℝ) < (2 : ℝ) ^ ((1 : ℝ) / ((k + 1 : ℕ) : ℝ)) :=
    Real.one_lt_rpow (by norm_num) (div_pos zero_lt_one hk2)
  have hab : (2 : ℝ) ^ ((1 : ℝ) / ((k + 1 : ℕ) : ℝ)) ≤ (2 : ℝ) ^ ((1 : ℝ) / (k : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp
  simp only [geilThomsenThreshold, Nat.cast_ofNat]
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith

private lemma geilThomsenThreshold_two_le {r k : ℕ} (hr : 2 ≤ r) (hk : 1 ≤ k) :
    geilThomsenThreshold 2 k ≤ geilThomsenThreshold r k := by
  have hr2 : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have hr1 : (1 : ℝ) < (r : ℝ) := by linarith
  have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hkne : (k : ℝ) ≠ 0 := ne_of_gt hkpos
  set a : ℝ := (2 : ℝ) ^ ((1 : ℝ) / k)
  set b : ℝ := (r : ℝ) ^ ((1 : ℝ) / k)
  have ha1 : 1 < a := Real.one_lt_rpow (by norm_num) (div_pos zero_lt_one hkpos)
  have hab : a ≤ b := Real.rpow_le_rpow (by norm_num) hr2 (div_nonneg zero_le_one (le_of_lt hkpos))
  have hak : a ^ k = 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), one_div_mul_cancel hkne,
      Real.rpow_one]
  have hbk : b ^ k = (r : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity), one_div_mul_cancel hkne,
      Real.rpow_one]
  have hgeom_a : (a - 1) * ∑ i ∈ Finset.range (k + 1), a ^ i = a ^ (k + 1) - 1 :=
    mul_comm (a - 1) _ ▸ geom_sum_mul a (k + 1)
  have hgeom_b : (b - 1) * ∑ i ∈ Finset.range (k + 1), b ^ i = b ^ (k + 1) - 1 :=
    mul_comm (b - 1) _ ▸ geom_sum_mul b (k + 1)
  have hsum_a_pos : 0 < ∑ i ∈ Finset.range (k + 1), a ^ i :=
    Finset.sum_pos (fun i _ ↦ pow_pos (by linarith) i) ⟨0, Finset.mem_range.mpr (Nat.succ_pos k)⟩
  have hsum_b_pos : 0 < ∑ i ∈ Finset.range (k + 1), b ^ i :=
    Finset.sum_pos (fun i _ ↦ pow_pos (by linarith) i) ⟨0, Finset.mem_range.mpr (Nat.succ_pos k)⟩
  have hden_a : a - (1 : ℝ) / 2 = (a ^ (k + 1) - 1) / a ^ k := by rw [pow_succ', hak]; field_simp
  have hden_b : b - (1 : ℝ) / r = (b ^ (k + 1) - 1) / b ^ k := by rw [pow_succ', hbk]; field_simp
  have hT_a : geilThomsenThreshold 2 k = a ^ k / ∑ i ∈ Finset.range (k + 1), a ^ i := by
    simp only [geilThomsenThreshold, Nat.cast_ofNat]
    change (a - 1) / (a - 1 / 2) = _; rw [hden_a, ← hgeom_a]
    have ha_ne : a - 1 ≠ 0 := by linarith
    have hak_ne : a ^ k ≠ 0 := by positivity
    field_simp
  have hT_b : geilThomsenThreshold r k = b ^ k / ∑ i ∈ Finset.range (k + 1), b ^ i := by
    rw [geilThomsenThreshold]; change (b - 1) / (b - 1 / r) = _; rw [hden_b, ← hgeom_b]
    have hb_ne : b - 1 ≠ 0 := by linarith
    have hbk_ne : b ^ k ≠ 0 := by positivity
    field_simp
  rw [hT_a, hT_b, div_le_div_iff₀ hsum_a_pos hsum_b_pos, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun i hi ↦ ?_
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))
  calc a ^ (i + d) * b ^ i = (a ^ i * b ^ i) * a ^ d := by ring
    _ ≤ (a ^ i * b ^ i) * b ^ d :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) hab d) (by positivity)
    _ = b ^ (i + d) * a ^ i := by ring

private lemma rpow_neg_inv_secant {r n t : ℕ} (hr : 2 ≤ r) (hn : 1 ≤ n) (ht : t ≤ r - 1) :
    (((r : ℝ) - t) / r) ^ ((1 : ℝ) / n) ≤
      1 - ((1 - ((r : ℝ) ^ ((1 : ℝ) / n))⁻¹) / ((r : ℝ) - 1)) * ((r : ℝ) / (r - t) - 1) := by
  have hr2 : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have hr1 : (1 : ℝ) < (r : ℝ) := by linarith
  have hrt1 : (1 : ℝ) ≤ (r : ℝ) - t := by
    have hcast : ((1 : ℕ) : ℝ) ≤ ((r - t : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ r - t)
    rwa [Nat.cast_sub (by omega : t ≤ r), Nat.cast_one] at hcast
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  set w : ℝ := (r : ℝ) / ((r : ℝ) - t)
  have hw1 : 1 ≤ w := (one_le_div (by linarith)).mpr (by linarith [show (0 : ℝ) ≤ t by positivity])
  have hwr : w ≤ (r : ℝ) := (div_le_iff₀ (by linarith)).mpr (by nlinarith)
  set lam : ℝ := (w - 1) / ((r : ℝ) - 1)
  have hlam0 : 0 ≤ lam := div_nonneg (by linarith) (by linarith)
  have hlam1 : lam ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
  have hw_comb : (1 - lam) * 1 + lam * (r : ℝ) = w := by simp only [lam]; field_simp; ring
  have hamgm1 : (r : ℝ) ^ lam ≤ w := by
    have h := Real.geom_mean_le_arith_mean2_weighted (p₁ := 1) (p₂ := (r : ℝ))
      (sub_nonneg.mpr hlam1) hlam0 zero_le_one (by linarith) (sub_add_cancel 1 lam)
    rw [hw_comb, Real.one_rpow, one_mul] at h
    exact h
  have hrpow_lam_pos : 0 < (r : ℝ) ^ lam := Real.rpow_pos_of_pos (by linarith) lam
  have hneg_exp : -((1 : ℝ) / n) ≤ 0 := neg_nonpos.mpr (div_nonneg zero_le_one (le_of_lt hn_pos))
  have hstep1 : w ^ (-((1 : ℝ) / n)) ≤ ((r : ℝ) ^ lam) ^ (-((1 : ℝ) / n)) :=
    Real.rpow_le_rpow_of_nonpos hrpow_lam_pos hamgm1 hneg_exp
  have hstep2 : ((r : ℝ) ^ lam) ^ (-((1 : ℝ) / n)) =
      (1 : ℝ) ^ (1 - lam) * ((r : ℝ) ^ (-((1 : ℝ) / n))) ^ lam := by
    rw [Real.one_rpow, one_mul, ← Real.rpow_mul (by linarith), ← Real.rpow_mul (by linarith),
      mul_comm lam]
  have hamgm2 : (1 : ℝ) ^ (1 - lam) * ((r : ℝ) ^ (-((1 : ℝ) / n))) ^ lam ≤
      (1 - lam) * 1 + lam * ((r : ℝ) ^ (-((1 : ℝ) / n))) :=
    Real.geom_mean_le_arith_mean2_weighted (p₁ := 1) (p₂ := (r : ℝ) ^ (-((1 : ℝ) / n)))
      (sub_nonneg.mpr hlam1) hlam0 zero_le_one (Real.rpow_nonneg (by linarith) _)
      (sub_add_cancel 1 lam)
  have hbase : (((r : ℝ) - t) / r) ^ ((1 : ℝ) / n) = w ^ (-((1 : ℝ) / n)) := by
    have hinv : ((r : ℝ) - t) / r = w⁻¹ := by simp [w, inv_div]
    rw [hinv, Real.inv_rpow (by positivity), Real.rpow_neg (by positivity)]
  have hrhs : (1 - lam) * 1 + lam * ((r : ℝ) ^ (-((1 : ℝ) / n))) =
      1 - ((1 - ((r : ℝ) ^ ((1 : ℝ) / n))⁻¹) / ((r : ℝ) - 1)) * (w - 1) := by
    rw [Real.rpow_neg (by linarith)]; simp only [lam]; ring
  rw [hbase, ← hrhs]; exact hstep1.trans (hstep2.trans_le hamgm2)

private lemma geilThomsen_chord_ineq {n r t : ℕ} (hn : 1 ≤ n) (hr : 2 ≤ r) (ht : t ≤ r - 1)
    (s i : Fin n → ℝ) (hi0 : ∀ j, 0 ≤ i j)
    (hsi : ∀ j, i j ≤ s j * geilThomsenThreshold r n) :
    (1 - (t : ℝ) / r) * ∏ j, (s j - i j / r) ≤ ∏ j, (s j - i j / (r - t)) := by
  have hT := geilThomsenThreshold_pos_and_lt_one hr hn
  have hr2 : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have hrt_pos : (0 : ℝ) < (r : ℝ) - t := by
    have : 1 ≤ r - t := by omega
    have hcast : ((1 : ℕ) : ℝ) ≤ ((r - t : ℕ) : ℝ) := by exact_mod_cast this
    rw [Nat.cast_sub (by omega : t ≤ r), Nat.cast_one] at hcast
    linarith
  have hs_nonneg : ∀ j, 0 ≤ s j := by
    intro j
    by_contra hlt
    push Not at hlt
    have hprod_neg : s j * geilThomsenThreshold r n < 0 :=
      mul_neg_of_neg_of_pos hlt hT.1
    linarith [hi0 j, hsi j]
  by_cases hzero : ∃ j, s j = 0
  · obtain ⟨j₀, hj₀⟩ := hzero
    have hi_j₀ : i j₀ = 0 := by
      have := hsi j₀
      rw [hj₀, zero_mul] at this
      linarith [hi0 j₀]
    have hL : ∏ j, (s j - i j / r) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ j₀) (by simp [hj₀, hi_j₀])
    have hR : ∏ j, (s j - i j / (r - t)) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ j₀) (by simp [hj₀, hi_j₀])
    rw [hL, hR, mul_zero]
  · push Not at hzero
    have hs_pos : ∀ j, 0 < s j := fun j ↦ lt_of_le_of_ne (hs_nonneg j) (Ne.symm (hzero j))
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    have hkne : (n : ℝ) ≠ 0 := ne_of_gt hn_pos
    set u : ℝ := (r : ℝ) ^ ((1 : ℝ) / n)
    have hu1 : 1 < u := Real.one_lt_rpow (by linarith) (div_pos zero_lt_one hn_pos)
    have hden_u : 0 < u - (1 : ℝ) / r := by
      have : (1 : ℝ) / r < 1 := (div_lt_one (by linarith)).mpr (by linarith)
      linarith
    set c : ℝ := (((r : ℝ) - t) / r) ^ ((1 : ℝ) / n)
    have hc_nonneg : 0 ≤ c := Real.rpow_nonneg (div_nonneg (le_of_lt hrt_pos) (by linarith)) _
    have hsec : c ≤ 1 - ((1 - u⁻¹) / ((r : ℝ) - 1)) * ((r : ℝ) / ((r : ℝ) - t) - 1) :=
      rpow_neg_inv_secant hr hn ht
    have hsr_nonneg : ∀ j, 0 ≤ s j - i j / r := by
      intro j
      have h1 : i j ≤ s j := by
        simpa using (hsi j).trans (mul_le_mul_of_nonneg_left (le_of_lt hT.2) (hs_nonneg j))
      have h2 : i j / r ≤ i j := div_le_self (hi0 j) (by linarith)
      linarith
    have hfactor : ∀ j, c * (s j - i j / r) ≤ s j - i j / (r - t) := by
      intro j
      have h1 : c * (s j - i j / r) ≤
          (1 - ((1 - u⁻¹) / ((r : ℝ) - 1)) * ((r : ℝ) / ((r : ℝ) - t) - 1)) * (s j - i j / r) :=
        mul_le_mul_of_nonneg_right hsec (hsr_nonneg j)
      have h2 : i j * (u - (1 : ℝ) / r) ≤ s j * (u - 1) := by
        have hraw := hsi j
        rw [geilThomsenThreshold, mul_div_assoc', le_div_iff₀ hden_u] at hraw
        exact hraw
      have h3 : i j * u * (1 - (1 : ℝ) / r) ≤ (u - 1) * (s j - i j / r) := by
        have hid : (u - 1) * (s j - i j / r) - i j * u * (1 - (1 : ℝ) / r) =
            s j * (u - 1) - i j * (u - (1 : ℝ) / r) := by ring
        linarith
      have h4 : i j / r ≤ ((1 - u⁻¹) / ((r : ℝ) - 1)) * (s j - i j / r) := by
        have hu_pos : 0 < u := by linarith
        have hr1_pos : 0 < (r : ℝ) - 1 := by linarith
        have hr_pos : 0 < (r : ℝ) := by linarith
        have h3' : i j * (1 - (1 : ℝ) / r) ≤ (1 - u⁻¹) * (s j - i j / r) := by
          have := div_le_div_of_nonneg_right h3 (le_of_lt hu_pos)
          have hlhs : i j * u * (1 - (1 : ℝ) / r) / u = i j * (1 - (1 : ℝ) / r) := by field_simp
          have hrhs : (u - 1) * (s j - i j / r) / u = (1 - u⁻¹) * (s j - i j / r) := by field_simp
          rwa [hlhs, hrhs] at this
        have h3'' : i j * ((r : ℝ) - 1) / r ≤ (1 - u⁻¹) * (s j - i j / r) := by
          convert h3' using 1
          field_simp
        calc i j / r = (i j * ((r : ℝ) - 1) / r) / ((r : ℝ) - 1) := by field_simp
          _ ≤ ((1 - u⁻¹) * (s j - i j / r)) / ((r : ℝ) - 1) :=
              div_le_div_of_nonneg_right h3'' (le_of_lt hr1_pos)
          _ = ((1 - u⁻¹) / ((r : ℝ) - 1)) * (s j - i j / r) := by ring
      have ht_nonneg : (0 : ℝ) ≤ (t : ℝ) / ((r : ℝ) - t) :=
        div_nonneg (Nat.cast_nonneg t) (le_of_lt hrt_pos)
      have h5 : (1 - ((1 - u⁻¹) / ((r : ℝ) - 1)) * ((r : ℝ) / ((r : ℝ) - t) - 1)) *
          (s j - i j / r) ≤ s j - i j / (r - t) := by
        have hwsub : (r : ℝ) / ((r : ℝ) - t) - 1 = (t : ℝ) / ((r : ℝ) - t) := by
          field_simp
          ring
        rw [hwsub]
        have hmul := mul_le_mul_of_nonneg_left h4 ht_nonneg
        have hdiff : (s j - i j / r) - (t : ℝ) / ((r : ℝ) - t) * (i j / r) =
            s j - i j / ((r : ℝ) - t) := by
          field_simp
          ring
        linarith
      exact h1.trans h5
    have hprod_le : ∏ j : Fin n, (c * (s j - i j / r)) ≤ ∏ j : Fin n, (s j - i j / (r - t)) := by
      suffices ∀ S : Finset (Fin n),
          ∏ j ∈ S, (c * (s j - i j / r)) ≤ ∏ j ∈ S, (s j - i j / (r - t)) from this Finset.univ
      intro S
      induction S using Finset.induction_on with
      | empty => simp
      | insert a S ha ih =>
        rw [Finset.prod_insert ha, Finset.prod_insert ha]
        exact mul_le_mul (hfactor a) ih
          (Finset.prod_nonneg fun j _ ↦ mul_nonneg hc_nonneg (hsr_nonneg j))
          (le_trans (mul_nonneg hc_nonneg (hsr_nonneg a)) (hfactor a))
    have hcn : c ^ n = 1 - (t : ℝ) / r := by
      simp only [c]
      rw [← Real.rpow_natCast, ← Real.rpow_mul (div_nonneg (le_of_lt hrt_pos) (by linarith)),
        one_div_mul_cancel hkne, Real.rpow_one]
      field_simp
    simpa [Finset.prod_mul_distrib, hcn] using hprod_le

private lemma card_filter_piFinset_snoc {n : ℕ} {α : Fin (n + 1) → Type*}
    (S : ∀ i, Finset (α i)) (P : (∀ i, α i) → Prop) [DecidablePred P] :
    #{x ∈ Fintype.piFinset S | P x} =
      ∑ β ∈ S (Fin.last n), #{α' ∈ Fintype.piFinset (Fin.init S) | P (Fin.snoc α' β)} := by
  classical
  have hpi : Fintype.piFinset S =
      (S (Fin.last n) ×ˢ Fintype.piFinset (Fin.init S)).map (Fin.snocEquiv α).toEmbedding := by
    have h := Finset.filter_piFinset_eq_map_snocEquiv S (fun _ ↦ True)
    simp only [Finset.filter_true] at h
    exact h
  rw [hpi, Finset.filter_map, Finset.card_map, Finset.product_eq_biUnion,
    Finset.filter_biUnion, Finset.card_biUnion]
  · refine Finset.sum_congr rfl fun β _ ↦ ?_
    rw [Finset.filter_image,
      Finset.card_image_of_injective _ (fun _ _ h ↦ (Prod.mk.inj h).2)]
    rfl
  · intro β₁ _ β₂ _ hne
    simp only [Function.onFun, Finset.disjoint_left]
    intro p hp₁ hp₂
    rw [Finset.mem_filter, Finset.mem_image] at hp₁ hp₂
    obtain ⟨⟨_, _, rfl⟩, _⟩ := hp₁
    obtain ⟨⟨_, _, heq⟩, _⟩ := hp₂
    exact hne (Prod.mk.inj heq).1.symm

private lemma coeff_taylor_snoc_comm {K : Type*} [CommRing K] {n : ℕ}
    (α : Fin n → K) (β : K) (H : MvPolynomial (Fin n) (Polynomial K))
    (u : Fin n →₀ ℕ) (t : ℕ) :
    (Polynomial.taylor β ((taylor (Polynomial.C ∘ α) H).coeff u)).coeff t =
      (taylor α (∑ v ∈ H.support,
        monomial v ((Polynomial.taylor β (H.coeff v)).coeff t))).coeff u := by
  let φ : Polynomial K →ₗ[K] K :=
    { toFun := fun q ↦ (Polynomial.taylor β q).coeff t
      map_add' := fun q₁ q₂ ↦ by simp
      map_smul' := fun c q ↦ by
        simp [Algebra.smul_def, Polynomial.taylor_mul, Polynomial.taylor_C,
          Polynomial.coeff_C_mul] }
  change φ ((taylor (Polynomial.C ∘ α) H).coeff u) =
    (taylor α (∑ v ∈ H.support, monomial v (φ (H.coeff v)))).coeff u
  induction H using MvPolynomial.induction_on' with
  | monomial d q =>
    have hsum : (∑ v ∈ (monomial d q).support, monomial v (φ ((monomial d q).coeff v))) =
        monomial d (φ q) := by
      by_cases hd : d ∈ (monomial d q).support
      · rw [Finset.sum_eq_single d]
        · simp
        · intro v _ hne
          simp [coeff_monomial, Ne.symm hne]
        · intro hnot
          exact absurd hd hnot
      · have hq0 : q = 0 := by
          simpa using notMem_support_iff.mp hd
        subst hq0
        simp
    rw [hsum]
    have h1 : taylor (Polynomial.C ∘ α) (monomial d q) =
        C q * map Polynomial.C (taylor α (monomial d 1)) := by
      have hm : monomial d q = C q * monomial d 1 := by rw [C_mul_monomial, mul_one]
      rw [hm, map_mul, taylor_C, map_taylor]
      simp only [map_monomial, map_one]
      rfl
    rw [h1, C_mul', coeff_smul, smul_eq_mul, coeff_map, mul_comm]
    have hphi_mul : φ (Polynomial.C (((taylor α (monomial d 1)).coeff u)) * q) =
        ((taylor α (monomial d 1)).coeff u) * φ q := by
      rw [← Polynomial.smul_eq_C_mul, map_smul, smul_eq_mul]
    rw [hphi_mul]
    have h2 : monomial d (φ q) = C (φ q) * monomial d 1 := by rw [C_mul_monomial, mul_one]
    rw [h2, map_mul, taylor_C, C_mul', coeff_smul, smul_eq_mul, mul_comm]
  | add H₁ H₂ hH₁ hH₂ =>
    have hsum_add :
        (∑ v ∈ (H₁ + H₂).support, monomial v (φ ((H₁ + H₂).coeff v))) =
          (∑ v ∈ H₁.support, monomial v (φ (H₁.coeff v))) +
            ∑ v ∈ H₂.support, monomial v (φ (H₂.coeff v)) := by
      have hs1 : (∑ v ∈ (H₁ + H₂).support, monomial v (φ ((H₁ + H₂).coeff v))) =
          ∑ v ∈ H₁.support ∪ H₂.support, monomial v (φ ((H₁ + H₂).coeff v)) :=
        Finset.sum_subset support_add fun v _ hv ↦ by
          rw [notMem_support_iff.mp hv, map_zero, monomial_zero]
      have hs2 : (∑ v ∈ H₁.support, monomial v (φ (H₁.coeff v))) =
          ∑ v ∈ H₁.support ∪ H₂.support, monomial v (φ (H₁.coeff v)) :=
        Finset.sum_subset Finset.subset_union_left fun v _ hv ↦ by
          rw [notMem_support_iff.mp hv, map_zero, monomial_zero]
      have hs3 : (∑ v ∈ H₂.support, monomial v (φ (H₂.coeff v))) =
          ∑ v ∈ H₁.support ∪ H₂.support, monomial v (φ (H₂.coeff v)) :=
        Finset.sum_subset Finset.subset_union_right fun v _ hv ↦ by
          rw [notMem_support_iff.mp hv, map_zero, monomial_zero]
      rw [hs1, hs2, hs3, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      simp [AddMonoidAlgebra.coeff_add, map_add]
    rw [hsum_add, map_add, map_add]
    simp [AddMonoidAlgebra.coeff_add, map_add, hH₁, hH₂]

private lemma geilThomsen_fiber_reduction {K : Type*} [Field K] {n : ℕ}
    {f : MvPolynomial (Fin (n + 1)) K} {e : Fin (n + 1) →₀ ℕ}
    (he_supp : e ∈ f.support) (he_max : ∀ u ∈ f.support, toLex u ≤ toLex e) :
    let e' := Finsupp.init e
    let g := (optionEquivRight K (Fin n) (rename finSuccEquivLast f)).coeff e'
    g ≠ 0 ∧ g.natDegree ≤ e (Fin.last n) ∧
      ∀ (β : K) {r : ℕ}, g.rootMultiplicity β < r →
        ∃ F : MvPolynomial (Fin n) K,
          e' ∈ F.support ∧ (∀ u ∈ F.support, toLex u ≤ toLex e') ∧
          ∀ α : Fin n → K, (r : ℕ∞) ≤ f.orderAt (Fin.snoc α β) →
            ((r - g.rootMultiplicity β : ℕ) : ℕ∞) ≤ F.orderAt α := by
  intro e' g
  let H : MvPolynomial (Fin n) (Polynomial K) :=
    optionEquivRight K (Fin n) (rename finSuccEquivLast f)
  have hge' : g.coeff (e (Fin.last n)) ≠ 0 := by
    have hcoeff_eq : g.coeff (e (Fin.last n)) = f.coeff (Finsupp.snoc e' (e (Fin.last n))) :=
      optionEquivRight_rename_finSuccEquivLast_coeff_coeff f e' (e (Fin.last n))
    rw [hcoeff_eq, Finsupp.snoc_init_self]
    exact mem_support_iff.mp he_supp
  have hg_ne : g ≠ 0 := fun hg0 ↦ hge' (by simp [hg0])
  have hg_deg : g.natDegree ≤ e (Fin.last n) := by
    refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun k hk ↦ ?_
    rw [optionEquivRight_rename_finSuccEquivLast_coeff_coeff]
    by_contra hne
    have hle := he_max (Finsupp.snoc e' k) (mem_support_iff.mpr hne)
    have he_eq : e = Finsupp.snoc e' (e (Fin.last n)) := (Finsupp.snoc_init_self e).symm
    rw [he_eq] at hle
    rcases eq_or_lt_of_le hle with heq | hlt
    · have hk0 : k = e (Fin.last n) := by
        have := congrArg (fun z : Lex (Fin (n + 1) →₀ ℕ) ↦ (ofLex z) (Fin.last n)) heq
        simpa using this
      omega
    · rw [Finsupp.toLex_snoc_lt_toLex_snoc_iff] at hlt
      rcases hlt with hlt_init | ⟨_, hlt_last⟩
      · exact lt_irrefl _ hlt_init
      · omega
  refine ⟨hg_ne, hg_deg, fun β {r} htr ↦ ?_⟩
  let t : ℕ := g.rootMultiplicity β
  let F : MvPolynomial (Fin n) K :=
    ∑ v ∈ H.support, monomial v ((Polynomial.taylor β (H.coeff v)).coeff t)
  have hF_coeff (u : Fin n →₀ ℕ) :
      F.coeff u = (Polynomial.taylor β (H.coeff u)).coeff t := by
    simp only [F, coeff_sum, coeff_monomial]
    by_cases hu : u ∈ H.support
    · rw [Finset.sum_eq_single u]
      · simp
      · intro v _ hne
        exact ite_eq_right_iff.mpr fun heq ↦ absurd heq hne
      · intro hnot
        exact absurd hu hnot
    · have hHu0 : H.coeff u = 0 := notMem_support_iff.mp hu
      rw [hHu0, map_zero, Polynomial.coeff_zero]
      exact Finset.sum_eq_zero fun v hv ↦ ite_eq_right_iff.mpr fun heq ↦ absurd (heq ▸ hv) hu
  have hFe' : e' ∈ F.support := by
    rw [mem_support_iff, hF_coeff]
    exact taylor_coeff_rootMultiplicity_ne_zero hg_ne β
  have hF_max : ∀ u ∈ F.support, toLex u ≤ toLex e' := by
    intro u hu
    have hcoeff_ne : (Polynomial.taylor β (H.coeff u)).coeff t ≠ 0 := by
      rw [← hF_coeff]
      exact mem_support_iff.mp hu
    have hHu_ne : H.coeff u ≠ 0 := fun h0 ↦ hcoeff_ne (by simp [h0])
    have hex_k : ∃ k, (H.coeff u).coeff k ≠ 0 := by
      by_contra hno
      push Not at hno
      exact hHu_ne (by ext k; simpa using hno k)
    obtain ⟨k, hk⟩ := hex_k
    rw [optionEquivRight_rename_finSuccEquivLast_coeff_coeff] at hk
    have hle := he_max (Finsupp.snoc u k) (mem_support_iff.mpr hk)
    have he_eq : e = Finsupp.snoc e' (e (Fin.last n)) := (Finsupp.snoc_init_self e).symm
    rw [he_eq] at hle
    rcases eq_or_lt_of_le hle with heq | hlt
    · have hu_eq : u = e' := by
        have := congrArg (Finsupp.init ∘ ofLex) heq
        simpa using this
      rw [hu_eq]
    · rw [Finsupp.toLex_snoc_lt_toLex_snoc_iff] at hlt
      rcases hlt with hlt_init | ⟨rfl, _⟩
      · exact le_of_lt hlt_init
      · exact le_rfl
  refine ⟨F, hFe', hF_max, fun α hord ↦ ?_⟩
  rw [le_orderAt_iff] at hord ⊢
  intro u hu
  have hu' : u.degree < r - t := Nat.cast_lt.mp hu
  have hdeg_snoc : ((u.snoc t).degree : ℕ∞) < (r : ℕ∞) := by
    rw [degree_snoc]
    exact_mod_cast (by omega : u.degree + t < r)
  have h0 := hord (u.snoc t) hdeg_snoc
  rw [coeff_taylor_snoc] at h0
  change (Polynomial.taylor β ((taylor (Polynomial.C ∘ α) H).coeff u)).coeff t = 0 at h0
  rw [coeff_taylor_snoc_comm] at h0
  exact h0

/-- **Geil–Thomsen multiplicity footprint bound**: for `1 ≤ m`, `1 ≤ r`, a nonzero polynomial
`f : MvPolynomial (Fin m) K` with lexicographically maximal exponent `e` in `f.support`, and a
Cartesian box `S : Fin m → Finset Kˣ` of nonzero field elements satisfying the Geil–Thomsen
threshold conditions (`MvPolynomial.geilThomsenThreshold`) on the first `m - 1` coordinates and
`(e ⟨m - 1, _⟩ : ℝ) < r * (S ⟨m - 1, _⟩).card` on the last coordinate, the number of points in
`Fintype.piFinset S` at which `f` vanishes to order at least `r` is at most
`(∏ j, ((S j).card : ℝ)) - ∏ j, (((S j).card : ℝ) - (e j : ℝ) / r)`. -/
theorem ncard_roots_orderAt_box_le {K : Type*} [Field K] :
    ∀ {m : ℕ} (hm : 1 ≤ m) {f : MvPolynomial (Fin m) K} {e : Fin m →₀ ℕ},
      e ∈ f.support → (∀ u ∈ f.support, toLex u ≤ toLex e) →
      ∀ (S : Fin m → Finset Kˣ) {r : ℕ}, 1 ≤ r →
      ((e ⟨m - 1, Nat.sub_lt hm zero_lt_one⟩ : ℝ) <
        r * ((S ⟨m - 1, Nat.sub_lt hm zero_lt_one⟩).card : ℝ)) →
      (∀ j : Fin m, j.1 < m - 1 →
        (e j : ℝ) < ((S j).card : ℝ) *
          if m = 2 then geilThomsenThreshold r (m - 1)
          else min (geilThomsenThreshold r (m - 1)) (geilThomsenThreshold 2 (m - 2))) →
      (#{x ∈ Fintype.piFinset S | (r : ℕ∞) ≤ f.orderAt (fun j ↦ (x j : K))} : ℝ) ≤
        (∏ j, ((S j).card : ℝ)) - ∏ j, (((S j).card : ℝ) - (e j : ℝ) / r)
  | 0, hm, _, _, _, _, _, _, _, _, _ => by omega
  | 1, _, f, e, he_supp, he_max, S, r, hr, h_last, _ => by
    classical
    generalize hP : finSuccEquiv K 0 f = P
    let p : Polynomial K := P.map (eval Fin.elim0)
    have hf : f ≠ 0 := support_nonempty.mp ⟨e, he_supp⟩
    have hp_ne : p ≠ 0 := by
      intro hp0
      apply hf
      apply (finSuccEquiv K 0).injective
      rw [hP, map_zero]
      ext k
      have hk := congrArg (fun q : Polynomial K ↦ q.coeff k) hp0
      simp only [p, Polynomial.coeff_map, Polynomial.coeff_zero] at hk
      simp only [Polynomial.coeff_zero]
      have h0 : P.coeff k = C ((P.coeff k).coeff 0) := (P.coeff k).eq_C_of_isEmpty
      rw [h0, eval_C] at hk
      rw [h0, hk, map_zero]
    have hp_deg : p.natDegree ≤ e 0 := by
      refine (Polynomial.natDegree_map_le).trans ?_
      refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun k hk ↦ ?_
      ext u
      simp only [AddMonoidAlgebra.coeff_zero]
      rw [← hP, finSuccEquiv_coeff_coeff]
      by_contra hne
      have hle := he_max (u.cons k) (mem_support_iff.mpr hne)
      have he_eq : e = (0 : Fin 0 →₀ ℕ).cons (e 0) :=
        Finsupp.ext fun i ↦ by fin_cases i; rfl
      rw [he_eq] at hle
      rcases eq_or_lt_of_le hle with heq | hlt
      · have hk0 : k = e 0 := by
          have := congrArg (fun z : Lex (Fin 1 →₀ ℕ) ↦ (ofLex z) 0) heq
          simpa using this
        omega
      · rw [Finsupp.toLex_cons_lt_toLex_cons_iff] at hlt
        omega
    have hpt (x₀ : Kˣ) (hx₀ : (r : ℕ∞) ≤ f.orderAt (fun _ : Fin 1 ↦ (x₀ : K))) :
        r ≤ p.rootMultiplicity (x₀ : K) := by
      rw [rootMultiplicity_le_iff_taylor_coeff_zero hp_ne]
      intro k hk
      rw [le_orderAt_iff] at hx₀
      have hdeg0 : (((0 : Fin 0 →₀ ℕ).cons k).degree : ℕ∞) < (r : ℕ∞) := by
        rw [degree_cons]
        simp only [Finsupp.degree_apply, Finsupp.coe_zero, Pi.zero_apply, Finset.sum_const_zero,
          zero_add]
        exact_mod_cast hk
      have h0 := hx₀ ((0 : Fin 0 →₀ ℕ).cons k) hdeg0
      rw [coeff_taylor_cons, hP] at h0
      have hev : ((taylor (Fin.tail fun _ : Fin 1 ↦ (x₀ : K)))
          (((Polynomial.taylor (C (x₀ : K))) P).coeff k)).coeff 0 =
          (Polynomial.taylor (x₀ : K) p).coeff k := by
        have hp_map : Polynomial.taylor (x₀ : K) p =
            (Polynomial.taylor (C (x₀ : K)) P).map (eval Fin.elim0) := by
          simp [p, Polynomial.taylor_apply, Polynomial.map_comp]
        rw [hp_map, Polynomial.coeff_map]
        have htail : (Fin.tail fun _ : Fin 1 ↦ (x₀ : K)) = Fin.elim0 := Subsingleton.elim _ _
        rw [htail]
        generalize ((Polynomial.taylor (C (x₀ : K))) P).coeff k = q
        induction q using MvPolynomial.induction_on' with
        | monomial d c =>
          have hd0 : d = 0 := Subsingleton.elim _ _
          subst hd0
          simp
        | add q₁ q₂ ih₁ ih₂ => simp [ih₁, ih₂]
      rwa [hev] at h0
    let emb : Kˣ ↪ K := ⟨Units.val, Units.val_injective⟩
    let Z₀ : Finset Kˣ := {x₀ ∈ S 0 | (r : ℕ∞) ≤ f.orderAt (fun _ : Fin 1 ↦ (x₀ : K))}
    have hZ₀_nat : r * #Z₀ ≤ e 0 := by
      calc r * #Z₀ = ∑ _x₀ ∈ Z₀, r := by simp [mul_comm]
        _ ≤ ∑ x₀ ∈ Z₀, p.rootMultiplicity (x₀ : K) :=
            Finset.sum_le_sum fun x₀ hx₀ ↦ hpt x₀ (Finset.mem_filter.mp hx₀).2
        _ = ∑ a ∈ Z₀.map emb, p.rootMultiplicity a := by rw [Finset.sum_map]; rfl
        _ ≤ p.natDegree := sum_rootMultiplicity_le_natDegree (Z₀.map emb)
        _ ≤ e 0 := hp_deg
    have hcube_card :
        #{x ∈ Fintype.piFinset S | (r : ℕ∞) ≤ f.orderAt (fun j ↦ (x j : K))} = #Z₀ := by
      have hpi : Fintype.piFinset S =
          (S 0 ×ˢ Fintype.piFinset (Fin.tail S)).map
            (Fin.consEquiv (fun _ : Fin 1 ↦ Kˣ)).toEmbedding := by
        simpa using Finset.filter_piFinset_eq_map_consEquiv S (fun _ ↦ True)
      rw [hpi, Finset.filter_map, Finset.card_map]
      refine Finset.card_bij (fun p _ ↦ p.1) (fun p hp ↦ ?_) (fun _ _ _ _ h12 ↦ ?_)
        (fun x₀ hx₀ ↦ ?_)
      · rw [Finset.mem_filter, Finset.mem_product] at hp
        rw [Finset.mem_filter]
        refine ⟨hp.1.1, ?_⟩
        have harg : (fun j : Fin 1 ↦ ((Fin.consEquiv (fun _ : Fin 1 ↦ Kˣ) p j : Kˣ) : K)) =
            (fun _ : Fin 1 ↦ (p.1 : K)) := by ext i; fin_cases i; rfl
        have hp2 : (r : ℕ∞) ≤ f.orderAt
            (fun j : Fin 1 ↦ ((Fin.consEquiv (fun _ : Fin 1 ↦ Kˣ) p j : Kˣ) : K)) := hp.2
        rwa [harg] at hp2
      · exact Prod.ext h12 (Subsingleton.elim _ _)
      · rw [Finset.mem_filter] at hx₀
        let y : Fin 0 → Kˣ := fun i ↦ Fin.elim0 i
        refine ⟨(x₀, y), ?_, rfl⟩
        rw [Finset.mem_filter, Finset.mem_product]
        refine ⟨⟨hx₀.1, Fintype.mem_piFinset.mpr fun i ↦ Fin.elim0 i⟩, ?_⟩
        have harg : (fun j : Fin 1 ↦
            ((Fin.consEquiv (fun _ : Fin 1 ↦ Kˣ) (x₀, y) j : Kˣ) : K)) =
            (fun _ : Fin 1 ↦ (x₀ : K)) := by ext i; fin_cases i; rfl
        change (r : ℕ∞) ≤ f.orderAt
          (fun j : Fin 1 ↦ ((Fin.consEquiv (fun _ : Fin 1 ↦ Kˣ) (x₀, y) j : Kˣ) : K))
        rw [harg]
        exact hx₀.2
    have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr
    have hZ₀_real : (#Z₀ : ℝ) ≤ (e 0 : ℝ) / r := by
      rw [le_div_iff₀ hr_pos, mul_comm]
      exact_mod_cast hZ₀_nat
    simp only [hcube_card, Fin.prod_univ_one]
    linarith
  | (n + 1) + 1, _, f, e, he_supp, he_max, S, r, hr, h_last, h_init => by
    rcases eq_or_lt_of_le hr with rfl | hr2
    · exfalso
      have h0 := h_init ⟨0, Nat.succ_pos _⟩ (by simp)
      have hthr : (if n + 1 + 1 = 2 then geilThomsenThreshold 1 (n + 1 + 1 - 1)
          else min (geilThomsenThreshold 1 (n + 1 + 1 - 1))
            (geilThomsenThreshold 2 (n + 1 + 1 - 2))) ≤ 0 := by
        split_ifs
        · simp [geilThomsenThreshold_zero_left]
        · exact min_le_of_left_le (le_of_eq (geilThomsenThreshold_zero_left _))
      have hnonneg : (0 : ℝ) ≤ (e ⟨0, Nat.succ_pos _⟩ : ℝ) := Nat.cast_nonneg _
      have hcard_nonneg : (0 : ℝ) ≤ ((S ⟨0, Nat.succ_pos _⟩).card : ℝ) := Nat.cast_nonneg _
      nlinarith
    · have hr2' : 2 ≤ r := hr2
      have hn1 : 1 ≤ n + 1 := Nat.succ_pos n
      obtain ⟨hg_ne, hg_deg, hred⟩ := geilThomsen_fiber_reduction he_supp he_max
      let e' : Fin (n + 1) →₀ ℕ := Finsupp.init e
      let g : Polynomial K :=
        (optionEquivRight K (Fin (n + 1)) (rename finSuccEquivLast f)).coeff e'
      let S' : Fin (n + 1) → Finset Kˣ := Fin.init S
      let S_last : Finset Kˣ := S (Fin.last (n + 1))
      let M' : ℝ := ∏ j : Fin (n + 1), ((S' j).card : ℝ)
      let P₀ : ℝ := ∏ j : Fin (n + 1), (((S' j).card : ℝ) - (e' j : ℝ) / r)
      have hsnoc_val (α : Fin (n + 1) → Kˣ) (β : Kˣ) :
          (fun j : Fin (n + 2) ↦ (Fin.snoc (α := fun _ ↦ Kˣ) α β j : K)) =
            Fin.snoc (fun j ↦ (α j : K)) (β : K) :=
        funext fun i ↦ by cases i using Fin.lastCases <;> simp
      have h_init_le_T : ∀ j : Fin (n + 1),
          (e' j : ℝ) < ((S' j).card : ℝ) * geilThomsenThreshold r (n + 1) := by
        intro j
        have hj := h_init j.castSucc (by dsimp; omega)
        simp only [Nat.add_sub_cancel] at hj
        dsimp only [e', S', Fin.init]
        rw [Finsupp.init_apply]
        split_ifs at hj with hm2
        · exact hj
        · exact lt_of_lt_of_le hj
            (mul_le_mul_of_nonneg_left (min_le_left _ _) (Nat.cast_nonneg _))
      have h_init_lt_card : ∀ j : Fin (n + 1), e' j < (S' j).card := by
        intro j
        have hT := geilThomsenThreshold_pos_and_lt_one hr2' hn1
        have hj := h_init_le_T j
        have hscard : (0 : ℝ) < ((S' j).card : ℝ) := by
          by_contra hle
          push Not at hle
          have : ((S' j).card : ℝ) = 0 := le_antisymm hle (Nat.cast_nonneg _)
          rw [this, zero_mul] at hj
          linarith [show (0 : ℝ) ≤ (e' j : ℝ) from Nat.cast_nonneg _]
        have hlt_real : (e' j : ℝ) < ((S' j).card : ℝ) := by nlinarith
        exact_mod_cast hlt_real
      have hP₀_nonneg : 0 ≤ P₀ := by
        refine Finset.prod_nonneg fun j _ ↦ ?_
        have h1 : (e' j : ℝ) ≤ ((S' j).card : ℝ) := by exact_mod_cast le_of_lt (h_init_lt_card j)
        have h2 : (e' j : ℝ) / r ≤ (e' j : ℝ) :=
          div_le_self (Nat.cast_nonneg _) (by exact_mod_cast hr)
        linarith
      have hfib_bound (β : Kˣ) :
          (#{α ∈ Fintype.piFinset S' |
              (r : ℕ∞) ≤ f.orderAt (Fin.snoc (fun j ↦ (α j : K)) (β : K))} : ℝ) ≤
            (M' - P₀) + ((g.rootMultiplicity (β : K) : ℝ) / r) * P₀ := by
        let t : ℕ := g.rootMultiplicity (β : K)
        by_cases htr : t < r
        · obtain ⟨F, hFe', hF_max, hFord⟩ := hred (β : K) htr
          have hsub_card :
              #{α ∈ Fintype.piFinset S' |
                  (r : ℕ∞) ≤ f.orderAt (Fin.snoc (fun j ↦ (α j : K)) (β : K))} ≤
                #{α ∈ Fintype.piFinset S' |
                  ((r - t : ℕ) : ℕ∞) ≤ F.orderAt (fun j ↦ (α j : K))} := by
            refine Finset.card_le_card fun α hα ↦ ?_
            rw [Finset.mem_filter] at hα ⊢
            refine ⟨hα.1, ?_⟩
            have hord := hα.2
            rw [← hsnoc_val α β] at hord
            exact hFord (fun j ↦ (α j : K)) (by rwa [hsnoc_val] at hord)
          have hsub_real :
              (#{α ∈ Fintype.piFinset S' |
                  (r : ℕ∞) ≤ f.orderAt (Fin.snoc (fun j ↦ (α j : K)) (β : K))} : ℝ) ≤
                M' - ∏ j : Fin (n + 1), (((S' j).card : ℝ) - (e' j : ℝ) / ((r - t : ℕ) : ℝ)) := by
            have hle_cast :
                (#{α ∈ Fintype.piFinset S' |
                    (r : ℕ∞) ≤ f.orderAt (Fin.snoc (fun j ↦ (α j : K)) (β : K))} : ℝ) ≤
                  (#{α ∈ Fintype.piFinset S' |
                    ((r - t : ℕ) : ℕ∞) ≤ F.orderAt (fun j ↦ (α j : K))} : ℝ) := by
              exact_mod_cast hsub_card
            have hrt_pos : 1 ≤ r - t := by omega
            rcases eq_or_lt_of_le hrt_pos with hrt1 | hrt2
            · classical
              have hrt_eq1 : r - t = 1 := hrt1.symm
              have hF_zero : #{α ∈ Fintype.piFinset S' |
                  ((r - t : ℕ) : ℕ∞) ≤ F.orderAt (fun j ↦ (α j : K))} ≤
                  #{α ∈ Fintype.piFinset S' | eval (fun j ↦ (α j : K)) F = 0} := by
                refine Finset.card_le_card fun α hα ↦ ?_
                rw [Finset.mem_filter] at hα ⊢
                refine ⟨hα.1, ?_⟩
                have h1ord : (1 : ℕ∞) ≤ F.orderAt (fun j ↦ (α j : K)) := by
                  simpa [hrt_eq1] using hα.2
                rw [le_orderAt_iff] at h1ord
                have h0 := h1ord 0 (by simp)
                have hc0 : (taylor (fun j ↦ (α j : K)) F).coeff 0 = eval (fun j ↦ (α j : K)) F := by
                  change constantCoeff (taylor (fun j ↦ (α j : K)) F) = eval (fun j ↦ (α j : K)) F
                  rw [taylor_apply]
                  generalize F = F'
                  induction F' using MvPolynomial.induction_on' with
                  | monomial d c => simp [eval_monomial]
                  | add p₁ p₂ ih₁ ih₂ => simp [ih₁, ih₂]
                rwa [hc0] at h0
              have hgh : #{α ∈ Fintype.piFinset S' | eval (fun j ↦ (α j : K)) F = 0} ≤
                  (∏ j, (S' j).card) - ∏ j, ((S' j).card - e' j) := by
                let emb' : Kˣ ↪ K := ⟨Units.val, Units.val_injective⟩
                let S'' : Fin (n + 1) → Finset K := fun j ↦ (S' j).map emb'
                have hcard_eq : ∀ j, (S'' j).card = (S' j).card := fun j ↦ Finset.card_map emb'
                have hinj : Function.Injective
                    (fun (α : Fin (n + 1) → Kˣ) (j : Fin (n + 1)) ↦ (α j : K)) :=
                  fun _ _ h ↦ funext fun j ↦ Units.ext (congrFun h j)
                have hsub'' : #{α ∈ Fintype.piFinset S' | eval (fun j ↦ (α j : K)) F = 0} ≤
                    #{y ∈ Fintype.piFinset S'' | eval y F = 0} := by
                  rw [← Finset.card_image_of_injective _ hinj]
                  refine Finset.card_le_card fun y hy ↦ ?_
                  rcases Finset.mem_image.mp hy with ⟨α, hα, rfl⟩
                  rw [Finset.mem_filter, Fintype.mem_piFinset] at hα ⊢
                  exact ⟨fun j ↦ Finset.mem_map_of_mem emb' (hα.1 j), hα.2⟩
                have hgh' := ncard_roots_box_le_footprint hFe' hF_max S''
                  (fun j ↦ by rw [hcard_eq]; exact h_init_lt_card j)
                have hgh'' := hsub''.trans hgh'
                simp only [hcard_eq] at hgh''
                exact hgh''
              have hle_nat := hsub_card.trans (hF_zero.trans hgh)
              have hprod_le : ∏ j, ((S' j).card - e' j) ≤ ∏ j, (S' j).card :=
                Finset.prod_le_prod fun j _ ↦ Nat.sub_le _ _
              have hcast : (#{α ∈ Fintype.piFinset S' |
                  (r : ℕ∞) ≤ f.orderAt (Fin.snoc (fun j ↦ (α j : K)) (β : K))} : ℝ) ≤
                  ((∏ j, (S' j).card : ℕ) : ℝ) - ((∏ j, ((S' j).card - e' j) : ℕ) : ℝ) := by
                have h1 := (Nat.cast_le (α := ℝ)).mpr hle_nat
                rwa [Nat.cast_sub hprod_le] at h1
              convert hcast using 2
              · simp [M', Nat.cast_prod]
              · simp only [hrt_eq1, Nat.cast_one, div_one, Nat.cast_prod]
                exact Finset.prod_congr rfl fun j _ ↦
                  (Nat.cast_sub (le_of_lt (h_init_lt_card j))).symm
            · have hrt2' : 2 ≤ r - t := hrt2
              refine hle_cast.trans ?_
              have hlast' : (e' ⟨n + 1 - 1, Nat.sub_lt hn1 zero_lt_one⟩ : ℝ) <
                  ((r - t : ℕ) : ℝ) * ((S' ⟨n + 1 - 1, Nat.sub_lt hn1 zero_lt_one⟩).card : ℝ) := by
                have h1 : (e' ⟨n + 1 - 1, Nat.sub_lt hn1 zero_lt_one⟩ : ℝ) <
                    ((S' ⟨n + 1 - 1, Nat.sub_lt hn1 zero_lt_one⟩).card : ℝ) := by
                  exact_mod_cast h_init_lt_card ⟨n + 1 - 1, Nat.sub_lt hn1 zero_lt_one⟩
                have hrt1 : (1 : ℝ) ≤ ((r - t : ℕ) : ℝ) := by exact_mod_cast hrt_pos
                nlinarith
              refine ncard_roots_orderAt_box_le hn1 hFe' hF_max S' hrt_pos hlast' ?_
              intro j hj
              simp only [Nat.add_sub_cancel] at hj
              have h2init : (e' j : ℝ) < ((S' j).card : ℝ) * geilThomsenThreshold 2 n := by
                have hj_orig := h_init j.castSucc (by dsimp; omega)
                have hm_ne2 : n + 1 + 1 ≠ 2 := by omega
                have hsub2 : n + 1 + 1 - 2 = n := by omega
                simp only [hm_ne2, ↓reduceIte, hsub2] at hj_orig
                dsimp only [e', S', Fin.init]; rw [Finsupp.init_apply]
                exact lt_of_lt_of_le hj_orig
                  (mul_le_mul_of_nonneg_left (min_le_right _ _) (Nat.cast_nonneg _))
              have hn_pos : 1 ≤ n :=
                Nat.pos_of_ne_zero fun hn0 ↦ Nat.not_lt_zero j.1 (hn0 ▸ hj)
              have h2le := geilThomsenThreshold_two_le hrt2' hn_pos
              split_ifs with hn2
              · exact lt_of_lt_of_le h2init (mul_le_mul_of_nonneg_left h2le (Nat.cast_nonneg _))
              · have hn2_ge : 2 ≤ n :=
                  Nat.lt_of_le_of_ne hn_pos fun h1 ↦ hn2 (by subst h1; rfl)
                have hant : geilThomsenThreshold 2 n ≤ geilThomsenThreshold 2 (n - 1) := by
                  conv_lhs => rw [Nat.eq_add_of_sub_eq hn_pos rfl]
                  exact geilThomsenThreshold_two_antitone (Nat.le_sub_one_of_lt hn2_ge)
                exact lt_of_lt_of_le h2init
                  (mul_le_mul_of_nonneg_left (le_min h2le hant) (Nat.cast_nonneg _))
          have hchord := geilThomsen_chord_ineq hn1 hr2' (by omega : t ≤ r - 1)
            (fun j ↦ ((S' j).card : ℝ)) (fun j ↦ (e' j : ℝ))
            (fun j ↦ Nat.cast_nonneg _) (fun j ↦ le_of_lt (h_init_le_T j))
          have hcast_sub : ∀ j, (((S' j).card : ℝ) - (e' j : ℝ) / ((r - t : ℕ) : ℝ)) =
              (((S' j).card : ℝ) - (e' j : ℝ) / ((r : ℝ) - (t : ℝ))) := fun j ↦ by
            rw [Nat.cast_sub (by omega : t ≤ r)]
          simp only [hcast_sub] at hsub_real
          change _ ≤ M' - ∏ j, (((S' j).card : ℝ) - (e' j : ℝ) / ((r : ℝ) - (t : ℝ))) at hsub_real
          have hlin : M' - (1 - (t : ℝ) / r) * P₀ = (M' - P₀) + ((t : ℝ) / r) * P₀ := by ring
          linarith
        · push Not at htr
          have htr_real : (1 : ℝ) ≤ (t : ℝ) / r :=
            (one_le_div (by exact_mod_cast hr)).mpr (by exact_mod_cast htr)
          have htriv :
              (#{α ∈ Fintype.piFinset S' |
                  (r : ℕ∞) ≤ f.orderAt (Fin.snoc (fun j ↦ (α j : K)) (β : K))} : ℝ) ≤ M' := by
            have hle : #{α ∈ Fintype.piFinset S' |
                (r : ℕ∞) ≤ f.orderAt (Fin.snoc (fun j ↦ (α j : K)) (β : K))} ≤
              #(Fintype.piFinset S') := Finset.card_filter_le _ _
            have hle_real : (#{α ∈ Fintype.piFinset S' |
                (r : ℕ∞) ≤ f.orderAt (Fin.snoc (fun j ↦ (α j : K)) (β : K))} : ℝ) ≤
              (#(Fintype.piFinset S') : ℝ) := by exact_mod_cast hle
            simpa [M', card_piFinset] using hle_real
          nlinarith
      let emb : Kˣ ↪ K := ⟨Units.val, Units.val_injective⟩
      have hmult_sum : ∑ β ∈ S_last, (g.rootMultiplicity (β : K) : ℝ) ≤
          (e (Fin.last (n + 1)) : ℝ) := by
        have hnat : ∑ β ∈ S_last, g.rootMultiplicity (β : K) ≤ e (Fin.last (n + 1)) := by
          calc ∑ β ∈ S_last, g.rootMultiplicity (β : K)
              = ∑ a ∈ S_last.map emb, g.rootMultiplicity a := by rw [Finset.sum_map]; rfl
            _ ≤ g.natDegree := sum_rootMultiplicity_le_natDegree (S_last.map emb)
            _ ≤ e (Fin.last (n + 1)) := hg_deg
        exact_mod_cast hnat
      have hsplit_snoc :
          (#{x ∈ Fintype.piFinset S | (r : ℕ∞) ≤ f.orderAt (fun j ↦ (x j : K))} : ℝ) =
            ∑ β ∈ S_last,
              (#{α ∈ Fintype.piFinset S' |
                (r : ℕ∞) ≤ f.orderAt (Fin.snoc (fun j ↦ (α j : K)) (β : K))} : ℝ) := by
        have hnat := card_filter_piFinset_snoc S
          (fun x ↦ (r : ℕ∞) ≤ f.orderAt (fun j ↦ (x j : K)))
        have hnat' :
            #{x ∈ Fintype.piFinset S | (r : ℕ∞) ≤ f.orderAt (fun j ↦ (x j : K))} =
              ∑ β ∈ S_last, #{α ∈ Fintype.piFinset S' |
                (r : ℕ∞) ≤ f.orderAt (Fin.snoc (fun j ↦ (α j : K)) (β : K))} := by
          rw [hnat]
          refine Finset.sum_congr rfl fun β _ ↦ ?_
          congr 1; ext α; simp only [Finset.mem_filter, S', hsnoc_val]
        exact_mod_cast hnat'
      calc (#{x ∈ Fintype.piFinset S | (r : ℕ∞) ≤ f.orderAt (fun j ↦ (x j : K))} : ℝ)
          = ∑ β ∈ S_last,
              (#{α ∈ Fintype.piFinset S' |
                (r : ℕ∞) ≤ f.orderAt (Fin.snoc (fun j ↦ (α j : K)) (β : K))} : ℝ) := hsplit_snoc
        _ ≤ ∑ β ∈ S_last, ((M' - P₀) + ((g.rootMultiplicity (β : K) : ℝ) / r) * P₀) :=
            Finset.sum_le_sum fun β _ ↦ hfib_bound β
        _ = (S_last.card : ℝ) * (M' - P₀) +
              ((∑ β ∈ S_last, (g.rootMultiplicity (β : K) : ℝ)) / r) * P₀ := by
            simp only [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, Finset.sum_div,
              Finset.sum_mul]
        _ ≤ (S_last.card : ℝ) * (M' - P₀) +
              ((e (Fin.last (n + 1)) : ℝ) / r) * P₀ := by
            gcongr
        _ = (∏ j : Fin (n + 2), ((S j).card : ℝ)) -
              ∏ j : Fin (n + 2), (((S j).card : ℝ) - (e j : ℝ) / r) := by
            simp only [M', P₀, S', S_last, e', Fin.prod_univ_castSucc, Fin.init,
              Finsupp.init_apply]
            ring

/-! ### Section 4: Sharpness and Base-Case Witnesses -/

/-- **Sharpness witness for Geil–Høholdt**: over `ℚ`, the polynomial `(X 0 - 1) * (X 1 - 1)`
with lex-maximal exponent `(1, 1)` attains equality `(3 * 2) - (3 - 1) * (2 - 1) = 4` in
`MvPolynomial.ncard_roots_box_le_footprint` on `{1, 2, 3} × {1, 2}`. -/
theorem ncard_roots_box_le_footprint_sharpness :
    let f : MvPolynomial (Fin 2) ℚ := (X 0 - C 1) * (X 1 - C 1)
    let e : Fin 2 →₀ ℕ := Finsupp.single 0 1 + Finsupp.single 1 1
    let S : Fin 2 → Finset ℚ := fun j ↦ if j = 0 then {1, 2, 3} else {1, 2}
    #{x ∈ Fintype.piFinset S | eval x f = 0} =
      (∏ j, (S j).card) - ∏ j, ((S j).card - e j) := by
  dsimp only
  set f : MvPolynomial (Fin 2) ℚ := (X 0 - C 1) * (X 1 - C 1)
  set e : Fin 2 →₀ ℕ := Finsupp.single 0 1 + Finsupp.single 1 1
  set S : Fin 2 → Finset ℚ := fun j ↦ if j = 0 then {1, 2, 3} else {1, 2}
  change #{x ∈ Fintype.piFinset S | eval x f = 0} = (∏ j, (S j).card) - ∏ j, ((S j).card - e j)
  have heval (x : Fin 2 → ℚ) : eval x f = 0 ↔ x 0 = 1 ∨ x 1 = 1 := by simp [f, sub_eq_zero]
  have hcard_lhs : #{x ∈ Fintype.piFinset S | eval x f = 0} = 4 := by
    rw [card_filter_piFinset_cons]
    have htail : Fintype.piFinset (Fin.tail S) =
        ((Fin.tail S 0) ×ˢ Fintype.piFinset (Fin.tail (Fin.tail S))).map
          (Fin.consEquiv (fun _ : Fin 1 ↦ ℚ)).toEmbedding := by
      simpa using Finset.filter_piFinset_eq_map_consEquiv (Fin.tail S) (fun _ ↦ True)
    have huniv0 : Fintype.piFinset (Fin.tail (Fin.tail S)) = {Fin.elim0} := by
      ext x; simp only [Fintype.mem_piFinset, Finset.mem_singleton]
      exact ⟨fun _ ↦ Subsingleton.elim _ _, fun h i ↦ Fin.elim0 i⟩
    have hS0 : S 0 = {1, 2, 3} := by simp [S]
    have hS1 : Fin.tail S 0 = {1, 2} := by simp [S, Fin.tail]
    rw [htail, huniv0, Finset.sum_map, Finset.sum_product, hS1, hS0]
    simp only [Finset.sum_singleton]
    rw [Finset.sum_insert (by simp), Finset.sum_singleton]
    have h1 : #{x₀ ∈ ({1, 2, 3} : Finset ℚ) |
        eval (Fin.cons x₀ ((Fin.consEquiv (fun _ : Fin 1 ↦ ℚ)).toEmbedding
          (1, Fin.elim0))) f = 0} = 3 := by
      have hset : {x₀ ∈ ({1, 2, 3} : Finset ℚ) |
          eval (Fin.cons x₀ ((Fin.consEquiv (fun _ : Fin 1 ↦ ℚ)).toEmbedding
            (1, Fin.elim0))) f = 0} = {1, 2, 3} := by ext x₀; simp [heval]
      rw [hset]; decide
    have h2 : #{x₀ ∈ ({1, 2, 3} : Finset ℚ) |
        eval (Fin.cons x₀ ((Fin.consEquiv (fun _ : Fin 1 ↦ ℚ)).toEmbedding
          (2, Fin.elim0))) f = 0} = 1 := by
      have hset : {x₀ ∈ ({1, 2, 3} : Finset ℚ) |
          eval (Fin.cons x₀ ((Fin.consEquiv (fun _ : Fin 1 ↦ ℚ)).toEmbedding
            (2, Fin.elim0))) f = 0} = {1} := by
        ext x₀; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton, heval,
          Fin.cons_zero]
        refine ⟨?_, fun h ↦ h ▸ ⟨.inl rfl, .inl rfl⟩⟩
        rintro ⟨_, h | h⟩
        · exact h
        · norm_num at h
      rw [hset, Finset.card_singleton]
    rw [h1, h2]
  have hcard_rhs : (∏ j, (S j).card) - ∏ j, ((S j).card - e j) = 4 := by
    simp [Fin.prod_univ_two, S, e]
  exact hcard_lhs.trans hcard_rhs.symm

/-- **Base-case witness for Geil–Thomsen**: over `ℚ` in one variable (`m = 1`) at multiplicity
`r = 2`, the polynomial `(X 0 - 1) ^ 2` with exponent `2` attains equality `1 = 2 - (2 - 2 / 2)`
in `MvPolynomial.ncard_roots_orderAt_box_le` on `{1, 2} ⊆ ℚˣ`. -/
theorem ncard_roots_orderAt_box_le_base :
    let u₁ : ℚˣ := 1
    let u₂ : ℚˣ := Units.mk0 2 (by norm_num)
    let f : MvPolynomial (Fin 1) ℚ := (X 0 - C 1) ^ 2
    let e : Fin 1 →₀ ℕ := Finsupp.single 0 2
    let S : Fin 1 → Finset ℚˣ := fun _ ↦ {u₁, u₂}
    (#{x ∈ Fintype.piFinset S | (2 : ℕ∞) ≤ f.orderAt (fun j ↦ (x j : ℚ))} : ℝ) =
      (∏ j, ((S j).card : ℝ)) - ∏ j, (((S j).card : ℝ) - (e j : ℝ) / 2) := by
  dsimp only
  set u₁ : ℚˣ := 1; set u₂ : ℚˣ := Units.mk0 2 (by norm_num)
  set f : MvPolynomial (Fin 1) ℚ := (X 0 - C 1) ^ 2; set e : Fin 1 →₀ ℕ := Finsupp.single 0 2
  set S : Fin 1 → Finset ℚˣ := fun _ ↦ {u₁, u₂}
  have h1 : (2 : ℕ∞) ≤ f.orderAt (fun _ : Fin 1 ↦ (u₁ : ℚ)) := by
    rw [le_orderAt_iff]; intro m hm
    have ht : taylor (fun _ : Fin 1 ↦ (u₁ : ℚ)) f = X (0 : Fin 1) ^ 2 := by
      simp [f, u₁, map_pow, map_sub, taylor_X]
    rw [ht, X_pow_eq_monomial, coeff_monomial, ite_eq_right]
    intro heq; subst heq; simp [Finsupp.degree_apply] at hm
  have h2 : ¬ ((2 : ℕ∞) ≤ f.orderAt (fun _ : Fin 1 ↦ (u₂ : ℚ))) := by
    have hord : f.orderAt (fun _ : Fin 1 ↦ (u₂ : ℚ)) = 0 := by
      rw [orderAt_eq_zero_iff]; simp [f, u₂]; norm_num
    rw [hord]; decide
  have hcard : #{x ∈ Fintype.piFinset S | (2 : ℕ∞) ≤ f.orderAt (fun j ↦ (x j : ℚ))} = 1 := by
    have hset : {x ∈ Fintype.piFinset S | (2 : ℕ∞) ≤ f.orderAt (fun j ↦ (x j : ℚ))} =
        {fun _ : Fin 1 ↦ u₁} := by
      ext x; simp only [Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_singleton, S]
      refine ⟨fun ⟨hx, hord⟩ ↦ ?_, fun hx ↦ hx ▸ ⟨fun _ ↦ by simp, h1⟩⟩
      ext i; fin_cases i
      have hx0 : x 0 ∈ ({u₁, u₂} : Finset ℚˣ) := hx 0
      rcases Finset.mem_insert.mp hx0 with h | h
      · exact congrArg Units.val h
      · rw [Finset.mem_singleton] at h; exfalso; apply h2
        have hx0' : x = fun _ : Fin 1 ↦ u₂ := funext fun j ↦ by fin_cases j; exact h
        rwa [hx0'] at hord
    rw [hset, Finset.card_singleton]
  simp only [hcard, Fin.prod_univ_one, Nat.cast_one, Nat.cast_ofNat, e, Finsupp.single_eq_same]
  norm_num

end MvPolynomial
