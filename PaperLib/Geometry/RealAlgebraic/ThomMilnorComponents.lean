/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Data.Set.Card
public import TauCeti.Topology.Algebra.MvPolynomial.ZeroLocus

import PaperLib.Geometry.RealAlgebraic.HypersurfaceComponents
import Mathlib.Topology.Connected.LocallyConnected
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.Analysis.Calculus.Sard.OutermostStratum
import TauCeti.Analysis.MvPolynomial.Jacobian
import TauCeti.Geometry.Manifold.RegularValue.Polynomial
import TauCeti.Geometry.RealAlgebraic.Semialgebraic.Basic
import TauCeti.Geometry.RealAlgebraic.Semialgebraic.Components
import TauCeti.Topology.ConnectedComponents

/-!
# Thom-Milnor Connected-Component Bound for Real Algebraic Sets

This module proves the Thom-Milnor connected-component upper bound for arbitrary real affine
algebraic sets under standard Lean axioms: for any `p` polynomials
`f : Fin p → MvPolynomial (Fin m) ℝ` of total degree at most `k ≥ 1` in `m ≥ 1` real variables,

`Nat.card (ConnectedComponents (TauCeti.affineZeroLocus f)) ≤ k * (2 * k - 1) ^ (m - 1)`.

As a direct topological corollary, the set of isolated zeros of `TauCeti.affineZeroLocus f` is
finite of cardinality at most `k * (2 * k - 1) ^ (m - 1)`.

## Main declarations

- `MvPolynomial.finite_connectedComponents_affineZeroLocus`: every real affine zero locus
  `TauCeti.affineZeroLocus f` has finitely many connected components.
- `MvPolynomial.card_connectedComponents_affineZeroLocus_thomMilnor_le`: the Thom-Milnor bound
  `Nat.card (ConnectedComponents (TauCeti.affineZeroLocus f)) ≤ k * (2 * k - 1) ^ (m - 1)` for
  `1 ≤ m`, `1 ≤ k`, and `∀ i, (f i).totalDegree ≤ k`.
- `MvPolynomial.finite_isolatedZeros_affineZeroLocus`,
  `MvPolynomial.ncard_isolatedZeros_affineZeroLocus_thomMilnor_le`, and
  `MvPolynomial.natCard_isolatedZeros_affineZeroLocus_thomMilnor_le`: finiteness and the
  `k * (2 * k - 1) ^ (m - 1)` cardinality bound for isolated zeros of `TauCeti.affineZeroLocus f`.
- `MvPolynomial.card_connectedComponents_affineZeroLocus_le_one_of_totalDegree_le_one` and
  `MvPolynomial.card_connectedComponents_affineZeroLocus_prod_X_sub_nat_eq`: base-case and
  sharpness results for affine systems (`k = 1`) and univariate polynomials (`m = 1`).
-/

@[expose] public section

open Set Filter Topology MeasureTheory MvPolynomial
open scoped ContDiff Manifold InnerProductSpace

namespace MvPolynomial

/-! ### 1. Finiteness of Connected Components and Affine Case (`k = 1`) -/

section FinitenessAndAffine

/-- Every real affine algebraic set `TauCeti.affineZeroLocus f` has finitely many connected
components. -/
theorem finite_connectedComponents_affineZeroLocus {m p : ℕ}
    (f : Fin p → MvPolynomial (Fin m) ℝ) :
    Finite (ConnectedComponents (TauCeti.affineZeroLocus f)) := by
  classical
  have hEq : TauCeti.affineZeroLocus f =
      ⋂ i : Fin p, {x : Fin m → ℝ | eval x (f i) = 0} := by
    ext x
    simp [TauCeti.mem_affineZeroLocus]
  have hsa : TauCeti.IsSemialgebraic (TauCeti.affineZeroLocus f) := by
    rw [hEq]
    exact TauCeti.IsSemialgebraic.iInter fun i ↦ TauCeti.isSemialgebraic_eval_eq_zero (f i)
  let j : ConnectedComponents (TauCeti.affineZeroLocus f) → Set (Fin m → ℝ) :=
    fun C ↦ connectedComponentIn (TauCeti.affineZeroLocus f) (Quotient.out C).val
  have hj : Function.Injective j := by
    intro C D hCD
    have h := (ConnectedComponents.coe_eq_coe_iff_connectedComponentIn_eq
      (Quotient.out C).property (Quotient.out D).property).2 hCD
    exact (Quotient.out_eq' C).symm.trans (h.trans (Quotient.out_eq' D))
  exact (Set.finite_range_iff hj).mp <| hsa.finite_image_connectedComponentIn.subset <| by
    rintro _ ⟨C, rfl⟩
    exact ⟨(Quotient.out C).val, (Quotient.out C).property, rfl⟩

/-- Any polynomial of total degree at most `1` is affine-linear on `Fin m → ℝ`. -/
private lemma eval_affine_combination_of_totalDegree_le_one {m : ℕ}
    (g : MvPolynomial (Fin m) ℝ) (hg : g.totalDegree ≤ 1)
    (x y : Fin m → ℝ) (a b : ℝ) (hab : a + b = 1) :
    eval (a • x + b • y) g = a * eval x g + b * eval y g := by
  rw [g.as_sum, map_sum, map_sum, map_sum, Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun s hs ↦ ?_
  have hs_deg : s.sum (fun _ e ↦ e) ≤ 1 := by
    have hle : s.sum (fun _ e ↦ e) ≤ g.totalDegree := by
      rw [totalDegree]
      exact Finset.le_sup (f := fun t : Fin m →₀ ℕ ↦ t.sum fun _ e ↦ e) hs
    exact hle.trans hg
  rcases eq_or_ne s 0 with rfl | hs0
  · simp only [monomial_zero', eval_C]
    calc g.coeff 0 = (a + b) * g.coeff 0 := by rw [hab, one_mul]
      _ = a * g.coeff 0 + b * g.coeff 0 := by ring
  · have hsupp_ne : s.support.Nonempty := Finsupp.support_nonempty_iff.mpr hs0
    obtain ⟨j, hj⟩ := hsupp_ne
    have hsj_pos : 1 ≤ s j := Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hj)
    have hsj_le : s j ≤ 1 := by
      have hle : s j ≤ ∑ l ∈ s.support, s l :=
        Finset.single_le_sum (f := fun l ↦ s l) (fun _ _ ↦ Nat.zero_le _) hj
      exact hle.trans hs_deg
    have hsj_eq : s j = 1 := le_antisymm hsj_le hsj_pos
    have hs_single : s = Finsupp.single j 1 := by
      ext l
      by_cases hlj : l = j
      · subst hlj; simp [hsj_eq]
      · rw [Finsupp.single_apply, ite_eq_right_iff.mpr (fun h ↦ absurd h.symm hlj)]
        by_contra hsl
        have hl_mem : l ∈ s.support := Finsupp.mem_support_iff.mpr hsl
        have hpair : ({j, l} : Finset (Fin m)) ⊆ s.support := by
          intro u hu
          simp only [Finset.mem_insert, Finset.mem_singleton] at hu
          rcases hu with rfl | rfl <;> assumption
        have hsum_pair : s j + s l ≤ ∑ u ∈ s.support, s u := by
          have h := Finset.sum_le_sum_of_subset_of_nonneg (f := fun u ↦ s u) hpair
            (fun _ _ _ ↦ Nat.zero_le _)
          rw [Finset.sum_pair (Ne.symm hlj)] at h
          exact h
        have hsl_pos : 1 ≤ s l := Nat.one_le_iff_ne_zero.mpr hsl
        have hsum_eq : ∑ u ∈ s.support, s u = s.sum (fun _ e ↦ e) := rfl
        omega
    subst hs_single
    rw [monomial_eq, Finsupp.prod_single_index (by simp)]
    simp only [map_mul, eval_C, pow_one, eval_X, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring

/-- **Linear / affine base case (`k = 1`)**: the common zero locus of any finite family of
polynomials of total degree at most `1` is convex and hence has at most one connected component. -/
theorem card_connectedComponents_affineZeroLocus_le_one_of_totalDegree_le_one {m p : ℕ}
    (f : Fin p → MvPolynomial (Fin m) ℝ) (hdeg : ∀ i, (f i).totalDegree ≤ 1) :
    Nat.card (ConnectedComponents (TauCeti.affineZeroLocus f)) ≤ 1 := by
  have hconv : Convex ℝ (TauCeti.affineZeroLocus f) := by
    intro x hx y hy a b ha hb hab
    rw [TauCeti.mem_affineZeroLocus] at hx hy ⊢
    intro i
    rw [eval_affine_combination_of_totalDegree_le_one (f i) (hdeg i) x y a b hab, hx i, hy i]
    ring
  have hpre : PreconnectedSpace (TauCeti.affineZeroLocus f) :=
    isPreconnected_iff_preconnectedSpace.mp hconv.isPreconnected
  have _ : Finite (ConnectedComponents (TauCeti.affineZeroLocus f)) :=
    finite_connectedComponents_affineZeroLocus f
  have _ : Fintype (ConnectedComponents (TauCeti.affineZeroLocus f)) := Fintype.ofFinite _
  rw [Nat.card_eq_fintype_card]
  exact Fintype.card_le_one_iff_subsingleton.mpr ConnectedComponents.subsingleton

end FinitenessAndAffine

/-! ### 2. Univariate Case (`m = 1`, `k ≥ 2`) and Sharpness Example -/

section UnivariateCase

private lemma totalDegree_finset_prod_le {σ ι : Type*} (s : Finset ι)
    (g : ι → MvPolynomial σ ℝ) :
    (∏ j ∈ s, g j).totalDegree ≤ ∑ j ∈ s, (g j).totalDegree := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    exact (totalDegree_mul _ _).trans (Nat.add_le_add_left ih _)

/-- Convert a one-variable multivariate polynomial `MvPolynomial (Fin 1) ℝ` to `Polynomial ℝ`. -/
private noncomputable def toPoly : MvPolynomial (Fin 1) ℝ →ₐ[ℝ] Polynomial ℝ :=
  aeval (fun _ : Fin 1 ↦ Polynomial.X)

private lemma eval_toPoly (p : MvPolynomial (Fin 1) ℝ) (t : ℝ) :
    Polynomial.eval t (toPoly p) = eval (fun _ : Fin 1 ↦ t) p := by
  induction p using MvPolynomial.induction_on with
  | C c =>
    dsimp only [toPoly]
    simp
  | add a b ha hb =>
    rw [map_add, Polynomial.eval_add, map_add, ha, hb]
  | mul_X a j ha =>
    dsimp only [toPoly] at ha ⊢
    rw [map_mul, Polynomial.eval_mul, aeval_X, Polynomial.eval_X, map_mul, eval_X, ha]

private lemma toPoly_monomial_fin_one (s : Fin 1 →₀ ℕ) (c : ℝ) :
    toPoly (monomial s c) = Polynomial.C c * Polynomial.X ^ (s 0) := by
  dsimp only [toPoly]
  rw [monomial_eq, map_mul, algHom_C, Polynomial.algebraMap_eq,
    Finsupp.prod_fintype _ _ (by simp), Fin.prod_univ_one, map_pow, aeval_X]

private lemma toPoly_as_sum (p : MvPolynomial (Fin 1) ℝ) :
    toPoly p = ∑ s ∈ p.support, toPoly (monomial s (p.coeff s)) := by
  nth_rw 1 [p.as_sum]
  exact map_sum toPoly _ _

private lemma natDegree_toPoly_le (p : MvPolynomial (Fin 1) ℝ) :
    (toPoly p).natDegree ≤ p.totalDegree := by
  rw [toPoly_as_sum]
  refine (Polynomial.natDegree_sum_le _ _).trans (Finset.sup_le fun s hs ↦ ?_)
  dsimp only [Function.comp_apply]
  rw [toPoly_monomial_fin_one]
  have h1 : (Polynomial.C (p.coeff s) * Polynomial.X ^ (s 0)).natDegree ≤
      (Polynomial.C (p.coeff s)).natDegree + (Polynomial.X ^ (s 0)).natDegree :=
    Polynomial.natDegree_mul_le
  have h2 : (Polynomial.C (p.coeff s)).natDegree = 0 := Polynomial.natDegree_C _
  have h3 : (Polynomial.X ^ (s 0) : Polynomial ℝ).natDegree ≤ s 0 :=
    Polynomial.natDegree_X_pow_le (s 0)
  have h4 : s 0 ≤ p.totalDegree := by
    rw [totalDegree]
    have hs_eq : s.sum (fun _ e ↦ e) = s 0 := by
      rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Fin.sum_univ_one]
    rw [← hs_eq]
    exact Finset.le_sup (f := fun t : Fin 1 →₀ ℕ ↦ t.sum fun _ e ↦ e) hs
  omega

private lemma toPoly_ne_zero {p : MvPolynomial (Fin 1) ℝ} (hp : p ≠ 0) : toPoly p ≠ 0 := by
  intro h0
  apply hp
  ext s
  have hcoeff : (toPoly p).coeff (s 0) = 0 := by simp [h0]
  have hsum_coeff : ∀ S : Finset (Fin 1 →₀ ℕ),
      (∑ t ∈ S, toPoly (monomial t (p.coeff t))).coeff (s 0) =
        ∑ t ∈ S, (toPoly (monomial t (p.coeff t))).coeff (s 0) := by
    intro S
    induction S using Finset.induction_on with
    | empty => simp
    | insert a S ha _ => simp [ha]
  rw [toPoly_as_sum, hsum_coeff] at hcoeff
  have hsingle : ∀ t ∈ p.support,
      (toPoly (monomial t (p.coeff t))).coeff (s 0) = if t = s then p.coeff s else 0 := by
    intro t _
    rw [toPoly_monomial_fin_one, Polynomial.coeff_C_mul_X_pow]
    by_cases hts : t = s
    · subst hts; simp
    · have hne : t 0 ≠ s 0 := fun hEq ↦ hts (Finsupp.ext fun j ↦ by
        have hj : j = 0 := Fin.eq_zero j; subst hj; exact hEq)
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h.symm hne),
        ite_eq_right_iff.mpr (fun h ↦ absurd h hts)]
  rw [Finset.sum_congr rfl hsingle, Finset.sum_ite_eq'] at hcoeff
  have hzero : (0 : MvPolynomial (Fin 1) ℝ).coeff s = 0 := by simp
  rw [hzero]
  by_cases hs : s ∈ p.support
  · simpa [hs] using hcoeff
  · exact Finsupp.notMem_support_iff.mp hs

/-- Univariate (`m = 1`) case of the Thom-Milnor bound for `k ≥ 2`. -/
private lemma card_connectedComponents_affineZeroLocus_fin_one {p k : ℕ} (hk : 2 ≤ k)
    (f : Fin p → MvPolynomial (Fin 1) ℝ) (hdeg : ∀ i, (f i).totalDegree ≤ k) :
    Nat.card (ConnectedComponents (TauCeti.affineZeroLocus f)) ≤ k := by
  classical
  let F : MvPolynomial (Fin 1) ℝ := ∑ i : Fin p, f i ^ 2
  have hF_deg : F.totalDegree ≤ 2 * k := by
    refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun i _ ↦ ?_)
    have hpow : (f i ^ 2).totalDegree ≤ 2 * (f i).totalDegree := by
      simpa [sq, two_mul] using totalDegree_mul (f i) (f i)
    have hi := hdeg i
    omega
  have hV_eq : TauCeti.affineZeroLocus f = {x : Fin 1 → ℝ | eval x F = 0} := by
    ext x
    rw [TauCeti.mem_affineZeroLocus]
    simp only [F, map_sum, map_pow, Set.mem_ofPred_eq]
    rw [Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ sq_nonneg _]
    simp
  have hF_nonneg : ∀ t : ℝ, 0 ≤ eval (fun _ : Fin 1 ↦ t) F := fun t ↦ by
    simp only [F, map_sum, map_pow]
    exact Finset.sum_nonneg fun i _ ↦ sq_nonneg _
  rcases eq_or_ne F 0 with hF0 | hF_ne
  · have hconv : Convex ℝ (TauCeti.affineZeroLocus f) := by
      rw [hV_eq, hF0]
      simp [convex_univ]
    have hpre : PreconnectedSpace (TauCeti.affineZeroLocus f) :=
      isPreconnected_iff_preconnectedSpace.mp hconv.isPreconnected
    have _ : Finite (ConnectedComponents (TauCeti.affineZeroLocus f)) :=
      finite_connectedComponents_affineZeroLocus f
    have _ : Fintype (ConnectedComponents (TauCeti.affineZeroLocus f)) := Fintype.ofFinite _
    have hle1 : Nat.card (ConnectedComponents (TauCeti.affineZeroLocus f)) ≤ 1 := by
      rw [Nat.card_eq_fintype_card]
      exact Fintype.card_le_one_iff_subsingleton.mpr ConnectedComponents.subsingleton
    omega
  let q : Polynomial ℝ := toPoly F
  have hq_ne : q ≠ 0 := toPoly_ne_zero hF_ne
  have hq_deg : q.natDegree ≤ 2 * k := (natDegree_toPoly_le F).trans hF_deg
  let S : Set ℝ := {t : ℝ | Polynomial.eval t q = 0}
  have hS_eq : S = (q.roots.toFinset : Set ℝ) := by
    ext t
    simp [S, Polynomial.mem_roots hq_ne]
  have hS_fin : S.Finite := by
    rw [hS_eq]
    exact q.roots.toFinset.finite_toSet
  let eVS : TauCeti.affineZeroLocus f ≃ S :=
    { toFun := fun x ↦ ⟨x.1 0, by
        have hx : eval x.1 F = 0 := by
          have hx' : x.1 ∈ {y | eval y F = 0} := hV_eq ▸ x.2
          exact hx'
        have hx_fun : (fun _ : Fin 1 ↦ x.1 0) = x.1 := funext fun j ↦ by
          have hj : j = 0 := Fin.eq_zero j; subst hj; rfl
        change Polynomial.eval (x.1 0) q = 0
        rw [eval_toPoly, hx_fun, hx]⟩
      invFun := fun t ↦ ⟨fun _ : Fin 1 ↦ t.1, by
        rw [hV_eq]
        change eval (fun _ : Fin 1 ↦ t.1) F = 0
        rw [← eval_toPoly]
        exact t.2⟩
      left_inv := fun x ↦ Subtype.ext <| funext fun j ↦ by
        have hj : j = 0 := Fin.eq_zero j; subst hj; rfl
      right_inv := fun _ ↦ rfl }
  have _ : Finite S := hS_fin.to_subtype
  have _ : Finite (TauCeti.affineZeroLocus f) := Finite.of_equiv S eVS.symm
  have hcc_le_S : Nat.card (ConnectedComponents (TauCeti.affineZeroLocus f)) ≤
      hS_fin.toFinset.card := by
    calc Nat.card (ConnectedComponents (TauCeti.affineZeroLocus f))
        ≤ Nat.card (TauCeti.affineZeroLocus f) :=
          Nat.card_le_card_of_surjective ConnectedComponents.mk ConnectedComponents.surjective_coe
      _ = Nat.card S := Nat.card_congr eVS
      _ = hS_fin.toFinset.card := by
          rw [Nat.card_coe_set_eq, Set.ncard_eq_toFinset_card _ hS_fin]
  set N := hS_fin.toFinset.card
  rcases Nat.eq_zero_or_pos N with hN0 | hN_pos
  · omega
  let r : Fin N ↪o ℝ := hS_fin.toFinset.orderEmbOfFin rfl
  have hr_mem : ∀ i : Fin N, Polynomial.eval (r i) q = 0 := fun i ↦ by
    have hmem : r i ∈ hS_fin.toFinset := Finset.orderEmbOfFin_mem hS_fin.toFinset rfl i
    exact (hS_fin.mem_toFinset.mp hmem)
  let R : ℝ := 1 + ∑ i : Fin N, |r i|
  have hR_ge_one : 1 ≤ R := by
    have hnonneg : 0 ≤ ∑ i : Fin N, |r i| := Finset.sum_nonneg fun i _ ↦ abs_nonneg _
    linarith
  have hR_pos : 0 < R := by linarith
  have hr_lt_R : ∀ i : Fin N, |r i| < R := fun i ↦ by
    have hle : |r i| ≤ ∑ j : Fin N, |r j| :=
      Finset.single_le_sum (f := fun j : Fin N ↦ |r j|) (fun j _ ↦ abs_nonneg _) (Finset.mem_univ i)
    linarith
  let m : Fin (N + 1) → ℝ := fun j ↦
    if hj0 : j.1 = 0 then -R
    else if hjN : j.1 = N then R
    else (r ⟨j.1 - 1, by omega⟩ + r ⟨j.1, by omega⟩) / 2
  have hm_lt_r : ∀ i : Fin N, m ⟨i.1, Nat.lt_succ_of_lt i.2⟩ < r i := fun i ↦ by
    dsimp only [m]
    split_ifs with hi0 hiN
    · exact (abs_lt.mp (hr_lt_R i)).1
    · omega
    · have hlt : r ⟨i.1 - 1, by omega⟩ < r i :=
        r.strictMono (Fin.mk_lt_mk.mpr (by omega))
      linarith
  have hr_lt_m : ∀ i : Fin N, r i < m ⟨i.1 + 1, Nat.add_lt_add_right i.2 1⟩ := fun i ↦ by
    dsimp only [m]
    rw [dite_eq_right_iff.mpr fun h ↦ absurd h (Nat.succ_ne_zero i.1)]
    split_ifs with hiN
    · exact (abs_lt.mp (hr_lt_R i)).2
    · have hlt : r i < r ⟨i.1 + 1, by omega⟩ :=
        r.strictMono (Fin.mk_lt_mk.mpr (by omega))
      simp only [Nat.add_sub_cancel, Fin.eta] at hlt ⊢
      linarith
  have hm_strictMono : StrictMono m := by
    have hstep : ∀ j : Fin N, m ⟨j.1, Nat.lt_succ_of_lt j.2⟩ <
        m ⟨j.1 + 1, Nat.add_lt_add_right j.2 1⟩ := fun j ↦
      (hm_lt_r j).trans (hr_lt_m j)
    intro a b hab
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_lt hab
    induction d generalizing a b with
    | zero =>
      have ha1 : a.1 < N := Nat.lt_of_lt_of_le hab (Nat.lt_succ_iff.mp b.2)
      have hb : b = ⟨a.1 + 1, Nat.add_lt_add_right ha1 1⟩ := Fin.ext (by omega)
      rw [hb]
      exact hstep ⟨a.1, ha1⟩
    | succ d ih =>
      have hc_lt : a.1 + d + 1 < N := Nat.lt_of_lt_of_le (by omega) (Nat.lt_succ_iff.mp b.2)
      let c : Fin (N + 1) := ⟨a.1 + d + 1, by omega⟩
      have hac : a < c := Fin.mk_lt_mk.mpr (by omega)
      have hc_hd : c.1 = a.1 + d + 1 := rfl
      have hcb : b = ⟨c.1 + 1, Nat.add_lt_add_right hc_lt 1⟩ := Fin.ext (by omega)
      refine (ih hac hc_hd).trans ?_
      rw [hcb]
      exact hstep ⟨c.1, hc_lt⟩
  have hm_pos : ∀ j : Fin (N + 1), 0 < Polynomial.eval (m j) q := fun j ↦ by
    have hge : 0 ≤ Polynomial.eval (m j) q := by
      rw [eval_toPoly]
      exact hF_nonneg (m j)
    refine lt_of_le_of_ne hge (Ne.symm fun heq ↦ ?_)
    have hmem : m j ∈ hS_fin.toFinset := hS_fin.mem_toFinset.mpr heq
    have hrange : Set.range r = (hS_fin.toFinset : Set ℝ) :=
      Finset.range_orderEmbOfFin hS_fin.toFinset rfl
    have hm_in_range : m j ∈ Set.range r := by
      rw [hrange]
      exact Finset.mem_coe.mpr hmem
    obtain ⟨i, hi⟩ := hm_in_range
    by_cases hji : j.1 ≤ i.1
    · have hle : m j ≤ m ⟨i.1, Nat.lt_succ_of_lt i.2⟩ :=
        hm_strictMono.monotone (Fin.mk_le_mk.mpr hji)
      linarith [hm_lt_r i]
    · have hle : m ⟨i.1 + 1, Nat.add_lt_add_right i.2 1⟩ ≤ m j :=
        hm_strictMono.monotone (Fin.mk_le_mk.mpr (by omega))
      linarith [hr_lt_m i]
  let M_min : ℝ :=
    Finset.univ.inf' Finset.univ_nonempty (fun j : Fin (N + 1) ↦ Polynomial.eval (m j) q)
  have hM_pos : 0 < M_min :=
    (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun j _ ↦ hm_pos j
  let ε : ℝ := M_min / 2
  have hε_pos : 0 < ε := by positivity
  have hε_lt_m : ∀ j : Fin (N + 1), ε < Polynomial.eval (m j) q := fun j ↦ by
    have hle : M_min ≤ Polynomial.eval (m j) q := Finset.inf'_le _ (Finset.mem_univ j)
    dsimp only [ε]
    linarith
  let p_pert : Polynomial ℝ :=
    q + Polynomial.C (ε / R ^ 2) * Polynomial.X ^ 2 - Polynomial.C ε
  have hp_eval : ∀ t : ℝ,
      Polynomial.eval t p_pert = Polynomial.eval t q + (ε / R ^ 2) * t ^ 2 - ε := fun t ↦ by
    simp [p_pert]
  have hp_pos_m : ∀ j : Fin (N + 1), 0 < Polynomial.eval (m j) p_pert := fun j ↦ by
    rw [hp_eval]
    have hsq : 0 ≤ (ε / R ^ 2) * (m j) ^ 2 := by positivity
    linarith [hε_lt_m j]
  have hp_neg_r : ∀ i : Fin N, Polynomial.eval (r i) p_pert < 0 := fun i ↦ by
    rw [hp_eval, hr_mem i, zero_add]
    have hsq_lt : (r i) ^ 2 < R ^ 2 := sq_lt_sq.mpr (by
      rw [abs_of_pos hR_pos]
      exact hr_lt_R i)
    have hmul : (ε / R ^ 2) * (r i) ^ 2 < (ε / R ^ 2) * R ^ 2 :=
      mul_lt_mul_of_pos_left hsq_lt (by positivity)
    have hcancel : (ε / R ^ 2) * R ^ 2 = ε := div_mul_cancel₀ ε (by positivity)
    linarith
  have hp_ne : p_pert ≠ 0 := by
    intro h0
    have h := hp_pos_m ⟨0, Nat.zero_lt_succ N⟩
    rw [h0, Polynomial.eval_zero] at h
    exact lt_irrefl 0 h
  have hp_deg : p_pert.natDegree ≤ 2 * k := by
    have h1 : (q + Polynomial.C (ε / R ^ 2) * Polynomial.X ^ 2 - Polynomial.C ε).natDegree ≤
        max (q + Polynomial.C (ε / R ^ 2) * Polynomial.X ^ 2).natDegree
          (Polynomial.C ε).natDegree :=
      Polynomial.natDegree_sub_le _ _
    have h2 : (q + Polynomial.C (ε / R ^ 2) * Polynomial.X ^ 2).natDegree ≤
        max q.natDegree (Polynomial.C (ε / R ^ 2) * Polynomial.X ^ 2).natDegree :=
      Polynomial.natDegree_add_le _ _
    have h3 : (Polynomial.C (ε / R ^ 2) * Polynomial.X ^ 2).natDegree ≤
        (Polynomial.C (ε / R ^ 2)).natDegree + (Polynomial.X ^ 2 : Polynomial ℝ).natDegree :=
      Polynomial.natDegree_mul_le
    have h4 : (Polynomial.X ^ 2 : Polynomial ℝ).natDegree ≤ 2 := Polynomial.natDegree_X_pow_le 2
    simp only [Polynomial.natDegree_C] at h1 h3
    dsimp only [p_pert]
    omega
  have ha_ex : ∀ i : Fin N,
      ∃ a ∈ Set.Ioo (m ⟨i.1, Nat.lt_succ_of_lt i.2⟩) (r i), Polynomial.eval a p_pert = 0 := by
    intro i
    have hlt := hm_lt_r i
    have hmem0 : (0 : ℝ) ∈ Set.Ioo (Polynomial.eval (r i) p_pert)
        (Polynomial.eval (m ⟨i.1, Nat.lt_succ_of_lt i.2⟩) p_pert) :=
      ⟨hp_neg_r i, hp_pos_m ⟨i.1, Nat.lt_succ_of_lt i.2⟩⟩
    exact intermediate_value_Ioo' hlt.le p_pert.continuous.continuousOn hmem0
  have hb_ex : ∀ i : Fin N,
      ∃ b ∈ Set.Ioo (r i) (m ⟨i.1 + 1, Nat.add_lt_add_right i.2 1⟩),
        Polynomial.eval b p_pert = 0 := by
    intro i
    have hlt := hr_lt_m i
    have hmem0 : (0 : ℝ) ∈ Set.Ioo (Polynomial.eval (r i) p_pert)
        (Polynomial.eval (m ⟨i.1 + 1, Nat.add_lt_add_right i.2 1⟩) p_pert) :=
      ⟨hp_neg_r i, hp_pos_m ⟨i.1 + 1, Nat.add_lt_add_right i.2 1⟩⟩
    exact intermediate_value_Ioo hlt.le p_pert.continuous.continuousOn hmem0
  choose a ha_int ha_root using ha_ex
  choose b hb_int hb_root using hb_ex
  let φ : Fin N ⊕ Fin N → p_pert.roots.toFinset :=
    Sum.elim
      (fun i ↦ ⟨a i, Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hp_ne).mpr (ha_root i))⟩)
      (fun i ↦ ⟨b i, Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hp_ne).mpr (hb_root i))⟩)
  have hφ_inj : Function.Injective φ := by
    intro u v hEq
    have hval : (φ u).1 = (φ v).1 := congrArg Subtype.val hEq
    rcases u with i | i <;> rcases v with j | j
    · simp only [φ, Sum.elim_inl] at hval
      congr 1
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have h1 : a i < m ⟨i.1 + 1, Nat.add_lt_add_right i.2 1⟩ :=
          (ha_int i).2.trans (hr_lt_m i)
        have h2 : m ⟨i.1 + 1, Nat.add_lt_add_right i.2 1⟩ ≤ m ⟨j.1, Nat.lt_succ_of_lt j.2⟩ :=
          hm_strictMono.monotone (Fin.mk_le_mk.mpr (by omega))
        have h3 : m ⟨j.1, Nat.lt_succ_of_lt j.2⟩ < a j := (ha_int j).1
        linarith
      · have h1 : a j < m ⟨j.1 + 1, Nat.add_lt_add_right j.2 1⟩ :=
          (ha_int j).2.trans (hr_lt_m j)
        have h2 : m ⟨j.1 + 1, Nat.add_lt_add_right j.2 1⟩ ≤ m ⟨i.1, Nat.lt_succ_of_lt i.2⟩ :=
          hm_strictMono.monotone (Fin.mk_le_mk.mpr (by omega))
        have h3 : m ⟨i.1, Nat.lt_succ_of_lt i.2⟩ < a i := (ha_int i).1
        linarith
    · simp only [φ, Sum.elim_inl, Sum.elim_inr] at hval
      exfalso
      by_cases hij : i.1 ≤ j.1
      · have h1 : a i < r i := (ha_int i).2
        have h2 : r i ≤ r j := r.strictMono.monotone (Fin.mk_le_mk.mpr hij)
        have h3 : r j < b j := (hb_int j).1
        linarith
      · have h1 : b j < m ⟨j.1 + 1, Nat.add_lt_add_right j.2 1⟩ := (hb_int j).2
        have h2 : m ⟨j.1 + 1, Nat.add_lt_add_right j.2 1⟩ ≤ m ⟨i.1, Nat.lt_succ_of_lt i.2⟩ :=
          hm_strictMono.monotone (Fin.mk_le_mk.mpr (by omega))
        have h3 : m ⟨i.1, Nat.lt_succ_of_lt i.2⟩ < a i := (ha_int i).1
        linarith
    · simp only [φ, Sum.elim_inl, Sum.elim_inr] at hval
      exfalso
      by_cases hji : j.1 ≤ i.1
      · have h1 : a j < r j := (ha_int j).2
        have h2 : r j ≤ r i := r.strictMono.monotone (Fin.mk_le_mk.mpr hji)
        have h3 : r i < b i := (hb_int i).1
        linarith
      · have h1 : b i < m ⟨i.1 + 1, Nat.add_lt_add_right i.2 1⟩ := (hb_int i).2
        have h2 : m ⟨i.1 + 1, Nat.add_lt_add_right i.2 1⟩ ≤ m ⟨j.1, Nat.lt_succ_of_lt j.2⟩ :=
          hm_strictMono.monotone (Fin.mk_le_mk.mpr (by omega))
        have h3 : m ⟨j.1, Nat.lt_succ_of_lt j.2⟩ < a j := (ha_int j).1
        linarith
    · simp only [φ, Sum.elim_inr] at hval
      congr 1
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have h1 : b i < m ⟨i.1 + 1, Nat.add_lt_add_right i.2 1⟩ := (hb_int i).2
        have h2 : m ⟨i.1 + 1, Nat.add_lt_add_right i.2 1⟩ ≤ m ⟨j.1, Nat.lt_succ_of_lt j.2⟩ :=
          hm_strictMono.monotone (Fin.mk_le_mk.mpr (by omega))
        have h3 : m ⟨j.1, Nat.lt_succ_of_lt j.2⟩ < b j := (hm_lt_r j).trans (hb_int j).1
        linarith
      · have h1 : b j < m ⟨j.1 + 1, Nat.add_lt_add_right j.2 1⟩ := (hb_int j).2
        have h2 : m ⟨j.1 + 1, Nat.add_lt_add_right j.2 1⟩ ≤ m ⟨i.1, Nat.lt_succ_of_lt i.2⟩ :=
          hm_strictMono.monotone (Fin.mk_le_mk.mpr (by omega))
        have h3 : m ⟨i.1, Nat.lt_succ_of_lt i.2⟩ < b i := (hm_lt_r i).trans (hb_int i).1
        linarith
  have hcard_roots : 2 * N ≤ 2 * k := by
    calc 2 * N = Fintype.card (Fin N ⊕ Fin N) := by simp [two_mul]
      _ ≤ Fintype.card p_pert.roots.toFinset := Fintype.card_le_of_injective φ hφ_inj
      _ = p_pert.roots.toFinset.card := Fintype.card_coe _
      _ ≤ p_pert.roots.card := Multiset.toFinset_card_le _
      _ ≤ p_pert.natDegree := Polynomial.card_roots' p_pert
      _ ≤ 2 * k := hp_deg
  omega

/-- **Univariate sharpness witness (`m = 1`)**: for every `k ≥ 1`, the polynomial
`∏ j : Fin k, (X 0 - C (j : ℝ))` has total degree at most `k` and its real zero locus has
exactly `k` connected components, matching `k * (2 * k - 1) ^ (1 - 1) = k`. -/
theorem card_connectedComponents_affineZeroLocus_prod_X_sub_nat_eq (k : ℕ) (_hk : 1 ≤ k) :
    let f : Fin 1 → MvPolynomial (Fin 1) ℝ := fun _ ↦ ∏ j : Fin k, (X 0 - C (j : ℝ))
    (∀ i, (f i).totalDegree ≤ k) ∧
      Nat.card (ConnectedComponents (TauCeti.affineZeroLocus f)) = k := by
  classical
  dsimp only
  let f : Fin 1 → MvPolynomial (Fin 1) ℝ := fun _ ↦ ∏ j : Fin k, (X 0 - C (j : ℝ))
  change (∀ i : Fin 1, (f i).totalDegree ≤ k) ∧
    Nat.card (ConnectedComponents (TauCeti.affineZeroLocus f)) = k
  refine ⟨fun i ↦ ?_, ?_⟩
  · have hi : i = 0 := Fin.eq_zero i
    subst hi
    calc (∏ j : Fin k, (X (0 : Fin 1) - C (j : ℝ))).totalDegree
        ≤ ∑ j : Fin k, (X (0 : Fin 1) - C (j : ℝ)).totalDegree :=
          totalDegree_finset_prod_le Finset.univ (fun j : Fin k ↦ X (0 : Fin 1) - C (j : ℝ))
      _ ≤ ∑ _j : Fin k, 1 := Finset.sum_le_sum
          (f := fun j : Fin k ↦ (X (0 : Fin 1) - C (j : ℝ)).totalDegree)
          (g := fun _ : Fin k ↦ 1) fun j _ ↦ by
          refine (totalDegree_sub _ _).trans (max_le ?_ ?_)
          · rw [totalDegree_X]
          · rw [totalDegree_C]; exact zero_le_one
      _ = k := by simp
  · have hV : TauCeti.affineZeroLocus f = Set.range (fun j : Fin k ↦ fun _ : Fin 1 ↦ (j : ℝ)) := by
      ext x
      rw [TauCeti.mem_affineZeroLocus]
      simp only [f, Fin.forall_fin_one, map_prod, map_sub, eval_X, eval_C, Finset.prod_eq_zero_iff,
        Finset.mem_univ, true_and, sub_eq_zero, Set.mem_range]
      constructor
      · rintro ⟨j, hj⟩
        refine ⟨j, funext fun l ↦ ?_⟩
        have hl : l = 0 := Fin.eq_zero l; subst hl; exact hj.symm
      · rintro ⟨j, rfl⟩
        exact ⟨j, rfl⟩
    have hmemV : ∀ j : Fin k, (fun _ : Fin 1 ↦ (j : ℝ)) ∈ TauCeti.affineZeroLocus f := fun j ↦ by
      rw [hV]
      exact ⟨j, rfl⟩
    have hex_j : ∀ x : TauCeti.affineZeroLocus f,
        ∃ j : Fin k, (fun _ : Fin 1 ↦ (j : ℝ)) = x.1 := fun x ↦ by
      let y : Fin 1 → ℝ := x.1
      have hy : y ∈ TauCeti.affineZeroLocus f := x.2
      rw [hV] at hy
      exact hy
    let e : Fin k ≃ TauCeti.affineZeroLocus f :=
      { toFun := fun j ↦ ⟨fun _ : Fin 1 ↦ (j : ℝ), hmemV j⟩
        invFun := fun x ↦ Classical.choose (hex_j x)
        left_inv := fun j ↦ by
          have hspec := Classical.choose_spec (hex_j ⟨fun _ : Fin 1 ↦ (j : ℝ), hmemV j⟩)
          have h0 : ((Classical.choose (hex_j ⟨fun _ : Fin 1 ↦ (j : ℝ), hmemV j⟩) : Fin k) : ℝ) =
              (j : ℝ) :=
            congrFun hspec 0
          exact Fin.ext (Nat.cast_injective h0)
        right_inv := fun x ↦ Subtype.ext (Classical.choose_spec (hex_j x)) }
    have _ : Finite (TauCeti.affineZeroLocus f) := Finite.of_equiv (Fin k) e
    have _ : DiscreteTopology (TauCeti.affineZeroLocus f) :=
      discreteTopology_iff_isOpen_singleton.mpr fun x ↦ by
        rw [isOpen_induced_iff]
        refine ⟨Metric.ball x.1 (1 / 2), Metric.isOpen_ball, ?_⟩
        ext y
        simp only [Set.mem_preimage, Metric.mem_ball,
          dist_pi_lt_iff (by norm_num : (0 : ℝ) < 1 / 2),
          Fin.forall_fin_one, Real.dist_eq, Set.mem_singleton_iff, Subtype.ext_iff, funext_iff]
        obtain ⟨jx, hjx⟩ := hex_j x
        obtain ⟨jy, hjy⟩ := hex_j y
        rw [← hjx, ← hjy]
        constructor
        · intro hlt
          have hcast : |(jy : ℝ) - (jx : ℝ)| < 1 / 2 := hlt
          have hjeq : jy.1 = jx.1 := by
            by_contra hne
            rcases lt_or_gt_of_ne hne with h1 | h2
            · have : (jy : ℝ) + 1 ≤ (jx : ℝ) := by exact_mod_cast h1
              rw [abs_of_neg (by linarith)] at hcast
              linarith
            · have : (jx : ℝ) + 1 ≤ (jy : ℝ) := by exact_mod_cast h2
              rw [abs_of_pos (by linarith)] at hcast
              linarith
          exact congrArg Nat.cast hjeq
        · intro heq
          rw [heq, sub_self, abs_zero]
          norm_num
    let eCC : TauCeti.affineZeroLocus f ≃ ConnectedComponents (TauCeti.affineZeroLocus f) :=
      { toFun := ConnectedComponents.mk
        invFun := Quotient.out
        left_inv := fun x ↦ by
          have hcc := ConnectedComponents.coe_eq_coe'.mp
            (Quotient.out_eq (ConnectedComponents.mk x))
          rw [connectedComponent_eq_singleton] at hcc
          exact hcc
        right_inv := Quotient.out_eq }
    rw [← Nat.card_congr eCC, ← Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_fin]

end UnivariateCase

/-! ### 3. General Case (`m ≥ 2`, `k ≥ 2`), Main Thom-Milnor Theorem, and Isolated Zeros -/

section MainTheorem

/-- Higher-dimensional (`m ≥ 2`, `k ≥ 2`) case of the Thom-Milnor bound via sum-of-squares
perturbation and Sard's theorem. -/
private lemma card_connectedComponents_affineZeroLocus_two_le {m p k : ℕ}
    (hm : 2 ≤ m) (hk : 2 ≤ k) (f : Fin p → MvPolynomial (Fin m) ℝ)
    (hdeg : ∀ i, (f i).totalDegree ≤ k) :
    Nat.card (ConnectedComponents (TauCeti.affineZeroLocus f)) ≤ k * (2 * k - 1) ^ (m - 1) := by
  classical
  let V := TauCeti.affineZeroLocus f
  have _ : Finite (ConnectedComponents V) := finite_connectedComponents_affineZeroLocus f
  set N := Nat.card (ConnectedComponents V)
  rcases Nat.eq_zero_or_pos N with hN0 | hN_pos
  · omega
  have _ : Nonempty (Fin N) := Fin.pos_iff_nonempty.mp hN_pos
  let eCC : Fin N ≃ ConnectedComponents V := (Finite.equivFinOfCardEq rfl).symm
  have hex_rep : ∀ r : Fin N, ∃ x : V, ConnectedComponents.mk x = eCC r :=
    fun r ↦ ConnectedComponents.surjective_coe (eCC r)
  choose x_rep hx_rep using hex_rep
  let x₀ : Fin N → (Fin m → ℝ) := fun r ↦ (x_rep r).1
  let R : ℝ := 1 + ∑ r : Fin N, ∑ j : Fin m, |x₀ r j|
  have hR_ge_one : 1 ≤ R := by
    have hnonneg : 0 ≤ ∑ r : Fin N, ∑ j : Fin m, |x₀ r j| :=
      Finset.sum_nonneg fun r _ ↦ Finset.sum_nonneg fun j _ ↦ abs_nonneg _
    linarith
  have hR_pos : 0 < R := by linarith
  have hx₀_sq_lt : ∀ r : Fin N, ∑ j : Fin m, (x₀ r j) ^ 2 < R ^ 2 := by
    intro r
    let Sr : ℝ := ∑ j : Fin m, |x₀ r j|
    have hSr_nonneg : 0 ≤ Sr := Finset.sum_nonneg fun j _ ↦ abs_nonneg _
    have hSr_lt : Sr < R := by
      have hle : Sr ≤ ∑ r' : Fin N, ∑ j : Fin m, |x₀ r' j| :=
        Finset.single_le_sum (f := fun r' : Fin N ↦ ∑ j : Fin m, |x₀ r' j|)
          (fun r' _ ↦ Finset.sum_nonneg fun j _ ↦ abs_nonneg _) (Finset.mem_univ r)
      linarith
    have hsum_le : ∑ j : Fin m, (x₀ r j) ^ 2 ≤ Sr ^ 2 := by
      have h1 : ∑ j : Fin m, (x₀ r j) ^ 2 = ∑ j : Fin m, |x₀ r j| ^ 2 :=
        Finset.sum_congr (s₁ := Finset.univ) rfl fun j _ ↦ (sq_abs (x₀ r j)).symm
      rw [h1]
      dsimp only [Sr]
      induction (Finset.univ : Finset (Fin m)) using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha]
        have ha0 : 0 ≤ |x₀ r a| := abs_nonneg _
        have hs0 : 0 ≤ ∑ j ∈ s, |x₀ r j| := Finset.sum_nonneg fun j _ ↦ abs_nonneg _
        nlinarith
    exact hsum_le.trans_lt (sq_lt_sq.mpr
      (by rw [abs_of_nonneg hSr_nonneg, abs_of_pos hR_pos]; exact hSr_lt))
  let B2R : Set (Fin m → ℝ) := {y : Fin m → ℝ | ∑ j : Fin m, (y j) ^ 2 ≤ (2 * R) ^ 2}
  have hB2R_compact : IsCompact B2R := by
    let eLp : (Fin m → ℝ) ≃ₜ EuclideanSpace ℝ (Fin m) :=
      (EuclideanSpace.equiv (Fin m) ℝ).symm.toHomeomorph
    have hB_eq : B2R = eLp ⁻¹' Metric.closedBall 0 (2 * R) := by
      ext y
      simp only [B2R, Set.mem_ofPred_eq, Set.mem_preimage, Metric.mem_closedBall, dist_zero_right]
      have hnorm : ‖eLp y‖ ^ 2 = ∑ j : Fin m, (y j) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        simp [eLp, Real.norm_eq_abs, sq_abs]
      constructor
      · intro hle
        have hsq : ‖eLp y‖ ^ 2 ≤ (2 * R) ^ 2 := hnorm.le.trans hle
        exact (abs_le_of_sq_le_sq' hsq (by positivity)).2
      · intro hle
        rw [← hnorm]
        exact sq_le_sq.mpr
          (by rw [abs_of_nonneg (norm_nonneg _), abs_of_pos (by positivity)]; exact hle)
    rw [hB_eq]
    exact eLp.isClosedEmbedding.isCompact_preimage (isCompact_closedBall 0 (2 * R))
  let C_set : Fin N → Set (Fin m → ℝ) := fun r ↦ connectedComponentIn V (x₀ r)
  let K_set : Fin N → Set (Fin m → ℝ) := fun r ↦ C_set r ∩ B2R
  have hK_compact : ∀ r : Fin N, IsCompact (K_set r) := fun r ↦
    hB2R_compact.inter_left ((TauCeti.isClosed_affineZeroLocus f).connectedComponentIn (x := x₀ r))
  have hx₀_mem_K : ∀ r : Fin N, x₀ r ∈ K_set r := fun r ↦
    ⟨mem_connectedComponentIn (x_rep r).2, (hx₀_sq_lt r).le.trans (by nlinarith)⟩
  have hK_disj : Pairwise fun r₁ r₂ ↦ Disjoint (K_set r₁) (K_set r₂) := by
    intro r₁ r₂ hne
    rw [Set.disjoint_left]
    intro y hy₁ hy₂
    apply hne
    have hcc : C_set r₁ = C_set r₂ := by
      have h1 : connectedComponentIn V (x₀ r₁) = connectedComponentIn V y :=
        connectedComponentIn_eq hy₁.1
      have h2 : connectedComponentIn V (x₀ r₂) = connectedComponentIn V y :=
        connectedComponentIn_eq hy₂.1
      exact h1.trans h2.symm
    have heq_cc : ConnectedComponents.mk (x_rep r₁) = ConnectedComponents.mk (x_rep r₂) :=
      (ConnectedComponents.coe_eq_coe_iff_connectedComponentIn_eq
        (x_rep r₁).2 (x_rep r₂).2).mpr hcc
    exact eCC.injective ((hx_rep r₁).symm.trans (heq_cc.trans (hx_rep r₂)))
  have hVB_cover : V ∩ B2R ⊆ ⋃ r : Fin N, K_set r := by
    rintro y ⟨hyV, hyB⟩
    let r : Fin N := eCC.symm (ConnectedComponents.mk ⟨y, hyV⟩)
    refine Set.mem_iUnion.mpr ⟨r, ?_, hyB⟩
    have heq_cc : ConnectedComponents.mk (x_rep r) = ConnectedComponents.mk ⟨y, hyV⟩ :=
      (hx_rep r).trans (eCC.apply_symm_apply _)
    have hcc : C_set r = connectedComponentIn V y :=
      (ConnectedComponents.coe_eq_coe_iff_connectedComponentIn_eq (x_rep r).2 hyV).mp heq_cc
    rw [hcc]
    exact mem_connectedComponentIn hyV
  have hsep_pair : ∀ (r s : Fin N), r ≠ s →
      ∃ (W1 W2 : Set (Fin m → ℝ)), IsOpen W1 ∧ IsOpen W2 ∧ K_set r ⊆ W1 ∧ K_set s ⊆ W2 ∧
        Disjoint W1 W2 := fun r s hrs ↦ by
    obtain ⟨W1, W2, hW1, hW2, hK1, hK2, hdisj⟩ :=
      SeparatedNhds.of_isCompact_isCompact (hK_compact r) (hK_compact s) (hK_disj hrs)
    exact ⟨W1, W2, hW1, hW2, hK1, hK2, hdisj⟩
  let W_pair : Fin N → Fin N → Set (Fin m → ℝ) := fun r s ↦
    if hrs : r = s then Set.univ else (hsep_pair r s hrs).choose
  let W_pair₂ : Fin N → Fin N → Set (Fin m → ℝ) := fun r s ↦
    if hrs : r = s then Set.univ else (hsep_pair r s hrs).choose_spec.choose
  have hW_open : ∀ r s : Fin N, IsOpen (W_pair r s) := fun r s ↦ by
    dsimp only [W_pair]; split_ifs with hrs
    · exact isOpen_univ
    · exact (hsep_pair r s hrs).choose_spec.choose_spec.1
  have hW₂_open : ∀ r s : Fin N, IsOpen (W_pair₂ r s) := fun r s ↦ by
    dsimp only [W_pair₂]; split_ifs with hrs
    · exact isOpen_univ
    · exact (hsep_pair r s hrs).choose_spec.choose_spec.2.1
  have hK_sub_W : ∀ r s : Fin N, K_set r ⊆ W_pair r s := fun r s ↦ by
    dsimp only [W_pair]; split_ifs with hrs
    · exact Set.subset_univ _
    · exact (hsep_pair r s hrs).choose_spec.choose_spec.2.2.1
  have hK_sub_W₂ : ∀ r s : Fin N, K_set s ⊆ W_pair₂ r s := fun r s ↦ by
    dsimp only [W_pair₂]; split_ifs with hrs
    · exact Set.subset_univ _
    · exact (hsep_pair r s hrs).choose_spec.choose_spec.2.2.2.1
  have hW_disj : ∀ r s : Fin N, r ≠ s → Disjoint (W_pair r s) (W_pair₂ r s) := fun r s hrs ↦ by
    dsimp only [W_pair, W_pair₂]
    split_ifs with h_eq
    · exact absurd h_eq hrs
    · exact (hsep_pair r s hrs).choose_spec.choose_spec.2.2.2.2
  let U : Fin N → Set (Fin m → ℝ) := fun r ↦
    (⋂ s : Fin N, W_pair r s) ∩ (⋂ s : Fin N, W_pair₂ s r)
  have hU_open : ∀ r : Fin N, IsOpen (U r) := fun r ↦
    (isOpen_iInter_of_finite fun s ↦ hW_open r s).inter
      (isOpen_iInter_of_finite fun s ↦ hW₂_open s r)
  have hK_sub_U : ∀ r : Fin N, K_set r ⊆ U r := fun r ↦
    Set.subset_inter
      (Set.subset_iInter fun s ↦ hK_sub_W r s)
      (Set.subset_iInter fun s ↦ hK_sub_W₂ s r)
  have hU_disj : Pairwise fun r₁ r₂ ↦ Disjoint (U r₁) (U r₂) := by
    intro r₁ r₂ hne
    rw [Set.disjoint_left]
    intro y hy₁ hy₂
    have h1 : y ∈ W_pair r₁ r₂ := (Set.mem_iInter.mp hy₁.1) r₂
    have h2 : y ∈ W_pair₂ r₁ r₂ := (Set.mem_iInter.mp hy₂.2) r₁
    exact Set.disjoint_left.mp (hW_disj r₁ r₂ hne) h1 h2
  let U_all : Set (Fin m → ℝ) := ⋃ r : Fin N, U r
  have hU_all_open : IsOpen U_all := isOpen_iUnion hU_open
  let E_comp : Set (Fin m → ℝ) := B2R \ U_all
  have hE_compact : IsCompact E_comp := hB2R_compact.diff hU_all_open
  let F : MvPolynomial (Fin m) ℝ := ∑ i : Fin p, f i ^ 2
  have hF_deg : F.totalDegree ≤ 2 * k := by
    refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun i _ ↦ ?_)
    have hpow : (f i ^ 2).totalDegree ≤ 2 * (f i).totalDegree := by
      simpa [sq, two_mul] using totalDegree_mul (f i) (f i)
    have hi := hdeg i
    omega
  have hF_nonneg : ∀ y : Fin m → ℝ, 0 ≤ eval y F := fun y ↦ by
    simp only [F, map_sum, map_pow]
    exact Finset.sum_nonneg fun i _ ↦ sq_nonneg _
  have hF_zero_iff : ∀ y : Fin m → ℝ, eval y F = 0 ↔ y ∈ V := fun y ↦ by
    rw [TauCeti.mem_affineZeroLocus]
    simp only [F, map_sum, map_pow]
    rw [Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ sq_nonneg _]
    simp
  have hF_pos_E : ∀ y ∈ E_comp, 0 < eval y F := fun y hy ↦ by
    refine lt_of_le_of_ne (hF_nonneg y) (Ne.symm fun h0 ↦ hy.2 ?_)
    have hyV : y ∈ V := (hF_zero_iff y).mp h0
    obtain ⟨r, hr⟩ := Set.mem_iUnion.mp (hVB_cover ⟨hyV, hy.1⟩)
    exact Set.mem_iUnion.mpr ⟨r, hK_sub_U r hr⟩
  have hη_ex : ∃ η : ℝ, 0 < η ∧ ∀ y ∈ E_comp, η ≤ eval y F := by
    rcases E_comp.eq_empty_or_nonempty with hE0 | hE_ne
    · exact ⟨1, zero_lt_one, fun y hy ↦ (hE0 ▸ hy).elim⟩
    · obtain ⟨y_min, hy_min_mem, hy_min_le⟩ :=
        hE_compact.exists_isMinOn hE_ne (continuous_eval F).continuousOn
      exact ⟨eval y_min F, hF_pos_E y_min hy_min_mem, fun y hy ↦ hy_min_le hy⟩
  obtain ⟨η, hη_pos, hη_le⟩ := hη_ex
  let ε : ℝ := min (1 / 2) (η / 3)
  have hε_pos : 0 < ε := lt_min (by norm_num) (by positivity)
  have hε_lt_eta : 2 * ε < η := by
    have hle : ε ≤ η / 3 := min_le_right _ _
    linarith
  let ballPoly : MvPolynomial (Fin m) ℝ := ∑ j : Fin m, X j ^ 2
  have hball_deg : ballPoly.totalDegree ≤ 2 := by
    refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun j _ ↦ ?_)
    have hpow : (X j ^ 2 : MvPolynomial (Fin m) ℝ).totalDegree ≤
        2 * (X j : MvPolynomial (Fin m) ℝ).totalDegree := by
      simpa [sq, two_mul] using totalDegree_mul (X j : MvPolynomial (Fin m) ℝ) (X j)
    rw [totalDegree_X] at hpow
    exact hpow
  let Gε : MvPolynomial (Fin m) ℝ := F + C (ε / R ^ 2) * ballPoly - C ε
  have hGε_deg : Gε.totalDegree ≤ 2 * k := by
    refine (totalDegree_sub _ _).trans (max_le ?_ ?_)
    · refine (totalDegree_add _ _).trans (max_le hF_deg ?_)
      refine (totalDegree_mul _ _).trans ?_
      rw [totalDegree_C, zero_add]
      omega
    · rw [totalDegree_C]; omega
  have heval_Gε : ∀ y : Fin m → ℝ,
      eval y Gε = eval y F + (ε / R ^ 2) * (∑ j : Fin m, (y j) ^ 2) - ε := fun y ↦ by
    simp [Gε, ballPoly]
  have hGε_x₀ : ∀ r : Fin N, eval (x₀ r) Gε < 0 := fun r ↦ by
    rw [heval_Gε, (hF_zero_iff (x₀ r)).mpr (x_rep r).2, zero_add]
    have hmul : (ε / R ^ 2) * (∑ j : Fin m, (x₀ r j) ^ 2) < (ε / R ^ 2) * R ^ 2 :=
      mul_lt_mul_of_pos_left (hx₀_sq_lt r) (by positivity)
    have hcancel : (ε / R ^ 2) * R ^ 2 = ε := div_mul_cancel₀ ε (by positivity)
    linarith
  have hGε_sub_U : ∀ y : Fin m → ℝ, eval y Gε ≤ ε → y ∈ U_all := by
    intro y hy
    rw [heval_Gε] at hy
    have hnonneg1 : 0 ≤ eval y F := hF_nonneg y
    have hnonneg2 : 0 ≤ (ε / R ^ 2) * ∑ j : Fin m, (y j) ^ 2 := by
      refine mul_nonneg (by positivity) (Finset.sum_nonneg fun j _ ↦ sq_nonneg _)
    have hyB : y ∈ B2R := by
      have h1 : (ε / R ^ 2) * ∑ j : Fin m, (y j) ^ 2 ≤ 2 * ε := by linarith
      have h2 : ∑ j : Fin m, (y j) ^ 2 ≤ 2 * R ^ 2 := by
        have hpos_c : 0 < ε / R ^ 2 := by positivity
        have h3 : (ε / R ^ 2) * ∑ j : Fin m, (y j) ^ 2 ≤ (ε / R ^ 2) * (2 * R ^ 2) := by
          calc (ε / R ^ 2) * ∑ j : Fin m, (y j) ^ 2 ≤ 2 * ε := h1
            _ = (ε / R ^ 2) * (2 * R ^ 2) := by
                field_simp [hR_pos.ne']
        exact le_of_mul_le_mul_left h3 hpos_c
      change ∑ j : Fin m, (y j) ^ 2 ≤ (2 * R) ^ 2
      nlinarith
    have hyF : eval y F ≤ 2 * ε := by linarith
    by_contra hy_not_U
    have hyE : y ∈ E_comp := ⟨hyB, hy_not_U⟩
    linarith [hη_le y hyE]
  let gε : (Fin m → ℝ) → ℝ := fun y ↦ eval y Gε
  have hgε_smooth : ContDiff ℝ (⊤ : ℕ∞ω) gε :=
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Unit ↦ ℝ) ()).contDiff.comp
      ((TauCeti.analyticOnNhd_eval_family (fun _ : Unit ↦ Gε)).contDiff)).of_le le_top
  have hdense := hgε_smooth.dense_compl_image_criticalPoints
    (by simp)
  let δ_bound : ℝ := min ε (Finset.univ.inf' Finset.univ_nonempty fun r : Fin N ↦ -eval (x₀ r) Gε)
  have hδ_bound_pos : 0 < δ_bound := by
    refine lt_min hε_pos ((Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun r _ ↦ ?_)
    linarith [hGε_x₀ r]
  have hmem_half : δ_bound / 2 ∈ Set.Ioo (0 : ℝ) δ_bound := ⟨by linarith, by linarith⟩
  obtain ⟨δ, hδ_reg, hδ_int⟩ := hdense.exists_mem_open isOpen_Ioo ⟨δ_bound / 2, hmem_half⟩
  let P : MvPolynomial (Fin m) ℝ := Gε - C δ
  have hP_deg : P.totalDegree ≤ 2 * k := by
    refine (totalDegree_sub _ _).trans (max_le hGε_deg ?_)
    rw [totalDegree_C]; omega
  let qP : Fin 1 → MvPolynomial (Fin m) ℝ := fun _ ↦ P
  let M := TauCeti.affineZeroLocus qP
  have hpP : ∀ y ∈ M, Function.Surjective (TauCeti.jacobiMatrixAt qP y).mulVec := by
    intro y hy
    rw [← TauCeti.surjective_fderiv_eval_family_iff]
    have hy_eq : gε y = δ := by
      have h0 := (TauCeti.mem_affineZeroLocus.mp hy) 0
      simp only [qP, P, map_sub, eval_C, sub_eq_zero] at h0
      exact h0
    have hsurj_g : Function.Surjective (fderiv ℝ gε y) := by
      by_contra hns
      exact hδ_reg ⟨y, hns, hy_eq⟩
    obtain ⟨v, hv⟩ := hsurj_g 1
    intro b
    refine ⟨b 0 • v, funext fun i ↦ ?_⟩
    have hi : i = 0 := Fin.eq_zero i; subst hi
    have hfd_eq : fderiv ℝ (fun z : Fin m → ℝ ↦ fun _ : Fin 1 ↦ eval z P) y (b 0 • v) 0 =
        b 0 * fderiv ℝ gε y v := by
      have h1 := (hasFDerivAt_pi.mpr fun _ : Fin 1 ↦ P.hasFDerivAt_eval y).fderiv
      have h3 := (Gε.hasFDerivAt_eval y).fderiv
      dsimp only [gε]
      rw [h1, ContinuousLinearMap.pi_apply, map_smul, smul_eq_mul, h3]
      simp [P, map_sub]
    change fderiv ℝ (fun z : Fin m → ℝ ↦ fun _ : Fin 1 ↦ eval z P) y (b 0 • v) 0 = b 0
    rw [hfd_eq, hv, mul_one]
  have hM_sub_U : M ⊆ U_all := fun y hy ↦ by
    have h0 := (TauCeti.mem_affineZeroLocus.mp hy) 0
    simp only [qP, P, map_sub, eval_C, sub_eq_zero] at h0
    have hδ_lt_ε : δ < ε := lt_of_lt_of_le hδ_int.2 (min_le_left _ _)
    exact hGε_sub_U y (by linarith)
  have hM_compact : IsCompact M := by
    have hM_sub_B : M ⊆ B2R := by
      intro y hy
      have h0 := (TauCeti.mem_affineZeroLocus.mp hy) 0
      simp only [qP, P, map_sub, eval_C, sub_eq_zero] at h0
      have hδ_lt_ε : δ < ε := lt_of_lt_of_le hδ_int.2 (min_le_left _ _)
      have hG_le : eval y Gε ≤ ε := by linarith
      rw [heval_Gε] at hG_le
      have hnonneg1 : 0 ≤ eval y F := hF_nonneg y
      have h1 : (ε / R ^ 2) * ∑ j : Fin m, (y j) ^ 2 ≤ 2 * ε := by linarith
      have hpos_c : 0 < ε / R ^ 2 := by positivity
      have h2 : ∑ j : Fin m, (y j) ^ 2 ≤ 2 * R ^ 2 := by
        have h3 : (ε / R ^ 2) * ∑ j : Fin m, (y j) ^ 2 ≤ (ε / R ^ 2) * (2 * R ^ 2) := by
          calc (ε / R ^ 2) * ∑ j : Fin m, (y j) ^ 2 ≤ 2 * ε := h1
            _ = (ε / R ^ 2) * (2 * R ^ 2) := by field_simp [hR_pos.ne']
        exact le_of_mul_le_mul_left h3 hpos_c
      change ∑ j : Fin m, (y j) ^ 2 ≤ (2 * R) ^ 2
      nlinarith
    exact hB2R_compact.of_isClosed_subset (TauCeti.isClosed_affineZeroLocus qP) hM_sub_B
  let idx0 : Fin m := ⟨0, by omega⟩
  have hex_yM : ∀ r : Fin N, ∃ y : M, y.1 ∈ U r := by
    intro r
    let γ : ℝ → (Fin m → ℝ) := fun t j ↦ x₀ r j + t * (if j = idx0 then 1 else 0)
    let hγ : ℝ → ℝ := fun t ↦ eval (γ t) P
    have hhγ_cont : Continuous hγ :=
      (continuous_eval P).comp (continuous_pi fun j ↦ continuous_const.add
        (continuous_id.mul continuous_const))
    have hhγ_0 : hγ 0 < 0 := by
      have hγ0 : γ 0 = x₀ r := funext fun j ↦ by simp [γ]
      simp only [hγ, hγ0, P, map_sub, eval_C]
      have h1 : δ < δ_bound := hδ_int.2
      dsimp only [δ_bound] at h1
      have hlt : δ < -eval (x₀ r) Gε := lt_of_lt_of_le h1
        ((min_le_right _ _).trans (Finset.inf'_le _ (Finset.mem_univ r)))
      linarith [hδ_int.1]
    let T_end : ℝ := 4 * R + 1
    have hhγ_end : 0 < hγ T_end := by
      simp only [hγ, P, map_sub, eval_C, heval_Gε]
      have hF0 : 0 ≤ eval (γ T_end) F := hF_nonneg _
      have hsq_ge : (3 * R) ^ 2 ≤ ∑ j : Fin m, (γ T_end j) ^ 2 := by
        have hle0 : (γ T_end idx0) ^ 2 ≤ ∑ j : Fin m, (γ T_end j) ^ 2 :=
          Finset.single_le_sum (fun j _ ↦ sq_nonneg _) (Finset.mem_univ idx0)
        have h0_val : γ T_end idx0 = x₀ r idx0 + (4 * R + 1) := by simp [γ, T_end]
        have hx0_lt_R : |x₀ r idx0| < R := by
          have h1 : (x₀ r idx0) ^ 2 < R ^ 2 :=
            (Finset.single_le_sum (fun j _ ↦ sq_nonneg _) (Finset.mem_univ idx0)).trans_lt
              (hx₀_sq_lt r)
          exact (sq_lt_sq.mp h1).trans_eq (abs_of_pos hR_pos)
        have hge3R : 3 * R ≤ γ T_end idx0 := by
          have habs := abs_lt.mp hx0_lt_R
          linarith
        calc (3 * R) ^ 2 ≤ (γ T_end idx0) ^ 2 := sq_le_sq.mpr (by
              rw [abs_of_pos (by positivity), abs_of_pos (by linarith)]
              exact hge3R)
          _ ≤ ∑ j : Fin m, (γ T_end j) ^ 2 := hle0
      have hmul_ge : 9 * ε ≤ (ε / R ^ 2) * ∑ j : Fin m, (γ T_end j) ^ 2 := by
        have h1 : (ε / R ^ 2) * (3 * R) ^ 2 ≤ (ε / R ^ 2) * ∑ j : Fin m, (γ T_end j) ^ 2 :=
          mul_le_mul_of_nonneg_left hsq_ge (by positivity)
        have h2 : (ε / R ^ 2) * (3 * R) ^ 2 = 9 * ε := by
          field_simp [hR_pos.ne']
          ring
        linarith
      have hδ_lt_ε : δ < ε := lt_of_lt_of_le hδ_int.2 (min_le_left _ _)
      linarith
    obtain ⟨t₀, ht₀, ht₀_zero⟩ := intermediate_value_Icc (by positivity : (0 : ℝ) ≤ T_end)
      hhγ_cont.continuousOn ⟨hhγ_0.le, hhγ_end.le⟩
    let Z_r : Set ℝ := Set.Icc 0 T_end ∩ {t : ℝ | hγ t = 0}
    have hZr_closed : IsClosed Z_r :=
      isClosed_Icc.inter (isClosed_singleton.preimage hhγ_cont)
    have hZr_ne : Z_r.Nonempty := ⟨t₀, ht₀, ht₀_zero⟩
    have hZr_bdd : BddBelow Z_r := ⟨0, fun t ht ↦ ht.1.1⟩
    let t_star : ℝ := sInf Z_r
    have ht_star_mem : t_star ∈ Z_r := hZr_closed.csInf_mem hZr_ne hZr_bdd
    have hy_M : γ t_star ∈ M := by
      rw [TauCeti.mem_affineZeroLocus]
      intro i; have hi := Fin.eq_zero i; subst hi
      exact ht_star_mem.2
    have hseg_sub : γ '' Set.Icc 0 t_star ⊆ U_all := by
      rintro _ ⟨t, ht, rfl⟩
      refine hGε_sub_U (γ t) ?_
      have hle0 : hγ t ≤ 0 := by
        rcases eq_or_lt_of_le ht.2 with rfl | hlt
        · exact ht_star_mem.2.le
        · by_contra hgt
          push Not at hgt
          obtain ⟨s, hs, hs0⟩ := intermediate_value_Icc ht.1 hhγ_cont.continuousOn
            ⟨hhγ_0.le, hgt.le⟩
          have hs_mem : s ∈ Z_r := ⟨⟨hs.1, hs.2.trans (hlt.le.trans ht_star_mem.1.2)⟩, hs0⟩
          have hs_ge : t_star ≤ s := csInf_le hZr_bdd hs_mem
          linarith [hs.2]
      simp only [hγ, P, map_sub, eval_C] at hle0
      have hδ_lt_ε : δ < ε := lt_of_lt_of_le hδ_int.2 (min_le_left _ _)
      linarith
    let U_other : Set (Fin m → ℝ) := ⋃ (s : Fin N) (_ : s ≠ r), U s
    have hU_other_open : IsOpen U_other :=
      isOpen_iUnion fun s ↦ isOpen_iUnion fun _ ↦ hU_open s
    have hdisj_r : Disjoint (U r) U_other :=
      Set.disjoint_iUnion₂_right.mpr fun s hs ↦ hU_disj hs.symm
    have hcover_r : γ '' Set.Icc 0 t_star ⊆ U r ∪ U_other := by
      intro z hz
      obtain ⟨s, hs⟩ := Set.mem_iUnion.mp (hseg_sub hz)
      by_cases hsr : s = r
      · subst hsr; exact Or.inl hs
      · exact Or.inr (Set.mem_iUnion₂.mpr ⟨s, hsr, hs⟩)
    have hγ_cont : Continuous γ :=
      continuous_pi fun j ↦ continuous_const.add (continuous_id.mul continuous_const)
    have hseg_pre : IsPreconnected (γ '' Set.Icc 0 t_star) :=
      isPreconnected_Icc.image γ hγ_cont.continuousOn
    have hx₀_in_seg : (x₀ r ∈ (γ '' Set.Icc 0 t_star) ∩ U r) :=
      ⟨⟨0, ⟨le_rfl, ht_star_mem.1.1⟩, funext fun j ↦ by simp [γ]⟩,
        hK_sub_U r (hx₀_mem_K r)⟩
    have hsub_Ur := hseg_pre.subset_left_of_subset_union (hU_open r) hU_other_open hdisj_r
      hcover_r ⟨x₀ r, hx₀_in_seg⟩
    exact ⟨⟨γ t_star, hy_M⟩, hsub_Ur ⟨t_star, ⟨ht_star_mem.1.1, le_rfl⟩, rfl⟩⟩
  choose y_M hy_M_U using hex_yM
  let ψ_M : Fin N → ConnectedComponents M := fun r ↦ ConnectedComponents.mk (y_M r)
  have hψM_inj : Function.Injective ψ_M := by
    intro r₁ r₂ hEq
    by_contra hne
    have hcc : y_M r₂ ∈ connectedComponent (y_M r₁) :=
      ConnectedComponents.coe_eq_coe'.mp hEq.symm
    let C_img : Set (Fin m → ℝ) := (Subtype.val : M → Fin m → ℝ) '' connectedComponent (y_M r₁)
    have hC_pre : IsPreconnected C_img :=
      isPreconnected_connectedComponent.image Subtype.val continuous_subtype_val.continuousOn
    let U_other : Set (Fin m → ℝ) := ⋃ (s : Fin N) (_ : s ≠ r₁), U s
    have hU_other_open : IsOpen U_other :=
      isOpen_iUnion fun s ↦ isOpen_iUnion fun _ ↦ hU_open s
    have hdisj_r₁ : Disjoint (U r₁) U_other :=
      Set.disjoint_iUnion₂_right.mpr fun s hs ↦ hU_disj hs.symm
    have hcover_r₁ : C_img ⊆ U r₁ ∪ U_other := by
      rintro _ ⟨z, -, rfl⟩
      obtain ⟨s, hs⟩ := Set.mem_iUnion.mp (hM_sub_U z.2)
      by_cases hsr : s = r₁
      · subst hsr; exact Or.inl hs
      · exact Or.inr (Set.mem_iUnion₂.mpr ⟨s, hsr, hs⟩)
    have hmem1 : (y_M r₁).1 ∈ C_img ∩ U r₁ :=
      ⟨⟨y_M r₁, mem_connectedComponent, rfl⟩, hy_M_U r₁⟩
    have hsub_Ur₁ := hC_pre.subset_left_of_subset_union (hU_open r₁) hU_other_open hdisj_r₁
      hcover_r₁ ⟨(y_M r₁).1, hmem1⟩
    have hy2_Ur₁ : (y_M r₂).1 ∈ U r₁ := hsub_Ur₁ ⟨y_M r₂, hcc, rfl⟩
    exact Set.disjoint_left.mp (hU_disj hne) hy2_Ur₁ (hy_M_U r₂)
  have _ : Finite (ConnectedComponents M) := finite_connectedComponents_affineZeroLocus qP
  have hN_le_M : N ≤ Nat.card (ConnectedComponents M) := by
    calc N = Fintype.card (Fin N) := (Fintype.card_fin N).symm
      _ = Nat.card (Fin N) := (Nat.card_eq_fintype_card).symm
      _ ≤ Nat.card (ConnectedComponents M) := Nat.card_le_card_of_injective ψ_M hψM_inj
  exact hN_le_M.trans
    (card_connectedComponents_hypersurface_le_half_prod hm hk P hP_deg hpP hM_compact)

/-- **Thom-Milnor connected-component bound for real algebraic sets**: for any `p` polynomials
`f : Fin p → MvPolynomial (Fin m) ℝ` of total degree at most `k ≥ 1` in `m ≥ 1` variables,
the real affine zero locus `TauCeti.affineZeroLocus f` has at most `k * (2 * k - 1) ^ (m - 1)`
connected components. -/
theorem card_connectedComponents_affineZeroLocus_thomMilnor_le {m p k : ℕ}
    (hm : 1 ≤ m) (hk : 1 ≤ k) (f : Fin p → MvPolynomial (Fin m) ℝ)
    (hdeg : ∀ i, (f i).totalDegree ≤ k) :
    Nat.card (ConnectedComponents (TauCeti.affineZeroLocus f)) ≤ k * (2 * k - 1) ^ (m - 1) := by
  rcases eq_or_lt_of_le hk with rfl | hk2
  · simp only [Nat.mul_one, Nat.reduceSub, one_pow, one_mul]
    exact card_connectedComponents_affineZeroLocus_le_one_of_totalDegree_le_one f hdeg
  · rcases eq_or_lt_of_le hm with rfl | hm2
    · simp only [Nat.sub_self, pow_zero, mul_one]
      exact card_connectedComponents_affineZeroLocus_fin_one hk2 f hdeg
    · exact card_connectedComponents_affineZeroLocus_two_le hm2 hk2 f hdeg

/-- The set of isolated points of a real affine algebraic set `TauCeti.affineZeroLocus f` is
finite. -/
theorem finite_isolatedZeros_affineZeroLocus {m p : ℕ}
    (f : Fin p → MvPolynomial (Fin m) ℝ) :
    {x ∈ TauCeti.affineZeroLocus f |
      ∃ U : Set (Fin m → ℝ), IsOpen U ∧ U ∩ TauCeti.affineZeroLocus f = {x}}.Finite := by
  classical
  let V := TauCeti.affineZeroLocus f
  let Iso : Set (Fin m → ℝ) :=
    {x ∈ V | ∃ U : Set (Fin m → ℝ), IsOpen U ∧ U ∩ V = {x}}
  let φ : Iso → ConnectedComponents V := fun x ↦ ConnectedComponents.mk ⟨x.1, x.2.1⟩
  have hφ_inj : Function.Injective φ := by
    intro x₁ x₂ hEq
    obtain ⟨U₁, hU₁_open, hU₁_eq⟩ := x₁.2.2
    have hcc : (⟨x₂.1, x₂.2.1⟩ : V) ∈ connectedComponent (⟨x₁.1, x₁.2.1⟩ : V) :=
      ConnectedComponents.coe_eq_coe'.mp hEq.symm
    have hopen_sing : IsOpen ({(⟨x₁.1, x₁.2.1⟩ : V)} : Set V) := by
      have hpre : (Subtype.val : V → Fin m → ℝ) ⁻¹' U₁ = {(⟨x₁.1, x₁.2.1⟩ : V)} := by
        ext y
        simp only [Set.mem_preimage, Set.mem_singleton_iff, Subtype.ext_iff]
        constructor
        · intro hyU
          have hmem : y.1 ∈ U₁ ∩ V := ⟨hyU, y.2⟩
          rw [hU₁_eq, Set.mem_singleton_iff] at hmem
          exact hmem
        · intro hyx
          have hmem : y.1 ∈ ({x₁.1} : Set (Fin m → ℝ)) := hyx
          rw [← hU₁_eq] at hmem
          exact hmem.1
      rw [← hpre]
      exact hU₁_open.preimage continuous_subtype_val
    have hclopen : IsClopen ({(⟨x₁.1, x₁.2.1⟩ : V)} : Set V) :=
      ⟨isClosed_singleton, hopen_sing⟩
    have hsub := hclopen.connectedComponent_subset (Set.mem_singleton _) hcc
    rw [Set.mem_singleton_iff, Subtype.ext_iff] at hsub
    exact Subtype.ext hsub.symm
  have _ : Finite (ConnectedComponents V) := finite_connectedComponents_affineZeroLocus f
  have _ : Finite Iso := Finite.of_injective φ hφ_inj
  exact Set.toFinite Iso

/-- **Thom-Milnor bound on isolated zeros (`Set.ncard`)**: for `1 ≤ m`, `1 ≤ k`, and
`∀ i, (f i).totalDegree ≤ k`, the number of isolated zeros of `TauCeti.affineZeroLocus f` is at
most `k * (2 * k - 1) ^ (m - 1)`. -/
theorem ncard_isolatedZeros_affineZeroLocus_thomMilnor_le {m p k : ℕ}
    (hm : 1 ≤ m) (hk : 1 ≤ k) (f : Fin p → MvPolynomial (Fin m) ℝ)
    (hdeg : ∀ i, (f i).totalDegree ≤ k) :
    {x ∈ TauCeti.affineZeroLocus f |
      ∃ U : Set (Fin m → ℝ), IsOpen U ∧ U ∩ TauCeti.affineZeroLocus f = {x}}.ncard ≤
      k * (2 * k - 1) ^ (m - 1) := by
  classical
  let V := TauCeti.affineZeroLocus f
  let Iso : Set (Fin m → ℝ) :=
    {x ∈ V | ∃ U : Set (Fin m → ℝ), IsOpen U ∧ U ∩ V = {x}}
  let φ : Iso → ConnectedComponents V := fun x ↦ ConnectedComponents.mk ⟨x.1, x.2.1⟩
  have hφ_inj : Function.Injective φ := by
    intro x₁ x₂ hEq
    obtain ⟨U₁, hU₁_open, hU₁_eq⟩ := x₁.2.2
    have hcc : (⟨x₂.1, x₂.2.1⟩ : V) ∈ connectedComponent (⟨x₁.1, x₁.2.1⟩ : V) :=
      ConnectedComponents.coe_eq_coe'.mp hEq.symm
    have hopen_sing : IsOpen ({(⟨x₁.1, x₁.2.1⟩ : V)} : Set V) := by
      have hpre : (Subtype.val : V → Fin m → ℝ) ⁻¹' U₁ = {(⟨x₁.1, x₁.2.1⟩ : V)} := by
        ext y
        simp only [Set.mem_preimage, Set.mem_singleton_iff, Subtype.ext_iff]
        constructor
        · intro hyU
          have hmem : y.1 ∈ U₁ ∩ V := ⟨hyU, y.2⟩
          rw [hU₁_eq, Set.mem_singleton_iff] at hmem
          exact hmem
        · intro hyx
          have hmem : y.1 ∈ ({x₁.1} : Set (Fin m → ℝ)) := hyx
          rw [← hU₁_eq] at hmem
          exact hmem.1
      rw [← hpre]
      exact hU₁_open.preimage continuous_subtype_val
    have hclopen : IsClopen ({(⟨x₁.1, x₁.2.1⟩ : V)} : Set V) :=
      ⟨isClosed_singleton, hopen_sing⟩
    have hsub := hclopen.connectedComponent_subset (Set.mem_singleton _) hcc
    rw [Set.mem_singleton_iff, Subtype.ext_iff] at hsub
    exact Subtype.ext hsub.symm
  have _ : Finite (ConnectedComponents V) := finite_connectedComponents_affineZeroLocus f
  rw [← Nat.card_coe_set_eq]
  exact (Nat.card_le_card_of_injective φ hφ_inj).trans
    (card_connectedComponents_affineZeroLocus_thomMilnor_le hm hk f hdeg)

/-- **Thom-Milnor bound on isolated zeros (`Nat.card`)**: subtype-cardinality form of
`MvPolynomial.ncard_isolatedZeros_affineZeroLocus_thomMilnor_le`. -/
theorem natCard_isolatedZeros_affineZeroLocus_thomMilnor_le {m p k : ℕ}
    (hm : 1 ≤ m) (hk : 1 ≤ k) (f : Fin p → MvPolynomial (Fin m) ℝ)
    (hdeg : ∀ i, (f i).totalDegree ≤ k) :
    Nat.card {x ∈ TauCeti.affineZeroLocus f |
      ∃ U : Set (Fin m → ℝ), IsOpen U ∧ U ∩ TauCeti.affineZeroLocus f = {x}} ≤
      k * (2 * k - 1) ^ (m - 1) := by
  rw [Nat.card_coe_set_eq]
  exact ncard_isolatedZeros_affineZeroLocus_thomMilnor_le hm hk f hdeg

end MainTheorem

end MvPolynomial
