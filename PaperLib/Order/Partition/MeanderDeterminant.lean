/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Order.Partition.SingletonSplitting
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import TauCeti.Combinatorics.NoncrossingPartition.Catalan
public import TauCeti.Combinatorics.NoncrossingPartition.Kreweras
public import TauCeti.Combinatorics.Young.HookLength.Formula
public import TauCeti.Combinatorics.Young.Partitions

import PaperLib.Analysis.OrthogonalPolynomials.ChebyshevRescaled
import PaperLib.Order.Partition.ColoredMeanderDeterminant
import PaperLib.Order.Partition.FussCatalanCounting
import PaperLib.Order.Partition.HanlonWales
import PaperLib.Order.Partition.MeanderGram
import PaperLib.Order.Partition.Mobius
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Chebyshev Meander Determinants, Kreweras–Touchard Excess, and Orthogonal Content Products

Exact determinant formulas and polynomial degree obstructions for the partition join-Gram matrix
`G_D(π, σ) = N ^ #(π ⊔ σ).parts` on the classical and free easy partition families `P_2(k)`,
`P_12(k)`, `NC_2(k)`, `NC(k)`, `NC_12(k)`, and `NC_even(k)`:

1. **Monic second-kind Chebyshev polynomials and Di Francesco multiplicities**: recursive definition
   of `Finpartition.chebyshevP R r` (`P_0 = 1`, `P_1 = X`, `P_{r + 2} = X * P_{r + 1} - P_r`),
   proving monicity, exact degree `r`, ring-homomorphism functoriality, and strict real positivity
   `P_r(x) ≥ r + 1 > 0` for `x ≥ 2`, together with `meanderF`, `meanderD`, `hyperMeanderF`, and
   `hyperMeanderD`.
2. **Kreweras–Catalan block-excess identity, Touchard recursion, and the `k = 6` crossing
   discrepancy**: using the Kreweras complement bijection on `NC(k)`, we prove
   `2 * ∑ π ∈ ncFinset k, #π.parts = (k + 1) * catalan k` and
   `blockExcessSum k (ncFinset k) = catalan k` for `k ≥ 1`. Using Touchard's polynomial recurrence
   on `P(k)`, we prove `blockExcessSum k univ = blockExcessSum k (ncFinset k)` for `1 ≤ k ≤ 5`,
   whereas at `k = 6` crossing partitions fail to cancel (`130 ≠ 132`), yielding infinitely many
   `N = m^2 ≥ 4` refuting the `P(6)`-exponent formula on `NC(6)`.
3. **Hanlon–Wales orthogonal content and Di Francesco meander determinant theorems**: unconditional
   proofs (under standard Lean axioms) of the classical zonal-content Gram determinant on `P_2(2l)`
   (Hanlon–Wales 1989) and Di Francesco's cleared polynomial meander determinant identities on
   `NC_2(2s)`, `NC(k)`, and `NC_even(2s)` (Di Francesco 1998; Banica–Curran 2010), together with
   corollaries for `P_2(k)`, `P_12(k)`, `NC_2(k)`, `NC(k)`, `NC_12(k)`, and `NC_even(k)`.

## Main declarations

* `Finpartition.chebyshevP`, `Finpartition.monic_chebyshevP`, `Finpartition.natDegree_chebyshevP`,
  `Finpartition.eval_chebyshevP_ge_succ`, `Finpartition.eval_chebyshevP_pos`,
  `Finpartition.meanderF`, `Finpartition.meanderD`, `Finpartition.hyperMeanderF`,
  `Finpartition.hyperMeanderD`: monic Chebyshev polynomials and Di Francesco multiplicities.
* `Finpartition.two_mul_sum_card_parts_ncFinset`, `Finpartition.blockExcessSum_ncFinset`,
  `Finpartition.touchardPoly`, `Finpartition.sum_X_pow_card_parts_eq_touchardPoly`,
  `Finpartition.blockExcessSum_univ_eq_ncFinset_of_le_five`,
  `Finpartition.blockExcessSum_univ_six_ne_ncFinset_six`,
  `Finpartition.exists_sq_det_gram_ncFinset_six_ne_allExcess`: Kreweras Catalan block excess,
  Touchard recursion, and the `k = 6` polynomial degree disproof.
* `Finpartition.youngDiagramsOfSize`, `Finpartition.orthogonalContent`,
  `Finpartition.twoMulYoungDiagram`, `Finpartition.hanlonWales_det_gramMatrix_pairing`,
  `Finpartition.det_gramMatrixSubfamily_pairingFinset`,
  `Finpartition.det_gramMatrixSubfamily_pairOrSingletonFinset`,
  `Finpartition.diFrancesco_det_gramPoly_ncPairing`, `Finpartition.diFrancesco_det_gramPoly_nc`,
  `Finpartition.diFrancesco_det_gramPoly_ncEven`,
  `Finpartition.det_gramMatrixSubfamily_ncPairingFinset`,
  `Finpartition.det_gramMatrixSubfamily_ncFinset`,
  `Finpartition.det_gramMatrixSubfamily_ncPairOrSingletonFinset`,
  `Finpartition.det_gramMatrixSubfamily_ncEvenFinset`: classical and free Gram determinants.
-/

public section

open Finset Polynomial

namespace Finpartition

open PaperLib.Finpartition PaperLib.Polynomial.Chebyshev

/-! ### 1. Monic Chebyshev polynomials and Di Francesco multiplicities -/

section ChebyshevAndMultiplicities

/-- Monic second-kind Chebyshev polynomials `P_r(X) ∈ R[X]` defined by `P_0 = 1`, `P_1 = X`, and
`P_{r + 2} = X * P_{r + 1} - P_r`. -/
noncomputable def chebyshevP (R : Type*) [CommRing R] : ℕ → R[X]
  | 0 => 1
  | 1 => X
  | r + 2 => X * chebyshevP R (r + 1) - chebyshevP R r

@[simp, grind =]
theorem chebyshevP_zero (R : Type*) [CommRing R] : chebyshevP R 0 = 1 := by rfl

@[simp, grind =]
theorem chebyshevP_one (R : Type*) [CommRing R] : chebyshevP R 1 = X := by rfl

@[simp, grind =]
theorem chebyshevP_add_two (R : Type*) [CommRing R] (r : ℕ) :
    chebyshevP R (r + 2) = X * chebyshevP R (r + 1) - chebyshevP R r := by rfl

/-- Pushforward of `Finpartition.chebyshevP` along any ring homomorphism `f : R →+* S`. -/
theorem map_chebyshevP {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) :
    ∀ r : ℕ, (chebyshevP R r).map f = chebyshevP S r
  | 0 => by simp
  | 1 => by simp
  | r + 2 => by
    rw [chebyshevP_add_two, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_X,
      map_chebyshevP f (r + 1), map_chebyshevP f r, chebyshevP_add_two]

private theorem monic_and_natDegree_chebyshevP {R : Type*} [CommRing R] :
    ∀ r : ℕ, (chebyshevP R r).Monic ∧ (Nontrivial R → (chebyshevP R r).natDegree = r)
  | 0 => ⟨monic_one, fun _ ↦ natDegree_one⟩
  | 1 => ⟨monic_X, fun _ ↦ natDegree_X⟩
  | r + 2 => by
    obtain ⟨hm1, hd1⟩ := monic_and_natDegree_chebyshevP (R := R) (r + 1)
    obtain ⟨_, hd0⟩ := monic_and_natDegree_chebyshevP (R := R) r
    by_cases hnt : Nontrivial R
    · have hX : (X * chebyshevP R (r + 1)).Monic := monic_X.mul hm1
      have hdX : (X * chebyshevP R (r + 1)).natDegree = r + 2 := by
        rw [monic_X.natDegree_mul hm1, natDegree_X, hd1 hnt]; omega
      have hlt : (chebyshevP R r).degree < (X * chebyshevP R (r + 1)).degree := by
        have hlt_nat : (chebyshevP R r).natDegree < (X * chebyshevP R (r + 1)).natDegree := by
          rw [hd0 hnt, hdX]; omega
        exact lt_of_le_of_lt degree_le_natDegree
          (lt_of_lt_of_eq (WithBot.coe_lt_coe.mpr hlt_nat) (degree_eq_natDegree hX.ne_zero).symm)
      rw [chebyshevP_add_two]
      exact ⟨hX.sub_of_left hlt, fun _ ↦ by
        rw [sub_eq_add_neg, natDegree_add_eq_left_of_degree_lt (by simpa using hlt), hdX]⟩
    · have : Subsingleton R := not_nontrivial_iff_subsingleton.mp hnt
      exact ⟨Subsingleton.elim _ _, fun h ↦ False.elim (hnt h)⟩

/-- Every `Finpartition.chebyshevP R r` is monic. -/
theorem monic_chebyshevP (R : Type*) [CommRing R] (r : ℕ) : (chebyshevP R r).Monic :=
  (monic_and_natDegree_chebyshevP r).1

/-- Over any nontrivial commutative ring `R`, `chebyshevP R r` has exact degree `r`. -/
theorem natDegree_chebyshevP (R : Type*) [CommRing R] [Nontrivial R] (r : ℕ) :
    (chebyshevP R r).natDegree = r :=
  (monic_and_natDegree_chebyshevP r).2 ‹_›

private lemma eval_chebyshevP_step_and_ge {x : ℝ} (hx : 2 ≤ x) :
    ∀ r : ℕ, 1 ≤ (chebyshevP ℝ (r + 1)).eval x - (chebyshevP ℝ r).eval x ∧
      (r + 1 : ℝ) ≤ (chebyshevP ℝ r).eval x
  | 0 => by
    simp only [chebyshevP_zero, chebyshevP_one, eval_one, eval_X, Nat.cast_zero, zero_add]
    exact ⟨by linarith, le_rfl⟩
  | r + 1 => by
    obtain ⟨hdiff, hge⟩ := eval_chebyshevP_step_and_ge hx r
    have hr : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r
    have hge1 : (r + 1 + 1 : ℝ) ≤ (chebyshevP ℝ (r + 1)).eval x := by linarith
    refine ⟨?_, by simpa [add_assoc] using hge1⟩
    simp only [chebyshevP_add_two, eval_sub, eval_mul, eval_X]
    nlinarith

/-- For every real `x ≥ 2` and `r : ℕ`, `(chebyshevP ℝ r).eval x ≥ r + 1`. -/
theorem eval_chebyshevP_ge_succ {x : ℝ} (hx : 2 ≤ x) (r : ℕ) :
    (r + 1 : ℝ) ≤ (chebyshevP ℝ r).eval x :=
  (eval_chebyshevP_step_and_ge hx r).2

/-- For every real `x ≥ 2` and `r : ℕ`, `(chebyshevP ℝ r).eval x > 0`. -/
theorem eval_chebyshevP_pos {x : ℝ} (hx : 2 ≤ x) (r : ℕ) :
    0 < (chebyshevP ℝ r).eval x := by
  have h := eval_chebyshevP_ge_succ hx r
  have hr : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r
  linarith

/-- Ballot number `f_{s, r} = [r ≤ s] C(2s, s - r) - [r + 1 ≤ s] C(2s, s - r - 1)` in Di Francesco's
meander determinant formula. -/
def meanderF (s r : ℕ) : ℤ :=
  (if r ≤ s then ((2 * s).choose (s - r) : ℤ) else 0) -
    (if r + 1 ≤ s then ((2 * s).choose (s - r - 1) : ℤ) else 0)

/-- Di Francesco multiplicity `d_{s, r} = f_{s, r} - f_{s, r + 1}` (`∈ ℤ`). -/
def meanderD (s r : ℕ) : ℤ :=
  meanderF s r - meanderF s (r + 1)

/-- Fuss–Catalan ballot number `f'_{s, r} = [r ≤ s] C(3s, s - r) - [r + 1 ≤ s] C(3s, s - r - 1)` in
the hyperoctahedral meander determinant formula. -/
def hyperMeanderF (s r : ℕ) : ℤ :=
  (if r ≤ s then ((3 * s).choose (s - r) : ℤ) else 0) -
    (if r + 1 ≤ s then ((3 * s).choose (s - r - 1) : ℤ) else 0)

/-- Fuss–Catalan Di Francesco multiplicity `d'_{s, r} = f'_{s, r} - f'_{s, r + 1}` (`∈ ℤ`). -/
def hyperMeanderD (s r : ℕ) : ℤ :=
  hyperMeanderF s r - hyperMeanderF s (r + 1)

end ChebyshevAndMultiplicities


section KrewerasAndTouchard

private lemma eval_sum_finset {R : Type*} [CommRing R] {α : Type*} (s : Finset α)
    (f : α → R[X]) (x : R) :
    (∑ a ∈ s, f a).eval x = ∑ a ∈ s, (f a).eval x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [sum_insert ha, sum_insert ha, eval_add, ih]

private lemma eval_prod_finset {R : Type*} [CommRing R] {α : Type*} (s : Finset α)
    (f : α → R[X]) (x : R) :
    (∏ a ∈ s, f a).eval x = ∏ a ∈ s, (f a).eval x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [prod_insert ha, prod_insert ha, eval_mul, ih]

private lemma map_prod_finset {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    {α : Type*} (s : Finset α) (f : α → R[X]) :
    (∏ a ∈ s, f a).map φ = ∏ a ∈ s, (f a).map φ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [prod_insert ha, prod_insert ha, Polynomial.map_mul, ih]

/-- Cardinality of `ncFinset k` equals the `k`-th Catalan number `catalan k`. -/
theorem card_ncFinset (k : ℕ) : #(ncFinset k) = catalan k := by
  rw [← TauCeti.NoncrossingPartition.card_fin_eq_catalan k, ← card_univ]
  exact card_bij
    (fun P hP ↦ (⟨P, mem_ncFinset_iff.mp hP⟩ :
      TauCeti.NoncrossingPartition (univ : Finset (Fin k))))
    (fun _ _ ↦ mem_univ _)
    (fun _ _ _ _ h ↦ congrArg Subtype.val h)
    (fun π _ ↦ ⟨π.1, mem_ncFinset_iff.mpr π.2, rfl⟩)

/-- **Kreweras total-block identity on `NC(k)`**: for every `k ≥ 1`,
`2 * ∑ P ∈ ncFinset k, #P.parts = (k + 1) * catalan k`. -/
theorem two_mul_sum_card_parts_ncFinset {k : ℕ} (hk : k ≠ 0) :
    2 * ∑ P ∈ ncFinset k, #P.parts = (k + 1) * catalan k := by
  have hne : (univ : Finset (Fin k)).Nonempty :=
    univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp (Nat.pos_of_ne_zero hk))
  have hsub : ∑ P ∈ ncFinset k, #P.parts =
      ∑ π : TauCeti.NoncrossingPartition (univ : Finset (Fin k)), #π.1.parts :=
    sum_bij
      (fun P hP ↦ (⟨P, mem_ncFinset_iff.mp hP⟩ :
        TauCeti.NoncrossingPartition (univ : Finset (Fin k))))
      (fun _ _ ↦ mem_univ _)
      (fun _ _ _ _ h ↦ congrArg Subtype.val h)
      (fun π _ ↦ ⟨π.1, mem_ncFinset_iff.mpr π.2, rfl⟩)
      (fun _ _ ↦ rfl)
  rw [hsub]
  let eK := Equiv.ofBijective _
    (TauCeti.NoncrossingPartition.kreweras_bijective (n := k))
  have hK : (∑ π : TauCeti.NoncrossingPartition (univ : Finset (Fin k)), #π.1.parts) =
      ∑ π : TauCeti.NoncrossingPartition (univ : Finset (Fin k)),
        #(TauCeti.NoncrossingPartition.kreweras π).1.parts :=
    (Equiv.sum_comp eK fun π ↦ #π.1.parts).symm
  calc 2 * ∑ π : TauCeti.NoncrossingPartition (univ : Finset (Fin k)), #π.1.parts
      = (∑ π : TauCeti.NoncrossingPartition (univ : Finset (Fin k)), #π.1.parts) +
          ∑ π : TauCeti.NoncrossingPartition (univ : Finset (Fin k)),
            #(TauCeti.NoncrossingPartition.kreweras π).1.parts := by
          rw [two_mul, ← hK]
    _ = ∑ π : TauCeti.NoncrossingPartition (univ : Finset (Fin k)),
          (#π.1.parts + #(TauCeti.NoncrossingPartition.kreweras π).1.parts) :=
          sum_add_distrib.symm
    _ = ∑ _π : TauCeti.NoncrossingPartition (univ : Finset (Fin k)), (k + 1) := by
          refine sum_congr rfl fun π _ ↦ ?_
          simpa using TauCeti.NoncrossingPartition.card_parts_add_card_parts_kreweras π hne
    _ = (k + 1) * catalan k := by
          rw [sum_const, card_univ, TauCeti.NoncrossingPartition.card_fin_eq_catalan,
            smul_eq_mul, mul_comm]

/-- **Kreweras–Catalan block-excess formula**: for every `k ≥ 1`,
`blockExcessSum k (ncFinset k) = catalan k`. -/
theorem blockExcessSum_ncFinset {k : ℕ} (hk : k ≠ 0) :
    blockExcessSum k (ncFinset k) = (catalan k : ℤ) := by
  rw [blockExcessSum_def, sum_sub_distrib, ← mul_sum, sum_const, card_ncFinset, nsmul_eq_mul]
  have h2 := congrArg (Nat.cast (R := ℤ)) (two_mul_sum_card_parts_ncFinset hk)
  push_cast at h2 ⊢
  linarith

/-- Touchard polynomials `T_n(X) ∈ ℤ[X]` enumerating set partitions of `Fin n` by block count:
`T_0 = 1` and `T_{n + 1} = X * ∑ j ∈ range (n + 1), C(n, j) * T_{n - j}`. -/
noncomputable def touchardPoly : ℕ → ℤ[X]
  | 0 => 1
  | n + 1 =>
    X * ∑ j ∈ range (n + 1),
      have : n - j < n + 1 := by omega
      (n.choose j : ℤ[X]) * touchardPoly (n - j)

/-- Generating-polynomial identity `∑ P : Finpartition (univ : Finset (Fin n)), X ^ #P.parts =
touchardPoly n` in `ℤ[X]`. -/
theorem sum_X_pow_card_parts_eq_touchardPoly :
    ∀ n : ℕ, (∑ P : Finpartition (univ : Finset (Fin n)), (X : ℤ[X]) ^ #P.parts) = touchardPoly n :=
  fun n ↦ by
  let mSeq : ℕ → ℤ[X] := fun k ↦
    if k = 0 then 1 else ∑ P : Finpartition (univ : Finset (Fin k)), (X : ℤ[X]) ^ #P.parts
  have hm0 : mSeq 0 = 1 := rfl
  have hk_eq : ∀ k ≥ 1, rotaCumulantSeq mSeq k = (X : ℤ[X]) := by
    intro k hk
    let c : Finpartition (univ : Finset (Fin k)) → ℤ[X] := fun P ↦ (X : ℤ[X]) ^ #P.parts
    have hc : c = rotaCumulant mSeq := by
      rw [← eq_rotaCumulant_iff_forall_sum_Iic]
      intro Q
      have hbij : (∑ P ∈ Iic Q, (X : ℤ[X]) ^ #P.parts) =
          ∑ f ∈ (univ : Finset (∀ B : Q.parts, Finpartition B.1)),
            ∏ B : Q.parts, (X : ℤ[X]) ^ #(f B).parts := by
        refine sum_bij (fun P hP ↦ Q.IicOrderIso ⟨P, Set.mem_Iic.mpr (mem_Iic.mp hP)⟩)
          (fun _ _ ↦ mem_univ _)
          (fun _ _ _ _ h ↦ congrArg Subtype.val (Q.IicOrderIso.injective h))
          (fun f _ ↦ ⟨(Q.IicOrderIso.symm f).1,
            mem_Iic.mpr (Set.mem_Iic.mp (Q.IicOrderIso.symm f).2),
            Q.IicOrderIso.apply_symm_apply f⟩)
          (fun P hP ↦ ?_)
        have hle : P ≤ Q := mem_Iic.mp hP
        let P_sub : Set.Iic Q := ⟨P, Set.mem_Iic.mpr hle⟩
        have hpow_sum : ∀ (s : Finset Q.parts) (g : Q.parts → ℕ),
            (∏ B ∈ s, (X : ℤ[X]) ^ g B) = (X : ℤ[X]) ^ (∑ B ∈ s, g B) := by
          intro s g
          induction s using Finset.induction_on with
          | empty => simp
          | insert a s ha ih => rw [prod_insert ha, sum_insert ha, pow_add, ih]
        rw [hpow_sum univ (fun B ↦ #(Q.IicOrderIso P_sub B).parts),
          ← sum_subpartCount_eq_card_parts hle, ← sum_coe_sort Q.parts]
        congr 1
        refine sum_congr rfl fun B _ ↦ ?_
        rw [IicOrderIso_apply, ← restrictPart_eq_restrict P hle B.2, card_parts_restrictPart]
      rw [hbij, ← (Fintype.prod_sum fun (B : Q.parts) (ν : Finpartition B.1) ↦
        (X : ℤ[X]) ^ #ν.parts), rotaMoment_def, ← prod_coe_sort Q.parts]
      refine prod_congr rfl fun B _ ↦ ?_
      have hBne : #B.1 ≠ 0 := (Q.nonempty_of_mem_parts B.2).card_pos.ne'
      simp only [mSeq, hBne, ↓reduceIte]
      let e : B.1 ≃ (univ : Finset (Fin #B.1)) := Fintype.equivOfCardEq (by simp)
      refine sum_bij (fun ν _ ↦ orderIsoOfSetEquiv e ν)
        (fun _ _ ↦ mem_univ _)
        (fun _ _ _ _ h ↦ (orderIsoOfSetEquiv e).injective h)
        (fun μ _ ↦ ⟨(orderIsoOfSetEquiv e).symm μ, mem_univ _,
          (orderIsoOfSetEquiv e).apply_symm_apply μ⟩)
        (fun ν _ ↦ ?_)
      rw [orderIsoOfSetEquiv_apply, card_parts_mapSetEquiv]
    have htop := congrFun hc (⊤ : Finpartition (univ : Finset (Fin k)))
    have hne : (univ : Finset (Fin k)).Nonempty :=
      univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hk)
    rw [rotaCumulant_top_eq_seq mSeq hne, card_univ, Fintype.card_fin] at htop
    simpa [c, parts_top hne.ne_empty] using htop.symm
  -- Prove `mSeq n = touchardPoly n` by strong induction via `succ_eq_sum_choose_mul`
  have hm_eq : ∀ r : ℕ, mSeq r = touchardPoly r := by
    intro r
    induction r using Nat.strong_induction_on with
    | ind r ihr =>
      cases r with
      | zero => simp [mSeq, touchardPoly]
      | succ r =>
        have hstep := succ_eq_sum_choose_mul_rotaCumulantSeq hm0 r
        rw [hstep, touchardPoly, mul_sum]
        refine sum_congr rfl fun j hj ↦ ?_
        have hjlt : r - j < r + 1 := by omega
        rw [hk_eq (j + 1) (by omega), ihr (r - j) hjlt]
        ring
  by_cases hn : n = 0
  · subst hn
    have huniv : (univ : Finset (Finpartition (univ : Finset (Fin 0)))) = {⊥} := by
      ext P
      have hsub : P = ⊥ := by
        ext B; refine ⟨fun hB ↦ ?_, fun hB ↦ ?_⟩
        · obtain ⟨x, _⟩ := P.nonempty_of_mem_parts hB; exact Fin.elim0 x
        · obtain ⟨x, _⟩ := (⊥ : Finpartition _).nonempty_of_mem_parts hB; exact Fin.elim0 x
      simp [hsub]
    have hempty : (⊥ : Finpartition (univ : Finset (Fin 0))).parts = ∅ := by ext; simp
    simp [huniv, hempty, touchardPoly]
  · simpa [mSeq, hn] using hm_eq n

private lemma blockExcessSum_univ_eq_touchard (k : ℕ) :
    blockExcessSum k univ =
      2 * (touchardPoly k).derivative.eval 1 - (k : ℤ) * (touchardPoly k).eval 1 := by
  have h1 : (touchardPoly k).eval 1 = #(univ : Finset (Finpartition (univ : Finset (Fin k)))) := by
    rw [← sum_X_pow_card_parts_eq_touchardPoly, eval_sum_finset]
    simp
  have h2 : (touchardPoly k).derivative.eval 1 =
      ∑ P : Finpartition (univ : Finset (Fin k)), (#P.parts : ℤ) := by
    rw [← sum_X_pow_card_parts_eq_touchardPoly, derivative_sum, eval_sum_finset]
    refine sum_congr rfl fun P _ ↦ ?_
    rw [derivative_X_pow, eval_mul, eval_C, eval_pow, eval_X, one_pow, mul_one]
  rw [blockExcessSum_def, sum_sub_distrib, ← mul_sum, sum_const, h1, h2]
  ring

private lemma touchardPoly_explicit :
    touchardPoly 1 = X ∧
    touchardPoly 2 = X ^ 2 + X ∧
    touchardPoly 3 = X ^ 3 + 3 * X ^ 2 + X ∧
    touchardPoly 4 = X ^ 4 + 6 * X ^ 3 + 7 * X ^ 2 + X ∧
    touchardPoly 5 = X ^ 5 + 10 * X ^ 4 + 25 * X ^ 3 + 15 * X ^ 2 + X ∧
    touchardPoly 6 = X ^ 6 + 15 * X ^ 5 + 65 * X ^ 4 + 90 * X ^ 3 + 31 * X ^ 2 + X := by
  have hc : Nat.choose 4 2 = 6 ∧ Nat.choose 5 2 = 10 ∧ Nat.choose 5 3 = 10 := by decide
  have h0 : touchardPoly 0 = 1 := by simp [touchardPoly]
  have h1 : touchardPoly 1 = X := by
    simp [touchardPoly, h0]
  have h2 : touchardPoly 2 = X ^ 2 + X := by
    simp only [touchardPoly, sum_range_succ, sum_range_zero, zero_add, h0, h1]
    norm_num; ring
  have h3 : touchardPoly 3 = X ^ 3 + 3 * X ^ 2 + X := by
    simp only [touchardPoly, sum_range_succ, sum_range_zero, zero_add, h0, h1, h2]
    norm_num; ring
  have h4 : touchardPoly 4 = X ^ 4 + 6 * X ^ 3 + 7 * X ^ 2 + X := by
    simp only [touchardPoly, sum_range_succ, sum_range_zero, zero_add, h0, h1, h2, h3]
    norm_num; ring
  have h5 : touchardPoly 5 = X ^ 5 + 10 * X ^ 4 + 25 * X ^ 3 + 15 * X ^ 2 + X := by
    simp only [touchardPoly, sum_range_succ, sum_range_zero, zero_add, h0, h1, h2, h3, h4, hc.1]
    norm_num; ring
  have h6 : touchardPoly 6 = X ^ 6 + 15 * X ^ 5 + 65 * X ^ 4 + 90 * X ^ 3 + 31 * X ^ 2 + X := by
    simp only [touchardPoly, sum_range_succ, sum_range_zero, zero_add, h0, h1, h2, h3, h4, h5,
      hc.2.1, hc.2.2]
    norm_num; ring
  exact ⟨h1, h2, h3, h4, h5, h6⟩

private lemma catalan_small_vals :
    catalan 1 = 1 ∧ catalan 2 = 2 ∧ catalan 3 = 5 ∧ catalan 4 = 14 ∧
      catalan 5 = 42 ∧ catalan 6 = 132 := by
  simp only [catalan_eq_centralBinom_div]
  decide

/-- For every `1 ≤ k ≤ 5`, crossing partitions cancel in `blockExcessSum`:
`blockExcessSum k univ = blockExcessSum k (ncFinset k)` (`1, 2, 5, 14, 42`). -/
theorem blockExcessSum_univ_eq_ncFinset_of_le_five {k : ℕ} (hk1 : 1 ≤ k) (hk5 : k ≤ 5) :
    blockExcessSum k univ = blockExcessSum k (ncFinset k) := by
  obtain ⟨hT1, hT2, hT3, hT4, hT5, _⟩ := touchardPoly_explicit
  obtain ⟨hC1, hC2, hC3, hC4, hC5, _⟩ := catalan_small_vals
  rw [blockExcessSum_univ_eq_touchard, blockExcessSum_ncFinset (by omega)]
  interval_cases k
  · rw [hT1, hC1]; simp
  · rw [hT2, hC2]; simp
  · rw [hT3, hC3]; simp
  · rw [hT4, hC4]; simp
  · rw [hT5, hC5]; simp

/-- At `k = 6`, crossing-partition cancellation fails: `blockExcessSum 6 univ = 130`, whereas
`blockExcessSum 6 (ncFinset 6) = 132` (`130 ≠ 132`). -/
theorem blockExcessSum_univ_six_ne_ncFinset_six :
    blockExcessSum 6 univ = 130 ∧
      blockExcessSum 6 (ncFinset 6) = 132 ∧
      blockExcessSum 6 univ ≠ blockExcessSum 6 (ncFinset 6) := by
  obtain ⟨_, _, _, _, _, hT6⟩ := touchardPoly_explicit
  obtain ⟨_, _, _, _, _, hC6⟩ := catalan_small_vals
  have hu : blockExcessSum 6 univ = 130 := by
    rw [blockExcessSum_univ_eq_touchard, hT6]; simp
  have hnc : blockExcessSum 6 (ncFinset 6) = 132 := by
    rw [blockExcessSum_ncFinset (by decide), hC6]; norm_num
  exact ⟨hu, hnc, by omega⟩

/-- **Polynomial-degree disproof of the `P(6)`-exponent meander formula on `NC(6)`** (proved purely
from standard axioms via monic polynomial degrees `924 ≠ 922`): for every finite bound `M : ℕ`,
there exists `m ≥ max M 2` (`N = m^2 ≥ 4`) such that `det G_{NC(6), N}` does NOT equal
`(√N) ^ (blockExcessSum 6 univ) * ∏ r ∈ Icc 1 6, P_r(√N) ^ d_{6, r}`. -/
theorem exists_sq_det_gram_ncFinset_six_ne_allExcess (M : ℕ) :
    ∃ m : ℕ, max M 2 ≤ m ∧
      (gramMatrixSubfamily ℝ (m ^ 2) (ncFinset 6)).det ≠
        (Real.sqrt (m ^ 2 : ℝ)) ^ (blockExcessSum 6 univ) *
          ∏ r ∈ Icc 1 6, ((chebyshevP ℝ r).eval (Real.sqrt (m ^ 2 : ℝ))) ^ (meanderD 6 r) := by
  have hsum6 : ∑ P ∈ ncFinset 6, #P.parts = 462 := by
    have h2 := two_mul_sum_card_parts_ncFinset (k := 6) (by decide)
    rw [catalan_small_vals.2.2.2.2.2] at h2
    omega
  let P_det : ℝ[X] := (gramPolyMatrix ℝ (ncFinset 6)).det
  have hP_monic : P_det.Monic := (monic_det_gramPolyMatrix (ncFinset 6)).1
  have hP_deg : P_det.natDegree = 462 := by
    rw [natDegree_det_gramPolyMatrix, hsum6]
  let Q1 : ℝ[X] := P_det.comp (X ^ 2)
  have hQ1_deg : Q1.natDegree = 924 := by
    rw [natDegree_comp, hP_deg, natDegree_X_pow]
  have hd6 : meanderD 6 1 = 22 ∧ meanderD 6 2 = 121 ∧ meanderD 6 3 = 100 ∧
      meanderD 6 4 = 43 ∧ meanderD 6 5 = 10 ∧ meanderD 6 6 = 1 := by decide
  let Q2 : ℝ[X] := X ^ 130 * (
    (chebyshevP ℝ 1) ^ 22 * (chebyshevP ℝ 2) ^ 121 * (chebyshevP ℝ 3) ^ 100 *
    (chebyshevP ℝ 4) ^ 43 * (chebyshevP ℝ 5) ^ 10 * (chebyshevP ℝ 6) ^ 1)
  have hQ2_deg : Q2.natDegree = 922 := by
    have hm : ∀ r, (chebyshevP ℝ r).Monic := monic_chebyshevP ℝ
    have hd : ∀ r, (chebyshevP ℝ r).natDegree = r := natDegree_chebyshevP ℝ
    dsimp only [Q2]
    rw [ (monic_X_pow 130).natDegree_mul
          ((((((hm 1).pow 22).mul ((hm 2).pow 121)).mul ((hm 3).pow 100)).mul
            ((hm 4).pow 43)).mul ((hm 5).pow 10) |>.mul ((hm 6).pow 1)),
        natDegree_X_pow,
        ((((((hm 1).pow 22).mul ((hm 2).pow 121)).mul ((hm 3).pow 100)).mul
          ((hm 4).pow 43)).mul ((hm 5).pow 10)).natDegree_mul ((hm 6).pow 1),
        (((((hm 1).pow 22).mul ((hm 2).pow 121)).mul ((hm 3).pow 100)).mul
          ((hm 4).pow 43)).natDegree_mul ((hm 5).pow 10),
        ((((hm 1).pow 22).mul ((hm 2).pow 121)).mul ((hm 3).pow 100)).natDegree_mul
          ((hm 4).pow 43),
        (((hm 1).pow 22).mul ((hm 2).pow 121)).natDegree_mul ((hm 3).pow 100),
        ((hm 1).pow 22).natDegree_mul ((hm 2).pow 121) ]
    simp only [Monic.natDegree_pow (hm _), hd]
  have hQ_ne : Q1 - Q2 ≠ 0 := by
    intro h0
    have heq : Q1 = Q2 := sub_eq_zero.mp h0
    have hdeg := congrArg Polynomial.natDegree heq
    rw [hQ1_deg, hQ2_deg] at hdeg
    omega
  let S_cand : Finset ℕ := Icc (max M 2) (max M 2 + 925)
  have hcard_cand : 925 < #S_cand := by
    dsimp only [S_cand]
    rw [Nat.card_Icc]
    omega
  have hex : ∃ m ∈ S_cand, (Q1 - Q2).eval (m : ℝ) ≠ 0 := by
    by_contra hall0
    push Not at hall0
    have himg : S_cand.image (Nat.cast : ℕ → ℝ) ⊆ (Q1 - Q2).roots.toFinset := by
      intro x hx
      obtain ⟨m, hm, rfl⟩ := mem_image.mp hx
      rw [Multiset.mem_toFinset, mem_roots hQ_ne, IsRoot.def]
      exact hall0 m hm
    have hle1 : #S_cand = #(S_cand.image (Nat.cast : ℕ → ℝ)) :=
      (card_image_of_injective S_cand Nat.cast_injective).symm
    have hle2 : #(S_cand.image (Nat.cast : ℕ → ℝ)) ≤ (Q1 - Q2).roots.card :=
      (card_le_card himg).trans (Multiset.toFinset_card_le _)
    have hle3 : (Q1 - Q2).roots.card ≤ (Q1 - Q2).natDegree := card_roots' (Q1 - Q2)
    have hle4 : (Q1 - Q2).natDegree ≤ 924 := by
      calc (Q1 - Q2).natDegree ≤ max Q1.natDegree Q2.natDegree := natDegree_sub_le Q1 Q2
        _ = 924 := by rw [hQ1_deg, hQ2_deg]; decide
    omega
  obtain ⟨m, hmS, hne0⟩ := hex
  have hm_ge : max M 2 ≤ m := (mem_Icc.mp hmS).1
  refine ⟨m, hm_ge, fun heq ↦ hne0 ?_⟩
  have hsqrt : Real.sqrt ((m : ℝ) ^ 2) = (m : ℝ) := Real.sqrt_sq (by positivity)
  have heval1 : Q1.eval (m : ℝ) = (gramMatrixSubfamily ℝ (m ^ 2) (ncFinset 6)).det := by
    dsimp only [Q1, P_det]
    rw [eval_comp, eval_pow, eval_X]
    have hmap : (evalRingHom ((m : ℝ) ^ 2)).mapMatrix (gramPolyMatrix ℝ (ncFinset 6)) =
        gramMatrixSubfamily ℝ (m ^ 2) (ncFinset 6) := by
      ext P Q
      simp [pow_right_comm _ 2]
    rw [← coe_evalRingHom, ← hmap, RingHom.map_det]
  have heval2 : Q2.eval (m : ℝ) =
      (Real.sqrt (m ^ 2 : ℝ)) ^ (blockExcessSum 6 univ) *
        ∏ r ∈ Icc 1 6, ((chebyshevP ℝ r).eval (Real.sqrt (m ^ 2 : ℝ))) ^ (meanderD 6 r) := by
    have hex6 : blockExcessSum 6 univ = 130 := blockExcessSum_univ_six_ne_ncFinset_six.1
    have hIcc6 : (Icc 1 6 : Finset ℕ) = {1, 2, 3, 4, 5, 6} := by decide
    rw [hsqrt, hex6, hIcc6,
      prod_insert (by decide), prod_insert (by decide), prod_insert (by decide),
      prod_insert (by decide), prod_insert (by decide), prod_singleton,
      hd6.1, hd6.2.1, hd6.2.2.1, hd6.2.2.2.1, hd6.2.2.2.2.1, hd6.2.2.2.2.2]
    dsimp only [Q2]
    simp only [eval_mul, eval_pow, eval_X]
    norm_cast
    ring
  rw [eval_sub, heval1, heval2, heq, sub_self]


end KrewerasAndTouchard

section ClassicalAndFreeMeanderDeterminants

/-- Finite set of all Young diagrams of cell count `m`, formed via `YoungDiagram.ofPartition`. -/
def youngDiagramsOfSize (m : ℕ) : Finset YoungDiagram :=
  (univ : Finset m.Partition).map ⟨YoungDiagram.ofPartition, YoungDiagram.ofPartition_injective⟩

@[simp, grind =]
theorem mem_youngDiagramsOfSize_iff {m : ℕ} {μ : YoungDiagram} :
    μ ∈ youngDiagramsOfSize m ↔ μ.card = m := by
  simp only [youngDiagramsOfSize, mem_map, mem_univ, Function.Embedding.coeFn_mk, true_and]
  exact ⟨fun ⟨lam, h⟩ ↦ h ▸ YoungDiagram.card_ofPartition lam,
    fun h ↦ ⟨μ.toPartition h, YoungDiagram.ofPartition_toPartition h⟩⟩

/-- Orthogonal Young-diagram content product `∏_{(r, c) ∈ μ} (x + 2c - r)` (in `0`-based cell
coordinates `(r, c) ∈ μ.cells`, equal to `∏_{(i, j) ∈ μ} (x + 2j - i - 1)` in `1`-based row/column
coordinates). -/
def orthogonalContent (R : Type*) [CommRing R] (x : R) (μ : YoungDiagram) : R :=
  ∏ c ∈ μ.cells, (x + 2 * (c.2 : R) - (c.1 : R))

/-- Row-doubled Young diagram `2μ` whose cells `(r, j)` satisfy `(r, j / 2) ∈ μ`. -/
def twoMulYoungDiagram (μ : YoungDiagram) : YoungDiagram where
  cells := μ.cells.biUnion fun c ↦ {(c.1, 2 * c.2), (c.1, 2 * c.2 + 1)}
  isLowerSet := by
    have hmem : ∀ x : ℕ × ℕ,
        (x ∈ μ.cells.biUnion fun c ↦ {(c.1, 2 * c.2), (c.1, 2 * c.2 + 1)}) ↔
          (x.1, x.2 / 2) ∈ μ := fun ⟨r, j⟩ ↦ by
      simp only [mem_biUnion, mem_insert, mem_singleton, YoungDiagram.mem_cells]
      refine ⟨?_, fun h ↦ ⟨(r, j / 2), h, ?_⟩⟩
      · rintro ⟨⟨r', c'⟩, hc', ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
        · simpa [Nat.mul_div_right c' (by decide : 0 < 2)] using hc'
        · have hdiv : (2 * c' + 1) / 2 = c' := by omega
          simpa [hdiv] using hc'
      · have hmod : j = 2 * (j / 2) ∨ j = 2 * (j / 2) + 1 := by omega
        rcases hmod with hj0 | hj1
        · exact Or.inl (Prod.ext rfl hj0)
        · exact Or.inr (Prod.ext rfl hj1)
    rintro ⟨r₂, j₂⟩ ⟨r₁, j₁⟩ ⟨hr : r₁ ≤ r₂, hj : j₁ ≤ j₂⟩ hcell
    rw [mem_coe, hmem] at hcell ⊢
    exact μ.up_left_mem hr (Nat.div_le_div_right hj) hcell

/-- **Hanlon–Wales pair-partition Gram determinant theorem** (Hanlon–Wales, *J. Algebra* 121
(1989), 409–445; Banica–Curran, *J. Math. Phys.* 51 (2010), 093502, Theorem 3.2): on `P_2(2l)`,
`det G_{P_2(2l), N} = ∏_{|μ| = l} f_N(μ) ^ (f^{2μ})` in `ℤ`. -/
theorem hanlonWales_det_gramMatrix_pairing (l N : ℕ) :
    (gramMatrixSubfamily ℤ N (pairingFinset (2 * l))).det =
      ∏ μ ∈ youngDiagramsOfSize l,
        (orthogonalContent ℤ (N : ℤ) μ) ^ (TauCeti.standardCount (twoMulYoungDiagram μ)) := by
  rw [det_gramMatrixSubfamily_pairingFinset_even_int l N, youngDiagramsOfSize, prod_map]
  refine prod_congr rfl fun μ _ ↦ ?_
  have hdiag :
      YoungDiagram.ofPartition (doubleRowPartition μ) =
        twoMulYoungDiagram (YoungDiagram.ofPartition μ) :=
    YoungDiagram.ext (cells_ofPartition_doubleRowPartition μ)
  rw [hdiag, orthogonalContent]
  rfl

/-- **Orthogonal group (`O_N`) Gram determinant over any commutative ring `R`**: on
`pairingFinset k` ($\mathcal{P}_2(k)$), `det G = ∏_{|μ| = k / 2} f_N(μ) ^ (f^{2μ})` when `k` is
even, and `1` when `k` is odd. -/
theorem det_gramMatrixSubfamily_pairingFinset {R : Type*} [CommRing R] (k N : ℕ) :
    (gramMatrixSubfamily R N (pairingFinset k)).det =
      if Even k then
        ∏ μ ∈ youngDiagramsOfSize (k / 2),
          (orthogonalContent R (N : R) μ) ^ (TauCeti.standardCount (twoMulYoungDiagram μ))
      else 1 := by
  by_cases hk : Even k
  · simp only [hk, ↓reduceIte]
    obtain ⟨l, rfl⟩ := even_iff_exists_two_mul.mp hk
    rw [Nat.mul_div_cancel_left l (by decide)]
    have hmap : (Int.castRingHom R).mapMatrix (gramMatrixSubfamily ℤ N (pairingFinset (2 * l))) =
        gramMatrixSubfamily R N (pairingFinset (2 * l)) := by
      ext P Q; simp
    rw [← hmap, ← RingHom.map_det, hanlonWales_det_gramMatrix_pairing]
    simp only [eq_intCast, Int.cast_prod, Int.cast_pow, orthogonalContent, Int.cast_sub,
      Int.cast_add, Int.cast_mul, Int.cast_ofNat, Int.cast_natCast]
  · simp only [hk, ↓reduceIte]
    have hemp : pairingFinset k = ∅ := eq_empty_of_forall_notMem fun P hP ↦
      not_isPairing_of_not_even (by simpa using hk) (mem_pairingFinset_iff.mp hP)
    rw [hemp]
    exact Matrix.det_isEmpty

/-- **Bistochastic group (`B_N`) Gram determinant over any commutative ring `R`**: on
`pairOrSingletonFinset k` ($\mathcal{P}_{12}(k)$), with `a_k = ∑ P ∈ P_12(k), (2 * #P.parts - k)`,
`det G_{P_12(k), N} = N ^ a_k * ∏ m ∈ range (k / 2 + 1), ∏_{|μ| = m} f_{N - 1}(μ) ^ (C(k, 2m) *
f^{2μ})`. -/
theorem det_gramMatrixSubfamily_pairOrSingletonFinset {R : Type*} [CommRing R] (k N : ℕ) :
    (gramMatrixSubfamily R N (pairOrSingletonFinset k)).det =
      ((N : R) ^ (∑ P ∈ pairOrSingletonFinset k, (2 * #P.parts - k))) *
        ∏ m ∈ range (k / 2 + 1),
          ∏ μ ∈ youngDiagramsOfSize m,
            (orthogonalContent R ((N : R) - 1) μ) ^
              (k.choose (2 * m) * TauCeti.standardCount (twoMulYoungDiagram μ)) := by
  cases N with
  | zero =>
    by_cases hk0 : k = 0
    · subst hk0
      have huniv0 : pairOrSingletonFinset 0 = {⊥} := by
        ext P
        have hsub : P = ⊥ := by
          ext B; refine ⟨fun hB ↦ ?_, fun hB ↦ ?_⟩
          · obtain ⟨x, _⟩ := P.nonempty_of_mem_parts hB; exact Fin.elim0 x
          · obtain ⟨x, _⟩ := (⊥ : Finpartition _).nonempty_of_mem_parts hB; exact Fin.elim0 x
        subst hsub
        simp [mem_pairOrSingletonFinset_iff,
          show (⊥ : Finpartition (univ : Finset (Fin 0))).parts = ∅ from by ext; simp]
      have hemp0 : (⊥ : Finpartition (univ : Finset (Fin 0))).parts = ∅ := by ext; simp
      have hyd0 : youngDiagramsOfSize 0 = {⊥} := by
        ext μ; rw [mem_youngDiagramsOfSize_iff, mem_singleton]
        exact ⟨fun h ↦ YoungDiagram.ext (card_eq_zero.mp h), fun h ↦ h ▸ rfl⟩
      rw [huniv0]
      let _ : Unique ({⊥} : Finset (Finpartition (univ : Finset (Fin 0)))) :=
        ⟨⟨⟨⊥, mem_singleton_self ⊥⟩⟩, fun x ↦ Subtype.ext (mem_singleton.mp x.2)⟩
      rw [Matrix.det_unique]
      let P0 : Finpartition (univ : Finset (Fin 0)) :=
        (default : ({⊥} : Finset (Finpartition (univ : Finset (Fin 0))))).1
      have hemp_def : (P0 ⊔ P0).parts = ∅ := by
        ext B; refine ⟨fun hB ↦ ?_, fun hB ↦ False.elim (notMem_empty B hB)⟩
        obtain ⟨x, _⟩ := (P0 ⊔ P0).nonempty_of_mem_parts hB
        exact Fin.elim0 x
      rw [gramMatrixSubfamily_apply, hemp_def, card_empty, pow_zero]
      simp [hemp0, hyd0, orthogonalContent]
    · have hbot_mem : (⊥ : Finpartition (univ : Finset (Fin k))) ∈ pairOrSingletonFinset k := by
        rw [mem_pairOrSingletonFinset_iff]
        intro B hB; obtain ⟨_, _, rfl⟩ := mem_bot_iff.mp hB; simp
      have hcard_bot : #(⊥ : Finpartition (univ : Finset (Fin k))).parts = k := by
        rw [card_bot, card_univ, Fintype.card_fin]
      have hak_pos : 0 < ∑ P ∈ pairOrSingletonFinset k, (2 * #P.parts - k) := by
        rw [← add_sum_erase _ _ hbot_mem, hcard_bot]
        omega
      have hdet0 : (gramMatrixSubfamily R 0 (pairOrSingletonFinset k)).det = 0 := by
        refine Matrix.det_eq_zero_of_row_eq_zero ⟨⊥, hbot_mem⟩ fun Q ↦ ?_
        simp only [gramMatrixSubfamily_apply, Nat.cast_zero]
        have hpos_q : 0 < #(⊥ ⊔ Q.1).parts := by
          rw [bot_sup_eq]
          have hne_u : (univ : Finset (Fin k)).Nonempty :=
            univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp (Nat.pos_of_ne_zero hk0))
          exact (Q.1.parts_nonempty hne_u.ne_empty).card_pos
        exact zero_pow hpos_q.ne'
      rw [hdet0, Nat.cast_zero, zero_pow hak_pos.ne', zero_mul]
  | succ m =>
    rw [det_gramMatrixSubfamily_pairOrSingleton_succ k m]
    have hsub1 : ((m + 1 : ℕ) : R) - 1 = (m : R) := by push_cast; ring
    have hcast1 : ((m + 1 : ℕ) : R) = (m + 1 : R) := by push_cast; rfl
    rw [hsub1, hcast1]
    congr 1
    have hrng : range (k / 2 + 1) = insert 0 (Icc 1 (k / 2)) := by
      ext l; simp only [mem_range, mem_insert, mem_Icc]; omega
    rw [hrng, prod_insert (by simp)]
    have hm0 : ∏ μ ∈ youngDiagramsOfSize 0,
        (orthogonalContent R (m : R) μ) ^
          (k.choose 0 * TauCeti.standardCount (twoMulYoungDiagram μ)) = 1 := by
      refine prod_eq_one fun μ hμ ↦ ?_
      have hc0 : μ.cells = ∅ := card_eq_zero.mp (mem_youngDiagramsOfSize_iff.mp hμ)
      simp [orthogonalContent, hc0]
    rw [Nat.mul_zero, hm0, one_mul]
    refine prod_congr rfl fun l _ ↦ ?_
    rw [det_gramMatrixSubfamily_pairingFinset (2 * l) m]
    simp only [even_two_mul, ↓reduceIte]
    rw [Nat.mul_div_cancel_left l (by decide), ← prod_pow]
    refine prod_congr rfl fun μ _ ↦ ?_
    rw [← pow_mul, mul_comm (TauCeti.standardCount _)]

private lemma meanderChebyshev_eq_chebyshevP (R : Type*) [CommRing R] :
    ∀ r : ℕ, meanderChebyshev R r = chebyshevP R r
  | 0 => by rw [meanderChebyshev_zero, chebyshevP_zero]
  | 1 => by rw [meanderChebyshev_one, chebyshevP_one]
  | r + 2 => by
    rw [meanderChebyshev_add_two, chebyshevP_add_two, meanderChebyshev_eq_chebyshevP R (r + 1),
      meanderChebyshev_eq_chebyshevP R r]

private lemma det_cancel_chebyshev_shift {m : ℕ} (D : ℤ[X]) (f : ℕ → ℕ) (d : ℕ → ℤ)
    (hd : ∀ r ∈ Icc 1 m, d r = (f r : ℤ) - (f (r + 1) : ℤ))
    (hf_gt : f (m + 1) = 0)
    (h : D * ∏ r ∈ Icc 1 m, (chebyshevP ℤ (r - 1)) ^ f r =
      ∏ r ∈ Icc 1 m, (chebyshevP ℤ r) ^ f r) :
    D * ∏ r ∈ Icc 1 m, (chebyshevP ℤ r) ^ (-d r).toNat =
      ∏ r ∈ Icc 1 m, (chebyshevP ℤ r) ^ (d r).toNat := by
  have hshift :
      ∏ r ∈ Icc 1 m, (chebyshevP ℤ (r - 1)) ^ f r =
        ∏ r ∈ Icc 1 m, (chebyshevP ℤ r) ^ f (r + 1) := by
    cases m with
    | zero => simp
    | succ m =>
      have hL : Icc 1 (m + 1) = insert 1 (Icc 2 (m + 1)) := by
        ext r; simp only [mem_Icc, mem_insert]; omega
      have hR : Icc 1 (m + 1) = insert (m + 1) (Icc 1 m) := by
        ext r; simp only [mem_Icc, mem_insert]; omega
      conv_lhs => rw [hL]
      conv_rhs => rw [hR]
      rw [prod_insert (by simp only [mem_Icc]; omega), Nat.sub_self, chebyshevP_zero, one_pow,
        one_mul, prod_insert (by simp only [mem_Icc]; omega), hf_gt, pow_zero, one_mul]
      refine prod_nbij (fun r ↦ r - 1) ?_ ?_ ?_ ?_
      · intro r hr; simp only [mem_Icc] at hr ⊢; omega
      · intro r₁ hr₁ r₂ hr₂ hEq; simp only [mem_coe, mem_Icc] at hr₁ hr₂; dsimp only at hEq; omega
      · intro r hr; simp only [mem_coe, mem_Icc] at hr
        exact ⟨r + 1, mem_coe.mpr (mem_Icc.mpr ⟨by omega, by omega⟩), by dsimp only; omega⟩
      · intro r hr; simp only [mem_Icc] at hr
        rw [show r - 1 + 1 = r by omega]
  rw [hshift] at h
  let g : ℕ → ℕ := fun r ↦ min (f r) (f (r + 1))
  have hLHS : ∏ r ∈ Icc 1 m, (chebyshevP ℤ r) ^ f (r + 1) =
      (∏ r ∈ Icc 1 m, (chebyshevP ℤ r) ^ (-d r).toNat) *
        ∏ r ∈ Icc 1 m, (chebyshevP ℤ r) ^ g r := by
    rw [← prod_mul_distrib]
    refine prod_congr rfl fun r hr ↦ ?_
    have hdr := hd r hr
    rw [← pow_add]
    congr 1; dsimp only [g]; omega
  have hRHS : ∏ r ∈ Icc 1 m, (chebyshevP ℤ r) ^ f r =
      (∏ r ∈ Icc 1 m, (chebyshevP ℤ r) ^ (d r).toNat) *
        ∏ r ∈ Icc 1 m, (chebyshevP ℤ r) ^ g r := by
    rw [← prod_mul_distrib]
    refine prod_congr rfl fun r hr ↦ ?_
    have hdr := hd r hr
    rw [← pow_add]
    congr 1; dsimp only [g]; omega
  rw [hLHS, hRHS, ← mul_assoc] at h
  have hC_ne : (∏ r ∈ Icc 1 m, (chebyshevP ℤ r) ^ g r) ≠ 0 :=
    prod_ne_zero_iff.mpr fun r _ ↦ pow_ne_zero _ (monic_chebyshevP ℤ r).ne_zero
  exact mul_right_cancel₀ hC_ne h

private lemma det_gramPolyMatrix_comp_sq_of_fattening {k n : ℕ}
    (D : Finset (Finpartition (univ : Finset (Fin k))))
    {α : Type*} [DecidableEq α] (col : Fin n → α)
    (e : {P : Finpartition (univ : Finset (Fin k)) // P ∈ D} ≃ ColoredHalfDiagram col [])
    (hcard : ∀ P Q : {P : Finpartition (univ : Finset (Fin k)) // P ∈ D},
      #((e P).toFinpartition ⊔ (e Q).toFinpartition).parts + #P.1.parts + #Q.1.parts =
        k + 2 * #(P.1 ⊔ Q.1).parts) :
    (X : ℤ[X]) ^ (-blockExcessSum k D).toNat * ((gramPolyMatrix ℤ D).det.comp (X ^ 2)) =
      (X : ℤ[X]) ^ (blockExcessSum k D).toNat *
        (coloredGramMatrix ℤ[X] Polynomial.X col []).det := by
  let dVec : {P // P ∈ D} → ℤ[X] := fun P ↦ (X : ℤ[X]) ^ #P.1.parts
  have hmat :
      Matrix.diagonal dVec *
          Matrix.reindex e.symm e.symm (coloredGramMatrix ℤ[X] Polynomial.X col []) *
          Matrix.diagonal dVec =
        ((X : ℤ[X]) ^ k) • (gramPolyMatrix ℤ D).map (fun p ↦ p.comp (X ^ 2)) := by
    refine Matrix.ext fun P Q ↦ ?_
    simp only [Matrix.mul_apply, Matrix.diagonal_apply, ite_mul, zero_mul, mul_ite, mul_zero,
      sum_ite_eq, sum_ite_eq', mem_univ, ↓reduceIte, Matrix.reindex_apply, Matrix.submatrix_apply,
      Equiv.symm_symm, coloredGramMatrix_apply, coloredCellInner_nil,
      coloredHalfDiagramNilEquiv_apply_val, Matrix.smul_apply, Matrix.map_apply,
      gramPolyMatrix_apply, smul_eq_mul, dVec, Polynomial.pow_comp, Polynomial.X_comp]
    rw [← pow_add, ← pow_add, ← pow_mul, ← pow_add]
    have hc := hcard P Q
    congr 1; omega
  have hdet := congrArg Matrix.det hmat
  have hcomp_det :
      ((gramPolyMatrix ℤ D).map (fun p ↦ p.comp (X ^ 2))).det =
        (gramPolyMatrix ℤ D).det.comp (X ^ 2) := by
    have h1 : (gramPolyMatrix ℤ D).map (fun p ↦ p.comp (X ^ 2)) =
        (Polynomial.compRingHom (X ^ 2 : ℤ[X])).mapMatrix (gramPolyMatrix ℤ D) := by
      ext P Q; rfl
    rw [h1, ← RingHom.map_det]
    rfl
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal, Matrix.det_reindex_self,
    Matrix.det_smul, hcomp_det, Fintype.card_coe, ← pow_mul] at hdet
  have hprod_d : ∏ P : {P // P ∈ D}, dVec P = (X : ℤ[X]) ^ (∑ P ∈ D, #P.parts) := by
    dsimp only [dVec]
    rw [Finset.prod_pow_eq_pow_sum, Finset.sum_coe_sort D (fun P ↦ #P.parts)]
  rw [hprod_d] at hdet
  have hdet' :
      (X : ℤ[X]) ^ (2 * ∑ P ∈ D, #P.parts) * (coloredGramMatrix ℤ[X] Polynomial.X col []).det =
        (X : ℤ[X]) ^ (k * #D) * ((gramPolyMatrix ℤ D).det.comp (X ^ 2)) := by
    linear_combination hdet + (by rw [two_mul, pow_add]; ring :
      (X : ℤ[X]) ^ (2 * ∑ P ∈ D, #P.parts) * (coloredGramMatrix ℤ[X] Polynomial.X col []).det -
        (X : ℤ[X]) ^ (∑ P ∈ D, #P.parts) * (coloredGramMatrix ℤ[X] Polynomial.X col []).det *
          (X : ℤ[X]) ^ (∑ P ∈ D, #P.parts) = 0)
  let S : ℕ := ∑ P ∈ D, #P.parts
  have hex : blockExcessSum k D = (2 * S : ℕ) - (k * #D : ℕ) := by
    rw [blockExcessSum_def, sum_sub_distrib, ← mul_sum, sum_const, nsmul_eq_mul]
    simp only [S, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sum]
    ring
  let m : ℕ := min (2 * S) (k * #D)
  have h1 : 2 * S = m + (blockExcessSum k D).toNat := by dsimp only [m]; omega
  have h2 : k * #D = m + (-blockExcessSum k D).toNat := by dsimp only [m]; omega
  change (X : ℤ[X]) ^ (2 * S) * _ = (X : ℤ[X]) ^ (k * #D) * _ at hdet'
  rw [h1, h2, pow_add, pow_add, mul_assoc, mul_assoc] at hdet'
  have hX_ne : (X : ℤ[X]) ^ m ≠ 0 := pow_ne_zero m Polynomial.X_ne_zero
  exact (mul_left_cancel₀ hX_ne hdet').symm

/-- **Di Francesco's noncrossing pairing meander determinant identity in `ℤ[X]`** (Di Francesco,
*Comm. Math. Phys.* 191 (1998), 543–583, Theorem 1). -/
theorem diFrancesco_det_gramPoly_ncPairing (s : ℕ) :
    (gramPolyMatrix ℤ (ncPairingFinset (2 * s))).det *
        ∏ r ∈ Icc 1 s, (chebyshevP ℤ r) ^ (-meanderD s r).toNat =
      ∏ r ∈ Icc 1 s, (chebyshevP ℤ r) ^ (meanderD s r).toNat := by
  let col : Fin (2 * s) → Unit := fun _ ↦ ()
  let e : ColoredHalfDiagram col [] ≃
      {P : Finpartition (univ : Finset (Fin (2 * s))) // P ∈ ncPairingFinset (2 * s)} :=
    (coloredHalfDiagramNilEquiv col).trans
      { toFun := fun P ↦ ⟨P.1, P.2.1⟩
        invFun := fun P ↦ ⟨P.1, P.2, fun _ _ _ _ _ _ ↦ rfl⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
  have hdet_eq :
      (gramPolyMatrix ℤ (ncPairingFinset (2 * s))).det =
        (coloredGramMatrix ℤ[X] Polynomial.X col []).det := by
    rw [← Matrix.det_reindex_self e]
    congr 1; ext P Q
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, coloredGramMatrix_apply,
      coloredCellInner_nil, gramPolyMatrix_apply]
    have hP : (coloredHalfDiagramNilEquiv col (e.symm P)).1 = P.1 := by simp [e]
    have hQ : (coloredHalfDiagramNilEquiv col (e.symm Q)).1 = Q.1 := by simp [e]
    rw [hP, hQ]
  have huniv := det_coloredGramMatrix_mul_prod_meanderChebyshev col []
  rw [← hdet_eq] at huniv
  simp_rw [meanderChebyshev_eq_chebyshevP] at huniv
  let f : ℕ → ℕ := fun r ↦ coloredWalkDownSteps col [] r
  have hf_eq : ∀ r : ℕ, 1 ≤ r → (f r : ℤ) = meanderF s r := fun r hr ↦ by
    simpa [f, col, meanderF] using coloredWalkDownSteps_unit s r hr
  have hf_zero : ∀ r : ℕ, s < r → f r = 0 := fun r hr ↦ by
    have h1 := hf_eq r (by omega)
    have h2 : meanderF s r = 0 := by
      unfold meanderF; simp [show ¬r ≤ s by omega, show ¬r + 1 ≤ s by omega]
    omega
  have hshrink : ∀ g : ℕ → ℤ[X],
      ∏ r ∈ Icc 1 (2 * s), g r ^ f r = ∏ r ∈ Icc 1 s, g r ^ f r := fun g ↦
    (prod_subset (Icc_subset_Icc_right (by omega : s ≤ 2 * s)) fun r hr hnot ↦ by
      have hgt : s < r := by simp only [mem_Icc] at hr hnot; omega
      rw [hf_zero r hgt, pow_zero]).symm
  rw [hshrink (fun r ↦ chebyshevP ℤ (r - 1)), hshrink (fun r ↦ chebyshevP ℤ r)] at huniv
  refine det_cancel_chebyshev_shift _ f (meanderD s) ?_ (hf_zero (s + 1) (by omega)) huniv
  intro r hr
  have hr1 : 1 ≤ r := (mem_Icc.mp hr).1
  rw [meanderD, ← hf_eq r hr1, ← hf_eq (r + 1) (by omega)]

/-- **Di Francesco's noncrossing partition meander determinant identity in `ℤ[X]`** (Di Francesco,
*Comm. Math. Phys.* 191 (1998), 543–583, Theorem 2; Banica–Curran, *J. Math. Phys.* 51 (2010),
093502, Theorem 4.2). -/
theorem diFrancesco_det_gramPoly_nc (k : ℕ) :
    ((gramPolyMatrix ℤ (ncFinset k)).det.comp (X ^ 2)) *
        ∏ r ∈ Icc 1 k, (chebyshevP ℤ r) ^ (-meanderD k r).toNat =
      X ^ (blockExcessSum k (ncFinset k)).toNat *
        ∏ r ∈ Icc 1 k, (chebyshevP ℤ r) ^ (meanderD k r).toNat := by
  let col : Fin (2 * k) → Unit := fun _ ↦ ()
  let e1 : {P : Finpartition (univ : Finset (Fin k)) // P ∈ ncFinset k} ≃
      TauCeti.NoncrossingPartition (univ : Finset (Fin k)) :=
    { toFun := fun P ↦ ⟨P.1, mem_ncFinset_iff.mp P.2⟩
      invFun := fun π ↦ ⟨π.1, mem_ncFinset_iff.mpr π.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  let e2 : {P : Finpartition (univ : Finset (Fin (2 * k))) // P.IsNoncrossing ∧ P.IsPairing} ≃
      ColoredHalfDiagram col [] :=
    { toFun := fun D ↦ (coloredHalfDiagramNilEquiv col).symm
        ⟨D.1, mem_ncPairingFinset_iff.mpr D.2, fun _ _ _ _ _ _ ↦ rfl⟩
      invFun := fun H ↦ ⟨(coloredHalfDiagramNilEquiv col H).1,
        mem_ncPairingFinset_iff.mp (coloredHalfDiagramNilEquiv col H).2.1⟩
      left_inv := fun D ↦ by
        apply Subtype.ext
        have h := congrArg Subtype.val ((coloredHalfDiagramNilEquiv col).apply_symm_apply
          ⟨D.1, mem_ncPairingFinset_iff.mpr D.2, fun _ _ _ _ _ _ ↦ rfl⟩)
        exact h
      right_inv := fun H ↦ (coloredHalfDiagramNilEquiv col).symm_apply_apply H }
  let e : {P : Finpartition (univ : Finset (Fin k)) // P ∈ ncFinset k} ≃
      ColoredHalfDiagram col [] := (e1.trans (fatteningEquiv k)).trans e2
  have htoFin : ∀ P, (e P).toFinpartition = (fatteningEquiv k (e1 P)).1 := fun P ↦ by
    rw [← coloredHalfDiagramNilEquiv_apply_val col (e P)]
    exact congrArg Subtype.val ((coloredHalfDiagramNilEquiv col).apply_symm_apply _)
  have hscale := det_gramPolyMatrix_comp_sq_of_fattening (ncFinset k) col e fun P Q ↦ by
    rw [htoFin P, htoFin Q]
    exact card_parts_sup_fatteningEquiv (e1 P) (e1 Q)
  have hak_nonneg : 0 ≤ blockExcessSum k (ncFinset k) := by
    by_cases hk0 : k = 0
    · subst hk0
      rw [blockExcessSum_def]
      exact sum_nonneg fun P _ ↦ by simp
    · rw [blockExcessSum_ncFinset hk0]; positivity
  have hneg0 : (-blockExcessSum k (ncFinset k)).toNat = 0 := by omega
  rw [hneg0, pow_zero, one_mul] at hscale
  let ePair : ColoredHalfDiagram col [] ≃
      {P : Finpartition (univ : Finset (Fin (2 * k))) // P ∈ ncPairingFinset (2 * k)} :=
    (coloredHalfDiagramNilEquiv col).trans
      { toFun := fun P ↦ ⟨P.1, P.2.1⟩
        invFun := fun P ↦ ⟨P.1, P.2, fun _ _ _ _ _ _ ↦ rfl⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
  have hdet_pair :
      (coloredGramMatrix ℤ[X] Polynomial.X col []).det =
        (gramPolyMatrix ℤ (ncPairingFinset (2 * k))).det := by
    rw [← Matrix.det_reindex_self ePair]
    congr 1; ext P Q
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, coloredGramMatrix_apply,
      coloredCellInner_nil, gramPolyMatrix_apply]
    have hP : (coloredHalfDiagramNilEquiv col (ePair.symm P)).1 = P.1 := by simp [ePair]
    have hQ : (coloredHalfDiagramNilEquiv col (ePair.symm Q)).1 = Q.1 := by simp [ePair]
    rw [hP, hQ]
  rw [hscale, hdet_pair, mul_assoc, diFrancesco_det_gramPoly_ncPairing k]

/-- **Di Francesco's Fuss–Catalan noncrossing even partition meander determinant identity in
`ℤ[X]`** (Di Francesco, *Comm. Math. Phys.* 191 (1998), 543–583, Section 4; Banica–Curran,
*J. Math. Phys.* 51 (2010), 093502, Theorem 5.3). -/
theorem diFrancesco_det_gramPoly_ncEven (s : ℕ) :
    X ^ (-blockExcessSum (2 * s) (ncEvenFinset (2 * s))).toNat *
        ((gramPolyMatrix ℤ (ncEvenFinset (2 * s))).det.comp (X ^ 2)) *
        ∏ r ∈ Icc 1 s, (chebyshevP ℤ r) ^ (2 * (-hyperMeanderD s r).toNat) =
      X ^ (blockExcessSum (2 * s) (ncEvenFinset (2 * s))).toNat *
        ∏ r ∈ Icc 1 s, (chebyshevP ℤ r) ^ (2 * (hyperMeanderD s r).toNat) := by
  let e : {P : Finpartition (univ : Finset (Fin (2 * s))) // P ∈ ncEvenFinset (2 * s)} ≃
      ColoredHalfDiagram (abbaColor s) [] :=
    (ncEvenFatteningEquiv s).trans (coloredHalfDiagramNilEquiv (abbaColor s)).symm
  have htoFin : ∀ P, (e P).toFinpartition = (ncEvenFatteningEquiv s P).1 := fun P ↦ by
    rw [← coloredHalfDiagramNilEquiv_apply_val (abbaColor s) (e P)]
    simp [e]
  have hscale := det_gramPolyMatrix_comp_sq_of_fattening (ncEvenFinset (2 * s)) (abbaColor s) e
    fun P Q ↦ by
      rw [htoFin P, htoFin Q]
      exact card_parts_sup_ncEvenFatteningEquiv s P Q
  have huniv := det_coloredGramMatrix_mul_prod_meanderChebyshev (abbaColor s) []
  simp_rw [meanderChebyshev_eq_chebyshevP] at huniv
  let f : ℕ → ℕ := fun r ↦ coloredWalkDownSteps (abbaColor s) [] r
  have hf_eq : ∀ r : ℕ, 1 ≤ r → (f r : ℤ) = 2 * hyperMeanderF s r := fun r hr ↦ by
    simpa [f, hyperMeanderF] using coloredWalkDownSteps_abba s r hr
  have hf_zero : ∀ r : ℕ, s < r → f r = 0 := fun r hr ↦ by
    have h1 := hf_eq r (by omega)
    have h2 : hyperMeanderF s r = 0 := by
      unfold hyperMeanderF; simp [show ¬r ≤ s by omega, show ¬r + 1 ≤ s by omega]
    omega
  have hshrink : ∀ g : ℕ → ℤ[X],
      ∏ r ∈ Icc 1 (4 * s), g r ^ f r = ∏ r ∈ Icc 1 s, g r ^ f r := fun g ↦
    (prod_subset (Icc_subset_Icc_right (by omega : s ≤ 4 * s)) fun r hr hnot ↦ by
      have hgt : s < r := by simp only [mem_Icc] at hr hnot; omega
      rw [hf_zero r hgt, pow_zero]).symm
  rw [hshrink (fun r ↦ chebyshevP ℤ (r - 1)), hshrink (fun r ↦ chebyshevP ℤ r)] at huniv
  have hshift := det_cancel_chebyshev_shift _ f (fun r ↦ 2 * hyperMeanderD s r)
    (fun r hr ↦ by
      have hr1 : 1 ≤ r := (mem_Icc.mp hr).1
      rw [hyperMeanderD, mul_sub, ← hf_eq r hr1, ← hf_eq (r + 1) (by omega)])
    (hf_zero (s + 1) (by omega)) huniv
  have hneg_two : ∀ r, (-(2 * hyperMeanderD s r)).toNat = 2 * (-hyperMeanderD s r).toNat :=
    fun r ↦ by omega
  have hpos_two : ∀ r, (2 * hyperMeanderD s r).toNat = 2 * (hyperMeanderD s r).toNat :=
    fun r ↦ by omega
  simp_rw [hneg_two, hpos_two] at hshift
  rw [hscale, mul_assoc, hshift]

private lemma real_div_natPow_eq_zpow {a : ℝ} (ha : a ≠ 0) (e : ℤ) :
    (a ^ e.toNat) / (a ^ (-e).toNat) = a ^ e := by
  have he : (e.toNat : ℤ) - ((-e).toNat : ℤ) = e := by omega
  rw [← zpow_natCast, ← zpow_natCast, ← zpow_sub₀ ha, he]

private lemma real_div_two_mul_natPow_eq_zpow {a : ℝ} (ha : a ≠ 0) (e : ℤ) :
    (a ^ (2 * e.toNat)) / (a ^ (2 * (-e).toNat)) = a ^ (2 * e) := by
  have he : ((2 * e.toNat : ℕ) : ℤ) - ((2 * (-e).toNat : ℕ) : ℤ) = 2 * e := by omega
  rw [← zpow_natCast, ← zpow_natCast, ← zpow_sub₀ ha, he]

private lemma eval_map_gramPolyMatrix_real {k : ℕ}
    (D : Finset (Finpartition (univ : Finset (Fin k)))) (N : ℕ) :
    ((gramPolyMatrix ℤ D).det.map (Int.castRingHom ℝ)).eval (N : ℝ) =
      (gramMatrixSubfamily ℝ N D).det := by
  have hmap : ((Polynomial.mapRingHom (Int.castRingHom ℝ)).mapMatrix (gramPolyMatrix ℤ D)) =
      gramPolyMatrix ℝ D := by
    ext P Q; simp
  rw [← coe_mapRingHom, RingHom.map_det, hmap]
  have hev : (evalRingHom (N : ℝ)).mapMatrix (gramPolyMatrix ℝ D) =
      gramMatrixSubfamily ℝ N D := by
    ext P Q; simp
  rw [← coe_evalRingHom, RingHom.map_det, hev]

private lemma eval_comp_sq_map_gramPolyMatrix_real {k : ℕ}
    (D : Finset (Finpartition (univ : Finset (Fin k)))) (N : ℕ) :
    (((gramPolyMatrix ℤ D).det.comp (X ^ 2)).map (Int.castRingHom ℝ)).eval
        (Real.sqrt (N : ℝ)) =
      (gramMatrixSubfamily ℝ N D).det := by
  rw [Polynomial.map_comp, Polynomial.map_pow, Polynomial.map_X, eval_comp, eval_pow, eval_X,
    Real.sq_sqrt (Nat.cast_nonneg N), eval_map_gramPolyMatrix_real]

private lemma eval_map_prod_chebyshevP (s : Finset ℕ) (e : ℕ → ℕ) (x : ℝ) :
    ((∏ r ∈ s, (chebyshevP ℤ r) ^ e r).map (Int.castRingHom ℝ)).eval x =
      ∏ r ∈ s, ((chebyshevP ℝ r).eval x) ^ e r := by
  rw [map_prod_finset, eval_prod_finset]
  refine prod_congr rfl fun r _ ↦ ?_
  rw [Polynomial.map_pow, map_chebyshevP, eval_pow]

/-- **Free orthogonal (`O_N^+`) meander determinant in `ℝ`**: for every `k : ℕ` and `N ≥ 2`,
`det G_{NC_2(k), N} = ∏ r ∈ Icc 1 (k / 2), P_r(N) ^ (if Even k then d_{k / 2, r} else 0)`. -/
theorem det_gramMatrixSubfamily_ncPairingFinset (k : ℕ) {N : ℕ} (hN : 2 ≤ N) :
    (gramMatrixSubfamily ℝ N (ncPairingFinset k)).det =
      ∏ r ∈ Icc 1 (k / 2),
        ((chebyshevP ℝ r).eval (N : ℝ)) ^ (if Even k then meanderD (k / 2) r else 0) := by
  have hx : 2 ≤ (N : ℝ) := by exact_mod_cast hN
  by_cases hk : Even k
  · simp only [hk, ↓reduceIte]
    obtain ⟨s, rfl⟩ := even_iff_exists_two_mul.mp hk
    rw [Nat.mul_div_cancel_left s (by decide)]
    have hpoly := congrArg (fun p : ℤ[X] ↦ (p.map (Int.castRingHom ℝ)).eval (N : ℝ))
      (diFrancesco_det_gramPoly_ncPairing s)
    rw [Polynomial.map_mul, eval_mul, eval_map_gramPolyMatrix_real,
      eval_map_prod_chebyshevP, eval_map_prod_chebyshevP] at hpoly
    have hden_ne : (∏ r ∈ Icc 1 s, ((chebyshevP ℝ r).eval (N : ℝ)) ^ (-meanderD s r).toNat) ≠ 0 :=
      prod_ne_zero_iff.mpr fun r _ ↦ pow_ne_zero _ (eval_chebyshevP_pos hx r).ne'
    rw [(eq_div_iff hden_ne).mpr hpoly, ← prod_div_distrib]
    exact prod_congr rfl fun r _ ↦ real_div_natPow_eq_zpow (eval_chebyshevP_pos hx r).ne' _
  · simp only [hk, ↓reduceIte, zpow_zero, prod_const_one]
    have hemp : ncPairingFinset k = ∅ := eq_empty_of_forall_notMem fun P hP ↦
      not_isPairing_of_not_even (by simpa using hk) (mem_ncPairingFinset_iff.mp hP).2
    rw [hemp]
    exact Matrix.det_isEmpty

/-- **Free symmetric (`S_N^+`) meander determinant in `ℝ`**: for every `k : ℕ` and `N ≥ 4`,
`det G_{NC(k), N} = (√N) ^ a_k(NC(k)) * ∏ r ∈ Icc 1 k, P_r(√N) ^ d_{k, r}`
(establishing the sharp repair of the `P(k)`-vs-`NC(k)` exponent!). -/
theorem det_gramMatrixSubfamily_ncFinset (k : ℕ) {N : ℕ} (hN : 4 ≤ N) :
    (gramMatrixSubfamily ℝ N (ncFinset k)).det =
      (Real.sqrt (N : ℝ)) ^ (blockExcessSum k (ncFinset k)) *
        ∏ r ∈ Icc 1 k, ((chebyshevP ℝ r).eval (Real.sqrt (N : ℝ))) ^ (meanderD k r) := by
  have hx : 2 ≤ Real.sqrt (N : ℝ) := by
    have h4 : (2 : ℝ) = Real.sqrt 4 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [h4]
    exact Real.sqrt_le_sqrt (by exact_mod_cast hN)
  have hak_nonneg : 0 ≤ blockExcessSum k (ncFinset k) := by
    by_cases hk0 : k = 0
    · subst hk0
      rw [blockExcessSum_def]
      refine sum_nonneg fun P _ ↦ ?_
      simp
    · rw [blockExcessSum_ncFinset hk0]
      positivity
  have hpoly := congrArg
    (fun p : ℤ[X] ↦ (p.map (Int.castRingHom ℝ)).eval (Real.sqrt (N : ℝ)))
    (diFrancesco_det_gramPoly_nc k)
  rw [Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X,
    eval_mul, eval_mul, eval_pow, eval_X, eval_comp_sq_map_gramPolyMatrix_real,
    eval_map_prod_chebyshevP, eval_map_prod_chebyshevP] at hpoly
  have hden_ne :
      (∏ r ∈ Icc 1 k, ((chebyshevP ℝ r).eval (Real.sqrt (N : ℝ))) ^ (-meanderD k r).toNat) ≠ 0 :=
    prod_ne_zero_iff.mpr fun r _ ↦ pow_ne_zero _ (eval_chebyshevP_pos hx r).ne'
  rw [(eq_div_iff hden_ne).mpr hpoly, mul_div_assoc, ← prod_div_distrib]
  congr 1
  · rw [← zpow_natCast, Int.toNat_of_nonneg hak_nonneg]
  · exact prod_congr rfl fun r _ ↦ real_div_natPow_eq_zpow (eval_chebyshevP_pos hx r).ne' _

/-- **Free bistochastic (`B_N^+`) meander determinant in `ℝ`**: for every `k : ℕ` and `N ≥ 3`,
`det G_{NC_12(k), N}` equals
`N ^ a_k(NC_12(k)) * ∏ r ∈ Icc 1 (k / 2), P_r(N - 1) ^ (∑ l, C(k, 2l) * d_{l, r})`. -/
theorem det_gramMatrixSubfamily_ncPairOrSingletonFinset (k : ℕ) {N : ℕ} (hN : 3 ≤ N) :
    (gramMatrixSubfamily ℝ N (ncPairOrSingletonFinset k)).det =
      ((N : ℝ) ^ (blockExcessSum k (ncPairOrSingletonFinset k))) *
        ∏ r ∈ Icc 1 (k / 2),
          ((chebyshevP ℝ r).eval ((N : ℝ) - 1)) ^
            (∑ l ∈ Icc 1 (k / 2), (k.choose (2 * l) : ℤ) * meanderD l r) := by
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, N = m + 1 := ⟨N - 1, by omega⟩
  have hm2 : 2 ≤ m := by omega
  have hxm : 2 ≤ (m : ℝ) := by exact_mod_cast hm2
  rw [det_gramMatrixSubfamily_ncPairOrSingleton_succ k m]
  have hsub : ((m + 1 : ℕ) : ℝ) - 1 = (m : ℝ) := by push_cast; ring
  have hcast : ((m + 1 : ℕ) : ℝ) = (m + 1 : ℝ) := by push_cast; rfl
  rw [hsub, hcast]
  congr 1
  · have hex_eq : ((∑ P ∈ ncPairOrSingletonFinset k, (2 * #P.parts - k) : ℕ) : ℤ) =
        blockExcessSum k (ncPairOrSingletonFinset k) := by
      rw [blockExcessSum_def, Nat.cast_sum]
      refine sum_congr rfl fun P hP ↦ ?_
      have hle := le_two_mul_card_parts_of_mem_pairOrSingletonFinset
        (mem_pairOrSingletonFinset_iff.mpr (mem_ncPairOrSingletonFinset_iff.mp hP).2)
      omega
    rw [← hex_eq, zpow_natCast]
  · have hl_eq : ∀ l ∈ Icc 1 (k / 2),
        ((gramMatrixSubfamily ℝ m (ncPairingFinset (2 * l))).det) ^ (k.choose (2 * l)) =
          ∏ r ∈ Icc 1 (k / 2),
            ((chebyshevP ℝ r).eval (m : ℝ)) ^ ((k.choose (2 * l) : ℤ) * meanderD l r) := by
      intro l hl
      obtain ⟨hl1, hlk⟩ := mem_Icc.mp hl
      rw [det_gramMatrixSubfamily_ncPairingFinset (2 * l) hm2]
      simp only [even_two_mul, ↓reduceIte, Nat.mul_div_cancel_left l (by decide : 0 < 2)]
      have hext : (∏ r ∈ Icc 1 l, ((chebyshevP ℝ r).eval (m : ℝ)) ^ meanderD l r) =
          ∏ r ∈ Icc 1 (k / 2), ((chebyshevP ℝ r).eval (m : ℝ)) ^ meanderD l r := by
        refine prod_subset (Icc_subset_Icc_right hlk) fun r hr hnot ↦ ?_
        obtain ⟨hr1, _⟩ := mem_Icc.mp hr
        have hgt : l < r := by rw [mem_Icc] at hnot; omega
        have hd0 : meanderD l r = 0 := by
          unfold meanderD meanderF
          have h1 : ¬ r ≤ l := by omega
          have h2 : ¬ r + 1 ≤ l := by omega
          have h3 : ¬ r + 1 + 1 ≤ l := by omega
          simp [h1, h2, h3]
        rw [hd0, zpow_zero]
      rw [hext, ← zpow_natCast, ← prod_zpow]
      refine prod_congr rfl fun r _ ↦ ?_
      rw [← zpow_mul, mul_comm (meanderD l r)]
    rw [prod_congr rfl hl_eq, prod_comm]
    refine prod_congr rfl fun r _ ↦ ?_
    have ha_ne : (chebyshevP ℝ r).eval (m : ℝ) ≠ 0 := (eval_chebyshevP_pos hxm r).ne'
    induction (Icc 1 (k / 2)) using Finset.cons_induction with
    | empty => simp
    | cons l₀ s hl₀ ih =>
      rw [prod_cons, sum_cons, zpow_add₀ ha_ne, ih]

/-- **Free hyperoctahedral (`H_N^+`) meander determinant in `ℝ`**: for every `k : ℕ` and `N ≥ 4`,
`det G_{NC_even(k), N}` factors over `r ∈ Icc 1 (k / 2)` as
`(√N) ^ a_k(NC_even(k)) * ∏ r, P_r(√N) ^ (if Even k then 2 * d'_{k/2, r} else 0)`. -/
theorem det_gramMatrixSubfamily_ncEvenFinset (k : ℕ) {N : ℕ} (hN : 4 ≤ N) :
    (gramMatrixSubfamily ℝ N (ncEvenFinset k)).det =
      (Real.sqrt (N : ℝ)) ^ (blockExcessSum k (ncEvenFinset k)) *
        ∏ r ∈ Icc 1 (k / 2),
          ((chebyshevP ℝ r).eval (Real.sqrt (N : ℝ))) ^
            (if Even k then 2 * hyperMeanderD (k / 2) r else 0) := by
  have hx : 2 ≤ Real.sqrt (N : ℝ) := by
    have h4 : (2 : ℝ) = Real.sqrt 4 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [h4]
    exact Real.sqrt_le_sqrt (by exact_mod_cast hN)
  have hx_ne : Real.sqrt (N : ℝ) ≠ 0 := by linarith
  by_cases hk : Even k
  · simp only [hk, ↓reduceIte]
    obtain ⟨s, rfl⟩ := even_iff_exists_two_mul.mp hk
    rw [Nat.mul_div_cancel_left s (by decide)]
    have hpoly := congrArg
      (fun p : ℤ[X] ↦ (p.map (Int.castRingHom ℝ)).eval (Real.sqrt (N : ℝ)))
      (diFrancesco_det_gramPoly_ncEven s)
    rw [Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_mul,
      Polynomial.map_pow, Polynomial.map_pow, Polynomial.map_X,
      eval_mul, eval_mul, eval_mul, eval_pow, eval_pow, eval_X,
      eval_comp_sq_map_gramPolyMatrix_real,
      eval_map_prod_chebyshevP, eval_map_prod_chebyshevP] at hpoly
    set a := blockExcessSum (2 * s) (ncEvenFinset (2 * s))
    have hden1_ne : (Real.sqrt (N : ℝ)) ^ (-a).toNat ≠ 0 := pow_ne_zero _ hx_ne
    have hden2_ne : (∏ r ∈ Icc 1 s,
        ((chebyshevP ℝ r).eval (Real.sqrt (N : ℝ))) ^ (2 * (-hyperMeanderD s r).toNat)) ≠ 0 :=
      prod_ne_zero_iff.mpr fun r _ ↦ pow_ne_zero _ (eval_chebyshevP_pos hx r).ne'
    have hsol : (gramMatrixSubfamily ℝ N (ncEvenFinset (2 * s))).det =
        ((Real.sqrt (N : ℝ)) ^ a.toNat / (Real.sqrt (N : ℝ)) ^ (-a).toNat) *
          ((∏ r ∈ Icc 1 s, ((chebyshevP ℝ r).eval (Real.sqrt (N : ℝ))) ^
              (2 * (hyperMeanderD s r).toNat)) /
            (∏ r ∈ Icc 1 s, ((chebyshevP ℝ r).eval (Real.sqrt (N : ℝ))) ^
              (2 * (-hyperMeanderD s r).toNat))) := by
      field_simp [hden1_ne, hden2_ne]
      linear_combination hpoly
    rw [hsol, real_div_natPow_eq_zpow hx_ne a, ← prod_div_distrib]
    congr 1
    exact prod_congr rfl fun r _ ↦
      real_div_two_mul_natPow_eq_zpow (eval_chebyshevP_pos hx r).ne' _
  · simp only [hk, ↓reduceIte, zpow_zero, prod_const_one, mul_one]
    have hemp : ncEvenFinset k = ∅ := eq_empty_of_forall_notMem fun P hP ↦ hk <| by
      have hsum : ∑ B ∈ P.parts, #B = k := by simpa using P.sum_card_parts
      rw [← hsum]
      exact even_sum _ fun B hB ↦ (mem_ncEvenFinset_iff.mp hP).2 B hB
    rw [hemp, blockExcessSum_def, sum_empty, zpow_zero]
    exact Matrix.det_isEmpty

end ClassicalAndFreeMeanderDeterminants

end Finpartition
