module

public import PaperLib.Combinatorics.SimpleGraph.GrassmannGraph
public import PaperLib.Combinatorics.SimpleGraph.JohnsonMetric
public import Mathlib.LinearAlgebra.Matrix.Rank

import PaperLib.FieldTheory.Finite.LinearizedPolynomial
import PaperLib.LinearAlgebra.FiniteDimensional.GaussianBinomialBounds
import PaperLib.LinearAlgebra.Projectivization.Spread
import PaperLib.NumberTheory.ExplicitPrimeAbundancy.ShortIntervalPrimes
import Mathlib.RingTheory.MvPolynomial.Symmetric.NewtonIdentities
import Mathlib.RingTheory.Polynomial.Vieta

/-!
# Distance-Power Colorings of Johnson and Grassmann Graphs via MRD Quotients

This module develops the D'haeseleer, Pavese, Santonastaso, and Taranchuk (2026) chromatic upper
bounds for distance powers of Johnson graphs $J(n, k)^s$ and $q$-Johnson (Grassmann) graphs
$J_q(V, k)^s$:

1. **Johnson graph distance powers and prime-moment colorings (`SimpleGraph`)**:
   - Exact adjacency characterization `SimpleGraph.graphPower_johnsonGraph_adj_iff` for
     `((johnsonGraph V r).graphPower s).Adj S₁ S₂`.
   - Prime-moment coloring `SimpleGraph.johnsonPowerColor` over `ZMod p` via power sums of degrees
     $1, \dots, s$, and `SimpleGraph.colorable_johnsonGraph_graphPower_of_prime` ($p^s$-colorability
     for prime $p \ge n$, $p > s$) proved via Newton's identities and Vieta's formula.
   - Canonical complement-pair coloring
     `SimpleGraph.colorable_johnsonGraph_fin_six_three_graphPower_two` giving a $10$-coloring of
     $J(6, 3)^2$.
2. **Prime-in-interval lemma from the rational PNT (`Nat`)**:
   - `Nat.exists_prime_le_mul_of_pnt` giving primes in $[n, (1 + \delta) n]$ for large $n$ from
     `Nat.tendsto_primeCounting_floor_div_div_log`.
3. **RREF pivot sets and linear graph coordinates (`Submodule`)**:
   - `Submodule.pivotSet` for subspaces $W \le F^n$ over a division ring $F$, monotonicity,
     dimension identity `Submodule.card_pivotSet_eq_finrank`, and intersection bound
     `Submodule.finrank_inf_le_card_inter_pivotSet`.
   - Linear equivalence `Submodule.pivotEquiv` and graph coordinate matrix
     `Submodule.graphMatrixOfPivot`, proving `Submodule.eq_iff_graphMatrixOfPivot_eq` and
     `Submodule.finrank_inf_eq_sub_rank_graphMatrixOfPivot` over fields.
4. **Linearized-polynomial MRD codes (`Submodule`)**:
   - `Submodule.exists_submodule_matrix_rank_ge` constructing $F$-linear MRD codes of dimension
     $\max(a, b)(\min(a, b) - s)$ with nonzero matrix rank at least $s + 1$.
5. **Grassmann distance-power bounds and concrete witnesses (`SimpleGraph`)**:
   - Quotient product coloring `SimpleGraph.colorable_grassmannGraph_graphPower_mul_of_johnson`,
     prime-moment specialization `SimpleGraph.colorable_grassmannGraph_graphPower_of_prime` and
     `SimpleGraph.chromaticNumber_grassmannGraph_graphPower_le_of_prime`, asymptotic
     $(1 + o(1)) n^s \binom{\max(k, n - k) + s}{s}_q$ bounds
     (`SimpleGraph.chromaticNumber_grassmannGraph_graphPower_asymptotic_bounds`), fixed-parameter
     $\Theta(q^{s \max(k, n - k)})$ order
     (`SimpleGraph.chromaticNumber_grassmannGraph_graphPower_theta`), exact $10 q^6$ bound on
     $J_q(6, 3)^2$ (`SimpleGraph.colorable_grassmannGraph_fin_six_three_graphPower_two`,
     `SimpleGraph.chromaticNumber_grassmannGraph_fin_six_three_graphPower_two_le`), and concrete
     positive and negative sharpness witnesses on `ZMod 2`.

## Main declarations

- **Part 1**: `SimpleGraph.graphPower_johnsonGraph_adj_iff`, `SimpleGraph.johnsonPowerColor`,
  `SimpleGraph.johnsonPowerColor_def`, `SimpleGraph.johnsonPowerColor_apply`,
  `SimpleGraph.colorable_johnsonGraph_graphPower_of_prime`,
  `SimpleGraph.colorable_johnsonGraph_fin_six_three_graphPower_two`.
- **Part 2**: `Nat.exists_prime_le_mul_of_pnt`.
- **Part 3**: `Submodule.pivotSet`, `Submodule.pivotSet_def`, `Submodule.mem_pivotSet_iff`,
  `Submodule.pivotSet_mono`, `Submodule.card_pivotSet_eq_finrank`,
  `Submodule.finrank_inf_le_card_inter_pivotSet`, `Submodule.pivotEquiv`,
  `Submodule.pivotEquiv_apply`, `Submodule.graphMatrixOfPivot`,
  `Submodule.graphMatrixOfPivot_def`, `Submodule.graphMatrixOfPivot_apply`,
  `Submodule.mem_iff_vecMul_graphMatrixOfPivot`, `Submodule.eq_iff_graphMatrixOfPivot_eq`,
  `Submodule.finrank_inf_eq_sub_rank_graphMatrixOfPivot`.
- **Part 4**: `Submodule.exists_submodule_matrix_rank_ge`.
- **Part 5**: `SimpleGraph.colorable_grassmannGraph_graphPower_mul_of_johnson`,
  `SimpleGraph.colorable_grassmannGraph_graphPower_of_prime`,
  `SimpleGraph.chromaticNumber_grassmannGraph_graphPower_le_of_prime`,
  `SimpleGraph.exists_colorable_grassmannGraph_graphPower_asymptotic`,
  `SimpleGraph.chromaticNumber_grassmannGraph_graphPower_asymptotic_bounds`,
  `SimpleGraph.chromaticNumber_grassmannGraph_graphPower_theta`,
  `SimpleGraph.colorable_grassmannGraph_fin_six_three_graphPower_two`,
  `SimpleGraph.chromaticNumber_grassmannGraph_fin_six_three_graphPower_two_le`,
  `SimpleGraph.colorable_johnsonGraph_fin_four_two_graphPower_one`,
  `SimpleGraph.chromaticNumber_grassmannGraph_zmod_two_fin_six_three_power_two_bounds`,
  `SimpleGraph.not_le_chromaticNumber_grassmannGraph_zmod_two_fin_four_two_power_three`.
-/

@[expose] public section

/-! ### 1. Johnson Graph Distance Powers and Prime-Moment Coloring -/

namespace SimpleGraph

section JohnsonPower

/-- Adjacency characterization in `(johnsonGraph V r).graphPower s`:
`S₁ ≠ S₂ ∧ r ≤ (S₁.1 ∩ S₂.1).card + s`. -/
@[grind =]
theorem graphPower_johnsonGraph_adj_iff {V : Type*} [DecidableEq V] {r s : ℕ}
    (S₁ S₂ : {S : Finset V // S.card = r}) :
    ((johnsonGraph V r).graphPower s).Adj S₁ S₂ ↔ S₁ ≠ S₂ ∧ r ≤ (S₁.1 ∩ S₂.1).card + s := by
  rw [graphPower_adj, edist_johnsonGraph, Nat.cast_le, Nat.sub_le_iff_le_add, add_comm s]

/-- Prime-moment coloring of $k$-subsets of `Fin n`: maps `S` to the tuple of power sums
`∑ i ∈ S.1, (i.1 : ZMod p) ^ (j.1 + 1)` for `j : Fin s`. -/
def johnsonPowerColor (n k s p : ℕ) (S : {S : Finset (Fin n) // S.card = k}) : Fin s → ZMod p :=
  fun j ↦ ∑ i ∈ S.1, (i.1 : ZMod p) ^ (j.1 + 1)

/-- Definitional unfolding of `SimpleGraph.johnsonPowerColor`. -/
theorem johnsonPowerColor_def (n k s p : ℕ) :
    johnsonPowerColor n k s p =
      fun S (j : Fin s) ↦ ∑ i ∈ S.1, (i.1 : ZMod p) ^ (j.1 + 1) := rfl

/-- Coordinate evaluation of `SimpleGraph.johnsonPowerColor`. -/
@[simp, grind =]
theorem johnsonPowerColor_apply (n k s p : ℕ) (S : {S : Finset (Fin n) // S.card = k})
    (j : Fin s) : johnsonPowerColor n k s p S j = ∑ i ∈ S.1, (i.1 : ZMod p) ^ (j.1 + 1) := rfl

private lemma esymm_multiset_eq_of_psum_eq {m p : ℕ} (hp : p.Prime) (hmp : m < p)
    (xA xB : Fin m → ZMod p)
    (hpsum : ∀ r : ℕ, 1 ≤ r → r ≤ m → ∑ i : Fin m, xA i ^ r = ∑ i : Fin m, xB i ^ r) :
    ∀ r : ℕ, r ≤ m →
      (Finset.univ.val.map xA).esymm r = (Finset.univ.val.map xB).esymm r := by
  have _ : Fact p.Prime := ⟨hp⟩
  let evA := MvPolynomial.aeval (R := ZMod p) xA
  let evB := MvPolynomial.aeval (R := ZMod p) xB
  have hmain : ∀ r : ℕ, r ≤ m →
      evA (MvPolynomial.esymm (Fin m) (ZMod p) r) =
        evB (MvPolynomial.esymm (Fin m) (ZMod p) r) := by
    intro r
    induction r using Nat.strong_induction_on with
    | ind r ih =>
      intro hrm
      rcases Nat.eq_zero_or_pos r with rfl | hr_pos
      · simp [evA, evB]
      · have hr_lt_p : r < p := lt_of_le_of_lt hrm hmp
        have hr_ne_zero : (r : ZMod p) ≠ 0 := by
          intro hzero
          rw [ZMod.natCast_eq_zero_iff] at hzero
          exact absurd (Nat.le_of_dvd hr_pos hzero) hr_lt_p.not_ge
        have hNewt := MvPolynomial.mul_esymm_eq_sum (Fin m) (ZMod p) r
        have hA := congrArg evA hNewt
        have hB := congrArg evB hNewt
        have hsum_eq :
            evA ((-1) ^ (r + 1) * ∑ a ∈ Finset.antidiagonal r with a.1 < r,
              (-1) ^ a.1 * MvPolynomial.esymm (Fin m) (ZMod p) a.1 *
                MvPolynomial.psum (Fin m) (ZMod p) a.2) =
            evB ((-1) ^ (r + 1) * ∑ a ∈ Finset.antidiagonal r with a.1 < r,
              (-1) ^ a.1 * MvPolynomial.esymm (Fin m) (ZMod p) a.1 *
                MvPolynomial.psum (Fin m) (ZMod p) a.2) := by
          simp only [map_mul, map_pow, map_neg, map_one, map_sum]
          congr 1
          refine Finset.sum_congr rfl fun a ha ↦ ?_
          have ha_mem := Finset.mem_filter.mp ha
          have ha_add : a.1 + a.2 = r := Finset.mem_antidiagonal.mp ha_mem.1
          have ha1_lt : a.1 < r := ha_mem.2
          have ha2_pos : 1 ≤ a.2 := by omega
          have ha2_le : a.2 ≤ m := by omega
          have he_eq := ih a.1 ha1_lt (by omega)
          have hp_eq : evA (MvPolynomial.psum (Fin m) (ZMod p) a.2) =
              evB (MvPolynomial.psum (Fin m) (ZMod p) a.2) := by
            simp only [evA, evB, MvPolynomial.psum, map_sum, map_pow, MvPolynomial.aeval_X]
            exact hpsum a.2 ha2_pos ha2_le
          rw [he_eq, hp_eq]
        have hmul_eq : (r : ZMod p) * evA (MvPolynomial.esymm (Fin m) (ZMod p) r) =
            (r : ZMod p) * evB (MvPolynomial.esymm (Fin m) (ZMod p) r) := by
          rw [map_mul, map_natCast] at hA hB
          exact hA.trans (hsum_eq.trans hB.symm)
        exact mul_left_cancel₀ hr_ne_zero hmul_eq
  intro r hrm
  simpa [evA, evB, MvPolynomial.aeval_esymm_eq_multiset_esymm] using hmain r hrm

/-- **Prime-moment coloring of Johnson distance powers**: for any prime `p` with `n ≤ p` and
`s < p`, `((johnsonGraph (Fin n) k).graphPower s).Colorable (p ^ s)`. -/
theorem colorable_johnsonGraph_graphPower_of_prime {n k s p : ℕ} (hp : p.Prime)
    (hnp : n ≤ p) (hsp : s < p) :
    ((johnsonGraph (Fin n) k).graphPower s).Colorable (p ^ s) := by
  classical
  have _ : Fact p.Prime := ⟨hp⟩
  have hcard : Fintype.card (Fin s → ZMod p) = p ^ s := by
    rw [Fintype.card_fun, Fintype.card_fin, ZMod.card]
  refine hcard ▸ (Coloring.mk (johnsonPowerColor n k s p) ?_).colorable
  intro S₁ S₂ hadj heq
  rw [graphPower_johnsonGraph_adj_iff] at hadj
  obtain ⟨hne, hle⟩ := hadj
  let A : Finset (Fin n) := S₁.1 \ S₂.1
  let B : Finset (Fin n) := S₂.1 \ S₁.1
  have hA_card : A.card = k - (S₁.1 ∩ S₂.1).card := by
    have hs := Finset.card_sdiff_add_card_inter S₁.1 S₂.1
    rw [S₁.2] at hs
    dsimp only [A]
    omega
  have hB_card : B.card = k - (S₁.1 ∩ S₂.1).card := by
    have hs := Finset.card_sdiff_add_card_inter S₂.1 S₁.1
    rw [S₂.2, Finset.inter_comm] at hs
    dsimp only [B]
    omega
  let m := A.card
  have hm_eq_B : B.card = m := hB_card.trans hA_card.symm
  have hm_pos : 1 ≤ m := by
    by_contra hm0
    have hA0 : A.card = 0 := by dsimp only [m] at hm0; omega
    have hsub : S₁.1 ⊆ S₂.1 := Finset.sdiff_eq_empty_iff_subset.mp (Finset.card_eq_zero.mp hA0)
    exact hne (Subtype.ext (Finset.eq_of_subset_of_card_le hsub (by rw [S₁.2, S₂.2])))
  have hm_le_s : m ≤ s := by
    have hinter_le : (S₁.1 ∩ S₂.1).card ≤ k :=
      (Finset.card_le_card Finset.inter_subset_left).trans_eq S₁.2
    dsimp only [m]
    omega
  let eA : Fin m ≃ A := (Finset.equivFinOfCardEq rfl).symm
  let eB : Fin m ≃ B := (Finset.equivFinOfCardEq hm_eq_B).symm
  let xA : Fin m → ZMod p := fun i ↦ ((eA i).1.1 : ZMod p)
  let xB : Fin m → ZMod p := fun i ↦ ((eB i).1.1 : ZMod p)
  have hpsum : ∀ r : ℕ, 1 ≤ r → r ≤ m → ∑ i : Fin m, xA i ^ r = ∑ i : Fin m, xB i ^ r := by
    intro r hr1 hrm
    have hrs : r - 1 < s := by omega
    let j : Fin s := ⟨r - 1, hrs⟩
    have hj_val : j.1 + 1 = r := by dsimp [j]; omega
    have hj_eq := congrFun heq j
    simp only [johnsonPowerColor_apply, hj_val] at hj_eq
    have hA_eq : S₁.1 \ (S₁.1 ∩ S₂.1) = A := by ext x; simp [A]
    have hB_eq : S₂.1 \ (S₁.1 ∩ S₂.1) = B := by ext x; simp [B]
    have hsplitA : ∑ i ∈ S₁.1, (i.1 : ZMod p) ^ r =
        (∑ i ∈ A, (i.1 : ZMod p) ^ r) + ∑ i ∈ S₁.1 ∩ S₂.1, (i.1 : ZMod p) ^ r := by
      rw [← hA_eq, Finset.sum_sdiff Finset.inter_subset_left]
    have hsplitB : ∑ i ∈ S₂.1, (i.1 : ZMod p) ^ r =
        (∑ i ∈ B, (i.1 : ZMod p) ^ r) + ∑ i ∈ S₁.1 ∩ S₂.1, (i.1 : ZMod p) ^ r := by
      rw [← hB_eq, Finset.sum_sdiff Finset.inter_subset_right]
    have hAB_sum : ∑ i ∈ A, (i.1 : ZMod p) ^ r = ∑ i ∈ B, (i.1 : ZMod p) ^ r := by
      rw [hsplitA, hsplitB] at hj_eq
      exact add_right_cancel hj_eq
    have hsum_eA : ∑ i : Fin m, xA i ^ r = ∑ i ∈ A, (i.1 : ZMod p) ^ r := by
      rw [← Finset.sum_coe_sort A]
      exact Equiv.sum_comp eA fun a : A ↦ (a.1.1 : ZMod p) ^ r
    have hsum_eB : ∑ i : Fin m, xB i ^ r = ∑ i ∈ B, (i.1 : ZMod p) ^ r := by
      rw [← Finset.sum_coe_sort B]
      exact Equiv.sum_comp eB fun b : B ↦ (b.1.1 : ZMod p) ^ r
    rw [hsum_eA, hsum_eB, hAB_sum]
  have hesymm := esymm_multiset_eq_of_psum_eq hp (lt_of_le_of_lt hm_le_s hsp) xA xB hpsum
  let sA : Multiset (ZMod p) := Finset.univ.val.map xA
  let sB : Multiset (ZMod p) := Finset.univ.val.map xB
  have hsA_card : sA.card = m := by simp [sA]
  have hsB_card : sB.card = m := by simp [sB]
  have hprod_eq :
      (sA.map fun t ↦ Polynomial.X - Polynomial.C t).prod =
        (sB.map fun t ↦ Polynomial.X - Polynomial.C t).prod := by
    rw [Multiset.prod_X_sub_X_eq_sum_esymm, Multiset.prod_X_sub_X_eq_sum_esymm, hsA_card, hsB_card]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [hesymm j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))]
  have hpoly_eq :
      (∏ i : Fin m, (Polynomial.X - Polynomial.C (xA i))) =
        ∏ i : Fin m, (Polynomial.X - Polynomial.C (xB i)) := by
    simpa [sA, sB, Multiset.map_map, Function.comp_def, Finset.prod_eq_multiset_prod] using
      hprod_eq
  let i₀ : Fin m := ⟨0, hm_pos⟩
  have heval := congrArg (Polynomial.eval (xA i₀)) hpoly_eq
  rw [Polynomial.eval_prod, Polynomial.eval_prod] at heval
  have hlhs0 : ∏ i : Fin m, (Polynomial.X - Polynomial.C (xA i)).eval (xA i₀) = 0 :=
    Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp)
  rw [hlhs0, eq_comm, Finset.prod_eq_zero_iff] at heval
  obtain ⟨j₀, -, hj₀⟩ := heval
  simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_eq_zero] at hj₀
  have ha_lt : (eA i₀).1.1 < p := lt_of_lt_of_le (eA i₀).1.isLt hnp
  have hb_lt : (eB j₀).1.1 < p := lt_of_lt_of_le (eB j₀).1.isLt hnp
  have hval_eq : (eA i₀).1.1 = (eB j₀).1.1 := by
    have hv := congrArg ZMod.val hj₀
    dsimp only [xA, xB] at hv
    rwa [ZMod.val_natCast_of_lt ha_lt, ZMod.val_natCast_of_lt hb_lt] at hv
  have hfin_eq : (eA i₀).1 = (eB j₀).1 := Fin.ext hval_eq
  have hdisj : Disjoint A B := Finset.disjoint_left.mpr fun x hxA hxB ↦
    (Finset.mem_sdiff.mp hxB).2 (Finset.mem_sdiff.mp hxA).1
  exact Finset.disjoint_left.mp hdisj (eA i₀).2 (hfin_eq ▸ (eB j₀).2)

/-- Exact $10$-coloring of $J(6, 3)^2$: pairing each $3$-subset of `Fin 6` with its
complement yields a canonical representative containing `0`, which corresponds bijectively to the
$\binom{5}{2} = 10$ two-element subsets of `Fin 5`. -/
theorem colorable_johnsonGraph_fin_six_three_graphPower_two :
    ((johnsonGraph (Fin 6) 3).graphPower 2).Colorable 10 := by
  let rep : {S : Finset (Fin 6) // S.card = 3} → {T : Finset (Fin 5) // T.card = 2} :=
    fun S ↦
      let U : Finset (Fin 6) := if 0 ∈ S.1 then S.1 else S.1ᶜ
      have hU0 : (0 : Fin 6) ∈ U := by
        dsimp [U]
        split_ifs with h
        · exact h
        · exact Finset.mem_compl.mpr h
      have hU_card : U.card = 3 := by
        dsimp [U]
        split_ifs
        · exact S.2
        · rw [Finset.card_compl, Fintype.card_fin, S.2]
      let T : Finset (Fin 5) := Finset.univ.filter fun i : Fin 5 ↦ i.succ ∈ U
      have hT_card : T.card = 2 := by
        have hmap : T.map ⟨Fin.succ, Fin.succ_injective 5⟩ = U.erase 0 := by
          ext x
          simp only [T, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
            Function.Embedding.coeFn_mk, Finset.mem_erase]
          constructor
          · rintro ⟨i, hi, rfl⟩
            exact ⟨Fin.succ_ne_zero i, hi⟩
          · rintro ⟨hx0, hxU⟩
            refine ⟨x.pred hx0, ?_, Fin.succ_pred x hx0⟩
            simpa [Fin.succ_pred] using hxU
        rw [← Finset.card_map ⟨Fin.succ, Fin.succ_injective 5⟩, hmap,
          Finset.card_erase_of_mem hU0, hU_card]
      ⟨T, hT_card⟩
  have hcard10 : Fintype.card {T : Finset (Fin 5) // T.card = 2} = 10 := by
    rw [card_finset_card_eq, Fintype.card_fin]
    decide
  refine hcard10 ▸ (Coloring.mk rep ?_).colorable
  intro S₁ S₂ hadj heq
  rw [graphPower_johnsonGraph_adj_iff] at hadj
  obtain ⟨hne, hinter⟩ := hadj
  have heqU : (if 0 ∈ S₁.1 then S₁.1 else S₁.1ᶜ) = (if 0 ∈ S₂.1 then S₂.1 else S₂.1ᶜ) := by
    let U₁ := if 0 ∈ S₁.1 then S₁.1 else S₁.1ᶜ
    let U₂ := if 0 ∈ S₂.1 then S₂.1 else S₂.1ᶜ
    have h01 : (0 : Fin 6) ∈ U₁ := by dsimp [U₁]; split_ifs with h <;> simp [h]
    have h02 : (0 : Fin 6) ∈ U₂ := by dsimp [U₂]; split_ifs with h <;> simp [h]
    have hT_eq := congrArg Subtype.val heq
    ext x
    rcases eq_or_ne x 0 with rfl | hx0
    · exact ⟨fun _ ↦ h02, fun _ ↦ h01⟩
    · have hmem : ∀ U : Finset (Fin 6),
          x ∈ U ↔ x.pred hx0 ∈ Finset.univ.filter (fun i : Fin 5 ↦ i.succ ∈ U) := by
        intro U
        simp [Fin.succ_pred]
      rw [hmem U₁, hmem U₂]
      exact (congrArg (x.pred hx0 ∈ ·) hT_eq).to_iff
  have hdisj : Disjoint S₁.1 S₂.1 := by
    split_ifs at heqU with h1 h2
    · exact absurd (Subtype.ext heqU) hne
    · rw [heqU]; exact disjoint_compl_left
    · rw [← heqU]; exact disjoint_compl_right
    · exact absurd (Subtype.ext (compl_inj_iff.mp heqU)) hne
  rw [Finset.disjoint_iff_inter_eq_empty.mp hdisj, Finset.card_empty] at hinter
  omega

end JohnsonPower

end SimpleGraph

/-! ### 2. Prime-in-Interval Lemma from the Rational PNT -/

namespace Nat

open Filter Topology

private lemma tendsto_log_div_log_mul_const {c : ℝ} (hc : 0 < c) :
    Tendsto (fun n : ℕ ↦ Real.log (n : ℝ) / Real.log (c * (n : ℝ))) atTop (𝓝 1) := by
  have hinv : Tendsto (fun n : ℕ ↦ Real.log c * (Real.log (n : ℝ))⁻¹ + 1) atTop
      (𝓝 (Real.log c * 0 + 1)) :=
    ((tendsto_inv_atTop_zero.comp
      (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)).const_mul
      (Real.log c)).add tendsto_const_nhds
  rw [mul_zero, zero_add] at hinv
  have hinv2 := hinv.inv₀ one_ne_zero
  rw [inv_one] at hinv2
  refine hinv2.congr' ?_
  filter_upwards [eventually_ge_atTop (max 2 ⌈2 / c⌉₊)] with n hn
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast (le_max_left 2 ⌈2 / c⌉₊).trans hn
  have hnc : (2 : ℝ) ≤ c * n := by
    have hceil : (2 / c : ℝ) ≤ (⌈2 / c⌉₊ : ℝ) := Nat.le_ceil _
    have hn' : (⌈2 / c⌉₊ : ℝ) ≤ (n : ℝ) := by
      exact_mod_cast (le_max_right 2 ⌈2 / c⌉₊).trans hn
    calc (2 : ℝ) = c * (2 / c) := by field_simp [hc.ne']
      _ ≤ c * (n : ℝ) := mul_le_mul_of_nonneg_left (hceil.trans hn') hc.le
  have hn0 : (n : ℝ) ≠ 0 := by linarith
  have hlogn : Real.log (n : ℝ) ≠ 0 := (Real.log_pos (by linarith)).ne'
  rw [Real.log_mul hc.ne' hn0]
  field_simp [hlogn]

/-- **Prime-in-interval corollary of the rational PNT**: for every $\delta > 0$, there exists
$N \in \mathbb{N}$ such that every integer $n \ge N$ admits a prime $p \in [n, (1 + \delta) n]$. -/
theorem exists_prime_le_mul_of_pnt {δ : ℝ} (hδ : 0 < δ) :
    ∃ N : ℕ, ∀ n ≥ N, ∃ p : ℕ, p.Prime ∧ n ≤ p ∧ (p : ℝ) ≤ (1 + δ) * n := by
  have hc : (0 : ℝ) < 1 + δ := by linarith
  have hPNT := Nat.tendsto_primeCounting_floor_div_div_log
  have hPNT_n :
      Tendsto (fun n : ℕ ↦ (Nat.primeCounting ⌊(n : ℝ)⌋₊ : ℝ) / ((n : ℝ) / Real.log n))
        atTop (𝓝 1) :=
    hPNT.comp tendsto_natCast_atTop_atTop
  have hPNT_mul :
      Tendsto (fun n : ℕ ↦ (Nat.primeCounting ⌊(1 + δ) * n⌋₊ : ℝ) /
        (((1 + δ) * n) / Real.log ((1 + δ) * n))) atTop (𝓝 1) :=
    hPNT.comp (tendsto_natCast_atTop_atTop.const_mul_atTop hc)
  have hratio :
      Tendsto (fun n : ℕ ↦
        (Nat.primeCounting ⌊(1 + δ) * n⌋₊ : ℝ) / (Nat.primeCounting ⌊(n : ℝ)⌋₊ : ℝ))
        atTop (𝓝 (1 + δ)) := by
    have hlim := ((hPNT_mul.div hPNT_n one_ne_zero).const_mul (1 + δ)).mul
      (tendsto_log_div_log_mul_const hc)
    rw [div_one, mul_one, mul_one] at hlim
    refine hlim.congr' ?_
    filter_upwards [eventually_ge_atTop (max 2 ⌈2 / (1 + δ)⌉₊),
      hPNT_n.eventually (lt_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))] with n hn hpos_n
    have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast (le_max_left 2 ⌈2 / (1 + δ)⌉₊).trans hn
    have hnc : (2 : ℝ) ≤ (1 + δ) * n := by
      have hceil : (2 / (1 + δ) : ℝ) ≤ (⌈2 / (1 + δ)⌉₊ : ℝ) := Nat.le_ceil _
      have hn' : (⌈2 / (1 + δ)⌉₊ : ℝ) ≤ (n : ℝ) := by
        exact_mod_cast (le_max_right 2 ⌈2 / (1 + δ)⌉₊).trans hn
      calc (2 : ℝ) = (1 + δ) * (2 / (1 + δ)) := by field_simp [hc.ne']
        _ ≤ (1 + δ) * n := mul_le_mul_of_nonneg_left (hceil.trans hn') hc.le
    have hquot_pos : 0 < (n : ℝ) / Real.log n :=
      _root_.div_pos (by linarith) (Real.log_pos (by linarith))
    have hlogn : Real.log (n : ℝ) ≠ 0 := (Real.log_pos (by linarith)).ne'
    have hlogcn : Real.log ((1 + δ) * n) ≠ 0 := (Real.log_pos (by linarith)).ne'
    have hpi_pos : (Nat.primeCounting ⌊(n : ℝ)⌋₊ : ℝ) ≠ 0 := by
      intro h0
      rw [h0, zero_div] at hpos_n
      linarith
    have hn0 : (n : ℝ) ≠ 0 := by linarith
    dsimp only [Pi.div_apply]
    rw [div_div_eq_mul_div, div_div_eq_mul_div]
    field_simp [hquot_pos.ne', hlogn, hlogcn, hpi_pos, hn0, hc.ne']
  have hev_gt := hratio.eventually (lt_mem_nhds (by linarith : (1 : ℝ) < 1 + δ))
  have hev_pos := hPNT_n.eventually (lt_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hev_gt.and hev_pos)
  refine ⟨max N 2, fun n hn ↦ ?_⟩
  have hnN : N ≤ n := (le_max_left N 2).trans hn
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast (le_max_right N 2).trans hn
  obtain ⟨hgt1, hpos_n⟩ := hN n hnN
  have hquot_pos : 0 < (n : ℝ) / Real.log n :=
    _root_.div_pos (by linarith) (Real.log_pos (by linarith))
  have hpi_pos : (0 : ℝ) < (Nat.primeCounting ⌊(n : ℝ)⌋₊ : ℝ) := by
    by_contra! hle
    have hle' : (Nat.primeCounting ⌊(n : ℝ)⌋₊ : ℝ) / ((n : ℝ) / Real.log n) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg hle hquot_pos.le
    linarith
  have hlt_real : (Nat.primeCounting ⌊(n : ℝ)⌋₊ : ℝ) <
      (Nat.primeCounting ⌊(1 + δ) * n⌋₊ : ℝ) := (one_lt_div hpi_pos).mp hgt1
  have hlt_nat : Nat.primeCounting n < Nat.primeCounting ⌊(1 + δ) * n⌋₊ := by
    rw [Nat.floor_natCast] at hlt_real
    exact_mod_cast hlt_real
  have hle_floor : n ≤ ⌊(1 + δ) * n⌋₊ := by
    rw [Nat.le_floor_iff (by positivity)]
    nlinarith
  have hcard_pos : 0 < ((Finset.Ioc n ⌊(1 + δ) * n⌋₊).filter Nat.Prime).card := by
    rw [Nat.card_primes_Ioc_eq_primeCounting_sub hle_floor]
    omega
  obtain ⟨p, hp⟩ := Finset.card_pos.mp hcard_pos
  rw [Finset.mem_filter, Finset.mem_Ioc] at hp
  refine ⟨p, hp.2, hp.1.1.le, ?_⟩
  exact (Nat.cast_le.mpr hp.1.2).trans (Nat.floor_le (by positivity))

end Nat

/-! ### 3. RREF Pivot Sets and Linear Graph Coordinates -/

namespace Submodule

open scoped Matrix

section PivotCoordinates

variable {F : Type*} [DivisionRing F] {n : ℕ}

/-- The **RREF pivot set** of a subspace `W : Submodule F (Fin n → F)`: the set of coordinate
indices `j : Fin n` that appear as the leading (minimum) nonzero coordinate of some vector in `W`.
-/
noncomputable def pivotSet (W : Submodule F (Fin n → F)) : Finset (Fin n) :=
  let _ := Classical.decPred fun j : Fin n ↦ ∃ v ∈ W, v j ≠ 0 ∧ ∀ i < j, v i = 0
  Finset.univ.filter fun j ↦ ∃ v ∈ W, v j ≠ 0 ∧ ∀ i < j, v i = 0

/-- Definitional unfolding of `Submodule.pivotSet`. -/
theorem pivotSet_def (W : Submodule F (Fin n → F)) :
    pivotSet W =
      (let _ := Classical.decPred fun j : Fin n ↦ ∃ v ∈ W, v j ≠ 0 ∧ ∀ i < j, v i = 0
       Finset.univ.filter fun j ↦ ∃ v ∈ W, v j ≠ 0 ∧ ∀ i < j, v i = 0) := rfl

/-- Membership characterization of `Submodule.pivotSet`. -/
@[simp, grind =]
theorem mem_pivotSet_iff {W : Submodule F (Fin n → F)} {j : Fin n} :
    j ∈ pivotSet W ↔ ∃ v ∈ W, v j ≠ 0 ∧ ∀ i < j, v i = 0 := by
  rw [pivotSet_def]
  simp

/-- Monotonicity of `Submodule.pivotSet` under subspace inclusion. -/
theorem pivotSet_mono {W₁ W₂ : Submodule F (Fin n → F)} (h : W₁ ≤ W₂) :
    pivotSet W₁ ⊆ pivotSet W₂ := fun _ hj ↦ by
  rw [mem_pivotSet_iff] at hj ⊢
  obtain ⟨v, hv, hne, hlt⟩ := hj
  exact ⟨v, h hv, hne, hlt⟩

private lemma pivotRestrict_injective (W : Submodule F (Fin n → F)) :
    Function.Injective
      ({ toFun := fun (v : W) (j : {j : Fin n // j ∈ pivotSet W}) ↦ v.1 j.1
         map_add' := fun _ _ ↦ rfl
         map_smul' := fun _ _ ↦ rfl } : W →ₗ[F] ({j : Fin n // j ∈ pivotSet W} → F)) := by
  classical
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
  rintro ⟨v, hvW⟩ hv0
  by_contra hne
  have hv_ne : v ≠ 0 := fun h ↦ hne (Subtype.ext h)
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hv_ne
  let S : Finset (Fin n) := Finset.univ.filter fun i ↦ v i ≠ 0
  have hS : S.Nonempty := ⟨i₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi₀⟩⟩
  let j₀ : Fin n := S.min' hS
  have hj₀_mem : j₀ ∈ S := S.min'_mem hS
  have hj₀_ne : v j₀ ≠ 0 := (Finset.mem_filter.mp hj₀_mem).2
  have hj₀_lt : ∀ i < j₀, v i = 0 := fun i hi ↦ by
    by_contra hvi
    have hiS : i ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvi⟩
    exact hi.not_ge (S.min'_le i hiS)
  have hj₀_piv : j₀ ∈ pivotSet W := mem_pivotSet_iff.mpr ⟨v, hvW, hj₀_ne, hj₀_lt⟩
  have hzero : v j₀ = 0 := congrFun (LinearMap.mem_ker.mp hv0) ⟨j₀, hj₀_piv⟩
  exact hj₀_ne hzero

private lemma card_pivotSet_le_finrank (W : Submodule F (Fin n → F)) :
    (pivotSet W).card ≤ Module.finrank F W := by
  classical
  have hex : ∀ j : {j : Fin n // j ∈ pivotSet W},
      ∃ w : W, w.1 j.1 = 1 ∧ ∀ i < j.1, w.1 i = 0 := by
    intro j
    obtain ⟨v, hvW, hvj, hvlt⟩ := mem_pivotSet_iff.mp j.2
    refine ⟨⟨(v j.1)⁻¹ • v, W.smul_mem _ hvW⟩, ?_, fun i hi ↦ ?_⟩
    · simp [Pi.smul_apply, smul_eq_mul, inv_mul_cancel₀ hvj]
    · simp [Pi.smul_apply, smul_eq_mul, hvlt i hi]
  let w : {j : Fin n // j ∈ pivotSet W} → W := fun j ↦ (hex j).choose
  have hw1 : ∀ j, (w j).1 j.1 = 1 := fun j ↦ (hex j).choose_spec.1
  have hw0 : ∀ j i, i < j.1 → (w j).1 i = 0 := fun j ↦ (hex j).choose_spec.2
  have hli : LinearIndependent F w := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    by_contra hne
    push Not at hne
    let T : Finset {j : Fin n // j ∈ pivotSet W} := Finset.univ.filter fun j ↦ c j ≠ 0
    obtain ⟨j₁, hj₁⟩ := hne
    have hT : T.Nonempty := ⟨j₁, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj₁⟩⟩
    obtain ⟨j₀, hj₀T, hj₀_min⟩ := Finset.exists_min_image T Subtype.val hT
    have hc_j₀ : c j₀ ≠ 0 := (Finset.mem_filter.mp hj₀T).2
    have heval : ∑ i : {j : Fin n // j ∈ pivotSet W}, c i * (w i).1 j₀.1 = 0 := by
      have h0 := congrFun (congrArg Subtype.val hc) j₀.1
      simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using h0
    rw [Finset.sum_eq_single j₀] at heval
    · rw [hw1 j₀, mul_one] at heval
      exact hc_j₀ heval
    · intro j _ hne_j
      rcases lt_trichotomy j.1 j₀.1 with hlt | heq | hgt
      · have hjT : j ∉ T := fun hj ↦ hlt.not_ge (hj₀_min j hj)
        have hcj : c j = 0 := by simpa [T] using hjT
        rw [hcj, zero_mul]
      · exact (hne_j (Subtype.ext heq)).elim
      · rw [hw0 j j₀.1 hgt, mul_zero]
    · exact fun h ↦ (h (Finset.mem_univ j₀)).elim
  exact (Fintype.card_coe (pivotSet W)).symm.trans_le hli.fintype_card_le_finrank

/-- **RREF pivot count identity**: for any division ring `F` and subspace
`W : Submodule F (Fin n → F)`, the cardinality of `pivotSet W` equals `Module.finrank F W`. -/
theorem card_pivotSet_eq_finrank (W : Submodule F (Fin n → F)) :
    (pivotSet W).card = Module.finrank F W := by
  have hinj := pivotRestrict_injective W
  have hle := LinearMap.finrank_le_finrank_of_injective hinj
  rw [Module.finrank_pi_fintype, Module.finrank_self, Finset.sum_const, Finset.card_univ,
    Fintype.card_coe, smul_eq_mul, mul_one] at hle
  exact le_antisymm (card_pivotSet_le_finrank W) hle

/-- **Pivot intersection bound**: `Module.finrank F ↥(W₁ ⊓ W₂) ≤ (pivotSet W₁ ∩ pivotSet W₂).card`.
-/
theorem finrank_inf_le_card_inter_pivotSet (W₁ W₂ : Submodule F (Fin n → F)) :
    Module.finrank F ↥(W₁ ⊓ W₂) ≤ (pivotSet W₁ ∩ pivotSet W₂).card := by
  rw [← card_pivotSet_eq_finrank (W₁ ⊓ W₂)]
  exact Finset.card_le_card
    (Finset.subset_inter (pivotSet_mono inf_le_left) (pivotSet_mono inf_le_right))

/-- Canonical linear equivalence `W ≃ₗ[F] ({j : Fin n // j ∈ pivotSet W} → F)` given by
restricting vectors in `W` to its pivot coordinates. -/
noncomputable def pivotEquiv (W : Submodule F (Fin n → F)) :
    W ≃ₗ[F] ({j : Fin n // j ∈ pivotSet W} → F) :=
  let f : W →ₗ[F] ({j : Fin n // j ∈ pivotSet W} → F) :=
    { toFun := fun v j ↦ v.1 j.1, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  have hinj : Function.Injective f := by
    classical
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    rintro ⟨v, hvW⟩ hv0
    by_contra hne
    have hv_ne : v ≠ 0 := fun h ↦ hne (Subtype.ext h)
    obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hv_ne
    let S : Finset (Fin n) := Finset.univ.filter fun i ↦ v i ≠ 0
    have hS : S.Nonempty := ⟨i₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi₀⟩⟩
    let j₀ : Fin n := S.min' hS
    have hj₀_ne : v j₀ ≠ 0 := (Finset.mem_filter.mp (S.min'_mem hS)).2
    have hj₀_lt : ∀ i < j₀, v i = 0 := fun i hi ↦ by
      by_contra hvi
      exact hi.not_ge (S.min'_le i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvi⟩))
    have hj₀_piv : j₀ ∈ pivotSet W := mem_pivotSet_iff.mpr ⟨v, hvW, hj₀_ne, hj₀_lt⟩
    exact hj₀_ne (congrFun (LinearMap.mem_ker.mp hv0) ⟨j₀, hj₀_piv⟩)
  LinearEquiv.ofBijective f
    ⟨hinj, by
      rw [← LinearMap.range_eq_top]
      refine Submodule.eq_top_of_finrank_eq ?_
      rw [LinearMap.finrank_range_of_inj hinj, ← card_pivotSet_eq_finrank W,
        Module.finrank_pi_fintype, Module.finrank_self, Finset.sum_const, Finset.card_univ,
        Fintype.card_coe, smul_eq_mul, mul_one]⟩

/-- Evaluation of `Submodule.pivotEquiv` on a vector `v : W`. -/
@[simp, grind =]
theorem pivotEquiv_apply (W : Submodule F (Fin n → F)) (v : W)
    (j : {j : Fin n // j ∈ pivotSet W}) : pivotEquiv W v j = v.1 j.1 := rfl

/-- **RREF graph coordinate matrix** of a subspace `W : Submodule F (Fin n → F)` with pivot set
`pivotSet W = I`: its `i`-th row (`i ∈ I`) records the non-pivot entries (`k ∉ I`) of the unique
vector in `W` restricting to `Pi.single i 1` on `I`. -/
noncomputable def graphMatrixOfPivot (I : Finset (Fin n)) (W : Submodule F (Fin n → F))
    (hI : pivotSet W = I) : Matrix {j : Fin n // j ∈ I} {j : Fin n // j ∉ I} F :=
  Matrix.of fun i k ↦
    ((pivotEquiv W).symm (Pi.single ⟨i.1, hI ▸ i.2⟩ (1 : F))).1 k.1

/-- Definitional unfolding of `Submodule.graphMatrixOfPivot`. -/
theorem graphMatrixOfPivot_def (I : Finset (Fin n)) (W : Submodule F (Fin n → F))
    (hI : pivotSet W = I) :
    graphMatrixOfPivot I W hI =
      Matrix.of fun i k ↦
        ((pivotEquiv W).symm (Pi.single ⟨i.1, hI ▸ i.2⟩ (1 : F))).1 k.1 := rfl

/-- Entrywise evaluation of `Submodule.graphMatrixOfPivot`. -/
@[simp, grind =]
theorem graphMatrixOfPivot_apply (I : Finset (Fin n)) (W : Submodule F (Fin n → F))
    (hI : pivotSet W = I) (i : {j : Fin n // j ∈ I}) (k : {j : Fin n // j ∉ I}) :
    graphMatrixOfPivot I W hI i k =
      ((pivotEquiv W).symm (Pi.single ⟨i.1, hI ▸ i.2⟩ (1 : F))).1 k.1 := rfl

private lemma pivotEquivOfEq_symm_apply_compl (I : Finset (Fin n))
    (W : Submodule F (Fin n → F)) (hI : pivotSet W = I) (u : {j : Fin n // j ∈ I} → F) :
    (fun k : {j : Fin n // j ∉ I} ↦
        ((pivotEquiv W).symm (fun j ↦ u ⟨j.1, hI ▸ j.2⟩)).1 k.1) =
      u ᵥ* graphMatrixOfPivot I W hI := by
  let b : {j : Fin n // j ∈ pivotSet W} → F := fun j ↦ u ⟨j.1, hI ▸ j.2⟩
  have hb : b = ∑ i : {j : Fin n // j ∈ I},
      u i • Pi.single ⟨i.1, hI ▸ i.2⟩ (1 : F) := by
    ext j
    simp only [b, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
    rw [Finset.sum_eq_single ⟨j.1, hI ▸ j.2⟩]
    · simp
    · intro i _ hne
      have hne_val : j ≠ ⟨i.1, hI ▸ i.2⟩ := fun h ↦
        hne (Subtype.ext (congrArg Subtype.val h).symm)
      simp [hne_val]
    · exact fun h ↦ (h (Finset.mem_univ _)).elim
  ext k
  conv_lhs => rw [show (fun j ↦ u ⟨j.1, hI ▸ j.2⟩) = b from rfl, hb, map_sum]
  simp [Matrix.vecMul, dotProduct, graphMatrixOfPivot_apply, smul_eq_mul]

/-- A vector `v : Fin n → F` belongs to `W` if and only if its non-pivot coordinates equal
`(fun i ↦ v i.1) ᵥ* graphMatrixOfPivot I W hI`. -/
theorem mem_iff_vecMul_graphMatrixOfPivot (I : Finset (Fin n)) (W : Submodule F (Fin n → F))
    (hI : pivotSet W = I) (v : Fin n → F) :
    v ∈ W ↔
      (fun k : {j : Fin n // j ∉ I} ↦ v k.1) =
        (fun i : {j : Fin n // j ∈ I} ↦ v i.1) ᵥ* graphMatrixOfPivot I W hI := by
  constructor
  · intro hv
    let u : {j : Fin n // j ∈ I} → F := fun i ↦ v i.1
    have hpiv : pivotEquiv W ⟨v, hv⟩ = (fun j ↦ u ⟨j.1, hI ▸ j.2⟩) := by
      ext j; rfl
    have hsymm : (pivotEquiv W).symm (fun j ↦ u ⟨j.1, hI ▸ j.2⟩) = ⟨v, hv⟩ := by
      rw [← hpiv, (pivotEquiv W).symm_apply_apply]
    have hvec := pivotEquivOfEq_symm_apply_compl I W hI u
    simpa [u, hsymm] using hvec
  · intro hvec
    let u : {j : Fin n // j ∈ I} → F := fun i ↦ v i.1
    let w := (pivotEquiv W).symm (fun j ↦ u ⟨j.1, hI ▸ j.2⟩)
    have hw_eq : w.1 = v := by
      ext j
      by_cases hj : j ∈ I
      · have hj' : j ∈ pivotSet W := hI ▸ hj
        have h1 := congrFun ((pivotEquiv W).apply_symm_apply
          (fun m ↦ u ⟨m.1, hI ▸ m.2⟩)) ⟨j, hj'⟩
        simpa [w, u] using h1
      · exact congrFun ((pivotEquivOfEq_symm_apply_compl I W hI u).trans hvec.symm) ⟨j, hj⟩
    rw [← hw_eq]
    exact w.2

/-- Two subspaces with the same pivot set `I` are equal if and only if their graph coordinate
matrices coincide. -/
theorem eq_iff_graphMatrixOfPivot_eq (I : Finset (Fin n)) {W₁ W₂ : Submodule F (Fin n → F)}
    (h₁ : pivotSet W₁ = I) (h₂ : pivotSet W₂ = I) :
    W₁ = W₂ ↔ graphMatrixOfPivot I W₁ h₁ = graphMatrixOfPivot I W₂ h₂ := by
  refine ⟨by rintro rfl; rfl, fun hM ↦ ?_⟩
  ext v
  rw [mem_iff_vecMul_graphMatrixOfPivot I W₁ h₁, mem_iff_vecMul_graphMatrixOfPivot I W₂ h₂, hM]

end PivotCoordinates

section PivotRankIntersection

open scoped Matrix

variable {F : Type*} [Field F] {n : ℕ}

/-- **Intersection dimension via graph coordinate matrices**: for two subspaces
`W₁ W₂ : Submodule F (Fin n → F)` with common pivot set `I`,
`Module.finrank F ↥(W₁ ⊓ W₂)` equals
`I.card - Matrix.rank (graphMatrixOfPivot I W₁ h₁ - graphMatrixOfPivot I W₂ h₂)`. -/
theorem finrank_inf_eq_sub_rank_graphMatrixOfPivot (I : Finset (Fin n))
    {W₁ W₂ : Submodule F (Fin n → F)} (h₁ : pivotSet W₁ = I) (h₂ : pivotSet W₂ = I) :
    Module.finrank F ↥(W₁ ⊓ W₂) =
      I.card - Matrix.rank (graphMatrixOfPivot I W₁ h₁ - graphMatrixOfPivot I W₂ h₂) := by
  classical
  let M₁ := graphMatrixOfPivot I W₁ h₁
  let M₂ := graphMatrixOfPivot I W₂ h₂
  let φ : ↥(W₁ ⊓ W₂) ≃ₗ[F] LinearMap.ker (M₁ - M₂)ᵀ.mulVecLin :=
    { toFun := fun ⟨v, hv⟩ ↦
        ⟨fun i ↦ v i.1, by
          rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.mulVec_transpose,
            Matrix.vecMul_sub, sub_eq_zero,
            ← (mem_iff_vecMul_graphMatrixOfPivot I W₁ h₁ v).mp hv.1,
            ← (mem_iff_vecMul_graphMatrixOfPivot I W₂ h₂ v).mp hv.2]⟩
      invFun := fun ⟨u, hu⟩ ↦
        ⟨fun j ↦ if hj : j ∈ I then u ⟨j, hj⟩ else (u ᵥ* M₁) ⟨j, hj⟩, by
          have hsub : u ᵥ* M₁ = u ᵥ* M₂ := by
            rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.mulVec_transpose,
              Matrix.vecMul_sub, sub_eq_zero] at hu
            exact hu
          refine ⟨?_, ?_⟩
          · change (fun j ↦ if hj : j ∈ I then u ⟨j, hj⟩ else (u ᵥ* M₁) ⟨j, hj⟩) ∈ W₁
            rw [mem_iff_vecMul_graphMatrixOfPivot I W₁ h₁]
            have hI : (fun i : {j : Fin n // j ∈ I} ↦
                if hj : i.1 ∈ I then u ⟨i.1, hj⟩ else (u ᵥ* M₁) ⟨i.1, hj⟩) = u := by
              ext i; simp [i.2]
            have hIc : (fun k : {j : Fin n // j ∉ I} ↦
                if hj : k.1 ∈ I then u ⟨k.1, hj⟩ else (u ᵥ* M₁) ⟨k.1, hj⟩) = u ᵥ* M₁ := by
              ext k; simp [k.2]
            rw [hI, hIc]
          · change (fun j ↦ if hj : j ∈ I then u ⟨j, hj⟩ else (u ᵥ* M₁) ⟨j, hj⟩) ∈ W₂
            rw [mem_iff_vecMul_graphMatrixOfPivot I W₂ h₂]
            have hI : (fun i : {j : Fin n // j ∈ I} ↦
                if hj : i.1 ∈ I then u ⟨i.1, hj⟩ else (u ᵥ* M₁) ⟨i.1, hj⟩) = u := by
              ext i; simp [i.2]
            have hIc : (fun k : {j : Fin n // j ∉ I} ↦
                if hj : k.1 ∈ I then u ⟨k.1, hj⟩ else (u ᵥ* M₁) ⟨k.1, hj⟩) = u ᵥ* M₁ := by
              ext k; simp [k.2]
            rw [hI, hIc, hsub]⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      left_inv := fun ⟨v, hv⟩ ↦ by
        ext j
        by_cases hj : j ∈ I
        · simp [hj]
        · have hv1 := congrFun ((mem_iff_vecMul_graphMatrixOfPivot I W₁ h₁ v).mp hv.1) ⟨j, hj⟩
          simp [hj, M₁, ← hv1]
      right_inv := fun ⟨u, _⟩ ↦ by
        ext i
        simp [i.2] }
  rw [φ.finrank_eq]
  have hrk := LinearMap.finrank_range_add_finrank_ker (M₁ - M₂)ᵀ.mulVecLin
  have hdom : Module.finrank F ({j : Fin n // j ∈ I} → F) = I.card := by
    rw [Module.finrank_pi_fintype, Module.finrank_self, Finset.sum_const, Finset.card_univ,
      Fintype.card_coe, smul_eq_mul, mul_one]
  have hrange : Module.finrank F (LinearMap.range (M₁ - M₂)ᵀ.mulVecLin) =
      Matrix.rank (M₁ - M₂) := by
    change Matrix.rank (M₁ - M₂)ᵀ = Matrix.rank (M₁ - M₂)
    exact Matrix.rank_transpose (M₁ - M₂)
  rw [hdom, hrange] at hrk
  change Module.finrank F (LinearMap.ker (M₁ - M₂)ᵀ.mulVecLin) = I.card - Matrix.rank (M₁ - M₂)
  omega

end PivotRankIntersection

end Submodule

/-! ### 4. Linearized-Polynomial MRD Subspace Codes and Grassmann Power Bounds -/

namespace Submodule

open scoped Matrix

private lemma exists_submodule_matrix_rank_ge_of_le (F : Type*) [Field F] [Finite F]
    {a b s : ℕ} (hab : a ≤ b) (hs : s < a) :
    ∃ C : Submodule F (Matrix (Fin a) (Fin b) F),
      Module.finrank F C = b * (a - s) ∧ ∀ M ∈ C, M ≠ 0 → s + 1 ≤ Matrix.rank M := by
  classical
  let _ := Fintype.ofFinite F
  have hb_pos : 1 ≤ b := by omega
  obtain ⟨E, _, _, _, hfinE⟩ := Projectivization.exists_finiteField_extension_finrank F hb_pos
  have _ : Module.Finite F E := Module.finite_of_finrank_pos (hfinE ▸ hb_pos)
  let bE : Module.Basis (Fin b) F E := Module.finBasisOfFinrankEq F E hfinE
  let emb : Fin a ↪ Fin b :=
    ⟨fun i ↦ ⟨i.1, lt_of_lt_of_le i.isLt hab⟩,
      fun _ _ h ↦ Fin.ext (by simpa using congrArg Fin.val h)⟩
  let ι : (Fin a → F) →ₗ[F] E := (Pi.basisFun F (Fin a)).constr F fun i ↦ bE (emb i)
  have hι_apply : ∀ x : Fin a → F, ι x = ∑ i : Fin a, x i • bE (emb i) := fun x ↦ by
    have hx : x = ∑ i : Fin a, x i • Pi.single i (1 : F) := by
      ext i'; simp [Finset.sum_apply, Pi.single_apply]
    conv_lhs => rw [hx]
    simp [ι]
  have hι_inj : Function.Injective ι := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro x hx
    rw [LinearMap.mem_ker, hι_apply] at hx
    ext i
    have hcoord := congrArg (fun y ↦ bE.equivFun y (emb i)) hx
    simp only [map_sum, map_smul, map_zero, Finset.sum_apply, Pi.smul_apply, Pi.zero_apply,
      smul_eq_mul] at hcoord
    rw [Finset.sum_eq_single i] at hcoord
    · simpa [bE.equivFun_self] using hcoord
    · intro i' _ hne
      have hemb : emb i' ≠ emb i := emb.injective.ne hne
      simp [bE.equivFun_self, hemb]
    · exact fun h ↦ (h (Finset.mem_univ i)).elim
  let ψ : E ≃ₗ[F] (Fin b → F) := bE.equivFun
  let q := Nat.card F
  have hq : 1 < q := Finite.one_lt_card
  let polyOf : (Fin (a - s) → E) → Polynomial E := fun c ↦
    ∑ j : Fin (a - s), Polynomial.C (c j) * Polynomial.X ^ (q ^ j.1)
  have heval_poly : ∀ (c : Fin (a - s) → E) (y : E),
      (polyOf c).eval y = ∑ j : Fin (a - s), c j * y ^ (q ^ j.1) := fun c y ↦ by
    dsimp only [polyOf]
    rw [← Polynomial.coe_evalRingHom, map_sum]
    simp
  have hpoly_lin : ∀ c, (polyOf c).IsQLinearized q := fun c ↦
    Finset.sum_induction (fun j ↦ Polynomial.C (c j) * Polynomial.X ^ (q ^ j.1))
      (fun p : Polynomial E ↦ p.IsQLinearized q) (fun _ _ ha hb ↦ ha.add hb)
      (Polynomial.IsQLinearized.zero q) fun j _ ↦ Polynomial.IsQLinearized.C_mul_X_pow q j.1 (c j)
  let Φ : (Fin (a - s) → E) →ₗ[F] ((Fin a → F) →ₗ[F] (Fin b → F)) :=
    { toFun := fun c ↦ ψ.toLinearMap.comp ((hpoly_lin c).evalLinearMap.comp ι)
      map_add' := fun c₁ c₂ ↦ by
        refine LinearMap.ext fun x ↦ ?_
        simp only [LinearMap.comp_apply, LinearEquiv.coe_coe,
          Polynomial.IsQLinearized.evalLinearMap_apply, LinearMap.add_apply]
        rw [← map_add ψ]
        congr 1
        rw [heval_poly, heval_poly, heval_poly, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        simp only [Pi.add_apply]
        ring
      map_smul' := fun α c ↦ by
        refine LinearMap.ext fun x ↦ ?_
        simp only [LinearMap.comp_apply, LinearEquiv.coe_coe,
          Polynomial.IsQLinearized.evalLinearMap_apply, LinearMap.smul_apply, RingHom.id_apply]
        rw [← map_smul ψ]
        congr 1
        rw [heval_poly, heval_poly, Finset.smul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        simp only [Pi.smul_apply]
        rw [Algebra.smul_def (R := F) α (c j), Algebra.smul_def (R := F) α (c j * _), mul_assoc] }
  let toMat : ((Fin a → F) →ₗ[F] (Fin b → F)) ≃ₗ[F] Matrix (Fin a) (Fin b) F :=
    LinearMap.toMatrix'.trans (Matrix.transposeLinearEquiv (Fin b) (Fin a) F F)
  let T : (Fin (a - s) → E) →ₗ[F] Matrix (Fin a) (Fin b) F := toMat.toLinearMap.comp Φ
  have hrank_T : ∀ c : Fin (a - s) → E, c ≠ 0 → s + 1 ≤ Matrix.rank (T c) := by
    intro c hc
    obtain ⟨j₀, hj₀⟩ := Function.ne_iff.mp hc
    have hP_ne : polyOf c ≠ 0 := fun h0 ↦ by
      have hcoeff := congrArg (fun p : Polynomial E ↦ p.coeff (q ^ j₀.1)) h0
      rw [Polynomial.coeff_zero, Polynomial.finsetSum_coeff, Finset.sum_eq_single j₀] at hcoeff
      · exact hj₀ (by simpa using hcoeff)
      · intro j _ hne
        rw [Polynomial.coeff_C_mul_X_pow, ite_eq_right]
        exact fun heq ↦ hne (Fin.ext (Nat.pow_right_injective hq heq.symm))
      · exact fun h ↦ (h (Finset.mem_univ _)).elim
    have hP_deg : (polyOf c).natDegree ≤ q ^ (a - s - 1) := (Polynomial.natDegree_sum_le _ _).trans
      (Finset.sup_le fun j _ ↦
        (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (Nat.pow_le_pow_right hq.le (by omega)))
    let K : Submodule F (Fin a → F) := LinearMap.ker (Φ c)
    let K_E : Submodule F E := K.map ι
    have hK_dim : Module.finrank F K_E = Module.finrank F K :=
      (Submodule.equivMapOfInjective ι hι_inj K).symm.finrank_eq
    have hKE_sub : K_E ≤ (hpoly_lin c).rootSubmodule := by
      rintro _ ⟨x, hx, rfl⟩
      rw [Polynomial.IsQLinearized.mem_rootSubmodule]
      have hx0 : ψ ((hpoly_lin c).evalLinearMap (ι x)) = 0 := LinearMap.mem_ker.mp hx
      simpa using ψ.injective (hx0.trans (map_zero ψ).symm)
    have _ : Module.Finite F K_E := Module.Finite.of_injective K_E.subtype Subtype.val_injective
    have _ : Finite K_E := Module.finite_of_finite F
    let _ : Fintype K_E := Fintype.ofFinite K_E
    let rootsSet : Finset E := Finset.univ.image (Subtype.val : K_E → E)
    have hroots_card : rootsSet.card = q ^ Module.finrank F K := by
      rw [Finset.card_image_of_injective _ Subtype.val_injective, Finset.card_univ,
        Module.card_eq_pow_finrank (K := F) (V := K_E), hK_dim, ← Nat.card_eq_fintype_card]
    have hsub_roots : rootsSet.val ⊆ (polyOf c).roots := fun y hy ↦ by
      obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_val.mp hy)
      rw [Polynomial.mem_roots hP_ne, Polynomial.IsRoot.def,
        ← (hpoly_lin c).mem_rootSubmodule]
      exact hKE_sub u.2
    have hpow_le : q ^ Module.finrank F K ≤ q ^ (a - s - 1) := by
      rw [← hroots_card]
      exact ((Multiset.card_le_card (Finset.val_le_iff_val_subset.mpr hsub_roots)).trans
        (Polynomial.card_roots' (polyOf c))).trans hP_deg
    have hker_le : Module.finrank F (LinearMap.ker (Φ c)) ≤ a - s - 1 := by
      by_contra! hgt
      exact (Nat.pow_lt_pow_right hq hgt).not_ge hpow_le
    have hrn := LinearMap.finrank_range_add_finrank_ker (Φ c)
    rw [Module.finrank_fin_fun] at hrn
    have hT_rank : Matrix.rank (T c) = Module.finrank F (LinearMap.range (Φ c)) := by
      change Matrix.rank (LinearMap.toMatrix' (Φ c))ᵀ = Module.finrank F (LinearMap.range (Φ c))
      rw [Matrix.rank_transpose, Matrix.rank, ← Matrix.toLin'_apply', Matrix.toLin'_toMatrix']
    rw [hT_rank]
    omega
  have hT_inj : Function.Injective T := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro c hc
    by_contra hc0
    have hge := hrank_T c hc0
    rw [LinearMap.mem_ker.mp hc, Matrix.rank_zero] at hge
    omega
  refine ⟨LinearMap.range T, ?_, ?_⟩
  · rw [LinearMap.finrank_range_of_inj hT_inj, Module.finrank_pi_fintype, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, smul_eq_mul, hfinE, mul_comm]
  · rintro _ ⟨c, rfl⟩ hne
    have hc0 : c ≠ 0 := fun h ↦ hne (by rw [h, map_zero])
    exact hrank_T c hc0

/-- **MRD matrix subspace code existence**: for any finite field `F` and `s ≤ min a b`, there
exists an `F`-subspace `C ≤ Matrix (Fin a) (Fin b) F` of dimension `max a b * (min a b - s)` in
which every nonzero matrix has rank at least `s + 1`. -/
theorem exists_submodule_matrix_rank_ge (F : Type*) [Field F] [Finite F] {a b s : ℕ}
    (hs : s ≤ min a b) :
    ∃ C : Submodule F (Matrix (Fin a) (Fin b) F),
      Module.finrank F C = max a b * (min a b - s) ∧ ∀ M ∈ C, M ≠ 0 → s + 1 ≤ Matrix.rank M := by
  rcases eq_or_lt_of_le hs with rfl | hlt
  · exact ⟨⊥, by simp, fun M hM hne ↦ absurd ((Submodule.mem_bot F).mp hM) hne⟩
  · have hlt_a : s < a := lt_of_lt_of_le hlt (min_le_left _ _)
    have hlt_b : s < b := lt_of_lt_of_le hlt (min_le_right _ _)
    rcases le_total a b with hab | hba
    · obtain ⟨C, hdim, hrk⟩ := exists_submodule_matrix_rank_ge_of_le F hab hlt_a
      rw [max_eq_right hab, min_eq_left hab]
      exact ⟨C, hdim, hrk⟩
    · obtain ⟨C', hdim, hrk⟩ := exists_submodule_matrix_rank_ge_of_le F hba hlt_b
      let e := Matrix.transposeLinearEquiv (Fin b) (Fin a) F F
      refine ⟨C'.map e.toLinearMap, ?_, ?_⟩
      · rw [(Submodule.equivMapOfInjective e.toLinearMap e.injective C').symm.finrank_eq, hdim,
          max_eq_left hba, min_eq_right hba]
      · rintro _ ⟨M, hM, rfl⟩ hne
        have hM0 : M ≠ 0 := fun h ↦ hne (by rw [h, map_zero])
        simpa [e, Matrix.transposeLinearEquiv_apply, Matrix.rank_transpose] using hrk M hM hM0

end Submodule

/-! ### 5. Grassmann Distance-Power Coloring Bounds and Concrete Witnesses -/

namespace SimpleGraph

private lemma reindex_graphMatrixOfPivot_congr {F : Type*} [DivisionRing F] {n k : ℕ}
    (I₁ I₂ : Finset (Fin n)) (hI : I₁ = I₂) (W : Submodule F (Fin n → F))
    (hW₁ : Submodule.pivotSet W = I₁) (hW₂ : Submodule.pivotSet W = I₂)
    (eP : ∀ I : Finset (Fin n), I.card = k → {j : Fin n // j ∈ I} ≃ Fin k)
    (eC : ∀ I : Finset (Fin n), I.card = k → {j : Fin n // j ∉ I} ≃ Fin (n - k))
    (h₁ : I₁.card = k) (h₂ : I₂.card = k) :
    (Submodule.graphMatrixOfPivot I₁ W hW₁).reindex (eP I₁ h₁) (eC I₁ h₁) =
      (Submodule.graphMatrixOfPivot I₂ W hW₂).reindex (eP I₂ h₂) (eC I₂ h₂) := by
  subst hI
  rfl

private lemma colorable_grassmannGraph_fin_graphPower_mul_of_johnson (F : Type*) [Field F]
    [Finite F] {n k s c : ℕ} (hs : s ≤ min k (n - k))
    (hJ : ((johnsonGraph (Fin n) k).graphPower s).Colorable c) :
    ((grassmannGraph F (Fin n → F) k).graphPower s).Colorable
      (c * Nat.card F ^ (s * max k (n - k))) := by
  classical
  let _ := Fintype.ofFinite F
  obtain ⟨C, hC_dim, hC_rk⟩ := Submodule.exists_submodule_matrix_rank_ge F (a := k) (b := n - k) hs
  let M_space := Matrix (Fin k) (Fin (n - k)) F
  let Q := M_space ⧸ C
  have _ : Finite M_space := Pi.finite
  have _ : Finite Q := Quotient.finite _
  let _ : Fintype Q := Fintype.ofFinite Q
  have hM_dim : Module.finrank F M_space = k * (n - k) := by
    change Module.finrank F (Fin k → Fin (n - k) → F) = k * (n - k)
    rw [Module.finrank_pi_fintype]
    simp
  have hQ_dim : Module.finrank F Q = s * max k (n - k) := by
    have hquot := Submodule.finrank_quotient_add_finrank C
    rw [hM_dim, hC_dim] at hquot
    have hprod : k * (n - k) = max k (n - k) * min k (n - k) := by
      rcases le_total k (n - k) with h | h <;> simp [h, mul_comm]
    have hmin_sub : max k (n - k) * (min k (n - k) - s) + s * max k (n - k) = k * (n - k) := by
      rw [hprod]
      calc max k (n - k) * (min k (n - k) - s) + s * max k (n - k)
          = max k (n - k) * (min k (n - k) - s) + max k (n - k) * s := by rw [mul_comm s]
        _ = max k (n - k) * (min k (n - k) - s + s) := (mul_add _ _ _).symm
        _ = max k (n - k) * min k (n - k) := by rw [Nat.sub_add_cancel hs]
    rw [← hmin_sub, add_comm (max k (n - k) * (min k (n - k) - s))] at hquot
    exact Nat.add_right_cancel hquot
  have hQ_card : Fintype.card Q = Nat.card F ^ (s * max k (n - k)) := by
    rw [Module.card_eq_pow_finrank (K := F) (V := Q), hQ_dim, ← Nat.card_eq_fintype_card]
  have hprod_card : Fintype.card (Fin c × Q) = c * Nat.card F ^ (s * max k (n - k)) := by
    rw [Fintype.card_prod, Fintype.card_fin, hQ_card]
  let cJ := hJ.some
  let pivCard : {W : Submodule F (Fin n → F) // Module.finrank F W = k} →
      {S : Finset (Fin n) // S.card = k} := fun W ↦
    ⟨Submodule.pivotSet W.1, (Submodule.card_pivotSet_eq_finrank W.1).trans W.2⟩
  let ePivot : ∀ I : Finset (Fin n), I.card = k → {j : Fin n // j ∈ I} ≃ Fin k :=
    fun I hI ↦ Fintype.equivFinOfCardEq (by simp [hI])
  let eCompl : ∀ I : Finset (Fin n), I.card = k → {j : Fin n // j ∉ I} ≃ Fin (n - k) :=
    fun I hI ↦ Fintype.equivFinOfCardEq (by
      rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_coe, hI])
  let matOf : {W : Submodule F (Fin n → F) // Module.finrank F W = k} → M_space := fun W ↦
    let I := Submodule.pivotSet W.1
    have hI : I.card = k := (Submodule.card_pivotSet_eq_finrank W.1).trans W.2
    (Submodule.graphMatrixOfPivot I W.1 rfl).reindex (ePivot I hI) (eCompl I hI)
  let col : {W : Submodule F (Fin n → F) // Module.finrank F W = k} → Fin c × Q := fun W ↦
    (cJ (pivCard W), Submodule.Quotient.mk (matOf W))
  refine hprod_card ▸ (Coloring.mk col ?_).colorable
  intro W₁ W₂ hadj heq
  rw [graphPower_grassmannGraph_adj_iff] at hadj
  obtain ⟨hne, hle_dim⟩ := hadj
  have hcJ_eq : cJ (pivCard W₁) = cJ (pivCard W₂) := congrArg Prod.fst heq
  have hnadj_J : ¬ ((johnsonGraph (Fin n) k).graphPower s).Adj (pivCard W₁) (pivCard W₂) :=
    fun hadjJ ↦ cJ.valid hadjJ hcJ_eq
  rw [graphPower_johnsonGraph_adj_iff] at hnadj_J
  have hinter_le : Module.finrank F ↥(W₁.1 ⊓ W₂.1) ≤
      ((pivCard W₁).1 ∩ (pivCard W₂).1).card :=
    Submodule.finrank_inf_le_card_inter_pivotSet W₁.1 W₂.1
  have hpiv_eq : pivCard W₁ = pivCard W₂ := by
    by_contra hne_piv
    exact hnadj_J ⟨hne_piv, by omega⟩
  have hI_eq : Submodule.pivotSet W₁.1 = Submodule.pivotSet W₂.1 := congrArg Subtype.val hpiv_eq
  let I := Submodule.pivotSet W₁.1
  have hI₁ : Submodule.pivotSet W₁.1 = I := rfl
  have hI₂ : Submodule.pivotSet W₂.1 = I := hI_eq.symm
  have hI_card : I.card = k := (Submodule.card_pivotSet_eq_finrank W₁.1).trans W₁.2
  let M₁ := Submodule.graphMatrixOfPivot I W₁.1 hI₁
  let M₂ := Submodule.graphMatrixOfPivot I W₂.1 hI₂
  have hmat₁ : matOf W₁ = M₁.reindex (ePivot I hI_card) (eCompl I hI_card) := rfl
  have hmat₂ : matOf W₂ = M₂.reindex (ePivot I hI_card) (eCompl I hI_card) :=
    reindex_graphMatrixOfPivot_congr (Submodule.pivotSet W₂.1) I hI_eq.symm W₂.1 rfl hI₂
      ePivot eCompl ((Submodule.card_pivotSet_eq_finrank W₂.1).trans W₂.2) hI_card
  have hq_eq : Submodule.Quotient.mk (matOf W₁) = Submodule.Quotient.mk (matOf W₂) :=
    congrArg Prod.snd heq
  rw [Submodule.Quotient.eq] at hq_eq
  have hdiff_ne : matOf W₁ - matOf W₂ ≠ 0 := by
    intro h0
    rw [sub_eq_zero, hmat₁, hmat₂] at h0
    have hM_eq : M₁ = M₂ := (Matrix.reindex (ePivot I hI_card) (eCompl I hI_card)).injective h0
    exact hne (Subtype.ext ((Submodule.eq_iff_graphMatrixOfPivot_eq I hI₁ hI₂).mpr hM_eq))
  have hrk_ge := hC_rk (matOf W₁ - matOf W₂) hq_eq hdiff_ne
  have hdiff_mat : matOf W₁ - matOf W₂ =
      (M₁ - M₂).reindex (ePivot I hI_card) (eCompl I hI_card) := by
    rw [hmat₁, hmat₂]
    rfl
  rw [hdiff_mat, Matrix.rank_reindex] at hrk_ge
  have hfin_inf := Submodule.finrank_inf_eq_sub_rank_graphMatrixOfPivot I hI₁ hI₂
  change Module.finrank F ↥(W₁.1 ⊓ W₂.1) = I.card - Matrix.rank (M₁ - M₂) at hfin_inf
  rw [hI_card] at hfin_inf
  rw [hfin_inf] at hle_dim
  have hrk_le : Matrix.rank (M₁ - M₂) ≤ k := by
    rw [← hI_card, ← Fintype.card_coe I]
    exact Matrix.rank_le_card_height (M₁ - M₂)
  have hs_le_k : s ≤ k := hs.trans (min_le_left _ _)
  omega

/-- **Quotient product coloring of Grassmann distance powers**: if `k ≤ Module.finrank F V`,
`s ≤ min k (Module.finrank F V - k)`, and the Johnson power `J(n, k)^s` is `c`-colorable, then
`J_q(V, k)^s` is `(c * q ^ (s * max k (n - k)))`-colorable. -/
theorem colorable_grassmannGraph_graphPower_mul_of_johnson {F V : Type*} [Field F] [Finite F]
    [AddCommGroup V] [Module F V] {k s c : ℕ} (hk : k ≤ Module.finrank F V)
    (hs : s ≤ min k (Module.finrank F V - k))
    (hJ : ((johnsonGraph (Fin (Module.finrank F V)) k).graphPower s).Colorable c) :
    ((grassmannGraph F V k).graphPower s).Colorable
      (c * Nat.card F ^ (s * max k (Module.finrank F V - k))) := by
  rcases Nat.eq_zero_or_pos (Module.finrank F V) with h0 | hpos
  · have hk0 : k = 0 := by omega
    have hs0 : s = 0 := by have := hs; rw [h0, hk0] at this; omega
    subst hk0; subst hs0
    have hc_pos : 1 ≤ c := by
      have hc0 : 0 < c := Fin.pos (hJ.some ⟨∅, rfl⟩)
      exact hc0
    rw [graphPower_zero, zero_mul, pow_zero, mul_one]
    have hbot1 : (⊥ : SimpleGraph {W : Submodule F V // Module.finrank F W = 0}).Colorable 1 :=
      ⟨Coloring.mk (fun _ ↦ 0) fun h ↦ absurd h (by simp)⟩
    exact hbot1.mono hc_pos
  · have _ : FiniteDimensional F V := Module.finite_of_finrank_pos hpos
    let e : V ≃ₗ[F] (Fin (Module.finrank F V) → F) :=
      LinearEquiv.ofFinrankEq V (Fin (Module.finrank F V) → F) (by simp)
    let iso : (grassmannGraph F V k).graphPower s ≃g
        (grassmannGraph F (Fin (Module.finrank F V) → F) k).graphPower s :=
      (e.grassmannGraphIso k).graphPower s
    exact (colorable_grassmannGraph_fin_graphPower_mul_of_johnson F hs hJ).of_hom iso.toHom

/-- **Prime-moment MRD coloring bound for Grassmann distance powers**: whenever `p` is prime,
`Module.finrank F V ≤ p`, `s < p`, and `s ≤ min k (Module.finrank F V - k)`, the distance power
`(grassmannGraph F V k).graphPower s` is `(p ^ s * |F| ^ (s * max k (n - k)))`-colorable. -/
theorem colorable_grassmannGraph_graphPower_of_prime {F V : Type*} [Field F] [Finite F]
    [AddCommGroup V] [Module F V] {k s p : ℕ} (hp : p.Prime)
    (hnp : Module.finrank F V ≤ p) (hsp : s < p)
    (hs : s ≤ min k (Module.finrank F V - k)) :
    ((grassmannGraph F V k).graphPower s).Colorable
      (p ^ s * Nat.card F ^ (s * max k (Module.finrank F V - k))) := by
  rcases Nat.eq_zero_or_pos s with rfl | hs_pos
  · rw [graphPower_zero, pow_zero, zero_mul, pow_zero, mul_one]
    exact ⟨Coloring.mk (fun _ ↦ 0) fun h ↦ absurd h (by simp)⟩
  · have hk : k ≤ Module.finrank F V := by
      have h1 : 1 ≤ min k (Module.finrank F V - k) := hs_pos.trans_le hs
      omega
    exact colorable_grassmannGraph_graphPower_mul_of_johnson hk hs
      (colorable_johnsonGraph_graphPower_of_prime hp hnp hsp)

/-- **Prime-moment Gaussian-binomial chromatic bound for Grassmann distance powers**:
whenever `p` is prime, `Module.finrank F V ≤ p`, `s < p`, and
`s ≤ min k (Module.finrank F V - k)`,
`χ((grassmannGraph F V k).graphPower s) ≤ p ^ s * qBinom (Nat.card F) (max k (n - k) + s) s`. -/
theorem chromaticNumber_grassmannGraph_graphPower_le_of_prime {F V : Type*} [Field F] [Finite F]
    [AddCommGroup V] [Module F V] {k s p : ℕ} (hp : p.Prime)
    (hnp : Module.finrank F V ≤ p) (hsp : s < p)
    (hs : s ≤ min k (Module.finrank F V - k)) :
    ((grassmannGraph F V k).graphPower s).chromaticNumber ≤
      ((p ^ s * qBinom (Nat.card F) (max k (Module.finrank F V - k) + s) s : ℕ) : ℕ∞) := by
  have hpow_le : Nat.card F ^ (s * max k (Module.finrank F V - k)) ≤
      qBinom (Nat.card F) (max k (Module.finrank F V - k) + s) s := by
    have hq2 : 2 ≤ Nat.card F := Finite.one_lt_card
    have hreal := natCast_pow_mul_sub_le_qBinom hq2
      (n := max k (Module.finrank F V - k) + s) (r := s) (Nat.le_add_left s _)
    rw [Nat.add_sub_cancel] at hreal
    exact_mod_cast hreal
  exact ((colorable_grassmannGraph_graphPower_of_prime hp hnp hsp hs).mono
    (Nat.mul_le_mul_left (p ^ s) hpow_le)).chromaticNumber_le

/-- **Asymptotic colorability bound for Grassmann distance powers**: for fixed `s` and
`ε > 0`, there exists `N` (independent of `q`, `F`, `V`, `k`) such that for all `n ≥ N`,
`s < min k (n - k)`, and every `n`-dimensional space `V` over a finite field `F`,
`(grassmannGraph F V k).graphPower s` is `M`-colorable for some
`M ≤ (1 + ε) * n ^ s * qBinom (Nat.card F) (max k (n - k) + s) s`. -/
theorem exists_colorable_grassmannGraph_graphPower_asymptotic (s : ℕ) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ k : ℕ, s < min k (n - k) →
      ∀ (F V : Type*), [Field F] → [Finite F] → [AddCommGroup V] → [Module F V] →
        Module.finrank F V = n →
        ∃ M : ℕ, (M : ℝ) ≤
            (1 + ε) * (n : ℝ) ^ s * qBinom (Nat.card F) (max k (n - k) + s) s ∧
          ((grassmannGraph F V k).graphPower s).Colorable M := by
  have htend : Filter.Tendsto (fun x : ℝ ↦ (1 + x) ^ s) (nhds 0) (nhds 1) := by
    simpa using (Continuous.tendsto (by continuity : Continuous fun x : ℝ ↦ (1 + x) ^ s) 0)
  have hev : ∀ᶠ x : ℝ in nhds 0, (1 + x) ^ s < 1 + ε :=
    htend.eventually (gt_mem_nhds (by linarith))
  obtain ⟨r, hr_pos, hr_ball⟩ := Metric.eventually_nhds_iff.mp hev
  let δ : ℝ := r / 2
  have hδ_pos : 0 < δ := half_pos hr_pos
  have hpow_lt : (1 + δ) ^ s ≤ 1 + ε := by
    refine (hr_ball ?_).le
    rw [Real.dist_eq, sub_zero, abs_of_pos hδ_pos]
    exact half_lt_self hr_pos
  obtain ⟨N₀, hN₀⟩ := Nat.exists_prime_le_mul_of_pnt hδ_pos
  refine ⟨max N₀ (s + 1), fun n hn k hsk F V _ _ _ _ hV ↦ ?_⟩
  have hnN : N₀ ≤ n := (le_max_left N₀ (s + 1)).trans hn
  obtain ⟨p, hp, hnp, hp_le⟩ := hN₀ n hnN
  have hsp : s < p := lt_of_lt_of_le (by have := le_max_right N₀ (s + 1); omega) hnp
  have hs_le : s ≤ min k (Module.finrank F V - k) := by rw [hV]; exact hsk.le
  refine ⟨p ^ s * qBinom (Nat.card F) (max k (n - k) + s) s, ?_, ?_⟩
  · have hcast : ((p ^ s * qBinom (Nat.card F) (max k (n - k) + s) s : ℕ) : ℝ) =
        (p : ℝ) ^ s * ((qBinom (Nat.card F) (max k (n - k) + s) s : ℕ) : ℝ) := by
      push_cast; rfl
    rw [hcast]
    have hq_nn : (0 : ℝ) ≤ ((qBinom (Nat.card F) (max k (n - k) + s) s : ℕ) : ℝ) :=
      Nat.cast_nonneg _
    have hp_pow : (p : ℝ) ^ s ≤ ((1 + δ) * (n : ℝ)) ^ s :=
      pow_le_pow_left₀ (Nat.cast_nonneg p) hp_le s
    calc (p : ℝ) ^ s * ((qBinom (Nat.card F) (max k (n - k) + s) s : ℕ) : ℝ)
        ≤ ((1 + δ) * (n : ℝ)) ^ s * ((qBinom (Nat.card F) (max k (n - k) + s) s : ℕ) : ℝ) :=
          mul_le_mul_of_nonneg_right hp_pow hq_nn
      _ = (1 + δ) ^ s * (n : ℝ) ^ s * ((qBinom (Nat.card F) (max k (n - k) + s) s : ℕ) : ℝ) := by
          rw [mul_pow]
      _ ≤ (1 + ε) * (n : ℝ) ^ s * ((qBinom (Nat.card F) (max k (n - k) + s) s : ℕ) : ℝ) := by
          apply mul_le_mul_of_nonneg_right _ hq_nn
          exact mul_le_mul_of_nonneg_right hpow_lt (pow_nonneg (Nat.cast_nonneg n) s)
  · rw [← chromaticNumber_le_iff_colorable, ← hV]
    exact chromaticNumber_grassmannGraph_graphPower_le_of_prime hp (hV ▸ hnp) hsp hs_le

/-- **D'haeseleer, Pavese, Santonastaso, and Taranchuk (2026) asymptotic chromatic bounds for
$J_q(n, k)^s$**:
for fixed `s` and `ε > 0`, there exists `N` (independent of `q`) such that for all `n ≥ N`,
`s < min k (n - k)`, and every `n`-dimensional space `V` over a finite field `F`,
$\binom{\max(k, n-k) + s}{s}_q \le \chi(J_q(V, k)^s) \le
(1 + \varepsilon) n^s \binom{\max(k, n-k) + s}{s}_q$. -/
theorem chromaticNumber_grassmannGraph_graphPower_asymptotic_bounds (s : ℕ) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ k : ℕ, s < min k (n - k) →
      ∀ (F V : Type*), [Field F] → [Finite F] → [AddCommGroup V] → [Module F V] →
        Module.finrank F V = n →
        qBinom (Nat.card F) (max k (n - k) + s) s ≤
            ((grassmannGraph F V k).graphPower s).chromaticNumber.toNat ∧
          (((grassmannGraph F V k).graphPower s).chromaticNumber.toNat : ℝ) ≤
            (1 + ε) * (n : ℝ) ^ s * qBinom (Nat.card F) (max k (n - k) + s) s := by
  obtain ⟨N, hN⟩ := exists_colorable_grassmannGraph_graphPower_asymptotic s hε
  refine ⟨N, fun n hn k hsk F V _ _ _ _ hV ↦ ?_⟩
  obtain ⟨M, hM_le, hM_col⟩ := hN n hn k hsk F V hV
  have hchi_le : ((grassmannGraph F V k).graphPower s).chromaticNumber ≤ (M : ℕ∞) :=
    hM_col.chromaticNumber_le
  have hchi_ne : ((grassmannGraph F V k).graphPower s).chromaticNumber ≠ ⊤ :=
    ne_top_of_le_ne_top (ENat.natCast_ne_top M) hchi_le
  have hchi_eq : (((grassmannGraph F V k).graphPower s).chromaticNumber.toNat : ℕ∞) =
      ((grassmannGraph F V k).graphPower s).chromaticNumber := ENat.natCast_toNat hchi_ne
  have hlo_enat :
      ((qBinom (Nat.card F) (max k (n - k) + s) s : ℕ) : ℕ∞) ≤
        ((grassmannGraph F V k).graphPower s).chromaticNumber := by
    simpa [hV] using le_chromaticNumber_grassmannGraph_graphPower (F := F) (V := V) (k := k)
      (s := s) (hV ▸ hsk)
  rw [← hchi_eq, Nat.cast_le] at hlo_enat hchi_le
  refine ⟨hlo_enat, ?_⟩
  exact (Nat.cast_le.mpr hchi_le).trans hM_le

/-- **Fixed-parameter $\Theta(q^{s \max(k, n - k)})$ chromatic order**: for fixed `n, k, s` with
`s < min k (n - k)`, there exist `0 < c₁ ≤ c₂` independent of `F` and `V` such that
`c₁ * q ^ (s * max k (n - k)) ≤ χ(J_q(V, k)^s) ≤ c₂ * q ^ (s * max k (n - k))` for every
`n`-dimensional vector space `V` over a finite field `F` of cardinality `q`. -/
theorem chromaticNumber_grassmannGraph_graphPower_theta {n k s : ℕ}
    (hsk : s < min k (n - k)) :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ c₁ ≤ c₂ ∧
      ∀ (F V : Type*), [Field F] → [Finite F] → [AddCommGroup V] → [Module F V] →
        Module.finrank F V = n →
        c₁ * (Nat.card F : ℝ) ^ (s * max k (n - k)) ≤
            ((grassmannGraph F V k).graphPower s).chromaticNumber.toNat ∧
          (((grassmannGraph F V k).graphPower s).chromaticNumber.toNat : ℝ) ≤
            c₂ * (Nat.card F : ℝ) ^ (s * max k (n - k)) := by
  obtain ⟨p, hnp, hp⟩ := Nat.exists_infinite_primes (max n (s + 1))
  have hnp' : n ≤ p := (le_max_left n (s + 1)).trans hnp
  have hsp : s < p := lt_of_lt_of_le (le_max_right n (s + 1)) hnp
  refine ⟨1, (p : ℝ) ^ s * Real.exp 2, one_pos, ?_, fun F V _ _ _ _ hV ↦ ?_⟩
  · have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hp.one_lt.le
    have hexp1 : (1 : ℝ) ≤ Real.exp 2 := Real.one_le_exp (by norm_num)
    exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ hp1) hexp1
  · have hq2 : 2 ≤ Nat.card F := Finite.one_lt_card
    have hq1 : (1 : ℝ) < (Nat.card F : ℝ) := by exact_mod_cast (by omega : 1 < Nat.card F)
    have hchi_le_enat := chromaticNumber_grassmannGraph_graphPower_le_of_prime (F := F) (V := V)
      hp (hV ▸ hnp') hsp (hV ▸ hsk.le)
    have hchi_ne : ((grassmannGraph F V k).graphPower s).chromaticNumber ≠ ⊤ :=
      ne_top_of_le_ne_top (ENat.natCast_ne_top _) hchi_le_enat
    have hchi_eq : (((grassmannGraph F V k).graphPower s).chromaticNumber.toNat : ℕ∞) =
        ((grassmannGraph F V k).graphPower s).chromaticNumber := ENat.natCast_toNat hchi_ne
    have hlo_enat :
        ((qBinom (Nat.card F) (max k (n - k) + s) s : ℕ) : ℕ∞) ≤
          ((grassmannGraph F V k).graphPower s).chromaticNumber := by
      simpa [hV] using le_chromaticNumber_grassmannGraph_graphPower (F := F) (V := V) (k := k)
        (s := s) (hV ▸ hsk)
    rw [← hchi_eq, Nat.cast_le] at hlo_enat hchi_le_enat
    rw [hV] at hchi_le_enat
    have hpow_le := natCast_pow_mul_sub_le_qBinom hq2
      (n := max k (n - k) + s) (r := s) (Nat.le_add_left s _)
    rw [Nat.add_sub_cancel] at hpow_le
    have hqbin_le := natCast_qBinom_le_qBinomConst_mul_pow hq2
      (n := max k (n - k) + s) (r := s) (Nat.le_add_left s _)
    rw [Nat.add_sub_cancel] at hqbin_le
    have hC_le : qBinomConst (Nat.card F : ℝ) ≤ Real.exp 2 := by
      refine (qBinomConst_le_exp hq1).trans (Real.exp_le_exp.mpr ?_)
      have hqm1 : 0 < (Nat.card F : ℝ) - 1 := by linarith
      rw [div_le_iff₀ (sq_pos_of_pos hqm1)]
      have hq2' : (2 : ℝ) ≤ (Nat.card F : ℝ) := by exact_mod_cast hq2
      nlinarith
    refine ⟨?_, ?_⟩
    · rw [one_mul]
      exact hpow_le.trans (Nat.cast_le.mpr hlo_enat)
    · have hcast_le : (((grassmannGraph F V k).graphPower s).chromaticNumber.toNat : ℝ) ≤
          (p : ℝ) ^ s * ((qBinom (Nat.card F) (max k (n - k) + s) s : ℕ) : ℝ) := by
        exact_mod_cast hchi_le_enat
      calc (((grassmannGraph F V k).graphPower s).chromaticNumber.toNat : ℝ)
          ≤ (p : ℝ) ^ s * ((qBinom (Nat.card F) (max k (n - k) + s) s : ℕ) : ℝ) := hcast_le
        _ ≤ (p : ℝ) ^ s * (qBinomConst (Nat.card F : ℝ) *
              (Nat.card F : ℝ) ^ (s * max k (n - k))) :=
            mul_le_mul_of_nonneg_left hqbin_le (pow_nonneg (Nat.cast_nonneg p) s)
        _ ≤ (p : ℝ) ^ s * (Real.exp 2 * (Nat.card F : ℝ) ^ (s * max k (n - k))) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right hC_le (pow_nonneg (Nat.cast_nonneg _) _))
              (pow_nonneg (Nat.cast_nonneg p) s)
        _ = (p : ℝ) ^ s * Real.exp 2 * (Nat.card F : ℝ) ^ (s * max k (n - k)) := by ring

/-- **Exact $10 q^6$ colorability of $J_q(6, 3)^2$**: for any finite field `F` of order `q` and
any $6$-dimensional `F`-vector space `V`, `(grassmannGraph F V 3).graphPower 2` is
`(10 * q ^ 6)`-colorable. -/
theorem colorable_grassmannGraph_fin_six_three_graphPower_two {F V : Type*} [Field F] [Finite F]
    [AddCommGroup V] [Module F V] (hV : Module.finrank F V = 6) :
    ((grassmannGraph F V 3).graphPower 2).Colorable (10 * Nat.card F ^ 6) := by
  have h := colorable_grassmannGraph_graphPower_mul_of_johnson (F := F) (V := V)
    (k := 3) (s := 2) (c := 10) (by rw [hV]; decide) (by rw [hV]; decide)
    (by rw [hV]; exact colorable_johnsonGraph_fin_six_three_graphPower_two)
  simpa [hV] using h

/-- **Exact $10 q^6$ chromatic upper bound for $J_q(6, 3)^2$**: for any finite field `F` of order
`q` and any $6$-dimensional `F`-vector space `V`,
`((grassmannGraph F V 3).graphPower 2).chromaticNumber ≤ (10 * q ^ 6 : ℕ)`. -/
theorem chromaticNumber_grassmannGraph_fin_six_three_graphPower_two_le {F V : Type*} [Field F]
    [Finite F] [AddCommGroup V] [Module F V] (hV : Module.finrank F V = 6) :
    ((grassmannGraph F V 3).graphPower 2).chromaticNumber ≤ ((10 * Nat.card F ^ 6 : ℕ) : ℕ∞) :=
  (colorable_grassmannGraph_fin_six_three_graphPower_two hV).chromaticNumber_le

section Witnesses

/-- Positive witness: `((johnsonGraph (Fin 4) 2).graphPower 1)` is `5`-colorable by prime-moment
coloring at `p = 5`. -/
theorem colorable_johnsonGraph_fin_four_two_graphPower_one :
    ((johnsonGraph (Fin 4) 2).graphPower 1).Colorable 5 := by
  simpa using colorable_johnsonGraph_graphPower_of_prime (n := 4) (k := 2) (s := 1) (p := 5)
    (by decide) (by decide) (by decide)

/-- Positive witness on `ZMod 2`: `155 ≤ χ(J_2(6, 3)^2) ≤ 640`. -/
theorem chromaticNumber_grassmannGraph_zmod_two_fin_six_three_power_two_bounds :
    (155 : ℕ∞) ≤ ((grassmannGraph (ZMod 2) (Fin 6 → ZMod 2) 3).graphPower 2).chromaticNumber ∧
      ((grassmannGraph (ZMod 2) (Fin 6 → ZMod 2) 3).graphPower 2).chromaticNumber ≤ (640 : ℕ∞) := by
  refine ⟨?_, ?_⟩
  · have hlo := le_chromaticNumber_grassmannGraph_graphPower
      (F := ZMod 2) (V := Fin 6 → ZMod 2) (k := 3) (s := 2) (by simp)
    rw [Nat.card_zmod, Module.finrank_fin_fun] at hlo
    simpa [show qBinom 2 5 2 = 155 by decide] using hlo
  · have hhi := chromaticNumber_grassmannGraph_fin_six_three_graphPower_two_le
      (F := ZMod 2) (V := Fin 6 → ZMod 2) (by simp)
    rw [Nat.card_zmod] at hhi
    simpa [show 10 * 2 ^ 6 = 640 by decide] using hhi

/-- Negative sharpness witness for the non-completeness condition `s < min k (n - k)` on
`J_2(4, 2)^3`: at `n = 4, k = 2, s = 3 ≥ min 2 2 = 2`, the graph `J_2(4, 2)^3` is complete on
`qBinom 2 4 2 = 35` vertices so `χ = 35`, whereas `qBinom 2 (2 + 3) 3 = 155 > 35`. -/
theorem not_le_chromaticNumber_grassmannGraph_zmod_two_fin_four_two_power_three :
    ¬ ((qBinom (Nat.card (ZMod 2))
          (max 2 (Module.finrank (ZMod 2) (Fin 4 → ZMod 2) - 2) + 3) 3 : ℕ) : ℕ∞) ≤
        ((grassmannGraph (ZMod 2) (Fin 4 → ZMod 2) 2).graphPower 3).chromaticNumber := by
  classical
  have _ : Finite (Fin 4 → ZMod 2) := inferInstance
  let _ : Fintype {W : Submodule (ZMod 2) (Fin 4 → ZMod 2) // Module.finrank (ZMod 2) W = 2} :=
    Fintype.ofFinite _
  rw [graphPower_grassmannGraph_eq_top_of_le (by simp), chromaticNumber_top,
    ← Nat.card_eq_fintype_card, Submodule.natCard_finrank_eq, Nat.card_zmod,
    Module.finrank_fin_fun, show qBinom 2 4 2 = 35 by decide,
    show max 2 (4 - 2) + 3 = 5 by decide, show qBinom 2 5 3 = 155 by decide]
  decide

end Witnesses

end SimpleGraph
