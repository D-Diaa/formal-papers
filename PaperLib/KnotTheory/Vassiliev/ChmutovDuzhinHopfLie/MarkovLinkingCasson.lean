/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.KnotTheory.Vassiliev.ChmutovDuzhinHopfLie.ConwaySkeinCoefficients

import PaperLib.KnotTheory.PDCode.LinkingNumber.Invariance
import TauCeti.KnotTheory.BraidWord.FreeCancellation.Closure
import TauCeti.KnotTheory.BraidWord.SeifertMatrix.ConnectedSum
import TauCeti.KnotTheory.BraidWord.StrandIncl
import TauCeti.KnotTheory.Markov.Closure
import TauCeti.KnotTheory.Markov.Skein

/-!
# Markov Linking Number, Low-Degree Conway Coefficients, and the Braided Casson Invariant

This module establishes Reidemeister invariance of `OrientedPDCode.doubledTotalLinkingNumber`,
constructs the Markov-invariant `PaperLib.KnotTheory.Vassiliev.braidTotalLinkingNumber` on closed
braids, identifies `conwayCoeff 0` and `conwayCoeff 1` via `MarkovBraid.eq_of_skein` over
`TrivSqZeroExt ℤ ℤ`, proves multiplicativity of the Conway polynomial under
`PaperLib.KnotTheory.Vassiliev.braidConnectedSum`, and establishes the crossing-jump skein
formula, connected-sum additivity, and `(2, 2k + 1)` torus-knot evaluations for `conwayCoeff 2`
(`PaperLib.KnotTheory.Vassiliev.cassonInvariant`). All results are proved under standard Lean
axioms.

## Main definitions

* `PaperLib.KnotTheory.Vassiliev.braidTotalLinkingNumber`: total linking number of a closed braid
  `β : MarkovBraid`, defined as half the doubled total linking number of any closure presentation.
* `PaperLib.KnotTheory.Vassiliev.twoStrandBraid`: canonical `(2, m)` two-strand torus braid
  `⟨1, BraidGroup.sigma (n := 2) 0 ^ m⟩`.
* `PaperLib.KnotTheory.Vassiliev.braidConnectedSum`: braided connected sum `β₁ # β₂` sharing
  one strand.
* `PaperLib.KnotTheory.Vassiliev.cassonInvariant`: braided Casson invariant `conwayCoeff 2 β`.

## Main results

* `PaperLib.KnotTheory.Vassiliev.reidemeisterEquiv_doubledTotalLinkingNumber_eq`: Reidemeister
  invariance of `OrientedPDCode.doubledTotalLinkingNumber`.
* `PaperLib.KnotTheory.Vassiliev.braidTotalLinkingNumber_eq_of_markovEquiv`,
  `PaperLib.KnotTheory.Vassiliev.braidTotalLinkingNumber_eq_zero_of_isKnot`,
  `PaperLib.KnotTheory.Vassiliev.braidTotalLinkingNumber_twoStrand_even`: Markov invariance, knot
  vanishing, and even two-strand torus-link evaluations of `braidTotalLinkingNumber`.
* `PaperLib.KnotTheory.Vassiliev.conwayCoeff_zero_eq`,
  `PaperLib.KnotTheory.Vassiliev.conwayCoeff_one_eq`,
  `PaperLib.KnotTheory.Vassiliev.conwayCoeff_zero_of_isKnot`,
  `PaperLib.KnotTheory.Vassiliev.conwayCoeff_one_of_isKnot`: closed formulas for the degree-`0`
  and degree-`1` Conway coefficients.
* `PaperLib.KnotTheory.Vassiliev.conwayPolynomial_braidConnectedSum`: multiplicativity of the
  Conway polynomial under `braidConnectedSum`.
* `PaperLib.KnotTheory.Vassiliev.conwayCoeff_two_skein`,
  `PaperLib.KnotTheory.Vassiliev.conwayCoeff_two_mul_sigma_sq`,
  `PaperLib.KnotTheory.Vassiliev.conwayCoeff_two_braidConnectedSum`,
  `PaperLib.KnotTheory.Vassiliev.conwayCoeff_two_twoStrand_odd`: crossing-jump skein law,
  single-twist jump, connected-sum additivity, and `(2, 2k + 1)` torus-knot evaluations for the
  Casson invariant.

## References

* [C. Kassel, *Quantum Groups*][Kassel1995] (1995), Graduate Texts in Mathematics 155, Chapters X,
  XX, doi:10.1007/978-1-4612-0783-2, ISBN 0-387-94370-6, MR1321145.
* W. B. R. Lickorish, *An Introduction to Knot Theory*, Graduate Texts in Mathematics 175,
  Springer-Verlag, New York, 1997, Chapters 1, 6, 8.
* J. H. Conway, *An enumeration of knots and links, and some of their algebraic properties*, in
  *Computational Problems in Abstract Algebra (Proc. Conf., Oxford, 1967)*, Pergamon, Oxford,
  1970, pp. 329--358.
* M. Polyak and O. Viro, *Gauss diagram formulas for invariants of links*, Internat. Math. Res.
  Notices (1994), no. 11, pp. 445--453.
* S. Chmutov, S. Duzhin, and J. Mostovoy, *Introduction to Vassiliev Knot Invariants*, Cambridge
  University Press, 2012, Chapters 2--4.
-/

public section

open scoped BigOperators Finset Matrix Polynomial
open TauCeti TauCeti.BraidGroup TauCeti.BraidWord TauCeti.PDCode TauCeti.OrientedPDCode
open Equiv Equiv.Perm

namespace PaperLib.KnotTheory.Vassiliev

open _root_.KnotTheory.Vassiliev

/-! ### 1. Reidemeister Invariance of `doubledTotalLinkingNumber` -/

section ReidemeisterLinking

variable {n m : ℕ}

/-- Reidemeister-equivalent oriented PD-codes have equal doubled total linking numbers. -/
theorem reidemeisterEquiv_doubledTotalLinkingNumber_eq {D : OrientedPDCode n}
    {D' : OrientedPDCode m} (h : ReidemeisterEquiv D D') :
    D.doubledTotalLinkingNumber = D'.doubledTotalLinkingNumber :=
  h.doubledTotalLinkingNumber_eq

private theorem doubledTotalLinkingNumber_adjoinCircle (D : OrientedPDCode n) (o : Bool) :
    (D.adjoinCircle o).doubledTotalLinkingNumber = D.doubledTotalLinkingNumber := by
  have hwr : (D.adjoinCircle o).writhe = D.writhe := by
    rw [OrientedPDCode.writhe_def, OrientedPDCode.writhe_def]
    exact Finset.sum_congr rfl fun i _ ↦ D.crossingSign_adjoinCircle o i
  have h1 := D.writhe_eq_totalSelfWrithe_add_doubledTotalLinkingNumber
  have h2 := (D.adjoinCircle o).writhe_eq_totalSelfWrithe_add_doubledTotalLinkingNumber
  rw [hwr, totalSelfWrithe_adjoinCircle] at h2
  omega

private theorem doubledTotalLinkingNumber_relabel {k : ℕ} (D : OrientedPDCode n)
    (half : Fin (4 * n) ≃ Fin (4 * k)) (cross : Fin n ≃ Fin k) :
    (D.relabel half cross).doubledTotalLinkingNumber = D.doubledTotalLinkingNumber :=
  (IsReidemeisterMove.relabel D half cross).doubledTotalLinkingNumber_eq.symm

end ReidemeisterLinking

/-! ### 2. Braid Total Linking Number and Strand-Permutation Linking Sum -/

section BraidLinking

private theorem doubledTotalLinkingNumber_closure_eq_of_toBraid_eq {n : ℕ}
    {w w' : BraidWord (n + 1)} (h : w.toBraid = w'.toBraid) :
    w.closure.doubledTotalLinkingNumber = w'.closure.doubledTotalLinkingNumber :=
  reidemeisterEquiv_doubledTotalLinkingNumber_eq (reidemeisterEquiv_closure_of_toBraid_eq h)

/-- The total linking number of a closed braid `β`, defined as half the doubled total linking
number of the oriented closure of any representing braid word. -/
noncomputable def braidTotalLinkingNumber (β : MarkovBraid) : ℤ :=
  MarkovBraid.liftWord (fun w ↦ w.closure.doubledTotalLinkingNumber / 2) β

/-- Defining equation for `braidTotalLinkingNumber`. -/
theorem braidTotalLinkingNumber_def (β : MarkovBraid) :
    braidTotalLinkingNumber β =
      MarkovBraid.liftWord (fun w ↦ w.closure.doubledTotalLinkingNumber / 2) β :=
  (rfl)

/-- Any braid word representing `β` computes `braidTotalLinkingNumber β`. -/
theorem braidTotalLinkingNumber_eq_of_toBraid_eq {β : MarkovBraid}
    {w : BraidWord (β.predStrands + 1)} (hw : w.toBraid = β.braid) :
    braidTotalLinkingNumber β = w.closure.doubledTotalLinkingNumber / 2 :=
  MarkovBraid.liftWord_eq_of_toBraid_eq (fun u ↦ u.closure.doubledTotalLinkingNumber / 2)
    (fun h ↦ congrArg (· / 2) (doubledTotalLinkingNumber_closure_eq_of_toBraid_eq h)) hw

/-- Evaluating `braidTotalLinkingNumber` on a braid presented by a word `w`. -/
@[simp]
theorem braidTotalLinkingNumber_mk {n : ℕ} (w : BraidWord (n + 1)) :
    braidTotalLinkingNumber ⟨n, w.toBraid⟩ = w.closure.doubledTotalLinkingNumber / 2 :=
  braidTotalLinkingNumber_eq_of_toBraid_eq rfl

/-- Twice `braidTotalLinkingNumber ⟨n, w.toBraid⟩` equals `w.closure.doubledTotalLinkingNumber`. -/
theorem two_mul_braidTotalLinkingNumber_mk {n : ℕ} (w : BraidWord (n + 1)) :
    2 * braidTotalLinkingNumber ⟨n, w.toBraid⟩ = w.closure.doubledTotalLinkingNumber := by
  rw [braidTotalLinkingNumber_mk]
  obtain ⟨k, hk⟩ := even_doubledTotalLinkingNumber_closure w
  omega

/-- Markov equivalence preserves `braidTotalLinkingNumber`. -/
theorem braidTotalLinkingNumber_eq_of_markovEquiv {β γ : MarkovBraid} (h : MarkovEquiv β γ) :
    braidTotalLinkingNumber β = braidTotalLinkingNumber γ := by
  obtain ⟨w, hw⟩ := BraidWord.toBraid_surjective β.braid
  obtain ⟨w', hw'⟩ := BraidWord.toBraid_surjective γ.braid
  rw [braidTotalLinkingNumber_eq_of_toBraid_eq hw, braidTotalLinkingNumber_eq_of_toBraid_eq hw',
    reidemeisterEquiv_doubledTotalLinkingNumber_eq (h.reidemeisterEquiv_closure hw hw')]

/-- Every knot (`β.componentCount = 1`) has `braidTotalLinkingNumber β = 0`. -/
theorem braidTotalLinkingNumber_eq_zero_of_isKnot {β : MarkovBraid}
    (hβ : β.componentCount = 1) : braidTotalLinkingNumber β = 0 := by
  rcases β with ⟨n, b⟩
  obtain ⟨w, rfl⟩ := toBraid_surjective b
  rw [MarkovBraid.componentCount_eq_orbitCount] at hβ
  have hall := orbitCount_le_one_iff.mp hβ.le
  rw [braidTotalLinkingNumber_mk, doubledTotalLinkingNumber_closure_eq_zero_of_sameCycle w hall]
  rfl

/-- The trivial braid on `n + 1` strands has total linking number `0`. -/
@[simp]
theorem braidTotalLinkingNumber_one (n : ℕ) : braidTotalLinkingNumber ⟨n, 1⟩ = 0 := by
  rw [braidTotalLinkingNumber_eq_of_toBraid_eq (w := ([] : BraidWord (n + 1)))
    (toBraid_nil (n := n + 1)), doubledTotalLinkingNumber_of_zero]
  rfl

/-- Adjoining an uncrossed strand leaves `braidTotalLinkingNumber` unchanged. -/
@[simp]
theorem braidTotalLinkingNumber_strandIncl {n : ℕ} (b : BraidGroup (n + 1)) :
    braidTotalLinkingNumber ⟨n + 1, strandIncl b⟩ = braidTotalLinkingNumber ⟨n, b⟩ := by
  obtain ⟨w, rfl⟩ := toBraid_surjective b
  rw [← toBraid_strandIncl, braidTotalLinkingNumber_mk, braidTotalLinkingNumber_mk,
    closure_strandIncl, doubledTotalLinkingNumber_relabel, doubledTotalLinkingNumber_adjoinCircle]

/-- Canonical `(2, m)` two-strand torus braid `⟨1, σ₀ ^ m⟩`. -/
@[expose]
def twoStrandBraid (m : ℤ) : MarkovBraid :=
  ⟨1, BraidGroup.sigma (n := 2) 0 ^ m⟩

/-- Defining equation for `twoStrandBraid`. -/
theorem twoStrandBraid_def (m : ℤ) :
    twoStrandBraid m = ⟨1, BraidGroup.sigma (n := 2) 0 ^ m⟩ :=
  (rfl)

/-- Strand predecessor count of `twoStrandBraid m`. -/
@[simp]
theorem predStrands_twoStrandBraid (m : ℤ) : (twoStrandBraid m).predStrands = 1 :=
  rfl

/-- Underlying two-strand braid of `twoStrandBraid m`. -/
@[simp]
theorem braid_twoStrandBraid (m : ℤ) :
    (twoStrandBraid m).braid = BraidGroup.sigma (n := 2) 0 ^ m :=
  rfl

private theorem toBraid_replicate_zero (ε : ℤˣ) (r : ℕ) :
    BraidWord.toBraid (n := 2) (List.replicate r ((0 : Fin 1), ε)) =
      (sigma (n := 2) 0 ^ (ε : ℤ)) ^ r := by
  induction r with
  | zero => rw [List.replicate_zero, pow_zero]; exact toBraid_nil (n := 2)
  | succ r ih => rw [List.replicate_succ, toBraid_cons (n := 2), ih, pow_succ']

private theorem braidTotalLinkingNumber_twoStrand_even_aux (ε : ℤˣ) (k : ℕ) :
    braidTotalLinkingNumber (twoStrandBraid (2 * ((ε : ℤ) * (k : ℤ)))) =
      (ε : ℤ) * (k : ℤ) := by
  let w : BraidWord 2 := List.replicate (2 * k) ((0 : Fin 1), ε)
  have hto : w.toBraid = sigma (n := 2) 0 ^ (2 * ((ε : ℤ) * (k : ℤ))) := by
    rw [toBraid_replicate_zero ε (2 * k), ← zpow_natCast, ← zpow_mul]
    exact congrArg (sigma (n := 2) 0 ^ ·) (by push_cast; ring)
  have hperm : permHom 2 w.toBraid = 1 := by
    rw [hto]
    exact mem_pureSubgroup.mp
      ((sigma_zpow_mem_pureSubgroup_iff (n := 2) 0 _).mpr (even_two_mul _))
  have h2 : 2 * braidTotalLinkingNumber (twoStrandBraid (2 * ((ε : ℤ) * (k : ℤ)))) =
      2 * ((ε : ℤ) * (k : ℤ)) := by
    rw [twoStrandBraid_def, ← hto, two_mul_braidTotalLinkingNumber_mk,
      doubledTotalLinkingNumber_closure_replicate ε hperm]
    ring
  omega

/-- Exact total linking number of the even two-strand torus link `twoStrandBraid (2 * m)`:
`lk(β₂(2m)) = m`. -/
@[simp]
theorem braidTotalLinkingNumber_twoStrand_even (m : ℤ) :
    braidTotalLinkingNumber (twoStrandBraid (2 * m)) = m := by
  rcases Int.eq_nat_or_neg m with ⟨k, rfl | rfl⟩
  · simpa using braidTotalLinkingNumber_twoStrand_even_aux 1 k
  · simpa using braidTotalLinkingNumber_twoStrand_even_aux (-1) k

end BraidLinking

/-! ### 3. Low-Degree Conway Coefficients via `MarkovBraid.eq_of_skein` -/

section LowDegreeConway

private theorem braidTotalLinkingNumber_sigma_sub_sigma_inv {n : ℕ} (c : BraidGroup (n + 1))
    (i : Fin n) :
    braidTotalLinkingNumber ⟨n, sigma (n := n + 1) i * c⟩ -
        braidTotalLinkingNumber ⟨n, (sigma (n := n + 1) i)⁻¹ * c⟩ =
      if (permHom (n + 1) c).SameCycle (strand (n := n + 1) i) (strandSucc (n := n + 1) i)
      then 1 else 0 := by
  obtain ⟨w, rfl⟩ := toBraid_surjective c
  have hPos : BraidWord.toBraid (n := n + 1) ((i, (1 : ℤˣ)) :: w) =
      sigma (n := n + 1) i * BraidWord.toBraid (n := n + 1) w := by
    rw [toBraid_cons]; simp
  have hNeg : BraidWord.toBraid (n := n + 1) ((i, (-1 : ℤˣ)) :: w) =
      (sigma (n := n + 1) i)⁻¹ * BraidWord.toBraid (n := n + 1) w := by
    rw [toBraid_cons]; simp
  have h2 : 2 * (braidTotalLinkingNumber ⟨n, sigma (n := n + 1) i * w.toBraid⟩ -
        braidTotalLinkingNumber ⟨n, (sigma (n := n + 1) i)⁻¹ * w.toBraid⟩) =
      if (permHom (n + 1) w.toBraid).SameCycle
          (strand (n := n + 1) i) (strandSucc (n := n + 1) i)
      then 2 else 0 := by
    rw [mul_sub, ← hPos, ← hNeg, two_mul_braidTotalLinkingNumber_mk,
      two_mul_braidTotalLinkingNumber_mk, doubledTotalLinkingNumber_closure_cons_sub w i]
  split_ifs at h2 ⊢ <;> omega

private theorem conwayLowDeg_eq :
    (fun β : MarkovBraid ↦
      TrivSqZeroExt.inl (β.conwayPolynomial.coeff 0) +
        TrivSqZeroExt.inr (β.conwayPolynomial.coeff 1)) =
    (fun β : MarkovBraid ↦
      if β.componentCount = 1 then (1 : TrivSqZeroExt ℤ ℤ)
      else if β.componentCount = 2 then TrivSqZeroExt.inr (braidTotalLinkingNumber β) else 0) := by
  let F : MarkovBraid → TrivSqZeroExt ℤ ℤ := fun β ↦
    TrivSqZeroExt.inl (β.conwayPolynomial.coeff 0) +
      TrivSqZeroExt.inr (β.conwayPolynomial.coeff 1)
  let G : MarkovBraid → TrivSqZeroExt ℤ ℤ := fun β ↦
    if β.componentCount = 1 then (1 : TrivSqZeroExt ℤ ℤ)
    else if β.componentCount = 2 then TrivSqZeroExt.inr (braidTotalLinkingNumber β) else 0
  refine MarkovBraid.eq_of_skein (R := TrivSqZeroExt ℤ ℤ) (M := TrivSqZeroExt ℤ ℤ)
    (1 : (TrivSqZeroExt ℤ ℤ)ˣ) (TrivSqZeroExt.inr 1) 0 (F := F) (G := G)
    (fun _ _ h ↦ by simp only [F, h.conwayPolynomial_eq])
    (fun _ _ h ↦ by simp only [G, h.componentCount_eq, braidTotalLinkingNumber_eq_of_markovEquiv h])
    (fun n c i ↦ ?_) (fun n c i ↦ ?_) (fun n b ↦ ?_) (fun n b ↦ ?_) ?_
  -- Step 1: Skein relation for `F` from `conwayPolynomial_skein`.
  · have hsk := MarkovBraid.conwayPolynomial_skein (n := n) 1 c i
    simp only [one_mul] at hsk
    have hc0 := congrArg (fun p : ℤ[X] ↦ p.coeff 0) hsk
    have hc1 := congrArg (fun p : ℤ[X] ↦ p.coeff 1) hsk
    simp only [Polynomial.coeff_sub, Polynomial.coeff_X_mul_zero, Polynomial.coeff_X_mul] at hc0 hc1
    apply TrivSqZeroExt.ext <;> simp [F, hc0, hc1]
  -- Step 2: Skein relation for `G` via cycle splitting/merging and linking jump.
  · simp only [inv_one, Units.val_one, smul_eq_mul, one_mul]
    let π := permHom (n + 1) c
    let a := strand (n := n + 1) i
    let b := strandSucc (n := n + 1) i
    have hpos_c : MarkovBraid.componentCount ⟨n, sigma (n := n + 1) i * c⟩ =
        orbitCount (Equiv.swap a b * π) := by
      rw [MarkovBraid.componentCount_eq_orbitCount, map_mul, permHom_sigma, transposition_eq_swap]
    have hneg_c : MarkovBraid.componentCount ⟨n, (sigma (n := n + 1) i)⁻¹ * c⟩ =
        MarkovBraid.componentCount ⟨n, sigma (n := n + 1) i * c⟩ := by
      rw [hpos_c, MarkovBraid.componentCount_eq_orbitCount, map_mul, map_inv, permHom_sigma,
        inv_eq_of_mul_eq_one_right (transposition_mul_self (n := n + 1) i), transposition_eq_swap]
    have h0_c : MarkovBraid.componentCount ⟨n, c⟩ = orbitCount π :=
      MarkovBraid.componentCount_eq_orbitCount _
    have hlk := braidTotalLinkingNumber_sigma_sub_sigma_inv c i
    by_cases hsc : π.SameCycle a b
    · have hpos_eq : MarkovBraid.componentCount ⟨n, sigma (n := n + 1) i * c⟩ =
          MarkovBraid.componentCount ⟨n, c⟩ + 1 := by
        rw [hpos_c, orbitCount_swap_mul_of_sameCycle (strand_ne_strandSucc (n := n + 1) i) hsc,
          h0_c]
      rw [ite_eq_left hsc] at hlk
      have hc0_pos : 0 < MarkovBraid.componentCount ⟨n, c⟩ := MarkovBraid.componentCount_pos ⟨n, c⟩
      by_cases h1 : MarkovBraid.componentCount ⟨n, c⟩ = 1
      · simp only [G, hneg_c, hpos_eq, h1, Nat.reduceAdd, OfNat.ofNat_ne_one, ↓reduceIte, mul_one]
        apply TrivSqZeroExt.ext <;> simp [hlk]
      · by_cases h2 : MarkovBraid.componentCount ⟨n, c⟩ = 2
        · simp only [G, hneg_c, hpos_eq, h2, Nat.reduceAdd, OfNat.ofNat_ne_one,
            (by decide : (3 : ℕ) ≠ 2), (by decide : (2 : ℕ) ≠ 1), ↓reduceIte, sub_self,
            TrivSqZeroExt.inr_mul_inr]
        · simp only [G, hneg_c, hpos_eq, show MarkovBraid.componentCount ⟨n, c⟩ + 1 ≠ 1 by omega,
            show MarkovBraid.componentCount ⟨n, c⟩ + 1 ≠ 2 by omega, h1, h2, ↓reduceIte, sub_self,
            mul_zero]
    · have hpos_eq : MarkovBraid.componentCount ⟨n, sigma (n := n + 1) i * c⟩ + 1 =
          MarkovBraid.componentCount ⟨n, c⟩ := by
        rw [hpos_c, orbitCount_swap_mul_add_one_of_not_sameCycle hsc, h0_c]
      rw [ite_eq_right hsc] at hlk
      have hpos_pos : 0 < MarkovBraid.componentCount ⟨n, sigma (n := n + 1) i * c⟩ :=
        MarkovBraid.componentCount_pos _
      have hrhs : TrivSqZeroExt.inr (1 : ℤ) * G ⟨n, c⟩ = 0 := by
        simp only [G, show MarkovBraid.componentCount ⟨n, c⟩ ≠ 1 by omega, ↓reduceIte]
        split_ifs
        · exact TrivSqZeroExt.inr_mul_inr (R := ℤ) (M := ℤ) 1 _
        · exact mul_zero _
      rw [hrhs, sub_eq_zero]
      simp only [G, hneg_c, sub_eq_zero.mp hlk]
  -- Step 3: Split-strand vanishing for `F` and `G`.
  · simp [F]
  · simp only [zero_smul, G, MarkovBraid.componentCount_strandIncl]
    have hpos : 0 < MarkovBraid.componentCount ⟨n, b⟩ := MarkovBraid.componentCount_pos ⟨n, b⟩
    by_cases h1 : MarkovBraid.componentCount ⟨n, b⟩ = 1
    · simp [h1, braidTotalLinkingNumber_eq_zero_of_isKnot h1]
    · simp [show MarkovBraid.componentCount ⟨n, b⟩ ≠ 0 by omega,
        show MarkovBraid.componentCount ⟨n, b⟩ + 1 ≠ 2 by omega]
  -- Step 4: Normalization on the 1-strand unknot.
  · apply TrivSqZeroExt.ext <;> simp [F, G, Polynomial.coeff_one]

/-- Degree-`0` coefficient of the Conway polynomial: `conwayCoeff 0 β = 1` if `β` is a knot
(`β.componentCount = 1`) and `0` otherwise. -/
theorem conwayCoeff_zero_eq (β : MarkovBraid) :
    conwayCoeff 0 β = if β.componentCount = 1 then 1 else 0 := by
  have h := congrArg TrivSqZeroExt.fst (congrFun conwayLowDeg_eq β)
  simp only [TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_inl, TrivSqZeroExt.fst_inr, add_zero] at h
  rw [conwayCoeff_def, h]
  split_ifs <;> simp

/-- Degree-`1` coefficient of the Conway polynomial: `conwayCoeff 1 β = braidTotalLinkingNumber β`
when `β.componentCount = 2`, and `0` otherwise. -/
theorem conwayCoeff_one_eq (β : MarkovBraid) :
    conwayCoeff 1 β = if β.componentCount = 2 then braidTotalLinkingNumber β else 0 := by
  have h := congrArg TrivSqZeroExt.snd (congrFun conwayLowDeg_eq β)
  simp only [TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_inl, TrivSqZeroExt.snd_inr, zero_add] at h
  rw [conwayCoeff_def, h]
  by_cases h1 : β.componentCount = 1
  · simp [h1]
  · by_cases h2 : β.componentCount = 2 <;> simp [h1, h2]

/-- For every knot `β` (`β.componentCount = 1`), `conwayCoeff 0 β = 1`. -/
theorem conwayCoeff_zero_of_isKnot {β : MarkovBraid} (hβ : β.componentCount = 1) :
    conwayCoeff 0 β = 1 := by
  rw [conwayCoeff_zero_eq, ite_eq_left hβ]

/-- For every knot `β` (`β.componentCount = 1`), `conwayCoeff 1 β = 0`. -/
theorem conwayCoeff_one_of_isKnot {β : MarkovBraid} (hβ : β.componentCount = 1) :
    conwayCoeff 1 β = 0 := by
  rw [conwayCoeff_one_eq, ite_eq_right (by omega)]

end LowDegreeConway

/-! ### 4. Braided Connected Sum and Multiplicativity of the Conway Polynomial -/

section ConnectedSum

/-- Braided connected sum `β₁ # β₂` placing `β₁` on strands `0..n` and `β₂` on strands
`n..n+m`, sharing strand `n`. -/
@[expose]
def braidConnectedSum (β₁ β₂ : MarkovBraid) : MarkovBraid :=
  ⟨β₁.predStrands + β₂.predStrands,
    BraidGroup.castAdd β₂.predStrands β₁.braid * BraidGroup.natAdd β₁.predStrands β₂.braid⟩

/-- Defining equation for `braidConnectedSum`. -/
theorem braidConnectedSum_def (β₁ β₂ : MarkovBraid) :
    braidConnectedSum β₁ β₂ =
      ⟨β₁.predStrands + β₂.predStrands,
        BraidGroup.castAdd β₂.predStrands β₁.braid *
          BraidGroup.natAdd β₁.predStrands β₂.braid⟩ :=
  (rfl)

/-- Strand predecessor count of `braidConnectedSum β₁ β₂`. -/
@[simp]
theorem predStrands_braidConnectedSum (β₁ β₂ : MarkovBraid) :
    (braidConnectedSum β₁ β₂).predStrands = β₁.predStrands + β₂.predStrands :=
  rfl

/-- Underlying braid of `braidConnectedSum β₁ β₂`. -/
@[simp]
theorem braid_braidConnectedSum (β₁ β₂ : MarkovBraid) :
    (braidConnectedSum β₁ β₂).braid =
      BraidGroup.castAdd β₂.predStrands β₁.braid * BraidGroup.natAdd β₁.predStrands β₂.braid :=
  rfl

/-- Constructor evaluation of `braidConnectedSum` on explicit strand counts and braids. -/
@[simp]
theorem braidConnectedSum_mk {n m : ℕ} (b₁ : BraidGroup (n + 1)) (b₂ : BraidGroup (m + 1)) :
    braidConnectedSum ⟨n, b₁⟩ ⟨m, b₂⟩ =
      ⟨n + m, BraidGroup.castAdd m b₁ * BraidGroup.natAdd n b₂⟩ :=
  rfl

private theorem seifertConwayMatrix_fromBlocks_zero {R ι κ : Type*} [CommRing R]
    (V : Matrix ι ι R) (W : Matrix κ κ R) :
    (Matrix.fromBlocks V 0 0 W).seifertConwayMatrix =
      Matrix.fromBlocks V.seifertConwayMatrix 0 0 W.seifertConwayMatrix := by
  ext (i | i) (j | j) <;> simp [Matrix.seifertConwayMatrix_apply]

private theorem conwayPolynomial_fromBlocks_zero {R ι κ : Type*} [CommRing R]
    [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (V : Matrix ι ι R) (W : Matrix κ κ R) :
    (Matrix.fromBlocks V 0 0 W).conwayPolynomial = V.conwayPolynomial * W.conwayPolynomial := by
  apply Eq.symm
  rw [Matrix.conwayPolynomial_eq_iff, Polynomial.eval₂_mul, V.eval₂_C_conwayPolynomial,
    W.eval₂_C_conwayPolynomial, Matrix.seifertConwayDeterminant_def,
    Matrix.seifertConwayDeterminant_def, Matrix.seifertConwayDeterminant_def,
    seifertConwayMatrix_fromBlocks_zero, Matrix.det_fromBlocks_zero₂₁]

private theorem forall_level_connectedSum_iff {n m : ℕ}
    (w₁ : BraidWord (n + 1)) (w₂ : BraidWord (m + 1)) :
    (∀ k : Fin (n + m), ∃ x ∈ w₁.connectedSum w₂, x.1 = k) ↔
      (∀ i : Fin n, ∃ x ∈ w₁, x.1 = i) ∧ (∀ j : Fin m, ∃ y ∈ w₂, y.1 = j) := by
  rw [BraidWord.connectedSum_def]
  constructor
  · intro hall
    refine ⟨fun i ↦ ?_, fun j ↦ ?_⟩
    · obtain ⟨x, hx, hxk⟩ := hall (Fin.castAdd m i)
      rcases List.mem_append.mp hx with h1 | h2
      · obtain ⟨y, hy, rfl⟩ := List.mem_map.mp h1
        exact ⟨y, hy, Fin.ext (by simpa [Fin.ext_iff] using hxk)⟩
      · obtain ⟨y, _, rfl⟩ := List.mem_map.mp h2
        exfalso
        have := congrArg Fin.val hxk
        simp only [Fin.val_natAdd, Fin.val_castAdd] at this
        omega
    · obtain ⟨x, hx, hxk⟩ := hall (Fin.natAdd n j)
      rcases List.mem_append.mp hx with h1 | h2
      · obtain ⟨y, _, rfl⟩ := List.mem_map.mp h1
        exfalso
        have := congrArg Fin.val hxk
        simp only [Fin.val_castAdd, Fin.val_natAdd] at this
        omega
      · obtain ⟨y, hy, rfl⟩ := List.mem_map.mp h2
        exact ⟨y, hy, Fin.ext (by simpa [Fin.ext_iff] using hxk)⟩
  · rintro ⟨h1, h2⟩ k
    by_cases hk : k.1 < n
    · obtain ⟨y, hy, hyi⟩ := h1 ⟨k.1, hk⟩
      refine ⟨(Fin.castAdd m y.1, y.2), List.mem_append_left _ (List.mem_map.mpr ⟨y, hy, rfl⟩),
        Fin.ext ?_⟩
      simpa [Fin.ext_iff] using congrArg Fin.val hyi
    · obtain ⟨y, hy, hyj⟩ := h2 ⟨k.1 - n, by omega⟩
      refine ⟨(Fin.natAdd n y.1, y.2), List.mem_append_right _ (List.mem_map.mpr ⟨y, hy, rfl⟩),
        Fin.ext ?_⟩
      have hv := congrArg Fin.val hyj
      simp only [Fin.val_natAdd] at hv ⊢
      omega

/-- Multiplicativity of the Conway polynomial under `braidConnectedSum`. -/
theorem conwayPolynomial_braidConnectedSum (β₁ β₂ : MarkovBraid) :
    (braidConnectedSum β₁ β₂).conwayPolynomial = β₁.conwayPolynomial * β₂.conwayPolynomial := by
  rcases β₁ with ⟨n, b₁⟩
  rcases β₂ with ⟨m, b₂⟩
  obtain ⟨w₁, rfl⟩ := BraidWord.toBraid_surjective b₁
  obtain ⟨w₂, rfl⟩ := BraidWord.toBraid_surjective b₂
  rw [braidConnectedSum_mk, ← BraidWord.toBraid_connectedSum,
    MarkovBraid.conwayPolynomial_mk, MarkovBraid.conwayPolynomial_mk,
    MarkovBraid.conwayPolynomial_mk]
  by_cases h1 : ∀ i : Fin (n + 1 - 1), ∃ x ∈ w₁, x.1 = i
  · by_cases h2 : ∀ j : Fin (m + 1 - 1), ∃ y ∈ w₂, y.1 = j
    · have hall := (forall_level_connectedSum_iff w₁ w₂).mpr ⟨h1, h2⟩
      rw [BraidWord.conwayPolynomial_of_forall _ hall,
        BraidWord.conwayPolynomial_of_forall _ h1,
        BraidWord.conwayPolynomial_of_forall _ h2,
        ← Matrix.conwayPolynomial_submatrix_equiv_self _ (seifertLoopsConnectedSumEquiv w₁ w₂),
        submatrix_seifertMatrix_connectedSum, conwayPolynomial_fromBlocks_zero]
    · have hnot : ¬ ∀ k : Fin (n + m + 1 - 1), ∃ x ∈ w₁.connectedSum w₂, x.1 = k :=
        fun h ↦ h2 ((forall_level_connectedSum_iff w₁ w₂).mp h).2
      rw [BraidWord.conwayPolynomial_def, ite_eq_right hnot,
        BraidWord.conwayPolynomial_def (w := w₂), ite_eq_right h2, mul_zero]
  · have hnot : ¬ ∀ k : Fin (n + m + 1 - 1), ∃ x ∈ w₁.connectedSum w₂, x.1 = k :=
      fun h ↦ h1 ((forall_level_connectedSum_iff w₁ w₂).mp h).1
    rw [BraidWord.conwayPolynomial_def, ite_eq_right hnot,
      BraidWord.conwayPolynomial_def (w := w₁), ite_eq_right h1, zero_mul]

end ConnectedSum

/-! ### 5. The Casson Invariant, Crossing-Jump Skein Relation, and Torus-Knot Evaluations -/

section CassonInvariant

/-- The Casson invariant `a₂(β) := conwayCoeff 2 β` of a closed braid `β`. -/
noncomputable def cassonInvariant (β : MarkovBraid) : ℤ :=
  conwayCoeff 2 β

/-- Defining equation for `cassonInvariant`. -/
theorem cassonInvariant_def (β : MarkovBraid) : cassonInvariant β = conwayCoeff 2 β :=
  (rfl)

/-- Markov equivalence preserves `cassonInvariant`. -/
theorem cassonInvariant_eq_of_markovEquiv {β γ : MarkovBraid} (h : MarkovEquiv β γ) :
    cassonInvariant β = cassonInvariant γ :=
  conwayCoeff_eq_of_markovEquiv h

/-- The trivial braid on `n + 1` strands has Casson invariant `0`. -/
@[simp]
theorem cassonInvariant_one (n : ℕ) : cassonInvariant ⟨n, 1⟩ = 0 := by
  rw [cassonInvariant_def, conwayCoeff_one]
  simp

/-- **Braided Polyak–Viro crossing-jump skein relation**: when smoothing a crossing gives a
`2`-component link `(n, b * c)`, switching that crossing from positive to negative shifts
`conwayCoeff 2` by `braidTotalLinkingNumber ⟨n, b * c⟩`. -/
theorem conwayCoeff_two_skein {n : ℕ} (b c : BraidGroup (n + 1)) (i : Fin n)
    (hc : (⟨n, b * c⟩ : MarkovBraid).componentCount = 2) :
    conwayCoeff 2 ⟨n, b * sigma (n := n + 1) i * c⟩ -
        conwayCoeff 2 ⟨n, b * (sigma (n := n + 1) i)⁻¹ * c⟩ =
      braidTotalLinkingNumber ⟨n, b * c⟩ := by
  rw [conwayCoeff_skein_succ 1 b c i, conwayCoeff_one_eq, ite_eq_left hc]

/-- Crossing-change formula for `b * σᵢ²`: for any knot `⟨n, b⟩`,
`c₂(b * σᵢ²) = c₂(b) + lk(b * σᵢ)`. -/
theorem conwayCoeff_two_mul_sigma_sq {n : ℕ} {b : BraidGroup (n + 1)}
    (hb : (⟨n, b⟩ : MarkovBraid).componentCount = 1) (i : Fin n) :
    conwayCoeff 2 ⟨n, b * sigma (n := n + 1) i ^ 2⟩ =
      conwayCoeff 2 ⟨n, b⟩ + braidTotalLinkingNumber ⟨n, b * sigma (n := n + 1) i⟩ := by
  have hcomp : (⟨n, b * sigma (n := n + 1) i⟩ : MarkovBraid).componentCount = 2 := by
    have hconj : MarkovEquiv ⟨n, b * sigma (n := n + 1) i⟩ ⟨n, sigma (n := n + 1) i * b⟩ := by
      simpa [mul_assoc] using
        (IsMarkovMove.conj (sigma (n := n + 1) i * b) (sigma (n := n + 1) i)⁻¹).markovEquiv
    have h1 : orbitCount (permHom (n + 1) b) = 1 := by
      rw [← MarkovBraid.componentCount_eq_orbitCount ⟨n, b⟩, hb]
    rw [hconj.componentCount_eq, MarkovBraid.componentCount_eq_orbitCount, map_mul, permHom_sigma,
      transposition_eq_swap,
      orbitCount_swap_mul_of_sameCycle (strand_ne_strandSucc (n := n + 1) i)
        ((orbitCount_le_one_iff.mp h1.le) _ _), h1]
  have hsk := conwayCoeff_two_skein (n := n) (b * sigma (n := n + 1) i) 1 i (by simpa using hcomp)
  simp only [mul_one, mul_assoc, mul_inv_cancel, ← sq] at hsk
  omega

/-- Connected-sum additivity of `conwayCoeff 2` on knots. -/
theorem conwayCoeff_two_braidConnectedSum {β₁ β₂ : MarkovBraid}
    (h₁ : β₁.componentCount = 1) (h₂ : β₂.componentCount = 1) :
    conwayCoeff 2 (braidConnectedSum β₁ β₂) = conwayCoeff 2 β₁ + conwayCoeff 2 β₂ := by
  rw [conwayCoeff_def, conwayPolynomial_braidConnectedSum, Polynomial.coeff_mul,
    Finset.Nat.sum_antidiagonal_succ, Finset.Nat.sum_antidiagonal_succ,
    show (Finset.antidiagonal 0 : Finset (ℕ × ℕ)) = {(0, 0)} from rfl,
    Finset.sum_singleton]
  have h10 : β₁.conwayPolynomial.coeff 0 = 1 := by
    rw [← conwayCoeff_def]; exact conwayCoeff_zero_of_isKnot h₁
  have h20 : β₂.conwayPolynomial.coeff 0 = 1 := by
    rw [← conwayCoeff_def]; exact conwayCoeff_zero_of_isKnot h₂
  have h11 : β₁.conwayPolynomial.coeff 1 = 0 := by
    rw [← conwayCoeff_def]; exact conwayCoeff_one_of_isKnot h₁
  have h21 : β₂.conwayPolynomial.coeff 1 = 0 := by
    rw [← conwayCoeff_def]; exact conwayCoeff_one_of_isKnot h₂
  simp only [conwayCoeff_def, h10, h20, h11, h21]
  ring

/-- Connected-sum additivity of `cassonInvariant` on knots. -/
theorem cassonInvariant_braidConnectedSum {β₁ β₂ : MarkovBraid}
    (h₁ : β₁.componentCount = 1) (h₂ : β₂.componentCount = 1) :
    cassonInvariant (braidConnectedSum β₁ β₂) = cassonInvariant β₁ + cassonInvariant β₂ :=
  conwayCoeff_two_braidConnectedSum h₁ h₂

/-- Every odd two-strand torus braid `twoStrandBraid (2 * k + 1)` closes to a knot. -/
theorem isKnot_twoStrandBraid_odd (k : ℕ) :
    (twoStrandBraid (2 * (k : ℤ) + 1)).componentCount = 1 := by
  have hs : (Equiv.swap (strand (n := 2) 0) (strandSucc (n := 2) 0)) ^ (2 * (k : ℤ) + 1) =
      Equiv.swap (strand (n := 2) 0) (strandSucc (n := 2) 0) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [show (2 * ((k + 1 : ℕ) : ℤ) + 1) = (2 * (k : ℤ) + 1) + 2 by push_cast; ring,
        zpow_add, ih, zpow_two, Equiv.swap_mul_self, mul_one]
  rw [twoStrandBraid_def, MarkovBraid.componentCount_eq_orbitCount, map_zpow, permHom_sigma,
    transposition_eq_swap, hs]
  have hpos : 0 < orbitCount (Equiv.swap (strand (n := 2) 0) (strandSucc (n := 2) 0)) :=
    Equiv.Perm.orbitCount_pos _
  have hle : orbitCount (Equiv.swap (strand (n := 2) 0) (strandSucc (n := 2) 0)) ≤ 1 := by
    rw [orbitCount_le_one_iff]
    intro x y
    have ha : strand (n := 2) 0 = 0 := Fin.ext (val_strand 0)
    have hb : strandSucc (n := 2) 0 = 1 := Fin.ext (val_strandSucc 0)
    rw [ha, hb]
    have hfin : ∀ z : Fin 2, z = 0 ∨ z = 1 := fun z ↦
      if hz : z.1 = 0 then Or.inl (Fin.ext hz) else Or.inr (Fin.ext (by have := z.2; omega))
    rcases hfin x with rfl | rfl <;> rcases hfin y with rfl | rfl
    · exact Equiv.Perm.SameCycle.refl _ _
    · exact ⟨1, by simp⟩
    · exact ⟨1, by simp⟩
    · exact Equiv.Perm.SameCycle.refl _ _
  omega

/-- Exact Casson invariant `conwayCoeff 2` on `(2, 2k + 1)` torus knots:
`c₂(β₂(2k + 1)) = k * (k + 1) / 2`. -/
@[simp]
theorem conwayCoeff_two_twoStrand_odd (k : ℕ) :
    conwayCoeff 2 (twoStrandBraid (2 * (k : ℤ) + 1)) = ((k * (k + 1) / 2 : ℕ) : ℤ) := by
  induction k with
  | zero =>
    have hmeq : MarkovEquiv (twoStrandBraid 1) ⟨0, 1⟩ := by
      simpa [twoStrandBraid_def] using markovEquiv_sigma_last_one_one
    rw [show (2 * ((0 : ℕ) : ℤ) + 1) = 1 by norm_num, conwayCoeff_eq_of_markovEquiv hmeq,
      conwayCoeff_one]
    simp
  | succ k ih =>
    have hstep := conwayCoeff_two_mul_sigma_sq (n := 1) (b := sigma 0 ^ (2 * (k : ℤ) + 1))
      (isKnot_twoStrandBraid_odd k) 0
    have hmul2 : sigma (n := 2) 0 ^ (2 * (k : ℤ) + 1) * sigma 0 ^ 2 =
        sigma 0 ^ (2 * ((k + 1 : ℕ) : ℤ) + 1) := by
      rw [← zpow_natCast (sigma 0) 2, ← zpow_add]
      exact congrArg (sigma (n := 2) 0 ^ ·) (by push_cast; omega)
    have hmul1 : sigma (n := 2) 0 ^ (2 * (k : ℤ) + 1) * sigma 0 =
        sigma 0 ^ (2 * ((k + 1 : ℕ) : ℤ)) := by
      rw [← zpow_add_one]
      exact congrArg (sigma (n := 2) 0 ^ ·) (by push_cast; omega)
    rw [hmul2, hmul1, ← twoStrandBraid_def, ← twoStrandBraid_def, ← twoStrandBraid_def, ih,
      braidTotalLinkingNumber_twoStrand_even] at hstep
    rw [hstep, show (k + 1) * (k + 1 + 1) / 2 = k * (k + 1) / 2 + (k + 1) by
      rw [show (k + 1) * (k + 1 + 1) = k * (k + 1) + 2 * (k + 1) by ring,
        Nat.add_mul_div_left _ _ (by decide)]]
    push_cast; ring

/-- Exact value of `cassonInvariant` on the `(2, 2k + 1)` torus knot:
`a₂(β₂(2k + 1)) = k * (k + 1) / 2`. -/
@[simp]
theorem cassonInvariant_twoStrand_odd (k : ℕ) :
    cassonInvariant (twoStrandBraid (2 * (k : ℤ) + 1)) = ((k * (k + 1) / 2 : ℕ) : ℤ) :=
  conwayCoeff_two_twoStrand_odd k

/-- Evaluation of `conwayCoeff 2` on the `(2, 1)` unknot (`0`). -/
theorem conwayCoeff_two_twoStrand_one : conwayCoeff 2 (twoStrandBraid 1) = 0 := by
  simpa using conwayCoeff_two_twoStrand_odd 0

/-- Evaluation of `conwayCoeff 2` on the `(2, 3)` right-handed trefoil (`1`). -/
theorem conwayCoeff_two_twoStrand_three : conwayCoeff 2 (twoStrandBraid 3) = 1 := by
  simpa using conwayCoeff_two_twoStrand_odd 1

/-- Evaluation of `conwayCoeff 2` on the `(2, 5)` torus knot (`3`). -/
theorem conwayCoeff_two_twoStrand_five : conwayCoeff 2 (twoStrandBraid 5) = 3 := by
  simpa using conwayCoeff_two_twoStrand_odd 2

end CassonInvariant

end PaperLib.KnotTheory.Vassiliev
