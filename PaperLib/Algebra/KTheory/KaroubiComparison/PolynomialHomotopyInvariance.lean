/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Formal Papers Contributors
-/
module

public import Mathlib.Algebra.Polynomial.Eval.Defs
public import PaperLib.Algebra.KTheory.KaroubiComparison.SimplicialGroupHomotopy

/-!
# Joyal-Cube Polynomial Prism Homotopies and Karoubi–Villamayor `𝔸¹`-Invariance

Following M. Karoubi and O. Villamayor (*Math. Z.* **121** (1971), 248–258) and C. A. Weibel
(*The K-Book*, Graduate Studies in Mathematics **145**, AMS, 2013, Ch. III, §3 and Ch. IV, §11),
this module constructs under standard Lean axioms (`[propext, Classical.choice, Quot.sound]`,
only) the algebraic Joyal-cube prism homotopy on `deltaGroup (Polynomial R)` and proves
unconditional univariate and multivariate polynomial homotopy invariance for both `AlgebraicK` and
`SimplicialBarHomology (deltaGroup R)` over arbitrary commutative rings:

## Main definitions

* `PaperLib.Algebra.KTheory.KaroubiComparison.PolynomialHomotopyInvariance.polyPrismRingHom`,
  `PaperLib.Algebra.KTheory.KaroubiComparison.PolynomialHomotopyInvariance.polyDeltaHomotopy`:
  Joyal-cube polynomial prism ring homomorphisms `f(T) ↦ f(T · X_r)` on `MvPolynomial (Fin k) R[T]`
  and the induced `SimplicialHomotopy` on `deltaGroup (Polynomial R)`.
* `PaperLib.Algebra.KTheory.KaroubiComparison.PolynomialHomotopyInvariance.mapAlgebraicK`,
  `PaperLib.Algebra.KTheory.KaroubiComparison.PolynomialHomotopyInvariance.algebraicKRingEquiv`,
  `PaperLib.Algebra.KTheory.KaroubiComparison.PolynomialHomotopyInvariance.barHomologyRingEquiv`:
  covariant functoriality and ring-equivalence transport on `AlgebraicK` and classifying-bar
  homology.
* `PaperLib.Algebra.KTheory.KaroubiComparison.PolynomialHomotopyInvariance.algebraicKPolyEquiv`,
  `PaperLib.Algebra.KTheory.KaroubiComparison.PolynomialHomotopyInvariance.algebraicKMvPolyEquiv`,
  `PaperLib.Algebra.KTheory.KaroubiComparison.PolynomialHomotopyInvariance.barHomologyPolyEquiv`,
  `PaperLib.Algebra.KTheory.KaroubiComparison.PolynomialHomotopyInvariance.barHomologyMvPolyEquiv`:
  unconditional additive isomorphisms `K_m(R) ≃+ K_m(R[T]) ≃+ K_m(R[X_0, ..., X_{p-1}])` and
  `H_q(W̄ GL_∞(Δ^•(R)), ℤ) ≃+ H_q(W̄ GL_∞(Δ^•(R[X_0, ..., X_{p-1}])), ℤ)`.

## Main results

* `algebraicKPolyEquiv_barHurewicz`: naturality of `algebraicKBarHurewicz` across polynomial
  `𝔸¹`-invariance.
* `polyInvariance_int_zero`: concrete ground evaluation over `ℤ`.

## References

* M. Karoubi and O. Villamayor, *K-théorie algébrique et K-théorie topologique. I*, Math. Z.
  **121** (1971), 248–258.
* C. A. Weibel, *The K-Book: An Introduction to Algebraic K-Theory*, Graduate Studies in
  Mathematics **145**, American Mathematical Society, 2013.
-/

public noncomputable section

open Polynomial
open PaperLib.Algebra.KTheory.KaroubiVillamayor.MooreHomotopy
open PaperLib.Algebra.KTheory.KaroubiVillamayor.DeltaSimplicialGroup
open PaperLib.Algebra.KTheory.KaroubiVillamayor.SimplicialBarHurewicz
open PaperLib.Algebra.KTheory.KaroubiComparison.SimplicialGroupHomotopy
open scoped BigOperators

namespace PaperLib.Algebra.KTheory.KaroubiComparison.PolynomialHomotopyInvariance

universe u

/-! ### 1. Algebraic Joyal-Cube Prism Homotopy on `deltaGroup (Polynomial R)` -/

/-- Scalar evaluation-at-zero retraction `R[T] →+* R[T]` sending `p(T) ↦ C (p.eval 0)`
(`\label{def:kc-phi-prism}`). -/
@[expose] def polyZeroRetract (R : Type u) [CommRing R] : Polynomial R →+* Polynomial R :=
  Polynomial.C.comp (Polynomial.evalRingHom 0)

/-- Joyal-cube polynomial prism ring homomorphism
`MvPolynomial (Fin k) (Polynomial R) →+* MvPolynomial (Fin (k + 1)) (Polynomial R)`
(`r : Fin (k + 1)`) sending `T ↦ T · X_r` on coefficients and `X_b ↦ s_r^*(X_b)` on simplex
generators (`\label{def:kc-phi-prism}`). -/
@[expose] def polyPrismRingHom (R : Type u) [CommRing R] (k : ℕ) (r : Fin (k + 1)) :
    MvPolynomial (Fin k) (Polynomial R) →+* MvPolynomial (Fin (k + 1)) (Polynomial R) :=
  MvPolynomial.eval₂Hom
    (Polynomial.eval₂RingHom (MvPolynomial.C.comp Polynomial.C)
      (MvPolynomial.C Polynomial.X * MvPolynomial.X r))
    (fun b ↦ baryHom (Polynomial R) (codegenOrder k r) (MvPolynomial.X b))

private theorem polyPrism_C_C (R : Type u) [CommRing R] (k : ℕ) (r : Fin (k + 1)) (a : R) :
    polyPrismRingHom R k r (MvPolynomial.C (Polynomial.C a)) =
      MvPolynomial.C (Polynomial.C a) := by
  unfold polyPrismRingHom
  rw [MvPolynomial.eval₂Hom_C, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C]
  rfl

private theorem polyPrism_C_X (R : Type u) [CommRing R] (k : ℕ) (r : Fin (k + 1)) :
    polyPrismRingHom R k r (MvPolynomial.C Polynomial.X) =
      MvPolynomial.C Polynomial.X * MvPolynomial.X r := by
  unfold polyPrismRingHom
  rw [MvPolynomial.eval₂Hom_C, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X]

private theorem polyPrism_X (R : Type u) [CommRing R] (k : ℕ) (r : Fin (k + 1)) (b : Fin k) :
    polyPrismRingHom R k r (MvPolynomial.X b) =
      baryHom (Polynomial R) (codegenOrder k r) (MvPolynomial.X b) := by
  unfold polyPrismRingHom
  exact MvPolynomial.eval₂Hom_X' _ _ b

private theorem polyMv_ringHom_ext {R : Type u} [CommRing R] {k : ℕ} {S : Type*} [CommRing S]
    {f g : MvPolynomial (Fin k) (Polynomial R) →+* S}
    (hC : ∀ a : R, f (MvPolynomial.C (Polynomial.C a)) = g (MvPolynomial.C (Polynomial.C a)))
    (hT : f (MvPolynomial.C Polynomial.X) = g (MvPolynomial.C Polynomial.X))
    (hX : ∀ b : Fin k, f (MvPolynomial.X b) = g (MvPolynomial.X b)) : f = g := by
  apply MvPolynomial.ringHom_ext'
  · apply Polynomial.ringHom_ext'
    · ext a
      exact hC a
    · exact hT
  · exact hX

private theorem polyPrism_baryHom_X (R : Type u) [CommRing R] {k q : ℕ} (r : Fin (k + 1))
    (θ : Fin (k + 1) →o Fin (q + 1)) (b : Fin q) :
    polyPrismRingHom R k r (baryHom (Polynomial R) θ (MvPolynomial.X b)) =
      baryHom (Polynomial R) (codegenOrder k r)
        (baryHom (Polynomial R) θ (MvPolynomial.X b)) := by
  have hcomp : (polyPrismRingHom R k r).comp (MvPolynomial.map Polynomial.C) =
      (baryHom (Polynomial R) (codegenOrder k r)).comp (MvPolynomial.map Polynomial.C) := by
    apply MvPolynomial.ringHom_ext'
    · ext a
      simp [polyPrism_C_C]
    · intro c
      rw [RingHom.comp_apply, RingHom.comp_apply, MvPolynomial.map_X, polyPrism_X]
  have hmap := DFunLike.congr_fun
    (mvMap_comp_baryHom (Polynomial.C : R →+* Polynomial R) θ) (MvPolynomial.X b)
  dsimp only [RingHom.comp_apply] at hmap
  rw [MvPolynomial.map_X] at hmap
  rw [← hmap]
  exact DFunLike.congr_fun hcomp (baryHom R θ (MvPolynomial.X b))

private theorem baryHom_coface_zero_X_zero (A : Type u) [CommRing A] (k : ℕ) :
    baryHom A (cofaceOrder k 0) (MvPolynomial.X 0) = 1 := by
  rw [baryHom_gen]
  have hlt : (0 : Fin (k + 1)).val < (cofaceOrder k 0 0).val := by
    change 0 < ((0 : Fin (k + 2)).succAbove 0).val
    rw [succAbove_val]
    simp
  have hsum : (∑ c : Fin k,
      if (cofaceOrder k 0 c.castSucc).val ≤ (0 : Fin (k + 1)).val ∧
          (0 : Fin (k + 1)).val < (cofaceOrder k 0 c.succ).val then
        MvPolynomial.X (R := A) c
      else 0) = 0 := by
    refine Finset.sum_eq_zero fun c _ ↦ ?_
    have hc : 1 ≤ (cofaceOrder k 0 c.castSucc).val := by
      change 1 ≤ ((0 : Fin (k + 2)).succAbove c.castSucc).val
      rw [succAbove_val]
      simp
    have hf : ¬ ((cofaceOrder k 0 c.castSucc).val ≤ (0 : Fin (k + 1)).val ∧
        (0 : Fin (k + 1)).val < (cofaceOrder k 0 c.succ).val) := by
      rw [Fin.val_zero]
      omega
    simp only [hf, ite_false]
  simp only [hlt, ite_true, hsum, add_zero]

private theorem baryHom_coface_last_X_last (A : Type u) [CommRing A] (k : ℕ) :
    baryHom A (cofaceOrder k (Fin.last (k + 1))) (MvPolynomial.X (Fin.last k)) = 0 := by
  rw [baryHom_gen]
  have h0 : (cofaceOrder k (Fin.last (k + 1)) 0).val = 0 := by
    change ((Fin.last (k + 1)).succAbove 0).val = 0
    rw [succAbove_val, Fin.val_zero, Fin.val_last]
    simp
  have hnot0 : ¬ ((Fin.last k).val < (cofaceOrder k (Fin.last (k + 1)) 0).val) := by
    rw [h0]
    exact Nat.not_lt_zero _
  have hsum : (∑ c : Fin k,
      if (cofaceOrder k (Fin.last (k + 1)) c.castSucc).val ≤ (Fin.last k).val ∧
          (Fin.last k).val < (cofaceOrder k (Fin.last (k + 1)) c.succ).val then
        MvPolynomial.X (R := A) c
      else 0) = 0 := by
    refine Finset.sum_eq_zero fun c _ ↦ ?_
    have hcs : (cofaceOrder k (Fin.last (k + 1)) c.succ).val = c.val + 1 := by
      change ((Fin.last (k + 1)).succAbove c.succ).val = c.val + 1
      rw [succAbove_val, Fin.val_succ, Fin.val_last]
      have hlt : c.val + 1 < k + 1 := Nat.succ_lt_succ c.isLt
      simp only [hlt, ite_true]
    have hf : ¬ ((cofaceOrder k (Fin.last (k + 1)) c.castSucc).val ≤ (Fin.last k).val ∧
        (Fin.last k).val < (cofaceOrder k (Fin.last (k + 1)) c.succ).val) := by
      rw [hcs, Fin.val_last]
      exact fun ⟨_, hlt⟩ ↦ Nat.not_lt_of_ge c.isLt hlt
    simp only [hf, ite_false]
  simp only [hnot0, ite_false, hsum, add_zero]

private theorem baryHom_coface_X_slot (A : Type u) [CommRing A] {k : ℕ}
    (j : Fin (k + 2)) (r : Fin (k + 1)) (c₀ : Fin k)
    (hlow : (cofaceOrder k j c₀.castSucc).val ≤ r.val)
    (hhigh : r.val < (cofaceOrder k j c₀.succ).val) :
    baryHom A (cofaceOrder k j) (MvPolynomial.X r) = MvPolynomial.X c₀ := by
  rw [baryHom_gen]
  have h0le : (cofaceOrder k j 0).val ≤ (cofaceOrder k j c₀.castSucc).val :=
    (cofaceOrder k j).monotone (Fin.zero_le _)
  have hnot0 : ¬ (r.val < (cofaceOrder k j 0).val) := by omega
  simp only [hnot0, ite_false, zero_add]
  rw [Finset.sum_eq_single c₀]
  · simp only [hlow, hhigh, and_self, ite_true]
  · intro c _ hne
    have hval_ne : c.val ≠ c₀.val := Fin.val_ne_of_ne hne
    have hf : ¬ ((cofaceOrder k j c.castSucc).val ≤ r.val ∧
        r.val < (cofaceOrder k j c.succ).val) := by
      rintro ⟨h1, h2⟩
      rcases lt_or_gt_of_ne hval_ne with hlt | hgt
      · have hm := (cofaceOrder k j).monotone (show c.succ ≤ c₀.castSucc from Nat.succ_le_of_lt hlt)
        omega
      · have hm := (cofaceOrder k j).monotone (show c₀.succ ≤ c.castSucc from Nat.succ_le_of_lt hgt)
        omega
    simp only [hf, ite_false]
  · intro hmem
    exact absurd (Finset.mem_univ c₀) hmem

private theorem polyPrism_face_zero (R : Type u) [CommRing R] (k : ℕ) :
    (baryHom (Polynomial R) (cofaceOrder k 0)).comp (polyPrismRingHom R k 0) =
      RingHom.id (MvPolynomial (Fin k) (Polynomial R)) := by
  refine polyMv_ringHom_ext (fun a ↦ by simp [polyPrism_C_C]) ?_ (fun b ↦ ?_)
  · rw [RingHom.comp_apply, polyPrism_C_X, map_mul, baryHom_C, baryHom_coface_zero_X_zero,
      mul_one, RingHom.id_apply]
  · rw [RingHom.comp_apply, RingHom.id_apply, polyPrism_X]
    have hcomp := DFunLike.congr_fun
      (baryHom_comp (Polynomial R) (cofaceOrder k 0) (codegenOrder k 0)) (MvPolynomial.X b)
    dsimp only [RingHom.comp_apply] at hcomp
    have h0c : (0 : Fin (k + 2)) = (0 : Fin (k + 1)).castSucc := Fin.ext rfl
    rw [h0c] at hcomp ⊢
    rw [hcomp, codegen_coface_cast, baryHom_id]
    rfl

private theorem polyPrism_face_last (R : Type u) [CommRing R] (k : ℕ) :
    (baryHom (Polynomial R) (cofaceOrder k (Fin.last (k + 1)))).comp
        (polyPrismRingHom R k (Fin.last k)) =
      MvPolynomial.map (polyZeroRetract R) := by
  refine polyMv_ringHom_ext (fun a ↦ by simp [polyPrism_C_C, polyZeroRetract]) ?_ (fun b ↦ ?_)
  · rw [RingHom.comp_apply, polyPrism_C_X, map_mul, baryHom_C, baryHom_coface_last_X_last,
      mul_zero, MvPolynomial.map_C]
    simp [polyZeroRetract]
  · rw [RingHom.comp_apply, MvPolynomial.map_X, polyPrism_X]
    have hcomp := DFunLike.congr_fun
      (baryHom_comp (Polynomial R) (cofaceOrder k (Fin.last (k + 1)))
        (codegenOrder k (Fin.last k))) (MvPolynomial.X b)
    dsimp only [RingHom.comp_apply] at hcomp
    have hls : Fin.last (k + 1) = (Fin.last k).succ := Fin.ext rfl
    rw [hls] at hcomp ⊢
    rw [hcomp, codegen_coface_succ, baryHom_id]
    rfl

private theorem polyPrism_face_adj (R : Type u) [CommRing R] (k : ℕ) (r : Fin k) :
    (baryHom (Polynomial R) (cofaceOrder k r.castSucc.succ)).comp
        (polyPrismRingHom R k r.castSucc) =
      (baryHom (Polynomial R) (cofaceOrder k r.castSucc.succ)).comp
        (polyPrismRingHom R k r.succ) := by
  refine polyMv_ringHom_ext (fun a ↦ by simp [polyPrism_C_C]) ?_ (fun b ↦ ?_)
  · rw [RingHom.comp_apply, RingHom.comp_apply, polyPrism_C_X, polyPrism_C_X, map_mul, map_mul,
      baryHom_C]
    have hlow : (cofaceOrder k r.castSucc.succ r.castSucc).val = r.val := by
      change (r.castSucc.succ.succAbove r.castSucc).val = r.val
      rw [succAbove_val, Fin.val_castSucc, Fin.val_succ, Fin.val_castSucc]
      simp
    have hhigh : (cofaceOrder k r.castSucc.succ r.succ).val = r.val + 2 := by
      change (r.castSucc.succ.succAbove r.succ).val = r.val + 2
      rw [succAbove_val, Fin.val_succ, Fin.val_succ, Fin.val_castSucc]
      simp
    rw [baryHom_coface_X_slot (Polynomial R) r.castSucc.succ r.castSucc r
        (by rw [hlow, Fin.val_castSucc])
        (by
          rw [hhigh, Fin.val_castSucc]
          omega),
      baryHom_coface_X_slot (Polynomial R) r.castSucc.succ r.succ r
        (by
          rw [hlow, Fin.val_succ]
          omega)
        (by
          rw [hhigh, Fin.val_succ]
          omega)]
  · rw [RingHom.comp_apply, RingHom.comp_apply, polyPrism_X, polyPrism_X]
    have hc1 := DFunLike.congr_fun
      (baryHom_comp (Polynomial R) (cofaceOrder k r.castSucc.succ)
        (codegenOrder k r.castSucc)) (MvPolynomial.X b)
    have hc2 := DFunLike.congr_fun
      (baryHom_comp (Polynomial R) (cofaceOrder k r.succ.castSucc)
        (codegenOrder k r.succ)) (MvPolynomial.X b)
    dsimp only [RingHom.comp_apply] at hc1 hc2
    have heq : r.castSucc.succ = r.succ.castSucc := Fin.ext rfl
    rw [hc1, codegen_coface_succ, baryHom_id, heq, hc2, codegen_coface_cast, baryHom_id]

private theorem polyPrism_face_lt (R : Type u) [CommRing R] (k : ℕ) (i : Fin (k + 2))
    (r : Fin (k + 1)) (hir : i.val ≤ r.val) :
    (baryHom (Polynomial R) (cofaceOrder (k + 1) i.castSucc)).comp
        (polyPrismRingHom R (k + 1) r.succ) =
      (polyPrismRingHom R k r).comp (baryHom (Polynomial R) (cofaceOrder k i)) := by
  refine polyMv_ringHom_ext (fun a ↦ by simp [polyPrism_C_C]) ?_ (fun b ↦ ?_)
  · rw [RingHom.comp_apply, RingHom.comp_apply, polyPrism_C_X, baryHom_C, polyPrism_C_X,
      map_mul, baryHom_C]
    have hnot1 : ¬ (r.val < i.val) := not_lt_of_ge hir
    have hnot2 : ¬ (r.val + 1 < i.val) := by omega
    have hlow : (cofaceOrder (k + 1) i.castSucc r.castSucc).val = r.val + 1 := by
      change (i.castSucc.succAbove r.castSucc).val = r.val + 1
      rw [succAbove_val, Fin.val_castSucc, Fin.val_castSucc]
      simp [hnot1]
    have hhigh : (cofaceOrder (k + 1) i.castSucc r.succ).val = r.val + 2 := by
      change (i.castSucc.succAbove r.succ).val = r.val + 2
      rw [succAbove_val, Fin.val_succ, Fin.val_castSucc]
      simp [hnot2]
    rw [baryHom_coface_X_slot (Polynomial R) i.castSucc r.succ r
      (by rw [hlow, Fin.val_succ])
      (by
        rw [hhigh, Fin.val_succ]
        omega)]
  · rw [RingHom.comp_apply, RingHom.comp_apply, polyPrism_baryHom_X, polyPrism_X]
    have hc1 := DFunLike.congr_fun
      (baryHom_comp (Polynomial R) (cofaceOrder (k + 1) i.castSucc)
        (codegenOrder (k + 1) r.succ)) (MvPolynomial.X b)
    have hc2 := DFunLike.congr_fun
      (baryHom_comp (Polynomial R) (codegenOrder k r) (cofaceOrder k i)) (MvPolynomial.X b)
    dsimp only [RingHom.comp_apply] at hc1 hc2
    rw [hc1, hc2, codegen_coface_lt k i r hir]

private theorem polyPrism_face_gt (R : Type u) [CommRing R] (k : ℕ) (i : Fin (k + 2))
    (r : Fin (k + 1)) (hri : r.val < i.val) :
    (baryHom (Polynomial R) (cofaceOrder (k + 1) i.succ)).comp
        (polyPrismRingHom R (k + 1) r.castSucc) =
      (polyPrismRingHom R k r).comp (baryHom (Polynomial R) (cofaceOrder k i)) := by
  refine polyMv_ringHom_ext (fun a ↦ by simp [polyPrism_C_C]) ?_ (fun b ↦ ?_)
  · rw [RingHom.comp_apply, RingHom.comp_apply, polyPrism_C_X, baryHom_C, polyPrism_C_X,
      map_mul, baryHom_C]
    have hlt1 : r.val < i.val + 1 := by omega
    have hlt2 : r.val + 1 < i.val + 1 := Nat.succ_lt_succ hri
    have hlow : (cofaceOrder (k + 1) i.succ r.castSucc).val = r.val := by
      change (i.succ.succAbove r.castSucc).val = r.val
      rw [succAbove_val, Fin.val_castSucc, Fin.val_succ]
      simp [hlt1]
    have hhigh : (cofaceOrder (k + 1) i.succ r.succ).val = r.val + 1 := by
      change (i.succ.succAbove r.succ).val = r.val + 1
      rw [succAbove_val, Fin.val_succ, Fin.val_succ]
      simp [hlt2]
    rw [baryHom_coface_X_slot (Polynomial R) i.succ r.castSucc r
      (by rw [hlow, Fin.val_castSucc])
      (by
        rw [hhigh, Fin.val_castSucc]
        omega)]
  · rw [RingHom.comp_apply, RingHom.comp_apply, polyPrism_baryHom_X, polyPrism_X]
    have hc1 := DFunLike.congr_fun
      (baryHom_comp (Polynomial R) (cofaceOrder (k + 1) i.succ)
        (codegenOrder (k + 1) r.castSucc)) (MvPolynomial.X b)
    have hc2 := DFunLike.congr_fun
      (baryHom_comp (Polynomial R) (codegenOrder k r) (cofaceOrder k i)) (MvPolynomial.X b)
    dsimp only [RingHom.comp_apply] at hc1 hc2
    rw [hc1, hc2, codegen_coface_gt k i r hri]

/-- Canonical Joyal-cube simplicial group homotopy between the identity on
`deltaGroup (Polynomial R)` and the zero-evaluation retraction `mapDeltaGroup (polyZeroRetract R)`
(`\label{thm:kc-phi-equiv}`). -/
@[expose] def polyDeltaHomotopy (R : Type u) [CommRing R] :
    SimplicialHomotopy (idSimplicialHom (deltaGroup (Polynomial R)))
      (mapDeltaGroup (polyZeroRetract R)) where
  homotopy k r := stableMap (polyPrismRingHom R k r)
  face_zero k x := by
    have hhom : (stableMap (baryHom (Polynomial R) (cofaceOrder k 0))).comp
        (stableMap (polyPrismRingHom R k 0)) = MonoidHom.id _ := by
      rw [stableMap_comp, polyPrism_face_zero, stableMap_id]
    exact DFunLike.congr_fun hhom x
  face_last k x := by
    have hhom : (stableMap (baryHom (Polynomial R) (cofaceOrder k (Fin.last (k + 1))))).comp
        (stableMap (polyPrismRingHom R k (Fin.last k))) =
        stableMap (MvPolynomial.map (polyZeroRetract R)) := by
      rw [stableMap_comp, polyPrism_face_last]
    exact DFunLike.congr_fun hhom x
  face_adj k r x := by
    have hhom : (stableMap (baryHom (Polynomial R) (cofaceOrder k r.castSucc.succ))).comp
        (stableMap (polyPrismRingHom R k r.castSucc)) =
        (stableMap (baryHom (Polynomial R) (cofaceOrder k r.castSucc.succ))).comp
          (stableMap (polyPrismRingHom R k r.succ)) := by
      rw [stableMap_comp, stableMap_comp, polyPrism_face_adj]
    exact DFunLike.congr_fun hhom x
  face_lt k i r x hir := by
    have hhom : (stableMap (baryHom (Polynomial R) (cofaceOrder (k + 1) i.castSucc))).comp
        (stableMap (polyPrismRingHom R (k + 1) r.succ)) =
        (stableMap (polyPrismRingHom R k r)).comp
          (stableMap (baryHom (Polynomial R) (cofaceOrder k i))) := by
      rw [stableMap_comp, stableMap_comp, polyPrism_face_lt R k i r hir]
    exact DFunLike.congr_fun hhom x
  face_gt k i r x hri := by
    have hhom : (stableMap (baryHom (Polynomial R) (cofaceOrder (k + 1) i.succ))).comp
        (stableMap (polyPrismRingHom R (k + 1) r.castSucc)) =
        (stableMap (polyPrismRingHom R k r)).comp
          (stableMap (baryHom (Polynomial R) (cofaceOrder k i))) := by
      rw [stableMap_comp, stableMap_comp, polyPrism_face_gt R k i r hri]
    exact DFunLike.congr_fun hhom x

/-! ### 2. Functoriality and Unconditional Polynomial `𝔸¹`-Homotopy Invariance -/

private theorem mvMap_id (R : Type u) [CommRing R] (k : ℕ) :
    MvPolynomial.map (RingHom.id R) = RingHom.id (MvPolynomial (Fin k) R) := by
  apply MvPolynomial.ringHom_ext'
  · ext r
    simp
  · intro b
    simp

private theorem mvMap_comp {A B C : Type u} [CommRing A] [CommRing B] [CommRing C]
    (ψ : B →+* C) (φ : A →+* B) (k : ℕ) :
    (MvPolynomial.map (σ := Fin k) (ψ.comp φ)) =
      (MvPolynomial.map ψ).comp (MvPolynomial.map φ) := by
  apply MvPolynomial.ringHom_ext'
  · ext r
    simp
  · intro b
    simp

private theorem mapDeltaGroup_id (R : Type u) [CommRing R] :
    mapDeltaGroup (RingHom.id R) = idSimplicialHom (deltaGroup R) := by
  have happ : ∀ k : ℕ, (mapDeltaGroup (RingHom.id R)).app k =
      (idSimplicialHom (deltaGroup R)).app k := fun k ↦ by
    change stableMap (MvPolynomial.map (RingHom.id R)) = MonoidHom.id _
    rw [mvMap_id R k, stableMap_id]
  cases h1 : mapDeltaGroup (RingHom.id R)
  cases h2 : idSimplicialHom (deltaGroup R)
  congr
  funext k
  have hk := happ k
  rw [h1, h2] at hk
  exact hk

private theorem mapDeltaGroup_comp {A B C : Type u} [CommRing A] [CommRing B] [CommRing C]
    (ψ : B →+* C) (φ : A →+* B) :
    mapDeltaGroup (ψ.comp φ) = compSimplicialHom (mapDeltaGroup ψ) (mapDeltaGroup φ) := by
  have happ : ∀ k : ℕ, (mapDeltaGroup (ψ.comp φ)).app k =
      (compSimplicialHom (mapDeltaGroup ψ) (mapDeltaGroup φ)).app k := fun k ↦ by
    change stableMap (MvPolynomial.map (ψ.comp φ)) =
      (stableMap (MvPolynomial.map ψ)).comp (stableMap (MvPolynomial.map φ))
    rw [mvMap_comp ψ φ k, stableMap_comp]
  cases h1 : mapDeltaGroup (ψ.comp φ)
  cases h2 : compSimplicialHom (mapDeltaGroup ψ) (mapDeltaGroup φ)
  congr
  funext k
  have hk := happ k
  rw [h1, h2] at hk
  exact hk

/-- Covariant functoriality `AlgebraicK A m →+ AlgebraicK B m` along `φ : A →+* B`
(`\label{def:kc-phi-equiv}`). -/
@[expose] def mapAlgebraicK {A B : Type u} [CommRing A] [CommRing B] (φ : A →+* B) :
    ∀ m : ℕ, AlgebraicK A m →+ AlgebraicK B m
  | 0 => 0
  | 1 => 0
  | n + 2 => homotopyMap (mapDeltaGroup φ) n

private theorem mapAlgebraicK_id (A : Type u) [CommRing A] :
    ∀ m : ℕ, mapAlgebraicK (RingHom.id A) m = AddMonoidHom.id (AlgebraicK A m)
  | 0 => by
      ext ⟨⟩
      rfl
  | 1 => by
      ext ⟨⟩
      rfl
  | n + 2 => by
      change homotopyMap (mapDeltaGroup (RingHom.id A)) n = AddMonoidHom.id _
      rw [mapDeltaGroup_id]
      exact homotopyMap_id (deltaGroup A) n

private theorem mapAlgebraicK_comp {A B C : Type u} [CommRing A] [CommRing B] [CommRing C]
    (ψ : B →+* C) (φ : A →+* B) :
    ∀ m : ℕ, mapAlgebraicK (ψ.comp φ) m = (mapAlgebraicK ψ m).comp (mapAlgebraicK φ m)
  | 0 => by
      ext ⟨⟩
      rfl
  | 1 => by
      ext ⟨⟩
      rfl
  | n + 2 => by
      change homotopyMap (mapDeltaGroup (ψ.comp φ)) n =
        (homotopyMap (mapDeltaGroup ψ) n).comp (homotopyMap (mapDeltaGroup φ) n)
      have hsc : simplicialComp (mapDeltaGroup ψ) (mapDeltaGroup φ) =
          compSimplicialHom (mapDeltaGroup ψ) (mapDeltaGroup φ) := rfl
      rw [mapDeltaGroup_comp, ← hsc, homotopyMap_comp]

/-- Functoriality of `AlgebraicK` along a ring isomorphism `e : A ≃+* B`
(`\label{def:kc-phi-equiv}`). -/
@[expose] def algebraicKRingEquiv {A B : Type u} [CommRing A] [CommRing B] (e : A ≃+* B)
    (m : ℕ) : AlgebraicK A m ≃+ AlgebraicK B m :=
  AddMonoidHom.toAddEquiv (mapAlgebraicK e.toRingHom m) (mapAlgebraicK e.symm.toRingHom m)
    (by
      have hsymm : e.symm.toRingHom.comp e.toRingHom = RingHom.id A :=
        RingHom.ext e.symm_apply_apply
      rw [← mapAlgebraicK_comp, hsymm, mapAlgebraicK_id])
    (by
      have hto : e.toRingHom.comp e.symm.toRingHom = RingHom.id B :=
        RingHom.ext e.apply_symm_apply
      rw [← mapAlgebraicK_comp, hto, mapAlgebraicK_id])

/-- Functoriality of `SimplicialBarHomology (deltaGroup R) q` along `e : A ≃+* B`
(`\label{def:kc-phi-equiv}`). -/
@[expose] def barHomologyRingEquiv {A B : Type u} [CommRing A] [CommRing B] (e : A ≃+* B)
    (q : ℕ) :
    SimplicialBarHomology (deltaGroup A) q ≃+ SimplicialBarHomology (deltaGroup B) q :=
  AddMonoidHom.toAddEquiv (mapBarHomology (mapDeltaGroup e.toRingHom) q)
    (mapBarHomology (mapDeltaGroup e.symm.toRingHom) q)
    (by
      have hsymm : e.symm.toRingHom.comp e.toRingHom = RingHom.id A :=
        RingHom.ext e.symm_apply_apply
      rw [← mapBarHomology_comp, ← mapDeltaGroup_comp, hsymm, mapDeltaGroup_id, mapBarHomology_id])
    (by
      have hto : e.toRingHom.comp e.symm.toRingHom = RingHom.id B :=
        RingHom.ext e.apply_symm_apply
      rw [← mapBarHomology_comp, ← mapDeltaGroup_comp, hto, mapDeltaGroup_id, mapBarHomology_id])

/-- **Karoubi–Villamayor Univariate Polynomial `𝔸¹`-Homotopy Invariance for `AlgebraicK`**:
for every commutative ring `R` and degree `m : ℕ`, scalar inclusion `Polynomial.C` and origin
evaluation `Polynomial.evalRingHom 0` are mutually inverse additive isomorphisms
`AlgebraicK R m ≃+ AlgebraicK (Polynomial R) m` (`\label{thm:kc-phi-equiv}`). -/
@[expose] def algebraicKPolyEquiv (R : Type u) [CommRing R] (m : ℕ) :
    AlgebraicK R m ≃+ AlgebraicK (Polynomial R) m :=
  AddMonoidHom.toAddEquiv
    (mapAlgebraicK (Polynomial.C : R →+* Polynomial R) m)
    (mapAlgebraicK (Polynomial.evalRingHom (0 : R)) m)
    (by
      have hevalC : (Polynomial.evalRingHom (0 : R)).comp Polynomial.C = RingHom.id R := by
        ext r
        simp
      rw [← mapAlgebraicK_comp, hevalC, mapAlgebraicK_id])
    (by
      rw [← mapAlgebraicK_comp]
      cases m with
      | zero =>
        ext ⟨⟩
        rfl
      | succ m =>
        cases m with
        | zero =>
          ext ⟨⟩
          rfl
        | succ n =>
          change homotopyMap (mapDeltaGroup (polyZeroRetract R)) n = AddMonoidHom.id _
          rw [← homotopyMap_eq_of_homotopy (hasFaceLaw_deltaGroup (Polynomial R))
            (polyDeltaHomotopy R) n]
          exact homotopyMap_id (deltaGroup (Polynomial R)) n)

/-- **Karoubi–Villamayor Multivariate Polynomial `𝔸¹`-Homotopy Invariance for `AlgebraicK`**:
for every commutative ring `R` and all `p, m : ℕ`, `AlgebraicK R m ≃+ AlgebraicK (MvPolynomial
(Fin p) R) m` (`\label{thm:kc-phi-equiv}`). -/
@[expose] def algebraicKMvPolyEquiv (R : Type u) [CommRing R] :
    ∀ (p m : ℕ), AlgebraicK R m ≃+ AlgebraicK (MvPolynomial (Fin p) R) m
  | 0, m =>
      algebraicKRingEquiv (MvPolynomial.isEmptyAlgEquiv R (Fin 0)).toRingEquiv.symm m
  | p + 1, m =>
      ((algebraicKMvPolyEquiv R p m).trans
        (algebraicKPolyEquiv (MvPolynomial (Fin p) R) m)).trans
        (algebraicKRingEquiv (MvPolynomial.finSuccEquiv R p).toRingEquiv.symm m)

/-- **Unconditional Classifying-Bar Polynomial `𝔸¹`-Homotopy Invariance**:
for every commutative ring `R` and degree `q : ℕ`, scalar inclusion and origin evaluation are
mutually inverse additive isomorphisms
`SimplicialBarHomology (deltaGroup R) q ≃+ SimplicialBarHomology (deltaGroup (Polynomial R)) q`
(`\label{thm:kc-phi-equiv}`). -/
@[expose] def barHomologyPolyEquiv (R : Type u) [CommRing R] (q : ℕ) :
    SimplicialBarHomology (deltaGroup R) q ≃+
      SimplicialBarHomology (deltaGroup (Polynomial R)) q :=
  AddMonoidHom.toAddEquiv
    (mapBarHomology (mapDeltaGroup (Polynomial.C : R →+* Polynomial R)) q)
    (mapBarHomology (mapDeltaGroup (Polynomial.evalRingHom (0 : R))) q)
    (by
      have hevalC : (Polynomial.evalRingHom (0 : R)).comp Polynomial.C = RingHom.id R := by
        ext r
        simp
      rw [← mapBarHomology_comp, ← mapDeltaGroup_comp, hevalC, mapDeltaGroup_id,
        mapBarHomology_id])
    (by
      rw [← mapBarHomology_comp, ← mapDeltaGroup_comp]
      change mapBarHomology (mapDeltaGroup (polyZeroRetract R)) q = AddMonoidHom.id _
      rw [← mapBarHomology_eq_of_homotopy (polyDeltaHomotopy R) q, mapBarHomology_id])

/-- **Multivariate Classifying-Bar Polynomial `𝔸¹`-Homotopy Invariance**:
`SimplicialBarHomology (deltaGroup R) q ≃+ SimplicialBarHomology (deltaGroup (MvPolynomial (Fin p)
R)) q` across all commutative rings `R` and `p, q : ℕ` (`\label{thm:kc-phi-equiv}`). -/
@[expose] def barHomologyMvPolyEquiv (R : Type u) [CommRing R] :
    ∀ (p q : ℕ),
      SimplicialBarHomology (deltaGroup R) q ≃+
        SimplicialBarHomology (deltaGroup (MvPolynomial (Fin p) R)) q
  | 0, q =>
      barHomologyRingEquiv (MvPolynomial.isEmptyAlgEquiv R (Fin 0)).toRingEquiv.symm q
  | p + 1, q =>
      ((barHomologyMvPolyEquiv R p q).trans
        (barHomologyPolyEquiv (MvPolynomial (Fin p) R) q)).trans
        (barHomologyRingEquiv (MvPolynomial.finSuccEquiv R p).toRingEquiv.symm q)

/-- Naturality of `algebraicKBarHurewicz` under univariate polynomial `𝔸¹`-invariance
`algebraicKPolyEquiv` and `barHomologyPolyEquiv` (`\label{thm:kc-phi-equiv}`). -/
@[simp]
theorem algebraicKPolyEquiv_barHurewicz (R : Type u) [CommRing R] (m : ℕ) (x : AlgebraicK R m) :
    algebraicKBarHurewicz (Polynomial R) m (algebraicKPolyEquiv R m x) =
      barHomologyPolyEquiv R m (algebraicKBarHurewicz R m x) := by
  cases m with
  | zero =>
    change (0 : AlgebraicK (Polynomial R) 0 →+ _) _ = _
    rw [AddMonoidHom.zero_apply]
    change _ = barHomologyPolyEquiv R 0 0
    rw [map_zero]
  | succ m =>
    cases m with
    | zero =>
      change (0 : AlgebraicK (Polynomial R) 1 →+ _) _ = _
      rw [AddMonoidHom.zero_apply]
      change _ = barHomologyPolyEquiv R 1 0
      rw [map_zero]
    | succ n =>
      let x' : mooreHomotopy (deltaGroup R) n := x
      obtain ⟨c, hc⟩ := QuotientGroup.mk_surjective (Additive.toMul x')
      have hx : x' = Additive.ofMul (QuotientGroup.mk c) := by
        rw [← ofMul_toMul x', ← hc]
      change mooreBarHurewicz (deltaGroup (Polynomial R)) n
          (homotopyMap (mapDeltaGroup (Polynomial.C : R →+* Polynomial R)) n x') =
        mapBarHomology (mapDeltaGroup (Polynomial.C : R →+* Polynomial R)) (n + 2)
          (mooreBarHurewicz (deltaGroup R) n x')
      rw [hx, homotopyMap_ofMul_mk]
      obtain ⟨_, hnat⟩ := mapBarHomology_mooreBarHurewicz (deltaGroup R)
        (deltaGroup (Polynomial R)) (mapDeltaGroup (Polynomial.C : R →+* Polynomial R)) n c
      rw [hnat]
      rfl

/-- Concrete ground verification over `ℤ` exercising `reflSimplicialHomotopy`, `polyDeltaHomotopy`,
`algebraicKMvPolyEquiv`, and `barHomologyMvPolyEquiv` (`\label{prop:kc-phi-ground}`). -/
theorem polyInvariance_int_zero :
    (reflSimplicialHomotopy (deltaGroup ℤ)).homotopy 0 0 1 = 1 ∧
      (polyDeltaHomotopy ℤ).homotopy 0 0 1 = 1 ∧
      algebraicKMvPolyEquiv ℤ 3 4 0 = 0 ∧
      barHomologyMvPolyEquiv ℤ 3 4 0 = 0 :=
  ⟨map_one _, map_one _, map_zero _, map_zero _⟩

end PaperLib.Algebra.KTheory.KaroubiComparison.PolynomialHomotopyInvariance
