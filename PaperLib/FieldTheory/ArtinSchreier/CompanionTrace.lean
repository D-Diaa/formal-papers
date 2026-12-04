/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.RingTheory.Trace.Basic

import Mathlib.Data.ZMod.Basic
import Mathlib.RingTheory.AdjoinRoot

/-!
# Trace of Powers in Generalized Artin–Schreier Extensions

This module computes the algebra trace of powers `u ^ s` (`0 ≤ s < Q`) for a commutative
`F₀`-algebra `K` admitting a power basis `1, u, …, u ^ (Q - 1)` whose generator `u` satisfies
the generalized Artin–Schreier relation `u ^ Q = (-a) • u + algebraMap F₀ K b` with `Q > 1`
and `(Q : F₀) = 0`.

## Main results

* `PaperLib.FieldTheory.trace_pow_artinSchreier_eq`: for `0 ≤ s < Q`,
  `Algebra.trace F₀ K (u ^ s) = if s = Q - 1 then a else 0`.

## References

* Serge Lang, *Algebra*, Revised 3rd ed., Graduate Texts in Mathematics, vol. 211, Springer, 2002,
  DOI `10.1007/978-1-4613-0041-0`.
* Henning Stichtenoth, *Algebraic Function Fields and Codes*, 2nd ed., Graduate Texts in
  Mathematics, vol. 254, Springer, 2009, DOI `10.1007/978-3-540-76878-4`.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace PaperLib.FieldTheory

/-- In a commutative `F₀`-algebra `K` with `Q > 1`, `(Q : F₀) = 0`, and a power basis
`1, u, …, u ^ (Q - 1)` satisfying the generalized Artin–Schreier relation
`u ^ Q = (-a) • u + algebraMap F₀ K b`, the algebra trace of `u ^ s` (`0 ≤ s < Q`) equals `a`
when `s = Q - 1` and `0` otherwise. -/
theorem trace_pow_artinSchreier_eq {F₀ K : Type*} [CommRing F₀] [CommRing K] [Algebra F₀ K]
    {Q : ℕ} (hQ : 1 < Q) (hQ_zero : (Q : F₀) = 0)
    {u : K} {a b : F₀}
    (hu : u ^ Q = (-a) • u + algebraMap F₀ K b)
    (hpb : Module.Basis (Fin Q) F₀ K)
    (hpb_eq : ∀ j : Fin Q, hpb j = u ^ j.val)
    (s : ℕ) (hs : s < Q) :
    Algebra.trace F₀ K (u ^ s) = if s = Q - 1 then a else 0 := by
  have htrace :
      Algebra.trace F₀ K (u ^ s) = ∑ j : Fin Q, hpb.repr (u ^ (s + j.val)) j := by
    rw [Algebra.trace_eq_matrix_trace hpb, Matrix.trace]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [Matrix.diag_apply, Algebra.leftMulMatrix_eq_repr_mul, hpb_eq, ← pow_add]
  have hdiag_lt : ∀ j : Fin Q, s + j.val < Q →
      hpb.repr (u ^ (s + j.val)) j = if s = 0 then 1 else 0 := by
    intro j hlt
    have hpow : u ^ (s + j.val) = hpb ⟨s + j.val, hlt⟩ := (hpb_eq ⟨s + j.val, hlt⟩).symm
    rw [hpow, hpb.repr_self, Finsupp.single_apply]
    by_cases hs0 : s = 0
    · subst hs0
      simp
    · have hne : (⟨s + j.val, hlt⟩ : Fin Q) ≠ j := by
        intro h
        have hval := congrArg Fin.val h
        dsimp at hval
        omega
      simp [hs0, hne]
  have hdiag_ge : ∀ j : Fin Q, Q ≤ s + j.val →
      hpb.repr (u ^ (s + j.val)) j = if s = Q - 1 then -a else 0 := by
    intro j hge
    set r : ℕ := s + j.val - Q
    have hr_lt : r < Q := by omega
    have hr1_lt : r + 1 < Q := by omega
    have hsplit : s + j.val = Q + r := by omega
    have hpow :
        u ^ (s + j.val) = (-a) • hpb ⟨r + 1, hr1_lt⟩ + b • hpb ⟨r, hr_lt⟩ := by
      rw [hsplit, pow_add, hu, add_mul, smul_mul_assoc, ← pow_succ', ← Algebra.smul_def,
        hpb_eq ⟨r + 1, hr1_lt⟩, hpb_eq ⟨r, hr_lt⟩]
    rw [hpow, map_add, map_smul, map_smul, Finsupp.coe_add, Finsupp.coe_smul, Finsupp.coe_smul,
      Pi.add_apply, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul,
      hpb.repr_self, hpb.repr_self, Finsupp.single_apply, Finsupp.single_apply]
    have hne_r : (⟨r, hr_lt⟩ : Fin Q) ≠ j := by
      intro h
      have hval := congrArg Fin.val h
      dsimp at hval
      omega
    rw [ite_eq_right hne_r, mul_zero, add_zero]
    by_cases hsQ : s = Q - 1
    · have heq_r1 : (⟨r + 1, hr1_lt⟩ : Fin Q) = j := Fin.ext (by dsimp [r]; omega)
      simp [hsQ, heq_r1]
    · have hne_r1 : (⟨r + 1, hr1_lt⟩ : Fin Q) ≠ j := by
        intro h
        have hval := congrArg Fin.val h
        dsimp [r] at hval
        omega
      simp [hsQ, hne_r1]
  rw [htrace]
  by_cases hs0 : s = 0
  · have hsne : s ≠ Q - 1 := by omega
    rw [ite_eq_right hsne]
    calc
      ∑ j : Fin Q, hpb.repr (u ^ (s + j.val)) j
          = ∑ _j : Fin Q, (1 : F₀) := by
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [hdiag_lt j (by omega), ite_eq_left hs0]
      _ = (Q : F₀) := by simp
      _ = 0 := hQ_zero
  · by_cases hsQ : s = Q - 1
    · rw [ite_eq_left hsQ]
      have hQpos : 0 < Q := by omega
      let j0 : Fin Q := ⟨0, hQpos⟩
      have hsum :
          ∑ j : Fin Q, hpb.repr (u ^ (s + j.val)) j =
            ∑ j : Fin Q, if j = j0 then (0 : F₀) else -a := by
        refine Finset.sum_congr rfl fun j _ => ?_
        by_cases hj : j = j0
        · rw [ite_eq_left hj, hj]
          have hlt : s + j0.val < Q := by dsimp [j0]; omega
          rw [hdiag_lt j0 hlt, ite_eq_right hs0]
        · rw [ite_eq_right hj]
          have hj_pos : 0 < j.val := by
            by_contra h
            apply hj
            exact Fin.ext (by dsimp [j0]; omega)
          have hge : Q ≤ s + j.val := by omega
          rw [hdiag_ge j hge, ite_eq_left hsQ]
      rw [hsum]
      simp only [Finset.sum_ite, Finset.sum_const_zero, zero_add, Finset.sum_const, nsmul_eq_mul]
      have hcard : (Finset.univ.filter fun x : Fin Q => ¬x = j0).card = Q - 1 := by
        have h1 : (Finset.univ.filter fun x : Fin Q => ¬x = j0) = Finset.univ.erase j0 := by
          ext x
          simp [and_comm]
        rw [h1, Finset.card_erase_of_mem (Finset.mem_univ j0), Finset.card_univ, Fintype.card_fin]
      rw [hcard]
      have hQm1 : ((Q - 1 : ℕ) : F₀) = -1 := by
        have hcast : ((Q - 1 : ℕ) : F₀) + 1 = (Q : F₀) := by
          simpa using congrArg (Nat.cast : ℕ → F₀) (Nat.sub_add_cancel (by omega : 1 ≤ Q))
        rw [hQ_zero] at hcast
        exact eq_neg_of_add_eq_zero_left hcast
      rw [hQm1, neg_one_mul, neg_neg]
    · rw [ite_eq_right hsQ]
      refine Finset.sum_eq_zero fun j _ => ?_
      by_cases hlt : s + j.val < Q
      · rw [hdiag_lt j hlt, ite_eq_right hs0]
      · rw [hdiag_ge j (by omega), ite_eq_right hsQ]

private example :
    let p : Polynomial (ZMod 2) := Polynomial.X ^ 2 + Polynomial.X + 1
    let u : AdjoinRoot p := AdjoinRoot.root p
    Algebra.trace (ZMod 2) (AdjoinRoot p) (u ^ 0) = 0 ∧
      Algebra.trace (ZMod 2) (AdjoinRoot p) (u ^ 1) = 1 := by
  intro p u
  have hp_monic : p.Monic := by
    dsimp [p]
    rw [add_assoc]
    exact Polynomial.monic_X_pow_add (by
      calc (Polynomial.X + (1 : Polynomial (ZMod 2))).degree
          ≤ max (Polynomial.X : Polynomial (ZMod 2)).degree (1 : Polynomial (ZMod 2)).degree :=
            Polynomial.degree_add_le _ _
        _ < (2 : ℕ) := by
            simp)
  have hp_deg : p.natDegree = 2 := by
    dsimp [p]
    rw [add_assoc]
    have hdeg_lt : (Polynomial.X + (1 : Polynomial (ZMod 2))).natDegree <
        (Polynomial.X ^ 2 : Polynomial (ZMod 2)).natDegree := by
      have h1 : (Polynomial.X + (1 : Polynomial (ZMod 2))).natDegree ≤ 1 := by
        refine (Polynomial.natDegree_add_le _ _).trans ?_
        simp
      rw [Polynomial.natDegree_X_pow]
      omega
    rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt hdeg_lt, Polynomial.natDegree_X_pow]
  let pb := AdjoinRoot.powerBasis' hp_monic
  have hdim : pb.dim = 2 := by
    simp [pb, hp_deg]
  let hpb : Module.Basis (Fin 2) (ZMod 2) (AdjoinRoot p) :=
    pb.basis.reindex (finCongr hdim)
  have hpb_eq : ∀ j : Fin 2, hpb j = u ^ j.val := by
    intro j
    simp [hpb, pb, u]
  have hu : u ^ 2 = (-1 : ZMod 2) • u + algebraMap (ZMod 2) (AdjoinRoot p) 1 := by
    have hroot : u ^ 2 + u + 1 = 0 := by
      simpa [p, u] using AdjoinRoot.eval₂_root p
    have htwo : (2 : AdjoinRoot p) = 0 := by
      rw [← map_ofNat (algebraMap (ZMod 2) (AdjoinRoot p)) 2]
      simp [show (2 : ZMod 2) = 0 by decide]
    have hsmul : (-1 : ZMod 2) • u = -u := by
      rw [neg_smul, one_smul]
    rw [hsmul, map_one]
    linear_combination hroot - htwo
  have h0 := trace_pow_artinSchreier_eq (Q := 2) (by decide) (by decide) hu hpb hpb_eq 0 (by decide)
  have h1 := trace_pow_artinSchreier_eq (Q := 2) (by decide) (by decide) hu hpb hpb_eq 1 (by decide)
  exact ⟨by simpa using h0, by simpa using h1⟩

end PaperLib.FieldTheory
