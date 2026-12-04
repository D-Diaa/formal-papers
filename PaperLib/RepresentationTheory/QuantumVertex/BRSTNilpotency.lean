module

public import PaperLib.RepresentationTheory.QuantumVertex.GhostBRST
public import Mathlib.Algebra.Lie.Nilpotent

import Mathlib.Tactic.Abel
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Ring

/-!
# Nilpotency of the Quantum BRST Differential

Establishes the square-zero property $Q^2 = 0$ for the quantum BRST differential
`brstDifferential` on `BRSTSpace M d K` attached to a finite-dimensional nilpotent Lie algebra `N`,
a smooth loop-algebra representation `M`, and a Lie-algebra character `χ : N →ₗ[K] K` vanishing on
`[N, N]`, proved unconditionally under standard Lean axioms:

1. **Pure-ghost cubic nilpotency**: commutation of `dGhGhost ^ 2` with ghost and antighost modes
   (`comm_dGhGhost_sq_c`, `comm_dGhGhost_sq_b`) via the Jacobi identity and nilpotent adjoint
   trace vanishing, yielding `dGhGhost_sq_eq_zero` and `dGh_sq_eq_zero`.
2. **Matter-ghost and character-shift anticommutators**: `dMat_sq_add_anticomm_dGh_eq_zero`,
   `dChi_sq_eq_zero`, `dMat_anticomm_dChi_eq_zero`, and `dGh_anticomm_dChi_eq_zero`.
3. **Total BRST nilpotency**: `brstDifferential_sq_eq_zero` and `brstDifferential_comp_eq_zero`.
-/

public section

noncomputable section

open Finset
open scoped DirectSum TensorProduct

namespace WAlgebra

section Nilpotency
attribute [local instance 100] LieRing.ofAssociativeRing

private lemma lTensor_mul {M : Type*} {d : ℕ} {K : Type*} [CommRing K] [AddCommGroup M]
    [Module K M] {A B : Module.End K (GhostFock d K)} :
    LinearMap.lTensor M (A * B) = LinearMap.lTensor M A * LinearMap.lTensor M B := by
  rw [Module.End.mul_eq_comp, Module.End.mul_eq_comp, LinearMap.lTensor_comp]

section GhostCubicHelpers
variable {d : ℕ} {K : Type*} [CommRing K]

private lemma ghostCubicTerm_anticomm_c (α β γ δ : Fin d) (r s t k : ℤ) :
    ghostCubicTerm d K α β γ r s t * cGhostMode d K δ k +
      cGhostMode d K δ k * ghostCubicTerm d K α β γ r s t =
      if γ = δ ∧ t + k = -1 then cGhostMode d K α r * cGhostMode d K β s else 0 := by
  have hc2 : cGhostMode d K δ k * (cGhostMode d K α r * cGhostMode d K β s) =
      cGhostMode d K α r * cGhostMode d K β s * cGhostMode d K δ k := by
    rw [← mul_assoc, cGhostMode_mul_neg δ α, neg_mul, mul_assoc, cGhostMode_mul_neg δ β,
      mul_neg, neg_neg, mul_assoc]
  rw [ghostCubicTerm_def]; by_cases ht : 0 ≤ t <;> simp only [ht, ↓reduceIte]
  · rw [mul_assoc (cGhostMode d K α r * cGhostMode d K β s) _, ← mul_assoc (cGhostMode d K δ k),
      hc2, mul_assoc (cGhostMode d K α r * cGhostMode d K β s) _, ← mul_add,
      bGhostMode_cGhostMode_anticomm]; split_ifs <;> simp
  · rw [mul_assoc (bGhostMode d K γ t), mul_assoc (bGhostMode d K γ t) _ (cGhostMode d K δ k),
      ← hc2, ← mul_assoc (bGhostMode d K γ t), ← mul_assoc (cGhostMode d K δ k), ← add_mul,
      bGhostMode_cGhostMode_anticomm]; split_ifs <;> simp

private lemma b_comm_cc (α β δ : Fin d) (r s k : ℤ) :
    bGhostMode d K δ k * (cGhostMode d K α r * cGhostMode d K β s) -
      cGhostMode d K α r * cGhostMode d K β s * bGhostMode d K δ k =
      (if α = δ ∧ r + k = -1 then 1 else 0) * cGhostMode d K β s -
      (if β = δ ∧ s + k = -1 then 1 else 0) * cGhostMode d K α r := by
  have h1 := eq_sub_of_add_eq' (cGhostMode_bGhostMode_anticomm d K α δ r k)
  have h2 := eq_sub_of_add_eq' (cGhostMode_bGhostMode_anticomm d K β δ s k)
  rw [← mul_assoc, h1, sub_mul, mul_assoc, h2, mul_sub]
  split_ifs <;> simp only [one_mul, zero_mul, mul_one, mul_zero] <;> noncomm_ring

private lemma ghostBound_c_le (α : Fin d) (n : ℤ) (v : GhostFock d K) :
    (ghostBound (cGhostMode d K α n v) : ℤ) ≤ ghostBound v + |n| + 1 := by
  have h := ghostBound_mode_le true α n v; simp only [↓reduceIte] at h
  have := Int.natCast_natAbs n; omega

private lemma ghostBound_b_le (α : Fin d) (n : ℤ) (v : GhostFock d K) :
    (ghostBound (bGhostMode d K α n v) : ℤ) ≤ ghostBound v + |n| + 1 := by
  have h := ghostBound_mode_le false α n v; simp only [Bool.false_eq_true, ↓reduceIte] at h
  have := Int.natCast_natAbs n; omega

private lemma cGhostMode_triple_zero_of_bound (a b c : Fin d) {p₁ p₂ p₃ : ℤ} (v : GhostFock d K)
    (h : (ghostBound v : ℤ) ≤ p₁ ∨ (ghostBound v : ℤ) ≤ p₂ ∨ (ghostBound v : ℤ) ≤ p₃) :
    (cGhostMode d K a p₁ * cGhostMode d K b p₂ * cGhostMode d K c p₃) v = 0 := by
  rcases h with h1 | h2 | h3
  · rw [cGhostMode_mul_neg a b, neg_mul, mul_assoc, cGhostMode_mul_neg a c, mul_neg, neg_neg]
    simp only [mul_apply_eq_comp, (ghostMode_zero_of_bound d K a v h1).2, map_zero]
  · rw [mul_assoc, cGhostMode_mul_neg b c, mul_neg]
    simp [mul_apply_eq_comp, (ghostMode_zero_of_bound d K b v h2).2]
  · simp only [mul_apply_eq_comp, (ghostMode_zero_of_bound d K c v h3).2, map_zero]

private lemma ghostCubicTerm_swap_left (α β γ : Fin d) (r s t : ℤ) :
    ghostCubicTerm d K α β γ r s t = -ghostCubicTerm d K β α γ s r t := by
  rw [ghostCubicTerm_def, ghostCubicTerm_def]
  split_ifs <;> simp [cGhostMode_mul_neg α β, mul_assoc]

end GhostCubicHelpers

private def ghostBCPair (d : ℕ) (K : Type*) [CommRing K] (β γ : Fin d) (s t : ℤ) :
    Module.End K (GhostFock d K) :=
  if 0 ≤ t then -(cGhostMode d K β s * bGhostMode d K γ t)
  else bGhostMode d K γ t * cGhostMode d K β s

private lemma ghostBCPair_eq_zero_of_bound {d : ℕ} {K : Type*} [CommRing K] (β γ : Fin d)
    {s t : ℤ} (v : GhostFock d K)
    (h : (ghostBound v : ℤ) ≤ t ∨ (t < 0 ∧ (ghostBound v : ℤ) ≤ s)) :
    ghostBCPair d K β γ s t v = 0 := by
  rw [ghostBCPair]; rcases h with ht | ⟨ht0, hs⟩
  · have hB1 : 1 ≤ (ghostBound v : ℤ) := by rw [ghostBound_def]; omega
    rw [ite_eq_left_iff.mpr fun hc ↦ absurd (by omega) hc, LinearMap.neg_apply,
      mul_apply_eq_comp, (ghostMode_zero_of_bound d K γ v ht).1, map_zero, neg_zero]
  · rw [ite_eq_right_iff.mpr fun hc ↦ absurd hc (by omega), mul_apply_eq_comp,
      (ghostMode_zero_of_bound d K β v hs).2, map_zero]

private lemma ghostCubicTerm_anticomm_b {d : ℕ} {K : Type*} [CommRing K]
    (α β γ δ : Fin d) (r s t k : ℤ) :
    ghostCubicTerm d K α β γ r s t * bGhostMode d K δ k +
      bGhostMode d K δ k * ghostCubicTerm d K α β γ r s t =
      (if β = δ ∧ s + k = -1 then ghostBCPair d K α γ r t else 0) -
      (if α = δ ∧ r + k = -1 then ghostBCPair d K β γ s t else 0) := by
  rw [ghostCubicTerm_def, ghostBCPair, ghostBCPair]
  by_cases ht : 0 ≤ t <;> simp only [ht, ↓reduceIte]
  · have h1 : cGhostMode d K α r * cGhostMode d K β s * bGhostMode d K γ t *
        bGhostMode d K δ k =
        -(cGhostMode d K α r * cGhostMode d K β s * bGhostMode d K δ k *
          bGhostMode d K γ t) := by
      rw [mul_assoc (_ * _), bGhostMode_mul_neg γ δ, mul_neg, ← mul_assoc]
    rw [show cGhostMode d K α r * cGhostMode d K β s * bGhostMode d K γ t * bGhostMode d K δ k +
        bGhostMode d K δ k * (cGhostMode d K α r * cGhostMode d K β s * bGhostMode d K γ t) =
        (bGhostMode d K δ k * (cGhostMode d K α r * cGhostMode d K β s) -
          cGhostMode d K α r * cGhostMode d K β s * bGhostMode d K δ k) * bGhostMode d K γ t by
      rw [h1, ← mul_assoc (bGhostMode d K δ k), sub_mul]; noncomm_ring, b_comm_cc]
    split_ifs <;> simp only [one_mul, zero_mul] <;> noncomm_ring
  · have h1 : bGhostMode d K δ k *
        (bGhostMode d K γ t * cGhostMode d K α r * cGhostMode d K β s) =
        -(bGhostMode d K γ t *
          (bGhostMode d K δ k * (cGhostMode d K α r * cGhostMode d K β s))) := by
      rw [mul_assoc (bGhostMode d K γ t), ← mul_assoc (bGhostMode d K δ k),
        bGhostMode_mul_neg δ γ, neg_mul, mul_assoc]
    rw [show bGhostMode d K γ t * cGhostMode d K α r * cGhostMode d K β s * bGhostMode d K δ k +
        bGhostMode d K δ k *
          (bGhostMode d K γ t * cGhostMode d K α r * cGhostMode d K β s) =
        -(bGhostMode d K γ t * (bGhostMode d K δ k * (cGhostMode d K α r * cGhostMode d K β s) -
          cGhostMode d K α r * cGhostMode d K β s * bGhostMode d K δ k)) by
      rw [h1, mul_assoc (bGhostMode d K γ t), mul_assoc (bGhostMode d K γ t), mul_sub]
      noncomm_ring, b_comm_cc]
    split_ifs <;> simp only [one_mul, zero_mul] <;> noncomm_ring

private lemma sum_Ico_ite_eq {V : Type*} [AddCommMonoid V] {M a : ℤ} (ha : a ∈ Ico (-M) M)
    (f : ℤ → V) : (∑ r ∈ Ico (-M) M, if r = a then f r else 0) = f a := by
  rw [sum_eq_single a (fun _ _ h ↦ ite_eq_right_iff.mpr fun h' ↦ absurd h' h)
    (fun hm ↦ absurd ha hm), ite_eq_left_iff.mpr fun h ↦ absurd rfl h]

section GhostLieHelpers
variable {d : ℕ} {K N : Type*} [CommRing K] [LieRing N] [LieAlgebra K N]
  (basisN : Module.Basis (Fin d) K N)

private lemma dGhGhost_anticomm_c_apply (δ : Fin d) (k : ℤ) (v : GhostFock d K) {M : ℤ}
    (hv : 2 * (ghostBound v : ℤ) + |k| + 5 ≤ M)
    (hc : 2 * (ghostBound (cGhostMode d K δ k v) : ℤ) + |k| + 5 ≤ M) :
    dGhGhost basisN (cGhostMode d K δ k v) + cGhostMode d K δ k (dGhGhost basisN v) =
      ∑ r ∈ Ico (-M) M, ∑ α : Fin d, ∑ β : Fin d, basisN.repr ⁅basisN α, basisN β⁆ δ •
        (cGhostMode d K α r * cGhostMode d K β (k - 1 - r)) v := by
  have := abs_nonneg k; have := neg_abs_le k; have := le_abs_self k
  rw [dGhGhost_apply_eq_sum basisN (cGhostMode d K δ k v) (M := M) (by omega),
    dGhGhost_apply_eq_sum basisN v (M := M) (by omega), map_sum, ← sum_add_distrib]
  have hS : ∀ p ∈ Ico (-M) M ×ˢ Ico (-M) M,
      (∑ α, ∑ β, ∑ γ, basisN.repr ⁅basisN α, basisN β⁆ γ •
        ghostCubicTerm d K α β γ p.1 (-2 - p.1 - p.2) p.2 (cGhostMode d K δ k v)) +
      cGhostMode d K δ k (∑ α, ∑ β, ∑ γ, basisN.repr ⁅basisN α, basisN β⁆ γ •
        ghostCubicTerm d K α β γ p.1 (-2 - p.1 - p.2) p.2 v) =
      if p.2 = -1 - k then ∑ α : Fin d, ∑ β : Fin d, basisN.repr ⁅basisN α, basisN β⁆ δ •
        (cGhostMode d K α p.1 * cGhostMode d K β (k - 1 - p.1)) v else 0 := fun p _ ↦ by
    simp only [map_sum, map_smul, ← sum_add_distrib, ← smul_add,
      ← LinearMap.add_apply, ← mul_apply_eq_comp, ghostCubicTerm_anticomm_c]
    split_ifs with hp2
    · refine sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦ ?_
      rw [sum_eq_single δ (fun _ _ h ↦ by simp [h]) (fun hm ↦ absurd (mem_univ δ) hm),
        ite_eq_left_iff.mpr fun h ↦ absurd ⟨rfl, by omega⟩ h,
        show -2 - p.1 - p.2 = k - 1 - p.1 by omega]
    · exact sum_eq_zero fun _ _ ↦ sum_eq_zero fun _ _ ↦ sum_eq_zero fun _ _ ↦ by
        rw [ite_eq_right_iff.mpr fun h ↦ absurd (by omega) hp2, LinearMap.zero_apply, smul_zero]
  rw [sum_congr rfl hS, sum_product]; dsimp only; rw [sum_comm]
  refine (sum_eq_single (-1 - k) (fun _ _ h ↦ sum_eq_zero fun _ _ ↦
    ite_eq_right_iff.mpr fun h' ↦ absurd h' h) fun hm ↦
      absurd (mem_Ico.mpr (by omega)) hm).trans (sum_congr rfl fun _ _ ↦ by simp)

private lemma dGhGhost_anticomm_b_apply (δ : Fin d) (k : ℤ) (v : GhostFock d K) {M : ℤ}
    (hv : 2 * (ghostBound v : ℤ) + |k| + 5 ≤ M)
    (hb : 2 * (ghostBound (bGhostMode d K δ k v) : ℤ) + |k| + 5 ≤ M) :
    dGhGhost basisN (bGhostMode d K δ k v) + bGhostMode d K δ k (dGhGhost basisN v) =
      (-2 : K) • ∑ t ∈ Ico (-M) M, ∑ β : Fin d, ∑ γ : Fin d,
        basisN.repr ⁅basisN δ, basisN β⁆ γ • ghostBCPair d K β γ (k - 1 - t) t v := by
  have := abs_nonneg k; have := neg_abs_le k; have := le_abs_self k
  rw [dGhGhost_apply_eq_sum basisN (bGhostMode d K δ k v) (M := M) (by omega),
    dGhGhost_apply_eq_sum basisN v (M := M) (by omega), map_sum, ← sum_add_distrib]
  have hS : ∀ p ∈ Ico (-M) M ×ˢ Ico (-M) M,
      (∑ α, ∑ β, ∑ γ, basisN.repr ⁅basisN α, basisN β⁆ γ •
        ghostCubicTerm d K α β γ p.1 (-2 - p.1 - p.2) p.2 (bGhostMode d K δ k v)) +
      bGhostMode d K δ k (∑ α, ∑ β, ∑ γ, basisN.repr ⁅basisN α, basisN β⁆ γ •
        ghostCubicTerm d K α β γ p.1 (-2 - p.1 - p.2) p.2 v) =
      (if p.1 = k - 1 - p.2 then ∑ α : Fin d, ∑ γ : Fin d,
        basisN.repr ⁅basisN α, basisN δ⁆ γ • ghostBCPair d K α γ (k - 1 - p.2) p.2 v else 0) -
      (if p.1 = -1 - k then ∑ β : Fin d, ∑ γ : Fin d,
        basisN.repr ⁅basisN δ, basisN β⁆ γ • ghostBCPair d K β γ (k - 1 - p.2) p.2 v else 0) :=
    fun p _ ↦ by
      simp only [map_sum, map_smul, ← sum_add_distrib, ← smul_add, ← LinearMap.add_apply,
        ← mul_apply_eq_comp, ghostCubicTerm_anticomm_b, LinearMap.sub_apply, smul_sub,
        sum_sub_distrib]; congr 1
      · rw [sum_comm]; split_ifs with hp1
        · rw [sum_eq_single δ (fun _ _ h ↦ sum_eq_zero fun _ _ ↦ sum_eq_zero fun _ _ ↦ by
            simp [h]) (fun hm ↦ absurd (mem_univ _) hm)]
          exact sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦ by
            rw [ite_eq_left_iff.mpr fun h ↦ absurd ⟨rfl, by omega⟩ h, hp1]
        · exact sum_eq_zero fun _ _ ↦ sum_eq_zero fun _ _ ↦ sum_eq_zero fun _ _ ↦ by
            rw [ite_eq_right_iff.mpr fun h ↦ absurd (by omega) hp1, LinearMap.zero_apply, smul_zero]
      · split_ifs with hp1
        · rw [sum_eq_single δ (fun _ _ h ↦ sum_eq_zero fun _ _ ↦ sum_eq_zero fun _ _ ↦ by
            simp [h]) (fun hm ↦ absurd (mem_univ _) hm)]
          exact sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦ by
            rw [ite_eq_left_iff.mpr fun h ↦ absurd ⟨rfl, by omega⟩ h,
              show -2 - p.1 - p.2 = k - 1 - p.2 by omega]
        · exact sum_eq_zero fun _ _ ↦ sum_eq_zero fun _ _ ↦ sum_eq_zero fun _ _ ↦ by
            rw [ite_eq_right_iff.mpr fun h ↦ absurd (by omega) hp1, LinearMap.zero_apply, smul_zero]
  rw [sum_congr rfl hS, sum_sub_distrib, sum_product, sum_product]; dsimp only
  rw [sum_comm (s := Ico (-M) M) (t := Ico (-M) M)]
  conv_lhs => arg 2; rw [sum_comm (s := Ico (-M) M) (t := Ico (-M) M)]
  have hA : ∑ t ∈ Ico (-M) M, ∑ r ∈ Ico (-M) M, (if r = k - 1 - t then ∑ α : Fin d, ∑ γ : Fin d,
      basisN.repr ⁅basisN α, basisN δ⁆ γ • ghostBCPair d K α γ (k - 1 - t) t v else 0) =
      ∑ t ∈ Ico (-M) M, ∑ β : Fin d, ∑ γ : Fin d,
        -(basisN.repr ⁅basisN δ, basisN β⁆ γ) • ghostBCPair d K β γ (k - 1 - t) t v :=
    sum_congr rfl fun t ht ↦ by
      rw [mem_Ico] at ht; by_cases hkt : k - 1 - t ∈ Ico (-M) M
      · rw [sum_Ico_ite_eq hkt]; exact sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦ by
          rw [← lie_skew, map_neg, Finsupp.coe_neg, Pi.neg_apply]
      · rw [sum_eq_zero fun r hr ↦ by rw [ite_eq_right_iff]; intro h; exact absurd (h ▸ hr) hkt]
        rw [mem_Ico, not_and_or, not_le, not_lt] at hkt
        exact (sum_eq_zero fun β _ ↦ sum_eq_zero fun γ _ ↦ by
          rw [ghostBCPair_eq_zero_of_bound β γ v (by rcases hkt with h | h <;> [left; right] <;>
            [omega; exact ⟨by omega, by omega⟩]), smul_zero]).symm
  have hB : ∑ t ∈ Ico (-M) M, ∑ r ∈ Ico (-M) M, (if r = -1 - k then ∑ β : Fin d, ∑ γ : Fin d,
      basisN.repr ⁅basisN δ, basisN β⁆ γ • ghostBCPair d K β γ (k - 1 - t) t v else 0) =
      ∑ t ∈ Ico (-M) M, ∑ β : Fin d, ∑ γ : Fin d,
        basisN.repr ⁅basisN δ, basisN β⁆ γ • ghostBCPair d K β γ (k - 1 - t) t v :=
    sum_congr rfl fun _ _ ↦ sum_Ico_ite_eq (mem_Ico.mpr (by omega)) _
  rw [hA, hB, smul_sum, ← sum_sub_distrib]; refine sum_congr rfl fun _ _ ↦ ?_
  rw [smul_sum, ← sum_sub_distrib]; refine sum_congr rfl fun _ _ ↦ ?_
  rw [smul_sum, ← sum_sub_distrib]; refine sum_congr rfl fun _ _ ↦ ?_; rw [neg_smul]; module

private lemma sum_repr_lie_left (x y : N) (c : Fin d) :
    (∑ α : Fin d, basisN.repr x α * basisN.repr ⁅basisN α, y⁆ c) = basisN.repr ⁅x, y⁆ c := by
  conv_rhs => rw [← basisN.sum_repr x]
  simp only [sum_lie, smul_lie, map_sum, map_smul, ← Finsupp.lapply_apply (R := K), smul_eq_mul]

private lemma sum_repr_lie_right (x y : N) (c : Fin d) :
    (∑ α : Fin d, basisN.repr x α * basisN.repr ⁅y, basisN α⁆ c) = basisN.repr ⁅y, x⁆ c := by
  conv_rhs => rw [← basisN.sum_repr x]
  simp only [lie_sum, lie_smul, map_sum, map_smul, ← Finsupp.lapply_apply (R := K), smul_eq_mul]

private lemma sum_repr_nest {V : Type*} [AddCommGroup V] [Module K V]
    (x : Fin d → Fin d → N) (y : Fin d → N) (z : Fin d) (f : Fin d → Fin d → Fin d → V) :
    (∑ α : Fin d, ∑ β : Fin d, ∑ μ : Fin d, ∑ ν : Fin d,
      basisN.repr ⁅basisN α, y β⁆ z • basisN.repr (x μ ν) α • f μ ν β) =
      ∑ μ : Fin d, ∑ ν : Fin d, ∑ β : Fin d, basisN.repr ⁅x μ ν, y β⁆ z • f μ ν β := by
  rw [Finset.sum_comm]; refine (sum_congr rfl fun β _ ↦ Finset.sum_comm.trans
    (sum_congr rfl fun μ _ ↦ Finset.sum_comm.trans (sum_congr rfl fun ν _ ↦ ?_))).trans
    (Finset.sum_comm.trans (sum_congr rfl fun _ _ ↦ Finset.sum_comm))
  simp_rw [← sum_repr_lie_left basisN (x μ ν) (y β) z, sum_smul, smul_smul, mul_comm]

private lemma sum_repr_nest_right {V : Type*} [AddCommGroup V] [Module K V] (δ : Fin d)
    (f : Fin d → Fin d → Fin d → V) :
    (∑ β : Fin d, ∑ γ : Fin d, ∑ μ : Fin d, ∑ ν : Fin d,
      basisN.repr ⁅basisN δ, basisN β⁆ γ • basisN.repr ⁅basisN μ, basisN ν⁆ β • f μ ν γ) =
      ∑ μ : Fin d, ∑ ν : Fin d, ∑ γ : Fin d,
        basisN.repr ⁅basisN δ, ⁅basisN μ, basisN ν⁆⁆ γ • f μ ν γ := by
  rw [Finset.sum_comm]; refine (sum_congr rfl fun γ _ ↦ Finset.sum_comm.trans
    (sum_congr rfl fun μ _ ↦ Finset.sum_comm.trans (sum_congr rfl fun ν _ ↦ ?_))).trans
    (Finset.sum_comm.trans (sum_congr rfl fun _ _ ↦ Finset.sum_comm))
  simp_rw [← sum_repr_lie_right basisN ⁅basisN μ, basisN ν⁆ (basisN δ) γ, sum_smul, smul_smul,
    mul_comm]

private lemma sum_repr_nest_left {V : Type*} [AddCommGroup V] [Module K V] (δ : Fin d)
    (f : Fin d → Fin d → Fin d → V) :
    (∑ β : Fin d, ∑ γ : Fin d, ∑ μ : Fin d, ∑ ν : Fin d,
      basisN.repr ⁅basisN δ, basisN β⁆ γ • basisN.repr ⁅basisN γ, basisN μ⁆ ν • f β μ ν) =
      ∑ β : Fin d, ∑ μ : Fin d, ∑ ν : Fin d,
        basisN.repr ⁅⁅basisN δ, basisN β⁆, basisN μ⁆ ν • f β μ ν := by
  refine sum_congr rfl fun β _ ↦ Finset.sum_comm.trans (sum_congr rfl fun μ _ ↦
    Finset.sum_comm.trans (sum_congr rfl fun ν _ ↦ ?_))
  simp_rw [← sum_repr_lie_left basisN ⁅basisN δ, basisN β⁆ (basisN μ) ν, sum_smul, smul_smul]

private lemma dGhGhost_vac : dGhGhost basisN (ghostVacuum d K) = 0 := by
  rw [dGhGhost_apply_eq_sum basisN (ghostVacuum d K)
    (M := 2 * (ghostBound (ghostVacuum d K) : ℤ) + 2) le_rfl]
  refine sum_eq_zero fun p _ ↦ sum_eq_zero fun α _ ↦ sum_eq_zero fun β _ ↦
    sum_eq_zero fun γ _ ↦ ?_
  suffices ghostCubicTerm d K α β γ p.1 (-2 - p.1 - p.2) p.2 (ghostVacuum d K) = 0 by
    rw [this, smul_zero]
  rw [ghostCubicTerm_def]; split_ifs with hp2
  · simp only [mul_apply_eq_comp, (ghostMode_vac_zero d K γ hp2).1, map_zero]
  · by_cases hs : 0 ≤ (-2 - p.1 - p.2 : ℤ)
    · simp only [mul_apply_eq_comp, (ghostMode_vac_zero d K β hs).2, map_zero]
    · rw [mul_assoc, cGhostMode_mul_neg α β, mul_neg, LinearMap.neg_apply, mul_apply_eq_comp,
        mul_apply_eq_comp, (ghostMode_vac_zero d K α (by omega)).2, map_zero, map_zero, neg_zero]

end GhostLieHelpers

private lemma sum_structureConstants_trace_eq_zero {d : ℕ} {K N : Type*} [Field K] [LieRing N]
    [LieAlgebra K N] [LieRing.IsNilpotent N] (basisN : Module.Basis (Fin d) K N) (δ η : Fin d) :
    ∑ β : Fin d, ∑ γ : Fin d,
      basisN.repr ⁅basisN δ, basisN β⁆ γ * basisN.repr ⁅basisN γ, basisN η⁆ β = 0 := by
  let f : Module.End K N := LieModule.toEnd K N N (basisN δ) ∘ₗ LieModule.toEnd K N N (basisN η)
  have htr : LinearMap.trace K N f = 0 := isNilpotent_iff_eq_zero.mp
    (LinearMap.isNilpotent_trace_of_isNilpotent
      (LieModule.isNilpotent_toEnd_of_isNilpotent₂ K N N (basisN δ) (basisN η)))
  rw [LinearMap.trace_eq_matrix_trace K basisN f, Matrix.trace,
    LinearMap.toMatrix_comp basisN basisN basisN] at htr
  simp only [Matrix.diag_apply, Matrix.mul_apply, LinearMap.toMatrix_apply,
    LieModule.toEnd_apply_apply] at htr
  have hneg (γ β : Fin d) : basisN.repr ⁅basisN δ, basisN β⁆ γ *
      basisN.repr ⁅basisN γ, basisN η⁆ β = -(basisN.repr ⁅basisN δ, basisN β⁆ γ *
      basisN.repr ⁅basisN η, basisN γ⁆ β) := by
    rw [← lie_skew (basisN γ) (basisN η), map_neg, Finsupp.coe_neg, Pi.neg_apply]; ring
  simp_rw [hneg, sum_neg_distrib] at htr ⊢
  rw [Finset.sum_comm (s := univ) (t := univ)] at htr; rw [htr, neg_zero]

private lemma sum_Ico_bij {V : Type*} [AddCommMonoid V] {L M : ℤ} {S : Finset (ℤ × ℤ × ℤ)}
    (φ : ℤ × ℤ → ℤ × ℤ × ℤ) (ψ : ℤ × ℤ × ℤ → ℤ × ℤ) (F : ℤ × ℤ × ℤ → V)
    (hF : ∀ p, F p ≠ 0 → p ∈ S) (hψ : ∀ q ∈ S, ψ q ∈ Ico (-L) L ×ˢ Ico (-M) M)
    (hφψ : ∀ q ∈ S, φ (ψ q) = q) (hψφ : ∀ a b, φ (a, b) ∈ S → ψ (φ (a, b)) = (a, b)) :
    ∑ a ∈ Ico (-L) L, ∑ b ∈ Ico (-M) M, F (φ (a, b)) = ∑ q ∈ S, F q := by
  classical
  rw [← sum_product', ← sum_filter_ne_zero (s := Ico (-L) L ×ˢ Ico (-M) M)]
  symm; rw [← sum_filter_ne_zero (s := S)]
  refine sum_nbij' (fun q ↦ ψ q) (fun ab ↦ φ ab)
    (fun q hq ↦ by rw [mem_filter] at hq ⊢; exact ⟨hψ q hq.1, by simpa [hφψ q hq.1] using hq.2⟩)
    (fun ab hab ↦ by rw [mem_filter] at hab ⊢; exact ⟨hF (φ ab) hab.2, hab.2⟩)
    (fun q hq ↦ hφψ q (mem_filter.mp hq).1)
    (fun ab hab ↦ hψφ ab.1 ab.2 (hF (φ ab) (mem_filter.mp hab).2))
    (fun q hq ↦ congrArg F (hφψ q (mem_filter.mp hq).1).symm)

private def ghostS3 (B m : ℤ) : Finset (ℤ × ℤ × ℤ) :=
  (Ico (-B) B ×ˢ Ico (-B) B ×ˢ Ico (-B) B).filter fun q ↦ q.1 + q.2.1 + q.2.2 = m

private lemma mem_ghostS3_of_lt_bound {d : ℕ} {K : Type*} [Zero K] {B m : ℤ} {v : GhostFock d K}
    {q : ℤ × ℤ × ℤ} (hq : q.1 + q.2.1 + q.2.2 = m)
    (hB : 2 * (ghostBound v : ℤ) + |m| + 2 ≤ B) (h1 : q.1 < ghostBound v)
    (h2 : q.2.1 < ghostBound v) (h3 : q.2.2 < ghostBound v) : q ∈ ghostS3 B m := by
  have := abs_nonneg m; have := neg_abs_le m; have := le_abs_self m
  simp only [ghostS3, mem_filter, mem_product, mem_Ico]
  exact ⟨⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩, hq⟩

private lemma mem_ghostS3_of_triple_sum_ne_zero {d : ℕ} {K V : Type*} [Zero K]
    [AddCommMonoid V] {B m : ℤ} (v : GhostFock d K) {q : ℤ × ℤ × ℤ}
    (hq : q.1 + q.2.1 + q.2.2 = m) (hB : 2 * (ghostBound v : ℤ) + |m| + 2 ≤ B)
    (f : Fin d → Fin d → Fin d → V)
    (hbnd : ∀ a b c, ((ghostBound v : ℤ) ≤ q.1 ∨ (ghostBound v : ℤ) ≤ q.2.1 ∨
      (ghostBound v : ℤ) ≤ q.2.2) → f a b c = 0)
    (hne : (∑ a : Fin d, ∑ b : Fin d, ∑ c : Fin d, f a b c) ≠ 0) : q ∈ ghostS3 B m := by
  obtain ⟨a, _, ha⟩ := exists_ne_zero_of_sum_ne_zero hne
  obtain ⟨b, _, hb⟩ := exists_ne_zero_of_sum_ne_zero ha
  obtain ⟨c, _, hc⟩ := exists_ne_zero_of_sum_ne_zero hb
  exact mem_ghostS3_of_lt_bound hq hB (by_contra fun h ↦ hc (hbnd a b c (Or.inl (not_lt.mp h))))
    (by_contra fun h ↦ hc (hbnd a b c (Or.inr (Or.inl (not_lt.mp h)))))
    (by_contra fun h ↦ hc (hbnd a b c (Or.inr (Or.inr (not_lt.mp h)))))

private lemma sum_ghostS3_c_jacobi {d : ℕ} {K N : Type*} [Field K] [CharZero K] [LieRing N]
    [LieAlgebra K N] (basisN : Module.Basis (Fin d) K N) (δ : Fin d) (v : GhostFock d K)
    (B m : ℤ) :
    ∑ q ∈ ghostS3 B m, ∑ μ : Fin d, ∑ ν : Fin d, ∑ β : Fin d,
      basisN.repr ⁅⁅basisN μ, basisN ν⁆, basisN β⁆ δ •
        (cGhostMode d K μ q.1 * cGhostMode d K ν q.2.1 * cGhostMode d K β q.2.2) v = 0 := by
  let c := cGhostMode d K
  have hcyc (a b c' : Fin d) (p q r : ℤ) : c a p * c b q * c c' r = c b q * c c' r * c a p := by
    rw [cGhostMode_mul_neg a b, neg_mul, mul_assoc, cGhostMode_mul_neg a c', mul_neg, neg_neg,
      mul_assoc]
  have hmem1 {q : ℤ × ℤ × ℤ} (hq : q ∈ ghostS3 B m) : (q.2.2, q.1, q.2.1) ∈ ghostS3 B m := by
    simp only [ghostS3, mem_filter, mem_product, mem_Ico] at hq ⊢
    exact ⟨⟨hq.1.2.2, hq.1.1, hq.1.2.1⟩, by omega⟩
  have hmem2 {q : ℤ × ℤ × ℤ} (hq : q ∈ ghostS3 B m) : (q.2.1, q.2.2, q.1) ∈ ghostS3 B m := by
    simp only [ghostS3, mem_filter, mem_product, mem_Ico] at hq ⊢
    exact ⟨⟨hq.1.2.1, hq.1.2.2, hq.1.1⟩, by omega⟩
  let T1 := ∑ q ∈ ghostS3 B m, ∑ μ : Fin d, ∑ ν : Fin d, ∑ β : Fin d,
    basisN.repr ⁅⁅basisN μ, basisN ν⁆, basisN β⁆ δ • (c μ q.1 * c ν q.2.1 * c β q.2.2) v
  have hc1 : T1 = ∑ q ∈ ghostS3 B m, ∑ μ : Fin d, ∑ ν : Fin d, ∑ β : Fin d,
      basisN.repr ⁅⁅basisN ν, basisN β⁆, basisN μ⁆ δ • (c μ q.1 * c ν q.2.1 * c β q.2.2) v :=
    sum_nbij' (fun q ↦ (q.2.2, q.1, q.2.1)) (fun q ↦ (q.2.1, q.2.2, q.1)) (fun _ ↦ hmem1)
      (fun _ ↦ hmem2) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) fun q _ ↦
      (sum_congr rfl fun _ _ ↦ Finset.sum_comm).trans (Finset.sum_comm.trans
        (sum_congr rfl fun β _ ↦ sum_congr rfl fun μ _ ↦ sum_congr rfl fun ν _ ↦ by
          dsimp only; rw [← hcyc β μ ν q.2.2 q.1 q.2.1]))
  have hc2 : T1 = ∑ q ∈ ghostS3 B m, ∑ μ : Fin d, ∑ ν : Fin d, ∑ β : Fin d,
      basisN.repr ⁅⁅basisN β, basisN μ⁆, basisN ν⁆ δ • (c μ q.1 * c ν q.2.1 * c β q.2.2) v :=
    sum_nbij' (fun q ↦ (q.2.1, q.2.2, q.1)) (fun q ↦ (q.2.2, q.1, q.2.1)) (fun _ ↦ hmem2)
      (fun _ ↦ hmem1) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) fun q _ ↦
      Finset.sum_comm.trans (sum_congr rfl fun ν _ ↦ Finset.sum_comm.trans
        (sum_congr rfl fun β _ ↦ sum_congr rfl fun μ _ ↦ by
          dsimp only; rw [hcyc μ ν β q.1 q.2.1 q.2.2]))
  have h3 : (3 : K) • T1 = 0 := by
    rw [show (3 : K) • T1 = T1 + T1 + T1 by module]
    conv_lhs => arg 1; arg 1; dsimp only [T1]
    conv_lhs => arg 1; arg 2; rw [hc1]
    conv_lhs => arg 2; rw [hc2]
    simp only [← sum_add_distrib]
    refine sum_eq_zero fun _ _ ↦ sum_eq_zero fun μ _ ↦ sum_eq_zero fun ν _ ↦
      sum_eq_zero fun β _ ↦ ?_
    rw [← add_smul, ← add_smul, ← Finsupp.add_apply, ← Finsupp.add_apply, ← map_add, ← map_add,
      ← lie_skew ⁅basisN μ, basisN ν⁆ (basisN β), ← lie_skew ⁅basisN ν, basisN β⁆ (basisN μ),
      ← lie_skew ⁅basisN β, basisN μ⁆ (basisN ν), ← neg_add, ← neg_add, lie_jacobi,
      neg_zero, map_zero, Finsupp.zero_apply, zero_smul]
  exact (smul_eq_zero.mp h3).resolve_left (by norm_num)

/-- $d_{\mathrm{gh}}^{\mathrm{ghost}}{}^2$ commutes with every ghost mode $c^\delta_{(k)}$. -/
theorem comm_dGhGhost_sq_c {d : ℕ} {K N : Type*} [Field K] [CharZero K] [LieRing N]
    [LieAlgebra K N] (basisN : Module.Basis (Fin d) K N) (δ : Fin d) (k : ℤ) :
    dGhGhost basisN * dGhGhost basisN * cGhostMode d K δ k =
      cGhostMode d K δ k * (dGhGhost basisN * dGhGhost basisN) := by
  let Q := dGhGhost basisN; let c := cGhostMode d K
  suffices h : Q * (Q * c δ k + c δ k * Q) - (Q * c δ k + c δ k * Q) * Q = 0 from
    sub_eq_zero.mp (by rw [← h]; noncomm_ring)
  refine LinearMap.ext fun v ↦ ?_; rw [LinearMap.zero_apply, LinearMap.sub_apply]
  let B₀ : ℤ := 2 * (ghostBound v : ℤ) + |k| + 5
  let L : ℤ := 2 * B₀ + 2 * (ghostBound (Q v) : ℤ) + 2 * (ghostBound (c δ k v) : ℤ) +
    2 * (ghostBound (c δ k (Q v)) : ℤ) + 10
  let M : ℤ := 6 * L + 6 * (ghostBound v : ℤ) + 6 * |k| + 30
  have := abs_nonneg k; have := neg_abs_le k; have := le_abs_self k
  have hkf : |k - 2| ≤ |k| + 2 := abs_le.mpr ⟨by omega, by omega⟩
  let F : ℤ × ℤ × ℤ → GhostFock d K := fun q ↦ if q.1 + q.2.1 + q.2.2 = k - 2 then
    ∑ μ : Fin d, ∑ ν : Fin d, ∑ β : Fin d,
      basisN.repr ⁅⁅basisN μ, basisN ν⁆, basisN β⁆ δ • (c μ q.1 * c ν q.2.1 * c β q.2.2) v else 0
  have hF_supp : ∀ q, F q ≠ 0 → q ∈ ghostS3 B₀ (k - 2) := fun q hq ↦ by
    dsimp [F] at hq; split_ifs at hq with hq2
    · exact mem_ghostS3_of_triple_sum_ne_zero v hq2 (by dsimp only [B₀]; omega) _
        (fun μ ν β h ↦ by rw [cGhostMode_triple_zero_of_bound μ ν β v h, smul_zero]) hq
    · exact absurd rfl hq
  have hF_zero : ∑ q ∈ ghostS3 B₀ (k - 2), F q = 0 := (sum_congr rfl fun q hq ↦ by
    simp only [ghostS3, mem_filter] at hq; dsimp [F]
    rw [ite_eq_left_iff.mpr fun h ↦ absurd hq.2 h]).trans (sum_ghostS3_c_jacobi basisN δ v B₀ _)
  have hb_bnd (r : ℤ) (hr : r ∈ Ico (-L) L) (β : Fin d) :
      (ghostBound (c β (k - 1 - r) v) : ℤ) ≤ (ghostBound v : ℤ) + L + |k| + 2 := by
    rw [mem_Ico] at hr; have := ghostBound_c_le β (k - 1 - r) v
    have : |k - 1 - r| ≤ |k| + 1 + L := abs_le.mpr ⟨by omega, by omega⟩
    dsimp only [c] at *; omega
  rw [mul_apply_eq_comp, mul_apply_eq_comp, LinearMap.add_apply, LinearMap.add_apply,
    mul_apply_eq_comp, mul_apply_eq_comp, mul_apply_eq_comp, mul_apply_eq_comp,
    dGhGhost_anticomm_c_apply basisN δ k v (M := L) (by dsimp only [L, B₀]; omega)
      (by dsimp only [c, L, B₀]; omega),
    dGhGhost_anticomm_c_apply basisN δ k (Q v) (M := L) (by dsimp only [Q, L, B₀]; omega)
      (by dsimp only [c, Q, L, B₀]; omega), map_sum, ← sum_sub_distrib]
  have h1 : ∑ r ∈ Ico (-L) L, ∑ α : Fin d, ∑ β : Fin d, basisN.repr ⁅basisN α, basisN β⁆ δ •
      (Q (c α r (c β (k - 1 - r) v)) + c α r (Q (c β (k - 1 - r) v))) = 0 := by
    have hrw : ∀ r ∈ Ico (-L) L,
        ∑ α : Fin d, ∑ β : Fin d, basisN.repr ⁅basisN α, basisN β⁆ δ •
          (Q (c α r (c β (k - 1 - r) v)) + c α r (Q (c β (k - 1 - r) v))) =
        ∑ q₁ ∈ Ico (-M) M, F (q₁, r - 1 - q₁, k - 1 - r) := fun r hr ↦ by
      rw [mem_Ico] at hr; have : |r| ≤ L := abs_le.mpr ⟨hr.1, le_of_lt hr.2⟩
      have : |k - 1 - r| ≤ |k| + 1 + L := abs_le.mpr ⟨by omega, by omega⟩
      have ht' (α β : Fin d) : Q (c α r (c β (k - 1 - r) v)) + c α r (Q (c β (k - 1 - r) v)) =
          ∑ q₁ ∈ Ico (-M) M, ∑ μ : Fin d, ∑ ν : Fin d, basisN.repr ⁅basisN μ, basisN ν⁆ α •
            (c μ q₁ * c ν (r - 1 - q₁) * c β (k - 1 - r)) v := by
        have := hb_bnd r (mem_Ico.mpr hr) β; have := ghostBound_c_le α r (c β (k - 1 - r) v)
        rw [dGhGhost_anticomm_c_apply basisN α r (c β (k - 1 - r) v) (M := M)
          (by dsimp only [M, L, B₀, c] at *; omega) (by dsimp only [M, L, B₀, c] at *; omega)]
        simp only [mul_apply_eq_comp]; dsimp only [c]
      simp_rw [ht', smul_sum, Finset.sum_comm (t := Ico (-M) M)]
      refine sum_congr rfl fun q₁ _ ↦ ?_; dsimp [F]
      rw [ite_eq_left_iff.mpr fun h ↦ absurd (by ring) h]
      exact sum_repr_nest basisN (fun μ ν ↦ ⁅basisN μ, basisN ν⁆) basisN δ
        (fun μ ν β ↦ (c μ q₁ * c ν (r - 1 - q₁) * c β (k - 1 - r)) v)
    rw [sum_congr rfl hrw]
    exact (sum_Ico_bij (fun p ↦ (p.2, p.1 - 1 - p.2, k - 1 - p.1))
      (fun q ↦ (q.1 + q.2.1 + 1, q.1)) F hF_supp
      (fun q hq ↦ by simp only [ghostS3, mem_filter, mem_product, mem_Ico] at hq ⊢; omega)
      (fun q hq ↦ by simp only [ghostS3, mem_filter] at hq
                     exact Prod.ext rfl (Prod.ext (by ring) (by dsimp only; omega)))
      (fun _ _ _ ↦ Prod.ext (by ring) rfl)).trans hF_zero
  have h2 : ∑ r ∈ Ico (-L) L, ∑ α : Fin d, ∑ β : Fin d, basisN.repr ⁅basisN α, basisN β⁆ δ •
      c α r (Q (c β (k - 1 - r) v) + c β (k - 1 - r) (Q v)) = 0 := by
    have hrw : ∀ r ∈ Ico (-L) L,
        ∑ α : Fin d, ∑ β : Fin d, basisN.repr ⁅basisN α, basisN β⁆ δ •
          c α r (Q (c β (k - 1 - r) v) + c β (k - 1 - r) (Q v)) =
        -∑ q₂ ∈ Ico (-M) M, F (q₂, k - 2 - r - q₂, r) := fun r hr ↦ by
      rw [mem_Ico] at hr; have : |r| ≤ L := abs_le.mpr ⟨hr.1, le_of_lt hr.2⟩
      have : |k - 1 - r| ≤ |k| + 1 + L := abs_le.mpr ⟨by omega, by omega⟩
      have ht' (α β : Fin d) : c α r (Q (c β (k - 1 - r) v) + c β (k - 1 - r) (Q v)) =
          ∑ q₂ ∈ Ico (-M) M, ∑ μ : Fin d, ∑ ν : Fin d, basisN.repr ⁅basisN μ, basisN ν⁆ β •
            (c α r * c μ q₂ * c ν (k - 2 - r - q₂)) v := by
        have := hb_bnd r (mem_Ico.mpr hr) β
        rw [dGhGhost_anticomm_c_apply basisN β (k - 1 - r) v (M := M)
          (by dsimp only [M, L, B₀] at *; omega) (by dsimp only [M, L, B₀, c] at *; omega)]
        simp only [map_sum, map_smul]; dsimp only [c]
        refine sum_congr rfl fun q₂ _ ↦ sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦ ?_
        rw [show k - 1 - r - 1 - q₂ = k - 2 - r - q₂ by ring, ← mul_apply_eq_comp, ← mul_assoc]
      simp_rw [ht', smul_sum, Finset.sum_comm (t := Ico (-M) M)]
      rw [← sum_neg_distrib]; refine sum_congr rfl fun q₂ _ ↦ ?_; dsimp [F]
      rw [ite_eq_left_iff.mpr fun h ↦ absurd (by ring) h]
      have hswap1 : (∑ α : Fin d, ∑ β : Fin d, ∑ μ : Fin d, ∑ ν : Fin d,
          basisN.repr ⁅basisN α, basisN β⁆ δ • basisN.repr ⁅basisN μ, basisN ν⁆ β •
            (c α r * c μ q₂ * c ν (k - 2 - r - q₂)) v) =
          -(∑ β : Fin d, ∑ α : Fin d, ∑ μ : Fin d, ∑ ν : Fin d,
            basisN.repr ⁅basisN β, basisN α⁆ δ • basisN.repr ⁅basisN μ, basisN ν⁆ β •
              (c μ q₂ * c ν (k - 2 - r - q₂) * c α r) v) := by
        rw [Finset.sum_comm (s := univ)]; simp_rw [← sum_neg_distrib]
        refine sum_congr rfl fun _ _ ↦ sum_congr rfl fun α _ ↦ sum_congr rfl fun _ _ ↦
          sum_congr rfl fun _ _ ↦ ?_
        rw [← lie_skew (basisN α), map_neg, Finsupp.coe_neg, Pi.neg_apply, neg_smul,
          cGhostMode_mul_neg α, neg_mul, mul_assoc, cGhostMode_mul_neg α, mul_neg, neg_neg,
          mul_assoc]
      rw [hswap1, sum_repr_nest basisN (fun μ ν ↦ ⁅basisN μ, basisN ν⁆) basisN δ
        (fun μ ν α ↦ (c μ q₂ * c ν (k - 2 - r - q₂) * c α r) v)]
    rw [sum_congr rfl hrw, sum_neg_distrib, neg_eq_zero]
    exact (sum_Ico_bij (fun p ↦ (p.2, k - 2 - p.1 - p.2, p.1)) (fun q ↦ (q.2.2, q.1))
      F hF_supp
      (fun q hq ↦ by simp only [ghostS3, mem_filter, mem_product, mem_Ico] at hq ⊢; omega)
      (fun q hq ↦ by simp only [ghostS3, mem_filter] at hq
                     exact Prod.ext rfl (Prod.ext (by dsimp only; omega) rfl))
      (fun _ _ _ ↦ rfl)).trans hF_zero
  simp only [map_sum, map_smul, ← sum_sub_distrib, ← smul_sub]
  have hterm : ∑ r ∈ Ico (-L) L, ∑ α : Fin d, ∑ β : Fin d, basisN.repr ⁅basisN α, basisN β⁆ δ •
      (Q (c α r (c β (k - 1 - r) v)) - c α r (c β (k - 1 - r) (Q v))) =
      ∑ r ∈ Ico (-L) L, ∑ α : Fin d, ∑ β : Fin d, basisN.repr ⁅basisN α, basisN β⁆ δ •
        ((Q (c α r (c β (k - 1 - r) v)) + c α r (Q (c β (k - 1 - r) v))) -
          c α r (Q (c β (k - 1 - r) v) + c β (k - 1 - r) (Q v))) :=
    sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦ by
      rw [map_add]; congr 1; abel
  change (∑ r ∈ Ico (-L) L, ∑ α : Fin d, ∑ β : Fin d, basisN.repr ⁅basisN α, basisN β⁆ δ •
    (Q (c α r (c β (k - 1 - r) v)) - c α r (c β (k - 1 - r) (Q v)))) = 0
  rw [hterm]; simp_rw [smul_sub, sum_sub_distrib, h1, h2, sub_self]

section GhostSqBHelpers
variable {d : ℕ} {K : Type*} [CommRing K]

private lemma cGhostMode_mul_ghostBCPair (β μ ν : Fin d) (s u p : ℤ) (v : GhostFock d K) :
    (cGhostMode d K β s * ghostBCPair d K μ ν u p) v =
      -ghostCubicTerm d K β μ ν s u p v +
        if p < 0 ∧ β = ν ∧ s + p = -1 then cGhostMode d K μ u v else 0 := by
  rw [ghostBCPair, ghostCubicTerm_def]; by_cases hp : 0 ≤ p
  · simp only [hp, ↓reduceIte, not_lt.mpr hp, false_and, add_zero, mul_neg, ← mul_assoc]; rfl
  · have hplt : p < 0 := lt_of_not_ge hp
    simp only [hp, hplt, ↓reduceIte, true_and, ← mul_assoc, c_mul_b_eq β ν s p, sub_mul]
    by_cases hc : β = ν ∧ s + p = -1
    · simp only [hc, true_and, ↓reduceIte, one_mul, LinearMap.sub_apply]; abel
    · simp only [hc, ↓reduceIte, zero_mul, zero_sub, LinearMap.neg_apply, add_zero]

private lemma ghostBCPair_mul_cGhostMode (β μ ν : Fin d) (s u p : ℤ) (v : GhostFock d K) :
    (ghostBCPair d K μ ν u p * cGhostMode d K β s) v =
      -ghostCubicTerm d K β μ ν s u p v -
        if 0 ≤ p ∧ β = ν ∧ s + p = -1 then cGhostMode d K μ u v else 0 := by
  rw [ghostBCPair, ghostCubicTerm_def]; by_cases hp : 0 ≤ p
  · have hbc : bGhostMode d K ν p * cGhostMode d K β s =
        (if β = ν ∧ s + p = -1 then 1 else 0) - cGhostMode d K β s * bGhostMode d K ν p := by
      have h0 := eq_sub_of_add_eq (bGhostMode_cGhostMode_anticomm d K ν β p s)
      simpa [eq_comm, add_comm] using h0
    simp only [hp, ↓reduceIte, true_and, neg_mul]
    rw [mul_assoc (cGhostMode d K μ u), hbc, mul_sub, neg_sub, ← mul_assoc,
      cGhostMode_mul_neg μ β, neg_mul]
    by_cases hc : β = ν ∧ s + p = -1 <;>
      simp [hc, mul_one, mul_zero, LinearMap.sub_apply, LinearMap.neg_apply]
  · simp only [hp, ↓reduceIte, false_and, sub_zero, mul_assoc, cGhostMode_mul_neg μ β, mul_neg]
    rw [← mul_assoc]; rfl

end GhostSqBHelpers

private lemma sum_trace_contr_eq_zero {d : ℕ} {K N V : Type*} [Field K] [AddCommGroup V]
    [Module K V] [LieRing N] [LieAlgebra K N] [LieRing.IsNilpotent N]
    (basisN : Module.Basis (Fin d) K N) (δ μ : Fin d) (w : V) :
    ∑ β : Fin d, ∑ γ : Fin d, ∑ ν : Fin d, basisN.repr ⁅basisN δ, basisN β⁆ γ •
      basisN.repr ⁅basisN γ, basisN μ⁆ ν • (if β = ν then w else 0) = 0 := by
  have hin (β γ : Fin d) : ∑ ν : Fin d, basisN.repr ⁅basisN δ, basisN β⁆ γ •
      basisN.repr ⁅basisN γ, basisN μ⁆ ν • (if β = ν then w else 0) =
      (basisN.repr ⁅basisN δ, basisN β⁆ γ * basisN.repr ⁅basisN γ, basisN μ⁆ β) • w := by
    rw [sum_eq_single β (fun _ _ h ↦ by simp [Ne.symm h]) (fun hm ↦ absurd (mem_univ _) hm)]
    simp only [↓reduceIte, smul_smul]
  simp_rw [hin, ← sum_smul, sum_structureConstants_trace_eq_zero, zero_smul]

section GhostBJacobiHelpers
variable {d : ℕ} {K N : Type*} [CommRing K] [LieRing N] [LieAlgebra K N]
  (basisN : Module.Basis (Fin d) K N)

private lemma dGhGhost_comm_ghostBCPair (v : GhostFock d K) (β γ : Fin d) (k t M : ℤ)
    (hM : 2 * (ghostBound v : ℤ) + 3 * |t| + 3 * |k - 1 - t| + 10 ≤ M) :
    dGhGhost basisN (ghostBCPair d K β γ (k - 1 - t) t v) -
      ghostBCPair d K β γ (k - 1 - t) t (dGhGhost basisN v) =
    (-∑ r ∈ Ico (-M) M, ∑ μ : Fin d, ∑ ν : Fin d, basisN.repr ⁅basisN μ, basisN ν⁆ β •
        ghostCubicTerm d K μ ν γ r (k - 2 - t - r) t v) +
    (-2 : K) • ∑ p ∈ Ico (-M) M, ∑ μ : Fin d, ∑ ν : Fin d,
      basisN.repr ⁅basisN γ, basisN μ⁆ ν •
        (-(ghostCubicTerm d K β μ ν (k - 1 - t) (t - 1 - p) p v) +
        (if 0 ≤ t then if p < 0 then (1 : K) else 0 else if 0 ≤ p then -1 else 0) •
          (if β = ν ∧ k - 1 - t + p = -1 then cGhostMode d K μ (t - 1 - p) v else 0)) := by
  let Q := dGhGhost basisN; let b := bGhostMode d K; let c := cGhostMode d K
  have := abs_nonneg t; have := abs_nonneg (k - 1 - t)
  have := ghostBound_b_le γ t v; have := ghostBound_c_le β (k - 1 - t) v
  have := ghostBound_c_le β (k - 1 - t) (b γ t v); have := ghostBound_b_le γ t (c β (k - 1 - t) v)
  by_cases ht0 : 0 ≤ t
  · have hP (w : GhostFock d K) :
        ghostBCPair d K β γ (k - 1 - t) t w = -(c β (k - 1 - t) (b γ t w)) := by
      dsimp [ghostBCPair]; rw [ite_eq_left_iff.mpr fun h ↦ absurd ht0 h]; rfl
    rw [hP v, hP (Q v), map_neg, show -(Q (c β (k - 1 - t) (b γ t v))) -
        -(c β (k - 1 - t) (b γ t (Q v))) = -(Q (c β (k - 1 - t) (b γ t v)) +
        c β (k - 1 - t) (Q (b γ t v))) + c β (k - 1 - t) (Q (b γ t v) + b γ t (Q v)) by
      rw [map_add]; abel]; congr 1
    · rw [dGhGhost_anticomm_c_apply basisN β (k - 1 - t) (b γ t v) (M := M)
        (by dsimp [b] at *; omega) (by dsimp [c, b] at *; omega)]; congr 1
      refine sum_congr rfl fun r _ ↦ sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦ ?_
      rw [ghostCubicTerm_def, ite_eq_left_iff.mpr fun h ↦ absurd ht0 h,
        show k - 1 - t - 1 - r = k - 2 - t - r by ring]; rfl
    · rw [dGhGhost_anticomm_b_apply basisN γ t v (M := M) (by omega) (by dsimp [b] at *; omega)]
      simp only [map_smul, map_sum]; congr 1
      refine sum_congr rfl fun p _ ↦ sum_congr rfl fun _ _ ↦ sum_congr rfl fun ν _ ↦ ?_
      rw [← mul_apply_eq_comp, cGhostMode_mul_ghostBCPair]; congr 2
      by_cases hp : p < 0 <;> by_cases hc : β = ν ∧ k - 1 - t + p = -1 <;> simp [ht0, hp, hc]
  · have hP (w : GhostFock d K) :
        ghostBCPair d K β γ (k - 1 - t) t w = b γ t (c β (k - 1 - t) w) := by
      dsimp [ghostBCPair]; rw [ite_eq_right_iff.mpr fun h ↦ absurd h ht0]; rfl
    rw [hP v, hP (Q v), show Q (b γ t (c β (k - 1 - t) v)) - b γ t (c β (k - 1 - t) (Q v)) =
        -b γ t (Q (c β (k - 1 - t) v) + c β (k - 1 - t) (Q v)) +
        (Q (b γ t (c β (k - 1 - t) v)) + b γ t (Q (c β (k - 1 - t) v))) by rw [map_add]; abel]
    congr 1
    · rw [dGhGhost_anticomm_c_apply basisN β (k - 1 - t) v (M := M) (by omega)
        (by dsimp [c] at *; omega)]; simp only [map_sum, map_smul]; congr 1
      refine sum_congr rfl fun r _ ↦ sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦ ?_
      congr 1; rw [ghostCubicTerm_def, ite_eq_right_iff.mpr fun h ↦ absurd h ht0,
        show k - 1 - t - 1 - r = k - 2 - t - r by ring]; rfl
    · rw [dGhGhost_anticomm_b_apply basisN γ t (c β (k - 1 - t) v) (M := M)
        (by dsimp [c] at *; omega) (by dsimp [b, c] at *; omega)]; congr 1
      refine sum_congr rfl fun p _ ↦ sum_congr rfl fun _ _ ↦ sum_congr rfl fun ν _ ↦ ?_
      rw [← mul_apply_eq_comp, ghostBCPair_mul_cGhostMode, sub_eq_add_neg]; congr 2
      by_cases hp : 0 ≤ p <;> by_cases hc : β = ν ∧ k - 1 - t + p = -1 <;> simp [ht0, hp, hc]

private def ghostBJacobiC (δ : Fin d) (v : GhostFock d K) (m : ℤ) (q : ℤ × ℤ × ℤ) :
    GhostFock d K :=
  if q.1 + q.2.1 + q.2.2 = m then ∑ μ : Fin d, ∑ ν : Fin d, ∑ γ : Fin d,
    basisN.repr ⁅basisN δ, ⁅basisN μ, basisN ν⁆⁆ γ • ghostCubicTerm d K μ ν γ q.1 q.2.1 q.2.2 v
  else 0

private def ghostBJacobiB (δ : Fin d) (v : GhostFock d K) (m : ℤ) (q : ℤ × ℤ × ℤ) :
    GhostFock d K :=
  if q.1 + q.2.1 + q.2.2 = m then ∑ β : Fin d, ∑ μ : Fin d, ∑ ν : Fin d,
    basisN.repr ⁅⁅basisN δ, basisN β⁆, basisN μ⁆ ν • ghostCubicTerm d K β μ ν q.1 q.2.1 q.2.2 v
  else 0

private lemma sum_ghostS3_b_jacobi (δ : Fin d) (v : GhostFock d K) (B₀ m : ℤ) :
    -(∑ q ∈ ghostS3 B₀ m, ghostBJacobiC basisN δ v m q) +
      (2 : K) • ∑ q ∈ ghostS3 B₀ m, ghostBJacobiB basisN δ v m q = 0 := by
  have hswap : ∑ q ∈ ghostS3 B₀ m, ghostBJacobiB basisN δ v m q =
      -∑ q ∈ ghostS3 B₀ m, ∑ β : Fin d, ∑ μ : Fin d, ∑ ν : Fin d,
        basisN.repr ⁅⁅basisN δ, basisN μ⁆, basisN β⁆ ν •
          ghostCubicTerm d K β μ ν q.1 q.2.1 q.2.2 v := by
    rw [← sum_neg_distrib]
    have hmem {q : ℤ × ℤ × ℤ} (hq : q ∈ ghostS3 B₀ m) : (q.2.1, q.1, q.2.2) ∈ ghostS3 B₀ m := by
      simp only [ghostS3, mem_filter, mem_product, mem_Ico] at hq ⊢
      exact ⟨⟨hq.1.2.1, hq.1.1, hq.1.2.2⟩, by omega⟩
    refine sum_nbij' (fun q ↦ (q.2.1, q.1, q.2.2)) (fun q ↦ (q.2.1, q.1, q.2.2)) (fun _ ↦ hmem)
      (fun _ ↦ hmem) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) fun q hq ↦ ?_
    simp only [ghostS3, mem_filter] at hq
    rw [ghostBJacobiB, ite_eq_left_iff.mpr fun h ↦ absurd (by omega) h, Finset.sum_comm]
    simp_rw [ghostCubicTerm_swap_left _ _ _ q.2.1 q.1 q.2.2, LinearMap.neg_apply, smul_neg,
      sum_neg_distrib, neg_neg]
  have hjac : ∑ q ∈ ghostS3 B₀ m, ghostBJacobiB basisN δ v m q +
      ∑ q ∈ ghostS3 B₀ m, ghostBJacobiB basisN δ v m q =
      ∑ q ∈ ghostS3 B₀ m, ghostBJacobiC basisN δ v m q := by
    conv_lhs => arg 2; rw [hswap]
    rw [← sub_eq_add_neg, ← sum_sub_distrib]; refine sum_congr rfl fun _ hq ↦ ?_
    simp only [ghostS3, mem_filter] at hq
    rw [ghostBJacobiB, ghostBJacobiC, ite_eq_left_iff.mpr fun h ↦ absurd hq.2 h,
      ite_eq_left_iff.mpr fun h ↦ absurd hq.2 h]
    simp_rw [← sum_sub_distrib, ← sub_smul, ← Finsupp.sub_apply, ← map_sub]
    refine sum_congr rfl fun β _ ↦ sum_congr rfl fun μ _ ↦ sum_congr rfl fun _ _ ↦ ?_
    have hj := lie_jacobi (basisN δ) (basisN β) (basisN μ)
    rw [← lie_skew (basisN μ) (basisN δ), lie_neg, ← lie_skew (basisN β) ⁅basisN δ, basisN μ⁆,
      neg_neg, ← lie_skew (basisN μ) ⁅basisN δ, basisN β⁆] at hj
    have hbr : ⁅⁅basisN δ, basisN β⁆, basisN μ⁆ - ⁅⁅basisN δ, basisN μ⁆, basisN β⁆ =
        ⁅basisN δ, ⁅basisN β, basisN μ⁆⁆ := sub_eq_zero.mp <| by
      rw [show ⁅⁅basisN δ, basisN β⁆, basisN μ⁆ - ⁅⁅basisN δ, basisN μ⁆, basisN β⁆ -
          ⁅basisN δ, ⁅basisN β, basisN μ⁆⁆ = -(⁅basisN δ, ⁅basisN β, basisN μ⁆⁆ +
          ⁅⁅basisN δ, basisN μ⁆, basisN β⁆ + -⁅⁅basisN δ, basisN β⁆, basisN μ⁆) by abel,
        hj, neg_zero]
    rw [hbr]
  rw [← one_add_one_eq_two, add_smul, one_smul, hjac, neg_add_cancel]

end GhostBJacobiHelpers

section GhostSqBNilpHelpers
variable {d : ℕ} {K N : Type*} [Field K] [LieRing N] [LieAlgebra K N] [LieRing.IsNilpotent N]
  (basisN : Module.Basis (Fin d) K N) (δ : Fin d) (v : GhostFock d K)

private lemma comm_dGhGhost_sq_b_contr (k t M : ℤ) :
    (∑ β : Fin d, ∑ γ : Fin d, ∑ p ∈ Ico (-M) M, ∑ μ : Fin d, ∑ ν : Fin d,
      basisN.repr ⁅basisN δ, basisN β⁆ γ • basisN.repr ⁅basisN γ, basisN μ⁆ ν •
        (if 0 ≤ t then if p < 0 then (1 : K) else 0 else if 0 ≤ p then -1 else 0) •
          (if β = ν ∧ k - 1 - t + p = -1 then cGhostMode d K μ (t - 1 - p) v else 0)) = 0 := by
  rw [sum_congr rfl fun _ _ ↦ Finset.sum_comm (s := univ) (t := Ico (-M) M), Finset.sum_comm]
  refine sum_eq_zero fun p _ ↦
    (sum_congr rfl fun _ _ ↦ Finset.sum_comm).trans (Finset.sum_comm.trans (sum_eq_zero fun μ _ ↦
      ?_))
  have hite (β ν : Fin d) :
      (if 0 ≤ t then if p < 0 then (1 : K) else 0 else if 0 ≤ p then -1 else 0) •
        (if β = ν ∧ k - 1 - t + p = -1 then cGhostMode d K μ (t - 1 - p) v else 0) =
      if β = ν then (if 0 ≤ t then if p < 0 then (1 : K) else 0 else if 0 ≤ p then -1 else 0) •
        (if k - 1 - t + p = -1 then cGhostMode d K μ (t - 1 - p) v else 0) else 0 := by
    by_cases h1 : β = ν <;> by_cases h2 : k - 1 - t + p = -1 <;> simp [h1, h2]
  simp_rw [hite]; exact sum_trace_contr_eq_zero basisN δ μ _

private lemma comm_dGhGhost_sq_b_term (k t M : ℤ)
    (hM : 2 * (ghostBound v : ℤ) + 3 * |t| + 3 * |k - 1 - t| + 10 ≤ M) :
    (∑ β : Fin d, ∑ γ : Fin d, basisN.repr ⁅basisN δ, basisN β⁆ γ •
      (dGhGhost basisN (ghostBCPair d K β γ (k - 1 - t) t v) -
        ghostBCPair d K β γ (k - 1 - t) t (dGhGhost basisN v))) =
      (-∑ r ∈ Ico (-M) M, ghostBJacobiC basisN δ v (k - 2) (r, k - 2 - t - r, t)) +
      (2 : K) • ∑ p ∈ Ico (-M) M, ghostBJacobiB basisN δ v (k - 2) (k - 1 - t, t - 1 - p, p) := by
  have hsub (β γ : Fin d) := dGhGhost_comm_ghostBCPair basisN v β γ k t M hM
  simp_rw [hsub, smul_add]; rw [sum_congr rfl fun _ _ ↦ sum_add_distrib, sum_add_distrib]
  congr 1
  · simp_rw [smul_neg, sum_neg_distrib, smul_sum]; congr 1
    rw [sum_congr rfl fun _ _ ↦ Finset.sum_comm (s := univ) (t := Ico (-M) M), Finset.sum_comm]
    refine sum_congr rfl fun r _ ↦ ?_
    rw [ghostBJacobiC, ite_eq_left_iff.mpr fun h ↦ absurd (by ring) h]
    exact sum_repr_nest_right basisN δ _
  · have hterm (β γ : Fin d) : basisN.repr ⁅basisN δ, basisN β⁆ γ • ((-2 : K) •
        ∑ p ∈ Ico (-M) M, ∑ μ : Fin d, ∑ ν : Fin d,
          (basisN.repr ⁅basisN γ, basisN μ⁆ ν •
              -(ghostCubicTerm d K β μ ν (k - 1 - t) (t - 1 - p) p v) +
            basisN.repr ⁅basisN γ, basisN μ⁆ ν •
              (if 0 ≤ t then if p < 0 then (1 : K) else 0 else if 0 ≤ p then -1 else 0) •
                (if β = ν ∧ k - 1 - t + p = -1 then cGhostMode d K μ (t - 1 - p) v else 0))) =
        (-2 : K) • (-(∑ p ∈ Ico (-M) M, ∑ μ : Fin d, ∑ ν : Fin d,
          basisN.repr ⁅basisN δ, basisN β⁆ γ • basisN.repr ⁅basisN γ, basisN μ⁆ ν •
            ghostCubicTerm d K β μ ν (k - 1 - t) (t - 1 - p) p v) +
          ∑ p ∈ Ico (-M) M, ∑ μ : Fin d, ∑ ν : Fin d,
            basisN.repr ⁅basisN δ, basisN β⁆ γ • basisN.repr ⁅basisN γ, basisN μ⁆ ν •
              (if 0 ≤ t then if p < 0 then (1 : K) else 0 else if 0 ≤ p then -1 else 0) •
                (if β = ν ∧ k - 1 - t + p = -1 then
                  cGhostMode d K μ (t - 1 - p) v else 0)) := by
      rw [smul_comm, smul_sum]; congr 1
      simp_rw [smul_sum, smul_add, sum_add_distrib, smul_neg, sum_neg_distrib]
    rw [sum_congr rfl fun β _ ↦ sum_congr rfl fun γ _ ↦ hterm β γ,
      sum_congr rfl fun _ _ ↦ smul_sum.symm, ← smul_sum, sum_congr rfl fun _ _ ↦ sum_add_distrib,
      sum_add_distrib]; simp_rw [sum_neg_distrib]
    rw [comm_dGhGhost_sq_b_contr, add_zero, smul_neg, neg_smul, neg_neg]; congr 1
    rw [sum_congr rfl fun _ _ ↦ Finset.sum_comm (s := univ) (t := Ico (-M) M), Finset.sum_comm]
    refine sum_congr rfl fun p _ ↦ ?_
    rw [ghostBJacobiB, ite_eq_left_iff.mpr fun h ↦ absurd (by ring) h]
    exact sum_repr_nest_left basisN δ _

private lemma comm_dGhGhost_sq_b_split (k B₀ L M : ℤ)
    (hB₀ : 2 * (ghostBound v : ℤ) + |k - 2| + 2 ≤ B₀) (hBL : |k| + B₀ ≤ L) (hLM : L ≤ M)
    (hM : 2 * (ghostBound v : ℤ) + 3 * L + 3 * (|k| + 1 + L) + 10 ≤ M) :
    (∑ t ∈ Ico (-L) L, ∑ β : Fin d, ∑ γ : Fin d, basisN.repr ⁅basisN δ, basisN β⁆ γ •
      (dGhGhost basisN (ghostBCPair d K β γ (k - 1 - t) t v) -
        ghostBCPair d K β γ (k - 1 - t) t (dGhGhost basisN v))) =
      -(∑ q ∈ ghostS3 B₀ (k - 2), ghostBJacobiC basisN δ v (k - 2) q) +
        (2 : K) • ∑ q ∈ ghostS3 B₀ (k - 2), ghostBJacobiB basisN δ v (k - 2) q := by
  have hFc_supp : ∀ q, ghostBJacobiC basisN δ v (k - 2) q ≠ 0 → q ∈ ghostS3 B₀ (k - 2) := by
    intro q hq; rw [ghostBJacobiC] at hq; split_ifs at hq with hq2
    · exact mem_ghostS3_of_triple_sum_ne_zero v hq2 hB₀ _
        (fun _ _ _ h ↦ by rw [ghostCubicTerm_eq_zero_of_bound _ _ _ v h, smul_zero]) hq
    · exact absurd rfl hq
  have hFb_supp : ∀ q, ghostBJacobiB basisN δ v (k - 2) q ≠ 0 → q ∈ ghostS3 B₀ (k - 2) := by
    intro q hq; rw [ghostBJacobiB] at hq; split_ifs at hq with hq2
    · exact mem_ghostS3_of_triple_sum_ne_zero v hq2 hB₀ _
        (fun _ _ _ h ↦ by rw [ghostCubicTerm_eq_zero_of_bound _ _ _ v h, smul_zero]) hq
    · exact absurd rfl hq
  have hsplit : ∀ t ∈ Ico (-L) L,
      (∑ β : Fin d, ∑ γ : Fin d, basisN.repr ⁅basisN δ, basisN β⁆ γ •
        (dGhGhost basisN (ghostBCPair d K β γ (k - 1 - t) t v) -
          ghostBCPair d K β γ (k - 1 - t) t (dGhGhost basisN v))) =
      (-∑ r ∈ Ico (-M) M, ghostBJacobiC basisN δ v (k - 2) (r, k - 2 - t - r, t)) +
      (2 : K) • ∑ p ∈ Ico (-M) M, ghostBJacobiB basisN δ v (k - 2) (k - 1 - t, t - 1 - p, p) :=
    fun t ht ↦ by
      rw [mem_Ico] at ht; have := neg_abs_le k; have := le_abs_self k
      have htL : |t| ≤ L := abs_le.mpr ⟨ht.1, le_of_lt ht.2⟩
      have hktL : |k - 1 - t| ≤ |k| + 1 + L := abs_le.mpr ⟨by omega, by omega⟩
      exact comm_dGhGhost_sq_b_term basisN δ v k t M (by omega)
  rw [sum_congr rfl hsplit, sum_add_distrib, sum_neg_distrib, ← smul_sum]; congr 1
  · congr 1; exact sum_Ico_bij (L := L) (M := M) (S := ghostS3 B₀ (k - 2))
      (fun p ↦ (p.2, k - 2 - p.1 - p.2, p.1)) (fun q ↦ (q.2.2, q.1))
      (ghostBJacobiC basisN δ v (k - 2)) hFc_supp
      (fun q hq ↦ by simp only [ghostS3, mem_filter, mem_product, mem_Ico] at hq ⊢
                     have := abs_nonneg k; omega)
      (fun q hq ↦ by simp only [ghostS3, mem_filter] at hq
                     exact Prod.ext rfl (Prod.ext (by dsimp only; omega) rfl)) (fun _ _ _ ↦ rfl)
  · congr 1; exact sum_Ico_bij (L := L) (M := M) (S := ghostS3 B₀ (k - 2))
      (fun p ↦ (k - 1 - p.1, p.1 - 1 - p.2, p.2)) (fun q ↦ (k - 1 - q.1, q.2.2))
      (ghostBJacobiB basisN δ v (k - 2)) hFb_supp
      (fun q hq ↦ by simp only [ghostS3, mem_filter, mem_product, mem_Ico] at hq ⊢
                     have := abs_nonneg k; have := neg_abs_le k; have := le_abs_self k; omega)
      (fun q hq ↦ by simp only [ghostS3, mem_filter] at hq
                     exact Prod.ext (by dsimp only; omega) (Prod.ext (by dsimp only; omega) rfl))
      (fun _ _ _ ↦ Prod.ext (by dsimp only; omega) rfl)

end GhostSqBNilpHelpers

/-- $d_{\mathrm{gh}}^{\mathrm{ghost}}{}^2$ commutes with every antighost mode $b^\delta_{(k)}$. -/
theorem comm_dGhGhost_sq_b {d : ℕ} {K N : Type*} [Field K] [LieRing N]
    [LieAlgebra K N] [LieRing.IsNilpotent N] (basisN : Module.Basis (Fin d) K N)
    (δ : Fin d) (k : ℤ) : dGhGhost basisN * dGhGhost basisN * bGhostMode d K δ k =
      bGhostMode d K δ k * (dGhGhost basisN * dGhGhost basisN) := by
  let Q := dGhGhost basisN; let b := bGhostMode d K
  suffices h : Q * (Q * b δ k + b δ k * Q) - (Q * b δ k + b δ k * Q) * Q = 0 from
    sub_eq_zero.mp (by rw [← h]; noncomm_ring)
  refine LinearMap.ext fun v ↦ ?_; rw [LinearMap.zero_apply, LinearMap.sub_apply]
  let B₀ : ℤ := 2 * (ghostBound v : ℤ) + |k| + 5
  let L : ℤ := 2 * B₀ + 2 * (ghostBound (Q v) : ℤ) + 2 * (ghostBound (b δ k v) : ℤ) +
    2 * (ghostBound (b δ k (Q v)) : ℤ) + 10
  let M : ℤ := 6 * L + 6 * (ghostBound v : ℤ) + 6 * |k| + 30
  have := abs_nonneg k; have := neg_abs_le k; have := le_abs_self k
  have hkf : |k - 2| ≤ |k| + 2 := abs_le.mpr ⟨by omega, by omega⟩
  rw [mul_apply_eq_comp, mul_apply_eq_comp, LinearMap.add_apply, LinearMap.add_apply,
    mul_apply_eq_comp, mul_apply_eq_comp, mul_apply_eq_comp, mul_apply_eq_comp,
    dGhGhost_anticomm_b_apply basisN δ k v (M := L) (by dsimp only [L, B₀]; omega)
      (by dsimp only [b, L, B₀]; omega),
    dGhGhost_anticomm_b_apply basisN δ k (Q v) (M := L) (by dsimp only [Q, L, B₀]; omega)
      (by dsimp only [b, Q, L, B₀]; omega)]
  simp only [map_smul, map_sum]; rw [← smul_sub]; simp_rw [← sum_sub_distrib, ← smul_sub]
  dsimp only [Q]; rw [comm_dGhGhost_sq_b_split basisN δ v k B₀ L M (by dsimp only [B₀]; omega)
    (by dsimp only [L, B₀]; omega) (by dsimp only [M, L, B₀]; omega) (by dsimp only [M]; omega),
    sum_ghostS3_b_jacobi, smul_zero]

/-- Pure-ghost differential squares to zero: $(Q_{\mathrm{gh}})^2 = 0$. -/
theorem dGhGhost_sq_eq_zero {d : ℕ} {K N : Type*} [Field K] [CharZero K] [LieRing N]
    [LieAlgebra K N] [LieRing.IsNilpotent N] (basisN : Module.Basis (Fin d) K N) :
    dGhGhost basisN * dGhGhost basisN = 0 := by
  refine Finsupp.lhom_ext' fun S ↦ LinearMap.ext_ring ?_
  simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, LinearMap.zero_apply, mul_apply_eq_comp]
  induction S using Finset.induction_on with
  | empty => rw [← ghostVacuum_def, dGhGhost_vac, map_zero]
  | insert p S hp ih =>
    rcases p with ⟨b, α, n⟩
    let op : Module.End K (GhostFock d K) :=
      if b then cGhostMode d K α (-(n : ℤ) - 1) else bGhostMode d K α (-(n : ℤ) - 1)
    have hop_single : op (Finsupp.single S 1) =
        ghostSign (K := K) (b, α, n) S • Finsupp.single (insert (b, α, n) S) 1 := by
      have hneg : -(n : ℤ) - 1 < 0 := by omega
      have hnat : (-(-(n : ℤ) - 1) - 1).toNat = n := by omega
      cases b <;> simp only [op, ↓reduceIte, Bool.false_eq_true, bGhostMode_def, cGhostMode_def,
        not_le.mpr hneg, hnat, ghostCreateOp_single, hp, mul_one, Finsupp.smul_single, smul_eq_mul]
    have hsingle : Finsupp.single (insert (b, α, n) S) (1 : K) =
        ghostSign (K := K) (b, α, n) S • op (Finsupp.single S 1) := by
      rw [hop_single, smul_smul, ghostSign_sq, one_smul]
    have hcomm : dGhGhost basisN * dGhGhost basisN * op =
        op * (dGhGhost basisN * dGhGhost basisN) := by
      cases b
      · exact comm_dGhGhost_sq_b basisN α _
      · exact comm_dGhGhost_sq_c basisN α _
    rw [hsingle, map_smul, map_smul, ← mul_apply_eq_comp, ← mul_apply_eq_comp, hcomm,
      mul_apply_eq_comp, mul_apply_eq_comp, ih, map_zero, smul_zero]

/-- Pure-ghost BRST differential squares to zero: $d_{\mathrm{gh}}^2 = 0$. -/
theorem dGh_sq_eq_zero (M : Type*) {d : ℕ} {K N : Type*} [Field K] [CharZero K] [AddCommGroup M]
    [Module K M] [LieRing N] [LieAlgebra K N] [LieRing.IsNilpotent N]
    (basisN : Module.Basis (Fin d) K N) : dGh M basisN * dGh M basisN = 0 := by
  rw [dGh_def, smul_mul_smul_comm, ← lTensor_mul, dGhGhost_sq_eq_zero, LinearMap.lTensor_zero,
    smul_zero]

section MatterNilpHelpers
variable (M : Type*) {d : ℕ} {K N : Type*} [CommRing K] [AddCommGroup M] [Module K M]
  [LieRing N] [LieAlgebra K N] (basisN : Module.Basis (Fin d) K N)
  (ρ : LieAlgebra.loopAlgebra K ℤ N →ₗ⁅K⁆ Module.End K M)

private lemma dMat_hmc_zero {m₀ : M} {v : GhostFock d K} {Bm B₀ K₀ : ℤ}
    (hB₀ : B₀ = (ghostBound v : ℤ) + |Bm| + 5) (hK₀ : K₀ = 2 * B₀ + 2)
    (hBm : ∀ n ≥ Bm, ∀ x : N, (ρ.toLinearMap (AddMonoidAlgebra.single n 1 ⊗ₜ[K] x)) m₀ = 0)
    (α β γ : Fin d) {n m' : ℤ} (h : n ∉ Ico (-K₀) K₀ ∨ m' ∉ Ico (-K₀) K₀) :
    (mMode M basisN ρ γ (n + m') * (cMode M d K α (-n - 1) * cMode M d K β (-m' - 1)))
      (m₀ ⊗ₜ[K] v) = 0 := by
  have := le_abs_self Bm; have := abs_nonneg Bm
  by_cases hsum : Bm ≤ n + m'
  · rw [← mul_assoc, mMode_comm_cMode, mul_assoc, mMode_comm_cMode, ← mul_assoc,
      mul_apply_eq_comp, mul_apply_eq_comp, mMode_tmul,
      show (ρ (AddMonoidAlgebra.single (n + m') 1 ⊗ₜ[K] basisN γ)) m₀ = 0 from hBm _ hsum _,
      TensorProduct.zero_tmul, map_zero, map_zero]
  · by_cases hn : n ≤ -B₀
    · rw [mul_apply_eq_comp, cMode_def, cMode_def, ← lTensor_mul, cGhostMode_mul_neg α β,
        LinearMap.lTensor_neg, LinearMap.neg_apply, LinearMap.lTensor_tmul, mul_apply_eq_comp,
        (ghostMode_zero_of_bound d K α v (by omega)).2, map_zero, TensorProduct.tmul_zero,
        neg_zero, map_zero]
    · by_cases hm' : m' ≤ -B₀
      · rw [mul_apply_eq_comp, mul_apply_eq_comp, cMode_tmul,
          (ghostMode_zero_of_bound d K β v (by omega)).2, TensorProduct.tmul_zero, map_zero,
          map_zero]
      · exfalso; rcases h with h' | h' <;> apply h' <;> rw [mem_Ico] <;> omega

private lemma dMat_exists_inner_bound (hρ : TauCeti.CurrentAlgebra.IsLoopSmooth ρ.toLinearMap)
    (m₀ : M) (v : GhostFock d K) (N₁ : ℤ) :
    ∃ N₂ : ℤ, N₁ ≤ N₂ ∧ ∀ n' ∈ Ico (-N₁) N₁, ∀ α : Fin d, ∀ p ∉ Ico (-N₂) N₂, ∀ γ : Fin d,
      (mMode M basisN ρ γ p * cMode M d K γ (-p - 1))
        ((mMode M basisN ρ α n' * cMode M d K α (-n' - 1)) (m₀ ⊗ₜ[K] v)) = 0 := by
  choose fA fB hf using fun x : ℤ × Fin d ↦ exists_mMode_cMode_bound M basisN ρ hρ
    ((mMode M basisN ρ x.2 x.1 * cMode M d K x.2 (-x.1 - 1)) (m₀ ⊗ₜ[K] v))
  let supN₂ : ℕ := (Ico (-N₁) N₁ ×ˢ univ).sup fun x ↦ (|fA x| + |fB x| + 1).toNat
  refine ⟨max N₁ (supN₂ : ℤ), le_max_left _ _, fun n' hn' α p hp γ ↦ hf (n', α) p (fun hm ↦
    hp ?_) γ⟩
  have h1 := Int.ofNat_le.mpr (Finset.le_sup (b := (n', α)) (s := Ico (-N₁) N₁ ×ˢ univ)
    (f := fun x ↦ (|fA x| + |fB x| + 1).toNat) (mem_product.mpr ⟨hn', mem_univ α⟩))
  have := abs_nonneg (fA (n', α)); have := abs_nonneg (fB (n', α))
  rw [Int.toNat_of_nonneg (by omega)] at h1
  have hle : |fA (n', α)| + |fB (n', α)| + 1 ≤ max N₁ (supN₂ : ℤ) := h1.trans (le_max_right _ _)
  rw [mem_Ico] at hm ⊢; have := neg_abs_le (fA (n', α)); have := le_abs_self (fB (n', α)); omega

private lemma dMat_two_sq_tmul (hρ : TauCeti.CurrentAlgebra.IsLoopSmooth ρ.toLinearMap)
    (m₀ : M) (v : GhostFock d K) {N₁ N : ℤ}
    (hAB₁ : ∀ n ∉ Ico (-N₁) N₁, ∀ α, (mMode M basisN ρ α n * cMode M d K α (-n - 1))
      (m₀ ⊗ₜ[K] v) = 0)
    (hN1 : ∀ n ∉ Ico (-N) N, ∀ α, (mMode M basisN ρ α n * cMode M d K α (-n - 1))
      (m₀ ⊗ₜ[K] v) = 0)
    (hN2 : ∀ n' ∈ Ico (-N₁) N₁, ∀ α p, p ∉ Ico (-N) N → ∀ γ,
      (mMode M basisN ρ γ p * cMode M d K γ (-p - 1))
        ((mMode M basisN ρ α n' * cMode M d K α (-n' - 1)) (m₀ ⊗ₜ[K] v)) = 0) :
    (2 : K) • (dMat M basisN ρ hρ * dMat M basisN ρ hρ) (m₀ ⊗ₜ[K] v) =
      ∑ n ∈ Ico (-N) N, ∑ m' ∈ Ico (-N) N, ∑ α : Fin d, ∑ β : Fin d, ∑ γ : Fin d,
        basisN.repr ⁅basisN α, basisN β⁆ γ • (mMode M basisN ρ γ (n + m') *
          (cMode M d K α (-n - 1) * cMode M d K β (-m' - 1))) (m₀ ⊗ₜ[K] v) := by
  let m := mMode M basisN ρ; let c := cMode M d K
  have hdMat_sq : dMat M basisN ρ hρ (dMat M basisN ρ hρ (m₀ ⊗ₜ[K] v)) =
      ∑ p ∈ Ico (-N) N, ∑ q ∈ Ico (-N) N, ∑ α : Fin d, ∑ β : Fin d,
        ((m α p * m β q) * (c α (-p - 1) * c β (-q - 1))) (m₀ ⊗ₜ[K] v) := by
    rw [dMat_apply_eq_sum M basisN ρ hρ hN1, map_sum]
    have hterm' (q : ℤ) (β : Fin d) : dMat M basisN ρ hρ ((m β q * c β (-q - 1)) (m₀ ⊗ₜ[K] v)) =
        ∑ p ∈ Ico (-N) N, ∑ α : Fin d,
          ((m α p * m β q) * (c α (-p - 1) * c β (-q - 1))) (m₀ ⊗ₜ[K] v) := by
      rw [dMat_apply_eq_sum M basisN ρ hρ (A := -N) (B := N) fun p hp α ↦
        if hq1 : q ∈ Ico (-N₁) N₁ then hN2 q hq1 β p hp α else by rw [hAB₁ q hq1 β, map_zero]]
      refine sum_congr rfl fun p _ ↦ sum_congr rfl fun α _ ↦ ?_; dsimp only [m, c]
      rw [← mul_apply_eq_comp, ← mul_assoc, mul_assoc (mMode M basisN ρ α p), ← mMode_comm_cMode,
        ← mul_assoc (mMode M basisN ρ α p), mul_assoc]
    dsimp only [m, c] at hterm' ⊢; simp_rw [map_sum, hterm']
    exact (sum_congr rfl fun _ _ ↦ Finset.sum_comm).trans (Finset.sum_comm.trans
      (sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦ Finset.sum_comm))
  rw [mul_apply_eq_comp, hdMat_sq, ← one_add_one_eq_two, add_smul, one_smul]
  have hswap : (∑ p ∈ Ico (-N) N, ∑ q ∈ Ico (-N) N, ∑ α : Fin d, ∑ β : Fin d,
        ((m α p * m β q) * (c α (-p - 1) * c β (-q - 1))) (m₀ ⊗ₜ[K] v)) =
      -(∑ p ∈ Ico (-N) N, ∑ q ∈ Ico (-N) N, ∑ α : Fin d, ∑ β : Fin d,
        ((m β q * m α p) * (c α (-p - 1) * c β (-q - 1))) (m₀ ⊗ₜ[K] v)) := by
    rw [Finset.sum_comm (s := Ico (-N) N), ← sum_neg_distrib]
    refine sum_congr rfl fun p _ ↦ ?_; rw [← sum_neg_distrib]; refine sum_congr rfl fun q _ ↦ ?_
    rw [Finset.sum_comm, ← sum_neg_distrib]; refine sum_congr rfl fun α _ ↦ ?_
    rw [← sum_neg_distrib]; refine sum_congr rfl fun β _ ↦ ?_
    have hcneg : c β (-q - 1) * c α (-p - 1) = -(c α (-p - 1) * c β (-q - 1)) := by
      dsimp only [c]; rw [cMode_def, cMode_def, ← lTensor_mul, ← lTensor_mul,
        cGhostMode_mul_neg β α, LinearMap.lTensor_neg]
    rw [hcneg, mul_neg]; rfl
  conv_lhs => arg 2; rw [hswap]
  rw [← sub_eq_add_neg]; simp_rw [← sum_sub_distrib]
  refine sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦
    sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦ ?_; dsimp only [m]
  rw [← LinearMap.sub_apply, ← sub_mul, ← Ring.lie_def, lie_mMode, sum_mul, LinearMap.sum_apply]
  exact sum_congr rfl fun _ _ ↦ by rw [smul_mul_assoc, LinearMap.smul_apply]

private lemma dMat_double_sum_bij (m₀ : M) (v : GhostFock d K) {K₀ N₀ R : ℤ}
    (hKN : 2 * K₀ + 2 ≤ N₀) (hKR : K₀ ≤ R)
    (hmc : ∀ α β γ : Fin d, ∀ n m' : ℤ, n ∉ Ico (-K₀) K₀ ∨ m' ∉ Ico (-K₀) K₀ →
      (mMode M basisN ρ γ (n + m') * (cMode M d K α (-n - 1) * cMode M d K β (-m' - 1)))
        (m₀ ⊗ₜ[K] v) = 0) :
    (∑ n ∈ Ico (-N₀) N₀, ∑ m' ∈ Ico (-N₀) N₀, ∑ α : Fin d, ∑ β : Fin d, ∑ γ : Fin d,
      basisN.repr ⁅basisN α, basisN β⁆ γ • (mMode M basisN ρ γ (n + m') *
        (cMode M d K α (-n - 1) * cMode M d K β (-m' - 1))) (m₀ ⊗ₜ[K] v)) =
      ∑ p ∈ Ico (-N₀) N₀, ∑ r ∈ Ico (-R) R, ∑ γ : Fin d, ∑ α : Fin d, ∑ β : Fin d,
        basisN.repr ⁅basisN α, basisN β⁆ γ • (mMode M basisN ρ γ p *
          (cMode M d K α r * cMode M d K β (-p - 2 - r))) (m₀ ⊗ₜ[K] v) := by
  classical
  let G : ℤ × ℤ → BRSTSpace M d K := fun nm ↦
    ∑ α : Fin d, ∑ β : Fin d, ∑ γ : Fin d, basisN.repr ⁅basisN α, basisN β⁆ γ •
      (mMode M basisN ρ γ (nm.1 + nm.2) *
        (cMode M d K α (-nm.1 - 1) * cMode M d K β (-nm.2 - 1))) (m₀ ⊗ₜ[K] v)
  have hG_supp : ∀ x : ℤ × ℤ, G x ≠ 0 → x.1 ∈ Ico (-K₀) K₀ ∧ x.2 ∈ Ico (-K₀) K₀ := fun x hx ↦
    by_contra fun hc ↦ by
      rw [not_and_or] at hc
      exact hx (sum_eq_zero fun α _ ↦ sum_eq_zero fun β _ ↦ sum_eq_zero fun γ _ ↦ by
        rw [hmc α β γ x.1 x.2 hc, smul_zero])
  let φ : ℤ × ℤ → ℤ × ℤ := fun nm ↦ (nm.1 + nm.2, -nm.1 - 1)
  let ψ : ℤ × ℤ → ℤ × ℤ := fun pr ↦ (-pr.2 - 1, pr.1 + pr.2 + 1)
  have hG_eq (p r : ℤ) : (∑ γ : Fin d, ∑ α : Fin d, ∑ β : Fin d,
      basisN.repr ⁅basisN α, basisN β⁆ γ • (mMode M basisN ρ γ p *
        (cMode M d K α r * cMode M d K β (-p - 2 - r))) (m₀ ⊗ₜ[K] v)) = G (ψ (p, r)) := by
    rw [Finset.sum_comm]; refine sum_congr rfl fun _ _ ↦ Finset.sum_comm.trans
      (sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦ ?_); dsimp [G, ψ]
    rw [show -r - 1 + (p + r + 1) = p by ring, show -(-r - 1) - 1 = r by ring,
      show -(p + r + 1) - 1 = -p - 2 - r by ring]
  simp_rw [hG_eq]; rw [← sum_product', ← sum_product' (s := Ico (-N₀) N₀) (t := Ico (-R) R),
    ← sum_filter_ne_zero (s := Ico (-N₀) N₀ ×ˢ Ico (-N₀) N₀)]
  symm; rw [← sum_filter_ne_zero (s := Ico (-N₀) N₀ ×ˢ Ico (-R) R)]; symm
  refine sum_nbij' φ ψ ?_ ?_ (fun _ _ ↦ by ext <;> dsimp [φ, ψ] <;> ring)
    (fun _ _ ↦ by ext <;> dsimp [φ, ψ] <;> ring)
    (fun _ _ ↦ congrArg G (by ext <;> dsimp [φ, ψ] <;> ring))
  · intro nm hnm; rw [mem_filter] at hnm; obtain ⟨h1, h2⟩ := hG_supp nm hnm.2
    rw [mem_Ico] at h1 h2
    refine mem_filter.mpr ⟨mem_product.mpr ⟨mem_Ico.mpr (by dsimp [φ]; omega),
      mem_Ico.mpr (by dsimp [φ]; omega)⟩, ?_⟩
    rw [show ψ (φ nm) = nm by ext <;> dsimp [φ, ψ] <;> ring]; exact hnm.2
  · intro pr hpr; rw [mem_filter] at hpr; obtain ⟨h1, h2⟩ := hG_supp (ψ pr) hpr.2
    rw [mem_Ico] at h1 h2; exact mem_filter.mpr ⟨mem_product.mpr
      ⟨mem_Ico.mpr (by dsimp [ψ] at *; omega), mem_Ico.mpr (by dsimp [ψ] at *; omega)⟩, hpr.2⟩

end MatterNilpHelpers

private lemma dMat_two_anticomm_dGh_tmul (M : Type*) {d : ℕ} {K N : Type*} [Field K] [CharZero K]
    [AddCommGroup M] [Module K M] [LieRing N] [LieAlgebra K N] (basisN : Module.Basis (Fin d) K N)
    (ρ : LieAlgebra.loopAlgebra K ℤ N →ₗ⁅K⁆ Module.End K M)
    (hρ : TauCeti.CurrentAlgebra.IsLoopSmooth ρ.toLinearMap) (m₀ : M) (v : GhostFock d K)
    {N₀ R : ℤ} (hN0 : 0 ≤ N₀) (hR : 2 * (ghostBound v : ℤ) + 3 * N₀ + 10 ≤ R)
    (hN1 : ∀ n ∉ Ico (-N₀) N₀, ∀ α, (mMode M basisN ρ α n * cMode M d K α (-n - 1))
      (m₀ ⊗ₜ[K] v) = 0)
    (hN2 : ∀ n ∉ Ico (-N₀) N₀, ∀ α, (mMode M basisN ρ α n * cMode M d K α (-n - 1))
      (dGh M basisN (m₀ ⊗ₜ[K] v)) = 0) :
    (2 : K) • (dMat M basisN ρ hρ * dGh M basisN +
      dGh M basisN * dMat M basisN ρ hρ) (m₀ ⊗ₜ[K] v) =
      -(∑ p ∈ Ico (-N₀) N₀, ∑ r ∈ Ico (-R) R, ∑ γ : Fin d, ∑ α : Fin d, ∑ β : Fin d,
        basisN.repr ⁅basisN α, basisN β⁆ γ • (mMode M basisN ρ γ p *
          (cMode M d K α r * cMode M d K β (-p - 2 - r))) (m₀ ⊗ₜ[K] v)) := by
  rw [LinearMap.add_apply, mul_apply_eq_comp, mul_apply_eq_comp,
    dMat_apply_eq_sum M basisN ρ hρ hN2, dMat_apply_eq_sum M basisN ρ hρ hN1,
    map_sum, ← sum_add_distrib]
  have hstep : ∀ p ∈ Ico (-N₀) N₀,
      (∑ γ : Fin d, (mMode M basisN ρ γ p * cMode M d K γ (-p - 1)) (dGh M basisN (m₀ ⊗ₜ[K] v)) +
        dGh M basisN (∑ γ : Fin d,
          (mMode M basisN ρ γ p * cMode M d K γ (-p - 1)) (m₀ ⊗ₜ[K] v))) =
      -(2 : K)⁻¹ • ∑ r ∈ Ico (-R) R, ∑ γ : Fin d, ∑ α : Fin d, ∑ β : Fin d,
        basisN.repr ⁅basisN α, basisN β⁆ γ • (mMode M basisN ρ γ p *
          (cMode M d K α r * cMode M d K β (-p - 2 - r))) (m₀ ⊗ₜ[K] v) := fun p hp ↦ by
    rw [mem_Ico] at hp; have hap : |-p - 1| ≤ N₀ + 1 := abs_le.mpr ⟨by omega, by omega⟩
    have hterm (γ : Fin d) : (mMode M basisN ρ γ p * cMode M d K γ (-p - 1))
        (dGh M basisN (m₀ ⊗ₜ[K] v)) +
        dGh M basisN ((mMode M basisN ρ γ p * cMode M d K γ (-p - 1)) (m₀ ⊗ₜ[K] v)) =
        -(2 : K)⁻¹ • ∑ r ∈ Ico (-R) R, ∑ α : Fin d, ∑ β : Fin d,
          basisN.repr ⁅basisN α, basisN β⁆ γ • (mMode M basisN ρ γ p *
            (cMode M d K α r * cMode M d K β (-p - 2 - r))) (m₀ ⊗ₜ[K] v) := by
      have := ghostBound_c_le γ (-p - 1) v
      rw [mul_apply_eq_comp, mul_apply_eq_comp, dGh_tmul, map_smul, map_smul, cMode_tmul,
        mMode_tmul, cMode_tmul, mMode_tmul, dGh_tmul, ← smul_add, ← TensorProduct.tmul_add,
        add_comm (cGhostMode d K γ (-p - 1) (dGhGhost basisN v)),
        dGhGhost_anticomm_c_apply basisN γ (-p - 1) v (M := R) (by omega) (by omega)]
      congr 1; simp only [TensorProduct.tmul_sum, TensorProduct.tmul_smul]
      refine sum_congr rfl fun r _ ↦ sum_congr rfl fun α _ ↦ sum_congr rfl fun β _ ↦ ?_
      congr 1; simp only [mul_apply_eq_comp, cMode_tmul, mMode_tmul,
        show -p - 1 - 1 - r = -p - 2 - r by ring]
    rw [map_sum, ← sum_add_distrib, sum_congr rfl fun γ _ ↦ hterm γ, ← smul_sum]
    congr 1; exact Finset.sum_comm
  rw [sum_congr rfl hstep, ← smul_sum, smul_smul,
    show (2 : K) * -(2 : K)⁻¹ = -1 by rw [mul_neg, mul_inv_cancel₀ (by norm_num)], neg_one_smul]

/-- $d_{\mathrm{mat}}^2 + \{d_{\mathrm{mat}}, d_{\mathrm{gh}}\} = 0$. -/
theorem dMat_sq_add_anticomm_dGh_eq_zero (M : Type*) {d : ℕ} {K N : Type*} [Field K] [CharZero K]
    [AddCommGroup M] [Module K M] [LieRing N] [LieAlgebra K N] (basisN : Module.Basis (Fin d) K N)
    (ρ : LieAlgebra.loopAlgebra K ℤ N →ₗ⁅K⁆ Module.End K M)
    (hρ : TauCeti.CurrentAlgebra.IsLoopSmooth ρ.toLinearMap) :
    dMat M basisN ρ hρ * dMat M basisN ρ hρ +
      (dMat M basisN ρ hρ * dGh M basisN + dGh M basisN * dMat M basisN ρ hρ) = 0 := by
  refine LinearMap.ext fun z ↦ z.inductionOn (fun m₀ v ↦ ?_) fun _ _ hx hy ↦ by
    simp only [map_add, hx, hy, add_zero, LinearMap.zero_apply]
  obtain ⟨Bm, hBm⟩ := TauCeti.CurrentAlgebra.isLoopSmooth_iff_modes.mp hρ m₀
  let B₀ : ℤ := (ghostBound v : ℤ) + |Bm| + 5; let K₀ : ℤ := 2 * B₀ + 2
  obtain ⟨A₁, B₁, hAB₁⟩ := exists_mMode_cMode_bound M basisN ρ hρ (m₀ ⊗ₜ[K] v)
  obtain ⟨A₂, B₂, hAB₂⟩ := exists_mMode_cMode_bound M basisN ρ hρ (dGh M basisN (m₀ ⊗ₜ[K] v))
  let N₁ : ℤ := max (max (|A₁| + 1) (|B₁| + 1)) (max (|A₂| + 1) (|B₂| + 1))
  obtain ⟨N₂, hN₁₂, hN₂⟩ := dMat_exists_inner_bound M basisN ρ hρ m₀ v N₁
  let N₀ : ℤ := max N₂ (2 * K₀ + 2); let R : ℤ := 4 * N₀ + 2 * (ghostBound v : ℤ) + 20
  have := abs_nonneg Bm; have := neg_abs_le A₁; have := le_abs_self B₁
  have := neg_abs_le A₂; have := le_abs_self B₂; have hKN : 2 * K₀ + 2 ≤ N₀ := le_max_right _ _
  have hAB1' : ∀ n ∉ Ico (-N₁) N₁, ∀ α, (mMode M basisN ρ α n * cMode M d K α (-n - 1))
      (m₀ ⊗ₜ[K] v) = 0 := fun n hn α ↦
    hAB₁ n (fun h ↦ hn (Ico_subset_Ico (by omega) (by omega) h)) α
  have hN1 : ∀ n ∉ Ico (-N₀) N₀, ∀ α, (mMode M basisN ρ α n * cMode M d K α (-n - 1))
      (m₀ ⊗ₜ[K] v) = 0 := fun n hn α ↦
    hAB1' n (fun h ↦ hn (Ico_subset_Ico (by omega) (by omega) h)) α
  have hN2 : ∀ n ∉ Ico (-N₀) N₀, ∀ α, (mMode M basisN ρ α n * cMode M d K α (-n - 1))
      (dGh M basisN (m₀ ⊗ₜ[K] v)) = 0 := fun n hn α ↦
    hAB₂ n (fun h ↦ hn (Ico_subset_Ico (by omega) (by omega) h)) α
  have hN2' : ∀ n' ∈ Ico (-N₁) N₁, ∀ α p, p ∉ Ico (-N₀) N₀ → ∀ γ,
      (mMode M basisN ρ γ p * cMode M d K γ (-p - 1))
        ((mMode M basisN ρ α n' * cMode M d K α (-n' - 1)) (m₀ ⊗ₜ[K] v)) = 0 :=
    fun n' hn' α p hp γ ↦ hN₂ n' hn' α p (fun h ↦ hp (Ico_subset_Ico (by omega) (by omega) h)) γ
  have h2tot : (2 : K) • (dMat M basisN ρ hρ * dMat M basisN ρ hρ +
      (dMat M basisN ρ hρ * dGh M basisN +
        dGh M basisN * dMat M basisN ρ hρ)) (m₀ ⊗ₜ[K] v) = 0 := by
    rw [LinearMap.add_apply, smul_add, dMat_two_sq_tmul M basisN ρ hρ m₀ v hAB1' hN1 hN2',
      dMat_two_anticomm_dGh_tmul M basisN ρ hρ m₀ v (N₀ := N₀) (R := R)
        (by dsimp [N₀, K₀, B₀]; omega) (by dsimp [R]; omega) hN1 hN2,
      dMat_double_sum_bij M basisN ρ m₀ v (K₀ := K₀) (N₀ := N₀) (R := R) hKN
        (by dsimp [R]; omega) (fun α β γ n m' h ↦ dMat_hmc_zero M basisN ρ rfl rfl hBm α β γ h),
      add_neg_cancel]
  exact (smul_eq_zero.mp h2tot).resolve_left (by norm_num)

/-- Character shift differential squares to zero: $d_\chi^2 = 0$. -/
theorem dChi_sq_eq_zero (M : Type*) {d : ℕ} {K N : Type*} [Field K] [CharZero K] [AddCommGroup M]
    [Module K M] [AddCommGroup N] [Module K N] (basisN : Module.Basis (Fin d) K N)
    (χ : N →ₗ[K] K) : dChi M basisN χ * dChi M basisN χ = 0 := by
  suffices h : (2 : K) • (dChi M basisN χ * dChi M basisN χ) = 0 from
    (smul_eq_zero.mp h).resolve_left (by norm_num)
  rw [← one_add_one_eq_two, add_smul, one_smul, dChi_def]
  simp_rw [sum_mul, mul_sum, smul_mul_assoc, mul_smul_comm, smul_smul]
  conv_lhs => arg 2; rw [Finset.sum_comm]
  rw [← sum_add_distrib]; refine sum_eq_zero fun α _ ↦ sum_add_distrib.symm.trans
    (sum_eq_zero fun β _ ↦ by
      rw [mul_comm (χ (basisN β)) (χ (basisN α)), ← smul_add, cMode_anticomm, smul_zero])

/-- Matter differential anticommutes with character shift: $\{d_{\mathrm{mat}}, d_\chi\} = 0$. -/
theorem dMat_anticomm_dChi_eq_zero (M : Type*) {d : ℕ} {K N : Type*} [CommRing K] [AddCommGroup M]
    [Module K M] [LieRing N] [LieAlgebra K N] (basisN : Module.Basis (Fin d) K N)
    (ρ : LieAlgebra.loopAlgebra K ℤ N →ₗ⁅K⁆ Module.End K M)
    (hρ : TauCeti.CurrentAlgebra.IsLoopSmooth ρ.toLinearMap) (χ : N →ₗ[K] K) :
    dMat M basisN ρ hρ * dChi M basisN χ + dChi M basisN χ * dMat M basisN ρ hρ = 0 := by
  refine LinearMap.ext fun z ↦ ?_; rw [LinearMap.zero_apply, LinearMap.add_apply,
    mul_apply_eq_comp, mul_apply_eq_comp]
  obtain ⟨A₁, B₁, h1⟩ := exists_mMode_cMode_bound M basisN ρ hρ z
  obtain ⟨A₂, B₂, h2⟩ := exists_mMode_cMode_bound M basisN ρ hρ (dChi M basisN χ z)
  let A := min A₁ A₂; let B := max B₁ B₂
  rw [dMat_apply_eq_sum M basisN ρ hρ (A := A) (B := B) fun n hn α ↦
        h2 n (fun h ↦ hn (Ico_subset_Ico (min_le_right _ _) (le_max_right _ _) h)) α,
    dMat_apply_eq_sum M basisN ρ hρ (A := A) (B := B) fun n hn α ↦
        h1 n (fun h ↦ hn (Ico_subset_Ico (min_le_left _ _) (le_max_left _ _) h)) α, dChi_def]
  simp_rw [LinearMap.sum_apply, LinearMap.smul_apply, map_sum, map_smul]
  have h1swap : (∑ n ∈ Ico A B, ∑ α : Fin d, ∑ β : Fin d, χ (basisN β) •
      (mMode M basisN ρ α n * cMode M d K α (-n - 1)) (cMode M d K β 0 z)) =
      ∑ β : Fin d, χ (basisN β) • ∑ n ∈ Ico A B, ∑ α : Fin d,
        (mMode M basisN ρ α n * cMode M d K α (-n - 1)) (cMode M d K β 0 z) :=
    (sum_congr rfl fun _ _ ↦ Finset.sum_comm).trans
      (Finset.sum_comm.trans (sum_congr rfl fun _ _ ↦ by simp_rw [← smul_sum]))
  rw [h1swap, ← sum_add_distrib]; refine sum_eq_zero fun β _ ↦ ?_
  rw [← smul_add, ← sum_add_distrib]; simp_rw [← sum_add_distrib]
  suffices h0 : ∑ n ∈ Ico A B, ∑ α : Fin d,
      ((mMode M basisN ρ α n * cMode M d K α (-n - 1)) (cMode M d K β 0 z) +
        cMode M d K β 0 ((mMode M basisN ρ α n * cMode M d K α (-n - 1)) z)) = 0 by
    rw [h0, smul_zero]
  refine sum_eq_zero fun _ _ ↦ sum_eq_zero fun _ _ ↦ ?_
  rw [← mul_apply_eq_comp, ← mul_apply_eq_comp, ← LinearMap.add_apply,
    ← mul_assoc (cMode M d K β 0), ← mMode_comm_cMode, mul_assoc (mMode M basisN ρ _ _),
    mul_assoc (mMode M basisN ρ _ _), ← mul_add, cMode_anticomm, mul_zero, LinearMap.zero_apply]

/-- Pure-ghost differential anticommutes with character shift whenever $\chi([N, N]) = 0$. -/
theorem dGh_anticomm_dChi_eq_zero (M : Type*) {d : ℕ} {K N : Type*} [Field K] [AddCommGroup M]
    [Module K M] [LieRing N] [LieAlgebra K N] (basisN : Module.Basis (Fin d) K N)
    (χ : N →ₗ[K] K) (hχ : ∀ x y : N, χ ⁅x, y⁆ = 0) :
    dGh M basisN * dChi M basisN χ + dChi M basisN χ * dGh M basisN = 0 := by
  refine LinearMap.ext fun z ↦ z.inductionOn (fun m₀ v ↦ ?_) fun _ _ hx hy ↦ by
    simp only [map_add, hx, hy, add_zero, LinearMap.zero_apply]
  rw [LinearMap.zero_apply, LinearMap.add_apply, mul_apply_eq_comp, mul_apply_eq_comp,
    dChi_def, LinearMap.sum_apply, map_sum, LinearMap.sum_apply, ← sum_add_distrib]
  let L : ℤ := 2 * (ghostBound v : ℤ) + 10
  have hδ (δ : Fin d) : dGh M basisN ((χ (basisN δ) • cMode M d K δ 0) (m₀ ⊗ₜ[K] v)) +
      (χ (basisN δ) • cMode M d K δ 0) (dGh M basisN (m₀ ⊗ₜ[K] v)) =
      (-(2 : K)⁻¹) • ∑ r ∈ Ico (-L) L, ∑ α : Fin d, ∑ β : Fin d,
        (basisN.repr ⁅basisN α, basisN β⁆ δ * χ (basisN δ)) •
          (m₀ ⊗ₜ[K] (cGhostMode d K α r * cGhostMode d K β (-1 - r)) v) := by
    have hcb : (ghostBound (cGhostMode d K δ 0 v) : ℤ) ≤ ghostBound v + 1 := by
      simpa using ghostBound_c_le δ 0 v
    rw [LinearMap.smul_apply, LinearMap.smul_apply, map_smul, cMode_tmul, dGh_tmul, dGh_tmul,
      map_smul, cMode_tmul, ← smul_add, ← smul_add, smul_comm (χ (basisN δ)) (-(2 : K)⁻¹),
      ← TensorProduct.tmul_add, dGhGhost_anticomm_c_apply basisN δ 0 v (M := L)
        (by dsimp [L]; norm_num) (by dsimp [L]; norm_num; omega)]
    congr 1; simp only [TensorProduct.tmul_sum, smul_sum, TensorProduct.tmul_smul, smul_smul]
    exact sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦ by
      rw [mul_comm, zero_sub]
  rw [sum_congr rfl fun δ _ ↦ hδ δ, ← smul_sum]
  suffices h0 : (∑ δ : Fin d, ∑ r ∈ Ico (-L) L, ∑ α : Fin d, ∑ β : Fin d,
      (basisN.repr ⁅basisN α, basisN β⁆ δ * χ (basisN δ)) •
        (m₀ ⊗ₜ[K] (cGhostMode d K α r * cGhostMode d K β (-1 - r)) v)) = 0 by
    rw [h0, smul_zero]
  rw [Finset.sum_comm]; refine sum_eq_zero fun _ _ ↦ Finset.sum_comm.trans (sum_eq_zero fun α _ ↦
    Finset.sum_comm.trans (sum_eq_zero fun β _ ↦ ?_))
  rw [← sum_smul, show ∑ δ : Fin d, basisN.repr ⁅basisN α, basisN β⁆ δ * χ (basisN δ) = 0 from by
    simp_rw [← smul_eq_mul, ← map_smul, ← map_sum, basisN.sum_repr]; exact hχ _ _, zero_smul]

/-- **Quantum BRST nilpotency**: $Q^2 = 0$ on `BRSTSpace M d K` when $N$ is nilpotent and
$\chi([N, N]) = 0$. -/
theorem brstDifferential_sq_eq_zero (M : Type*) {d : ℕ} {K N : Type*} [Field K] [CharZero K]
    [AddCommGroup M] [Module K M] [LieRing N] [LieAlgebra K N] [LieRing.IsNilpotent N]
    (basisN : Module.Basis (Fin d) K N) (ρ : LieAlgebra.loopAlgebra K ℤ N →ₗ⁅K⁆ Module.End K M)
    (hρ : TauCeti.CurrentAlgebra.IsLoopSmooth ρ.toLinearMap) (χ : N →ₗ[K] K)
    (hχ : ∀ x y : N, χ ⁅x, y⁆ = 0) :
    brstDifferential M basisN ρ hρ χ * brstDifferential M basisN ρ hρ χ = 0 := by
  let dm := dMat M basisN ρ hρ; let dg := dGh M basisN; let dc := dChi M basisN χ
  have hre : (dm + dg + dc) * (dm + dg + dc) = (dm * dm + (dm * dg + dg * dm)) + dg * dg +
      dc * dc + (dm * dc + dc * dm) + (dg * dc + dc * dg) := by noncomm_ring
  rw [brstDifferential_def, hre, dMat_sq_add_anticomm_dGh_eq_zero, dGh_sq_eq_zero,
    dChi_sq_eq_zero, dMat_anticomm_dChi_eq_zero, dGh_anticomm_dChi_eq_zero M basisN χ hχ]; simp

/-- Composition form of quantum BRST nilpotency: $Q \circ Q = 0$. -/
theorem brstDifferential_comp_eq_zero (M : Type*) {d : ℕ} {K N : Type*} [Field K] [CharZero K]
    [AddCommGroup M] [Module K M] [LieRing N] [LieAlgebra K N] [LieRing.IsNilpotent N]
    (basisN : Module.Basis (Fin d) K N) (ρ : LieAlgebra.loopAlgebra K ℤ N →ₗ⁅K⁆ Module.End K M)
    (hρ : TauCeti.CurrentAlgebra.IsLoopSmooth ρ.toLinearMap) (χ : N →ₗ[K] K)
    (hχ : ∀ x y : N, χ ⁅x, y⁆ = 0) :
    brstDifferential M basisN ρ hρ χ ∘ₗ brstDifferential M basisN ρ hρ χ = 0 := by
  rw [← Module.End.mul_eq_comp]; exact brstDifferential_sq_eq_zero M basisN ρ hρ χ hχ

end Nilpotency

end WAlgebra

end

end
