module

public import PaperLib.Combinatorics.SymmetricFunction.FlaggedCompleteHomogeneous
public import PaperLib.Combinatorics.Young.FlaggedTableau
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

import Mathlib.Tactic.Ring

/-!
# Flagged Jacobi--Trudi Identities and Excited-Diagram Determinantal Formulas

This module establishes the doubly-flagged skew Jacobi--Trudi determinantal identity
`SymmetricFunction.skewFlaggedJacobiTrudi` via a sign-reversing floor-swapping involution on
flagged permutation arrays, together with the straight-shape flagged Jacobi--Trudi identities
`SymmetricFunction.flaggedJacobiTrudi_gen` and `SymmetricFunction.flaggedJacobiTrudi` and the
excited-diagram determinantal formula `SymmetricFunction.sum_prod_excitedDiagrams_eq_det_flagH`
over any commutative ring `R`.

## Main declarations

- `SymmetricFunction.skewFlaggedJacobiTrudi`: doubly-flagged skew Jacobi--Trudi identity for
  `YoungDiagram.SkewFlaggedSSYT ν μ a b` in terms of `SymmetricFunction.skewGenH`.
- `SymmetricFunction.flaggedJacobiTrudi_gen`: generalized straight-shape flagged Jacobi--Trudi
  identity for `YoungDiagram.FlaggedSSYT μ b` in terms of `SymmetricFunction.genH`.
- `SymmetricFunction.flaggedJacobiTrudi`: double-alphabet flagged Jacobi--Trudi identity in terms of
  `SymmetricFunction.flagH`.
- `SymmetricFunction.sum_prod_excitedDiagrams_eq_det_flagH`: excited-diagram determinantal formula
  for `PaperLib.YoungDiagram.excitedDiagrams μ lam`.
- `SymmetricFunction.sum_prod_excitedDiagrams_fourFourThree_threeOne_witness`: concrete `2 × 2`
  benchmark witness on `(4, 4, 3) / (3, 1)`.
-/

public section

namespace SymmetricFunction

open Finset
open scoped Matrix SymmetricFunction

/-! ### Doubly-flagged skew Jacobi--Trudi identity via LGV floor-swapping involution -/

@[reducible]
private def permRowEnd (μ : YoungDiagram) {n : ℕ} (σ : Equiv.Perm (Fin n)) (i : Fin n) : ℤ :=
  (μ.rowLen (σ i) : ℤ) - (σ i : ℤ) + (i : ℤ)

@[reducible]
private def inPermDiagram (ν μ : YoungDiagram) {n : ℕ} (σ : Equiv.Perm (Fin n))
    (i : Fin n) (q : ℕ) : Prop :=
  ν.rowLen i ≤ q ∧ (q : ℤ) < permRowEnd μ σ i

@[reducible]
private def IsLegitimate (ν μ : YoungDiagram) {n : ℕ} (σ : Equiv.Perm (Fin n)) : Prop :=
  ∀ i : Fin n, (ν.rowLen i : ℤ) ≤ permRowEnd μ σ i

private structure FlaggedArray (ν μ : YoungDiagram) (a b : ℕ → ℕ) (n : ℕ) where
  σ : Equiv.Perm (Fin n)
  legit : IsLegitimate ν μ σ
  T : Fin n → ℕ → ℕ
  lower_bound : ∀ i q, inPermDiagram ν μ σ i q → a i ≤ T i q
  upper_bound : ∀ i q, inPermDiagram ν μ σ i q → T i q < b (σ i)
  row_weak : ∀ i q₁ q₂, q₁ ≤ q₂ → inPermDiagram ν μ σ i q₁ →
    inPermDiagram ν μ σ i q₂ → T i q₁ ≤ T i q₂
  zeros : ∀ i q, ¬ inPermDiagram ν μ σ i q → T i q = 0

private theorem FlaggedArray.ext {ν μ : YoungDiagram} {a b : ℕ → ℕ} {n : ℕ}
    {A B : FlaggedArray ν μ a b n} (hσ : A.σ = B.σ) (hT : A.T = B.T) : A = B := by
  cases A
  cases B
  subst hσ
  subst hT
  rfl

private def flaggedArrayEquiv (ν μ : YoungDiagram) (a b : ℕ → ℕ) (n : ℕ) :
    FlaggedArray ν μ a b n ≃
      (σ : {σ : Equiv.Perm (Fin n) // IsLegitimate ν μ σ}) ×
        (∀ i : Fin n, {f : Fin (permRowEnd μ σ.1 i - ν.rowLen i).toNat → ℕ //
          Monotone f ∧ ∀ k, a i ≤ f k ∧ f k < b (σ.1 i)}) where
  toFun A := ⟨⟨A.σ, A.legit⟩, fun i ↦
    ⟨fun k ↦ A.T i (ν.rowLen i + k.1),
      fun k₁ k₂ hij ↦
        have hk₁ : k₁.1 < (permRowEnd μ A.σ i - ν.rowLen i).toNat := k₁.isLt
        have hk₂ : k₂.1 < (permRowEnd μ A.σ i - ν.rowLen i).toNat := k₂.isLt
        A.row_weak i _ _ (Nat.add_le_add_left hij _)
          ⟨Nat.le_add_right _ _, by have := A.legit i; omega⟩
          ⟨Nat.le_add_right _ _, by have := A.legit i; omega⟩,
      fun k ↦
        have hk : k.1 < (permRowEnd μ A.σ i - ν.rowLen i).toNat := k.isLt
        ⟨A.lower_bound i _ ⟨Nat.le_add_right _ _, by have := A.legit i; omega⟩,
          A.upper_bound i _ ⟨Nat.le_add_right _ _, by have := A.legit i; omega⟩⟩⟩⟩
  invFun p :=
    { σ := p.1.1
      legit := p.1.2
      T := fun i q ↦ if h : inPermDiagram ν μ p.1.1 i q then
        (p.2 i).1 ⟨q - ν.rowLen i, by have := h.1; have := h.2; omega⟩ else 0
      lower_bound := fun i q h ↦ by
        rw [dite_eq_left h]
        exact ((p.2 i).2.2 _).1
      upper_bound := fun i q h ↦ by
        rw [dite_eq_left h]
        exact ((p.2 i).2.2 _).2
      row_weak := fun i q₁ q₂ hq h₁ h₂ ↦ by
        rw [dite_eq_left h₁, dite_eq_left h₂]
        exact (p.2 i).2.1 (Fin.mk_le_mk.mpr (Nat.sub_le_sub_right hq _))
      zeros := fun i q h ↦ dite_eq_right h }
  left_inv A := FlaggedArray.ext rfl (funext fun i ↦ funext fun q ↦ by
    dsimp only
    split_ifs with h
    · rw [Nat.add_sub_cancel' h.1]
    · exact (A.zeros i q h).symm)
  right_inv p := Sigma.ext rfl (heq_of_eq (funext fun i ↦ Subtype.ext (funext fun k ↦ by
    have hk : k.1 < (permRowEnd μ p.1.1 i - ν.rowLen i).toNat := k.isLt
    have hmem : inPermDiagram ν μ p.1.1 i (ν.rowLen i + k.1) :=
      ⟨Nat.le_add_right _ _, by have := p.1.2 i; omega⟩
    dsimp only
    split_ifs with h
    · exact congrArg (p.2 i).1 (Fin.ext (Nat.add_sub_cancel_left _ _))
    · exact absurd hmem h)))

private noncomputable instance instFintypeFlaggedArray (ν μ : YoungDiagram) (a b : ℕ → ℕ)
    (n : ℕ) : Fintype (FlaggedArray ν μ a b n) := by
  classical
  exact Fintype.ofEquiv _ (flaggedArrayEquiv ν μ a b n).symm

private def arrayWeight {R : Type*} [CommRing R] (u : ℤ → ℤ → R)
    {ν μ : YoungDiagram} {a b : ℕ → ℕ} {n : ℕ} (A : FlaggedArray ν μ a b n) : R :=
  ((Equiv.Perm.sign A.σ : ℤ) : R) *
    ∏ i : Fin n, ∏ q ∈ Finset.Ico (ν.rowLen i) (permRowEnd μ A.σ i).toNat,
      u (A.T i q : ℤ) ((q : ℤ) - (i : ℤ))

private theorem det_eq_sum_arrayWeight {R : Type*} [CommRing R] (u : ℤ → ℤ → R)
    (n : ℕ) (ν μ : YoungDiagram) (a b : ℕ → ℕ) :
    Matrix.det (Matrix.of fun i j : Fin n ↦
      skewGenH u (a j.1) (b i.1) (ν.rowLen j.1 : ℤ)
        ((μ.rowLen i.1 : ℤ) - (i.1 : ℤ) + (j.1 : ℤ)) (j.1 : ℤ)) =
      ∑ A : FlaggedArray ν μ a b n, arrayWeight u A := by
  classical
  rw [Matrix.det_apply]
  have hperm :
      ∑ σ : Equiv.Perm (Fin n),
        Equiv.Perm.sign σ •
          ∏ i : Fin n,
            (Matrix.of fun i j : Fin n ↦
              skewGenH u (a j.1) (b i.1) (ν.rowLen j.1 : ℤ)
                ((μ.rowLen i.1 : ℤ) - (i.1 : ℤ) + (j.1 : ℤ)) (j.1 : ℤ)) (σ i) i =
      ∑ σ ∈ Finset.univ.filter (IsLegitimate ν μ),
        ((Equiv.Perm.sign σ : ℤ) : R) *
          ∏ i : Fin n,
            ∑ f : {f : Fin (permRowEnd μ σ i - ν.rowLen i).toNat → ℕ //
              Monotone f ∧ ∀ k, a i ≤ f k ∧ f k < b (σ i)},
              ∏ k : Fin (permRowEnd μ σ i - ν.rowLen i).toNat,
                u (f.1 k : ℤ) ((ν.rowLen i : ℤ) + (k : ℤ) - (i : ℤ)) := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (IsLegitimate ν μ)]
    have hzero :
        ∑ σ ∈ Finset.univ.filter (fun σ ↦ ¬ IsLegitimate ν μ σ),
          Equiv.Perm.sign σ •
            ∏ i : Fin n,
              (Matrix.of fun i j : Fin n ↦
                skewGenH u (a j.1) (b i.1) (ν.rowLen j.1 : ℤ)
                  ((μ.rowLen i.1 : ℤ) - (i.1 : ℤ) + (j.1 : ℤ)) (j.1 : ℤ)) (σ i) i = 0 := by
      refine Finset.sum_eq_zero fun σ hσ ↦ ?_
      rw [Finset.mem_filter] at hσ
      have hnot := hσ.2
      simp only [IsLegitimate, permRowEnd, not_forall, not_le] at hnot
      obtain ⟨i, hi⟩ := hnot
      have hprod : ∏ j : Fin n,
          (Matrix.of fun i j : Fin n ↦
            skewGenH u (a j.1) (b i.1) (ν.rowLen j.1 : ℤ)
              ((μ.rowLen i.1 : ℤ) - (i.1 : ℤ) + (j.1 : ℤ)) (j.1 : ℤ)) (σ j) j = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ i) (by
          simp only [Matrix.of_apply]
          exact skewGenH_of_lt hi)
      rw [hprod, smul_zero]
    rw [hzero, add_zero]
    refine Finset.sum_congr rfl fun σ hσ ↦ ?_
    rw [Finset.mem_filter] at hσ
    rw [Units.smul_def, zsmul_eq_mul]
    congr 1
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    simp only [Matrix.of_apply, skewGenH_def]
    exact ite_eq_left (hσ.2 i)
  have hsub :
      ∑ σ ∈ Finset.univ.filter (IsLegitimate ν μ),
        ((Equiv.Perm.sign σ : ℤ) : R) *
          ∏ i : Fin n,
            ∑ f : {f : Fin (permRowEnd μ σ i - ν.rowLen i).toNat → ℕ //
              Monotone f ∧ ∀ k, a i ≤ f k ∧ f k < b (σ i)},
              ∏ k : Fin (permRowEnd μ σ i - ν.rowLen i).toNat,
                u (f.1 k : ℤ) ((ν.rowLen i : ℤ) + (k : ℤ) - (i : ℤ)) =
      ∑ σ : {σ : Equiv.Perm (Fin n) // IsLegitimate ν μ σ},
        ((Equiv.Perm.sign σ.1 : ℤ) : R) *
          ∏ i : Fin n,
            ∑ f : {f : Fin (permRowEnd μ σ.1 i - ν.rowLen i).toNat → ℕ //
              Monotone f ∧ ∀ k, a i ≤ f k ∧ f k < b (σ.1 i)},
              ∏ k : Fin (permRowEnd μ σ.1 i - ν.rowLen i).toNat,
                u (f.1 k : ℤ) ((ν.rowLen i : ℤ) + (k : ℤ) - (i : ℤ)) :=
    Finset.sum_subtype (Finset.univ.filter (IsLegitimate ν μ))
      (p := IsLegitimate ν μ) (fun _ ↦ by simp) _
  rw [hperm, hsub]
  trans ∑ p : (σ : {σ : Equiv.Perm (Fin n) // IsLegitimate ν μ σ}) ×
      (∀ i : Fin n, {f : Fin (permRowEnd μ σ.1 i - ν.rowLen i).toNat → ℕ //
        Monotone f ∧ ∀ k, a i ≤ f k ∧ f k < b (σ.1 i)}),
      ((Equiv.Perm.sign p.1.1 : ℤ) : R) *
        ∏ i : Fin n, ∏ k : Fin (permRowEnd μ p.1.1 i - ν.rowLen i).toNat,
          u ((p.2 i).1 k : ℤ) ((ν.rowLen i : ℤ) + (k : ℤ) - (i : ℤ))
  · simp_rw [Fintype.prod_sum, Finset.mul_sum]
    exact (Fintype.sum_sigma (fun p : (σ : {σ : Equiv.Perm (Fin n) // IsLegitimate ν μ σ}) ×
      (∀ i : Fin n, {f : Fin (permRowEnd μ σ.1 i - ν.rowLen i).toNat → ℕ //
        Monotone f ∧ ∀ k, a i ≤ f k ∧ f k < b (σ.1 i)}) ↦
      ((Equiv.Perm.sign p.1.1 : ℤ) : R) *
        ∏ i : Fin n, ∏ k : Fin (permRowEnd μ p.1.1 i - ν.rowLen i).toNat,
          u ((p.2 i).1 k : ℤ) ((ν.rowLen i : ℤ) + (k : ℤ) - (i : ℤ)))).symm
  refine (Fintype.sum_equiv (flaggedArrayEquiv ν μ a b n)
    (fun A ↦ arrayWeight u A)
    (fun p ↦ ((Equiv.Perm.sign p.1.1 : ℤ) : R) *
      ∏ i : Fin n, ∏ k : Fin (permRowEnd μ p.1.1 i - ν.rowLen i).toNat,
        u ((p.2 i).1 k : ℤ) ((ν.rowLen i : ℤ) + (k : ℤ) - (i : ℤ)))
    fun A ↦ ?_).symm
  simp only [arrayWeight, flaggedArrayEquiv, Equiv.coe_fn_mk]
  congr 1
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  have hle : ν.rowLen i ≤ (permRowEnd μ A.σ i).toNat := by
    have := A.legit i
    omega
  refine Finset.prod_bij (fun q hq ↦ ⟨q - ν.rowLen i, by rw [Finset.mem_Ico] at hq; omega⟩)
    ?_ ?_ ?_ ?_
  · intro _ _
    exact Finset.mem_univ _
  · intro q₁ hq₁ q₂ hq₂ h
    rw [Finset.mem_Ico] at hq₁ hq₂
    have h' := congrArg Fin.val h
    dsimp only at h'
    omega
  · intro k _
    exact ⟨ν.rowLen i + k.1, Finset.mem_Ico.mpr ⟨Nat.le_add_right _ _, by omega⟩,
      Fin.ext (Nat.add_sub_cancel_left _ _)⟩
  · intro q hq
    rw [Finset.mem_Ico] at hq
    have hqsub : ν.rowLen i + (q - ν.rowLen i) = q := Nat.add_sub_cancel' hq.1
    have hqint : ((ν.rowLen i : ℤ) + ((q - ν.rowLen i : ℕ) : ℤ) - (i : ℤ)) =
        (q : ℤ) - (i : ℤ) := by
      omega
    rw [hqsub, hqint]

private def IsFailure {ν μ : YoungDiagram} {a b : ℕ → ℕ} {n : ℕ}
    (A : FlaggedArray ν μ a b n) (i : Fin n) (j : ℕ) : Prop :=
  inPermDiagram ν μ A.σ i j ∧ 0 < (i : ℕ) ∧
    let i' : Fin n := ⟨(i : ℕ) - 1, by omega⟩
    (¬ inPermDiagram ν μ A.σ i' j ∧ ((i' : ℕ), j) ∉ ν) ∨
      (inPermDiagram ν μ A.σ i' j ∧ A.T i j ≤ A.T i' j)

private def IsFailing {ν μ : YoungDiagram} {a b : ℕ → ℕ} {n : ℕ}
    (A : FlaggedArray ν μ a b n) : Prop :=
  ∃ (i : Fin n) (j : ℕ), IsFailure A i j

private theorem perm_eq_one_of_strictMono {n : ℕ} (σ : Equiv.Perm (Fin n))
    (hmono : StrictMono σ) : σ = 1 := by
  have hle : ∀ k : ℕ, (hk : k < n) → k ≤ (σ ⟨k, hk⟩ : ℕ) := by
    intro k
    induction k with
    | zero => intro _; exact Nat.zero_le _
    | succ k ih =>
      intro hk
      have ih' := ih (by omega)
      have hlt : (⟨k, by omega⟩ : Fin n) < ⟨k + 1, hk⟩ := Fin.mk_lt_mk.mpr (Nat.lt_succ_self k)
      have hslt := hmono hlt
      omega
  have hsum : ∑ i : Fin n, (σ i : ℕ) = ∑ i : Fin n, (i : ℕ) :=
    Equiv.sum_comp σ (fun i : Fin n ↦ (i : ℕ))
  have heq : ∀ i ∈ (Finset.univ : Finset (Fin n)), (i : ℕ) = (σ i : ℕ) :=
    (Finset.sum_eq_sum_iff_of_le (fun i _ ↦ hle i.1 i.2)).mp hsum.symm
  ext i
  exact (heq i (Finset.mem_univ i)).symm

private theorem perm_eq_one_of_not_isFailing {ν μ : YoungDiagram} {a b : ℕ → ℕ} {n : ℕ}
    (A : FlaggedArray ν μ a b n) (hA : ¬ IsFailing A) : A.σ = 1 := by
  refine perm_eq_one_of_strictMono A.σ ?_
  have hstep : ∀ (k : ℕ) (hk : k + 1 < n),
      permRowEnd μ A.σ ⟨k + 1, hk⟩ ≤ permRowEnd μ A.σ ⟨k, by omega⟩ := by
    intro k hk
    let i : Fin n := ⟨k + 1, hk⟩
    let i' : Fin n := ⟨k, by omega⟩
    by_cases hnonempty : (ν.rowLen i : ℤ) < permRowEnd μ A.σ i
    · let j : ℕ := (permRowEnd μ A.σ i - 1).toNat
      have hj_mem : inPermDiagram ν μ A.σ i j := ⟨by omega, by omega⟩
      by_cases hp : inPermDiagram ν μ A.σ i' j
      · have hp2 := hp.2
        dsimp only [i, i', j] at hp2
        omega
      · have hmem_nu : ((i' : ℕ), j) ∈ ν := by
          by_contra hnnu
          exact hA ⟨i, j, hj_mem, Nat.succ_pos k, Or.inl ⟨hp, hnnu⟩⟩
        have hj_lt : j < ν.rowLen i' := YoungDiagram.mem_iff_lt_rowLen.mp hmem_nu
        have hleg := A.legit i'
        dsimp only [i, i', j] at hj_lt hleg
        omega
    · have hle : permRowEnd μ A.σ i ≤ (ν.rowLen i : ℤ) := not_lt.mp hnonempty
      have hnu : ν.rowLen i ≤ ν.rowLen i' := ν.rowLen_anti i' i (Nat.le_succ k)
      have hleg := A.legit i'
      dsimp only [i, i'] at hle hnu hleg ⊢
      omega
  have hdec : ∀ (u v : Fin n), u < v →
      (μ.rowLen (A.σ v) : ℤ) - (A.σ v : ℤ) < (μ.rowLen (A.σ u) : ℤ) - (A.σ u : ℤ) := by
    intro u v huv
    obtain ⟨d, hd⟩ : ∃ d : ℕ, (v : ℕ) = (u : ℕ) + 1 + d := ⟨(v : ℕ) - (u : ℕ) - 1, by omega⟩
    have hchain : ∀ (t : ℕ) (ht : (u : ℕ) + 1 + t < n),
        (μ.rowLen (A.σ ⟨(u : ℕ) + 1 + t, ht⟩) : ℤ) - (A.σ ⟨(u : ℕ) + 1 + t, ht⟩ : ℤ) <
          (μ.rowLen (A.σ u) : ℤ) - (A.σ u : ℤ) := by
      intro t
      induction t with
      | zero =>
        intro ht
        have hs := hstep u.1 ht
        have hfin : (⟨(u : ℕ) + 1 + 0, ht⟩ : Fin n) = ⟨(u : ℕ) + 1, ht⟩ := Fin.ext rfl
        have hfin0 : (⟨(u : ℕ), by omega⟩ : Fin n) = u := Fin.eta u _
        rw [hfin]
        rw [hfin0] at hs
        dsimp only [permRowEnd] at hs
        omega
      | succ t ih =>
        intro ht
        have ih' := ih (by omega)
        have hs := hstep ((u : ℕ) + 1 + t) ht
        have hfin : (⟨(u : ℕ) + 1 + (t + 1), ht⟩ : Fin n) =
            ⟨(u : ℕ) + 1 + t + 1, ht⟩ := Fin.ext rfl
        rw [hfin]
        dsimp only [permRowEnd] at hs
        omega
    have hv_eq : v = ⟨(u : ℕ) + 1 + d, by omega⟩ := Fin.ext hd
    rw [hv_eq]
    exact hchain d (by omega)
  intro u v huv
  by_contra hnot
  have hle : A.σ v ≤ A.σ u := not_lt.mp hnot
  have hmu : μ.rowLen (A.σ u) ≤ μ.rowLen (A.σ v) := μ.rowLen_anti (A.σ v) (A.σ u) hle
  have hd := hdec u v huv
  omega

private def unfailingFlaggedArrayEquiv {ν μ : YoungDiagram} {n : ℕ} (hνμ : ν ≤ μ)
    (hμ : μ.colLen 0 ≤ n) (a b : ℕ → ℕ) :
    {A : FlaggedArray ν μ a b n // ¬ IsFailing A} ≃ YoungDiagram.SkewFlaggedSSYT ν μ a b where
  toFun A :=
    have hσ1 : A.1.σ = 1 := perm_eq_one_of_not_isFailing A.1 A.2
    have hdiag : ∀ (i : Fin n) (q : ℕ),
        inPermDiagram ν μ A.1.σ i q ↔ ((i : ℕ), q) ∈ μ.cells \ ν.cells := by
      intro i q
      rw [hσ1, inPermDiagram, permRowEnd, Equiv.Perm.one_apply, Finset.mem_sdiff,
        YoungDiagram.mem_cells, YoungDiagram.mem_cells, YoungDiagram.mem_iff_lt_rowLen,
        YoungDiagram.mem_iff_lt_rowLen]
      omega
    { val :=
        { entry := fun i q ↦ if hi : i < n then A.1.T ⟨i, hi⟩ q else 0
          le := hνμ
          row_weak' := fun {i j₁ j₂} hj h₁ h₂ ↦ by
            have hi : i < n := (YoungDiagram.lt_colLen_zero_of_mem h₂).trans_le hμ
            rw [dite_eq_left hi, dite_eq_left hi]
            have hm₁ : ((⟨i, hi⟩ : Fin n).1, j₁) ∈ μ.cells \ ν.cells :=
              Finset.mem_sdiff.mpr ⟨(YoungDiagram.mem_cells _).mpr
                (μ.up_left_mem le_rfl hj.le h₂), fun h ↦ h₁ ((YoungDiagram.mem_cells _).mp h)⟩
            have hm₂ : ((⟨i, hi⟩ : Fin n).1, j₂) ∈ μ.cells \ ν.cells :=
              Finset.mem_sdiff.mpr ⟨(YoungDiagram.mem_cells _).mpr h₂,
                fun h ↦ h₁ ((YoungDiagram.mem_cells _).mp
                  (ν.up_left_mem le_rfl hj.le ((YoungDiagram.mem_cells _).mp h)))⟩
            exact A.1.row_weak ⟨i, hi⟩ j₁ j₂ hj.le ((hdiag ⟨i, hi⟩ j₁).mpr hm₁)
              ((hdiag ⟨i, hi⟩ j₂).mpr hm₂)
          col_strict' := fun {i₁ i₂ j} hi h₁ h₂ ↦ by
            have hi₂ : i₂ < n := (YoungDiagram.lt_colLen_zero_of_mem h₂).trans_le hμ
            rw [dite_eq_left (hi.trans hi₂), dite_eq_left hi₂]
            have hcell : ∀ k, i₁ ≤ k → k ≤ i₂ → (k, j) ∈ μ.cells \ ν.cells := by
              intro k hk₁ hk₂
              refine Finset.mem_sdiff.mpr ⟨(YoungDiagram.mem_cells _).mpr
                (μ.up_left_mem hk₂ le_rfl h₂), fun hkν ↦ h₁ ?_⟩
              exact ν.up_left_mem hk₁ le_rfl ((YoungDiagram.mem_cells _).mp hkν)
            have hadj : ∀ (k : ℕ) (hk : k + 1 < n),
                ((k, j) ∈ μ.cells \ ν.cells) → ((k + 1, j) ∈ μ.cells \ ν.cells) →
                A.1.T ⟨k, by omega⟩ j < A.1.T ⟨k + 1, hk⟩ j := by
              intro k hk hkm hkm1
              by_contra hle
              rw [not_lt] at hle
              exact A.2 ⟨⟨k + 1, hk⟩, j, (hdiag ⟨k + 1, hk⟩ j).mpr hkm1, Nat.succ_pos k,
                Or.inr ⟨(hdiag ⟨k, by omega⟩ j).mpr hkm, hle⟩⟩
            obtain ⟨d, hd⟩ : ∃ d : ℕ, i₂ = i₁ + 1 + d := ⟨i₂ - i₁ - 1, by omega⟩
            have hchain : ∀ t (ht : t ≤ d),
                A.1.T ⟨i₁, hi.trans hi₂⟩ j < A.1.T ⟨i₁ + 1 + t, by omega⟩ j := by
              intro t ht
              induction t with
              | zero =>
                exact hadj i₁ (by omega) (hcell i₁ le_rfl (by omega))
                  (hcell (i₁ + 1) (by omega) (by omega))
              | succ t ih =>
                have ih' := ih (by omega)
                have hstep := hadj (i₁ + 1 + t) (by omega)
                  (hcell (i₁ + 1 + t) (by omega) (by omega))
                  (hcell (i₁ + 1 + (t + 1)) (by omega) (by omega))
                exact ih'.trans hstep
            have heqi₂ : (⟨i₁ + 1 + d, by omega⟩ : Fin n) = ⟨i₂, hi₂⟩ := Fin.ext hd.symm
            rw [← heqi₂]
            exact hchain d le_rfl
          zeros_inner' := fun {i j} hij ↦ by
            by_cases hi : i < n
            · rw [dite_eq_left hi]
              refine A.1.zeros ⟨i, hi⟩ j fun hmem ↦ ?_
              exact (Finset.mem_sdiff.mp ((hdiag ⟨i, hi⟩ j).mp hmem)).2
                ((YoungDiagram.mem_cells _).mpr hij)
            · exact dite_eq_right hi
          zeros' := fun {i j} hij ↦ by
            by_cases hi : i < n
            · rw [dite_eq_left hi]
              refine A.1.zeros ⟨i, hi⟩ j fun hmem ↦ ?_
              exact hij ((YoungDiagram.mem_cells _).mp
                (Finset.mem_sdiff.mp ((hdiag ⟨i, hi⟩ j).mp hmem)).1)
            · exact dite_eq_right hi }
      bounds' := fun i j hij ↦ by
        have hi : i < n := (YoungDiagram.lt_colLen_zero_of_mem
          ((YoungDiagram.mem_cells _).mp (Finset.mem_sdiff.mp hij).1)).trans_le hμ
        rw [← TauCeti.SkewSemistandardYoungTableau.entry_eq_coe]
        dsimp only
        rw [dite_eq_left hi]
        have hm := (hdiag ⟨i, hi⟩ j).mpr hij
        refine ⟨A.1.lower_bound ⟨i, hi⟩ j hm, ?_⟩
        have hb := A.1.upper_bound ⟨i, hi⟩ j hm
        rwa [hσ1, Equiv.Perm.one_apply] at hb }
  invFun S :=
    have hdiag1 : ∀ (i : Fin n) (q : ℕ),
        inPermDiagram ν μ 1 i q ↔ ((i : ℕ), q) ∈ μ.cells \ ν.cells := by
      intro i q
      rw [inPermDiagram, permRowEnd, Equiv.Perm.one_apply, Finset.mem_sdiff,
        YoungDiagram.mem_cells, YoungDiagram.mem_cells, YoungDiagram.mem_iff_lt_rowLen,
        YoungDiagram.mem_iff_lt_rowLen]
      omega
    ⟨{ σ := 1
       legit := fun i ↦ by
         rw [permRowEnd, Equiv.Perm.one_apply]
         have hrow := YoungDiagram.rowLen_le_of_le hνμ i.1
         omega
       T := fun i q ↦ S.val i.1 q
       lower_bound := fun i q hq ↦ S.le_entry ((hdiag1 i q).mp hq)
       upper_bound := fun i q hq ↦ by
         rw [Equiv.Perm.one_apply]
         exact S.entry_lt ((hdiag1 i q).mp hq)
       row_weak := fun i q₁ q₂ hq _ h₂ ↦
         S.val.row_weak_of_le hq ((YoungDiagram.mem_cells _).mp
           (Finset.mem_sdiff.mp ((hdiag1 i q₂).mp h₂)).1)
       zeros := fun i q hq ↦ S.val.zeros_of_notMem_sdiff (mt (hdiag1 i q).mpr hq) },
     by
       rintro ⟨i, j, hmem, hi, hfail⟩
       rw [hdiag1 i j] at hmem
       let i' : Fin n := ⟨(i : ℕ) - 1, by omega⟩
       have hi'val : (i' : ℕ) = (i : ℕ) - 1 := rfl
       rcases hfail with ⟨hnin, hnnu⟩ | ⟨hin, hle⟩
       · apply hnin
         rw [hdiag1 i' j, Finset.mem_sdiff, YoungDiagram.mem_cells, YoungDiagram.mem_cells]
         exact ⟨μ.up_left_mem (by rw [hi'val]; omega) le_rfl
           ((YoungDiagram.mem_cells _).mp (Finset.mem_sdiff.mp hmem).1),
           by simpa only [hi'val] using hnnu⟩
       · rw [hdiag1 i' j] at hin
         have hstr := S.val.col_strict (by rw [hi'val]; omega : (i' : ℕ) < (i : ℕ))
           (fun h ↦ (Finset.mem_sdiff.mp hin).2 ((YoungDiagram.mem_cells _).mpr h))
           ((YoungDiagram.mem_cells _).mp (Finset.mem_sdiff.mp hmem).1)
         change S.val i.1 j ≤ S.val i'.1 j at hle
         omega⟩
  left_inv A := Subtype.ext (FlaggedArray.ext (perm_eq_one_of_not_isFailing A.1 A.2).symm
    (funext fun i ↦ funext fun q ↦ dite_eq_left i.isLt))
  right_inv S := YoungDiagram.SkewFlaggedSSYT.ext fun i j hij ↦ by
    have hi : i < n := (YoungDiagram.lt_colLen_zero_of_mem
      ((YoungDiagram.mem_cells _).mp (Finset.mem_sdiff.mp hij).1)).trans_le hμ
    rw [← TauCeti.SkewSemistandardYoungTableau.entry_eq_coe]
    dsimp only
    rw [dite_eq_left hi]

private noncomputable def failurePair {ν μ : YoungDiagram} {a b : ℕ → ℕ} {n : ℕ}
    (A : FlaggedArray ν μ a b n) (hA : IsFailing A) : Fin n × ℕ := by
  classical
  let S : Finset (Fin n × ℕ) :=
    ((Finset.univ : Finset (Fin n)) ×ˢ Finset.range (μ.rowLen 0 + n)).filter
      fun p ↦ IsFailure A p.1 p.2
  have hS : S.Nonempty := by
    obtain ⟨i, j, hij⟩ := hA
    refine ⟨(i, j), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_univ i,
      Finset.mem_range.mpr ?_⟩, hij⟩⟩
    have hmem := hij.1.2
    rw [permRowEnd] at hmem
    have hrow : μ.rowLen (A.σ i) ≤ μ.rowLen 0 := μ.rowLen_anti 0 _ (Nat.zero_le _)
    have hi := i.isLt
    omega
  let cols : Finset ℕ := S.image Prod.snd
  have hcols : cols.Nonempty := Finset.image_nonempty.mpr hS
  let j₀ : ℕ := cols.min' hcols
  let rows : Finset (Fin n) := (S.filter fun p ↦ p.2 = j₀).image Prod.fst
  have hrows : rows.Nonempty := by
    obtain ⟨p, hpS, hpj⟩ := Finset.mem_image.mp (Finset.min'_mem cols hcols)
    exact ⟨p.1, Finset.mem_image.mpr ⟨p, Finset.mem_filter.mpr ⟨hpS, hpj⟩, rfl⟩⟩
  let i₀ : Fin n := rows.max' hrows
  exact (i₀, j₀)

private theorem failurePair_spec {ν μ : YoungDiagram} {a b : ℕ → ℕ} {n : ℕ}
    (A : FlaggedArray ν μ a b n) (hA : IsFailing A) :
    IsFailure A (failurePair A hA).1 (failurePair A hA).2 ∧
      (∀ i j, IsFailure A i j → (failurePair A hA).2 ≤ j) ∧
      (∀ i, IsFailure A i (failurePair A hA).2 → i ≤ (failurePair A hA).1) := by
  classical
  let S : Finset (Fin n × ℕ) :=
    ((Finset.univ : Finset (Fin n)) ×ˢ Finset.range (μ.rowLen 0 + n)).filter
      fun p ↦ IsFailure A p.1 p.2
  have hmemS : ∀ i j, IsFailure A i j → (i, j) ∈ S := by
    intro i j hij
    refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_univ i,
      Finset.mem_range.mpr ?_⟩, hij⟩
    have hmem := hij.1.2
    rw [permRowEnd] at hmem
    have hrow : μ.rowLen (A.σ i) ≤ μ.rowLen 0 := μ.rowLen_anti 0 _ (Nat.zero_le _)
    have hi := i.isLt
    omega
  have hS : S.Nonempty := by
    obtain ⟨i, j, hij⟩ := hA
    exact ⟨(i, j), hmemS i j hij⟩
  let cols : Finset ℕ := S.image Prod.snd
  have hcols : cols.Nonempty := Finset.image_nonempty.mpr hS
  let j₀ : ℕ := cols.min' hcols
  let rows : Finset (Fin n) := (S.filter fun p ↦ p.2 = j₀).image Prod.fst
  have hrows : rows.Nonempty := by
    obtain ⟨p, hpS, hpj⟩ := Finset.mem_image.mp (Finset.min'_mem cols hcols)
    exact ⟨p.1, Finset.mem_image.mpr ⟨p, Finset.mem_filter.mpr ⟨hpS, hpj⟩, rfl⟩⟩
  let i₀ : Fin n := rows.max' hrows
  have hi₀_mem : i₀ ∈ rows := Finset.max'_mem rows hrows
  obtain ⟨⟨i₀', j₀'⟩, hpS, hi₀'⟩ := Finset.mem_image.mp hi₀_mem
  rw [Finset.mem_filter] at hpS
  obtain ⟨hpS1, hj₀'⟩ := hpS
  dsimp only at hi₀' hj₀'
  have hfail : IsFailure A (failurePair A hA).1 (failurePair A hA).2 := by
    change IsFailure A i₀ j₀
    rw [← hi₀', ← hj₀']
    exact (Finset.mem_filter.mp hpS1).2
  refine ⟨hfail, ?_, ?_⟩
  · intro i j hij
    exact Finset.min'_le cols j (Finset.mem_image.mpr ⟨(i, j), hmemS i j hij, rfl⟩)
  · intro i hij
    exact Finset.le_max' rows i (Finset.mem_image.mpr
      ⟨(i, (failurePair A hA).2), Finset.mem_filter.mpr ⟨hmemS i _ hij, rfl⟩, rfl⟩)

private theorem failurePair_unique {ν μ : YoungDiagram} {a b : ℕ → ℕ} {n : ℕ}
    (A : FlaggedArray ν μ a b n) (hA : IsFailing A) (i : Fin n) (j : ℕ)
    (hfail : IsFailure A i j)
    (hmin : ∀ i' j', IsFailure A i' j' → j ≤ j')
    (hmax : ∀ i', IsFailure A i' j → i' ≤ i) :
    failurePair A hA = (i, j) := by
  obtain ⟨hf0, hmin0, hmax0⟩ := failurePair_spec A hA
  have hj : (failurePair A hA).2 = j :=
    le_antisymm (hmin0 i j hfail) (hmin _ _ hf0)
  have hi : (failurePair A hA).1 = i := by
    have hfail' : IsFailure A i (failurePair A hA).2 := hj ▸ hfail
    have hf0' : IsFailure A (failurePair A hA).1 j := hj ▸ hf0
    exact le_antisymm (hmax _ hf0') (hmax0 i hfail')
  exact Prod.ext hi hj

private noncomputable def swapFailureAux {ν μ : YoungDiagram} {a b : ℕ → ℕ} {n : ℕ}
    (ha : Monotone a) (hb : Monotone b)
    (A : FlaggedArray ν μ a b n) (hA : IsFailing A) : FlaggedArray ν μ a b n :=
  let i₀ := (failurePair A hA).1
  let j₀ := (failurePair A hA).2
  have hspec := failurePair_spec A hA
  have hfail : IsFailure A i₀ j₀ := hspec.1
  have hmin : ∀ i j, IsFailure A i j → j₀ ≤ j := hspec.2.1
  have hpos : 0 < (i₀ : ℕ) := hfail.2.1
  let i₁ : Fin n := ⟨(i₀ : ℕ) - 1, by omega⟩
  have hi₁_lt : i₁ < i₀ := Fin.mk_lt_mk.mpr (by change ((i₀ : ℕ) - 1) < (i₀ : ℕ); omega)
  have hi₁_ne : i₁ ≠ i₀ := hi₁_lt.ne
  have hi₁_succ : (i₁ : ℕ) + 1 = (i₀ : ℕ) := by change ((i₀ : ℕ) - 1) + 1 = (i₀ : ℕ); omega
  have hnu_i₁ : ν.rowLen i₁ ≤ j₀ := by
    rcases hfail.2.2 with ⟨_, hnnu⟩ | ⟨hin, _⟩
    · have hi'eq : (⟨(i₀ : ℕ) - 1, by omega⟩ : Fin n) = i₁ := Fin.ext rfl
      rw [hi'eq] at hnnu
      exact not_lt.mp (mt YoungDiagram.mem_iff_lt_rowLen.mpr hnnu)
    · exact hin.1
  have hj₀_le_R1 : (j₀ : ℤ) ≤ permRowEnd μ A.σ i₁ := by
    by_contra hlt
    have hlt' : permRowEnd μ A.σ i₁ < (j₀ : ℤ) := not_le.mp hlt
    have hleg1 := A.legit i₁
    let jstar : ℕ := (permRowEnd μ A.σ i₁).toNat
    have hjstar_nu : ν.rowLen i₁ ≤ jstar := by omega
    have hjstar_lt : jstar < j₀ := by omega
    have hnu_anti : ν.rowLen i₀ ≤ ν.rowLen i₁ := ν.rowLen_anti i₁ i₀ hi₁_lt.le
    have hmem0 : inPermDiagram ν μ A.σ i₀ jstar :=
      ⟨hnu_anti.trans hjstar_nu, by have := hfail.1.2; omega⟩
    have hnmem1 : ¬ inPermDiagram ν μ A.σ i₁ jstar := by
      intro hm
      have := hm.2
      omega
    have hnnu1 : ((i₁ : ℕ), jstar) ∉ ν :=
      fun h ↦ absurd (YoungDiagram.mem_iff_lt_rowLen.mp h) (by omega)
    have hfail_star : IsFailure A i₀ jstar :=
      ⟨hmem0, hpos, Or.inl ⟨hnmem1, hnnu1⟩⟩
    have := hmin i₀ jstar hfail_star
    omega
  let σ' : Equiv.Perm (Fin n) := A.σ * Equiv.swap i₁ i₀
  have hσ'_other : ∀ k : Fin n, k ≠ i₁ → k ≠ i₀ → σ' k = A.σ k := by
    intro k hk₁ hk₀
    simp [σ', Equiv.swap_apply_of_ne_of_ne hk₁ hk₀]
  have hσ'_i₁ : σ' i₁ = A.σ i₀ := by simp [σ']
  have hσ'_i₀ : σ' i₀ = A.σ i₁ := by simp [σ']
  have hR_other : ∀ k : Fin n, k ≠ i₁ → k ≠ i₀ → permRowEnd μ σ' k = permRowEnd μ A.σ k := by
    intro k hk₁ hk₀
    simp [permRowEnd, hσ'_other k hk₁ hk₀]
  have hR_i₁ : permRowEnd μ σ' i₁ = permRowEnd μ A.σ i₀ - 1 := by
    simp only [permRowEnd, hσ'_i₁]
    omega
  have hR_i₀ : permRowEnd μ σ' i₀ = permRowEnd μ A.σ i₁ + 1 := by
    simp only [permRowEnd, hσ'_i₀]
    omega
  have hleg' : IsLegitimate ν μ σ' := by
    intro k
    by_cases hk₁ : k = i₁
    · subst hk₁
      rw [hR_i₁]
      have := hfail.1.2
      omega
    · by_cases hk₀ : k = i₀
      · subst hk₀
        rw [hR_i₀]
        have := hfail.1.1
        omega
      · rw [hR_other k hk₁ hk₀]
        exact A.legit k
  have hlt_j₀_T : ∀ q < j₀, ν.rowLen i₁ ≤ q → A.T i₁ q < A.T i₀ q := by
    intro q hq hnuq
    have hnu_anti : ν.rowLen i₀ ≤ ν.rowLen i₁ := ν.rowLen_anti i₁ i₀ hi₁_lt.le
    have hm₀ : inPermDiagram ν μ A.σ i₀ q :=
      ⟨hnu_anti.trans hnuq, by have := hfail.1.2; omega⟩
    have hm₁ : inPermDiagram ν μ A.σ i₁ q :=
      ⟨hnuq, by omega⟩
    by_contra hle
    rw [not_lt] at hle
    exact absurd (hmin i₀ q ⟨hm₀, hpos, Or.inr ⟨hm₁, hle⟩⟩) (by omega)
  let T' : Fin n → ℕ → ℕ := fun k q ↦
    if k = i₁ then
      if q < j₀ then A.T i₁ q else A.T i₀ (q + 1)
    else if k = i₀ then
      if q ≤ j₀ then A.T i₀ q else A.T i₁ (q - 1)
    else A.T k q
  { σ := σ'
    legit := hleg'
    T := T'
    lower_bound := fun k q hkq ↦ by
      dsimp only [T']
      by_cases hk₁ : k = i₁
      · subst hk₁
        rw [ite_eq_left rfl]
        split_ifs with hq
        · exact A.lower_bound i₁ q ⟨hkq.1, by omega⟩
        · have hm : inPermDiagram ν μ A.σ i₀ (q + 1) :=
            ⟨by have := hfail.1.1; omega, by have := hkq.2; rw [hR_i₁] at this; omega⟩
          exact (ha hi₁_lt.le).trans (A.lower_bound i₀ (q + 1) hm)
      · rw [ite_eq_right hk₁]
        by_cases hk₀ : k = i₀
        · subst hk₀
          rw [ite_eq_left rfl]
          split_ifs with hq
          · exact A.lower_bound i₀ q ⟨hkq.1, by have := hfail.1.2; omega⟩
          · have hm : inPermDiagram ν μ A.σ i₁ (q - 1) :=
              ⟨by omega, by have := hkq.2; rw [hR_i₀] at this; omega⟩
            have hm_j₀ : inPermDiagram ν μ A.σ i₁ j₀ :=
              ⟨hnu_i₁, by have := hm.2; omega⟩
            have hT_le : A.T i₀ j₀ ≤ A.T i₁ j₀ := by
              rcases hfail.2.2 with ⟨hnin, _⟩ | ⟨_, hle⟩
              · exact absurd hm_j₀ hnin
              · exact hle
            exact ((A.lower_bound i₀ j₀ hfail.1).trans hT_le).trans
              (A.row_weak i₁ j₀ (q - 1) (by omega) hm_j₀ hm)
        · rw [ite_eq_right hk₀]
          exact A.lower_bound k q ⟨hkq.1, by have := hkq.2; rwa [hR_other k hk₁ hk₀] at this⟩
    upper_bound := fun k q hkq ↦ by
      dsimp only [T']
      by_cases hk₁ : k = i₁
      · subst hk₁
        rw [ite_eq_left rfl, hσ'_i₁]
        split_ifs with hq
        · have hnu_anti : ν.rowLen i₀ ≤ ν.rowLen i₁ := ν.rowLen_anti i₁ i₀ hi₁_lt.le
          have hm₀ : inPermDiagram ν μ A.σ i₀ q :=
            ⟨hnu_anti.trans hkq.1, by have := hfail.1.2; omega⟩
          exact (hlt_j₀_T q hq hkq.1).trans (A.upper_bound i₀ q hm₀)
        · have hm : inPermDiagram ν μ A.σ i₀ (q + 1) :=
            ⟨by have := hfail.1.1; omega, by have := hkq.2; rw [hR_i₁] at this; omega⟩
          exact A.upper_bound i₀ (q + 1) hm
      · rw [ite_eq_right hk₁]
        by_cases hk₀ : k = i₀
        · subst hk₀
          rw [ite_eq_left rfl, hσ'_i₀]
          split_ifs with hq
          · have hm₀ : inPermDiagram ν μ A.σ i₀ q :=
              ⟨hkq.1, by have := hfail.1.2; omega⟩
            have hrow := A.row_weak i₀ q j₀ hq hm₀ hfail.1
            rcases hfail.2.2 with ⟨hnin, _⟩ | ⟨hin, hle⟩
            · have hi'eq : (⟨(i₀ : ℕ) - 1, by omega⟩ : Fin n) = i₁ := Fin.ext rfl
              rw [hi'eq] at hnin
              have hR1_le : permRowEnd μ A.σ i₁ ≤ (j₀ : ℤ) := by
                by_contra hlt
                exact hnin ⟨hnu_i₁, not_le.mp hlt⟩
              have hlt_perm : A.σ i₀ < A.σ i₁ := by
                by_contra hnot
                have hperm_le : A.σ i₁ ≤ A.σ i₀ := not_lt.mp hnot
                rcases eq_or_lt_of_le hperm_le with heq | hlt_p
                · exact hi₁_ne (A.σ.injective heq)
                · have hmu_le : μ.rowLen (A.σ i₀) ≤ μ.rowLen (A.σ i₁) :=
                    μ.rowLen_anti (A.σ i₁) (A.σ i₀) hlt_p.le
                  have hR0 := hfail.1.2
                  simp only [permRowEnd] at hR0 hR1_le
                  omega
              exact (hrow.trans_lt (A.upper_bound i₀ j₀ hfail.1)).trans_le (hb hlt_perm.le)
            · exact (hrow.trans hle).trans_lt (A.upper_bound i₁ j₀ hin)
          · have hm : inPermDiagram ν μ A.σ i₁ (q - 1) :=
              ⟨by omega, by have := hkq.2; rw [hR_i₀] at this; omega⟩
            exact A.upper_bound i₁ (q - 1) hm
        · rw [ite_eq_right hk₀, hσ'_other k hk₁ hk₀]
          exact A.upper_bound k q ⟨hkq.1, by have := hkq.2; rwa [hR_other k hk₁ hk₀] at this⟩
    row_weak := fun k q₁ q₂ hq h₁ h₂ ↦ by
      dsimp only [T']
      by_cases hk₁ : k = i₁
      · subst hk₁
        rw [ite_eq_left rfl, ite_eq_left rfl]
        split_ifs with hq₁ hq₂ hq₂
        · exact A.row_weak i₁ q₁ q₂ hq ⟨h₁.1, by omega⟩ ⟨h₂.1, by omega⟩
        · have hm₀ : inPermDiagram ν μ A.σ i₀ (q₂ + 1) :=
            ⟨by have := hfail.1.1; omega, by have := h₂.2; rw [hR_i₁] at this; omega⟩
          have hnu_anti : ν.rowLen i₀ ≤ ν.rowLen i₁ := ν.rowLen_anti i₁ i₀ hi₁_lt.le
          have hm₀_q₁ : inPermDiagram ν μ A.σ i₀ q₁ :=
            ⟨hnu_anti.trans h₁.1, by have := hm₀.2; omega⟩
          exact (hlt_j₀_T q₁ hq₁ h₁.1).le.trans (A.row_weak i₀ q₁ (q₂ + 1) (by omega) hm₀_q₁ hm₀)
        · omega
        · have hm₁ : inPermDiagram ν μ A.σ i₀ (q₁ + 1) :=
            ⟨by have := hfail.1.1; omega, by have := h₁.2; rw [hR_i₁] at this; omega⟩
          have hm₂ : inPermDiagram ν μ A.σ i₀ (q₂ + 1) :=
            ⟨by have := hfail.1.1; omega, by have := h₂.2; rw [hR_i₁] at this; omega⟩
          exact A.row_weak i₀ (q₁ + 1) (q₂ + 1) (Nat.add_le_add_right hq 1) hm₁ hm₂
      · rw [ite_eq_right hk₁, ite_eq_right hk₁]
        by_cases hk₀ : k = i₀
        · subst hk₀
          rw [ite_eq_left rfl, ite_eq_left rfl]
          split_ifs with hq₁ hq₂ hq₂
          · exact A.row_weak i₀ q₁ q₂ hq
              ⟨h₁.1, by have := hfail.1.2; omega⟩ ⟨h₂.1, by have := hfail.1.2; omega⟩
          · have hm₁ : inPermDiagram ν μ A.σ i₀ q₁ :=
              ⟨h₁.1, by have := hfail.1.2; omega⟩
            have hm₂ : inPermDiagram ν μ A.σ i₁ (q₂ - 1) :=
              ⟨by omega, by have := h₂.2; rw [hR_i₀] at this; omega⟩
            have hm_j₀ : inPermDiagram ν μ A.σ i₁ j₀ :=
              ⟨hnu_i₁, by have := hm₂.2; omega⟩
            have hT_le : A.T i₀ j₀ ≤ A.T i₁ j₀ := by
              rcases hfail.2.2 with ⟨hnin, _⟩ | ⟨_, hle⟩
              · exact absurd hm_j₀ hnin
              · exact hle
            exact ((A.row_weak i₀ q₁ j₀ hq₁ hm₁ hfail.1).trans hT_le).trans
              (A.row_weak i₁ j₀ (q₂ - 1) (by omega) hm_j₀ hm₂)
          · omega
          · have hm₁ : inPermDiagram ν μ A.σ i₁ (q₁ - 1) :=
              ⟨by omega, by have := h₁.2; rw [hR_i₀] at this; omega⟩
            have hm₂ : inPermDiagram ν μ A.σ i₁ (q₂ - 1) :=
              ⟨by omega, by have := h₂.2; rw [hR_i₀] at this; omega⟩
            exact A.row_weak i₁ (q₁ - 1) (q₂ - 1) (Nat.sub_le_sub_right hq 1) hm₁ hm₂
        · rw [ite_eq_right hk₀, ite_eq_right hk₀]
          exact A.row_weak k q₁ q₂ hq
            ⟨h₁.1, by have := h₁.2; rwa [hR_other k hk₁ hk₀] at this⟩
            ⟨h₂.1, by have := h₂.2; rwa [hR_other k hk₁ hk₀] at this⟩
    zeros := fun k q hkq ↦ by
      dsimp only [T']
      rw [inPermDiagram, not_and_or, not_le, not_lt] at hkq
      by_cases hk₁ : k = i₁
      · subst hk₁
        rw [ite_eq_left rfl]
        split_ifs with hq
        · refine A.zeros i₁ q fun hm ↦ ?_
          rcases hkq with h | h
          · exact absurd hm.1 (not_le.mpr h)
          · rw [hR_i₁] at h
            have := hm.2
            have := hfail.1.2
            omega
        · refine A.zeros i₀ (q + 1) fun hm ↦ ?_
          rcases hkq with h | h
          · omega
          · rw [hR_i₁] at h
            have := hm.2
            omega
      · rw [ite_eq_right hk₁]
        by_cases hk₀ : k = i₀
        · subst hk₀
          rw [ite_eq_left rfl]
          split_ifs with hq
          · refine A.zeros i₀ q fun hm ↦ ?_
            rcases hkq with h | h
            · exact absurd hm.1 (not_le.mpr h)
            · rw [hR_i₀] at h
              have := hm.2
              omega
          · refine A.zeros i₁ (q - 1) fun hm ↦ ?_
            rcases hkq with h | h
            · have := hfail.1.1
              omega
            · rw [hR_i₀] at h
              have := hm.2
              omega
        · rw [ite_eq_right hk₀]
          refine A.zeros k q fun hm ↦ ?_
          rcases hkq with h | h
          · exact absurd hm.1 (not_le.mpr h)
          · rw [hR_other k hk₁ hk₀] at h
            exact absurd hm.2 (not_lt.mpr h) }

private theorem swapFailureAux_failurePair_eq {ν μ : YoungDiagram} {a b : ℕ → ℕ} {n : ℕ}
    (ha : Monotone a) (hb : Monotone b)
    (A : FlaggedArray ν μ a b n) (hA : IsFailing A) :
    ∃ hA' : IsFailing (swapFailureAux ha hb A hA),
      failurePair (swapFailureAux ha hb A hA) hA' = failurePair A hA := by
  let A' := swapFailureAux ha hb A hA
  let i₀ := (failurePair A hA).1
  let j₀ := (failurePair A hA).2
  have hspec := failurePair_spec A hA
  have hfail : IsFailure A i₀ j₀ := hspec.1
  have hmin : ∀ i j, IsFailure A i j → j₀ ≤ j := hspec.2.1
  have hmax : ∀ i, IsFailure A i j₀ → i ≤ i₀ := hspec.2.2
  have hpos : 0 < (i₀ : ℕ) := hfail.2.1
  let i₁ : Fin n := ⟨(i₀ : ℕ) - 1, by omega⟩
  have hi₁_lt : i₁ < i₀ := Fin.mk_lt_mk.mpr (by change ((i₀ : ℕ) - 1) < (i₀ : ℕ); omega)
  have hi₁_ne : i₁ ≠ i₀ := hi₁_lt.ne
  have hσ'_def : A'.σ = A.σ * Equiv.swap i₁ i₀ := rfl
  have hT'_def : ∀ k q, A'.T k q =
      if k = i₁ then (if q < j₀ then A.T i₁ q else A.T i₀ (q + 1))
      else if k = i₀ then (if q ≤ j₀ then A.T i₀ q else A.T i₁ (q - 1))
      else A.T k q := fun _ _ ↦ rfl
  have hR_other : ∀ k : Fin n, k ≠ i₁ → k ≠ i₀ →
      permRowEnd μ A'.σ k = permRowEnd μ A.σ k := by
    intro k hk₁ hk₀
    dsimp only [permRowEnd]
    rw [hσ'_def, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hk₁ hk₀]
  have hR_i₁ : permRowEnd μ A'.σ i₁ = permRowEnd μ A.σ i₀ - 1 := by
    dsimp only [permRowEnd]
    rw [hσ'_def, Equiv.Perm.mul_apply, Equiv.swap_apply_left]
    dsimp only [i₁, i₀]
    omega
  have hR_i₀ : permRowEnd μ A'.σ i₀ = permRowEnd μ A.σ i₁ + 1 := by
    dsimp only [permRowEnd]
    rw [hσ'_def, Equiv.Perm.mul_apply, Equiv.swap_apply_right]
    dsimp only [i₁, i₀]
    omega
  have hnu_i₁ : ν.rowLen i₁ ≤ j₀ := by
    rcases hfail.2.2 with ⟨_, hnnu⟩ | ⟨hin, _⟩
    · exact not_lt.mp (mt YoungDiagram.mem_iff_lt_rowLen.mpr hnnu)
    · exact hin.1
  have hj₀_le_R1 : (j₀ : ℤ) ≤ permRowEnd μ A.σ i₁ := by
    by_contra hlt
    have hlt' : permRowEnd μ A.σ i₁ < (j₀ : ℤ) := not_le.mp hlt
    have hleg1 := A.legit i₁
    let jstar : ℕ := (permRowEnd μ A.σ i₁).toNat
    have hnu_anti : ν.rowLen i₀ ≤ ν.rowLen i₁ := ν.rowLen_anti i₁ i₀ hi₁_lt.le
    have hmem0 : inPermDiagram ν μ A.σ i₀ jstar :=
      ⟨hnu_anti.trans (by omega), by have := hfail.1.2; omega⟩
    have hnmem1 : ¬ inPermDiagram ν μ A.σ i₁ jstar := fun hm ↦ by have := hm.2; omega
    have hnnu1 : ((i₁ : ℕ), jstar) ∉ ν :=
      fun h ↦ absurd (YoungDiagram.mem_iff_lt_rowLen.mp h) (by omega)
    have := hmin i₀ jstar ⟨hmem0, hpos, Or.inl ⟨hnmem1, hnnu1⟩⟩
    omega
  have hmem'_i₀ : inPermDiagram ν μ A'.σ i₀ j₀ := ⟨hfail.1.1, by rw [hR_i₀]; omega⟩
  have hnnu'_i₁ : ((i₁ : ℕ), j₀) ∉ ν :=
    fun h ↦ absurd (YoungDiagram.mem_iff_lt_rowLen.mp h) (by omega)
  have hfail' : IsFailure A' i₀ j₀ := by
    refine ⟨hmem'_i₀, hpos, ?_⟩
    have hi'eq : (⟨(i₀ : ℕ) - 1, by omega⟩ : Fin n) = i₁ := Fin.ext rfl
    rw [hi'eq]
    by_cases hp1 : inPermDiagram ν μ A'.σ i₁ j₀
    · refine Or.inr ⟨hp1, ?_⟩
      have hTi₀ : A'.T i₀ j₀ = A.T i₀ j₀ := by
        rw [hT'_def, ite_eq_right hi₁_ne.symm, ite_eq_left rfl, ite_eq_left le_rfl]
      have hTi₁ : A'.T i₁ j₀ = A.T i₀ (j₀ + 1) := by
        rw [hT'_def, ite_eq_left rfl, ite_eq_right (lt_irrefl j₀)]
      rw [hTi₀, hTi₁]
      have hm_succ : inPermDiagram ν μ A.σ i₀ (j₀ + 1) :=
        ⟨by have := hfail.1.1; omega, by have := hp1.2; rw [hR_i₁] at this; omega⟩
      exact A.row_weak i₀ j₀ (j₀ + 1) (Nat.le_succ j₀) hfail.1 hm_succ
    · exact Or.inl ⟨hp1, hnnu'_i₁⟩
  have hA' : IsFailing A' := ⟨i₀, j₀, hfail'⟩
  refine ⟨hA', failurePair_unique A' hA' i₀ j₀ hfail' ?_ ?_⟩
  · intro i j hij
    by_contra hlt
    have hj_lt : j < j₀ := not_le.mp hlt
    have hdiag_lt : ∀ k : Fin n, inPermDiagram ν μ A'.σ k j ↔ inPermDiagram ν μ A.σ k j := by
      intro k
      by_cases hk₁ : k = i₁
      · subst hk₁
        simp only [inPermDiagram, hR_i₁]
        have := hfail.1.2
        omega
      · by_cases hk₀ : k = i₀
        · subst hk₀
          simp only [inPermDiagram, hR_i₀]
          have := hfail.1.2
          omega
        · simp only [inPermDiagram, hR_other k hk₁ hk₀]
    have hT_lt : ∀ k : Fin n, A'.T k j = A.T k j := by
      intro k
      rw [hT'_def]
      by_cases hk₁ : k = i₁
      · rw [ite_eq_left hk₁, ite_eq_left hj_lt, hk₁]
      · rw [ite_eq_right hk₁]
        by_cases hk₀ : k = i₀
        · rw [ite_eq_left hk₀, ite_eq_left hj_lt.le, hk₀]
        · rw [ite_eq_right hk₀]
    have hfail_orig : IsFailure A i j := by
      refine ⟨(hdiag_lt i).mp hij.1, hij.2.1, ?_⟩
      rcases hij.2.2 with ⟨hnin, hnnu⟩ | ⟨hin, hle⟩
      · exact Or.inl ⟨mt (hdiag_lt _).mpr hnin, hnnu⟩
      · refine Or.inr ⟨(hdiag_lt _).mp hin, ?_⟩
        rwa [← hT_lt i, ← hT_lt _]
    exact absurd (hmin i j hfail_orig) (not_le.mpr hj_lt)
  · intro i hij
    by_contra hlt
    have hi_gt : i₀ < i := not_le.mp hlt
    have hi_ne₁ : i ≠ i₁ := (hi₁_lt.trans hi_gt).ne'
    have hi_ne₀ : i ≠ i₀ := hi_gt.ne'
    have hmem_orig : inPermDiagram ν μ A.σ i j₀ :=
      ⟨hij.1.1, by have := hij.1.2; rwa [hR_other i hi_ne₁ hi_ne₀] at this⟩
    have hTi : A'.T i j₀ = A.T i j₀ := by
      rw [hT'_def, ite_eq_right hi_ne₁, ite_eq_right hi_ne₀]
    let i' : Fin n := ⟨(i : ℕ) - 1, by omega⟩
    have hi'eq : (⟨(i : ℕ) - 1, by omega⟩ : Fin n) = i' := Fin.ext rfl
    by_cases hi'0 : i' = i₀
    · have hp' : inPermDiagram ν μ A'.σ i' j₀ := hi'0 ▸ hmem'_i₀
      have hTi' : A'.T i' j₀ = A.T i₀ j₀ := by
        rw [hi'0, hT'_def, ite_eq_right hi₁_ne.symm, ite_eq_left rfl, ite_eq_left le_rfl]
      rcases hij.2.2 with ⟨hnin, _⟩ | ⟨_, hle⟩
      · rw [hi'eq] at hnin
        exact hnin hp'
      · rw [hi'eq, hTi, hTi'] at hle
        have hfail_orig : IsFailure A i j₀ := by
          refine ⟨hmem_orig, hij.2.1, Or.inr ?_⟩
          rw [hi'eq, hi'0]
          exact ⟨hfail.1, hle⟩
        exact absurd (hmax i hfail_orig) (not_le.mpr hi_gt)
    · have hi'1 : i' ≠ i₁ := by
        intro heq
        have h1 : (i' : ℕ) = (i₁ : ℕ) := congrArg Fin.val heq
        have h2 : (i₀ : ℕ) < (i : ℕ) := hi_gt
        dsimp only [i', i₁, i₀] at h1 h2
        omega
      have hdiag_i' : inPermDiagram ν μ A'.σ i' j₀ ↔ inPermDiagram ν μ A.σ i' j₀ := by
        simp only [inPermDiagram, hR_other i' hi'1 hi'0]
      have hTi' : A'.T i' j₀ = A.T i' j₀ := by
        rw [hT'_def, ite_eq_right hi'1, ite_eq_right hi'0]
      have hfail_orig : IsFailure A i j₀ := by
        refine ⟨hmem_orig, hij.2.1, ?_⟩
        rw [hi'eq]
        rcases hij.2.2 with ⟨hnin, hnnu⟩ | ⟨hin, hle⟩
        · rw [hi'eq] at hnin
          exact Or.inl ⟨mt hdiag_i'.mpr hnin, hnnu⟩
        · rw [hi'eq] at hin hle
          refine Or.inr ⟨hdiag_i'.mp hin, ?_⟩
          rwa [← hTi, ← hTi']
      exact absurd (hmax i hfail_orig) (not_le.mpr hi_gt)

private theorem swapFailureAux_invol {ν μ : YoungDiagram} {a b : ℕ → ℕ} {n : ℕ}
    (ha : Monotone a) (hb : Monotone b)
    (A : FlaggedArray ν μ a b n) (hA : IsFailing A)
    (hA' : IsFailing (swapFailureAux ha hb A hA)) :
    swapFailureAux ha hb (swapFailureAux ha hb A hA) hA' = A := by
  let A' := swapFailureAux ha hb A hA
  obtain ⟨hA'', hp⟩ := swapFailureAux_failurePair_eq ha hb A hA
  have hp' : failurePair A' hA' = failurePair A hA := hp
  let i₀ := (failurePair A hA).1
  let j₀ := (failurePair A hA).2
  have hpos : 0 < (i₀ : ℕ) := (failurePair_spec A hA).1.2.1
  let i₁ : Fin n := ⟨(i₀ : ℕ) - 1, by omega⟩
  have hi₁_ne : i₁ ≠ i₀ :=
    Fin.ne_of_lt (Fin.mk_lt_mk.mpr (by change ((i₀ : ℕ) - 1) < (i₀ : ℕ); omega))
  have hi₀_eq : (failurePair A' hA').1 = i₀ := congrArg Prod.fst hp'
  have hj₀_eq : (failurePair A' hA').2 = j₀ := congrArg Prod.snd hp'
  have hi₁_eq : (⟨((failurePair A' hA').1 : ℕ) - 1,
      by have := (failurePair_spec A' hA').1.2.1; omega⟩ : Fin n) = i₁ :=
    Fin.ext (by simp [i₁, i₀, hi₀_eq])
  have hσ'_def : A'.σ = A.σ * Equiv.swap i₁ i₀ := rfl
  have hσ''_def : (swapFailureAux ha hb A' hA').σ =
      A'.σ * Equiv.swap ⟨((failurePair A' hA').1 : ℕ) - 1,
        by have := (failurePair_spec A' hA').1.2.1; omega⟩ (failurePair A' hA').1 := rfl
  have hT'_def : ∀ k q, A'.T k q =
      if k = i₁ then (if q < j₀ then A.T i₁ q else A.T i₀ (q + 1))
      else if k = i₀ then (if q ≤ j₀ then A.T i₀ q else A.T i₁ (q - 1))
      else A.T k q := fun _ _ ↦ rfl
  have hT''_def : ∀ k q, (swapFailureAux ha hb A' hA').T k q =
      if k = i₁ then (if q < j₀ then A'.T i₁ q else A'.T i₀ (q + 1))
      else if k = i₀ then (if q ≤ j₀ then A'.T i₀ q else A'.T i₁ (q - 1))
      else A'.T k q := fun k q ↦ by
    change (if k = ⟨((failurePair A' hA').1 : ℕ) - 1, _⟩ then
        if q < (failurePair A' hA').2 then A'.T ⟨((failurePair A' hA').1 : ℕ) - 1, _⟩ q
        else A'.T (failurePair A' hA').1 (q + 1)
      else if k = (failurePair A' hA').1 then
        if q ≤ (failurePair A' hA').2 then A'.T (failurePair A' hA').1 q
        else A'.T ⟨((failurePair A' hA').1 : ℕ) - 1, _⟩ (q - 1)
      else A'.T k q) = _
    rw [hi₁_eq, hi₀_eq, hj₀_eq]
  refine FlaggedArray.ext ?_ ?_
  · rw [hσ''_def, hi₁_eq, hi₀_eq, hσ'_def, mul_assoc, Equiv.swap_mul_self, mul_one]
  · ext k q
    rw [hT''_def]
    by_cases hk₁ : k = i₁
    · subst hk₁
      rw [ite_eq_left rfl]
      split_ifs with hq1
      · rw [hT'_def, ite_eq_left rfl, ite_eq_left hq1]
      · rw [hT'_def, ite_eq_right hi₁_ne.symm, ite_eq_left rfl, ite_eq_right (by omega)]
        congr 1
    · rw [ite_eq_right hk₁]
      by_cases hk₀ : k = i₀
      · subst hk₀
        rw [ite_eq_left rfl]
        split_ifs with hq1
        · rw [hT'_def, ite_eq_right hi₁_ne.symm, ite_eq_left rfl, ite_eq_left hq1]
        · rw [hT'_def, ite_eq_left rfl, ite_eq_right (by omega)]
          congr 1
          omega
      · rw [ite_eq_right hk₀, hT'_def, ite_eq_right hk₁, ite_eq_right hk₀]

private theorem swapFailureAux_ne {ν μ : YoungDiagram} {a b : ℕ → ℕ} {n : ℕ}
    (ha : Monotone a) (hb : Monotone b)
    (A : FlaggedArray ν μ a b n) (hA : IsFailing A) :
    swapFailureAux ha hb A hA ≠ A := by
  intro heq
  have hσ := congrArg FlaggedArray.σ heq
  dsimp only [swapFailureAux] at hσ
  let i₀ := (failurePair A hA).1
  have hpos : 0 < (i₀ : ℕ) := (failurePair_spec A hA).1.2.1
  let i₁ : Fin n := ⟨(i₀ : ℕ) - 1, by omega⟩
  have hne : i₁ ≠ i₀ := Fin.ne_of_lt (Fin.mk_lt_mk.mpr (by change ((i₀ : ℕ) - 1) < (i₀ : ℕ); omega))
  have hσ' : A.σ * Equiv.swap i₁ i₀ = A.σ := hσ
  have hswap : Equiv.swap i₁ i₀ = 1 := mul_left_cancel (hσ'.trans (mul_one A.σ).symm)
  have hswap' := congrFun (congrArg DFunLike.coe hswap) i₁
  simp [hne.symm] at hswap'

private theorem arrayWeight_add_swapFailureAux {R : Type*} [CommRing R] (u : ℤ → ℤ → R)
    {ν μ : YoungDiagram} {a b : ℕ → ℕ} {n : ℕ}
    (ha : Monotone a) (hb : Monotone b)
    (A : FlaggedArray ν μ a b n) (hA : IsFailing A) :
    arrayWeight u A + arrayWeight u (swapFailureAux ha hb A hA) = 0 := by
  let A' := swapFailureAux ha hb A hA
  let i₀ := (failurePair A hA).1
  let j₀ := (failurePair A hA).2
  have hspec := failurePair_spec A hA
  have hfail : IsFailure A i₀ j₀ := hspec.1
  have hmin : ∀ i j, IsFailure A i j → j₀ ≤ j := hspec.2.1
  have hpos : 0 < (i₀ : ℕ) := hfail.2.1
  let i₁ : Fin n := ⟨(i₀ : ℕ) - 1, by omega⟩
  have hi₁_lt : i₁ < i₀ := Fin.mk_lt_mk.mpr (by change ((i₀ : ℕ) - 1) < (i₀ : ℕ); omega)
  have hi₁_ne : i₁ ≠ i₀ := hi₁_lt.ne
  have hσ'_def : A'.σ = A.σ * Equiv.swap i₁ i₀ := rfl
  have hT'_def : ∀ k q, A'.T k q =
      if k = i₁ then (if q < j₀ then A.T i₁ q else A.T i₀ (q + 1))
      else if k = i₀ then (if q ≤ j₀ then A.T i₀ q else A.T i₁ (q - 1))
      else A.T k q := fun _ _ ↦ rfl
  have hsign : ((Equiv.Perm.sign A'.σ : ℤ) : R) = - ((Equiv.Perm.sign A.σ : ℤ) : R) := by
    rw [hσ'_def, Equiv.Perm.sign_mul, Equiv.Perm.sign_swap hi₁_ne, mul_neg_one, Units.val_neg,
      Int.cast_neg]
  have hnu_i₁ : ν.rowLen i₁ ≤ j₀ := by
    rcases hfail.2.2 with ⟨_, hnnu⟩ | ⟨hin, _⟩
    · exact not_lt.mp (mt YoungDiagram.mem_iff_lt_rowLen.mpr hnnu)
    · exact hin.1
  have hj₀_le_R1 : (j₀ : ℤ) ≤ permRowEnd μ A.σ i₁ := by
    by_contra hlt
    have hlt' : permRowEnd μ A.σ i₁ < (j₀ : ℤ) := not_le.mp hlt
    have hleg1 := A.legit i₁
    let jstar : ℕ := (permRowEnd μ A.σ i₁).toNat
    have hnu_anti : ν.rowLen i₀ ≤ ν.rowLen i₁ := ν.rowLen_anti i₁ i₀ hi₁_lt.le
    have hmem0 : inPermDiagram ν μ A.σ i₀ jstar :=
      ⟨hnu_anti.trans (by omega), by have := hfail.1.2; omega⟩
    have hnmem1 : ¬ inPermDiagram ν μ A.σ i₁ jstar := fun hm ↦ by have := hm.2; omega
    have hnnu1 : ((i₁ : ℕ), jstar) ∉ ν :=
      fun h ↦ absurd (YoungDiagram.mem_iff_lt_rowLen.mp h) (by omega)
    have := hmin i₀ jstar ⟨hmem0, hpos, Or.inl ⟨hnmem1, hnnu1⟩⟩
    omega
  have hR_other : ∀ k : Fin n, k ≠ i₁ → k ≠ i₀ →
      permRowEnd μ A'.σ k = permRowEnd μ A.σ k := by
    intro k hk₁ hk₀
    dsimp only [permRowEnd]
    rw [hσ'_def, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hk₁ hk₀]
  have hR_i₁ : permRowEnd μ A'.σ i₁ = permRowEnd μ A.σ i₀ - 1 := by
    dsimp only [permRowEnd]
    rw [hσ'_def, Equiv.Perm.mul_apply, Equiv.swap_apply_left]
    dsimp only [i₁, i₀]
    omega
  have hR_i₀ : permRowEnd μ A'.σ i₀ = permRowEnd μ A.σ i₁ + 1 := by
    dsimp only [permRowEnd]
    rw [hσ'_def, Equiv.Perm.mul_apply, Equiv.swap_apply_right]
    dsimp only [i₁, i₀]
    omega
  let rowProd : FlaggedArray ν μ a b n → Fin n → R := fun B k ↦
    ∏ q ∈ Finset.Ico (ν.rowLen k) (permRowEnd μ B.σ k).toNat,
      u (B.T k q : ℤ) ((q : ℤ) - (k : ℤ))
  have hprod_other : ∀ k ∈ (Finset.univ.erase i₁).erase i₀, rowProd A' k = rowProd A k := by
    intro k hk
    rw [Finset.mem_erase, Finset.mem_erase] at hk
    obtain ⟨hk₀, hk₁, _⟩ := hk
    dsimp only [rowProd]
    rw [hR_other k hk₁ hk₀]
    refine Finset.prod_congr rfl fun q _ ↦ ?_
    have hT : A'.T k q = A.T k q := by
      rw [hT'_def, ite_eq_right hk₁, ite_eq_right hk₀]
    rw [hT]
  have hsplit_1 :
      rowProd A i₁ =
        (∏ q ∈ Finset.Ico (ν.rowLen i₁) j₀, u (A.T i₁ q : ℤ) ((q : ℤ) - (i₁ : ℤ))) *
        (∏ q ∈ Finset.Ico j₀ (permRowEnd μ A.σ i₁).toNat,
          u (A.T i₁ q : ℤ) ((q : ℤ) - (i₁ : ℤ))) := by
    rw [← Finset.prod_union (Finset.Ico_disjoint_Ico_consecutive _ _ _),
      Finset.Ico_union_Ico_eq_Ico hnu_i₁ (by omega)]
  have hsplit_1' :
      rowProd A' i₁ =
        (∏ q ∈ Finset.Ico (ν.rowLen i₁) j₀, u (A'.T i₁ q : ℤ) ((q : ℤ) - (i₁ : ℤ))) *
        (∏ q ∈ Finset.Ico j₀ (permRowEnd μ A'.σ i₁).toNat,
          u (A'.T i₁ q : ℤ) ((q : ℤ) - (i₁ : ℤ))) := by
    rw [← Finset.prod_union (Finset.Ico_disjoint_Ico_consecutive _ _ _),
      Finset.Ico_union_Ico_eq_Ico hnu_i₁ (by have := hfail.1.2; omega)]
  have hsplit_0 :
      rowProd A i₀ =
        (∏ q ∈ Finset.Ico (ν.rowLen i₀) (j₀ + 1), u (A.T i₀ q : ℤ) ((q : ℤ) - (i₀ : ℤ))) *
        (∏ q ∈ Finset.Ico (j₀ + 1) (permRowEnd μ A.σ i₀).toNat,
          u (A.T i₀ q : ℤ) ((q : ℤ) - (i₀ : ℤ))) := by
    rw [← Finset.prod_union (Finset.Ico_disjoint_Ico_consecutive _ _ _),
      Finset.Ico_union_Ico_eq_Ico (by have := hfail.1.1; omega) (by have := hfail.1.2; omega)]
  have hsplit_0' :
      rowProd A' i₀ =
        (∏ q ∈ Finset.Ico (ν.rowLen i₀) (j₀ + 1), u (A'.T i₀ q : ℤ) ((q : ℤ) - (i₀ : ℤ))) *
        (∏ q ∈ Finset.Ico (j₀ + 1) (permRowEnd μ A'.σ i₀).toNat,
          u (A'.T i₀ q : ℤ) ((q : ℤ) - (i₀ : ℤ))) := by
    rw [← Finset.prod_union (Finset.Ico_disjoint_Ico_consecutive _ _ _),
      Finset.Ico_union_Ico_eq_Ico (by have := hfail.1.1; omega) (by omega)]
  have hL1 :
      ∏ q ∈ Finset.Ico (ν.rowLen i₁) j₀, u (A'.T i₁ q : ℤ) ((q : ℤ) - (i₁ : ℤ)) =
      ∏ q ∈ Finset.Ico (ν.rowLen i₁) j₀, u (A.T i₁ q : ℤ) ((q : ℤ) - (i₁ : ℤ)) := by
    refine Finset.prod_congr rfl fun q hq ↦ ?_
    rw [Finset.mem_Ico] at hq
    have hT : A'.T i₁ q = A.T i₁ q := by rw [hT'_def, ite_eq_left rfl, ite_eq_left hq.2]
    rw [hT]
  have hL0 :
      ∏ q ∈ Finset.Ico (ν.rowLen i₀) (j₀ + 1), u (A'.T i₀ q : ℤ) ((q : ℤ) - (i₀ : ℤ)) =
      ∏ q ∈ Finset.Ico (ν.rowLen i₀) (j₀ + 1), u (A.T i₀ q : ℤ) ((q : ℤ) - (i₀ : ℤ)) := by
    refine Finset.prod_congr rfl fun q hq ↦ ?_
    rw [Finset.mem_Ico] at hq
    have hT : A'.T i₀ q = A.T i₀ q := by
      rw [hT'_def, ite_eq_right hi₁_ne.symm, ite_eq_left rfl, ite_eq_left (Nat.lt_succ_iff.mp hq.2)]
    rw [hT]
  have hR10 :
      ∏ q ∈ Finset.Ico j₀ (permRowEnd μ A'.σ i₁).toNat, u (A'.T i₁ q : ℤ) ((q : ℤ) - (i₁ : ℤ)) =
      ∏ q ∈ Finset.Ico (j₀ + 1) (permRowEnd μ A.σ i₀).toNat,
        u (A.T i₀ q : ℤ) ((q : ℤ) - (i₀ : ℤ)) := by
    refine Finset.prod_bij (fun q _ ↦ q + 1) ?_ ?_ ?_ ?_
    · intro q hq
      rw [Finset.mem_Ico] at hq ⊢
      omega
    · intro q₁ _ q₂ _ h
      omega
    · intro q hq
      rw [Finset.mem_Ico] at hq
      exact ⟨q - 1, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro q hq
      rw [Finset.mem_Ico] at hq
      have hT : A'.T i₁ q = A.T i₀ (q + 1) := by
        rw [hT'_def, ite_eq_left rfl, ite_eq_right (not_lt.mpr hq.1)]
      have harg : (q : ℤ) - (i₁ : ℤ) = ((q + 1 : ℕ) : ℤ) - (i₀ : ℤ) := by
        dsimp only [i₁, i₀]
        push_cast
        omega
      rw [hT, harg]
  have hR01 :
      ∏ q ∈ Finset.Ico j₀ (permRowEnd μ A.σ i₁).toNat, u (A.T i₁ q : ℤ) ((q : ℤ) - (i₁ : ℤ)) =
      ∏ q ∈ Finset.Ico (j₀ + 1) (permRowEnd μ A'.σ i₀).toNat,
        u (A'.T i₀ q : ℤ) ((q : ℤ) - (i₀ : ℤ)) := by
    refine Finset.prod_bij (fun q _ ↦ q + 1) ?_ ?_ ?_ ?_
    · intro q hq
      rw [Finset.mem_Ico] at hq ⊢
      omega
    · intro q₁ _ q₂ _ h
      omega
    · intro q hq
      rw [Finset.mem_Ico] at hq
      exact ⟨q - 1, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro q hq
      rw [Finset.mem_Ico] at hq
      have hT : A'.T i₀ (q + 1) = A.T i₁ q := by
        rw [hT'_def, ite_eq_right hi₁_ne.symm, ite_eq_left rfl,
          ite_eq_right (show ¬ (q + 1 ≤ j₀) from by omega), Nat.add_sub_cancel]
      have harg : (q : ℤ) - (i₁ : ℤ) = ((q + 1 : ℕ) : ℤ) - (i₀ : ℤ) := by
        dsimp only [i₁, i₀]
        push_cast
        omega
      rw [hT, harg]
  have hpair_prod : rowProd A' i₁ * rowProd A' i₀ = rowProd A i₁ * rowProd A i₀ := by
    rw [hsplit_1', hsplit_0', hsplit_1, hsplit_0, hL1, hL0, hR10, ← hR01]
    ring
  have hfull_prod : (∏ k : Fin n, rowProd A' k) = ∏ k : Fin n, rowProd A k := by
    rw [← Finset.mul_prod_erase Finset.univ (rowProd A') (Finset.mem_univ i₁),
      ← Finset.mul_prod_erase (Finset.univ.erase i₁) (rowProd A')
        (Finset.mem_erase.mpr ⟨hi₁_ne.symm, Finset.mem_univ i₀⟩),
      ← Finset.mul_prod_erase Finset.univ (rowProd A) (Finset.mem_univ i₁),
      ← Finset.mul_prod_erase (Finset.univ.erase i₁) (rowProd A)
        (Finset.mem_erase.mpr ⟨hi₁_ne.symm, Finset.mem_univ i₀⟩),
      ← mul_assoc, ← mul_assoc, hpair_prod, Finset.prod_congr rfl hprod_other]
  dsimp only [arrayWeight]
  change ((Equiv.Perm.sign A.σ : ℤ) : R) * (∏ k : Fin n, rowProd A k) +
    ((Equiv.Perm.sign A'.σ : ℤ) : R) * (∏ k : Fin n, rowProd A' k) = 0
  rw [hsign, hfull_prod]
  ring

private noncomputable def swapFailure {ν μ : YoungDiagram} {a b : ℕ → ℕ} {n : ℕ}
    (ha : Monotone a) (hb : Monotone b) (A : FlaggedArray ν μ a b n) :
    FlaggedArray ν μ a b n := by
  classical
  exact if h : IsFailing A then swapFailureAux ha hb A h else A

private theorem sum_failing_arrayWeight_eq_zero {R : Type*} [CommRing R] (u : ℤ → ℤ → R)
    (n : ℕ) (ν μ : YoungDiagram) (a b : ℕ → ℕ)
    [DecidablePred (IsFailing (ν := ν) (μ := μ) (a := a) (b := b) (n := n))]
    (ha : Monotone a) (hb : Monotone b) :
    ∑ A ∈ Finset.univ.filter (IsFailing (ν := ν) (μ := μ) (a := a) (b := b) (n := n)),
      arrayWeight u A = 0 := by
  classical
  refine Finset.sum_involution
    (fun A _ ↦ swapFailure ha hb A)
    (fun A hA ↦ ?_)
    (fun A hA _ ↦ ?_)
    (fun A hA ↦ ?_)
    (fun A hA ↦ ?_)
  · have hf : IsFailing A := (Finset.mem_filter.mp hA).2
    dsimp only [swapFailure]
    split_ifs
    exact arrayWeight_add_swapFailureAux u ha hb A hf
  · have hf : IsFailing A := (Finset.mem_filter.mp hA).2
    dsimp only [swapFailure]
    split_ifs
    exact swapFailureAux_ne ha hb A hf
  · have hf : IsFailing A := (Finset.mem_filter.mp hA).2
    dsimp only [swapFailure]
    split_ifs
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, (swapFailureAux_failurePair_eq ha hb A hf).1⟩
  · have hf : IsFailing A := (Finset.mem_filter.mp hA).2
    obtain ⟨hf', _⟩ := swapFailureAux_failurePair_eq ha hb A hf
    have hinner : swapFailure ha hb A = swapFailureAux ha hb A hf := by
      dsimp only [swapFailure]
      split_ifs
      rfl
    rw [hinner]
    dsimp only [swapFailure]
    split_ifs
    exact swapFailureAux_invol ha hb A hf hf'

/-- **Doubly-flagged skew Jacobi--Trudi identity**: over any commutative ring `R`, for any
nested Young diagrams `ν ≤ μ` with `μ.colLen 0 ≤ n`, monotone row bounds `a, b : ℕ → ℕ`, and
arbitrary weight function `u : ℤ → ℤ → R`, the sum over doubly-flagged skew semistandard tableaux
`T : SkewFlaggedSSYT ν μ a b` of `∏ c ∈ μ.cells \ ν.cells, u (T.val c.1 c.2) (c.2 - c.1)` equals
the `n × n` determinant `det (skewGenH u (a j) (b i) (ν_j) (μ_i - i + j) j)`. -/
theorem skewFlaggedJacobiTrudi {R : Type*} [CommRing R] (u : ℤ → ℤ → R) (n : ℕ)
    {ν μ : YoungDiagram} (hνμ : ν ≤ μ) (hμ : μ.colLen 0 ≤ n) {a b : ℕ → ℕ}
    (ha : Monotone a) (hb : Monotone b) :
    ∑ T : YoungDiagram.SkewFlaggedSSYT ν μ a b,
      ∏ c ∈ μ.cells \ ν.cells, u (T.val c.1 c.2 : ℤ) ((c.2 : ℤ) - (c.1 : ℤ)) =
    Matrix.det (Matrix.of fun i j : Fin n ↦
      skewGenH u (a j.1) (b i.1) (ν.rowLen j.1 : ℤ)
        ((μ.rowLen i.1 : ℤ) - (i.1 : ℤ) + (j.1 : ℤ)) (j.1 : ℤ)) := by
  classical
  rw [det_eq_sum_arrayWeight,
    ← Finset.sum_filter_add_sum_filter_not Finset.univ
      (IsFailing (ν := ν) (μ := μ) (a := a) (b := b) (n := n)) (arrayWeight u),
    sum_failing_arrayWeight_eq_zero u n ν μ a b ha hb, zero_add]
  have hrhs :
      ∑ A ∈ Finset.univ.filter (fun A : FlaggedArray ν μ a b n ↦ ¬ IsFailing A),
        arrayWeight u A =
      ∑ A : {A : FlaggedArray ν μ a b n // ¬ IsFailing A}, arrayWeight u A.1 :=
    Finset.sum_subtype (Finset.univ.filter fun A : FlaggedArray ν μ a b n ↦ ¬ IsFailing A)
      (p := fun A : FlaggedArray ν μ a b n ↦ ¬ IsFailing A) (fun _ ↦ by simp) (arrayWeight u)
  rw [hrhs]
  refine (Fintype.sum_equiv (unfailingFlaggedArrayEquiv hνμ hμ a b)
    (fun A ↦ arrayWeight u A.1)
    (fun T ↦ ∏ c ∈ μ.cells \ ν.cells, u (T.val c.1 c.2 : ℤ) ((c.2 : ℤ) - (c.1 : ℤ)))
    fun A ↦ ?_).symm
  have hσ1 : A.1.σ = 1 := perm_eq_one_of_not_isFailing A.1 A.2
  dsimp only [arrayWeight]
  rw [hσ1, Equiv.Perm.sign_one, Units.val_one, Int.cast_one, one_mul]
  let S : Finset ((_ : Fin n) × ℕ) :=
    (Finset.univ : Finset (Fin n)).sigma fun i ↦ Finset.Ico (ν.rowLen i.1) (μ.rowLen i.1)
  have hS :
      (∏ i : Fin n, ∏ q ∈ Finset.Ico (ν.rowLen i) (permRowEnd μ 1 i).toNat,
        u (A.1.T i q : ℤ) ((q : ℤ) - (i : ℤ))) =
      ∏ x ∈ S, u (A.1.T x.1 x.2 : ℤ) ((x.2 : ℤ) - (x.1 : ℤ)) := by
    rw [Finset.prod_sigma]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    have hle : ν.rowLen i ≤ μ.rowLen i := YoungDiagram.rowLen_le_of_le hνμ i
    have htoNat : (permRowEnd μ 1 i).toNat = μ.rowLen i := by
      simp [permRowEnd]
    rw [htoNat]
  rw [hS]
  refine Finset.prod_bij (fun x _ ↦ ((x.1 : ℕ), x.2)) ?_ ?_ ?_ ?_
  · intro x hx
    rw [Finset.mem_sigma, Finset.mem_Ico] at hx
    rw [Finset.mem_sdiff, YoungDiagram.mem_cells, YoungDiagram.mem_cells,
      YoungDiagram.mem_iff_lt_rowLen, YoungDiagram.mem_iff_lt_rowLen]
    omega
  · intro x₁ _ x₂ _ h
    rcases Prod.mk.inj h with ⟨h1, h2⟩
    exact Sigma.ext (Fin.ext h1) (heq_of_eq h2)
  · intro c hc
    rw [Finset.mem_sdiff, YoungDiagram.mem_cells, YoungDiagram.mem_cells,
      YoungDiagram.mem_iff_lt_rowLen, YoungDiagram.mem_iff_lt_rowLen] at hc
    have hi : c.1 < n :=
      (YoungDiagram.lt_colLen_zero_of_mem (YoungDiagram.mem_iff_lt_rowLen.mpr hc.1)).trans_le hμ
    exact ⟨⟨⟨c.1, hi⟩, c.2⟩,
      Finset.mem_sigma.mpr ⟨Finset.mem_univ _, Finset.mem_Ico.mpr ⟨not_lt.mp hc.2, hc.1⟩⟩,
      Prod.ext rfl rfl⟩
  · intro x _
    simp only [unfailingFlaggedArrayEquiv, Equiv.coe_fn_mk]
    rw [← TauCeti.SkewSemistandardYoungTableau.entry_eq_coe]
    dsimp only
    rw [dite_eq_left x.1.isLt, Fin.eta]

/-! ### Straight-shape flagged Jacobi--Trudi and excited-diagram determinantal identities -/

/-- **Generalized straight-shape flagged Jacobi--Trudi identity**: over any commutative ring `R`,
for any Young diagram `μ` with `μ.colLen 0 ≤ n`, monotone row flagging `b : ℕ → ℕ`, and weight
`u : ℤ → ℤ → R`, the sum over `T : FlaggedSSYT μ b` of `∏ c ∈ μ.cells, u (T.val c.1 c.2)
(c.2 - c.1)` equals `det (genH u (b i) (μ_i - i + j) j)`. -/
theorem flaggedJacobiTrudi_gen {R : Type*} [CommRing R] (u : ℤ → ℤ → R) (n : ℕ)
    {μ : YoungDiagram} (hμ : μ.colLen 0 ≤ n) {b : ℕ → ℕ} (hb : Monotone b) :
    ∑ T : YoungDiagram.FlaggedSSYT μ b,
      ∏ c ∈ μ.cells, u (T.val c.1 c.2 : ℤ) ((c.2 : ℤ) - (c.1 : ℤ)) =
    Matrix.det (Matrix.of fun i j : Fin n ↦
      genH u (b i.1) ((μ.rowLen i.1 : ℤ) - (i.1 : ℤ) + (j.1 : ℤ)) (j.1 : ℤ)) := by
  have h := skewFlaggedJacobiTrudi u n (bot_le : ⊥ ≤ μ) hμ (a := fun _ ↦ 0) (b := b)
    monotone_const hb
  have hsum :
      ∑ T : YoungDiagram.FlaggedSSYT μ b,
        ∏ c ∈ μ.cells, u (T.val c.1 c.2 : ℤ) ((c.2 : ℤ) - (c.1 : ℤ)) =
      ∑ T : YoungDiagram.SkewFlaggedSSYT ⊥ μ (fun _ ↦ 0) b,
        ∏ c ∈ μ.cells \ (⊥ : YoungDiagram).cells,
          u (T.val c.1 c.2 : ℤ) ((c.2 : ℤ) - (c.1 : ℤ)) := by
    refine (Fintype.sum_equiv (YoungDiagram.SkewFlaggedSSYT.botEquiv μ b) _ _ fun T ↦ ?_).symm
    simp only [YoungDiagram.cells_bot, Finset.sdiff_empty]
    refine Finset.prod_congr rfl fun c _ ↦ ?_
    rw [YoungDiagram.SkewFlaggedSSYT.botEquiv_apply]
  rw [hsum, h]
  simp only [YoungDiagram.rowLen_bot, Nat.cast_zero, genH_def]

/-- **Double-alphabet flagged Jacobi--Trudi identity**: for any functions `x y : ℤ → R`, Young
diagram `μ` with `μ.colLen 0 ≤ n`, and monotone row flagging `b : ℕ → ℕ`, the sum over
`T : FlaggedSSYT μ b` of `∏ c ∈ μ.cells, (posSupportFun x (T c + 1) + posSupportFun y
(T c + c.2 - c.1 + 1))` equals `det (flagH x y (μ_i - i + j) (-j) (b i))`. -/
theorem flaggedJacobiTrudi {R : Type*} [CommRing R] (x y : ℤ → R) (n : ℕ)
    {μ : YoungDiagram} (hμ : μ.colLen 0 ≤ n) {b : ℕ → ℕ} (hb : Monotone b) :
    ∑ T : YoungDiagram.FlaggedSSYT μ b,
      ∏ c ∈ μ.cells,
        (posSupportFun x ((T.val c.1 c.2 : ℤ) + 1) +
          posSupportFun y ((T.val c.1 c.2 : ℤ) + (c.2 : ℤ) - (c.1 : ℤ) + 1)) =
    Matrix.det (Matrix.of fun i j : Fin n ↦
      flagH x y ((μ.rowLen i.1 : ℤ) - (i.1 : ℤ) + (j.1 : ℤ)) (-(j.1 : ℤ)) (b i.1)) := by
  let u : ℤ → ℤ → R := fun v k ↦ posSupportFun x (v + 1) + posSupportFun y (v + k + 1)
  rw [show (∑ T : YoungDiagram.FlaggedSSYT μ b, ∏ c ∈ μ.cells,
        (posSupportFun x ((T.val c.1 c.2 : ℤ) + 1) +
          posSupportFun y ((T.val c.1 c.2 : ℤ) + (c.2 : ℤ) - (c.1 : ℤ) + 1))) =
      ∑ T : YoungDiagram.FlaggedSSYT μ b, ∏ c ∈ μ.cells,
        u (T.val c.1 c.2 : ℤ) ((c.2 : ℤ) - (c.1 : ℤ)) by
    refine Finset.sum_congr rfl fun T _ ↦ Finset.prod_congr rfl fun c _ ↦ ?_
    dsimp only [u]
    ring_nf]
  rw [flaggedJacobiTrudi_gen u n hμ hb]
  congr 1
  ext i j
  simp only [Matrix.of_apply, flagH_def, neg_neg, u]

/-- **Excited-diagram flagged Jacobi--Trudi identity**: for any Young diagrams `lam, μ` with
`μ.colLen 0 ≤ n` and any functions `x y : ℤ → R`, the sum over excited diagrams
`E ∈ excitedDiagrams μ lam` of `∏ c ∈ E, (posSupportFun x (c.1 + 1) + posSupportFun y (c.2 + 1))`
equals `det (flagH x y (μ_i - i + j) (-j) (inducedFlagging lam μ i))`. -/
theorem sum_prod_excitedDiagrams_eq_det_flagH {R : Type*} [CommRing R] (x y : ℤ → R) (n : ℕ)
    (lam μ : YoungDiagram) (hμ : μ.colLen 0 ≤ n) :
    ∑ E ∈ PaperLib.YoungDiagram.excitedDiagrams μ lam,
      ∏ c ∈ E, (posSupportFun x ((c.1 : ℤ) + 1) + posSupportFun y ((c.2 : ℤ) + 1)) =
    Matrix.det (Matrix.of fun i j : Fin n ↦
      flagH x y ((μ.rowLen i.1 : ℤ) - (i.1 : ℤ) + (j.1 : ℤ))
        (-(j.1 : ℤ)) (YoungDiagram.inducedFlagging lam μ i.1)) := by
  rw [YoungDiagram.sum_prod_excitedDiagrams_eq_sum_flaggedSSYT μ lam
    (fun r s ↦ posSupportFun x ((r : ℤ) + 1) + posSupportFun y ((s : ℤ) + 1))]
  have hsum :
      ∑ T : YoungDiagram.FlaggedSSYT μ (YoungDiagram.inducedFlagging lam μ),
        ∏ c ∈ μ.cells,
          (posSupportFun x ((T.val c.1 c.2 : ℤ) + 1) +
            posSupportFun y (((T.val c.1 c.2 + c.2 - c.1 : ℕ) : ℤ) + 1)) =
      ∑ T : YoungDiagram.FlaggedSSYT μ (YoungDiagram.inducedFlagging lam μ),
        ∏ c ∈ μ.cells,
          (posSupportFun x ((T.val c.1 c.2 : ℤ) + 1) +
            posSupportFun y ((T.val c.1 c.2 : ℤ) + (c.2 : ℤ) - (c.1 : ℤ) + 1)) := by
    refine Finset.sum_congr rfl fun T _ ↦ Finset.prod_congr rfl fun c hc ↦ ?_
    have hle := YoungDiagram.FlaggedSSYT.le_entry T ((YoungDiagram.mem_cells _).mp hc)
    have hsub : ((T.val c.1 c.2 + c.2 - c.1 : ℕ) : ℤ) + 1 =
        (T.val c.1 c.2 : ℤ) + (c.2 : ℤ) - (c.1 : ℤ) + 1 := by
      omega
    rw [hsub]
  rw [hsum]
  exact flaggedJacobiTrudi x y n hμ (YoungDiagram.inducedFlagging_mono (lam := lam) (mu := μ))

/-! ### Concrete benchmark witness on `(4, 4, 3) / (3, 1)` -/

/-- Concrete `2 × 2` witness for `SymmetricFunction.sum_prod_excitedDiagrams_eq_det_flagH` on
`μ = (3, 1)`, `lam = (4, 4, 3)`, `x k = k`, `y k = 2 * k`: both the excited-diagram weight sum
across all `7` excited diagrams and the `2 × 2` `flagH` determinant evaluate to `8805`. -/
theorem sum_prod_excitedDiagrams_fourFourThree_threeOne_witness :
    ∑ E ∈ PaperLib.YoungDiagram.excitedDiagrams
        (YoungDiagram.ofRowLensFin ![3, 1] (Fin.antitone_iff_succ_le.mpr (by decide)))
        (YoungDiagram.ofRowLensFin ![4, 4, 3] (Fin.antitone_iff_succ_le.mpr (by decide))),
      ∏ c ∈ E, (posSupportFun (fun k : ℤ ↦ k) ((c.1 : ℤ) + 1) +
        posSupportFun (fun k : ℤ ↦ 2 * k) ((c.2 : ℤ) + 1)) = 8805 ∧
    (Matrix.of fun i j : Fin 2 ↦
      flagH (fun k : ℤ ↦ k) (fun k : ℤ ↦ 2 * k)
        (((YoungDiagram.ofRowLensFin ![3, 1]
            (Fin.antitone_iff_succ_le.mpr (by decide))).rowLen i.1 : ℤ) -
          (i.1 : ℤ) + (j.1 : ℤ))
        (-(j.1 : ℤ))
        (YoungDiagram.inducedFlagging
          (YoungDiagram.ofRowLensFin ![4, 4, 3] (Fin.antitone_iff_succ_le.mpr (by decide)))
          (YoungDiagram.ofRowLensFin ![3, 1] (Fin.antitone_iff_succ_le.mpr (by decide)))
          i.1)).det = 8805 := by
  let μ := YoungDiagram.ofRowLensFin ![3, 1] (Fin.antitone_iff_succ_le.mpr (by decide))
  let lam := YoungDiagram.ofRowLensFin ![4, 4, 3] (Fin.antitone_iff_succ_le.mpr (by decide))
  let x : ℤ → ℤ := fun k ↦ k
  let y : ℤ → ℤ := fun k ↦ 2 * k
  have hμ_col : μ.colLen 0 ≤ 2 :=
    (YoungDiagram.colLen_zero_ofRowLensFin_le ![3, 1] _).trans (by decide)
  have hmain := sum_prod_excitedDiagrams_eq_det_flagH x y 2 lam μ hμ_col
  have hsum :
      ∑ E ∈ PaperLib.YoungDiagram.excitedDiagrams μ lam,
        ∏ c ∈ E, (posSupportFun x ((c.1 : ℤ) + 1) + posSupportFun y ((c.2 : ℤ) + 1)) = 8805 := by
    rw [YoungDiagram.excitedDiagrams_fourFourThree_threeOne]
    simp only [posSupportFun_def]
    decide
  exact ⟨hsum, hmain.symm.trans hsum⟩

end SymmetricFunction
