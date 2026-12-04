/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.Equidistribution.Box.VanDerCorput
public import Mathlib.Algebra.MvPolynomial.Eval

import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.Monad

/-!
# Multivariate Weyl--Lawton Polynomial Equidistribution Theorem

This module proves the multivariate Weyl--Lawton theorem over symmetric boxes $[-N, N]^j$ for
real polynomials $P \in \mathbb{R}[X_1, \dots, X_j]$ via finite-difference degree reduction,
congruence dilation-shift splitting, and box van der Corput differencing, together with concrete
irrational, rational, and jointly equidistributed linear-pair witnesses. All results are
established unconditionally under standard Lean axioms.

## Main results

- `PaperLib.Real.isWellDistributedModOneBox_mvPolynomial_eval_iff`,
  `PaperLib.Real.isEquidistributedModOneBox_mvPolynomial_eval_iff`,
  `PaperLib.Real.tfae_mvPolynomial_eval_modOneBox`: multivariate Weyl--Lawton polynomial theorem.
- `PaperLib.Real.isWellDistributedModOneBox_linear_of_irrational`,
  `PaperLib.Real.isWellDistributedModOneBox_sqrtTwo_mul_add_half_sq`,
  `PaperLib.Real.not_isEquidistributedModOneBox_rat_mvPolynomial`,
  `PaperLib.Real.isJointlyEquidistributedModOneBox_linear_pair`: linear, quadratic, rational, and
  joint-pair witnesses.

## References

- H. Weyl, *Über die Gleichverteilung von Zahlen mod. Eins*, Math. Ann. **77** (1916), no. 3,
  313–352, DOI: `10.1007/bf01475864`.
- M. Drmota and R. F. Tichy, *Sequences, Discrepancies and Applications*, Lecture Notes in Math.,
  Springer, 1997, DOI: `10.1007/bfb0093404`.
- S. W. Graham and G. Kolesnik, *Van der Corput's Method of Exponential Sums*, Cambridge University
  Press, 1991, DOI: `10.1017/cbo9780511661976`.
- A. Carbery, M. Christ, and J. Wright, *Multidimensional van der Corput and sublevel set
  estimates*, J. Amer. Math. Soc. **12** (1999), no. 4, 981–1015,
  DOI: `10.1090/s0894-0347-99-00309-4`.
-/

public section

open Real

namespace PaperLib.Real

/-! ### Multivariate Polynomial Degree, Difference, and Dilation Helpers -/

private lemma sum_finsupp_eq {j : ℕ} (β : Fin j →₀ ℕ) :
    β.sum (fun _ e ↦ e) = ∑ i : Fin j, β i :=
  Finsupp.sum_fintype _ _ (fun _ ↦ rfl)

private lemma finsupp_eq_single_one_of_sum_eq_one {j : ℕ} {α : Fin j →₀ ℕ}
    (hα : ∑ i : Fin j, α i = 1) :
    ∃ i₀ : Fin j, α = Finsupp.single i₀ 1 := by
  obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Fin j, α i₀ ≠ 0 := by
    by_contra hall
    push Not at hall
    have hz : ∑ i : Fin j, α i = 0 := Finset.sum_eq_zero fun i _ ↦ hall i
    omega
  have hi1 : α i₀ = 1 := Nat.le_antisymm
    ((Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i₀)).trans hα.le)
    (Nat.pos_of_ne_zero hi₀)
  have hother : ∀ i ≠ i₀, α i = 0 := fun i hne ↦ by
    have hle : α i + α i₀ ≤ ∑ k : Fin j, α k := by
      rw [← Finset.add_sum_erase Finset.univ α (Finset.mem_univ i₀)]
      have hs := Finset.single_le_sum (f := fun k ↦ α k) (fun _ _ ↦ Nat.zero_le _)
        (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ i⟩)
      omega
    omega
  refine ⟨i₀, ?_⟩
  ext i
  by_cases hi : i = i₀
  · subst hi; simp [hi1]
  · simp [hi, hother i hi]

private lemma mvPolynomial_eq_affine_of_totalDegree_le_one {j : ℕ}
    {Q : MvPolynomial (Fin j) ℝ} (hdeg : Q.totalDegree ≤ 1) (x : Fin j → ℝ) :
    Q.eval x = Q.coeff 0 + ∑ i : Fin j, Q.coeff (Finsupp.single i 1) * x i := by
  classical
  have hsum : Q = MvPolynomial.C (Q.coeff 0) +
      ∑ i : Fin j, MvPolynomial.C (Q.coeff (Finsupp.single i 1)) * MvPolynomial.X i := by
    ext β
    rw [show (MvPolynomial.C (Q.coeff 0) + ∑ i : Fin j,
        MvPolynomial.C (Q.coeff (Finsupp.single i 1)) * MvPolynomial.X i).coeff β =
        (MvPolynomial.C (Q.coeff 0) : MvPolynomial (Fin j) ℝ).coeff β +
        (∑ i : Fin j,
          MvPolynomial.C (Q.coeff (Finsupp.single i 1)) * MvPolynomial.X i).coeff β from rfl,
      MvPolynomial.coeff_C, MvPolynomial.coeff_sum]
    simp_rw [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X]
    by_cases h0 : β = 0
    · subst h0
      have hne : ∀ i : Fin j, Finsupp.single i 1 ≠ (0 : Fin j →₀ ℕ) := fun _ ↦
        Finsupp.single_ne_zero.mpr one_ne_zero
      simp [hne]
    · by_cases hsupp : β ∈ Q.support
      · have hle : ∑ i : Fin j, β i ≤ 1 := by
          rw [← sum_finsupp_eq]; exact (MvPolynomial.le_totalDegree hsupp).trans hdeg
        have hpos : 0 < ∑ i : Fin j, β i := Nat.pos_of_ne_zero fun hz ↦ h0 <| by
          ext i
          exact Nat.le_zero.mp ((Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _)
            (Finset.mem_univ i)).trans hz.le)
        have heq1 : ∑ i : Fin j, β i = 1 := by omega
        obtain ⟨i₀, rfl⟩ := finsupp_eq_single_one_of_sum_eq_one heq1
        have hne0 : (0 : Fin j →₀ ℕ) ≠ Finsupp.single i₀ 1 :=
          (Finsupp.single_ne_zero.mpr one_ne_zero).symm
        simp [hne0, Finsupp.single_left_inj one_ne_zero]
      · have hnot : Q.coeff β = 0 := by simpa [MvPolynomial.mem_support_iff] using hsupp
        rw [hnot, ite_eq_right (fun h ↦ absurd h.symm h0), zero_add]
        refine (Finset.sum_eq_zero fun i _ ↦ ?_).symm
        by_cases hi : Finsupp.single i 1 = β
        · subst hi; simp [hnot]
        · simp [hi]
  conv_lhs => rw [hsum]
  simp [MvPolynomial.eval_add, MvPolynomial.eval_mul, MvPolynomial.eval_C, MvPolynomial.eval_X]

private lemma eval_bind₁ {j : ℕ} (f : Fin j → MvPolynomial (Fin j) ℝ)
    (P : MvPolynomial (Fin j) ℝ) (x : Fin j → ℝ) :
    (MvPolynomial.bind₁ f P).eval x = P.eval (fun i ↦ (f i).eval x) := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [map_add, hp, hq]
  | mul_X p i ih => simp [map_mul, ih]

private noncomputable def diffPoly {j : ℕ} (Q : MvPolynomial (Fin j) ℝ) (i₀ : Fin j) (d : ℕ) :
    MvPolynomial (Fin j) ℝ :=
  MvPolynomial.bind₁
    (fun i ↦ MvPolynomial.X i + if i = i₀ then MvPolynomial.C (d : ℝ) else 0) Q - Q

private lemma diffPoly_eval {j : ℕ} (Q : MvPolynomial (Fin j) ℝ) (i₀ : Fin j) (d : ℕ)
    (x : Fin j → ℝ) :
    (diffPoly Q i₀ d).eval x =
      Q.eval (fun i ↦ x i + if i = i₀ then (d : ℝ) else 0) - Q.eval x := by
  have hfun : (fun i : Fin j ↦
      (MvPolynomial.X i + if i = i₀ then MvPolynomial.C (d : ℝ) else 0).eval x) =
      fun i ↦ x i + if i = i₀ then (d : ℝ) else 0 := funext fun i ↦ by split_ifs <;> simp
  simp only [diffPoly, MvPolynomial.eval_sub, eval_bind₁, hfun]

private lemma monomial_eq_C_mul_prod_X_pow {j : ℕ} (β : Fin j →₀ ℕ) (c : ℝ) :
    MvPolynomial.monomial β c = MvPolynomial.C c * ∏ i : Fin j, MvPolynomial.X i ^ (β i) := by
  rw [MvPolynomial.monomial_eq,
    Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _ (by simp)]

private lemma totalDegree_finset_sum_le {ι : Type*} {j : ℕ} (s : Finset ι)
    (f : ι → MvPolynomial (Fin j) ℝ) :
    (∑ i ∈ s, f i).totalDegree ≤ s.sup fun i ↦ (f i).totalDegree := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a t ha ih =>
    rw [Finset.sum_insert ha, Finset.sup_insert]
    exact (MvPolynomial.totalDegree_add _ _).trans
      (max_le (le_max_left _ _) (ih.trans (le_max_right _ _)))

private lemma totalDegree_finset_prod_le {ι : Type*} {j : ℕ} (s : Finset ι)
    (f : ι → MvPolynomial (Fin j) ℝ) :
    (∏ i ∈ s, f i).totalDegree ≤ ∑ i ∈ s, (f i).totalDegree := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a t ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    exact (MvPolynomial.totalDegree_mul _ _).trans (add_le_add le_rfl ih)

private lemma diffPoly_monomial {j : ℕ} (β : Fin j →₀ ℕ) (c : ℝ) (i₀ : Fin j) (d : ℕ) :
    diffPoly (MvPolynomial.monomial β c) i₀ d =
      ∑ r ∈ Finset.range (β i₀),
        MvPolynomial.monomial (β - Finsupp.single i₀ (β i₀ - r))
          (c * ((d : ℝ) ^ (β i₀ - r) * ((β i₀).choose r : ℝ))) := by
  let f : Fin j → MvPolynomial (Fin j) ℝ :=
    fun i ↦ MvPolynomial.X i + if i = i₀ then MvPolynomial.C (d : ℝ) else 0
  have hbind : MvPolynomial.bind₁ f (MvPolynomial.monomial β c) =
      MvPolynomial.C c * (∏ i ∈ Finset.univ.erase i₀, MvPolynomial.X i ^ (β i)) *
        (MvPolynomial.X i₀ + MvPolynomial.C (d : ℝ)) ^ (β i₀) := by
    rw [monomial_eq_C_mul_prod_X_pow, map_mul, MvPolynomial.bind₁_C_right, map_prod]
    simp_rw [map_pow, MvPolynomial.bind₁_X_right]
    rw [← Finset.prod_erase_mul Finset.univ _ (Finset.mem_univ i₀), mul_assoc]
    congr 2
    · refine Finset.prod_congr rfl fun i hi ↦ ?_
      simp [f, (Finset.mem_erase.mp hi).1]
    · simp [f]
  have hpow : (MvPolynomial.X i₀ + MvPolynomial.C (d : ℝ)) ^ (β i₀) =
      MvPolynomial.X i₀ ^ (β i₀) + ∑ r ∈ Finset.range (β i₀),
        MvPolynomial.C ((d : ℝ) ^ (β i₀ - r) * ((β i₀).choose r : ℝ)) *
          MvPolynomial.X i₀ ^ r := by
    rw [add_pow, Finset.sum_range_succ]
    simp only [Nat.sub_self, pow_zero, Nat.choose_self, Nat.cast_one, mul_one]
    rw [add_comm]
    congr 1
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    simp only [map_mul, map_natCast, map_pow]
    ring
  have hterm (r : ℕ) (hr : r < β i₀) :
      MvPolynomial.C c * (∏ i ∈ Finset.univ.erase i₀, MvPolynomial.X i ^ (β i)) *
          (MvPolynomial.C ((d : ℝ) ^ (β i₀ - r) * ((β i₀).choose r : ℝ)) *
            MvPolynomial.X i₀ ^ r) =
        MvPolynomial.monomial (β - Finsupp.single i₀ (β i₀ - r))
          (c * ((d : ℝ) ^ (β i₀ - r) * ((β i₀).choose r : ℝ))) := by
    let γ := β - Finsupp.single i₀ (β i₀ - r)
    have hγi : γ i₀ = r := by dsimp only [γ]; simp; omega
    have hγne : ∀ i ∈ Finset.univ.erase i₀, γ i = β i := fun i hi ↦ by
      dsimp only [γ]
      rw [Finsupp.tsub_apply, Finsupp.single_apply]
      simp [(Finset.mem_erase.mp hi).1.symm]
    have hprod_eq :
        ∏ i ∈ Finset.univ.erase i₀, (MvPolynomial.X i : MvPolynomial (Fin j) ℝ) ^ γ i =
          ∏ i ∈ Finset.univ.erase i₀, (MvPolynomial.X i : MvPolynomial (Fin j) ℝ) ^ β i :=
      Finset.prod_congr rfl fun i hi ↦ by rw [hγne i hi]
    rw [monomial_eq_C_mul_prod_X_pow γ,
      ← Finset.prod_erase_mul Finset.univ _ (Finset.mem_univ i₀), hγi, hprod_eq]
    simp only [map_mul]
    ring
  dsimp only [diffPoly]
  rw [show MvPolynomial.bind₁ (fun i ↦ MvPolynomial.X i +
      if i = i₀ then MvPolynomial.C (d : ℝ) else 0) (MvPolynomial.monomial β c) =
      MvPolynomial.bind₁ f (MvPolynomial.monomial β c) by rfl,
    hbind, hpow, mul_add, Finset.mul_sum]
  have htop : MvPolynomial.C c * (∏ i ∈ Finset.univ.erase i₀, MvPolynomial.X i ^ (β i)) *
      MvPolynomial.X i₀ ^ (β i₀) = MvPolynomial.monomial β c := by
    rw [monomial_eq_C_mul_prod_X_pow,
      ← Finset.prod_erase_mul Finset.univ _ (Finset.mem_univ i₀), mul_assoc]
  rw [htop, add_sub_cancel_left]
  exact Finset.sum_congr rfl fun r hr ↦ hterm r (Finset.mem_range.mp hr)

private lemma diffPoly_sum {j : ℕ} (Q : MvPolynomial (Fin j) ℝ) (i₀ : Fin j) (d : ℕ) :
    diffPoly Q i₀ d = ∑ β ∈ Q.support, ∑ r ∈ Finset.range (β i₀),
      MvPolynomial.monomial (β - Finsupp.single i₀ (β i₀ - r))
        (Q.coeff β * ((d : ℝ) ^ (β i₀ - r) * ((β i₀).choose r : ℝ))) := by
  have hQ : Q = ∑ β ∈ Q.support, MvPolynomial.monomial β (Q.coeff β) := Q.as_sum
  conv_lhs => rw [hQ]
  simp only [diffPoly, map_sum, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun β _ ↦ diffPoly_monomial β (Q.coeff β) i₀ d

private lemma totalDegree_diffPoly_le {j k : ℕ} {Q : MvPolynomial (Fin j) ℝ}
    (hdeg : Q.totalDegree ≤ k + 2) (i₀ : Fin j) (d : ℕ) :
    (diffPoly Q i₀ d).totalDegree ≤ k + 1 := by
  rw [diffPoly_sum]
  refine (totalDegree_finset_sum_le _ _).trans (Finset.sup_le fun β hβ ↦ ?_)
  refine (totalDegree_finset_sum_le _ _).trans (Finset.sup_le fun r hr ↦ ?_)
  refine (MvPolynomial.totalDegree_monomial_le _ _).trans ?_
  rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl)]
  have hle : ∑ i : Fin j, β i ≤ k + 2 := by
    rw [← sum_finsupp_eq]; exact (MvPolynomial.le_totalDegree hβ).trans hdeg
  have hrlt : r < β i₀ := Finset.mem_range.mp hr
  have hsum_sub : ∑ i : Fin j, (β - Finsupp.single i₀ (β i₀ - r)) i =
      (∑ i : Fin j, β i) - (β i₀ - r) := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₀),
      ← Finset.add_sum_erase Finset.univ β (Finset.mem_univ i₀)]
    have h1 : (β - Finsupp.single i₀ (β i₀ - r)) i₀ = r := by simp; omega
    have h2 : ∑ i ∈ Finset.univ.erase i₀, (β - Finsupp.single i₀ (β i₀ - r)) i =
        ∑ i ∈ Finset.univ.erase i₀, β i := Finset.sum_congr rfl fun i hi ↦ by
      rw [Finsupp.tsub_apply, Finsupp.single_apply]
      simp [(Finset.mem_erase.mp hi).1.symm]
    rw [h1, h2]
    have : β i₀ ≤ β i₀ + ∑ i ∈ Finset.univ.erase i₀, β i := Nat.le_add_right _ _
    omega
  change ∑ i : Fin j, (β - Finsupp.single i₀ (β i₀ - r)) i ≤ k + 1
  rw [hsum_sub]
  omega

private lemma coeff_diffPoly_sub_single {j k : ℕ} {Q : MvPolynomial (Fin j) ℝ}
    (hdeg : Q.totalDegree ≤ k + 2) {α : Fin j →₀ ℕ} (hα : ∑ i : Fin j, α i = k + 2)
    {i₀ : Fin j} (hi₀ : 1 ≤ α i₀) {d : ℕ} :
    (diffPoly Q i₀ d).coeff (α - Finsupp.single i₀ 1) =
      ((d * α i₀ : ℕ) : ℝ) * Q.coeff α := by
  let α' := α - Finsupp.single i₀ 1
  rw [diffPoly_sum, MvPolynomial.coeff_sum]
  simp_rw [MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
  have huniq : ∀ β ∈ Q.support, ∀ r ∈ Finset.range (β i₀),
      β - Finsupp.single i₀ (β i₀ - r) = α' ↔ β = α ∧ r = α i₀ - 1 := fun β hβ r hr ↦ by
    constructor
    · intro heq
      have hrlt : r < β i₀ := Finset.mem_range.mp hr
      have hother : ∀ i ≠ i₀, β i = α i := fun i hne ↦ by
        have h1 := congrArg (fun f : Fin j →₀ ℕ ↦ f i) heq
        simpa [α', Finsupp.tsub_apply, Finsupp.single_apply, hne.symm] using h1
      have hi₀eq : r = α i₀ - 1 := by
        have := congrArg (fun f : Fin j →₀ ℕ ↦ f i₀) heq
        simpa [α', show β i₀ - (β i₀ - r) = r by omega] using this
      have hβle : ∑ i : Fin j, β i ≤ k + 2 := by
        rw [← sum_finsupp_eq]; exact (MvPolynomial.le_totalDegree hβ).trans hdeg
      have hβi₀ : β i₀ = α i₀ := by
        have hsum_eq : ∑ i ∈ Finset.univ.erase i₀, β i = ∑ i ∈ Finset.univ.erase i₀, α i :=
          Finset.sum_congr rfl fun i hi ↦ hother i (Finset.mem_erase.mp hi).1
        rw [← Finset.add_sum_erase Finset.univ β (Finset.mem_univ i₀)] at hβle
        rw [← Finset.add_sum_erase Finset.univ α (Finset.mem_univ i₀)] at hα
        omega
      refine ⟨?_, hi₀eq⟩
      ext i
      by_cases hi : i = i₀
      · subst hi; exact hβi₀
      · exact hother i hi
    · rintro ⟨rfl, rfl⟩
      ext i
      by_cases hi : i = i₀
      · subst hi; dsimp only [α']; simp; omega
      · dsimp only [α']
        rw [Finsupp.tsub_apply, Finsupp.tsub_apply, Finsupp.single_apply]
        simp [Ne.symm hi]
  by_cases hαs : α ∈ Q.support
  · rw [Finset.sum_eq_single α]
    · rw [Finset.sum_eq_single (α i₀ - 1)]
      · have heq : α - Finsupp.single i₀ (α i₀ - (α i₀ - 1)) = α' :=
          (huniq α hαs (α i₀ - 1) (Finset.mem_range.mpr (by omega))).mpr ⟨rfl, rfl⟩
        split_ifs with h
        · rw [show α i₀ - (α i₀ - 1) = 1 by omega, pow_one,
            Nat.choose_symm (by omega : 1 ≤ α i₀), Nat.choose_one_right]
          push_cast; ring
        · exact absurd heq h
      · intro r hr hne
        split_ifs with h
        · exact absurd ((huniq α hαs r hr).mp h).2 hne
        · rfl
      · intro hnot; exfalso; exact hnot (Finset.mem_range.mpr (by omega))
    · intro β hβ hne
      refine Finset.sum_eq_zero fun r hr ↦ ?_
      split_ifs with h
      · exact absurd ((huniq β hβ r hr).mp h).1 hne
      · rfl
    · intro hnot; exact absurd hαs hnot
  · have hcz : Q.coeff α = 0 := by simpa [MvPolynomial.mem_support_iff] using hαs
    rw [hcz, mul_zero]
    refine Finset.sum_eq_zero fun β hβ ↦ Finset.sum_eq_zero fun r hr ↦ ?_
    have hne : β ≠ α := fun h ↦ by subst h; exact hαs hβ
    split_ifs with h
    · exact absurd ((huniq β hβ r hr).mp h).1 hne
    · rfl

private noncomputable def dilateShift {j : ℕ} (M : ℕ) (r : Fin j → ℕ)
    (P : MvPolynomial (Fin j) ℝ) : MvPolynomial (Fin j) ℝ :=
  MvPolynomial.bind₁
    (fun i ↦ MvPolynomial.C (M : ℝ) * MvPolynomial.X i + MvPolynomial.C (r i : ℝ)) P

private lemma dilateShift_eval {j : ℕ} (M : ℕ) (r : Fin j → ℕ) (P : MvPolynomial (Fin j) ℝ)
    (x : Fin j → ℝ) :
    (dilateShift M r P).eval x = P.eval (fun i ↦ (M : ℝ) * x i + (r i : ℝ)) := by
  simp [dilateShift, eval_bind₁]

private lemma totalDegree_dilateShift_le {j : ℕ} (M : ℕ) (r : Fin j → ℕ)
    (P : MvPolynomial (Fin j) ℝ) : (dilateShift M r P).totalDegree ≤ P.totalDegree := by
  conv_lhs => rw [show P = ∑ β ∈ P.support, MvPolynomial.monomial β (P.coeff β) from P.as_sum]
  rw [dilateShift, map_sum]
  refine (totalDegree_finset_sum_le _ _).trans (Finset.sup_le fun β hβ ↦ ?_)
  rw [monomial_eq_C_mul_prod_X_pow, map_mul, MvPolynomial.bind₁_C_right, map_prod]
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_
  rw [MvPolynomial.totalDegree_C, zero_add]
  refine (totalDegree_finset_prod_le _ _).trans ?_
  calc
    ∑ i : Fin j, (MvPolynomial.bind₁ _ (MvPolynomial.X i ^ β i)).totalDegree
        ≤ ∑ i : Fin j, β i := Finset.sum_le_sum fun i _ ↦ by
          rw [map_pow, MvPolynomial.bind₁_X_right]
          refine (MvPolynomial.totalDegree_pow _ _).trans ?_
          have hX : (MvPolynomial.X i : MvPolynomial (Fin j) ℝ).totalDegree ≤ 1 := by
            rw [MvPolynomial.totalDegree_X]
          have h1 : (MvPolynomial.C (M : ℝ) * MvPolynomial.X i +
              MvPolynomial.C (r i : ℝ)).totalDegree ≤ 1 :=
            (MvPolynomial.totalDegree_add _ _).trans (max_le
              ((MvPolynomial.totalDegree_mul _ _).trans (by
                rw [MvPolynomial.totalDegree_C, zero_add]; exact hX))
              (by rw [MvPolynomial.totalDegree_C]; exact Nat.zero_le _))
          nlinarith
    _ ≤ P.totalDegree := by rw [← sum_finsupp_eq]; exact MvPolynomial.le_totalDegree hβ

private lemma coeff_dilateShift_of_sum_eq {j L : ℕ} (M : ℕ) (r : Fin j → ℕ)
    {P : MvPolynomial (Fin j) ℝ} (hdeg : P.totalDegree ≤ L) {α : Fin j →₀ ℕ}
    (hα : ∑ i : Fin j, α i = L) :
    (dilateShift M r P).coeff α = (M : ℝ) ^ L * P.coeff α := by
  classical
  have hprod (β : Fin j →₀ ℕ) (hβ : β ∈ P.support) :
      (MvPolynomial.bind₁ (fun i ↦ MvPolynomial.C (M : ℝ) * MvPolynomial.X i +
          MvPolynomial.C (r i : ℝ)) (MvPolynomial.monomial β (P.coeff β))).coeff α =
        if β = α then (M : ℝ) ^ L * P.coeff α else 0 := by
    rw [monomial_eq_C_mul_prod_X_pow, map_mul, MvPolynomial.bind₁_C_right, map_prod]
    simp_rw [map_pow, MvPolynomial.bind₁_X_right, MvPolynomial.coeff_C_mul]
    let A : Fin j → MvPolynomial (Fin j) ℝ :=
      fun i ↦ MvPolynomial.C ((M : ℝ) ^ β i) * MvPolynomial.X i ^ β i
    let B : Fin j → MvPolynomial (Fin j) ℝ :=
      fun i ↦
        (MvPolynomial.C (M : ℝ) * MvPolynomial.X i + MvPolynomial.C (r i : ℝ)) ^ β i - A i
    have hAB : ∀ i : Fin j, (MvPolynomial.C (M : ℝ) * MvPolynomial.X i +
        MvPolynomial.C (r i : ℝ)) ^ β i = A i + B i := fun i ↦ by dsimp only [B]; ring
    have hB_deg : ∀ i : Fin j, B i = 0 ∨ (B i).totalDegree < β i := fun i ↦ by
      by_cases hbi : β i = 0
      · left; simp [B, A, hbi]
      · right; dsimp only [B, A]
        have hpow :
            (MvPolynomial.C (M : ℝ) * MvPolynomial.X i + MvPolynomial.C (r i : ℝ)) ^ β i =
              MvPolynomial.C ((M : ℝ) ^ β i) * MvPolynomial.X i ^ β i +
                ∑ k ∈ Finset.range (β i), (MvPolynomial.C (M : ℝ) * MvPolynomial.X i) ^ k *
                  MvPolynomial.C ((r i : ℝ) ^ (β i - k) * ((β i).choose k : ℝ)) := by
          rw [add_pow, Finset.sum_range_succ]
          simp only [Nat.sub_self, pow_zero, Nat.choose_self, Nat.cast_one, mul_one, mul_pow,
            ← map_pow]
          rw [add_comm]
          congr 1
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          have hch : ((β i).choose k : MvPolynomial (Fin j) ℝ) =
              MvPolynomial.C (((β i).choose k : ℕ) : ℝ) :=
            (map_natCast (MvPolynomial.C : ℝ →+* MvPolynomial (Fin j) ℝ) _).symm
          rw [hch, map_mul (MvPolynomial.C : ℝ →+* MvPolynomial (Fin j) ℝ)]
          ring
        rw [hpow, add_sub_cancel_left]
        refine (totalDegree_finset_sum_le _ _).trans_lt ?_
        rw [Finset.sup_lt_iff (Nat.pos_of_ne_zero hbi)]
        intro k hk
        refine (MvPolynomial.totalDegree_mul _ _).trans_lt ?_
        rw [MvPolynomial.totalDegree_C, add_zero]
        exact (MvPolynomial.totalDegree_pow _ _).trans_lt <| by
          have hklt : k < β i := Finset.mem_range.mp hk
          have hX : (MvPolynomial.X i : MvPolynomial (Fin j) ℝ).totalDegree ≤ 1 := by
            rw [MvPolynomial.totalDegree_X]
          have h1 : (MvPolynomial.C (M : ℝ) * MvPolynomial.X i).totalDegree ≤ 1 :=
            (MvPolynomial.totalDegree_mul _ _).trans (by
              rw [MvPolynomial.totalDegree_C, zero_add]; exact hX)
          nlinarith
    have hA_deg : ∀ i : Fin j, (A i).totalDegree ≤ β i := fun i ↦
      (MvPolynomial.totalDegree_mul _ _).trans (by
        rw [MvPolynomial.totalDegree_C, zero_add]
        exact (MvPolynomial.totalDegree_pow _ _).trans (by simp [MvPolynomial.totalDegree_X]))
    simp_rw [hAB, Finset.prod_add, MvPolynomial.coeff_sum]
    have hlow : ∀ t ∈ (Finset.univ : Finset (Fin j)).powerset, t ≠ Finset.univ →
        ((∏ i ∈ t, A i) * ∏ i ∈ Finset.univ \ t, B i).coeff α = 0 := fun t _ ht ↦ by
      obtain ⟨i₀, hi₀⟩ : (Finset.univ \ t).Nonempty := Finset.nonempty_iff_ne_empty.mpr fun he ↦
        ht (Finset.Subset.antisymm (Finset.subset_univ t) (Finset.sdiff_eq_empty_iff_subset.mp he))
      rcases hB_deg i₀ with hBz | hBlt
      · rw [← Finset.mul_prod_erase (Finset.univ \ t) B hi₀, hBz, zero_mul, mul_zero]; simp
      · have hdeg_lt : ((∏ i ∈ t, A i) * ∏ i ∈ Finset.univ \ t, B i).totalDegree < L := by
          have hmul_le : ((∏ i ∈ t, A i) * ∏ i ∈ Finset.univ \ t, B i).totalDegree ≤
              (∏ i ∈ t, A i).totalDegree + (∏ i ∈ Finset.univ \ t, B i).totalDegree :=
            MvPolynomial.totalDegree_mul _ _
          have hprod_A : (∏ i ∈ t, A i).totalDegree ≤ ∑ i ∈ t, (A i).totalDegree :=
            totalDegree_finset_prod_le _ _
          have hprod_B : (∏ i ∈ Finset.univ \ t, B i).totalDegree ≤
              ∑ i ∈ Finset.univ \ t, (B i).totalDegree := totalDegree_finset_prod_le _ _
          have hsum_B : ∑ i ∈ Finset.univ \ t, (B i).totalDegree < ∑ i ∈ Finset.univ \ t, β i :=
            Finset.sum_lt_sum (fun i _ ↦ by
              rcases hB_deg i with h0 | hlt
              · rw [h0, MvPolynomial.totalDegree_zero]; exact Nat.zero_le _
              · exact hlt.le) ⟨i₀, hi₀, hBlt⟩
          have hsum_A : ∑ i ∈ t, (A i).totalDegree ≤ ∑ i ∈ t, β i :=
            Finset.sum_le_sum fun i _ ↦ hA_deg i
          have hsum_β : (∑ i ∈ t, β i) + ∑ i ∈ Finset.univ \ t, β i = ∑ i : Fin j, β i := by
            rw [add_comm]; exact Finset.sum_sdiff (Finset.subset_univ t)
          have hβL : ∑ i : Fin j, β i ≤ L := by
            rw [← sum_finsupp_eq]; exact (MvPolynomial.le_totalDegree hβ).trans hdeg
          omega
        by_contra hnz
        have hmem : α ∈ ((∏ i ∈ t, A i) * ∏ i ∈ Finset.univ \ t, B i).support :=
          MvPolynomial.mem_support_iff.mpr hnz
        have := MvPolynomial.le_totalDegree hmem
        rw [sum_finsupp_eq, hα] at this
        omega
    rw [Finset.sum_eq_single Finset.univ]
    · simp only [Finset.sdiff_self, Finset.prod_empty, mul_one]
      have hAprod :
          (∏ i : Fin j, A i) = MvPolynomial.monomial β ((M : ℝ) ^ ∑ i : Fin j, β i) := by
        simp_rw [A, Finset.prod_mul_distrib, ← map_prod, Finset.prod_pow_eq_pow_sum]
        exact (monomial_eq_C_mul_prod_X_pow β _).symm
      rw [hAprod, MvPolynomial.coeff_monomial]
      split_ifs with h
      · subst h; rw [hα, mul_comm]
      · simp
    · intro t ht hne; exact hlow t ht hne
    · simp
  conv_lhs => rw [show P = ∑ β ∈ P.support, MvPolynomial.monomial β (P.coeff β) from P.as_sum]
  simp_rw [dilateShift, map_sum, MvPolynomial.coeff_sum]
  calc
    ∑ β ∈ P.support, (MvPolynomial.bind₁ (fun i ↦ MvPolynomial.C (M : ℝ) * MvPolynomial.X i +
        MvPolynomial.C (r i : ℝ)) (MvPolynomial.monomial β (P.coeff β))).coeff α
        = ∑ β ∈ P.support, (if β = α then (M : ℝ) ^ L * P.coeff α else 0) :=
          Finset.sum_congr rfl hprod
    _ = (M : ℝ) ^ L * P.coeff α := by
          by_cases hαs : α ∈ P.support
          · rw [Finset.sum_eq_single α
                (fun β _ hne ↦ by split_ifs with h <;> [exact absurd h hne; rfl])
                (fun h ↦ absurd hαs h)]
            split_ifs <;> [rfl; contradiction]
          · have hcz : P.coeff α = 0 := by simpa [MvPolynomial.mem_support_iff] using hαs
            rw [hcz, mul_zero]
            refine Finset.sum_eq_zero fun β hβ ↦ ?_
            split_ifs with h
            · subst h; exact absurd hβ hαs
            · rfl

private lemma mvPolynomial_split_filter {j : ℕ} (P : MvPolynomial (Fin j) ℝ)
    (p : (Fin j →₀ ℕ) → Prop) [DecidablePred p] :
    let P₀ : MvPolynomial (Fin j) ℝ :=
      ∑ β ∈ P.support.filter p, MvPolynomial.monomial β (P.coeff β)
    let P₁ : MvPolynomial (Fin j) ℝ :=
      ∑ β ∈ P.support.filter (fun β ↦ ¬ p β), MvPolynomial.monomial β (P.coeff β)
    P = P₀ + P₁ ∧
      (∀ β, p β → P₀.coeff β = P.coeff β ∧ P₁.coeff β = 0) ∧
      (∀ β, ¬ p β → P₀.coeff β = 0 ∧ P₁.coeff β = P.coeff β) ∧
      (∀ β ∈ P₀.support, β ∈ P.support ∧ p β) ∧
      (∀ β ∈ P₁.support, β ∈ P.support ∧ ¬ p β) := by
  classical
  dsimp only
  set P₀ : MvPolynomial (Fin j) ℝ :=
    ∑ β ∈ P.support.filter p, MvPolynomial.monomial β (P.coeff β)
  set P₁ : MvPolynomial (Fin j) ℝ :=
    ∑ β ∈ P.support.filter (fun β ↦ ¬ p β), MvPolynomial.monomial β (P.coeff β)
  have hcoeff_filt (q : (Fin j →₀ ℕ) → Prop) [DecidablePred q] (β : Fin j →₀ ℕ) :
      (∑ γ ∈ P.support.filter q, MvPolynomial.monomial γ (P.coeff γ)).coeff β =
        if β ∈ P.support ∧ q β then P.coeff β else 0 := by
    rw [MvPolynomial.coeff_sum]
    simp_rw [MvPolynomial.coeff_monomial]
    by_cases hmem : β ∈ P.support.filter q
    · have hmq := Finset.mem_filter.mp hmem
      rw [Finset.sum_eq_single β (fun γ _ hne ↦ ite_eq_right (fun h ↦ absurd h hne))
        (fun h ↦ absurd hmem h)]
      simp [hmq.1, hmq.2]
    · have hsum0 : ∑ γ ∈ P.support.filter q, (if γ = β then P.coeff γ else 0) = 0 :=
        Finset.sum_eq_zero fun γ hγ ↦ by
          split_ifs with h
          · subst h; exact absurd hγ hmem
          · rfl
      rw [hsum0, eq_comm, ite_eq_right_iff]
      intro ⟨hs, hq⟩
      exact absurd (Finset.mem_filter.mpr ⟨hs, hq⟩) hmem
  have hP₀ : ∀ β, P₀.coeff β = if β ∈ P.support ∧ p β then P.coeff β else 0 :=
    hcoeff_filt p
  have hP₁ : ∀ β, P₁.coeff β = if β ∈ P.support ∧ ¬ p β then P.coeff β else 0 :=
    hcoeff_filt (fun β ↦ ¬ p β)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · ext β
    rw [show (P₀ + P₁).coeff β = P₀.coeff β + P₁.coeff β from rfl, hP₀ β, hP₁ β]
    by_cases hβ : β ∈ P.support
    · by_cases hp : p β <;> simp [hβ, hp]
    · have hcz : P.coeff β = 0 := by simpa [MvPolynomial.mem_support_iff] using hβ
      simp [hβ, hcz]
  · intro β hp
    by_cases hβ : β ∈ P.support
    · simp [hP₀ β, hP₁ β, hβ, hp]
    · have hcz : P.coeff β = 0 := by simpa [MvPolynomial.mem_support_iff] using hβ
      simp [hP₀ β, hP₁ β, hβ, hcz]
  · intro β hp
    by_cases hβ : β ∈ P.support
    · simp [hP₀ β, hP₁ β, hβ, hp]
    · have hcz : P.coeff β = 0 := by simpa [MvPolynomial.mem_support_iff] using hβ
      simp [hP₀ β, hP₁ β, hβ, hcz]
  · intro β hβ
    have hnz : P₀.coeff β ≠ 0 := MvPolynomial.mem_support_iff.mp hβ
    rw [hP₀ β] at hnz
    split_ifs at hnz with h
    · exact h
    · exact absurd rfl hnz
  · intro β hβ
    have hnz : P₁.coeff β ≠ 0 := MvPolynomial.mem_support_iff.mp hβ
    rw [hP₁ β] at hnz
    split_ifs at hnz with h
    · exact h
    · exact absurd rfl hnz

/-! ### Rational Obstruction and Uniform Exponential-Sum Decay -/

private lemma exists_pos_nat_mul_eq_int_of_forall_not_irrational {ι : Type*} (S : Finset ι)
    (f : ι → ℝ) (hrat : ∀ x ∈ S, ¬ Irrational (f x)) :
    ∃ M : ℕ, 1 ≤ M ∧ ∀ x ∈ S, ∃ p : ℤ, (M : ℝ) * f x = (p : ℝ) := by
  classical
  let q : ι → ℚ := fun x ↦
    if hx : x ∈ S then (exists_rat_of_not_irrational (hrat x hx)).choose else 0
  have hq : ∀ x, x ∈ S → f x = (q x : ℝ) := fun x hx ↦ by
    simp only [q, hx, ↓reduceDIte]
    exact (exists_rat_of_not_irrational (hrat x hx)).choose_spec
  refine ⟨∏ x ∈ S, (q x).den, Finset.one_le_prod fun x _ ↦ (q x).pos, fun x hx ↦ ?_⟩
  obtain ⟨c, hc⟩ := Finset.dvd_prod_of_mem (fun i ↦ (q i).den) hx
  have hden : ((q x).den : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (q x).pos.ne'
  exact ⟨(q x).num * (c : ℤ), by rw [hc, hq x hx, Rat.cast_def]; push_cast; field_simp⟩

private lemma exists_int_eval_mvPoly_sub {j : ℕ} (R : MvPolynomial (Fin j) ℝ) (M : ℕ)
    (hM : ∀ β ∈ R.support, ∃ p : ℤ, (M : ℝ) * R.coeff β = (p : ℝ)) (q r : Fin j → ℤ) :
    ∃ Z : ℤ, R.eval (fun i ↦ (((M : ℤ) * q i + r i : ℤ) : ℝ)) -
      R.eval (fun i ↦ (r i : ℝ)) = (Z : ℝ) := by
  classical
  have hterm : ∀ β ∈ R.support, ∃ Z : ℤ, R.coeff β *
      (∏ i : Fin j, (((M : ℤ) * q i + r i : ℤ) : ℝ) ^ β i -
        ∏ i : Fin j, (r i : ℝ) ^ β i) = (Z : ℝ) := fun β hβ ↦ by
    obtain ⟨p, hp⟩ := hM β hβ
    have hmod_step : ∀ s : Finset (Fin j),
        ∏ i ∈ s, ((M : ℤ) * q i + r i) ^ β i ≡ ∏ i ∈ s, (r i) ^ β i [ZMOD (M : ℤ)] := fun s ↦ by
      induction s using Finset.induction with
      | empty => simp [Int.ModEq.refl]
      | insert a t ha ih =>
        rw [Finset.prod_insert ha, Finset.prod_insert ha]
        exact (Int.ModEq.pow (β a) (Int.modEq_iff_dvd.mpr ⟨-q a, by ring⟩)).mul ih
    obtain ⟨u, hu⟩ := Int.modEq_iff_dvd.mp (hmod_step Finset.univ).symm
    refine ⟨p * u, ?_⟩
    have huR : (∏ i : Fin j, (((M : ℤ) * q i + r i : ℤ) : ℝ) ^ β i) -
        (∏ i : Fin j, (r i : ℝ) ^ β i) = (M : ℝ) * (u : ℝ) := by
      exact_mod_cast hu
    rw [huR, ← mul_assoc, mul_comm (R.coeff β) (M : ℝ), hp]
    push_cast
    ring
  choose Z hZ using hterm
  refine ⟨∑ β ∈ R.support, if hβ : β ∈ R.support then Z β hβ else 0, ?_⟩
  simp only [MvPolynomial.eval_eq']
  rw [← Finset.sum_sub_distrib, Int.cast_sum]
  exact Finset.sum_congr rfl fun β hβ ↦ by
    simp only [hβ, ↓reduceDIte]
    rw [← mul_sub, hZ β hβ]

private lemma bddAbove_boxAvg_stdExp (j N : ℕ) (g : (Fin j → ℤ) → (Fin j → ℤ) → ℝ) :
    BddAbove (Set.range fun offset : Fin j → ℤ ↦
      ‖boxAvg j N (fun n ↦ CircleMethod.stdExp (g offset n))‖) :=
  ⟨1, by rintro _ ⟨_, rfl⟩; exact norm_boxAvg_stdExp_le_one j N _⟩

private lemma iSup_boxAvg_stdExp_nonneg (j N : ℕ) (g : (Fin j → ℤ) → (Fin j → ℤ) → ℝ) :
    0 ≤ ⨆ offset : Fin j → ℤ, ‖boxAvg j N (fun n ↦ CircleMethod.stdExp (g offset n))‖ :=
  (norm_nonneg _).trans (le_ciSup (bddAbove_boxAvg_stdExp j N g) 0)

private lemma tendsto_inv_two_mul_add_one :
    Filter.Tendsto (fun N : ℕ ↦ ((2 * N + 1 : ℕ) : ℝ)⁻¹) Filter.atTop (nhds 0) :=
  tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp
    (Filter.tendsto_atTop_mono (fun N ↦ by omega : ∀ N, N ≤ 2 * N + 1) Filter.tendsto_id))

private lemma tendsto_iSup_boxAvg_stdExp_mvPoly_of_totalDegree_le {j : ℕ} :
    ∀ (k : ℕ) (Q : MvPolynomial (Fin j) ℝ), Q.totalDegree ≤ k + 1 →
      (∃ α : Fin j →₀ ℕ, ∑ i : Fin j, α i = k + 1 ∧ Irrational (Q.coeff α)) →
      Filter.Tendsto (fun N : ℕ ↦ ⨆ offset : Fin j → ℤ, ‖boxAvg j N (fun n ↦
        CircleMethod.stdExp (Q.eval (fun i ↦ ((offset i + n i : ℤ) : ℝ))))‖)
        Filter.atTop (nhds 0)
  | 0, Q, hdeg, ⟨α, hα, hIrr⟩ => by
    obtain ⟨i₀, rfl⟩ := finsupp_eq_single_one_of_sum_eq_one hα
    let c : Fin j → ℝ := fun i ↦ Q.coeff (Finsupp.single i 1)
    have hc_irr : Irrational (c i₀) := hIrr
    have hlim : Filter.Tendsto (fun N : ℕ ↦ (2 * ((2 * N + 1 : ℕ) : ℝ) * distInt (c i₀))⁻¹)
        Filter.atTop (nhds 0) := by
      simpa [mul_inv, mul_assoc, mul_comm, mul_left_comm] using
        (tendsto_inv_two_mul_add_one.const_mul ((2 * distInt (c i₀))⁻¹))
    let g : (Fin j → ℤ) → (Fin j → ℤ) → ℝ :=
      fun offset n ↦ Q.eval (fun i ↦ ((offset i + n i : ℤ) : ℝ))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
      (fun N ↦ iSup_boxAvg_stdExp_nonneg j N g)
      fun N ↦ ciSup_le fun offset ↦ ?_
    have heq : (fun n : Fin j → ℤ ↦
        CircleMethod.stdExp (Q.eval (fun i ↦ ((offset i + n i : ℤ) : ℝ)))) =
        fun n ↦ CircleMethod.stdExp ((Q.coeff 0 + ∑ i : Fin j, c i * (offset i : ℝ)) +
          ∑ i : Fin j, c i * (n i : ℝ)) := by
      ext n
      congr 1
      rw [mvPolynomial_eq_affine_of_totalDegree_le_one hdeg]
      simp only [Int.cast_add, mul_add, Finset.sum_add_distrib]
      ring
    rw [heq]
    exact norm_boxAvg_stdExp_linear_le c hc_irr _ N
  | k + 1, Q, hdeg, ⟨α, hα, hIrr⟩ => by
    -- Step 1: Differentiate along a coordinate `i₀` with `α i₀ ≥ 1` to apply the IH.
    obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Fin j, 1 ≤ α i₀ := by
      by_contra h
      push Not at h
      have hz : ∑ i : Fin j, α i = 0 := Finset.sum_eq_zero fun i _ ↦ by have := h i; omega
      omega
    let α' : Fin j →₀ ℕ := α - Finsupp.single i₀ 1
    have ih (d : ℕ) (hd : 1 ≤ d) : Filter.Tendsto (fun N : ℕ ↦ ⨆ offset : Fin j → ℤ, ‖boxAvg j N
        (fun n ↦ CircleMethod.stdExp ((diffPoly Q i₀ d).eval
          (fun i ↦ ((offset i + n i : ℤ) : ℝ))))‖) Filter.atTop (nhds 0) := by
      refine tendsto_iSup_boxAvg_stdExp_mvPoly_of_totalDegree_le k (diffPoly Q i₀ d)
        (totalDegree_diffPoly_le hdeg i₀ d) ⟨α', ?_, ?_⟩
      · rw [← Finset.add_sum_erase Finset.univ α' (Finset.mem_univ i₀)]
        have h1 : α' i₀ = α i₀ - 1 := by simp [α', Finsupp.tsub_apply]
        have h2 : ∑ i ∈ Finset.univ.erase i₀, α' i = ∑ i ∈ Finset.univ.erase i₀, α i :=
          Finset.sum_congr rfl fun i hi ↦ by
            have hne : i ≠ i₀ := (Finset.mem_erase.mp hi).1
            dsimp only [α']
            rw [Finsupp.tsub_apply, Finsupp.single_apply]
            simp [hne.symm]
        rw [h1, h2]
        rw [← Finset.add_sum_erase Finset.univ α (Finset.mem_univ i₀)] at hα
        omega
      · rw [coeff_diffPoly_sub_single hdeg hα hi₀]
        exact hIrr.natCast_mul (Nat.mul_pos hd hi₀).ne'
    -- Step 2: Choose differencing span `H ≥ 1` and bound the squared supremum via van der Corput.
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨H, hH1, hHε⟩ : ∃ H : ℕ, 1 ≤ H ∧ (2 : ℝ) / (H : ℝ) < ε ^ 2 / 4 := by
      obtain ⟨H, hH⟩ := exists_nat_gt (8 / ε ^ 2)
      refine ⟨max H 1, le_max_right _ _, ?_⟩
      have hHpos : (0 : ℝ) < (max H 1 : ℕ) := by positivity
      rw [div_lt_iff₀ hHpos]
      have hgt : 8 / ε ^ 2 < ((max H 1 : ℕ) : ℝ) := hH.trans_le (by exact_mod_cast le_max_left H 1)
      have h8 := (div_lt_iff₀ (sq_pos_of_pos hε)).mp hgt
      linarith
    let U (d N : ℕ) : ℝ := ⨆ offset : Fin j → ℤ, ‖boxAvg j N
      (fun n ↦ CircleMethod.stdExp ((diffPoly Q i₀ d).eval
        (fun i ↦ ((offset i + n i : ℤ) : ℝ))))‖
    let R (N : ℕ) : ℝ := (((2 * N + 1 : ℝ) + (H : ℝ)) / (2 * N + 1 : ℝ)) *
      (1 / (H : ℝ) + 2 * (H : ℝ) / (2 * N + 1 : ℝ) +
        (2 / (H : ℝ)) * ∑ d ∈ Finset.Icc 1 (H - 1), (1 - (d : ℝ) / (H : ℝ)) * U d N)
    let gQ : (Fin j → ℤ) → (Fin j → ℤ) → ℝ :=
      fun offset n ↦ Q.eval (fun i ↦ ((offset i + n i : ℤ) : ℝ))
    have hsup_sq : ∀ N : ℕ, (⨆ offset : Fin j → ℤ, ‖boxAvg j N (fun n ↦
        CircleMethod.stdExp (gQ offset n))‖) ^ 2 ≤ R N := by
      intro N
      have hnonneg := iSup_boxAvg_stdExp_nonneg j N gQ
      have hR_nn : 0 ≤ R N := by
        refine mul_nonneg (by positivity) (add_nonneg (by positivity) (mul_nonneg (by positivity)
          (Finset.sum_nonneg fun d hd ↦ ?_)))
        rw [Finset.mem_Icc] at hd
        have hdle : (d : ℝ) / (H : ℝ) ≤ 1 :=
          (div_le_one (by positivity)).mpr (by exact_mod_cast (by omega : d ≤ H))
        exact mul_nonneg (sub_nonneg.mpr hdle) (iSup_boxAvg_stdExp_nonneg j N _)
      rw [← Real.sqrt_le_sqrt_iff hR_nn, Real.sqrt_sq hnonneg]
      refine ciSup_le fun offset ↦ Real.le_sqrt_of_sq_le ?_
      let φ : (Fin j → ℤ) → ℂ := fun m ↦ CircleMethod.stdExp (gQ offset m)
      have hvdc := sq_norm_boxAvg_shift_le_vanDerCorput i₀ (φ := φ)
        (fun m ↦ (CircleMethod.norm_stdExp _).le) (N := N) hH1
      refine hvdc.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl (mul_le_mul_of_nonneg_left
        (Finset.sum_le_sum fun d hd ↦ ?_) (by positivity))) (by positivity))
      rw [Finset.mem_Icc] at hd
      have hdle : (d : ℝ) / (H : ℝ) ≤ 1 :=
        (div_le_one (by positivity)).mpr (by exact_mod_cast (by omega : d ≤ H))
      refine mul_le_mul_of_nonneg_left ?_ (sub_nonneg.mpr hdle)
      have heq : (fun m : Fin j → ℤ ↦ φ (m + Pi.single i₀ (d : ℤ)) * star (φ m)) =
          fun m ↦ CircleMethod.stdExp ((diffPoly Q i₀ d).eval
            (fun i ↦ ((offset i + m i : ℤ) : ℝ))) := by
        ext m
        dsimp only [φ, gQ]
        rw [CircleMethod.star_stdExp, ← CircleMethod.stdExp_add, diffPoly_eval, sub_eq_add_neg]
        congr 2
        refine congrArg (fun x ↦ Q.eval x) (funext fun i ↦ ?_)
        rw [Pi.add_apply, Pi.single_apply]
        by_cases hi : i = i₀ <;> simp [hi, Int.cast_add, add_assoc]
      rw [heq]
      exact le_ciSup (bddAbove_boxAvg_stdExp j N
        (fun offset m ↦ (diffPoly Q i₀ d).eval (fun i ↦ ((offset i + m i : ℤ) : ℝ)))) offset
    -- Step 3: Show `R N → 1 / H < ε²` as `N → ∞`.
    have hR_lim : Filter.Tendsto R Filter.atTop (nhds (1 * (1 / (H : ℝ) + 0 + (2 / (H : ℝ)) *
        ∑ d ∈ Finset.Icc 1 (H - 1), (1 - (d : ℝ) / (H : ℝ)) * 0))) := by
      have hfac : Filter.Tendsto (fun N : ℕ ↦ (((2 * N + 1 : ℝ) + (H : ℝ)) / (2 * N + 1 : ℝ)))
          Filter.atTop (nhds 1) := by
        have hinv : Filter.Tendsto (fun N : ℕ ↦ (H : ℝ) / (2 * (N : ℝ) + 1))
            Filter.atTop (nhds 0) := by
          simpa [div_eq_mul_inv, mul_comm, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] using
            tendsto_inv_two_mul_add_one.const_mul (H : ℝ)
        have hsum1 : Filter.Tendsto (fun N : ℕ ↦ (1 : ℝ) + (H : ℝ) / (2 * (N : ℝ) + 1))
            Filter.atTop (nhds (1 + 0)) := tendsto_const_nhds.add hinv
        rw [add_zero] at hsum1
        refine hsum1.congr fun N ↦ ?_
        rw [add_div, div_self (by positivity)]
      have hterm2 : Filter.Tendsto (fun N : ℕ ↦ 2 * (H : ℝ) / (2 * (N : ℝ) + 1))
          Filter.atTop (nhds 0) := by
        simpa [div_eq_mul_inv, mul_comm, mul_assoc, Nat.cast_add, Nat.cast_mul,
          Nat.cast_ofNat] using tendsto_inv_two_mul_add_one.const_mul (2 * (H : ℝ))
      have hsum_lim : Filter.Tendsto (fun N : ℕ ↦ ∑ d ∈ Finset.Icc 1 (H - 1),
          (1 - (d : ℝ) / (H : ℝ)) * U d N) Filter.atTop
          (nhds (∑ d ∈ Finset.Icc 1 (H - 1), (1 - (d : ℝ) / (H : ℝ)) * 0)) := by
        have hgen : ∀ s : Finset ℕ, (∀ d ∈ s, 1 ≤ d) →
            Filter.Tendsto (fun N : ℕ ↦ ∑ d ∈ s, (1 - (d : ℝ) / (H : ℝ)) * U d N) Filter.atTop
              (nhds (∑ d ∈ s, (1 - (d : ℝ) / (H : ℝ)) * 0)) := fun s hs ↦ by
          induction s using Finset.induction with
          | empty => simp
          | insert a t ha ihs =>
            simp_rw [Finset.sum_insert ha]
            exact ((ih a (hs a (Finset.mem_insert_self a t))).const_mul _).add
              (ihs fun d hd ↦ hs d (Finset.mem_insert_of_mem hd))
        exact hgen _ fun d hd ↦ (Finset.mem_Icc.mp hd).1
      exact hfac.mul ((tendsto_const_nhds.add hterm2).add (hsum_lim.const_mul _))
    have hR_lim' : Filter.Tendsto R Filter.atTop (nhds (1 / (H : ℝ))) := by simpa using hR_lim
    have hev : ∀ᶠ N : ℕ in Filter.atTop, R N < ε ^ 2 := by
      have hlt : (1 : ℝ) / (H : ℝ) < ε ^ 2 := by
        have : (1 : ℝ) / (H : ℝ) ≤ (2 : ℝ) / (H : ℝ) :=
          div_le_div_of_nonneg_right (by norm_num) (by positivity)
        linarith [hHε, sq_nonneg ε]
      filter_upwards [Filter.eventually_atTop.mpr (Metric.tendsto_atTop.mp hR_lim'
        (ε ^ 2 - 1 / (H : ℝ)) (by linarith))] with N hN
      rw [Real.dist_eq] at hN
      linarith [(abs_lt.mp hN).2]
    obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp hev
    refine ⟨N₀, fun N hN ↦ ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (iSup_boxAvg_stdExp_nonneg j N gQ)]
    exact lt_of_pow_lt_pow_left₀ 2 hε.le ((hsup_sq N).trans_lt (hN₀ N hN))

private lemma not_isEquidistributedModOneBox_mvPolynomial_of_forall_not_irrational {j : ℕ}
    (P : MvPolynomial (Fin j) ℝ) (hrat : ∀ α ∈ P.support, α ≠ 0 → ¬ Irrational (P.coeff α)) :
    ¬ IsEquidistributedModOneBox (fun n : Fin j → ℤ ↦ MvPolynomial.eval (fun i ↦ (n i : ℝ)) P) := by
  classical
  -- Step 1: Split `P = c₀ + R` with all coefficients of `R` rational and pick denominator `M`.
  obtain ⟨hP_split, hP₀_c, hR_c, _, hR_supp⟩ := mvPolynomial_split_filter P (fun α ↦ α = 0)
  set P₀ := ∑ β ∈ P.support.filter (fun α ↦ α = 0), MvPolynomial.monomial β (P.coeff β)
  set R := ∑ β ∈ P.support.filter (fun α ↦ ¬ α = 0), MvPolynomial.monomial β (P.coeff β)
  have hP₀_eq : P₀ = MvPolynomial.C (P.coeff 0) := by
    ext α
    rw [MvPolynomial.coeff_C]
    by_cases h0 : α = 0
    · subst h0; simp [(hP₀_c 0 rfl).1]
    · simp [(hR_c α h0).1, Ne.symm h0]
  have hR_rat : ∀ α ∈ R.support, ¬ Irrational (R.coeff α) := fun α hα ↦ by
    obtain ⟨hmem, hne0⟩ := hR_supp α hα
    rw [(hR_c α hne0).2]
    exact hrat α hmem hne0
  obtain ⟨M, hM1, hM_int⟩ := exists_pos_nat_mul_eq_int_of_forall_not_irrational R.support
    (fun α ↦ R.coeff α) hR_rat
  -- Step 2: Every `P(n)` agrees modulo `1` with `P(r)` for a residue `r : Fin j → Fin M`.
  let S : Finset ℝ := ((Finset.univ : Finset (Fin j → Fin M)).image
    fun r ↦ Int.fract (P.eval (fun i ↦ ((r i : ℕ) : ℝ))))
  refine not_isEquidistributedModOneBox_of_finite_range_fract S fun n ↦ Finset.mem_image.mpr ?_
  let q : Fin j → ℤ := fun i ↦ n i / (M : ℤ)
  let r : Fin j → Fin M := fun i ↦ ⟨(n i % (M : ℤ)).toNat, by
    have hMpos : (0 : ℤ) < (M : ℤ) := by exact_mod_cast hM1
    have h0 := Int.emod_nonneg (n i) hMpos.ne'
    have hlt := Int.emod_lt_of_pos (n i) hMpos
    omega⟩
  have hnr (i : Fin j) : n i = (M : ℤ) * q i + ((r i : ℕ) : ℤ) := by
    have hMpos : (0 : ℤ) < (M : ℤ) := by exact_mod_cast hM1
    have h0 := Int.emod_nonneg (n i) hMpos.ne'
    have hr_eq : (((r i : ℕ) : ℤ)) = n i % (M : ℤ) := Int.toNat_of_nonneg h0
    dsimp only [q]
    rw [hr_eq]
    linarith [Int.emod_add_mul_ediv (n i) (M : ℤ)]
  obtain ⟨Z, hZ⟩ := exists_int_eval_mvPoly_sub R M hM_int q (fun i ↦ ((r i : ℕ) : ℤ))
  refine ⟨r, Finset.mem_univ r, ?_⟩
  have heval : P.eval (fun i ↦ (n i : ℝ)) = P.eval (fun i ↦ ((r i : ℕ) : ℝ)) + (Z : ℝ) := by
    have harg : (fun i : Fin j ↦ (n i : ℝ)) =
        fun i ↦ (((M : ℤ) * q i + ((r i : ℕ) : ℤ) : ℤ) : ℝ) := funext fun i ↦ by
      exact_mod_cast hnr i
    have h1 : P.eval (fun i ↦ (n i : ℝ)) =
        P.coeff 0 + R.eval (fun i ↦ (((M : ℤ) * q i + ((r i : ℕ) : ℤ) : ℤ) : ℝ)) := by
      rw [harg]
      conv_lhs => rw [hP_split, hP₀_eq, MvPolynomial.eval_add, MvPolynomial.eval_C]
    have h2 : P.eval (fun i ↦ ((r i : ℕ) : ℝ)) =
        P.coeff 0 + R.eval (fun i ↦ (((r i : ℕ) : ℤ) : ℝ)) := by
      conv_lhs => rw [hP_split, hP₀_eq, MvPolynomial.eval_add, MvPolynomial.eval_C]
      exact congrArg (P.coeff 0 + ·)
        (congrArg (fun x ↦ R.eval x) (funext fun i ↦ (Int.cast_natCast (r i : ℕ)).symm))
    linarith [hZ]
  rw [heval, Int.fract_add_intCast]

/-! ### Coset Partition Helpers for the General Degree Split -/

private lemma tendsto_box_coset_tail (j M : ℕ) (hM1 : 1 ≤ M) :
    Filter.Tendsto (fun N : ℕ ↦ (1 : ℝ) -
        (((M : ℝ) * (2 * ((N / M - 1 : ℕ) : ℝ) + 1)) / (2 * (N : ℝ) + 1)) ^ j)
      Filter.atTop (nhds 0) := by
  have hdiv : Filter.Tendsto (fun N : ℕ ↦ ((M : ℝ) * (2 * ((N / M - 1 : ℕ) : ℝ) + 1)) /
      (2 * (N : ℝ) + 1)) Filter.atTop (nhds 1) := by
    have hlo (N : ℕ) (hN : M ≤ N) :
        1 - (3 * (M : ℝ)) / (2 * (N : ℝ) + 1) ≤
          ((M : ℝ) * (2 * ((N / M - 1 : ℕ) : ℝ) + 1)) / (2 * (N : ℝ) + 1) := by
      have h1 : 1 ≤ N / M := Nat.div_pos hN (by omega)
      have hK_eq : ((N / M - 1 : ℕ) : ℝ) = ((N / M : ℕ) : ℝ) - 1 := by
        rw [Nat.cast_sub h1]; simp
      have hmod : N = M * (N / M) + N % M := (Nat.div_add_mod N M).symm
      have hrem1 : ((N % M : ℕ) : ℝ) + 1 ≤ (M : ℝ) := by
        exact_mod_cast Nat.mod_lt N (by omega)
      have hN_eq : (N : ℝ) = (M : ℝ) * ((N / M : ℕ) : ℝ) + ((N % M : ℕ) : ℝ) := by
        exact_mod_cast hmod
      have hM1R : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM1
      rw [hK_eq, sub_le_iff_le_add, ← add_div,
        one_le_div (by positivity : (0 : ℝ) < 2 * (N : ℝ) + 1)]
      linarith [hrem1, hN_eq, hM1R]
    have hhi (N : ℕ) (hN : M ≤ N) :
        ((M : ℝ) * (2 * ((N / M - 1 : ℕ) : ℝ) + 1)) / (2 * (N : ℝ) + 1) ≤ 1 := by
      have h1 : 1 ≤ N / M := Nat.div_pos hN (by omega)
      have hmul_le : M * (N / M) ≤ N := Nat.mul_div_le N M
      rw [div_le_one (by positivity)]
      have hsub : 2 * (N / M - 1) + 1 ≤ 2 * (N / M) := by omega
      have hnat : M * (2 * (N / M - 1) + 1) ≤ 2 * N + 1 := calc
        M * (2 * (N / M - 1) + 1) ≤ M * (2 * (N / M)) := Nat.mul_le_mul_left M hsub
        _ = 2 * (M * (N / M)) := by ring
        _ ≤ 2 * N + 1 := by omega
      exact_mod_cast hnat
    have hlo_lim : Filter.Tendsto (fun N : ℕ ↦ 1 - (3 * (M : ℝ)) / (2 * (N : ℝ) + 1))
        Filter.atTop (nhds 1) := by
      have h0 : Filter.Tendsto (fun N : ℕ ↦ (3 * (M : ℝ)) / (2 * (N : ℝ) + 1))
          Filter.atTop (nhds 0) := by
        simpa [div_eq_mul_inv, mul_comm, mul_assoc, Nat.cast_add, Nat.cast_mul,
          Nat.cast_ofNat] using tendsto_inv_two_mul_add_one.const_mul (3 * (M : ℝ))
      simpa using tendsto_const_nhds.sub h0
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo_lim tendsto_const_nhds
      (Filter.eventually_atTop.mpr ⟨M, hlo⟩) (Filter.eventually_atTop.mpr ⟨M, hhi⟩)
  simpa using (tendsto_const_nhds (x := (1 : ℝ)).sub (hdiv.pow j))

private lemma cosetEmb_mem_symmBox {j M N K : ℕ}
    (hKM : M * (K + 1) ≤ N) (r₀ : Fin j → ℤ)
    (hr₀ : ∀ i, 0 ≤ r₀ i ∧ r₀ i < (M : ℤ)) :
    let emb : (Fin j → Fin M) × (Fin j → ℤ) → Fin j → ℤ :=
      fun p i ↦ (M : ℤ) * p.2 i + ((p.1 i : ℕ) : ℤ) - r₀ i
    ∀ p ∈ (Finset.univ : Finset (Fin j → Fin M)) ×ˢ symmBox j K,
      emb p ∈ symmBox j N := by
  intro emb p hp
  rcases Finset.mem_product.mp hp with ⟨_, hq⟩
  rw [mem_symmBox_iff] at hq ⊢
  intro i
  have hrp : 0 ≤ ((p.1 i : ℕ) : ℤ) ∧ ((p.1 i : ℕ) : ℤ) < (M : ℤ) :=
    ⟨Int.natCast_nonneg _, by exact_mod_cast (p.1 i).isLt⟩
  have hKM_int : (M : ℤ) * (K : ℤ) + (M : ℤ) ≤ (N : ℤ) := by
    exact_mod_cast (by linarith : M * K + M ≤ N)
  have hqi := hq i
  have hM0 : (0 : ℤ) ≤ (M : ℤ) := Int.natCast_nonneg _
  have hmp1 : -((M : ℤ) * (K : ℤ)) ≤ (M : ℤ) * p.2 i := by nlinarith [hqi.1, hM0]
  have hmp2 : (M : ℤ) * p.2 i ≤ (M : ℤ) * (K : ℤ) := by nlinarith [hqi.2, hM0]
  dsimp only [emb]
  have hr₀i := hr₀ i
  constructor <;> linarith [hrp.1, hrp.2, hKM_int, hmp1, hmp2, hr₀i.1, hr₀i.2]

private lemma cosetEmb_inj {j M : ℕ} (hM1 : 1 ≤ M) (r₀ : Fin j → ℤ) :
    Function.Injective (fun p : (Fin j → Fin M) × (Fin j → ℤ) ↦
      fun i ↦ (M : ℤ) * p.2 i + ((p.1 i : ℕ) : ℤ) - r₀ i) := by
  intro p₁ p₂ heq
  have hcoord (i : Fin j) : (M : ℤ) * p₁.2 i + ((p₁.1 i : ℕ) : ℤ) =
      (M : ℤ) * p₂.2 i + ((p₂.1 i : ℕ) : ℤ) := by
    have := congrFun heq i
    dsimp only at this
    omega
  have hM0 : (0 : ℤ) < (M : ℤ) := by exact_mod_cast hM1
  refine Prod.ext (funext fun i ↦ Fin.ext ?_) (funext fun i ↦ ?_)
  · have h1 := (p₁.1 i).isLt
    have h2 := (p₂.1 i).isLt
    have hc := hcoord i
    have hqeq : p₁.2 i = p₂.2 i := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt <;> nlinarith [hM0]
    rw [hqeq] at hc
    omega
  · have h1 := (p₁.1 i).isLt
    have h2 := (p₂.1 i).isLt
    have hc := hcoord i
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt <;> nlinarith [hM0]

/-! ### Multivariate Weyl--Lawton Theorem and Concrete Witnesses -/

/-- Multivariate Weyl--Lawton polynomial well-distribution theorem: for
$P \in \mathbb{R}[X_1, \dots, X_j]$, the lattice evaluation $n \mapsto P(n)$ is box
well-distributed modulo $1$ if and only if $P$ has an irrational coefficient at some nonzero
multi-index $\alpha \ne 0$. -/
theorem isWellDistributedModOneBox_mvPolynomial_eval_iff {j : ℕ} (P : MvPolynomial (Fin j) ℝ) :
    IsWellDistributedModOneBox (fun n : Fin j → ℤ ↦ MvPolynomial.eval (fun i ↦ (n i : ℝ)) P) ↔
      ∃ α ∈ P.support, α ≠ 0 ∧ Irrational (P.coeff α) := by
  classical
  refine ⟨fun hs ↦ by_contra fun hnot ↦ ?_, fun hex ↦ ?_⟩
  · push Not at hnot
    exact not_isEquidistributedModOneBox_mvPolynomial_of_forall_not_irrational P hnot
      hs.isEquidistributedModOneBox
  · -- Step 1: Isolate the highest total degree `L ≥ 1` with an irrational coefficient and split
    -- `P = P₀ + R` into degree `≤ L` and rational-coefficient degree `> L` parts.
    let S : Finset (Fin j →₀ ℕ) := P.support.filter fun α ↦ α ≠ 0 ∧ Irrational (P.coeff α)
    have hS : S.Nonempty := by
      rcases hex with ⟨α, hα, hne, hIrr⟩
      exact ⟨α, Finset.mem_filter.mpr ⟨hα, hne, hIrr⟩⟩
    let L : ℕ := S.sup fun α ↦ ∑ i : Fin j, α i
    obtain ⟨α₀, hα₀S, hα₀L⟩ : ∃ α₀ ∈ S, ∑ i : Fin j, α₀ i = L := by
      obtain ⟨α₀, hmem, hsup⟩ := Finset.exists_mem_eq_sup S hS (fun α ↦ ∑ i : Fin j, α i)
      exact ⟨α₀, hmem, hsup.symm⟩
    have hα₀_mem := Finset.mem_filter.mp hα₀S
    have hL1 : 1 ≤ L := by
      rw [← hα₀L]
      by_contra hnot
      have hz : ∑ i : Fin j, α₀ i = 0 := by omega
      apply hα₀_mem.2.1
      ext i
      exact Nat.le_zero.mp ((Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _)
        (Finset.mem_univ i)).trans hz.le)
    obtain ⟨hP_split, hP₀_c, hR_c, hP₀_supp, hR_supp⟩ :=
      mvPolynomial_split_filter P (fun β ↦ ∑ i : Fin j, β i ≤ L)
    set P₀ := ∑ β ∈ P.support.filter (fun β ↦ ∑ i : Fin j, β i ≤ L),
      MvPolynomial.monomial β (P.coeff β)
    set R := ∑ β ∈ P.support.filter (fun β ↦ ¬ ∑ i : Fin j, β i ≤ L),
      MvPolynomial.monomial β (P.coeff β)
    have hP₀_deg : P₀.totalDegree ≤ L := (totalDegree_finset_sum_le _ _).trans
      (Finset.sup_le fun β hβ ↦ (MvPolynomial.totalDegree_monomial_le _ _).trans <| by
        rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl)]
        exact (Finset.mem_filter.mp hβ).2)
    have hP₀_coeff : P₀.coeff α₀ = P.coeff α₀ := (hP₀_c α₀ hα₀L.le).1
    have hR_rat : ∀ β ∈ R.support, ¬ Irrational (R.coeff β) := fun β hβ hIrr ↦ by
      obtain ⟨hβP, hgt⟩ := hR_supp β hβ
      have hcoeff : R.coeff β = P.coeff β := (hR_c β hgt).2
      have hne0 : β ≠ 0 := fun h0 ↦ by subst h0; simp at hgt
      have hβS : β ∈ S := Finset.mem_filter.mpr ⟨hβP, hne0, hcoeff ▸ hIrr⟩
      have := Finset.le_sup (f := fun α ↦ ∑ i : Fin j, α i) hβS
      omega
    -- Step 2: Obtain common denominator `M ≥ 1` for `R` and uniform sub-box decay per coset.
    obtain ⟨M, hM1, hM_int⟩ := exists_pos_nat_mul_eq_int_of_forall_not_irrational R.support
      (fun β ↦ R.coeff β) hR_rat
    rw [isWellDistributedModOneBox_iff_nat]
    intro h hh
    let Qr (r : Fin j → Fin M) : MvPolynomial (Fin j) ℝ :=
      MvPolynomial.C (h : ℝ) * (dilateShift M (fun i ↦ (r i : ℕ)) P₀ +
        MvPolynomial.C (R.eval (fun i ↦ ((r i : ℕ) : ℝ))))
    have hQr_lim (r : Fin j → Fin M) : Filter.Tendsto (fun K : ℕ ↦ ⨆ m : Fin j → ℤ,
        ‖boxAvg j K (fun q' ↦ CircleMethod.stdExp ((Qr r).eval
          (fun i ↦ ((m i + q' i : ℤ) : ℝ))))‖) Filter.atTop (nhds 0) := by
      refine tendsto_iSup_boxAvg_stdExp_mvPoly_of_totalDegree_le (L - 1) (Qr r) ?_ ⟨α₀, ?_, ?_⟩
      · rw [Nat.sub_add_cancel hL1]
        refine (MvPolynomial.totalDegree_mul _ _).trans ?_
        rw [MvPolynomial.totalDegree_C, zero_add]
        exact (MvPolynomial.totalDegree_add _ _).trans
          (max_le ((totalDegree_dilateShift_le M _ P₀).trans hP₀_deg)
            (by rw [MvPolynomial.totalDegree_C]; exact Nat.zero_le _))
      · rw [Nat.sub_add_cancel hL1]; exact hα₀L
      · have hc : (Qr r).coeff α₀ = (h : ℝ) *
            ((dilateShift M (fun i ↦ (r i : ℕ)) P₀).coeff α₀ +
              (MvPolynomial.C (R.eval (fun i ↦ ((r i : ℕ) : ℝ)))).coeff α₀) := by
          dsimp only [Qr]; rw [MvPolynomial.coeff_C_mul]; rfl
        rw [hc, coeff_dilateShift_of_sum_eq M _ hP₀_deg hα₀L, MvPolynomial.coeff_C]
        split_ifs with h0
        · exact absurd h0.symm hα₀_mem.2.1
        · rw [add_zero, hP₀_coeff, show (h : ℝ) * ((M : ℝ) ^ L * P.coeff α₀) =
              ((h * M ^ L : ℕ) : ℝ) * P.coeff α₀ by push_cast; ring]
          exact hα₀_mem.2.2.natCast_mul (mul_ne_zero (by omega) (pow_ne_zero L (by omega)))
    -- Step 3: Choose sub-box threshold `K₀` and tail threshold `N₁`.
    rw [Metric.tendsto_atTop]
    intro ε hε
    let D : ℝ := (4 * ((M : ℝ) ^ j))⁻¹ * ε
    have hD_pos : 0 < D := by positivity
    have hK_ev : ∀ r : Fin j → Fin M, ∀ᶠ K : ℕ in Filter.atTop, (⨆ m : Fin j → ℤ,
        ‖boxAvg j K (fun q' ↦ CircleMethod.stdExp ((Qr r).eval
          (fun i ↦ ((m i + q' i : ℤ) : ℝ))))‖) < D := fun r ↦ by
      filter_upwards [Filter.eventually_atTop.mpr (Metric.tendsto_atTop.mp (hQr_lim r) D hD_pos)]
        with K hK
      have hnn := iSup_boxAvg_stdExp_nonneg j K
        (fun m q' ↦ (Qr r).eval (fun i ↦ ((m i + q' i : ℤ) : ℝ)))
      rwa [Real.dist_eq, sub_zero, abs_of_nonneg hnn] at hK
    obtain ⟨K₀, hK₀⟩ := Filter.eventually_atTop.mp ((Filter.eventually_all_finset Finset.univ).mpr
      fun r _ ↦ hK_ev r)
    obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.mp (Filter.eventually_atTop.mpr
      (Metric.tendsto_atTop.mp (tendsto_box_coset_tail j M hM1) (ε / 2) (by positivity)))
    refine ⟨max (M * (K₀ + 1)) N₁, fun N hN ↦ ?_⟩
    -- Step 4: Partition `symmBox j N` into `M^j` residue cosets of `symmBox j K` and sum bounds.
    have hMN : M ≤ N := by
      have : M * (K₀ + 1) ≤ N := (le_max_left _ _).trans hN
      nlinarith
    have hK_ge : K₀ ≤ N / M - 1 := by
      have h1 : M * (K₀ + 1) ≤ N := (le_max_left _ _).trans hN
      have h2 : K₀ + 1 ≤ N / M := (Nat.le_div_iff_mul_le (by omega)).mpr (by linarith)
      omega
    have hK_pos : 1 ≤ N / M := Nat.div_pos hMN (by omega)
    let K := N / M - 1
    have hKM_le : M * (K + 1) ≤ N := by
      dsimp only [K]; rw [Nat.sub_add_cancel hK_pos]; exact Nat.mul_div_le N M
    have htail_lt : 1 - (((M : ℝ) * (2 * (K : ℝ) + 1)) / (2 * (N : ℝ) + 1)) ^ j < ε / 2 := by
      have hmem := hN₁ N ((le_max_right _ _).trans hN)
      rw [Real.dist_eq, sub_zero] at hmem
      exact lt_of_le_of_lt (le_abs_self _) hmem
    let gP : (Fin j → ℤ) → (Fin j → ℤ) → ℝ :=
      fun offset n ↦ (h : ℝ) * P.eval (fun i ↦ (((offset + n) i : ℤ) : ℝ))
    have hnn_lhs := iSup_boxAvg_stdExp_nonneg j N gP
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn_lhs]
    have hM_nz : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have heps : ((M : ℝ) ^ j) * D + ε / 2 < ε := by
      have heq : ((M : ℝ) ^ j) * D + ε / 2 = (3 / 4 : ℝ) * ε := by
        dsimp only [D]; field_simp [pow_ne_zero j hM_nz]; ring
      linarith
    refine lt_of_le_of_lt (b := ((M : ℝ) ^ j) * D + ε / 2) (ciSup_le fun offset ↦ ?_) heps
    let m₀ : Fin j → ℤ := fun i ↦ offset i / (M : ℤ)
    let r₀ : Fin j → ℤ := fun i ↦ offset i % (M : ℤ)
    let emb : (Fin j → Fin M) × (Fin j → ℤ) → Fin j → ℤ :=
      fun p i ↦ (M : ℤ) * p.2 i + ((p.1 i : ℕ) : ℤ) - r₀ i
    have hr₀ : ∀ i, 0 ≤ r₀ i ∧ r₀ i < (M : ℤ) := fun i ↦
      ⟨Int.emod_nonneg _ (by exact_mod_cast (by omega : M ≠ 0)),
        Int.emod_lt_of_pos _ (by exact_mod_cast (by omega : 0 < M))⟩
    have hemb_mem := cosetEmb_mem_symmBox hKM_le r₀ hr₀
    have hemb_inj := cosetEmb_inj hM1 r₀
    let img := ((Finset.univ : Finset (Fin j → Fin M)) ×ˢ symmBox j K).image emb
    have himg_sub : img ⊆ symmBox j N := Finset.image_subset_iff.mpr hemb_mem
    have himg_card : img.card = M ^ j * (2 * K + 1) ^ j := by
      rw [Finset.card_image_of_injective _ hemb_inj, Finset.card_product, Finset.card_univ,
        Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, card_symmBox]
    let f : (Fin j → ℤ) → ℂ := fun n ↦
      CircleMethod.stdExp ((h : ℝ) * P.eval (fun i ↦ ((offset i + n i : ℤ) : ℝ)))
    have hsplit : ∑ n ∈ symmBox j N, f n =
        (∑ r : Fin j → Fin M, ∑ q' ∈ symmBox j K, f (emb (r, q'))) +
          ∑ n ∈ symmBox j N \ img, f n := by
      rw [← Finset.sum_sdiff himg_sub, add_comm]
      congr 1
      rw [Finset.sum_image (fun p₁ _ p₂ _ h ↦ hemb_inj h), Finset.sum_product]
    have hinner (r : Fin j → Fin M) : ‖∑ q' ∈ symmBox j K, f (emb (r, q'))‖ ≤
        ((2 * K + 1 : ℕ) : ℝ) ^ j * D := by
      have hfeq (q' : Fin j → ℤ) : f (emb (r, q')) =
          CircleMethod.stdExp ((Qr r).eval (fun i ↦ ((m₀ i + q' i : ℤ) : ℝ))) := by
        have hoi (i : Fin j) :
            offset i + emb (r, q') i = (M : ℤ) * (m₀ i + q' i) + ((r i : ℕ) : ℤ) := by
          dsimp only [emb, m₀, r₀]; linarith [Int.emod_add_mul_ediv (offset i) (M : ℤ)]
        obtain ⟨Z, hZ⟩ := exists_int_eval_mvPoly_sub R M hM_int (fun i ↦ m₀ i + q' i)
          (fun i ↦ ((r i : ℕ) : ℤ))
        have hP_eq : P.eval (fun i ↦ ((offset i + emb (r, q') i : ℤ) : ℝ)) =
            P₀.eval (fun i ↦ (M : ℝ) * ((m₀ i + q' i : ℤ) : ℝ) + ((r i : ℕ) : ℝ)) +
              R.eval (fun i ↦ ((r i : ℕ) : ℝ)) + (Z : ℝ) := by
          have harg : (fun i ↦ ((offset i + emb (r, q') i : ℤ) : ℝ)) =
              fun i ↦ (((M : ℤ) * (m₀ i + q' i) + ((r i : ℕ) : ℤ) : ℤ) : ℝ) := funext fun i ↦ by
            exact_mod_cast hoi i
          rw [harg]
          conv_lhs => rw [hP_split, MvPolynomial.eval_add]
          have h1 : P₀.eval (fun i ↦ (((M : ℤ) * (m₀ i + q' i) + ((r i : ℕ) : ℤ) : ℤ) : ℝ)) =
              P₀.eval (fun i ↦ (M : ℝ) * ((m₀ i + q' i : ℤ) : ℝ) + ((r i : ℕ) : ℝ)) :=
            congrArg (fun x ↦ P₀.eval x) (funext fun i ↦ by push_cast; ring)
          have h2 : R.eval (fun i ↦ (((M : ℤ) * (m₀ i + q' i) + ((r i : ℕ) : ℤ) : ℤ) : ℝ)) =
              R.eval (fun i ↦ (((r i : ℕ) : ℤ) : ℝ)) + (Z : ℝ) :=
            eq_add_of_sub_eq' hZ
          have h3 : R.eval (fun i ↦ (((r i : ℕ) : ℤ) : ℝ)) = R.eval (fun i ↦ ((r i : ℕ) : ℝ)) :=
            rfl
          rw [h1, h2, h3]
          ring
        dsimp only [f, Qr]
        rw [hP_eq, mul_add ((h : ℝ)), CircleMethod.stdExp_add,
          show (h : ℝ) * (Z : ℝ) = ((h * Z : ℤ) : ℝ) by push_cast; ring,
          show CircleMethod.stdExp (((h * Z : ℤ) : ℝ)) = 1 by
            simpa using CircleMethod.stdExp_add_intCast 0 (h * Z)]
        simp only [mul_one, MvPolynomial.eval_mul, MvPolynomial.eval_C, MvPolynomial.eval_add,
          dilateShift_eval]
      simp_rw [hfeq]
      have hnorm : ‖boxAvg j K (fun q' ↦ CircleMethod.stdExp ((Qr r).eval
          (fun i ↦ ((m₀ i + q' i : ℤ) : ℝ))))‖ < D :=
        lt_of_le_of_lt (le_ciSup (bddAbove_boxAvg_stdExp j K
            (fun m q' ↦ (Qr r).eval (fun i ↦ ((m i + q' i : ℤ) : ℝ)))) m₀)
          (hK₀ K hK_ge r (Finset.mem_univ r))
      rw [boxAvg_def, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity),
        inv_mul_lt_iff₀ (by positivity : (0 : ℝ) < ((2 * K + 1 : ℕ) : ℝ) ^ j)] at hnorm
      exact hnorm.le
    have hrem : ‖∑ n ∈ symmBox j N \ img, f n‖ ≤
        ((2 * N + 1 : ℕ) : ℝ) ^ j - (M : ℝ) ^ j * ((2 * K + 1 : ℕ) : ℝ) ^ j := by
      refine (norm_sum_le _ _).trans
        ((Finset.sum_le_sum fun _ _ ↦ (CircleMethod.norm_stdExp _).le).trans_eq ?_)
      rw [Finset.sum_const, nsmul_eq_mul, mul_one, Finset.card_sdiff_of_subset himg_sub,
        Nat.cast_sub (Finset.card_le_card himg_sub), card_symmBox, himg_card]
      push_cast; ring
    have hdenom_pos : (0 : ℝ) < ((2 * N + 1 : ℕ) : ℝ) ^ j := by positivity
    have hfeq_lhs : (fun n : Fin j → ℤ ↦ CircleMethod.stdExp (gP offset n)) = f := rfl
    rw [boxAvg_def, norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hdenom_pos.le),
      hfeq_lhs, hsplit, inv_mul_le_iff₀ hdenom_pos]
    calc
      ‖(∑ r : Fin j → Fin M, ∑ q' ∈ symmBox j K, f (emb (r, q'))) +
            ∑ n ∈ symmBox j N \ img, f n‖
          ≤ (∑ r : Fin j → Fin M, ‖∑ q' ∈ symmBox j K, f (emb (r, q'))‖) +
              ‖∑ n ∈ symmBox j N \ img, f n‖ :=
            (norm_add_le _ _).trans (add_le_add (norm_sum_le _ _) le_rfl)
      _ ≤ (∑ _ : Fin j → Fin M, ((2 * K + 1 : ℕ) : ℝ) ^ j * D) +
            (((2 * N + 1 : ℕ) : ℝ) ^ j - (M : ℝ) ^ j * ((2 * K + 1 : ℕ) : ℝ) ^ j) :=
            add_le_add (Finset.sum_le_sum fun r _ ↦ hinner r) hrem
      _ = (M : ℝ) ^ j * ((2 * K + 1 : ℕ) : ℝ) ^ j * D +
            (((2 * N + 1 : ℕ) : ℝ) ^ j - (M : ℝ) ^ j * ((2 * K + 1 : ℕ) : ℝ) ^ j) := by
            simp [Finset.sum_const, Fintype.card_fin, nsmul_eq_mul, mul_assoc]
      _ = ((M * (2 * K + 1) : ℕ) : ℝ) ^ j * D +
            (((2 * N + 1 : ℕ) : ℝ) ^ j - (M : ℝ) ^ j * ((2 * K + 1 : ℕ) : ℝ) ^ j) := by
            rw [Nat.cast_mul, mul_pow]
      _ ≤ ((2 * N + 1 : ℕ) : ℝ) ^ j * D +
            (((2 * N + 1 : ℕ) : ℝ) ^ j - (M : ℝ) ^ j * ((2 * K + 1 : ℕ) : ℝ) ^ j) := by
            gcongr
            have hle : M * (2 * K + 1) ≤ 2 * N + 1 := calc
              M * (2 * K + 1) ≤ M * (2 * (K + 1)) := Nat.mul_le_mul_left M (by omega)
              _ = 2 * (M * (K + 1)) := by ring
              _ ≤ 2 * N + 1 := by omega
            exact_mod_cast hle
      _ = ((2 * N + 1 : ℕ) : ℝ) ^ j * (D +
            (1 - (((M : ℝ) * (2 * (K : ℝ) + 1)) / (2 * (N : ℝ) + 1)) ^ j)) := by
            rw [div_pow, mul_pow]
            push_cast
            field_simp [hdenom_pos.ne']
      _ ≤ ((2 * N + 1 : ℕ) : ℝ) ^ j * ((M : ℝ) ^ j * D + ε / 2) := by
            gcongr
            exact le_mul_of_one_le_left hD_pos.le
              (one_le_pow₀ (by exact_mod_cast (hM1 : 1 ≤ M)))

/-- Multivariate Weyl equidistribution theorem for `MvPolynomial`: $n \mapsto P(n)$ is box
equidistributed modulo $1$ if and only if $P$ has an irrational coefficient at some
$\alpha \ne 0$. -/
theorem isEquidistributedModOneBox_mvPolynomial_eval_iff {j : ℕ} (P : MvPolynomial (Fin j) ℝ) :
    IsEquidistributedModOneBox (fun n : Fin j → ℤ ↦ MvPolynomial.eval (fun i ↦ (n i : ℝ)) P) ↔
      ∃ α ∈ P.support, α ≠ 0 ∧ Irrational (P.coeff α) :=
  ⟨fun hs ↦ by_contra fun hnot ↦ by
    push Not at hnot
    exact not_isEquidistributedModOneBox_mvPolynomial_of_forall_not_irrational P hnot hs,
   fun hex ↦
     ((isWellDistributedModOneBox_mvPolynomial_eval_iff P).mpr hex).isEquidistributedModOneBox⟩

/-- Three-way Weyl--Lawton equivalence for multivariate polynomials modulo $1$ over boxes. -/
theorem tfae_mvPolynomial_eval_modOneBox {j : ℕ} (P : MvPolynomial (Fin j) ℝ) :
    List.TFAE [IsWellDistributedModOneBox (fun n : Fin j → ℤ ↦
        MvPolynomial.eval (fun i ↦ (n i : ℝ)) P),
      IsEquidistributedModOneBox (fun n : Fin j → ℤ ↦ MvPolynomial.eval (fun i ↦ (n i : ℝ)) P),
      ∃ α ∈ P.support, α ≠ 0 ∧ Irrational (P.coeff α)] := by
  have h1 := isWellDistributedModOneBox_mvPolynomial_eval_iff P
  have h2 := isEquidistributedModOneBox_mvPolynomial_eval_iff P
  intro x hx y hy
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx hy
  rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
    first | exact Iff.rfl | exact h1 | exact h2 | exact h1.symm | exact h2.symm |
      exact h1.trans h2.symm | exact h2.trans h1.symm

/-- Linear forms $\sum c_i n_i + c_0$ with an irrational slope $c_{i_0}$ are box well-distributed
modulo $1$. -/
theorem isWellDistributedModOneBox_linear_of_irrational {j : ℕ} (c : Fin j → ℝ) (c₀ : ℝ)
    {i₀ : Fin j} (hi₀ : Irrational (c i₀)) :
    IsWellDistributedModOneBox (fun n : Fin j → ℤ ↦ c₀ + ∑ i : Fin j, c i * (n i : ℝ)) := by
  let P : MvPolynomial (Fin j) ℝ :=
    MvPolynomial.C c₀ + ∑ i : Fin j, MvPolynomial.C (c i) * MvPolynomial.X i
  have heval : (fun n : Fin j → ℤ ↦ c₀ + ∑ i : Fin j, c i * (n i : ℝ)) =
      fun n ↦ MvPolynomial.eval (fun i ↦ (n i : ℝ)) P := by
    ext n; simp [P, MvPolynomial.eval_add]
  rw [heval, isWellDistributedModOneBox_mvPolynomial_eval_iff]
  have hne0 : (Finsupp.single i₀ 1 : Fin j →₀ ℕ) ≠ 0 := Finsupp.single_ne_zero.mpr one_ne_zero
  have hcoeff : P.coeff (Finsupp.single i₀ 1) = c i₀ := by
    change (MvPolynomial.C c₀ : MvPolynomial (Fin j) ℝ).coeff (Finsupp.single i₀ 1) +
      (∑ i : Fin j, MvPolynomial.C (c i) * MvPolynomial.X i).coeff (Finsupp.single i₀ 1) = c i₀
    simp only [MvPolynomial.coeff_C, MvPolynomial.coeff_sum, MvPolynomial.coeff_C_mul,
      MvPolynomial.coeff_X]
    rw [ite_eq_right (fun h ↦ absurd h hne0.symm), zero_add, Finset.sum_eq_single i₀]
    · simp
    · intro i _ hi
      simp [Finsupp.single_left_inj one_ne_zero, hi]
    · simp
  exact ⟨Finsupp.single i₀ 1, MvPolynomial.mem_support_iff.mpr (hcoeff ▸ hi₀.ne_zero),
    hne0, hcoeff ▸ hi₀⟩

/-- Irrational quadratic witness:
$(n_0, n_1) \mapsto \sqrt{2} n_0 n_1 + \frac{1}{2} n_0^2$
is box well-distributed modulo $1$. -/
theorem isWellDistributedModOneBox_sqrtTwo_mul_add_half_sq :
    IsWellDistributedModOneBox
      (fun n : Fin 2 → ℤ ↦
        _root_.Real.sqrt 2 * (n 0 : ℝ) * (n 1 : ℝ) + (1 / 2 : ℝ) * (n 0 : ℝ) ^ 2) := by
  let P : MvPolynomial (Fin 2) ℝ :=
    MvPolynomial.C (_root_.Real.sqrt 2) * MvPolynomial.X 0 * MvPolynomial.X 1 +
      MvPolynomial.C (1 / 2 : ℝ) * MvPolynomial.X 0 ^ 2
  have heval : (fun n : Fin 2 → ℤ ↦
      _root_.Real.sqrt 2 * (n 0 : ℝ) * (n 1 : ℝ) + (1 / 2 : ℝ) * (n 0 : ℝ) ^ 2) =
      fun n ↦ MvPolynomial.eval (fun i ↦ (n i : ℝ)) P := by
    ext n; simp [P]
  rw [heval, isWellDistributedModOneBox_mvPolynomial_eval_iff]
  let α : Fin 2 →₀ ℕ := Finsupp.single 0 1 + Finsupp.single 1 1
  have hα0 : α ≠ 0 := fun h ↦ by
    have := congrArg (fun f : Fin 2 →₀ ℕ ↦ f 0) h
    simp [α] at this
  have hcoeff : P.coeff α = _root_.Real.sqrt 2 := by
    have hmul : (MvPolynomial.C (_root_.Real.sqrt 2) * MvPolynomial.X (0 : Fin 2) *
        MvPolynomial.X 1 : MvPolynomial (Fin 2) ℝ).coeff α = _root_.Real.sqrt 2 := by
      have he : (MvPolynomial.C (_root_.Real.sqrt 2) * MvPolynomial.X (0 : Fin 2) *
          MvPolynomial.X 1 : MvPolynomial (Fin 2) ℝ) =
          MvPolynomial.monomial α (_root_.Real.sqrt 2) := by
        rw [monomial_eq_C_mul_prod_X_pow α, Fin.prod_univ_two]
        simp [α, mul_assoc]
      rw [he, MvPolynomial.coeff_monomial]
      simp
    have hsq : (MvPolynomial.C (1 / 2 : ℝ) * MvPolynomial.X (0 : Fin 2) ^ 2 :
        MvPolynomial (Fin 2) ℝ).coeff α = 0 := by
      have he : (MvPolynomial.C (1 / 2 : ℝ) * MvPolynomial.X (0 : Fin 2) ^ 2 :
          MvPolynomial (Fin 2) ℝ) = MvPolynomial.monomial (Finsupp.single 0 2) (1 / 2 : ℝ) := by
        symm
        rw [monomial_eq_C_mul_prod_X_pow (Finsupp.single 0 2), Fin.prod_univ_two]
        simp [Finsupp.single_eq_of_ne]
      rw [he, MvPolynomial.coeff_monomial]
      split_ifs with h
      · have := congrArg (fun f : Fin 2 →₀ ℕ ↦ f 1) h; simp [α] at this
      · rfl
    change (MvPolynomial.C (_root_.Real.sqrt 2) * MvPolynomial.X (0 : Fin 2) *
        MvPolynomial.X 1 : MvPolynomial (Fin 2) ℝ).coeff α +
      (MvPolynomial.C (1 / 2 : ℝ) * MvPolynomial.X (0 : Fin 2) ^ 2 :
        MvPolynomial (Fin 2) ℝ).coeff α = _root_.Real.sqrt 2
    rw [hmul, hsq, add_zero]
  exact ⟨α, MvPolynomial.mem_support_iff.mpr (hcoeff ▸ irrational_sqrt_two.ne_zero),
    hα0, hcoeff ▸ irrational_sqrt_two⟩

/-- Rational polynomials fail box equidistribution (and hence fail box well-distribution)
modulo $1$. -/
theorem not_isEquidistributedModOneBox_rat_mvPolynomial {j : ℕ} (P : MvPolynomial (Fin j) ℚ) :
    ¬ IsEquidistributedModOneBox
      (fun n : Fin j → ℤ ↦
        MvPolynomial.eval (fun i ↦ (n i : ℝ)) (MvPolynomial.map (Rat.castHom ℝ) P)) := by
  rw [isEquidistributedModOneBox_mvPolynomial_eval_iff]
  push Not
  intro α _ _
  simp [MvPolynomial.coeff_map, Rat.not_irrational]

/-- Joint box equidistribution witness for a pair of linear forms whose slopes together with $1$ are
$\mathbb{Q}$-linearly independent (so their fractional parts have mixed moment $1/4$). -/
theorem isJointlyEquidistributedModOneBox_linear_pair {j : ℕ} (c₀ c₁ : Fin j → ℝ)
    (hind : ∀ h₀ h₁ : ℤ, (h₀ ≠ 0 ∨ h₁ ≠ 0) →
      ∃ i : Fin j, Irrational ((h₀ : ℝ) * c₀ i + (h₁ : ℝ) * c₁ i)) :
    IsJointlyEquidistributedModOneBox (j := j) (m := 2)
      (fun n ↦ ![∑ i : Fin j, c₀ i * (n i : ℝ), ∑ i : Fin j, c₁ i * (n i : ℝ)]) := by
  rw [isJointlyEquidistributedModOneBox_iff_linear_comb]
  intro h hh
  have hor : h 0 ≠ 0 ∨ h 1 ≠ 0 := by
    by_contra hboth
    push Not at hboth
    apply hh
    ext i
    fin_cases i <;> simp [hboth]
  obtain ⟨i₀, hi₀⟩ := hind (h 0) (h 1) hor
  have heq : (fun n : Fin j → ℤ ↦ ∑ a : Fin 2, (h a : ℝ) *
      (![∑ i : Fin j, c₀ i * (n i : ℝ), ∑ i : Fin j, c₁ i * (n i : ℝ)] a)) =
      fun n ↦ 0 + ∑ i : Fin j, ((h 0 : ℝ) * c₀ i + (h 1 : ℝ) * c₁ i) * (n i : ℝ) := by
    ext n
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, zero_add,
      Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  rw [heq]
  exact (isWellDistributedModOneBox_linear_of_irrational _ 0 hi₀).isEquidistributedModOneBox

end PaperLib.Real
