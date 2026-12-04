/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.SeveralComplexVariables.ProperBallMap.Basic

import PaperLib.Analysis.SeveralComplexVariables.UnitaryBallInvariance
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.GroupTheory.Index
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.GroupTheory.Subgroup.Center
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.RingTheory.IntegralDomain
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Tactic.Group
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Tournament Classification and Normal Maximal Subgroups for Admissible Unitary Groups

This module establishes the cyclic squaring-tournament classification, abelian cyclicity, spectral
constraints on cyclic admissible generators, and the Miller–Moreno normal maximal subgroup lemma
for classifying unitary invariant subgroups of rational proper holomorphic ball maps:

1. **Squaring tournament on roots of unity**
   (`isAdmissibleRationalUnitaryGroup_zpowers_of_pairwise_sq`): any finite-order unitary matrix `U`
   whose generated subgroup `⟨U⟩` is fixed-point-free and whose distinct eigenvalue pairs satisfy
   `Odd (orderOf U)` and `β = α ^ 2 ∨ α = β ^ 2` generates one of the three Lichtblau–D'Angelo
   admissible root-of-unity families.
2. **Cyclicity of finite abelian fixed-point-free unitary subgroups**
   (`isCyclic_of_abelian_fixedPointFree_unitarySubgroup`): joint eigenvectors on `A`-invariant
   subspaces produce an injective multiplicative character `A →* ℂ`, forcing cyclicity.
3. **Spectral constraints and Miller–Moreno normal maximal subgroup**
   (`scalar_of_even_order_admissible`, `orderOf_eq_seven_of_three_eigenvalues_admissible`,
   `exists_normal_maximal_of_minimal_nonabelian`): even-order elements of admissible cyclic groups
   are scalar, elements with three distinct eigenvalues have order `7`, and every finite minimal
   non-abelian group admits a normal maximal proper subgroup.

## Main results

* `PaperLib.SeveralComplexVariables.isAdmissibleRationalUnitaryGroup_zpowers_of_pairwise_sq`:
  tournament classification for cyclic fixed-point-free unitary subgroups.
* `PaperLib.SeveralComplexVariables.isCyclic_of_abelian_fixedPointFree_unitarySubgroup`:
  cyclicity of finite abelian fixed-point-free unitary subgroups.
* `PaperLib.SeveralComplexVariables.scalar_of_even_order_admissible`,
  `PaperLib.SeveralComplexVariables.orderOf_eq_seven_of_three_eigenvalues_admissible`,
  `PaperLib.SeveralComplexVariables.exists_normal_maximal_of_minimal_nonabelian`: spectral and
  normal maximal subgroup lemmas for global cyclicity.

## References

* D. Lichtblau, *Invariant proper holomorphic maps between balls*, Indiana Univ. Math. J. **41**
  (1992), no. 1, 213–231.
* J. P. D'Angelo, *Several Complex Variables and the Geometry of Real Hypersurfaces*, CRC Press,
  Boca Raton, FL, 1992.
* J. A. Wolf, *Spaces of Constant Curvature*, 6th ed., AMS Chelsea Publishing, Providence, RI, 2011.
-/

public section

open Function Metric Set
open scoped ComplexConjugate InnerProductSpace Matrix Polynomial

namespace PaperLib.SeveralComplexVariables

open PaperLib.ProperBallMap

/-! ### 1. Squaring tournament and cyclic subgroup admissibility -/

section CyclicTournament

private lemma inv_val_eq_star_unitary {n : ℕ} (P : Matrix.unitaryGroup (Fin n) ℂ) :
    (P⁻¹ : Matrix.unitaryGroup (Fin n) ℂ).1 = star P.1 := by
  have h1 : P.1 * star P.1 = 1 := Matrix.mem_unitaryGroup_iff.mp P.2
  have h2 : (P⁻¹ : Matrix.unitaryGroup (Fin n) ℂ).1 * P.1 = 1 :=
    congrArg Subtype.val (inv_mul_cancel P)
  calc
    (P⁻¹ : Matrix.unitaryGroup (Fin n) ℂ).1
      = (P⁻¹ : Matrix.unitaryGroup (Fin n) ℂ).1 * (P.1 * star P.1) := by rw [h1, mul_one]
    _ = ((P⁻¹ : Matrix.unitaryGroup (Fin n) ℂ).1 * P.1) * star P.1 := by rw [Matrix.mul_assoc]
    _ = star P.1 := by rw [h2, one_mul]

private noncomputable def permUnitary {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    Matrix.unitaryGroup (Fin n) ℂ :=
  ⟨Matrix.of fun r c ↦ if r = σ c then 1 else 0, by
    rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose]
    ext i j
    rw [Matrix.mul_apply, Matrix.one_apply]
    have hsum : ∑ k : Fin n, (Matrix.of fun r c ↦ if r = σ c then (1 : ℂ) else 0)ᴴ i k *
        (Matrix.of fun r c ↦ if r = σ c then (1 : ℂ) else 0) k j =
        if σ i = σ j then 1 else 0 := by
      rw [Finset.sum_eq_single (σ j)]
      · simp [eq_comm]
      · intro k _ hk
        simp [hk]
      · intro hn; exact False.elim (hn (Finset.mem_univ _))
    rw [hsum]
    simp [σ.injective.eq_iff]⟩

private lemma conj_permUnitary_diagonal {n : ℕ} (σ : Equiv.Perm (Fin n))
    {V : Matrix.unitaryGroup (Fin n) ℂ} {d : Fin n → ℂ} (hV : V.1 = Matrix.diagonal d) :
    (MulAut.conj (permUnitary σ) V).1 = Matrix.diagonal (fun i ↦ d (σ.symm i)) := by
  change ((permUnitary σ) * V * (permUnitary σ)⁻¹).1 = _
  change (permUnitary σ).1 * V.1 * ((permUnitary σ)⁻¹ : Matrix.unitaryGroup (Fin n) ℂ).1 = _
  rw [inv_val_eq_star_unitary (permUnitary σ), Matrix.star_eq_conjTranspose, hV]
  ext r₁ r₂
  rw [Matrix.mul_assoc, Matrix.mul_apply, Finset.sum_eq_single (σ.symm r₁)]
  · rw [Matrix.mul_apply, Finset.sum_eq_single (σ.symm r₁)]
    · by_cases hr : r₁ = r₂
      · subst hr
        simp [permUnitary]
      · simp [permUnitary, hr, Ne.symm hr]
    · intro k _ hk
      simp [Matrix.diagonal_apply_ne _ (Ne.symm hk)]
    · intro hn; exact False.elim (hn (Finset.mem_univ _))
  · intro k _ hk
    have hne : r₁ ≠ σ k := fun h ↦ hk (by rw [h, Equiv.symm_apply_apply])
    simp [permUnitary, hne]
  · intro hn; exact False.elim (hn (Finset.mem_univ _))

private lemma map_zpowers_eq {G H : Type*} [Group G] [Group H] (f : G →* H) (g : G) :
    (Subgroup.zpowers g).map f = Subgroup.zpowers (f g) := by
  ext y
  simp only [Subgroup.mem_map, Subgroup.mem_zpowers_iff]
  constructor
  · rintro ⟨x, ⟨z, rfl⟩, rfl⟩
    exact ⟨z, (map_zpow f g z).symm⟩
  · rintro ⟨z, rfl⟩
    exact ⟨g ^ z, ⟨z, rfl⟩, map_zpow f g z⟩

private lemma card_filter_lt_fin {n j : ℕ} (hj : j ≤ n) :
    (Finset.univ.filter (fun i : Fin n ↦ i.1 < j)).card = j := by
  refine Eq.trans (Finset.card_bij (fun (i : Fin n) _ ↦ i.1)
    (fun i hi ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hi).2)
    (fun i₁ _ i₂ _ h ↦ Fin.ext h)
    (fun m hm ↦ ⟨⟨m, (Finset.mem_range.mp hm).trans_le hj⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hm⟩, rfl⟩))
    (Finset.card_range j)

private lemma exists_perm_two_blocks {n : ℕ} {d : Fin n → ℂ} {a b : ℂ} (_hab : a ≠ b)
    (hd : ∀ i, d i = a ∨ d i = b) :
    ∃ (j k : ℕ) (_ : j + k = n) (σ : Equiv.Perm (Fin n)),
      ∀ i : Fin n, d (σ.symm i) = if i.1 < j then a else b := by
  classical
  let A : Finset (Fin n) := Finset.univ.filter (fun i ↦ d i = a)
  let j : ℕ := A.card
  have hj_le : j ≤ n := (Finset.card_le_univ A).trans_eq (Fintype.card_fin n)
  let k : ℕ := n - j
  have hjk : j + k = n := Nat.add_sub_of_le hj_le
  let L : Finset (Fin n) := Finset.univ.filter (fun i : Fin n ↦ i.1 < j)
  have hL_card : L.card = j := card_filter_lt_fin hj_le
  have hcard1 : Fintype.card {x : Fin n // x ∈ A} = Fintype.card {x : Fin n // x ∈ L} := by
    rw [Fintype.card_coe, Fintype.card_coe, hL_card]
  have hcard2 : Fintype.card {x : Fin n // x ∉ A} = Fintype.card {x : Fin n // x ∉ L} := by
    have h1 := Fintype.card_subtype_compl (fun x : Fin n ↦ x ∈ A)
    have h2 := Fintype.card_subtype_compl (fun x : Fin n ↦ x ∈ L)
    change Fintype.card {x : Fin n // x ∉ A} =
      Fintype.card (Fin n) - Fintype.card {x // x ∈ A} at h1
    change Fintype.card {x : Fin n // x ∉ L} =
      Fintype.card (Fin n) - Fintype.card {x // x ∈ L} at h2
    rw [h1, h2, hcard1]
  let e₁ := Fintype.equivOfCardEq hcard1
  let e₂ := Fintype.equivOfCardEq hcard2
  let σ : Equiv.Perm (Fin n) :=
    (Equiv.sumCompl (· ∈ A)).symm.trans ((Equiv.sumCongr e₁ e₂).trans (Equiv.sumCompl (· ∈ L)))
  refine ⟨j, k, hjk, σ, fun i ↦ ?_⟩
  by_cases hi : i.1 < j
  · have hiL : i ∈ L := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩
    have hsymm : σ.symm i = (e₁.symm ⟨i, hiL⟩).1 := by
      simp [σ, Equiv.sumCompl_symm_apply_of_pos hiL]
    have hmemA : σ.symm i ∈ A := by
      rw [hsymm]; exact (e₁.symm ⟨i, hiL⟩).2
    simp only [hi, ↓reduceIte]
    exact (Finset.mem_filter.mp hmemA).2
  · have hiL : i ∉ L := fun h ↦ hi (Finset.mem_filter.mp h).2
    have hsymm : σ.symm i = (e₂.symm ⟨i, hiL⟩).1 := by
      simp [σ, Equiv.sumCompl_symm_apply_of_neg hiL]
    have hnotA : σ.symm i ∉ A := by
      rw [hsymm]; exact (e₂.symm ⟨i, hiL⟩).2
    have hda : d (σ.symm i) ≠ a := fun h ↦ hnotA (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
    simp only [hi, ↓reduceIte]
    exact (hd (σ.symm i)).resolve_left hda

private lemma exists_perm_three_blocks {n : ℕ} {d : Fin n → ℂ} {a b c : ℂ}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hd : ∀ i, d i = a ∨ d i = b ∨ d i = c) :
    ∃ (j k l : ℕ) (_ : j + k + l = n) (σ : Equiv.Perm (Fin n)),
      ∀ i : Fin n, d (σ.symm i) = if i.1 < j then a else if i.1 < j + k then b else c := by
  classical
  let A : Finset (Fin n) := Finset.univ.filter (fun i ↦ d i = a)
  let B : Finset (Fin n) := Finset.univ.filter (fun i ↦ d i = b)
  let C : Finset (Fin n) := Finset.univ.filter (fun i ↦ d i = c)
  let j : ℕ := A.card
  let k : ℕ := B.card
  let l : ℕ := C.card
  have hdisj_AB : Disjoint A B := Finset.disjoint_filter.mpr fun i _ ha hb ↦ hab (ha ▸ hb)
  have hdisj_AC : Disjoint A C := Finset.disjoint_filter.mpr fun i _ ha hc ↦ hac (ha ▸ hc)
  have hdisj_BC : Disjoint B C := Finset.disjoint_filter.mpr fun i _ hb hc ↦ hbc (hb ▸ hc)
  have hunion : A ∪ B ∪ C = Finset.univ := by
    ext i
    simp only [A, B, C, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    rcases hd i with h | h | h
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr h)
    · exact Or.inr h
  have hjkl : j + k + l = n := by
    have h1 : (A ∪ B ∪ C).card = n := by rw [hunion, Finset.card_univ, Fintype.card_fin]
    have hdisj_ABC : Disjoint (A ∪ B) C := Finset.disjoint_union_left.mpr ⟨hdisj_AC, hdisj_BC⟩
    rwa [Finset.card_union_of_disjoint hdisj_ABC, Finset.card_union_of_disjoint hdisj_AB] at h1
  let L_A : Finset (Fin n) := Finset.univ.filter (fun i : Fin n ↦ i.1 < j)
  let L_AB : Finset (Fin n) := Finset.univ.filter (fun i : Fin n ↦ i.1 < j + k)
  let L_B : Finset (Fin n) := L_AB \ L_A
  let L_C : Finset (Fin n) := Finset.univ \ L_AB
  have hLA_sub : L_A ⊆ L_AB := fun i hi ↦
    Finset.mem_filter.mpr ⟨Finset.mem_univ i, by have := (Finset.mem_filter.mp hi).2; omega⟩
  have hLA_card : L_A.card = j := card_filter_lt_fin (by omega)
  have hLAB_card : L_AB.card = j + k := card_filter_lt_fin (by omega)
  have hLB_card : L_B.card = k := by
    rw [Finset.card_sdiff_of_subset hLA_sub, hLAB_card, hLA_card, Nat.add_sub_cancel_left]
  have hLC_card : L_C.card = l := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
      hLAB_card]
    omega
  have heA : Fintype.card {x // x ∈ A} = Fintype.card {x // x ∈ L_A} := by
    rw [Fintype.card_coe, Fintype.card_coe, hLA_card]
  have heB : Fintype.card {x // x ∈ B} = Fintype.card {x // x ∈ L_B} := by
    rw [Fintype.card_coe, Fintype.card_coe, hLB_card]
  have heC : Fintype.card {x // x ∈ C} = Fintype.card {x // x ∈ L_C} := by
    rw [Fintype.card_coe, Fintype.card_coe, hLC_card]
  let eA := Fintype.equivOfCardEq heA
  let eB := Fintype.equivOfCardEq heB
  let eC := Fintype.equivOfCardEq heC
  let splitSrc : Fin n ≃ {x // x ∈ A} ⊕ ({x // x ∈ B} ⊕ {x // x ∈ C}) :=
    { toFun := fun i ↦
        if ha : i ∈ A then Sum.inl ⟨i, ha⟩
        else if hb : i ∈ B then Sum.inr (Sum.inl ⟨i, hb⟩)
        else Sum.inr (Sum.inr ⟨i, by
          have := Finset.mem_univ i; rw [← hunion] at this
          rcases Finset.mem_union.mp this with hab' | hc
          · exact False.elim ((Finset.mem_union.mp hab').elim ha hb)
          · exact hc⟩)
      invFun := fun s ↦ match s with
        | Sum.inl x => x.1
        | Sum.inr (Sum.inl x) => x.1
        | Sum.inr (Sum.inr x) => x.1
      left_inv := fun i ↦ by dsimp; split_ifs <;> rfl
      right_inv := fun s ↦ by
        rcases s with ⟨i, hi⟩ | (⟨i, hi⟩ | ⟨i, hi⟩)
        · simp [hi]
        · have hna : i ∉ A := Finset.disjoint_right.mp hdisj_AB hi
          simp [hna, hi]
        · have hna : i ∉ A := Finset.disjoint_right.mp hdisj_AC hi
          have hnb : i ∉ B := Finset.disjoint_right.mp hdisj_BC hi
          simp [hna, hnb] }
  let splitDst : Fin n ≃ {x // x ∈ L_A} ⊕ ({x // x ∈ L_B} ⊕ {x // x ∈ L_C}) :=
    { toFun := fun i ↦
        if ha : i ∈ L_A then Sum.inl ⟨i, ha⟩
        else if hb : i ∈ L_B then Sum.inr (Sum.inl ⟨i, hb⟩)
        else Sum.inr (Sum.inr ⟨i, by
          refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, fun hab' ↦ hb ?_⟩
          exact Finset.mem_sdiff.mpr ⟨hab', ha⟩⟩)
      invFun := fun s ↦ match s with
        | Sum.inl x => x.1
        | Sum.inr (Sum.inl x) => x.1
        | Sum.inr (Sum.inr x) => x.1
      left_inv := fun i ↦ by dsimp; split_ifs <;> rfl
      right_inv := fun s ↦ by
        rcases s with ⟨i, hi⟩ | (⟨i, hi⟩ | ⟨i, hi⟩)
        · simp [hi]
        · have hna : i ∉ L_A := (Finset.mem_sdiff.mp hi).2
          simp [hna, hi]
        · have hnab : i ∉ L_AB := (Finset.mem_sdiff.mp hi).2
          have hna : i ∉ L_A := fun h ↦ hnab (hLA_sub h)
          have hnb : i ∉ L_B := fun h ↦ hnab (Finset.mem_sdiff.mp h).1
          simp [hna, hnb] }
  let σ : Equiv.Perm (Fin n) :=
    splitSrc.trans ((Equiv.sumCongr eA (Equiv.sumCongr eB eC)).trans splitDst.symm)
  refine ⟨j, k, l, hjkl, σ, fun i ↦ ?_⟩
  by_cases h1 : i.1 < j
  · have hiLA : i ∈ L_A := Finset.mem_filter.mpr ⟨Finset.mem_univ i, h1⟩
    have hsymm : σ.symm i = (eA.symm ⟨i, hiLA⟩).1 := by
      dsimp [σ, splitDst, splitSrc]; simp [hiLA]
    have hmem : σ.symm i ∈ A := by rw [hsymm]; exact (eA.symm ⟨i, hiLA⟩).2
    simp only [h1, ↓reduceIte]
    exact (Finset.mem_filter.mp hmem).2
  · by_cases h2 : i.1 < j + k
    · have hiLA : i ∉ L_A := fun h ↦ h1 (Finset.mem_filter.mp h).2
      have hiLB : i ∈ L_B :=
        Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ i, h2⟩, hiLA⟩
      have hsymm : σ.symm i = (eB.symm ⟨i, hiLB⟩).1 := by
        dsimp [σ, splitDst, splitSrc]; simp [hiLA, hiLB]
      have hmem : σ.symm i ∈ B := by rw [hsymm]; exact (eB.symm ⟨i, hiLB⟩).2
      simp only [h1, h2, ↓reduceIte]
      exact (Finset.mem_filter.mp hmem).2
    · have hiLAB : i ∉ L_AB := fun h ↦ h2 (Finset.mem_filter.mp h).2
      have hiLA : i ∉ L_A := fun h ↦ hiLAB (hLA_sub h)
      have hiLB : i ∉ L_B := fun h ↦ hiLAB (Finset.mem_sdiff.mp h).1
      have hiLC : i ∈ L_C := Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hiLAB⟩
      have hsymm : σ.symm i = (eC.symm ⟨i, hiLC⟩).1 := by
        dsimp [σ, splitDst, splitSrc]; simp [hiLA, hiLB]
      have hmem : σ.symm i ∈ C := by rw [hsymm]; exact (eC.symm ⟨i, hiLC⟩).2
      simp only [h1, h2, ↓reduceIte]
      exact (Finset.mem_filter.mp hmem).2

/-- **Cyclic subgroup admissibility from pairwise eigenvalue squaring**: if `U ∈ U(n)` has finite
order `m ≥ 1`, `⟨U⟩` is fixed-point-free, and distinct eigenvalues of `U` on orthonormal
eigenvectors imply `Odd m` and `β = α ^ 2 ∨ α = β ^ 2`, then `⟨U⟩` is an admissible rational
unitary subgroup. -/
theorem isAdmissibleRationalUnitaryGroup_zpowers_of_pairwise_sq {n : ℕ}
    {U : Matrix.unitaryGroup (Fin n) ℂ} (hm1 : 1 ≤ orderOf U)
    (hfpf : IsFixedPointFreeUnitarySubgroup (Subgroup.zpowers U))
    (hpair : 2 ≤ orderOf U →
      ∀ {e₁ e₂ : EuclideanSpace ℂ (Fin n)}, ‖e₁‖ = 1 → ‖e₂‖ = 1 → ⟪e₁, e₂⟫_ℂ = 0 →
      ∀ {α β : ℂ}, unitaryLinearIsometryEquiv U e₁ = α • e₁ →
        unitaryLinearIsometryEquiv U e₂ = β • e₂ → α ≠ β →
        Odd (orderOf U) ∧ (β = α ^ 2 ∨ α = β ^ 2)) :
    IsAdmissibleRationalUnitaryGroup (Subgroup.zpowers U) := by
  classical
  rcases Nat.eq_zero_or_pos n with rfl | hn_pos
  · refine ⟨1, Or.inl ⟨1, 1, norm_one, le_rfl, IsPrimitiveRoot.one, ?_⟩⟩
    ext V
    have hV1 : V = 1 := by ext i; exact Fin.elim0 i
    subst hV1
    simp
  · by_cases hm2 : 2 ≤ orderOf U
    · let m : ℕ := orderOf U
      obtain ⟨P₁, d, hd_norm, hP₁_diag⟩ := exists_unitary_conj_diagonal U
      let v : Fin n → EuclideanSpace ℂ (Fin n) :=
        fun i ↦ unitaryLinearIsometryEquiv P₁⁻¹ (EuclideanSpace.single i 1)
      have hv_norm : ∀ i, ‖v i‖ = 1 := fun i ↦ by
        dsimp [v]; rw [(unitaryLinearIsometryEquiv P₁⁻¹).norm_map]; simp
      have hv_orth : ∀ {i j : Fin n}, i ≠ j → ⟪v i, v j⟫_ℂ = 0 := fun hij ↦ by
        dsimp [v]
        rw [(unitaryLinearIsometryEquiv P₁⁻¹).inner_map_map, PiLp.inner_apply]
        simp [PiLp.single_apply, hij]
      have hv_eig : ∀ i, unitaryLinearIsometryEquiv U (v i) = d i • v i := fun i ↦ by
        apply (unitaryLinearIsometryEquiv P₁).injective
        rw [map_smul]
        have h1 : unitaryLinearIsometryEquiv P₁
            (unitaryLinearIsometryEquiv U (v i)) =
            unitaryLinearIsometryEquiv (MulAut.conj P₁ U) (EuclideanSpace.single i 1) := by
          dsimp only [v, MulAut.conj_apply]
          rw [← unitaryLinearIsometryEquiv_mul_apply,
            ← unitaryLinearIsometryEquiv_mul_apply]
        have h2 : unitaryLinearIsometryEquiv P₁ (v i) = EuclideanSpace.single i 1 := by
          dsimp [v]
          rw [← unitaryLinearIsometryEquiv_mul_apply, mul_inv_cancel,
            unitaryLinearIsometryEquiv_one]; rfl
        rw [h1, h2]
        ext k
        rw [unitaryLinearIsometryEquiv_apply, hP₁_diag, Matrix.mulVec_diagonal]
        simp only [PiLp.single_apply, PiLp.smul_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
        split_ifs with hk
        · subst hk; rfl
        · rfl
      have hd_prim : ∀ i : Fin n, IsPrimitiveRoot (d i) m := fun i ↦ by
        have hpow_eig : ∀ r : ℕ,
            unitaryLinearIsometryEquiv (U ^ r) (v i) = (d i ^ r) • v i := fun r ↦ by
          induction r with
          | zero => simp
          | succ r ih =>
            rw [pow_succ', unitaryLinearIsometryEquiv_mul_apply, ih, map_smul, hv_eig i,
              smul_smul, pow_succ]
        have hvi_ne : v i ≠ 0 := fun h0 ↦ by have := hv_norm i; simp [h0] at this
        have hdm : d i ^ m = 1 := by
          have hm_u : unitaryLinearIsometryEquiv (U ^ m) (v i) = v i := by
            dsimp [m]; rw [pow_orderOf_eq_one, unitaryLinearIsometryEquiv_one]; rfl
          rw [hpow_eig m] at hm_u
          exact sub_eq_zero.mp ((smul_eq_zero.mp
            (by rw [sub_smul, one_smul, hm_u, sub_self] : (d i ^ m - 1) • v i = 0)).resolve_right
            hvi_ne)
        refine (IsPrimitiveRoot.iff_def (d i) m).mpr ⟨hdm, fun l hl ↦ ?_⟩
        by_contra hndvd
        let rem := l % m
        have hrem_lt : rem < m := Nat.mod_lt l (by omega)
        have hrem_pos : 0 < rem := Nat.pos_of_ne_zero (fun h0 ↦ hndvd (Nat.dvd_of_mod_eq_zero h0))
        have hd_rem : d i ^ rem = 1 := by
          have hdiv := Nat.div_add_mod l m
          have h1 : d i ^ l = (d i ^ m) ^ (l / m) * d i ^ rem := by
            conv_lhs => rw [← hdiv, pow_add, pow_mul]
          rwa [hl, hdm, one_pow, one_mul, eq_comm] at h1
        have hU_rem_ne : U ^ rem ≠ 1 := pow_ne_one_of_lt_orderOf hrem_pos.ne' hrem_lt
        refine hfpf (U ^ rem) (Subgroup.pow_mem _ (Subgroup.mem_zpowers U) rem) hU_rem_ne (v i)
          hvi_ne ?_
        rw [hpow_eig rem, hd_rem, one_smul]
      let S : Finset ℂ := Finset.univ.image d
      have hS_pair : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → Odd m ∧ (y = x ^ 2 ∨ x = y ^ 2) := by
        intro x hx y hy hxy
        obtain ⟨i₁, _, rfl⟩ := Finset.mem_image.mp hx
        obtain ⟨i₂, _, rfl⟩ := Finset.mem_image.mp hy
        have hij : i₁ ≠ i₂ := fun h ↦ hxy (h ▸ rfl)
        exact hpair hm2 (hv_norm i₁) (hv_norm i₂) (hv_orth hij) (hv_eig i₁) (hv_eig i₂) hxy
      let i₀ : Fin n := ⟨0, hn_pos⟩
      have hi₀_S : d i₀ ∈ S := Finset.mem_image_of_mem d (Finset.mem_univ i₀)
      have hS_pos : 1 ≤ S.card := Finset.card_pos.mpr ⟨d i₀, hi₀_S⟩
      by_cases hcard1 : S.card = 1
      · obtain ⟨η, hS_eq⟩ := Finset.card_eq_one.mp hcard1
        have hdi : ∀ i, d i = η := fun i ↦
          Finset.mem_singleton.mp (hS_eq ▸ Finset.mem_image_of_mem d (Finset.mem_univ i))
        have hη_norm : ‖η‖ = 1 := hdi i₀ ▸ hd_norm i₀
        have hη_prim : IsPrimitiveRoot η m := hdi i₀ ▸ hd_prim i₀
        refine ⟨P₁, Or.inl ⟨m, η, hη_norm, hm1, hη_prim, ?_⟩⟩
        rw [map_zpowers_eq]
        simp only [MulEquiv.coe_toMonoidHom]
        congr 1
        apply Subtype.ext
        rw [hP₁_diag, scalarRootUnitary_val]
        ext i j
        simp [Matrix.diagonal_apply, hdi]
      · by_cases hcard2 : S.card = 2
        · obtain ⟨x, y, hxy, hS_eq⟩ := Finset.card_eq_two.mp hcard2
          have hxS : x ∈ S := hS_eq ▸ Finset.mem_insert_self x {y}
          have hyS : y ∈ S := hS_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self y)
          obtain ⟨hodd, hsq⟩ := hS_pair x hxS y hyS hxy
          have htwo : ∃ η ∈ S, (∀ i, d i = η ∨ d i = η ^ 2) ∧ η ≠ η ^ 2 := by
            rcases hsq with rfl | rfl
            · refine ⟨x, hxS, fun i ↦ ?_, hxy⟩
              have hi : d i ∈ ({x, x ^ 2} : Finset ℂ) :=
                hS_eq ▸ Finset.mem_image_of_mem d (Finset.mem_univ i)
              simpa using hi
            · refine ⟨y, hyS, fun i ↦ ?_, hxy.symm⟩
              have hi : d i ∈ ({y ^ 2, y} : Finset ℂ) :=
                hS_eq ▸ Finset.mem_image_of_mem d (Finset.mem_univ i)
              rcases Finset.mem_insert.mp hi with h1 | h2
              · exact Or.inr h1
              · exact Or.inl (Finset.mem_singleton.mp h2)
          obtain ⟨η, hηS, hd_two, hη_ne⟩ := htwo
          obtain ⟨i_η, _, rfl⟩ := Finset.mem_image.mp hηS
          obtain ⟨j, k, hjk, σ, hσ⟩ := exists_perm_two_blocks hη_ne hd_two
          refine ⟨permUnitary σ * P₁, Or.inr (Or.inl ⟨m, j, k, hjk, d i_η, hd_norm i_η, hodd,
            hd_prim i_η, ?_⟩)⟩
          rw [map_zpowers_eq]
          simp only [MulEquiv.coe_toMonoidHom]
          congr 1
          apply Subtype.ext
          have hconj_mul : MulAut.conj (permUnitary σ * P₁) U =
              MulAut.conj (permUnitary σ) (MulAut.conj P₁ U) := by
            change (permUnitary σ * P₁) * U * (permUnitary σ * P₁)⁻¹ =
              permUnitary σ * (P₁ * U * P₁⁻¹) * (permUnitary σ)⁻¹
            group
          rw [hconj_mul, conj_permUnitary_diagonal σ hP₁_diag, twoBlockRootUnitary_val]
          ext r c
          simp [Matrix.diagonal_apply, hσ]
        · have hcard3 : 3 ≤ S.card := by omega
          obtain ⟨a, haS⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
          have hcard_ea : 2 ≤ (S.erase a).card := by rw [Finset.card_erase_of_mem haS]; omega
          obtain ⟨b, hb_ea⟩ := Finset.card_pos.mp (by omega : 0 < (S.erase a).card)
          have hbS : b ∈ S := Finset.mem_of_mem_erase hb_ea
          have hba : b ≠ a := Finset.ne_of_mem_erase hb_ea
          have hcard_eab : 1 ≤ ((S.erase a).erase b).card := by
            rw [Finset.card_erase_of_mem hb_ea]; omega
          obtain ⟨c, hc_eab⟩ := Finset.card_pos.mp (by omega : 0 < ((S.erase a).erase b).card)
          have hcb : c ≠ b := Finset.ne_of_mem_erase hc_eab
          have hca : c ≠ a := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hc_eab)
          have hcS : c ∈ S := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hc_eab)
          obtain ⟨hodd, hab_sq⟩ := hS_pair a haS b hbS hba.symm
          have hsq_inj : ∀ z₁ ∈ S, ∀ z₂ ∈ S, z₁ ^ 2 = z₂ ^ 2 → z₁ = z₂ := by
            intro z₁ hz₁ z₂ hz₂ h12
            obtain ⟨i₁, _, rfl⟩ := Finset.mem_image.mp hz₁
            obtain ⟨i₂, _, rfl⟩ := Finset.mem_image.mp hz₂
            obtain ⟨s, hs⟩ := hodd
            have h1 : (d i₁ ^ 2) ^ (s + 1) = d i₁ := by
              rw [← pow_mul, show 2 * (s + 1) = m + 1 by omega, pow_add, (hd_prim i₁).pow_eq_one,
                one_mul, pow_one]
            have h2 : (d i₂ ^ 2) ^ (s + 1) = d i₂ := by
              rw [← pow_mul, show 2 * (s + 1) = m + 1 by omega, pow_add, (hd_prim i₂).pow_eq_one,
                one_mul, pow_one]
            rw [← h1, h12, h2]
          have htourn : ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S,
              x ≠ y → x ≠ z → y ≠ z → y = x ^ 2 →
              m = 7 ∧ z = x ^ 4 ∧ ∀ w ∈ S, w = x ∨ w = x ^ 2 ∨ w = x ^ 4 := by
            intro x hx y hy z hz hxy hxz hyz hy_eq
            have hxz_sq : x = z ^ 2 := by
              rcases (hS_pair x hx z hz hxz).2 with h1 | h2
              · exact False.elim (hyz (hy_eq.trans h1.symm))
              · exact h2
            have hyz_sq : z = x ^ 4 := by
              rcases (hS_pair y hy z hz hyz).2 with h1 | h2
              · rw [h1, hy_eq, ← pow_mul]
              · exact False.elim (hxy (hxz_sq.trans h2.symm))
            obtain ⟨ix, _, rfl⟩ := Finset.mem_image.mp hx
            have hx8 : d ix ^ 8 = d ix := by
              calc
                d ix ^ 8 = (d ix ^ 4) ^ 2 := by ring
                _ = z ^ 2 := by rw [← hyz_sq]
                _ = d ix := hxz_sq.symm
            have hx_ne0 : d ix ≠ 0 := (hd_prim ix).ne_zero (by omega)
            have hx7 : d ix ^ 7 = 1 := by
              apply mul_left_cancel₀ hx_ne0
              rw [mul_one, ← pow_succ', hx8]
            have hm_dvd7 : m ∣ 7 := ((hd_prim ix).pow_eq_one_iff_dvd 7).mp hx7
            have hm7 : m = 7 :=
              ((Nat.dvd_prime (by decide : Nat.Prime 7)).mp hm_dvd7).resolve_left (by omega)
            refine ⟨hm7, hyz_sq, fun w hw ↦ ?_⟩
            by_cases hwx : w = d ix
            · exact Or.inl hwx
            · rcases (hS_pair (d ix) hx w hw (Ne.symm hwx)).2 with hw1 | hw2
              · exact Or.inr (Or.inl hw1)
              · have hwz : w = z := hsq_inj w hw z hz (hw2.symm.trans hxz_sq)
                exact Or.inr (Or.inr (hwz.trans hyz_sq))
          have hex_η : ∃ η ∈ S, m = 7 ∧
              (∀ i, d i = η ∨ d i = η ^ 2 ∨ d i = η ^ 4) ∧
              η ≠ η ^ 2 ∧ η ≠ η ^ 4 ∧ η ^ 2 ≠ η ^ 4 := by
            rcases hab_sq with hba2 | hab2
            · obtain ⟨hm7, hc4, hall⟩ :=
                htourn a haS b hbS c hcS hba.symm hca.symm hcb.symm hba2
              refine ⟨a, haS, hm7, fun i ↦ hall (d i) (Finset.mem_image_of_mem d
                (Finset.mem_univ i)), ?_, ?_, ?_⟩
              · exact hba2 ▸ hba.symm
              · exact hc4 ▸ hca.symm
              · rw [← hba2, ← hc4]; exact hcb.symm
            · obtain ⟨hm7, hc4, hall⟩ :=
                htourn b hbS a haS c hcS hba hcb.symm hca.symm hab2
              refine ⟨b, hbS, hm7, fun i ↦ hall (d i) (Finset.mem_image_of_mem d
                (Finset.mem_univ i)), ?_, ?_, ?_⟩
              · exact hab2 ▸ hba
              · exact hc4 ▸ hcb.symm
              · rw [← hab2, ← hc4]; exact hca.symm
          obtain ⟨η, hηS, hm7, hd_three, h12, h14, h24⟩ := hex_η
          obtain ⟨i_η, _, rfl⟩ := Finset.mem_image.mp hηS
          obtain ⟨j, k, l, hjkl, σ, hσ⟩ := exists_perm_three_blocks h12 h14 h24 hd_three
          refine ⟨permUnitary σ * P₁, Or.inr (Or.inr ⟨j, k, l, hjkl, d i_η, hd_norm i_η,
            hn_pos, hm7 ▸ hd_prim i_η, ?_⟩)⟩
          rw [map_zpowers_eq]
          simp only [MulEquiv.coe_toMonoidHom]
          congr 1
          apply Subtype.ext
          have hconj_mul : MulAut.conj (permUnitary σ * P₁) U =
              MulAut.conj (permUnitary σ) (MulAut.conj P₁ U) := by
            change (permUnitary σ * P₁) * U * (permUnitary σ * P₁)⁻¹ =
              permUnitary σ * (P₁ * U * P₁⁻¹) * (permUnitary σ)⁻¹
            group
          rw [hconj_mul, conj_permUnitary_diagonal σ hP₁_diag, threeBlockRootUnitary_val]
          ext r c_idx
          simp [Matrix.diagonal_apply, hσ]
    · have hm_eq1 : orderOf U = 1 := by omega
      have hU1 : U = 1 := orderOf_eq_one_iff.mp hm_eq1
      subst hU1
      refine ⟨1, Or.inl ⟨1, 1, norm_one, le_rfl, IsPrimitiveRoot.one, ?_⟩⟩
      rw [map_zpowers_eq, map_one]
      congr 1
      apply Subtype.ext
      simp [Matrix.diagonal_one]

end CyclicTournament

/-! ### 2. Cyclicity of finite abelian fixed-point-free unitary subgroups -/

section AbelianCyclic

private lemma exists_joint_eigenvector_on_subspace {n : ℕ}
    {A : Subgroup (Matrix.unitaryGroup (Fin n) ℂ)}
    (hab : ∀ x ∈ A, ∀ y ∈ A, x * y = y * x) :
    ∀ (d : ℕ) (_hd : 1 ≤ d) (W : Submodule ℂ (EuclideanSpace ℂ (Fin n))),
      Module.finrank ℂ W = d →
      (∀ a ∈ A, ∀ w ∈ W, unitaryLinearIsometryEquiv a w ∈ W) →
      ∃ v ∈ W, v ≠ 0 ∧ ∀ a ∈ A, ∃ c : ℂ, unitaryLinearIsometryEquiv a v = c • v := by
  intro d
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro hd W hdim hinv
    by_cases hscalar : ∀ a ∈ A, ∃ c : ℂ, ∀ w ∈ W, unitaryLinearIsometryEquiv a w = c • w
    · have hW_ne_bot : W ≠ ⊥ := fun hbot ↦ by
        rw [hbot, finrank_bot] at hdim; omega
      obtain ⟨v, hvW, hv_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hW_ne_bot
      refine ⟨v, hvW, hv_ne, fun a ha ↦ ?_⟩
      obtain ⟨c, hc⟩ := hscalar a ha
      exact ⟨c, hc v hvW⟩
    · push Not at hscalar
      obtain ⟨a₀, ha₀, hnon_sc⟩ := hscalar
      have hW_pos : 0 < Module.finrank ℂ W := by omega
      have : Nontrivial W := Module.finrank_pos_iff.mp hW_pos
      let T₀ : Module.End ℂ W :=
        ((unitaryLinearIsometryEquiv a₀).toLinearEquiv.toLinearMap).restrict (hinv a₀ ha₀)
      obtain ⟨μ, hμ⟩ := Module.End.exists_eigenvalue T₀
      let W₀ : Submodule ℂ W := Module.End.genEigenspace T₀ μ 1
      have hW₀_ne_bot : W₀ ≠ ⊥ := Module.End.hasEigenvalue_iff.mp hμ
      have hW₀_ne_top : W₀ ≠ ⊤ := by
        intro htop
        obtain ⟨w, hwW, hw_ne⟩ := hnon_sc μ
        have hw_mem : (⟨w, hwW⟩ : W) ∈ W₀ := htop ▸ Submodule.mem_top
        rw [Module.End.mem_genEigenspace_one] at hw_mem
        exact hw_ne (congrArg Subtype.val hw_mem)
      let W' : Submodule ℂ (EuclideanSpace ℂ (Fin n)) := W₀.map W.subtype
      have hW'_le : W' ≤ W := fun x hx ↦ by
        rcases Submodule.mem_map.mp hx with ⟨u, _, rfl⟩; exact u.2
      have hW'_dim_eq : Module.finrank ℂ W' = Module.finrank ℂ W₀ :=
        Submodule.finrank_map_subtype_eq W W₀
      have hW₀_pos : 1 ≤ Module.finrank ℂ W₀ := by
        obtain ⟨u, huW₀, hu_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hW₀_ne_bot
        have : Nontrivial W₀ := ⟨⟨u, huW₀⟩, 0, fun h ↦ hu_ne (congrArg Subtype.val h)⟩
        exact Module.finrank_pos
      have hW₀_lt : Module.finrank ℂ W₀ < d := hdim ▸ Submodule.finrank_lt hW₀_ne_top
      have hW'_inv : ∀ a ∈ A, ∀ x ∈ W', unitaryLinearIsometryEquiv a x ∈ W' := by
        intro a ha x hx
        rcases Submodule.mem_map.mp hx with ⟨⟨x₀, hxW⟩, hxW₀, rfl⟩
        have hx_eig : unitaryLinearIsometryEquiv a₀ x₀ = μ • x₀ := by
          rw [Module.End.mem_genEigenspace_one] at hxW₀
          exact congrArg Subtype.val hxW₀
        have hax_W : unitaryLinearIsometryEquiv a x₀ ∈ W := hinv a ha x₀ hxW
        refine Submodule.mem_map.mpr ⟨⟨unitaryLinearIsometryEquiv a x₀, hax_W⟩, ?_, rfl⟩
        rw [Module.End.mem_genEigenspace_one]
        apply Subtype.ext
        change unitaryLinearIsometryEquiv a₀ (unitaryLinearIsometryEquiv a x₀) =
          μ • unitaryLinearIsometryEquiv a x₀
        rw [← unitaryLinearIsometryEquiv_mul_apply, hab a₀ ha₀ a ha,
          unitaryLinearIsometryEquiv_mul_apply, hx_eig, map_smul]
      obtain ⟨v, hvW', hv_ne, hv_eig⟩ :=
        ih (Module.finrank ℂ W') (hW'_dim_eq ▸ hW₀_lt) (hW'_dim_eq ▸ hW₀_pos) W' rfl hW'_inv
      exact ⟨v, hW'_le hvW', hv_ne, hv_eig⟩

/-- **Cyclicity of finite abelian fixed-point-free unitary subgroups**: for `1 ≤ n`, every finite
abelian fixed-point-free subgroup `A ≤ U(n)` is cyclic. -/
theorem isCyclic_of_abelian_fixedPointFree_unitarySubgroup {n : ℕ} (hn : 1 ≤ n)
    {A : Subgroup (Matrix.unitaryGroup (Fin n) ℂ)}
    (hfin : (A : Set (Matrix.unitaryGroup (Fin n) ℂ)).Finite)
    (hab : ∀ x ∈ A, ∀ y ∈ A, x * y = y * x)
    (hfpf : IsFixedPointFreeUnitarySubgroup A) :
    IsCyclic A := by
  classical
  have : Finite A := hfin.to_subtype
  have hdim_top : Module.finrank ℂ (⊤ : Submodule ℂ (EuclideanSpace ℂ (Fin n))) = n := by
    rw [finrank_top, finrank_euclideanSpace_fin]
  obtain ⟨v, _, hv_ne, hv_eig⟩ :=
    exists_joint_eigenvector_on_subspace hab n hn ⊤ hdim_top (fun _ _ _ _ ↦ trivial)
  choose χ_fn hχ_fn using fun a : A ↦ hv_eig a.1 a.2
  have hχ_uniq : ∀ (c₁ c₂ : ℂ), c₁ • v = c₂ • v → c₁ = c₂ := fun c₁ c₂ h ↦
    sub_eq_zero.mp ((smul_eq_zero.mp
      (by rw [sub_smul, h, sub_self] : (c₁ - c₂) • v = 0)).resolve_right hv_ne)
  let χ : A →* ℂ :=
    { toFun := χ_fn
      map_one' := hχ_uniq _ 1 (by simpa using (hχ_fn 1).symm)
      map_mul' := fun a b ↦ hχ_uniq _ _ (by
        have h1 := hχ_fn (a * b)
        change unitaryLinearIsometryEquiv (a.1 * b.1) v = _ at h1
        rw [unitaryLinearIsometryEquiv_mul_apply, hχ_fn b, map_smul, hχ_fn a,
          smul_smul, mul_comm (χ_fn b) (χ_fn a)] at h1
        exact h1.symm) }
  have hχ_inj : Function.Injective χ := by
    intro a b hab_eq
    by_contra hne
    let w : A := b⁻¹ * a
    have hw_ne : w.1 ≠ 1 := fun h1 ↦ hne (inv_mul_eq_one.mp (Subtype.ext h1)).symm
    have hχw : χ w = 1 := by
      have hmul : χ b * χ w = χ b * 1 := by
        rw [← map_mul, mul_one, show b * w = a from mul_inv_cancel_left b a, hab_eq]
      have hχb_ne : χ b ≠ 0 := by
        intro h0
        have hbv := hχ_fn b
        change unitaryLinearIsometryEquiv b.1 v = χ b • v at hbv
        rw [h0, zero_smul] at hbv
        exact hv_ne ((map_eq_zero_iff _ (unitaryLinearIsometryEquiv b.1).injective).mp hbv)
      exact mul_left_cancel₀ hχb_ne hmul
    refine hfpf w.1 w.2 hw_ne v hv_ne ?_
    have hwv := hχ_fn w
    change unitaryLinearIsometryEquiv w.1 v = χ w • v at hwv
    rwa [hχw, one_smul] at hwv
  exact isCyclic_of_injective_ringHom χ hχ_inj

end AbelianCyclic

/-! ### 3. Spectral constraints and Miller–Moreno normal maximal subgroups -/

section SpectralAndMaximalNormal

/-- Any unitary matrix `U` of even multiplicative order generating an admissible rational unitary
subgroup is a scalar multiple of the identity matrix. -/
theorem scalar_of_even_order_admissible {n : ℕ} (hn : 1 ≤ n)
    {U : Matrix.unitaryGroup (Fin n) ℂ} (heven : Even (orderOf U))
    (hadm : IsAdmissibleRationalUnitaryGroup (Subgroup.zpowers U)) :
    ∃ c : ℂ, U.1 = c • (1 : Matrix (Fin n) (Fin n) ℂ) := by
  rcases hadm with ⟨P, hcases⟩
  have hcard_map : Nat.card ((Subgroup.zpowers U).map (MulAut.conj P).toMonoidHom) = orderOf U := by
    rw [map_zpowers_eq, Nat.card_zpowers]
    simp only [MulEquiv.coe_toMonoidHom]
    exact MulEquiv.orderOf_eq (MulAut.conj P) U
  rcases hcases with ⟨m, η, hη, _, _, hEq⟩ | ⟨m, j, k, hjk, η, hη, hodd, hprim, hEq⟩ |
      ⟨j, k, l, hjkl, η, hη, _, hprim, hEq⟩
  · have hmem : MulAut.conj P U ∈ Subgroup.zpowers (scalarRootUnitary n η hη) := by
      rw [← hEq]; exact Subgroup.mem_map_of_mem _ (Subgroup.mem_zpowers U)
    obtain ⟨z, hz⟩ := Subgroup.mem_zpowers_iff.mp hmem
    have hscalar_zpow : ∀ r : ℤ,
        ((scalarRootUnitary n η hη) ^ r).1 = (η ^ r) • (1 : Matrix (Fin n) (Fin n) ℂ) := by
      have hnat : ∀ k : ℕ, ((scalarRootUnitary n η hη) ^ k).1 =
          (η ^ k) • (1 : Matrix (Fin n) (Fin n) ℂ) := fun k ↦ by
        induction k with
        | zero => ext i j; simp
        | succ k ih =>
          change ((scalarRootUnitary n η hη) ^ k).1 *
            (scalarRootUnitary n η hη).1 = _
          rw [ih, scalarRootUnitary_val]
          ext i j
          by_cases hij : i = j <;> simp [hij, pow_succ]
      intro r
      cases r with
      | ofNat k => simpa using hnat k
      | negSucc k =>
        rw [zpow_negSucc]
        have hinv := inv_val_eq_star_unitary ((scalarRootUnitary n η hη) ^ (k + 1))
        rw [hinv, Matrix.star_eq_conjTranspose, hnat (k + 1)]
        have hη_star : star (η ^ (k + 1)) = (η ^ (k + 1))⁻¹ := by
          have hm : η ^ (k + 1) * star (η ^ (k + 1)) = 1 := by
            change η ^ (k + 1) * (starRingEnd ℂ) (η ^ (k + 1)) = 1
            rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_pow, hη, one_pow, one_pow,
              Complex.ofReal_one]
          have hne : η ^ (k + 1) ≠ 0 := pow_ne_zero _ (by intro h0; simp [h0] at hη)
          exact mul_left_cancel₀ hne (hm.trans (mul_inv_cancel₀ hne).symm)
        ext i j
        by_cases hij : i = j
        · subst hij; simp [hη_star]
        · simp [hij, Ne.symm hij]
    refine ⟨η ^ z, ?_⟩
    have hconj_val : (MulAut.conj P U).1 = (η ^ z) • 1 := by rw [← hz, hscalar_zpow z]
    have hback : U = P⁻¹ * (MulAut.conj P U) * P := by change U = P⁻¹ * (P * U * P⁻¹) * P; group
    have hP_inv : (P⁻¹ : Matrix.unitaryGroup (Fin n) ℂ).1 * P.1 = 1 :=
      congrArg Subtype.val (inv_mul_cancel P)
    calc
      U.1 = (P⁻¹ : Matrix.unitaryGroup (Fin n) ℂ).1 * (MulAut.conj P U).1 * P.1 :=
        congrArg Subtype.val hback
      _ = (P⁻¹ : Matrix.unitaryGroup (Fin n) ℂ).1 * ((η ^ z) • 1) * P.1 := by rw [hconj_val]
      _ = (η ^ z) • ((P⁻¹ : Matrix.unitaryGroup (Fin n) ℂ).1 * P.1) := by simp
      _ = (η ^ z) • 1 := by rw [hP_inv]
  · exfalso
    rw [hEq, natCard_zpowers_twoBlockRootUnitary hn hjk hodd hη hprim] at hcard_map
    rw [← hcard_map] at heven
    exact Nat.not_even_iff_odd.mpr hodd heven
  · exfalso
    rw [hEq, natCard_zpowers_threeBlockRootUnitary hn hjkl hη hprim] at hcard_map
    rw [← hcard_map] at heven
    exact absurd heven (by decide)

/-- Any unitary matrix `U` generating an admissible rational unitary subgroup and admitting three
distinct eigenvalues on `EuclideanSpace ℂ (Fin n)` has multiplicative order `7`. -/
theorem orderOf_eq_seven_of_three_eigenvalues_admissible {n : ℕ} (hn : 1 ≤ n)
    {U : Matrix.unitaryGroup (Fin n) ℂ}
    (hadm : IsAdmissibleRationalUnitaryGroup (Subgroup.zpowers U))
    {μ : Fin 3 → ℂ} {v : Fin 3 → EuclideanSpace ℂ (Fin n)}
    (hv_ne : ∀ r, v r ≠ 0)
    (hv_eig : ∀ r, unitaryLinearIsometryEquiv U (v r) = μ r • v r)
    (hdistinct : Pairwise (fun r s ↦ μ r ≠ μ s)) :
    orderOf U = 7 := by
  rcases hadm with ⟨P, hcases⟩
  have hdiag_mem : ∀ d : Fin n → ℂ, (MulAut.conj P U).1 = Matrix.diagonal d →
      ∀ r : Fin 3, ∃ i : Fin n, μ r = d i := by
    intro d hdiag r
    let w := unitaryLinearIsometryEquiv P (v r)
    have hw_ne : w ≠ 0 :=
      fun h0 ↦ hv_ne r ((map_eq_zero_iff _ (unitaryLinearIsometryEquiv P).injective).mp h0)
    have hex_i : ∃ i : Fin n, w i ≠ 0 := by
      by_contra hall; push Not at hall; exact hw_ne (by ext i; exact hall i)
    obtain ⟨i, hi_nz⟩ := hex_i
    have hconj_w : unitaryLinearIsometryEquiv (MulAut.conj P U) w = μ r • w := by
      dsimp [w, MulAut.conj_apply]
      rw [unitaryLinearIsometryEquiv_mul_apply,
        unitaryLinearIsometryEquiv_mul_apply,
        unitaryLinearIsometryEquiv_inv, LinearIsometryEquiv.symm_apply_apply, hv_eig r,
        map_smul]
    have hc := congrArg (fun x : EuclideanSpace ℂ (Fin n) ↦ x i) hconj_w
    simp only [unitaryLinearIsometryEquiv_apply, hdiag, Matrix.mulVec_diagonal,
      PiLp.smul_apply, smul_eq_mul] at hc
    exact ⟨i, (mul_eq_zero.mp (by linear_combination -hc : (μ r - d i) * w i = 0)).resolve_right
      hi_nz |> sub_eq_zero.mp⟩
  have hdiag_zpow : ∀ (D : Matrix.unitaryGroup (Fin n) ℂ) (d : Fin n → ℂ),
      (∀ i, ‖d i‖ = 1) → D.1 = Matrix.diagonal d →
      ∀ z : ℤ, (D ^ z).1 = Matrix.diagonal (fun i ↦ d i ^ z) := by
    intro D d hd hD z
    have hnat : ∀ k : ℕ, (D ^ k).1 = Matrix.diagonal (fun i ↦ d i ^ k) := fun k ↦ by
      induction k with
      | zero => ext i j; simp [Matrix.one_apply, Matrix.diagonal_apply]
      | succ k ih =>
        change (D ^ k).1 * D.1 = _
        rw [ih, hD, Matrix.diagonal_mul_diagonal]; rfl
    cases z with
    | ofNat k => simpa using hnat k
    | negSucc k =>
      rw [zpow_negSucc, inv_val_eq_star_unitary (D ^ (k + 1)), Matrix.star_eq_conjTranspose,
        hnat (k + 1)]
      ext i j
      by_cases hij : i = j
      · subst hij
        simp only [Matrix.conjTranspose_apply, Matrix.diagonal_apply_eq]
        have hm : d i ^ (k + 1) * star (d i ^ (k + 1)) = 1 := by
          change d i ^ (k + 1) * (starRingEnd ℂ) (d i ^ (k + 1)) = 1
          rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_pow, hd i, one_pow, one_pow,
            Complex.ofReal_one]
        have hne : d i ^ (k + 1) ≠ 0 := pow_ne_zero _ (by intro h0; have := hd i; simp [h0] at this)
        exact mul_left_cancel₀ hne (hm.trans (mul_inv_cancel₀ hne).symm)
      · simp [Matrix.diagonal_apply_ne _ hij, Matrix.diagonal_apply_ne _ (Ne.symm hij)]
  rcases hcases with ⟨m, η, hη, _, _, hEq⟩ | ⟨m, j, k, hjk, η, hη, _, _, hEq⟩ |
      ⟨j, k, l, hjkl, η, hη, _, hprim, hEq⟩
  · exfalso
    have hmem : MulAut.conj P U ∈ Subgroup.zpowers (scalarRootUnitary n η hη) := by
      rw [← hEq]; exact Subgroup.mem_map_of_mem _ (Subgroup.mem_zpowers U)
    obtain ⟨z, hz⟩ := Subgroup.mem_zpowers_iff.mp hmem
    have hdiag := hdiag_zpow _ _ (fun _ ↦ hη) (scalarRootUnitary_val n η hη) z
    rw [hz] at hdiag
    obtain ⟨_, hi₀⟩ := hdiag_mem _ hdiag 0
    obtain ⟨_, hi₁⟩ := hdiag_mem _ hdiag 1
    exact hdistinct (by decide : (0 : Fin 3) ≠ 1) (hi₀.trans hi₁.symm)
  · exfalso
    have hmem : MulAut.conj P U ∈ Subgroup.zpowers (twoBlockRootUnitary j k hjk η hη) := by
      rw [← hEq]; exact Subgroup.mem_map_of_mem _ (Subgroup.mem_zpowers U)
    obtain ⟨z, hz⟩ := Subgroup.mem_zpowers_iff.mp hmem
    have hd_norm2 : ∀ i : Fin n, ‖if i.1 < j then η else η ^ 2‖ = 1 := fun i ↦ by
      split_ifs <;> simp [hη]
    have hdiag := hdiag_zpow _ _ hd_norm2 (twoBlockRootUnitary_val j k hjk η hη) z
    rw [hz] at hdiag
    have htwo : ∀ r : Fin 3, μ r = η ^ z ∨ μ r = (η ^ 2) ^ z := fun r ↦ by
      obtain ⟨i, hi⟩ := hdiag_mem _ hdiag r
      rw [hi]; split_ifs; exacts [Or.inl rfl, Or.inr rfl]
    rcases htwo 0 with h0 | h0 <;> rcases htwo 1 with h1 | h1 <;> rcases htwo 2 with h2 | h2
    · exact hdistinct (by decide : (0 : Fin 3) ≠ 1) (h0.trans h1.symm)
    · exact hdistinct (by decide : (0 : Fin 3) ≠ 1) (h0.trans h1.symm)
    · exact hdistinct (by decide : (0 : Fin 3) ≠ 2) (h0.trans h2.symm)
    · exact hdistinct (by decide : (1 : Fin 3) ≠ 2) (h1.trans h2.symm)
    · exact hdistinct (by decide : (1 : Fin 3) ≠ 2) (h1.trans h2.symm)
    · exact hdistinct (by decide : (0 : Fin 3) ≠ 2) (h0.trans h2.symm)
    · exact hdistinct (by decide : (0 : Fin 3) ≠ 1) (h0.trans h1.symm)
    · exact hdistinct (by decide : (0 : Fin 3) ≠ 1) (h0.trans h1.symm)
  · have hcard : Nat.card ((Subgroup.zpowers U).map (MulAut.conj P).toMonoidHom) = 7 := by
      rw [hEq, natCard_zpowers_threeBlockRootUnitary hn hjkl hη hprim]
    rw [map_zpowers_eq, Nat.card_zpowers] at hcard
    simp only [MulEquiv.coe_toMonoidHom] at hcard
    rw [MulEquiv.orderOf_eq (MulAut.conj P) U] at hcard
    exact hcard

/-- **Miller–Moreno normal maximal subgroup lemma**: every finite non-abelian group `H` all of whose
proper subgroups are abelian possesses a normal maximal proper subgroup. -/
theorem exists_normal_maximal_of_minimal_nonabelian {H : Type*} [Group H] [Finite H]
    (hnonab : ¬ ∀ x y : H, x * y = y * x)
    (hproper_ab : ∀ K : Subgroup H, K ≠ ⊤ → ∀ x ∈ K, ∀ y ∈ K, x * y = y * x) :
    ∃ M : Subgroup H, M.Normal ∧ M ≠ ⊤ ∧ (∀ K : Subgroup H, M < K → K = ⊤) := by
  classical
  cases nonempty_fintype H
  let Z : Subgroup H := Subgroup.center H
  have hZ_ne_top : Z ≠ ⊤ := by
    intro htop
    apply hnonab
    intro x y
    have hx : x ∈ Z := htop ▸ Subgroup.mem_top x
    exact (Subgroup.mem_center_iff.mp hx y).symm
  let isMaxProper (M : Subgroup H) : Prop := M ≠ ⊤ ∧ ∀ K : Subgroup H, M < K → K = ⊤
  let 𝓜 : Finset (Subgroup H) := Finset.univ.filter isMaxProper
  have hex_max : ∀ K : Subgroup H, K ≠ ⊤ → ∃ M ∈ 𝓜, K ≤ M := by
    intro K hK
    let S_K : Finset (Subgroup H) := Finset.univ.filter (fun M : Subgroup H ↦ K ≤ M ∧ M ≠ ⊤)
    have hSK_ne : S_K.Nonempty := ⟨K, Finset.mem_filter.mpr ⟨Finset.mem_univ K, le_rfl, hK⟩⟩
    obtain ⟨M, hM_SK, hM_max⟩ :=
      Finset.exists_max_image S_K (fun M : Subgroup H ↦ Nat.card M) hSK_ne
    obtain ⟨hKM, hM_ne⟩ := (Finset.mem_filter.mp hM_SK).2
    refine ⟨M, Finset.mem_filter.mpr ⟨Finset.mem_univ M, hM_ne, fun M' hMM' ↦ ?_⟩, hKM⟩
    by_contra hM'_ne
    have hM'_SK : M' ∈ S_K :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ M', hKM.trans hMM'.le, hM'_ne⟩
    have hle_card := hM_max M' hM'_SK
    have hlt_card : Nat.card M < Nat.card M' := by
      obtain ⟨x, hxM', hxM⟩ := IsConcreteLE.exists_of_lt hMM'
      have hinj : Function.Injective (Subgroup.inclusion hMM'.le) :=
        Subgroup.inclusion_injective hMM'.le
      have hc := Fintype.card_lt_of_injective_of_notMem _ hinj (b := ⟨x, hxM'⟩)
        (fun ⟨y, hy⟩ ↦ by
          have hy_eq : (y : H) = x := congrArg Subtype.val hy
          exact hxM (hy_eq ▸ y.2))
      rwa [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card] at hc
    omega
  have hZ_le : ∀ M ∈ 𝓜, Z ≤ M := by
    intro M hM
    obtain ⟨hM_ne, hM_max⟩ := (Finset.mem_filter.mp hM).2
    let MZ : Subgroup H :=
      { carrier := {x : H | ∃ m ∈ M, ∃ z ∈ Z, x = m * z}
        one_mem' := ⟨1, M.one_mem, 1, Z.one_mem, (mul_one 1).symm⟩
        mul_mem' := by
          rintro _ _ ⟨m₁, hm₁, z₁, hz₁, rfl⟩ ⟨m₂, hm₂, z₂, hz₂, rfl⟩
          refine ⟨m₁ * m₂, M.mul_mem hm₁ hm₂, z₁ * z₂, Z.mul_mem hz₁ hz₂, ?_⟩
          have hcomm := (Subgroup.mem_center_iff.mp hz₁ m₂).symm
          calc
            (m₁ * z₁) * (m₂ * z₂) = m₁ * (z₁ * m₂) * z₂ := by group
            _ = m₁ * (m₂ * z₁) * z₂ := by rw [hcomm]
            _ = (m₁ * m₂) * (z₁ * z₂) := by group
        inv_mem' := by
          rintro _ ⟨m, hm, z, hz, rfl⟩
          refine ⟨m⁻¹, M.inv_mem hm, z⁻¹, Z.inv_mem hz, ?_⟩
          have hcomm := Subgroup.mem_center_iff.mp (Z.inv_mem hz) m⁻¹
          rw [mul_inv_rev, hcomm] }
    have hM_le_MZ : M ≤ MZ := fun m hm ↦ ⟨m, hm, 1, Z.one_mem, (mul_one m).symm⟩
    have hZ_le_MZ : Z ≤ MZ := fun z hz ↦ ⟨1, M.one_mem, z, hz, (one_mul z).symm⟩
    have hMZ_ab : ∀ x ∈ MZ, ∀ y ∈ MZ, x * y = y * x := by
      rintro _ ⟨m₁, hm₁, z₁, hz₁, rfl⟩ _ ⟨m₂, hm₂, z₂, hz₂, rfl⟩
      have hm12 := hproper_ab M hM_ne m₁ hm₁ m₂ hm₂
      have hz1 : ∀ g : H, g * z₁ = z₁ * g := Subgroup.mem_center_iff.mp hz₁
      have hz2 : ∀ g : H, g * z₂ = z₂ * g := Subgroup.mem_center_iff.mp hz₂
      calc
        (m₁ * z₁) * (m₂ * z₂) = m₁ * (z₁ * m₂) * z₂ := by group
        _ = m₁ * (m₂ * z₁) * z₂ := by rw [← hz1 m₂]
        _ = (m₁ * m₂) * (z₁ * z₂) := by group
        _ = (m₂ * m₁) * (z₂ * z₁) := by rw [hm12, hz1 z₂]
        _ = m₂ * (m₁ * z₂) * z₁ := by group
        _ = m₂ * (z₂ * m₁) * z₁ := by rw [hz2 m₁]
        _ = (m₂ * z₂) * (m₁ * z₁) := by group
    have hMZ_ne_top : MZ ≠ ⊤ := fun htop ↦
      hnonab fun x y ↦ hMZ_ab x (htop ▸ Subgroup.mem_top x) y (htop ▸ Subgroup.mem_top y)
    have hMZ_eq : MZ = M := by
      by_contra hne
      exact hMZ_ne_top (hM_max MZ (lt_of_le_of_ne hM_le_MZ (Ne.symm hne)))
    exact hMZ_eq ▸ hZ_le_MZ
  have hinf_eq_Z : ∀ M₁ ∈ 𝓜, ∀ M₂ ∈ 𝓜, M₁ ≠ M₂ → ∀ w : H, w ∈ M₁ → w ∈ M₂ → w ∈ Z := by
    intro M₁ hM₁ M₂ hM₂ hne12 w hw1 hw2
    obtain ⟨hM₁_ne, hM₁_max⟩ := (Finset.mem_filter.mp hM₁).2
    obtain ⟨hM₂_ne, hM₂_max⟩ := (Finset.mem_filter.mp hM₂).2
    let Cw : Subgroup H :=
      { carrier := {x : H | x * w = w * x}
        one_mem' := by simp
        mul_mem' := fun {a b} ha hb ↦ by
          change (a * b) * w = w * (a * b)
          have ha' : a * w = w * a := ha
          have hb' : b * w = w * b := hb
          rw [mul_assoc, hb', ← mul_assoc, ha', mul_assoc]
        inv_mem' := fun {a} ha ↦ by
          change a⁻¹ * w = w * a⁻¹
          have haw : w * a = a * w := ha.symm
          calc
            a⁻¹ * w = a⁻¹ * (w * a) * a⁻¹ := by group
            _ = a⁻¹ * (a * w) * a⁻¹ := by rw [haw]
            _ = w * a⁻¹ := by group }
    have hM₁_Cw : M₁ ≤ Cw := fun x hx ↦ hproper_ab M₁ hM₁_ne x hx w hw1
    have hM₂_Cw : M₂ ≤ Cw := fun x hx ↦ hproper_ab M₂ hM₂_ne x hx w hw2
    have hnot_le : ¬ M₂ ≤ M₁ := fun hle ↦
      hM₁_ne (hM₂_max M₁ (lt_of_le_of_ne hle hne12.symm))
    obtain ⟨x₂, hx₂_M₂, hx₂_not_M₁⟩ := IsConcreteLE.not_le_iff_exists.mp hnot_le
    have hM₁_lt_Cw : M₁ < Cw :=
      lt_of_le_of_ne hM₁_Cw fun hEq ↦ hx₂_not_M₁ (hEq ▸ hM₂_Cw hx₂_M₂)
    have hCw_top : Cw = ⊤ := hM₁_max Cw hM₁_lt_Cw
    exact Subgroup.mem_center_iff.mpr fun g ↦ by
      have hg : g ∈ Cw := hCw_top ▸ Subgroup.mem_top g
      exact hg
  let slice (M : Subgroup H) : Finset H := Finset.univ.filter (fun x : H ↦ x ∈ M ∧ x ∉ Z)
  have hpart_eq : Finset.univ.filter (fun x : H ↦ x ∉ Z) = 𝓜.biUnion slice := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, slice]
    constructor
    · intro hxZ
      have hzp_ne : Subgroup.zpowers x ≠ ⊤ := fun htop ↦ by
        refine hxZ (Subgroup.mem_center_iff.mpr fun g ↦ ?_)
        obtain ⟨z, rfl⟩ := Subgroup.mem_zpowers_iff.mp (htop ▸ Subgroup.mem_top g)
        exact Commute.zpow_left rfl z
      obtain ⟨M, hM, hxM⟩ := hex_max (Subgroup.zpowers x) hzp_ne
      exact ⟨M, hM, hxM (Subgroup.mem_zpowers x), hxZ⟩
    · rintro ⟨_, _, _, hxZ⟩
      exact hxZ
  have hpart_disj : (𝓜 : Set (Subgroup H)).PairwiseDisjoint slice := by
    intro M₁ hM₁ M₂ hM₂ hne12
    exact Finset.disjoint_left.mpr fun x hx1 hx2 ↦
      (Finset.mem_filter.mp hx1).2.2
        (hinf_eq_Z M₁ hM₁ M₂ hM₂ hne12 x (Finset.mem_filter.mp hx1).2.1
          (Finset.mem_filter.mp hx2).2.1)
  have hcard_slice : ∀ M ∈ 𝓜, (slice M).card = Nat.card M - Nat.card Z := by
    intro M hM
    have hZM := hZ_le M hM
    let fM : Finset H := Finset.univ.filter (· ∈ M)
    let fZ : Finset H := Finset.univ.filter (· ∈ Z)
    have hfZ_sub : fZ ⊆ fM := fun x hx ↦
      Finset.mem_filter.mpr ⟨Finset.mem_univ x, hZM (Finset.mem_filter.mp hx).2⟩
    have hslice_sdiff : slice M = fM \ fZ := by
      ext x; simp [slice, fM, fZ]
    have hfM_card : fM.card = Nat.card M := by
      rw [Nat.card_eq_fintype_card]; exact (Fintype.card_of_subtype fM fun _ ↦ by simp [fM]).symm
    have hfZ_card : fZ.card = Nat.card Z := by
      rw [Nat.card_eq_fintype_card]; exact (Fintype.card_of_subtype fZ fun _ ↦ by simp [fZ]).symm
    rw [hslice_sdiff, Finset.card_sdiff_of_subset hfZ_sub, hfM_card, hfZ_card]
  have hcard_HZ : (Finset.univ.filter (fun x : H ↦ x ∉ Z)).card = Nat.card H - Nat.card Z := by
    let fZ : Finset H := Finset.univ.filter (· ∈ Z)
    have hsdiff : Finset.univ.filter (fun x : H ↦ x ∉ Z) = Finset.univ \ fZ := by
      ext x; simp [fZ]
    have hfZ_card : fZ.card = Nat.card Z := by
      rw [Nat.card_eq_fintype_card]; exact (Fintype.card_of_subtype fZ fun _ ↦ by simp [fZ]).symm
    rw [hsdiff, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
      Nat.card_eq_fintype_card, hfZ_card]
  have hsum_eq : Nat.card H - Nat.card Z = ∑ M ∈ 𝓜, (Nat.card M - Nat.card Z) := by
    have hc := congrArg Finset.card hpart_eq
    rw [hcard_HZ, Finset.card_biUnion hpart_disj] at hc
    exact hc.trans (Finset.sum_congr rfl hcard_slice)
  by_contra hno_normal
  have hnot_norm : ∀ M ∈ 𝓜, ¬ M.Normal := fun M hM hN ↦ by
    obtain ⟨hM_ne, hM_max⟩ := (Finset.mem_filter.mp hM).2
    exact hno_normal ⟨M, hN, hM_ne, hM_max⟩
  let conjSub (g : H) (M : Subgroup H) : Subgroup H := M.map (MulAut.conj g).toMonoidHom
  have hconj_mul : ∀ (g₁ g₂ : H) (M : Subgroup H),
      conjSub (g₁ * g₂) M = conjSub g₁ (conjSub g₂ M) := fun g₁ g₂ M ↦ by
    dsimp [conjSub]
    rw [Subgroup.map_map, MulAut.conj.map_mul]; rfl
  have hconj_one : ∀ M : Subgroup H, conjSub 1 M = M := fun M ↦ by
    dsimp [conjSub]; rw [map_one]; exact Subgroup.map_id M
  have hconj_card : ∀ (g : H) (M : Subgroup H), Nat.card (conjSub g M) = Nat.card M :=
    fun g M ↦ Nat.card_congr (M.equivMapOfInjective _ (MulAut.conj g).injective).toEquiv.symm
  have hconj_mem : ∀ g : H, ∀ M ∈ 𝓜, conjSub g M ∈ 𝓜 := by
    intro g M hM
    obtain ⟨hM_ne, hM_max⟩ := (Finset.mem_filter.mp hM).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, fun K hK ↦ ?_⟩
    · intro htop
      apply hM_ne
      have h1 := congrArg (conjSub g⁻¹) htop
      rw [← hconj_mul, inv_mul_cancel, hconj_one] at h1
      rw [h1]
      ext x
      simp only [conjSub, Subgroup.mem_map, Subgroup.mem_top, true_and, iff_true]
      exact ⟨g * x * g⁻¹, by change g⁻¹ * (g * x * g⁻¹) * (g⁻¹)⁻¹ = x; group⟩
    · have hlt_back : M < conjSub g⁻¹ K := by
        have hle : M ≤ conjSub g⁻¹ K := fun m hm ↦ by
          have hgm : MulAut.conj g m ∈ K := hK.le (Subgroup.mem_map_of_mem _ hm)
          exact ⟨MulAut.conj g m, hgm, by change g⁻¹ * (g * m * g⁻¹) * (g⁻¹)⁻¹ = m; group⟩
        refine lt_of_le_of_ne hle fun hEq ↦ hK.ne ?_
        have h1 := congrArg (conjSub g) hEq
        rwa [← hconj_mul, mul_inv_cancel, hconj_one] at h1
      have hback_top := hM_max (conjSub g⁻¹ K) hlt_back
      have h1 := congrArg (conjSub g) hback_top
      rw [← hconj_mul, mul_inv_cancel, hconj_one] at h1
      rw [h1]
      ext x
      simp only [conjSub, Subgroup.mem_map, Subgroup.mem_top, true_and, iff_true]
      exact ⟨g⁻¹ * x * g, by change g * (g⁻¹ * x * g) * g⁻¹ = x; group⟩
  let orb (M : Subgroup H) : Finset (Subgroup H) := Finset.univ.image (fun g : H ↦ conjSub g M)
  have horb_sub : ∀ M ∈ 𝓜, orb M ⊆ 𝓜 := by
    intro M hM M' hM'
    rcases Finset.mem_image.mp hM' with ⟨g, _, rfl⟩
    exact hconj_mem g M hM
  have hZ_norm : Z.Normal :=
    ⟨fun z hz g ↦ by rw [Subgroup.mem_center_iff.mp hz g, mul_inv_cancel_right]; exact hz⟩
  have horb_stats : ∀ M ∈ 𝓜,
      2 ≤ (orb M).card ∧
      (orb M).card * Nat.card M = Nat.card H ∧
      2 * Nat.card Z ≤ Nat.card M ∧
      ∑ M' ∈ orb M, (Nat.card M' - Nat.card Z) =
        Nat.card H - (orb M).card * Nat.card Z ∧
      Nat.card H ≤ 2 * ∑ M' ∈ orb M, (Nat.card M' - Nat.card Z) := by
    intro M hM
    obtain ⟨hM_ne, hM_max⟩ := (Finset.mem_filter.mp hM).2
    let Stab : Subgroup H :=
      { carrier := {g : H | conjSub g M = M}
        one_mem' := hconj_one M
        mul_mem' := fun {a b} ha hb ↦ by change conjSub (a * b) M = M; rw [hconj_mul, hb, ha]
        inv_mem' := fun {a} ha ↦ by
          change conjSub a⁻¹ M = M
          have h1 := congrArg (conjSub a⁻¹) ha
          rwa [← hconj_mul, inv_mul_cancel, hconj_one, eq_comm] at h1 }
    have hM_le_Stab : M ≤ Stab := by
      intro m hm
      change M.map (MulAut.conj m).toMonoidHom = M
      ext x
      simp only [Subgroup.mem_map, MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
      exact ⟨fun ⟨y, hy, hxy⟩ ↦ hxy ▸ M.mul_mem (M.mul_mem hm hy) (M.inv_mem hm),
        fun hx ↦ ⟨m⁻¹ * x * m, M.mul_mem (M.mul_mem (M.inv_mem hm) hx) hm, by group⟩⟩
    have hStab_eq_M : Stab = M := by
      by_contra hne
      have htop : Stab = ⊤ := hM_max Stab (lt_of_le_of_ne hM_le_Stab (Ne.symm hne))
      refine hnot_norm M hM ⟨fun m hm g ↦ ?_⟩
      have hg_mem : g ∈ Stab := htop ▸ Subgroup.mem_top g
      have hg_stab : conjSub g M = M := hg_mem
      rw [← hg_stab]
      exact Subgroup.mem_map_of_mem _ hm
    let φ : H ⧸ M → Subgroup H :=
      Quotient.lift (fun g : H ↦ conjSub g M) fun g₁ g₂ hrel ↦ by
        have hmem_M : g₁⁻¹ * g₂ ∈ M := QuotientGroup.leftRel_apply.mp hrel
        have hm_stab : g₁⁻¹ * g₂ ∈ Stab := hStab_eq_M.symm ▸ hmem_M
        have hstab : conjSub (g₁⁻¹ * g₂) M = M := hm_stab
        have h1 := congrArg (conjSub g₁) hstab
        rwa [← hconj_mul, mul_inv_cancel_left, eq_comm] at h1
    have hφ_inj : Function.Injective φ := by
      refine Quotient.ind₂ fun g₁ g₂ heq ↦ Quotient.sound (QuotientGroup.leftRel_apply.mpr ?_)
      rw [← hStab_eq_M]
      change conjSub (g₁⁻¹ * g₂) M = M
      change conjSub g₁ M = conjSub g₂ M at heq
      have h1 := congrArg (conjSub g₁⁻¹) heq
      rwa [← hconj_mul, inv_mul_cancel, hconj_one, ← hconj_mul, eq_comm] at h1
    have horb_card : (orb M).card = M.index := by
      have himg : Finset.univ.image φ = orb M := by
        ext K
        simp only [Finset.mem_image, Finset.mem_univ, true_and, orb]
        exact ⟨fun ⟨q, hq⟩ ↦ Quotient.inductionOn q (fun g hg ↦ ⟨g, hg⟩) hq,
          fun ⟨g, hg⟩ ↦ ⟨QuotientGroup.mk g, hg⟩⟩
      rw [← himg, Finset.card_image_of_injective _ hφ_inj, Finset.card_univ, Subgroup.index,
        Nat.card_eq_fintype_card]
    have hidx_mul : M.index * Nat.card M = Nat.card H := M.index_mul_card
    have hidx_ge2 : 2 ≤ M.index := by
      have hpos : 0 < M.index := by
        have hH_pos : 0 < Nat.card H := Nat.card_pos
        nlinarith
      by_contra hlt
      have h1 : M.index = 1 := by omega
      have hcard_eq : Nat.card M = Nat.card H := by rw [← hidx_mul, h1, one_mul]
      refine hM_ne ?_
      ext x
      simp only [Subgroup.mem_top, iff_true]
      by_contra hx
      have hlt_c : Fintype.card M < Fintype.card H :=
        Fintype.card_lt_of_injective_of_notMem Subtype.val Subtype.val_injective
          (b := x) (fun ⟨y, hy⟩ ↦ hx (hy ▸ y.2))
      rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card] at hcard_eq
      omega
    have hZ_lt_M : Z < M := lt_of_le_of_ne (hZ_le M hM) fun hZM ↦
      hnot_norm M hM (hZM ▸ hZ_norm)
    have h2Z_le_M : 2 * Nat.card Z ≤ Nat.card M := by
      let ZM : Subgroup M := Z.subgroupOf M
      have hZM_mul : ZM.index * Nat.card ZM = Nat.card M := ZM.index_mul_card
      have hZM_card : Nat.card ZM = Nat.card Z :=
        Nat.card_congr (Z.subgroupOfEquivOfLe (hZ_le M hM)).toEquiv
      obtain ⟨m₀, hm₀M, hm₀Z⟩ := IsConcreteLE.exists_of_lt hZ_lt_M
      have hZM_lt : Fintype.card ZM < Fintype.card M :=
        Fintype.card_lt_of_injective_of_notMem Subtype.val Subtype.val_injective
          (b := ⟨m₀, hm₀M⟩) (fun ⟨y, hy⟩ ↦ by
            have hy_eq : (y.1 : H) = m₀ := congrArg Subtype.val hy
            exact hm₀Z (hy_eq ▸ y.2))
      rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card] at hZM_lt
      have hZM_idx2 : 2 ≤ ZM.index := by
        by_contra hlt2
        have h01 : ZM.index = 0 ∨ ZM.index = 1 := by omega
        rcases h01 with h0 | h1
        · rw [h0] at hZM_mul; omega
        · rw [h1] at hZM_mul; omega
      calc
        2 * Nat.card Z = 2 * Nat.card ZM := by rw [hZM_card]
        _ ≤ ZM.index * Nat.card ZM := Nat.mul_le_mul_right _ hZM_idx2
        _ = Nat.card M := hZM_mul
    have horb_const : ∀ M' ∈ orb M, Nat.card M' - Nat.card Z = Nat.card M - Nat.card Z := by
      intro M' hM'
      rcases Finset.mem_image.mp hM' with ⟨g, _, rfl⟩
      rw [hconj_card]
    have hsum_orb : ∑ M' ∈ orb M, (Nat.card M' - Nat.card Z) =
        (orb M).card * (Nat.card M - Nat.card Z) := by
      rw [Finset.sum_congr rfl horb_const, Finset.sum_const, smul_eq_mul]
    rw [horb_card] at hsum_orb ⊢
    refine ⟨hidx_ge2, hidx_mul, h2Z_le_M, ?_, ?_⟩
    · rw [hsum_orb, Nat.mul_sub_left_distrib, hidx_mul]
    · rw [hsum_orb]
      have hsub_ge : Nat.card M ≤ 2 * (Nat.card M - Nat.card Z) := by omega
      calc
        Nat.card H = M.index * Nat.card M := hidx_mul.symm
        _ ≤ M.index * (2 * (Nat.card M - Nat.card Z)) := Nat.mul_le_mul_left _ hsub_ge
        _ = 2 * (M.index * (Nat.card M - Nat.card Z)) := by ring
  have hex_notZ : ∃ x : H, x ∉ Z := by
    by_contra hall; push Not at hall
    exact hZ_ne_top (by ext x; simp [hall x])
  obtain ⟨x₀, hx₀Z⟩ := hex_notZ
  have hx₀_mem : x₀ ∈ 𝓜.biUnion slice := hpart_eq ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx₀Z⟩
  obtain ⟨M₁, hM₁, _⟩ := Finset.mem_biUnion.mp hx₀_mem
  have hZ_pos : 1 ≤ Nat.card Z := Nat.card_pos
  have hZ_le_H : Nat.card Z ≤ Nat.card H := by
    have hc := (Fintype.card_le_of_injective _ (Subgroup.inclusion_injective (hZ_le M₁ hM₁))).trans
      (Fintype.card_le_of_injective _ M₁.subtype_injective)
    rwa [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card] at hc
  obtain ⟨hk1_ge2, hk1_mul, h2Z_M1, hsum_orb1, hhalf1⟩ := horb_stats M₁ hM₁
  by_cases horb_all : orb M₁ = 𝓜
  · rw [← horb_all, hsum_orb1] at hsum_eq
    have hkZ_le : (orb M₁).card * Nat.card Z ≤ Nat.card H := by
      calc
        (orb M₁).card * Nat.card Z ≤ (orb M₁).card * (Nat.card M₁ / 2) :=
          Nat.mul_le_mul_left _ (by omega)
        _ ≤ (orb M₁).card * Nat.card M₁ := Nat.mul_le_mul_left _ (Nat.div_le_self _ 2)
        _ = Nat.card H := hk1_mul
    have hkZ_gt : Nat.card Z < (orb M₁).card * Nat.card Z := by
      calc
        Nat.card Z = 1 * Nat.card Z := (one_mul _).symm
        _ < 2 * Nat.card Z := by omega
        _ ≤ (orb M₁).card * Nat.card Z := Nat.mul_le_mul_right _ hk1_ge2
    omega
  · have hsub1 : orb M₁ ⊆ 𝓜 := horb_sub M₁ hM₁
    have hex_M₂ : ∃ M₂ ∈ 𝓜, M₂ ∉ orb M₁ := by
      by_contra hall; push Not at hall
      exact horb_all (Finset.Subset.antisymm hsub1 hall)
    obtain ⟨M₂, hM₂, hM₂_not⟩ := hex_M₂
    obtain ⟨_, _, _, _, hhalf2⟩ := horb_stats M₂ hM₂
    have hdisj_orb : Disjoint (orb M₁) (orb M₂) := by
      refine Finset.disjoint_left.mpr fun K hK1 hK2 ↦ hM₂_not ?_
      rcases Finset.mem_image.mp hK1 with ⟨g₁, _, rfl⟩
      rcases Finset.mem_image.mp hK2 with ⟨g₂, _, h12⟩
      have hM₂_eq : M₂ = conjSub (g₂⁻¹ * g₁) M₁ := by
        have h1 := congrArg (conjSub g₂⁻¹) h12
        rwa [← hconj_mul, ← hconj_mul, inv_mul_cancel, hconj_one] at h1
      rw [hM₂_eq]
      exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
    have hunion_sub : orb M₁ ∪ orb M₂ ⊆ 𝓜 :=
      Finset.union_subset hsub1 (horb_sub M₂ hM₂)
    have hsum_ge : ∑ M' ∈ orb M₁, (Nat.card M' - Nat.card Z) +
        ∑ M' ∈ orb M₂, (Nat.card M' - Nat.card Z) ≤ Nat.card H - Nat.card Z := by
      rw [hsum_eq, ← Finset.sum_union hdisj_orb]
      exact Finset.sum_le_sum_of_subset hunion_sub
    omega

end SpectralAndMaximalNormal

end PaperLib.SeveralComplexVariables
