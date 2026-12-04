/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.Group.Subgroup.Defs
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Dynamics.PeriodicPts.Defs
public import Mathlib.LinearAlgebra.Basis.Basic
public import Mathlib.LinearAlgebra.Basis.Defs
public import PaperLib.NumberTheory.Automorphic.DefiniteUnitaryBaseChange.SatakeEquidistribution

import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Dynamics.PeriodicPts.Lemmas
import Mathlib.GroupTheory.Coset.Card
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Symmetric-Group Invariant-Subspace Density Bounds

Canonical textbook combinatorics of invariant-subspace proportions in symmetric groups `S_d`,
their module-theoretic and conjugate-union formulations, and coupling with quantitative
split-prime Satake equidistribution on definite unitary groups (Serre 2003; Guralnick--Maroti
2011; Shin--Templier 2016).

## Main definitions and results

- `invariantSubsetFinset`, `invariantSubsetDensity`, `standardIntransitiveSubgroup`,
  `properInvariantSubsetUnion`, `zeroCycleLen`, `zeroOrbit`, `zeroCycleFiber`
- `card_zeroCycleFiber`, `card_invariantSubsetFinset_three_mul_le`,
  `invariantSubsetDensity_le_two_thirds`,
  `symmetricGroup_invariantSubspace_density_le_27_div_32`,
  `symmetricGroup_invariantSubspace_density_lt_seven_eighths`
- `permBasisAction`, `coordSubspace`, `submoduleStabilizerFinset`,
  `mem_invariantSubsetFinset_iff_exists_invariant_coordSubspace`,
  `submoduleStabilizer_density_le_half`, `intransitiveSubgroup_conjugateUnion_density_le_27_div_32`
- `empiricalInvariantSubspaceMass`,
  `empirical_nonInvariantSubspace_pos_of_satake_equidistribution`,
  `empirical_invariantSubspaceMass_lt_seven_eighths_of_equidistribution`

## References

- R. M. Guralnick and A. Maroti, J. Algebra **331** (2011), MR2774656.
- J.-P. Serre, *On a theorem of Jordan*, Bull. Amer. Math. Soc. (N.S.) **40** (2003), no. 4,
  429--440, MR1997347.
- S. W. Shin and N. Templier, *Sato--Tate theorem for families and low-lying zeros of automorphic
  L-functions*, Invent. Math. **203** (2016), no. 1, 1--177, MR3437868.
-/

public noncomputable section

open scoped BigOperators

namespace PaperLib.NumberTheory.Automorphic.DefiniteUnitaryBaseChange

private lemma perm_inv_apply {α : Type*} (σ : Equiv.Perm α) (x : α) : σ⁻¹ (σ x) = x := by
  change (σ⁻¹ * σ) x = x; rw [inv_mul_cancel, Equiv.Perm.one_apply]

private lemma perm_apply_inv {α : Type*} (σ : Equiv.Perm α) (x : α) : σ (σ⁻¹ x) = x := by
  change (σ * σ⁻¹) x = x; rw [mul_inv_cancel, Equiv.Perm.one_apply]

/-! ### 1. Invariant Subset Locus and Structural Symmetries -/

/-- The finite locus `C_s(d) ⊆ S_d` of permutations stabilizing some `s`-element subset of
`Fin d`. -/
@[expose] def invariantSubsetFinset (d s : ℕ) : Finset (Equiv.Perm (Fin d)) :=
  Finset.univ.filter fun σ => ∃ A : Finset (Fin d), A.card = s ∧ ∀ x ∈ A, σ x ∈ A

/-- Normalized density `|C_s(d)| / d!` of `C_s(d)` in `S_d`. -/
@[expose] def invariantSubsetDensity (d s : ℕ) : ℝ :=
  ((invariantSubsetFinset d s).card : ℝ) / (Nat.factorial d : ℝ)

/-- Definitional expansion of `invariantSubsetDensity d s`. -/
theorem invariantSubsetDensity_eq (d s : ℕ) :
    invariantSubsetDensity d s = ((invariantSubsetFinset d s).card : ℝ) / (Nat.factorial d : ℝ) :=
  rfl

/-- Standard intransitive maximal subgroup `H_{d, s} ≤ S_d` stabilizing `{i : Fin d | i < s}`. -/
@[expose] def standardIntransitiveSubgroup (d s : ℕ) : Subgroup (Equiv.Perm (Fin d)) where
  carrier := {σ | ∀ i : Fin d, i.1 < s → (σ i).1 < s}
  mul_mem' {σ τ} hσ hτ i hi := hσ (τ i) (hτ i hi)
  one_mem' _ hi := hi
  inv_mem' {σ} hσ := by
    let I : Finset (Fin d) := Finset.univ.filter fun i => i.1 < s
    have heq : I.image σ = I := Finset.eq_of_subset_of_card_le
      (fun y hy => by
        rcases Finset.mem_image.mp hy with ⟨x, hx, rfl⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hσ x (Finset.mem_filter.mp hx).2⟩)
      (by rw [Finset.card_image_of_injective _ σ.injective])
    intro i hi
    have hiI : i ∈ I := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩
    rw [← heq] at hiI
    rcases Finset.mem_image.mp hiI with ⟨x, hx, hxσ⟩
    rw [show σ⁻¹ i = x by rw [← hxσ]; exact Equiv.symm_apply_apply σ x]
    exact (Finset.mem_filter.mp hx).2

/-- Membership characterization for `standardIntransitiveSubgroup d s`. -/
theorem mem_standardIntransitiveSubgroup {d s : ℕ} {σ : Equiv.Perm (Fin d)} :
    σ ∈ standardIntransitiveSubgroup d s ↔ ∀ i : Fin d, i.1 < s → (σ i).1 < s := Iff.rfl

/-- Union `U(d) = ⋃_{1 ≤ s < d} C_s(d)` of permutations stabilizing some proper nonempty subset. -/
@[expose] def properInvariantSubsetUnion (d : ℕ) : Finset (Equiv.Perm (Fin d)) :=
  (Finset.Ico 1 d).biUnion (invariantSubsetFinset d)

/-- Membership characterization for `invariantSubsetFinset d s`. -/
theorem mem_invariantSubsetFinset {d s : ℕ} {σ : Equiv.Perm (Fin d)} :
    σ ∈ invariantSubsetFinset d s ↔
      ∃ A : Finset (Fin d), A.card = s ∧ ∀ x ∈ A, σ x ∈ A := by
  simp [invariantSubsetFinset]

/-- At `s = 0`, every permutation stabilizes `∅`, so `C_0(d) = S_d`. -/
@[simp]
theorem invariantSubsetFinset_zero (d : ℕ) : invariantSubsetFinset d 0 = Finset.univ := by
  ext σ; simp only [mem_invariantSubsetFinset, Finset.mem_univ, iff_true]
  exact ⟨∅, rfl, fun _ h => False.elim (Finset.notMem_empty _ h)⟩

/-- At `s = d`, every permutation stabilizes `Finset.univ`, so `C_d(d) = S_d`. -/
@[simp]
theorem invariantSubsetFinset_self (d : ℕ) : invariantSubsetFinset d d = Finset.univ := by
  ext σ; simp only [mem_invariantSubsetFinset, Finset.mem_univ, iff_true]
  exact ⟨Finset.univ, by simp, fun _ _ => Finset.mem_univ _⟩

/-- At `s = 0`, the invariant-subset density is `1`. -/
@[simp]
theorem invariantSubsetDensity_zero (d : ℕ) : invariantSubsetDensity d 0 = 1 := by
  unfold invariantSubsetDensity
  rw [invariantSubsetFinset_zero, Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
  exact div_self (by exact_mod_cast Nat.factorial_ne_zero d)

/-- At `s = d`, the invariant-subset density is `1`. -/
@[simp]
theorem invariantSubsetDensity_self (d : ℕ) : invariantSubsetDensity d d = 1 := by
  unfold invariantSubsetDensity
  rw [invariantSubsetFinset_self, Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
  exact div_self (by exact_mod_cast Nat.factorial_ne_zero d)

private lemma perm_image_eq_of_mapsTo {α : Type*} [DecidableEq α]
    (σ : Equiv.Perm α) {A : Finset α} (hA : ∀ x ∈ A, σ x ∈ A) : A.image σ = A :=
  Finset.eq_of_subset_of_card_le
    (fun _ hy => by rcases Finset.mem_image.mp hy with ⟨x, hx, rfl⟩; exact hA x hx)
    (by rw [Finset.card_image_of_injective _ σ.injective])

private lemma perm_mapsTo_compl {α : Type*} [Fintype α] [DecidableEq α]
    (σ : Equiv.Perm α) {A : Finset α} (hA : ∀ x ∈ A, σ x ∈ A) : ∀ x ∈ Aᶜ, σ x ∈ Aᶜ := by
  have himg := perm_image_eq_of_mapsTo σ hA
  intro x hx; rw [Finset.mem_compl] at hx ⊢; intro hσx; rw [← himg] at hσx
  rcases Finset.mem_image.mp hσx with ⟨y, hy, hyx⟩; exact hx (σ.injective hyx ▸ hy)

/-- Complement symmetry: `C_{d - s}(d) = C_s(d)` whenever `s ≤ d`. -/
theorem invariantSubsetFinset_compl {d s : ℕ} (hsd : s ≤ d) :
    invariantSubsetFinset d (d - s) = invariantSubsetFinset d s := by
  ext σ; rw [mem_invariantSubsetFinset, mem_invariantSubsetFinset]
  constructor
  · rintro ⟨A, hcard, hA⟩
    refine ⟨Aᶜ, ?_, perm_mapsTo_compl σ hA⟩
    rw [Finset.card_compl, Fintype.card_fin, hcard]; omega
  · rintro ⟨A, hcard, hA⟩
    exact ⟨Aᶜ, by rw [Finset.card_compl, Fintype.card_fin, hcard], perm_mapsTo_compl σ hA⟩

/-- Conjugation invariance of `invariantSubsetFinset d s` in `S_d`. -/
theorem invariantSubsetFinset_conj {d s : ℕ} (σ τ : Equiv.Perm (Fin d)) :
    τ * σ * τ⁻¹ ∈ invariantSubsetFinset d s ↔ σ ∈ invariantSubsetFinset d s := by
  rw [mem_invariantSubsetFinset, mem_invariantSubsetFinset]
  constructor
  · rintro ⟨A, hcard, hA⟩
    refine ⟨A.image (fun x => τ⁻¹ x),
      by rw [Finset.card_image_of_injective _ (τ⁻¹).injective, hcard], ?_⟩
    intro x hx; rcases Finset.mem_image.mp hx with ⟨y, hy, rfl⟩
    refine Finset.mem_image.mpr ⟨(τ * σ * τ⁻¹) y, hA y hy, ?_⟩
    change τ⁻¹ (τ (σ (τ⁻¹ y))) = σ (τ⁻¹ y); rw [perm_inv_apply]
  · rintro ⟨A, hcard, hA⟩
    refine ⟨A.image τ, by rw [Finset.card_image_of_injective _ τ.injective, hcard], ?_⟩
    intro x hx; rcases Finset.mem_image.mp hx with ⟨y, hy, rfl⟩
    refine Finset.mem_image.mpr ⟨σ y, hA y hy, ?_⟩
    symm; change τ (σ (τ⁻¹ (τ y))) = τ (σ y); rw [perm_inv_apply]

/-- For `s ≤ d`, `C_s(d)` equals the union of all `S_d`-conjugates of
`standardIntransitiveSubgroup d s`. -/
theorem invariantSubsetFinset_eq_conjugateUnion {d s : ℕ} (hsd : s ≤ d) (σ : Equiv.Perm (Fin d)) :
    σ ∈ invariantSubsetFinset d s ↔
      ∃ g : Equiv.Perm (Fin d), g⁻¹ * σ * g ∈ standardIntransitiveSubgroup d s := by
  let I : Finset (Fin d) := Finset.univ.filter fun i => i.1 < s
  have hIcard : I.card = s := by
    have hbij : I.card = (Finset.univ : Finset (Fin s)).card :=
      Finset.card_bij (fun i hi => ⟨i.1, (Finset.mem_filter.mp hi).2⟩)
        (fun _ _ => Finset.mem_univ _)
        (fun _ _ _ _ h => Fin.ext (by simpa using congrArg Fin.val h))
        (fun j _ => ⟨⟨j.1, lt_of_lt_of_le j.2 hsd⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.2⟩, rfl⟩)
    simpa [Fintype.card_fin] using hbij
  rw [mem_invariantSubsetFinset]
  constructor
  · rintro ⟨A, hcard, hA⟩
    let e1 : {x : Fin d // x ∈ I} ≃ {x : Fin d // x ∈ A} := Fintype.equivOfCardEq
      (by rw [Fintype.card_coe, Fintype.card_coe, hIcard, hcard])
    let e2 : {x : Fin d // x ∈ Iᶜ} ≃ {x : Fin d // x ∈ Aᶜ} := Fintype.equivOfCardEq (by
      rw [Fintype.card_coe, Fintype.card_coe, Finset.card_compl, Finset.card_compl, hIcard, hcard])
    let sI : {x : Fin d // x ∈ I} ⊕ {x : Fin d // x ∈ Iᶜ} ≃ Fin d :=
      (Equiv.sumCongr (Equiv.refl _)
        (Equiv.subtypeEquivRight fun _ => Finset.mem_compl)).trans (Equiv.sumCompl (· ∈ I))
    let sA : {x : Fin d // x ∈ A} ⊕ {x : Fin d // x ∈ Aᶜ} ≃ Fin d :=
      (Equiv.sumCongr (Equiv.refl _)
        (Equiv.subtypeEquivRight fun _ => Finset.mem_compl)).trans (Equiv.sumCompl (· ∈ A))
    let g : Equiv.Perm (Fin d) := sI.symm.trans ((Equiv.sumCongr e1 e2).trans sA)
    have hgI : ∀ i : Fin d, i ∈ I → g i ∈ A := fun i hi => by
      change sA ((Equiv.sumCongr e1 e2) (sI.symm i)) ∈ A
      rw [sI.symm_apply_eq.mpr (show i = sI (Sum.inl ⟨i, hi⟩) by simp [sI])]; exact (e1 ⟨i, hi⟩).2
    have hgI_inv : ∀ y : Fin d, y ∈ A → g⁻¹ y ∈ I := fun y hy => by
      change sI ((Equiv.sumCongr e1 e2).symm (sA.symm y)) ∈ I
      rw [sA.symm_apply_eq.mpr (show y = sA (Sum.inl ⟨y, hy⟩) by simp [sA])]
      exact (e1.symm ⟨y, hy⟩).2
    refine ⟨g, show ∀ i : Fin d, i.1 < s → ((g⁻¹ * σ * g) i).1 < s from fun i hi => by
      change (g⁻¹ (σ (g i))).1 < s
      exact (Finset.mem_filter.mp
        (hgI_inv (σ (g i)) (hA (g i) (hgI i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩))))).2⟩
  · rintro ⟨g, hg⟩
    have hg' : ∀ i : Fin d, i.1 < s → ((g⁻¹ * σ * g) i).1 < s := hg
    refine ⟨I.image g, by rw [Finset.card_image_of_injective _ g.injective, hIcard], ?_⟩
    intro x hx; rcases Finset.mem_image.mp hx with ⟨i, hi, rfl⟩
    refine Finset.mem_image.mpr ⟨(g⁻¹ * σ * g) i, Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, hg' i (Finset.mem_filter.mp hi).2⟩, ?_⟩
    change g (g⁻¹ (σ (g i))) = σ (g i); rw [perm_apply_inv]

/-! ### 2. Zero-Cycle Fiber Decomposition and Universal Combinatorial Density Bounds -/

/-- Minimal period `L_0(σ)` of `σ : Equiv.Perm (Fin d)` at the base element `0 : Fin d`. -/
@[expose] def zeroCycleLen (d : ℕ) (hd : 0 < d) (σ : Equiv.Perm (Fin d)) : ℕ :=
  Function.minimalPeriod σ ⟨0, hd⟩

/-- Zero orbit `O_0(σ) = {σ^i(0) | 0 ≤ i < L_0(σ)}` in `Fin d`. -/
@[expose] def zeroOrbit (d : ℕ) (hd : 0 < d) (σ : Equiv.Perm (Fin d)) : Finset (Fin d) :=
  (Finset.range (zeroCycleLen d hd σ)).image fun i => (σ^[i]) ⟨0, hd⟩

/-- The `k`-th zero-cycle fiber `S_{d, k} = {σ ∈ S_d | L_0(σ) = k}`. -/
@[expose] def zeroCycleFiber (d : ℕ) (hd : 0 < d) (k : ℕ) : Finset (Equiv.Perm (Fin d)) :=
  Finset.univ.filter fun σ => zeroCycleLen d hd σ = k

/-- Membership characterization for `zeroCycleFiber d hd k`. -/
@[simp]
theorem mem_zeroCycleFiber {d k : ℕ} (hd : 0 < d) {σ : Equiv.Perm (Fin d)} :
    σ ∈ zeroCycleFiber d hd k ↔ zeroCycleLen d hd σ = k := by
  simp [zeroCycleFiber]

private lemma perm_mem_periodicPts {d : ℕ} (σ : Equiv.Perm (Fin d)) (x : Fin d) :
    x ∈ Function.periodicPts σ := by
  refine Function.mk_mem_periodicPts (Nat.factorial_pos d) ?_
  change (σ^[Nat.factorial d]) x = x
  have hpow : σ ^ (Fintype.card (Equiv.Perm (Fin d))) = 1 := pow_card_eq_one
  rw [Fintype.card_perm, Fintype.card_fin] at hpow
  rw [← Equiv.Perm.coe_pow, hpow, Equiv.Perm.one_apply]

/-- Every permutation `σ ∈ S_d` (`d ≥ 1`) satisfies `1 ≤ zeroCycleLen d hd σ ≤ d`. -/
theorem zeroCycleLen_bounds {d : ℕ} (hd : 0 < d) (σ : Equiv.Perm (Fin d)) :
    1 ≤ zeroCycleLen d hd σ ∧ zeroCycleLen d hd σ ≤ d := by
  unfold zeroCycleLen
  exact ⟨Function.minimalPeriod_pos_of_mem_periodicPts (perm_mem_periodicPts σ ⟨0, hd⟩),
    by simpa [Fintype.card_fin] using (Function.minimalPeriod_le_card (f := σ) (x := ⟨0, hd⟩))⟩

/-- The identity permutation has zero-cycle length `1`. -/
@[simp]
theorem zeroCycleLen_one {d : ℕ} (hd : 0 < d) : zeroCycleLen d hd 1 = 1 := by
  unfold zeroCycleLen
  exact Function.minimalPeriod_eq_one_iff_isFixedPt.mpr rfl

private lemma card_zeroOrbit {d : ℕ} (hd : 0 < d) (σ : Equiv.Perm (Fin d)) :
    (zeroOrbit d hd σ).card = zeroCycleLen d hd σ := by
  unfold zeroOrbit zeroCycleLen
  rw [Finset.card_image_of_injOn, Finset.card_range]
  intro a ha b hb hab
  exact Function.iterate_injOn_Iio_minimalPeriod
    (Finset.mem_range.mp ha) (Finset.mem_range.mp hb) hab

private lemma zeroOrbit_subset_or_disjoint {d : ℕ} (hd : 0 < d) (σ : Equiv.Perm (Fin d))
    {A : Finset (Fin d)} (hA : ∀ x ∈ A, σ x ∈ A) :
    zeroOrbit d hd σ ⊆ A ∨ Disjoint (zeroOrbit d hd σ) A := by
  have hiter : ∀ m x, x ∈ A → (σ^[m]) x ∈ A := by
    intro m; induction m with
    | zero => intro x hx; simpa using hx
    | succ m ih => intro x hx; rw [Function.iterate_succ_apply']; exact hA _ (ih x hx)
  by_cases h0 : (⟨0, hd⟩ : Fin d) ∈ A
  · left; intro _ hy; rcases Finset.mem_image.mp hy with ⟨i, _, rfl⟩; exact hiter i ⟨0, hd⟩ h0
  · right; rw [Finset.disjoint_left]; intro _ hy hyA
    rcases Finset.mem_image.mp hy with ⟨i, hi, rfl⟩
    have hik : i < zeroCycleLen d hd σ := Finset.mem_range.mp hi
    have hback := hiter (zeroCycleLen d hd σ - i) ((σ^[i]) ⟨0, hd⟩) hyA
    rw [← Function.iterate_add_apply, Nat.sub_add_cancel hik.le] at hback
    exact h0 (by simpa only [zeroCycleLen, Function.iterate_minimalPeriod] using hback)

private def stdCycle (k : ℕ) (hk : 1 ≤ k) : Equiv.Perm (Fin k) where
  toFun i := ⟨(i.1 + 1) % k, Nat.mod_lt _ hk⟩
  invFun i := ⟨(i.1 + (k - 1)) % k, Nat.mod_lt _ hk⟩
  left_inv i := Fin.ext <| by
    dsimp only; rw [Nat.mod_add_mod, show i.1 + 1 + (k - 1) = i.1 + k by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt i.2]
  right_inv i := Fin.ext <| by
    dsimp only; rw [Nat.mod_add_mod, show i.1 + (k - 1) + 1 = i.1 + k by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt i.2]

private lemma stdCycle_iterate_zero {k : ℕ} (hk : 1 ≤ k) (m : ℕ) :
    ((stdCycle k hk)^[m]) ⟨0, hk⟩ = ⟨m % k, Nat.mod_lt _ hk⟩ := by
  induction m with
  | zero => ext; simp
  | succ m ih =>
    rw [Function.iterate_succ_apply', ih]; ext
    change (m % k + 1) % k = (m + 1) % k; rw [Nat.mod_add_mod]

private lemma minimalPeriod_stdCycle_zero {k : ℕ} (hk : 1 ≤ k) :
    Function.minimalPeriod (stdCycle k hk) ⟨0, hk⟩ = k := by
  have hper : Function.IsPeriodicPt (stdCycle k hk) k ⟨0, hk⟩ := by
    change ((stdCycle k hk)^[k]) ⟨0, hk⟩ = ⟨0, hk⟩
    rw [stdCycle_iterate_zero hk k]; ext; exact Nat.mod_self k
  refine le_antisymm (hper.minimalPeriod_le hk) ?_
  by_contra hlt
  have hpos := hper.minimalPeriod_pos hk
  have hmp : ((stdCycle k hk)^[Function.minimalPeriod (stdCycle k hk) ⟨0, hk⟩]) ⟨0, hk⟩ =
      ⟨0, hk⟩ := Function.iterate_minimalPeriod
  rw [stdCycle_iterate_zero hk] at hmp
  have hval : Function.minimalPeriod (stdCycle k hk) ⟨0, hk⟩ % k = 0 := congrArg Fin.val hmp
  rw [Nat.mod_eq_of_lt (not_le.mp hlt)] at hval; omega

private def orbOfEmb {d k : ℕ} (hd : 0 < d) (f : Fin (k - 1) ↪ {x : Fin d // x ≠ ⟨0, hd⟩}) :
    Finset (Fin d) :=
  insert ⟨0, hd⟩ (Finset.univ.image fun j => (f j).1)

private lemma card_orbOfEmb {d k : ℕ} (hd : 0 < d) (hk1 : 1 ≤ k)
    (f : Fin (k - 1) ↪ {x : Fin d // x ≠ ⟨0, hd⟩}) : (orbOfEmb hd f).card = k := by
  unfold orbOfEmb
  have h0 : (⟨0, hd⟩ : Fin d) ∉ Finset.univ.image (fun j => (f j).1) := by
    intro h; rcases Finset.mem_image.mp h with ⟨j, _, hj⟩; exact (f j).2 hj
  rw [Finset.card_insert_of_notMem h0, Finset.card_image_of_injective]
  · simp; omega
  · intro _ _ hab; exact f.injective (Subtype.ext hab)

private def orbEquiv {d k : ℕ} (hd : 0 < d) (hk1 : 1 ≤ k)
    (f : Fin (k - 1) ↪ {x : Fin d // x ≠ ⟨0, hd⟩}) :
    Fin k ≃ {x : Fin d // x ∈ orbOfEmb hd f} := by
  let g : Fin k → {x : Fin d // x ∈ orbOfEmb hd f} := fun i =>
    if h : i.1 = 0 then ⟨⟨0, hd⟩, Finset.mem_insert_self _ _⟩
    else ⟨(f ⟨i.1 - 1, by omega⟩).1,
      Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ _))⟩
  have hginj : Function.Injective g := by
    intro a b hab; dsimp only [g] at hab
    have hval : (if h : a.1 = 0 then (⟨0, hd⟩ : Fin d) else (f ⟨a.1 - 1, by omega⟩).1) =
        if h : b.1 = 0 then (⟨0, hd⟩ : Fin d) else (f ⟨b.1 - 1, by omega⟩).1 := by
      have hv := congrArg Subtype.val hab
      split_ifs at hv ⊢ <;> exact hv
    split_ifs at hval with ha hb
    · exact Fin.ext (ha.trans hb.symm)
    · exact False.elim ((f ⟨b.1 - 1, by omega⟩).2 hval.symm)
    · exact False.elim ((f ⟨a.1 - 1, by omega⟩).2 hval)
    · have hf := f.injective (Subtype.ext hval)
      have hv : a.1 - 1 = b.1 - 1 := congrArg Fin.val hf
      exact Fin.ext (by omega)
  exact Equiv.ofBijective g ((Fintype.bijective_iff_injective_and_card g).mpr ⟨hginj, by
    rw [Fintype.card_fin, Fintype.card_coe, card_orbOfEmb hd hk1 f]⟩)

private def restEquiv {d k : ℕ} (hd : 0 < d) (hk1 : 1 ≤ k)
    (f : Fin (k - 1) ↪ {x : Fin d // x ≠ ⟨0, hd⟩}) :
    {x : Fin d // x ∈ (orbOfEmb hd f)ᶜ} ≃ Fin (d - k) :=
  Fintype.equivFinOfCardEq (by
    rw [Fintype.card_coe, Finset.card_compl, Fintype.card_fin, card_orbOfEmb hd hk1 f])

private def splitFin {d k : ℕ} (hd : 0 < d) (hk1 : 1 ≤ k)
    (f : Fin (k - 1) ↪ {x : Fin d // x ≠ ⟨0, hd⟩}) : Fin k ⊕ Fin (d - k) ≃ Fin d :=
  (Equiv.sumCongr (orbEquiv hd hk1 f) (restEquiv hd hk1 f).symm).trans <|
    (Equiv.sumCongr (Equiv.refl _)
      (Equiv.subtypeEquivRight fun _ => Finset.mem_compl)).trans
      (Equiv.sumCompl (· ∈ orbOfEmb hd f))

private def buildFiberPerm {d k : ℕ} (hd : 0 < d) (hk1 : 1 ≤ k)
    (f : Fin (k - 1) ↪ {x : Fin d // x ≠ ⟨0, hd⟩}) (τ : Equiv.Perm (Fin (d - k))) :
    Equiv.Perm (Fin d) :=
  (splitFin hd hk1 f).permCongr (Equiv.Perm.sumCongr (stdCycle k hk1) τ)

private lemma buildFiberPerm_apply_orb {d k : ℕ} (hd : 0 < d) (hk1 : 1 ≤ k)
    (f : Fin (k - 1) ↪ {x : Fin d // x ≠ ⟨0, hd⟩}) (τ : Equiv.Perm (Fin (d - k))) (i : Fin k) :
    buildFiberPerm hd hk1 f τ (splitFin hd hk1 f (Sum.inl i)) =
      splitFin hd hk1 f (Sum.inl (stdCycle k hk1 i)) := by
  unfold buildFiberPerm; rw [Equiv.permCongr_apply, Equiv.symm_apply_apply]; rfl

private lemma buildFiberPerm_apply_rest {d k : ℕ} (hd : 0 < d) (hk1 : 1 ≤ k)
    (f : Fin (k - 1) ↪ {x : Fin d // x ≠ ⟨0, hd⟩}) (τ : Equiv.Perm (Fin (d - k)))
    (j : Fin (d - k)) :
    buildFiberPerm hd hk1 f τ (splitFin hd hk1 f (Sum.inr j)) =
      splitFin hd hk1 f (Sum.inr (τ j)) := by
  unfold buildFiberPerm; rw [Equiv.permCongr_apply, Equiv.symm_apply_apply]; rfl

private lemma splitFin_inl_zero {d k : ℕ} (hd : 0 < d) (hk1 : 1 ≤ k)
    (f : Fin (k - 1) ↪ {x : Fin d // x ≠ ⟨0, hd⟩}) :
    splitFin hd hk1 f (Sum.inl ⟨0, hk1⟩) = ⟨0, hd⟩ := by
  change (orbEquiv hd hk1 f ⟨0, hk1⟩).1 = ⟨0, hd⟩; simp [orbEquiv]

private lemma splitFin_inl_succ {d k : ℕ} (hd : 0 < d) (hk1 : 1 ≤ k)
    (f : Fin (k - 1) ↪ {x : Fin d // x ≠ ⟨0, hd⟩}) (j : Fin (k - 1)) :
    splitFin hd hk1 f (Sum.inl ⟨j.1 + 1, by omega⟩) = (f j).1 := by
  change (orbEquiv hd hk1 f ⟨j.1 + 1, by omega⟩).1 = (f j).1; simp [orbEquiv]

private lemma splitFin_inr_restEquiv {d k : ℕ} (hd : 0 < d) (hk1 : 1 ≤ k)
    (f : Fin (k - 1) ↪ {x : Fin d // x ≠ ⟨0, hd⟩}) (x : Fin d) (hx : x ∈ (orbOfEmb hd f)ᶜ) :
    splitFin hd hk1 f (Sum.inr (restEquiv hd hk1 f ⟨x, hx⟩)) = x := by
  change ((restEquiv hd hk1 f).symm (restEquiv hd hk1 f ⟨x, hx⟩)).1 = x
  rw [Equiv.symm_apply_apply]

private lemma buildFiberPerm_iterate_zero {d k : ℕ} (hd : 0 < d) (hk1 : 1 ≤ k)
    (f : Fin (k - 1) ↪ {x : Fin d // x ≠ ⟨0, hd⟩}) (τ : Equiv.Perm (Fin (d - k))) (m : ℕ) :
    ((buildFiberPerm hd hk1 f τ)^[m]) ⟨0, hd⟩ =
      splitFin hd hk1 f (Sum.inl (((stdCycle k hk1)^[m]) ⟨0, hk1⟩)) := by
  induction m with
  | zero => simp [splitFin_inl_zero]
  | succ m ih =>
    rw [Function.iterate_succ_apply', ih, buildFiberPerm_apply_orb, Function.iterate_succ_apply']

private lemma zeroCycleLen_buildFiberPerm {d k : ℕ} (hd : 0 < d) (hk1 : 1 ≤ k)
    (f : Fin (k - 1) ↪ {x : Fin d // x ≠ ⟨0, hd⟩}) (τ : Equiv.Perm (Fin (d - k))) :
    zeroCycleLen d hd (buildFiberPerm hd hk1 f τ) = k := by
  unfold zeroCycleLen
  have hiff : ∀ n : ℕ, Function.IsPeriodicPt (buildFiberPerm hd hk1 f τ) n ⟨0, hd⟩ ↔
      Function.IsPeriodicPt (stdCycle k hk1) n ⟨0, hk1⟩ := fun n => by
    change ((buildFiberPerm hd hk1 f τ)^[n]) ⟨0, hd⟩ = ⟨0, hd⟩ ↔
      ((stdCycle k hk1)^[n]) ⟨0, hk1⟩ = ⟨0, hk1⟩
    rw [buildFiberPerm_iterate_zero, ← splitFin_inl_zero hd hk1 f]
    exact ⟨fun h => Sum.inl.inj ((splitFin hd hk1 f).injective h), fun h => by rw [h]⟩
  refine Eq.trans (le_antisymm ?_ ?_) (minimalPeriod_stdCycle_zero hk1)
  · exact ((hiff _).mpr (Function.isPeriodicPt_minimalPeriod _ _)).minimalPeriod_le
      (by rw [minimalPeriod_stdCycle_zero hk1]; exact hk1)
  · exact ((hiff _).mp (Function.isPeriodicPt_minimalPeriod _ _)).minimalPeriod_le
      (Function.minimalPeriod_pos_of_mem_periodicPts (perm_mem_periodicPts _ _))

private lemma buildFiberPerm_injective {d k : ℕ} (hd : 0 < d) (hk1 : 1 ≤ k) :
    Function.Injective
      (fun p : (Fin (k - 1) ↪ {x : Fin d // x ≠ ⟨0, hd⟩}) × Equiv.Perm (Fin (d - k)) =>
        buildFiberPerm hd hk1 p.1 p.2) := by
  rintro ⟨f₁, τ₁⟩ ⟨f₂, τ₂⟩ hperm
  have hf : f₁ = f₂ := by
    refine DFunLike.ext _ _ fun j => Subtype.ext ?_
    have h1 := congrArg (fun σ : Equiv.Perm (Fin d) => (σ^[j.1 + 1]) ⟨0, hd⟩) hperm
    rw [buildFiberPerm_iterate_zero, buildFiberPerm_iterate_zero, stdCycle_iterate_zero] at h1
    have h2 : (⟨(j.1 + 1) % k, Nat.mod_lt _ hk1⟩ : Fin k) = ⟨j.1 + 1, by omega⟩ :=
      Fin.ext (Nat.mod_eq_of_lt (by omega))
    rw [h2, splitFin_inl_succ, splitFin_inl_succ] at h1; exact h1
  subst hf
  have hτ : τ₁ = τ₂ := by
    refine Equiv.ext fun j => ?_
    have h1 := congrArg (fun σ : Equiv.Perm (Fin d) => σ (splitFin hd hk1 f₁ (Sum.inr j))) hperm
    rw [buildFiberPerm_apply_rest, buildFiberPerm_apply_rest] at h1
    exact Sum.inr.inj ((splitFin hd hk1 f₁).injective h1)
  exact Prod.ext rfl hτ

private lemma fiberEquiv_bijective {d k : ℕ} (hd : 0 < d) (hk1 : 1 ≤ k) :
    Function.Bijective
      (fun p : (Fin (k - 1) ↪ {x : Fin d // x ≠ ⟨0, hd⟩}) × Equiv.Perm (Fin (d - k)) =>
        (⟨buildFiberPerm hd hk1 p.1 p.2,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, zeroCycleLen_buildFiberPerm hd hk1 p.1 p.2⟩⟩ :
          {σ : Equiv.Perm (Fin d) // σ ∈ zeroCycleFiber d hd k})) := by
  refine ⟨fun _ _ h => buildFiberPerm_injective hd hk1 (congrArg Subtype.val h), ?_⟩
  rintro ⟨σ, hσ⟩
  have hlen : Function.minimalPeriod σ ⟨0, hd⟩ = k := (Finset.mem_filter.mp hσ).2
  have hfj_ne : ∀ j : Fin (k - 1), (σ^[j.1 + 1]) ⟨0, hd⟩ ≠ ⟨0, hd⟩ := fun j heq => by
    have hj := j.2
    have h0 : (σ^[0]) ⟨0, hd⟩ = ⟨0, hd⟩ := rfl
    have hinj := Function.iterate_injOn_Iio_minimalPeriod (f := σ) (x := ⟨0, hd⟩)
      (show j.1 + 1 < Function.minimalPeriod σ ⟨0, hd⟩ by rw [hlen]; omega)
      (show 0 < Function.minimalPeriod σ ⟨0, hd⟩ by rw [hlen]; omega) (heq.trans h0.symm)
    omega
  let f : Fin (k - 1) ↪ {x : Fin d // x ≠ ⟨0, hd⟩} :=
    ⟨fun j => ⟨(σ^[j.1 + 1]) ⟨0, hd⟩, hfj_ne j⟩, fun a b hab => by
      have ha := a.2; have hb := b.2
      have hv : (σ^[a.1 + 1]) ⟨0, hd⟩ = (σ^[b.1 + 1]) ⟨0, hd⟩ := congrArg Subtype.val hab
      have hinj := Function.iterate_injOn_Iio_minimalPeriod (f := σ) (x := ⟨0, hd⟩)
        (show a.1 + 1 < Function.minimalPeriod σ ⟨0, hd⟩ by rw [hlen]; omega)
        (show b.1 + 1 < Function.minimalPeriod σ ⟨0, hd⟩ by rw [hlen]; omega) hv
      exact Fin.ext (by omega)⟩
  have horb_eq : orbOfEmb hd f = zeroOrbit d hd σ := by
    ext x
    simp only [orbOfEmb, zeroOrbit, zeroCycleLen, hlen, Finset.mem_insert, Finset.mem_image,
      Finset.mem_univ, true_and, Finset.mem_range]
    constructor
    · rintro (rfl | ⟨j, rfl⟩)
      · exact ⟨0, hk1, rfl⟩
      · exact ⟨j.1 + 1, by omega, rfl⟩
    · rintro ⟨i, hi, rfl⟩
      by_cases hi0 : i = 0
      · left; subst hi0; rfl
      · right
        exact ⟨⟨i - 1, by omega⟩,
          show (σ^[i - 1 + 1]) ⟨0, hd⟩ = (σ^[i]) ⟨0, hd⟩ by rw [Nat.sub_add_cancel (by omega)]⟩
  have hmaps_orb : ∀ x ∈ orbOfEmb hd f, σ x ∈ orbOfEmb hd f := by
    rw [horb_eq]; intro _ hx; rcases Finset.mem_image.mp hx with ⟨i, _, rfl⟩
    rw [← Function.iterate_succ_apply' σ]
    refine Finset.mem_image.mpr ⟨(i + 1) % k,
      Finset.mem_range.mpr (by unfold zeroCycleLen; rw [hlen]; exact Nat.mod_lt _ hk1), ?_⟩
    have hmod := Function.iterate_mod_minimalPeriod_eq (f := σ) (x := ⟨0, hd⟩) (n := i + 1)
    rwa [hlen] at hmod
  have hmaps_rest : ∀ x ∈ (orbOfEmb hd f)ᶜ, σ x ∈ (orbOfEmb hd f)ᶜ :=
    perm_mapsTo_compl σ hmaps_orb
  have hmaps_rest_inv : ∀ x ∈ (orbOfEmb hd f)ᶜ, σ⁻¹ x ∈ (orbOfEmb hd f)ᶜ := by
    have himg := perm_image_eq_of_mapsTo σ hmaps_rest
    intro x hx; rw [← himg] at hx; rcases Finset.mem_image.mp hx with ⟨y, hy, rfl⟩
    simpa [perm_inv_apply] using hy
  let τRest : Equiv.Perm {x : Fin d // x ∈ (orbOfEmb hd f)ᶜ} :=
    ⟨fun x => ⟨σ x.1, hmaps_rest x.1 x.2⟩, fun x => ⟨σ⁻¹ x.1, hmaps_rest_inv x.1 x.2⟩,
      fun _ => Subtype.ext (perm_inv_apply σ _), fun _ => Subtype.ext (perm_apply_inv σ _)⟩
  let τ : Equiv.Perm (Fin (d - k)) := (restEquiv hd hk1 f).permCongr τRest
  refine ⟨(f, τ), Subtype.ext ?_⟩
  refine Equiv.ext fun x => ?_
  obtain ⟨u, rfl⟩ := (splitFin hd hk1 f).surjective x
  cases u with
  | inl i =>
    rw [buildFiberPerm_apply_orb]
    have hval : ∀ t : Fin k, splitFin hd hk1 f (Sum.inl t) = (σ^[t.1]) ⟨0, hd⟩ := fun t => by
      by_cases ht0 : t.1 = 0
      · rw [show t = ⟨0, hk1⟩ from Fin.ext ht0, splitFin_inl_zero]; rfl
      · have ht1 : t.1 - 1 < k - 1 := by omega
        have ht_eq : t = ⟨(⟨t.1 - 1, ht1⟩ : Fin (k - 1)).1 + 1, by dsimp; omega⟩ :=
          Fin.ext (by dsimp; omega)
        conv_lhs => rw [ht_eq, splitFin_inl_succ hd hk1 f ⟨t.1 - 1, ht1⟩]
        change (σ^[t.1 - 1 + 1]) ⟨0, hd⟩ = (σ^[t.1]) ⟨0, hd⟩
        rw [Nat.sub_add_cancel (by omega)]
    rw [hval, hval, ← Function.iterate_succ_apply' σ]
    change (σ^[(i.1 + 1) % k]) ⟨0, hd⟩ = (σ^[i.1 + 1]) ⟨0, hd⟩
    have hmod := Function.iterate_mod_minimalPeriod_eq (f := σ) (x := ⟨0, hd⟩) (n := i.1 + 1)
    rwa [hlen] at hmod
  | inr j =>
    rw [buildFiberPerm_apply_rest]
    change ((restEquiv hd hk1 f).symm (τ j)).1 = σ ((restEquiv hd hk1 f).symm j).1
    dsimp only [τ, Equiv.permCongr_apply]
    rw [Equiv.symm_apply_apply]; rfl

/-- Exact zero-cycle fiber cardinality: `|S_{d, k}| = (d - 1)!` for all `1 ≤ k ≤ d`. -/
theorem card_zeroCycleFiber {d k : ℕ} (hd : 0 < d) (hk1 : 1 ≤ k) (hkd : k ≤ d) :
    (zeroCycleFiber d hd k).card = Nat.factorial (d - 1) := by
  have hcard := Fintype.card_of_bijective (fiberEquiv_bijective hd hk1)
  rw [Fintype.card_prod, Fintype.card_embedding_eq, Fintype.card_perm, Fintype.card_fin,
    Fintype.card_fin, Fintype.card_coe] at hcard
  have hsub : Fintype.card {x : Fin d // x ≠ ⟨0, hd⟩} = d - 1 := by
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq, Fintype.card_fin]
  rw [hsub] at hcard
  rw [← hcard, mul_comm, show d - k = (d - 1) - (k - 1) by omega]
  exact Nat.factorial_mul_descFactorial (by omega)

private lemma buildFiberPerm_mem_invariantSubset_iff {d k s : ℕ} (hd : 0 < d) (hk1 : 1 ≤ k)
    (hsk : s < k) (f : Fin (k - 1) ↪ {x : Fin d // x ≠ ⟨0, hd⟩})
    (τ : Equiv.Perm (Fin (d - k))) :
    buildFiberPerm hd hk1 f τ ∈ invariantSubsetFinset d s ↔
      τ ∈ invariantSubsetFinset (d - k) s := by
  have horb_eq : zeroOrbit d hd (buildFiberPerm hd hk1 f τ) = orbOfEmb hd f :=
    Finset.eq_of_subset_of_card_le (fun _ hx => by
        rcases Finset.mem_image.mp hx with ⟨_, _, rfl⟩
        rw [buildFiberPerm_iterate_zero]; exact (orbEquiv hd hk1 f _).2)
      (by rw [card_orbOfEmb hd hk1 f, card_zeroOrbit, zeroCycleLen_buildFiberPerm])
  rw [mem_invariantSubsetFinset, mem_invariantSubsetFinset]
  constructor
  · rintro ⟨A, hAcard, hA⟩
    have hdisj : Disjoint (orbOfEmb hd f) A := by
      rcases zeroOrbit_subset_or_disjoint hd (buildFiberPerm hd hk1 f τ) hA with hsub | hdisj
      · rw [horb_eq] at hsub; have hle := Finset.card_le_card hsub
        rw [card_orbOfEmb hd hk1 f, hAcard] at hle; omega
      · rwa [horb_eq] at hdisj
    let B : Finset (Fin (d - k)) := Finset.univ.filter fun j => splitFin hd hk1 f (Sum.inr j) ∈ A
    have hBcard : B.card = A.card :=
      Finset.card_bij (fun j _ => splitFin hd hk1 f (Sum.inr j))
        (fun _ hj => (Finset.mem_filter.mp hj).2)
        (fun _ _ _ _ h => Sum.inr.inj ((splitFin hd hk1 f).injective h))
        (fun x hx => by
          have hx_r : x ∈ (orbOfEmb hd f)ᶜ :=
            Finset.mem_compl.mpr (Finset.disjoint_right.mp hdisj hx)
          exact ⟨restEquiv hd hk1 f ⟨x, hx_r⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              by rw [splitFin_inr_restEquiv hd hk1 f x hx_r]; exact hx⟩,
            splitFin_inr_restEquiv hd hk1 f x hx_r⟩)
    refine ⟨B, hBcard.trans hAcard, fun j hj => Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
    rw [← buildFiberPerm_apply_rest hd hk1 f τ j]; exact hA _ (Finset.mem_filter.mp hj).2
  · rintro ⟨B, hBcard, hB⟩
    let emb : Fin (d - k) → Fin d := fun j => splitFin hd hk1 f (Sum.inr j)
    refine ⟨B.image emb, by rw [Finset.card_image_of_injective _ (fun _ _ h =>
      Sum.inr.inj ((splitFin hd hk1 f).injective h)), hBcard], fun _ hx => ?_⟩
    rcases Finset.mem_image.mp hx with ⟨j, hj, rfl⟩
    exact Finset.mem_image.mpr ⟨τ j, hB j hj, (buildFiberPerm_apply_rest hd hk1 f τ j).symm⟩

/-- Exact residual factor identity on zero-cycle fibers with `s < k ≤ d`. -/
theorem card_zeroCycleFiber_inter_invariantSubset_eq {d k s : ℕ} (hd : 0 < d) (hk1 : 1 ≤ k)
    (hkd : k ≤ d) (hsk : s < k) :
    (zeroCycleFiber d hd k ∩ invariantSubsetFinset d s).card * Nat.factorial (d - k) =
      Nat.factorial (d - 1) * (invariantSubsetFinset (d - k) s).card := by
  have hbij : (Finset.univ ×ˢ invariantSubsetFinset (d - k) s).card =
      (zeroCycleFiber d hd k ∩ invariantSubsetFinset d s).card :=
    Finset.card_bij (fun p _ => buildFiberPerm hd hk1 p.1 p.2)
      (fun p hp => Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        zeroCycleLen_buildFiberPerm hd hk1 p.1 p.2⟩,
        (buildFiberPerm_mem_invariantSubset_iff hd hk1 hsk p.1 p.2).mpr
          (Finset.mem_product.mp hp).2⟩)
      (fun _ _ _ _ h => buildFiberPerm_injective hd hk1 h)
      (fun σ hσ => by
        rcases Finset.mem_inter.mp hσ with ⟨hfib, hinv⟩
        obtain ⟨⟨f, τ⟩, hft⟩ := (fiberEquiv_bijective hd hk1).2 ⟨σ, hfib⟩
        have heq : buildFiberPerm hd hk1 f τ = σ := congrArg Subtype.val hft
        exact ⟨(f, τ), Finset.mem_product.mpr ⟨Finset.mem_univ _,
          (buildFiberPerm_mem_invariantSubset_iff hd hk1 hsk f τ).mp (heq.symm ▸ hinv)⟩, heq⟩)
  rw [← hbij, Finset.card_product, Finset.card_univ, Fintype.card_embedding_eq, Fintype.card_fin]
  have hsub : Fintype.card {x : Fin d // x ≠ ⟨0, hd⟩} = d - 1 := by
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq, Fintype.card_fin]
  rw [hsub, mul_right_comm, mul_comm ((d - 1).descFactorial (k - 1)),
    show d - k = (d - 1) - (k - 1) by omega, Nat.factorial_mul_descFactorial (by omega)]

/-- Vanishing of zero-cycle fibers whenever `s < k` and `d - k < s`. -/
theorem card_zeroCycleFiber_inter_invariantSubset_eq_zero {d k s : ℕ} (hd : 0 < d) (hk1 : 1 ≤ k)
    (hkd : k ≤ d) (hsk : s < k) (hdk : d - k < s) :
    (zeroCycleFiber d hd k ∩ invariantSubsetFinset d s).card = 0 := by
  have hempty : invariantSubsetFinset (d - k) s = ∅ := by
    ext τ
    simp only [Finset.notMem_empty, iff_false, mem_invariantSubsetFinset, not_exists, not_and]
    intro A hAcard _
    have hle : A.card ≤ d - k := by simpa [Fintype.card_fin] using Finset.card_le_univ A
    omega
  have hfac := card_zeroCycleFiber_inter_invariantSubset_eq hd hk1 hkd hsk
  rw [hempty, Finset.card_empty, mul_zero] at hfac
  exact (mul_eq_zero.mp hfac).resolve_right (Nat.factorial_ne_zero _)

private lemma card_invariantSubset_eq_sum_fibers {d s : ℕ} (hd : 0 < d) :
    (invariantSubsetFinset d s).card =
      ∑ k ∈ Finset.Icc 1 d, (zeroCycleFiber d hd k ∩ invariantSubsetFinset d s).card := by
  have hbiUnion : invariantSubsetFinset d s =
      (Finset.Icc 1 d).biUnion fun k => zeroCycleFiber d hd k ∩ invariantSubsetFinset d s := by
    ext σ; simp only [Finset.mem_biUnion, Finset.mem_Icc, Finset.mem_inter]
    exact ⟨fun hσ => ⟨zeroCycleLen d hd σ, zeroCycleLen_bounds hd σ,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, hσ⟩, fun ⟨_, _, _, hσ⟩ => hσ⟩
  conv_lhs => rw [hbiUnion]
  refine Finset.card_biUnion fun a _ b _ hab => Finset.disjoint_left.mpr fun σ hσa hσb => hab ?_
  exact ((Finset.mem_filter.mp (Finset.mem_inter.mp hσa).1).2).symm.trans
    (Finset.mem_filter.mp (Finset.mem_inter.mp hσb).1).2

/-- Midpoint bound: `2 * |C_s(2s)| ≤ (2s)!` for all `s ≥ 1`. -/
theorem card_invariantSubsetFinset_half_of_two_mul {s : ℕ} (hs : 1 ≤ s) :
    2 * (invariantSubsetFinset (2 * s) s).card ≤ Nat.factorial (2 * s) := by
  have hd : 0 < 2 * s := by omega
  rw [card_invariantSubset_eq_sum_fibers hd]
  have hle : ∑ k ∈ Finset.Icc 1 (2 * s),
      (zeroCycleFiber (2 * s) hd k ∩ invariantSubsetFinset (2 * s) s).card ≤
      ∑ k ∈ Finset.Icc 1 (2 * s), if k ≤ s then Nat.factorial (2 * s - 1) else 0 := by
    refine Finset.sum_le_sum fun k hk => ?_
    rcases Finset.mem_Icc.mp hk with ⟨hk1, hkd⟩
    by_cases hks : k ≤ s
    · rw [ite_eq_left hks, ← card_zeroCycleFiber hd hk1 hkd]
      exact Finset.card_le_card Finset.inter_subset_left
    · rw [ite_eq_right hks,
        card_zeroCycleFiber_inter_invariantSubset_eq_zero hd hk1 hkd (by omega) (by omega)]
  have hsum : (∑ k ∈ Finset.Icc 1 (2 * s), if k ≤ s then Nat.factorial (2 * s - 1) else 0) =
      s * Nat.factorial (2 * s - 1) := by
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, smul_eq_mul,
      show (Finset.Icc 1 (2 * s)).filter (· ≤ s) = Finset.Icc 1 s by
        ext k; simp only [Finset.mem_filter, Finset.mem_Icc]; omega, Nat.card_Icc]
    simp
  have hfac : 2 * s * Nat.factorial (2 * s - 1) = Nat.factorial (2 * s) := by
    cases h : 2 * s with
    | zero => omega
    | succ m => simp [Nat.factorial_succ]
  calc
    2 * ∑ k ∈ Finset.Icc 1 (2 * s),
        (zeroCycleFiber (2 * s) hd k ∩ invariantSubsetFinset (2 * s) s).card
        ≤ 2 * (s * Nat.factorial (2 * s - 1)) := Nat.mul_le_mul_left 2 (hsum ▸ hle)
    _ = Nat.factorial (2 * s) := by rw [← mul_assoc, hfac]

/-- **Universal sharp combinatorial bound**: `3 * |C_s(d)| ≤ 2 * d!` for all `1 ≤ s < d`. -/
theorem card_invariantSubsetFinset_three_mul_le :
    ∀ {d s : ℕ}, 1 ≤ s → s < d → 3 * (invariantSubsetFinset d s).card ≤ 2 * Nat.factorial d := by
  intro d
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro s hs1 hsd
    have hmain : ∀ s', 1 ≤ s' → 2 * s' ≤ d →
        3 * (invariantSubsetFinset d s').card ≤ 2 * Nat.factorial d := by
      intro s' hs'1 h2s'
      by_cases heq : 2 * s' = d
      · subst heq; have hhalf := card_invariantSubsetFinset_half_of_two_mul hs'1; omega
      · have hlt : 2 * s' < d := lt_of_le_of_ne h2s' heq
        have hd : 0 < d := by omega
        rw [card_invariantSubset_eq_sum_fibers hd, Finset.mul_sum]
        let ub : ℕ → ℕ := fun k =>
          if k ≤ s' ∨ k = d - s' then 3 * Nat.factorial (d - 1)
          else if k < d - s' then 2 * Nat.factorial (d - 1) else 0
        have hterm : ∀ k ∈ Finset.Icc 1 d,
            3 * (zeroCycleFiber d hd k ∩ invariantSubsetFinset d s').card ≤ ub k := by
          intro k hk; rcases Finset.mem_Icc.mp hk with ⟨hk1, hkd⟩; dsimp only [ub]
          by_cases h1 : k ≤ s' ∨ k = d - s'
          · rw [ite_eq_left h1, ← card_zeroCycleFiber hd hk1 hkd]
            exact Nat.mul_le_mul_left 3 (Finset.card_le_card Finset.inter_subset_left)
          · rw [ite_eq_right h1]
            by_cases h2 : k < d - s'
            · rw [ite_eq_left h2]
              have hfac := card_zeroCycleFiber_inter_invariantSubset_eq hd hk1 hkd
                (by omega : s' < k)
              have hih := ih (d - k) (by omega) hs'1 (by omega)
              exact Nat.le_of_mul_le_mul_right (by
                calc
                  3 * (zeroCycleFiber d hd k ∩ invariantSubsetFinset d s').card *
                      Nat.factorial (d - k)
                      = Nat.factorial (d - 1) * (3 * (invariantSubsetFinset (d - k) s').card) := by
                    rw [mul_assoc, hfac]; ring
                  _ ≤ Nat.factorial (d - 1) * (2 * Nat.factorial (d - k)) :=
                    Nat.mul_le_mul_left _ hih
                  _ = 2 * Nat.factorial (d - 1) * Nat.factorial (d - k) := by ring)
                (Nat.factorial_pos _)
            · rw [ite_eq_right h2,
                card_zeroCycleFiber_inter_invariantSubset_eq_zero hd hk1 hkd (by omega) (by omega)]
        have hsum_ub : ∑ k ∈ Finset.Icc 1 d, ub k =
            (3 * (s' + 1) + 2 * (d - 2 * s' - 1)) * Nat.factorial (d - 1) := by
          have hsplit : Finset.Icc 1 d = (Finset.Icc 1 s' ∪ {d - s'}) ∪
              Finset.Icc (s' + 1) (d - s' - 1) ∪ Finset.Icc (d - s' + 1) d := by
            ext k; simp only [Finset.mem_union, Finset.mem_Icc, Finset.mem_singleton]; omega
          have hd1 : Disjoint (Finset.Icc 1 s') {d - s'} := by
            rw [Finset.disjoint_singleton_right, Finset.mem_Icc]; omega
          have hd2 : Disjoint (Finset.Icc 1 s' ∪ {d - s'}) (Finset.Icc (s' + 1) (d - s' - 1)) := by
            rw [Finset.disjoint_left]; intro _ hk1 hk2
            simp only [Finset.mem_union, Finset.mem_Icc, Finset.mem_singleton] at hk1 hk2; omega
          have hd3 : Disjoint ((Finset.Icc 1 s' ∪ {d - s'}) ∪ Finset.Icc (s' + 1) (d - s' - 1))
              (Finset.Icc (d - s' + 1) d) := by
            rw [Finset.disjoint_left]; intro _ hk1 hk2
            simp only [Finset.mem_union, Finset.mem_Icc, Finset.mem_singleton] at hk1 hk2; omega
          rw [hsplit, Finset.sum_union hd3, Finset.sum_union hd2, Finset.sum_union hd1,
            Finset.sum_singleton]
          have hs1_eq : ∑ k ∈ Finset.Icc 1 s', ub k = s' * (3 * Nat.factorial (d - 1)) := by
            have h1 : ∀ k ∈ Finset.Icc 1 s', ub k = 3 * Nat.factorial (d - 1) := fun k hk => by
              dsimp only [ub]; rw [ite_eq_left (Or.inl (Finset.mem_Icc.mp hk).2)]
            rw [Finset.sum_congr rfl h1, Finset.sum_const, Nat.card_Icc, smul_eq_mul]; simp
          have hds_eq : ub (d - s') = 3 * Nat.factorial (d - 1) := by
            dsimp only [ub]; rw [ite_eq_left (Or.inr rfl)]
          have hmid_eq : ∑ k ∈ Finset.Icc (s' + 1) (d - s' - 1), ub k =
              (d - 2 * s' - 1) * (2 * Nat.factorial (d - 1)) := by
            have h2 : ∀ k ∈ Finset.Icc (s' + 1) (d - s' - 1), ub k = 2 * Nat.factorial (d - 1) :=
              fun k hk => by
                rcases Finset.mem_Icc.mp hk with ⟨_, _⟩
                dsimp only [ub]; rw [ite_eq_right (by omega), ite_eq_left (by omega)]
            rw [Finset.sum_congr rfl h2, Finset.sum_const, Nat.card_Icc, smul_eq_mul]
            congr 1; omega
          have hhi_eq : ∑ k ∈ Finset.Icc (d - s' + 1) d, ub k = 0 :=
            Finset.sum_eq_zero fun k hk => by
              rcases Finset.mem_Icc.mp hk with ⟨_, _⟩
              dsimp only [ub]; rw [ite_eq_right (by omega), ite_eq_right (by omega)]
          rw [hs1_eq, hds_eq, hmid_eq, hhi_eq, add_zero]; ring
        have hfac : d * Nat.factorial (d - 1) = Nat.factorial d := by
          cases d with
          | zero => omega
          | succ m => simp [Nat.factorial_succ]
        calc
          ∑ k ∈ Finset.Icc 1 d, 3 * (zeroCycleFiber d hd k ∩ invariantSubsetFinset d s').card
              ≤ ∑ k ∈ Finset.Icc 1 d, ub k := Finset.sum_le_sum hterm
          _ = (3 * (s' + 1) + 2 * (d - 2 * s' - 1)) * Nat.factorial (d - 1) := hsum_ub
          _ ≤ (2 * d) * Nat.factorial (d - 1) := Nat.mul_le_mul_right _ (by omega)
          _ = 2 * Nat.factorial d := by rw [mul_assoc, hfac]
    by_cases h2s : 2 * s ≤ d
    · exact hmain s hs1 h2s
    · rw [← invariantSubsetFinset_compl hsd.le]; exact hmain (d - s) (by omega) (by omega)

/-- Sharp universal density bound: `|C_s(d)| / d! ≤ 2 / 3` for all `1 ≤ s < d`. -/
theorem invariantSubsetDensity_le_two_thirds {d s : ℕ} (hs1 : 1 ≤ s) (hsd : s < d) :
    invariantSubsetDensity d s ≤ 2 / 3 := by
  unfold invariantSubsetDensity
  have hfac : (0 : ℝ) < (Nat.factorial d : ℝ) := by exact_mod_cast Nat.factorial_pos d
  have hnat : (3 : ℝ) * ((invariantSubsetFinset d s).card : ℝ) ≤ 2 * (Nat.factorial d : ℝ) := by
    exact_mod_cast card_invariantSubsetFinset_three_mul_le hs1 hsd
  rw [div_le_iff₀ hfac]; linarith

/-- **Universal `27 / 32` symmetric-group invariant-subspace density bound** (Serre 2003;
Guralnick--Maroti 2011): `|C_s(d)| / d! ≤ 27 / 32` for all `1 ≤ s < d`. -/
theorem symmetricGroup_invariantSubspace_density_le_27_div_32 {d s : ℕ}
    (hs1 : 1 ≤ s) (hsd : s < d) :
    invariantSubsetDensity d s ≤ 27 / 32 :=
  le_trans (invariantSubsetDensity_le_two_thirds hs1 hsd) (by norm_num)

/-- **Universal strict `< 7 / 8` symmetric-group invariant-subspace density bound**:
`|C_s(d)| / d! < 7 / 8` for all `1 ≤ s < d`. -/
theorem symmetricGroup_invariantSubspace_density_lt_seven_eighths {d s : ℕ}
    (hs1 : 1 ≤ s) (hsd : s < d) :
    invariantSubsetDensity d s < 7 / 8 :=
  lt_of_le_of_lt (symmetricGroup_invariantSubspace_density_le_27_div_32 hs1 hsd) (by norm_num)

/-! ### 3. Module-Theoretic Invariant Subspaces and Intransitive Subgroup Unions -/

/-- Permutation representation `S_d →* (V ≃ₗ[K] V)` attached to a `Fin d`-indexed basis `b`
sending `b i ↦ b (σ i)`. -/
@[expose] def permBasisAction {d : ℕ} {K V : Type*} [CommRing K] [AddCommGroup V] [Module K V]
    (b : Module.Basis (Fin d) K V) : Equiv.Perm (Fin d) →* (V ≃ₗ[K] V) where
  toFun σ := b.equiv b σ
  map_one' := LinearEquiv.toLinearMap_injective (b.ext fun _ => by simp)
  map_mul' _ _ := LinearEquiv.toLinearMap_injective (b.ext fun _ => by simp)

/-- Evaluation of `permBasisAction b σ` on a basis vector `b i`. -/
@[simp]
theorem permBasisAction_apply {d : ℕ} {K V : Type*} [CommRing K] [AddCommGroup V] [Module K V]
    (b : Module.Basis (Fin d) K V) (σ : Equiv.Perm (Fin d)) (i : Fin d) :
    permBasisAction b σ (b i) = b (σ i) := by
  simp [permBasisAction]

/-- Coordinate subspace `W_b(A) = span_K {b i | i ∈ A}` attached to a basis `b` and subset `A`. -/
@[expose] def coordSubspace {d : ℕ} {K V : Type*} [CommRing K] [AddCommGroup V] [Module K V]
    (b : Module.Basis (Fin d) K V) (A : Finset (Fin d)) : Submodule K V :=
  Submodule.span K (b '' (A : Set (Fin d)))

/-- Stabilizer finset `{σ ∈ S_d | ∀ v ∈ W, ρ σ v ∈ W}` of a submodule `W` under `ρ`. -/
@[expose] def submoduleStabilizerFinset {d : ℕ} {K V : Type*} [CommRing K] [AddCommGroup V]
    [Module K V] (ρ : Equiv.Perm (Fin d) →* (V →ₗ[K] V)) (W : Submodule K V) :
    Finset (Equiv.Perm (Fin d)) :=
  @Finset.filter _ (fun σ => ∀ v ∈ W, ρ σ v ∈ W) (Classical.decPred _) Finset.univ

/-- Membership characterization for `submoduleStabilizerFinset ρ W`. -/
theorem mem_submoduleStabilizerFinset {d : ℕ} {K V : Type*} [CommRing K] [AddCommGroup V]
    [Module K V] (ρ : Equiv.Perm (Fin d) →* (V →ₗ[K] V)) (W : Submodule K V)
    {σ : Equiv.Perm (Fin d)} :
    σ ∈ submoduleStabilizerFinset ρ W ↔ ∀ v ∈ W, ρ σ v ∈ W := by
  unfold submoduleStabilizerFinset
  simp

/-- Exact module-theoretic characterization: over any nontrivial commutative ring `K` and basis
`b : Basis (Fin d) K V`, `σ ∈ C_s(d)` iff `σ` stabilizes an `s`-element coordinate subspace. -/
theorem mem_invariantSubsetFinset_iff_exists_invariant_coordSubspace {d s : ℕ} {K V : Type*}
    [CommRing K] [Nontrivial K] [AddCommGroup V] [Module K V]
    (b : Module.Basis (Fin d) K V) (σ : Equiv.Perm (Fin d)) :
    σ ∈ invariantSubsetFinset d s ↔
      ∃ A : Finset (Fin d), A.card = s ∧
        ∀ v ∈ coordSubspace b A, permBasisAction b σ v ∈ coordSubspace b A := by
  rw [mem_invariantSubsetFinset]
  constructor
  · rintro ⟨A, hcard, hA⟩
    refine ⟨A, hcard, fun v hv => ?_⟩
    have hmap : Submodule.map (permBasisAction b σ).toLinearMap (coordSubspace b A) ≤
        coordSubspace b A := by
      unfold coordSubspace; rw [Submodule.map_span, Submodule.span_le]
      rintro _ ⟨_, ⟨i, hi, rfl⟩, rfl⟩
      exact Submodule.subset_span ⟨σ i, hA i hi, by simp [permBasisAction]⟩
    exact hmap ⟨v, hv, rfl⟩
  · rintro ⟨A, hcard, hinv⟩
    refine ⟨A, hcard, fun i hi => ?_⟩
    have hmem : b (σ i) ∈ coordSubspace b A := by
      simpa [permBasisAction] using hinv (b i) (Submodule.subset_span ⟨i, hi, rfl⟩)
    by_contra hnot
    have hzero : ∀ v ∈ coordSubspace b A, b.repr v (σ i) = 0 := fun v hv =>
      Submodule.span_induction (s := b '' (A : Set (Fin d))) (p := fun w _ => b.repr w (σ i) = 0)
        (fun _ hx => by
          rcases hx with ⟨j, hj, rfl⟩
          rw [b.repr_self]
          exact Finsupp.single_eq_of_ne fun h => hnot (h.symm ▸ Finset.mem_coe.mp hj))
        (by simp) (fun _ _ _ _ hx hy => by simp [hx, hy]) (fun _ _ _ hx => by simp [hx]) hv
    have h1 := hzero _ hmem
    rw [b.repr_self, Finsupp.single_eq_same] at h1; exact one_ne_zero h1

/-- Stabilizer density of any non-`S_d`-invariant submodule `W` in ANY `S_d`-module is `≤ 1 / 2`. -/
theorem submoduleStabilizer_density_le_half {d : ℕ} {K V : Type*} [CommRing K] [AddCommGroup V]
    [Module K V] (ρ : Equiv.Perm (Fin d) →* (V →ₗ[K] V)) (W : Submodule K V)
    (hnot : ∃ σ : Equiv.Perm (Fin d), ¬ ∀ v ∈ W, ρ σ v ∈ W) :
    ((submoduleStabilizerFinset ρ W).card : ℝ) / (Nat.factorial d : ℝ) ≤ 1 / 2 := by
  classical
  let H : Subgroup (Equiv.Perm (Fin d)) :=
    { carrier := {σ | ∀ v ∈ W, ρ σ v ∈ W}
      mul_mem' := fun hσ hτ v hv => by rw [map_mul]; exact hσ _ (hτ v hv)
      one_mem' := fun _ hv => by simpa using hv
      inv_mem' := fun {σ} hσ v hv => by
        have hpow : ∀ m : ℕ, ∀ w ∈ W, ρ (σ ^ m) w ∈ W := by
          intro m; induction m with
          | zero => intro _ hw; simpa using hw
          | succ _ ih => intro w hw; rw [pow_succ, map_mul]; exact ih _ (hσ w hw)
        have hord : σ ^ Nat.factorial d = 1 := by
          have h1 : σ ^ Fintype.card (Equiv.Perm (Fin d)) = 1 := pow_card_eq_one
          rwa [Fintype.card_perm, Fintype.card_fin] at h1
        have hinv : σ⁻¹ = σ ^ (Nat.factorial d - 1) := inv_eq_of_mul_eq_one_right <| by
          rw [← pow_succ', Nat.sub_add_cancel (Nat.factorial_pos d), hord]
        rw [hinv]; exact hpow _ v hv }
  have hdvd : Nat.card H ∣ Nat.card (Equiv.Perm (Fin d)) := Subgroup.card_subgroup_dvd_card H
  have hcardH : (submoduleStabilizerFinset ρ W).card = Nat.card H := by
    rw [Nat.card_eq_fintype_card, ← Fintype.card_coe]
    refine Fintype.card_congr ⟨fun x => ⟨x.1, (Finset.mem_filter.mp x.2).2⟩,
      fun x => ⟨x.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.2⟩⟩,
      fun _ => rfl, fun _ => rfl⟩
  rw [← hcardH, Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin] at hdvd
  rcases hdvd with ⟨q, hq⟩
  have hq0 : q ≠ 0 := fun h => by rw [h, mul_zero] at hq; exact Nat.factorial_ne_zero d hq
  have hq1 : q ≠ 1 := fun h => by
    rw [h, mul_one] at hq; rcases hnot with ⟨σ, hσ⟩
    have huniv : submoduleStabilizerFinset ρ W = Finset.univ :=
      Finset.eq_univ_of_card _ (by rw [Fintype.card_perm, Fintype.card_fin]; exact hq.symm)
    exact hσ (Finset.mem_filter.mp (huniv ▸ Finset.mem_univ σ)).2
  have h2le : 2 * (submoduleStabilizerFinset ρ W).card ≤ Nat.factorial d := by
    rw [hq, mul_comm]; exact Nat.mul_le_mul_left _ (by omega)
  have hfac : (0 : ℝ) < (Nat.factorial d : ℝ) := by exact_mod_cast Nat.factorial_pos d
  have hreal : (2 : ℝ) * ((submoduleStabilizerFinset ρ W).card : ℝ) ≤ (Nat.factorial d : ℝ) := by
    exact_mod_cast h2le
  rw [div_le_iff₀ hfac]; linarith

/-- Stabilizer density of any non-`S_d`-invariant submodule is `≤ 27 / 32`. -/
theorem submoduleStabilizer_density_le_27_div_32 {d : ℕ} {K V : Type*} [CommRing K]
    [AddCommGroup V] [Module K V] (ρ : Equiv.Perm (Fin d) →* (V →ₗ[K] V)) (W : Submodule K V)
    (hnot : ∃ σ : Equiv.Perm (Fin d), ¬ ∀ v ∈ W, ρ σ v ∈ W) :
    ((submoduleStabilizerFinset ρ W).card : ℝ) / (Nat.factorial d : ℝ) ≤ 27 / 32 :=
  le_trans (submoduleStabilizer_density_le_half ρ W hnot) (by norm_num)

/-- Conjugate union of any intransitive subgroup stabilizing an `s`-subset (`1 ≤ s < d`) has
density `≤ 27 / 32`. -/
theorem intransitiveSubgroup_conjugateUnion_density_le_27_div_32 {d s : ℕ}
    (hs1 : 1 ≤ s) (hsd : s < d) (H : Subgroup (Equiv.Perm (Fin d)))
    (A : Finset (Fin d)) (hAcard : A.card = s) (hH : ∀ h ∈ H, ∀ x ∈ A, h x ∈ A) :
    ((@Finset.filter _ (fun σ : Equiv.Perm (Fin d) => ∃ g : Equiv.Perm (Fin d), g⁻¹ * σ * g ∈ H)
      (Classical.decPred _) Finset.univ).card : ℝ) / (Nat.factorial d : ℝ) ≤ 27 / 32 := by
  have hsub : @Finset.filter _ (fun σ : Equiv.Perm (Fin d) =>
      ∃ g : Equiv.Perm (Fin d), g⁻¹ * σ * g ∈ H) (Classical.decPred _) Finset.univ ⊆
      invariantSubsetFinset d s := by
    intro σ hσ; rcases ((@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp hσ).2 with ⟨g, hg⟩
    have hconj := (invariantSubsetFinset_conj (g⁻¹ * σ * g) g).mpr
      (mem_invariantSubsetFinset.mpr ⟨A, hAcard, hH _ hg⟩)
    simpa [mul_assoc] using hconj
  exact le_trans (div_le_div_of_nonneg_right (by exact_mod_cast Finset.card_le_card hsub)
    (by exact_mod_cast (Nat.factorial_pos d).le))
    (symmetricGroup_invariantSubspace_density_le_27_div_32 hs1 hsd)

/-- Conjugate union of any intransitive subgroup stabilizing an `s`-subset (`1 ≤ s < d`) has
density strictly `< 7 / 8`. -/
theorem intransitiveSubgroup_conjugateUnion_density_lt_seven_eighths {d s : ℕ}
    (hs1 : 1 ≤ s) (hsd : s < d) (H : Subgroup (Equiv.Perm (Fin d)))
    (A : Finset (Fin d)) (hAcard : A.card = s) (hH : ∀ h ∈ H, ∀ x ∈ A, h x ∈ A) :
    ((@Finset.filter _ (fun σ : Equiv.Perm (Fin d) => ∃ g : Equiv.Perm (Fin d), g⁻¹ * σ * g ∈ H)
      (Classical.decPred _) Finset.univ).card : ℝ) / (Nat.factorial d : ℝ) < 7 / 8 :=
  lt_of_le_of_lt
    (intransitiveSubgroup_conjugateUnion_density_le_27_div_32 hs1 hsd H A hAcard hH) (by norm_num)

/-! ### 4. Coupling with Quantitative Split-Prime Satake Equidistribution -/

/-- Empirical proportion of spectral weight in `D` whose monodromy permutation lies in
`C_s(d)`. -/
@[expose] def empiricalInvariantSubspaceMass {n d : ℕ} {ι : Type*} [Fintype ι]
    (D : SplitSatakeEmpiricalDatum n ι) (frob : ι → Equiv.Perm (Fin d)) (s : ℕ) : ℝ :=
  D.totalWeight⁻¹ * ∑ j : ι, if frob j ∈ invariantSubsetFinset d s then D.mult j else 0

/-- Definitional expansion of `empiricalInvariantSubspaceMass`. -/
theorem empiricalInvariantSubspaceMass_eq {n d : ℕ} {ι : Type*} [Fintype ι]
    (D : SplitSatakeEmpiricalDatum n ι) (frob : ι → Equiv.Perm (Fin d)) (s : ℕ) :
    empiricalInvariantSubspaceMass D frob s =
      D.totalWeight⁻¹ * ∑ j : ι, if frob j ∈ invariantSubsetFinset d s then D.mult j else 0 := rfl

private lemma empiricalInvariantSubspaceMass_le_re_empiricalExpect {n d : ℕ} {ι : Type*} [Fintype ι]
    (D : SplitSatakeEmpiricalDatum n ι) (hnonneg : ∀ j : ι, 0 ≤ D.mult j)
    (hW : 0 < D.totalWeight) (frob : ι → Equiv.Perm (Fin d)) (s : ℕ) {f : (Fin n → ℂ) → ℂ}
    (hind : ∀ j : ι, (if frob j ∈ invariantSubsetFinset d s then (1 : ℝ) else 0) ≤
      (f (D.satake j)).re) :
    empiricalInvariantSubspaceMass D frob s ≤ (D.empiricalExpect f).re := by
  unfold empiricalInvariantSubspaceMass
  rw [D.empiricalExpect_eq, ← Complex.ofReal_inv, Complex.re_ofReal_mul, Complex.re_sum]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => ?_) (inv_nonneg.mpr hW.le)
  rw [Complex.re_ofReal_mul]; have hj := hind j
  by_cases h : frob j ∈ invariantSubsetFinset d s
  · rw [ite_eq_left h] at hj ⊢; nlinarith [hnonneg j]
  · rw [ite_eq_right h] at hj ⊢; exact mul_nonneg (hnonneg j) hj

/-- **Satake equidistribution bridge**: when an admissible empirical Satake family satisfies the
trace formula bound of `definiteUnitary_satake_equidistribution_rate` with total Sato--Tate error
`< 5 / 32`, there exists a positive-multiplicity constituent outside `C_s(d)`. -/
theorem empirical_nonInvariantSubspace_pos_of_satake_equidistribution {n d s : ℕ}
    {ι : Type*} [Fintype ι] (hs1 : 1 ≤ s) (hsd : s < d)
    (D : SplitSatakeEmpiricalDatum n ι) (hAdm : D.IsAdmissible) {m : ℕ}
    (hgap : IsWeightWallGap D.weight m) {f : (Fin n → ℂ) → ℂ} (hf : Continuous f) {B : ℝ}
    (hB : ∀ θ ∈ torusAngleCube n, ‖f (torusUnitCircle n θ)‖ ≤ B)
    {vol : ℝ} (hvol : 0 < vol) (E_f E_1 : ℂ) {ε_f ε_1 : ℝ}
    (hTf : ∑ j : ι, (D.mult j : ℂ) * f (D.satake j) =
      ((vol * (archWeylDimRat D.weight : ℝ) : ℝ) : ℂ) * plancherelExpect n D.primeNorm f + E_f)
    (hT1 : (D.totalWeight : ℂ) = ((vol * (archWeylDimRat D.weight : ℝ) : ℝ) : ℂ) + E_1)
    (hEf : ‖E_f‖ ≤ ε_f) (hE1 : ‖E_1‖ ≤ ε_1)
    (hdom : ε_1 < vol * ((m + 1 : ℝ) ^ (n.choose 2))) (frob : ι → Equiv.Perm (Fin d))
    (hST : satoTateExpect n f = (invariantSubsetDensity d s : ℂ))
    (hind : ∀ j : ι, (if frob j ∈ invariantSubsetFinset d s then (1 : ℝ) else 0) ≤
      (f (D.satake j)).re)
    (herr : (ε_f + B * ε_1) / (vol * ((m + 1 : ℝ) ^ (n.choose 2)) - ε_1) +
      B * plancherelToSatoTateRate n D.primeNorm < 5 / 32) :
    empiricalInvariantSubspaceMass D frob s < 1 ∧
      ∃ j : ι, 0 < D.mult j ∧ frob j ∉ invariantSubsetFinset d s := by
  have hrate := (definiteUnitary_satake_equidistribution_rate D hAdm hgap hf hB hvol E_f E_1
    hTf hT1 hEf hE1 hdom).2
  rcases hAdm with ⟨_, _, _, hnonneg, hW⟩
  have h1 := empiricalInvariantSubspaceMass_le_re_empiricalExpect D hnonneg hW frob s hind
  have h2 : (satoTateExpect n f).re = invariantSubsetDensity d s := by rw [hST, Complex.ofReal_re]
  have hre : (D.empiricalExpect f).re - (satoTateExpect n f).re ≤
      ‖D.empiricalExpect f - satoTateExpect n f‖ := by
    simpa only [Complex.sub_re] using
      (le_abs_self _).trans (Complex.abs_re_le_norm (D.empiricalExpect f - satoTateExpect n f))
  have hdens := symmetricGroup_invariantSubspace_density_le_27_div_32 hs1 hsd
  have hlt1 : empiricalInvariantSubspaceMass D frob s < 1 := by linarith
  refine ⟨hlt1, ?_⟩
  by_contra hnot; push Not at hnot
  have hsum_eq : (∑ j : ι, if frob j ∈ invariantSubsetFinset d s then D.mult j else 0) =
      D.totalWeight := by
    rw [D.totalWeight_eq]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hm : 0 < D.mult j
    · rw [ite_eq_left (hnot j hm)]
    · have hj0 : D.mult j = 0 := le_antisymm (not_lt.mp hm) (hnonneg j); simp [hj0]
  have h1eq : empiricalInvariantSubspaceMass D frob s = 1 := by
    unfold empiricalInvariantSubspaceMass; rw [hsum_eq, inv_mul_cancel₀ hW.ne']
  linarith

/-- Sharp `< 7 / 8` empirical invariant-subspace mass corollary when total Sato--Tate
equidistribution error is `< 1 / 32`. -/
theorem empirical_invariantSubspaceMass_lt_seven_eighths_of_equidistribution {n d s : ℕ}
    {ι : Type*} [Fintype ι] (hs1 : 1 ≤ s) (hsd : s < d)
    (D : SplitSatakeEmpiricalDatum n ι) (hAdm : D.IsAdmissible) {m : ℕ}
    (hgap : IsWeightWallGap D.weight m) {f : (Fin n → ℂ) → ℂ} (hf : Continuous f) {B : ℝ}
    (hB : ∀ θ ∈ torusAngleCube n, ‖f (torusUnitCircle n θ)‖ ≤ B)
    {vol : ℝ} (hvol : 0 < vol) (E_f E_1 : ℂ) {ε_f ε_1 : ℝ}
    (hTf : ∑ j : ι, (D.mult j : ℂ) * f (D.satake j) =
      ((vol * (archWeylDimRat D.weight : ℝ) : ℝ) : ℂ) * plancherelExpect n D.primeNorm f + E_f)
    (hT1 : (D.totalWeight : ℂ) = ((vol * (archWeylDimRat D.weight : ℝ) : ℝ) : ℂ) + E_1)
    (hEf : ‖E_f‖ ≤ ε_f) (hE1 : ‖E_1‖ ≤ ε_1)
    (hdom : ε_1 < vol * ((m + 1 : ℝ) ^ (n.choose 2))) (frob : ι → Equiv.Perm (Fin d))
    (hST : satoTateExpect n f = (invariantSubsetDensity d s : ℂ))
    (hind : ∀ j : ι, (if frob j ∈ invariantSubsetFinset d s then (1 : ℝ) else 0) ≤
      (f (D.satake j)).re)
    (herr : (ε_f + B * ε_1) / (vol * ((m + 1 : ℝ) ^ (n.choose 2)) - ε_1) +
      B * plancherelToSatoTateRate n D.primeNorm < 1 / 32) :
    empiricalInvariantSubspaceMass D frob s < 7 / 8 := by
  have hrate := (definiteUnitary_satake_equidistribution_rate D hAdm hgap hf hB hvol E_f E_1
    hTf hT1 hEf hE1 hdom).2
  rcases hAdm with ⟨_, _, _, hnonneg, hW⟩
  have h1 := empiricalInvariantSubspaceMass_le_re_empiricalExpect D hnonneg hW frob s hind
  have h2 : (satoTateExpect n f).re = invariantSubsetDensity d s := by rw [hST, Complex.ofReal_re]
  have hre : (D.empiricalExpect f).re - (satoTateExpect n f).re ≤
      ‖D.empiricalExpect f - satoTateExpect n f‖ := by
    simpa only [Complex.sub_re] using
      (le_abs_self _).trans (Complex.abs_re_le_norm (D.empiricalExpect f - satoTateExpect n f))
  have hdens := symmetricGroup_invariantSubspace_density_le_27_div_32 hs1 hsd
  linarith

/-! ### 5. Exact Small-Degree Evaluations (`d = 2, 3, 4`) and Drop-One Sharpness -/

private lemma card_invariantSubset_eq_self (d : ℕ) :
    (invariantSubsetFinset d d).card = Nat.factorial d := by
  rw [invariantSubsetFinset_self, Finset.card_univ, Fintype.card_perm, Fintype.card_fin]

private lemma card_zeroCycleFiber_inter_eq_of_eq {d k : ℕ} (hd : 0 < d) (hk1 : 1 ≤ k)
    (hkd : k ≤ d) :
    (zeroCycleFiber d hd k ∩ invariantSubsetFinset d k).card = Nat.factorial (d - 1) := by
  have hsub : zeroCycleFiber d hd k ⊆ invariantSubsetFinset d k := by
    intro σ hσ; have hlen : Function.minimalPeriod σ ⟨0, hd⟩ = k := (Finset.mem_filter.mp hσ).2
    refine mem_invariantSubsetFinset.mpr ⟨zeroOrbit d hd σ, by
      rw [card_zeroOrbit]; exact hlen, fun _ hx => ?_⟩
    rcases Finset.mem_image.mp hx with ⟨i, _, rfl⟩
    rw [← Function.iterate_succ_apply' σ]
    refine Finset.mem_image.mpr ⟨(i + 1) % k,
      Finset.mem_range.mpr (by unfold zeroCycleLen; rw [hlen]; exact Nat.mod_lt _ hk1), ?_⟩
    have hmod := Function.iterate_mod_minimalPeriod_eq (f := σ) (x := ⟨0, hd⟩) (n := i + 1)
    rwa [hlen] at hmod
  rw [Finset.inter_eq_left.mpr hsub, card_zeroCycleFiber hd hk1 hkd]

/-- Exact `0`-binder evaluation for `d = 2`: `|C_1(2)| = 1`, `2! = 2`, density `1 / 2`. -/
theorem card_invariantSubsetFinset_two_one :
    (invariantSubsetFinset 2 1).card = 1 ∧ Nat.factorial 2 = 2 ∧
      invariantSubsetDensity 2 1 = 1 / 2 := by
  have hc : (invariantSubsetFinset 2 1).card = 1 := by
    have hd : 0 < 2 := by decide
    rw [card_invariantSubset_eq_sum_fibers hd, show Finset.Icc 1 2 = {1, 2} from rfl,
      Finset.sum_pair (by decide : (1 : ℕ) ≠ 2),
      card_zeroCycleFiber_inter_eq_of_eq hd (by decide) (by decide),
      card_zeroCycleFiber_inter_invariantSubset_eq_zero (k := 2) hd (by decide) (by decide)
        (by decide) (by decide)]
    norm_num [Nat.factorial]
  exact ⟨hc, by decide, by unfold invariantSubsetDensity; rw [hc]; norm_num [Nat.factorial]⟩

/-- Exact `0`-binder evaluation for `d = 3`: `|C_1(3)| = |C_2(3)| = 4`, `3! = 6`, density `2 / 3`
(attaining exact sharpness of `invariantSubsetDensity_le_two_thirds`). -/
theorem card_invariantSubsetFinset_three :
    (invariantSubsetFinset 3 1).card = 4 ∧ (invariantSubsetFinset 3 2).card = 4 ∧
      Nat.factorial 3 = 6 ∧ invariantSubsetDensity 3 1 = 2 / 3 := by
  have hc1 : (invariantSubsetFinset 3 1).card = 4 := by
    have hd : 0 < 3 := by decide
    rw [card_invariantSubset_eq_sum_fibers hd, show Finset.Icc 1 3 = {1, 2, 3} from by decide,
      Finset.sum_insert (by decide), Finset.sum_pair (by decide : (2 : ℕ) ≠ 3),
      card_zeroCycleFiber_inter_eq_of_eq hd (by decide) (by decide),
      card_zeroCycleFiber_inter_invariantSubset_eq_zero (k := 3) hd (by decide) (by decide)
        (by decide) (by decide)]
    have hk2 := card_zeroCycleFiber_inter_invariantSubset_eq (d := 3) (k := 2) (s := 1)
      hd (by decide) (by decide) (by decide)
    rw [show 3 - 2 = 1 from rfl, card_invariantSubset_eq_self 1] at hk2
    norm_num [Nat.factorial] at hk2 ⊢; omega
  have hc2 : (invariantSubsetFinset 3 2).card = 4 := by
    rw [show (2 : ℕ) = 3 - 1 from rfl, invariantSubsetFinset_compl (by decide), hc1]
  exact ⟨hc1, hc2, by decide, by unfold invariantSubsetDensity; rw [hc1]; norm_num [Nat.factorial]⟩

/-- Exact `0`-binder evaluation for `d = 4`: `|C_1(4)| = |C_3(4)| = 15` (density `5 / 8`),
`|C_2(4)| = 10` (density `5 / 12`), and `4! = 24`. -/
theorem card_invariantSubsetFinset_four :
    (invariantSubsetFinset 4 1).card = 15 ∧ (invariantSubsetFinset 4 2).card = 10 ∧
      (invariantSubsetFinset 4 3).card = 15 ∧ Nat.factorial 4 = 24 ∧
      invariantSubsetDensity 4 1 = 5 / 8 ∧ invariantSubsetDensity 4 2 = 5 / 12 := by
  have hd : 0 < 4 := by decide
  have h1234 : Finset.Icc 1 4 = {1, 2, 3, 4} := by decide
  have hc1 : (invariantSubsetFinset 4 1).card = 15 := by
    rw [card_invariantSubset_eq_sum_fibers hd, h1234, Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_pair (by decide : (3 : ℕ) ≠ 4),
      card_zeroCycleFiber_inter_eq_of_eq hd (by decide) (by decide),
      card_zeroCycleFiber_inter_invariantSubset_eq_zero (k := 4) hd (by decide) (by decide)
        (by decide) (by decide)]
    have hk2 := card_zeroCycleFiber_inter_invariantSubset_eq (d := 4) (k := 2) (s := 1)
      hd (by decide) (by decide) (by decide)
    have hk3 := card_zeroCycleFiber_inter_invariantSubset_eq (d := 4) (k := 3) (s := 1)
      hd (by decide) (by decide) (by decide)
    rw [show 4 - 2 = 2 from rfl, card_invariantSubsetFinset_two_one.1] at hk2
    rw [show 4 - 3 = 1 from rfl, card_invariantSubset_eq_self 1] at hk3
    norm_num [Nat.factorial] at hk2 hk3 ⊢; omega
  have hc3 : (invariantSubsetFinset 4 3).card = 15 := by
    rw [show (3 : ℕ) = 4 - 1 from rfl, invariantSubsetFinset_compl (by decide), hc1]
  have hc2 : (invariantSubsetFinset 4 2).card = 10 := by
    rw [card_invariantSubset_eq_sum_fibers hd, h1234, Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_pair (by decide : (3 : ℕ) ≠ 4),
      card_zeroCycleFiber_inter_eq_of_eq (k := 2) hd (by decide) (by decide),
      card_zeroCycleFiber_inter_invariantSubset_eq_zero (k := 3) hd (by decide) (by decide)
        (by decide) (by decide),
      card_zeroCycleFiber_inter_invariantSubset_eq_zero (k := 4) hd (by decide) (by decide)
        (by decide) (by decide)]
    have hk1 : (zeroCycleFiber 4 hd 1 ∩ invariantSubsetFinset 4 2).card =
        (invariantSubsetFinset 3 1).card := by
      let f0 : Fin (1 - 1) ↪ {x : Fin 4 // x ≠ ⟨0, hd⟩} :=
        ⟨fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
      have hk11 : (1 : ℕ) ≤ 1 := le_rfl
      have hiff : ∀ τ : Equiv.Perm (Fin (4 - 1)),
          buildFiberPerm hd hk11 f0 τ ∈ invariantSubsetFinset 4 2 ↔
            τ ∈ invariantSubsetFinset (4 - 1) 1 := fun τ => by
        rw [mem_invariantSubsetFinset, mem_invariantSubsetFinset]
        constructor
        · rintro ⟨A, hAcard, hA⟩
          have hfrom : ∀ S : Finset (Fin 4), S.card = 2 → (⟨0, hd⟩ : Fin 4) ∈ S →
              (∀ x ∈ S, buildFiberPerm hd hk11 f0 τ x ∈ S) →
              ∃ B : Finset (Fin (4 - 1)), B.card = 1 ∧ ∀ x ∈ B, τ x ∈ B := by
            intro S hSc h0S hS
            let B : Finset (Fin (4 - 1)) := Finset.univ.filter fun j =>
              splitFin hd hk11 f0 (Sum.inr j) ∈ S
            have hBeq : B.card = (S.erase ⟨0, hd⟩).card :=
              Finset.card_bij (fun j _ => splitFin hd hk11 f0 (Sum.inr j))
                (fun _ hj => Finset.mem_erase.mpr ⟨fun heq => by
                  rw [← splitFin_inl_zero hd hk11 f0] at heq
                  exact Sum.inr_ne_inl ((splitFin hd hk11 f0).injective heq),
                  (Finset.mem_filter.mp hj).2⟩)
                (fun _ _ _ _ h => Sum.inr.inj ((splitFin hd hk11 f0).injective h))
                (fun x hx => by
                  rcases Finset.mem_erase.mp hx with ⟨hx0, hxS⟩
                  have hxr : x ∈ (orbOfEmb hd f0)ᶜ := by
                    rw [Finset.mem_compl]; unfold orbOfEmb
                    simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and,
                      not_or, not_exists]
                    exact ⟨hx0, fun i => Fin.elim0 i⟩
                  exact ⟨restEquiv hd hk11 f0 ⟨x, hxr⟩,
                    Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                      by rw [splitFin_inr_restEquiv hd hk11 f0 x hxr]; exact hxS⟩,
                    splitFin_inr_restEquiv hd hk11 f0 x hxr⟩)
            refine ⟨B, by rw [hBeq, Finset.card_erase_of_mem h0S, hSc],
              fun j hj => Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
            rw [← buildFiberPerm_apply_rest hd hk11 f0 τ j]
            exact hS _ (Finset.mem_filter.mp hj).2
          by_cases h0 : (⟨0, hd⟩ : Fin 4) ∈ A
          · exact hfrom A hAcard h0 hA
          · exact hfrom Aᶜ (by rw [Finset.card_compl, Fintype.card_fin, hAcard])
              (Finset.mem_compl.mpr h0)
              (perm_mapsTo_compl (buildFiberPerm hd hk11 f0 τ) hA)
        · rintro ⟨B, hBcard, hB⟩
          let emb : Fin (4 - 1) → Fin 4 := fun j => splitFin hd hk11 f0 (Sum.inr j)
          have h0_not : (⟨0, hd⟩ : Fin 4) ∉ B.image emb := by
            intro h; rcases Finset.mem_image.mp h with ⟨_, _, hj⟩
            rw [← splitFin_inl_zero hd hk11 f0] at hj
            exact Sum.inr_ne_inl ((splitFin hd hk11 f0).injective hj)
          refine ⟨insert ⟨0, hd⟩ (B.image emb),
            by rw [Finset.card_insert_of_notMem h0_not, Finset.card_image_of_injective _
              (fun _ _ h => Sum.inr.inj ((splitFin hd hk11 f0).injective h)),
              hBcard], fun _ hx => ?_⟩
          rcases Finset.mem_insert.mp hx with rfl | hxB
          · rw [← splitFin_inl_zero hd hk11 f0, buildFiberPerm_apply_orb,
              show stdCycle 1 hk11 ⟨0, hk11⟩ = ⟨0, hk11⟩ from
                Fin.ext (by change (0 + 1) % 1 = 0; norm_num),
              splitFin_inl_zero]; exact Finset.mem_insert_self _ _
          · rcases Finset.mem_image.mp hxB with ⟨j, hj, rfl⟩
            exact Finset.mem_insert_of_mem (Finset.mem_image.mpr
              ⟨τ j, hB j hj, (buildFiberPerm_apply_rest hd hk11 f0 τ j).symm⟩)
      symm
      exact Finset.card_bij (fun τ _ => buildFiberPerm hd hk11 f0 τ)
        (fun τ hτ => Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          zeroCycleLen_buildFiberPerm hd hk11 f0 τ⟩, (hiff τ).mpr hτ⟩)
        (fun τ₁ _ τ₂ _ h => congrArg Prod.snd
          (@buildFiberPerm_injective 4 1 hd hk11 (f0, τ₁) (f0, τ₂) h))
        (fun σ hσ => by
          rcases Finset.mem_inter.mp hσ with ⟨hfib, hinv⟩
          obtain ⟨⟨f, τ⟩, hft⟩ := (fiberEquiv_bijective hd hk11).2 ⟨σ, hfib⟩
          have hf : f = f0 := DFunLike.ext _ _ fun i => Fin.elim0 i
          subst hf
          have heq : buildFiberPerm hd hk11 f0 τ = σ := congrArg Subtype.val hft
          rw [← heq] at hinv
          exact ⟨τ, (hiff τ).mp hinv, heq⟩)
    rw [hk1, card_invariantSubsetFinset_three.1]; norm_num [Nat.factorial]
  exact ⟨hc1, hc2, hc3, by decide,
    by unfold invariantSubsetDensity; rw [hc1]; norm_num [Nat.factorial],
    by unfold invariantSubsetDensity; rw [hc2]; norm_num [Nat.factorial]⟩

/-- Drop-one sharpness (`1 ≤ s`): at `s = 0`, `|C_0(d)| = d!` and density `= 1 > 7 / 8`. -/
theorem sharpness_drop_one_le_s (d : ℕ) :
    (invariantSubsetFinset d 0).card = Nat.factorial d ∧
      invariantSubsetDensity d 0 = 1 ∧ (7 / 8 : ℝ) < invariantSubsetDensity d 0 := by
  have hc : (invariantSubsetFinset d 0).card = Nat.factorial d := by
    rw [invariantSubsetFinset_zero, Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
  exact ⟨hc, invariantSubsetDensity_zero d, by rw [invariantSubsetDensity_zero]; norm_num⟩

/-- Drop-one sharpness (`s < d`): at `s = d`, `|C_d(d)| = d!` and density `= 1 > 7 / 8`. -/
theorem sharpness_drop_s_lt_d (d : ℕ) :
    (invariantSubsetFinset d d).card = Nat.factorial d ∧
      invariantSubsetDensity d d = 1 ∧ (7 / 8 : ℝ) < invariantSubsetDensity d d :=
  ⟨card_invariantSubset_eq_self d, invariantSubsetDensity_self d,
    by rw [invariantSubsetDensity_self]; norm_num⟩

/-- Exact cardinality of the unfixed-dimension union `U(d) = ⋃_{1 ≤ s < d} C_s(d)`:
`|U(d)| = d! - (d - 1)!` for all `d ≥ 2`. -/
theorem card_properInvariantSubsetUnion {d : ℕ} (hd2 : 2 ≤ d) :
    (properInvariantSubsetUnion d).card = Nat.factorial d - Nat.factorial (d - 1) := by
  have hd : 0 < d := by omega
  have hcompl : properInvariantSubsetUnion d = (zeroCycleFiber d hd d)ᶜ := by
    ext σ
    simp only [properInvariantSubsetUnion, Finset.mem_biUnion, Finset.mem_Ico, Finset.mem_compl,
      zeroCycleFiber, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨s, ⟨_, hsd⟩, hσ⟩ hlen
      have h0 := card_zeroCycleFiber_inter_invariantSubset_eq_zero hd hd le_rfl hsd (by omega)
      have hpos : 0 < (zeroCycleFiber d hd d ∩ invariantSubsetFinset d s).card :=
        Finset.card_pos.mpr ⟨σ, Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, hlen⟩, hσ⟩⟩
      omega
    · intro hne
      have hb := zeroCycleLen_bounds hd σ
      refine ⟨zeroCycleLen d hd σ, ⟨hb.1, lt_of_le_of_ne hb.2 hne⟩,
        mem_invariantSubsetFinset.mpr ⟨zeroOrbit d hd σ, card_zeroOrbit hd σ, fun _ hx => ?_⟩⟩
      rcases Finset.mem_image.mp hx with ⟨i, _, rfl⟩
      rw [← Function.iterate_succ_apply' σ]
      exact Finset.mem_image.mpr ⟨(i + 1) % zeroCycleLen d hd σ,
        Finset.mem_range.mpr (Nat.mod_lt _ hb.1), Function.iterate_mod_minimalPeriod_eq⟩
  rw [hcompl, Finset.card_compl, Fintype.card_perm, Fintype.card_fin,
    card_zeroCycleFiber hd hd le_rfl]

/-- Drop-one sharpness (fixed dimension `s`): the union `U(d) = ⋃_{1 ≤ s < d} C_s(d)` has
exact density `1 - 1 / d`, exceeding `27 / 32` at `d = 7`, reaching `7 / 8` at `d = 8`, and
exceeding `7 / 8` at `d = 9`. -/
theorem sharpness_drop_fixed_s_union :
    (∀ {d : ℕ}, 2 ≤ d → ((properInvariantSubsetUnion d).card : ℝ) / (Nat.factorial d : ℝ) =
      1 - (d : ℝ)⁻¹) ∧
    (27 / 32 : ℝ) < ((properInvariantSubsetUnion 7).card : ℝ) / (Nat.factorial 7 : ℝ) ∧
    ((properInvariantSubsetUnion 8).card : ℝ) / (Nat.factorial 8 : ℝ) = 7 / 8 ∧
    (7 / 8 : ℝ) < ((properInvariantSubsetUnion 9).card : ℝ) / (Nat.factorial 9 : ℝ) := by
  have hform : ∀ {d : ℕ}, 2 ≤ d →
      ((properInvariantSubsetUnion d).card : ℝ) / (Nat.factorial d : ℝ) = 1 - (d : ℝ)⁻¹ := by
    intro d hd2; rw [card_properInvariantSubsetUnion hd2]
    have hfac_eq : d * Nat.factorial (d - 1) = Nat.factorial d := by
      cases d with
      | zero => omega
      | succ m => simp [Nat.factorial_succ]
    rw [Nat.cast_sub (Nat.factorial_le (by omega))]
    have hd_ne : (d : ℝ) ≠ 0 := by exact_mod_cast (by omega : d ≠ 0)
    have hf_ne : (Nat.factorial (d - 1) : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero (d - 1)
    rw [show (Nat.factorial d : ℝ) = (d : ℝ) * (Nat.factorial (d - 1) : ℝ) by
      exact_mod_cast hfac_eq.symm]
    field_simp [hd_ne, hf_ne]
  exact ⟨hform, by rw [hform (by norm_num)]; norm_num, by rw [hform (by norm_num)]; norm_num,
    by rw [hform (by norm_num)]; norm_num⟩

/-- Drop-one sharpness (non-`S_d`-invariance of `W`): for every `d ≥ 2` and nontrivial commutative
ring `K`, the diagonal line `W = K · (1, ..., 1) ⊂ K^d` is proper and nontrivial, yet its
stabilizer density is `1 > 7 / 8`. -/
theorem sharpness_drop_nonInvariant_subspace {d : ℕ} (hd2 : 2 ≤ d) (K : Type*)
    [CommRing K] [Nontrivial K] :
    let ρ : Equiv.Perm (Fin d) →* ((Fin d → K) →ₗ[K] (Fin d → K)) :=
      { toFun := fun σ => (permBasisAction (Pi.basisFun K (Fin d)) σ).toLinearMap
        map_one' := by simp [map_one]; rfl
        map_mul' := fun _ _ => by simp [map_mul] }
    let W : Submodule K (Fin d → K) := Submodule.span K {fun _ => (1 : K)}
    W ≠ ⊥ ∧ W ≠ ⊤ ∧
      ((submoduleStabilizerFinset ρ W).card : ℝ) / (Nat.factorial d : ℝ) = 1 := by
  intro ρ W
  have hne_bot : W ≠ ⊥ := fun h => by
    have hmem : (fun _ : Fin d => (1 : K)) ∈ (⊥ : Submodule K (Fin d → K)) :=
      h ▸ Submodule.subset_span (Set.mem_singleton _)
    have h0 : (fun _ : Fin d => (1 : K)) = 0 := by simpa using hmem
    exact one_ne_zero (congrFun h0 ⟨0, by omega⟩)
  have hne_top : W ≠ ⊤ := fun h => by
    let e0 : Fin d → K := fun i => if i = ⟨0, by omega⟩ then 1 else 0
    rcases Submodule.mem_span_singleton.mp (h.symm ▸ (Submodule.mem_top : e0 ∈ ⊤)) with ⟨c, hc⟩
    have h0 := congrFun hc ⟨0, by omega⟩; have h1 := congrFun hc ⟨1, by omega⟩
    dsimp only [e0] at h0 h1
    simp only [Pi.smul_apply, smul_eq_mul, mul_one, ↓reduceIte] at h0 h1
    rw [ite_eq_right (show (⟨1, by omega⟩ : Fin d) ≠ ⟨0, by omega⟩ by intro he; cases he)] at h1
    exact one_ne_zero (h0.symm.trans h1)
  have hall : submoduleStabilizerFinset ρ W = Finset.univ := by
    ext σ
    simp only [submoduleStabilizerFinset, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    have hfix : ρ σ (fun _ => (1 : K)) = fun _ => (1 : K) := by
      have hsum : (fun _ : Fin d => (1 : K)) = ∑ i : Fin d, Pi.basisFun K (Fin d) i := by
        ext j; simp [Pi.basisFun_apply, Pi.single_apply]
      rw [hsum, map_sum]
      have hterm : ∀ i : Fin d, ρ σ (Pi.basisFun K (Fin d) i) = Pi.basisFun K (Fin d) (σ i) :=
        fun i => by
          change ((Pi.basisFun K (Fin d)).equiv (Pi.basisFun K (Fin d)) σ)
            (Pi.basisFun K (Fin d) i) = Pi.basisFun K (Fin d) (σ i)
          rw [Module.Basis.equiv_apply]
      simp_rw [hterm]
      exact Equiv.sum_comp σ (fun i => Pi.basisFun K (Fin d) i)
    intro _ hv; rcases Submodule.mem_span_singleton.mp hv with ⟨c, rfl⟩
    rw [map_smul, hfix]
    exact Submodule.smul_mem W c (Submodule.subset_span (Set.mem_singleton _))
  refine ⟨hne_bot, hne_top, ?_⟩
  rw [hall, Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
  exact div_self (by exact_mod_cast Nat.factorial_ne_zero d)

end PaperLib.NumberTheory.Automorphic.DefiniteUnitaryBaseChange
