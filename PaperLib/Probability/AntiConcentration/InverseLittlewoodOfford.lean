/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Probability.AntiConcentration.LazyRademacherWalk
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Combinatorics.Additive.CauchyDavenport

/-!
# Inverse Littlewood--Offord Structure for Finite-Field Lazy Rademacher Walks

Subvector conditioning, greedy half-maximum neighborhood compression, and sublevel-set doubling
Fourier parameter comparison following Campos--Jenssen--Michelen--Sahasrabudhe for $\mu$-lazy
Rademacher walks over prime fields $\mathbb{F}_p$.

## Main declarations

* `ProbabilityTheory.lazyRademacherMaxProb_le_restrict_zero`:
  conditioning on $\iota \setminus T$ gives $\rho_\mu(v) \le \mathbb{P}(X_\mu(v|_T) = 0)$.
* `ProbabilityTheory.exists_subset_lazyRademacherNeighborhood`:
  greedy neighborhood compression extracting $T \subseteq \iota$ with
  $|T| \le (2/\mu)\log(\rho_\mu(v)^{-1})$,
  $|\{i \in \iota : v_i \notin N_\mu(v|_T)\}| \le (2/\mu)\log(\rho_\mu(v)^{-1})$, and
  $|N_\mu(v|_T)| \le 256 / \rho_\mu(v)$.
* `ProbabilityTheory.exists_lazyRademacherMaxProb_param_fourier`,
  `ProbabilityTheory.exists_rademacherMaxProb_param_fourier`:
  Fourier parameter comparison $\rho_\mu(v) \le c\,\rho_\nu(v)$ ($\mu \in (0, 1]$) and
  $\rho_1(v) \le c\,\rho_\nu(v)$ via dyadic energy sublevel doubling and Cauchy--Davenport.
* `ProbabilityTheory.exists_nontrivial_lazyRademacherNeighborhood_witness`,
  `ProbabilityTheory.exists_rademacherMaxProb_violates_fourier_of_zero`:
  non-vacuity and sharpness witnesses under standard Lean axioms.
-/

public section
noncomputable section

open Finset Real
open scoped BigOperators Pointwise

namespace ProbabilityTheory

/-! ### 1. Subvector Conditioning and Greedy Neighborhood Compression -/

private lemma ternaryWeight_nonneg {μ : ℝ} (hμ0 : 0 ≤ μ) (hμ1 : μ ≤ 1) (k : Fin 3) :
    0 ≤ lazyTernaryWeight μ k := by
  fin_cases k <;> simp <;> linarith

private lemma lazyRademacherProb_split_subset {ι : Type*} [Fintype ι] [DecidableEq ι] {p : ℕ}
    (μ : ℝ) (v : ι → ZMod p) (T : Finset ι) (x : ZMod p) :
    lazyRademacherProb μ v x =
      ∑ ε₂ : {i : ι // i ∉ T} → Fin 3,
        (∏ k : {i : ι // i ∉ T}, lazyTernaryWeight μ (ε₂ k)) *
          lazyRademacherProb μ (fun j : T ↦ v j)
            (x - ∑ k : {i : ι // i ∉ T}, (lazyTernaryCoeff (ε₂ k) : ZMod p) * v k) := by
  let e : (ι → Fin 3) ≃ (T → Fin 3) × ({i : ι // i ∉ T} → Fin 3) :=
    { toFun := fun ε ↦ (fun j : T ↦ ε j.1, fun k : {i : ι // i ∉ T} ↦ ε k.1)
      invFun := fun p i ↦ if hi : i ∈ T then p.1 ⟨i, hi⟩ else p.2 ⟨i, hi⟩
      left_inv := fun ε ↦ by ext i; dsimp; split_ifs <;> rfl
      right_inv := fun ⟨p₁, p₂⟩ ↦
        Prod.ext (funext fun j ↦ by simp [j.2]) (funext fun j ↦ by simp [j.2]) }
  simp only [lazyRademacherProb_def]
  rw [Finset.sum_congr (congr_arg (@Finset.univ (ι → Fin 3)) (Subsingleton.elim _ _))
    (fun _ _ ↦ rfl),
    Fintype.sum_equiv e _ (fun q : (T → Fin 3) × ({i : ι // i ∉ T} → Fin 3) ↦
      ((∏ j : T, lazyTernaryWeight μ (q.1 j)) *
        (∏ k : {i : ι // i ∉ T}, lazyTernaryWeight μ (q.2 k))) *
        if ∑ j : T, (lazyTernaryCoeff (q.1 j) : ZMod p) * v j.1 =
            x - ∑ k : {i : ι // i ∉ T}, (lazyTernaryCoeff (q.2 k) : ZMod p) * v k.1
        then 1 else 0) (fun ε ↦ ?_),
    Fintype.sum_prod_type_right]
  · refine Finset.sum_congr rfl fun ε₂ _ ↦ ?_
    rw [Finset.sum_congr (congr_arg (@Finset.univ (T → Fin 3)) (Subsingleton.elim _ _))
      (fun _ _ ↦ rfl), Finset.mul_sum]
    exact Finset.sum_congr rfl fun ε₁ _ ↦ by ring
  · dsimp [e]
    have hwt : ∏ i : ι, lazyTernaryWeight μ (ε i) =
        (∏ j : T, lazyTernaryWeight μ (ε j.1)) *
          (∏ k : {i : ι // i ∉ T}, lazyTernaryWeight μ (ε k.1)) := by
      rw [← Finset.prod_mul_prod_compl T,
        ← Finset.prod_coe_sort T (fun i ↦ lazyTernaryWeight μ (ε i)),
        ← Finset.prod_coe_sort Tᶜ (fun i ↦ lazyTernaryWeight μ (ε i))]
      refine congrArg₂ _ rfl (Finset.prod_bij (fun k _ ↦ ⟨k.1, Finset.mem_compl.mp k.2⟩)
        (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ Subtype.ext (Subtype.mk.inj h))
        (fun j _ ↦ ⟨⟨j.1, Finset.mem_compl.mpr j.2⟩, Finset.mem_univ _, rfl⟩) (fun _ _ ↦ rfl))
    have hsum : ∑ i : ι, (lazyTernaryCoeff (ε i) : ZMod p) * v i =
        (∑ j : T, (lazyTernaryCoeff (ε j.1) : ZMod p) * v j.1) +
          ∑ k : {i : ι // i ∉ T}, (lazyTernaryCoeff (ε k.1) : ZMod p) * v k.1 := by
      rw [← Finset.sum_add_sum_compl T,
        ← Finset.sum_coe_sort T (fun i ↦ (lazyTernaryCoeff (ε i) : ZMod p) * v i),
        ← Finset.sum_coe_sort Tᶜ (fun i ↦ (lazyTernaryCoeff (ε i) : ZMod p) * v i)]
      refine congrArg₂ _ rfl (Finset.sum_bij (fun k _ ↦ ⟨k.1, Finset.mem_compl.mp k.2⟩)
        (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ Subtype.ext (Subtype.mk.inj h))
        (fun j _ ↦ ⟨⟨j.1, Finset.mem_compl.mpr j.2⟩, Finset.mem_univ _, rfl⟩) (fun _ _ ↦ rfl))
    simp only [hwt, hsum, eq_sub_iff_add_eq]
    rfl

/-- Conditioning on `Tᶜ` shows that `lazyRademacherMaxProb μ v` is bounded above by the atom
probability at `0` of the subvector restriction `v|_T`. -/
theorem lazyRademacherMaxProb_le_restrict_zero {ι : Type*} [Fintype ι]
    {p : ℕ} [Fact (Nat.Prime p)] {μ : ℝ} (hμ0 : 0 ≤ μ) (hμ1 : μ ≤ 1 / 2)
    (v : ι → ZMod p) (T : Finset ι) :
    lazyRademacherMaxProb μ v ≤ lazyRademacherProb μ (fun j : T ↦ v j) 0 := by
  classical
  rw [lazyRademacherMaxProb_eq_zero hμ1, lazyRademacherProb_split_subset μ v T 0]
  have hsum_wt : ∑ ε₂ : {i : ι // i ∉ T} → Fin 3,
      ∏ k : {i : ι // i ∉ T}, lazyTernaryWeight μ (ε₂ k) = 1 := by
    rw [← Fintype.prod_sum (fun (_ : {i : ι // i ∉ T}) (k : Fin 3) ↦ lazyTernaryWeight μ k)]
    exact Finset.prod_eq_one fun _ _ ↦ by rw [Fin.sum_univ_three]; simp; ring
  calc ∑ ε₂ : {i : ι // i ∉ T} → Fin 3,
        (∏ k : {i : ι // i ∉ T}, lazyTernaryWeight μ (ε₂ k)) *
          lazyRademacherProb μ (fun j : T ↦ v j)
            (0 - ∑ k : {i : ι // i ∉ T}, (lazyTernaryCoeff (ε₂ k) : ZMod p) * v k)
      ≤ ∑ ε₂ : {i : ι // i ∉ T} → Fin 3,
          (∏ k : {i : ι // i ∉ T}, lazyTernaryWeight μ (ε₂ k)) *
            lazyRademacherProb μ (fun j : T ↦ v j) 0 := by
        refine Finset.sum_le_sum fun ε₂ _ ↦ ?_
        gcongr
        · exact Finset.prod_nonneg fun k _ ↦ ternaryWeight_nonneg hμ0 (by linarith) (ε₂ k)
        · exact lazyRademacherProb_le_zero hμ1 _ _
    _ = lazyRademacherProb μ (fun j : T ↦ v j) 0 := by rw [← Finset.sum_mul, hsum_wt, one_mul]

private lemma lazyRademacherProb_insert_zero {ι : Type*} [DecidableEq ι] {p : ℕ}
    (μ : ℝ) (v : ι → ZMod p) (T : Finset ι) {i : ι} (hi : i ∉ T) :
    lazyRademacherProb μ (fun j : (insert i T : Finset ι) ↦ v j) 0 =
      (1 - μ) * lazyRademacherProb μ (fun j : T ↦ v j) 0 +
        μ * lazyRademacherProb μ (fun j : T ↦ v j) (v i) := by
  let T' : Finset ι := insert i T
  let Tsub : Finset T' := Finset.univ.filter fun j : T' ↦ j.1 ∈ T
  let hTsub_equiv : Tsub ≃ T :=
    { toFun := fun j ↦ ⟨j.1.1, (Finset.mem_filter.mp j.2).2⟩
      invFun := fun j ↦ ⟨⟨j.1, Finset.mem_insert_of_mem j.2⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.2⟩⟩
      left_inv := fun j ↦ by ext; rfl
      right_inv := fun j ↦ by ext; rfl }
  let hcomp_unique : Unique {j : T' // j ∉ Tsub} :=
    { default := ⟨⟨i, Finset.mem_insert_self i T⟩, fun h ↦ hi (Finset.mem_filter.mp h).2⟩
      uniq := fun j ↦ by
        ext; rcases Finset.mem_insert.mp j.1.2 with h1 | h2
        · exact h1
        · exact False.elim (j.2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2⟩)) }
  have hrestrict_eq : ∀ y : ZMod p,
      lazyRademacherProb μ (fun j : Tsub ↦ v j.1.1) y =
        lazyRademacherProb μ (fun j : T ↦ v j) y := by
    intro y; simp only [lazyRademacherProb_def]
    let eT : (Tsub → Fin 3) ≃ (T → Fin 3) :=
      Equiv.piCongrLeft' (fun _ : Tsub ↦ Fin 3) hTsub_equiv
    rw [Finset.sum_congr (congr_arg (@Finset.univ (Tsub → Fin 3)) (Subsingleton.elim _ _))
      (fun _ _ ↦ rfl),
      Finset.sum_congr (congr_arg (@Finset.univ (T → Fin 3)) (Subsingleton.elim _ _))
      (fun _ _ ↦ rfl)]
    refine Fintype.sum_equiv eT _ _ fun ε ↦ ?_
    congr 1
    · exact Fintype.prod_equiv hTsub_equiv _ _ fun j ↦ by simp [eT, Equiv.piCongrLeft'_apply]
    · congr 2
      exact Fintype.sum_equiv hTsub_equiv
        (fun j ↦ (lazyTernaryCoeff (ε j) : ZMod p) * v j.1.1)
        (fun j ↦ (lazyTernaryCoeff (eT ε j) : ZMod p) * v j.1)
        (fun j ↦ by simp [eT, Equiv.piCongrLeft'_apply, hTsub_equiv])
  rw [lazyRademacherProb_split_subset μ (fun j : T' ↦ v j) Tsub 0]
  have huniv : (Finset.univ : Finset {j : T' // j ∉ Tsub}) = {hcomp_unique.default} := by
    ext j
    simp [Unique.uniq hcomp_unique j]
  let eComp : Fin 3 ≃ ({j : T' // j ∉ Tsub} → Fin 3) :=
    { toFun := fun k _ ↦ k
      invFun := fun f ↦ f hcomp_unique.default
      left_inv := fun _ ↦ rfl
      right_inv := fun f ↦ funext fun j ↦ congr_arg f (Unique.uniq hcomp_unique j).symm }
  rw [← Fintype.sum_equiv eComp _ _ (fun _ ↦ rfl), Fin.sum_univ_three]
  simp only [huniv, Finset.prod_singleton, Finset.sum_singleton, eComp, Equiv.coe_fn_mk,
    lazyTernaryWeight_zero, lazyTernaryWeight_one, lazyTernaryWeight_two, lazyTernaryCoeff_zero,
    lazyTernaryCoeff_one, lazyTernaryCoeff_two, Int.cast_zero, zero_mul, zero_sub, neg_zero,
    Int.cast_one, one_mul, Int.cast_neg, neg_mul, sub_neg_eq_add, zero_add]
  have hdef : hcomp_unique.default.1.1 = i := rfl
  rw [hdef]
  change (1 - μ) * lazyRademacherProb μ (fun j : Tsub ↦ v j.1.1) 0 +
    (μ / 2) * lazyRademacherProb μ (fun j : Tsub ↦ v j.1.1) (-v i) +
    (μ / 2) * lazyRademacherProb μ (fun j : Tsub ↦ v j.1.1) (v i) = _
  rw [hrestrict_eq 0, hrestrict_eq (-v i), hrestrict_eq (v i), lazyRademacherProb_neg]
  ring

private lemma lazyRademacherProb_insert_le_of_notMem_neighborhood {ι : Type*}
    [DecidableEq ι] {p : ℕ} [NeZero p] {μ : ℝ} (hμ0 : 0 < μ) (hμ1 : μ ≤ 1)
    (v : ι → ZMod p) (T : Finset ι) {i : ι} (hi : i ∉ T)
    (hnot : v i ∉ lazyRademacherNeighborhood μ (fun j : T ↦ v j)) :
    lazyRademacherProb μ (fun j : (insert i T : Finset ι) ↦ v j) 0 ≤
      Real.exp (-μ / 2) * lazyRademacherProb μ (fun j : T ↦ v j) 0 := by
  rw [mem_lazyRademacherNeighborhood_iff, not_le] at hnot
  rw [lazyRademacherProb_insert_zero μ v T hi]
  have hp0 : 0 ≤ lazyRademacherProb μ (fun j : T ↦ v j) 0 :=
    lazyRademacherProb_nonneg hμ0.le hμ1 _ 0
  have hexp : 1 - μ / 2 ≤ Real.exp (-μ / 2) := by linarith [Real.add_one_le_exp (-μ / 2)]
  calc (1 - μ) * lazyRademacherProb μ (fun j : T ↦ v j) 0 +
        μ * lazyRademacherProb μ (fun j : T ↦ v j) (v i)
      ≤ (1 - μ) * lazyRademacherProb μ (fun j : T ↦ v j) 0 +
          μ * ((1 / 2 : ℝ) * lazyRademacherProb μ (fun j : T ↦ v j) 0) := by gcongr
    _ = (1 - μ / 2) * lazyRademacherProb μ (fun j : T ↦ v j) 0 := by ring
    _ ≤ Real.exp (-μ / 2) * lazyRademacherProb μ (fun j : T ↦ v j) 0 := by gcongr

/-- Greedy neighborhood compression (Campos--Jenssen--Michelen--Sahasrabudhe):
for any prime `p`, `μ ∈ (0, 1/4]`, and `v : ι → ZMod p` with `ρ_μ(v) ≥ 2 / p`, writing
`D = (2 / μ) log(ρ_μ(v)⁻¹)`, there exists `T : Finset ι` of size at most `D`
such that at most `D` coordinates `v i` fall outside `N_μ(v|_T)` and `|N_μ(v|_T)| ≤ 256 / ρ_μ(v)`.
-/
theorem exists_subset_lazyRademacherNeighborhood {ι : Type*} [Fintype ι]
    {p : ℕ} [Fact (Nat.Prime p)] {μ : ℝ} (hμ : μ ∈ Set.Ioc (0 : ℝ) (1 / 4))
    (v : ι → ZMod p) (hρ_ge : (2 : ℝ) / p ≤ lazyRademacherMaxProb μ v) :
    ∃ T : Finset ι,
      (T.card : ℝ) ≤ (2 / μ) * Real.log (lazyRademacherMaxProb μ v)⁻¹ ∧
      ((Finset.univ.filter fun i : ι ↦
          v i ∉ lazyRademacherNeighborhood μ (fun j : T ↦ v j)).card : ℝ) ≤
        (2 / μ) * Real.log (lazyRademacherMaxProb μ v)⁻¹ ∧
      ((lazyRademacherNeighborhood μ (fun j : T ↦ v j)).card : ℝ) ≤
        256 / lazyRademacherMaxProb μ v := by
  classical
  rcases hμ with ⟨hμ0, hμ1⟩
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr (Fact.out : Nat.Prime p).pos
  set ρ : ℝ := lazyRademacherMaxProb μ v
  have hρ_pos : 0 < ρ := lt_of_lt_of_le (by positivity) hρ_ge
  set D : ℝ := (2 / μ) * Real.log ρ⁻¹
  let badSet : Finset ι → Finset ι := fun T ↦
    Finset.univ.filter fun i : ι ↦ v i ∉ lazyRademacherNeighborhood μ (fun j : T ↦ v j)
  let step : Finset ι → Finset ι := fun T ↦
    if h : (badSet T \ T).Nonempty then insert h.choose T else T
  let seq : ℕ → Finset ι := fun t ↦ Nat.rec (motive := fun _ ↦ Finset ι) ∅ (fun _ T ↦ step T) t
  have hseq_zero : seq 0 = ∅ := rfl
  have hstep_card : ∀ S : Finset ι, (step S).card ≤ S.card + 1 := fun S ↦ by
    dsimp [step]; split_ifs
    · exact Finset.card_insert_le _ _
    · exact Nat.le_succ _
  have hseq_props : ∀ t : ℕ, (seq t).card ≤ t ∧
      ((∃ s ≤ t, (badSet (seq s) \ seq s) = ∅) ∨
        lazyRademacherProb μ (fun j : seq t ↦ v j) 0 ≤ Real.exp (-(μ / 2) * (t : ℝ))) := by
    intro t
    induction t with
    | zero =>
      rw [hseq_zero]
      refine ⟨by simp, Or.inr ?_⟩
      simp only [Nat.cast_zero, mul_zero, Real.exp_zero]
      exact (lazyRademacherProb_zero_empty μ _).le
    | succ t ih =>
      rcases ih with ⟨hcard, hdone | hprob⟩
      · have hseq_succ : seq (t + 1) = step (seq t) := rfl
        rw [hseq_succ]
        rcases hdone with ⟨s, hst, hs⟩
        exact ⟨(hstep_card (seq t)).trans (Nat.succ_le_succ hcard),
          Or.inl ⟨s, hst.trans (Nat.le_succ t), hs⟩⟩
      · by_cases hne : (badSet (seq t) \ seq t).Nonempty
        · have hmem := hne.choose_spec
          rw [Finset.mem_sdiff, Finset.mem_filter] at hmem
          have hseq_succ : seq (t + 1) = insert hne.choose (seq t) := by simp [seq, step, hne]
          refine ⟨by
            rw [hseq_succ, Finset.card_insert_of_notMem hmem.2]
            exact Nat.succ_le_succ hcard, Or.inr ?_⟩
          rw [hseq_succ]
          refine (lazyRademacherProb_insert_le_of_notMem_neighborhood hμ0 (by linarith) v
            (seq t) hmem.2 hmem.1.2).trans ?_
          calc Real.exp (-μ / 2) * lazyRademacherProb μ (fun j : seq t ↦ v j) 0
              ≤ Real.exp (-μ / 2) * Real.exp (-(μ / 2) * (t : ℝ)) := by gcongr
            _ = Real.exp (-(μ / 2) * ((t + 1 : ℕ) : ℝ)) := by
                rw [← Real.exp_add]; congr 1; push_cast; ring
        · rw [Finset.not_nonempty_iff_eq_empty] at hne
          have hseq_succ : seq (t + 1) = seq t := by simp [seq, step, hne]
          rw [hseq_succ]
          exact ⟨hcard.trans (Nat.le_succ t), Or.inl ⟨t, Nat.le_succ t, hne⟩⟩
  have hρ_le_one : ρ ≤ 1 := by
    calc ρ = lazyRademacherProb μ v 0 := lazyRademacherMaxProb_eq_zero (by linarith) v
      _ ≤ ∑ x : ZMod p, lazyRademacherProb μ v x :=
          Finset.single_le_sum (fun x _ ↦ lazyRademacherProb_nonneg hμ0.le (by linarith) v x)
            (Finset.mem_univ (0 : ZMod p))
      _ = 1 := sum_lazyRademacherProb_eq_one μ v
  have hD_nonneg : 0 ≤ D :=
    mul_nonneg (by positivity) (Real.log_nonneg ((one_le_inv₀ hρ_pos).mpr hρ_le_one))
  set m : ℕ := Nat.floor D
  have hm_le : (m : ℝ) ≤ D := Nat.floor_le hD_nonneg
  have hm_lt : D < ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.lt_floor_add_one D
  have hexists_s : ∃ s ≤ m, (badSet (seq s) \ seq s) = ∅ := by
    rcases (hseq_props m).2 with hdone | hprob_m
    · exact hdone
    · by_cases hne : (badSet (seq m) \ seq m).Nonempty
      · exfalso
        have hmem := hne.choose_spec
        rw [Finset.mem_sdiff, Finset.mem_filter] at hmem
        have hseq_succ : seq (m + 1) = insert hne.choose (seq m) := by simp [seq, step, hne]
        have hprob_succ : lazyRademacherProb μ (fun j : seq (m + 1) ↦ v j) 0 ≤
            Real.exp (-(μ / 2) * ((m + 1 : ℕ) : ℝ)) := by
          rw [hseq_succ]
          refine (lazyRademacherProb_insert_le_of_notMem_neighborhood hμ0 (by linarith) v
            (seq m) hmem.2 hmem.1.2).trans ?_
          calc Real.exp (-μ / 2) * lazyRademacherProb μ (fun j : seq m ↦ v j) 0
              ≤ Real.exp (-μ / 2) * Real.exp (-(μ / 2) * (m : ℝ)) := by gcongr
            _ = Real.exp (-(μ / 2) * ((m + 1 : ℕ) : ℝ)) := by
                rw [← Real.exp_add]; congr 1; push_cast; ring
        have hρ_le_prob :=
          lazyRademacherMaxProb_le_restrict_zero hμ0.le (by linarith) v (seq (m + 1))
        have hexp_lt : Real.exp (-(μ / 2) * ((m + 1 : ℕ) : ℝ)) < ρ := by
          have h1 : -(μ / 2) * ((m + 1 : ℕ) : ℝ) < -(μ / 2) * D := by nlinarith
          have h2 : -(μ / 2) * D = Real.log ρ := by simp only [D, Real.log_inv]; field_simp
          exact (Real.exp_lt_exp.mpr (by linarith)).trans_eq (Real.exp_log hρ_pos)
        linarith
      · rw [Finset.not_nonempty_iff_eq_empty] at hne; exact ⟨m, le_rfl, hne⟩
  rcases hexists_s with ⟨s, hs_m, hs_empty⟩
  refine ⟨seq s, ?_, ?_, ?_⟩
  · have : ((seq s).card : ℝ) ≤ (s : ℝ) := Nat.cast_le.mpr (hseq_props s).1
    have : (s : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hs_m
    linarith
  · have hsub : badSet (seq s) ⊆ seq s :=
      (Finset.sdiff_eq_empty_iff_subset (s := badSet (seq s)) (t := seq s)).mp hs_empty
    have : ((badSet (seq s)).card : ℝ) ≤ ((seq s).card : ℝ) :=
      Nat.cast_le.mpr (Finset.card_le_card hsub)
    have : ((seq s).card : ℝ) ≤ (s : ℝ) := Nat.cast_le.mpr (hseq_props s).1
    have : (s : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hs_m
    linarith
  · set w := fun j : seq s ↦ v j
    have hw0 := lazyRademacherMaxProb_le_restrict_zero hμ0.le (by linarith) v (seq s)
    have hsum_nbhd : ((lazyRademacherNeighborhood μ w).card : ℝ) * ((1 / 2 : ℝ) * ρ) ≤ 1 := by
      calc ((lazyRademacherNeighborhood μ w).card : ℝ) * ((1 / 2 : ℝ) * ρ)
          ≤ ∑ _x ∈ lazyRademacherNeighborhood μ w, ((1 / 2 : ℝ) * lazyRademacherProb μ w 0) := by
            rw [Finset.sum_const, nsmul_eq_mul]; gcongr
        _ ≤ ∑ x ∈ lazyRademacherNeighborhood μ w, lazyRademacherProb μ w x :=
            Finset.sum_le_sum fun x hx ↦ (mem_lazyRademacherNeighborhood_iff μ w x).mp hx
        _ ≤ ∑ x : ZMod p, lazyRademacherProb μ w x :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
              fun x _ _ ↦ lazyRademacherProb_nonneg hμ0.le (by linarith) w x
        _ = 1 := sum_lazyRademacherProb_eq_one μ w
    have hnbhd_le : ((lazyRademacherNeighborhood μ w).card : ℝ) ≤ 2 / ρ := by
      rw [le_div_iff₀ hρ_pos]; linarith
    exact hnbhd_le.trans (div_le_div_of_nonneg_right (by norm_num) hρ_pos.le)

/-! ### 2. Fourier Parameter Comparison via Sublevel-Set Doubling -/

private noncomputable def sinSqEnergy {p d : ℕ} (v : Fin d → ZMod p) (η : ZMod p) : ℝ :=
  ∑ i : Fin d, (Real.sin (Real.pi * ((v i * η).val : ℝ) / p)) ^ 2

private lemma sinSqEnergy_nonneg {p d : ℕ} (v : Fin d → ZMod p) (η : ZMod p) :
    0 ≤ sinSqEnergy v η :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

private lemma sinSqEnergy_le_card_nonzero {p d : ℕ} (v : Fin d → ZMod p) (η : ZMod p) :
    sinSqEnergy v η ≤ ((Finset.univ.filter fun i : Fin d ↦ v i ≠ 0).card : ℝ) := by
  rw [sinSqEnergy, ← Finset.sum_filter_of_ne (p := fun i : Fin d ↦ v i ≠ 0)]
  · calc ∑ i ∈ Finset.univ.filter fun i : Fin d ↦ v i ≠ 0,
            (Real.sin (Real.pi * ((v i * η).val : ℝ) / p)) ^ 2
        ≤ ∑ _i ∈ Finset.univ.filter fun i : Fin d ↦ v i ≠ 0, (1 : ℝ) :=
          Finset.sum_le_sum fun _ _ ↦ Real.sin_sq_le_one _
      _ = ((Finset.univ.filter fun i : Fin d ↦ v i ≠ 0).card : ℝ) := by simp
  · intro i _ hne hvi; simp [hvi] at hne

private lemma sinSqEnergy_add_le {p d : ℕ} [Fact (Nat.Prime p)] (v : Fin d → ZMod p)
    (η₁ η₂ : ZMod p) :
    sinSqEnergy v (η₁ + η₂) ≤ 2 * sinSqEnergy v η₁ + 2 * sinSqEnergy v η₂ := by
  have hprime : Nat.Prime p := Fact.out
  have hp0 : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hprime.ne_zero
  simp only [sinSqEnergy, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  set a : ZMod p := v i * η₁
  set b : ZMod p := v i * η₂
  have hab : v i * (η₁ + η₂) = a + b := mul_add _ _ _
  rw [hab]
  have hmod : (((a + b).val : ℤ) : ZMod p) = ((a.val : ℤ) + (b.val : ℤ) : ZMod p) := by simp
  obtain ⟨k, hk⟩ : (p : ℤ) ∣ ((a + b).val : ℤ) - ((a.val : ℤ) + (b.val : ℤ)) := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, Int.cast_add, hmod, sub_self]
  have hangle : Real.pi * ((a + b).val : ℝ) / p =
      (Real.pi * (a.val : ℝ) / p + Real.pi * (b.val : ℝ) / p) + (k : ℝ) * Real.pi := by
    have hkR : ((a + b).val : ℝ) = (a.val : ℝ) + (b.val : ℝ) + (p : ℝ) * (k : ℝ) := by
      exact_mod_cast eq_add_of_sub_eq' hk
    field_simp; linarith
  have hsin_abs : |Real.sin (Real.pi * ((a + b).val : ℝ) / p)| ≤
      |Real.sin (Real.pi * (a.val : ℝ) / p)| + |Real.sin (Real.pi * (b.val : ℝ) / p)| := by
    rw [hangle]
    have habs_int :
        |Real.sin ((Real.pi * (a.val : ℝ) / p + Real.pi * (b.val : ℝ) / p) + (k : ℝ) * Real.pi)| =
          |Real.sin (Real.pi * (a.val : ℝ) / p + Real.pi * (b.val : ℝ) / p)| := by
      rcases Int.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
      · rw [show ((m + m : ℤ) : ℝ) * Real.pi = (m : ℝ) * (2 * Real.pi) by push_cast; ring,
          Real.sin_add_int_mul_two_pi]
      · rw [show ((2 * m + 1 : ℤ) : ℝ) * Real.pi = (m : ℝ) * (2 * Real.pi) + Real.pi by
          push_cast; ring, ← add_assoc, Real.sin_add_pi, abs_neg, Real.sin_add_int_mul_two_pi]
    rw [habs_int, Real.sin_add]
    calc |Real.sin (Real.pi * (a.val : ℝ) / p) * Real.cos (Real.pi * (b.val : ℝ) / p) +
            Real.cos (Real.pi * (a.val : ℝ) / p) * Real.sin (Real.pi * (b.val : ℝ) / p)|
        ≤ |Real.sin (Real.pi * (a.val : ℝ) / p)| * |Real.cos (Real.pi * (b.val : ℝ) / p)| +
            |Real.cos (Real.pi * (a.val : ℝ) / p)| * |Real.sin (Real.pi * (b.val : ℝ) / p)| := by
          rw [← abs_mul, ← abs_mul]; exact abs_add_le _ _
      _ ≤ |Real.sin (Real.pi * (a.val : ℝ) / p)| * 1 +
            1 * |Real.sin (Real.pi * (b.val : ℝ) / p)| := by
          gcongr
          · exact Real.abs_cos_le_one _
          · exact Real.abs_cos_le_one _
      _ = |Real.sin (Real.pi * (a.val : ℝ) / p)| + |Real.sin (Real.pi * (b.val : ℝ) / p)| := by ring
  have hsq1 : (Real.sin (Real.pi * ((a + b).val : ℝ) / p)) ^ 2 ≤
      (|Real.sin (Real.pi * (a.val : ℝ) / p)| + |Real.sin (Real.pi * (b.val : ℝ) / p)|) ^ 2 := by
    rw [← sq_abs (Real.sin (Real.pi * ((a + b).val : ℝ) / p))]
    exact pow_le_pow_left₀ (abs_nonneg _) hsin_abs 2
  nlinarith [sq_abs (Real.sin (Real.pi * (a.val : ℝ) / p)),
    sq_abs (Real.sin (Real.pi * (b.val : ℝ) / p)),
    sq_nonneg (|Real.sin (Real.pi * (a.val : ℝ) / p)| - |Real.sin (Real.pi * (b.val : ℝ) / p)|)]

private lemma sum_zmod_cos_two_pi_eq_zero {p : ℕ} [Fact (Nat.Prime p)] :
    ∑ u : ZMod p, Real.cos (2 * Real.pi * (u.val : ℝ) / p) = 0 := by
  have hprime : Nat.Prime p := Fact.out
  let ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / (p : ℂ))
  have hζ_pow : ζ ^ p = 1 := by
    have hqC : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hprime.ne_zero
    rw [← Complex.exp_nat_mul,
      show (p : ℂ) * (2 * Real.pi * Complex.I / (p : ℂ)) = 2 * Real.pi * Complex.I by field_simp]
    exact Complex.exp_two_pi_mul_I
  have hζ_ne : ζ ≠ 1 := by
    intro h; rw [Complex.exp_eq_one_iff] at h; rcases h with ⟨k, hk⟩
    have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hprime.pos
    have hpi : (0 : ℝ) < 2 * Real.pi := by positivity
    rw [show 2 * Real.pi * Complex.I / (p : ℂ) = ((2 * Real.pi / p : ℝ) : ℂ) * Complex.I by
        push_cast; ring,
      show (k : ℂ) * (2 * Real.pi * Complex.I) = (((k : ℝ) * (2 * Real.pi) : ℝ) : ℂ) * Complex.I by
        push_cast; ring] at hk
    have him := congr_arg Complex.im hk
    simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      mul_one, zero_mul, add_zero] at him
    have h1 : (1 : ℝ) / p = k := mul_right_cancel₀ hpi.ne' (by rw [← him]; ring)
    have hk_lt : k < 1 :=
      by exact_mod_cast h1.symm.trans_lt ((div_lt_one hp_pos).mpr (by exact_mod_cast hprime.one_lt))
    have hk_pos : (0 : ℤ) < k := by exact_mod_cast h1.symm.trans_gt (div_pos zero_lt_one hp_pos)
    omega
  have hsum_c : ∑ u : ZMod p, ζ ^ u.val = 0 := by
    have hrange : ∑ u : ZMod p, ζ ^ u.val = ∑ k ∈ Finset.range p, ζ ^ k :=
      Finset.sum_bij (fun u _ ↦ u.val) (fun u _ ↦ Finset.mem_range.mpr (ZMod.val_lt u))
        (fun _ _ _ _ h ↦ ZMod.val_injective p h)
        (fun k hk ↦ ⟨(k : ZMod p), Finset.mem_univ _,
          ZMod.val_natCast_of_lt (Finset.mem_range.mp hk)⟩)
        (fun _ _ ↦ rfl)
    rw [hrange, geom_sum_eq hζ_ne, hζ_pow, sub_self, zero_div]
  have hre := congr_arg Complex.re hsum_c
  rw [Complex.re_sum, Complex.zero_re] at hre
  refine Eq.trans ?_ hre
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [← Complex.exp_nat_mul, show (u.val : ℂ) * (2 * Real.pi * Complex.I / (p : ℂ)) =
    (((2 * Real.pi * (u.val : ℝ) / p : ℝ) : ℂ)) * Complex.I by push_cast; ring,
    Complex.exp_ofReal_mul_I_re]

private lemma sum_sinSqEnergy_eq {p d : ℕ} [Fact (Nat.Prime p)] (v : Fin d → ZMod p) :
    ∑ η : ZMod p, sinSqEnergy v η =
      (p : ℝ) * ((Finset.univ.filter fun i : Fin d ↦ v i ≠ 0).card : ℝ) / 2 := by
  simp only [sinSqEnergy]
  rw [Finset.sum_comm]
  have hcoord : ∀ i : Fin d,
      ∑ η : ZMod p, (Real.sin (Real.pi * ((v i * η).val : ℝ) / p)) ^ 2 =
        if v i ≠ 0 then (p : ℝ) / 2 else 0 := by
    intro i
    split_ifs with hvi
    · have hbij : ∑ η : ZMod p, (Real.sin (Real.pi * ((v i * η).val : ℝ) / p)) ^ 2 =
          ∑ u : ZMod p, (Real.sin (Real.pi * (u.val : ℝ) / p)) ^ 2 :=
        Fintype.sum_equiv (Equiv.mulLeft₀ (v i) hvi) _ _ (fun _ ↦ rfl)
      rw [hbij]
      have hsin_cos : ∀ u : ZMod p, (Real.sin (Real.pi * (u.val : ℝ) / p)) ^ 2 =
          (1 - Real.cos (2 * Real.pi * (u.val : ℝ) / p)) / 2 := fun u ↦ by
        rw [show 2 * Real.pi * (u.val : ℝ) / p = 2 * (Real.pi * (u.val : ℝ) / p) by ring,
          Real.cos_two_mul', Real.sin_sq]; ring
      have hcos_sum :
          ∑ u : ZMod p, (1 - Real.cos (2 * Real.pi * (u.val : ℝ) / p)) = (p : ℝ) := by
        rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul,
          mul_one, sum_zmod_cos_two_pi_eq_zero, sub_zero]
      simp_rw [hsin_cos, div_eq_mul_inv, ← Finset.sum_mul, ← div_eq_mul_inv, hcos_sum]
    · push Not at hvi; rw [hvi]; simp [ZMod.val_zero]
  simp_rw [hcoord]
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  ring

private noncomputable def energySublevel {p d : ℕ} [NeZero p] (v : Fin d → ZMod p) (r : ℝ) :
    Finset (ZMod p) :=
  Finset.univ.filter fun η : ZMod p ↦ sinSqEnergy v η ≤ r

private lemma two_pow_nsmul_energySublevel_subset {p d : ℕ} [Fact (Nat.Prime p)]
    (v : Fin d → ZMod p) (r : ℝ) (k : ℕ) :
    (2 ^ k) • energySublevel v r ⊆ energySublevel v ((4 : ℝ) ^ k * r) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, mul_nsmul, two_nsmul, pow_succ', mul_assoc]
    intro η hη
    rcases Finset.mem_add.mp (Finset.add_subset_add ih ih hη) with ⟨a, ha, b, hb, rfl⟩
    dsimp only [energySublevel] at ha hb ⊢
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb ⊢
    linarith [sinSqEnergy_add_le v a b]

private lemma two_pow_card_sub_one_add_one_le_nsmul {p : ℕ} [Fact (Nat.Prime p)]
    {A : Finset (ZMod p)} (hA : A.Nonempty) (k : ℕ) :
    min p (2 ^ k * (A.card - 1) + 1) ≤ ((2 ^ k) • A).card := by
  have hp : Nat.Prime p := Fact.out
  induction k with
  | zero =>
    simp only [pow_zero, one_nsmul, one_mul]
    rw [Nat.sub_add_cancel (Finset.Nonempty.card_pos hA)]; exact min_le_right _ _
  | succ k ih =>
    rw [pow_succ, mul_nsmul, two_nsmul]
    have hne2k : ((2 ^ k) • A).Nonempty := hA.nsmul
    have hcd := ZMod.cauchy_davenport hp hne2k hne2k
    have h1 : 1 ≤ A.card := Finset.Nonempty.card_pos hA
    set m₀ : ℕ := 2 ^ k * (A.card - 1) + 1
    have h2 : 1 ≤ m₀ := by dsimp [m₀]; omega
    have hmul_eq : 2 ^ k * 2 * (A.card - 1) + 1 = 2 * m₀ - 1 := by
      dsimp [m₀]
      rw [show 2 * (2 ^ k * (A.card - 1) + 1) = (2 ^ k * 2 * (A.card - 1) + 1) + 1 by ring,
        Nat.add_sub_cancel]
    rw [hmul_eq]
    calc min p (2 * m₀ - 1)
        ≤ min p (min p m₀ + min p m₀ - 1) := by
          refine le_min (min_le_left _ _) ?_
          rcases le_total p m₀ with hle | hge
          · rw [min_eq_left hle]
            exact (min_le_left _ _).trans (by have := hp.pos; omega)
          · rw [min_eq_right hge]; exact (min_le_right _ _).trans (by omega)
      _ ≤ min p (((2 ^ k) • A).card + ((2 ^ k) • A).card - 1) := by gcongr
      _ ≤ ((2 ^ k) • A + (2 ^ k) • A).card := hcd

private lemma card_energySublevel_quarter_le {p d : ℕ} [Fact (Nat.Prime p)]
    (v : Fin d → ZMod p)
    (hn₀ : (Finset.univ.filter fun i : Fin d ↦ v i ≠ 0).Nonempty) :
    ((energySublevel v ((1 / 4 : ℝ) *
        ((Finset.univ.filter fun i : Fin d ↦ v i ≠ 0).card : ℝ))).card : ℝ) ≤
      (2 / 3 : ℝ) * (p : ℝ) := by
  set n₀ : ℝ := ((Finset.univ.filter fun i : Fin d ↦ v i ≠ 0).card : ℝ)
  have hn0_pos : 0 < n₀ := Nat.cast_pos.mpr (Finset.Nonempty.card_pos hn₀)
  set T := energySublevel v ((1 / 4 : ℝ) * n₀)
  have hsum_split : ∑ η : ZMod p, sinSqEnergy v η =
      ∑ η ∈ T, sinSqEnergy v η + ∑ η ∈ Finset.univ \ T, sinSqEnergy v η := by
    rw [← Finset.sum_union Finset.disjoint_sdiff,
      Finset.union_sdiff_of_subset (Finset.subset_univ T)]
  have hpart1 : ∑ η ∈ T, sinSqEnergy v η ≤ ((1 / 4 : ℝ) * n₀) * (T.card : ℝ) := by
    calc ∑ η ∈ T, sinSqEnergy v η ≤ ∑ _η ∈ T, ((1 / 4 : ℝ) * n₀) :=
          Finset.sum_le_sum fun η hη ↦ (Finset.mem_filter.mp hη).2
      _ = ((1 / 4 : ℝ) * n₀) * (T.card : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
  have hpart2 : ∑ η ∈ Finset.univ \ T, sinSqEnergy v η ≤ n₀ * ((p : ℝ) - (T.card : ℝ)) := by
    have hcard_sdiff : ((Finset.univ \ T).card : ℝ) = (p : ℝ) - (T.card : ℝ) := by
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.subset_univ T),
        Finset.card_univ, ZMod.card,
        Nat.cast_sub (by simpa [ZMod.card] using Finset.card_le_univ T)]
    calc ∑ η ∈ Finset.univ \ T, sinSqEnergy v η ≤ ∑ _η ∈ Finset.univ \ T, n₀ :=
          Finset.sum_le_sum fun η _ ↦ sinSqEnergy_le_card_nonzero v η
      _ = n₀ * ((Finset.univ \ T).card : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
      _ = n₀ * ((p : ℝ) - (T.card : ℝ)) := by rw [hcard_sdiff]
  have htot := sum_sinSqEnergy_eq v
  change ∑ η : ZMod p, sinSqEnergy v η = (p : ℝ) * n₀ / 2 at htot
  have hineq : (p : ℝ) * n₀ / 2 ≤
      ((1 / 4 : ℝ) * n₀) * (T.card : ℝ) + n₀ * ((p : ℝ) - (T.card : ℝ)) := by linarith
  have hcancel : (3 / 4 : ℝ) * (T.card : ℝ) ≤ (1 / 2 : ℝ) * (p : ℝ) := by nlinarith
  linarith

private lemma exp_neg_two_mul_le_one_sub' {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1 / 2) :
    Real.exp (-2 * t) ≤ 1 - t := by
  have h1t : 0 < 1 - t := by linarith
  rw [show -2 * t = -(2 * t) by ring, Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) h1t]
  have hsum := Real.sum_le_exp_of_nonneg (show 0 ≤ 2 * t by linarith) 3
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial_zero, Nat.factorial_one,
    Nat.cast_one, pow_zero, pow_one, div_one, zero_add] at hsum
  have hfact2 : ((2 : ℕ).factorial : ℝ) = 2 := by norm_num
  rw [hfact2] at hsum
  have hpoly : (1 - t)⁻¹ ≤ 1 + 2 * t + (2 * t) ^ 2 / 2 := by
    rw [inv_le_iff_one_le_mul₀ h1t]; nlinarith [sq_nonneg t]
  exact hpoly.trans hsum

private lemma abs_one_sub_two_mul_sin_sq_le {μ : ℝ} (hμ0 : 0 ≤ μ) (hμ1 : μ ≤ 1) (θ : ℝ) :
    |1 - 2 * μ * (Real.sin θ) ^ 2| ≤ Real.exp (-μ ^ 2 * (Real.sin (2 * θ)) ^ 2 / 2) := by
  have hsq : |1 - 2 * μ * (Real.sin θ) ^ 2| ^ 2 ≤
      (Real.exp (-μ ^ 2 * (Real.sin (2 * θ)) ^ 2 / 2)) ^ 2 := by
    rw [sq_abs, ← Real.exp_nat_mul,
      show (2 : ℕ) * (-μ ^ 2 * (Real.sin (2 * θ)) ^ 2 / 2) =
        -μ ^ 2 * (Real.sin (2 * θ)) ^ 2 by push_cast; ring]
    have hsin2 : (Real.sin (2 * θ)) ^ 2 = 4 * (Real.sin θ) ^ 2 * (1 - (Real.sin θ) ^ 2) := by
      rw [Real.sin_two_mul, mul_pow, mul_pow, Real.cos_sq']; ring
    have hgap : (1 - 2 * μ * (Real.sin θ) ^ 2) ^ 2 ≤ 1 - μ ^ 2 * (Real.sin (2 * θ)) ^ 2 := by
      rw [hsin2]
      have hnonneg : 0 ≤ 4 * μ * (1 - μ) * (Real.sin θ) ^ 2 := by
        have := sq_nonneg (Real.sin θ); positivity
      nlinarith
    linarith [Real.add_one_le_exp (-μ ^ 2 * (Real.sin (2 * θ)) ^ 2)]
  exact (abs_le_of_sq_le_sq' hsq (Real.exp_pos _).le).2

private lemma lazyRademacherProb_le_gaussian_sum {p d : ℕ} [Fact (Nat.Prime p)]
    (hq_odd : p ≠ 2) {μ : ℝ} (hμ0 : 0 ≤ μ) (hμ1 : μ ≤ 1) (v : Fin d → ZMod p) (x : ZMod p) :
    lazyRademacherProb μ v x ≤
      (1 / (p : ℝ)) * ∑ η : ZMod p, Real.exp (-μ ^ 2 * sinSqEnergy v η / 2) := by
  have hprime : Nat.Prime p := Fact.out
  have hp0 : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hprime.ne_zero
  have h2_ne : (2 : ZMod p) ≠ 0 := by
    intro h; rw [← Nat.cast_two, ZMod.natCast_eq_zero_iff] at h
    exact hq_odd (by have := Nat.le_of_dvd zero_lt_two h; have := hprime.two_le; omega)
  rw [lazyRademacherProb_fourier μ v x]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have hprod_exp : ∀ η : ZMod p,
      ∏ i : Fin d, Real.exp (-μ ^ 2 * (Real.sin (Real.pi * ((v i * η).val : ℝ) / p)) ^ 2 / 2) =
        Real.exp (-μ ^ 2 * sinSqEnergy v η / 2) := fun η ↦ by
    rw [← Real.exp_sum]; congr 1
    simp only [sinSqEnergy, Finset.mul_sum, Finset.sum_neg_distrib, neg_mul, div_eq_mul_inv,
      ← Finset.sum_mul]
  simp_rw [← hprod_exp]
  calc ∑ ξ : ZMod p, Real.cos (2 * Real.pi * ((x * ξ).val : ℝ) / p) *
          ∏ i : Fin d, (1 - 2 * μ * (Real.sin (Real.pi * ((v i * ξ).val : ℝ) / p)) ^ 2)
      ≤ ∑ ξ : ZMod p, ∏ i : Fin d,
          Real.exp (-μ ^ 2 * (Real.sin (Real.pi * ((v i * (2 * ξ)).val : ℝ) / p)) ^ 2 / 2) := by
        refine Finset.sum_le_sum fun ξ _ ↦ ?_
        have h1 : Real.cos (2 * Real.pi * ((x * ξ).val : ℝ) / p) *
            ∏ i : Fin d, (1 - 2 * μ * (Real.sin (Real.pi * ((v i * ξ).val : ℝ) / p)) ^ 2) ≤
            ∏ i : Fin d, |1 - 2 * μ * (Real.sin (Real.pi * ((v i * ξ).val : ℝ) / p)) ^ 2| := by
          rw [← Finset.abs_prod]
          calc Real.cos (2 * Real.pi * ((x * ξ).val : ℝ) / p) *
                ∏ i : Fin d, (1 - 2 * μ * (Real.sin (Real.pi * ((v i * ξ).val : ℝ) / p)) ^ 2)
              ≤ |Real.cos (2 * Real.pi * ((x * ξ).val : ℝ) / p)| *
                  |∏ i : Fin d,
                    (1 - 2 * μ * (Real.sin (Real.pi * ((v i * ξ).val : ℝ) / p)) ^ 2)| := by
                rw [← abs_mul]; exact le_abs_self _
            _ ≤ |∏ i : Fin d,
                  (1 - 2 * μ * (Real.sin (Real.pi * ((v i * ξ).val : ℝ) / p)) ^ 2)| := by
                have := Real.abs_cos_le_one (2 * Real.pi * ((x * ξ).val : ℝ) / p)
                nlinarith [abs_nonneg (∏ i : Fin d,
                  (1 - 2 * μ * (Real.sin (Real.pi * ((v i * ξ).val : ℝ) / p)) ^ 2))]
        refine h1.trans ?_
        gcongr with i _
        set a : ZMod p := v i * ξ
        have hmod : (((2 * a).val : ℤ) : ZMod p) = ((2 * (a.val : ℤ) : ℤ) : ZMod p) := by simp
        obtain ⟨k, hk⟩ : (p : ℤ) ∣ ((2 * a).val : ℤ) - 2 * (a.val : ℤ) := by
          rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, hmod, sub_self]
        have hangle : Real.pi * ((2 * a).val : ℝ) / p =
            2 * (Real.pi * (a.val : ℝ) / p) + (k : ℝ) * Real.pi := by
          have hkR : ((2 * a).val : ℝ) = 2 * (a.val : ℝ) + (p : ℝ) * (k : ℝ) := by
            exact_mod_cast eq_add_of_sub_eq' hk
          field_simp; linarith
        have hsin_eq : (Real.sin (2 * (Real.pi * (a.val : ℝ) / p))) ^ 2 =
            (Real.sin (Real.pi * ((v i * (2 * ξ)).val : ℝ) / p)) ^ 2 := by
          rw [show v i * (2 * ξ) = 2 * a by dsimp [a]; ring, hangle]
          rcases Int.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
          · rw [show ((m + m : ℤ) : ℝ) * Real.pi = (m : ℝ) * (2 * Real.pi) by push_cast; ring,
              Real.sin_add_int_mul_two_pi]
          · rw [show ((2 * m + 1 : ℤ) : ℝ) * Real.pi = (m : ℝ) * (2 * Real.pi) + Real.pi by
              push_cast; ring, ← add_assoc, Real.sin_add_pi, Real.sin_add_int_mul_two_pi, neg_sq]
        rw [← hsin_eq]
        exact abs_one_sub_two_mul_sin_sq_le hμ0 hμ1 (Real.pi * (a.val : ℝ) / p)
    _ = ∑ η : ZMod p, ∏ i : Fin d,
          Real.exp (-μ ^ 2 * (Real.sin (Real.pi * ((v i * η).val : ℝ) / p)) ^ 2 / 2) :=
        Fintype.sum_equiv (Equiv.mulLeft₀ (2 : ZMod p) h2_ne) _ _ (fun _ ↦ rfl)

private lemma lazyRademacherMaxProb_le_of_le_sq_div_eight {p d : ℕ} [Fact (Nat.Prime p)]
    (hq_odd : p ≠ 2) {μ ν : ℝ} (hμ0 : 0 < μ) (hμ1 : μ ≤ 1) (hν0 : 0 < ν)
    (hν_le : ν ≤ μ ^ 2 / 8) (v : Fin d → ZMod p) :
    lazyRademacherMaxProb μ v ≤ lazyRademacherMaxProb ν v := by
  have hν_quarter : ν ≤ 1 / 4 := by nlinarith
  rw [lazyRademacherMaxProb_def, lazyRademacherMaxProb_eq_zero (by linarith)]
  refine Finset.sup'_le _ _ fun x _ ↦ ?_
  refine (lazyRademacherProb_le_gaussian_sum hq_odd hμ0.le hμ1 v x).trans ?_
  rw [lazyRademacherProb_fourier ν v 0]
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr (Fact.out : Nat.Prime p).pos
  gcongr with η _
  rw [zero_mul, ZMod.val_zero, Nat.cast_zero, mul_zero, zero_div, Real.cos_zero, one_mul]
  have hprod_exp :
      Real.exp (-μ ^ 2 * sinSqEnergy v η / 2) =
        ∏ i : Fin d,
          Real.exp (-μ ^ 2 * (Real.sin (Real.pi * ((v i * η).val : ℝ) / p)) ^ 2 / 2) := by
    rw [← Real.exp_sum]; congr 1
    simp only [sinSqEnergy, Finset.mul_sum, Finset.sum_neg_distrib, neg_mul, div_eq_mul_inv,
      ← Finset.sum_mul]
  rw [hprod_exp]
  gcongr with i _
  set s : ℝ := (Real.sin (Real.pi * ((v i * η).val : ℝ) / p)) ^ 2
  have hs0 : 0 ≤ s := sq_nonneg _
  have hs1 : s ≤ 1 := Real.sin_sq_le_one _
  set t : ℝ := 2 * ν * s
  have ht0 : 0 ≤ t := by positivity
  have ht1 : t ≤ 1 / 2 := by nlinarith
  have h2t : 2 * t ≤ μ ^ 2 * s / 2 := by nlinarith
  calc Real.exp (-μ ^ 2 * s / 2)
      ≤ Real.exp (-2 * t) := Real.exp_le_exp.mpr (by linarith)
    _ ≤ 1 - t := exp_neg_two_mul_le_one_sub' ht0 ht1

private lemma nat_add_one_le_four_pow (j : ℕ) : (j + 1 : ℝ) ≤ (4 : ℝ) ^ j := by
  induction j with
  | zero => norm_num
  | succ j ih => rw [pow_succ']; push_cast at ih ⊢; nlinarith

private lemma geom_sum_shift_le_two {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1 / 2) (m : ℕ) :
    ∑ j ∈ Finset.range m, q ^ (j + 1) ≤ 2 * q := by
  have haux : ∀ t : ℕ, ∑ j ∈ Finset.range t, q ^ (j + 1) ≤ 2 * q * (1 - (1 / 2 : ℝ) ^ t) := by
    intro t
    induction t with
    | zero => simp
    | succ t ih =>
      rw [Finset.sum_range_succ, pow_succ']
      have hqt : q ^ t ≤ (1 / 2 : ℝ) ^ t := pow_le_pow_left₀ hq0 hq1 t
      have hmul : q * q ^ t ≤ q * (1 / 2 : ℝ) ^ t := mul_le_mul_of_nonneg_left hqt hq0
      have hhalf_eq : q * (1 / 2 : ℝ) ^ t =
          2 * q * ((1 / 2 : ℝ) ^ t - (1 / 2 : ℝ) ^ (t + 1)) := by rw [pow_succ']; ring
      linarith
  have hnonneg : 0 ≤ 2 * q * ((1 / 2 : ℝ) ^ m) := by positivity
  linarith [haux m]

private lemma lazyRademacherMaxProb_lower_bounds {d p : ℕ} [Fact (Nat.Prime p)]
    {ν : ℝ} (hν_pos : 0 < ν) (hν_le_quarter : ν ≤ 1 / 4) (v : Fin d → ZMod p) :
    (∀ B : ℝ,
      (((energySublevel v B).card : ℝ) / (p : ℝ)) ≤
        Real.exp (4 * ν * B) * lazyRademacherMaxProb ν v) ∧
    Real.exp (-4 * ν * ((Finset.univ.filter fun i : Fin d ↦ v i ≠ 0).card : ℝ)) ≤
      lazyRademacherMaxProb ν v := by
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr (Fact.out : Nat.Prime p).pos
  have hfactor_lb : ∀ (η : ZMod p) (B : ℝ), sinSqEnergy v η ≤ B →
      Real.exp (-4 * ν * B) ≤
        ∏ i : Fin d, (1 - 2 * ν * (Real.sin (Real.pi * ((v i * η).val : ℝ) / p)) ^ 2) := by
    intro η B hEB
    have hexp_prod : Real.exp (-4 * ν * sinSqEnergy v η) =
        ∏ i : Fin d, Real.exp (-2 * (2 * ν *
          (Real.sin (Real.pi * ((v i * η).val : ℝ) / p)) ^ 2)) := by
      rw [← Real.exp_sum]; congr 1
      simp only [sinSqEnergy, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    refine (Real.exp_le_exp.mpr (by nlinarith)).trans (hexp_prod.le.trans ?_)
    gcongr with i _
    have hsin0 : 0 ≤ (Real.sin (Real.pi * ((v i * η).val : ℝ) / p)) ^ 2 := sq_nonneg _
    have hsin1 : (Real.sin (Real.pi * ((v i * η).val : ℝ) / p)) ^ 2 ≤ 1 := Real.sin_sq_le_one _
    exact exp_neg_two_mul_le_one_sub' (by positivity) (by nlinarith)
  refine ⟨fun B ↦ ?_, ?_⟩
  · have hsum_ge : ∑ _η ∈ energySublevel v B, Real.exp (-4 * ν * B) ≤
        ∑ η : ZMod p, Real.cos (2 * Real.pi * ((0 * η).val : ℝ) / p) *
          ∏ i : Fin d, (1 - 2 * ν * (Real.sin (Real.pi * ((v i * η).val : ℝ) / p)) ^ 2) := by
      refine (Finset.sum_le_sum fun η hη ↦ ?_).trans
        (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun η _ _ ↦ ?_)
      · rw [zero_mul, ZMod.val_zero, Nat.cast_zero, mul_zero, zero_div, Real.cos_zero, one_mul]
        exact hfactor_lb η B (Finset.mem_filter.mp hη).2
      · rw [zero_mul, ZMod.val_zero, Nat.cast_zero, mul_zero, zero_div, Real.cos_zero, one_mul]
        refine Finset.prod_nonneg fun i _ ↦ ?_
        have hsin0 : 0 ≤ (Real.sin (Real.pi * ((v i * η).val : ℝ) / p)) ^ 2 := sq_nonneg _
        have hsin1 : (Real.sin (Real.pi * ((v i * η).val : ℝ) / p)) ^ 2 ≤ 1 := Real.sin_sq_le_one _
        nlinarith
    rw [Finset.sum_const, nsmul_eq_mul] at hsum_ge
    have hlb : Real.exp (-4 * ν * B) * (((energySublevel v B).card : ℝ) / (p : ℝ)) ≤
        lazyRademacherMaxProb ν v := by
      rw [lazyRademacherMaxProb_eq_zero (by linarith),
        lazyRademacherProb_fourier ν v 0]
      calc Real.exp (-4 * ν * B) * (((energySublevel v B).card : ℝ) / (p : ℝ))
          = (1 / (p : ℝ)) * (((energySublevel v B).card : ℝ) * Real.exp (-4 * ν * B)) := by ring
        _ ≤ (1 / (p : ℝ)) * ∑ η : ZMod p,
              Real.cos (2 * Real.pi * ((0 * η).val : ℝ) / p) *
                ∏ i : Fin d, (1 - 2 * ν * (Real.sin (Real.pi * ((v i * η).val : ℝ) / p)) ^ 2) := by
            gcongr
    rw [show -4 * ν * B = -(4 * ν * B) by ring, Real.exp_neg] at hlb
    calc ((energySublevel v B).card : ℝ) / (p : ℝ)
        = Real.exp (4 * ν * B) *
            ((Real.exp (4 * ν * B))⁻¹ * (((energySublevel v B).card : ℝ) / (p : ℝ))) := by
          rw [mul_inv_cancel_left₀ (Real.exp_ne_zero _)]
      _ ≤ Real.exp (4 * ν * B) * lazyRademacherMaxProb ν v := by gcongr
  · set n₀ : ℝ := ((Finset.univ.filter fun i : Fin d ↦ v i ≠ 0).card : ℝ)
    rw [lazyRademacherMaxProb_eq_zero (by linarith),
      lazyRademacherProb_fourier ν v 0]
    have hsum_ge : ∑ _η : ZMod p, Real.exp (-4 * ν * n₀) ≤
        ∑ η : ZMod p, Real.cos (2 * Real.pi * ((0 * η).val : ℝ) / p) *
          ∏ i : Fin d, (1 - 2 * ν * (Real.sin (Real.pi * ((v i * η).val : ℝ) / p)) ^ 2) := by
      refine Finset.sum_le_sum fun η _ ↦ ?_
      rw [zero_mul, ZMod.val_zero, Nat.cast_zero, mul_zero, zero_div, Real.cos_zero, one_mul]
      exact hfactor_lb η n₀ (sinSqEnergy_le_card_nonzero v η)
    rw [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul] at hsum_ge
    calc Real.exp (-4 * ν * n₀)
        = (1 / (p : ℝ)) * ((p : ℝ) * Real.exp (-4 * ν * n₀)) := by
          rw [one_div, inv_mul_cancel_left₀ hp_pos.ne']
      _ ≤ (1 / (p : ℝ)) * ∑ η : ZMod p,
            Real.cos (2 * Real.pi * ((0 * η).val : ℝ) / p) *
              ∏ i : Fin d, (1 - 2 * ν * (Real.sin (Real.pi * ((v i * η).val : ℝ) / p)) ^ 2) := by
          gcongr

private lemma dyadic_shells_bound {d p : ℕ} [Fact (Nat.Prime p)]
    {c κ r₁ ν : ℝ} (hκ_pos : 0 < κ) (hr₁_pos : 0 < r₁)
    (hexp_half : Real.exp (-r₁ / 4) ≤ 1 / 2) (hexp_c : Real.exp (-r₁ / 4) ≤ c / 8)
    (hν_pos : 0 < ν) (hν_256 : ν ≤ κ / 256)
    (v : Fin d → ZMod p) (hlazy_nonneg : 0 ≤ lazyRademacherMaxProb ν v)
    (hlazy_sub : ∀ B : ℝ,
      (((energySublevel v B).card : ℝ) / (p : ℝ)) ≤
        Real.exp (4 * ν * B) * lazyRademacherMaxProb ν v)
    (m : ℕ) :
    (1 / (p : ℝ)) *
        ∑ η ∈ energySublevel v ((4 : ℝ) ^ m * (r₁ / κ)) \ energySublevel v (r₁ / κ),
          Real.exp (-κ * sinSqEnergy v η / 2) ≤
      (c / 4) * lazyRademacherMaxProb ν v := by
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr (Fact.out : Nat.Prime p).pos
  let r₀ : ℝ := r₁ / κ
  let T : ℕ → Finset (ZMod p) := fun j ↦ energySublevel v ((4 : ℝ) ^ j * r₀)
  have hT_mono : ∀ {i j : ℕ}, i ≤ j → T i ⊆ T j := fun {i j} hij η hη ↦ by
    dsimp only [T, energySublevel] at hη ⊢
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hη ⊢
    have : (4 : ℝ) ^ i ≤ (4 : ℝ) ^ j := pow_le_pow_right₀ (by norm_num) hij
    have hr₀_pos : 0 < r₀ := div_pos hr₁_pos hκ_pos
    nlinarith
  have hshells_ind : ∀ s : ℕ,
      ∑ η ∈ T s \ T 0, Real.exp (-κ * sinSqEnergy v η / 2) ≤
        (p : ℝ) * lazyRademacherMaxProb ν v *
          ∑ j ∈ Finset.range s, Real.exp (-((4 : ℝ) ^ j * r₁) / 4) := by
    intro s
    induction s with
    | zero => simp
    | succ s ih =>
      have h0s : T 0 ⊆ T s := hT_mono (Nat.zero_le s)
      have hss : T s ⊆ T (s + 1) := hT_mono (Nat.le_succ s)
      have hunion : T (s + 1) \ T 0 = (T s \ T 0) ∪ (T (s + 1) \ T s) := by
        ext η; simp only [Finset.mem_sdiff, Finset.mem_union]
        exact ⟨fun ⟨h1, h0⟩ ↦ if hs : η ∈ T s then Or.inl ⟨hs, h0⟩ else Or.inr ⟨h1, hs⟩,
          fun h ↦ h.elim (fun ⟨hs, h0⟩ ↦ ⟨hss hs, h0⟩) (fun ⟨h1, hs⟩ ↦ ⟨h1, fun h0 ↦ hs (h0s h0)⟩)⟩
      have hdisj : Disjoint (T s \ T 0) (T (s + 1) \ T s) :=
        Finset.disjoint_left.mpr fun _ h1 h2 ↦ (Finset.mem_sdiff.mp h2).2 (Finset.mem_sdiff.mp h1).1
      rw [hunion, Finset.sum_union hdisj, Finset.sum_range_succ, mul_add]
      have hstep_le : ∑ η ∈ T (s + 1) \ T s, Real.exp (-κ * sinSqEnergy v η / 2) ≤
          ((T (s + 1)).card : ℝ) * Real.exp (-((4 : ℝ) ^ s * r₁) / 2) := by
        calc ∑ η ∈ T (s + 1) \ T s, Real.exp (-κ * sinSqEnergy v η / 2)
            ≤ ∑ _η ∈ T (s + 1) \ T s, Real.exp (-((4 : ℝ) ^ s * r₁) / 2) :=
              Finset.sum_le_sum fun η hη ↦ Real.exp_le_exp.mpr (by
                have hnot : ¬ sinSqEnergy v η ≤ (4 : ℝ) ^ s * r₀ := fun hle ↦
                  (Finset.mem_sdiff.mp hη).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hle⟩)
                have hκ : (4 : ℝ) ^ s * r₁ < κ * sinSqEnergy v η := by
                  have hlt : (4 : ℝ) ^ s * (r₁ / κ) < sinSqEnergy v η := lt_of_not_ge hnot
                  have hmul := mul_lt_mul_of_pos_left hlt hκ_pos
                  rwa [mul_left_comm, mul_div_cancel₀ _ hκ_pos.ne'] at hmul
                linarith)
          _ = ((T (s + 1) \ T s).card : ℝ) * Real.exp (-((4 : ℝ) ^ s * r₁) / 2) := by
              rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ ((T (s + 1)).card : ℝ) * Real.exp (-((4 : ℝ) ^ s * r₁) / 2) := by
              gcongr; exact Finset.sdiff_subset
      have hcard_s1 : ((T (s + 1)).card : ℝ) ≤
          (p : ℝ) * Real.exp (4 * ν * ((4 : ℝ) ^ (s + 1) * r₀)) * lazyRademacherMaxProb ν v := by
        have := (div_le_iff₀ hp_pos).mp (hlazy_sub ((4 : ℝ) ^ (s + 1) * r₀)); linarith
      have hexp_comb :
          Real.exp (4 * ν * ((4 : ℝ) ^ (s + 1) * r₀)) * Real.exp (-((4 : ℝ) ^ s * r₁) / 2) ≤
            Real.exp (-((4 : ℝ) ^ s * r₁) / 4) := by
        rw [← Real.exp_add]; apply Real.exp_le_exp.mpr
        have hpow4 : (4 : ℝ) ^ (s + 1) * r₀ = 4 * ((4 : ℝ) ^ s * r₁) / κ := by
          simp only [r₀, pow_succ']; ring
        have h16ν : 4 * ν * ((4 : ℝ) ^ (s + 1) * r₀) =
            (16 * ν / κ) * ((4 : ℝ) ^ s * r₁) := by
          rw [hpow4]; ring
        have hcoeff : 16 * ν / κ ≤ 1 / 4 := by
          rw [div_le_iff₀ hκ_pos]; linarith
        have hbound : (16 * ν / κ) * ((4 : ℝ) ^ s * r₁) ≤ (1 / 4 : ℝ) * ((4 : ℝ) ^ s * r₁) :=
          mul_le_mul_of_nonneg_right hcoeff (by positivity)
        linarith
      have hshell_step : ∑ η ∈ T (s + 1) \ T s, Real.exp (-κ * sinSqEnergy v η / 2) ≤
          (p : ℝ) * lazyRademacherMaxProb ν v * Real.exp (-((4 : ℝ) ^ s * r₁) / 4) := by
        calc ∑ η ∈ T (s + 1) \ T s, Real.exp (-κ * sinSqEnergy v η / 2)
            ≤ ((T (s + 1)).card : ℝ) * Real.exp (-((4 : ℝ) ^ s * r₁) / 2) := hstep_le
          _ ≤ ((p : ℝ) * Real.exp (4 * ν * ((4 : ℝ) ^ (s + 1) * r₀)) *
                lazyRademacherMaxProb ν v) * Real.exp (-((4 : ℝ) ^ s * r₁) / 2) := by gcongr
          _ = (p : ℝ) * lazyRademacherMaxProb ν v *
                (Real.exp (4 * ν * ((4 : ℝ) ^ (s + 1) * r₀)) *
                  Real.exp (-((4 : ℝ) ^ s * r₁) / 2)) := by ring
          _ ≤ (p : ℝ) * lazyRademacherMaxProb ν v * Real.exp (-((4 : ℝ) ^ s * r₁) / 4) := by
              gcongr
      linarith
  have hsum_q : ∑ j ∈ Finset.range m, Real.exp (-((4 : ℝ) ^ j * r₁) / 4) ≤ c / 4 := by
    calc ∑ j ∈ Finset.range m, Real.exp (-((4 : ℝ) ^ j * r₁) / 4)
        ≤ ∑ j ∈ Finset.range m, (Real.exp (-r₁ / 4)) ^ (j + 1) :=
          Finset.sum_le_sum fun j _ ↦ by
            rw [← Real.exp_nat_mul]; apply Real.exp_le_exp.mpr
            have := nat_add_one_le_four_pow j; push_cast; nlinarith
      _ ≤ 2 * Real.exp (-r₁ / 4) := geom_sum_shift_le_two (Real.exp_pos _).le hexp_half m
      _ ≤ 2 * (c / 8) := by gcongr
      _ = c / 4 := by ring
  have hT0_eq : T 0 = energySublevel v r₀ := by simp [T]
  rw [← hT0_eq]
  calc (1 / (p : ℝ)) * ∑ η ∈ T m \ T 0, Real.exp (-κ * sinSqEnergy v η / 2)
      ≤ (1 / (p : ℝ)) * ((p : ℝ) * lazyRademacherMaxProb ν v *
          ∑ j ∈ Finset.range m, Real.exp (-((4 : ℝ) ^ j * r₁) / 4)) :=
        mul_le_mul_of_nonneg_left (hshells_ind m) (by positivity)
    _ = lazyRademacherMaxProb ν v * ∑ j ∈ Finset.range m, Real.exp (-((4 : ℝ) ^ j * r₁) / 4) := by
        rw [← mul_assoc, ← mul_assoc, one_div, inv_mul_cancel₀ hp_pos.ne', one_mul]
    _ ≤ lazyRademacherMaxProb ν v * (c / 4) := by gcongr
    _ = (c / 4) * lazyRademacherMaxProb ν v := by ring

/-- Fourier parameter comparison (Campos--Jenssen--Michelen--Sahasrabudhe) for arbitrary
laziness `μ ∈ (0, 1]`: for every `c > 0` and `μ ∈ (0, 1]`, there exist `ν ∈ (0, 1/8]` and `K > 0`
such that whenever `v : Fin d → ZMod p` over an odd prime field has at least `K` nonzero
coordinates and satisfies `lazyRademacherMaxProb μ v ≥ (4 / c) / p`, we have
`lazyRademacherMaxProb μ v ≤ c * lazyRademacherMaxProb ν v`.
-/
theorem exists_lazyRademacherMaxProb_param_fourier {c μ : ℝ} (hc : 0 < c)
    (hμ : μ ∈ Set.Ioc (0 : ℝ) 1) :
    ∃ ν ∈ Set.Ioc (0 : ℝ) (1 / 8), ∃ K > 0,
      ∀ {d p : ℕ} [Fact (Nat.Prime p)], p ≠ 2 →
        ∀ v : Fin d → ZMod p,
          K ≤ ((Finset.univ.filter fun i : Fin d ↦ v i ≠ 0).card : ℝ) →
          (4 / c) / (p : ℝ) ≤ lazyRademacherMaxProb μ v →
          lazyRademacherMaxProb μ v ≤ c * lazyRademacherMaxProb ν v := by
  rcases hμ with ⟨hμ0, hμ1⟩
  let κ : ℝ := μ ^ 2
  have hκ_pos : 0 < κ := sq_pos_of_pos hμ0
  have hκ_le_one : κ ≤ 1 := by nlinarith
  let r₁ : ℝ := max 1 (max (4 * Real.log 2) (4 * Real.log (8 / c)))
  have hr₁_ge_one : 1 ≤ r₁ := le_max_left _ _
  have hr₁_pos : 0 < r₁ := by linarith
  have hexp_r₁_half : Real.exp (-r₁ / 4) ≤ 1 / 2 := by
    have hlog_le : Real.log 2 ≤ r₁ / 4 := by
      have : 4 * Real.log 2 ≤ r₁ := (le_max_left _ _).trans (le_max_right _ _); linarith
    rw [show -r₁ / 4 = -(r₁ / 4) by ring, Real.exp_neg]
    calc (Real.exp (r₁ / 4))⁻¹ ≤ (2 : ℝ)⁻¹ :=
          inv_anti₀ (by norm_num) ((Real.log_le_iff_le_exp (by norm_num)).mp hlog_le)
      _ = 1 / 2 := by norm_num
  have hexp_r₁_c : Real.exp (-r₁ / 4) ≤ c / 8 := by
    have hlog_le : Real.log (8 / c) ≤ r₁ / 4 := by
      have : 4 * Real.log (8 / c) ≤ r₁ := (le_max_right _ _).trans (le_max_right _ _); linarith
    rw [show -r₁ / 4 = -(r₁ / 4) by ring, Real.exp_neg]
    calc (Real.exp (r₁ / 4))⁻¹ ≤ (8 / c)⁻¹ :=
          inv_anti₀ (by positivity) ((Real.log_le_iff_le_exp (by positivity)).mp hlog_le)
      _ = c / 8 := by field_simp
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp (tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)) (c / (8 * Real.exp 2))
    (by positivity)
  let k : ℕ := max 1 N
  have hk_pow : 2 * Real.exp 2 * ((1 / 2 : ℝ) ^ k) ≤ c / 4 := by
    have hdist := hN k (le_max_right _ _)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hdist
    calc 2 * Real.exp 2 * ((1 / 2 : ℝ) ^ k) ≤ 2 * Real.exp 2 * (c / (8 * Real.exp 2)) := by gcongr
      _ = c / 4 := by field_simp; norm_num
  let r₀ : ℝ := r₁ / κ
  have hr₀_pos : 0 < r₀ := div_pos hr₁_pos hκ_pos
  let r₂ : ℝ := (4 : ℝ) ^ k * r₀
  have hr₂_ge_four : 4 ≤ r₂ := by
    have h4 : (4 : ℝ) ≤ (4 : ℝ) ^ k :=
      calc (4 : ℝ) = (4 : ℝ) ^ 1 := (pow_one _).symm
        _ ≤ (4 : ℝ) ^ k := pow_le_pow_right₀ (by norm_num) (le_max_left _ _)
    have hr₀_ge_one : 1 ≤ r₀ := (one_le_div hκ_pos).mpr (hκ_le_one.trans hr₁_ge_one)
    nlinarith
  have hr₂_pos : 0 < r₂ := by linarith
  let ν : ℝ := min (κ / 256) (1 / (2 * r₂))
  have hν_pos : 0 < ν := lt_min (by positivity) (by positivity)
  have hν_256 : ν ≤ κ / 256 := min_le_left _ _
  have hν_le_half_r₂ : ν ≤ 1 / (2 * r₂) := min_le_right _ _
  have hν_le_eighth_sq : ν ≤ κ / 8 := by linarith
  have hν_le_eighth : ν ≤ 1 / 8 := by nlinarith
  have hν_le_quarter : ν ≤ 1 / 4 := by linarith
  let K : ℝ := max (4 * r₂) (64 * Real.log (4 / c) / κ)
  have hK_pos : 0 < K := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  refine ⟨ν, ⟨hν_pos, hν_le_eighth⟩, K, hK_pos, ?_⟩
  intro d p _ hq_odd v hK hρ_atom
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr (Fact.out : Nat.Prime p).pos
  have hmono := lazyRademacherMaxProb_le_of_le_sq_div_eight hq_odd hμ0 hμ1 hν_pos hν_le_eighth_sq v
  have hlazy_nonneg : 0 ≤ lazyRademacherMaxProb ν v :=
    (le_trans (by positivity) hρ_atom).trans hmono
  obtain ⟨hlazy_sub, hlazy_univ⟩ := lazyRademacherMaxProb_lower_bounds hν_pos hν_le_quarter v
  let n₀ : ℝ := ((Finset.univ.filter fun i : Fin d ↦ v i ≠ 0).card : ℝ)
  have hn₀_pos : 0 < n₀ := lt_of_lt_of_le hK_pos hK
  have hn₀ : (Finset.univ.filter fun i : Fin d ↦ v i ≠ 0).Nonempty :=
    Finset.card_pos.mp (Nat.cast_pos.mp hn₀_pos)
  have h4r₂_le_n₀ : 4 * r₂ ≤ n₀ := (le_max_left _ _).trans hK
  have hexp_n₀ : Real.exp (-(κ * n₀) / 64) ≤ c / 4 := by
    have hlog_le : Real.log (4 / c) ≤ κ * n₀ / 64 := by
      have hKn₀ : 64 * Real.log (4 / c) / κ ≤ n₀ := (le_max_right _ _).trans hK
      have hmul := mul_le_mul_of_nonneg_left hKn₀ hκ_pos.le
      rw [mul_div_cancel₀ _ hκ_pos.ne'] at hmul
      linarith
    rw [show -(κ * n₀) / 64 = -(κ * n₀ / 64) by ring, Real.exp_neg]
    calc (Real.exp (κ * n₀ / 64))⁻¹ ≤ (4 / c)⁻¹ :=
          inv_anti₀ (by positivity) ((Real.log_le_iff_le_exp (by positivity)).mp hlog_le)
      _ = c / 4 := by field_simp
  let S : Finset ℕ := (Finset.range (Nat.floor (n₀ / 4) + 1)).filter fun j : ℕ ↦
    (4 : ℝ) ^ j * r₀ ≤ n₀ / 4
  have h0S : 0 ∈ S := by
    simp only [S, Finset.mem_filter, Finset.mem_range, Nat.zero_lt_succ, pow_zero, one_mul,
      true_and]
    have : (1 : ℝ) ≤ (4 : ℝ) ^ k := one_le_pow₀ (by norm_num)
    have : r₀ ≤ r₂ := by dsimp [r₂]; nlinarith
    linarith
  let m : ℕ := S.max' ⟨0, h0S⟩
  have hm_le_quarter : (4 : ℝ) ^ m * r₀ ≤ n₀ / 4 :=
    (Finset.mem_filter.mp (Finset.max'_mem S ⟨0, h0S⟩)).2
  have hk_le_m : k ≤ m := by
    refine Finset.le_max' S k ?_
    simp only [S, Finset.mem_filter, Finset.mem_range]
    have hkr₀ : (4 : ℝ) ^ k * r₀ ≤ n₀ / 4 := by dsimp [r₂] at h4r₂_le_n₀; linarith
    refine ⟨Nat.lt_succ_of_le (Nat.le_floor ?_), hkr₀⟩
    have : (k : ℝ) ≤ (4 : ℝ) ^ k := by have := nat_add_one_le_four_pow k; linarith
    have hr₀_ge_one : 1 ≤ r₀ := (one_le_div hκ_pos).mpr (hκ_le_one.trans hr₁_ge_one)
    nlinarith
  have hm_succ_gt : n₀ / 4 < (4 : ℝ) ^ (m + 1) * r₀ := by
    by_contra! hle
    have hmem : m + 1 ∈ S := by
      simp only [S, Finset.mem_filter, Finset.mem_range]
      refine ⟨Nat.lt_succ_of_le (Nat.le_floor ?_), hle⟩
      have : ((m + 1 : ℕ) : ℝ) ≤ (4 : ℝ) ^ (m + 1) :=
        le_trans (by linarith) (nat_add_one_le_four_pow (m + 1))
      have hr₀_ge_one : 1 ≤ r₀ := (one_le_div hκ_pos).mpr (hκ_le_one.trans hr₁_ge_one)
      nlinarith
    have := Finset.le_max' S (m + 1) hmem; omega
  have hm_gt_sixteen : n₀ / 16 < (4 : ℝ) ^ m * r₀ := by
    have : (4 : ℝ) ^ (m + 1) * r₀ = 4 * ((4 : ℝ) ^ m * r₀) := by rw [pow_succ']; ring
    linarith
  let T₀ := energySublevel v r₀
  let Tk := energySublevel v r₂
  let Tm := energySublevel v ((4 : ℝ) ^ m * r₀)
  have hT₀_sub_Tm : T₀ ⊆ Tm := fun η hη ↦ by
    dsimp only [T₀, Tm, energySublevel] at hη ⊢
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hη ⊢
    have : (1 : ℝ) ≤ (4 : ℝ) ^ m := one_le_pow₀ (by norm_num); nlinarith
  have hTk_sub_Tm : Tk ⊆ Tm := fun η hη ↦ by
    dsimp only [Tk, Tm, energySublevel] at hη ⊢
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hη ⊢
    have : (4 : ℝ) ^ k ≤ (4 : ℝ) ^ m := pow_le_pow_right₀ (by norm_num) hk_le_m; nlinarith
  have hTm_sub_quarter : Tm ⊆ energySublevel v ((1 / 4 : ℝ) * n₀) := fun η hη ↦ by
    dsimp only [Tm, energySublevel] at hη ⊢
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hη ⊢; linarith
  have hTm_card_lt_p : Tm.card < p := (Nat.cast_lt (α := ℝ)).mp <| by
    have h1 := (Nat.cast_le (α := ℝ)).mpr (Finset.card_le_card hTm_sub_quarter) |>.trans
      (card_energySublevel_quarter_le v hn₀)
    linarith only [h1, hp_pos]
  have hTk_card_lt_p : Tk.card < p := lt_of_le_of_lt (Finset.card_le_card hTk_sub_Tm) hTm_card_lt_p
  have hT₀_ne : T₀.Nonempty := ⟨0, by dsimp [T₀, energySublevel]; simp [sinSqEnergy, hr₀_pos.le]⟩
  have hcd_bound : 2 ^ k * (T₀.card - 1) + 1 ≤ Tk.card := by
    have hmin := (two_pow_card_sub_one_add_one_le_nsmul hT₀_ne k).trans
      (Finset.card_le_card (two_pow_nsmul_energySublevel_subset v r₀ k))
    have hmin_lt := lt_of_le_of_lt hmin hTk_card_lt_p
    rcases le_total p (2 ^ k * (T₀.card - 1) + 1) with hle | hge
    · rw [min_eq_left hle] at hmin_lt; omega
    · rw [min_eq_right hge] at hmin; exact hmin
  have hTk_div_p : (Tk.card : ℝ) / (p : ℝ) ≤ Real.exp 2 * lazyRademacherMaxProb ν v := by
    refine (hlazy_sub r₂).trans ?_; gcongr
    have : 4 * ν * r₂ ≤ 4 * (1 / (2 * r₂)) * r₂ := by gcongr
    have : 4 * (1 / (2 * r₂)) * r₂ = 2 := by field_simp; norm_num
    linarith
  have hterm1 : (T₀.card : ℝ) / (p : ℝ) ≤ (c / 4) * lazyRademacherMaxProb ν v := by
    rcases eq_or_lt_of_le (Nat.succ_le_of_lt (Finset.Nonempty.card_pos hT₀_ne)) with h1 | h2
    · rw [← h1, Nat.cast_one]
      have h1p : 1 / (p : ℝ) ≤ (c / 4) * lazyRademacherMaxProb μ v := by
        rw [div_le_iff₀ hp_pos]
        have hmul : 4 / c ≤ lazyRademacherMaxProb μ v * (p : ℝ) := (div_le_iff₀ hp_pos).mp hρ_atom
        have : 4 ≤ lazyRademacherMaxProb μ v * (p : ℝ) * c := (div_le_iff₀ hc).mp hmul
        linarith
      exact h1p.trans (by gcongr)
    · have hnat_le : 2 ^ k * T₀.card ≤ 2 * Tk.card := by
        have hsub : T₀.card ≤ 2 * (T₀.card - 1) := by omega
        calc 2 ^ k * T₀.card ≤ 2 ^ k * (2 * (T₀.card - 1)) := Nat.mul_le_mul_left _ hsub
          _ = 2 * (2 ^ k * (T₀.card - 1)) := by ring
          _ ≤ 2 * Tk.card := by omega
      have hreal_le : (T₀.card : ℝ) ≤ 2 * ((1 / 2 : ℝ) ^ k) * (Tk.card : ℝ) := by
        have hcast : ((2 : ℝ) ^ k) * (T₀.card : ℝ) ≤ 2 * (Tk.card : ℝ) := by exact_mod_cast hnat_le
        have h2k_pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
        rw [one_div, inv_pow]
        calc (T₀.card : ℝ) = ((2 : ℝ) ^ k)⁻¹ * (((2 : ℝ) ^ k) * (T₀.card : ℝ)) := by
              rw [inv_mul_cancel_left₀ h2k_pos.ne']
          _ ≤ ((2 : ℝ) ^ k)⁻¹ * (2 * (Tk.card : ℝ)) := by gcongr
          _ = 2 * ((2 : ℝ) ^ k)⁻¹ * (Tk.card : ℝ) := by ring
      calc (T₀.card : ℝ) / (p : ℝ)
          ≤ (2 * ((1 / 2 : ℝ) ^ k) * (Tk.card : ℝ)) / (p : ℝ) := by gcongr
        _ = 2 * ((1 / 2 : ℝ) ^ k) * ((Tk.card : ℝ) / (p : ℝ)) := by ring
        _ ≤ 2 * ((1 / 2 : ℝ) ^ k) * (Real.exp 2 * lazyRademacherMaxProb ν v) := by gcongr
        _ = (2 * Real.exp 2 * ((1 / 2 : ℝ) ^ k)) * lazyRademacherMaxProb ν v := by ring
        _ ≤ (c / 4) * lazyRademacherMaxProb ν v := by gcongr
  have hterm2 :=
    dyadic_shells_bound hκ_pos hr₁_pos hexp_r₁_half hexp_r₁_c hν_pos hν_256 v hlazy_nonneg
      hlazy_sub m
  have hterm3 :
      (1 / (p : ℝ)) * ∑ η ∈ Finset.univ \ Tm, Real.exp (-κ * sinSqEnergy v η / 2) ≤
        (c / 4) * lazyRademacherMaxProb ν v := by
    have htail_sum : ∑ η ∈ Finset.univ \ Tm, Real.exp (-κ * sinSqEnergy v η / 2) ≤
        (p : ℝ) * Real.exp (-(κ * n₀) / 32) := by
      calc ∑ η ∈ Finset.univ \ Tm, Real.exp (-κ * sinSqEnergy v η / 2)
          ≤ ∑ _η ∈ Finset.univ \ Tm, Real.exp (-(κ * n₀) / 32) :=
            Finset.sum_le_sum fun η hη ↦ Real.exp_le_exp.mpr (by
              have hnot : ¬ sinSqEnergy v η ≤ (4 : ℝ) ^ m * r₀ := fun hle ↦
                (Finset.mem_sdiff.mp hη).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hle⟩)
              have hlt : n₀ / 16 < sinSqEnergy v η := hm_gt_sixteen.trans (lt_of_not_ge hnot)
              have hκ_lt : κ * (n₀ / 16) < κ * sinSqEnergy v η :=
                mul_lt_mul_of_pos_left hlt hκ_pos
              linarith)
        _ = ((Finset.univ \ Tm).card : ℝ) * Real.exp (-(κ * n₀) / 32) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (p : ℝ) * Real.exp (-(κ * n₀) / 32) := by
            gcongr; have := Finset.card_le_univ (Finset.univ \ Tm); rw [ZMod.card] at this
            exact_mod_cast this
    have hexp_tail : Real.exp (-(κ * n₀) / 32) ≤ (c / 4) * lazyRademacherMaxProb ν v := by
      have h4νn₀ : 4 * ν * n₀ ≤ κ * n₀ / 64 := by nlinarith only [hν_256, hn₀_pos]
      calc Real.exp (-(κ * n₀) / 32) ≤ Real.exp (-(κ * n₀) / 64 + (-4 * ν * n₀)) :=
            Real.exp_le_exp.mpr (by linarith only [h4νn₀])
        _ = Real.exp (-(κ * n₀) / 64) * Real.exp (-4 * ν * n₀) := Real.exp_add _ _
        _ ≤ (c / 4) * lazyRademacherMaxProb ν v := by gcongr
    calc (1 / (p : ℝ)) * ∑ η ∈ Finset.univ \ Tm, Real.exp (-κ * sinSqEnergy v η / 2)
        ≤ (1 / (p : ℝ)) * ((p : ℝ) * Real.exp (-(κ * n₀) / 32)) := by gcongr
      _ = Real.exp (-(κ * n₀) / 32) := by rw [one_div, inv_mul_cancel_left₀ hp_pos.ne']
      _ ≤ (c / 4) * lazyRademacherMaxProb ν v := hexp_tail
  have hsplit : ∑ η : ZMod p, Real.exp (-κ * sinSqEnergy v η / 2) =
      ∑ η ∈ T₀, Real.exp (-κ * sinSqEnergy v η / 2) +
      ∑ η ∈ Tm \ T₀, Real.exp (-κ * sinSqEnergy v η / 2) +
      ∑ η ∈ Finset.univ \ Tm, Real.exp (-κ * sinSqEnergy v η / 2) := by
    have h0m : ∑ η ∈ Tm, Real.exp (-κ * sinSqEnergy v η / 2) =
        ∑ η ∈ T₀, Real.exp (-κ * sinSqEnergy v η / 2) +
          ∑ η ∈ Tm \ T₀, Real.exp (-κ * sinSqEnergy v η / 2) := by
      rw [← Finset.sum_sdiff hT₀_sub_Tm, add_comm]
    rw [← h0m, ← Finset.sum_sdiff (Finset.subset_univ Tm), add_comm]
  have hs0 : (1 / (p : ℝ)) * ∑ η ∈ T₀, Real.exp (-κ * sinSqEnergy v η / 2) ≤
      (T₀.card : ℝ) / (p : ℝ) := by
    have hle : ∑ η ∈ T₀, Real.exp (-κ * sinSqEnergy v η / 2) ≤ (T₀.card : ℝ) := by
      calc ∑ η ∈ T₀, Real.exp (-κ * sinSqEnergy v η / 2)
          ≤ ∑ _η ∈ T₀, (1 : ℝ) := Finset.sum_le_sum fun η _ ↦ by
            rw [Real.exp_le_one_iff]
            have := sinSqEnergy_nonneg v η
            have : 0 ≤ κ * sinSqEnergy v η := mul_nonneg hκ_pos.le this
            linarith only [this]
        _ = (T₀.card : ℝ) := by simp
    calc (1 / (p : ℝ)) * ∑ η ∈ T₀, Real.exp (-κ * sinSqEnergy v η / 2)
        ≤ (1 / (p : ℝ)) * (T₀.card : ℝ) := by gcongr
      _ = (T₀.card : ℝ) / (p : ℝ) := by ring
  rw [lazyRademacherMaxProb_def]
  refine Finset.sup'_le _ _ fun x _ ↦ ?_
  have hgauss := lazyRademacherProb_le_gaussian_sum hq_odd hμ0.le hμ1 v x
  rw [hsplit, mul_add, mul_add] at hgauss
  have h34_le : (3 * c / 4) * lazyRademacherMaxProb ν v ≤ c * lazyRademacherMaxProb ν v := by
    gcongr; linarith only [hc]
  linarith only [hgauss, hs0, hterm1, hterm2, hterm3, h34_le]

/-- Fourier parameter comparison (Campos--Jenssen--Michelen--Sahasrabudhe):
for every `c > 0`, there exist `ν ∈ (0, 1/8]` and `K > 0` such that whenever `v : Fin d → ZMod p`
over an odd prime field has at least `K` nonzero coordinates and satisfies
`rademacherMaxProb v ≥ (4 / c) / p`, we have `rademacherMaxProb v ≤ c * lazyRademacherMaxProb ν v`.
-/
theorem exists_rademacherMaxProb_param_fourier {c : ℝ} (hc : 0 < c) :
    ∃ ν ∈ Set.Ioc (0 : ℝ) (1 / 8), ∃ K > 0,
      ∀ {d p : ℕ} [Fact (Nat.Prime p)], p ≠ 2 →
        ∀ v : Fin d → ZMod p,
          K ≤ ((Finset.univ.filter fun i : Fin d ↦ v i ≠ 0).card : ℝ) →
          (4 / c) / (p : ℝ) ≤ rademacherMaxProb v →
          rademacherMaxProb v ≤ c * lazyRademacherMaxProb ν v := by
  simpa only [rademacherMaxProb_def] using
    exists_lazyRademacherMaxProb_param_fourier hc (by norm_num : (1 : ℝ) ∈ Set.Ioc 0 1)

/-! ### 3. Non-Vacuity and Sharpness Witnesses -/

/-- Non-vacuity witness for `exists_subset_lazyRademacherNeighborhood`: there exist an odd prime
`p`, a dimension `d`, a laziness parameter `μ ∈ (0, 1/4]`, and a nonzero vector `v : Fin d → ZMod p`
jointly satisfying all hypotheses of `exists_subset_lazyRademacherNeighborhood` together with
`(2 / μ) log(ρ_μ(v)⁻¹) ≤ |supp v|`. -/
theorem exists_nontrivial_lazyRademacherNeighborhood_witness :
    ∃ (d p : ℕ) (_ : Fact (Nat.Prime p)) (μ : ℝ) (v : Fin d → ZMod p),
      p ≠ 2 ∧
      μ ∈ Set.Ioc (0 : ℝ) (1 / 4) ∧
      (Finset.univ.filter fun i : Fin d ↦ v i ≠ 0).Nonempty ∧
      (2 / μ) * Real.log (lazyRademacherMaxProb μ v)⁻¹ ≤
        ((Finset.univ.filter fun i : Fin d ↦ v i ≠ 0).card : ℝ) ∧
      (2 : ℝ) / p ≤ lazyRademacherMaxProb μ v := by
  have hp : Fact (Nat.Prime 11) := ⟨by decide⟩
  let v : Fin 15 → ZMod 11 := fun _ ↦ 1
  let term : ZMod 11 → ℝ := fun η ↦
    Real.cos (2 * Real.pi * ((0 * η).val : ℝ) / 11) *
      ∏ i : Fin 15, (1 - 2 * (1 / 4 : ℝ) *
        (Real.sin (Real.pi * ((v i * η).val : ℝ) / 11)) ^ 2)
  have hρ_lb : (202 : ℝ) / 1100 ≤ lazyRademacherMaxProb (1 / 4) v := by
    rw [lazyRademacherMaxProb_eq_zero (by norm_num),
      lazyRademacherProb_fourier (1 / 4) v 0]
    have hterm0 : (1 : ℝ) ≤ term 0 := by simp [term]
    have hsin_pi_11 : (Real.sin (Real.pi / 11)) ^ 2 ≤ (315 / 1100 : ℝ) ^ 2 := by
      have h0 : 0 ≤ Real.sin (Real.pi / 11) :=
        Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) (by linarith [Real.pi_pos])
      exact pow_le_pow_left₀ h0
        ((Real.sin_le (by positivity)).trans (by linarith [Real.pi_lt_d2])) 2
    have hpow15 : (51 : ℝ) / 100 ≤
        (1 - 2 * (1 / 4 : ℝ) * (Real.sin (Real.pi / 11)) ^ 2) ^ 15 := by
      have hbase : (23 / 24 : ℝ) ≤ 1 - 2 * (1 / 4 : ℝ) * (Real.sin (Real.pi / 11)) ^ 2 := by
        nlinarith
      have hcube : (22 / 25 : ℝ) ≤
          (1 - 2 * (1 / 4 : ℝ) * (Real.sin (Real.pi / 11)) ^ 2) ^ 3 :=
        (by norm_num : (22 / 25 : ℝ) ≤ (23 / 24 : ℝ) ^ 3).trans
          (pow_le_pow_left₀ (by norm_num) hbase 3)
      calc (51 : ℝ) / 100 ≤ (22 / 25 : ℝ) ^ 5 := by norm_num
        _ ≤ ((1 - 2 * (1 / 4 : ℝ) * (Real.sin (Real.pi / 11)) ^ 2) ^ 3) ^ 5 :=
            pow_le_pow_left₀ (by norm_num) hcube 5
        _ = (1 - 2 * (1 / 4 : ℝ) * (Real.sin (Real.pi / 11)) ^ 2) ^ 15 := by ring
    have hterm1 : (51 : ℝ) / 100 ≤ term 1 := by
      have hval : ((1 : ZMod 11).val : ℝ) = 1 := by simp [ZMod.val_one]
      dsimp only [term]
      simp only [ZMod.val_zero, Nat.cast_zero, mul_zero, zero_div, Real.cos_zero,
        one_mul, v, hval, mul_one, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      exact hpow15
    have hterm10 : (51 : ℝ) / 100 ≤ term 10 := by
      have h10 : (10 : ZMod 11) = ((10 : ℕ) : ZMod 11) := rfl
      have hval : ((10 : ZMod 11).val : ℝ) = 10 := by
        rw [h10, ZMod.val_natCast_of_lt (by norm_num : 10 < 11)]; norm_num
      have hsin10 : Real.sin (Real.pi * 10 / 11) = Real.sin (Real.pi / 11) := by
        rw [show Real.pi * 10 / 11 = Real.pi - Real.pi / 11 by ring, Real.sin_pi_sub]
      dsimp only [term]
      rw [zero_mul, ZMod.val_zero, Nat.cast_zero, mul_zero, zero_div, Real.cos_zero, one_mul]
      simp only [v, one_mul, hval, hsin10, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      exact hpow15
    have hsum3 : ∑ η ∈ ({0, 1, 10} : Finset (ZMod 11)), term η ≤ ∑ η : ZMod 11, term η := by
      refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun η _ _ ↦ ?_
      dsimp only [term]
      rw [zero_mul, ZMod.val_zero, Nat.cast_zero, mul_zero, zero_div, Real.cos_zero, one_mul]
      refine Finset.prod_nonneg fun i _ ↦ ?_
      have hsin0 : 0 ≤ (Real.sin (Real.pi * ((v i * η).val : ℝ) / 11)) ^ 2 := sq_nonneg _
      have hsin1 : (Real.sin (Real.pi * ((v i * η).val : ℝ) / 11)) ^ 2 ≤ 1 := Real.sin_sq_le_one _
      nlinarith
    have h0_notMem : (0 : ZMod 11) ∉ ({1, 10} : Finset (ZMod 11)) := by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
      · have hv := congr_arg (ZMod.val : ZMod 11 → ℕ) h
        rw [ZMod.val_zero, ZMod.val_one] at hv
        omega
      · have hv := congr_arg (ZMod.val : ZMod 11 → ℕ) h
        have h10 : (10 : ZMod 11) = ((10 : ℕ) : ZMod 11) := rfl
        rw [ZMod.val_zero, h10, ZMod.val_natCast_of_lt (by norm_num : 10 < 11)] at hv
        omega
    have h1_notMem : (1 : ZMod 11) ∉ ({10} : Finset (ZMod 11)) := by
      simp only [Finset.mem_singleton]
      intro h
      have hv := congr_arg (ZMod.val : ZMod 11 → ℕ) h
      have h10 : (10 : ZMod 11) = ((10 : ℕ) : ZMod 11) := rfl
      rw [ZMod.val_one, h10, ZMod.val_natCast_of_lt (by norm_num : 10 < 11)] at hv
      omega
    have hsum3_eval :
        ∑ η ∈ ({0, 1, 10} : Finset (ZMod 11)), term η = term 0 + (term 1 + term 10) := by
      rw [Finset.sum_insert h0_notMem, Finset.sum_insert h1_notMem, Finset.sum_singleton]
    change (202 : ℝ) / 1100 ≤ (1 / (11 : ℝ)) * ∑ η : ZMod 11, term η
    linarith
  refine ⟨15, 11, hp, 1 / 4, v, by decide, ⟨by norm_num, le_rfl⟩,
    ⟨⟨0, by decide⟩, by simp [v]⟩, ?_, ?_⟩
  · have hsupp : ((Finset.univ.filter fun i : Fin 15 ↦ v i ≠ 0).card : ℝ) = 15 := by
      have hcard : (Finset.univ.filter fun i : Fin 15 ↦ v i ≠ 0).card = 15 := by simp [v]
      exact_mod_cast hcard
    rw [hsupp]
    have hinv_le : (lazyRademacherMaxProb (1 / 4) v)⁻¹ ≤ Real.exp (15 / 8) := by
      have hsum_exp := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 15 / 8) 5
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial_zero,
        Nat.factorial_one, Nat.cast_one, pow_zero, pow_one, div_one, zero_add] at hsum_exp
      have hpoly : (1100 : ℝ) / 202 ≤
          1 + 15 / 8 + (15 / 8 : ℝ) ^ 2 / ((2 : ℕ).factorial : ℝ) +
            (15 / 8 : ℝ) ^ 3 / ((3 : ℕ).factorial : ℝ) +
            (15 / 8 : ℝ) ^ 4 / ((4 : ℕ).factorial : ℝ) := by norm_num [Nat.factorial]
      calc (lazyRademacherMaxProb (1 / 4) v)⁻¹ ≤ ((202 : ℝ) / 1100)⁻¹ :=
            inv_anti₀ (by norm_num) hρ_lb
        _ = 1100 / 202 := by norm_num
        _ ≤ Real.exp (15 / 8) := hpoly.trans hsum_exp
    have hlog_le : Real.log (lazyRademacherMaxProb (1 / 4) v)⁻¹ ≤ 15 / 8 :=
      (Real.log_le_iff_le_exp (inv_pos.mpr (by linarith))).mpr hinv_le
    linarith
  · linarith

/-- Sharpness witness for `exists_rademacherMaxProb_param_fourier`: the zero vector
`v = (0 : Fin 2 → ZMod 5)` violates the support lower bound for every `K > 0` and satisfies
`rademacherMaxProb v = 1 > (1 / 2) * lazyRademacherMaxProb ν v` for every `ν ∈ (0, 1)`. -/
theorem exists_rademacherMaxProb_violates_fourier_of_zero :
    let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
    let v : Fin 2 → ZMod 5 := 0
    (∀ K : ℝ, 0 < K → ((Finset.univ.filter fun i : Fin 2 ↦ v i ≠ 0).card : ℝ) < K) ∧
      ∀ ν ∈ Set.Ioo (0 : ℝ) 1,
        (1 / 2 : ℝ) * lazyRademacherMaxProb ν v < rademacherMaxProb v := by
  let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
  let v : Fin 2 → ZMod 5 := 0
  have hmax_one : ∀ μ : ℝ, lazyRademacherMaxProb μ v = 1 := by
    intro μ
    have hprob0 : lazyRademacherProb μ v 0 = 1 := by
      simp only [lazyRademacherProb_def, v, Pi.zero_apply, mul_zero, Finset.sum_const_zero,
        ite_true, mul_one]
      let _ := Classical.decEq (Fin 2)
      rw [← Fintype.prod_sum (fun (_ : Fin 2) (k : Fin 3) ↦ lazyTernaryWeight μ k)]
      exact Finset.prod_eq_one fun _ _ ↦ by rw [Fin.sum_univ_three]; simp; ring
    have hprob_ne : ∀ x : ZMod 5, x ≠ 0 → lazyRademacherProb μ v x = 0 := by
      intro x hx; simp only [lazyRademacherProb_def]
      exact Finset.sum_eq_zero fun ε _ ↦ by simp [v, hx.symm]
    rw [lazyRademacherMaxProb_def]
    refine le_antisymm (Finset.sup'_le _ _ fun x _ ↦ ?_) ((hprob0.symm.le).trans
      (Finset.le_sup' (fun x : ZMod 5 ↦ lazyRademacherProb μ v x) (Finset.mem_univ (0 : ZMod 5))))
    rcases eq_or_ne x 0 with rfl | hx
    · exact hprob0.le
    · rw [hprob_ne x hx]; norm_num
  refine ⟨fun K hK ↦ ?_, fun ν _ ↦ ?_⟩
  · have hzero : (Finset.univ.filter fun i : Fin 2 ↦ v i ≠ 0).card = 0 := by simp [v]
    simpa [hzero] using hK
  · rw [rademacherMaxProb_def, hmax_one 1, hmax_one ν]; norm_num

end ProbabilityTheory
end
end
