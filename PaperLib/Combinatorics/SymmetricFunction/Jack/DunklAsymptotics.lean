/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Combinatorics.SymmetricFunction.Jack.Dunkl
public import Mathlib.Analysis.SpecificLimits.Basic
public import TauCeti.RingTheory.MvPolynomial.Symmetric.Schur.Monomial

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# High-Temperature Asymptotics of Iterated Dunkl Operators

This module develops the high-temperature asymptotic evaluation of iterated type-$A$ rational
Dunkl operators $\prod_{j=0}^{s-1} \tilde{\xi}_{i_j}^{\alpha_j}$ acting on monomial symmetric
polynomials $m_\mu(X_0, \dots, X_{N-1})$ evaluated at $0$, in the regime $N \to \infty$ with
$N \theta(N) \to \gamma$ (`Benaych-Georges–Cuenca–Gorin 2022, Prop. 5.5`).

## Main declarations

- `MvPolynomial.dunklMonomialCoeff`: scalar obtained by applying
  $\prod_{j=0}^{s-1} \tilde{\xi}_{i_j}^{\alpha_j}$ to $m_\mu$ and evaluating at $0$.
- `MvPolynomial.dunklDiagLimit`, `MvPolynomial.partitionOfPosComp`: diagonal high-temperature
  limit $\prod_{j=0}^{s-1} \alpha_j \prod_{r=0}^{\alpha_j - 2} (\gamma + 1 + r)$ and partition
  associated to a positive composition $\alpha$.
- `MvPolynomial.dunklMonomialCoeff_bound`: uniform polynomial bound on
  $|dunklMonomialCoeff N θ idx α μ|$ for all $N, \theta \in \mathbb{R}$, `idx`, and $\mu$.
- `MvPolynomial.dunklMonomialCoeff_offDiag_bound`,
  `MvPolynomial.dunklMonomialCoeff_offDiag_tendsto_zero`: off-diagonal $O(1/N)$ bound and uniform
  convergence to $0$ when $\ell(\mu) \le s$ and $\mu \ne \lambda(\alpha)$.
- `MvPolynomial.dunklMonomialCoeff_diag_bound`, `MvPolynomial.dunklMonomialCoeff_single_bound`,
  `MvPolynomial.dunklMonomialCoeff_diag_tendsto`: diagonal $O(1/N)$ error bound, single-index
  specialization, and uniform convergence to `dunklDiagLimit γ α`.
-/

public section

namespace MvPolynomial

open Finset

/-! ### 1. Definitions and Word Bounds on Monomial Symmetric Polynomials -/

section HighTemperatureAsymptotics

/-- The scalar obtained by applying $\prod_{j=0}^{s-1} \tilde{\xi}_{i_j}^{\alpha_j}$ to the
monomial symmetric polynomial $m_\mu(X_0, \dots, X_{N-1})$ and evaluating at $0$. -/
@[expose] noncomputable def dunklMonomialCoeff {R : Type*} [CommRing R] {k s : ℕ}
    (N : ℕ) (θ : R) (idx : Fin s → Fin N) (α : Fin s → ℕ) (μ : k.Partition) : R :=
  eval (0 : Fin N → R)
    (((List.ofFn fun j : Fin s ↦ (dunklOp N θ (idx j)) ^ (α j)).prod) (msymm (Fin N) R μ))

/-- Definitional expansion of `MvPolynomial.dunklMonomialCoeff`. -/
theorem dunklMonomialCoeff_def {R : Type*} [CommRing R] {k s : ℕ}
    (N : ℕ) (θ : R) (idx : Fin s → Fin N) (α : Fin s → ℕ) (μ : k.Partition) :
    dunklMonomialCoeff N θ idx α μ =
      eval (0 : Fin N → R)
        (((List.ofFn fun j : Fin s ↦ (dunklOp N θ (idx j)) ^ (α j)).prod)
          (msymm (Fin N) R μ)) :=
  rfl

/-- Diagonal high-temperature limit
$\prod_{j=0}^{s-1} \alpha_j \prod_{r=0}^{\alpha_j - 2} (\gamma + 1 + r)$. -/
@[expose] def dunklDiagLimit {s : ℕ} (γ : ℝ) (α : Fin s → ℕ) : ℝ :=
  ∏ j : Fin s, (α j : ℝ) * ∏ r ∈ Finset.range (α j - 1), (γ + 1 + (r : ℝ))

/-- Definitional expansion of `MvPolynomial.dunklDiagLimit`. -/
theorem dunklDiagLimit_def {s : ℕ} (γ : ℝ) (α : Fin s → ℕ) :
    dunklDiagLimit γ α =
      ∏ j : Fin s, (α j : ℝ) * ∏ r ∈ Finset.range (α j - 1), (γ + 1 + (r : ℝ)) :=
  rfl

/-- Partition of $k$ formed by the positive parts of $\alpha : \mathrm{Fin}\, s \to \mathbb{N}$
with $\sum_j \alpha_j = k$. -/
@[expose] def partitionOfPosComp {s k : ℕ} (α : Fin s → ℕ)
    (hpos : ∀ j : Fin s, 0 < α j) (hsum : ∑ j : Fin s, α j = k) : k.Partition where
  parts := Multiset.map α Finset.univ.val
  parts_pos := fun hx ↦ by
    rcases Multiset.mem_map.mp hx with ⟨j, _, rfl⟩
    exact hpos j
  parts_sum := by simpa [Finset.sum_eq_multiset_sum] using hsum

@[simp]
theorem partitionOfPosComp_parts {s k : ℕ} (α : Fin s → ℕ)
    (hpos : ∀ j : Fin s, 0 < α j) (hsum : ∑ j : Fin s, α j = k) :
    (partitionOfPosComp α hpos hsum).parts = Multiset.map α Finset.univ.val :=
  rfl

private lemma finset_sum_apply_finsupp {ι α M : Type*} [AddCommMonoid M]
    (s : Finset ι) (g : ι → α →₀ M) (x : α) :
    (∑ t ∈ s, g t) x = ∑ t ∈ s, g t x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Finsupp.add_apply, ih]

private lemma degree_mem_msymm {N k : ℕ} {μ : k.Partition} {m : Fin N →₀ ℕ}
    (hm : m ∈ (msymm (Fin N) ℝ μ).support) : m.degree = k := by
  rw [Finsupp.degree_eq_weight_one]
  exact (TauCeti.isHomogeneous_msymm ℝ μ) (mem_support_iff.mp hm)

private lemma coeff_msymm_one_of_mem {N k : ℕ} {μ : k.Partition} {m : Fin N →₀ ℕ}
    (hm : m ∈ (msymm (Fin N) ℝ μ).support) : (msymm (Fin N) ℝ μ).coeff m = 1 := by
  have hdeg := degree_mem_msymm hm
  have hc := TauCeti.coeff_msymm ℝ μ hdeg
  by_cases hwp : TauCeti.weightPartition m hdeg = μ
  · rw [ite_eq_left hwp] at hc; exact hc
  · rw [ite_eq_right hwp] at hc; exact absurd hc (mem_support_iff.mp hm)

private lemma list_ofFn_count {α : Type*} [DecidableEq α] (n : ℕ) (s : Fin n → α) (x : α) :
    (List.ofFn s).count x = ∑ t : Fin n, if s t = x then 1 else 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.ofFn_succ, List.count_cons, Fin.sum_univ_succ, ih (fun t ↦ s t.succ)]
    by_cases h0 : s 0 = x <;> simp [h0, add_comm]

private lemma abs_eval_zero_dunklApplyWord_msymm_le {N k : ℕ} (μ : k.Partition)
    (w : List (Fin N × Option (Fin N))) (hw : w.length = k) :
    |eval (0 : Fin N → ℝ) (dunklApplyWord w (msymm (Fin N) ℝ μ))| ≤ ((2 * k * k : ℝ) ^ k) := by
  let S := (msymm (Fin N) ℝ μ).support.filter (fun m ↦ m.support ⊆ dunklWordVars w)
  have hsum : eval (0 : Fin N → ℝ) (dunklApplyWord w (msymm (Fin N) ℝ μ)) =
      ∑ m ∈ S, eval (0 : Fin N → ℝ) (dunklApplyWord w (monomial m (1 : ℝ))) := by
    conv_lhs => rw [(msymm (Fin N) ℝ μ).as_sum, map_sum, map_sum]
    rw [← Finset.sum_filter_add_sum_filter_not _ (fun m ↦ m.support ⊆ dunklWordVars w)]
    have hzero :
        ∑ m ∈ (msymm (Fin N) ℝ μ).support.filter (fun m ↦ ¬ m.support ⊆ dunklWordVars w),
          eval (0 : Fin N → ℝ) (dunklApplyWord w (monomial m ((msymm (Fin N) ℝ μ).coeff m))) = 0 :=
      Finset.sum_eq_zero fun m hm ↦ by
        rw [← mul_one ((msymm (Fin N) ℝ μ).coeff m), ← smul_eq_mul, ← smul_monomial,
          LinearMap.map_smul, smul_eq_C_mul, map_mul, eval_C,
          eval_zero_dunklApplyWord_monomial_eq_zero_of_not_subset w (Finset.mem_filter.mp hm).2,
          mul_zero]
    rw [hzero, add_zero]
    exact Finset.sum_congr rfl fun m hm ↦ by rw [coeff_msymm_one_of_mem (Finset.mem_filter.mp hm).1]
  have hcard : S.card ≤ (dunklWordVars w).card ^ k := by
    let f_inj (g : Fin k → {x : Fin N // x ∈ dunklWordVars w}) : Fin N →₀ ℕ :=
      ∑ t : Fin k, Finsupp.single (g t).1 1
    have hsub : S ⊆ Finset.univ.image f_inj := fun m hm ↦ Finset.mem_image.mpr <| by
      let L : List (Fin N) := m.toMultiset.toList
      have hlen : L.length = k := by
        rw [Multiset.length_toList, Finsupp.card_toMultiset_eq_degree,
          degree_mem_msymm (Finset.mem_filter.mp hm).1]
      refine ⟨fun t ↦ ⟨L.get ⟨t.1, by omega⟩, (Finset.mem_filter.mp hm).2
        ((Finsupp.mem_toMultiset m _).mp (Multiset.mem_toList.mp (List.get_mem _ _)))⟩,
        Finset.mem_univ _, ?_⟩
      ext x; change (∑ t : Fin k, Finsupp.single (L.get ⟨t.1, by omega⟩) 1) x = m x
      rw [finset_sum_apply_finsupp]; simp_rw [Finsupp.single_apply]
      have hcount : (∑ t : Fin k, if L.get ⟨t.1, by omega⟩ = x then 1 else 0) = L.count x := by
        rw [← list_ofFn_count k (fun t : Fin k ↦ L.get ⟨t.1, by omega⟩) x]
        congr 1; exact List.ext_getElem (by simp [hlen]) fun i hi _ ↦ by simp
      rw [hcount, ← Multiset.coe_count, Multiset.coe_toList, Finsupp.count_toMultiset]
    exact (Finset.card_le_card hsub).trans ((Finset.card_image_le).trans (by simp))
  have hterm : ∀ m ∈ S,
      |eval (0 : Fin N → ℝ) (dunklApplyWord w (monomial m (1 : ℝ)))| ≤ (k : ℝ) ^ k :=
    fun m hm ↦ by
      have hhom : (monomial m (1 : ℝ)).IsHomogeneous k := isHomogeneous_monomial (1 : ℝ) (by
        simpa [Finsupp.degree_eq_weight_one] using degree_mem_msymm (Finset.mem_filter.mp hm).1)
      exact (abs_eval_zero_le_coeffL1Norm _).trans
        ((l1Norm_dunklApplyWord_le w hhom).trans
          (by rw [hw, coeffL1Norm_monomial, abs_one, mul_one]))
  have hcard_le : ((dunklWordVars w).card : ℝ) ≤ (2 * k : ℝ) := by
    have := card_dunklWordVars_le w; rw [hw] at this; exact_mod_cast this
  rw [hsum]
  calc |∑ m ∈ S, eval (0 : Fin N → ℝ) (dunklApplyWord w (monomial m (1 : ℝ)))|
      ≤ ∑ m ∈ S, |eval (0 : Fin N → ℝ) (dunklApplyWord w (monomial m (1 : ℝ)))| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ (S.card : ℝ) * (k : ℝ) ^ k := by
        simpa [Finset.sum_const, nsmul_eq_mul] using Finset.sum_le_sum hterm
    _ ≤ ((dunklWordVars w).card : ℝ) ^ k * (k : ℝ) ^ k :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by positivity)
    _ ≤ (2 * k : ℝ) ^ k * (k : ℝ) ^ k :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) hcard_le k) (by positivity)
    _ = (2 * k * k : ℝ) ^ k := by rw [← mul_pow]

/-! ### 2. Generic Words, Exact Block Evaluation, and Non-Generic Counting -/

private def blockList {N s : ℕ} (idx : Fin s → Fin N) (α : Fin s → ℕ) : List (Fin N) :=
  (List.ofFn fun j : Fin s ↦ List.replicate (α j) (idx j)).flatten

private lemma blockList_length {N s k : ℕ} (idx : Fin s → Fin N) (α : Fin s → ℕ)
    (hsum : ∑ j : Fin s, α j = k) : (blockList idx α).length = k := by
  simpa [blockList, List.sum_ofFn] using hsum

private def blockSeq {N s k : ℕ} (idx : Fin s → Fin N) (α : Fin s → ℕ)
    (hsum : ∑ j : Fin s, α j = k) (t : Fin k) : Fin N :=
  (blockList idx α).get ⟨t.1, by rw [blockList_length idx α hsum]; exact t.2⟩

private lemma list_ofFn_blockSeq {N s k : ℕ} (idx : Fin s → Fin N) (α : Fin s → ℕ)
    (hsum : ∑ j : Fin s, α j = k) : List.ofFn (blockSeq idx α hsum) = blockList idx α :=
  List.ext_getElem (by simp [blockList_length idx α hsum]) fun i hi _ ↦ by simp [blockSeq]

private lemma listProd_blockList_eq {R : Type*} [CommRing R] {N s : ℕ} (θ : R)
    (idx : Fin s → Fin N) (α : Fin s → ℕ) :
    ((blockList idx α).map fun i ↦ dunklOp N θ i).prod =
      (List.ofFn fun j : Fin s ↦ (dunklOp N θ (idx j)) ^ (α j)).prod := by
  rw [blockList, List.map_flatten, List.prod_flatten, List.map_ofFn, List.map_ofFn]
  congr 1; ext j; simp [Function.comp_def, List.map_replicate, List.prod_replicate]

private def rightCount {N k : ℕ} (seq : Fin k → Fin N) (t : Fin k) : ℕ :=
  (Finset.univ.filter fun t' : Fin k ↦ t ≤ t' ∧ seq t' = seq t).card

private def rightSet {N k : ℕ} (seq : Fin k → Fin N) : Finset (Fin k) :=
  Finset.univ.filter fun t ↦ rightCount seq t = 1

private def IsGenericWord {N s k : ℕ} (idx : Fin s → Fin N) (w : Fin k → Option (Fin N)) : Prop :=
  (∀ t : Fin k, ∀ j : Fin N, w t = some j → ∀ r : Fin s, j ≠ idx r) ∧
  (∀ t₁ t₂ : Fin k, ∀ j : Fin N, w t₁ = some j → w t₂ = some j → t₁ = t₂)

private instance {N s k : ℕ} (idx : Fin s → Fin N) (w : Fin k → Option (Fin N)) :
    Decidable (IsGenericWord idx w) :=
  inferInstanceAs (Decidable (
    (∀ t : Fin k, ∀ j : Fin N, w t = some j → ∀ r : Fin s, j ≠ idx r) ∧
    (∀ t₁ t₂ : Fin k, ∀ j : Fin N, w t₁ = some j → w t₂ = some j → t₁ = t₂)))

private lemma card_nonGeneric_with_diffCount_le {N s k : ℕ} (idx : Fin s → Fin N)
    (seq : Fin k → Fin N) (m : ℕ) :
    ((dunklPiChoices seq).filter
      (fun w ↦ dunklWordDiffCount (List.ofFn w) = m ∧ ¬ IsGenericWord idx w)).card ≤
      Nat.choose k m * (k * (s + k) * N ^ (m - 1)) := by
  classical
  let posSet (w : Fin k → Option (Fin N)) : Finset (Fin k) :=
    Finset.univ.filter fun t ↦ (w t).isSome
  rcases eq_or_ne m 0 with rfl | hm0
  · suffices h0 : ((dunklPiChoices seq).filter
        (fun w ↦ dunklWordDiffCount (List.ofFn w) = 0 ∧ ¬ IsGenericWord idx w)).card = 0 by
      simp [h0]
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro w _ ⟨hw0, hng⟩
    have hemp : posSet w = ∅ :=
      Finset.card_eq_zero.mp ((dunklWordPosSet_card_eq_diffCount w).trans hw0)
    have hnone : ∀ t : Fin k, w t = none := fun t ↦ by
      have : t ∉ posSet w := by simp [hemp]
      simpa [posSet, Option.not_isSome_iff_eq_none] using this
    exact hng ⟨fun t j hj ↦ by simp [hnone] at hj, fun t₁ _ j hj ↦ by simp [hnone] at hj⟩
  have hfiber : ∀ S ∈ (Finset.univ : Finset (Fin k)).powersetCard m,
      ((dunklPiChoices seq).filter (fun w ↦ posSet w = S ∧ ¬ IsGenericWord idx w)).card ≤
      k * (s + k) * N ^ (m - 1) := by
    intro S hS
    have hScard : S.card = m := (Finset.mem_powersetCard.mp hS).2
    have hmle : m ≤ k := by rw [← hScard]; exact (Finset.card_le_univ S).trans (by simp)
    let bad : Finset (S → Fin N) := Finset.univ.filter fun g ↦
      (∃ t : S, ∃ r : Fin s, g t = idx r) ∨ (∃ t₁ t₂ : S, t₁ ≠ t₂ ∧ g t₁ = g t₂)
    have hcard_le : ((dunklPiChoices seq).filter
          (fun w ↦ posSet w = S ∧ ¬ IsGenericWord idx w)).card ≤ bad.card := by
      refine Finset.card_le_card_of_injOn (fun w (t : S) ↦ (w t.1).getD (seq t.1)) ?_ ?_
      · intro w hw
        rcases Finset.mem_filter.mp hw with ⟨_, hpos, hng⟩
        refine Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩)
        by_contra hgood; simp only [not_or, not_exists, not_and] at hgood
        refine hng ⟨fun t j hj r ↦ ?_, fun t₁ t₂ j hj₁ hj₂ ↦ ?_⟩
        · have htS : t ∈ S := by rw [← hpos]; simp [posSet, hj]
          exact (show (w t).getD (seq t) = j by simp [hj]) ▸ hgood.1 ⟨t, htS⟩ r
        · have ht₁ : t₁ ∈ S := by rw [← hpos]; simp [posSet, hj₁]
          have ht₂ : t₂ ∈ S := by rw [← hpos]; simp [posSet, hj₂]
          by_contra hne
          exact hgood.2 ⟨t₁, ht₁⟩ ⟨t₂, ht₂⟩ (fun h ↦ hne (congrArg Subtype.val h))
            (by simp [hj₁, hj₂])
      · intro w₁ hw₁ w₂ hw₂ hEq
        have hp₁ : posSet w₁ = S := (Finset.mem_filter.mp hw₁).2.1
        have hp₂ : posSet w₂ = S := (Finset.mem_filter.mp hw₂).2.1
        ext t; by_cases htS : t ∈ S
        · rcases Option.isSome_iff_exists.mp
            (Finset.mem_filter.mp (hp₁ ▸ htS : t ∈ posSet w₁)).2 with ⟨j₁, hj₁⟩
          rcases Option.isSome_iff_exists.mp
            (Finset.mem_filter.mp (hp₂ ▸ htS : t ∈ posSet w₂)).2 with ⟨j₂, hj₂⟩
          have hval := congrFun hEq ⟨t, htS⟩
          simp only [hj₁, hj₂, Option.getD_some] at hval; rw [hj₁, hj₂, hval]
        · have h1 : w₁ t = none := by
            simpa [posSet, Option.not_isSome_iff_eq_none] using fun h ↦ htS (hp₁ ▸ h)
          have h2 : w₂ t = none := by
            simpa [posSet, Option.not_isSome_iff_eq_none] using fun h ↦ htS (hp₂ ▸ h)
          rw [h1, h2]
    have hfix : ∀ (t : S) (val : ({x : S // x ≠ t} → Fin N) → Fin N),
        (Finset.univ.filter fun g : S → Fin N ↦ g t = val (fun x ↦ g x.1)).card = N ^ (m - 1) := by
      intro t val
      let e : {g : S → Fin N // g t = val (fun x ↦ g x.1)} ≃ ({x : S // x ≠ t} → Fin N) :=
        { toFun := fun g x ↦ g.1 x.1
          invFun := fun h ↦ ⟨fun x ↦ if hx : x = t then val h else h ⟨x, hx⟩, by
            simp only [↓reduceDIte]; congr 1; ext x; simp [x.2]⟩
          left_inv := fun g ↦ by ext x; by_cases hx : x = t <;> simp [hx, g.2]
          right_inv := fun h ↦ by ext x; simp [x.2] }
      have hcard_c : Fintype.card {x : S // x ≠ t} = m - 1 := by
        have hsum := Fintype.card_subtype_compl (fun x : S ↦ x = t)
        simp only [Fintype.card_unique, Fintype.card_coe, hScard] at hsum; omega
      rw [← Fintype.card_subtype, Fintype.card_congr e, Fintype.card_fun, Fintype.card_fin, hcard_c]
    have hbad_sub : bad ⊆
        (Finset.univ.biUnion fun p : S × Fin s ↦
          Finset.univ.filter fun g : S → Fin N ↦ g p.1 = idx p.2) ∪
        (Finset.univ.biUnion fun p : S × S ↦
          if p.1 = p.2 then ∅ else Finset.univ.filter fun g : S → Fin N ↦ g p.1 = g p.2) := by
      intro g hg; rw [Finset.mem_filter] at hg; rw [Finset.mem_union]
      rcases hg.2 with ⟨t, r, htr⟩ | ⟨t₁, t₂, hne, h12⟩
      · exact Or.inl (Finset.mem_biUnion.mpr ⟨(t, r), Finset.mem_univ _, by simp [htr]⟩)
      · exact Or.inr (Finset.mem_biUnion.mpr ⟨(t₁, t₂), Finset.mem_univ _, by simp [hne, h12]⟩)
    have hbad_card : bad.card ≤ m * (s + m) * N ^ (m - 1) := by
      refine (Finset.card_le_card hbad_sub).trans ((Finset.card_union_le _ _).trans ?_)
      have h1 : (Finset.univ.biUnion fun p : S × Fin s ↦
          Finset.univ.filter fun g : S → Fin N ↦ g p.1 = idx p.2).card ≤ m * s * N ^ (m - 1) := by
        refine (Finset.card_biUnion_le).trans ?_
        have heq : ∀ p : S × Fin s, (Finset.univ.filter fun g : S → Fin N ↦ g p.1 = idx p.2).card =
            N ^ (m - 1) := fun p ↦ hfix p.1 (fun _ ↦ idx p.2)
        simp [heq, hScard]
      have h2 : (Finset.univ.biUnion fun p : S × S ↦
          if p.1 = p.2 then ∅ else Finset.univ.filter fun g : S → Fin N ↦ g p.1 = g p.2).card ≤
          m * m * N ^ (m - 1) := by
        refine (Finset.card_biUnion_le).trans ?_
        calc ∑ p : S × S, (if p.1 = p.2 then (∅ : Finset (S → Fin N))
                else Finset.univ.filter fun g : S → Fin N ↦ g p.1 = g p.2).card
            ≤ ∑ _p : S × S, N ^ (m - 1) := Finset.sum_le_sum fun p _ ↦ by
              split_ifs with hpeq
              · simp
              · exact (hfix p.1 (fun h ↦ h ⟨p.2, Ne.symm hpeq⟩)).le
          _ = m * m * N ^ (m - 1) := by simp [hScard]
      calc _ ≤ m * s * N ^ (m - 1) + m * m * N ^ (m - 1) := add_le_add h1 h2
        _ = m * (s + m) * N ^ (m - 1) := by ring
    exact hcard_le.trans (hbad_card.trans (Nat.mul_le_mul_right _
      (Nat.mul_le_mul hmle (Nat.add_le_add_left hmle s))))
  have hpart : (dunklPiChoices seq).filter
      (fun w ↦ dunklWordDiffCount (List.ofFn w) = m ∧ ¬ IsGenericWord idx w) ⊆
      ((Finset.univ : Finset (Fin k)).powersetCard m).biUnion fun S ↦
        (dunklPiChoices seq).filter (fun w ↦ posSet w = S ∧ ¬ IsGenericWord idx w) := fun w hw ↦ by
    rcases Finset.mem_filter.mp hw with ⟨hwpi, hwc, hng⟩
    exact Finset.mem_biUnion.mpr ⟨posSet w,
      Finset.mem_powersetCard.mpr
        ⟨Finset.subset_univ _, (dunklWordPosSet_card_eq_diffCount w).trans hwc⟩,
      Finset.mem_filter.mpr ⟨hwpi, rfl, hng⟩⟩
  refine (Finset.card_le_card hpart).trans ((Finset.card_biUnion_le).trans ?_)
  refine (Finset.sum_le_sum hfiber).trans_eq (by simp)

private lemma blockSeq_mem {N s k : ℕ} (idx : Fin s → Fin N) (α : Fin s → ℕ)
    (hsum : ∑ j : Fin s, α j = k) (t : Fin k) : ∃ r : Fin s, blockSeq idx α hsum t = idx r := by
  have hmem : blockSeq idx α hsum t ∈ blockList idx α := List.get_mem _ _
  rw [blockList, List.mem_flatten] at hmem
  rcases hmem with ⟨l, hl, hxl⟩; rw [List.mem_ofFn] at hl
  rcases hl with ⟨r, rfl⟩; exact ⟨r, List.eq_of_mem_replicate hxl⟩

private lemma rightCount_eq_one_drop {N k : ℕ} (seq : Fin k → Fin N) (t0 : Fin k)
    (hright : rightCount seq t0 = 1) : ∀ t' : Fin k, t0.1 + 1 ≤ t'.1 → seq t' ≠ seq t0 := by
  intro t' ht' heq
  have hcard2 : 1 < rightCount seq t0 := Finset.one_lt_card.mpr
    ⟨t0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl, rfl⟩,
     t', Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.le_def.mpr (by omega), heq⟩,
     fun h ↦ by subst h; omega⟩
  omega

private lemma blockList_exists_rightmost {N s k : ℕ} (idx : Fin s → Fin N)
    (α : Fin s → ℕ) (hpos : ∀ j : Fin s, 0 < α j) (hsum : ∑ j : Fin s, α j = k) (r : Fin s) :
    ∃ t0 : Fin k, blockSeq idx α hsum t0 = idx r ∧
      ∀ t' : Fin k, t0.1 + 1 ≤ t'.1 → blockSeq idx α hsum t' ≠ idx r := by
  have hr_mem : idx r ∈ List.ofFn (blockSeq idx α hsum) := by
    rw [list_ofFn_blockSeq, blockList, List.mem_flatten]
    exact ⟨List.replicate (α r) (idx r), List.mem_ofFn.mpr ⟨r, rfl⟩,
      List.mem_replicate.mpr ⟨(hpos r).ne', rfl⟩⟩
  rcases List.mem_ofFn.mp hr_mem with ⟨t, ht⟩
  let S : Finset (Fin k) := Finset.univ.filter fun u : Fin k ↦ blockSeq idx α hsum u = idx r
  have hSne : S.Nonempty := ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht⟩⟩
  refine ⟨S.max' hSne, (Finset.mem_filter.mp (S.max'_mem hSne)).2, fun t' ht' heq ↦ ?_⟩
  exact absurd (Fin.le_def.mp (S.le_max' t' (Finset.mem_filter.mpr ⟨Finset.mem_univ _, heq⟩)))
    (by omega)

private lemma msymm_generic_word_eval_right_none {N s k : ℕ} (idx : Fin s → Fin N)
    (hidx : Function.Injective idx) (α : Fin s → ℕ)
    (hpos : ∀ j : Fin s, 0 < α j) (hsum : ∑ j : Fin s, α j = k)
    (μ : k.Partition) (hμ_len : μ.parts.card ≤ s)
    (w : Fin k → Option (Fin N)) (hw : IsGenericWord idx w)
    (hright_none : ∀ t ∈ rightSet (blockSeq idx α hsum), w t = none) :
    dunklEvalWord (blockSeq idx α hsum) w (msymm (Fin N) ℝ μ) =
      if μ = partitionOfPosComp α hpos hsum then
        ∏ t : Fin k, match w t with
          | none => (dunklLeftCount (blockSeq idx α hsum) t : ℝ) | some _ => 1
      else 0 := by
  let seq := blockSeq idx α hsum
  have hseq_mem : ∀ t : Fin k, ∃ r : Fin s, seq t = idx r := blockSeq_mem idx α hsum
  have hsum_supp : dunklEvalWord seq w (msymm (Fin N) ℝ μ) =
      ∑ m ∈ (msymm (Fin N) ℝ μ).support, dunklEvalWord seq w (monomial m (1 : ℝ)) := by
    rw [dunklEvalWord_def]; conv_lhs => rw [(msymm (Fin N) ℝ μ).as_sum, map_sum, map_sum]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    rw [← mul_one ((msymm (Fin N) ℝ μ).coeff m), ← smul_eq_mul, ← smul_monomial,
      coeff_msymm_one_of_mem hm, one_smul]; rfl
  rw [hsum_supp]
  have hterm_eval : ∀ m ∈ (msymm (Fin N) ℝ μ).support,
      dunklEvalWord seq w (monomial m (1 : ℝ)) =
      if m = ∑ t : Fin k, Finsupp.single (seq t) 1 then
        ∏ t : Fin k, match w t with | none => (dunklLeftCount seq t : ℝ) | some _ => 1
      else 0 := by
    intro m hm
    by_cases hcover : ∀ r : Fin s, 0 < m (idx r)
    · have hdeg := degree_mem_msymm hm
      have hwp : TauCeti.weightPartition m hdeg = μ := by
        by_contra hne; have hc := TauCeti.coeff_msymm ℝ μ hdeg
        rw [ite_eq_right hne] at hc; exact absurd hc (mem_support_iff.mp hm)
      have hm_supp_card : m.support.card ≤ s := by
        have := congrArg Multiset.card (TauCeti.weightPartition_parts m hdeg)
        rw [hwp, Multiset.card_map, Finset.card_val] at this; omega
      have himg_eq : Finset.univ.image idx = m.support :=
        Finset.eq_of_subset_of_card_le
          (fun x hx ↦ by rcases Finset.mem_image.mp hx with ⟨r, _, rfl⟩
                         exact Finsupp.mem_support_iff.mpr (hcover r).ne')
          (hm_supp_card.trans_eq (by rw [Finset.card_image_of_injective _ hidx]; simp))
      have hm_zero : ∀ t : Fin k, ∀ j : Fin N, w t = some j → m j = 0 := fun t j hj ↦ by
        by_contra hmj
        rcases Finset.mem_image.mp (himg_eq ▸ Finsupp.mem_support_iff.mpr hmj) with ⟨r, _, hr⟩
        exact hw.1 t j hj r hr.symm
      exact dunklEvalWord_generic_monomial seq w (fun t j hj ↦
        ⟨fun t' ↦ by rcases hseq_mem t' with ⟨r, hr⟩; rw [hr]; exact hw.1 t j hj r,
          fun t' ht' ↦ hw.2 t' t j ht' hj⟩) m hm_zero
    · push Not at hcover; rcases hcover with ⟨r, hr0⟩
      have hm0 : m (idx r) = 0 := Nat.eq_zero_of_le_zero hr0
      rcases blockList_exists_rightmost idx α hpos hsum r with ⟨t0, ht0_eq, ht0_right⟩
      have hright_card : t0 ∈ rightSet seq := by
        rw [rightSet, Finset.mem_filter]
        refine ⟨Finset.mem_univ _, Finset.card_eq_one.mpr ⟨t0, ?_⟩⟩
        ext u; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        refine ⟨fun ⟨hu, hueq⟩ ↦ ?_, fun h ↦ h ▸ ⟨le_rfl, rfl⟩⟩
        by_contra hne; have hlt := Fin.le_def.mp hu
        exact ht0_right u
          (by have : u.1 ≠ t0.1 := fun h ↦ hne (Fin.ext h); omega) (hueq.trans ht0_eq)
      have hw_t0 : w t0 = none := hright_none t0 hright_card
      have hnot_vars :
          idx r ∉ dunklWordVars ((List.ofFn fun t : Fin k ↦ (seq t, w t)).drop (t0.1 + 1)) := by
        intro hmem; rw [show t0.1 + 1 = k - (k - (t0.1 + 1)) by omega] at hmem
        rcases dunklWordVars_drop_mem seq w (k - (t0.1 + 1)) (Nat.sub_le _ _) (idx r) hmem
          with ⟨t', ht', hseq' | hw'⟩
        · exact ht0_right t' (by omega) hseq'.symm
        · exact hw.1 t' (idx r) hw' r rfl
      have hzero_term : dunklEvalWord seq w (monomial m (1 : ℝ)) = 0 := by
        rw [dunklEvalWord_def, split_dunklApplyWord_at seq w t0, show seq t0 = idx r from ht0_eq,
          hw_t0]
        have hkill_mon : killVar (idx r) (monomial m (1 : ℝ)) = monomial m (1 : ℝ) := by
          rw [killVar_monomial, ite_eq_left hm0]
        have hkill_inner : dunklElemStep (idx r) none
            (dunklApplyWord ((List.ofFn fun t : Fin k ↦ (seq t, w t)).drop (t0.1 + 1))
              (monomial m (1 : ℝ))) = 0 := by
          rw [dunklElemStep_none, ← hkill_mon, ← killVar_dunklApplyWord_of_notMem _ hnot_vars,
            pderiv_killVar_self]
        rw [hkill_inner, map_zero, map_zero]
      have hne_target : m ≠ ∑ t : Fin k, Finsupp.single (seq t) 1 := fun heq ↦ by
        have h1 := congrArg (fun f : Fin N →₀ ℕ ↦ f (idx r)) heq
        rw [hm0, finset_sum_apply_finsupp] at h1
        have hle1 : 1 ≤ ∑ t : Fin k, (Finsupp.single (seq t) 1) (idx r) :=
          calc 1 = (Finsupp.single (seq t0) 1) (idx r) := by
                rw [show seq t0 = idx r from ht0_eq, Finsupp.single_eq_same]
            _ ≤ ∑ t : Fin k, (Finsupp.single (seq t) 1) (idx r) :=
                Finset.single_le_sum (f := fun t : Fin k ↦ (Finsupp.single (seq t) 1) (idx r))
                  (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ t0)
        omega
      rw [hzero_term, ite_eq_right hne_target]
  rw [Finset.sum_congr rfl hterm_eval]
  let target : Fin N →₀ ℕ := ∑ t : Fin k, Finsupp.single (seq t) 1
  have htarget_deg : target.degree = k := by
    rw [Finsupp.degree_eq_weight_one, map_sum]
    simp [← Finsupp.degree_eq_weight_one, Finsupp.degree_single]
  have htarget_wp :
      TauCeti.weightPartition target htarget_deg = partitionOfPosComp α hpos hsum := by
    refine Nat.Partition.ext ?_; rw [TauCeti.weightPartition_parts, partitionOfPosComp_parts]
    have hsupp_eq : target.support = Finset.univ.image idx := by
      ext x
      simp only [Finsupp.mem_support_iff, ne_eq, Finset.mem_image, Finset.mem_univ, true_and]
      change (∑ t : Fin k, Finsupp.single (seq t) 1) x ≠ 0 ↔ _; rw [finset_sum_apply_finsupp]
      refine ⟨fun hne ↦ by
        by_contra hnex; push Not at hnex; apply hne
        exact Finset.sum_eq_zero fun t _ ↦ by
          rcases hseq_mem t with ⟨r, hr⟩; rw [hr, Finsupp.single_eq_of_ne (Ne.symm (hnex r))],
        fun ⟨r, hr⟩ ↦ by
          subst hr; rcases blockList_exists_rightmost idx α hpos hsum r with ⟨t0, ht0_eq, _⟩
          exact (lt_of_lt_of_le
            (by rw [show seq t0 = idx r from ht0_eq, Finsupp.single_eq_same]; omega)
            (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ t0))).ne'⟩
    rw [hsupp_eq, Finset.image_val, Multiset.dedup_eq_self.mpr
      ((Finset.univ : Finset (Fin s)).nodup.map hidx), Multiset.map_map]
    refine Multiset.map_congr rfl fun r _ ↦ ?_
    change (∑ t : Fin k, Finsupp.single (seq t) 1) (idx r) = α r
    rw [finset_sum_apply_finsupp]; simp_rw [Finsupp.single_apply]
    rw [← list_ofFn_count, list_ofFn_blockSeq, blockList, List.count_flatten, List.map_ofFn]
    simp only [Function.comp_def]; rw [List.sum_ofFn, Finset.sum_eq_single r]
    · simp
    · intro r' _ hr'; simp [List.count_replicate, hidx.ne hr']
    · intro hr; exact absurd (Finset.mem_univ r) hr
  by_cases hμ : μ = partitionOfPosComp α hpos hsum
  · rw [ite_eq_left hμ]
    have hmem_t : target ∈ (msymm (Fin N) ℝ μ).support := by
      rw [mem_support_iff, TauCeti.coeff_msymm ℝ μ htarget_deg,
        ite_eq_left (htarget_wp.trans hμ.symm)]
      exact one_ne_zero
    rw [Finset.sum_eq_single target]
    · exact ite_eq_left (rfl : target = target)
    · intro m _ hm_ne; exact ite_eq_right hm_ne
    · intro hm_nmem; exact absurd hmem_t hm_nmem
  · rw [ite_eq_right hμ]
    refine Finset.sum_eq_zero fun m hm ↦ ite_eq_right fun hmeq ↦ hμ ?_
    have hdeg := degree_mem_msymm hm
    have hwp : TauCeti.weightPartition m hdeg = μ := by
      by_contra hne; have hc := TauCeti.coeff_msymm ℝ μ hdeg
      rw [ite_eq_right hne] at hc; exact absurd hc (mem_support_iff.mp hm)
    subst hmeq; exact hwp.symm.trans htarget_wp

private lemma msymm_generic_word_eval {N s k : ℕ} (idx : Fin s → Fin N)
    (hidx : Function.Injective idx) (α : Fin s → ℕ)
    (hpos : ∀ j : Fin s, 0 < α j) (hsum : ∑ j : Fin s, α j = k)
    (μ : k.Partition) (hμ_len : μ.parts.card ≤ s)
    (w : Fin k → Option (Fin N)) (hw : IsGenericWord idx w) :
    dunklEvalWord (blockSeq idx α hsum) w (msymm (Fin N) ℝ μ) =
      if μ = partitionOfPosComp α hpos hsum then
        if ∀ t ∈ rightSet (blockSeq idx α hsum), w t = none then
          ∏ t : Fin k, match w t with
            | none => (dunklLeftCount (blockSeq idx α hsum) t : ℝ) | some _ => 1
        else 0
      else 0 := by
  let seq := blockSeq idx α hsum
  have hseq_mem : ∀ t : Fin k, ∃ r : Fin s, seq t = idx r := blockSeq_mem idx α hsum
  by_cases hright_none : ∀ t ∈ rightSet seq, w t = none
  · rw [msymm_generic_word_eval_right_none idx hidx α hpos hsum μ hμ_len w hw hright_none,
      ite_eq_left hright_none]
  · have hr_neg := hright_none; push Not at hr_neg
    rcases hr_neg with ⟨t0, ht0_mem, ht0_ne⟩
    cases hwt0 : w t0 with
    | none => exact absurd hwt0 ht0_ne
    | some j =>
      have hright_drop := rightCount_eq_one_drop seq t0 (Finset.mem_filter.mp ht0_mem).2
      have hi_not :
          seq t0 ∉ dunklWordVars ((List.ofFn fun t : Fin k ↦ (seq t, w t)).drop (t0.1 + 1)) := by
        intro hmem; rw [show t0.1 + 1 = k - (k - (t0.1 + 1)) by omega] at hmem
        rcases dunklWordVars_drop_mem seq w (k - (t0.1 + 1)) (Nat.sub_le _ _) (seq t0) hmem with
          ⟨t', ht', hseq' | hw'⟩
        · exact hright_drop t' (by omega) hseq'.symm
        · rcases hseq_mem t0 with ⟨r, hr⟩; rw [hr] at hw'; exact hw.1 t' (idx r) hw' r rfl
      have hj_not :
          j ∉ dunklWordVars ((List.ofFn fun t : Fin k ↦ (seq t, w t)).drop (t0.1 + 1)) := by
        intro hmem; rw [show t0.1 + 1 = k - (k - (t0.1 + 1)) by omega] at hmem
        rcases dunklWordVars_drop_mem seq w (k - (t0.1 + 1)) (Nat.sub_le _ _) j hmem with
          ⟨t', ht', hseq' | hw'⟩
        · rcases hseq_mem t' with ⟨r, hr⟩; exact hw.1 t0 j hwt0 r (hseq'.trans hr)
        · have := hw.2 t' t0 j hw' hwt0; subst this; omega
      have hzero_mid : dunklElemStep (seq t0) (w t0)
          (dunklApplyWord ((List.ofFn fun t : Fin k ↦ (seq t, w t)).drop (t0.1 + 1))
            (msymm (Fin N) ℝ μ)) = 0 := by
        rw [hwt0, dunklElemStep_some]
        have hij : seq t0 ≠ j := by
          rcases hseq_mem t0 with ⟨r, hr⟩; rw [hr]; exact (hw.1 t0 j hwt0 r).symm
        symm; refine eq_divDiff_of_mul_eq hij ?_
        rw [mul_zero, swapVar_dunklApplyWord_of_notMem _ hi_not hj_not, swapVar_apply,
          msymm_isSymmetric (Fin N) ℝ μ (Equiv.swap (seq t0) j), sub_self]
      rw [dunklEvalWord_def, split_dunklApplyWord_at seq w t0, hzero_mid, map_zero, map_zero]
      by_cases hμ : μ = partitionOfPosComp α hpos hsum
      · rw [ite_eq_left hμ, ite_eq_right hright_none]
      · rw [ite_eq_right hμ]

private lemma dunklMonomialCoeff_eq_sum_words {N s k : ℕ} (θ : ℝ)
    (idx : Fin s → Fin N) (α : Fin s → ℕ) (hsum : ∑ j : Fin s, α j = k) (μ : k.Partition) :
    dunklMonomialCoeff N θ idx α μ =
      ∑ w ∈ dunklPiChoices (blockSeq idx α hsum),
        θ ^ dunklWordDiffCount (List.ofFn w) *
          dunklEvalWord (blockSeq idx α hsum) w (msymm (Fin N) ℝ μ) := by
  have hprod : (List.ofFn fun j : Fin s ↦ (dunklOp N θ (idx j)) ^ (α j)).prod =
      (List.ofFn fun t : Fin k ↦ dunklOp N θ (blockSeq idx α hsum t)).prod := by
    rw [← listProd_blockList_eq, ← list_ofFn_blockSeq idx α hsum, List.map_ofFn]; rfl
  rw [dunklMonomialCoeff_def, hprod, listProd_dunklOp_eq_sum, map_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by simp [dunklEvalWord_def, smul_eq_C_mul]

private lemma prod_stepChoices_weight {N k : ℕ} (seq : Fin k → Fin N) (c : ℝ) :
    ∏ t : Fin k, (1 + ((dunklStepChoices (seq t)).erase none).card * c) =
      ∑ w ∈ dunklPiChoices seq, c ^ dunklWordDiffCount (List.ofFn w) := by
  classical
  have hfac (t : Fin k) : ∑ o ∈ dunklStepChoices (seq t), (if o.isSome then c else 1) =
      1 + ((dunklStepChoices (seq t)).erase none).card * c := by
    rw [← Finset.add_sum_erase _ _ (none_mem_dunklStepChoices (seq t))]
    simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte]; congr 1
    rw [Finset.sum_congr rfl fun o ho ↦ ?_, Finset.sum_const, nsmul_eq_mul]
    cases o with | none => exact absurd rfl (Finset.ne_of_mem_erase ho) | some _ => rfl
  rw [dunklPiChoices_def, ← Finset.prod_congr rfl fun t _ ↦ hfac t, Finset.prod_univ_sum
    (fun t : Fin k ↦ dunklStepChoices (seq t)) (fun _ o ↦ if o.isSome then c else 1)]
  exact Finset.sum_congr rfl fun w _ ↦ by
    rw [← dunklWordPosSet_card_eq_diffCount w, Finset.prod_ite, Finset.prod_const_one, mul_one,
      Finset.prod_const]

/-! ### 3. Uniform Bounds and High-Temperature Limits -/

/-- Uniform polynomial bound on `|MvPolynomial.dunklMonomialCoeff N θ idx α μ|` valid for all
$N, \theta \in \mathbb{R}$, arbitrary index maps `idx`, and every partition `μ` of $k$. -/
theorem dunklMonomialCoeff_bound {N s k : ℕ} (θ : ℝ) (idx : Fin s → Fin N)
    (α : Fin s → ℕ) (hsum : ∑ j : Fin s, α j = k) (μ : k.Partition) :
    |dunklMonomialCoeff N θ idx α μ| ≤ ((2 * k * k : ℝ) * (1 + (N : ℝ) * |θ|)) ^ k := by
  let seq := blockSeq idx α hsum
  rw [dunklMonomialCoeff_eq_sum_words θ idx α hsum μ]
  have hle_prod : ∏ t : Fin k, (1 + ((dunklStepChoices (seq t)).erase none).card * |θ|) ≤
      (1 + (N : ℝ) * |θ|) ^ k := by
    refine (Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun t _ ↦ ?_).trans_eq
      (by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin])
    have hcard : ((dunklStepChoices (seq t)).erase none).card ≤ N := by
      rw [show (dunklStepChoices (seq t)).erase none = (Finset.univ.erase (seq t)).image some by
        ext o; cases o <;> simp [dunklStepChoices_def],
        Finset.card_image_of_injective _ (Option.some_injective (Fin N))]
      exact (Finset.card_le_univ _).trans_eq (by simp)
    gcongr
  calc |∑ w ∈ dunklPiChoices seq,
          θ ^ dunklWordDiffCount (List.ofFn w) * dunklEvalWord seq w (msymm (Fin N) ℝ μ)|
      ≤ ∑ w ∈ dunklPiChoices seq,
          |θ ^ dunklWordDiffCount (List.ofFn w) * dunklEvalWord seq w (msymm (Fin N) ℝ μ)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ w ∈ dunklPiChoices seq, |θ| ^ dunklWordDiffCount (List.ofFn w) * ((2 * k * k : ℝ) ^ k) :=
        Finset.sum_le_sum fun w _ ↦ by
          rw [abs_mul, abs_pow, dunklEvalWord_def]
          exact mul_le_mul_of_nonneg_left
            (abs_eval_zero_dunklApplyWord_msymm_le μ _ (by simp)) (by positivity)
    _ = (∑ w ∈ dunklPiChoices seq, |θ| ^ dunklWordDiffCount (List.ofFn w)) *
          ((2 * k * k : ℝ) ^ k) :=
        (Finset.sum_mul _ _ _).symm
    _ ≤ (1 + (N : ℝ) * |θ|) ^ k * ((2 * k * k : ℝ) ^ k) :=
        mul_le_mul_of_nonneg_right
          ((prod_stepChoices_weight seq |θ|).symm ▸ hle_prod) (by positivity)
    _ = ((2 * k * k : ℝ) * (1 + (N : ℝ) * |θ|)) ^ k := by rw [← mul_pow, mul_comm]

private lemma sum_nonGeneric_bound {N s k : ℕ} (hN : 1 ≤ N) {θ : ℝ} (hθ : 0 ≤ θ)
    (idx : Fin s → Fin N) (seq : Fin k → Fin N) (C : ℝ) (hC : 0 ≤ C)
    (G : (Fin k → Option (Fin N)) → ℝ)
    (hf : ∀ w ∈ dunklPiChoices seq, ¬ IsGenericWord idx w → |G w| ≤ C) :
    |∑ w ∈ (dunklPiChoices seq).filter (fun w ↦ ¬ IsGenericWord idx w),
      θ ^ dunklWordDiffCount (List.ofFn w) * G w| ≤
      ((k * (s + k) : ℝ) * C * (1 + (N : ℝ) * θ) ^ k) / (N : ℝ) := by
  classical
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hmid :
      ∑ w ∈ (dunklPiChoices seq).filter (fun w ↦ ¬ IsGenericWord idx w),
        θ ^ dunklWordDiffCount (List.ofFn w) * C ≤
      ∑ m ∈ Finset.range (k + 1), if m = 0 then (0 : ℝ) else
        ((Nat.choose k m * (k * (s + k) * N ^ (m - 1)) : ℕ) : ℝ) * θ ^ m * C := by
    have hfib :
        ∑ w ∈ (dunklPiChoices seq).filter (fun w ↦ ¬ IsGenericWord idx w),
          θ ^ dunklWordDiffCount (List.ofFn w) * C =
        ∑ m ∈ Finset.range (k + 1), ∑ w ∈ (dunklPiChoices seq).filter
            (fun w ↦ ¬ IsGenericWord idx w ∧ dunklWordDiffCount (List.ofFn w) = m),
            θ ^ m * C := by
      rw [← Finset.sum_fiberwise_of_maps_to (g := fun w ↦ dunklWordDiffCount (List.ofFn w))
        (fun w _ ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le (by
          rw [← dunklWordPosSet_card_eq_diffCount w]
          exact (Finset.card_le_univ _).trans_eq (Fintype.card_fin k))))]
      refine Finset.sum_congr rfl fun m _ ↦ ?_; rw [Finset.filter_filter]
      exact Finset.sum_congr rfl fun w hw ↦ by rw [(Finset.mem_filter.mp hw).2.2]
    rw [hfib]; refine Finset.sum_le_sum fun m _ ↦ ?_
    rw [show (dunklPiChoices seq).filter
          (fun w ↦ ¬ IsGenericWord idx w ∧ dunklWordDiffCount (List.ofFn w) = m) =
        (dunklPiChoices seq).filter
          (fun w ↦ dunklWordDiffCount (List.ofFn w) = m ∧ ¬ IsGenericWord idx w) by
      ext w; simp [and_comm], Finset.sum_const, nsmul_eq_mul, ← mul_assoc]
    rcases eq_or_ne m 0 with rfl | hm0
    · simp only [↓reduceIte]
      have hcard0 : ((dunklPiChoices seq).filter
          (fun w ↦ dunklWordDiffCount (List.ofFn w) = 0 ∧ ¬ IsGenericWord idx w)).card = 0 := by
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro w _ ⟨hw0, hng⟩
        have hemp : (Finset.univ.filter fun t : Fin k ↦ (w t).isSome) = ∅ :=
          Finset.card_eq_zero.mp ((dunklWordPosSet_card_eq_diffCount w).trans hw0)
        have hnone : ∀ t : Fin k, w t = none := fun t ↦ by
          have : t ∉ Finset.univ.filter fun u : Fin k ↦ (w u).isSome :=
            hemp ▸ Finset.notMem_empty t
          simpa [Option.not_isSome_iff_eq_none] using this
        exact hng ⟨fun t j hj ↦ by simp [hnone] at hj, fun t₁ _ j hj ↦ by simp [hnone] at hj⟩
      simp [hcard0]
    · simp only [hm0, ↓reduceIte]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (by exact_mod_cast card_nonGeneric_with_diffCount_le idx seq m) (by positivity)) hC
  have hterm_le : ∀ m ∈ Finset.range (k + 1),
      (if m = 0 then (0 : ℝ) else
        ((Nat.choose k m * (k * (s + k) * N ^ (m - 1)) : ℕ) : ℝ) * θ ^ m * C) ≤
        ((k * (s + k) : ℝ) * C * ((Nat.choose k m : ℝ) * ((N : ℝ) * θ) ^ m)) *
          (N : ℝ)⁻¹ := fun m _ ↦ by
    rcases eq_or_ne m 0 with rfl | hm0
    · simp only [↓reduceIte]; positivity
    · simp only [hm0, ↓reduceIte]; push_cast
      have hNpow : ((N : ℝ) ^ (m - 1)) = ((N : ℝ) ^ m) * (N : ℝ)⁻¹ := by
        rw [← div_eq_mul_inv, eq_div_iff hNpos.ne', ← pow_succ,
          Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hm0)]
      rw [hNpow, mul_pow]; exact le_of_eq (by ring)
  have hbin_sum :
      ∑ m ∈ Finset.range (k + 1),
        ((k * (s + k) : ℝ) * C * ((Nat.choose k m : ℝ) * ((N : ℝ) * θ) ^ m)) * (N : ℝ)⁻¹ =
      ((k * (s + k) : ℝ) * C * (1 + (N : ℝ) * θ) ^ k) / (N : ℝ) := by
    rw [← Finset.sum_mul, ← Finset.mul_sum, div_eq_mul_inv]; congr 2
    have hbin := add_pow ((N : ℝ) * θ) (1 : ℝ) k; rw [add_comm] at hbin
    simpa [one_pow, mul_one, mul_comm ((Nat.choose k _ : ℝ))] using hbin.symm
  calc |∑ w ∈ (dunklPiChoices seq).filter (fun w ↦ ¬ IsGenericWord idx w),
          θ ^ dunklWordDiffCount (List.ofFn w) * G w|
      ≤ ∑ w ∈ (dunklPiChoices seq).filter (fun w ↦ ¬ IsGenericWord idx w),
          θ ^ dunklWordDiffCount (List.ofFn w) * C :=
        (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun w hw ↦ by
          rw [abs_mul, abs_pow, abs_of_nonneg hθ]
          exact mul_le_mul_of_nonneg_left
            (hf w (Finset.mem_filter.mp hw).1 (Finset.mem_filter.mp hw).2) (by positivity))
    _ ≤ _ := hmid
    _ ≤ _ := (Finset.sum_le_sum hterm_le).trans_eq hbin_sum

private lemma highTemp_bound_exists {θ : ℕ → ℝ} {γ : ℝ}
    (hlim : Filter.Tendsto (fun N : ℕ ↦ (N : ℝ) * θ N) Filter.atTop (nhds γ)) :
    ∃ M : ℝ, 0 < M ∧ ∃ N1 : ℕ, ∀ N ≥ N1, 1 + (N : ℝ) * θ N ≤ M := by
  rcases Metric.tendsto_atTop.mp hlim 1 zero_lt_one with ⟨N1, hN1⟩
  refine ⟨1 + |γ| + 1, by positivity, N1, fun N hN ↦ ?_⟩
  have := abs_lt.mp (hN1 N hN); have := le_abs_self γ; linarith

/-- Off-diagonal $O(1/N)$ bound for `MvPolynomial.dunklMonomialCoeff` when `μ.parts.card ≤ s`
and `μ ≠ partitionOfPosComp α`. -/
theorem dunklMonomialCoeff_offDiag_bound {N s k : ℕ} (hN : 1 ≤ N) {θ : ℝ} (hθ : 0 ≤ θ)
    (idx : Fin s → Fin N) (hidx : Function.Injective idx) (α : Fin s → ℕ)
    (hpos : ∀ j : Fin s, 0 < α j) (hsum : ∑ j : Fin s, α j = k)
    (μ : k.Partition) (hμ_len : μ.parts.card ≤ s) (hμ_ne : μ ≠ partitionOfPosComp α hpos hsum) :
    |dunklMonomialCoeff N θ idx α μ| ≤
      ((k * (s + k) : ℝ) * (2 * k * k : ℝ) ^ k * (1 + (N : ℝ) * θ) ^ k) / (N : ℝ) := by
  classical
  let seq := blockSeq idx α hsum
  rw [dunklMonomialCoeff_eq_sum_words θ idx α hsum μ,
    ← Finset.sum_filter_add_sum_filter_not _ (fun w ↦ ¬ IsGenericWord idx w)]
  have hz : ∑ w ∈ (dunklPiChoices seq).filter (fun w ↦ ¬¬ IsGenericWord idx w),
      θ ^ dunklWordDiffCount (List.ofFn w) * dunklEvalWord seq w (msymm (Fin N) ℝ μ) = 0 :=
    Finset.sum_eq_zero fun w hw ↦ by
      have hw' := (Finset.mem_filter.mp hw).2; push Not at hw'
      rw [msymm_generic_word_eval idx hidx α hpos hsum μ hμ_len w hw', ite_eq_right hμ_ne, mul_zero]
  rw [hz, add_zero]
  exact sum_nonGeneric_bound hN hθ idx seq ((2 * k * k : ℝ) ^ k) (by positivity)
    (fun w ↦ dunklEvalWord seq w (msymm (Fin N) ℝ μ))
    (fun w _ _ ↦ by
      rw [dunklEvalWord_def]; exact abs_eval_zero_dunklApplyWord_msymm_le μ _ (by simp))

/-- Uniform off-diagonal $O(1/N) \to 0$ convergence for `dunklMonomialCoeff` under
$N \theta(N) \to \gamma$. -/
theorem dunklMonomialCoeff_offDiag_tendsto_zero {s k : ℕ} {θ : ℕ → ℝ} (hθ : ∀ N, 0 ≤ θ N)
    {γ : ℝ} (hlim : Filter.Tendsto (fun N : ℕ ↦ (N : ℝ) * θ N) Filter.atTop (nhds γ))
    (α : Fin s → ℕ) (hpos : ∀ j : Fin s, 0 < α j) (hsum : ∑ j : Fin s, α j = k)
    (μ : k.Partition) (hμ_len : μ.parts.card ≤ s) (hμ_ne : μ ≠ partitionOfPosComp α hpos hsum) :
    ∀ ε > 0, ∃ N0 : ℕ, ∀ N ≥ N0, ∀ (idx : Fin s → Fin N), Function.Injective idx →
      |dunklMonomialCoeff N (θ N) idx α μ| < ε := by
  intro ε hε; obtain ⟨M, _, N1, hN1⟩ := highTemp_bound_exists hlim
  let C : ℝ := (k * (s + k) : ℝ) * (2 * k * k : ℝ) ^ k * M ^ k
  obtain ⟨N2, hN2⟩ := exists_nat_gt (C / ε)
  refine ⟨max 1 (max N1 N2), fun N hN idx hidx ↦ ?_⟩
  have hN_ge1 : 1 ≤ N := le_trans (le_max_left _ _) hN
  have hN_geN1 : N1 ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hN
  have hN_geN2 : N2 ≤ N := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hN
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN_ge1
  have hMle : (1 + (N : ℝ) * θ N) ^ k ≤ M ^ k :=
    pow_le_pow_left₀ (by have := hθ N; positivity) (hN1 N hN_geN1) k
  have hCdiv : C / (N : ℝ) < ε := (div_lt_iff₀ hNpos).mpr
    (by rw [mul_comm]; exact (div_lt_iff₀ hε).mp (lt_of_lt_of_le hN2 (Nat.cast_le.mpr hN_geN2)))
  have hleC : (k : ℝ) * (s + k) * (2 * k * k : ℝ) ^ k * (1 + (N : ℝ) * θ N) ^ k ≤ C := by
    dsimp [C]; gcongr
  have hbd := dunklMonomialCoeff_offDiag_bound hN_ge1 (hθ N) idx hidx α hpos hsum μ hμ_len hμ_ne
  exact hbd.trans_lt ((div_le_div_of_nonneg_right hleC hNpos.le).trans_lt hCdiv)

private lemma blockList_count_idx {N s k : ℕ} (idx : Fin s → Fin N)
    (hidx : Function.Injective idx) (α : Fin s → ℕ) (hsum : ∑ j : Fin s, α j = k) (r : Fin s) :
    (Finset.univ.filter fun t : Fin k ↦ blockSeq idx α hsum t = idx r).card = α r := by
  rw [Finset.card_filter, ← list_ofFn_count, list_ofFn_blockSeq, blockList, List.count_flatten,
    List.map_ofFn]
  simp only [Function.comp_def]; rw [List.sum_ofFn, Finset.sum_eq_single r]
  · simp
  · intro r' _ hr'; simp [List.count_replicate, hidx.ne hr']
  · intro hr; exact absurd (Finset.mem_univ r) hr

private lemma blockList_rightmost_finset {N s k : ℕ} (idx : Fin s → Fin N)
    (hidx : Function.Injective idx) (α : Fin s → ℕ) (hpos : ∀ j : Fin s, 0 < α j)
    (hsum : ∑ j : Fin s, α j = k) :
    ∃ f : Fin s → Fin k,
      (∀ r : Fin s, f r ∈ rightSet (blockSeq idx α hsum)) ∧
      (∀ t ∈ rightSet (blockSeq idx α hsum), ∃ r : Fin s, f r = t) ∧
      Function.Injective f ∧
      (∀ r : Fin s, dunklLeftCount (blockSeq idx α hsum) (f r) = α r) := by
  let seq := blockSeq idx α hsum
  choose f hf_eq hf_right using fun r ↦ blockList_exists_rightmost idx α hpos hsum r
  have hf_mem (r : Fin s) : f r ∈ rightSet seq := by
    rw [rightSet, Finset.mem_filter]; refine ⟨Finset.mem_univ _, Finset.card_eq_one.mpr ⟨f r, ?_⟩⟩
    ext u; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    refine ⟨fun ⟨hu, hueq⟩ ↦ ?_, fun h ↦ h ▸ ⟨le_rfl, rfl⟩⟩
    by_contra hne; have hlt := Fin.le_def.mp hu
    exact hf_right r u
      (by have : u.1 ≠ (f r).1 := fun h ↦ hne (Fin.ext h); omega) (hueq.trans (hf_eq r))
  have hf_surj : ∀ t ∈ rightSet seq, ∃ r : Fin s, f r = t := fun t ht ↦ by
    rcases blockSeq_mem idx α hsum t with ⟨r, hr⟩; refine ⟨r, ?_⟩; by_contra hne
    rcases lt_or_gt_of_ne (fun h ↦ hne (Fin.ext h)) with hlt | hgt
    · exact hf_right r t (by omega) hr
    · have ht_card := (Finset.mem_filter.mp ht).2
      have hmem_fr : f r ∈ Finset.univ.filter fun t' : Fin k ↦ t ≤ t' ∧ seq t' = seq t :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.le_def.mpr hgt.le, (hf_eq r).trans hr.symm⟩
      have h2 : 1 < rightCount seq t := Finset.one_lt_card.mpr
        ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl, rfl⟩, f r, hmem_fr, Ne.symm hne⟩
      omega
  have hf_inj : Function.Injective f := fun r1 r2 heq ↦ hidx (by rw [← hf_eq r1, ← hf_eq r2, heq])
  have hf_val (r : Fin s) : dunklLeftCount seq (f r) = α r := by
    have hfilt : (Finset.univ.filter fun t' : Fin k ↦ t' ≤ f r ∧ seq t' = seq (f r)) =
        Finset.univ.filter fun t' : Fin k ↦ seq t' = idx r := by
      ext u; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨fun h ↦ h.2.trans (hf_eq r), fun hu ↦ ⟨?_, hu.trans (hf_eq r).symm⟩⟩
      by_contra hnot; have := Fin.not_le.mp hnot; exact hf_right r u (by omega) hu
    rw [dunklLeftCount_def, hfilt]; exact blockList_count_idx idx hidx α hsum r
  exact ⟨f, hf_mem, hf_surj, hf_inj, hf_val⟩

private lemma blockList_diag_eval_eq {N s k : ℕ} (idx : Fin s → Fin N)
    (hidx : Function.Injective idx) (α : Fin s → ℕ)
    (hpos : ∀ j : Fin s, 0 < α j) (hsum : ∑ j : Fin s, α j = k) (θ : ℝ) :
    (∑ w ∈ dunklPiChoices (blockSeq idx α hsum),
      θ ^ dunklWordDiffCount (List.ofFn w) *
        if ∀ t ∈ rightSet (blockSeq idx α hsum), w t = none then
          ∏ t : Fin k, match w t with
            | none => (dunklLeftCount (blockSeq idx α hsum) t : ℝ) | some _ => 1
        else 0) =
      (∏ j : Fin s, (α j : ℝ)) *
        ∏ t ∈ Finset.univ \ rightSet (blockSeq idx α hsum),
          ((dunklLeftCount (blockSeq idx α hsum) t : ℝ) + ((N - 1 : ℕ) : ℝ) * θ) := by
  classical
  let seq := blockSeq idx α hsum
  let rs := rightSet seq
  let F (t : Fin k) (o : Option (Fin N)) : ℝ :=
    (if o.isSome then θ else 1) *
      if t ∈ rs then (if o = none then (dunklLeftCount seq t : ℝ) else 0)
      else (match o with | none => (dunklLeftCount seq t : ℝ) | some _ => 1)
  have hsum_eq :
      (∑ w ∈ dunklPiChoices seq, θ ^ dunklWordDiffCount (List.ofFn w) *
        if ∀ t ∈ rs, w t = none then
          ∏ t : Fin k, match w t with | none => (dunklLeftCount seq t : ℝ) | some _ => 1
        else 0) = ∏ t : Fin k, ∑ o ∈ dunklStepChoices (seq t), F t o := by
    rw [dunklPiChoices_def, Finset.prod_univ_sum (fun t : Fin k ↦ dunklStepChoices (seq t)) F]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    have hpow : ∏ t : Fin k, (if (w t).isSome then θ else 1) =
        θ ^ dunklWordDiffCount (List.ofFn w) := by
      rw [← dunklWordPosSet_card_eq_diffCount w, Finset.prod_ite, Finset.prod_const_one, mul_one,
        Finset.prod_const]
    rw [← hpow]; by_cases hw : ∀ t ∈ rs, w t = none
    · rw [ite_eq_left hw, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun t _ ↦ ?_; dsimp [F]
      by_cases htr : t ∈ rs
      · rw [ite_eq_left htr, ite_eq_left (hw t htr), hw t htr]
      · rw [ite_eq_right htr]
    · rw [ite_eq_right hw, mul_zero]; push Not at hw; rcases hw with ⟨t0, ht0r, ht0ne⟩
      exact (Finset.prod_eq_zero (Finset.mem_univ t0) (by simp [F, ht0r, ht0ne])).symm
  rw [hsum_eq, ← Finset.prod_sdiff (Finset.subset_univ rs)]
  rcases blockList_rightmost_finset idx hidx α hpos hsum with ⟨f, hf_mem, hf_surj, hf_inj, hf_val⟩
  have hprod_right :
      ∏ t ∈ rs, ∑ o ∈ dunklStepChoices (seq t), F t o = ∏ j : Fin s, (α j : ℝ) := by
    have hterm : ∀ t ∈ rs, ∑ o ∈ dunklStepChoices (seq t), F t o = (dunklLeftCount seq t : ℝ) :=
      fun t ht ↦ by
        rw [Finset.sum_eq_single none (fun o _ ho ↦ by simp [F, ht, ho])
          (fun hn ↦ absurd (none_mem_dunklStepChoices (seq t)) hn)]; simp [F, ht]
    rw [Finset.prod_congr rfl hterm]
    exact (Finset.prod_nbij f (fun r _ ↦ hf_mem r) (fun _ _ _ _ h ↦ hf_inj h)
      (fun t ht ↦ by rcases hf_surj t ht with ⟨r, rfl⟩; exact ⟨r, Finset.mem_univ r, rfl⟩)
      (fun r _ ↦ by rw [hf_val r])).symm
  have hprod_other : ∏ t ∈ Finset.univ \ rs, ∑ o ∈ dunklStepChoices (seq t), F t o =
      ∏ t ∈ Finset.univ \ rs, ((dunklLeftCount seq t : ℝ) + ((N - 1 : ℕ) : ℝ) * θ) := by
    refine Finset.prod_congr rfl fun t ht ↦ ?_
    have hnot : t ∉ rs := (Finset.mem_sdiff.mp ht).2
    rw [dunklStepChoices_def, Finset.sum_insert (by simp)]
    simp only [F, Option.isSome_none, Bool.false_eq_true, ↓reduceIte, one_mul, hnot]; congr 1
    rw [Finset.sum_image (fun _ _ _ _ h ↦ Option.some_injective _ h)]
    simp [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _), nsmul_eq_mul]
  rw [mul_comm, hprod_right, hprod_other]

private lemma blockList_prod_other_eq_dunklDiagLimit {N s k : ℕ} (idx : Fin s → Fin N)
    (hidx : Function.Injective idx) (α : Fin s → ℕ)
    (hpos : ∀ j : Fin s, 0 < α j) (hsum : ∑ j : Fin s, α j = k) (x : ℝ) :
    (∏ j : Fin s, (α j : ℝ)) *
        ∏ t ∈ Finset.univ \ rightSet (blockSeq idx α hsum),
          ((dunklLeftCount (blockSeq idx α hsum) t : ℝ) + x) =
      dunklDiagLimit x α := by
  classical
  let seq := blockSeq idx α hsum
  let fiber (r : Fin s) : Finset (Fin k) :=
    (Finset.univ \ rightSet seq).filter fun t ↦ seq t = idx r
  have hfib_eq : Finset.univ \ rightSet seq = (Finset.univ : Finset (Fin s)).biUnion fiber := by
    ext t; simp only [fiber, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter]
    exact ⟨fun ht ↦ by rcases blockSeq_mem idx α hsum t with ⟨r, hr⟩; exact ⟨r, ht, hr⟩,
      fun ⟨_, ht, _⟩ ↦ ht⟩
  have hfib_disj : ((Finset.univ : Finset (Fin s)) : Set (Fin s)).PairwiseDisjoint fiber :=
    fun _ _ _ _ hne ↦ Finset.disjoint_left.mpr fun _ ht1 ht2 ↦
      hne (hidx ((Finset.mem_filter.mp ht1).2.symm.trans (Finset.mem_filter.mp ht2).2))
  rw [hfib_eq, Finset.prod_biUnion hfib_disj, dunklDiagLimit_def, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun r _ ↦ ?_; congr 1
  let allR : Finset (Fin k) := Finset.univ.filter fun t : Fin k ↦ seq t = idx r
  have hallR_card : allR.card = α r := blockList_count_idx idx hidx α hsum r
  have hallR_ne : allR.Nonempty := Finset.card_pos.mp (hallR_card ▸ hpos r)
  let tmax : Fin k := allR.max' hallR_ne
  have htmax_mem : tmax ∈ allR := allR.max'_mem hallR_ne
  have htmax_eq : seq tmax = idx r := (Finset.mem_filter.mp htmax_mem).2
  have htmax_right : tmax ∈ rightSet seq := by
    rw [rightSet, Finset.mem_filter]; refine ⟨Finset.mem_univ _, Finset.card_eq_one.mpr ⟨tmax, ?_⟩⟩
    ext u; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    exact ⟨fun ⟨hu, hueq⟩ ↦ le_antisymm
      (allR.le_max' u (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hueq.trans htmax_eq⟩)) hu,
      fun h ↦ h ▸ ⟨le_rfl, rfl⟩⟩
  have hfib_erase : fiber r = allR.erase tmax := by
    ext t; simp only [fiber, allR, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ, true_and,
      Finset.mem_erase]
    refine ⟨fun ⟨hnot, hseq⟩ ↦ ⟨fun heq ↦ hnot (heq ▸ htmax_right), hseq⟩,
      fun ⟨hne, hseq⟩ ↦ ⟨fun hrt ↦ ?_, hseq⟩⟩
    have hrt_card := (Finset.mem_filter.mp hrt).2
    have hmem_max : tmax ∈ Finset.univ.filter fun t' : Fin k ↦ t ≤ t' ∧ seq t' = seq t :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        allR.le_max' t (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hseq⟩), htmax_eq.trans hseq.symm⟩
    have h2 : 1 < rightCount seq t := Finset.one_lt_card.mpr
      ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl, rfl⟩, tmax, hmem_max, hne⟩
    omega
  let rank (t : Fin k) : ℕ := (allR.filter fun t' ↦ t' < t).card
  have hrank_eq : ∀ t ∈ fiber r, dunklLeftCount seq t = rank t + 1 := fun t ht ↦ by
    have hseq : seq t = idx r := (Finset.mem_filter.mp ht).2
    have hfilt : (Finset.univ.filter fun t' : Fin k ↦ t' ≤ t ∧ seq t' = seq t) =
        insert t (allR.filter fun t' ↦ t' < t) := by
      ext u; simp only [allR, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
      exact ⟨fun ⟨hle, hu⟩ ↦ (eq_or_lt_of_le hle).elim Or.inl fun h ↦ Or.inr ⟨hu.trans hseq, h⟩,
        fun h ↦ h.elim (fun h ↦ h ▸ ⟨le_rfl, rfl⟩) fun ⟨hu, hlt⟩ ↦ ⟨hlt.le, hu.trans hseq.symm⟩⟩
    rw [dunklLeftCount_def, hfilt]
    exact Finset.card_insert_of_notMem fun h ↦ lt_irrefl t (Finset.mem_filter.mp h).2
  have hrank_mono {t1 t2 : Fin k} (h1 : seq t1 = idx r) (_h2 : seq t2 = idx r) (hlt : t1 < t2) :
      rank t1 < rank t2 := Finset.card_lt_card ((Finset.ssubset_iff_of_subset fun _ hu ↦
    Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hu).1, (Finset.mem_filter.mp hu).2.trans hlt⟩).mpr
    ⟨t1, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩, hlt⟩,
      fun h ↦ lt_irrefl t1 (Finset.mem_filter.mp h).2⟩)
  have hrank_inj : ((fiber r : Set (Fin k)).InjOn rank) := fun t1 ht1 t2 ht2 heq ↦ by
    rcases lt_trichotomy t1 t2 with hlt | rfl | hgt
    · exact absurd heq (hrank_mono (Finset.mem_filter.mp ht1).2 (Finset.mem_filter.mp ht2).2 hlt).ne
    · rfl
    · exact absurd heq.symm
        (hrank_mono (Finset.mem_filter.mp ht2).2 (Finset.mem_filter.mp ht1).2 hgt).ne
  have hrank_img : (fiber r).image rank = Finset.range (α r - 1) := by
    apply Finset.eq_of_subset_of_card_le
    · intro n hn; rcases Finset.mem_image.mp hn with ⟨t, ht, rfl⟩; rw [Finset.mem_range]
      rw [hfib_erase] at ht
      have hlt := hrank_mono (Finset.mem_filter.mp (Finset.mem_of_mem_erase ht)).2 htmax_eq
        (lt_of_le_of_ne (allR.le_max' t (Finset.mem_of_mem_erase ht)) (Finset.ne_of_mem_erase ht))
      have hmax : rank tmax = α r - 1 := by
        have : allR.filter (fun t' ↦ t' < tmax) = allR.erase tmax := by
          ext u; simp only [Finset.mem_filter, Finset.mem_erase, ne_eq]
          exact ⟨fun ⟨hu, hlt⟩ ↦ ⟨hlt.ne, hu⟩,
            fun ⟨hne, hu⟩ ↦ ⟨hu, lt_of_le_of_ne (allR.le_max' u hu) hne⟩⟩
        dsimp only [rank]; rw [this, Finset.card_erase_of_mem htmax_mem, hallR_card]
      omega
    · rw [Finset.card_image_of_injOn hrank_inj, hfib_erase, Finset.card_erase_of_mem htmax_mem,
        hallR_card, Finset.card_range]
  rw [← hrank_img, Finset.prod_image hrank_inj]
  exact Finset.prod_congr rfl fun t ht ↦ by rw [hrank_eq t ht, Nat.cast_add, Nat.cast_one]; ring

private lemma abs_prod_sub_prod_le {ι : Type*} (S : Finset ι) (a b : ι → ℝ) {B δ : ℝ}
    (hB : 0 ≤ B) (ha : ∀ i ∈ S, |a i| ≤ B) (hb : ∀ i ∈ S, |b i| ≤ B)
    (hd : ∀ i ∈ S, |a i - b i| ≤ δ) :
    |∏ i ∈ S, a i - ∏ i ∈ S, b i| ≤ (S.card : ℝ) * δ * B ^ (S.card - 1) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert i S hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi, Finset.card_insert_of_notMem hi]
    have ha_i := ha i (Finset.mem_insert_self i S); have hd_i := hd i (Finset.mem_insert_self i S)
    have hprod_b : |∏ j ∈ S, b j| ≤ B ^ S.card := by
      rw [Finset.abs_prod]
      exact (Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _)
        fun j hj ↦ hb j (Finset.mem_insert_of_mem hj)).trans_eq (by simp)
    have hpow_B : B * ((S.card : ℝ) * δ * B ^ (S.card - 1)) = (S.card : ℝ) * δ * B ^ S.card := by
      cases hc : S.card with
      | zero => simp
      | succ m => rw [Nat.succ_sub_one, show B ^ (m + 1) = B * B ^ m from pow_succ' B m]; ring
    have hterm1 : |a i - b i| * |∏ j ∈ S, b j| ≤ δ * B ^ S.card :=
      mul_le_mul hd_i hprod_b (abs_nonneg _) (le_trans (abs_nonneg _) hd_i)
    have hterm2 : |a i| * |∏ j ∈ S, a j - ∏ j ∈ S, b j| ≤ (S.card : ℝ) * δ * B ^ S.card :=
      (mul_le_mul ha_i (ih (fun j hj ↦ ha j (Finset.mem_insert_of_mem hj))
        (fun j hj ↦ hb j (Finset.mem_insert_of_mem hj))
        (fun j hj ↦ hd j (Finset.mem_insert_of_mem hj))) (abs_nonneg _) hB).trans_eq hpow_B
    rw [show a i * ∏ j ∈ S, a j - b i * ∏ j ∈ S, b j =
        (a i - b i) * ∏ j ∈ S, b j + a i * (∏ j ∈ S, a j - ∏ j ∈ S, b j) by ring,
      Nat.add_sub_cancel]
    calc |(a i - b i) * ∏ j ∈ S, b j + a i * (∏ j ∈ S, a j - ∏ j ∈ S, b j)|
        ≤ |a i - b i| * |∏ j ∈ S, b j| + |a i| * |∏ j ∈ S, a j - ∏ j ∈ S, b j| := by
          simpa only [abs_mul] using
            abs_add_le ((a i - b i) * ∏ j ∈ S, b j) (a i * (∏ j ∈ S, a j - ∏ j ∈ S, b j))
      _ ≤ δ * B ^ S.card + (S.card : ℝ) * δ * B ^ S.card := add_le_add hterm1 hterm2
      _ = ((S.card + 1 : ℕ) : ℝ) * δ * B ^ S.card := by push_cast; ring

private lemma diag_shift_error_bound {N s k : ℕ} (hN : 1 ≤ N) {θ : ℝ} (hθ : 0 ≤ θ)
    (idx : Fin s → Fin N) (hidx : Function.Injective idx) (α : Fin s → ℕ)
    (hpos : ∀ j : Fin s, 0 < α j) (hsum : ∑ j : Fin s, α j = k) :
    |(∏ j : Fin s, (α j : ℝ)) *
        ∏ t ∈ Finset.univ \ rightSet (blockSeq idx α hsum),
          ((dunklLeftCount (blockSeq idx α hsum) t : ℝ) + ((N - 1 : ℕ) : ℝ) * θ) -
        dunklDiagLimit ((N : ℝ) * θ) α| ≤
      ((k : ℝ) ^ (k + 1) * (1 + (N : ℝ) * θ) ^ k) / (N : ℝ) := by
  classical
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  let seq := blockSeq idx α hsum; let rs := rightSet seq
  rw [← blockList_prod_other_eq_dunklDiagLimit idx hidx α hpos hsum ((N : ℝ) * θ),
    ← mul_sub, abs_mul]
  let S := Finset.univ \ rs
  let a (t : Fin k) : ℝ := (dunklLeftCount seq t : ℝ) + ((N - 1 : ℕ) : ℝ) * θ
  let b (t : Fin k) : ℝ := (dunklLeftCount seq t : ℝ) + (N : ℝ) * θ
  have hlc (t : Fin k) : (dunklLeftCount seq t : ℝ) ≤ (k : ℝ) := by
    rw [dunklLeftCount_def]
    exact_mod_cast (Finset.card_le_univ _).trans_eq (by simp)
  have ha_le : ∀ t ∈ S, |a t| ≤ (k : ℝ) * (1 + (N : ℝ) * θ) := fun t _ ↦ by
    rw [abs_of_nonneg (by dsimp [a]; positivity)]
    have hN1 : ((N - 1 : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast Nat.sub_le N 1
    calc a t ≤ (k : ℝ) + (N : ℝ) * θ := add_le_add (hlc t) (mul_le_mul_of_nonneg_right hN1 hθ)
      _ ≤ (k : ℝ) + (k : ℝ) * ((N : ℝ) * θ) := add_le_add le_rfl
          (le_mul_of_one_le_left (by positivity) (Nat.one_le_cast.mpr (Fin.pos t)))
      _ = (k : ℝ) * (1 + (N : ℝ) * θ) := by ring
  have hb_le : ∀ t ∈ S, |b t| ≤ (k : ℝ) * (1 + (N : ℝ) * θ) := fun t _ ↦ by
    rw [abs_of_nonneg (by dsimp [b]; positivity)]
    calc b t ≤ (k : ℝ) + (N : ℝ) * θ := add_le_add (hlc t) le_rfl
      _ ≤ (k : ℝ) + (k : ℝ) * ((N : ℝ) * θ) := add_le_add le_rfl
          (le_mul_of_one_le_left (by positivity) (Nat.one_le_cast.mpr (Fin.pos t)))
      _ = (k : ℝ) * (1 + (N : ℝ) * θ) := by ring
  have hd_le : ∀ t ∈ S, |a t - b t| ≤ θ := fun t _ ↦ by
    have hsub : a t - b t = -θ := by dsimp [a, b]; rw [Nat.cast_sub hN, Nat.cast_one]; ring
    rw [hsub, abs_neg, abs_of_nonneg hθ]
  have hprod_err := abs_prod_sub_prod_le S a b (by positivity) ha_le hb_le hd_le
  have hS_le : S.card ≤ k - s := by
    rcases blockList_rightmost_finset idx hidx α hpos hsum with ⟨f, hm, hs, hi, _⟩
    have hcr : rs.card = s :=
      (Finset.card_nbij f (fun r _ ↦ hm r) (fun _ _ _ _ h ↦ hi h)
        (fun t ht ↦ by rcases hs t ht with ⟨r, rfl⟩; exact ⟨r, Finset.mem_univ _, rfl⟩)).symm.trans
        (by simp)
    have hpart := Finset.card_sdiff_add_card_inter (Finset.univ : Finset (Fin k)) rs
    rw [Finset.univ_inter, Finset.card_univ, Fintype.card_fin] at hpart
    change S.card + rs.card = k at hpart; omega
  rcases eq_or_ne k 0 with rfl | hk0
  · have hs0 : s = 0 := by
      by_contra hsne
      have := hpos ⟨0, Nat.pos_of_ne_zero hsne⟩
      have := Finset.single_le_sum (f := α) (fun _ _ ↦ Nat.zero_le _)
        (Finset.mem_univ ⟨0, Nat.pos_of_ne_zero hsne⟩)
      omega
    subst hs0; simp
  · have hk1 : 1 ≤ k := Nat.pos_of_ne_zero hk0
    have hk_real : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
    have hB1 : 1 ≤ (k : ℝ) * (1 + (N : ℝ) * θ) := by
      nlinarith [show 0 ≤ (N : ℝ) * θ by positivity]
    have hprod_alpha_le : |∏ j : Fin s, (α j : ℝ)| ≤ (k : ℝ) ^ s := by
      rw [abs_of_nonneg (Finset.prod_nonneg fun _ _ ↦ Nat.cast_nonneg _)]
      have hle_j (j : Fin s) : (α j : ℝ) ≤ (k : ℝ) := by
        exact_mod_cast hsum ▸
          Finset.single_le_sum (f := α) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j)
      exact (Finset.prod_le_prod₀ (fun _ _ ↦ Nat.cast_nonneg _) fun j _ ↦ hle_j j).trans_eq
        (by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin])
    have hS_real : (S.card : ℝ) ≤ (k : ℝ) := by exact_mod_cast hS_le.trans (Nat.sub_le k s)
    have hpow_B : ((k : ℝ) * (1 + (N : ℝ) * θ)) ^ (S.card - 1) ≤
        ((k : ℝ) * (1 + (N : ℝ) * θ)) ^ (k - s) :=
      pow_le_pow_right₀ hB1 (Nat.sub_le_of_le_add (hS_le.trans (Nat.le_succ _)))
    have hθ_le : θ ≤ (1 + (N : ℝ) * θ) / (N : ℝ) := by rw [le_div_iff₀ hNpos]; linarith
    have hsle : s ≤ k := by
      rw [show s = ∑ _j : Fin s, 1 by simp, ← hsum]; exact Finset.sum_le_sum fun j _ ↦ hpos j
    have hks : k - s + 1 ≤ k := by
      by_cases hs0 : s = 0
      · subst hs0; exact absurd (by simpa using hsum.symm) hk0
      · have := Nat.pos_of_ne_zero hs0; omega
    have h1Nθ : 1 ≤ 1 + (N : ℝ) * θ := by linarith [show 0 ≤ (N : ℝ) * θ by positivity]
    calc |∏ j : Fin s, (α j : ℝ)| * |∏ t ∈ S, a t - ∏ t ∈ S, b t|
        ≤ (k : ℝ) ^ s * ((S.card : ℝ) * θ * ((k : ℝ) * (1 + (N : ℝ) * θ)) ^ (S.card - 1)) :=
          mul_le_mul hprod_alpha_le hprod_err (abs_nonneg _) (by positivity)
      _ ≤ (k : ℝ) ^ s *
          ((k : ℝ) * ((1 + (N : ℝ) * θ) / (N : ℝ)) * ((k : ℝ) * (1 + (N : ℝ) * θ)) ^ (k - s)) := by
            gcongr
      _ = ((k : ℝ) ^ (s + (k - s) + 1) * (1 + (N : ℝ) * θ) ^ ((k - s) + 1)) / (N : ℝ) := by
          rw [mul_pow, pow_add, pow_add, pow_one, pow_add, pow_one]; ring
      _ ≤ ((k : ℝ) ^ (k + 1) * (1 + (N : ℝ) * θ) ^ k) / (N : ℝ) := by
          have hsk : s + (k - s) ≤ k := by omega
          exact div_le_div_of_nonneg_right (mul_le_mul (pow_le_pow_right₀ hk_real (by omega))
            (pow_le_pow_right₀ h1Nθ hks) (by positivity) (by positivity)) hNpos.le

/-- Exact diagonal asymptotic error bound (`O(1/N)`) for `MvPolynomial.dunklMonomialCoeff` at
`μ = partitionOfPosComp α`. -/
theorem dunklMonomialCoeff_diag_bound {N s k : ℕ} (hN : 1 ≤ N) {θ : ℝ} (hθ : 0 ≤ θ)
    (idx : Fin s → Fin N) (hidx : Function.Injective idx) (α : Fin s → ℕ)
    (hpos : ∀ j : Fin s, 0 < α j) (hsum : ∑ j : Fin s, α j = k) :
    |dunklMonomialCoeff N θ idx α (partitionOfPosComp α hpos hsum) -
        dunklDiagLimit ((N : ℝ) * θ) α| ≤
      (2 * (k + 1 : ℝ) * (s + k + 1 : ℝ) * (2 * k * k + 1 : ℝ) ^ k *
        (1 + (N : ℝ) * θ) ^ k) / (N : ℝ) := by
  classical
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  let seq := blockSeq idx α hsum; let rs := rightSet seq; let P := dunklPiChoices seq
  let G_exact (w : Fin k → Option (Fin N)) : ℝ :=
    dunklEvalWord seq w (msymm (Fin N) ℝ (partitionOfPosComp α hpos hsum))
  let G_model (w : Fin k → Option (Fin N)) : ℝ :=
    if ∀ t ∈ rs, w t = none then
      ∏ t : Fin k, match w t with | none => (dunklLeftCount seq t : ℝ) | some _ => 1
    else 0
  have heq_gen :
      ∑ w ∈ P.filter (fun w ↦ IsGenericWord idx w),
        θ ^ dunklWordDiffCount (List.ofFn w) * G_exact w =
      ∑ w ∈ P.filter (fun w ↦ IsGenericWord idx w),
        θ ^ dunklWordDiffCount (List.ofFn w) * G_model w :=
    Finset.sum_congr rfl fun w hw ↦ by
      rw [show G_exact w = G_model w from by
        dsimp [G_exact, G_model]
        rw [msymm_generic_word_eval idx hidx α hpos hsum _ (by simp) w (Finset.mem_filter.mp hw).2,
          ite_eq_left rfl]]
  have hsplit_exact : dunklMonomialCoeff N θ idx α (partitionOfPosComp α hpos hsum) =
      ∑ w ∈ P.filter (fun w ↦ IsGenericWord idx w),
        θ ^ dunklWordDiffCount (List.ofFn w) * G_exact w +
      ∑ w ∈ P.filter (fun w ↦ ¬ IsGenericWord idx w),
        θ ^ dunklWordDiffCount (List.ofFn w) * G_exact w := by
    rw [dunklMonomialCoeff_eq_sum_words θ idx α hsum _, Finset.sum_filter_add_sum_filter_not P _]
  have hsplit_model :
      (∏ j : Fin s, (α j : ℝ)) *
        ∏ t ∈ Finset.univ \ rs, ((dunklLeftCount seq t : ℝ) + ((N - 1 : ℕ) : ℝ) * θ) =
      ∑ w ∈ P.filter (fun w ↦ IsGenericWord idx w),
        θ ^ dunklWordDiffCount (List.ofFn w) * G_model w +
      ∑ w ∈ P.filter (fun w ↦ ¬ IsGenericWord idx w),
        θ ^ dunklWordDiffCount (List.ofFn w) * G_model w := by
    rw [← blockList_diag_eval_eq idx hidx α hpos hsum θ, Finset.sum_filter_add_sum_filter_not P _]
  have hng_exact :
      |∑ w ∈ P.filter (fun w ↦ ¬ IsGenericWord idx w),
        θ ^ dunklWordDiffCount (List.ofFn w) * G_exact w| ≤
      ((k * (s + k) : ℝ) * (2 * k * k : ℝ) ^ k * (1 + (N : ℝ) * θ) ^ k) / (N : ℝ) :=
    sum_nonGeneric_bound hN hθ idx seq ((2 * k * k : ℝ) ^ k) (by positivity) G_exact
      (fun w _ _ ↦ by
        dsimp [G_exact]; rw [dunklEvalWord_def]
        exact abs_eval_zero_dunklApplyWord_msymm_le _ _ (by simp))
  have hng_model :
      |∑ w ∈ P.filter (fun w ↦ ¬ IsGenericWord idx w),
        θ ^ dunklWordDiffCount (List.ofFn w) * G_model w| ≤
      ((k * (s + k) : ℝ) * (k : ℝ) ^ k * (1 + (N : ℝ) * θ) ^ k) / (N : ℝ) :=
    sum_nonGeneric_bound hN hθ idx seq ((k : ℝ) ^ k) (by positivity) G_model fun w _ _ ↦ by
      dsimp [G_model]; split_ifs
      · rw [Finset.abs_prod]
        refine (Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) fun t _ ↦ ?_).trans_eq
          (by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin])
        cases w t with
        | none =>
          rw [abs_of_nonneg (Nat.cast_nonneg _), dunklLeftCount_def]
          exact Nat.cast_le.mpr ((Finset.card_le_univ _).trans_eq (by simp))
        | some _ =>
          have : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast Nat.succ_le_of_lt (Fin.pos t)
          simpa using this
      · rw [abs_zero]; exact pow_nonneg (Nat.cast_nonneg k) k
  have hshift_err := diag_shift_error_bound hN hθ idx hidx α hpos hsum
  have hdiff :
      dunklMonomialCoeff N θ idx α (partitionOfPosComp α hpos hsum) -
        dunklDiagLimit ((N : ℝ) * θ) α =
      (∑ w ∈ P.filter (fun w ↦ ¬ IsGenericWord idx w),
        θ ^ dunklWordDiffCount (List.ofFn w) * G_exact w) -
      (∑ w ∈ P.filter (fun w ↦ ¬ IsGenericWord idx w),
        θ ^ dunklWordDiffCount (List.ofFn w) * G_model w) +
      ((∏ j : Fin s, (α j : ℝ)) *
        ∏ t ∈ Finset.univ \ rs, ((dunklLeftCount seq t : ℝ) + ((N - 1 : ℕ) : ℝ) * θ) -
        dunklDiagLimit ((N : ℝ) * θ) α) := by
    rw [hsplit_exact, heq_gen]; linarith [hsplit_model]
  have htri :
      |dunklMonomialCoeff N θ idx α (partitionOfPosComp α hpos hsum) -
        dunklDiagLimit ((N : ℝ) * θ) α| ≤
      ((k * (s + k) : ℝ) * (2 * k * k : ℝ) ^ k * (1 + (N : ℝ) * θ) ^ k) / (N : ℝ) +
      ((k * (s + k) : ℝ) * (k : ℝ) ^ k * (1 + (N : ℝ) * θ) ^ k) / (N : ℝ) +
      ((k : ℝ) ^ (k + 1) * (1 + (N : ℝ) * θ) ^ k) / (N : ℝ) := by
    rw [hdiff]; refine (abs_add_le _ _).trans (add_le_add ?_ hshift_err)
    exact (by simpa using abs_sub_le _ (0 : ℝ) _ : |_ - _| ≤ |_| + |_|).trans
      (add_le_add hng_exact hng_model)
  have hsum_err :
      ((k * (s + k) : ℝ) * (2 * k * k : ℝ) ^ k * (1 + (N : ℝ) * θ) ^ k) / (N : ℝ) +
      ((k * (s + k) : ℝ) * (k : ℝ) ^ k * (1 + (N : ℝ) * θ) ^ k) / (N : ℝ) +
      ((k : ℝ) ^ (k + 1) * (1 + (N : ℝ) * θ) ^ k) / (N : ℝ) ≤
      (2 * (k + 1 : ℝ) * (s + k + 1 : ℝ) * (2 * k * k + 1 : ℝ) ^ k *
        (1 + (N : ℝ) * θ) ^ k) / (N : ℝ) := by
    rw [← add_div, ← add_div]; refine div_le_div_of_nonneg_right ?_ hNpos.le
    have h2 : (k : ℝ) ^ k ≤ (2 * k * k + 1 : ℝ) ^ k := pow_le_pow_left₀ (Nat.cast_nonneg _) (by
      rcases eq_or_ne k 0 with rfl | hk0
      · simp
      · have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hk0
        nlinarith) k
    have h1 : (2 * k * k : ℝ) ^ k ≤ (2 * k * k + 1 : ℝ) ^ k := by gcongr; linarith
    have hcoeff : (k * (s + k) : ℝ) * (2 * k * k : ℝ) ^ k + (k * (s + k) : ℝ) * (k : ℝ) ^ k +
          (k : ℝ) ^ (k + 1) ≤ 2 * (k + 1 : ℝ) * (s + k + 1 : ℝ) * (2 * k * k + 1 : ℝ) ^ k := by
      rw [pow_succ']
      calc _ ≤ (k * (s + k) : ℝ) * (2 * k * k + 1 : ℝ) ^ k +
                (k * (s + k) : ℝ) * (2 * k * k + 1 : ℝ) ^ k +
                (k : ℝ) * (2 * k * k + 1 : ℝ) ^ k := by gcongr
        _ = (2 * (k : ℝ) * ((s : ℝ) + (k : ℝ)) + (k : ℝ)) * (2 * k * k + 1 : ℝ) ^ k := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right
            (by nlinarith [show (0 : ℝ) ≤ k by positivity, show (0 : ℝ) ≤ s by positivity])
            (by positivity)
    calc _ = ((k * (s + k) : ℝ) * (2 * k * k : ℝ) ^ k + (k * (s + k) : ℝ) * (k : ℝ) ^ k +
            (k : ℝ) ^ (k + 1)) * (1 + (N : ℝ) * θ) ^ k := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hcoeff (by positivity)
  exact htri.trans hsum_err

/-- Exact single-index asymptotic error bound (`s = 1`, `μ = (k)`) for
`dunklMonomialCoeff N θ idx (fun _ ↦ k) (Nat.Partition.indiscrete k)`. -/
theorem dunklMonomialCoeff_single_bound {N k : ℕ} (hN : 1 ≤ N) (hk : 1 ≤ k) {θ : ℝ} (hθ : 0 ≤ θ)
    (i : Fin N) :
    |dunklMonomialCoeff N θ (fun _ : Fin 1 ↦ i) (fun _ ↦ k) (Nat.Partition.indiscrete k) -
        (k : ℝ) * ∏ r ∈ Finset.range (k - 1), ((N : ℝ) * θ + 1 + (r : ℝ))| ≤
      (2 * (k + 1 : ℝ) * (1 + k + 1 : ℝ) * (2 * k * k + 1 : ℝ) ^ k *
        (1 + (N : ℝ) * θ) ^ k) / (N : ℝ) := by
  have hsum1 : ∑ _j : Fin 1, k = k := by simp
  have hpart :
      partitionOfPosComp (fun _ : Fin 1 ↦ k) (fun _ ↦ hk) hsum1 = Nat.Partition.indiscrete k :=
    Nat.Partition.ext (by simp [Nat.Partition.indiscrete_parts (Nat.pos_iff_ne_zero.mp hk)])
  have hlim : dunklDiagLimit ((N : ℝ) * θ) (fun _ : Fin 1 ↦ k) =
      (k : ℝ) * ∏ r ∈ Finset.range (k - 1), ((N : ℝ) * θ + 1 + (r : ℝ)) := by
    simp [dunklDiagLimit_def]
  rw [← hpart, ← hlim]
  simpa using dunklMonomialCoeff_diag_bound hN hθ (fun _ : Fin 1 ↦ i)
    (fun a b _ ↦ Subsingleton.elim a b) (fun _ ↦ k) (fun _ ↦ hk) hsum1

/-- Uniform diagonal convergence `dunklMonomialCoeff N (θ N) idx α λ → dunklDiagLimit γ α`
under `N * θ N → γ` (`Benaych-Georges–Cuenca–Gorin 2022, Proposition 5.5`). -/
theorem dunklMonomialCoeff_diag_tendsto {s k : ℕ} {θ : ℕ → ℝ} (hθ : ∀ N, 0 ≤ θ N)
    {γ : ℝ} (hlim : Filter.Tendsto (fun N : ℕ ↦ (N : ℝ) * θ N) Filter.atTop (nhds γ))
    (α : Fin s → ℕ) (hpos : ∀ j : Fin s, 0 < α j) (hsum : ∑ j : Fin s, α j = k) :
    ∀ ε > 0, ∃ N0 : ℕ, ∀ N ≥ N0, ∀ (idx : Fin s → Fin N), Function.Injective idx →
      |dunklMonomialCoeff N (θ N) idx α (partitionOfPosComp α hpos hsum) -
        dunklDiagLimit γ α| < ε := by
  intro ε hε
  have htend : Filter.Tendsto (fun N : ℕ ↦ dunklDiagLimit ((N : ℝ) * θ N) α)
      Filter.atTop (nhds (dunklDiagLimit γ α)) := by
    simp only [dunklDiagLimit]
    exact tendsto_finsetProd _ fun j _ ↦ tendsto_const_nhds.mul
      (tendsto_finsetProd _ fun r _ ↦ (hlim.add tendsto_const_nhds).add tendsto_const_nhds)
  rcases Metric.tendsto_atTop.mp htend (ε / 2) (half_pos hε) with ⟨N1, hN1⟩
  obtain ⟨M, _, N2, hN2⟩ := highTemp_bound_exists hlim
  let C : ℝ := 2 * (k + 1 : ℝ) * (s + k + 1 : ℝ) * (2 * k * k + 1 : ℝ) ^ k * M ^ k
  obtain ⟨N3, hN3⟩ := exists_nat_gt (C / (ε / 2))
  refine ⟨max 1 (max N1 (max N2 N3)), fun N hN idx hidx ↦ ?_⟩
  have hN_ge1 : 1 ≤ N := le_trans (le_max_left _ _) hN
  have hN_geN1 : N1 ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hN
  have hN_geN2 : N2 ≤ N := by omega
  have hN_geN3 : N3 ≤ N := by omega
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN_ge1
  have hMle : (1 + (N : ℝ) * θ N) ^ k ≤ M ^ k :=
    pow_le_pow_left₀ (by have := hθ N; positivity) (hN2 N hN_geN2) k
  have hleC : 2 * (k + 1 : ℝ) * (s + k + 1 : ℝ) * (2 * k * k + 1 : ℝ) ^ k *
      (1 + (N : ℝ) * θ N) ^ k ≤ C := by dsimp [C]; gcongr
  have hdiv : C / (N : ℝ) < ε / 2 := (div_lt_iff₀ hNpos).mpr <| by
    rw [mul_comm]
    exact (div_lt_iff₀ (half_pos hε)).mp (lt_of_lt_of_le hN3 (Nat.cast_le.mpr hN_geN3))
  have htri1 : |dunklMonomialCoeff N (θ N) idx α (partitionOfPosComp α hpos hsum) -
      dunklDiagLimit ((N : ℝ) * θ N) α| < ε / 2 :=
    (dunklMonomialCoeff_diag_bound hN_ge1 (hθ N) idx hidx α hpos hsum).trans_lt
      ((div_le_div_of_nonneg_right hleC hNpos.le).trans_lt hdiv)
  have htri2 : |dunklDiagLimit ((N : ℝ) * θ N) α - dunklDiagLimit γ α| < ε / 2 := by
    simpa [Real.dist_eq] using hN1 N hN_geN1
  have hadd := abs_add_le (dunklMonomialCoeff N (θ N) idx α (partitionOfPosComp α hpos hsum) -
    dunklDiagLimit ((N : ℝ) * θ N) α) (dunklDiagLimit ((N : ℝ) * θ N) α - dunklDiagLimit γ α)
  rw [show (_ - _) + (_ - _) =
      dunklMonomialCoeff N (θ N) idx α _ - dunklDiagLimit γ α by ring] at hadd
  linarith

/-! ### 4. Explicit Small-$N$ Non-Vacuity Witnesses -/

/-- Non-vacuity witness for `dunklMonomialCoeff` at $N = 2, k = 1$. -/
theorem dunklMonomialCoeff_witness_N2_k1 (θ : ℝ) :
    dunklMonomialCoeff 2 θ (fun _ : Fin 1 ↦ (0 : Fin 2)) (fun _ ↦ 1)
      (Nat.Partition.indiscrete 1) = 1 := by
  simp only [dunklMonomialCoeff_def, List.ofFn_succ, List.ofFn_zero, List.prod_cons,
    List.prod_nil, mul_one, pow_one, msymm_one, Fin.sum_univ_two, map_add, dunklOp_X_self]
  rw [dunklOp_X_of_ne θ (by decide : (1 : Fin 2) ≠ 0)]; simp only [eval_C, map_neg]; norm_num

private lemma msymm_fin2_indiscrete (k : ℕ) (hk : 1 ≤ k) :
    msymm (Fin 2) ℝ (Nat.Partition.indiscrete k) = X 0 ^ k + X 1 ^ k := by
  ext m; have hkne : k ≠ 0 := Nat.pos_iff_ne_zero.mp hk
  have hcoeff_pow (i : Fin 2) (d : Fin 2 →₀ ℕ) :
      ((X i : MvPolynomial (Fin 2) ℝ) ^ k).coeff d = if d = Finsupp.single i k then 1 else 0 := by
    rw [X_pow_eq_monomial, coeff_monomial]; exact if_congr eq_comm rfl rfl
  change _ = ((X 0 : MvPolynomial (Fin 2) ℝ) ^ k).coeff m +
      ((X 1 : MvPolynomial (Fin 2) ℝ) ^ k).coeff m
  rw [hcoeff_pow 0 m, hcoeff_pow 1 m]
  by_cases hdeg : m.degree = k
  · rw [TauCeti.coeff_msymm ℝ (Nat.Partition.indiscrete k) hdeg]
    have hwp : TauCeti.weightPartition m hdeg = Nat.Partition.indiscrete k ↔
        m = Finsupp.single 0 k ∨ m = Finsupp.single 1 k := by
      rw [Nat.Partition.ext_iff, TauCeti.weightPartition_parts, Nat.Partition.indiscrete_parts hkne]
      refine ⟨fun h ↦ ?_, fun h ↦ by rcases h with rfl | rfl <;> simp [hkne]⟩
      have hcard := congrArg Multiset.card h
      rw [Multiset.card_map, Finset.card_val, Multiset.card_singleton] at hcard
      have hm01 : m 0 + m 1 = k := by simpa [Finsupp.degree_eq_sum, Fin.sum_univ_two] using hdeg
      have h0or1 : m 0 = 0 ∨ m 1 = 0 := by
        by_contra hboth; push Not at hboth
        have hle := Finset.card_le_card (show ({0, 1} : Finset (Fin 2)) ⊆ m.support by
          intro x hx; rcases Finset.mem_insert.mp hx with rfl | hx1
          · exact Finsupp.mem_support_iff.mpr hboth.1
          · rw [Finset.mem_singleton.mp hx1]; exact Finsupp.mem_support_iff.mpr hboth.2)
        rw [Finset.card_pair (by decide)] at hle; omega
      rcases h0or1 with h0 | h1
      · right; ext x; fin_cases x <;> simp [h0, show m 1 = k by omega]
      · left; ext x; fin_cases x <;> simp [h1, show m 0 = k by omega]
    have hne : Finsupp.single (0 : Fin 2) k ≠ Finsupp.single (1 : Fin 2) k := fun h ↦ by
      have := congrArg (fun f ↦ f 0) h; simp [hkne] at this
    by_cases h0 : m = Finsupp.single 0 k
    · subst h0; simp [hne, hwp]
    · by_cases h1 : m = Finsupp.single 1 k <;> simp_all
  · rw [TauCeti.coeff_msymm_eq_zero_of_degree_ne ℝ (Nat.Partition.indiscrete k) hdeg]
    simp [show m ≠ Finsupp.single 0 k from fun h ↦ hdeg (by subst h; simp),
      show m ≠ Finsupp.single 1 k from fun h ↦ hdeg (by subst h; simp)]

/-- Non-vacuity witness for `dunklMonomialCoeff` at $N = 2, k = 2$. -/
theorem dunklMonomialCoeff_witness_N2_k2 (θ : ℝ) :
    dunklMonomialCoeff 2 θ (fun _ : Fin 1 ↦ (0 : Fin 2)) (fun _ ↦ 2)
      (Nat.Partition.indiscrete 2) = 2 * (1 + θ) := by
  simp only [dunklMonomialCoeff_def, List.ofFn_succ, List.ofFn_zero, List.prod_cons,
    List.prod_nil, mul_one, msymm_fin2_indiscrete 2 (by decide), sq]
  have hsym : ((X 0 : MvPolynomial (Fin 2) ℝ) * X 0 + X 1 * X 1).IsSymmetric := by
    simpa [← sq, msymm_fin2_indiscrete 2 (by decide)] using
      msymm_isSymmetric (Fin 2) ℝ (Nat.Partition.indiscrete 2)
  have hd : dunklOp 2 θ 0 ((X 0 : MvPolynomial (Fin 2) ℝ) * X 0 + X 1 * X 1) = (2 : ℝ) • X 0 := by
    rw [dunklOp_eq_pderiv_of_isSymmetric θ 0 hsym, map_add, pderiv_mul, pderiv_mul,
      pderiv_X_self, pderiv_X_of_ne (by decide), smul_eq_C_mul, map_ofNat]; ring
  change eval (0 : Fin 2 → ℝ) (dunklOp 2 θ 0 (dunklOp 2 θ 0 (X 0 * X 0 + X 1 * X 1))) = _
  rw [hd, LinearMap.map_smul, dunklOp_X_self, smul_eq_C_mul, map_mul, eval_C, eval_C]; norm_num

/-- Non-vacuity witness for `dunklMonomialCoeff` at $N = 2, k = 3$. -/
theorem dunklMonomialCoeff_witness_N2_k3 (θ : ℝ) :
    dunklMonomialCoeff 2 θ (fun _ : Fin 1 ↦ (0 : Fin 2)) (fun _ ↦ 3)
      (Nat.Partition.indiscrete 3) = 3 * (2 + 3 * θ) := by
  simp only [dunklMonomialCoeff_def, List.ofFn_succ, List.ofFn_zero, List.prod_cons,
    List.prod_nil, mul_one, msymm_fin2_indiscrete 3 (by decide)]
  have hsym : ((X 0 : MvPolynomial (Fin 2) ℝ) ^ 3 + X 1 ^ 3).IsSymmetric := by
    simpa [msymm_fin2_indiscrete 3 (by decide)] using
      msymm_isSymmetric (Fin 2) ℝ (Nat.Partition.indiscrete 3)
  have h1 : dunklOp 2 θ 0 ((X 0 : MvPolynomial (Fin 2) ℝ) ^ 3 + X 1 ^ 3) = (3 : ℝ) • X 0 ^ 2 := by
    rw [dunklOp_eq_pderiv_of_isSymmetric θ 0 hsym, map_add, pderiv_pow, pderiv_pow,
      pderiv_X_self, pderiv_X_of_ne (by decide)]; simp [smul_eq_C_mul, map_ofNat]
  have hdiv : divDiff (0 : Fin 2) 1 ((X 0 : MvPolynomial (Fin 2) ℝ) ^ 2) = X 0 + X 1 :=
    (eq_divDiff_of_mul_eq (by decide : (0 : Fin 2) ≠ 1)
      (by rw [map_pow, swapVar_X_left]; ring)).symm
  have h2 : dunklOp 2 θ 0 ((3 : ℝ) • (X 0 : MvPolynomial (Fin 2) ℝ) ^ 2) =
      (3 * (2 + θ)) • X 0 + (3 * θ) • X 1 := by
    rw [LinearMap.map_smul, dunklOp_apply, pderiv_pow, pderiv_X_self,
      show Finset.univ.erase (0 : Fin 2) = {1} by decide, Finset.sum_singleton, hdiv]
    simp only [smul_eq_C_mul, map_mul, map_add, map_ofNat]; push_cast; ring
  have hpow3 : (dunklOp 2 θ 0 ^ 3) ((X 0 : MvPolynomial (Fin 2) ℝ) ^ 3 + X 1 ^ 3) =
      dunklOp 2 θ 0 (dunklOp 2 θ 0 (dunklOp 2 θ 0 (X 0 ^ 3 + X 1 ^ 3))) := by
    rw [pow_succ', pow_succ', pow_one]; rfl
  rw [hpow3, h1, h2, map_add, LinearMap.map_smul, LinearMap.map_smul, dunklOp_X_self,
    dunklOp_X_of_ne θ (by decide : (1 : Fin 2) ≠ 0)]
  simp only [map_add, smul_eq_C_mul, map_mul, eval_C, map_neg]; norm_num; ring

end HighTemperatureAsymptotics

end MvPolynomial
