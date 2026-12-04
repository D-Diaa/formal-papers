module

public import PaperLib.Combinatorics.Additive.TensorRank.ProductBasis

import PaperLib.Combinatorics.Additive.TensorRank.Diagonal
import PaperLib.Combinatorics.Enumerative.Multinomial.StirlingEntropy
import Mathlib.Algebra.Field.ZMod

/-!
# The Tao–Sawin Finite-Type Support-Entropy Bound

This module establishes the Tao–Sawin method-of-types slice-rank bound for coordinatewise tensor
powers `Tensor.tensorPow T n` and its diagonal cardinality corollaries in the `Tensor` namespace
under standard Lean axioms:

1. **Tao–Sawin finite-type support-entropy bound
   (`Tensor.sliceRank_tensorPow_le_exp_supportEntropy`)**: Over any commutative semiring `F` and
   finite fiber `X`, for `1 ≤ r`, any product basis `B : Fin r → Module.Basis (Fin q) F (X → F)`,
   tensor `T : (Fin r → X) → F`, and `n : ℕ`, grouping words `Fin n → basisSupport B T` by their
   empirical type `k` and slicing each type block along a mode minimizing marginal Shannon entropy
   yields
   `(Function.sliceRank (tensorPow T n) : ℝ) ≤
     (n + 1) ^ (basisSupport B T).card * Real.exp (n * supportEntropy (basisSupport B T))`.
2. **Diagonal extraction corollaries (`Tensor.card_le_exp_supportEntropy_of_diagonal_comp`,
   `Tensor.card_le_exp_supportEntropy_of_diagonal_tensorPow`)**: Over any field `F` with `2 ≤ r`,
   combining Tao's slice-rank diagonal lemma with the Tao–Sawin bound bounds the cardinality of any
   index set `α` or finite subset `A : Finset (Fin n → X)` on which `tensorPow T n` is diagonal.
3. **Concrete `[Nontrivial]` witnesses over `ZMod 3`**: Exact diagonal rank vs. Tao–Sawin bound on
   `(Fin 2 → Fin 2)` at `n = 2`, together with a `2`-element support witness achieving polynomial
   growth `(Function.sliceRank (tensorPow S 10) : ℝ) ≤ 121 < 2 ^ 10`.

## Main declarations

* `Tensor.sliceRank_tensorPow_le_exp_supportEntropy`: Tao–Sawin support-entropy slice-rank bound
  for `tensorPow T n`.
* `Tensor.card_le_exp_supportEntropy_of_diagonal_comp`,
  `Tensor.card_le_exp_supportEntropy_of_diagonal_tensorPow`: diagonal cardinality bounds for
  tensor powers over fields.
* `Tensor.sliceRank_tensorPow_diag_finThree_finTwo_two`,
  `Tensor.card_le_exp_supportEntropy_diag_finThree_finTwo_two`,
  `Tensor.sliceRank_tensorPow_pair_finThree_finTwo_ten`: concrete `[Nontrivial]` witnesses over
  `ZMod 3`.
-/

public section

open Finset InformationTheory ProbabilityTheory PaperLib

namespace Tensor

/-! ### 1. Method-of-Types Combinatorial Helpers and Tao–Sawin Bound -/

section TaoSawin

private lemma card_piAntidiag_le_pow {ι : Type*} [DecidableEq ι] (s : Finset ι) (n : ℕ) :
    (Finset.piAntidiag s n).card ≤ (n + 1) ^ s.card := by
  let T : Finset (s → ℕ) := Fintype.piFinset fun _ : s ↦ Finset.range (n + 1)
  rw [← show T.card = (n + 1) ^ s.card by simp [T, Fintype.card_piFinset]]
  refine Finset.card_le_card_of_injOn (fun (b : ι → ℕ) (i : s) ↦ b i.1) (fun b hb ↦ ?_) ?_
  · obtain ⟨hsum, -⟩ := Finset.mem_piAntidiag.mp (Finset.mem_coe.mp hb)
    exact Finset.mem_coe.mpr (Fintype.mem_piFinset.mpr fun i ↦ Finset.mem_range.mpr
      (Nat.lt_succ_of_le ((Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) i.2).trans_eq hsum)))
  · intro b₁ hb₁ b₂ hb₂ heq
    have h₁ := (Finset.mem_piAntidiag.mp (Finset.mem_coe.mp hb₁)).2
    have h₂ := (Finset.mem_piAntidiag.mp (Finset.mem_coe.mp hb₂)).2
    funext j
    by_cases hj : j ∈ s
    · exact congrFun heq ⟨j, hj⟩
    · rw [show b₁ j = 0 by by_contra hne; exact hj (h₁ j hne),
        show b₂ j = 0 by by_contra hne; exact hj (h₂ j hne)]

private lemma card_filter_count_le_multinomial {α : Type*} [DecidableEq α] [Fintype α]
    (s : Finset α) :
    ∀ {ι : Type*} [Fintype ι] [DecidableEq ι] (m : α → ℕ), ∑ a ∈ s, m a = Fintype.card ι →
      (Finset.univ.filter fun g : ι → α ↦
        (∀ j, g j ∈ s) ∧ ∀ a ∈ s, (Finset.univ.filter fun j ↦ g j = a).card = m a).card ≤
          Nat.multinomial s m := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro ι _ _ m hsum
    simp only [Finset.sum_empty] at hsum
    have hempty : IsEmpty ι := Fintype.card_eq_zero_iff.mp hsum.symm
    have hsub : Subsingleton (ι → α) := inferInstance
    rw [Nat.multinomial_empty]
    exact (Finset.card_filter_le _ _).trans_eq (by simp)
  | @insert a s ha ih =>
    intro ι _ _ m hsum
    rw [Finset.sum_insert ha] at hsum
    rw [Nat.multinomial_insert ha, hsum]
    let P : Finset (Finset ι) := Finset.univ.powersetCard (m a)
    let target := P.sigma fun J ↦
      Finset.univ.filter fun g' : {j : ι // j ∉ J} → α ↦
        (∀ j, g' j ∈ s) ∧ ∀ b ∈ s, (Finset.univ.filter fun j ↦ g' j = b).card = m b
    have hcard_target : target.card ≤ (Fintype.card ι).choose (m a) * Nat.multinomial s m := by
      dsimp only [target]
      rw [Finset.card_sigma]
      calc ∑ J ∈ P, (Finset.univ.filter fun g' : {j : ι // j ∉ J} → α ↦
              (∀ j, g' j ∈ s) ∧ ∀ b ∈ s, (Finset.univ.filter fun j ↦ g' j = b).card = m b).card
          ≤ ∑ _J ∈ P, Nat.multinomial s m := by
            refine Finset.sum_le_sum fun J hJ ↦ ih m ?_
            have hJcard : J.card = m a := (Finset.mem_powersetCard.mp hJ).2
            have hsub := Fintype.card_subtype_compl (fun j : ι ↦ j ∈ J)
            rw [Fintype.card_coe, hJcard] at hsub
            omega
        _ = P.card * Nat.multinomial s m := by rw [Finset.sum_const, smul_eq_mul]
        _ = (Fintype.card ι).choose (m a) * Nat.multinomial s m := by
            simp [P, Finset.card_powersetCard]
    refine le_trans ?_ hcard_target
    refine Finset.card_le_card_of_injOn
      (fun g ↦ ⟨Finset.univ.filter (fun j ↦ g j = a), fun j ↦ g j.1⟩) ?_ ?_
    · intro g hg
      have hg' := (Finset.mem_filter.mp hg).2
      let J : Finset ι := Finset.univ.filter fun j ↦ g j = a
      have hJ : J ∈ P := Finset.mem_powersetCard.mpr
        ⟨Finset.subset_univ _, hg'.2 a (Finset.mem_insert_self a s)⟩
      refine Finset.mem_coe.mpr (Finset.mem_sigma.mpr ⟨hJ, ?_⟩)
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun j ↦ ?_, fun b hb ↦ ?_⟩
      · exact (Finset.mem_insert.mp (hg'.1 j.1)).resolve_left
          fun hga ↦ j.2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hga⟩)
      · have hba : b ≠ a := fun h ↦ ha (h ▸ hb)
        rw [← hg'.2 b (Finset.mem_insert_of_mem hb)]
        refine Finset.card_bij (fun j _ ↦ j.1)
          (fun j hj ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2⟩)
          (fun _ _ _ _ h ↦ Subtype.ext h) (fun j hj ↦ ?_)
        have hgb : g j = b := (Finset.mem_filter.mp hj).2
        have hjJ : j ∉ J := fun hm ↦ hba (hgb.symm.trans (Finset.mem_filter.mp hm).2)
        exact ⟨⟨j, hjJ⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgb⟩, rfl⟩
    · intro g₁ _ g₂ _ heq
      let recov : (J : Finset ι) → ({j : ι // j ∉ J} → α) → ι → α :=
        fun J f j ↦ if hj : j ∈ J then a else f ⟨j, hj⟩
      have hrec : ∀ g : ι → α,
          recov (Finset.univ.filter (fun j ↦ g j = a)) (fun j ↦ g j.1) = g := fun g ↦ by
        ext j; dsimp only [recov]
        split_ifs with hj
        · exact (Finset.mem_filter.mp hj).2.symm
        · rfl
      rw [← hrec g₁, ← hrec g₂]
      exact congrArg (fun p : (J : Finset ι) × ({j : ι // j ∉ J} → α) ↦ recov p.1 p.2) heq

private lemma choose_multinomial_le_exp_entropy {q n : ℕ} (hn : 1 ≤ n) (m : Fin q → ℕ)
    (hm : ∑ a : Fin q, m a = n) :
    (Nat.multinomial Finset.univ m : ℝ) ≤
      Real.exp ((n : ℝ) * finiteShannonEntropy (fun a : Fin q ↦ (m a : ℝ) / n)) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hexp : ∑ a : Fin q, (m a : ℝ) * Real.log ((n : ℝ) / m a) =
      (n : ℝ) * finiteShannonEntropy (fun a : Fin q ↦ (m a : ℝ) / n) := by
    rw [finiteShannonEntropy_def, mul_neg, Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rcases Nat.eq_zero_or_pos (m a) with h0 | hpos
    · simp [h0]
    · have ha_pos : (0 : ℝ) < m a := Nat.cast_pos.mpr hpos
      rw [Real.log_div hn_pos.ne' ha_pos.ne', Real.log_div ha_pos.ne' hn_pos.ne']
      field_simp [hn_pos.ne']
      ring
  rw [← hexp]
  exact PaperLib.Nat.choose_multinomial_le_exp hm

private lemma sliceRank_block_le {r q n : ℕ} {X F : Type*} [Finite X] [CommSemiring F]
    (hr : 1 ≤ r) (B : Fin r → Module.Basis (Fin q) F (X → F)) (T : (Fin r → X) → F)
    (Γ : Finset (Fin r → Fin q)) (hn : 1 ≤ n) (k : (Fin r → Fin q) → ℕ)
    (hk_sum : ∑ α ∈ Γ, k α = n) :
    let typeOf : (Fin n → Γ) → (Fin r → Fin q) → ℕ := fun f α ↦
      (Finset.univ.filter fun j : Fin n ↦ (f j).1 = α).card
    (Function.sliceRank (fun y : Fin r → (Fin n → X) ↦
      ∑ f ∈ Finset.univ.filter (fun f : Fin n → Γ ↦ typeOf f = k),
        (∏ j : Fin n, basisCoeff B T (f j).1) *
          ∏ i : Fin r, ∏ j : Fin n, B i ((f j).1 i) (y i j)) : ℝ) ≤
      Real.exp ((n : ℝ) * supportEntropy Γ) := by
  classical
  have : Nonempty (Fin r) := Fin.pos_iff_nonempty.mp hr
  let typeOf : (Fin n → Γ) → (Fin r → Fin q) → ℕ := fun f α ↦
    (Finset.univ.filter fun j : Fin n ↦ (f j).1 = α).card
  let μ : Γ → ℝ := fun α ↦ (k α.1 : ℝ) / n
  have hn_r : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hμ : IsProbDist μ := isProbDist_iff.mpr ⟨fun _ ↦ by positivity, by
    simp only [μ, ← Finset.sum_div, Finset.sum_coe_sort, ← Nat.cast_sum, hk_sum,
      div_self hn_r.ne']⟩
  obtain ⟨i₀, -, hi₀⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
    (fun i : Fin r ↦ finiteShannonEntropy (marginal (extendSupp Γ μ) i))
  have hi₀_ent : finiteShannonEntropy (marginal (extendSupp Γ μ) i₀) ≤ supportEntropy Γ := by
    have hle := le_supportEntropy_of_isProbDist hr hμ
    exact hi₀.symm.le.trans hle
  let m : Fin q → ℕ := fun a ↦ ∑ α ∈ Γ with α i₀ = a, k α
  have hm_sum : ∑ a : Fin q, m a = n := by
    dsimp only [m]
    exact (Finset.sum_fiberwise Γ (fun α ↦ α i₀) k).trans hk_sum
  have hm_card : ∑ a ∈ (Finset.univ : Finset (Fin q)), m a = Fintype.card (Fin n) := by
    simpa using hm_sum
  have hm_marg : (fun a : Fin q ↦ (m a : ℝ) / n) = marginal (extendSupp Γ μ) i₀ := by
    ext a
    rw [marginal_extendSupp_eq]
    dsimp only [m]
    push_cast
    rw [Finset.sum_div]
    refine Finset.sum_bij (fun α _ ↦ ⟨α, (Finset.mem_filter.mp ‹_›).1⟩)
      (fun α hα ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hα).2⟩)
      (fun _ _ _ _ h ↦ congrArg Subtype.val h)
      (fun x hx ↦ ⟨x.1, Finset.mem_filter.mpr ⟨x.2, (Finset.mem_filter.mp hx).2⟩, rfl⟩)
      (fun α _ ↦ rfl)
  let Gm : Finset (Fin n → Fin q) := Finset.univ.filter fun g : Fin n → Fin q ↦
    (∀ j, g j ∈ (Finset.univ : Finset (Fin q))) ∧
      ∀ a ∈ (Finset.univ : Finset (Fin q)), (Finset.univ.filter fun j ↦ g j = a).card = m a
  have hproj_mem : ∀ f ∈ Finset.univ.filter (fun f : Fin n → Γ ↦ typeOf f = k),
      (fun j : Fin n ↦ (f j).1 i₀) ∈ Gm := by
    intro f hf
    have hfk : typeOf f = k := (Finset.mem_filter.mp hf).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun _ ↦ Finset.mem_univ _, fun a _ ↦ ?_⟩
    rw [Finset.card_eq_sum_card_fiberwise (t := Γ.filter fun α ↦ α i₀ = a)
      (f := fun j ↦ (f j).1) (fun j hj ↦ Finset.mem_filter.mpr
        ⟨(f j).2, (Finset.mem_filter.mp hj).2⟩)]
    refine Finset.sum_congr rfl fun α hα ↦ ?_
    have hαa : α i₀ = a := (Finset.mem_filter.mp hα).2
    rw [← hfk]
    congr 1; ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨h ▸ hαa, h⟩⟩
  let sliceTerm : (Fin n → Fin q) → (Fin r → (Fin n → X)) → F := fun g y ↦
    ∑ f ∈ (Finset.univ.filter (fun f : Fin n → Γ ↦ typeOf f = k)).filter
        (fun f ↦ (fun j ↦ (f j).1 i₀) = g),
      (∏ j : Fin n, basisCoeff B T (f j).1) *
        ∏ i : Fin r, ∏ j : Fin n, B i ((f j).1 i) (y i j)
  have hblock_eq : (fun y : Fin r → (Fin n → X) ↦
      ∑ f ∈ Finset.univ.filter (fun f : Fin n → Γ ↦ typeOf f = k),
        (∏ j : Fin n, basisCoeff B T (f j).1) *
          ∏ i : Fin r, ∏ j : Fin n, B i ((f j).1 i) (y i j)) = ∑ g ∈ Gm, sliceTerm g := by
    ext y; simp only [sliceTerm, Finset.sum_apply]
    exact (Finset.sum_fiberwise_of_maps_to hproj_mem _).symm
  have hslice_term : ∀ g ∈ Gm, Function.IsSlice (sliceTerm g) := by
    intro g _
    rw [Function.isSlice_iff]; refine ⟨i₀, ?_⟩; rw [Function.isModeSlice_iff]
    refine ⟨fun u ↦ ∏ j : Fin n, B i₀ (g j) (u j),
      fun v ↦ ∑ f ∈ (Finset.univ.filter (fun f : Fin n → Γ ↦ typeOf f = k)).filter
          (fun f ↦ (fun j ↦ (f j).1 i₀) = g),
        (∏ j : Fin n, basisCoeff B T (f j).1) *
          ∏ i : {i : Fin r // i ≠ i₀}, ∏ j : Fin n, B i.1 ((f j).1 i.1) (v i j),
      fun y ↦ ?_⟩
    dsimp only [sliceTerm]; rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun f hf ↦ ?_
    have hfg : (fun j ↦ (f j).1 i₀) = g := (Finset.mem_filter.mp hf).2
    have hsplit : ∏ i : Fin r, ∏ j : Fin n, B i ((f j).1 i) (y i j) =
        (∏ j : Fin n, B i₀ (g j) (y i₀ j)) *
          ∏ i : {i : Fin r // i ≠ i₀}, ∏ j : Fin n, B i.1 ((f j).1 i.1) (y i.1 j) := by
      rw [← Finset.mul_prod_erase (Finset.univ : Finset (Fin r)) _ (Finset.mem_univ i₀)]
      congr 1
      · exact Finset.prod_congr rfl fun j _ ↦ by rw [← congrFun hfg j]
      · refine Finset.prod_bij
          (fun (i : Fin r) (hi : i ∈ Finset.univ.erase i₀) ↦
            (⟨i, (Finset.mem_erase.mp hi).1⟩ : {i : Fin r // i ≠ i₀}))
          (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ congrArg Subtype.val h)
          (fun i _ ↦ ⟨i.1, Finset.mem_erase.mpr ⟨i.2, Finset.mem_univ _⟩, rfl⟩)
          (fun _ _ ↦ rfl)
    rw [hsplit]; ring
  have hrank_le : Function.sliceRank (fun y : Fin r → (Fin n → X) ↦
      ∑ f ∈ Finset.univ.filter (fun f : Fin n → Γ ↦ typeOf f = k),
        (∏ j : Fin n, basisCoeff B T (f j).1) *
          ∏ i : Fin r, ∏ j : Fin n, B i ((f j).1 i) (y i j)) ≤
      Nat.multinomial Finset.univ m := by
    rw [hblock_eq]
    calc Function.sliceRank (∑ g ∈ Gm, sliceTerm g)
        ≤ ∑ g ∈ Gm, Function.sliceRank (sliceTerm g) := Function.sliceRank_sum_le Gm _
      _ ≤ ∑ _g ∈ Gm, 1 :=
          Finset.sum_le_sum fun g hg ↦ Function.sliceRank_le_one_of_isSlice (hslice_term g hg)
      _ = Gm.card := by simp
      _ ≤ Nat.multinomial Finset.univ m := by
          dsimp only [Gm]
          convert card_filter_count_le_multinomial Finset.univ m hm_card
  calc (Function.sliceRank _ : ℝ)
      ≤ (Nat.multinomial Finset.univ m : ℝ) := Nat.cast_le.mpr hrank_le
    _ ≤ Real.exp ((n : ℝ) * finiteShannonEntropy (fun a : Fin q ↦ (m a : ℝ) / n)) :=
        choose_multinomial_le_exp_entropy hn m hm_sum
    _ = Real.exp ((n : ℝ) * finiteShannonEntropy (marginal (extendSupp Γ μ) i₀)) := by
        rw [hm_marg]
    _ ≤ Real.exp ((n : ℝ) * supportEntropy Γ) := by gcongr

/-- **Tao–Sawin Finite-Type Support-Entropy Bound**: over any commutative semiring `F` and finite
carrier `X`, for `1 ≤ r`, any product basis `B : Fin r → Module.Basis (Fin q) F (X → F)`, tensor
`T : (Fin r → X) → F`, and `n : ℕ`, the slice rank of `tensorPow T n` satisfies
`(Function.sliceRank (tensorPow T n) : ℝ) ≤
(n + 1) ^ (basisSupport B T).card * Real.exp (n * supportEntropy (basisSupport B T))`. -/
theorem sliceRank_tensorPow_le_exp_supportEntropy {r q : ℕ} {X F : Type*}
    [Finite X] [CommSemiring F] (hr : 1 ≤ r)
    (B : Fin r → Module.Basis (Fin q) F (X → F)) (T : (Fin r → X) → F) (n : ℕ) :
    (Function.sliceRank (tensorPow T n) : ℝ) ≤
      ((n + 1 : ℝ) ^ (basisSupport B T).card) *
        Real.exp ((n : ℝ) * supportEntropy (basisSupport B T)) := by
  classical
  have : Nonempty (Fin r) := Fin.pos_iff_nonempty.mp hr
  set Γ : Finset (Fin r → Fin q) := basisSupport B T
  rcases Nat.eq_zero_or_pos n with rfl | hn_pos
  · have hslice : Function.IsSlice (tensorPow T 0) := by
      rw [Function.isSlice_iff]; refine ⟨⟨0, hr⟩, ?_⟩; rw [Function.isModeSlice_iff]
      exact ⟨fun _ ↦ 1, fun _ ↦ 1, fun _ ↦ by simp⟩
    simpa using Nat.cast_le (α := ℝ).mpr (Function.sliceRank_le_one_of_isSlice hslice)
  · let typeOf : (Fin n → Γ) → (Fin r → Fin q) → ℕ := fun f α ↦
      (Finset.univ.filter fun j : Fin n ↦ (f j).1 = α).card
    have htype_mem : ∀ f : Fin n → Γ, typeOf f ∈ Finset.piAntidiag Γ n := fun f ↦
      Finset.mem_piAntidiag.mpr ⟨by
        simpa [typeOf] using (Finset.card_eq_sum_card_fiberwise
          (s := (Finset.univ : Finset (Fin n))) (t := Γ) (f := fun j ↦ (f j).1)
          (fun j _ ↦ (f j).2)).symm,
        fun α hα ↦ by
          by_contra hαΓ
          exact hα (Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr
            fun j _ heq ↦ hαΓ (heq ▸ (f j).2)))⟩
    let block : ((Fin r → Fin q) → ℕ) → (Fin r → (Fin n → X)) → F := fun k y ↦
      ∑ f ∈ Finset.univ.filter (fun f : Fin n → Γ ↦ typeOf f = k),
        (∏ j : Fin n, basisCoeff B T (f j).1) *
          ∏ i : Fin r, ∏ j : Fin n, B i ((f j).1 i) (y i j)
    have hdecomp : tensorPow T n = ∑ k ∈ Finset.piAntidiag Γ n, block k := by
      ext y
      simp only [tensorPow_apply, Finset.sum_apply, block]
      have hprod : ∏ j : Fin n, T (fun i ↦ y i j) =
          ∑ f : Fin n → Γ, (∏ j : Fin n, basisCoeff B T (f j).1) *
            ∏ i : Fin r, ∏ j : Fin n, B i ((f j).1 i) (y i j) := by
        simp_rw [tensor_eq_sum_basisSupport B T, ← Finset.sum_coe_sort (basisSupport B T)]
        rw [Fintype.prod_sum]
        refine Finset.sum_congr rfl fun f _ ↦ ?_
        rw [Finset.prod_mul_distrib]
        exact congrArg (_ * ·) Finset.prod_comm
      rw [hprod]
      exact (Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.piAntidiag Γ n)
        (g := typeOf) (fun f _ ↦ htype_mem f) _).symm
    have hrank_sum : Function.sliceRank (tensorPow T n) ≤
        ∑ k ∈ Finset.piAntidiag Γ n, Function.sliceRank (block k) :=
      hdecomp ▸ Function.sliceRank_sum_le (Finset.piAntidiag Γ n) block
    calc (Function.sliceRank (tensorPow T n) : ℝ)
        ≤ ∑ k ∈ Finset.piAntidiag Γ n, (Function.sliceRank (block k) : ℝ) := by
            exact_mod_cast hrank_sum
      _ ≤ ∑ _k ∈ Finset.piAntidiag Γ n, Real.exp ((n : ℝ) * supportEntropy Γ) :=
          Finset.sum_le_sum fun k hk ↦
            sliceRank_block_le hr B T Γ hn_pos k (Finset.mem_piAntidiag.mp hk).1
      _ = ((Finset.piAntidiag Γ n).card : ℝ) * Real.exp ((n : ℝ) * supportEntropy Γ) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((n + 1 : ℝ) ^ Γ.card) * Real.exp ((n : ℝ) * supportEntropy Γ) := by
          gcongr; exact_mod_cast card_piAntidiag_le_pow Γ n

/-- Diagonal-embedding corollary of the Tao–Sawin bound: over a field `F`, if `2 ≤ r` and the
restriction of `tensorPow T n` along `φ : Fin r → α → (Fin n → X)` is diagonal on a finite index
set `α`, then
`(Fintype.card α : ℝ) ≤
(n + 1) ^ (basisSupport B T).card * Real.exp (n * supportEntropy (basisSupport B T))`. -/
theorem card_le_exp_supportEntropy_of_diagonal_comp {r q n : ℕ} {X F α : Type*}
    [Finite X] [Field F] [Fintype α] (hr : 2 ≤ r)
    (B : Fin r → Module.Basis (Fin q) F (X → F)) (T : (Fin r → X) → F)
    (φ : Fin r → α → (Fin n → X))
    (hdiag : ∀ a : α, tensorPow T n (fun i ↦ φ i a) ≠ 0)
    (hoff : ∀ x : Fin r → α, tensorPow T n (fun i ↦ φ i (x i)) ≠ 0 → ∃ a : α, x = fun _ ↦ a) :
    (Fintype.card α : ℝ) ≤
      ((n + 1 : ℝ) ^ (basisSupport B T).card) *
        Real.exp ((n : ℝ) * supportEntropy (basisSupport B T)) := by
  have hr1 : 1 ≤ r := Nat.one_le_of_lt hr
  have : Nonempty (Fin r) := Fin.pos_iff_nonempty.mp hr1
  have : Nontrivial (Fin r) := Fin.nontrivial_iff_two_le.mpr hr
  exact (Nat.cast_le.mpr ((Function.card_le_sliceRank_of_diagonal hdiag hoff).trans
    (Function.sliceRank_comp_le (tensorPow T n) φ))).trans
    (sliceRank_tensorPow_le_exp_supportEntropy hr1 B T n)

/-- Diagonal-subset corollary of the Tao–Sawin bound: over a field `F`, if `2 ≤ r` and
`tensorPow T n` is diagonal on `A : Finset (Fin n → X)`, then
`(A.card : ℝ) ≤
(n + 1) ^ (basisSupport B T).card * Real.exp (n * supportEntropy (basisSupport B T))`. -/
theorem card_le_exp_supportEntropy_of_diagonal_tensorPow {r q n : ℕ} {X F : Type*}
    [Finite X] [Field F] (hr : 2 ≤ r)
    (B : Fin r → Module.Basis (Fin q) F (X → F)) (T : (Fin r → X) → F)
    (A : Finset (Fin n → X))
    (hdiag : ∀ a ∈ A, tensorPow T n (fun _ ↦ a) ≠ 0)
    (hoff : ∀ x : Fin r → (Fin n → X), (∀ i, x i ∈ A) →
      tensorPow T n x ≠ 0 → ∃ a, x = fun _ ↦ a) :
    (A.card : ℝ) ≤
      ((n + 1 : ℝ) ^ (basisSupport B T).card) *
        Real.exp ((n : ℝ) * supportEntropy (basisSupport B T)) := by
  have hle := card_le_exp_supportEntropy_of_diagonal_comp (α := A) hr B T
    (fun _ a ↦ a.1) (fun a ↦ hdiag a.1 a.2) fun x hx ↦ by
    obtain ⟨a, ha⟩ := hoff (fun i ↦ (x i).1) (fun i ↦ (x i).2) hx
    have h0 : a = (x ⟨0, by omega⟩).1 := (congrFun ha ⟨0, by omega⟩).symm
    exact ⟨⟨a, h0 ▸ (x ⟨0, by omega⟩).2⟩, funext fun i ↦ Subtype.ext (congrFun ha i)⟩
  simpa using hle

end TaoSawin

/-! ### 2. Concrete `[Nontrivial]` Witnesses over `ZMod 3` -/

section Witnesses

private lemma tensorPow_diag_finThree_finTwo_off {n : ℕ} (x : Fin 3 → (Fin n → Fin 2))
    (hx : tensorPow (fun u : Fin 3 → Fin 2 ↦ if ∀ i, u i = u 0 then (1 : ZMod 3) else 0) n x ≠
      0) : ∃ a : Fin n → Fin 2, x = fun _ ↦ a := by
  refine ⟨x 0, funext fun i ↦ funext fun j ↦ ?_⟩
  by_contra hne
  apply hx
  rw [tensorPow_apply]
  refine Finset.prod_eq_zero (Finset.mem_univ j) ?_
  have hnot : ¬ ∀ k : Fin 3, x k j = x 0 j := fun hall ↦ hne (hall i)
  simp [hnot]

/-- Concrete witness on `Fin 3 → Fin 2` over `ZMod 3` at `n = 2`: the `2`-fold coordinatewise
tensor power of the diagonal indicator has exact slice rank `4`, bounded by the Tao–Sawin right-hand
side `3 ^ 2 * exp (2 * log 2) = 36`. -/
theorem sliceRank_tensorPow_diag_finThree_finTwo_two :
    let B : Fin 3 → Module.Basis (Fin 2) (ZMod 3) (Fin 2 → ZMod 3) :=
      fun _ ↦ Pi.basisFun (ZMod 3) (Fin 2)
    let T : (Fin 3 → Fin 2) → ZMod 3 := fun x ↦ if ∀ i, x i = x 0 then 1 else 0
    Function.sliceRank (tensorPow T 2) = 4 ∧
    ((2 + 1 : ℝ) ^ (basisSupport B T).card) *
      Real.exp ((2 : ℝ) * supportEntropy (basisSupport B T)) = 36 ∧
    (Function.sliceRank (tensorPow T 2) : ℝ) ≤
      ((2 + 1 : ℝ) ^ (basisSupport B T).card) *
        Real.exp ((2 : ℝ) * supportEntropy (basisSupport B T)) := by
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  let B : Fin 3 → Module.Basis (Fin 2) (ZMod 3) (Fin 2 → ZMod 3) :=
    fun _ ↦ Pi.basisFun (ZMod 3) (Fin 2)
  let T : (Fin 3 → Fin 2) → ZMod 3 := fun x ↦ if ∀ i, x i = x 0 then 1 else 0
  have hsr : Function.sliceRank (tensorPow T 2) = 4 := by
    have heq := Function.sliceRank_eq_card_of_diagonal (D := tensorPow T 2)
      (fun a ↦ by simp [T]) tensorPow_diag_finThree_finTwo_off
    have hcard : Fintype.card (Fin 2 → Fin 2) = 4 := by decide
    exact heq.trans hcard
  obtain ⟨_, hsupp, _, hent⟩ := supportEntropy_diag_finThree_finTwo
  have hne01 : (fun _ : Fin 3 ↦ (0 : Fin 2)) ≠ (fun _ : Fin 3 ↦ (1 : Fin 2)) := fun h ↦ by
    have := congrFun h 0; simp at this
  have hcard_supp : (basisSupport B T).card = 2 := by
    rw [hsupp, Finset.card_pair hne01]
  have hrhs : ((2 + 1 : ℝ) ^ (basisSupport B T).card) *
      Real.exp ((2 : ℝ) * supportEntropy (basisSupport B T)) = 36 := by
    rw [hcard_supp, show supportEntropy (basisSupport B T) = Real.log 2 from by rw [hsupp, hent],
      show (2 : ℝ) * Real.log 2 = Real.log (2 ^ 2) from by
        rw [Real.log_pow]; norm_num,
      Real.exp_log (by norm_num)]
    norm_num
  exact ⟨hsr, hrhs, sliceRank_tensorPow_le_exp_supportEntropy (by omega) B T 2⟩

/-- Concrete `[Nontrivial]` diagonal-subset witness on `Fin 2 → Fin 2` over `ZMod 3` at `n = 2`:
`tensorPow T 2` is diagonal on `A = Finset.univ` (`A.card = 4`), instantiating
`card_le_exp_supportEntropy_of_diagonal_tensorPow`. -/
theorem card_le_exp_supportEntropy_diag_finThree_finTwo_two :
    let B : Fin 3 → Module.Basis (Fin 2) (ZMod 3) (Fin 2 → ZMod 3) :=
      fun _ ↦ Pi.basisFun (ZMod 3) (Fin 2)
    let T : (Fin 3 → Fin 2) → ZMod 3 := fun x ↦ if ∀ i, x i = x 0 then 1 else 0
    let A : Finset (Fin 2 → Fin 2) := Finset.univ
    Nontrivial A ∧
    A.card = 4 ∧
    (A.card : ℝ) ≤
      ((2 + 1 : ℝ) ^ (basisSupport B T).card) *
        Real.exp ((2 : ℝ) * supportEntropy (basisSupport B T)) := by
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  let B : Fin 3 → Module.Basis (Fin 2) (ZMod 3) (Fin 2 → ZMod 3) :=
    fun _ ↦ Pi.basisFun (ZMod 3) (Fin 2)
  let T : (Fin 3 → Fin 2) → ZMod 3 := fun x ↦ if ∀ i, x i = x 0 then 1 else 0
  let A : Finset (Fin 2 → Fin 2) := Finset.univ
  have hne : (fun _ : Fin 2 ↦ (0 : Fin 2)) ≠ (fun _ : Fin 2 ↦ (1 : Fin 2)) := fun h ↦ by
    have := congrFun h 0; simp at this
  have hnt : Nontrivial A :=
    ⟨⟨⟨fun _ ↦ 0, Finset.mem_univ _⟩, ⟨fun _ ↦ 1, Finset.mem_univ _⟩,
      fun h ↦ hne (congrArg Subtype.val h)⟩⟩
  have hcard : A.card = 4 := by decide
  have hbound := card_le_exp_supportEntropy_of_diagonal_tensorPow (by omega) B T A
    (fun a _ ↦ by simp [T]) (fun x _ hx ↦ tensorPow_diag_finThree_finTwo_off x hx)
  exact ⟨hnt, hcard, hbound⟩

/-- Exponential-saving `[Nontrivial]` witness on `Fin 3 → Fin 2` over `ZMod 3` at `n = 10`:
the `2`-element-support tensor `S(x) = 1_{x_0 = 0 ∧ x_1 = 0}` has vanishing support entropy, so the
Tao–Sawin bound yields `(Function.sliceRank (tensorPow S 10) : ℝ) ≤ 121 < 2 ^ 10`. -/
theorem sliceRank_tensorPow_pair_finThree_finTwo_ten :
    let B : Fin 3 → Module.Basis (Fin 2) (ZMod 3) (Fin 2 → ZMod 3) :=
      fun _ ↦ Pi.basisFun (ZMod 3) (Fin 2)
    let S : (Fin 3 → Fin 2) → ZMod 3 := fun x ↦ if x 0 = 0 ∧ x 1 = 0 then 1 else 0
    Nontrivial (basisSupport B S) ∧
    (Function.sliceRank (tensorPow S 10) : ℝ) ≤ 121 ∧
    (121 : ℝ) < (2 : ℝ) ^ (10 : ℕ) := by
  let B : Fin 3 → Module.Basis (Fin 2) (ZMod 3) (Fin 2 → ZMod 3) :=
    fun _ ↦ Pi.basisFun (ZMod 3) (Fin 2)
  let S : (Fin 3 → Fin 2) → ZMod 3 := fun x ↦ if x 0 = 0 ∧ x 1 = 0 then 1 else 0
  let Γ : Finset (Fin 3 → Fin 2) := {![0, 0, 0], ![0, 0, 1]}
  have h10 : (1 : ZMod 3) ≠ 0 := by decide
  have hsupp : basisSupport B S = Γ := by
    ext α
    rw [mem_basisSupport, basisCoeff_piBasisFun]
    simp only [Γ, Finset.mem_insert, Finset.mem_singleton, S]
    constructor
    · intro h
      have h01 : α 0 = 0 ∧ α 1 = 0 := by by_contra hnot; simp [hnot] at h
      by_cases h2 : α 2 = 0
      · left; funext i; fin_cases i <;> simp [h01.1, h01.2, h2]
      · have h2' : α 2 = 1 := by omega
        right; funext i; fin_cases i <;> simp [h01.1, h01.2, h2']
    · rintro (rfl | rfl) <;> simp [h10]
  obtain ⟨hntΓ, hzero, _, _⟩ := supportEntropy_pair_finThree_finTwo_lt_log
  have hnt : Nontrivial (basisSupport B S) := by rw [hsupp]; exact hntΓ
  have hne : (![0, 0, 0] : Fin 3 → Fin 2) ≠ ![0, 0, 1] := fun h ↦ by
    have := congrFun h 2; simp at this
  have hcard : (basisSupport B S).card = 2 := by rw [hsupp, Finset.card_pair hne]
  have hts := sliceRank_tensorPow_le_exp_supportEntropy (by omega) B S 10
  rw [hcard, show supportEntropy (basisSupport B S) = 0 from by rw [hsupp]; exact hzero] at hts
  have hle : (Function.sliceRank (tensorPow S 10) : ℝ) ≤ 121 := by
    refine hts.trans_eq ?_; norm_num
  exact ⟨hnt, hle, by norm_num⟩

end Witnesses

end Tensor
