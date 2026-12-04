module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.BigOperators

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Discrete Efron--Stein Concentration and Exact Lower Median

This module provides elementary, measure-free concentration tools on finite product spaces
`Fin M → Fin m` used by Krivine symmetrization (`KrivineSymmetry`):
1. Discrete Efron--Stein variance inequality (`efron_stein_fin`) via `Finset.expect`.
2. Hamming-distance concentration (`hamming_dist_concentration`) for sets of density `≥ 1/2`.
3. Coordinate-frequency concentration (`coordFreq_concentration`) around `M / m`.
4. Exact finite lower median (`lowerMedian`) with permutation invariance (`lowerMedian_comp_equiv`).
-/

public section

noncomputable section

open Finset
open scoped BigOperators

namespace TauCeti

/-! ### Section 1: Elementary discrete Efron--Stein and Hamming concentration -/

section DiscreteEfronStein

private lemma expect_sq_sub_expect_eq {α : Type*} [Fintype α] [Nonempty α] (h : α → ℝ) :
    𝔼 x : α, (h x - 𝔼 y : α, h y) ^ 2 =
      (1 / 2 : ℝ) * 𝔼 x : α, 𝔼 y : α, (h y - h x) ^ 2 := by
  set μ : ℝ := 𝔼 y : α, h y
  have hzero : 𝔼 x : α, (h x - μ) = 0 := by
    rw [Finset.expect_sub_distrib, Finset.expect_const (univ_nonempty (α := α)), sub_self]
  have hrhs : 𝔼 x : α, 𝔼 y : α, (h y - h x) ^ 2 =
      2 * 𝔼 x : α, (h x - μ) ^ 2 := by
    have hexp : ∀ x y : α, (h y - h x) ^ 2 =
        (h y - μ) ^ 2 + (h x - μ) ^ 2 - 2 * ((h y - μ) * (h x - μ)) := fun x y ↦ by ring
    simp_rw [hexp]
    have hinner : ∀ x : α,
        𝔼 y : α, ((h y - μ) ^ 2 + (h x - μ) ^ 2 - 2 * ((h y - μ) * (h x - μ))) =
          (𝔼 y : α, (h y - μ) ^ 2) + (h x - μ) ^ 2 := by
      intro x
      rw [Finset.expect_sub_distrib, Finset.expect_add_distrib,
        Finset.expect_const (univ_nonempty (α := α))]
      have hcross : 𝔼 y : α, 2 * ((h y - μ) * (h x - μ)) = 0 := by
        have hmul : ∀ y : α, 2 * ((h y - μ) * (h x - μ)) = (2 * (h x - μ)) * (h y - μ) :=
          fun y ↦ by ring
        simp_rw [hmul, ← Finset.mul_expect, hzero, mul_zero]
      rw [hcross, sub_zero]
    simp_rw [hinner]
    rw [Finset.expect_add_distrib, Finset.expect_const (univ_nonempty (α := α))]
    ring
  rw [hrhs]
  ring

private lemma expect_sq_sub_expect_nonneg {α : Type*} [Fintype α] [Nonempty α] (h : α → ℝ) :
    (𝔼 x : α, h x) ^ 2 ≤ 𝔼 x : α, (h x) ^ 2 := by
  set μ : ℝ := 𝔼 x : α, h x
  have hnonneg : 0 ≤ 𝔼 x : α, (h x - μ) ^ 2 :=
    Finset.expect_nonneg fun _ _ ↦ sq_nonneg _
  have hexp : 𝔼 x : α, (h x - μ) ^ 2 = (𝔼 x : α, (h x) ^ 2) - μ ^ 2 := by
    have h1 : ∀ x : α, (h x - μ) ^ 2 = (h x) ^ 2 - 2 * μ * h x + μ ^ 2 := fun x ↦ by ring
    simp_rw [h1]
    rw [Finset.expect_add_distrib, Finset.expect_sub_distrib,
      Finset.expect_const (univ_nonempty (α := α)), ← Finset.mul_expect]
    dsimp only [μ]
    ring
  linarith

private lemma expect_fin_cons_sym {M m : ℕ} (f : (Fin (M + 1) → Fin m) → ℝ) :
    𝔼 ω : Fin (M + 1) → Fin m, f ω =
      𝔼 ω' : Fin M → Fin m, 𝔼 x : Fin m, f (Fin.cons x ω') := by
  let e : (Fin M → Fin m) × Fin m ≃ (Fin (M + 1) → Fin m) :=
    (Equiv.prodComm _ _).trans (Fin.consEquiv fun _ ↦ Fin m)
  rw [← Fintype.expect_equiv e (fun p ↦ f (e p)) f (fun _ ↦ rfl)]
  change Finset.expect univ (fun p : (Fin M → Fin m) × Fin m ↦ f (Fin.cons p.2 p.1)) = _
  rw [← Finset.univ_product_univ, Finset.expect_product]

private lemma efron_stein_fin {M m : ℕ} (hm : 0 < m) (f : (Fin M → Fin m) → ℝ) :
    𝔼 ω : Fin M → Fin m, (f ω - 𝔼 ω' : Fin M → Fin m, f ω') ^ 2 ≤
      (1 / 2 : ℝ) * ∑ r : Fin M,
        𝔼 ω : Fin M → Fin m, 𝔼 y : Fin m, (f (Function.update ω r y) - f ω) ^ 2 := by
  have hne_m : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  induction M with
  | zero =>
    have huniv : 𝔼 ω' : Fin 0 → Fin m, f ω' = f Fin.elim0 := by
      have hsub : ∀ ω : Fin 0 → Fin m, f ω = f Fin.elim0 := fun ω ↦
        congrArg f (funext fun i ↦ Fin.elim0 i)
      simp_rw [hsub]
      exact Finset.expect_const (univ_nonempty (α := Fin 0 → Fin m)) _
    have h0 : ∀ ω : Fin 0 → Fin m, (f ω - 𝔼 ω' : Fin 0 → Fin m, f ω') ^ 2 = 0 := fun ω ↦ by
      rw [huniv, show ω = Fin.elim0 from funext fun i ↦ Fin.elim0 i, sub_self, zero_pow two_ne_zero]
    simp_rw [h0]
    simp
  | succ M ih =>
    let g : (Fin M → Fin m) → ℝ := fun ω' ↦ 𝔼 x : Fin m, f (Fin.cons x ω')
    set μ : ℝ := 𝔼 ω : Fin (M + 1) → Fin m, f ω
    have hμ_eq : μ = 𝔼 ω' : Fin M → Fin m, g ω' := expect_fin_cons_sym f
    have htot : 𝔼 ω : Fin (M + 1) → Fin m, (f ω - μ) ^ 2 =
        (𝔼 ω' : Fin M → Fin m, 𝔼 x : Fin m, (f (Fin.cons x ω') - g ω') ^ 2) +
          (𝔼 ω' : Fin M → Fin m, (g ω' - μ) ^ 2) := by
      rw [expect_fin_cons_sym (fun ω ↦ (f ω - μ) ^ 2), ← Finset.expect_add_distrib]
      refine Finset.expect_congr rfl fun ω' _ ↦ ?_
      have hzero : 𝔼 x : Fin m, (f (Fin.cons x ω') - g ω') = 0 := by
        rw [Finset.expect_sub_distrib, Finset.expect_const (univ_nonempty (α := Fin m))]
        exact sub_self _
      have hexp : ∀ x : Fin m, (f (Fin.cons x ω') - μ) ^ 2 =
          (f (Fin.cons x ω') - g ω') ^ 2 + (g ω' - μ) ^ 2 +
            2 * (g ω' - μ) * (f (Fin.cons x ω') - g ω') := fun x ↦ by ring
      simp_rw [hexp]
      rw [Finset.expect_add_distrib, Finset.expect_add_distrib,
        Finset.expect_const (univ_nonempty (α := Fin m)), ← Finset.mul_expect, hzero, mul_zero,
        add_zero]
    have hterm0 : 𝔼 ω' : Fin M → Fin m, 𝔼 x : Fin m, (f (Fin.cons x ω') - g ω') ^ 2 =
        (1 / 2 : ℝ) * 𝔼 ω : Fin (M + 1) → Fin m, 𝔼 y : Fin m,
          (f (Function.update ω 0 y) - f ω) ^ 2 := by
      have h1 : ∀ ω' : Fin M → Fin m,
          𝔼 x : Fin m, (f (Fin.cons x ω') - g ω') ^ 2 =
            (1 / 2 : ℝ) * 𝔼 x : Fin m, 𝔼 y : Fin m,
              (f (Fin.cons y ω') - f (Fin.cons x ω')) ^ 2 := fun ω' ↦
        expect_sq_sub_expect_eq (fun x ↦ f (Fin.cons x ω'))
      simp_rw [h1, ← Finset.mul_expect]
      congr 1
      rw [expect_fin_cons_sym (fun ω ↦ 𝔼 y : Fin m, (f (Function.update ω 0 y) - f ω) ^ 2)]
      refine Finset.expect_congr rfl fun ω' _ ↦ Finset.expect_congr rfl fun x _ ↦
        Finset.expect_congr rfl fun y _ ↦ ?_
      rw [Fin.update_cons_zero]
    have hterm_rest : 𝔼 ω' : Fin M → Fin m, (g ω' - μ) ^ 2 ≤
        (1 / 2 : ℝ) * ∑ r : Fin M,
          𝔼 ω : Fin (M + 1) → Fin m, 𝔼 y : Fin m,
            (f (Function.update ω r.succ y) - f ω) ^ 2 := by
      rw [hμ_eq]
      refine (ih g).trans ?_
      refine mul_le_mul_of_nonneg_left (sum_le_sum fun r _ ↦ ?_) (by norm_num)
      rw [expect_fin_cons_sym (fun ω ↦ 𝔼 y : Fin m, (f (Function.update ω r.succ y) - f ω) ^ 2)]
      refine Finset.expect_le_expect fun ω' _ ↦ ?_
      rw [Finset.expect_comm]
      refine Finset.expect_le_expect fun y _ ↦ ?_
      have hsub : g (Function.update ω' r y) - g ω' =
          𝔼 x : Fin m, (f (Fin.cons x (Function.update ω' r y)) - f (Fin.cons x ω')) := by
        dsimp only [g]
        rw [Finset.expect_sub_distrib]
      rw [hsub]
      refine (expect_sq_sub_expect_nonneg _).trans (le_of_eq ?_)
      refine Finset.expect_congr rfl fun x _ ↦ ?_
      have hupd : Function.update (Fin.cons x ω' : Fin (M + 1) → Fin m) r.succ y =
          Fin.cons x (Function.update ω' r y) := by
        ext j; cases j using Fin.cases <;> simp [Function.update_apply, (Fin.succ_ne_zero r).symm]
      rw [hupd]
    rw [htot, Fin.sum_univ_succ, mul_add]
    linarith [hterm0, hterm_rest]

private lemma var_le_of_lipschitz {M m : ℕ} (hm : 0 < m) (f : (Fin M → Fin m) → ℝ)
    (hlip : ∀ (ω : Fin M → Fin m) (r : Fin M) (y : Fin m),
      |f (Function.update ω r y) - f ω| ≤ 1) :
    𝔼 ω : Fin M → Fin m, (f ω - 𝔼 ω' : Fin M → Fin m, f ω') ^ 2 ≤ (M : ℝ) / 2 := by
  refine (efron_stein_fin hm f).trans ?_
  have hterm : ∀ r : Fin M,
      𝔼 ω : Fin M → Fin m, 𝔼 y : Fin m, (f (Function.update ω r y) - f ω) ^ 2 ≤ 1 := by
    intro r
    have h1 : ∀ (ω : Fin M → Fin m) (y : Fin m),
        (f (Function.update ω r y) - f ω) ^ 2 ≤ 1 := fun ω y ↦ by
      have hle := hlip ω r y
      rw [← sq_abs]
      nlinarith [abs_nonneg (f (Function.update ω r y) - f ω)]
    have hne_m : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
    calc 𝔼 ω : Fin M → Fin m, 𝔼 y : Fin m, (f (Function.update ω r y) - f ω) ^ 2
        ≤ 𝔼 _ω : Fin M → Fin m, 𝔼 _y : Fin m, (1 : ℝ) :=
          Finset.expect_le_expect fun ω _ ↦ Finset.expect_le_expect fun y _ ↦ h1 ω y
      _ = 1 := by
          rw [Finset.expect_const (univ_nonempty (α := Fin m)),
            Finset.expect_const (univ_nonempty (α := Fin M → Fin m))]
  calc (1 / 2 : ℝ) * ∑ r : Fin M,
        𝔼 ω : Fin M → Fin m, 𝔼 y : Fin m, (f (Function.update ω r y) - f ω) ^ 2
      ≤ (1 / 2 : ℝ) * ∑ _r : Fin M, (1 : ℝ) :=
        mul_le_mul_of_nonneg_left (sum_le_sum fun r _ ↦ hterm r) (by norm_num)
    _ = (M : ℝ) / 2 := by simp; ring

private lemma markov_card_le {α : Type*} [Fintype α] [Nonempty α] (f : α → ℝ)
    (hf : ∀ x, 0 ≤ f x) {t : ℝ} (ht : 0 < t) :
    ((univ.filter fun x : α ↦ t ≤ f x).card : ℝ) / (Fintype.card α : ℝ) ≤
      (𝔼 x : α, f x) / t := by
  have hcard_pos : (0 : ℝ) < (Fintype.card α : ℝ) := Nat.cast_pos.2 Fintype.card_pos
  rw [Finset.expect_eq_sum_div_card, Finset.card_univ]
  let S := univ.filter fun x : α ↦ t ≤ f x
  have h1 : (S.card : ℝ) * t ≤ ∑ x ∈ S, f x := by
    calc (S.card : ℝ) * t = ∑ _x ∈ S, t := by simp
      _ ≤ ∑ x ∈ S, f x := sum_le_sum fun x hx ↦ (mem_filter.1 hx).2
  have h2 : ∑ x ∈ S, f x ≤ ∑ x : α, f x :=
    sum_le_sum_of_subset_of_nonneg (subset_univ S) fun x _ _ ↦ hf x
  have h3 : (S.card : ℝ) ≤ (∑ x : α, f x) / t := (le_div_iff₀ ht).2 (h1.trans h2)
  calc (S.card : ℝ) / (Fintype.card α : ℝ)
      ≤ ((∑ x : α, f x) / t) / (Fintype.card α : ℝ) :=
        div_le_div_of_nonneg_right h3 hcard_pos.le
    _ = (∑ x : α, f x) / (Fintype.card α : ℝ) / t := by ring

/-- Hamming distance between two assignments `ω, α : Fin M → Fin m`. -/
@[expose] def hammingDist {M m : ℕ} (ω α : Fin M → Fin m) : ℕ :=
  (univ.filter fun r : Fin M ↦ ω r ≠ α r).card

@[simp] lemma hammingDist_self {M m : ℕ} (ω : Fin M → Fin m) : hammingDist ω ω = 0 := by
  simp [hammingDist]

private lemma hammingDist_update_le {M m : ℕ} (ω α : Fin M → Fin m) (r : Fin M) (y : Fin m) :
    hammingDist (Function.update ω r y) α ≤ hammingDist ω α + 1 := by
  dsimp only [hammingDist]
  have hsub : (univ.filter fun i : Fin M ↦ Function.update ω r y i ≠ α i) ⊆
      insert r (univ.filter fun i : Fin M ↦ ω i ≠ α i) := by
    intro i hi
    simp only [mem_filter, mem_univ, true_and, mem_insert] at hi ⊢
    by_cases hir : i = r
    · exact Or.inl hir
    · rw [Function.update_of_ne hir] at hi
      exact Or.inr hi
  exact (card_le_card hsub).trans (card_insert_le _ _)

private lemma hammingDist_le_update_add_one {M m : ℕ} (ω α : Fin M → Fin m) (r : Fin M)
    (y : Fin m) :
    hammingDist ω α ≤ hammingDist (Function.update ω r y) α + 1 := by
  have h := hammingDist_update_le (Function.update ω r y) α r (ω r)
  simpa [Function.update_idem, Function.update_eq_self] using h

/-- Hamming-distance concentration for any event `A ⊆ (Fin M → Fin m)` of density `≥ 1/2`. -/
lemma hamming_dist_concentration {M m : ℕ} (hm : 0 < m)
    (A : Finset (Fin M → Fin m)) (hA_half : Fintype.card (Fin M → Fin m) ≤ 2 * A.card)
    {t : ℝ} (ht : 0 < t) :
    ((univ.filter fun ω : Fin M → Fin m ↦ ∀ α ∈ A, t ≤ (hammingDist ω α : ℝ)).card : ℝ) /
        (Fintype.card (Fin M → Fin m) : ℝ) ≤
      (3 / 2 : ℝ) * (M : ℝ) / t ^ 2 := by
  have hne_m : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  have hA_ne : A.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    subst h
    have := Fintype.card_pos (α := Fin M → Fin m)
    simp at hA_half
    omega
  let dNat : (Fin M → Fin m) → ℕ := fun ω ↦ A.inf' hA_ne (hammingDist ω)
  let d : (Fin M → Fin m) → ℝ := fun ω ↦ (dNat ω : ℝ)
  have hd_lip : ∀ (ω : Fin M → Fin m) (r : Fin M) (y : Fin m),
      |d (Function.update ω r y) - d ω| ≤ 1 := by
    intro ω r y
    have hle1 : dNat (Function.update ω r y) ≤ dNat ω + 1 := by
      obtain ⟨α, hα, hmin⟩ := Finset.exists_mem_eq_inf' hA_ne (hammingDist ω)
      dsimp only [dNat]
      rw [hmin]
      exact (Finset.inf'_le (hammingDist (Function.update ω r y)) hα).trans
        (hammingDist_update_le ω α r y)
    have hle2 : dNat ω ≤ dNat (Function.update ω r y) + 1 := by
      obtain ⟨α, hα, hmin⟩ :=
        Finset.exists_mem_eq_inf' hA_ne (hammingDist (Function.update ω r y))
      dsimp only [dNat]
      rw [hmin]
      exact (Finset.inf'_le (hammingDist ω) hα).trans (hammingDist_le_update_add_one ω α r y)
    have h1 : d (Function.update ω r y) ≤ d ω + 1 := by dsimp only [d]; exact_mod_cast hle1
    have h2 : d ω ≤ d (Function.update ω r y) + 1 := by dsimp only [d]; exact_mod_cast hle2
    rw [abs_le]; constructor <;> linarith
  have hvar : 𝔼 ω : Fin M → Fin m, (d ω - 𝔼 ω', d ω') ^ 2 ≤ (M : ℝ) / 2 :=
    var_le_of_lipschitz hm d hd_lip
  have hd_zero_on_A : ∀ ω ∈ A, d ω = 0 := fun ω hω ↦ by
    dsimp only [d, dNat]
    have hle : A.inf' hA_ne (hammingDist ω) ≤ 0 := by
      rw [← hammingDist_self ω]
      exact Finset.inf'_le (hammingDist ω) hω
    have h0 : A.inf' hA_ne (hammingDist ω) = 0 := Nat.eq_zero_of_le_zero hle
    rw [h0, Nat.cast_zero]
  set μ : ℝ := 𝔼 ω : Fin M → Fin m, d ω
  have hμ_sq : μ ^ 2 ≤ (M : ℝ) := by
    have hcard_pos : (0 : ℝ) < (Fintype.card (Fin M → Fin m) : ℝ) :=
      Nat.cast_pos.2 Fintype.card_pos
    have hsum_ge : (A.card : ℝ) * μ ^ 2 ≤ ∑ ω : Fin M → Fin m, (d ω - μ) ^ 2 := by
      calc (A.card : ℝ) * μ ^ 2
          = ∑ ω ∈ A, (d ω - μ) ^ 2 := by
              rw [show (A.card : ℝ) * μ ^ 2 = ∑ _ω ∈ A, μ ^ 2 by simp]
              refine sum_congr rfl fun ω hω ↦ ?_
              rw [hd_zero_on_A ω hω, zero_sub, neg_sq]
        _ ≤ ∑ ω : Fin M → Fin m, (d ω - μ) ^ 2 :=
              sum_le_sum_of_subset_of_nonneg (subset_univ A) fun _ _ _ ↦ sq_nonneg _
    have hdiv : ((A.card : ℝ) / (Fintype.card (Fin M → Fin m) : ℝ)) * μ ^ 2 ≤ (M : ℝ) / 2 := by
      calc ((A.card : ℝ) / (Fintype.card (Fin M → Fin m) : ℝ)) * μ ^ 2
          = ((A.card : ℝ) * μ ^ 2) / (Fintype.card (Fin M → Fin m) : ℝ) := by ring
        _ ≤ (∑ ω : Fin M → Fin m, (d ω - μ) ^ 2) / (Fintype.card (Fin M → Fin m) : ℝ) :=
              div_le_div_of_nonneg_right hsum_ge hcard_pos.le
        _ = 𝔼 ω : Fin M → Fin m, (d ω - μ) ^ 2 := by
              rw [Finset.expect_eq_sum_div_card, Finset.card_univ]
        _ ≤ (M : ℝ) / 2 := hvar
    have hhalf : (1 / 2 : ℝ) ≤ (A.card : ℝ) / (Fintype.card (Fin M → Fin m) : ℝ) := by
      rw [div_le_div_iff₀ (by norm_num) hcard_pos]
      have : (Fintype.card (Fin M → Fin m) : ℝ) ≤ 2 * (A.card : ℝ) := by exact_mod_cast hA_half
      linarith
    have h2 : (1 / 2 : ℝ) * μ ^ 2 ≤ (M : ℝ) / 2 :=
      (mul_le_mul_of_nonneg_right hhalf (sq_nonneg μ)).trans hdiv
    linarith
  have hd_sq : 𝔼 ω : Fin M → Fin m, (d ω) ^ 2 ≤ (3 / 2 : ℝ) * (M : ℝ) := by
    have hvar_eq : 𝔼 ω : Fin M → Fin m, (d ω - μ) ^ 2 =
        (𝔼 ω : Fin M → Fin m, (d ω) ^ 2) - μ ^ 2 := by
      have h1 : ∀ ω, (d ω - μ) ^ 2 = (d ω) ^ 2 - 2 * μ * d ω + μ ^ 2 := fun ω ↦ by ring
      simp_rw [h1]
      rw [Finset.expect_add_distrib, Finset.expect_sub_distrib,
        Finset.expect_const (univ_nonempty (α := Fin M → Fin m)), ← Finset.mul_expect]
      dsimp only [μ]; ring
    linarith
  have hsub : (univ.filter fun ω : Fin M → Fin m ↦ ∀ α ∈ A, t ≤ (hammingDist ω α : ℝ)) ⊆
      (univ.filter fun ω : Fin M → Fin m ↦ t ^ 2 ≤ (d ω) ^ 2) := by
    intro ω hω
    simp only [mem_filter, mem_univ, true_and] at hω ⊢
    obtain ⟨α, hα, hmin⟩ := Finset.exists_mem_eq_inf' hA_ne (hammingDist ω)
    have htle : t ≤ d ω := by
      dsimp only [d, dNat]; rw [hmin]; exact hω α hα
    nlinarith
  have hmarkov := markov_card_le (fun ω : Fin M → Fin m ↦ (d ω) ^ 2)
    (fun _ ↦ sq_nonneg _) (sq_pos_of_pos ht)
  have hcard_le :
      ((univ.filter fun ω : Fin M → Fin m ↦ ∀ α ∈ A, t ≤ (hammingDist ω α : ℝ)).card : ℝ) ≤
        ((univ.filter fun ω : Fin M → Fin m ↦ t ^ 2 ≤ (d ω) ^ 2).card : ℝ) :=
    Nat.cast_le.2 (card_le_card hsub)
  exact (div_le_div_of_nonneg_right hcard_le (Nat.cast_nonneg _)).trans
    (hmarkov.trans (div_le_div_of_nonneg_right hd_sq (sq_pos_of_pos ht).le))

/-- Number of coordinates assigned to `i : Fin m` under `ω : Fin M → Fin m`. -/
@[expose] def coordFreq {M m : ℕ} (i : Fin m) (ω : Fin M → Fin m) : ℝ :=
  ((univ.filter fun r : Fin M ↦ ω r = i).card : ℝ)

private lemma expect_coordFreq {M m : ℕ} (hm : 0 < m) (i : Fin m) :
    𝔼 ω : Fin M → Fin m, coordFreq i ω = (M : ℝ) / (m : ℝ) := by
  have hne_m : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  have hcoord : ∀ r : Fin M,
      𝔼 ω : Fin M → Fin m, (if ω r = i then (1 : ℝ) else 0) = 1 / (m : ℝ) := by
    intro r
    have hconst : ∀ j : Fin m,
        𝔼 ω : Fin M → Fin m, (if ω r = j then (1 : ℝ) else 0) =
          𝔼 ω : Fin M → Fin m, (if ω r = i then (1 : ℝ) else 0) := by
      intro j
      let e : (Fin M → Fin m) ≃ (Fin M → Fin m) :=
        { toFun := fun ω ↦ Function.update ω r (Equiv.swap i j (ω r))
          invFun := fun ω ↦ Function.update ω r (Equiv.swap i j (ω r))
          left_inv := fun ω ↦ by
            ext k; by_cases hk : k = r
            · subst hk; simp
            · simp [Function.update_of_ne hk]
          right_inv := fun ω ↦ by
            ext k; by_cases hk : k = r
            · subst hk; simp
            · simp [Function.update_of_ne hk] }
      rw [← Fintype.expect_equiv e (fun ω ↦ if e ω r = j then (1 : ℝ) else 0)
        (fun ω ↦ if ω r = j then (1 : ℝ) else 0) (fun _ ↦ rfl)]
      refine Finset.expect_congr rfl fun ω _ ↦ ?_
      change (if Function.update ω r (Equiv.swap i j (ω r)) r = j then (1 : ℝ) else 0) = _
      rw [Function.update_self]
      have hiff : Equiv.swap i j (ω r) = j ↔ ω r = i := by
        constructor
        · intro h; have := congrArg (Equiv.swap i j) h; simpa using this
        · intro h; simp [h]
      simp [hiff]
    have hsum1 : ∑ j : Fin m, 𝔼 ω : Fin M → Fin m, (if ω r = j then (1 : ℝ) else 0) = 1 := by
      rw [← Finset.expect_sum_comm]
      have h1 : ∀ ω : Fin M → Fin m, ∑ j : Fin m, (if ω r = j then (1 : ℝ) else 0) = 1 :=
        fun ω ↦ by simp
      simp_rw [h1]
      exact Finset.expect_const (univ_nonempty (α := Fin M → Fin m)) _
    simp_rw [hconst] at hsum1
    simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum1
    exact eq_one_div_of_mul_eq_one_right hsum1
  have hfreq_sum : ∀ ω : Fin M → Fin m,
      coordFreq i ω = ∑ r : Fin M, (if ω r = i then (1 : ℝ) else 0) := fun ω ↦ by
    simp [coordFreq, Finset.sum_boole]
  simp_rw [hfreq_sum]
  rw [Finset.expect_sum_comm]
  simp_rw [hcoord]
  simp; ring

/-- Coordinate-frequency concentration around `M / m`. -/
lemma coordFreq_concentration {M m : ℕ} (hm : 0 < m) (i : Fin m)
    {t : ℝ} (ht : 0 < t) :
    ((univ.filter fun ω : Fin M → Fin m ↦ t ≤ |coordFreq i ω - (M : ℝ) / (m : ℝ)|).card : ℝ) /
        (Fintype.card (Fin M → Fin m) : ℝ) ≤
      ((M : ℝ) / 2) / t ^ 2 := by
  have hne_m : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  have hlip : ∀ (ω : Fin M → Fin m) (r : Fin M) (y : Fin m),
      |coordFreq i (Function.update ω r y) - coordFreq i ω| ≤ 1 := by
    intro ω r y
    have hsub1 : (univ.filter fun k : Fin M ↦ Function.update ω r y k = i) ⊆
        insert r (univ.filter fun k : Fin M ↦ ω k = i) := by
      intro k hk
      simp only [mem_filter, mem_univ, true_and, mem_insert] at hk ⊢
      by_cases hkr : k = r
      · exact Or.inl hkr
      · rw [Function.update_of_ne hkr] at hk; exact Or.inr hk
    have hsub2 : (univ.filter fun k : Fin M ↦ ω k = i) ⊆
        insert r (univ.filter fun k : Fin M ↦ Function.update ω r y k = i) := by
      intro k hk
      simp only [mem_filter, mem_univ, true_and, mem_insert] at hk ⊢
      by_cases hkr : k = r
      · exact Or.inl hkr
      · rw [Function.update_of_ne hkr]; exact Or.inr hk
    have h1 : coordFreq i (Function.update ω r y) ≤ coordFreq i ω + 1 := by
      dsimp only [coordFreq]
      exact_mod_cast (card_le_card hsub1).trans (card_insert_le _ _)
    have h2 : coordFreq i ω ≤ coordFreq i (Function.update ω r y) + 1 := by
      dsimp only [coordFreq]
      exact_mod_cast (card_le_card hsub2).trans (card_insert_le _ _)
    rw [abs_le]; constructor <;> linarith
  have hvar := var_le_of_lipschitz hm (coordFreq i) hlip
  rw [expect_coordFreq hm i] at hvar
  have hsub : (univ.filter fun ω : Fin M → Fin m ↦ t ≤ |coordFreq i ω - (M : ℝ) / (m : ℝ)|) ⊆
      (univ.filter fun ω : Fin M → Fin m ↦ t ^ 2 ≤ (coordFreq i ω - (M : ℝ) / (m : ℝ)) ^ 2) := by
    intro ω hω
    simp only [mem_filter, mem_univ, true_and] at hω ⊢
    have hsq : t ^ 2 ≤ |coordFreq i ω - (M : ℝ) / (m : ℝ)| ^ 2 := by nlinarith [ht]
    rwa [sq_abs] at hsq
  have hmarkov := markov_card_le (fun ω : Fin M → Fin m ↦ (coordFreq i ω - (M : ℝ) / (m : ℝ)) ^ 2)
    (fun _ ↦ sq_nonneg _) (sq_pos_of_pos ht)
  exact (div_le_div_of_nonneg_right (Nat.cast_le.2 (card_le_card hsub))
    (Nat.cast_nonneg _)).trans
    (hmarkov.trans (div_le_div_of_nonneg_right hvar (sq_pos_of_pos ht).le))

end DiscreteEfronStein

/-! ### Section 2: Lower median and permutation invariance -/

section LowerMedian

private lemma lowerMedian_candidates_nonempty {α : Type*} [Fintype α] [Nonempty α] (F : α → ℝ) :
    ((univ.image F).filter fun t ↦
      Fintype.card α ≤ 2 * (univ.filter fun ω : α ↦ F ω ≤ t).card).Nonempty := by
  obtain ⟨ω_max, _, hmax⟩ := Finset.exists_max_image univ F univ_nonempty
  refine ⟨F ω_max, mem_filter.2 ⟨mem_image_of_mem F (mem_univ _), ?_⟩⟩
  have hall : (univ.filter fun ω : α ↦ F ω ≤ F ω_max) = univ := by
    ext ω; simp [hmax ω (mem_univ ω)]
  rw [hall, card_univ]
  omega

/-- Exact finite lower median of a real-valued function on a nonempty finite type. -/
def lowerMedian {α : Type*} [Fintype α] [Nonempty α] (F : α → ℝ) : ℝ :=
  ((univ.image F).filter fun t ↦
    Fintype.card α ≤ 2 * (univ.filter fun ω : α ↦ F ω ≤ t).card).min'
      (lowerMedian_candidates_nonempty F)

lemma lowerMedian_le_half {α : Type*} [Fintype α] [Nonempty α] (F : α → ℝ) :
    Fintype.card α ≤ 2 * (univ.filter fun ω : α ↦ F ω ≤ lowerMedian F).card :=
  (mem_filter.1 (Finset.min'_mem _ (lowerMedian_candidates_nonempty F))).2

lemma lowerMedian_ge_half {α : Type*} [Fintype α] [Nonempty α] (F : α → ℝ) :
    Fintype.card α ≤ 2 * (univ.filter fun ω : α ↦ lowerMedian F ≤ F ω).card := by
  classical
  let S_lt := (univ.image F).filter fun t ↦ t < lowerMedian F
  by_cases hne : S_lt.Nonempty
  · set t₀ := S_lt.max' hne
    have ht₀_mem := Finset.max'_mem S_lt hne
    have ht₀_img : t₀ ∈ univ.image F := (mem_filter.1 ht₀_mem).1
    have ht₀_lt : t₀ < lowerMedian F := (mem_filter.1 ht₀_mem).2
    have ht₀_not : ¬Fintype.card α ≤ 2 * (univ.filter fun ω : α ↦ F ω ≤ t₀).card := by
      intro hge
      have hmem : t₀ ∈ (univ.image F).filter fun t ↦
          Fintype.card α ≤ 2 * (univ.filter fun ω : α ↦ F ω ≤ t).card :=
        mem_filter.2 ⟨ht₀_img, hge⟩
      have hmin := Finset.min'_le _ t₀ hmem
      exact (not_le.2 ht₀_lt) hmin
    have hcomp :
        (univ.filter fun ω : α ↦ F ω ≤ t₀) ∪ (univ.filter fun ω : α ↦ lowerMedian F ≤ F ω) =
          univ := by
      ext ω
      simp only [mem_union, mem_filter, mem_univ, true_and, iff_true]
      by_cases hle : lowerMedian F ≤ F ω
      · exact Or.inr hle
      · push Not at hle
        exact Or.inl (Finset.le_max' S_lt (F ω)
          (mem_filter.2 ⟨mem_image_of_mem F (mem_univ _), hle⟩))
    have hdisj : Disjoint (univ.filter fun ω : α ↦ F ω ≤ t₀)
        (univ.filter fun ω : α ↦ lowerMedian F ≤ F ω) := by
      rw [Finset.disjoint_left]
      intro ω h1 h2
      simp only [mem_filter] at h1 h2
      linarith
    have hcard_add : (univ.filter fun ω : α ↦ F ω ≤ t₀).card +
        (univ.filter fun ω : α ↦ lowerMedian F ≤ F ω).card = Fintype.card α := by
      rw [← Finset.card_union_of_disjoint hdisj, hcomp, card_univ]
    omega
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    have hall : (univ.filter fun ω : α ↦ lowerMedian F ≤ F ω) = univ := by
      ext ω
      simp only [mem_filter, mem_univ, true_and, iff_true]
      by_contra hlt
      push Not at hlt
      have : F ω ∈ S_lt := mem_filter.2 ⟨mem_image_of_mem F (mem_univ _), hlt⟩
      rw [hne] at this
      exact notMem_empty _ this
    rw [hall, card_univ]
    omega

lemma lowerMedian_comp_equiv {α : Type*} [Fintype α] [Nonempty α]
    (F : α → ℝ) (e : α ≃ α) :
    lowerMedian (F ∘ e) = lowerMedian F := by
  dsimp only [lowerMedian]
  have hset : ((univ.image (F ∘ e)).filter fun t ↦
      Fintype.card α ≤ 2 * (univ.filter fun ω : α ↦ (F ∘ e) ω ≤ t).card) =
      ((univ.image F).filter fun t ↦
      Fintype.card α ≤ 2 * (univ.filter fun ω : α ↦ F ω ≤ t).card) := by
    have himg : univ.image (F ∘ e) = univ.image F := by
      ext t; simp only [mem_image, mem_univ, true_and, Function.comp_apply]
      exact ⟨fun ⟨ω, h⟩ ↦ ⟨e ω, h⟩, fun ⟨ω, h⟩ ↦ ⟨e.symm ω, by simpa using h⟩⟩
    rw [himg]
    refine filter_congr fun t _ ↦ ?_
    have hcard : (univ.filter fun ω : α ↦ F (e ω) ≤ t).card =
        (univ.filter fun ω : α ↦ F ω ≤ t).card := by
      refine Finset.card_bij (fun ω _ ↦ e ω) ?_ ?_ ?_
      · intro ω hω; simpa using hω
      · intro ω₁ _ ω₂ _ h; exact e.injective h
      · intro ω hω; exact ⟨e.symm ω, by simpa using hω, by simp⟩
    simp only [Function.comp_apply, hcard]
  congr 1

end LowerMedian

end TauCeti

end
