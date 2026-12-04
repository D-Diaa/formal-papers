module

public import PaperLib.Dynamics.Amenable.BorelFlagManifold
public import PaperLib.Dynamics.Amenable.StoneCechBoundary

import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Group.LIntegral
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import TauCeti.GroupTheory.FreeGroup.PingPong

/-!
# Topological Amenability and Non-Amenability Contrast on the Full Flag Manifold of `SL(3, ℝ)`

Building on `PaperLib.Dynamics.Amenable.BorelFlagManifold` (the continuous Gram–Schmidt Iwasawa
decomposition `SL(3, ℝ) = SO(3, ℝ) · B_+`, the sign factorization `borelSubgroup = F₄ · B_+`, and
the compact Hausdorff full flag manifold `SL(3, ℝ) ⧸ borelSubgroup` / `BorelFlagManifold`), this
module proves under standard Lean axioms that every discrete subgroup of `SL(3, ℝ)` —
in particular `SL(3, ℤ)` — acts topologically amenably on the full flag manifold, in sharp
contrast with the failure of topological amenability for `SL(3, ℤ)` on any space carrying an
invariant Borel probability measure.

## Main declarations

* `Matrix.SpecialLinearGroup.isTopologicallyAmenable_borelQuotient_of_entry_sep`,
  `Matrix.SpecialLinearGroup.isTopologicallyAmenable_borelQuotient_of_discrete`,
  `Matrix.SpecialLinearGroup.isTopologicallyAmenable_int_borelQuotient`,
  `Matrix.SpecialLinearGroup.isTopologicallyAmenable_int_borelFlagManifold`:
  topological amenability of discrete and `SL(3, ℤ)` actions on the full flag manifold.
* `Matrix.SpecialLinearGroup.freeGroupEmbeddingInt`,
  `Matrix.SpecialLinearGroup.coe_freeGroupEmbeddingInt_of_zero`,
  `Matrix.SpecialLinearGroup.coe_freeGroupEmbeddingInt_of_one`,
  `Matrix.SpecialLinearGroup.injective_freeGroupEmbeddingInt`,
  `Matrix.SpecialLinearGroup.not_isTopologicallyAmenable_int_of_invariantProbMeasure`,
  `Matrix.SpecialLinearGroup.not_isTopologicallyAmenable_int_bool`:
  ping-pong embedding of `FreeGroup (Fin 2)` into `SL(3, ℤ)` and non-amenability obstruction.
-/

public section

noncomputable section

open Filter Finset Function MeasureTheory Set
open scoped ENNReal Pointwise Topology

namespace Matrix.SpecialLinearGroup

/-! ### 1. Topological amenability of discrete subgroup actions on `SL(3, ℝ) ⧸ borelSubgroup` -/

section Amenability

private def frobSq (A : Matrix (Fin 3) (Fin 3) ℝ) : ℝ := ∑ i : Fin 3, ∑ j : Fin 3, (A i j) ^ 2

private lemma frobSq_nonneg (A : Matrix (Fin 3) (Fin 3) ℝ) : 0 ≤ frobSq A :=
  Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

private lemma continuous_frobSq : Continuous frobSq :=
  continuous_finsetSum _ fun i _ ↦ continuous_finsetSum _ fun j _ ↦
    ((continuous_id.matrix_elem i j).pow 2)

private lemma abs_entry_le_of_frobSq_le {A : Matrix (Fin 3) (Fin 3) ℝ} {R : ℝ} (hR : 0 ≤ R)
    (h : frobSq A ≤ R ^ 2) (i j : Fin 3) : |A i j| ≤ R := by
  have h1 : (A i j) ^ 2 ≤ ∑ k : Fin 3, (A i k) ^ 2 :=
    Finset.single_le_sum (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ j)
  have h2 : ∑ k : Fin 3, (A i k) ^ 2 ≤ frobSq A :=
    Finset.single_le_sum (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i)
  have hsq : |A i j| ^ 2 ≤ R ^ 2 := by rw [sq_abs]; exact (h1.trans h2).trans h
  nlinarith [abs_nonneg (A i j)]

private lemma frobSq_mul_le (A B : Matrix (Fin 3) (Fin 3) ℝ) :
    frobSq (A * B) ≤ frobSq A * frobSq B := by
  have hcs (i j : Fin 3) :
      ((A * B) i j) ^ 2 ≤ (∑ k : Fin 3, (A i k) ^ 2) * (∑ k : Fin 3, (B k j) ^ 2) := by
    rw [Matrix.mul_apply]; simp only [Fin.sum_univ_three]
    nlinarith [sq_nonneg (A i 0 * B 1 j - A i 1 * B 0 j),
      sq_nonneg (A i 0 * B 2 j - A i 2 * B 0 j), sq_nonneg (A i 1 * B 2 j - A i 2 * B 1 j)]
  calc frobSq (A * B)
      ≤ ∑ i : Fin 3, ∑ j : Fin 3, (∑ k : Fin 3, (A i k) ^ 2) * (∑ k : Fin 3, (B k j) ^ 2) :=
        Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ hcs i j
    _ = ∑ i : Fin 3, (∑ k : Fin 3, (A i k) ^ 2) * ∑ j : Fin 3, ∑ k : Fin 3, (B k j) ^ 2 := by
        simp_rw [← Finset.mul_sum]
    _ = frobSq A * ∑ j : Fin 3, ∑ k : Fin 3, (B k j) ^ 2 := by rw [← Finset.sum_mul, frobSq]
    _ = frobSq A * frobSq B := by congr 1; rw [frobSq, Finset.sum_comm]

private lemma abs_det2_le {a b c d R : ℝ} (hR : 0 ≤ R)
    (ha : |a| ≤ R) (hb : |b| ≤ R) (hc : |c| ≤ R) (hd : |d| ≤ R) :
    |a * d - b * c| ≤ 2 * R ^ 2 := by
  have h1 : |a * d| ≤ R ^ 2 := by rw [abs_mul, sq]; exact mul_le_mul ha hd (abs_nonneg _) hR
  have h2 : |b * c| ≤ R ^ 2 := by rw [abs_mul, sq]; exact mul_le_mul hb hc (abs_nonneg _) hR
  exact (abs_sub _ _).trans ((add_le_add h1 h2).trans_eq (by ring))

private lemma abs_neg_mul_add {a b c d R : ℝ} (hR : 0 ≤ R)
    (ha : |a| ≤ R) (hb : |b| ≤ R) (hc : |c| ≤ R) (hd : |d| ≤ R) :
    |-(a * d) + b * c| ≤ 2 * R ^ 2 := by
  rw [show -(a * d) + b * c = -(a * d - b * c) by ring, abs_neg]
  exact abs_det2_le hR ha hb hc hd

private lemma abs_adjugate_le {A : Matrix (Fin 3) (Fin 3) ℝ} {R : ℝ} (hR : 0 ≤ R)
    (hA : ∀ i j, |A i j| ≤ R) (i j : Fin 3) : |A.adjugate i j| ≤ 2 * R ^ 2 := by
  rw [Matrix.adjugate_fin_three]; fin_cases i <;> fin_cases j <;>
    simp only [Matrix.of_apply, Fin.isValue]
  exacts [abs_det2_le hR (hA 1 1) (hA 1 2) (hA 2 1) (hA 2 2),
    abs_neg_mul_add hR (hA 0 1) (hA 0 2) (hA 2 1) (hA 2 2),
    abs_det2_le hR (hA 0 1) (hA 0 2) (hA 1 1) (hA 1 2),
    abs_neg_mul_add hR (hA 1 0) (hA 1 2) (hA 2 0) (hA 2 2),
    abs_det2_le hR (hA 0 0) (hA 0 2) (hA 2 0) (hA 2 2),
    abs_neg_mul_add hR (hA 0 0) (hA 0 2) (hA 1 0) (hA 1 2),
    abs_det2_le hR (hA 1 0) (hA 1 1) (hA 2 0) (hA 2 1),
    abs_neg_mul_add hR (hA 0 0) (hA 0 1) (hA 2 0) (hA 2 1),
    abs_det2_le hR (hA 0 0) (hA 0 1) (hA 1 0) (hA 1 1)]

private lemma floorGrid_eq_imp_eq {Γ : Type*} [Group Γ]
    {ι : Γ →* SpecialLinearGroup (Fin 3) ℝ} {δ₀ : ℝ} (hδ₀ : 0 < δ₀)
    (hsep : ∀ γ : Γ, γ ≠ 1 → ∃ i j : Fin 3,
      δ₀ ≤ |(ι γ : Matrix (Fin 3) (Fin 3) ℝ) i j - (1 : Matrix (Fin 3) (Fin 3) ℝ) i j|)
    {R : ℝ} (hR : 0 ≤ R) {γ₁ γ₂ : Γ}
    (h1 : ∀ i j, |(ι γ₁ : Matrix (Fin 3) (Fin 3) ℝ) i j| ≤ R)
    (heq : (fun i j : Fin 3 ↦ ⌊((6 * R ^ 2 + 1) / δ₀) * (ι γ₁ : Matrix _ _ ℝ) i j⌋) =
      fun i j : Fin 3 ↦ ⌊((6 * R ^ 2 + 1) / δ₀) * (ι γ₂ : Matrix _ _ ℝ) i j⌋) : γ₁ = γ₂ := by
  set S : ℝ := (6 * R ^ 2 + 1) / δ₀
  have hS : 0 < S := div_pos (by positivity) hδ₀
  have hdiff (i j : Fin 3) :
      |(ι γ₂ : Matrix (Fin 3) (Fin 3) ℝ) i j - (ι γ₁ : Matrix (Fin 3) (Fin 3) ℝ) i j| ≤
        1 / S := by
    have hf : ⌊S * (ι γ₁ : Matrix _ _ ℝ) i j⌋ = ⌊S * (ι γ₂ : Matrix _ _ ℝ) i j⌋ :=
      congrFun (congrFun heq i) j
    have hlt1 := Int.lt_floor_add_one (S * (ι γ₂ : Matrix _ _ ℝ) i j)
    have hle1 := Int.floor_le (S * (ι γ₁ : Matrix _ _ ℝ) i j)
    have hlt2 := Int.lt_floor_add_one (S * (ι γ₁ : Matrix _ _ ℝ) i j)
    have hle2 := Int.floor_le (S * (ι γ₂ : Matrix _ _ ℝ) i j)
    rw [← hf] at hlt1 hle2
    have habs : |S * ((ι γ₂ : Matrix _ _ ℝ) i j - (ι γ₁ : Matrix _ _ ℝ) i j)| ≤ 1 :=
      abs_le.mpr ⟨by linarith, by linarith⟩
    rw [abs_mul, abs_of_pos hS] at habs; exact (le_div_iff₀' hS).mpr habs
  by_contra hne
  obtain ⟨i₀, j₀, hbig⟩ := hsep (γ₁⁻¹ * γ₂) (fun h ↦ hne (inv_mul_eq_one.mp h))
  have hmat : ((ι (γ₁⁻¹ * γ₂) : SpecialLinearGroup (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ) - 1 =
      ((ι γ₁ : Matrix (Fin 3) (Fin 3) ℝ).adjugate) *
        ((ι γ₂ : Matrix (Fin 3) (Fin 3) ℝ) - (ι γ₁ : Matrix (Fin 3) (Fin 3) ℝ)) := by
    rw [map_mul, map_inv, coe_mul, coe_inv, Matrix.mul_sub]
    have hinv1 : (ι γ₁ : Matrix (Fin 3) (Fin 3) ℝ).adjugate *
        (ι γ₁ : Matrix (Fin 3) (Fin 3) ℝ) = 1 := by
      rw [← coe_inv, ← coe_mul, inv_mul_cancel, coe_one]
    rw [hinv1]
  have hentry : |(ι (γ₁⁻¹ * γ₂) : Matrix (Fin 3) (Fin 3) ℝ) i₀ j₀ -
      (1 : Matrix (Fin 3) (Fin 3) ℝ) i₀ j₀| ≤ 6 * R ^ 2 * (1 / S) := by
    have hsub := congrFun (congrFun hmat i₀) j₀; simp only [Matrix.sub_apply] at hsub
    rw [hsub, Matrix.mul_apply, Fin.sum_univ_three]
    have hterm (k : Fin 3) :
        |(ι γ₁ : Matrix _ _ ℝ).adjugate i₀ k *
          ((ι γ₂ : Matrix _ _ ℝ) k j₀ - (ι γ₁ : Matrix _ _ ℝ) k j₀)| ≤ 2 * R ^ 2 * (1 / S) := by
      rw [abs_mul]; exact mul_le_mul (abs_adjugate_le hR h1 i₀ k) (hdiff k j₀)
        (abs_nonneg _) (by positivity)
    calc |(_ : ℝ) + _ + _| ≤ _ := abs_add_three _ _ _
      _ ≤ 2 * R ^ 2 * (1 / S) + 2 * R ^ 2 * (1 / S) + 2 * R ^ 2 * (1 / S) :=
          add_le_add (add_le_add (hterm 0) (hterm 1)) (hterm 2)
      _ = 6 * R ^ 2 * (1 / S) := by ring
  have hlt : 6 * R ^ 2 * (1 / S) < δ₀ := by
    dsimp only [S]; rw [one_div_div, ← mul_div_assoc, div_lt_iff₀ (by positivity)]; nlinarith
  linarith

private lemma countable_of_entry_sep {Γ : Type*} [Group Γ]
    {ι : Γ →* SpecialLinearGroup (Fin 3) ℝ} {δ₀ : ℝ} (hδ₀ : 0 < δ₀)
    (hsep : ∀ γ : Γ, γ ≠ 1 → ∃ i j : Fin 3,
      δ₀ ≤ |(ι γ : Matrix (Fin 3) (Fin 3) ℝ) i j - (1 : Matrix (Fin 3) (Fin 3) ℝ) i j|) :
    Countable Γ := by
  let enc : Γ → ℕ × (Fin 3 → Fin 3 → ℤ) := fun γ ↦
    let n := ⌊frobSq (ι γ : Matrix (Fin 3) (Fin 3) ℝ)⌋₊
    (n, fun i j ↦
      ⌊((6 * ((n : ℝ) + 1) ^ 2 + 1) / δ₀) * (ι γ : Matrix (Fin 3) (Fin 3) ℝ) i j⌋)
  refine Function.Injective.countable (f := enc) fun γ₁ γ₂ h ↦ ?_
  have hn : ⌊frobSq (ι γ₁ : Matrix _ _ ℝ)⌋₊ = ⌊frobSq (ι γ₂ : Matrix _ _ ℝ)⌋₊ :=
    congrArg Prod.fst h
  set R : ℝ := (⌊frobSq (ι γ₁ : Matrix _ _ ℝ)⌋₊ : ℝ) + 1
  have hb1 : frobSq (ι γ₁ : Matrix _ _ ℝ) ≤ R ^ 2 := by
    have := Nat.lt_floor_add_one (frobSq (ι γ₁ : Matrix _ _ ℝ)); nlinarith
  have hgrid : (enc γ₁).2 = (enc γ₂).2 := congrArg Prod.snd h
  dsimp only [enc] at hgrid; rw [← hn] at hgrid
  exact floorGrid_eq_imp_eq hδ₀ hsep (by positivity)
    (abs_entry_le_of_frobSq_le (by positivity) hb1) hgrid

private lemma summable_exp_neg_frobSq {Γ : Type*} [Group Γ]
    {ι : Γ →* SpecialLinearGroup (Fin 3) ℝ} {δ₀ : ℝ} (hδ₀ : 0 < δ₀)
    (hsep : ∀ γ : Γ, γ ≠ 1 → ∃ i j : Fin 3,
      δ₀ ≤ |(ι γ : Matrix (Fin 3) (Fin 3) ℝ) i j - (1 : Matrix (Fin 3) (Fin 3) ℝ) i j|)
    {c : ℝ} (hc : 0 < c) :
    Summable (fun γ : Γ ↦ Real.exp (-c * frobSq (ι γ : Matrix (Fin 3) (Fin 3) ℝ))) := by
  classical
  set A : ℝ := 14 * (1 + 1 / δ₀); set B : ℝ := 2 * A + 4
  have hB : 0 < B := by dsimp [A, B]; positivity
  have hshell_card (n : ℕ) (u : Finset Γ)
      (hu : ∀ γ ∈ u, ⌊frobSq (ι γ : Matrix _ _ ℝ)⌋₊ = n) :
      (u.card : ℝ) ≤ B ^ 9 * ((n : ℝ) + 1) ^ 27 := by
    set R : ℝ := (n : ℝ) + 1
    have hR1 : 1 ≤ R := by dsimp [R]; linarith [Nat.cast_nonneg (α := ℝ) n]
    set S : ℝ := (6 * R ^ 2 + 1) / δ₀; set K : ℕ := ⌈S * R⌉₊
    let box : Finset (Fin 3 → Fin 3 → ℤ) := Fintype.piFinset fun _ : Fin 3 ↦
      Fintype.piFinset fun _ : Fin 3 ↦ Finset.Icc (-(K : ℤ) - 1) (K : ℤ)
    let q : Γ → Fin 3 → Fin 3 → ℤ := fun γ i j ↦ ⌊S * (ι γ : Matrix _ _ ℝ) i j⌋
    have hb (γ : Γ) (hγ : γ ∈ u) : ∀ i j, |(ι γ : Matrix (Fin 3) (Fin 3) ℝ) i j| ≤ R := by
      have hlt := Nat.lt_floor_add_one (frobSq (ι γ : Matrix (Fin 3) (Fin 3) ℝ))
      rw [hu γ hγ] at hlt
      exact abs_entry_le_of_frobSq_le (A := (ι γ : Matrix (Fin 3) (Fin 3) ℝ))
        (by positivity) (by nlinarith [hR1])
    have hmaps : Set.MapsTo q (u : Set Γ) (box : Set (Fin 3 → Fin 3 → ℤ)) := fun γ hγ ↦ by
      simp only [box, Finset.mem_coe, Fintype.mem_piFinset, Finset.mem_Icc]; intro i j
      have hSR : |S * (ι γ : Matrix (Fin 3) (Fin 3) ℝ) i j| ≤ K := by
        rw [abs_mul, abs_of_pos (div_pos (by positivity) hδ₀)]
        exact (mul_le_mul_of_nonneg_left (hb γ hγ i j) (by positivity)).trans (Nat.le_ceil _)
      have hlo := (abs_le.mp hSR).1; have hhi := (abs_le.mp hSR).2
      have hlt := Int.lt_floor_add_one (S * (ι γ : Matrix (Fin 3) (Fin 3) ℝ) i j)
      have hcast : (-(K : ℤ) : ℝ) ≤ S * (ι γ : Matrix (Fin 3) (Fin 3) ℝ) i j := by
        exact_mod_cast hlo
      have hst : (-(K : ℤ) - 1 : ℤ) < ⌊S * (ι γ : Matrix (Fin 3) (Fin 3) ℝ) i j⌋ + 1 := by
        rw [← Int.cast_lt (R := ℝ)]; push_cast; linarith
      refine ⟨by dsimp only [q]; omega, Int.floor_le_iff.mpr ?_⟩
      exact_mod_cast (by linarith : S * (ι γ : Matrix (Fin 3) (Fin 3) ℝ) i j < (K : ℝ) + 1)
    have hcard_le := Finset.card_le_card_of_injOn q hmaps fun γ₁ h₁ γ₂ _ hq ↦
      floorGrid_eq_imp_eq hδ₀ hsep (by positivity) (hb γ₁ h₁) hq
    have hbox : box.card = (2 * K + 2) ^ 9 := by
      simp only [box, Fintype.card_piFinset, Finset.prod_const, Finset.card_univ,
        Fintype.card_fin, Int.card_Icc]
      have hsub : (K : ℤ) + 1 - (-(K : ℤ) - 1) = (2 * K + 2 : ℕ) := by omega
      rw [hsub, Int.toNat_natCast, ← pow_mul]
    have hSR_le : S * R ≤ 7 * (1 / δ₀) * R ^ 3 := by
      dsimp [S]; calc (6 * R ^ 2 + 1) / δ₀ * R ≤ (7 * R ^ 2) / δ₀ * R := by gcongr; nlinarith
        _ = 7 * (1 / δ₀) * R ^ 3 := by ring
    have hceil := (Nat.ceil_lt_add_one (by positivity : 0 ≤ S * R)).le
    have h1R3 : (1 : ℝ) ≤ R ^ 3 := one_le_pow₀ hR1
    have hKR : ((2 * K + 2 : ℕ) : ℝ) ≤ B * R ^ 3 := by
      push_cast; dsimp [B, A]; nlinarith [div_pos zero_lt_one hδ₀]
    calc (u.card : ℝ) ≤ ((2 * K + 2 : ℕ) : ℝ) ^ 9 := by
          rw [← Nat.cast_pow]; exact_mod_cast hcard_le.trans_eq hbox
      _ ≤ (B * R ^ 3) ^ 9 := pow_le_pow_left₀ (by positivity) hKR 9
      _ = B ^ 9 * R ^ 27 := by ring
  have hdom : Summable (fun n : ℕ ↦ B ^ 9 * ((n : ℝ) + 1) ^ 27 * Real.exp (-c * (n : ℝ))) := by
    have hr : ‖Real.exp (-c)‖ < 1 := by
      rw [Real.norm_of_nonneg (Real.exp_nonneg _), Real.exp_lt_one_iff]; linarith
    have hs1 := summable_pow_mul_geometric_of_norm_lt_one 27 hr
    have hs0 := summable_geometric_of_lt_one (Real.exp_nonneg _)
      (Real.exp_lt_one_iff.mpr (by linarith : -c < 0))
    refine ((hs1.add hs0).mul_left (B ^ 9 * 2 ^ 27)).of_nonneg_of_le
      (fun _ ↦ by positivity) fun n ↦ ?_
    have hpow2 : ((n : ℝ) + 1) ^ 27 ≤ 2 ^ 27 * ((n : ℝ) ^ 27 + 1) := by
      rcases eq_or_ne n 0 with rfl | hn
      · norm_num
      · have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn
        have hp := pow_le_pow_left₀ (by positivity) (by linarith : (n : ℝ) + 1 ≤ 2 * n) 27
        linarith [hp, show (2 * (n : ℝ)) ^ 27 = 2 ^ 27 * (n : ℝ) ^ 27 by ring,
          show (0 : ℝ) ≤ 2 ^ 27 by positivity]
    rw [show Real.exp (-c * (n : ℝ)) = (Real.exp (-c)) ^ n by
      rw [← Real.exp_nat_mul]; congr 1; ring]
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow2 (by positivity))
      (by positivity)).trans_eq (by ring)
  refine summable_of_sum_le (fun _ ↦ Real.exp_nonneg _) (c := ∑' n : ℕ,
    B ^ 9 * ((n : ℝ) + 1) ^ 27 * Real.exp (-c * (n : ℝ))) fun u ↦ ?_
  let M : ℕ := u.sup (fun γ ↦ ⌊frobSq (ι γ : Matrix _ _ ℝ)⌋₊) + 1
  rw [← Finset.sum_fiberwise_of_maps_to (s := u) (t := Finset.range M)
    (g := fun γ ↦ ⌊frobSq (ι γ : Matrix _ _ ℝ)⌋₊)
    (fun γ hγ ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le
      (Finset.le_sup (f := fun γ ↦ ⌊frobSq (ι γ : Matrix (Fin 3) (Fin 3) ℝ)⌋₊) hγ)))
    (f := fun γ ↦ Real.exp (-c * frobSq (ι γ : Matrix _ _ ℝ)))]
  refine (Finset.sum_le_sum fun n _ ↦ ?_).trans
    (hdom.sum_le_tsum (Finset.range M) fun _ _ ↦ by positivity)
  refine (Finset.sum_le_sum (g := fun _ ↦ Real.exp (-c * (n : ℝ))) fun γ hγ ↦
    Real.exp_le_exp.mpr ?_).trans ?_
  · have hle : (n : ℝ) ≤ frobSq (ι γ : Matrix _ _ ℝ) :=
      (Finset.mem_filter.mp hγ).2 ▸ Nat.floor_le (frobSq_nonneg _)
    nlinarith
  rw [Finset.sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right
    (hshell_card n _ fun γ hγ ↦ (Finset.mem_filter.mp hγ).2) (Real.exp_nonneg _)

private def gaussWeight (x : SpecialLinearGroup (Fin 3) ℝ) : ℝ :=
  Real.exp (-frobSq ((x⁻¹ : SpecialLinearGroup (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ))

private lemma gaussWeight_pos (x : SpecialLinearGroup (Fin 3) ℝ) : 0 < gaussWeight x :=
  Real.exp_pos _

private lemma continuous_gaussWeight : Continuous gaussWeight :=
  Real.continuous_exp.comp ((continuous_frobSq.comp
    (continuous_subtype_val.comp (continuous_inv (G := SpecialLinearGroup (Fin 3) ℝ)))).neg)

private lemma gaussWeight_inv_mul_le {Γ : Type*} [Group Γ]
    (ι : Γ →* SpecialLinearGroup (Fin 3) ℝ) {g : SpecialLinearGroup (Fin 3) ℝ} {C : ℝ}
    (hC : 0 < C) (hg : frobSq (g : Matrix (Fin 3) (Fin 3) ℝ) ≤ C) (γ : Γ) :
    gaussWeight ((ι γ)⁻¹ * g) ≤
      Real.exp (-(1 / C) * frobSq (ι γ : Matrix (Fin 3) (Fin 3) ℝ)) := by
  have hid : (ι γ : SpecialLinearGroup (Fin 3) ℝ) = g * ((ι γ)⁻¹ * g)⁻¹ := by group
  have hmul_eq : (ι γ : Matrix (Fin 3) (Fin 3) ℝ) = (g : Matrix (Fin 3) (Fin 3) ℝ) *
      ((((ι γ)⁻¹ * g)⁻¹ : SpecialLinearGroup (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ) := by
    rw [← coe_mul, ← hid]
  have hmul : frobSq (ι γ : Matrix (Fin 3) (Fin 3) ℝ) ≤ C * frobSq
      ((((ι γ)⁻¹ * g)⁻¹ : SpecialLinearGroup (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ) := by
    rw [hmul_eq]
    exact (frobSq_mul_le _ _).trans (mul_le_mul_of_nonneg_right hg (frobSq_nonneg _))
  apply Real.exp_le_exp.mpr
  have hdiv := (div_le_iff₀' hC).mpr hmul
  rw [← one_div_mul_eq_div] at hdiv
  change -frobSq
    ((((ι γ)⁻¹ * g)⁻¹ : SpecialLinearGroup (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ) ≤ _
  linarith

private def phiBar {Γ : Type*} [Group Γ] (ι : Γ →* SpecialLinearGroup (Fin 3) ℝ)
    (γ : Γ) (g : SpecialLinearGroup (Fin 3) ℝ) : ℝ :=
  (1 / 4 : ℝ) * ∑ ε : borelOrthogonalSubgroup,
    gaussWeight ((ι γ)⁻¹ * (g * ε.1)) / ∑' η : Γ, gaussWeight ((ι η)⁻¹ * (g * ε.1))

private lemma phiBar_props {Γ : Type*} [Group Γ]
    {ι : Γ →* SpecialLinearGroup (Fin 3) ℝ} {δ₀ : ℝ} (hδ₀ : 0 < δ₀)
    (hsep : ∀ γ : Γ, γ ≠ 1 → ∃ i j : Fin 3,
      δ₀ ≤ |(ι γ : Matrix (Fin 3) (Fin 3) ℝ) i j - (1 : Matrix (Fin 3) (Fin 3) ℝ) i j|) :
    (∀ γ, Continuous (phiBar ι γ)) ∧ (∀ γ g, 0 ≤ phiBar ι γ g) ∧
      (∀ g, ∑' γ : Γ, phiBar ι γ g = 1) ∧
      (∀ γ γ₀ g, phiBar ι γ (ι γ₀ * g) = phiBar ι (γ₀⁻¹ * γ) g) ∧
      (∀ γ g (ε₀ : borelOrthogonalSubgroup), phiBar ι γ (g * ε₀.1) = phiBar ι γ g) := by
  let Z : SpecialLinearGroup (Fin 3) ℝ → ℝ := fun g ↦ ∑' η : Γ, gaussWeight ((ι η)⁻¹ * g)
  have hsum_g (g : SpecialLinearGroup (Fin 3) ℝ) :
      Summable (fun η : Γ ↦ gaussWeight ((ι η)⁻¹ * g)) := by
    set C : ℝ := frobSq (g : Matrix (Fin 3) (Fin 3) ℝ) + 1
    have hC : 0 < C := by dsimp [C]; linarith [frobSq_nonneg (g : Matrix (Fin 3) (Fin 3) ℝ)]
    exact (summable_exp_neg_frobSq hδ₀ hsep (one_div_pos.mpr hC)).of_nonneg_of_le
      (fun _ ↦ (gaussWeight_pos _).le)
      (gaussWeight_inv_mul_le ι hC (by dsimp [C]; linarith))
  have hZ_pos (g : SpecialLinearGroup (Fin 3) ℝ) : 0 < Z g :=
    lt_of_lt_of_le (gaussWeight_pos ((ι 1)⁻¹ * g))
      ((hsum_g g).le_tsum 1 fun _ _ ↦ (gaussWeight_pos _).le)
  have hZ_cont : Continuous Z := by
    rw [continuous_iff_continuousAt]; intro g₀
    set C : ℝ := frobSq (g₀ : Matrix (Fin 3) (Fin 3) ℝ) + 1
    have hC : 0 < C := by dsimp [C]; linarith [frobSq_nonneg (g₀ : Matrix (Fin 3) (Fin 3) ℝ)]
    have hmem :
        {g : SpecialLinearGroup (Fin 3) ℝ | frobSq (g : Matrix (Fin 3) (Fin 3) ℝ) < C} ∈ 𝓝 g₀ :=
      (isOpen_lt (continuous_frobSq.comp continuous_subtype_val) continuous_const).mem_nhds
        (show frobSq (g₀ : Matrix (Fin 3) (Fin 3) ℝ) < C by dsimp [C]; linarith)
    refine tendsto_tsum_of_dominated_convergence
      (summable_exp_neg_frobSq hδ₀ hsep (one_div_pos.mpr hC))
      (fun η ↦ (continuous_gaussWeight.comp (continuous_const.mul continuous_id)).tendsto g₀) ?_
    filter_upwards [hmem] with g hg η
    rw [Real.norm_of_nonneg (gaussWeight_pos _).le]
    exact gaussWeight_inv_mul_le ι hC (le_of_lt hg) η
  have hZ_eqv (γ₀ : Γ) (g : SpecialLinearGroup (Fin 3) ℝ) : Z (ι γ₀ * g) = Z g := by
    have heq : (fun η : Γ ↦ gaussWeight ((ι η)⁻¹ * (ι γ₀ * g))) =
        fun η : Γ ↦ gaussWeight ((ι (γ₀⁻¹ * η))⁻¹ * g) := by
      ext η; congr 1; simp [map_mul, map_inv, mul_assoc]
    dsimp only [Z]; rw [heq]
    exact (Equiv.mulLeft γ₀⁻¹).tsum_eq (fun η : Γ ↦ gaussWeight ((ι η)⁻¹ * g))
  refine ⟨fun γ ↦ continuous_const.mul (continuous_finsetSum _ fun ε _ ↦
      (continuous_gaussWeight.comp
          (continuous_const.mul (continuous_id.mul continuous_const))).div
        (hZ_cont.comp (continuous_id.mul continuous_const)) fun _ ↦ (hZ_pos _).ne'),
    fun γ g ↦ mul_nonneg (by positivity) (Finset.sum_nonneg fun ε _ ↦
      div_nonneg (gaussWeight_pos _).le (hZ_pos _).le), ?_, ?_, ?_⟩
  · intro g; dsimp only [phiBar]
    rw [tsum_mul_left, Summable.tsum_finsetSum (fun ε _ ↦ (hsum_g (g * ε.1)).div_const _)]
    have heach (ε : borelOrthogonalSubgroup) :
        (∑' γ : Γ, gaussWeight ((ι γ)⁻¹ * (g * ε.1)) / Z (g * ε.1)) = 1 := by
      rw [tsum_div_const]; exact div_self (hZ_pos (g * ε.1)).ne'
    dsimp only [Z] at heach; simp [heach]
  · intro γ γ₀ g; dsimp only [phiBar]
    refine congrArg ((1 / 4 : ℝ) * ·) (Finset.sum_congr rfl fun ε _ ↦ ?_)
    have h1 : (ι γ)⁻¹ * (ι γ₀ * g * ε.1) = (ι (γ₀⁻¹ * γ))⁻¹ * (g * ε.1) := by
      simp [map_mul, map_inv, mul_assoc]
    have h2 : Z (ι γ₀ * g * ε.1) = Z (g * ε.1) := by rw [mul_assoc, hZ_eqv]
    change gaussWeight ((ι γ)⁻¹ * (ι γ₀ * g * ε.1)) / Z (ι γ₀ * g * ε.1) =
      gaussWeight ((ι (γ₀⁻¹ * γ))⁻¹ * (g * ε.1)) / Z (g * ε.1)
    rw [h1, h2]
  · intro γ g ε₀; dsimp only [phiBar]; refine congrArg ((1 / 4 : ℝ) * ·) ?_
    let f : borelOrthogonalSubgroup → ℝ :=
      fun ε ↦ gaussWeight ((ι γ)⁻¹ * (g * ε.1)) / Z (g * ε.1)
    have hmul : (∑ ε : borelOrthogonalSubgroup,
        gaussWeight ((ι γ)⁻¹ * (g * ε₀.1 * ε.1)) / Z (g * ε₀.1 * ε.1)) =
        ∑ ε : borelOrthogonalSubgroup, f (ε₀ * ε) :=
      Finset.sum_congr rfl fun ε _ ↦ by dsimp only [f]; rw [Subgroup.coe_mul, ← mul_assoc g]
    change (∑ ε : borelOrthogonalSubgroup,
        gaussWeight ((ι γ)⁻¹ * (g * ε₀.1 * ε.1)) / Z (g * ε₀.1 * ε.1)) = ∑ ε, f ε
    exact hmul.trans (Fintype.sum_equiv (Equiv.mulLeft ε₀) _ f fun _ ↦ rfl)

private lemma fin3_mk2 : (⟨2, by decide⟩ : Fin 3) = 2 := rfl

private def posBorelParam (t₁ t₂ x y z : ℝ) : SpecialLinearGroup (Fin 3) ℝ :=
  ⟨!![Real.exp t₁, Real.exp t₁ * x, Real.exp t₁ * z;
      0, Real.exp t₂, Real.exp t₂ * y;
      0, 0, Real.exp (-t₁ - t₂)], by
    rw [Matrix.det_fin_three]
    simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons, mul_zero, sub_zero, zero_mul, add_zero]
    rw [← Real.exp_add, ← Real.exp_add]; ring_nf; exact Real.exp_zero⟩

private lemma continuous_posBorelParam :
    Continuous (fun p : ℝ × ℝ × ℝ × ℝ × ℝ ↦
      posBorelParam p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2) := by
  refine Continuous.subtype_mk (continuous_matrix fun i j ↦ ?_) _
  have ht1 : Continuous (fun p : ℝ × ℝ × ℝ × ℝ × ℝ ↦ p.1) := continuous_fst
  have ht2 : Continuous (fun p : ℝ × ℝ × ℝ × ℝ × ℝ ↦ p.2.1) := continuous_fst.comp continuous_snd
  have hx : Continuous (fun p : ℝ × ℝ × ℝ × ℝ × ℝ ↦ p.2.2.1) :=
    continuous_fst.comp (continuous_snd.comp continuous_snd)
  have hy : Continuous (fun p : ℝ × ℝ × ℝ × ℝ × ℝ ↦ p.2.2.2.1) :=
    continuous_fst.comp (continuous_snd.comp (continuous_snd.comp continuous_snd))
  have hz : Continuous (fun p : ℝ × ℝ × ℝ × ℝ × ℝ ↦ p.2.2.2.2) :=
    continuous_snd.comp (continuous_snd.comp (continuous_snd.comp continuous_snd))
  fin_cases i <;> fin_cases j
  exacts [Real.continuous_exp.comp ht1, (Real.continuous_exp.comp ht1).mul hx,
    (Real.continuous_exp.comp ht1).mul hz, continuous_const, Real.continuous_exp.comp ht2,
    (Real.continuous_exp.comp ht2).mul hy, continuous_const, continuous_const,
    Real.continuous_exp.comp (ht1.neg.sub ht2)]

private lemma posBorelParam_mul (s₁ s₂ x₀ y₀ z₀ t₁ t₂ x y z : ℝ) :
    posBorelParam s₁ s₂ x₀ y₀ z₀ * posBorelParam t₁ t₂ x y z =
      posBorelParam (t₁ + s₁) (t₂ + s₂)
        (x + Real.exp (t₂ - t₁) * x₀) (y + Real.exp (-t₁ - 2 * t₂) * y₀)
        (z + Real.exp (-2 * t₁ - t₂) * z₀ + Real.exp (t₂ - t₁) * x₀ * y) := by
  ext i j; rw [coe_mul, Matrix.mul_apply, Fin.sum_univ_three]
  fin_cases i <;> fin_cases j <;>
    simp only [posBorelParam, Matrix.of_apply, Fin.mk_zero, Fin.mk_one, fin3_mk2,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons, sub_eq_add_neg, neg_mul, two_mul, neg_add_rev, Real.exp_add,
      Real.exp_neg] <;>
    field_simp <;> ring

private lemma eq_posBorelParam_of_mem (b : posBorelSubgroup) :
    b.1 = posBorelParam
      (Real.log ((b.1 : Matrix (Fin 3) (Fin 3) ℝ) 0 0))
      (Real.log ((b.1 : Matrix (Fin 3) (Fin 3) ℝ) 1 1))
      ((b.1 : Matrix (Fin 3) (Fin 3) ℝ) 0 1 / (b.1 : Matrix (Fin 3) (Fin 3) ℝ) 0 0)
      ((b.1 : Matrix (Fin 3) (Fin 3) ℝ) 1 2 / (b.1 : Matrix (Fin 3) (Fin 3) ℝ) 1 1)
      ((b.1 : Matrix (Fin 3) (Fin 3) ℝ) 0 2 / (b.1 : Matrix (Fin 3) (Fin 3) ℝ) 0 0) := by
  obtain ⟨hbor, hpos⟩ := mem_posBorelSubgroup_iff.mp b.2
  have hmem := mem_borelSubgroup_iff.mp hbor
  have h0 := hpos 0; have h1 := hpos 1
  have h10 := hmem 1 0 (by decide); have h20 := hmem 2 0 (by decide)
  have h21 := hmem 2 1 (by decide)
  have hdet : (b.1 : Matrix (Fin 3) (Fin 3) ℝ) 0 0 * (b.1 : Matrix (Fin 3) (Fin 3) ℝ) 1 1 *
      (b.1 : Matrix (Fin 3) (Fin 3) ℝ) 2 2 = 1 := by
    have hd := b.1.2; rw [Matrix.det_fin_three, h10, h20, h21] at hd; linarith
  have hexp0 := Real.exp_log h0; have hexp1 := Real.exp_log h1
  have hexp2 : Real.exp (-Real.log ((b.1 : Matrix (Fin 3) (Fin 3) ℝ) 0 0) -
      Real.log ((b.1 : Matrix (Fin 3) (Fin 3) ℝ) 1 1)) =
      (b.1 : Matrix (Fin 3) (Fin 3) ℝ) 2 2 := by
    rw [sub_eq_add_neg, Real.exp_add, Real.exp_neg, Real.exp_neg, hexp0, hexp1, ← mul_inv]
    exact (eq_inv_of_mul_eq_one_right hdet).symm
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [posBorelParam, Matrix.of_apply, Fin.mk_zero, Fin.mk_one, fin3_mk2,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons, hexp0, hexp1, hexp2]
  exacts [(mul_div_cancel₀ _ h0.ne').symm, (mul_div_cancel₀ _ h0.ne').symm, h10,
    (mul_div_cancel₀ _ h1.ne').symm, h20, h21]

private lemma coe_inv_eq_transpose_of_orth {g : SpecialLinearGroup (Fin 3) ℝ}
    (hg : (g : Matrix (Fin 3) (Fin 3) ℝ)ᵀ * (g : Matrix (Fin 3) (Fin 3) ℝ) = 1) :
    ((g⁻¹ : SpecialLinearGroup (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ) =
      (g : Matrix (Fin 3) (Fin 3) ℝ)ᵀ := by
  let A : Matrix (Fin 3) (Fin 3) ℝ := g
  let B : Matrix (Fin 3) (Fin 3) ℝ := (g⁻¹ : SpecialLinearGroup (Fin 3) ℝ)
  have hBA : B * A = 1 := by
    change ((g⁻¹ : SpecialLinearGroup (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ) * g = 1
    rw [← coe_mul, inv_mul_cancel, coe_one]
  calc B = B * (A * Aᵀ) := by rw [mul_eq_one_comm.mpr hg, mul_one]
    _ = (B * A) * Aᵀ := by rw [Matrix.mul_assoc]
    _ = Aᵀ := by rw [hBA, one_mul]

private lemma borelOrthogonal_conj_posBorelParam (ε : borelOrthogonalSubgroup) :
    ∃ s_x s_y s_z : ℝ, (s_x = 1 ∨ s_x = -1) ∧ (s_y = 1 ∨ s_y = -1) ∧ (s_z = 1 ∨ s_z = -1) ∧
      ∀ t₁ t₂ x y z : ℝ, ε.1 * posBorelParam t₁ t₂ x y z * (ε.1)⁻¹ =
        posBorelParam t₁ t₂ (s_x * x) (s_y * y) (s_z * z) := by
  obtain ⟨hoff, hpm⟩ := mem_borelOrthogonalSubgroup_iff_isDiag_pm_one.mp ε.2
  have horth : (ε.1 : Matrix (Fin 3) (Fin 3) ℝ)ᵀ * (ε.1 : Matrix (Fin 3) (Fin 3) ℝ) = 1 :=
    mem_specialOrthogonalSubgroup_iff.mp (mem_borelOrthogonalSubgroup_iff.mp ε.2).1
  let e : Fin 3 → ℝ := fun i ↦ (ε.1 : Matrix (Fin 3) (Fin 3) ℝ) i i
  have hpm_mul (i j : Fin 3) : e i * e j = 1 ∨ e i * e j = -1 := by
    rcases hpm i with h1 | h1 <;> rcases hpm j with h2 | h2 <;> simp [e, h1, h2]
  have hsq (i : Fin 3) : e i ^ 2 = 1 := by rcases hpm i with h1 | h1 <;> simp [e, h1]
  refine ⟨e 0 * e 1, e 1 * e 2, e 0 * e 2, hpm_mul 0 1, hpm_mul 1 2, hpm_mul 0 2, ?_⟩
  intro t₁ t₂ x y z
  have hinv := coe_inv_eq_transpose_of_orth horth
  have h01 := hoff 0 1 (by decide); have h02 := hoff 0 2 (by decide)
  have h10 := hoff 1 0 (by decide); have h12 := hoff 1 2 (by decide)
  have h20 := hoff 2 0 (by decide); have h21 := hoff 2 1 (by decide)
  have hs0 := hsq 0; have hs1 := hsq 1; have hs2 := hsq 2
  dsimp only [e] at hs0 hs1 hs2 ⊢
  ext i j; rw [coe_mul, coe_mul, hinv, Matrix.mul_apply, Fin.sum_univ_three]
  simp only [Matrix.mul_apply, Fin.sum_univ_three, Matrix.transpose_apply]
  fin_cases i <;> fin_cases j <;>
    simp only [posBorelParam, Matrix.of_apply, Fin.mk_zero, Fin.mk_one, fin3_mk2,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons, h01, h02, h10, h12, h20, h21] <;>
    ring_nf <;> (try rw [hs0]) <;> (try rw [hs1]) <;> (try rw [hs2]) <;> ring

private def avgIccReal (R : ℝ) (f : ℝ → ℝ) : ℝ :=
  (2 * R)⁻¹ * (∫⁻ u in Set.Icc (-R) R, ENNReal.ofReal (f u)).toReal

private lemma avgIccReal_nonneg {R : ℝ} (hR : 0 < R) (f : ℝ → ℝ) : 0 ≤ avgIccReal R f :=
  mul_nonneg (inv_nonneg.mpr (by positivity)) ENNReal.toReal_nonneg

private lemma avgIccReal_const {R : ℝ} (hR : 0 < R) {c : ℝ} (hc : 0 ≤ c) :
    avgIccReal R (fun _ ↦ c) = c := by
  have hlen : R - -R = 2 * R := by ring
  dsimp only [avgIccReal]; rw [setLIntegral_const, Real.volume_Icc, hlen, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal hc, ENNReal.toReal_ofReal (by positivity)]; field_simp

private lemma avgIccReal_sign {R : ℝ} {s : ℝ} (hs : s = 1 ∨ s = -1) (f : ℝ → ℝ) :
    avgIccReal R (fun u ↦ f (s * u)) = avgIccReal R f := by
  rcases hs with rfl | rfl; · simp
  dsimp only [avgIccReal]; congr 2
  rw [← lintegral_indicator measurableSet_Icc, ← lintegral_indicator measurableSet_Icc]
  have hind : (Set.Icc (-R) R).indicator (fun u ↦ ENNReal.ofReal (f (-1 * u))) =
      fun u ↦ (Set.Icc (-R) R).indicator (fun v ↦ ENNReal.ofReal (f v)) (-u) := by
    ext u; by_cases hu : u ∈ Set.Icc (-R) R
    · have hneg : -u ∈ Set.Icc (-R) R := ⟨by linarith [hu.2], by linarith [hu.1]⟩
      simp [Set.indicator_of_mem hu, Set.indicator_of_mem hneg]
    · have hneg : -u ∉ Set.Icc (-R) R := fun h ↦ hu ⟨by linarith [h.2], by linarith [h.1]⟩
      simp [Set.indicator_of_notMem hu, Set.indicator_of_notMem hneg]
  rw [hind, lintegral_neg_eq_self]

private lemma summable_of_tsum_eq_one {Γ : Type*} {f : Γ → ℝ} (hf : ∑' η, f η = 1) :
    Summable f := by
  by_contra hns; linarith [tsum_eq_zero_of_not_summable hns, hf]

private def IsParamProb {Γ P : Type*} [TopologicalSpace P] (H : Γ → P → ℝ) : Prop :=
  (∀ η, Continuous (H η)) ∧ (∀ η p, 0 ≤ H η p) ∧ ∀ p, ∑' η, H η p = 1

private lemma isParamProb_avgIccReal {Γ P : Type*} [Countable Γ] [TopologicalSpace P]
    [FirstCountableTopology P] {R : ℝ} (hR : 0 < R) {H : Γ → P × ℝ → ℝ}
    (hH : IsParamProb H) :
    IsParamProb (fun η (p : P) ↦ avgIccReal R (fun u ↦ H η (p, u))) := by
  obtain ⟨hcont, h0, h1⟩ := hH
  have hle1 (η : Γ) (z : P × ℝ) : H η z ≤ 1 :=
    (summable_of_tsum_eq_one (h1 z)).le_tsum η (fun k _ ↦ h0 k z) |>.trans_eq (h1 z)
  refine ⟨fun η ↦ ?_, fun η p ↦ avgIccReal_nonneg hR _, fun p ↦ ?_⟩
  · rw [continuous_iff_continuousAt]; intro p₀; refine tendsto_const_nhds.mul ?_
    have hfin : (∫⁻ _ in Set.Icc (-R) R, (1 : ℝ≥0∞)) ≠ ⊤ := by simp
    have hdom := tendsto_lintegral_filter_of_dominated_convergence (fun _ ↦ (1 : ℝ≥0∞))
      (Filter.Eventually.of_forall fun p : P ↦ (ENNReal.continuous_ofReal.comp
        ((hcont η).comp (continuous_const.prodMk continuous_id))).measurable)
      (Filter.Eventually.of_forall fun p : P ↦ Filter.Eventually.of_forall fun u ↦
        ENNReal.ofReal_le_one.mpr (hle1 η (p, u))) hfin
      (Filter.Eventually.of_forall fun u ↦ (ENNReal.continuous_ofReal.comp
        ((hcont η).comp (continuous_id.prodMk continuous_const))).tendsto p₀)
    have hne : (∫⁻ u in Set.Icc (-R) R, ENNReal.ofReal (H η (p₀, u))) ≠ ⊤ := ne_of_lt
      (lt_of_le_of_lt (lintegral_mono fun u ↦ ENNReal.ofReal_le_one.mpr (hle1 η (p₀, u)))
        (lt_top_iff_ne_top.mpr hfin))
    exact (ENNReal.tendsto_toReal hne).comp hdom
  · have hmeas (η : Γ) : AEMeasurable (fun u ↦ ENNReal.ofReal (H η (p, u)))
        (volume.restrict (Set.Icc (-R) R)) := (ENNReal.continuous_ofReal.comp
      ((hcont η).comp (continuous_const.prodMk continuous_id))).measurable.aemeasurable
    have hpoint (u : ℝ) : (∑' η : Γ, ENNReal.ofReal (H η (p, u))) = 1 := by
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun η ↦ h0 η (p, u))
        (summable_of_tsum_eq_one (h1 (p, u))), h1 (p, u), ENNReal.ofReal_one]
    have hlt (η : Γ) : (∫⁻ u in Set.Icc (-R) R, ENNReal.ofReal (H η (p, u))) ≠ ⊤ :=
      ne_of_lt (lt_of_le_of_lt
        (lintegral_mono fun u ↦ ENNReal.ofReal_le_one.mpr (hle1 η (p, u))) (by simp))
    dsimp only [avgIccReal]
    rw [tsum_mul_left, ← ENNReal.tsum_toReal_eq hlt, ← lintegral_tsum hmeas]
    simp_rw [hpoint]; have hlen : R - -R = 2 * R := by ring
    rw [setLIntegral_one, Real.volume_Icc, hlen, ENNReal.toReal_ofReal (by positivity),
      inv_mul_cancel₀ (by positivity)]

private lemma isParamProb_comp {Γ P Q : Type*} [TopologicalSpace P] [TopologicalSpace Q]
    {H : Γ → P → ℝ} (hH : IsParamProb H) (f : Q → P) (hf : Continuous f) :
    IsParamProb (fun γ q ↦ H γ (f q)) :=
  ⟨fun γ ↦ (hH.1 γ).comp hf, fun γ q ↦ hH.2.1 γ (f q), fun q ↦ hH.2.2 (f q)⟩

private lemma isParamProb_avgIccReal_comp {Γ P Q : Type*} [Countable Γ] [TopologicalSpace P]
    [TopologicalSpace Q] [FirstCountableTopology Q] {R : ℝ} (hR : 0 < R)
    {H : Γ → P → ℝ} (hH : IsParamProb H) (f : Q × ℝ → P) (hf : Continuous f) :
    IsParamProb (fun γ (q : Q) ↦ avgIccReal R fun u ↦ H γ (f (q, u))) :=
  isParamProb_avgIccReal (P := Q) hR (isParamProb_comp hH f hf)

private lemma summable_avgIccReal_of_isParamProb {Γ : Type*} [Countable Γ] {R : ℝ} (hR : 0 < R)
    {Q : Γ → ℝ → ℝ} (hQ : IsParamProb Q) : Summable fun γ ↦ avgIccReal R (Q γ) :=
  summable_of_tsum_eq_one
    ((isParamProb_avgIccReal_comp (Q := Unit) hR hQ Prod.snd continuous_snd).2.2 ())

private lemma finset_sum_toReal_lintegral {Γ : Type*} {μ : Measure ℝ} [IsFiniteMeasure μ]
    (s : Finset Γ) {G : Γ → ℝ → ℝ} (hcont : ∀ η, Continuous (G η))
    (h0 : ∀ η u, 0 ≤ G η u) (h1 : ∀ η u, G η u ≤ 1) :
    (∑ η ∈ s, (∫⁻ u, ENNReal.ofReal (G η u) ∂μ).toReal) =
      (∫⁻ u, ENNReal.ofReal (∑ η ∈ s, G η u) ∂μ).toReal := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hne_a : (∫⁻ u, ENNReal.ofReal (G a u) ∂μ) ≠ ⊤ := ne_of_lt <| lt_of_le_of_lt
      (lintegral_mono fun u ↦ ENNReal.ofReal_le_one.mpr (h1 a u)) (by simp)
    have hne_s : (∫⁻ u, ENNReal.ofReal (∑ η ∈ s, G η u) ∂μ) ≠ ⊤ := by
      refine ne_of_lt (lt_of_le_of_lt (lintegral_mono (g := fun _ ↦ (s.card : ℝ≥0∞))
        fun u ↦ (ENNReal.ofReal_le_ofReal ((Finset.sum_le_sum fun η _ ↦ h1 η u).trans_eq
          (by simp))).trans_eq (ENNReal.ofReal_natCast _)) ?_)
      rw [lintegral_const]
      exact ENNReal.mul_lt_top (ENNReal.natCast_lt_top _) (measure_lt_top μ _)
    have hma : Measurable fun u ↦ ENNReal.ofReal (G a u) :=
      (ENNReal.continuous_ofReal.comp (hcont a)).measurable
    rw [Finset.sum_insert ha, ih, ← ENNReal.toReal_add hne_a hne_s, ← lintegral_add_left hma]
    congr 2; ext u; rw [Finset.sum_insert ha,
      ENNReal.ofReal_add (h0 a u) (Finset.sum_nonneg fun η _ ↦ h0 η u)]

private lemma tsum_abs_avgIccReal_congr_le {Γ : Type*} [Countable Γ] {R : ℝ} (hR : 0 < R)
    {F₁ F₂ : Γ → ℝ → ℝ} (hF₁ : IsParamProb F₁) (hF₂ : IsParamProb F₂) {B : ℝ} (hB : 0 ≤ B)
    (hpt : ∀ u ∈ Set.Icc (-R) R, ∑' η : Γ, |F₁ η u - F₂ η u| ≤ B) :
    ∑' η : Γ, |avgIccReal R (F₁ η) - avgIccReal R (F₂ η)| ≤ B := by
  have hs1 := summable_avgIccReal_of_isParamProb hR hF₁
  have hs2 := summable_avgIccReal_of_isParamProb hR hF₂
  have hf1 (η : Γ) (u : ℝ) : F₁ η u ≤ 1 := (summable_of_tsum_eq_one (hF₁.2.2 u)).le_tsum η
    (fun k _ ↦ hF₁.2.1 k u) |>.trans_eq (hF₁.2.2 u)
  have hf2 (η : Γ) (u : ℝ) : F₂ η u ≤ 1 := (summable_of_tsum_eq_one (hF₂.2.2 u)).le_tsum η
    (fun k _ ↦ hF₂.2.1 k u) |>.trans_eq (hF₂.2.2 u)
  have hd1 (η : Γ) (u : ℝ) : |F₁ η u - F₂ η u| ≤ 1 :=
    abs_le.mpr ⟨by linarith [hF₁.2.1 η u, hf2 η u], by linarith [hf1 η u, hF₂.2.1 η u]⟩
  refine (hs1.sub hs2).abs.tsum_le_of_sum_le fun s ↦ ?_
  have habs_int (η : Γ) : |avgIccReal R (F₁ η) - avgIccReal R (F₂ η)| ≤
      avgIccReal R (fun u ↦ |F₁ η u - F₂ η u|) := by
    set μ := volume.restrict (Set.Icc (-R) R)
    have hne (h : ℝ → ℝ) (hh : ∀ u, h u ≤ 1) : (∫⁻ u, ENNReal.ofReal (h u) ∂μ) ≠ ⊤ :=
      ne_of_lt (lt_of_le_of_lt
        (lintegral_mono fun u ↦ ENNReal.ofReal_le_one.mpr (hh u)) (by simp [μ]))
    have hIf := hne _ (hf1 η); have hIg := hne _ (hf2 η); have hId := hne _ (hd1 η)
    have htri (a b : ℝ → ℝ) (hb : Continuous b) (hb0 : ∀ u, 0 ≤ b u)
        (hIb : (∫⁻ u, ENNReal.ofReal (b u) ∂μ) ≠ ⊤) (hle : ∀ u, a u ≤ b u + |F₁ η u - F₂ η u|) :
        (∫⁻ u, ENNReal.ofReal (a u) ∂μ).toReal ≤ (∫⁻ u, ENNReal.ofReal (b u) ∂μ).toReal +
          (∫⁻ u, ENNReal.ofReal |F₁ η u - F₂ η u| ∂μ).toReal := by
      rw [← ENNReal.toReal_add hIb hId]
      refine ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hIb, hId⟩) ?_
      have hmb : Measurable fun u ↦ ENNReal.ofReal (b u) :=
        (ENNReal.continuous_ofReal.comp hb).measurable
      rw [← lintegral_add_left hmb]
      exact lintegral_mono fun u ↦ (ENNReal.ofReal_le_ofReal (hle u)).trans_eq
        (ENNReal.ofReal_add (hb0 u) (abs_nonneg _))
    have h1 := htri (F₁ η) (F₂ η) (hF₂.1 η) (hF₂.2.1 η) hIg
      fun u ↦ by linarith [le_abs_self (F₁ η u - F₂ η u)]
    have h2 := htri (F₂ η) (F₁ η) (hF₁.1 η) (hF₁.2.1 η) hIf
      fun u ↦ by linarith [neg_le_abs (F₁ η u - F₂ η u)]
    dsimp only [avgIccReal]; rw [← mul_sub, abs_mul, abs_of_pos (inv_pos.mpr (by positivity))]
    exact mul_le_mul_of_nonneg_left (abs_le.mpr ⟨by linarith, by linarith⟩) (by positivity)
  calc ∑ η ∈ s, |avgIccReal R (F₁ η) - avgIccReal R (F₂ η)|
      ≤ ∑ η ∈ s, avgIccReal R (fun u ↦ |F₁ η u - F₂ η u|) :=
          Finset.sum_le_sum fun η _ ↦ habs_int η
    _ = (2 * R)⁻¹ *
          (∫⁻ u in Set.Icc (-R) R, ENNReal.ofReal (∑ η ∈ s, |F₁ η u - F₂ η u|)).toReal := by
        dsimp only [avgIccReal]; rw [← Finset.mul_sum]; congr 1
        exact finset_sum_toReal_lintegral s (fun η ↦ ((hF₁.1 η).sub (hF₂.1 η)).abs)
          (fun _ _ ↦ abs_nonneg _) hd1
    _ ≤ avgIccReal R (fun _ ↦ B) := by
        have hneB : (∫⁻ _ in Set.Icc (-R) R, ENNReal.ofReal B) ≠ ⊤ := by
          rw [setLIntegral_const, Real.volume_Icc]; exact ENNReal.mul_ne_top (by simp) (by simp)
        dsimp only [avgIccReal]
        refine mul_le_mul_of_nonneg_left (ENNReal.toReal_mono hneB
          (setLIntegral_mono' measurableSet_Icc fun u hu ↦ ENNReal.ofReal_le_ofReal ?_))
            (inv_nonneg.mpr (by positivity))
        exact (((summable_of_tsum_eq_one (hF₁.2.2 u)).sub
          (summable_of_tsum_eq_one (hF₂.2.2 u))).abs.sum_le_tsum s
            fun _ _ ↦ abs_nonneg _).trans (hpt u hu)
    _ = B := avgIccReal_const hR hB

private lemma tsum_abs_avgIccReal_shift_le {Γ : Type*} [Countable Γ] {R : ℝ} (hR : 0 < R)
    (δ : ℝ) {F : Γ → ℝ → ℝ} (hF : IsParamProb F) :
    ∑' η : Γ, |avgIccReal R (fun u ↦ F η (u + δ)) - avgIccReal R (F η)| ≤ |δ| / R := by
  have hF_sh : IsParamProb fun η u ↦ F η (u + δ) :=
    isParamProb_comp hF (· + δ) (continuous_id.add continuous_const)
  have h1_sh : (∑' η : Γ, avgIccReal R fun u ↦ F η (u + δ)) = 1 :=
    (isParamProb_avgIccReal_comp (Q := Unit) hR hF_sh Prod.snd continuous_snd).2.2 ()
  have h1_id : (∑' η : Γ, avgIccReal R (F η)) = 1 :=
    (isParamProb_avgIccReal_comp (Q := Unit) hR hF Prod.snd continuous_snd).2.2 ()
  have hs1 := summable_of_tsum_eq_one h1_sh; have hs2 := summable_of_tsum_eq_one h1_id
  have hfle (η : Γ) (u : ℝ) : F η u ≤ 1 :=
    (summable_of_tsum_eq_one (hF.2.2 u)).le_tsum η (fun k _ ↦ hF.2.1 k u) |>.trans_eq (hF.2.2 u)
  rcases le_or_gt (2 * R) |δ| with hbig | hsmall
  · have hle : ∑' η : Γ, |avgIccReal R (fun u ↦ F η (u + δ)) - avgIccReal R (F η)| ≤
        ∑' η : Γ, (avgIccReal R (fun u ↦ F η (u + δ)) + avgIccReal R (F η)) :=
      (hs1.sub hs2).abs.tsum_le_tsum (fun η ↦ (abs_sub _ _).trans_eq (by
        rw [abs_of_nonneg (avgIccReal_nonneg hR _), abs_of_nonneg (avgIccReal_nonneg hR _)]))
        (hs1.add hs2)
    rw [hs1.tsum_add hs2, h1_sh, h1_id] at hle
    exact hle.trans ((by norm_num : (1 : ℝ) + 1 = 2).trans_le ((le_div_iff₀ hR).mpr hbig))
  · set I₁ : Set ℝ := Set.Icc (-R + δ) (R + δ); set I₂ : Set ℝ := Set.Icc (-R) R
    have htrans (η : Γ) :
        (∫⁻ u in I₂, ENNReal.ofReal (F η (u + δ))) = ∫⁻ v in I₁, ENNReal.ofReal (F η v) := by
      rw [← lintegral_indicator measurableSet_Icc, ← lintegral_indicator measurableSet_Icc]
      have hind : I₂.indicator (fun u ↦ ENNReal.ofReal (F η (u + δ))) =
          fun u ↦ (I₁.indicator fun v ↦ ENNReal.ofReal (F η v)) (u + δ) := by
        ext u; by_cases hu : u ∈ I₂
        · rw [Set.indicator_of_mem hu,
            Set.indicator_of_mem (⟨by linarith [hu.1], by linarith [hu.2]⟩ : u + δ ∈ I₁)]
        · rw [Set.indicator_of_notMem hu, Set.indicator_of_notMem
            (fun h ↦ hu ⟨by linarith [h.1], by linarith [h.2]⟩ : u + δ ∉ I₁)]
      rw [hind, lintegral_add_right_eq_self]
    have hlenJ : min (R + δ) R - max (-R + δ) (-R) = 2 * R - |δ| := by
      rcases le_or_gt 0 δ with hδ | hδ
      · rw [max_eq_left (by linarith), min_eq_right (by linarith), abs_of_nonneg hδ]; ring
      · rw [max_eq_right (by linarith), min_eq_left (by linarith), abs_of_neg hδ]; ring
    have hvol_diff (A B : Set ℝ) (hB : MeasurableSet B) (hvA : volume A = ENNReal.ofReal (2 * R))
        (hAB : A ∩ B = Set.Icc (max (-R + δ) (-R)) (min (R + δ) R)) :
        (volume (A \ B)).toReal = |δ| := by
      have hadd := congrArg ENNReal.toReal (measure_inter_add_sdiff (μ := volume) A hB)
      have hvD : volume (A \ B) ≠ ⊤ :=
        ne_of_lt (lt_of_le_of_lt (measure_mono Set.sdiff_subset) (hvA ▸ ENNReal.ofReal_lt_top))
      rw [hAB, Real.volume_Icc, hlenJ, hvA, ENNReal.toReal_add ENNReal.ofReal_ne_top hvD,
        ENNReal.toReal_ofReal (by linarith), ENNReal.toReal_ofReal (by positivity)] at hadd
      linarith
    have hvd1 := hvol_diff I₁ I₂ measurableSet_Icc
      (by dsimp [I₁]; rw [Real.volume_Icc]; congr 1; ring) Set.Icc_inter_Icc
    have hvd2 := hvol_diff I₂ I₁ measurableSet_Icc
      (by dsimp [I₂]; rw [Real.volume_Icc]; congr 1; ring)
      (Set.inter_comm I₂ I₁ ▸ Set.Icc_inter_Icc)
    have hvI1 : volume I₁ ≠ ⊤ := by dsimp [I₁]; simp
    have hvI2 : volume I₂ ≠ ⊤ := by dsimp [I₂]; simp
    have hvfin {S T : Set ℝ} (hST : S ⊆ T) (hT : volume T ≠ ⊤) : volume S ≠ ⊤ :=
      ne_of_lt (lt_of_le_of_lt (measure_mono hST) (lt_top_iff_ne_top.mpr hT))
    have hvJ := hvfin (Set.inter_subset_left (s := I₁) (t := I₂)) hvI1
    have hvD1 := hvfin (Set.sdiff_subset (s := I₁) (t := I₂)) hvI1
    have hvD2 := hvfin (Set.sdiff_subset (s := I₂) (t := I₁)) hvI2
    refine (hs1.sub hs2).abs.tsum_le_of_sum_le fun s ↦ ?_
    have hpt_bound (η : Γ) :
        |avgIccReal R (fun u ↦ F η (u + δ)) - avgIccReal R (F η)| ≤
          (2 * R)⁻¹ * ((∫⁻ v in I₁ \ I₂, ENNReal.ofReal (F η v)).toReal +
            (∫⁻ v in I₂ \ I₁, ENNReal.ofReal (F η v)).toReal) := by
      dsimp only [avgIccReal]
      rw [htrans η, ← mul_sub, abs_mul, abs_of_pos (inv_pos.mpr (by positivity))]
      refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (by positivity))
      have hfin (S : Set ℝ) (hS : volume S ≠ ⊤) : (∫⁻ v in S, ENNReal.ofReal (F η v)) ≠ ⊤ :=
        ne_of_lt (lt_of_le_of_lt (lintegral_mono fun v ↦ ENNReal.ofReal_le_one.mpr (hfle η v))
          (by simpa using lt_top_iff_ne_top.mpr hS))
      have hr1 : (∫⁻ v in I₁, ENNReal.ofReal (F η v)) =
          (∫⁻ v in I₁ ∩ I₂, ENNReal.ofReal (F η v)) + ∫⁻ v in I₁ \ I₂, ENNReal.ofReal (F η v) :=
        (lintegral_inter_add_sdiff (μ := volume) _ I₁
          (measurableSet_Icc : MeasurableSet I₂)).symm
      have hr2 : (∫⁻ v in I₂, ENNReal.ofReal (F η v)) =
          (∫⁻ v in I₁ ∩ I₂, ENNReal.ofReal (F η v)) +
            ∫⁻ v in I₂ \ I₁, ENNReal.ofReal (F η v) := by
        rw [Set.inter_comm I₁ I₂]
        exact (lintegral_inter_add_sdiff (μ := volume) _ I₂
          (measurableSet_Icc : MeasurableSet I₁)).symm
      rw [hr1, hr2, ENNReal.toReal_add (hfin _ hvJ) (hfin _ hvD1),
        ENNReal.toReal_add (hfin _ hvJ) (hfin _ hvD2)]
      exact abs_le.mpr
        ⟨by linarith [ENNReal.toReal_nonneg (a := ∫⁻ v in I₁ \ I₂, ENNReal.ofReal (F η v))],
          by linarith [ENNReal.toReal_nonneg (a := ∫⁻ v in I₂ \ I₁, ENNReal.ofReal (F η v))]⟩
    have hsum_diff (D : Set ℝ) (hvD : volume D ≠ ⊤) :
        (∑ η ∈ s, (∫⁻ v in D, ENNReal.ofReal (F η v)).toReal) ≤ (volume D).toReal := by
      have : IsFiniteMeasure (volume.restrict D) := ⟨by simp [lt_top_iff_ne_top.mpr hvD]⟩
      rw [finset_sum_toReal_lintegral s hF.1 hF.2.1 hfle]
      refine ENNReal.toReal_mono (by simpa using hvD) ?_
      exact (lintegral_mono fun v ↦ ENNReal.ofReal_le_one.mpr
        (((summable_of_tsum_eq_one (hF.2.2 v)).sum_le_tsum s
          fun k _ ↦ hF.2.1 k v).trans_eq (hF.2.2 v))).trans_eq (setLIntegral_one D)
    calc ∑ η ∈ s, |avgIccReal R (fun u ↦ F η (u + δ)) - avgIccReal R (F η)|
        ≤ (2 * R)⁻¹ * ((∑ η ∈ s, (∫⁻ v in I₁ \ I₂, ENNReal.ofReal (F η v)).toReal) +
            ∑ η ∈ s, (∫⁻ v in I₂ \ I₁, ENNReal.ofReal (F η v)).toReal) := by
          rw [← Finset.sum_add_distrib, Finset.mul_sum]
          exact Finset.sum_le_sum fun η _ ↦ hpt_bound η
      _ ≤ (2 * R)⁻¹ * ((volume (I₁ \ I₂)).toReal + (volume (I₂ \ I₁)).toReal) :=
          mul_le_mul_of_nonneg_left
            (add_le_add (hsum_diff _ hvD1) (hsum_diff _ hvD2)) (by positivity)
      _ = |δ| / R := by rw [hvd1, hvd2]; field_simp; ring

private lemma lp_one_norm_eq_tsum_abs {Γ : Type*} (v : lp (fun _ : Γ ↦ ℝ) 1) :
    ‖v‖ = ∑' γ : Γ, |v γ| := by
  rw [lp.norm_eq_tsum_rpow (by simp)]; simp

private lemma scheffe_continuous_lp_one {X Γ : Type*} [TopologicalSpace X]
    (v : X → lp (fun _ : Γ ↦ ℝ) 1) (hprob : ∀ x, MulAction.IsProbVector (v x))
    (hcoord : ∀ γ : Γ, Continuous (fun x ↦ v x γ)) : Continuous v := by
  classical
  rw [continuous_iff_continuousAt]; intro x₀; rw [ContinuousAt, Metric.tendsto_nhds]; intro ε hε
  have hs0 : HasSum (fun γ : Γ ↦ v x₀ γ) 1 :=
    (hprob x₀).tsum_eq_one ▸ (summable_of_tsum_eq_one (hprob x₀).tsum_eq_one).hasSum
  obtain ⟨F, hF⟩ := Metric.tendsto_atTop.mp hs0 (ε / 4) (by positivity)
  have htail0 : 1 - ∑ γ ∈ F, v x₀ γ < ε / 4 := by
    have hd := hF F le_rfl; rw [Real.dist_eq] at hd; linarith [(abs_lt.mp hd).1]
  have hcontF : Continuous (fun x : X ↦ ∑ γ ∈ F, |v x γ - v x₀ γ|) :=
    continuous_finsetSum F fun γ _ ↦ ((hcoord γ).sub continuous_const).abs
  have hnhds : {x : X | ∑ γ ∈ F, |v x γ - v x₀ γ| < ε / 4} ∈ 𝓝 x₀ :=
    (isOpen_lt hcontF continuous_const).mem_nhds
      (by simp only [Set.mem_ofPred_eq, sub_self, abs_zero, Finset.sum_const_zero]; positivity)
  filter_upwards [hnhds] with x hx
  rw [dist_eq_norm, lp_one_norm_eq_tsum_abs]
  have hsx := summable_of_tsum_eq_one (hprob x).tsum_eq_one
  have hs0' := summable_of_tsum_eq_one (hprob x₀).tsum_eq_one
  have hF_le : (∑ γ ∈ F, |v x γ - v x₀ γ|) < ε / 4 := hx
  have hdiff_sum : (∑ γ ∈ F, v x₀ γ) - ∑ γ ∈ F, v x γ ≤ ∑ γ ∈ F, |v x γ - v x₀ γ| := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_le_sum fun γ _ ↦ by linarith [neg_le_abs (v x γ - v x₀ γ)]
  have htail_add (y : X) (hsy : Summable (fun γ : Γ ↦ v y γ)) (s : Finset Γ) :
      ∑ γ ∈ s \ F, v y γ ≤ 1 - ∑ γ ∈ F, v y γ := by
    have hle := hsy.sum_le_tsum ((s \ F) ∪ F) fun γ _ ↦ (hprob y).nonneg γ
    rw [Finset.sum_union disjoint_sdiff_self_left, (hprob y).tsum_eq_one] at hle; linarith
  have hsum_le (s : Finset Γ) : ∑ γ ∈ s, |(v x - v x₀) γ| ≤
      2 * (∑ γ ∈ F, |v x γ - v x₀ γ|) + 2 * (1 - ∑ γ ∈ F, v x₀ γ) := by
    have hsplit : ∑ γ ∈ s, |v x γ - v x₀ γ| ≤
        (∑ γ ∈ F, |v x γ - v x₀ γ|) + ∑ γ ∈ s \ F, (v x γ + v x₀ γ) := by
      rw [← Finset.sum_inter_add_sum_sdiff s F]
      exact add_le_add (Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right
        fun _ _ _ ↦ abs_nonneg _) (Finset.sum_le_sum fun γ _ ↦ (abs_sub _ _).trans_eq (by
          rw [abs_of_nonneg ((hprob x).nonneg γ), abs_of_nonneg ((hprob x₀).nonneg γ)]))
    have htail_sum : ∑ γ ∈ s \ F, (v x γ + v x₀ γ) ≤
        (1 - ∑ γ ∈ F, v x γ) + (1 - ∑ γ ∈ F, v x₀ γ) := by
      rw [Finset.sum_add_distrib]; exact add_le_add (htail_add x hsx s) (htail_add x₀ hs0' s)
    simp only [lp.coeFn_sub, Pi.sub_apply]; linarith
  have htsum_le : ∑' γ : Γ, |(v x - v x₀) γ| ≤
      2 * (∑ γ ∈ F, |v x γ - v x₀ γ|) + 2 * (1 - ∑ γ ∈ F, v x₀ γ) := by
    simpa only [lp.coeFn_sub, Pi.sub_apply] using (hsx.sub hs0').abs.tsum_le_of_sum_le
      (fun s ↦ by simpa only [lp.coeFn_sub, Pi.sub_apply] using hsum_le s)
  linarith

private lemma tsum_abs_triangle {Γ : Type*} {a b c : Γ → ℝ}
    (hab : Summable fun η ↦ |a η - b η|) (hbc : Summable fun η ↦ |b η - c η|) :
    ∑' η, |a η - c η| ≤ (∑' η, |a η - b η|) + ∑' η, |b η - c η| := by
  have hac : Summable fun η ↦ |a η - c η| :=
    (hab.add hbc).of_nonneg_of_le (fun _ ↦ abs_nonneg _) fun η ↦ abs_sub_le (a η) (b η) (c η)
  exact (hac.tsum_le_tsum (fun η ↦ abs_sub_le (a η) (b η) (c η)) (hab.add hbc)).trans_eq
    (hab.tsum_add hbc)

private def borelH1 {Γ : Type*} (Φ : Γ → SpecialLinearGroup (Fin 3) ℝ → ℝ) (M : ℝ)
    (γ : Γ) (g : SpecialLinearGroup (Fin 3) ℝ) (t₁ t₂ x y : ℝ) : ℝ :=
  avgIccReal M fun z ↦ Φ γ (g * posBorelParam t₁ t₂ x y z)

private def borelH2 {Γ : Type*} (Φ : Γ → SpecialLinearGroup (Fin 3) ℝ → ℝ) (L M : ℝ)
    (γ : Γ) (g : SpecialLinearGroup (Fin 3) ℝ) (t₁ t₂ x : ℝ) : ℝ :=
  avgIccReal L fun y ↦ borelH1 Φ M γ g t₁ t₂ x y

private def borelH3 {Γ : Type*} (Φ : Γ → SpecialLinearGroup (Fin 3) ℝ → ℝ) (L M : ℝ)
    (γ : Γ) (g : SpecialLinearGroup (Fin 3) ℝ) (t₁ t₂ : ℝ) : ℝ :=
  avgIccReal L fun x ↦ borelH2 Φ L M γ g t₁ t₂ x

private def borelH4 {Γ : Type*} (Φ : Γ → SpecialLinearGroup (Fin 3) ℝ → ℝ) (T L M : ℝ)
    (γ : Γ) (g : SpecialLinearGroup (Fin 3) ℝ) (t₁ : ℝ) : ℝ :=
  avgIccReal T fun t₂ ↦ borelH3 Φ L M γ g t₁ t₂

private def borelF {Γ : Type*} (Φ : Γ → SpecialLinearGroup (Fin 3) ℝ → ℝ) (T L M : ℝ)
    (γ : Γ) (g : SpecialLinearGroup (Fin 3) ℝ) : ℝ :=
  avgIccReal T fun t₁ ↦ borelH4 Φ T L M γ g t₁

private lemma isParamProb_borelH1 {Γ : Type*} [Countable Γ]
    {Φ : Γ → SpecialLinearGroup (Fin 3) ℝ → ℝ} (hΦ : IsParamProb Φ) {M : ℝ} (hM : 0 < M) :
    IsParamProb (fun γ (p : SpecialLinearGroup (Fin 3) ℝ × ℝ × ℝ × ℝ × ℝ) ↦
      borelH1 Φ M γ p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2) := by
  let f : (SpecialLinearGroup (Fin 3) ℝ × ℝ × ℝ × ℝ × ℝ) × ℝ →
      SpecialLinearGroup (Fin 3) ℝ :=
    fun p ↦ p.1.1 * posBorelParam p.1.2.1 p.1.2.2.1 p.1.2.2.2.1 p.1.2.2.2.2 p.2
  have hf : Continuous f := by
    let r : Continuous (fun p : (SpecialLinearGroup (Fin 3) ℝ × ℝ × ℝ × ℝ × ℝ) × ℝ ↦ p.1.2) :=
      continuous_snd.comp continuous_fst
    exact (continuous_fst.comp continuous_fst).mul (continuous_posBorelParam.comp
      ((continuous_fst.comp r).prodMk ((continuous_fst.comp (continuous_snd.comp r)).prodMk
        ((continuous_fst.comp (continuous_snd.comp (continuous_snd.comp r))).prodMk
          ((continuous_snd.comp (continuous_snd.comp (continuous_snd.comp r))).prodMk
            continuous_snd)))))
  have h := isParamProb_avgIccReal (P := SpecialLinearGroup (Fin 3) ℝ × ℝ × ℝ × ℝ × ℝ) hM
    (isParamProb_comp hΦ f hf)
  exact ⟨fun γ ↦ h.1 γ, fun γ p ↦ h.2.1 γ p, fun p ↦ h.2.2 p⟩

private lemma isParamProb_borelH2 {Γ : Type*} [Countable Γ]
    {Φ : Γ → SpecialLinearGroup (Fin 3) ℝ → ℝ} (hΦ : IsParamProb Φ)
    {L M : ℝ} (hL : 0 < L) (hM : 0 < M) :
    IsParamProb (fun γ (p : SpecialLinearGroup (Fin 3) ℝ × ℝ × ℝ × ℝ) ↦
      borelH2 Φ L M γ p.1 p.2.1 p.2.2.1 p.2.2.2) := by
  let r : Continuous (fun p : (SpecialLinearGroup (Fin 3) ℝ × ℝ × ℝ × ℝ) × ℝ ↦ p.1.2) :=
    continuous_snd.comp continuous_fst
  have h := isParamProb_avgIccReal (P := SpecialLinearGroup (Fin 3) ℝ × ℝ × ℝ × ℝ) hL
    (isParamProb_comp (isParamProb_borelH1 hΦ hM)
      (fun p : (SpecialLinearGroup (Fin 3) ℝ × ℝ × ℝ × ℝ) × ℝ ↦
        (p.1.1, p.1.2.1, p.1.2.2.1, p.1.2.2.2, p.2))
      ((continuous_fst.comp continuous_fst).prodMk ((continuous_fst.comp r).prodMk
        ((continuous_fst.comp (continuous_snd.comp r)).prodMk
          ((continuous_snd.comp (continuous_snd.comp r)).prodMk continuous_snd)))))
  exact ⟨fun γ ↦ h.1 γ, fun γ p ↦ h.2.1 γ p, fun p ↦ h.2.2 p⟩

private lemma isParamProb_borelH3 {Γ : Type*} [Countable Γ]
    {Φ : Γ → SpecialLinearGroup (Fin 3) ℝ → ℝ} (hΦ : IsParamProb Φ)
    {L M : ℝ} (hL : 0 < L) (hM : 0 < M) :
    IsParamProb (fun γ (p : SpecialLinearGroup (Fin 3) ℝ × ℝ × ℝ) ↦
      borelH3 Φ L M γ p.1 p.2.1 p.2.2) := by
  let r : Continuous (fun p : (SpecialLinearGroup (Fin 3) ℝ × ℝ × ℝ) × ℝ ↦ p.1.2) :=
    continuous_snd.comp continuous_fst
  have h := isParamProb_avgIccReal (P := SpecialLinearGroup (Fin 3) ℝ × ℝ × ℝ) hL
    (isParamProb_comp (isParamProb_borelH2 hΦ hL hM)
      (fun p : (SpecialLinearGroup (Fin 3) ℝ × ℝ × ℝ) × ℝ ↦ (p.1.1, p.1.2.1, p.1.2.2, p.2))
      ((continuous_fst.comp continuous_fst).prodMk ((continuous_fst.comp r).prodMk
        ((continuous_snd.comp r).prodMk continuous_snd))))
  exact ⟨fun γ ↦ h.1 γ, fun γ p ↦ h.2.1 γ p, fun p ↦ h.2.2 p⟩

private lemma isParamProb_borelH4 {Γ : Type*} [Countable Γ]
    {Φ : Γ → SpecialLinearGroup (Fin 3) ℝ → ℝ} (hΦ : IsParamProb Φ)
    {T L M : ℝ} (hT : 0 < T) (hL : 0 < L) (hM : 0 < M) :
    IsParamProb (fun γ (p : SpecialLinearGroup (Fin 3) ℝ × ℝ) ↦
      borelH4 Φ T L M γ p.1 p.2) := by
  have h := isParamProb_avgIccReal (P := SpecialLinearGroup (Fin 3) ℝ × ℝ) hT
    (isParamProb_comp (isParamProb_borelH3 hΦ hL hM)
      (fun p : (SpecialLinearGroup (Fin 3) ℝ × ℝ) × ℝ ↦ (p.1.1, p.1.2, p.2))
      ((continuous_fst.comp continuous_fst).prodMk
        ((continuous_snd.comp continuous_fst).prodMk continuous_snd)))
  exact ⟨fun γ ↦ h.1 γ, fun γ p ↦ h.2.1 γ p, fun p ↦ h.2.2 p⟩

private lemma isParamProb_borelF {Γ : Type*} [Countable Γ]
    {Φ : Γ → SpecialLinearGroup (Fin 3) ℝ → ℝ} (hΦ : IsParamProb Φ)
    {T L M : ℝ} (hT : 0 < T) (hL : 0 < L) (hM : 0 < M) :
    IsParamProb (borelF Φ T L M) :=
  isParamProb_avgIccReal hT (isParamProb_borelH4 hΦ hT hL hM)

private lemma borelF_left {Γ : Type*} [Group Γ] {Φ : Γ → SpecialLinearGroup (Fin 3) ℝ → ℝ}
    {T L M : ℝ} {g₀ : SpecialLinearGroup (Fin 3) ℝ} {γ₀ : Γ}
    (hleft : ∀ γ g, Φ γ (g₀ * g) = Φ (γ₀⁻¹ * γ) g)
    (γ : Γ) (g : SpecialLinearGroup (Fin 3) ℝ) :
    borelF Φ T L M γ (g₀ * g) = borelF Φ T L M (γ₀⁻¹ * γ) g := by
  simp only [borelF, borelH4, borelH3, borelH2, borelH1, mul_assoc, hleft]

private lemma borelF_right {Γ : Type*} {Φ : Γ → SpecialLinearGroup (Fin 3) ℝ → ℝ}
    (hright : ∀ γ g (ε : borelOrthogonalSubgroup), Φ γ (g * ε.1) = Φ γ g)
    {T L M : ℝ} (γ : Γ) (g : SpecialLinearGroup (Fin 3) ℝ)
    (ε : borelOrthogonalSubgroup) :
    borelF Φ T L M γ (g * ε.1) = borelF Φ T L M γ g := by
  obtain ⟨sx, sy, sz, hsx, hsy, hsz, hconj⟩ := borelOrthogonal_conj_posBorelParam ε
  have h1 (t₁ t₂ x y : ℝ) :
      borelH1 Φ M γ (g * ε.1) t₁ t₂ x y = borelH1 Φ M γ g t₁ t₂ (sx * x) (sy * y) := by
    have h0 (z : ℝ) : Φ γ (g * ε.1 * posBorelParam t₁ t₂ x y z) =
        Φ γ (g * posBorelParam t₁ t₂ (sx * x) (sy * y) (sz * z)) := by
      rw [show g * ε.1 * posBorelParam t₁ t₂ x y z =
        g * (ε.1 * posBorelParam t₁ t₂ x y z * (ε.1)⁻¹) * ε.1 by group, hright γ _ ε, hconj]
    dsimp only [borelH1]; simp_rw [h0]
    exact avgIccReal_sign hsz fun z ↦ Φ γ (g * posBorelParam t₁ t₂ (sx * x) (sy * y) z)
  have h2 (t₁ t₂ x : ℝ) :
      borelH2 Φ L M γ (g * ε.1) t₁ t₂ x = borelH2 Φ L M γ g t₁ t₂ (sx * x) := by
    dsimp only [borelH2]; simp_rw [h1]; exact avgIccReal_sign hsy _
  have h3 (t₁ t₂ : ℝ) : borelH3 Φ L M γ (g * ε.1) t₁ t₂ = borelH3 Φ L M γ g t₁ t₂ := by
    dsimp only [borelH3]; simp_rw [h2]; exact avgIccReal_sign hsx _
  dsimp only [borelF, borelH4]; simp_rw [h3]

private def borelPz {Γ : Type*} (Φ : Γ → SpecialLinearGroup (Fin 3) ℝ → ℝ) (M : ℝ)
    (g : SpecialLinearGroup (Fin 3) ℝ) (t₁' t₂' dx dy dz0 : ℝ)
    (γ : Γ) (p : ℝ × ℝ) : ℝ :=
  avgIccReal M fun z ↦
    Φ γ (g * posBorelParam t₁' t₂' (p.1 + dx) (p.2 + dy) (z + (dz0 + dx * p.2)))

private lemma isParamProb_borelPz {Γ : Type*} [Countable Γ]
    {Φ : Γ → SpecialLinearGroup (Fin 3) ℝ → ℝ} (hΦ : IsParamProb Φ) {M : ℝ} (hM : 0 < M)
    (g : SpecialLinearGroup (Fin 3) ℝ) (t₁' t₂' dx dy dz0 : ℝ) :
    IsParamProb (borelPz Φ M g t₁' t₂' dx dy dz0) :=
  isParamProb_avgIccReal_comp hM hΦ
    (fun q : (ℝ × ℝ) × ℝ ↦
      g * posBorelParam t₁' t₂' (q.1.1 + dx) (q.1.2 + dy) (q.2 + (dz0 + dx * q.1.2)))
    (continuous_const.mul (continuous_posBorelParam.comp
      (continuous_const.prodMk (continuous_const.prodMk
        (((continuous_fst.comp continuous_fst).add continuous_const).prodMk
          (((continuous_snd.comp continuous_fst).add continuous_const).prodMk
            (continuous_snd.add (continuous_const.add
              (continuous_const.mul (continuous_snd.comp continuous_fst))))))))))

private lemma borelH3_shift_le {Γ : Type*} [Countable Γ]
    {Φ : Γ → SpecialLinearGroup (Fin 3) ℝ → ℝ} (hΦ : IsParamProb Φ) {L M : ℝ}
    (hL : 0 < L) (hM : 0 < M) (g : SpecialLinearGroup (Fin 3) ℝ) (t₁' t₂' dx dy dz0 : ℝ) :
    ∑' γ : Γ, |(avgIccReal L fun x ↦ avgIccReal L fun y ↦
        borelPz Φ M g t₁' t₂' dx dy dz0 γ (x, y)) - borelH3 Φ L M γ g t₁' t₂'| ≤
      (|dx| + |dy|) / L + (|dz0| + |dx| * L) / M := by
  have hPz := isParamProb_borelPz hΦ hM g t₁' t₂' dx dy dz0
  have hH1 := isParamProb_borelH1 hΦ hM; have hH2 := isParamProb_borelH2 hΦ hL hM
  let P1 : Γ → ℝ → ℝ := fun γ x ↦ avgIccReal L fun y ↦ borelPz Φ M g t₁' t₂' dx dy dz0 γ (x, y)
  let P2 : Γ → ℝ → ℝ := fun γ x ↦ avgIccReal L fun y ↦ borelH1 Φ M γ g t₁' t₂' (x + dx) (y + dy)
  let P3 : Γ → ℝ → ℝ := fun γ x ↦ borelH2 Φ L M γ g t₁' t₂' (x + dx)
  let P4 : Γ → ℝ → ℝ := fun γ x ↦ borelH2 Φ L M γ g t₁' t₂' x
  have hP1 : IsParamProb P1 := isParamProb_avgIccReal hL hPz
  have hP2 : IsParamProb P2 := isParamProb_avgIccReal_comp hL hH1
    (fun q : ℝ × ℝ ↦ (g, t₁', t₂', q.1 + dx, q.2 + dy))
    (continuous_const.prodMk (continuous_const.prodMk (continuous_const.prodMk
      ((continuous_fst.add continuous_const).prodMk (continuous_snd.add continuous_const)))))
  have hP3 : IsParamProb P3 := isParamProb_comp hH2 (fun x : ℝ ↦ (g, t₁', t₂', x + dx))
    (continuous_const.prodMk (continuous_const.prodMk
      (continuous_const.prodMk (continuous_id.add continuous_const))))
  have hP4 : IsParamProb P4 := isParamProb_comp hH2 (fun x : ℝ ↦ (g, t₁', t₂', x))
    (continuous_const.prodMk (continuous_const.prodMk (continuous_const.prodMk continuous_id)))
  have h12 : ∑' γ, |avgIccReal L (P1 γ) - avgIccReal L (P2 γ)| ≤ (|dz0| + |dx| * L) / M := by
    refine tsum_abs_avgIccReal_congr_le hL hP1 hP2 (by positivity) fun x _ ↦
      tsum_abs_avgIccReal_congr_le hL
        (isParamProb_comp hPz (fun y : ℝ ↦ (x, y)) (continuous_const.prodMk continuous_id))
        (isParamProb_comp hH1 (fun y : ℝ ↦ (g, t₁', t₂', x + dx, y + dy))
          (continuous_const.prodMk (continuous_const.prodMk (continuous_const.prodMk
            (continuous_const.prodMk (continuous_id.add continuous_const))))))
        (by positivity) fun y hy ↦ ?_
    have hsh := tsum_abs_avgIccReal_shift_le hM (dz0 + dx * y)
      (F := fun γ z ↦ Φ γ (g * posBorelParam t₁' t₂' (x + dx) (y + dy) z))
      (isParamProb_comp hΦ (fun z : ℝ ↦ g * posBorelParam t₁' t₂' (x + dx) (y + dy) z)
        (continuous_const.mul (continuous_posBorelParam.comp
          (continuous_const.prodMk (continuous_const.prodMk
            (continuous_const.prodMk (continuous_const.prodMk continuous_id)))))))
    have hdz : |dz0 + dx * y| ≤ |dz0| + |dx| * L :=
      (abs_add_le _ _).trans (by rw [abs_mul]; gcongr; exact abs_le.mpr hy)
    exact hsh.trans (div_le_div_of_nonneg_right hdz hM.le)
  have h23 : ∑' γ, |avgIccReal L (P2 γ) - avgIccReal L (P3 γ)| ≤ |dy| / L :=
    tsum_abs_avgIccReal_congr_le hL hP2 hP3 (by positivity) fun x _ ↦
      tsum_abs_avgIccReal_shift_le hL dy
        (isParamProb_comp hH1 (fun y : ℝ ↦ (g, t₁', t₂', x + dx, y))
          (continuous_const.prodMk (continuous_const.prodMk
            (continuous_const.prodMk (continuous_const.prodMk continuous_id)))))
  have h34 : ∑' γ, |avgIccReal L (P3 γ) - avgIccReal L (P4 γ)| ≤ |dx| / L :=
    tsum_abs_avgIccReal_shift_le hL dx hP4
  let hs {Q : Γ → ℝ → ℝ} (hQ : IsParamProb Q) := summable_avgIccReal_of_isParamProb hL hQ
  change ∑' γ, |avgIccReal L (P1 γ) - avgIccReal L (P4 γ)| ≤ _
  linarith [add_div |dx| |dy| L, tsum_abs_triangle ((hs hP1).sub (hs hP2)).abs
    ((hs hP2).sub (hs hP3)).abs, tsum_abs_triangle ((hs hP1).sub (hs hP3)).abs
    ((hs hP3).sub (hs hP4)).abs]

private lemma borelF_shift_le {Γ : Type*} [Countable Γ]
    {Φ : Γ → SpecialLinearGroup (Fin 3) ℝ → ℝ} (hΦ : IsParamProb Φ)
    {T L M : ℝ} (hT : 0 < T) (hL : 0 < L) (hM : 0 < M)
    (g : SpecialLinearGroup (Fin 3) ℝ) (s₁ s₂ x₀ y₀ z₀ : ℝ) :
    ∑' γ : Γ, |borelF Φ T L M γ (g * posBorelParam s₁ s₂ x₀ y₀ z₀) - borelF Φ T L M γ g| ≤
      (|s₁| + |s₂|) / T + Real.exp (3 * T) * (|x₀| + |y₀|) / L +
        Real.exp (3 * T) * (|z₀| + |x₀| * L) / M := by
  let g₀ := posBorelParam s₁ s₂ x₀ y₀ z₀
  have hH3 := isParamProb_borelH3 hΦ hL hM; have hH4 := isParamProb_borelH4 hΦ hT hL hM
  let Q1 : Γ → ℝ → ℝ := fun γ t₁ ↦ borelH4 Φ T L M γ (g * g₀) t₁
  let Q2 : Γ → ℝ → ℝ := fun γ t₁ ↦ avgIccReal T fun t₂ ↦ borelH3 Φ L M γ g (t₁ + s₁) (t₂ + s₂)
  let Q3 : Γ → ℝ → ℝ := fun γ t₁ ↦ borelH4 Φ T L M γ g (t₁ + s₁)
  let Q4 : Γ → ℝ → ℝ := fun γ t₁ ↦ borelH4 Φ T L M γ g t₁
  have hQ1 : IsParamProb Q1 :=
    isParamProb_comp hH4 (fun t₁ : ℝ ↦ (g * g₀, t₁)) (continuous_const.prodMk continuous_id)
  have hQ2 : IsParamProb Q2 := isParamProb_avgIccReal_comp hT hH3
    (fun q : ℝ × ℝ ↦ (g, q.1 + s₁, q.2 + s₂))
    (continuous_const.prodMk
      ((continuous_fst.add continuous_const).prodMk (continuous_snd.add continuous_const)))
  have hQ3 : IsParamProb Q3 := isParamProb_comp hH4 (fun t₁ : ℝ ↦ (g, t₁ + s₁))
    (continuous_const.prodMk (continuous_id.add continuous_const))
  have hQ4 : IsParamProb Q4 :=
    isParamProb_comp hH4 (fun t₁ : ℝ ↦ (g, t₁)) (continuous_const.prodMk continuous_id)
  have hstepA : ∑' γ, |avgIccReal T (Q1 γ) - avgIccReal T (Q2 γ)| ≤
      Real.exp (3 * T) * (|x₀| + |y₀|) / L + Real.exp (3 * T) * (|z₀| + |x₀| * L) / M := by
    refine tsum_abs_avgIccReal_congr_le hT hQ1 hQ2 (by positivity) fun t₁ ht₁ ↦
      tsum_abs_avgIccReal_congr_le hT
        (isParamProb_comp hH3 (fun t₂ : ℝ ↦ (g * g₀, t₁, t₂))
          (continuous_const.prodMk (continuous_const.prodMk continuous_id)))
        (isParamProb_comp hH3 (fun t₂ : ℝ ↦ (g, t₁ + s₁, t₂ + s₂)) (continuous_const.prodMk
          (continuous_const.prodMk (continuous_id.add continuous_const))))
        (by positivity) fun t₂ ht₂ ↦ ?_
    have hmul (γ : Γ) : borelH3 Φ L M γ (g * g₀) t₁ t₂ =
        avgIccReal L fun x ↦ avgIccReal L fun y ↦ borelPz Φ M g (t₁ + s₁) (t₂ + s₂)
          (Real.exp (t₂ - t₁) * x₀) (Real.exp (-t₁ - 2 * t₂) * y₀)
          (Real.exp (-2 * t₁ - t₂) * z₀) γ (x, y) := by
      dsimp only [borelH3, borelH2, borelH1, borelPz, g₀]
      congr 1; ext x; congr 1; ext y; congr 1; ext z; congr 1
      rw [mul_assoc, posBorelParam_mul]; ring_nf
    simp_rw [hmul]
    have hexp (u : ℝ) (hu : u ≤ 3 * T) (w : ℝ) : |Real.exp u * w| ≤ Real.exp (3 * T) * |w| := by
      rw [abs_mul, abs_of_pos (Real.exp_pos _)]
      exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hu) (abs_nonneg _)
    have hdx := hexp (t₂ - t₁) (by linarith [ht₁.1, ht₁.2, ht₂.1, ht₂.2, hT]) x₀
    have hdy := hexp (-t₁ - 2 * t₂) (by linarith [ht₁.1, ht₁.2, ht₂.1, ht₂.2, hT]) y₀
    have hdz0 := hexp (-2 * t₁ - t₂) (by linarith [ht₁.1, ht₁.2, ht₂.1, ht₂.2, hT]) z₀
    refine (borelH3_shift_le hΦ hL hM g (t₁ + s₁) (t₂ + s₂) _ _ _).trans ?_
    exact add_le_add (div_le_div_of_nonneg_right (by linarith) hL.le)
      (div_le_div_of_nonneg_right (by nlinarith [hL]) hM.le)
  have hstepB : ∑' γ, |avgIccReal T (Q2 γ) - avgIccReal T (Q3 γ)| ≤ |s₂| / T :=
    tsum_abs_avgIccReal_congr_le hT hQ2 hQ3 (by positivity) fun t₁ _ ↦
      tsum_abs_avgIccReal_shift_le hT s₂
        (isParamProb_comp hH3 (fun t₂ : ℝ ↦ (g, t₁ + s₁, t₂))
          (continuous_const.prodMk (continuous_const.prodMk continuous_id)))
  have hstepC : ∑' γ, |avgIccReal T (Q3 γ) - avgIccReal T (Q4 γ)| ≤ |s₁| / T :=
    tsum_abs_avgIccReal_shift_le hT s₁ hQ4
  let hs {Q : Γ → ℝ → ℝ} (hQ : IsParamProb Q) := summable_avgIccReal_of_isParamProb hT hQ
  change ∑' γ, |avgIccReal T (Q1 γ) - avgIccReal T (Q4 γ)| ≤ _
  linarith [add_div |s₁| |s₂| T, tsum_abs_triangle ((hs hQ1).sub (hs hQ2)).abs
    ((hs hQ2).sub (hs hQ3)).abs, tsum_abs_triangle ((hs hQ1).sub (hs hQ3)).abs
    ((hs hQ3).sub (hs hQ4)).abs]

private lemma isTopologicallyAmenable_borelQuotient_aux {Γ : Type*} [Group Γ]
    {ι : Γ →* SpecialLinearGroup (Fin 3) ℝ} (_hι : Function.Injective ι) {δ₀ : ℝ} (hδ₀ : 0 < δ₀)
    (hsep : ∀ γ : Γ, γ ≠ 1 → ∃ i j : Fin 3,
      δ₀ ≤ |(ι γ : Matrix (Fin 3) (Fin 3) ℝ) i j - (1 : Matrix (Fin 3) (Fin 3) ℝ) i j|) :
    let _ := MulAction.compHom (SpecialLinearGroup (Fin 3) ℝ ⧸ borelSubgroup) ι
    MulAction.IsTopologicallyAmenable Γ (SpecialLinearGroup (Fin 3) ℝ ⧸ borelSubgroup) := by
  let _ : MulAction Γ (SpecialLinearGroup (Fin 3) ℝ ⧸ borelSubgroup) :=
    MulAction.compHom (SpecialLinearGroup (Fin 3) ℝ ⧸ borelSubgroup) ι
  have _ : Countable Γ := countable_of_entry_sep hδ₀ hsep
  obtain ⟨hφ_cont, hφ_nonneg, hφ_sum, hφ_left, hφ_right⟩ := phiBar_props hδ₀ hsep
  have hφ_prob : IsParamProb (phiBar ι) := ⟨hφ_cont, hφ_nonneg, hφ_sum⟩
  let T : ℕ → ℝ := fun n ↦ (n : ℝ) + 1
  let L : ℕ → ℝ := fun n ↦ ((n : ℝ) + 1) * Real.exp (3 * T n)
  let M : ℕ → ℝ := fun n ↦ ((n : ℝ) + 1) * Real.exp (3 * T n) * (1 + L n)
  have hT (n : ℕ) : 0 < T n := by dsimp [T]; positivity
  have hL (n : ℕ) : 0 < L n := by dsimp [L]; positivity
  have hM (n : ℕ) : 0 < M n := by dsimp [M]; positivity
  let F : ℕ → Γ → SpecialLinearGroup (Fin 3) ℝ → ℝ := fun n ↦
    borelF (phiBar ι) (T n) (L n) (M n)
  have hF (n : ℕ) : IsParamProb (F n) := isParamProb_borelF hφ_prob (hT n) (hL n) (hM n)
  let vec : ℕ → SpecialLinearGroup (Fin 3) ℝ → lp (fun _ : Γ ↦ ℝ) 1 := fun n g ↦
    ⟨fun γ ↦ F n γ (iwasawaSO g).1, by
      change Memℓp (fun γ ↦ F n γ (iwasawaSO g).1) 1
      rw [memℓp_gen_iff (by rw [ENNReal.toReal_one]; exact zero_lt_one)]
      simpa only [ENNReal.toReal_one, Real.rpow_one, Real.norm_of_nonneg ((hF n).2.1 _ _)]
        using summable_of_tsum_eq_one ((hF n).2.2 (iwasawaSO g).1)⟩
  have hvec_prob (n : ℕ) (g : SpecialLinearGroup (Fin 3) ℝ) : MulAction.IsProbVector (vec n g) :=
    MulAction.isProbVector_iff.mpr
      ⟨fun γ ↦ (hF n).2.1 γ (iwasawaSO g).1, (hF n).2.2 (iwasawaSO g).1⟩
  have hvec_inv (n : ℕ) (g : SpecialLinearGroup (Fin 3) ℝ) (p : borelSubgroup) :
      vec n (g * p.1) = vec n g := by
    ext γ; change F n γ (iwasawaSO (g * p.1)).1 = F n γ (iwasawaSO g).1
    rw [iwasawaSO_mul_borel]; exact borelF_right hφ_right γ (iwasawaSO g).1 (borelSignHom p)
  have hvec_cont (n : ℕ) : Continuous (vec n) :=
    scheffe_continuous_lp_one (vec n) (hvec_prob n) fun γ ↦
      ((hF n).1 γ).comp (continuous_subtype_val.comp continuous_iwasawaSO)
  let μFun : ℕ → (SpecialLinearGroup (Fin 3) ℝ ⧸ borelSubgroup) → lp (fun _ : Γ ↦ ℝ) 1 :=
    fun n ↦ Quotient.lift (vec n) fun g₁ g₂
        (hr : (QuotientGroup.leftRel borelSubgroup) g₁ g₂) ↦ by
      have hg2 : g₂ = g₁ * (g₁⁻¹ * g₂) := (mul_inv_cancel_left g₁ g₂).symm
      conv_rhs => rw [hg2]
      exact (hvec_inv n g₁ ⟨g₁⁻¹ * g₂, QuotientGroup.leftRel_apply.mp hr⟩).symm
  have hμ_cont (n : ℕ) : Continuous (μFun n) :=
    QuotientGroup.isOpenQuotientMap_mk.isQuotientMap.continuous_iff.mpr (hvec_cont n)
  rw [MulAction.isTopologicallyAmenable_iff]
  refine ⟨fun n ↦ ⟨μFun n, hμ_cont n⟩, fun n x ↦ Quotient.inductionOn' x (hvec_prob n),
    fun γ₀ ε hε ↦ ?_⟩
  let bm : specialOrthogonalSubgroup → Matrix (Fin 3) (Fin 3) ℝ := fun k ↦
    ((iwasawaPosBorel (ι γ₀ * k.1) : SpecialLinearGroup (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ)
  let s1 : specialOrthogonalSubgroup → ℝ := fun k ↦ Real.log (bm k 0 0)
  let s2 : specialOrthogonalSubgroup → ℝ := fun k ↦ Real.log (bm k 1 1)
  let x0 : specialOrthogonalSubgroup → ℝ := fun k ↦ bm k 0 1 / bm k 0 0
  let y0 : specialOrthogonalSubgroup → ℝ := fun k ↦ bm k 1 2 / bm k 1 1
  let z0 : specialOrthogonalSubgroup → ℝ := fun k ↦ bm k 0 2 / bm k 0 0
  have hb_cont : Continuous (fun k : specialOrthogonalSubgroup ↦ iwasawaPosBorel (ι γ₀ * k.1)) :=
    continuous_iwasawaPosBorel.comp (continuous_const.mul continuous_subtype_val)
  have hbe (i j : Fin 3) : Continuous (fun k : specialOrthogonalSubgroup ↦ bm k i j) :=
    ((continuous_subtype_val : Continuous (Subtype.val : SpecialLinearGroup (Fin 3) ℝ → _)).comp
      ((continuous_subtype_val : Continuous (Subtype.val : posBorelSubgroup → _)).comp
        hb_cont)).matrix_elem i j
  have hpos0 (k : specialOrthogonalSubgroup) : bm k 0 0 ≠ 0 :=
    (mem_posBorelSubgroup_iff.mp (iwasawaPosBorel _).2).2 0 |>.ne'
  have hpos1 (k : specialOrthogonalSubgroup) : bm k 1 1 ≠ 0 :=
    (mem_posBorelSubgroup_iff.mp (iwasawaPosBorel _).2).2 1 |>.ne'
  have hMcont : Continuous (fun k : specialOrthogonalSubgroup ↦
      |s1 k| + |s2 k| + |x0 k| + |y0 k| + |z0 k|) :=
    (((((hbe 0 0).log hpos0).abs.add ((hbe 1 1).log hpos1).abs).add
      ((hbe 0 1).div (hbe 0 0) hpos0).abs).add ((hbe 1 2).div (hbe 1 1) hpos1).abs).add
      ((hbe 0 2).div (hbe 0 0) hpos0).abs
  obtain ⟨kmax, _, hkmax⟩ := isCompact_univ.exists_isMaxOn ⟨1, Set.mem_univ _⟩ hMcont.continuousOn
  set C : ℝ := |s1 kmax| + |s2 kmax| + |x0 kmax| + |y0 kmax| + |z0 kmax| + 1
  have hC : 0 < C := by dsimp [C]; positivity
  obtain ⟨N, hN⟩ := exists_nat_gt (3 * C / ε)
  refine ⟨N, fun n hn x ↦ Quotient.inductionOn' x fun g ↦ ?_⟩
  let k : specialOrthogonalSubgroup := iwasawaSO g
  have hgx : (Quotient.mk'' g : SpecialLinearGroup (Fin 3) ℝ ⧸ borelSubgroup) =
      Quotient.mk'' k.1 := by
    change QuotientGroup.mk (s := borelSubgroup) g = QuotientGroup.mk (s := borelSubgroup) k.1
    rw [QuotientGroup.eq]; have hinv : g⁻¹ * k.1 = ((iwasawaPosBorel g).1)⁻¹ := by
      conv_lhs => rw [← iwasawaSO_mul_iwasawaPosBorel g]
      change ((iwasawaSO g).1 * (iwasawaPosBorel g).1)⁻¹ * (iwasawaSO g).1 = _; group
    rw [hinv]; exact borelSubgroup.inv_mem (mem_posBorelSubgroup_iff.mp (iwasawaPosBorel g).2).1
  have hsmul : γ₀ • (Quotient.mk'' k.1 : SpecialLinearGroup (Fin 3) ℝ ⧸ borelSubgroup) =
      Quotient.mk'' (ι γ₀ * k.1) := rfl
  have hμ_mk (h : SpecialLinearGroup (Fin 3) ℝ) : μFun n (Quotient.mk'' h) = vec n h := rfl
  have hso_k : iwasawaSO k.1 = k := (iwasawa_unique (by
    rw [iwasawaSO_mul_iwasawaPosBorel]; exact (mul_one k.1).symm :
    (iwasawaSO k.1 : SpecialLinearGroup (Fin 3) ℝ) * iwasawaPosBorel k.1 =
      k.1 * (1 : posBorelSubgroup).1)).1
  have hcoord (γ : Γ) : (MulAction.leftTranslateL1 γ₀ (vec n k.1) - vec n (ι γ₀ * k.1)) γ =
      F n γ ((iwasawaSO (ι γ₀ * k.1)).1 * posBorelParam (s1 k) (s2 k) (x0 k) (y0 k) (z0 k)) -
        F n γ (iwasawaSO (ι γ₀ * k.1)).1 := by
    rw [lp.coeFn_sub, Pi.sub_apply, MulAction.leftTranslateL1_apply]
    have h1 : (vec n k.1) (γ₀⁻¹ * γ) = F n (γ₀⁻¹ * γ) (iwasawaSO k.1).1 := rfl
    have h2 : (vec n (ι γ₀ * k.1)) γ = F n γ (iwasawaSO (ι γ₀ * k.1)).1 := rfl
    have hL' : F n (γ₀⁻¹ * γ) k.1 = F n γ (ι γ₀ * k.1) := by
      dsimp only [F]; exact (borelF_left (fun a b ↦ hφ_left a γ₀ b) γ k.1).symm
    have hR' : (iwasawaSO (ι γ₀ * k.1)).1 * posBorelParam (s1 k) (s2 k) (x0 k) (y0 k) (z0 k) =
        ι γ₀ * k.1 := by
      rw [← eq_posBorelParam_of_mem (iwasawaPosBorel (ι γ₀ * k.1)), iwasawaSO_mul_iwasawaPosBorel]
    rw [h1, h2, hso_k, hL', hR']
  dsimp only [ContinuousMap.coe_mk]
  rw [hgx, hsmul, hμ_mk, hμ_mk, lp_one_norm_eq_tsum_abs,
    tsum_congr fun γ ↦ congrArg abs (hcoord γ)]
  have hkC : |s1 k| + |s2 k| + |x0 k| + |y0 k| + |z0 k| ≤ C :=
    (hkmax (Set.mem_univ k)).trans (by dsimp [C]; linarith)
  have h1 : |s1 k| + |s2 k| ≤ C := by
    linarith [abs_nonneg (x0 k), abs_nonneg (y0 k), abs_nonneg (z0 k)]
  have h2 : |x0 k| + |y0 k| ≤ C := by
    linarith [abs_nonneg (s1 k), abs_nonneg (s2 k), abs_nonneg (z0 k)]
  have h3 : |z0 k| + |x0 k| * L n ≤ C * (1 + L n) := by
    have hzC : |z0 k| ≤ C := by
      linarith [abs_nonneg (s1 k), abs_nonneg (s2 k), abs_nonneg (x0 k), abs_nonneg (y0 k)]
    have hxC : |x0 k| ≤ C := by linarith [h2, abs_nonneg (y0 k)]
    nlinarith [hL n]
  have hT_le : (|s1 k| + |s2 k|) / T n ≤ C / ((n : ℝ) + 1) := by
    dsimp [T]; exact div_le_div_of_nonneg_right h1 (by positivity)
  have hL_le : Real.exp (3 * T n) * (|x0 k| + |y0 k|) / L n ≤ C / ((n : ℝ) + 1) := by
    dsimp [L]; rw [show Real.exp (3 * T n) * (|x0 k| + |y0 k|) /
      (((n : ℝ) + 1) * Real.exp (3 * T n)) = (|x0 k| + |y0 k|) / ((n : ℝ) + 1) by field_simp]
    exact div_le_div_of_nonneg_right h2 (by positivity)
  have hM_le : Real.exp (3 * T n) * (|z0 k| + |x0 k| * L n) / M n ≤ C / ((n : ℝ) + 1) := by
    have hpos1L : 0 < 1 + L n := by linarith [hL n]
    have heq : Real.exp (3 * T n) * (|z0 k| + |x0 k| * L n) / M n =
        (|z0 k| + |x0 k| * L n) / (((n : ℝ) + 1) * (1 + L n)) := by dsimp [M]; field_simp
    rw [heq, div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
  have h3C : 3 * C / ((n : ℝ) + 1) < ε := by
    rw [div_lt_iff₀ (by positivity)]
    have hn' : (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hN' : 3 * C < ε * (N : ℝ) := by linarith [(div_lt_iff₀ hε).mp hN]
    nlinarith
  calc ∑' γ : Γ, |F n γ ((iwasawaSO (ι γ₀ * k.1)).1 *
          posBorelParam (s1 k) (s2 k) (x0 k) (y0 k) (z0 k)) - F n γ (iwasawaSO (ι γ₀ * k.1)).1|
      ≤ (|s1 k| + |s2 k|) / T n + Real.exp (3 * T n) * (|x0 k| + |y0 k|) / L n +
          Real.exp (3 * T n) * (|z0 k| + |x0 k| * L n) / M n :=
        borelF_shift_le hφ_prob (hT n) (hL n) (hM n)
          (iwasawaSO (ι γ₀ * k.1)).1 (s1 k) (s2 k) (x0 k) (y0 k) (z0 k)
    _ ≤ C / ((n : ℝ) + 1) + C / ((n : ℝ) + 1) + C / ((n : ℝ) + 1) :=
        add_le_add (add_le_add hT_le hL_le) hM_le
    _ = 3 * C / ((n : ℝ) + 1) := by ring
    _ < ε := h3C

/-- Any group `Γ` embedded into `SL(3, ℝ)` with a uniform positive entrywise separation from the
identity acts **topologically amenably** on `SL(3, ℝ) ⧸ borelSubgroup`. -/
theorem isTopologicallyAmenable_borelQuotient_of_entry_sep {Γ : Type*} [Group Γ]
    (ι : Γ →* SpecialLinearGroup (Fin 3) ℝ) (hι : Function.Injective ι) {δ₀ : ℝ} (hδ₀ : 0 < δ₀)
    (hsep : ∀ γ : Γ, γ ≠ 1 → ∃ i j : Fin 3,
      δ₀ ≤ |(ι γ : Matrix (Fin 3) (Fin 3) ℝ) i j - (1 : Matrix (Fin 3) (Fin 3) ℝ) i j|) :
    let _ := MulAction.compHom (SpecialLinearGroup (Fin 3) ℝ ⧸ borelSubgroup) ι
    MulAction.IsTopologicallyAmenable Γ (SpecialLinearGroup (Fin 3) ℝ ⧸ borelSubgroup) :=
  isTopologicallyAmenable_borelQuotient_aux hι hδ₀ hsep

/-- Any group `Γ` embedded as a **discrete subgroup** of `SL(3, ℝ)` acts topologically amenably
on `SL(3, ℝ) ⧸ borelSubgroup`. -/
theorem isTopologicallyAmenable_borelQuotient_of_discrete {Γ : Type*} [Group Γ]
    (ι : Γ →* SpecialLinearGroup (Fin 3) ℝ) (hι : Function.Injective ι)
    [DiscreteTopology ι.range] :
    let _ := MulAction.compHom (SpecialLinearGroup (Fin 3) ℝ ⧸ borelSubgroup) ι
    MulAction.IsTopologicallyAmenable Γ (SpecialLinearGroup (Fin 3) ℝ ⧸ borelSubgroup) := by
  have h1 : ({⟨1, ι.range.one_mem⟩} : Set ι.range) ∈ 𝓝 (⟨1, ι.range.one_mem⟩ : ι.range) :=
    (isOpen_discrete _).mem_nhds rfl
  rw [nhds_subtype, Filter.mem_comap] at h1; obtain ⟨U, hU, hUsub⟩ := h1
  have hind : Topology.IsInducing
      (fun g : SpecialLinearGroup (Fin 3) ℝ ↦ (g : Matrix (Fin 3) (Fin 3) ℝ)) := ⟨rfl⟩
  rw [hind.nhds_eq_comap, Filter.mem_comap] at hU; obtain ⟨V, hV, hVsub⟩ := hU
  have hmcont : Continuous (fun A : Fin 3 → Fin 3 → ℝ ↦ Matrix.of A) :=
    continuous_matrix fun i j ↦ (_root_.continuous_apply j).comp (_root_.continuous_apply i)
  have hV' : Matrix.of ⁻¹' V ∈ 𝓝 (Matrix.of.symm (1 : Matrix (Fin 3) (Fin 3) ℝ)) :=
    hmcont.continuousAt.preimage_mem_nhds
      (by simpa only [coe_one, Equiv.apply_symm_apply] using hV)
  rw [Metric.mem_nhds_iff] at hV'; obtain ⟨δ, hδ, hball⟩ := hV'
  refine isTopologicallyAmenable_borelQuotient_of_entry_sep ι hι (δ₀ := δ / 2) (by positivity)
    fun γ hγ ↦ ?_
  by_contra hno; push Not at hno
  have hdist : dist (Matrix.of.symm (ι γ : Matrix (Fin 3) (Fin 3) ℝ))
      (Matrix.of.symm (1 : Matrix (Fin 3) (Fin 3) ℝ)) < δ := by
    rw [dist_pi_lt_iff hδ]; intro i; rw [dist_pi_lt_iff hδ]; intro j
    rw [Real.dist_eq]; exact (hno i j).trans (by linarith)
  have hmemV : (ι γ : Matrix (Fin 3) (Fin 3) ℝ) ∈ V := by
    simpa only [Set.mem_preimage, Equiv.apply_symm_apply] using hball hdist
  exact hγ (hι ((congrArg Subtype.val
    (hUsub (hVsub hmemV) : (⟨ι γ, ⟨γ, rfl⟩⟩ : ι.range) ∈ _)).trans (map_one ι).symm))

/-- `SL(3, ℤ)` acts **topologically amenably** on `SL(3, ℝ) ⧸ borelSubgroup` via
`borelFlagMulActionInt`. -/
theorem isTopologicallyAmenable_int_borelQuotient :
    @MulAction.IsTopologicallyAmenable (SpecialLinearGroup (Fin 3) ℤ)
      (SpecialLinearGroup (Fin 3) ℝ ⧸ borelSubgroup) _ _ borelFlagMulActionInt := by
  have hinj : Function.Injective (SpecialLinearGroup.map (Int.castRingHom ℝ) :
      SpecialLinearGroup (Fin 3) ℤ →* SpecialLinearGroup (Fin 3) ℝ) := fun a b hab ↦ by
    ext i j; have hij := congrFun (congrFun (congrArg Subtype.val hab) i) j
    change ((a.map (Int.castRingHom ℝ) : Matrix (Fin 3) (Fin 3) ℝ) i j) =
      (b.map (Int.castRingHom ℝ) : Matrix (Fin 3) (Fin 3) ℝ) i j at hij
    simp only [SpecialLinearGroup.map_apply_coe, Matrix.map_apply, eq_intCast] at hij
    exact_mod_cast hij
  refine isTopologicallyAmenable_borelQuotient_of_entry_sep
    (SpecialLinearGroup.map (Int.castRingHom ℝ)) hinj (δ₀ := 1) zero_lt_one fun γ hγ ↦ ?_
  obtain ⟨i, j, hij⟩ : ∃ i j : Fin 3,
      (γ : Matrix (Fin 3) (Fin 3) ℤ) i j ≠ (1 : Matrix (Fin 3) (Fin 3) ℤ) i j := by
    by_contra hall; push Not at hall; exact hγ (by ext i j; exact hall i j)
  refine ⟨i, j, ?_⟩
  have hcast : ((SpecialLinearGroup.map (Int.castRingHom ℝ) γ : SpecialLinearGroup (Fin 3) ℝ) :
      Matrix (Fin 3) (Fin 3) ℝ) i j - (1 : Matrix (Fin 3) (Fin 3) ℝ) i j =
      (((γ : Matrix (Fin 3) (Fin 3) ℤ) i j - (1 : Matrix (Fin 3) (Fin 3) ℤ) i j : ℤ) : ℝ) := by
    simp only [SpecialLinearGroup.map_apply_coe, Matrix.map_apply, eq_intCast, Int.cast_sub]
    congr 1; by_cases h : i = j <;> simp [Matrix.one_apply, h]
  rw [hcast, ← Int.cast_abs]; exact_mod_cast Int.one_le_abs (sub_ne_zero.mpr hij)

/-- `SL(3, ℤ)` acts **topologically amenably** on the full flag manifold `BorelFlagManifold`. -/
theorem isTopologicallyAmenable_int_borelFlagManifold :
    MulAction.IsTopologicallyAmenable (SpecialLinearGroup (Fin 3) ℤ) BorelFlagManifold := by
  let _ := borelFlagMulActionInt
  exact MulAction.IsTopologicallyAmenable.of_equivariant_continuousMap
    isTopologicallyAmenable_int_borelQuotient
    ⟨borelFlagManifoldHomeomorph, borelFlagManifoldHomeomorph.continuous⟩
    fun γ x ↦ borelFlagManifoldHomeomorph_smul_int γ x

end Amenability

/-! ### 2. Ping-pong embedding of `F₂` into `SL(3, ℤ)` and non-amenability obstruction -/

section NonAmenabilityContrast

private def sl3PingA : SpecialLinearGroup (Fin 3) ℤ :=
  ⟨!![1, 2, 0; 0, 1, 0; 0, 0, 1], by decide⟩

private def sl3PingB : SpecialLinearGroup (Fin 3) ℤ :=
  ⟨!![1, 0, 0; 2, 1, 0; 0, 0, 1], by decide⟩

private def sl3ShearU (k : ℤ) : SpecialLinearGroup (Fin 3) ℤ :=
  ⟨!![1, 2 * k, 0; 0, 1, 0; 0, 0, 1], by simp [Matrix.det_fin_three]⟩

private def sl3ShearL (k : ℤ) : SpecialLinearGroup (Fin 3) ℤ :=
  ⟨!![1, 0, 0; 2 * k, 1, 0; 0, 0, 1], by simp [Matrix.det_fin_three]⟩

private lemma sl3Shear_zpow (M : ℤ → SpecialLinearGroup (Fin 3) ℤ)
    (h0 : M 0 = 1) (hadd : ∀ a b, M a * M b = M (a + b)) (n : ℤ) : M 1 ^ n = M n := by
  have hnat (m : ℕ) : M 1 ^ m = M m := by
    induction m with
    | zero => simp [h0]
    | succ m ih => rw [pow_succ, ih, hadd]; push_cast; rfl
  rcases Int.eq_nat_or_neg n with ⟨m, rfl | rfl⟩
  · simpa [zpow_natCast] using hnat m
  · have hz : M 1 ^ (-(m : ℤ)) = (M 1 ^ (m : ℤ))⁻¹ := _root_.zpow_neg (M 1) (m : ℤ)
    change M 1 ^ (-(m : ℤ)) = M (-(m : ℤ))
    rw [hz, zpow_natCast, hnat m]
    exact (eq_inv_of_mul_eq_one_left (by rw [hadd, neg_add_cancel, h0])).symm

private lemma sl3PingA_zpow (n : ℤ) : sl3PingA ^ n = sl3ShearU n := by
  have h1 : sl3PingA = sl3ShearU 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [sl3ShearU, sl3PingA]
  rw [h1]; refine sl3Shear_zpow sl3ShearU ?_ (fun a b ↦ ?_) n
  · ext i j; fin_cases i <;> fin_cases j <;> simp [sl3ShearU]
  · ext i j; rw [coe_mul, Matrix.mul_apply, Fin.sum_univ_three]
    fin_cases i <;> fin_cases j <;> simp [sl3ShearU]; ring

private lemma sl3PingB_zpow (n : ℤ) : sl3PingB ^ n = sl3ShearL n := by
  have h1 : sl3PingB = sl3ShearL 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [sl3ShearL, sl3PingB]
  rw [h1]; refine sl3Shear_zpow sl3ShearL ?_ (fun a b ↦ ?_) n
  · ext i j; fin_cases i <;> fin_cases j <;> simp [sl3ShearL]
  · ext i j; rw [coe_mul, Matrix.mul_apply, Fin.sum_univ_three]
    fin_cases i <;> fin_cases j <;> simp [sl3ShearL]; ring

/-- Explicit Sanov ping-pong group homomorphism `FreeGroup (Fin 2) →* SL(3, ℤ)` sending the two
free generators to the upper and lower `2`-shears in the top-left `2 × 2` block. -/
def freeGroupEmbeddingInt : FreeGroup (Fin 2) →* SpecialLinearGroup (Fin 3) ℤ :=
  FreeGroup.lift ![sl3PingA, sl3PingB]

/-- Evaluation of `freeGroupEmbeddingInt` on the first free generator `0 : Fin 2`. -/
@[simp]
theorem coe_freeGroupEmbeddingInt_of_zero :
    (freeGroupEmbeddingInt (FreeGroup.of 0) : Matrix (Fin 3) (Fin 3) ℤ) =
      !![1, 2, 0; 0, 1, 0; 0, 0, 1] := by
  rw [freeGroupEmbeddingInt, FreeGroup.lift_apply_of]; rfl

/-- Evaluation of `freeGroupEmbeddingInt` on the second free generator `1 : Fin 2`. -/
@[simp]
theorem coe_freeGroupEmbeddingInt_of_one :
    (freeGroupEmbeddingInt (FreeGroup.of 1) : Matrix (Fin 3) (Fin 3) ℤ) =
      !![1, 0, 0; 2, 1, 0; 0, 0, 1] := by
  rw [freeGroupEmbeddingInt, FreeGroup.lift_apply_of]; rfl

private lemma abs_ping_pong_step {a b n : ℤ} (hn : n ≠ 0) (hab : |a| < |b|) :
    |b| < |a + 2 * n * b| := by
  have hge1 : (1 : ℤ) ≤ |n| := Int.one_le_abs hn
  have htri : |2 * n * b| - |a| ≤ |a + 2 * n * b| := by
    have := abs_add_le (a + 2 * n * b) (-a)
    simp only [add_neg_cancel_comm, abs_neg] at this; linarith
  have hmul : 2 * |b| ≤ |2 * n * b| := by
    rw [abs_mul, abs_mul, abs_of_pos (by decide : (0 : ℤ) < 2)]; nlinarith [abs_nonneg b]
  linarith

/-- The homomorphism `freeGroupEmbeddingInt : FreeGroup (Fin 2) →* SL(3, ℤ)` is injective. -/
theorem injective_freeGroupEmbeddingInt : Function.Injective freeGroupEmbeddingInt := by
  let _ : MulAction (SpecialLinearGroup (Fin 3) ℤ) (Fin 3 → ℤ) :=
    { smul := fun g v ↦ (g : Matrix (Fin 3) (Fin 3) ℤ).mulVec v
      one_smul := fun v ↦ by simp
      mul_smul := fun g₁ g₂ v ↦ by
        change ((g₁ * g₂ : SpecialLinearGroup (Fin 3) ℤ) : Matrix (Fin 3) (Fin 3) ℤ).mulVec v =
          (g₁ : Matrix (Fin 3) (Fin 3) ℤ).mulVec ((g₂ : Matrix (Fin 3) (Fin 3) ℤ).mulVec v)
        rw [coe_mul, Matrix.mulVec_mulVec] }
  let X : Set (Fin 3 → ℤ) := {v | |v 1| < |v 0|}
  let Y : Set (Fin 3 → ℤ) := {v | |v 0| < |v 1|}
  refine FreeGroup.injective_lift_of_ping_pong_pair (a := sl3PingA) (b := sl3PingB)
    (X := X) (Y := Y) ⟨![1, 0, 0], by simp [X]⟩
    (Set.disjoint_left.mpr fun v hvX hvY ↦ by
      change |v 1| < |v 0| at hvX; change |v 0| < |v 1| at hvY; linarith)
    (fun n hn ↦ ?_) (fun n hn ↦ ?_)
  · rintro _ ⟨v, hv, rfl⟩
    have hsm : sl3PingA ^ n • v = (sl3ShearU n : Matrix (Fin 3) (Fin 3) ℤ).mulVec v :=
      congrArg (fun g : SpecialLinearGroup (Fin 3) ℤ ↦
        (g : Matrix (Fin 3) (Fin 3) ℤ).mulVec v) (sl3PingA_zpow n)
    change |((sl3PingA ^ n • v) : Fin 3 → ℤ) 1| < |((sl3PingA ^ n • v) : Fin 3 → ℤ) 0|
    rw [hsm]; simp only [sl3ShearU, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
      Matrix.of_apply, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, one_mul, zero_mul, add_zero,
      zero_add]
    exact abs_ping_pong_step hn hv
  · rintro _ ⟨v, hv, rfl⟩
    have hsm : sl3PingB ^ n • v = (sl3ShearL n : Matrix (Fin 3) (Fin 3) ℤ).mulVec v :=
      congrArg (fun g : SpecialLinearGroup (Fin 3) ℤ ↦
        (g : Matrix (Fin 3) (Fin 3) ℤ).mulVec v) (sl3PingB_zpow n)
    change |((sl3PingB ^ n • v) : Fin 3 → ℤ) 0| < |((sl3PingB ^ n • v) : Fin 3 → ℤ) 1|
    rw [hsm]; simp only [sl3ShearL, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
      Matrix.of_apply, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, one_mul, zero_mul, add_zero]
    rw [add_comm]; exact abs_ping_pong_step hn hv

/-- Any continuous action of `SL(3, ℤ)` on a space `X` admitting an `SL(3, ℤ)`-invariant Borel
probability measure fails to be topologically amenable. -/
theorem not_isTopologicallyAmenable_int_of_invariantProbMeasure {X : Type*}
    [TopologicalSpace X] [MulAction (SpecialLinearGroup (Fin 3) ℤ) X]
    [ContinuousConstSMul (SpecialLinearGroup (Fin 3) ℤ) X] [MeasurableSpace X]
    [OpensMeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
    [SMulInvariantMeasure (SpecialLinearGroup (Fin 3) ℤ) X μ] :
    ¬ MulAction.IsTopologicallyAmenable (SpecialLinearGroup (Fin 3) ℤ) X :=
  MulAction.not_isTopologicallyAmenable_of_exists_invariantProbMeasure
    freeGroupEmbeddingInt injective_freeGroupEmbeddingInt μ

/-- Sharpness contrast: the trivial action of `SL(3, ℤ)` on `Bool` is not topologically
amenable. -/
theorem not_isTopologicallyAmenable_int_bool :
    ¬ @MulAction.IsTopologicallyAmenable (SpecialLinearGroup (Fin 3) ℤ) Bool _ _
      (MulAction.trivialMulAction (SpecialLinearGroup (Fin 3) ℤ) Bool) := by
  let _ := MulAction.trivialMulAction (SpecialLinearGroup (Fin 3) ℤ) Bool
  have _ : ContinuousConstSMul (SpecialLinearGroup (Fin 3) ℤ) Bool :=
    ⟨fun _ ↦ continuous_of_discreteTopology⟩
  let _ : MeasurableSpace Bool := ⊤
  have _ : OpensMeasurableSpace Bool := ⟨fun _ _ ↦ trivial⟩
  let μ : Measure Bool := Measure.dirac true
  have _ : SMulInvariantMeasure (SpecialLinearGroup (Fin 3) ℤ) Bool μ :=
    ⟨fun g s _ ↦ congrArg μ (by ext x; simp [MulAction.trivialMulAction_smul])⟩
  exact not_isTopologicallyAmenable_int_of_invariantProbMeasure μ

end NonAmenabilityContrast

end Matrix.SpecialLinearGroup
