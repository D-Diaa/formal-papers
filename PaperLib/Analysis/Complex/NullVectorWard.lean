/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.Complex.RationalCritical

import Mathlib.Analysis.Calculus.FDeriv.Pi

/-!
# Interaction Potentials, Classical Null Vector Equations, and Conformal Ward Identities

Algebraic and differential theory of the interaction potentials `interactionTerm` and the
classical partition function `classicalPartitionFn` for critical points `x : Fin m → ℂ` and poles
`ζ : Fin d → ℂ`:
1. Reality, translation invariance, and degree-`-1` homogeneity of `interactionTerm`.
2. Classical null vector equations (`null_vector_eq`, `null_vector_eq_re`) for arbitrary `(m, d)`.
3. General moments, even-case characterization `d = n ∨ d = n + 1`, and conformal Ward identities
   at `m = 2n, d = n`.
4. Reality, positivity, and logarithmic derivatives (partial and Fréchet) of `classicalPartitionFn`.
5. Concrete witnesses: Joukowsky (`m = 2, d = 1`) and zero-pole sharpness (`m = 2, d = 0`).

## Main declarations

* `interactionTerm`, `interactionTerm_def`, `interactionTerm_im_eq_zero`,
  `interactionTerm_translate`, `interactionTerm_scale`.
* `null_vector_eq`, `null_vector_eq_re`.
* `sum_interactionTerm_eq_zero`, `sum_mul_interactionTerm_eq`, `sum_mul_interactionTerm_even_eq`,
  `sum_mul_interactionTerm_even_eq_neg_six_iff`, `sum_sq_mul_interactionTerm_eq`,
  `sum_sq_mul_interactionTerm_eq_neg_six`, `conformal_ward_identities`.
* `classicalPartitionFn`, `classicalPartitionFn_def`, `classicalPartitionFn_im_eq_zero`,
  `classicalPartitionFn_re_pos`, `hasDerivAt_classicalPartitionFn_update`,
  `hasDerivAt_log_classicalPartitionFn_update`,
  `hasDerivAt_log_classicalPartitionFn_of_differentiableAt`,
  `deriv_log_classicalPartitionFn_of_differentiableAt`, `hasFDerivAt_log_classicalPartitionFn`.
-/

@[expose] public section

namespace Complex.RationalCritical

section AuxSums

private lemma sum_sum_erase_swap {ι : Type*} [DecidableEq ι] (s : Finset ι) (f : ι → ι → ℂ) :
    ∑ a ∈ s, ∑ b ∈ s.erase a, f a b = ∑ a ∈ s, ∑ b ∈ s.erase a, f b a := by
  have h1 : ∀ g : ι → ι → ℂ,
      ∑ a ∈ s, ∑ b ∈ s.erase a, g a b = ∑ a ∈ s, ∑ b ∈ s, if a = b then 0 else g a b := fun g ↦
    Finset.sum_congr rfl fun a ha ↦ by
      rw [← Finset.add_sum_erase s (fun b ↦ if a = b then (0 : ℂ) else g a b) ha]
      simp only [↓reduceIte, zero_add]
      exact Finset.sum_congr rfl fun b hb ↦ by simp [(Finset.ne_of_mem_erase hb).symm]
  rw [h1 f, h1 (fun a b ↦ f b a), Finset.sum_comm]
  exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by
    by_cases hab : a = b <;> simp [hab, eq_comm]

private lemma two_mul_sum_sum_erase {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (f g : ι → ι → ℂ) (hfg : ∀ a ∈ s, ∀ b ∈ s, a ≠ b → f a b + f b a = g a b) :
    2 * ∑ a ∈ s, ∑ b ∈ s.erase a, f a b = ∑ a ∈ s, ∑ b ∈ s.erase a, g a b := by
  rw [two_mul]; nth_rw 2 [sum_sum_erase_swap s f]; simp only [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun a ha ↦ Finset.sum_congr rfl fun b hb ↦
    hfg a ha b (Finset.mem_of_mem_erase hb) (Finset.ne_of_mem_erase hb).symm

private lemma sum_sum_erase_eq_zero_of_antisymm {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (f : ι → ι → ℂ) (hf : ∀ a ∈ s, ∀ b ∈ s, a ≠ b → f a b + f b a = 0) :
    ∑ a ∈ s, ∑ b ∈ s.erase a, f a b = 0 := by
  have h2 := two_mul_sum_sum_erase s f (fun _ _ ↦ 0) hf
  simp only [Finset.sum_const_zero] at h2; exact (mul_eq_zero.mp h2).resolve_left two_ne_zero

private lemma sum_lt_sub_div_sub {N : ℕ} (a b : Fin N → ℂ) :
    ∑ p ∈ Finset.univ.filter (fun p : Fin N × Fin N ↦ p.1 < p.2),
        (b p.1 - b p.2) / (a p.1 - a p.2) =
      ∑ i : Fin N, ∑ k ∈ Finset.univ.erase i, b i / (a i - a k) := by
  let f : Fin N → Fin N → ℂ := fun i k ↦ (b i - b k) / (a i - a k)
  have hswap : ∑ p : Fin N × Fin N, (if p.1 < p.2 then f p.1 p.2 else 0) =
      ∑ p : Fin N × Fin N, (if p.2 < p.1 then f p.1 p.2 else 0) :=
    (Equiv.sum_comp (Equiv.prodComm (Fin N) (Fin N))
      (fun p : Fin N × Fin N ↦ if p.1 < p.2 then f p.1 p.2 else 0)).symm.trans
      (Finset.sum_congr rfl fun p _ ↦ by
        simp only [Equiv.prodComm_apply, Prod.fst_swap, Prod.snd_swap, f]
        rw [show b p.2 - b p.1 = -(b p.1 - b p.2) by ring,
          show a p.2 - a p.1 = -(a p.1 - a p.2) by ring, neg_div_neg_eq]; rfl)
  have hne : 2 * ∑ p ∈ Finset.univ.filter (fun p : Fin N × Fin N ↦ p.1 < p.2), f p.1 p.2 =
      ∑ i : Fin N, ∑ k ∈ Finset.univ.erase i, f i k := by
    rw [Finset.sum_filter, two_mul]; nth_rw 2 [hswap]
    rw [← Finset.sum_add_distrib, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
    simp only [lt_irrefl, ↓reduceIte, add_zero, zero_add]
    exact Finset.sum_congr rfl fun k hk ↦ by
      rcases lt_or_gt_of_ne (Finset.ne_of_mem_erase hk).symm with h | h <;> simp [h, h.not_gt]
  have hsplit := two_mul_sum_sum_erase Finset.univ (fun i k ↦ b i / (a i - a k)) f
    fun i _ k _ _ ↦ by
      simp only [f]; rw [show a k - a i = -(a i - a k) by ring, div_neg, ← sub_eq_add_neg, sub_div]
  linear_combination (hne.trans hsplit.symm) / 2

private lemma sum_sum_erase_div_sub {N : ℕ} {y : Fin N → ℂ} (hy : Function.Injective y) :
    ∑ a : Fin N, ∑ b ∈ Finset.univ.erase a, y a / (y a - y b) = (N : ℂ) * ((N : ℂ) - 1) / 2 := by
  have h2 := two_mul_sum_sum_erase Finset.univ (fun a b ↦ y a / (y a - y b)) (fun _ _ ↦ 1)
    fun a _ b _ hab ↦ by
      field_simp [sub_ne_zero.mpr (hy.ne hab), sub_ne_zero.mpr (hy.ne hab.symm)]; ring
  cases N with
  | zero => simp
  | succ n =>
    simp only [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, mul_one, Nat.add_sub_cancel] at h2
    push_cast at h2 ⊢; linear_combination h2 / 2

private lemma sum_sum_erase_sq_div_sub {N : ℕ} {y : Fin N → ℂ} (hy : Function.Injective y) :
    ∑ a : Fin N, ∑ b ∈ Finset.univ.erase a, (y a) ^ 2 / (y a - y b) =
      ((N : ℂ) - 1) * ∑ a : Fin N, y a := by
  have h2 := two_mul_sum_sum_erase Finset.univ (fun a b ↦ (y a) ^ 2 / (y a - y b))
    (fun a b ↦ y a + y b) fun a _ b _ hab ↦ by
      field_simp [sub_ne_zero.mpr (hy.ne hab), sub_ne_zero.mpr (hy.ne hab.symm)]; ring
  simp only [Finset.sum_add_distrib] at h2
  rw [← sum_sum_erase_swap Finset.univ (fun a _ ↦ y a), ← two_mul] at h2
  cases N with
  | zero => simp
  | succ n =>
    simp only [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, Nat.add_sub_cancel, ← Finset.mul_sum] at h2
    push_cast at h2 ⊢; linear_combination h2 / 2

end AuxSums

section InteractionPotential

/-- The `j`-th interaction potential `∑ k ≠ j, 2 / (x j - x k) + ∑ l, 4 / (ζ l - x j)`. -/
noncomputable def interactionTerm {m d : ℕ} (x : Fin m → ℂ) (ζ : Fin d → ℂ) (j : Fin m) : ℂ :=
  (∑ k ∈ Finset.univ.erase j, 2 / (x j - x k)) + ∑ l : Fin d, 4 / (ζ l - x j)

theorem interactionTerm_def {m d : ℕ} (x : Fin m → ℂ) (ζ : Fin d → ℂ) (j : Fin m) :
    interactionTerm x ζ j =
      (∑ k ∈ Finset.univ.erase j, 2 / (x j - x k)) + ∑ l : Fin d, 4 / (ζ l - x j) := rfl

/-- For real `x : Fin m → ℝ` and conjugation-invariant `ζ : Fin d → ℂ`, every
`interactionTerm (Complex.ofReal ∘ x) ζ j` has zero imaginary part. -/
theorem interactionTerm_im_eq_zero {m d : ℕ} (x : Fin m → ℝ) {ζ : Fin d → ℂ}
    (hconj : IsConjInvariant ζ) (j : Fin m) :
    (interactionTerm (Complex.ofReal ∘ x) ζ j).im = 0 := by
  rw [interactionTerm_def, Complex.add_im]
  have h1 : (∑ k ∈ Finset.univ.erase j, (2 : ℂ) / ((x j : ℂ) - (x k : ℂ))).im = 0 := by
    rw [show (∑ k ∈ Finset.univ.erase j, (2 : ℂ) / ((x j : ℂ) - (x k : ℂ))) =
        ((∑ k ∈ Finset.univ.erase j, (2 : ℝ) / (x j - x k) : ℝ) : ℂ) by push_cast; rfl,
      Complex.ofReal_im]
  have h2 : (∑ l : Fin d, (4 : ℂ) / (ζ l - (x j : ℂ))).im = 0 := by
    rw [show (∑ l : Fin d, (4 : ℂ) / (ζ l - (x j : ℂ))) =
        ((4 : ℝ) : ℂ) * ∑ l : Fin d, (ζ l - (x j : ℂ))⁻¹ by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun l _ ↦ by rw [div_eq_mul_inv]; norm_cast,
      Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
      sum_inv_im_eq_zero_of_isConjInvariant hconj (x j), mul_zero]
  simp only [Function.comp_apply, h1, h2, add_zero]

/-- Translation invariance of `interactionTerm`. -/
@[simp]
theorem interactionTerm_translate {m d : ℕ} (x : Fin m → ℂ) (ζ : Fin d → ℂ) (h : ℂ) (j : Fin m) :
    interactionTerm (fun i ↦ x i + h) (fun l ↦ ζ l + h) j = interactionTerm x ζ j := by
  simp only [interactionTerm_def, add_sub_add_right_eq_sub]

/-- Degree-`-1` homogeneity of `interactionTerm` under nonzero scaling `r ≠ 0`. -/
theorem interactionTerm_scale {m d : ℕ} (x : Fin m → ℂ) (ζ : Fin d → ℂ) {r : ℂ} (hr : r ≠ 0)
    (j : Fin m) :
    interactionTerm (fun i ↦ r * x i) (fun l ↦ r * ζ l) j = r⁻¹ * interactionTerm x ζ j := by
  rw [← inv_mul_cancel_left₀ hr (interactionTerm (fun i ↦ r * x i) (fun l ↦ r * ζ l) j)]
  congr 1; simp only [interactionTerm_def, mul_add, Finset.mul_sum]
  congr 1 <;> refine Finset.sum_congr rfl fun k _ ↦ by
    rw [← mul_sub, ← mul_div_assoc, mul_div_mul_left _ _ hr]

end InteractionPotential

section NullVectorEquations

private lemma null_vector_s_bracket {m : ℕ} {x : Fin m → ℂ} (hx : Function.Injective x)
    (j : Fin m) :
    let S : Finset (Fin m) := Finset.univ.erase j
    let s : Fin m → ℂ := fun a ↦ ∑ k ∈ Finset.univ.erase a, 2 / (x a - x k)
    (1 / 2 : ℂ) * (s j) ^ 2 + ∑ k ∈ S, (2 / (x k - x j)) * s k -
      ∑ k ∈ S, 6 / (x k - x j) ^ 2 = 0 := by
  intro S s
  have hsj_sq : (1 / 2 : ℂ) * (s j) ^ 2 = (∑ k ∈ S, 2 / (x j - x k) ^ 2) +
      ∑ k ∈ S, ∑ r ∈ S.erase k, 2 / ((x j - x k) * (x j - x r)) := by
    rw [sq, show s j * s j = ∑ k ∈ S, ∑ r ∈ S, (2 / (x j - x k)) * (2 / (x j - x r)) by
      simpa only [s, S] using Finset.sum_mul_sum S S _ _, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [← Finset.add_sum_erase S _ hk, mul_add, Finset.mul_sum]
    congr 1; · rw [div_mul_div_comm, ← sq]; ring
    · exact Finset.sum_congr rfl fun r _ ↦ by rw [div_mul_div_comm]; ring
  have hsk_sum : ∑ k ∈ S, (2 / (x k - x j)) * s k = (∑ k ∈ S, 4 / (x k - x j) ^ 2) +
      ∑ k ∈ S, ∑ r ∈ S.erase k, 4 / ((x k - x j) * (x k - x r)) := by
    rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun k hk ↦ ?_
    have herase : Finset.univ.erase k = insert j (S.erase k) := by
      ext r; simp only [S, Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_insert]
      exact ⟨fun hrk ↦ if hrj : r = j then Or.inl hrj else Or.inr ⟨hrk, hrj⟩,
        fun h ↦ h.elim (fun h ↦ h ▸ (Finset.ne_of_mem_erase hk).symm) And.left⟩
    simp only [s, herase, Finset.sum_insert (show j ∉ S.erase k by simp [S]), mul_add,
      Finset.mul_sum]
    congr 1; · rw [div_mul_div_comm, ← sq]; ring
    · exact Finset.sum_congr rfl fun r _ ↦ by rw [div_mul_div_comm]; ring
  have hsingle : (∑ k ∈ S, (2 : ℂ) / (x j - x k) ^ 2) + (∑ k ∈ S, 4 / (x k - x j) ^ 2) -
      ∑ k ∈ S, 6 / (x k - x j) ^ 2 = 0 := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_eq_zero fun k _ ↦ by
      rw [show (x j - x k) ^ 2 = (x k - x j) ^ 2 by ring]; ring
  have hdouble : (∑ k ∈ S, ∑ r ∈ S.erase k, (2 : ℂ) / ((x j - x k) * (x j - x r))) +
      ∑ k ∈ S, ∑ r ∈ S.erase k, 4 / ((x k - x j) * (x k - x r)) = 0 := by
    simp only [← Finset.sum_add_distrib]
    exact sum_sum_erase_eq_zero_of_antisymm S _ fun k hk r hr hkr ↦ by
      field_simp [sub_ne_zero.mpr (hx.ne (Finset.ne_of_mem_erase hk).symm),
        sub_ne_zero.mpr (hx.ne (Finset.ne_of_mem_erase hr).symm),
        sub_ne_zero.mpr (hx.ne (Finset.ne_of_mem_erase hk)),
        sub_ne_zero.mpr (hx.ne (Finset.ne_of_mem_erase hr)),
        sub_ne_zero.mpr (hx.ne hkr), sub_ne_zero.mpr (hx.ne hkr.symm)]; ring
  rw [hsj_sq, hsk_sum]; linear_combination hsingle + hdouble

private lemma null_vector_u_bracket {m d : ℕ} {x : Fin m → ℂ} {ζ : Fin d → ℂ}
    (hx : Function.Injective x) (hζ : Function.Injective ζ) (hdisj : ∀ j l, x j ≠ ζ l)
    (hstat : SatisfiesStationaryRelation x ζ) (j : Fin m) :
    let S : Finset (Fin m) := Finset.univ.erase j
    let s : Fin m → ℂ := fun a ↦ ∑ k ∈ Finset.univ.erase a, 2 / (x a - x k)
    let u : Fin m → ℂ := fun a ↦ ∑ l : Fin d, 4 / (ζ l - x a)
    (1 / 2 : ℂ) * (u j) ^ 2 + s j * u j + ∑ k ∈ S, (2 / (x k - x j)) * u k = 0 := by
  intro S s u
  have huj_sq : (1 / 2 : ℂ) * (u j) ^ 2 =
      8 * (∑ l : Fin d, (ζ l - x j)⁻¹ * (ζ l - x j)⁻¹) +
        8 * ∑ l : Fin d, ∑ r ∈ Finset.univ.erase l, (ζ l - x j)⁻¹ * (ζ r - x j)⁻¹ := by
    rw [sq, show u j * u j = ∑ l : Fin d, ∑ r : Fin d, (4 / (ζ l - x j)) * (4 / (ζ r - x j)) by
      simpa only [u] using Finset.sum_mul_sum Finset.univ Finset.univ _ _, Finset.mul_sum,
      Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ l), mul_add, Finset.mul_sum,
      Finset.mul_sum]
    congr 1; · ring
    · exact Finset.sum_congr rfl fun r _ ↦ by ring
  have hcross : s j * u j + ∑ k ∈ S, (2 / (x k - x j)) * u k =
      8 * ∑ l : Fin d, ∑ k ∈ S, (ζ l - x j)⁻¹ * (ζ l - x k)⁻¹ := by
    rw [show s j * u j = ∑ k ∈ S, (2 / (x j - x k)) * u j by simp only [s, S, Finset.sum_mul],
      ← Finset.sum_add_distrib, Finset.mul_sum,
      show ∑ l : Fin d, 8 * ∑ k ∈ S, (ζ l - x j)⁻¹ * (ζ l - x k)⁻¹ =
        ∑ k ∈ S, ∑ l : Fin d, 8 * ((ζ l - x j)⁻¹ * (ζ l - x k)⁻¹) by
        simp only [Finset.mul_sum]; exact Finset.sum_comm]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [show (2 / (x k - x j)) * u k = -((2 / (x j - x k)) * u k) by
        rw [show x k - x j = -(x j - x k) by ring, div_neg, neg_mul],
      ← sub_eq_add_neg, ← mul_sub,
      show u j - u k = ∑ l : Fin d, (4 / (ζ l - x j) - 4 / (ζ l - x k)) by
        simp only [u, Finset.sum_sub_distrib], Finset.mul_sum]
    exact Finset.sum_congr rfl fun l _ ↦ by
      field_simp [sub_ne_zero.mpr (hx.ne (Finset.ne_of_mem_erase hk).symm),
        sub_ne_zero.mpr (hdisj j l).symm, sub_ne_zero.mpr (hdisj k l).symm]; ring
  have hmerge : (∑ l : Fin d, (ζ l - x j)⁻¹ * (ζ l - x j)⁻¹) +
      (∑ l : Fin d, ∑ k ∈ S, (ζ l - x j)⁻¹ * (ζ l - x k)⁻¹) =
      ∑ l : Fin d, ∑ r ∈ Finset.univ.erase l, 2 * (ζ l - x j)⁻¹ * (ζ l - ζ r)⁻¹ := by
    rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [← Finset.mul_sum, ← mul_add,
      Finset.add_sum_erase Finset.univ (fun k ↦ (ζ l - x k)⁻¹) (Finset.mem_univ j),
      (satisfiesStationaryRelation_iff x ζ).mp hstat l, Finset.mul_sum]
    exact Finset.sum_congr rfl fun r _ ↦ by ring
  have hvanish : ∑ l : Fin d, ∑ r ∈ Finset.univ.erase l,
      (2 * (ζ l - x j)⁻¹ * (ζ l - ζ r)⁻¹ + (ζ l - x j)⁻¹ * (ζ r - x j)⁻¹) = 0 :=
    sum_sum_erase_eq_zero_of_antisymm Finset.univ _ fun l _ r _ hlr ↦ by
      field_simp [sub_ne_zero.mpr (hdisj j l).symm, sub_ne_zero.mpr (hdisj j r).symm,
        sub_ne_zero.mpr (hζ.ne hlr), sub_ne_zero.mpr (hζ.ne hlr.symm)]; ring
  have hcomb : (∑ l : Fin d, ∑ r ∈ Finset.univ.erase l, 2 * (ζ l - x j)⁻¹ * (ζ l - ζ r)⁻¹) +
      ∑ l : Fin d, ∑ r ∈ Finset.univ.erase l, (ζ l - x j)⁻¹ * (ζ r - x j)⁻¹ = 0 := by
    simpa only [← Finset.sum_add_distrib] using hvanish
  linear_combination huj_sq + hcross + 8 * hmerge + 8 * hcomb

/-- Classical algebraic null vector equations for arbitrary `(m, d)` under injectivity,
disjointness, and `SatisfiesStationaryRelation x ζ`. -/
theorem null_vector_eq {m d : ℕ} {x : Fin m → ℂ} {ζ : Fin d → ℂ}
    (hx : Function.Injective x) (hζ : Function.Injective ζ) (hdisj : ∀ j l, x j ≠ ζ l)
    (hstat : SatisfiesStationaryRelation x ζ) (j : Fin m) :
    (1 / 2 : ℂ) * (interactionTerm x ζ j) ^ 2 +
      ∑ k ∈ Finset.univ.erase j, (2 / (x k - x j)) * interactionTerm x ζ k -
      ∑ k ∈ Finset.univ.erase j, 6 / (x k - x j) ^ 2 = 0 := by
  let S : Finset (Fin m) := Finset.univ.erase j
  let s : Fin m → ℂ := fun a ↦ ∑ k ∈ Finset.univ.erase a, 2 / (x a - x k)
  let u : Fin m → ℂ := fun a ↦ ∑ l : Fin d, 4 / (ζ l - x a)
  rw [show (1 / 2 : ℂ) * (interactionTerm x ζ j) ^ 2 +
      ∑ k ∈ S, (2 / (x k - x j)) * interactionTerm x ζ k - ∑ k ∈ S, 6 / (x k - x j) ^ 2 =
      ((1 / 2 : ℂ) * (u j) ^ 2 + s j * u j + ∑ k ∈ S, (2 / (x k - x j)) * u k) +
      ((1 / 2 : ℂ) * (s j) ^ 2 + ∑ k ∈ S, (2 / (x k - x j)) * s k - ∑ k ∈ S, 6 / (x k - x j) ^ 2)
      by simp only [interactionTerm_def, s, u, mul_add, Finset.sum_add_distrib]; ring,
    null_vector_u_bracket hx hζ hdisj hstat j, null_vector_s_bracket hx j, add_zero]

/-- Real-valued classical null vector equations for real `x : Fin m → ℝ` and conjugation-invariant
`ζ : Fin d → ℂ`. -/
theorem null_vector_eq_re {m d : ℕ} {x : Fin m → ℝ} {ζ : Fin d → ℂ}
    (hx : Function.Injective x) (hζ : Function.Injective ζ) (hconj : IsConjInvariant ζ)
    (hdisj : ∀ j l, (x j : ℂ) ≠ ζ l)
    (hstat : SatisfiesStationaryRelation (Complex.ofReal ∘ x) ζ) (j : Fin m) :
    (1 / 2 : ℝ) * (interactionTerm (Complex.ofReal ∘ x) ζ j).re ^ 2 +
      ∑ k ∈ Finset.univ.erase j,
        (2 / (x k - x j)) * (interactionTerm (Complex.ofReal ∘ x) ζ k).re -
      ∑ k ∈ Finset.univ.erase j, 6 / (x k - x j) ^ 2 = 0 := by
  have hre : ∀ a : Fin m, ((interactionTerm (Complex.ofReal ∘ x) ζ a).re : ℂ) =
      interactionTerm (Complex.ofReal ∘ x) ζ a := fun a ↦
    Complex.ext rfl (by simp [interactionTerm_im_eq_zero x hconj a])
  apply Complex.ofReal_injective
  rw [Complex.ofReal_zero, ← null_vector_eq (Complex.ofReal_injective.comp hx) hζ hdisj hstat j]
  push_cast; simp only [hre, Function.comp_apply]

end NullVectorEquations

section MomentAndWardIdentities

/-- Zeroth moment (translation Ward identity) for any `(m, d)` under
`SatisfiesStationaryRelation x ζ`. -/
theorem sum_interactionTerm_eq_zero {m d : ℕ} {x : Fin m → ℂ} {ζ : Fin d → ℂ}
    (hstat : SatisfiesStationaryRelation x ζ) : ∑ j : Fin m, interactionTerm x ζ j = 0 := by
  simp only [interactionTerm_def, Finset.sum_add_distrib]
  have h1 := sum_sum_erase_eq_zero_of_antisymm (Finset.univ : Finset (Fin m))
    (fun a b ↦ (2 : ℂ) / (x a - x b)) fun a _ b _ _ ↦ by
      rw [show x b - x a = -(x a - x b) by ring, div_neg, add_neg_cancel]
  have h2 : ∑ j : Fin m, ∑ l : Fin d, (4 : ℂ) / (ζ l - x j) = 0 := by
    rw [Finset.sum_comm, show ∑ l : Fin d, ∑ j : Fin m, (4 : ℂ) / (ζ l - x j) =
        8 * ∑ l : Fin d, ∑ r ∈ Finset.univ.erase l, (ζ l - ζ r)⁻¹ by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [show (∑ j : Fin m, (4 : ℂ) / (ζ l - x j)) = 4 * ∑ j : Fin m, (ζ l - x j)⁻¹ by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring,
        (satisfiesStationaryRelation_iff x ζ).mp hstat l, Finset.mul_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun r _ ↦ by ring]
    rw [sum_sum_erase_eq_zero_of_antisymm Finset.univ _ fun l _ r _ _ ↦ by
      rw [show ζ r - ζ l = -(ζ l - ζ r) by ring, inv_neg, add_neg_cancel], mul_zero]
  rw [h1, h2, add_zero]

section GeneralMoments
variable {m d : ℕ} {x : Fin m → ℂ} {ζ : Fin d → ℂ}

private lemma sum_mul_interactionTerm_split (w : Fin m → ℂ) :
    ∑ j : Fin m, w j * interactionTerm x ζ j =
      (2 * ∑ j : Fin m, ∑ k ∈ Finset.univ.erase j, w j / (x j - x k)) +
        ∑ l : Fin d, ∑ j : Fin m, w j * (4 / (ζ l - x j)) := by
  simp only [interactionTerm_def, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
  rw [Finset.sum_comm]; congr 1
  exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring

/-- First moment (dilation identity) for arbitrary `(m, d)`. -/
theorem sum_mul_interactionTerm_eq (hx : Function.Injective x) (hζ : Function.Injective ζ)
    (hdisj : ∀ j l, x j ≠ ζ l) (hstat : SatisfiesStationaryRelation x ζ) :
    ∑ j : Fin m, x j * interactionTerm x ζ j =
      ((m : ℂ) - 2 * (d : ℂ)) ^ 2 - (m : ℂ) - 4 * (d : ℂ) := by
  have hinner : ∀ l : Fin d, ∑ j : Fin m, x j * (4 / (ζ l - x j)) =
      -4 * (m : ℂ) + 8 * ∑ r ∈ Finset.univ.erase l, ζ l / (ζ l - ζ r) := fun l ↦ by
    rw [show ∑ j : Fin m, x j * (4 / (ζ l - x j)) =
        ∑ j : Fin m, ((-4 : ℂ) + 4 * ζ l * (ζ l - x j)⁻¹) from
        Finset.sum_congr rfl fun j _ ↦ by field_simp [sub_ne_zero.mpr (hdisj j l).symm]; ring,
      Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      ← Finset.mul_sum, (satisfiesStationaryRelation_iff x ζ).mp hstat l, Finset.mul_sum,
      Finset.mul_sum]
    congr 1; · ring
    · exact Finset.sum_congr rfl fun r _ ↦ by ring
  rw [sum_mul_interactionTerm_split x, sum_sum_erase_div_sub hx]
  simp only [hinner, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, ← Finset.mul_sum, sum_sum_erase_div_sub hζ]; ring

/-- Second moment (special conformal identity) for arbitrary `(m, d)`. -/
theorem sum_sq_mul_interactionTerm_eq (hx : Function.Injective x) (hζ : Function.Injective ζ)
    (hdisj : ∀ j l, x j ≠ ζ l) (hstat : SatisfiesStationaryRelation x ζ) :
    ∑ j : Fin m, (x j) ^ 2 * interactionTerm x ζ j =
      (2 * (m : ℂ) - 4 * (d : ℂ) - 2) * ∑ j : Fin m, x j +
        4 * (2 * (d : ℂ) - (m : ℂ) - 2) * ∑ k : Fin d, ζ k := by
  have hinner : ∀ l : Fin d, ∑ j : Fin m, (x j) ^ 2 * (4 / (ζ l - x j)) =
      -4 * ∑ j : Fin m, x j - 4 * (m : ℂ) * ζ l +
        8 * ∑ r ∈ Finset.univ.erase l, (ζ l) ^ 2 / (ζ l - ζ r) := fun l ↦ by
    rw [show ∑ j : Fin m, (x j) ^ 2 * (4 / (ζ l - x j)) =
        ∑ j : Fin m, (-4 * x j - 4 * ζ l + 4 * (ζ l) ^ 2 * (ζ l - x j)⁻¹) from
        Finset.sum_congr rfl fun j _ ↦ by field_simp [sub_ne_zero.mpr (hdisj j l).symm]; ring,
      Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum,
      (satisfiesStationaryRelation_iff x ζ).mp hstat l,
      show (m : ℂ) * (4 * ζ l) = 4 * (m : ℂ) * ζ l by ring,
      show 4 * (ζ l) ^ 2 * ∑ r ∈ Finset.univ.erase l, 2 * (ζ l - ζ r)⁻¹ =
        8 * ∑ r ∈ Finset.univ.erase l, (ζ l) ^ 2 / (ζ l - ζ r) by
        simp only [Finset.mul_sum]; exact Finset.sum_congr rfl fun r _ ↦ by ring]
  rw [sum_mul_interactionTerm_split (fun j ↦ (x j) ^ 2), sum_sum_erase_sq_div_sub hx]
  simp only [hinner, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum,
    sum_sum_erase_sq_div_sub hζ]; ring

end GeneralMoments

section EvenAndWard
variable {n d : ℕ} {x : Fin (2 * n) → ℂ}

/-- First moment specialization to `m = 2 * n`. -/
theorem sum_mul_interactionTerm_even_eq {ζ : Fin d → ℂ} (hx : Function.Injective x)
    (hζ : Function.Injective ζ) (hdisj : ∀ j l, x j ≠ ζ l)
    (hstat : SatisfiesStationaryRelation x ζ) :
    ∑ j : Fin (2 * n), x j * interactionTerm x ζ j =
      -6 * (n : ℂ) + 4 * ((d : ℂ) - n) * ((d : ℂ) - n - 1) := by
  rw [sum_mul_interactionTerm_eq hx hζ hdisj hstat]; push_cast; ring

/-- For `m = 2 * n`, `∑ j, x j * U_j = -6 * n` holds if and only if `d = n ∨ d = n + 1`. -/
theorem sum_mul_interactionTerm_even_eq_neg_six_iff {ζ : Fin d → ℂ} (hx : Function.Injective x)
    (hζ : Function.Injective ζ) (hdisj : ∀ j l, x j ≠ ζ l)
    (hstat : SatisfiesStationaryRelation x ζ) :
    ∑ j : Fin (2 * n), x j * interactionTerm x ζ j = -6 * (n : ℂ) ↔ d = n ∨ d = n + 1 := by
  rw [sum_mul_interactionTerm_even_eq hx hζ hdisj hstat, add_eq_left, mul_eq_zero, mul_eq_zero]
  simp only [show (4 : ℂ) ≠ 0 by norm_num, false_or, sub_eq_zero]
  exact ⟨fun h ↦ h.elim (fun h ↦ Or.inl (Nat.cast_injective h))
      (fun h ↦ Or.inr (Nat.cast_injective (by push_cast; linear_combination h))),
    fun h ↦ h.elim (fun h ↦ Or.inl (by rw [h])) (fun h ↦ Or.inr (by rw [h]; push_cast; ring))⟩

/-- Special conformal Ward identity for `m = 2 * n` and `d = n`. -/
theorem sum_sq_mul_interactionTerm_eq_neg_six {ζ : Fin n → ℂ} (hx : Function.Injective x)
    (hζ : Function.Injective ζ) (hdisj : ∀ j l, x j ≠ ζ l)
    (hstat : SatisfiesStationaryRelation x ζ) :
    ∑ j : Fin (2 * n), (x j) ^ 2 * interactionTerm x ζ j = -6 * ∑ j : Fin (2 * n), x j := by
  have hcent := (satisfiesCentroidRelation_iff x ζ).mp (centroid_of_stationary x ζ hζ hdisj hstat)
  rw [sum_sq_mul_interactionTerm_eq hx hζ hdisj hstat]; push_cast; linear_combination -4 * hcent

/-- Bundled conformal Ward identities (translation, dilation, and special conformal) for
`m = 2 * n` and `d = n`. -/
theorem conformal_ward_identities {ζ : Fin n → ℂ} (hx : Function.Injective x)
    (hζ : Function.Injective ζ) (hdisj : ∀ j l, x j ≠ ζ l)
    (hstat : SatisfiesStationaryRelation x ζ) :
    (∑ j : Fin (2 * n), interactionTerm x ζ j = 0) ∧
      (∑ j : Fin (2 * n), x j * interactionTerm x ζ j = -6 * (n : ℂ)) ∧
      (∑ j : Fin (2 * n), (x j) ^ 2 * interactionTerm x ζ j = -6 * ∑ j : Fin (2 * n), x j) :=
  ⟨sum_interactionTerm_eq_zero hstat,
    (sum_mul_interactionTerm_even_eq_neg_six_iff hx hζ hdisj hstat).mpr (Or.inl rfl),
    sum_sq_mul_interactionTerm_eq_neg_six hx hζ hdisj hstat⟩

end EvenAndWard
end MomentAndWardIdentities

section ClassicalPartitionFunction

/-- The classical partition function
`(∏_{j < k} (x j - x k)^2) * (∏_{l < r} (ζ l - ζ r)^8) * (∏_{j, l} (x j - ζ l)^(-4))`. -/
noncomputable def classicalPartitionFn {m d : ℕ} (x : Fin m → ℂ) (ζ : Fin d → ℂ) : ℂ :=
  (∏ p ∈ Finset.univ.filter (fun p : Fin m × Fin m ↦ p.1 < p.2), (x p.1 - x p.2) ^ 2) *
    (∏ p ∈ Finset.univ.filter (fun p : Fin d × Fin d ↦ p.1 < p.2), (ζ p.1 - ζ p.2) ^ 8) *
    (∏ j : Fin m, ∏ l : Fin d, (x j - ζ l) ^ (-4 : ℤ))

theorem classicalPartitionFn_def {m d : ℕ} (x : Fin m → ℂ) (ζ : Fin d → ℂ) :
    classicalPartitionFn x ζ =
      (∏ p ∈ Finset.univ.filter (fun p : Fin m × Fin m ↦ p.1 < p.2), (x p.1 - x p.2) ^ 2) *
        (∏ p ∈ Finset.univ.filter (fun p : Fin d × Fin d ↦ p.1 < p.2), (ζ p.1 - ζ p.2) ^ 8) *
        (∏ j : Fin m, ∏ l : Fin d, (x j - ζ l) ^ (-4 : ℤ)) := rfl

private lemma prod_real_sub_sq_eq_ofReal {m : ℕ} (x : Fin m → ℝ) :
    (∏ p ∈ Finset.univ.filter (fun p : Fin m × Fin m ↦ p.1 < p.2),
        ((Complex.ofReal ∘ x) p.1 - (Complex.ofReal ∘ x) p.2) ^ 2) =
      ((∏ p ∈ Finset.univ.filter (fun p : Fin m × Fin m ↦ p.1 < p.2),
        (x p.1 - x p.2) ^ 2 : ℝ) : ℂ) := by
  push_cast; rfl

/-- Reality of `classicalPartitionFn` for real `x` and injective conjugation-invariant `ζ`
disjoint from `x`. -/
theorem classicalPartitionFn_im_eq_zero {m d : ℕ} {x : Fin m → ℝ} {ζ : Fin d → ℂ}
    (hζ : Function.Injective ζ) (hconj : IsConjInvariant ζ) (hdisj : ∀ j l, (x j : ℂ) ≠ ζ l) :
    (classicalPartitionFn (Complex.ofReal ∘ x) ζ).im = 0 := by
  rw [classicalPartitionFn_def, prod_real_sub_sq_eq_ofReal]
  simp only [Function.comp_apply, Complex.mul_im, Complex.ofReal_im,
    prod_sub_pow_eight_im_eq_zero hζ hconj, prod_real_sub_pow_neg_four_im_eq_zero x hconj hdisj,
    mul_zero, zero_mul, add_zero]

/-- Strict positivity of `(classicalPartitionFn (Complex.ofReal ∘ x) ζ).re` for injective real `x`
and injective conjugation-invariant `ζ` disjoint from `x`. -/
theorem classicalPartitionFn_re_pos {m d : ℕ} {x : Fin m → ℝ} {ζ : Fin d → ℂ}
    (hx : Function.Injective x) (hζ : Function.Injective ζ) (hconj : IsConjInvariant ζ)
    (hdisj : ∀ j l, (x j : ℂ) ≠ ζ l) :
    0 < (classicalPartitionFn (Complex.ofReal ∘ x) ζ).re := by
  rw [classicalPartitionFn_def, prod_real_sub_sq_eq_ofReal]
  have h1_re : 0 < (∏ p ∈ Finset.univ.filter (fun p : Fin m × Fin m ↦ p.1 < p.2),
      (x p.1 - x p.2) ^ 2 : ℝ) := Finset.prod_pos fun p hp ↦
    sq_pos_of_ne_zero (sub_ne_zero.mpr (hx.ne (Finset.mem_filter.mp hp).2.ne))
  simp only [Function.comp_apply, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, prod_sub_pow_eight_im_eq_zero hζ hconj,
    prod_real_sub_pow_neg_four_im_eq_zero x hconj hdisj, mul_zero, zero_mul, sub_zero, add_zero]
  exact mul_pos (mul_pos h1_re (prod_sub_pow_eight_re_pos hζ hconj))
    (prod_real_sub_pow_neg_four_re_pos x hconj hdisj)

private lemma hasDerivAt_finset_prod_log {ι : Type*} (s : Finset ι)
    {f : ι → ℝ → ℂ} {f' : ι → ℂ} {t₀ : ℝ}
    (hf : ∀ i ∈ s, HasDerivAt (f i) (f' i) t₀) (hf0 : ∀ i ∈ s, f i t₀ ≠ 0) :
    HasDerivAt (fun t ↦ ∏ i ∈ s, f i t) ((∏ i ∈ s, f i t₀) * ∑ i ∈ s, f' i / f i t₀) t₀ := by
  classical
  induction s using Finset.induction with
  | empty => simpa using hasDerivAt_const t₀ (1 : ℂ)
  | @insert a s ha ih =>
    have hmul : HasDerivAt (fun t ↦ ∏ i ∈ insert a s, f i t)
        (f' a * ∏ i ∈ s, f i t₀ + f a t₀ * ((∏ i ∈ s, f i t₀) * ∑ i ∈ s, f' i / f i t₀)) t₀ :=
      ((hf a (Finset.mem_insert_self a s)).fun_mul
        (ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
          (fun i hi ↦ hf0 i (Finset.mem_insert_of_mem hi)))).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun t ↦ Finset.prod_insert ha)
    refine hmul.congr_deriv ?_
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    field_simp [hf0 a (Finset.mem_insert_self a s)]

private lemma hasDerivAt_finset_prod_pow_log {ι : Type*} (s : Finset ι) (n : ℕ)
    {g : ι → ℝ → ℂ} {g' : ι → ℂ} {t₀ : ℝ}
    (hg : ∀ i ∈ s, HasDerivAt (g i) (g' i) t₀) (hg0 : ∀ i ∈ s, g i t₀ ≠ 0) :
    HasDerivAt (fun t ↦ ∏ i ∈ s, (g i t) ^ n)
      ((∏ i ∈ s, (g i t₀) ^ n) * ((n : ℂ) * ∑ i ∈ s, g' i / g i t₀)) t₀ := by
  have h1 := hasDerivAt_finset_prod_log s (t₀ := t₀) (f := fun i t ↦ (g i t) ^ n)
    (f' := fun i ↦ (g i t₀) ^ n * ((n : ℂ) * g' i / g i t₀))
    (fun i hi ↦ ((hg i hi).pow n).congr_deriv <| by
      cases n with
      | zero => simp
      | succ k => simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, pow_succ]
                  field_simp [hg0 i hi])
    (fun i hi ↦ pow_ne_zero n (hg0 i hi))
  refine h1.congr_deriv ?_; congr 1; rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun i hi ↦ by
    rw [mul_div_cancel_left₀ _ (pow_ne_zero n (hg0 i hi)), mul_div_assoc]

private lemma hasDerivAt_finset_prod_zpow_neg_log {ι : Type*} (s : Finset ι) (n : ℕ)
    {g : ι → ℝ → ℂ} {g' : ι → ℂ} {t₀ : ℝ}
    (hg : ∀ i ∈ s, HasDerivAt (g i) (g' i) t₀) (hg0 : ∀ i ∈ s, g i t₀ ≠ 0) :
    HasDerivAt (fun t ↦ ∏ i ∈ s, (g i t) ^ (-(n : ℤ)))
      ((∏ i ∈ s, (g i t₀) ^ (-(n : ℤ))) * ((-(n : ℂ)) * ∑ i ∈ s, g' i / g i t₀)) t₀ := by
  have hp0 : ∏ i ∈ s, (g i t₀) ^ n ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i hi ↦ pow_ne_zero n (hg0 i hi)
  refine (((hasDerivAt_finset_prod_pow_log s n hg hg0).inv hp0).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun t ↦ by
      simp [zpow_neg, Finset.prod_inv_distrib])).congr_deriv ?_
  rw [show ∏ i ∈ s, (g i t₀) ^ (-(n : ℤ)) = (∏ i ∈ s, (g i t₀) ^ n)⁻¹ by
    simp [zpow_neg, Finset.prod_inv_distrib]]; field_simp [hp0]

private lemma hasDerivAt_ofReal_update {m : ℕ} (x : Fin m → ℝ) (j i : Fin m) :
    HasDerivAt (fun t : ℝ ↦ ((Function.update x j t i : ℝ) : ℂ))
      (if i = j then (1 : ℂ) else 0) (x j) := by
  by_cases hij : i = j
  · subst hij; simpa using (hasDerivAt_id (x i)).ofReal_comp
  · simpa [Function.update_of_ne hij, hij] using hasDerivAt_const (x j) ((x i : ℂ))

/-- Coordinatewise derivative of `classicalPartitionFn` along a differentiable pole curve `ζ`
stationary at `x j`: equals `classicalPartitionFn * interactionTerm ... j`. -/
theorem hasDerivAt_classicalPartitionFn_update {m d : ℕ} {x : Fin m → ℝ}
    (hx : Function.Injective x) (j : Fin m) {ζ : ℝ → Fin d → ℂ} {ζ' : Fin d → ℂ}
    (hζ : Function.Injective (ζ (x j))) (hdisj : ∀ i l, (x i : ℂ) ≠ ζ (x j) l)
    (hstat : SatisfiesStationaryRelation (Complex.ofReal ∘ x) (ζ (x j)))
    (hζ_deriv : ∀ l : Fin d, HasDerivAt (fun t : ℝ ↦ ζ t l) (ζ' l) (x j)) :
    HasDerivAt (fun t : ℝ ↦ classicalPartitionFn (Complex.ofReal ∘ Function.update x j t) (ζ t))
      (classicalPartitionFn (Complex.ofReal ∘ x) (ζ (x j)) *
        interactionTerm (Complex.ofReal ∘ x) (ζ (x j)) j) (x j) := by
  let Sm := Finset.univ.filter (fun p : Fin m × Fin m ↦ p.1 < p.2)
  let Sd := Finset.univ.filter (fun p : Fin d × Fin d ↦ p.1 < p.2)
  let δ : Fin m → ℂ := fun i ↦ if i = j then 1 else 0
  let ζ₀ : Fin d → ℂ := ζ (x j)
  have hA := hasDerivAt_finset_prod_pow_log Sm 2 (t₀ := x j)
    (g := fun p t ↦ (Function.update x j t p.1 : ℂ) - Function.update x j t p.2)
    (g' := fun p ↦ δ p.1 - δ p.2)
    (fun p _ ↦ (hasDerivAt_ofReal_update x j p.1).sub (hasDerivAt_ofReal_update x j p.2))
    (fun p hp ↦ by
      simpa only [Function.update_eq_self] using
        sub_ne_zero.mpr (Complex.ofReal_injective.ne (hx.ne (Finset.mem_filter.mp hp).2.ne)))
  have hB := hasDerivAt_finset_prod_pow_log Sd 8 (t₀ := x j)
    (g := fun p t ↦ ζ t p.1 - ζ t p.2) (g' := fun p ↦ ζ' p.1 - ζ' p.2)
    (fun p _ ↦ (hζ_deriv p.1).sub (hζ_deriv p.2))
    (fun p hp ↦ sub_ne_zero.mpr (hζ.ne (Finset.mem_filter.mp hp).2.ne))
  have hC := hasDerivAt_finset_prod_zpow_neg_log Finset.univ 4 (t₀ := x j)
    (g := fun p : Fin m × Fin d ↦ fun t ↦ (Function.update x j t p.1 : ℂ) - ζ t p.2)
    (g' := fun p ↦ δ p.1 - ζ' p.2)
    (fun p _ ↦ (hasDerivAt_ofReal_update x j p.1).sub (hζ_deriv p.2))
    (fun p _ ↦ by simpa only [Function.update_eq_self] using sub_ne_zero.mpr (hdisj p.1 p.2))
  have hLA : (2 : ℂ) * ∑ p ∈ Sm, (δ p.1 - δ p.2) / ((x p.1 : ℂ) - (x p.2 : ℂ)) =
      ∑ k ∈ Finset.univ.erase j, (2 : ℂ) / ((x j : ℂ) - (x k : ℂ)) := by
    rw [show (∑ p ∈ Sm, (δ p.1 - δ p.2) / ((x p.1 : ℂ) - (x p.2 : ℂ))) =
        ∑ i : Fin m, ∑ k ∈ Finset.univ.erase i, δ i / ((x i : ℂ) - (x k : ℂ)) from
        sum_lt_sub_div_sub (Complex.ofReal ∘ x) δ,
      Finset.sum_eq_single j (fun a _ haj ↦ by simp [δ, haj]) (by simp), Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by simp [δ]; ring
  have hLB : (8 : ℂ) * ∑ p ∈ Sd, (ζ' p.1 - ζ' p.2) / (ζ₀ p.1 - ζ₀ p.2) =
      ∑ l : Fin d, 4 * ζ' l * ∑ r ∈ Finset.univ.erase l, 2 * (ζ₀ l - ζ₀ r)⁻¹ := by
    rw [sum_lt_sub_div_sub ζ₀ ζ', Finset.mul_sum]
    exact Finset.sum_congr rfl fun l _ ↦ by
      rw [Finset.mul_sum, Finset.mul_sum]; exact Finset.sum_congr rfl fun r _ ↦ by ring
  have hLC : (-4 : ℂ) * ∑ p : Fin m × Fin d, (δ p.1 - ζ' p.2) / ((x p.1 : ℂ) - ζ₀ p.2) =
      (∑ l : Fin d, (4 : ℂ) / (ζ₀ l - (x j : ℂ))) -
        ∑ l : Fin d, 4 * ζ' l * ∑ r ∈ Finset.univ.erase l, 2 * (ζ₀ l - ζ₀ r)⁻¹ := by
    rw [Fintype.sum_prod_type, Finset.mul_sum,
      show ∑ i : Fin m, (-4 : ℂ) * ∑ l : Fin d, (δ i - ζ' l) / ((x i : ℂ) - ζ₀ l) =
        (∑ i : Fin m, ∑ l : Fin d, (-4 : ℂ) * δ i / ((x i : ℂ) - ζ₀ l)) -
          ∑ i : Fin m, ∑ l : Fin d, 4 * ζ' l * (ζ₀ l - (x i : ℂ))⁻¹ by
      simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun l _ ↦ by
        rw [show ζ₀ l - (x i : ℂ) = -((x i : ℂ) - ζ₀ l) by ring, inv_neg]; ring]
    congr 1
    · rw [Finset.sum_eq_single j (fun i _ hij ↦ by simp [δ, hij]) (by simp)]
      exact Finset.sum_congr rfl fun l _ ↦ by
        simp only [δ, ↓reduceIte, mul_one]
        rw [show (x j : ℂ) - ζ₀ l = -(ζ₀ l - (x j : ℂ)) by ring, div_neg]; ring
    · rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun l _ ↦ by
        rw [← Finset.mul_sum,
          ← (satisfiesStationaryRelation_iff (Complex.ofReal ∘ x) ζ₀).mp hstat l]; rfl
  refine (((hA.fun_mul hB).fun_mul hC).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun t ↦ ?_)).congr_deriv ?_
  · simp only [classicalPartitionFn_def, Sm, Sd, Function.comp_apply, Fintype.prod_prod_type]; rfl
  · simp only [classicalPartitionFn_def, Sm, Sd, Function.update_eq_self, Nat.cast_ofNat,
      Function.comp_apply, Fintype.prod_prod_type]
    change _ = _ * interactionTerm (Complex.ofReal ∘ x) ζ₀ j
    rw [show (2 : ℂ) * ∑ p ∈ Sm, (δ p.1 - δ p.2) / ((x p.1 : ℂ) - (x p.2 : ℂ)) = _ from hLA,
      show (8 : ℂ) * ∑ p ∈ Sd, (ζ' p.1 - ζ' p.2) / (ζ₀ p.1 - ζ₀ p.2) = _ from hLB,
      show (-4 : ℂ) * ∑ p : Fin m × Fin d, (δ p.1 - ζ' p.2) / ((x p.1 : ℂ) - ζ₀ p.2) = _ from hLC,
      interactionTerm_def]
    simp only [Function.comp_apply]; ring

/-- Logarithmic derivative of `(classicalPartitionFn ...).re` along a differentiable pole curve `ζ`
conjugation-invariant and stationary at `x j` (strictly positive at `x j` by
`classicalPartitionFn_re_pos`). -/
theorem hasDerivAt_log_classicalPartitionFn_update {m d : ℕ} {x : Fin m → ℝ}
    (hx : Function.Injective x) (j : Fin m) {ζ : ℝ → Fin d → ℂ} {ζ' : Fin d → ℂ}
    (hζ : Function.Injective (ζ (x j))) (hconj : IsConjInvariant (ζ (x j)))
    (hdisj : ∀ i l, (x i : ℂ) ≠ ζ (x j) l)
    (hstat : SatisfiesStationaryRelation (Complex.ofReal ∘ x) (ζ (x j)))
    (hζ_deriv : ∀ l : Fin d, HasDerivAt (fun t : ℝ ↦ ζ t l) (ζ' l) (x j)) :
    HasDerivAt
      (fun t : ℝ ↦
        Real.log (classicalPartitionFn (Complex.ofReal ∘ Function.update x j t) (ζ t)).re)
      (interactionTerm (Complex.ofReal ∘ x) (ζ (x j)) j).re (x j) := by
  have hre := Complex.reCLM.hasFDerivAt.comp_hasDerivAt (x j)
    (hasDerivAt_classicalPartitionFn_update hx j hζ hdisj hstat hζ_deriv)
  have hpos := classicalPartitionFn_re_pos hx hζ hconj hdisj
  refine (hre.log (by simpa [Function.update_eq_self] using hpos.ne')).congr_deriv ?_
  simp only [Function.comp_apply, Function.update_eq_self, Complex.reCLM_apply, Complex.mul_re,
    classicalPartitionFn_im_eq_zero hζ hconj hdisj, interactionTerm_im_eq_zero x hconj j,
    mul_zero, sub_zero]
  exact mul_div_cancel_left₀ _ hpos.ne'

private lemma hasDerivAt_update_self {m : ℕ} (x : Fin m → ℝ) (j : Fin m) :
    HasDerivAt (Function.update x j) (Pi.single j (1 : ℝ)) (x j) := by
  have hpi : ContinuousLinearMap.toSpanSingleton ℝ (Pi.single j (1 : ℝ)) =
      ContinuousLinearMap.pi fun i ↦ ContinuousLinearMap.toSpanSingleton ℝ
        (Pi.single (M := fun _ : Fin m ↦ ℝ) j (1 : ℝ) i) := by ext i; simp
  rw [hasDerivAt_iff_hasFDerivAt, hpi, hasFDerivAt_pi]; intro i
  by_cases hij : i = j
  · subst hij; convert (hasDerivAt_id (x i)).hasFDerivAt using 1 <;> (ext; simp)
  · convert (hasDerivAt_const (x j) (x i)).hasFDerivAt using 1
    · ext t; simp [Function.update_of_ne hij]
    · ext; simp [hij]

private lemma differentiableAt_finset_prod {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (s : Finset ι) {f : ι → E → ℂ} {x : E} (hf : ∀ i ∈ s, DifferentiableAt ℝ (f i) x) :
    DifferentiableAt ℝ (fun y ↦ ∏ i ∈ s, f i y) x := by
  classical
  induction s using Finset.induction with
  | empty => simp [differentiableAt_const]
  | @insert a s ha ih =>
    exact ((hf a (Finset.mem_insert_self a s)).fun_mul
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun y ↦ Finset.prod_insert ha)

section PartitionGradient
variable {m d : ℕ} {x : Fin m → ℝ} {ζ : (Fin m → ℝ) → (Fin d → ℂ)}

/-- Partial logarithmic derivative of `Real.log (classicalPartitionFn ...).re` for a multivariate
map `ζ : (Fin m → ℝ) → (Fin d → ℂ)` differentiable at `x`. -/
theorem hasDerivAt_log_classicalPartitionFn_of_differentiableAt (hx : Function.Injective x)
    (hζ_diff : DifferentiableAt ℝ ζ x) (hζ : Function.Injective (ζ x))
    (hconj : IsConjInvariant (ζ x)) (hdisj : ∀ i l, (x i : ℂ) ≠ ζ x l)
    (hstat : SatisfiesStationaryRelation (Complex.ofReal ∘ x) (ζ x)) (j : Fin m) :
    HasDerivAt (fun t : ℝ ↦ Real.log (classicalPartitionFn (Complex.ofReal ∘ Function.update x j t)
        (ζ (Function.update x j t))).re)
      (interactionTerm (Complex.ofReal ∘ x) (ζ x) j).re (x j) := by
  have hcomp := (show HasFDerivAt ζ (fderiv ℝ ζ x) (Function.update x j (x j)) by
    simpa [Function.update_eq_self] using hζ_diff.hasFDerivAt).comp_hasDerivAt (x j)
    (hasDerivAt_update_self x j)
  simpa [Function.update_eq_self] using hasDerivAt_log_classicalPartitionFn_update hx j
    (by simpa [Function.update_eq_self] using hζ) (by simpa [Function.update_eq_self] using hconj)
    (by simpa [Function.update_eq_self] using hdisj)
    (by simpa [Function.update_eq_self] using hstat) fun l ↦
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℂ) l).hasFDerivAt.comp_hasDerivAt
        (x j) hcomp

/-- Explicit `deriv` formula for the `j`-th partial logarithmic derivative of `classicalPartitionFn`
at a stationary configuration `x`. -/
theorem deriv_log_classicalPartitionFn_of_differentiableAt (hx : Function.Injective x)
    (hζ_diff : DifferentiableAt ℝ ζ x) (hζ : Function.Injective (ζ x))
    (hconj : IsConjInvariant (ζ x)) (hdisj : ∀ i l, (x i : ℂ) ≠ ζ x l)
    (hstat : SatisfiesStationaryRelation (Complex.ofReal ∘ x) (ζ x)) (j : Fin m) :
    deriv (fun t : ℝ ↦ Real.log (classicalPartitionFn (Complex.ofReal ∘ Function.update x j t)
        (ζ (Function.update x j t))).re) (x j) =
      (interactionTerm (Complex.ofReal ∘ x) (ζ x) j).re :=
  (hasDerivAt_log_classicalPartitionFn_of_differentiableAt hx hζ_diff hζ hconj hdisj hstat j).deriv

/-- Full multivariate Fréchet derivative (gradient) of `Real.log (classicalPartitionFn ...).re` at
a stationary configuration `x`. -/
theorem hasFDerivAt_log_classicalPartitionFn (hx : Function.Injective x)
    (hζ_diff : DifferentiableAt ℝ ζ x) (hζ : Function.Injective (ζ x))
    (hconj : IsConjInvariant (ζ x)) (hdisj : ∀ i l, (x i : ℂ) ≠ ζ x l)
    (hstat : SatisfiesStationaryRelation (Complex.ofReal ∘ x) (ζ x)) :
    HasFDerivAt
      (fun y : Fin m → ℝ ↦ Real.log (classicalPartitionFn (Complex.ofReal ∘ y) (ζ y)).re)
      (∑ j : Fin m, (interactionTerm (Complex.ofReal ∘ x) (ζ x) j).re •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m ↦ ℝ) j) x := by
  let f : (Fin m → ℝ) → ℝ := fun y ↦ Real.log (classicalPartitionFn (Complex.ofReal ∘ y) (ζ y)).re
  have hZ_diff : DifferentiableAt ℝ
      (fun y : Fin m → ℝ ↦ classicalPartitionFn (Complex.ofReal ∘ y) (ζ y)) x := by
    have hcoord : ∀ i : Fin m, DifferentiableAt ℝ (fun y : Fin m → ℝ ↦ (y i : ℂ)) x := fun i ↦
      Complex.ofRealCLM.differentiableAt.comp x (differentiableAt_pi.mp differentiableAt_id i)
    have hζc := fun l : Fin d ↦ differentiableAt_pi.mp hζ_diff l
    have hA := differentiableAt_finset_prod (Finset.univ.filter fun p : Fin m × Fin m ↦ p.1 < p.2)
      (x := x) fun p _ ↦ ((hcoord p.1).sub (hcoord p.2)).pow 2
    have hB := differentiableAt_finset_prod (Finset.univ.filter fun p : Fin d × Fin d ↦ p.1 < p.2)
      (x := x) fun p _ ↦ ((hζc p.1).sub (hζc p.2)).pow 8
    have hC := (differentiableAt_finset_prod Finset.univ (x := x) fun i : Fin m ↦ fun _ ↦
      differentiableAt_finset_prod Finset.univ (x := x) fun l : Fin d ↦ fun _ ↦
        ((hcoord i).sub (hζc l)).pow 4).inv
      (Finset.prod_ne_zero_iff.mpr fun i _ ↦ Finset.prod_ne_zero_iff.mpr fun l _ ↦
        pow_ne_zero 4 (sub_ne_zero.mpr (hdisj i l)))
    exact ((hA.fun_mul hB).fun_mul hC).congr_of_eventuallyEq (Filter.Eventually.of_forall fun y ↦ by
      simp [classicalPartitionFn_def, zpow_neg, Finset.prod_inv_distrib])
  have hf_diff : DifferentiableAt ℝ f x :=
    (Complex.reCLM.differentiableAt.comp x hZ_diff).log
      (classicalPartitionFn_re_pos hx hζ hconj hdisj).ne'
  have hsingle : ∀ j : Fin m, fderiv ℝ f x (Pi.single j (1 : ℝ)) =
      (interactionTerm (Complex.ofReal ∘ x) (ζ x) j).re := fun j ↦
    ((show HasFDerivAt f (fderiv ℝ f x) (Function.update x j (x j)) by
      simpa [Function.update_eq_self] using hf_diff.hasFDerivAt).comp_hasDerivAt (x j)
      (hasDerivAt_update_self x j)).unique
      (hasDerivAt_log_classicalPartitionFn_of_differentiableAt hx hζ_diff hζ hconj hdisj hstat j)
  have heq : fderiv ℝ f x = ∑ j : Fin m, (interactionTerm (Complex.ofReal ∘ x) (ζ x) j).re •
      ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m ↦ ℝ) j := by
    ext v
    conv_lhs => rw [show v = ∑ j : Fin m, v j • Pi.single j (1 : ℝ) by
      ext i; simp [Finset.sum_apply, Pi.single_apply]]
    simp only [map_sum, map_smul, smul_eq_mul, hsingle, FunLike.coe_sum, Finset.sum_apply,
      FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.proj_apply]
    exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
  rw [← heq]; exact hf_diff.hasFDerivAt

end PartitionGradient
end ClassicalPartitionFunction

section Witnesses

/-- Joukowsky positive witness (`m = 2, d = 1`, `x = ![-1, 1]`, `ζ = ![0]`): `U_0 = 3`. -/
theorem witness_interactionTerm_joukowsky_zero :
    interactionTerm ![(-1 : ℂ), 1] ![(0 : ℂ)] 0 = 3 := by
  simp only [interactionTerm_def, Fin.sum_univ_one]
  rw [show (Finset.univ : Finset (Fin 2)).erase 0 = {1} by decide]; simp; norm_num

/-- Joukowsky positive witness (`m = 2, d = 1`, `x = ![-1, 1]`, `ζ = ![0]`): `U_1 = -3`. -/
theorem witness_interactionTerm_joukowsky_one :
    interactionTerm ![(-1 : ℂ), 1] ![(0 : ℂ)] 1 = -3 := by
  simp only [interactionTerm_def, Fin.sum_univ_one]
  rw [show (Finset.univ : Finset (Fin 2)).erase 1 = {0} by decide]; simp; norm_num

/-- Joukowsky positive witness (`m = 2, d = 1`, `x = ![-1, 1]`, `ζ = ![0]`): `Z = 4`. -/
theorem witness_classicalPartitionFn_joukowsky :
    classicalPartitionFn ![(-1 : ℂ), 1] ![(0 : ℂ)] = 4 := by
  rw [classicalPartitionFn_def,
    show Finset.univ.filter (fun p : Fin 2 × Fin 2 ↦ p.1 < p.2) = {(0, 1)} by decide,
    show Finset.univ.filter (fun p : Fin 1 × Fin 1 ↦ p.1 < p.2) = ∅ by decide]
  simp [Fin.prod_univ_two]; norm_num

/-- Zero-pole sharpness witness (`m = 2, d = 0`, `x = ![-1, 1]`, `ζ = Fin.elim0`): `U_0 = -1`. -/
theorem witness_interactionTerm_zeroPole_zero :
    interactionTerm ![(-1 : ℂ), 1] (Fin.elim0 : Fin 0 → ℂ) 0 = -1 := by
  simp [interactionTerm_def, show (Finset.univ : Finset (Fin 2)).erase 0 = {1} by decide]; norm_num

/-- Zero-pole sharpness witness (`m = 2, d = 0`, `x = ![-1, 1]`, `ζ = Fin.elim0`): `U_1 = 1`. -/
theorem witness_interactionTerm_zeroPole_one :
    interactionTerm ![(-1 : ℂ), 1] (Fin.elim0 : Fin 0 → ℂ) 1 = 1 := by
  simp [interactionTerm_def, show (Finset.univ : Finset (Fin 2)).erase 1 = {0} by decide]; norm_num

/-- Zero-pole sharpness witness (`m = 2, d = 0`): satisfies the classical null vector equations. -/
theorem witness_null_vector_zeroPole (j : Fin 2) :
    (1 / 2 : ℂ) * (interactionTerm ![(-1 : ℂ), 1] (Fin.elim0 : Fin 0 → ℂ) j) ^ 2 +
      ∑ k ∈ Finset.univ.erase j, (2 / (![(-1 : ℂ), 1] k - ![(-1 : ℂ), 1] j)) *
        interactionTerm ![(-1 : ℂ), 1] (Fin.elim0 : Fin 0 → ℂ) k -
      ∑ k ∈ Finset.univ.erase j, 6 / (![(-1 : ℂ), 1] k - ![(-1 : ℂ), 1] j) ^ 2 = 0 :=
  null_vector_eq
    (fun a b hab ↦ by fin_cases a <;> fin_cases b <;> simp_all <;> norm_num at hab)
    (fun a ↦ Fin.elim0 a) (fun _ l ↦ Fin.elim0 l)
    ((satisfiesStationaryRelation_iff _ _).mpr fun k ↦ Fin.elim0 k) j

/-- Zero-pole sharpness witness (`m = 2, d = 0`): linear moment equals `2 ≠ -6`, showing sharpness
of `d = n ∨ d = n + 1` in `sum_mul_interactionTerm_even_eq_neg_six_iff`. -/
theorem witness_linear_moment_zeroPole :
    (∑ j : Fin 2, ![(-1 : ℂ), 1] j * interactionTerm ![(-1 : ℂ), 1] (Fin.elim0 : Fin 0 → ℂ) j = 2) ∧
      (∑ j : Fin 2, ![(-1 : ℂ), 1] j * interactionTerm ![(-1 : ℂ), 1] (Fin.elim0 : Fin 0 → ℂ) j ≠
        -6) := by
  have hval : ∑ j : Fin 2,
      ![(-1 : ℂ), 1] j * interactionTerm ![(-1 : ℂ), 1] (Fin.elim0 : Fin 0 → ℂ) j = 2 := by
    rw [Fin.sum_univ_two, witness_interactionTerm_zeroPole_zero,
      witness_interactionTerm_zeroPole_one]; simp; norm_num
  exact ⟨hval, by rw [hval]; norm_num⟩

end Witnesses

end Complex.RationalCritical
