/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Combinatorics.PolynomialRank.AffineEquidist
public import PaperLib.Combinatorics.PolynomialRank.QuadBlock

import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Quadratic Equidistribution on Restricted Alphabets

This module establishes the Gowers–Karam restricted-alphabet equidistribution theorem for
multivariate quadratic polynomials over `ZMod p` (`3 ≤ p` prime) evaluated on product boxes
`S ^ n` with `2 ≤ #S`.

## Main declarations

* `ZMod.quadThreshold`, `ZMod.quadThreshold_def`: the explicit degree-`1` rank bound
  `⌈17 * p ^ 4 * log p * log (2 / ε)⌉`.
* `ZMod.quadThreshold_inv_two_mul_prime_le`: polynomial upper bound
  `quadThreshold p (1 / (2 * p)) ≤ 44 * p ^ 5`.
* `ZMod.relPolyRank_one_quad_le_of_bias`: restricted-alphabet quadratic equidistribution theorem,
  showing that non-negligible box-averaged Fourier bias `ε ≤ ‖polyBoxAvg S s P‖` forces
  `relPolyRank 1 (S : Set (ZMod p)) P ≤ quadThreshold p ε`.
* `ZMod.relPolyRank_one_X0_mul_X1_zmod3_witness`: concrete joint non-vacuity witness on
  `ZMod 3` and `S = {0, 1}` for `X 0 * X 1`.
-/

@[expose] public section

open MvPolynomial Finset Matrix

namespace ZMod

section Threshold

/-- Explicit degree-`1` rank threshold `⌈17 * p ^ 4 * log p * log (2 / ε)⌉` in the
restricted-alphabet quadratic equidistribution theorem. -/
noncomputable def quadThreshold (p : ℕ) (ε : ℝ) : ℕ :=
  Nat.ceil (17 * (p : ℝ) ^ 4 * Real.log p * Real.log (2 / ε))

/-- Definitional unfolding of `ZMod.quadThreshold`. -/
theorem quadThreshold_def (p : ℕ) (ε : ℝ) :
    quadThreshold p ε = Nat.ceil (17 * (p : ℝ) ^ 4 * Real.log p * Real.log (2 / ε)) :=
  rfl

private lemma one_lt_log_of_three_le {p : ℕ} (hp : 3 ≤ p) : 1 < Real.log (p : ℝ) := by
  have hp_real : (3 : ℝ) ≤ p := by exact_mod_cast hp
  have hexp : Real.exp 1 < p := Real.exp_one_lt_three.trans_le hp_real
  have hlog := Real.log_lt_log (Real.exp_pos 1) hexp
  rwa [Real.log_exp] at hlog

private lemma half_lt_log_two : (1 / 2 : ℝ) < Real.log 2 := by
  linarith [Real.log_two_gt_d9]

private lemma half_lt_log_two_div {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    (1 / 2 : ℝ) < Real.log (2 / ε) :=
  half_lt_log_two.trans_le (Real.log_le_log zero_lt_two (by rw [le_div_iff₀ hε]; nlinarith))

private lemma half_81_le_pow4_log_mul {p : ℕ} (hp : 3 ≤ p) {ε : ℝ}
    (hε : 0 < ε) (hε1 : ε ≤ 1) :
    (81 / 2 : ℝ) ≤ (p : ℝ) ^ 4 * Real.log p * Real.log (2 / ε) := by
  have hp_real : (3 : ℝ) ≤ p := by exact_mod_cast hp
  have hp4 : (81 : ℝ) ≤ (p : ℝ) ^ 4 := by
    calc (81 : ℝ) = (3 : ℝ) ^ 4 := by norm_num
      _ ≤ (p : ℝ) ^ 4 := pow_le_pow_left₀ (by norm_num) hp_real 4
  have h1 : (81 : ℝ) ≤ (p : ℝ) ^ 4 * Real.log p := by
    simpa using mul_le_mul hp4 (one_lt_log_of_three_le hp).le (by norm_num) (by positivity)
  calc (81 / 2 : ℝ) = 81 * (1 / 2) := by norm_num
    _ ≤ (p : ℝ) ^ 4 * Real.log p * Real.log (2 / ε) :=
      mul_le_mul h1 (half_lt_log_two_div hε hε1).le (by norm_num) (by positivity)

private lemma one_le_quadThreshold_of_le_one {p : ℕ} (hp : 3 ≤ p) {ε : ℝ}
    (hε : 0 < ε) (hε1 : ε ≤ 1) : 1 ≤ quadThreshold p ε := by
  have hprod : 1 ≤ 17 * (p : ℝ) ^ 4 * Real.log p * Real.log (2 / ε) := by
    linarith [half_81_le_pow4_log_mul hp hε hε1]
  rw [quadThreshold_def]
  exact Nat.one_le_cast.mp (hprod.trans (Nat.le_ceil _))

/-- Polynomial upper bound `quadThreshold p (1 / (2 * p)) ≤ 44 * p ^ 5` for `3 ≤ p`. -/
theorem quadThreshold_inv_two_mul_prime_le {p : ℕ} (hp : 3 ≤ p) :
    quadThreshold p (1 / (2 * (p : ℝ))) ≤ 44 * p ^ 5 := by
  have hp_real : (3 : ℝ) ≤ p := by exact_mod_cast hp
  have hp_pos : (0 : ℝ) < p := by positivity
  have hexp_34 : (265 / 128 : ℝ) ≤ Real.exp (3 / 4) := by
    have hsum := Real.sum_le_exp_of_nonneg (by positivity : (0 : ℝ) ≤ 3 / 4) 4
    norm_num [Finset.sum_range_succ, Nat.factorial] at hsum; linarith
  have hexp_32 : (4 : ℝ) < Real.exp (3 / 2) := by
    have hsq : (4 : ℝ) < Real.exp (3 / 4) ^ 2 := by nlinarith
    rwa [← Real.exp_nat_mul, show (2 : ℕ) * (3 / 4 : ℝ) = 3 / 2 by norm_num] at hsq
  have hlog4 : Real.log 4 < 3 / 2 := by
    have h := Real.log_lt_log (by norm_num) hexp_32; rwa [Real.log_exp] at h
  have hlog4p : Real.log (2 / (1 / (2 * (p : ℝ)))) ≤ 5 / 2 * Real.log (p : ℝ) := by
    rw [show (2 : ℝ) / (1 / (2 * (p : ℝ))) = 4 * (p : ℝ) by field_simp; ring,
      Real.log_mul (by norm_num) hp_pos.ne']
    linarith [one_lt_log_of_three_le hp]
  have hexp_1 : (8 / 3 : ℝ) ≤ Real.exp 1 := by
    have hsum := Real.sum_le_exp_of_nonneg (by positivity : (0 : ℝ) ≤ 1) 4
    norm_num [Finset.sum_range_succ, Nat.factorial] at hsum; linarith
  have hlogp_sqrt : Real.log (p : ℝ) ≤ 3 / 4 * Real.sqrt (p : ℝ) := by
    have hsqrt_pos := Real.sqrt_pos.mpr hp_pos
    have hle := Real.log_le_sub_one_of_pos (div_pos hsqrt_pos (Real.exp_pos 1))
    rw [Real.log_div hsqrt_pos.ne' (Real.exp_pos 1).ne', Real.log_exp,
      Real.log_sqrt hp_pos.le] at hle
    have hdiv := div_le_div_of_nonneg_left hsqrt_pos.le (by norm_num : (0 : ℝ) < 8 / 3) hexp_1
    linarith
  have hlogp_sq : Real.log (p : ℝ) ^ 2 ≤ 9 / 16 * (p : ℝ) := by
    have hsq := pow_le_pow_left₀ ((one_lt_log_of_three_le hp).le.trans'
      (by norm_num : (0 : ℝ) ≤ 1)) hlogp_sqrt 2
    rw [mul_pow, Real.sq_sqrt hp_pos.le] at hsq; linarith
  have hbound :
      17 * (p : ℝ) ^ 4 * Real.log p * Real.log (2 / (1 / (2 * (p : ℝ)))) ≤ 44 * (p : ℝ) ^ 5 := by
    calc 17 * (p : ℝ) ^ 4 * Real.log p * Real.log (2 / (1 / (2 * (p : ℝ))))
        ≤ 17 * (p : ℝ) ^ 4 * Real.log p * (5 / 2 * Real.log p) := by gcongr
      _ = 85 / 2 * (p : ℝ) ^ 4 * Real.log p ^ 2 := by ring
      _ ≤ 85 / 2 * (p : ℝ) ^ 4 * (9 / 16 * (p : ℝ)) := by gcongr
      _ = 765 / 32 * (p : ℝ) ^ 5 := by ring
      _ ≤ 44 * (p : ℝ) ^ 5 := by gcongr; norm_num
  rw [quadThreshold_def, Nat.ceil_le]; exact_mod_cast hbound

end Threshold

section Helpers

private lemma conj_stdAddChar {p : ℕ} [NeZero p] (y : ZMod p) :
    starRingEnd ℂ (stdAddChar (N := p) y : ℂ) = (stdAddChar (N := p) (-y) : ℂ) := by
  rw [stdAddChar_apply, stdAddChar_apply, AddChar.map_neg_eq_inv, Circle.coe_inv_eq_conj]

private lemma norm_stdAddChar_eq_one {p : ℕ} [NeZero p] (x : ZMod p) :
    ‖(stdAddChar (N := p) x : ℂ)‖ = 1 := by
  rw [stdAddChar_apply]; exact Circle.norm_coe _

private lemma stdAddChar_sum {p : ℕ} [NeZero p] {ι : Type*} (s : Finset ι) (f : ι → ZMod p) :
    (stdAddChar (N := p) (∑ i ∈ s, f i) : ℂ) =
      ∏ i ∈ s, (stdAddChar (N := p) (f i) : ℂ) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.prod_insert ha, AddChar.map_add_eq_mul, ih]

private noncomputable def equivImageFinset {n k : ℕ} (ι : Fin k → Fin n)
    (hι : Function.Injective ι) : Fin k ≃ Finset.univ.image ι :=
  Equiv.ofBijective (fun a ↦ ⟨ι a, Finset.mem_image_of_mem _ (Finset.mem_univ a)⟩)
    ⟨fun _ _ h ↦ hι (congrArg Subtype.val h), fun ⟨_, hi⟩ ↦
      let ⟨a, _, ha⟩ := Finset.mem_image.mp hi; ⟨a, Subtype.ext ha⟩⟩

private noncomputable def equivSubPartition {n : ℕ} (A B : Finset (Fin n)) (hBA : B ⊆ A) :
    B ⊕ {x : Fin n // x ∈ A \ B} ≃ A :=
  Equiv.ofBijective
    (Sum.elim (fun b ↦ ⟨b.1, hBA b.2⟩) (fun x ↦ ⟨x.1, (Finset.mem_sdiff.mp x.2).1⟩))
    ⟨fun x y h ↦ by
      rcases x with ⟨a, ha⟩ | ⟨a, ha⟩ <;> rcases y with ⟨b, hb⟩ | ⟨b, hb⟩ <;>
        have heq : a = b := congrArg (fun z : A ↦ z.1) h
      · exact congrArg Sum.inl (Subtype.ext heq)
      · exact absurd (heq ▸ ha) (Finset.mem_sdiff.mp hb).2
      · exact absurd (heq ▸ hb) (Finset.mem_sdiff.mp ha).2
      · exact congrArg Sum.inr (Subtype.ext heq),
     fun ⟨x, hx⟩ ↦ if hxB : x ∈ B then ⟨Sum.inl ⟨x, hxB⟩, rfl⟩
       else ⟨Sum.inr ⟨x, Finset.mem_sdiff.mpr ⟨hx, hxB⟩⟩, rfl⟩⟩

private lemma sum_piFinset_equiv {p : ℕ} {α β γ M : Type*} [Fintype α] [Fintype β] [Fintype γ]
    [DecidableEq α] [DecidableEq β] [DecidableEq γ] [AddCommMonoid M]
    (e : α ⊕ β ≃ γ) (S : Finset (ZMod p)) (f : (γ → ZMod p) → M) :
    ∑ x ∈ Fintype.piFinset (fun _ : γ ↦ S), f x =
      ∑ u ∈ Fintype.piFinset (fun _ : α ↦ S),
        ∑ v ∈ Fintype.piFinset (fun _ : β ↦ S), f (Sum.elim u v ∘ e.symm) := by
  classical
  let φ : (α → ZMod p) × (β → ZMod p) → (γ → ZMod p) := fun uv ↦ Sum.elim uv.1 uv.2 ∘ e.symm
  rw [← Finset.sum_product']
  refine (Finset.sum_bij (fun uv _ ↦ φ uv) (fun uv huv ↦ ?_) (fun uv₁ _ uv₂ _ h ↦ ?_)
    (fun x hx ↦ ?_) (fun _ _ ↦ rfl)).symm
  · rw [Finset.mem_product, Fintype.mem_piFinset, Fintype.mem_piFinset] at huv
    rw [Fintype.mem_piFinset]; intro c
    cases h : e.symm c with
    | inl a => simpa [φ, h] using huv.1 a
    | inr b => simpa [φ, h] using huv.2 b
  · ext x
    · simpa [φ] using congr_fun h (e (Sum.inl x))
    · simpa [φ] using congr_fun h (e (Sum.inr x))
  · refine ⟨(fun a ↦ x (e (Sum.inl a)), fun b ↦ x (e (Sum.inr b))),
      Finset.mem_product.mpr ⟨Fintype.mem_piFinset.mpr fun a ↦ Fintype.mem_piFinset.mp hx _,
        Fintype.mem_piFinset.mpr fun b ↦ Fintype.mem_piFinset.mp hx _⟩, ?_⟩
    ext c; have hc := e.apply_symm_apply c
    cases h : e.symm c with
    | inl a => rw [h] at hc; simpa [φ, h] using congrArg x hc
    | inr b => rw [h] at hc; simpa [φ, h] using congrArg x hc

private lemma exists_piFinset_ge_of_avg {p : ℕ} {α : Type*} [Fintype α] [DecidableEq α]
    {S : Finset (ZMod p)} (hS : 0 < #S) {ε : ℝ} (g : (α → ZMod p) → ℝ)
    (havg : ε ≤ (#S : ℝ)⁻¹ ^ Fintype.card α * ∑ a ∈ Fintype.piFinset (fun _ : α ↦ S), g a) :
    ∃ a ∈ Fintype.piFinset (fun _ : α ↦ S), ε ≤ g a := by
  classical
  by_contra hnone; push Not at hnone
  let A := Fintype.piFinset (fun _ : α ↦ S)
  have hAne : A.Nonempty := Fintype.piFinset_nonempty.mpr fun _ ↦ Finset.card_pos.mp hS
  have hS_pos : (0 : ℝ) < (#S : ℝ) := by exact_mod_cast hS
  have hcard : (#A : ℝ) = (#S : ℝ) ^ Fintype.card α := by
    dsimp only [A]; rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Nat.cast_pow]
  have hlt := (Finset.sum_lt_sum_of_nonempty hAne hnone).trans_eq
    (by rw [Finset.sum_const, nsmul_eq_mul, hcard])
  have hmul := mul_lt_mul_of_pos_left hlt (pow_pos (inv_pos.mpr hS_pos) (Fintype.card α))
  rw [← mul_assoc, ← mul_pow, inv_mul_cancel₀ hS_pos.ne', one_pow, one_mul] at hmul
  linarith

private lemma eval_affine_split {p n : ℕ} {K : Finset (Fin n)}
    (eKIJ : {x : Fin n // x ∈ K} ⊕ {x : Fin n // x ∈ Finset.univ \ K} ≃ Fin n)
    {L : MvPolynomial (Fin n) (ZMod p)} (hL : L.totalDegree ≤ 1)
    (xIJ : {x : Fin n // x ∈ Finset.univ \ K} → ZMod p) :
    ∃ (c₀ : ZMod p) (α : {x : Fin n // x ∈ K} → ZMod p),
      ∀ xK : {x : Fin n // x ∈ K} → ZMod p,
        eval (Sum.elim xK xIJ ∘ eKIJ.symm) L = c₀ + ∑ u : {x : Fin n // x ∈ K}, α u * xK u := by
  classical
  have hL_eq : L = C (L.coeff 0) + ∑ i : Fin n, C (L.coeff (Finsupp.single i 1)) * X i := by
    ext m
    by_cases hm0 : m = 0
    · subst hm0
      simp
    · simp only [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_C, coeff_sum, coeff_C_mul,
        coeff_X, ite_eq_right (Ne.symm hm0), zero_add]
      by_cases hdeg1 : m.degree = 1
      · obtain ⟨i, rfl⟩ := (Set.ext_iff.mp Finsupp.range_single_one m).mpr hdeg1
        simp [Finsupp.single_left_inj Nat.one_ne_zero]
      · have hpos : 0 < m.degree := Nat.pos_of_ne_zero fun h ↦ hm0 (by
          ext i; exact Nat.eq_zero_of_le_zero ((m.le_degree i).trans_eq h))
        have hlt : L.totalDegree < ∑ i ∈ m.support, m i := by
          change L.totalDegree < m.degree; omega
        rw [coeff_eq_zero_of_totalDegree_lt hlt]
        exact (Finset.sum_eq_zero fun i _ ↦ by
          simp [show Finsupp.single i 1 ≠ m from fun h ↦ hdeg1 (by rw [← h]; simp)]).symm
  refine ⟨L.coeff 0 + ∑ v : {x : Fin n // x ∈ Finset.univ \ K},
      L.coeff (Finsupp.single (eKIJ (Sum.inr v)) 1) * xIJ v,
    fun u ↦ L.coeff (Finsupp.single (eKIJ (Sum.inl u)) 1), fun xK ↦ ?_⟩
  nth_rw 1 [hL_eq]
  simp only [eval_add, eval_C, eval_sum, eval_mul, eval_X, ← Equiv.sum_comp eKIJ,
    Fintype.sum_sum_type, Function.comp_apply, Equiv.symm_apply_apply, Sum.elim_inl, Sum.elim_inr]
  ring

end Helpers

section Step2BlockBound

private lemma card_affine_fiber_le {p k r : ℕ} [Fact p.Prime] {S : Finset (ZMod p)}
    (A_IJ : Matrix (Fin k) (Fin k) (ZMod p)) (hdet : IsUnit A_IJ.det) (c : Fin k → ZMod p)
    (T : Finset (Fin k)) (hT : #T = k - r) (hr : r ≤ k) :
    #{x ∈ Fintype.piFinset (fun _ : Fin k ↦ S) | ∀ a ∈ T, (A_IJ *ᵥ x + c) a = 0} ≤ #S ^ r := by
  classical
  let col (b : Fin k) : T → ZMod p := fun a ↦ A_IJ a.1 b
  have hspan : Submodule.span (ZMod p) (Set.range col) = ⊤ := eq_top_iff.mpr fun y _ ↦ by
    let y' : Fin k → ZMod p := fun a ↦ if ha : a ∈ T then y ⟨a, ha⟩ else 0
    have hsum : ∑ b : Fin k, (A_IJ⁻¹ *ᵥ y') b • col b = y := by
      ext a; have hmul : ∑ b : Fin k, (A_IJ⁻¹ *ᵥ y') b * A_IJ a.1 b =
          (A_IJ *ᵥ (A_IJ⁻¹ *ᵥ y')) a.1 := by simp [Matrix.mulVec, dotProduct, mul_comm]
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, col]
      rw [hmul, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv A_IJ hdet, Matrix.one_mulVec]
      simp [y', a.2]
    exact hsum ▸ Submodule.sum_mem _ fun b _ ↦
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨b, rfl⟩)
  obtain ⟨B, hB_sub, hB_span, hB_li⟩ := exists_linearIndependent (ZMod p) (Set.range col)
  let B_fin : Finset (T → ZMod p) := ((Set.finite_range col).subset hB_sub).toFinset
  have hB_coe : (B_fin : Set (T → ZMod p)) = B := Set.Finite.coe_toFinset _
  have hB_li' : LinearIndependent (ZMod p) (fun v : B_fin ↦ v.1) :=
    hB_li.comp (fun v : B_fin ↦ (⟨v.1, hB_coe ▸ v.2⟩ : B))
      fun _ _ h ↦ Subtype.ext (congrArg (fun (z : B) ↦ z.1) h)
  have hB_span' : Submodule.span (ZMod p) (Set.range (fun v : B_fin ↦ v.1)) = ⊤ := by
    rw [show Set.range (fun v : B_fin ↦ v.1) = B by rw [← hB_coe]; ext y; simp, hB_span, hspan]
  have hB_card : #B_fin = #T := by
    have h1 := Module.finrank_eq_card_basis (Module.Basis.mk hB_li' (le_of_eq hB_span'.symm))
    have h2 : Module.finrank (ZMod p) (T → ZMod p) = Fintype.card T :=
      Module.finrank_fintype_fun_eq_card (ZMod p)
    simp only [Fintype.card_coe] at h1 h2; omega
  have hpick (v : B_fin) : ∃ b : Fin k, col b = v.1 := hB_sub (hB_coe ▸ v.2)
  choose pick hpick using hpick
  have hpick_inj : Function.Injective pick := fun v₁ v₂ h ↦
    Subtype.ext (by rw [← hpick v₁, ← hpick v₂, h])
  let J₁ : Finset (Fin k) := Finset.univ.image pick
  let J₂ : Finset (Fin k) := Finset.univ \ J₁
  have hJ₂_card : #J₂ = r := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
      Finset.card_image_of_injective _ hpick_inj, Finset.card_univ, Fintype.card_coe, hB_card, hT]
    omega
  let filt := (Fintype.piFinset fun _ : Fin k ↦ S).filter (fun x ↦ ∀ a ∈ T, (A_IJ *ᵥ x + c) a = 0)
  have hinj : Set.InjOn (fun x (b : J₂) ↦ x b.1) (filt : Set (Fin k → ZMod p)) := by
    intro x₁ hx₁ x₂ hx₂ heq
    have h1 := (Finset.mem_filter.mp (Finset.mem_coe.mp hx₁)).2
    have h2 := (Finset.mem_filter.mp (Finset.mem_coe.mp hx₂)).2
    have hdiff : ∑ b ∈ J₁, (x₁ b - x₂ b) • col b = 0 := by
      ext a
      have hvec : (A_IJ *ᵥ (x₁ - x₂)) a.1 = 0 := by
        rw [Matrix.mulVec_sub, Pi.sub_apply]
        exact sub_eq_zero.mpr (by
          simpa [Pi.add_apply] using congrArg (· - c a.1) ((h1 a.1 a.2).trans (h2 a.1 a.2).symm))
      rw [show (∑ b ∈ J₁, (x₁ b - x₂ b) • col b) a = ∑ b ∈ J₁, (x₁ b - x₂ b) * A_IJ a.1 b from
        Finset.sum_apply _ _ _, Finset.sum_subset (Finset.subset_univ J₁) fun b _ hb ↦ by
        simp [sub_eq_zero.mpr (congr_fun heq ⟨b, Finset.mem_sdiff.mpr ⟨Finset.mem_univ b, hb⟩⟩)]]
      simpa [Matrix.mulVec, dotProduct, mul_comm] using hvec
    have hsum_B : ∑ v : B_fin, (x₁ (pick v) - x₂ (pick v)) • v.1 = 0 := by
      simpa only [J₁, Finset.sum_image (fun v₁ _ v₂ _ h ↦ hpick_inj h), hpick] using hdiff
    have hcoeff0 := linearIndependent_iff'.mp hB_li' Finset.univ
      (fun v ↦ x₁ (pick v) - x₂ (pick v)) hsum_B
    ext b; by_cases hb : b ∈ J₁
    · obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hb
      exact sub_eq_zero.mp (hcoeff0 v (Finset.mem_univ v))
    · exact congr_fun heq ⟨b, Finset.mem_sdiff.mpr ⟨Finset.mem_univ b, hb⟩⟩
  have himage_sub : filt.image (fun x (b : J₂) ↦ x b.1) ⊆ Fintype.piFinset (fun _ : J₂ ↦ S) := by
    rintro y hy; obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
    exact Fintype.mem_piFinset.mpr fun b ↦ Fintype.mem_piFinset.mp (Finset.mem_filter.mp hx).1 b.1
  calc #filt = #(filt.image fun x (b : J₂) ↦ x b.1) := (Finset.card_image_of_injOn hinj).symm
    _ ≤ #(Fintype.piFinset fun _ : J₂ ↦ S) := Finset.card_le_card himage_sub
    _ = #S ^ r := by
        rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_coe, hJ₂_card]

private lemma binom_tenth_bound {p k r : ℕ} (hp : 3 ≤ p) {S : Finset (ZMod p)} (hS : 2 ≤ #S)
    (hr : r ≤ k) (h10 : 10 * r ≤ k) :
    (#S : ℝ)⁻¹ ^ (k - r) * (Nat.choose k r : ℝ) ≤
      Real.exp (-2 * (k : ℝ) / (15 * (p : ℝ) ^ 2)) := by
  have hp_real : (3 : ℝ) ≤ p := by exact_mod_cast hp
  have hS_real : (2 : ℝ) ≤ (#S : ℝ) := by exact_mod_cast hS
  have hbinom : (Nat.choose k r : ℝ) * (1 / 10 : ℝ) ^ r ≤ (11 / 10 : ℝ) ^ k := by
    have hpow : (1 / 10 + 1 : ℝ) ^ k =
        ∑ j ∈ Finset.range (k + 1), (Nat.choose k j : ℝ) * (1 / 10 : ℝ) ^ j := by
      rw [add_pow]; exact Finset.sum_congr rfl fun (j : ℕ) _ ↦ by rw [one_pow, mul_one, mul_comm]
    have hsingle := Finset.single_le_sum (f := fun j ↦ (Nat.choose k j : ℝ) * (1 / 10 : ℝ) ^ j)
      (fun j _ ↦ by positivity) (Finset.mem_range.mpr (by omega : r < k + 1))
    rw [show (1 / 10 + 1 : ℝ) = 11 / 10 by norm_num] at hpow; exact hsingle.trans_eq hpow.symm
  have hpow_le : (#S : ℝ)⁻¹ ^ (k - r) ≤ (2 : ℝ)⁻¹ ^ (k - r) :=
    pow_le_pow_left₀ (by positivity) (inv_anti₀ (by norm_num) hS_real) (k - r)
  have hstep1 : (#S : ℝ)⁻¹ ^ (k - r) * (Nat.choose k r : ℝ) ≤ (20 : ℝ) ^ r * (11 / 20 : ℝ) ^ k := by
    have hk_split : (1 / 2 : ℝ) ^ k = (1 / 2 : ℝ) ^ (k - r) * (1 / 2 : ℝ) ^ r := by
      rw [← pow_add, show k - r + r = k by omega]
    have h2id : (2 : ℝ)⁻¹ ^ (k - r) = (1 / 10 : ℝ) ^ r * ((20 : ℝ) ^ r * (1 / 2 : ℝ) ^ k) := by
      rw [hk_split, show (2 : ℝ)⁻¹ = 1 / 2 by norm_num]
      calc (1 / 2 : ℝ) ^ (k - r) = (1 / 10 * 20 * (1 / 2) : ℝ) ^ r * (1 / 2 : ℝ) ^ (k - r) := by
            norm_num
        _ = _ := by rw [mul_pow, mul_pow]; ring
    calc (#S : ℝ)⁻¹ ^ (k - r) * (Nat.choose k r : ℝ)
        ≤ (2 : ℝ)⁻¹ ^ (k - r) * (Nat.choose k r : ℝ) :=
          mul_le_mul_of_nonneg_right hpow_le (Nat.cast_nonneg _)
      _ = (Nat.choose k r : ℝ) * (1 / 10 : ℝ) ^ r * ((20 : ℝ) ^ r * (1 / 2 : ℝ) ^ k) := by
          rw [h2id]; ring
      _ ≤ (11 / 10 : ℝ) ^ k * ((20 : ℝ) ^ r * (1 / 2 : ℝ) ^ k) :=
          mul_le_mul_of_nonneg_right hbinom (by positivity)
      _ = (20 : ℝ) ^ r * (11 / 20 : ℝ) ^ k := by
          rw [← mul_assoc, mul_comm ((11 / 10 : ℝ) ^ k), mul_assoc, ← mul_pow]; norm_num
  have hpow10 : ((20 : ℝ) ^ r * (11 / 20 : ℝ) ^ k) ^ 10 ≤ (1 / 16 : ℝ) ^ k := by
    have h10r : (20 : ℝ) ^ (10 * r) ≤ (20 : ℝ) ^ k := pow_le_pow_right₀ (by norm_num) h10
    calc ((20 : ℝ) ^ r * (11 / 20 : ℝ) ^ k) ^ 10
        = (20 : ℝ) ^ (10 * r) * (11 / 20 : ℝ) ^ (10 * k) := by
          rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm r 10, mul_comm k 10]
      _ ≤ (20 : ℝ) ^ k * (11 / 20 : ℝ) ^ (10 * k) := mul_le_mul_of_nonneg_right h10r (by positivity)
      _ = (20 * (11 / 20 : ℝ) ^ 10) ^ k := by rw [mul_pow, pow_mul (11 / 20 : ℝ) 10 k]
      _ ≤ (1 / 16 : ℝ) ^ k := pow_le_pow_left₀ (by positivity) (by norm_num) k
  have hexp_16 : (1 / 16 : ℝ) ≤ Real.exp (-4 / (3 * (p : ℝ) ^ 2)) := by
    have hexp1 : Real.exp (4 / (3 * (p : ℝ) ^ 2)) ≤ 16 :=
      (Real.exp_le_exp.mpr ((div_le_one (by positivity)).mpr (by nlinarith))).trans
        (Real.exp_one_lt_d9.le.trans (by norm_num))
    rw [neg_div, Real.exp_neg, ← one_div]; exact one_div_le_one_div_of_le (Real.exp_pos _) hexp1
  have hpow10_exp : ((20 : ℝ) ^ r * (11 / 20 : ℝ) ^ k) ^ 10 ≤
      (Real.exp (-2 * (k : ℝ) / (15 * (p : ℝ) ^ 2))) ^ 10 := by
    refine hpow10.trans ((pow_le_pow_left₀ (by positivity) hexp_16 k).trans_eq ?_)
    rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]; congr 1; ring
  exact hstep1.trans (le_of_pow_le_pow_left₀ (by decide) (Real.exp_pos _).le hpow10_exp)

private lemma step2_cs_block_ineq {p n k : ℕ} [NeZero p]
    {S : Finset (ZMod p)} (hS : 0 < #S) {s : ZMod p}
    {P : MvPolynomial (Fin n) (ZMod p)} (hP : P.totalDegree ≤ 2)
    {ε : ℝ} (hε : 0 ≤ ε) (hbias : ε ≤ ‖polyBoxAvg S s P‖)
    {ιI : Fin k → Fin n} (hιI : Function.Injective ιI) :
    let U : Finset (Fin n) := Finset.univ.image ιI
    let V : Finset (Fin n) := Finset.univ \ U
    let L_V (xV : {v : Fin n // v ∈ V} → ZMod p) (a : Fin k) : ZMod p :=
      ∑ v : {v : Fin n // v ∈ V}, quadMatrix P (ιI a) v.1 * xV v
    ε ^ 2 ≤ (#S : ℝ)⁻¹ ^ (2 * #V) *
      ∑ xV ∈ Fintype.piFinset (fun _ : {v : Fin n // v ∈ V} ↦ S),
        ∑ xV' ∈ Fintype.piFinset (fun _ : {v : Fin n // v ∈ V} ↦ S),
          ∏ a : Fin k, ‖(#S : ℂ)⁻¹ * ∑ t ∈ S,
            (stdAddChar (N := p) (s * (L_V xV a - L_V xV' a) * t) : ℂ)‖ := by
  classical
  intro U V L_V
  let eI : Fin k ≃ U := equivImageFinset ιI hιI
  let eUV : Fin k ⊕ {v : Fin n // v ∈ V} ≃ Fin n :=
    ((Equiv.sumCongr eI (Equiv.refl _)).trans
      (equivSubPartition Finset.univ U (Finset.subset_univ U))).trans
      (Equiv.subtypeUnivEquiv fun _ ↦ Finset.mem_univ _)
  let VSub := {v : Fin n // v ∈ V}
  obtain ⟨P_U, P_V, hPU_dep, hPV_dep, hP_split⟩ := quad_split_finset U hP
  let gU (xU : Fin k → ZMod p) : ZMod p := eval (Sum.elim xU 0 ∘ eUV.symm) P_U
  let gV (xV : VSub → ZMod p) : ZMod p := eval (Sum.elim 0 xV ∘ eUV.symm) P_V
  have heval_split (xU : Fin k → ZMod p) (xV : VSub → ZMod p) :
      eval (Sum.elim xU xV ∘ eUV.symm) P = gU xU + gV xV + ∑ a : Fin k, xU a * L_V xV a := by
    let x := Sum.elim xU xV ∘ eUV.symm
    have hPU : eval x P_U = gU xU := hPU_dep _ _ fun i hi ↦ by
      obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hi
      have hsym : eUV.symm (ιI a) = Sum.inl a := eUV.symm_apply_eq.mpr rfl; simp [x, hsym]
    have hPV : eval x P_V = gV xV := hPV_dep _ _ fun v hv ↦ by
      have hsym : eUV.symm v = Sum.inr ⟨v, hv⟩ := eUV.symm_apply_eq.mpr rfl; simp [x, hsym]
    have hM : eval x (∑ u ∈ U, ∑ v ∈ V, C (quadMatrix P u v) * (X u * X v)) =
        ∑ a : Fin k, xU a * L_V xV a := by
      simp only [eval_sum, eval_mul, eval_C, eval_X]
      rw [← Finset.sum_coe_sort U, ← Equiv.sum_comp eI]
      refine Finset.sum_congr rfl fun a _ ↦ ?_; rw [← Finset.sum_coe_sort V]
      have hxa : x (ιI a) = xU a := by
        have hsym : eUV.symm (ιI a) = Sum.inl a := eUV.symm_apply_eq.mpr rfl; simp [x, hsym]
      have hxv (v : VSub) : x v.1 = xV v := by
        have hsym : eUV.symm v.1 = Sum.inr v := eUV.symm_apply_eq.mpr rfl; simp [x, hsym]
      have heI (a : Fin k) : (eI a).1 = ιI a := rfl
      simp only [heI, L_V, Finset.mul_sum]
      exact Finset.sum_congr rfl fun v _ ↦ by rw [hxa, hxv v]; ring
    conv_lhs => rw [hP_split, eval_add, eval_add, hPU, hPV, hM]
  let BU := Fintype.piFinset (fun _ : Fin k ↦ S)
  let BV := Fintype.piFinset (fun _ : VSub ↦ S)
  have hS_pos : (0 : ℝ) < (#S : ℝ) := by exact_mod_cast hS
  have hn_card : n = k + #V := by
    have hU : #U = k := by
      rw [Finset.card_image_of_injective _ hιI, Finset.card_univ, Fintype.card_fin]
    have hV : #V = n - k := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
        Fintype.card_fin, hU]
    have hk_le : k ≤ n := by simpa [Fintype.card_fin] using Fintype.card_le_of_injective ιI hιI
    omega
  let inner (xU : Fin k → ZMod p) : ℂ := (#S : ℂ)⁻¹ ^ #V * ∑ xV ∈ BV,
    (stdAddChar (N := p) (s * gV xV + s * ∑ a : Fin k, xU a * L_V xV a) : ℂ)
  let prodNorm (w : Fin k → ZMod p) : ℝ :=
    ∏ a : Fin k, ‖(#S : ℂ)⁻¹ * ∑ t ∈ S, (stdAddChar (N := p) (s * w a * t) : ℂ)‖
  have hS_inv_mul : (#S : ℝ)⁻¹ ^ k * (#S : ℝ) ^ k = 1 := by
    rw [inv_pow, inv_mul_cancel₀ (pow_ne_zero k hS_pos.ne')]
  have hSinv_nn : 0 ≤ (#S : ℝ)⁻¹ ^ k := pow_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) k
  have hSinv2V_nn : 0 ≤ (#S : ℝ)⁻¹ ^ (2 * #V) :=
    pow_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) (2 * #V)
  have htri : ε ≤ (#S : ℝ)⁻¹ ^ k * ∑ xU ∈ BU, ‖inner xU‖ := by
    have havg : polyBoxAvg S s P = (#S : ℂ)⁻¹ ^ k * ∑ xU ∈ BU,
        (stdAddChar (N := p) (s * gU xU) : ℂ) * inner xU := by
      have h1 (xU : Fin k → ZMod p) : (stdAddChar (N := p) (s * gU xU) : ℂ) * inner xU =
          (#S : ℂ)⁻¹ ^ #V * ∑ xV ∈ BV,
            (stdAddChar (N := p) (s * eval (Sum.elim xU xV ∘ eUV.symm) P) : ℂ) := by
        dsimp only [inner]; rw [mul_left_comm, Finset.mul_sum]; congr 1
        refine Finset.sum_congr rfl fun xV _ ↦ ?_
        rw [← AddChar.map_add_eq_mul, heval_split, mul_add, mul_add, add_assoc]
      rw [polyBoxAvg_def, sum_piFinset_equiv eUV]; nth_rw 1 [hn_card]
      rw [pow_add, mul_assoc]; congr 1; rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun xU _ ↦ (h1 xU).symm
    refine hbias.trans ?_; rw [havg, norm_mul, norm_pow, norm_inv, Complex.norm_natCast]
    exact mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (Finset.sum_le_sum fun xU _ ↦
      by rw [norm_mul, norm_stdAddChar_eq_one, one_mul])) hSinv_nn
  have hsq_le : ε ^ 2 ≤ (#S : ℝ)⁻¹ ^ k * ∑ xU ∈ BU, ‖inner xU‖ ^ 2 := by
    have hBU_card : (#BU : ℝ) = (#S : ℝ) ^ k := by
      dsimp only [BU]; rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ,
        Fintype.card_fin, Nat.cast_pow]
    have hcs := sq_sum_le_card_mul_sum_sq (s := BU) (f := fun xU ↦ ‖inner xU‖)
    calc ε ^ 2 ≤ ((#S : ℝ)⁻¹ ^ k * ∑ xU ∈ BU, ‖inner xU‖) ^ 2 := pow_le_pow_left₀ hε htri 2
      _ = ((#S : ℝ)⁻¹ ^ k) ^ 2 * (∑ xU ∈ BU, ‖inner xU‖) ^ 2 := mul_pow _ _ 2
      _ ≤ ((#S : ℝ)⁻¹ ^ k) ^ 2 * ((#BU : ℝ) * ∑ xU ∈ BU, ‖inner xU‖ ^ 2) :=
          mul_le_mul_of_nonneg_left hcs (sq_nonneg _)
      _ = (#S : ℝ)⁻¹ ^ k * ∑ xU ∈ BU, ‖inner xU‖ ^ 2 := by
          rw [hBU_card, pow_two, mul_assoc ((#S : ℝ)⁻¹ ^ k),
            ← mul_assoc ((#S : ℝ)⁻¹ ^ k) ((#S : ℝ) ^ k), hS_inv_mul, one_mul]
  have hexpand : ((∑ xU ∈ BU, ‖inner xU‖ ^ 2 : ℝ) : ℂ) = (((#S : ℝ)⁻¹ ^ (2 * #V) : ℝ) : ℂ) *
      ∑ xV ∈ BV, ∑ xV' ∈ BV, (stdAddChar (N := p) (s * (gV xV - gV xV')) : ℂ) *
        ∑ xU ∈ BU, (stdAddChar (N := p)
          (s * ∑ a : Fin k, xU a * (L_V xV a - L_V xV' a)) : ℂ) := by
    have hterm (xU : Fin k → ZMod p) :
        ((‖inner xU‖ ^ 2 : ℝ) : ℂ) = (((#S : ℝ)⁻¹ ^ (2 * #V) : ℝ) : ℂ) *
          ∑ xV ∈ BV, ∑ xV' ∈ BV, (stdAddChar (N := p) (s * (gV xV - gV xV')) : ℂ) *
            (stdAddChar (N := p) (s * ∑ a : Fin k, xU a * (L_V xV a - L_V xV' a)) : ℂ) := by
      dsimp only [inner]
      rw [norm_mul, norm_pow, norm_inv, Complex.norm_natCast, mul_pow, ← pow_mul, mul_comm #V 2,
        Complex.ofReal_mul, ← Complex.normSq_eq_norm_sq, Complex.normSq_eq_conj_mul_self,
        map_sum, Finset.sum_mul]
      congr 1; simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun xV _ ↦ Finset.sum_congr rfl fun xV' _ ↦ ?_
      rw [conj_stdAddChar, ← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul]; congr 1
      rw [show -(s * gV xV' + ∑ i, s * (xU i * L_V xV' i)) +
          (s * gV xV + ∑ i, s * (xU i * L_V xV i)) =
        s * (gV xV - gV xV') +
          (∑ i, s * (xU i * L_V xV i) - ∑ i, s * (xU i * L_V xV' i)) by ring,
        ← Finset.sum_sub_distrib]
      congr 1; exact Finset.sum_congr rfl fun a _ ↦ by ring
    simp_rw [Complex.ofReal_sum, hterm, ← Finset.mul_sum]; congr 1
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun xV _ ↦ ?_
    rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun xV' _ ↦ (Finset.mul_sum _ _ _).symm
  have hprod_BU (xV xV' : VSub → ZMod p) :
      ∑ xU ∈ BU, (stdAddChar (N := p) (s * ∑ a : Fin k, xU a * (L_V xV a - L_V xV' a)) : ℂ) =
        ∏ a : Fin k, ∑ t ∈ S, (stdAddChar (N := p) (s * (L_V xV a - L_V xV' a) * t) : ℂ) := by
    have h1 (xU : Fin k → ZMod p) :
        (stdAddChar (N := p) (s * ∑ a : Fin k, xU a * (L_V xV a - L_V xV' a)) : ℂ) =
          ∏ a : Fin k, (stdAddChar (N := p) (s * (L_V xV a - L_V xV' a) * xU a) : ℂ) := by
      rw [Finset.mul_sum, stdAddChar_sum]
      exact Finset.prod_congr rfl fun a _ ↦ congrArg _ (by ring)
    simp_rw [h1]; exact Finset.sum_prod_piFinset S fun a t ↦
      (stdAddChar (N := p) (s * (L_V xV a - L_V xV' a) * t) : ℂ)
  have hreal_bound : ∑ xU ∈ BU, ‖inner xU‖ ^ 2 ≤ (#S : ℝ)⁻¹ ^ (2 * #V) * (#S : ℝ) ^ k *
      ∑ xV ∈ BV, ∑ xV' ∈ BV, prodNorm (L_V xV - L_V xV') := by
    have hnorm_eq : ∑ xU ∈ BU, ‖inner xU‖ ^ 2 = ‖((∑ xU ∈ BU, ‖inner xU‖ ^ 2 : ℝ) : ℂ)‖ := by
      rw [Complex.norm_real, Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
    have hsum_le :
        ‖∑ xV ∈ BV, ∑ xV' ∈ BV, (stdAddChar (N := p) (s * (gV xV - gV xV')) : ℂ) *
            ∑ xU ∈ BU,
              (stdAddChar (N := p) (s * ∑ a : Fin k, xU a * (L_V xV a - L_V xV' a)) : ℂ)‖ ≤
          ∑ xV ∈ BV, ∑ xV' ∈ BV, (#S : ℝ) ^ k * prodNorm (L_V xV - L_V xV') := by
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun xV _ ↦
        (norm_sum_le _ _).trans (Finset.sum_le_sum fun xV' _ ↦ ?_))
      rw [norm_mul, norm_stdAddChar_eq_one, one_mul, hprod_BU, norm_prod]
      have hpow : (#S : ℝ) ^ k = ∏ _a : Fin k, (#S : ℝ) := by
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      dsimp only [prodNorm]; rw [hpow, ← Finset.prod_mul_distrib]
      exact (Finset.prod_congr rfl fun a _ ↦ by
        rw [norm_mul, norm_inv, Complex.norm_natCast, ← mul_assoc, mul_inv_cancel₀ hS_pos.ne',
          one_mul]; rfl).le
    rw [hnorm_eq, hexpand, norm_mul, Complex.norm_real, Real.norm_of_nonneg hSinv2V_nn]
    exact (mul_le_mul_of_nonneg_left hsum_le hSinv2V_nn).trans_eq
      (by simp_rw [← Finset.mul_sum]; ring)
  calc ε ^ 2 ≤ (#S : ℝ)⁻¹ ^ k * ∑ xU ∈ BU, ‖inner xU‖ ^ 2 := hsq_le
    _ ≤ (#S : ℝ)⁻¹ ^ k * ((#S : ℝ)⁻¹ ^ (2 * #V) * (#S : ℝ) ^ k *
        ∑ xV ∈ BV, ∑ xV' ∈ BV, prodNorm (L_V xV - L_V xV')) :=
        mul_le_mul_of_nonneg_left hreal_bound hSinv_nn
    _ = _ := by
        dsimp only [prodNorm]; simp_rw [Pi.sub_apply]
        rw [← mul_assoc, mul_left_comm ((#S : ℝ)⁻¹ ^ k), hS_inv_mul, mul_one]

private lemma step2_sum_J_bound {p k : ℕ} [Fact p.Prime] (hp : 3 ≤ p)
    {S : Finset (ZMod p)} (hS : 2 ≤ #S) {s : ZMod p} (hs : s ≠ 0)
    (A_IJ : Matrix (Fin k) (Fin k) (ZMod p)) (hdet : IsUnit A_IJ.det) (c₀ : Fin k → ZMod p) :
    (#S : ℝ)⁻¹ ^ k * ∑ xJ ∈ Fintype.piFinset (fun _ : Fin k ↦ S),
        ∏ a : Fin k, ‖(#S : ℂ)⁻¹ * ∑ t ∈ S,
          (stdAddChar (N := p) (s * (A_IJ *ᵥ xJ + c₀) a * t) : ℂ)‖ ≤
      2 * Real.exp (-2 * (k : ℝ) / (15 * (p : ℝ) ^ 2)) := by
  classical
  have hS_pos : (0 : ℝ) < (#S : ℝ) := by exact_mod_cast (by omega : 0 < #S)
  have hS_inv_mul : (#S : ℝ)⁻¹ ^ k * (#S : ℝ) ^ k = 1 := by
    rw [inv_pow, inv_mul_cancel₀ (pow_ne_zero k hS_pos.ne')]
  have hSinv_nn : 0 ≤ (#S : ℝ)⁻¹ ^ k := pow_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) k
  let prodNorm (w : Fin k → ZMod p) : ℝ :=
    ∏ a : Fin k, ‖(#S : ℂ)⁻¹ * ∑ t ∈ S, (stdAddChar (N := p) (s * w a * t) : ℂ)‖
  let BJ := Fintype.piFinset (fun _ : Fin k ↦ S)
  let r : ℕ := k / 10
  have hr_le : r ≤ k := Nat.div_le_self k 10
  have h10r : 10 * r ≤ k := Nat.mul_div_le k 10
  have hr_gt : (k : ℝ) < 10 * ((r : ℝ) + 1) := by
    exact_mod_cast Nat.lt_mul_div_succ k (by decide : 0 < 10)
  let wt (w : Fin k → ZMod p) : ℕ := #{a : Fin k | w a ≠ 0}
  let BJ_hi := BJ.filter fun xJ ↦ r + 1 ≤ wt (A_IJ *ᵥ xJ + c₀)
  let BJ_lo := BJ.filter fun xJ ↦ wt (A_IJ *ᵥ xJ + c₀) ≤ r
  have hBJ_part : BJ = BJ_hi ∪ BJ_lo := by
    ext xJ; simp only [BJ_hi, BJ_lo, Finset.mem_union, Finset.mem_filter]
    exact ⟨fun h ↦ if hw : wt (A_IJ *ᵥ xJ + c₀) ≤ r then Or.inr ⟨h, hw⟩
      else Or.inl ⟨h, Nat.succ_le_of_lt (Nat.lt_of_not_ge hw)⟩, fun h ↦ h.elim And.left And.left⟩
  have hBJ_disj : Disjoint BJ_hi BJ_lo := Finset.disjoint_left.mpr fun xJ h1 h2 ↦ by
    have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2; omega
  have hhi_bound (xJ : Fin k → ZMod p) (hx : xJ ∈ BJ_hi) :
      prodNorm (A_IJ *ᵥ xJ + c₀) ≤ Real.exp (-2 * (k : ℝ) / (15 * (p : ℝ) ^ 2)) := by
    let w := A_IJ *ᵥ xJ + c₀
    have hfac (a : Fin k) :
        ‖(#S : ℂ)⁻¹ * ∑ t ∈ S, (stdAddChar (N := p) (s * w a * t) : ℂ)‖ ≤
          if w a ≠ 0 then Real.exp (-4 / (3 * (p : ℝ) ^ 2)) else 1 := by
      split_ifs with hwa
      · let f : ZMod p → ZMod p := fun t ↦ s * w a * t
        have hf1 : ∀ v : ZMod p, #{t ∈ S | f t = v} ≤ 1 := fun v ↦ Finset.card_le_one.mpr
          fun t₁ ht₁ t₂ ht₂ ↦ mul_right_injective₀ (mul_ne_zero hs hwa)
            ((Finset.mem_filter.mp ht₁).2.trans (Finset.mem_filter.mp ht₂).2.symm)
        exact norm_finset_avg_stdAddChar_le_exp_of_fiber_le hS f
          (fun v ↦ (hf1 v).trans (by omega)) (fun _ ↦ hf1)
      · push Not at hwa
        simp only [hwa, mul_zero, zero_mul, AddChar.map_zero_eq_one, Finset.sum_const,
          nsmul_eq_mul, mul_one, norm_mul, norm_inv, Complex.norm_natCast]
        rw [inv_mul_cancel₀ hS_pos.ne']
    have hprod : prodNorm w ≤ Real.exp (-4 * (wt w : ℝ) / (3 * (p : ℝ) ^ 2)) := by
      calc prodNorm w ≤
            ∏ a : Fin k, (if w a ≠ 0 then Real.exp (-4 / (3 * (p : ℝ) ^ 2)) else 1) :=
            Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun a _ ↦ hfac a
        _ = ∏ _a ∈ Finset.univ.filter (fun a : Fin k ↦ w a ≠ 0),
              Real.exp (-4 / (3 * (p : ℝ) ^ 2)) := by rw [Finset.prod_filter]
        _ = Real.exp (-4 * (wt w : ℝ) / (3 * (p : ℝ) ^ 2)) := by
            rw [Finset.prod_const, ← Real.exp_nat_mul]; congr 1; ring
    have hwt : (r + 1 : ℝ) ≤ (wt w : ℝ) := by exact_mod_cast (Finset.mem_filter.mp hx).2
    refine hprod.trans (Real.exp_le_exp.mpr ?_)
    have hmul : 2 * (k : ℝ) / 5 ≤ 4 * (wt w : ℝ) := by linarith
    rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith [sq_nonneg (p : ℝ)]
  have hlo_card : (#BJ_lo : ℝ) ≤ (Nat.choose k r : ℝ) * (#S : ℝ) ^ r := by
    have hsub : BJ_lo ⊆ (Finset.univ.powersetCard (k - r)).biUnion fun T ↦
        BJ.filter fun xJ ↦ ∀ a ∈ T, (A_IJ *ᵥ xJ + c₀) a = 0 := by
      intro xJ hxJ
      have hwt : wt (A_IJ *ᵥ xJ + c₀) ≤ r := (Finset.mem_filter.mp hxJ).2
      have hZ_card : k - r ≤ #(Finset.univ.filter fun a : Fin k ↦ (A_IJ *ᵥ xJ + c₀) a = 0) := by
        have hcomp : (Finset.univ.filter fun a : Fin k ↦ (A_IJ *ᵥ xJ + c₀) a = 0) =
            Finset.univ \ (Finset.univ.filter fun a : Fin k ↦ (A_IJ *ᵥ xJ + c₀) a ≠ 0) := by
          ext a; simp
        rw [hcomp, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
          Fintype.card_fin]
        change k - wt (A_IJ *ᵥ xJ + c₀) ≥ k - r; omega
      obtain ⟨T, hTZ, hT_card⟩ := Finset.exists_subset_card_eq hZ_card
      exact Finset.mem_biUnion.mpr ⟨T, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ T, hT_card⟩,
        Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hxJ).1, fun a ha ↦
          (Finset.mem_filter.mp (hTZ ha)).2⟩⟩
    have hchoose :
        #(Finset.univ.powersetCard (k - r) : Finset (Finset (Fin k))) = Nat.choose k r := by
      rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin, Nat.choose_symm hr_le]
    exact_mod_cast ((Finset.card_le_card hsub).trans Finset.card_biUnion_le).trans (by
      calc ∑ T ∈ Finset.univ.powersetCard (k - r),
            #(BJ.filter fun xJ ↦ ∀ a ∈ T, (A_IJ *ᵥ xJ + c₀) a = 0)
          ≤ ∑ _T ∈ Finset.univ.powersetCard (k - r), #S ^ r := Finset.sum_le_sum fun T hT ↦
            card_affine_fiber_le A_IJ hdet c₀ T (Finset.mem_powersetCard.mp hT).2 hr_le
        _ = Nat.choose k r * #S ^ r := by rw [Finset.sum_const, hchoose, smul_eq_mul])
  change (#S : ℝ)⁻¹ ^ k * ∑ xJ ∈ BJ, prodNorm (A_IJ *ᵥ xJ + c₀) ≤ _
  rw [hBJ_part, Finset.sum_union hBJ_disj, mul_add]
  have hhi_sum : (#S : ℝ)⁻¹ ^ k * ∑ xJ ∈ BJ_hi, prodNorm (A_IJ *ᵥ xJ + c₀) ≤
      Real.exp (-2 * (k : ℝ) / (15 * (p : ℝ) ^ 2)) := by
    have hcard_hi : (#BJ_hi : ℝ) ≤ (#S : ℝ) ^ k := by
      exact_mod_cast (Finset.card_filter_le _ _).trans_eq (by
        dsimp only [BJ]
        rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin])
    have hsum := Finset.sum_le_sum hhi_bound
    rw [Finset.sum_const, nsmul_eq_mul] at hsum
    calc (#S : ℝ)⁻¹ ^ k * ∑ xJ ∈ BJ_hi, prodNorm (A_IJ *ᵥ xJ + c₀)
        ≤ (#S : ℝ)⁻¹ ^ k * ((#BJ_hi : ℝ) * Real.exp (-2 * (k : ℝ) / (15 * (p : ℝ) ^ 2))) :=
          mul_le_mul_of_nonneg_left hsum hSinv_nn
      _ ≤ (#S : ℝ)⁻¹ ^ k * ((#S : ℝ) ^ k * Real.exp (-2 * (k : ℝ) / (15 * (p : ℝ) ^ 2))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hcard_hi
            (Real.exp_pos _).le) hSinv_nn
      _ = Real.exp (-2 * (k : ℝ) / (15 * (p : ℝ) ^ 2)) := by
          rw [← mul_assoc, hS_inv_mul, one_mul]
  have hlo_sum : (#S : ℝ)⁻¹ ^ k * ∑ xJ ∈ BJ_lo, prodNorm (A_IJ *ᵥ xJ + c₀) ≤
      Real.exp (-2 * (k : ℝ) / (15 * (p : ℝ) ^ 2)) := by
    have hterm_le_one (w : Fin k → ZMod p) : prodNorm w ≤ 1 :=
      Finset.prod_le_one₀ (fun _ _ ↦ norm_nonneg _) fun a _ ↦ by
        rw [norm_mul, norm_inv, Complex.norm_natCast]
        have hns : ‖∑ t ∈ S, (stdAddChar (N := p) (s * w a * t) : ℂ)‖ ≤ (#S : ℝ) :=
          (norm_sum_le S _).trans ((Finset.sum_le_card_nsmul S _ 1 fun t _ ↦
            (norm_stdAddChar_eq_one _).le).trans_eq (by rw [nsmul_eq_mul, mul_one]))
        exact (mul_le_mul_of_nonneg_left hns (inv_nonneg.mpr (Nat.cast_nonneg _))).trans_eq
          (inv_mul_cancel₀ hS_pos.ne')
    have hpow_step : (#S : ℝ)⁻¹ ^ k * ((Nat.choose k r : ℝ) * (#S : ℝ) ^ r) =
        (#S : ℝ)⁻¹ ^ (k - r) * (Nat.choose k r : ℝ) := by
      have hk_eq : (#S : ℝ)⁻¹ ^ k * (#S : ℝ) ^ r = (#S : ℝ)⁻¹ ^ (k - r) := by
        rw [inv_pow]; conv_lhs => rw [← show k - r + r = k by omega, pow_add, mul_inv]
        rw [mul_assoc ((#S : ℝ) ^ (k - r))⁻¹, inv_mul_cancel₀ (pow_ne_zero r hS_pos.ne'),
          mul_one, ← inv_pow]
      rw [mul_left_comm, hk_eq, mul_comm]
    have hsum : ∑ xJ ∈ BJ_lo, prodNorm (A_IJ *ᵥ xJ + c₀) ≤ (#BJ_lo : ℝ) := by
      have := Finset.sum_le_sum fun xJ (_ : xJ ∈ BJ_lo) ↦ hterm_le_one (A_IJ *ᵥ xJ + c₀)
      rwa [Finset.sum_const, nsmul_eq_mul, mul_one] at this
    exact ((mul_le_mul_of_nonneg_left hsum hSinv_nn).trans
      ((mul_le_mul_of_nonneg_left hlo_card hSinv_nn).trans_eq hpow_step)).trans
      (binom_tenth_bound hp hS hr_le h10r)
  linarith

private lemma step2_k_bound {p n k : ℕ} [Fact p.Prime] (hp : 3 ≤ p)
    {S : Finset (ZMod p)} (hS : 2 ≤ #S) {s : ZMod p} (hs : s ≠ 0)
    {P : MvPolynomial (Fin n) (ZMod p)} (hP : P.totalDegree ≤ 2)
    {ε : ℝ} (hε : 0 < ε) (hbias : ε ≤ ‖polyBoxAvg S s P‖)
    {ιI ιJ : Fin k → Fin n} (hιI : Function.Injective ιI) (hιJ : Function.Injective ιJ)
    (hdisj : ∀ a b, ιI a ≠ ιJ b) (hdet : IsUnit (((quadMatrix P).submatrix ιI ιJ).det)) :
    (k : ℝ) ≤ 15 * (p : ℝ) ^ 2 * Real.log (2 / ε) := by
  classical
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr (by omega)
  have hε_le_one : ε ≤ 1 := hbias.trans (norm_polyBoxAvg_le_one S s P)
  have hlog2_pos : 0 < Real.log (2 / ε) := Real.log_pos (by rw [lt_div_iff₀ hε]; linarith)
  by_cases hk0 : k = 0
  · subst hk0; rw [Nat.cast_zero]; positivity
  let A : Matrix (Fin n) (Fin n) (ZMod p) := quadMatrix P
  let U : Finset (Fin n) := Finset.univ.image ιI
  let J : Finset (Fin n) := Finset.univ.image ιJ
  let V : Finset (Fin n) := Finset.univ \ U
  let K : Finset (Fin n) := V \ J
  have hJ_sub_V : J ⊆ V := fun j hj ↦ by
    obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp hj
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hU ↦ by
      obtain ⟨a, _, ha⟩ := Finset.mem_image.mp hU; exact hdisj a b ha⟩
  let VSub := {v : Fin n // v ∈ V}
  let KSub := {u : Fin n // u ∈ K}
  let eJ : Fin k ≃ J := equivImageFinset ιJ hιJ
  let eJK : Fin k ⊕ KSub ≃ VSub :=
    (Equiv.sumCongr eJ (Equiv.refl KSub)).trans (equivSubPartition V J hJ_sub_V)
  let L_V (xV : VSub → ZMod p) (a : Fin k) : ZMod p := ∑ v : VSub, A (ιI a) v.1 * xV v
  let prodNorm (w : Fin k → ZMod p) : ℝ :=
    ∏ a : Fin k, ‖(#S : ℂ)⁻¹ * ∑ t ∈ S, (stdAddChar (N := p) (s * w a * t) : ℂ)‖
  have hCS := step2_cs_block_ineq (by omega : 0 < #S) hP hε.le hbias hιI
  let BV := Fintype.piFinset (fun _ : VSub ↦ S)
  let BJ := Fintype.piFinset (fun _ : Fin k ↦ S)
  have hVK : #V = k + #K := by
    have hJK : #J = k := by
      rw [Finset.card_image_of_injective _ hιJ, Finset.card_univ, Fintype.card_fin]
    have hK_eq : #K = #V - k := by rw [Finset.card_sdiff_of_subset hJ_sub_V, hJK]
    have hk_V : k ≤ #V := hJK ▸ Finset.card_le_card hJ_sub_V
    omega
  have hCS_avg : ε ^ 2 ≤ (#S : ℝ)⁻¹ ^ Fintype.card (KSub ⊕ VSub) *
      ∑ z ∈ Fintype.piFinset (fun _ : KSub ⊕ VSub ↦ S),
        (#S : ℝ)⁻¹ ^ k * ∑ xJ ∈ BJ,
          prodNorm (L_V (Sum.elim xJ (fun u ↦ z (Sum.inl u)) ∘ eJK.symm) -
            L_V (fun v ↦ z (Sum.inr v))) := by
    have hsplit_V := sum_piFinset_equiv eJK S (fun xV ↦ ∑ xV' ∈ BV, prodNorm (L_V xV - L_V xV'))
    have hsplit_KV := sum_piFinset_equiv (Equiv.refl (KSub ⊕ VSub)) S
      (fun z ↦ (#S : ℝ)⁻¹ ^ k * ∑ xJ ∈ BJ,
        prodNorm (L_V (Sum.elim xJ (fun u ↦ z (Sum.inl u)) ∘ eJK.symm) -
          L_V (fun v ↦ z (Sum.inr v))))
    simp only [Equiv.refl_symm, Function.comp_apply] at hsplit_KV
    have hsum_eq : ∑ z ∈ Fintype.piFinset (fun _ : KSub ⊕ VSub ↦ S),
          (#S : ℝ)⁻¹ ^ k * ∑ xJ ∈ BJ,
            prodNorm (L_V (Sum.elim xJ (fun u ↦ z (Sum.inl u)) ∘ eJK.symm) -
              L_V (fun v ↦ z (Sum.inr v))) =
        (#S : ℝ)⁻¹ ^ k * ∑ xV ∈ BV, ∑ xV' ∈ BV, prodNorm (L_V xV - L_V xV') := by
      rw [hsplit_KV]; simp only [← Finset.mul_sum]; dsimp only [BV, BJ] at hsplit_V ⊢
      congr 1; rw [hsplit_V, Finset.sum_comm (s := Fintype.piFinset (fun _ : Fin k ↦ S))]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    rw [hsum_eq]; refine hCS.trans_eq ?_
    have hcard_eq : Fintype.card (KSub ⊕ VSub) = #K + #V := by
      rw [Fintype.card_sum, Fintype.card_coe, Fintype.card_coe]
    dsimp only [prodNorm, L_V, BV, V, U, A]; simp_rw [Pi.sub_apply]
    rw [hcard_eq, ← mul_assoc, ← pow_add, show #K + #V + k = 2 * #V by omega]
  obtain ⟨z₀, _, hz₀⟩ := exists_piFinset_ge_of_avg (by omega : 0 < #S) _ hCS_avg
  let A_IJ : Matrix (Fin k) (Fin k) (ZMod p) := A.submatrix ιI ιJ
  let xK : KSub → ZMod p := fun u ↦ z₀ (Sum.inl u)
  let xV' : VSub → ZMod p := fun v ↦ z₀ (Sum.inr v)
  let c₀ : Fin k → ZMod p := fun a ↦ (∑ u : KSub, A (ιI a) u.1 * xK u) - L_V xV' a
  have hL_lin (xJ : Fin k → ZMod p) :
      L_V (Sum.elim xJ xK ∘ eJK.symm) - L_V xV' = A_IJ *ᵥ xJ + c₀ := by
    ext a
    have hV_sum : L_V (Sum.elim xJ xK ∘ eJK.symm) a =
        (∑ b : Fin k, A (ιI a) (ιJ b) * xJ b) + ∑ u : KSub, A (ιI a) u.1 * xK u := by
      dsimp only [L_V]; rw [← Equiv.sum_comp eJK, Fintype.sum_sum_type]
      have h1 (b : Fin k) : (eJK (Sum.inl b)).1 = ιJ b := rfl
      have h2 (u : KSub) : (eJK (Sum.inr u)).1 = u.1 := rfl
      simp only [Function.comp_apply, Equiv.symm_apply_apply, Sum.elim_inl, Sum.elim_inr, h1, h2]
    simp only [Pi.sub_apply, hV_sum, c₀, Pi.add_apply, Matrix.mulVec, dotProduct, A_IJ,
      Matrix.submatrix_apply]; ring
  have hJ_bound := step2_sum_J_bound hp hS hs A_IJ hdet c₀
  simp_rw [← hL_lin] at hJ_bound
  have hdiv_exp : Real.exp (2 * (k : ℝ) / (15 * (p : ℝ) ^ 2)) ≤ 2 / ε ^ 2 := by
    rw [le_div_iff₀ (sq_pos_of_pos hε)]
    have hmul := mul_le_mul_of_nonneg_right (hz₀.trans hJ_bound)
      (Real.exp_pos (2 * (k : ℝ) / (15 * (p : ℝ) ^ 2))).le
    rw [mul_assoc, ← Real.exp_add,
      show -2 * (k : ℝ) / (15 * (p : ℝ) ^ 2) + 2 * (k : ℝ) / (15 * (p : ℝ) ^ 2) = 0 by ring,
      Real.exp_zero, mul_one] at hmul
    rwa [mul_comm] at hmul
  have hlog : 2 * (k : ℝ) / (15 * (p : ℝ) ^ 2) ≤ Real.log (2 / ε ^ 2) := by
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos _) hdiv_exp
  have hlog2 : Real.log (2 / ε ^ 2) ≤ 2 * Real.log (2 / ε) := by
    rw [Real.log_div (by norm_num) (sq_pos_of_pos hε).ne', Real.log_pow, Nat.cast_ofNat,
      Real.log_div (by norm_num) hε.ne']
    linarith [Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2)]
  have hk_real := hlog.trans hlog2
  rw [div_le_iff₀ (by positivity)] at hk_real; linarith

end Step2BlockBound

section FourierPairs

private lemma sum_stdAddChar_pairing_eq_ite {p k : ℕ} [Fact p.Prime]
    (u v : Fin k → ZMod p × ZMod p) :
    ∑ ξ : Fin k → ZMod p × ZMod p,
        (stdAddChar (N := p) (∑ r : Fin k,
          ((ξ r).1 * (u r - v r).1 + (ξ r).2 * (u r - v r).2)) : ℂ) =
      if v = u then (p : ℂ) ^ (2 * k) else 0 := by
  classical
  have hprod :
      ∑ ξ : Fin k → ZMod p × ZMod p,
          (stdAddChar (N := p) (∑ r : Fin k,
            ((ξ r).1 * (u r - v r).1 + (ξ r).2 * (u r - v r).2)) : ℂ) =
        ∏ r : Fin k, ∑ z : ZMod p × ZMod p,
          (stdAddChar (N := p) (z.1 * (u r - v r).1 + z.2 * (u r - v r).2) : ℂ) := by
    simp_rw [stdAddChar_sum]
    exact (Fintype.prod_sum (fun r (z : ZMod p × ZMod p) ↦
      (stdAddChar (N := p) (z.1 * (u r - v r).1 + z.2 * (u r - v r).2) : ℂ))).symm
  have hpair (d : ZMod p × ZMod p) :
      ∑ z : ZMod p × ZMod p, (stdAddChar (N := p) (z.1 * d.1 + z.2 * d.2) : ℂ) =
        if d = 0 then (p : ℂ) ^ 2 else 0 := by
    simp_rw [AddChar.map_add_eq_mul, Fintype.sum_prod_type, ← Finset.mul_sum, ← Finset.sum_mul,
      AddChar.sum_mulShift _ (isPrimitive_stdAddChar p), ZMod.card p]
    by_cases h1 : d.1 = 0 <;> by_cases h2 : d.2 = 0
    · have hd : d = 0 := Prod.ext h1 h2; simp [hd, sq]
    · have hd : d ≠ 0 := fun h ↦ h2 (congrArg Prod.snd h); simp [hd, h1, h2]
    · have hd : d ≠ 0 := fun h ↦ h1 (congrArg Prod.fst h); simp [hd, h1, h2]
    · have hd : d ≠ 0 := fun h ↦ h1 (congrArg Prod.fst h); simp [hd, h1, h2]
  rw [hprod]; simp_rw [hpair]
  split_ifs with hvu
  · subst hvu; simp [Finset.prod_const, ← pow_mul]
  · have hne : ∃ r : Fin k, u r - v r ≠ 0 := by
      by_contra hall; push Not at hall
      exact hvu (funext fun r ↦ (sub_eq_zero.mp (hall r)).symm)
    obtain ⟨r₀, hr₀⟩ := hne
    exact Finset.prod_eq_zero (Finset.mem_univ r₀) (by simp [hr₀])

private noncomputable def pairFourierCoeff {p k : ℕ} [NeZero p]
    (g : (Fin k → ZMod p × ZMod p) → ℂ) (ξ : Fin k → ZMod p × ZMod p) : ℂ :=
  (p : ℂ)⁻¹ ^ (2 * k) * ∑ w : Fin k → ZMod p × ZMod p,
    g w * (stdAddChar (N := p) (-(∑ r : Fin k, ((ξ r).1 * (w r).1 + (ξ r).2 * (w r).2))) : ℂ)

private lemma fourier_inversion_pairs {p k : ℕ} [Fact p.Prime]
    (g : (Fin k → ZMod p × ZMod p) → ℂ) (w₀ : Fin k → ZMod p × ZMod p) :
    g w₀ = ∑ ξ : Fin k → ZMod p × ZMod p, pairFourierCoeff g ξ *
      (stdAddChar (N := p) (∑ r : Fin k, ((ξ r).1 * (w₀ r).1 + (ξ r).2 * (w₀ r).2)) : ℂ) := by
  classical
  have hp_ne : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  dsimp only [pairFourierCoeff]
  simp_rw [Finset.mul_sum, Finset.sum_mul, mul_assoc]
  rw [Finset.sum_comm]
  have hinner (w : Fin k → ZMod p × ZMod p) :
      ∑ ξ : Fin k → ZMod p × ZMod p,
          (p : ℂ)⁻¹ ^ (2 * k) * (g w *
            ((stdAddChar (N := p) (-(∑ r, ((ξ r).1 * (w r).1 + (ξ r).2 * (w r).2))) : ℂ) *
            (stdAddChar (N := p) (∑ r, ((ξ r).1 * (w₀ r).1 + (ξ r).2 * (w₀ r).2)) : ℂ))) =
        (p : ℂ)⁻¹ ^ (2 * k) * (g w * (if w = w₀ then (p : ℂ) ^ (2 * k) else 0)) := by
    have hterm (ξ : Fin k → ZMod p × ZMod p) :
        (p : ℂ)⁻¹ ^ (2 * k) * (g w *
            ((stdAddChar (N := p) (-(∑ r, ((ξ r).1 * (w r).1 + (ξ r).2 * (w r).2))) : ℂ) *
            (stdAddChar (N := p) (∑ r, ((ξ r).1 * (w₀ r).1 + (ξ r).2 * (w₀ r).2)) : ℂ))) =
          (p : ℂ)⁻¹ ^ (2 * k) * (g w * (stdAddChar (N := p) (∑ r : Fin k,
            ((ξ r).1 * (w₀ r - w r).1 + (ξ r).2 * (w₀ r - w r).2)) : ℂ)) := by
      congr 2; rw [← AddChar.map_add_eq_mul]; congr 1
      rw [← sub_eq_neg_add, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun r _ ↦ by simp only [Prod.fst_sub, Prod.snd_sub]; ring
    simp_rw [hterm, ← Finset.mul_sum, sum_stdAddChar_pairing_eq_ite w₀ w]
  simp only [hinner, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  rw [mul_left_comm, inv_pow, inv_mul_cancel₀ (pow_ne_zero (2 * k) hp_ne), mul_one]

private lemma fourier_l1_norm_le {p k : ℕ} [Fact p.Prime]
    (g : (Fin k → ZMod p × ZMod p) → ℂ) (hg : ∀ w, ‖g w‖ = 1) :
    ∑ ξ : Fin k → ZMod p × ZMod p, ‖pairFourierCoeff g ξ‖ ≤ (p : ℝ) ^ k := by
  classical
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
  have hp_neC : (p : ℂ) ≠ 0 := by exact_mod_cast hp_pos.ne'
  have hparseval :
      ((∑ ξ : Fin k → ZMod p × ZMod p, ‖pairFourierCoeff g ξ‖ ^ 2 : ℝ) : ℂ) = 1 := by
    have hterm (ξ : Fin k → ZMod p × ZMod p) :
        ((‖pairFourierCoeff g ξ‖ ^ 2 : ℝ) : ℂ) = (p : ℂ)⁻¹ ^ (4 * k) *
          ∑ w₁ : Fin k → ZMod p × ZMod p, ∑ w₂ : Fin k → ZMod p × ZMod p,
            g w₁ * starRingEnd ℂ (g w₂) *
              (stdAddChar (N := p) (∑ r : Fin k,
                ((ξ r).1 * (w₂ r - w₁ r).1 + (ξ r).2 * (w₂ r - w₁ r).2)) : ℂ) := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_eq_conj_mul_self]
      dsimp only [pairFourierCoeff]
      rw [map_mul, map_pow, map_inv₀, Complex.conj_natCast, map_sum, mul_mul_mul_comm,
        ← pow_add, show 2 * k + 2 * k = 4 * k by omega, Finset.sum_mul]
      congr 1; simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun w₁ _ ↦ Finset.sum_congr rfl fun w₂ _ ↦ ?_
      rw [map_mul, conj_stdAddChar, neg_neg]
      rw [show (starRingEnd ℂ (g w₂) * (stdAddChar (N := p) (∑ r, ((ξ r).1 * (w₂ r).1 +
            (ξ r).2 * (w₂ r).2)) : ℂ)) *
          (g w₁ * (stdAddChar (N := p) (-(∑ r, ((ξ r).1 * (w₁ r).1 +
            (ξ r).2 * (w₁ r).2))) : ℂ)) =
        g w₁ * starRingEnd ℂ (g w₂) *
          ((stdAddChar (N := p) (-(∑ r, ((ξ r).1 * (w₁ r).1 + (ξ r).2 * (w₁ r).2))) : ℂ) *
            (stdAddChar (N := p) (∑ r, ((ξ r).1 * (w₂ r).1 + (ξ r).2 * (w₂ r).2)) : ℂ)) by
        ring, ← AddChar.map_add_eq_mul, ← sub_eq_neg_add, ← Finset.sum_sub_distrib]
      congr 2; exact Finset.sum_congr rfl fun r _ ↦ by
        simp only [Prod.fst_sub, Prod.snd_sub]; ring
    simp_rw [Complex.ofReal_sum, hterm, ← Finset.mul_sum]
    rw [Finset.sum_comm]
    have hswap : ∑ w₁ : Fin k → ZMod p × ZMod p, ∑ ξ : Fin k → ZMod p × ZMod p,
          ∑ w₂ : Fin k → ZMod p × ZMod p, g w₁ * starRingEnd ℂ (g w₂) *
            (stdAddChar (N := p) (∑ r : Fin k,
              ((ξ r).1 * (w₂ r - w₁ r).1 + (ξ r).2 * (w₂ r - w₁ r).2)) : ℂ) =
        ∑ w₁ : Fin k → ZMod p × ZMod p, ∑ w₂ : Fin k → ZMod p × ZMod p,
          ∑ ξ : Fin k → ZMod p × ZMod p, g w₁ * starRingEnd ℂ (g w₂) *
            (stdAddChar (N := p) (∑ r : Fin k,
              ((ξ r).1 * (w₂ r - w₁ r).1 + (ξ r).2 * (w₂ r - w₁ r).2)) : ℂ) :=
      Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    rw [hswap]
    have hinner (w₁ w₂ : Fin k → ZMod p × ZMod p) :
        ∑ ξ : Fin k → ZMod p × ZMod p, g w₁ * starRingEnd ℂ (g w₂) *
            (stdAddChar (N := p) (∑ r : Fin k,
              ((ξ r).1 * (w₂ r - w₁ r).1 + (ξ r).2 * (w₂ r - w₁ r).2)) : ℂ) =
          g w₁ * starRingEnd ℂ (g w₂) * (if w₁ = w₂ then (p : ℂ) ^ (2 * k) else 0) := by
      rw [← Finset.mul_sum, sum_stdAddChar_pairing_eq_ite w₂ w₁]
    simp only [hinner, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    have hdiag (w : Fin k → ZMod p × ZMod p) : g w * starRingEnd ℂ (g w) = 1 := by
      rw [mul_comm, ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq, hg w, one_pow,
        Complex.ofReal_one]
    simp_rw [hdiag, one_mul, Finset.sum_const, Finset.card_univ, Fintype.card_fun,
      Fintype.card_prod, Fintype.card_fin, ZMod.card, nsmul_eq_mul]
    rw [Nat.cast_pow, Nat.cast_mul, ← pow_two, ← pow_mul, mul_comm 2 k,
      ← pow_add, show k * 2 + k * 2 = 4 * k by omega, inv_pow,
      inv_mul_cancel₀ (pow_ne_zero (4 * k) hp_neC)]
  have hparsevalR : ∑ ξ : Fin k → ZMod p × ZMod p, ‖pairFourierCoeff g ξ‖ ^ 2 = 1 := by
    exact_mod_cast hparseval
  have hcardΩ : (#(Finset.univ : Finset (Fin k → ZMod p × ZMod p)) : ℝ) = (p : ℝ) ^ (2 * k) := by
    rw [Finset.card_univ, Fintype.card_fun, Fintype.card_prod, Fintype.card_fin, ZMod.card,
      Nat.cast_pow, Nat.cast_mul, ← pow_two, ← pow_mul, mul_comm 2 k]
  have hcs := sq_sum_le_card_mul_sum_sq
    (s := (Finset.univ : Finset (Fin k → ZMod p × ZMod p))) (f := fun ξ ↦ ‖pairFourierCoeff g ξ‖)
  rw [hcardΩ, hparsevalR, mul_one, show (p : ℝ) ^ (2 * k) = ((p : ℝ) ^ k) ^ 2 by
    rw [← pow_mul, mul_comm k 2]] at hcs
  exact le_of_sq_le_sq hcs (by positivity)

end FourierPairs

section Step4Cases

private lemma quadThreshold_bound_step2 {p : ℕ} (hp : 3 ≤ p) {ε : ℝ}
    (hε : 0 < ε) (hε1 : ε ≤ 1) {k K' : ℕ}
    (hk : (k : ℝ) ≤ 15 * (p : ℝ) ^ 2 * Real.log (2 / ε))
    (hK' : (K' : ℝ) ≤ 3 / 4 * (p : ℝ) ^ 2 * (k * Real.log p + Real.log (1 / ε))) :
    3 * k + K' + 1 ≤ quadThreshold p ε := by
  have hp_real : (3 : ℝ) ≤ p := by exact_mod_cast hp
  have hp2 : (9 : ℝ) ≤ (p : ℝ) ^ 2 := by
    calc (9 : ℝ) = (3 : ℝ) ^ 2 := by norm_num
      _ ≤ (p : ℝ) ^ 2 := pow_le_pow_left₀ (by norm_num) hp_real 2
  have hlogp : (1 : ℝ) ≤ Real.log (p : ℝ) := (one_lt_log_of_three_le hp).le
  have hlog2ε : (1 / 2 : ℝ) ≤ Real.log (2 / ε) := (half_lt_log_two_div hε hε1).le
  have hlog2ε_pos : 0 ≤ Real.log (2 / ε) := by linarith
  have hlog1ε : Real.log (1 / ε) ≤ Real.log (2 / ε) :=
    Real.log_le_log (by positivity) (by gcongr; norm_num)
  have hp2_logp : (9 : ℝ) ≤ (p : ℝ) ^ 2 * Real.log p := by
    simpa using mul_le_mul hp2 hlogp (by norm_num) (by positivity)
  have h183 : 183 / 4 * (p : ℝ) ^ 2 * Real.log (2 / ε) ≤
      61 / 12 * (p : ℝ) ^ 4 * Real.log p * Real.log (2 / ε) := by
    have h1 : 183 / 4 * (p : ℝ) ^ 2 ≤ 61 / 12 * (p : ℝ) ^ 4 * Real.log p := by
      calc 183 / 4 * (p : ℝ) ^ 2 = (61 / 12 * (p : ℝ) ^ 2) * 9 := by ring
        _ ≤ (61 / 12 * (p : ℝ) ^ 2) * ((p : ℝ) ^ 2 * Real.log p) :=
          mul_le_mul_of_nonneg_left hp2_logp (by positivity)
        _ = 61 / 12 * (p : ℝ) ^ 4 * Real.log p := by ring
    exact mul_le_mul_of_nonneg_right h1 hlog2ε_pos
  have h1_le : (1 : ℝ) ≤ 2 / 81 * (p : ℝ) ^ 4 * Real.log p * Real.log (2 / ε) := by
    linarith [half_81_le_pow4_log_mul hp hε hε1]
  have hcomb : (3 * k + K' + 1 : ℝ) ≤ 17 * (p : ℝ) ^ 4 * Real.log p * Real.log (2 / ε) := by
    have hp2_nn : 0 ≤ 3 / 4 * (p : ℝ) ^ 2 := by positivity
    have hcoeff_nn : 0 ≤ 3 + 3 / 4 * (p : ℝ) ^ 2 * Real.log p := by positivity
    have hstep1 : 3 * (k : ℝ) + (K' : ℝ) + 1 ≤
        (k : ℝ) * (3 + 3 / 4 * (p : ℝ) ^ 2 * Real.log p) +
          3 / 4 * (p : ℝ) ^ 2 * Real.log (2 / ε) + 1 := by
      have hlog := mul_le_mul_of_nonneg_left hlog1ε hp2_nn
      linarith
    have hstep2 : (k : ℝ) * (3 + 3 / 4 * (p : ℝ) ^ 2 * Real.log p) ≤
        45 / 4 * (p : ℝ) ^ 4 * Real.log p * Real.log (2 / ε) +
          45 * (p : ℝ) ^ 2 * Real.log (2 / ε) := by
      have hm := mul_le_mul_of_nonneg_right hk hcoeff_nn
      have hm_eq : (15 * (p : ℝ) ^ 2 * Real.log (2 / ε)) *
            (3 + 3 / 4 * (p : ℝ) ^ 2 * Real.log p) =
          45 / 4 * (p : ℝ) ^ 4 * Real.log p * Real.log (2 / ε) +
            45 * (p : ℝ) ^ 2 * Real.log (2 / ε) := by ring
      linarith [hm, hm_eq]
    linarith
  rw [quadThreshold_def]
  exact_mod_cast hcomb.trans (Nat.le_ceil _)

private lemma hasPolyRankLe_schur_sum {p n k : ℕ} [Fact p.Prime]
    {Q_target : MvPolynomial (Fin n) (ZMod p)} (hQ_deg : Q_target.totalDegree ≤ 2)
    (ιI ιJ : Fin k → Fin n)
    (L M y z : Fin k → MvPolynomial (Fin n) (ZMod p))
    (hL : ∀ r, (L r).totalDegree ≤ 1) (hM : ∀ r, (M r).totalDegree ≤ 1)
    (hy : ∀ r, (y r).totalDegree ≤ 1) (hz : ∀ r, (z r).totalDegree ≤ 1)
    (D : Finset (Fin n)) (c : Fin n → ZMod p)
    {R₀ : MvPolynomial (Fin n) (ZMod p)} (hR₀ : R₀.totalDegree ≤ 1)
    (hsum_eq : Q_target =
      ∑ r : Fin k, X (ιI r) * L r + ∑ r : Fin k, X (ιJ r) * M r +
        ∑ r : Fin k, (C (2⁻¹ : ZMod p) * z r) * y r +
        (∑ u ∈ D, C (c u) * X u ^ 2) + R₀) :
    HasPolyRankLe 1 (3 * k + #D + 1) Q_target := by
  classical
  by_cases hQ1 : Q_target.totalDegree ≤ 1
  · exact (hasPolyRankLe_one_of_totalDegree_le hQ1).mono_rank (by omega)
  have hQ2 : Q_target.totalDegree = 2 := by omega
  let ι := (Fin k ⊕ Fin k ⊕ Fin k) ⊕ ({u : Fin n // u ∈ D} ⊕ Unit)
  let e := Fintype.equivFin ι
  have hcard : Fintype.card ι = 3 * k + #D + 1 := by
    simp only [ι, Fintype.card_sum, Fintype.card_fin, Fintype.card_coe, Fintype.card_unit]; omega
  let term : ι → MvPolynomial (Fin n) (ZMod p) := fun i ↦ match i with
    | Sum.inl (Sum.inl r) => X (ιI r) * L r
    | Sum.inl (Sum.inr (Sum.inl r)) => X (ιJ r) * M r
    | Sum.inl (Sum.inr (Sum.inr r)) => (C (2⁻¹ : ZMod p) * z r) * y r
    | Sum.inr (Sum.inl u) => (C (c u.1) * X u.1) * X u.1
    | Sum.inr (Sum.inr ()) => R₀
  let f : Fin (3 * k + #D + 1) → MvPolynomial (Fin n) (ZMod p) :=
    fun t ↦ term (e.symm (Fin.cast hcard.symm t))
  have hsum_f : ∑ t : Fin (3 * k + #D + 1), f t = Q_target := by
    have h1 : ∑ t : Fin (3 * k + #D + 1), f t = ∑ i : ι, term i := by
      let e' : Fin (3 * k + #D + 1) ≃ ι := (finCongr hcard.symm).trans e.symm
      change ∑ t : Fin (3 * k + #D + 1), term (e' t) = ∑ i : ι, term i
      exact Equiv.sum_comp e' term
    rw [h1, hsum_eq]
    simp only [ι, Fintype.sum_sum_type, term, Fintype.sum_unique]
    have hsq : ∑ u : {u : Fin n // u ∈ D}, (C (c u.1) * X u.1) * X u.1 =
        ∑ u ∈ D, C (c u) * X u ^ 2 := by
      rw [← Finset.sum_coe_sort D]
      exact Finset.sum_congr rfl fun u _ ↦ by rw [pow_two, mul_assoc]
    rw [hsq]; ring
  have hf_rk (t : Fin (3 * k + #D + 1)) : HasPolyRankLe 1 1 (f t) := by
    rw [hasPolyRankLe_of_ne_zero one_ne_zero]
    dsimp only [f]
    refine ⟨fun _ ↦ term (e.symm (Fin.cast hcard.symm t)), fun _ ↦ ⟨?_, le_rfl⟩, by simp⟩
    rcases e.symm (Fin.cast hcard.symm t) with (r | (r | r)) | (u | _)
    · exact (hasPolyProductRank_X le_rfl _).mul (.of_totalDegree_le (hL r))
    · exact (hasPolyProductRank_X le_rfl _).mul (.of_totalDegree_le (hM r))
    · exact (HasPolyProductRank.of_totalDegree_le
        ((totalDegree_mul _ _).trans (by simpa using hz r))).mul (.of_totalDegree_le (hy r))
    · exact (HasPolyProductRank.of_totalDegree_le
        ((totalDegree_mul _ _).trans (by simp))).mul (hasPolyProductRank_X le_rfl _)
    · exact .of_totalDegree_le hR₀
  have hf_deg (t : Fin (3 * k + #D + 1)) : (f t).totalDegree ≤ (∑ t', f t').totalDegree := by
    rw [hsum_f, hQ2]; dsimp only [f]
    rcases e.symm (Fin.cast hcard.symm t) with (r | (r | r)) | (u | _)
    · exact (totalDegree_mul _ _).trans
        ((Nat.add_le_add (totalDegree_X (ιI r)).le (hL r)).trans (by omega))
    · exact (totalDegree_mul _ _).trans
        ((Nat.add_le_add (totalDegree_X (ιJ r)).le (hM r)).trans (by omega))
    · exact (totalDegree_mul _ _).trans
        (Nat.add_le_add ((totalDegree_mul _ _).trans (by simpa using hz r)) (hy r))
    · exact (totalDegree_mul _ _).trans
        (Nat.add_le_add ((totalDegree_mul _ _).trans (by simp)) (totalDegree_X u.1).le)
    · exact hR₀.trans (by decide)
  have hfin := hasPolyRankLe_sum_of_degree_le hf_rk hf_deg
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one, hsum_f] at hfin
  exact hfin

private lemma quad_case_S_eq_two {p n k : ℕ} [Fact p.Prime] (hp : 3 ≤ p)
    {S : Finset (ZMod p)} (hS2 : #S = 2)
    {P : MvPolynomial (Fin n) (ZMod p)} (hP2 : P.totalDegree = 2)
    {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1)
    {ιI ιJ : Fin k → Fin n} (L M y z : Fin k → MvPolynomial (Fin n) (ZMod p))
    (c : Fin n → ZMod p) (L₀ : MvPolynomial (Fin n) (ZMod p))
    (hL : ∀ r, (L r).totalDegree ≤ 1) (hM : ∀ r, (M r).totalDegree ≤ 1)
    (hy : ∀ r, (y r).totalDegree ≤ 1) (hz : ∀ r, (z r).totalDegree ≤ 1) (hL₀ : L₀.totalDegree ≤ 1)
    (hk : (k : ℝ) ≤ 15 * (p : ℝ) ^ 2 * Real.log (2 / ε))
    (hP_schur : P = ∑ r : Fin k, X (ιI r) * L r + ∑ r : Fin k, X (ιJ r) * M r +
      ∑ r : Fin k, (C (2⁻¹ : ZMod p) * z r) * y r +
      ∑ u ∈ Finset.univ \ (Finset.univ.image ιI ∪ Finset.univ.image ιJ), C (c u) * X u ^ 2 + L₀) :
    relPolyRank 1 (S : Set (ZMod p)) P ≤ quadThreshold p ε := by
  classical
  let K : Finset (Fin n) := Finset.univ \ (Finset.univ.image ιI ∪ Finset.univ.image ιJ)
  obtain ⟨a, b, _, rfl⟩ := Finset.card_eq_two.mp hS2
  let P₀ : MvPolynomial (Fin n) (ZMod p) :=
    ∑ u ∈ K, C (c u) * ((X u - C a) * (X u - C b))
  have hP₀_deg : P₀.totalDegree ≤ P.totalDegree := by
    rw [hP2]
    refine totalDegree_finsetSum_le fun u _ ↦ (totalDegree_mul _ _).trans ?_
    have hq : ((X u - C a : MvPolynomial (Fin n) (ZMod p)) * (X u - C b)).totalDegree ≤ 2 :=
      (totalDegree_mul _ _).trans (Nat.add_le_add
        ((totalDegree_sub _ _).trans (max_le (totalDegree_X u).le (by simp)))
        ((totalDegree_sub _ _).trans (max_le (totalDegree_X u).le (by simp))))
    exact Nat.add_le_add (by simp) hq
  have hP₀_van : VanishesOnPi ({a, b} : Set (ZMod p)) P₀ := fun x hx ↦ by
    simp only [P₀, eval_sum, eval_mul, eval_sub, eval_C, eval_X]
    refine Finset.sum_eq_zero fun u _ ↦ ?_
    have hxu := hx u
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hxu
    rcases hxu with h | h <;> simp [h]
  let L₁ : MvPolynomial (Fin n) (ZMod p) :=
    L₀ + ∑ u ∈ K, C (c u) * (C (a + b) * X u - C (a * b))
  have hL₁_deg : L₁.totalDegree ≤ 1 := (totalDegree_add _ _).trans (max_le hL₀
    (totalDegree_finsetSum_le fun u _ ↦ (totalDegree_mul _ _).trans (by
      have h1 : (C (a + b) * X u - C (a * b) : MvPolynomial (Fin n) (ZMod p)).totalDegree ≤ 1 :=
        (totalDegree_sub _ _).trans (max_le ((totalDegree_mul _ _).trans
          (by rw [totalDegree_C, zero_add]; exact (totalDegree_X u).le))
          (by simp only [totalDegree_C]; omega))
      simpa using h1)))
  have hsub_eq : P - P₀ =
      ∑ r : Fin k, X (ιI r) * L r + ∑ r : Fin k, X (ιJ r) * M r +
        ∑ r : Fin k, (C (2⁻¹ : ZMod p) * z r) * y r +
        (∑ u ∈ (∅ : Finset (Fin n)), C (c u) * X u ^ 2) + L₁ := by
    have hP₀_split : ∑ u ∈ K, C (c u) * X u ^ 2 - P₀ =
        ∑ u ∈ K, C (c u) * (C (a + b) * X u - C (a * b)) := by
      dsimp only [P₀]; rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      rw [map_add, map_mul]; ring
    calc P - P₀ =
          (∑ r : Fin k, X (ιI r) * L r + ∑ r : Fin k, X (ιJ r) * M r +
            ∑ r : Fin k, (C (2⁻¹ : ZMod p) * z r) * y r) +
            (∑ u ∈ K, C (c u) * X u ^ 2 - P₀) + L₀ := by
          nth_rw 1 [hP_schur]; ring
      _ = _ := by rw [hP₀_split]; simp [L₁]; ring
  have hQ_deg : (P - P₀).totalDegree ≤ 2 :=
    (totalDegree_sub _ _).trans (max_le hP2.le (hP₀_deg.trans hP2.le))
  have hrk_sub : HasPolyRankLe 1 (3 * k + 1) (P - P₀) := by
    simpa using hasPolyRankLe_schur_sum hQ_deg ιI ιJ L M y z hL hM hy hz ∅ c hL₁_deg hsub_eq
  have hrel : relPolyRank 1 (({a, b} : Finset (ZMod p)) : Set (ZMod p)) P ≤ 3 * k + 1 :=
    relPolyRank_le_iff.mpr ⟨P₀, hP₀_deg, by simpa using hP₀_van, hrk_sub⟩
  refine hrel.trans ?_
  have hp_real : (3 : ℝ) ≤ p := by exact_mod_cast hp
  have h1ε : (1 : ℝ) ≤ 1 / ε := (one_le_div hε).mpr hε1
  have hlogp_nn : 0 ≤ Real.log (p : ℝ) := (one_lt_log_of_three_le hp).le.trans' (by norm_num)
  have hlog1ε_nn : 0 ≤ Real.log (1 / ε) := Real.log_nonneg h1ε
  have hK'0 : ((0 : ℕ) : ℝ) ≤
      3 / 4 * (p : ℝ) ^ 2 * ((k : ℝ) * Real.log p + Real.log (1 / ε)) := by
    simpa using mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg (p : ℝ)))
      (add_nonneg (mul_nonneg (Nat.cast_nonneg k) hlogp_nn) hlog1ε_nn)
  simpa using quadThreshold_bound_step2 hp hε hε1 hk hK'0

private lemma card_quad_fiber_le {p : ℕ} [Fact p.Prime] (S : Finset (ZMod p))
    {a : ZMod p} (ha : a ≠ 0) (b v : ZMod p) :
    #{t ∈ S | a * t ^ 2 + b * t = v} ≤ 2 := by
  let q : Polynomial (ZMod p) :=
    Polynomial.C a * Polynomial.X ^ 2 + Polynomial.C b * Polynomial.X - Polynomial.C v
  have hq2 : q.coeff 2 = a := by
    dsimp only [q]; simp
  have hq0 : q ≠ 0 := fun h ↦ ha (by rw [← hq2, h, Polynomial.coeff_zero])
  have hdeg : q.natDegree ≤ 2 := by
    refine (Polynomial.natDegree_sub_le _ _).trans (max_le ?_ (by simp))
    have h1 : (Polynomial.C b * Polynomial.X : Polynomial (ZMod p)).natDegree ≤ 1 := by
      simpa only [pow_one] using Polynomial.natDegree_C_mul_X_pow_le b 1
    exact (Polynomial.natDegree_add_le _ _).trans
      (max_le (Polynomial.natDegree_C_mul_X_pow_le a 2) (h1.trans (by decide)))
  have hsub : {t ∈ S | a * t ^ 2 + b * t = v} ⊆ q.roots.toFinset := fun t ht ↦ by
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hq0, Polynomial.IsRoot]
    simp only [q, Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X, sub_eq_zero]
    exact (Finset.mem_filter.mp ht).2
  exact ((Finset.card_le_card hsub).trans (Multiset.toFinset_card_le _)).trans
    ((Polynomial.card_roots' q).trans hdeg)

private lemma quad_case_S_ge_three {p n k : ℕ} [Fact p.Prime] (hp : 3 ≤ p)
    {S : Finset (ZMod p)} (hS3 : 3 ≤ #S) {s : ZMod p} (hs : s ≠ 0)
    {P : MvPolynomial (Fin n) (ZMod p)} (hP2 : P.totalDegree = 2)
    {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) (hbias : ε ≤ ‖polyBoxAvg S s P‖)
    {ιI ιJ : Fin k → Fin n}
    (L M y z : Fin k → MvPolynomial (Fin n) (ZMod p)) (c : Fin n → ZMod p)
    (L₀ : MvPolynomial (Fin n) (ZMod p))
    (hL : ∀ r, (L r).totalDegree ≤ 1) (hM : ∀ r, (M r).totalDegree ≤ 1)
    (hy : ∀ r, (y r).totalDegree ≤ 1) (hz : ∀ r, (z r).totalDegree ≤ 1) (hL₀ : L₀.totalDegree ≤ 1)
    (hk : (k : ℝ) ≤ 15 * (p : ℝ) ^ 2 * Real.log (2 / ε))
    (hP_schur : P = ∑ r : Fin k, X (ιI r) * L r + ∑ r : Fin k, X (ιJ r) * M r +
      ∑ r : Fin k, (C (2⁻¹ : ZMod p) * z r) * y r +
      ∑ u ∈ Finset.univ \ (Finset.univ.image ιI ∪ Finset.univ.image ιJ), C (c u) * X u ^ 2 + L₀) :
    relPolyRank 1 (S : Set (ZMod p)) P ≤ quadThreshold p ε := by
  classical
  let I : Finset (Fin n) := Finset.univ.image ιI
  let J : Finset (Fin n) := Finset.univ.image ιJ
  let K : Finset (Fin n) := Finset.univ \ (I ∪ J)
  let KSub := {u : Fin n // u ∈ K}
  let IJSub := {v : Fin n // v ∈ Finset.univ \ K}
  let eKIJ : KSub ⊕ IJSub ≃ Fin n :=
    (equivSubPartition Finset.univ K (Finset.subset_univ K)).trans
      (Equiv.subtypeUnivEquiv fun _ ↦ Finset.mem_univ _)
  have hn_card : n = #K + #(Finset.univ \ K) := by
    have hcard := Fintype.card_congr eKIJ
    simpa only [KSub, IJSub, Fintype.card_sum, Fintype.card_coe, Fintype.card_fin] using hcard.symm
  have hS_pos : (0 : ℝ) < (#S : ℝ) := by exact_mod_cast (by omega : 0 < #S)
  have hSinvIJ_nn : 0 ≤ (#S : ℝ)⁻¹ ^ #(Finset.univ \ K) :=
    pow_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) _
  let BK := Fintype.piFinset (fun _ : KSub ↦ S)
  let BIJ := Fintype.piFinset (fun _ : IJSub ↦ S)
  let sliceNorm (xIJ : IJSub → ZMod p) : ℝ :=
    ‖(#S : ℂ)⁻¹ ^ #K * ∑ xK ∈ BK,
      (stdAddChar (N := p) (s * eval (Sum.elim xK xIJ ∘ eKIJ.symm) P) : ℂ)‖
  have hslice_avg : ε ≤ (#S : ℝ)⁻¹ ^ Fintype.card IJSub * ∑ xIJ ∈ BIJ, sliceNorm xIJ := by
    have havg : polyBoxAvg S s P = (#S : ℂ)⁻¹ ^ #(Finset.univ \ K) * ∑ xIJ ∈ BIJ,
        (#S : ℂ)⁻¹ ^ #K * ∑ xK ∈ BK,
          (stdAddChar (N := p) (s * eval (Sum.elim xK xIJ ∘ eKIJ.symm) P) : ℂ) := by
      rw [polyBoxAvg_def, sum_piFinset_equiv eKIJ, Finset.sum_comm]
      nth_rw 1 [hn_card, add_comm]
      rw [pow_add, mul_assoc]; congr 1; rw [Finset.mul_sum]
    refine hbias.trans ?_
    rw [havg, norm_mul, norm_pow, norm_inv, Complex.norm_natCast, Fintype.card_coe]
    exact mul_le_mul_of_nonneg_left (norm_sum_le _ _) hSinvIJ_nn
  obtain ⟨xIJ₀, _, hxIJ₀⟩ := exists_piFinset_ge_of_avg (by omega : 0 < #S) sliceNorm hslice_avg
  choose cL αL hcL using fun r ↦ eval_affine_split eKIJ (hL r) xIJ₀
  choose cM αM hcM using fun r ↦ eval_affine_split eKIJ (hM r) xIJ₀
  choose cy αy hcy using fun r ↦ eval_affine_split eKIJ (hy r) xIJ₀
  choose cz αz hcz using fun r ↦ eval_affine_split eKIJ (hz r) xIJ₀
  choose cL₀ αL₀ hcL₀ using eval_affine_split eKIJ hL₀ xIJ₀
  have hιI_in_IJ (r : Fin k) : ιI r ∈ Finset.univ \ K := by
    rw [Finset.mem_sdiff]
    exact ⟨Finset.mem_univ _, fun hK ↦ (Finset.mem_sdiff.mp hK).2
      (Finset.mem_union_left J (Finset.mem_image_of_mem _ (Finset.mem_univ _)))⟩
  have hιJ_in_IJ (r : Fin k) : ιJ r ∈ Finset.univ \ K := by
    rw [Finset.mem_sdiff]
    exact ⟨Finset.mem_univ _, fun hK ↦ (Finset.mem_sdiff.mp hK).2
      (Finset.mem_union_right I (Finset.mem_image_of_mem _ (Finset.mem_univ _)))⟩
  let xI₀ (r : Fin k) : ZMod p := xIJ₀ ⟨ιI r, hιI_in_IJ r⟩
  let xJ₀ (r : Fin k) : ZMod p := xIJ₀ ⟨ιJ r, hιJ_in_IJ r⟩
  let c_base : ZMod p := cL₀ + (∑ r : Fin k, xI₀ r * cL r) + ∑ r : Fin k, xJ₀ r * cM r
  let b_base (u : KSub) : ZMod p :=
    αL₀ u + (∑ r : Fin k, xI₀ r * αL r u) + ∑ r : Fin k, xJ₀ r * αM r u
  let yVal (xK : KSub → ZMod p) (r : Fin k) : ZMod p := cy r + ∑ u : KSub, αy r u * xK u
  let zVal (xK : KSub → ZMod p) (r : Fin k) : ZMod p := cz r + ∑ u : KSub, αz r u * xK u
  have heval_P (xK : KSub → ZMod p) :
      eval (Sum.elim xK xIJ₀ ∘ eKIJ.symm) P =
        2⁻¹ * (∑ r : Fin k, zVal xK r * yVal xK r) +
          (∑ u : KSub, c u.1 * xK u ^ 2) + (c_base + ∑ u : KSub, b_base u * xK u) := by
    have hxK (u : KSub) : (Sum.elim xK xIJ₀ ∘ eKIJ.symm) u.1 = xK u := by
      have hsym : eKIJ.symm u.1 = Sum.inl u := eKIJ.symm_apply_eq.mpr rfl
      simp [hsym]
    have hxI (r : Fin k) : (Sum.elim xK xIJ₀ ∘ eKIJ.symm) (ιI r) = xI₀ r := by
      have hsym : eKIJ.symm (ιI r) = Sum.inr ⟨ιI r, hιI_in_IJ r⟩ := eKIJ.symm_apply_eq.mpr rfl
      simp [hsym, xI₀]
    have hxJ (r : Fin k) : (Sum.elim xK xIJ₀ ∘ eKIJ.symm) (ιJ r) = xJ₀ r := by
      have hsym : eKIJ.symm (ιJ r) = Sum.inr ⟨ιJ r, hιJ_in_IJ r⟩ := eKIJ.symm_apply_eq.mpr rfl
      simp [hsym, xJ₀]
    nth_rw 1 [hP_schur]
    simp only [eval_add, eval_sum, eval_mul, eval_pow, eval_C, eval_X]
    rw [← Finset.sum_coe_sort K]
    simp only [hxI, hxJ, hcL, hcM, hcL₀]
    have hK_eq : ∑ u : KSub, c u.1 * (Sum.elim xK xIJ₀ ∘ eKIJ.symm) u.1 ^ 2 =
        ∑ u : KSub, c u.1 * xK u ^ 2 :=
      Finset.sum_congr rfl fun u _ ↦ by rw [hxK u]
    have hzy_eq : ∑ r : Fin k,
          2⁻¹ * eval (Sum.elim xK xIJ₀ ∘ eKIJ.symm) (z r) *
            eval (Sum.elim xK xIJ₀ ∘ eKIJ.symm) (y r) =
        2⁻¹ * ∑ r : Fin k, zVal xK r * yVal xK r := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [hcz r xK, hcy r xK, mul_assoc]
    rw [hK_eq, hzy_eq]
    dsimp only [c_base, b_base]
    simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
    rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
        (f := fun r u ↦ xI₀ r * (αL r u * xK u)),
      Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
        (f := fun r u ↦ xJ₀ r * (αM r u * xK u))]
    simp only [← mul_assoc]
    have hxI_mul : ∑ u : KSub, ∑ r : Fin k, xI₀ r * αL r u * xK u =
        ∑ u : KSub, (∑ r : Fin k, xI₀ r * αL r u) * xK u :=
      Finset.sum_congr rfl fun u _ ↦ (Finset.sum_mul Finset.univ _ (xK u)).symm
    have hxJ_mul : ∑ u : KSub, ∑ r : Fin k, xJ₀ r * αM r u * xK u =
        ∑ u : KSub, (∑ r : Fin k, xJ₀ r * αM r u) * xK u :=
      Finset.sum_congr rfl fun u _ ↦ (Finset.sum_mul Finset.univ _ (xK u)).symm
    simp_rw [add_mul, Finset.sum_add_distrib]
    rw [← hxI_mul, ← hxJ_mul]
    abel
  let Ω := Fin k → ZMod p × ZMod p
  let g : Ω → ℂ := fun w ↦ (stdAddChar (N := p) (s * 2⁻¹ * ∑ r : Fin k, (w r).1 * (w r).2) : ℂ)
  have hg1 (w : Ω) : ‖g w‖ = 1 := norm_stdAddChar_eq_one _
  have hl1 : ∑ ξ : Ω, ‖pairFourierCoeff g ξ‖ ≤ (p : ℝ) ^ k := fourier_l1_norm_le g hg1
  let expTerm (ξ : Ω) : ℂ := (#S : ℂ)⁻¹ ^ #K * ∑ xK ∈ BK,
    (stdAddChar (N := p) (s * ∑ u : KSub, c u.1 * xK u ^ 2 +
      s * (c_base + ∑ u : KSub, b_base u * xK u) +
      ∑ r : Fin k, ((ξ r).1 * zVal xK r + (ξ r).2 * yVal xK r)) : ℂ)
  have hslice_fourier :
      (#S : ℂ)⁻¹ ^ #K * ∑ xK ∈ BK,
          (stdAddChar (N := p) (s * eval (Sum.elim xK xIJ₀ ∘ eKIJ.symm) P) : ℂ) =
        ∑ ξ : Ω, pairFourierCoeff g ξ * expTerm ξ := by
    have hpt (xK : KSub → ZMod p) :
        (stdAddChar (N := p) (s * eval (Sum.elim xK xIJ₀ ∘ eKIJ.symm) P) : ℂ) =
          ∑ ξ : Ω, pairFourierCoeff g ξ *
            (stdAddChar (N := p) (s * ∑ u : KSub, c u.1 * xK u ^ 2 +
              s * (c_base + ∑ u : KSub, b_base u * xK u) +
              ∑ r : Fin k, ((ξ r).1 * zVal xK r + (ξ r).2 * yVal xK r)) : ℂ) := by
      let w₀ : Ω := fun r ↦ (zVal xK r, yVal xK r)
      have hquad_part :
          (stdAddChar (N := p) (s * (2⁻¹ * ∑ r : Fin k, zVal xK r * yVal xK r)) : ℂ) = g w₀ := by
        dsimp only [g, w₀]; rw [mul_assoc]
      rw [heval_P, mul_add, mul_add, AddChar.map_add_eq_mul, AddChar.map_add_eq_mul,
        hquad_part, fourier_inversion_pairs g w₀, Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun ξ _ ↦ ?_
      rw [mul_assoc (pairFourierCoeff g ξ), ← AddChar.map_add_eq_mul,
        mul_assoc (pairFourierCoeff g ξ), ← AddChar.map_add_eq_mul]
      congr 2; dsimp only [w₀]; ring
    simp_rw [hpt]; rw [Finset.sum_comm, Finset.mul_sum]
    exact Finset.sum_congr rfl fun ξ _ ↦ by rw [← Finset.mul_sum]; dsimp only [expTerm]; ring
  let K' := K.filter fun u ↦ c u ≠ 0
  have hprod_ξ (ξ : Ω) :
      ‖expTerm ξ‖ ≤ Real.exp (-4 * (#K' : ℝ) / (3 * (p : ℝ) ^ 2)) := by
    let const_ξ : ZMod p := s * c_base + ∑ r : Fin k, ((ξ r).1 * cz r + (ξ r).2 * cy r)
    let β_ξ (u : KSub) : ZMod p :=
      s * b_base u + ∑ r : Fin k, ((ξ r).1 * αz r u + (ξ r).2 * αy r u)
    have hsplit_exp (xK : KSub → ZMod p) :
        s * ∑ u : KSub, c u.1 * xK u ^ 2 + s * (c_base + ∑ u : KSub, b_base u * xK u) +
          ∑ r : Fin k, ((ξ r).1 * zVal xK r + (ξ r).2 * yVal xK r) =
        const_ξ + ∑ u : KSub, (s * c u.1 * xK u ^ 2 + β_ξ u * xK u) := by
      dsimp only [const_ξ, β_ξ, zVal, yVal]
      simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
      rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
          (f := fun r u ↦ (ξ r).1 * (αz r u * xK u)),
        Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
          (f := fun r u ↦ (ξ r).2 * (αy r u * xK u))]
      simp only [← mul_assoc]
      have hz_mul : ∑ u : KSub, ∑ r : Fin k, (ξ r).1 * αz r u * xK u =
          ∑ u : KSub, (∑ r : Fin k, (ξ r).1 * αz r u) * xK u :=
        Finset.sum_congr rfl fun u _ ↦ (Finset.sum_mul Finset.univ _ (xK u)).symm
      have hy_mul : ∑ u : KSub, ∑ r : Fin k, (ξ r).2 * αy r u * xK u =
          ∑ u : KSub, (∑ r : Fin k, (ξ r).2 * αy r u) * xK u :=
        Finset.sum_congr rfl fun u _ ↦ (Finset.sum_mul Finset.univ _ (xK u)).symm
      simp only [add_mul, Finset.sum_add_distrib]
      rw [← hz_mul, ← hy_mul]
      abel
    have hprod_K : expTerm ξ = (stdAddChar (N := p) const_ξ : ℂ) *
        ∏ u : KSub, ((#S : ℂ)⁻¹ * ∑ t ∈ S,
          (stdAddChar (N := p) (s * c u.1 * t ^ 2 + β_ξ u * t) : ℂ)) := by
      have hfactor (xK : KSub → ZMod p) :
          (stdAddChar (N := p) (const_ξ + ∑ u : KSub, (s * c u.1 * xK u ^ 2 + β_ξ u * xK u)) : ℂ) =
            (stdAddChar (N := p) const_ξ : ℂ) *
              ∏ u : KSub, (stdAddChar (N := p) (s * c u.1 * xK u ^ 2 + β_ξ u * xK u) : ℂ) := by
        rw [AddChar.map_add_eq_mul, stdAddChar_sum]
      dsimp only [expTerm]
      simp_rw [hsplit_exp, hfactor, ← Finset.mul_sum]
      have hpi : ∑ xK ∈ BK, ∏ u : KSub,
            (stdAddChar (N := p) (s * c u.1 * xK u ^ 2 + β_ξ u * xK u) : ℂ) =
          ∏ u : KSub, ∑ t ∈ S, (stdAddChar (N := p) (s * c u.1 * t ^ 2 + β_ξ u * t) : ℂ) :=
        Finset.sum_prod_piFinset S fun u t ↦
          (stdAddChar (N := p) (s * c u.1 * t ^ 2 + β_ξ u * t) : ℂ)
      rw [hpi, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_coe]; ring
    rw [hprod_K, norm_mul, norm_stdAddChar_eq_one, one_mul, norm_prod]
    have hfac (u : KSub) :
        ‖(#S : ℂ)⁻¹ * ∑ t ∈ S, (stdAddChar (N := p) (s * c u.1 * t ^ 2 + β_ξ u * t) : ℂ)‖ ≤
          if c u.1 ≠ 0 then Real.exp (-4 / (3 * (p : ℝ) ^ 2)) else 1 := by
      split_ifs with hcu
      · refine norm_finset_avg_stdAddChar_le_exp_of_fiber_le (by omega)
          (fun t ↦ s * c u.1 * t ^ 2 + β_ξ u * t) ?_ fun h2 ↦ by omega
        exact fun v ↦ card_quad_fiber_le S (mul_ne_zero hs hcu) (β_ξ u) v
      · push Not at hcu
        rw [norm_mul, norm_inv, Complex.norm_natCast]
        have hns : ‖∑ t ∈ S, (stdAddChar (N := p) (s * c u.1 * t ^ 2 + β_ξ u * t) : ℂ)‖ ≤
            (#S : ℝ) :=
          (norm_sum_le S _).trans ((Finset.sum_le_card_nsmul S _ 1 fun t _ ↦
            (norm_stdAddChar_eq_one _).le).trans_eq (by rw [nsmul_eq_mul, mul_one]))
        exact (mul_le_mul_of_nonneg_left hns (inv_nonneg.mpr (Nat.cast_nonneg _))).trans_eq
          (inv_mul_cancel₀ hS_pos.ne')
    calc ∏ u : KSub,
          ‖(#S : ℂ)⁻¹ * ∑ t ∈ S, (stdAddChar (N := p) (s * c u.1 * t ^ 2 + β_ξ u * t) : ℂ)‖
        ≤ ∏ u : KSub, (if c u.1 ≠ 0 then Real.exp (-4 / (3 * (p : ℝ) ^ 2)) else 1) :=
          Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun u _ ↦ hfac u
      _ = ∏ _u ∈ (Finset.univ : Finset KSub).filter (fun u ↦ c u.1 ≠ 0),
            Real.exp (-4 / (3 * (p : ℝ) ^ 2)) := by rw [Finset.prod_filter]
      _ = Real.exp (-4 * (#K' : ℝ) / (3 * (p : ℝ) ^ 2)) := by
          have hcardK' : #{u : KSub | c u.1 ≠ 0} = #K' := by
            refine Finset.card_bij (fun u _ ↦ u.1)
              (fun u hu ↦ Finset.mem_filter.mpr ⟨u.2, (Finset.mem_filter.mp hu).2⟩)
              (fun _ _ _ _ h ↦ Subtype.ext h) (fun u hu ↦ ?_)
            exact ⟨⟨u, (Finset.mem_filter.mp hu).1⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hu).2⟩, rfl⟩
          rw [Finset.prod_const, hcardK', ← Real.exp_nat_mul]; congr 1; ring
  have heps_le : ε ≤ (p : ℝ) ^ k * Real.exp (-4 * (#K' : ℝ) / (3 * (p : ℝ) ^ 2)) := by
    calc ε ≤ sliceNorm xIJ₀ := hxIJ₀
      _ = ‖∑ ξ : Ω, pairFourierCoeff g ξ * expTerm ξ‖ := by
          dsimp only [sliceNorm]; rw [hslice_fourier]
      _ ≤ ∑ ξ : Ω, ‖pairFourierCoeff g ξ * expTerm ξ‖ := norm_sum_le _ _
      _ ≤ ∑ ξ : Ω, ‖pairFourierCoeff g ξ‖ * Real.exp (-4 * (#K' : ℝ) / (3 * (p : ℝ) ^ 2)) := by
          refine Finset.sum_le_sum fun ξ _ ↦ ?_
          rw [norm_mul]; exact mul_le_mul_of_nonneg_left (hprod_ξ ξ) (norm_nonneg _)
      _ = (∑ ξ : Ω, ‖pairFourierCoeff g ξ‖) * Real.exp (-4 * (#K' : ℝ) / (3 * (p : ℝ) ^ 2)) :=
          (Finset.sum_mul _ _ _).symm
      _ ≤ (p : ℝ) ^ k * Real.exp (-4 * (#K' : ℝ) / (3 * (p : ℝ) ^ 2)) :=
          mul_le_mul_of_nonneg_right hl1 (Real.exp_pos _).le
  have hK'_real : (#K' : ℝ) ≤ 3 / 4 * (p : ℝ) ^ 2 * (k * Real.log p + Real.log (1 / ε)) := by
    have hexp_pos : 0 < Real.exp (4 * (#K' : ℝ) / (3 * (p : ℝ) ^ 2)) := Real.exp_pos _
    have hmul : Real.exp (4 * (#K' : ℝ) / (3 * (p : ℝ) ^ 2)) ≤ (p : ℝ) ^ k * (1 / ε) := by
      have h1 := mul_le_mul_of_nonneg_right heps_le hexp_pos.le
      rw [mul_assoc, ← Real.exp_add,
        show -4 * (#K' : ℝ) / (3 * (p : ℝ) ^ 2) + 4 * (#K' : ℝ) / (3 * (p : ℝ) ^ 2) = 0 by ring,
        Real.exp_zero, mul_one] at h1
      have h2 := mul_le_mul_of_nonneg_left h1 (inv_pos.mpr hε).le
      rw [← mul_assoc, inv_mul_cancel₀ hε.ne', one_mul] at h2
      simpa [one_div, mul_comm] using h2
    have hlog := Real.log_le_log hexp_pos hmul
    rw [Real.log_exp, Real.log_mul (by positivity) (by positivity), Real.log_pow] at hlog
    rw [div_le_iff₀ (by positivity)] at hlog
    linarith
  have hP_K' : P = ∑ r : Fin k, X (ιI r) * L r + ∑ r : Fin k, X (ιJ r) * M r +
      ∑ r : Fin k, (C (2⁻¹ : ZMod p) * z r) * y r +
      ∑ u ∈ K', C (c u) * X u ^ 2 + L₀ := by
    nth_rw 1 [hP_schur]
    have hfilt : ∑ u ∈ K, C (c u) * X u ^ 2 = ∑ u ∈ K', C (c u) * X u ^ 2 := by
      symm
      exact Finset.sum_subset (Finset.filter_subset _ K) fun u hu hnu ↦ by
        have hc0 : c u = 0 := by
          by_contra hc; exact hnu (Finset.mem_filter.mpr ⟨hu, hc⟩)
        simp [hc0]
    rw [hfilt]
  have hrk_P : HasPolyRankLe 1 (3 * k + #K' + 1) P :=
    hasPolyRankLe_schur_sum hP2.le ιI ιJ L M y z hL hM hy hz K' c hL₀ hP_K'
  refine (relPolyRank_le_polyRank 1 (S : Set (ZMod p)) P).trans
    ((polyRank_le_iff.mpr hrk_P).trans ?_)
  exact quadThreshold_bound_step2 hp hε hε1 hk hK'_real

end Step4Cases

section QuadEquidist

/-- Restricted-alphabet quadratic equidistribution theorem (`thm:poly-rank-quad-equidist`):
for an odd prime `p ≥ 3`, an alphabet `S ⊆ ZMod p` with `2 ≤ #S`, a quadratic polynomial
`P` (`P.totalDegree ≤ 2`), and a nonzero frequency `s ≠ 0`, any Fourier bias
`ε ≤ ‖polyBoxAvg S s P‖` (`0 < ε`) forces
`relPolyRank 1 (S : Set (ZMod p)) P ≤ quadThreshold p ε`. -/
theorem relPolyRank_one_quad_le_of_bias {p n : ℕ} [Fact p.Prime] (hp : 3 ≤ p)
    {S : Finset (ZMod p)} (hS : 2 ≤ #S) {s : ZMod p} (hs : s ≠ 0)
    {P : MvPolynomial (Fin n) (ZMod p)} (hP : P.totalDegree ≤ 2)
    {ε : ℝ} (hε : 0 < ε) (hbias : ε ≤ ‖polyBoxAvg S s P‖) :
    relPolyRank 1 (S : Set (ZMod p)) P ≤ quadThreshold p ε := by
  have hε1 : ε ≤ 1 := hbias.trans (norm_polyBoxAvg_le_one S s P)
  by_cases hP1 : P.totalDegree ≤ 1
  · exact (relPolyRank_le_polyRank 1 (S : Set (ZMod p)) P).trans
      ((polyRank_le_one_of_totalDegree_le hP1).trans (one_le_quadThreshold_of_le_one hp hε hε1))
  have hP2 : P.totalDegree = 2 := by omega
  obtain ⟨k, ιI, ιJ, hιI, hιJ, hdisj, hdet, hmax⟩ := exists_max_offDiagBlock (quadMatrix P)
  have hk_bound := step2_k_bound hp hS hs hP hε hbias hιI hιJ hdisj hdet
  obtain ⟨L, M, y, z, c, L₀, hL, hM, hy, hz, _, _, hL₀, _, hP_schur⟩ :=
    quad_schur_decomposition hp hP hιI hιJ hdisj hdet hmax
  rcases eq_or_lt_of_le hS with hS2 | hS3
  · exact quad_case_S_eq_two hp hS2.symm hP2 hε hε1 L M y z c L₀ hL hM hy hz hL₀
      hk_bound hP_schur
  · exact quad_case_S_ge_three hp hS3 hs hP2 hε hε1 hbias L M y z c L₀
      hL hM hy hz hL₀ hk_bound hP_schur

end QuadEquidist

section Witnesses

/-- Concrete joint non-vacuity witness on `ZMod 3` and `S = {0, 1}`: `P = X 0 * X 1`
satisfies `relPolyRank 1 {0, 1} P = 1`, `‖polyBoxAvg {0, 1} 1 P‖ = Real.sqrt 7 / 4`, and
`relPolyRank 1 {0, 1} P ≤ quadThreshold 3 (Real.sqrt 7 / 4)`. -/
theorem relPolyRank_one_X0_mul_X1_zmod3_witness :
    relPolyRank 1 ({0, 1} : Set (ZMod 3)) (X 0 * X 1 : MvPolynomial (Fin 2) (ZMod 3)) = 1 ∧
      ‖polyBoxAvg ({0, 1} : Finset (ZMod 3)) 1 (X 0 * X 1 : MvPolynomial (Fin 2) (ZMod 3))‖ =
        Real.sqrt 7 / 4 ∧
      relPolyRank 1 ({0, 1} : Set (ZMod 3)) (X 0 * X 1 : MvPolynomial (Fin 2) (ZMod 3)) ≤
        quadThreshold 3 (Real.sqrt 7 / 4) := by
  let S : Finset (ZMod 3) := {0, 1}
  let P : MvPolynomial (Fin 2) (ZMod 3) := X 0 * X 1
  have hS : 2 ≤ #S := by decide
  have hs : (1 : ZMod 3) ≠ 0 := by decide
  have hP_deg : P.totalDegree ≤ 2 :=
    (totalDegree_mul _ _).trans (Nat.add_le_add (totalDegree_X 0).le (totalDegree_X 1).le)
  have hrk : relPolyRank 1 (S : Set (ZMod 3)) P = 1 := by
    have hprod : HasPolyProductRank 1 P :=
      (hasPolyProductRank_X le_rfl 0).mul (hasPolyProductRank_X le_rfl 1)
    have hle1 : relPolyRank 1 (S : Set (ZMod 3)) P ≤ 1 := by
      refine (relPolyRank_le_polyRank 1 (S : Set (ZMod 3)) P).trans (polyRank_le_iff.mpr ?_)
      rw [hasPolyRankLe_of_ne_zero one_ne_zero]
      exact ⟨fun _ ↦ P, fun _ ↦ ⟨hprod, le_rfl⟩, by simp⟩
    have hne0 : relPolyRank 1 (S : Set (ZMod 3)) P ≠ 0 := by
      intro h0
      obtain ⟨P₀, _, hvan, hrk0⟩ :=
        hasRelPolyRankLe_def 1 (S : Set (ZMod 3)) 0 P ▸
          (h0 ▸ hasRelPolyRankLe_relPolyRank 1 (S : Set (ZMod 3)) P)
      rw [hasPolyRankLe_zero_right_iff, sub_eq_zero] at hrk0
      have h1 : eval (fun _ : Fin 2 ↦ (1 : ZMod 3)) P = 0 := by
        rw [hrk0]; exact hvan (fun _ ↦ 1) (fun _ ↦ by simp [S])
      simp [P] at h1
    omega
  have hbias_eq : ‖polyBoxAvg S 1 P‖ = Real.sqrt 7 / 4 := by
    have hne1 : (stdAddChar (N := 3)) ≠ 1 := fun h ↦
      injective_stdAddChar.ne (by decide : (1 : ZMod 3) ≠ 0)
        (by simpa using DFunLike.congr_fun h 1)
    have hsum3 :
        (stdAddChar (N := 3) 0 : ℂ) + stdAddChar (N := 3) 1 + stdAddChar (N := 3) 2 = 0 := by
      have h0 : ∑ i : ZMod 3, (stdAddChar (N := 3) i : ℂ) = 0 :=
        AddChar.sum_eq_zero_of_ne_one hne1
      have huniv : (Finset.univ : Finset (ZMod 3)) = {0, 1, 2} := by decide
      have h01' : (0 : ZMod 3) ∉ ({1, 2} : Finset (ZMod 3)) := by decide
      have h12' : (1 : ZMod 3) ∉ ({2} : Finset (ZMod 3)) := by decide
      rw [huniv, Finset.sum_insert h01', Finset.sum_insert h12', Finset.sum_singleton,
        ← add_assoc] at h0
      exact h0
    have h12 : (stdAddChar (N := 3) 1 : ℂ) + stdAddChar (N := 3) 2 = -1 := by
      have hz0 : (stdAddChar (N := 3) 0 : ℂ) = 1 := AddChar.map_zero_eq_one _
      rw [hz0] at hsum3; linear_combination hsum3
    have hbox : polyBoxAvg S 1 P = (4 : ℂ)⁻¹ * (3 + (stdAddChar (N := 3) 1 : ℂ)) := by
      have hcardS : (#S : ℂ) = 2 := by norm_num [S]
      have hpi : Fintype.piFinset (fun _ : Fin 2 ↦ S) =
          {fun _ ↦ 0, Fin.cons 0 (fun _ ↦ 1), Fin.cons 1 (fun _ ↦ 0), fun _ ↦ 1} := by decide
      rw [polyBoxAvg_def, hcardS, hpi]
      have hsum4 : ∑ x ∈ ({fun _ ↦ 0, Fin.cons 0 (fun _ ↦ 1), Fin.cons 1 (fun _ ↦ 0),
            fun _ ↦ 1} : Finset (Fin 2 → ZMod 3)), (stdAddChar (N := 3) (1 * eval x P) : ℂ) =
          3 + (stdAddChar (N := 3) 1 : ℂ) := by
        rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide),
          Finset.sum_insert (by decide), Finset.sum_singleton]
        simp only [P, eval_mul, eval_X, Fin.cons_zero, Fin.cons_one,
          mul_zero, mul_one, AddChar.map_zero_eq_one]
        ring
      rw [hsum4]; norm_num
    have hsq : ‖(3 : ℂ) + stdAddChar (N := 3) 1‖ ^ 2 = 7 := by
      have hc : starRingEnd ℂ ((3 : ℂ) + stdAddChar (N := 3) 1) =
          3 + (stdAddChar (N := 3) 2 : ℂ) := by
        rw [map_add, map_ofNat, conj_stdAddChar, show -(1 : ZMod 3) = 2 by decide]
      have hnorm : ((3 : ℂ) + stdAddChar (N := 3) 1) *
          starRingEnd ℂ ((3 : ℂ) + stdAddChar (N := 3) 1) = (7 : ℂ) := by
        have hmul12 : (stdAddChar (N := 3) 1 : ℂ) * stdAddChar (N := 3) 2 = 1 := by
          rw [← AddChar.map_add_eq_mul, show (1 : ZMod 3) + 2 = 0 by decide,
            AddChar.map_zero_eq_one]
        rw [hc]
        linear_combination 3 * h12 + hmul12
      have h7 : ((‖(3 : ℂ) + stdAddChar (N := 3) 1‖ ^ 2 : ℝ) : ℂ) = 7 := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_eq_conj_mul_self, mul_comm, hnorm]
      exact_mod_cast h7
    have hnorm3 : ‖(3 : ℂ) + stdAddChar (N := 3) 1‖ = Real.sqrt 7 := by
      have h := congrArg Real.sqrt hsq
      rwa [Real.sqrt_sq (norm_nonneg _)] at h
    rw [hbox, norm_mul, norm_inv, Complex.norm_ofNat, hnorm3]; ring
  have hsqrt_pos : 0 < Real.sqrt 7 / 4 := by positivity
  refine ⟨by simpa [S, P] using hrk, by simpa [S, P] using hbias_eq, ?_⟩
  simpa [S, P] using relPolyRank_one_quad_le_of_bias (by decide : 3 ≤ 3) hS hs hP_deg
    hsqrt_pos hbias_eq.ge

end Witnesses

end ZMod
