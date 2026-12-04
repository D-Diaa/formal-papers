module

public import PaperLib.NumberTheory.ContinuedFractions.BoundedPartialQuotients.PressureCutset

import Mathlib.NumberTheory.Real.Irrational

/-!
# Full-Dimension Limit of Bounded Partial Quotient Sets and Jarník's Theorem

This module proves that the Hausdorff dimension `δ_A = boundedCFDim A = dimH (boundedCFSetInf A)`
converges to `1` at the explicit quantitative rate `O(1 / A)` as `A → ∞`, and deduces Jarník's
theorem that the set of badly approximable real numbers has Hausdorff dimension `1` in every
nonempty open interval.

The quantitative lower bound is proved by evaluating the truncated Gauss–Kuzmin–Wirsing transfer
operator `L_{A, t}` on the Gauss invariant density `h(x) = (1 + x)⁻¹`: for `t ∈ (0, 1)` and
`A ≥ 2 + 3 / (1 - t)`, a telescoping calculation yields `L_{A, t} h ≥ h` pointwise on `[0, 1]`,
which iterates to `1 ≤ Z_n(t)` for all `n` and hence `P_A(t) ≥ 0` and `t ≤ δ_A`.

## Main declarations

- `PaperLib.GenContFract.boundedCFDim_mono`
- `PaperLib.GenContFract.one_sub_three_div_sub_two_le_boundedCFDim`
- `PaperLib.GenContFract.one_sub_six_div_le_boundedCFDim`
- `PaperLib.GenContFract.tendsto_boundedCFDim_one`
- `PaperLib.GenContFract.tendsto_dimH_boundedCFSetInf_one`
- `PaperLib.GenContFract.tendsto_dimH_boundedCFSet_one`
- `PaperLib.GenContFract.dimH_badlyApproximable_inter_Ioo`
- `PaperLib.GenContFract.dimH_badlyApproximable`
-/

public section

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal NNReal

namespace PaperLib.GenContFract

open _root_.GenContFract

/-! ### Truncated Gauss Transfer Operator and Quantitative Lower Bound -/

section TransferOperator

/-- Denominator `q(w) + q'(w) x` of the continued-fraction Möbius branch `cfBranch w`. -/
private def branchDen (w : List ℕ) (x : ℝ) : ℝ :=
  (wordDen w : ℝ) + (wordDenPrev w : ℝ) * x

/-- Truncated Gauss–Kuzmin–Wirsing transfer operator `L_{A, t}` on functions `ℝ → ℝ`. -/
private noncomputable def truncGaussOp (A : ℕ) (t : ℝ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∑ a ∈ Finset.Icc 1 A, ((a : ℝ) + x) ^ (-2 * t) * f (1 / ((a : ℝ) + x))

/-- The Gauss invariant density `h(x) = (1 + x)⁻¹`. -/
private noncomputable def gaussDensity (x : ℝ) : ℝ :=
  (1 + x)⁻¹

private lemma branchDen_nil (x : ℝ) : branchDen [] x = 1 := by
  simp [branchDen]

private lemma branchDen_zero (w : List ℕ) : branchDen w 0 = (wordDen w : ℝ) := by
  simp [branchDen]

private lemma branchDen_pos {w : List ℕ} (hw : ∀ a ∈ w, 1 ≤ a) {x : ℝ} (hx : 0 ≤ x) :
    0 < branchDen w x := by
  have h1 : (0 : ℝ) < wordDen w := Nat.cast_pos.mpr (wordDen_pos hw)
  have h2 : (0 : ℝ) ≤ (wordDenPrev w : ℝ) * x := mul_nonneg (Nat.cast_nonneg _) hx
  dsimp [branchDen]
  linarith

private lemma branchDen_append_singleton (u : List ℕ) {a : ℕ} (ha : 1 ≤ a) {x : ℝ} (hx : 0 ≤ x) :
    branchDen (u ++ [a]) x = branchDen u (1 / ((a : ℝ) + x)) * ((a : ℝ) + x) := by
  have hax : (a : ℝ) + x ≠ 0 := by positivity
  simp only [branchDen, wordDen_append_singleton, wordDenPrev_append_singleton, Nat.cast_add,
    Nat.cast_mul]
  field_simp [hax]
  ring

private lemma truncGaussOp_iterate_eq (A : ℕ) (t : ℝ) (f : ℝ → ℝ) (n : ℕ) :
    ∀ x : ℝ, 0 ≤ x →
      (truncGaussOp A t)^[n] f x =
        ∑ w ∈ admissibleWordsOfLength A n,
          (branchDen w x) ^ (-2 * t) * f (cfBranch w x) := by
  induction n with
  | zero =>
    intro x _
    rw [Function.iterate_zero_apply, admissibleWordsOfLength_def]
    simp [branchDen_nil, cfBranch_nil]
  | succ n ih =>
    intro x hx
    rw [Function.iterate_succ_apply', truncGaussOp]
    have hstep :
        ∑ a ∈ Finset.Icc 1 A,
          ((a : ℝ) + x) ^ (-2 * t) * ((truncGaussOp A t)^[n] f (1 / ((a : ℝ) + x))) =
        ∑ a ∈ Finset.Icc 1 A, ∑ u ∈ admissibleWordsOfLength A n,
          (branchDen (u ++ [a]) x) ^ (-2 * t) * f (cfBranch (u ++ [a]) x) := by
      refine Finset.sum_congr rfl fun a ha ↦ ?_
      have ha1 : 1 ≤ a := (Finset.mem_Icc.mp ha).1
      have hax_pos : (0 : ℝ) < (a : ℝ) + x := by positivity
      have hinv_nonneg : 0 ≤ 1 / ((a : ℝ) + x) := by positivity
      rw [ih (1 / ((a : ℝ) + x)) hinv_nonneg, Finset.mul_sum]
      refine Finset.sum_congr rfl fun u hu ↦ ?_
      have hu_adm : IsAdmissibleWord A u := (mem_admissibleWordsOfLength_iff.mp hu).1
      have hden_pos : 0 < branchDen u (1 / ((a : ℝ) + x)) :=
        branchDen_pos hu_adm.one_le hinv_nonneg
      rw [branchDen_append_singleton u ha1 hx,
        Real.mul_rpow hden_pos.le hax_pos.le,
        cfBranch_append (by simp [ha1]) (by linarith : (-1 / 2 : ℝ) < x),
        cfBranch_singleton]
      ring
    rw [hstep, ← Finset.sum_product']
    refine Finset.sum_nbij (fun p : ℕ × List ℕ ↦ p.2 ++ [p.1]) ?_ ?_ ?_ ?_
    · intro p hp
      rcases Finset.mem_product.mp hp with ⟨ha, hu⟩
      rw [Finset.mem_Icc] at ha
      rw [mem_admissibleWordsOfLength_iff] at hu ⊢
      exact ⟨isAdmissibleWord_append.mpr ⟨hu.1, isAdmissibleWord_singleton.mpr ha⟩, by
        simp [hu.2]⟩
    · intro p₁ _ p₂ _ heq
      have hlen : p₁.2.length = p₂.2.length := by
        have h := congrArg List.length heq
        simp only [List.length_append, List.length_singleton] at h
        omega
      have hsplit := List.append_inj heq hlen
      exact Prod.ext (List.singleton_injective hsplit.2) hsplit.1
    · intro w hw
      rw [Finset.mem_coe, mem_admissibleWordsOfLength_iff] at hw
      have hne : w ≠ [] := by
        intro h
        simp [h] at hw
      refine ⟨(w.getLast hne, w.dropLast), ?_, ?_⟩
      · rw [Finset.mem_coe, Finset.mem_product, Finset.mem_Icc, mem_admissibleWordsOfLength_iff]
        refine ⟨isAdmissibleWord_iff.mp hw.1 _ (List.getLast_mem hne), hw.1.dropLast, ?_⟩
        rw [List.length_dropLast, hw.2, Nat.add_sub_cancel]
      · exact List.dropLast_append_getLast hne
    · intro p _
      rfl

private lemma truncGaussOp_mono {A : ℕ} {t : ℝ} {g f : ℝ → ℝ}
    (hgf : ∀ y ∈ Icc (0 : ℝ) 1, g y ≤ f y) :
    ∀ x ∈ Icc (0 : ℝ) 1, truncGaussOp A t g x ≤ truncGaussOp A t f x := by
  intro x hx
  refine Finset.sum_le_sum fun a ha ↦ ?_
  have ha1 : 1 ≤ a := (Finset.mem_Icc.mp ha).1
  have hax : (1 : ℝ) ≤ (a : ℝ) + x := by
    have : (1 : ℝ) ≤ (a : ℝ) := Nat.one_le_cast.mpr ha1
    linarith [hx.1]
  have hmem : 1 / ((a : ℝ) + x) ∈ Icc (0 : ℝ) 1 :=
    ⟨by positivity, (div_le_one (by positivity)).mpr hax⟩
  exact mul_le_mul_of_nonneg_left (hgf _ hmem) (Real.rpow_nonneg (by positivity) _)

private lemma truncGaussOp_iterate_mono {A : ℕ} {t : ℝ} {f : ℝ → ℝ}
    (hf : ∀ x ∈ Icc (0 : ℝ) 1, f x ≤ truncGaussOp A t f x) (n : ℕ) :
    ∀ x ∈ Icc (0 : ℝ) 1, f x ≤ (truncGaussOp A t)^[n] f x := by
  induction n with
  | zero =>
    intro x _
    simp
  | succ n ih =>
    intro x hx
    rw [Function.iterate_succ_apply']
    exact (hf x hx).trans (truncGaussOp_mono ih x hx)

private lemma gaussDensity_term_eq {a : ℕ} (ha : 1 ≤ a) {x : ℝ} (hx : 0 ≤ x) :
    ((a : ℝ) + x) ^ (-2 : ℝ) * gaussDensity (1 / ((a : ℝ) + x)) =
      1 / ((a : ℝ) + x) - 1 / ((a : ℝ) + x + 1) := by
  have hax : (0 : ℝ) < (a : ℝ) + x := by positivity
  have hax1 : (0 : ℝ) < (a : ℝ) + x + 1 := by positivity
  have hpow : ((a : ℝ) + x) ^ (-2 : ℝ) = (((a : ℝ) + x) ^ 2)⁻¹ := by
    rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hax.le, Real.rpow_natCast]
  rw [hpow, gaussDensity]
  field_simp [hax.ne', hax1.ne']
  ring

private lemma sum_telescope_Icc_two (A : ℕ) (hA : 1 ≤ A) {x : ℝ} :
    ∑ a ∈ Finset.Icc 2 A, (1 / ((a : ℝ) + x) - 1 / ((a : ℝ) + x + 1)) =
      1 / (2 + x) - 1 / ((A : ℝ) + 1 + x) := by
  induction A, hA using Nat.le_induction with
  | base =>
    simp only [Finset.Icc_eq_empty (by decide : ¬(2 ≤ 1)), Finset.sum_empty, Nat.cast_one]
    ring
  | succ k hk ih =>
    have hsplit : Finset.Icc 2 (k + 1) = insert (k + 1) (Finset.Icc 2 k) := by
      ext m
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnotmem : k + 1 ∉ Finset.Icc 2 k := by
      simp
    rw [hsplit, Finset.sum_insert hnotmem, ih]
    push_cast
    ring

private lemma one_lt_two_mul_log_two : (1 : ℝ) < 2 * Real.log 2 := by
  have h1 : -(1 / 2 : ℝ) + 1 < Real.exp (-(1 / 2 : ℝ)) :=
    Real.add_one_lt_exp (by norm_num)
  have h2 : Real.exp (1 / 2) < 2 := by
    rw [Real.exp_neg] at h1
    have hpos : (0 : ℝ) < Real.exp (1 / 2) := Real.exp_pos _
    have hmul : (1 / 2 : ℝ) * Real.exp (1 / 2) < (Real.exp (1 / 2))⁻¹ * Real.exp (1 / 2) :=
      mul_lt_mul_of_pos_right (by linarith) hpos
    rw [inv_mul_cancel₀ hpos.ne'] at hmul
    linarith
  have h3 : (1 / 2 : ℝ) < Real.log 2 := by
    simpa [Real.log_exp] using Real.log_lt_log (Real.exp_pos _) h2
  linarith

private lemma gaussDensity_le_truncGaussOp {A : ℕ} (hA : 2 ≤ A) {t : ℝ}
    (ht1 : t < 1) (hcond : 3 + 3 / (1 - t) ≤ (A : ℝ) + 1) :
    ∀ x ∈ Icc (0 : ℝ) 1, gaussDensity x ≤ truncGaussOp A t gaussDensity x := by
  intro x hx
  set ε : ℝ := 1 - t with hε_def
  have hε : 0 < ε := sub_pos.mpr ht1
  set c : ℝ := (2 : ℝ) ^ (2 * ε)
  have hc_pos : 0 < c := by positivity
  have hc_sub_ge : ε ≤ c - 1 := by
    have h2 : (2 : ℝ) ^ (2 * ε) = Real.exp (2 * ε * Real.log 2) := by
      rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
      ring_nf
    have hexp : 2 * ε * Real.log 2 + 1 ≤ Real.exp (2 * ε * Real.log 2) :=
      Real.add_one_le_exp _
    have hlog : ε ≤ 2 * ε * Real.log 2 := by
      nlinarith [one_lt_two_mul_log_two]
    linarith
  have hterm : ∀ a : ℕ, 1 ≤ a →
      ((a : ℝ) + x) ^ (-2 * t) * gaussDensity (1 / ((a : ℝ) + x)) =
        ((a : ℝ) + x) ^ (2 * ε) * (1 / ((a : ℝ) + x) - 1 / ((a : ℝ) + x + 1)) := by
    intro a ha
    have haR : (0 : ℝ) < (a : ℝ) := Nat.cast_pos.mpr ha
    have hax : (0 : ℝ) < (a : ℝ) + x := by linarith [hx.1]
    have hexp : (-2 * t : ℝ) = 2 * ε + (-2 : ℝ) := by
      rw [hε_def]
      ring
    rw [hexp, Real.rpow_add hax, mul_assoc, gaussDensity_term_eq ha hx.1]
  have hdiff_nonneg : ∀ a : ℕ, 1 ≤ a →
      0 ≤ 1 / ((a : ℝ) + x) - 1 / ((a : ℝ) + x + 1) := by
    intro a ha
    have haR : (0 : ℝ) < (a : ℝ) := Nat.cast_pos.mpr ha
    have hax : (0 : ℝ) < (a : ℝ) + x := by linarith [hx.1]
    have hax1 : (0 : ℝ) < (a : ℝ) + x + 1 := by linarith
    rw [sub_nonneg, one_div_le_one_div hax1 hax]
    linarith
  have hsplit : Finset.Icc 1 A = insert 1 (Finset.Icc 2 A) := by
    ext m
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  have h1_notmem : (1 : ℕ) ∉ Finset.Icc 2 A := by simp
  have hlower1 :
      1 / (1 + x) - 1 / (2 + x) ≤
        ((1 : ℝ) + x) ^ (-2 * t) * gaussDensity (1 / ((1 : ℝ) + x)) := by
    have h1 := hterm 1 le_rfl
    push_cast at h1
    rw [h1]
    have hpow : (1 : ℝ) ≤ ((1 : ℝ) + x) ^ (2 * ε) :=
      Real.one_le_rpow (by linarith [hx.1]) (by linarith)
    have hd := hdiff_nonneg 1 le_rfl
    push_cast at hd
    have h12 : (1 : ℝ) + x + 1 = 2 + x := by ring
    rw [h12] at hd ⊢
    nlinarith
  have hlower2 :
      c * (1 / (2 + x) - 1 / ((A : ℝ) + 1 + x)) ≤
        ∑ a ∈ Finset.Icc 2 A, ((a : ℝ) + x) ^ (-2 * t) * gaussDensity (1 / ((a : ℝ) + x)) := by
    rw [← sum_telescope_Icc_two A (by omega), Finset.mul_sum]
    refine Finset.sum_le_sum fun a ha ↦ ?_
    have ha2 : 2 ≤ a := (Finset.mem_Icc.mp ha).1
    rw [hterm a (by omega)]
    have hpow : c ≤ ((a : ℝ) + x) ^ (2 * ε) := by
      have ha_cast : (2 : ℝ) ≤ (a : ℝ) := Nat.ofNat_le_cast.mpr ha2
      exact Real.rpow_le_rpow (by norm_num) (by linarith [hx.1]) (by linarith)
    exact mul_le_mul_of_nonneg_right hpow (hdiff_nonneg a (by omega))
  have hsum :
      gaussDensity x + (c - 1) / (2 + x) - c / ((A : ℝ) + 1 + x) ≤
        truncGaussOp A t gaussDensity x := by
    rw [truncGaussOp, hsplit, Finset.sum_insert h1_notmem]
    have halg :
        gaussDensity x + (c - 1) / (2 + x) - c / ((A : ℝ) + 1 + x) =
          (1 / (1 + x) - 1 / (2 + x)) + c * (1 / (2 + x) - 1 / ((A : ℝ) + 1 + x)) := by
      rw [gaussDensity, one_div]
      ring
    rw [halg]
    exact add_le_add (by simpa using hlower1) hlower2
  have hterm_ge : 0 ≤ (c - 1) / (2 + x) - c / ((A : ℝ) + 1 + x) := by
    have h2x_pos : (0 : ℝ) < 2 + x := by linarith [hx.1]
    have h2x_le : 2 + x ≤ 3 := by linarith [hx.2]
    have hA1_pos : (0 : ℝ) < (A : ℝ) + 1 := by positivity
    have hstep1 : (c - 1) / 3 ≤ (c - 1) / (2 + x) :=
      div_le_div_of_nonneg_left (by linarith) h2x_pos h2x_le
    have hstep2 : c / ((A : ℝ) + 1 + x) ≤ c / ((A : ℝ) + 1) :=
      div_le_div_of_nonneg_left hc_pos.le hA1_pos (by linarith [hx.1])
    have hstep3 : c / ((A : ℝ) + 1) ≤ (c - 1) / 3 := by
      rw [div_le_div_iff₀ hA1_pos (by norm_num : (0 : ℝ) < 3)]
      have hprod : (c - 1) * (3 + 3 / ε) ≤ (c - 1) * ((A : ℝ) + 1) :=
        mul_le_mul_of_nonneg_left hcond (by linarith)
      have hdiv : (1 : ℝ) ≤ (c - 1) / ε := (one_le_div hε).mpr hc_sub_ge
      have h3c : 3 * c ≤ (c - 1) * (3 + 3 / ε) := by
        have : (c - 1) * (3 + 3 / ε) = 3 * (c - 1) + 3 * ((c - 1) / ε) := by ring
        linarith
      linarith
    linarith
  linarith

private lemma le_boundedCFDim_of_transfer_cond {A : ℕ} (hA : 2 ≤ A) {t : ℝ}
    (ht0 : 0 < t) (ht1 : t < 1) (hcond : 3 + 3 / (1 - t) ≤ (A : ℝ) + 1) :
    t ≤ boundedCFDim A := by
  have hone_le_Z : ∀ n : ℕ, 1 ≤ bpqPartitionSum A n t := by
    intro n
    have hiter := truncGaussOp_iterate_mono
      (gaussDensity_le_truncGaussOp hA ht1 hcond) n 0 ⟨le_rfl, zero_le_one⟩
    rw [truncGaussOp_iterate_eq A t gaussDensity n 0 le_rfl] at hiter
    have hg0 : gaussDensity 0 = 1 := by simp [gaussDensity]
    rw [hg0] at hiter
    rw [bpqPartitionSum_def]
    refine hiter.trans (Finset.sum_le_sum fun w hw ↦ ?_)
    have hw_adm : IsAdmissibleWord A w := (mem_admissibleWordsOfLength_iff.mp hw).1
    rw [branchDen_zero]
    have hcf_nonneg : 0 ≤ cfBranch w 0 :=
      (cfBranch_mapsTo_Icc_zero_one hw_adm.one_le ⟨le_rfl, zero_le_one⟩).1
    have hgd_le : gaussDensity (cfBranch w 0) ≤ 1 := by
      rw [gaussDensity]
      exact inv_le_one_of_one_le₀ (by linarith)
    have hpow_nonneg : 0 ≤ (wordDen w : ℝ) ^ (-2 * t) :=
      Real.rpow_nonneg (Nat.cast_nonneg _) _
    nlinarith
  have hP_nonneg : 0 ≤ bpqPressure A t := by
    refine ge_of_tendsto (tendsto_bpqPressure (by omega) ht0.le) ?_
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with n _
    exact div_nonneg (Real.log_nonneg (hone_le_Z n)) (Nat.cast_nonneg n)
  by_contra hlt
  push Not at hlt
  have hlip := (bpqPressure_lipschitz_bounds (by omega : 1 ≤ A)
    (boundedCFDim_pos hA).le hlt.le).2
  rw [bpqPressure_boundedCFDim hA, sub_zero] at hlip
  have hneg : -(t - boundedCFDim A) * Real.log 2 < 0 := by
    have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
    nlinarith
  linarith

/-- Monotonicity of the Hausdorff dimension `boundedCFDim A` in the alphabet bound `A`. -/
theorem boundedCFDim_mono {A₁ A₂ : ℕ} (hA : A₁ ≤ A₂) :
    boundedCFDim A₁ ≤ boundedCFDim A₂ := by
  rw [boundedCFDim_def, boundedCFDim_def]
  exact ENNReal.toReal_mono
    (by
      rw [dimH_boundedCFSetInf_eq_ofReal]
      exact ENNReal.ofReal_ne_top)
    (dimH_mono (boundedCFSetInf_mono hA))

/-- Quantitative lower bound `1 - 3 / (A - 2) ≤ boundedCFDim A` for all `A ≥ 6`. -/
theorem one_sub_three_div_sub_two_le_boundedCFDim {A : ℕ} (hA : 6 ≤ A) :
    1 - 3 / ((A : ℝ) - 2) ≤ boundedCFDim A := by
  have hA2 : (4 : ℝ) ≤ (A : ℝ) - 2 := by
    have : (6 : ℝ) ≤ (A : ℝ) := Nat.ofNat_le_cast.mpr hA
    linarith
  have hA2_pos : (0 : ℝ) < (A : ℝ) - 2 := by linarith
  have ht0 : 0 < 1 - 3 / ((A : ℝ) - 2) := by
    have : 3 / ((A : ℝ) - 2) ≤ 3 / 4 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hA2
    linarith
  have ht1 : 1 - 3 / ((A : ℝ) - 2) < 1 := by
    have : (0 : ℝ) < 3 / ((A : ℝ) - 2) := by positivity
    linarith
  have hcond : 3 + 3 / (1 - (1 - 3 / ((A : ℝ) - 2))) ≤ (A : ℝ) + 1 := by
    have hsub : 1 - (1 - 3 / ((A : ℝ) - 2)) = 3 / ((A : ℝ) - 2) := by ring
    rw [hsub]
    have hdiv : 3 / (3 / ((A : ℝ) - 2)) = (A : ℝ) - 2 := by
      field_simp [hA2_pos.ne']
    linarith [hdiv]
  exact le_boundedCFDim_of_transfer_cond (by omega) ht0 ht1 hcond

/-- Uniform quantitative lower bound `1 - 6 / A ≤ boundedCFDim A` for all `A ≥ 2`. -/
theorem one_sub_six_div_le_boundedCFDim {A : ℕ} (hA : 2 ≤ A) :
    1 - 6 / (A : ℝ) ≤ boundedCFDim A := by
  by_cases h6 : 6 ≤ A
  · refine le_trans ?_ (one_sub_three_div_sub_two_le_boundedCFDim h6)
    have hA_cast : (6 : ℝ) ≤ (A : ℝ) := Nat.ofNat_le_cast.mpr h6
    have hA_pos : (0 : ℝ) < (A : ℝ) := by linarith
    have hA2_pos : (0 : ℝ) < (A : ℝ) - 2 := by linarith
    have hle : 3 / ((A : ℝ) - 2) ≤ 6 / (A : ℝ) := by
      rw [div_le_div_iff₀ hA2_pos hA_pos]
      linarith
    linarith
  · have hA5 : (A : ℝ) ≤ 5 := by exact_mod_cast (show A ≤ 5 by omega)
    have hA_pos : (0 : ℝ) < (A : ℝ) := Nat.cast_pos.mpr (by omega)
    have hneg : 1 - 6 / (A : ℝ) ≤ 0 := by
      have : (1 : ℝ) ≤ 6 / (A : ℝ) := (one_le_div hA_pos).mpr (by linarith)
      linarith
    exact hneg.trans (boundedCFDim_pos hA).le

end TransferOperator

/-! ### Full-Dimension Limit as `A → ∞` -/

section DimensionLimit

/-- The Hausdorff dimension `boundedCFDim A` tends to `1` as `A → ∞`. -/
theorem tendsto_boundedCFDim_one :
    Tendsto boundedCFDim atTop (𝓝 1) := by
  have hlow : Tendsto (fun A : ℕ ↦ 1 - 6 / (A : ℝ)) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.sub
      (tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop (R := ℝ)))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_ge_atTop (2 : ℕ)] with A hA
    exact one_sub_six_div_le_boundedCFDim hA
  · filter_upwards [eventually_ge_atTop (2 : ℕ)] with A hA
    exact (boundedCFDim_lt_one hA).le

/-- The Hausdorff dimension of `boundedCFSetInf A` tends to `1` as `A → ∞`. -/
theorem tendsto_dimH_boundedCFSetInf_one :
    Tendsto (fun A ↦ dimH (boundedCFSetInf A)) atTop (𝓝 1) := by
  simp_rw [dimH_boundedCFSetInf_eq_ofReal]
  have h := (ENNReal.continuous_ofReal.tendsto 1).comp tendsto_boundedCFDim_one
  simpa [Function.comp_def] using h

/-- The Hausdorff dimension of `boundedCFSet A` tends to `1` as `A → ∞`. -/
theorem tendsto_dimH_boundedCFSet_one :
    Tendsto (fun A ↦ dimH (boundedCFSet A)) atTop (𝓝 1) := by
  simp_rw [dimH_boundedCFSet_eq]
  exact tendsto_dimH_boundedCFSetInf_one

end DimensionLimit

/-! ### Jarník's Full-Dimension Theorem for Badly Approximable Numbers -/

section Jarnik

private lemma exists_admissible_bound (v : List ℕ) (hv : ∀ a ∈ v, 1 ≤ a) :
    ∃ A₀ : ℕ, 2 ≤ A₀ ∧ IsAdmissibleWord A₀ v := by
  induction v with
  | nil => exact ⟨2, le_rfl, isAdmissibleWord_nil 2⟩
  | cons a r ih =>
    obtain ⟨A₀, hA₀, hr⟩ := ih fun b hb ↦ hv b (List.mem_cons_of_mem a hb)
    refine ⟨max A₀ a, le_trans hA₀ (le_max_left _ _), ?_⟩
    rw [isAdmissibleWord_cons]
    exact ⟨⟨hv a List.mem_cons_self, le_max_right _ _⟩, hr.mono (le_max_left _ _)⟩

private lemma dimH_le_dimH_translate_cfBranch {A : ℕ} {v : List ℕ} (hv : ∀ a ∈ v, 1 ≤ a) (m : ℤ) :
    dimH (boundedCFSetInf A) ≤
      dimH ((fun x : ℝ ↦ (m : ℝ) + cfBranch v x) '' boundedCFSetInf A) := by
  let g : Icc (0 : ℝ) 1 → ℝ := fun x ↦ (m : ℝ) + cfBranch v x.1
  let K : ℝ≥0 := ⟨4 * (wordDen v : ℝ) ^ 2, by positivity⟩
  have hK_pos : (0 : ℝ) < (K : ℝ) := by
    have hq : (0 : ℝ) < wordDen v := Nat.cast_pos.mpr (wordDen_pos hv)
    change (0 : ℝ) < 4 * (wordDen v : ℝ) ^ 2
    positivity
  have hanti : AntilipschitzWith K g := by
    refine AntilipschitzWith.of_le_mul_dist fun x y ↦ ?_
    have hge := abs_cfBranch_sub_ge hv x.2 y.2
    have hdist_xy : dist x y = |x.1 - y.1| := by
      rw [Subtype.dist_eq, Real.dist_eq]
    have hdist_g : dist (g x) (g y) = |cfBranch v x.1 - cfBranch v y.1| := by
      rw [Real.dist_eq]
      dsimp [g]
      ring_nf
    rw [hdist_xy, hdist_g]
    have hK_eq : (K : ℝ) = 4 * (wordDen v : ℝ) ^ 2 := rfl
    rw [hK_eq]
    rw [div_le_iff₀ (by rwa [← hK_eq])] at hge
    linarith
  let s₀ : Set (Icc (0 : ℝ) 1) := ((↑) : Icc (0 : ℝ) 1 → ℝ) ⁻¹' boundedCFSetInf A
  have hsub : boundedCFSetInf A ⊆ Icc (0 : ℝ) 1 :=
    (boundedCFSetInf_subset_Ioo_zero_one A).trans Ioo_subset_Icc_self
  have hcoe_img : ((↑) : Icc (0 : ℝ) 1 → ℝ) '' s₀ = boundedCFSetInf A := by
    ext y
    simp only [mem_image, mem_preimage, s₀, Subtype.exists]
    exact ⟨fun ⟨_, _, hy, hyeq⟩ ↦ hyeq ▸ hy, fun hy ↦ ⟨y, hsub hy, hy, rfl⟩⟩
  have hg_img : g '' s₀ = (fun x : ℝ ↦ (m : ℝ) + cfBranch v x) '' boundedCFSetInf A := by
    ext y
    simp only [mem_image, mem_preimage, s₀, g, Subtype.exists]
    constructor
    · rintro ⟨x, _, hx, rfl⟩
      exact ⟨x, hx, rfl⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨x, hsub hx, hx, rfl⟩
  calc
    dimH (boundedCFSetInf A) = dimH (((↑) : Icc (0 : ℝ) 1 → ℝ) '' s₀) := by rw [hcoe_img]
    _ = dimH s₀ := isometry_subtype_coe.dimH_image s₀
    _ ≤ dimH (g '' s₀) := hanti.le_dimH_image s₀
    _ = dimH ((fun x : ℝ ↦ (m : ℝ) + cfBranch v x) '' boundedCFSetInf A) := by rw [hg_img]

/-- Jarník's local full-dimension theorem: the set of badly approximable real numbers has
Hausdorff dimension `1` inside every nonempty open interval `(a, b)`. -/
theorem dimH_badlyApproximable_inter_Ioo {a b : ℝ} (hab : a < b) :
    dimH ({x : ℝ | TauCeti.BadlyApproximable x} ∩ Ioo a b) = 1 := by
  apply le_antisymm
  · exact (dimH_mono (subset_univ _)).trans_eq Real.dimH_univ
  · obtain ⟨θ, hθ_irr, haθ, hθb⟩ := exists_irrational_btwn hab
    set m : ℤ := ⌊θ⌋
    set θ₀ : ℝ := θ - (m : ℝ)
    have hθ₀_irr : Irrational θ₀ := by
      simpa [θ₀] using hθ_irr.sub_ratCast (m : ℚ)
    have hθ₀_nonneg : 0 ≤ θ₀ := sub_nonneg.mpr (Int.floor_le θ)
    have hθ₀_lt_one : θ₀ < 1 := by
      have := Int.lt_floor_add_one θ
      have hdef : θ₀ = θ - (⌊θ⌋ : ℝ) := rfl
      linarith [hdef]
    have hθ₀_Ico : θ₀ ∈ Ico (0 : ℝ) 1 := ⟨hθ₀_nonneg, hθ₀_lt_one⟩
    have hd_pos : ∀ n, 1 ≤ n → 1 ≤ cfDigit θ₀ n :=
      (irrational_iff_forall_one_le_cfDigit hθ₀_Ico).mp hθ₀_irr
    have hθ₀_eq : θ₀ = infEvalInt 0 (cfDigit θ₀) :=
      eq_infEvalInt_of_one_le_cfDigit hθ₀_Ico hd_pos
    set r : ℝ := min (θ - a) (b - θ)
    have hr : 0 < r := lt_min (sub_pos.mpr haθ) (sub_pos.mpr hθb)
    have htend_pow : Tendsto (fun n : ℕ ↦ (1 / 4 : ℝ) ^ n) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    obtain ⟨n, hn⟩ := (htend_pow.eventually (gt_mem_nhds hr)).exists
    set v : List ℕ := (List.range (2 * n)).map fun j ↦ cfDigit θ₀ (j + 1)
    have hv_pos : ∀ d ∈ v, 1 ≤ d := by
      intro d hd
      rw [List.mem_map] at hd
      obtain ⟨j, _, rfl⟩ := hd
      exact hd_pos (j + 1) (Nat.succ_pos j)
    have hθ₀_mem : θ₀ ∈ cfBranch v '' Icc (0 : ℝ) 1 := by
      let c_tail : ℕ → ℕ := fun j ↦ cfDigit θ₀ (2 * n + j)
      have hc_tail : ∀ j, 1 ≤ c_tail (j + 1) := fun j ↦ hd_pos (2 * n + (j + 1)) (by omega)
      have hc_tail1 : ∀ i, 1 ≤ i → 1 ≤ c_tail i := fun i hi ↦ by
        obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hi
        exact hc_tail k
      refine ⟨infEvalInt 0 c_tail,
        ⟨(infEvalInt_zero_pos hc_tail1).le, (infEvalInt_zero_lt_one hc_tail1).le⟩, ?_⟩
      rw [← infEvalInt_prepend_eq_cfBranch hv_pos hc_tail, hθ₀_eq]
      rw [infEvalInt_def, infEvalInt_def]
      congr 1
      ext k
      simp only [finEvalInt_def]
      congr 1
      refine List.map_congr_left fun i _ ↦ ?_
      have hv_len : v.length = 2 * n := by simp [v]
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
      split_ifs with hi
      · simp [v]
      · dsimp [c_tail]
        congr 1
        omega
    have hdiam_lt : Metric.diam (cfBranch v '' Icc (0 : ℝ) 1) < r := by
      rw [diam_cfBranch_Icc_eq hv_pos]
      have hq_ge : (2 : ℝ) ^ n ≤ (wordDen v : ℝ) := by
        have hlen : v.length / 2 = n := by simp [v]
        have hnat : 2 ^ (v.length / 2) ≤ wordDen v := by
          rw [wordDen_def]
          exact two_pow_half_le_continuant hv_pos
        rw [hlen] at hnat
        exact_mod_cast hnat
      have hq_pos : (0 : ℝ) < wordDen v := Nat.cast_pos.mpr (wordDen_pos hv_pos)
      have hq_prev_nonneg : (0 : ℝ) ≤ wordDenPrev v := Nat.cast_nonneg _
      have hle1 :
          1 / ((wordDen v : ℝ) * ((wordDen v : ℝ) + (wordDenPrev v : ℝ))) ≤
            1 / (wordDen v : ℝ) ^ 2 := by
        rw [one_div_le_one_div (by positivity) (by positivity)]
        nlinarith [hq_prev_nonneg]
      have hle2 : 1 / (wordDen v : ℝ) ^ 2 ≤ (1 / 4 : ℝ) ^ n := by
        have h4 : (1 / 4 : ℝ) ^ n = 1 / ((2 : ℝ) ^ n) ^ 2 := by
          rw [one_div_pow, ← pow_mul, mul_comm, pow_mul]
          norm_num
        rw [h4, one_div_le_one_div (by positivity) (by positivity)]
        have h2n_nn : (0 : ℝ) ≤ (2 : ℝ) ^ n := by positivity
        nlinarith
      exact (hle1.trans hle2).trans_lt hn
    have hbdd_img : Bornology.IsBounded (cfBranch v '' Icc (0 : ℝ) 1) :=
      (isCompact_Icc.image_of_continuousOn
        ((continuousOn_cfBranch hv_pos).mono fun x hx ↦ by
          change (-1 / 2 : ℝ) < x
          linarith [hx.1])).isBounded
    obtain ⟨A₀, _, hv_adm₀⟩ := exists_admissible_bound v hv_pos
    have hdim_le : ∀ A : ℕ, A₀ ≤ A →
        dimH (boundedCFSetInf A) ≤ dimH ({x : ℝ | TauCeti.BadlyApproximable x} ∩ Ioo a b) := by
      intro A hA
      have hv_adm : IsAdmissibleWord A v := hv_adm₀.mono hA
      refine (dimH_le_dimH_translate_cfBranch hv_pos m).trans (dimH_mono ?_)
      rintro y ⟨x, hx, rfl⟩
      have hcf_mem_inf : cfBranch v x ∈ boundedCFSetInf A := by
        have hmem_inter : cfBranch v x ∈ boundedCFSetInf A ∩ boundedCFCylinder A v := by
          rw [boundedCFSetInf_inter_boundedCFCylinder hv_adm]
          exact ⟨x, hx, rfl⟩
        exact hmem_inter.1
      have hbad : TauCeti.BadlyApproximable ((m : ℝ) + cfBranch v x) := by
        rw [add_comm]
        have hm_rat : (m : ℝ) = ((m : ℚ) : ℝ) := by norm_cast
        rw [hm_rat, TauCeti.badlyApproximable_add_ratCast_iff]
        exact boundedCFSetInf_subset_badlyApproximable A _ hcf_mem_inf
      have hcf_mem_img : cfBranch v x ∈ cfBranch v '' Icc (0 : ℝ) 1 :=
        ⟨x, Ioo_subset_Icc_self (boundedCFSetInf_subset_Ioo_zero_one A hx), rfl⟩
      have hdist_lt : |cfBranch v x - θ₀| < r := by
        have hle := Metric.dist_le_diam_of_mem hbdd_img hcf_mem_img hθ₀_mem
        rw [Real.dist_eq] at hle
        exact hle.trans_lt hdiam_lt
      have hIoo : (m : ℝ) + cfBranch v x ∈ Ioo a b := by
        have hsub_eq : (m : ℝ) + cfBranch v x - θ = cfBranch v x - θ₀ := by
          dsimp [θ₀]
          ring
        have habs : |(m : ℝ) + cfBranch v x - θ| < r := by rwa [hsub_eq]
        rw [abs_lt] at habs
        have hr1 : r ≤ θ - a := min_le_left _ _
        have hr2 : r ≤ b - θ := min_le_right _ _
        exact ⟨by linarith, by linarith⟩
      exact ⟨hbad, hIoo⟩
    exact le_of_tendsto tendsto_dimH_boundedCFSetInf_one
      (eventually_atTop.mpr ⟨A₀, hdim_le⟩)

/-- Jarník's full-dimension theorem: the set of badly approximable real numbers has
Hausdorff dimension `1`. -/
theorem dimH_badlyApproximable :
    dimH {x : ℝ | TauCeti.BadlyApproximable x} = 1 := by
  apply le_antisymm
  · exact (dimH_mono (subset_univ _)).trans_eq Real.dimH_univ
  · rw [← dimH_badlyApproximable_inter_Ioo (zero_lt_one (α := ℝ))]
    exact dimH_mono inter_subset_left

end Jarnik

end PaperLib.GenContFract
