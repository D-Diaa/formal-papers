/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Probability.SingularSPDE.SheMuellerPositivity.Nonnegativity

import PaperLib.Probability.SingularSPDE.SheMildWellPosedness.PicardSubexp
import PaperLib.Probability.SingularSPDE.SheWalshCalculus.Realization

/-!
# Stochastic Comparison Principle for Whole-Line Mild SHE Solutions

Establishes the stochastic comparison principle for deterministic and $L^4$-sub-exponential
random initial data of the 1D whole-line multiplicative stochastic heat equation:

1. **`mildShe_mono_ae`**: deterministic initial-data comparison $z_{0,1} \le z_{0,2} \implies
   Z_1 \le Z_2$ almost surely on $[0, T] \times \mathbb{R}$.
2. **`mildSheRandomInit_nonneg_ae_of_L4`**: almost-sure pathwise nonnegativity for
   `IsWholeLineMildSheSolutionRandomInit` with nonnegative initial datum $Z_0$ satisfying an
   $L^4(\mu)$ sub-exponential spatial bound, proved via an $\mathcal{F}_0$-simple piecewise-linear
   compactly supported partition approximation and `randomInit_l2_stability`.
3. **`mildSheRandomInit_lower_barrier_comparison`**: Mueller's $\mathcal{F}_0$-event lower-barrier
   comparison principle $U \le Z$ a.s. on an $\mathcal{F}_0$-measurable event $A$ whenever
   $u_0 \le Z_0$ on $A$.
4. **Under standard Lean axioms, non-vacuity and sharpness witnesses**:
   `exists_mildShe_nonneg_mono_nontrivial` and
   `not_mildShe_nonneg_of_neg_init`.

## Main declarations

* `ProbabilityTheory.SheCore.mildShe_mono_ae`
* `ProbabilityTheory.SheCore.mildSheRandomInit_nonneg_ae_of_L4`
* `ProbabilityTheory.SheCore.mildSheRandomInit_lower_barrier_comparison`
* `ProbabilityTheory.SheCore.exists_mildShe_nonneg_mono_nontrivial`
* `ProbabilityTheory.SheCore.not_mildShe_nonneg_of_neg_init`
-/

@[expose] public section

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology BigOperators

namespace ProbabilityTheory.SheCore

/-! ### Private Piecewise-Linear Partition Helpers -/

section PartitionHelpers

private noncomputable def linHat (a h x : ℝ) (i : ℕ) : ℝ :=
  max (0 : ℝ) (1 - |x - (a + (i : ℝ) * h)| / h)

private lemma linHat_nonneg (a h x : ℝ) (i : ℕ) : 0 ≤ linHat a h x i :=
  le_max_left _ _

private lemma linHat_le_one {a h : ℝ} (hh : 0 < h) (x : ℝ) (i : ℕ) : linHat a h x i ≤ 1 :=
  max_le zero_le_one (sub_le_self 1 (div_nonneg (abs_nonneg _) hh.le))

private lemma linHat_eq_zero_of_abs_ge {a h : ℝ} (hh : 0 < h) {x : ℝ} {i : ℕ}
    (hx : h ≤ |x - (a + (i : ℝ) * h)|) : linHat a h x i = 0 :=
  max_eq_left (sub_nonpos.mpr ((one_le_div hh).mpr hx))

private lemma linHat_sum_le_one_and_eq_one {a h : ℝ} (hh : 0 < h) (N : ℕ) (x : ℝ) :
    (∑ i ∈ Finset.range (N + 1), linHat a h x i ≤ 1) ∧
      (a ≤ x → x ≤ a + (N : ℝ) * h → ∑ i ∈ Finset.range (N + 1), linHat a h x i = 1) := by
  induction N with
  | zero =>
    refine ⟨by simpa using linHat_le_one hh x 0, fun h1 h2 ↦ ?_⟩
    have hx : x = a := le_antisymm (by simpa using h2) h1
    simp [linHat, hx]
  | succ N ih =>
    by_cases hxN : x ≤ a + (N : ℝ) * h
    · have hzero : linHat a h x (N + 1) = 0 := linHat_eq_zero_of_abs_ge hh <| by
        rw [abs_of_nonpos (by push_cast; linarith)]; push_cast; linarith
      rw [Finset.sum_range_succ, hzero, add_zero]
      exact ⟨ih.1, fun ha _ ↦ ih.2 ha hxN⟩
    · have hxgt : a + (N : ℝ) * h < x := lt_of_not_ge hxN
      have hpre : ∀ i ∈ Finset.range N, linHat a h x i = 0 := fun i hi ↦ by
        rw [Finset.mem_range] at hi
        refine linHat_eq_zero_of_abs_ge hh ?_
        have hi' : (i : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast hi
        rw [abs_of_nonneg (by nlinarith)]; nlinarith
      have hsplit : ∑ i ∈ Finset.range (N + 2), linHat a h x i =
          linHat a h x N + linHat a h x (N + 1) := by
        rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_eq_zero hpre, zero_add]
      rw [hsplit]
      by_cases hxN1 : x ≤ a + ((N + 1 : ℕ) : ℝ) * h
      · have h1 : linHat a h x N = 1 - (x - (a + (N : ℝ) * h)) / h := by
          dsimp only [linHat]; rw [abs_of_nonneg (sub_pos.mpr hxgt).le]
          refine max_eq_right (sub_nonneg.mpr ((div_le_one hh).mpr ?_))
          push_cast at hxN1; linarith
        have h2 : linHat a h x (N + 1) = 1 - ((a + ((N + 1 : ℕ) : ℝ) * h) - x) / h := by
          dsimp only [linHat]; rw [abs_of_nonpos (sub_nonpos.mpr hxN1), neg_sub]
          refine max_eq_right (sub_nonneg.mpr ((div_le_one hh).mpr ?_))
          push_cast; linarith
        have heq1 : linHat a h x N + linHat a h x (N + 1) = 1 := by
          rw [h1, h2]; push_cast; field_simp; ring
        exact ⟨heq1.le, fun _ _ ↦ heq1⟩
      · have hzeroN : linHat a h x N = 0 := linHat_eq_zero_of_abs_ge hh <| by
          have hxgt1 : a + ((N + 1 : ℕ) : ℝ) * h < x := lt_of_not_ge hxN1
          push_cast at hxgt1; rw [abs_of_nonneg (sub_pos.mpr hxgt).le]; linarith
        rw [hzeroN, zero_add]
        exact ⟨linHat_le_one hh x (N + 1), fun _ h2 ↦ absurd h2 hxN1⟩

private lemma sq_sum_mul_le_of_sum_le_one {k : ℕ} {w a : Fin k → ℝ}
    (hw : ∀ j, 0 ≤ w j) (hsum : ∑ j, w j ≤ 1) :
    (∑ j, w j * a j) ^ 2 ≤ ∑ j, w j * a j ^ 2 := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin k))
    (fun j ↦ Real.sqrt (w j)) (fun j ↦ Real.sqrt (w j) * a j)
  have hL : ∑ j : Fin k, Real.sqrt (w j) * (Real.sqrt (w j) * a j) = ∑ j, w j * a j :=
    Finset.sum_congr rfl fun j _ ↦ by
      rw [← mul_assoc, Real.mul_self_sqrt (hw j)]
  have hR1 : ∑ j : Fin k, Real.sqrt (w j) ^ 2 = ∑ j, w j :=
    Finset.sum_congr rfl fun j _ ↦ Real.sq_sqrt (hw j)
  have hR2 : ∑ j : Fin k, (Real.sqrt (w j) * a j) ^ 2 = ∑ j, w j * a j ^ 2 :=
    Finset.sum_congr rfl fun j _ ↦ by rw [mul_pow, Real.sq_sqrt (hw j)]
  rw [hL, hR1, hR2] at hcs
  have hnn : 0 ≤ ∑ j, w j * a j ^ 2 := Finset.sum_nonneg fun j _ ↦ mul_nonneg (hw j) (sq_nonneg _)
  exact hcs.trans (mul_le_of_le_one_left hnn hsum)

private lemma pow_four_sum_mul_le_of_sum_le_one {k : ℕ} {w a : Fin k → ℝ}
    (hw : ∀ j, 0 ≤ w j) (hsum : ∑ j, w j ≤ 1) :
    (∑ j, w j * a j) ^ 4 ≤ ∑ j, w j * a j ^ 4 := by
  have h2 := sq_sum_mul_le_of_sum_le_one (a := a) hw hsum
  have h4 := sq_sum_mul_le_of_sum_le_one (a := fun j ↦ a j ^ 2) hw hsum
  calc (∑ j, w j * a j) ^ 4 = ((∑ j, w j * a j) ^ 2) ^ 2 := by ring
    _ ≤ (∑ j, w j * a j ^ 2) ^ 2 :=
        pow_le_pow_left₀ (sq_nonneg _) h2 2
    _ ≤ ∑ j, w j * (a j ^ 2) ^ 2 := h4
    _ = ∑ j, w j * a j ^ 4 := Finset.sum_congr rfl fun j _ ↦ by ring

private lemma mem_preimage_min_natFloor_measurable {Ω : Type*}
    (ℱ₀ : MeasurableSpace Ω) {Y : Ω → ℝ} (hY : Measurable[ℱ₀] Y) (K : ℕ) {η : ℝ}
    (hη : 0 < η) (k : ℕ) :
    MeasurableSet[ℱ₀] {ω : Ω | min K ⌊max (Y ω) 0 / η⌋₊ = k} := by
  by_cases hk : k < K
  · have hset : {ω : Ω | min K ⌊max (Y ω) 0 / η⌋₊ = k} =
        {ω : Ω | (k : ℝ) * η ≤ max (Y ω) 0} ∩
          {ω : Ω | max (Y ω) 0 < ((k : ℝ) + 1) * η} := by
      ext ω
      simp only [mem_ofPred_eq, mem_inter_iff]
      have hmin : min K ⌊max (Y ω) 0 / η⌋₊ = k ↔ ⌊max (Y ω) 0 / η⌋₊ = k := by
        constructor
        · intro h
          rcases min_cases K ⌊max (Y ω) 0 / η⌋₊ with ⟨h1, _⟩ | ⟨h1, _⟩
          · exact absurd (h1.symm.trans h) hk.ne'
          · exact h1.symm.trans h
        · intro h; rw [h]; exact min_eq_right hk.le
      rw [hmin, Nat.floor_eq_iff (div_nonneg (le_max_right _ _) hη.le), le_div_iff₀ hη,
        div_lt_iff₀ hη]
    rw [hset]
    exact (measurableSet_le (measurable_const (a := (k : ℝ) * η))
      (hY.max measurable_const)).inter (measurableSet_lt (hY.max measurable_const) measurable_const)
  · by_cases heq : k = K
    · subst heq
      have hset : {ω : Ω | min k ⌊max (Y ω) 0 / η⌋₊ = k} =
          {ω : Ω | (k : ℝ) * η ≤ max (Y ω) 0} := by
        ext ω
        simp only [mem_ofPred_eq, min_eq_left_iff, Nat.le_floor_iff
          (div_nonneg (le_max_right _ _) hη.le), le_div_iff₀ hη]
      rw [hset]
      exact measurableSet_le (measurable_const (a := (k : ℝ) * η)) (hY.max measurable_const)
    · have hempty : {ω : Ω | min K ⌊max (Y ω) 0 / η⌋₊ = k} = ∅ := by
        ext ω; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]
        intro h; exact absurd (h ▸ min_le_left K _) (not_le.mpr (lt_of_le_of_ne (not_lt.mp hk)
          (Ne.symm heq)))
      rw [hempty]; exact MeasurableSet.empty

private lemma integrable_pow_four_of_memLp {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f : Ω → ℝ} (hf : MemLp f 4 μ) : Integrable (fun ω ↦ (f ω) ^ 4) μ := by
  have hev4 : Even 4 := by decide
  refine (hf.integrable_norm_rpow (by norm_num) (by norm_num)).congr (.of_forall fun ω ↦ ?_)
  simp only [Real.norm_eq_abs, ENNReal.toReal_ofNat,
    show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  exact hev4.pow_abs (f ω)

private lemma integral_sq_le_sqrt_integral_pow_four {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {f : Ω → ℝ} (hf : MemLp f 4 μ)
    {B : ℝ} (hB : 0 ≤ B) (hbd : ∫ ω, (f ω) ^ 4 ∂μ ≤ B) :
    ∫ ω, (f ω) ^ 2 ∂μ ≤ Real.sqrt B := by
  by_cases hB0 : B = 0
  · subst hB0
    have hint4 : Integrable (fun ω ↦ (f ω) ^ 4) μ := integrable_pow_four_of_memLp hf
    have h0 : ∫ ω, (f ω) ^ 4 ∂μ = 0 :=
      le_antisymm hbd (integral_nonneg fun ω ↦ (sq_nonneg ((f ω) ^ 2)).trans_eq (by ring))
    have hae : (fun ω ↦ (f ω) ^ 4) =ᵐ[μ] 0 :=
      (integral_eq_zero_iff_of_nonneg_ae (.of_forall fun ω ↦ by
        rw [show (f ω) ^ 4 = ((f ω) ^ 2) ^ 2 by ring]; exact sq_nonneg _) hint4).mp h0
    have hsq0 : ∫ ω, (f ω) ^ 2 ∂μ = 0 := integral_eq_zero_of_ae (hae.mono fun ω hω ↦ by
      dsimp only [Pi.zero_apply] at hω ⊢; nlinarith [sq_nonneg (f ω)])
    simp [hsq0]
  · have hB_pos : 0 < B := lt_of_le_of_ne hB (Ne.symm hB0)
    let M := Real.sqrt B
    have hM_pos : 0 < M := Real.sqrt_pos.mpr hB_pos
    have hM_sq : M ^ 2 = B := Real.sq_sqrt hB
    have hf2 : Integrable (fun ω ↦ (f ω) ^ 2) μ := (hf.mono_exponent (by norm_num)).integrable_sq
    have hf4 : Integrable (fun ω ↦ (f ω) ^ 4) μ := integrable_pow_four_of_memLp hf
    have hle := integral_mono (hf2.const_mul (2 * M)) ((integrable_const (M ^ 2)).add hf4)
      fun ω ↦ by dsimp only [Pi.add_apply]; nlinarith [sq_nonneg (M - (f ω) ^ 2)]
    simp only [Pi.add_apply] at hle
    rw [MeasureTheory.integral_const_mul, integral_add (integrable_const (M ^ 2)) hf4,
      integral_const, probReal_univ, smul_eq_mul, one_mul, hM_sq] at hle
    nlinarith

end PartitionHelpers

/-! ### Stochastic Comparison Theorems -/

section Comparison

/-- **Stochastic monotonicity for deterministic initial data**: if $z_{0,1}, z_{0,2} \in
C(\mathbb{R})$ both have sub-exponential growth with $z_{0,1} \le z_{0,2}$, then any two
corresponding whole-line mild SHE solutions satisfy $Z_1(\omega, t, x) \le Z_2(\omega, t, x)$
for all $(t, x) \in [0, T] \times \mathbb{R}$ almost surely. -/
theorem mildShe_mono_ae
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} {ℱ : Filtration ℝ mΩ}
    {T : ℝ} {W : (ℝ × ℝ → ℝ) → Ω → ℝ} {J : (ℝ × ℝ → Ω → ℝ) → Ω → ℝ}
    (hJ : IsLineWalshIntegralFor μ ℱ T W J) {α : ℝ} (hα : 0 < α) (hT : 0 ≤ T) (lam : ℝ)
    {z₀₁ z₀₂ : C(ℝ, ℝ)} (hz₀₁_sub : HasSubexpGrowth z₀₁) (hz₀₂_sub : HasSubexpGrowth z₀₂)
    {Z₁ Z₂ : Ω → C(Icc (0 : ℝ) T, C(ℝ, ℝ))}
    (hZ₁ : IsWholeLineMildSheSolution μ ℱ T J α lam z₀₁ Z₁)
    (hZ₂ : IsWholeLineMildSheSolution μ ℱ T J α lam z₀₂ Z₂)
    (hle : ∀ x : ℝ, z₀₁ x ≤ z₀₂ x) :
    ∀ᵐ ω ∂μ, ∀ (t : Icc (0 : ℝ) T) (x : ℝ), Z₁ ω t x ≤ Z₂ ω t x := by
  have hnn := mildShe_nonneg_ae hJ hα hT lam (hasSubexpGrowth_sub hz₀₂_sub hz₀₁_sub)
    (fun x ↦ sub_nonneg.mpr (hle x)) (IsWholeLineMildSheSolution.sub hJ hα hZ₂ hZ₁)
  filter_upwards [hnn] with ω hω t x
  exact sub_nonneg.mp (hω t x)

/-- **Almost-sure pathwise nonnegativity for $L^4$-sub-exponential random initial data**: if `Z`
is a random-initial-data whole-line mild SHE solution with initial datum $Z_0$ almost surely
nonnegative and satisfying an $L^4(\mu)$ sub-exponential spatial bound, then
$0 \le Z(\omega, t, x)$ for all $(t, x) \in [0, T] \times \mathbb{R}$ almost surely. -/
theorem mildSheRandomInit_nonneg_ae_of_L4.{u}
    {Ω : Type u} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} {ℱ : Filtration ℝ mΩ}
    {T : ℝ} {W : (ℝ × ℝ → ℝ) → Ω → ℝ} {J : (ℝ × ℝ → Ω → ℝ) → Ω → ℝ}
    (hJ : IsLineWalshIntegralFor μ ℱ T W J) {α : ℝ} (hα : 0 < α) (hT : 0 ≤ T) (lam : ℝ)
    {Z₀ : Ω → C(ℝ, ℝ)} {Z : Ω → C(Icc (0 : ℝ) T, C(ℝ, ℝ))}
    (hZ : IsWholeLineMildSheSolutionRandomInit μ ℱ T J α lam Z₀ Z)
    (hL4 : ∃ C ≥ (0 : ℝ), ∃ a ≥ (0 : ℝ), ∀ y : ℝ,
      MemLp (fun ω ↦ Z₀ ω y) 4 μ ∧ ∫ ω, (Z₀ ω y) ^ 4 ∂μ ≤ C * Real.exp (a * |y|))
    (hZ₀_nn : ∀ᵐ ω ∂μ, ∀ y : ℝ, 0 ≤ Z₀ ω y) :
    ∀ᵐ ω ∂μ, ∀ (t : Icc (0 : ℝ) T) (x : ℝ), 0 ≤ Z ω t x := by
  have hprob : IsProbabilityMeasure μ := hJ.whiteNoise.isProbabilityMeasure
  rcases eq_or_lt_of_le hT with rfl | hT_pos
  · filter_upwards [hZ₀_nn] with ω hω t x
    rw [show t = ⟨0, ⟨le_rfl, le_rfl⟩⟩ from Subtype.ext (le_antisymm t.2.2 t.2.1),
      hZ.init ⟨le_rfl, le_rfl⟩ ω x]
    exact hω x
  · obtain ⟨C₄, hC₄, b, hb, hZ₀_L4⟩ := hL4
    have h0 : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, hT⟩
    have hZ₀_m : Measurable Z₀ := by
      have heq : Z₀ = fun ω ↦ Z ω ⟨0, h0⟩ :=
        funext fun ω ↦ ContinuousMap.ext fun y ↦ (hZ.init h0 ω y).symm
      rw [heq]
      exact (continuous_eval_const (⟨0, h0⟩ : Icc (0 : ℝ) T)).measurable.comp hZ.measurable
    have hZ₀_L2 : ∀ y : ℝ, MemLp (fun ω ↦ Z₀ ω y) 2 μ ∧
        ∫ ω, (Z₀ ω y) ^ 2 ∂μ ≤ Real.sqrt C₄ * Real.exp ((b / 2) * |y|) := fun y ↦
      ⟨(hZ₀_L4 y).1.mono_exponent (by norm_num),
        (integral_sq_le_sqrt_integral_pow_four (hZ₀_L4 y).1 (by positivity)
          (hZ₀_L4 y).2).trans_eq (by
          rw [Real.sqrt_mul hC₄]
          have he : Real.sqrt (Real.exp (b * |y|)) = Real.exp (b / 2 * |y|) := by
            rw [Real.sqrt_eq_iff_eq_sq (Real.exp_pos _).le (Real.exp_pos _).le, sq, ← Real.exp_add]
            congr 1; ring
          rw [he])⟩
    let a_fix : ℝ := b + 1
    have ha_fix : 0 ≤ a_fix := by positivity
    have hC₄_L4_unif : ∃ C_unif ≥ (0 : ℝ),
        ∀ (n : ℕ), ∃ (Z₀_n : Ω → C(ℝ, ℝ)) (Z_n : Ω → C(Icc (0 : ℝ) T, C(ℝ, ℝ))),
          IsWholeLineMildSheSolutionRandomInit μ ℱ T J α lam Z₀_n Z_n ∧
          (∀ᵐ ω ∂μ, ∀ (t : Icc (0 : ℝ) T) (x : ℝ), 0 ≤ Z_n ω t x) ∧
          (∀ x : ℝ, MemLp (fun ω ↦ Z₀_n ω x - Z₀ ω x) 2 μ ∧
            ∫ ω, (Z₀_n ω x - Z₀ ω x) ^ 2 ∂μ ≤
              C_unif * ((1 / ((n : ℝ) + 1)) ^ 2 + Real.exp (-((n : ℝ) + 1))) *
                Real.exp (a_fix * |x|)) := by
      let C_unif : ℝ := max (3 + 4 * (C₄ * Real.exp b + C₄))
        (2 * (Real.sqrt C₄ * Real.exp (b / 2) + Real.sqrt C₄))
      refine ⟨C_unif, by positivity, fun n ↦ ?_⟩
      let R : ℝ := (n : ℝ) + 1
      let η : ℝ := 1 / R
      have hR : 0 < R := by positivity
      have hη : 0 < η := by positivity
      let χ : C(ℝ, ℝ) := trapezoidBump 0 (R + 1) 1
      let E_osc : ℕ → Set Ω := fun m ↦
        ⋃ p : {q : ℚ × ℚ // (q.1 : ℝ) ∈ Icc (-(R + 1)) (R + 1) ∧
            (q.2 : ℝ) ∈ Icc (-(R + 1)) (R + 1) ∧
            |(q.1 : ℝ) - (q.2 : ℝ)| ≤ 2 * (R + 1) / ((m : ℝ) + 1)},
          {ω : Ω | η / 2 < |Z₀ ω p.1.1 - Z₀ ω p.1.2|}
      have hE_osc_m : ∀ m, MeasurableSet (E_osc m) := fun m ↦
        MeasurableSet.iUnion fun p ↦ measurableSet_lt measurable_const
          (continuous_abs.measurable.comp
            (((continuous_eval_const (p.1.1 : ℝ)).measurable.comp hZ₀_m).sub
              ((continuous_eval_const (p.1.2 : ℝ)).measurable.comp hZ₀_m)))
      have hE_osc_anti : Antitone E_osc := fun m₁ m₂ hm ω hω ↦ by
        rw [mem_iUnion] at hω ⊢
        obtain ⟨⟨q, hq1, hq2, hqd⟩, hlt⟩ := hω
        have hdiv : 2 * (R + 1) / ((m₂ : ℝ) + 1) ≤ 2 * (R + 1) / ((m₁ : ℝ) + 1) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity)
            (by exact_mod_cast Nat.add_le_add_right hm 1)
        exact ⟨⟨q, hq1, hq2, hqd.trans hdiv⟩, hlt⟩
      have hE_osc_empty : ⋂ m : ℕ, E_osc m = ∅ := by
        ext ω; simp only [mem_iInter, mem_empty_iff_false, iff_false]; intro hall
        obtain ⟨δ, hδ, huc⟩ := Metric.uniformContinuousOn_iff.mp
          (isCompact_Icc.uniformContinuousOn_of_continuous (Z₀ ω).continuous.continuousOn)
          (η / 2) (half_pos hη)
        obtain ⟨m, hm⟩ := exists_nat_gt (2 * (R + 1) / δ)
        have hm_lt : 2 * (R + 1) / ((m : ℝ) + 1) < δ := by
          rw [div_lt_iff₀ (by positivity)]
          calc 2 * (R + 1) < δ * (m : ℝ) := ((div_lt_iff₀ hδ).mp hm).trans_eq (mul_comm _ _)
            _ ≤ δ * ((m : ℝ) + 1) := mul_le_mul_of_nonneg_left (by linarith) hδ.le
        obtain ⟨⟨q, hq1, hq2, hqd⟩, hlt⟩ := mem_iUnion.mp (hall m)
        have hdist : dist (q.1 : ℝ) (q.2 : ℝ) < δ :=
          (Real.dist_eq _ _).trans_lt (hqd.trans_lt hm_lt)
        have hbad := huc (q.1 : ℝ) hq1 (q.2 : ℝ) hq2 hdist
        rw [Real.dist_eq] at hbad; exact lt_irrefl _ (hlt.trans hbad)
      have hE_osc_tend : Tendsto (fun m ↦ μ (E_osc m)) atTop (𝓝 0) := by
        have h := tendsto_measure_iInter_atTop (μ := μ)
          (fun m ↦ (hE_osc_m m).nullMeasurableSet) hE_osc_anti ⟨0, measure_ne_top μ _⟩
        simpa only [Function.comp_def, hE_osc_empty, measure_empty] using h
      have hEv_lt : ∀ᶠ m in atTop, μ (E_osc m) < ENNReal.ofReal (η ^ 4 / 2) :=
        hE_osc_tend.eventually (Iio_mem_nhds (ENNReal.ofReal_pos.mpr (by positivity)))
      obtain ⟨m, hm_ge, hm_meas⟩ := ((eventually_ge_atTop (n + 1)).and hEv_lt).exists
      let m₁ := m + 1
      have hm₁_ne : (m₁ : ℝ) ≠ 0 := by positivity
      let h : ℝ := (R + 1) / (m₁ : ℝ)
      have hh_pos : 0 < h := by positivity
      have hh_le_one : h ≤ 1 := by
        rw [div_le_one (by positivity)]
        have hm' : R ≤ (m : ℝ) := by dsimp only [R]; exact_mod_cast hm_ge
        dsimp only [m₁]; push_cast; linarith
      let grid : Fin (2 * m₁ + 1) → ℝ := fun j ↦ -(R + 1) + (j : ℝ) * h
      have hgrid_mem : ∀ j, grid j ∈ Icc (-(R + 1)) (R + 1) := fun j ↦ by
        refine ⟨by dsimp only [grid]; linarith [mul_nonneg (Nat.cast_nonneg j.1) hh_pos.le], ?_⟩
        dsimp only [grid]
        have hj : (j.1 : ℝ) ≤ 2 * (m₁ : ℝ) := by exact_mod_cast Nat.le_of_lt_succ j.2
        have h2m : (2 * (m₁ : ℝ)) * h = 2 * (R + 1) := by dsimp only [h]; field_simp [hm₁_ne]
        linarith [mul_le_mul_of_nonneg_right hj hh_pos.le]
      have hY_ex : ∀ j : Fin (2 * m₁ + 1), ∃ Y : Ω → ℝ,
          Measurable[ℱ 0] Y ∧ (fun ω ↦ Z₀ ω (grid j)) =ᵐ[μ] Y := fun j ↦ by
        obtain ⟨Y, hYm, hYae⟩ := hZ.adapted ⟨0, h0⟩ (grid j)
        refine ⟨Y, hYm, hYae.mono fun ω hω ↦ ?_⟩
        dsimp only at hω ⊢; rw [← hZ.init h0 ω (grid j), hω]
      choose Y hYm hYae using hY_ex
      let E_bd : ℕ → Set Ω := fun K ↦
        {ω : Ω | (K : ℝ) * η < ∑ j : Fin (2 * m₁ + 1), |Y j ω|}
      have hE_bd_m : ∀ K, MeasurableSet (E_bd K) := fun K ↦
        measurableSet_lt measurable_const
          ((Finset.measurable_sum _ fun j _ ↦
            continuous_abs.measurable.comp (hYm j)).mono (ℱ.le 0) le_rfl)
      have hE_bd_anti : Antitone E_bd := fun K₁ K₂ hK ω hω ↦ by
        simp only [E_bd, mem_ofPred_eq] at hω ⊢
        exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right (by exact_mod_cast hK) hη.le) hω
      have hE_bd_empty : ⋂ K : ℕ, E_bd K = ∅ := by
        ext ω; simp only [mem_iInter, E_bd, mem_ofPred_eq, mem_empty_iff_false, iff_false]
        intro hall
        obtain ⟨K, hK⟩ := exists_nat_gt ((∑ j : Fin (2 * m₁ + 1), |Y j ω|) / η)
        exact lt_irrefl _ ((hall K).trans ((div_lt_iff₀ hη).mp hK))
      have hE_bd_tend : Tendsto (fun K ↦ μ (E_bd K)) atTop (𝓝 0) := by
        have h := tendsto_measure_iInter_atTop (μ := μ)
          (fun K ↦ (hE_bd_m K).nullMeasurableSet) hE_bd_anti ⟨0, measure_ne_top μ _⟩
        simpa only [Function.comp_def, hE_bd_empty, measure_empty] using h
      obtain ⟨K, hK_meas⟩ := (hE_bd_tend.eventually
        (gt_mem_nhds (ENNReal.ofReal_pos.mpr (by positivity : 0 < η ^ 4 / 2)))).exists
      let φ : Fin (2 * m₁ + 1) → ℝ → ℝ := fun j x ↦ linHat (-(R + 1)) h x j.1
      have hφ_cont : ∀ j, Continuous (φ j) := fun j ↦
        continuous_const.max (continuous_const.sub (((continuous_id.sub continuous_const).abs
          ).div_const h))
      have hφ_sum_le : ∀ x, ∑ j, φ j x ≤ 1 := fun x ↦ by
        rw [Fin.sum_univ_eq_sum_range]
        exact (linHat_sum_le_one_and_eq_one hh_pos (2 * m₁) x).1
      have hφ_sum_eq : ∀ x ∈ Icc (-(R + 1)) (R + 1), ∑ j, φ j x = 1 := fun x hx ↦ by
        rw [Fin.sum_univ_eq_sum_range]
        refine (linHat_sum_le_one_and_eq_one hh_pos (2 * m₁) x).2 hx.1 ?_
        have h2m : ((2 * m₁ : ℕ) : ℝ) * h = 2 * (R + 1) := by
          dsimp only [h]; push_cast; field_simp [hm₁_ne]
        linarith [hx.2]
      let YIdx := Fin (2 * m₁ + 1) → Fin (K + 1)
      let A : YIdx → Set Ω := fun y ↦
        ⋂ j : Fin (2 * m₁ + 1), {ω : Ω | min K ⌊max (Y j ω) 0 / η⌋₊ = (y j : ℕ)}
      have hA_m : ∀ y : YIdx, MeasurableSet[ℱ 0] (A y) := fun y ↦
        MeasurableSet.iInter fun j ↦ mem_preimage_min_natFloor_measurable (ℱ 0) (hYm j) K hη (y j).1
      let g : YIdx → C(ℝ, ℝ) := fun y ↦
        ⟨fun x ↦ χ x * ∑ j, ((y j : ℕ) : ℝ) * η * φ j x,
          by have := hφ_cont; fun_prop⟩
      have hg_nn : ∀ y x, 0 ≤ g y x := fun y x ↦
        mul_nonneg (trapezoidBump_nonneg 0 (R + 1) 1 x)
          (Finset.sum_nonneg fun j _ ↦ mul_nonneg (by positivity) (linHat_nonneg _ _ _ _))
      have hg_le : ∀ y x, g y x ≤ (K : ℝ) * η := fun y x ↦ by
        have h1 : χ x ≤ 1 := trapezoidBump_le_one 0 (R + 1) 1 x
        have h2 : ∑ j, ((y j : ℕ) : ℝ) * η * φ j x ≤ (K : ℝ) * η := by
          calc ∑ j, ((y j : ℕ) : ℝ) * η * φ j x
              ≤ ∑ j, ((K : ℝ) * η) * φ j x := Finset.sum_le_sum fun j _ ↦ by
                refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ hη.le)
                  (linHat_nonneg _ _ _ _)
                exact_mod_cast Nat.le_of_lt_succ (y j).2
            _ = ((K : ℝ) * η) * ∑ j, φ j x := by rw [← Finset.mul_sum]
            _ ≤ ((K : ℝ) * η) * 1 := mul_le_mul_of_nonneg_left (hφ_sum_le x) (by positivity)
            _ = (K : ℝ) * η := mul_one _
        calc χ x * ∑ j, ((y j : ℕ) : ℝ) * η * φ j x
            ≤ 1 * ((K : ℝ) * η) := mul_le_mul h1 h2
              (Finset.sum_nonneg fun j _ ↦ mul_nonneg (by positivity) (linHat_nonneg _ _ _ _))
              zero_le_one
          _ = (K : ℝ) * η := one_mul _
      have hg_sub : ∀ y : YIdx, HasSubexpGrowth (g y) := fun y ↦
        ⟨(K : ℝ) * η, by positivity, 0, le_rfl, fun x ↦ by
          rw [zero_mul, Real.exp_zero, mul_one, abs_of_nonneg (hg_nn y x)]
          exact hg_le y x⟩
      let Z_y : YIdx → Ω → C(Icc (0 : ℝ) T, C(ℝ, ℝ)) := fun y ↦
        (exists_isWholeLineMildSheSolution hT hJ hα lam (hg_sub y)).choose
      have hZ_y : ∀ y : YIdx, IsWholeLineMildSheSolution μ ℱ T J α lam (g y) (Z_y y) := fun y ↦
        (exists_isWholeLineMildSheSolution hT hJ hα lam (hg_sub y)).choose_spec.1
      have hZ_y_nn : ∀ y : YIdx, ∀ᵐ ω ∂μ, ∀ (t : Icc (0 : ℝ) T) (x : ℝ), 0 ≤ Z_y y ω t x :=
        fun y ↦ mildShe_nonneg_ae hJ hα hT lam (hg_sub y) (hg_nn y) (hZ_y y)
      let y_of : Ω → YIdx := fun ω j ↦
        ⟨min K ⌊max (Y j ω) 0 / η⌋₊, Nat.lt_succ_of_le (min_le_left _ _)⟩
      have hy_mem : ∀ ω : Ω, ω ∈ A (y_of ω) := fun ω ↦ mem_iInter.mpr fun _ ↦ rfl
      have hy_uniq : ∀ (ω : Ω) (y : YIdx), ω ∈ A y → y = y_of ω := fun ω y hy ↦ by
        ext j; have h := mem_iInter.mp hy j; exact h.symm
      let Z₀_n : Ω → C(ℝ, ℝ) := fun ω ↦ ∑ y : YIdx, (A y).indicator (fun _ ↦ (1 : ℝ)) ω • g y
      let Z_n : Ω → C(Icc (0 : ℝ) T, C(ℝ, ℝ)) :=
        fun ω ↦ ∑ y : YIdx, (A y).indicator (fun _ ↦ (1 : ℝ)) ω • Z_y y ω
      have hZ_n_sol : IsWholeLineMildSheSolutionRandomInit μ ℱ T J α lam Z₀_n Z_n := by
        have hstep : ∀ s : Finset YIdx, IsWholeLineMildSheSolutionRandomInit μ ℱ T J α lam
            (fun ω ↦ ∑ y ∈ s, (A y).indicator (fun _ ↦ (1 : ℝ)) ω • g y)
            (fun ω ↦ ∑ y ∈ s, (A y).indicator (fun _ ↦ (1 : ℝ)) ω • Z_y y ω) := by
          classical
          intro s; induction s using Finset.induction_on with
          | empty =>
            simpa only [Finset.sum_empty] using isWholeLineMildSheSolutionRandomInit_zero hJ
          | insert y s hy ih =>
            simp_rw [Finset.sum_insert hy]
            exact ((IsWholeLineMildSheSolution.toRandomInit (hZ_y y)).mul_indicator hJ
              (hA_m y)).add hJ hα ih
        exact hstep Finset.univ
      have hZ_n_nn : ∀ᵐ ω ∂μ, ∀ (t : Icc (0 : ℝ) T) (x : ℝ), 0 ≤ Z_n ω t x := by
        filter_upwards [ae_all_iff.mpr hZ_y_nn] with ω hω t x
        change (∑ y : YIdx, (A y).indicator (fun _ ↦ (1 : ℝ)) ω • Z_y y ω) t x ≥ 0
        rw [ContinuousMap.coe_sum, Finset.sum_apply, ContinuousMap.coe_sum, Finset.sum_apply]
        refine Finset.sum_nonneg fun y _ ↦ ?_
        by_cases hmem : ω ∈ A y
        · simp [hmem, hω y t x]
        · simp [hmem]
      have hZ₀_n_eval : ∀ ω x, Z₀_n ω x = g (y_of ω) x := fun ω x ↦ by
        change (∑ y : YIdx, (A y).indicator (fun _ ↦ (1 : ℝ)) ω • g y) x = _
        rw [ContinuousMap.coe_sum, Finset.sum_apply,
          Finset.sum_eq_single (y_of ω) (fun y _ hne ↦ by
            have hn : ω ∉ A y := fun hmem ↦ hne (hy_uniq ω y hmem)
            simp [hn]) (fun h ↦ absurd (Finset.mem_univ _) h)]
        simp [hy_mem ω]
      have hNull_Y : ∀ᵐ ω ∂μ, ∀ j, Z₀ ω (grid j) = Y j ω := ae_all_iff.mpr hYae
      let Null : Set Ω :=
        (⋃ q : ℚ, {ω : Ω | Z₀ ω (q : ℝ) < 0}) ∪
          (⋃ j : Fin (2 * m₁ + 1), {ω : Ω | Z₀ ω (grid j) ≠ Y j ω})
      have hNull_m : MeasurableSet Null :=
        (MeasurableSet.iUnion fun q : ℚ ↦
          ((continuous_eval_const (q : ℝ)).measurable.comp hZ₀_m)
            (measurableSet_Iio (a := (0 : ℝ)))).union
          (MeasurableSet.iUnion fun j ↦ MeasurableSet.compl (measurableSet_eq_fun
            ((continuous_eval_const (grid j)).measurable.comp hZ₀_m)
            ((hYm j).mono (ℱ.le 0) le_rfl)))
      have hNull_zero : μ Null = 0 := by
        have h1 : μ (⋃ q : ℚ, {ω : Ω | Z₀ ω (q : ℝ) < 0}) = 0 := by
          rw [measure_iUnion_null_iff]; intro q
          rw [show {ω : Ω | Z₀ ω (q : ℝ) < 0} = {ω : Ω | ¬ 0 ≤ Z₀ ω (q : ℝ)} from by ext ω; simp,
            ← ae_iff]
          exact hZ₀_nn.mono fun ω hω ↦ hω q
        have h2 : μ (⋃ j : Fin (2 * m₁ + 1), {ω : Ω | Z₀ ω (grid j) ≠ Y j ω}) = 0 := by
          rw [measure_iUnion_null_iff]; intro j; rw [← ae_iff]
          exact (hYae j).mono fun ω hω ↦ hω
        exact nonpos_iff_eq_zero.mp ((measure_union_le _ _).trans (by rw [h1, h2, add_zero]))
      have hNull_prop : ∀ ω ∉ Null, (∀ y : ℝ, 0 ≤ Z₀ ω y) ∧ (∀ j, Z₀ ω (grid j) = Y j ω) := by
        intro ω hω
        simp only [Null, mem_union, not_or, mem_iUnion, not_exists, mem_ofPred_eq, not_lt,
          not_ne_iff] at hω
        refine ⟨fun y ↦ ?_, hω.2⟩
        have hcl : closure (range ((↑) : ℚ → ℝ)) ⊆ (Z₀ ω) ⁻¹' Ici 0 :=
          closure_minimal (fun x hx ↦ by obtain ⟨q, rfl⟩ := hx; exact hω.1 q)
            (isClosed_Ici.preimage (Z₀ ω).continuous)
        exact hcl ((Rat.denseRange_cast (𝕜 := ℝ)).closure_range.symm ▸ mem_univ y)
      have hGood_dom : ∀ ω ∉ Null, ∀ x : ℝ,
          0 ≤ Z₀_n ω x ∧ Z₀_n ω x ≤ ∑ j, φ j x * Z₀ ω (grid j) := fun ω hω x ↦ by
        obtain ⟨hnn, hYeq⟩ := hNull_prop ω hω
        rw [hZ₀_n_eval ω x]
        refine ⟨hg_nn (y_of ω) x, ?_⟩
        dsimp only [g]
        calc χ x * ∑ j, ((y_of ω j : ℕ) : ℝ) * η * φ j x
            ≤ 1 * ∑ j, ((y_of ω j : ℕ) : ℝ) * η * φ j x :=
              mul_le_mul_of_nonneg_right (trapezoidBump_le_one 0 (R + 1) 1 x)
                (Finset.sum_nonneg fun j _ ↦ mul_nonneg (by positivity) (linHat_nonneg _ _ _ _))
          _ = ∑ j, ((y_of ω j : ℕ) : ℝ) * η * φ j x := one_mul _
          _ ≤ ∑ j, φ j x * Z₀ ω (grid j) := Finset.sum_le_sum fun j _ ↦ by
              have hle : ((y_of ω j : ℕ) : ℝ) * η ≤ Z₀ ω (grid j) := by
                have hm1 : ((y_of ω j : ℕ) : ℝ) ≤ (⌊max (Y j ω) 0 / η⌋₊ : ℝ) := by
                  dsimp only [y_of]
                  exact_mod_cast min_le_right K ⌊max (Y j ω) 0 / η⌋₊
                calc ((y_of ω j : ℕ) : ℝ) * η
                    ≤ (⌊max (Y j ω) 0 / η⌋₊ : ℝ) * η := mul_le_mul_of_nonneg_right hm1 hη.le
                  _ ≤ (max (Y j ω) 0 / η) * η :=
                      mul_le_mul_of_nonneg_right
                        (Nat.floor_le (div_nonneg (le_max_right _ _) hη.le)) hη.le
                  _ = max (Y j ω) 0 := div_mul_cancel₀ _ hη.ne'
                  _ = Z₀ ω (grid j) := by rw [← hYeq j, max_eq_left (hnn (grid j))]
              exact (mul_le_mul_of_nonneg_right hle (linHat_nonneg _ _ _ _)).trans_eq (mul_comm _ _)
      have hZ₀_n_mem4 : ∀ x : ℝ, MemLp (fun ω ↦ Z₀_n ω x) 4 μ := fun x ↦ by
        refine MemLp.of_bound ?_ ((K : ℝ) * η) (.of_forall fun ω ↦ ?_)
        · exact ((continuous_eval_const x).measurable.comp (Finset.measurable_sum _ fun y _ ↦
            ((measurable_const.indicator (hA_m y)).mono (ℱ.le 0) le_rfl).smul_const (g y))
            ).aestronglyMeasurable
        · rw [Real.norm_eq_abs, hZ₀_n_eval ω x, abs_of_nonneg (hg_nn _ x)]
          exact hg_le (y_of ω) x
      have hZ₀_n_L4_bd : ∀ x : ℝ, ∫ ω, (Z₀_n ω x) ^ 4 ∂μ ≤
          (C₄ * Real.exp b) * Real.exp (b * |x|) := fun x ↦ by
        have hmaj : ∀ᵐ ω ∂μ, (Z₀_n ω x) ^ 4 ≤ ∑ j, φ j x * (Z₀ ω (grid j)) ^ 4 := by
          filter_upwards [compl_mem_ae_iff.mpr hNull_zero] with ω hω
          obtain ⟨h0, h1⟩ := hGood_dom ω hω x
          calc (Z₀_n ω x) ^ 4 ≤ (∑ j, φ j x * Z₀ ω (grid j)) ^ 4 := pow_le_pow_left₀ h0 h1 4
            _ ≤ ∑ j, φ j x * (Z₀ ω (grid j)) ^ 4 :=
                pow_four_sum_mul_le_of_sum_le_one (fun j ↦ linHat_nonneg _ _ _ _) (hφ_sum_le x)
        have h4_int : ∀ j, Integrable (fun ω ↦ (Z₀ ω (grid j)) ^ 4) μ := fun j ↦
          integrable_pow_four_of_memLp (hZ₀_L4 (grid j)).1
        have hZn4_int : Integrable (fun ω ↦ (Z₀_n ω x) ^ 4) μ :=
          integrable_pow_four_of_memLp (hZ₀_n_mem4 x)
        refine (integral_mono_ae hZn4_int (integrable_finsetSum _ fun j _ ↦
          (h4_int j).const_mul (φ j x)) hmaj).trans ?_
        rw [integral_finsetSum _ fun j _ ↦ (h4_int j).const_mul (φ j x)]
        calc ∑ j : Fin (2 * m₁ + 1), ∫ ω, φ j x * (Z₀ ω (grid j)) ^ 4 ∂μ
            = ∑ j : Fin (2 * m₁ + 1), φ j x * ∫ ω, (Z₀ ω (grid j)) ^ 4 ∂μ :=
              Finset.sum_congr rfl fun j _ ↦ MeasureTheory.integral_const_mul _ _
          _ ≤ ∑ j : Fin (2 * m₁ + 1), φ j x * (C₄ * Real.exp b * Real.exp (b * |x|)) :=
              Finset.sum_le_sum fun j _ ↦ by
                by_cases hφ0 : φ j x = 0
                · simp [hφ0]
                · have hlt : |x - grid j| < h := by
                    by_contra hge
                    exact hφ0 (linHat_eq_zero_of_abs_ge hh_pos (not_lt.mp hge))
                  have hgj : |grid j| ≤ |x| + 1 := by
                    have habs : |grid j| ≤ |x| + |x - grid j| := by
                      simpa only [sub_sub_cancel] using abs_sub x (x - grid j)
                    linarith [hlt.le.trans hh_le_one]
                  have hexp : Real.exp (b * |grid j|) ≤ Real.exp b * Real.exp (b * |x|) := by
                    rw [← Real.exp_add]
                    exact Real.exp_le_exp.mpr (by nlinarith [hb])
                  exact mul_le_mul_of_nonneg_left ((hZ₀_L4 (grid j)).2.trans
                    ((mul_le_mul_of_nonneg_left hexp hC₄).trans_eq (by ring)))
                    (linHat_nonneg _ _ _ _)
          _ = (C₄ * Real.exp b * Real.exp (b * |x|)) * ∑ j, φ j x := by
              rw [← Finset.sum_mul, mul_comm]
          _ ≤ (C₄ * Real.exp b) * Real.exp (b * |x|) := by
              have h1 := mul_le_mul_of_nonneg_left (hφ_sum_le x) (by positivity :
                0 ≤ C₄ * Real.exp b * Real.exp (b * |x|))
              linarith
      have hZ₀_n_L2_bd : ∀ x : ℝ, ∫ ω, (Z₀_n ω x) ^ 2 ∂μ ≤
          (Real.sqrt C₄ * Real.exp (b / 2)) * Real.exp ((b / 2) * |x|) := fun x ↦
        (integral_sq_le_sqrt_integral_pow_four (hZ₀_n_mem4 x) (by positivity)
          (hZ₀_n_L4_bd x)).trans_eq (by
          rw [Real.sqrt_mul (by positivity), Real.sqrt_mul hC₄]
          have h1 : Real.sqrt (Real.exp b) = Real.exp (b / 2) := by
            rw [Real.sqrt_eq_iff_eq_sq (Real.exp_pos _).le (Real.exp_pos _).le, sq, ← Real.exp_add]
            congr 1; ring
          have h2 : Real.sqrt (Real.exp (b * |x|)) = Real.exp (b / 2 * |x|) := by
            rw [Real.sqrt_eq_iff_eq_sq (Real.exp_pos _).le (Real.exp_pos _).le, sq, ← Real.exp_add]
            congr 1; ring
          rw [h1, h2, mul_assoc])
      let Bad : Set Ω := E_osc m ∪ E_bd K ∪ Null
      have hBad_m : MeasurableSet Bad := ((hE_osc_m m).union (hE_bd_m K)).union hNull_m
      have hBad_meas : μ.real Bad ≤ η ^ 4 := by
        have hmu : μ Bad ≤ ENNReal.ofReal (η ^ 4) := by
          calc μ Bad ≤ μ (E_osc m ∪ E_bd K) + μ Null := measure_union_le _ _
            _ ≤ (μ (E_osc m) + μ (E_bd K)) + 0 := add_le_add (measure_union_le _ _) hNull_zero.le
            _ ≤ ENNReal.ofReal (η ^ 4 / 2) + ENNReal.ofReal (η ^ 4 / 2) := by
                rw [add_zero]; exact add_le_add hm_meas.le hK_meas.le
            _ = ENNReal.ofReal (η ^ 4) := by
                rw [← ENNReal.ofReal_add (by positivity) (by positivity), add_halves]
        exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hmu).trans_eq
          (ENNReal.toReal_ofReal (by positivity))
      refine ⟨Z₀_n, Z_n, hZ_n_sol, hZ_n_nn, fun x ↦ ?_⟩
      have hdiff_mem4 : MemLp (fun ω ↦ Z₀_n ω x - Z₀ ω x) 4 μ :=
        (hZ₀_n_mem4 x).sub (hZ₀_L4 x).1
      have hdiff_mem2 : MemLp (fun ω ↦ Z₀_n ω x - Z₀ ω x) 2 μ :=
        hdiff_mem4.mono_exponent (by norm_num)
      refine ⟨hdiff_mem2, ?_⟩
      by_cases hxR : |x| ≤ R
      · have hx_cc : x ∈ Icc (-(R + 1)) (R + 1) := by
          have h1 := abs_le.mp hxR; exact ⟨by linarith, by linarith⟩
        have hχ1 : χ x = 1 :=
          trapezoidBump_eq_one_of_abs_le zero_lt_one
            (by simpa only [sub_zero, add_sub_cancel_right])
        have hsum1 : ∑ j, φ j x = 1 := hφ_sum_eq x hx_cc
        have hGood_err : ∀ ω ∉ Bad, (Z₀_n ω x - Z₀ ω x) ^ 2 ≤ (9 / 4) * η ^ 2 := fun ω hω ↦ by
          have hω_osc : ω ∉ E_osc m := fun h ↦ hω (Or.inl (Or.inl h))
          have hω_bd : ω ∉ E_bd K := fun h ↦ hω (Or.inl (Or.inr h))
          have hω_null : ω ∉ Null := fun h ↦ hω (Or.inr h)
          obtain ⟨hnn, hYeq⟩ := hNull_prop ω hω_null
          have hbd_sum : ∑ j : Fin (2 * m₁ + 1), |Y j ω| ≤ (K : ℝ) * η := by
            simpa only [E_bd, mem_ofPred_eq, not_lt] using hω_bd
          have hy_err : ∀ j, |((y_of ω j : ℕ) : ℝ) * η - Z₀ ω (grid j)| ≤ η := fun j ↦ by
            have hYj_nn : 0 ≤ Y j ω := by rw [← hYeq j]; exact hnn (grid j)
            have hYj_le : Y j ω ≤ (K : ℝ) * η := by
              calc Y j ω ≤ |Y j ω| := le_abs_self _
                _ ≤ ∑ j' : Fin (2 * m₁ + 1), |Y j' ω| :=
                    Finset.single_le_sum (f := fun j' ↦ |Y j' ω|) (fun _ _ ↦ abs_nonneg _)
                      (Finset.mem_univ j)
                _ ≤ (K : ℝ) * η := hbd_sum
            have hfl_le : ⌊max (Y j ω) 0 / η⌋₊ ≤ K := by
              refine Nat.le_of_lt_succ ((Nat.floor_lt (div_nonneg (le_max_right _ _) hη.le)).mpr ?_)
              rw [max_eq_left hYj_nn, div_lt_iff₀ hη]
              exact hYj_le.trans_lt (by push_cast; linarith)
            have hyj : (y_of ω j : ℕ) = ⌊Y j ω / η⌋₊ := by
              dsimp only [y_of]
              rw [max_eq_left hYj_nn, min_eq_right (by rwa [max_eq_left hYj_nn] at hfl_le)]
            rw [hyj, hYeq j]
            have h1 := Nat.floor_le (div_nonneg hYj_nn hη.le)
            have h2 := Nat.lt_floor_add_one (Y j ω / η)
            rw [le_div_iff₀ hη] at h1; rw [div_lt_iff₀ hη] at h2
            exact abs_le.mpr ⟨by linarith, by linarith⟩
          have hosc_err : ∀ j, φ j x ≠ 0 → |Z₀ ω (grid j) - Z₀ ω x| ≤ η / 2 := fun j hφ0 ↦ by
            have hlt : |x - grid j| < h := by
              by_contra hge
              exact hφ0 (linHat_eq_zero_of_abs_ge hh_pos (not_lt.mp hge))
            let qj : ℚ := -((n : ℚ) + 2) + (j.1 : ℚ) * (((n : ℚ) + 2) / (m₁ : ℚ))
            have hqj : (qj : ℝ) = grid j := by
              dsimp only [qj, grid, h, R]; push_cast; ring
            obtain ⟨v, hv_mem, hv_tend⟩ := mem_closure_iff_seq_limit.mp
              ((Rat.denseRange_cast (𝕜 := ℝ)).closure_range.symm ▸ mem_univ x)
            choose q_seq hq_eq using hv_mem
            have hq_tend : Tendsto (fun k ↦ (q_seq k : ℝ)) atTop (𝓝 x) := by
              simpa only [hq_eq] using hv_tend
            have hx_oo : x ∈ Ioo (-(R + 1)) (R + 1) := by
              have h1 := abs_le.mp hxR; exact ⟨by linarith, by linarith⟩
            have hev_mem : ∀ᶠ k in atTop, (q_seq k : ℝ) ∈ Icc (-(R + 1)) (R + 1) :=
              (hq_tend.eventually (isOpen_Ioo.mem_nhds hx_oo)).mono fun _ hk ↦
                Ioo_subset_Icc_self hk
            have hdist_tend : Tendsto (fun k ↦ |(q_seq k : ℝ) - (qj : ℝ)|) atTop
                (𝓝 |x - grid j|) := by
              rw [hqj]
              exact ((continuous_abs.comp (continuous_id.sub continuous_const)).tendsto x).comp
                hq_tend
            have hbound_lt : |x - grid j| < 2 * (R + 1) / ((m : ℝ) + 1) := by
              have hm1' : (m₁ : ℝ) = (m : ℝ) + 1 := by dsimp only [m₁]; push_cast; rfl
              calc |x - grid j| < h := hlt
                _ = (R + 1) / ((m : ℝ) + 1) := by dsimp only [h]; rw [hm1']
                _ < 2 * (R + 1) / ((m : ℝ) + 1) :=
                    div_lt_div_of_pos_right (by linarith) (by positivity)
            have hev_dist : ∀ᶠ k in atTop,
                |(q_seq k : ℝ) - (qj : ℝ)| ≤ 2 * (R + 1) / ((m : ℝ) + 1) :=
              (hdist_tend.eventually (gt_mem_nhds hbound_lt)).mono fun _ hk ↦ hk.le
            have hev_osc : ∀ᶠ k in atTop, |Z₀ ω (q_seq k : ℝ) - Z₀ ω (grid j)| ≤ η / 2 :=
              (hev_mem.and hev_dist).mono fun k ⟨hk1, hk2⟩ ↦ by
                rw [← hqj]
                by_contra hgt
                exact hω_osc (mem_iUnion.mpr ⟨⟨(q_seq k, qj), hk1, hqj ▸ hgrid_mem j, hk2⟩,
                  lt_of_not_ge hgt⟩)
            have hZ_tend : Tendsto (fun k ↦ |Z₀ ω (grid j) - Z₀ ω (q_seq k : ℝ)|) atTop
                (𝓝 |Z₀ ω (grid j) - Z₀ ω x|) :=
              ((continuous_abs.comp (continuous_const.sub (Z₀ ω).continuous)).tendsto x).comp
                hq_tend
            exact le_of_tendsto hZ_tend (hev_osc.mono fun k hk ↦ by rwa [abs_sub_comm])
          have htot : |Z₀_n ω x - Z₀ ω x| ≤ (3 / 2) * η := by
            rw [hZ₀_n_eval ω x]
            change |χ x * (∑ j, ((y_of ω j : ℕ) : ℝ) * η * φ j x) - Z₀ ω x| ≤ (3 / 2) * η
            rw [hχ1, one_mul]
            have hsub : (∑ j, ((y_of ω j : ℕ) : ℝ) * η * φ j x) - Z₀ ω x =
                ∑ j, φ j x * (((y_of ω j : ℕ) : ℝ) * η - Z₀ ω x) := by
              calc (∑ j, ((y_of ω j : ℕ) : ℝ) * η * φ j x) - Z₀ ω x
                  = (∑ j, ((y_of ω j : ℕ) : ℝ) * η * φ j x) - Z₀ ω x * ∑ j, φ j x := by
                    rw [hsum1, mul_one]
                _ = ∑ j, φ j x * (((y_of ω j : ℕ) : ℝ) * η - Z₀ ω x) := by
                    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
                    exact Finset.sum_congr rfl fun j _ ↦ by ring
            rw [hsub]
            calc |∑ j, φ j x * (((y_of ω j : ℕ) : ℝ) * η - Z₀ ω x)|
                ≤ ∑ j, |φ j x * (((y_of ω j : ℕ) : ℝ) * η - Z₀ ω x)| :=
                  Finset.abs_sum_le_sum_abs _ _
              _ ≤ ∑ j, φ j x * ((3 / 2) * η) := Finset.sum_le_sum fun j _ ↦ by
                  rw [abs_mul, abs_of_nonneg (linHat_nonneg _ _ _ _)]
                  by_cases hφ0 : φ j x = 0
                  · rw [show linHat (-(R + 1)) h x ↑j = 0 from hφ0, hφ0, zero_mul, zero_mul]
                  · refine mul_le_mul_of_nonneg_left ?_ (linHat_nonneg _ _ _ _)
                    calc |((y_of ω j : ℕ) : ℝ) * η - Z₀ ω x|
                        ≤ |((y_of ω j : ℕ) : ℝ) * η - Z₀ ω (grid j)| +
                            |Z₀ ω (grid j) - Z₀ ω x| := abs_sub_le _ _ _
                      _ ≤ η + η / 2 := add_le_add (hy_err j) (hosc_err j hφ0)
                      _ = (3 / 2) * η := by ring
              _ = (3 / 2) * η := by rw [← Finset.sum_mul, hsum1, one_mul]
          rw [← sq_abs (Z₀_n ω x - Z₀ ω x)]
          exact (pow_le_pow_left₀ (abs_nonneg _) htot 2).trans_eq (by ring)
        have hdiff_sq_int : Integrable (fun ω ↦ (Z₀_n ω x - Z₀ ω x) ^ 2) μ :=
          hdiff_mem2.integrable_sq
        have hdiff_pow4_int : Integrable (fun ω ↦ (Z₀_n ω x - Z₀ ω x) ^ 4) μ :=
          integrable_pow_four_of_memLp hdiff_mem4
        have hdiff_L4_bd : ∫ ω, (Z₀_n ω x - Z₀ ω x) ^ 4 ∂μ ≤
            8 * (C₄ * Real.exp b + C₄) * Real.exp (b * |x|) := by
          have hZn4 := integrable_pow_four_of_memLp (hZ₀_n_mem4 x)
          have hZ4 := integrable_pow_four_of_memLp (hZ₀_L4 x).1
          refine (integral_mono hdiff_pow4_int ((hZn4.const_mul 8).add (hZ4.const_mul 8)) fun ω ↦
            ?_).trans ?_
          · dsimp only [Pi.add_apply]
            have hsq : (Z₀_n ω x - Z₀ ω x) ^ 2 ≤ 2 * (Z₀_n ω x ^ 2 + Z₀ ω x ^ 2) := by
              nlinarith [sq_nonneg (Z₀_n ω x + Z₀ ω x)]
            have h4a : (Z₀_n ω x - Z₀ ω x) ^ 4 ≤ 4 * (Z₀_n ω x ^ 2 + Z₀ ω x ^ 2) ^ 2 := by
              nlinarith [sq_nonneg (Z₀_n ω x - Z₀ ω x)]
            have h4b : (Z₀_n ω x ^ 2 + Z₀ ω x ^ 2) ^ 2 ≤ 2 * (Z₀_n ω x ^ 4 + Z₀ ω x ^ 4) := by
              nlinarith [sq_nonneg (Z₀_n ω x ^ 2 - Z₀ ω x ^ 2)]
            linarith
          · simp only [Pi.add_apply]
            rw [integral_add (hZn4.const_mul 8) (hZ4.const_mul 8), MeasureTheory.integral_const_mul,
              MeasureTheory.integral_const_mul]
            have hL1 := hZ₀_n_L4_bd x
            have hL2 := (hZ₀_L4 x).2
            linarith
        have hBadC_bd : ∫ ω in Badᶜ, (Z₀_n ω x - Z₀ ω x) ^ 2 ∂μ ≤ (9 / 4) * η ^ 2 := by
          calc ∫ ω in Badᶜ, (Z₀_n ω x - Z₀ ω x) ^ 2 ∂μ
              ≤ ∫ _ in Badᶜ, ((9 / 4) * η ^ 2 : ℝ) ∂μ :=
                setIntegral_mono_on hdiff_sq_int.integrableOn (integrableOn_const)
                  hBad_m.compl fun ω hω ↦ hGood_err ω hω
            _ = (9 / 4) * η ^ 2 * μ.real Badᶜ := by
                rw [setIntegral_const, smul_eq_mul, mul_comm]
            _ ≤ (9 / 4) * η ^ 2 * 1 :=
                mul_le_mul_of_nonneg_left ((measureReal_mono (subset_univ _)).trans_eq
                  probReal_univ) (by positivity)
            _ = (9 / 4) * η ^ 2 := mul_one _
        have hBad_bd : ∫ ω in Bad, (Z₀_n ω x - Z₀ ω x) ^ 2 ∂μ ≤
            (1 / 2) * η ^ 2 + 4 * (C₄ * Real.exp b + C₄) * η ^ 2 * Real.exp (b * |x|) := by
          have hpt : ∀ ω : Ω, (Z₀_n ω x - Z₀ ω x) ^ 2 ≤
              1 / (2 * η ^ 2) + (η ^ 2 / 2) * (Z₀_n ω x - Z₀ ω x) ^ 4 := fun ω ↦ by
            have hsq : 0 ≤ (1 - η ^ 2 * (Z₀_n ω x - Z₀ ω x) ^ 2) ^ 2 := sq_nonneg _
            have hmul : 2 * η ^ 2 * (Z₀_n ω x - Z₀ ω x) ^ 2 ≤
                1 + η ^ 4 * (Z₀_n ω x - Z₀ ω x) ^ 4 := by nlinarith
            calc (Z₀_n ω x - Z₀ ω x) ^ 2
                = (2 * η ^ 2 * (Z₀_n ω x - Z₀ ω x) ^ 2) / (2 * η ^ 2) := by field_simp
              _ ≤ (1 + η ^ 4 * (Z₀_n ω x - Z₀ ω x) ^ 4) / (2 * η ^ 2) :=
                  div_le_div_of_nonneg_right hmul (by positivity)
              _ = 1 / (2 * η ^ 2) + (η ^ 2 / 2) * (Z₀_n ω x - Z₀ ω x) ^ 4 := by field_simp
          calc ∫ ω in Bad, (Z₀_n ω x - Z₀ ω x) ^ 2 ∂μ
              ≤ ∫ ω in Bad, (1 / (2 * η ^ 2) + (η ^ 2 / 2) * (Z₀_n ω x - Z₀ ω x) ^ 4) ∂μ :=
                setIntegral_mono hdiff_sq_int.integrableOn
                  ((integrableOn_const).add (hdiff_pow4_int.const_mul _).integrableOn) hpt
            _ = (∫ _ in Bad, (1 / (2 * η ^ 2) : ℝ) ∂μ) +
                  (η ^ 2 / 2) * ∫ ω in Bad, (Z₀_n ω x - Z₀ ω x) ^ 4 ∂μ := by
                rw [integral_add integrableOn_const (hdiff_pow4_int.const_mul _).integrableOn,
                  MeasureTheory.integral_const_mul]
            _ ≤ (1 / (2 * η ^ 2)) * μ.real Bad +
                  (η ^ 2 / 2) * ∫ ω, (Z₀_n ω x - Z₀ ω x) ^ 4 ∂μ := by
                rw [setIntegral_const, smul_eq_mul, mul_comm (μ.real Bad)]
                exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
                  (setIntegral_le_integral hdiff_pow4_int (.of_forall fun ω ↦ by
                    dsimp only [Pi.zero_apply]
                    exact (sq_nonneg ((Z₀_n ω x - Z₀ ω x) ^ 2)).trans_eq (by ring)))
                  (by positivity))
            _ ≤ (1 / (2 * η ^ 2)) * η ^ 4 +
                  (η ^ 2 / 2) * (8 * (C₄ * Real.exp b + C₄) * Real.exp (b * |x|)) :=
                add_le_add (mul_le_mul_of_nonneg_left hBad_meas (by positivity))
                  (mul_le_mul_of_nonneg_left hdiff_L4_bd (by positivity))
            _ = (1 / 2) * η ^ 2 + 4 * (C₄ * Real.exp b + C₄) * η ^ 2 * Real.exp (b * |x|) := by
                field_simp; ring
        have htot : ∫ ω, (Z₀_n ω x - Z₀ ω x) ^ 2 ∂μ =
            (∫ ω in Bad, (Z₀_n ω x - Z₀ ω x) ^ 2 ∂μ) +
              (∫ ω in Badᶜ, (Z₀_n ω x - Z₀ ω x) ^ 2 ∂μ) :=
          (integral_add_compl hBad_m hdiff_sq_int).symm
        rw [htot]
        have hexp1 : 1 ≤ Real.exp (a_fix * |x|) := Real.one_le_exp (by positivity)
        have hexpb : Real.exp (b * |x|) ≤ Real.exp (a_fix * |x|) :=
          Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by dsimp only [a_fix]; linarith)
            (abs_nonneg x))
        have hη_le : η ^ 2 ≤ η ^ 2 + Real.exp (-R) := le_add_of_nonneg_right (Real.exp_pos _).le
        calc (∫ ω in Bad, (Z₀_n ω x - Z₀ ω x) ^ 2 ∂μ) +
              (∫ ω in Badᶜ, (Z₀_n ω x - Z₀ ω x) ^ 2 ∂μ)
            ≤ (11 / 4) * η ^ 2 + 4 * (C₄ * Real.exp b + C₄) * η ^ 2 * Real.exp (b * |x|) := by
              linarith
          _ ≤ 3 * η ^ 2 * Real.exp (a_fix * |x|) +
                4 * (C₄ * Real.exp b + C₄) * η ^ 2 * Real.exp (a_fix * |x|) := by
              refine add_le_add ?_ (mul_le_mul_of_nonneg_left hexpb (by positivity))
              nlinarith [sq_nonneg η]
          _ = (3 + 4 * (C₄ * Real.exp b + C₄)) * η ^ 2 * Real.exp (a_fix * |x|) := by ring
          _ ≤ C_unif * (η ^ 2 + Real.exp (-R)) * Real.exp (a_fix * |x|) := by
              refine mul_le_mul_of_nonneg_right (mul_le_mul (le_max_left _ _) hη_le
                (by positivity) (by positivity)) (Real.exp_pos _).le
      · have hxgt : R < |x| := lt_of_not_ge hxR
        have h2 : ∀ ω : Ω, (Z₀_n ω x - Z₀ ω x) ^ 2 ≤ 2 * (Z₀_n ω x) ^ 2 + 2 * (Z₀ ω x) ^ 2 :=
          fun ω ↦ by nlinarith [sq_nonneg (Z₀_n ω x + Z₀ ω x)]
        have hi1 : Integrable (fun ω ↦ (Z₀_n ω x) ^ 2) μ :=
          ((hZ₀_n_mem4 x).mono_exponent (by norm_num)).integrable_sq
        have hi2 : Integrable (fun ω ↦ (Z₀ ω x) ^ 2) μ := (hZ₀_L2 x).1.integrable_sq
        have hle : ∫ ω, (Z₀_n ω x - Z₀ ω x) ^ 2 ∂μ ≤
            2 * (Real.sqrt C₄ * Real.exp (b / 2) + Real.sqrt C₄) * Real.exp ((b / 2) * |x|) := by
          refine (integral_mono hdiff_mem2.integrable_sq
            ((hi1.const_mul 2).add (hi2.const_mul 2)) h2).trans ?_
          simp only [Pi.add_apply]
          rw [integral_add (hi1.const_mul 2) (hi2.const_mul 2), MeasureTheory.integral_const_mul,
            MeasureTheory.integral_const_mul]
          linarith [hZ₀_n_L2_bd x, (hZ₀_L2 x).2]
        have hexp_dom : Real.exp ((b / 2) * |x|) ≤ Real.exp (-R) * Real.exp (a_fix * |x|) := by
          rw [← Real.exp_add]
          exact Real.exp_le_exp.mpr (by
            dsimp only [a_fix]
            have hbx : 0 ≤ (b / 2) * |x| := by positivity
            nlinarith [hxgt])
        have hR_le : Real.exp (-R) ≤ η ^ 2 + Real.exp (-R) :=
          le_add_of_nonneg_left (sq_nonneg η)
        refine hle.trans ?_
        calc 2 * (Real.sqrt C₄ * Real.exp (b / 2) + Real.sqrt C₄) * Real.exp ((b / 2) * |x|)
            ≤ C_unif * (Real.exp (-R) * Real.exp (a_fix * |x|)) :=
              mul_le_mul (le_max_right _ _) hexp_dom (Real.exp_pos _).le (by positivity)
          _ = C_unif * Real.exp (-R) * Real.exp (a_fix * |x|) := by ring
          _ ≤ C_unif * (η ^ 2 + Real.exp (-R)) * Real.exp (a_fix * |x|) :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hR_le (by positivity))
                (Real.exp_pos _).le
    obtain ⟨C_unif, hC_unif, hunif⟩ := hC₄_L4_unif
    choose Z₀_n Z_n hZ_n_sol hZ_n_nn hZ_n_bd using hunif
    obtain ⟨_, _, _, _, hZ_bd⟩ := hZ.growth
    have hZn_bd : ∀ n (t : Icc (0 : ℝ) T) (x : ℝ), MemLp (fun ω ↦ Z_n n ω t x) 2 μ := fun n t x ↦ by
      obtain ⟨_, _, _, _, hbd⟩ := (hZ_n_sol n).growth
      exact (hbd t x).1
    refine nonneg_ae_of_forall_pointwise_Icc fun t x ↦ ?_
    let δ : ℕ → ℝ := fun n ↦
      C_unif * ((1 / ((n : ℝ) + 1)) ^ 2 + Real.exp (-((n : ℝ) + 1)))
    have hδ_nn : ∀ n : ℕ, 0 ≤ δ n := fun n ↦ by positivity
    have hδ_tend : Tendsto δ atTop (𝓝 0) := by
      have h1 : Tendsto (fun n : ℕ ↦ (1 / ((n : ℝ) + 1)) ^ 2) atTop (𝓝 0) := by
        simpa only [zero_pow two_ne_zero] using
          (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).pow 2
      have h2 : Tendsto (fun n : ℕ ↦ Real.exp (-((n : ℝ) + 1))) atTop (𝓝 0) :=
        Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
      simpa only [add_zero, mul_zero] using (h1.add h2).const_mul C_unif
    have hstab : ∀ n : ℕ, ∫ ω, (Z_n n ω t x - Z ω t x) ^ 2 ∂μ ≤
        sheStabilityConst α T lam a_fix * δ n * Real.exp (a_fix * |x|) := fun n ↦
      randomInit_l2_stability hα hT (hδ_nn n) ha_fix hJ (hZ_n_sol n) hZ (hZ_n_bd n) t x
    have htend : Tendsto (fun n ↦ ∫ ω, (Z_n n ω t x - Z ω t x) ^ 2 ∂μ) atTop (𝓝 0) := by
      have hlim : Tendsto (fun n ↦ sheStabilityConst α T lam a_fix * δ n *
          Real.exp (a_fix * |x|)) atTop (𝓝 0) := by
        simpa only [mul_zero, zero_mul] using
          ((hδ_tend.const_mul (sheStabilityConst α T lam a_fix)).mul_const (Real.exp (a_fix * |x|)))
      exact squeeze_zero (fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _) hstab hlim
    exact ae_nonneg_of_tendsto_sq_integral_atTop
      (fun n ↦ (hZn_bd n t x).aestronglyMeasurable.sub (hZ_bd t x).1.aestronglyMeasurable)
      (fun n ↦ ((hZn_bd n t x).sub (hZ_bd t x).1).integrable_sq) htend
      (fun n ↦ (hZ_n_nn n).mono fun ω hω ↦ hω t x)

/-- **Mueller $\mathcal{F}_0$-event lower-barrier stochastic comparison principle**: if `U` is a
whole-line mild SHE solution with deterministic sub-exponential initial datum `u₀`, `Z` is a
random-initial-data whole-line mild SHE solution with initial datum `Z₀` satisfying an $L^4(\mu)$
sub-exponential spatial bound, and `A` is an $\mathcal{F}_0$-measurable event on which
$u_0(y) \le Z_0(\omega, y)$ for all $y \in \mathbb{R}$ almost surely, then almost surely on `A`,
$U(\omega, t, x) \le Z(\omega, t, x)$ for all $(t, x) \in [0, T] \times \mathbb{R}$. -/
theorem mildSheRandomInit_lower_barrier_comparison.{u}
    {Ω : Type u} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} {ℱ : Filtration ℝ mΩ}
    {T : ℝ} {W : (ℝ × ℝ → ℝ) → Ω → ℝ} {J : (ℝ × ℝ → Ω → ℝ) → Ω → ℝ}
    (hJ : IsLineWalshIntegralFor μ ℱ T W J) {α : ℝ} (hα : 0 < α) (hT : 0 ≤ T) (lam : ℝ)
    {u₀ : C(ℝ, ℝ)} (hu₀ : HasSubexpGrowth u₀)
    {U : Ω → C(Icc (0 : ℝ) T, C(ℝ, ℝ))}
    (hU : IsWholeLineMildSheSolution μ ℱ T J α lam u₀ U)
    {Z₀ : Ω → C(ℝ, ℝ)} {Z : Ω → C(Icc (0 : ℝ) T, C(ℝ, ℝ))}
    (hZ : IsWholeLineMildSheSolutionRandomInit μ ℱ T J α lam Z₀ Z)
    (hL4 : ∃ C ≥ (0 : ℝ), ∃ a ≥ (0 : ℝ), ∀ y : ℝ,
      MemLp (fun ω ↦ Z₀ ω y) 4 μ ∧ ∫ ω, (Z₀ ω y) ^ 4 ∂μ ≤ C * Real.exp (a * |y|))
    {A : Set Ω} (hA : MeasurableSet[ℱ 0] A)
    (hcomp : ∀ᵐ ω ∂μ, ω ∈ A → ∀ y : ℝ, u₀ y ≤ Z₀ ω y) :
    ∀ᵐ ω ∂μ, ω ∈ A → ∀ (t : Icc (0 : ℝ) T) (x : ℝ), U ω t x ≤ Z ω t x := by
  have hprob : IsProbabilityMeasure μ := hJ.whiteNoise.isProbabilityMeasure
  let Δ₀ : Ω → C(ℝ, ℝ) := fun ω ↦ A.indicator (fun _ ↦ (1 : ℝ)) ω • (Z₀ ω - u₀)
  let Δ : Ω → C(Icc (0 : ℝ) T, C(ℝ, ℝ)) :=
    fun ω ↦ A.indicator (fun _ ↦ (1 : ℝ)) ω • (Z ω - U ω)
  have hΔ : IsWholeLineMildSheSolutionRandomInit μ ℱ T J α lam Δ₀ Δ :=
    (hZ.sub hJ hα (IsWholeLineMildSheSolution.toRandomInit hU)).mul_indicator hJ hA
  have hΔ₀_nn : ∀ᵐ ω ∂μ, ∀ y : ℝ, 0 ≤ Δ₀ ω y := by
    filter_upwards [hcomp] with ω hω y
    change A.indicator (fun _ ↦ (1 : ℝ)) ω * (Z₀ ω y - u₀ y) ≥ 0
    by_cases hmem : ω ∈ A
    · simp [hmem, sub_nonneg.mpr (hω hmem y)]
    · simp [hmem]
  obtain ⟨C₄, hC₄, a₄, ha₄, hZ₀_L4⟩ := hL4
  obtain ⟨Cu, hCu, κu, hκu, hu_bd⟩ := hu₀
  have hΔ₀_L4 : ∃ C ≥ (0 : ℝ), ∃ a ≥ (0 : ℝ), ∀ y : ℝ,
      MemLp (fun ω ↦ Δ₀ ω y) 4 μ ∧ ∫ ω, (Δ₀ ω y) ^ 4 ∂μ ≤ C * Real.exp (a * |y|) := by
    refine ⟨8 * (C₄ + Cu ^ 4), by positivity, max a₄ (4 * κu), le_max_of_le_left ha₄, fun y ↦ ?_⟩
    have hsub_mem : MemLp (fun ω ↦ Z₀ ω y - u₀ y) 4 μ := (hZ₀_L4 y).1.sub (memLp_const _)
    have hΔ_eq : (fun ω ↦ Δ₀ ω y) = A.indicator (fun ω ↦ Z₀ ω y - u₀ y) := by
      ext ω; change A.indicator (fun _ ↦ (1 : ℝ)) ω * (Z₀ ω y - u₀ y) = _
      by_cases hmem : ω ∈ A <;> simp [hmem]
    have hΔ_mem : MemLp (fun ω ↦ Δ₀ ω y) 4 μ := by
      rw [hΔ_eq]; exact hsub_mem.indicator (ℱ.le 0 A hA).nullMeasurableSet
    have hev4 : Even 4 := by decide
    have h4_int : Integrable (fun ω ↦ (Z₀ ω y) ^ 4) μ := integrable_pow_four_of_memLp (hZ₀_L4 y).1
    have hΔ_int : Integrable (fun ω ↦ (Δ₀ ω y) ^ 4) μ := integrable_pow_four_of_memLp hΔ_mem
    refine ⟨hΔ_mem, (integral_mono hΔ_int
      ((h4_int.add (integrable_const ((Cu * Real.exp (κu * |y|)) ^ 4))).const_mul 8)
      fun ω ↦ ?_).trans ?_⟩
    · dsimp only [Pi.add_apply]
      have hΔ_le : |Δ₀ ω y| ≤ |Z₀ ω y - u₀ y| := by
        rw [congrFun hΔ_eq ω]; by_cases hmem : ω ∈ A <;> simp [hmem]
      have h4_le : (Δ₀ ω y) ^ 4 ≤ (Z₀ ω y - u₀ y) ^ 4 := by
        rw [← hev4.pow_abs (Δ₀ ω y), ← hev4.pow_abs (Z₀ ω y - u₀ y)]
        exact pow_le_pow_left₀ (abs_nonneg _) hΔ_le 4
      have hu4 : (u₀ y) ^ 4 ≤ (Cu * Real.exp (κu * |y|)) ^ 4 := by
        rw [← hev4.pow_abs (u₀ y)]
        exact pow_le_pow_left₀ (abs_nonneg _) (hu_bd y) 4
      have hsq : (Z₀ ω y - u₀ y) ^ 2 ≤ 2 * (Z₀ ω y ^ 2 + u₀ y ^ 2) := by
        nlinarith [sq_nonneg (Z₀ ω y + u₀ y)]
      have h4a : (Z₀ ω y - u₀ y) ^ 4 ≤ 4 * (Z₀ ω y ^ 2 + u₀ y ^ 2) ^ 2 := by
        nlinarith [sq_nonneg (Z₀ ω y - u₀ y)]
      have h4b : (Z₀ ω y ^ 2 + u₀ y ^ 2) ^ 2 ≤ 2 * (Z₀ ω y ^ 4 + u₀ y ^ 4) := by
        nlinarith [sq_nonneg (Z₀ ω y ^ 2 - u₀ y ^ 2)]
      linarith
    · simp only [Pi.add_apply]
      rw [MeasureTheory.integral_const_mul,
        integral_add h4_int (integrable_const ((Cu * Real.exp (κu * |y|)) ^ 4)),
        integral_const, probReal_univ, smul_eq_mul, one_mul]
      have hexp1 : Real.exp (a₄ * |y|) ≤ Real.exp (max a₄ (4 * κu) * |y|) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (le_max_left _ _) (abs_nonneg _))
      have hexp2 : (Cu * Real.exp (κu * |y|)) ^ 4 ≤
          Cu ^ 4 * Real.exp (max a₄ (4 * κu) * |y|) := by
        rw [mul_pow, ← Real.exp_nat_mul]
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
        calc ((4 : ℕ) : ℝ) * (κu * |y|) = (4 * κu) * |y| := by norm_num; ring
          _ ≤ max a₄ (4 * κu) * |y| :=
            mul_le_mul_of_nonneg_right (le_max_right _ _) (abs_nonneg _)
      calc 8 * ((∫ ω, Z₀ ω y ^ 4 ∂μ) + (Cu * Real.exp (κu * |y|)) ^ 4)
          ≤ 8 * (C₄ * Real.exp (a₄ * |y|) + Cu ^ 4 * Real.exp (max a₄ (4 * κu) * |y|)) := by
            linarith [(hZ₀_L4 y).2]
        _ ≤ 8 * (C₄ * Real.exp (max a₄ (4 * κu) * |y|) +
              Cu ^ 4 * Real.exp (max a₄ (4 * κu) * |y|)) := by gcongr
        _ = 8 * (C₄ + Cu ^ 4) * Real.exp (max a₄ (4 * κu) * |y|) := by ring
  have hΔ_nn := mildSheRandomInit_nonneg_ae_of_L4.{u} hJ hα hT lam hΔ hΔ₀_L4 hΔ₀_nn
  filter_upwards [hΔ_nn] with ω hω hmem t x
  have h1 := hω t x
  change 0 ≤ A.indicator (fun _ ↦ (1 : ℝ)) ω * (Z ω t x - U ω t x) at h1
  simp only [indicator_of_mem hmem, one_mul, sub_nonneg] at h1
  exact h1

/-! ### standard Lean axioms Non-Vacuity and Sharpness Witnesses -/

/-- **standard Lean axioms Non-Vacuity Witness**: on the canonical `[Nontrivial]` space-time
white-noise
probability space at $\alpha = T = 1$ and $\lambda = 1$, deterministic mild SHE solutions exist for
constant initial data $0 \le 1$ and satisfy simultaneous almost-sure pathwise nonnegativity and
monotonicity $0 \le Z_0(\omega, t, x) \le Z_1(\omega, t, x)$. -/
theorem exists_mildShe_nonneg_mono_nontrivial :
    ∃ (Ω : Type) (_ : Nontrivial Ω) (mΩ : MeasurableSpace Ω) (μ : Measure Ω)
      (ℱ : Filtration ℝ mΩ) (W : (ℝ × ℝ → ℝ) → Ω → ℝ) (J : (ℝ × ℝ → Ω → ℝ) → Ω → ℝ)
      (Z₀ Z₁ : Ω → C(Icc (0 : ℝ) 1, C(ℝ, ℝ))),
      IsLineWalshIntegralFor μ ℱ 1 W J ∧
      IsWholeLineMildSheSolution μ ℱ 1 J 1 1 0 Z₀ ∧
      IsWholeLineMildSheSolution μ ℱ 1 J 1 1 (ContinuousMap.const ℝ 1) Z₁ ∧
      (∀ᵐ ω ∂μ, ∀ (t : Icc (0 : ℝ) 1) (x : ℝ), 0 ≤ Z₀ ω t x ∧ Z₀ ω t x ≤ Z₁ ω t x) := by
  obtain ⟨Ω, hnt, mΩ, μ, ℱ, W, J, hJ⟩ := exists_canonical_isLineWalshIntegralFor.{0} 1
  have h1_sub : HasSubexpGrowth (ContinuousMap.const ℝ (1 : ℝ)) :=
    ⟨1, zero_le_one, 0, le_rfl, fun x ↦ by simp⟩
  obtain ⟨Z₁, hZ₁, _⟩ := exists_isWholeLineMildSheSolution zero_le_one hJ zero_lt_one 1 h1_sub
  have h0_nn := mildShe_nonneg_ae hJ zero_lt_one zero_le_one 1 hasSubexpGrowth_zero
    (fun _ ↦ le_rfl) (isWholeLineMildSheSolution_zero_init hJ)
  have hmono := mildShe_mono_ae hJ zero_lt_one zero_le_one 1 hasSubexpGrowth_zero h1_sub
    (isWholeLineMildSheSolution_zero_init hJ) hZ₁ (fun _ ↦ zero_le_one)
  refine ⟨Ω, hnt, mΩ, μ, ℱ, W, J, 0, Z₁, hJ, isWholeLineMildSheSolution_zero_init hJ, hZ₁, ?_⟩
  filter_upwards [h0_nn, hmono] with ω h1 h2 t x
  exact ⟨h1 t x, h2 t x⟩

/-- **Sharpness (under standard Lean axioms) Witness**: dropping the nonnegativity hypothesis $0 \le
z_0$ on the initial
datum violates almost-sure nonnegativity of the mild SHE solution: for $z_0 \equiv -1$, every mild
SHE solution `Z` satisfies $Z(\omega, 0, 0) = -1 < 0$ everywhere. -/
theorem not_mildShe_nonneg_of_neg_init
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} {ℱ : Filtration ℝ mΩ}
    {T : ℝ} (hT : 0 ≤ T) {W : (ℝ × ℝ → ℝ) → Ω → ℝ} {J : (ℝ × ℝ → Ω → ℝ) → Ω → ℝ}
    (hJ : IsLineWalshIntegralFor μ ℱ T W J) {α : ℝ} (lam : ℝ)
    {Z : Ω → C(Icc (0 : ℝ) T, C(ℝ, ℝ))}
    (hZ : IsWholeLineMildSheSolution μ ℱ T J α lam (ContinuousMap.const ℝ (-1)) Z) :
    ¬ (∀ᵐ ω ∂μ, ∀ (t : Icc (0 : ℝ) T) (x : ℝ), 0 ≤ Z ω t x) := by
  have hprob : IsProbabilityMeasure μ := hJ.whiteNoise.isProbabilityMeasure
  intro hnn
  obtain ⟨ω, hω⟩ := hnn.exists
  have h0 := hω ⟨0, ⟨le_rfl, hT⟩⟩ 0
  rw [hZ.init ⟨le_rfl, hT⟩ ω 0, ContinuousMap.const_apply] at h0
  linarith

end Comparison

end ProbabilityTheory.SheCore
